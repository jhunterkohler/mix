//! A minimal binary serialization format.
//!
//! The serialization/deserialization usage is internal for storing programs on-disk. The only
//! public facing member here [`EncodingError`] which may be returned on decoding operations
//! contained by a [`std::io::Error`].

use std::collections::HashMap;
use std::ffi::{OsStr, OsString};
use std::hash::{BuildHasher, Hash};
use std::io;
use std::mem;
use std::mem::MaybeUninit;
use std::path::{Path, PathBuf};

use thiserror::Error;

// `Encode` and `Decode` define a simple, length-prefixed little-endian binary encoding for the
// types used in mixlib's on-disk formats. Multi-byte integers are written least-significant byte
// first; variable-length collections are written as a `u64` length followed by their elements.
// `usize` and `isize` are written as 64 bits whatever the host, so files move between hosts.

/// An upper bound for the size of any decoded collection. This could prevent allocation panics in
/// the case of parsing bad inputs.
const MAX_COLLECTION_SIZE: usize = 32000;

/// Types that can be written in this module's binary format.
pub(crate) trait Encode {
    /// Writes `self` to `w` in this module's binary format.
    fn encode<W: io::Write>(&self, w: W) -> io::Result<()>;
}

/// Types that can be read from this module's binary format.
pub(crate) trait Decode: Sized {
    /// Reads a value from `r`, previously written by [`Encode::encode`].
    fn decode<R: io::Read>(r: R) -> io::Result<Self>;
}

/// Error returned when decoding encounters malformed or truncated input.
#[derive(Clone, Copy, Debug, Error)]
#[error("invalid encoding")]
pub struct EncodingError(pub(crate) ());

impl EncodingError {
    /// Inspects `e` and, if its kind is [`io::ErrorKind::UnexpectedEof`], replaces it with an
    /// [`EncodingError`]. Useful for mapping the error from [`io::Read::read_exact`], as done in
    /// the integer [`Decode`] impls.
    pub(crate) fn replace_unexpected_eof(e: io::Error) -> io::Error {
        match e.kind() {
            io::ErrorKind::UnexpectedEof => Self(()).into(),
            _ => e,
        }
    }
}

impl From<EncodingError> for io::Error {
    fn from(value: EncodingError) -> Self {
        Self::new(io::ErrorKind::InvalidData, value)
    }
}

/// Encodes each element in order. The length is fixed by `N`, so unlike slices, no length prefix is
/// written.
impl<T: Encode, const N: usize> Encode for [T; N] {
    fn encode<W: io::Write>(&self, mut w: W) -> io::Result<()> {
        self.iter().try_for_each(|elem| elem.encode(&mut w))
    }
}

/// Incremental initialization guard for arrays.
struct ArrayGuard<'a, T> {
    /// Array to be initialized.
    buf: &'a mut [MaybeUninit<T>],
    /// Number of initialized elements.
    init: usize,
}

impl<T> ArrayGuard<'_, T> {
    /// Push `value` to back of uninitialized array.
    unsafe fn push_unchecked(&mut self, value: T) {
        // SAFETY: `push_unchecked` requires `self.init < self.buf.len()`, so the index is in bounds
        // and `init + 1` cannot overflow.
        unsafe {
            self.buf.get_unchecked_mut(self.init).write(value);
            self.init = self.init.unchecked_add(1);
        }
    }
}

impl<T> Drop for ArrayGuard<'_, T> {
    fn drop(&mut self) {
        // SAFETY: The first `init` elements of `buf` have been initialized by `push_unchecked`, and
        // are dropped exactly once here.
        unsafe { self.buf[..self.init].assume_init_drop() };
    }
}

/// Decodes `N` elements in order, as written by the [`Encode`] impl for `[T; N]`.
impl<T: Decode, const N: usize> Decode for [T; N] {
    fn decode<R: io::Read>(mut r: R) -> io::Result<Self> {
        let mut buf: [MaybeUninit<T>; N] = [const { MaybeUninit::uninit() }; N];
        let mut guard = ArrayGuard { buf: &mut buf, init: 0 };

        for _ in 0..N {
            // SAFETY: The loop runs `N` times and `guard.buf` has length `N`, so `init < N` before
            // each push.
            unsafe { guard.push_unchecked(T::decode(&mut r)?) };
        }

        // Ensure guard's destructor does not run.
        mem::forget(guard);

        // SAFETY: MaybeUninit<T> guarantees same ABI as T. Cannot use regular transmute since the
        // types are dependent.
        unsafe { Ok(mem::transmute_copy(&buf)) }
    }
}

/// Encodes as a `u64` length followed by each element in order.
impl<T: Encode> Encode for [T] {
    fn encode<W: io::Write>(&self, mut w: W) -> io::Result<()> {
        self.len().encode(&mut w)?;
        self.iter().try_for_each(|elem| elem.encode(&mut w))
    }
}

/// Implement encoding for all regular integer types, as fixed-width little-endian bytes.
macro_rules! impl_int_encoding {
    ($($t:ty),*) => {
        $(
            impl Encode for $t {
                fn encode<W: io::Write>(&self, mut w: W) -> io::Result<()> {
                    w.write_all(&self.to_le_bytes())
                }
            }

            impl Decode for $t {
                fn decode<R: io::Read>(mut r: R) -> io::Result<Self> {
                    let mut buf = [0u8; size_of::<Self>()];
                    r.read_exact(&mut buf)
                        .map_err(EncodingError::replace_unexpected_eof)?;
                    Ok(Self::from_le_bytes(buf))
                }
            }
        )*
    };
}

impl_int_encoding!(u8, u16, u32, u64, u128, i8, i16, i32, i64, i128);

/// Encodes as a `u64`, so the encoding does not depend on the host's pointer width.
impl Encode for usize {
    fn encode<W: io::Write>(&self, w: W) -> io::Result<()> {
        (*self as u64).encode(w)
    }
}

/// Decodes a `u64`, erroring if it does not fit this host's `usize`.
impl Decode for usize {
    fn decode<R: io::Read>(r: R) -> io::Result<Self> {
        Self::try_from(u64::decode(r)?).map_err(|_| EncodingError(()).into())
    }
}

/// Encodes as an `i64`, so the encoding does not depend on the host's pointer width.
impl Encode for isize {
    fn encode<W: io::Write>(&self, w: W) -> io::Result<()> {
        (*self as i64).encode(w)
    }
}

/// Decodes an `i64`, erroring if it does not fit this host's `isize`.
impl Decode for isize {
    fn decode<R: io::Read>(r: R) -> io::Result<Self> {
        Self::try_from(i64::decode(r)?).map_err(|_| EncodingError(()).into())
    }
}

/// Encodes as a single byte, `0` or `1`.
impl Encode for bool {
    fn encode<W: io::Write>(&self, w: W) -> io::Result<()> {
        (*self as u8).encode(w)
    }
}

/// Decodes a single byte written by the [`Encode`] impl, erroring on any value other than `0` or
/// `1`.
impl Decode for bool {
    fn decode<R: io::Read>(r: R) -> io::Result<Self> {
        Self::try_from(u8::decode(r)?).map_err(|_| EncodingError(()).into())
    }
}

/// Encodes as a `bool` tag (`true` for `Some`) followed by the value, if present.
impl<T: Encode> Encode for Option<T> {
    fn encode<W: io::Write>(&self, mut w: W) -> io::Result<()> {
        self.is_some().encode(&mut w)?;

        if let Some(value) = self {
            value.encode(&mut w)?;
        }

        Ok(())
    }
}

/// Decodes the tagged layout written by the [`Encode`] impl.
impl<T: Decode> Decode for Option<T> {
    fn decode<R: io::Read>(mut r: R) -> io::Result<Self> {
        if bool::decode(&mut r)? { Ok(Some(T::decode(&mut r)?)) } else { Ok(None) }
    }
}

/// Encodes like `[T]`: a `u64` length followed by each element in order.
impl<T: Encode> Encode for Vec<T> {
    fn encode<W: io::Write>(&self, w: W) -> io::Result<()> {
        self.as_slice().encode(w)
    }
}

/// Decodes the layout written by the [`Encode`] impl.
///
/// # Errors
///
/// Returns an [`EncodingError`] if the encoded length exceeds [`MAX_COLLECTION_SIZE`], to avoid an
/// unbounded allocation on malformed input.
impl<T: Decode> Decode for Vec<T> {
    fn decode<R: io::Read>(mut r: R) -> io::Result<Self> {
        let len = usize::decode(&mut r)?;
        if len <= MAX_COLLECTION_SIZE {
            let mut dest = Self::with_capacity(len);
            for _ in 0..len {
                dest.push(T::decode(&mut r)?);
            }
            Ok(dest)
        } else {
            Err(EncodingError(()).into())
        }
    }
}

/// Encodes as a `u64` length followed by each key/value pair, in iteration order.
impl<K: Encode, V: Encode, S> Encode for HashMap<K, V, S> {
    fn encode<W: io::Write>(&self, mut w: W) -> io::Result<()> {
        self.len().encode(&mut w)?;
        self.iter().try_for_each(|(k, v)| {
            k.encode(&mut w)?;
            v.encode(&mut w)
        })
    }
}

/// Decodes the layout written by the [`Encode`] impl.
///
/// # Errors
///
/// Returns an [`EncodingError`] if the encoded length exceeds [`MAX_COLLECTION_SIZE`], or if a key
/// appears more than once.
impl<K, V, S> Decode for HashMap<K, V, S>
where
    K: Decode + Hash + Eq,
    V: Decode,
    S: BuildHasher + Default,
{
    fn decode<R: io::Read>(mut r: R) -> io::Result<Self> {
        let len = usize::decode(&mut r)?;
        if len <= MAX_COLLECTION_SIZE {
            let mut dest = Self::with_capacity_and_hasher(len, S::default());

            for _ in 0..len {
                let k = K::decode(&mut r)?;
                let v = V::decode(&mut r)?;

                // Error on duplicate keys.
                if dest.insert(k, v).is_some() {
                    return Err(EncodingError(()).into());
                }
            }

            Ok(dest)
        } else {
            Err(EncodingError(()).into())
        }
    }
}

/// Encodes as its UTF-8 bytes: a `u64` length followed by the bytes themselves.
impl Encode for str {
    fn encode<W: io::Write>(&self, w: W) -> io::Result<()> {
        self.as_bytes().encode(w)
    }
}

/// Encodes like [`str`].
impl Encode for String {
    fn encode<W: io::Write>(&self, w: W) -> io::Result<()> {
        self.as_str().encode(w)
    }
}

/// Decodes the byte layout written by the [`Encode`] impl.
///
/// # Errors
///
/// Returns an [`EncodingError`] if the decoded bytes are not valid UTF-8.
impl Decode for String {
    fn decode<R: io::Read>(r: R) -> io::Result<Self> {
        Self::from_utf8(Vec::<u8>::decode(r)?).map_err(|_| EncodingError(()).into())
    }
}

/// Encodes as a `u64` length followed by platform-native code units: UTF-16 (`u16`) elements on
/// Windows, raw (`u8`) bytes on Unix and WASI.
///
/// The encoding is platform-dependent, so data encoded on one platform is not guaranteed to decode
/// correctly on another.
impl Encode for OsStr {
    #[allow(unused_mut)]
    fn encode<W: io::Write>(&self, mut w: W) -> io::Result<()> {
        cfg_select! {
            windows => {
                use std::os::windows::ffi::OsStrExt;
                self.encode_wide().count().encode(&mut w)?;
                self.encode_wide().try_for_each(|elem| elem.encode(&mut w))
            }
            unix => {
                use std::os::unix::ffi::OsStrExt;
                self.as_bytes().encode(w)
            }
            target_os = "wasi" => {
                use std::os::wasi::ffi::OsStrExt;
                self.as_bytes().encode(w)
            }
        }
    }
}

/// Encodes like [`OsStr`].
impl Encode for OsString {
    fn encode<W: io::Write>(&self, w: W) -> io::Result<()> {
        self.as_os_str().encode(w)
    }
}

/// Decodes the platform-native layout written by the [`Encode`] impl for [`OsStr`].
impl Decode for OsString {
    fn decode<R: io::Read>(r: R) -> io::Result<Self> {
        cfg_select! {
            windows => {
                use std::os::windows::ffi::OsStringExt;
                Ok(OsString::from_wide(&Vec::decode(r)?))
            }
            unix => {
                use std::os::unix::ffi::OsStringExt;
                Ok(Self::from_vec(Vec::decode(r)?))
            }
            target_os = "wasi" => {
                use std::os::wasi::ffi::OsStringExt;
                Ok(OsString::from_vec(Vec::decode(r)?))
            }
        }
    }
}

/// Encodes like [`OsStr`].
impl Encode for Path {
    fn encode<W: io::Write>(&self, w: W) -> io::Result<()> {
        self.as_os_str().encode(w)
    }
}

/// Encodes like [`OsStr`].
impl Encode for PathBuf {
    fn encode<W: io::Write>(&self, w: W) -> io::Result<()> {
        self.as_os_str().encode(w)
    }
}

/// Decodes the layout written by the [`Encode`] impl for [`OsStr`].
impl Decode for PathBuf {
    fn decode<R: io::Read>(r: R) -> io::Result<Self> {
        Ok(Self::from(OsString::decode(r)?))
    }
}

macro_rules! impl_tuple_encoding {
    ($($T:ident : $index:tt),+) => {
        impl<$($T: Encode,)*> Encode for ($($T,)*) {
            fn encode<W: io::Write>(&self, mut w: W) -> io::Result<()> {
                $(self.$index.encode(&mut w)?;)*
                Ok(())
            }
        }

        impl<$($T: Decode,)*> Decode for ($($T,)*) {
            fn decode<R: io::Read>(mut r: R) -> io::Result<Self> {
                Ok((
                    $(<$T as Decode>::decode(&mut r)?,)*
                ))
            }
        }
    };
}

impl_tuple_encoding! { T0:0 }
impl_tuple_encoding! { T0:0, T1:1 }
impl_tuple_encoding! { T0:0, T1:1, T2:2 }
impl_tuple_encoding! { T0:0, T1:1, T2:2, T3:3 }
impl_tuple_encoding! { T0:0, T1:1, T2:2, T3:3, T4:4 }
impl_tuple_encoding! { T0:0, T1:1, T2:2, T3:3, T4:4, T5:5 }

#[cfg(test)]
#[cfg_attr(coverage_nightly, coverage(off))]
mod tests {
    use super::*;

    #[test]
    fn usize_is_written_as_eight_bytes() {
        let mut buf = Vec::new();
        5usize.encode(&mut buf).unwrap();

        assert_eq!(buf, [5, 0, 0, 0, 0, 0, 0, 0]);
        assert_eq!(usize::decode(buf.as_slice()).unwrap(), 5);

        let mut buf = Vec::new();
        (-5isize).encode(&mut buf).unwrap();

        assert_eq!(buf, (-5i64).to_le_bytes());
        assert_eq!(isize::decode(buf.as_slice()).unwrap(), -5);
    }

    #[test]
    fn encoding_error_display() {
        assert_eq!(EncodingError(()).to_string(), "invalid encoding");
    }

    #[test]
    fn encoding_error_into_io_error() {
        let error = io::Error::from(EncodingError(()));

        assert_eq!(error.kind(), io::ErrorKind::InvalidData);
        assert_eq!(error.to_string(), "invalid encoding");
        assert!(error.downcast::<EncodingError>().is_ok());
    }
}
