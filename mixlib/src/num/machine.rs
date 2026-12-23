//! MIX machine operations on numeric types.

use std::cmp::Ordering;

use crate::char::Char;
use crate::num::{Byte, Sign, Word};

/// Pack into unsigned double word. Unsigned double words are represented as the low 60 bits of a
/// `u64`.
fn pack_udword(hi: Word, lo: Word) -> u64 {
    let hi_bits = (hi.mask_value() as u64) << 30;
    let lo_bits = lo.mask_value() as u64;

    hi_bits | lo_bits
}

/// Unpack an unsigned double word. Uses `hi_signbit` and `lo_signbit` as the high and low sign
/// bits, respectively. Masks out extraneous bits in the double word.
fn unpack_udword(hi_signbit: u32, lo_signbit: u32, value: u64) -> (Word, Word) {
    debug_assert_eq!(hi_signbit & !Word::SIGN_MASK, 0);
    debug_assert_eq!(lo_signbit & !Word::SIGN_MASK, 0);

    let hi_value = ((value >> 30) as u32) & Word::VALUE_MASK;
    let lo_value = (value as u32) & Word::VALUE_MASK;
    let hi_word = Word(hi_value | hi_signbit);
    let lo_word = Word(lo_value | lo_signbit);

    (hi_word, lo_word)
}

/// MIX addition.
///
/// This behaves in the manner of the MIX `ADD` instruction with `ra` as rA and `v` as loaded from
/// memory. If the result is zero, the sign of `ra` is retained.
///
/// Returns the output and whether an overflow occurred, in order.
///
/// # Examples
///
/// Basic usage:
///
/// ```
/// use mixlib::{word, num::machine};
///
/// let ra = word!(100);
/// let v = word!(200);
/// let (new_ra, overflow) = machine::add(ra, v);
///
/// assert_eq!(new_ra, word!(300));
/// assert_eq!(overflow, false);
/// ```
///
/// On zero:
///
/// ```
/// use mixlib::{word, num::{Sign, machine}};
///
/// let ra = word!(-100);
/// let v = -ra;
/// let (new_ra, overflow) = machine::add(ra, v);
///
/// assert_eq!(new_ra.to_sign_u32(), (Sign::Minus, 0));
/// assert_eq!(overflow, false);
/// ```
///
/// On overflow:
///
/// ```
/// use mixlib::{word, num::{Word, machine}};
///
/// let ra = word!(2);
/// let v = Word::MAX;
/// let (new_ra, overflow) = machine::add(ra, v);
///
/// assert_eq!(new_ra, word!(1));
/// assert_eq!(overflow, true);
/// ```
pub fn add(ra: Word, v: Word) -> (Word, bool) {
    ra.overflowing_add(v)
}

/// MIX subtraction.
///
/// This behaves in the manner of the MIX `SUB` instruction with `ra` as rA and `v` as loaded from
/// memory. If the result is zero, the sign of `ra` is retained.
///
/// Returns the output and whether an overflow occurred, in order.
///
/// # Examples
///
/// Basic usage:
///
/// ```
/// use mixlib::num::{self, Word};
///
/// let ra = Word::try_from(100).unwrap();
/// let v = Word::try_from(200).unwrap();
/// let (new_ra, overflow) = num::machine::sub(ra, v);
///
/// assert_eq!(new_ra, Word::try_from(-100).unwrap());
/// assert_eq!(overflow, false);
/// ```
///
/// On zero:
///
/// ```
/// use mixlib::num::{self, Word, Sign};
///
/// let ra = Word::try_from(-123).unwrap();
/// let v = ra;
/// let (new_ra, overflow) = num::machine::sub(ra, v);
///
/// assert_eq!(new_ra.to_sign_u32(), (Sign::Minus, 0));
/// assert_eq!(overflow, false);
/// ```
///
/// On overflow:
///
/// ```
/// use mixlib::num::{self, Word};
///
/// let ra = Word::try_from(2).unwrap();
/// let v = Word::MIN;
/// let (new_ra, overflow) = num::machine::sub(ra, v);
///
/// assert_eq!(new_ra, Word::try_from(1).unwrap());
/// assert_eq!(overflow, true);
/// ```
pub fn sub(ra: Word, v: Word) -> (Word, bool) {
    ra.overflowing_sub(v)
}

/// MIX multiplication.
///
/// This behaves in the manner of the MIX `MUL` instruction with `ra` as rA and `v` as loaded from
/// memory. The sign of the output words are both both equal to the algebraic sign of the product.
///
/// Returns the high and low words (rA and rX) of the result in order.
///
/// # Examples
///
/// ```
/// use mixlib::num::{self, Word};
///
/// let ra = Word::try_from(-123456789).unwrap();
/// let v = Word::try_from(-987654321).unwrap();
/// let (new_ra, new_rx) = num::machine::mul(ra, v);
///
/// assert_eq!(new_ra, Word::try_from(113558611).unwrap());
/// assert_eq!(new_rx, Word::try_from(1006588805).unwrap());
/// ```
pub fn mul(ra: Word, v: Word) -> (Word, Word) {
    let signbit = ra.mask_sign() ^ v.mask_sign();
    let res = ra.mask_value() as u64 * v.mask_value() as u64;
    let hi = (res >> 30) as u32 | signbit;
    let lo = (res as u32 & Word::VALUE_MASK) | signbit;

    (Word(hi), Word(lo))
}

/// MIX division.
///
/// This behaves in the manner of the MIX `DIV` instruction with `ra` as rA, `rx` as rX, and `v` as
/// loaded from memory. If an overflow occurs, the quotient and remainder are guarenteed to be
/// `Word::POS_ZERO`, but general MIX machines do not require this.
///
/// Return the quotient (rA), remain (rX), and whether an overflow occurred, in order.
///
/// # Examples
///
/// Basic usage:
///
/// ```
/// use mixlib::num::{self, Word};
///
/// let ra = Word::POS_ZERO;
/// let rx = Word::try_from(17).unwrap();
/// let v = Word::try_from(5).unwrap();
/// let (new_ra, new_rx, overflow) = num::machine::div(ra, rx, v);
///
/// // Quotient.
/// assert_eq!(new_ra, Word::try_from(3).unwrap());
/// // Remainder.
/// assert_eq!(new_rx, Word::try_from(2).unwrap());
/// // Overflow.
/// assert_eq!(overflow, false);
/// ```
///
/// Quotient overflow:
///
/// ```
/// use mixlib::num::{self, Word};
///
/// // Overflow since |rA| >= |V|.
/// let ra = Word::try_from(100).unwrap();
/// let rx = Word::POS_ZERO;
/// let v = Word::try_from(10).unwrap();
/// let (new_ra, new_rx, overflow) = num::machine::div(ra, rx, v);
///
/// assert_eq!(new_ra, Word::POS_ZERO);
/// assert_eq!(new_rx, Word::POS_ZERO);
/// assert_eq!(overflow, true);
/// ```
///
/// Divide by zero:
///
/// ```
/// use mixlib::num::{self, Word};
///
/// // Overflow since V = 0.
/// let ra = Word::try_from(100).unwrap();
/// let rx = Word::POS_ZERO;
/// let v = Word::POS_ZERO;
/// let (new_ra, new_rx, overflow) = num::machine::div(ra, rx, v);
///
/// assert_eq!(new_ra, Word::POS_ZERO);
/// assert_eq!(new_rx, Word::POS_ZERO);
/// assert_eq!(overflow, true);
/// ```
pub fn div(ra: Word, rx: Word, v: Word) -> (Word, Word, bool) {
    // All overflow conditions.
    if v.is_zero() || ra.mask_value() >= v.mask_value() {
        return (Word::POS_ZERO, Word::POS_ZERO, true);
    }

    let num_abs = pack_udword(ra, rx);
    let denom_abs = v.mask_value() as u64;

    let quot_abs = (num_abs / denom_abs) as u32;
    let quot_signbit = ra.mask_sign() ^ v.mask_sign();
    let quot = Word(quot_abs | quot_signbit);

    let rem_abs = (num_abs % denom_abs) as u32;
    let rem_signbit = ra.mask_sign();
    let rem = Word(rem_abs | rem_signbit);

    (quot, rem, false)
}

/// MIX shift left.
///
/// This behaves in the manner of MIX `SLA` instruction with `ra` as rA and `bytes` as the unsigned
/// number of bytes to shift.
///
/// # Examples
///
/// ```
/// use mixlib::num::{self, Word, Byte, Sign};
///
/// let make_word = |sign, bytes: [u8; 5]| {
///     Word::from_sign_bytes(sign, bytes.map(|v| Byte::try_from(v).unwrap()))
/// };
///
/// let ra = make_word(Sign::Minus, [1, 2, 3, 4, 5]);
/// let new_ra_1 = num::machine::sla(ra, 0);
/// let new_ra_2 = num::machine::sla(ra, 3);
/// let new_ra_3 = num::machine::sla(ra, 6);
///
/// assert_eq!(new_ra_1, ra);
/// assert_eq!(new_ra_2, make_word(Sign::Minus, [4, 5, 0, 0, 0]));
/// assert_eq!(new_ra_3, Word::NEG_ZERO);
/// ```
pub fn sla(ra: Word, bytes: u32) -> Word {
    let shifted = ra.mask_value().unbounded_shl(bytes.saturating_mul(6));
    let res_value = shifted & Word::VALUE_MASK;
    let res_sign = ra.mask_sign();

    Word(res_sign | res_value)
}

/// MIX shift right.
///
/// This behaves in the manner of MIX `SRA` instruction with `ra` as rA and `bytes` as the unsigned
/// number of bytes to shift.
///
/// # Examples
///
/// ```
/// use mixlib::num::{self, Word, Byte, Sign};
///
/// let make_word = |sign, bytes: [u8; 5]| {
///     Word::from_sign_bytes(sign, bytes.map(|v| Byte::try_from(v).unwrap()))
/// };
///
/// let ra = make_word(Sign::Minus, [1, 2, 3, 4, 5]);
/// let new_ra_1 = num::machine::sra(ra, 0);
/// let new_ra_2 = num::machine::sra(ra, 3);
/// let new_ra_3 = num::machine::sra(ra, 6);
///
/// assert_eq!(new_ra_1, ra);
/// assert_eq!(new_ra_2, make_word(Sign::Minus, [0, 0, 0, 1, 2]));
/// assert_eq!(new_ra_3, Word::NEG_ZERO);
/// ```
pub fn sra(ra: Word, bytes: u32) -> Word {
    let shifted = ra.mask_value().unbounded_shr(bytes.saturating_mul(6));
    let res_value = shifted & Word::VALUE_MASK;
    let res_sign = ra.mask_sign();

    Word(res_sign | res_value)
}

/// MIX shift left AX.
///
/// This behaves in the manner of MIX `SLAX` instruction with `ra` as rA, `rx` as rX, and `bytes` as
/// the unsigned number of bytes to shift.
///
/// Returns the new rA and rX values, in order.
///
/// # Examples
///
/// ```
/// use mixlib::num::{self, Word, Byte, Sign};
///
/// let make_word = |sign, bytes: [u8; 5]| {
///     Word::from_sign_bytes(sign, bytes.map(|v| Byte::try_from(v).unwrap()))
/// };
///
/// let ra = make_word(Sign::Minus, [1, 2, 3, 4, 5]);
/// let rx = make_word(Sign::Plus, [6, 7, 8, 9, 10]);
/// let (new_ra_1, new_rx_1) = num::machine::slax(ra, rx, 0);
/// let (new_ra_2, new_rx_2) = num::machine::slax(ra, rx, 3);
/// let (new_ra_3, new_rx_3) = num::machine::slax(ra, rx, 12);
///
/// assert_eq!(new_ra_1, ra);
/// assert_eq!(new_rx_1, rx);
/// assert_eq!(new_ra_2, make_word(Sign::Minus, [4, 5, 6, 7, 8]));
/// assert_eq!(new_rx_2, make_word(Sign::Plus, [9, 10, 0, 0, 0]));
/// assert_eq!(new_ra_3, Word::NEG_ZERO);
/// assert_eq!(new_rx_3, Word::POS_ZERO);
/// ```
pub fn slax(ra: Word, rx: Word, bytes: u32) -> (Word, Word) {
    unpack_udword(
        ra.mask_sign(),
        rx.mask_sign(),
        pack_udword(ra, rx).unbounded_shl(bytes.saturating_mul(6)),
    )
}

/// MIX shift right AX.
///
/// This behaves in the manner of MIX `SLAX` instruction with `ra` as rA, `rx` as rX, and `bytes` as
/// the unsigned number of bytes to shift.
///
/// Returns the new rA and rX values, in order.
///
/// # Examples
///
/// ```
/// use mixlib::num::{self, Word, Byte, Sign};
///
/// let make_word = |sign, bytes: [u8; 5]| {
///     Word::from_sign_bytes(sign, bytes.map(|v| Byte::try_from(v).unwrap()))
/// };
///
/// let ra = make_word(Sign::Minus, [1, 2, 3, 4, 5]);
/// let rx = make_word(Sign::Plus, [6, 7, 8, 9, 10]);
/// let (new_ra_1, new_rx_1) = num::machine::srax(ra, rx, 0);
/// let (new_ra_2, new_rx_2) = num::machine::srax(ra, rx, 3);
/// let (new_ra_3, new_rx_3) = num::machine::srax(ra, rx, 12);
///
/// assert_eq!(new_ra_1, ra);
/// assert_eq!(new_rx_1, rx);
/// assert_eq!(new_ra_2, make_word(Sign::Minus, [0, 0, 0, 1, 2]));
/// assert_eq!(new_rx_2, make_word(Sign::Plus, [3, 4, 5, 6, 7]));
/// assert_eq!(new_ra_3, Word::NEG_ZERO);
/// assert_eq!(new_rx_3, Word::POS_ZERO);
/// ```
pub fn srax(ra: Word, rx: Word, bytes: u32) -> (Word, Word) {
    unpack_udword(
        ra.mask_sign(),
        rx.mask_sign(),
        pack_udword(ra, rx).unbounded_shr(bytes.saturating_mul(6)),
    )
}

/// MIX shift left circular.
///
/// This behaves in the manner of the MIX `SLC` operation with `ra` as rA, `rx` as rX, and `bytes`
/// as the unsigned number of bytes to shift.
///
/// Returns the new rA and rX values, in order.
///
/// # Examples
///
/// ```
/// use mixlib::num::{self, Word, Byte, Sign};
///
/// let make_word = |sign, bytes: [u8; 5]| {
///     Word::from_sign_bytes(sign, bytes.map(|v| Byte::try_from(v).unwrap()))
/// };
///
/// let ra = make_word(Sign::Minus, [1, 2, 3, 4, 5]);
/// let rx = make_word(Sign::Plus, [6, 7, 8, 9, 10]);
/// let (new_ra_1, new_rx_1) = num::machine::slc(ra, rx, 0);
/// let (new_ra_2, new_rx_2) = num::machine::slc(ra, rx, 3);
/// let (new_ra_3, new_rx_3) = num::machine::slc(ra, rx, 12);
///
/// assert_eq!(new_ra_1, ra);
/// assert_eq!(new_rx_1, rx);
/// assert_eq!(new_ra_2, make_word(Sign::Minus, [4, 5, 6, 7, 8]));
/// assert_eq!(new_rx_2, make_word(Sign::Plus, [9, 10, 1, 2, 3]));
/// assert_eq!(new_ra_3, make_word(Sign::Minus, [3, 4, 5, 6, 7]));
/// assert_eq!(new_rx_3, make_word(Sign::Plus, [8, 9, 10, 1, 2]));
/// ```
pub fn slc(ra: Word, rx: Word, bytes: u32) -> (Word, Word) {
    let lbits = 6 * (bytes % 10);
    let rbits = 60 - lbits;
    let uval = pack_udword(ra, rx);

    unpack_udword(ra.mask_sign(), rx.mask_sign(), uval << lbits | uval >> rbits)
}

/// MIX shift right circular.
///
/// This behaves in the manner of the MIX `SRC` operation with `ra` as rA, `rx` as rX, and `bytes`
/// as the unsigned number of bytes to shift.
///
/// Returns the new rA and rX values, in order.
///
/// # Examples
///
/// ```
/// use mixlib::num::{self, Word, Byte, Sign};
///
/// let make_word = |sign, bytes: [u8; 5]| {
///     Word::from_sign_bytes(sign, bytes.map(|v| Byte::try_from(v).unwrap()))
/// };
///
/// let ra = make_word(Sign::Minus, [1, 2, 3, 4, 5]);
/// let rx = make_word(Sign::Plus, [6, 7, 8, 9, 10]);
/// let (new_ra_1, new_rx_1) = num::machine::src(ra, rx, 0);
/// let (new_ra_2, new_rx_2) = num::machine::src(ra, rx, 3);
/// let (new_ra_3, new_rx_3) = num::machine::src(ra, rx, 12);
///
/// assert_eq!(new_ra_1, ra);
/// assert_eq!(new_rx_1, rx);
/// assert_eq!(new_ra_2, make_word(Sign::Minus, [8, 9, 10, 1, 2]));
/// assert_eq!(new_rx_2, make_word(Sign::Plus, [3, 4, 5, 6, 7]));
/// assert_eq!(new_ra_3, make_word(Sign::Minus, [9, 10, 1, 2, 3]));
/// assert_eq!(new_rx_3, make_word(Sign::Plus, [4, 5, 6, 7, 8]));
/// ```
pub fn src(ra: Word, rx: Word, bytes: u32) -> (Word, Word) {
    let rbits = 6 * (bytes % 10);
    let lbits = 60 - rbits;
    let uval = pack_udword(ra, rx);

    unpack_udword(ra.mask_sign(), rx.mask_sign(), uval << lbits | uval >> rbits)
}

/// MIX convert to numeric.
///
/// This behaves in the manner of the MIX `NUM` operation with `ra` as rA and `rx` as rX.
///
/// Returns the new value of rA with the numeric code, and whether an overflow occurred, in order.
/// The ten digits can be too large for a word, in which case the value is kept modulo the word's
/// size.
///
/// # Examples
///
/// ```
/// use mixlib::num::{self, Word, Byte, Sign};
///
/// let make_word = |sign, bytes: [u8; 5]| {
///     Word::from_sign_bytes(sign, bytes.map(|v| Byte::try_from(v).unwrap()))
/// };
///
/// let ra = make_word(Sign::Minus, [0, 0, 31, 32, 39]);
/// let rx = make_word(Sign::Plus, [37, 57, 47, 30, 30]);
/// let (new_ra, overflow) = num::machine::num(ra, rx);
///
/// assert_eq!(new_ra, Word::try_from(-12977700).unwrap());
/// assert_eq!(overflow, false);
/// ```
pub fn num(ra: Word, rx: Word) -> (Word, bool) {
    const BYTE_MASK: u64 = Byte::VALUE_MASK as u64;

    let hi = ra.0 as u64;
    let lo = rx.0 as u64;

    let value = 1000000000 * (((hi >> 24) & BYTE_MASK) % 10)
        + 100000000 * (((hi >> 18) & BYTE_MASK) % 10)
        + 10000000 * (((hi >> 12) & BYTE_MASK) % 10)
        + 1000000 * (((hi >> 6) & BYTE_MASK) % 10)
        + 100000 * ((hi & BYTE_MASK) % 10)
        + 10000 * (((lo >> 24) & BYTE_MASK) % 10)
        + 1000 * (((lo >> 18) & BYTE_MASK) % 10)
        + 100 * (((lo >> 12) & BYTE_MASK) % 10)
        + 10 * (((lo >> 6) & BYTE_MASK) % 10)
        + ((lo & BYTE_MASK) % 10);

    let repr = (value as u32 & Word::VALUE_MASK) | ra.mask_sign();

    (Word(repr), value > Word::VALUE_MASK as u64)
}

/// MIX convert to characters.
///
/// This behaves in the manner of the MIX `CHAR` operation with `ra` as rA and `rx` as rX. Note that
/// rX is used only to carry its sign to the output.
///
/// Returns the new values of rA and rX, in order.
///
/// # Examples
///
/// ```
/// use mixlib::num::{self, Word, Byte, Sign};
///
/// let make_word = |sign, bytes: [u8; 5]| {
///     Word::from_sign_bytes(sign, bytes.map(|v| Byte::try_from(v).unwrap()))
/// };
///
/// let ra = Word::try_from(-12977699).unwrap();
/// let rx = Word::POS_ZERO;
/// let (new_ra, new_rx) = num::machine::char(ra, rx);
///
/// assert_eq!(new_ra, make_word(Sign::Minus, [30, 30, 31, 32, 39]));
/// assert_eq!(new_rx, make_word(Sign::Plus, [37, 37, 36, 39, 39]));
/// ```
pub fn char(ra: Word, rx: Word) -> (Word, Word) {
    let mut value = ra.mask_value();
    let mut bytes = 0u64;
    let mut offset = 0;

    while offset != 60 {
        let char_code = (Char::Digit0 as u64) + (value % 10) as u64;

        bytes |= char_code << offset;
        value /= 10;
        offset += 6;
    }

    unpack_udword(ra.mask_sign(), rx.mask_sign(), bytes)
}

#[derive(Clone, Copy)]
struct RawFlt {
    signbit: u32,
    frac: u64,
    exp: i32,
}

/// The fraction bytes (2 to 5) of a floating point word.
pub const FLOAT_FRACTION: u32 = (1 << 24) - 1;

/// The value of `word` as a floating point number: byte 1 is an exponent of the byte size in excess
/// 32, and the other bytes are the fraction. Every such number is exact in an `f64`, and so is this
/// function: it builds 64^e from bits, as `powi` is not exact on every platform.
pub fn float_to_f64(word: Word) -> f64 {
    let magnitude = word.magnitude();
    let exponent = (magnitude >> 24) as i32 - 32;
    let fraction = f64::from(magnitude & FLOAT_FRACTION) / f64::from(1u32 << 24);
    let scale = f64::from_bits(((1023 + 6 * exponent) as u64) << 52);
    let value = fraction * scale;

    match word.sign() {
        Sign::Plus => value,
        Sign::Minus => -value,
    }
}

const FLT_SIGNBIT: u32 = Word::SIGN_MASK;
const FLT_EXP_MAX: i32 = 63;
const FLT_DIGITS: i32 = 4;
const FLT_BIAS: i32 = 32;

fn flt_neg(flt: RawFlt) -> RawFlt {
    RawFlt { signbit: flt.signbit ^ FLT_SIGNBIT, ..flt }
}

fn flt_unpack(word: Word) -> RawFlt {
    let signbit = word.mask_sign();
    let exp = (word.0 >> 24) as i32 & FLT_EXP_MAX;
    let frac = (word.0 as u64) << 40;

    RawFlt { signbit, frac, exp }
}

fn flt_pack(flt: RawFlt) -> (Word, bool) {
    let overflow = !matches!(flt.exp, 0..64);
    let exp_bits = ((flt.exp & 63) as u32) << 24;
    let frac_bits = (flt.frac >> 40) as u32;

    (Word(flt.signbit | exp_bits | frac_bits), overflow)
}

fn flt_frac_overflow(mut flt: RawFlt) -> RawFlt {
    flt.frac = (flt.frac >> 6) | (1 << 58);
    flt.exp += 1;
    flt
}

fn flt_round(mut flt: RawFlt) -> RawFlt {
    /// `Byte::MAX/2` into the 5th byte represented by u64.
    const TAIL_HALF: u64 = 32 << 34;
    const TAIL_MASK: u64 = (1 << 40) - 1;
    const HEAD_ONE: u64 = 1 << 40;

    let tail = flt.frac & TAIL_MASK;
    let head = flt.frac & !TAIL_MASK;

    // Round down if the tail is less than half, or on a tie when the head is already odd.
    if tail < TAIL_HALF || (tail == TAIL_HALF && (head & HEAD_ONE != 0)) {
        flt.frac = head;
    } else {
        // Here we round up.
        let (new_frac, overflow) = head.overflowing_add(HEAD_ONE);

        flt.frac = new_frac;
        if overflow {
            // Recurses at most twice.
            return flt_round(flt_frac_overflow(flt));
        }
    }

    flt
}

fn flt_prenorm(mut flt: RawFlt) -> RawFlt {
    if flt.frac == 0 {
        flt.exp = 0;
        return flt;
    }

    let shift = match flt.frac.leading_zeros() {
        0..6 => 0,
        6..12 => 1,
        12..18 => 2,
        18..24 => 3,
        24..30 => 4,
        30..36 => 5,
        36..48 => 6,
        _ => unreachable!(),
    };

    flt.exp -= shift;
    flt.frac <<= 6 * shift;
    flt
}

fn flt_norm(flt: RawFlt) -> RawFlt {
    flt_round(flt_prenorm(flt))
}

fn flt_add(u: RawFlt, mut v: RawFlt) -> RawFlt {
    debug_assert!(u.exp >= v.exp);

    let exp_diff = u.exp - v.exp;
    if exp_diff >= FLT_DIGITS + 2 {
        return u;
    }

    v.frac >>= 6 * exp_diff;

    if u.signbit == v.signbit {
        let (frac, overflow) = u.frac.overflowing_add(v.frac);
        let w = RawFlt { frac, ..u };

        if overflow { flt_frac_overflow(w) } else { w }
    } else if u.frac >= v.frac {
        RawFlt { frac: u.frac - v.frac, ..u }
    } else {
        RawFlt { frac: v.frac - u.frac, signbit: v.signbit, ..u }
    }
}

fn flt_cmp(u: RawFlt, v: RawFlt, epsilon: u64) -> Ordering {
    debug_assert!(u.exp >= v.exp);

    // w = v - u, with the larger exponent first, as `flt_add` needs.
    let w = flt_add(flt_neg(u), v);

    // The tolerance is relative to the larger exponent and less than one. A difference that carried
    // into a higher exponent is at least one there, so it is never within it.
    if w.exp == u.exp && w.frac <= epsilon {
        Ordering::Equal
    } else if w.signbit == 0 {
        Ordering::Less
    } else {
        Ordering::Greater
    }
}

/// MIX floating point addition.
pub fn fadd(ra: Word, v: Word) -> (Word, bool) {
    let u = flt_prenorm(flt_unpack(ra));
    let v = flt_prenorm(flt_unpack(v));
    let w = if u.exp >= v.exp { flt_add(u, v) } else { flt_add(v, u) };

    flt_pack(flt_norm(w))
}

/// MIX floating point subtraction.
pub fn fsub(ra: Word, v: Word) -> (Word, bool) {
    fadd(ra, v.const_neg())
}

/// MIX floating point multiplication.
pub fn fmul(ra: Word, v: Word) -> (Word, bool) {
    let u = flt_prenorm(flt_unpack(ra));
    let v = flt_prenorm(flt_unpack(v));

    let signbit = u.signbit ^ v.signbit;
    let exp = u.exp + v.exp - FLT_BIAS;
    let frac = (u.frac >> 32) * (v.frac >> 32);
    let w = RawFlt { signbit, frac, exp };

    flt_pack(flt_norm(w))
}

/// MIX floating point division.
pub fn fdiv(ra: Word, v: Word) -> (Word, bool) {
    let u = flt_prenorm(flt_unpack(ra));
    let v = flt_prenorm(flt_unpack(v));

    if v.frac == 0 {
        // Return garbage, but do not set overflow.
        return (Word::POS_ZERO, false);
    }

    let signbit = u.signbit ^ v.signbit;
    let exp = u.exp - v.exp + FLT_BIAS + 1;
    // The quotient is a fraction like its operands, so it is computed with 64 more bits. It is
    // less than one, as `u` is divided by the byte size first.
    let dividend = u128::from(u.frac >> 6) << 64;
    let divisor = u128::from(v.frac);
    // A remainder keeps the quotient from looking like a tie when it is rounded.
    let frac = (dividend / divisor) as u64 | u64::from(dividend % divisor != 0);
    let w = RawFlt { signbit, frac, exp };

    flt_pack(flt_norm(w))
}

/// MIX fixed point to floating point conversion.
pub fn flot(ra: Word) -> (Word, bool) {
    let signbit = ra.mask_sign();
    let frac = (ra.mask_value() as u64) << 34;
    let exp = FLT_BIAS + 5;

    flt_pack(flt_norm(RawFlt { signbit, frac, exp }))
}

/// MIX floating point comparison.
pub fn fcmp(ra: Word, v: Word, epsilon: Word) -> Ordering {
    let u = flt_prenorm(flt_unpack(ra));
    let v = flt_prenorm(flt_unpack(v));
    let e = (epsilon.mask_value() as u64) << 34;

    if u.exp >= v.exp { flt_cmp(u, v, e) } else { flt_cmp(v, u, e).reverse() }
}

/// MIX floating point to fixed point conversion.
///
/// This behaves in the manner of the MIX `FIX` operation with `ra` as rA. The number is rounded to
/// the nearest integer, and a number halfway between two integers is rounded to the odd one. The
/// sign of `ra` is retained, even if the result is zero.
///
/// Returns the output and whether an overflow occurred, in order. On overflow the output is `ra`.
///
/// # Examples
///
/// ```
/// use mixlib::{word, num::machine};
///
/// let (two, _) = machine::flot(word!(2));
/// let (five, _) = machine::flot(word!(5));
/// let (two_and_a_half, _) = machine::fdiv(five, two);
/// let (new_ra, overflow) = machine::fix(two_and_a_half);
///
/// assert_eq!(new_ra, word!(3));
/// assert_eq!(overflow, false);
/// ```
pub fn fix(ra: Word) -> (Word, bool) {
    let u = flt_prenorm(flt_unpack(ra));
    // With this exponent the last byte of the fraction holds the units.
    let shift = FLT_BIAS + FLT_DIGITS - u.exp;

    let value = match shift {
        // Move the units to where `flt_round` rounds.
        1.. => {
            let frac = u.frac.unbounded_shr(6 * shift as u32);

            flt_round(RawFlt { frac, ..u }).frac >> 40
        }
        // A normalized fraction has room for only one more byte in a word.
        -1..=0 => (u.frac >> 40) << (6 * -shift),
        _ => return (ra, true),
    };

    (Word(u.signbit | value as u32), false)
}

/// MIX shift left AX binary.
pub fn slb(ra: Word, rx: Word, bits: u32) -> (Word, Word) {
    unpack_udword(ra.mask_sign(), rx.mask_sign(), pack_udword(ra, rx).unbounded_shl(bits))
}

/// MIX shift right AX binary.
pub fn srb(ra: Word, rx: Word, bits: u32) -> (Word, Word) {
    unpack_udword(ra.mask_sign(), rx.mask_sign(), pack_udword(ra, rx).unbounded_shr(bits))
}

#[cfg(test)]
#[cfg_attr(coverage_nightly, coverage(off))]
mod tests {
    use super::*;
    use crate::word;

    fn float(value: i32) -> Word {
        flot(Word::try_from(value).unwrap()).0
    }

    /// `exp<<24 | fraction`, with the fraction's first byte at bit 18.
    fn flt(exp: u32, frac: u32) -> Word {
        Word::try_from(((exp << 24) | frac) as i32).unwrap()
    }

    #[test]
    fn ties_round_to_the_odd_neighbour() {
        let one = flt(33, 1 << 18);
        let half_ulp = flt(29, 32 << 18);

        // 1 + half a unit: 1.000000 is even, so round up.
        assert_eq!(fadd(one, half_ulp).0, flt(33, (1 << 18) | 1));
        // (1 + 1 unit) + half a unit: already odd after truncation, so it stays.
        assert_eq!(fadd(flt(33, (1 << 18) | 1), half_ulp).0, flt(33, (1 << 18) | 1));
    }

    #[test]
    fn fdiv_divides() {
        for (u, v, quotient) in [(6, 2, 3), (-6, 2, -3), (1000, 8, 125), (7, 7, 1), (0, 5, 0)] {
            assert_eq!(fdiv(float(u), float(v)), (float(quotient), false), "{u} / {v}");
        }

        // Neither of these is exact. In base 64 a third is .21 21 21 21 21..., which rounds down,
        // and two thirds is .42 42 42 42 42..., which rounds up.
        for (u, fraction) in [(1, [21, 21, 21, 21]), (2, [42, 42, 42, 43])] {
            let [b1, b2, b3, b4] = fraction.map(|byte: u8| Byte::try_from(byte).unwrap());
            let exponent = Byte::try_from(32_u8).unwrap();
            let quotient = Word::from_sign_bytes(Sign::Plus, [exponent, b1, b2, b3, b4]);

            assert_eq!(fdiv(float(u), float(3)), (quotient, false), "{u} / 3");
        }
    }

    #[test]
    fn fcmp_compares_numbers_of_different_magnitudes() {
        // 1, 64 and 4096 each have their own exponent, and 100000 is further away still.
        let values = [-100_000, -4096, -64, -1, 0, 1, 63, 64, 4096, 100_000];

        for u in values {
            for v in values {
                let ordering = fcmp(float(u), float(v), Word::POS_ZERO);

                assert_eq!(ordering, u.cmp(&v), "{u} <=> {v}");
            }
        }
    }

    #[test]
    fn fcmp_scales_the_tolerance_by_the_larger_number() {
        // Half the largest fraction: numbers that differ by less than half of the larger one's
        // magnitude, taken as a power of 64, are equal.
        let half = Word::try_from(1 << 29).unwrap();

        assert_eq!(fcmp(float(64), float(63), half), Ordering::Equal);
        assert_eq!(fcmp(float(63), float(64), half), Ordering::Equal);
        // The difference carries into a higher exponent than either number has.
        assert_eq!(fcmp(float(40), float(-40), half), Ordering::Greater);
        assert_eq!(fcmp(float(-40), float(40), half), Ordering::Less);
    }

    #[test]
    fn fix_rounds_to_the_nearest_integer_with_ties_to_odd() {
        let half = |n: i32| fdiv(float(n), float(2)).0;
        let int = |n: i32| Word::try_from(n).unwrap();

        for (input, expected) in [
            (float(0), 0),
            (float(7), 7),
            (float(-7), -7),
            (half(5), 3),
            (half(7), 3),
            (half(-5), -3),
            (fdiv(float(1), float(3)).0, 0),
            (fdiv(float(8), float(3)).0, 3),
        ] {
            assert_eq!(fix(input), (int(expected), false), "{input:?}");
        }

        let negative_zero = flot(Word::NEG_ZERO).0;

        assert_eq!(fix(negative_zero).0, Word::NEG_ZERO);
    }

    #[test]
    fn fix_rounds_numbers_below_one() {
        let half = fdiv(float(1), float(2)).0;

        // Zero is even, so half rounds away from it.
        assert_eq!(fix(half), (Word::try_from(1).unwrap(), false));
        assert_eq!(fix(half.const_neg()), (Word::try_from(-1).unwrap(), false));
        // The sign survives rounding to zero, even from the smallest exponent.
        assert_eq!(fix(flt(0, 1 << 18).const_neg()), (Word::NEG_ZERO, false));
    }

    #[test]
    fn fix_of_too_large_a_number_sets_overflow_and_keeps_ra() {
        let huge = flt(63, 1 << 18);

        assert_eq!(fix(huge), (huge, true));

        // The largest number which fits, and the smallest which does not.
        let fits = flt(37, (1 << 24) - 1);
        let too_large = flt(38, 1 << 18);

        assert_eq!(fix(fits), (Word::try_from((1 << 30) - 64).unwrap(), false));
        assert_eq!(fix(too_large), (too_large, true));
    }

    /// Shifting around the ten bytes of rA and rX only comes full circle after ten.
    #[test]
    fn circular_shifts_by_five_bytes_swap_the_words() {
        let ra = Word::try_from(1).unwrap();
        let rx = Word::try_from(2).unwrap();

        for bytes in [5, 15] {
            assert_eq!(slc(ra, rx, bytes), (rx, ra), "slc {bytes}");
            assert_eq!(src(ra, rx, bytes), (rx, ra), "src {bytes}");
        }

        for bytes in [0, 10] {
            assert_eq!(slc(ra, rx, bytes), (ra, rx), "slc {bytes}");
            assert_eq!(src(ra, rx, bytes), (ra, rx), "src {bytes}");
        }

        assert_eq!(slc(ra, rx, 6), src(ra, rx, 4));
    }

    #[test]
    fn float_to_f64_is_exact_at_every_exponent() {
        assert_eq!(float_to_f64(flt(33, 1 << 18)), 1.0);

        let mut expected = 1.0;
        for e in 33..=63 {
            assert_eq!(float_to_f64(flt(e, 1 << 18)), expected, "exponent {e}");
            expected *= 64.0;
        }
        let mut expected = 1.0;
        for e in (0..=33).rev() {
            assert_eq!(float_to_f64(flt(e, 1 << 18)), expected, "exponent {e}");
            expected /= 64.0;
        }
        assert_eq!(float_to_f64(flt(33, (1 << 18) | 1).const_neg()), -(1.0 + 1.0 / 262144.0));
    }

    #[test]
    fn ties_round_to_odd_in_flot_and_fdiv() {
        let odd = (flt(37, (1 << 18) | 1), false);
        assert_eq!(flot(word!(16777248)), odd);
        assert_eq!(flot(word!(16777312)), odd);

        let odd = (flt(40, (1 << 18) | 1), false);
        assert_eq!(fdiv(flt(40, (2 << 18) | 1), float(2)), odd);
        assert_eq!(fdiv(flt(40, (2 << 18) | 3), float(2)), odd);
    }

    #[test]
    fn fix_normalizes_its_operand_first() {
        assert_eq!(fix(flt(34, 1 << 12)), (word!(1), false));
        assert_eq!(fix(flt(36, 32)), (word!(32), false));
    }
}
