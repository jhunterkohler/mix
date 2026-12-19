//! Notices when the client's session is over.
//!
//! The transport waits for every running handler before it stops. A handler waiting for the client
//! to answer a request would then keep the server running forever once the client is gone, so the
//! end of the session is detected here, both when the input ends and on the `exit` notification.

use std::io;
use std::pin::Pin;
use std::sync::Arc;
use std::task::{Context, Poll};

use tokio::io::{AsyncRead, ReadBuf};
use tokio::sync::Notify;
use tower_lsp_server::jsonrpc::Request;
use tower_service::Service;

/// Wraps the input or the service of a server, and notifies `ended` when the session is over.
pub struct Watch<T> {
    inner: T,
    ended: Arc<Notify>,
}

impl<T> Watch<T> {
    pub fn new(inner: T, ended: Arc<Notify>) -> Self {
        Self { inner, ended }
    }
}

impl<T: AsyncRead + Unpin> AsyncRead for Watch<T> {
    fn poll_read(
        mut self: Pin<&mut Self>,
        cx: &mut Context<'_>,
        buf: &mut ReadBuf<'_>,
    ) -> Poll<io::Result<()>> {
        let filled = buf.filled().len();
        let had_room = buf.remaining() > 0;
        let poll = Pin::new(&mut self.inner).poll_read(cx, buf);

        match &poll {
            Poll::Ready(Ok(())) if had_room && buf.filled().len() == filled => {
                self.ended.notify_one();
            }
            Poll::Ready(Err(_)) => self.ended.notify_one(),
            _ => {}
        }

        poll
    }
}

impl<T: Service<Request>> Service<Request> for Watch<T> {
    type Response = T::Response;
    type Error = T::Error;
    type Future = T::Future;

    fn poll_ready(&mut self, cx: &mut Context<'_>) -> Poll<Result<(), Self::Error>> {
        self.inner.poll_ready(cx)
    }

    fn call(&mut self, request: Request) -> Self::Future {
        let exiting = request.method() == "exit";
        let future = self.inner.call(request);

        if exiting {
            self.ended.notify_one();
        }

        future
    }
}
