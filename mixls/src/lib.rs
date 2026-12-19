//! A language server for the MIX assembly language (MIXAL).

#![cfg_attr(coverage_nightly, feature(coverage_attribute))]
// The `LanguageServer` trait requires every handler to be `async`, including those that never
// need to await anything.
#![allow(clippy::unused_async, clippy::unused_async_trait_impl)]

use std::sync::Arc;
use std::time::Duration;

use tokio::io::{AsyncRead, AsyncWrite};
use tokio::sync::Notify;
use tower_lsp_server::{LspService, Server};

use crate::session::Watch;

mod backend;
mod constants;
mod document;
mod log;
mod session;

pub mod client;
pub mod settings;

pub use backend::Backend;

/// How long running handlers have to finish once the session is over.
const GRACE: Duration = Duration::from_secs(1);

/// Serves the language server protocol over `input` and `output` until the client disconnects or
/// asks the server to exit.
pub async fn serve<I, O>(input: I, output: O)
where
    I: AsyncRead + Unpin,
    O: AsyncWrite,
{
    let ended = Arc::new(Notify::new());
    let (service, socket) = LspService::new(Backend::new);
    let server = Server::new(Watch::new(input, ended.clone()), output, socket)
        .serve(Watch::new(service, ended.clone()));
    let abandon = async {
        ended.notified().await;
        tokio::time::sleep(GRACE).await;
    };

    tokio::select! {
        () = server => {}
        () = abandon => {}
    }
}
