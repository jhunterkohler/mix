//! A language server for the MIX assembly language (MIXAL).

// The `LanguageServer` trait requires every handler to be `async`, including those that never
// need to await anything.
#![allow(clippy::unused_async, clippy::unused_async_trait_impl)]

use tokio::io::{AsyncRead, AsyncWrite};
use tower_lsp_server::{LspService, Server};

mod backend;
mod constants;
mod document;
mod keyword;
mod log;

pub mod client;
pub mod settings;

pub use backend::Backend;

/// Serves the language server protocol over `input` and `output` until the client disconnects or
/// asks the server to exit.
pub async fn serve<I, O>(input: I, output: O)
where
    I: AsyncRead + Unpin,
    O: AsyncWrite,
{
    let (service, socket) = LspService::new(Backend::new);
    Server::new(input, output, socket).serve(service).await;
}
