//! A Debug Adapter Protocol server for MIX programs, speaking the protocol over stdin and stdout.
//!
//! A thread reads requests and hands them over a channel to the main thread, which handles them
//! and runs the program in slices whenever none is waiting.

#![cfg_attr(coverage_nightly, feature(coverage_attribute))]

use std::io::{self, Write};
use std::process::ExitCode;
use std::sync::mpsc::{self, Receiver, Sender, TryRecvError};
use std::thread;

use serde_json::Value;

use crate::protocol::Request;
use crate::session::{Flow, Session};
use crate::transport::read_message;

mod breakpoints;
mod execution;
mod inspect;
mod lifecycle;
mod protocol;
mod session;
mod transport;

/// Reads messages from stdin until it ends, or until a message cannot be read, which is sent on.
fn read_messages(messages: &Sender<io::Result<Value>>) {
    let mut stdin = io::stdin().lock();

    loop {
        match read_message(&mut stdin) {
            Ok(Some(message)) => {
                if messages.send(Ok(message)).is_err() {
                    return;
                }
            }
            Ok(None) => return,
            Err(error) => {
                let _ = messages.send(Err(error));
                return;
            }
        }
    }
}

/// Handles messages until the client disconnects or its stream ends.
fn serve<W: Write>(
    session: &mut Session<W>,
    messages: &Receiver<io::Result<Value>>,
) -> io::Result<()> {
    loop {
        let message = if session.is_running() {
            match messages.try_recv() {
                Ok(message) => message,
                Err(TryRecvError::Empty) => {
                    session.run_slice()?;
                    continue;
                }
                Err(TryRecvError::Disconnected) => return Ok(()),
            }
        } else {
            match messages.recv() {
                Ok(message) => message,
                Err(_) => return Ok(()),
            }
        };

        if let Some(request) = Request::from_message(message?)
            && session.handle(request)? == Flow::Exit
        {
            return Ok(());
        }
    }
}

fn main() -> ExitCode {
    let (sender, receiver) = mpsc::channel();
    thread::spawn(move || read_messages(&sender));

    let mut session = Session::new(io::stdout().lock());
    match serve(&mut session, &receiver) {
        Ok(()) => ExitCode::SUCCESS,
        Err(error) => {
            eprintln!("mixdap: {error}");
            ExitCode::FAILURE
        }
    }
}
