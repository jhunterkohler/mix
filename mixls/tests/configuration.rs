//! Tests of how the server asks for and receives configuration.

mod common;

use common::TestClient;
use serde_json::json;

#[tokio::test]
async fn pulls_configuration_when_the_client_supports_it() {
    let mut client =
        TestClient::initialized(json!({ "workspace": { "configuration": true } }), json!(null))
            .await;

    let request = client.server_request("workspace/configuration").await;

    assert_eq!(request.params["items"][0]["section"], "language-mixal");
}

#[tokio::test]
async fn does_not_pull_configuration_when_unsupported() {
    let mut client = TestClient::initialized(json!({}), json!(null)).await;

    client.request("shutdown", json!(null)).await.unwrap();

    assert!(client.server_requests.is_empty(), "{:?}", client.server_requests);
}

#[tokio::test]
async fn registers_for_configuration_changes_when_the_client_allows_it() {
    let mut client = TestClient::initialized(
        json!({ "workspace": { "didChangeConfiguration": { "dynamicRegistration": true } } }),
        json!(null),
    )
    .await;

    let registration = client.server_request("client/registerCapability").await;

    assert_eq!(
        registration.params["registrations"][0]["method"],
        "workspace/didChangeConfiguration"
    );
}

#[tokio::test]
async fn configuration_notifications_are_accepted_in_any_form() {
    let mut client =
        TestClient::initialized(json!({}), json!({ "codeLens": { "enable": true } })).await;

    for settings in [
        json!({ "language-mixal": { "inlayHints": { "address": true } } }),
        json!({ "inlayHints": { "word": true } }),
        json!(null),
        json!(42),
    ] {
        client.notify("workspace/didChangeConfiguration", json!({ "settings": settings })).await;
    }

    // The server must still be responsive after processing them all.
    client.shutdown().await;
}
