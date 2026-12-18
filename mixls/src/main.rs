#[tokio::main]
async fn main() {
    mixls::serve(tokio::io::stdin(), tokio::io::stdout()).await;
}
