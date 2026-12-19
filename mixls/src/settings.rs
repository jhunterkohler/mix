//! User settings sent by the client.
//!
//! Settings live under the `language-mixal` section of the client's configuration. They reach the
//! server through `initializationOptions`, `workspace/didChangeConfiguration` and
//! `workspace/configuration`, always leniently: unknown or malformed values fall back to the
//! defaults rather than failing.

use serde::Deserialize;
use serde_json::Value;

/// The name of the configuration section holding the server's settings.
pub const SECTION: &str = "language-mixal";

/// All server settings. Optional editor features are off unless enabled.
#[derive(Clone, Debug, Default, PartialEq, Eq, Deserialize)]
#[serde(default, rename_all = "camelCase")]
pub struct Settings {
    /// Inlay hints shown inline in the source.
    pub inlay_hints: InlayHintSettings,
    /// Code lenses shown above lines.
    pub code_lens: CodeLensSettings,
}

/// Which inlay hints to show. All are off by default.
#[derive(Clone, Debug, Default, PartialEq, Eq, Deserialize)]
#[serde(default, rename_all = "camelCase")]
pub struct InlayHintSettings {
    /// Show the memory address each line is assembled to.
    pub address: bool,
    /// Show the encoded word each line assembles to.
    pub word: bool,
    /// Show the resolved value of symbols used in operands.
    pub symbol_values: bool,
}

impl InlayHintSettings {
    /// Whether any inlay hint is enabled.
    pub fn any(&self) -> bool {
        self.address || self.word || self.symbol_values
    }
}

/// Code lens settings. Off by default.
#[derive(Clone, Debug, Default, PartialEq, Eq, Deserialize)]
#[serde(default, rename_all = "camelCase")]
pub struct CodeLensSettings {
    /// Show reference counts above symbol definitions.
    pub enable: bool,
}

impl Settings {
    /// Reads settings from a JSON value, which is either the settings object itself or an object
    /// holding it under the [`SECTION`] key. Anything unusable yields the defaults.
    pub fn from_value(value: &Value) -> Self {
        let section = value.get(SECTION).unwrap_or(value);

        serde_json::from_value(section.clone()).unwrap_or_default()
    }
}

#[cfg(test)]
#[cfg_attr(coverage_nightly, coverage(off))]
mod tests {
    use serde_json::json;

    use super::*;

    #[test]
    fn defaults_have_every_optional_feature_off() {
        let settings = Settings::default();

        assert!(!settings.inlay_hints.any());
        assert!(!settings.code_lens.enable);
    }

    #[test]
    fn reads_the_settings_object_directly() {
        let settings = Settings::from_value(
            &json!({ "inlayHints": { "address": true }, "codeLens": { "enable": true } }),
        );

        assert!(settings.inlay_hints.address);
        assert!(!settings.inlay_hints.word);
        assert!(settings.code_lens.enable);
    }

    #[test]
    fn reads_the_settings_nested_under_the_section() {
        let settings = Settings::from_value(&json!({
            "language-mixal": { "inlayHints": { "word": true, "symbolValues": true } }
        }));

        assert!(settings.inlay_hints.word);
        assert!(settings.inlay_hints.symbol_values);
        assert!(!settings.inlay_hints.address);
    }

    #[test]
    fn malformed_values_fall_back_to_defaults() {
        for value in [json!(null), json!(7), json!("x"), json!({ "inlayHints": 3 })] {
            assert_eq!(Settings::from_value(&value), Settings::default(), "{value}");
        }
    }

    #[test]
    fn unknown_fields_are_ignored() {
        let settings =
            Settings::from_value(&json!({ "somethingNew": 1, "codeLens": { "enable": true } }));

        assert!(settings.code_lens.enable);
    }
}
