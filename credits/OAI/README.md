# OpenAI inputs used in this project

The 1,009 modules under `src/OAI/` derive from [OpenAI's Lean development](https://github.com/openai/math/tree/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI). The upstream revision is `0a7d702ba75db81ba09de7600adeefcd637588c1`. See [LICENSE](LICENSE) for Apache 2.0 terms. The original notices in the sources are retained.

This distribution selects a subset of the earlier Lean 4.34.1 vendor tree. Changes across its history include headers, module visibility and adaptations to Lean and Mathlib 4.37.0-rc1. The module mapping and historical source fingerprints are in `origin/OAI-M.tsv` and `origin/port.tsv`. For the files actually shipped, use the current hashes in `SOURCE_MAP.tsv`. The final conversion of 59 AEGIS files left these OAI inputs unchanged.

The proofs rely substantially on this work. Examples include arithmetic tensor geometry, the finite comparison, Gaussian input, the continuation of Dedekind zeta functions and Frobenius analysis. The AEGIS target proofs do not invoke the upstream final RH, GRH or ERH declarations. This distinction describes dependency structure and conveys no claim to independent discovery of the underlying method.
