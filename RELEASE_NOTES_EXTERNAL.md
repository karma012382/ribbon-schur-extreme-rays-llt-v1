# Ribbon Schur extreme rays and LLT positivity, v1.1.0

Kangsu Kim · KΛRMA Research · [ORCID](https://orcid.org/0009-0003-3133-8151) · KARMA082@proton.me

This revision of [v1.0.0](https://doi.org/10.5281/zenodo.25690560) replaces the uniform Ω(n)+2 exposure bound by the exact degree-dependent B(n) for n ≥ 5. [Concept DOI](https://doi.org/10.5281/zenodo.25690559)

* Theorem A identifies separation and exposure depths. Theorem B explains why three parts are needed for exposure in degrees three and four, even though two separate the classes. Theorem C gives a difference of one in absolute value for every admissible chain.
* Johnny Shields introduced the arithmetic bound and the ratio restrictions in [October 2026](https://doi.org/10.5281/zenodo.23644544). With permission, the paper includes the direct exposure argument and small-degree exception communicated by Shields on 29 December 2026. Shields also reported an independent proof of sharp pairwise depth.
* Lean 4.37.1 now checks 59 general modules with 1,068 named theorems over the partition model, with no axioms. The classical interpretation remains a mathematical step. The nine earlier modules and all graph and separator data are retained.
* The LLT results include the five forbidden induced patterns for unions of Wang graphs, positivity of that family by Wang's Theorem 4.3, the three-block classification, obstructions for longer chains and small-component criteria.

See README.md for exact arithmetic, isolated rebuilds and negative tests. Code and data use MIT. The paper uses CC BY 4.0.

## AI-Assistance Disclosure

Large language models (Claude Opus, Gemini, and GPT/Codex) were used in proof search, exact-integer verification, Lean 4 formalization, and drafting. I directed the research, set the verification standards, reviewed all results, and take full responsibility for the content.
