# Extreme rays of the ribbon Schur cone and positivity of unicellular LLT polynomials

We prove Conjecture 6.1 of Billera, Thomas and van Willigenburg (2006): the facets of the cone of F-positive symmetric functions of degree n are in bijection with the equivalence classes of compositions of n.

Kangsu Kim (KΛRMA Research)  
ORCID [0009-0003-3133-8151](https://orcid.org/0009-0003-3133-8151) · KARMA082@proton.me

[Paper](MANUSCRIPT.pdf) · [Readable text](MANUSCRIPT.md) · [LaTeX](MANUSCRIPT.tex) · [Verifier](verify.py)

## Part I. Extreme rays

In the class formulation there is one inequality per equivalence class. Hook coefficients force all nonzero summands to have equal length, so the signs in the complete homogeneous expansion agree. This is why the unsigned vectors in Proposition 6.6 suffice. The paper places the three original clauses next to the theorem. The classes identify equal ribbon functions, including factor reversals. Complementing cuts is a separate involution.

Johnny Shields (2026, Theorem 1.1) proved pairwise determination at length B(n) ≤ Ω(n)+2. Our result is exposure of all distinct coarsening vectors in the projection to lengths at most Ω(n)+2. Shields used positive parts of the original weight for pairs in Sections 4 and 5. The endpoint inequalities and two-valued counts here handle averages. His Theorems 1.3 and 7.6 give sharp pairs at n = 5 · 6^r. Our family attains each length d+4 for n = 7 · 3^(d+1), d ≥ 0. See [J. Shields, Short coarsenings determine ribbon Schur equivalence (2026)](https://doi.org/10.5281/zenodo.23644543).

## Part II. Unit interval graphs

The ordered forbidden words are 12110, 22210, 122110, 232210 and 323210. Requiring every component to be a Wang graph is equivalent to allowing disjoint unions of Wang graphs, including degenerate presentations. The graph criterion characterizes this family. Additional graphs can be ribbon positive.

A three-block clique chain is ribbon-Schur positive if and only if its middle clique is an edge. The positive direction is Victor Wang’s Theorem 4.3. Every chain with at least three blocks and all interior cliques of size at least three fails. The results also cover exact small-component criteria, persistent deficits and infinite path–triangle counterexamples. See [Victor Wang, Definition 4.1 and Theorem 4.3](https://arxiv.org/abs/2504.08187).

Formula (4) of the paper, which evaluates the three-shape test on a clique chain, requires at least two blocks. A single clique needs one additional term. Michael Kim established the three-shape inequality in Proposition 2.1. The case of three cliques with odd middle size follows from Theorem 2 of the earlier release. Section 7.1 of the paper treats two overlapping cliques, with area word (2,2,m−1,…,1,0). This graph passes exactly for m=5.

## Proof and certificate scope

The five forbidden ordered induced graphs characterize disjoint unions of Wang’s two-headed melting lollipops. The general proof of Conjecture 6.1, the uniform projection bound and the clique-chain and union theorems are mathematical arguments in the paper. The union proofs use explicit finite identities checked by integer arithmetic. Lean 4.37.1 checks 992 named theorems without axioms. Of these, 19 prove the forbidden-pattern equivalence in every order, 12 concern residual and deficit arithmetic, and 961 cover local cut and transport arguments, hook inequalities, a mixed example and the arithmetic of 935 separation certificates in degrees 9 to 11. The encoding of the finite data is verified separately.

The 961 include 935 separator rows, 11 cut lemmas, 5 transport lemmas, 8 hook and coefficient lemmas and 2 mixed-chain theorems. Part I contains the first 951, and the other 10 accompany the graph results. Each row of [degree 9](data/separators9.tsv), [degree 10](data/separators10.tsv) and [degree 11](data/separators11.tsv) separates one class. The verifier checks the 135, 272 and 528 representatives against every composition, a total of 714,496 pairings, and reconstructs every packed column and formula in the Lean sources.

The [graph data](data/explicit.json) cover 71 examples with 336 integer expansions for 31 graphs and separating forms for 40. The [transcript](data/EXPANSIONS.md) is checked byte for byte against all entries. The verifier also tests the five-pattern equivalence on 2,055 ordered graphs, the block criterion on 32,764 chains, and a joint inequality on an eleven-vertex example where the individual tests pass.

## Reproduction

Use Python 3.10 or newer with its standard library and the official Lean 4.37.1 toolchain. Install the toolchain with [elan](https://github.com/leanprover/elan). Run from a clean checkout or extraction. The file **lean-toolchain** selects the version. Install the matching release before running offline. The verifier locates leanchecker, leanexport and nanoda_bin in the Lean prefix or on PATH. No project libraries are required.

~~~sh
sha256sum -c SHA256SUMS.txt
python -I -B -X utf8 verify.py
python -I -B -X utf8 verify.py --force-fail
~~~

The full run prints **FloatOps=0** and **BAD=0 EXIT=0**. It computes the Schur coordinates from colorings, checks the data, builds each Init-only module twice in fresh temporary directories, checks each named theorem's axiom report and replays the module with leanchecker. It exports the named theorems with leanexport and runs nanoda with an empty permitted-axiom list in both directories. Both object and export hashes must agree. Three modules can run concurrently, with one Lean thread per process. Allow several minutes for the full run.

The negative run makes independent changes to test inputs, including one false assertion per Lean module. Success means that each change was rejected, the final line contains **All injected defects rejected** and the process returns **1**. An unexpected verification error returns **2**. Add **--integer-only** to either command to omit the Lean stage. The integrity check ignores the Git directory and .gitattributes, which is still covered by sha256sum. Keep generated files out of the checkout.

To rebuild the paper, copy MANUSCRIPT.tex to a separate directory and run pdflatex twice there with a fixed installation of the Latin Modern, AMS, geometry, xcolor, booktabs, microtype and hyperref packages. The source suppresses timestamps and trailer identifiers.

~~~sh
pdflatex -no-shell-escape -halt-on-error MANUSCRIPT.tex
pdflatex -no-shell-escape -halt-on-error MANUSCRIPT.tex
~~~

## Earlier work and licensing

[K. Kim (2026), version 1.0.0](https://doi.org/10.5281/zenodo.25680273) · [concept DOI](https://doi.org/10.5281/zenodo.25680272) · [tagged manuscript](https://github.com/karma012382/llt-ribbon-schur-cone-v1/blob/v1.0.0/MANUSCRIPT.md). This earlier work includes the classification through eight vertices. The present release is independently verifiable.

Code, data and Lean sources use MIT. The paper uses CC BY 4.0. See [LICENSE](LICENSE) and [CITATION.cff](CITATION.cff).

## AI declaration

Large language models (Claude Opus, Gemini, and GPT/Codex) were used in proof search, exact-integer verification, Lean 4 formalization, and drafting. I directed the research, set the verification standards, reviewed all results, and take full responsibility for the content.
