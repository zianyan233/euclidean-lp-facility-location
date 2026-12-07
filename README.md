# Unrestricted Randomized Bounds for Euclidean Facility Location under Lp Social Cost

Yuanhongde Wang · 2026 · [ORCID 0009-0002-0915-1481](https://orcid.org/0009-0002-0915-1481) · [Read the preprint (PDF)](paper/main.pdf)

[![DOI](https://zenodo.org/badge/DOI/10.5281/zenodo.24922330.svg)](https://doi.org/10.5281/zenodo.24922330)

Each agent minimizes expected Euclidean distance to the facility. The planner evaluates the expected realized $L_p$ norm of those distances. The two-agent optimum is exact for every exponent and every positive finite dimension. The lower bounds allow arbitrary labeled strategyproof-in-expectation rules, including rules that depend on absolute coordinates.

## Two-agent spectrum

Write $D=2^{1-1/p}$, with $D=2$ at $p=\infty$.

| Dimension | Range | Exact optimum | Attaining mechanism |
| --- | --- | --- | --- |
| $d=1$ | All $1\le p\le\infty$ | $(1+D)/2$ | Centroid random dictatorship (CRD) |
| $d\ge2$ | $1\le D\le5/3$ | $(1+D)/2$ | CRD |
| $d\ge2$ | $5/3<D<\sqrt{2}+1/2$ | $(8D-4+\sqrt{8(2-D)(D+1)})/9$ | Random dictatorship mixed with a perpendicular-bisector sphere lottery |
| $d\ge2$ | $\sqrt{2}+1/2\le D\le2$ | $\sqrt{2}$ | Square lottery in the plane, full-radius orthogonal sphere lottery in higher dimensions |

## Three agents and population bounds

| Setting | Result |
| --- | --- |
| Three planar agents, $p=2$ | $739/625=1.1824\le R^*_{3,2}<1.198790$. The lower bound uses a 1:2 replicated pair and 13 Bernstein rectangles. The upper bound mixes uniformly rotated coordinate-wise median (URCM) at weight $23/343$ with CRD. Its ratio is within $0.000003$ of the best fixed CRD/URCM mixture. |
| Three planar agents, $p=1$ | Every randomized strategyproof mechanism exceeds $20017/20000=1.00085$ on one of two integral triples. The exact unrestricted three-agent optima at both $p=1$ and $p=2$ remain open. |
| Every finite dimension, $p=2$ | CRD attains the optimum $A=(1+\sqrt{2})/2$ at each even $n\ge2$ and uniformly over $n$. For odd $n\ge3$, the lower bound is $A\sqrt{n/(2\lceil n/2\rceil)}$. |
| Every finite dimension, $p=4$ | CRD has ratio at most $13962211151/10^{10}<7/5$ for all $n\ge3$. In the plane, a mixture with one percent URCM has uniform ratio below $7/5$. |

Chan, Lin, and Wang analyze CRD and URCM. Song establishes the exact population-uniform URCM ratio for $1<p<2$. The present paper determines the unrestricted two-agent optimum and bounds the three-agent optimum. [Chan, Lin, and Wang, v2](https://arxiv.org/abs/2606.08621v2) · [Song](https://arxiv.org/abs/2609.18152)

At maximum cost, Nguyen, Perotin, and Simon give the square lottery and a lower bound under similarity invariance. Gomes, Klumper, Schäfer, and Schlöter give the full-radius orthogonal sphere mechanism. Finite averaging here gives an unrestricted lower bound, and the finite-exponent analysis identifies the transition points, intermediate radius and mixing probability. [Nguyen, Perotin, and Simon, v1](https://arxiv.org/abs/2609.05132v1) · [Gomes, Klumper, Schäfer, and Schlöter, v1](https://arxiv.org/abs/2607.20196v1)

## Reproduction

Run the standard-library Python verifier from the repository root. A successful comparison produces no output.

```sh
export OPENBLAS_NUM_THREADS=1
set -o pipefail
python3 -B scripts/verify.py | diff -u scripts/results.txt -
```

The Bernstein certificate covers the full normalized outcome domain. The 2,048-interval calculation covers every planar triple, including singular and repeated-report profiles. Separate checks reproduce the two-profile sum-cost bound and the fourth-moment estimate. [Verifier](scripts/verify.py) · [Exact certificates](scripts/certificates.py) · [Recorded output](scripts/results.txt)

The Lean development proves the analytic power-mean chord, the endpoint reduction, and selected scalar inequalities. The paper gives the averaging, strategyproofness, replication, and geometric proofs. The following command uses the existing Mathlib environment for this build. [Lean source](lean/EuclideanLpFacility.lean) · [Axiom reports](lean/verification.log)

```sh
PATH="$HOME/.elan/bin:$PATH" lake --dir "$HOME/open-math-agents/.oma/formal-conjectures" env lean lean/EuclideanLpFacility.lean
```

Build the PDF from the repository root with pdfLaTeX and BibTeX. [Manuscript](paper/main.tex) · [Bibliography](paper/references.bib) · [Build status](BUILD_STATUS.txt)

```sh
cd paper && pdflatex -halt-on-error main.tex && bibtex main && pdflatex -halt-on-error main.tex && pdflatex -halt-on-error main.tex
```

## Citation and licenses

Cite Yuanhongde Wang (2026), *Unrestricted Randomized Bounds for Euclidean Facility Location under Lp Social Cost*, DOI: [`10.5281/zenodo.24922330`](https://doi.org/10.5281/zenodo.24922330). [Citation metadata](CITATION.cff) · [Zenodo metadata](.zenodo.json)

The code, scripts and Lean development use the MIT License. The manuscript, PDF and other materials in `paper/` use Creative Commons Attribution 4.0 International (CC BY 4.0). [Code license](LICENSE) · [Paper license](paper/LICENSE)
