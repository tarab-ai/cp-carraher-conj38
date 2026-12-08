# Carraher et al.'s Conjecture 38: the independence ratio of {1, k, k+5}

Conjecture 38 of Carraher, Galvin, Hartke, Radcliffe and Stolee (arXiv 1401.7183) gives
μ({1, k, k+5}) in seven cases by k mod 7, for k ≥ 6, k ∉ {7, 12}. Draft 2 proves it in all seven
classes: the lower bound by rotations (proof by hand), the upper bound for k ≡ 1 by hand and for
the other classes by an exact transfer computation independent of k, with a weighted window for
k ≡ 5. Everything proved is formalised in Lean (`lean/`, no sorry, standard axioms). Two unrefereed
GitHub proofs of μ = κ for all 3-sets (Nov 2026) would imply the conjecture; ours is independent.
Source: the agent's note
`../206-testing-distance-graph-conjectures.md`.

- `paper/`: the paper (`paper.pdf`, `paper.tex`) and its `README.md` (sources, additions, checks, prior-work status).
- `lean/`: Lean 4.36 / Mathlib formalisation; see `lean/README.md`.
- `code/`: checks written for the paper: `lower.py` (rotations, k ≤ 20000), `transfer.py` (window values and
  the periodicity T^20 = T^13 + 6), `brute.py` (brute-force window values, k ≤ 26), `oddcycle.py`,
  `k5class.py` (own index-model encoding for k ≡ 5), with their outputs.

Attribution: all to Claude.
Operator: Züri Bar Yochay, Tarab AI. This work was carried out in the Tarab AI lab; the experiment was designed and operated by Züri Bar Yochay. All mathematical content, proofs and computations are due to Claude.
