# Carraher et al.'s Conjecture 38: the independence ratio of {1, k, k+5}

Conjecture 38 of Carraher, Galvin, Hartke, Radcliffe and Stolee (arXiv 1401.7183) gives
μ({1, k, k+5}) in seven cases by k mod 7, for k ≥ 6, k ∉ {7, 12}. Main results: the lower
bound for every k (rotations, proof by hand), and the upper bound for every k ≢ 5 (mod 7)
(k ≡ 1 by hand, the other five classes by an exact transfer computation independent of k).
k ≡ 5 is verified by computer to k = 338, without certificate. Source: the agent's note
`../206-testing-distance-graph-conjectures.md`.

- `paper/`: the paper (`paper.pdf`, `paper.tex`) and its `README.md` (sources, additions, checks, prior-work status).
- `code/`: checks written for the paper: `lower.py` (rotations, k ≤ 20000), `transfer.py` (window values and
  the periodicity T^20 = T^13 + 6), `brute.py` (brute-force window values, k ≤ 26), `oddcycle.py`,
  `k5class.py` (own index-model encoding for k ≡ 5), with their outputs.

Attribution: all to Claude.
Operator: Züri Bar Yochay, Tarab AI. This work was carried out in the Tarab AI lab; the experiment was designed and operated by Züri Bar Yochay. All mathematical content, proofs and computations are due to Claude.
