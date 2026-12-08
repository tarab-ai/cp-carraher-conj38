# Lean formalisation: Conjecture 38 of Carraher et al. ({1, k, k+5})

Lean 4.36.0, Mathlib v4.36.0. Build: `lake exe cache get && lake build`, then
`lake env lean Axioms.lean` prints the axioms. No `sorry`, no `native_decide`, no added axioms:
every main theorem depends only on `propext`, `Classical.choice`, `Quot.sound`.

Build cost: the four `Conj38/Check*.lean` files evaluate the transfer computation in the
kernel (`decide +kernel`), about 2.5 minutes each and 12–13 GB of memory at peak. They import
each other in a chain so that they build one after another; the rest builds in about a minute.

## Conventions

Sets are subsets of ℤ. `DFree D A`: no two elements of `A` differ by an element of `D`.
`Dk k = {1, k, k+5}`. `cnt A N = |A ∩ [0, N)|` (`cnt_eq_ncard`). `UpperDensityLE A c` is the
ε-form of `limsup |A ∩ [0,N)|/N ≤ c`. `cval k` is the conjectured value, by `k mod 7`, as in
the paper's statement of Conjecture 38.

## Main results

| Paper | Lean |
|---|---|
| Conjecture 38 for every k ≥ 6, k ∉ {7, 12} (all seven classes, including k ≡ 5) | `conjecture38`: upper density ≤ c(k) for every D-free set, and a D-free set with density → c(k) |
| Upper bound μ ≤ c(k), every k ≥ 6 (also k = 7, 12) | `upper_bound` |
| Theorem 2, short form c(k) = ⌊3w/7⌋/w, resp. ⌊3w′/7⌋/w′ | `cval_short` |
| Lemma 7, rotation sets are D-free | `rot_free`; `rot_iff_fract` (R = {n : {nα} < c}) |
| Theorem 3, lower bound (both cases of the proof, incl. gcd(6j+5, 14j+11) = 1) | `lower_bound`, `rot_free_main`, `rot_free_three`, `coprime_three`; exact counts `cnt_rot_self`, `cnt_rot_mul` |
| κ(D_k) ≥ c(k) via a rotation of the form {n : {nα} < c(k)} | `kappa_form` |
| Lemma 8, window averaging (weighted form) | `cnt_le_window`, `upperDensity_of_window`, `upperDensity_of_window1` |
| Proposition 10, μ ≤ 3/7 for every k ≥ 1 (7-cycles) | `seven_cycle` |
| Proposition 11, window values f_k(2w), f_k(2k+5): bound and attainment | `window2w`, `window2k5`, `window_values` |
| k ≡ 5 (mod 7): weighted window \|A∩[5,2w)\| + \|A∩[w,w+5)\| ≤ 2⌊3w/7⌋ | `window2w_weighted` |
| Remark 5.1: 5-cycle at k = 10 gives μ(D₁₀) ≤ 2/5 = c(10) | `five_cycle_k10`, `cval_ten`, `five_cycle_ten` |
| Remark 5.1: no odd closed walk of length ≤ 5 for k ≥ 11 (arithmetic form) | `no_short_odd_cycle` |
| Remark 5.2: rotation for Conjecture 39 at k = 50, density 25/58 < 22/51 | `conj39_k50` |

## How the upper bound is proved

Write `n = k+5` and the integer `x + rn + i` as cell `(r, i)`. A column `i` holds at most one
of `(0,i)`, `(1,i)`, so it is `0`, top or bottom (`col`). The windows of the paper are
columns `0..n-1` of rows 0 and 1 plus two cells of row 2 (window 2w), or row 0 plus columns
`0..k-1` of row 1 (window 2k+5). Columns 0–6 (and the row-2 cells, or the last five row-0
cells) are the *start block*; columns 7 onwards are the *bulk*, where every constraint joins
columns at most 5 apart and does not depend on k.

* `Compute.lean`: the bulk transfer `runA` on the 243 states of five columns, a packed version
  `run` for the kernel, and the finite check `checkStart s₀` for each of the 99 admissible
  start states s₀: the periodicity T²⁰ ≤ T¹³ + 6 on the row of s₀, and the window bounds for
  the bulk lengths m = k − 2 ∈ {4,…,19} (window 2w, classes ≢ 3, 5), m ∈ {10, 17} (weighted
  window, k ≡ 5), m = k − 7 ∈ {3, 10, 17} (window 2k+5, k ≡ 3).
* `Check0..3.lean`: `checkStart s₀ = true` for all 99 states, by kernel evaluation.
* `Transfer.lean`: correctness of the packed tables (`eget_run`), the dynamic-programming
  soundness (`dp_sound`), and the periodicity T^{m+7q} ≤ T^m + 6q for m ≥ 13 (`runA_per`).
* `Certificate.lean`: unpacking the checks (`bound_of_chk`, `best2w_spec`, `best2k5_spec`).
* `Window.lean`, `Upper.lean`: the constraints a D-free set imposes on its columns, the window
  sums as column sums, and the window theorems for all k.

Only an upper bound T^{m+7} ≤ T^m + 6 is needed (not the equality the paper states), and the
transfer is checked from bulk length 0, so k = 6 needs no separate brute force.

## Not formalised

* Section 4 of the current draft (first-return lemma, the index-model / CP-SAT runs for
  k ≡ 5 up to 338, and the "fixed windows fail" solver data). These are superseded by
  `window2w_weighted`, which proves the class k ≡ 5 for every k.
* The rest of Remark 5.2 (upper bounds and the failure of Conjecture 39 in its other
  classes): quoted from the research notes in the paper, not proved there.
* The paper defines μ with counts on [−N, N]; here counts are on [0, N), as the paper
  allows ("one may equally use upper density on {0,1,2,…}"). The upper bound is proved for
  every D-free subset of ℤ.
