import Conj38.Basic
import Conj38.Compute
import Conj38.Transfer

/-!
# Columns of a `{1, k, k+5}`-free set

Fix `x ∈ ℤ` and `n = k + 5`. The integer `x + r n + i` (`0 ≤ i < n`) is the cell `(r, i)`.
`col A x n i ∈ {0,1,2}` records which of the cells `(0,i)`, `(1,i)` lie in `A`
(both cannot, since their difference is `n = k + 5`). This file proves the local constraints
the transfer computation uses, and writes the window counts as column sums.
-/

namespace Conj38

open Finset

/-- Column `i` at offset `x`: `1` if `x+i ∈ A`, `2` if `x+n+i ∈ A`. -/
noncomputable def col (A : Set ℤ) (x : ℤ) (n i : ℕ) : ℕ := ind A (x + i) + 2 * ind A (x + n + i)

theorem ind_le (A : Set ℤ) (y : ℤ) : ind A y ≤ 1 := by unfold ind; split_ifs <;> omega

set_option hygiene false in
/-- Tries every ordered pair of the membership hypotheses `h1 … h4` against `DFree`. -/
macro "dfc" hA:ident : tactic => `(tactic| first
  | exact ($hA).false h1 h2 (by push_cast; omega) | exact ($hA).false h2 h1 (by push_cast; omega)
  | exact ($hA).false h1 h3 (by push_cast; omega) | exact ($hA).false h3 h1 (by push_cast; omega)
  | exact ($hA).false h1 h4 (by push_cast; omega) | exact ($hA).false h4 h1 (by push_cast; omega)
  | exact ($hA).false h2 h3 (by push_cast; omega) | exact ($hA).false h3 h2 (by push_cast; omega)
  | exact ($hA).false h2 h4 (by push_cast; omega) | exact ($hA).false h4 h2 (by push_cast; omega)
  | exact ($hA).false h3 h4 (by push_cast; omega) | exact ($hA).false h4 h3 (by push_cast; omega))

section
variable {k : ℕ} {A : Set ℤ} (hA : DFree (Dk k) A) (x : ℤ)
include hA

theorem col_lt (i : ℕ) : col A x (k + 5) i < 3 := by
  unfold col ind
  by_cases h1 : x + (i : ℤ) ∈ A <;> by_cases h2 : x + ((k + 5 : ℕ) : ℤ) + i ∈ A <;>
    simp only [h1, h2, ↓reduceIte] <;> first | omega | (exfalso; dfc hA)

theorem pc_col (i : ℕ) : pc (col A x (k + 5) i) = ind A (x + i) + ind A (x + (k + 5 : ℕ) + i) := by
  have := col_lt hA x i
  unfold col at *
  have := ind_le A (x + i); have := ind_le A (x + (k + 5 : ℕ) + i)
  unfold pc; split_ifs <;> omega

/-- Same-row constraint between columns `i` and `j` when `j - i ∈ {1, k}`. -/
theorem hz_col (i j : ℕ) (hd : (j : ℤ) = i + 1 ∨ (j : ℤ) = i + k) :
    hz (col A x (k + 5) i) (col A x (k + 5) j) = true := by
  unfold col ind
  by_cases h1 : x + (i : ℤ) ∈ A <;> by_cases h2 : x + ((k + 5 : ℕ) : ℤ) + i ∈ A <;>
    by_cases h3 : x + (j : ℤ) ∈ A <;> by_cases h4 : x + ((k + 5 : ℕ) : ℤ) + j ∈ A <;>
    simp only [h1, h2, h3, h4, ↓reduceIte] <;> first | rfl | (exfalso; dfc hA)

theorem dg_col (i : ℕ) : dg (col A x (k + 5) i) (col A x (k + 5) (i + 5)) = true := by
  unfold col ind
  by_cases h1 : x + (i : ℤ) ∈ A <;> by_cases h2 : x + ((k + 5 : ℕ) : ℤ) + i ∈ A <;>
    by_cases h3 : x + ((i + 5 : ℕ) : ℤ) ∈ A <;>
    by_cases h4 : x + ((k + 5 : ℕ) : ℤ) + ((i + 5 : ℕ) : ℤ) ∈ A <;>
    simp only [h1, h2, h3, h4, ↓reduceIte] <;> first | rfl | (exfalso; dfc hA)

/-- Wrap: `(0, n-1)` and `(1, 0)` are adjacent. -/
theorem wrap1 : ¬(col A x (k + 5) (k + 4) = 1 ∧ col A x (k + 5) 0 = 2) := by
  unfold col ind
  by_cases h1 : x + ((k + 4 : ℕ) : ℤ) ∈ A <;> by_cases h2 : x + ((k + 5 : ℕ) : ℤ) + ((k + 4 : ℕ) : ℤ) ∈ A <;>
    by_cases h3 : x + ((0 : ℕ) : ℤ) ∈ A <;> by_cases h4 : x + ((k + 5 : ℕ) : ℤ) + ((0 : ℕ) : ℤ) ∈ A <;>
    simp only [h1, h2, h3, h4, ↓reduceIte] <;> first | omega | (exfalso; dfc hA)

end

/-! ### Window sums -/

theorem sum_two (f : ℕ → ℕ) : ∑ y ∈ range 2, f y = f 0 + f 1 := by
  simp [sum_range_succ]

theorem sum_shift (f : ℤ → ℕ) (x : ℤ) (a b : ℕ) :
    ∑ y ∈ range (a + b), f (x + y) = ∑ y ∈ range a, f (x + y) + ∑ y ∈ range b, f (x + a + y) := by
  rw [sum_range_add]; congr 1; refine sum_congr rfl fun y _ => ?_; congr 1; push_cast; ring

end Conj38

namespace Conj38

open Finset

section
variable {k : ℕ} {A : Set ℤ} (hA : DFree (Dk k) A) (x : ℤ)
include hA

/-- Unweighted window `[x, x+2w)`, `w = k+6`, as a column sum plus the two row-2 cells. -/
theorem sum_2w : ∑ y ∈ range (2 * (k + 6)), ind A (x + y) =
    ∑ i ∈ range (k + 5), pc (col A x (k + 5) i) + ind A (x + (k + 5 : ℕ) + (k + 5 : ℕ)) +
      ind A (x + (k + 5 : ℕ) + (k + 5 : ℕ) + 1) := by
  rw [show 2 * (k + 6) = (k + 5) + ((k + 5) + 2) by ring, sum_shift _ x (k + 5) (k + 5 + 2),
    sum_shift _ _ (k + 5) 2,
    sum_two (fun y => ind A (x + ((k + 5 : ℕ) : ℤ) + ((k + 5 : ℕ) : ℤ) + (y : ℤ)))]
  simp only [Nat.cast_zero, add_zero, Nat.cast_one]
  rw [sum_congr rfl fun i _ => pc_col hA x i, sum_add_distrib]
  ring

/-- Window `[x, x+2k+5)` as a column sum over columns `0..k-1` plus five row-0 cells. -/
theorem sum_2k5 : ∑ y ∈ range (2 * k + 5), ind A (x + y) =
    ∑ i ∈ range k, pc (col A x (k + 5) i) + ∑ j ∈ range 5, ind A (x + k + j) := by
  rw [show 2 * k + 5 = k + (5 + k) by ring, sum_shift _ x k (5 + k), sum_shift _ _ 5 k]
  rw [sum_congr rfl fun i _ => pc_col hA x i, sum_add_distrib]
  have : ∑ y ∈ range k, ind A (x + ↑k + ↑(5 : ℕ) + ↑y) =
      ∑ y ∈ range k, ind A (x + ↑(k + 5 : ℕ) + ↑y) :=
    sum_congr rfl fun y _ => by congr 1; push_cast; ring
  rw [this]; ring

end

/-- Weights of the weighted window of length `2n+2`: `0` on `[0,5)`, `2` on `[n+1, n+5]`,
`1` elsewhere. (In the paper: `|A ∩ [5, 2w)| + |A ∩ [w, w+5)|`, `w = n + 1`.) -/
def wt (n y : ℕ) : ℕ := if y < 5 then 0 else if n + 1 ≤ y ∧ y ≤ n + 5 then 2 else 1

/-- Weight of column `i` with content `c`. -/
def wf (i c : ℕ) : ℕ := if i < 7 then wcol i c else pc c

theorem wt_col (n i : ℕ) (hn : 7 ≤ n) (hi : i < n) (a b : ℕ) (ha : a ≤ 1) (hb : b ≤ 1)
    (hab : a + 2 * b < 3) : wt n i * a + wt n (n + i) * b = wf i (a + 2 * b) := by
  interval_cases a <;> interval_cases b <;> simp only [wt, wf, wcol, pc] <;> split_ifs <;> omega

theorem sum_wt (n : ℕ) (hn : 7 ≤ n) : ∑ y ∈ range (2 * n + 2), wt n y = 2 * n + 2 := by
  have h1 : ∀ y ∈ range (2 * n + 2), wt n y =
      (if 5 ≤ y then 1 else 0) + (if n + 1 ≤ y ∧ y ≤ n + 5 then 1 else 0) := by
    intro y _; unfold wt; split_ifs <;> omega
  rw [sum_congr rfl h1, sum_add_distrib, sum_boole, sum_boole]
  have e1 : (range (2 * n + 2)).filter (fun y => 5 ≤ y) = Ico 5 (2 * n + 2) := by
    ext y; simp only [mem_filter, mem_range, mem_Ico]; omega
  have e2 : (range (2 * n + 2)).filter (fun y => n + 1 ≤ y ∧ y ≤ n + 5) = Ico (n + 1) (n + 6) := by
    ext y; simp only [mem_filter, mem_range, mem_Ico]; omega
  rw [e1, e2, Nat.card_Ico, Nat.card_Ico]; push_cast; omega

section
variable {k : ℕ} {A : Set ℤ} (hA : DFree (Dk k) A) (x : ℤ)
include hA

/-- The weighted window as a column sum. -/
theorem sum_w2w (hk : 2 ≤ k) : ∑ y ∈ range (2 * (k + 5) + 2), wt (k + 5) y * ind A (x + y) =
    ∑ i ∈ range (k + 5), wf i (col A x (k + 5) i) + ind A (x + (k + 5 : ℕ) + (k + 5 : ℕ)) +
      ind A (x + (k + 5 : ℕ) + (k + 5 : ℕ) + 1) := by
  rw [show 2 * (k + 5) + 2 = (k + 5) + ((k + 5) + 2) by ring, sum_range_add _ (k + 5) (k + 5 + 2),
    sum_range_add _ (k + 5) 2,
    sum_two (fun y => wt (k + 5) (k + 5 + (k + 5 + y)) * ind A (x + ((k + 5 + (k + 5 + y) : ℕ) : ℤ)))]
  have hw1 : wt (k + 5) (k + 5 + (k + 5 + 0)) = 1 := by unfold wt; split_ifs <;> omega
  have hw2 : wt (k + 5) (k + 5 + (k + 5 + 1)) = 1 := by unfold wt; split_ifs <;> omega
  rw [hw1, hw2, one_mul, one_mul]
  have hcols : ∑ i ∈ range (k + 5), wf i (col A x (k + 5) i) =
      ∑ i ∈ range (k + 5), (wt (k + 5) i * ind A (x + i) +
        wt (k + 5) (k + 5 + i) * ind A (x + ((k + 5 + i : ℕ) : ℤ))) := by
    refine sum_congr rfl fun i hi => ?_
    rw [mem_range] at hi
    have hc := col_lt hA x i
    unfold col at hc ⊢
    rw [show x + ((k + 5 + i : ℕ) : ℤ) = x + ((k + 5 : ℕ) : ℤ) + (i : ℤ) by push_cast; ring]
    exact (wt_col (k + 5) i (by omega) hi _ _ (ind_le _ _) (ind_le _ _) hc).symm
  rw [hcols, sum_add_distrib]
  have e1 : ind A (x + ((k + 5 + (k + 5 + 0) : ℕ) : ℤ)) = ind A (x + ((k + 5 : ℕ) : ℤ) + ((k + 5 : ℕ) : ℤ)) := by
    congr 1; push_cast; ring
  have e2 : ind A (x + ((k + 5 + (k + 5 + 1) : ℕ) : ℤ)) = ind A (x + ((k + 5 : ℕ) : ℤ) + ((k + 5 : ℕ) : ℤ) + 1) := by
    congr 1; push_cast; ring
  rw [e1, e2]; ring

end

end Conj38
