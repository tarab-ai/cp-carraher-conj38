import Conj38.Density
import Conj38.Lower
import Conj38.Upper

/-!
# Proposition 10 (7-cycles) and the remarks of Section 5

* `seven_cycle`: `μ({1,k,k+5}) ≤ 3/7` for every `k ≥ 1`.
* `five_cycle_k10`: `μ({1,10,15}) ≤ 2/5 = c(10)`, from the 5-cycle `0, 10, 20, 30, 15`.
* `no_short_odd_cycle`: for `k ≥ 11` there is no odd closed walk of length `≤ 5` in
  `G(ℤ, {1,k,k+5})`, in arithmetic form: no integers `a, b, c` (signed numbers of steps
  `1, k, k+5`) with `|a|+|b|+|c| ≤ 5` odd and `a + bk + c(k+5) = 0`.
* `conj39_k50`: the rotation `{n : 25n mod 58 < 25}` avoids `{1, 50, 57}` and has density
  `25/58`, which is below the value `22/51` of Conjecture 39 at `k = 50`.
-/

namespace Conj38

open Finset

theorem seven_bits : ∀ b₀ b₁ b₂ b₃ b₄ b₅ b₆ : Bool,
    (!(b₀ && b₁)) = true → (!(b₁ && b₂)) = true → (!(b₂ && b₃)) = true → (!(b₃ && b₄)) = true →
    (!(b₄ && b₅)) = true → (!(b₆ && b₀)) = true → (!(b₆ && b₅)) = true →
    b2n b₀ + b2n b₁ + b2n b₂ + b2n b₃ + b2n b₄ + b2n b₅ + b2n b₆ ≤ 3 := by decide

/-- **Proposition 10.** `μ({1, k, k+5}) ≤ 3/7` for every `k ≥ 1`: the cells `y, …, y+5, y+k+5`
form a 7-cycle. -/
theorem seven_cycle (k : ℕ) (hk : 1 ≤ k) (A : Set ℤ) (hA : DFree (Dk k) A) :
    UpperDensityLE A (3 / 7) := by
  set wt : ℕ → ℕ := fun j => if j < 6 ∨ j = k + 5 then 1 else 0
  have hsplit : ∀ f : ℕ → ℕ, ∑ j ∈ range (k + 6), wt j * f j =
      f 0 + f 1 + f 2 + f 3 + f 4 + f 5 + f (k + 5) := by
    intro f
    rw [show k + 6 = 6 + ((k - 1) + 1) by omega, sum_range_add, sum_range_add, sum_range_one]
    have h0 : ∑ j ∈ range (k - 1), wt (6 + j) * f (6 + j) = 0 :=
      sum_eq_zero fun j hj => by rw [mem_range] at hj; simp only [wt]; rw [if_neg (by omega)]; ring
    rw [h0, show 6 + (k - 1 + 0) = k + 5 by omega]
    simp only [wt, sum_range_succ, sum_range_zero]
    norm_num
  have hW : ∑ j ∈ range (k + 6), wt j = 7 := by
    have := hsplit (fun _ => 1); simpa using this
  have hwin : ∀ x : ℤ, ∑ j ∈ range (k + 6), wt j * ind A (x + j) ≤ 3 := by
    intro x
    have := hsplit (fun j => ind A (x + j))
    rw [this]
    rw [← b2n_ind A (x + ((0 : ℕ) : ℤ)), ← b2n_ind A (x + ((1 : ℕ) : ℤ)), ← b2n_ind A (x + ((2 : ℕ) : ℤ)),
      ← b2n_ind A (x + ((3 : ℕ) : ℤ)), ← b2n_ind A (x + ((4 : ℕ) : ℤ)), ← b2n_ind A (x + ((5 : ℕ) : ℤ)),
      ← b2n_ind A (x + ((k + 5 : ℕ) : ℤ))]
    apply seven_bits
    all_goals refine nand_of _ _ fun h1 h2 => ?_
    all_goals simp only [beq_iff_eq] at h1 h2
    all_goals first
      | exact ind_pair hA (by push_cast; omega) ⟨h1, h2⟩
      | exact ind_pair hA (by push_cast; omega) ⟨h2, h1⟩
  have := upperDensity_of_window A (k + 6) 3 wt (by omega) hwin
  rw [hW] at this
  simpa using this

theorem five_bits : ∀ b₀ b₁ b₂ b₃ b₄ : Bool,
    (!(b₀ && b₁)) = true → (!(b₁ && b₂)) = true → (!(b₂ && b₃)) = true → (!(b₃ && b₄)) = true →
    (!(b₄ && b₀)) = true → b2n b₀ + b2n b₁ + b2n b₂ + b2n b₃ + b2n b₄ ≤ 2 := by decide

/-- **Remark (short odd cycles), `k = 10`.** `0, 10, 20, 30, 15` is a 5-cycle of
`G(ℤ, {1,10,15})`, so `μ({1,10,15}) ≤ 2/5`, which is `c(10)`. -/
theorem five_cycle_k10 (A : Set ℤ) (hA : DFree (Dk 10) A) : UpperDensityLE A (2 / 5) := by
  set wt : ℕ → ℕ := fun j => if j = 0 ∨ j = 10 ∨ j = 15 ∨ j = 20 ∨ j = 30 then 1 else 0
  have hsplit : ∀ f : ℕ → ℕ, ∑ j ∈ range 31, wt j * f j = f 0 + f 10 + f 20 + f 30 + f 15 := by
    intro f; simp only [wt, sum_range_succ, sum_range_zero]; norm_num; ring
  have hW : ∑ j ∈ range 31, wt j = 5 := by have := hsplit (fun _ => 1); simpa using this
  have hwin : ∀ x : ℤ, ∑ j ∈ range 31, wt j * ind A (x + j) ≤ 2 := by
    intro x
    have := hsplit (fun j => ind A (x + j))
    rw [this]
    rw [← b2n_ind A (x + ((0 : ℕ) : ℤ)), ← b2n_ind A (x + ((10 : ℕ) : ℤ)), ← b2n_ind A (x + ((20 : ℕ) : ℤ)),
      ← b2n_ind A (x + ((30 : ℕ) : ℤ)), ← b2n_ind A (x + ((15 : ℕ) : ℤ))]
    apply five_bits
    all_goals refine nand_of _ _ fun h1 h2 => ?_
    all_goals simp only [beq_iff_eq] at h1 h2
    all_goals first
      | exact ind_pair hA (by push_cast; omega) ⟨h1, h2⟩
      | exact ind_pair hA (by push_cast; omega) ⟨h2, h1⟩
  have := upperDensity_of_window A 31 2 wt (by omega) hwin
  rw [hW] at this
  simpa using this

theorem cval_ten : cval 10 = 2 / 5 := by norm_num [cval]

/-- **Remark (short odd cycles), `k ≥ 11`.** -/
theorem no_short_odd_cycle (k : ℤ) (hk : 11 ≤ k) (a b c : ℤ)
    (h : a.natAbs + b.natAbs + c.natAbs ≤ 5) (ho : Odd (a + b + c)) :
    a + b * k + c * (k + 5) ≠ 0 := by
  have hb1 : -5 ≤ b := by omega
  have hb2 : b ≤ 5 := by omega
  have hc1 : -5 ≤ c := by omega
  have hc2 : c ≤ 5 := by omega
  rcases ho with ⟨m, hm⟩
  interval_cases b <;> interval_cases c <;> omega

/-- The 5-cycle at `k = 10`: `3 · 10 - 2 · 15 = 0`. -/
theorem five_cycle_ten : (0 : ℤ) + 3 * 10 + (-2) * (10 + 5) = 0 ∧
    (0 : ℤ).natAbs + (3 : ℤ).natAbs + (-2 : ℤ).natAbs = 5 := by norm_num

/-- **Remark (Conjecture 39 at `k = 50`).** The rotation `{n : 25n mod 58 < 25}` is
`{1, 50, 57}`-free (residues `25, 32, 33`) and `|R ∩ [0,N)| = ⌊(25N + 33)/58⌋`; its density
`25/58` is less than `22/51`, the value of Conjecture 39 at `k = 50`. -/
theorem conj39_k50 :
    DFree {1, 50, 57} (rot 25 58 25) ∧ (∀ N, cnt (rot 25 58 25) N = (25 * N + 33) / 58) ∧
      (25 / 58 : ℚ) < 22 / 51 := by
  refine ⟨rot_free _ _ _ _ (by norm_num) ?_, fun N => ?_, by norm_num⟩
  · intro d hd
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hd
    rcases hd with rfl | rfl | rfl <;> norm_num
  · have := cnt_rot_self 58 25 (by norm_num) (by norm_num) N
    simpa using this

end Conj38
