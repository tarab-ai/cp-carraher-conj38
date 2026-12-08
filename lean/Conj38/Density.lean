import Conj38.Basic

/-!
# Window averaging (Lemma 8 of the paper, in weighted form)

If every translate of a weight `wt` supported on `[0, L)`, with total weight `W > 0`, sees at
most `F` (weighted) elements of `A`, then `W · |A ∩ [0,N)| ≤ F · (N + L)`, so the upper
density of `A` is at most `F / W`. With `wt ≡ 1` this is the plain window lemma.
-/

namespace Conj38

open Finset Filter

theorem cnt_le_window (A : Set ℤ) (L F : ℕ) (wt : ℕ → ℕ)
    (h : ∀ x : ℤ, ∑ j ∈ range L, wt j * ind A (x + j) ≤ F) (N : ℕ) :
    (∑ j ∈ range L, wt j) * cnt A N ≤ F * (N + L) := by
  -- sum the window inequality over the translates `x = t - L`, `0 ≤ t < N + L`
  have hsum : ∑ t ∈ range (N + L), ∑ j ∈ range L, wt j * ind A ((t : ℤ) - L + j) ≤ (N + L) * F := by
    calc _ ≤ ∑ t ∈ range (N + L), F := sum_le_sum fun t _ => h _
      _ = (N + L) * F := by simp
  have hinner : ∀ j ∈ range L, cnt A N ≤ ∑ t ∈ range (N + L), ind A ((t : ℤ) - L + j) := by
    intro j hj
    rw [mem_range] at hj
    rw [show N + L = (L - j) + (N + j) by omega, sum_range_add]
    have : ∑ y ∈ range (N + j), ind A (((L - j + y : ℕ) : ℤ) - L + j) = ∑ y ∈ range (N + j), ind A y :=
      sum_congr rfl fun y _ => by congr 1; push_cast [Nat.cast_sub hj.le]; ring
    rw [this]
    calc cnt A N ≤ ∑ y ∈ range (N + j), ind A y :=
          sum_le_sum_of_subset (range_subset_range.2 (by omega))
      _ ≤ _ := Nat.le_add_left _ _
  calc (∑ j ∈ range L, wt j) * cnt A N = ∑ j ∈ range L, wt j * cnt A N := sum_mul _ _ _
    _ ≤ ∑ j ∈ range L, wt j * ∑ t ∈ range (N + L), ind A ((t : ℤ) - L + j) :=
        sum_le_sum fun j hj => Nat.mul_le_mul_left _ (hinner j hj)
    _ = ∑ t ∈ range (N + L), ∑ j ∈ range L, wt j * ind A ((t : ℤ) - L + j) := by
        rw [sum_comm]; exact sum_congr rfl fun j _ => mul_sum _ _ _
    _ ≤ (N + L) * F := hsum
    _ = F * (N + L) := mul_comm _ _

/-- From a count bound `W · cnt ≤ F (N + L)` to upper density `F / W`. -/
theorem upperDensity_of_count (A : Set ℤ) (L F W : ℕ) (hW : 0 < W)
    (h : ∀ N, W * cnt A N ≤ F * (N + L)) : UpperDensityLE A ((F : ℝ) / W) := by
  intro ε hε
  obtain ⟨M, hM⟩ := exists_nat_gt ((F : ℝ) * L / (W * ε))
  refine eventually_atTop.2 ⟨M, fun N hN => ?_⟩
  have hWr : (0 : ℝ) < W := by exact_mod_cast hW
  have h1 : (W : ℝ) * cnt A N ≤ F * (N + L) := by exact_mod_cast h N
  have hN' : (F : ℝ) * L / (W * ε) < N := lt_of_lt_of_le hM (by exact_mod_cast hN)
  have h2 : (F : ℝ) * L < W * ε * N := by
    rw [div_lt_iff₀ (by positivity)] at hN'; linarith
  rw [div_add' _ _ _ hWr.ne', div_mul_eq_mul_div, le_div_iff₀ hWr]
  nlinarith

/-- Weighted window lemma. -/
theorem upperDensity_of_window (A : Set ℤ) (L F : ℕ) (wt : ℕ → ℕ) (hW : 0 < ∑ j ∈ range L, wt j)
    (h : ∀ x : ℤ, ∑ j ∈ range L, wt j * ind A (x + j) ≤ F) :
    UpperDensityLE A ((F : ℝ) / (∑ j ∈ range L, wt j : ℕ)) :=
  upperDensity_of_count A L F _ hW (cnt_le_window A L F wt h)

/-- Plain window lemma: `μ ≤ f(L) / L`. -/
theorem upperDensity_of_window1 (A : Set ℤ) (L F : ℕ) (hL : 0 < L)
    (h : ∀ x : ℤ, ∑ j ∈ range L, ind A (x + j) ≤ F) : UpperDensityLE A ((F : ℝ) / L) := by
  have := upperDensity_of_window A L F (fun _ => 1) (by simpa using hL) (fun x => by simpa using h x)
  simpa using this

end Conj38
