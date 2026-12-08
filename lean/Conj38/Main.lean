import Conj38.Remarks

/-!
# Conjecture 38 of Carraher, Galvin, Hartke, Radcliffe and Stolee

* `upper_bound`: for every `k ≥ 6` and every `{1,k,k+5}`-free `A ⊆ ℤ`, the upper density
  of `A` is at most `c(k)`. All seven residue classes, including `k ≡ 5 (mod 7)`.
* `conjecture38`: for `k ≥ 6`, `k ∉ {7, 12}`, `μ({1,k,k+5}) = c(k)`: the upper bound, and a
  `{1,k,k+5}`-free rotation set whose density exists and equals `c(k)`.
* `window_values`: Proposition 11 (exact window maxima `f_k(2w)`, `f_k(2k+5)`).
-/

namespace Conj38

open Finset Filter Topology

/-- **Theorem 4 (upper bound), all classes.** -/
theorem upper_bound (k : ℕ) (hk : 6 ≤ k) (A : Set ℤ) (hA : DFree (Dk k) A) :
    UpperDensityLE A (cval k) := by
  by_cases h3 : k % 7 = 3
  · have := upperDensity_of_window1 A (2 * k + 5) (3 * (2 * k + 5) / 7) (by omega)
      (fun x => window2k5 hA x (by omega) h3)
    convert this using 1
    rw [(cval_short k).2 h3]; push_cast; ring
  by_cases h5 : k % 7 = 5
  · have := upperDensity_of_window A (2 * (k + 5) + 2) (2 * (3 * (k + 6) / 7)) (wt (k + 5))
      (by rw [sum_wt _ (by omega)]; omega) (fun x => window2w_weighted hA x hk h5)
    rw [sum_wt _ (by omega)] at this
    convert this using 1
    rw [(cval_short k).1 (by omega)]; push_cast; field_simp; ring
  · have := upperDensity_of_window1 A (2 * (k + 6)) (2 * (3 * (k + 6) / 7)) (by omega)
      (fun x => window2w hA x hk h3 h5)
    convert this using 1
    rw [(cval_short k).1 h3]; push_cast; field_simp

/-- **Conjecture 38** (Carraher et al.), for every `k ≥ 6` with `k ∉ {7, 12}`:
every `{1,k,k+5}`-free set has upper density at most `c(k)`, and some `{1,k,k+5}`-free set
(a rotation set) has density exactly `c(k)`. -/
theorem conjecture38 (k : ℕ) (hk : 6 ≤ k) (h7 : k ≠ 7) (h12 : k ≠ 12) :
    (∀ A : Set ℤ, DFree (Dk k) A → UpperDensityLE A (cval k)) ∧
    ∃ A : Set ℤ, DFree (Dk k) A ∧
      Tendsto (fun N : ℕ => (cnt A N : ℝ) / N) atTop (𝓝 (cval k)) := by
  refine ⟨fun A hA => upper_bound k hk A hA, ?_⟩
  obtain ⟨b, w, p, hfree, -, hlow⟩ := lower_bound k hk h7 h12
  refine ⟨_, hfree, ?_⟩
  have hup := upper_bound k hk _ hfree
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨M₁, hM₁⟩ := eventually_atTop.1 (hup (ε / 2) (by positivity))
  obtain ⟨M₂, hM₂⟩ := exists_nat_gt ((2 * k + 5 : ℝ) / (ε / 2))
  refine ⟨max (max M₁ M₂) 1, fun N hN => ?_⟩
  have hN1 : M₁ ≤ N := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hN
  have hN2 : (M₂ : ℝ) ≤ N := by exact_mod_cast le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hN
  have hNpos : (0 : ℝ) < N := by
    have : 1 ≤ N := le_trans (le_max_right _ _) hN
    exact_mod_cast this
  have hu := hM₁ N hN1
  have hl := hlow N
  have hC : (2 * k + 5 : ℝ) < ε / 2 * N := by
    rw [div_lt_iff₀ (by positivity)] at hM₂; nlinarith
  rw [Real.dist_eq, abs_lt]
  constructor
  · rw [lt_sub_iff_add_lt, lt_div_iff₀ hNpos]; nlinarith
  · rw [sub_lt_iff_lt_add, div_lt_iff₀ hNpos]; nlinarith

/-- **Proposition 11 (window values).** With `w = k + 6`:
for `k ≥ 6`, `k ≢ 3, 5 (mod 7)`, `k ∉ {7, 12}`, the largest `{1,k,k+5}`-free subset of `2w`
consecutive integers has exactly `2⌊3w/7⌋` elements; for `k ≡ 3`, the largest subset of
`2k+5` consecutive integers has exactly `⌊3(2k+5)/7⌋` elements. (Upper bounds: `window2w`,
`window2k5`; the upper bounds hold also at `k = 7, 12`. Attained by the rotation sets.) -/
theorem window_values (k : ℕ) (hk : 6 ≤ k) (h7 : k ≠ 7) (h12 : k ≠ 12) :
    (k % 7 ≠ 3 → k % 7 ≠ 5 →
      (∀ A : Set ℤ, DFree (Dk k) A → ∀ x : ℤ, ∑ y ∈ range (2 * (k + 6)), ind A (x + y) ≤ 2 * (3 * (k + 6) / 7)) ∧
      ∃ A : Set ℤ, DFree (Dk k) A ∧ ∑ y ∈ range (2 * (k + 6)), ind A (0 + y) = 2 * (3 * (k + 6) / 7)) ∧
    (k % 7 = 3 →
      (∀ A : Set ℤ, DFree (Dk k) A → ∀ x : ℤ, ∑ y ∈ range (2 * k + 5), ind A (x + y) ≤ 3 * (2 * k + 5) / 7) ∧
      ∃ A : Set ℤ, DFree (Dk k) A ∧ ∑ y ∈ range (2 * k + 5), ind A (0 + y) = 3 * (2 * k + 5) / 7) := by
  refine ⟨fun h3 h5 => ⟨fun A hA x => window2w hA x hk h3 h5, ?_⟩, fun h3 => ⟨fun A hA x => window2k5 hA x (by omega) h3, ?_⟩⟩
  · refine ⟨_, rot_free_main k hk h7 h12 h3, ?_⟩
    simp only [zero_add]
    rw [← cnt, cnt_rot_self _ _ (by omega) (by omega)]
    set p := 3 * (k + 6) / 7
    rw [show p * (2 * (k + 6)) + (k + 6 - p) = (k + 6 - p) + (k + 6) * (2 * p) by ring,
      Nat.add_mul_div_left _ _ (by omega), Nat.div_eq_of_lt (by omega)]
    omega
  · obtain ⟨j, rfl⟩ : ∃ j, k = 7 * j + 3 := ⟨k / 7, by omega⟩
    refine ⟨_, rot_free_three j, ?_⟩
    simp only [zero_add]
    rw [← cnt, show 2 * (7 * j + 3) + 5 = 1 * (14 * j + 11) by ring,
      cnt_rot_mul _ _ _ (by omega) (coprime_three j) (by omega)]
    omega

/-- `κ(D_k) ≥ c(k)`: the extremal sets are rotation sets `{n : {n α} < c}` with
`α = b / w`, `c = p / w = c(k)` (`rot_iff_fract`). -/
theorem kappa_form (k : ℕ) (hk : 6 ≤ k) (h7 : k ≠ 7) (h12 : k ≠ 12) :
    ∃ b w p : ℕ, 0 < w ∧ DFree (Dk k) (rot b w p) ∧ (cval k : ℝ) = (p : ℝ) / w ∧
      ∀ n : ℤ, n ∈ rot b w p ↔ Int.fract (((b * n : ℤ) : ℝ) / ((w : ℤ) : ℝ)) < (cval k : ℝ) := by
  obtain ⟨b, w, p, hfree, hc, -⟩ := lower_bound k hk h7 h12
  have hw : 0 < w := by
    by_contra h
    have : w = 0 := by omega
    subst this
    have := cval_pos k
    simp at hc; rw [hc] at this; norm_num at this
  exact ⟨b, w, p, hw, hfree, hc, fun n => by rw [hc]; exact rot_iff_fract b p n w hw⟩

end Conj38
