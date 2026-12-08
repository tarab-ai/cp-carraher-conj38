import Mathlib

/-!
# Definitions

Sets are subsets of `ℤ`; densities are counted on `[0, N)`.

* `DFree D A`: no two elements of `A` differ by an element of `D`.
* `Dk k = {1, k, k+5}`.
* `ind A y ∈ {0,1}` is the indicator of `A`; `cnt A N = |A ∩ [0, N)|`.
* `UpperDensityLE A c`: the ε-form of `limsup |A ∩ [0,N)| / N ≤ c`.
* `cval k`: the value conjectured by Carraher, Galvin, Hartke, Radcliffe and Stolee
  (their Conjecture 38), in seven cases by `k mod 7`.
-/

namespace Conj38

open Filter

/-- `A` is `D`-free: no two elements of `A` differ by an element of `D`. -/
def DFree (D : Set ℕ) (A : Set ℤ) : Prop := ∀ a ∈ A, ∀ b ∈ A, ∀ d ∈ D, a - b ≠ (d : ℤ)

/-- The distance set `{1, k, k+5}`. -/
def Dk (k : ℕ) : Set ℕ := {1, k, k + 5}

open Classical in
/-- Indicator of `A`. -/
noncomputable def ind (A : Set ℤ) (y : ℤ) : ℕ := if y ∈ A then 1 else 0

/-- `cnt A N = |A ∩ [0, N)|`. -/
noncomputable def cnt (A : Set ℤ) (N : ℕ) : ℕ := ∑ y ∈ Finset.range N, ind A y

theorem cnt_eq_ncard (A : Set ℤ) (N : ℕ) : cnt A N = (A ∩ Set.Ico 0 (N : ℤ)).ncard := by
  classical
  have : A ∩ Set.Ico 0 (N : ℤ) = ((Finset.range N).filter (fun y : ℕ => (y : ℤ) ∈ A)).image
      (fun y : ℕ => (y : ℤ)) := by
    ext z
    simp only [Set.mem_inter_iff, Set.mem_Ico, Finset.coe_image, Finset.coe_filter,
      Finset.mem_range, Set.mem_image, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨hz, h0, hN⟩
      exact ⟨z.toNat, ⟨by omega, by rwa [Int.toNat_of_nonneg h0]⟩, Int.toNat_of_nonneg h0⟩
    · rintro ⟨y, ⟨hy, hyA⟩, rfl⟩
      exact ⟨hyA, by omega, by omega⟩
  rw [this, Set.ncard_coe_finset, Finset.card_image_of_injective _ (fun a b h => by simpa using h),
    Finset.card_filter, cnt]
  rfl

/-- Upper density at most `c`, in the form `∀ ε > 0, eventually |A ∩ [0,N)| ≤ (c + ε) N`. -/
def UpperDensityLE (A : Set ℤ) (c : ℝ) : Prop :=
  ∀ ε > 0, ∀ᶠ N : ℕ in atTop, (cnt A N : ℝ) ≤ (c + ε) * N

/-- The value conjectured in Conjecture 38 of Carraher et al. -/
def cval (k : ℕ) : ℚ :=
  if k % 7 = 0 then (3 * k + 14) / (7 * k + 42)
  else if k % 7 = 1 then 3 / 7
  else if k % 7 = 2 then (3 * k + 15) / (7 * k + 42)
  else if k % 7 = 3 then (6 * k + 10) / (14 * k + 35)
  else if k % 7 = 4 then (3 * k + 16) / (7 * k + 42)
  else if k % 7 = 5 then (3 * k + 13) / (7 * k + 42)
  else (3 * k + 17) / (7 * k + 42)

/-- **Theorem 2 (short form).** With `w = k + 6` and `w' = 2k + 5`,
`cval k = ⌊3w/7⌋ / w` for `k ≢ 3 (mod 7)` and `cval k = ⌊3w'/7⌋ / w'` for `k ≡ 3`. -/
theorem cval_short (k : ℕ) :
    (k % 7 ≠ 3 → cval k = ((3 * (k + 6) / 7 : ℕ) : ℚ) / (k + 6)) ∧
    (k % 7 = 3 → cval k = ((3 * (2 * k + 5) / 7 : ℕ) : ℚ) / (2 * k + 5)) := by
  obtain ⟨j, r, hr, rfl⟩ : ∃ j r, r < 7 ∧ k = 7 * j + r := ⟨k / 7, k % 7, Nat.mod_lt _ (by norm_num), (Nat.div_add_mod k 7).symm⟩
  have hk : (7 * j + r) % 7 = r := by omega
  unfold cval
  rw [hk]
  interval_cases r
  · refine ⟨fun _ => ?_, fun h => by omega⟩
    rw [show 3 * (7 * j + 0 + 6) / 7 = 3 * j + 2 by omega]
    push_cast; field_simp; ring
  · refine ⟨fun _ => ?_, fun h => by omega⟩
    rw [show 3 * (7 * j + 1 + 6) / 7 = 3 * j + 3 by omega]
    push_cast; field_simp; ring
  · refine ⟨fun _ => ?_, fun h => by omega⟩
    rw [show 3 * (7 * j + 2 + 6) / 7 = 3 * j + 3 by omega]
    push_cast; field_simp; ring
  · refine ⟨fun h => by omega, fun _ => ?_⟩
    rw [show 3 * (2 * (7 * j + 3) + 5) / 7 = 6 * j + 4 by omega]
    push_cast; field_simp; ring
  · refine ⟨fun _ => ?_, fun h => by omega⟩
    rw [show 3 * (7 * j + 4 + 6) / 7 = 3 * j + 4 by omega]
    push_cast; field_simp; ring
  · refine ⟨fun _ => ?_, fun h => by omega⟩
    rw [show 3 * (7 * j + 5 + 6) / 7 = 3 * j + 4 by omega]
    push_cast; field_simp; ring
  · refine ⟨fun _ => ?_, fun h => by omega⟩
    rw [show 3 * (7 * j + 6 + 6) / 7 = 3 * j + 5 by omega]
    push_cast; field_simp; ring

theorem cval_pos (k : ℕ) : (0 : ℝ) < cval k := by
  have : (0 : ℚ) < cval k := by unfold cval; split_ifs <;> positivity
  exact_mod_cast this

theorem DFree.false {k : ℕ} {A : Set ℤ} (hA : DFree (Dk k) A) {a b : ℤ} (ha : a ∈ A) (hb : b ∈ A)
    (h : a - b = 1 ∨ a - b = k ∨ a - b = k + 5) : False := by
  rcases h with h | h | h
  · exact hA a ha b hb 1 (by simp [Dk]) (by simpa using h)
  · exact hA a ha b hb k (by simp [Dk]) h
  · exact hA a ha b hb (k + 5) (by simp [Dk]) (by push_cast; exact h)

theorem DFree.translate {D : Set ℕ} {A : Set ℤ} (hA : DFree D A) (x : ℤ) :
    DFree D {y | x + y ∈ A} := by
  intro a ha b hb d hd h
  exact hA _ ha _ hb d hd (by rw [← h]; ring)

end Conj38
