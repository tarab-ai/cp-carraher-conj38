import Conj38.Window
import Conj38.Certificate

/-!
# Window bounds for `{1, k, k+5}`-free sets, for every `k`

* `window2w`: `|A ∩ [x, x+2w)| ≤ 2⌊3w/7⌋` for `k ≥ 6`, `k ≢ 3, 5 (mod 7)` (`w = k+6`).
* `window2w_weighted`: `|A ∩ [x+5, x+2w)| + |A ∩ [x+w, x+w+5)| ≤ 2⌊3w/7⌋` for
  `k ≡ 5 (mod 7)`, `k ≥ 12`.
* `window2k5`: `|A ∩ [x, x+2k+5)| ≤ ⌊3(2k+5)/7⌋` for `k ≡ 3 (mod 7)`, `k ≥ 10`.

Each is reduced to the kernel computation of `Certificate.lean`: columns `0..6` and the
row-2 cells form the start block, columns `7..` are the bulk handled by `runA`, and the
periodicity carries the finitely many checked lengths to all `k`.
-/

namespace Conj38

open Finset

theorem nand_of (t f : Bool) (h : t = true → f = true → False) : (!(t && f)) = true := by
  cases t <;> cases f <;> simp_all

theorem b2n_ind (A : Set ℤ) (y : ℤ) : b2n (ind A y == 1) = ind A y := by
  have := ind_le A y; unfold b2n
  rcases Nat.lt_or_ge (ind A y) 1 with h | h
  · rw [show ind A y = 0 by omega]; rfl
  · rw [show ind A y = 1 by omega]; rfl

/-- Five cells in a row: the best count avoiding a forbidden mask (checked for all inputs). -/
theorem tb_spec : ∀ t₀ t₁ t₂ t₃ t₄ f₀ f₁ f₂ f₃ f₄ : Bool,
    (!(t₀ && t₁)) = true → (!(t₁ && t₂)) = true → (!(t₂ && t₃)) = true → (!(t₃ && t₄)) = true →
    (!(t₀ && f₀)) = true → (!(t₁ && f₁)) = true → (!(t₂ && f₂)) = true → (!(t₃ && f₃)) = true →
    (!(t₄ && f₄)) = true →
    b2n t₀ + b2n t₁ + b2n t₂ + b2n t₃ + b2n t₄ ≤
      tb (b2n f₀ + 2 * b2n f₁ + 4 * b2n f₂ + 8 * b2n f₃ + 16 * b2n f₄) := by
  decide

theorem nand_true {b₁ b₂ : Bool} (h : ¬(b₁ = true ∧ b₂ = true)) : (!(b₁ && b₂)) = true := by
  cases b₁ <;> cases b₂ <;> simp_all

section
variable {k : ℕ} {A : Set ℤ} (hA : DFree (Dk k) A) (x : ℤ)
include hA

theorem ind_pair {a b : ℤ} (h : a - b = 1 ∨ a - b = k ∨ a - b = k + 5) :
    ¬(ind A a = 1 ∧ ind A b = 1) := by
  rintro ⟨ha, hb⟩
  unfold ind at ha hb
  split_ifs at ha hb with h1 h2
  exact hA.false h1 h2 h

omit hA in
theorem col_two (i : ℕ) (h : col A x (k + 5) i = 2) : ind A (x + (k + 5 : ℕ) + i) = 1 := by
  have := ind_le A (x + i); have := ind_le A (x + (k + 5 : ℕ) + i)
  unfold col at h; omega

omit hA in
theorem col_one (i : ℕ) (h : col A x (k + 5) i = 1) : ind A (x + i) = 1 := by
  have := ind_le A (x + i); have := ind_le A (x + (k + 5 : ℕ) + i)
  unfold col at h; omega

theorem col_word : (∀ i, col A x (k + 5) i < 3) ∧
    (∀ i, hz (col A x (k + 5) i) (col A x (k + 5) (i + 1)) = true) ∧
    (∀ i, dg (col A x (k + 5) i) (col A x (k + 5) (i + 5)) = true) :=
  ⟨col_lt hA x, fun i => hz_col hA x i (i + 1) (Or.inl (by push_cast; ring)), dg_col hA x⟩

theorem start_mem : st (col A x (k + 5)) 2 ∈ startStates := by
  obtain ⟨hc, hH, -⟩ := col_word hA x
  unfold startStates
  rw [List.mem_filter, List.mem_range]
  refine ⟨st_lt _ hc 2, ?_⟩
  rw [dig_st _ hc 2 0 (by norm_num), dig_st _ hc 2 1 (by norm_num), dig_st _ hc 2 2 (by norm_num),
    dig_st _ hc 2 3 (by norm_num), dig_st _ hc 2 4 (by norm_num)]
  simp only [hH 2, hH 3, hH 4, hH 5, Bool.and_self]

theorem startOK_col : startOK (col A x (k + 5) 0) (col A x (k + 5) 1) (st (col A x (k + 5)) 2) = true := by
  obtain ⟨hc, hH, hD⟩ := col_word hA x
  unfold startOK
  rw [dig_st _ hc 2 0 (by norm_num), dig_st _ hc 2 3 (by norm_num), dig_st _ hc 2 4 (by norm_num)]
  simp only [hH 0, hH 1, hD 0, hD 1, Bool.and_self]

/-- The row-2 cells `(2,0) = x + 2n` (bit `p`) and `(2,1) = x + 2n + 1` (bit `q`). -/
theorem row2OK_col :
    row2OK (col A x (k + 5) 0) (col A x (k + 5) 1) (st (col A x (k + 5)) 2)
      (ind A (x + (k + 5 : ℕ) + (k + 5 : ℕ)) == 1) (ind A (x + (k + 5 : ℕ) + (k + 5 : ℕ) + 1) == 1) = true := by
  obtain ⟨hc, -, -⟩ := col_word hA x
  unfold row2OK
  rw [dig_st _ hc 2 3 (by norm_num), dig_st _ hc 2 4 (by norm_num)]
  simp only [Bool.and_eq_true]
  refine ⟨⟨⟨⟨nand_true ?_, nand_true ?_⟩, nand_true ?_⟩, nand_true ?_⟩, nand_true ?_⟩ <;>
    simp only [beq_iff_eq] <;> rintro ⟨h1, h2⟩
  · exact ind_pair hA (by omega) ⟨h2, h1⟩
  · exact ind_pair hA (by push_cast; omega) ⟨h1, col_two x 0 h2⟩
  · exact ind_pair hA (by push_cast; omega) ⟨h1, col_two x 1 h2⟩
  · exact ind_pair hA (b := x + (k + 5 : ℕ) + ((2 + 3 : ℕ) : ℤ)) (by push_cast; omega)
      ⟨h1, col_two x _ h2⟩
  · exact ind_pair hA (b := x + (k + 5 : ℕ) + ((2 + 4 : ℕ) : ℤ)) (by push_cast; omega)
      ⟨h1, col_two x _ h2⟩

theorem endOK_col (hk : 2 ≤ k) :
    endOK (col A x (k + 5) 0) (col A x (k + 5) 1) (st (col A x (k + 5)) 2)
      (st (col A x (k + 5)) k) (ind A (x + (k + 5 : ℕ) + (k + 5 : ℕ)) == 1) = true := by
  obtain ⟨hc, -, -⟩ := col_word hA x
  have hz' : ∀ i, hz (col A x (k + 5) i) (col A x (k + 5) (k + i)) = true :=
    fun i => hz_col hA x i (k + i) (Or.inr (by push_cast; ring))
  unfold endOK
  rw [dig_st _ hc 2 0 (by norm_num), dig_st _ hc 2 1 (by norm_num), dig_st _ hc 2 2 (by norm_num),
    dig_st _ hc k 0 (by norm_num), dig_st _ hc k 1 (by norm_num), dig_st _ hc k 2 (by norm_num),
    dig_st _ hc k 3 (by norm_num), dig_st _ hc k 4 (by norm_num)]
  simp only [Bool.and_eq_true]
  refine ⟨⟨⟨⟨⟨⟨hz' 0, hz' 1⟩, hz' 2⟩, hz' 3⟩, hz' 4⟩, nand_true ?_⟩, nand_true ?_⟩ <;>
    simp only [beq_iff_eq] <;> rintro ⟨h1, h2⟩
  · exact wrap1 hA x ⟨h1, h2⟩
  · exact ind_pair hA (by push_cast; omega) ⟨h2, col_two x _ h1⟩

/-- Common core of the two `2w` windows: start block weight `g` plus bulk `≤ T (k - 2)`. -/
theorem core2w (hk : 6 ≤ k) (g : ℕ → ℕ → ℕ → Bool → Bool → ℕ)
    (hg : ∀ a₀ a₁ s₀ p q, g a₀ a₁ s₀ p q ≤ 16) (L : List ℕ) (T : ℕ → ℕ) (hL : ∀ m ∈ L, m ≤ 200)
    (hchk : ∀ s₀ ∈ startStates, ∀ m ∈ L, chk (pack (best2w g s₀) 243) (run s₀ m) (T m) = true)
    (hm : k - 2 ∈ L ∨ (20 ≤ k - 2 ∧ 13 + (k - 2 - 13) % 7 ∈ L ∧
      T (k - 2) = T (13 + (k - 2 - 13) % 7) + 6 * ((k - 2 - 13) / 7))) :
    g (col A x (k + 5) 0) (col A x (k + 5) 1) (st (col A x (k + 5)) 2)
        (ind A (x + (k + 5 : ℕ) + (k + 5 : ℕ)) == 1) (ind A (x + (k + 5 : ℕ) + (k + 5 : ℕ) + 1) == 1) +
      ∑ i ∈ range (k - 2), pc (col A x (k + 5) (7 + i)) ≤ T (k - 2) := by
  obtain ⟨hc, hH, hD⟩ := col_word hA x
  set c := col A x (k + 5)
  set s₀ := st c 2
  set e := st c (2 + (k - 2))
  have he : e < 243 := st_lt c hc _
  have hek : e = st c k := by simp only [e]; congr 1; omega
  have hdp := dp_sound c hc hH hD 2 (k - 2)
  have hfeas : feas2w s₀ e (c 0) (c 1) (ind A (x + (k + 5 : ℕ) + (k + 5 : ℕ)) == 1)
      (ind A (x + (k + 5 : ℕ) + (k + 5 : ℕ) + 1) == 1) = true := by
    unfold feas2w
    rw [startOK_col hA x, row2OK_col hA x, hek, endOK_col hA x (by omega)]
    rfl
  have hB := best2w_spec g hg s₀ e _ _ (hc 0) (hc 1) _ _ he hfeas
  have := bound_of_chk s₀ _ L T hL (hchk s₀ (start_mem hA x)) (per_of_check s₀
    (checkStart_all s₀ (start_mem hA x))) (k - 2) hm e he (by omega) _ hdp
  simp only [show 2 + 5 = 7 from rfl] at this
  omega

end

theorem chk_U (s₀ : ℕ) (h : s₀ ∈ startStates) (m : ℕ) (hm : m ∈ mU) :
    chk (pack (best2w gU s₀) 243) (run s₀ m) (tU m) = true := by
  have hm20 : m ≤ 20 := by simp [mU] at hm; omega
  have hc : mU.contains m = true := by simpa using hm
  have := checkAt_of_check s₀ (checkStart_all s₀ h) m hm20
  unfold checkAt at this
  simp only [Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true'] at this
  rcases this.1.1 with h1 | h1
  · rw [hc] at h1; exact absurd h1 (by decide)
  · exact h1

theorem chk_W (s₀ : ℕ) (h : s₀ ∈ startStates) (m : ℕ) (hm : m ∈ mW) :
    chk (pack (best2w gW s₀) 243) (run s₀ m) (tU m) = true := by
  have hm20 : m ≤ 20 := by simp [mW] at hm; omega
  have hc : mW.contains m = true := by simpa using hm
  have := checkAt_of_check s₀ (checkStart_all s₀ h) m hm20
  unfold checkAt at this
  simp only [Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true'] at this
  rcases this.1.2 with h1 | h1
  · rw [hc] at h1; exact absurd h1 (by decide)
  · exact h1

theorem chk_C (s₀ : ℕ) (h : s₀ ∈ startStates) (m : ℕ) (hm : m ∈ mC) :
    chk (pack (best2k5 s₀) 243) (run s₀ m) (tC m) = true := by
  have hm20 : m ≤ 20 := by simp [mC] at hm; omega
  have hc : mC.contains m = true := by simpa using hm
  have := checkAt_of_check s₀ (checkStart_all s₀ h) m hm20
  unfold checkAt at this
  simp only [Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true'] at this
  rcases this.2 with h1 | h1
  · rw [hc] at h1; exact absurd h1 (by decide)
  · exact h1

section
variable {k : ℕ} {A : Set ℤ} (hA : DFree (Dk k) A) (x : ℤ)
include hA

theorem gU_col :
    gU (col A x (k + 5) 0) (col A x (k + 5) 1) (st (col A x (k + 5)) 2)
      (ind A (x + (k + 5 : ℕ) + (k + 5 : ℕ)) == 1) (ind A (x + (k + 5 : ℕ) + (k + 5 : ℕ) + 1) == 1) =
    ∑ i ∈ range 7, pc (col A x (k + 5) i) + ind A (x + (k + 5 : ℕ) + (k + 5 : ℕ)) +
      ind A (x + (k + 5 : ℕ) + (k + 5 : ℕ) + 1) := by
  obtain ⟨hc, -, -⟩ := col_word hA x
  unfold gU
  rw [dig_st _ hc 2 0 (by norm_num), dig_st _ hc 2 1 (by norm_num), dig_st _ hc 2 2 (by norm_num),
    dig_st _ hc 2 3 (by norm_num), dig_st _ hc 2 4 (by norm_num), b2n_ind, b2n_ind]
  simp only [sum_range_succ, sum_range_zero]
  ring

theorem gW_col :
    gW (col A x (k + 5) 0) (col A x (k + 5) 1) (st (col A x (k + 5)) 2)
      (ind A (x + (k + 5 : ℕ) + (k + 5 : ℕ)) == 1) (ind A (x + (k + 5 : ℕ) + (k + 5 : ℕ) + 1) == 1) =
    ∑ i ∈ range 7, wcol i (col A x (k + 5) i) + ind A (x + (k + 5 : ℕ) + (k + 5 : ℕ)) +
      ind A (x + (k + 5 : ℕ) + (k + 5 : ℕ) + 1) := by
  obtain ⟨hc, -, -⟩ := col_word hA x
  unfold gW
  rw [dig_st _ hc 2 0 (by norm_num), dig_st _ hc 2 1 (by norm_num), dig_st _ hc 2 2 (by norm_num),
    dig_st _ hc 2 3 (by norm_num), dig_st _ hc 2 4 (by norm_num), b2n_ind, b2n_ind]
  simp only [sum_range_succ, sum_range_zero]
  ring

/-- **Window `2w`** (`w = k + 6`), for `k ≥ 6`, `k ≢ 3, 5 (mod 7)`:
`|A ∩ [x, x + 2w)| ≤ 2⌊3w/7⌋`. -/
theorem window2w (hk : 6 ≤ k) (h3 : k % 7 ≠ 3) (h5 : k % 7 ≠ 5) :
    ∑ y ∈ range (2 * (k + 6)), ind A (x + y) ≤ 2 * (3 * (k + 6) / 7) := by
  have hm : k - 2 ∈ mU ∨ (20 ≤ k - 2 ∧ 13 + (k - 2 - 13) % 7 ∈ mU ∧
      tU (k - 2) = tU (13 + (k - 2 - 13) % 7) + 6 * ((k - 2 - 13) / 7)) := by
    rcases Nat.lt_or_ge (k - 2) 20 with h | h
    · left; simp [mU]; omega
    · right; refine ⟨h, by simp [mU]; omega, by unfold tU; omega⟩
  have hcore := core2w hA x hk gU (fun a b c d e => by have := gU_le a b c d e; omega) mU tU
    (fun m hm => by simp [mU] at hm; omega) chk_U hm
  rw [gU_col hA x] at hcore
  rw [sum_2w hA x, show k + 5 = 7 + (k - 2) by omega, sum_range_add]
  rw [show 7 + (k - 2) = k + 5 by omega]
  have : tU (k - 2) = 2 * (3 * (k + 6) / 7) := by unfold tU; congr 2; omega
  omega

/-- **Weighted window**, for `k ≡ 5 (mod 7)`, `k ≥ 12`: weights `0` on `[x, x+5)`, `2` on
`[x+w, x+w+5)`, `1` on the rest of `[x, x+2w)`; total weight `2w`, bound `2⌊3w/7⌋`. -/
theorem window2w_weighted (hk : 6 ≤ k) (h5 : k % 7 = 5) :
    ∑ y ∈ range (2 * (k + 5) + 2), wt (k + 5) y * ind A (x + y) ≤ 2 * (3 * (k + 6) / 7) := by
  have hm : k - 2 ∈ mW ∨ (20 ≤ k - 2 ∧ 13 + (k - 2 - 13) % 7 ∈ mW ∧
      tU (k - 2) = tU (13 + (k - 2 - 13) % 7) + 6 * ((k - 2 - 13) / 7)) := by
    rcases Nat.lt_or_ge (k - 2) 20 with h | h
    · left; simp [mW]; omega
    · right; refine ⟨h, by simp [mW]; omega, by unfold tU; omega⟩
  have hcore := core2w hA x hk gW (fun a b c d e => gW_le a b c d e) mW tU
    (fun m hm => by simp [mW] at hm; omega) chk_W hm
  rw [gW_col hA x] at hcore
  rw [sum_w2w hA x (by omega), show k + 5 = 7 + (k - 2) by omega, sum_range_add]
  have h7 : ∑ i ∈ range 7, wf i (col A x (7 + (k - 2)) i) = ∑ i ∈ range 7, wcol i (col A x (7 + (k - 2)) i) :=
    sum_congr rfl fun i hi => by rw [mem_range] at hi; simp [wf, hi]
  have hb : ∑ i ∈ range (k - 2), wf (7 + i) (col A x (7 + (k - 2)) (7 + i)) =
      ∑ i ∈ range (k - 2), pc (col A x (7 + (k - 2)) (7 + i)) :=
    sum_congr rfl fun i _ => by simp [wf]
  rw [h7, hb, show 7 + (k - 2) = k + 5 by omega]
  have : tU (k - 2) = 2 * (3 * (k + 6) / 7) := by unfold tU; congr 2; omega
  omega

theorem tails_le (hk : 7 ≤ k) :
    ∑ j ∈ range 5, ind A (x + k + j) ≤
      tb (forbid (col A x (k + 5) 0) (col A x (k + 5) 1) (st (col A x (k + 5)) 2)
        (st (col A x (k + 5)) (k - 5))) := by
  obtain ⟨hc, -, -⟩ := col_word hA x
  unfold forbid
  rw [dig_st _ hc 2 0 (by norm_num), dig_st _ hc 2 1 (by norm_num), dig_st _ hc 2 2 (by norm_num),
    dig_st _ hc (k - 5) 0 (by norm_num), dig_st _ hc (k - 5) 1 (by norm_num),
    dig_st _ hc (k - 5) 2 (by norm_num), dig_st _ hc (k - 5) 3 (by norm_num),
    dig_st _ hc (k - 5) 4 (by norm_num)]
  simp only [sum_range_succ, sum_range_zero, zero_add, Nat.cast_zero, add_zero, Nat.cast_one,
    Nat.cast_ofNat]
  rw [← b2n_ind A (x + k), ← b2n_ind A (x + k + 1), ← b2n_ind A (x + k + 2), ← b2n_ind A (x + k + 3),
    ← b2n_ind A (x + k + 4)]
  apply tb_spec
  all_goals refine nand_of _ _ fun h1 h2 => ?_
  all_goals simp only [beq_iff_eq, Bool.or_eq_true] at h1 h2
  · exact ind_pair hA (by omega) ⟨h2, h1⟩
  · exact ind_pair hA (by omega) ⟨h2, h1⟩
  · exact ind_pair hA (by omega) ⟨h2, h1⟩
  · exact ind_pair hA (by omega) ⟨h2, h1⟩
  · rcases h2 with (h2 | h2) | h2
    · exact ind_pair hA (by push_cast; omega) ⟨col_two x _ h2, h1⟩
    · exact ind_pair hA (by push_cast; omega) ⟨h1, col_one x _ h2⟩
    · exact ind_pair hA (by push_cast; omega) ⟨h1, col_one x _ h2⟩
  · rcases h2 with h2 | h2
    · exact ind_pair hA (by push_cast; omega) ⟨col_two x _ h2, h1⟩
    · exact ind_pair hA (by push_cast; omega) ⟨h1, col_one x _ h2⟩
  · rcases h2 with h2 | h2
    · exact ind_pair hA (by push_cast; omega) ⟨col_two x _ h2, h1⟩
    · exact ind_pair hA (by push_cast; omega) ⟨h1, col_one x _ h2⟩
  · rcases h2 with h2 | h2
    · exact ind_pair hA (by push_cast; omega) ⟨col_two x _ h2, h1⟩
    · exact ind_pair hA (by push_cast; omega) ⟨h1, col_one x _ h2⟩
  · rcases h2 with (h2 | h2) | h2
    · exact ind_pair hA (by push_cast; omega) ⟨col_two x _ h2, h1⟩
    · exact ind_pair hA (by push_cast; omega) ⟨h1, col_one x _ h2⟩
    · exact ind_pair hA (by push_cast; omega) ⟨col_two x _ h2, h1⟩

/-- **Window `2k+5`**, for `k ≡ 3 (mod 7)`, `k ≥ 10`: `|A ∩ [x, x+2k+5)| ≤ ⌊3(2k+5)/7⌋`. -/
theorem window2k5 (hk : 10 ≤ k) (h3 : k % 7 = 3) :
    ∑ y ∈ range (2 * k + 5), ind A (x + y) ≤ 3 * (2 * k + 5) / 7 := by
  obtain ⟨hc, hH, hD⟩ := col_word hA x
  set c := col A x (k + 5)
  set s₀ := st c 2
  set e := st c (2 + (k - 7))
  have he : e < 243 := st_lt c hc _
  have hek : e = st c (k - 5) := by simp only [e]; congr 1; omega
  have hdp := dp_sound c hc hH hD 2 (k - 7)
  simp only [show (2 : ℕ) + 5 = 7 from rfl] at hdp
  have hB := best2k5_spec s₀ e (c 0) (c 1) (hc 0) (hc 1) he (startOK_col hA x)
  have hm : k - 7 ∈ mC ∨ (20 ≤ k - 7 ∧ 13 + (k - 7 - 13) % 7 ∈ mC ∧
      tC (k - 7) = tC (13 + (k - 7 - 13) % 7) + 6 * ((k - 7 - 13) / 7)) := by
    rcases Nat.lt_or_ge (k - 7) 20 with h | h
    · left; simp [mC]; omega
    · right; refine ⟨h, by simp [mC]; omega, by unfold tC; omega⟩
  have := bound_of_chk s₀ _ mC tC (fun m hm => by simp [mC] at hm; omega)
    (chk_C s₀ (start_mem hA x)) (per_of_check s₀ (checkStart_all s₀ (start_mem hA x))) (k - 7) hm
    e he (by omega) _ hdp
  have ht := tails_le hA x (by omega)
  rw [← hek] at ht
  have hg : gU (c 0) (c 1) s₀ false false = ∑ i ∈ range 7, pc (c i) := by
    simp only [gU, s₀, dig_st _ hc 2 0 (by norm_num), dig_st _ hc 2 1 (by norm_num),
      dig_st _ hc 2 2 (by norm_num), dig_st _ hc 2 3 (by norm_num), dig_st _ hc 2 4 (by norm_num)]
    simp [sum_range_succ, b2n]
  rw [sum_2k5 hA x, show k = 7 + (k - 7) by omega, sum_range_add]
  rw [show 7 + (k - 7) = k by omega]
  have : tC (k - 7) = 3 * (2 * k + 5) / 7 := by unfold tC; congr 1; omega
  simp only [c, s₀, e] at *
  omega

end

end Conj38
