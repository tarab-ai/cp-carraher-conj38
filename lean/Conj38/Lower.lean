import Conj38.Basic

/-!
# The lower bound: rotation sets (Lemma 7, Theorem 3)

`rot b w p = {n ∈ ℤ : (b n) mod w < p}`, which is `{n : {n b / w} < p / w}` (`rot_iff_fract`).

* `rot_free`: if `p ≤ (b d) mod w ≤ w - p` for all `d ∈ D`, the set is `D`-free.
* `cnt_rot_self`: for `b = p` the count is exact: `|R ∩ [0,N)| = ⌊(pN + w - p)/w⌋`
  (telescoping; no coprimality needed).
* `cnt_rot_period`: for `gcd(b, w) = 1`, each period holds exactly `p` elements.
* `lower_bound`: for `k ≥ 6`, `k ∉ {7, 12}`, a `{1,k,k+5}`-free rotation set with
  `|R ∩ [0, N)| ≥ c(k) N - (2k+5)`.
-/

namespace Conj38

open Finset

/-- The rotation set. -/
def rot (b w p : ℤ) : Set ℤ := {n | (b * n) % w < p}

theorem rot_iff_fract (b p n : ℤ) (w : ℕ) (hw : 0 < w) :
    n ∈ rot b w p ↔ Int.fract (((b * n : ℤ) : ℝ) / ((w : ℤ) : ℝ)) < (p : ℝ) / w := by
  rw [show (((w : ℤ) : ℝ)) = ((w : ℕ) : ℝ) by norm_cast, Int.fract_div_intCast_eq_div_intCast_mod,
    div_lt_div_iff_of_pos_right (by exact_mod_cast hw)]
  simp only [rot, Set.mem_ofPred_eq]
  exact_mod_cast Iff.rfl

theorem emod_of_bounds {a w r q : ℤ} (h : a = r + w * q) (h0 : 0 ≤ r) (h1 : r < w) : a % w = r := by
  rw [h, Int.add_mul_emod_self_left, Int.emod_eq_of_lt h0 h1]

/-- **Lemma 7 (rotation sets).** -/
theorem rot_free (D : Set ℕ) (b w p : ℤ) (hw : 0 < w)
    (hD : ∀ d ∈ D, p ≤ (b * d) % w ∧ (b * d) % w ≤ w - p) : DFree D (rot b w p) := by
  intro a ha a' ha' d hd h
  simp only [rot, Set.mem_ofPred_eq] at ha ha'
  have hr := hD d hd
  have e : b * a = b * a' + b * d := by rw [← h]; ring
  have h1 : (b * a) % w = ((b * a') % w + (b * d) % w) % w := by rw [e, Int.add_emod]
  have hu0 : 0 ≤ (b * a') % w := Int.emod_nonneg _ hw.ne'
  have h2 : ((b * a') % w + (b * d) % w) % w = (b * a') % w + (b * d) % w :=
    Int.emod_eq_of_lt (by omega) (by omega)
  omega

/-! ### Counting -/

theorem ind_rot_nat (b w p : ℕ) (n : ℕ) :
    ind (rot b w p) n = if (b * n) % w < p then 1 else 0 := by
  unfold ind rot
  simp only [Set.mem_ofPred_eq]
  congr 1
  apply propext
  exact_mod_cast Iff.rfl

/-- Telescoping count for `b = p`. -/
theorem cnt_rot_self (w p : ℕ) (hp : 0 < p) (hpw : p ≤ w) (N : ℕ) :
    cnt (rot p w p) N = (p * N + (w - p)) / w := by
  have hw : 0 < w := lt_of_lt_of_le hp hpw
  induction N with
  | zero => simp [cnt, Nat.div_eq_of_lt (show w - p < w by omega)]
  | succ N ih =>
    rw [cnt, sum_range_succ, ← cnt, ih, ind_rot_nat]
    have hd := Nat.div_add_mod (p * N) w
    have hr := Nat.mod_lt (p * N) hw
    set q := p * N / w
    set r := p * N % w
    have hwq : w * (q + 1) = w * q + w := by ring
    have e1 : (p * (N + 1) + (w - p)) / w = q + 1 := by
      rw [show p * (N + 1) + (w - p) = r + w * (q + 1) by
        rw [mul_add, mul_one]; omega, Nat.add_mul_div_left _ _ hw, Nat.div_eq_of_lt hr]
      ring
    rw [e1, show p * N + (w - p) = (r + (w - p)) + w * q by omega,
      Nat.add_mul_div_left _ _ hw]
    split_ifs with h
    · rw [Nat.div_eq_of_lt (show r + (w - p) < w by omega)]; ring
    · rw [Nat.div_eq_of_lt_le (k := 1) (by omega) (by omega)]; omega

/-- Per-period count for coprime `b, w`. -/
theorem sum_rot_period (b w p : ℕ) (hw : 0 < w) (hcop : Nat.Coprime b w) (hpw : p ≤ w) :
    ∑ n ∈ range w, ind (rot b w p) n = p := by
  simp only [ind_rot_nat]
  have hinj : Set.InjOn (fun n => (b * n) % w) (range w : Set ℕ) := by
    intro n hn n' hn' h
    simp only [coe_range, Set.mem_Iio] at hn hn'
    have : n ≡ n' [MOD w] := Nat.ModEq.cancel_left_of_coprime (Nat.gcd_comm b w ▸ hcop) h
    exact Nat.ModEq.eq_of_lt_of_lt this hn hn'
  have himg : (range w).image (fun n => (b * n) % w) = range w := by
    apply eq_of_subset_of_card_le
    · intro r hr; simp only [mem_image] at hr; obtain ⟨n, -, rfl⟩ := hr
      exact mem_range.2 (Nat.mod_lt _ hw)
    · rw [card_image_of_injOn hinj]
  rw [← sum_image (f := fun r => if r < p then 1 else 0) hinj, himg, sum_boole]
  rw [show (range w).filter (fun r => r < p) = range p by
    ext r; simp only [mem_filter, mem_range]; omega]
  simp

theorem ind_rot_periodic (b w p : ℕ) (n : ℕ) : ind (rot b w p) (n + w) = ind (rot b w p) n := by
  have := ind_rot_nat b w p (n + w)
  push_cast at this
  rw [this, ind_rot_nat, show b * (n + w) = b * n + w * b by ring, Nat.add_mul_mod_self_left]

theorem cnt_rot_mul (b w p : ℕ) (hw : 0 < w) (hcop : Nat.Coprime b w) (hpw : p ≤ w) (q : ℕ) :
    cnt (rot b w p) (q * w) = q * p := by
  induction q with
  | zero => simp [cnt]
  | succ q ih =>
    rw [cnt, show (q + 1) * w = q * w + w by ring, sum_range_add, ← cnt, ih]
    have : ∑ y ∈ range w, ind (rot b w p) ((q * w + y : ℕ) : ℤ) = ∑ y ∈ range w, ind (rot b w p) y := by
      refine sum_congr rfl fun y _ => ?_
      rw [ind_rot_nat, ind_rot_nat, show b * (q * w + y) = b * y + w * (b * q) by ring,
        Nat.add_mul_mod_self_left]
    rw [this, sum_rot_period b w p hw hcop hpw]; ring

theorem cnt_mono (A : Set ℤ) {M N : ℕ} (h : M ≤ N) : cnt A M ≤ cnt A N :=
  sum_le_sum_of_subset (range_subset_range.2 h)

/-! ### Theorem 3 -/

/-- Case `k ≢ 3 (mod 7)`: `b = p = ⌊3w/7⌋`, `w = k + 6`. -/
theorem rot_free_main (k : ℕ) (hk : 6 ≤ k) (h7 : k ≠ 7) (h12 : k ≠ 12) (h3 : k % 7 ≠ 3) :
    DFree (Dk k) (rot (3 * (k + 6) / 7 : ℕ) (k + 6 : ℕ) (3 * (k + 6) / 7 : ℕ)) := by
  have hp1 : 7 * (3 * (k + 6) / 7) ≤ 3 * (k + 6) := by omega
  have hp2 : 3 * (k + 6) < 7 * (3 * (k + 6) / 7) + 7 := by omega
  have h5t : 2 * (k + 6) ≤ 5 * (3 * (k + 6) / 7) := by
    rcases Nat.lt_or_ge k 30 with h | h
    · interval_cases k <;> omega
    · omega
  generalize 3 * (k + 6) / 7 = p at hp1 hp2 h5t ⊢
  apply rot_free _ _ _ _ (by positivity)
  intro d hd
  simp only [Dk, Set.mem_insert_iff, Set.mem_singleton_iff] at hd
  rcases hd with h | h | h <;> rw [h]
  · have e : (p : ℤ) * ((1 : ℕ) : ℤ) = (p : ℤ) + ((k + 6 : ℕ) : ℤ) * 0 := by push_cast; ring
    rw [emod_of_bounds e (by positivity) (by push_cast; omega)]
    push_cast; omega
  · have e : (p : ℤ) * (k : ℤ) = (3 * ((k : ℤ) + 6) - 6 * p) + ((k + 6 : ℕ) : ℤ) * (p - 3) := by
      push_cast; ring
    rw [emod_of_bounds e (by omega) (by push_cast; omega)]
    push_cast; omega
  · have e : (p : ℤ) * ((k + 5 : ℕ) : ℤ) = (((k : ℤ) + 6) - p) + ((k + 6 : ℕ) : ℤ) * (p - 1) := by
      push_cast; ring
    rw [emod_of_bounds e (by omega) (by push_cast; omega)]
    push_cast; omega

/-- Case `k = 7j + 3`: `w' = 14j + 11`, `b = 6j + 5`, `p = 6j + 4`. -/
theorem rot_free_three (j : ℕ) :
    DFree (Dk (7 * j + 3)) (rot (6 * j + 5 : ℕ) (14 * j + 11 : ℕ) (6 * j + 4 : ℕ)) := by
  apply rot_free _ _ _ _ (by positivity)
  intro d hd
  simp only [Dk, Set.mem_insert_iff, Set.mem_singleton_iff] at hd
  rcases hd with h | h | h <;> rw [h]
  · have e : ((6 * j + 5 : ℕ) : ℤ) * ((1 : ℕ) : ℤ) = (6 * j + 5 : ℤ) + ((14 * j + 11 : ℕ) : ℤ) * 0 := by
      push_cast; ring
    rw [emod_of_bounds e (by positivity) (by push_cast; omega)]
    push_cast; omega
  · have e : ((6 * j + 5 : ℕ) : ℤ) * ((7 * j + 3 : ℕ) : ℤ) =
        (6 * j + 4 : ℤ) + ((14 * j + 11 : ℕ) : ℤ) * (3 * j + 1) := by push_cast; ring
    rw [emod_of_bounds e (by positivity) (by push_cast; omega)]
    push_cast; omega
  · have e : ((6 * j + 5 : ℕ) : ℤ) * ((7 * j + 3 + 5 : ℕ) : ℤ) =
        (8 * j + 7 : ℤ) + ((14 * j + 11 : ℕ) : ℤ) * (3 * j + 3) := by push_cast; ring
    rw [emod_of_bounds e (by positivity) (by push_cast; omega)]
    push_cast; omega

theorem coprime_three (j : ℕ) : Nat.Coprime (6 * j + 5) (14 * j + 11) := by
  rw [← Nat.isCoprime_iff_coprime]
  exact ⟨-(7 * j + 2), 3 * j + 1, by push_cast; ring⟩

/-- **Theorem 3 (lower bound).** For `k ≥ 6`, `k ∉ {7, 12}`, there is a `{1, k, k+5}`-free
rotation set `R` with `|R ∩ [0, N)| ≥ c(k) · N - (2k + 5)` for every `N`. -/
theorem lower_bound (k : ℕ) (hk : 6 ≤ k) (h7 : k ≠ 7) (h12 : k ≠ 12) :
    ∃ b w p : ℕ, DFree (Dk k) (rot b w p) ∧ (cval k : ℝ) = (p : ℝ) / w ∧
      ∀ N : ℕ, (cval k : ℝ) * N - (2 * k + 5) ≤ cnt (rot b w p) N := by
  by_cases h3 : k % 7 = 3
  · obtain ⟨j, rfl⟩ : ∃ j, k = 7 * j + 3 := ⟨k / 7, by omega⟩
    refine ⟨6 * j + 5, 14 * j + 11, 6 * j + 4, rot_free_three j, ?_, ?_⟩
    · rw [(cval_short _).2 h3, show 3 * (2 * (7 * j + 3) + 5) / 7 = 6 * j + 4 by omega]
      push_cast; ring_nf
    · intro N
      have hc : (cval (7 * j + 3) : ℝ) = (6 * j + 4) / (14 * j + 11) := by
        rw [(cval_short _).2 h3, show 3 * (2 * (7 * j + 3) + 5) / 7 = 6 * j + 4 by omega]
        push_cast; ring_nf
      set w := 14 * j + 11
      have hq := cnt_mono (rot (6 * j + 5 : ℕ) (w : ℕ) (6 * j + 4 : ℕ)) (Nat.div_mul_le_self N w)
      rw [cnt_rot_mul _ _ _ (by omega) (coprime_three j) (by omega)] at hq
      have hdm := Nat.div_add_mod N w
      have hml := Nat.mod_lt N (show 0 < w by omega)
      have h1 : ((N / w : ℕ) : ℝ) * w + (N % w : ℕ) = N := by exact_mod_cast (by linarith [hdm] : N / w * w + N % w = N)
      have h2 : ((N % w : ℕ) : ℝ) < w := by exact_mod_cast hml
      have h3' : ((N / w * (6 * j + 4) : ℕ) : ℝ) ≤ cnt (rot (6 * j + 5 : ℕ) (w : ℕ) (6 * j + 4 : ℕ)) N := by
        exact_mod_cast hq
      rw [hc, sub_le_iff_le_add, div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
      have hw : (0 : ℝ) ≤ (w : ℝ) := by positivity
      have hw' : ((w : ℕ) : ℝ) = 14 * j + 11 := by simp only [w]; push_cast; ring
      push_cast at h3' h1 h2 hw ⊢
      rw [hw'] at h1 h2 hw
      nlinarith [mul_le_mul_of_nonneg_right h3' hw, mul_le_mul_of_nonneg_left h2.le
        (show (0 : ℝ) ≤ 6 * j + 4 by positivity)]
  · set w := k + 6
    set p := 3 * (k + 6) / 7
    refine ⟨p, w, p, rot_free_main k hk h7 h12 h3, ?_, ?_⟩
    · rw [(cval_short _).1 h3]; simp only [p, w]; push_cast; ring
    · intro N
      have hc : (cval k : ℝ) = (p : ℝ) / w := by
        rw [(cval_short _).1 h3]; simp only [p, w]; push_cast; ring
      rw [hc, cnt_rot_self w p (by omega) (by omega)]
      have hd := Nat.div_add_mod (p * N + (w - p)) w
      have hml := Nat.mod_lt (p * N + (w - p)) (show 0 < w by omega)
      have hpw : p ≤ w := by omega
      have h1 : (w : ℝ) * ((p * N + (w - p)) / w : ℕ) + ((p * N + (w - p)) % w : ℕ) =
          (p : ℝ) * N + w - p := by
        have := congrArg (fun z : ℕ => (z : ℝ)) hd
        simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_sub hpw] at this
        linarith
      have h2 : (((p * N + (w - p)) % w : ℕ) : ℝ) < w := by exact_mod_cast hml
      have hw : (0 : ℝ) < w := by positivity
      rw [sub_le_iff_le_add, div_mul_eq_mul_div, div_le_iff₀ hw]
      have hp' : (p : ℝ) ≤ w := by exact_mod_cast hpw
      have hk' : (w : ℝ) ≤ 2 * k + 5 := by simp only [w]; push_cast; linarith [(show (6:ℝ) ≤ k by exact_mod_cast hk)]
      nlinarith

end Conj38
