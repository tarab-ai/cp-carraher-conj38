import Conj38.Compute

/-!
# Correctness of the transfer computation

* `eget_pack`: reading a packed table.
* `eget_run`: the packed table `run` agrees with `runA` (for `m ≤ 200`).
* `runA_per`: from `T^{20} ≤ T^{13} + 6` (checked) to `T^{m+7q} ≤ T^m + 6q` for `m ≥ 13`.
* `dp_sound`: every admissible column word is dominated by `runA`.
-/

namespace Conj38

/-! ### Packed tables -/

theorem pack_lt (f : ℕ → ℕ) (n : ℕ) (h : ∀ i < n, f i < 256) : pack f n < 256 ^ n := by
  induction n with
  | zero => simp [pack]
  | succ n ih =>
    have h1 := ih (fun i hi => h i (by omega))
    have h2 := h n (by omega)
    simp only [pack, pow_succ]
    nlinarith [pow_pos (show (0:ℕ) < 256 by norm_num) n]

theorem eget_pack (f : ℕ → ℕ) (n : ℕ) (h : ∀ i < n, f i < 256) (s : ℕ) (hs : s < n) :
    eget (pack f n) s = f s := by
  induction n with
  | zero => omega
  | succ n ih =>
    have hlt := pack_lt f n (fun i hi => h i (by omega))
    simp only [eget, pack]
    rcases Nat.lt_or_ge s n with hsn | hsn
    · have hpow : 256 ^ n = 256 ^ s * 256 ^ (n - s) := by
        rw [← pow_add]; congr 1; omega
      have h256 : 256 ^ (n - s) = 256 * 256 ^ (n - s - 1) := by
        rw [← pow_succ']; congr 1; omega
      rw [hpow, show pack f n + f n * (256 ^ s * 256 ^ (n - s)) =
        pack f n + 256 ^ s * (f n * 256 ^ (n - s)) by ring,
        Nat.add_mul_div_left _ _ (by positivity), h256,
        show f n * (256 * 256 ^ (n - s - 1)) = 256 * (f n * 256 ^ (n - s - 1)) by ring,
        Nat.add_mul_mod_self_left]
      exact ih (fun i hi => h i (by omega)) hsn
    · have hs' : s = n := by omega
      subst hs'
      rw [show pack f s + f s * 256 ^ s = pack f s + 256 ^ s * f s by ring,
        Nat.add_mul_div_left _ _ (by positivity), Nat.div_eq_of_lt hlt, zero_add]
      exact Nat.mod_eq_of_lt (h s (by omega))

/-! ### `stepA` -/

theorem candA_le (V : ℕ → ℕ) (B : ℕ) (hV : ∀ i < 243, V i ≤ B) (x r c : ℕ) (hx : x < 3)
    (hr : r < 81) : candA V x r c ≤ B + 1 := by
  unfold candA
  split_ifs
  · have := hV (x + 3 * r) (by omega); unfold pc; split_ifs <;> omega
  · omega

theorem stepA_le (V : ℕ → ℕ) (B : ℕ) (hV : ∀ i < 243, V i ≤ B) (s : ℕ) : stepA V s ≤ B + 1 := by
  unfold stepA
  have h81 : s % 81 < 81 := Nat.mod_lt _ (by norm_num)
  have := candA_le V B hV 0 _ (s / 81) (by norm_num) h81
  have := candA_le V B hV 1 _ (s / 81) (by norm_num) h81
  have := candA_le V B hV 2 _ (s / 81) (by norm_num) h81
  omega

theorem candA_congr (V W : ℕ → ℕ) (h : ∀ i < 243, V i = W i) (x r c : ℕ) (hx : x < 3)
    (hr : r < 81) : candA V x r c = candA W x r c := by
  unfold candA; rw [h _ (by omega)]

theorem stepA_congr (V W : ℕ → ℕ) (h : ∀ i < 243, V i = W i) (s : ℕ) :
    stepA V s = stepA W s := by
  unfold stepA
  have h81 : s % 81 < 81 := Nat.mod_lt _ (by norm_num)
  rw [candA_congr V W h 0 _ _ (by norm_num) h81, candA_congr V W h 1 _ _ (by norm_num) h81,
    candA_congr V W h 2 _ _ (by norm_num) h81]

theorem runA_le (s₀ m : ℕ) : ∀ i, runA s₀ m i ≤ m + 1 := by
  induction m with
  | zero => intro i; simp only [runA]; split_ifs <;> omega
  | succ m ih => intro i; exact stepA_le _ _ (fun j _ => ih j) i

theorem eget_pow (s₀ s : ℕ) : eget (256 ^ s₀) s = if s = s₀ then 1 else 0 := by
  unfold eget
  rcases lt_trichotomy s s₀ with h | h | h
  · rw [if_neg (by omega), show s₀ = s + (s₀ - s - 1) + 1 by omega, pow_succ, pow_add,
      mul_assoc, Nat.mul_div_cancel_left _ (by positivity)]
    simp
  · subst h; simp
  · rw [if_neg (by omega), Nat.div_eq_of_lt (Nat.pow_lt_pow_right (by norm_num) h)]

theorem eget_run (s₀ m : ℕ) (hm : m ≤ 200) : ∀ s < 243, eget (run s₀ m) s = runA s₀ m s := by
  induction m with
  | zero => intro s _; simp only [run, runA]; exact eget_pow s₀ s
  | succ m ih =>
    intro s hs
    have ih' := ih (by omega)
    simp only [run, runA, next]
    rw [eget_pack _ _ _ s hs]
    · exact stepA_congr _ _ ih' s
    · intro i _
      rw [stepA_congr _ _ ih' i]
      have := stepA_le (runA s₀ m) (m + 1) (fun j _ => runA_le s₀ m j) i
      omega

/-! ### Periodicity -/

/-- `U ≤ W + d` on reachable entries, and reachability of `U` implies that of `W`. -/
def PerLE (U W : ℕ → ℕ) (d : ℕ) : Prop := ∀ s < 243, U s ≠ 0 → W s ≠ 0 ∧ U s ≤ W s + d

theorem candA_mono (U W : ℕ → ℕ) (d : ℕ) (h : PerLE U W d) (x r c : ℕ) (hx : x < 3)
    (hr : r < 81) : candA U x r c ≠ 0 → candA W x r c ≠ 0 ∧ candA U x r c ≤ candA W x r c + d := by
  unfold candA
  intro hU
  have hi := h (x + 3 * r) (by omega)
  by_cases hk : okStep (x + 3 * r) c = true
  · by_cases hu : U (x + 3 * r) = 0
    · rw [if_neg (by simp [hu])] at hU; exact absurd rfl hU
    · have := hi hu
      have hw := this.1
      simp only [hk, Bool.true_and, bne_iff_ne, ne_eq, hu, hw, not_false_eq_true, if_true]
      omega
  · rw [if_neg (by simp [hk])] at hU; exact absurd rfl hU

theorem stepA_mono (U W : ℕ → ℕ) (d : ℕ) (h : PerLE U W d) : PerLE (stepA U) (stepA W) d := by
  intro s _ hs
  unfold stepA at hs ⊢
  have h81 : s % 81 < 81 := Nat.mod_lt _ (by norm_num)
  have h0 := candA_mono U W d h 0 _ (s / 81) (by norm_num) h81
  have h1 := candA_mono U W d h 1 _ (s / 81) (by norm_num) h81
  have h2 := candA_mono U W d h 2 _ (s / 81) (by norm_num) h81
  omega

theorem perLE_trans {U V W : ℕ → ℕ} {d e : ℕ} (h1 : PerLE U V d) (h2 : PerLE V W e) :
    PerLE U W (d + e) := by
  intro s hs hU
  have := h1 s hs hU
  have := h2 s hs this.1
  omega

theorem runA_per7 (s₀ : ℕ) (h : PerLE (runA s₀ 20) (runA s₀ 13) 6) (m : ℕ) (hm : 13 ≤ m) :
    PerLE (runA s₀ (m + 7)) (runA s₀ m) 6 := by
  induction m, hm using Nat.le_induction with
  | base => exact h
  | succ m _ ih => exact stepA_mono _ _ _ ih

theorem runA_per (s₀ : ℕ) (h : PerLE (runA s₀ 20) (runA s₀ 13) 6) (m : ℕ) (hm : 13 ≤ m)
    (q : ℕ) : PerLE (runA s₀ (m + 7 * q)) (runA s₀ m) (6 * q) := by
  induction q with
  | zero => intro s _ hs; simpa using hs
  | succ q ih =>
    have := perLE_trans (runA_per7 s₀ h (m + 7 * q) (by omega)) ih
    rw [show m + 7 * q + 7 = m + 7 * (q + 1) by ring, show 6 + 6 * q = 6 * (q + 1) by ring] at this
    exact this

/-! ### Column words -/

/-- The state of columns `j, …, j+4` of the word `c`. -/
def st (c : ℕ → ℕ) (j : ℕ) : ℕ := c j + 3 * c (j + 1) + 9 * c (j + 2) + 27 * c (j + 3) + 81 * c (j + 4)

theorem st_lt (c : ℕ → ℕ) (hc : ∀ i, c i < 3) (j : ℕ) : st c j < 243 := by
  unfold st; have := hc j; have := hc (j+1); have := hc (j+2); have := hc (j+3); have := hc (j+4)
  omega

theorem dig_st (c : ℕ → ℕ) (hc : ∀ i, c i < 3) (j i : ℕ) (hi : i < 5) : dig (st c j) i = c (j + i) := by
  unfold st dig
  have := hc j; have := hc (j+1); have := hc (j+2); have := hc (j+3); have := hc (j+4)
  interval_cases i <;> simp <;> omega

theorem st_succ (c : ℕ → ℕ) (hc : ∀ i, c i < 3) (j : ℕ) :
    st c (j + 1) % 81 = st c j / 3 ∧ st c (j + 1) / 81 = c (j + 5) ∧ st c j % 3 = c j ∧
      st c j / 81 = c (j + 4) := by
  have h0 := hc j; have h1 := hc (j+1); have h2 := hc (j+2); have h3 := hc (j+3)
  have h4 := hc (j+4); have h5 := hc (j+5)
  simp only [st, show j + 1 + 1 = j + 2 from rfl, show j + 1 + 2 = j + 3 from rfl,
    show j + 1 + 3 = j + 4 from rfl, show j + 1 + 4 = j + 5 from rfl]
  omega

/-- Dynamic-programming soundness: along an admissible word, the transfer table dominates the
number of chosen cells in the new columns. -/
theorem dp_sound (c : ℕ → ℕ) (hc : ∀ i, c i < 3) (hH : ∀ i, hz (c i) (c (i + 1)) = true)
    (hD : ∀ i, dg (c i) (c (i + 5)) = true) (j m : ℕ) :
    1 + ∑ i ∈ Finset.range m, pc (c (j + 5 + i)) ≤ runA (st c j) m (st c (j + m)) := by
  induction m with
  | zero => simp [runA]
  | succ m ih =>
    rw [Finset.sum_range_succ]
    simp only [runA]
    set s := st c (j + m)
    set s' := st c (j + (m + 1))
    obtain ⟨e1, e2, hs0, hs4⟩ := st_succ c hc (j + m)
    rw [show j + m + 1 = j + (m + 1) by ring, show j + m + 5 = j + 5 + m by ring] at *
    have e3 : s % 3 + 3 * (s / 3) = s := by omega
    have hok : okStep s (c (j + 5 + m)) = true := by
      unfold okStep
      rw [hs0, hs4, show j + 5 + m = j + m + 4 + 1 by ring, hH, Bool.true_and,
        show j + m + 4 + 1 = j + m + 5 by ring, hD]
    have hcand : candA (runA (st c j) m) (c (j + m)) (s / 3) (c (j + 5 + m)) =
        runA (st c j) m s + pc (c (j + 5 + m)) := by
      unfold candA
      rw [← hs0, e3, hok]
      simp only [Bool.true_and, bne_iff_ne, ne_eq]
      rw [if_pos (by omega)]
    unfold stepA
    rw [e1, e2]
    have hx := hc (j + m)
    have : candA (runA (st c j) m) (c (j + m)) (s / 3) (c (j + 5 + m)) ≤
        max (candA (runA (st c j) m) 0 (s / 3) (c (j + 5 + m)))
          (max (candA (runA (st c j) m) 1 (s / 3) (c (j + 5 + m)))
            (candA (runA (st c j) m) 2 (s / 3) (c (j + 5 + m)))) := by
      interval_cases (c (j + m)) <;> omega
    simp only [s] at this hcand ih ⊢
    omega

end Conj38
