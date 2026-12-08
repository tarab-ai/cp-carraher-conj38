import Conj38.Transfer
import Conj38.Check3

/-!
# What the kernel computation certifies

`checkStart_all`: `checkStart s₀ = true` for every valid start state. From it:
`per_of_check` (the periodicity `T^{20} ≤ T^{13} + 6` on the row of `s₀`) and `checkAt_of_check`
(the window checks for the listed `m`).
-/

namespace Conj38

theorem checkStart_all : ∀ s₀ ∈ startStates, checkStart s₀ = true := by
  intro s h
  have hl : startStates =
      (startStates.drop 0).take 5 ++
      (startStates.drop 5).take 5 ++
      (startStates.drop 10).take 5 ++
      (startStates.drop 15).take 5 ++
      (startStates.drop 20).take 5 ++
      (startStates.drop 25).take 5 ++
      (startStates.drop 30).take 5 ++
      (startStates.drop 35).take 5 ++
      (startStates.drop 40).take 5 ++
      (startStates.drop 45).take 5 ++
      (startStates.drop 50).take 5 ++
      (startStates.drop 55).take 5 ++
      (startStates.drop 60).take 5 ++
      (startStates.drop 65).take 5 ++
      (startStates.drop 70).take 5 ++
      (startStates.drop 75).take 5 ++
      (startStates.drop 80).take 5 ++
      (startStates.drop 85).take 5 ++
      (startStates.drop 90).take 5 ++
      (startStates.drop 95).take 4 := by decide
  have c0 := check_0
  have c5 := check_5
  have c10 := check_10
  have c15 := check_15
  have c20 := check_20
  have c25 := check_25
  have c30 := check_30
  have c35 := check_35
  have c40 := check_40
  have c45 := check_45
  have c50 := check_50
  have c55 := check_55
  have c60 := check_60
  have c65 := check_65
  have c70 := check_70
  have c75 := check_75
  have c80 := check_80
  have c85 := check_85
  have c90 := check_90
  have c95 := check_95
  have hall : startStates.all checkStart = true := by
    rw [hl]
    simp only [List.all_append, c0, c5, c10, c15, c20, c25, c30, c35, c40, c45, c50, c55, c60, c65, c70, c75, c80, c85, c90, c95, Bool.and_self]
  exact List.all_eq_true.1 hall s h

theorem scan_spec (BU BW BC s₀ : ℕ) : ∀ f m W, scan BU BW BC f m (run s₀ m) W = true →
    (13 < m → W = run s₀ 13) → ∀ m', m ≤ m' → m' < m + f →
      checkAt BU BW BC m' (run s₀ m') = true ∧ (m' = 20 → perOK (run s₀ 20) (run s₀ 13) = true) := by
  intro f
  induction f with
  | zero => intro m W _ _ m' h1 h2; omega
  | succ f ih =>
    intro m W h hW m' h1 h2
    simp only [scan, Bool.and_eq_true, Bool.or_eq_true, bne_iff_ne, ne_eq] at h
    obtain ⟨⟨hc, hp⟩, hs⟩ := h
    rcases Nat.lt_or_ge m m' with hlt | hge
    · have hs' : scan BU BW BC f (m + 1) (run s₀ (m + 1)) (if m = 13 then run s₀ m else W) = true := hs
      refine ih (m + 1) _ hs' ?_ m' (by omega) (by omega)
      intro h13
      split_ifs with hm
      · subst hm; rfl
      · exact hW (by omega)
    · have : m' = m := by omega
      subst this
      refine ⟨hc, fun h20 => ?_⟩
      subst h20
      rcases hp with hp | hp
      · exact absurd rfl hp
      · rwa [hW (by norm_num)] at hp

theorem checkAt_of_check (s₀ : ℕ) (h : checkStart s₀ = true) (m : ℕ) (hm : m ≤ 20) :
    checkAt (pack (best2w gU s₀) 243) (pack (best2w gW s₀) 243) (pack (best2k5 s₀) 243) m
      (run s₀ m) = true :=
  (scan_spec _ _ _ s₀ 21 0 0 h (by omega) m (by omega) (by omega)).1

theorem per_of_check (s₀ : ℕ) (h : checkStart s₀ = true) :
    PerLE (runA s₀ 20) (runA s₀ 13) 6 := by
  have hp := (scan_spec _ _ _ s₀ 21 0 0 h (by omega) 20 (by omega) (by omega)).2 rfl
  intro s hs hU
  unfold perOK at hp
  rw [List.all_eq_true] at hp
  have := hp s (List.mem_range.2 hs)
  rw [eget_run _ _ (by norm_num) s hs, eget_run _ _ (by norm_num) s hs] at this
  simp only [Bool.or_eq_true, beq_iff_eq, Bool.and_eq_true, bne_iff_ne, ne_eq,
    decide_eq_true_eq] at this
  omega

theorem chk_spec {B V t : ℕ} (h : chk B V t = true) (e : ℕ) (he : e < 243) (hV : eget V e ≠ 0)
    (hB : eget B e ≠ 0) : eget B e + eget V e ≤ t + 2 := by
  unfold chk at h
  rw [List.all_eq_true] at h
  have := h e (List.mem_range.2 he)
  simp only [Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq] at this
  omega

/-- Generic bound: the window check for base exponents in `L`, extended to all `m` by the
periodicity. -/
theorem bound_of_chk (s₀ B : ℕ) (L : List ℕ) (T : ℕ → ℕ) (hL : ∀ m ∈ L, m ≤ 200)
    (hchk : ∀ m ∈ L, chk B (run s₀ m) (T m) = true)
    (hper : PerLE (runA s₀ 20) (runA s₀ 13) 6) (m : ℕ)
    (hm : m ∈ L ∨ (20 ≤ m ∧ 13 + (m - 13) % 7 ∈ L ∧ T m = T (13 + (m - 13) % 7) + 6 * ((m - 13) / 7)))
    (e : ℕ) (he : e < 243) (hB : eget B e ≠ 0) (v : ℕ) (hv : 1 + v ≤ runA s₀ m e) :
    eget B e + 1 + v ≤ T m + 2 := by
  rcases hm with hm | ⟨h20, hm0, hT⟩
  · have := chk_spec (hchk m hm) e he (by rw [eget_run _ _ (hL m hm) e he]; omega) hB
    rw [eget_run _ _ (hL m hm) e he] at this
    omega
  · set m₀ := 13 + (m - 13) % 7
    set q := (m - 13) / 7
    have hmq : m = m₀ + 7 * q := by omega
    have hp := runA_per s₀ hper m₀ (by omega) q e he (by rw [← hmq]; omega)
    rw [← hmq] at hp
    have := chk_spec (hchk m₀ hm0) e he (by rw [eget_run _ _ (hL m₀ hm0) e he]; omega) hB
    rw [eget_run _ _ (hL m₀ hm0) e he] at this
    omega

/-! ### The tables of best start blocks -/

theorem foldl_ge {α : Type*} (l : List α) (P : α → Bool) (F : α → ℕ) (acc : ℕ) :
    acc ≤ l.foldl (fun a x => if P x then max a (F x) else a) acc ∧
      ∀ x ∈ l, P x = true → F x ≤ l.foldl (fun a x => if P x then max a (F x) else a) acc := by
  induction l generalizing acc with
  | nil => simp
  | cons y l ih =>
    simp only [List.foldl_cons, List.mem_cons]
    have h := ih (if P y then max acc (F y) else acc)
    refine ⟨le_trans (by split_ifs <;> omega) h.1, ?_⟩
    rintro x (rfl | hx) hP
    · exact le_trans (by simp only [hP, ite_true]; omega) h.1
    · exact h.2 x hx hP

theorem foldl_le {α : Type*} (l : List α) (P : α → Bool) (F : α → ℕ) (acc B : ℕ) (hacc : acc ≤ B)
    (hF : ∀ x ∈ l, F x ≤ B) : l.foldl (fun a x => if P x then max a (F x) else a) acc ≤ B := by
  induction l generalizing acc with
  | nil => simpa
  | cons y l ih =>
    simp only [List.foldl_cons]
    exact ih _ (by split_ifs <;> [exact max_le hacc (hF y (by simp)); exact hacc])
      (fun x hx => hF x (by simp [hx]))

theorem mem_combos (a₀ a₁ : ℕ) (h₀ : a₀ < 3) (h₁ : a₁ < 3) (p q : Bool) :
    (a₀, a₁, p, q) ∈ combos := by
  interval_cases a₀ <;> interval_cases a₁ <;> cases p <;> cases q <;> decide

theorem pc_le (c : ℕ) : pc c ≤ 1 := by unfold pc; split_ifs <;> omega
theorem b2n_le (b : Bool) : b2n b ≤ 1 := by unfold b2n; split_ifs <;> omega
theorem wcol_le (i c : ℕ) : wcol i c ≤ 2 := by unfold wcol; split_ifs <;> omega

theorem gU_le (a₀ a₁ s₀ : ℕ) (p q : Bool) : gU a₀ a₁ s₀ p q ≤ 9 := by
  unfold gU
  have := pc_le a₀; have := pc_le a₁; have := pc_le (dig s₀ 0); have := pc_le (dig s₀ 1)
  have := pc_le (dig s₀ 2); have := pc_le (dig s₀ 3); have := pc_le (dig s₀ 4)
  have := b2n_le p; have := b2n_le q
  omega

theorem gW_le (a₀ a₁ s₀ : ℕ) (p q : Bool) : gW a₀ a₁ s₀ p q ≤ 16 := by
  unfold gW
  have := wcol_le 0 a₀; have := wcol_le 1 a₁; have := wcol_le 2 (dig s₀ 0)
  have := wcol_le 3 (dig s₀ 1); have := wcol_le 4 (dig s₀ 2); have := wcol_le 5 (dig s₀ 3)
  have := wcol_le 6 (dig s₀ 4); have := b2n_le p; have := b2n_le q
  omega

theorem tb_le (F : ℕ) : tb F ≤ 3 := by
  unfold tb
  by_cases hF : F < 32
  · interval_cases F <;> decide
  · rw [List.getD_eq_default _ _ (by simp [tbList]; omega)]; omega

theorem best2w_spec (g : ℕ → ℕ → ℕ → Bool → Bool → ℕ) (hg : ∀ a₀ a₁ s₀ p q, g a₀ a₁ s₀ p q ≤ 16)
    (s₀ e a₀ a₁ : ℕ) (h₀ : a₀ < 3) (h₁ : a₁ < 3) (p q : Bool) (he : e < 243)
    (hf : feas2w s₀ e a₀ a₁ p q = true) :
    g a₀ a₁ s₀ p q + 1 ≤ eget (pack (best2w g s₀) 243) e := by
  rw [eget_pack _ _ _ e he]
  · unfold best2w
    exact (foldl_ge combos (fun x => feas2w s₀ e x.1 x.2.1 x.2.2.1 x.2.2.2)
      (fun x => g x.1 x.2.1 s₀ x.2.2.1 x.2.2.2 + 1) 0).2 _
      (mem_combos a₀ a₁ h₀ h₁ p q) hf
  · intro i _
    have := foldl_le combos (fun x => feas2w s₀ i x.1 x.2.1 x.2.2.1 x.2.2.2)
      (fun x => g x.1 x.2.1 s₀ x.2.2.1 x.2.2.2 + 1) 0 17 (by omega)
      (fun x _ => by have := hg x.1 x.2.1 s₀ x.2.2.1 x.2.2.2; omega)
    unfold best2w; omega

theorem best2k5_spec (s₀ e a₀ a₁ : ℕ) (h₀ : a₀ < 3) (h₁ : a₁ < 3) (he : e < 243)
    (hf : startOK a₀ a₁ s₀ = true) :
    gU a₀ a₁ s₀ false false + tb (forbid a₀ a₁ s₀ e) + 1 ≤ eget (pack (best2k5 s₀) 243) e := by
  have hP : (fun x : ℕ × ℕ × Bool × Bool => !x.2.2.1 && !x.2.2.2 && startOK x.1 x.2.1 s₀)
      (a₀, a₁, false, false) = true := by
    show (!false && !false && startOK a₀ a₁ s₀) = true
    rw [hf]; rfl
  have h := (foldl_ge combos (fun x => !x.2.2.1 && !x.2.2.2 && startOK x.1 x.2.1 s₀)
      (fun x => gU x.1 x.2.1 s₀ false false + tb (forbid x.1 x.2.1 s₀ e) + 1) 0).2
      (a₀, a₁, false, false) (mem_combos a₀ a₁ h₀ h₁ false false) hP
  have hb : ∀ i < 243, best2k5 s₀ i < 256 := by
    intro i _
    have := foldl_le combos (fun x => !x.2.2.1 && !x.2.2.2 && startOK x.1 x.2.1 s₀)
      (fun x => gU x.1 x.2.1 s₀ false false + tb (forbid x.1 x.2.1 s₀ i) + 1) 0 13 (by omega)
      (fun x _ => by
        have := gU_le x.1 x.2.1 s₀ false false; have := tb_le (forbid x.1 x.2.1 s₀ i); omega)
    unfold best2k5; omega
  rw [eget_pack _ _ hb e he]
  unfold best2k5
  exact h

end Conj38
