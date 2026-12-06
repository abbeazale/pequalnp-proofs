import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_28148

private def adj : List (List ℕ) :=
  [[15, 21], [19, 20], [3, 8], [1, 4], [5, 10], [3, 6], [7, 12], [2, 3], [9, 14], [3, 10],
   [11, 16], [5, 12], [13, 18], [7, 8], [15, 20], [9, 16], [17, 21], [11, 18], [19, 23],
   [13, 14], [0, 15], [18, 22], [17, 23], [1, 19]]

private def Visits (w : ℕ → ℕ) (v : ℕ) : Prop :=
  ∃ i : ℕ, w i = v

private def checkRank (forb rk : List ℕ) (start : ℕ) : Bool :=
  decide (rk.length = 24) &&
  decide (0 < rk.getD start 0) &&
  (List.range 24).all fun u =>
    if decide (0 < rk.getD u 0) && !(u ∈ forb) then
      (adj.getD u []).all fun v =>
        (v ∈ forb) || (decide (0 < rk.getD v 0) && decide (rk.getD v 0 < rk.getD u 0))
    else true

private lemma forb_nil {P : ℕ → Prop} : ∀ x ∈ ([] : List ℕ), P x := by
  intro x hx
  simp at hx

private lemma forb_cons {P : ℕ → Prop} {a : ℕ} {xs : List ℕ}
    (ha : P a) (hxs : ∀ x ∈ xs, P x) : ∀ x ∈ a :: xs, P x := by
  rintro x hx
  rcases List.mem_cons.mp hx with rfl | hx'
  · exact ha
  · exact hxs x hx'

private lemma step_or {w : ℕ → ℕ} (hw : ∀ i, w (i + 1) ∈ adj.getD (w i) [])
    {u : ℕ} (hu : Visits w u) (a b : ℕ) (hab : adj.getD u [] = [a, b]) :
    Visits w a ∨ Visits w b := by
  obtain ⟨i, hi⟩ := hu
  have hmem : w (i + 1) ∈ [a, b] := by
    have := hw i
    rwa [hi, hab] at this
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
  rcases hmem with h1 | h2
  · exact Or.inl ⟨i + 1, h1⟩
  · exact Or.inr ⟨i + 1, h2⟩

private lemma dead_walk {w : ℕ → ℕ} (hw : ∀ i, w (i + 1) ∈ adj.getD (w i) [])
    {start : ℕ} (hstart : Visits w start) (forb rk : List ℕ)
    (hcheck : checkRank forb rk start = true)
    (hforb : ∀ x ∈ forb, ¬ Visits w x) : False := by
  simp only [checkRank, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true,
    List.mem_range] at hcheck
  obtain ⟨⟨hlen, hpos0⟩, hstep⟩ := hcheck
  obtain ⟨k, hk⟩ := hstart
  have hnotforb : ∀ i, w i ∉ forb := fun i hi => hforb (w i) hi ⟨i, rfl⟩
  have hinv : ∀ t : ℕ, 0 < rk.getD (w (k + t)) 0 ∧
      rk.getD (w (k + t)) 0 + t ≤ rk.getD start 0 := by
    intro t
    induction t with
    | zero =>
      simp only [Nat.add_zero, hk]
      exact ⟨hpos0, le_rfl⟩
    | succ t ih =>
      obtain ⟨hpos, hle⟩ := ih
      have hlt24 : w (k + t) < 24 := by
        by_contra hge
        have hge' : rk.length ≤ w (k + t) := by omega
        have h0 : rk.getD (w (k + t)) 0 = 0 := List.getD_eq_default rk 0 hge'
        omega
      have hu := hstep (w (k + t)) hlt24
      have hnf_u : ¬ (w (k + t) ∈ forb) := hnotforb (k + t)
      have hcond : 0 < rk.getD (w (k + t)) 0 ∧ (!decide (w (k + t) ∈ forb)) = true :=
        ⟨hpos, by simp [hnf_u]⟩
      rw [ite_eq_left hcond] at hu
      have hmem : w (k + t + 1) ∈ adj.getD (w (k + t)) [] := hw (k + t)
      have hv := (List.all_eq_true.mp hu) (w (k + t + 1)) hmem
      have hnf_v : ¬ (w (k + t + 1) ∈ forb) := hnotforb (k + t + 1)
      simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, hnf_v, false_or] at hv
      have hidx : k + (t + 1) = k + t + 1 := by omega
      rw [hidx]
      exact ⟨hv.1, by omega⟩
  obtain ⟨h1, h2⟩ := hinv (rk.getD start 0)
  omega

private lemma force_walk {w : ℕ → ℕ} (hw : ∀ i, w (i + 1) ∈ adj.getD (w i) [])
    {start : ℕ} (hstart : Visits w start) (forb rk : List ℕ) (v : ℕ)
    (hcheck : checkRank (v :: forb) rk start = true)
    (hforb : ∀ x ∈ forb, ¬ Visits w x) : Visits w v := by
  by_contra hnv
  exact dead_walk hw hstart (v :: forb) rk hcheck (forb_cons hnv hforb)

lemma main : ¬ (∃ p q : ℕ → ℕ, p 0 = 0 ∧ q 0 = 1 ∧
      (∀ i : ℕ, (p (i + 1) ∈ adj.getD (p i) [] ∧ q (i + 1) ∈ adj.getD (q i) [])) ∧
      (∀ i j : ℕ, p i ≠ q j)) := by
  rintro ⟨p, q, hp0_eq, hq0_eq, hstep, hdisj⟩
  have hp_step : ∀ i, p (i + 1) ∈ adj.getD (p i) [] := fun i => (hstep i).1
  have hq_step : ∀ i, q (i + 1) ∈ adj.getD (q i) [] := fun i => (hstep i).2
  have hp0 : Visits p 0 := ⟨0, hp0_eq⟩
  have hq1 : Visits q 1 := ⟨0, hq0_eq⟩
  have not_inP : ∀ {x : ℕ}, Visits q x → ¬ Visits p x := by
    rintro x ⟨j, hj⟩ ⟨i, hi⟩
    exact hdisj i j (hi.trans hj.symm)
  have not_inQ : ∀ {x : ℕ}, Visits p x → ¬ Visits q x := by
    rintro x ⟨i, hi⟩ ⟨j, hj⟩
    exact hdisj i j (hi.trans hj.symm)
  rcases step_or hq_step hq1 19 20 (by decide) with hq19 | hq20
  ·
    rcases step_or hp_step hp0 15 21 (by decide) with hp15 | hp21
    ·
      have hq13 : Visits q 13 := force_walk hq_step hq1 [0, 15] [0, 4, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2, 0, 0, 0, 0, 3, 1, 0, 0, 0] 13 (by decide) (forb_cons (not_inQ hp0) (forb_cons (not_inQ hp15) forb_nil))
      have hp5 : Visits p 5 := force_walk hp_step hp0 [1, 13, 19] [14, 0, 0, 11, 10, 0, 0, 0, 0, 12, 9, 4, 3, 0, 0, 13, 8, 5, 2, 0, 0, 7, 6, 1] 5 (by decide) (forb_cons (not_inP hq1) (forb_cons (not_inP hq13) (forb_cons (not_inP hq19) forb_nil)))
      rcases step_or hp_step hp5 3 6 (by decide) with hp3 | hp6
      ·
        have hq9 : Visits q 9 := force_walk hq_step hq1 [0, 3, 15] [0, 8, 4, 0, 0, 0, 0, 5, 3, 0, 0, 0, 0, 6, 2, 0, 0, 0, 0, 7, 1, 0, 0, 0] 9 (by decide) (forb_cons (not_inQ hp0) (forb_cons (not_inQ hp3) (forb_cons (not_inQ hp15) forb_nil)))
        have hp11 : Visits p 11 := force_walk hp_step hp0 [1, 9, 19] [8, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7, 6, 3, 2, 0, 0, 5, 4, 1] 11 (by decide) (forb_cons (not_inP hq1) (forb_cons (not_inP hq9) (forb_cons (not_inP hq19) forb_nil)))
        have hp16 : Visits p 16 := force_walk hp_step hp15 [9] [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0] 16 (by decide) (forb_cons (not_inP hq9) forb_nil)
        exact dead_walk hq_step hq1 [0, 3, 11, 16] [0, 11, 7, 0, 0, 0, 0, 8, 6, 2, 1, 0, 0, 9, 5, 3, 0, 0, 0, 10, 4, 0, 0, 0] (by decide) (forb_cons (not_inQ hp0) (forb_cons (not_inQ hp3) (forb_cons (not_inQ hp11) (forb_cons (not_inQ hp16) forb_nil))))
      ·
        have hp7 : Visits p 7 := force_walk hp_step hp6 [1, 13, 19] [0, 0, 0, 0, 0, 0, 4, 0, 0, 0, 0, 0, 3, 0, 0, 0, 0, 0, 2, 0, 0, 0, 0, 1] 7 (by decide) (forb_cons (not_inP hq1) (forb_cons (not_inP hq13) (forb_cons (not_inP hq19) forb_nil)))
        have hq8 : Visits q 8 := force_walk hq_step hq1 [0, 7, 15] [0, 4, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 2, 0, 0, 0, 0, 3, 1, 0, 0, 0] 8 (by decide) (forb_cons (not_inQ hp0) (forb_cons (not_inQ hp7) (forb_cons (not_inQ hp15) forb_nil)))
        have hp3 : Visits p 3 := force_walk hp_step hp0 [1, 8, 19] [15, 0, 1, 0, 0, 6, 5, 2, 0, 13, 12, 7, 4, 3, 0, 14, 11, 8, 2, 0, 0, 10, 9, 1] 3 (by decide) (forb_cons (not_inP hq1) (forb_cons (not_inP hq8) (forb_cons (not_inP hq19) forb_nil)))
        have hq9 : Visits q 9 := force_walk hq_step hq1 [0, 7, 15] [0, 6, 0, 0, 0, 0, 0, 0, 3, 0, 0, 0, 0, 4, 2, 0, 0, 0, 0, 5, 1, 0, 0, 0] 9 (by decide) (forb_cons (not_inQ hp0) (forb_cons (not_inQ hp7) (forb_cons (not_inQ hp15) forb_nil)))
        have hp11 : Visits p 11 := force_walk hp_step hp0 [1, 9, 19] [8, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7, 6, 3, 2, 0, 0, 5, 4, 1] 11 (by decide) (forb_cons (not_inP hq1) (forb_cons (not_inP hq9) (forb_cons (not_inP hq19) forb_nil)))
        have hp16 : Visits p 16 := force_walk hp_step hp15 [9] [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0] 16 (by decide) (forb_cons (not_inP hq9) forb_nil)
        exact dead_walk hq_step hq1 [0, 3, 11, 16] [0, 11, 7, 0, 0, 0, 0, 8, 6, 2, 1, 0, 0, 9, 5, 3, 0, 0, 0, 10, 4, 0, 0, 0] (by decide) (forb_cons (not_inQ hp0) (forb_cons (not_inQ hp3) (forb_cons (not_inQ hp11) (forb_cons (not_inQ hp16) forb_nil))))
    ·
      have hp11 : Visits p 11 := force_walk hp_step hp21 [1, 19] [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3, 2, 0, 0, 5, 4, 1] 11 (by decide) (forb_cons (not_inP hq1) (forb_cons (not_inP hq19) forb_nil))
      have hp17 : Visits p 17 := force_walk hp_step hp21 [1, 19] [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2, 0, 0, 3, 2, 1] 17 (by decide) (forb_cons (not_inP hq1) (forb_cons (not_inP hq19) forb_nil))
      have hq3 : Visits q 3 := force_walk hq_step hq1 [11, 17, 21] [5, 13, 9, 0, 0, 0, 0, 10, 8, 3, 2, 0, 0, 11, 7, 4, 1, 0, 0, 12, 6, 0, 0, 0] 3 (by decide) (forb_cons (not_inQ hp11) (forb_cons (not_inQ hp17) (forb_cons (not_inQ hp21) forb_nil)))
      have hp8 : Visits p 8 := force_walk hp_step hp0 [1, 3, 19] [15, 0, 1, 0, 0, 6, 5, 2, 0, 13, 12, 7, 4, 3, 0, 14, 11, 8, 2, 0, 0, 10, 9, 1] 8 (by decide) (forb_cons (not_inP hq1) (forb_cons (not_inP hq3) (forb_cons (not_inP hq19) forb_nil)))
      rcases step_or hp_step hp8 9 14 (by decide) with hp9 | hp14
      ·
        have hq7 : Visits q 7 := force_walk hq_step hq1 [9, 17, 21] [3, 9, 0, 0, 0, 0, 0, 0, 6, 0, 0, 0, 0, 7, 5, 2, 1, 0, 0, 8, 4, 0, 0, 0] 7 (by decide) (forb_cons (not_inQ hp9) (forb_cons (not_inQ hp17) (forb_cons (not_inQ hp21) forb_nil)))
        have hp13 : Visits p 13 := force_walk hp_step hp0 [1, 3, 7, 19] [14, 0, 0, 0, 0, 5, 4, 0, 0, 12, 11, 6, 3, 0, 0, 13, 10, 7, 2, 0, 0, 9, 8, 1] 13 (by decide) (forb_cons (not_inP hq1) (forb_cons (not_inP hq3) (forb_cons (not_inP hq7) (forb_cons (not_inP hq19) forb_nil))))
        exact dead_walk hq_step hq1 [9, 13, 17, 21] [3, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 5, 2, 1, 0, 0, 6, 4, 0, 0, 0] (by decide) (forb_cons (not_inQ hp9) (forb_cons (not_inQ hp13) (forb_cons (not_inQ hp17) (forb_cons (not_inQ hp21) forb_nil))))
      ·
        have hq7 : Visits q 7 := force_walk hq_step hq19 [8, 14] [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 2, 0, 0, 0, 0] 7 (by decide) (forb_cons (not_inQ hp8) (forb_cons (not_inQ hp14) forb_nil))
        have hp13 : Visits p 13 := force_walk hp_step hp0 [1, 3, 7, 19] [14, 0, 0, 0, 0, 5, 4, 0, 0, 12, 11, 6, 3, 0, 0, 13, 10, 7, 2, 0, 0, 9, 8, 1] 13 (by decide) (forb_cons (not_inP hq1) (forb_cons (not_inP hq3) (forb_cons (not_inP hq7) (forb_cons (not_inP hq19) forb_nil))))
        exact dead_walk hq_step hq19 [13, 14] [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0] (by decide) (forb_cons (not_inQ hp13) (forb_cons (not_inQ hp14) forb_nil))
  ·
    have hq15 : Visits q 15 := force_walk hq_step hq20 [0] [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0] 15 (by decide) (forb_cons (not_inQ hp0) forb_nil)
    have hp21 : Visits p 21 := force_walk hp_step hp0 [15] [1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] 21 (by decide) (forb_cons (not_inP hq15) forb_nil)
    rcases step_or hp_step hp21 18 22 (by decide) with hp18 | hp22
    ·
      have hp13 : Visits p 13 := force_walk hp_step hp18 [15, 20] [0, 3, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 5, 2, 0, 0, 0, 4] 13 (by decide) (forb_cons (not_inP hq15) (forb_cons (not_inP hq20) forb_nil))
      have hp19 : Visits p 19 := force_walk hp_step hp18 [20] [0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3, 0, 0, 0, 0, 2] 19 (by decide) (forb_cons (not_inP hq20) forb_nil)
      rcases step_or hp_step hp13 7 8 (by decide) with hp7 | hp8
      ·
        have hq3 : Visits q 3 := force_walk hq_step hq1 [7, 13, 18, 21] [10, 14, 0, 0, 0, 3, 2, 0, 0, 8, 7, 4, 1, 0, 12, 9, 6, 5, 0, 13, 11, 0, 0, 0] 3 (by decide) (forb_cons (not_inQ hp7) (forb_cons (not_inQ hp13) (forb_cons (not_inQ hp18) (forb_cons (not_inQ hp21) forb_nil))))
        have hp9 : Visits p 9 := force_walk hp_step hp0 [3, 15, 20] [17, 7, 3, 0, 0, 12, 11, 4, 2, 0, 0, 13, 10, 5, 1, 0, 0, 14, 9, 6, 0, 16, 15, 8] 9 (by decide) (forb_cons (not_inP hq3) (forb_cons (not_inP hq15) (forb_cons (not_inP hq20) forb_nil)))
        have hq11 : Visits q 11 := force_walk hq_step hq1 [9, 18, 19, 21] [4, 6, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3, 2, 1, 0, 0, 5, 0, 0, 0] 11 (by decide) (forb_cons (not_inQ hp9) (forb_cons (not_inQ hp18) (forb_cons (not_inQ hp19) (forb_cons (not_inQ hp21) forb_nil))))
        have hp16 : Visits p 16 := force_walk hp_step hp0 [3, 11, 20] [16, 10, 6, 0, 0, 0, 0, 7, 5, 2, 1, 0, 0, 8, 4, 3, 0, 13, 12, 9, 0, 15, 14, 11] 16 (by decide) (forb_cons (not_inP hq3) (forb_cons (not_inP hq11) (forb_cons (not_inP hq20) forb_nil)))
        exact dead_walk hq_step hq1 [9, 16, 19, 21] [2, 4, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 3, 0, 0, 0] (by decide) (forb_cons (not_inQ hp9) (forb_cons (not_inQ hp16) (forb_cons (not_inQ hp19) (forb_cons (not_inQ hp21) forb_nil))))
      ·
        have hp9 : Visits p 9 := force_walk hp_step hp8 [15, 20] [0, 0, 0, 0, 0, 0, 0, 0, 2, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0] 9 (by decide) (forb_cons (not_inP hq15) (forb_cons (not_inP hq20) forb_nil))
        have hq3 : Visits q 3 := force_walk hq_step hq1 [8, 18, 21] [13, 17, 1, 0, 0, 6, 5, 2, 0, 11, 10, 7, 4, 3, 15, 12, 9, 8, 0, 16, 14, 0, 0, 0] 3 (by decide) (forb_cons (not_inQ hp8) (forb_cons (not_inQ hp18) (forb_cons (not_inQ hp21) forb_nil)))
        have hq11 : Visits q 11 := force_walk hq_step hq1 [9, 18, 19, 21] [4, 6, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3, 2, 1, 0, 0, 5, 0, 0, 0] 11 (by decide) (forb_cons (not_inQ hp9) (forb_cons (not_inQ hp18) (forb_cons (not_inQ hp19) (forb_cons (not_inQ hp21) forb_nil))))
        have hp16 : Visits p 16 := force_walk hp_step hp0 [3, 11, 20] [16, 10, 6, 0, 0, 0, 0, 7, 5, 2, 1, 0, 0, 8, 4, 3, 0, 13, 12, 9, 0, 15, 14, 11] 16 (by decide) (forb_cons (not_inP hq3) (forb_cons (not_inP hq11) (forb_cons (not_inP hq20) forb_nil)))
        exact dead_walk hq_step hq1 [9, 16, 19, 21] [2, 4, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 3, 0, 0, 0] (by decide) (forb_cons (not_inQ hp9) (forb_cons (not_inQ hp16) (forb_cons (not_inQ hp19) (forb_cons (not_inQ hp21) forb_nil))))
    ·
      by_cases hq16 : Visits q 16
      ·
        have hq17 : Visits q 17 := force_walk hq_step hq16 [21] [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0] 17 (by decide) (forb_cons (not_inQ hp21) forb_nil)
        have hp13 : Visits p 13 := force_walk hp_step hp0 [15, 17, 20] [7, 3, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 5, 2, 0, 6, 5, 4] 13 (by decide) (forb_cons (not_inP hq15) (forb_cons (not_inP hq17) (forb_cons (not_inP hq20) forb_nil)))
        have hp19 : Visits p 19 := force_walk hp_step hp0 [15, 17, 20] [5, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3, 0, 0, 4, 3, 2] 19 (by decide) (forb_cons (not_inP hq15) (forb_cons (not_inP hq17) (forb_cons (not_inP hq20) forb_nil)))
        have hp23 : Visits p 23 := force_walk hp_step hp22 [17] [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0] 23 (by decide) (forb_cons (not_inP hq17) forb_nil)
        have hq5 : Visits q 5 := force_walk hq_step hq16 [13, 19, 23] [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3, 2, 0, 0, 0, 7, 4, 1, 0, 0, 6, 5, 0] 5 (by decide) (forb_cons (not_inQ hp13) (forb_cons (not_inQ hp19) (forb_cons (not_inQ hp23) forb_nil)))
        have hp11 : Visits p 11 := force_walk hp_step hp0 [1, 5, 16, 20] [17, 0, 8, 3, 2, 0, 0, 9, 7, 4, 1, 0, 0, 10, 6, 5, 0, 14, 13, 11, 0, 16, 15, 12] 11 (by decide) (forb_cons (not_inP hq1) (forb_cons (not_inP hq5) (forb_cons (not_inP hq16) (forb_cons (not_inP hq20) forb_nil))))
        exact dead_walk hq_step hq16 [11, 19, 23] [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 5, 2, 1, 0, 0, 4, 3, 0] (by decide) (forb_cons (not_inQ hp11) (forb_cons (not_inQ hp19) (forb_cons (not_inQ hp23) forb_nil)))
      · have hnq16 : ¬ Visits q 16 := hq16
        have hq9 : Visits q 9 := force_walk hq_step hq15 [16] [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0] 9 (by decide) (forb_cons (hnq16) forb_nil)
        have hp3 : Visits p 3 := force_walk hp_step hp0 [9, 15, 20] [17, 7, 3, 0, 0, 12, 11, 4, 2, 0, 0, 13, 10, 5, 1, 0, 0, 14, 9, 6, 0, 16, 15, 8] 3 (by decide) (forb_cons (not_inP hq9) (forb_cons (not_inP hq15) (forb_cons (not_inP hq20) forb_nil)))
        have hq11 : Visits q 11 := force_walk hq_step hq1 [3, 16, 21] [4, 12, 8, 0, 0, 0, 0, 9, 7, 2, 1, 0, 0, 10, 6, 3, 0, 0, 0, 11, 5, 0, 0, 0] 11 (by decide) (forb_cons (not_inQ hp3) (forb_cons (hnq16) (forb_cons (not_inQ hp21) forb_nil)))
        have hp7 : Visits p 7 := force_walk hp_step hp0 [9, 11, 15, 20] [11, 5, 0, 0, 0, 0, 0, 0, 2, 0, 0, 0, 0, 3, 1, 0, 0, 8, 7, 4, 0, 10, 9, 6] 7 (by decide) (forb_cons (not_inP hq9) (forb_cons (not_inP hq11) (forb_cons (not_inP hq15) (forb_cons (not_inP hq20) forb_nil))))
        have hp13 : Visits p 13 := force_walk hp_step hp0 [11, 15, 20] [9, 3, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 6, 5, 2, 0, 8, 7, 4] 13 (by decide) (forb_cons (not_inP hq11) (forb_cons (not_inP hq15) (forb_cons (not_inP hq20) forb_nil)))
        have hp19 : Visits p 19 := force_walk hp_step hp0 [11, 15, 20] [7, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 4, 3, 0, 0, 6, 5, 2] 19 (by decide) (forb_cons (not_inP hq11) (forb_cons (not_inP hq15) (forb_cons (not_inP hq20) forb_nil)))
        have hq18 : Visits q 18 := force_walk hq_step hq1 [3, 7, 13, 22] [10, 14, 0, 0, 0, 3, 2, 0, 0, 8, 7, 4, 1, 0, 12, 9, 6, 5, 0, 13, 11, 1, 0, 0] 18 (by decide) (forb_cons (not_inQ hp3) (forb_cons (not_inQ hp7) (forb_cons (not_inQ hp13) (forb_cons (not_inQ hp22) forb_nil))))
        have hp23 : Visits p 23 := force_walk hp_step hp0 [11, 15, 18] [4, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 3, 2, 0] 23 (by decide) (forb_cons (not_inP hq11) (forb_cons (not_inP hq15) (forb_cons (not_inP hq18) forb_nil)))
        exact dead_walk hq_step hq1 [3, 7, 13, 19, 23] [13, 15, 0, 0, 0, 4, 3, 0, 0, 11, 10, 5, 2, 0, 0, 12, 9, 6, 1, 0, 14, 8, 7, 0] (by decide) (forb_cons (not_inQ hp3) (forb_cons (not_inQ hp7) (forb_cons (not_inQ hp13) (forb_cons (not_inQ hp19) (forb_cons (not_inQ hp23) forb_nil)))))

end PEqualNP.Outside.L_lib_28148

theorem PEqualNP.Outside.L_lib_28148 : (let N : List (List ℕ) := [[15, 21], [19, 20], [3, 8], [1, 4], [5, 10], [3, 6], [7, 12], [2, 3], [9, 14], [3, 10], [11, 16], [5, 12], [13, 18], [7, 8], [15, 20], [9, 16], [17, 21], [11, 18], [19, 23], [13, 14], [0, 15], [18, 22], [17, 23], [1, 19]]
¬ (∃ p q : ℕ → ℕ, p 0 = 0 ∧ q 0 = 1 ∧
      (∀ i : ℕ, (p (i + 1) ∈ N.getD (p i) [] ∧ q (i + 1) ∈ N.getD (q i) [])) ∧
      (∀ i j : ℕ, p i ≠ q j))) :=
  PEqualNP.Outside.L_lib_28148.main
