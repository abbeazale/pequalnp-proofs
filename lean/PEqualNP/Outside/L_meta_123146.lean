import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_123146.Pin

namespace SevenSearch
namespace Elim
open PEqualNP.CircuitLowerBounds
def run (gs : List Gate) (x : List Bool) : List Bool :=
  gs.foldl (fun w g => w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)]) x

theorem run_snoc (gs : List Gate) (g : Gate) (x : List Bool) :
    run (gs ++ [g]) x = run gs x ++ [g.op.eval (g.inputs.map fun i => (run gs x).getD i false)] := by
  simp [run, List.foldl_append]

theorem run_length (gs : List Gate) (x : List Bool) : (run gs x).length = x.length + gs.length := by
  induction gs using List.reverseRecOn with
  | nil => simp [run]
  | append_singleton gs g ih => rw [run_snoc]; simp [ih]; omega

theorem getD_lt (l : List Bool) (b : Bool) (t : ℕ) (h : t < l.length) :
    (l ++ [b]).getD t false = l.getD t false := by
  simp [List.getD_eq_getElem?_getD, List.getElem?_append_left h]

theorem getD_at (l : List Bool) (b : Bool) : (l ++ [b]).getD l.length false = b := by
  simp [List.getD_eq_getElem?_getD]

def Const {Y : Type} (f : Y → Bool) : Prop := ∃ c, ∀ y, f y = c

def Drop {Y : Type} (n : ℕ) (F : ℕ → Y → Bool) (j : ℕ) : Prop :=
  Const (F (n + j)) ∨ ∃ w < n + j, ∀ y, F (n + j) y = F w y

theorem getD_ltz {α : Type} (z : α) (l : List α) (b : α) (t : ℕ) (h : t < l.length) :
    (l ++ [b]).getD t z = l.getD t z := by
  simp [List.getD_eq_getElem?_getD, List.getElem?_append_left h]

theorem getD_at' {α : Type} (z : α) (l : List α) (b : α) : (l ++ [b]).getD l.length z = b := by
  simp [List.getD_eq_getElem?_getD]

theorem run_prefix (gs hs : List Gate) (x : List Bool) (i : ℕ) (hi : i < x.length + gs.length) :
    (run (gs ++ hs) x).getD i false = (run gs x).getD i false := by
  induction hs using List.reverseRecOn with
  | nil => simp
  | append_singleton hs g ih =>
    rw [← List.append_assoc, run_snoc, getD_ltz false _ _ _ (by
      rw [run_length, List.length_append]; omega), ih]

theorem run_input (gs : List Gate) (x : List Bool) (i : ℕ) (hi : i < x.length) :
    (run gs x).getD i false = x.getD i false := by
  have := run_prefix [] gs x i (by simpa using hi)
  simpa [run] using this

theorem run_gate (gs : List Gate) (x : List Bool) : ∀ (j : ℕ) (hj : j < gs.length),
    (run gs x).getD (x.length + j) false = gs[j].op.eval (gs[j].inputs.map fun i =>
      if i < x.length + j then (run gs x).getD i false else false) := by
  induction gs using List.reverseRecOn with
  | nil => intro j hj; simp at hj
  | append_singleton gs g ih =>
    intro j hj
    have hlen : (run gs x).length = x.length + gs.length := run_length gs x
    have same : ∀ (k : ℕ), k ≤ gs.length → ∀ l : List ℕ,
        (l.map fun i => if i < x.length + k then (run (gs ++ [g]) x).getD i false else false) =
        l.map fun i => if i < x.length + k then (run gs x).getD i false else false := by
      intro k hk l
      refine List.map_congr_left fun i _ => ?_
      split_ifs with h
      · exact run_prefix gs [g] x i (by omega)
      · rfl
    rcases Nat.lt_or_ge j gs.length with h | h
    · rw [List.getElem_append_left h, same j (by omega), run_prefix gs [g] x _ (by omega)]
      exact ih j h
    · have hjj : j = gs.length := by simp at hj; omega
      subst hjj
      have hg : (gs ++ [g])[gs.length] = g := by simp
      rw [hg, same _ le_rfl, run_snoc, ← hlen, getD_at']
      congr 1
      refine List.map_congr_left fun i _ => ?_
      split_ifs with h
      · rfl
      · exact List.getD_eq_default _ _ (by omega)

def rds (g : Gate) : List ℕ :=
  match g.op with
  | GateOp.not => g.inputs.take 1
  | _ => g.inputs

theorem eval_congr (g : Gate) (u v : ℕ → Bool)
    (hop : g.op = GateOp.and ∨ g.op = GateOp.or ∨ g.op = GateOp.not)
    (huv : ∀ i ∈ rds g, u i = v i) : g.op.eval (g.inputs.map u) = g.op.eval (g.inputs.map v) := by
  rcases hop with h | h | h
  · simp only [rds, h] at huv
    rw [List.map_congr_left huv]
  · simp only [rds, h] at huv
    rw [List.map_congr_left huv]
  · simp only [rds, h] at huv
    rw [h]
    cases hi : g.inputs with
    | nil => rfl
    | cons a t =>
      have := huv a (by simp [hi])
      simp [GateOp.eval, this]

theorem getD_sn (l : List Bool) (b : Bool) (t : ℕ) :
    (l ++ [b]).getD t false = if t = l.length then b else l.getD t false := by
  rcases lt_trichotomy t l.length with h | h | h
  · rw [if_neg (by omega)]; simp [List.getD_eq_getElem?_getD, List.getElem?_append_left h]
  · subst h; simp [List.getD_eq_getElem?_getD]
  · rw [if_neg (by omega)]
    rw [List.getD_eq_default _ _ (by simp; omega), List.getD_eq_default _ _ (by omega)]

end Elim
end SevenSearch

namespace SevenTrack
open PEqualNP.CircuitLowerBounds SevenSearch.Elim

def ntag (g : Gate) : Bool := match g.op with
  | .not => true
  | _ => false

def tagged (gs : List Gate) (i : ℕ) : Bool := (gs[i]?.map ntag).getD false

theorem restrictTagged (n m : ℕ) (gs : List Gate) (F : ℕ → (Fin m → Bool) → Bool)
    (hops : ∀ g ∈ gs, (g.op = GateOp.and ∨ g.op = GateOp.or ∨ g.op = GateOp.not) ∧
      g.inputs.length ≤ 2)
    (hin : ∀ i < n, Const (F i) ∨ ∃ k < m, ∀ y, F i y = (List.ofFn y).getD k false)
    (hF : ∀ (j : ℕ) (hj : j < gs.length) (y : Fin m → Bool), F (n + j) y =
      gs[j].op.eval (gs[j].inputs.map fun i => if i < n + j then F i y else false)) :
    ∀ K ≤ gs.length, ∃ (ds : List Gate) (S : Finset ℕ),
      (∀ g ∈ ds, (g.op = GateOp.and ∨ g.op = GateOp.or ∨ g.op = GateOp.not) ∧
        g.inputs.length ≤ 2) ∧
      (∀ (j : ℕ) (hj : j < ds.length), ∀ i ∈ ds[j].inputs, i < m + j) ∧
      (∀ j ∈ S, j < K ∧ ¬ Drop n F j) ∧ ds.length ≤ S.card ∧
      (ds.filter ntag).length = (S.filter (tagged gs ·)).card ∧
      ∀ w < n + K, Const (F w) ∨
        ∃ k < m + ds.length, ∀ y, F w y = (run ds (List.ofFn y)).getD k false := by
  intro K
  induction K with
  | zero =>
    intro _
    refine ⟨[], ∅, by simp, by simp, by simp, by simp, by simp, fun w hw => ?_⟩
    simpa [run] using hin w (by omega)
  | succ K ih =>
    intro hK
    obtain ⟨ds, S, h1, hb, h2, h3, htag, h4⟩ := ih (by omega)
    have h2' : ∀ j ∈ S, j < K + 1 ∧ ¬ Drop n F j := fun j hj =>
      ⟨by have := (h2 j hj).1; omega, (h2 j hj).2⟩
    by_cases hd : Drop n F K
    · refine ⟨ds, S, h1, hb, h2', h3, htag, fun w hw => ?_⟩
      rcases Nat.lt_or_ge w (n + K) with h | h
      · exact h4 w h
      · rw [show w = n + K by omega]
        rcases hd with hc | ⟨u, hu, he⟩
        · exact Or.inl hc
        · rcases h4 u hu with ⟨c, hc⟩ | ⟨k, hk, hk'⟩
          · exact Or.inl ⟨c, fun y => (he y).trans (hc y)⟩
          · exact Or.inr ⟨k, hk, fun y => (he y).trans (hk' y)⟩
    · have hnc : ¬ Const (F (n + K)) := fun h => hd (Or.inl h)
      have hne : ∀ u < n + K, ¬ ∀ y, F (n + K) y = F u y := fun u hu h => hd (Or.inr ⟨u, hu, h⟩)
      have addg : ∀ g : Gate, (g.op = GateOp.and ∨ g.op = GateOp.or ∨ g.op = GateOp.not) →
          ntag g = tagged gs K → g.inputs.length ≤ 2 → (∀ i ∈ g.inputs, i < m + ds.length) →
          (∀ y, F (n + K) y = g.op.eval (g.inputs.map fun i =>
            (run ds (List.ofFn y)).getD i false)) →
          ∃ (ds : List Gate) (S : Finset ℕ),
            (∀ g ∈ ds, (g.op = GateOp.and ∨ g.op = GateOp.or ∨ g.op = GateOp.not) ∧
              g.inputs.length ≤ 2) ∧
            (∀ (j : ℕ) (hj : j < ds.length), ∀ i ∈ ds[j].inputs, i < m + j) ∧
            (∀ j ∈ S, j < K + 1 ∧ ¬ Drop n F j) ∧ ds.length ≤ S.card ∧
      (ds.filter ntag).length = (S.filter (tagged gs ·)).card ∧
            ∀ w < n + (K + 1), Const (F w) ∨
              ∃ k < m + ds.length, ∀ y, F w y = (run ds (List.ofFn y)).getD k false := by
        intro g ho hopTag hl hgb hg
        have hKS : K ∉ S := fun h => by have := (h2 K h).1; omega
        refine ⟨ds ++ [g], insert K S, ?_, ?_, ?_, ?_, ?_, ?_⟩
        · intro g' hg'
          rcases List.mem_append.1 hg' with h | h
          · exact h1 g' h
          · rw [List.mem_singleton.1 h]; exact ⟨ho, hl⟩
        · intro j hj i hi
          rcases Nat.lt_or_ge j ds.length with h | h
          · rw [List.getElem_append_left h] at hi
            exact hb j h i hi
          · have hjj : j = ds.length := by simp at hj; omega
            subst hjj
            exact hgb i (by simpa using hi)
        · intro j hj
          rcases Finset.mem_insert.1 hj with rfl | h
          · exact ⟨by omega, hd⟩
          · exact h2' j h
        · rw [Finset.card_insert_of_notMem hKS]; simp; omega
        · have hno : K ∉ S.filter (tagged gs ·) := fun h => hKS (Finset.mem_filter.mp h).1
          rw [List.filter_append, List.length_append, htag, Finset.filter_insert]
          cases hn : tagged gs K <;> simp [hn, hopTag, hno]
        · intro w hw
          rcases Nat.lt_or_ge w (n + K) with h | h
          · rcases h4 w h with hc | ⟨k, hk, hk'⟩
            · exact Or.inl hc
            · refine Or.inr ⟨k, by simp; omega, fun y => ?_⟩
              rw [run_snoc, getD_lt _ _ _ (by rw [run_length, List.length_ofFn]; exact hk)]
              exact hk' y
          · refine Or.inr ⟨m + ds.length, by simp, fun y => ?_⟩
            have hl' : (run ds (List.ofFn y)).length = m + ds.length := by
              rw [run_length, List.length_ofFn]
            rw [show w = n + K by omega, run_snoc, ← hl', getD_at]
            exact hg y
      have hval : ∀ i, (∃ c, ∀ y, (if i < n + K then F i y else false) = c) ∨
          (i < n + K ∧ ∃ k < m + ds.length, ∀ y,
            F i y = (run ds (List.ofFn y)).getD k false) := by
        intro i
        by_cases hi : i < n + K
        · rcases h4 i hi with ⟨c, hc⟩ | h
          · exact Or.inl ⟨c, fun y => by rw [if_pos hi]; exact hc y⟩
          · exact Or.inr ⟨hi, h⟩
        · exact Or.inl ⟨false, fun y => by rw [if_neg hi]⟩
      have hj : K < gs.length := by omega
      have hFK := hF K hj
      obtain ⟨hop, hlen⟩ := hops _ (List.getElem_mem hj)
      generalize gs[K].inputs = I at *
      generalize hO : gs[K].op = o at *
      match I, hlen with
      | [], _ =>
        refine absurd ⟨o.eval [], fun y => ?_⟩ hnc
        simpa using hFK y
      | [a], _ =>
        rcases hval a with ⟨c, hc⟩ | ⟨ha, k, hk, hk'⟩
        · refine absurd ⟨o.eval [c], fun y => ?_⟩ hnc
          rw [hFK y, List.map_singleton, hc y]
        · rcases hop with rfl | rfl | rfl
          · refine absurd (fun y => ?_) (hne a ha)
            rw [hFK y]; simp [GateOp.eval, ha]
          · refine absurd (fun y => ?_) (hne a ha)
            rw [hFK y]; simp [GateOp.eval, ha]
          · refine addg ⟨GateOp.not, [k]⟩ (by simp) (by simp [tagged, List.getElem?_eq_getElem hj, ntag, hO]) (by simp) (by simpa using hk) fun y => ?_
            rw [hFK y]; simp [GateOp.eval, ha, hk' y]
      | [a, b], _ =>
        rcases hop with rfl | rfl | rfl
        · rcases hval a with ⟨c, hc⟩ | ⟨ha, k, hk, hk'⟩
          · have he : ∀ y, F (n + K) y = (c && if b < n + K then F b y else false) := by
              intro y
              rw [hFK y, List.map_cons, List.map_singleton, hc y]; simp [GateOp.eval]
            cases c
            · exact absurd ⟨false, fun y => by rw [he y]; rfl⟩ hnc
            · by_cases hb' : b < n + K
              · exact absurd (fun y => by rw [he y, if_pos hb']; rfl) (hne b hb')
              · exact absurd ⟨false, fun y => by rw [he y, if_neg hb']; rfl⟩ hnc
          · rcases hval b with ⟨c, hc⟩ | ⟨hb', l, hl, hl'⟩
            · have he : ∀ y, F (n + K) y = (F a y && c) := by
                intro y
                rw [hFK y, List.map_cons, List.map_singleton, hc y]; simp [GateOp.eval, ha]
              cases c
              · exact absurd ⟨false, fun y => by rw [he y]; simp⟩ hnc
              · exact absurd (fun y => by rw [he y]; simp) (hne a ha)
            · refine addg ⟨GateOp.and, [k, l]⟩ (by simp) (by simp [tagged, List.getElem?_eq_getElem hj, ntag, hO]) (by simp) (by simpa using ⟨hk, hl⟩) fun y => ?_
              rw [hFK y]; simp [GateOp.eval, ha, hb', hk' y, hl' y]
        · rcases hval a with ⟨c, hc⟩ | ⟨ha, k, hk, hk'⟩
          · have he : ∀ y, F (n + K) y = (c || if b < n + K then F b y else false) := by
              intro y
              rw [hFK y, List.map_cons, List.map_singleton, hc y]; simp [GateOp.eval]
            cases c
            · by_cases hb' : b < n + K
              · exact absurd (fun y => by rw [he y, if_pos hb']; rfl) (hne b hb')
              · exact absurd ⟨false, fun y => by rw [he y, if_neg hb']; rfl⟩ hnc
            · exact absurd ⟨true, fun y => by rw [he y]; rfl⟩ hnc
          · rcases hval b with ⟨c, hc⟩ | ⟨hb', l, hl, hl'⟩
            · have he : ∀ y, F (n + K) y = (F a y || c) := by
                intro y
                rw [hFK y, List.map_cons, List.map_singleton, hc y]; simp [GateOp.eval, ha]
              cases c
              · exact absurd (fun y => by rw [he y]; simp) (hne a ha)
              · exact absurd ⟨true, fun y => by rw [he y]; simp⟩ hnc
            · refine addg ⟨GateOp.or, [k, l]⟩ (by simp) (by simp [tagged, List.getElem?_eq_getElem hj, ntag, hO]) (by simp) (by simpa using ⟨hk, hl⟩) fun y => ?_
              rw [hFK y]; simp [GateOp.eval, ha, hb', hk' y, hl' y]
        · rcases hval a with ⟨c, hc⟩ | ⟨ha, k, hk, hk'⟩
          · refine absurd ⟨!c, fun y => ?_⟩ hnc
            rw [hFK y, List.map_cons, hc y]; simp [GateOp.eval]
          · refine addg ⟨GateOp.not, [k]⟩ (by simp) (by simp [tagged, List.getElem?_eq_getElem hj, ntag, hO]) (by simp) (by simpa using hk) fun y => ?_
            rw [hFK y]; simp [GateOp.eval, ha, hk' y]

theorem circuitTagged (n m : ℕ) (C : Circuit) (X : (Fin m → Bool) → List Bool)
    (hops : ∀ g ∈ C.gates, (g.op = GateOp.and ∨ g.op = GateOp.or ∨ g.op = GateOp.not) ∧
      g.inputs.length ≤ 2)
    (hX : ∀ y, (X y).length = n)
    (hin : ∀ i < n, (∃ c, ∀ y, (X y).getD i false = c) ∨
      ∃ k < m, ∀ y, (X y).getD i false = (List.ofFn y).getD k false)
    (hrec : ∀ (j : ℕ) (hj : j < C.gates.length) (y : Fin m → Bool),
      (C.wires (X y)).getD (n + j) false = C.gates[j].op.eval
        (C.gates[j].inputs.map fun i => if i < n + j then (C.wires (X y)).getD i false else false))
    (hinw : ∀ i < n, ∀ y, (C.wires (X y)).getD i false = (X y).getD i false)
    (hout : C.output < n + C.gates.length)
    (hnc : ¬ ∃ c, ∀ y, C.eval (X y) = c) :
    ∃ (D : Circuit) (S : Finset ℕ),
      (∀ g ∈ D.gates, (g.op = GateOp.and ∨ g.op = GateOp.or ∨ g.op = GateOp.not) ∧
        g.inputs.length ≤ 2) ∧
      (∀ (j : ℕ) (hj : j < D.gates.length), ∀ i ∈ D.gates[j].inputs, i < m + j) ∧
      D.output < m + D.gates.length ∧ D.gates.length ≤ S.card ∧
      (D.gates.filter ntag).length = (S.filter (tagged C.gates ·)).card ∧
      (∀ j ∈ S, j < C.gates.length ∧
        ¬ Drop n (fun w (y : Fin m → Bool) => (C.wires (X y)).getD w false) j) ∧
      ∀ y, D.eval (List.ofFn y) = C.eval (X y) := by
  obtain ⟨ds, S, h1, hb, h2, h3, htag, h4⟩ := restrictTagged n m C.gates
    (fun w y => (C.wires (X y)).getD w false) hops (fun i hi => by
      rcases hin i hi with ⟨c, hc⟩ | ⟨k, hk, h⟩
      · exact Or.inl ⟨c, fun y => (hinw i hi y).trans (hc y)⟩
      · exact Or.inr ⟨k, hk, fun y => (hinw i hi y).trans (h y)⟩) hrec C.gates.length le_rfl
  rcases h4 C.output hout with hc | ⟨k, hk, hk'⟩
  · exact absurd hc hnc
  · exact ⟨⟨ds, k⟩, S, h1, hb, hk, h3, htag, h2, fun y => (hk' y).symm⟩

end SevenTrack

namespace SevenDrop
open PEqualNP.CircuitLowerBounds SevenSearch.Elim

theorem const_read_drop {Y : Type} (n j : ℕ) (F : ℕ → Y → Bool) (g : Gate)
    (hop : g.op = .and ∨ g.op = .or ∨ g.op = .not) (hlen : g.inputs.length ≤ 2)
    (ev : ∀ y, F (n+j) y = g.op.eval (g.inputs.map (fun q => if q < n+j then F q y else false)))
    {r : ℕ} (hr : r ∈ rds g) (hc : Const (F r)) (hlt : r < n+j) :
    Drop n F j ∧ (g.op = .not → Const (F (n+j))) := by
  obtain ⟨b, hb⟩ := hc
  have hin : ∀ y, (if r < n+j then F r y else false) = b := by simpa [hlt] using hb
  have two : ∀ q : ℕ, (∀ y, F (n+j) y = (b && if q < n+j then F q y else false)) ∨
      (∀ y, F (n+j) y = (b || if q < n+j then F q y else false)) → Drop n F j := by
    intro q h
    by_cases hq : q < n+j
    · simp only [hq, if_true] at h
      rcases h with h|h <;> cases b
      · exact Or.inl ⟨false, fun y => by rw [h y]; rfl⟩
      · exact Or.inr ⟨q,hq,fun y => by rw [h y]; rfl⟩
      · exact Or.inr ⟨q,hq,fun y => by rw [h y]; rfl⟩
      · exact Or.inl ⟨true,fun y => by rw [h y]; rfl⟩
    · simp only [hq, if_false] at h
      rcases h with h|h
      · exact Or.inl ⟨b && false, h⟩
      · exact Or.inl ⟨b || false,h⟩
  generalize hi : g.inputs = I at *
  generalize ho : g.op = o at *
  match I, hlen with
  | [], _ =>
    rcases hop with rfl | rfl | rfl <;> simp [rds, ho, hi] at hr
  | [a], _ =>
    have ha : a = r := by
      rcases hop with rfl | rfl | rfl <;> simpa [rds, ho, hi, eq_comm] using hr
    subst a
    have e : Const (F (n+j)) := ⟨o.eval [b], fun y => by rw [ev y,List.map_singleton,hin]⟩
    exact ⟨Or.inl e,fun _ => e⟩
  | [a,c], _ =>
    rcases hop with rfl | rfl | rfl
    · refine ⟨?_, by simp⟩
      have hr' : r = a ∨ r = c := by simpa [rds, ho, hi] using hr
      rcases hr' with rfl|rfl
      · exact two c (Or.inl fun y => by rw [ev y, List.map_cons, List.map_singleton, hin y]; simp [GateOp.eval])
      · exact two a (Or.inl fun y => by rw [ev y, List.map_cons, List.map_singleton, hin y]; simp [GateOp.eval,Bool.and_comm])
    · refine ⟨?_, by simp⟩
      have hr' : r = a ∨ r = c := by simpa [rds, ho, hi] using hr
      rcases hr' with rfl|rfl
      · exact two c (Or.inr fun y => by rw [ev y, List.map_cons, List.map_singleton, hin y]; simp [GateOp.eval])
      · exact two a (Or.inr fun y => by rw [ev y, List.map_cons, List.map_singleton, hin y]; simp [GateOp.eval,Bool.or_comm])
    · have hr' : r = a := by simpa [rds, ho, hi] using hr
      subst a
      have e : Const (F (n+j)) := ⟨!b,fun y => by rw [ev y, List.map_cons, hin y]; rfl⟩
      exact ⟨Or.inl e, fun _ => e⟩

theorem exists_binary_drop {Y : Type} (n : ℕ) (gs : List Gate) (F : ℕ → Y → Bool) (A B : ℕ → Bool)
    (hops : ∀ g ∈ gs, (g.op = .and ∨ g.op = .or ∨ g.op = .not) ∧ g.inputs.length ≤ 2)
    (hrec : ∀ (j : ℕ) (hj : j < gs.length) y, F (n+j) y = gs[j].op.eval
      (gs[j].inputs.map fun i => if i < n+j then F i y else false))
    (hA : ∀ (j : ℕ) (hj : j < gs.length), A (n+j) = gs[j].op.eval
      (gs[j].inputs.map fun i => if i < n+j then A i else false))
    (hB : ∀ (j : ℕ) (hj : j < gs.length), B (n+j) = gs[j].op.eval
      (gs[j].inputs.map fun i => if i < n+j then B i else false))
    (hin : ∀ w < n, A w ≠ B w → Const (F w))
    {out : ℕ} (hout : out < n + gs.length) (hd : A out ≠ B out) (hnc : ¬ Const (F out)) :
    ∃ j, ∃ hj : j < gs.length, gs[j].op ≠ .not ∧ Drop n F j := by
  by_contra! h
  apply hnc
  have allw : ∀ w < n+gs.length, A w ≠ B w → Const (F w) := by
    intro w
    induction w using Nat.strong_induction_on with
    | ind w ih =>
      intro bound diff
      by_cases hw : w < n
      · exact hin w hw diff
      let j := w-n
      have hj : j < gs.length := by dsimp [j];omega
      have eqw : w = n+j := by dsimp [j];omega
      obtain ⟨hop,hl⟩ := hops _ (List.getElem_mem hj)
      have hex : ∃ r ∈ rds gs[j], (if r < n+j then A r else false) ≠ (if r < n+j then B r else false) := by
        by_contra! hzero
        apply diff
        rw [eqw,hA j hj,hB j hj]
        exact eval_congr _ _ _ hop hzero
      obtain ⟨r, hr, hne⟩ := hex
      by_cases hr_lt : r < n+j
      · simp only [hr_lt,if_true] at hne
        have hrw : r < w := by omega
        have hc := ih r hrw (by omega) hne
        obtain ⟨hdrop, hnot⟩ := const_read_drop n j F _ hop hl (hrec j hj) hr hc hr_lt
        rw [eqw]
        by_cases hg : gs[j].op = .not
        · exact hnot hg
        · exact False.elim (h j hj hg hdrop)
      · simp [hr_lt] at hne
  exact allw out hout hd
end SevenDrop

namespace BinaryPin
open PEqualNP.CircuitLowerBounds SevenSearch.Elim SevenTrack SevenDrop

def bc (gs : List Gate) : ℕ := gs.length - (gs.filter ntag).length

theorem tag_card (gs : List Gate) :
    ((Finset.range gs.length).filter (tagged gs ·)).card = (gs.filter ntag).length := by
  induction gs using List.reverseRecOn with
  | nil => simp
  | append_singleton gs g ih =>
    have sub : (Finset.range gs.length).filter (tagged (gs ++ [g]) ·) =
        (Finset.range gs.length).filter (tagged gs ·) := by
      apply Finset.filter_congr
      intro i hi
      simp [tagged,List.getElem?_append_left (Finset.mem_range.mp hi)]
    have atg : tagged (gs ++ [g]) gs.length = ntag g := by simp [tagged]
    have fresh : gs.length ∉ (Finset.range gs.length).filter (tagged gs ·) := by simp
    simp only [List.length_append,List.length_singleton,Finset.range_add_one, Finset.filter_insert, sub,
      List.filter_append]
    cases h : ntag g <;> simp [atg,h,fresh,ih]

theorem project {n m : ℕ} (v : Fin n) (pi : Fin n → Fin m) (f : (Fin n → Bool) → Bool)
    (x : Fin n → Bool) (ess : f (Function.update x v false) ≠ f (Function.update x v true))
    (nc : ∃ y z : Fin m → Bool, f (Function.update (y ∘ pi) v false) ≠ f (Function.update (z ∘ pi) v false))
    (C : Circuit)
    (hops : ∀ g ∈ C.gates, (g.op = .and ∨ g.op = .or ∨ g.op = .not) ∧ g.inputs.length ≤ 2)
    (hev : ∀ x : Fin n → Bool, C.eval (List.ofFn x) = f x) :
    ∃ D : Circuit,
      (∀ g ∈ D.gates, (g.op = .and ∨ g.op = .or ∨ g.op = .not) ∧ g.inputs.length ≤ 2) ∧
      (∀ y : Fin m → Bool, D.eval (List.ofFn y) = f (Function.update (y ∘ pi) v false)) ∧
      bc D.gates + 1 ≤ bc C.gates := by
  let pin := fun y => Function.update (y ∘ pi) v false
  let x0 := Function.update x v false
  let x1 := Function.update x v true
  let X := fun y => List.ofFn (pin y)
  let F := fun w (y : Fin m → Bool) => (C.wires (X y)).getD w false
  let A := fun w => (C.wires (List.ofFn x0)).getD w false
  let B := fun w => (C.wires (List.ofFn x1)).getD w false
  have wire : ∀ xs, C.wires xs = run C.gates xs := fun _ => rfl
  have dif : A C.output ≠ B C.output := by
    change C.eval (List.ofFn x0) ≠ C.eval (List.ofFn x1)
    rw [hev,hev]
    exact ess
  have nconst : ¬ Const (F C.output) := by
    rintro ⟨v,hv⟩
    obtain ⟨u,w,hd⟩ := nc
    apply hd
    exact (hev (pin u)).symm.trans ((hv u).trans ((hv w).symm.trans (hev (pin w))))
  have out : C.output < n + C.gates.length := by
    by_contra! h
    apply dif
    simp [A,B,wire,List.getD_eq_default,run_length,h]
  have recF : ∀ j (hj : j < C.gates.length) y, F (n+j) y = C.gates[j].op.eval
      (C.gates[j].inputs.map fun i => if i < n+j then F i y else false) := by
    intro j hj y
    simpa [F,X,wire] using run_gate C.gates (X y) j hj
  have recA : ∀ j (hj : j < C.gates.length), A (n+j) = C.gates[j].op.eval
      (C.gates[j].inputs.map fun i => if i < n+j then A i else false) := by
    intro j hj
    simpa [A,wire] using run_gate C.gates (List.ofFn x0) j hj
  have recB : ∀ j (hj : j < C.gates.length), B (n+j) = C.gates[j].op.eval
      (C.gates[j].inputs.map fun i => if i < n+j then B i else false) := by
    intro j hj
    simpa [B,wire] using run_gate C.gates (List.ofFn x1) j hj
  have inputs : ∀ (k : Fin n) y, F k.val y = pin y k := by
    intro k y
    dsimp [F, X]
    rw [wire,run_input _ _ _ (by simpa using k.isLt),List.getD_eq_getElem _ _ (by simpa using k.isLt),List.getElem_ofFn]
  have varies : ∀ k < n, A k ≠ B k → Const (F k) := by
    intro k hk hkdiff
    have h5 : k = v.val := by
      by_contra hk5
      apply hkdiff
      simp only [A,B,wire]
      rw [run_input _ _ _ (by simpa using hk),run_input _ _ _ (by simpa using hk)]
      rw [List.getD_eq_getElem _ _ (by simpa using hk),List.getD_eq_getElem _ _ (by simpa using hk)]
      simp only [List.getElem_ofFn]
      rw [show x0 = Function.update x v false from rfl, show x1 = Function.update x v true from rfl,
        Function.update_of_ne (show (⟨k,hk⟩ : Fin n) ≠ v from fun h => hk5 (congrArg Fin.val h)),
        Function.update_of_ne (show (⟨k,hk⟩ : Fin n) ≠ v from fun h => hk5 (congrArg Fin.val h))]
    subst k
    exact ⟨false,fun y => (inputs v y).trans (by simp [pin])⟩
  obtain ⟨j,hj,hjop,hjdrop⟩ := exists_binary_drop n C.gates F A B hops recF recA recB varies out dif nconst
  have hin : ∀ i < n, (∃ c, ∀ y, (X y).getD i false = c) ∨ ∃ k < m, ∀ y, (X y).getD i false = (List.ofFn y).getD k false := by
    intro i hi
    let a : Fin n := ⟨i,hi⟩
    have hv : ∀ y, (X y).getD i false = pin y a := by
      intro y
      have q := inputs a y
      change (run C.gates (X y)).getD i false = pin y a at q
      rw [run_input _ _ _ (by simpa [X] using hi)] at q
      exact q
    by_cases h : a = v
    · exact Or.inl ⟨false,fun y => (hv y).trans (by simp [h,pin])⟩
    · refine Or.inr ⟨(pi a).val,(pi a).isLt,fun y => ?_⟩
      rw [hv, List.getD_eq_getElem _ _ (by simpa using (pi a).isLt),List.getElem_ofFn]
      exact Function.update_of_ne h _ _
  obtain ⟨D,S,hg,_,_,hc,ht,hs,he⟩ := circuitTagged n m C X hops (by simp [X]) hin recF
    (fun i hi y => run_input _ _ _ (by simpa [X] using hi)) out nconst
  refine ⟨D,hg,fun y => (he y).trans (hev _), ?_⟩
  let p := fun k => tagged C.gates k = true
  have hjtag : ¬p j := by
    dsimp [p,tagged]
    rw [List.getElem?_eq_getElem hj]
    generalize heq : C.gates[j] = gate at *
    obtain ⟨op,args⟩ := gate
    cases op <;> simp_all [ntag]
  have sep := Finset.card_filter_add_card_filter_not (s := S) p
  have sep0 := Finset.card_filter_add_card_filter_not (s := Finset.range C.gates.length) p
  have loc : S.filter (fun a => ¬p a) ⊆ ((Finset.range C.gates.length).filter (fun a => ¬p a)).erase j := by
    intro i hi
    obtain ⟨hi,hn⟩ := Finset.mem_filter.mp hi
    refine Finset.mem_erase.mpr ⟨?_,Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (hs i hi).1,hn⟩⟩
    rintro rfl
    exact (hs i hi).2 hjdrop
  have hb := Finset.card_le_card loc
  rw [Finset.card_erase_of_mem (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hj,hjtag⟩)] at hb
  have positive : 0 < ((Finset.range C.gates.length).filter (fun a => ¬p a)).card :=
    Finset.card_pos.mpr ⟨j,Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hj,hjtag⟩⟩
  dsimp [p] at sep sep0 hb positive
  rw [tag_card,Finset.card_range] at sep0
  dsimp [bc]
  omega
end BinaryPin

end PEqualNP.Outside.L_meta_123146.Pin

namespace PEqualNP.Outside.L_meta_123146.Signed

open PEqualNP.CircuitLowerBounds

section Live

variable {α : Type} [DecidableEq α]

def build (ops : α → α → Finset α) (goal : α) : ℕ → Finset α → Prop
  | 0, available => goal ∈ available
  | k + 1, available => build ops goal k available ∨
    ∃ a ∈ available, ∃ b ∈ available, a ≠ b ∧
      ∃ z ∈ ops a b, build ops goal k (insert z available)

def live (ops : α → α → Finset α) (goal : α) : ℕ → Finset α → Prop
  | 0, s => s = {goal}
  | k + 1, s => live ops goal k s ∨
    ∃ a ∈ s, ∃ b ∈ s, a ≠ b ∧ ∃ z ∈ ops a b, z ∉ s ∧
      ∃ rest : Finset α, s = insert a (insert b rest) ∧ live ops goal k (insert z rest)

theorem compress {ops : α → α → Finset α} {goal : α} {k : ℕ} {available : Finset α}
    (h : build ops goal k available) : ∃ s ⊆ available, live ops goal k s := by
  induction k generalizing available with
  | zero =>
    exact ⟨{goal}, Finset.singleton_subset_iff.mpr h, rfl⟩
  | succ k ih =>
    rcases h with skip | ⟨a, ha, b, hb, hab, z, hz, tail⟩
    · obtain ⟨s, hs, hrun⟩ := ih skip
      exact ⟨s, hs, Or.inl hrun⟩
    · obtain ⟨t, ht, hrun⟩ := ih tail
      by_cases sub : t ⊆ available
      · exact ⟨t, sub, Or.inl hrun⟩
      · have hzmem : z ∈ t := by
          by_contra hn
          apply sub
          intro u hu
          rcases Finset.mem_insert.mp (ht hu) with rfl | ok
          · exact False.elim (hn hu)
          · exact ok
        have hzout : z ∉ available := by
          intro hh
          exact sub ((Finset.insert_eq_of_mem hh) ▸ ht)
        let rest := t.erase z
        have hrest : rest ⊆ available := by
          intro u hu
          have hu' := Finset.mem_erase.mp hu
          exact (Finset.mem_insert.mp (ht hu'.2)).resolve_left hu'.1
        let s := insert a (insert b rest)
        have hs : s ⊆ available := Finset.insert_subset ha (Finset.insert_subset hb hrest)
        refine ⟨s, hs, Or.inr ⟨a, by simp [s], b, by simp [s], hab, z, hz,
          fun h => hzout (hs h), rest, rfl, ?_⟩⟩
        simpa [rest, Finset.insert_erase hzmem] using hrun

theorem live_card {ops : α → α → Finset α} {goal : α} {k : ℕ} {s : Finset α}
    (h : live ops goal k s) : s.card ≤ k + 1 := by
  induction k generalizing s with
  | zero => change s = {goal} at h; simp [h]
  | succ k ih =>
    rcases h with skip | ⟨a, ha, b, hb, hab, z, hz, hout, rest, rfl, tail⟩
    · exact (ih skip).trans (by omega)
    · have hzrest : z ∉ rest := fun hm => hout (by simp [hm])
      have htail := ih tail
      rw [Finset.card_insert_of_notMem hzrest] at htail
      have h₁ := Finset.card_insert_le a (insert b rest)
      have h₂ := Finset.card_insert_le b rest
      omega

theorem live_separates {ops : α → α → Finset α} {goal : α} (D : α → Prop)
    (hd : D goal) (hops : ∀ a b, ∀ z ∈ ops a b, D z → D a ∨ D b)
    {k : ℕ} {s : Finset α} (h : live ops goal k s) : ∃ w ∈ s, D w := by
  induction k generalizing s with
  | zero => change s = {goal} at h; exact ⟨goal, by simp [h], hd⟩
  | succ k ih =>
    rcases h with skip | ⟨a, ha, b, hb, hab, z, hz, hout, rest, rfl, tail⟩
    · exact ih skip
    · obtain ⟨w, hw, hD⟩ := ih tail
      rcases Finset.mem_insert.mp hw with rfl | hw
      · rcases hops a b w hz hD with h | h
        · exact ⟨a, ha, h⟩
        · exact ⟨b, hb, h⟩
      · exact ⟨w, by simp [hw], hD⟩

theorem first_live {ops : α → α → Finset α} {goal : α} {k : ℕ} {s : Finset α}
    (h : live ops goal (k + 1) s) :
    s = {goal} ∨
    ∃ a ∈ s, ∃ b ∈ s, a ≠ b ∧ ∃ z ∈ ops a b, z ∉ s ∧
      ∃ rest : Finset α, s = insert a (insert b rest) ∧ live ops goal k (insert z rest) := by
  induction k with
  | zero => exact h
  | succ k ih =>
    rcases h with skip | step
    · rcases ih skip with done | ⟨a, ha, b, hb, hab, z, hz, hn, r, hs, tail⟩
      · exact .inl done
      · exact .inr ⟨a, ha, b, hb, hab, z, hz, hn, r, hs, Or.inl tail⟩
    · exact .inr step

end Live

section FreeNot

def ops {n : ℕ} (x y : BitVec n) : List (BitVec n) :=
  [x &&& y, x ||| y, x &&& ~~~y, y &&& ~~~x]

abbrev basicOps {n : ℕ} (a b : BitVec n) : Finset (BitVec n) := (ops a b).toFinset

theorem ops_swap {n : ℕ} (a b : BitVec n) : basicOps a b = basicOps b a := by
  ext z
  simp only [basicOps, ops, List.mem_toFinset, List.mem_cons, List.not_mem_nil, or_false]
  rw [BitVec.and_comm a b, BitVec.or_comm a b]
  tauto

def holds {n : ℕ} (av : Finset (BitVec n)) (z : BitVec n) : Prop :=
  z = 0 ∨ z = ~~~0 ∨ ∃ a ∈ av, z = a ∨ z = ~~~a

theorem holds_insert {n : ℕ} {av : Finset (BitVec n)} {z a : BitVec n} (h : holds av z) :
    holds (insert a av) z := by
  rcases h with h | h | ⟨u, hu, he⟩
  · exact .inl h
  · exact .inr (.inl h)
  · exact .inr (.inr ⟨u, Finset.mem_insert_of_mem hu, he⟩)

theorem holds_mono {n : ℕ} {av av' : Finset (BitVec n)} (sub : av ⊆ av') {x : BitVec n}
    (h : holds av x) : holds av' x := by
  rcases h with h | h | ⟨a, ha, e⟩
  · exact .inl h
  · exact .inr (.inl h)
  · exact .inr (.inr ⟨a, sub ha, e⟩)

theorem holds_not {n : ℕ} {av : Finset (BitVec n)} {z : BitVec n} (h : holds av z) :
    holds av (~~~z) := by
  rcases h with rfl | rfl | ⟨a, ha, he⟩
  · exact .inr (.inl rfl)
  · exact .inl BitVec.not_not
  · rcases he with he | he <;> rw [he]
    · exact .inr (.inr ⟨a, ha, .inr rfl⟩)
    · exact .inr (.inr ⟨a, ha, .inl BitVec.not_not⟩)

def reachable {n : ℕ} (av : Finset (BitVec n)) (z : BitVec n) : Prop :=
  holds av z ∨ ∃ a ∈ av, ∃ b ∈ av, a ≠ b ∧ ∃ w ∈ basicOps a b, holds (insert w av) z

theorem reachable_not {n : ℕ} {av : Finset (BitVec n)} {z : BitVec n} (h : reachable av z) :
    reachable av (~~~z) := by
  rcases h with h | ⟨a, ha, b, hb, ne, w, hop, hw⟩
  · exact .inl (holds_not h)
  · exact .inr ⟨a, ha, b, hb, ne, w, hop, holds_not hw⟩

theorem bv_zero_and {n : ℕ} (x : BitVec n) : (0 : BitVec n) &&& x = 0 := BitVec.zero_and
theorem bv_and_zero {n : ℕ} (x : BitVec n) : x &&& (0 : BitVec n) = 0 := BitVec.and_zero
theorem bv_zero_or {n : ℕ} (x : BitVec n) : (0 : BitVec n) ||| x = x := BitVec.zero_or
theorem bv_or_zero {n : ℕ} (x : BitVec n) : x ||| (0 : BitVec n) = x := BitVec.or_zero
theorem bv_not_zero_and {n : ℕ} (x : BitVec n) : ~~~(0 : BitVec n) &&& x = x := by
  apply BitVec.eq_of_getElem_eq; intro i hi; simp
theorem bv_and_not_zero {n : ℕ} (x : BitVec n) : x &&& ~~~(0 : BitVec n) = x := by
  apply BitVec.eq_of_getElem_eq; intro i hi; simp
theorem bv_not_zero_or {n : ℕ} (x : BitVec n) : ~~~(0 : BitVec n) ||| x = ~~~0 := by
  apply BitVec.eq_of_getElem_eq; intro i hi; simp
theorem bv_or_not_zero {n : ℕ} (x : BitVec n) : x ||| ~~~(0 : BitVec n) = ~~~0 := by
  apply BitVec.eq_of_getElem_eq; intro i hi; simp

set_option maxRecDepth 5000 in
theorem and_reach {n : ℕ} {av : Finset (BitVec n)} {x y : BitVec n}
    (hx : holds av x) (hy : holds av y) : reachable av (x &&& y) := by
  have const0 : holds av (0 : BitVec n) := .inl rfl
  have oldx := hx
  rcases hx with rfl | rfl | ⟨a, ha, ea⟩
  · rw [bv_zero_and]; exact .inl const0
  · rw [bv_not_zero_and]; exact .inl hy
  rcases hy with rfl | rfl | ⟨b, hb, eb⟩
  · rw [bv_and_zero]; exact .inl const0
  · rw [bv_and_not_zero]; exact .inl oldx
  by_cases h : a = b
  · subst b
    rcases ea with ea | ea <;> rcases eb with eb | eb <;> rw [ea, eb] <;>
      simp only [BitVec.and_self, BitVec.and_not_self, BitVec.not_and_self] <;>
      first | exact .inl const0 | exact .inl (.inr (.inr ⟨a, ha, .inl rfl⟩)) |
        exact .inl (.inr (.inr ⟨a, ha, .inr rfl⟩))
  have add (w : BitVec n) (hw : w ∈ basicOps a b) (z : BitVec n) (hz : z = w ∨ z = ~~~w) :
      reachable av z :=
    .inr ⟨a, ha, b, hb, h, w, hw, .inr (.inr ⟨w, Finset.mem_insert_self .., hz⟩)⟩
  rcases ea with ea | ea <;> rcases eb with eb | eb <;> rw [ea, eb]
  · exact add _ (by simp [basicOps, ops]) _ (.inl rfl)
  · exact add _ (by simp [basicOps, ops]) _ (.inl rfl)
  · exact add _ (by simp [basicOps, ops]) _ (.inl (BitVec.and_comm ..))
  · exact add _ (by simp [basicOps, ops]) _ (.inr BitVec.not_or.symm)

theorem or_reach {n : ℕ} {av : Finset (BitVec n)} {x y : BitVec n}
    (hx : holds av x) (hy : holds av y) : reachable av (x ||| y) := by
  simpa only [BitVec.not_and, BitVec.not_not] using
    reachable_not (and_reach (holds_not hx) (holds_not hy))

theorem mem_ops_reach {n : ℕ} {av : Finset (BitVec n)} {x y z : BitVec n}
    (hx : holds av x) (hy : holds av y) (hz : z ∈ basicOps x y) : reachable av z := by
  simp only [basicOps, ops, List.mem_toFinset, List.mem_cons, List.not_mem_nil, or_false] at hz
  rcases hz with rfl | rfl | rfl | rfl
  · exact and_reach hx hy
  · exact or_reach hx hy
  · exact and_reach hx (holds_not hy)
  · exact and_reach hy (holds_not hx)

theorem mem_ops_const {n : ℕ} {av : Finset (BitVec n)} {x y z : BitVec n}
    (hx : holds av x) (hy : holds av y)
    (hconst : (x = 0 ∨ x = ~~~0) ∨ (y = 0 ∨ y = ~~~0))
    (hz : z ∈ basicOps x y) : holds av z := by
  simp only [basicOps, ops, List.mem_toFinset, List.mem_cons, List.not_mem_nil, or_false] at hz
  have h0 : holds av (0 : BitVec n) := .inl rfl
  have h1 : holds av (~~~(0 : BitVec n)) := .inr (.inl rfl)
  have hnx : holds av (~~~x) := holds_not hx
  have hny : holds av (~~~y) := holds_not hy
  rcases hconst with (rfl | rfl) | (rfl | rfl) <;> rcases hz with rfl | rfl | rfl | rfl
  · rw [bv_zero_and]; exact h0
  · rw [bv_zero_or]; exact hy
  · rw [bv_zero_and]; exact h0
  · rw [bv_and_not_zero]; exact hy
  · rw [bv_not_zero_and]; exact hy
  · rw [bv_not_zero_or]; exact h1
  · rw [bv_not_zero_and]; exact hny
  · rw [BitVec.not_not, bv_and_zero]; exact h0
  · rw [bv_and_zero]; exact h0
  · rw [bv_or_zero]; exact hx
  · rw [bv_and_not_zero]; exact hx
  · rw [bv_zero_and]; exact h0
  · rw [bv_and_not_zero]; exact hx
  · rw [bv_or_not_zero]; exact h1
  · rw [BitVec.not_not, bv_and_zero]; exact h0
  · rw [bv_not_zero_and]; exact hnx

def SignedBuild {n : ℕ} (k : ℕ) (av : Finset (BitVec n)) (z : BitVec n) : Prop :=
  z = 0 ∨ z = ~~~0 ∨ build basicOps z k av ∨ build basicOps (~~~z) k av

theorem sb_zero {n : ℕ} {av : Finset (BitVec n)} {z : BitVec n} (h : holds av z) :
    SignedBuild 0 av z := by
  rcases h with h | h | ⟨a, ha, e | e⟩
  · exact Or.inl h
  · exact Or.inr (Or.inl h)
  · subst z; exact Or.inr (Or.inr (Or.inl ha))
  · subst z; exact Or.inr (Or.inr (Or.inr (by simpa only [BitVec.not_not, build] using ha)))

theorem sb_wait {n : ℕ} {av : Finset (BitVec n)} {z : BitVec n} {k : ℕ}
    (h : SignedBuild k av z) : SignedBuild (k + 1) av z := by
  rcases h with h | h | h | h
  · exact .inl h
  · exact .inr (.inl h)
  · exact .inr (.inr (.inl (.inl h)))
  · exact .inr (.inr (.inr (.inl h)))

theorem sb_le {n : ℕ} {av : Finset (BitVec n)} {z : BitVec n} {k l : ℕ} (hkl : k ≤ l)
    (h : SignedBuild k av z) : SignedBuild l av z := by
  induction hkl with
  | refl => exact h
  | step _ ih => exact sb_wait ih

theorem sb_step {n : ℕ} {av : Finset (BitVec n)} {t a b z : BitVec n} {k : ℕ}
    (ha : a ∈ av) (hb : b ∈ av) (hne : a ≠ b) (hz : z ∈ basicOps a b)
    (h : SignedBuild k (insert z av) t) : SignedBuild (k + 1) av t := by
  rcases h with h | h | h | h
  · exact .inl h
  · exact .inr (.inl h)
  · exact .inr (.inr (.inl (.inr ⟨a, ha, b, hb, hne, z, hz, h⟩)))
  · exact .inr (.inr (.inr (.inr ⟨a, ha, b, hb, hne, z, hz, h⟩)))

theorem sb_advance {n : ℕ} {av : Finset (BitVec n)} {z t : BitVec n} {k : ℕ}
    (hz : reachable av z)
    (next : ∀ av' : Finset (BitVec n), av ⊆ av' → holds av' z → SignedBuild k av' t) :
    SignedBuild (k + 1) av t := by
  rcases hz with h | ⟨a, ha, b, hb, hn, w, hw, ok⟩
  · exact sb_wait (next av (fun _ h => h) h)
  · exact sb_step ha hb hn hw (next (insert w av) (fun _ h => Finset.mem_insert_of_mem h) ok)

theorem ops_map_of {n m : ℕ} {f : BitVec n → BitVec m}
    (hAnd : ∀ a b, f (a &&& b) = (f a &&& f b))
    (hOr : ∀ a b, f (a ||| b) = (f a ||| f b))
    (hNot : ∀ a, f (~~~a) = ~~~(f a)) :
    ∀ a b z, z ∈ basicOps a b → f z ∈ basicOps (f a) (f b) := by
  intro a b z hz
  simp only [basicOps, ops, List.mem_toFinset, List.mem_cons, List.not_mem_nil, or_false] at hz ⊢
  rcases hz with rfl | rfl | rfl | rfl <;> simp [hAnd, hOr, hNot]

theorem live_transport {n m : ℕ} {f : BitVec n → BitVec m}
    (hm : ∀ a b z, z ∈ basicOps a b → f z ∈ basicOps (f a) (f b))
    {g : BitVec n} {k : ℕ} {s : Finset (BitVec n)} {av : Finset (BitVec m)}
    (run : live basicOps g k s)
    (hav : ∀ w ∈ s, holds av (f w)) : SignedBuild k av (f g) := by
  induction k generalizing s av with
  | zero =>
    change s = {g} at run
    exact sb_zero (hav g (by simp [run]))
  | succ k ih =>
    rcases run with skip | ⟨a, ha, b, hb, hn, z, hz, hout, r, he, tail⟩
    · exact sb_wait (ih skip hav)
    · apply sb_advance (mem_ops_reach (hav a ha) (hav b hb) (hm a b z hz))
      intro av' sub ok
      apply ih tail
      intro u hu
      rcases Finset.mem_insert.mp hu with rfl | hr
      · exact ok
      · exact holds_mono sub (hav u (by simp [he, hr]))

theorem live_transport_save_const {n m : ℕ} {f : BitVec n → BitVec m}
    (hm : ∀ a b z, z ∈ basicOps a b → f z ∈ basicOps (f a) (f b))
    {g p : BitVec n} {k : ℕ} {s : Finset (BitVec n)} {av : Finset (BitVec m)}
    (run : live basicOps g k s)
    (hp : p ∈ s) (hconst : f p = 0 ∨ f p = ~~~0)
    (hng : f g ≠ 0 ∧ f g ≠ ~~~0)
    (hav : ∀ w ∈ s, holds av (f w)) :
    1 ≤ k ∧ SignedBuild (k - 1) av (f g) := by
  induction k generalizing s av with
  | zero =>
    change s = {g} at run
    have hpg : p = g := by simpa [run] using hp
    subst hpg
    rcases hconst with h | h
    · exact (hng.1 h).elim
    · exact (hng.2 h).elim
  | succ k ih =>
    simp only [Nat.add_sub_cancel]
    rcases run with skip | ⟨a, ha, b, hb, hn, z, hz, hout, r, he, tail⟩
    · obtain ⟨hk, hsb⟩ := ih skip hp hav
      exact ⟨by omega, sb_le (by omega) hsb⟩
    · have mapped := hm a b z hz
      have inOld : ∀ u ∈ r, holds av (f u) := fun u hu => hav u (by simp [he, hu])
      by_cases touches : p = a ∨ p = b
      · have hc : (f a = 0 ∨ f a = ~~~0) ∨ (f b = 0 ∨ f b = ~~~0) :=
          touches.elim (fun h => .inl (h ▸ hconst)) (fun h => .inr (h ▸ hconst))
        have collapsed := mem_ops_const (hav a ha) (hav b hb) hc mapped
        refine ⟨by omega, live_transport hm tail ?_⟩
        intro u hu
        rcases Finset.mem_insert.mp hu with rfl | hr
        · exact collapsed
        · exact inOld u hr
      · have pr : p ∈ r := by
          rw [he] at hp
          simpa [Finset.mem_insert, not_or.mp touches |>.1, not_or.mp touches |>.2] using hp
        have pt : p ∈ insert z r := Finset.mem_insert_of_mem pr
        refine ⟨by omega, ?_⟩
        rcases mem_ops_reach (hav a ha) (hav b hb) mapped with hok | ⟨x, hx, y, hy, hxy, w, hw, hok⟩
        · obtain ⟨hk, hsb⟩ := ih tail pt (fun u hu => by
            rcases Finset.mem_insert.mp hu with rfl | hr
            · exact hok
            · exact inOld u hr)
          exact sb_le (by omega) hsb
        · obtain ⟨hk, hsb⟩ := ih tail pt (av := insert w av) (fun u hu => by
            rcases Finset.mem_insert.mp hu with rfl | hr
            · exact hok
            · exact holds_insert (inOld u hr))
          have hstep := sb_step hx hy hxy hw hsb
          exact sb_le (by omega) hstep

theorem canalize_ops {n m : ℕ} {f0 f1 : BitVec n → BitVec m}
    (hAnd0 : ∀ a b, f0 (a &&& b) = (f0 a &&& f0 b))
    (_hOr0 : ∀ a b, f0 (a ||| b) = (f0 a ||| f0 b))
    (hNot0 : ∀ a, f0 (~~~a) = ~~~(f0 a))
    (hAnd1 : ∀ a b, f1 (a &&& b) = (f1 a &&& f1 b))
    (hOr1 : ∀ a b, f1 (a ||| b) = (f1 a ||| f1 b))
    (hNot1 : ∀ a, f1 (~~~a) = ~~~(f1 a))
    {a b p z : BitVec n} (htouch : p = a ∨ p = b)
    (hp0 : f0 p = 0) (hp1 : f1 p = ~~~0) (hz : z ∈ basicOps a b) :
    (f0 z = 0 ∨ f0 z = ~~~0) ∨ (f1 z = 0 ∨ f1 z = ~~~0) := by
  simp only [basicOps, ops, List.mem_toFinset, List.mem_cons, List.not_mem_nil, or_false] at hz
  rcases htouch with rfl | rfl <;> rcases hz with rfl | rfl | rfl | rfl
  · left; left; rw [hAnd0, hp0, bv_zero_and]
  · right; right; rw [hOr1, hp1, bv_not_zero_or]
  · left; left; rw [hAnd0, hNot0, hp0, bv_zero_and]
  · right; left; rw [hAnd1, hNot1, hp1, BitVec.not_not, bv_and_zero]
  · left; left; rw [hAnd0, hp0, bv_and_zero]
  · right; right; rw [hOr1, hp1, bv_or_not_zero]
  · right; left; rw [hAnd1, hNot1, hp1, BitVec.not_not, bv_and_zero]
  · left; left; rw [hAnd0, hNot0, hp0, bv_zero_and]

theorem live_transport_save2 {n m : ℕ} {f0 f1 : BitVec n → BitVec m}
    (hAnd0 : ∀ a b, f0 (a &&& b) = (f0 a &&& f0 b))
    (hOr0 : ∀ a b, f0 (a ||| b) = (f0 a ||| f0 b))
    (hNot0 : ∀ a, f0 (~~~a) = ~~~(f0 a))
    (hAnd1 : ∀ a b, f1 (a &&& b) = (f1 a &&& f1 b))
    (hOr1 : ∀ a b, f1 (a ||| b) = (f1 a ||| f1 b))
    (hNot1 : ∀ a, f1 (~~~a) = ~~~(f1 a))
    {g p : BitVec n} {k : ℕ} {s : Finset (BitVec n)} {av0 av1 : Finset (BitVec m)}
    (run : live basicOps g k s)
    (hp : p ∈ s) (hp0 : f0 p = 0) (hp1 : f1 p = ~~~0)
    (hng0 : f0 g ≠ 0 ∧ f0 g ≠ ~~~0) (hng1 : f1 g ≠ 0 ∧ f1 g ≠ ~~~0)
    (hav0 : ∀ w ∈ s, holds av0 (f0 w))
    (hav1 : ∀ w ∈ s, holds av1 (f1 w)) :
    2 ≤ k ∧ (SignedBuild (k - 2) av0 (f0 g) ∨ SignedBuild (k - 2) av1 (f1 g)) := by
  have hm0 := ops_map_of hAnd0 hOr0 hNot0
  have hm1 := ops_map_of hAnd1 hOr1 hNot1
  induction k generalizing s av0 av1 with
  | zero =>
    change s = {g} at run
    have hpg : p = g := by simpa [run] using hp
    subst hpg
    exact (hng0.1 hp0).elim
  | succ k ih =>
    rcases run with skip | ⟨a, ha, b, hb, hn, z, hz, hout, r, he, tail⟩
    · obtain ⟨hk, hsb⟩ := ih skip hp hav0 hav1
      refine ⟨by omega, hsb.imp (sb_le (by omega)) (sb_le (by omega))⟩
    · have inOld0 : ∀ u ∈ r, holds av0 (f0 u) := fun u hu => hav0 u (by simp [he, hu])
      have inOld1 : ∀ u ∈ r, holds av1 (f1 u) := fun u hu => hav1 u (by simp [he, hu])
      by_cases touches : p = a ∨ p = b
      · have hcan := canalize_ops hAnd0 hOr0 hNot0 hAnd1 hOr1 hNot1 touches hp0 hp1 hz
        rcases hcan with hcz0 | hcz1
        · have hz0 : holds av0 (f0 z) := hcz0.elim .inl (fun h => .inr (.inl h))
          obtain ⟨hk, hsb⟩ := live_transport_save_const hm0 tail (Finset.mem_insert_self z r)
            hcz0 hng0 (fun u hu => by
              rcases Finset.mem_insert.mp hu with rfl | hr
              · exact hz0
              · exact inOld0 u hr)
          exact ⟨by omega, .inl (sb_le (by omega) hsb)⟩
        · have hz1 : holds av1 (f1 z) := hcz1.elim .inl (fun h => .inr (.inl h))
          obtain ⟨hk, hsb⟩ := live_transport_save_const hm1 tail (Finset.mem_insert_self z r)
            hcz1 hng1 (fun u hu => by
              rcases Finset.mem_insert.mp hu with rfl | hr
              · exact hz1
              · exact inOld1 u hr)
          exact ⟨by omega, .inr (sb_le (by omega) hsb)⟩
      · have pr : p ∈ r := by
          rw [he] at hp
          simpa [Finset.mem_insert, not_or.mp touches |>.1, not_or.mp touches |>.2] using hp
        have pt : p ∈ insert z r := Finset.mem_insert_of_mem pr
        have hr0 := mem_ops_reach (hav0 a ha) (hav0 b hb) (hm0 a b z hz)
        have hr1 := mem_ops_reach (hav1 a ha) (hav1 b hb) (hm1 a b z hz)
        rcases hr0 with hok0 | ⟨x0, hx0, y0, hy0, hxy0, w0, hw0, hok0⟩
        · rcases hr1 with hok1 | ⟨x1, hx1, y1, hy1, hxy1, w1, hw1, hok1⟩
          · obtain ⟨hk, hsb⟩ := ih tail pt
              (fun u hu => by rcases Finset.mem_insert.mp hu with rfl | hr; exact hok0; exact inOld0 u hr)
              (fun u hu => by rcases Finset.mem_insert.mp hu with rfl | hr; exact hok1; exact inOld1 u hr)
            exact ⟨by omega, hsb.imp (sb_le (by omega)) (sb_le (by omega))⟩
          · obtain ⟨hk, hsb⟩ := ih tail pt
              (fun u hu => by rcases Finset.mem_insert.mp hu with rfl | hr; exact hok0; exact inOld0 u hr)
              (av1 := insert w1 av1)
              (fun u hu => by rcases Finset.mem_insert.mp hu with rfl | hr; exact hok1; exact holds_insert (inOld1 u hr))
            refine ⟨by omega, ?_⟩
            rcases hsb with h0 | h1
            · exact .inl (sb_le (by omega) h0)
            · exact .inr (sb_le (by omega) (sb_step hx1 hy1 hxy1 hw1 h1))
        · rcases hr1 with hok1 | ⟨x1, hx1, y1, hy1, hxy1, w1, hw1, hok1⟩
          · obtain ⟨hk, hsb⟩ := ih tail pt
              (av0 := insert w0 av0)
              (fun u hu => by rcases Finset.mem_insert.mp hu with rfl | hr; exact hok0; exact holds_insert (inOld0 u hr))
              (fun u hu => by rcases Finset.mem_insert.mp hu with rfl | hr; exact hok1; exact inOld1 u hr)
            refine ⟨by omega, ?_⟩
            rcases hsb with h0 | h1
            · exact .inl (sb_le (by omega) (sb_step hx0 hy0 hxy0 hw0 h0))
            · exact .inr (sb_le (by omega) h1)
          · obtain ⟨hk, hsb⟩ := ih tail pt
              (av0 := insert w0 av0)
              (fun u hu => by rcases Finset.mem_insert.mp hu with rfl | hr; exact hok0; exact holds_insert (inOld0 u hr))
              (av1 := insert w1 av1)
              (fun u hu => by rcases Finset.mem_insert.mp hu with rfl | hr; exact hok1; exact holds_insert (inOld1 u hr))
            refine ⟨by omega, ?_⟩
            rcases hsb with h0 | h1
            · exact .inl (sb_le (by omega) (sb_step hx0 hy0 hxy0 hw0 h0))
            · exact .inr (sb_le (by omega) (sb_step hx1 hy1 hxy1 hw1 h1))

def selectRows {n m : ℕ} (rows : Fin m → Fin n) (w : BitVec n) : BitVec m :=
  (BitVec.ofBoolListLE (List.ofFn (fun k : Fin m => w[(rows k).val]))).cast List.length_ofFn

theorem selectRows_bit {n m : ℕ} (rows : Fin m → Fin n) (w : BitVec n) (j : Fin m) :
    (selectRows rows w)[j.val] = w[(rows j).val] := by
  rw [← BitVec.getLsbD_eq_getElem j.isLt]
  simp only [selectRows, BitVec.getLsbD_cast, BitVec.getLsbD_ofBoolListLE,
    List.getD_eq_getElem?_getD, List.getElem?_ofFn, j.isLt, dite_eq_left, Option.getD_some]

theorem selectRows_land {n m : ℕ} (rows : Fin m → Fin n) (u v : BitVec n) :
    selectRows rows (u &&& v) = (selectRows rows u &&& selectRows rows v) := by
  apply BitVec.eq_of_getElem_eq
  intro j hj
  let k : Fin m := ⟨j, hj⟩
  change (selectRows rows (u &&& v))[k.val] = (selectRows rows u &&& selectRows rows v)[k.val]
  simp only [selectRows_bit, BitVec.getElem_and]

theorem selectRows_lor {n m : ℕ} (rows : Fin m → Fin n) (u v : BitVec n) :
    selectRows rows (u ||| v) = (selectRows rows u ||| selectRows rows v) := by
  apply BitVec.eq_of_getElem_eq
  intro j hj
  let k : Fin m := ⟨j, hj⟩
  change (selectRows rows (u ||| v))[k.val] = (selectRows rows u ||| selectRows rows v)[k.val]
  simp only [selectRows_bit, BitVec.getElem_or]

theorem selectRows_neg {n m : ℕ} (rows : Fin m → Fin n) (u : BitVec n) :
    selectRows rows (~~~u) = ~~~selectRows rows u := by
  apply BitVec.eq_of_getElem_eq
  intro j hj
  let k : Fin m := ⟨j, hj⟩
  change (selectRows rows (~~~u))[k.val] = (~~~selectRows rows u)[k.val]
  simp only [selectRows_bit, BitVec.getElem_not]

def bitDiff {n : ℕ} (a b : Fin n) (w : BitVec n) : Prop :=
  w[a.val] ≠ w[b.val]

theorem ops_bitDiff {n : ℕ} (a b : Fin n) (x y z : BitVec n) (hz : z ∈ basicOps x y)
    (hd : bitDiff a b z) : bitDiff a b x ∨ bitDiff a b y := by
  simp only [basicOps, ops, List.mem_toFinset, List.mem_cons, List.not_mem_nil, or_false] at hz
  by_contra! fail
  obtain ⟨hx, hy⟩ := fail
  apply hd
  unfold bitDiff at hx hy
  simp only [not_not] at hx hy
  rcases hz with rfl | rfl | rfl | rfl <;>
    simp only [BitVec.getElem_and, BitVec.getElem_or, BitVec.getElem_not, hx, hy]

theorem live_has_unique_sep {n : ℕ} {g p : BitVec n} {k : ℕ}
    {s : Finset (BitVec n)} {ls : List (BitVec n)}
    (hs : s ⊆ ls.toFinset) (hl : live basicOps g k s)
    (a b : Fin n) (hd : bitDiff a b g)
    (huniq : ∀ w ∈ ls, bitDiff a b w → w = p) : p ∈ s := by
  obtain ⟨w, hw, hdw⟩ := live_separates (bitDiff a b) hd (ops_bitDiff a b) hl
  have hwp : w = p := huniq w (List.mem_toFinset.mp (hs hw)) hdw
  exact hwp ▸ hw

end FreeNot

section Search60

abbrev W60 := BitVec 60
def sep60 (x : W60) : BitVec 30 := ((x >>> 30) ^^^ x).setWidth 30
def cuts60 (ws : List W60) : BitVec 30 := ws.foldr (fun w v => sep60 w ||| v) 0
def goal60 : W60 := (-1 : BitVec 30) ++ (0 : BitVec 30)

def singles {α : Type} : List α → List (α × List α)
  | [] => []
  | a :: rest => (a, rest) :: (singles rest).map (fun (b, bs) => (b, a :: bs))

def pairs {α : Type} : List α → List (α × α × List α)
  | [] => []
  | a :: rest => (singles rest).map (fun (b, bs) => (a, b, bs)) ++
      (pairs rest).map (fun (b, c, bs) => (b, c, a :: bs))

theorem pick_one {α : Type} {a : α} {ws : List α} (h : a ∈ ws) :
    ∃ rest, (a, rest) ∈ singles ws ∧ ws.Perm (a :: rest) := by
  induction ws with
  | nil => simp at h
  | cons x xs ih =>
    rcases List.mem_cons.mp h with e | h
    · subst x; exact ⟨xs, by simp [singles], .refl _⟩
    · obtain ⟨rest, hm, hp⟩ := ih h
      refine ⟨x :: rest, List.mem_cons_of_mem _ (List.mem_map.mpr ⟨(a, rest), hm, rfl⟩), ?_⟩
      exact (hp.cons x).trans (.swap _ _ _)

theorem pick_two {α : Type} {a b : α} {ws : List α} (ha : a ∈ ws) (hb : b ∈ ws) (hne : a ≠ b) :
    ∃ rest, ((a, b, rest) ∈ pairs ws ∨ (b, a, rest) ∈ pairs ws) ∧
      ws.Perm (a :: b :: rest) := by
  induction ws with
  | nil => simp at ha
  | cons x xs ih =>
    rcases List.mem_cons.mp ha with h | ha
    · subst x
      obtain ⟨r, hm, hp⟩ := pick_one ((List.mem_cons.mp hb).resolve_left (Ne.symm hne))
      exact ⟨r, .inl (List.mem_append_left _ (List.mem_map.mpr ⟨(b, r), hm, rfl⟩)), hp.cons a⟩
    · rcases List.mem_cons.mp hb with h | hb
      · subst x
        obtain ⟨r, hm, hp⟩ := pick_one (ws := xs) (a := a) (by assumption)
        exact ⟨r, .inr (List.mem_append_left _ (List.mem_map.mpr ⟨(a, r), hm, rfl⟩)),
          (hp.cons b).trans (.swap _ _ _)⟩
      · obtain ⟨r, hm, hp⟩ := ih ha hb
        refine ⟨x :: r, ?_,
          (hp.cons x).trans ((List.Perm.swap _ _ _).trans ((List.Perm.swap _ _ _).cons a))⟩
        rcases hm with hm | hm
        · exact .inl (List.mem_append_right _ (List.mem_map.mpr ⟨(a, b, r), hm, rfl⟩))
        · exact .inr (List.mem_append_right _ (List.mem_map.mpr ⟨(b, a, r), hm, rfl⟩))

def differs60 (i : Fin 30) (w : W60) : Prop :=
  w.getLsbD (30 + i.val) ≠ w.getLsbD i.val

theorem ops_differs60 (i : Fin 30) (a b z : W60) (hz : z ∈ basicOps a b)
    (hd : differs60 i z) : differs60 i a ∨ differs60 i b := by
  simp only [basicOps, ops, List.mem_toFinset, List.mem_cons, List.not_mem_nil, or_false] at hz
  by_contra! fail
  obtain ⟨ha, hb⟩ := fail
  apply hd
  unfold differs60 at ha hb
  simp only [not_not] at ha hb
  have hi : 30 + i.val < 60 := by omega
  have hi' : i.val < 60 := by omega
  rcases hz with rfl | rfl | rfl | rfl <;>
    simp only [BitVec.getLsbD_and, BitVec.getLsbD_or, BitVec.getLsbD_not, hi, hi', decide_true,
      Bool.true_and, ha, hb]

theorem cuts60_spec (ws : List W60) (i : Fin 30) :
    (cuts60 ws).getLsbD i.val = true ↔ ∃ w ∈ ws, differs60 i w := by
  induction ws with
  | nil => simp [cuts60]
  | cons a rest ih =>
    change (sep60 a ||| cuts60 rest).getLsbD i.val = true ↔ _
    rw [BitVec.getLsbD_or, Bool.or_eq_true, ih]
    have bx (p q : Bool) : Bool.xor p q = true ↔ p ≠ q := by cases p <;> cases q <;> decide
    simp [sep60, i.isLt, differs60, Nat.add_comm, bx]

theorem cuts60_full {g : W60} (hg : g = goal60 ∨ g = ~~~goal60) {k : ℕ} {ws : List W60}
    (h : live basicOps g k ws.toFinset) : cuts60 ws = -1 := by
  have hd : ∀ i, differs60 i g := by rcases hg with rfl | rfl <;> unfold differs60 <;> decide +kernel
  apply BitVec.eq_of_getElem_eq
  intro j hj
  have hw := live_separates (differs60 ⟨j, hj⟩) (hd ⟨j, hj⟩) (ops_differs60 ⟨j, hj⟩) h
  have hbit := (cuts60_spec ws ⟨j, hj⟩).mpr (by simpa using hw)
  change (cuts60 ws)[j] = (BitVec.allOnes 30)[j]
  rw [BitVec.getElem_allOnes]
  simpa only [BitVec.getLsbD_eq_getElem hj] using hbit

def keepChoices (a b : W60) (r : List W60) : List (List W60) :=
  [r, a :: r, b :: r, a :: b :: r]

theorem recover_kept {ws r : List W60} {a b : W60} {needed : Finset W60}
    (hp : ws.Perm (a :: b :: r)) (hn : ws.Nodup)
    (hs : ws.toFinset = insert a (insert b needed)) :
    ∃ kept ∈ keepChoices a b r, kept.Nodup ∧ kept.toFinset = needed := by
  have habr := hp.nodup_iff.mp hn
  have hbase : ws.toFinset = insert a (insert b r.toFinset) := by
    ext v; simp [hp.mem_iff]
  have henne : ∀ v, v ∈ r ↔ v ∈ needed ∧ v ≠ a ∧ v ≠ b := by
    intro v
    have he : (v ∈ insert a (insert b r.toFinset)) ↔ v ∈ insert a (insert b needed) := by
      rw [← hbase, ← hs]
    simp only [Finset.mem_insert, List.mem_toFinset] at he
    simp only [List.nodup_cons, List.mem_cons, not_or] at habr
    grind
  by_cases ha : a ∈ needed <;> by_cases hb : b ∈ needed
  · refine ⟨a :: b :: r, by simp [keepChoices], habr, ?_⟩
    ext v; simp [henne]; grind
  · refine ⟨a :: r, by simp [keepChoices], ?_, ?_⟩
    · simp_all [List.nodup_cons]
    · ext v; simp [henne]; grind
  · refine ⟨b :: r, by simp [keepChoices], (List.nodup_cons.mp habr).2, ?_⟩
    ext v; simp [henne]; grind
  · refine ⟨r, by simp [keepChoices], (List.nodup_cons.mp (List.nodup_cons.mp habr).2).2, ?_⟩
    ext v; simp [henne]; grind

theorem singleton_list {goal : W60} {ws : List W60} (hn : ws.Nodup) (hs : ws.toFinset = {goal}) :
    ws = [goal] := by
  have hc := List.toFinset_card_of_nodup hn
  rw [hs] at hc
  cases ws with
  | nil => simp at hc
  | cons w ws =>
    cases ws with
    | nil => simpa using hs
    | cons => simp at hc

def dispatchOp (extra : ℕ) (next : ℕ → List W60 → Bool) (a b w : W60) (r : List W60) : Bool :=
  let v := sep60 w ||| cuts60 r
  ((v == -1) && next extra (w :: r)) ||
  ((extra != 0) && (((v ||| sep60 a == -1) && next (extra - 1) (w :: a :: r)) ||
                     ((v ||| sep60 b == -1) && next (extra - 1) (w :: b :: r)))) ||
  ((extra ≥ 2) && (v ||| sep60 a ||| sep60 b == -1) && next (extra - 2) (w :: a :: b :: r))

def dispatch (extra : ℕ) (next : ℕ → List W60 → Bool) (a b : W60) (r : List W60) : Bool :=
  (ops a b).any fun w => dispatchOp extra next a b w r

theorem dispatch_of_ops {extra : ℕ} {next : ℕ → List W60 → Bool} {a b : W60} {r : List W60}
    (h0 : dispatchOp extra next a b (a &&& b) r = false)
    (h1 : dispatchOp extra next a b (a ||| b) r = false)
    (h2 : dispatchOp extra next a b (a &&& ~~~b) r = false)
    (h3 : dispatchOp extra next a b (b &&& ~~~a) r = false) :
    dispatch extra next a b r = false := by
  simp [dispatch, ops, h0, h1, h2, h3]

def optimized : ℕ → ℕ → List W60 → Bool
  | 0, _, ws => (ws == [goal60] || ws == [~~~goal60])
  | k + 1, extra, ws => (ws == [goal60] || ws == [~~~goal60]) ||
    (pairs ws).any (fun (a, b, r) => dispatch extra (optimized k) a b r)

theorem dispatch_complete {k extra : ℕ} {a b z : W60} {r kept : List W60}
    (next : ℕ → List W60 → Bool)
    (hz : z ∈ basicOps a b) (hk : kept ∈ keepChoices a b r)
    (he : extra + r.length = k) (hn : kept.length ≤ k)
    (hc : cuts60 (z :: kept) = -1) (ht : next (k - kept.length) (z :: kept) = true) :
    dispatch extra next a b r = true := by
  apply List.any_eq_true.mpr
  refine ⟨z, List.mem_toFinset.mp hz, ?_⟩
  simp [keepChoices] at hk
  rcases hk with rfl | rfl | rfl | rfl <;>
    simp only [dispatchOp, cuts60, List.foldr_cons] at hc ⊢ <;>
    (try simp only [List.length_cons] at *) <;>
    simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq, bne_iff_ne]
  · left; left; exact ⟨hc, by convert ht using 2; omega⟩
  · left; right; exact ⟨by omega, .inl ⟨by convert hc using 1; ac_rfl, by convert ht using 2; omega⟩⟩
  · left; right; exact ⟨by omega, .inr ⟨by convert hc using 1; ac_rfl, by convert ht using 2; omega⟩⟩
  · right; exact ⟨⟨by omega, by convert hc using 1; ac_rfl⟩, by convert ht using 2; omega⟩

theorem optimized_complete {g : W60} (hg : g = goal60 ∨ g = ~~~goal60) (n : ℕ) (ws : List W60)
    (extra : ℕ) (hn : ws.Nodup) (room : extra + ws.length = n + 1)
    (h : live basicOps g n ws.toFinset) : optimized n extra ws = true := by
  induction n generalizing ws extra with
  | zero => rcases hg with rfl | rfl <;> simp [optimized, singleton_list hn h]
  | succ k ih =>
    rcases first_live h with done | ⟨a, ha, b, hb, hab, z, hz, hout, needed, hs, tail⟩
    · rcases hg with rfl | rfl <;> simp [optimized, singleton_list hn done]
    · obtain ⟨r, hm, hp⟩ := pick_two (List.mem_toFinset.mp ha) (List.mem_toFinset.mp hb) hab
      have go {a b : W60} (perm : ws.Perm (a :: b :: r))
          (hset : ws.toFinset = insert a (insert b needed)) (hop : z ∈ basicOps a b) :
          dispatch extra (optimized k) a b r = true := by
        obtain ⟨kept, hk, hnk, hfin⟩ := recover_kept perm hn hset
        have hznew : z ∉ kept := by
          intro hu
          apply hout
          rw [hset]
          exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (hfin ▸ (List.mem_toFinset.mpr hu)))
        have hnd : (z :: kept).Nodup := List.nodup_cons.mpr ⟨hznew, hnk⟩
        have hl : live basicOps g k (z :: kept).toFinset := by simpa [hfin] using tail
        have hc := live_card hl
        rw [List.toFinset_card_of_nodup hnd, List.length_cons] at hc
        have len := perm.length_eq
        simp only [List.length_cons] at len
        apply dispatch_complete (k := k) (extra := extra) (optimized k) hop hk (by omega)
          (by omega) (cuts60_full hg hl)
        apply ih _ _ hnd _ hl
        simp; omega
      simp only [optimized, Bool.or_eq_true, List.any_eq_true]
      right
      rcases hm with direct | swap
      · exact ⟨(a, b, r), direct, go hp hs hz⟩
      · exact ⟨(b, a, r), swap,
          go (hp.trans (.swap _ _ _)) (by rw [hs, Finset.insert_comm]) (ops_swap a b ▸ hz)⟩

def search60 (n : ℕ) (inputs : List W60) : Bool :=
  inputs.sublists.any fun ws =>
    decide (ws.length ≤ n + 1) && (cuts60 ws == -1) && optimized n (n + 1 - ws.length) ws

theorem search60_complete {g : W60} (hg : g = goal60 ∨ g = ~~~goal60) (n : ℕ) (inputs : List W60)
    (hn : inputs.Nodup) (h : build basicOps g n inputs.toFinset) : search60 n inputs = true := by
  classical
  obtain ⟨s, hs, hl⟩ := compress h
  let ws := inputs.filter (· ∈ s)
  have eq : ws.toFinset = s := by
    ext w
    simp only [ws, List.mem_toFinset, List.mem_filter, decide_eq_true_eq, and_iff_right_iff_imp]
    exact fun hw => List.mem_toFinset.mp (hs hw)
  have hnd : ws.Nodup := hn.filter _
  have hl' : live basicOps g n ws.toFinset := eq.symm ▸ hl
  have sz := live_card hl'
  rw [List.toFinset_card_of_nodup hnd] at sz
  exact List.any_eq_true.mpr ⟨ws, List.mem_sublists.mpr (List.filter_sublist ..),
    by simp [sz, cuts60_full hg hl',
      optimized_complete hg n ws _ hnd (by omega : n + 1 - ws.length + ws.length = n + 1) hl']⟩

theorem signed_reject60 {k : ℕ} {ws : List W60} (hn : ws.Nodup) (hf : search60 k ws = false)
    {t : W60} (ht : t = goal60 ∨ t = ~~~goal60) (h : SignedBuild k ws.toFinset t) : False := by
  have nt : goal60 ≠ 0 ∧ goal60 ≠ ~~~0 ∧ ~~~goal60 ≠ 0 ∧ ~~~goal60 ≠ ~~~0 := by decide
  rcases ht with rfl | rfl
  all_goals
    rcases h with h | h | h | h
    · first | exact nt.1 h | exact nt.2.2.1 h
    · first | exact nt.2.1 h | exact nt.2.2.2 h
    · exact Bool.noConfusion (hf.symm.trans (search60_complete (by simp) k ws hn h))
    · exact Bool.noConfusion (hf.symm.trans (search60_complete (by simp) k ws hn h))

def input0 : W60 := 0xffae7fffe2299f0#60

def input1 : W60 := 0x19dfdbf40d7c6cd#60

def input2 : W60 := 0xf777e60cddd381b#60

def input3 : W60 := 0xe6f7b52b2ad650e#60

def input4 : W60 := 0xcc7dc8d23586a34#60

def inputs : List W60 := [input0, input1, input2, input3, input4]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem pair01op0 : dispatchOp 3 (optimized 6) input0 input1 (input0 &&& input1) [input2, input3, input4] = false := by
  decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem pair01op1 : dispatchOp 3 (optimized 6) input0 input1 (input0 ||| input1) [input2, input3, input4] = false := by
  decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem pair01op2 : dispatchOp 3 (optimized 6) input0 input1 (input0 &&& ~~~input1) [input2, input3, input4] = false := by
  decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem pair01op3 : dispatchOp 3 (optimized 6) input0 input1 (input1 &&& ~~~input0) [input2, input3, input4] = false := by
  decide +kernel

theorem pair01 : dispatch 3 (optimized 6) input0 input1 [input2, input3, input4] = false :=
  dispatch_of_ops pair01op0 pair01op1 pair01op2 pair01op3

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem pair02op0 : dispatchOp 3 (optimized 6) input0 input2 (input0 &&& input2) [input1, input3, input4] = false := by
  decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem pair02op1 : dispatchOp 3 (optimized 6) input0 input2 (input0 ||| input2) [input1, input3, input4] = false := by
  decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem pair02op2 : dispatchOp 3 (optimized 6) input0 input2 (input0 &&& ~~~input2) [input1, input3, input4] = false := by
  decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem pair02op3 : dispatchOp 3 (optimized 6) input0 input2 (input2 &&& ~~~input0) [input1, input3, input4] = false := by
  decide +kernel

theorem pair02 : dispatch 3 (optimized 6) input0 input2 [input1, input3, input4] = false :=
  dispatch_of_ops pair02op0 pair02op1 pair02op2 pair02op3

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem pair03op0 : dispatchOp 3 (optimized 6) input0 input3 (input0 &&& input3) [input1, input2, input4] = false := by
  decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem pair03op1 : dispatchOp 3 (optimized 6) input0 input3 (input0 ||| input3) [input1, input2, input4] = false := by
  decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem pair03op2 : dispatchOp 3 (optimized 6) input0 input3 (input0 &&& ~~~input3) [input1, input2, input4] = false := by
  decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem pair03op3 : dispatchOp 3 (optimized 6) input0 input3 (input3 &&& ~~~input0) [input1, input2, input4] = false := by
  decide +kernel

theorem pair03 : dispatch 3 (optimized 6) input0 input3 [input1, input2, input4] = false :=
  dispatch_of_ops pair03op0 pair03op1 pair03op2 pair03op3

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem pair04op0 : dispatchOp 3 (optimized 6) input0 input4 (input0 &&& input4) [input1, input2, input3] = false := by
  decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem pair04op1 : dispatchOp 3 (optimized 6) input0 input4 (input0 ||| input4) [input1, input2, input3] = false := by
  decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem pair04op2 : dispatchOp 3 (optimized 6) input0 input4 (input0 &&& ~~~input4) [input1, input2, input3] = false := by
  decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem pair04op3 : dispatchOp 3 (optimized 6) input0 input4 (input4 &&& ~~~input0) [input1, input2, input3] = false := by
  decide +kernel

theorem pair04 : dispatch 3 (optimized 6) input0 input4 [input1, input2, input3] = false :=
  dispatch_of_ops pair04op0 pair04op1 pair04op2 pair04op3

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem pair12op0 : dispatchOp 3 (optimized 6) input1 input2 (input1 &&& input2) [input0, input3, input4] = false := by
  decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem pair12op1 : dispatchOp 3 (optimized 6) input1 input2 (input1 ||| input2) [input0, input3, input4] = false := by
  decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem pair12op2 : dispatchOp 3 (optimized 6) input1 input2 (input1 &&& ~~~input2) [input0, input3, input4] = false := by
  decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem pair12op3 : dispatchOp 3 (optimized 6) input1 input2 (input2 &&& ~~~input1) [input0, input3, input4] = false := by
  decide +kernel

theorem pair12 : dispatch 3 (optimized 6) input1 input2 [input0, input3, input4] = false :=
  dispatch_of_ops pair12op0 pair12op1 pair12op2 pair12op3

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem pair13op0 : dispatchOp 3 (optimized 6) input1 input3 (input1 &&& input3) [input0, input2, input4] = false := by
  decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem pair13op1 : dispatchOp 3 (optimized 6) input1 input3 (input1 ||| input3) [input0, input2, input4] = false := by
  decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem pair13op2 : dispatchOp 3 (optimized 6) input1 input3 (input1 &&& ~~~input3) [input0, input2, input4] = false := by
  decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem pair13op3 : dispatchOp 3 (optimized 6) input1 input3 (input3 &&& ~~~input1) [input0, input2, input4] = false := by
  decide +kernel

theorem pair13 : dispatch 3 (optimized 6) input1 input3 [input0, input2, input4] = false :=
  dispatch_of_ops pair13op0 pair13op1 pair13op2 pair13op3

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem pair14op0 : dispatchOp 3 (optimized 6) input1 input4 (input1 &&& input4) [input0, input2, input3] = false := by
  decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem pair14op1 : dispatchOp 3 (optimized 6) input1 input4 (input1 ||| input4) [input0, input2, input3] = false := by
  decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem pair14op2 : dispatchOp 3 (optimized 6) input1 input4 (input1 &&& ~~~input4) [input0, input2, input3] = false := by
  decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem pair14op3 : dispatchOp 3 (optimized 6) input1 input4 (input4 &&& ~~~input1) [input0, input2, input3] = false := by
  decide +kernel

theorem pair14 : dispatch 3 (optimized 6) input1 input4 [input0, input2, input3] = false :=
  dispatch_of_ops pair14op0 pair14op1 pair14op2 pair14op3

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem pair23op0 : dispatchOp 3 (optimized 6) input2 input3 (input2 &&& input3) [input0, input1, input4] = false := by
  decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem pair23op1 : dispatchOp 3 (optimized 6) input2 input3 (input2 ||| input3) [input0, input1, input4] = false := by
  decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem pair23op2 : dispatchOp 3 (optimized 6) input2 input3 (input2 &&& ~~~input3) [input0, input1, input4] = false := by
  decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem pair23op3 : dispatchOp 3 (optimized 6) input2 input3 (input3 &&& ~~~input2) [input0, input1, input4] = false := by
  decide +kernel

theorem pair23 : dispatch 3 (optimized 6) input2 input3 [input0, input1, input4] = false :=
  dispatch_of_ops pair23op0 pair23op1 pair23op2 pair23op3

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem pair24op0 : dispatchOp 3 (optimized 6) input2 input4 (input2 &&& input4) [input0, input1, input3] = false := by
  decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem pair24op1 : dispatchOp 3 (optimized 6) input2 input4 (input2 ||| input4) [input0, input1, input3] = false := by
  decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem pair24op2 : dispatchOp 3 (optimized 6) input2 input4 (input2 &&& ~~~input4) [input0, input1, input3] = false := by
  decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem pair24op3 : dispatchOp 3 (optimized 6) input2 input4 (input4 &&& ~~~input2) [input0, input1, input3] = false := by
  decide +kernel

theorem pair24 : dispatch 3 (optimized 6) input2 input4 [input0, input1, input3] = false :=
  dispatch_of_ops pair24op0 pair24op1 pair24op2 pair24op3

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem pair34op0 : dispatchOp 3 (optimized 6) input3 input4 (input3 &&& input4) [input0, input1, input2] = false := by
  decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem pair34op1 : dispatchOp 3 (optimized 6) input3 input4 (input3 ||| input4) [input0, input1, input2] = false := by
  decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem pair34op2 : dispatchOp 3 (optimized 6) input3 input4 (input3 &&& ~~~input4) [input0, input1, input2] = false := by
  decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem pair34op3 : dispatchOp 3 (optimized 6) input3 input4 (input4 &&& ~~~input3) [input0, input1, input2] = false := by
  decide +kernel

theorem pair34 : dispatch 3 (optimized 6) input3 input4 [input0, input1, input2] = false :=
  dispatch_of_ops pair34op0 pair34op1 pair34op2 pair34op3

theorem pairsExact : pairs inputs = [(input0, input1, [input2, input3, input4]), (input0, input2, [input1, input3, input4]), (input0, input3, [input1, input2, input4]), (input0, input4, [input1, input2, input3]), (input1, input2, [input0, input3, input4]), (input1, input3, [input0, input2, input4]), (input1, input4, [input0, input2, input3]), (input2, input3, [input0, input1, input4]), (input2, input4, [input0, input1, input3]), (input3, input4, [input0, input1, input2])] := rfl

theorem fullSublist :
    inputs.sublists.filter (fun ws => decide (ws.length ≤ 8) && (cuts60 ws == -1)) =
      [inputs] := by decide +kernel

set_option maxRecDepth 16000 in
theorem rejects : search60 7 inputs = false := by
  have h : (inputs == [goal60] || inputs == [~~~goal60]) = false := by decide +kernel
  change inputs.sublists.any (fun ws =>
    (decide (ws.length ≤ 8) && (cuts60 ws == -1)) &&
      optimized 7 (8 - ws.length) ws) = false
  rw [← List.any_filter, fullSublist]
  change (optimized 7 3 inputs || false) = false
  rw [Bool.or_false, optimized, h, pairsExact]
  simp only [List.any_cons, List.any_nil, Bool.or_false, pair01, pair02, pair03, pair04, pair12, pair13, pair14, pair23, pair24, pair34]


end Search60

section Compile64

abbrev W64 := BitVec 60

def bit64 (k : Fin 60) (z : W64) : Bool := z[k.val]

def step (w : List Bool) (g : Gate) : List Bool :=
  w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)]

theorem read_bit64 (w : List W64) (i : ℕ) (k : Fin 60) :
    (w.map (bit64 k)).getD i false = bit64 k (w.getD i 0) := by
  by_cases h : i < w.length
  · simp [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_eq_getElem h]
  · simp [List.getD_eq_getElem?_getD, List.getElem?_map,
      List.getElem?_eq_none (Nat.le_of_not_gt h), bit64]

def legal (g : Gate) : Prop :=
  (g.op = .and ∨ g.op = .or ∨ g.op = .not) ∧ g.inputs.length ≤ 2

def action (w : List W64) (g : Gate) : W64 := match g.op with
  | .not => ~~~(g.inputs.head?.map (fun i => w.getD i 0)).getD 0
  | .and => (g.inputs.map fun i => w.getD i 0).foldr (· &&& ·) (~~~0)
  | .or => (g.inputs.map fun i => w.getD i 0).foldr (· ||| ·) 0
  | _ => 0

set_option maxRecDepth 5000 in
theorem action_spec (w : List W64) (g : Gate) (hg : legal g) (k : Fin 60) :
    step (w.map (bit64 k)) g = (w ++ [action w g]).map (bit64 k) := by
  obtain ⟨op, args⟩ := g
  obtain ⟨hop, cap⟩ := hg
  change op = .and ∨ op = .or ∨ op = .not at hop
  change args.length ≤ 2 at cap
  rcases args with _ | ⟨i, _ | ⟨j, _ | ⟨u, tail⟩⟩⟩ <;> simp at cap
  all_goals have bit0 : (0 : W64)[k.val] = false := by change (0#64)[k.val] = false; simp
  all_goals rcases hop with rfl | rfl | rfl <;>
    simp only [step, List.map_cons, List.map_nil, read_bit64, List.map_append] <;>
    simp only [action, GateOp.eval, List.foldr_cons, List.foldr_nil, List.head?_cons, List.head?_nil,
      List.headD_cons, List.headD_nil, Option.map_some, Option.map_none, Option.getD_some, Option.getD_none,
      List.all_cons, List.all_nil, List.any_cons, List.any_nil, List.map_cons, List.map_nil, id_eq,
      Bool.and_true, Bool.or_false, bit64, BitVec.getElem_and, BitVec.getElem_or, BitVec.getElem_not,
      bit0, Bool.not_false]

def isBinary (g : Gate) : Bool := match g.op with
  | .not => false
  | _ => true

def binaryCost (gs : List Gate) : ℕ := (gs.filter isBinary).length

theorem available_read {av : Finset W64} {w : List W64} (hw : ∀ u ∈ w, holds av u) (i : ℕ) :
    holds av (w.getD i 0) := by
  by_cases h : i < w.length
  · exact hw _ (by simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h])
  · rw [List.getD_eq_default _ _ (Nat.le_of_not_gt h)]
    exact .inl rfl

set_option maxRecDepth 5000 in
theorem gate_reach (w : List W64) (av : Finset W64) (hw : ∀ u ∈ w, holds av u)
    (g : Gate) (hg : legal g) :
    if isBinary g then reachable av (action w g) else holds av (action w g) := by
  obtain ⟨op, args⟩ := g
  obtain ⟨hop, cap⟩ := hg
  change op = .and ∨ op = .or ∨ op = .not at hop
  change args.length ≤ 2 at cap
  rcases args with _ | ⟨i, _ | ⟨j, _ | ⟨u, tail⟩⟩⟩ <;> simp at cap
  all_goals rcases hop with rfl | rfl | rfl <;> simp only [isBinary, Bool.false_eq_true, ite_false, ite_true,
    action, List.head?_nil, List.head?_cons, List.map_nil, List.map_cons, List.foldr_nil, List.foldr_cons,
    Option.map_none, Option.map_some, Option.getD_none, Option.getD_some,
    show ∀ x : W64, x ||| (0 : W64) = x from fun x => BitVec.or_zero,
    show ∀ x : W64, x &&& ~~~0 = x from fun x => BitVec.and_allOnes]
  all_goals first
    | exact .inl (.inl rfl)
    | exact .inl (.inr (.inl rfl))
    | exact .inr (.inl rfl)
    | exact .inl (available_read hw _)
    | exact holds_not (available_read hw _)
    | exact and_reach (available_read hw _) (available_read hw _)
    | exact or_reach (available_read hw _) (available_read hw _)

set_option maxRecDepth 4000 in
theorem compile (target : W64) (hnt0 : target ≠ 0) (hnt1 : target ≠ ~~~0)
    (gs : List Gate) (out : ℕ) (hg : ∀ g ∈ gs, legal g)
    (w : List W64) (av : Finset W64) (hw : ∀ u ∈ w, holds av u)
    (he : ∀ k, (gs.foldl step (w.map (bit64 k))).getD out false = bit64 k target) :
    ∃ t, (t = target ∨ t = ~~~target) ∧ build basicOps t (binaryCost gs) av := by
  induction gs generalizing w av with
  | nil =>
    have hv : w.getD out 0 = target := by
      apply BitVec.eq_of_getElem_eq
      intro i hi
      simpa only [List.foldl_nil, read_bit64, bit64] using he ⟨i, hi⟩
    have h := hv ▸ available_read hw out
    rcases h with zero | ones | ⟨t, ht, eq | eq⟩
    · exact False.elim (hnt0 zero)
    · exact False.elim (hnt1 ones)
    · exact ⟨t, .inl eq.symm, ht⟩
    · exact ⟨t, .inr (by simpa only [BitVec.not_not] using congrArg (fun u : W64 => ~~~u) eq.symm), ht⟩
  | cons g gs ih =>
    let z := action w g
    have stepOK := action_spec w g (hg g (by simp))
    have nextEval : ∀ k, (gs.foldl step ((w ++ [z]).map (bit64 k))).getD out false = bit64 k target := by
      intro k; simpa only [List.foldl_cons, stepOK] using he k
    have tail := ih (fun t ht => hg t (by simp [ht])) (w ++ [z])
    have cont (A : Finset W64) (hold : ∀ u ∈ w, holds A u) (new : holds A z) :=
      tail A (by
        intro u hu
        rcases List.mem_append.mp hu with hu | hu
        · exact hold u hu
        · exact (List.mem_singleton.mp hu) ▸ new) nextEval
    have stepClass := gate_reach w av hw g (hg g (by simp))
    cases neg : isBinary g
    · simp only [neg, Bool.false_eq_true, ite_false] at stepClass
      simpa [binaryCost, neg] using cont av hw stepClass
    · simp only [neg, ite_true] at stepClass
      have len : binaryCost (g :: gs) = binaryCost gs + 1 := by simp [binaryCost, neg]
      rw [len]
      rcases stepClass with existing | ⟨a, ha, b, hb, ne, new, op, rep⟩
      · obtain ⟨t, ht, run⟩ := cont av hw existing
        exact ⟨t, ht, Or.inl run⟩
      · obtain ⟨t, ht, run⟩ := cont (insert new av) (fun u hu => holds_insert (hw u hu)) rep
        exact ⟨t, ht, Or.inr ⟨a, ha, b, hb, ne, new, op, run⟩⟩

end Compile64

def minor (x : Fin 5 → Bool) : Bool :=
  Nat.testBit 0xe888a880 (∑ i : Fin 5, if x i then 2 ^ (i : ℕ) else 0)

set_option maxRecDepth 12000 in
theorem sample : ∀ k : Fin 60, minor (fun i => bit64 k (inputs.getD i.val 0)) = bit64 k goal60 := by
  decide +kernel

theorem minorBinaryBound (gs : List Gate) (o : ℕ) (fit : ∀ g ∈ gs, legal g)
    (works : ∀ x, Circuit.eval ⟨gs,o⟩ (List.ofFn x) = minor x) :
    8 ≤ binaryCost gs := by
  by_contra! short
  have init : ∀ w ∈ inputs, holds inputs.toFinset w := fun w mem =>
    .inr (.inr ⟨w, List.mem_toFinset.mpr mem, .inl rfl⟩)
  have eval (k : Fin 60) : (gs.foldl step (inputs.map (bit64 k))).getD o false = bit64 k goal60 := by
    let x (i : Fin 5) := bit64 k (inputs.getD i.val 0)
    have same : List.ofFn x = inputs.map (bit64 k) := by
      apply List.ext_getElem (by simp [inputs])
      intro i hi hj
      have hlt : i < inputs.length := by simpa using hj
      simp only [List.getElem_ofFn, List.getElem_map, x, List.getD_eq_getElem?_getD,
        List.getElem?_eq_getElem hlt, Option.getD_some]
    change Circuit.eval ⟨gs,o⟩ (inputs.map (bit64 k)) = bit64 k goal60
    rw [← same, works]
    exact sample k
  obtain ⟨t,ht,run⟩ := compile goal60 (by decide) (by decide) gs o fit inputs inputs.toFinset init eval
  have extend {a b : ℕ} (h : a ≤ b) (hr : build basicOps t a inputs.toFinset) :
      build basicOps t b inputs.toFinset := by
    induction h with
    | refl => exact hr
    | step _ ih => exact Or.inl ih
  have atSeven := extend (show binaryCost gs ≤ 7 by omega) run
  apply signed_reject60 (ws := inputs) (k := 7) (by decide +kernel) rejects ht
  exact .inr (.inr (.inl atSeven))

end PEqualNP.Outside.L_meta_123146.Signed

namespace PEqualNP.Outside.L_meta_123146.Witness
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

def witness : Circuit := ⟨[⟨.and, [1, 2]⟩, ⟨.or, [0, 5]⟩, ⟨.and, [6, 7]⟩, ⟨.and, [2, 5]⟩, ⟨.or, [3, 8]⟩, ⟨.or, [0, 6]⟩, ⟨.or, [1, 9]⟩, ⟨.and, [4, 12]⟩, ⟨.or, [10, 13]⟩, ⟨.and, [11, 14]⟩], 15⟩
theorem size : witness.size = 10 := rfl
theorem mono : Monotone2 witness := by simp [witness, Monotone2]

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem exactTable : ∀ x : Fin 6 → Bool,
    witness.eval (List.ofFn x) = Nat.testBit (3941132992 * 2 ^ 32 + 3939035776) (∑ i : Fin 6, if x i then 2 ^ (i : ℕ) else 0) := by
  decide +kernel
end PEqualNP.Outside.L_meta_123146.Witness

namespace PEqualNP.Outside.L_meta_123146

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity
open PEqualNP.Outside.L_meta_123146.Pin.BinaryPin PEqualNP.Outside.L_meta_123146.Pin.SevenTrack

def full (x : Fin 6 → Bool) : Bool :=
  Nat.testBit (3941132992 * 2 ^ 32 + 3939035776) (∑ i : Fin 6, if x i then 2 ^ (i : ℕ) else 0)

def mapVars : Fin 6 → Fin 5 := ![2,0,1,0,3,4]

set_option maxRecDepth 12000 in
theorem pinMatches : ∀ x : Fin 5 → Bool,
    full (Function.update (x ∘ mapVars) 3 false) = Signed.minor x := by decide +kernel

theorem binary_eq (gs : List Gate) : Signed.binaryCost gs = bc gs := by
  have count : Signed.binaryCost gs + (gs.filter ntag).length = gs.length := by
    induction gs with
    | nil => rfl
    | cons g gs ih =>
      cases g with
      | mk op args =>
        cases op <;> simp [Signed.binaryCost, Signed.isBinary, List.filter_cons, ntag] at * <;> omega
  unfold bc
  omega

theorem lowerWithNot (C : Circuit)
    (fit : ∀ g ∈ C.gates, (g.op = .and ∨ g.op = .or ∨ g.op = .not) ∧ g.inputs.length ≤ 2)
    (works : ∀ x, C.eval (List.ofFn x) = full x)
    (neg : ∃ g ∈ C.gates, g.op = .not) : 10 ≤ C.size := by
  obtain ⟨D, fitD, evalD, cutD⟩ := project (3 : Fin 6) mapVars full (fun i => decide (i = 0))
    (by decide +kernel) ⟨fun _ => false, fun _ => true, by decide +kernel⟩ C fit works
  have low := Signed.minorBinaryBound D.gates D.output fitD (fun x => (evalD x).trans (pinMatches x))
  rw [binary_eq] at low
  obtain ⟨g, mem, op⟩ := neg
  have pos : 0 < (C.gates.filter ntag).length := List.length_pos_iff.mpr <|
    List.ne_nil_of_mem (List.mem_filter.mpr ⟨mem, by simp [ntag, op]⟩ :
      g ∈ C.gates.filter ntag)
  unfold bc at *
  change 10 ≤ C.gates.length
  omega

end PEqualNP.Outside.L_meta_123146

theorem PEqualNP.Outside.L_meta_123146 : (∀ s : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => Nat.testBit (3941132992 * 2 ^ 32 + 3939035776) (∑ i : Fin 6, if x i then 2 ^ (i : ℕ) else 0)) s → ∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.Monotone2 C ∧ C.size ≤ s ∧ ∀ x : Fin 6 → Bool, C.eval (List.ofFn x) = Nat.testBit (3941132992 * 2 ^ 32 + 3939035776) (∑ i : Fin 6, if x i then 2 ^ (i : ℕ) else 0)) := by
  intro s h
  obtain ⟨C, fit, size, works⟩ := h
  have allowed : ∀ g ∈ C.gates,
      (g.op = .and ∨ g.op = .or ∨ g.op = .not) ∧ g.inputs.length ≤ 2 := by
    intro g mem
    simpa only [Set.mem_insert_iff, Set.mem_singleton_iff] using fit g mem
  by_cases present : ∃ g ∈ C.gates, g.op = .not
  · have low := PEqualNP.Outside.L_meta_123146.lowerWithNot C allowed works present
    exact ⟨PEqualNP.Outside.L_meta_123146.Witness.witness, PEqualNP.Outside.L_meta_123146.Witness.mono,
      PEqualNP.Outside.L_meta_123146.Witness.size.symm ▸ low.trans size, PEqualNP.Outside.L_meta_123146.Witness.exactTable⟩
  · refine ⟨C, ?_, size, works⟩
    intro g mem
    obtain ⟨op,arity⟩ := allowed g mem
    exact ⟨op.elim Or.inl (fun t => t.elim Or.inr (fun hn => (present ⟨g,mem,hn⟩).elim)),arity⟩
