import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_120584


namespace Core122525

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
    (value : Bool) (x : Fin n → Bool) (ess : f (Function.update x v false) ≠ f (Function.update x v true))
    (nc : ∃ y z : Fin m → Bool, f (Function.update (y ∘ pi) v value) ≠ f (Function.update (z ∘ pi) v value))
    (C : Circuit)
    (hops : ∀ g ∈ C.gates, (g.op = .and ∨ g.op = .or ∨ g.op = .not) ∧ g.inputs.length ≤ 2)
    (hev : ∀ x : Fin n → Bool, C.eval (List.ofFn x) = f x) :
    ∃ D : Circuit,
      (∀ g ∈ D.gates, (g.op = .and ∨ g.op = .or ∨ g.op = .not) ∧ g.inputs.length ≤ 2) ∧
      (∀ y : Fin m → Bool, D.eval (List.ofFn y) = f (Function.update (y ∘ pi) v value)) ∧
      D.size + 1 ≤ C.size := by
  let pin := fun y => Function.update (y ∘ pi) v value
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
    exact ⟨value,fun y => (inputs v y).trans (by simp [pin])⟩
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
    · exact Or.inl ⟨value,fun y => (hv y).trans (by simp [h,pin])⟩
    · refine Or.inr ⟨(pi a).val,(pi a).isLt,fun y => ?_⟩
      rw [hv, List.getD_eq_getElem _ _ (by simpa using (pi a).isLt),List.getElem_ofFn]
      exact Function.update_of_ne h _ _
  obtain ⟨D,S,hg,_,_,hc,ht,hs,he⟩ := circuitTagged n m C X hops (by simp [X]) hin recF
    (fun i hi y => run_input _ _ _ (by simpa [X] using hi)) out nconst
  refine ⟨D,hg,fun y => (he y).trans (hev _), ?_⟩

  have keep : S ⊆ (Finset.range C.gates.length).erase j := by
    intro i hi
    refine Finset.mem_erase.mpr ⟨?_, Finset.mem_range.mpr (hs i hi).1⟩
    rintro rfl
    exact (hs i hi).2 hjdrop
  have fewer := Finset.card_le_card keep
  rw [Finset.card_erase_of_mem (Finset.mem_range.mpr hj), Finset.card_range] at fewer
  change D.gates.length + 1 ≤ C.gates.length
  omega

end BinaryPin
end Core122525
namespace Transfer120584
open PEqualNP.CircuitLowerBounds Core122525.BinaryPin Core122525.SevenTrack

def hit (x : Fin 8 → Bool) : Bool :=
  ([(0,3), (1,4), (0,5), (2,5), (2,6), (3,6), (0,7), (2,7), (3,7), (5,7), (6,7)] : List (Fin 8 × Fin 8)).any fun (a,b) => x a && x b


def witness : Circuit := ⟨[⟨.or, [3, 5]⟩, ⟨.or, [8, 7]⟩, ⟨.and, [0, 9]⟩, ⟨.and, [1, 4]⟩, ⟨.or, [5, 6]⟩, ⟨.or, [2, 7]⟩, ⟨.and, [12, 13]⟩, ⟨.or, [2, 3]⟩, ⟨.or, [6, 7]⟩, ⟨.and, [15, 16]⟩, ⟨.or, [10, 11]⟩, ⟨.or, [18, 14]⟩, ⟨.or, [19, 17]⟩], 20⟩

theorem sizeWitness : witness.size = 13 := by decide

theorem basisWitness : ∀ g ∈ witness.gates,
    (g.op = .and ∨ g.op = .or) ∧ g.inputs.length ≤ 2 := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem witnessExact : ∀ x : Fin 8 → Bool,
    witness.eval (List.ofFn x) = decide (∃ i < ([0, 3, 1, 4, 0, 5, 2, 5, 2, 6, 3, 6, 0, 7, 2, 7, 3, 7, 5, 7, 6, 7] : List ℕ).length / 2, (List.ofFn x).getD (([0, 3, 1, 4, 0, 5, 2, 5, 2, 6, 3, 6, 0, 7, 2, 7, 3, 7, 5, 7, 6, 7] : List ℕ).getD (2 * i) 0) false = true ∧ (List.ofFn x).getD (([0, 3, 1, 4, 0, 5, 2, 5, 2, 6, 3, 6, 0, 7, 2, 7, 3, 7, 5, 7, 6, 7] : List ℕ).getD (2 * i + 1) 0) false = true) := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem hitExact : ∀ x : Fin 8 → Bool, hit x = decide (∃ i < ([0, 3, 1, 4, 0, 5, 2, 5, 2, 6, 3, 6, 0, 7, 2, 7, 3, 7, 5, 7, 6, 7] : List ℕ).length / 2, (List.ofFn x).getD (([0, 3, 1, 4, 0, 5, 2, 5, 2, 6, 3, 6, 0, 7, 2, 7, 3, 7, 5, 7, 6, 7] : List ℕ).getD (2 * i) 0) false = true ∧ (List.ofFn x).getD (([0, 3, 1, 4, 0, 5, 2, 5, 2, 6, 3, 6, 0, 7, 2, 7, 3, 7, 5, 7, 6, 7] : List ℕ).getD (2 * i + 1) 0) false = true) := by
  decide +kernel

def map7 : Fin 8 → Fin 7 := ![0,0,1,2,3,4,5,6]
def map6 : Fin 7 → Fin 6 := ![0,1,2,0,3,4,5]

def middle (x : Fin 7 → Bool) : Bool := hit (Function.update (x ∘ map7) 1 true)

def wheel (x : Fin 6 → Bool) : Bool :=
  [(0,2),(0,3),(1,3),(1,4),(2,4),(0,5),(1,5),(2,5),(3,5),(4,5)].any
    (fun (i,j) => x i && x j)

set_option maxRecDepth 16000 in
theorem wheelPins : ∀ x : Fin 6 → Bool, middle (Function.update (x ∘ map6) 3 false) = wheel x := by
  decide +kernel

theorem reduceToWheel (C : Circuit)
    (legal : ∀ g ∈ C.gates, (g.op = .and ∨ g.op = .or ∨ g.op = .not) ∧ g.inputs.length ≤ 2)
    (ok : ∀ x, C.eval (List.ofFn x) = hit x) :
    ∃ D : Circuit, (∀ g ∈ D.gates,
      (g.op = .and ∨ g.op = .or ∨ g.op = .not) ∧ g.inputs.length ≤ 2) ∧
      (∀ x, D.eval (List.ofFn x) = wheel x) ∧ D.size + 2 ≤ C.size := by
  obtain ⟨M, mf, me, mc⟩ := project (1 : Fin 8) map7 hit true (fun i => decide (i = 4))
    (by decide +kernel) ⟨fun _ => false, fun _ => true, by decide +kernel⟩ C legal ok
  obtain ⟨D, df, de, dc⟩ := project (3 : Fin 7) map6 middle false (fun _ => false)
    (by decide +kernel) ⟨fun _ => false, fun _ => true, by decide +kernel⟩ M mf me
  exact ⟨D, df, fun x => (de x).trans (wheelPins x), by omega⟩

end Transfer120584



namespace Core122525.BinaryPin
open PEqualNP.CircuitLowerBounds Core122525.SevenSearch.Elim Core122525.SevenTrack Core122525.SevenDrop

theorem projectBinary {n m : ℕ} (v : Fin n) (pi : Fin n → Fin m) (f : (Fin n → Bool) → Bool)
    (value : Bool) (x : Fin n → Bool) (ess : f (Function.update x v false) ≠ f (Function.update x v true))
    (nc : ∃ y z : Fin m → Bool, f (Function.update (y ∘ pi) v value) ≠ f (Function.update (z ∘ pi) v value))
    (C : Circuit)
    (hops : ∀ g ∈ C.gates, (g.op = .and ∨ g.op = .or ∨ g.op = .not) ∧ g.inputs.length ≤ 2)
    (hev : ∀ x : Fin n → Bool, C.eval (List.ofFn x) = f x) :
    ∃ D : Circuit,
      (∀ g ∈ D.gates, (g.op = .and ∨ g.op = .or ∨ g.op = .not) ∧ g.inputs.length ≤ 2) ∧
      (∀ y : Fin m → Bool, D.eval (List.ofFn y) = f (Function.update (y ∘ pi) v value)) ∧
      bc D.gates + 1 ≤ bc C.gates := by
  let pin := fun y => Function.update (y ∘ pi) v value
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
    exact ⟨value,fun y => (inputs v y).trans (by simp [pin])⟩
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
    · exact Or.inl ⟨value,fun y => (hv y).trans (by simp [h,pin])⟩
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

end Core122525.BinaryPin

namespace Transfer120584
open PEqualNP.CircuitLowerBounds Core122525.BinaryPin Core122525.SevenTrack

theorem reduceToWheelBinary (C : Circuit)
    (legal : ∀ g ∈ C.gates, (g.op = .and ∨ g.op = .or ∨ g.op = .not) ∧ g.inputs.length ≤ 2)
    (ok : ∀ x, C.eval (List.ofFn x) = hit x) :
    ∃ D : Circuit, (∀ g ∈ D.gates,
      (g.op = .and ∨ g.op = .or ∨ g.op = .not) ∧ g.inputs.length ≤ 2) ∧
      (∀ x, D.eval (List.ofFn x) = wheel x) ∧ bc D.gates + 2 ≤ bc C.gates := by
  obtain ⟨M, mf, me, mc⟩ := projectBinary (1 : Fin 8) map7 hit true (fun i => decide (i = 4))
    (by decide +kernel) ⟨fun _ => false, fun _ => true, by decide +kernel⟩ C legal ok
  obtain ⟨D, df, de, dc⟩ := projectBinary (3 : Fin 7) map6 middle false (fun _ => false)
    (by decide +kernel) ⟨fun _ => false, fun _ => true, by decide +kernel⟩ M mf me
  exact ⟨D, df, fun x => (de x).trans (wheelPins x), by omega⟩

def WheelBinaryBound := ∀ D : Circuit,
  (∀ g ∈ D.gates, (g.op = .and ∨ g.op = .or ∨ g.op = .not) ∧ g.inputs.length ≤ 2) →
  (∀ x, D.eval (List.ofFn x) = wheel x) →
  10 ≤ bc D.gates

theorem comparisonFromWheel (lower : WheelBinaryBound) : (∀ (gates : List PEqualNP.CircuitLowerBounds.Gate) (o : ℕ), (∀ g ∈ gates, (g.op = PEqualNP.CircuitLowerBounds.GateOp.and ∨ g.op = PEqualNP.CircuitLowerBounds.GateOp.or ∨ g.op = PEqualNP.CircuitLowerBounds.GateOp.not) ∧ g.inputs.length ≤ 2) → (∀ i j : Fin gates.length, (gates.get i).op = PEqualNP.CircuitLowerBounds.GateOp.not → (gates.get j).op = PEqualNP.CircuitLowerBounds.GateOp.not → i = j) → (∀ x : Fin 8 → Bool, PEqualNP.CircuitLowerBounds.Circuit.eval ⟨gates, o⟩ (List.ofFn x) = decide (∃ i < ([0, 3, 1, 4, 0, 5, 2, 5, 2, 6, 3, 6, 0, 7, 2, 7, 3, 7, 5, 7, 6, 7] : List ℕ).length / 2, (List.ofFn x).getD (([0, 3, 1, 4, 0, 5, 2, 5, 2, 6, 3, 6, 0, 7, 2, 7, 3, 7, 5, 7, 6, 7] : List ℕ).getD (2 * i) 0) false = true ∧ (List.ofFn x).getD (([0, 3, 1, 4, 0, 5, 2, 5, 2, 6, 3, 6, 0, 7, 2, 7, 3, 7, 5, 7, 6, 7] : List ℕ).getD (2 * i + 1) 0) false = true)) → ∃ (gates' : List PEqualNP.CircuitLowerBounds.Gate) (o' : ℕ), (∀ g ∈ gates', (g.op = PEqualNP.CircuitLowerBounds.GateOp.and ∨ g.op = PEqualNP.CircuitLowerBounds.GateOp.or) ∧ g.inputs.length ≤ 2) ∧ gates'.length ≤ gates.length ∧ ∀ x : Fin 8 → Bool, PEqualNP.CircuitLowerBounds.Circuit.eval ⟨gates', o'⟩ (List.ofFn x) = decide (∃ i < ([0, 3, 1, 4, 0, 5, 2, 5, 2, 6, 3, 6, 0, 7, 2, 7, 3, 7, 5, 7, 6, 7] : List ℕ).length / 2, (List.ofFn x).getD (([0, 3, 1, 4, 0, 5, 2, 5, 2, 6, 3, 6, 0, 7, 2, 7, 3, 7, 5, 7, 6, 7] : List ℕ).getD (2 * i) 0) false = true ∧ (List.ofFn x).getD (([0, 3, 1, 4, 0, 5, 2, 5, 2, 6, 3, 6, 0, 7, 2, 7, 3, 7, 5, 7, 6, 7] : List ℕ).getD (2 * i + 1) 0) false = true)) := by
  intro gates o legal _oneNot computes
  by_cases present : ∃ g ∈ gates, g.op = .not
  · obtain ⟨D, df, de, dc⟩ := reduceToWheelBinary ⟨gates,o⟩ legal
      (fun x => (computes x).trans (hitExact x).symm)
    have low := lower D df de
    obtain ⟨g, hg, operator⟩ := present
    have pos : 0 < (gates.filter ntag).length := List.length_pos_iff.mpr <|
      List.ne_nil_of_mem (List.mem_filter.mpr ⟨hg, by simp [ntag, operator]⟩ :
        g ∈ gates.filter ntag)
    have len : witness.gates.length = 13 := sizeWitness
    change bc D.gates + 2 ≤ bc gates at dc
    unfold bc at dc low
    exact ⟨witness.gates, witness.output, basisWitness, by rw [len]; omega, witnessExact⟩
  · refine ⟨gates,o,?_,le_rfl,computes⟩
    intro g hg
    obtain ⟨ops, arity⟩ := legal g hg
    refine ⟨?_, arity⟩
    rcases ops with h | h | h
    · exact .inl h
    · exact .inr h
    · exact (present ⟨g,hg,h⟩).elim

end Transfer120584


namespace WheelSearch120584
def build {α : Type*} [DecidableEq α] (ops : α → α → Finset α) (goal : α) :
    ℕ → Finset α → Prop
  | 0, s => goal ∈ s
  | k+1, s => build ops goal k s ∨ ∃ a ∈ s, ∃ b ∈ s, a ≠ b ∧
      ∃ z ∈ ops a b, build ops goal k (insert z s)

def live {α : Type*} [DecidableEq α] (ops : α → α → Finset α) (goal : α) :
    ℕ → Finset α → Prop
  | 0, s => s = {goal}
  | k+1, s => live ops goal k s ∨ ∃ a ∈ s, ∃ b ∈ s, a ≠ b ∧
      ∃ z ∈ ops a b, z ∉ s ∧ ∃ rest, s = insert a (insert b rest) ∧
        live ops goal k (insert z rest)

set_option maxRecDepth 100000 in
theorem build_subset {α : Type*} [DecidableEq α] {ops : α → α → Finset α} {g : α}
    {k : ℕ} {s t : Finset α} (h : build ops g k s) (sub : s ⊆ t) : build ops g k t := by
  induction k generalizing s t with
  | zero => exact sub h
  | succ k ih =>
    rcases h with h | ⟨a, ha, b, hb, hab, z, hz, tail⟩
    · exact Or.inl (ih h sub)
    · exact Or.inr ⟨a, sub ha, b, sub hb, hab, z, hz, ih tail (Finset.insert_subset_insert _ sub)⟩

variable {α : Type*} [DecidableEq α]

set_option maxRecDepth 100000 in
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

set_option maxRecDepth 100000 in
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

set_option maxRecDepth 100000 in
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

set_option maxRecDepth 100000 in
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

end WheelSearch120584

namespace WheelSearch120584.Cycle
def singles {α : Type} : List α → List (α × List α)
  | [] => []
  | a :: rest => (a, rest) :: (singles rest).map (fun (b, bs) => (b, a :: bs))

def pairs {α : Type} : List α → List (α × α × List α)
  | [] => []
  | a :: rest => (singles rest).map (fun (b, bs) => (a, b, bs)) ++
      (pairs rest).map (fun (b, c, bs) => (b, c, a :: bs))

set_option maxRecDepth 100000 in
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

set_option maxRecDepth 100000 in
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

end WheelSearch120584.Cycle


namespace FastWheelBasis120584
open WheelSearch120584

open WheelSearch120584.Cycle

abbrev W := BitVec 64

def goal : W := 0x000000010103115f

def inputs : List W :=
  [0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,
   0xff00ff00ff00ff00,0xffff0000ffff0000,0xffffffff00000000]

def ops (a b : W) : List W := [a &&& b, a ||| b, a &&& ~~~b, b &&& ~~~a]
abbrev basicOps (a b : W) : Finset W := (ops a b).toFinset

def negativeRows : List (Fin 64) := [0, 1, 2, 3, 4, 6, 8, 12, 16, 17, 24, 32]

def scan (stock : List W) (j : Fin 64) : W :=
  stock.foldr (fun w rest => (if w[j.val] then ~~~w else w) ||| rest) 0

def cuts (stock : List W) : Bool :=
  negativeRows.all fun j => (scan stock j &&& ~~~goal) == ~~~goal

def Differs (j i : Fin 64) (w : W) : Prop := w[j.val] ≠ w[i.val]

theorem negativesCorrect : negativeRows.all (fun j => !(~~~goal)[j.val]) = true := by
  decide +kernel

theorem scanSpec (stock : List W) (j i : Fin 64) :
    (scan stock j)[i.val] = true ↔ ∃ w ∈ stock, Differs j i w := by
  induction stock with
  | nil => simp [scan]
  | cons a s ih =>
    cases h : a[j.val] <;> cases h' : a[i.val] <;>
      simp_all [scan, Differs, BitVec.getElem_or, BitVec.getElem_not, List.mem_cons]

theorem stepsSeparate (i j : Fin 64) (a b z : W) (hz : z ∈ basicOps a b) :
    Differs i j z → Differs i j a ∨ Differs i j b := by
  intro changed
  by_contra! same
  rcases same with ⟨ha,hb⟩
  simp only [Differs, not_not] at ha hb
  simp only [basicOps, ops, List.mem_toFinset, List.mem_cons,List.not_mem_nil,or_false] at hz
  rcases hz with rfl|rfl|rfl|rfl <;>
    apply changed <;> simp [Differs, BitVec.getElem_and, BitVec.getElem_or,
      BitVec.getElem_not, ha, hb]

theorem cuts_full {g : W} (hg : g = goal ∨ g = ~~~goal) {k : ℕ} {ws : List W}
    (h : live basicOps g k ws.toFinset) : cuts ws = true := by
  apply List.all_eq_true.mpr
  intro j hj
  apply beq_iff_eq.mpr
  apply BitVec.eq_of_getElem_eq
  intro i hi
  let a : Fin 64 := ⟨i,hi⟩
  have zero : (~~~goal)[j.val] = false := by
    have q := List.all_eq_true.mp negativesCorrect j hj
    have ng : !(~~~goal)[j.val] = true := q
    simpa using ng
  by_cases positive : (~~~goal)[i] = true
  · have separates : Differs j a g := by
      rcases hg with rfl | rfl
      · simp only [BitVec.getElem_not] at zero positive
        intro eq
        change goal[j.val] = goal[i] at eq
        have notEq := congrArg (fun b : Bool => !b) eq
        rw [zero, positive] at notEq
        contradiction
      · simpa [Differs, a, zero, positive]
    obtain ⟨w, hw, dw⟩ := live_separates _ separates (stepsSeparate j a) h
    have bit : (scan ws j)[i] = true := (scanSpec ws j a).mpr
      ⟨w, List.mem_toFinset.mp hw, dw⟩
    simp [BitVec.getElem_and, positive, bit]
  · have off : (~~~goal)[i] = false := Bool.eq_false_of_not_eq_true positive
    simp [BitVec.getElem_and, off]


set_option maxRecDepth 100000 in
theorem ops_swap (a b : W) : basicOps a b = basicOps b a := by
  ext z
  simp only [basicOps, ops, List.mem_toFinset, List.mem_cons, List.not_mem_nil, or_false]
  rw [BitVec.and_comm a b, BitVec.or_comm a b]
  tauto

def keepChoices (a b : W) (r : List W) : List (List W) := [r, a :: r, b :: r, a :: b :: r]

set_option maxRecDepth 100000 in
theorem recover_kept {ws r : List W} {a b : W} {needed : Finset W}
    (hp : ws.Perm (a :: b :: r)) (hn : ws.Nodup)
    (hs : ws.toFinset = insert a (insert b needed)) :
    ∃ kept ∈ keepChoices a b r, kept.Nodup ∧ kept.toFinset = needed := by
  have habr := hp.nodup_iff.mp hn
  have hbase : ws.toFinset = insert a (insert b r.toFinset) := by
    ext v
    simp [hp.mem_iff]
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

set_option maxRecDepth 100000 in
theorem singleton_list {goal : W} {ws : List W} (hn : ws.Nodup) (hs : ws.toFinset = {goal}) : ws = [goal] := by
  have hc := List.toFinset_card_of_nodup hn
  rw [hs] at hc
  cases ws with
  | nil => simp at hc
  | cons w ws =>
    cases ws with
    | nil => simpa using hs
    | cons => simp at hc

end FastWheelBasis120584

namespace BucketWheel120584
open WheelSearch120584 WheelSearch120584.Cycle FastWheelBasis120584
def place (x : W) : List W → List W
  | [] => [x]
  | y :: ys => if x ≤ y then x :: y :: ys else y :: place x ys

def sortedStock : List W → List W
  | [] => []
  | x :: xs => place x (sortedStock xs)

def chooseStocks (remaining : Nat) (stock : List W) : List (List W) :=
  (pairs stock).flatMap fun (a,b,rest) =>
    (ops a b).flatMap fun z =>
      if z ∈ stock then [] else
        (keepChoices a b rest).filterMap fun kept =>
          if kept.length ≤ remaining ∧ cuts (z :: kept) = true ∧ (z :: kept).Nodup then
            some (z :: kept)
          else none

def candidates (k : Nat) (roots : List W) : List (List W) :=
  roots.sublists.filter (fun ws => decide (ws.length ≤ k + 1) && cuts ws && decide ws.Nodup)


end BucketWheel120584

namespace BucketWheel120584
open WheelSearch120584 WheelSearch120584.Cycle FastWheelBasis120584
def Refutes (k : Nat) (stock : List W) : Prop :=
  ∀ g : W, g = goal ∨ g = ~~~goal → ¬ live basicOps g k stock.toFinset

theorem placePerm (x : W) (ws : List W) : (place x ws).Perm (x :: ws) := by
  induction ws with
  | nil => simp [place]
  | cons a rest ih =>
    unfold place
    split
    · exact .refl _
    · exact (ih.cons a).trans (.swap _ _ _)

theorem sortPerm (ws : List W) : (sortedStock ws).Perm ws := by
  induction ws with
  | nil => exact .refl _
  | cons a rest ih => exact (placePerm a _).trans (ih.cons a)

theorem sortSet (stock : List W) : (sortedStock stock).toFinset = stock.toFinset := by
  ext w
  simp only [List.mem_toFinset]
  exact (sortPerm stock).mem_iff

theorem nextExists {k : Nat} {stock : List W} {g : W} (nd : stock.Nodup)
    (hg : g = goal ∨ g = ~~~goal) (hl : live basicOps g (k+1) stock.toFinset) :
    stock = [g] ∨ ∃ child ∈ chooseStocks k stock, live basicOps g k child.toFinset := by
  rcases first_live hl with done | ⟨a,ha,b,hb,ne,z,hz,new,needed,hs,tail⟩
  · exact .inl (singleton_list nd done)
  · obtain ⟨rest, hm, perm⟩ := pick_two (List.mem_toFinset.mp ha) (List.mem_toFinset.mp hb) ne
    have witness {a b : W} (hp : stock.Perm (a :: b :: rest))
        (shape : stock.toFinset = insert a (insert b needed))
        (op : z ∈ basicOps a b) (inPairs : (a,b,rest) ∈ pairs stock) :
        ∃ child ∈ chooseStocks k stock, live basicOps g k child.toFinset := by
      obtain ⟨kept, legal, kd, kset⟩ := recover_kept hp nd shape
      have fresh : z ∉ kept := by
        intro bad
        apply new
        rw [shape]
        apply Finset.mem_insert_of_mem
        apply Finset.mem_insert_of_mem
        rw [← kset]
        exact List.mem_toFinset.mpr bad
      have dn := List.nodup_cons.mpr ⟨fresh, kd⟩
      have repaired : live basicOps g k (z :: kept).toFinset := by simpa [kset] using tail
      have room := live_card repaired
      rw [List.toFinset_card_of_nodup dn, List.length_cons] at room
      have enough : kept.length ≤ k := by omega
      refine ⟨z :: kept, ?_, repaired⟩
      simp only [chooseStocks, List.mem_flatMap]
      refine ⟨(a,b,rest), inPairs, z, List.mem_toFinset.mp op, ?_⟩
      rw [if_neg (fun zz => new (List.mem_toFinset.mpr zz))]
      exact List.mem_filterMap.mpr ⟨kept,legal,by simp [enough, cuts_full hg repaired, dn]⟩
    rcases hm with hm | hm
    · exact .inr (witness perm hs hz hm)
    · exact .inr (witness (perm.trans (.swap _ _ _)) (by rw [hs, Finset.insert_comm])
        (ops_swap a b ▸ hz) hm)


end BucketWheel120584


namespace WheelSymmetry120584
open WheelSearch120584 FastWheelBasis120584 BucketWheel120584

def inverseRows : Array (Array (Fin 64)) := #[
  #[0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,30,31,32,33,34,35,36,37,38,39,40,41,42,43,44,45,46,47,48,49,50,51,52,53,54,55,56,57,58,59,60,61,62,63],
  #[0,8,16,24,1,9,17,25,2,10,18,26,3,11,19,27,4,12,20,28,5,13,21,29,6,14,22,30,7,15,23,31,32,40,48,56,33,41,49,57,34,42,50,58,35,43,51,59,36,44,52,60,37,45,53,61,38,46,54,62,39,47,55,63],
  #[0,2,4,6,8,10,12,14,16,18,20,22,24,26,28,30,1,3,5,7,9,11,13,15,17,19,21,23,25,27,29,31,32,34,36,38,40,42,44,46,48,50,52,54,56,58,60,62,33,35,37,39,41,43,45,47,49,51,53,55,57,59,61,63],
  #[0,16,1,17,2,18,3,19,4,20,5,21,6,22,7,23,8,24,9,25,10,26,11,27,12,28,13,29,14,30,15,31,32,48,33,49,34,50,35,51,36,52,37,53,38,54,39,55,40,56,41,57,42,58,43,59,44,60,45,61,46,62,47,63],
  #[0,4,8,12,16,20,24,28,1,5,9,13,17,21,25,29,2,6,10,14,18,22,26,30,3,7,11,15,19,23,27,31,32,36,40,44,48,52,56,60,33,37,41,45,49,53,57,61,34,38,42,46,50,54,58,62,35,39,43,47,51,55,59,63],
  #[0,1,16,17,8,9,24,25,4,5,20,21,12,13,28,29,2,3,18,19,10,11,26,27,6,7,22,23,14,15,30,31,32,33,48,49,40,41,56,57,36,37,52,53,44,45,60,61,34,35,50,51,42,43,58,59,38,39,54,55,46,47,62,63],
  #[0,4,2,6,1,5,3,7,16,20,18,22,17,21,19,23,8,12,10,14,9,13,11,15,24,28,26,30,25,29,27,31,32,36,34,38,33,37,35,39,48,52,50,54,49,53,51,55,40,44,42,46,41,45,43,47,56,60,58,62,57,61,59,63],
  #[0,16,8,24,4,20,12,28,2,18,10,26,6,22,14,30,1,17,9,25,5,21,13,29,3,19,11,27,7,23,15,31,32,48,40,56,36,52,44,60,34,50,42,58,38,54,46,62,33,49,41,57,37,53,45,61,35,51,43,59,39,55,47,63],
  #[0,2,1,3,16,18,17,19,8,10,9,11,24,26,25,27,4,6,5,7,20,22,21,23,12,14,13,15,28,30,29,31,32,34,33,35,48,50,49,51,40,42,41,43,56,58,57,59,36,38,37,39,52,54,53,55,44,46,45,47,60,62,61,63],
  #[0,8,4,12,2,10,6,14,1,9,5,13,3,11,7,15,16,24,20,28,18,26,22,30,17,25,21,29,19,27,23,31,32,40,36,44,34,42,38,46,33,41,37,45,35,43,39,47,48,56,52,60,50,58,54,62,49,57,53,61,51,59,55,63]
]

def source (g : Fin 10) (i : Fin 64) : Fin 64 :=
  ((inverseRows[g.val]?).getD #[])[i.val]?.getD 0

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem sourceSurj : ∀ (g : Fin 10) (j : Fin 64), ∃ i : Fin 64, source g i = j := by
  decide +kernel

def rename (g : Fin 10) (w : W) : W :=
  (BitVec.ofBoolListLE (List.ofFn (fun i : Fin 64 => w[(source g i).val]))).cast List.length_ofFn

theorem renameBit (g : Fin 10) (w : W) (i : Fin 64) :
    (rename g w)[i.val] = w[(source g i).val] := by
  rw [← BitVec.getLsbD_eq_getElem i.isLt]
  simp only [rename, BitVec.getLsbD_cast, BitVec.getLsbD_ofBoolListLE,
    List.getD_eq_getElem?_getD, List.getElem?_ofFn]
  simp [i.isLt]

theorem renameInj (g : Fin 10) : Function.Injective (rename g) := by
  intro a b eq
  apply BitVec.eq_of_getElem_eq
  intro j hj
  obtain ⟨i,hi⟩ := sourceSurj g ⟨j,hj⟩
  have bits := congrArg (fun w : W => w[i.val]) eq
  simpa [renameBit,hi] using bits

theorem renameAnd (g : Fin 10) (a b : W) :
    rename g (a &&& b) = rename g a &&& rename g b := by
  apply BitVec.eq_of_getElem_eq
  intro i hi
  simpa only [BitVec.getElem_and, renameBit g a ⟨i,hi⟩, renameBit g b ⟨i,hi⟩] using
    renameBit g (a &&& b) ⟨i,hi⟩

theorem renameOr (g : Fin 10) (a b : W) :
    rename g (a ||| b) = rename g a ||| rename g b := by
  apply BitVec.eq_of_getElem_eq
  intro i hi
  simpa only [BitVec.getElem_or, renameBit g a ⟨i,hi⟩, renameBit g b ⟨i,hi⟩] using
    renameBit g (a ||| b) ⟨i,hi⟩

theorem renameNot (g : Fin 10) (a : W) :
    rename g (~~~a) = ~~~rename g a := by
  apply BitVec.eq_of_getElem_eq
  intro i hi
  simpa only [BitVec.getElem_not, renameBit g a ⟨i,hi⟩] using renameBit g (~~~a) ⟨i,hi⟩

theorem renameGoal : ∀ g : Fin 10, rename g goal = goal := by
  decide +kernel

theorem renameStep (g : Fin 10) {a b z : W} (hz : z ∈ basicOps a b) :
    rename g z ∈ basicOps (rename g a) (rename g b) := by
  simp only [basicOps, ops, List.mem_toFinset, List.mem_cons, List.not_mem_nil, or_false] at hz ⊢
  rcases hz with rfl | rfl | rfl | rfl <;> simp [renameAnd, renameOr, renameNot]

theorem renameLive (g : Fin 10) {target : W} {k : ℕ} {stock : Finset W}
    (h : live basicOps target k stock) :
    live basicOps (rename g target) k (stock.image (rename g)) := by
  induction k generalizing stock with
  | zero =>
    change stock = {target} at h
    change stock.image (rename g) = {rename g target}
    simpa [h]
  | succ k ih =>
    rcases h with h | ⟨a, ha, b, hb, ne, z, moved, fresh, rest, shape, stays⟩
    · exact .inl (ih h)
    · have branch : live basicOps (rename g target) k
          (insert (rename g z) (rest.image (rename g))) := by simpa using ih stays
      right
      refine ⟨rename g a, Finset.mem_image.mpr ⟨a,ha,rfl⟩, rename g b,
        Finset.mem_image.mpr ⟨b,hb,rfl⟩, fun h => ne (renameInj g h),
        rename g z, renameStep g moved, ?_, rest.image (rename g), ?_, branch⟩
      · intro p
        obtain ⟨w, hw, eq⟩ := Finset.mem_image.mp p
        exact fresh ((renameInj g eq) ▸ hw)
      · rw [shape, Finset.image_insert, Finset.image_insert]

theorem renameStockSet (g : Fin 10) (stock : List W) :
    (sortedStock (stock.map (rename g))).toFinset = stock.toFinset.image (rename g) := by
  rw [sortSet]
  ext x
  simp [List.mem_map]

theorem transport (k : Nat) (g : Fin 10) (stock : List W)
    (forbidden : Refutes k (sortedStock (stock.map (rename g)))) : Refutes k stock := by
  intro target polarity run
  have polarity' : rename g target = goal ∨ rename g target = ~~~goal := by
    rcases polarity with rfl | rfl
    · exact .inl (renameGoal g)
    · exact .inr (by rw [renameNot, renameGoal])
  have h := renameLive g run
  rw [← renameStockSet] at h
  exact forbidden _ polarity' h

end WheelSymmetry120584



namespace WheelSymmetry120584
open FastWheelBasis120584

abbrev Shift := Bool × Nat × W

def axisMasks : Array (List Shift) := #[
  [(false, 1, 0x4444444444444444), (true, 0, 0x9999999999999999), (true, 1, 0x2222222222222222)],
  [(false, 3, 0x5050505050505050), (true, 0, 0xa5a5a5a5a5a5a5a5), (true, 3, 0xa0a0a0a0a0a0a0a)],
  [(false, 7, 0x5500550055005500), (true, 0, 0xaa55aa55aa55aa55), (true, 7, 0xaa00aa00aa00aa)],
  [(false, 15, 0x5555000055550000), (true, 0, 0xaaaa5555aaaa5555), (true, 15, 0xaaaa0000aaaa)],
  [(false, 2, 0x3030303030303030), (true, 0, 0xc3c3c3c3c3c3c3c3), (true, 2, 0xc0c0c0c0c0c0c0c)],
  [(false, 6, 0x3300330033003300), (true, 0, 0xcc33cc33cc33cc33), (true, 6, 0xcc00cc00cc00cc)],
  [(false, 14, 0x3333000033330000), (true, 0, 0xcccc3333cccc3333), (true, 14, 0xcccc0000cccc)],
  [(false, 4, 0xf000f000f000f00), (true, 0, 0xf00ff00ff00ff00f), (true, 4, 0xf000f000f000f0)],
  [(false, 12, 0xf0f00000f0f0000), (true, 0, 0xf0f00f0ff0f00f0f), (true, 12, 0xf0f00000f0f0)],
  [(false, 8, 0xff000000ff0000), (true, 0, 0xff0000ffff0000ff), (true, 8, 0xff000000ff00)]
]

def destinationBit (p : Shift) (i : ℕ) : Option ℕ :=
  if p.1 then
    if p.2.1 ≤ i && p.2.2.getLsbD (i-p.2.1) then some (i-p.2.1) else none
  else
    if p.2.2.getLsbD (i+p.2.1) then some (i+p.2.1) else none

def shifted (p : Shift) (w : W) : W :=
  if p.1 then (w &&& p.2.2) <<< p.2.1 else (w &&& p.2.2) >>> p.2.1

theorem shiftedBit (p : Shift) (w : W) (i : Fin 64) :
    (shifted p w).getLsbD i.val = (destinationBit p i.val).elim false w.getLsbD := by
  rcases p with ⟨left,d,mask⟩
  cases left
  · simp only [shifted, destinationBit, Bool.false_eq_true, if_false,
      BitVec.getLsbD_ushiftRight, BitVec.getLsbD_and]
    rw [Nat.add_comm d i.val]
    cases h : mask.getLsbD (i.val+d) <;> simp [h]
  · have hi := i.isLt
    by_cases h : d ≤ i.val
    · simp only [shifted, destinationBit, if_true, BitVec.getLsbD_shiftLeft, BitVec.getLsbD_and,
        decide_true, Bool.true_and, hi, h, Bool.not_false, show ¬ i.val < d by omega]
      cases m : mask.getLsbD (i.val-d) <;> simp [m,h,hi]
    · have hd : i.val < d := by omega
      simp [shifted, destinationBit, hd, h]

def combineShifts (ts : List Shift) (w : W) : W :=
  ts.foldr (fun t other => shifted t w ||| other) 0

theorem combineBits (ts : List Shift) (w : W) (i : Fin 64) :
    (combineShifts ts w).getLsbD i.val =
      ((ts.filterMap fun t => destinationBit t i.val).any w.getLsbD) := by
  induction ts with
  | nil => simp [combineShifts]
  | cons a b ih =>
    simp only [combineShifts, List.foldr_cons, BitVec.getLsbD_or, shiftedBit, List.filterMap_cons]
    unfold combineShifts at ih
    rw [ih]
    cases h : destinationBit a i.val <;> simp [h]

def programs : Array (List (Fin 10)) := #[[], [0, 2, 4, 6], [0, 4, 7, 9], [0, 1, 2, 3], [0, 1, 5, 8], [6, 7], [1, 9], [3, 5], [0, 8], [2, 4]]


def axisSource (a : Fin 10) (i : Fin 64) : Fin 64 :=
  ⟨((axisMasks[a.val]?.getD []).filterMap fun t => destinationBit t i.val).headD 0 % 64,
    Nat.mod_lt _ (by decide)⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem axisTable : ∀ (a : Fin 10) (i : Fin 64),
    ((axisMasks[a.val]?.getD []).filterMap fun t => destinationBit t i.val)
      = [(axisSource a i).val] := by decide +kernel

def foldSources (moves : List (Fin 10)) (i : Fin 64) : Fin 64 :=
  moves.foldr axisSource i

def foldSwaps (moves : List (Fin 10)) (w : W) : W :=
  moves.foldl (fun w a => combineShifts (axisMasks[a.val]?.getD []) w) w

theorem foldSwapsBit (moves : List (Fin 10)) (w : W) (i : Fin 64) :
    (foldSwaps moves w).getLsbD i.val = w.getLsbD (foldSources moves i).val := by
  induction moves generalizing w with
  | nil => rfl
  | cons a more ih =>
    change (foldSwaps more (combineShifts (axisMasks[a.val]?.getD []) w)).getLsbD i.val = _
    rw [ih, combineBits, axisTable]
    simp [foldSources]

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem programTable : ∀ (g : Fin 10) (i : Fin 64),
    foldSources (programs[g.val]?.getD []) i = source g i := by decide +kernel

def fastRename (g : Fin 10) (w : W) : W :=
  foldSwaps (programs[g.val]?.getD []) w

theorem fastRename_eq (g : Fin 10) (w : W) :
    fastRename g w = rename g w := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  change (foldSwaps (programs[g.val]?.getD []) w).getLsbD i = _
  rw [foldSwapsBit _ _ (⟨i,hi⟩ : Fin 64), programTable]
  rw [BitVec.getLsbD_eq_getElem (source g ⟨i,hi⟩).isLt,
    BitVec.getLsbD_eq_getElem hi, renameBit g w ⟨i,hi⟩]

end WheelSymmetry120584



namespace BucketAdapter120584
open PEqualNP.CircuitLowerBounds WheelSearch120584 FastWheelBasis120584
open Core122525.BinaryPin Core122525.SevenTrack
abbrev V := W

def holds (av : Finset V) (z : V) : Prop :=
  z = 0 ∨ z = ~~~0 ∨ ∃ a ∈ av, z = a ∨ z = ~~~a

set_option maxRecDepth 100000 in
theorem holds_insert {av : Finset V} {z a : V} (h : holds av z) : holds (insert a av) z := by
  rcases h with h|h|⟨u,hu,he⟩
  · exact .inl h
  · exact .inr (.inl h)
  · exact .inr (.inr ⟨u,Finset.mem_insert_of_mem hu,he⟩)

set_option maxRecDepth 100000 in
theorem holds_not {av : Finset V} {z : V} (h : holds av z) : holds av (~~~z) := by
  rcases h with rfl|rfl|⟨a,ha,he⟩
  · exact .inr (.inl rfl)
  · exact .inl BitVec.not_not
  · rcases he with he|he <;> rw [he]
    · exact .inr (.inr ⟨a, ha, .inr rfl⟩)
    · exact .inr (.inr ⟨a, ha, .inl BitVec.not_not⟩)

def reachable (av : Finset V) (z : V) : Prop :=
  holds av z ∨ ∃ a ∈ av, ∃ b ∈ av, a ≠ b ∧ ∃ w ∈ basicOps a b, holds (insert w av) z

set_option maxRecDepth 100000 in
theorem reachable_not {av : Finset V} {z : V} (h : reachable av z) : reachable av (~~~z) := by
  rcases h with h|⟨a,ha,b,hb,ne,w,hop,hw⟩
  · exact .inl (holds_not h)
  · exact .inr ⟨a,ha,b,hb,ne,w,hop,holds_not hw⟩

set_option maxRecDepth 100000 in
theorem and_reach {av : Finset V} {x y : V} (hx : holds av x) (hy : holds av y) :
    reachable av (x &&& y) := by
  have const : holds av (0 : V) := .inl rfl
  have oldx := hx
  rcases hx with rfl|rfl|⟨a,ha,ea⟩
  · rw [show (0 : V) &&& y = 0 from BitVec.zero_and]; exact .inl const
  · change reachable av (BitVec.allOnes 64 &&& y)
    rw [BitVec.allOnes_and]; exact .inl hy
  rcases hy with rfl|rfl|⟨b,hb,eb⟩
  · rw [show x &&& (0 : V) = 0 from BitVec.and_zero]; exact .inl const
  · change reachable av (x &&& BitVec.allOnes 64)
    rw [BitVec.and_allOnes]; exact .inl oldx
  by_cases h : a = b
  · subst b
    rcases ea with ea|ea <;> rcases eb with eb|eb <;> rw [ea,eb] <;>
      simp only [BitVec.and_self, BitVec.and_not_self, BitVec.not_and_self] <;>
      first | exact .inl const | exact .inl (.inr (.inr ⟨a,ha,.inl rfl⟩)) |
        exact .inl (.inr (.inr ⟨a,ha,.inr rfl⟩))
  have add (w : V) (hw : w ∈ basicOps a b) (z : V) (hz : z = w ∨ z = ~~~w) :
      reachable av z :=
    .inr ⟨a,ha,b,hb,h,w,hw,.inr (.inr ⟨w,Finset.mem_insert_self ..,hz⟩)⟩
  rcases ea with ea|ea <;> rcases eb with eb|eb <;> rw [ea,eb]
  · exact add _ (by simp [basicOps,ops] : a &&& b ∈ basicOps a b) _ (.inl rfl)
  · exact add _ (by simp [basicOps,ops] : a &&& ~~~b ∈ basicOps a b) _ (.inl rfl)
  · exact add _ (by simp [basicOps,ops] : b &&& ~~~a ∈ basicOps a b) _ (.inl (BitVec.and_comm ..))
  · exact add _ (by simp [basicOps,ops] : a ||| b ∈ basicOps a b) _ (.inr BitVec.not_or.symm)

set_option maxRecDepth 100000 in
theorem or_reach {av : Finset V} {x y : V} (hx : holds av x) (hy : holds av y) :
    reachable av (x ||| y) := by
  simpa only [BitVec.not_and, BitVec.not_not] using reachable_not (and_reach (holds_not hx) (holds_not hy))

private def bit (k : Fin 64) (z : V) : Bool := z[k.val]
private def step (w : List Bool) (g : Gate) : List Bool :=
  w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)]

set_option maxRecDepth 100000 in
private theorem read_bit (w : List V) (i : ℕ) (k : Fin 64) :
    (w.map (bit k)).getD i false = bit k (w.getD i 0) := by
  by_cases h : i < w.length
  · simp [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_eq_getElem h]
  · simp [List.getD_eq_getElem?_getD, List.getElem?_map,
      List.getElem?_eq_none (Nat.le_of_not_gt h), bit]

def legal (g : Gate) : Prop := (g.op = .and ∨ g.op = .or ∨ g.op = .not) ∧ g.inputs.length ≤ 2

def action (w : List V) (g : Gate) : V := match g.op with
  | .not => ~~~(g.inputs.head?.map (fun i => w.getD i 0)).getD 0
  | .and => (g.inputs.map fun i => w.getD i 0).foldr (· &&& ·) (~~~0)
  | .or => (g.inputs.map fun i => w.getD i 0).foldr (· ||| ·) 0
  | _ => 0

set_option maxRecDepth 100000 in
theorem action_spec (w : List V) (g : Gate) (hg : legal g) (k : Fin 64) :
    step (w.map (bit k)) g = (w ++ [action w g]).map (bit k) := by
  obtain ⟨op,args⟩ := g
  obtain ⟨hop,cap⟩ := hg
  change op = .and ∨ op = .or ∨ op = .not at hop
  change args.length ≤ 2 at cap
  rcases args with _|⟨i,_|⟨j,_|⟨u,tail⟩⟩⟩ <;> simp at cap
  all_goals have bit0 : (0 : V)[k.val] = false := by change (0#64)[k.val] = false; simp
  all_goals rcases hop with rfl|rfl|rfl <;>
    simp only [step, List.map_cons,List.map_nil,read_bit,List.map_append] <;>
    simp only [action, GateOp.eval, List.foldr_cons,List.foldr_nil,List.head?_cons,List.head?_nil,
      List.headD_cons,List.headD_nil,Option.map_some,Option.map_none,Option.getD_some,Option.getD_none,
      List.all_cons,List.all_nil,List.any_cons,List.any_nil,List.map_cons,List.map_nil,id_eq,
      Bool.and_true,Bool.or_false, bit,BitVec.getElem_and,BitVec.getElem_or,BitVec.getElem_not,
      bit0,Bool.not_false]

def isBinary (g : Gate) : Bool := match g.op with
  | .not => false
  | _ => true
def binaryCost (gs : List Gate) := (gs.filter isBinary).length

set_option maxRecDepth 100000 in
theorem available_read {av : Finset V} {w : List V} (hw : ∀ u ∈ w, holds av u) (i : ℕ) :
    holds av (w.getD i 0) := by
  by_cases h : i < w.length
  · exact hw _ (by simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h])
  · rw [List.getD_eq_default _ _ (Nat.le_of_not_gt h)]
    exact .inl rfl

set_option maxRecDepth 100000 in
theorem gate_reach (w : List V) (av : Finset V) (hw : ∀ u ∈ w, holds av u)
    (g : Gate) (hg : legal g) :
    if isBinary g then reachable av (action w g) else holds av (action w g) := by
  obtain ⟨op,args⟩ := g
  obtain ⟨hop,cap⟩ := hg
  change op = .and ∨ op = .or ∨ op = .not at hop
  change args.length ≤ 2 at cap
  rcases args with _|⟨i,_|⟨j,_|⟨u,tail⟩⟩⟩ <;> simp at cap
  all_goals rcases hop with rfl|rfl|rfl <;> simp only [isBinary,Bool.false_eq_true,ite_false,ite_true,
    action,List.head?_nil,List.head?_cons,List.map_nil,List.map_cons,List.foldr_nil,List.foldr_cons,
    Option.map_none,Option.map_some,Option.getD_none,Option.getD_some,
    show ∀ x : V, x ||| (0 : V) = x from fun x => BitVec.or_zero,
    show ∀ x : V, x &&& ~~~0 = x from fun x => BitVec.and_allOnes]
  all_goals first
    | exact .inl (.inl rfl)
    | exact .inl (.inr (.inl rfl))
    | exact .inr (.inl rfl)
    | exact .inl (available_read hw _)
    | exact holds_not (available_read hw _)
    | exact and_reach (available_read hw _) (available_read hw _)
    | exact or_reach (available_read hw _) (available_read hw _)

set_option maxRecDepth 100000 in
theorem compile (gs : List Gate) (out : ℕ) (hg : ∀ g ∈ gs, legal g)
    (w : List V) (av : Finset V) (hw : ∀ u ∈ w, holds av u)
    (he : ∀ k, (gs.foldl step (w.map (bit k))).getD out false = bit k (~~~goal)) :
    ∃ t, (t = goal ∨ t = ~~~goal) ∧ build basicOps t (binaryCost gs) av := by
  induction gs generalizing w av with
  | nil =>
    have hv : w.getD out 0 = ~~~goal := by
      apply BitVec.eq_of_getElem_eq
      intro i hi
      simpa only [List.foldl_nil, read_bit, bit] using he ⟨i,hi⟩
    have h := hv ▸ available_read hw out
    rcases h with zero|ones|⟨t,ht,eq|eq⟩
    · exact False.elim ((by decide : ~~~goal ≠ 0) zero)
    · exact False.elim ((by decide : ~~~goal ≠ ~~~0) ones)
    · exact ⟨t, .inr eq.symm, ht⟩
    · exact ⟨t, .inl (by simpa only [BitVec.not_not] using congrArg (fun w : V => ~~~w) eq.symm), ht⟩
  | cons g gs ih =>
    let z := action w g
    have stepOK := action_spec w g (hg g (by simp))
    have nextEval : ∀ k, (gs.foldl step ((w ++ [z]).map (bit k))).getD out false = bit k (~~~goal) := by
      intro k; simpa only [List.foldl_cons, stepOK] using he k
    have tail := ih (fun t ht => hg t (by simp [ht])) (w ++ [z])
    have cont (A : Finset V) (hold : ∀ u ∈ w, holds A u) (new : holds A z) :=
      tail A (by
        intro u hu
        rcases List.mem_append.mp hu with hu|hu
        · exact hold u hu
        · exact (List.mem_singleton.mp hu) ▸ new) nextEval
    have stepClass := gate_reach w av hw g (hg g (by simp))
    cases neg : isBinary g
    · simp only [neg,Bool.false_eq_true,ite_false] at stepClass
      simpa [binaryCost,neg] using cont av hw stepClass
    · simp only [neg,ite_true] at stepClass
      have len : binaryCost (g::gs) = binaryCost gs+1 := by simp [binaryCost,neg]
      rw [len]
      rcases stepClass with existing|⟨a,ha,b,hb,ne,new,op,rep⟩
      · obtain ⟨t,ht,run⟩ := cont av hw existing
        exact ⟨t,ht,Or.inl run⟩
      · obtain ⟨t,ht,run⟩ := cont (insert new av) (fun u hu => holds_insert (hw u hu)) rep
        exact ⟨t,ht,Or.inr ⟨a,ha,b,hb,ne,new,op,run⟩⟩


theorem growBuild {t : W} {s : Finset W} {k m : ℕ}
    (h : build basicOps t k s) (enough : k ≤ m) : build basicOps t m s := by
  induction enough with
  | refl => exact h
  | step _ ih => exact Or.inl ih

set_option maxRecDepth 80000 in
set_option maxHeartbeats 0 in
theorem readWheel : ∀ j : Fin 64,
    Transfer120584.wheel (fun i => (inputs.getD i.val 0)[j.val]) = bit j (~~~goal) := by
  decide +kernel

set_option maxRecDepth 80000 in
theorem wheelBinary (excluded : (∀ z : W, z = goal ∨ z = ~~~goal → ¬ build basicOps z 9 inputs.toFinset)) :
    Transfer120584.WheelBinaryBound := by
  intro C legal works
  have width : inputs.length = 6 := rfl
  have init : ∀ u ∈ inputs, holds inputs.toFinset u := fun u hu =>
    .inr (.inr ⟨u,List.mem_toFinset.mpr hu,.inl rfl⟩)
  have evaluate (k : Fin 64) :
      (C.gates.foldl step (inputs.map (bit k))).getD C.output false = bit k (~~~goal) := by
    let x (i : Fin 6) : Bool := bit k (inputs.getD i.val 0)
    have same : List.ofFn x = inputs.map (bit k) := by
      apply List.ext_getElem
      · simp [width]
      · intro i hi _
        have within : i < inputs.length := by simpa only [width, List.length_ofFn] using hi
        simp only [List.getElem_ofFn,List.getElem_map,x,List.getD_eq_getElem?_getD,
          List.getElem?_eq_getElem within,Option.getD_some]
    change C.eval (inputs.map (bit k)) = bit k (~~~goal)
    rw [← same, works]
    exact readWheel k
  obtain ⟨t, oriented, reached⟩ :=
    compile C.gates C.output legal inputs inputs.toFinset init evaluate
  have cost : ∀ gs : List Gate, binaryCost gs = bc gs := by
    intro gs
    induction gs with
    | nil => rfl
    | cons g gs ih =>
      cases g with
      | mk op args =>
        cases op <;>
          simp only [bc, binaryCost, List.filter_cons, isBinary, ntag, Bool.false_eq_true,
            ite_true, ite_false, List.length_cons] at ih ⊢ <;>
          (have h := List.length_filter_le ntag gs; omega)
  by_contra! small
  have space : binaryCost C.gates ≤ 9 := by rw [cost]; omega
  exact (excluded t oriented)
    (growBuild reached space)

end BucketAdapter120584


namespace WheelCertificate120584
open WheelSearch120584 WheelSearch120584.Cycle FastWheelBasis120584 BucketWheel120584 WheelSymmetry120584

abbrev Entry := List W × Nat × List Nat
abbrev Vocabulary := List (List (List W))
abbrev Packed := Nat × List Nat

def checkLinks (previous : Nat → Option (List W)) :
    List (List W) → List Nat → Bool
  | [], [] => true
  | stock :: children, link :: links =>
    match previous (link / 16) with
    | none => false
    | some reference =>
      if g : link % 16 < 10 then
        (sortedStock (stock.map (fastRename ⟨link % 16,g⟩)) == reference) &&
          checkLinks previous children links
      else
        false
  | _, _ => false

theorem linkSound (k : Nat) (previous : Nat → Option (List W))
    (below : ∀ i s, previous i = some s → Refutes k s)
    (children : List (List W)) (links : List Nat)
    (verified : checkLinks previous children links = true) :
    ∀ s ∈ children, Refutes k s := by
  induction children generalizing links with
  | nil => simp
  | cons child children ih =>
    cases links with
    | nil => simp [checkLinks] at verified
    | cons link more =>
      unfold checkLinks at verified
      split at verified
      next => simp at verified
      next reference h =>
        split at verified
        next hg =>
          obtain ⟨eq, rest⟩ := Bool.and_eq_true_iff.mp verified
          have same := beq_iff_eq.mp eq
          rw [show fastRename ⟨link % 16,hg⟩ = rename ⟨link % 16,hg⟩ from
            funext (fastRename_eq _)] at same
          intro s hs
          rcases List.mem_cons.mp hs with rfl | later
          · exact transport k ⟨link % 16,hg⟩ _ (same.symm ▸ below _ _ h)
          · exact ih _ rest s later
        next => simp at verified

def sampledNegatives (mask : Nat) : List (Fin 64) :=
  (List.range 12).filterMap fun j =>
    if mask.testBit j then negativeRows[j]? else none

theorem sampledNegativesSubset (mask : Nat) {j : Fin 64}
    (inside : j ∈ sampledNegatives mask) : j ∈ negativeRows := by
  obtain ⟨i, _, eq⟩ := List.mem_filterMap.mp inside
  split at eq
  · exact List.mem_of_getElem? eq
  · simp at eq

def coversNegatives (neg : List (Fin 64)) (stock : List W) : Bool :=
  neg.all fun j => (scan stock j &&& ~~~goal) == ~~~goal

def gaps (neg : List (Fin 64)) (rest : List W) : List (Fin 64 × W) :=
  neg.filterMap fun j =>
    let missing := ~~~(scan rest j) &&& ~~~goal
    if missing == 0 then none else some (j, missing)

def coverGaps (gaps : List (Fin 64 × W)) (added : List W) : Bool :=
  gaps.all fun (j, missing) => (scan added j &&& missing) == missing

theorem scanAppend (j : Fin 64) (a b : List W) :
    scan (a ++ b) j = scan a j ||| scan b j := by
  induction a with
  | nil => simp [scan]
  | cons w ws ih =>
    change ((if w[j.val] then ~~~w else w) ||| scan (ws ++ b) j) =
      ((if w[j.val] then ~~~w else w) ||| scan ws j) ||| scan b j
    rw [ih, BitVec.or_assoc]

theorem gapsPass (neg : List (Fin 64)) (added rest : List W)
    (full : coversNegatives neg (added ++ rest) = true) :
    coverGaps (gaps neg rest) added = true := by
  apply List.all_eq_true.mpr
  rintro ⟨j,missing⟩ inside
  obtain ⟨i,hi,eq⟩ := List.mem_filterMap.mp inside
  dsimp only at eq
  split at eq
  next close => simp at eq
  next openGap =>
    have label := Option.some.inj eq
    injection label with e1 e2
    subst i
    subst missing
    have good : (scan (added ++ rest) j &&& ~~~goal) = ~~~goal :=
      beq_iff_eq.mp (List.all_eq_true.mp full j hi)
    rw [scanAppend] at good
    apply beq_iff_eq.mpr
    apply BitVec.eq_of_getElem_eq
    intro i hi
    have h := congrArg (fun w : W => w[i]) good
    simp only [BitVec.getElem_or, BitVec.getElem_and, BitVec.getElem_not] at h ⊢
    cases ha : (scan added j)[i] <;> cases hr : (scan rest j)[i] <;> cases hp : goal[i] <;>
      simp_all

def smallChoices (a b : W) : List (List W) := [[],[a],[b],[a,b]]

theorem asPrefix {a b : W} {rest kept : List W} (h : kept ∈ keepChoices a b rest) :
    ∃ pre ∈ smallChoices a b, kept = pre ++ rest := by
  simp [keepChoices] at h
  rcases h with rfl | rfl | rfl | rfl
  · exact ⟨[],by simp [smallChoices],rfl⟩
  · exact ⟨[a],by simp [smallChoices],rfl⟩
  · exact ⟨[b],by simp [smallChoices],rfl⟩
  · exact ⟨[a,b],by simp [smallChoices],rfl⟩

def shortChoices (room : Nat) (a b : W) : List (List W) :=
  match room with
  | 0 => [[]]
  | 1 => [[],[a],[b]]
  | _ => smallChoices a b

theorem shortEnough {room : Nat} {a b : W} {pre : List W}
    (member : pre ∈ smallChoices a b) (fits : pre.length ≤ room) :
    pre ∈ shortChoices room a b := by
  cases room with
  | zero =>
    have eq := List.length_eq_zero_iff.mp (Nat.eq_zero_of_le_zero fits)
    subst pre
    simp [shortChoices]
  | succ room =>
    cases room with
    | zero =>
      simp [smallChoices] at member
      rcases member with rfl | rfl | rfl | rfl <;> simp_all [shortChoices]
    | succ room => exact member

def mask64 : Nat := 0xffffffffffffffff

theorem mask64Eq : (BitVec.allOnes 64).toNat = mask64 := by decide +kernel

def scanNat (ws : List W) (i : Fin 64) : Nat :=
  ws.foldr (fun w sofar =>
    (if w.toNat.testBit i.val then mask64 ^^^ w.toNat else w.toNat) ||| sofar) 0

theorem scanNatEq (ws : List W) (i : Fin 64) :
    scanNat ws i = (scan ws i).toNat := by
  induction ws with
  | nil => rfl
  | cons w rest ih =>
    change ((if w.toNat.testBit i.val then mask64 ^^^ w.toNat else w.toNat) |||
        scanNat rest i) =
      ((if w[i.val] then ~~~w else w) ||| scan rest i).toNat
    rw [ih,BitVec.toNat_or]
    congr 1
    change (if w.toNat.testBit i.val then mask64 ^^^ w.toNat else w.toNat) = _
    cases h : w[i.val]
    · have hn : w.toNat.testBit i.val = false := h
      rw [hn]
      rfl
    · have hn : w.toNat.testBit i.val = true := h
      rw [hn]
      change mask64 ^^^ w.toNat = (~~~w).toNat
      rw [←mask64Eq]
      rfl

def gapsNat (neg : List (Fin 64)) (rest : List W) : List (Fin 64 × Nat) :=
  neg.filterMap fun i =>
    let m := (mask64 ^^^ scanNat rest i) &&& (~~~goal).toNat
    if m == 0 then none else some (i,m)

theorem gapsNatEq (neg : List (Fin 64)) (rest : List W) :
    gapsNat neg rest = (gaps neg rest).map (fun (i,m) => (i,m.toNat)) := by
  unfold gapsNat gaps
  rw [List.map_filterMap]
  congr
  funext i
  rw [scanNatEq]
  have eq : (mask64 ^^^ (scan rest i).toNat) &&& (~~~goal).toNat =
      (~~~(scan rest i) &&& ~~~goal).toNat := by rw [←mask64Eq]; rfl
  rw [eq]
  by_cases h : ~~~(scan rest i) &&& ~~~goal = 0
  · simp [h]
  · have h0 : (~~~(scan rest i) &&& ~~~goal).toNat ≠ 0 := by
      intro h'
      apply h
      apply BitVec.eq_of_toNat_eq
      simpa using h'
    simp only [beq_iff_eq, if_neg h, if_neg h0, Option.map_some]

def coverNat (gaps : List (Fin 64 × Nat)) (added : List W) : Bool :=
  gaps.all fun (i,m) => (scanNat added i &&& m) == m

theorem coverNatEq (neg : List (Fin 64)) (rest added : List W) :
    coverNat (gapsNat neg rest) added = coverGaps (gaps neg rest) added := by
  unfold coverNat coverGaps
  rw [gapsNatEq, List.all_map]
  congr
  funext p
  rcases p with ⟨i,m⟩
  change ((scanNat added i &&& m.toNat) == m.toNat) = ((scan added i &&& m) == m)
  rw [scanNatEq, ← BitVec.toNat_and]
  apply Bool.eq_iff_iff.mpr
  simp only [beq_iff_eq]
  exact ⟨BitVec.eq_of_toNat_eq, congrArg BitVec.toNat⟩

def chooseLite (mask remaining : Nat) (stock : List W) : List (List W) :=
  let neg := sampledNegatives mask
  (pairs stock).flatMap fun (a,b,rest) =>
    if rest.length > remaining then [] else
      let missing := gapsNat neg rest
      let choices := shortChoices (remaining - rest.length) a b
      (ops a b).flatMap fun z =>
        if z ∈ stock then [] else
          choices.filterMap fun pre =>
            if coverNat missing (z :: pre) then some (z :: pre ++ rest) else none

theorem enoughInLite (mask remaining : Nat) (stock child : List W)
    (h : child ∈ chooseStocks remaining stock) :
    child ∈ chooseLite mask remaining stock := by
  simp only [chooseStocks, List.mem_flatMap] at h
  obtain ⟨⟨a,b,rest⟩, hm, z, zgood, tail⟩ := h
  by_cases prior : z ∈ stock
  · simp [prior] at tail
  · simp only [if_neg prior, List.mem_filterMap] at tail
    obtain ⟨kept, legal, eq⟩ := tail
    split at eq
    next hk =>
      have enough : coversNegatives (sampledNegatives mask) (z :: kept) = true := by
        apply List.all_eq_true.mpr
        intro j hj
        exact List.all_eq_true.mp hk.2.1 _ (sampledNegativesSubset _ hj)
      obtain ⟨pre, goodPre, rfl⟩ := asPrefix legal
      have hd : coverNat (gapsNat (sampledNegatives mask) rest) (z :: pre) = true := by
        rw [coverNatEq]
        exact gapsPass _ _ _ enough
      have size : pre.length + rest.length ≤ remaining := by simpa using hk.1
      have restFits : ¬ rest.length > remaining := by omega
      have prefixFits : pre.length ≤ remaining - rest.length := by omega
      simp only [chooseLite, List.mem_flatMap]
      refine ⟨(a,b,rest),hm,?_⟩
      simp only [if_neg restFits, List.mem_flatMap]
      refine ⟨z,zgood,?_⟩
      simp only [if_neg prior, List.mem_filterMap]
      exact ⟨pre,shortEnough goodPre prefixFits,by simpa [hd] using eq⟩
    next => simp at eq

def checkEntry (previous : Nat → Option (List W)) (k : Nat) (current : Entry) : Bool :=
  !(current.1 == [goal] || current.1 == [~~~goal]) &&
    decide current.1.Nodup && checkLinks previous (chooseLite current.2.1 k current.1) current.2.2

theorem entrySound (previous : Nat → Option (List W)) (k : Nat) (current : Entry)
    (below : ∀ i s, previous i = some s → Refutes k s)
    (passed : checkEntry previous k current = true) : Refutes (k+1) current.1 := by
  simp only [checkEntry, Bool.and_eq_true, decide_eq_true_eq] at passed
  obtain ⟨⟨nonterminal, nd⟩, links⟩ := passed
  intro g oriented live
  rcases nextExists nd oriented live with terminal | ⟨child, member, tail⟩
  · rcases oriented with rfl | rfl <;> simp [terminal] at nonterminal
  · exact linkSound k previous below _ _ links child (enoughInLite _ _ _ _ member) g oriented tail

def tokens (packed : List Nat) : List Nat :=
  packed.flatMap (fun w =>
    [w % 65536,(w >>> 16) % 65536,(w >>> 32) % 65536,w >>> 48])

abbrev Table := Nat × List (List (Array Nat × Packed))

def emptyTable : Table := (0,[])

def groupAt (data : Table) (j : Nat) : Option (Array Nat × Packed) :=
  if j < data.1 then ((data.2[j / 16]?).getD [])[j % 16]? else none

def wordAt (vocabulary : Vocabulary) (i : Nat) : W :=
  ((((vocabulary[i / 256]?).getD [])[i / 16 % 16]?).getD [])[i % 16]?.getD 0

def decodeWords (vocabulary : Vocabulary) : Nat → Nat → List W
  | 0, _ => []
  | k+1, packed =>
    let key := packed % 4096
    if key = 0 then [] else
      let i := key - 1
      wordAt vocabulary i ::
        decodeWords vocabulary k (packed >>> 12)

def decodeStock (vocabulary : Vocabulary) (packed : Nat) : List W :=
  decodeWords vocabulary 8 packed

def unpack : Nat → List Nat → List (Nat × List Nat)
  | 0, _ => []
  | k+1, routes :: mask :: rest =>
    (mask, rest.take routes) :: unpack k (rest.drop routes)
  | _, _ => []

def chunkSize (data : Table) : Nat := (((groupAt data 0).getD (#[],(0,[]))).1.size).max 1

def lookup (vocabulary : Vocabulary) (data : Table) (i : Nat) : Option (List W) :=
  (((groupAt data (i / chunkSize data)).getD (#[],(0,[]))).1[i % chunkSize data]?).map
    (decodeStock vocabulary)

def checkGroup (vocabulary : Vocabulary) (lower current : Table) (k j : Nat) : Bool :=
  let (stocks, num, payload) := (groupAt current j).getD (#[],(0,[]))
  let edges := unpack num (tokens payload)
  (List.range stocks.size).all fun i =>
    checkEntry (lookup vocabulary lower) k
      (decodeStock vocabulary (stocks[i]?.getD 0), edges[i]?.getD (0,[]))

theorem groupsSound (vocabulary : Vocabulary) (lower current : Table) (k : Nat)
    (hprev : ∀ i s, lookup vocabulary lower i = some s → Refutes k s)
    (hgroups : ∀ j : Fin current.1, checkGroup vocabulary lower current k j.val = true) :
    ∀ i s, lookup vocabulary current i = some s → Refutes (k+1) s := by
  intro i s member
  have outer : i / chunkSize current < current.1 := by
    by_contra! h
    simp [lookup,groupAt,if_neg (Nat.not_lt.mpr h)] at member
  cases groupEq : groupAt current (i / chunkSize current) with
  | none => simp [lookup,groupEq] at member
  | some group =>
    rcases group with ⟨stocks,num,payload⟩
    have inner : i % chunkSize current < stocks.size := by
      by_contra! h
      simp [lookup,groupEq,Array.getElem?_eq_none h] at member
    simp only [lookup,groupEq,Option.getD_some,Array.getElem?_eq_getElem inner,
      Option.map_some,Option.some.injEq] at member
    subst s
    have checks := hgroups ⟨i / chunkSize current,outer⟩
    simp only [checkGroup,groupEq,Option.getD_some] at checks
    have okay := List.all_eq_true.mp checks (i % chunkSize current) (List.mem_range.mpr inner)
    rw [Array.getElem?_eq_getElem inner, Option.getD_some] at okay
    exact entrySound (lookup vocabulary lower) k _ hprev okay

theorem emptySound (vocabulary : Vocabulary) (k : Nat) :
    ∀ i s, lookup vocabulary emptyTable i = some s → Refutes k s := by
  simp [lookup, groupAt, emptyTable]

end WheelCertificate120584



namespace WheelData120584
open FastWheelBasis120584 WheelCertificate120584

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def vocabulary : Vocabulary := [
  [[0x0,0xaa,0xcc,0xa0a,0xf00,0x8888,0xa0a0,0xaa00,
  0xaaaa,0xc0c0,0xcccc,0xeeee,0xfafa,0xfcfc,0xffaa,0xaaaaaa],[0xcccccc,0xa0aaaaa,0xf00ff00,0x80808080,0x88008800,0x88888888,0x8888aaaa,0x8888cccc,
  0x88aa88aa,0xa0a0a0a0,0xa0a0aaaa,0xa0a0f0f0,0xa2a2a2a2,0xa8a8a8a8,0xaa88aa88,0xaaa0aaa0],[0xaaaa8888,0xaaaaaaaa,0xaaaaeeee,0xaaaafafa,0xaaaaffaa,0xaaeeaaee,0xaafaaafa,0xaaffaaaa,
  0xcccccccc,0xeaeaeaea,0xecececec,0xeeaaeeaa,0xeeeeeeee,0xf0f0f0f0,0xfaaafaaa,0xfafafafa],[0xfefefefe,0xffeeffee,0xa0000000a,0xaaaaaaaaa,0xf00000000,0x2200000022,0x22aaaaaaaa,0x3300000000,
  0x8800000088,0xa0000000a0,0xaa00000000,0xaa000000aa,0xaa0000aaaa,0xaa00aa00aa,0xaa222222aa,0xaaaa00aaaa],[0xaaaaaaaaaa,0xcc00000000,0xcc000000cc,0xcc0000cccc,0xcccccccccc,0xee000000ee,0xf0f0f0f0f0,0xfa000000fa,
  0xff00000000,0xff000000aa,0xff000000cc,0xffff00ff00,0xffffffff00,0x80800000808,0xa0000000a00,0xa0a00000000],[0xa0a00000a0a,0xa0a0000aaaa,0xa0a0a0a0a0a,0xa0aaaaaaaaa,0xaaa00000aaa,0xaaaaaaaaaaa,0xc0ccccccccc,0xccc00000ccc,
  0xccccccccccc,0xe0e00000e0e,0xf0000000000,0xf0000000f00,0xf000000ff00,0xf00ff00ff00,0xf0a00000f0a,0xf0f00000000],[0xf0f00000a0a,0xf0f00000f00,0xf0ff0f0f0f0,0xf0ffffff0f0,0xfff00000000,0x222200002222,0x22aa000022aa,0x22aa22aa22aa,
  0x22aaaaaaaaaa,0x2a2a00002a2a,0x2a2aaaaaaaaa,0x30f0000030f0,0x30f030f030f0,0x30f0f0f0f0f0,0x33ff00000000,0x3f3f00000000],[0x44cc000044cc,0x44cc44cc44cc,0x44cccccccccc,0x555500000000,0x55ff00000000,0x808000008080,0x880000008800,0x888800000000,
  0x888800008888,0x88880000aaaa,0x88880000cccc,0x888888888888,0x8888aaaaaaaa,0x8888cccccccc,0x88aa000088aa,0x88aaaaaaaaaa],[0x88cc000088cc,0x88cccccccccc,0x8a8a00008a8a,0x8a8aaaaaaaaa,0x8c8c00008c8c,0x8c8ccccccccc,0xa0a000000000,0xa0a00000a0a0,
  0xa0a00000aaaa,0xa0a00000f0f0,0xa0a0a0a0a0a0,0xa0a0aaaaaaaa,0xa0a0f0f0f0f0,0xa0aa0000a0aa,0xa0aaaaaaaaaa,0xa0f00000a0f0],[0xa0f0f0f0f0f0,0xa2a20000a2a2,0xa2a2a2a2a2a2,0xa2a2aaaaaaaa,0xa8a80000a8a8,0xaa0000000000,0xaa000000aa00,0xaa000000aaaa,
  0xaa00aa00aa00,0xaa00aaaaaaaa,0xaa0a0000aa0a,0xaa0aaaaaaaaa,0xaa220000aa22,0xaa22aaaaaaaa,0xaa880000aa88,0xaaa00000aaa0],[0xaaaa00000000,0xaaaa000000aa,0xaaaa00000a0a,0xaaaa00002222,0xaaaa00008888,0xaaaa0000a0a0,0xaaaa0000aa00,0xaaaa0000aaaa,
  0xaaaa0000eeee,0xaaaa0000fafa,0xaaaa0000ffaa,0xaaaa00aaaaaa,0xaaaa0202aaaa,0xaaaa0a00aaaa,0xaaaa0a0aaaaa,0xaaaa0aaaaaaa],[0xaaaa2200aaaa,0xaaaa2222aaaa,0xaaaa22aaaaaa,0xaaaa2a2aaaaa,0xaaaa5555aaaa,0xaaaa8888aaaa,0xaaaa8a8aaaaa,0xaaaaa0a0aaaa,
  0xaaaaa2a2aaaa,0xaaaaaa00aaaa,0xaaaaaa0aaaaa,0xaaaaaa22aaaa,0xaaaaaa88aaaa,0xaaaaaaa0aaaa,0xaaaaaaaaaaaa,0xaaaaaaffaaaa],[0xaaaacccceeee,0xaaaaeeeeaaaa,0xaaaaf0f0fafa,0xaaaafafaaaaa,0xaaaaff00ffaa,0xaaaaffffaaaa,0xaaee0000aaee,0xaafa0000aafa,
  0xaaff00000000,0xaaff0000aaaa,0xaeae0000aeae,0xaeaeaeaeaeae,0xafaa0000afaa,0xafaf00000000,0xafaf0000aaaa,0xb0b00000b0b0],[0xb0b0b0b0b0b0,0xb0b0f0f0f0f0,0xbaba0000baba,0xbbaa0000bbaa,0xbbbb00000000,0xbbbb0000aaaa,0xc0c000000000,0xc0c00000c0c0,
  0xc0c00000cccc,0xc0c0c0c0c0c0,0xc0c0cccccccc,0xc0cc0000c0cc,0xc0cccccccccc,0xc0f00000c0f0,0xc0f0f0f0f0f0,0xc8c80000c8c8],[0xcc880000cc88,0xccc00000ccc0,0xcccc00000000,0xcccc000000cc,0xcccc00000c0c,0xcccc00004444,0xcccc00008888,0xcccc0000c0c0,
  0xcccc0000cc00,0xcccc0000cccc,0xcccc0000eeee,0xcccc0000fcfc,0xcccc0000ffcc,0xcccc00cccccc,0xcccc0c0ccccc,0xcccc0ccccccc],[0xcccc3333cccc,0xcccc4444cccc,0xcccc44cccccc,0xcccc4c4ccccc,0xcccc8888cccc,0xcccc8c8ccccc,0xccccaaaaeeee,0xccccc0c0cccc,
  0xcccccc00cccc,0xcccccc0ccccc,0xcccccccccccc,0xccccf0f0fcfc,0xccccfcfccccc,0xccccff00ffcc,0xccccffffcccc,0xccee0000ccee]],
  [[0xccfc0000ccfc,0xccfcccfcccfc,0xccff00000000,0xccff0000cccc,0xcece0000cece,0xcfcc0000cfcc,0xcfcf00000000,0xcfcf0000cccc,
  0xdcdc0000dcdc,0xddcc0000ddcc,0xdddd00000000,0xdddd0000cccc,0xdddd0000dcdc,0xeaea0000eaea,0xecec0000ecec,0xecececececec],[0xeeaa0000eeaa,0xeeaaeeaaeeaa,0xeecc0000eecc,0xeecceecceecc,0xeeee00000000,0xeeee0000aaaa,0xeeee0000cccc,0xeeee0000eeee,
  0xeeeeaaaaaaaa,0xeeeecccccccc,0xeeeecccceeee,0xeeeeeeeeeeee,0xf0f00000f0f0,0xf0f03030f0f0,0xf0f0f0f0f0f0,0xf8f80000f8f8],[0xfaaa0000faaa,0xfafa00000000,0xfafa0000aaaa,0xfafa0000f0f0,0xfafa0000fafa,0xfafaaaaaaaaa,0xfafaf0f0f0f0,0xfafafafafafa,
  0xfcfc00000000,0xfcfc0000cccc,0xfcfc0000fcfc,0xfcfccccccccc,0xfcfcfcfcfcfc,0xfcff0000fcfc,0xfefe0000fefe,0xff000000ff00],[0xff000f00ff00,0xff00aa00ff00,0xff00ff00ff00,0xffaa00000000,0xffaa0000aaaa,0xffaa0000ffaa,0xffaaaaaaaaaa,0xffaaffaaffaa,
  0xffee0000ffee,0xffff00000000,0xffff000000aa,0xffff000000cc,0xffff000000f0,0xffff00000a0a,0xffff00000c0c,0xffff00000f00],[0xffff00008888,0xffff0000a0a0,0xffff0000aa00,0xffff0000aaaa,0xffff0000c0c0,0xffff0000cccc,0xffff0000dcdc,0xffff0000eeee,
  0xffff0000f0f0,0xffff0000fafa,0xffff0000fcfc,0xffff0000fefe,0xffff0000ffaa,0xffff00ffff00,0xffff0f0f0000,0xffff0f0ff0f0],[0xffffaaaaaaaa,0xffffcccccccc,0xffffffff0000,0xa000a000a000a,0xaaaaa000aaaaa,0xaaaaa0a0aaaaa,0xaaaaaaaaaaaaa,0xccccc000ccccc,
  0xccccc0c0ccccc,0xccccccccccccc,0xff0f0000ff0f0,0xfff00000fff00,0xffff0000ffff0,0xfffff00000000,0x22aaaa0022aaaa,0x22aaaa2222aaaa],[0x22aaaaaaaaaaaa,0x30f0f00030f0f0,0x30f0f03030f0f0,0x30f0f0f0f0f0f0,0x33ff000033ff00,0x33ffcc0033ffcc,0x33ffff00000000,0x44cccc0044cccc,
  0x44cccccccccccc,0x55005500000000,0x55ffaa0055ffaa,0x55ffff00000000,0x88888800888888,0x88aaaa0088aaaa,0x88aaaaaaaaaaaa,0x88cccc0088cccc],[0x88cccccccccccc,0xa0a0a000a0a0a0,0xa0aaaa00a0aaaa,0xa0aaaaaaaaaaaa,0xa0f0f000a0f0f0,0xa0f0f0f0f0f0f0,0xaa00aa00000000,0xaa00aa00aa00aa,
  0xaa00aaaaaaaaaa,0xaa88aa00aa88aa,0xaa88aaaaaaaaaa,0xaaaaaa00000000,0xaaaaaa0000aaaa,0xaaaaaa00aa00aa,0xaaaaaa00aaaaaa,0xaaaaaa0aaaaaaa],[0xaaaaaa22aaaaaa,0xaaaaaaaaaaaaaa,0xaaccee00aaccee,0xaaf0fa00aaf0fa,0xaaff0000aaff00,0xaaffaa00aaffaa,0xaaffaaaaaaaaaa,0xaaffff00000000,
  0xaaffff00aa00aa,0xc0cccc00c0cccc,0xc0cccccccccccc,0xcc00cc00cc00cc,0xcc00cccccccccc,0xccaaee00ccaaee,0xccaaeecccceeee,0xcccccc00000000],[0xcccccc0000cccc,0xcccccc00cccccc,0xcccccc0ccccccc,0xcccccccccccccc,0xccffcc00ccffcc,0xccffcccccccccc,0xccffff00000000,0xccffff00cc00cc,
  0xee00ee00ee00ee,0xeeeeee00eeeeee,0xf000f000f000f0,0xf000f0f0f0f0f0,0xf0aafa00f0aafa,0xf0f0f0f0f0f0f0,0xf0fff000f0fff0,0xf0fff0f0f0f0f0],[0xf0fff0f0f0fff0,0xf0ffff00000000,0xf0ffff00f000f0,0xfa00fa00fa00fa,0xfafafa00fafafa,0xff000000ff0000,0xff0000ffff0000,0xff00aa00ff00aa,
  0xff00f000ff00f0,0xff00ff00000000,0xffff0000ffff00,0xffff00ff00ff00,0xffffff00000000,0xffffff0000ff00,0xffffff00aaaaaa,0xffffff00cccccc],[0xffffffff000000,0x200aaaa0200aaaa,0x202a2a20202a2a2,0x202aaaa0202aaaa,0x202aaaa0a0aaaaa,0x202aaaa2222aaaa,0x202aaaaaaaaaaaa,0x20a22aa020a22aa,
  0x20aaaaa020aaaaa,0x222aaaa0222aaaa,0x2aa22aa02aa22aa,0x2aaaaaa02aaaaaa,0x300ff000300ff00,0x303cccc0303cccc,0x303fcfc0303fcfc,0x303ffff00000000],[0x30f33ff00000000,0x30fffff00000000,0x333ffff00000000,0x3ff33ff00000000,0x3ffffff00000000,0x4cccccc04cccccc,0x505050500000000,0x5ffffff00000000,
  0x808888808088888,0x808aaaa0808aaaa,0x808aaaa0a0aaaaa,0x808aaaaaaaaaaaa,0x808cccc0808cccc,0x808cccc0c0ccccc,0x808cccccccccccc,0xa00aa000a00aa00],[0xa00aaaa0a00aaaa,0xa00aaaa0a0aaaaa,0xa00aaaaaa00aaaa,0xa00aaaaaaaaaaaa,0xa00ff000a00ff00,0xa00ff000f00ff00,0xa00ff00aa00ff00,0xa00ff00ff00ff00,
  0xa02aaaa0a02aaaa,0xa08aaaa0a08aaaa,0xa0a00000a0a0000,0xa0a0a0a0a0a0a0a,0xa0a0a0aaaaaaaaa,0xa0aaa0a0a0aaa0a,0xa0aaa0a0a0aaaaa,0xa0aaa0aaaaaaaaa],[0xa0aaaaa00000000,0xa0aaaaa0000aaaa,0xa0aaaaa0202aaaa,0xa0aaaaa0a00aaaa,0xa0aaaaa0a0a0a0a,0xa0aaaaa0a0aaaaa,0xa0aaaaa0aaaaaaa,0xa0aaaaa2a2aaaaa,
  0xa0aaaaa8a8aaaaa,0xa0aaaaaaa0aaaaa,0xa0aaaaaaaaaaaaa,0xa0aaaaafafaaaaa,0xa0acece0a0acece,0xa0afafa0a0aaaaa,0xa0afafa0a0afafa,0xa0afafaaaaaaaaa],[0xa0aff0a0a0aff0a,0xa0affff00000000,0xa0affff0a0a0a0a,0xa0faaaa0a0faaaa,0xa2aaaaa0a2aaaaa,0xa8aaaaa0a8aaaaa,0xaaa0aaa0aaa0aaa,0xaaaaaaa0a0aaaaa,
  0xaaaaaaa0aaaaaaa,0xaaaaaaaaaaaaaaa,0xafaaaaa0afaaaaa,0xaffaaaa0affaaaa,0xb00ff000b00ff00,0xb0bffff00000000,0xc00ff000c00ff00,0xc00ff000f00ff00]],
  [[0xc00ff00ff00ff00,0xc0c0c0c0c0c0c0c,0xc0c0c0ccccccccc,0xc0caeae0c0caeae,0xc0caeaeaeaeaeae,0xc0ccccc0c0ccccc,0xc0ccccccccccccc,0xc0cecec0c0cecec,
  0xc0ceeee0c0ceeee,0xc0cfcfc0c0ccccc,0xc0cfcfc0c0cfcfc,0xc0cfcfccccccccc,0xc0cff0c0c0cff0c,0xc0cffff00000000,0xc0cffff0c0c0c0c,0xccc0ccc0ccc0ccc],[0xccccccc0ccccccc,0xe00ff000e00ff00,0xe0aeeaa0e0aeeaa,0xe0e0e0e0e0e0e0e,0xe0eeeee0a0aaaaa,0xe0eeeee0e0eeeee,0xf000f000f000f00,0xf000f00ff00ff00,
  0xf00cf000f00cf00,0xf00cf00cf00cf00,0xf00ff0000000000,0xf00ff000000ff00,0xf00ff000300ff00,0xf00ff000a00ff00,0xf00ff000f00ff00,0xf00ff003f00ff00],[0xf00ff00af00ff00,0xf00ff00ff00ff00,0xf00ff00fff0ff00,0xf00ff300f00ff30,0xf00ffa00f00ffa0,0xf00fff00f00ff00,0xf00fff00f00fff0,0xf00fff0ff00ff00,
  0xf00ffff00000000,0xf00ffff0f000f00,0xf03ffff00000000,0xf0affaa0a0aaaaa,0xf0affaa0f00ff00,0xf0affaa0f0affaa,0xf0f000000000000,0xf0f00000f0f0000],[0xf0f0000ffff0000,0xf0f0f0f00000000,0xf0f0f0f0a0a0a0a,0xf0f0f0f0c0c0c0c,0xf0ff0f00f0ff0f0,0xf0ff0f0f0f0f0f0,0xf0ffff00f0ffff0,0xf0fffff00000000,
  0xf0fffff0000a0a0,0xf0fffff0000f0f0,0xf0fffff0a00aa00,0xf0fffff0a0aaaaa,0xf0fffff0f00ff00,0xf0ffffff0f00000,0xf3fffff00000000,0xfafffff00000000],[0xff0f0f00ff0f0f0,0xff0ff000ff0ff00,0xff0fff00ff0fff0,0xfff0fff00000000,0xfffffff00000000,0xfffffff00f00000,0x1111111100000000,0x1f00ff001f00ff00,
  0x1f1fffff00000000,0x2200ff002200ff00,0x2222222222222222,0x22222222aaaaaaaa,0x2222aaaa2222aaaa,0x2222aaaaaaaaaaaa,0x22a2a2a222a2a2a2,0x22a2aaaa22a2aaaa],[0x22aa22aa22aa22aa,0x22aaa2aa22aaa2aa,0x22aaaaaa2222aaaa,0x22aaaaaa22aa22aa,0x22aaaaaa22aaaaaa,0x22aaaaaaaaaaaaaa,0x22aaeeaa22aaeeaa,0x22eeaaaa22eeaaaa,
  0x22ffaaaa22ffaaaa,0x2a2a2a2a2a2a2a2a,0x2a2aaaaa2a2aaaaa,0x2aaaaaaa2aaaaaaa,0x2f2fffff00000000,0x3030303030303030,0x30303030f0f0f0f0,0x3030b0b03030b0b0],[0x3030b0b0b0b0b0b0,0x3030f0f03030f0f0,0x3030f0f0f0f0f0f0,0x30f030f030f030f0,0x30f0f0f030f0f0f0,0x3232323232323232,0x3300330033003300,0x33003300ff00ff00,
  0x3300ff003300ff00,0x3300ff00ff00ff00,0x3333000000000000,0x3333000033330000,0x33330000ffff0000,0x3333222233332222,0x3333303033333030,0x3333330033333300],[0x3333333300000000,0x3333333322222222,0x3333333333330000,0x3333cccc3333cccc,0x3333ffff00000000,0x33bbffff00000000,0x33cccccc33cccccc,0x33ccff0033ccff00,
  0x33ff000033ff0000,0x33ff33ff00000000,0x33ffffff00000000,0x33ffffff0000cc00,0x3f00ff003f00ff00,0x3f3f00003f3f0000,0x3f3f3f3f00000000,0x3f3fffff00000000],[0x3fffffff00000000,0x4444444444444444,0x44444444cccccccc,0x4444cccccccccccc,0x44cc44cc44cc44cc,0x4c4c4c4c4c4c4c4c,0x4c4ccccc4c4ccccc,0x5050505050505050,
  0x50505050f0f0f0f0,0x5050f0f0f0f0f0f0,0x50f000f050f000f0,0x50f050f050f050f0,0x5500550055005500,0x55005500ff00ff00,0x5500ff005500ff00,0x5500ff00ff00ff00],[0x5500ffaa5500ffaa,0x5544554455445544,0x5550555055505550,0x5555000055550000,0x55550000ffff0000,0x5555444455554444,0x5555505055555050,0x5555550055555500,
  0x5555555500000000,0x5555555544444444,0x5555555550505050,0x5555555555005500,0x5555555555550000,0x55555555aaaaaaaa,0x5555aaaa5555aaaa,0x5555cccc5555cccc],[0x5555ffff00000000,0x55ff000055ff0000,0x55ff55ff00000000,0x5f005f005f005f00,0x5f00ff005f00ff00,0x5f5f00005f5f0000,0x5f5f5f5f00000000,0x5f5fffff00000000,
  0x7777000077770000,0x7777777700000000,0x8000800080008000,0x8080808000000000,0x8080808080808080,0x8080808088888888,0x80808080a0a0a0a0,0x80808080aaaaaaaa],[0x80808080cccccccc,0x8080888880808888,0x8080a0a08080a0a0,0x8080aaaa8080aaaa,0x8080aaaaaaaaaaaa,0x8080c0c08080c0c0,0x8080cccc8080cccc,0x8080cccccccccccc,
  0x8080f0f08080f0f0,0x8080f0f0f0f0f0f0,0x8800880000000000,0x8800880088008800,0x8800880088888888,0x88008800aa00aa00,0x88008800aaaaaaaa,0x88008800ff00ff00],[0x8800888888008888,0x8800aa008800aa00,0x8800aaaa8800aaaa,0x8800aaaaaa00aaaa,0x8800aaaaaaaaaaaa,0x8800cc008800cc00,0x8800cccc8800cccc,0x8800cccccccccccc,
  0x8800ff008800ff00,0x8800ff00aa00ff00,0x8800ff00ff00ff00,0x8880888088808880,0x8888808088888080,0x8888888800000000,0x8888888800008888,0x8888888800880088],[0x8888888880808080,0x8888888888008800,0x8888888888888888,0x888888888888aaaa,0x888888888888cccc,0x8888888888aa88aa,0x88888888a8a8a8a8,0x88888888aa88aa88,
  0x88888888aaaa8888,0x88888888aaaaaaaa,0x88888888cccccccc,0x88888888f8f8f8f8,0x88888888ff88ff88,0x888888aa888888aa,0x888888aaaaaaaaaa,0x888888cc888888cc],[0x888888cccccccccc,0x88888a8a88888a8a,0x88888a8aaaaaaaaa,0x8888a8a88888a8a8,0x8888aa888888aa88,0x8888aaaa00000000,0x8888aaaa0000aaaa,0x8888aaaa88888888,
  0x8888aaaa8888aaaa,0x8888aaaa8a8aaaaa,0x8888aaaaaa88aaaa,0x8888aaaaaaaaaaaa,0x8888c8c88888c8c8,0x8888cc888888cc88,0x8888cccc00000000,0x8888cccc0000cccc],[0x8888cccc88888888,0x8888cccc8888cccc,0x8888cccc8c8ccccc,0x8888cccccccccccc,0x8888f8f88888f8f8,0x8888ff888888ff88,0x8888ffff00000000,0x8888ffff88888888,
  0x88a888a888a888a8,0x88aa888888aa8888,0x88aa88aa00000000,0x88aa88aa00aa00aa,0x88aa88aa88888888,0x88aa88aa88aa88aa,0x88aa88aaaaaaaaaa,0x88aaaaaa88aaaaaa]],
  [[0x88aaaaaaaaaaaaaa,0x88cccccc88cccccc,0x88cccccccccccccc,0x88f888f888f888f8,0x88ff88ff00000000,0x88ff88ff88888888,0x8a00aaaa8a00aaaa,0x8a00cf008a00cf00,
  0x8a00ff008a00ff00,0x8a0aaaaa8a0aaaaa,0x8a88aaaa8a88aaaa,0x8a8a8a8a8a8a8a8a,0x8a8aaaaa0a0aaaaa,0x8a8aaaaa8a8aaaaa,0x8a8aaaaaaaaaaaaa,0x8aaaaaaa8aaaaaaa],[0x8c8c8c8c8c8c8c8c,0x8c8ccccc8c8ccccc,0x8f00ff008f00ff00,0x8f8fffff00000000,0x99999999aaaaaaaa,0x9999aaaa9999aaaa,0x9999cccc9999cccc,0x99aa99aa99aa99aa,
  0xa080a080a080a080,0xa0a00000a0a00000,0xa0a00000aaaaaaaa,0xa0a0a000a0a0a000,0xa0a0a0a000000000,0xa0a0a0a00000a0a0,0xa0a0a0a020202020,0xa0a0a0a080808080],[0xa0a0a0a0a000a000,0xa0a0a0a0a0a0a0a0,0xa0a0a0a0a0a0aaaa,0xa0a0a0a0a0a0f0f0,0xa0a0a0a0a2a2a2a2,0xa0a0a0a0a8a8a8a8,0xa0a0a0a0aaa0aaa0,0xa0a0a0a0aaaaa0a0,
  0xa0a0a0a0aaaaaaaa,0xa0a0a0a0ecececec,0xa0a0a0a0ffa0ffa0,0xa0a0a0aaa0a0a0aa,0xa0a0a0aaaaaaaaaa,0xa0a0a2a2a0a0a2a2,0xa0a0a2a2a2a2a2a2,0xa0a0a2a2aaaaaaaa],[0xa0a0a8a8a0a0a8a8,0xa0a0aaa0a0a0aaa0,0xa0a0aaaa00000000,0xa0a0aaaa0000aaaa,0xa0a0aaaaa0a0a0a0,0xa0a0aaaaa0a0aaaa,0xa0a0aaaaa2a2aaaa,0xa0a0aaaaaaa0aaaa,
  0xa0a0aaaaaaaaaaaa,0xa0a0b0b0a0a0b0b0,0xa0a0b0b0b0b0b0b0,0xa0a0b0b0f0f0f0f0,0xa0a0e0e0a0a0e0e0,0xa0a0ececa0a0ecec,0xa0a0ecececececec,0xa0a0f0a0a0a0f0a0],[0xa0a0f0f000000000,0xa0a0f0f00000f0f0,0xa0a0f0f0a0a0a0a0,0xa0a0f0f0a0a0f0f0,0xa0a0f0f0b0b0f0f0,0xa0a0f0f0f0f0f0f0,0xa0a0ffa0a0a0ffa0,0xa0a0ffa0ffa0ffa0,
  0xa0a0ffff00000000,0xa0a0ffffa0a0a0a0,0xa0aa00aaa0aa00aa,0xa0aa00aaaaaaaaaa,0xa0aaa0aaa0aaa0aa,0xa0aaaaaaa0aaaaaa,0xa0aaaaaaaaaaaaaa,0xa2a0a2a0a2a0a2a0],[0xa2a0a2a2a2a0a2a2,0xa2a0aaaaa2a0aaaa,0xa2a22222aaaaaaaa,0xa2a2a0a0a2a2a0a0,0xa2a2a2a200000000,0xa2a2a2a222222222,0xa2a2a2a22222a2a2,0xa2a2a2a222a222a2,
  0xa2a2a2a2a0a0a0a0,0xa2a2a2a2a2a0a2a0,0xa2a2a2a2a2a2a2a2,0xa2a2a2a2a2a2aaaa,0xa2a2a2a2a2aaa2aa,0xa2a2a2a2aaa2aaa2,0xa2a2a2a2aaaaa2a2,0xa2a2a2a2aaaaaaaa],[0xa2a2a2a2aeaeaeae,0xa2a2a2aaa2a2a2aa,0xa2a2aaa2a2a2aaa2,0xa2a2aaaa2222aaaa,0xa2a2aaaaa2a2a2a2,0xa2a2aaaaa2a2aaaa,0xa2a2aaaaaaaaaaaa,0xa2a2aeaea2a2aeae,
  0xa2aa22aaa2aa22aa,0xa2aaa2a2a2aaa2a2,0xa2aaa2aa22aa22aa,0xa2aaa2aaa2a2a2a2,0xa2aaa2aaa2aaa2aa,0xa2aaa2aaaaaaaaaa,0xa2aaaaaaa2aaaaaa,0xa2aea2aea2aea2ae],[0xa2f3a2a2a2f3a2a2,0xa2ffa2a2a2ffa2a2,0xa5a5a5a5aaaaaaaa,0xa5a5aaaaa5a5aaaa,0xa5a5f0f0a5a5f0f0,0xa6a6a6a6a6a6a6a6,0xa888a888a888a888,0xa8a0a8a0a8a0a8a0,
  0xa8a88888a8a88888,0xa8a8a0a0a8a8a0a0,0xa8a8a8a800000000,0xa8a8a8a888888888,0xa8a8a8a8a0a0a0a0,0xa8a8a8a8a8a8a8a8,0xa8a8a8a8aaaaaaaa,0xa8a8a8a8fcfcfcfc],[0xa8a8aaaaa8a8aaaa,0xa8a8aaaaaaaaaaaa,0xa8a8fcfca8a8fcfc,0xa8aaa8aaa8aaa8aa,0xa8aaa8aaaaaaaaaa,0xa8fca8fca8fca8fc,0xaa000000aa000000,0xaa00aa00aa00aa00,
  0xaa00aa00aaaaaaaa,0xaa00aaaaaa00aaaa,0xaa00aaaaaaaaaaaa,0xaa00eeccaa00eecc,0xaa00eecceecceecc,0xaa00ff00aa00ff00,0xaa00ff00ff00ff00,0xaa00ffff00000000],[0xaa00ffffaa00aa00,0xaa0aaa0aaa0aaa0a,0xaa0aaaaaaa0aaaaa,0xaa22aa22aa22aa22,0xaa80aa80aa80aa80,0xaa80aaaaaa80aaaa,0xaa888888aa888888,0xaa88aa8800000000,
  0xaa88aa8888888888,0xaa88aa88aa00aa00,0xaa88aa88aa88aa88,0xaa88aa88aaaaaaaa,0xaa88aa88ffccffcc,0xaa88aaaaaa00aaaa,0xaa88aaaaaa88aaaa,0xaa88aaaaaaaaaaaa],[0xaa88ff00aa88ff00,0xaa88ffccaa00ff00,0xaa88ffccaa88ffcc,0xaa8aaa8aaa8aaa8a,0xaa8aaa8aaaaaaaaa,0xaa8aaaaaaa8aaaaa,0xaaa0aaa000000000,0xaaa0aaa0a0a0a0a0,
  0xaaa0aaa0aaa0aaa0,0xaaa0aaa0aaaaaaaa,0xaaa0aaa0fff0fff0,0xaaa0aaa2aaa0aaa2,0xaaa0aaaaaa00aaaa,0xaaa0aaaaaaa0aaa0,0xaaa0aaaaaaa0aaaa,0xaaa0aaaaaaaaaaaa],[0xaaa0ff00aaa0ff00,0xaaa0ffa0aaa0ffa0,0xaaa0fff0aa00ff00,0xaaa0fff0aaa0fff0,0xaaa2aaaaaaa2aaaa,0xaaa8aaa8aaa8aaa8,0xaaa8aaaaaaa8aaaa,0xaaaa000000000000,
  0xaaaa0000aaaa0000,0xaaaa0000aaaaaaaa,0xaaaa0000ffff0000,0xaaaa00aaaaaa00aa,0xaaaa00aaaaaaaaaa,0xaaaa0a0aaaaa0a0a,0xaaaa0a0aaaaaaaaa,0xaaaa222222222222],[0xaaaa2222aaaa2222,0xaaaa2222aaaaaaaa,0xaaaa22aa22aa22aa,0xaaaa22aaaaaa22aa,0xaaaa888800000000,0xaaaa888888888888,0xaaaa8888aaaa8888,0xaaaa8888aaaaaaaa,
  0xaaaa8888ffffcccc,0xaaaa88aaaaaa88aa,0xaaaa88aaaaaaaaaa,0xaaaaa0a0aaaaa0a0,0xaaaaa2a2a2a2a2a2,0xaaaaa2a2aaaaa2a2,0xaaaaa8a8aaaaa8a8,0xaaaaaa00aaaaaa00],[0xaaaaaaaa00000000,0xaaaaaaaa000000aa,0xaaaaaaaa00000a0a,0xaaaaaaaa00002222,0xaaaaaaaa00008888,0xaaaaaaaa0000a0a0,0xaaaaaaaa0000aa00,0xaaaaaaaa0000aaaa,
  0xaaaaaaaa000a000a,0xaaaaaaaa00880088,0xaaaaaaaa00a000a0,0xaaaaaaaa00aa0000,0xaaaaaaaa00aa00aa,0xaaaaaaaa00aaaaaa,0xaaaaaaaa0202aaaa,0xaaaaaaaa0a00aaaa],[0xaaaaaaaa0a0a0a0a,0xaaaaaaaa0a0aaaaa,0xaaaaaaaa0aaa0aaa,0xaaaaaaaa0aaaaaaa,0xaaaaaaaa2200aaaa,0xaaaaaaaa22222222,0xaaaaaaaa2222aaaa,0xaaaaaaaa22aaaaaa,
  0xaaaaaaaa5555aaaa,0xaaaaaaaa55aa55aa,0xaaaaaaaa80808080,0xaaaaaaaa88008800,0xaaaaaaaa88880000,0xaaaaaaaa88888888,0xaaaaaaaa8888aaaa,0xaaaaaaaa88aa88aa],[0xaaaaaaaa8a8a8a8a,0xaaaaaaaa8a8aaaaa,0xaaaaaaaaa000a000,0xaaaaaaaaa0a0a0a0,0xaaaaaaaaa0a0aaaa,0xaaaaaaaaa0aaa0aa,0xaaaaaaaaa2a0a2a0,0xaaaaaaaaa2a2a2a2,
  0xaaaaaaaaa2a2aaaa,0xaaaaaaaaa2aaa2aa,0xaaaaaaaaa8a8a8a8,0xaaaaaaaaaa00aa00,0xaaaaaaaaaa88aa88,0xaaaaaaaaaa88aaaa,0xaaaaaaaaaaa0aaa0,0xaaaaaaaaaaa0aaaa]],
  [[0xaaaaaaaaaaa8aaa8,0xaaaaaaaaaaaa0000,0xaaaaaaaaaaaa8888,0xaaaaaaaaaaaaaaaa,0xaaaaaaaaaaaaeeee,0xaaaaaaaaaaaafafa,0xaaaaaaaaaaaaffaa,0xaaaaaaaaaaeeaaee,
  0xaaaaaaaaaafaaafa,0xaaaaaaaaaaffaaaa,0xaaaaaaaacccccccc,0xaaaaaaaaeaeaeaea,0xaaaaaaaaeeaaeeaa,0xaaaaaaaaeeeeaaaa,0xaaaaaaaaeeeeeeee,0xaaaaaaaaf0f0f0f0],[0xaaaaaaaafaaafaaa,0xaaaaaaaafafafafa,0xaaaaaaaafefefefe,0xaaaaaaaaffeeffee,0xaaaaaaaafffafffa,0xaaaaaaaaffffeeee,0xaaaaaaeeaaaaaaee,0xaaaaaafaaaaaaafa,
  0xaaaaaaff00000000,0xaaaaaaffaaaaaaaa,0xaaaaaeaeaaaaaeae,0xaaaaaeaeaeaeaeae,0xaaaaafaaaaaaafaa,0xaaaaafaf00000000,0xaaaaafafaaaaaaaa,0xaaaababaaaaababa],[0xaaaabbbb00000000,0xaaaabbbbaaaaaaaa,0xaaaaccccaaaacccc,0xaaaacccccccccccc,0xaaaaeaeaaaaaeaea,0xaaaaeeaaaaaaeeaa,0xaaaaeeaaeeaaeeaa,0xaaaaeeee00000000,
  0xaaaaeeee0000cccc,0xaaaaeeeeaaaaaaaa,0xaaaaeeeeaaaaeeee,0xaaaaeeeecccccccc,0xaaaaeeeeeeeeeeee,0xaaaaf0f0aaaaf0f0,0xaaaaf0f0f0f0f0f0,0xaaaafaaaaaaafaaa],[0xaaaafafa00000000,0xaaaafafa0000f0f0,0xaaaafafaaaaaaaaa,0xaaaafafaaaaafafa,0xaaaafafaf0f0f0f0,0xaaaafafafafafafa,0xaaaafefeaaaafefe,0xaaaaff00aa00ff00,
  0xaaaaff00aaaaff00,0xaaaaff00ff00ff00,0xaaaaffaa00000000,0xaaaaffaa0000ff00,0xaaaaffaaaa00ff00,0xaaaaffaaaaaaaaaa,0xaaaaffaaaaaaffaa,0xaaaaffaaff00ff00],[0xaaaaffaaffaaffaa,0xaaaaffeeaaaaffee,0xaaaafffaaaaafffa,0xaaaaffff00000000,0xaaaaffff55550000,0xaaaaffff8888cccc,0xaaaaffffa0a0f0f0,0xaaaaffffaa00ff00,
  0xaaaaffffaaaa0000,0xaaaaffffaaaaaaaa,0xaaaaffffaaaaeeee,0xaaaaffffaaaafafa,0xaaaaffffaaaaffaa,0xaaaaffffffff0000,0xaaaeaaaeaaaeaaae,0xaaafaaaf00000000],[0xaaafaaafaaaaaaaa,0xaaccaaccaaccaacc,0xaaccaacccccccccc,0xaaccaacceecceecc,0xaaeaaaeaaaeaaaea,0xaaeeaaaaaaeeaaaa,0xaaeeaaee00000000,0xaaeeaaee00cc00cc,
  0xaaeeaaeeaaaaaaaa,0xaaeeaaeeaaeeaaee,0xaaeeaaeecccccccc,0xaaeeaaeeeeeeeeee,0xaaeeeeeeaaeeeeee,0xaaf0aaf0aaf0aaf0,0xaaf0aaf0f0f0f0f0,0xaaf0aaf0faf0faf0],[0xaafaaaaaaafaaaaa,0xaafaaafa00000000,0xaafaaafa00f000f0,0xaafaaafaaaaaaaaa,0xaafaaafaaafaaafa,0xaafaaafaf0f0f0f0,0xaafaaafafafafafa,0xaafafafaaafafafa,
  0xaafeaafeaafeaafe,0xaaff0000aaff0000,0xaaff88ccaaff88cc,0xaaffa0f0aaffa0f0,0xaaffaa00aaffaa00,0xaaffaa00ffff0000,0xaaffaa00ffffaa00,0xaaffaaaa00000000],[0xaaffaaaa00ff0000,0xaaffaaaaaaaaaaaa,0xaaffaaaaaaffaaaa,0xaaffaaaaffff0000,0xaaffaaaaffffaaaa,0xaaffaaeeaaffaaee,0xaaffaafaaaffaafa,0xaaffaaff00000000,
  0xaaffaaff55005500,0xaaffaaff88cc88cc,0xaaffaaffa0f0a0f0,0xaaffaaffaa00aa00,0xaaffaaffaaaaaaaa,0xaaffaaffaaeeaaee,0xaaffaaffaafaaafa,0xaaffaaffaaff0000],[0xaaffaaffaaffaaaa,0xaaffaaffff00ff00,0xaaffff00aaffff00,0xaaffffff00000000,0xaaffffffaaaaaaaa,0xababffff00000000,0xacacccccacaccccc,0xacacececacacecec,
  0xae0ceeccae0ceecc,0xaeaeaeaeaeaeaeae,0xaeaeeeee0c0ccccc,0xaeaeeeeeaeaeeeee,0xaeeeaeeeaeeeaeee,0xaf00ff00af00ff00,0xaf0fffff00000000,0xaf0fffffaa00aa00],[0xafa0ff00afa0ff00,0xafa0ffa0afa0ffa0,0xafaaffaa0f00ff00,0xafaaffaaafaaffaa,0xafafaaaaaaaaaaaa,0xafafafaf00000000,0xafafafafaaaaaaaa,0xafaff0f0afaff0f0,
  0xafafffff00000000,0xafafffffa0a00000,0xafafffffa0a0a0a0,0xafafffffaaaaaaaa,0xaff0aff0aff0aff0,0xafffafff00000000,0xafffafffaaaaaaaa,0xafffffff00000000],[0xb0b0b0b0b0b0b0b0,0xb8b8f0f0b8b8f0f0,0xbab0ffb0bab0ffb0,0xbabababababababa,0xbabafafa3030f0f0,0xbabafafababafafa,0xbbbb0000bbbb0000,0xbbbbaaaaaaaaaaaa,
  0xbbbbaaaabbbbaaaa,0xbbbbbbbb00000000,0xbbbbbbbbaaaaaaaa,0xbbbbffff00000000,0xbbbbffff88880000,0xbbbbffffaaaaaaaa,0xbbffffff00000000,0xc0c00000c0c00000],[0xc0c0c0c0c0c0c0c0,0xc0c0c0c0cccccccc,0xc0c0cccccccccccc,0xc0c0f0f0f0f0f0f0,0xc4c44444c4c44444,0xc4c44444cccccccc,0xc4cc4444c4cc4444,0xc4cc44ccc4cc44cc,
  0xcc000000cc000000,0xcc00cc00cc00cc00,0xcc00cc00cccccccc,0xcc00cccccccccccc,0xcc00ff00ff00ff00,0xcc0ccc0ccc0ccc0c,0xcc0ccccccc0ccccc,0xcc4ccc4ccc4ccc4c],[0xccacccacccacccac,0xcccc000000000000,0xcccc0000cccc0000,0xcccc0000cccccccc,0xcccc0000ffff0000,0xcccc00cccccc00cc,0xcccc00cccccccccc,0xcccc0c0ccccc0c0c,
  0xcccc0c0ccccccccc,0xcccc444444444444,0xcccc444444cc4444,0xcccc4444cccc4444,0xcccc4444cccccccc,0xcccc44cc44cc44cc,0xcccc44cccccc44cc,0xcccc4c4c4c4c4c4c],[0xcccc4c4ccccc4c4c,0xcccc8888cccc8888,0xccccc0c0ccccc0c0,0xccccc4c4ccccc4c4,0xcccccc00cccccc00,0xcccccc44cccccc44,0xcccccccc00000000,0xcccccccc0c0c0c0c,
  0xcccccccc0c0ccccc,0xcccccccc44444444,0xcccccccc44cc44cc,0xcccccccc4c4c4c4c,0xcccccccccccc0000,0xcccccccccccc4444,0xcccccccccccccccc,0xcccccccccccceeee],[0xccccccccecececec,0xcccccccceecceecc,0xcccccccceeeeeeee,0xccccccccfcfccccc,0xccccccccfcfcfcfc,0xccccccccffffcccc,0xcccccceeccccccee,0xcccccececccccece,
  0xccccececccccecec,0xccccecececececec,0xcccceecccccceecc,0xcccceecceecceecc,0xcccceeeecccccccc,0xcccceeeecccceeee,0xcccceeeeeecceeee,0xcccceeeeeeeeeeee],[0xccccfcfccccccccc,0xccccfcfcccccfcfc,0xccccffccccccffcc,0xccccffffcccccccc,0xcceecceecceeccee,0xccfcccccccfccccc,0xccfcccfcccfcccfc,0xccff0000ffff0000,
  0xccffcccccccccccc,0xccffccffcccccccc,0xcecccecccecccecc,0xcecceecccecceecc,0xcecceeeececceeee,0xcececececccccccc,0xcececececececece,0xceceeeeecccccccc]],
  [[0xceceeeeececeeeee,0xcf00cf00cf00cf00,0xcf00ff00cf00ff00,0xcfccffcccccccccc,0xcfcfcccccccccccc,0xcfcfcfcf00000000,0xcfcfcfcfcccccccc,0xcfcfffff00000000,
  0xdcdcccccdcdccccc,0xdcdcdcdcdcdcdcdc,0xdd00dd00dd00dd00,0xddccddcccccccccc,0xddccddccddccddcc,0xdddd0000dddd0000,0xddddcccccccccccc,0xddddccccddddcccc],[0xdddddddd00000000,0xddddddddcccccccc,0xdf00df00df00df00,0xdfdfdfdf00000000,0xeaaaeaaaeaaaeaaa,0xeac0eac0eac0eac0,0xeaeaaaaaeaeaaaaa,0xeaeac0c0eaeac0c0,
  0xeaeaeaea00000000,0xeaeaeaeaaaaaaaaa,0xeaeaeaeac0c0c0c0,0xeaeaeaeaeaeaeaea,0xeaeaeaeaeeeeeeee,0xeaeaeaeafafafafa,0xeaeaeeeeeaeaeeee,0xeaeafafaeaeafafa],[0xeaeeeaeeeaeeeaee,0xeafaeafaeafaeafa,0xeca0eca0eca0eca0,0xeccceccceccceccc,0xececccccececcccc,0xecececec00000000,0xececececa0a0a0a0,0xececececcccccccc,
  0xecececececececec,0xececececeeeeeeee,0xececeeeeececeeee,0xececfcfcececfcfc,0xee00ee00ee00ee00,0xee00ff00ee00ff00,0xee44ff00ee44ff00,0xeeaaeeaa00000000],[0xeeaaeeaaaaaaaaaa,0xeeaaeeaacc00cc00,0xeeaaeeaaeeaaeeaa,0xeeaaeeaaeeeeeeee,0xeeaaeeaaffaaffaa,0xeeaaeeeeeeaaeeee,0xeeaaffaaeeaaffaa,0xeeaeeeaeeeaeeeae,
  0xeecc4444eecc4444,0xeecccccceecccccc,0xeeccee44eeccee44,0xeecceecceecceecc,0xeecceeeeeecceeee,0xeeccff00eeccff00,0xeeccffccaa00ff00,0xeeccffcceeccffcc],[0xeee0eee0eee0eee0,0xeeeaeeeaeeeaeeea,0xeeeceeeceeeceeec,0xeeeceeeeeeeceeee,0xeeee0000eeee0000,0xeeee4444eeee4444,0xeeeeaaaaaaaaaaaa,0xeeeeaaaaeeeeaaaa,
  0xeeeecccccccccccc,0xeeeecccceeeecccc,0xeeeee0e0eeeee0e0,0xeeeeeaeaeeeeeaea,0xeeeeeeee00000000,0xeeeeeeee0000eeee,0xeeeeeeee00ee00ee,0xeeeeeeee22222222],[0xeeeeeeee44444444,0xeeeeeeeeaaaaaaaa,0xeeeeeeeeaaaaeeee,0xeeeeeeeeaaeeaaee,0xeeeeeeeeaeaeaeae,0xeeeeeeeecccccccc,0xeeeeeeeecccceeee,0xeeeeeeeee0e0e0e0,
  0xeeeeeeeeeaeaeaea,0xeeeeeeeeecececec,0xeeeeeeeeee00ee00,0xeeeeeeeeeeaaeeaa,0xeeeeeeeeeecceecc,0xeeeeeeeeeeeeeeee,0xeeeeeeeefefefefe,0xeeeeeeeeffeeffee],[0xeeeefefeeeeefefe,0xeeeeffeeeeeeffee,0xeeeeffff00000000,0xeeeeffffaaaaaaaa,0xeeeeffffcccccccc,0xeeeeffffeeeeeeee,0xeefeeefeeefeeefe,0xeeffeeff00000000,
  0xeeffeeffaaaaaaaa,0xeeffeeffee00ee00,0xeeffeeffeeeeeeee,0xefefffff00000000,0xf0000000f0000000,0xf0000000ff00ff00,0xf000f000f000f000,0xf000f0f0f0f0f0f0],[0xf000ff00ff00ff00,0xf0f0000000000000,0xf0f00000f0f00000,0xf0f00000f0f0f0f0,0xf0f000f0f0f000f0,0xf0f000f0f0f0f0f0,0xf0f0303030303030,0xf0f03030f0f03030,
  0xf0f03030f0f0f0f0,0xf0f030f030f030f0,0xf0f030f0f0f030f0,0xf0f0505050505050,0xf0f05050f0f05050,0xf0f05050f0f0f0f0,0xf0f050f050f050f0,0xf0f050f0f0f050f0],[0xf0f0a0f0f0f0a0f0,0xf0f0b0b0b0b0b0b0,0xf0f0b0b0f0f0b0b0,0xf0f0c0f0f0f0c0f0,0xf0f0f0f000000000,0xf0f0f0f030303030,0xf0f0f0f03030f0f0,0xf0f0f0f050505050,
  0xf0f0f0f050f050f0,0xf0f0f0f0f0f000f0,0xf0f0f0f0f0f0f0f0,0xf0f0f0f0f0f0fff0,0xf0f0f0f0faf0faf0,0xf0f0f0f0fafafafa,0xf0f0f0f0fcf0fcf0,0xf0f0f0f0fcfcf0f0],[0xf0f0f0f0fcfcfcfc,0xf0f0f0f0fff0fff0,0xf0f0f3f0f0f0f3f0,0xf0f0f3f0f0f0fff0,0xf0f0f4f4f0f0f4f4,0xf0f0f4f4f4f4f4f4,0xf0f0f5f0f0f0f5f0,0xf0f0f5f0f0f0fff0,
  0xf0f0faf0f0f0faf0,0xf0f0faf0faf0faf0,0xf0f0fafaf0f0f0f0,0xf0f0fafaf0f0fafa,0xf0f0fafafafafafa,0xf0f0fcf0f0f0fcf0,0xf0f0fcf0fcf0fcf0,0xf0f0fcfcf0f0f0f0],[0xf0f0fcfcf0f0fcfc,0xf0f0fcfcfcfcfcfc,0xf0f0fdf0f0f0fdf0,0xf0f0fff0f0f0f0f0,0xf0f0fff0f0f0fff0,0xf0f0fffff0f0f0f0,0xf0faf0faf0f0f0f0,0xf0faf0faf0faf0fa,
  0xf0fcf0f0f0fcf0f0,0xf0fcf0fcf0f0f0f0,0xf0fcf0fcf0fcf0fc,0xf0ff0000f0ff0000,0xf0ff00ff00000000,0xf0fff0f0f0f0f0f0,0xf0fff0f0f0fff0f0,0xf0fff0fff0f0f0f0],[0xf2f0f2f0f2f0f2f0,0xf2f2f2f2f0f0f0f0,0xf2f2f2f2f2f2f2f2,0xf3003300ff00ff00,0xf3f0f3f0f0f0f0f0,0xf3f0f3f0f3f0f3f0,0xf3f30000f3f30000,0xf3f3f0f0f0f0f0f0,
  0xf3f3f0f0f3f3f0f0,0xf3f3f3f300000000,0xf3f3f3f3f0f0f0f0,0xf3f3ffff00000000,0xf3ff0000f3ff0000,0xf3ff33ff00000000,0xf3fff3ff00000000,0xf4f0f4f0f4f0f4f0],[0xf4f4f0f0f4f4f0f0,0xf4f4f4f4f0f0f0f0,0xf4f4f4f4f4f4f4f4,0xf5005500f5005500,0xf5005500ff00ff00,0xf500f500f500f500,0xf5f0f5f0f0f0f0f0,0xf5f0f5f0f5f0f5f0,
  0xf5f50000f5f50000,0xf5f50000ffff0000,0xf5f5555500000000,0xf5f5f0f0f0f0f0f0,0xf5f5f0f0f5f5f0f0,0xf5f5f5f500000000,0xf5f5f5f5f0f0f0f0,0xf5ff0000f5ff0000],[0xf5ff55ff00000000,0xf8f0f8f0f8f0f8f0,0xf8f8f0f0f8f8f0f0,0xf8f8f8f8f0f0f0f0,0xf8f8f8f8f8f8f8f8,0xfa00fa00fa00fa00,0xfa00ff00fa00ff00,0xfaaafaaa00000000,
  0xfaaafaaaaaaaaaaa,0xfaaafaaaf000f000,0xfaaafaaafaaafaaa,0xfaaafaaafafafafa,0xfaaafafafaaafafa,0xfaaaffaafaaaffaa,0xfac8fac8fac8fac8,0xfaeafaeafaeafaea],[0xfaf0aa00faf0aa00,0xfaf0aaf0faf0aaf0,0xfaf0f0f0faf0f0f0,0xfaf0faf0f0f0f0f0,0xfaf0faf0faf0faf0,0xfaf0ff00faf0ff00,0xfaf0fff0aa00ff00,0xfaf0fff0faf0fff0,
  0xfaf8faf8faf8faf8,0xfafa0000fafa0000,0xfafa5050fafa5050,0xfafaaaaaaaaaaaaa,0xfafaaaaafafaaaaa,0xfafaf0f0f0f0f0f0,0xfafaf0f0fafaf0f0,0xfafafaaafafafaaa],[0xfafafafa00000000,0xfafafafa0000fafa,0xfafafafa0a0a0a0a,0xfafafafa32323232,0xfafafafa50505050,0xfafafafaaaaaaaaa,0xfafafafaaaaafafa,0xfafafafaaafaaafa,
  0xfafafafababababa,0xfafafafac8c8c8c8,0xfafafafaeaeaeaea,0xfafafafaf0f0f0f0,0xfafafafafa00fa00,0xfafafafafaaafaaa,0xfafafafafaf0faf0,0xfafafafafafafafa]],
  [[0xfafafafafefefefe,0xfafafafafffafffa,0xfafafefefafafefe,0xfafafffafafafffa,0xfafaffff00000000,0xfafaffffaaaaaaaa,0xfafafffff0f0f0f0,0xfafafffffafafafa,
  0xfaff0000faff0000,0xfaffaaaafaffaaaa,0xfbfafbfafbfafbfa,0xfbfbfbfb00000000,0xfbfbfbfbaaaaaaaa,0xfbfbfbfbfafafafa,0xfbfbffff00000000,0xfcccccccfccccccc],[0xfcccfcccfcccfccc,0xfcf0f0f0fcf0f0f0,0xfcf0fcf0f0f0f0f0,0xfcf0fcf0fcf0fcf0,0xfcfc0000fcfc0000,0xfcfc3030fcfc3030,0xfcfc3c3cfcfc3c3c,0xfcfca8a8fcfca8a8,
  0xfcfccccccccccccc,0xfcfcccccfcfccccc,0xfcfcccfcfcfcccfc,0xfcfcececfcfcecec,0xfcfcf0f0f0f0f0f0,0xfcfcf0f0fcfcf0f0,0xfcfcf4f4f4f4f4f4,0xfcfcf4f4fcfcf4f4],[0xfcfcf8f8fcfcf0f0,0xfcfcfc00fcfcfc00,0xfcfcfcf0fcfcf0f0,0xfcfcfcf0fcfcfcf0,0xfcfcfcfccccccccc,0xfcfcfcfcf0f0f0f0,0xfcfcfcfcfcfccccc,0xfcfcfcfcfcfcf0f0,
  0xfcfcfcfcfcfcfcfc,0xfcff0000fcff0000,0xfdfd0000fdfd0000,0xfeeefeeefeeefeee,0xfef0fef0fef0fef0,0xfefafefafefafefa,0xfefcccccfefccccc,0xfefceeccfefceecc],[0xfefcfefcfefcfefc,0xfefefefe00000000,0xfefefefeaaaaaaaa,0xfefefefecccccccc,0xfefefefeeeeeeeee,0xfefefefef0f0f0f0,0xfefefefefafafafa,0xfefefefefefefefe,
  0xff00000000000000,0xff000000ff000000,0xff000000ff00ff00,0xff00330033003300,0xff003300ff003300,0xff003300ff00ff00,0xff00550055005500,0xff005500ff005500],[0xff005500ff00ff00,0xff005f005f005f00,0xff005f00ff005f00,0xff00f000ff00f000,0xff00ff0000000000,0xff00ff000f00ff00,0xff00ff003300ff00,0xff00ff0055005500,
  0xff00ff005f005f00,0xff00ff00aa00aa00,0xff00ff00aa00ff00,0xff00ff00ee00ee00,0xff00ff00ff00ff00,0xff00ff00ffa0ffa0,0xff00ff00ffaaffaa,0xff00ff00ffccff00],[0xff00ff00ffccffcc,0xff00ff00fff0ff00,0xff00ff00fff0fff0,0xff00ffa0ff00ffa0,0xff00ffa0ffa0ffa0,0xff00ffaaff00ff00,0xff00ffaaff00ffaa,0xff00ffaaffaaffaa,
  0xff00ffccff00ff00,0xff00ffccff00ffcc,0xff00ffccffccffcc,0xff00fff0ff00ff00,0xff00fff0ff00fff0,0xff00ffffff00ff00,0xff05ff00ff05ff00,0xff0aff0aff00ff00],[0xff0affaaff00ff00,0xff0affaaff0affaa,0xff0cff00ff0cff00,0xff0cff0cff00ff00,0xff0cff0cff0cff0c,0xff0fff00ff00ff00,0xff0fff00ff0fff00,0xff0fff0fff00ff00,
  0xff0fffff00000000,0xff0fffffff00ff00,0xff10ff10ff10ff10,0xff11ff00ff11ff00,0xff20ff20ff20ff20,0xff22ff22ff00ff00,0xff22ff22ff22ff22,0xff30ff00ff30ff00],[0xff30ff30ff00ff00,0xff30ff30ff30ff30,0xff330000ff330000,0xff33ff00ff00ff00,0xff33ff00ff33ff00,0xff33ff33ff00ff00,0xff44ff00ff44ff00,0xff44ff44ff00ff00,
  0xff44ff44ff44ff44,0xff50ff00ff50ff00,0xff50ff50ff00ff00,0xff50ff50ff50ff50,0xff550000ff550000,0xff55aa00ff55aa00,0xff55ff00ff00ff00,0xff55ff00ff55ff00],[0xff55ff44ff55ff00,0xff55ff50ff55ff00,0xff55ff5500000000,0xff55ff55ff00ff00,0xff5dff00ff5dff00,0xff5fff5f00000000,0xff80ff80ff80ff80,0xff88ff00ff88ff00,
  0xff88ff88ff00ff00,0xff88ff88ff88ff88,0xffa0ff00ffa0ff00,0xffa0ffa0ff00ff00,0xffa0ffa0ffa0ffa0,0xffa2ffa2ff00ff00,0xffa2ffa2ffa2ffa2,0xffaaaaaaaaaaaaaa],[0xffaaaaaaffaaaaaa,0xffaaff00ff00ff00,0xffaaffaa00000000,0xffaaffaa55aa55aa,0xffaaffaaaaaaaaaa,0xffaaffaaff00ff00,0xffaaffaaffa0ffa0,0xffaaffaaffaaffaa,
  0xffc0ff00ffc0ff00,0xffc0ffc0ff00ff00,0xffc0ffc0ffc0ffc0,0xffcccccccccccccc,0xffccff00ff00ff00,0xffccff00ffccff00,0xffccff88ffccff00,0xffccffcccccccccc],[0xffccffcceecceecc,0xffccffccff00ff00,0xffccffccffccff00,0xffccffccffccffcc,0xffddff00ffddff00,0xffeaffeaffeaffea,0xffeeffee00000000,0xffeeffeeaaaaaaaa,
  0xffeeffeeeeeeeeee,0xffeeffeeff00ff00,0xffeeffeeffaaffaa,0xffeeffeeffeeffee,0xfff0aaa0fff0aaa0,0xfff0f0f0f0f0f0f0,0xfff0ff00ff00ff00,0xfff0ff00fff0ff00],[0xfff0ff30ff30ff30,0xfff0ff30fff0ff30,0xfff0ffa0fff0ff00,0xfff0fff0f0f0f0f0,0xfff0fff0faf0faf0,0xfff0fff0fef0fef0,0xfff0fff0ff00ff00,0xfff0fff0fff0fff0,
  0xfff5ff00fff5ff00,0xfffafffaf0f0f0f0,0xfffafffaff00ff00,0xfffafffafffafffa,0xfffcff00fffcff00,0xfffefffefffefffe,0xffff000000000000,0xffff000000ff0000],[0xffff000033330000,0xffff000033ff0000,0xffff000055550000,0xffff000055ff0000,0xffff00005d5d0000,0xffff00005f5f0000,0xffff0000aaaa0000,0xffff0000cccc0000,
  0xffff0000cccccccc,0xffff0000dddd0000,0xffff0000f0f00000,0xffff0000f0ff0000,0xffff0000fcfc0000,0xffff0000ffff0000,0xffff0000ffff0022,0xffff0000ffff00a0],[0xffff0000ffff0202,0xffff0000ffff0a00,0xffff0000ffff0c00,0xffff0000ffff0f00,0xffff0000ffff2222,0xffff0000ffff8080,0xffff0000ffff8800,0xffff0000ffffa0a0,
  0xffff0000ffffa2a2,0xffff0000ffffaa00,0xffff0000ffffaa22,0xffff0000ffffaaa0,0xffff0000ffffaaaa,0xffff0000ffffcccc,0xffff0000ffffff00,0xffff0002ffff0002],[0xffff000affff0000,0xffff000cffff0000,0xffff0020ffff0020,0xffff0022ffff0000,0xffff0022ffff0022,0xffff0022ffff2222,0xffff0030ffff0000,0xffff0044ffff0000,
  0xffff0080ffff0080,0xffff0088ffff0000,0xffff00a0ffff0000,0xffff00a0ffff00a0,0xffff00a0ffffa0a0,0xffff00a2ffff00a2,0xffff00aaffff0000,0xffff00aaffff0022],[0xffff00aaffff00a0,0xffff00aaffff00aa,0xffff00c0ffff0000,0xffff00ccffff0000,0xffff00ccffff00cc,0xffff00eeffff0000,0xffff00f0ffff0000,0xffff00f0ffff00a0,
  0xffff00f0ffff00f0,0xffff00faffff0000,0xffff00fcffff0000,0xffff00ff00000000,0xffff00ffffff0000,0xffff0200ffff0200,0xffff0202ffff0000,0xffff0202ffff0202]],
  [[0xffff0202ffff2222,0xffff0222ffff0222,0xffff0302ffff0302,0xffff0500ffff0500,0xffff0800ffff0800,0xffff0808ffff0000,0xffff0a00ffff0000,0xffff0a00ffff0a00,
  0xffff0a00ffff0f00,0xffff0a00ffffaa00,0xffff0a02ffff0a02,0xffff0a0affff0000,0xffff0a0affff0202,0xffff0a0affff0a00,0xffff0a0affff0a0a,0xffff0aaaffff0000],[0xffff0b00ffff0b00,0xffff0c00ffff0000,0xffff0c00ffff0c00,0xffff0c00ffff0f00,0xffff0c00ffffcc00,0xffff0c0cffff0000,0xffff0c0cffff0c00,0xffff0c0cffff0c0c,
  0xffff0cccffff0000,0xffff0d00ffff0d00,0xffff0e00ffff0e00,0xffff0e0effff0000,0xffff0f0000000000,0xffff0f00f0ff0000,0xffff0f00ffff0000,0xffff0f00ffff0300],[0xffff0f00ffff0500,0xffff0f00ffff0a00,0xffff0f00ffff0c00,0xffff0f00ffff0f00,0xffff0f00ffffaf00,0xffff0f00ffffcf00,0xffff0f02ffff0f02,0xffff0f0affff0000,
  0xffff0f0affff0f00,0xffff0f0cffff0000,0xffff0f0cffff0f00,0xffff0f0f00000000,0xffff0f0ff0f0f0f0,0xffff0f0fffff0000,0xffff2020ffff2020,0xffff20a0ffff20a0],[0xffff2200ffff2200,0xffff2222ffff0000,0xffff2222ffff2222,0xffff22a2ffff22a2,0xffff22aaffff0000,0xffff22aaffff2222,0xffff2a00ffff2a00,0xffff2a22ffff2a22,
  0xffff2a2affff0000,0xffff2a2affff2222,0xffff2f22ffff2f22,0xffff3030ffff0000,0xffff30f0ffff0000,0xffff3300ffff0000,0xffff3300ffff3300,0xffff333300000000],[0xffff3333cccc0000,0xffff3333cccccccc,0xffff3333ffff0000,0xffff33ff00000000,0xffff4444ffff4444,0xffff44ccffff0000,0xffff5500ffff5500,0xffff555500000000,
  0xffff5555aaaa0000,0xffff55ff00000000,0xffff5f5f00000000,0xffff8000ffff8000,0xffff8080ffff0000,0xffff8080ffff8080,0xffff8080ffffa0a0,0xffff80a0ffff80a0],[0xffff8800ffff0000,0xffff8800ffff8800,0xffff8800ffffaa00,0xffff8800ffffcc00,0xffff8880ffff8880,0xffff8888ffff0000,0xffff8888ffff8080,0xffff8888ffff8800,
  0xffff8888ffff8888,0xffff88aaffff0000,0xffff88ccffff0000,0xffff8a00ffff8a00,0xffff8a8affff0000,0xffff8c00ffff8c00,0xffff8c8cffff0000,0xffff8f00ffff8f00],[0xffffa000ffffa000,0xffffa080ffffa080,0xffffa0a000000000,0xffffa0a05f5f0000,0xffffa0a0ffff0000,0xffffa0a0ffff00a0,0xffffa0a0ffff2020,0xffffa0a0ffff8080,
  0xffffa0a0ffffa000,0xffffa0a0ffffa0a0,0xffffa0a0ffffa2a2,0xffffa0a0ffffaaa0,0xffffa0a2ffffa0a2,0xffffa0aaffff0000,0xffffa0aaffffa0a0,0xffffa0f0ffff0000],[0xffffa0f0ffffa0a0,0xffffa200ffffa200,0xffffa2a0ffffa2a0,0xffffa2a2ffff0000,0xffffa2a2ffff2222,0xffffa2a2ffffa0a0,0xffffa2a2ffffa2a2,0xffffa800ffffa800,
  0xffffa8a0ffffa8a0,0xffffa8a8ffff0000,0xffffa8a8ffffa0a0,0xffffaa0000000000,0xffffaa0055ff0000,0xffffaa00ffff0000,0xffffaa00ffff0a00,0xffffaa00ffff8800],[0xffffaa00ffffaa00,0xffffaa00ffffaa22,0xffffaa00ffffaaa0,0xffffaa02ffffaa02,0xffffaa0affff0000,0xffffaa0affffaa00,0xffffaa20ffffaa20,0xffffaa22ffff0000,
  0xffffaa22ffff2222,0xffffaa22ffffaa00,0xffffaa22ffffaa22,0xffffaa80ffffaa80,0xffffaa88ffff0000,0xffffaa88ffffaa00,0xffffaaa0ffff0000,0xffffaaa0ffffa0a0],[0xffffaaa0ffffaa00,0xffffaaa0ffffaaa0,0xffffaaa2ffffaaa2,0xffffaaaa00000000,0xffffaaaa0000aaaa,0xffffaaaa5555aaaa,0xffffaaaa55ff0000,0xffffaaaa5f5f0000,
  0xffffaaaaaaaaaaaa,0xffffaaaadddd0000,0xffffaaaafafaaaaa,0xffffaaaaffff0000,0xffffaaaaffff0022,0xffffaaaaffff00a0,0xffffaaaaffff0202,0xffffaaaaffff0a00],[0xffffaaaaffff2020,0xffffaaaaffff2200,0xffffaaaaffff2222,0xffffaaaaffff8080,0xffffaaaaffff8800,0xffffaaaaffffa000,0xffffaaaaffffa0a0,0xffffaaaaffffa2a2,
  0xffffaaaaffffaa00,0xffffaaaaffffaa22,0xffffaaaaffffaaa0,0xffffaaaaffffaaaa,0xffffaaeeffff0000,0xffffaafaffff0000,0xffffaeaeffff0000,0xffffafa0ffffafa0],[0xffffafaaffff0000,0xffffafaaffff0f00,0xffffafaaffffafaa,0xffffb0b0ffff0000,0xffffb0b0ffffa0a0,0xffffbabaffff0000,0xffffbbaaffff0000,0xffffc080ffffc080,
  0xffffc0c0ffff0000,0xffffc0c0ffff8080,0xffffc0c0ffffc0c0,0xffffc0ccffff0000,0xffffc0f0ffff0000,0xffffc8c8ffff0000,0xffffcc00ffffcc00,0xffffcc80ffffcc80],[0xffffcc88ffff0000,0xffffcc88ffffcc00,0xffffccc0ffff0000,0xffffccc0ffffcc00,0xffffcccc00000000,0xffffcccc0000cccc,0xffffcccc3333cccc,0xffffcccc33ff0000,
  0xffffcccccccccccc,0xffffccccfcfccccc,0xffffccccffff0000,0xffffccccffff0c00,0xffffccccffff4400,0xffffccccffff8080,0xffffccccffff8800,0xffffccccffffc000],[0xffffccccffffcc00,0xffffccccffffcccc,0xffffcceeffff0000,0xffffccfcffff0000,0xffffcd00ffffcd00,0xffffceceffff0000,0xffffcf00ffffcf00,0xffffcfccffff0000,
  0xffffcfccffff0f00,0xffffcfccffffcfcc,0xffffdcdcffff0000,0xffffddccffff0000,0xffffeaeaffff0000,0xffffeca0ffffeca0,0xffffececffff0000,0xffffececffffa0a0],[0xffffececffffecec,0xffffee00ffffee00,0xffffeeaaffff0000,0xffffeeaaffffcc00,0xffffeeccffff0000,0xffffeeccffffaa00,0xffffeeccffffeecc,0xffffeeeeffff0000,
  0xffffeeeeffff2222,0xffffeeeeffffaaaa,0xffffeeeeffffcccc,0xffffeeeeffffee00,0xffffeeeeffffeeee,0xffffef00ffffef00,0xfffff000fffff000,0xfffff0f000000000],[0xfffff0f0f0f0f0f0,0xfffff0f0fcfcf0f0,0xfffff0f0ffff0000,0xfffff0f0ffffa0a0,0xfffff0f0fffff0f0,0xfffff4f4ffff0000,0xfffff8f8ffff0000,0xfffffaaaffff0000,
  0xfffffaf0ffff0000,0xfffffafaf0f0f0f0,0xfffffafaffff0000,0xfffffafafffff0f0,0xfffffafafffffafa,0xfffffcf0ffff0000,0xfffffcfc0000fcfc,0xfffffcfccccccccc]],
  [[0xfffffcfcf0f0f0f0,0xfffffcfcffff0000,0xfffffcfcfffff0f0,0xfffffcfcfffffcfc,0xfffffefeffff0000,0xffffff0000000000,0xffffff00ff00ff00,0xffffff00ff55ff00,
  0xffffff00ffccff00,0xffffff00fff0ff00,0xffffff00fffcff00,0xffffff00ffff0000,0xffffff00ffffaa00,0xffffff00ffffcc00,0xffffff00ffffee00,0xffffff00ffffff00],[0xffffff30ffff0000,0xffffffa0ffff0000,0xffffffa0ffffffa0,0xffffffaa00000000,0xffffffaaff00ff00,0xffffffaaff55ff00,0xffffffaaffff0000,0xffffffaaffffff00,
  0xffffffaaffffffaa,0xffffffcccccccccc,0xffffffccff00ff00,0xffffffccffff0000,0xffffffccffffff00,0xffffffeeffff0000,0xfffffff0f0f0f0f0,0xfffffff0ff00ff00],[0xfffffff0ffff0000,0xfffffff0fffffff0,0xfffffffaf0f0f0f0,0xffffffff00000000,0xffffffff000000a0,0xffffffff000000aa,0xffffffff000000cc,0xffffffff00000a00,
  0xffffffff00000a0a,0xffffffff00000f00,0xffffffff00008080,0xffffffff00008800,0xffffffff00008888,0xffffffff0000a0a0,0xffffffff0000aa00,0xffffffff0000aaa0],[0xffffffff0000aaaa,0xffffffff0000c0c0,0xffffffff0000cc00,0xffffffff0000cccc,0xffffffff0000eeee,0xffffffff0000fafa,0xffffffff0000fcfc,0xffffffff0000ffaa,
  0xffffffff00a000a0,0xffffffff00a0a0a0,0xffffffff00aa00aa,0xffffffff00aaaaaa,0xffffffff00cc0000,0xffffffff00cc00cc,0xffffffff00cccccc,0xffffffff00f00000],[0xffffffff00f000f0,0xffffffff00ff0000,0xffffffff0a000a00,0xffffffff0a00aa00,0xffffffff0a0a0a0a,0xffffffff0a0aaaaa,0xffffffff0c000c00,0xffffffff0c0c0000,
  0xffffffff0c0c0c0c,0xffffffff0f000f00,0xffffffff0f00ff00,0xffffffff0f0f0000,0xffffffff20202020,0xffffffff22002200,0xffffffff22222222,0xffffffff30300000],[0xffffffff30303030,0xffffffff33330000,0xffffffff44440000,0xffffffff44444444,0xffffffff50500000,0xffffffff55005500,0xffffffff55550000,0xffffffff80008000,
  0xffffffff80808080,0xffffffff8080a0a0,0xffffffff88008800,0xffffffff8800aa00,0xffffffff8800cc00,0xffffffff88808880,0xffffffff88880000,0xffffffff88888080],[0xffffffff88888888,0xffffffff8888aaaa,0xffffffff8888cccc,0xffffffff88aa88aa,0xffffffffa000a000,0xffffffffa080a080,0xffffffffa0a00000,0xffffffffa0a0a000,
  0xffffffffa0a0a0a0,0xffffffffa0a0aaa0,0xffffffffa0a0aaaa,0xffffffffa0a0f0f0,0xffffffffa200a200,0xffffffffa2a0a2a0,0xffffffffa2a2a2a2,0xffffffffa8a0a8a0],[0xffffffffa8a8a0a0,0xffffffffa8a8a8a8,0xffffffffaa000000,0xffffffffaa00aa00,0xffffffffaa00ff00,0xffffffffaa80aa80,0xffffffffaa88aa88,0xffffffffaaa0aaa0,
  0xffffffffaaaa0000,0xffffffffaaaa8888,0xffffffffaaaaaaaa,0xffffffffaaaaeeee,0xffffffffaaaafafa,0xffffffffaaaaffaa,0xffffffffaaeeaaee,0xffffffffaafaaafa],[0xffffffffaaffaaaa,0xffffffffc0c00000,0xffffffffc0c0c0c0,0xffffffffcc000000,0xffffffffcc00cc00,0xffffffffcccc0000,0xffffffffcccc0c00,0xffffffffcccc8080,
  0xffffffffcccc8800,0xffffffffcccccc00,0xffffffffcccccccc,0xffffffffd0d00000,0xffffffffdddd0000,0xffffffffeaeaeaea,0xffffffffeca0eca0,0xffffffffecececec],[0xffffffffee00ee00,0xffffffffeeaaeeaa,0xffffffffeeeeeeee,0xfffffffff0000000,0xfffffffff0f00000,0xfffffffff0f0a0a0,0xfffffffff0f0f0f0,0xfffffffffaaafaaa,
  0xfffffffffaf00000,0xfffffffffaf0aa00,0xfffffffffafafafa,0xfffffffffcfc0000,0xfffffffffcfcfcfc,0xfffffffffefefefe,0xffffffffff00ff00,0xffffffffffa0ffa0],[0xffffffffffeeffee,0xfffffffffff0fff0,0xffffffffffff0000,0xffffffffffff0f00,0xffffffffffffa0a0,0xffffffffffffaa00,0xffffffffffffaaaa,0xffffffffffffcccc,
  0xfffffffffffff0f0,0xffffffffffffff00]]
]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def level4 : Table := (3,[
[(#[0x8747ac58b4df136,0x8247ac5e54df136,0x8958106b84df1e6,0x8248106b861a1e6,0x8958104df404227,0x82481061a404227,0x8106b861a404238,0x8247d758b4df307,
  0x8246ce62950235b,0x8246ce64d61b35b,0x8856ce64d62935b,0x8247bf64d62935b,0x8246ce4df4a3404,0x89c68058b4df404,0x88c6a558b4df404,0x8956a558b4df404,
  0x89c80758b4df404,0x89580958b4df404,0x89580b58b4df404,0x89c80b58b4df404,0x89a81058b4df404,0x8958105924df404,0x8958105b64df404,0x89c64d5cd4df404],24,[
  0x808000008080000,0x828000008280000,0x828000008280000,0x68000008280000,0x604000006040000,0x680000006800000,0xa8000002180000,0xa8000000a80000,
  0xa8000000a80000,0xa8000000a80000,0x828000008280000,0xa8000008280000
]),
(#[0x8248105e24df404,0x8247d55e54df404,0x8247d75e54df404,0x82480e5e54df404,0x8958105e54df404,0x8998105e54df404,0x89c7f164d4df404,0x89c7f264d4df404,
  0x8a382364d4df404,0x89581065d4df404,0x82480f6b64df404,0x8508106b84df404,0x8958106b84df404,0x8968106b84df404,0x8a389f81f4df404,0x8248106b84e4404,
  0x8247bf6b84e5404,0x8247d758b4fb404,0x8248106b8509404,0x8247bf6b850a404,0x8247d758b53c404,0x8247ee58b53c404,0x82480f58b53c404,0x89581058b53c404],24,[
  0x228000002280000,0x228000002280000,0x828000008280000,0xa8000000a80000,0x828000000a80000,0x828000002280000,0xa40000008280000,0x828000000a80000,
  0x228000008180000,0x818000008280000,0x228000002280000,0x828000002280000
]),
(#[0x82481063058b404,0x82480f6a158b404,0x8a389f81a58b404,0x82481061a592404,0x82481061a5b6404,0x8247bf6295b6404,0x82481061a5e5404,0x82481062f5e5404,
  0x8247bf6b861a404,0x8248106b861a404,0x8958106b861a404,0x8248106b861b404,0x8248106b861c404,0x8247d26b8622404,0x8248106b8627404,0x8247d16b8629404,
  0x8247bf6b8629533],17,[
  0x228000008280000,0x828000000a80000,0x818000008280000,0x828000008280000,0x828000008280000,0x858000008280000,0x8a8000008280000,0xc10000008680000,
  0x8180000
])]
])

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def level5 : Table := (106,[
[(#[0x88b7cb64d58b40400b,0x8867d264d58b40400b,0x88b7d264d58b40400b,0x8246ce64d62840400b,0x82481058b4df404013,0x89581058b4df404013,0x8246ce64d62955e01a,0x82477764d58b4df01d,
  0x8246ce64d58b55e01d,0x82479c64d58b283022,0x8246ce69658b283022,0x8246ce64d5fc283022,0x82479c64d4df289022,0x8246ce6964df289022,0x8246ce64d556289022,0x8247ac64d58b4cc022,
  0x8247ac64d58b4de022,0x8246e564d58b4df022,0x8246ef64d58b4df022,0x82470064d58b4df022,0x82470c64d58b4df022,0x82473264d58b4df022,0x82473364d58b4df022,0x84f73364d58b4df022],24,[
  0x2a000000ca80000,0x4a2000008a00000,0xa48000102a00000,0x277088600030150,0x4a2000002410271,0x4a8000006200000,0x4a8000004a80000,0x4a8000004a80000,
  0x4a2000004a80000,0x42a000004a20000,0x42a000004a80000,0x4a8000004a80000,0x12a0000042a0000
]),
(#[0x87b73364d58b4df022,0x82477764d58b4df022,0x82478b64d58b4df022,0x82479664d58b4df022,0x82479c64d58b4df022,0x87b79c64d58b4df022,0x8247a364d58b4df022,0x8247a764d58b4df022,
  0x8247a964d58b4df022,0x8317ac64d58b4df022,0x8797ac64d58b4df022,0x8867ac64d58b4df022,0x8247e864d58b4df022,0x8247fb64d58b4df022,0x82481764d58b4df022,0x8246ce65658b4df022,
  0x8246ce66058b4df022,0x8246ce66e58b4df022,0x8246ce69458b4df022,0x8246ce69658b4df022,0x87b6ce69658b4df022,0x82479c69658b4df022,0x8246ce69758b4df022,0x83b6ce69858b4df022],24,[
  0x4860000082a0000,0x4280000042a0000,0xa28000004a80000,0x6840000042a0000,0x40c000004a80000,0xc28000104280000,0x6a100000159,0x4a8000004ac,
  0x4a8000004a8,0x428000004a8,0xa28000004a8,0x684000004a8,0x40c
]),
(#[0x8746ce69858b4df022,0x8247ac69e58b4df022,0x8246ce6aa58b4df022,0x8246ce6bb58b4df022,0x8248156ce58b4df022,0x8248166ce58b4df022,0x8246ce69858d4df022,0x8246ce6985e54df022,
  0x82479c64d5fc4df022,0x8246ce6965fc4df022,0x8247ac64d61e4df022,0x82479c64d58b556022,0x8246ce64d58b4df034,0x8246ce64d58b4df037,0x8746ce64d58b4df03c,0x87478164d58b4df03c,
  0x8748106ce58b4df03c,0x82478164d5e54df03c,0x8246ce64d58b53c03c,0x82478164d58b53c03c,0x8248106ce58b53c03c,0x8246ce64d58b53d03c,0x8246ce64d58b4df03f,0x8246ce64d58b4df040],24,[
  0xc18000104280000,0x6a000000286,0x4a8000004ac,0x428000001a8,0x4a800000428,0x3390c28000104a8,0x1a8000004a80000,0x8a8000004a80000,
  0x928000108a80000,0x8a800000216,0x108a8000008a8,0x8a2000003540928,0x4a8000004a80000
]),
(#[0x8248106ce58b4df040,0x8246ce64d58b045041,0x8246ce64d4df047041,0x8246ce64d58b4df041,0x82478164d58b4df041,0x82480c64d58b4df041,0x8248076ce58b4df041,0x82481f6ce64d4df041,
  0x82481a6ce64d58b041,0x88a6ce64d58b404043,0x8246ce64d58b404045,0x8247bf64d58b404045,0x82480c64d58b404045,0x82481f6ce64d404045,0x81a6ce64d58b404049,0x8246ce58b4df40404c,
  0x6ce64d58b4df40404d,0x8246ce64d58b057054,0x8246ce58b4df05e054,0x8246ce64d58b4df054,0x82476a64d58b4df054,0x8247f364d58b4df054,0x8248206ce58b4df054,0x8247f16ce64d4df054],24,[
  0x1a8000001a80000,0x1a8000004a80000,0x4a8000004a80000,0x2a8000002a80000,0xca8000002a80000,0xe08000001a80000,0x2a8000002a80000,0x268000002a90000,
  0x1a8000000a80000,0x1a8000008a80000,0x4a800000e800000,0x2a8000002a80000
]),
(#[0x8248006ce64d58b054,0x8246ce64d58b4df056,0x8246ce64d58b404059,0x8246ce58b4df40405e,0x8247f358b4df40405e,0x8248006ce58b40405e,0x8a37f164d4df404060,0x8a389764d4df404060,
  0x8246ce64d4df404063,0x6ce64d58b4df404064,0x8246ce64d58b4df068,0x8246ce64d58b4df069,0x8247bf64d58b4df069,0x8246ce64d58b4df06b,0x8246ce64d62940406c,0x8247bf64d62940406c,
  0x8246ce64d4df40406d,0x8246ce64d4df40406e,0x8247bf64d4df40406e,0x8246ce64d58b404072,0x8246ce64d58b404073,0x82478164d58b404073,0x82473364d58b4df07d,0x8246ce64d58b4df080],24,[
  0x1a8000002e80000,0x8a8000001a80000,0x268000006290000,0xa2000000e080000,0xa8000001a80000,0x1a8000004a80000,0x1a800000e080000,0xe1800010a180000,
  0x4a800000345,0xe08000001a8,0x1a800000268,0x41a00000268,0x1a8
]),
(#[0x8246ce64d58b404082,0x8246ce64d58b4df084,0x8246ce64d58b404086,0x8246ce64d62955e088,0x8246ce64d58b4df08f,0x82472464d58b4df08f,0x8246ce64d4df404091,0x8246ce64d58b4df093,
  0x8246ce64d58b4df094,0x8246ce64d58b4df09c,0x8246ce64d58b4df09e,0x8746ce58b4df1300a8,0x8246ce5e54df1300a8,0x8246ce58b4df1320a8,0x8246ce58b4df1d50a8,0x8246ce58b4df24a0a8,
  0x8746ce64d58b2850a8,0x8246ce64d5e52850a8,0x8246ce4df38e28b0a8,0x8746ce64d4df28c0a8,0x8246ce64d53c28c0a8,0x8746ce58b4df28d0a8,0x8246ce5e54df28d0a8,0x87464d58b4df2a20a8],24,[
  0x1a8000001a80000,0x886000301a80000,0x231039102a7,0xe8000001a8,0x4a2000004a8,0x1a8000004a8,0x8a8000004a8,0x8a8000008a8,
  0x8a800000868,0x8a8000008a8,0x8a800000868,0x8a8000008a8,0x8a8000008a8
]),
(#[0x82464d58b53c2a20a8,0x6ce64d5e54df2a30a8,0x6ce64d58b53c2a30a8,0x8246ce58b4cc38e0a8,0x8246ce58b4df38e0a8,0x8247ac58b4df38e0a8,0x8246ce5e84df38e0a8,0x8246ce58b4ee38e0a8,
  0x8746ce64d58b4cc0a8,0x8246ce64d5e54cc0a8,0x8246ce58b52e4df0a8,0x8246ce5d758b4df0a8,0x82464d60958b4df0a8,0x82464d60a58b4df0a8,0x8746ce64058b4df0a8,0x8246ce64b58b4df0a8,
  0x8246ce64c58b4df0a8,0x8436ce64d58b4df0a8,0x84e6ce64d58b4df0a8,0x8736ce64d58b4df0a8,0x8746ce64d58b4df0a8,0x8786ce64d58b4df0a8,0x8916ce64d58b4df0a8,0x87478164d58b4df0a8],24,[
  0x8a8000008a80000,0x8a0000108a80000,0x108a800000081,0x8680000008101a8,0x8a2000108620000,0xb808a0000100a8,0x8a8000008a80000,0x1a8000108a80000,
  0x8a800000098,0x928000008a8,0x8a8000008a8,0x208a8000008a8,0x17700d708a8,0x8a800000ca8
]),
(#[0x8747ac64d58b4df0a8,0x8746ce65758b4df0a8,0x8746ce69858b4df0a8,0x8748106ce58b4df0a8,0x8246ce64d58d4df0a8,0x8246ce64d5b14df0a8,0x8246ce64d5e34df0a8,0x8246ce6405e54df0a8,
  0x8246ce64d5e54df0a8,0x8746ce64d5e54df0a8,0x82478164d5e54df0a8,0x8247ac64d5e54df0a8,0x8246ce6575e54df0a8,0x8246ce6985e54df0a8,0x8248106ce5e54df0a8,0x8246ce64d5e84df0a8,
  0x8246ce64d5ff4df0a8,0x8246ce64d62d4df0a8,0x8246ce6b564d4df0a8,0x8246ce64d58b4e20a8,0x8746ce64d58b4ee0a8,0x8246ce64d5e54ee0a8,0x8246ce64d58b4fb0a8,0x8246ce64d58b5390a8],24,[
  0xa804a80001,0x1088c0000088c,0x8a8000002420928,0x8a8000008a80000,0x8a8000008a80000,0x8a8000008a80000,0xb804a80001,0x1088c0000088c,
  0x8680000039209a0,0x8a8000008a80000,0x8a8000008a80000,0x8a2000008a20000,0xca0000008a80000
]),
(#[0x8246ce64d58b53a0a8,0x8246ce64d58b53b0a8,0x8246ce64d58b53c0a8,0x8746ce64d58b53c0a8,0x82478164d58b53c0a8,0x8247ac64d58b53c0a8,0x8248106ce58b53c0a8,0x8246ce64d5e553c0a8,
  0x8246ce64d58b53d0a8,0x8246ce64d58b5430a8,0x8246ce64d58b55d0a8,0x8866ce64d58b55e0a8,0x8246ce69e58b55e0a8,0x8246ce64d61e55e0a8,0x8246ce64d62055e0a8,0x8246ce6a164d58b0a8,
  0x8746ce64d58b4df0ac,0x8246cd64d58b4df0ad,0x8246ce64d58b4df0ad,0x8246cc64d58b4df0ae,0x8246ce64d58b4df0ae,0x8246ce64d58b0ef0af,0x8246ce58b4df1310af,0x8246ce64d58b4df0af],24,[
  0x8a2000108a80000,0x8a800000189,0x8a8000008a8,0x396092800010428,0x8a2000008a80000,0x8a8000008a80000,0x1024408a20001,0x8a20001039408a2,
  0x3b9088600010399,0x8a8000008a80000,0x4a8000008a80000,0x4a8000008a80000,0x8a8000001a80000,0x1a80000
]),
(#[0x8696ce64d58b4df0af,0x8956ce64d58b4df0af,0x82480a6ce58b4df0af,0x8246ce64d5fc4df0af,0x8247f16ce64d4df0af,0x8247ca6ce64d58b0af,0x8246ce64d58b4df0b0,0x8246ce64d58b4df0b1,
  0x8246ce64d4df11e0b2,0x8246ce64d58b4cc0b2,0x8246ca64d58b4df0b2,0x8246ce64d58b4df0b2,0x8866ce64d58b4df0b2,0x8247ac64d58b4df0b2,0x8248096ce58b4df0b2,0x8247f26ce64d4df0b2,
  0x8246ce64d58b4f00b2,0x8246ce64d58b5560b2,0x8246ce64d58b55e0b2,0x8247c96ce64d58b0b2,0x8246ce64d58b4df0b3,0x8856ce64d58b4df0b3,0x8246ce64d58b4df0b4,0x8246ce64d58b4df0b5],24,[
  0xa2800000e800000,0x4a8000002a80000,0x268000002a80000,0x4a8000001a80000,0xca0000008a80000,0x4a8000008a80000,0x42800000ca00000,0x4a2000004a20000,
  0x4a8000006200000,0x4a8000006200000,0xe08000001a80000,0x488000001a80000
]),
(#[0x8246ce64d58b4df0b7,0x8246ce64d58b4df0b9,0x8246ce58b4df1330ba,0x8246ce58b4df28e0ba,0x8246ce64d58b4cb0ba,0x8246c464d58b4df0ba,0x8246ce64d58b4df0ba,0x8247ac64d58b4df0ba,
  0x8248106ce58b4df0ba,0x8246ce64d58b4ef0ba,0x8246ce64d58b4df0bb,0x8246ce64d58b4df0bc,0x8246ce64d58b4df0bd,0x8246ce64d58b4df0be,0x8246ce64d11f0fb0bf,0x8246ce58b1330fb0bf,
  0x8246ce64d58b0fb0bf,0x8248076ce58b0fb0bf,0x8247f16ce64d0fb0bf,0x8246ce64d4df11f0bf,0x8248076ce4df11f0bf,0x8247c96ce64d11f0bf,0x8246ce58b4df1330bf,0x8247f16ce4df1330bf],24,[
  0x8a8000001a80000,0x4a8000008a80000,0x8a800000ca00000,0x428000004a80000,0x4a2000001a80000,0x4a8000001a80000,0x1a8000001a80000,0x1a8000001a80000,
  0x2a8000001a80000,0x1a8000002a80000,0x2a8000002a80000,0x2a8000001a80000
]),
(#[0x7f16ce64d4df13a0bf,0x7c96ce64d58b13a0bf,0x6ce64d58b4df1530bf,0x82464d58b4df1530bf,0x8246ce64d58b18d0bf,0x8246ce64d58b1940bf,0x8246ce64d4df19c0bf,0x8246ce64d4df19e0bf,
  0x82464d58b4df1a70bf,0x8246ce64d58b2030bf,0x8246ce64d58b2060bf,0x8246ce64d58b2070bf,0x8246ce58b4df2180bf,0x8246ce58b4df21f0bf,0x8246ce58b4df2220bf,0x82464d58b4df2310bf,
  0x6ce64d58b4df2380bf,0x8246ce64d4df2610bf,0x8246ce64d4df2620bf,0x8246ce64d4df2630bf,0x8246ce64d4df2640bf,0x8246ce58b4df2680bf,0x8246ce58b4df2690bf,0x8246ce58b4df26a0bf],24,[
  0x2a8000002a80000,0x828000004280000,0x1a8000001a80000,0x1a8000004a80000,0x1a8000001a80000,0x1a8000001a80000,0x8a8000004a80000,0x1a8000001a80000,
  0x688000001a80000,0x1a8000001a80000,0x1a8000004a80000,0x1a8000001a80000
]),
(#[0x82464d58b4df26d0bf,0x6ce64d58b4df2750bf,0x82464d58b4df2790bf,0x6ce64d58b4df27a0bf,0x8246ce64d58b2840bf,0x8246ce64d58b2850bf,0x8246ce64d58b2860bf,0x8246ce64d4df2890bf,
  0x8246ce64d4df28a0bf,0x8246ce64d4df28c0bf,0x8246ce58b4df28e0bf,0x8246ce58b4df2900bf,0x82464d58b4df2a20bf,0x8246ce58b4df2a40bf,0x82464d58b4df2a60bf,0x6ce64d58b4df2a70bf,
  0x8246ce64d58b2f40bf,0x8246ce64d4df3460bf,0x8246ce58b4df38e0bf,0x8246ce58b4df38f0bf,0x8246ce64d4df4a10bf,0x8246ce64d58b4b30bf,0x8246ce64d4df4b40bf,0x8246ce64d58b4bc0bf],24,[
  0x1a8000001a80000,0x1a8000001a80000,0x4a8000001a80000,0x1a800000ca00000,0x4a8000001a80000,0x1a8000001a80000,0x4a8000001a80000,0x1a8000001a80000,
  0x1a8000001a80000,0x1a8000008a80000,0x1a8000006880000,0x1a8000001a80000
]),
(#[0x8246ce58b4df4bd0bf,0x8246ce64d58b4be0bf,0x8246ce64d58b4cc0bf,0x8246ce64d58b4cd0bf,0x8246ce64d58b4ce0bf,0x8246ce64d58b4d00bf,0x8246ce58b5024df0bf,0x8246ce64d5704df0bf,
  0x8246ce58b5714df0bf,0x8246ce64d5754df0bf,0x8246ce64d57e4df0bf,0x8246ce64d57f4df0bf,0x82464d5ac58b4df0bf,0x8246ce64158b4df0bf,0x8246ce64258b4df0bf,0x8246c464d58b4df0bf,
  0x8246c664d58b4df0bf,0x8246ca64d58b4df0bf,0x74a6ce64d58b4df0bf,0x74b6ce64d58b4df0bf,0x8246ce64d58b4df0bf,0x8696ce64d58b4df0bf,0x8746ce64d58b4df0bf,0x8796ce64d58b4df0bf],24,[
  0xe80000001a80000,0x4a800000ca00000,0xca0000004a80000,0x1a800000a280000,0x628000001a80000,0x4a8000001a80000,0x1a8000001a80000,0x1a8000004a80000,
  0x1a8000001a80000,0x1a8000001a80000,0xe80000001a80000,0x228000008a80000
]),
(#[0x8856ce64d58b4df0bf,0x8866ce64d58b4df0bf,0x8956ce64d58b4df0bf,0x82472464d58b4df0bf,0x82473364d58b4df0bf,0x82476a64d58b4df0bf,0x82478164d58b4df0bf,0x82479c64d58b4df0bf,
  0x8247bf64d58b4df0bf,0x8247cb64d58b4df0bf,0x8247f364d58b4df0bf,0x82480c64d58b4df0bf,0x8246ce65558b4df0bf,0x8246ce65658b4df0bf,0x8246ce66658b4df0bf,0x8246ce67258b4df0bf,
  0x8246ce67458b4df0bf,0x8246ce67f58b4df0bf,0x8246ce68058b4df0bf,0x8246ce68d58b4df0bf,0x8246ce69258b4df0bf,0x8246ce69658b4df0bf,0x8246ce69d58b4df0bf,0x8246ce69e58b4df0bf],24,[
  0xca000000e080000,0xe800000a280000,0xe800000006a0000,0x268000004a80000,0x61800000e080000,0x4a8000004a80000,0x4a800000e800000,0x138000002a80000,
  0x1a8000002a80000,0xe80000001a80000,0x4a8000001a80000,0xca0000001a80000
]),
(#[0x8246ce6a258b4df0bf,0x8246ce6af58b4df0bf,0x8246ce6b058b4df0bf,0x8246ce6b758b4df0bf,0x8248076ce58b4df0bf,0x8248086ce58b4df0bf,0x8a382480758b4df0bf,0x8246ce64d59a4df0bf,
  0x8246ce64d59b4df0bf,0x8246ce64d5a54df0bf,0x8246ce64d5ae4df0bf,0x8246ce64d5b84df0bf,0x8246ce64d5c34df0bf,0x8246ce64d5cc4df0bf,0x8246ce64d5e54df0bf,0x8246ce64d5ee4df0bf,
  0x8246ce64d5fc4df0bf,0x8246ce64d6144df0bf,0x8246ce64d61d4df0bf,0x8246ce64d61e4df0bf,0x8246ce64d61f4df0bf,0x8246ce64d6264df0bf,0x8246ce6ae64d4df0bf,0x8246ce6b464d4df0bf],24,[
  0x1a8000006880000,0x1a8000001a80000,0x1a8000002a80000,0x8a800000a280000,0x468000004a80000,0x2a8000002a80000,0x1a80000018c0000,0x1a8000008a80000,
  0x8a8000004a80000,0xca0000001a80000,0x4a20000018c0000,0x2a8000001a80000
])],
[(#[0x8247f16ce64d4df0bf,0x8a37f16ce64d4df0bf,0x8a38247f164d4df0bf,0x8248077f16ce4df0bf,0x8246ce64d58b4ea0bf,0x8246ce64d58b4ec0bf,0x8246ce64d58b4ed0bf,0x8246ce64d58b4ee0bf,
  0x8246ce64d58b4f70bf,0x8246ce64d58b4f90bf,0x8246ce64d58b5050bf,0x8246ce64d58b50f0bf,0x8246ce64d58b5290bf,0x8246ce64d58b53c0bf,0x8246ce64d58b5490bf,0x8246ce64d58b5560bf,
  0x8246ce64d61958b0bf,0x8246ce64d61a58b0bf,0x8246ce64d62558b0bf,0x8246ce69c64d58b0bf,0x8246ce6a064d58b0bf,0x8247c96ce64d58b0bf,0x8a37c96ce64d58b0bf,0x8a38247c964d58b0bf],24,[
  0xe08000002a80000,0x2a800000a280000,0x8a8000004a80000,0x4a2000001a80000,0x2a8000001980000,0x1a8000002a80000,0x8a8000004a80000,0x1a8000001a80000,
  0xa28000001a80000,0x1a8000004a80000,0x2a8000002a80000,0xa2800000e080000
]),
(#[0x8248077c96ce58b0bf,0x8247f17c96ce64d0bf,0x8246ce64d58b4df0c0,0x8246ce64d58b4df0c2,0x8246ce64d58b4df0c4,0x8246ce64d58b4df0cc,0x8246ce64d6294040d0,0x8246ce64d4df4040d1,
  0x8246ce64d4df4040d2,0x8246ce64d58b4040dd,0x82472464d58b4040dd,0x8246ce64d4df4040df,0x82464d6294041490ea,0x8247ac64d6291dc0ea,0x8866ce64d58b24d0ea,0x8246ce64d61e24d0ea,
  0x8866ce64d4042620ea,0x8866ce58b4042690ea,0x8246ce61e4042690ea,0x6ce64d61e4042750ea,0x8246ce64d62935b0ea,0x8247ac58b4df38e0ea,0x8246ce64d6293ce0ea,0x8246cd64d58b4040ea],24,[
  0x2a8000002a80000,0x1a8000001a80000,0x1a400000a280000,0x68800000a180000,0x1a8000001a80000,0x268000000e80000,0x988000008840000,0xca000000ca00000,
  0xca000000ca00000,0xca000000ca00000,0xaa00000c840000,0x8a200000c840000
]),
(#[0x7426ce64d58b4040ea,0x8486ce64d58b4040ea,0x8866ce64d58b4040ea,0x88a6ce64d58b4040ea,0x89c6ce64d58b4040ea,0x88b6de64d58b4040ea,0x8867ac64d58b4040ea,0x8247ca64d58b4040ea,
  0x88b7cb64d58b4040ea,0x8867d264d58b4040ea,0x88b6ce65958b4040ea,0x8866ce69e58b4040ea,0x88b6ce6a258b4040ea,0x8246ce64d5904040ea,0x8246ce64d6174040ea,0x8246ce64d61e4040ea,
  0x8866ce64d61e4040ea,0x8247ac64d61e4040ea,0x8247d264d61e4040ea,0x8246ce69e61e4040ea,0x8246ce64d6204040ea,0x8246ce64d6244040ea,0x8246ce64d6284040ea,0x8696ce64d6294040ea],24,[
  0xca0000004860000,0xca800000ca00000,0x8a000000ea00000,0x2190c080001,0x8a80000082a,0xca8000002a0,0xca800000ca0,0xc8400000ca0,
  0x10ca000000ca0,0x2a0000003510c08,0x48600000ca00000,0x4a200000ca00000,0x1610c880001
]),
(#[0x82470f64d6294040ea,0x82471864d6294040ea,0x82476a64d6294040ea,0x8247bb64d6294040ea,0x8246ce68d6294040ea,0x8247f26ce64d4040ea,0x82464d60a58b4df0ea,0x82479b64d58b4df0ea,
  0x8747ac64d58b4df0ea,0x8247ac64d5e54df0ea,0x8247ac64d58b53c0ea,0x8866ce64d58b5480ea,0x8246ce69e58b5480ea,0x8246ce64d61e5480ea,0x8856ce64d58b4040ee,0x8246ce64d58b4040ef,
  0x8956ce64d58b4040ef,0x82480a6ce58b4040ef,0x8246ce64d6264040ef,0x8247f16ce64d4040ef,0x82479b6ce64d58b0ef,0x8246ce64d58b4040f0,0x8246ce64d58b4040f1,0x8246ce64d58b4040f3],24,[
  0x8a000008880000,0x34108880001,0x2b30c8400010288,0x82a000004a20000,0x82a0000082a0000,0x82a0000082a0000,0xca000000ca00000,0xe0800000ca00000,
  0xa28000001a80000,0x2a8000002a80000,0x268000002a80000,0x488000001a80000,0x1a80000
]),
(#[0x8746ce64d58b4040f3,0x8246ce64d58b4040f4,0x8696ce64d58b4040f4,0x8246ce64d58b4040f6,0x8246ce64d58b4040fa,0x8246ce64d40411f0fb,0x8248076ce40411f0fb,0x7f16ce64d40413a0fb,
  0x6ce64d58b4041530fb,0x82464d58b4041530fb,0x8246ce64d58b1790fb,0x8246ce64d58b1820fb,0x8246ce64d40419e0fb,0x8246ce64d58b1dd0fb,0x8246ce64d58b1e60fb,0x8246ce64d58b1eb0fb,
  0x8246ce58b40421a0fb,0x8246ce58b40421f0fb,0x8246ce58b4042220fb,0x82464d58b4042310fb,0x6ce64d58b4042380fb,0x8246ce64d58b24d0fb,0x8246ce64d58b24e0fb,0x8246ce64d58b2510fb],24,[
  0x1a8000008a80000,0x1a800000e800000,0x1a8000001a80000,0x2a8000002a80000,0x8a0000002a00000,0x1a8000001a80000,0x1a8000001a80000,0x1a8000001a80000,
  0x8a8000002680000,0x1a8000001a80000,0x4a8000001a80000,0x268000001a80000
]),
(#[0x8246ce64d4042620fb,0x8246ce64d4042630fb,0x8246ce64d4042640fb,0x8246ce58b4042690fb,0x8246ce58b40426a0fb,0x82464d58b4042790fb,0x8246ce64d40428a0fb,0x8246ce64d40428c0fb,
  0x8246ce58b40428e0fb,0x8246ce58b4042900fb,0x82464d58b4042a20fb,0x6ce64d58b4042a30fb,0x8246ce58b4042a40fb,0x82464d58b4042a60fb,0x6ce64d58b4042a70fb,0x8246ce64d58b2ec0fb,
  0x8246ce64d58b3390fb,0x8246ce64d4043460fb,0x8246ce64d58b35b0fb,0x8246ce64d58b38a0fb,0x8246ce64d58b38b0fb,0x8246ce58b40438e0fb,0x8246ce58b40438f0fb,0x8246ce64d58b3c20fb],24,[
  0x1a8000001a80000,0x1a8000004a80000,0x1a8000001a80000,0x268000001a80000,0x1a8000001a80000,0x1a8000001a80000,0x1a8000002680000,0x1a8000001a80000,
  0x1a8000001a80000,0x4a8000004a20000,0x268000004a80000,0x268000002680000
]),
(#[0x8246ce64d58b3c30fb,0x8246ce64d58b3cd0fb,0x8246ce64d58b3e70fb,0x8246ce64d4a14040fb,0x8246ce64d4b44040fb,0x8246ce58b4bd4040fb,0x8246ce58b5024040fb,0x82464d58b50e4040fb,
  0x8246ce64d5704040fb,0x8246ce58b5714040fb,0x8246ce64d5754040fb,0x8246ce64d5794040fb,0x8246ce64d57a4040fb,0x8246ce64d5824040fb,0x8246ce64d5874040fb,0x82464d5ac58b4040fb,
  0x8246ce63e58b4040fb,0x8246ce64758b4040fb,0x8246c264d58b4040fb,0x7446ce64d58b4040fb,0x8246ce64d58b4040fb,0x8696ce64d58b4040fb,0x8746ce64d58b4040fb,0x8856ce64d58b4040fb],24,[
  0x4a2000002680000,0x688000004a80000,0x1a8000001a80000,0x1a8000002680000,0x1a8000001a80000,0x1a8000006280000,0x688000004a80000,0x1a8000001a80000,
  0x1a8000001a80000,0x1a8000001a80000,0xe80000001a80000,0xe08000008a80000
]),
(#[0x8866ce64d58b4040fb,0x8956ce64d58b4040fb,0x82472464d58b4040fb,0x82473364d58b4040fb,0x82476a64d58b4040fb,0x82478164d58b4040fb,0x82479c64d58b4040fb,0x8247bf64d58b4040fb,
  0x8247cb64d58b4040fb,0x8247f364d58b4040fb,0x82480c64d58b4040fb,0x8246ce65058b4040fb,0x8246ce65958b4040fb,0x8246ce66658b4040fb,0x8246ce67258b4040fb,0x8246ce67458b4040fb,
  0x8246ce67f58b4040fb,0x8246ce68058b4040fb,0x8246ce68d58b4040fb,0x8246ce69258b4040fb,0x8246ce69658b4040fb,0x8246ce69d58b4040fb,0x8246ce69e58b4040fb,0x8246ce6a258b4040fb],24,[
  0xa2800000ca00000,0x6a000000e80000,0x26800000e800000,0xe08000002680000,0x4a8000002a80000,0xca0000002a80000,0x2a8000002a80000,0x1a8000004380000,
  0x1a8000002a80000,0x4a800000e800000,0x1a8000004a80000,0x2a800000ca00000
]),
(#[0x8246ce6af58b4040fb,0x8246ce6b058b4040fb,0x8246ce6b158b4040fb,0x8246ce6b758b4040fb,0x8248076ce58b4040fb,0x8a382480758b4040fb,0x8246ce64d5904040fb,0x8246ce64d5964040fb,
  0x8246ce64d59f4040fb,0x8246ce64d5a04040fb,0x8246ce64d5a54040fb,0x8246ce64d5ae4040fb,0x8246ce64d5b84040fb,0x8246ce64d5c34040fb,0x8246ce64d5cc4040fb,0x8246ce64d5e54040fb,
  0x8246ce64d5ee4040fb,0x8246ce64d5fc4040fb,0x8246ce64d6144040fb,0x8246ce64d61d4040fb,0x8246ce64d61e4040fb,0x8246ce64d6264040fb,0x8246ce6ae64d4040fb,0x8246ce6b464d4040fb],24,[
  0x1a8000001a80000,0x1a8000001380000,0xa28000002a80000,0x18c00000ca00000,0x268000002680000,0x2a8000002680000,0x18c000001a80000,0x8a8000002a80000,
  0x4a8000001a80000,0x1a8000002680000,0x26800000ca00000,0x2a8000001a80000
]),
(#[0x8247f16ce64d4040fb,0x8a37f16ce64d4040fb,0x8a38247f164d4040fb,0x8248077f16ce4040fb,0x8246ce64d58b40e0fb,0x8246ce64d58b41c0fb,0x8246ce64d58b4270fb,0x8246ce64d58b42a0fb,
  0x8246ce64d58b4720fb,0x8246ce64d58b4730fb,0x8246ce64d58b48a0fb,0x8246ce64d58b4950fb,0x8246ce64d58b4a80fb,0x8246ce64d58b5330fb,0x8246ce64d58b5470fb,0x8246ce64d58b5480fb,
  0x8246ce64d58b5520fb,0x8246ce64d5ec58b0fb,0x8246ce64d5ed58b0fb,0x8246ce64d5f658b0fb,0x8246ce69064d58b0fb,0x8246ce69564d58b0fb,0x8247996ce64d58b0fb,0x8a382479964d58b0fb],24,[
  0xe08000002a80000,0x2a800000a280000,0x1a4000001a80000,0x1a800000e080000,0x1a8000002a80000,0x2a8000001a40000,0xe08000001a80000,0x1a8000001a80000,
  0x1a8000001a80000,0x4a800000a280000,0x2a8000002680000,0xa28000002a80000
]),
(#[0x8248077996ce58b0fb,0x8247f17996ce64d0fb,0x8246ce64d58b4040fd,0x8246ce64d58b404102,0x82464d58b4df40410d,0x8246ce64d58b404110,0x8246ce64d58b4df112,0x8247ac64d58b53c113,
  0x8246ce64d58b404114,0x8866ce64d58b404118,0x8246ce64d61e404118,0x8246ce64d58b4df119,0x8246ce64d58b40411a,0x8246ce64d58b40411b,0x82465f58b4df404125,0x82468058b4df404125,
  0x82464d58b4df473125,0x89787b6ce64d4df125,0x8246ce64d58b4df126,0x8246ce64d4df404127,0x89764d4df40413a12b,0x82468058b4df40412b,0x82480758b4df40412b,0x8247f164d4df40412b],24,[
  0x2a8000002a80000,0x49800000a280000,0x4a80000006a0000,0x82a00000e080000,0xca2000008a80000,0x1a800000ca20000,0x262000001a80000,0xac000000ac0000,
  0xe88000000ac0000,0x268000004a80000,0x6a0000082a0000,0x6a0000005a0000
]),
(#[0x8246ce64d58b40412c,0x82464d58b4df40412e,0x8247ac58b4df388136,0x82468058b4df404136,0x8746ce58b4df404136,0x8246ce5e54df404136,0x89f87b6ce58b4df136,0x8246ce64d58b4df137,
  0x6cd64d58b4df40413a,0x89c64d58b4df40413a,0x6ce64d5b84df40413a,0x72d6ce64d4df40413a,0x7f16ce64d4df40413a,0x7f26ce64d4df40413a,0x7fa6ce64d4df40413a,0x8016ce64d4df40413a,
  0x81f6ce64d4df40413a,0x89772e64d4df40413a,0x8a37f164d4df40413a,0x8977f364d4df40413a,0x8976ce65c4df40413a,0x8976ce6724df40413a,0x8976ce6b74df40413a,0x8077f16ce4df40413a],24,[
  0x6a000004a80000,0x1009080002,0x8a8000100a80000,0x1008a800010000,0x4a8000008a80000,0x8a8000008a80000,0x1a8000002a80000,0x4a2000002a80000,
  0x2aa000004a80000,0xa20000002a80000,0xa2800000a280000,0xa28000008a80000,0x2a8000008a80000
]),
(#[0x8976ce64d4f140413a,0x8976ce64d4f740413a,0x88b6ce65958b40413a,0x88b6ce6a258b40413a,0x8077c96ce58b40413a,0x8976ce64d62540413a,0x7f17c96ce64d40413a,0x8077996ce58b4df13a,
  0x8976ce64d6004df144,0x89564d58b4df404146,0x82464d61a58b404146,0x82464d5ed58b4df146,0x82464d58b4df404147,0x82464d58b4df40414b,0x82464d58b4df40414c,0x82464d58b4df40414e,
  0x6ce64d58b4df40414f,0x82464d58b4df404150,0x6ce64d58b4df404153,0x82464d58b4df404153,0x8076ce58b4df404153,0x82480758b4df404153,0x7f16ce64d4df404153,0x8247f164d4df404153],24,[
  0xa18000008a80000,0x8a8000008a80000,0x8a8000002a80000,0x2a8000002a80000,0x82a00000c840000,0x82a0000082a0000,0x6a0000006a0000,0xa8000000e80000,
  0x62000001a80000,0x828000002280000,0xe80000004680000,0x2a8000006800000
]),
(#[0x8246ce64d5e54df155,0x8246ce64d58b4df156,0x8246ce6b464d4df156,0x8246ce64d58b4df157,0x8246ce64d614404158,0x8246ce64d58b404159,0x8246ce6b464d404159,0x8246ce64d58b40415a,
  0x82464d58b4df40415b,0x8246ce58b4df40415c,0x82464d58b4df40415d,0x6ce6b464d4df40415e,0x8246ce64d58b53c15f,0x8246ce64d58b55e15f,0x8246ce64d58b4df160,0x8246ce6a064d58b160,
  0x8246ce64d58b4df161,0x8246ce64d4df404163,0x8246ce6a064d404163,0x8246ce64d4df404164,0x8246ce58b4df404165,0x82464d58b4df404166,0x6ce6a064d58b404167,0x8246ce64d58b404169],24,[
  0x1a8000008a80000,0x1a8000001a80000,0x1a8000002a80000,0x1a8000001a80000,0xa08000008220000,0x2a8000008220000,0xa20000008a80000,0x628000004a80000,
  0x1a8000001a80000,0x1a8000001a80000,0x822000001a80000,0x1a8000002a80000
]),
(#[0x82464d58b4df40416b,0x8246ce64d58b4df16f,0x8246ce64d58b404171,0x8246ce64d58b4df174,0x8246ce64d4df404176,0x8246ce64d58b4df17b,0x8246ce58b4df38e17f,0x8736ce64d58b4df17f,
  0x8746ce64d58b4df17f,0x8246ce64d5e34df17f,0x8246ce64d5e54df17f,0x8246ce64d58b53a17f,0x8246ce64d58b53c17f,0x8246ce64d58b4df180,0x8246ce64d58b4df181,0x8246ce64d58b194182,
  0x8246ce64d4df19e182,0x8246ce64d58b4df182,0x82480c64d58b4df182,0x8248076ce58b4df182,0x8246ce6ae64d4df182,0x8246ce6b464d4df182,0x8247f16ce64d4df182,0x8246ce69c64d58b182],24,[
  0x1a8000000890000,0x1a8000001a80000,0x1a8000001a80000,0x1a8000001a80000,0x1a8000008a80000,0x1a8000008a80000,0x1a8000008a80000,0x1a8000001a80000,
  0x1a8000001a80000,0x2a8000002a80000,0x2a8000001a80000,0x1a8000002a80000
]),
(#[0x8246ce6a064d58b182,0x8247c96ce64d58b182,0x82481058b4df404184,0x8246ce58b4df404185,0x8246ce5a54df404186,0x8246ce64d58b4df187,0x8246ce64d58b40418b,0x8246ce64d58b40418f,
  0x8846ce64d58b404192,0x8856ce64d58b404192,0x8246ce64d5c3404192,0x8246ce64d612404192,0x8246ce64d614404192,0x8246ce64d61e404192,0x8246ce64d58b404193,0x8246ce64d58b404194,
  0x82480c64d58b404194,0x8246ce6ae64d404194,0x8246ce6b464d404194,0x8247f16ce64d404194,0x8246ce64d58b404196,0x8246ce64d4df4041a0,0x8246ce64d4df4041a1,0x82464d58b4df38a1ab],24,[
  0x2a8000002a80000,0xa08000008e80000,0x2a8000002680000,0x262000001a80000,0xe08000001a80000,0x1a80000018c0000,0xca0000002680000,0x1a8000001a80000,
  0x1a8000002a80000,0x2a8000002a80000,0x2a8000002a80000,0x8a0000002680000
])],
[(#[0x8246ce58b4df38a1ab,0x82464d58b4df4041ab,0x82464d5a54df4041ab,0x8246ce5a54df4041ab,0x8246ce58b4df4041ac,0x6ce6ae64d4df4041ad,0x6ce6b464d4df4041ad,0x7f16ce64d4df4041ad,
  0x6ce69c64d58b4041ad,0x6ce6a064d58b4041ad,0x6ce64d58b4df4041b1,0x82464d62a58b4df1b2,0x8246ce64d58b4df1b2,0x8246ce64d58b4df1b3,0x8246ce64d6294df1b3,0x8246ce58b4df1bd1b4,
  0x6ce64d58b4df1c01b4,0x8246ce64d58b4cc1b4,0x82464d62b58b4df1b4,0x8246ce64d58b4df1b4,0x89c6ce64d58b4df1b4,0x8247ac64d58b4df1b4,0x8246ce6bd58b4df1b4,0x8246ce64d61e4df1b4],24,[
  0xa8000001a80000,0x228000008600000,0x1a8000001a80000,0x2a8000002a80000,0x2a8000001a80000,0x8a8000004280000,0x4a2000004a80000,0x8a800000c840000,
  0xca0000004a80000,0x4a8000008a80000,0x42800000ea00000,0xca000000ca00000
]),
(#[0x8246ce64d58b5011b4,0x8246ce64d58b5291b4,0x8246ce64d58b55e1b4,0x8246ce64d61a58b1b4,0x8246ce64d58b4df1b5,0x8246ce64d6264df1b5,0x8246ce64d58b4df1b6,0x8246ce64d62558b1b6,
  0x8246ce64d58b4df1b7,0x8246ce64d58b4df1b8,0x8246ce64d58b4df1b9,0x8246ce64d6144df1b9,0x8246ce64d58b4df1ba,0x8246ce64d58b4df1bb,0x8246ce64d61a58b1bb,0x8246ce64d58b4df1bc,
  0x8246ce64d58b4041be,0x82464d58b4df4041bf,0x6ce64d58b4df4041c0,0x6ce6bd58b4df4041c0,0x6ce64d61e4df4041c0,0x6ce64d6264df4041c0,0x6ce64d58b4df4041c1,0x6ce64d58b4df4041c2],24,[
  0x4a8000004a20000,0xa28000004a20000,0x4a2000001a80000,0x4a8000004a80000,0x4a8000001a80000,0x8a8000001a80000,0x268000004a80000,0x1a800000a280000,
  0x82800000c200000,0xca0000001a80000,0x26800000ca00000,0x1a8000001a80000
]),
(#[0x6ce64d6144df4041c2,0x6ce64d58b4df4041c3,0x6ce64d58b4df4041c4,0x6ce64d61a58b4041c4,0x6ce64d58b4df4041c5,0x8246ce64d58b4041c6,0x6ce64d58b4df4041c8,0x8246ce64d58b4df1cb,
  0x8246ce64d58b4df1cc,0x8246ce64d5c34041cd,0x8246ce64d58b4041ce,0x8246ce64d58b4041cf,0x8245ac58b4df21f1d1,0x8246ce58b4df21f1d1,0x8246ce58b4df2a41d1,0x82464d5ac58b4b71d1,
  0x8246ce64d58b4b71d1,0x82464d5ac58b4df1d1,0x8248105ac58b4df1d1,0x82464d5d058b4df1d1,0x82464d60a58b4df1d1,0x8246ce64d58b4df1d1,0x82472464d58b4df1d1,0x8247ac64d58b4df1d1],24,[
  0x1a8000002680000,0xa28000001a80000,0x1a8000001a80000,0x1a8000001a80000,0x18c000001a80000,0x1a8000001a80000,0x8a8000008a80000,0x8a0000104a80000,
  0xca000000072,0x9a0000008a8,0x7208a2000108a8,0xe8000004a80000,0x4280000
]),
(#[0x8248106ce58b4df1d1,0x8246b864d5ac4df1d1,0x82464d5ac58b4fd1d1,0x8246ce64d58b4fd1d1,0x8246ce64d58b4df1d2,0x8246ce64d58b4df1d3,0x82464d5ac58b4df1d4,0x8246ce64d58b4df1d4,
  0x8246ce58b4df1e61d5,0x8246ce5754df4041d5,0x8245d058b4df4041d5,0x8246ce58b4df4041d5,0x82481058b4df4041d5,0x8246ce5e84df4041d5,0x8247ac6ce58b4df1d5,0x8246ce58b4df4041d6,
  0x8246ce58b4df4041d7,0x8246ce58b4df4041d8,0x8246ce64d58b4df1d9,0x8246ce64d58b4df1da,0x8246ce64d61b4041de,0x8246ce64d58b4df1df,0x8246ce64d5754df1e0,0x8246ce64d58b4df1e0],24,[
  0x868000001a80000,0x4a2000008a20000,0x4a8000004a80000,0x4a8000001a80000,0xa28000008a80000,0x268000008a80000,0x268000002a00000,0x268000009280000,
  0x268000002680000,0x1a8000004a80000,0x1a80000060c0000,0x1a8000006280000
]),
(#[0x8246ce64d58b4df1e3,0x8246ce64d58b4df1e4,0x8246ce58b21f2061e6,0x6ce64d58b2382061e6,0x8246ce64d58b2061e6,0x8956ce64d58b2061e6,0x8246ce6b058b2061e6,0x8246ce64d58b2071e6,
  0x8246ce64d58b2111e6,0x6ce58b4df23821f1e6,0x8246ce5754df21f1e6,0x8245ac58b4df21f1e6,0x8246ce58b4df21f1e6,0x8956ce58b4df21f1e6,0x82481058b4df21f1e6,0x8246ce6b84df21f1e6,
  0x8246ce61a58b21f1e6,0x8246ce58b4df2221e6,0x82464d58b4df2351e6,0x8246ce64d4df2351e6,0x6ce64d58b4df2381e6,0x6ce6b058b4df2381e6,0x6ce64d61a58b2381e6,0x6ce64d58b4df2451e6],24,[
  0x4a8000008a80000,0x1a8000008a80000,0xa28000001a80000,0x1a8000001a80000,0x8a8000001a80000,0x8a800000a280000,0xa28000008a80000,0xc2000000a800000,
  0x1a800000a280000,0xe00000008220000,0x1a8000001a80000,0x1a800000a280000
]),
(#[0x8246ce64d4df2621e6,0x8246ce64d4df2641e6,0x8246ce58b4df2691e6,0x6ce64d58b4df2751e6,0x82464d58b4df2791e6,0x6ce64d58b4df27a1e6,0x8246ce58b4df27d1e6,0x6ce64d58b4df2801e6,
  0x8246ce64d58b2861e6,0x8246ce64d58b2871e6,0x6ce64d58b4df2a31e6,0x8246ce58b4df2a51e6,0x6ce64d58b4df2a71e6,0x6ce64d58b4df2a81e6,0x8246ce64d58b3121e6,0x8246ce58b4df38e1e6,
  0x8246ce58b4df48e1e6,0x6ce64d58b4df4991e6,0x8246ce64d4df4a11e6,0x8246ce64d58b4b61e6,0x8246ce64d58b4b81e6,0x8246ce64d58b4be1e6,0x8246ce64d58b4bf1e6,0x8246ce64d58b4cc1e6],24,[
  0x4a8000001a80000,0x1a8000001a80000,0x1a8000001a80000,0x1a8000001a80000,0x1a800000ca00000,0x1a8000001a80000,0x1a8000001a80000,0x1a8000001a80000,
  0x1a8000001a80000,0x4a8000006880000,0xe80000004a80000,0xca0000001a80000
]),
(#[0x8246ce64d58b4d11e6,0x8246ce64d58b4d91e6,0x8246ce58b5024df1e6,0x8246ce58b5034df1e6,0x6ce64d58b5084df1e6,0x8248106b85734df1e6,0x8246ce64d5754df1e6,0x8246ce64d57e4df1e6,
  0x8246ce64d5804df1e6,0x82464d5ac58b4df1e6,0x8246ce5c558b4df1e6,0x82464d5ca58b4df1e6,0x82464d5d058b4df1e6,0x6ce64d5d158b4df1e6,0x82464d62b58b4df1e6,0x8246ce64358b4df1e6,
  0x8246ce64658b4df1e6,0x6ce66964d58b4df1e6,0x74b6ce64d58b4df1e6,0x8246ce64d58b4df1e6,0x82e6ce64d58b4df1e6,0x8406ce64d58b4df1e6,0x8446ce64d58b4df1e6,0x8506ce64d58b4df1e6],24,[
  0x1a800000ca00000,0x8a800000a280000,0x960000301a80000,0x2000300398,0x1a800000628,0x1a8000004a8,0x1a8000001a8,0x1a8000001a8,
  0x4a8000001a8,0x1a8000008a8,0x1a8000001a8,0x1a800000e80,0xa28000008a8
]),
(#[0x8556ce64d58b4df1e6,0x8676ce64d58b4df1e6,0x8696ce64d58b4df1e6,0x8746ce64d58b4df1e6,0x8826ce64d58b4df1e6,0x8856ce64d58b4df1e6,0x8866ce64d58b4df1e6,0x8946ce64d58b4df1e6,
  0x8956ce64d58b4df1e6,0x82472464d58b4df1e6,0x82473364d58b4df1e6,0x82476a64d58b4df1e6,0x82478164d58b4df1e6,0x82479c64d58b4df1e6,0x8247bf64d58b4df1e6,0x8247cb64d58b4df1e6,
  0x8247f364d58b4df1e6,0x8957f564d58b4df1e6,0x82480c64d58b4df1e6,0x89581064d58b4df1e6,0x8246ce65258b4df1e6,0x8246ce65458b4df1e6,0x8246ce66158b4df1e6,0x8246ce67058b4df1e6],24,[
  0x1a8000001a80000,0x8a800000e800000,0xe08000001a80000,0x8a800000ca00000,0xe800000a280000,0xe800000006a0000,0x4a8000004a80000,0x61800000e080000,
  0x428000004a80000,0xa80000104a80000,0x1a800000020,0x4a800000e80,0x1a8
]),
(#[0x8246ce67258b4df1e6,0x8246ce67a58b4df1e6,0x8246ce68058b4df1e6,0x8246ce68b58b4df1e6,0x8246ce68d58b4df1e6,0x8246ce69658b4df1e6,0x8246ce69958b4df1e6,0x8246ce69e58b4df1e6,
  0x8246ce6a258b4df1e6,0x8246ce6af58b4df1e6,0x8246ce6b058b4df1e6,0x8956ce6b058b4df1e6,0x8246ce6b758b4df1e6,0x8246ce6b958b4df1e6,0x8248076ce58b4df1e6,0x8246ce64d5a54df1e6,
  0x8246ce64d5c34df1e6,0x8246ce64d5e54df1e6,0x8246ce64d5ef4df1e6,0x8246ce64d5fc4df1e6,0x8246ce64d6144df1e6,0x8246ce64d61e4df1e6,0x8246ce64d6264df1e6,0x8246ce6b464d4df1e6],24,[
  0x1a8000001380000,0x1a8000001a80000,0x4a800000e800000,0xca0000001a80000,0x1a8000002a80000,0xa28000001a80000,0x1a8000004a80000,0x468000002a80000,
  0x8a80000018c0000,0x4a800000a040000,0xca0000008a80000,0x1a8000004a20000
]),
(#[0x8956ce6b864d4df1e6,0x8247f16ce64d4df1e6,0x8957f56ce64d4df1e6,0x8246ce64d58b4e41e6,0x8246ce64d58b4e91e6,0x8246ce64d58b4ee1e6,0x8246ce64d58b4f61e6,0x8246ce64d58b4f71e6,
  0x8246ce64d58b4fc1e6,0x8246ce64d58b5001e6,0x8246ce64d58b5091e6,0x8246ce64d58b5251e6,0x8246ce64d58b5291e6,0x8246ce64d58b53c1e6,0x8246ce64d58b5561e6,0x8246ce64d61058b1e6,
  0x8246ce64d61958b1e6,0x8246ce64d61a58b1e6,0x8956ce64d61a58b1e6,0x82481064d61a58b1e6,0x8246ce6b061a58b1e6,0x8246ce64d62558b1e6,0x8246ce6a064d58b1e6,0x8247c96ce64d58b1e6],24,[
  0x200c200001,0x288000002a8,0x4a800000a28,0x1a8000004a2,0x8a800000198,0x1a8000004a8,0x4a8000001a8,0x4a8000008a8,
  0x1a8000008a8,0x10a2800000a28,0xa28000000300a68,0x1a8000004a80000,0x2a80000
]),
(#[0x8246ce6b864d61a1e6,0x8247f56ce64d61a1e6,0x8246ce64d58b4df1e7,0x8246ce64d58b4df1e8,0x8246ce64d58b4df1e9,0x8246ce64d58b4df1ea,0x8246ce64d58b2071eb,0x8246ce58b4df21f1eb,
  0x8246ce58b4df2221eb,0x6ce64d58b4df2381eb,0x8246ce64d58b4df1eb,0x8956ce64d58b4df1eb,0x8247f364d58b4df1eb,0x8246ce6af58b4df1eb,0x8246ce6b058b4df1eb,0x8246ce6b758b4df1eb,
  0x8248076ce58b4df1eb,0x8247f16ce64d4df1eb,0x8246ce64d61958b1eb,0x8246ce64d61a58b1eb,0x8246ce64d62558b1eb,0x8247c96ce64d58b1eb,0x8246ce64d58b4df1ec,0x8246ce64d58b4df1ee],24,[
  0x300c200001,0x1a800000288,0x1a8000001a8,0x1a8000001a8,0x1a8000008a8,0x1a8000001a8,0x4a800000a28,0x1a8000001a8,
  0x2a8000001a8,0x1a8000002a8,0x4a800000a28,0xa28000002a8,0x4a8
]),
(#[0x8246ce64d58b4df1f0,0x8246ce64d58b4df1f4,0x8246ce64d58b4df1f5,0x8246ce64d58b4df1f6,0x8246ce64d58b4df1f8,0x8246ce64d58b2111f9,0x8246ce58b4df21f1f9,0x6ce64d58b4df2381f9,
  0x6ce64d58b4df2451f9,0x8246ce64d5754df1f9,0x82464d5ac58b4df1f9,0x8246ce64d58b4df1f9,0x8946ce64d58b4df1f9,0x8956ce64d58b4df1f9,0x8246ce6b058b4df1f9,0x8246ce64d61058b1f9,
  0x8246ce64d61a58b1f9,0x8246ce64d58b4df1fa,0x8246ce64d58b4df1fb,0x8246ce64d58b4df1fc,0x8246ce58b4df4041fd,0x8246ce5c34df4041fd,0x6ce64d58b4df4041fe,0x6ce64d5c34df4041fe],24,[
  0x1a8000002680000,0x1a8000001a80000,0x1a8000001a80000,0x1a8000008a80000,0x628000001a80000,0x1a8000001a80000,0xa28000008a80000,0x8a8000001a80000,
  0x1a800000a280000,0x1a8000001a80000,0x24c000002680000,0x18c000001a80000
]),
(#[0x8246ce58b4df404200,0x8246ce58b4df404201,0x8246ce64d58b55e204,0x8246ce64d58b4df205,0x8246ce64d58b404208,0x8246ce64d58b404209,0x8246ce64d58b40420a,0x8246ce64d58b40420c,
  0x8246ce58b4df404212,0x8246ce64d58b4df213,0x8246ce64d58b4df215,0x8246ce58b4df40421d,0x8246ce58b4df40421e,0x82458b4df40423521f,0x6ce5754df40423821f,0x6ce58b4df40423821f,
  0x81058b4df40423821f,0x6ce61a58b40423821f,0x6ce58b4df40424521f,0x8246ce58b4df24d21f,0x8246ce58b4df25b21f,0x8246ce4df40426421f,0x6ce58b4df40427521f,0x6ce58b4df40427a21f],24,[
  0x1a8000008a80000,0x1a4000008a20000,0x4a2000004a80000,0x4a8000004a80000,0xe08000002680000,0x268000001a80000,0x822000002680000,0x8a800000a280000,
  0xa28000002a00000,0x8a8000008a80000,0x8a8000008a80000,0x8a8000008a80000
]),
(#[0x6ce58b4df40428021f,0x8246ce58b4df30e21f,0x8246ce58b4df34c21f,0x8246ce58b4df35b21f,0x8246ce58b4df36921f,0x8246ce58b4df38a21f,0x8246ce58b4df39321f,0x8246ce58b4df3e221f,
  0x6ce58b4df49940421f,0x8246ce4df4a140421f,0x8245ac5754df40421f,0x8246ce5754df40421f,0x8956ce5754df40421f,0x8248105754df40421f,0x8246ce5764df40421f,0x8246ce57b4df40421f,
  0x8246ce5804df40421f,0x8246ce5814df40421f,0x8246ce5844df40421f,0x8246ce58a4df40421f,0x6ce5be58b4df40421f,0x6ce66958b4df40421f,0x8246ce58b4df40421f,0x8406ce58b4df40421f],24,[
  0x8a8000008a80000,0xca0000008a80000,0x8a8000002680000,0x8a8000008a80000,0xe08000008a80000,0xa2800000a280000,0xa4800000a280000,0x8a8000002680000,
  0xa28000002680000,0xa28000002680000,0x8a8000008a80000,0x8a8000008a80000
]),
(#[0x8446ce58b4df40421f,0x8506ce58b4df40421f,0x8676ce58b4df40421f,0x8696ce58b4df40421f,0x8746ce58b4df40421f,0x8946ce58b4df40421f,0x8956ce58b4df40421f,0x8246df58b4df40421f,
  0x82472458b4df40421f,0x82473358b4df40421f,0x82473f58b4df40421f,0x82474758b4df40421f,0x82476a58b4df40421f,0x82478158b4df40421f,0x82479c58b4df40421f,0x8247bf58b4df40421f,
  0x8247cb58b4df40421f,0x8247ef58b4df40421f,0x8247f358b4df40421f,0x8957f558b4df40421f,0x82480c58b4df40421f,0x82481058b4df40421f,0x89581058b4df40421f,0x8248106b84df40421f],24,[
  0xa28000008a80000,0xaa8000008a80000,0x8a8000008a80000,0xa8000000a280000,0x6a000002680000,0x2a0000002a00000,0x26800000e800000,0xe08000002680000,
  0x8a0000002a80000,0x428000002680000,0x2a0000002a80000,0x2400a800001,0x260
]),
(#[0x8246ce58b4e440421f,0x8246ce58b4ee40421f,0x8246ce58b4f640421f,0x8246ce58b4f740421f,0x8246ce58b4fc40421f,0x8246ce58b50440421f,0x8246ce58b50940421f,0x8246ce58b52540421f,
  0x8246ce58b52940421f,0x8246ce58b53c40421f,0x8246ce58b55640421f,0x8246ce61a57540421f,0x8246ce61b57540421f,0x82461a5ac58b40421f,0x8246ce61058b40421f,0x8246ce61958b40421f,
  0x8246ce61a58b40421f,0x8956ce61a58b40421f,0x82481061a58b40421f,0x8246ce61b58b40421f,0x8246ce62558b40421f,0x8246ce6a058b40421f,0x8247c96ce58b40421f,0x8246ce6b861a40421f],24,[
  0x26200000a280000,0x258000008a80000,0x2a8000008a80000,0x8a800000a280000,0x8a8000008a80000,0xa28000006280000,0xa2800000a180000,0x8a8000008a80000,
  0xa2800000a280000,0x3900a680001,0x26800000258,0x10268000002a8,0x3900c20
])],
[(#[0x8247f56ce61a40421f,0x8246ce61a5ed58b21f,0x8246ce58b4df404220,0x8246ce58b4df404221,0x6ce58b4df404238222,0x8246ce5754df404222,0x8246ce58b4df404222,0x8956ce58b4df404222,
  0x8247f358b4df404222,0x8246ce61958b404222,0x8246ce61a58b404222,0x8246ce62558b404222,0x8247c96ce58b404222,0x8246ce58b4df404223,0x8246ce58b4df404224,0x8246ce58b4df404225,
  0x8246ce58b4df404226,0x8248105734df404227,0x82481058b4df404227,0x8956ce64d4df404227,0x8246ce6b04df404227,0x8248106b84df404227,0x8246ce64d61a404227,0x8246ce58b4df404228],24,[
  0xa28000002880000,0x8a8000001a80000,0x628000001a80000,0xa28000001a80000,0x1a8000004a80000,0x4a800000a280000,0x1a8000002a80000,0xe80000001380000,
  0xb40000202680000,0xa80000000400050,0x400c200001,0x1086200000e00,0x4a8000000500868
]),
(#[0x6ce64d58b4df40422b,0x8246ce64d58b4df22c,0x8246ce58b4df40422d,0x8246ce6b84df40422e,0x64d58b4df404238235,0x82464d58b4df404235,0x89564d58b4df404235,0x8246b058b4df404235,
  0x82464d61a58b404235,0x8246ce64d61a404235,0x8246ce64d4df404236,0x82464d58b4df404237,0x8246b864d4df404237,0x6ce64d58b4df25b238,0x6ce58b4df40427d238,0x6ce64d58b4df30e238,
  0x6ce64d58b4df339238,0x6ce64d58b4df34c238,0x6ce64d58b4df353238,0x6ce64d58b4df35b238,0x6ce64d58b4df38a238,0x6ce58b4df40438e238,0x6ce64d58b4df393238,0x6ce64d58b4df3bf238],24,[
  0x1a8000001a80000,0x628000006280000,0x822000000620000,0x8a2000008280000,0x288000000a80000,0x860000001a80000,0x1a8000008600000,0x1a8000001a80000,
  0x1a8000001a80000,0x4a2000002680000,0x268000004a80000,0x1a8000001a80000
]),
(#[0x6ce64d58b4df3e2238,0x6ce58b4df48e404238,0x6ce64d4df4a1404238,0x6ce58b5714df404238,0x8106b85734df404238,0x6ce64d5754df404238,0x6ce64d5764df404238,0x6ce64d5794df404238,
  0x6ce64d57e4df404238,0x6ce5b458b4df404238,0x6ce64658b4df404238,0x6ce64d58b4df404238,0x72464d58b4df404238,0x73364d58b4df404238,0x76a64d58b4df404238,0x78164d58b4df404238,
  0x79c64d58b4df404238,0x7bf64d58b4df404238,0x7cb64d58b4df404238,0x7f364d58b4df404238,0x80c64d58b4df404238,0x6ce65258b4df404238,0x6ce65c58b4df404238,0x6ce66158b4df404238],24,[
  0x8a8000001a80000,0x1a8000006880000,0x6802400a600003,0x62800000060,0x1a800000268,0x1a8000001a8,0x1a8000001a8,0x6a000000e8,
  0x26800000e80,0xe0800000268,0x4a8000002a8,0x1a8000002a8,0x4a8000001a8
]),
(#[0x6ce67058b4df404238,0x6ce67258b4df404238,0x6ce68b58b4df404238,0x6ce68d58b4df404238,0x6ce69658b4df404238,0x6ce6af58b4df404238,0x6ce6b058b4df404238,0x6ce6b758b4df404238,
  0x6ce64d58b4e4404238,0x6ce64d58b4ee404238,0x6ce64d58b4f1404238,0x6ce64d58b4f6404238,0x6ce64d58b4f7404238,0x6ce64d58b500404238,0x6ce64d58b504404238,0x6ce64d58b505404238,
  0x6ce64d58b509404238,0x6ce64d58b525404238,0x6ce64d58b529404238,0x6ce64d58b53c404238,0x6ce64d58b556404238,0x6ce64d61058b404238,0x6ce64d61958b404238,0x6ce64d61a58b404238],24,[
  0x138000001a80000,0xe80000001a80000,0x1a8000004a80000,0x1a8000001a80000,0x262000001a80000,0x1a8000004a80000,0x1a8000001980000,0x2a8000002a80000,
  0x1a800000a280000,0x8a8000004a80000,0x8a8000001a80000,0xa28000001a80000
]),
(#[0x81064d61a58b404238,0x6ce6b061a58b404238,0x6ce64d62558b404238,0x6ce6a064d58b404238,0x7c96ce64d58b404238,0x6ce6b864d61a404238,0x7f56ce64d61a404238,0x6ce64d61a5ed58b238,
  0x6ce64d58b4df404239,0x6ce64d58b4df40423b,0x82481058b4df40423d,0x6ce64d58b4df40423e,0x6ce64d58b4df40423f,0x6ce64d58b4df404240,0x8246ce64d4df404241,0x8246ce58b4df404242,
  0x8246ce64d4df404243,0x6ce64d5754df404245,0x6ce64d58b4df404245,0x6ce6b058b4df404245,0x6ce64d61058b404245,0x6ce64d61a58b404245,0x6ce64d58b4df404246,0x8246ce58b4df404248],24,[
  0x600a680001,0x4a800000a28,0x102a8000002a8,0x288000000600c20,0xe8000000a280000,0xaa0000008a80000,0x1a8000001a80000,0x428000001a80000,
  0x428000001a80000,0x1a8000006280000,0x8a8000001a80000,0x1a800000a280000,0x1a80000
]),
(#[0x6ce64d58b4df404249,0x8246ce64d58b4df24f,0x8246ce64d58b4be250,0x8246ce64d58b4df250,0x8246ce64d58b4df252,0x8246ce64d58b4df253,0x8246ce64d58b4df254,0x8246ce64d4df265255,
  0x6ce64d58b4df27b255,0x8246ce64d58b4cc255,0x82464d58b50e4df255,0x8246ce64d58b4df255,0x8846ce64d58b4df255,0x8856ce64d58b4df255,0x8866ce64d58b4df255,0x8247bf64d58b4df255,
  0x8246ce69e58b4df255,0x8246ce64d6124df255,0x8246ce64d6144df255,0x8246ce64d61e4df255,0x8246ce64d58b4df256,0x8246ce64d58b4df257,0x8246ce64d58b4df258,0x8246ce64d58b4df259],24,[
  0x4a2000001a80000,0x4a800000e800000,0x8a8000002680000,0x1a8000002680000,0x6a0000001a80000,0x1a8000001a80000,0xe08000001a80000,0xe0800000ca00000,
  0x1a800000ca00000,0xca0000002680000,0xe08000001a80000,0x1a8000001a80000
]),
(#[0x8246ce64d58b4df25c,0x64d58b50e4df40425d,0x6ce64d58b4df40425d,0x6ce64d58b4df404276,0x8246ce64d58b404277,0x8246ce58b4df404278,0x6ce64d58b4df40427b,0x7bf64d58b4df40427b,
  0x6ce64d6124df40427b,0x6ce64d6144df40427b,0x6ce64d61e4df40427b,0x6ce64d58b4df40427c,0x6ce64d58b4df404281,0x8246ce64d58b4df2b5,0x8246ce64d58b4042b8,0x8246ce64d4df4042ba,
  0x8246ce64d58b4df2c4,0x8246ce64d58b4df2c5,0x8246ce5e84df4042c6,0x8246ce64d58b4042c8,0x8246ce58b4df4042ca,0x8246ce58b4df4042cb,0x82473264d58b4df2da,0x82473364d58b4df2da],24,[
  0x1a8000001a80000,0x1a8000001a80000,0x1a800000c020000,0xe08000001a80000,0x268000001a80000,0xe0800000ca00000,0x1a8000001a80000,0x1a8000001a80000,
  0x1a8000004a80000,0x1a8029802380003,0x1a8000000e3,0x1a800000268,0x41a000001a8
]),
(#[0x82479c64d58b4df2da,0x8246ce66e58b4df2da,0x8246ce69658b4df2da,0x8246ce64d5b24df2da,0x8246ce64d5fc4df2da,0x8246ce64d58b4ee2da,0x8246ce64d58b5562da,0x8246ce64d58b4df2df,
  0x8246ce64d58b4042e1,0x8246ce64d58b4df2e3,0x8246ce58b4df38e2e9,0x8246ce58b52e4df2e9,0x8746ce64d58b4df2e9,0x8246ce64d5e54df2e9,0x8246ce64d58b53c2e9,0x8246ce64d58b4df2ea,
  0x8246ce64d58b4df2eb,0x8246ce64d4df4b42ec,0x8246ce58b4df4bd2ec,0x8246ce64d58b4df2ec,0x8246ce67458b4df2ec,0x8248076ce58b4df2ec,0x8246ce64d5b84df2ec,0x8247f16ce64d4df2ec],24,[
  0x1a8000004a80000,0x1a8000004a80000,0x4a2000004a80000,0x1a8000001a80000,0x1a8000001a80000,0x1a8000001a80000,0x8a8000008a80000,0x1a8000008a80000,
  0x1a8000001a80000,0x1a8000001a80000,0x2a8000002a80000,0x2a8000002a80000
]),
(#[0x8246ce64d58b4ee2ec,0x8247c96ce64d58b2ec,0x8536ce64d58b4042f2,0x8866ce64d58b4042f2,0x8246ce64d5c14042f2,0x8246ce64d5c34042f2,0x8246ce64d61e4042f2,0x8246ce64d58b4042f3,
  0x8246ce64d4043462f4,0x8246ce58b40438e2f4,0x8246ce58b40438f2f4,0x8246ce64d58b4042f4,0x8246ce67f58b4042f4,0x8246ce68058b4042f4,0x8248076ce58b4042f4,0x8246ce64d5cc4042f4,
  0x8247f16ce64d4042f4,0x8247996ce64d58b2f4,0x84e6ce64d58b4df2fe,0x8746ce64d58b4df2fe,0x8246ce64d58b53c2fe,0x82464d58b4f84df2ff,0x8246ce64d58b4df2ff,0x82473e64d58b4df2ff],24,[
  0x2a8000004a20000,0xca0000001a80000,0x18c000001a80000,0x1a800000ca00000,0x268000001a80000,0x1a8000002680000,0x1a8000002a80000,0x2a8000002a80000,
  0x2a8000002a80000,0x8a8000008a80000,0x1a8000008a80000,0x2a8000001a80000
]),
(#[0x82480c64d58b4df2ff,0x8246ce64d5b54df2ff,0x8246ce6b464d4df2ff,0x8246ce6a064d58b2ff,0x8246ce64d58b4df301,0x8246ce64d58b404303,0x8246ce58b5024df307,0x8246ce64d58b4df307,
  0x8246ce58b4df404308,0x8246ce58b4df404309,0x8246ce64d58b4df30a,0x82464d5ac58b4df30b,0x8246ce64d58b4df30b,0x8246ce64d58b4df30d,0x8246ce58b5024df30e,0x8246ce58b5034df30e,
  0x6ce64d58b5084df30e,0x8246ce64d58b4df30e,0x8506ce64d58b4df30e,0x8956ce64d58b4df30e,0x8246ce67058b4df30e,0x8246ce67258b4df30e,0x8246ce6b058b4df30e,0x8246ce64d58b4ee30e],24,[
  0x2a8000002a80000,0x2a8000002a80000,0x1a8000001a80000,0x7008280001,0x268000004a8,0x1a800000268,0x1a8000001a8,0xa28000001a8,
  0x1a8000008a8,0xa28000001a8,0x1a800000a28,0x1a800000138,0x4a2
]),
(#[0x8246ce64d61a58b30e,0x8246ce64d58b4df30f,0x8246ce64d58b4df310,0x8246ce58b4df404313,0x6ce64d58b4df404314,0x8246ce64d58b4df315,0x8246ce64d58b4df316,0x8246ce64d58b404317,
  0x8246ce64d58b4df318,0x8246ce629502404322,0x8246ce64d61b404322,0x8246ce64d627404322,0x8856ce64d629404322,0x8247bf64d629404322,0x8246ce64d62940f322,0x8246ce64d62942b322,
  0x8246ce64d6294ff322,0x8246ce64d629533322,0x8246ce64d62955e322,0x8696ce64d62955e322,0x82476a64d62955e322,0x8246ce64d58b556325,0x8246ce64d58b55e325,0x82470c64d58b4df329],24,[
  0x1a800000a280000,0x8a8000001a80000,0x8a0000001a80000,0x2a0000004280000,0x60c000308840000,0x300a900b90185,0xf102c501a50248,0x11101b502480002,
  0x2f501c50a0c0003,0x3650a0c00030141,0x886000302f10301,0x3015103310283,0x161034102b30886,0x211035908840002,0x3610383088a0003,0x3970886000301c1,
  0x884000602410391,0x2103a700470041,0xa040005002703a1,0x3a1003104030051,0x6a000000061,0x4a800000620
]),
(#[0x82473364d58b4df329,0x82479c64d58b4df329,0x8246ce66058b4df329,0x8246ce69658b4df329,0x8246ce64d5fc4df329,0x8246ce64d58b4ee329,0x8246ce64d58b4fe329,0x8246ce64d58b556329,
  0x8246ce64d58b4df32d,0x8246ce64d58b4df32f,0x8247c96ce64d58b32f,0x8246ce64d58b4df330,0x8246ce58b4df38e336,0x8246ce5d758b4df336,0x8746ce64d58b4df336,0x8246ce64d5e54df336,
  0x8246ce64d58b53c336,0x8246ce64d58b4df337,0x8246ce64d58b4df338,0x8246ce64d58b4df339,0x8246ce66658b4df339,0x8248076ce58b4df339,0x8247f16ce64d4df339,0x8246ce64d58b505339],24,[
  0x4a80000042a0000,0x4a8000004a80000,0x4a2000004a80000,0x4a8000004a80000,0x4a2000001a80000,0x4a8000004a20000,0x8a8000008680000,0x8a8000008a80000,
  0x8a8000008a80000,0x1a8000001a80000,0x2a8000002a80000,0x4a2000002a80000
]),
(#[0x8247c96ce64d58b339,0x8246ce64d61a40433a,0x8246ce64d62940433a,0x8246ce64d4df40433b,0x8247c96ce64d40433b,0x8246ce64d4df40433c,0x8246ce64d58b40433f,0x8556ce64d4df404344,
  0x8956ce64d4df404344,0x8246ce64d509404344,0x8246ce64d61a404344,0x8246ce64d4df404345,0x8246ce4df40438e346,0x8246ce4df40438f346,0x8246ce64d4df404346,0x8246ce67f4df404346,
  0x8246ce6804df404346,0x8248076ce4df404346,0x8246ce64d50f404346,0x8247c96ce64d404346,0x8247996ce64d4df346,0x8246ce58b4df404348,0x8246ce64d58b4df34f,0x8246ce64d58b4df351],24,[
  0xa08000102a80000,0xa1800000193,0x68800000688,0x4a8000001a8,0xa2800000a28,0xa2800000a28,0x268000001a8,0x1a800000268,
  0x1a8000002a8,0x2a8000002a8,0x2a8000002a8,0x1a800000e80,0x4a2
]),
(#[0x8246ce64d58b4df352,0x8246ce64d58b4ee354,0x8246ce64d58b55e354,0x8246ce64d58b4df357,0x8246ce64d58b4df358,0x8246ce64d58b4df35a,0x8246ce58b4df38e35b,0x8246ce64d4df4a135b,
  0x8246ce64d58b4be35b,0x8246ce64d58b4c035b,0x8246ce64d58b4d135b,0x8246ce64d58b4dc35b,0x8246ce58b5024df35b,0x8246ce64d5864df35b,0x82464d5ac58b4df35b,0x6ce64d5bc58b4df35b,
  0x82464d5bd58b4df35b,0x6ce64d5bf58b4df35b,0x82464d62b58b4df35b,0x8246c564d58b4df35b,0x8246ce64d58b4df35b,0x8476ce64d58b4df35b,0x8486ce64d58b4df35b,0x8596ce64d58b4df35b],24,[
  0x6a0000008a80000,0x4a2000006200000,0xca0000004a20000,0x9108a00001,0xe8000000e80,0xca000000ca0,0x800e2000010ca0,0x8a000010e800000,
  0x4a2000000c4,0x4a200000ca0,0xca000000ca0,0xca0000004a2,0xca000000ca0
]),
(#[0x8696ce64d58b4df35b,0x86d6ce64d58b4df35b,0x8746ce64d58b4df35b,0x8856ce64d58b4df35b,0x8866ce64d58b4df35b,0x8956ce64d58b4df35b,0x8246d964d58b4df35b,0x8246ee64d58b4df35b,
  0x82470064d58b4df35b,0x82471364d58b4df35b,0x82471664d58b4df35b,0x82472464d58b4df35b,0x82473364d58b4df35b,0x82474e64d58b4df35b,0x82476a64d58b4df35b,0x82477264d58b4df35b,
  0x82477464d58b4df35b,0x82477764d58b4df35b,0x82478164d58b4df35b,0x82479c64d58b4df35b,0x8247bf64d58b4df35b,0x8247cb64d58b4df35b,0x8247f364d58b4df35b,0x82480c64d58b4df35b],24,[
  0x8a000010e800000,0xf208a0000100e2,0xa00ca00001,0xea000000ca0,0x4a200000c82,0x4a2000004a2,0xe2000006a0,0xca0000004a2,
  0x4a200000e80,0x4a2000006a0,0x106a0000004a2,0x6a0000000b00720,0x4a2000006a40000
]),
(#[0x8246ce66358b4df35b,0x8246ce66458b4df35b,0x8246ce67258b4df35b,0x8246ce68058b4df35b,0x8246ce68558b4df35b,0x8246ce68758b4df35b,0x8246ce68d58b4df35b,0x8246ce68e58b4df35b,
  0x8246ce69658b4df35b,0x8246ce69e58b4df35b,0x8246ce6a258b4df35b,0x8246ce6b058b4df35b,0x8246ce6b758b4df35b,0x8248076ce58b4df35b,0x8246ce64d5914df35b,0x8246ce64d5a14df35b,
  0x8246ce64d5a54df35b,0x8246ce64d5ab4df35b,0x8246ce64d5b14df35b,0x8246ce64d5b24df35b,0x8246ce64d5c34df35b,0x8246ce64d5d54df35b,0x8246ce64d5e54df35b,0x8246ce64d5fc4df35b],24,[
  0x4a2000004a20000,0x384000004320000,0xca0000003a00000,0x6a000000e800000,0xca0000006a00000,0xca0000006a00000,0x4a2000006840000,0x68400000c840000,
  0xc84000004620000,0x29908a00001,0x486000006a0,0x2c908a00001048a,0x6a00000
])],
[(#[0x8246ce64d6144df35b,0x8246ce64d61e4df35b,0x8246ce64d6264df35b,0x8246ce64d6294df35b,0x82477764d6294df35b,0x8246ce6b464d4df35b,0x8247f16ce64d4df35b,0x8246ce64d58b4e335b,
  0x8246ce64d58b4ee35b,0x8246ce64d58b4f535b,0x8246ce64d58b4f735b,0x8246ce64d58b4ff35b,0x8246ce64d58b52935b,0x8246ce64d58b53c35b,0x8246ce64d58b54a35b,0x8246ce64d58b55635b,
  0x8246ce64d58b55e35b,0x82477764d58b55e35b,0x8246ce64d62955e35b,0x8246ce64d61a58b35b,0x8246ce64d62558b35b,0x8246ce6a064d58b35b,0x8247c96ce64d58b35b,0x8247d26ce64d62935b],24,[
  0xca000000ca00000,0x684000006a00000,0x3b10c860001,0x4a2000006a0,0x4a200000a20,0x492000004a2,0x104a200000620,0xa20000001a908a0,
  0x620000006a00000,0x886000104220000,0xea0000003b1,0x6a0000004a2,0x682000004a2
]),
(#[0x88b8246ce64d62935b,0x8246ce64d58b4df35c,0x8246ce64d58b4df35d,0x8246ce64d58b4df35e,0x8246ce64d58b4df35f,0x8246ce64d58b4df360,0x82471664d58b4df360,0x8247cb64d58b4df360,
  0x8246ce66458b4df360,0x8246ce6a258b4df360,0x8246ce64d6264df360,0x8246ce64d58b4df361,0x8246ce64d58b4df362,0x8246ce64d58b4df363,0x8246ce64d5a54df363,0x8246ce64d58b4df364,
  0x8246ce64d58b4df365,0x6ce64d5bc58b4df366,0x8246ce64d58b4df366,0x8486ce64d58b4df366,0x8866ce64d58b4df366,0x8247ac64d58b4df366,0x8246ce66358b4df366,0x8246ce69e58b4df366],24,[
  0x4a800000c860000,0x4a2000002680000,0x268000006a00000,0x2a8000002680000,0x2a8000002a80000,0x2a4000002680000,0x4a2000004a80000,0x4a8000004620000,
  0x4a8000004a20000,0xca0000004a80000,0x42800000ca00000,0xca000000ca00000
]),
(#[0x8246ce64d61e4df366,0x8246ce64d58b55e366,0x8246ce64d58b4df367,0x8246ce64d58b4df368,0x8246ce64d58b4df36a,0x8246ce64d58b4df36b,0x8246ce64d58b4df36c,0x82464d5bd58b4df36d,
  0x6ce64d5bf58b4df36d,0x8246ce64d58b4df36d,0x8476ce64d58b4df36d,0x8856ce64d58b4df36d,0x82471364d58b4df36d,0x82472464d58b4df36d,0x8247bf64d58b4df36d,0x8246ce64d6144df36d,
  0x8246ce64d58b4df36e,0x8246ce64d58b4df36f,0x8246ce64d58b4df370,0x8246ce64d58b4df371,0x8246ce64d58b4df372,0x8246ce64d58b4df373,0x8246ce64d58b4df374,0x8246ce64d4df404375],24,[
  0x62000000ca00000,0x1a4000001a80000,0x268000006a00000,0x268000004a20000,0x268000002680000,0xe08000002680000,0xe8000002680000,0x26800000e080000,
  0x1a8000001a80000,0x584000002640000,0x8a0000005a00000,0x2a0000004280000
]),
(#[0x8246ce64d58b4df376,0x8246ce64d61e55e37a,0x8246ce64d58b4df382,0x8246ce64d58b4df385,0x8247ac64d58b4df38c,0x8246ce64d58b40438d,0x8246ce64d58b4df396,0x8246e564d58b4df39b,
  0x82473364d58b4df39b,0x8248107ac58b4df39b,0x8246ce64d58b4df39e,0x8246ce6a258b4df39e,0x8246ce64d58b4df39f,0x8246ce67558b4df39f,0x8246ce69e58b4df39f,0x8248106ce58b4df39f,
  0x8246ce64d58b4ee39f,0x8246ce64d58b53c39f,0x8246ce64d58b53d39f,0x8246ce64d58b4df3a0,0x8246ce58b4df4043a1,0x8246ce58b4df4043a2,0x82481058b4df4043a3,0x8246ce64d58b4df3a5],24,[
  0x8a2000301a40000,0x1d703810377,0x1a8000001a8,0x8a800000c88,0x4a8000004a8,0x3960928000104a8,0x4a2000004a80000,0x1a8000001a80000,
  0x1a800000ca00000,0x8a8000004a20000,0x1a8000004a20000,0x2a8000008a80000,0x1a80000028c0000
]),
(#[0x8246ce64d58b4df3a6,0x82473364d58b4df3a9,0x82479c64d58b4df3a9,0x8246ce66f58b4df3a9,0x8246ce69658b4df3a9,0x8248107ac58b4df3a9,0x8246ce64d58b4df3ac,0x8246ce64d58b4df3ad,
  0x8246ce6b758b4df3ad,0x8246ce64d58b4df3ae,0x8246ce64d58b4df3af,0x8247ac64d58b4df3af,0x8246ce66758b4df3af,0x8246ce68d58b4df3af,0x8246ce6b058b4df3af,0x8248106ce58b4df3af,
  0x8246ce64d5e54df3af,0x8246ce64d58b5443af,0x8246ce64d58b4df3b0,0x8246ce58b4df4043b1,0x8246ce58b4df4043b2,0x8246ce58b4df4043b3,0x82481058b4df4043b4,0x8246ce64d58b4df3b5],24,[
  0x4a0000101a80000,0x10204a0000100d2,0x1017202a00001,0x982000301e204a0,0x256039203c6,0x4a8000004a2,0xca0000004a8,0x428000001a8,
  0x2d40c80000101a8,0x1a800000ca00000,0x4a2000008a80000,0x8a8000001a80000,0x26800000aa80000,0x1a8000009a00000
]),
(#[0x8246ce64d58b4df3b7,0x8246ce64d58b4df3cb,0x8786ce64d58b4df3d1,0x8246ce64b58b4df3d8,0x8746ce64d58b4df3d8,0x8246ce64d5e54df3d8,0x8246ce64d58b53c3d8,0x8746ce64d58b4df3dd,
  0x8246ce64d58b4e23dd,0x8246ce64d58b53c3dd,0x8246ce64d58b4df3df,0x8246ce64d58b4df3e0,0x8246ce64d58b4d93e2,0x8246ce64658b4df3e2,0x8246ce64d58b4df3e2,0x8956ce64d58b4df3e2,
  0x8246ce65258b4df3e2,0x8246ce6b058b4df3e2,0x8246ce64d58b4e43e2,0x8246ce64d61a58b3e2,0x8246ce64d58b4df3e4,0x8246ce64d58b4df3e5,0x8246ce64d58b4df3e7,0x8866ce64d58b4df3e7],24,[
  0x1a8000001a80000,0x1e7010708a00004,0x8a80000010201e2,0x8a8000008a80000,0x8a8000008a80000,0x8a8000008a80000,0x4a8000008a80000,0x8a8000001a80000,
  0xa28000001a80000,0x1a8000001a80000,0xa2800000a280000,0x4a8000001a80000,0xca0000008a80000
]),
(#[0x8247ac64d58b4df3e7,0x8246ce65058b4df3e7,0x8246ce69e58b4df3e7,0x8246ce64d58b4df3e8,0x8246ce64d58b4df3e9,0x8246ce64d58b4df3ea,0x8246ce64d58b4df3f2,0x8746ce64d58b4df3f4,
  0x8246ce64d58b53c3f4,0x8246ce64d62955e3f4,0x8246ce64d58b4df3f7,0x8246ce64d58b4df3f8,0x8696ce64d58b4df3f8,0x8247a864d58b4df3f8,0x8246ce64d5914df3f8,0x8246ce64d5fc4df3f8,
  0x8246ce64d6264df3f8,0x8246ce64d6294df3f8,0x8246ce64d58b55e3f8,0x8246ce64d58b4df3f9,0x8246ce64d58b4df3fa,0x8246ce64d58b4df3fe,0x8246ce64d58b4df3ff,0x8696ce64d58b4df3ff],24,[
  0xca0000004280000,0x1a800000ca00000,0x884000004280000,0x8a0000101a80000,0x1b908a000010112,0x3e103f30c860003,0xca000000241,0xe80000004a2,
  0xc84000004a2,0x6a0000006a0,0x62000000684,0x268000008a8,0x10ca0000001a8,0x1270c80
]),
(#[0x8786ce64d58b4df3ff,0x8247ab64d58b4df3ff,0x8246ce68d58b4df3ff,0x8246ce69658b4df3ff,0x8246ce69758b4df3ff,0x8248106ce58b4df3ff,0x8246ce64d58b4df400,0x8246ce64d58b4df401,
  0x8246ce64d58b424404,0x8866ce64d58b42b404,0x8246ce64d61e42b404,0x8246ce64d58b42c404,0x82468058b4df42e404,0x8246ce64d4df42f404,0x8246ce64d4df435404,0x8246ce58b4df438404,
  0x82468058b4df439404,0x8246ce58b4df43a404,0x8246ce58b4df43d404,0x8746ce58b4df43f404,0x8246ce5e54df43f404,0x8246ce5e84df43f404,0x8246ce58b4df440404,0x6ce64d5cc4df444404],24,[
  0x1f7013708a00004,0x5a00003013201f2,0x1013203190224,0x4a0000102e40c80,0x31404a0000201e2,0x9a0000001f2,0x4a8000001a8,0x2190a20000101a8,
  0x3510a200001,0xe8000001a8,0x4a8000001a8,0xa9000008a8,0xa28000001a8,0x8a8000008a8,0x1a800000328,0x2a8
]),
(#[0x7f16ce64d4df444404,0x6ce64d58b50f444404,0x7c96ce64d58b444404,0x6ce64d58b4df445404,0x82481058b4df448404,0x82464d58b4df44e404,0x8246ce64d58b453404,0x8246ce64d58b454404,
  0x8246ce64d58b45b404,0x8246ce64d4df45f404,0x8246ce64d4df460404,0x8246ce64d4df466404,0x82464d58b4df46e404,0x82464d58b4df46f404,0x82464d58b4df474404,0x6ce64d58b50c478404,
  0x6ce6a064d58b478404,0x6ce64d58b4df479404,0x6ce64d58b4df482404,0x8246ce58b4df482404,0x82464d58b4df483404,0x6ce64d58b4df486404,0x8246ce64d58b487404,0x8246ce64d58b488404],24,[
  0x2a8000002a80000,0x428000002a80000,0x82800000a800000,0x8a8000001a80000,0x4a8000001a80000,0x4a8000008a80000,0x268000002680000,0x2a8000002680000,
  0xa8000002a80000,0x828000000ac0000,0x1a8000008a00000,0x4a8000001a80000
]),
(#[0x8246ce64d58b489404,0x8246ce64d58b48b404,0x6ce64d58b4df48f404,0x6ce64d58b4df490404,0x8246ce58b4df491404,0x8246ce58b4df492404,0x8246ce58b4df493404,0x8246ce6b84df494404,
  0x82464d58b4df498404,0x6ce64d58b4df499404,0x6ce67a58b4df499404,0x6ce68058b4df499404,0x6ce6b058b4df499404,0x6ce64d58b509499404,0x6ce64d61a58b499404,0x6ce64d58b4df49a404,
  0x6ce64d58b4df49b404,0x8246ce58b4df49d404,0x6ce64d58b4df4a0404,0x8246ce64d4df4a2404,0x8246ce64d4df4a5404,0x6ce64d58b4df4ac404,0x6ce67758b4df4ac404,0x6ce68058b4df4ac404],24,[
  0x1a8000008a80000,0x8a8000001a80000,0xe90000008a80000,0x328000006280000,0x1a8000008220000,0x1a8000001a80000,0xa28000001a80000,0x1a800000a280000,
  0x82800000e800000,0x8a8000001a80000,0x1a8000001a80000,0x1a8000001a80000
]),
(#[0x6ce69e58b4df4ac404,0x6ce64d58b4df4ad404,0x6ce64d58b4df4af404,0x8246ce64d58b4c1404,0x8246ce58b52f4df404,0x8246ce58b53e4df404,0x8246ce58b53f4df404,0x82481058b5404df404,
  0x8246ce58b56a4df404,0x6ce64d58b56c4df404,0x8248105e158b4df404,0x8246ce5e658b4df404,0x8246ce5e758b4df404,0x6ce64d60f58b4df404,0x8246ce64d58b4df404,0x8256ce64d58b4df404,
  0x8286ce64d58b4df404,0x82b6ce64d58b4df404,0x82c6ce64d58b4df404,0x82e6ce64d58b4df404,0x82f6ce64d58b4df404,0x8306ce64d58b4df404,0x83a6ce64d58b4df404,0x8446ce64d58b4df404],24,[
  0x8a800000ca00000,0x688000001a80000,0xa28000102a80000,0x2a800000182,0x92800000238,0x3000a88000201a8,0x1a800000140,0x1a8000002a8,
  0xe80000001a8,0x8a800000268,0xe8000000268,0xe8000000268,0x8a800000e80
]),
(#[0x8586ce64d58b4df404,0x8596ce64d58b4df404,0x85a6ce64d58b4df404,0x85b6ce64d58b4df404,0x85c6ce64d58b4df404,0x85d6ce64d58b4df404,0x85e6ce64d58b4df404,0x8606ce64d58b4df404,
  0x8666ce64d58b4df404,0x8686ce64d58b4df404,0x8696ce64d58b4df404,0x86a6ce64d58b4df404,0x86e6ce64d58b4df404,0x8706ce64d58b4df404,0x8716ce64d58b4df404,0x8766ce64d58b4df404,
  0x8786ce64d58b4df404,0x88f6ce64d58b4df404,0x8246cf64d58b4df404,0x8246d064d58b4df404,0x8246d164d58b4df404,0x8246d264d58b4df404,0x8246d364d58b4df404,0x8246d464d58b4df404],24,[
  0x8a8000001a80000,0x26800000e800000,0xe08000002680000,0x8a8000008a80000,0x4a8000008a80000,0xe8000000e800000,0xe8000000aa80000,0x8aa00000e800000,
  0xe0000010aa80000,0x41a00000141,0x6a00000e80,0x26800000268,0xe8
]),
(#[0x8246d664d58b4df404,0x8246d764d58b4df404,0x8246d864d58b4df404,0x8696d864d58b4df404,0x8246d964d58b4df404,0x8246da64d58b4df404,0x8746da64d58b4df404,0x8246db64d58b4df404,
  0x8246dc64d58b4df404,0x8866dd64d58b4df404,0x8866de64d58b4df404,0x8246e064d58b4df404,0x8246e164d58b4df404,0x8246e264d58b4df404,0x8246e364d58b4df404,0x8246e464d58b4df404,
  0x8246e564d58b4df404,0x8246e664d58b4df404,0x8246e764d58b4df404,0x8246e864d58b4df404,0x8246e964d58b4df404,0x8246ea64d58b4df404,0x8246eb64d58b4df404,0x8246ec64d58b4df404],24,[
  0x268000008a80000,0xe8000000e800000,0x26800000c820000,0x6a000008a80000,0xc0800010e800000,0x82800000154,0x2a80000006a,0x4a8000002a8,
  0x41a000004a8,0x4a80000041a,0x4a8000002a8,0x1a800000268,0xe80
]),
(#[0x8396ec64d58b4df404,0x8696ec64d58b4df404,0x8246ed64d58b4df404,0x8246ee64d58b4df404,0x8246ef64d58b4df404,0x8246f064d58b4df404,0x8246f164d58b4df404,0x8866f264d58b4df404,
  0x8246f364d58b4df404,0x8246f464d58b4df404,0x83e6f464d58b4df404,0x88b6f464d58b4df404,0x83d6f564d58b4df404,0x8866f564d58b4df404,0x8246f664d58b4df404,0x8246f764d58b4df404,
  0x8416f764d58b4df404,0x8246f864d58b4df404,0x8406f964d58b4df404,0x8956f964d58b4df404,0x8246fa64d58b4df404,0x8246fb64d58b4df404,0x8246fe64d58b4df404,0x8246ff64d58b4df404],24,[
  0xe8000000e800000,0x48a00000e800000,0x42a000004a80000,0xc82000106a00000,0x1a800000164,0xa800000618,0xaa000008a8,0x6a0000006a0,
  0x4a4000004a8,0x42800000688,0x4ac00000468,0x26800000688,0x268
]),
(#[0x82470064d58b4df404,0x82470164d58b4df404,0x82470264d58b4df404,0x82470364d58b4df404,0x82470564d58b4df404,0x82470664d58b4df404,0x82470764d58b4df404,0x82470864d58b4df404,
  0x84370864d58b4df404,0x87470864d58b4df404,0x82470964d58b4df404,0x82470a64d58b4df404,0x82470b64d58b4df404,0x82470c64d58b4df404,0x82470d64d58b4df404,0x82470e64d58b4df404,
  0x88670f64d58b4df404,0x82471064d58b4df404,0x82471164d58b4df404,0x82471264d58b4df404,0x82471364d58b4df404,0x84771364d58b4df404,0x88571364d58b4df404,0x82471464d58b4df404],24,[
  0x6a0000006a0000,0x6a0000006a0000,0x268000002680000,0x268000001a80000,0x8a8000008a80000,0x268000000e80000,0x2680000006a0000,0x2680000006a0000,
  0x268000004e20000,0x1a8000000e80000,0x268000002680000,0xe800000e080000
]),
(#[0x82471564d58b4df404,0x82471664d58b4df404,0x84971664d58b4df404,0x82471764d58b4df404,0x84871864d58b4df404,0x88671864d58b4df404,0x82471964d58b4df404,0x82471a64d58b4df404,
  0x82471b64d58b4df404,0x82471c64d58b4df404,0x82471e64d58b4df404,0x82471f64d58b4df404,0x82472064d58b4df404,0x82472164d58b4df404,0x82472264d58b4df404,0x82472364d58b4df404,
  0x82472464d58b4df404,0x84372464d58b4df404,0x84772464d58b4df404,0x86972464d58b4df404,0x87472464d58b4df404,0x88572464d58b4df404,0x88672464d58b4df404,0x88772464d58b4df404],24,[
  0x26800000e080000,0x268000000aa0000,0x6a0000004a80000,0xe8000002a80000,0x268000002680000,0x2a8000002a80000,0xe8000000e80000,0x2a8000002a80000,
  0xe8000000e80000,0xac0000002680000,0x258000001a80000,0x8e0000008e80000
])],
[(#[0x89572464d58b4df404,0x82472564d58b4df404,0x82472664d58b4df404,0x82472764d58b4df404,0x82472864d58b4df404,0x82472964d58b4df404,0x82472a64d58b4df404,0x82472b64d58b4df404,
  0x7f372c64d58b4df404,0x82473064d58b4df404,0x82473464d58b4df404,0x82473564d58b4df404,0x82473664d58b4df404,0x82473764d58b4df404,0x82473864d58b4df404,0x82473964d58b4df404,
  0x82473a64d58b4df404,0x82473b64d58b4df404,0x82473d64d58b4df404,0x7bf74464d58b4df404,0x82474664d58b4df404,0x78174a64d58b4df404,0x82474c64d58b4df404,0x82474d64d58b4df404],24,[
  0xe800000a680000,0x6a000002580000,0xe8000002a80000,0x268000002a80000,0xe80000004a80000,0x2680000048a0000,0x2680000006a0000,0x2680000006a0000,
  0x6a0000006a0000,0xe08000004a80000,0x268000002a80000,0x1a8000001a80000
]),
(#[0x82474e64d58b4df404,0x85974e64d58b4df404,0x86974e64d58b4df404,0x82474f64d58b4df404,0x82475064d58b4df404,0x82475164d58b4df404,0x82475264d58b4df404,0x85b75264d58b4df404,
  0x87475264d58b4df404,0x88575264d58b4df404,0x82475364d58b4df404,0x82475464d58b4df404,0x82475564d58b4df404,0x82475664d58b4df404,0x86175664d58b4df404,0x82475764d58b4df404,
  0x82475864d58b4df404,0x85f75964d58b4df404,0x88675964d58b4df404,0x82475a64d58b4df404,0x82475b64d58b4df404,0x82475c64d58b4df404,0x82475d64d58b4df404,0x82475e64d58b4df404],24,[
  0x2a8000002a80000,0xe8000000e800000,0x1a800000e800000,0x268000002680000,0xe08000008a80000,0xe08000002680000,0x268000002a80000,0x2a8000000a80000,
  0x828000002680000,0x4a800000ca00000,0x268000002a80000,0x268000002680000
]),
(#[0x82475f64d58b4df404,0x82476064d58b4df404,0x82476264d58b4df404,0x82476464d58b4df404,0x82476564d58b4df404,0x86976564d58b4df404,0x82476664d58b4df404,0x82476764d58b4df404,
  0x82476864d58b4df404,0x82476964d58b4df404,0x82476a64d58b4df404,0x82e76a64d58b4df404,0x83976a64d58b4df404,0x84d76a64d58b4df404,0x85976a64d58b4df404,0x86576a64d58b4df404,
  0x86776a64d58b4df404,0x86976a64d58b4df404,0x87476a64d58b4df404,0x88576a64d58b4df404,0x88676a64d58b4df404,0x88876a64d58b4df404,0x89576a64d58b4df404,0x89676a64d58b4df404],24,[
  0xe8000002680000,0x1a800000ca00000,0xe80000001a80000,0x4a800000e800000,0x268000002a80000,0xe8000000e800000,0xe8000000e800000,0xe8000000e800000,
  0xe8000000e800000,0xe0000010e880000,0x1c40c80000102f5,0x1d40c800001,0xea000000aa8
]),
(#[0x82476b64d58b4df404,0x82476c64d58b4df404,0x82476d64d58b4df404,0x82476e64d58b4df404,0x82476f64d58b4df404,0x82477064d58b4df404,0x82477164d58b4df404,0x82477364d58b4df404,
  0x82477464d58b4df404,0x82477564d58b4df404,0x82477664d58b4df404,0x82477764d58b4df404,0x82477864d58b4df404,0x82477964d58b4df404,0x82477a64d58b4df404,0x82477b64d58b4df404,
  0x82477d64d58b4df404,0x82477e64d58b4df404,0x87477e64d58b4df404,0x82477f64d58b4df404,0x82478064d58b4df404,0x82478164d58b4df404,0x82f78164d58b4df404,0x84378164d58b4df404],24,[
  0xe8000000c820000,0x4a800000c820000,0x4a800000e800000,0xe8000000e800000,0x6a000001a80000,0x486000006840000,0xe80000002680000,0xe80000002680000,
  0x1a8000008a80000,0x268000008a80000,0x268000002680000,0x8a8000002680000
]),
(#[0x85b78164d58b4df404,0x86978164d58b4df404,0x87378164d58b4df404,0x87478164d58b4df404,0x88678164d58b4df404,0x88978164d58b4df404,0x82478264d58b4df404,0x82478364d58b4df404,
  0x82478464d58b4df404,0x82478564d58b4df404,0x82478664d58b4df404,0x82478764d58b4df404,0x82478864d58b4df404,0x82478964d58b4df404,0x82478a64d58b4df404,0x82478b64d58b4df404,
  0x82478c64d58b4df404,0x82478d64d58b4df404,0x82478e64d58b4df404,0x82478f64d58b4df404,0x82479064d58b4df404,0x82479164d58b4df404,0x82479264d58b4df404,0x87879264d58b4df404],24,[
  0xe80000002680000,0x8a8000002680000,0xca000000ca00000,0xe800000006a0000,0x2680000006a0000,0x268000002680000,0x6a000001a80000,0x6a000002680000,
  0x26800000e080000,0x1a8000002680000,0x26800000e800000,0xe8800000e800000
]),
(#[0x82479364d58b4df404,0x82479664d58b4df404,0x82479764d58b4df404,0x82479864d58b4df404,0x82479a64d58b4df404,0x82479c64d58b4df404,0x83179c64d58b4df404,0x86179c64d58b4df404,
  0x86979c64d58b4df404,0x87479c64d58b4df404,0x88579c64d58b4df404,0x88679c64d58b4df404,0x89579c64d58b4df404,0x82479d64d58b4df404,0x82479e64d58b4df404,0x82479f64d58b4df404,
  0x8247a064d58b4df404,0x8247a164d58b4df404,0x8247a264d58b4df404,0x8247a364d58b4df404,0x8247a464d58b4df404,0x8247a564d58b4df404,0x8857a564d58b4df404,0x8247a664d58b4df404],24,[
  0xa8000004a20000,0x4a8000001a80000,0x268000004a80000,0x48c0000048c0000,0x1a8000006840000,0x6a20000061c0000,0x6a00000a280000,0x6a000006a00000,
  0x4a8000004a80000,0x6a000002680000,0x4a8000006280000,0x4a80000061c0000
]),
(#[0x8247a764d58b4df404,0x8697a764d58b4df404,0x8247a864d58b4df404,0x8247a964d58b4df404,0x8747a964d58b4df404,0x8247aa64d58b4df404,0x8247ab64d58b4df404,0x83d7ac64d58b4df404,
  0x8487ac64d58b4df404,0x85f7ac64d58b4df404,0x8867ac64d58b4df404,0x88a7ac64d58b4df404,0x89c7ac64d58b4df404,0x8247ad64d58b4df404,0x8247ae64d58b4df404,0x8247af64d58b4df404,
  0x8247b064d58b4df404,0x8247b164d58b4df404,0x8247b264d58b4df404,0x8247b464d58b4df404,0x8247b564d58b4df404,0x8247b664d58b4df404,0x8247b764d58b4df404,0x8247b864d58b4df404],24,[
  0x684000006840000,0x4a8000004860000,0x6a000001a80000,0xc08000106a00000,0x2390c0800010234,0xc08000104280000,0x2590c2a00010244,0x2540c280001,
  0x4ac000002a8,0x2e000000268,0xe8000002a8,0x684000004a8,0x2a8000004a8,0xa28
]),
(#[0x8247b964d58b4df404,0x8837b964d58b4df404,0x8247ba64d58b4df404,0x8827bb64d58b4df404,0x8867bb64d58b4df404,0x8247bc64d58b4df404,0x8247bd64d58b4df404,0x8247be64d58b4df404,
  0x8247c064d58b4df404,0x8247c164d58b4df404,0x8247c264d58b4df404,0x8247c364d58b4df404,0x8247c464d58b4df404,0x8247c764d58b4df404,0x8247c864d58b4df404,0x8247cb64d58b4df404,
  0x8347cb64d58b4df404,0x83e7cb64d58b4df404,0x8497cb64d58b4df404,0x8547cb64d58b4df404,0x8617cb64d58b4df404,0x8697cb64d58b4df404,0x8747cb64d58b4df404,0x8837cb64d58b4df404],24,[
  0x228000001a80000,0x82200000ca00000,0x2a8000008a00000,0x2a8000004a80000,0x26800000e080000,0x1a800000e080000,0x6200000e080000,0x2a8000002a80000,
  0x48a000002280000,0x238000000aa0000,0xe88000000aa0000,0x238000002ac0000
]),
(#[0x8857cb64d58b4df404,0x8867cb64d58b4df404,0x88b7cb64d58b4df404,0x8957cb64d58b4df404,0x8247cc64d58b4df404,0x8247cd64d58b4df404,0x8247ce64d58b4df404,0x8697ce64d58b4df404,
  0x8247cf64d58b4df404,0x8747cf64d58b4df404,0x8247d064d58b4df404,0x8247d164d58b4df404,0x8857d164d58b4df404,0x88b7d164d58b4df404,0x83d7d264d58b4df404,0x8867d264d58b4df404,
  0x88a7d264d58b4df404,0x89c7d264d58b4df404,0x8247d364d58b4df404,0x8247d464d58b4df404,0x8247d664d58b4df404,0x8247d864d58b4df404,0x8247d964d58b4df404,0x8247db64d58b4df404],24,[
  0x4a2000006180000,0x2ac000008a80000,0x688000002a80000,0xe88000002a80000,0x2ac000002a80000,0x618000006880000,0xe28000006180000,0x2a0000002a00000,
  0xc2800000e200000,0x2a8000002a80000,0x2a8000006a00000,0x688000002a80000
]),
(#[0x8247dc64d58b4df404,0x8247dd64d58b4df404,0x8247de64d58b4df404,0x8247df64d58b4df404,0x8247e064d58b4df404,0x8247e364d58b4df404,0x8247e464d58b4df404,0x8247e564d58b4df404,
  0x8247e664d58b4df404,0x8247e864d58b4df404,0x88b7e864d58b4df404,0x8247e964d58b4df404,0x8247ec64d58b4df404,0x8867ed64d58b4df404,0x8247f764d58b4df404,0x8247f864d58b4df404,
  0x8247fb64d58b4df404,0x8977fb64d58b4df404,0x8247ff64d58b4df404,0x82480264d58b4df404,0x88b80264d58b4df404,0x89d80264d58b4df404,0x89c80464d58b4df404,0x82480564d58b4df404],24,[
  0x2a8000002b80000,0x3010e000001,0xe88000002a8,0x61c00000268,0x2a8000002a8,0x238000006a0,0x638000004a2,0x62800000c22,
  0x62c00000268,0x6a000004a4,0x63800000688,0x10aa000000288,0x2040688
]),
(#[0x8a381464d58b4df404,0x82481764d58b4df404,0x82481e64d58b4df404,0x8246d864e58b4df404,0x82476a64e58b4df404,0x8246de65058b4df404,0x8247ac65058b4df404,0x8247d265058b4df404,
  0x8247bf65158b4df404,0x8247bf65358b4df404,0x82476a65458b4df404,0x82479c65658b4df404,0x82472465758b4df404,0x82478165758b4df404,0x8247cb65958b4df404,0x8247bf65a58b4df404,
  0x8247f365c58b4df404,0x8247bf65d58b4df404,0x82472465e58b4df404,0x82480c65e58b4df404,0x8a382465f58b4df404,0x82470c66058b4df404,0x82479c66058b4df404,0x82471866358b4df404],24,[
  0x200020906280002,0x638000002a80000,0xe8000000e800000,0xc08000108280000,0x2a000000274,0x3350c2000010888,0x26800000e800000,0x428000002680000,
  0x238000002a80000,0xe20000104a80000,0xac000000345,0xa2800000e80,0x4a8000004a8,0x4a8
]),
(#[0x8247ac66358b4df404,0x82471666458b4df404,0x8247cb66458b4df404,0x82471366558b4df404,0x82472466558b4df404,0x8247bf66558b4df404,0x82472e66658b4df404,0x8a382466658b4df404,
  0x82471f66858b4df404,0x82472466858b4df404,0x82480c66858b4df404,0x8a382466c58b4df404,0x82472f66d58b4df404,0x82473366d58b4df404,0x82476a66d58b4df404,0x82473266e58b4df404,
  0x82473366e58b4df404,0x82479c66e58b4df404,0x8247f367158b4df404,0x82472467258b4df404,0x82473367258b4df404,0x82476a67258b4df404,0x82478167258b4df404,0x82478767258b4df404],24,[
  0x2a40c080001,0x2a800000268,0x2a800000288,0x2a800000298,0xca000000a28,0xca0000008e0,0x4a800000b08,0xe800000041a,
  0x41a000001a8,0x4a8000004a8,0x41a00000078,0x43800000614,0x438
]),
(#[0x82479c67258b4df404,0x8247bf67258b4df404,0x8247cb67258b4df404,0x8247d767258b4df404,0x8247f367258b4df404,0x82480c67258b4df404,0x82481167258b4df404,0x82474367458b4df404,
  0x8a382467458b4df404,0x82472467658b4df404,0x82480c67658b4df404,0x8247cb67858b4df404,0x8247bf67958b4df404,0x8247f367b58b4df404,0x8247bf67c58b4df404,0x82481067e58b4df404,
  0x8a382467f58b4df404,0x82472468058b4df404,0x82472e68058b4df404,0x82476a68058b4df404,0x82478168058b4df404,0x82479c68058b4df404,0x8247bb68058b4df404,0x8247bf68058b4df404],24,[
  0x638000004380000,0x178000006180000,0x438000004380000,0x4a8000004380000,0xe800000a280000,0x2a8000004a80000,0x4a8000006280000,0x9a0000006180000,
  0x2c800000a280000,0x388000002a80000,0x2a8000003280000,0x388000001280000
]),
(#[0x8247cb68058b4df404,0x8247f368058b4df404,0x82480c68058b4df404,0x8a382468058b4df404,0x8a388b68058b4df404,0x8a389768058b4df404,0x8247cb68158b4df404,0x8247f368258b4df404,
  0x82480c68458b4df404,0x82474e68758b4df404,0x82476a68758b4df404,0x82475968858b4df404,0x8247ac68858b4df404,0x82475668958b4df404,0x82479c68958b4df404,0x8247cb68958b4df404,
  0x82475268a58b4df404,0x82478168a58b4df404,0x8247bf68a58b4df404,0x82476a68b58b4df404,0x82476568c58b4df404,0x82476a68c58b4df404,0x82479c68c58b4df404,0x8247f368c58b4df404],24,[
  0x1a8000002a80000,0xb08000001a80000,0x8e8000008aa0000,0x1a8000002a80000,0x2a8000002a80000,0x82800000e800000,0x268000004280000,0x2a8000002680000,
  0xc08000008180000,0xe80000008880000,0xe80000001a80000,0x4a8000002680000
]),
(#[0x82476a68d58b4df404,0x86976a68d58b4df404,0x82478168d58b4df404,0x82479268d58b4df404,0x82479c68d58b4df404,0x8247bf68d58b4df404,0x8247c068d58b4df404,0x8247cb68d58b4df404,
  0x8247f368d58b4df404,0x82480c68d58b4df404,0x82481268d58b4df404,0x82479c69258b4df404,0x82475669658b4df404,0x82477e69658b4df404,0x82478169658b4df404,0x82479c69658b4df404,
  0x87b79c69658b4df404,0x8247a969658b4df404,0x8247bf69658b4df404,0x8247c269658b4df404,0x8247cb69658b4df404,0x8247f369658b4df404,0x82480c69658b4df404,0x82481769658b4df404],24,[
  0xe8000000e800000,0xe8000000e800000,0xe00000106840000,0x3750e0000010365,0x68400000e880000,0x694000006940000,0x4a8000002680000,0x4a8000004a80000,
  0xa28000004a80000,0x628000004a80000,0x6a0000006280000,0x4a8000004ac0000,0x4a80000
]),
(#[0x8247a769758b4df404,0x87478169858b4df404,0x8247cb69a58b4df404,0x8247bf69b58b4df404,0x8247cb69d58b4df404,0x82478169e58b4df404,0x82479c69e58b4df404,0x8247ac69e58b4df404,
  0x8867ac69e58b4df404,0x8247bf69e58b4df404,0x8247cb69e58b4df404,0x8247d269e58b4df404,0x8867d269e58b4df404,0x8247ed69e58b4df404,0x82480c69e58b4df404,0x82479c69f58b4df404,
  0x8247816a258b4df404,0x82478e6a258b4df404,0x82479c6a258b4df404,0x8247cb6a258b4df404,0x88b7cb6a258b4df404,0x8247d16a258b4df404,0x82480c6a258b4df404,0x82481c6a258b4df404],24,[
  0x428000006840000,0xe08000002a80000,0xca8000002a80000,0xc08000106a00000,0x3a40c0800010394,0x4a200000ca80000,0x2a0000002a00000,0x4a800000c220000,
  0x2a8000006a00000,0x2a8000002a80000,0x8a8000002a80000,0x698000006180000,0x6980000
])],
[(#[0x8247ac6a358b4df404,0x8247d26a358b4df404,0x8247d76a458b4df404,0x8247e26a458b4df404,0x82480e6a458b4df404,0x8958106a458b4df404,0x8247ac6a558b4df404,0x88d8246a558b4df404,
  0x8a38246a558b4df404,0x8247e86aa58b4df404,0x8248106ad58b4df404,0x8247816b058b4df404,0x82479c6b058b4df404,0x82480c6b058b4df404,0x8958106b058b4df404,0x82479c6b358b4df404,
  0x82479c6b758b4df404,0x82480c6b758b4df404,0x8248216b758b4df404,0x8247e26b858b4df404,0x82480e6b858b4df404,0x8958106b858b4df404,0x8a38246b958b4df404,0x8247fb6bb58b4df404],24,[
  0x3f60c8a0001,0x238000002a0,0xc0a00000c28,0x3b4090c0001082a,0xba0000009a80000,0xe80000106a00000,0xe08000003d2,0x104a800000684,
  0x684000002400a80,0x1a8000004ac0000,0xc20000104a80000,0x3e50c22000103c5,0xb0800000aa00000,0x6840000
]),
(#[0x8a389f80658b4df404,0x82480c80758b4df404,0x8a382480758b4df404,0x8a388b80758b4df404,0x8a389780758b4df404,0x8a382480858b4df404,0x8a382480958b4df404,0x8a882480958b4df404,
  0x8a388b80958b4df404,0x8a382480a58b4df404,0x8a389780a58b4df404,0x84b82481058b4df404,0x87582481058b4df404,0x8a387481058b4df404,0x8a687481058b4df404,0x8a382481558b4df404,
  0x89f82481758b4df404,0x8a382481b58b4df404,0x82480c64d58c4df404,0x8246da64d58d4df404,0x82478164d58d4df404,0x8247bf64d58f4df404,0x8247ac64d5904df404,0x82476a64d5914df404],24,[
  0x320026606800003,0x4a800000260,0x23800000a28,0xb0800000ae4,0x6a000000ea0,0xe0800000238,0xa8400000ae4,0xaa200000a84,
  0x2620c28000108a2,0xe8000000ca00000,0x8a8000002680000,0xe08000008a80000,0x102790c080001,0x2890c84
]),
(#[0x8247bf64d5934df404,0x8247cb64d5944df404,0x82478164d5974df404,0x82479c64d5984df404,0x82478164d5994df404,0x82479c64d59b4df404,0x82476a64d59c4df404,0x8247bf64d59e4df404,
  0x8247cb64d5a04df404,0x82476a64d5a14df404,0x82473364d5a34df404,0x82480c64d5a44df404,0x82473364d5a54df404,0x82476a64d5a54df404,0x82478164d5a54df404,0x82479264d5a54df404,
  0x82479c64d5a54df404,0x8247bf64d5a54df404,0x8247cb64d5a54df404,0x8247f364d5a54df404,0x82480c64d5a54df404,0x82482164d5a54df404,0x8247f364d5a64df404,0x8246ef64d5a74df404],24,[
  0x268000006180000,0x268000002680000,0x268000002680000,0xe08000006880000,0x688000002a80000,0x2a80000006a0000,0x2680000006a0000,0x660000002680000,
  0x618000002680000,0x268000002680000,0x628000002680000,0x4a8000002a80000
]),
(#[0x82479c64d5a74df404,0x8247ac64d5a94df404,0x8247cb64d5aa4df404,0x82476a64d5ab4df404,0x8246fd64d5ae4df404,0x8a382464d5ae4df404,0x8a389764d5af4df404,0x8247f364d5b04df404,
  0x82473164d5b14df404,0x82473364d5b14df404,0x82478164d5b14df404,0x82473264d5b24df404,0x82473364d5b24df404,0x82479c64d5b24df404,0x82473e64d5b54df404,0x82480c64d5b54df404,
  0x82474364d5b84df404,0x8a382464d5b84df404,0x8a389764d5b94df404,0x82473c64d5bb4df404,0x8247f364d5bb4df404,0x8a37f564d5bb4df404,0x8247bf64d5c04df404,0x8247cb64d5c24df404],24,[
  0xc08000104a80000,0x102a8000002a9,0xe80000002b90c84,0xa8000000a280000,0x8a800000ca00000,0x8a8000000aa0000,0x42a000001a80000,0x2a8000004a80000,
  0x4a8000002a80000,0xa2000000a280000,0x8a8000008a80000,0xe0800000a240000,0x2a80000
]),
(#[0x82473364d5c34df404,0x82476a64d5c34df404,0x82478164d5c34df404,0x82479c64d5c34df404,0x8247bf64d5c34df404,0x8247cb64d5c34df404,0x8247f364d5c34df404,0x8247f664d5c34df404,
  0x82480c64d5c34df404,0x82480c64d5c74df404,0x8a382464d5cc4df404,0x8a389764d5cd4df404,0x8247f364d5cf4df404,0x82475264d5d24df404,0x82478164d5d24df404,0x8247bf64d5d24df404,
  0x82475964d5d34df404,0x8247ac64d5d34df404,0x82475664d5d44df404,0x82479c64d5d44df404,0x8247cb64d5d44df404,0x82476a64d5d54df404,0x82478164d5e34df404,0x82477e64d5e44df404],24,[
  0x68c0000008e0000,0x24c0000024c0000,0x28c0000060c0000,0x6880000024c0000,0x2a80000028c0000,0xc2200000a280000,0x268000002a80000,0xe08000002680000,
  0x428000008280000,0x268000002680000,0x6a0000002a80000,0x1a8000002680000
]),
(#[0x82478164d5e44df404,0x82479c64d5e44df404,0x82480c64d5e44df404,0x82476164d5e54df404,0x82476a64d5e54df404,0x82477e64d5e54df404,0x82478164d5e54df404,0x87478164d5e54df404,
  0x82479264d5e54df404,0x82479c64d5e54df404,0x8247bf64d5e54df404,0x8247cb64d5e54df404,0x8247f364d5e54df404,0x8247f964d5e54df404,0x82480c64d5e54df404,0x8247816985e54df404,
  0x8248107815e54df404,0x8248107ac5e54df404,0x8248107d25e54df404,0x8a38248105e54df404,0x8248106b85ed4df404,0x82479c64d5ee4df404,0x82476564d5fc4df404,0x82476a64d5fc4df404],24,[
  0x268000002680000,0x8a8000002a80000,0x8a800000aa80000,0x8a8000008a80000,0x1a800000aa80000,0x2a800000ca80000,0x1e8000001e80000,0x428000001a80000,
  0x3920a800001,0xaa800000a88,0xa2800000a84,0x4a800000268,0x684
]),
(#[0x82477e64d5fc4df404,0x82478164d5fc4df404,0x82479c64d5fc4df404,0x87b79c64d5fc4df404,0x8247a764d5fc4df404,0x8247cb64d5fc4df404,0x8247f364d5fc4df404,0x8247fb64d5fc4df404,
  0x82480c64d5fc4df404,0x82479c6965fc4df404,0x8247a964d5ff4df404,0x86976a64d6004df404,0x8977f364d6004df404,0x8977fb64d6004df404,0x82476a68d6004df404,0x82480c64d6134df404,
  0x82476a64d6144df404,0x82477964d6144df404,0x82478164d6144df404,0x82479c64d6144df404,0x8247f364d6144df404,0x8247fe64d6144df404,0x82480c64d6144df404,0x8247f564d6184df404],24,[
  0x4a8000004a80000,0xa28000004a80000,0x6a1000006840000,0x4ac000004ac0000,0x4a8000004a80000,0x620000001a80000,0xa2c00000a2c0000,0x2a8000006200000,
  0xe8000000e800000,0x268000002680000,0x268000002680000,0xa28000102a80000,0x3d1
]),
(#[0x82476a64d61e4df404,0x82479c64d61e4df404,0x8247ac64d61e4df404,0x8867ac64d61e4df404,0x8247f364d61e4df404,0x82480c64d61e4df404,0x8247ac69e61e4df404,0x8247ac64d6204df404,
  0x82479c64d6214df404,0x82480c64d6234df404,0x8247ac64d6244df404,0x82479c64d6264df404,0x8247f364d6264df404,0x82480264d6264df404,0x82480c64d6264df404,0x8247ac64d6284df404,
  0x8247f464d6294df404,0x89c7f564d6294df404,0x89780264d6294df404,0x8247e264d62d4df404,0x8247e864d6364df404,0x82480c6ae64d4df404,0x8247f36b464d4df404,0x82480c6b464d4df404],24,[
  0x3810c800001,0x3990c2a000106a0,0x3a90c080001,0x106a0000006a4,0xc86000104010c08,0x6a0000003b9,0x3c90c2a000106a0,0x268000002680000,
  0x2a8000006880000,0x103e90ca20001,0xaa8000003f90c88,0xca8000008e80000,0x2a8000006a10000,0x2a8000001a80000
]),
(#[0x89f80c6b464d4df404,0x8248216b464d4df404,0x82480d6b564d4df404,0x8957f56b864d4df404,0x8958106b864d4df404,0x8978216b864d4df404,0x8958226b864d4df404,0x8248176ba64d4df404,
  0x8247f37f164d4df404,0x8a37f57f164d4df404,0x8a38247f164d4df404,0x8a388b7f164d4df404,0x8a38977f164d4df404,0x8a38247f264d4df404,0x8a388b7f264d4df404,0x8a38517f564d4df404,
  0x8978957f564d4df404,0x8a38977f564d4df404,0x8a78977f564d4df404,0x8a38247fa64d4df404,0x8978247fb64d4df404,0x8a38977fd64d4df404,0x8a382481f64d4df404,0x8a389782264d4df404],24,[
  0x62900000ca80000,0x8a2000101a80000,0xa6800000006,0x60a6000010ea8,0x268000003a80000,0xa28000008a20000,0xae4000002380000,0x23800000a280000,
  0x86800000c280000,0xa2800000a800000,0x3220c280001,0x10c2000000a28,0xa20000002600a28
]),
(#[0x89f82480c6b44df404,0x8978247f36b74df404,0x8958248106b84df404,0x8958106b84df404,0x8a38978106b84df404,0x82476a68d58b529404,0x82476a64d600529404,0x82476a64d629529404,
  0x8248107ac58b53c404,0x8248107d258b53c404,0x8248107e758b53c404,0x8a382481058b53c404,0x82479c69658b556404,0x8247ac69e58b55e404,0x8247d269e58b55e404,0x8247ed69e58b55e404,
  0x8247e26a458b55e404,0x88b8247d269e58b404,0x89f82480c6a058b404,0x88b8247cb6a258b404,0x88b82480e6a458b404,0x8a388b8106a458b404,0x8248106b861a404,0x8248107d26b8629404],24,[
  0xa28000008a80000,0xa68000008680000,0x2400a600001,0x1062000000e80,0xa88000003910888,0x82a000009a80000,0x4a800000aa20000,0x83800010c220000,
  0x120c2200010012,0xc1800000e280000,0x8a8000008a80000,0xa4800000c0a0000,0xaa800030a680000,0x39503d00390
])]
])

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def level6 : Table := (262,[
[(#[0x8246ce64d58b4df0bf001,0x8246ce64d58b4040fb001,0x8246ce64d58b4df1e6001,0x8246ce58b4df40421f001,0x6ce64d58b4df404238001,0x8246ce64d58b4df35b001,0x8246ce64d58b4df404001,0x8696ce64d58b4df404001,
  0x82472464d58b4df404001,0x82476a64d58b4df404001,0x82478164d58b4df404001,0x82479c64d58b4df404001],12,[
  0x1a8000001a80000,0x8a8000001a80000,0x4a2000001a80000,0xe80000001a80000,0xe80000000e80000,0x268000002680000
]),
(#[0x8247cb64d58b4df404001,0x8246ce64d58b4df404002,0x8246ce64d58b4df404003,0x8246ce64d58b4df404004,0x8246ce64d58b4df404005,0x8246ce64d58b4df404006,0x8246ce64d58b4df404007,0x8246ce64d58b4df404008,
  0x8247ac64d58b4df022009,0x8246ce64d58b4df1dc009,0x8246ce64d58b4df24b009,0x82464d58b4df404294009],12,[
  0x628000202a80000,0xea800016ae271c5,0x71a506e800026a62,0x71f802e800026a52,0x69b806a8000171f0,0x6a3871d406a20006,0x70307220696171b6,0x6a4871e402680006,
  0x704072506a4471e8,0x1c0010006280003,0x1d7806ac00010210,0x20e350e380001,0x9f70ef70ca8
]),
(#[0x8246ce64d58b4df29d009,0x8246ce64d58b4df402009,0x8246ce64d58b4cc404009,0x8246ce64d58b4de404009,0x8246c364d58b4df404009,0x7486ce64d58b4df404009,0x8246ce64d58b4df404009,0x8316ce64d58b4df404009,
  0x8246dd64d58b4df404009,0x82479c64d58b4df404009,0x8247ac64d58b4df404009,0x8246ce64d58b4e0404009],12,[
  0x12af208680001,0xe8200026fe00638,0xe8200025f686238,0xca8000269e871f4,0x2680001694767b7,0x71f40e2800026c37,0x6fe00e08000169b8,0x6fe069e80e080002,
  0x6a0892a906280003,0x6a18062800027fe0,0x69b8062200017fd0
]),
(#[0x8246ce64d58b4ee404009,0x8246ce64d58b55e4df009,0x8246ce64d60058b4df009,0x8246ce64d58b4df40400a,0x8247d264d58b40402900b,0x88b6ce64d58b4040ea00b,0x8246ce64d58b40420200b,0x82464d58b4df40426c00b,
  0x6ce64d58b4df40427100b,0x8246ce64d58b40427300b,0x82464d58b4df40429400b,0x8246ce64d58b4dd40400b],12,[
  0x1772406220001,0x8e800006a2808a8,0x2a8000302a80000,0x3002002f202b2,0x201b201b500ca8,0x10d780eaa0001,0xea000011de50ca0,0x2b1401a200012b04,
  0xea200020ca80000,0x306fe0
]),
(#[0x8246c164d58b4df40400b,0x7406ce64d58b4df40400b,0x8246ce64d58b4df40400b,0x8346ce64d58b4df40400b,0x8866ce64d58b4df40400b,0x88b6ce64d58b4df40400b,0x8246de64d58b4df40400b,0x8247ac64d58b4df40400b,
  0x8247cb64d58b4df40400b,0x8247d264d58b4df40400b,0x8246ce64d62958b40400b,0x8246ce64d58b4df40400c],12,[
  0x169570ca00001,0xe6800006d170ea0,0x26fe00e080001,0x2001072a00ca8,0x1002071230ca8,0xc4a00016fe00a28,0x838006a8000280b0,0x837002a800020000,
  0x10ce800000020,0x71f40ca8
]),
(#[0x8246ce64d58b4df40400d,0x8246ce64d58b4df40400e,0x8246ce64d58b4df40400f,0x8246ce64d58b4df404010,0x8246ce64d58b4df404011,0x8246ce64d58b4df1e6012,0x8246ce64d58b4df404012,0x8956ce64d58b4df404012,
  0x8246ce58b4df40421f013,0x8246ce64d58b4df404013,0x8956ce64d58b4df404013,0x8246ce64d58b4df404014],12,[
  0xe8800000ea80000,0xe88000006a20000,0xa28000008a80000,0xa2800000e080000,0x44b0457808680006,0x40004844b84570,0x69b769b40ca80004,0x868000600400048,
  0x69c7729969c47291,0x8a8000600500058,0x720068c1720668e2,0x709068c7
]),
(#[0x8246ce64d58b4df404015,0x8246ce64d58b55e022016,0x8246ce64d58b4df24b016,0x8246ce64d58b4df24c016,0x6ce64d58b4df4042aa016,0x8246ce64d58b4df3e6016,0x8246ce64d58b4df404016,0x8616ce64d58b4df404016,
  0x8246ce64d58b4e3404016,0x8246ce64d58b55e404016,0x8246ce64d58b4df404017,0x8246ce64d58b4df404018],12,[
  0x6862686502680007,0x6937721069347218,0x1b50628000270b0,0x14c50ca800010225,0x114f50aa80001,0xca8000130a40268,0x10a2800006fe0,0x8a800016fe008a8,
  0x7f95062800016942,0x71f40e880001,0xa28
]),
(#[0x8246ce64d58b4df404019,0x8246ce64d6004df02201a,0x8246ce64d58b4df1dc01a,0x8246ce64d58b4df1dd01a,0x8246ce64d58b4df24b01a,0x8246ce64d58b40428601a,0x8246ce58b4df4042a401a,0x6ce64d58b4df4042a701a,
  0x8246ce64d58b4df3e101a,0x8246ce64d58b4dc40401a,0x8246ce64958b4df40401a,0x8246ce64d58b4df40401a],12,[
  0x62800030e980000,0x30305036502a5,0x1b281bd8224806a4,0x212825c80e800007,0x21e8246822182338,0xf650ea000042288,0x60a450bb50ac5,0x43f1468748d10e80,
  0x6456143f74681,0x3a013bc140610e90,0x73b0139113db1,0x4ba14c514eb101a8,0x4b074d014b014d07,0x68056fe006a40003,0x72540e80000667f5,0x6857691268516918,
  0x68810e90000668f2,0x684168a172266851,0x72540e8000076871,0x72206861722668e2,0x71206867
]),
(#[0x8696ce64d58b4df40401a,0x8246d864d58b4df40401a,0x82476a64d58b4df40401a,0x8246ce64d58e4df40401a,0x8246ce64d6004df40401a,0x8246ce64d6294df40401a,0x8246ce64d58b4e140401a,0x8246ce64d58b52940401a,
  0x8246ce64d58b4df40401b,0x8246ce64d58b4df40401c,0x8246ce64d58b4df35b01d,0x8246ce64d58b4df40401d],12,[
  0x726467f50e800009,0x6871723667f468f2,0x76fe068777230,0x691292b468050e80,0x7230686768a18730,0x92d968150e800007,0x7b3068b187406922,0x69540a1800037c10,
  0x628000372a88758,0x584f887788358,0x92e887686908088a,0xea80006006081a8,0x92b4688192b568e2,0xea8000672646887,0x92c4689192c57d84,0xe8800037e346897,
  0x1686768d27275,0x8a2000668670ea0,0x5cb05d605c306070,0xaa8000400700080,0x806837724068e2
]),
(#[0x8246ce64d58b4df40401e,0x8246ce64d58b4df40401f,0x8246ce64d58b4df404020,0x8246ce64d58b4df404021,0x8246ce64d58b55e029022,0x8246ce64d6004df02e022,0x8246ce64d58b4df03c022,0x8246ce64d58b4df051022,
  0x8246ce64d58b4df066022,0x8246ce64d58b4df074022,0x8246ce64d58b4df0a1022,0x8246ce64d58b4cc0a8022],12,[
  0x172540aa80001,0xaa8000772250aa8,0x7226722168227285,0x718068277280,0xaa800000aa8,0x4b00e2800020ca8,0x5b00ce800020135,0x6340ca200030115,
  0xca8000101600165,0x14c00ca800050579,0x1c0027002950155,0x16513a00e820003,0xf0
]),
(#[0x8246c364d58b4df0a8022,0x7486ce64d58b4df0a8022,0x8246ce64d58b4df0a8022,0x8316ce64d58b4df0a8022,0x87b6ce64d58b4df0a8022,0x8246dd64d58b4df0a8022,0x8247ac64d58b4df0a8022,0x8246ce64d58b4ee0a8022,
  0x8246ce64d58b4df0bf022,0x8247ac64d58b4df0ea022,0x8246ce64d58b4040fb022,0x8246ce64d58b4df118022],12,[
  0x1b00ca80001,0x14c00e2800020ea8,0x1750ca800020165,0x1850e2800010210,0xe2800020e280000,0xe220002021000f0,0xa28000001751870,0x1600c2a0001,
  0x1650ca800010a28
]),
(#[0x8246ce64d4df40411f022,0x8246ce64d58b4df125022,0x8246ce58b4df178130022,0x8246ce58b4df404132022,0x8246ce58b4df404133022,0x8246ce64d58b4df136022,0x8246ce64d58b4df154022,0x8246ce64d58b4df16a022,
  0x8246ce64d58b4df177022,0x8246ce64858b4df178022,0x6ce68364d58b4df178022,0x8246ce64d58b4df178022],12,[
  0x6a800000a280000,0xa2800000aa80000,0xe4c00000a280000,0x105230ea90001,0xca8000506860ca8,0x2b0028501452243,0x2a009a200010120,0x11b030ca90001,
  0x22430e89
]),
(#[0x83b6ce64d58b4df178022,0x87b6ce64d58b4df178022,0x8246ce64f58b4df178022,0x8246ce69858b4df178022,0x8248106ce58b4df178022,0x8246ce64d58b4df179022,0x8246ce64d58b4df17f022,0x8246ce64d58b55e18c022,
  0x8246ce64d58b40418d022,0x8246ce64d58b4df199022,0x8246ce64d6004df19b022,0x8246ce64d4df40419c022],12,[
  0x102f0068c0001,0xa8900011b530aa8,0x2f00e2800011b53,0xa2800000b810000,0x2e100e880001,0xa2800000e28,0x8ea000006a0,0xa28
]),
(#[0x8246ce64d58b4df1a4022,0x8247ac64d58b4df1a6022,0x82464d58b4df4041a7022,0x8246ce64d58b4df1a8022,0x8246ce64d58b4df1e6022,0x8246ce64d58b4df1f7022,0x8246ce64d58b404206022,0x8246ce58b4df40421f022,
  0x6ce64d58b4df404238022,0x8246ce64d58b4df24d022,0x8246ce64d4df404262022,0x6ce64d58b4df404275022],12,[
  0xf18000106a00000,0x10a2800000085,0xe08000127d30ba8,0x2f730a2800013fa0,0xa2800000aa80000,0xb2800030a280000,0x457945744864,0xa2800000aa8
]),
(#[0x8246ce64d58b3d1283022,0x8246ce64d58b404283022,0x8246ce64d58b404285022,0x8246ce64d58b404286022,0x8246ce64d4df3d1289022,0x8246ce64d4df404289022,0x8246ce64d4df40428c022,0x6ce64d58b4df3d1299022,
  0x6ce64d58b4df404299022,0x8246ce64d58b4df299022,0x87b6ce64d58b4df299022,0x8246ce64d58b4df29a022],12,[
  0x1c514c20ca80005,0x9000a000b0,0xa2800000aa8,0x22420ca800050aa8,0xc000d000e002b5,0xa2800000e080000,0xca800010ca80000,0x2b320ca800012b22,
  0xa2800000a280000
]),
(#[0x8246ce64d58b4df29b022,0x6ce64d58b4df40429e022,0x8246ce64d58b4df29e022,0x6ce64d58b4df4042a1022,0x6ce64d58b4df4042a3022,0x8246ce64d58b55e2d3022,0x8246ce64d58b4df2e9022,0x8246ce64d58b4df2fe022,
  0x8246ce64d58b4df30c022,0x8246ce64d6004df322022,0x8246ce64d58b4df336022,0x8246ce64d58b4df34d022],12,[
  0xaa800000a280000,0xe0800000ba80000,0xe2800010e080000,0x53b00e8800020225,0x55600e8900010165,0x254b80aa80001,0x2030503750e28,0x101a559b00e0c,
  0x5ae60e89
])],
[(#[0x8246ce64d58b4df35b022,0x8246ce58b4df40438e022,0x8246ce64d58b4df3d1022,0x87b6ce64d58b4df3d1022,0x82479c64d58b4df3d1022,0x8246ce69658b4df3d1022,0x8246ce64d58b4df3d8022,0x8246ce64d58b4df3dd022,
  0x8246ce64d58b4df3ee022,0x8246ce64d58b4df3f4022,0x8246ce64d58b4be404022,0x8246ce64d58b4cc404022],12,[
  0x607061d00ae80003,0x50a2800000190,0x2b501c56fe00ca8,0xa28000401c002b0,0x1d002c002c501d5,0x3b07fd00ca80007,0x2d000c003800090,0x83730ca8000700e5,
  0xd0039000a00385,0xe88000200b502d0,0xe89000101e56fe0,0x6fe008a800026fe0,0x6fe00e84000501c5,0x1f002e002b50205,0xe8000030e880000,0xf05c585f68
]),
(#[0x8246ce64d58b4db404022,0x8246ce64d58b4dc404022,0x8246ce64d58b4de404022,0x8246ce58b5024df404022,0x6ce64d58b5114df404022,0x8246ce64d5894df404022,0x6ce64d5ce58b4df404022,0x8246ce64d58b4df404022,
  0x8316ce64d58b4df404022,0x83b6ce64d58b4df404022,0x8616ce64d58b4df404022,0x8696ce64d58b4df404022],12,[
  0xaa800000a280000,0x67b769e80aa00003,0xa2800000100,0x10a2800000e28,0xa2800006d240c86,0x2106fe00e080002,0x2f06fe00aa80002,0x2256fe008a80002,
  0x67f472a80e880004,0x3056fe0
]),
(#[0x87b6ce64d58b4df404022,0x8856ce64d58b4df404022,0x8866ce64d58b4df404022,0x8246d564d58b4df404022,0x8246d864d58b4df404022,0x8246da64d58b4df404022,0x82472464d58b4df404022,0x82473364d58b4df404022,
  0x82476a64d58b4df404022,0x82478164d58b4df404022,0x82479c64d58b4df404022,0x8247bf64d58b4df404022],12,[
  0x16fe00a280001,0x8a2000770320e08,0x67c7729067c27295,0x23002357042,0xe880000082a,0x10aa800000a28,0xe8800000180082a,0xe0800010a280000,
  0xe08000001d0
]),
(#[0x8247cb64d58b4df404022,0x8247f364d58b4df404022,0x82480c64d58b4df404022,0x8246ce64e58b4df404022,0x8246ce67258b4df404022,0x8246ce68058b4df404022,0x8246ce68d58b4df404022,0x8246ce69658b4df404022,
  0x8246ce69e58b4df404022,0x8246ce6a258b4df404022,0x8246ce6b058b4df404022,0x8246ce6b758b4df404022],12,[
  0xe8800000e280000,0xaa800030aa80000,0x36568048758,0x30b8800000e18,0x375681487830e88,0x2c084230e080002,0x67d292f308a20006,0x31003a567e78796,
  0xaa800000aa80000,0xe880000
]),
(#[0x8248076ce58b4df404022,0x8248086ce58b4df404022,0x8246ce64d58b4df40f022,0x8246ce64d58b4df412022,0x8246ce64d58b4df42b022,0x8246ce64d58b4df434022,0x8246ce64d58b4df43f022,0x8246ce64d58b4df45a022,
  0x8246ce64d58b4df465022,0x8246ce64d58b4df473022,0x8247ac64d58b4df4c3022,0x8246ce64d58b4ee4df022],12,[
  0xb8800000e280000,0x8e800000a380000,0xe8800000a380000,0xea800000e980000,0xe8800000e180000,0x57e800490c280005,0x230031003a0,0x6aa
]),
(#[0x8246ce64d58b4f54df022,0x8246ce64d58b4ff4df022,0x8246ce64d58b5114df022,0x8246ce64d58b5124df022,0x8246ce64d58b51c4df022,0x8246ce64d58b5334df022,0x8246ce64d58b5484df022,0x8246ce64d58b54d4df022,
  0x8246ce64d58b5514df022,0x8246ce64d58b5524df022,0x8246ce64d58b5564df022,0x8246ce64d58b55e4df022],12,[
  0x8a800000ca80000,0x6c520ca20001,0xaa800000638,0x50aa800000e08,0x34501c57fd20ea0,0xaa8000202400320,0xaa80000035501c5,0xa38000004aa0000
]),
(#[0x87b6ce64d58b55e4df022,0x8246ce64d59c58b4df022,0x8246ce64d5a858b4df022,0x8246ce64d5b358b4df022,0x8246ce64d5ce58b4df022,0x8246ce64d5cf58b4df022,0x8246ce64d5db58b4df022,0x8246ce64d5f158b4df022,
  0x8246ce64d5f558b4df022,0x8246ce64d5f658b4df022,0x8246ce64d5fc58b4df022,0x8246ce64d60058b4df022],12,[
  0xca200000a380000,0xcaa000004a60000,0x6d340e840001,0x50aa8000004a8,0x2b5026583720e84,0x6a8000102500330,0xe88000002b5,0x8e8000004a8
]),
(#[0x87b6ce64d60058b4df022,0x8246ce64d63858b4df022,0x8246ce6ac64d58b4df022,0x8246ce6bc64d58b4df022,0x8247ed6ce64d58b4df022,0x82473364d58b4df022,0x82479c64d58b4df022,0x8247f57ac64d58b4df022,
  0x8248107ac64d58b4df022,0x8a38247ac64d58b4df022,0x8246ce69658b4df022,0x8246ce6b869858b4df022],12,[
  0x280a2c0001,0x109b800000e28,0xea8000086a201ac,0x8bb201800caa0002,0x91a201d00ea80002,0xe9800010ee80000,0x1c00e4800010061,0x9ca202c00ea80002,
  0xaec0000
]),
(#[0x89f8246ce69858b4df022,0x8246ce64d58b4df404023,0x8246ce64d58b4df404024,0x8246ce64d58b4df404025,0x8246ce64d58b4df404026,0x8246ce64d58b4df404027,0x8246ce64d58b4df404028,0x8246ce64d58b4df473028,
  0x8246ce64d58b4df40402a,0x8246ce64d58b4df40402b,0x8246ce64d58b52940402b,0x8246ce64d58b4df40402c],12,[
  0x2b09d120a980002,0xe1800000a280000,0xea800000e480000,0xaa800010ea80000,0xd88000071f2,0x72540ca800010a28,0xe0800010ca80000,0x7222
]),
(#[0x8246ce64d58b5334df02c,0x8246ce64d58b4df0a802d,0x8246ce64d58b4df17802d,0x6ce64d58b4df40424702d,0x6ce64d58b4df40427102d,0x8246ce64d58b4df40402d,0x87b6ce64d58b4df40402d,0x8936ce64d58b4df40402d,
  0x88b6ce64d58b55e40402d,0x8246ce64d62958b40402d,0x8246ce6a464d58b40402d,0x8246ce64d58b4df40402f],12,[
  0xa2800000e080000,0x9a000010aa80000,0xe0800000584,0x6fe00aa800010a28,0x6fe008a80001,0x8e800000a38,0xaa800000da8
]),
(#[0x8246ce64d58b4df0a8030,0x6ce64d58b4df4041c7030,0x6ce64d58b4df404232030,0x8246ce64d58b4df404030,0x87b6ce64d58b4df404030,0x89b6ce64d58b4df404030,0x8976ce64d6004df404030,0x8246ce6b864d4df404030,
  0x8246ce64d58b4df404031,0x8246ce64d58b4df404032,0x8246ce64d58b4df404033,0x8246ce64d58b4df404035],12,[
  0xc8400010a280000,0xa2800000691,0x6fe00e28000108a8,0x16fe00ca80001,0xcac000000220a2c,0x8a8000008a80000,0x678272b50ea80002,0xa680000
]),
(#[0x8246ce64d58b4df404036,0x8246ce64d58b4df404038,0x8246ce64d58b4df404039,0x8246ce64d58b4df40403a,0x8246ce64d58b4df40403b,0x8246ce64d58b4df24b03c,0x8246ce64d58b4df28d03c,0x82464d58b4df40429403c,
  0x8246ce64d58b4df29803c,0x8246ce64d58b4df38803c,0x82478164d58b4df38803c,0x8248106ce58b4df38803c],12,[
  0x730075050a2a0002,0x6a800010caa0000,0x74e402a8000666a2,0x6ff0737073766772,0x74f50ca800066f91,0x747664b472d86722,0x31350638000173c0,0x22c0208a80001,
  0x109a72c120ca8,0x4b800032c2208a8,0x403e004205cc5,0x410043060c50da8,0x603509a0000403f0,0x40004405805
]),
(#[0x8246ce64d58b4df38a03c,0x8246ce64d58b4df3d003c,0x8246ce64d58b4cc40403c,0x8246ce64d58b4d640403c,0x8246ce64058b4df40403c,0x82467d64d58b4df40403c,0x8246ce64d58b4df40403c,0x8246f264d58b4df40403c,
  0x82478164d58b4df40403c,0x8247ac64d58b4df40403c,0x8246ce65758b4df40403c,0x8246ce64d58b4e740403c],12,[
  0x5ca55d8504a20004,0x6380001045060b5,0x642806b200026fe0,0x75050e8200025f98,0x57770268000166c2,0x5767533704a80002,0x66a2750506a80002,0x6fe066c206280002,
  0x66e2932906280003,0x66f20628000287d0,0x6fe0062800017dd0,0x66a206a20001
]),
(#[0x8246ce64d58b4ee40403c,0x8246ce64d58b55e4df03c,0x87b8246ce64d58b4df03c,0x8246ce64d58b4df17903d,0x8246ce64d58b4df40403d,0x82480c64d58b4df40403d,0x8246ce64d58b4df0bf03e,0x8246ce64d58b4df40403e,
  0x8248076ce58b4df40403e,0x8246ce64d58b4df404041,0x8248066ce64d58b4df041,0x8248106ce64d58b4df041],12,[
  0x16f4706220001,0x8a8000166b20a38,0x2473062800028937,0x75150e08000221d3,0x9339062800026672,0x6a800006682,0x6a800000e88,0x86170aa80007068c,
  0x4a004f004900500,0xfa0000004d004e0
]),
(#[0x8246ce64d58b4df041,0x8246ce64d58b4df404042,0x8246ce58b4df404217043,0x8246ce58b4df404267043,0x8246ce64d58b404270043,0x8246ce64d58b4d5404043,0x8246ce63d58b4df404043,0x8246ce64d58b4df404043,
  0x8246f564d58b4df404043,0x8247ac64d58b4df404043,0x8247bf64d58b4df404043,0x8247d264d58b4df404043],12,[
  0xe0800060ea80000,0x64a472c864a572c2,0xe28000074107416,0x132840e080001,0x6a8000232940ca8,0xe08000105106fe0,0x10ea800005781,0xc0a00016fe006a0,
  0x87f00e2800017ef0,0x7ba906a80001
]),
(#[0x88b8246ce64d58b404043,0x8246ce64d58b40418d044,0x8246ce64d58b4df404044,0x82480c64d58b4df404044,0x8246ce64d58b4df404045,0x8248066ce64d58b404045,0x8248106ce64d58b404045,0x8246ce64d58b404045,
  0x8246ce64d58b4df404046,0x8246ce64d58b4df404048,0x6ce64d58b4df404271049,0x8246ce63b58b4df404049],12,[
  0x6f810caa0001,0x6a8000006a8,0x702a8000006a8,0x490055686b40aa8,0x540054604960550,0xea800000e820000,0x275050ea20001,0x1666275340698,
  0xca8000132a40e09,0x5751
])],
[(#[0x8066ce64d58b4df404049,0x8246ce64d58b4df404049,0x88b6ce64d58b4df404049,0x8246fd64d58b4df404049,0x82480c64d58b4df404049,0x8a382464d58b4df404049,0x8246ce64d58b4df40404a,0x8246ce64d58b4df40404b,
  0x8246ce64d58b4df40404e,0x8246ce64d58b4df40404f,0x8246ce64d58b4df404050,0x8247ac64d58b4df1dc051],12,[
  0x5606fe006980002,0xcaa00000e080000,0x16fe00e800001,0xe28000188300e08,0xe8200007fd9,0x654506a800020e88,0x72e5026800066542,0x7000757076486602,
  0x72f50a2800066fd7,0x67997333769865b2,0x1ae80e82000375d0,0x1bf81c98
]),
(#[0x8246ce64d4df40425e051,0x82464d58b4df404294051,0x8246ce64d58b4df297051,0x8246ce64d58b4df3cc051,0x8246ce64d58b4cc404051,0x8246ce64d58b4d4404051,0x8246ce64d57d4df404051,0x82464d5c958b4df404051,
  0x8246ce64d58b4df404051,0x82470f64d58b4df404051,0x82476a64d58b4df404051,0x8247ac64d58b4df404051],12,[
  0x209c40e8a0001,0x209b72cc20ca2,0x227e72cd208a8,0x264f56fe006e2,0x25f78633806e2,0x16552730506e2,0xca2000264770aa8,0x6e8000264675957,
  0x4a2000265427305,0xe8800036fe06552,0x2936065629309,0x7ba0657206a2
]),
(#[0x8246ce64d59c4df404051,0x8246ce64d6294df404051,0x8246ce64d58b4e8404051,0x8246ce64d58b4ee404051,0x87b8246ce64d58b4df051,0x8246ce64d58b4df1dd052,0x8246ce64d58b4df404052,0x8247f364d58b4df404052,
  0x8246ce64d58b4df0bf053,0x8246ce64d58b4df404053,0x8247f16ce64d4df404053,0x8246ce64d58b4df404054],12,[
  0x16fe006a20001,0x6a200027d3806cc,0x6a20002654264f5,0xae800016f366505,0x25d8062800028847,0x7315062800022118,0x9319068c00026522,0x6a800006532,
  0x6a8000006a8,0x68c
]),
(#[0x8247f06ce64d58b4df054,0x8247f56ce64d58b4df054,0x8246ce64d58b4df054,0x8246ce64d58b4df404055,0x8246ce64d58b4df404058,0x8246ce64d58b4df40405a,0x8246ce64d58b4df40405b,0x8246ce58b4df4041a905c,
  0x8246ce64d5754df40405c,0x8246ce64458b4df40405c,0x8246ce64d58b4df40405c,0x82472464d58b4df40405c],12,[
  0x60086870aa80007,0x5a005e005f00590,0x4e8000005d0,0x7525062800020ea8,0x206e8000064e2,0x67305730206c8,0x732565f573220ae8,0x37730773865f2,
  0x28b628b32d030928,0x5fc4648406680002,0x26fe002e80001,0x1778077880268,0x6fe00668
]),
(#[0x89f8246ce58b4df40405c,0x8246ce58b4df40421805d,0x8246ce64d58b4df40405d,0x8247f364d58b4df40405d,0x8246ce64d58b4df40405e,0x8247f06ce58b4df40405e,0x8247f56ce58b4df40405e,0x8246ce58b4df40405e,
  0x8246ce64d58b4df40405f,0x8976ce64d4df40413a060,0x8246ce64d5744df404060,0x7f06ce64d58b4df404060],12,[
  0x8bb68bb30ac80002,0x1491154106e80002,0x69b4778806e00002,0x69f4943006e80002,0xa6800070ce00000,0x65005a006588713,0x640064805a8,0xee800000ea2,
  0x299008a8000306e8,0xca8000106702940,0x6fe00aa800016454
]),
(#[0x8246ce64d58b4df404060,0x82472e64d58b4df404060,0x8247f364d58b4df404060,0x8a382464d58b4df404060,0x8246ce64d58b4df404061,0x8246ce64d58b4df404062,0x8246ce64d58b4df404065,0x8246ce64d58b4df251067,
  0x8246ce64d58b4df404067,0x8247bf64d58b4df404067,0x8246ce64d58b4df40406a,0x8246ce64d4df40426406c],12,[
  0xc2800010aa80000,0x94600e0800026fe0,0x83790e0800020668,0xca800000670,0x20aa800000a68,0x239e53b25062a,0x266a27784062a,0x266d293d90e0a,
  0x565427784066a,0x45b3449345a50618,0x6e044a5
]),
(#[0x8246ce64d58b4df40406c,0x8247bf64d58b4df40406c,0x6ce64d58b4df40427a06f,0x8246ce64d58b4df40406f,0x8247bf64d58b4df40406f,0x8246ce64d58b4df404070,0x8246ce64d58b404285071,0x8246ce64d58b4df404071,
  0x82478164d58b4df404071,0x6ce64d58b4df4042a3075,0x8246ce64d58b4df404075,0x82478164d58b4df404075],12,[
  0x654166a806a80003,0x93990e10000506e0,0x6f0659188106708,0xe2800000e280000,0xa2800000e180000,0x6a8000006a80000,0xe2800000e280000,0xe2800000e800000
]),
(#[0x8246ce64d58b4df404076,0x8246ce64d58b4df404077,0x8246ce64d58b4df404078,0x8246ce64d58b4df24b079,0x82473364d58b4df24b079,0x8246ce64d58b4df24d079,0x82464d58b4df404294079,0x82464d58b4df4042a9079,
  0x8246ce64d58b4df3c1079,0x8246ce64d58b4cc404079,0x8246ce64d58b4df404079,0x82473364d58b4df404079],12,[
  0x734662a802a80006,0x6ea7701079805721,0x6398569502680007,0x702079e064147548,0x53b5026800076f27,0x74065b64755861d8,0x4aa00017a5055d7,0x4589043a000144e4,
  0x461944390ca80002,0x9472eb20ca80002,0x2d674ee404a80002,0x26fe006880001,0x15fd86fe006a8,0x42a00015cc806a8,0x5fc8
]),
(#[0x82475964d58b4df404079,0x8247ac64d58b4df404079,0x8246ce64d58b4ee404079,0x8246ce64d58b4df42b079,0x8246ce64d58b55e4df079,0x8246ce64d58b4df40407a,0x8246ce64d58b4df40407b,0x8246ce64d58b4df0bf07c,
  0x8246ce64d58b4040fb07c,0x8246ce64d58b4df40407c,0x8246ce64d58b4df40407d,0x8246ce64d58b4df40407e],12,[
  0x6fe05fd806880002,0x77896038042a0002,0x2648804aa0001,0x260b8576502a8,0x26d47610802a8,0x5cc871f40e28,0xaa800000e68,0xaa800000aa8,
  0xca800000aa8
]),
(#[0x8246ce64d58b4df40407f,0x8246ce64d58b4df404081,0x8246ce64d58b4df404083,0x8246ce64d58b4df404085,0x8246ce64d58b4df404087,0x8246ce64d58b4df1dc088,0x8246ce64d58b4df1e6088,0x8246ce64d58b4df24b088,
  0x8246ce64d4df40425e088,0x8246ce64d58b404286088,0x8246ce58b4df4042a4088,0x82464d58b4df4042a6088],12,[
  0x5cc8750506280002,0x4a800020ea80000,0x6e800015cc87305,0x556501a800087302,0x73665ae763287564,0x36e177b405711,0x1b181bf83a300aa8,0x39003dc00e820007,
  0x3a403b3039f03bd0,0x35340ea200043a20,0x40a250c250ad5,0xb040be434540e8a,0x50e20e8200060a14,0x45114781439146e7,0x50d90e9200064407,0x3a713e9139313bf1,
  0x515201a800073941,0x38673e2738873c17,0x38973a87
]),
(#[0x6ce64d58b4df4042a7088,0x8246ce64d58b4df3be088,0x8246ce64d58b4cc404088,0x8246ce64d58b4d1404088,0x8246ce64d57d4df404088,0x8246ce64358b4df404088,0x74b6ce64d58b4df404088,0x8246ce64d58b4df404088,
  0x82e6ce64d58b4df404088,0x8696ce64d58b4df404088,0x82476a64d58b4df404088,0x8246ce65458b4df404088],12,[
  0x4c8151b90e820006,0x4df14a714d874b17,0x55456fe006a10003,0x6f360e8200065525,0x5ce8601856615e88,0x75740e8200065c78,0x62b86308567162e8,0x6fe00e8a00036298,
  0xe9200065a775a97,0x57017376567156c1,0xe820006568156a1,0x56816e5762986e27,0xe82000770307939,0x5691737662a87574,0x86e1770307ba0,0x62b8758455250e80,
  0x7bb056a173865a77,0x55350e8000086e17,0x73965a8762c87594,0x86e777c1056b1,0x6308937955450e80,0x7bb06fe0570187a0,0x95050e8000077939,0x87a056915a9762e8,
  0x6e577386
]),
(#[0x8246ce68d58b4df404088,0x8246ce64d59c4df404088,0x8246ce64d6294df404088,0x8246ce64d58b4e9404088,0x8246ce64d58b4ee404088,0x8246ce64d58b529404088,0x8246ce64d58b4df434088,0x8246ce64d58b55e4df088,
  0x8246ce64d60058b4df088,0x8246ce64d58b4df404089,0x8246ce64d58b4df40408a,0x8246ce64d58b4df0bf08b],12,[
  0x62f895e30e800007,0x7bc68d006d675aa7,0x6477068a00046e67,0x576c893608878,0x9aa8888862d8088a,0xea8000607b08188,0x937956c1950562a8,0x6a200066e277584,
  0x941956d195156338,0xea800066e377794,0x97e456e195256dc7,0x4a800036e477df4,0x5744287f95785,0x8ef2949263180a32,0x4a8000307b08172,0x384e28f326e07,
  0x6e17628875a40e28,0x86e170ea20001,0x15c013d018400e80,0x14d0148015501460,0x14b0
]),
(#[0x8246ce64d4df40411f08b,0x8246ce64d58b4df40408b,0x8246ce64d58b4df40408c,0x8246ce64d58b4df40408d,0x8246ce64d58b4df40408e,0x82472464d58b4df40408e,0x8246ce64d58b4df404090,0x8246ce64d58b4df35b092,
  0x8246ce64d58b4df404092,0x8246ce64d58b4df404095,0x8246ce64d58b4df404096,0x8246ce64d58b404285097],12,[
  0x21c924890e800008,0x222922f9210925e9,0xe80000822392279,0x565173a6627875b4,0x6e17712068677ba0,0x16e170e080001,0x62800036e170aa8,0x4569162587624,
  0x87c0626893a90268,0x75c40ca0000356f1,0x6a2000356915b88,0x35e105c206080,0x7d3062a87784068a,0x5cc8757406280002,0x763454b301a80008,0x54b7640476386408,
  0x2aa00066ed37d90,0x3ca238e23de241a2,0x3a123a52
]),
(#[0x82464d58b4df4042a2097,0x6ce64d58b4df4042a3097,0x8246ce64d58b4df3bc097,0x8246ce64d58b4cc404097,0x8246ce64d58b4cf404097,0x74a6ce64d58b4df404097,0x8246ce64d58b4df404097,0x82f6ce64d58b4df404097,
  0x8746ce64d58b4df404097,0x82478164d58b4df404097,0x8246ce65758b4df404097,0x8246ce64d5994df404097],12,[
  0x46a64ef201a80007,0x44f243e646a243e2,0x4f620268000644d2,0x4ae64d324ae24d36,0x6fe004e200034ce2,0xca2000654235443,0x60085c885d986f47,0x2aa00065c985cd8,
  0x63f8637463c87644,0x2680006638863a8,0x63846ee363886ee7,0x268000770407950,0x6394764863987644,0x86ed370407dd0,0x63a8765454230268,0x7de0542763a47658,
  0x543308a800086ed3,0x63b4766863b87664,0x76f137e305437,0x934063f893490628,0x79507de06fe063f4,0x577788b8016a0004,0x2a8000774a687d0,0x5447639463c88941,
  0x6ee376589340
]),
(#[0x8246ce64d5a54df404097,0x8246ce64d5e54df404097,0x8246ce64d58b4df404098,0x8246ce64d58b4df0bf099,0x8246ce64d58b4df404099,0x8246ce64d58b4df40409a,0x8246ce64d58b4df40409b,0x8246ce64d58b4df40409d,
  0x8246ce64d58b4df40409f,0x8246ce64d58b4df4040a0,0x8246ce64d58b4df0bf0a1,0x8246ce64d58b4042830a1],12,[
  0x63d8895102680007,0x77a893e054576424,0x896108a800076ef3,0x97e054676eb763e8,0xe8800036f037bd1,0x86ed363687674,0x16f013c0185008a8,0x14e0147015601430,
  0x768408a8000814a0,0x7dd0635476886358,0x16ed3712168e3,0x6a800036ed30a28,0x36394634876f4,0x7ef063987784026a,0x5cc8764406280002,0x6248770406a20007,
  0x70507f6073767648,0x18600ca800076d57,0x15d01420170013b0,0xa2a000615701450,0x1722137218922fd9,0x16c213f2
]),
(#[0x8246ce64d4df4042890a1,0x8246ce58b4df40428e0a1,0x82464d58b4df4042950a1,0x8246ce64d58b4df3ba0a1,0x8246ce64d58b4cc4040a1,0x8246ce64d58b4cd4040a1,0x8246ce64d57e4df4040a1,0x8246ce64158b4df4040a1,
  0x7486ce64d58b4df4040a1,0x8246ce64d58b4df4040a1,0x8316ce64d58b4df4040a1,0x82479c64d58b4df4040a1],12,[
  0x26022fc90a280006,0x2442218224b220c2,0x23872ed90a280006,0x26e7209724e720e7,0x1617304208a80007,0x18b7131717571337,0x6fe00a2800051307,0x52e552b552955265,
  0x5da877240ea20006,0x602854975e985ac7,0x61e877340a2a0006,0x622854a762085ad7,0x5ad75af70a280006,0x5b4754875b277698,0x54a754c70a280006,0x55177476548754f7,
  0x6c176bf7026a0003,0x77340a2800076fe0,0x74765ae7769861d8,0xc8a00047fd054b7,0x6c377fe0748676a8,0x93b952e502680008,0x87b05b4793506228,0x6fe05517
])],
[(#[0x8246ce65658b4df4040a1,0x8246ce69658b4df4040a1,0x8246ce64d59b4df4040a1,0x8246ce64d5fc4df4040a1,0x8246ce64d58b4ed4040a1,0x8246ce64d58b4ee4040a1,0x8246ce64d58b5564040a1,0x8246ce64d58b4df44a0a1,
  0x87b8246ce64d58b4df0a1,0x8246ce64d58b4df4040a2,0x8246ce64d58b4df4040a3,0x8246ce64d58b4df4040a4],12,[
  0x953552b504a80008,0x54b75b2788986208,0x4a800086c1787b0,0x8ab3621895f352c5,0x6c278df06b075b37,0x8975529504a80008,0x54f788985ae761e8,0x4a800086bf79350,
  0x6b5761f889a152a5,0x6c079920550788a8,0x61d8526504a80007,0x54c795355af78975,0x52750262000793b9,0x95455b0789856238,0x4a80007944954d7,0x5b1789956b975285,
  0x59bf454e79555,0x95b1890457550e08,0x8a80005883994c2,0x91a294d296a78b07,0x7744062800036c57,0x6e8000354b761b8,0x35ae761c87754,0x80b061d87784026a
]),
(#[0x8246ce64d58b4df4040a5,0x8246ce64d58b4df4040a6,0x8246ce64d58b4df4040a7,0x8246ce64d58b4df0bf0a8,0x8246ce64d58b4040fb0a8,0x8246ce64d4df40411f0a8,0x8246ce58b4df3881300a8,0x8246ce58b4df4041330a8,
  0x8246ce64d58b4df1790a8,0x8246ce64d58b55e18c0a8,0x8246ce64d58b40418d0a8,0x8246ce64d6004df19b0a8],12,[
  0x5cc8773406a80002,0x61987764068c0007,0x8100547774967698,0x777404a800077030,0x74765ab776b861a8,0x628000270408130,0x628000213a01870,0x6280002047227d0,
  0x9a8000521a924a9,0x840084909400949,0x1719062800020830,0x2e100e0800031419,0xe2a0001213324d3,0x2ef00628000219e3,0x8ae000019f3
]),
(#[0x8246ce64d4df40419c0a8,0x82464d58b4df4041a70a8,0x87b6ce64d58b4df1aa0a8,0x8246ce64d58b4df1db0a8,0x8246ce64d4df25e1dc0a8,0x8246ce64d58b4cc1dc0a8,0x8246ce64d57d4df1dc0a8,0x82464d5c958b4df1dc0a8,
  0x8246ce64d58b4df1dc0a8,0x82470f64d58b4df1dc0a8,0x8247ac64d58b4df1dc0a8,0x8246ce64d59c4df1dc0a8],12,[
  0x1396188606280002,0x1343174306280002,0x12a160e280001,0x58e00003a300ea0,0x1ac838f00ea20002,0xcac00010e860000,0x3a3006ac00011be8,0x6ac000206ac0000,
  0x4a300011c981ac8,0x1c98
]),
(#[0x8246ce64d6004df1dc0a8,0x8246ce64d6294df1dc0a8,0x8246ce64d58b4ee1dc0a8,0x8246ce64d58b4df1dd0a8,0x8246ce64d58b4df1e60a8,0x8246ce64d58b4df1f70a8,0x8246ce64d58b55e2020a8,0x8246ce64d58b4042030a8,
  0x8246ce64d58b4042060a8,0x8246ce64d58b4df2140a8,0x8246ce58b4df4042180a8,0x8246ce58b4df40421f0a8],12,[
  0xc8e000006a90000,0x33dd006a60001,0x20a826283fa00628,0x38f03dd00e080002,0x2f23413006a80002,0x242200a3e0001,0x207f842380e08,0x130d842500e08,
  0x628000242580aac,0xe08000213e115f1,0x43b84690
]),
(#[0x82464d58b4df4042310a8,0x87b6ce64d58b4df2320a8,0x8246ce64d58b4df2330a8,0x6ce64d58b4df4042380a8,0x8246ce64d58b4cc24b0a8,0x8246ce64d58b4df24b0a8,0x82473364d58b4df24b0a8,0x8247ac64d58b4df24b0a8,
  0x8246ce64d58b4df24c0a8,0x8246ce64d58b4cc24d0a8,0x8246ce64d58b4df24d0a8,0x8246ce64d58b4df2510a8],12,[
  0x2161236106280002,0x29d10e280001,0x4d100628000208a8,0x44390ea200014ab8,0x144e406aa0001,0x63a00014589063a,0x48640e2a00024659,0x45840e8200021545,
  0x45840e0800034459,0x6aa000246594439,0x3b255030
]),
(#[0x8246ce64d58b4df25a0a8,0x8246ce64d4df40425f0a8,0x8246ce64d4cc4042600a8,0x8246ce64d4df4042600a8,0x8246ce64d4df4042620a8,0x8246ce64d4df4042640a8,0x8246ce64d58b4df2660a8,0x8246ce58b4df4042680a8,
  0x8246ce58b4df4042690a8,0x8246ce64d58b55e26c0a8,0x82464d58b4df40426d0a8,0x8246ce64d58b4df2720a8],12,[
  0x2503506aa0001,0x2144415340e08,0x2349434640e82,0x2341434640e08,0x239943b140e08,0x441345950e08,0x22a40628000204ae,0x3cf90668000221f4,
  0x49240e0200013969,0x217522b506280002,0xa280000
]),
(#[0x6ce64d58b4df4042750a8,0x82464d58b4df4042790a8,0x6ce64d58b4df40427a0a8,0x8246ce64d58b4042830a8,0x8246ce64d58b3882850a8,0x8246ce64d58b4042850a8,0x8246ce64d58b4042860a8,0x8246ce64d4df4042890a8,
  0x8246ce64d4df38828c0a8,0x8246ce64d4df40428c0a8,0x8246ce58b4df38828d0a8,0x8246ce64d58b4cc28d0a8],12,[
  0x4b594bc406280002,0x38a33d030e080002,0x4b234bd506280002,0xf622fe9062a0002,0xc2039920caa0004,0x62a000208800890,0xe0a0002345241b2,0x6280002353750f2,
  0xce8000420b22612,0x8b008c00b003966,0x38d63df606280002,0x8d008e00da80002,0x1ad70ca20001
]),
(#[0x8246ce64d58b4df28d0a8,0x8247ac64d58b4df28d0a8,0x8246ce6b858b4df28d0a8,0x89f8246ce58b4df28d0a8,0x8246ce64d58b4ee28d0a8,0x8246ce58b4df40428e0a8,0x8246ce64d58b4df28f0a8,0x8246ce64d58b4df2910a8,
  0x8246ce64d58b4df2920a8,0x8246ce64d58b4df2930a8,0x82458b4df40438e2940a8,0x8246ce58b4df38e2940a8],12,[
  0x5a800010ca80000,0xce800001ad7,0x2ec905b200010ca8,0x20d7239706280002,0x59800010ca00000,0x2802053800012ec9,0x328570d280001,0x95009372ff908a8,
  0x300909a80001
]),
(#[0x82464d58b4df3b92940a8,0x82464d58b4df4042940a8,0x82468058b4df4042940a8,0x82464d58b4ee4042940a8,0x8247ac64d58b4df2940a8,0x82464d58b4df4042950a8,0x8246ce64d58b4df2960a8,0x8246ce64d58b4df2970a8,
  0x8246ce64d58b4df2980a8,0x8246ce64d58b4df29c0a8,0x8246ce64d58b4df29d0a8,0x82464d58b4df40429f0a8],12,[
  0xca800020ca80000,0x3a2000209473019,0xca2000209773032,0x628000209473029,0xe08000209500957,0x368000113271627,0x27f70c68000128b7,0xd38000006780000,
  0xc28000209680000,0x30023029
]),
(#[0x8246ce64d58b4df29f0a8,0x82464d58b4df3882a20a8,0x82464d58b4df4042a20a8,0x8246ce64d58b4df2a20a8,0x6ce64d58b4df3882a30a8,0x6ce64d58b4df4042a30a8,0x8246ce58b4df4042a40a8,0x82464d58b4df4042a60a8,
  0x6ce64d58b4df4042a70a8,0x82464d58b4df4042a90a8,0x8246ce64d58b4df2da0a8,0x8246ce64d58b4df30c0a8],12,[
  0x2ff2303906280002,0x90044360ce80003,0x46b6068c000208f0,0x4f060ca0000343d2,0xca8000409404652,0x91009200a404b56,0x4ac24d4606280002,0x39213c0106280002,
  0x38773c2704a80002,0x4ad74c9106280002,0x2d674f0404a80002,0x52d053b00e880002,0x569006a80001
]),
(#[0x8246ce64d58b4df3290a8,0x8246ce64d58b4df35b0a8,0x8246ce64d58b4df3870a8,0x8246ce64d58b4cc3880a8,0x8246ce64058b4df3880a8,0x8246ce64d58b4df3880a8,0x8746ce64d58b4df3880a8,0x82478164d58b4df3880a8,
  0x8247ac64d58b4df3880a8,0x8246ce65758b4df3880a8,0x8246ce69858b4df3880a8,0x8248106ce58b4df3880a8],12,[
  0x58d059b00e0c0002,0x608062a00e8a0002,0xc005cc50da00004,0xca200050a300ae0,0x9900c1057915c08,0xaf004b800020980,0x5cc50ca8000409e0,0x90a400b000c20,
  0xc3003e05d050ca8,0x8d008b00b100880,0xda8000408f00a70,0xa700b200c4060c5,0x5791610504a80005,0x20a800b300c50,0x20a900b4005a8,0x50aa00b5003a8,
  0xc605821603509a2,0xab00b60
]),
(#[0x8246ce64d5e54df3880a8,0x8246ce64d58b4ee3880a8,0x8246ce64d58b53c3880a8,0x8246ce64d58b4df3890a8,0x8246ce64d58b4df38a0a8,0x8246ce58b4df40438e0a8,0x8246ce64d58b4df38e0a8,0x8246ce58b4df38e0a8,
  0x8246ce64d58b4df3920a8,0x8246ce64d58b4df3940a8,0x8246ce64d58b4df39b0a8,0x8246ce64d58b4df3a90a8],12,[
  0xc705ee50ca80007,0xb100b2008e00890,0x5dc504b200040910,0x80bc00bd00c80,0xc7004205de50ca8,0xc3009000c4008c0,0x61d50e2800020920,0x5dc504a800045885,
  0x30c8061055c08,0x9505c415ea10a28,0x60b700ca80001,0x9500930097009a8,0x108a009606031,0x6380001639506b9,0x65400ca8000262a5,0x66a00ca800060c20,
  0xb000c9066356615,0xa50
]),
(#[0x8246ce64d58b4cc3b90a8,0x8246ce64d58b4df3b90a8,0x8247ac64d58b4df3b90a8,0x8246ce64d58b4ee3b90a8,0x8246ce64d58b4df3ba0a8,0x8246ce64d58b4df3bc0a8,0x8246ce64d58b4df3be0a8,0x8246ce64d58b4df3c10a8,
  0x8246ce64d58b4df3c70a8,0x8246ce64d58b4df3cc0a8,0x8246ce64d58b4df3d00a8,0x8246ce64d58b4df3e10a8],12,[
  0x15cc80ea00001,0x62800006fe00638,0x2778402620001,0x252756fe00e88,0x154536fe00668,0x6aa00016fe006a9,0x6fe00e2800016fe0,0x65056fe00e820002,
  0x16fe00e280001,0x686006ac
]),
(#[0x8246ce64d58b4df3e60a8,0x8246ce64d58b4df3fc0a8,0x8246ce64d58b4df4020a8,0x8246ce64d4df4a14040a8,0x8246ce64d58b4be4040a8,0x8246ce64d58b4cc4040a8,0x8247ac64d58b4cc4040a8,0x8246ce64d6204cc4040a8,
  0x8246ce64d58b4cd4040a8,0x8246ce64d58b4cf4040a8,0x8246ce64d58b4d14040a8,0x8246ce64d58b4d44040a8],12,[
  0x468e006aa0001,0xb800ca069b504b8,0x6fe0063800010a40,0x5c0660a60e080002,0x560164420e0a0002,0x603877840e820002,0x35cc806a20001,0xce060488a310686,
  0x5cc87784062a0002,0x5cc87784062a0002,0x5cc877840e0a0002,0x5cc8778406a20003,0x6572
]),
(#[0x8246ce64d58b4d64040a8,0x8246ce64d58b4de4040a8,0x8246ce58b5024df4040a8,0x82464d58b50e4df4040a8,0x8246ce64d5754df4040a8,0x8246ce64d57e4df4040a8,0x8246ce64d5804df4040a8,0x82464d5ac58b4df4040a8,
  0x82464d5c958b4df4040a8,0x8246ce64158b4df4040a8,0x8246ce64358b4df4040a8,0x82467d64d58b4df4040a8],12,[
  0x5cc877840e820003,0x77840e82000366f2,0x72800026a185cc8,0xca800025be85f89,0xe0800025bf35fc3,0x62800025c645db4,0x62800025ac75b07,0xa2800035c8863d4,
  0x209d05be75eb7,0x26e9659470cac,0x2549754d70628,0x2566156d10628,0x6d49532704a8
]),
(#[0x8246c364d58b4df4040a8,0x74a6ce64d58b4df4040a8,0x74b6ce64d58b4df4040a8,0x8246ce64d58b4df4040a8,0x82e6ce64d58b4df4040a8,0x82f6ce64d58b4df4040a8,0x8696ce64d58b4df4040a8,0x8746ce64d58b4df4040a8,
  0x8856ce64d58b4df4040a8,0x8866ce64d58b4df4040a8,0x8956ce64d58b4df4040a8,0x8246dd64d58b4df4040a8],12,[
  0x7f905c5804a80002,0x5c986ef706280002,0x5c786e3706280002,0x5cc8778406280002,0x5ce877940e880004,0x62800045a7776c8,0x542774a65cd877a4,0x5d4877c40e880004,
  0x3a800075a8776d8,0x543774b65d3877d4,0x20a8008d00aa0,0x45d2877e40e0a,0x81a05d0878040c88,0x77b40e2800020cb0,0x5f68062800025d58,0x6fe0
])],
[(#[0x8246f264d58b4df4040a8,0x82470f64d58b4df4040a8,0x82472464d58b4df4040a8,0x82473364d58b4df4040a8,0x82475964d58b4df4040a8,0x82476a64d58b4df4040a8,0x82478164d58b4df4040a8,0x82479c64d58b4df4040a8,
  0x8247ac64d58b4df4040a8,0x8247bf64d58b4df4040a8,0x8247cb64d58b4df4040a8,0x8247f364d58b4df4040a8],12,[
  0x6fe05f9806280002,0x6fe05f7806a80002,0x5f8893c902680004,0x62a0002730987c0,0xe0800026fe05fc8,0xe8800046fe05fd8,0x6fe0936060189419,0x600893e906280004,
  0x62800046fe087d0,0x7fe06fe060289449,0x6fe0603806280002,0x5fe893d90e0a0003,0x943906aa00037379,0x68c000374795ff8,0x741960689429
]),
(#[0x82480c64d58b4df4040a8,0x8246ce65458b4df4040a8,0x8246ce65658b4df4040a8,0x8246ce67258b4df4040a8,0x8246ce68058b4df4040a8,0x8246ce68d58b4df4040a8,0x8246ce69658b4df4040a8,0x8246ce69e58b4df4040a8,
  0x8246ce6a258b4df4040a8,0x8246ce6b058b4df4040a8,0x8246ce6b758b4df4040a8,0x8248076ce58b4df4040a8],12,[
  0x6058940906280003,0x95150e88000473c9,0x45a9788785e88,0x74865e9895450628,0x93c5062800026c17,0x96030b8800025eb8,0x96430e8800045ea8,0x45aa78ac35f18,
  0x83b35f2896530628,0x96130c8800046c27,0x20cc08ef05ee8,0x25f08966306aa,0x25f3896230e08,0x25f589683068c,0x5f4896330628
]),
(#[0x8246ce64d5994df4040a8,0x8246ce64d59b4df4040a8,0x8246ce64d5a54df4040a8,0x8246ce64d5c34df4040a8,0x8246ce64d5e54df4040a8,0x8246ce64d5fc4df4040a8,0x8246ce64d6144df4040a8,0x8246ce64d61e4df4040a8,
  0x8246ce64d6204df4040a8,0x8246ce64d6264df4040a8,0x8246ce6b464d4df4040a8,0x8247f16ce64d4df4040a8],12,[
  0x5d98895506280004,0x6280004544788b8,0x6bf776a85da88985,0x5db889c106280004,0x60c0002545788c8,0x3a800075dc889b1,0x546788d85e4889d1,0x40b3008e00b50,
  0x83a85e588a410628,0x89e106aa00026c07,0x8a110c8800045e28,0x40cd09aa05de8,0x9af05e188a310686,0x8a51062a00020ce0,0x8a01062800025e38,0x8a210e2800025e78,
  0x5e68
]),
(#[0x8246ce64d58b4e04040a8,0x8246ce64d58b4e74040a8,0x8246ce64d58b4e84040a8,0x8246ce64d58b4e94040a8,0x8246ce64d58b4eb4040a8,0x8246ce64d58b4ed4040a8,0x8246ce64d58b4ee4040a8,0x8247ac64d58b4ee4040a8,
  0x8246ce64d58b4f74040a8,0x8246ce64d58b5294040a8,0x8246ce64d58b53c4040a8,0x8246ce64d58b5564040a8],12,[
  0x5cc8778406220002,0x5cc8778406220002,0x5cc8778406220002,0x5cc8778406280002,0x5cc8778406280002,0x5cc8778406280002,0x25cc806220001,0x2778460380622,
  0x2643879140618,0x367377ef50628,0xc5065c77d3506a8,0x6b7780b506280002
]),
(#[0x8246ce64d61a58b4040a8,0x8246ce64d62558b4040a8,0x8246ce6a064d58b4040a8,0x8247c96ce64d58b4040a8,0x8246ce64d58b4df40f0a8,0x8246ce64d58b4df4120a8,0x8246ce64d58b4df42b0a8,0x8246ce64d58b4df4340a8,
  0x8246ce64d58b4df43f0a8,0x8246ce64d58b4df44a0a8,0x8246ce64d58b4df45a0a8,0x8246ce64d58b4df4650a8],12,[
  0x674782040e280002,0x6757822406280002,0x65d7856406280002,0x6ba7863506680002,0x60780a380001,0x60b80ea8000108ac,0x59800020ca80000,0xe280001094088c4,
  0x609806a800018914,0x6b80000
]),
(#[0x8246ce64d58b4df46a0a8,0x8246ce64d58b4df4730a8,0x8246ce64d58b4df47d0a8,0x8246ce64d58b4df48a0a8,0x8246ce64d58b4df4970a8,0x8246ce64d58b4df4a40a8,0x8246ce64d58b4df4ab0a8,0x8246ce64d58b55e4c30a8,
  0x8246ce64d58b55e4cc0a8,0x8246ce64d60058b4cc0a8,0x87b8246ce64d58b4cc0a8,0x8246ce64d58b4e34df0a8],12,[
  0x277820da00001,0x160a889b40d88,0x62800028a940e88,0xe28000160888b14,0x87c406a800018b27,0x588240e280001,0xcd058238af70b22,0xa3200020cb00cc0,
  0x8a600010ce06128,0x8bb70ba200026178,0xa3800006188
]),
(#[0x8246ce64d58b4ff4df0a8,0x8246ce64d58b50b4df0a8,0x8246ce64d58b50d4df0a8,0x8246ce64d58b50e4df0a8,0x8246ce64d58b5104df0a8,0x8246ce64d58b51c4df0a8,0x8246ce64d58b52d4df0a8,0x8246ce64d58b5334df0a8,
  0x8246ce64d58b53c4df0a8,0x8246ce64d58b5454df0a8,0x8246ce64d58b5464df0a8,0x8246ce64d58b5484df0a8],12,[
  0xcaa000008a80000,0xca0000301780000,0x87061036d42,0x60e80a2c00010868,0xc2067490ca80004,0xe0800020a600b90,0x8a8000060d88b77,0x17dd20ea00001,
  0xe0800026b8706a8,0x60c88b47
]),
(#[0x8246ce64d58b54a4df0a8,0x8246ce64d58b5524df0a8,0x8246ce64d58b55e4df0a8,0x8247ac64d58b55e4df0a8,0x8246ce64d58e58b4df0a8,0x8246ce64d5b358b4df0a8,0x8246ce64d5c658b4df0a8,0x8246ce64d5c858b4df0a8,
  0x8246ce64d5c958b4df0a8,0x8246ce64d5cd58b4df0a8,0x8246ce64d5d658b4df0a8,0x8246ce64d5db58b4df0a8],12,[
  0x6a8000208a80000,0xa38000160f88ba7,0x61280e2800016108,0xcaa000008ac0000,0x8a800000ca80000,0x8606e940c680002,0xca8000108a80000,0x8b670e8800010b00
]),
(#[0x8246ce64d5e558b4df0a8,0x8246ce64d5ea58b4df0a8,0x8246ce64d5eb58b4df0a8,0x8246ce64d5ed58b4df0a8,0x8246ce64d5ef58b4df0a8,0x8246ce64d5f658b4df0a8,0x8246ce64d60058b4df0a8,0x8247ac64d60058b4df0a8,
  0x8246ce64d63858b4df0a8,0x8246ce64d64858b4df0a8,0x8246ce64d64a58b4df0a8,0x8246ce69564d58b4df0a8],12,[
  0xa28000108a80000,0x6b470a2800017ba7,0x61388b370e280002,0x68c000208a80000,0xca8000061688b97,0x61780a2c0001,0x405b800000a78,0xba00cf06ba90ca8,
  0x8b87062800020a40,0x6158
]),
(#[0x8246ce6c364d58b4df0a8,0x8246ce6c764d58b4df0a8,0x8247496ce64d58b4df0a8,0x8247996ce64d58b4df0a8,0x8458246ce64d58b4df0a8,0x84f8246ce64d58b4df0a8,0x8568246ce64d58b4df0a8,0x8578246ce64d58b4df0a8,
  0x8748246ce64d58b4df0a8,0x8798246ce64d58b4df0a8,0x87b8246ce64d58b4df0a8,0x8938246ce64d58b4df0a8],12,[
  0x8507f9704a80002,0x7fd702680001,0x8b57066800020a68,0x9a800006148,0xd28000008a8,0x8a800000868,0x8bb70e2800010ca0,0xa0009a80001
]),
(#[0x89b8246ce64d58b4df0a8,0x8746ce64d58b4df0a8,0x89787b6ce64d58b4df0a8,0x89f87b6ce64d58b4df0a8,0x87b8247ac64d58b4df0a8,0x8246ce64d5e54df0a8,0x8246ce6b864d6004df0a8,0x8978246ce64d6004df0a8,
  0x8246ce64d58b55e4ee0a8,0x8246ce64d60058b4ee0a8,0x87b8246ce64d58b4ee0a8,0x8246ce64d58b53c0a8],12,[
  0xca8000a0cec0000,0x6bb90a9009800bc0,0x81a70a8009e003e0,0xcac000208300ab0,0xc8c000396b78bd7,0x10a4094e28bc7,0xca8000861880e28,0xaf00b4009900bd0,
  0x8400b609aa70b30,0x10b000ea80001,0x8a200029cf10cac,0x63600016b876108,0x80e2200006b47,0x6bc90bf00c800ca8,0xc608ef70c500420,0x849
]),
(#[0x8246ce64d62958b55e0a8,0x8246ce6a464d58b55e0a8,0x88b8246ce64d58b55e0a8,0x8246ce64d58b4df4040a9,0x8246ce64d58b4df4040aa,0x8246ce64d58b4df4040ab,0x8246ce64d58b4df4040ac,0x8246ce64d58b4df4040af,
  0x8246ce6cb64d58b4df0af,0x8246ce64d58b4df0af,0x8978246ce64d58b4df0af,0x8246ce64d58b4df4040b2],12,[
  0x676707b00ea80002,0xc2065e706a80002,0x16c470e280001,0xe88000077840e68,0x628000006a20000,0x3680007068c0000,0xdc00d500dd08107,0xd900d600da0,
  0x40ca400000ea8,0xea069b35cc80628,0xe50
]),
(#[0x8246ce6c864d58b4df0b2,0x8246ce64d58b4df0b2,0x88b8246ce64d58b4df0b2,0x8246ce64d58b4df4040b6,0x8246ce64d58b4df4040b8,0x8246ce64d58b4df4040ba,0x8246ce6c064d58b4df0ba,0x8246ce64d58b4df0ba,
  0x8246ce64d58b4df0ea0bf,0x8246ce64d58b4040fb0bf,0x8246ce64d58b4df0fb0bf,0x8246ce6bf64d58b0fb0bf],12,[
  0xeb0813704a20007,0xd690e600e000e70,0xe800ea800040e40,0xe200e500e10,0x7784062800010caa,0x5bb878140e080003,0x78240aa800046867,0x30f7068e35bc8,
  0xf200f8080b705a8,0xf400f900ca80006,0x8590f800f500f70,0x68c00000ca80000,0xca8000602a80000,0xfe01020195026e0,0xff01010
]),
(#[0x8246ce64d58b0fb0bf,0x8246ce64d58b4df11d0bf,0x8246ce64d4df40411f0bf,0x8246ce64d58b4df11f0bf,0x8246ce6bf64d4df11f0bf,0x8246ce64d4df11f0bf,0x8246ce58b4df4041330bf,0x8246ce6bf58b4df1330bf,
  0x8246ce58b4df1330bf,0x6ce6bf64d58b4df13a0bf,0x8246ce64d58b4df13a0bf,0x8246ce64d58b4df1780bf],12,[
  0x6a800000ea80000,0x4a80000068c0000,0x180024490ca80006,0xff910400fe01050,0x68c00000ea80000,0x16c016c90ba80006,0xff910700ff01079,0x78800030fa80000,
  0x1080109014c0,0x2e1006a800010ca0
]),
(#[0x8246ce64d58b4df18c0bf,0x8246ce64d58b4df1aa0bf,0x8246ce64d58b4df1dc0bf,0x8246ce64d58b4df22f0bf,0x8246ce64d58b4df2300bf,0x8246ce64d58b4df2320bf,0x8246ce64d58b4df2670bf,0x8246ce64d58b4df26b0bf,
  0x8246ce64d58b4df26c0bf,0x8246ce64d58b4df2710bf,0x8246ce64d58b4df2880bf,0x8246ce64d58b4df28d0bf],12,[
  0xca800000ca80000,0x63fa006a80001,0x135018a042780ca8,0x140015e01800,0xca0000006a8,0x49740ca800060ca8,0x1600136017301950,0x6a800001380,
  0x6a8000008a8,0xca8
]),
(#[0x8246ce64d58b4df2990bf,0x8246ce64d58b4df2d30bf,0x8246ce64d58b4df3220bf,0x8246ce64d58b4df3880bf,0x8246ce64d58b4df3b80bf,0x8246ce64d58b4df3b90bf,0x8246ce64d58b4df3d10bf,0x8246ce64d58b4df4040bf,
  0x8248076ce58b4df4040bf,0x8247f16ce64d4df4040bf,0x8247c96ce64d58b4040bf,0x8246ce64d58b4df4b10bf],12,[
  0xaa800010e080000,0x59b00e80000953b0,0x12d01630126018c0,0x12f014d012e01550,0x18d061d50ca80008,0x1560129017601250,0xca8000714e012c0,0x1770124018e06fe0,
  0x212b016401280,0x814f06fe00e28,0x110218f06fe00ca8,0x12a0165012701780,0x68c00001570,0x68c0000068c,0x4a80000068c
])],
[(#[0x8246ce64d58b4df4ba0bf,0x8246ce64d58b4df4c20bf,0x8246ce64d58b4df4c30bf,0x8246ce64d58b4df4ca0bf,0x8246ce64d58b4df4d70bf,0x8246ce64d58b4f04df0bf,0x8246ce64d58b55e4df0bf,0x8246ce64d58b56f4df0bf,
  0x8246ce64d58b5724df0bf,0x8246ce64d58b5734df0bf,0x8246ce64d58b57c4df0bf,0x8246ce64d58b5854df0bf],12,[
  0x6a05b590ca80008,0x1220158011c01790,0x1a8000812301500,0x11b017a010006cc2,0x1210120011f01660,0xe306cd20ca00008,0x11e0167011a017b0,0x2a8000212101510,
  0x8a80008119017c0,0x114417d006346ce2,0x1200159011d01680,0xa3800000aa80000,0x1a8000804a80000,0x1030113019006c96,0x1180117011601690,0xd706ca60a280008,
  0x115016a011201910,0x6a8000011801520,0x5b06cb60ca80008,0x114016b011101920,0x117015a0
]),
(#[0x8246ce64d59d58b4df0bf,0x8246ce64d60058b4df0bf,0x8246ce64d62958b4df0bf,0x8246ce64d63958b4df0bf,0x8246ce64d63a58b4df0bf,0x8246ce64d63f58b4df0bf,0x8246ce64d64558b4df0bf,0x8246ce65864d58b4df0bf,
  0x8246ce69864d58b4df0bf,0x8246ce6a464d58b4df0bf,0x8246ce6b864d58b4df0bf,0x8246ce6bf64d58b4df0bf],12,[
  0x4ac000004ac0000,0x4a8000708aa0000,0x17e010d019306b99,0x1100106010f0,0x80ca800000e88,0x194004b06be90aa8,0x15b010e017f010c0,0xe8c00001100,
  0x8aa00000728,0x7fd70ca800070ca2,0x1030180010001950,0x106016c0
]),
(#[0x8a36ce6bf64d58b4df0bf,0x8a38246bf64d58b4df0bf,0x8246ce6c364d58b4df0bf,0x8247486ce64d58b4df0bf,0x8247996ce64d58b4df0bf,0x8247ac6ce64d58b4df0bf,0x8247c96ce64d58b4df0bf,0x8247d26ce64d58b4df0bf,
  0x8247f16ce64d58b4df0bf,0x8247f56ce64d58b4df0bf,0x8248076ce64d58b4df0bf,0x8248106ce64d58b4df0bf],12,[
  0x181019600f080003,0x91a90e08000510a0,0x10b016e018201970,0xf2916d006880002,0x68c000008a80000,0x2a800000e0c0000,0x2e80000068a0000,0xca8000004e80000,
  0xfa00000
]),
(#[0x8246ce64d58b4df0bf,0x87b8246ce64d58b4df0bf,0x88b8246ce64d58b4df0bf,0x8978246ce64d58b4df0bf,0x89f8246ce64d58b4df0bf,0x8a38246ce64d58b4df0bf,0x8248076ce6bf58b4df0bf,0x8248076ce58b4df0bf,
  0x8247f16ce6bf64d4df0bf,0x8247f16ce64d4df0bf,0x8247c96ce6bf64d58b0bf,0x8247c96ce64d58b0bf],12,[
  0xba800000ea80000,0xca4000008aa0000,0xe6800000da80000,0x19809bf204a80007,0x93104018301010,0x16e00ea800021060,0x992702a800080093,0x1070183010201990,
  0x41080103000a3,0xa3182018100ea8,0x8df702a800081080,0x1079198010501990,0x41090100000b3,0xb3197019600ea8,0x1090
]),
(#[0x8246ce64d58b4df4040c1,0x8246ce64d58b4df4040c3,0x8246ce64d58b4df4040c5,0x8246ce64d58b4df4040c6,0x8246ce64d58b4df4040c7,0x8246ce64d58b4df4040c8,0x8246ce64d58b4df4040c9,0x8246ce64d58b4df4040ca,
  0x8246ce64d58b4df4040cb,0x8246ce64d58b4df48a0cb,0x8246ce64d58b4df4040cd,0x8246ce64d58b4df4040ce],12,[
  0x77840ca80001,0xf600e8800010ca8,0x114c00e0c0001,0x668000277840ea2,0xca000015b787834,0x20e28000054b7,0x2778473020e08,0x5b988b140624,
  0x5ae70e2800010668
]),
(#[0x8246ce64d58b4df4040cf,0x8246ce64d4df4a14040d0,0x8246ce64d58b4df4040d0,0x8246ce64d58b4df4040d3,0x8246ce64d58b4df4040d4,0x8246ce64d58b4df4040d5,0x8246ce64d58b4df4040d6,0x8246ce64d58b4df4040d7,
  0x8246ce64d6294040ea0d8,0x8246ce64d58b4042060d8,0x82464d58b4df40427e0d8,0x8246ce64d58b4c84040d8],12,[
  0x61800050e280000,0x56315d765c166096,0x62a80688000419e0,0x119e0564173b6,0x66800015cc806a8,0x61d80a2800015cc8,0x75cc80e280001,0x59b855c5735201a8,
  0x828055c1735659b4,0x1cb01be00ca40002,0x13d280aa80001,0xea00001514101a8,0x6fe0
]),
(#[0x8246ce64d58b4df4040d8,0x8247bb64d58b4df4040d8,0x8246ce64d5a14df4040d8,0x8246ce64d6294df4040d8,0x8246ce64d58b4df4040d9,0x8246ce64d58b4040fb0da,0x8246ce64d58b4df4040da,0x8246ce64d58b4df4040db,
  0x8246ce64d58b4df4040dc,0x82472464d58b4df4040dc,0x8246ce64d58b4df4040de,0x8246ce64d58b4df4040e0],12,[
  0xa28000102a80000,0x646401a800016fe0,0x6e9302a80001,0xaa800000e68,0xca800000aa8,0x102e8000006a8,0x6a80000750404a8
]),
(#[0x8246ce64d58b4df4040e1,0x8246ce64d58b4df4040e2,0x88b6ce64d58b4040ea0e3,0x8246ce64d58b4040fb0e3,0x88b6ce64d58b40413a0e3,0x8246ce58b4df4042680e3,0x82464d58b4df40426d0e3,0x6ce64d58b4df4042710e3,
  0x6ce64d58b4df4042750e3,0x8246ce64d58b4df3c20e3,0x8246ce64d58b4c44040e3,0x8246ce64d5794df4040e3],12,[
  0x173720e680001,0xca8000375780a68,0x71b001b801ba0,0x249020f025f00aa8,0x23002200234021b0,0x2a0929c908a80005,0x6293929b92a20,0x2194235440890aa8,
  0x7258420842634,0x207526454a2408a8,0x214524c521552375,0x29254bb402a80003,0x4c690aa800072944,0x4d744a844d294b34,0xaa800064c394af9,0x53e553a553c573c2,
  0xaa8000554155395,0x58a858786fe058e8,0x59c40aa8000658c8,0x555159f475d853a5,0x59e4
]),
(#[0x8246ce63e58b4df4040e3,0x7406ce64d58b4df4040e3,0x8246ce64d58b4df4040e3,0x8346ce64d58b4df4040e3,0x88b6ce64d58b4df4040e3,0x8247cb64d58b4df4040e3,0x8246ce65958b4df4040e3,0x8246ce6a258b4df4040e3,
  0x8246ce64d5a04df4040e3,0x8246ce64d6264df4040e3,0x8246ce64d58b4f44040e3,0x88b8246ce64d58b4040e3],12,[
  0x539555910aa80006,0x55b1741655515571,0x78896cf702a80003,0x73c20aa800076fe0,0x741659b475d853b5,0xa28000383705561,0x36d1783807426,0x6d278420743608a8,
  0x5415880902a80009,0x87e059e4938058c8,0x878896fe055b1,0x58a853e5947202a8,0x87e0556159f48858,0x94a602a800086cf7,0x5a048ad358b853f5,0x76d078fb06c67,
  0x587853c5956102a8,0x93805571885859b4,0x53d5957102a80007,0x558188686c975898,0x88e40a2800059928,0x946995858a756458,0x8a8588f408a80005,0x6d379ca49595
]),
(#[0x8246ce64d58b4df42a0e3,0x8246ce64d58b5524df0e3,0x8246ce64d58b4df4040e4,0x8246ce64d58b4df4040e5,0x8246ce64d58b4df4040e6,0x8246ce64d58b4df4040e7,0x8246ce64d58b4df4040e8,0x8246ce64d58b4df4040e9,
  0x8246ce64d58b4040fb0ea,0x8246ce64d62940411d0ea,0x8246ce64d4df40411f0ea,0x88b6ce64d58b40413a0ea],12,[
  0x58e853b502a80007,0x5591947259c49561,0x58f802a800078809,0x948259d496976cc7,0xea800018df255a1,0x73d206c800035561,0x2a8000359b45385,0x159a475e853b5,
  0x2a8000173c20ea8,0x73e20688000775d8,0x7416599475f85375,0x6a80000703984b0,0x6a800000ea80000,0xea80000
]),
(#[0x82464d58b4df4041490ea,0x8246ce64d58b4df1790ea,0x8246ce64d58b40418d0ea,0x88b6ce64d58b4041aa0ea,0x8246ce64d6294041dc0ea,0x8246ce64d58b4df1dd0ea,0x8246ce64d58b4df1e60ea,0x8246ce64d58b4042060ea,
  0x8246ce64d58b4042100ea,0x8246ce58b4df4042190ea,0x8246ce58b4df40421f0ea,0x82464d58b4df4042310ea],12,[
  0x1a402ad000760002,0x6a8000106a80000,0x20caa00002f70,0x1a501c800a8c,0xca8000006a8,0x413806a900010e28,0xe2800000e280000,0x6a80000
]),
(#[0x8246ce64d58b4042340ea,0x6ce64d58b4df4042380ea,0x8246ce64d58b4c324d0ea,0x8246ce64d58b4df24d0ea,0x8246ce64d58b4df2510ea,0x8246ce64d4c34042620ea,0x8246ce64d4df4042620ea,0x8246ce64d4df4042640ea,
  0x8246ce58b4df4042680ea,0x8246ce58b4c34042690ea,0x8246ce58b4df4042690ea,0x82464d58b4c340426c0ea],12,[
  0x6a800000ca40000,0x1a7044e40fa00003,0x5aa00001a60,0x3a340ea0000306a8,0xe2800001a801bf0,0x6a800000e280000,0x1aa03a390fa00003,0xe2800001a90,
  0xca2
]),
(#[0x82464d58b4df40426c0ea,0x8247d264d58b40426c0ea,0x82464d58b4df40426d0ea,0x82464d58b4df40426e0ea,0x8246ce64d58b40426e0ea,0x8247ac64d58b40426e0ea,0x8246ce64d58b40426f0ea,0x8246ce64d58b4042700ea,
  0x8246ce64d58b4042730ea,0x82464d58b4df4042740ea,0x8246ce64d58b4042740ea,0x6ce64d58b4c34042750ea],12,[
  0x49d90ca00001,0x10e2800000c08,0xe2800014a390c2a,0x4a440c0a00014a34,0xa6a00000ca80000,0xc2800000a2a0000,0x6a200030a2a0000,0x1ab01b204bb4
]),
(#[0x6ce64d58b4df4042750ea,0x82464d58b4df4042790ea,0x6ce64d58b4df40427a0ea,0x82464d58b4df40427e0ea,0x8246ce64d58b4042850ea,0x8246ce64d58b4042860ea,0x8246ce64d4df4042890ea,0x8246ce64d4df40428c0ea,
  0x8247ac64d58b4df28d0ea,0x8246ce58b4df40428e0ea,0x82464d58b4df4042960ea,0x82464d58b4df4042a00ea],12,[
  0x6a8000006a80000,0x6a8000006a80000,0x3413206a80001,0x45a145b75032068a,0xca8000006a80000,0x2ea20caa0001,0xc0e000006a8,0xc28
]),
(#[0x82464d58b4df4042a20ea,0x6ce64d58b4df4042a30ea,0x8246ce58b4df4042a40ea,0x82464d58b4df4042a60ea,0x6ce64d58b4df4042a70ea,0x82464d58b4df4042a90ea,0x8246ce64d58b4042db0ea,0x8246ce64d58b4043110ea,
  0x8246ce64d6294043220ea,0x8246ce64d58b4df35b0ea,0x8247ac64d58b4df3880ea,0x8246ce64d58b4df38a0ea],12,[
  0x6a800000e280000,0xca800000ca80000,0xca8000006a80000,0x154b00e290001,0xc8a0005569806a9,0x1ca01cc057f006e9,0x5f700ca000031c70,0xc6800041ac05944,
  0x1d001d101d2064c0,0xca80000
]),
(#[0x8246ce58b4df40438e0ea,0x8247ac64d58b4df3c10ea,0x8246ce64d58b4df3c20ea,0x8246ce64d58b4df3c40ea,0x8246ce64d58b4df3ce0ea,0x8246ce64d4df4a14040ea,0x82464d58b4df4a74040ea,0x82464d58b4df4a94040ea,
  0x8246ce64d6294b14040ea,0x8246ce64d58b4b24040ea,0x8246ce64d58b4bb4040ea,0x8246ce64d58b4be4040ea],12,[
  0x1ad00a280001,0x6a80000092a,0x655506a0000306a8,0xe0800021ae05954,0xca8000053255f96,0x6e80001082a0000,0x556206a800011cb0,0x25ae90e290001,
  0x609263920e28
])],
[(#[0x8246ce64d58b4c34040ea,0x8866ce64d58b4c34040ea,0x8247ac64d58b4c34040ea,0x8247d264d58b4c34040ea,0x8246ce69e58b4c34040ea,0x8246ce64d61e4c34040ea,0x8246ce64d58b4c44040ea,0x8246ce64d58b4c64040ea,
  0x8246ce64d58b4c84040ea,0x8246ce64d58b4cc4040ea,0x8246ce64d58b4d24040ea,0x8247ac64d58b4d24040ea],12,[
  0x1bf06fe006a20003,0x71230ca000071b20,0x1a801c001a601d30,0xc0a00031a901bb0,0x21b601c105808,0x41b901c2006a0,0x1c301d407ba30da0,0x7ba80ca000071bb0,
  0x1aa01c301a701d50,0xe2900011ab01c00,0x6fe006a900016fe0,0x36fe006aa0001,0x1c406fe060b806a8,0x6fe00e280001,0xc0a
]),
(#[0x8246ce64d58b4d34040ea,0x8246ce64d58b4d54040ea,0x88b6ce64d58b4d74040ea,0x8246ce64d58b4d84040ea,0x8246ce64d58b4dd4040ea,0x8246ce58b5024df4040ea,0x82464d58b50e4df4040ea,0x82464d58b5104df4040ea,
  0x8246ce64d5754df4040ea,0x8246ce64d5794df4040ea,0x8246ce64d57b4df4040ea,0x8246ce64d5834df4040ea],12,[
  0x1bf06fe00e280002,0x1c506fe00e280003,0x1bc00ca800021b30,0x686806aa00011b80,0x1c606fe006a20003,0xe2800001b20,0x5cc30c2800010ca8,0x6a800000e280000,
  0xe0800020e280000,0x533566c4
]),
(#[0x82464d5ac58b4df4040ea,0x82464d5b758b4df4040ea,0x82464d5c958b4df4040ea,0x8246ce63e58b4df4040ea,0x82467364d58b4df4040ea,0x82467d64d58b4df4040ea,0x8246c164d58b4df4040ea,0x8246c364d58b4df4040ea,
  0x8246cb64d58b4df4040ea,0x7446ce64d58b4df4040ea,0x8246ce64d58b4df4040ea,0x8336ce64d58b4df4040ea],12,[
  0x1ce00a280001,0xca800000ca8,0x6e090c8a000106a8,0x48600010ca80000,0x20ca800008350,0x1b701cf008a8,0x206a8000006a8,0x552174460e28
]),
(#[0x8696ce64d58b4df4040ea,0x8746ce64d58b4df4040ea,0x8856ce64d58b4df4040ea,0x8866ce64d58b4df4040ea,0x8956ce64d58b4df4040ea,0x8246dd64d58b4df4040ea,0x8246de64d58b4df4040ea,0x8246f264d58b4df4040ea,
  0x8246f564d58b4df4040ea,0x82470f64d58b4df4040ea,0x82471864d58b4df4040ea,0x82472464d58b4df4040ea],12,[
  0x534573f20e040005,0x11c7059647608,0xe2800021d0009a8,0xe28000255317456,0xe2800001b9084f0,0x271f90c0e0001,0x11b506fe00a28,0x6a8000173000c0a,
  0x75000c0a00026fe0,0x6fe006a400021c80,0x750902e800011c90
]),
(#[0x82473364d58b4df4040ea,0x82474564d58b4df4040ea,0x82475964d58b4df4040ea,0x82476a64d58b4df4040ea,0x82478164d58b4df4040ea,0x82479c64d58b4df4040ea,0x8247ac64d58b4df4040ea,0x8247bb64d58b4df4040ea,
  0x8247bf64d58b4df4040ea,0x8247cb64d58b4df4040ea,0x8247d264d58b4df4040ea,0x8247ed64d58b4df4040ea],12,[
  0x3a800010c2a0000,0x6fe0068800016fe0,0x536588190e040006,0x1ca0764959749390,0x175790e280001,0xc0a0001773906a8,0x6fe00a2000027789,0x87f00e2800031cb0,
  0x6a800046fe05541,0x1b80788983806fe0,0x16fe002a80001,0x778908aa
]),
(#[0x8247f364d58b4df4040ea,0x82480c64d58b4df4040ea,0x8246ce65958b4df4040ea,0x8246ce67258b4df4040ea,0x8246ce68058b4df4040ea,0x8246ce68d58b4df4040ea,0x8246ce69658b4df4040ea,0x8246ce69e58b4df4040ea,
  0x8246ce6a258b4df4040ea,0x8246ce6b058b4df4040ea,0x8246ce6b258b4df4040ea,0x8246ce6b758b4df4040ea],12,[
  0x176990e280001,0x6a8000375d906a8,0x1ba06cf77426,0x503a80000043a,0x8ae3535594b60e04,0xca800001cc05984,0x38f3006a80001,0x1bc06d07839606a8,
  0x43a00000ca80000,0x6a80000
]),
(#[0x8248076ce58b4df4040ea,0x8246ce64d5954df4040ea,0x8246ce64d59e4df4040ea,0x8246ce64d5a04df4040ea,0x8246ce64d5a54df4040ea,0x8246ce64d5c34df4040ea,0x8246ce64d5e54df4040ea,0x8246ce64d5fc4df4040ea,
  0x8246ce64d6144df4040ea,0x8246ce64d61e4df4040ea,0x8246ce64d6264df4040ea,0x8246ce6b464d4df4040ea],12,[
  0x68c000006a80000,0x6a8000006a80000,0x68c000006680000,0x1d1009a80001,0x106a800000ca8,0x6a800001c2006a8,0x6a80000
]),
(#[0x8247f16ce64d4df4040ea,0x8246ce64d58b4e54040ea,0x8246ce64d58b4ee4040ea,0x8246ce64d58b4f24040ea,0x8246ce64d58b4f34040ea,0x8246ce64d58b4f44040ea,0x8246ce64d58b4f74040ea,0x8246ce64d58b4fa4040ea,
  0x8246ce64d58b5074040ea,0x8246ce64d58b50a4040ea,0x8246ce64d58b5124040ea,0x8246ce64d58b5294040ea],12,[
  0xca8000006a80000,0x6e8000004aa0000,0xe6800000ea80000,0xca800000ca80000,0xe2800000ca80000,0xca800000ea80000
]),
(#[0x8246ce64d58b53c4040ea,0x8246ce64d58b5564040ea,0x8246ce64d59158b4040ea,0x8246ce64d5b758b4040ea,0x8246ce64d5b958b4040ea,0x8246ce64d61158b4040ea,0x8246ce64d61558b4040ea,0x8246ce64d61658b4040ea,
  0x8246ce64d61a58b4040ea,0x8246ce64d61e58b4040ea,0x8246ce64d62558b4040ea,0x8246ce64d62958b4040ea],12,[
  0x1d2009a80001,0x10ca8000006a8,0x8a200006e040c68,0xf2800030e280000,0x11b401bf07ba4,0xe2800001bf00da8,0x67800000ca00000,0xea80000
]),
(#[0x8247ac64d62958b4040ea,0x8247d264d62958b4040ea,0x8246ce6a064d58b4040ea,0x8246ce6c164d58b4040ea,0x8246ce6c864d58b4040ea,0x8247416ce64d58b4040ea,0x8247c96ce64d58b4040ea,0x8498246ce64d58b4040ea,
  0x8528246ce64d58b4040ea,0x8868246ce64d58b4040ea,0x88b8246ce64d58b4040ea,0x89d8246ce64d58b4040ea],12,[
  0x1a500caa0001,0x106a800000ca8,0x6a20003835501a2,0x11b201cd08375,0x6a800001b200ca8,0x8a200000ca00000,0xca800000ca00000,0x1af00ce00001
]),
(#[0x8866ce64d58b4040ea,0x89f88b6ce64d58b4040ea,0x8a388b6ce64d58b4040ea,0x88b8247ac64d58b4040ea,0x88b8247d264d58b4040ea,0x8246ce64d61e4040ea,0x8246ce6b864d6294040ea,0x8247f56ce64d6294040ea,
  0x8978246ce64d6294040ea,0x8246ce64d58b4df41b0ea,0x8246ce64d58b4df4260ea,0x8246ce64d58b4df42a0ea],12,[
  0x3e26b100ea80006,0x8d71b6084f51b90,0x295a50db80001,0x1b209d140ea8,0x200a3000010c8e,0x4226b200ea80006,0x8e71c108f351c20,0x107b90ea80001,
  0xca800011bf00ea8,0x6a400001a40,0x6a800000e28
]),
(#[0x8247ac64d58b4df42b0ea,0x8246ce64d58b4df4730ea,0x8246ce64d58b4df48a0ea,0x8246ce64d58b5484c30ea,0x8246ce64d58b5334df0ea,0x8246ce64d58b5484df0ea,0x8246ce64d58b5524df0ea,0x8247ac64d58b55e4df0ea,
  0x8246ce64d5ed58b4df0ea,0x8246ce64d5f658b4df0ea,0x8247ac64d60058b4df0ea,0x8246ce69564d58b4df0ea],12,[
  0x58080caa0001,0x406a4000005a8,0x1d401d507dd20ea2,0xe2800001d30,0x206a8000006aa,0x8af258230caa,0x67800000e28,0x6a800000c2a
]),
(#[0x8247996ce64d58b4df0ea,0x87b8247ac64d58b4df0ea,0x8246ce64d58b4df4040eb,0x8246ce64d58b4df4040ec,0x8246ce64d58b4df4040ed,0x8246ce64d58b4df4040ee,0x8246ce64d58b4df4040ef,0x8246ce6cb64d58b4040ef,
  0x8246ce64d58b4040ef,0x8978246ce64d58b4040ef,0x8246ce64d58b4df4040f2,0x8246ce64d58b4df4040f5],12,[
  0xc1e000106a80000,0x71f40e2800018bb2,0xe6800000ea80000,0x2a8000002a80000,0x1dc084b502780007,0xe091d901db00d50,0xea800001d80,0x8a8000008e8,
  0x2a8
]),
(#[0x8246ce64d58b4df4040f7,0x8246ce64d58b4df4040f8,0x8246ce64d58b4df4040f9,0x8246ce64d4df40411f0fb,0x8246ce6bf64d40411f0fb,0x8246ce64d40411f0fb,0x6ce6bf64d58b40413a0fb,0x8246ce64d58b40413a0fb,
  0x8246ce64d58b4041aa0fb,0x8246ce64d58b4042320fb,0x8246ce64d58b4042710fb,0x8246ce64d58b4042990fb],12,[
  0xe2800000e280000,0x68630e280001,0x25890aa8000602a8,0x1e600fe01e692580,0x30ea800000fe9,0x1e70224029490688,0xca800000e800000,0xa2800000aa80000,
  0xaa80000
]),
(#[0x8246ce64d58b4042d30fb,0x8246ce64d58b4043220fb,0x8246ce64d58b4043880fb,0x8246ce64d58b4043b80fb,0x8246ce64d58b4043b90fb,0x8246ce64d58b4043c00fb,0x8246ce64d58b4043d10fb,0x8246ce64d58b42d4040fb,
  0x8246ce64d58b4b14040fb,0x8246ce64d58b4ba4040fb,0x8246ce64d58b4c24040fb,0x8246ce64d58b4c34040fb],12,[
  0x854b00aa80001,0x23a007095a600e80,0x2250205022c02040,0x64d008a800082060,0x22d01ff024f00730,0x7203022602020,0x250010006b0002a8,0x12a7201023b01fe0,
  0x62800020e280000,0xca800080f3722b0,0x1ea2251004b26b30,0x12a722e0200023c0,0xaa800010a380000,0x5ae90e0800085562,0x1fa025201f702650,0x722701fd022f0,
  0x1f6026606fe00a28,0x1fc023d01f902530,0x26706fe00ca00008,0x23e01f8025401f50,0x22801fb0
]),
(#[0x8246ce64d58b4d74040fb,0x8246ce64d58b4df4040fb,0x8248076ce58b4df4040fb,0x8247f16ce64d4df4040fb,0x8246ce64d58b55e4040fb,0x8246ce64d58b56f4040fb,0x8246ce64d58b5724040fb,0x8246ce64d58b5734040fb,
  0x8246ce64d58b5774040fb,0x8246ce64d58b5854040fb,0x8246ce64d5a258b4040fb,0x8246ce64d60058b4040fb],12,[
  0x26806fe00aa80008,0x23f0117425501205,0x2a8000023001f34,0x2a8000002a80000,0xca800000a380000,0x26906c6601a80008,0x1f2024001e501ef0,0xa2800081f401f30,
  0x1ee026a01d706c76,0x1f4022901f102410,0x1f00242004a80002,0x5b86c860ca80008,0x11d124301ed026b0,0x8aa00001f302310,0x4ac0000
])],
[(#[0x8246ce64d62958b4040fb,0x8246ce64d63958b4040fb,0x8246ce64d63a58b4040fb,0x8246ce64d63c58b4040fb,0x8246ce64d64558b4040fb,0x8246ce65b64d58b4040fb,0x8246ce69864d58b4040fb,0x8246ce6a464d58b4040fb,
  0x8246ce6b864d58b4040fb,0x8246ce6bf64d58b4040fb,0x8a36ce6bf64d58b4040fb,0x8a38246bf64d58b4040fb],12,[
  0x4a8000708aa0000,0x25601eb026c06b59,0x127310391ec0,0x806a800000e88,0x26d005206b690aa8,0x232010c625701ea0,0x6b000001273,0x6b0000007a0,
  0x83750aa800070ca2,0x1e502580100026e0,0xe08000310392440,0x51e8025908425,0x25a026f09ca90a28,0x1e902450
]),
(#[0x8246ce6c164d58b4040fb,0x8247406ce64d58b4040fb,0x8247996ce64d58b4040fb,0x8247ac6ce64d58b4040fb,0x8247c96ce64d58b4040fb,0x8247d26ce64d58b4040fb,0x8247f16ce64d58b4040fb,0x8247f56ce64d58b4040fb,
  0x8248076ce64d58b4040fb,0x8248106ce64d58b4040fb,0x8246ce64d58b4040fb,0x87b8246ce64d58b4040fb],12,[
  0x8a8000006a80000,0xe0c00000a280000,0x68a000002a80000,0x6c8000002e80000,0xe8200000ca80000,0xba800000ea80000
]),
(#[0x88b8246ce64d58b4040fb,0x8978246ce64d58b4040fb,0x89f8246ce64d58b4040fb,0x8a38246ce64d58b4040fb,0x8248076ce6bf58b4040fb,0x8248076ce58b4040fb,0x8247f16ce6bf64d4040fb,0x8247f16ce64d4040fb,
  0x8247996ce64d58b4df0fb,0x8247996ce6bf64d58b0fb,0x8247996ce64d58b0fb,0x8246ce64d58b4df4040fc],12,[
  0xae8000008aa0000,0xe6800000da80000,0x2700992304a80007,0xc31e6025b01010,0x24500ea800021039,0x8fb102a8000800c3,0x105925b010202710,0x41e701e5000d3,
  0xd325a025900ea8,0x702a800001e70,0x1e6927108df702a8,0x100000e310492700,0xe326f00ea80002,0xea80000
]),
(#[0x8246ce64d58b4df4040fe,0x8246ce64d58b4df4040ff,0x8246ce64d58b4df404100,0x8246ce64d58b4df404101,0x8246ce64d58b4f7404101,0x8246ce64d58b4df404103,0x8246ce64d58b4df404104,0x8246ce64d58b4df404105,
  0x8246ce64d58b4df404106,0x8246ce64d58b4df404107,0x8246ce64d58b4df404108,0x8246ce64d58b4df404109],12,[
  0xa2a00010e840000,0x750506a800012240,0x75040e280001,0x55610e080001049a,0x6a800010ea80000,0x106e800007305,0xea8000059b40ca0,0xea80000
]),
(#[0x8246ce64d58b4df40410a,0x8246ce64d58b4df40410b,0x82473364d58b4df40410b,0x8246ce64d58b4df40410c,0x8246ce64d58b4df40410e,0x8246ce64d58b4df40410f,0x8246ce64d58b52940410f,0x8246ce64d58b4df404111,
  0x8246ce64d58b5334df111,0x8246ce64d58b4df404113,0x8246ce64d58b53c404113,0x8246ce64d58b4df404115],12,[
  0xe80000106a80000,0x88290c2a000253b5,0x10e2800005405,0xe280001778404ac,0x20ca800007574,0x2778473720668,0x15a138b770e08,0x9a8000176440e28,
  0x73c20ea000072770,0x74d6590477187734,0x86105307
]),
(#[0x8246ce64d58b4df404116,0x8246ce64d58b5524df116,0x8246ce64d58b4df404117,0x8246ce64d58b556404117,0x8246ce64d58b4c3404118,0x8246ce64d58b4df404118,0x8247ac64d58b4df404118,0x8247d264d58b4df404118,
  0x8247ed64d58b4df404118,0x8246ce64d58b4ee404118,0x8246ce64d62958b404118,0x88b8246ce64d58b404118],12,[
  0x778473c20ea80002,0x58588ba706a80002,0x773406a80001,0x77840e22000306a8,0xe280001279027a0,0x6fe00e0800017784,0x16fe00a2a0001,0xe2200006fe00aa8,
  0xca800000ea80000
]),
(#[0x8247ac64d58b55e4df118,0x87b8246ce64d58b4df118,0x8246ce64d58b4df40411c,0x8246ce64d58b4df404120,0x8246ce64d58b4df404121,0x8246ce64d58b4df404122,0x8246ce64d58b4df404123,0x8246ce64d5f658b4df123,
  0x8246ce64d58b4df404124,0x8246ce64d5fc4df404124,0x8246ce64d58b4df404125,0x8247ac64d58b4df404125],12,[
  0x158230ea80001,0xaa800028bb70e28,0xea80000224014c0,0xe2800070e880000,0x7698593878447412,0x38680531174c6,0x5918785474120628,0x59288bf7068c0002,
  0x769806a80001,0x10688000006a8,0x6fe0068c
]),
(#[0x8247f564d58b4df404125,0x8247fd64d58b4df404125,0x82481064d58b4df404125,0x8978246ce64d4df404125,0x8247ac64d60058b4df125,0x87b8246ce64d58b4df125,0x8246ce64d58b4df404128,0x8246ce64d58b4df404129,
  0x8246ce64d58b4df40412a,0x8246ce64d62558b40412a,0x82464d58b4df40413a12b,0x8246bf64d58b4df40412b],12,[
  0x16fe004a60001,0xad000016fe0042c,0x28100ea600017309,0xe88000103ac0000,0x14c004ac00022810,0x74620e8800072249,0x746675d875d452f5,0xe28000186b052f1,
  0x30678000075d4,0x284028492ad0084a,0x286986a0082a0005,0x286028702879
]),
(#[0x8246ce64d58b4df40412b,0x8247ac64d58b4df40412b,0x8247d264d58b4df40412b,0x82480464d58b4df40412b,0x8247f564d6294df40412b,0x8978246ce64d4df40412b,0x8246ce64d58b4df40412d,0x8246ce64d58b4df40412f,
  0x8246ce64d58b4df404134,0x8246ce64d58b4df404135,0x8246ce69564d58b4df135,0x8246ce58b4df404388136],12,[
  0xc1a000106880000,0x6fe00c2800017500,0x6fe00a280001,0x28400ea800010aa8,0x2249224008aa0002,0xaa8000706880000,0x78685a5378647472,0x3871074765a57,
  0x5a33787474720628,0x5a438be706280002,0x28c028d00a480003,0x28a0
]),
(#[0x8246ce64d58b4df404136,0x8247ac64d58b4df404136,0x82481964d58b4df404136,0x8246ce6b858b4df404136,0x89f8246ce58b4df404136,0x8246ce64d58b4df404138,0x8246ce64d58b4df404139,0x6ce64d58b4df40415313a,
  0x82464d58b4df40415313a,0x8246ce64d58b4df1e613a,0x8246ce64d58b40420613a,0x8246ce58b4df40421f13a],12,[
  0xe88000206a20000,0x6a0000128a06fe0,0x5a2706a800016fe0,0x228e00e680001,0x14c914c007a8,0xa6800000688,0xe0800000aa8,0xe2800000e80
]),
(#[0x6ce64d5744df40423213a,0x6ce64d58b4df40423213a,0x72e64d58b4df40423213a,0x8a364d58b4df40423213a,0x6ce64d58b4df40423413a,0x6ce64d58b4df40423813a,0x6ce64d58b4df40424413a,0x8246ce64d58b4df25113a,
  0x8246ce64d4df40426413a,0x82464d58b4df40427913a,0x6ce64d58b4df40427a13a,0x6ce64d58b4df40427f13a],12,[
  0x129300ca80001,0x8a200014bb00aa8,0x29980e1800012990,0xa2800000aa80000,0x4f200a280001,0xe1800000e28,0x51600a2800010e28,0x51610e800001
]),
(#[0x8246ce64d58b40428513a,0x82464d58b4df4042a213a,0x6ce64d58b4df4042a313a,0x8246ce64d58b4df35b13a,0x8246ce64d58b4df38a13a,0x82464d58b4df4043bb13a,0x8246ce64d58b4df3bd13a,0x8246ce64d58b4df3bf13a,
  0x8246ce64d58b4df3c213a,0x6ce64d58b4df49640413a,0x8246ce64d4df4a140413a,0x6ce64d58b4df4aa40413a],12,[
  0x9a800000e280000,0x4f220e800001,0x10ca000000ea0,0xe2800006c500aa8,0xe2800000e280000,0x6e100e810001,0x6ed00a2900010e80
]),
(#[0x6ce64d58b4df4c540413a,0x82464d58b4df4c540413a,0x8246ce64d58b4c740413a,0x8246ce64d58b4c940413a,0x8246ce64d58b4cc40413a,0x8246ce64d58b4cd40413a,0x88b6ce64d58b4d740413a,0x6ce64d58b4e64df40413a,
  0x6ce64d58b5064df40413a,0x6ce64d58b5074df40413a,0x82464d58b50e4df40413a,0x82464d61558b4df40413a],12,[
  0x16d2209a20001,0xe2800006d320ca2,0xe8000000e800000,0x9a800040e280000,0x29b92a302a5929e9,0xca10001086a0000,0x8aa00006e18,0x6f8208a8000209a8,
  0x2910
]),
(#[0x6ce6bf64d58b4df40413a,0x8a36bf64d58b4df40413a,0x6ce6c864d58b4df40413a,0x6ce6c964d58b4df40413a,0x6fc6ce64d58b4df40413a,0x72c6ce64d58b4df40413a,0x7946ce64d58b4df40413a,0x7c56ce64d58b4df40413a,
  0x7c96ce64d58b4df40413a,0x8246ce64d58b4df40413a,0x8316ce64d58b4df40413a,0x8346ce64d58b4df40413a],12,[
  0x29496fe006880003,0x29a90e2800022940,0x712306a2000329a0,0xaa8000129502949,0x6fe00e8100012949,0x36fe00aa80001,0x296029896fe00e28,0x29496fe0068a0003,
  0x2a800002970,0xe8800000e28,0xca8
]),
(#[0x83e6ce64d58b4df40413a,0x8416ce64d58b4df40413a,0x8496ce64d58b4df40413a,0x8616ce64d58b4df40413a,0x8696ce64d58b4df40413a,0x8746ce64d58b4df40413a,0x8836ce64d58b4df40413a,0x8866ce64d58b4df40413a,
  0x88b6ce64d58b4df40413a,0x89d6ce64d58b4df40413a,0x8246fd64d58b4df40413a,0x82472464d58b4df40413a],12,[
  0xca000000ca00000,0xe2800000aa80000,0x9a800000e840000,0xea000000a280000,0x8ea00010ca80000,0x6fe00e2800012900,0x52d188200a680003,0x71f0
]),
(#[0x82472e64d58b4df40413a,0x82476a64d58b4df40413a,0x82478164d58b4df40413a,0x82479c64d58b4df40413a,0x8247cb64d58b4df40413a,0x8a382464d58b4df40413a,0x8a388b64d58b4df40413a,0x8246ce65658b4df40413a,
  0x8246ce65958b4df40413a,0x8246ce65c58b4df40413a,0x8246ce67258b4df40413a,0x8246ce68058b4df40413a],12,[
  0x29906fe00e080002,0x172200e840001,0xe28000372500e28,0x46fe052e58839,0x6fe058c894690e80,0x6fe00a28000129b9,0x206740c380001,0x352b594c20e28,
  0x2a2058a895850e80,0x58e488e80e080003,0x8b280e08000329c0,0xb08000129d058d4,0x8bb0
])],
[(#[0x8246ce68d58b4df40413a,0x8246ce69658b4df40413a,0x8246ce69e58b4df40413a,0x8246ce6a258b4df40413a,0x8246ce6b058b4df40413a,0x8246ce6b758b4df40413a,0x8076ce6bf58b4df40413a,0x8248076ce58b4df40413a,
  0x8246ce64d59b4df40413a,0x8246ce64d5a04df40413a,0x8246ce64d5a44df40413a,0x8246ce64d5a54df40413a],12,[
  0xe2800020e840000,0xea0000052c594f6,0x58b896c30e800003,0x30e0800002a30,0x29e058f48c030e08,0x2a707fd306880004,0xe48000129f02a40,0x95b10e28000291a0,
  0x8a750e2800035295,0xe0800022a095878,0xe28000252618908,0x52718918
]),
(#[0x8246ce64d5c34df40413a,0x8246ce64d5e54df40413a,0x8246ce64d5fc4df40413a,0x8976ce64d6004df40413a,0x8246ce64d6144df40413a,0x8246ce64d61e4df40413a,0x8246ce64d6264df40413a,0x8976ce64d6294df40413a,
  0x8246ce6b464d4df40413a,0x8976ce6b864d4df40413a,0x7f16ce6bf64d4df40413a,0x7f16ce64d4df40413a],12,[
  0x58888a910e0c0003,0x209a800002a19,0x152a595c10ea0,0xe28000095d10b2c,0xe2800030ea00000,0x12a5958988aa1,0xe280002284009a8,0xda4000052818928,
  0x2a49837102a80007,0x29f01e702a601080,0x29a00ea800021099,0x8421
]),
(#[0x8247f16ce64d4df40413a,0x8977f56ce64d4df40413a,0x8246ce64d58b4df40413b,0x8246ce64d58b4df40413c,0x8246ce64d58b4df40413d,0x8246ce64d58b4df40413e,0x8246ce64d58b4df40413f,0x8246ce64d58b4df404140,
  0x8246ce64d58b4df404141,0x8246ce64d58b4df404142,0x8696ce64d58b4df404142,0x8246ce64d58b4df404143],12,[
  0x29a09ca00e800002,0x29409d100e240002,0xe8400000e280000,0xca200000e900000,0xa6800000ea40000,0xe8400010ca80000,0x10e8400007030,0x70400a28
]),
(#[0x8746ce64d58b4df404143,0x8246ce64d58b4df404144,0x8976ce64d58b4df404144,0x8247ac64d58b4df404144,0x8a382464d58b4df404144,0x8a782464d58b4df404144,0x8246ce64d58b55e4df144,0x8246ce64d60058b4df144,
  0x87b8247ac64d58b4df144,0x8246ce64d58b4df404145,0x82464d58b5734df404146,0x8246ce64d58b4df404146],12,[
  0xe28000009a80000,0x12a800ea40001,0xa2800016fe00e28,0x6fe00a2800016fe0,0x158680e280001,0xe2800002a800e28,0x8ba00030aa80000,0x2a902aa02ab0,
  0xe08
]),
(#[0x8247ac64d58b4df404146,0x8247d264d58b4df404146,0x8a382464d58b4df404146,0x8a882464d58b4df404146,0x8a388b64d58b4df404146,0x8246ce64d62958b404146,0x88b8247d264d58b404146,0x8246ce64d58b4df404148,
  0x8246ce64d58b4df40414a,0x82464d62958b4df40414b,0x8246ce64d58b4df40414b,0x82464d58b4df40414b],12,[
  0x171f90c0e0001,0xaa800016fe00638,0x6fe0063800016fe0,0x106740a380001,0xa3000011a490ea8,0xe0800000020,0x8a900000688,0x8ea00000e08
]),
(#[0x88b82464d58b4df40414b,0x89d82464d58b4df40414b,0x8246ce64d58b4df40414d,0x8246ce64d58b4df404151,0x8246ce64d58b4df404152,0x6ce6bf64d58b4df404153,0x8246bf64d58b4df404153,0x6ce64d58b4df404153,
  0x8246ce64d58b4df404153,0x8a36ce64d58b4df404153,0x82464d58b4df404153,0x8a382464d58b4df404153],12,[
  0x86a0001083a0000,0x106a800006a63,0xcaa000114c00e0c,0x2b490e0800082240,0x2b601e802b6910a0,0x810a92b401e89,0x2b7910b02b590a28,0x2b501e992b701e90,
  0x6a8000010b9,0xe6800000e68,0xa6800000ea8
]),
(#[0x8246ce64d58b4df404155,0x8246ce64d58b4df404158,0x8246ce64d58b4df40415e,0x8246ce64d58b4df40415f,0x8246ce64d58b4df404162,0x8246ce64d58b4df404167,0x8246ce64d58b4df404168,0x8246ce64d58b4df40416c,
  0x8246ce64d58b4df40416d,0x8246ce64d58b4df40416e,0x8246ce64d58b4df404170,0x8246ce64d58b4df404172],12,[
  0x2a800000a280000,0x62800030a280000,0x2c5065475cc8,0xe08000004b8,0xe80000008a8,0x7784062800010aa8,0xe80000802a80000,0x56917ba6573178d4,
  0x5741706056977ba0
]),
(#[0x8246ce64d58b4df404173,0x8246ce64d58b4df404175,0x8246ce64d58b4df40417a,0x8246ce64d58b4df40417c,0x8246ce64d58b4df40417d,0x8246ce64d58b4df40417e,0x8246ce64d58b4df38717f,0x8246ce64d58b4df38817f,
  0x8246ce64d58b4df3b917f,0x8246ce64d58b4df40417f,0x8248106ce58b4df40417f,0x8246ce64d58b55e4df17f],12,[
  0x561778e50e080003,0x56970ea000015697,0xca8000806a80000,0x51f776e8525778f5,0x53b77fd054b78373,0x5247790506280003,0x54b706a8000153b7,0x2db06fe005a80004,
  0xca800042d702d90,0x2d802da02dc06fe0,0x6fe00f800001,0xa8200000a28,0xa38
]),
(#[0x8246ce64d60058b4df17f,0x87b8246ce64d58b4df17f,0x8246ce64d58b4df404182,0x8246ce64d63958b4df182,0x8246ce64d63a58b4df182,0x8246ce64d64558b4df182,0x8246ce6bf64d58b4df182,0x8246ce64d58b4df182,
  0x8246ce64d58b4df404183,0x8246ce64d58b4df404184,0x8246ce64d58b4df404186,0x8246ce64d58b4df404188],12,[
  0xba8000008ac0000,0x4a80007068c0000,0x2e402df02e707a57,0x124312b92e00,0x83770aa800080e88,0x2e501ec62e802243,0x812432e2010f6,0x2e9014c07fd70aa8,
  0x2e3020192e601eb0,0xea8000012b9,0x2ea004ac00010ea8,0xe28000106680000,0x53b7
]),
(#[0x8246ce64d58b4df404189,0x8246ce64d58b4df40418a,0x8246ce64d58b4df40418e,0x8246ce64d58b4df404190,0x8246ce64d58b4df404191,0x8246ce64d58b4b9404192,0x8246ce64d58b4ba404192,0x8246ce64d58b4df404192,
  0x8246ce64d58b55e404192,0x88b8246ce64d58b404192,0x8246ce64d58b4df404194,0x8246ce64d63958b404194],12,[
  0xe2800000ea80000,0x877840ca80001,0x761851d576120aa8,0x83705561837651d4,0x556706a800015567,0x2f366fe006840004,0xe4800042f002f30,0x2f102f402f566fe0,
  0xa38000002a80000,0x2a8000008aa0000,0x2f96828404a80007,0x12892df62f902df0,0x1283
]),
(#[0x8246ce64d63a58b404194,0x8246ce64d64558b404194,0x8246ce64d58b404194,0x8246ce64d58b4df404195,0x8246ce64d58b4df404197,0x8246ce64d58b4df404198,0x8246ce64d58b4df40419a,0x8246ce64d58b4df40419d,
  0x8246ce64d58b4df40419f,0x8246ce64d58b4df4041a2,0x8246ce64d58b4df4041a3,0x8246ce64d58b4df4041a5],12,[
  0xaa800080e880000,0x1fe32fb622468374,0x12832f8010d62fa0,0x6b800000ea80000,0x55670e800001,0x20e2800000ea8,0x1560179140ca8,0xe800001778806a8,
  0xca8000054b1,0x4ac
]),
(#[0x82464d63a58b4df4041ab,0x8246ce64d58b4df4041ab,0x82481064d58b4df4041ab,0x82464d58b4df4041ab,0x6ce64d63958b4df4041ad,0x6ce64d64558b4df4041ad,0x8246ce64d58b4df4041ad,0x87b6ce64d58b4df4041ad,
  0x88b6ce64d58b4df4041ad,0x8246ce64d58b4df4041ae,0x8246ce64d58b4df4041af,0x8246ce64d58b4df4041b0],12,[
  0xe80000006a00000,0xea800000a820000,0x30566fe006840004,0x6a0000430503080,0x3060309030766fe0,0xba8000008a80000,0xe48000008aa0000,0xcaa00000e0c0000
]),
(#[0x8246ce64d58b4df4041b4,0x8246ce64d61558b4df1b4,0x8246ce64d62958b4df1b4,0x8246ce64d58b4df1b4,0x6ce64d61558b4df4041c0,0x6ce64d62958b4df4041c0,0x6ce64d58b4df4041c0,0x8246ce64d58b4df4041c0,
  0x8246ce64d58b4df1e61c9,0x8246ce64d58b4df4041c9,0x8246ce64d58b4df4041ca,0x8246ce64d58b4df4041cd],12,[
  0x66a75cc806280004,0xea00007315031a0,0x3160317031b07f67,0x3100314030f0,0x31800ea8000408aa,0x7312031503110,0x310032b971830e28,0x310932b032c032c9,
  0xea8000008aa0000,0x62800000a280000,0x62800010aa80000,0x2a800007784
]),
(#[0x8246ce64d58b4df1e61d0,0x8246ce58b4df40421f1d0,0x8246ce64d58b4df4041d0,0x82464d5ac58b4df4041d1,0x8246ce64d58b4df4041d1,0x8246ce64d5ac58b4df1d1,0x82464d5ac58b4df1d1,0x8246ce64d58b4df1d1,
  0x8246ce5c958b4df4041d5,0x8246ce64d58b4df4041d5,0x8246ce58b4df4041d5,0x8246ce64d5754df4041de],12,[
  0x38c03e0008a80008,0x39c03b4039803d10,0x8a8000839d03a60,0x448045f843c846c0,0x44c84500447845d0,0x5622789508a80008,0x62a77dd063947ba1,0x3a800036da67070,
  0x4344055e25ec7,0x62a755f278a506a8,0x7d3705a800043470,0x8342033d03480,0x344033f034a009a8,0x342008a634905e17,0x34b00ca8000633c0,0x3480343034703400,
  0x7ef30b2800030879,0x6a8000435003560,0x354062a75cc47d31,0x351035500aa80006,0x860356035203540,0x35c00e280001
]),
(#[0x8246ce64d58b4df4041de,0x8246ce64d58b4df1e61e1,0x6ce64d58b4df4042381e1,0x8246ce64d58b4df4041e1,0x8246ce64d58b4df4041e2,0x8246ce64d58b4df4041e5,0x8246ce64d58b4042061e6,0x8246ce64d58b5732061e6,
  0x8246ce64d58b2061e6,0x8246ce58b4df40421f1e6,0x8246ce58b5734df21f1e6,0x8246ce64d58b4df21f1e6],12,[
  0x8639406a80001,0x3d3038b03e100ca8,0x3b5039a03be03970,0x4d500ca8000839b0,0x4c704b804c284aa8,0x84b784c004b98,0x8378521278b50ca8,0x7fd051e779435ae7,
  0x78c50628000359b7,0x6a8000159b75202,0x6068c00005ae7,0x36603e903e980b38,0x363036503620,0x60a2800000ea8,0x37003ca047880b28,0x4369036d03620,
  0x36f0399039600da0,0x36e0
]),
(#[0x8246ce58b4df21f1e6,0x6ce64d58b4df4042381e6,0x6ce64d58b5734df2381e6,0x6ce64d58b4df2381e6,0x8246ce64d58b4df2381e6,0x8246ce64d58b4df2d31e6,0x8246ce64d58b4df31a1e6,0x8246ce64d58b4df3221e6,
  0x8246ce64d58b4df3881e6,0x8246ce64d58b4df3b91e6,0x8246ce64d58b4df3d11e6,0x8246ce64d58b4df4041e6],12,[
  0x36a036f00fa80004,0x68c000036b036e0,0x3b004df80b280006,0x3690375036303760,0x8a800000ea80000,0x7569006280001,0x38103e306fe004a8,0x38503a9038303c30,
  0x3e406fe00e800008,0x3b3037813c403800,0xca8000738403aa0,0x3d1037c23e506395,0x238203ab03b40,0x93d206fe00e80,0x12223e6068600ca8,0x20573c501fd23d30,
  0x68c000012e73b50
])],
[(#[0x8956ce64d58b4df4041e6,0x8246ce6b058b4df4041e6,0x8246ce64d61a58b4041e6,0x8246ce64d58b4df4b01e6,0x8246ce64d58b4df4b11e6,0x8246ce64d58b4df4b51e6,0x8246ce64d58b4df4ba1e6,0x8246ce64d58b4df4c31e6,
  0x8246ce64d58b4df4d71e6,0x8246ce64d58b5014df1e6,0x8246ce64d58b55e4df1e6,0x8246ce64d58b56d4df1e6],12,[
  0x68c00000a280000,0x1a800070a280000,0x3c60378036406d68,0x37f03ac037e0,0x3d0002aa00020ca8,0x6d880e08000833e4,0x3b6037903d403210,0x837d03ad037c0,
  0x3d5031306d780ca0,0x3ae037a03c703780,0x6d980e08000837b0,0x3c8012d43d6006a5,0x1f753b702044,0x60aa800000aa8,0x36803e706eb10ca8,0x37703af036c0
]),
(#[0x8246ce64d58b56f4df1e6,0x8246ce64d58b5724df1e6,0x8246ce64d58b5734df1e6,0x8956ce64d58b5734df1e6,0x8247f564d58b5734df1e6,0x82481064d58b5734df1e6,0x8246ce6b058b5734df1e6,0x8246ce6b864d5734df1e6,
  0x8247f56ce64d5734df1e6,0x8246ce64d58b57d4df1e6,0x8246ce64d58b5854df1e6,0x8246ce64d5c458b4df1e6],12,[
  0x1a800080ca80000,0x1fb936703e807b37,0x37401f8137103c90,0x3e907ba70b280007,0x3b0036c03ca03640,0x7c170a2800083740,0x3cb01a9936503ea0,0x337401a8136d0,
  0x3b9037208f3904a8,0x3eb08ef90ae00005,0x639503bb036e0,0x36603ec097e60ea8,0x537503cb036c0,0x36f03f009aa10d60,0x788000339503d80,0x3da037303f10,
  0x83620ca800080aa8,0x3cc011283ed01d78,0x1f813b8011a1,0xca8
]),
(#[0x8246ce64d5c958b4df1e6,0x8246ce64d5cb58b4df1e6,0x8246ce64d5ed58b4df1e6,0x8246ce64d60058b4df1e6,0x8246ce64d61a58b4df1e6,0x8246ce64d62958b4df1e6,0x8246ce64d63a58b4df1e6,0x8246ce64d64558b4df1e6,
  0x8246ce66264d58b4df1e6,0x8246ce69864d58b4df1e6,0x8246ce6a464d58b4df1e6,0x8246ce6b064d58b4df1e6],12,[
  0x35003cd00e080002,0xa2800000aa80000,0xa28000004ac0000,0x688000008aa0000,0x7336ec108a80008,0x12963d701ff63ee0,0x728000012533ba0,0x8aa00000e8c0000,
  0xca00000
]),
(#[0x8246ce6b864d58b4df1e6,0x8246ce6bf64d58b4df1e6,0x8247ac6ce64d58b4df1e6,0x8247d26ce64d58b4df1e6,0x8247f56ce64d58b4df1e6,0x8248106ce64d58b4df1e6,0x8246ce64d58b4df1e6,0x8468246ce64d58b4df1e6,
  0x87b8246ce64d58b4df1e6,0x88b8246ce64d58b4df1e6,0x8958246ce64d58b4df1e6,0x8978246ce64d58b4df1e6],12,[
  0xaa800080ca20000,0x1ee03ef00d707fb7,0x11e93ce01fb93d90,0x68a00000e0c0000,0xfa0000004e80000,0xba800000ea80000,0x8aa00000e0c0000,0xca400000a280000
]),
(#[0x89f8246ce64d58b4df1e6,0x8a38246ce64d58b4df1e6,0x8956ce64d58b4df1e6,0x8246ce6b058b4df1e6,0x8246ce64d61a58b5731e6,0x8246ce64d61a58b1e6,0x8246ce64d58b4df4041eb,0x8246ce64d58b5724df1eb,
  0x8246ce64d58b5734df1eb,0x8246ce64d58b5854df1eb,0x8246ce6bf64d58b4df1eb,0x8246ce64d58b4df1eb],12,[
  0xe6800000da80000,0x8b63d800ea80008,0x1a811a993da03b90,0xea8000008833bb0,0x1aa98d040a280007,0x3ea037003ec03640,0x3f000ea800063760,0x3eb01aa93f1008c6,
  0x8068c00000893,0x3f6040207b4701a8,0x1f913f803fd01fc9,0x7ba70a2800083f90,0x3fe0367840303a30,0x83f903fb03f70,0x4040224883720ca8,0x3fc011b13ff01138,
  0x7fd70aa800081f91,0x40101ef0405014c0,0x11f940001fc9,0xea8
]),
(#[0x8246ce64d58b4df4041ed,0x8246ce64d58b4df4041ef,0x8246ce64d58b4df4041f1,0x8246ce64d58b4df4041f2,0x8246ce64d58b4df4041f3,0x8246ce64d58b4df4041f9,0x8246ce64d58b56d4df1f9,0x8246ce64d58b56f4df1f9,
  0x8246ce64d58b5734df1f9,0x8246ce64d63a58b4df1f9,0x8246ce64d58b4df1f9,0x8246ce64d58b4df4041ff],12,[
  0x68c00010ea80000,0x5cc406a800023a30,0x59b70ca000013530,0x68c00000ea80000,0x417079870ca80006,0x4100414040e040d0,0xa2800080ca80000,0x368841803a307ba7,
  0x40f0415040e04160,0xea800000e880000,0x5cc47ef106a00003,0x6397
]),
(#[0x8246ce64d58b4df404204,0x8246ce64d58b4df40420b,0x8246ce64d58b4df40420d,0x8246ce64d58b4df40420e,0x8246ce64d58b4df40420f,0x8246ce64d58b4df404216,0x8246ce58b4df40421f21b,0x6ce64d58b4df40423821b,
  0x8246ce64d58b4df40421b,0x8246ce64d58b4df40421c,0x6ce58b5734df40423821f,0x6ce64d58b4df40423821f],12,[
  0x7784778704a80003,0x3a380ea800014220,0x5cc4345806b80002,0x5ae40e280001,0x3a300aa800020aa8,0x46d808a800083a38,0x464843a846d043a0,0x8446846404460,
  0x4d604a904d680aa8,0x4c404b604c484a98,0x79220aa800084b68,0x7fd1523679255233,0x361d77fd961d4,0x61d75cc480b106a0,0x45604ce00a280006,0x3698431036904318,
  0x4b584b500da00004,0x43004308
]),
(#[0x6ce58b4df40423821f,0x8246ce58b4df40423821f,0x8246ce58b4df4042d321f,0x8246ce58b4df40431a21f,0x8246ce58b4df40432221f,0x8246ce58b4df40434b21f,0x8246ce58b4df40438821f,0x8246ce58b4df4043b921f,
  0x8246ce58b4df4043d121f,0x8246ce58b4df49440421f,0x8246ce58b55e4df40421f,0x8246ce58b56d4df40421f],12,[
  0x42e043080ea80004,0x8a8000042e84300,0xa2800070a280000,0x434846f036c06dc0,0x8438845203807,0x470031316dd00aa8,0x4530380745c04331,0x80aa800004368,
  0x3792471062a10aa8,0x4540435245d045f8,0x80e2800004378,0x472007026de00e28,0x45e01fa2460811c2,0x6df00a5800011267,0xa2800070a380000,0x476040e047686fe0,
  0x4320455040e8
]),
(#[0x8246ce58b56f4df40421f,0x8246ce58b5724df40421f,0x8246ce5755734df40421f,0x8246ce58b5734df40421f,0x8956ce58b5734df40421f,0x8247f558b5734df40421f,0x82481058b5734df40421f,0x8246ce58b5754df40421f,
  0x8246ce64d5754df40421f,0x8246ce5754df40421f,0x8246ce58b5854df40421f,0x8246ce5ad58b4df40421f],12,[
  0x46106fe002a80002,0x47787d8308a80008,0x1f593f7847703f70,0xa28000742f01f51,0x473036a0475860c4,0x742e0444036b8,0x36c047887dd30a28,0x42f0456036c84780,
  0x47987e330a280008,0x1a6936d8479036d0,0x5b8000342f01a61,0x7463042d04808,0x36e047f858240a90,0x4300466036f847a0,0x47b0610406a80003,0x60340628000433d8,
  0x6445046585bf4,0x4450610446580e28,0x833c847404420,0x47e80e317fa60a68,0x4620115847c01f18,0x8e800001f51
]),
(#[0x8246ce5ed58b4df40421f,0x8246ce60058b4df40421f,0x8246ce62958b4df40421f,0x8246ce64558b4df40421f,0x8246ce64d58b4df40421f,0x8956ce64d58b4df40421f,0x82481064d58b4df40421f,0x8246ce69858b4df40421f,
  0x8246ce6b058b4df40421f,0x8246ce6b858b4df40421f,0x8247f56ce58b4df40421f,0x8246ce58b4df40421f],12,[
  0x8ac00000a280000,0x8a8000908aa0000,0x47d0202347d868e1,0x464012c646482026,0x5cc40da0000412c3,0x8465046585cc7,0x81a95d0481a10868,0x466008f646685d07,
  0x603402a0000308f3,0xe98000046705cc7,0x60c760c40da80004,0x8e8000146504658,0x40ea200006104,0x4650443046580ea8,0x4438
]),
(#[0x84b8246ce58b4df40421f,0x87b8246ce58b4df40421f,0x8958246ce58b4df40421f,0x8978246ce58b4df40421f,0x89f8246ce58b4df40421f,0x8956ce58b4df40421f,0x82481058b4df40421f,0x8246ce61a58b57340421f,
  0x8246ce64d61a58b40421f,0x8246ce61a58b40421f,0x8246ce58b5724df404222,0x8246ce58b5734df404222],12,[
  0x9230923809a80002,0xa2800000ba80000,0xda800000ae80000,0x444046680ea80008,0x4638463044484660,0xaa800081a611a69,0x4450467006e56df8,0x40923061074438,
  0x481097e30a280007,0x479036c81a793700,0x8ef1086800074310,0x47f05ee79aa95de4,0xea8000647a00906,0x475047a0473047f0,0x1a800081a794800,0x48903f8048987d93,
  0x48401f611f693f88,0x44e07dd30a280008,0x371848a0371048a8,0x48404870
]),
(#[0x8246ce58b5854df404222,0x8246ce64d58b4df404222,0x8246ce58b4df404222,0x8246ce64d5734df404227,0x8246ce64d58b4df404227,0x8246ce6b864d4df404227,0x82464d5ac58b4df404229,0x8246ce64d58b4df404229,
  0x8246ce64d58b4df40422a,0x8246ce64d58b4df40422e,0x82464d58b5734df404235,0x8246ce64d58b4df404235],12,[
  0x14c17fd60ca80008,0x116848b01f2848c8,0x69800001f614880,0xf2000040ea80000,0x4910493049404960,0x5cc744e00ea00003,0x46580e2000034920,0xa28000049506037,
  0x161d70a280001,0xa5800035cc70ea0,0x849b044e03a30,0x4a0037204a180428,0x49e042d049f03738,0xea2000049c0
]),
(#[0x8247f564d58b4df404235,0x82464d58b4df404235,0x6ce64d58b4df4042d3238,0x6ce64d58b4df40431a238,0x6ce64d58b4df40431b238,0x6ce64d58b4df404322238,0x6ce64d58b4df404388238,0x6ce64d58b4df4043b9238,
  0x6ce64d58b4df4043d1238,0x6ce64d58b4df49c404238,0x6ce64d58b55e4df404238,0x6ce64d58b56d4df404238],12,[
  0xae800000a220000,0x2a800070aa80000,0x4a584d9037406e70,0x38474a684ca0,0x6e800e8000080a28,0x4cb043614da032a1,0x838474be037b1,0x4db032e26db008a8,
  0x4bf038264c1837d2,0x80e2800004372,0x12324dc06e100e28,0x4c0020674cc04c28,0xba8000012f7,0x6f110ca800060a38,0x40f84dd040f04dd8,0x42f0
]),
(#[0x6ce64d58b56e4df404238,0x6ce64d58b56f4df404238,0x6ce64d58b5724df404238,0x6ce64d58b5734df404238,0x7f564d58b5734df404238,0x81064d58b5734df404238,0x6ce6b058b5734df404238,0x6ce64d58b5744df404238,
  0x6ce64d58b5854df404238,0x6ce64d5ed58b4df404238,0x6ce64d60058b4df404238,0x6ce64d62958b4df404238],12,[
  0xca800000ca80000,0x4de86fe002680007,0x4cd03f984de03f90,0x71240a2800074840,0x37484df037404df8,0x4a8000342f04ce0,0x549c04e6884f9,0x4e004e5881a90ae0,
  0xea800064b404300,0x4e1037504e187e33,0x8a8000042f03758,0x4e486fe004a80008,0x4cf011884e201f48,0xa2800004c301211,0x8aa000004ac0000
]),
(#[0x6ce64d64558b4df404238,0x6ce66a64d58b4df404238,0x6ce69864d58b4df404238,0x6ce6b064d58b4df404238,0x6ce6b864d58b4df404238,0x6ce64d58b4df404238,0x7f56ce64d58b4df404238,0x8246ce64d58b4df404238,
  0x87b6ce64d58b4df404238,0x8956ce64d58b4df404238,0x8976ce64d58b4df404238,0x89f6ce64d58b4df404238],12,[
  0x4e386ed10ea00007,0x4c4820364e302033,0xda800004c40,0xe80000007a0,0xea800000ca2,0x8a8000006c8,0xa2800000e0c,0xda800000ae8
]),
(#[0x6ce6b058b4df404238,0x8246ce6b058b4df404238,0x6ce64d61a58b573404238,0x6ce64d61a58b404238,0x8246ce64d61a58b404238,0x8246ce64d58b4df40423a,0x8246ce64d58b4df40423c,0x8246ce64d58b4df40423d,
  0x6ce64d58b56d4df404245,0x6ce64d58b56f4df404245,0x6ce64d58b5734df404245,0x6ce64d58b4df404245],12,[
  0x8a800000ea80000,0x4e707c140a280007,0x4e1037481ab93760,0x4e500ea800064310,0x4e001ab94e600926,0x10a2800000913,0xe0c00024bb00ae8,0x9a800044bb03a30,
  0x4ea04ea84bb044e0,0x4f4870940ca80006,0x432041084f404100,0xa2800080ca80000,0x37704f584bb07124,0x43204f3037784f50,0xea80000
])],
[(#[0x8246ce64d58b4df404245,0x8246ce64d58b4df404255,0x8246ce64d58b4df4b9255,0x8246ce64d58b4df4ba255,0x8246ce64d58b4df4c3255,0x8246ce64d63a58b4df255,0x8246ce64d58b4df255,0x6ce64d58b4df4b940427b,
  0x6ce64d58b4df4ba40427b,0x6ce64d63a58b4df40427b,0x6ce64d58b4df40427b,0x8246ce64d58b4df40427b],12,[
  0x3a8000008a80000,0x509079e704a80007,0x5040381338394ff0,0x7ba20e0800085000,0x5070434550a03a35,0x84a5550503813,0x50b044e47dd20ca0,0x50603839508037e4,
  0xe8800004a64,0x70b104a800070ea8,0x5006518050005186,0xe08000838533859,0x37f551a64bb37122,0x3853517043855190,0xea800000e880000,0xe080000
]),
(#[0x8246ce64d58b4df4042ab,0x8246ce64d58b4df4042ac,0x8246ce64d58b4df35b2ad,0x8246ce64d58b4df4042ad,0x8596ce64d58b4df4042ad,0x8696ce64d58b4df4042ad,0x82474e64d58b4df4042ad,0x82476a64d58b4df4042ad,
  0x8246ce64d5d54df4042ad,0x8246ce64d6294df4042ad,0x8246ce64d58b5294042ad,0x8246ce64d58b4df4042ae],12,[
  0x5038413501a80008,0x5103796041315034,0x1a8000851c37080,0x79762e1448612e15,0x4f21419779704191,0x2d6444310ca00008,0x41275dd041115ed0,0x2a800074f115cf0,
  0x79804131798644e1,0x84f2170904137,0x2d7445512d750ca0,0x4147799041417996,0x2d850e8000084f21,0x415179a62d844561,0x84f61415779a0,0x2d9447612db50ca0,
  0x7990413741718c10,0x2dc50e8000084f41,0x41818c202da44781,0x54f517be041a7,0x8c384ee746110628,0x28c00057a989708,0x97188c484f074651,0x4ef104a800078198,
  0x4167976441619765,0xaa800014f317e24,0x4f21
]),
(#[0x8246ce64d58b4df4042af,0x8246ce64d58b4df4042b0,0x8246ce64d58b4df4042b1,0x8246ce64d58b4df4042b2,0x8246ce64d58b4df4042b3,0x8246ce64d58b4df4042b4,0x8246ce64d58b4df4042b6,0x8246ce64d58b4df4042b7,
  0x8246ce64d58b4df4042b9,0x8246ce64d58b4df4042bb,0x8246ce64d58b4df4042bc,0x85b6ce64d58b4df4042bc],12,[
  0x44e172540e800008,0x40c779b040c179b6,0xaa800014f217120,0x4f2108a800014f21,0x4137353706a80002,0x44e175740e820008,0x41377ba040b179c6,0xe0800034ed770a0,
  0x1413735377784,0x6a80001413702a8,0x41370ea000014137,0x3fa23fa501a80008,0x79d02f7450c479d8,0x2680008516450c7,0x503479e83a323a35,0x516470b0503779e0,
  0x3a923a9502680008,0x79f02f04504479f8,0x51645047
]),
(#[0x8746ce64d58b4df4042bc,0x82475264d58b4df4042bc,0x82478164d58b4df4042bc,0x8247bf64d58b4df4042bc,0x8246ce68a58b4df4042bc,0x8246ce64d58b53c4042bc,0x8246ce64d58b4df4042bd,0x8246ce64d58b4df4042be,
  0x8246ce64d58b4df4042bf,0x8246ce64d58b4df4042c0,0x8246ce64d58b4df38a2c1,0x8246ce64d58b4df4042c1],12,[
  0x3b023aa508a80008,0x7a002f1450547a18,0x268000851b45067,0x509496d03c323e35,0x518479f050372f34,0x3ca23e4502680008,0x50e72f4450a496e0,0xe08000851947e00,
  0x50b496f03c423e95,0x51a47bf950d72f54,0x3d223d2508180006,0x82b38c8051448c88,0x51573b3508a80008,0x508797b950748cb5,0xa28000151747c05,0x722508a800085164,
  0x7a204fe47a383a32,0x1516471214fd7,0xca0000151640a28,0x34120ca800035164,0x6a80002502760e5,0x50373452
]),
(#[0x8246ce64d58b4df4042c2,0x8246ce64d58b4df4042c3,0x8246ce58b4df40438e2c6,0x8246ce64d58b4df4042c6,0x8246ce64d58b4df4042c7,0x8246ce64d58b4df4042c9,0x8246ce64d58b4df4042cc,0x8246ce64d58b4df4042cd,
  0x8246ce64d58b4df4042ce,0x8616ce64d58b4df4042ce,0x82475664d58b4df4042ce,0x82479c64d58b4df4042ce],12,[
  0x3a32764402680008,0x50377dd04fc47af8,0x6280003513770c0,0x9503734527784,0x5df138a55fa10a48,0x5d11501760d14fa4,0xe48000852205113,0x4fb47ad83a357372,
  0x512370d050377ba9,0x3503706a80001,0x50374f947b1806a0,0x79e8313202a80007,0x70e032777a407986,0x79880aa800063347,0x70f0798033548273,0x14c5026800083364,
  0x82832e147a5814c2,0x62e177a502f74,0x7a6814f214f500a8,0x830a47a608293,0x9720164218e50268,0x2e172f948c502e44,0x18f5026800083054,0x8c602e54973016c2,
  0x30642fd42fa4
]),
(#[0x8247cb64d58b4df4042ce,0x8246ce68958b4df4042ce,0x8246ce69658b4df4042ce,0x8246ce64d58b5564042ce,0x8246ce64d58b4df4042cf,0x8246ce64d58b4df4042d0,0x8246ce64d58b4df4042d1,0x8246ce64d58b4df4042d2,
  0x8246ce64d58b4df35b2d3,0x8246ce64d58b4df38a2d3,0x8246ce58b4df40438e2d3,0x8246ce64d58b4df3942d3],12,[
  0x1652195502a80008,0x2fb48c702e649740,0x268000830742ed7,0x2e748c5817721775,0x30842e778c502f74,0x1802178504a80008,0x8dc02fc42e848ea3,0x1a8000830942e97,
  0x2e248db530471575,0x2e379bd42f8498d5,0x2e170f6206a80002,0x72f7402a80001,0x82a67a580e3202a8,0x70902dd77a702f67,0xd720d7502680008,0x7a8082832de47a88,
  0xca8000370b02de7,0x22d645fd06fe0,0x60e565400da8,0x6fe00ca800010a28
]),
(#[0x8246ce64d58b4df3c12d3,0x8246ce64d58b4df3e62d3,0x8246ce64d4df4a14042d3,0x8246ce64d5754df4042d3,0x8246ce64d58b4df4042d3,0x8596ce64d58b4df4042d3,0x85b6ce64d58b4df4042d3,0x8696ce64d58b4df4042d3,
  0x8746ce64d58b4df4042d3,0x8956ce64d58b4df4042d3,0x82472464d58b4df4042d3,0x82473364d58b4df4042d3],12,[
  0x16fe00ca80001,0xe0800016fe00ca8,0xe2800000945,0xa350aa800030aa8,0xaa800022d747a98,0xe8800032f0482b3,0x22d847aa80a45,0x2f1482c30aa8,
  0x8b66026800020a28,0x42a00002f24
]),
(#[0x82474e64d58b4df4042d3,0x82475264d58b4df4042d3,0x82475664d58b4df4042d3,0x82476a64d58b4df4042d3,0x82478164d58b4df4042d3,0x82479c64d58b4df4042d3,0x8247bf64d58b4df4042d3,0x8247cb64d58b4df4042d3,
  0x8247f364d58b4df4042d3,0x82480c64d58b4df4042d3,0x8246ce67258b4df4042d3,0x8246ce68758b4df4042d3],12,[
  0x97080c050aa80003,0x8c800aa800022d94,0x7a600aa800022f34,0xc250e8800033054,0xe2800022da49750,0x62800022f448c90,0xe28000230647ff0,0x2a800022f548ca0,
  0x6280000307483c0,0x628000006280000,0x8c380ae50aa80003,0x2db4
]),
(#[0x8246ce68958b4df4042d3,0x8246ce68d58b4df4042d3,0x8246ce69658b4df4042d3,0x8246ce6b058b4df4042d3,0x8246ce6b758b4df4042d3,0x8246ce64d58b4e34042d3,0x8246ce64d58b4ee4042d3,0x8246ce64d58b4f54042d3,
  0x8246ce64d58b4f74042d3,0x8246ce64d58b4ff4042d3,0x8246ce64d58b5294042d3,0x8246ce64d58b53c4042d3],12,[
  0x308482930aa80002,0x8eb30b050e880003,0x83f3062800022dc4,0xaa800003094,0xef208a800010628,0x4a8000106280000,0x1061800002cc7,0xa2800002c1704a8,
  0xaa80000
]),
(#[0x8246ce64d58b54a4042d3,0x8246ce64d58b5564042d3,0x8246ce64d58b55e4042d3,0x8246ce64d61a58b4042d3,0x8246ce64d62558b4042d3,0x8246ce6a064d58b4042d3,0x8247c96ce64d58b4042d3,0x8246ce69864d58b55e2d3,
  0x87b8246ce64d58b55e2d3,0x8246ce64d58b4df4042d4,0x8246ce64d58b4df4042d5,0x8246ce64d58b4df4042d6],12,[
  0x2eb70a280001,0x3014062800010628,0x62800000a280000,0x2a8000002a80000,0xa68000007a80000,0x71f406280001,0x3a800000ca8
]),
(#[0x8246ce64d58b4df4042d7,0x8246ce64d58b4df4042d8,0x8246ce64d58b4df4042d9,0x8246ce64d58b4df3d12da,0x8246ce64d58b4df4042da,0x8246ce64d58b55e4df2da,0x8246ce64d60058b4df2da,0x8246ce69864d58b4df2da,
  0x8247ac6ce64d58b4df2da,0x8246ce64d58b4df4042dc,0x8246ce64d58b4df4042dd,0x8246ce64d58b4df4042de],12,[
  0x172540aa80001,0xaa8000072250aa8,0x52e06fe00ca80005,0x528052a052c0,0xa3800000aa8,0x7280000062c,0x8aa00000e18,0x750502a800010ca8
]),
(#[0x8246ce64d58b4df4042e0,0x8246ce64d58b4df4042e2,0x8246ce64d58b4df4042e4,0x8246ce64d58b4df4042e5,0x8246ce64d58b4df4042e6,0x8246ce64d58b4df4042e7,0x8246ce64d58b4df4042e8,0x8246ce64d58b4df3882e9,
  0x8246ce64d58b4df4042e9,0x8246ce64d58b4ee4042e9,0x8246ce64d58b55e4042e9,0x8246ce64d58b55e4df2e9],12,[
  0x628000106a80000,0x7574062800017305,0x876440e280001,0x7b0814c277340a28,0x7fd02d2782e62d47,0x7784062800032e17,0x62800012e170f62,0x65400ca800047734,
  0x1534053505360,0x622000077840628,0x2eb704a20001,0xa38
]),
(#[0x8246ce64d60058b4df2e9,0x87b8246ce64d58b4df2e9,0x8246ce64d58b4df4042ec,0x8246ce6bf64d58b4df2ec,0x8246ce64d58b4df2ec,0x8246ce64d58b4df4042ed,0x8246ce64d58b4df4042ee,0x8246ce64d58b4df4042ef,
  0x8246ce64d58b4df4042f0,0x8246ce64d58b4df4042f1,0x8246ce58b4df40438e2f2,0x8246ce64d58b4c34042f2],12,[
  0x9a800010ca80000,0x8068c00008bb7,0x541014c07fd70ca8,0x53d0219953f02070,0xea800001409,0x73720e2800010ca8,0x14c573c20aa80008,0x2ee482d62d347ae8,
  0x6a800012e178370,0x73c202a800012e17,0xfa000030a280000,0x543054606fe0
]),
(#[0x8246ce64d58b4df4042f2,0x8246ce68058b4df4042f2,0x8246ce64d58b55e4042f2,0x8246ce64d62958b4042f2,0x88b8246ce64d58b4042f2,0x8246ce64d58b4df4042f4,0x8246ce6bf64d58b4042f4,0x8246ce64d58b4042f4,
  0x8246ce64d58b4df4042f5,0x8246ce64d58b4df4042f6,0x8246ce64d58b4df4042f7,0x8246ce64d58b4df4042f8],12,[
  0x1aa000002a80000,0x8aa00000a380000,0x2a8000008aa0000,0x224083750aa80008,0x2189550013005510,0xea8000013f954e0,0xe880000068c0000,0x2e170e280001,
  0xe28
]),
(#[0x8246ce64d58b4df4042f9,0x8246ce64d58b4f74042f9,0x8246ce64d58b4df4042fa,0x8246ce64d58b4df4042fb,0x8246ce64d58b4df4042fc,0x8246ce64d58b4df4042fd,0x8246ce64d58b4df3882fe,0x8246ce64d58b4df4042fe,
  0x8248106ce58b4df4042fe,0x8246ce64d58b55e4df2fe,0x87b8246ce64d58b4df2fe,0x8246ce64d58b4df4042ff],12,[
  0x75750aa80001,0x806a800000618,0x7ac814c275d50ca8,0x7ab02f7483732d54,0x2f7406a800012d17,0x375d506280001,0x553055406fe00ca8,0xb8800000aa80000,
  0xaa800000aa80000,0x68c0000
]),
(#[0x8246ce64d64558b4df2ff,0x8246ce64d58b4df2ff,0x8246ce64d58b4df404300,0x8246ce64d58b4df404302,0x8246ce64d58b4df404304,0x8246ce64d58b4df404305,0x8246ce64d58b4df404306,0x8246ce64d58b4df40430e,
  0x8246ce64d58b5734df30e,0x8246ce64d58b4df30e,0x8246ce64d58b4df404319,0x8246ce64d58b4df40431c],12,[
  0x224383770aa80008,0x136655a0214655b0,0xea8000013535580,0x2a800000a280000,0x17785062c0001,0xaa800002f740e80,0xb280008068c0000,0x386857003a307ba7,
  0x4a7056b0439056e0,0xca800080ea80000,0x3a31798644e179e4,0x4ec7710040a77b20,0x4f717d4406880008,0x3a3779e93a3179e3,0x4f817110
])],
[(#[0x8246ce64d58b4df40431d,0x8696ce64d58b4df40431d,0x82476564d58b4df40431d,0x82476a64d58b4df40431d,0x82479c64d58b4df40431d,0x8247f364d58b4df40431d,0x8246ce64d5fc4df40431d,0x8246ce64d58b52840431d,
  0x8246ce64d58b52940431d,0x8246ce64d58b55640431d,0x8246ce64d58b4df40431e,0x8246ce64d58b4df40431f],12,[
  0x7d94224801a80009,0x3fa17b4622424861,0x94bb13fa77b40,0x48717da422880e80,0x7b503fb17b562282,0x1a800084eb13fb7,0x23d2489197742538,0x4de13fa740218cc0,
  0x97d425480e800008,0x40318cd023e248a1,0x4a800084df14067,0x244248b199f92558,0x4e21427140418ce0,0x9904258804a80008,0x40518cf023f248c1,0x4a800094e414087,
  0x4a2748818dd52308,0x401798e03fc18ec8,0x266801a800084c31,0x3fd1977526624861,0x84cd13fd79774,0x267248d1267804a8,0x3fe797843fe19785,0x268804a800084ce1,
  0x3ff1979526e24971,0x84cf1400797a4,0x7b6648377db40e82,0x70303fa77ba03f41,0x7dd4068800084bb1,0x7b703f517b764861,0x4bb170443f57
]),
(#[0x8246ce64d58b4df404320,0x8246ce64d58b4df404321,0x8246ce64d58b4df35b322,0x8246ce64d58b4df38a322,0x8246ce58b4df40438e322,0x8246ce64d58b4df392322,0x8246ce64d58b4df394322,0x8246ce64d58b4df3e1322,
  0x8246ce64d58b4df3e6322,0x8246ce64d58b4df3fc322,0x8246ce64d4df4a4404322,0x8246ce64d6294ba404322],12,[
  0x44e17d9402a80008,0x3f277b803f217b86,0x2a800094bb17090,0x7b461d7248277dc4,0x70b43f377b903a31,0x60c00e8000084bb1,0x5de039615ee04431,0x94b515d003997,
  0x44115e2566a00c92,0x5d2560d538a15fe5,0xaa8000857a64b21,0x43b15f3130d16740,0x4ab15d5138f76131,0x5aa16fe00eb00003,0x66a50eb000045a81,0x3596559855975,
  0x67f568156fe006a4,0x67d569b00ea00004,0xcb1000467c567e5,0x57b6697569856a60,0x6bc52c010a880003,0x6fa10ac800076bb5,0x581057c957d95819,0x57c057d0
]),
(#[0x8246ce64d58b4be404322,0x8246ce64d58b4c0404322,0x8246ce64d58b4dc404322,0x8246ce58b5024df404322,0x8246ce64d50a4df404322,0x8246ce58b5134df404322,0x6ce64d58b5144df404322,0x8246ce64958b4df404322,
  0x6ce68664d58b4df404322,0x8246ce64d58b4df404322,0x82e6ce64d58b4df404322,0x84d6ce64d58b4df404322],12,[
  0x35316fb10e800008,0x39275f1238716012,0xe8000084ad15d42,0x3881630244e17dd4,0x4b1162c2393762f2,0x44e17dd40e800008,0x3a0769223a016928,0xa2800094ba168f2,
  0x34516f5843d16009,0x4ac15d3938d75e49,0x6b220a8800035790,0xe90000858066b12,0x3a317ba643e163f9,0x4ae163b938e763e9,0x44d179540e800008,0x3a116f084bb17120,
  0xe9000083a176f02,0x3a317ba643f16891,0x4b016871391768b1,0x44016e410e800008,0x4bb1712038917933,0xe80000839476e61,0x3a317ba644e17dd4,0x4bb171203a377ba0,
  0x7df41b180e800009,0x7bb03a717bc64511,0x84bb171203a87,0x7bd644f17de40ea8,0x71203a577bd03a51,0x4bb1
]),
(#[0x8596ce64d58b4df404322,0x8656ce64d58b4df404322,0x8696ce64d58b4df404322,0x8746ce64d58b4df404322,0x8856ce64d58b4df404322,0x8246d864d58b4df404322,0x8246ec64d58b4df404322,0x82472464d58b4df404322,
  0x82472f64d58b4df404322,0x82473364d58b4df404322,0x82474e64d58b4df404322,0x82476164d58b4df404322],12,[
  0x45517e240e800008,0x3af77be03af17be6,0xe9000084bb17120,0x3a917c0645217e04,0x4bb171203ac77bf0,0x7e341b280e800009,0x3b017c161b224561,0x84bb13b077c10,
  0x7c6645317e150aa8,0x71803ae77c203aa1,0x7e440e1000094e81,0x7c303ab17c464541,0x57c04e9171903ad7,0x92c41bd80e800009,0x7ba03db187464681,0x84d0172303a37,
  0x87a646e195240e80,0x73903a377ba03e21,0x962402e400084d81,0x82003dd18b364691,0x84d1177b04251,0x896646a193440ea0,0x76693a377ba03de1,0x93e404a600084d31,
  0x7d303df189d646b1,0x84d4177d94097,0x8c26476197640e80,0x79a03a377ba03e71,0x96e40e9000084dd1,0x7ba03e318cb646f1,0x4d917a193a37
]),
(#[0x82476564d58b4df404322,0x82476a64d58b4df404322,0x86976a64d58b4df404322,0x82478164d58b4df404322,0x82479c64d58b4df404322,0x8247bf64d58b4df404322,0x8247cb64d58b4df404322,0x8247f364d58b4df404322,
  0x82480c64d58b4df404322,0x82476a68d58b4df404322,0x8246ce64d58e4df404322,0x8246ce64d5914df404322],12,[
  0x477197840e800008,0x3a377ba03e818cd6,0xe8000084de17b50,0x8d00478197e41bf8,0x4df17c103a373e91,0x97f41c080e800008,0x3ea18d101bb24791,0xe9000084df13b07,
  0x3e418d2047019a24,0x4da17e1042417f60,0x47c19a6906840008,0x426181003ed18d40,0xe1000094e218000,0x3e518d5047119a09,0x4db17c39429785a0,0x9a490ea0000857d0,
  0x85c03ee18d7047d1,0x84e3183d04997,0x8d8047e199140684,0x8409407784b93ef1,0x9a39069400084e41,0x85e93e618d904721,0x84dc1802942a7,0x48119dd01c380e80,
  0x8d103e973e911c32,0x1de20a2800034e71,0xa8c000572a88783,0x729892f087934571,0x57e6
]),
(#[0x8246ce64d59c4df404322,0x8246ce64d5a14df404322,0x8246ce64d5a54df404322,0x8246ce64d5a84df404322,0x8246ce64d5ab4df404322,0x8246ce64d5b34df404322,0x8246ce64d5c34df404322,0x8246ce64d5d54df404322,
  0x8246ce64d5e54df404322,0x8246ce64d5ef4df404322,0x8246ce64d5fc4df404322,0x8246ce64d6004df404322],12,[
  0x93608ac3068a0003,0x45a106cc000476d8,0x8760893908ae3,0x8b73459189e50660,0x77e83d0793d03b21,0x328206a800034bd1,0xc8a0005745887f3,0x73f894b0881345b1,
  0x87d5062a000357f6,0xa8c000874b188d3,0x3b118a1345818b45,0x4bc178013cf79610,0x8eb346110e880004,0xaa800087aa89750,0x3b318f1345c18d25,0x4be17c613d5797c0,
  0x8ca38c950a220004,0x684000882c83d27,0x3b818f2846218de5,0x4c3184183d9798f0,0x8f3849d106280003,0x84f8
]),
(#[0x8696ce64d6004df404322,0x82476a64d6004df404322,0x8246ce68d6004df404322,0x8246ce64d6144df404322,0x8246ce64d61e4df404322,0x8246ce64d6264df404322,0x8246ce64d6294df404322,0x8696ce64d6294df404322,
  0x82476a64d6294df404322,0x8246ce68d6294df404322,0x8246ce64d6384df404322,0x8246ce6b464d4df404322],12,[
  0x8e951b9806200008,0x3b918f4849e14631,0x62200053da799b0,0x99e04a019de01c28,0x987506a0000799b0,0x3f1799e04a174807,0xaa800084e678f48,0x3b418ed845d190b1,
  0x4bf17e483d479a00,0x45f18ed50c820009,0x3d179a803b618d53,0x858164c117c48,0x8ee8464190d106a4,0x80383d779a983ba1,0x4651088e00054c41,0x582081a89aa88ef8,
  0x90e11b68088c0009,0x3bb18f0849374661,0x858303d879ab8,0x47a19df01c180a8c,0x4e019ab83eb19ae8,0x9885088c00085840,0x3f079ae8496747f7,0x358464e578f08,
  0x86588f584a310a88,0x45e190c106840008,0x3d679ad83b518f68,0x4c018041
]),
(#[0x8247f16ce64d4df404322,0x8246ce64d58b4e1404322,0x8246ce64d58b4e9404322,0x8246ce64d58b4ee404322,0x8246ce64d58b524404322,0x8246ce64d58b528404322,0x8246ce64d58b529404322,0x8696ce64d58b529404322,
  0x82476a64d58b529404322,0x8246ce64d600529404322,0x8246ce64d629529404322,0x8246ce64d58b53c404322],12,[
  0x46018f85068c0008,0x3d379ac83b718e23,0xea800084c218431,0x3bc192d344e17dd4,0x4c5172643bc792d9,0x44e17dd40ea00008,0x3c1793793bf195e3,0x6a400084c817594,
  0x3c01964348e17ef5,0x4c9177c43c279419,0x44e17dd40e900008,0x3c6796f93c3197b5,0xe8000084ca17a04,0x3c9197d544e17dd4,0x4cd17da43c9797d4,0x97e544e10ea80007,
  0x7e343ca797e43ca1,0x1d380e8000084ce1,0x3cb197f51d324561,0x84ce13cb797f4,0x1d4247811d580e80,0x97f43ca73ec19dd0,0x49f1062800044e11,0x68e959de09875,
  0x988549474651088c,0x8582090e19df0,0x97c548f17f650aa8,0x7c253c7798243c41,0x4cb1
]),
(#[0x8246ce64d58b556404322,0x8246ce64d62955e404322,0x8246ce6a064d58b404322,0x8247d26ce64d629404322,0x88b8246ce64d629404322,0x8246ce64d60055e4df322,0x8246ce64d62955e4df322,0x8246ce64d63855e4df322,
  0x87b8246ce64d6004df322,0x8246ce64d62955e322,0x8246ce64d58b4df404323,0x8246ce64d58b4df404324],12,[
  0x4901813506a40008,0x3ce798643cc19815,0xa8c00044cf18015,0x91519e0598954921,0x3c51984506a40008,0x3c87983449a18604,0xe8a00044cc183e4,0x905149b79e1598a5,
  0x9e3598b50c8a0004,0xa8c00034ea19255,0x428a59c319e68,0x9e529e5846710a84,0x4a410a8400049c41,0x228a59c619e78,0x139d019e980b88,0x4917495149110e84,
  0x98c158469ee74957,0x58409ee1395107b6,0x9db1395707b098c7,0x4b4100609da15830,0x42c77e650e880004,0xea000024bb13a37,0x4bb13a37
]),
(#[0x8246ce64d58b4df404325,0x8246ce64d58b4df404326,0x8246ce64d58b4df404327,0x8246ce64d58b4df404328,0x8246ce64d58b4df3d1329,0x8246ce64d58b4df404329,0x87b6ce64d58b4df404329,0x8246ce64d58b55e4df329,
  0x8246ce64d60058b4df329,0x8246ce69864d58b4df329,0x8247ac6ce64d58b4df329,0x8246ce64d58b4df40432a],12,[
  0x7c8044e10e880005,0x258604bb13617,0x84bb17dd40e88,0x722142b77e750e88,0x718036077c907ba6,0x7ba00e8800024bb1,0x6fe00ca800054bb1,0x589058b058c058f0,
  0x14bb10e080001,0xa3800004bb10e08,0xe180000062c0000,0xca800020e180000,0x4bb17dd4
]),
(#[0x8246ce64d58b4df40432b,0x8246ce64d58b4df40432c,0x8246ce64d58b4df40432e,0x8246ce64d58b4df404331,0x8246ce64d58b4df404332,0x8246ce64d5a54df404332,0x8246ce64d58b4df404333,0x8246ce64d58b4df404334,
  0x8246ce64d58b4df404335,0x8246ce64d58b4df404336,0x8247ac64d58b4df404336,0x8246ce64d58b52b404336],12,[
  0x4bb17ba60e800002,0x42877e850e080004,0xe8200043a373a31,0x3a377d3044e17ef5,0x35377dd40e880003,0x7eb50e8200083a37,0x7f607ba6764841c7,0x841e771303a37,
  0x8b7341d789f50664,0x77f83d0793f03397,0x7ec50a28000841f7,0x7cd6224276983597,0x33fa77fd033b7,0x3fa735877ed50628,0x35777ee506860008,0x810033a77ce67698,
  0xe08000371203a37,0x23a3735377ef5,0x23a3735670e08,0x3cd735370626
]),
(#[0x8246ce64d58b55e4df336,0x8246ce64d60058b4df336,0x87b8246ce64d58b4df336,0x8246ce64d58b4df404339,0x8246ce6bf64d58b4df339,0x8246ce64d58b4df339,0x8246ce64d58b4df40433a,0x8246ce64d58b4df40433d,
  0x8246ce64d58b4df40433e,0x8246ce64d58b4df404340,0x8246ce64d58b4df404341,0x8246ce64d58b4df404342],12,[
  0x354708aa0001,0x916709a800010ca8,0xca80008068c0000,0x20805a0014c07fd7,0x138959d0215959e0,0x68400050ea80000,0x3a3735b17ca644e1,0x7dd40ca200025a20,
  0x7dd40ca800023a37,0x7ba60ea000023a37,0x74120ca800083a37,0x7cb642117e942248,0x13fa783793381,0x3fa706a8
]),
(#[0x8246ce64d58b4df404343,0x8246ce58b4df40438e344,0x8246ce64d58b4df404344,0x8247f564d58b4df404344,0x82481064d58b4df404344,0x8246ce68058b4df404344,0x8246ce64d6004df404344,0x8246ce64d6294df404344,
  0x8978246ce64d4df404344,0x8246ce64d58b4df404346,0x8246ce6bf64d4df404346,0x8246ce64d4df404346],12,[
  0x7ea4741206840008,0x84b933717cc64201,0xba8000171203a37,0x3a370ea0000138f7,0x13a370ca00001,0x3e8000142510bc0,0xa2c00003dd7,0xea800000aa8,
  0x83710aa8000806a4,0x5b3013105b402249,0x13795b102090,0xea8
]),
(#[0x8246ce64d58b4df404347,0x8246ce64d58b4df404349,0x8246ce64d58b4df40434a,0x8246ce64d58b4df40434e,0x8246ce64d58b4df404350,0x8246ce64d58b4df404354,0x8246ce64d58b4df35b355,0x8246ce64d58b4df404355,
  0x8246ce64d58b4df404356,0x8246ce64d58b4df404359,0x8246ce64d58b4df3d135b,0x8246ce64d58b4df40435b],12,[
  0x7ba677880e800003,0x3fa70e2800013a37,0x71203a370e840002,0xaa800080a280000,0x7ba6737144e17f65,0x4987714035a77cf0,0x7ba044e10e800004,0xea000085ba03457,
  0x21725fb0485160f0,0x34e75e0035e15ef0,0x48617fd508aa0008,0x35f1823622427471,0x628000334f77d00,0x834d77d104861,0x747144e181350684,0x34c77d2035d18246,
  0x69b00ea000087120,0x5f0021725ff060f0,0x414475e3021f7,0x34577d3044e10aa8,0x6100
]),
(#[0x82477764d58b4df40435b,0x8246ce64d6294df40435b,0x8246ce64d58b55e40435b,0x8246ce64d58b4df48a35b,0x8246ce64d58b4df4d735b,0x8246ce64d58b55e4df35b,0x8246ce64d58b5854df35b,0x8246ce64d5b358b4df35b,
  0x8246ce64d5ba58b4df35b,0x8246ce64d60058b4df35b,0x8246ce64d62958b4df35b,0x8246ce64d64558b4df35b],12,[
  0x345747b1048e0003,0x4651038c00036110,0x628000261209af8,0xaa40004348744e1,0x610034678a394587,0xf657fc20ea00008,0x20d45f2013246020,0xa30000320b55e50,
  0x8612090624657,0x614004756ba40ca0,0x5e6014115f4013a8,0x6bd404a6000121a1,0x113a80ca40001,0xea00001902906a4,0x6f640ea000080954,0x60502136615019f6,
  0x13935e701346
]),
(#[0x8246ce66564d58b4df35b,0x8246ce68f64d58b4df35b,0x8246ce69864d58b4df35b,0x8246ce6a464d58b4df35b,0x8246ce6b864d58b4df35b,0x8246ce6bf64d58b4df35b,0x8247186ce64d58b4df35b,0x8247776ce64d58b4df35b,
  0x8247ac6ce64d58b4df35b,0x8247d26ce64d58b4df35b,0x8247f56ce64d58b4df35b,0x8248106ce64d58b4df35b],12,[
  0x15c000ca40001,0xe8400006f7407a0,0xca200000ca20000,0x7f06fc40ca00008,0x2169606020a06160,0xea4000013e95f50,0x134470e820001,0xe22000134770e82,
  0xca200006170,0xe82
])],
[(#[0x8246ce64d58b4df35b,0x8498246ce64d58b4df35b,0x86f8246ce64d58b4df35b,0x87b8246ce64d58b4df35b,0x88b8246ce64d58b4df35b,0x8978246ce64d58b4df35b,0x89f8246ce64d58b4df35b,0x8a38246ce64d58b4df35b,
  0x82477764d58b4df35b,0x8246ce64d6294df35b,0x8246ce64d58b55e35b,0x8246ce64d58b4df404360],12,[
  0x443161000ea00006,0x944603034175e10,0xba000020ca20000,0xba0000190729244,0x61800ca200019082,0xda000000ca40000,0xca2000e0ea20000,0x47410c8590626110,
  0x35c1522404556bd4,0x70907234473417,0xe84000c09646040,0x3497604044516120,0x1ad4579909540944,0xf861801ac06170,0x465744310ea00008,0x3427611019e66f74,
  0x3a8000000809244
]),
(#[0x8246ce64d58b4df4d7360,0x8246ce64d58b4df360,0x8246ce64d58b4df404366,0x8246ce64d58b4df366,0x8246ce64d58b4df40436d,0x8246ce64d58b4df36d,0x8246ce64d58b4df404377,0x8246ce64d58b4df404378,
  0x8246ce64d6144df404378,0x8246ce64d58b4df404379,0x8246ce64d61a58b404379,0x8246ce64d58b4df40437a],12,[
  0x14c57fd20aa80008,0x20e4621013346220,0xea8000020c561f0,0x345735370e0c0004,0xea8000462d06310,0x343762d035276310,0xea8000003a80000,0x879e40aa80001,
  0x79e831327dd40e88,0x715032277d507ba6,0x90b10aa8000832f7,0x9a102bc78ed83192,0x133077e583237,0xa28000079e50628,0x79887dd40e880007,0x71607ba032598303,
  0x3329
]),
(#[0x8246ce64d61e4df40437a,0x8246ce64d58b4df40437b,0x8246ce64d58b4df40437c,0x8246ce64d62558b40437c,0x8246ce64d58b4df40437d,0x8246ce64d6264df40437d,0x8246ce64d58b4df40437e,0x8246ce64d58b52940437e,
  0x8246ce64d58b55e40437e,0x8246ce64d58b55e4df37e,0x8246ce64d60058b4df37e,0x8246ce64d63858b4df37e],12,[
  0x2c428ed50c820009,0x2b879a8032698d63,0x9649033397c58,0x14c27d9404b50268,0x2bf7833322427a58,0xaa800012bb77d60,0x8062800007d94,0x7a580e327dd40e88,
  0x2b977d702bd78343,0x90d106a400087120,0x9b082be78f780e92,0x12c3780382ba7,0xe2800007dd40e88,0x2c1704a80001,0x2c0704ac00010a38,0x2c2708e80001
]),
(#[0x8246ce64d62958b55e37e,0x8246ce64d58b4df40437f,0x8246ce64d58b4df404380,0x8246ce64d58b4df404381,0x8246ce64d58b4df404383,0x8246ce64d58b4df404384,0x8246ce64d58b4df404386,0x8246ce64d58b4df40438c,
  0x8246ce64d58b4df404390,0x8246ce64d58b4df404391,0x8246ce64d58b4df404395,0x8246ce64d58b4df404397],12,[
  0x58200eac0001,0x108aa00000aa8,0xe8800007ef50628,0x6a8000106a80000,0x7ba509a800037ef4,0xe28000164c044e2,0x44e209a800024862,0x7ba508aa00087121,
  0x7f0079867ba13132,0x1331771703247,0x79850aa8
]),
(#[0x8246ce64d58b4df404398,0x8246ce64d58b4df404399,0x8246ce6a064d58b404399,0x8246ce64d58b4df40439a,0x8246ce6a258b4df40439a,0x8246ce64d58b4df40439b,0x8248106ce58b4df40439b,0x8246ce64d58b53c40439b,
  0x8246ce64d58b55e40439b,0x8246ce64d58b55e4df39b,0x8246ce69864d58b4df39b,0x8246ce6ac64d58b4df39b],12,[
  0x7b4505b502680009,0x82832cb7831814c2,0x12c877f102247,0x2a800007b450aa8,0xd727ba508a80008,0x7f2082832c978328,0x2ac000871212c67,0x2ca78e380db29ac3,
  0x2ce784362c778f90,0x37ba50aa80001,0x65102c579aa30b88,0x8a800010aa80000,0x10aa800002cc7,0xcb800018f3708a8,0x2cd7
]),
(#[0x8247ac6ce64d58b4df39b,0x8246ce6a464d58b55e39b,0x8246ce64d58b4df40439c,0x8246ce64d58b4df40439d,0x8246ce64d58b4df40439f,0x8246ce6a464d58b4df39f,0x8246ce64d58b4df39f,0x8246ce64d58b4df4043a3,
  0x8246ce64d58b4df4043a4,0x8246ce64d58b4df4043a7,0x8246ce64d58b4df4043a8,0x8246ce6b464d4df4043a8],12,[
  0x65108ef70d280002,0xaa8000006b80000,0xaa8000208aa0000,0x8aa000009c27d35,0x9c265a00ca80004,0x698000209b96570,0xa28000065e05cc1,0x7f35052301a8000a,
  0x7b4622427b413202,0x32a232077f302247,0x31e27f550e800009,0x7f401d777ba67b41,0x832a2712031c7,0x8f6831f290f10684,0x804131d79b181da7,0x32d7
]),
(#[0x8246ce64d58b4df3d13a9,0x8246ce64d58b4df4043a9,0x8786ce64d58b4df4043a9,0x82479264d58b4df4043a9,0x8246ce68d58b4df4043a9,0x8246ce69858b4df4043a9,0x8248106ce58b4df4043a9,0x8246ce64d58b55e4df3a9,
  0x8246ce64d60058b4df3a9,0x8246ce6bc64d58b4df3a9,0x8246ce6b869858b4df3a9,0x8246ce64d58b4df4043aa],12,[
  0x67a06a600ca10006,0x6620664066456625,0x31327f650aa80008,0x31377f607ba67ba1,0xaa8000a32a27180,0x7c7131427f750513,0x7f701b477c761b42,0xe88000732a23147,
  0x8d30980031629bb4,0x832b27f703137,0x8f13317298050e88,0x7c7631b78d301bf2,0x8f330e88000332c2,0xb88000585033287,0x81b331a78ef39b23,0x31520aa000056650,
  0x665581c291399aa2,0x851290390ae00002,0x86e232920ca40002,0x9b929e840ca80002,0x32a20a290001
]),
(#[0x8246ce64d58b4df4043ab,0x8246ce64d58b4df4043af,0x8246ce6b864d58b4df3af,0x8246ce64d58b4df3af,0x8246ce64d58b4df4043b4,0x8246ce64d58b4df4043b6,0x8246ce64d58b4df4043c5,0x8246ce64d58b4df4043c6,
  0x8247c96ce64d58b4043c6,0x8246ce64d58b4df4043c7,0x8246ce64d58b55e4df3c7,0x8247ed6ce64d58b4df3c7],12,[
  0x432a20ca20001,0x313730c27f850aa8,0x60ca2000066b0,0x66b030b267100ca8,0x409a966f03127,0x31375cc17d310ca8,0x7f650aa800016760,0x7a55063404a80009,
  0x82f32cf282f814c2,0x114c77a502cf7,0x2a800007a550628,0xe2800000aa80000,0x2d0204a80001
]),
(#[0x8246ce64d58b4df4043c8,0x8246ce64d58b4df4043c9,0x8246ce64d58b4df4043ca,0x8246ce64d58b4df4043cf,0x6ce64d58b5114df4043d1,0x6ce64d5ce58b4df4043d1,0x8246ce64d58b4df4043d1,0x8316ce64d58b4df4043d1,
  0x83b6ce64d58b4df4043d1,0x8616ce64d58b4df4043d1,0x8696ce64d58b4df4043d1,0x87b6ce64d58b4df4043d1],12,[
  0xe0a00000aa80000,0xa2800000aa80000,0x6c226fe0062a0003,0x7881062800036c02,0xca800086d046fe0,0x2242837814c27fd5,0x14c77fd022478373,0x83b383a80e0a0003,
  0x83980e8800037fe0,0xe0800042b028383,0x7ff083f383c814f2,0x151280150e840008,0x2297840322828418,0xa28000315278000,0x2b2284238428
]),
(#[0x8856ce64d58b4df4043d1,0x8866ce64d58b4df4043d1,0x8246ef64d58b4df4043d1,0x82470c64d58b4df4043d1,0x82472464d58b4df4043d1,0x82473264d58b4df4043d1,0x82473364d58b4df4043d1,0x82475664d58b4df4043d1,
  0x82476564d58b4df4043d1,0x82476a64d58b4df4043d1,0x82477e64d58b4df4043d1,0x82478164d58b4df4043d1],12,[
  0x14d280450e280008,0x22778433225283e8,0xca8000815078020,0x226283d814e28035,0x14e78030226783d3,0x9574012006280009,0x8806235294a815e2,0x914c77fd02647,
  0x1602969401400628,0x26378ad623729388,0x8e8000814c77fd0,0x2362942815f29684,0x19d7822026278b96,0x93b4015004a80009,0x89a6238295f81612,0x914c77fd02607,
  0x162294440160042a,0x26178a4623929658,0xe28000819a780b0,0x23b2974816429bd4,0x14c77fd026c78dc0,0x166297a40ca80008,0x26978cf623d298e0,0xe84000814c77fd0,
  0x23e298f016729864,0x19c7810026a78d86,0x169299f40ca80008,0x26678dd024029900,0xca8000814c77fd0,0x2412991016a29a64,0x19b7813026778de0
]),
(#[0x82479c64d58b4df4043d1,0x87b79c64d58b4df4043d1,0x8247bf64d58b4df4043d1,0x8247cb64d58b4df4043d1,0x8247f364d58b4df4043d1,0x82480c64d58b4df4043d1,0x8246ce65658b4df4043d1,0x8246ce66058b4df4043d1,
  0x8246ce66e58b4df4043d1,0x8246ce67258b4df4043d1,0x8246ce68058b4df4043d1,0x8246ce68958b4df4043d1],12,[
  0x9bf401c006280008,0x8df02442992016c2,0x328000514c726e7,0x8e0099309c0401d0,0x9ad40e2800082b42,0x8e2023a298381632,0x8276785e02657,0x995016529be90ea0,
  0x861026d78e4023c2,0x99840ca8000828f7,0x8e5023f299601682,0x82827868026b7,0x998016b29b640ca8,0x871026878e602432,0x2700628000927b7,0x24b288a817229555,
  0x18b787b022478373,0x9485028004a8000a,0x837324c287e81732,0x292218a788602247,0x9355029004a80009,0x837324e28ab81752,0x8189789902247,0x8b88174294050c38,
  0x8a002737856324d2,0x963509a800081887,0x863324a28a281712,0x818778b5027d7,0x8c78177298d50e28,0x8c60224783732502,0x1937
]),
(#[0x8246ce68c58b4df4043d1,0x8246ce68d58b4df4043d1,0x8246ce69258b4df4043d1,0x8246ce69658b4df4043d1,0x87b6ce69658b4df4043d1,0x82479c69658b4df4043d1,0x8246ce69e58b4df4043d1,0x8246ce6a258b4df4043d1,
  0x8246ce6b058b4df4043d1,0x8246ce6b758b4df4043d1,0x8248076ce58b4df4043d1,0x82479c64d5fc4df4043d1],12,[
  0x17a297950ca80008,0x2247837325328ec8,0xe84000819078ce0,0x25428f2817b29815,0x19178d40272784b3,0x17e297350ca80008,0x2247837325628ea8,0x4a8000918e78db0,
  0x8fb31802992502b0,0x19578df022472582,0x2c00a2800082942,0x25928fc318129935,0x82b6219678e00,0x18329e4002d004a8,0x195726e725b29990,0x9a950ca8000829f2,
  0x85c324f28d781762,0x818d78ee02787,0x8e4817829b430ea0,0x8fa0283286b32512,0x9a3508a800081947,0x860325228f831792,0x818c790c02757,0x8fe317d29b630ca8,
  0x9100288786862552,0x9b330ca800081927,0x911625728fa317f2,0x827c7861318f7,0x19829e45038004a8,0x1807271799902442,0x2a42
]),
(#[0x8246ce6965fc4df4043d1,0x82479c64d58b5564043d1,0x8246ce64d58b4df44a3d1,0x8246ce64d58b4df4733d1,0x8246ce64d58b4df47d3d1,0x8246ce64d58b5334df3d1,0x8246ce64d58b5484df3d1,0x8246ce64d58b5524df3d1,
  0x8246ce64d5f658b4df3d1,0x87b6ce64d60058b4df3d1,0x87b8246ce64d58b4df3d1,0x89787b6ce64d58b4df3d1],12,[
  0x9995039004a80008,0x9990258725821992,0x4a800082a621997,0x27029e4516c203b0,0x2a7216c727079e40,0x892405790e080005,0x8883994f695c1,0x966115328a5409a8,
  0x8ba922b7943622a2,0x6860aa000051547,0x8c09946696c18aa4,0x15528f640e180008,0x22f79ac622c29841,0x8a8000815878d99,0x22d29a41156290d4,0x156790d922d79a46,
  0x1572919408a80008,0x23279b4622e29be1,0xca8000815b79119,0x23029c8115928e64,0x15a78fe923179966,0x99c69c970aac0002,0x9ca791a708a80005,0x42b3291a29ca2,
  0x9cb29cc791c70ca8,0x91b2
]),
(#[0x87b82479c64d58b4df3d1,0x87b8246ce69658b4df3d1,0x8246ce64d58b4df4043d2,0x8246ce64d58b4df4043d3,0x8246ce64d58b4df4043d4,0x8246ce64d58b4df4043d5,0x8246ce64d58b4df4043d6,0x8246ce64d58b4df4043d7,
  0x8246ce64d58b4df4043d8,0x8247ac64d58b4df4043d8,0x8246ce64d58b5574043d8,0x8246ce64d58b55e4df3d8],12,[
  0x16e29d840a280007,0x26f79d9624529ea9,0x9ea408a800082b52,0x9d9625a29eb31822,0x42b7229a21977,0x22470fd280750628,0x805504e8000414c7,0x414c722420fc2,
  0x80b014c280b504a2,0x7fd504a8000314c7,0x686000814c70f62,0x845383780fb280a5,0x703014c781001e37,0xfa2809504a80008,0x813083731e428448,0x6280003704014c7,
  0x214c70f6280b5,0x214c70f820628,0x116d70f620622,0xf7208aa
]),
(#[0x8246ce64d60058b4df3d8,0x87b8246ce64d58b4df3d8,0x8246ce64d58b4df4043d9,0x8246ce64d58b4df4043da,0x8246ce64d58b4df4043db,0x8246ce64d58b4df4043dc,0x8246ce64d58b4df4043dd,0x8246ce69858b4df4043dd,
  0x8248106ce58b4df4043dd,0x8246ce64d58b55e4df3dd,0x87b8246ce64d58b4df3dd,0x8246ce64d58b4df4043de],12,[
  0xe2800010ca80000,0x22420ea8000291d7,0x7fd5062800022247,0x808506a000082247,0x224784b383780f12,0x270360f078060,0x17fd022470ea8,0x6280001224706a8,
  0x27d70b8100012247,0xaa800000ea80000,0xa280000
]),
(#[0x8246ce64d58b4df4043e2,0x8246ce64d58b4df3e2,0x8246ce64d58b4df4043e3,0x8246ce64d58b4df4043e7,0x8246ce64d58b4df3e7,0x8246ce64d58b4df4043eb,0x8246ce64d58b4df4043ec,0x8856ce64d58b4df4043ec,
  0x8246ce64d58b4df4043ed,0x8866ce64d58b4df4043ed,0x8246ce64d58b4df4043ee,0x8246ce64d58b5564043ee],12,[
  0xea80000068c0000,0xb28000406280000,0x690069050f670f62,0xf5269050ea80004,0x4a800080f576900,0x84a383780e327fd5,0x70900de780c01dd7,0xd727fd50ca80008,
  0x80d083731e128488,0xe28000870b00ec7,0x1e2284980d828045,0xed780e01d678433,0x84687fd50e280007,0x7fd01df784631df2,0x80350ca800087093,0x84731e0284780d02,
  0x10d0780301e07,0x62800007fd50628
])],
[(#[0x8246ce64d58b55e4043ee,0x8246ce64d58b55e4df3ee,0x87b8246ce64d58b4df3ee,0x8938246ce64d58b4df3ee,0x88b8246ce64d58b55e3ee,0x8246ce64d58b4df4043ef,0x8246ce64d58b4df4043f0,0x8246ce64d58b4df4043f1,
  0x8246ce64d58b4df4043f3,0x8246ce64d58b4df4043f4,0x8696ce64d58b4df4043f4,0x87b6ce64d58b4df4043f4],12,[
  0xef204a80001,0x91a708a800010e28,0x2af708a80001,0x80b5062800010a38,0x62800000aa80000,0xee280f504a80009,0x1d7783731d728378,0x870b40ee780f0,
  0x83780e3281350684,0xd7781001d7784b3,0x81450e8400087120,0x84c31b2284180e42,0x30d9781101d87,0x2b0784d384280e88
]),
(#[0x8247a764d58b4df4043f4,0x8246ce69758b4df4043f4,0x8246ce64d5fc4df4043f4,0x8246ce64d6004df4043f4,0x8246ce64d6294df4043f4,0x8246ce64d58b55a4043f4,0x8246ce64d58b55e4df3f4,0x8246ce64d60058b4df3f4,
  0x87b8246ce64d58b4df3f4,0x89b8246ce64d58b4df3f4,0x89787b6ce64d58b4df3f4,0x8978246ce64d6004df3f4],12,[
  0x9c24003806840008,0x1dc78e8099400e62,0x684000981100d77,0x1cd28fd30e7299a5,0x84c30dd78e801d77,0x8e15068400082952,0x99401db78fd30eb2,0x3294784180dc7,
  0x84f890181de20628,0x90080ea20e8c0005,0x7699081a89b78,0x99a58e150e3206ac,0x81450da79c241d97,0x9b860e520a600005,0x2699081a29149,0x484f290490ca8,
  0x9cd29ca792170c88,0x91f20ca4000291e2,0x92270ca800042b17,0x292029ce29cc7,0x9d079ec90ae0
]),
(#[0x8246ce64d58b4df4043f5,0x8246ce64d58b4df4043f6,0x8246ce64d58b4df4043f8,0x8246ce64d58b4df3f8,0x8978246ce64d58b4df3f8,0x8246ce64d58b4df4043fb,0x8246ce64d58b4df4043fd,0x8246ce64d58b4df4043ff,
  0x8246ce6b864d58b4df3ff,0x8246ce64d58b4df3ff,0x8978246ce64d58b4df3ff,0x8a28246ce64d58b4df3ff],12,[
  0xdf28155062c0003,0x1d77068c00010d77,0x81200e320e880004,0xea000066a200d47,0xd3769d00e226a20,0xca4000009f46a10,0x1813506280001,0x3a8000a810506b8,
  0x84b384b80d228165,0x1af271800d278160,0xca4000029021af7,0xd126a950ca0000e,0x1af76ac01af26ac5,0x29026a800d176a90,0xa096ad00a046ad5,0xda400010ca40000,
  0x2ad2
]),
(#[0x8246ce64d58b4df404403,0x8246ce64d58b4df405404,0x8246ce64d58b4df406404,0x8246ce64d58b4df407404,0x8246ce64d58b4df408404,0x8246ce64d58b4df409404,0x8246ce64d58b4df40a404,0x8246ce64d58b4df40b404,
  0x8246ce64d58b4df40c404,0x8246ce64d58b4df40d404,0x8246ce64d58b4df40e404,0x8246ce64d58b4df40f404],12,[
  0xa38000006a80000,0xe0800000e080000,0xe0800000e880000,0xca800010aa80000,0xaa800007fd5,0xa2800000e08,0xa38
]),
(#[0x8246ce64d62958b40f404,0x8246ce6a464d58b40f404,0x8246ce64d58b4df410404,0x8976ce64d58b4df410404,0x8246ce64d58b4df411404,0x8246ce64d58b4df412404,0x8976ce64d58b4df412404,0x8246ce6b864d4df412404,
  0x8246ce64d58b4df413404,0x8246ce64d58b4df414404,0x8246ce64d58b4df415404,0x8246ce64d58b4df416404],12,[
  0x57e00aa80001,0x83780ea000010e8c,0xa2800000ca20000,0xaac000108ac0000,0xea800001b52,0x8b800000a68,0xe18000008ac
]),
(#[0x8246ce64d58b4df417404,0x8246ce64d58b4df418404,0x8246ce64d58b4df419404,0x8246ce64d58b4df41a404,0x8246ce64d58b4df41b404,0x8246ce64d58b4df41d404,0x8246ce64d58b4df41e404,0x8246ce64d58b4df41f404,
  0x8246ce64d58b4df420404,0x8246ce64d58b4df421404,0x8246ce64d58b4df422404,0x8246ce64d58b4df423404],12,[
  0x6ac00000e880000,0x14c722470ca00002,0xe080000068c0000,0xe80000206280000,0x68c000014c72242,0xca80002068c0000,0x628000014c714c2,0x6aa0000
]),
(#[0x8246ce64d58b4df425404,0x8246ce64d58b4df426404,0x8246ce64d58b4df428404,0x8246ce64d58b4df429404,0x8246ce64d58b4df42a404,0x8246ce64d58b4df42b404,0x8246ce64d62958b42b404,0x88b8246ce64d58b42b404,
  0x8246ce64d58b4df42d404,0x8246ce64d58b4df42e404,0x8247f564d58b4df42e404,0x8246ce64d58b4df430404],12,[
  0xe0800000aa80000,0x7fd573c20ea00008,0x787857307e78548,0xca8000214c78610,0x3a8000014c77fd5,0xba800010e080000,0x10b38000057f0,0xe88000054b00a38,
  0xa2800000ca80000
]),
(#[0x8246ce64d58b4df431404,0x8246ce64d58b4df432404,0x8246ce64d58b4df433404,0x8246ce64d58b4df434404,0x8247f564d58b4df434404,0x82481064d58b4df434404,0x8978246ce64d4df434404,0x8246ce64d58b4df436404,
  0x8246ce64d58b4df437404,0x8246ce64d58b4df439404,0x82481064d58b4df439404,0x8246ce64d58b4df43b404],12,[
  0x826574120ca80008,0x7a7858383780822,0x6a8000214c78680,0x628000014c78378,0x6ac0000068c0000,0x15ba10ac80001,0x4ac000195a10b88,0x10e8800005ae0,
  0x6a800015cc10e88,0x74720ca800086101,0x1a07855808128255,0x14c787108373
]),
(#[0x8246ce64d58b4df43c404,0x8246ce64d58b4df43e404,0x8246ce64d58b4df43f404,0x82481064d58b4df43f404,0x8246ce6b858b4df43f404,0x89f8246ce58b4df43f404,0x8246ce64d5a54df43f404,0x8246ce64d58b4df441404,
  0x8246ce64d58b4df442404,0x8246ce64d58b4df443404,0x8246ce64d58b4df444404,0x87b6ce64d58b4df444404],12,[
  0x19f7856806a00004,0x3a8000014c78373,0x15cc106680001,0x3e8000261010e88,0xa880002674019e7,0x66800016ba094e6,0x61d107a000015dc1,0x15cc10e880001,
  0xca000015cc1068c,0xb28000014c7
]),
(#[0x88b6ce64d58b4df444404,0x8976ce64d58b4df444404,0x8a382464d58b4df444404,0x8246ce68058b4df444404,0x8246ce64d58b4df446404,0x8246ce64d58b4df447404,0x8246ce64d58b4df448404,0x8246ce64d58b4df449404,
  0x8a382464d58b4df449404,0x8246ce64d58b4df44a404,0x8976ce64d58b4df44a404,0x8a382464d58b4df44a404],12,[
  0xca400000ca80000,0x214c70c280001,0x18778bb009a8,0xd770ea400010caa,0xe375cc10c680003,0xe2800006c40,0x10e2800000c28,0xe28000095d10ba8
]),
(#[0x8246ce64d58b4df44b404,0x8246ce64d58b4df44c404,0x8246ce64d58b4df44d404,0x8246ce64d58b4df44f404,0x8246ce64d58b4df450404,0x8246ce64d58b4df451404,0x8246ce64d58b4df452404,0x8246ce64d58b4df455404,
  0x8246ce64d58b4df456404,0x8246ce64d58b4df457404,0x8246ce64d58b4df458404,0x8246ce64d58b4df459404],12,[
  0x27435bd106a80002,0x68c0001068c0000,0x20e0800005cc1,0x224722420ca8,0x7ba50ca80001068c,0x3a800000e880000,0x7fd575d20ea00008,0x224786b31a378528,
  0xca80002077781d0,0xaa8000022477fd5
]),
(#[0x8246ce64d58b4df45a404,0x8246ce6b858b4df45a404,0x88b8246ce64d58b45a404,0x8246ce64d58b4df45c404,0x8246ce64d58b4df45d404,0x8246ce64d58b4df45e404,0x8246ce6b858b4df45e404,0x8246ce64d58b4df461404,
  0x8246ce64d58b4df462404,0x8246ce64d58b4df463404,0x8246ce64d58b4df464404,0x8246ce64d58b4df465404],12,[
  0xe3800010e880000,0x10e2800001c82,0xe28000055680a38,0x30d282050ca80003,0x30e20ca800017ba1,0xca800080a280000,0x8378080282157692,0x79781e022478686,
  0x7f2822504a80004,0x628000022478378,0x6ac0000
]),
(#[0x8246ce6b858b4df465404,0x8978246ce64d4df465404,0x8246ce64d58b4f7465404,0x8246ce64d58b4df467404,0x8246ce64d58b4df468404,0x8246ce64d58b4df469404,0x8246ce64d58b4df46b404,0x8246ce64d58b4df46c404,
  0x8246ce64d58b4df46d404,0x8246ce64d58b4df470404,0x8246ce64d58b4df471404,0x8246ce64d58b4df472404],12,[
  0x11c9206ac0001,0x69c000096b10e28,0x59b6062c0001,0xea8000004ac,0x306e8000006a2,0x7dd08af977820aa0,0x81f577320ca80008,0x86131a12853807c2,
  0xea800037fd02247,0x7fd022477782,0xa28
]),
(#[0x8246ce64d58b4df473404,0x8a382464d58b4df473404,0x8246ce64d58b4df475404,0x8246ce64d58b4df476404,0x8246ce64d58b4df477404,0x8246ce64d58b4df478404,0x87b6ce64d58b4df478404,0x88b6ce64d58b4df478404,
  0x89f8246ce58b4df478404,0x8246ce64d58b4df47a404,0x8246ce64d58b4df47b404,0x8246ce64d58b4df47c404],12,[
  0xe88000006a80000,0x53b30e0c0001,0x106ac00000e88,0xaa80000224708a8,0x8a8000108aa0000,0x10caa00002247,0xca800011d770ca4,0x7121
]),
(#[0x89f8246ce58b4df47c404,0x8246ce64d58b4df47d404,0x89f8246ce58b4df47d404,0x8246ce64d58b4df47e404,0x8246ce64d58b4df47f404,0x8246ce64d58b4df480404,0x8246ce64d58b4df481404,0x8246ce64d58b4df484404,
  0x8246ce64d58b4df485404,0x8246ce64d58b4df48c404,0x8246ce64d58b4df48d404,0x8246ce64d58b4df494404],12,[
  0x3a800000c280000,0x129920e0c0001,0x6ac00002ad30e88,0xea800000e880000,0xe8c000008a80000,0x56980aa80001,0x62a10a5800020aa8,0x6df0
]),
(#[0x6ce64d58b4df499404,0x8246ce64d58b4df499404,0x8246ce64d58b4df49c404,0x8246ce64d58b4df49e404,0x8246ce64d58b4df49f404,0x8246ce64d58b4df4a6404,0x6ce64d58b4df4ac404,0x8246ce64d58b4df4ac404,
  0x8246ce64d58b4df4ae404,0x8246ce64d58b5154df404,0x8246ce64d58b5164df404,0x8246ce64d58b5174df404],12,[
  0x8a800000ea80000,0x6e100ba80001,0x103a8000008a8,0xea80000639604ac,0xe0c000108a80000,0x20a2800006ed0,0x7ba17ba508a8,0x68c
])],
[(#[0x8246ce64d58b5184df404,0x8246ce64d58b5194df404,0x8246ce64d58b51a4df404,0x8246ce64d58b51b4df404,0x8246ce64d58b51c4df404,0x8246ce64d58b51d4df404,0x8246ce64d58b51e4df404,0x8246ce64d58b51f4df404,
  0x8246ce64d58b5204df404,0x8246ce64d58b5214df404,0x8246ce64d58b5224df404,0x8246ce64d58b5234df404],12,[
  0xca800090a280000,0x837806317fd57a52,0x85900627866604b4,0x2068c00000617,0x83787fd504a8,0xe0800000aa8,0xb28000008ac,0xa680000068c,
  0x7ba20e200009062c,0x7ba67dd16fa17dd4,0x32e37190321385a0
]),
(#[0x8246ce64d58b5264df404,0x8246ce64d58b5274df404,0x8246ce64d58b5284df404,0x8246ce64d58b5294df404,0x8696ce64d58b5294df404,0x82476a64d58b5294df404,0x8246ce64d58b52a4df404,0x8246ce64d58b52b4df404,
  0x8246ce64d58b52c4df404,0x8246ce64d58b5304df404,0x8246ce64d58b5314df404,0x8246ce64d58b5324df404],12,[
  0x4b57fd20aa80009,0x85b604b47fd87d94,0x8074585b00744,0x7fd87dd47fd20e88,0x73585c0073485c6,0x2a800007120,0x90e70c84000808a8,0x90e103e581a20a75,
  0x703e481a80a74,0x8ef20c4598840e04,0x9aa80b249df00425,0xca8000008a80000,0xca800090e280000,0x85f805b27fd57b42,0x85d0052483730717,0x8068c000006b7,
  0x86087fd57ba20e28,0x6a785e083730707,0x7122
]),
(#[0x8246ce64d58b5334df404,0x8856ce64d58b5334df404,0x8247bf64d58b5334df404,0x8246ce6b858b5334df404,0x8246ce64d6145334df404,0x8246ce64d58b5344df404,0x8246ce64d58b5354df404,0x8246ce64d58b5364df404,
  0x8246ce64d58b5374df404,0x8246ce64d58b5384df404,0x8246ce64d58b5404df404,0x8246ce64d58b5414df404],12,[
  0xe0800000e080000,0xe2800040e080000,0x6e798c51ca29e18,0xa3800000e080000,0xb2800000e8c0000,0x266a90e880001,0x2654809d50e88,0x46f7066a90ca8,
  0x90a17f659a7208a8,0x7f61
]),
(#[0x8246ce64d58b5424df404,0x8246ce64d58b5434df404,0x8246ce64d58b54b4df404,0x8246ce64d58b54c4df404,0x8246ce64d58b54d4df404,0x87b6ce64d58b54d4df404,0x8936ce64d58b54d4df404,0x8247e864d58b54d4df404,
  0x8246ce6aa58b54d4df404,0x8246ce64d58b54e4df404,0x8246ce64d58b54f4df404,0x8246ce64d58b5504df404],12,[
  0x8aa00000a2c0000,0xaa800000ea00000,0x7fd57fd20ea00008,0x52486b304b48618,0xaa8000204b78610,0x2a0000286c38628,0x6a10009058486d3,0x3429c1902409129,
  0x554909004f49bc0,0x9b5606a1000a04b7,0x909803289b530320,0x507909005240504,0x80b506a800020564,0x5240ea0000104b7,0x86307fd20e280003,0x477
]),
(#[0x8246ce64d58b5524df404,0x8247cb64d58b5524df404,0x8246ce6a258b5524df404,0x8246ce64d6265524df404,0x8246ce64d58b5534df404,0x8246ce64d58b5544df404,0x8246ce64d58b5554df404,0x8246ce64d58b5584df404,
  0x8246ce64d58b5594df404,0x8246ce64d58b55a4df404,0x8246ce64d58b55b4df404,0x8246ce64d58b55c4df404],12,[
  0x3a800000aa80000,0x3a8000003a80000,0xe8800000e080000,0x6a800020aa80000,0xe08000086188135,0xeb8000804aa0000,0x464864881058102,0x71810467864086b3,
  0xf880000
]),
(#[0x8246ce64d58b55e4df404,0x8696ce64d58b55e4df404,0x8746ce64d58b55e4df404,0x8916ce64d58b55e4df404,0x8956ce64d58b55e4df404,0x82472464d58b55e4df404,0x82473364d58b55e4df404,0x82476a64d58b55e4df404,
  0x82478164d58b55e4df404,0x82479c64d58b55e4df404,0x8247bf64d58b55e4df404,0x8247cb64d58b55e4df404],12,[
  0xaac00060a380000,0x91511b629c310a85,0xaa8000003e48658,0x9b939b960ea80004,0xa380000051486e3,0x2856661902780002,0xa3800020c2a0000,0xa3800009e050c55,
  0xe2800000aa80000,0xaa80000
]),
(#[0x8247e264d58b55e4df404,0x8247e864d58b55e4df404,0x8247f364d58b55e4df404,0x82480c64d58b55e4df404,0x8246ce66b58b55e4df404,0x8246ce67258b55e4df404,0x8246ce68d58b55e4df404,0x8246ce69658b55e4df404,
  0x8246ce6aa58b55e4df404,0x8246ce6b058b55e4df404,0x8246ce6b758b55e4df404,0x8246ce64d58b55f4df404],12,[
  0x19e800e280001,0xe2800009c590aa8,0x2866662906380002,0xe2800000e380000,0x9e680b350e8c0006,0x4248f5898951c12,0xaa800040a380000,0x56486d39ba39ba6,
  0xba800000aa80000,0x8e80000
]),
(#[0x8246ce64d58b5604df404,0x8246ce64d58b5614df404,0x8246ce64d58b5624df404,0x8246ce64d58b5634df404,0x8246ce64d58b5644df404,0x8246ce64d58b5654df404,0x8246ce64d58b5664df404,0x8246ce64d58b5674df404,
  0x8246ce64d58b5684df404,0x8246ce64d58b5694df404,0x8246ce64d58b56b4df404,0x8246ce64d5d858b4df404],12,[
  0xe88000008b80000,0x166a90e880001,0xe0c000004b70e09,0x638000204aa0000,0xe28000028966699,0x5240ca90001,0x2ad30ba8000103a8,0x867582820ca80009,
  0x837305b6837806d2,0x6d7867005b1
]),
(#[0x8246ce64d5d958b4df404,0x8246ce64d5da58b4df404,0x8246ce64d5db58b4df404,0x8246ce6b85db58b4df404,0x8246ce64d5dc58b4df404,0x8246ce64d5dd58b4df404,0x8246ce64d5de58b4df404,0x8246ce64d5df58b4df404,
  0x8246ce64d5e058b4df404,0x8246ce6985e558b4df404,0x8248106ce5e558b4df404,0x8246ce64d5e958b4df404],12,[
  0x4a8000206280000,0xa28000083738378,0x1cb206ac0001,0x105ac000008ac,0x8aa000065490e88,0x8a8000008ac0000,0x581498c60aa00003,0x8aa00001d29
]),
(#[0x8246ce64d5f058b4df404,0x8246ce64d5f158b4df404,0x87b6ce64d5f158b4df404,0x89b6ce64d5f158b4df404,0x8247fb64d5f158b4df404,0x8246ce64d5f258b4df404,0x8246ce64d5f358b4df404,0x8246ce64d5f458b4df404,
  0x8246ce64d5f658b4df404,0x8976ce64d5f658b4df404,0x8247f364d5f658b4df404,0x8246ce6b75f658b4df404],12,[
  0xe8400080a280000,0x8378063187148372,0x5b7868005b18686,0x869684280e280002,0x9069106880001,0x9c7402508ff90684,0x9170033699700651,0x68c000105b70601,
  0x83720ea8000105b7,0x63104ae0001,0x9c910aac00020628,0x62800001b82,0x628
]),
(#[0x8246ce64d5f758b4df404,0x8246ce64d5f858b4df404,0x8246ce64d5f958b4df404,0x8246ce64d5fa58b4df404,0x8246ce64d5fb58b4df404,0x8246ce64d5fd58b4df404,0x8246ce64d5fe58b4df404,0x8246ce64d5ff58b4df404,
  0x8246ce64d60058b4df404,0x8696ce64d60058b4df404,0x8746ce64d60058b4df404,0x8856ce64d60058b4df404],12,[
  0xe180000068c0000,0x169b606a80001,0x62c0000871404ac,0x868684b80aac0002,0x8ac00020b280000,0x4ac00006a601b72,0x1b921b980aac0002,0xa1c00010aac0000,
  0x9053
]),
(#[0x82470464d60058b4df404,0x82472464d60058b4df404,0x82473364d60058b4df404,0x82476a64d60058b4df404,0x82478164d60058b4df404,0x82479c64d60058b4df404,0x8247bf64d60058b4df404,0x8247cb64d60058b4df404,
  0x8247f364d60058b4df404,0x8247fb64d60058b4df404,0x82480c64d60058b4df404,0x8246ce64d60158b4df404],12,[
  0x27e664f9026c0002,0x27f66509026c0002,0xaac0001042e0000,0x62c00001c28,0x98a80a1c0001062c,0x4ac000106ac0000,0x99d0062c000199c0,0xca80000062c0000
]),
(#[0x8246ce64d60258b4df404,0x8246ce64d60358b4df404,0x8246ce64d60458b4df404,0x8246ce64d60558b4df404,0x8246ce64d60658b4df404,0x8246ce64d60758b4df404,0x8246ce64d60858b4df404,0x8246ce64d60b58b4df404,
  0x8246ce64d60c58b4df404,0x8246ce64d60d58b4df404,0x8246ce64d60e58b4df404,0x8246ce64d62c58b4df404],12,[
  0xca8000009a80000,0x16549062c0001,0xe28000005b70e09,0x4ac000006a40000,0xe0c000108ac0000,0xe0c00000631,0x8b8000006ac
]),
(#[0x8246ce64d62e58b4df404,0x8246ce64d63158b4df404,0x8246ce64d63258b4df404,0x8246ce64d63358b4df404,0x8246ce64d63458b4df404,0x8246ce64d63558b4df404,0x8246ce64d63758b4df404,0x8246ce64d63858b4df404,
  0x82481069164d58b4df404,0x82481769364d58b4df404,0x82480c69564d58b4df404,0x82472469864d58b4df404],12,[
  0x8aa000008ac0000,0x871486120e880008,0x3c186f686188704,0x68c000003c786f0,0xe28000004aa0000,0xca8000004ac0000,0x3a800090a880000,0x5e29c7902608e79,
  0x2698e7005e69c70,0x3a800000632,0x3e0
]),
(#[0x82476a69864d58b4df404,0x82478169864d58b4df404,0x82479c69864d58b4df404,0x8247cb69864d58b4df404,0x82481769864d58b4df404,0x8246ce6a664d58b4df404,0x8246ce6a764d58b4df404,0x8246ce6a864d58b4df404,
  0x8246ce6a964d58b4df404,0x8246ce6aa64d58b4df404,0x8246ce6ab64d58b4df404,0x8246ce6ac64d58b4df404],12,[
  0xe8400000e8c0000,0x7a0000007280000,0x8ac000007a00000,0x868586820ab80007,0x872086b303d48728,0x10ab8000003d7,0x7a000006a610ba8,0x8b8000007a80000
]),
(#[0x8246ce6be64d58b4df404,0x8246ce64d58b4df404,0x8268246ce64d58b4df404,0x8278246ce64d58b4df404,0x8298246ce64d58b4df404,0x82a8246ce64d58b4df404,0x82d8246ce64d58b4df404,0x82e8246ce64d58b4df404,
  0x82f8246ce64d58b4df404,0x8318246ce64d58b4df404,0x8328246ce64d58b4df404,0x8348246ce64d58b4df404],12,[
  0xea800000b680000,0xe8000000e800000,0xa2800000ea00000,0xe8000000e800000,0xe0c000008a80000,0xe1800000aa80000
])],
[(#[0x8358246ce64d58b4df404,0x8368246ce64d58b4df404,0x8378246ce64d58b4df404,0x8388246ce64d58b4df404,0x83c8246ce64d58b4df404,0x83f8246ce64d58b4df404,0x8468246ce64d58b4df404,0x84b8246ce64d58b4df404,
  0x8598246ce64d58b4df404,0x85b8246ce64d58b4df404,0x8618246ce64d58b4df404,0x8628246ce64d58b4df404],12,[
  0xe0c00000e180000,0x2ad00e080001,0xe0c00000e18,0x68600e0c00010caa,0x9230923809a80003,0xca0000068e1,0xaa800000a28,0xe80
]),
(#[0x8638246ce64d58b4df404,0x8648246ce64d58b4df404,0x8698246ce64d58b4df404,0x86b8246ce64d58b4df404,0x86c8246ce64d58b4df404,0x86f8246ce64d58b4df404,0x8728246ce64d58b4df404,0x8778246ce64d58b4df404,
  0x8788246ce64d58b4df404,0x87a8246ce64d58b4df404,0x87b8246ce64d58b4df404,0x87c8246ce64d58b4df404],12,[
  0xea800000caa0000,0xe0c00000e800000,0xe8800020e840000,0xe28000069b09244,0xba8000308ba0000,0x6a60291267a0,0x20ba800000ca0,0x2ac369a10e18
]),
(#[0x87d8246ce64d58b4df404,0x87e8246ce64d58b4df404,0x87f8246ce64d58b4df404,0x8808246ce64d58b4df404,0x8818246ce64d58b4df404,0x88e8246ce64d58b4df404,0x8908246ce64d58b4df404,0x8928246ce64d58b4df404,
  0x8938246ce64d58b4df404,0x8988246ce64d58b4df404,0x89b8246ce64d58b4df404,0x89e8246ce64d58b4df404],12,[
  0xe2800010e0c0000,0x2ad30ca8000169b1,0xea800000e8c0000,0xcaa00000e0c0000,0x26a610f0c0001,0x2ad36a6109a8,0x406ac00000b2c,0x6af32ae66af906a8,
  0x2ae0
]),
(#[0x8a18246ce64d58b4df404,0x82e6ce64d58b4df404,0x82f6ce64d58b4df404,0x8978316ce64d58b4df404,0x89f8316ce64d58b4df404,0x8a38316ce64d58b4df404,0x89f8346ce64d58b4df404,0x8a38346ce64d58b4df404,
  0x8596ce64d58b4df404,0x85b6ce64d58b4df404,0x8978616ce64d58b4df404,0x89f8616ce64d58b4df404],12,[
  0x62ad303b80001,0x84e20a2581720ea8,0xa1481881b18,0x9cf10ea800020ea8,0x70400e8800017030,0x16fe00e080001,0xe08000170390e88,0x81920ea800046fe0,
  0xa3481980a35,0x709008a800010ea8,0x70b00ca80001
]),
(#[0x8696ce64d58b4df404,0x87b8696ce64d58b4df404,0x88b8696ce64d58b4df404,0x8908696ce64d58b4df404,0x89f8696ce64d58b4df404,0x8a08696ce64d58b4df404,0x8786ce64d58b4df404,0x89787b6ce64d58b4df404,
  0x8a287b6ce64d58b4df404,0x8246d464d58b4df404,0x8978246d464d58b4df404,0x8246d864d58b4df404],12,[
  0xa4581a20ea80008,0x1b221b2884f284f8,0xe8c00010a4481a8,0x92540c8e00039d01,0xc8a000270909255,0xf84000392659264,0x270b42a976975,0x122a976a700f84,
  0x85080a5581c20ea8,0x85031b421b388512,0x81c71b471b338517,0x81b829126a800a50,0x20a6981b30a64,0x371209d110aa8,0x71809d269d210aa8,0xae400000ae80000,
  0xbb587620ea80006,0xac492e81bd88772
]),
(#[0x8246da64d58b4df404,0x8247f56dd64d58b4df404,0x8248106dd64d58b4df404,0x8a38246dd64d58b4df404,0x8248106de64d58b4df404,0x8a38246de64d58b4df404,0x8246e564d58b4df404,0x8246ec64d58b4df404,
  0x8246ef64d58b4df404,0x8247f56f264d58b4df404,0x8248106f264d58b4df404,0x8a38246f264d58b4df404],12,[
  0xea800010ea80000,0x72500e8400017220,0x16fe00e480001,0xa28000172290e88,0x88420caa00026fe0,0x88820ea800040110,0x20ad494980be5,0x1012088f20ea8,
  0xe880002737006e8,0xe4800016fe05805,0x73c0
]),
(#[0x8246f464d58b4df404,0x8248106f564d58b4df404,0x8a38246f564d58b4df404,0x8246f764d58b4df404,0x8247ac6f964d58b4df404,0x8248106f964d58b4df404,0x8a38246f964d58b4df404,0x8247ac6fd64d58b4df404,
  0x8247d26fd64d58b4df404,0x8247f56fd64d58b4df404,0x8248106fd64d58b4df404,0x82470064d58b4df404],12,[
  0x959474300ea80004,0x6a2000129240282,0x95a40c2800026fe0,0x94d80ea800027410,0x737006ac00010276,0x6fe0603406a00002,0x747094e80ca00002,0x273c00e4c0001,
  0x1741095d40a68,0xe82000174700aa0,0x89320caa00026fe0,0x130
]),
(#[0x82470864d58b4df404,0x82470c64d58b4df404,0x8247f570f64d58b4df404,0x82481070f64d58b4df404,0x8a382470f64d58b4df404,0x82471364d58b4df404,0x82471664d58b4df404,0x8247f571864d58b4df404,
  0x82481071864d58b4df404,0x8a382471864d58b4df404,0x82472471d64d58b4df404,0x82471f64d58b4df404],12,[
  0xea800020ea80000,0x4e8000101408a82,0x75700e9800016fe0,0x75d00e880001,0x96a40ea800020ea8,0x6fe006a400010292,0x7640663206980002,0x769096b40ca40002,
  0x7d08a620aa80008,0x22b994581a209674,0xea8000207698ba6,0x1598b06
]),
(#[0x8247ac72464d58b4df404,0x8247b372464d58b4df404,0x8247d272464d58b4df404,0x8247da72464d58b4df404,0x8247f572464d58b4df404,0x82481072464d58b4df404,0x82482272464d58b4df404,0x82472464d58b4df404,
  0x84a82472464d58b4df404,0x87b82472464d58b4df404,0x88b82472464d58b4df404,0x89782472464d58b4df404],12,[
  0x75700e280001,0x28030e2a00020a68,0x658102aa00027640,0x28b606e800022803,0x10ae000006fe0,0xae8000228b608e8,0xae0000201698bb6,0xa6800018bb60179,
  0x8bc60ae800018bd6,0xae80000
]),
(#[0x89f82472464d58b4df404,0x8a382472464d58b4df404,0x8a482472464d58b4df404,0x8247ac72e64d58b4df404,0x8247d272e64d58b4df404,0x8247f572e64d58b4df404,0x82481072e64d58b4df404,0x82474e64d58b4df404,
  0x82475264d58b4df404,0x82475664d58b4df404,0x8247f575964d58b4df404,0x82481075964d58b4df404],12,[
  0x1018909e00001,0xae8000077300ea8,0x175d00e880001,0xaa0000176900c28,0x77300e8000016fe0,0xc058c420ea80004,0xea800000ae49718,0x6c800010ea80000,
  0x79e00e8200017980
]),
(#[0x8a382475964d58b4df404,0x82476a76364d58b4df404,0x82476564d58b4df404,0x8247ac76a64d58b4df404,0x8247d276a64d58b4df404,0x8247e176a64d58b4df404,0x8247f576a64d58b4df404,0x82481076a64d58b4df404,
  0x82481376a64d58b4df404,0x82476a64d58b4df404,0x86982476a64d58b4df404,0x87b82476a64d58b4df404],12,[
  0x87a500c680001,0x985405c08f620e84,0x8da605399ac80729,0xea8000006c9,0x9e150e8400020e88,0x9e250e8400017980,0xe8200010ea20000,0x60e82000079e9,
  0x8f320c258ef20ea8,0xb049aa81bf8,0xe8c00000e80
]),
(#[0x88b82476a64d58b4df404,0x89782476a64d58b4df404,0x89f82476a64d58b4df404,0x8a382476a64d58b4df404,0x8a582476a64d58b4df404,0x86976a64d58b4df404,0x82477764d58b4df404,0x82478177c64d58b4df404,
  0x82477e64d58b4df404,0x8247ac78164d58b4df404,0x8247d278164d58b4df404,0x8247e778164d58b4df404],12,[
  0x9e3598b40c8a0002,0x29e920ae80001,0x22ab769850e84,0x27b402aa10ec2,0x82aa16aa60ec2,0x99b00c358f020ea8,0x9ab81bb21c088f42,0x90620cae000c0b14,
  0x57a11c4890290c85,0x908209d765a51ce7,0x80b749af80190,0x9a5404c090d20a28,0x90d607599a580750,0xea8000004c9,0x79e00a2a00010e0c,0xa2a0000
]),
(#[0x82478164d58b4df404,0x87482478164d58b4df404,0x87b82478164d58b4df404,0x88b82478164d58b4df404,0x8a382478164d58b4df404,0x8a682478164d58b4df404,0x87478164d58b4df404,0x82478b64d58b4df404,
  0x82479264d58b4df404,0x82479c79464d58b4df404,0x8a37ac79464d58b4df404,0x8a382479464d58b4df404],12,[
  0x8a800000ea80000,0xa3800000b280000,0x7d900e680001,0x8e900ea800080e68,0x90e21d371d338e99,0x203f990e603f0,0x601a091620caa,0x90390c9591390ea8,
  0x80b949b281c58,0x9c1401c091920ca8,0x912605499b5804e2,0x9c540e18000204d9,0x91a90c2800069ba8,0x92709d309d699182,0x572
]),
(#[0x8247ac79564d58b4df404,0x8a382479964d58b4df404,0x8247ac79c64d58b4df404,0x8247d279c64d58b4df404,0x8247eb79c64d58b4df404,0x8247f579c64d58b4df404,0x8247fc79c64d58b4df404,0x82481079c64d58b4df404,
  0x82481879c64d58b4df404,0x82479c64d58b4df404,0x87b82479c64d58b4df404,0x88b82479c64d58b4df404],12,[
  0x4820e0c0001,0x10e2800000e28,0x2aa00007a5002aa,0x7b400ee00001,0x7d900ea000010ee0,0xea800020ea00000,0xba8000101c091a2,0xa38000001d0
]),
(#[0x89782479c64d58b4df404,0x89f82479c64d58b4df404,0x8a382479c64d58b4df404,0x8247a364d58b4df404,0x8247a764d58b4df404,0x8978247a764d58b4df404,0x8247a964d58b4df404,0x89f8247a964d58b4df404,
  0x8247bb7ac64d58b4df404,0x8247cb7ac64d58b4df404,0x8247f37ac64d58b4df404,0x8247f57ac64d58b4df404],12,[
  0x191b20ae80001,0xe68000091c20da8,0x1e091d20caa0002,0xca591490eec000a,0x1cf757b11c689049,0xba49b7801f091e2,0x92029ec90ae80004,0xea80002003891f2,
  0xda8000102009212,0x79800e2800019222,0x37a500e880001,0x7b40287866460668,0x7ba006e80001
]),
(#[0x8248107ac64d58b4df404,0x8248227ac64d58b4df404,0x8318247ac64d58b4df404,0x8348247ac64d58b4df404,0x8428247ac64d58b4df404,0x84c8247ac64d58b4df404,0x8798247ac64d58b4df404,0x8868247ac64d58b4df404,
  0x8a38247ac64d58b4df404,0x8a98247ac64d58b4df404,0x8aa8247ac64d58b4df404,0x8867ac64d58b4df404],12,[
  0x7dd058210e880002,0x17f600ea80001,0xc0e000002100e28,0x850ba80001,0x2200e0c00010e68,0x92529da40c880004,0xe48000100490230,0x810006e800017fd0,
  0x81306ad20e880002,0x9c449db40ca80011,0x90590ab20cb59159,0xa471d0757c11c78,0x8650005992620a87,0x279504029c64
])],
[(#[0x8a388b7ac64d58b4df404,0x8a38977ac64d58b4df404,0x8247b964d58b4df404,0x8a38247bb64d58b4df404,0x8247cb7c564d58b4df404,0x8a37d27c564d58b4df404,0x8a38247c564d58b4df404,0x8247d27c664d58b4df404,
  0x8a38247c964d58b4df404,0x8247d27cb64d58b4df404,0x8247ea7cb64d58b4df404,0x8247f57cb64d58b4df404],12,[
  0x9d749dc40e0c0003,0x9ed90ea8000281a0,0x10ea800009d50,0xaa8000882800a28,0x2b29c8406498e72,0x5d98ff605f49978,0x99d89c990e2a0002,0x9ca992820e800005,
  0x68492909d48,0x9cc90a3800020aa8,0x9c9402aa000129b4,0x6c800010e880000,0x8280
]),
(#[0x8248037cb64d58b4df404,0x82481d7cb64d58b4df404,0x8247cb64d58b4df404,0x87b8247cb64d58b4df404,0x88b8247cb64d58b4df404,0x8978247cb64d58b4df404,0x89f8247cb64d58b4df404,0x8a38247cb64d58b4df404,
  0x88b7cb64d58b4df404,0x8247d164d58b4df404,0x89f8247d164d58b4df404,0x8348247d264d58b4df404],12,[
  0x698000206c80000,0xea8000428746ab2,0x294402b29ca48420,0x8aa00020ba80000,0xae8000029a402c2,0x19cb40e980001,0xea800069cc40e82,0x9c941bc699c9,
  0xeb8000c29a42944,0x1cd490160b889b89,0x9cd484d01b756ac2,0xcf19006295402e2,0x19ce40e980001,0x2f20a38
]),
(#[0x8428247d264d58b4df404,0x8868247d264d58b4df404,0x8a38247d264d58b4df404,0x8aa8247d264d58b4df404,0x8867d264d58b4df404,0x8a388b7d264d58b4df404,0x8a38977d264d58b4df404,0x8247e864d58b4df404,
  0x8a38247ed64d58b4df404,0x8247fb64d58b4df404,0x8a38247fd64d58b4df404,0x82480264d58b4df404],12,[
  0x29cf40aa80001,0x203029d090938,0x283709d140a28,0x884b09d290e28,0x86500aa29c390ea8,0x9d091b951b2528c2,0x200c2800030010,0xa34000384f08420,
  0x69d589d249ed1,0x8620024092720eb8,0x2298403429d64,0x686109d740e08,0x8690025092920eac,0x2297803369d40,0x886809d500e28,0x3229d3486c00eaa,
  0x3269d3886c92964,0x2968
]),
(#[0x8a382480464d58b4df404,0x82481764d58b4df404,0x8a382481964d58b4df404,0x8a382468058b4df404,0x82476a68d58b4df404,0x82479c69658b4df404,0x8247ac69e58b4df404,0x8247d269e58b4df404,
  0x8247cb6a258b4df404,0x8248107ac6a458b4df404,0x8248107d26a458b4df404,0x8a38248106a458b4df404],12,[
  0x9d589d540a280003,0x92890ea8000486b0,0x2026992800260,0x6871087000e80,0x8bd02a148bc00ba8,0x80183016329d8,0x99e00c759ae20ea8,0x9ae81c321c3899e6,
  0x8e000ea800040c74,0xf29f202d09d96,0x98929e509ee40caa,0x1cc898a20b620cd5,0xc570c2727776495,0x27a58f50031098b2,0xb529e600ea80008,0x1c251bf528d28f50,
  0xea8000403729e90,0x2a6403929eb08fc0,0x65109ef40ea80003,0x8f300ea800028ef0,0x9ed00ea800018f36
]),
(#[0x8248107ac6b858b4df404,0x8a38248106b858b4df404,0x8a382480758b4df404,0x8a389f82481058b4df404,0x82478164d5e54df404,0x82479c64d5fc4df404,0x8247ac64d61e4df404,0x8247f57ac64d6294df404,
  0x8a38247f564d6294df404,0x82480c6b464d4df404,0x8a38247f164d4df404,0x8a38978247f564d4df404],12,[
  0x66509ef20ea80004,0xea0000290a06656,0xea8000669949dc0,0x29e891c02a5491b0,0xe92000301d301c3,0x891a691a09180,0x1d439de198700ea8,0x988004109df11d57,
  0x99300ea800040439,0xf2a4203809ea9,0x9e029e559ee90caa,0x6f19e220c620cc5,0xb370b071d1757d1,0x4429e7503a09e32,0x9a709ef106a80004,0xaa800029aa89aa0,
  0xea800049d289ed5,0x2a7303b19d809c00,0x2a359cb00ea80006,0x2c302b306609cc0,0x9ca006700a800003,0x9ca8
]),
(#[0x8a38977f564d4df404],1,[
  0x28179d500ea00016,0x28149d582a879d20,0x28e39d702a849d28,0x67000219cc09c90,0x67000299cc89c98,0x2100299d089d00
])]
])

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def level7 : Table := (120,[
[(#[0x8246ce64d58b4df404022001,0x8246ce64d58b4df4040a8001,0x8246ce64d58b4df4040ea001,0x8246ce64d58b4df40413a001],4,[
  0x62800020a280000,0x6a8000000580084,0xe280000
]),
(#[0x8246ce64d58b4df4042d3001,0x8246ce64d58b4df404322001,0x8246ce64d58b4df4043d1001,0x8246ce64d58b55e4df404001],4,[
  0xe8000080aa80000,0x210096003100a4,0x41007000270090,0x200b50ca80008,0x1700c3001200c8,0xa380000000700b0
]),
(#[0x8246ce64d60058b4df404001,0x8246ce64d58b4df404001,0x87b8246ce64d58b4df404001,0x8246ce64d58b4df404022009],4,[
  0xea8000004ac0000,0xe0800090ba80000,0xdb50c8504e30060,0x1c002000d400ce0,0x140
]),
(#[0x8246ce64d58b4df4040a8009,0x8246ce64d58b4df404009,0x8a38246ce64d58b4df404009,0x8246ce64d58b4df40402900b],4,[
  0x23d000600e08000b,0x2ff02e9032402de0,0x1f0022001a00240,0x600ea8001f01d0,0xb79401109be50190,0x9db801049ea20230,0x9e9601209da801b0,0x9e7901309d9400f0,
  0x20000609c7100d0,0xb3d001f000609ef3,0x150026001600250,0xe82000801700220,0xb690b7f09dc8b7a4,0x1800190b6030060,0x5f300600e280008,0x30003600d520c98,
  0x2800350
]),
(#[0x8246ce64d58b4df4040ea00b,0x8246ce64d58b4df40400b,0x8a38246ce64d58b4df40400b,0x8246ce64d58b4df404022016],4,[
  0x422000600e280008,0x33003904aa04900,0xea8001d02900310,0x9c5500d29e500110,0x2709c9802f00060,0x1299d8400f89e86,0x609c6100e09e69,0x33000609f530360,
  0x3a002e00370b3f0,0x35002b0039002a0,0xb8100ea8000602c0,0x2f0b6230060b6b0,0x600aa8000702d0,0x5000d600c6501e5,0x49004d8
]),
(#[0x8246ce64d58b4df4042d3016,0x8246ce64d58b4df404016,0x8246ce64d58b4df40402201a,0x8246ce64d58b4df40432201a],4,[
  0x7b80006008a80008,0x4a804a07c987c90,0xea8001904c004f0,0x609a4504d00060,0x9ec604709a4204d8,0x9f4104809b340118,0x9ec304739b610273,0x4f000609b370110,
  0x4a005180510b4a0,0x600e88000d04a8,0xcd00dd50c750328,0xcc50dc00d150e70,0x55005c606300d70,0x840000600e800015,0x853685a089508530,0x85f6869085f08696,
  0x590067005608660,0x62005a006260566,0x5b0060005a6
]),
(#[0x8246ce64d58b4df40401a,0x8246ce64d58b4df404029022,0x8246ce64d58b4df40402e022,0x8246ce64d58b4df4040a8022],4,[
  0x5c000600ea8002a,0x660b7c404709ae5,0x5d09b8201349ee2,0x9ae405c600609b72,0x9ed90616b7b60484,0x9b4105e09b510126,0x9ed30610b7b00483,0x9b4705e69b570120,
  0xb4e00600b7000060,0x646064005800656,0x586065005660560,0x131004e008aa0009,0xc620f2801e201e5,0x907000c650f20,0x32813b005f00ea8,0xf300c740f360322,
  0xe08000c07100c75,0x23d004e33bb001e0,0xcb00df52f402ff0,0x7c007e00d050d40
]),
(#[0x8246ce64d58b4df0a8022,0x8246ce64d58b4df4040ea022,0x8246ce64d58b4df40411d022,0x8246ce64d58b4df404130022],4,[
  0x8003e400ea80020,0x3470076004a524f0,0x58502a835800165,0x78007d004a53690,0x1195376007c036c0,0x77007400fb007f0,0x72010b507301090,0x7b00760107507e0,
  0xe0c00090fe50790,0x4300052551c00110,0xba50f4049f04a90,0x1200ea800060810,0xf5042e905455649,0x1300e8c000b0bb5,0x581249905333f29,0xe850bc50f6002e3,
  0x8600cf5
]),
(#[0x8246ce64d58b4df40413a022,0x8246ce64d58b4df404178022,0x8246ce64d58b4df178022,0x8246ce64d58b4df40418c022],4,[
  0x63f000600b280004,0xe88000a07500760,0x422305f153530323,0xd250d5049e34aa3,0xea8001b09100930,0x565434309505563,0x56501554e2308c0,0x9104ef308d00920,
  0x10a007350fc04f63,0xfd51135093008a0,0x8e0090008c00720,0x90860094010c5,0x685563602730c8e,0xf7048f64d5642f6,0x9700be5
]),
(#[0x8246ce64d58b4df40419b022,0x8246ce64d58b4df4041a6022,0x8246ce64d58b4df4041aa022,0x8246ce64d58b4df404282022],4,[
  0x3f1601260ea8000b,0x2db6335624a60691,0xca00de50bf50f80,0x1130ba2000909a0,0x334324b306b53f03,0x9d00c050f902dc3,0x640300600a680005,0x708b008c05f03,
  0x4a83f3200600aa8,0xc150e9510700175
]),
(#[0x8246ce64d58b4df404288022,0x6ce64d58b4df404299022,0x8246ce64d58b4df404299022,0x8246ce64d58b4df299022],4,[
  0x565200600ae80005,0xb113002b80566,0x5b320b5064320ea8,0x2c85d725dc20af0,0xd800b2002c35d77,0x644200600aa80004,0xea8000f0b200af0,0xb205b420b606462,
  0x10d007550ff05f92,0xff508b010d508b5,0xc200af00750
]),
(#[0x8246ce64d58b4df4042d3022,0x8246ce64d58b4df404322022,0x8246ce64d58b4df4043d1022,0x8246ce64d58b4df3d1022],4,[
  0x7fc004e00aa8000a,0x7c987e507b8001e5,0xb900b750d6007a5,0x8b1005f00e880010,0x853687a084000328,0xea00ab00e1508f5,0xd700aa50e000ae5,0xa28000d0bd00b85,
  0xa900e2596b00060,0xad50eb00ad00eb5,0xc300b000a950e20,0xb3500ea8001b0af0,0x99a00c3096600d30,0x76510600c4511a5,0x11200c5511e50a80,0xc5011e00ac008c5,
  0x11a00ac508c01125,0xa85076010650c40,0xb100af0
]),
(#[0x8246ce64d58b4df4b1404022,0x8246ce64d58b4df4ba404022,0x8246ce64d58b4df4c3404022,0x8246ce64d58b4df4d7404022],4,[
  0x801604700ea80006,0x96510007c0203f5,0x8b8904800e08000c,0xa05101084a20425,0xa250e300a350ee5,0xc8800120a450d90,0x84b304548b730473,0x854387b8854887b3,
  0xfa00fa50a501020,0xa650ec00a600ec5,0xaa8000a0a700da0,0x80510509eb80060,0x8450ed008850f05,0x8250e40
]),
(#[0x8246ce64d58b4df4da404022,0x8246ce64d58b4e34df404022,0x8246ce64d58b55e4df404022,0x8246ce64d58b56f4df404022],4,[
  0x9ef800600a380009,0x805107001c504d8,0x708750f150785,0x60020505000a38,0x765107007d59a42,0x22505100a380007,0x7e50b90aaf80060,0x4840ea800061080,
  0x10e07c1404038024,0xa10
]),
(#[0x8246ce64d58b5854df404022,0x8246ce64d58b5884df404022,0x8246ce64d58e58b4df404022,0x8246ce64d60058b4df404022],4,[
  0x9f2600600e88000a,0x9e50e6509551110,0x9850e5009b50ef0,0x9f5600600ae80007,0x9551130030805c6,0x6300a2c000808d5,0x9f669ae400600368,0x708c511300925,
  0x60039806400a2c,0x114009350bd0af26
]),
(#[0x8246ce64d62958b4df404022,0x8246ce6a464d58b4df404022,0x8246ce6b864d58b4df404022,0x8247d26ce64d58b4df404022],4,[
  0x9a72b7e508e8000c,0xad3606c003780650,0x94511c5aad200d5,0x8b8000907251150,0xb10906d09a82b7d5,0x116011b5af1200f5,0xb8080eac000c0735,0x6e09b19b8039b14,
  0x11f5aae400e3ad44,0x608a0117011f0,0x104b0f306f00b38,0x7401180af33
])],
[(#[0x8246ce64d58b4df404022,0x87b8246ce64d58b4df404022,0x88b8246ce64d58b4df404022,0x8978246ce64d58b4df404022],4,[
  0xc2000600ea80022,0x1e59ef804e09660,0x3289f5605f09a42,0x3239f5105f19ae4,0x1e09ef304e39ae9,0xb5600d8000609a47,0x8f5113007a51070,0x7a0107508f01135,
  0xb100b000d800c20,0x6099a00b280005,0x90b100b200c30,0x4e09a92b7f50a38,0x11d5b3d201e5b600,0xaac000a0b300c80,0x5f0b7709b24b818,0x1205b3f20328b620,
  0xb400c90
]),
(#[0x87b6ce64d58b4df404022,0x8246ce64d58b55e4df022,0x8246ce64d60058b4df022,0x8246ce64d58b55e4df40402d],4,[
  0x96b00c300ea80013,0x3539f6103589f66,0x1080b5600d30b350,0x11450915114007c5,0xb0007c010850910,0x4900ea800200b20,0x10409a5201450518,0x9f719b040656bdc2,
  0x108002509f0303a3,0x11c507e507a5bfc2,0xfa5097011b509d5,0x1150070011d50815,0x11800990116009f5,0x18075510300830,0x288064605500ea8,0x9f13c07211009af4,
  0x1150c1a211400260,0x11f5093508f50895,0x11700710120509a0,0x10f00850116509c0,0x10700aa8000a08b5,0x60022510780222,0x133013401348aa80,0x12f0
]),
(#[0x8246ce64d58b4df40402d,0x8246ce64d60058b4df404030,0x8246ce64d58b4df404030,0x8246ce64d58b4df4040a803c],4,[
  0x9ef00d300eb80023,0x9ef80d32966001e2,0x9f8606c6966201e5,0x9fa106e199e403b8,0x9f8306c39aa103d3,0x1330006099e703b0,0x135812e01368b600,0x13501308132012d0,
  0x132812e8136012d8,0x113008ac000a1300,0x60039811360392,0x13d013e013e6aed0,0xd300eac001f1390,0x6f2966003229f50,0xd349a0203e49fb2,0x6d9966403289f56,
  0x6d399f103c69f99,0x6099f703c09f93,0x138013f6b62013d0,0x138613f013a613c0,0x668000b13a013c6,0x32502da022200060,0x152015c030002e80,0x1590154015a0
]),
(#[0x8246ce64d58b4df40417803c,0x8248106ce64d58b4df40403c,0x8246ce64d58b4df40403c,0x8246ce64d58b4df4040ea043],4,[
  0x1de3006006a80009,0x4b1349734c9348a3,0x91550157014d0,0xb8d69562acc10e82,0x14f0b2310060b860,0xea8002114c01510,0x146091e515100060,0x1440a3b815b0b935,
  0x1470955215309572,0x60929414209fd6,0x15700060a22915a0,0xd0b3601480a0d3,0x14d0149015d0ad77,0x15e014b0159014a0,0x6006a800070720,0x17064ac048d01ff9,
  0x173016e0
]),
(#[0x8248106ce64d58b4df404043,0x8246ce64d58b4df404043,0x8246ce64d58b4df40413a049,0x8248106ce64d58b4df404049],4,[
  0xb890b8960ea80006,0x16c016d0b3310060,0x9fc014600ea8001f,0x16d0006092751422,0x14289fc614669492,0xa179170600609274,0x1690a17317000060,0x1710adc100e0b370,
  0x173016b0173616a6,0x171608a2174016b6,0x600e48000716a0,0x18365e295f2023d9,0xe880006185017f0,0xb6010060b920b926,0x12f11800
]),
(#[0x8246ce64d58b4df404049,0x8246ce64d58b4df4040a8051,0x8246ce64d58b4df4041dc051,0x8247f56ce64d58b4df404051],4,[
  0x9ff014800ea8001b,0xa3d2169092551432,0x9ff6148695321450,0x1836006092541430,0xa35318300060a359,0x1820aa8118000060,0x18500759185617e0,0x6006a2000b0753,
  0x2e7032602d901ff0,0x1980190019b03010,0x6a8000919701920,0x501848c840810060,0x193019504ae84788,0xb0440ea2000818b0,0x60b960b9b89412,0x18e018f0b333
]),
(#[0x8246ce64d58b4df404051,0x8246ce64d58b4df40413005c,0x8247f56ce64d58b4df40405c,0x8246ce64d58b4df40405c],4,[
  0x18f000600ea8001f,0x19a0b82518809355,0x191094221445a008,0xa4f6198000609402,0x96291420a0411890,0x18a0a44319500060,0x1970b13700f0b380,0x1990073019c018d0,
  0x6006e0000718c0,0x30392d8932a91de9,0x6c800061ac01af8,0xb2340060ba40ba48,0xee800191ab01ad0,0x94451449a0101890,0x94421441a0181898,0xa5c61af8ba780060,
  0x6095d11ad00060,0x1aa0a5c31af0ba70,0x1b00b1840100b390,0x741
]),
(#[0x8246ce64d58b4df40413a060,0x8247f56ce64d58b4df404060,0x8246ce64d58b4df404060,0x8246ce64d58b4df4040a8079],4,[
  0x422900600e280008,0x1ba01bd85e395f40,0xe8800061b901bf0,0xb6240060bb10bb18,0xea8001913941bb0,0x93e51452a03018a0,0x93e21451a03818a8,0x1aa0a6961bd80060,
  0x6096011430a061,0x1bb00060a6931bd0,0x1bf008b61bf8aed4,0x600e08000808b3,0x30402e102d701ae4,0x1e101dd01e20
]),
(#[0x8246ce64d58b4df4040ea079,0x8246ce64d58b4df4042d3079,0x8246ce64d58b4df404079,0x8246ce64d58b4df4040a8088],4,[
  0x1562006006a80006,0x1dc01e304b204890,0x78f300600ea80007,0x1e001d707c487c80,0x600ea8001a1db0,0x9008006080c51dc0,0xa3f61d408e781dd0,0xa1391d508df41880,
  0x1e00006083771460,0x110b3a01d60a843,0x1e101d701e40a6f7,0x600e88000e1da0,0x2e6032702d601940,0x2f8030502f2030d0,0x20501fa020802f60,0x1fc0
]),
(#[0x8246ce64d58b4df40411d088,0x8246ce64d58b4df404322088,0x8246ce64d58b4df404088,0x8246ce64d58b4df4040a8097],4,[
  0x16f200600ea0000c,0x5029487949694ca9,0x4a194a394b894779,0xe8000141f9020a0,0x896082e57a230060,0x83c186a685168596,0x1f10860686208710,0x1f6020401f502090,
  0x1f8020101f702020,0x1f9000600ea80028,0x2070b9441d4082f5,0x1fb090f81894a402,0x8d271fc0006090e8,0xa0992030b8361d59,0x83b11fd083d11470,0xa9832020bc100060,
  0xb3b02000b6501f00,0xa7571fe0a7470120,0x1f1020c01f3020b0,0x628000e1f402060,0x32802d5015600060,0x30602ee031802e50,0x21f022892f502f90,0x21e92260
]),
(#[0x8246ce64d58b4df404388097,0x8246ce64d58b4df404097,0x8246ce64d58b4df4040a80a1,0x8246ce64d58b4df40413a0a1],4,[
  0x78f100600ea80013,0x86c185d186c581b3,0x863189a181b785d5,0x229021b0229985e1,0x224021c0225021b9,0x600ea8002221d0,0xb9941d5081c321e0,0x91181899a4b22279,
  0xb9981d5991082200,0x91141890a4b62270,0x21e9006091042209,0x2250bd00006081c7,0x2230b66021a0a8f1,0x2210a7a30130b3c0,0x600628000ea7b3,0x2e4032902d4001e0,
  0x2f1030e02ed03190,0x23e0238024503070,0x600e28000c23c0,0x60805d5060a91812,0x5f705ca95fb05d29,0x237024705e09
]),
(#[0x8246ce64d58b4df4043d10a1,0x8246ce64d58b4df4040a1,0x8246ce64d58b4df4040ea0a8,0x8246ce64d58b4df40411d0a8],4,[
  0x7b83006006280014,0x980590c897157fb5,0x9780822797e08da7,0x2330246007609645,0x2350241023402430,0xea80024236023f0,0x1d607fc523700060,0x1aa4a5b22440b9f4,
  0x1f0090b8239090d8,0x18a0a4e62420b9a8,0x21a08d9723a08db7,0x1480a2192400b8b6,0x60821723b08237,0x60ab0323f0be50,0x7602480a2a723c0,0x58101de00e280009,
  0x48904d6015621ae4,0xa2d7033604b60,0x194059201ff00ea8,0x4d8949494cc916f2,0x2d6033704879
]),
(#[0x8246ce64d58b4df4041300a8,0x8246ce64d58b4df40413a0a8,0x8246ce64d58b4df4041780a8,0x8246ce64d58b4df40418c0a8],4,[
  0x5ac0222007a8000d,0x2ec931a915691560,0x2d5033802d593389,0xa25202ec031a0,0x1e0625023d00e28,0x5e605d4060b91812,0xb2d4033905e09,0x222065d0156007a8,
  0x4b1347934cd31de3,0x2f3030002bd047a3,0x66e014600c8e0009,0x47f64da63fe322f0,0x25502cd033a0
]),
(#[0x8246ce64d58b4df40419b0a8,0x8246ce64d58b4df4041a60a8,0x8246ce64d58b4df4041aa0a8,0x8246ce64d58b4df4041dc0a8],4,[
  0x67f0147006ac000d,0x2e0632c622e622e0,0x2cc033b02cc633b6,0x725702e0032c0,0x31b3680600600e88,0x2c8033d035632df3,0x682614800e8c000b,0x5ce360c3401322a0,
  0x2c7033e05cf35e96,0x194006a8000c25a0,0x506840811ff06bf0,0x301049984ae84718,0x262026402f00
]),
(#[0x8246ce64d58b4df1dc0a8,0x8246ce64d58b4df4042020a8,0x8246ce64d58b4df4042170a8,0x8246ce64d58b4df4042300a8],4,[
  0x26806ea00ea8001d,0x266025b01f1043f8,0x25e026301f1025d0,0x4f384eb826204e38,0x2640149534800150,0x25b035a01f413660,0x370035c025f02610,0x925c0265002a8,
  0x21807080188006ae,0x33f02b9833f82188,0x7a8000d26a02b90,0x1ee1214070a81890,0x2b7134112ea130f1,0x2ef0302018c11f41,0x600e28000725c1,0x4eb149114bf17098,
  0x18d725b0
]),
(#[0x8246ce64d58b4df4042320a8,0x8246ce64d58b4df40424b0a8,0x8246ce64d58b4df24b0a8,0x8246ce64d58b4df4042670a8],4,[
  0x70c818a00ea8000b,0x5c785fe156d120d0,0x2b8034005d815ea8,0x1ae40628000a2710,0x30351de51de07304,0x27752eb030302eb5,0x73740ea8001d2770,0x1d751d7027a527a0,
  0x34b5274027651d70,0x1490359534951f30,0x160371535652770,0x1495359035602775,0x27601d7534901f35,0x165371034b02745,0x6fe9189907a80008,0x49844af441041ec0,
  0x16a41f35
])],
[(#[0x8246ce64d58b4df40426c0a8,0x8246ce64d58b4df4042710a8,0x8246ce64d58b4df4042880a8,0x8246ce64d58b4df40428d0a8],4,[
  0x748400600e0c0007,0x14b71d7549254b05,0x1aa40e2800082850,0x5f3457151e5074c4,0x52b6034205da5,0x505267b900600ea8,0x7a8000636604732,0x47474c0766a90060,
  0x29502920
]),
(#[0x8246ce64d58b4df28d0a8,0x8246ce64d58b4df4042940a8,0x82464d58b4df4042940a8,0x8246ce64d58b4df4042990a8],4,[
  0x467729b00da80016,0x14a0493729302980,0x16a434a04b672950,0x2bd0292018c135b0,0x2e7372033c01da7,0x869297025c12960,0x685200600e080008,0x2c9031002c973107,
  0xea800142a402a00,0x2a002ac72ab06879,0x2cb72a301da02d17,0x18d035d72ca729f7,0x170373714b034c7,0x29e02a2030802a40,0x68d900600e280005,0x37605c825ff7
]),
(#[0x8246ce64d58b4df4042d30a8,0x8246ce64d58b4df4043220a8,0x8246ce64d58b4df4043880a8,0x8246ce64d58b4df3880a8],4,[
  0x80c01de00e080009,0x7c487e6078f31ae4,0x112b5030402750,0x19408c101ff00e88,0x87c0858689707a23,0x28e032d026008516,0x2b3030502b203110,0x6a800132b402fa0,
  0x78f115608e752220,0x81b7881585b186d5,0x291031c028d032e0,0x2b102fb02ae03060,0x242c0029202c20,0x84e52c8090050ca8,0x2bb02c502ba014d0,0x2bc014d085612c10,
  0x2c60383088e12c00,0x37d028c01f353500,0x29001f4136002c40,0x2bf02ba029402920,0x2be037902af02ad0,0x2c302b0005853740,0x2520
]),
(#[0x8246ce64d58b4df4043b90a8,0x8246ce64d58b4df3b90a8,0x8246ce64d58b4df4043d10a8,0x8246ce64d58b4df4b14040a8],4,[
  0x7d35006006280007,0x2d202a107ee57ca3,0xb3500ea800112a00,0x2d002d307cc32f70,0x1d7535407ee32d20,0x29a02ba025b03640,0x4a537502a172a00,0x9a4023d006280011,
  0x8ec897257b8301e0,0x32f007a096459670,0x312028f031d028b0,0x82a5030702990,0x1c6083861d400eaa,0x34d07c527e867af2,0x27c0
]),
(#[0x8246ce64d58b4df4ba4040a8,0x8246ce64d58b4df4c34040a8,0x8246ce64d58b4df4cc4040a8,0x8246ce64d58b4cc4040a8],4,[
  0x8dc91d500e0a000e,0x84f287e97b371c40,0x281031e027b034f0,0x28a02fc028903090,0xa58200600c8c000e,0x353088e884e88823,0x280031f0343027a0,0x28802fd028403130,
  0xa5c200600e28000c,0x8e981ac98eb81dd0,0x2740344027a03560,0xea2002527f03200,0x587ca32d000058,0x1fa08eb832a0ba74,0x21f08d1719008fa8,0x5881a715208f48,
  0x23808f282e209098,0x34408f0801a09018,0x2bb025d034502790,0x29f72e202d002930,0x2e300770346029e7,0x27e0
]),
(#[0x8246ce64d58b4df4d74040a8,0x8246ce64d58b4ee4df4040a8,0x8246ce64d58b55e4df4040a8,0x8246ce64d58b56f4df4040a8],4,[
  0xa5a21d600eaa000e,0x8e6899328e381b29,0x27d0321027803550,0x286030a028303140,0x1af41e2006380009,0x38008e7800608eb8,0x61d7535602765,0x608ed8ba540e28,
  0x835702775a1d7,0x1d597cb97d240ea8,0x35f079e71a708259,0x2690
]),
(#[0x8246ce64d58b5734df4040a8,0x8246ce64d58b57d4df4040a8,0x8246ce64d58b5854df4040a8,0x8246ce64d59c58b4df4040a8],4,[
  0x850786b40e28000c,0x26803630a4960060,0x26f0315026c03300,0xea8000927302fe0,0xa4f600608d178d57,0x2680366019201fc0,0x97040e28000e25e0,0x19e0a4d61f008f98,
  0x3310267036508ce7,0x30b026e0316026b0,0xa52606a6000a2700,0x60198020508fa8,0x36602630a5068d27,0x25b0
]),
(#[0x8246ce64d60058b4df4040a8,0x8246ce64d62958b4df4040a8,0x8246ce64d63a58b4df4040a8,0x8246ce64d64058b4df4040a8],4,[
  0x8fd8b2740e280006,0x36702640a1170060,0x8fc8ba040ea8000c,0xadb6219019902060,0x2650384095871445,0xe88000614953680,0xa1d900607c677de1,0xe8800091da72ba0,
  0xa229006081a781d7,0x29402ba0154021e9,0x2bc0
]),
(#[0x8246ce64d64558b4df4040a8,0x8246ce65764d58b4df4040a8,0x8246ce69864d58b4df4040a8,0x8246ce6a464d58b4df4040a8],4,[
  0x8f3898110e28000e,0x81771600a20921a0,0x25603320254036b0,0x259030c025803220,0x8f48a26906a8000a,0x81c7006015a02260,0x29402c802c10a239,0x8f78b0650e8c0006,
  0x29402c20a0770060,0x8f68ba240caa0009,0x94371440b1292300,0x29c02ce03850
]),
(#[0x8246ce6b864d58b4df4040a8,0x8246ce6bf64d58b4df4040a8,0x8247486ce64d58b4df4040a8,0x8247ac6ce64d58b4df4040a8],4,[
  0x8ff8ac1406ac000e,0x81f7b8c68d77b9c8,0x92871420ad692310,0x29d02cf0296037e0,0x8ee898270e28000c,0x24f036f0aaf50060,0x2510323025003330,0xe28000925303170,
  0xb3d000608f08a2f7,0x24f0376001d023c0,0x7ee30e0c00070790,0x2d2000608f28ac25,0x2a172a40
]),
(#[0x8247d26ce64d58b4df4040a8,0x8247f56ce64d58b4df4040a8,0x8248106ce64d58b4df4040a8,0x8246ce64d58b4df4040a8],4,[
  0x8f18ba440e2a0008,0xa2271ae4b2331de0,0xea2000b2a602d80,0x8d67b9b88fe8b054,0x1940b3331ff0bf30,0xc2a702d90a177,0xb8d68f88acd10e88,0xb2312220bf4081e7,
  0x2da02c30a0d71560,0x600ea800262a80,0xba741de07cc32d10,0x90081ae4a5c232a0,0xa4f61ff08e782e10,0xa22922208d271940,0x3080006081c71560,0x1e0b3d023d0abc3,
  0x366027503560a2a7,0x2d1029402bd02600,0x37602a172a103080,0x7a0
]),
(#[0x8318246ce64d58b4df4040a8,0x87b8246ce64d58b4df4040a8,0x88b8246ce64d58b4df4040a8,0x8978246ce64d58b4df4040a8],4,[
  0x9018ba840e28000a,0x6001f023e0bf60,0x4a5376007b0a2a7,0x9048bac40e280006,0x7c037c0a3370060,0x9038bad40c8e0009,0xa3270104b5c224c0,0xe016537703860,
  0xb9d89078ba940eac,0x24d0a2d7b6708d87,0x37f0a31700f0b5b6,0x2a8378037a0
]),
(#[0x89f8246ce64d58b4df4040a8,0x8a38246ce64d58b4df4040a8,0x8247ac64d58b4df4040a8,0x8246ce64d58b4ee4040a8],4,[
  0x9068baa40e8c000e,0xa2c7b6808207b8e6,0xa30700d0b59924e0,0x2a902dd037b02970,0x9058bab40e88000b,0x23d0a2b7b690bfc0,0x2de0a35701e0b603,0x2d200ea8001a2aa0,
  0x909832b01e107ee5,0x1970a5068e982e20,0x2f70b3501590a239,0x35700220bf60abc3,0x2c00262036702770,0x37c02a402a102950,0x840ea2002207e0,0x900800847d352d30,
  0xa52620808eb82e10,0xa26922898d5719b0,0x32b0008481d715c0,0x240ba842450ac25,0x38101d853800a2f7,0x2d3029802c502660,0x38202a272a3032b0,0x7f0
]),
(#[0x8246ce64d58b55e4df0a8,0x8246ce64d60058b4df0a8,0x87b8246ce64d58b4df0a8,0x8246ce6bf64d58b4df4040bf],4,[
  0x38001e400ea80021,0x35208ea8344090a8,0xa2498d4720b0a1e7,0xbf82bf42357015d0,0x3840277527500250,0x34302550385026a0,0x368009d238602850,0x351016a434e026d0,
  0x1812d0377014b7,0x20c0345038100ea8,0x3670a12736208d37,0x36800260c182bf37,0x37e0264026002820,0x35e009a637f02570,0x378018d7361018c1,0xc2770ea8001d1380,
  0x34601b04a5d23820,0x15e0a25919c0a516,0xa2e72480bfc737c0,0x28703770a34736e0,0x27203780271037a0,0x2e736a025a037b0,0x7c007a0017736d0,0xab0500600e88000b,
  0x3be023673dc03b80,0x3bc039e03bd03990,0x3a20
]),
(#[0x8246ce64d58b4df4040bf,0x8246ce6bf64d58b4df0bf,0x8246ce64d58b4df0bf,0x8246ce64d58b4df4040ea0d8],4,[
  0x6000000ea8002c,0xa5e21e907b833b80,0xa53621108e481b24,0xa27922c08cf71a10,0xabc304e381871630,0xb56023d09a472f70,0x3c603b50a2a70d30,0x3cd03b6025922785,
  0x3d403b703b203aa0,0x3dd03b903b303a70,0x3e503ba02a5724f0,0xea800263b400800,0x97873dc0be570000,0x3ee03de03ef03c10,0x3af039b039a039c0,0x3ec03e003ed03c80,
  0x3ab03a0039f03a10,0x3ea03e203eb03cf0,0x23333a303a293a40,0xa930a830000,0x3d903d803a603a50,0xea8003c3a500a83,0x3c301b143c501e70,0x3ca01a003cc020f0,
  0x3d1016203d3022b0,0x3da024f03dd004b5,0x3db008003e502320,0x26e426b83ce03bf0,0x3ae03a803d503c00,0x3b0039803df03c20,0x3b1009e23e603c40,0x27d125863d603c70,
  0x3ac039d03e103c90,0x3ad009b63e703cb0,0x28b325393e303d00,0x3a9008893e803d20,0x3a600a933e903d70,0x194800600e280007,0x407940a04b704880,0x4040
]),
(#[0x8246ce64d58b4df4b14040d8,0x8246ce64d58b4df4040d8,0x8246ce64d58b4df4040ea0e3,0x8246ce64d58b4df40413a0e3],4,[
  0x7a2200600a280008,0x25b425b87c767c72,0xea8001940604090,0x83651462a0801d40,0x608c1840700060,0xa0891d498c144079,0x4090006083611466,0x270b3e04030ae23,
  0x25b840b940b0a773,0x6006a8000d25b4,0x4860476050300320,0x49b04be049504cb0,0x4160421042304b90,0x1bc400600e80000d,0x5d3960905cc05fd9,0x5e195f805cb95fc0,
  0x418041e042a0
])],
[(#[0x8246ce64d58b4df4d74040e3,0x8246ce64d58b4df4040e3,0x8246ce64d58b4df40411d0ea,0x8246ce64d58b4df40413a0ea],4,[
  0x813596e202a80015,0x96f88b0884030060,0x9872834197f88c84,0x8c23af542d09658,0x419042703ab44290,0x2641b041a04250,0x42c0b8421d600ea8,0x41d081451482a0c0,
  0x8b1841e000608125,0xa4364280b9584030,0x8c7441f08c9418a8,0xa1694260b8861f09,0x8331420083511690,0xaf434250c0e00060,0x4240a61742100060,0x941b008c242b0,
  0x19485a0040800e34,0x4d7048894d791944,0xea8000943504880,0x1bc4032062f04220,0x48604d905e195e70,0x4370
]),
(#[0x8246ce64d58b4df4041780ea,0x8246ce64d58b4df40418c0ea,0x8246ce64d58b4df4041aa0ea,0x8246ce64d58b4df4041dc0ea],4,[
  0x668014600e8c0008,0x46f34dd31ef32169,0x6a8000849d04ab0,0x1ff31ff9673016f0,0x49c04ac049c64ac6,0x67d616900ea80009,0x5cd35e863fb320e9,0xa43b047e04db0,
  0x41296fc018800b30,0x4ad049a84ad84121,0x43c043c849a0
]),
(#[0x8246ce64d58b4df4042300ea,0x8246ce64d58b4df4042320ea,0x8246ce64d58b4df40426c0ea,0x82464d58b4df40426c0ea],4,[
  0x6fd800600ea80004,0xea8000616b11f18,0x569140c0700818a8,0xe28000447d04dc0,0x451044f074f40060,0x459075190eaa000d,0x4e45480544f045a5,0x47b002b04f4516b6,
  0x4ba0451014a7
]),
(#[0x8246ce64d58b4df4042710ea,0x8246ce64d58b4df40428d0ea,0x8246ce64d58b4df4042990ea,0x8246ce64d58b4df4042d30ea],4,[
  0x779900600ea80005,0x54f6002c041b0,0x1ed0669214720ea8,0xea8000646401ed7,0x3f671e6066c21482,0xe28000846e04de0,0x78f3156281c01de0,0x46d04b207c807e98
]),
(#[0x8246ce64d58b4df4043220ea,0x8246ce64d58b4df4043880ea,0x8246ce64d58b4df4043b90ea,0x8246ce64d58b4df4043c10ea],4,[
  0x8cc01d400e200011,0x80b588067b051c89,0x46104df0852687d0,0x46b04b3046a04c10,0xd470046c04a40,0x1cf092b01d5009a8,0x4ce046004e0079c5,0x4a5046804b404630,
  0xe28000347204690,0x72947a0700060,0x1dc0a0d000600b28,0x475029474b001552
]),
(#[0x8246ce64d58b4df4043d10ea,0x8246ce64d58b4df42b4040ea,0x8246ce64d58b4df4b14040ea,0x8246ce64d58b4df4ba4040ea],4,[
  0xa0b01d600ca8000c,0x3a724e1080851632,0x46504c2046204cf0,0xb2800083b374b50,0x80c5006015721e30,0x29474bb0504085c3,0x82f240800e28000a,0x7c767e727a221948,
  0x47c045f04b702608,0x8d291ff90e28000e,0x82e187f27a2116f0,0x44b04d0044805080,0x45e04a6045d04b80
]),
(#[0x8246ce64d58b4df4c34040ea,0x8246ce64d58b4c34040ea,0x8246ce64d58b4df4d74040ea,0x8246ce64d58b55e4df4040ea],4,[
  0x8878006006a8000d,0x44a04d1044705090,0x4a70450044e04c30,0x1944f0483045c0,0xb35014d285c30ea8,0x8873483086134a20,0x2927482044605070,0x1f184e9048504fd0,
  0x44f044d048404490,0x4f5048104f804505,0x6a8001045b00568,0x840303209ae24220,0x3b0550a096589682,0x4c403ac44d2008f2,0x48e045204b9044c0,0x15921e400b2a0008,
  0x50b0a587006088e3,0x14a74bb0
]),
(#[0x8246ce64d58b56f4df4040ea,0x8246ce64d58b5734df4040ea,0x8246ce64d58b5784df4040ea,0x8246ce64d58b5854df4040ea],4,[
  0x82491d490ea80006,0x44004e5079b41a80,0xa3e600600e38000a,0x43f04e8043e050c0,0x44504a8044204c50,0xa44600600ca80009,0x43f04eb019384079,0xc44104c6025f8,
  0x1a18a42640300e28,0x4ea043d050d08be4,0x4bc03ae14c703aa8,0x4430
]),
(#[0x8246ce64d5a158b4df4040ea,0x8246ce64d60058b4df4040ea,0x8246ce64d62958b4df4040ea,0x8246ce64d63a58b4df4040ea],4,[
  0x195840a00ea80007,0x4eb026188c140060,0x41300eac00051f18,0x50e0a5771442b110,0x197840b00ea80007,0x262847c0a4970060,0x600ea800024ed0,0xa119
]),
(#[0x8246ce64d63d58b4df4040ea,0x8246ce64d64558b4df4040ea,0x8246ce65a64d58b4df4040ea,0x8246ce69864d58b4df4040ea],4,[
  0xa17900600da80004,0xea8000c16e01f99,0x82b11760a1591f09,0x43a04ee0439050f0,0x3b234bd03a864d30,0x170620a90da80005,0x6a18982f10060,0x41408105b85207b8,
  0xa5671422b171
]),
(#[0x8246ce6a464d58b4df4040ea,0x8246ce6b864d58b4df4040ea,0x8246ce6bf64d58b4df4040ea,0x8247406ce64d58b4df4040ea],4,[
  0x173620c906b80004,0xea00009a3e70060,0x171620b98c44b978,0x92a71428ad594150,0x600ea8000a4fe0,0x4f2039805100af28,0x4c8043604d404340,0x600ea8000739d9,
  0x4f6003104210b3f0,0x8e24340
]),
(#[0x8247ac6ce64d58b4df4040ea,0x8247d26ce64d58b4df4040ea,0x8247f56ce64d58b4df4040ea,0x8248106ce64d58b4df4040ea],4,[
  0x80f5b8620e2a000a,0xa5c71562b2331de0,0x454048a048202957,0x6088730e2a0005,0x9450545104830,0x40808c54b9680ea8,0x4ff0a4f71948b332,0x6b80009456048c0,
  0x1ff9bf398311b896,0x48d0a44716f0b331,0x4570
]),
(#[0x8246ce64d58b4df4040ea,0x8348246ce64d58b4df4040ea,0x87b8246ce64d58b4df4040ea,0x88b8246ce64d58b4df4040ea],4,[
  0xa0d01de00ea80020,0x4800006080c51562,0x1948a44640808613,0x16f0a1791ff98c14,0xb0034ba0006082f1,0xa6170320b3f04220,0x26084eb029474b60,0x450545004ba04800,
  0xe38000808f24f60,0x6003304230c170,0x5684f600902a617,0x8115b8720b380007,0xa6d700d2b5704310,0x42400e3800075110,0x4fc0a67700600350,0x91248e0
]),
(#[0x8978246ce64d58b4df4040ea,0x89f8246ce64d58b4df4040ea,0x8a38246ce64d58b4df4040ea,0x8247ac64d58b4df4040ea],4,[
  0x8c64b9880e30000b,0xa66700f8b5a64320,0x4a0001584f705000,0xb8a60eb800094380,0x4330a637b6a08321,0x4f90a65700e0b589,0xb6b0c1a00e38000a,0x320b6234220a627,
  0x458049004fa0a697,0x50401e100caa0023,0x88e8482080e54750,0x1710a1991998a456,0x4b00ba794bb01e10,0x50b00370bf70ba59,0x472043c850e02855,0x5110295729474640,
  0x48b026584ec00810,0x4fb0455045304bb0,0x942
]),
(#[0x8247d264d58b4df4040ea,0x8246ce64d62958b4040ea,0x88b8246ce64d58b4040ea,0x8246ce6bf64d58b4df4040fb],4,[
  0x887848300ea80011,0x4a20b3501730a189,0x4bb00390c170b003,0x450026484ed04660,0x1e09324fc04510,0x404015d2a0e00ea8,0x4e708c2418b840b9,0x4ed083012069a4a7,
  0x470003a0bf94bf34,0x260829674ec043c0,0x4ff025564fe02628,0x4e60097650004350,0x1a12e24f7016b1,0xa46615e2a0f00ea8,0x4fc01740a1a919c8,0x29042b04160c1a5,
  0x4fb0a6874f10a647,0x4f9044404f702977,0x4f0043704fa043b0,0xb091208f202b5,0x5600af4800600aa8,0x41a55500532039a0,0x39f9536051f05370
]),
(#[0x8246ce64d58b4df4040fb,0x8246ce6bf64d58b4040fb,0x8246ce64d58b4040fb,0x8246ce64d58b55e4df404118],4,[
  0xa1001e900ea8002c,0x60001080951602,0xa47640e084035320,0xa1b921198bf419e8,0xb00305f382c11766,0xb56242209ae74a20,0x53805280a6170d32,0x5400530025422865,
  0x5470531027042678,0x55105330443443a6,0x5580534045254340,0xea8002652600952,0x98775500c0e50010,0x561054e0562052b0,0x235739b0399039c0,0x55e0552055f053a0,
  0x4191520051f95210,0x55c0554055d05410,0x23433a0939e93a19,0x100ad30ac30010,0x54b054a052305220,0xea8003c52200ac3,0x52d015f252f01e80,0x53c019d853e040d0,
  0x5430175654502109,0x54c0434055100578,0x54d0095255804170,0x439243d853f05290,0x46574623546052a0,0x2997250054f052c0,0x52700820557052e0,0x2831256654805390,
  0x44c14369553053b0,0x52500986559053d0,0x28f3251955505420,0x5240084955a05440,0x52300ad355b05490,0x159235600e28000a,0x91e3006088e3ba54,0x14c7584045555880
])],
[(#[0x8246ce64d58b4df404118,0x8246ce64d60058b4df404125,0x8246ce64d58b4df404125,0x8246ce64d62958b4df40412b],4,[
  0xa0d02f700ea80026,0xba744a207cc31562,0x58001ae4a5c25850,0x1a90a55641598613,0x17c0a29923198b94,0xb233584000608047,0x9fe703b0b40057b0,0x83058902a875820,
  0x5830580026d85860,0x9f2587045354545,0x1732366006ac0007,0x5950598093530060,0x2f700eac002118e7,0x41307cc316f2a170,0x4a298ba81b84a5f2,0x230986141940a4f6,
  0x60805117d0a289,0xb41058d0b3335950,0x2a775930a02703c0,0x4561594008505990,0x29c3596009c65970,0x19744eb00ea8000a,0x9493006019784eb9,0x16c15a305a405a49
]),
(#[0x8246ce64d58b4df40412b,0x8246ce69864d58b4df404136,0x8246ce64d58b4df404136,0x8246ce64d58b4df4041aa13a],4,[
  0xa1c021900ea80025,0xa4424a20803517c2,0xa4464a2986131944,0xa1c9219986141948,0x5a300060803117c6,0x3d0b42059b0b332,0x5a2029d75a10a3c3,0x5a2909925a594575,
  0x5a1909965a504571,0x659e059f029d3,0x466795d3006007a2,0x271ab25ae04663,0x1569a2202f700ea8,0x1b89a60241407cc3,0x1b80a60641498ca3,0x1560a2292f798ca7,
  0xb2315ae000607cc1,0xa05303e0b4305a80,0x5ab95ab028255af9,0x2a675ad046674663,0x28215af008905b09,0x8995b002a635ad9,0x68a018100e480008,0x5c935f2623d323d9,
  0x5c995f20
]),
(#[0x6ce64d58b4df40423213a,0x8246ce64d58b4df40423213a,0x8246ce64d58b4df4042d313a,0x8246ce64d58b4df40432213a],4,[
  0x5bd076d00ea80015,0x5d9841b141b95bd8,0x5b805ba841b917e2,0x5d905f015bb05d01,0x41b15f095bb817e1,0xa5d095b885ba0,0x422976f01bc00e80,0x5f405d115f484221,
  0x65bb05bb85d19,0x1c2982701d600e28,0xc5be95eb07978,0x1cb98de01f000e84,0x60005c0961097ab5,0x5ec05c195f505bf9,0x5c29
]),
(#[0x8246ce64d58b4df40438813a,0x8246ce64d58b4df4043b913a,0x8246ce64d58b4df4043ba13a,0x8246ce64d58b4df4043d113a],4,[
  0x92d021a009a8000c,0x5c4060d979811d20,0x5c505f605c4960d0,0xe2800025c605ed0,0xb280004a3300060,0x17f92370a3500060,0xa2a023d00ea0000e,0x7fb599207b831812,
  0x524260e03a926149,0x3b475f7052776010
]),
(#[0x8246ce64d58b4df44a40413a,0x8246ce64d58b4df4b140413a,0x8246ce64d58b4df4c340413a,0x8246ce64d58b4df4c440413a],4,[
  0x183224700e280005,0x6a3707fc50060,0x1cd083a240300aa8,0xa5c305ee07aa2,0x6049a67200600ea0,0x60205b6961105b79,0x75bd95ef05b59,0x41e0a69200600a38,
  0x5b895bd95f001ba9
]),
(#[0x8246ce64d58b4df4d740413a,0x8246ce64d58b4f44df40413a,0x8246ce64d58b55e4df40413a,0x8246ce64d60058b4df40413a],4,[
  0xa61242200e800010,0x8b08994284031bc4,0x3ad461203b156059,0x52655f8052546030,0xa3800085d605b94,0x8b1800601bd442a0,0x41b55f005ba4a6a2,0x8005b8f20e380009,
  0xada057b08b38bb24,0x9615992631434,0xbb087ff5b9020b2c,0x1452b16058d08b54,0x60f093f3
]),
(#[0x8246ce64d62958b4df40413a,0x8246ce69864d58b4df40413a,0x6ce6bf64d58b4df40413a,0x8246ce6bf64d58b4df40413a],4,[
  0x8b68baf409a8000e,0xade259b08b64baf8,0x6130613995431451,0x17e15f1059e05db0,0x7fe5b9120f840008,0xb1a15a807fe1b916,0xea8001596131432,0x5dd096635e50b350,
  0x61793a50606996b3,0x41b5522061695e40,0x522961605e496170,0xaf33a59606041b1,0x600a28000d0b03,0x61893a60607999a3,0x6070523961805230,0xaf35dd00b133a69
]),
(#[0x8247ac6ce64d58b4df40413a,0x8247d26ce64d58b4df40413a,0x8246ce64d58b4df40413a,0x87b8246ce64d58b4df40413a],4,[
  0x7fd5b9220e0c0009,0x1812b60323d0bfc0,0xa13055e209ef3,0xc1a08b48bb140a38,0x9f531bc4b6234220,0x1e13a85e306199,0x1812a35023d00ea8,0x1bc4a69242207fc5,
  0x1bc0a69642298b18,0x1810a35923d98b14,0xb5635f9000607fc1,0x5f0096635dc00060,0x5dc05b905f095b94,0x40b130b035f90,0x60185224800e0c,0x9eb3
]),
(#[0x88b8246ce64d58b4df40413a,0x8a38246ce64d58b4df40413a,0x88b6ce64d58b4df40413a,0x8a382464d58b4df40413a],4,[
  0x1bf442b00caa0007,0x5bb45d609f230060,0x96b30e6800055fa0,0xb030b235dd00060,0x424041800ea80018,0x1820a3698b281b99,0x9f335df0b7735fa0,0x2718613925a26159,
  0x4370619943b660f9,0x5bc05f105bb45b94,0xea8001302c55de0,0x1bf9a6a21859a370,0x1850a3791bf0a6a6,0x5e50b35099a35dd0,0x5fa95bb95fa0b563,0xb230b135bb0
]),
(#[0x8246ce64d58b4df404144,0x87b8246ce64d58b4df404144,0x8246ce64d58b4df404146,0x88b8246ce64d58b4df404146],4,[
  0xa3502f700eac0021,0xa6e243107cc31812,0xa6c643398ac81c14,0xa3a924e98ab71c00,0x629000607f671860,0x1e0b3d05e50b603,0x62b0287562a09663,0x62602aa762704448,
  0x70b3362805bc8,0x60185237600e28,0x187629062c09be3,0xa38024c00eb80021,0xa6924a207f551862,0xa6b6432986131bc4,0xa39924d98aa41c08,0x633000607f711870,
  0x320b3f05e50b623,0x63502a9763009663,0x62e0458563102728,0xa0b4363204389,0x5f001bf44f600e38,0x63609c9300600350,0x2d563306340
]),
(#[0x8246ce64d63a58b4df40417f,0x8246ce64d58b4df40417f,0x8246ce64d63a58b4df404192,0x8246ce64d58b4df404192],4,[
  0xa8450060068c0005,0x2329a91db765a0,0x78f165a000600ea8,0x7b571c65a7286500,0x7a071a88a5466530,0x81c74a23b0012220,0x80c72f70abc31de3,0x826703f0b4406570,
  0x4408660027c565f0,0x2b5765c046d765b0,0x29a965e009606610,0xae2200600ea80004,0xea8002140646710,0x79d51a72a4806500,0x65067a2167100060,0x1ff979d41a78a486,
  0x1ff382f14a26b002,0x66f082f74a20b003,0x674083910400b450,0x6720269867462692,0x675045f5672645f4,0xa12
]),
(#[0x8246ce64d63a58b4df4041ad,0x8246ce64d58b4df4041ad,0x8246ce64d58b5734df4041e6,0x8246ce64d58b4df4041e6],4,[
  0xb4a100600e880004,0xea8002104c16880,0x79951c22a7006570,0x7ad11cd4a78266f0,0x79941c28a7066576,0x7fc15e53b56123d9,0x7fc75e50b56323d3,0x68b07b8168800060,
  0x68b65c3468c05be2,0x68960b7968905be8,0x600b28000b0b73,0x1f776da06ba0a985,0x6b106c106ae06c20,0xea8002c6b506c00,0x7a236ba000600020,0x7b121c45a7186990,
  0x8d274a28b0001ff0,0x79f71cf3a79169e0,0x8c172f70abc34081,0x8dd70420b4606ab0,0x289227b56ca06b90,0x45d243f86db06bb0,0x46b746036e106bc0,0x2b3726806e606bd0,
  0x5c120a006ec06be0
]),
(#[0x8246ce64d58b5734df1e6,0x8246ce64d58b4df1e6,0x8246ce64d58b5734df40421f,0x8246ce58b5734df40421f],4,[
  0xbc1700200ea8002a,0x6f506c3087176da0,0x6ae86b006f406dc0,0x44d900201f646af0,0x6d206f306cb044e9,0x6b206b4021b36e30,0x44a1449100206b30,0x6ee06cf06f206cd0,
  0x6b806b606b7005a4,0x6d406d0029066d30,0x28c36d10449144d9,0x6c9069800ea8003c,0x6db01f206c501c35,0x6e0069c06d5043f8,0x6e6040586d701ce3,0x6eb06a906d802680,
  0x6dd06c406d900410,0x6e206c602b2426c8,0x6e706c7046a44636,0x6ed06c80448543e0,0x6e406cc05bf50a28,0x6e806ce028012916,0x6ef06d6044a144e9,0x6e906de05b680ae6,
  0x6f006df028d32849,0x6f106e505c430a61,0x96800135b500aa3,0x84e488e7a8f40060,0x6b30740884e788e4,0x734071f06b387400,0x72687130731021c3,0x2a2ad372602ad6,
  0x7340bd0300300ea8,0x72607220726889a4,0x72c0741871707228,0x6b206b106b4073f8,0x72c8741071781f57,0x6b286b186b4873f0,0x4479446900301f54,0x7210447144610030,
  0x59473a0724073d0,0x7250715071207140,0x446144697258
]),
(#[0x8246ce64d58b4df40421f,0x8246ce58b4df40421f,0x6ce64d58b5734df404238,0x8246ce64d58b5734df404238],4,[
  0xa73069e00ea80038,0xa73869e87b431c82,0x73281de97b461c85,0x728090042f71abc4,0x71f0006000308e74,0xabc173201de178f4,0x8e77728890072f79,0x92c30450b4707100,
  0x46174683733071a0,0x46144686733871a8,0x7328735073e87200,0x720827a12af62ae6,0x27a97358732073e0,0x73c072f02ae32af3,0xea800405c530a51,0x71901c7271d069d0,
  0x71981c7571d869d8,0x27a1735073e81d99,0x73e01d9172707290,0x7278729827a97358,0x72b00440738070e0,0x2812281571e07160,0x44b2442872d07180,0x28e726f072e871b0,
  0x5c020a30739071c0,0x28e426f872e071b8,0x44b5442072d87188,0x5c050a38739871c8,0x4471447973607230,0x5b780ab473b072a0,0x5b700ab773b872a8,0xb70400400ea8002a,
  0x7778753086647710,0x6b506b7077687650,0x777075381f876b60,0x6b586b7877607658,0x45b900401f846b68,0x7620774075b045c9,0x7120714021d376b0,0x45c145b100407130,
  0x760876002b067618,0x2b03761045b145b9,0xb4e400600a28000b,0x6b8877806b807788,0x771075e071507750,0x5b4
]),
(#[0x6ce64d58b4df404238,0x8246ce64d58b4df404238,0x8246ce64d58b4df4042d32ad,0x8246ce64d58b4df4043222ad],4,[
  0x75906aa00ea8003c,0x75986aa875401ca2,0x772041c975481ca5,0x769070f076305bd8,0x772841c175c01d13,0x75a0752076385bd0,0x7660755028a228a5,0x76a0756045e24458,
  0x7678757046c74693,0x767075782b472730,0x76a875682b442738,0x7668755846c44696,0x76c075d045e54450,0x76e075f028812b16,0x76c875d845c145c9,0xea8002c2b132889,
  0x7ac51cb2a7606ab0,0x7ac21cb5a7686ab8,0x8b145e51b5644229,0x79a41d23a7c17100,0x8b175e50b5634221,0x840475e000600040,0x5c220a4077007580,0x5c250a4877087588,
  0x5bd80b8677207640,0x5c630a7177307680,0x5bd00b8377287648,0x1de800600aa8000d,0x70317df0720165c5,0x77d17cd070577d40,0x1365a479402ba5,0x65b5222400600e80,
  0x704186e665b47231,0x77e18640704786e0,0x6cb1793671f17960,0x75b179106cb77930
]),
(#[0x8246ce64d58b4df4042ad,0x8246ce64d58b4df4042d32bc,0x8246ce64d58b4df4043882bc,0x8246ce64d58b4df4042bc],4,[
  0x65a500600ea80026,0x71f17371006065d5,0x65d465a400607301,0xa7d97926bb3678c0,0x7011702170611d46,0xa7d37920bb3078c3,0x7017702770671d40,0xb4807900b6c078d0,
  0x780177c177f10470,0x2ba479502ba57956,0x408300600aa8000c,0x78547d586bd26bd5,0x78947ce078577d50,0x8aa001367147a80,0x6ce26bb51ff50060,0x89816724783486f1,
  0x7a90788486517847,0x7a606c367a786ba2,0x2375327a407172,0x6ba56ea500600ea8,0x6ba26ea200606bf5,0x7a58bb4878c06bf2,0x782478641d58a7f6,0x6734671400607814,
  0xa7f37a50bb4078c1,0x7817782778671d50,0xb4907a30b6d07a10,0x78b4787478a40480
])],
[(#[0x8246ce64d58b4df4042d32ce,0x8246ce64d58b4df4043d12ce,0x8246ce64d58b4df4042ce,0x8246ce64d58b4df4043222d3],4,[
  0x4e000600aa8000c,0x66447d683b923b95,0x66477d6067847e00,0xe28001368847b90,0x3d723ba523d50060,0x6794983066549865,0x7bf0689466679730,0x7be052b27bc83b82,
  0x233cf77bb05417,0x3b853e4500600ea8,0x3b823e4200603bb5,0x7ba8bb5878d03bb2,0x663466741d68a826,0x7bd0c0237a106624,0x677467a44033ae01,0x7ba0bb5078d36764,
  0x663766771d60a823,0x68a4688400606627,0x91e078f00e88000f,0x88302bd522241de8,0x7e1072017ea065b4,0x7cf06de77d706cc1,0x75d1
]),
(#[0x8246ce64d58b4df4043882d3,0x8246ce64d58b4df4043b92d3,0x8246ce64d58b4df4043d12d3,0x8246ce64d58b55e4df4042d3],4,[
  0x93507a200aa8000e,0x672488551ff54083,0x6c467da86bd27eb0,0x75727d0071b27d80,0x95d078f30ea80008,0x65c77ec51de51de0,0xaa8000e65c27ec0,0x23d504e09be07b80,
  0x3b927ed068949690,0x54277e2052c27db8,0xa3800043d077d90,0x2d222d2568540060
]),
(#[0x8246ce64d58b56f4df4042d3,0x8246ce64d58b5734df4042d3,0x8246ce64d58b5854df4042d3,0x8246ce64d5d558b4df4042d3],4,[
  0xa80278c00ea80004,0xa28000c65046508,0x65346990a7e378c3,0x6b987ef06b907ef8,0x75207d1071607e30,0xa83678d00e28000c,0x52887f2865741e98,0x3c717e403b587f00,
  0x8aa000553917dc0,0x601e0879403542,0x65d4
]),
(#[0x8246ce64d60058b4df4042d3,0x8246ce64d62958b4df4042d3,0x8246ce64d64558b4df4042d3,0x8246ce68a64d58b4df4042d3],4,[
  0x66a400600aac0002,0x7950356208aa0005,0xc680700601e18,0x40e3ae117a100aa8,0x7f1053037f1866f4,0x7dd03bf67dd85306,0x36450ca800063bf3,0x6040937a803642,
  0x6734
]),
(#[0x8246ce69864d58b4df4042d3,0x8246ce6b864d58b4df4042d3,0x8247f56ce64d58b4df4042d3,0x8246ce64d58b4df4042d3],4,[
  0x6036650e8c0004,0xea800087f3067b4,0x6744bf0665f4bb78,0x67e41468b1b97b60,0x6604bb680ea80008,0xb2d37b706607bb60,0xea8001a68341880,0x602f752d150060,
  0xa84678f02f722d12,0xae217a2065d41de8,0xa84378f367344083,0xb4a07b8065d71de0,0x7ee87ee068a404e0,0x2d122d15
]),
(#[0x8618246ce64d58b4df4042d3,0x87b8246ce64d58b4df4042d3,0x8978246ce64d58b4df4042d3,0x89f8246ce64d58b4df4042d3],4,[
  0x375237550aa80006,0x68a4006004f07b90,0x6037650ba80004,0xae800087f4068d4,0x68b4b6e06614bb88,0x68e40118b5d67c20,0x6754c0330fb80008,0xb6117c3068c4b6f0,
  0x68f40273
]),
(#[0x8246ce64d58b55e4042d3,0x8246ce64d58b4df4042da,0x8246ce64d58b4df4042e9,0x8246ce64d58b4df4042f2],4,[
  0x30852d250ea80013,0xb244686468446874,0x795340b3ae311e48,0x2d120510bfa565e7,0x7f4047c37f302d22,0x600ea800210b90,0x9ef87cc023d52375,0xa86679802f7201e5,
  0xae417ab065941e68,0xa8537973670740c3,0xb5607b8065871e50,0x2d457fd068a40d30,0x47d37ff046e87fe0,0x5c927fb02b608000,0x1dc500600ea80026,0x80d0ba747cc01de5,
  0x2f7233c21ae4a5c2,0x65571ef8a8a679c0,0x65274126ae697b00,0x65d72f70abc378f3,0x66b70520b4b08080,0x33c22d7580f080e0,0x49d780b046f88100,0xba081102f377c85,
  0xa0d07cc00fa8001f,0x21e200602f751562,0x1ee8a89679e02222,0x4106ae597b306544,0x4a20b00378f366d4,0x530b4c0817065d7,0x81f02d5281e06814,0x820047a581b02b78,
  0xbc8
]),
(#[0x8246ce64d58b4df4042fe,0x8246ce64d58b4df40432231d,0x8246ce64d58b4df4043d131d,0x8246ce64d58b4df40431d],4,[
  0x1f9500600ea8001f,0x1945a4487cc01ff5,0x1ed8a88679c62f72,0x4a23b0017a206564,0x1ec0a87379b36734,0x540b4d082b06517,0x82e02d65831067c7,0x83000bb0832049c7,
  0x600e80001335a9,0x74318990533805f0,0x87006f8187065332,0x7211848075f16f87,0x6cd784306cd18436,0xca8001375e18410,0x9765534842280060,0x6f91984054927441,
  0x849076416fa79740,0x8456532284603c12,0x243c87844053a7,0x5328556800600ea8,0x8470bcc478d05358,0x7421746121a4a8e0,0x5322556200607451,0x8426bba67a145352,
  0x6f716fb11f06a969,0x8420bba07a136f61,0x6f776fb71f00a963,0x75e176d100606f67,0x76f1
]),
(#[0x8246ce64d58b4df404388322,0x8246ce64d58b4df4043d1322,0x8246ce64d58b4df4ba404322,0x8246ce64d58b4df4d7404322],4,[
  0x94907a240ae80014,0x718187351ff11ff6,0x6c7789f56bb18845,0x6c7289f075518675,0x718687306bb68840,0xe84001475568670,0x422805f09c908400,0x6d61985072a19775,
  0x764196a06e579750,0x533288603c228a00,0x3c97874053b78776,0xa8b078c00e200015,0x71a188b969e169e5,0x6c6787596bc188c2,0x6bc588c675618689,0x6c63875071a588b0,
  0x14857075658680,0x22c4a8d078d00e88,0x98a872f199627101,0x96d26df798a26df1,0x88d03b7588d67681,0x876052a487663b74,0x52a5
]),
(#[0x8246ce64d58b5294df404322,0x8246ce64d58b55e4df404322,0x8246ce64d60058b4df404322,0x8246ce64d64558b4df404322],4,[
  0x225479600ca80013,0xa916730100607341,0xa9006e37a9106e31,0x88e62bf589e676b1,0x88e02bf489e014d5,0xbcd50aac001014d4,0xace0748100607351,0xabd06e97ac306e41,
  0x48228a502c0576c1,0xc14d489208a10,0x607361b2940aac,0xb0706e81b07674f1,0x483876e1b0106e87,0x98c10ea000144832,0x2116a9797a1471c1,0x97a96be199596ab1,
  0x8946758196c96c87,0x893052968a205313,0x3c0387803b66
]),
(#[0x8246ce68d64d58b4df404322,0x8246ce69864d58b4df404322,0x8246ce6a464d58b4df404322,0x8246ce6b864d58b4df404322],4,[
  0x72c1a9c90e80000c,0x6da120267a944e92,0x6dc7a9a96bf10060,0xe8c000a7651a999,0x6db1bbe672d1b085,0x6e77b2806fd10060,0xc8a000d7661b025,0x6e11bbc67331bce4,
  0x74d11895b1c983e0,0x76a1b0396e27b0a9,0xac440ea0000b8a36,0x6e61bbb64eb272e7,0x6dd7ac6970970060,0x7677abe4
]),
(#[0x8248106ce64d58b4df404322,0x8246ce64d58b4df404322,0x8698246ce64d58b4df404322,0x87b8246ce64d58b4df404322],4,[
  0x71e1ad110e82000c,0x6ca7bbf06ca1bbf6,0x70d11470b1d483f0,0xea8002e75a1ac01,0x78f04a2848080060,0x2224a8f089a0bd04,0x60730172317371,0xbc167a244a224802,
  0x6ea11ff6a9898716,0xbc107a236bf16ce1,0x6ea71ff0a9838710,0xb70084006bf76ce7,0x76d105f0b4e08660,0x2bd588e676f175f1,0x4802480888768870,0xe80000d2bd488e0,
  0x4f5273a1bd144f58,0x6ee7bc206ee1bc26,0x60771106008410,0x4f680e8c000c76f1,0x6ef1bc5673b1bd25,0x7721b7106f17bc30,0x8a8077910060
]),
(#[0x88b8246ce64d58b4df404322,0x89f8246ce64d58b4df404322,0x8696ce64d58b4df404322,0x82476a64d58b4df404322],4,[
  0x73c1bd440c8a000e,0x6f07bc406f01bc46,0xb5e084c07731b720,0x8a408a4677b10134,0x7391bd340f90000e,0x6ed7bc606ec1bc76,0xb5f984d07701b740,0x62e7855077a10126,
  0x4f8800700ea8002c,0xbd6479104a784818,0x73d12244a90089b0,0x4f82007073117241,0xbc967a444a724812,0x6f212016a9998726,0xbc907a456c016cf1,0x6f272010a9938720,
  0x76d100706c076cf7,0x2be588f6771175f1,0x4812481888868880,0xea8002b2be488f0,0x4d1848584fd80090,0xa91089c0c3447930,0x740173f174112294,0x7a794c3248420090,
  0x2046a9a98790c280,0x906c216f416f51,0x84306da76ce76ea7,0x620bc208720bc90,0x8916778177617771,0x485888a688902c65,0x2c4489004842
]),
(#[0x8246ce64d6004df404322,0x8246ce64d6294df404322,0x8246ce64d58b529404322,0x8246ce64d58b4df404329],4,[
  0x4ba848380ea8001b,0x74e17511725189d0,0xae9588a0c2b87501,0x6d4788906d0120c6,0x640c1988880c1c8,0x48022c258a507601,0x89200bd08a804832,0x48280e8c00295ab5,
  0x73e189e079504b68,0x7497747773217261,0x20b6aea58910c2a8,0xa9b38900c3686d11,0x88f0bff86d372060,0x8a9076110650bfb8,0x34322c358a608a10,0x580214f58a768920,
  0x472485702c042bd4,0xfa88a4047008a30,0x507800a40ea8002a,0x7231737100a45098,0x5092507200a47341,0xa9c989c6c3457a64,0x6c116d216f312096,0xa9c389c0c3447a65,
  0x6c176d276f372090,0xbd1489b0bd648480,0x7751762177410670,0x89d689d014e589e6,0x14e489e050725078,0x41e800600ea80026,0x22a5a92079704228,0x3289f5686107117,
  0x20e6a9e97ab94a22,0x20d0a9d37aa36ad1,0xb5608b2084006ac7,0x76f1763176d10d30,0x48688b402c758b30,0x2b808b6047e38b50,0x5d125d028b208b00
]),
(#[0x8246ce64d58b4df404336,0x8246ce64d58b4df404344,0x8246ce64d58b4df40435b,0x8246ce64d58b4df35b],4,[
  0x407800600ea8002a,0x8c30bd7579b04081,0x6a476a6722f5a930,0x1940a4f686106a57,0x2166aa097b094a22,0xabc38c207a2369b7,0x6bf76d876ea72f70,0x6ff70680b4f08be0,
  0x48888c502cd58c40,0x8c207c7549a78525,0xbe08c602f0735c7,0xa17086100fa80026,0xa94079e04a2816f2,0x1fc70060707122e4,0x2146a9f97af91ff7,0xb0048d307a2369a1,
  0x6bf76d576ea74a29,0x70b10690b5008ce0,0x2cc48d7048728d60,0x49914e318d308514,0x34938d400bf68d80,0x6000500ea80038,0x8ea078f01de81dd8,0x727173712f75abc0,
  0x1565a22486107301,0x3fe6aa247b344a22,0x8e80bca07af56a81,0x6a176a372180aa13,0x6b0b5108e306a07,0x8ea090a07c4074b7,0x2eb234b22c858ed0,0x492248988f1084e0,
  0x498747f38f6084f5,0x2ef72b908fc07c55,0x5da20c0090308e60,0xea000422ca48e90,0x2c858ed090a078e0,0x8ef084e072817291,0x8f507b2449221505,0x90807ae56a713fd6,
  0x69f76a2721708fb0,0x74a706a090208e20,0x2e188f2090907ca6,0x8f7085b92c942cb4,0x8fd0858347444796,0x90408ec047354710,0x8f807c645c850cb8,0x8fe085042ec12df6,
  0x90508ee049414919,0x8ff07cb15d480c14,0x90608f302e032ea9,0x90708f905ce60cf9,0x5c700ca3
]),
(#[0x8246ce64d62958b4df40437e,0x8246ce64d58b4df40437e,0x8246ce6a464d58b4df40439b,0x8246ce64d58b4df40439b],4,[
  0x3562bcd408aa000a,0x581200601e1888e0,0x1515923048b89240,0x151500600ea80020,0x91f0bd047cc01565,0x2f7235122224a8f0,0x4a221de8a8468610,0x64974153aec183f1,
  0x64872190aa437b63,0x64a706c0b5209190,0x35122da592109200,0xc8e000748a89220,0x592200603662bbe5,0x2418f593b093d0,0x194518f500600eb8,0xa9889370bc157cc0,
  0x83e02f7236121ff5,0x861164c74148aeb0,0x7b734a274083ae21,0x930064b72300aa73,0x938064d706d0b530,0x93a036122d959390,0x93602ce093c048c3,0x35e9
])],
[(#[0x8246ce6b864d58b4df4043a9,0x8246ce64d58b4df4043a9,0x8247d26ce64d58b4df4043c7,0x8246ce64d58b4df4043c7],4,[
  0x6922ac840ea80010,0x4eb7bbb64eb2bbb1,0x6927ac895a020060,0x952095256952abf4,0xea8003b16d39510,0x7b6016f316d30060,0x2315aa5094b5bd85,0x8610690269126932,
  0x1ff1a98494c5bc11,0xbc1686114a224e62,0x4e671ff6a98994c0,0x94b0bd807b654a27,0x691769372310aa55,0x94a0b76094506907,0x6942696206e0b540,0x94d52cf594f06972,
  0x94d04e6248d89500,0x94f54e6748d39505,0x94e55db294802cf0,0x434e994e034e4,0x95f05ac200600e0e,0x600ea8001b1ad4,0xa8487cc01ae41ad4,0xae8683e62f721de5,
  0xae8183e164e24138,0xa8437cc364e74133,0xb55095a02f771de0,0x2d8595e064f206f0,0x2d8095e5
]),
(#[0x8246ce64d58b4df4d74043d1,0x8246ce64d58b5564df4043d1,0x8246ce64d58b55e4df4043d1,0x8246ce64d58b5854df4043d1],4,[
  0xaa807b800ea00014,0x3ba2997823d223d5,0x544798b852e297b8,0x3ba599703d2798e2,0x544498b03d2498e5,0x638000c52e597b0,0x3dc223f57bf01060,0x54e2ab183bb20060,
  0x3e27ab385547ab28,0xbde510700a38000b,0xac783f3200603dd2,0xac505557acf054f2,0x97d40ca800143e37,0x4228aed084003c42,0x97c6534299864222,0x99803cb798d653d7,
  0x98d03c4897d55348,0x53d197c03cb1
]),
(#[0x8246ce64d5fc58b4df4043d1,0x8246ce64d60058b4df4043d1,0x8246ce64d62958b4df4043d1,0x8246ce6a464d58b4df4043d1],4,[
  0xb264112004a8000d,0x5502425884603de2,0x5527af6653520060,0xc5e423e07af76,0x3df2b2a51130062c,0x565200605512c098,0x3e17b0905537b0c6,0xbe350ca8000c9990,
  0x91905382bf183c62,0xaca658a21485b216,0xc3d67ad265487,0xb2b83cd2be150eb0,0x93005477c0b353f2,0xb0e959a218a5b328,0x3d57
]),
(#[0x8246ce6b864d58b4df4043d1,0x8247d26ce64d58b4df4043d1,0x8246ce64d58b4df4043d1,0x87b8246ce64d58b4df4043d1],4,[
  0x3ce2acb40da8000e,0x5407bf265402bf21,0x5a621693b3049450,0x59f294803ce7acb9,0x3d42bdf50e38000c,0x5467b0b35462b0b8,0xb22395a03d47bdf0,0xea8002a5b121aa4,
  0x7b800d300c200060,0x23d5ab089785be55,0x84003bb23d723e42,0x4228af469875c0e8,0x8401535254925562,0x4223af419870c0e3,0x7b83535754975567,0x23d0ab039780be50,
  0x603bb73d773e47,0x99a096b05e525dc2,0xb28000c5dc20c20,0x55b2c1083e92be65,0x3e97be6055b7c103,0x5dd20c3064420060
]),
(#[0x88b8246ce64d58b4df4043d1,0x8978246ce64d58b4df4043d1,0x87b6ce64d58b4df4043d1,0x82479c64d58b4df4043d1],4,[
  0x3e52bea50caa000a,0x55a7c1135572c0f8,0x63f200603e87be70,0x3e62be950ca4000c,0x5597c1235582c138,0x605f023e77be80,0xea8001999b06402,0x3d8297950d800c30,
  0x4248af569885c148,0xaf519880c14354a2,0x3d87979054a74243,0x9990645264126432,0x5dc248e3999548e8,0xb00ea800275dd2,0x7bb00e200c4011a0,0x2465ab389910c394,
  0x84403bc23ea23eb2,0x4298af7698f0c350,0x8495536255c255d2,0x42d3b2699890c290,0xb0560756175627,0xb03dc73d773e47,0x99c0979060726062,0x60620c40
]),
(#[0x8246ce69658b4df4043d1,0x87b8246ce64d58b4df3d1,0x8246ce64d58b4df4043d8,0x8246ce64d58b4df4043dd],4,[
  0x11e000c30ea80028,0xc3557be00eb00c50,0x3ed22435ab2898f5,0xc2c384563bd23ec2,0x55f24278af669900,0x556700c3537255e2,0xc2907bc355075497,0x3ef72410ab139890,
  0x617200c33be73ee7,0x99d0988061826162,0xea8001f61620c50,0x2485bdd299c5c327,0xc08299d5c3a73d92,0x99d0c3a254b242b8,0xc32254b742b3c087,0x3d972480bdd799c0,
  0x642264625f925dd2,0x99b55d6899b06472,0x2a0c300c205d63,0x4e304d500600ea8,0xab689a60beb57c00,0x39523962397224b5,0x51e242f8af9684a0,0x51b74303afa184b1,
  0x2f70abc39a507b83,0x96603bb73da73e47,0x9a705e5201e0b3d0,0x854548f89a802dc5,0x36c79a507c9549f7,0x240c609a902f47,0x5f105c500600ea8,0x394224a5ab587c10,
  0x51d242e8af8684a6,0x4a23b0019af08401,0x7c03535754c75567,0x966039372490ab43,0x9b105e520323b3f3,0x4ef79af085352db5,0x9b000c709b2049e7,0x3699
]),
(#[0x8246ce64d58b4df4043ee,0x88b8246ce64d58b4df4043ee,0x8246ce64d58b4df4043f4,0x8978246ce64d58b4df4043f4],4,[
  0x19500600eb80020,0x9bf0be557cc001e5,0x2f7236d223d5ab08,0x51a24318afc684c0,0x51574323afe184d1,0x38a724c0ab837c23,0x5e5204e0b4a09660,0x36d22de59c109c00,
  0x8aa00070c809c20,0x625200603762bea5,0x3701959c309c40,0x32802f800600eec,0xab909d10bee57c20,0x38f23902391224e5,0xaf469ce0c0e88610,0x84d54a224f024228,
  0x4333aff59cd0c153,0x7c33516751775187,0x24d0abb39cc0bec0,0x966038b738c738d7,0x5f0b4e09ca0b700,0x2dd59d205e525de2,0x4f0249089d309cf0,0x9d409cb04a078555,
  0x36a49d005de20c90,0x3922bef50ea40010,0x5197c1634f62c138,0x5f02b71638e7bed0,0x9d609d7062f20060,0x2f89d50
]),
(#[0x8246ce64d58b4df40f404,0x8246ce64d58b4df412404,0x8246ce64d58b4df42b404,0x8246ce64d58b4df434404],4,[
  0x1e200600ea80025,0x87b62ff27e580202,0xb7e24d53b7d24a92,0x7fc80f20b7f23340,0x8ad623d22f75abc0,0x8ae143025128b0f0,0x7f8342e75133b101,0x966024973870ad33,
  0x9f005e521310b600,0x214e269f103478,0x362032200600ae8,0x3350b8024aa287a6,0xad307fa80f30b812,0xb0008b1624b23895,0xb1058af142224a28,0xad437f9342f75143,
  0xb620966024a73880,0x35869f705e5213b0,0xea800275d789f60,0x7e98157215620060,0xb8524ab288063002,0xb8723360b8624dd3,0x2f75abc081c00f40,0x56b8b1108cb02222,
  0x56f3b1718e012167,0x5810b2337cc31ed7,0x1210b570a0a02f77,0x85c33488a0e03f67,0x230fd8a0f047b5,0x170216f200600ea8,0x3370b8924ac287f6,0xad5081500f50b8a2,
  0xb0008d2022f24005,0xb1758e111ff74a28,0xb3337cc31ef75703,0xb580a1402f775920,0x4e41a1803fb71220,0x34a3a19010a6a1a0
]),
(#[0x8246ce64d58b4df43f404,0x8246ce64d58b4df444404,0x8246ce64d58b4df44a404,0x8246ce64d58b4df45a404],4,[
  0x156900600ed8002a,0x85653415b8c215a9,0xb8d24b1749338811,0x81600f60b8e23380,0x8cd022e23ff5ad60,0x90013fe756c8b120,0x4933b0018e718ef1,0xb2317cc31de74a23,
  0xb590a1f02f775ac0,0x3591a24040171230,0x10b1a25034c3a230,0xa35096600fa80024,0x5e02a2b018120d30,0x22d24015ad908170,0x213756d8b1508ce0,0x1eb75713b1918e31,
  0x5e50b563a2e07b83,0x603bb73db73e47,0x5cf5a2c023d723c7,0xa2e096435d88a2d0,0xea800250fe30d03,0xb8f2183218120060,0xb9124dc8b9023425,0x99203390b9224de3,
  0x4025ada081905f22,0x56e8b1608d0022a2,0x5733b1a18e5120e7,0x6250b6037cc31e67,0xd30b560a2a02f77,0xa3705d98a36023d7,0x600ea800250ff3,0x30127e7819521942,
  0x4d73b9624ad287d6,0xf70b98233a0b972,0x1ff22f75abc082f8,0x41275668b1168bb6,0x4a275a03b3308611,0x1ec73f40ad538063,0x56971240b5a0a410,0x35b1a4500fc8a460
]),
(#[0x8246ce64d58b4df465404,0x8246ce64d58b4df473404,0x8246ce64d58b4df478404,0x8246ce64d58b4df47d404],4,[
  0x194600600ebc0023,0xb9b24ae287c61986,0xb9d233b0b9c24d83,0x3fa5adb082a80f80,0x4a28b0008c162182,0x5926b33486114082,0x3f50ad6380734a27,0x1250b5b0a4c01ee7,
  0xa51035d1a50056d7,0x600ea8002e1096,0x7e881af21ae20082,0x87e6302233f5ba02,0x88214af24da8ba22,0x7e634b074d63ba42,0x9930303733d0ba52,0x82885f320f90bad2,
  0x8bc621423f85adb8,0x861141025678b126,0x80c34a275813b231,0xa5901de72f70abc3,0xa5d057171260b5c0,0x96600ea800220fb3,0xa6201bc20d30a690,0x3fb5add882b85e12,
  0x5698b1468be62122,0xb561a640840140f2,0x535754d755675e53,0x1ea73f60ad838083,0xa630422742170060,0xd21a64096515cd5,0x600ea8002310c1,0x3405baf21bd21bc2,
  0x4d93bb124db8bb02,0x5f42994033e0bb22,0x20d23fc5ade082d8,0x40c256a8b1668c06,0x4a2762f3b6218611,0x1e573f70ada380a3,0x42270d30b560a610,0x10d1a6a0
]),
(#[0x8246ce64d58b51c4df404,0x8246ce64d58b5294df404,0x8246ce64d58b5334df404,0x8246ce64d58b55e54d4df404],4,[
  0x30427ec80ea80023,0x88361e021de20060,0xbb724e53bb624b22,0x95d21000bb8234d0,0xb2452f751ae1abc0,0x4a28b00091e63548,0x58b6b2d092e91564,0x5740b1b391231a87,
  0x1280b5d0a8101a77,0x7ea00ea8002c1c27,0x91e035323065bcd5,0x602f721565abc0,0x7ea62254222400a4,0x88b930643538bcd4,0x88b34b444df6bce4,0x99624b454df0bce5,
  0x91e65f641022bd44,0x913915642f78abc2,0x91331cf45756b1c9,0xa8c01cf55750b1c3,0x321d241290b5e0,0x3635bbb27eb80e88,0x1ff2009200603052,0x4e08bbc288c62022,
  0x4e83bbe288414b32,0x34f0bbf27ef34b87,0x1010bc7299503097,0x1942abc093585f52,0xae913508aea12f75,0x5798b1c091764e96,0x4a23b00194911c87,0x5770b1d1915316f4,
  0x12b0b5f0a9501c47,0x103601a9b01cb7,0xbda21070bde20aa8,0x60bda51078bde5,0xad001674ac981310,0xaaa01677ac9017a4,0x1804
]),
(#[0x8246ce64d58b54d4df404,0x8246ce64d58b5524df404,0x8246ce64d60058b55e4df404,0x8246ce64d62958b55e4df404],4,[
  0xbe5296600fa80031,0x10300d30bd92ab00,0x1030bdb2aa9023d2,0xab08be5596625e22,0x23d510380d32bd95,0x5e251038bdb5aa98,0xb1f6aab8c1f89196,0x16541664168457b8,
  0xb310aac0c2339451,0x1784179417b459b3,0xb1f3aab0c1f09193,0x16571667168757b0,0x2e181418040060,0x36f5bde27ed80ea8,0x23d200b200603072,0x4e18bdf288d623f2,
  0x4ea3be1289314b52,0x3550be327f034bd7,0x1050bea2997030c7,0x1e2abc09be85f72,0x91c61068bdd52f75,0x9461163457e8b220,0x91a3176759c3b320,0xaa80160757c0b213,
  0xa18140d30b560,0x95e84b628a500a3c,0xa840583892265ad5,0xb15641ae1b230,0x92108a6035720aac,0x5828921635785822,0x15641565b230a8f0
]),
(#[0x8246ce64d63858b55e4df404,0x8246ce69864d58b55e4df404,0x8246ce6ac64d58b55e4df404,0x8246ce6b864d58b55e4df404],4,[
  0x58228a700ba80007,0x60584892365ad5,0x7f3007a8000b1564,0x593593984ed33675,0xb330a9805a239501,0xa78000616f41942,0x5a33951159355932,0x6a8001016f40060,
  0x5a1294f0c3724ec2,0x15d8bf554ec6c301,0x5a1694f915d4bf51,0x17c417c8b340aa30
]),
(#[0x8247f56ce64d58b55e4df404,0x8246ce64d58b55e4df404,0x87b8246ce64d58b55e4df404,0x8938246ce64d58b55e4df404],4,[
  0x93c5c2d20b32000a,0x596493c2c2d55967,0x17d41a90b343aa60,0x7ee87ee00ea8002a,0x2f72006030823085,0xbf324b6288e63082,0xbfc23560bf424eb3,0x30852f7500601070,
  0x4eb6bf353568bf44,0x1078bfc54b6588e3,0x15645818b23091e6,0x16f45a03b3309491,0x15675810b23391e3,0x18141310b600aa80,0x37c57f400b28000b,0xaa9062759c181080,
  0x1e2b600ab001320,0x62720b3800081814,0x601330aaa06275,0x63939e011814
]),
(#[0x8978246ce64d58b55e4df404,0x89f8246ce64d58b55e4df404,0x8246ce64d5db58b4df404,0x8246ce64d6005f158b4df404],4,[
  0xc0024fb20aa8000d,0xbfe5c31163029d20,0xab7015e4c2080258,0x10186403b8b630,0xbfd2c012c3860ea8,0xbfd5c015c38303a3,0xb7811744c24303a6,0x3d3b640aba01824,
  0xbf020ba800251874,0x604b72885635f5,0x4b77885140924082,0x10e0c03235f0bf07,0x58c51c62b1b092f8,0x4a281946b0009354,0x36413646ae35ae30,0x19414a23b0019359,
  0x1c6758c0b1b592f3,0x1cd21370b610adf0,0x1130c09204ac0010,0xc0981b61b2c4c052,0x13b00060c0581136,0x1a57b0d01a51b0d6,0x1bb1aef0
]),
(#[0x8246ce64d5f158b4df404,0x8246ce64d5f658b4df404,0x8246ce64d63860058b4df404,0x8246ce69864d60058b4df404],4,[
  0xc0e296600eac0031,0x10f00d30c042af40,0x10f0c062aee04222,0xb200c25495a25e32,0x1b511b411b71b254,0xaf46c0e896645a84,0x422810f60d34c048,0x5e3810f6c068aee6,
  0xb2f9af06c2169309,0x1a311a411a6158d6,0xb2f3af00c2109303,0x1a371a471a6758d0,0x301bc11bb10060,0x36b5bf127f280ea8,0x4f28c092886630a2,0x422200c200604b92,
  0x4ee3c0b289414252,0x3650bf277f134bc7,0x1110c132998030b7,0x1b27b21095b85f82,0x322b0009c965a95,0x1126c088af504a28,0x5906b32993395e48,0x58e0b30393131a11,
  0xd30b560aed019e7,0x4bb209a800081bc1,0x4bb85ae495f25832,0x91ae100605838,0x594193a4c2e30adc,0xb334ae20594693a9,0x19411946
])],
[(#[0x8246ce6a464d60058b4df404,0x8246ce6bc64d60058b4df404,0x8246ce64d60058b4df404,0x87b8246ce64d60058b4df404],4,[
  0xb340ae7008fe0004,0x72c00061b811b85,0x595693b959415a22,0xaac002219410060,0x4ba24ba888768870,0xbf374ba24a220060,0x95d21130c1a23660,0x605ac41ae1b230,
  0x3666bf314ba84a28,0xb33493591136c1a8,0xb333935319415926,0xb620aed019475920,0xaa8000d1bc113b0,0x114099904fc88a80,0xaee063189d36c1d8,0x322b620af4013c0,
  0x1bc1
]),
(#[0x88b8246ce64d60058b4df404,0x89b8246ce64d60058b4df404,0x89f8246ce64d60058b4df404,0x8246ce64d63858b4df404],4,[
  0x1b01c26408ae0006,0x1c1103e4b630afb0,0x6318631208ec0006,0x1bc1006013d0aef0,0xc2f3c1e209e8000a,0x19c1c2260266c1b8,0x1c0103c6b644afd0,0x892689200ae80023,
  0x581200604bb24bb8,0xc2023680bf575842,0x5ae45ac400601150,0x581800601182c264,0xc2083686bf515848,0x5a76b34095991156,0x5a70b34395931421,0x1400b630b1e01427,
  0x1431
]),
(#[0x8246ce6ac64d58b4df404,0x8318246ce64d58b4df404,0x8348246ce64d58b4df404,0x8618246ce64d58b4df404],4,[
  0x592200600eb8001b,0x601160c2225952,0x1168c22559555925,0x5b281444b3409636,0xc2435a335a030060,0x5b20b34196331171,0x1410b640b2e01447,0xbf820eaa00251454,
  0xbf604f38c1823715,0x9a400d4096703737,0x9ad25e5204e3b560,0xb67061f406b8b5c2,0x697b5b69ac65ea8,0x9a395e96b68061e8,0xb69061c60537b599,0xd33b60396635e60,
  0x1f001e000606250,0x3727bf700ea80023,0x61a20525b5709a10,0x4f45c1703708bf94,0xb5629ae20d529682,0xb5a69ab65e5405f3,0x5e86b6a061d80684,0x61b60541b5899a29,
  0xb62396635e70b6b0,0x320006062f00d33,0xbfa50ea800250330,0x969037523755bfa2,0x1e5b5609be00d60,0x9be80d6896985e52,0xb6e05e5401e2b562,0x3f4b5d69b965eb8,
  0x9c815ee3b6f06208,0xb6e862d30404b611,0x3f7b5d39b935eb0,0x4f004e000606200
]),
(#[0x8698246ce64d58b4df404,0x87b8246ce64d58b4df404,0x88b87b8246ce64d58b4df404,0x89387b8246ce64d58b4df404],4,[
  0x3745bfb20ea80034,0x4f524f58c192c198,0x5ef20d70b71096a0,0x5e520328b5609c90,0xb72096d23744bfb8,0xb5e09bc25ed40da2,0xb71696a662340451,0xb5649c965ef80d76,
  0xb74096c95e510322,0xb5f99ba95ec60d99,0xb74696c362160421,0xb5f39ba35ec00d93,0x70006062100427,0xea80026060005f0,0x4f68c1a23765bfc2,0x3760bfc74f63c1a7,
  0x5f920d8099a096b0,0x9be85f925e520060,0xb770625501e2b600,0x322b6209c965f08,0x9c915f03b77162f8,0x9be362f30327b621,0x60625001e7b603,0xb3800090d800d30,
  0x9c2862829c20c334,0x1e5b600b4a06285,0x62820ba8000801e2,0x63c39e2162959c38,0x1e200601320
]),
(#[0x89787b8246ce64d58b4df404,0x89b87b8246ce64d58b4df404,0x8938246ce64d58b4df404,0x89b8246ce64d58b4df404],4,[
  0x99b0c3b10aa8000d,0x99b663229d405fa2,0xb4e063289d465fa8,0x603220328b620,0x63389d5663220b2c,0x230322006013c0,0xbfe74f73c1b70ea8,0x6292625200603770,
  0x4f76c1b43778bfe4,0x9dd6629562550060,0xb781637800d4b630,0x9e319df19e115f13,0x63a363b300e4b640,0xd7b6339dd363d3,0x1330131000606370,0x3780bfd70eac0019,
  0x9e42633262f20060,0xbfd163e40101b630,0x633862f800603786,0x638600f1b6449de9,0x638000f7b6439de3,0x13d013b00060
]),
(#[0x8696ce64d58b4df404,0x89787b6ce64d58b4df404,0x82472464d58b4df404,0x82476a64d58b4df404],4,[
  0xbff27cf00ea80044,0x2fd22fb53795abd0,0xb010c1c2c1c88660,0x4a724f824a784f88,0x4a874a63b0258675,0x2fe72fa0abe57d05,0x5ef20348b7109ca0,0x2fd8abd6bff87cf6,
  0xb03986892fb43794,0xb03386834a544a46,0xb7309bd24a554a40,0xabe47d0462440461,0xb02486742fe12fa6,0xb7169ca64a814a69,0xac017d115ef80342,0xb7509bb92fc32fc9,
  0xb7569bb362260431,0xaa8002662200437,0xc1d8c3c137b5c002,0xc1e74fa24fa8c1d2,0x5f0237a0c0174f93,0x3589d609cb05fa2,0xc01137b4c0086342,0x9cb64f99c1e137a6,
  0x5f08634803529d66,0xb7846266b7805fa8,0xb716b710b7006260,0xae8003e03520358,0x30f232c5ac107d20,0x4bf24cc8b05086b0,0x50675053b2708971,0x3f972150ba108295,
  0x5fe20de0ba909700,0x31b431a8acd27de2,0x4cd44c06b06986d9,0x56854110ba308bd8,0x60c40e82baa09812,0x32a13106ac297d39,0x58514b09ba608824,0x60b80e96bab09826,
  0x33d31df9ba5080d1,0x1199bac0c2769729,0xbae0b9e05ff60df9,0xea8004257291273,0x3835ac30c2a27d70,0xc2b28710313232e5,0x4c324d184fd8b070,0x50c75083b28089f5,
  0x36371960bbb09375,0x60220e00bc309750,0x31f8ace6c3687e16,0xb0a9875931c437d4,0xbbd091884ce44c16,0xbc4098a257a51c99,0xac697da960d40ec2,0xbbe094c633013116,
  0xbc5098564e811729,0xbc00916161180ea6,0xbc6097a957831c59,0xbc80bb9060060e39,0x1cc912c3
]),
(#[0x82478164d58b4df404,0x82479c64d58b4df404,0x8247f57ac64d58b4df404,0x8248107ac64d58b4df404],4,[
  0xac407d800ea8003c,0xb0808730315232d5,0xb29089a14c524d08,0xbcd091f550975093,0xbd20977035371580,0xad127e3260420e10,0xb089873931e431e8,0xbcf091484d044c56,
  0xbd3098c257651d00,0xac497d8961040ee2,0xbcf9914432d13156,0xbd3998c657611d09,0xbcd991f161080ee6,0xbd29977935331589,0xbd50bcb060460e19,0xea8003e1d3012a1,
  0x317232f5ac507d90,0x4c824d28b0908740,0x510750a3b2a08a05,0x36f70210bde09bf5,0x11a0be60c3229780,0xad267e4660720e20,0xb0e9878932243218,0xbe0091d84d344c76,
  0xbe7098e257f51642,0xacb97dd961440f02,0xbe20947433113166,0xbe8098d659d11779,0xbe4091b161280ef6,0xbe9097d957d31619,0xbea0bd9060560e69,0xea8002518491053,
  0x4ff8c2e23855c2d2,0x3677366750e78a31,0x5987197093d59385,0x37e4c37011b0c2f2,0x952694d619989362,0x4ed14eb15a481739,0x5af6bf5011f6c388,0x1970bbe0bbb0bc10,
  0xbfd01365c1b91739,0xc3020e88002e13f4,0x8a914fe8c2d93845,0x50b750b38a118a15,0x9245920535773567,0x11c0c31258871590,0x5865bf594fe4c2d0,0x3841c300171094e2,
  0x5861bf50171994e6,0x5883159992419201,0x11c9c31635733563,0x1590bcd9bcd0bd00,0xbfe01355bfe91599,0x1351
]),
(#[0x8a38247ac64d58b4df404,0x8247cb64d58b4df404,0x8a38247d264d58b4df404],3,[
  0x3865c3190ea80029,0x51178a415008c2f9,0x11d0c33237c73767,0x62c702209c459c05,0x6154c0005875c200,0x5a58c22003709d08,0x6351bfd06138c010,0x62a3bfe05893c260,
  0x18591345bdb0bda0,0x220bea0bde0be50,0x40108310731859,0x3335ac707db00ea8,0x4cf8b0b087603122,0x50d3b2b08a214c22,0x1b39c0a095c550f7,0xe40c0f097b05aa7,
  0x31d8acf27e226012,0x4c46b0c987793234,0x380c0909ce84d44,0xc3a4c14098724f25,0x61740eb211e2c100,0x3146aca97dc96184,0x1a24c0c093463321,0xed6c11098b65918,
  0x19f9c0d0932160e8,0xe59c12097c958f3,0x1113c130c0406036,0xc2000e2800221be9,0x4f6537f8c3895b02,0xc3b4c1d0c3c44fc5,0x9d789cf861941202,0x5978c24063650390,
  0x5993c22960f8c1e0,0xc060c05062b3c1b0,0xc090c0e01bf913e8,0x11331bf90390c130,0x1143
])]
])

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def level8 : Table := (5,[
[(#[0x8246ce64d58b4df404022,0x8246ce64d58b4df4040a8],2,[
  0x900ea80071,0x15002e018e002f0,0xd5035019c80130,0x1800340196200b5,0x11803a019d60160,0x1810390197400f8,0x11303a519d10165,0x1530395197900f3,
  0xd0035519c30135,0x900345196700b0,0x4101cd004400000,0x1c50360045002c0,0x46002d0027001b5,0x2800215022503b0,0x22003b5046502d5,0x45502c502850210,
  0x27501b001c00365,0x410044002e002f0,0x30002a002b00290,0x31001f5025503c0,0x32001e5023003d0,0x33001d501d003f0,0x370020501900420,0x3150245024003e0,
  0x380023501e003d5,0x305026501a00430,0x385025001f003c5,0x335026001a10435,0x75020001930425,0x8d0001000900ea8,0x5f0062008c01533,0x9501a520b301d64,
  0x93017b8059905b4,0x6300660092017a8,0x550058009b01a46,0x670069009901797,0x4b004e00a101a09,0x10009009f015b7,0x6d00a701b530b20,0xd00ac01c9006a0,
  0x8800a601a1700c0,0x7d007e009600b40,0x9c00b5008900752,0x8b0082007700780,0x84007200a2008a0,0xb2008c008d00830,0x850086708600a70,0x1c00ad00b6008e0,
  0x9d008f0087001b0,0xa30090007a40790,0xa80091007f00730,0xae00940080006e0,0xa40097008100252,0xa90098007a00740,0xaf009a007b006f0,0xaa009e007c00246,
  0xb000a0007500700,0xb100a50076001f9,0x7100273
]),
(#[0x8246ce64d58b4df4040ea,0x8246ce64d58b4df40413a],2,[
  0x60006200ea8006f,0x4c204e20d5019e0,0x2000900d3015a5,0xbd00d8016d30d90,0x5880e001a360bb0,0x6690de017840568,0x5100e6019f90649,0x900e4015c104f0,
  0xed01c230f800020,0xf101ca00be00c10,0xeb01a6701000110,0x72208050db00cf0,0xc420c700e100d00,0xcd00c400e700d10,0x6e00ec00f700d20,0xf200d4008370847,
  0xf900d600ce001d0,0x7b4077807880e20,0xc840c500e800d70,0xed00f800d800d90,0xda00ca00cb50cb0,0x21202220f300fa0,0x7360e900dc00cc0,0xc200ee00dd007f1,
  0x2360f400df00c80,0x6f90ef00e300c90,0x1e90f500e500823,0x2830f600ea00c60,0x6d00ea8006d0c30,0x54211001a2006b0,0xc1010e015950529,0x5e411501a720bf0,
  0xc191130177805c9,0x5e011591a760bf9,0x6d91139177405c0,0x54011091a2906b9,0x9010e915910520,0x12101cd312300030,0x18e311a000300090,0x815116010a011b0,
  0xc98117010b00762,0xce3119010c00c62,0x71011c010d00ce7,0x20011f010f00877,0x7c8118011101072,0xc66117910b907c4,0xc3011d011200c94,0x1200122011400cc5,
  0x10a9109410840262,0x1129081107661169,0x11490cc10c3911d9,0x1080026612091229,0x71911c910d91090,0x20911f910f90873,0x123011b011a01070,0x2a302b302931210
]),
(#[0x8246ce64d58b4df4042d3,0x8246ce64d58b4df404322],2,[
  0x4000900ea80069,0x9008c50ab508d5,0x8c20ab208d20040,0x14b01a8613a013c0,0x1284129406180628,0x14f01ba113d013f0,0x12a412b40bc30bd3,0x14b81a8313a813c3,
  0x1287129706100620,0x15401cb014001420,0x12c412d401400150,0x8d5147015881580,0x143008c208d208c5,0x14400d220cf814c0,0x14500e370d631500,0x146009e7088014d8,
  0x145210d202c01550,0x144809e4088814d0,0x14380e340d661508,0x14680d250cf014c8,0x148010d502c81558,0x1490097108f61510,0x14a00dc10dc91520,0x148110a803061560,
  0x14e008f309791518,0x14a8111303711570,0x7d10a003031568,0xd98005000900ea8,0x13b013c00d880f08,0x16401a9017601d84,0x1331135106840694,0x50009013211341,
  0x13f40d820f020d92,0x1aa917361d7613e4,0x1311065606661680,0x13f312e112f11301,0x1aa317301d7013e5,0x1317065006601686,0x15f012e712f71307,0x1cc017201d4015d0,
  0x13810170018016e0,0x1430137113911361,0x8a508b516501756,0x1660174617400912,0xd820d920d880d98,0xdd70d7316901600,0x987089016b61445,0x112202d016f01610,
  0x918165617501436,0x16a0162008a408b4,0x16a616230d140d06,0x170016300d150d00,0x16b0144410c40322,0x1696160409810896,0x16f616160dd10d79,0x16c01491112802d6,
  0x1710167009030909,0x1716167610b60319,0x10b00313
]),
(#[0x8246ce64d58b4df4043d1,0x8246ce64d58b55e4df404],2,[
  0x6000900ea80079,0x142002e0040002f0,0x1ad819351d951410,0xba206c506d51850,0x15f00b720b820b92,0x1bd619451dd815e0,0xfe20c080c181880,0x15f10fb20fc20fd2,
  0x1bd119401dd315e5,0xfe70c030c131885,0x14230fb70fc70fd7,0x1ad319301d901415,0xba706c006d01855,0x900b770b870b97,0x11b211e211a20060,0xa5208e518601460,
  0xea20da818901610,0xea70da318951615,0xa5708e018651465,0x2f018f019501920,0x14a611b211a202e0,0x16790a04094818a0,0x16330e540df618b0,0x18400d450d4018d0,
  0x14e410f503381900,0x167409a109a618c0,0x18700df10e5918b5,0x14a1114803861910,0x187109430a0918a5,0x1843114303811915,0x7910f003331905,0x1470158815800ea8,
  0xa720b220a750b25,0xb220ab200700090,0x1ae0165017560a72,0x16b10ec20f720db8,0xe230f931b101da2,0x1af31db214d30ef7,0x18600aa709600b40,0x36004501b601dc2,
  0xab50070009011c2,0x1db414d60a750b25,0xaa409680b481af0,0xf961b181da516b9,0x165817530ef40e26,0xec50f750db01ae8,0x4581b681dc51868,0x17c617d611c50368,
  0xff810081b001c70,0x1801181104d404e4,0x103310431b201c80,0x17c317d305040514,0xff010001b081c73,0x1ab01ac004d704e7,0x47004801b701d20,0x1b30151905340544,
  0x1b4016c40a4109d6,0x1b8018a60e910e99,0x1b311511116803c6,0x1b9018c109d30a49,0x1b8818a3118303e1,0x116003c3
]),
(#[0x8246ce64d60058b4df404,0x87b8246ce64d58b4df404],2,[
  0x1ae014c00aac0071,0x174617400a820a25,0xf820ed80f881660,0xf02008000900ed2,0x1bf016950ed20f82,0x1da715050ee70e83,0xa9709c00b501b15,0x4601c301de21890,
  0x1ae614c611d203b0,0x182218320a240a88,0x5a105b11be01c70,0x1c0016a910541064,0x1c0316a30e740e16,0x1c4018d20e750e10,0x800090119403f2,0x15040ed80f880f08,
  0x9c60b561b141da1,0xe891bf416940a91,0x1c361de818960ee1,0x17f911d803b60466,0x10261c101c8417e9,0x17f3057105811016,0x10201c161c8317e3,0x1bc0057705871010,
  0x4a01c501d301bb0,0x152105d105e10490,0x18b90a330a391b41,0x18b3117603d91c60,0x75117003d31c66,0x1b601dc215500ea8,0x16f00b120ad50b65,0xf380fa81c301de2,
  0x1c351de716f50f62,0x15550f670f330fa3,0xad00b601b651dc7,0x18f0195019200b17,0x1212123204100440,0x123211e200a00090,0xae81b8615661212,0xf461c6917190b04,
  0xf201c4317030f54,0x4281ce019080f25,0x1d201998198811f5,0x124500e200d21cf0,0xaf61b9415741255,0xf591c6417140af1,0x1d001d5019160f41,0x19a6120812280436,
  0x1121d101d3019b6,0x1561127812680122,0x19110ae30b091b81,0x122304311d011d51,0x1d3119b119a11203,0x1263012701171d15,0x4231ce319031273,0x1d231993198311f0,
  0x124000e700d71cf5,0x40000a000901250,0x4100440
])]
])

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def level9 : Table := (1,[
[(#[0x8246ce64d58b4df404],1,[
  0x7000400ea8003c,0x80005000120015,0x81005100220028,0x73004300270023,0x90006000170010,0x72004200320000,0x82005200140018,0x83005300240026,
  0x92006200250020,0x74004400340002,0x84005400110016,0x94006400210029,0x71004100310004,0x91006100130019,0x93006300330001,0x300003
])]
])

end WheelData120584

namespace WheelChecks120584
open FastWheelBasis120584 WheelCertificate120584 WheelData120584
set_option maxRecDepth 85000 in
set_option maxHeartbeats 0 in
theorem level4Group0 : checkGroup vocabulary emptyTable level4 3 0 = true := by decide +kernel

set_option maxRecDepth 85000 in
set_option maxHeartbeats 0 in
theorem level4Group1 : checkGroup vocabulary emptyTable level4 3 1 = true := by decide +kernel

set_option maxRecDepth 85000 in
set_option maxHeartbeats 0 in
theorem level4Group2 : checkGroup vocabulary emptyTable level4 3 2 = true := by decide +kernel


set_option maxRecDepth 85000 in
set_option maxHeartbeats 0 in
theorem level5Group0 : checkGroup vocabulary level4 level5 4 0 = true := by decide +kernel

set_option maxRecDepth 85000 in
set_option maxHeartbeats 0 in
theorem level5Group1 : checkGroup vocabulary level4 level5 4 1 = true := by decide +kernel

set_option maxRecDepth 85000 in
set_option maxHeartbeats 0 in
theorem level5Group2 : checkGroup vocabulary level4 level5 4 2 = true := by decide +kernel

set_option maxRecDepth 85000 in
set_option maxHeartbeats 0 in
theorem level5Group3 : checkGroup vocabulary level4 level5 4 3 = true := by decide +kernel

set_option maxRecDepth 85000 in
set_option maxHeartbeats 0 in
theorem level5Group4 : checkGroup vocabulary level4 level5 4 4 = true := by decide +kernel


set_option maxRecDepth 85000 in
set_option maxHeartbeats 0 in
theorem level5Group5 : checkGroup vocabulary level4 level5 4 5 = true := by decide +kernel

set_option maxRecDepth 85000 in
set_option maxHeartbeats 0 in
theorem level5Group6 : checkGroup vocabulary level4 level5 4 6 = true := by decide +kernel

set_option maxRecDepth 85000 in
set_option maxHeartbeats 0 in
theorem level5Group7 : checkGroup vocabulary level4 level5 4 7 = true := by decide +kernel

set_option maxRecDepth 85000 in
set_option maxHeartbeats 0 in
theorem level5Group8 : checkGroup vocabulary level4 level5 4 8 = true := by decide +kernel

set_option maxRecDepth 85000 in
set_option maxHeartbeats 0 in
theorem level5Group9 : checkGroup vocabulary level4 level5 4 9 = true := by decide +kernel


set_option maxRecDepth 85000 in
set_option maxHeartbeats 0 in
theorem level5Group50 : checkGroup vocabulary level4 level5 4 50 = true := by decide +kernel

set_option maxRecDepth 85000 in
set_option maxHeartbeats 0 in
theorem level5Group51 : checkGroup vocabulary level4 level5 4 51 = true := by decide +kernel

set_option maxRecDepth 85000 in
set_option maxHeartbeats 0 in
theorem level5Group52 : checkGroup vocabulary level4 level5 4 52 = true := by decide +kernel

set_option maxRecDepth 85000 in
set_option maxHeartbeats 0 in
theorem level5Group53 : checkGroup vocabulary level4 level5 4 53 = true := by decide +kernel

set_option maxRecDepth 85000 in
set_option maxHeartbeats 0 in
theorem level5Group54 : checkGroup vocabulary level4 level5 4 54 = true := by decide +kernel


set_option maxRecDepth 85000 in
set_option maxHeartbeats 0 in
theorem level5Group55 : checkGroup vocabulary level4 level5 4 55 = true := by decide +kernel

set_option maxRecDepth 85000 in
set_option maxHeartbeats 0 in
theorem level5Group56 : checkGroup vocabulary level4 level5 4 56 = true := by decide +kernel

set_option maxRecDepth 85000 in
set_option maxHeartbeats 0 in
theorem level5Group57 : checkGroup vocabulary level4 level5 4 57 = true := by decide +kernel

set_option maxRecDepth 85000 in
set_option maxHeartbeats 0 in
theorem level5Group58 : checkGroup vocabulary level4 level5 4 58 = true := by decide +kernel

set_option maxRecDepth 85000 in
set_option maxHeartbeats 0 in
theorem level5Group59 : checkGroup vocabulary level4 level5 4 59 = true := by decide +kernel


set_option maxRecDepth 85000 in
set_option maxHeartbeats 0 in
theorem level5Group60 : checkGroup vocabulary level4 level5 4 60 = true := by decide +kernel

set_option maxRecDepth 85000 in
set_option maxHeartbeats 0 in
theorem level5Group61 : checkGroup vocabulary level4 level5 4 61 = true := by decide +kernel

set_option maxRecDepth 85000 in
set_option maxHeartbeats 0 in
theorem level5Group62 : checkGroup vocabulary level4 level5 4 62 = true := by decide +kernel

set_option maxRecDepth 85000 in
set_option maxHeartbeats 0 in
theorem level5Group63 : checkGroup vocabulary level4 level5 4 63 = true := by decide +kernel

set_option maxRecDepth 85000 in
set_option maxHeartbeats 0 in
theorem level5Group64 : checkGroup vocabulary level4 level5 4 64 = true := by decide +kernel


set_option maxRecDepth 85000 in
set_option maxHeartbeats 0 in
theorem level5Group65 : checkGroup vocabulary level4 level5 4 65 = true := by decide +kernel

set_option maxRecDepth 85000 in
set_option maxHeartbeats 0 in
theorem level5Group66 : checkGroup vocabulary level4 level5 4 66 = true := by decide +kernel

set_option maxRecDepth 85000 in
set_option maxHeartbeats 0 in
theorem level5Group67 : checkGroup vocabulary level4 level5 4 67 = true := by decide +kernel

set_option maxRecDepth 85000 in
set_option maxHeartbeats 0 in
theorem level5Group68 : checkGroup vocabulary level4 level5 4 68 = true := by decide +kernel

set_option maxRecDepth 85000 in
set_option maxHeartbeats 0 in
theorem level5Group69 : checkGroup vocabulary level4 level5 4 69 = true := by decide +kernel


set_option maxRecDepth 85000 in
set_option maxHeartbeats 0 in
theorem level5Group70 : checkGroup vocabulary level4 level5 4 70 = true := by decide +kernel

set_option maxRecDepth 85000 in
set_option maxHeartbeats 0 in
theorem level5Group71 : checkGroup vocabulary level4 level5 4 71 = true := by decide +kernel

set_option maxRecDepth 85000 in
set_option maxHeartbeats 0 in
theorem level5Group72 : checkGroup vocabulary level4 level5 4 72 = true := by decide +kernel

set_option maxRecDepth 85000 in
set_option maxHeartbeats 0 in
theorem level5Group73 : checkGroup vocabulary level4 level5 4 73 = true := by decide +kernel

set_option maxRecDepth 85000 in
set_option maxHeartbeats 0 in
theorem level5Group74 : checkGroup vocabulary level4 level5 4 74 = true := by decide +kernel


set_option maxRecDepth 85000 in
set_option maxHeartbeats 0 in
theorem level5Group75 : checkGroup vocabulary level4 level5 4 75 = true := by decide +kernel

set_option maxRecDepth 85000 in
set_option maxHeartbeats 0 in
theorem level5Group76 : checkGroup vocabulary level4 level5 4 76 = true := by decide +kernel

set_option maxRecDepth 85000 in
set_option maxHeartbeats 0 in
theorem level5Group77 : checkGroup vocabulary level4 level5 4 77 = true := by decide +kernel

set_option maxRecDepth 85000 in
set_option maxHeartbeats 0 in
theorem level5Group78 : checkGroup vocabulary level4 level5 4 78 = true := by decide +kernel

set_option maxRecDepth 85000 in
set_option maxHeartbeats 0 in
theorem level5Group79 : checkGroup vocabulary level4 level5 4 79 = true := by decide +kernel


set_option maxRecDepth 85000 in
set_option maxHeartbeats 0 in
theorem level5Group80 : checkGroup vocabulary level4 level5 4 80 = true := by decide +kernel

set_option maxRecDepth 85000 in
set_option maxHeartbeats 0 in
theorem level5Group81 : checkGroup vocabulary level4 level5 4 81 = true := by decide +kernel

set_option maxRecDepth 85000 in
set_option maxHeartbeats 0 in
theorem level5Group82 : checkGroup vocabulary level4 level5 4 82 = true := by decide +kernel

set_option maxRecDepth 85000 in
set_option maxHeartbeats 0 in
theorem level5Group83 : checkGroup vocabulary level4 level5 4 83 = true := by decide +kernel

set_option maxRecDepth 85000 in
set_option maxHeartbeats 0 in
theorem level5Group84 : checkGroup vocabulary level4 level5 4 84 = true := by decide +kernel


set_option maxRecDepth 85000 in
set_option maxHeartbeats 0 in
theorem level5Group85 : checkGroup vocabulary level4 level5 4 85 = true := by decide +kernel

set_option maxRecDepth 85000 in
set_option maxHeartbeats 0 in
theorem level5Group86 : checkGroup vocabulary level4 level5 4 86 = true := by decide +kernel

set_option maxRecDepth 85000 in
set_option maxHeartbeats 0 in
theorem level5Group87 : checkGroup vocabulary level4 level5 4 87 = true := by decide +kernel

set_option maxRecDepth 85000 in
set_option maxHeartbeats 0 in
theorem level5Group88 : checkGroup vocabulary level4 level5 4 88 = true := by decide +kernel

set_option maxRecDepth 85000 in
set_option maxHeartbeats 0 in
theorem level5Group89 : checkGroup vocabulary level4 level5 4 89 = true := by decide +kernel


set_option maxRecDepth 85000 in
set_option maxHeartbeats 0 in
theorem level5Group90 : checkGroup vocabulary level4 level5 4 90 = true := by decide +kernel

set_option maxRecDepth 85000 in
set_option maxHeartbeats 0 in
theorem level5Group91 : checkGroup vocabulary level4 level5 4 91 = true := by decide +kernel

set_option maxRecDepth 85000 in
set_option maxHeartbeats 0 in
theorem level5Group92 : checkGroup vocabulary level4 level5 4 92 = true := by decide +kernel

set_option maxRecDepth 85000 in
set_option maxHeartbeats 0 in
theorem level5Group93 : checkGroup vocabulary level4 level5 4 93 = true := by decide +kernel

set_option maxRecDepth 85000 in
set_option maxHeartbeats 0 in
theorem level5Group94 : checkGroup vocabulary level4 level5 4 94 = true := by decide +kernel


set_option maxRecDepth 85000 in
set_option maxHeartbeats 0 in
theorem level5Group95 : checkGroup vocabulary level4 level5 4 95 = true := by decide +kernel

set_option maxRecDepth 85000 in
set_option maxHeartbeats 0 in
theorem level5Group96 : checkGroup vocabulary level4 level5 4 96 = true := by decide +kernel

set_option maxRecDepth 85000 in
set_option maxHeartbeats 0 in
theorem level5Group97 : checkGroup vocabulary level4 level5 4 97 = true := by decide +kernel

set_option maxRecDepth 85000 in
set_option maxHeartbeats 0 in
theorem level5Group98 : checkGroup vocabulary level4 level5 4 98 = true := by decide +kernel

set_option maxRecDepth 85000 in
set_option maxHeartbeats 0 in
theorem level5Group99 : checkGroup vocabulary level4 level5 4 99 = true := by decide +kernel


set_option maxRecDepth 85000 in
set_option maxHeartbeats 0 in
theorem level5Group10 : checkGroup vocabulary level4 level5 4 10 = true := by decide +kernel

set_option maxRecDepth 85000 in
set_option maxHeartbeats 0 in
theorem level5Group11 : checkGroup vocabulary level4 level5 4 11 = true := by decide +kernel

set_option maxRecDepth 85000 in
set_option maxHeartbeats 0 in
theorem level5Group12 : checkGroup vocabulary level4 level5 4 12 = true := by decide +kernel

set_option maxRecDepth 85000 in
set_option maxHeartbeats 0 in
theorem level5Group13 : checkGroup vocabulary level4 level5 4 13 = true := by decide +kernel

set_option maxRecDepth 85000 in
set_option maxHeartbeats 0 in
theorem level5Group14 : checkGroup vocabulary level4 level5 4 14 = true := by decide +kernel


set_option maxRecDepth 85000 in
set_option maxHeartbeats 0 in
theorem level5Group100 : checkGroup vocabulary level4 level5 4 100 = true := by decide +kernel

set_option maxRecDepth 85000 in
set_option maxHeartbeats 0 in
theorem level5Group101 : checkGroup vocabulary level4 level5 4 101 = true := by decide +kernel

set_option maxRecDepth 85000 in
set_option maxHeartbeats 0 in
theorem level5Group102 : checkGroup vocabulary level4 level5 4 102 = true := by decide +kernel

set_option maxRecDepth 85000 in
set_option maxHeartbeats 0 in
theorem level5Group103 : checkGroup vocabulary level4 level5 4 103 = true := by decide +kernel

set_option maxRecDepth 85000 in
set_option maxHeartbeats 0 in
theorem level5Group104 : checkGroup vocabulary level4 level5 4 104 = true := by decide +kernel


set_option maxRecDepth 85000 in
set_option maxHeartbeats 0 in
theorem level5Group105 : checkGroup vocabulary level4 level5 4 105 = true := by decide +kernel


set_option maxRecDepth 85000 in
set_option maxHeartbeats 0 in
theorem level5Group15 : checkGroup vocabulary level4 level5 4 15 = true := by decide +kernel

set_option maxRecDepth 85000 in
set_option maxHeartbeats 0 in
theorem level5Group16 : checkGroup vocabulary level4 level5 4 16 = true := by decide +kernel

set_option maxRecDepth 85000 in
set_option maxHeartbeats 0 in
theorem level5Group17 : checkGroup vocabulary level4 level5 4 17 = true := by decide +kernel

set_option maxRecDepth 85000 in
set_option maxHeartbeats 0 in
theorem level5Group18 : checkGroup vocabulary level4 level5 4 18 = true := by decide +kernel

set_option maxRecDepth 85000 in
set_option maxHeartbeats 0 in
theorem level5Group19 : checkGroup vocabulary level4 level5 4 19 = true := by decide +kernel


set_option maxRecDepth 85000 in
set_option maxHeartbeats 0 in
theorem level5Group20 : checkGroup vocabulary level4 level5 4 20 = true := by decide +kernel

set_option maxRecDepth 85000 in
set_option maxHeartbeats 0 in
theorem level5Group21 : checkGroup vocabulary level4 level5 4 21 = true := by decide +kernel

set_option maxRecDepth 85000 in
set_option maxHeartbeats 0 in
theorem level5Group22 : checkGroup vocabulary level4 level5 4 22 = true := by decide +kernel

set_option maxRecDepth 85000 in
set_option maxHeartbeats 0 in
theorem level5Group23 : checkGroup vocabulary level4 level5 4 23 = true := by decide +kernel

set_option maxRecDepth 85000 in
set_option maxHeartbeats 0 in
theorem level5Group24 : checkGroup vocabulary level4 level5 4 24 = true := by decide +kernel


set_option maxRecDepth 85000 in
set_option maxHeartbeats 0 in
theorem level5Group25 : checkGroup vocabulary level4 level5 4 25 = true := by decide +kernel

set_option maxRecDepth 85000 in
set_option maxHeartbeats 0 in
theorem level5Group26 : checkGroup vocabulary level4 level5 4 26 = true := by decide +kernel

set_option maxRecDepth 85000 in
set_option maxHeartbeats 0 in
theorem level5Group27 : checkGroup vocabulary level4 level5 4 27 = true := by decide +kernel

set_option maxRecDepth 85000 in
set_option maxHeartbeats 0 in
theorem level5Group28 : checkGroup vocabulary level4 level5 4 28 = true := by decide +kernel

set_option maxRecDepth 85000 in
set_option maxHeartbeats 0 in
theorem level5Group29 : checkGroup vocabulary level4 level5 4 29 = true := by decide +kernel


set_option maxRecDepth 85000 in
set_option maxHeartbeats 0 in
theorem level5Group30 : checkGroup vocabulary level4 level5 4 30 = true := by decide +kernel

set_option maxRecDepth 85000 in
set_option maxHeartbeats 0 in
theorem level5Group31 : checkGroup vocabulary level4 level5 4 31 = true := by decide +kernel

set_option maxRecDepth 85000 in
set_option maxHeartbeats 0 in
theorem level5Group32 : checkGroup vocabulary level4 level5 4 32 = true := by decide +kernel

set_option maxRecDepth 85000 in
set_option maxHeartbeats 0 in
theorem level5Group33 : checkGroup vocabulary level4 level5 4 33 = true := by decide +kernel

set_option maxRecDepth 85000 in
set_option maxHeartbeats 0 in
theorem level5Group34 : checkGroup vocabulary level4 level5 4 34 = true := by decide +kernel


set_option maxRecDepth 85000 in
set_option maxHeartbeats 0 in
theorem level5Group35 : checkGroup vocabulary level4 level5 4 35 = true := by decide +kernel

set_option maxRecDepth 85000 in
set_option maxHeartbeats 0 in
theorem level5Group36 : checkGroup vocabulary level4 level5 4 36 = true := by decide +kernel

set_option maxRecDepth 85000 in
set_option maxHeartbeats 0 in
theorem level5Group37 : checkGroup vocabulary level4 level5 4 37 = true := by decide +kernel

set_option maxRecDepth 85000 in
set_option maxHeartbeats 0 in
theorem level5Group38 : checkGroup vocabulary level4 level5 4 38 = true := by decide +kernel

set_option maxRecDepth 85000 in
set_option maxHeartbeats 0 in
theorem level5Group39 : checkGroup vocabulary level4 level5 4 39 = true := by decide +kernel


set_option maxRecDepth 85000 in
set_option maxHeartbeats 0 in
theorem level5Group40 : checkGroup vocabulary level4 level5 4 40 = true := by decide +kernel

set_option maxRecDepth 85000 in
set_option maxHeartbeats 0 in
theorem level5Group41 : checkGroup vocabulary level4 level5 4 41 = true := by decide +kernel

set_option maxRecDepth 85000 in
set_option maxHeartbeats 0 in
theorem level5Group42 : checkGroup vocabulary level4 level5 4 42 = true := by decide +kernel

set_option maxRecDepth 85000 in
set_option maxHeartbeats 0 in
theorem level5Group43 : checkGroup vocabulary level4 level5 4 43 = true := by decide +kernel

set_option maxRecDepth 85000 in
set_option maxHeartbeats 0 in
theorem level5Group44 : checkGroup vocabulary level4 level5 4 44 = true := by decide +kernel


set_option maxRecDepth 85000 in
set_option maxHeartbeats 0 in
theorem level5Group45 : checkGroup vocabulary level4 level5 4 45 = true := by decide +kernel

set_option maxRecDepth 85000 in
set_option maxHeartbeats 0 in
theorem level5Group46 : checkGroup vocabulary level4 level5 4 46 = true := by decide +kernel

set_option maxRecDepth 85000 in
set_option maxHeartbeats 0 in
theorem level5Group47 : checkGroup vocabulary level4 level5 4 47 = true := by decide +kernel

set_option maxRecDepth 85000 in
set_option maxHeartbeats 0 in
theorem level5Group48 : checkGroup vocabulary level4 level5 4 48 = true := by decide +kernel

set_option maxRecDepth 85000 in
set_option maxHeartbeats 0 in
theorem level5Group49 : checkGroup vocabulary level4 level5 4 49 = true := by decide +kernel


set_option maxRecDepth 85000 in
set_option maxHeartbeats 0 in
theorem level6Group0 : checkGroup vocabulary level5 level6 5 0 = true := by decide +kernel

set_option maxRecDepth 85000 in
set_option maxHeartbeats 0 in
theorem level6Group1 : checkGroup vocabulary level5 level6 5 1 = true := by decide +kernel

set_option maxRecDepth 85000 in
set_option maxHeartbeats 0 in
theorem level6Group2 : checkGroup vocabulary level5 level6 5 2 = true := by decide +kernel

set_option maxRecDepth 85000 in
set_option maxHeartbeats 0 in
theorem level6Group3 : checkGroup vocabulary level5 level6 5 3 = true := by decide +kernel

set_option maxRecDepth 85000 in
set_option maxHeartbeats 0 in
theorem level6Group4 : checkGroup vocabulary level5 level6 5 4 = true := by decide +kernel


set_option maxRecDepth 85000 in
set_option maxHeartbeats 0 in
theorem level6Group5 : checkGroup vocabulary level5 level6 5 5 = true := by decide +kernel

set_option maxRecDepth 85000 in
set_option maxHeartbeats 0 in
theorem level6Group6 : checkGroup vocabulary level5 level6 5 6 = true := by decide +kernel

set_option maxRecDepth 85000 in
set_option maxHeartbeats 0 in
theorem level6Group7 : checkGroup vocabulary level5 level6 5 7 = true := by decide +kernel

set_option maxRecDepth 85000 in
set_option maxHeartbeats 0 in
theorem level6Group8 : checkGroup vocabulary level5 level6 5 8 = true := by decide +kernel

set_option maxRecDepth 85000 in
set_option maxHeartbeats 0 in
theorem level6Group9 : checkGroup vocabulary level5 level6 5 9 = true := by decide +kernel


set_option maxRecDepth 85000 in
set_option maxHeartbeats 0 in
theorem level6Group50 : checkGroup vocabulary level5 level6 5 50 = true := by decide +kernel

set_option maxRecDepth 85000 in
set_option maxHeartbeats 0 in
theorem level6Group51 : checkGroup vocabulary level5 level6 5 51 = true := by decide +kernel

set_option maxRecDepth 85000 in
set_option maxHeartbeats 0 in
theorem level6Group52 : checkGroup vocabulary level5 level6 5 52 = true := by decide +kernel

set_option maxRecDepth 85000 in
set_option maxHeartbeats 0 in
theorem level6Group53 : checkGroup vocabulary level5 level6 5 53 = true := by decide +kernel

set_option maxRecDepth 85000 in
set_option maxHeartbeats 0 in
theorem level6Group54 : checkGroup vocabulary level5 level6 5 54 = true := by decide +kernel


set_option maxRecDepth 85000 in
set_option maxHeartbeats 0 in
theorem level6Group55 : checkGroup vocabulary level5 level6 5 55 = true := by decide +kernel

set_option maxRecDepth 85000 in
set_option maxHeartbeats 0 in
theorem level6Group56 : checkGroup vocabulary level5 level6 5 56 = true := by decide +kernel

set_option maxRecDepth 85000 in
set_option maxHeartbeats 0 in
theorem level6Group57 : checkGroup vocabulary level5 level6 5 57 = true := by decide +kernel

set_option maxRecDepth 85000 in
set_option maxHeartbeats 0 in
theorem level6Group58 : checkGroup vocabulary level5 level6 5 58 = true := by decide +kernel

set_option maxRecDepth 85000 in
set_option maxHeartbeats 0 in
theorem level6Group59 : checkGroup vocabulary level5 level6 5 59 = true := by decide +kernel


set_option maxRecDepth 85000 in
set_option maxHeartbeats 0 in
theorem level6Group60 : checkGroup vocabulary level5 level6 5 60 = true := by decide +kernel

set_option maxRecDepth 85000 in
set_option maxHeartbeats 0 in
theorem level6Group61 : checkGroup vocabulary level5 level6 5 61 = true := by decide +kernel

set_option maxRecDepth 85000 in
set_option maxHeartbeats 0 in
theorem level6Group62 : checkGroup vocabulary level5 level6 5 62 = true := by decide +kernel

set_option maxRecDepth 85000 in
set_option maxHeartbeats 0 in
theorem level6Group63 : checkGroup vocabulary level5 level6 5 63 = true := by decide +kernel

set_option maxRecDepth 85000 in
set_option maxHeartbeats 0 in
theorem level6Group64 : checkGroup vocabulary level5 level6 5 64 = true := by decide +kernel


set_option maxRecDepth 85000 in
set_option maxHeartbeats 0 in
theorem level6Group65 : checkGroup vocabulary level5 level6 5 65 = true := by decide +kernel

set_option maxRecDepth 85000 in
set_option maxHeartbeats 0 in
theorem level6Group66 : checkGroup vocabulary level5 level6 5 66 = true := by decide +kernel

set_option maxRecDepth 85000 in
set_option maxHeartbeats 0 in
theorem level6Group67 : checkGroup vocabulary level5 level6 5 67 = true := by decide +kernel

set_option maxRecDepth 85000 in
set_option maxHeartbeats 0 in
theorem level6Group68 : checkGroup vocabulary level5 level6 5 68 = true := by decide +kernel

set_option maxRecDepth 85000 in
set_option maxHeartbeats 0 in
theorem level6Group69 : checkGroup vocabulary level5 level6 5 69 = true := by decide +kernel


set_option maxRecDepth 85000 in
set_option maxHeartbeats 0 in
theorem level6Group70 : checkGroup vocabulary level5 level6 5 70 = true := by decide +kernel

set_option maxRecDepth 85000 in
set_option maxHeartbeats 0 in
theorem level6Group71 : checkGroup vocabulary level5 level6 5 71 = true := by decide +kernel

set_option maxRecDepth 85000 in
set_option maxHeartbeats 0 in
theorem level6Group72 : checkGroup vocabulary level5 level6 5 72 = true := by decide +kernel

set_option maxRecDepth 85000 in
set_option maxHeartbeats 0 in
theorem level6Group73 : checkGroup vocabulary level5 level6 5 73 = true := by decide +kernel

set_option maxRecDepth 85000 in
set_option maxHeartbeats 0 in
theorem level6Group74 : checkGroup vocabulary level5 level6 5 74 = true := by decide +kernel


set_option maxRecDepth 85000 in
set_option maxHeartbeats 0 in
theorem level6Group75 : checkGroup vocabulary level5 level6 5 75 = true := by decide +kernel

set_option maxRecDepth 85000 in
set_option maxHeartbeats 0 in
theorem level6Group76 : checkGroup vocabulary level5 level6 5 76 = true := by decide +kernel

set_option maxRecDepth 85000 in
set_option maxHeartbeats 0 in
theorem level6Group77 : checkGroup vocabulary level5 level6 5 77 = true := by decide +kernel

set_option maxRecDepth 85000 in
set_option maxHeartbeats 0 in
theorem level6Group78 : checkGroup vocabulary level5 level6 5 78 = true := by decide +kernel

set_option maxRecDepth 85000 in
set_option maxHeartbeats 0 in
theorem level6Group79 : checkGroup vocabulary level5 level6 5 79 = true := by decide +kernel


set_option maxRecDepth 85000 in
set_option maxHeartbeats 0 in
theorem level6Group80 : checkGroup vocabulary level5 level6 5 80 = true := by decide +kernel

set_option maxRecDepth 85000 in
set_option maxHeartbeats 0 in
theorem level6Group81 : checkGroup vocabulary level5 level6 5 81 = true := by decide +kernel

set_option maxRecDepth 85000 in
set_option maxHeartbeats 0 in
theorem level6Group82 : checkGroup vocabulary level5 level6 5 82 = true := by decide +kernel

set_option maxRecDepth 85000 in
set_option maxHeartbeats 0 in
theorem level6Group83 : checkGroup vocabulary level5 level6 5 83 = true := by decide +kernel

set_option maxRecDepth 85000 in
set_option maxHeartbeats 0 in
theorem level6Group84 : checkGroup vocabulary level5 level6 5 84 = true := by decide +kernel


set_option maxRecDepth 85000 in
set_option maxHeartbeats 0 in
theorem level6Group85 : checkGroup vocabulary level5 level6 5 85 = true := by decide +kernel

set_option maxRecDepth 85000 in
set_option maxHeartbeats 0 in
theorem level6Group86 : checkGroup vocabulary level5 level6 5 86 = true := by decide +kernel

set_option maxRecDepth 85000 in
set_option maxHeartbeats 0 in
theorem level6Group87 : checkGroup vocabulary level5 level6 5 87 = true := by decide +kernel

set_option maxRecDepth 85000 in
set_option maxHeartbeats 0 in
theorem level6Group88 : checkGroup vocabulary level5 level6 5 88 = true := by decide +kernel

set_option maxRecDepth 85000 in
set_option maxHeartbeats 0 in
theorem level6Group89 : checkGroup vocabulary level5 level6 5 89 = true := by decide +kernel


set_option maxRecDepth 85000 in
set_option maxHeartbeats 0 in
theorem level6Group90 : checkGroup vocabulary level5 level6 5 90 = true := by decide +kernel

set_option maxRecDepth 85000 in
set_option maxHeartbeats 0 in
theorem level6Group91 : checkGroup vocabulary level5 level6 5 91 = true := by decide +kernel

set_option maxRecDepth 85000 in
set_option maxHeartbeats 0 in
theorem level6Group92 : checkGroup vocabulary level5 level6 5 92 = true := by decide +kernel

set_option maxRecDepth 85000 in
set_option maxHeartbeats 0 in
theorem level6Group93 : checkGroup vocabulary level5 level6 5 93 = true := by decide +kernel

set_option maxRecDepth 85000 in
set_option maxHeartbeats 0 in
theorem level6Group94 : checkGroup vocabulary level5 level6 5 94 = true := by decide +kernel


set_option maxRecDepth 85000 in
set_option maxHeartbeats 0 in
theorem level6Group95 : checkGroup vocabulary level5 level6 5 95 = true := by decide +kernel

set_option maxRecDepth 85000 in
set_option maxHeartbeats 0 in
theorem level6Group96 : checkGroup vocabulary level5 level6 5 96 = true := by decide +kernel

set_option maxRecDepth 85000 in
set_option maxHeartbeats 0 in
theorem level6Group97 : checkGroup vocabulary level5 level6 5 97 = true := by decide +kernel

set_option maxRecDepth 85000 in
set_option maxHeartbeats 0 in
theorem level6Group98 : checkGroup vocabulary level5 level6 5 98 = true := by decide +kernel

set_option maxRecDepth 85000 in
set_option maxHeartbeats 0 in
theorem level6Group99 : checkGroup vocabulary level5 level6 5 99 = true := by decide +kernel


set_option maxRecDepth 85000 in
set_option maxHeartbeats 0 in
theorem level6Group10 : checkGroup vocabulary level5 level6 5 10 = true := by decide +kernel

set_option maxRecDepth 85000 in
set_option maxHeartbeats 0 in
theorem level6Group11 : checkGroup vocabulary level5 level6 5 11 = true := by decide +kernel

set_option maxRecDepth 85000 in
set_option maxHeartbeats 0 in
theorem level6Group12 : checkGroup vocabulary level5 level6 5 12 = true := by decide +kernel

set_option maxRecDepth 85000 in
set_option maxHeartbeats 0 in
theorem level6Group13 : checkGroup vocabulary level5 level6 5 13 = true := by decide +kernel

set_option maxRecDepth 85000 in
set_option maxHeartbeats 0 in
theorem level6Group14 : checkGroup vocabulary level5 level6 5 14 = true := by decide +kernel


set_option maxRecDepth 85000 in
set_option maxHeartbeats 0 in
theorem level6Group100 : checkGroup vocabulary level5 level6 5 100 = true := by decide +kernel

set_option maxRecDepth 85000 in
set_option maxHeartbeats 0 in
theorem level6Group101 : checkGroup vocabulary level5 level6 5 101 = true := by decide +kernel

set_option maxRecDepth 85000 in
set_option maxHeartbeats 0 in
theorem level6Group102 : checkGroup vocabulary level5 level6 5 102 = true := by decide +kernel

set_option maxRecDepth 85000 in
set_option maxHeartbeats 0 in
theorem level6Group103 : checkGroup vocabulary level5 level6 5 103 = true := by decide +kernel

set_option maxRecDepth 85000 in
set_option maxHeartbeats 0 in
theorem level6Group104 : checkGroup vocabulary level5 level6 5 104 = true := by decide +kernel


set_option maxRecDepth 85000 in
set_option maxHeartbeats 0 in
theorem level6Group105 : checkGroup vocabulary level5 level6 5 105 = true := by decide +kernel

set_option maxRecDepth 85000 in
set_option maxHeartbeats 0 in
theorem level6Group106 : checkGroup vocabulary level5 level6 5 106 = true := by decide +kernel

set_option maxRecDepth 85000 in
set_option maxHeartbeats 0 in
theorem level6Group107 : checkGroup vocabulary level5 level6 5 107 = true := by decide +kernel

set_option maxRecDepth 85000 in
set_option maxHeartbeats 0 in
theorem level6Group108 : checkGroup vocabulary level5 level6 5 108 = true := by decide +kernel

set_option maxRecDepth 85000 in
set_option maxHeartbeats 0 in
theorem level6Group109 : checkGroup vocabulary level5 level6 5 109 = true := by decide +kernel


set_option maxRecDepth 85000 in
set_option maxHeartbeats 0 in
theorem level6Group110 : checkGroup vocabulary level5 level6 5 110 = true := by decide +kernel

set_option maxRecDepth 85000 in
set_option maxHeartbeats 0 in
theorem level6Group111 : checkGroup vocabulary level5 level6 5 111 = true := by decide +kernel

set_option maxRecDepth 85000 in
set_option maxHeartbeats 0 in
theorem level6Group112 : checkGroup vocabulary level5 level6 5 112 = true := by decide +kernel

set_option maxRecDepth 85000 in
set_option maxHeartbeats 0 in
theorem level6Group113 : checkGroup vocabulary level5 level6 5 113 = true := by decide +kernel

set_option maxRecDepth 85000 in
set_option maxHeartbeats 0 in
theorem level6Group114 : checkGroup vocabulary level5 level6 5 114 = true := by decide +kernel


set_option maxRecDepth 85000 in
set_option maxHeartbeats 0 in
theorem level6Group115 : checkGroup vocabulary level5 level6 5 115 = true := by decide +kernel

set_option maxRecDepth 85000 in
set_option maxHeartbeats 0 in
theorem level6Group116 : checkGroup vocabulary level5 level6 5 116 = true := by decide +kernel

set_option maxRecDepth 85000 in
set_option maxHeartbeats 0 in
theorem level6Group117 : checkGroup vocabulary level5 level6 5 117 = true := by decide +kernel

set_option maxRecDepth 85000 in
set_option maxHeartbeats 0 in
theorem level6Group118 : checkGroup vocabulary level5 level6 5 118 = true := by decide +kernel

set_option maxRecDepth 85000 in
set_option maxHeartbeats 0 in
theorem level6Group119 : checkGroup vocabulary level5 level6 5 119 = true := by decide +kernel


set_option maxRecDepth 85000 in
set_option maxHeartbeats 0 in
theorem level6Group120 : checkGroup vocabulary level5 level6 5 120 = true := by decide +kernel

set_option maxRecDepth 85000 in
set_option maxHeartbeats 0 in
theorem level6Group121 : checkGroup vocabulary level5 level6 5 121 = true := by decide +kernel

set_option maxRecDepth 85000 in
set_option maxHeartbeats 0 in
theorem level6Group122 : checkGroup vocabulary level5 level6 5 122 = true := by decide +kernel

set_option maxRecDepth 85000 in
set_option maxHeartbeats 0 in
theorem level6Group123 : checkGroup vocabulary level5 level6 5 123 = true := by decide +kernel

set_option maxRecDepth 85000 in
set_option maxHeartbeats 0 in
theorem level6Group124 : checkGroup vocabulary level5 level6 5 124 = true := by decide +kernel


set_option maxRecDepth 85000 in
set_option maxHeartbeats 0 in
theorem level6Group125 : checkGroup vocabulary level5 level6 5 125 = true := by decide +kernel

set_option maxRecDepth 85000 in
set_option maxHeartbeats 0 in
theorem level6Group126 : checkGroup vocabulary level5 level6 5 126 = true := by decide +kernel

set_option maxRecDepth 85000 in
set_option maxHeartbeats 0 in
theorem level6Group127 : checkGroup vocabulary level5 level6 5 127 = true := by decide +kernel

set_option maxRecDepth 85000 in
set_option maxHeartbeats 0 in
theorem level6Group128 : checkGroup vocabulary level5 level6 5 128 = true := by decide +kernel

set_option maxRecDepth 85000 in
set_option maxHeartbeats 0 in
theorem level6Group129 : checkGroup vocabulary level5 level6 5 129 = true := by decide +kernel


set_option maxRecDepth 85000 in
set_option maxHeartbeats 0 in
theorem level6Group130 : checkGroup vocabulary level5 level6 5 130 = true := by decide +kernel

set_option maxRecDepth 85000 in
set_option maxHeartbeats 0 in
theorem level6Group131 : checkGroup vocabulary level5 level6 5 131 = true := by decide +kernel

set_option maxRecDepth 85000 in
set_option maxHeartbeats 0 in
theorem level6Group132 : checkGroup vocabulary level5 level6 5 132 = true := by decide +kernel

set_option maxRecDepth 85000 in
set_option maxHeartbeats 0 in
theorem level6Group133 : checkGroup vocabulary level5 level6 5 133 = true := by decide +kernel

set_option maxRecDepth 85000 in
set_option maxHeartbeats 0 in
theorem level6Group134 : checkGroup vocabulary level5 level6 5 134 = true := by decide +kernel


set_option maxRecDepth 85000 in
set_option maxHeartbeats 0 in
theorem level6Group135 : checkGroup vocabulary level5 level6 5 135 = true := by decide +kernel

set_option maxRecDepth 85000 in
set_option maxHeartbeats 0 in
theorem level6Group136 : checkGroup vocabulary level5 level6 5 136 = true := by decide +kernel

set_option maxRecDepth 85000 in
set_option maxHeartbeats 0 in
theorem level6Group137 : checkGroup vocabulary level5 level6 5 137 = true := by decide +kernel

set_option maxRecDepth 85000 in
set_option maxHeartbeats 0 in
theorem level6Group138 : checkGroup vocabulary level5 level6 5 138 = true := by decide +kernel

set_option maxRecDepth 85000 in
set_option maxHeartbeats 0 in
theorem level6Group139 : checkGroup vocabulary level5 level6 5 139 = true := by decide +kernel


set_option maxRecDepth 85000 in
set_option maxHeartbeats 0 in
theorem level6Group140 : checkGroup vocabulary level5 level6 5 140 = true := by decide +kernel

set_option maxRecDepth 85000 in
set_option maxHeartbeats 0 in
theorem level6Group141 : checkGroup vocabulary level5 level6 5 141 = true := by decide +kernel

set_option maxRecDepth 85000 in
set_option maxHeartbeats 0 in
theorem level6Group142 : checkGroup vocabulary level5 level6 5 142 = true := by decide +kernel

set_option maxRecDepth 85000 in
set_option maxHeartbeats 0 in
theorem level6Group143 : checkGroup vocabulary level5 level6 5 143 = true := by decide +kernel

set_option maxRecDepth 85000 in
set_option maxHeartbeats 0 in
theorem level6Group144 : checkGroup vocabulary level5 level6 5 144 = true := by decide +kernel


set_option maxRecDepth 85000 in
set_option maxHeartbeats 0 in
theorem level6Group145 : checkGroup vocabulary level5 level6 5 145 = true := by decide +kernel

set_option maxRecDepth 85000 in
set_option maxHeartbeats 0 in
theorem level6Group146 : checkGroup vocabulary level5 level6 5 146 = true := by decide +kernel

set_option maxRecDepth 85000 in
set_option maxHeartbeats 0 in
theorem level6Group147 : checkGroup vocabulary level5 level6 5 147 = true := by decide +kernel

set_option maxRecDepth 85000 in
set_option maxHeartbeats 0 in
theorem level6Group148 : checkGroup vocabulary level5 level6 5 148 = true := by decide +kernel

set_option maxRecDepth 85000 in
set_option maxHeartbeats 0 in
theorem level6Group149 : checkGroup vocabulary level5 level6 5 149 = true := by decide +kernel


set_option maxRecDepth 85000 in
set_option maxHeartbeats 0 in
theorem level6Group15 : checkGroup vocabulary level5 level6 5 15 = true := by decide +kernel

set_option maxRecDepth 85000 in
set_option maxHeartbeats 0 in
theorem level6Group16 : checkGroup vocabulary level5 level6 5 16 = true := by decide +kernel

set_option maxRecDepth 85000 in
set_option maxHeartbeats 0 in
theorem level6Group17 : checkGroup vocabulary level5 level6 5 17 = true := by decide +kernel

set_option maxRecDepth 85000 in
set_option maxHeartbeats 0 in
theorem level6Group18 : checkGroup vocabulary level5 level6 5 18 = true := by decide +kernel

set_option maxRecDepth 85000 in
set_option maxHeartbeats 0 in
theorem level6Group19 : checkGroup vocabulary level5 level6 5 19 = true := by decide +kernel


set_option maxRecDepth 85000 in
set_option maxHeartbeats 0 in
theorem level6Group150 : checkGroup vocabulary level5 level6 5 150 = true := by decide +kernel

set_option maxRecDepth 85000 in
set_option maxHeartbeats 0 in
theorem level6Group151 : checkGroup vocabulary level5 level6 5 151 = true := by decide +kernel

set_option maxRecDepth 85000 in
set_option maxHeartbeats 0 in
theorem level6Group152 : checkGroup vocabulary level5 level6 5 152 = true := by decide +kernel

set_option maxRecDepth 85000 in
set_option maxHeartbeats 0 in
theorem level6Group153 : checkGroup vocabulary level5 level6 5 153 = true := by decide +kernel

set_option maxRecDepth 85000 in
set_option maxHeartbeats 0 in
theorem level6Group154 : checkGroup vocabulary level5 level6 5 154 = true := by decide +kernel


set_option maxRecDepth 85000 in
set_option maxHeartbeats 0 in
theorem level6Group155 : checkGroup vocabulary level5 level6 5 155 = true := by decide +kernel

set_option maxRecDepth 85000 in
set_option maxHeartbeats 0 in
theorem level6Group156 : checkGroup vocabulary level5 level6 5 156 = true := by decide +kernel

set_option maxRecDepth 85000 in
set_option maxHeartbeats 0 in
theorem level6Group157 : checkGroup vocabulary level5 level6 5 157 = true := by decide +kernel

set_option maxRecDepth 85000 in
set_option maxHeartbeats 0 in
theorem level6Group158 : checkGroup vocabulary level5 level6 5 158 = true := by decide +kernel

set_option maxRecDepth 85000 in
set_option maxHeartbeats 0 in
theorem level6Group159 : checkGroup vocabulary level5 level6 5 159 = true := by decide +kernel


set_option maxRecDepth 85000 in
set_option maxHeartbeats 0 in
theorem level6Group160 : checkGroup vocabulary level5 level6 5 160 = true := by decide +kernel

set_option maxRecDepth 85000 in
set_option maxHeartbeats 0 in
theorem level6Group161 : checkGroup vocabulary level5 level6 5 161 = true := by decide +kernel

set_option maxRecDepth 85000 in
set_option maxHeartbeats 0 in
theorem level6Group162 : checkGroup vocabulary level5 level6 5 162 = true := by decide +kernel

set_option maxRecDepth 85000 in
set_option maxHeartbeats 0 in
theorem level6Group163 : checkGroup vocabulary level5 level6 5 163 = true := by decide +kernel

set_option maxRecDepth 85000 in
set_option maxHeartbeats 0 in
theorem level6Group164 : checkGroup vocabulary level5 level6 5 164 = true := by decide +kernel


set_option maxRecDepth 85000 in
set_option maxHeartbeats 0 in
theorem level6Group165 : checkGroup vocabulary level5 level6 5 165 = true := by decide +kernel

set_option maxRecDepth 85000 in
set_option maxHeartbeats 0 in
theorem level6Group166 : checkGroup vocabulary level5 level6 5 166 = true := by decide +kernel

set_option maxRecDepth 85000 in
set_option maxHeartbeats 0 in
theorem level6Group167 : checkGroup vocabulary level5 level6 5 167 = true := by decide +kernel

set_option maxRecDepth 85000 in
set_option maxHeartbeats 0 in
theorem level6Group168 : checkGroup vocabulary level5 level6 5 168 = true := by decide +kernel

set_option maxRecDepth 85000 in
set_option maxHeartbeats 0 in
theorem level6Group169 : checkGroup vocabulary level5 level6 5 169 = true := by decide +kernel


set_option maxRecDepth 85000 in
set_option maxHeartbeats 0 in
theorem level6Group170 : checkGroup vocabulary level5 level6 5 170 = true := by decide +kernel

set_option maxRecDepth 85000 in
set_option maxHeartbeats 0 in
theorem level6Group171 : checkGroup vocabulary level5 level6 5 171 = true := by decide +kernel

set_option maxRecDepth 85000 in
set_option maxHeartbeats 0 in
theorem level6Group172 : checkGroup vocabulary level5 level6 5 172 = true := by decide +kernel

set_option maxRecDepth 85000 in
set_option maxHeartbeats 0 in
theorem level6Group173 : checkGroup vocabulary level5 level6 5 173 = true := by decide +kernel

set_option maxRecDepth 85000 in
set_option maxHeartbeats 0 in
theorem level6Group174 : checkGroup vocabulary level5 level6 5 174 = true := by decide +kernel


set_option maxRecDepth 85000 in
set_option maxHeartbeats 0 in
theorem level6Group175 : checkGroup vocabulary level5 level6 5 175 = true := by decide +kernel

set_option maxRecDepth 85000 in
set_option maxHeartbeats 0 in
theorem level6Group176 : checkGroup vocabulary level5 level6 5 176 = true := by decide +kernel

set_option maxRecDepth 85000 in
set_option maxHeartbeats 0 in
theorem level6Group177 : checkGroup vocabulary level5 level6 5 177 = true := by decide +kernel

set_option maxRecDepth 85000 in
set_option maxHeartbeats 0 in
theorem level6Group178 : checkGroup vocabulary level5 level6 5 178 = true := by decide +kernel

set_option maxRecDepth 85000 in
set_option maxHeartbeats 0 in
theorem level6Group179 : checkGroup vocabulary level5 level6 5 179 = true := by decide +kernel


set_option maxRecDepth 85000 in
set_option maxHeartbeats 0 in
theorem level6Group180 : checkGroup vocabulary level5 level6 5 180 = true := by decide +kernel

set_option maxRecDepth 85000 in
set_option maxHeartbeats 0 in
theorem level6Group181 : checkGroup vocabulary level5 level6 5 181 = true := by decide +kernel

set_option maxRecDepth 85000 in
set_option maxHeartbeats 0 in
theorem level6Group182 : checkGroup vocabulary level5 level6 5 182 = true := by decide +kernel

set_option maxRecDepth 85000 in
set_option maxHeartbeats 0 in
theorem level6Group183 : checkGroup vocabulary level5 level6 5 183 = true := by decide +kernel

set_option maxRecDepth 85000 in
set_option maxHeartbeats 0 in
theorem level6Group184 : checkGroup vocabulary level5 level6 5 184 = true := by decide +kernel


set_option maxRecDepth 85000 in
set_option maxHeartbeats 0 in
theorem level6Group185 : checkGroup vocabulary level5 level6 5 185 = true := by decide +kernel

set_option maxRecDepth 85000 in
set_option maxHeartbeats 0 in
theorem level6Group186 : checkGroup vocabulary level5 level6 5 186 = true := by decide +kernel

set_option maxRecDepth 85000 in
set_option maxHeartbeats 0 in
theorem level6Group187 : checkGroup vocabulary level5 level6 5 187 = true := by decide +kernel

set_option maxRecDepth 85000 in
set_option maxHeartbeats 0 in
theorem level6Group188 : checkGroup vocabulary level5 level6 5 188 = true := by decide +kernel

set_option maxRecDepth 85000 in
set_option maxHeartbeats 0 in
theorem level6Group189 : checkGroup vocabulary level5 level6 5 189 = true := by decide +kernel


set_option maxRecDepth 85000 in
set_option maxHeartbeats 0 in
theorem level6Group190 : checkGroup vocabulary level5 level6 5 190 = true := by decide +kernel

set_option maxRecDepth 85000 in
set_option maxHeartbeats 0 in
theorem level6Group191 : checkGroup vocabulary level5 level6 5 191 = true := by decide +kernel

set_option maxRecDepth 85000 in
set_option maxHeartbeats 0 in
theorem level6Group192 : checkGroup vocabulary level5 level6 5 192 = true := by decide +kernel

set_option maxRecDepth 85000 in
set_option maxHeartbeats 0 in
theorem level6Group193 : checkGroup vocabulary level5 level6 5 193 = true := by decide +kernel

set_option maxRecDepth 85000 in
set_option maxHeartbeats 0 in
theorem level6Group194 : checkGroup vocabulary level5 level6 5 194 = true := by decide +kernel


set_option maxRecDepth 85000 in
set_option maxHeartbeats 0 in
theorem level6Group195 : checkGroup vocabulary level5 level6 5 195 = true := by decide +kernel

set_option maxRecDepth 85000 in
set_option maxHeartbeats 0 in
theorem level6Group196 : checkGroup vocabulary level5 level6 5 196 = true := by decide +kernel

set_option maxRecDepth 85000 in
set_option maxHeartbeats 0 in
theorem level6Group197 : checkGroup vocabulary level5 level6 5 197 = true := by decide +kernel

set_option maxRecDepth 85000 in
set_option maxHeartbeats 0 in
theorem level6Group198 : checkGroup vocabulary level5 level6 5 198 = true := by decide +kernel

set_option maxRecDepth 85000 in
set_option maxHeartbeats 0 in
theorem level6Group199 : checkGroup vocabulary level5 level6 5 199 = true := by decide +kernel


set_option maxRecDepth 85000 in
set_option maxHeartbeats 0 in
theorem level6Group20 : checkGroup vocabulary level5 level6 5 20 = true := by decide +kernel

set_option maxRecDepth 85000 in
set_option maxHeartbeats 0 in
theorem level6Group21 : checkGroup vocabulary level5 level6 5 21 = true := by decide +kernel

set_option maxRecDepth 85000 in
set_option maxHeartbeats 0 in
theorem level6Group22 : checkGroup vocabulary level5 level6 5 22 = true := by decide +kernel

set_option maxRecDepth 85000 in
set_option maxHeartbeats 0 in
theorem level6Group23 : checkGroup vocabulary level5 level6 5 23 = true := by decide +kernel

set_option maxRecDepth 85000 in
set_option maxHeartbeats 0 in
theorem level6Group24 : checkGroup vocabulary level5 level6 5 24 = true := by decide +kernel


set_option maxRecDepth 85000 in
set_option maxHeartbeats 0 in
theorem level6Group200 : checkGroup vocabulary level5 level6 5 200 = true := by decide +kernel

set_option maxRecDepth 85000 in
set_option maxHeartbeats 0 in
theorem level6Group201 : checkGroup vocabulary level5 level6 5 201 = true := by decide +kernel

set_option maxRecDepth 85000 in
set_option maxHeartbeats 0 in
theorem level6Group202 : checkGroup vocabulary level5 level6 5 202 = true := by decide +kernel

set_option maxRecDepth 85000 in
set_option maxHeartbeats 0 in
theorem level6Group203 : checkGroup vocabulary level5 level6 5 203 = true := by decide +kernel

set_option maxRecDepth 85000 in
set_option maxHeartbeats 0 in
theorem level6Group204 : checkGroup vocabulary level5 level6 5 204 = true := by decide +kernel


set_option maxRecDepth 85000 in
set_option maxHeartbeats 0 in
theorem level6Group205 : checkGroup vocabulary level5 level6 5 205 = true := by decide +kernel

set_option maxRecDepth 85000 in
set_option maxHeartbeats 0 in
theorem level6Group206 : checkGroup vocabulary level5 level6 5 206 = true := by decide +kernel

set_option maxRecDepth 85000 in
set_option maxHeartbeats 0 in
theorem level6Group207 : checkGroup vocabulary level5 level6 5 207 = true := by decide +kernel

set_option maxRecDepth 85000 in
set_option maxHeartbeats 0 in
theorem level6Group208 : checkGroup vocabulary level5 level6 5 208 = true := by decide +kernel

set_option maxRecDepth 85000 in
set_option maxHeartbeats 0 in
theorem level6Group209 : checkGroup vocabulary level5 level6 5 209 = true := by decide +kernel


set_option maxRecDepth 85000 in
set_option maxHeartbeats 0 in
theorem level6Group210 : checkGroup vocabulary level5 level6 5 210 = true := by decide +kernel

set_option maxRecDepth 85000 in
set_option maxHeartbeats 0 in
theorem level6Group211 : checkGroup vocabulary level5 level6 5 211 = true := by decide +kernel

set_option maxRecDepth 85000 in
set_option maxHeartbeats 0 in
theorem level6Group212 : checkGroup vocabulary level5 level6 5 212 = true := by decide +kernel

set_option maxRecDepth 85000 in
set_option maxHeartbeats 0 in
theorem level6Group213 : checkGroup vocabulary level5 level6 5 213 = true := by decide +kernel

set_option maxRecDepth 85000 in
set_option maxHeartbeats 0 in
theorem level6Group214 : checkGroup vocabulary level5 level6 5 214 = true := by decide +kernel


set_option maxRecDepth 85000 in
set_option maxHeartbeats 0 in
theorem level6Group215 : checkGroup vocabulary level5 level6 5 215 = true := by decide +kernel

set_option maxRecDepth 85000 in
set_option maxHeartbeats 0 in
theorem level6Group216 : checkGroup vocabulary level5 level6 5 216 = true := by decide +kernel

set_option maxRecDepth 85000 in
set_option maxHeartbeats 0 in
theorem level6Group217 : checkGroup vocabulary level5 level6 5 217 = true := by decide +kernel

set_option maxRecDepth 85000 in
set_option maxHeartbeats 0 in
theorem level6Group218 : checkGroup vocabulary level5 level6 5 218 = true := by decide +kernel

set_option maxRecDepth 85000 in
set_option maxHeartbeats 0 in
theorem level6Group219 : checkGroup vocabulary level5 level6 5 219 = true := by decide +kernel


set_option maxRecDepth 85000 in
set_option maxHeartbeats 0 in
theorem level6Group220 : checkGroup vocabulary level5 level6 5 220 = true := by decide +kernel

set_option maxRecDepth 85000 in
set_option maxHeartbeats 0 in
theorem level6Group221 : checkGroup vocabulary level5 level6 5 221 = true := by decide +kernel

set_option maxRecDepth 85000 in
set_option maxHeartbeats 0 in
theorem level6Group222 : checkGroup vocabulary level5 level6 5 222 = true := by decide +kernel

set_option maxRecDepth 85000 in
set_option maxHeartbeats 0 in
theorem level6Group223 : checkGroup vocabulary level5 level6 5 223 = true := by decide +kernel

set_option maxRecDepth 85000 in
set_option maxHeartbeats 0 in
theorem level6Group224 : checkGroup vocabulary level5 level6 5 224 = true := by decide +kernel


set_option maxRecDepth 85000 in
set_option maxHeartbeats 0 in
theorem level6Group225 : checkGroup vocabulary level5 level6 5 225 = true := by decide +kernel

set_option maxRecDepth 85000 in
set_option maxHeartbeats 0 in
theorem level6Group226 : checkGroup vocabulary level5 level6 5 226 = true := by decide +kernel

set_option maxRecDepth 85000 in
set_option maxHeartbeats 0 in
theorem level6Group227 : checkGroup vocabulary level5 level6 5 227 = true := by decide +kernel

set_option maxRecDepth 85000 in
set_option maxHeartbeats 0 in
theorem level6Group228 : checkGroup vocabulary level5 level6 5 228 = true := by decide +kernel

set_option maxRecDepth 85000 in
set_option maxHeartbeats 0 in
theorem level6Group229 : checkGroup vocabulary level5 level6 5 229 = true := by decide +kernel


set_option maxRecDepth 85000 in
set_option maxHeartbeats 0 in
theorem level6Group230 : checkGroup vocabulary level5 level6 5 230 = true := by decide +kernel

set_option maxRecDepth 85000 in
set_option maxHeartbeats 0 in
theorem level6Group231 : checkGroup vocabulary level5 level6 5 231 = true := by decide +kernel

set_option maxRecDepth 85000 in
set_option maxHeartbeats 0 in
theorem level6Group232 : checkGroup vocabulary level5 level6 5 232 = true := by decide +kernel

set_option maxRecDepth 85000 in
set_option maxHeartbeats 0 in
theorem level6Group233 : checkGroup vocabulary level5 level6 5 233 = true := by decide +kernel

set_option maxRecDepth 85000 in
set_option maxHeartbeats 0 in
theorem level6Group234 : checkGroup vocabulary level5 level6 5 234 = true := by decide +kernel


set_option maxRecDepth 85000 in
set_option maxHeartbeats 0 in
theorem level6Group235 : checkGroup vocabulary level5 level6 5 235 = true := by decide +kernel

set_option maxRecDepth 85000 in
set_option maxHeartbeats 0 in
theorem level6Group236 : checkGroup vocabulary level5 level6 5 236 = true := by decide +kernel

set_option maxRecDepth 85000 in
set_option maxHeartbeats 0 in
theorem level6Group237 : checkGroup vocabulary level5 level6 5 237 = true := by decide +kernel

set_option maxRecDepth 85000 in
set_option maxHeartbeats 0 in
theorem level6Group238 : checkGroup vocabulary level5 level6 5 238 = true := by decide +kernel

set_option maxRecDepth 85000 in
set_option maxHeartbeats 0 in
theorem level6Group239 : checkGroup vocabulary level5 level6 5 239 = true := by decide +kernel


set_option maxRecDepth 85000 in
set_option maxHeartbeats 0 in
theorem level6Group240 : checkGroup vocabulary level5 level6 5 240 = true := by decide +kernel

set_option maxRecDepth 85000 in
set_option maxHeartbeats 0 in
theorem level6Group241 : checkGroup vocabulary level5 level6 5 241 = true := by decide +kernel

set_option maxRecDepth 85000 in
set_option maxHeartbeats 0 in
theorem level6Group242 : checkGroup vocabulary level5 level6 5 242 = true := by decide +kernel

set_option maxRecDepth 85000 in
set_option maxHeartbeats 0 in
theorem level6Group243 : checkGroup vocabulary level5 level6 5 243 = true := by decide +kernel

set_option maxRecDepth 85000 in
set_option maxHeartbeats 0 in
theorem level6Group244 : checkGroup vocabulary level5 level6 5 244 = true := by decide +kernel


set_option maxRecDepth 85000 in
set_option maxHeartbeats 0 in
theorem level6Group245 : checkGroup vocabulary level5 level6 5 245 = true := by decide +kernel

set_option maxRecDepth 85000 in
set_option maxHeartbeats 0 in
theorem level6Group246 : checkGroup vocabulary level5 level6 5 246 = true := by decide +kernel

set_option maxRecDepth 85000 in
set_option maxHeartbeats 0 in
theorem level6Group247 : checkGroup vocabulary level5 level6 5 247 = true := by decide +kernel

set_option maxRecDepth 85000 in
set_option maxHeartbeats 0 in
theorem level6Group248 : checkGroup vocabulary level5 level6 5 248 = true := by decide +kernel

set_option maxRecDepth 85000 in
set_option maxHeartbeats 0 in
theorem level6Group249 : checkGroup vocabulary level5 level6 5 249 = true := by decide +kernel


set_option maxRecDepth 85000 in
set_option maxHeartbeats 0 in
theorem level6Group25 : checkGroup vocabulary level5 level6 5 25 = true := by decide +kernel

set_option maxRecDepth 85000 in
set_option maxHeartbeats 0 in
theorem level6Group26 : checkGroup vocabulary level5 level6 5 26 = true := by decide +kernel

set_option maxRecDepth 85000 in
set_option maxHeartbeats 0 in
theorem level6Group27 : checkGroup vocabulary level5 level6 5 27 = true := by decide +kernel

set_option maxRecDepth 85000 in
set_option maxHeartbeats 0 in
theorem level6Group28 : checkGroup vocabulary level5 level6 5 28 = true := by decide +kernel

set_option maxRecDepth 85000 in
set_option maxHeartbeats 0 in
theorem level6Group29 : checkGroup vocabulary level5 level6 5 29 = true := by decide +kernel


set_option maxRecDepth 85000 in
set_option maxHeartbeats 0 in
theorem level6Group250 : checkGroup vocabulary level5 level6 5 250 = true := by decide +kernel

set_option maxRecDepth 85000 in
set_option maxHeartbeats 0 in
theorem level6Group251 : checkGroup vocabulary level5 level6 5 251 = true := by decide +kernel

set_option maxRecDepth 85000 in
set_option maxHeartbeats 0 in
theorem level6Group252 : checkGroup vocabulary level5 level6 5 252 = true := by decide +kernel

set_option maxRecDepth 85000 in
set_option maxHeartbeats 0 in
theorem level6Group253 : checkGroup vocabulary level5 level6 5 253 = true := by decide +kernel

set_option maxRecDepth 85000 in
set_option maxHeartbeats 0 in
theorem level6Group254 : checkGroup vocabulary level5 level6 5 254 = true := by decide +kernel


set_option maxRecDepth 85000 in
set_option maxHeartbeats 0 in
theorem level6Group255 : checkGroup vocabulary level5 level6 5 255 = true := by decide +kernel

set_option maxRecDepth 85000 in
set_option maxHeartbeats 0 in
theorem level6Group256 : checkGroup vocabulary level5 level6 5 256 = true := by decide +kernel

set_option maxRecDepth 85000 in
set_option maxHeartbeats 0 in
theorem level6Group257 : checkGroup vocabulary level5 level6 5 257 = true := by decide +kernel

set_option maxRecDepth 85000 in
set_option maxHeartbeats 0 in
theorem level6Group258 : checkGroup vocabulary level5 level6 5 258 = true := by decide +kernel

set_option maxRecDepth 85000 in
set_option maxHeartbeats 0 in
theorem level6Group259 : checkGroup vocabulary level5 level6 5 259 = true := by decide +kernel


set_option maxRecDepth 85000 in
set_option maxHeartbeats 0 in
theorem level6Group260 : checkGroup vocabulary level5 level6 5 260 = true := by decide +kernel

set_option maxRecDepth 85000 in
set_option maxHeartbeats 0 in
theorem level6Group261 : checkGroup vocabulary level5 level6 5 261 = true := by decide +kernel


set_option maxRecDepth 85000 in
set_option maxHeartbeats 0 in
theorem level6Group30 : checkGroup vocabulary level5 level6 5 30 = true := by decide +kernel

set_option maxRecDepth 85000 in
set_option maxHeartbeats 0 in
theorem level6Group31 : checkGroup vocabulary level5 level6 5 31 = true := by decide +kernel

set_option maxRecDepth 85000 in
set_option maxHeartbeats 0 in
theorem level6Group32 : checkGroup vocabulary level5 level6 5 32 = true := by decide +kernel

set_option maxRecDepth 85000 in
set_option maxHeartbeats 0 in
theorem level6Group33 : checkGroup vocabulary level5 level6 5 33 = true := by decide +kernel

set_option maxRecDepth 85000 in
set_option maxHeartbeats 0 in
theorem level6Group34 : checkGroup vocabulary level5 level6 5 34 = true := by decide +kernel


set_option maxRecDepth 85000 in
set_option maxHeartbeats 0 in
theorem level6Group35 : checkGroup vocabulary level5 level6 5 35 = true := by decide +kernel

set_option maxRecDepth 85000 in
set_option maxHeartbeats 0 in
theorem level6Group36 : checkGroup vocabulary level5 level6 5 36 = true := by decide +kernel

set_option maxRecDepth 85000 in
set_option maxHeartbeats 0 in
theorem level6Group37 : checkGroup vocabulary level5 level6 5 37 = true := by decide +kernel

set_option maxRecDepth 85000 in
set_option maxHeartbeats 0 in
theorem level6Group38 : checkGroup vocabulary level5 level6 5 38 = true := by decide +kernel

set_option maxRecDepth 85000 in
set_option maxHeartbeats 0 in
theorem level6Group39 : checkGroup vocabulary level5 level6 5 39 = true := by decide +kernel


set_option maxRecDepth 85000 in
set_option maxHeartbeats 0 in
theorem level6Group40 : checkGroup vocabulary level5 level6 5 40 = true := by decide +kernel

set_option maxRecDepth 85000 in
set_option maxHeartbeats 0 in
theorem level6Group41 : checkGroup vocabulary level5 level6 5 41 = true := by decide +kernel

set_option maxRecDepth 85000 in
set_option maxHeartbeats 0 in
theorem level6Group42 : checkGroup vocabulary level5 level6 5 42 = true := by decide +kernel

set_option maxRecDepth 85000 in
set_option maxHeartbeats 0 in
theorem level6Group43 : checkGroup vocabulary level5 level6 5 43 = true := by decide +kernel

set_option maxRecDepth 85000 in
set_option maxHeartbeats 0 in
theorem level6Group44 : checkGroup vocabulary level5 level6 5 44 = true := by decide +kernel


set_option maxRecDepth 85000 in
set_option maxHeartbeats 0 in
theorem level6Group45 : checkGroup vocabulary level5 level6 5 45 = true := by decide +kernel

set_option maxRecDepth 85000 in
set_option maxHeartbeats 0 in
theorem level6Group46 : checkGroup vocabulary level5 level6 5 46 = true := by decide +kernel

set_option maxRecDepth 85000 in
set_option maxHeartbeats 0 in
theorem level6Group47 : checkGroup vocabulary level5 level6 5 47 = true := by decide +kernel

set_option maxRecDepth 85000 in
set_option maxHeartbeats 0 in
theorem level6Group48 : checkGroup vocabulary level5 level6 5 48 = true := by decide +kernel

set_option maxRecDepth 85000 in
set_option maxHeartbeats 0 in
theorem level6Group49 : checkGroup vocabulary level5 level6 5 49 = true := by decide +kernel


set_option maxRecDepth 85000 in
set_option maxHeartbeats 0 in
theorem level7Group0 : checkGroup vocabulary level6 level7 6 0 = true := by decide +kernel

set_option maxRecDepth 85000 in
set_option maxHeartbeats 0 in
theorem level7Group1 : checkGroup vocabulary level6 level7 6 1 = true := by decide +kernel

set_option maxRecDepth 85000 in
set_option maxHeartbeats 0 in
theorem level7Group2 : checkGroup vocabulary level6 level7 6 2 = true := by decide +kernel

set_option maxRecDepth 85000 in
set_option maxHeartbeats 0 in
theorem level7Group3 : checkGroup vocabulary level6 level7 6 3 = true := by decide +kernel

set_option maxRecDepth 85000 in
set_option maxHeartbeats 0 in
theorem level7Group4 : checkGroup vocabulary level6 level7 6 4 = true := by decide +kernel


set_option maxRecDepth 85000 in
set_option maxHeartbeats 0 in
theorem level7Group5 : checkGroup vocabulary level6 level7 6 5 = true := by decide +kernel

set_option maxRecDepth 85000 in
set_option maxHeartbeats 0 in
theorem level7Group6 : checkGroup vocabulary level6 level7 6 6 = true := by decide +kernel

set_option maxRecDepth 85000 in
set_option maxHeartbeats 0 in
theorem level7Group7 : checkGroup vocabulary level6 level7 6 7 = true := by decide +kernel

set_option maxRecDepth 85000 in
set_option maxHeartbeats 0 in
theorem level7Group8 : checkGroup vocabulary level6 level7 6 8 = true := by decide +kernel

set_option maxRecDepth 85000 in
set_option maxHeartbeats 0 in
theorem level7Group9 : checkGroup vocabulary level6 level7 6 9 = true := by decide +kernel


set_option maxRecDepth 85000 in
set_option maxHeartbeats 0 in
theorem level7Group50 : checkGroup vocabulary level6 level7 6 50 = true := by decide +kernel

set_option maxRecDepth 85000 in
set_option maxHeartbeats 0 in
theorem level7Group51 : checkGroup vocabulary level6 level7 6 51 = true := by decide +kernel

set_option maxRecDepth 85000 in
set_option maxHeartbeats 0 in
theorem level7Group52 : checkGroup vocabulary level6 level7 6 52 = true := by decide +kernel

set_option maxRecDepth 85000 in
set_option maxHeartbeats 0 in
theorem level7Group53 : checkGroup vocabulary level6 level7 6 53 = true := by decide +kernel

set_option maxRecDepth 85000 in
set_option maxHeartbeats 0 in
theorem level7Group54 : checkGroup vocabulary level6 level7 6 54 = true := by decide +kernel


set_option maxRecDepth 85000 in
set_option maxHeartbeats 0 in
theorem level7Group55 : checkGroup vocabulary level6 level7 6 55 = true := by decide +kernel

set_option maxRecDepth 85000 in
set_option maxHeartbeats 0 in
theorem level7Group56 : checkGroup vocabulary level6 level7 6 56 = true := by decide +kernel

set_option maxRecDepth 85000 in
set_option maxHeartbeats 0 in
theorem level7Group57 : checkGroup vocabulary level6 level7 6 57 = true := by decide +kernel

set_option maxRecDepth 85000 in
set_option maxHeartbeats 0 in
theorem level7Group58 : checkGroup vocabulary level6 level7 6 58 = true := by decide +kernel

set_option maxRecDepth 85000 in
set_option maxHeartbeats 0 in
theorem level7Group59 : checkGroup vocabulary level6 level7 6 59 = true := by decide +kernel


set_option maxRecDepth 85000 in
set_option maxHeartbeats 0 in
theorem level7Group60 : checkGroup vocabulary level6 level7 6 60 = true := by decide +kernel

set_option maxRecDepth 85000 in
set_option maxHeartbeats 0 in
theorem level7Group61 : checkGroup vocabulary level6 level7 6 61 = true := by decide +kernel

set_option maxRecDepth 85000 in
set_option maxHeartbeats 0 in
theorem level7Group62 : checkGroup vocabulary level6 level7 6 62 = true := by decide +kernel

set_option maxRecDepth 85000 in
set_option maxHeartbeats 0 in
theorem level7Group63 : checkGroup vocabulary level6 level7 6 63 = true := by decide +kernel

set_option maxRecDepth 85000 in
set_option maxHeartbeats 0 in
theorem level7Group64 : checkGroup vocabulary level6 level7 6 64 = true := by decide +kernel


set_option maxRecDepth 85000 in
set_option maxHeartbeats 0 in
theorem level7Group65 : checkGroup vocabulary level6 level7 6 65 = true := by decide +kernel

set_option maxRecDepth 85000 in
set_option maxHeartbeats 0 in
theorem level7Group66 : checkGroup vocabulary level6 level7 6 66 = true := by decide +kernel

set_option maxRecDepth 85000 in
set_option maxHeartbeats 0 in
theorem level7Group67 : checkGroup vocabulary level6 level7 6 67 = true := by decide +kernel

set_option maxRecDepth 85000 in
set_option maxHeartbeats 0 in
theorem level7Group68 : checkGroup vocabulary level6 level7 6 68 = true := by decide +kernel

set_option maxRecDepth 85000 in
set_option maxHeartbeats 0 in
theorem level7Group69 : checkGroup vocabulary level6 level7 6 69 = true := by decide +kernel


set_option maxRecDepth 85000 in
set_option maxHeartbeats 0 in
theorem level7Group70 : checkGroup vocabulary level6 level7 6 70 = true := by decide +kernel

set_option maxRecDepth 85000 in
set_option maxHeartbeats 0 in
theorem level7Group71 : checkGroup vocabulary level6 level7 6 71 = true := by decide +kernel

set_option maxRecDepth 85000 in
set_option maxHeartbeats 0 in
theorem level7Group72 : checkGroup vocabulary level6 level7 6 72 = true := by decide +kernel

set_option maxRecDepth 85000 in
set_option maxHeartbeats 0 in
theorem level7Group73 : checkGroup vocabulary level6 level7 6 73 = true := by decide +kernel

set_option maxRecDepth 85000 in
set_option maxHeartbeats 0 in
theorem level7Group74 : checkGroup vocabulary level6 level7 6 74 = true := by decide +kernel


set_option maxRecDepth 85000 in
set_option maxHeartbeats 0 in
theorem level7Group75 : checkGroup vocabulary level6 level7 6 75 = true := by decide +kernel

set_option maxRecDepth 85000 in
set_option maxHeartbeats 0 in
theorem level7Group76 : checkGroup vocabulary level6 level7 6 76 = true := by decide +kernel

set_option maxRecDepth 85000 in
set_option maxHeartbeats 0 in
theorem level7Group77 : checkGroup vocabulary level6 level7 6 77 = true := by decide +kernel

set_option maxRecDepth 85000 in
set_option maxHeartbeats 0 in
theorem level7Group78 : checkGroup vocabulary level6 level7 6 78 = true := by decide +kernel

set_option maxRecDepth 85000 in
set_option maxHeartbeats 0 in
theorem level7Group79 : checkGroup vocabulary level6 level7 6 79 = true := by decide +kernel


set_option maxRecDepth 85000 in
set_option maxHeartbeats 0 in
theorem level7Group80 : checkGroup vocabulary level6 level7 6 80 = true := by decide +kernel

set_option maxRecDepth 85000 in
set_option maxHeartbeats 0 in
theorem level7Group81 : checkGroup vocabulary level6 level7 6 81 = true := by decide +kernel

set_option maxRecDepth 85000 in
set_option maxHeartbeats 0 in
theorem level7Group82 : checkGroup vocabulary level6 level7 6 82 = true := by decide +kernel

set_option maxRecDepth 85000 in
set_option maxHeartbeats 0 in
theorem level7Group83 : checkGroup vocabulary level6 level7 6 83 = true := by decide +kernel

set_option maxRecDepth 85000 in
set_option maxHeartbeats 0 in
theorem level7Group84 : checkGroup vocabulary level6 level7 6 84 = true := by decide +kernel


set_option maxRecDepth 85000 in
set_option maxHeartbeats 0 in
theorem level7Group85 : checkGroup vocabulary level6 level7 6 85 = true := by decide +kernel

set_option maxRecDepth 85000 in
set_option maxHeartbeats 0 in
theorem level7Group86 : checkGroup vocabulary level6 level7 6 86 = true := by decide +kernel

set_option maxRecDepth 85000 in
set_option maxHeartbeats 0 in
theorem level7Group87 : checkGroup vocabulary level6 level7 6 87 = true := by decide +kernel

set_option maxRecDepth 85000 in
set_option maxHeartbeats 0 in
theorem level7Group88 : checkGroup vocabulary level6 level7 6 88 = true := by decide +kernel

set_option maxRecDepth 85000 in
set_option maxHeartbeats 0 in
theorem level7Group89 : checkGroup vocabulary level6 level7 6 89 = true := by decide +kernel


set_option maxRecDepth 85000 in
set_option maxHeartbeats 0 in
theorem level7Group90 : checkGroup vocabulary level6 level7 6 90 = true := by decide +kernel

set_option maxRecDepth 85000 in
set_option maxHeartbeats 0 in
theorem level7Group91 : checkGroup vocabulary level6 level7 6 91 = true := by decide +kernel

set_option maxRecDepth 85000 in
set_option maxHeartbeats 0 in
theorem level7Group92 : checkGroup vocabulary level6 level7 6 92 = true := by decide +kernel

set_option maxRecDepth 85000 in
set_option maxHeartbeats 0 in
theorem level7Group93 : checkGroup vocabulary level6 level7 6 93 = true := by decide +kernel

set_option maxRecDepth 85000 in
set_option maxHeartbeats 0 in
theorem level7Group94 : checkGroup vocabulary level6 level7 6 94 = true := by decide +kernel


set_option maxRecDepth 85000 in
set_option maxHeartbeats 0 in
theorem level7Group95 : checkGroup vocabulary level6 level7 6 95 = true := by decide +kernel

set_option maxRecDepth 85000 in
set_option maxHeartbeats 0 in
theorem level7Group96 : checkGroup vocabulary level6 level7 6 96 = true := by decide +kernel

set_option maxRecDepth 85000 in
set_option maxHeartbeats 0 in
theorem level7Group97 : checkGroup vocabulary level6 level7 6 97 = true := by decide +kernel

set_option maxRecDepth 85000 in
set_option maxHeartbeats 0 in
theorem level7Group98 : checkGroup vocabulary level6 level7 6 98 = true := by decide +kernel

set_option maxRecDepth 85000 in
set_option maxHeartbeats 0 in
theorem level7Group99 : checkGroup vocabulary level6 level7 6 99 = true := by decide +kernel


set_option maxRecDepth 85000 in
set_option maxHeartbeats 0 in
theorem level7Group10 : checkGroup vocabulary level6 level7 6 10 = true := by decide +kernel

set_option maxRecDepth 85000 in
set_option maxHeartbeats 0 in
theorem level7Group11 : checkGroup vocabulary level6 level7 6 11 = true := by decide +kernel

set_option maxRecDepth 85000 in
set_option maxHeartbeats 0 in
theorem level7Group12 : checkGroup vocabulary level6 level7 6 12 = true := by decide +kernel

set_option maxRecDepth 85000 in
set_option maxHeartbeats 0 in
theorem level7Group13 : checkGroup vocabulary level6 level7 6 13 = true := by decide +kernel

set_option maxRecDepth 85000 in
set_option maxHeartbeats 0 in
theorem level7Group14 : checkGroup vocabulary level6 level7 6 14 = true := by decide +kernel


set_option maxRecDepth 85000 in
set_option maxHeartbeats 0 in
theorem level7Group100 : checkGroup vocabulary level6 level7 6 100 = true := by decide +kernel

set_option maxRecDepth 85000 in
set_option maxHeartbeats 0 in
theorem level7Group101 : checkGroup vocabulary level6 level7 6 101 = true := by decide +kernel

set_option maxRecDepth 85000 in
set_option maxHeartbeats 0 in
theorem level7Group102 : checkGroup vocabulary level6 level7 6 102 = true := by decide +kernel

set_option maxRecDepth 85000 in
set_option maxHeartbeats 0 in
theorem level7Group103 : checkGroup vocabulary level6 level7 6 103 = true := by decide +kernel

set_option maxRecDepth 85000 in
set_option maxHeartbeats 0 in
theorem level7Group104 : checkGroup vocabulary level6 level7 6 104 = true := by decide +kernel


set_option maxRecDepth 85000 in
set_option maxHeartbeats 0 in
theorem level7Group105 : checkGroup vocabulary level6 level7 6 105 = true := by decide +kernel

set_option maxRecDepth 85000 in
set_option maxHeartbeats 0 in
theorem level7Group106 : checkGroup vocabulary level6 level7 6 106 = true := by decide +kernel

set_option maxRecDepth 85000 in
set_option maxHeartbeats 0 in
theorem level7Group107 : checkGroup vocabulary level6 level7 6 107 = true := by decide +kernel

set_option maxRecDepth 85000 in
set_option maxHeartbeats 0 in
theorem level7Group108 : checkGroup vocabulary level6 level7 6 108 = true := by decide +kernel

set_option maxRecDepth 85000 in
set_option maxHeartbeats 0 in
theorem level7Group109 : checkGroup vocabulary level6 level7 6 109 = true := by decide +kernel


set_option maxRecDepth 85000 in
set_option maxHeartbeats 0 in
theorem level7Group110 : checkGroup vocabulary level6 level7 6 110 = true := by decide +kernel

set_option maxRecDepth 85000 in
set_option maxHeartbeats 0 in
theorem level7Group111 : checkGroup vocabulary level6 level7 6 111 = true := by decide +kernel

set_option maxRecDepth 85000 in
set_option maxHeartbeats 0 in
theorem level7Group112 : checkGroup vocabulary level6 level7 6 112 = true := by decide +kernel

set_option maxRecDepth 85000 in
set_option maxHeartbeats 0 in
theorem level7Group113 : checkGroup vocabulary level6 level7 6 113 = true := by decide +kernel

set_option maxRecDepth 85000 in
set_option maxHeartbeats 0 in
theorem level7Group114 : checkGroup vocabulary level6 level7 6 114 = true := by decide +kernel


set_option maxRecDepth 85000 in
set_option maxHeartbeats 0 in
theorem level7Group115 : checkGroup vocabulary level6 level7 6 115 = true := by decide +kernel

set_option maxRecDepth 85000 in
set_option maxHeartbeats 0 in
theorem level7Group116 : checkGroup vocabulary level6 level7 6 116 = true := by decide +kernel

set_option maxRecDepth 85000 in
set_option maxHeartbeats 0 in
theorem level7Group117 : checkGroup vocabulary level6 level7 6 117 = true := by decide +kernel

set_option maxRecDepth 85000 in
set_option maxHeartbeats 0 in
theorem level7Group118 : checkGroup vocabulary level6 level7 6 118 = true := by decide +kernel

set_option maxRecDepth 85000 in
set_option maxHeartbeats 0 in
theorem level7Group119 : checkGroup vocabulary level6 level7 6 119 = true := by decide +kernel


set_option maxRecDepth 85000 in
set_option maxHeartbeats 0 in
theorem level7Group15 : checkGroup vocabulary level6 level7 6 15 = true := by decide +kernel

set_option maxRecDepth 85000 in
set_option maxHeartbeats 0 in
theorem level7Group16 : checkGroup vocabulary level6 level7 6 16 = true := by decide +kernel

set_option maxRecDepth 85000 in
set_option maxHeartbeats 0 in
theorem level7Group17 : checkGroup vocabulary level6 level7 6 17 = true := by decide +kernel

set_option maxRecDepth 85000 in
set_option maxHeartbeats 0 in
theorem level7Group18 : checkGroup vocabulary level6 level7 6 18 = true := by decide +kernel

set_option maxRecDepth 85000 in
set_option maxHeartbeats 0 in
theorem level7Group19 : checkGroup vocabulary level6 level7 6 19 = true := by decide +kernel


set_option maxRecDepth 85000 in
set_option maxHeartbeats 0 in
theorem level7Group20 : checkGroup vocabulary level6 level7 6 20 = true := by decide +kernel

set_option maxRecDepth 85000 in
set_option maxHeartbeats 0 in
theorem level7Group21 : checkGroup vocabulary level6 level7 6 21 = true := by decide +kernel

set_option maxRecDepth 85000 in
set_option maxHeartbeats 0 in
theorem level7Group22 : checkGroup vocabulary level6 level7 6 22 = true := by decide +kernel

set_option maxRecDepth 85000 in
set_option maxHeartbeats 0 in
theorem level7Group23 : checkGroup vocabulary level6 level7 6 23 = true := by decide +kernel

set_option maxRecDepth 85000 in
set_option maxHeartbeats 0 in
theorem level7Group24 : checkGroup vocabulary level6 level7 6 24 = true := by decide +kernel


set_option maxRecDepth 85000 in
set_option maxHeartbeats 0 in
theorem level7Group25 : checkGroup vocabulary level6 level7 6 25 = true := by decide +kernel

set_option maxRecDepth 85000 in
set_option maxHeartbeats 0 in
theorem level7Group26 : checkGroup vocabulary level6 level7 6 26 = true := by decide +kernel

set_option maxRecDepth 85000 in
set_option maxHeartbeats 0 in
theorem level7Group27 : checkGroup vocabulary level6 level7 6 27 = true := by decide +kernel

set_option maxRecDepth 85000 in
set_option maxHeartbeats 0 in
theorem level7Group28 : checkGroup vocabulary level6 level7 6 28 = true := by decide +kernel

set_option maxRecDepth 85000 in
set_option maxHeartbeats 0 in
theorem level7Group29 : checkGroup vocabulary level6 level7 6 29 = true := by decide +kernel


set_option maxRecDepth 85000 in
set_option maxHeartbeats 0 in
theorem level7Group30 : checkGroup vocabulary level6 level7 6 30 = true := by decide +kernel

set_option maxRecDepth 85000 in
set_option maxHeartbeats 0 in
theorem level7Group31 : checkGroup vocabulary level6 level7 6 31 = true := by decide +kernel

set_option maxRecDepth 85000 in
set_option maxHeartbeats 0 in
theorem level7Group32 : checkGroup vocabulary level6 level7 6 32 = true := by decide +kernel

set_option maxRecDepth 85000 in
set_option maxHeartbeats 0 in
theorem level7Group33 : checkGroup vocabulary level6 level7 6 33 = true := by decide +kernel

set_option maxRecDepth 85000 in
set_option maxHeartbeats 0 in
theorem level7Group34 : checkGroup vocabulary level6 level7 6 34 = true := by decide +kernel


set_option maxRecDepth 85000 in
set_option maxHeartbeats 0 in
theorem level7Group35 : checkGroup vocabulary level6 level7 6 35 = true := by decide +kernel

set_option maxRecDepth 85000 in
set_option maxHeartbeats 0 in
theorem level7Group36 : checkGroup vocabulary level6 level7 6 36 = true := by decide +kernel

set_option maxRecDepth 85000 in
set_option maxHeartbeats 0 in
theorem level7Group37 : checkGroup vocabulary level6 level7 6 37 = true := by decide +kernel

set_option maxRecDepth 85000 in
set_option maxHeartbeats 0 in
theorem level7Group38 : checkGroup vocabulary level6 level7 6 38 = true := by decide +kernel

set_option maxRecDepth 85000 in
set_option maxHeartbeats 0 in
theorem level7Group39 : checkGroup vocabulary level6 level7 6 39 = true := by decide +kernel


set_option maxRecDepth 85000 in
set_option maxHeartbeats 0 in
theorem level7Group40 : checkGroup vocabulary level6 level7 6 40 = true := by decide +kernel

set_option maxRecDepth 85000 in
set_option maxHeartbeats 0 in
theorem level7Group41 : checkGroup vocabulary level6 level7 6 41 = true := by decide +kernel

set_option maxRecDepth 85000 in
set_option maxHeartbeats 0 in
theorem level7Group42 : checkGroup vocabulary level6 level7 6 42 = true := by decide +kernel

set_option maxRecDepth 85000 in
set_option maxHeartbeats 0 in
theorem level7Group43 : checkGroup vocabulary level6 level7 6 43 = true := by decide +kernel

set_option maxRecDepth 85000 in
set_option maxHeartbeats 0 in
theorem level7Group44 : checkGroup vocabulary level6 level7 6 44 = true := by decide +kernel


set_option maxRecDepth 85000 in
set_option maxHeartbeats 0 in
theorem level7Group45 : checkGroup vocabulary level6 level7 6 45 = true := by decide +kernel

set_option maxRecDepth 85000 in
set_option maxHeartbeats 0 in
theorem level7Group46 : checkGroup vocabulary level6 level7 6 46 = true := by decide +kernel

set_option maxRecDepth 85000 in
set_option maxHeartbeats 0 in
theorem level7Group47 : checkGroup vocabulary level6 level7 6 47 = true := by decide +kernel

set_option maxRecDepth 85000 in
set_option maxHeartbeats 0 in
theorem level7Group48 : checkGroup vocabulary level6 level7 6 48 = true := by decide +kernel

set_option maxRecDepth 85000 in
set_option maxHeartbeats 0 in
theorem level7Group49 : checkGroup vocabulary level6 level7 6 49 = true := by decide +kernel


set_option maxRecDepth 85000 in
set_option maxHeartbeats 0 in
theorem level8Group0 : checkGroup vocabulary level7 level8 7 0 = true := by decide +kernel

set_option maxRecDepth 85000 in
set_option maxHeartbeats 0 in
theorem level8Group1 : checkGroup vocabulary level7 level8 7 1 = true := by decide +kernel

set_option maxRecDepth 85000 in
set_option maxHeartbeats 0 in
theorem level8Group2 : checkGroup vocabulary level7 level8 7 2 = true := by decide +kernel

set_option maxRecDepth 85000 in
set_option maxHeartbeats 0 in
theorem level8Group3 : checkGroup vocabulary level7 level8 7 3 = true := by decide +kernel

set_option maxRecDepth 85000 in
set_option maxHeartbeats 0 in
theorem level8Group4 : checkGroup vocabulary level7 level8 7 4 = true := by decide +kernel


set_option maxRecDepth 85000 in
set_option maxHeartbeats 0 in
theorem level9Group0 : checkGroup vocabulary level8 level9 8 0 = true := by decide +kernel

end WheelChecks120584

namespace WheelFinished120584
open WheelSearch120584 FastWheelBasis120584 BucketWheel120584
  WheelCertificate120584 WheelData120584 WheelChecks120584

set_option maxRecDepth 85000 in
set_option maxHeartbeats 0 in
theorem sound4 : ∀ j ws, lookup vocabulary level4 j = some ws → Refutes 4 ws := by
  apply groupsSound vocabulary emptyTable level4 3 (emptySound vocabulary 3)
  intro j
  fin_cases j
  · exact level4Group0
  · exact level4Group1
  · exact level4Group2

set_option maxRecDepth 85000 in
set_option maxHeartbeats 0 in
theorem sound5 : ∀ j ws, lookup vocabulary level5 j = some ws → Refutes 5 ws := by
  apply groupsSound vocabulary level4 level5 4 (sound4)
  intro j
  fin_cases j
  · exact level5Group0
  · exact level5Group1
  · exact level5Group2
  · exact level5Group3
  · exact level5Group4
  · exact level5Group5
  · exact level5Group6
  · exact level5Group7
  · exact level5Group8
  · exact level5Group9
  · exact level5Group10
  · exact level5Group11
  · exact level5Group12
  · exact level5Group13
  · exact level5Group14
  · exact level5Group15
  · exact level5Group16
  · exact level5Group17
  · exact level5Group18
  · exact level5Group19
  · exact level5Group20
  · exact level5Group21
  · exact level5Group22
  · exact level5Group23
  · exact level5Group24
  · exact level5Group25
  · exact level5Group26
  · exact level5Group27
  · exact level5Group28
  · exact level5Group29
  · exact level5Group30
  · exact level5Group31
  · exact level5Group32
  · exact level5Group33
  · exact level5Group34
  · exact level5Group35
  · exact level5Group36
  · exact level5Group37
  · exact level5Group38
  · exact level5Group39
  · exact level5Group40
  · exact level5Group41
  · exact level5Group42
  · exact level5Group43
  · exact level5Group44
  · exact level5Group45
  · exact level5Group46
  · exact level5Group47
  · exact level5Group48
  · exact level5Group49
  · exact level5Group50
  · exact level5Group51
  · exact level5Group52
  · exact level5Group53
  · exact level5Group54
  · exact level5Group55
  · exact level5Group56
  · exact level5Group57
  · exact level5Group58
  · exact level5Group59
  · exact level5Group60
  · exact level5Group61
  · exact level5Group62
  · exact level5Group63
  · exact level5Group64
  · exact level5Group65
  · exact level5Group66
  · exact level5Group67
  · exact level5Group68
  · exact level5Group69
  · exact level5Group70
  · exact level5Group71
  · exact level5Group72
  · exact level5Group73
  · exact level5Group74
  · exact level5Group75
  · exact level5Group76
  · exact level5Group77
  · exact level5Group78
  · exact level5Group79
  · exact level5Group80
  · exact level5Group81
  · exact level5Group82
  · exact level5Group83
  · exact level5Group84
  · exact level5Group85
  · exact level5Group86
  · exact level5Group87
  · exact level5Group88
  · exact level5Group89
  · exact level5Group90
  · exact level5Group91
  · exact level5Group92
  · exact level5Group93
  · exact level5Group94
  · exact level5Group95
  · exact level5Group96
  · exact level5Group97
  · exact level5Group98
  · exact level5Group99
  · exact level5Group100
  · exact level5Group101
  · exact level5Group102
  · exact level5Group103
  · exact level5Group104
  · exact level5Group105

set_option maxRecDepth 85000 in
set_option maxHeartbeats 0 in
theorem sound6 : ∀ j ws, lookup vocabulary level6 j = some ws → Refutes 6 ws := by
  apply groupsSound vocabulary level5 level6 5 (sound5)
  intro j
  fin_cases j
  · exact level6Group0
  · exact level6Group1
  · exact level6Group2
  · exact level6Group3
  · exact level6Group4
  · exact level6Group5
  · exact level6Group6
  · exact level6Group7
  · exact level6Group8
  · exact level6Group9
  · exact level6Group10
  · exact level6Group11
  · exact level6Group12
  · exact level6Group13
  · exact level6Group14
  · exact level6Group15
  · exact level6Group16
  · exact level6Group17
  · exact level6Group18
  · exact level6Group19
  · exact level6Group20
  · exact level6Group21
  · exact level6Group22
  · exact level6Group23
  · exact level6Group24
  · exact level6Group25
  · exact level6Group26
  · exact level6Group27
  · exact level6Group28
  · exact level6Group29
  · exact level6Group30
  · exact level6Group31
  · exact level6Group32
  · exact level6Group33
  · exact level6Group34
  · exact level6Group35
  · exact level6Group36
  · exact level6Group37
  · exact level6Group38
  · exact level6Group39
  · exact level6Group40
  · exact level6Group41
  · exact level6Group42
  · exact level6Group43
  · exact level6Group44
  · exact level6Group45
  · exact level6Group46
  · exact level6Group47
  · exact level6Group48
  · exact level6Group49
  · exact level6Group50
  · exact level6Group51
  · exact level6Group52
  · exact level6Group53
  · exact level6Group54
  · exact level6Group55
  · exact level6Group56
  · exact level6Group57
  · exact level6Group58
  · exact level6Group59
  · exact level6Group60
  · exact level6Group61
  · exact level6Group62
  · exact level6Group63
  · exact level6Group64
  · exact level6Group65
  · exact level6Group66
  · exact level6Group67
  · exact level6Group68
  · exact level6Group69
  · exact level6Group70
  · exact level6Group71
  · exact level6Group72
  · exact level6Group73
  · exact level6Group74
  · exact level6Group75
  · exact level6Group76
  · exact level6Group77
  · exact level6Group78
  · exact level6Group79
  · exact level6Group80
  · exact level6Group81
  · exact level6Group82
  · exact level6Group83
  · exact level6Group84
  · exact level6Group85
  · exact level6Group86
  · exact level6Group87
  · exact level6Group88
  · exact level6Group89
  · exact level6Group90
  · exact level6Group91
  · exact level6Group92
  · exact level6Group93
  · exact level6Group94
  · exact level6Group95
  · exact level6Group96
  · exact level6Group97
  · exact level6Group98
  · exact level6Group99
  · exact level6Group100
  · exact level6Group101
  · exact level6Group102
  · exact level6Group103
  · exact level6Group104
  · exact level6Group105
  · exact level6Group106
  · exact level6Group107
  · exact level6Group108
  · exact level6Group109
  · exact level6Group110
  · exact level6Group111
  · exact level6Group112
  · exact level6Group113
  · exact level6Group114
  · exact level6Group115
  · exact level6Group116
  · exact level6Group117
  · exact level6Group118
  · exact level6Group119
  · exact level6Group120
  · exact level6Group121
  · exact level6Group122
  · exact level6Group123
  · exact level6Group124
  · exact level6Group125
  · exact level6Group126
  · exact level6Group127
  · exact level6Group128
  · exact level6Group129
  · exact level6Group130
  · exact level6Group131
  · exact level6Group132
  · exact level6Group133
  · exact level6Group134
  · exact level6Group135
  · exact level6Group136
  · exact level6Group137
  · exact level6Group138
  · exact level6Group139
  · exact level6Group140
  · exact level6Group141
  · exact level6Group142
  · exact level6Group143
  · exact level6Group144
  · exact level6Group145
  · exact level6Group146
  · exact level6Group147
  · exact level6Group148
  · exact level6Group149
  · exact level6Group150
  · exact level6Group151
  · exact level6Group152
  · exact level6Group153
  · exact level6Group154
  · exact level6Group155
  · exact level6Group156
  · exact level6Group157
  · exact level6Group158
  · exact level6Group159
  · exact level6Group160
  · exact level6Group161
  · exact level6Group162
  · exact level6Group163
  · exact level6Group164
  · exact level6Group165
  · exact level6Group166
  · exact level6Group167
  · exact level6Group168
  · exact level6Group169
  · exact level6Group170
  · exact level6Group171
  · exact level6Group172
  · exact level6Group173
  · exact level6Group174
  · exact level6Group175
  · exact level6Group176
  · exact level6Group177
  · exact level6Group178
  · exact level6Group179
  · exact level6Group180
  · exact level6Group181
  · exact level6Group182
  · exact level6Group183
  · exact level6Group184
  · exact level6Group185
  · exact level6Group186
  · exact level6Group187
  · exact level6Group188
  · exact level6Group189
  · exact level6Group190
  · exact level6Group191
  · exact level6Group192
  · exact level6Group193
  · exact level6Group194
  · exact level6Group195
  · exact level6Group196
  · exact level6Group197
  · exact level6Group198
  · exact level6Group199
  · exact level6Group200
  · exact level6Group201
  · exact level6Group202
  · exact level6Group203
  · exact level6Group204
  · exact level6Group205
  · exact level6Group206
  · exact level6Group207
  · exact level6Group208
  · exact level6Group209
  · exact level6Group210
  · exact level6Group211
  · exact level6Group212
  · exact level6Group213
  · exact level6Group214
  · exact level6Group215
  · exact level6Group216
  · exact level6Group217
  · exact level6Group218
  · exact level6Group219
  · exact level6Group220
  · exact level6Group221
  · exact level6Group222
  · exact level6Group223
  · exact level6Group224
  · exact level6Group225
  · exact level6Group226
  · exact level6Group227
  · exact level6Group228
  · exact level6Group229
  · exact level6Group230
  · exact level6Group231
  · exact level6Group232
  · exact level6Group233
  · exact level6Group234
  · exact level6Group235
  · exact level6Group236
  · exact level6Group237
  · exact level6Group238
  · exact level6Group239
  · exact level6Group240
  · exact level6Group241
  · exact level6Group242
  · exact level6Group243
  · exact level6Group244
  · exact level6Group245
  · exact level6Group246
  · exact level6Group247
  · exact level6Group248
  · exact level6Group249
  · exact level6Group250
  · exact level6Group251
  · exact level6Group252
  · exact level6Group253
  · exact level6Group254
  · exact level6Group255
  · exact level6Group256
  · exact level6Group257
  · exact level6Group258
  · exact level6Group259
  · exact level6Group260
  · exact level6Group261

set_option maxRecDepth 85000 in
set_option maxHeartbeats 0 in
theorem sound7 : ∀ j ws, lookup vocabulary level7 j = some ws → Refutes 7 ws := by
  apply groupsSound vocabulary level6 level7 6 (sound6)
  intro j
  fin_cases j
  · exact level7Group0
  · exact level7Group1
  · exact level7Group2
  · exact level7Group3
  · exact level7Group4
  · exact level7Group5
  · exact level7Group6
  · exact level7Group7
  · exact level7Group8
  · exact level7Group9
  · exact level7Group10
  · exact level7Group11
  · exact level7Group12
  · exact level7Group13
  · exact level7Group14
  · exact level7Group15
  · exact level7Group16
  · exact level7Group17
  · exact level7Group18
  · exact level7Group19
  · exact level7Group20
  · exact level7Group21
  · exact level7Group22
  · exact level7Group23
  · exact level7Group24
  · exact level7Group25
  · exact level7Group26
  · exact level7Group27
  · exact level7Group28
  · exact level7Group29
  · exact level7Group30
  · exact level7Group31
  · exact level7Group32
  · exact level7Group33
  · exact level7Group34
  · exact level7Group35
  · exact level7Group36
  · exact level7Group37
  · exact level7Group38
  · exact level7Group39
  · exact level7Group40
  · exact level7Group41
  · exact level7Group42
  · exact level7Group43
  · exact level7Group44
  · exact level7Group45
  · exact level7Group46
  · exact level7Group47
  · exact level7Group48
  · exact level7Group49
  · exact level7Group50
  · exact level7Group51
  · exact level7Group52
  · exact level7Group53
  · exact level7Group54
  · exact level7Group55
  · exact level7Group56
  · exact level7Group57
  · exact level7Group58
  · exact level7Group59
  · exact level7Group60
  · exact level7Group61
  · exact level7Group62
  · exact level7Group63
  · exact level7Group64
  · exact level7Group65
  · exact level7Group66
  · exact level7Group67
  · exact level7Group68
  · exact level7Group69
  · exact level7Group70
  · exact level7Group71
  · exact level7Group72
  · exact level7Group73
  · exact level7Group74
  · exact level7Group75
  · exact level7Group76
  · exact level7Group77
  · exact level7Group78
  · exact level7Group79
  · exact level7Group80
  · exact level7Group81
  · exact level7Group82
  · exact level7Group83
  · exact level7Group84
  · exact level7Group85
  · exact level7Group86
  · exact level7Group87
  · exact level7Group88
  · exact level7Group89
  · exact level7Group90
  · exact level7Group91
  · exact level7Group92
  · exact level7Group93
  · exact level7Group94
  · exact level7Group95
  · exact level7Group96
  · exact level7Group97
  · exact level7Group98
  · exact level7Group99
  · exact level7Group100
  · exact level7Group101
  · exact level7Group102
  · exact level7Group103
  · exact level7Group104
  · exact level7Group105
  · exact level7Group106
  · exact level7Group107
  · exact level7Group108
  · exact level7Group109
  · exact level7Group110
  · exact level7Group111
  · exact level7Group112
  · exact level7Group113
  · exact level7Group114
  · exact level7Group115
  · exact level7Group116
  · exact level7Group117
  · exact level7Group118
  · exact level7Group119

set_option maxRecDepth 85000 in
set_option maxHeartbeats 0 in
theorem sound8 : ∀ j ws, lookup vocabulary level8 j = some ws → Refutes 8 ws := by
  apply groupsSound vocabulary level7 level8 7 (sound7)
  intro j
  fin_cases j
  · exact level8Group0
  · exact level8Group1
  · exact level8Group2
  · exact level8Group3
  · exact level8Group4

set_option maxRecDepth 85000 in
set_option maxHeartbeats 0 in
theorem sound9 : ∀ j ws, lookup vocabulary level9 j = some ws → Refutes 9 ws := by
  apply groupsSound vocabulary level8 level9 8 (sound8)
  intro j
  fin_cases j
  · exact level9Group0

theorem roots : Refutes 9 inputs :=
  sound9 0 inputs (by decide +kernel)

theorem allCandidates : candidates 9 inputs = [inputs] := by decide +kernel

theorem excluded (w : W) (polarity : w = goal ∨ w = ~~~goal) :
    ¬ build basicOps w 9 inputs.toFinset := by
  intro proof
  obtain ⟨s, sub, hl⟩ := compress proof
  let ws := inputs.filter (· ∈ s)
  have setEq : ws.toFinset = s := by
    ext a
    simp only [ws, List.mem_toFinset, List.mem_filter, decide_eq_true_eq, and_iff_right_iff_imp]
    exact fun hw => List.mem_toFinset.mp (sub hw)
  have nd : ws.Nodup := (by decide +kernel : inputs.Nodup).filter _
  have h : live basicOps w 9 ws.toFinset := setEq.symm ▸ hl
  have size := live_card h
  rw [List.toFinset_card_of_nodup nd] at size
  have member : ws ∈ candidates 9 inputs := List.mem_filter.mpr
    ⟨List.mem_sublists.mpr (List.filter_sublist ..), by simp [size, cuts_full polarity h, nd]⟩
  rw [allCandidates] at member
  have same := List.mem_singleton.mp member
  exact roots w polarity (same ▸ h)

end WheelFinished120584
end PEqualNP.Outside.L_meta_120584

open PEqualNP.Outside.L_meta_120584 in
theorem PEqualNP.Outside.L_meta_120584 : (∀ (gates : List PEqualNP.CircuitLowerBounds.Gate) (o : ℕ), (∀ g ∈ gates, (g.op = PEqualNP.CircuitLowerBounds.GateOp.and ∨ g.op = PEqualNP.CircuitLowerBounds.GateOp.or ∨ g.op = PEqualNP.CircuitLowerBounds.GateOp.not) ∧ g.inputs.length ≤ 2) → (∀ i j : Fin gates.length, (gates.get i).op = PEqualNP.CircuitLowerBounds.GateOp.not → (gates.get j).op = PEqualNP.CircuitLowerBounds.GateOp.not → i = j) → (∀ x : Fin 8 → Bool, PEqualNP.CircuitLowerBounds.Circuit.eval ⟨gates, o⟩ (List.ofFn x) = decide (∃ i < ([0, 3, 1, 4, 0, 5, 2, 5, 2, 6, 3, 6, 0, 7, 2, 7, 3, 7, 5, 7, 6, 7] : List ℕ).length / 2, (List.ofFn x).getD (([0, 3, 1, 4, 0, 5, 2, 5, 2, 6, 3, 6, 0, 7, 2, 7, 3, 7, 5, 7, 6, 7] : List ℕ).getD (2 * i) 0) false = true ∧ (List.ofFn x).getD (([0, 3, 1, 4, 0, 5, 2, 5, 2, 6, 3, 6, 0, 7, 2, 7, 3, 7, 5, 7, 6, 7] : List ℕ).getD (2 * i + 1) 0) false = true)) → ∃ (gates' : List PEqualNP.CircuitLowerBounds.Gate) (o' : ℕ), (∀ g ∈ gates', (g.op = PEqualNP.CircuitLowerBounds.GateOp.and ∨ g.op = PEqualNP.CircuitLowerBounds.GateOp.or) ∧ g.inputs.length ≤ 2) ∧ gates'.length ≤ gates.length ∧ ∀ x : Fin 8 → Bool, PEqualNP.CircuitLowerBounds.Circuit.eval ⟨gates', o'⟩ (List.ofFn x) = decide (∃ i < ([0, 3, 1, 4, 0, 5, 2, 5, 2, 6, 3, 6, 0, 7, 2, 7, 3, 7, 5, 7, 6, 7] : List ℕ).length / 2, (List.ofFn x).getD (([0, 3, 1, 4, 0, 5, 2, 5, 2, 6, 3, 6, 0, 7, 2, 7, 3, 7, 5, 7, 6, 7] : List ℕ).getD (2 * i) 0) false = true ∧ (List.ofFn x).getD (([0, 3, 1, 4, 0, 5, 2, 5, 2, 6, 3, 6, 0, 7, 2, 7, 3, 7, 5, 7, 6, 7] : List ℕ).getD (2 * i + 1) 0) false = true)) := by
  exact Transfer120584.comparisonFromWheel (BucketAdapter120584.wheelBinary WheelFinished120584.excluded)
