import PEqualNP.Defs
import PEqualNP.Defs.MetaComplexity
import PEqualNP.Defs.NestedCoverCircuit
import PEqualNP.Defs.Represents

namespace PEqualNP.Outside.V_meta_124086__k11_aux

namespace WheelSearch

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

set_option maxRecDepth 100000 in
theorem compress {α : Type*} [DecidableEq α] {ops : α → α → Finset α} {goal : α} {k : ℕ} {available : Finset α}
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
theorem live_card {α : Type*} [DecidableEq α] {ops : α → α → Finset α} {goal : α} {k : ℕ} {s : Finset α}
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
theorem live_separates {α : Type*} [DecidableEq α] {ops : α → α → Finset α} {goal : α} (D : α → Prop)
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
theorem first_live {α : Type*} [DecidableEq α] {ops : α → α → Finset α} {goal : α} {k : ℕ} {s : Finset α}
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

end WheelSearch

namespace WheelSearch.Cycle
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

end WheelSearch.Cycle

namespace SignedBasis
open WheelSearch

abbrev W := BitVec 25

def goal : W := 0x22221c

def inputs : List W := [0x1f,0x3e0,0x7c00,0xf8000,0x1f00000,0x108421,0x210842,0x421084,0x842108,0x1084210]

def ops (a b : W) : List W := [a &&& b, a ||| b, a &&& ~~~b, b &&& ~~~a]
abbrev basicOps (a b : W) : Finset W := (ops a b).toFinset

def negativeRows : List (Fin 25) := [2, 3, 4, 9, 13, 17, 21]

def scan (stock : List W) (j : Fin 25) : W :=
  stock.foldr (fun w rest => (if w[j.val] then ~~~w else w) ||| rest) 0

def cuts (stock : List W) : Bool :=
  negativeRows.all fun j => (scan stock j &&& ~~~goal) == ~~~goal

def Differs (j i : Fin 25) (w : W) : Prop := w[j.val] ≠ w[i.val]

theorem negativesCorrect : negativeRows.all (fun j => !(~~~goal)[j.val]) = true := by
  decide +kernel

theorem scanSpec (stock : List W) (j i : Fin 25) :
    (scan stock j)[i.val] = true ↔ ∃ w ∈ stock, Differs j i w := by
  induction stock with
  | nil => simp [scan]
  | cons a s ih =>
    cases h : a[j.val] <;> cases h' : a[i.val] <;>
      simp_all [scan, Differs, BitVec.getElem_or, BitVec.getElem_not, List.mem_cons]

theorem stepsSeparate (i j : Fin 25) (a b z : W) (hz : z ∈ basicOps a b) :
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
  let a : Fin 25 := ⟨i,hi⟩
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

end SignedBasis

namespace SignedCompile
open PEqualNP.CircuitLowerBounds WheelSearch SignedBasis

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
  · change reachable av (BitVec.allOnes 25 &&& y)
    rw [BitVec.allOnes_and]; exact .inl hy
  rcases hy with rfl|rfl|⟨b,hb,eb⟩
  · rw [show x &&& (0 : V) = 0 from BitVec.and_zero]; exact .inl const
  · change reachable av (x &&& BitVec.allOnes 25)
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

private def bit (k : Fin 25) (z : V) : Bool := z[k.val]
private def step (w : List Bool) (g : Gate) : List Bool :=
  w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)]

set_option maxRecDepth 100000 in
private theorem read_bit (w : List V) (i : ℕ) (k : Fin 25) :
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
theorem action_spec (w : List V) (g : Gate) (hg : legal g) (k : Fin 25) :
    step (w.map (bit k)) g = (w ++ [action w g]).map (bit k) := by
  obtain ⟨op,args⟩ := g
  obtain ⟨hop,cap⟩ := hg
  change op = .and ∨ op = .or ∨ op = .not at hop
  change args.length ≤ 2 at cap
  rcases args with _|⟨i,_|⟨j,_|⟨u,tail⟩⟩⟩ <;> simp at cap
  all_goals have bit0 : (0 : V)[k.val] = false := by change (0#25)[k.val] = false; simp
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

def row (k : Fin 25) : Fin 5 := ⟨k.val / 5,by omega⟩
def column (k : Fin 25) : Fin 5 := ⟨k.val % 5,by omega⟩

set_option maxRecDepth 12000 in
theorem samples : ∀ k : Fin 25,
    inputs.map (bit k) = PEqualNP.Represents.oneEach (row k) (column k) ∧
    bit k (~~~goal) = Nat.testBit 31317475 (5 * (row k).val + (column k).val) := by
  decide +kernel

theorem compileCircuit (C : Circuit) (legalC : PEqualNP.MetaComplexity.FanInTwo C)
    (works : PEqualNP.Represents.Represents
      (fun (i j : Fin 5) => Nat.testBit 31317475 (5*i.val+j.val)) C) :
    ∃ t, (t = goal ∨ t = ~~~goal) ∧ build basicOps t (binaryCost C.gates) inputs.toFinset := by
  apply compile C.gates C.output legalC inputs inputs.toFinset
  · intro w hw
    exact .inr (.inr ⟨w,List.mem_toFinset.mpr hw,.inl rfl⟩)
  · intro k
    change C.eval (inputs.map (bit k)) = bit k (~~~goal)
    rw [(samples k).1,(samples k).2]
    exact works (row k) (column k)

def canonicalInput (w : W) : W := if w[0] then ~~~w else w
def canonicalInputs : List W := inputs.map canonicalInput

theorem compileCanonical (C : Circuit) (legalC : PEqualNP.MetaComplexity.FanInTwo C)
    (works : PEqualNP.Represents.Represents
      (fun (i j : Fin 5) => Nat.testBit 31317475 (5*i.val+j.val)) C) :
    ∃ t, (t = goal ∨ t = ~~~goal) ∧ build basicOps t (binaryCost C.gates) canonicalInputs.toFinset := by
  apply compile C.gates C.output legalC inputs canonicalInputs.toFinset
  · intro w hw
    have hm : canonicalInput w ∈ canonicalInputs.toFinset :=
      List.mem_toFinset.mpr (List.mem_map.mpr ⟨w,hw,rfl⟩)
    refine .inr (.inr ⟨canonicalInput w,hm,?_⟩)
    cases h : w[0] <;> simp [canonicalInput,h,BitVec.not_not]
  · intro k
    change C.eval (inputs.map (bit k)) = bit k (~~~goal)
    rw [(samples k).1,(samples k).2]
    exact works (row k) (column k)

end SignedCompile

namespace SignedWindow
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity PEqualNP.Represents
  SignedBasis SignedCompile WheelSearch

def relation (i j : Fin 5) : Bool := Nat.testBit 31317475 (5*i.val+j.val)

def countNot (gs : List Gate) : Nat := (gs.filter (fun g => !isBinary g)).length

theorem counts (gs : List Gate) : binaryCost gs + countNot gs = gs.length := by
  induction gs with
  | nil => rfl
  | cons g gs ih =>
    cases h : isBinary g <;>
      simp only [binaryCost, countNot, List.filter_cons, h, Bool.not_true, Bool.not_false,
        Bool.false_eq_true, ite_false, ite_true, List.length_cons] at ih ⊢ <;> omega

def NoFreeEight : Prop :=
  ∀ t : W, (t = goal ∨ t = ~~~goal) → ¬ build basicOps t 8 canonicalInputs.toFinset

theorem atLeastNineBinary (noSmall : NoFreeEight) (C : Circuit) (hC : FanInTwo C)
    (works : Represents relation C) : 9 ≤ binaryCost C.gates := by
  by_contra! small
  obtain ⟨t,ht,h⟩ := compileCanonical C hC works
  exact noSmall t ht (growBuild h (by omega))

end SignedWindow

namespace SignedStock
open WheelSearch SignedBasis
open WheelSearch.Cycle (pairs pick_two)
def place (x : W) : List W → List W
  | [] => [x]
  | y :: ys => if x ≤ y then x :: y :: ys else y :: place x ys

def sortedStock : List W → List W
  | [] => []
  | x :: xs => place x (sortedStock xs)

def Refutes (k : Nat) (stock : List W) : Prop :=
  ∀ g : W, g = goal ∨ g = ~~~goal → ¬ live basicOps g k stock.toFinset

def chooseStocks (remaining : Nat) (stock : List W) : List (List W) :=
  (pairs stock).flatMap fun (a,b,rest) =>
    (ops a b).flatMap fun z =>
      if z ∈ stock then [] else
        (keepChoices a b rest).filterMap fun kept =>
          if kept.length ≤ remaining ∧ cuts (z :: kept) = true ∧ (z :: kept).Nodup then
            some (z :: kept)
          else none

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

end SignedStock

namespace SignedSymmetry
open WheelSearch SignedBasis SignedStock

def inverseRows : Array (Array (Fin 25)) := #[
  #[0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24],
  #[0,1,3,2,4,5,6,8,7,9,15,16,18,17,19,10,11,13,12,14,20,21,23,22,24],
  #[0,1,2,4,3,10,11,12,14,13,5,6,7,9,8,15,16,17,19,18,20,21,22,24,23],
  #[0,1,3,4,2,15,16,18,19,17,5,6,8,9,7,10,11,13,14,12,20,21,23,24,22],
  #[0,1,4,2,3,10,11,14,12,13,15,16,19,17,18,5,6,9,7,8,20,21,24,22,23],
  #[0,1,4,3,2,15,16,19,18,17,10,11,14,13,12,5,6,9,8,7,20,21,24,23,22]
]

def source (g : Fin 6) (i : Fin 25) : Fin 25 :=
  ((inverseRows[g.val]?).getD #[])[i.val]?.getD 0

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem sourceSurj : ∀ (g : Fin 6) (j : Fin 25), ∃ i : Fin 25, source g i = j := by
  decide +kernel

def rename (g : Fin 6) (w : W) : W :=
  (BitVec.ofBoolListLE (List.ofFn (fun i : Fin 25 => w[(source g i).val]))).cast List.length_ofFn

theorem renameBit (g : Fin 6) (w : W) (i : Fin 25) :
    (rename g w)[i.val] = w[(source g i).val] := by
  rw [← BitVec.getLsbD_eq_getElem i.isLt]
  simp only [rename, BitVec.getLsbD_cast, BitVec.getLsbD_ofBoolListLE,
    List.getD_eq_getElem?_getD, List.getElem?_ofFn]
  simp [i.isLt]

theorem renameInj (g : Fin 6) : Function.Injective (rename g) := by
  intro a b eq
  apply BitVec.eq_of_getElem_eq
  intro j hj
  obtain ⟨i,hi⟩ := sourceSurj g ⟨j,hj⟩
  have bits := congrArg (fun w : W => w[i.val]) eq
  simpa [renameBit,hi] using bits

theorem renameAnd (g : Fin 6) (a b : W) :
    rename g (a &&& b) = rename g a &&& rename g b := by
  apply BitVec.eq_of_getElem_eq
  intro i hi
  simpa only [BitVec.getElem_and, renameBit g a ⟨i,hi⟩, renameBit g b ⟨i,hi⟩] using
    renameBit g (a &&& b) ⟨i,hi⟩

theorem renameOr (g : Fin 6) (a b : W) :
    rename g (a ||| b) = rename g a ||| rename g b := by
  apply BitVec.eq_of_getElem_eq
  intro i hi
  simpa only [BitVec.getElem_or, renameBit g a ⟨i,hi⟩, renameBit g b ⟨i,hi⟩] using
    renameBit g (a ||| b) ⟨i,hi⟩

theorem renameNot (g : Fin 6) (a : W) :
    rename g (~~~a) = ~~~rename g a := by
  apply BitVec.eq_of_getElem_eq
  intro i hi
  simpa only [BitVec.getElem_not, renameBit g a ⟨i,hi⟩] using renameBit g (~~~a) ⟨i,hi⟩

theorem renameGoal : ∀ g : Fin 6, rename g goal = goal := by
  decide +kernel

theorem renameStep (g : Fin 6) {a b z : W} (hz : z ∈ basicOps a b) :
    rename g z ∈ basicOps (rename g a) (rename g b) := by
  simp only [basicOps, ops, List.mem_toFinset, List.mem_cons, List.not_mem_nil, or_false] at hz ⊢
  rcases hz with rfl | rfl | rfl | rfl <;> simp [renameAnd, renameOr, renameNot]

theorem renameLive (g : Fin 6) {target : W} {k : ℕ} {stock : Finset W}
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

theorem renameStockSet (g : Fin 6) (stock : List W) :
    (sortedStock (stock.map (rename g))).toFinset = stock.toFinset.image (rename g) := by
  rw [sortSet]
  ext x
  simp [List.mem_map]

theorem transport (k : Nat) (g : Fin 6) (stock : List W)
    (forbidden : Refutes k (sortedStock (stock.map (rename g)))) : Refutes k stock := by
  intro target polarity run
  have polarity' : rename g target = goal ∨ rename g target = ~~~goal := by
    rcases polarity with rfl | rfl
    · exact .inl (renameGoal g)
    · exact .inr (by rw [renameNot, renameGoal])
  have h := renameLive g run
  rw [← renameStockSet] at h
  exact forbidden _ polarity' h

end SignedSymmetry

namespace SignedSymmetry
open SignedBasis

abbrev Shift := Bool × Nat × W

def shifts : Array (List Shift) := #[
  [(true,0,0x1ffffff)],
  [(false,6,0x40000), (false,5,0x98000), (false,4,0x20000), (false,1,0x800108), (true,0,0x1300273), (true,1,0x400084), (true,4,0x2000), (true,5,0x4c00), (true,6,0x1000)],
  [(false,6,0x4000), (false,5,0x1c00), (false,4,0x2000), (false,1,0x1080010), (true,0,0x738007), (true,1,0x840008), (true,4,0x200), (true,5,0xe0), (true,6,0x100)],
  [(false,11,0xc0000), (false,10,0x18000), (false,8,0x20000), (false,1,0x1800018), (true,0,0x300003), (true,2,0x400004), (true,4,0x6300), (true,5,0xc60), (true,7,0x1080)],
  [(false,7,0x84000), (false,5,0x18c00), (false,4,0x63000), (false,2,0x1000010), (true,0,0x300003), (true,1,0xc0000c), (true,8,0x200), (true,10,0x60), (true,11,0x180)],
  [(false,12,0x80000), (false,10,0x58000), (false,8,0x20000), (false,2,0x1004010), (true,0,0xb02c0b), (true,2,0x401004), (true,8,0x200), (true,10,0x160), (true,12,0x80)]
]

def destinationBit (p : Shift) (i : ℕ) : Option ℕ :=
  if p.1 then
    if p.2.1 ≤ i && p.2.2.getLsbD (i-p.2.1) then some (i-p.2.1) else none
  else
    if p.2.2.getLsbD (i+p.2.1) then some (i+p.2.1) else none

def shifted (p : Shift) (w : W) : W :=
  if p.1 then (w &&& p.2.2) <<< p.2.1 else (w &&& p.2.2) >>> p.2.1

theorem shiftedBit (p : Shift) (w : W) (i : Fin 25) :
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

theorem combineBits (ts : List Shift) (w : W) (i : Fin 25) :
    (combineShifts ts w).getLsbD i.val =
      ((ts.filterMap fun t => destinationBit t i.val).any w.getLsbD) := by
  induction ts with
  | nil => simp [combineShifts]
  | cons a b ih =>
    simp only [combineShifts, List.foldr_cons, BitVec.getLsbD_or, shiftedBit, List.filterMap_cons]
    unfold combineShifts at ih
    rw [ih]
    cases h : destinationBit a i.val <;> simp [h]

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem shiftTable : ∀ (g : Fin 6) (i : Fin 25),
    ((shifts[g.val]?.getD []).filterMap fun t => destinationBit t i.val)
      = [(source g i).val] := by decide +kernel

def fastRename (g : Fin 6) (w : W) : W :=
  combineShifts (shifts[g.val]?.getD []) w

theorem fastRename_eq (g : Fin 6) (w : W) :
    fastRename g w = rename g w := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  have hx := combineBits (shifts[g.val]?.getD []) w ⟨i,hi⟩
  rw [shiftTable g ⟨i,hi⟩] at hx
  simp only [List.any_cons, List.any_nil, Bool.or_false] at hx
  change (combineShifts (shifts[g.val]?.getD []) w).getLsbD i = _
  rw [hx]
  rw [BitVec.getLsbD_eq_getElem (source g ⟨i,hi⟩).isLt,
    BitVec.getLsbD_eq_getElem hi, renameBit g w ⟨i,hi⟩]

end SignedSymmetry

namespace SignedCertificate
open WheelSearch SignedBasis SignedStock SignedSymmetry
open WheelSearch.Cycle (pairs)

abbrev Entry := List W × Nat × List Nat
abbrev Vocabulary := List (List (List W))
abbrev Packed := Nat × List Nat

def checkLinks (previous : Nat → Option (List W)) :
    List (List W) → List Nat → Bool
  | [], [] => true
  | stock :: children, link :: links =>
    match previous (link / 8) with
    | none => false
    | some reference =>
      if g : link % 8 < 6 then
        (sortedStock (stock.map (fastRename ⟨link % 8,g⟩)) == reference) &&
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
          rw [show fastRename ⟨link % 8,hg⟩ = rename ⟨link % 8,hg⟩ from
            funext (fastRename_eq _)] at same
          intro s hs
          rcases List.mem_cons.mp hs with rfl | later
          · exact transport k ⟨link % 8,hg⟩ _ (same.symm ▸ below _ _ h)
          · exact ih _ rest s later
        next => simp at verified

def sampledNegatives (mask : Nat) : List (Fin 25) :=
  (List.range 7).filterMap fun j =>
    if mask.testBit j then negativeRows[j]? else none

theorem sampledNegativesSubset (mask : Nat) {j : Fin 25}
    (inside : j ∈ sampledNegatives mask) : j ∈ negativeRows := by
  obtain ⟨i, _, eq⟩ := List.mem_filterMap.mp inside
  split at eq
  · exact List.mem_of_getElem? eq
  · simp at eq

def coversNegatives (neg : List (Fin 25)) (stock : List W) : Bool :=
  neg.all fun j => (scan stock j &&& ~~~goal) == ~~~goal

def gaps (neg : List (Fin 25)) (rest : List W) : List (Fin 25 × W) :=
  neg.filterMap fun j =>
    let missing := ~~~(scan rest j) &&& ~~~goal
    if missing == 0 then none else some (j, missing)

def coverGaps (gaps : List (Fin 25 × W)) (added : List W) : Bool :=
  gaps.all fun (j, missing) => (scan added j &&& missing) == missing

theorem scanAppend (j : Fin 25) (a b : List W) :
    scan (a ++ b) j = scan a j ||| scan b j := by
  induction a with
  | nil => simp [scan]
  | cons w ws ih =>
    change ((if w[j.val] then ~~~w else w) ||| scan (ws ++ b) j) =
      ((if w[j.val] then ~~~w else w) ||| scan ws j) ||| scan b j
    rw [ih, BitVec.or_assoc]

theorem gapsPass (neg : List (Fin 25)) (added rest : List W)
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

def mask64 : Nat := 0x1ffffff

theorem mask64Eq : (BitVec.allOnes 25).toNat = mask64 := by decide +kernel

def scanNat (ws : List W) (i : Fin 25) : Nat :=
  ws.foldr (fun w sofar =>
    (if w.toNat.testBit i.val then mask64 ^^^ w.toNat else w.toNat) ||| sofar) 0

theorem scanNatEq (ws : List W) (i : Fin 25) :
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

def gapsNat (neg : List (Fin 25)) (rest : List W) : List (Fin 25 × Nat) :=
  neg.filterMap fun i =>
    let m := (mask64 ^^^ scanNat rest i) &&& (~~~goal).toNat
    if m == 0 then none else some (i,m)

theorem gapsNatEq (neg : List (Fin 25)) (rest : List W) :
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

def coverNat (gaps : List (Fin 25 × Nat)) (added : List W) : Bool :=
  gaps.all fun (i,m) => (scanNat added i &&& m) == m

theorem coverNatEq (neg : List (Fin 25)) (rest added : List W) :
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
    let key := packed % 384
    if key = 0 then [] else
      let i := key - 1
      wordAt vocabulary i ::
        decodeWords vocabulary k (packed / 384)

def decodeStock (vocabulary : Vocabulary) (packed : Nat) : List W :=
  decodeWords vocabulary 10 packed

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

end SignedCertificate

namespace SignedData
open SignedBasis SignedCertificate

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def vocabulary : Vocabulary := [
[[0x1e,0x1e0,0x2e0,0x3a0,0x3c0,0x3de,0x3e0,0x39ce,0x3c00,0x3de0,0x3ee0,0x5c00,0x5de0,0x5ee0,0x7bde,0x7c00],
[0x7fe0,0x21084,0x2109e,0x213c4,0x213e4,0x27c84,0x318c6,0x31be6,0x37cc6,0x42108,0x739ce,0x7bde0,0x84210,0x87a10,0x87e10,0xb5ac0],
[0xb5ad6,0xbdc00,0xbdee0,0xbec00,0xd6b40,0xd6b5a,0xd8000,0xddc00,0xddde0,0xdec00,0xdef60,0xf03de,0xf781e,0xf7bc0,0xf7bde,0xf7bfe],
[0xf7fde,0xf8000,0xf83e0,0xfa108,0xffbde,0xffc00,0xfffe0,0x100000,0x1003e0,0x107c00,0x108420,0x1087e0,0x10fc20,0x1f8000,0x1f8420,0x1fffe0],
[0x200000,0x2003e0,0x200842,0x200bc2,0x200be2,0x207842,0x207c00,0x207c42,0x210042,0x210802,0x210840,0x210842,0x21085e,0x2109e2,0x210ae2,0x210bc2],
[0x210be2,0x213c42,0x213de2,0x215c42,0x215de2,0x217842,0x217c02,0x217c40,0x217c42,0x217fe2,0x221084,0x2d8842,0x2ddc42,0x2ddde2,0x2f0842,0x2f8000],
[0x2f8042,0x2f8840,0x2f8842,0x2f8be2,0x2ffc42,0x2fffe0,0x2fffe2,0x420084,0x42009e,0x4203c4,0x4203e4,0x421004,0x421080,0x421084,0x42109e,0x4213a4],
[0x4213c4,0x4213e0,0x4213e4,0x423c84,0x423de4,0x427884,0x427c04,0x427c80,0x427c84,0x427fe4,0x4e9084,0x4f1084,0x4f7bde,0x4f7bfe,0x4f9084,0x521084],
[0x600000,0x6018c6,0x601be6,0x6318c6,0x631be6,0x637cc6,0x6f98c6,0x802108,0x842008,0x842100,0x842108,0x84211e,0x842368,0x8423a8,0x8423c8,0x8423e8],
[0x847508,0x847d08,0x87a108,0x8f2108,0x8f7bde,0x8fa100,0x8fa108,0x8fa3e8,0x942108,0x9fa108,0xa5014a,0xa5294a,0xa52bea,0xaf814a,0xafa94a,0xb5ad60],
[0xc0318c,0xc2218c,0xc6318c,0xc633ec,0xe00000,0xe001ce,0xe039c0,0xe039ce,0xe701ce,0xe739ce,0xf00000,0xf03de0,0xf21084,0xf42108,0xf7bde0,0xffbde0],
[0x1004210,0x1007a10,0x1007e10,0x1080210,0x1084200,0x1084210,0x10843f0,0x1086e10,0x1087610,0x1087a10,0x1087e10,0x10bc210,0x10bde10,0x10ec210,0x10f4210,0x10f7bde],
[0x10f8210,0x10fc200,0x10fc210,0x10ffbde,0x10ffe10,0x1184210,0x1187e10,0x11fc210,0x1294a52,0x1297e52,0x12fca52,0x139ce60,0x13dde60,0x1405294,0x14a0294,0x14a5280],
[0x14a5294,0x14a7e94,0x15056a0,0x15ad6a0,0x1600000,0x1605ac0,0x1605ad6,0x16b5ac0,0x16b5ad6,0x1700000,0x1705ee0,0x1784210,0x17bdee0,0x17bdee2,0x17fdee0,0x1806318],
[0x18c0318,0x18c2218,0x18c6300,0x18c6318,0x18f8318,0x18fe318,0x19c8320,0x19ce400,0x19ce720,0x1a06b5a,0x1ad6b40,0x1ad6b5a,0x1b00000,0x1b84210,0x1bd8360,0x1bdec00],
[0x1bdef60,0x1bdef62,0x1bdff60,0x1bdff62,0x1c0039c,0x1c0701c,0x1c0739c,0x1ce039c,0x1ce701c,0x1ce739c,0x1d00000,0x1d003a0,0x1d003e0,0x1d0318c,0x1d0739c,0x1d07400]],
[[0x1d077a0,0x1d07c00,0x1d21084,0x1d42108,0x1d84210,0x1d8739c,0x1d87610,0x1d87e10,0x1da5294,0x1dc6318,0x1de039c,0x1de739c,0x1de8000,0x1de83a0,0x1dec210,0x1def400],
[0x1def7a0,0x1def7a4,0x1def7a8,0x1def7e0,0x1deffa0,0x1df8000,0x1dfc210,0x1dff7a0,0x1dfffe0,0x1e00000,0x1e0001e,0x1e003c0,0x1e003de,0x1e003e0,0x1e04210,0x1e07800],
[0x1e0781e,0x1e07bc0,0x1e07bde,0x1e07bfe,0x1e07c00,0x1e07fde,0x1e17bde,0x1e17bfe,0x1e17fde,0x1e21084,0x1e213de,0x1e2221e,0x1e223de,0x1e27bde,0x1e42108,0x1e423c8],
[0x1e423e8,0x1e47bde,0x1e47bfe,0x1e84210,0x1e87a10,0x1e87bde,0x1e87e10,0x1e87fde,0x1ef0000,0x1ef03c0,0x1ef03de,0x1ef211e,0x1ef781e,0x1ef7bc0,0x1ef7bc2,0x1ef7bc4],
[0x1ef7bde,0x1ef7be0,0x1ef7bfe,0x1ef7c1e,0x1ef7fc0,0x1ef7fde,0x1ef8000,0x1ef83de,0x1efa108,0x1efc210,0x1effbc0,0x1effbde,0x1efffe0,0x1f00000,0x1f003e0,0x1f02108],
[0x1f0318c,0x1f04210,0x1f07bde,0x1f07c00,0x1f07fe0,0x1f21080,0x1f21084,0x1f213e4,0x1f42008,0x1f42100,0x1f42108,0x1f423e8,0x1f6318c,0x1f7bde0,0x1f80210,0x1f84200],
[0x1f84210,0x1f87bde,0x1f87e10,0x1fa5280,0x1fa5294,0x1fad6a0,0x1fbdee0,0x1fc6300,0x1fc6318,0x1fc8320,0x1fce400,0x1fce720,0x1fdef60,0x1ff03de,0x1ff7bde,0x1ff8000],
[0x1ff83e0,0x1ffa108,0x1ffc210,0x1fffc00,0x1ffffe0,0x1ffffe2,0x1ffffe4,0x1ffffe8]]
]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def level2 : Table := (1,[
[(#[0xab46a9,0x2f1424c,0x2f143ce,0x332a1d3,0x2f14555,0x2f161de],6,[0x41000000410000,0x11000000410000,0x41000000410000])]
])

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def level3 : Table := (2,[
[(#[0x100e9fc02,0x469e5b202,0x469e7fe02,0x46a12cb82,0x2b48b4687,0x4a9c73307,0x100e9ff0a,0x32aab468a,0x32e0b468b,0x469e7f20d,0x46a12ca0d,0x4edb2bc98,0x46a12b229,0x28fc0f22f,0x32b83722f,0x469e1bacc,0x4a68f63d1,0x4b40f6551,0x4bacf6551,0x4edfb3351,0x469e65151,0x4b49bf4d1,0x46a139c53,0x469cf6555],24,[0x2000000410001,0x2000800100041,0x2001200200041,0x2400280041,0xd00000049,0x5100000051,0x20004100020049,0x28004100020008,0x18001300010013,0x8002800410003,0x4900000000,0x5100000051,0x2a00000029,0x1000d0000002a,0x29000000100045,0x1001800510001,0x200062]),
(#[0x4c89310da,0x4ec85985b,0x4edc597ee,0x49580efee,0x495adefee,0x4edc7d973,0x4edee56f3,0x4edee62f3,0x4edb304f5],9,[0x1a000b0001,0x190000000b,0x190000002a,0xb00000019,0x1b0000000b])]
])

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def level4 : Table := (19,[
[(#[0x2fe090b0781,0x6de24084781,0x3dcb4cb4681,0x6fee717f981,0x5961864a501,0x5c3a864a501,0x1815ef7d202,0x69edbeb1202,0x69f1c2f1202,0x69f1c0b3c02,0x69eb717fe02,0x69edc794582,0x4c510e9cd83,0x69cb61a4585,0x2fe090b0a86,0x6de24084a86,0x2fde3eb1986,0x6de23eb1986,0x2c124089286,0x74e0e97f206,0x750a417f206,0x7624eb0b206,0x6a1c6180586,0x764e4180586],24,[0x2b0000005b0000,0x350000005d0000,0x6b0000006b0000,0x2000300410003,0x48004100050000,0x80010000a0012,0x1a005000410005,0x6001100180014,0x4c005400600041,0x2000000080018,0x2001000b80062,0x1001000a20053,0x5b000000400059,0x2a000000580000,0x68000000680000,0x61000000320000,0x57000000660000,0x2f0000002a0000]),
(#[0x4c510e9cf07,0x45fd0bcd687,0x22de0c81687,0x39a60c81687,0x22de0ced687,0x43cd3eb1687,0x45623eb1687,0x441e4085687,0x6de24085687,0x6fe23ced807,0x7272aced807,0x764ec369807,0x7282c465807,0x4c687cb2887,0x7628e887187,0x7636d487187,0x764eaa87187,0x76513287187,0x22e2e89f487,0x39a60e9fc07,0x46a4fab4687,0x3d7908b4687,0x762736b4687,0x4c6552b4687],24,[0x3800490001,0x6800000049,0x6800000065,0x680000006a,0x2b00000069,0x1d00000019,0x1d0000003d,0x1f00000049,0x1e0000001b,0x100680000003b,0x6200010000004d,0x68006100010020,0x10020005d0001,0x700049]),
(#[0x4c5e5e1c687,0x49d65e88687,0x4a785e88687,0x4bbc5e88687,0x49df7088687,0x4c6b7288687,0x4c6ed288687,0x6dfde288687,0x4c6b8050687,0x4c5e5e88987,0x73bf8592487,0x6f9d715b207,0x70e1717f207,0x7183717f207,0x764f8ccf207,0x5ed8459f207,0x69ed979f207,0x69f1d2db207,0x65c388d3207,0x70ee9ef3207,0x69edcd9fe07,0x6db77180587,0x72cdc994587,0x76513df0587],24,[0x190000001b0000,0x5a0000001b0000,0x19000000190000,0x19000000190000,0x1b000000490000,0x61000100510000,0x88006b00010080,0x2009000620001,0x280098005d,0xa0004d0002004d,0x20004900010008,0x6d000100490000,0x100049000100a8,0x590001003a0000,0x1d000000c0]),
(#[0x6dbdcf7c587,0x722bcfa0587,0x736fcfa0587,0x6dfdf36c587,0x7651436c587,0x6dfdf48c587,0x6dbdd7ec587,0x6e1382f4587,0x72315f2c587,0x73c65f2c587,0x7651571c587,0x762c8594887,0x69f1cfa0b87,0x6feaa929c07,0x759cab46507,0x6feaacae507,0x69e237b6507,0x69e237da507,0x69e23822507,0x69e2386a507,0x596e391e507,0x69e3e91e507,0x764abc62507,0x6feab8c6507],24,[0x1008400190001,0x190001008c001d,0x1900000094,0x190000003b,0x1002b00000019,0x19000000ac001b,0x2e0001003d0000,0x180049000200c8,0x28000f000100bc,0x350000001d0000,0x68000000690000,0x69000000690000,0x6b0000006b0000,0xd200e800510002,0x590000]),
(#[0x7641acc6507,0x6fee4ec6507,0x6e0416ea507,0x76450cea507,0x6e0e36ea507,0x764f9ae2507,0x764e5796507,0x764e5826507,0x76514c26507,0x75af4c6e507,0x6fee88b6507,0x764e5946507,0x76514d46507,0x69837947587,0x762ed947587,0x64d2d147587,0x763c2347587,0x763d9d47587,0x762b79b3587,0x76327067587,0x76359a67587,0x763271f3587,0x76359bf3587,0x6e04b057587],24,[0x590001003f0000,0x2b000000e2,0x2a0000002b,0x1002b0000003f,0x3b000000f0001d,0xf0000001d0000,0xf8001d0001,0x5b0000003b,0x1b0000005b,0x5b0000005b,0x490000005b,0x5b00000049,0x1a0000001d]),
(#[0x7635a04f587,0x7635a247587,0x7639da47587,0x764e4e74907,0x764e54ec907,0x7643f5a7187,0x6cca2da7187,0x69e7afa7307,0x764095a7307,0x69f12da7307,0x596cf05b487,0x7645045b487,0x764e4e77f07,0x764d7ccbf07,0x6cbd58cd107,0x7643fecd107,0x764434cd107,0x6cca36cd107,0x764d7dc9107,0x764d7ded107,0x764c3a7d107,0x6cce3c75107,0x6e04b375887,0x764d7ea1887],24,[0x490000001d0000,0x1b0000005b0000,0x3d0000001a0000,0x590001002e0000,0x5d00000028,0x490000004d,0x1d0000003d,0xdc001d0001001d,0x3d0000001d0000,0x3d0000001d0000,0x3d0000001d0000,0x2b000000350000,0xfc002b0001]),
(#[0x7648d279b87,0x764e4f76f07,0x764e54f2f07,0x764d7cd0587,0x761d4cb4688,0x762e3233208,0x7642717f988,0x764f857f988,0x69f1c0b3f0a,0x22de0f9c68a,0x75cb3eb468a,0x761d4cb468a,0x6bd1717f20a,0x75f1717f20a,0x69f1d7c720a,0x7642717f98a,0x6bd7c58148a,0x761c3eb468b,0x7642717f20b,0x69f1d7eb20b,0x69eb717f20d,0x69f1c58148d,0x761d4cb288f,0x37763eb420f],24,[0x104003d0001,0x1f0000002b,0x5d0000001b,0x3d0000005d,0x3000510001003d,0x1003000510001,0x5b000100380062,0x5300000038,0x38005100010062,0x530000001b0000,0x40006b0001,0x4000490001006b,0x4800b800620002,0x5000a300630002,0x62000000350000]),
(#[0x39ae4cb450f,0x46043eb4c8f,0x39ad3f6928f,0x5a51f97f20f,0x6bb8f97f20f,0x6c0b743320f,0x762e323320f,0x76287f7f98f,0x5a53737f98f,0x5be8737f98f,0x6bba737f98f,0x764f857f98f,0x4bbc5cb4691,0x4c676f68691,0x6fea0796511,0x6fea7396511,0x6feaa996c91,0x6e04afa2c91,0x762c8646192,0x762c8646492,0x764f9ef3992,0x762e2cb4694,0x762e2cb4695,0x762c8647217],24,[0x62000000350000,0x62000000350000,0x5a000000620000,0x3d0000004f0000,0x5e0000005e0000,0x2f000000350000,0x3a00510001,0x1900000049,0x340000002a,0xc8006e0001001f,0x1d0000006b0000,0x5d0000005d0000,0x6b0000]),
(#[0x76478593997,0x7648cfa0718,0x762e323321b,0x7642717f99b,0x7647817f99b,0x764ff17f99b,0x7653517f99b,0x6bd1717f21c,0x75f1717f21c,0x7642717f99c,0x74b3c99459c,0x3dcb4cb46ae,0x3dcb4cb52af,0x762e32324af,0x75d8577f22f,0x762e31c722f,0x762e31eb22f,0x762e320f22f,0x7627063322f,0x7628803322f,0x7629583322f,0x568a323322f,0x64c7323322f,0x762e323322f],24,[0x20091001d0001,0x5800c2001b,0x350000005d,0x2e0000002e,0x620000003d,0x3300000062,0x5f00000071,0x1005d0000005d,0x5d000000700062,0x590001005d0000,0x5d00000068,0x70005b0001005d,0x5d0000005f0000,0x5d0000]),
(#[0x767f323322f,0x7721323322f,0x762fe23322f,0x7653523322f,0x3a05dde322f,0x4c5e5e8b9af,0x568a317f9af,0x75dd317f9af,0x762e32339af,0x762e34979af,0x5c41b79f9af,0x749eb79f9af,0x7628ba4a52f,0x64c5864a52f,0x762e349acaf,0x762e34becaf,0x7632e176caf,0x762e3233230,0x5a038596537,0x5aa58596537,0x5961864a537,0x64c5864a537,0x762b79475b9,0x762b79475bc],24,[0x4f0000005d0000,0x5d0000005d0000,0x19000000470000,0x59000000190000,0x4d0000005d0000,0x490000002d0000,0x2e0000002b0000,0x5d0000005b0000,0x5d0000005b0000,0x70000000700000,0x2a000000680000,0x5b0000005b0000]),
(#[0x5aa58596540,0x6a268596540,0x75db8596540,0x5961864a540,0x69d5864a540,0x762c864a540,0x764f9ef6544,0x764f9ef6545,0x69ea358654c,0x6e08541e54c,0x750a5a1e54c,0x69f0d43254c,0x69f1d152b4c,0x762e339eccc,0x762e33c2ccc,0x762ea5aaccc,0x764789aaccc,0x765359aaccc,0x64e08d76ccc,0x6cc4811eccc,0x76536262ccc,0x765372d6ccc,0x764b9e1bc4c,0x69f1d7d024c],24,[0x70000000700000,0x680000002a0000,0x6f0000004b0000,0x1d0000001d0000,0x1007800510001,0x5d000000e0002e,0x1007b006a0001,0x5d000000680049,0x490000005d0000,0x550000004d0000,0x4a0000004a0000,0x4b000100490000,0x78005d000100f0,0x7000510001]),
(#[0x69ed3afc6cc,0x6ccee0fc6cc,0x764dbf821cc,0x764fa2590cf,0x764f9ef6550,0x69f1d7ebcd1,0x764f8929c51,0x764f9ef6251,0x69eb7b7e3d1,0x764f9ef63d1,0x76535746551,0x764f8cae551,0x69ea35aa551,0x764f8daa551,0x69eb7f4a551,0x69eb7fda551,0x69e2391e551,0x76428382551,0x764f98a2551,0x764f98c6551,0x6fee884a551,0x6fee886e551,0x76428a66551,0x764f9eae551],24,[0x7800710001,0x4f00000062,0x1001d0000003f,0xf000100b00059,0x1003f00000098,0x29000100800029,0x1d00000080,0x1d00000035,0x88002b00010055,0x90002a0001,0x1001d00000062,0x1d000000da003d,0xda001f0001,0x3f0000001d,0x37]),
(#[0x6fee8ad2551,0x764620f6551,0x6ff43cf6551,0x764c74f6551,0x6ff8e0f6551,0x6ff916f6551,0x764f68f6551,0x75fe9ef6551,0x764f9ef6551,0x76a09ef6551,0x77429ef6551,0x765076f6551,0x76536af6551,0x764f9f1a551,0x764f9f86551,0x764f9faa551,0x764fa1a2551,0x6ff44056551,0x764fa5b6551,0x764fddae551,0x765374ce551,0x764f9ef6cd1,0x75da79475d1,0x764f8b475d1],24,[0xe2001f0001,0x1d0000001d,0x1d0000001d,0x80002a0001001d,0x1d0000005d0000,0xf0000001d0000,0x88002b0001,0x1d0000001f,0x1d0000001d,0x3e0000001d,0x3f0000001d,0x350000002b,0x1d00000054]),
(#[0x762b796b5d1,0x69eb8120651,0x764f9ef8651,0x764f9ef87d1,0x764b8da7351,0x69e0f05bf51,0x69eb8123f51,0x69f091246d1,0x69eb7f51151,0x69eb8071151,0x6ccee0fd151,0x6ff4d7f58d1,0x764d82ff9d1,0x764f9eff9d1,0x764f9f005d1,0x764fa260bd1,0x74baa338bd1,0x750ba338bd1,0x764fa6574d1,0x76507fbf4d1,0x7650800a1d1,0x69f1dc4a553,0x764ba1307d3,0x69e1c19655a],24,[0x62000000540000,0x3d0000001d0000,0x98005d0001,0x4d00000049,0x2d00000051,0x350000002d,0x5500000051,0x1d00000055,0x690000002d,0x1001d00000029,0x1f000000a8003b,0x200b000720001,0xb00058005b,0x2b]),
(#[0x6fea739655a,0x750b899655a,0x764e54ea55a,0x6e0edc0255a,0x764e4ba2cda,0x764f89987da,0x69eb7ba47da,0x764fa3307da,0x69f1d6890da,0x69e271f10da,0x764f99110da,0x6ff4dc4d0da,0x764fa2590da,0x750ba3310da,0x69d5864a566,0x69d5864a567,0x76409659868,0x76427c59868,0x76478d790ea,0x764097790eb,0x76478d790eb,0x762c864c1ee,0x762c864c36e,0x764f9ef87ee],24,[0x190000002a0000,0x2e0000002a0000,0x340000001e0000,0x34000000350000,0xc000b2004b0002,0x36000000530000,0xdb00340001,0x2b0000002e,0x2f0000002f,0x6d0000006d,0x5b0000005e,0x6b0000005b,0x2b0000006b]),
(#[0x6a3acc590ee,0x75efcc590ee,0x75f002590ee,0x75f06e590ee,0x5bff10590ee,0x75f110590ee,0x75f146590ee,0x69e458810ee,0x69eb18810ee,0x69eb4e810ee,0x6fea84310ee,0x6ff9144d0ee,0x76427c593ee,0x7640965956e,0x764096596ee,0x76427c596ee,0x764277d986e,0x762c894186e,0x762c896586e,0x7642796586e,0x762c89ad86e,0x764135ad86e,0x762ea5d186e,0x764279d186e],24,[0x2a000000700000,0x2a0000002a0000,0x2a0000002a0000,0x190001002a0000,0x1001f000000d9,0x2a000000e00039,0x6b0000002a0000,0x6b0000006b0000,0x6e0000006b0000,0x6d0000006b0000,0x6b0000006d0000,0x620000006d0000,0x6d0000])],
[(#[0x764ff9d186e,0x596cf05986e,0x6c1eb05986e,0x69e9605986e,0x7640965986e,0x7691965986e,0x76e2965986e,0x69e9cc5986e,0x7640cc5986e,0x7641025986e,0x7641385986e,0x76416e5986e,0x5c50465986e,0x7642465986e,0x64db7c5986e,0x6c227c5986e,0x76427c5986e,0x7642b25986e,0x7645045986e,0x76453a5986e,0x7645705986e,0x7645a65986e,0x7645dc5986e,0x6c282e5986e],24,[0x490000002a0000,0x680000002a0000,0x6b0000006b0000,0x4b0000004f0000,0x6b0000002f0000,0x6b0000002d0000,0x4f0000004f0000,0x4b0000006b0000,0x6b0000006b0000,0x6e0000006d0000,0xec006e0001,0x6d0000006b,0x4b]),
(#[0x69f4585986e,0x76416f7986e,0x762fb7c186e,0x76427dc186e,0x764b900986e,0x76427f9586e,0x764b990986e,0x764b992d86e,0x76409c422ee,0x764f9a0e2ee,0x764f9a562ee,0x7648cc4646e,0x69ea40cc6ee,0x69f094cc6ee,0x764e5b011ee,0x764b9d0136e,0x765339397ee,0x764e5b02fee,0x764e5a2b2ee,0x764e5b0346e,0x764e5eab46e,0x69eb8120673,0x764f9ef8673,0x76409659873],24,[0x5b0000006e0000,0x4b000000620000,0x6b0000006b0000,0x100f1006d0001,0x39000100f9006d,0xf3001b000100d0,0x100fb001b0001,0x6200000103004d,0x1d000000630000,0x1b0000004b0000,0xe0003b0001,0x2b0000001f,0x4a0000002e,0x730000005b]),
(#[0x76427c59873,0x7647921e2f3,0x764b8f7a5f3,0x764b909aa73,0x7640977b4f3,0x76478d7b4f3,0x7640977b673,0x76478d7b673,0x764b909bc73,0x764b9293c73,0x764b9467c73,0x764b9737c73,0x69e7b93a4f3,0x76409f3a4f3,0x7647953a4f3,0x69f1373a4f3,0x764e555e4f3,0x764b98a24f3,0x764b99c24f3,0x7648d29e7f3,0x764b946b0f3,0x764b973b0f3,0x76536f39973],23,[0x5b0000002b0000,0x5b0000005b0000,0x5b0000005d0000,0xed005d0001,0x4d0000005b,0x490000004b,0x5a0000004d,0x4b0000005d,0xfd001b0003005b,0x5b000000c900f8,0x510000005d0000,0x5d000000490000,0x510000])]
])

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def level5 : Table := (148,[
[(#[0x47cd5e0a40781,0xa4d35e0a40781,0x9eb1124084781,0x5caf5e0e9ca81,0xa7e5aa3eb0a81,0x5690e090b0a81,0x98896090b0a81,0xa4ea2d4084a81,0xa516284084a81,0xa516377084a81,0x8612486178a81,0x8a57c86178a81],12,[0x10000007b0001,0x7b00020008003e,0x75000100080068,0x18007700010010,0x5b0001005d0000,0x1003b00000000,0x3e00010008003b,0x20005b0001001c,0x2800730001]),
(#[0x989335eb04a81,0x9ec0496f7f201,0x9eeaba3233201,0x9ee139737f981,0x9eeab8864a501,0x9eeaa10d7d202,0x344d16929d202,0x9ee12a3eb1202,0x9eeaa841ed202,0x9ee4ab5cb1802,0x9eeaae5ef1802,0x9ee1306180582],12,[0x2c005b0001,0x10005d0001006b,0x10018003d0001,0x41000a0020006b,0x3c0044004a004b,0x40003900410048,0x63000200300038,0x6200040030015b,0x38005000520520,0x5c052800630004,0x53000400400059,0x38005802020222,0x22402a200530004,0x76000200510040,0x580050]),
(#[0xb12a5e0e9cd83,0xb163aa3eb0d83,0x9eeac3e0b0d83,0x728d8b0e9d803,0x729b260e9d803,0xa7dffe6179803,0xa507077379803,0xb142c85cb4683,0xb14135eb0b203,0xb16d30eb0b203,0x9ee8dde993203,0xb177738593203],12,[0x600508007b0002,0x20510007b0001,0x6005180059,0x60005900010059,0x3f0000003f0000,0x6b9007f0001,0x5d0000005b,0x858007f00010059]),
(#[0xb175717380583,0xb1758ec580583,0x9eeac3e994583,0xb1758ecfa0583,0xb160e18596503,0xb163ba8596503,0xb16b543596503,0xb16d377947583,0x728d8b0e9d804,0x729b260e9d804,0xa7dffe6179804,0xa507077379804],12,[0x3f0000003d0000,0x3f0001005b0000,0xc20005b00010984,0x10c80007b0001,0x5b00010ba1005b,0x5900000cad,0x3d0000005d,0x3e]),
(#[0xb1454a3eb4684,0x9ee141ad7f204,0xb1776e717f204,0x9ee1306180584,0xb175717380584,0xb1758ec580584,0x9eeac3e994584,0xb1758ecfa0584,0xb160e18596504,0x728d8b0e9d805,0x729b260e9d805,0x9eb11274b1805],12,[0x678005d0001,0x940005f0001006a,0x3e0000003e0000,0x5b0000003e0000,0x10974003e0001,0x5900000ba8005b,0x10182005d0001,0x68005b]),
(#[0xa7dffe6179805,0xa507077379805,0xb1454a3eb4685,0x9ee141ad7f205,0xb1776e717f205,0xb14135eb0b205,0xb16d30eb0b205,0x9ee1306180585,0xb175717380585,0xb1758ec580585,0x9eeac3e994585,0xb1758ecfa0585],12,[0x3e0000003e0000,0x680005d0001,0x860005f0001006a,0x5d0001005d0000,0x3e00000000,0x8003e0001003e,0x10068005b0001,0x944003e]),
(#[0xb160e18596505,0xb163ba8596505,0xb16d377947585,0x47cd5e0a40a86,0xa4d35e0a40a86,0x9eb1124084a86,0x421b5e0f2d806,0x421b5e0fbd806,0x9f2a923eb1806,0xa203923eb1806,0xb1375e3eb1806,0xb175623eb1806],12,[0x10bb0005b0001,0x5d00010bb8006b,0x80007900020c84,0x88007c00020070,0xb0007a00020078,0x81005900010078,0x10090007a0001,0x5b000100b00079,0xa8005b00020099,0xb8005f00020098,0xa0]),
(#[0x9eb1123eb1986,0xa2414b617f206,0xb1714b6180586,0xb12a5e0e9cc07,0xb1454a3eb0c07,0xb163aa3eb0c07,0xb177483eb0c07,0xb12a5e0e9cf07,0xb163aa3eb0f07,0x9eeac3e0b0f07,0x344d16929d507,0x9ee12a3eb1507],12,[0x10088006a0001,0x6f000200a1007c,0x7d0001009000b8,0x4a8007d000104a0,0x104b0007f0001,0x6b000304b8007e,0x200c004d004d8,0x204e804f8006b,0x100c004f00059,0x6a000104ca006a,0x4e2]),
(#[0x9eeaa841ed507,0x344d11b441687,0x421091b441687,0x47cd5e0a41687,0x4fdede0a41687,0xa4d35e0a41687,0x4fe8123641687,0xb12a5e0bcd687,0xb1338b0bcd687,0xb12a5e0ca5687,0xb141260ca5687,0x421b5e0e31687],12,[0x502006b0001,0x6f00000077,0xfa005f0001005f,0x100006e0001,0x530007d0001005f,0x100c8007b0001,0x7b000100d0006e,0x5f000000d8]),
(#[0x5683de0e31687,0x421b5e0e79687,0x5683de0e79687,0x568d0b0e79687,0x69065e0e9d687,0x691d260e9d687,0x69065e0f09687,0x421b5e0f99687,0x5683de0f99687,0x421b5e0fbd687,0x5683de0fbd687,0x876f923eb1687],12,[0x7d000100770000,0x540005d000100d0,0x200d800790001,0x300d0053a006a,0xd800c8053c0069,0xf00548006a0002,0x5b0000007c0000,0x100e000790001,0x5f00000550007e]),
(#[0x89cf123eb1687,0xa18a123eb1687,0xa203923eb1687,0xb1375e3eb1687,0xb13cbf3eb1687,0x877d2d3eb1687,0x89dcad3eb1687,0xa197ad3eb1687,0xa2112d3eb1687,0xb1454a3eb1687,0xb14b9e3eb1687,0x8a62843eb1687],12,[0xe800790001,0xf000790001007c,0x100f000690001,0x7600010578007f,0x588007e00010580,0x1059000760001,0x5d00010568005b,0xe8006d00010570,0xe8055a006a0002]),
(#[0x9ecb043eb1687,0xb175623eb1687,0xb177483eb1687,0x8a48924085687,0x9eb1124085687,0xb13cc56179687,0x877d336179687,0x89dcb36179687,0xb14bad7379687,0xa7dffe5489807,0x421095ecad807,0x727995eda9807],12,[0xe00562006a0002,0x100e0006e0001,0x6b00020598007f,0x6b000200f80582,0x7d000001000592,0x7d0000005f0000,0x3e0000007d0000,0x59000000590000]),
(#[0xa7dff837a9807,0x2421d8f9cd807,0xb11f92f9cd807,0xb11f9407cd807,0x727995edcd807,0x729b260bcd807,0xb149b10bcd807,0xb14c390bcd807,0xb14fb40bcd807,0xb1523c0bcd807,0xb178850bcd807,0xb179c90bcd807],12,[0x790000003e0000,0x5d0000007e0000,0x100c9005d0001,0x5f00000128005d,0x132007f0001,0x13a003e0001007d,0x10142005e0001,0x14a007d]),
(#[0x421095ef35807,0x421095f00d807,0x4a33ce929d807,0x4d864e929d807,0x728d89289d807,0x728d8a6c9d807,0x4753de0e9d807,0x53aade0e9d807,0x421baf0e9d807,0x728c980e9d807,0x56133a0e9d807,0x728d3a0e9d807],12,[0xd100dc005b0002,0x15100e100590002,0x3d0000003b0000,0x5b000000590000,0x6a0001006b0000,0x1005900000162,0x59000201610059,0x5900000169016c]),
(#[0x6be88b0e9d807,0x6ec18b0e9d807,0x6fb48b0e9d807,0x719a8b0e9d807,0x728d8b0e9d807,0x73070b0e9d807,0x73808b0e9d807,0xad678b0e9d807,0x7291570e9d807,0x7292ec0e9d807,0x7294300e9d807,0x7295230e9d807],12,[0x5b0002005b0000,0x5b0001018801a2,0x5a0005900030190,0x590000019800f1,0x59000000590000,0x5b000000590000,0x1aa005b0001,0x5900000059]),
(#[0x72975a0e9d807,0x691aef0e9d807,0x7298ef0e9d807,0xa4fcd10e9d807,0x729b271c9d807,0x421b62109d807,0x47cd62e89d807,0x4a2ce2e89d807,0x50d1e2e89d807,0xa4d362e89d807,0x5f918fe89d807,0x702e0fe89d807],12,[0x201b200590001,0x179017c0059,0x1b8005900010079,0x1ca05a800590003,0x3d0000019a,0x3d0000005f,0x5f0000003b,0x3e0000003f])],
[(#[0xa2f68fe89d807,0xb138f7de9d807,0xb13b2ede9d807,0x7292f9589d807,0xb13b33ee9d807,0xb14739ee9d807,0xb14fc4ee9d807,0x729b260ec1807,0xa7dbdb3b09807,0x8619436909807,0x972f436909807,0x728d8b0f75807],12,[0x101002f0001,0x1003d0000003b,0x7e000001c2005b,0x7b0000003e0000,0x1ca005d0001,0x3e0000002f,0x590000005e]),
(#[0x421b62e975807,0xada12e5b6d807,0xa4932a3eb1807,0xa6792a3eb1807,0xa775ae26b1807,0x7290c25cb1807,0x729e5d5cb1807,0xab41ae5cb1807,0xad27ae5cb1807,0xada130e4b1807,0xa7d5e36cb1807,0xb179db6cb1807],12,[0x590001003d0000,0x228006a000101d0,0x201d4006a0001,0x1d902420059,0x2005900000059,0x201e1024a005b,0x1e902520059,0x25a005900020059,0x262007d00020108,0x110]),
(#[0xa7d5e4e6b1807,0xb179dce6b1807,0x98a5e552b1807,0x8a68e5f4b1807,0xa49cc3e0b1807,0xa51d446cb1807,0xab4a0ec0b1807,0xada98ec0b1807,0xb17a02a8b1807,0xa7b5923ed5807,0xb141335ecd807,0xa7f76241ed807],12,[0x1026a00590001,0x5900010238007d,0x1007900000212,0x6e000102700059,0x21c005b00020278,0x288005900010280,0x1180290007d0003,0x2003e00000120,0x298029a003e,0x2f]),
(#[0xa2b6ae5fed807,0xa7f6245fed807,0x9ec7436fed807,0x9ec9cb6fed807,0x9ecd466fed807,0x9ecfce6fed807,0x9ecfcfe9ed807,0xa51d4ac3ed807,0xa7dffe60a1807,0xa5070772a1807,0x860f1dbf79807,0xa7dffdbf79807],12,[0x22900390001,0x3e0000001f,0x3d0000003e,0x1003d0000003d,0x3e00000279005f,0x5f0000003e0000,0x2a8003e0001]),
(#[0xa7dffdf579807,0x97298c6179807,0x9b70506179807,0x9d56506179807,0x9e49506179807,0xb146e56179807,0x81d7396179807,0x861dfd6179807,0xa7d3566179807,0x8625446179807,0x89f1446179807,0x9ed5cc6179807],12,[0x6b0000003f0000,0x6b0000005f0000,0x1036a007b0001,0x3e00000392007b,0x1b0001001f0000,0x3f00000108,0x3f0000007d]),
(#[0xa7deba6179807,0xa7df0b6179807,0xa7dfad6179807,0x92847e6179807,0xa0c17e6179807,0xa6ecfe6179807,0xa7dffe6179807,0xa8d2fe6179807,0xababfe6179807,0xa7e04f6179807,0xa7e0f16179807,0xa7e1426179807],12,[0x2f0001001f0000,0x5b8001f000105b0,0x3e0000003e0000,0x3e0000003f0000,0x102b1001f0001,0x1f00000110003d,0x3e0000003d0000]),
(#[0xa7e1936179807,0xa7e2356179807,0xa7e2866179807,0xa7dfff6f79807,0x8614d2e979807,0x972ad2e979807,0xb14645e979807,0x973543e979807,0x973c39e979807,0xb15a34e979807,0xb15c6be979807,0xb14ba7f779807],12,[0x3e0000001f0000,0x3e0001003d0000,0x1f000003ba,0x370007b0001005b,0x6d0001005d0000,0x380007b00010378,0x388007b0001,0x7b]),
(#[0x9ecc00f779807,0xb15066f779807,0x9ed347f779807,0x9ec55c9979807,0xb14ba89979807,0xb150679979807,0x9ed3489979807,0xa7e0037179807,0x9ec92a7f79807,0xb14baa7f79807,0xb14c4c7f79807,0xb14fc77f79807],12,[0x7b0001001f0000,0x3e000003c2,0x398007b0001001f,0x3a0007b0001,0x108003e0001005f,0x7b0000005f0000,0x3aa007b0001,0x7b]),
(#[0xb150697f79807,0x9ed34a7f79807,0xb155ca7f79807,0xb156bd7f79807,0x9ecc03eb79807,0xb15069eb79807,0x9ed34aeb79807,0xa507112779807,0xb1678f2779807,0xa5154e2779807,0xa50715cb79807,0xb16793cb79807],12,[0x3ca007b0001,0x1007b0000007a,0x1f000003d2007b,0x3b0007b0001,0x3d0000003f,0x7b0000003d,0x318003e0001003f]),
(#[0xa51552cb79807,0xb175832b79807,0xb175839779807,0xa7f784a579807,0xabc384a579807,0xa7dffe622d807,0xa50707742d807,0xb145506401807,0xb14738ec91807,0xb149c0ec91807,0xb1524bec91807,0xb156b9ec91807],12,[0x10320003b0001,0x3e00010118003d,0x1003e00000330,0x3d00020120003d,0x3d000203ba05c0,0x7b000102b405c8,0x5b00000394,0x5b0000005b,0x5b]),
(#[0x9ee133fa91807,0xb163b3fa91807,0xb17751fa91807,0x9ee1357491807,0xb163b57491807,0xb177537491807,0xb1757cda91807,0xb1757fce91807,0xa7e003758d807,0x9ecee5298d807,0x9ecf87298d807,0x86236d298d807],12,[0x5b0000003b0000,0x3d0000007b0000,0x3b0001005b0000,0x3d00000108,0x472003d0003003b,0x5b0001011002b9,0x1005b0000010a,0x412005b]),
(#[0xa7e00d298d807,0xb16920298d807,0xa7ee4a298d807,0x9ed44b398d807,0x9ed44ba58d807,0x86264ce98d807,0x9ed9fee98d807,0xa7e015cf8d807,0xb16928cf8d807,0xa7ee52cf8d807,0xb1743e218d807,0xb178ac218d807],12,[0x20112007b0001,0x103ec041a0073,0x5b000103f4006b,0x2d9005b000102c9,0x102e1005b0001,0x79000102e9005b,0x43c007f000102f9,0x2044c007b0001,0x30359047a003e,0x11a03610464003e]),
(#[0xb17768f98d807,0xb177699b8d807,0xa7f640a98d807,0xa9df6aa98d807,0xa7ef4adf8d807,0xb149c4f13d807,0xb1524ff13d807,0xb149cb7b3d807,0xb152582b3d807,0xb156cbdd3d807,0x9ee13577f1807,0xb163b577f1807],12,[0x10454007e0001,0x3e0000045c007f,0x349046c003e0003,0x351000f00010122,0x103b1005b0001,0x5b000103a9005b,0x1005b000003c1,0x3e000003d1005b,0x7b0000]),
(#[0xb1775377f1807,0x9ed16edbf1807,0xb1775edbf1807,0x9ed44cebf1807,0xb17765d1f1807,0x9edb8d2ced807,0xb160e62ced807,0x9ee13f2ced807,0xb163bf2ced807,0x9ee9ca2ced807,0x9edb912eed807,0xb160ea2eed807],12,[0x48a003d0001,0x422003b00010059,0x7f000000590000,0x7e000000790000,0x5b0000003e0000,0x7d0001007b0000,0x7d00000110]),
(#[0x9ee1432eed807,0xb163c32eed807,0x9ee9ce2eed807,0x9ed44cede9807,0xb1757fd3e9807,0xb1757fdd31807,0x728d8b0e9d987,0x729b260e9d987,0xa7dffe6179987,0xa507077379987,0xb145430e9db07,0xb142c85b25b07],12,[0x7b0000003d0000,0x590000007d0000,0x10429007f0001,0x5900000499003b,0x5a8054c00590004,0x3c000200c005a2,0x3c000205b805c0,0x5d000105b205c8,0x5d0006e000205f0,0x298]),
(#[0xb142c85b6db07,0xb16b485b6db07,0x9ee141a8b1b07,0xb1776e6cb1b07,0x9ee1305e85b07,0xb175717085b07,0xb1758ec285b07,0x9ee8c85fedb07,0x9eeabfabedb07,0xb14135e4b2107,0xb16d30e4b2107,0xb142c85cb2287],12,[0x105d8005b0001,0x6a000001d0007b,0x5e0007f0001,0x1003e0000005b,0x5b00000288003d,0x5b0000006b0000,0x6e0001005d0000,0x5f8])],
[(#[0xb16b485cb2287,0xb16d377086287,0xb141335e86587,0xb16d2e5e86587,0xb142c23eb2887,0xb1454a3eb2887,0xb163aa3eb2887,0xb16b423eb2887,0xb177ea3eb2887,0xb17cfa3eb2887,0xb163aa3eb2a07,0xb1376090b2b87],12,[0x1e9060000750002,0x2500602003b0002,0x5d0002007e0000,0x7b00010230060a,0x610007500010128,0x10618007f0001,0x7e00010620003f,0x630007f00010628,0x6400648005b0002,0x5dc005b0001]),
(#[0xb175624086b87,0xb1758ec286b87,0xb1338b0e9ed07,0xb1338b0e9ee87,0xb175623eb2e87,0xb1758ec0b2e87,0xb142bb0e9f187,0xb142c85cb3187,0xb16d284087187,0xb175624087187,0xb16d377087187,0xb175717087187],12,[0x3e0001003e0000,0x5ec006e000105e4,0x5f4006e0001,0x2006e0000006d,0x1053404a4007e,0x3b00020614007e,0x3f000201380622,0x3e00020140062a,0x3e00030130061c,0x148063404bc]),
(#[0xaf0db76eb3307,0xaf87376eb3307,0xb16d377087307,0x9ee12a3eb3487,0xaf0da83eb3487,0xaf87283eb3487,0xaf0db76eb3487,0xaf87376eb3487,0xb16d284087487,0xb16d377087487,0x9eeaa841ef487,0xb16d376eb3607],12,[0x4e4050400690002,0x104ec00690001,0x6b000204fc003d,0x6a000100e0063a,0x2006a000000e0,0x1063c06520069,0x3a000006440069,0x2064c003d0001,0x101500654006b,0x514005d]),
(#[0x9eeab76eb3c07,0xb1454a3eb4387,0x5caf5e0ea0507,0x89dcb3617c507,0x5caf5e0f9c687,0x421b60cd9c687,0x568d0dcd9c687,0x5caf5e0fc0687,0x421b60cdc0687,0x568d0dcdc0687,0xb1454a3d70687,0xb1454a3e6c687],12,[0x48052c004d0006,0x158020002a00524,0x56d0575005d0002,0x6580545005d0002,0x6f0000005d0000,0x6f0000007c0000,0x10660005d0001,0x79000101510079,0x668005d00010554,0x66d005d0001]),
(#[0x728d8dd0b4687,0x729b28d0b4687,0xb1329dfab4687,0xb14549d2b4687,0xb1454a08b4687,0xb13a883eb4687,0xb13cbf3eb4687,0xb13e033eb4687,0xb143b53eb4687,0xb144063eb4687,0xb144f93eb4687,0x81cf4a3eb4687],12,[0x18806e800590002,0x1a806ea00590003,0x170007d000301a0,0x7f000101600161,0x6880071000206b8,0x690007d00010168,0x30698007d0001,0x178067006a0005b,0x1067d005d0001,0x5b00020685005d,0x5d00020168068d,0x6a806f0]),
(#[0x972aca3eb4687,0xb0cbca3eb4687,0xb1454a3eb4687,0xb1beca3eb4687,0xb2b1ca3eb4687,0xb147d23eb4687,0x8a62843eb4687,0xaeee043eb4687,0xaf67843eb4687,0xb17cfa3eb4687,0xb1454b4cb4687,0xb1376090b4687],12,[0x206b0005d0001,0x106f8056d006f,0x5d000106b8005d,0x6c8004f000106c0,0x6d0007d0001,0x6a0000006a,0x6d8005d0001006a,0x5750748005d0004,0x5f0000066d0700]),
(#[0x568f4cd4b4687,0xb1454ee2b4687,0x729cd16eb4687,0x8a62936eb4687,0xaeee136eb4687,0xaf67936eb4687,0xb149c87cb4687,0xb14c507cb4687,0xb14d947cb4687,0xb175727cb4687,0xb1454a3f68687,0xb13392401c687],12,[0x206e000470001,0x206d507080075,0x101c00128004d,0x6900020710006d,0x69000207180564,0x6e000101790674,0x69c006e00010694,0x17906a4006d0002,0x206dc006e0001,0x106f80700005d,0x180003b]),
(#[0xb141335e1c687,0x421b62ee88687,0x5683e2ee88687,0x81bd924088687,0x8a48924088687,0x9719124088687,0xaed4124088687,0xaf4d924088687,0x81cb2d4088687,0xb147304088687,0xb14c404088687,0xb175624088687],12,[0x3d0000007f0000,0x3d0001005f0000,0x1003e00000188,0x7c00000190007a,0x10198007a0001,0x3b000101a0003a,0x1b0003b000101a8,0x1b8003e0001]),
(#[0xb133949288687,0xb13396e488687,0xb14131e488687,0xb13d675e88687,0x81cb335e88687,0x8a56335e88687,0x9726b35e88687,0xaee1b35e88687,0xaf5b335e88687,0xb142c85e88687,0xb147365e88687,0xb152495e88687],12,[0x10198005a0001,0x3b00010188003d,0x130003e000101a0,0x6f4003e0001,0x1007b0000006b,0x6b00010594006b,0x704006e000106fc,0x2070c003e0001,0x1900138003b]),
(#[0x98a5de5e88687,0x9ed15e5e88687,0xb174245e88687,0xb1774e5e88687,0xb14c4f7088687,0xb175717088687,0xb1454ee77c687,0xb13cc5617c687,0x972848617c687,0xb14740817c687,0xb14c50817c687,0xb14742317c687],12,[0x1800714005b0004,0x590003019001b0,0x1015101b8071c,0x7e00000151007b,0x3e0001007e0000,0x73000730001059c,0x10721005b0001,0x7b00010728006b,0x722005b000101c0,0x73500750001]),
(#[0xb147e4317c687,0xb14c52317c687,0xb1454a3eb4807,0xb142c85cb4987,0xb133924088987,0xb141335e88987,0x88e9b3617d107,0x89dcb3617d107,0x8b4933617d107,0x861248617d107,0x972848617d107,0x88e9b3617d287],12,[0x1073d007d0001,0x5d00010740005b,0x74c006e00010748,0x1c8003b0001,0x5f0000007f,0x5f0000005f,0x1006b0000006f,0x752006a]),
(#[0x89dcb3617d287,0x8b4933617d287,0x861248617d287,0x972848617d287,0xb14135eb09407,0xb14550617d707,0xb14135e97d707,0xb14135eb09887,0xb14550617db87,0x8b4933617e007,0xa197b3617e007,0xa21133617e007],12,[0x6a000100780000,0x76000790002075a,0x768006a00010758,0x3910770005b0005,0x1036803700390,0x7b00010772007b,0x778005b00010391,0x1077a00730001,0x6a00010782006a,0x793005d0001078a]),
(#[0x861248617e007,0x9ec048617e007,0xb142c8617e007,0xb14135eb0a187,0x9ee141ad7e487,0xb1776e717e487,0xb14135eb0a487,0xb16d30eb0a487,0x9ee8dde992487,0x9ee130617e907,0xb17571737ea87,0x9ee130617ec07],12,[0x780079800790002,0x78807a0006a0002,0x79007a8007f0002,0x6b0000005d0000,0x7b8005f0001,0x1005e0000005b,0x6b000001d00059,0x3b0000003b0000]),
(#[0xb17571737ec07,0xb1758ec57ec07,0x9eeac3e992c07,0xb1776e717ef07,0xb14135eb0af07,0xb14135eb0b087,0xb1774dbea7207,0x9ee141aca7207,0x9eeac018a7207,0x9ee8c860cb207,0xb1776e7137207,0x9ee1393d5b207],12,[0x3e0000003b0000,0x5f0001005b0000,0x5d00000940,0x870005d0003005b,0x6a000001f002a8,0x1600208006a0002,0x7f000100590000,0x880006900020878,0x1d8]),
(#[0x9eeab9fb5b207,0x9ee141ad5b207,0xb1776e715b207,0xb1454d6d7f207,0x89fd4a617f207,0xa1b84a617f207,0xa231ca617f207,0x9ee130977f207,0xb142ca117f207,0xb16b4a477f207,0xb14042e97f207,0x9750cae97f207],12,[0x16807e000690002,0x71000200690000,0x5d000101d80888,0x79000007e8,0x790000006f,0x6b0000006a,0x6b00000079,0x79]),
(#[0xaf0bcae97f207,0xaf854ae97f207,0xb16f67e97f207,0xb17d02e97f207,0xb17753057f207,0xb142ce7f7f207,0xb145f87f7f207,0x9edf507f7f207,0xb161d07f7f207,0xb16b4e7f7f207,0xb177547f7f207,0xb17d067f7f207],12,[0x6e0000006b0000,0x5d000200790000,0x75000202b00890,0x6d000002b80898,0x107f8007b0001,0x6d000008a0005f,0x10800006b0001,0x7d000108a8007f,0x808])],
[(#[0x8a6291217f207,0xb142cfc37f207,0x89fd53737f207,0xb1455b8f7f207,0xb145ad317f207,0x9750d4317f207,0x9ee13eef7f207,0x9ee13fc77f207,0x9ee140337f207,0x9ee1409f7f207,0x9ee141417f207,0xaf0dbf417f207],12,[0x6d0000006a0000,0x101f8007a0001,0x5d000107ed005d,0x810007a000107f5,0x1e008b0006b0002,0x2c808b8006b0003,0x7c2006a000301e8,0x6b000100e802d0,0xf0006b000102d8,0xf0006a0001]),
(#[0xaf873f417f207,0x8a67abad7f207,0x9ed355ad7f207,0x8a75e8ad7f207,0x9ee141ad7f207,0x9f5ac1ad7f207,0xa326c1ad7f207,0xaf0441ad7f207,0xaf7dc1ad7f207,0x9ee234ad7f207,0x9ee285ad7f207,0x9ee744ad7f207],12,[0x210006a0001,0x8c0006a0002006a,0x2e0006b000102c8,0x6a0000006a0000,0x818006b0001,0x6a0000006a,0x6b0000006a,0x6a]),
(#[0xa14e5cad7f207,0x9ee141e37f207,0x9ee142197f207,0xb17d13937f207,0xb163c5437f207,0xb17765297f207,0xa7e5cca57f207,0xb163cf997f207,0xb1776e057f207,0xa7e5d03b7f207,0xb16931717f207,0xa7ee5b717f207],12,[0x2e8006b0001,0x1006a0000006a,0x7f00010820007d,0x8d8007d000208c8,0x8e8001f000202f8,0x8f0003f000202f8,0x8f8007f00020300,0x900001f000307d2,0x5f0001030807ca,0x910005f00010908]),
(#[0xaacc6b717f207,0xb172af717f207,0xa7f551717f207,0xa7f5a2717f207,0xb1771d717f207,0xb0fdee717f207,0xb1776e717f207,0xb1f0ee717f207,0xb2e3ee717f207,0xb178b2717f207,0xb17d20717f207,0xb1776ea77f207],12,[0x5f0001006a0000,0x920005f00010918,0x20928005f0001,0x201d80930005b,0x107d20938005f,0x5f00010940005f,0x950004f00020948,0x958007b00020350,0x960005f000101e0,0x968005f0001]),
(#[0xb1776f497f207,0xb16b6af97f207,0xb17772737f207,0xa51560817f207,0xa7ee60817f207,0xaf160d817f207,0xaf8f8d817f207,0xb17778917f207,0xb17b97417f207,0xb17d2c417f207,0xb177cc857f207,0xb17d2f357f207],12,[0x10970005f0001,0x5f00010318002e,0x320002e00010980,0x988003e0001,0x1006e0000006e,0x2e00010990005f,0x828005d00020330,0x998003f00020338,0x9a0007b00030328,0x3480340]),
(#[0xb1776e7233207,0xb14135ea57207,0xb16d30ea57207,0xb14135ea9f207,0xb16d30ea9f207,0xb14135eac3207,0xb16d30eae7207,0xb13fa0eb0b207,0xb0c7b5eb0b207,0xb14135eb0b207,0xb142caeb0b207,0xb14738eb0b207],12,[0x9a8007f0001,0x5d0000005b,0x5e0000005b,0x5b0000005b,0x9b0005f0001005b,0x6d0000005b0000,0x5d0000]),
(#[0xb149c0eb0b207,0xb14a11eb0b207,0xb14ba6eb0b207,0xb14c48eb0b207,0xb156b9eb0b207,0xb163b2eb0b207,0x98be3deb0b207,0xb0f3b0eb0b207,0xb16d30eb0b207,0xb16ec5eb0b207,0xb17750eb0b207,0xb17bbeeb0b207],12,[0x5d0001005b0000,0x7fa005e000203a1,0x5f00000398,0x2005d0000005b,0x103780812005b,0x5d00000070005c,0x5d0002005e0000,0x5d0001038009b8,0x388]),
(#[0xb14136210b207,0xb1506c750b207,0xb17572830b207,0xb14fcd330b207,0xb15255330b207,0xb163bf270b207,0xb16d3e6b0b207,0xb163c0d70b207,0xb16d3f430b207,0xb1758d830b207,0x9ee141b097207,0xb1776e7497207],12,[0x109c0005e0001,0x6a000103c0005b,0x5b000003b8,0x2005b0000006b,0x3d00802005b,0x210005a0001005b,0x6b0001006e0000,0x9d00075000109c8]),
(#[0xb171547acf207,0xb17171cccf207,0x9ed16888f3207,0xb1757288f3207,0x9ee141b4f3207,0xb1744478f3207,0x9ed16889ef207,0xb1757289ef207,0x9ee141b5ef207,0xb1744479ef207,0x9eeac3ee37207,0xb16d3a3a5b207],12,[0x3f809e0005d0003,0x208005d000201f0,0x4d00000170,0x4d0000006d,0x9e800590002005d,0x420006f00010128,0x109f0006d0001,0x5900020428005f,0x5d000001780838]),
(#[0x9ee8d9b6a3207,0x9ee13ef99f207,0x9ee140a99f207,0xb166077b9f207,0xb166587b9f207,0xa32f5b7b9f207,0xa336517b9f207,0xa336a27b9f207,0xb1744e2f9f207,0xb1744e9b9f207,0xb16d38f853207,0xb163bf3053207],12,[0x109f800590001,0x6d00010a00006d,0x438005f00010a08,0x1f80440007d0002,0x10448005f0001,0x5f00010a10005f,0x450007d000307d4,0x5f000104680460,0x480007d00010458,0x6b0000]),
(#[0xb175773053207,0xb163c0e053207,0xb17578e053207,0xa7ef43f053207,0xb1758d8c53207,0xb175937453207,0x9ee141bab7207,0xb174447f6b207,0xb1776e7f6b207,0xb17444808b207,0xb1776e808b207,0x9ee145f51b207],12,[0x4700488006b0002,0x804005b0001,0xa1800590003006b,0x6f00000128081c,0x478082c006e0002,0x5f000100490000,0xa28005f00010a20,0x10498003d0001,0x6900000a30002f]),
(#[0xa3346b811b207,0xb17773911b207,0xaf17f4d51b207,0xaf9174d51b207,0xb1759382f3207,0xb1777982f3207,0xb178bf9ef3207,0xb1744e432b207,0xb178c00f2b207,0xb1776e717f987,0xb14135eb0b987,0xb1774e617fb07],12,[0x1084a006b0001,0x6900020a38006d,0x690001084c0a40,0x1005d00000a48,0x7b00020a50005f,0x7d000102180a58,0xa60007e00020850,0x9a8005f00050854,0x93808f809680878,0x9c009c1005c0003,0x3b000009b0]),
(#[0xb17571737fb07,0xb1758ec57fb07,0x9eeac3e993b07,0xb17774c993b07,0xb1758ecf9fb07,0x9ee130617fe07,0x9ee139737fe07,0x9ee1306180107,0xb175717380107,0xb1758ec580107,0x9eeac3e994107,0xb1758ecfa0107],12,[0x3e0000003b0000,0x7f0000005b0000,0x85a003f0001,0x50004b0002006f,0x3b00000220,0x1003e0000003b,0x3e00010180005b,0x864]),
(#[0xb175717380287,0xb1758ecfa0287,0xb175717380407,0x9ee13060a8587,0xb1757172a8587,0xb1758ec4a8587,0xb175717338587,0x9ee130615c587,0xb1758ec55c587,0x9ebd1dbf80587,0x9ee12fbf80587,0x9ee1302b80587],12,[0x3e0001003e0000,0x3b000007bc,0x3e0000003e,0x3e0000003e,0x3b0000003b,0x1003f0000001f,0x228003a]),
(#[0xaee5d06180587,0xaf5f506180587,0xb145f26180587,0x9ecbfd6180587,0x9ecf276180587,0x9ed2a26180587,0x9ed3446180587,0xa7dffe6180587,0x8a75d76180587,0x9edf4a6180587,0xb161ca6180587,0x9ee1306180587],12,[0x5b0001005b0000,0x9c2005b000109b2,0x1b0000004b0000,0xa78007a0001,0x3e0000003e,0x6f0000003b,0x3b0000003e]),
(#[0x9f5ab06180587,0xaf04306180587,0xaf7db06180587,0x9ee2236180587,0x9ee2746180587,0x9ee3166180587,0x9ee4ab6180587,0xa14e4b6180587,0xb176ac6180587,0xaf17ce6180587,0xaf914e6180587,0xaee1b5e980587],12,[0x7e0000003e0000,0x3b0000007d0000,0x6b0000003b0000,0x3b0000005f0000,0x1f0000003b0000,0xa88006a0001,0x1f])],
[(#[0xaf5b35e980587,0xb142cae980587,0x9ec2d2e980587,0x9ee132e980587,0xb16b4ae980587,0xaf0db0e980587,0xaf8730e980587,0x9ee1357180587,0xb1413ac380587,0xb16d35c380587,0xb175706580587,0xb175710780587],12,[0x6b0000006b0000,0x5b0000005b0000,0x6e0000006e0000,0x5b0000006e0000,0x3e0000003e0000,0x872003b0001,0x3b]),
(#[0x9ecc067380587,0xa4fce77380587,0x9ed34d7380587,0xa506147380587,0xa507077380587,0xb167857380587,0xb171f67380587,0xb174cf7380587,0xaf15f17380587,0xaf8f717380587,0xb0fbf17380587,0xb175717380587],12,[0x1d0001001f0000,0x1007600000258,0x3e00000a82002f,0x3b0000003b0000,0x1f0000003d0000,0x1f0001006d0000,0x3b00000a8a]),
(#[0xb1eef17380587,0xb268717380587,0xb175c27380587,0xb179df7380587,0xb175728180587,0xb175743180587,0x9ee13d7580587,0xb175757580587,0xb17575ab80587,0xb175772580587,0x9ee1406980587,0x9ee140d580587],12,[0x1f0000003b0000,0x10894001f0001,0x3e00000260003b,0x9ba003f0001,0x1003b0000005b,0x3e000103d8003e,0x8a2003e00020258,0x3f000000f8]),
(#[0xb17578d580587,0xb1757b2780587,0xb177612780587,0xb1757cd780587,0xa51643e580587,0xb1757f5f80587,0xb1757fcb80587,0xb17765cb80587,0xa5164a0380587,0xa5164aa580587,0xa7ef4aa580587,0xa51a6b7180587],12,[0x268006d0001,0x3b0000003d,0x3001d0000002e,0x31003e00a90003e,0x3f0000003e0000,0x3100a98002f0002,0x3e0000003f0000,0x2780922001b0003,0x100]),
(#[0xb175887180587,0xb16d50f980587,0xb1758d8180587,0xa516542380587,0xb17213c580587,0xb1753dc580587,0xaf160ec580587,0xaf8f8ec580587,0xb0fc0ec580587,0xb1758ec580587,0xb1ef0ec580587,0xb2688ec580587],12,[0x10228003f0001,0x3e00000318002e,0x320098a002f0002,0x3b0001003e0000,0x100006e00010270,0x3c0001006e0000,0x3e00000078,0x1f0000003e]),
(#[0xb1758fd380587,0xb175911780587,0xb1777a4180587,0xb17a024180587,0xb17be84180587,0x9ebeb361a4587,0x9eeaae61a4587,0xb175717434587,0xb14550630c587,0x9ee130630c587,0xb163b0630c587,0xb1774e630c587],12,[0x3f0000003e0000,0x3d0001003e0000,0x330002e00010290,0x5b0001005b0000,0xaa0003d00020068,0x9c4005b00010894,0x3d0000006f0000,0xaa2003b0001]),
(#[0xb14135eb0c587,0xb16d30eb0c587,0xb17571750c587,0xb1758ec70c587,0x9ebeb36378587,0x9ee1306498587,0xb1774e6498587,0x9ee1397698587,0xb175717698587,0xb1758ec898587,0xb17774c898587,0x9ee13064e0587],12,[0x6e0000006b0000,0x6e0000006b0000,0x3e0000004b0000,0x3e0000003d0000,0x3f0000003b0000,0x7b0001001f0000,0xab2]),
(#[0xb1757176e0587,0xb1758ec8e0587,0x9eeac3e928587,0x9eeab74170587,0x9eeac3e970587,0x9ee1357594587,0x9ee136ef94587,0xb17754ef94587,0x98a5e52594587,0x9ee4b47794587,0x9eea667794587,0x9ed16d2994587],12,[0x3d80aaa003b0002,0x3e00aba003f0002,0x590002005b0000,0x59000102400884,0x6b00000270,0x238007e0001006b,0x4b0002005b0000,0x4b000002200058,0x25800590001]),
(#[0xb1775d2994587,0x9ed16ed994587,0x98a5ef0f94587,0x9eeac0f594587,0x9eeac1cd94587,0x9eeac23994587,0x9eeac2a594587,0x9eeac37d94587,0x9ed3aae994587,0x9ed44ce994587,0x98b2ece994587,0x9ee8dde994587],12,[0x20260003b0001,0x26809ea005b,0xa04005b0001005b,0x2c10ac0005b0003,0x2c9005b00020230,0xa0c005b00030188,0x5b0001019002d9,0xac8005b00020198,0x1005b000002c1,0x5b000002e1005b]),
(#[0x9eeac3e994587,0x9f6443e994587,0xa51643e994587,0x9eec58e994587,0x9eee3ee994587,0xae9860e994587,0x9eeac41f94587,0x9eeac45594587,0x9eeac48b94587,0xb17765cf94587,0xa7ef4aa994587,0xa3346b7594587],12,[0x590000005b0000,0x2680a1a004b0002,0x1c8005b0001,0x2e9005b0001005b,0x5b0000005b0000,0x7e0000005b0000,0x202f9002e0001,0x2780a12006b]),
(#[0xb177738594587,0xada571c994587,0xb176d2c994587,0xaf17f4c994587,0xaf9174c994587,0xb177796d94587,0x9ed1677af4587,0xb175717af4587,0xb1715a2cf4587,0xb1715bdcf4587,0xb1715e2ef4587,0xb1715fdef4587],12,[0x10ae0006f0001,0x7f000002880059,0x10a1400790001,0x3d00000ae8006e,0x6d0000004d0000,0x6e0000006e0000,0x6d0000006d0000]),
(#[0x9eeac3ecf4587,0xb1758eccf4587,0xb175717bf0587,0xb1715bddf0587,0xb1715e2ff0587,0xb1758ecdf0587,0xb16d377c80587,0x9eeabfb6a4587,0xb1758ecea4587,0xb1758ecf58587,0xb1758ecf7c587,0xb175772fa0587],12,[0x6f0000004d0000,0x2380420003e0002,0x10130006e0001,0x2e00020238006e,0x3e000101300429,0x9fa0071000108cc,0xa4a0a3a003b0002,0x2087c003f0001,0x30240088c0039,0x2600488089c003b]),
(#[0x9ee140dfa0587,0xb17578dfa0587,0x9eeac0fba0587,0x9eeac23fa0587,0x9ed44cefa0587,0xb1757f69a0587,0xb1757fd5a0587,0xa5164a0da0587,0xa5164aafa0587,0xb16d5103a0587,0xb1758d8ba0587,0xb1758df7a0587],12,[0x6b0001003f0000,0x8b4005d000208ac,0x8bc001d00030248,0x5d000101a00250,0xad2003e000408c4,0x10431049008d4,0x2f000308dc003e,0x1043108e40ada,0x2f000208ec003e,0x6f00010439090c,0xae2003e000508fc,0x92c091c096407bc]),
(#[0xa516542da0587,0xb174eccfa0587,0xb1753dcfa0587,0xaf160ecfa0587,0xaf8f8ecfa0587,0xb0fc0ecfa0587,0xb1758ecfa0587,0xb1ef0ecfa0587,0xb2688ecfa0587,0xb175dfcfa0587,0xb179fccfa0587,0xb1758f3ba0587],12,[0x4490914002f0002,0x2091c003f0001,0x102400934003d,0x6e00010924006f,0xaea00370002093c,0x944003e0001092c,0x1094c003e0001,0x3e00010954001f,0x95c003b00030964,0x3e000102480238,0x944]),
(#[0xb1758fdda0587,0xb1759373a0587,0xb176364ba0587,0xb17be84ba0587,0xb1758ed054587,0x9eeac3f24c587,0xb1758ed24c587,0xb1758ed270587,0x9eeac3f2b8587,0xb1715e356c587,0xb1715e368c587,0xb1715fe68c587],12,[0x96c003e0001,0x9a4003e0003003e,0x2f000202900451,0x6e000104590994,0x9cc0059000209ac,0x9d4003e000101a8,0x49009dc003e0002,0x6b000100490000,0x1006b00000260,0x138006b]),
(#[0x9eeac3f48c587,0x9eeac3f51c587,0xb1758ed618587,0xb17774d618587,0xb1758ed738587,0xa51a71d7ec587,0xb1758ed7ec587,0xb17593872c587,0xb176365f2c587,0xb1777a5f2c587,0xb17a025f2c587,0xb175717380707],12,[0x1b009f4005b0002,0x6b000100590000,0xa24006f00010a2c,0x4990a34002b0003,0xa44005b00030138,0x39000101b80288,0x2006e00000270,0x101400a62003e,0x3d00030a54006f,0x2028001480a5c,0xa8a0aa0003c])],
[(#[0xb1758ecfa0707,0x9ec0486181787,0x9ec5076181787,0x9ed3446181787,0x9ee1306181787,0x9ed34d7381787,0x9eeabbe181787,0x9ec0486181907,0x9ec0486181a87,0x9edb877729c07,0xb160e07729c07,0x9ee9c47729c07],12,[0xaea0ae2003e0002,0x2f0000002f0000,0x7a0000005f0000,0x10a7c005b0001,0x6b00010ab5005b,0xaf8006b00010af0,0x2a803f800750002,0x10400007f0001,0x408004f]),
(#[0x9ee1390b95c07,0xb160e18595c07,0xb163ba8595c07,0xb160e33595c07,0xb16b543595c07,0xb160e18596207,0xb163ba8596207,0xb160e33596207,0xb16b543596207,0xb142c8642e507,0xb142c86452507,0xb16b486452507],12,[0x6e0001006b0000,0xb08006e00010b00,0x10b18006f0001,0x6e00010b20006f,0xb0a006b00010b02,0x10c21006b0001,0x6e00010c81007b,0xb30006b00010b28,0xbc100730001]),
(#[0x9ee141b09a507,0xb1776e749a507,0x9ee8c86506507,0xb142cde196507,0xb142ce1796507,0xb163b61796507,0xb142ce8396507,0xb145f88396507,0x9edf508396507,0xb161d08396507,0xb16b4e8396507,0xb177548396507],12,[0x20d68006b0001,0xb380d700073,0xbc8007b0001001b,0x10bd0007e0001,0x7300010bd8007f,0xbf1007d00010be0,0x7f0001005b0000,0xbf9007b00010be8,0x7b0000]),
(#[0xb17d068396507,0xb163b89f96507,0xb160dfd596507,0xb163b8d596507,0xa1b7b17796507,0xa231317796507,0x89fd537796507,0xa1b8537796507,0xa231d37796507,0xaf03467796507,0xaf7cc67796507,0x9562e87796507],12,[0x10c01005d0001,0x5b00010b14006b,0xb24006b00010b1c,0x10b42006a0001,0x6e00010b4b005d,0x1005b00000b62,0x5b00000b6b005d,0xb52006e0001,0x5f]),
(#[0xaf03e87796507,0xaf7d687796507,0x9b8f5b7796507,0xaf04db7796507,0xaf7e5b7796507,0xb163b9e396507,0x9edb881996507,0xb160e11996507,0xb160e14f96507,0xb163ba4f96507,0x9ee9c54f96507,0x972ada8596507],12,[0x6e000100590000,0x5b00000b72,0xb5a006e0001005b,0xba2006e0001,0xbaa005b0001007a,0x10bb2005b0001,0x6a00000bba006b,0x5b0000]),
(#[0xb14b0c8596507,0xb14bae8596507,0x8623688596507,0xa1b4888596507,0xa22e088596507,0xa7e0088596507,0x9edccc8596507,0x9ede108596507,0xb0e7618596507,0xb160e18596507,0xb1da618596507,0xb253e18596507],12,[0x10bca006e0001,0x4b00020be20073,0x7a000004100c08,0xc1000780001,0x1007a0000007a,0x5f00010c180079,0xc20005b00010b58,0x10c28005b0001,0xc30004f]),
(#[0x9edeb28596507,0xb161328596507,0xb161838596507,0x9edf548596507,0xb161d48596507,0xb162258596507,0xb162c78596507,0xb163188596507,0x8a78698596507,0xb163698596507,0x97493a8596507,0xa1ba3a8596507],12,[0xb400c38006a0002,0xb480c40006e0002,0xb500c48006b0002,0x6e0001005b0000,0xcc9006e00030c50,0x6e00010b580c58,0xc52006b00020c4a,0xc60006e00020b68,0xc68006e00020b60,0xc70006b00010b70,0x5b0000]),
(#[0xa233ba8596507,0xb0ea3a8596507,0xb163ba8596507,0xb1640b8596507,0xb1645c8596507,0xb164ad8596507,0xb167868596507,0xb168798596507,0xb1691b8596507,0xb1696c8596507,0xb169bd8596507,0xb16a0e8596507],12,[0x10c78005b0001,0x6b00010b68005b,0xc88006b00010c80,0x10c5a006e0001,0x5f00020c8a006b,0x5f000104180c90,0xc92007b00010ca8,0x10c9a007e0001,0x7e00020caa006b,0x2f10ca2]),
(#[0xb16a5f8596507,0xa1c2c58596507,0xa23c458596507,0xa7ee458596507,0x9eebfc8596507,0x9eee848596507,0xb14793a196507,0xb163bca196507,0xb171580d96507,0x9ee13ebd96507,0xb163bf5f96507,0x9ee146c196507],12,[0xcb2006b0001,0xcb8005b0001006a,0x6a0000006b0000,0x10cc0006b0001,0x5f00010cd0007b,0xce0005b00010cd8,0x7b0001004b0000,0xb80007a00010ce8]),
(#[0x9ed6852d96507,0x9edb952d96507,0xb160ee2d96507,0x9edf612d96507,0xb161e12d96507,0x9ee0f62d96507,0x9ee8df2d96507,0x9ee9d22d96507,0xb17163dd96507,0xa7e0174996507,0xb171658d96507,0xb177688d96507],12,[0x2c00311007b0002,0x202c800790001,0x2e00319007b,0x1007b0000005f,0x3f000002d00079,0x2d8032100790002,0x2e80331007b0002,0x20b90003e0001,0x103390cf0006e,0x341007b]),
(#[0xb17165c396507,0xb17768c396507,0xa7e5cca996507,0xa7f54da996507,0xa7f59ea996507,0xa8ec6aa996507,0xb160e1864a507,0xb163ba864a507,0xb160e3364a507,0xb16b54364a507,0x9ee139786e507,0xb16d3886b6507],12,[0x3590cf8006e0002,0x10361007b0001,0x3e00000350003d,0x10b9800780001,0x6e00030349003e,0x40c580b020d78,0xc880b0a0d80006b,0xd79007b00020c52,0xd81005b00010cc8,0x6b0000004b0000]),
(#[0xb16b5178da507,0xb142cbfd46507,0xb16b4bfd46507,0xb141376946507,0xb16d326946507,0xb142cef146507,0xb16b4ef146507,0xb16d36d746507,0xaefe877946507,0xaf78077946507,0x9750d17946507,0xaf0bd17946507],12,[0x6d0000007b0000,0x7b0000006b0000,0x10d18007f0001,0x6b000103b1006b,0x1006b000003a9,0x6d000002b00039,0x5b0000007b0000]),
(#[0xaf85517946507,0xaf0cc47946507,0xaf86447946507,0xb16f1d7946507,0xb16f6e7946507,0xb147408746507,0xb14c508746507,0xb163ba8746507,0xb16b528746507,0x9edb8a3746507,0xb160e33746507,0x9ee8d43746507],12,[0xb6c006b0001,0xb74007900010059,0xccd005d0001,0x3c1006b0001007b,0x5b0001006b0000,0x2006b00000cda,0x102b003b90059,0x5b00000d7b005b]),
(#[0xb16b543746507,0x9ee9c73746507,0xb16b5b2d46507,0xb16b5fd146507,0xb17155878e507,0xb17157378e507,0xb17158e7fa507,0xb171622ffa507,0xb17158e866507,0xb171623066507,0x9edb877aae507,0xb160e07aae507],12,[0xd83005b0001,0xd88006b00010059,0x103d1006b0001,0x5b00010ce2005b,0xd98007b00010d90,0x102c8006b0001,0x7b000203d9007d,0x75000102c003e1,0x3e8007d000102b8]),
(#[0x9ee9c47aae507,0xb160e188f6507,0xb163ba88f6507,0xb160e338f6507,0xb16b5438f6507,0xb171587daa507,0xb17158e9aa507,0xb1715b71aa507,0xb1715bddaa507,0xb1715e2faa507,0xb1715e9baa507,0xb1716231aa507],12,[0x103f000790001,0x7300020410006b,0x7d00020cea0d8c,0x73000104190da0,0x1007d00000da8,0x6b00000dc0007d,0xdc8005b0001,0xdd0005b0001006b,0x7d0000]),
(#[0xb17162d3aa507,0xb17158e9f2507,0xb1716231f2507,0xa507088ba2507,0xb17575b5a2507,0x9ee141eda2507,0x9ee8da59a2507,0x9ed68533a2507,0x9edb9533a2507,0xb160ee33a2507,0x9edf6133a2507,0xb161e133a2507],12,[0x10dd8007d0001,0x7d00010421007d,0x470003e00010428,0x488003e0001,0x200570000006a,0x104300b7a007a,0x7d000102f8007a,0xb82007600010438,0x440007b0001])],
[(#[0x9ee0f633a2507,0x9ee8df33a2507,0x9ee9d233a2507,0xb17163e3a2507,0xb17583d7a2507,0xa5071a0da2507,0xb175840da2507,0xaf1604afa2507,0xaf8f84afa2507,0x9ee14d1ba2507,0xb17585bda2507,0xb163bd8056507],12,[0x3080b8a007b0002,0x7b0001005b0000,0x458007d00010448,0x3380d0c003d0002,0x10b94002f0001,0x3d00000b9c002f,0x670001006d0000,0xd14003d00020350,0xbc2006b00010358]),
(#[0xb175758056507,0xb163c07456507,0xb163c0e056507,0xb17578e056507,0xb17164f256507,0x9edb913376507,0xb160ea3376507,0xb16b5b3376507,0x9ee9ce3376507,0xb160ea9f76507,0xb16b5b9f76507,0x9edb95d776507],12,[0x730002006d0000,0x6b00010bea0bda,0x2004f00000bfa,0x104780cfa007b,0x7b00010471005b,0xdad007300010da5,0x7b0003005b0000,0x102f00d020db5,0x7b00010dbd007b,0xde0]),
(#[0xb160eed776507,0xb16b5fd776507,0x9ee9d2d776507,0xb175800d76507,0xb17164f376507,0xb17166a376507,0xb16d3bedbe507,0xb17162364e507,0xb1715e3496507,0xb1715ea096507,0xb171623696507,0xb17162d896507],12,[0x10de8007d0001,0x7b00010df00073,0xe00001f00050df8,0x299035804790d12,0x10e08005d0001,0x5b00030e10007d,0x4810d1a0e18,0x489007b0001007d,0x10e20007d0001,0x7d00010491007d,0xe28]),
(#[0xb171623846507,0xb17162388e507,0x9ee143371e507,0x9ee147391e507,0x9eeac5391e507,0x9ee147db1e507,0xb1776e821a507,0xb1758d921a507,0xb17773921a507,0xb17d26d662507,0xb1776e84c6507,0xb1758ed8ea507],12,[0x202d0007b0001,0x2d80498006b,0xd22006a0003006a,0x6b000302e002d0,0x2e002d80d2a,0xd32003d0001006b,0x6b0000006d0000,0xd420e30005d0002,0xd520d4a00770004,0x3b000403080300,0x320031804990d60]),
(#[0xb1776e8532507,0xb1758d9532507,0xb177739532507,0xb16d377946e07,0xb16d377947107,0xb16d377947287,0xb16d377653587,0xb14135ec9b587,0xb16d30ec9b587,0xb163b9769b587,0xb16d3a349b587,0xb14135ece3587],12,[0xd5a007f0001,0xd62003f0001003f,0x10ba4005d0001,0x5b00010bbc005b,0xbc4005b00010b22,0x5d0000005d0000,0x5b0000005b0000,0x3a10cd5005b0002]),
(#[0xb16d30ece3587,0xb14139f147587,0xb16d34f147587,0xb16d366b47587,0xb1473f7947587,0xb14bad7947587,0xb14c4f7947587,0xb157117947587,0xb15e077947587,0xb160e07947587,0xb163b97947587,0xb16bf37947587],12,[0x3990e1b005f0002,0x3b003b1005d0002,0x3a803a9005d0002,0x30b0c005b0001,0x3c003c10b34005d,0xbd40bf4005b0003,0xbe4006d000103c8,0x10380005d0001,0x5b00020c14005f,0x5b00010b1b0b1a,0xcdd005b00050c54,0xc7c0b230cdc0b22]),
(#[0x98be447947587,0xb16c447947587,0xb0f3b77947587,0xb16d377947587,0xb16dd97947587,0xb16ecc7947587,0xb16d388747587,0xb16d3d2b47587,0xb16d3d6147587,0xb16d45d147587,0xb16d37796b587,0xb16d3e73a3587],12,[0x20c74005f0001,0x10cbc0c6c005f,0x5b00010c7c005b,0xc84005d00010c84,0x10c8c005b0001,0x5b00010d84005b,0xdba005b00020daa,0xdf2005d000403c9,0x1037803d003d1,0x5b00020cdc005b,0x3a80bfc]),
(#[0xb163c0dfa3587,0xb16d419da3587,0xb16d413377587,0xb1715587fc607,0xb1716b77fc607,0xb1715588f8607,0xb1715738f8607,0xb1716b78f8607,0xb1717088f8607,0xb1715fe378607,0xb17162d778607,0xb1716b7e50607],12,[0x5b0002007b0000,0x6b000103b00cec,0xd9c006b00010d8a,0x6d0000005b0000,0x5d0000005d0000,0x5b0000006d0000,0xe2d005d0001,0x5d]),
(#[0xb1716b7f70607,0xb1744acfa7187,0xb17171cfa7307,0x9ee141b7a7487,0xb174447ba7487,0xb1715be05b487,0xb1715fe25b487,0x9eeac3f05b487,0xb1758ed05b487,0xb1716b7f73487,0xb171708f73487,0xb1758ed279107],12,[0x3e0003005b0000,0x303f003e80d34,0x40804000d3c005d,0x5d0000004d0000,0x6d0000006d0000,0x10410004d0001,0x5d00000418006d,0x3d0002006e0000,0x4200b3c]),
(#[0x9ee147db25107,0xb1744ad8cd107,0xb174448539107,0x9eeac3f255887,0xb1758ed255887,0xb1715fe695887,0xb17162da95887,0xb1716b7f76d87,0xb1716b8223987,0x9eeaa83eb510a,0xb0f7f1c57f20a,0xb17171c63320a],12,[0x40d2c004d0001,0x43804280d5c003d,0x2007f00000448,0x101c00d6c0059,0x6b00010d740075,0xddc006f00010dcc,0x5b0000005d0000,0x4c804c000730002,0x4d004f000720002,0x4d804f0005b0002]),
(#[0xb17171c57f20b,0xb133923eb420f,0xb1412d3eb420f,0xb1412e4cb468f,0xb133923eb4c8f,0xb1412d3eb4c8f,0xb161ca617f20f,0xb1630e617f20f,0xb1719c617f20f,0xb17331617f20f,0xb163b9737f98f,0xb17154737f98f],12,[0x5080518006b0002,0x7b0001007b0000,0x4a0007500030538,0x79000105400530,0x7d00000548,0x55a007d0001007f,0x562007d0001,0x4b0007d0003007f,0x75000205880578,0x5500598]),
(#[0xb161d3779650f,0x421b5e0f30691,0x5683de0f30691,0xaf4d923eb4691,0xb0ba123eb4691,0xb1412e4cb4691,0xaf5b335cb4691,0xb1412d3f68691,0xb141335d68691,0x8610b3617cc91,0x9726b3617cc91,0xaf5f50617f211],12,[0x590002007b0000,0x76000004cb04ca,0x5a004d2005d0002,0x740002006a0000,0x6a000005a204d8,0x5a8007c0001,0x590000007e,0x590000005b]),
(#[0xb0cbd0617f211,0x9edf4a617f211,0xb161ca617f211,0x9f5ab0617f211,0xa1ba30617f211,0xaf7db0617f211,0xb0ea30617f211,0xaf914e617f211,0xb0fdce617f211,0xb16b4ae97f211,0xaf8730e97f211,0xb0f3b0e97f211],12,[0x6e000000590000,0x6a0001007d0000,0x1006a000004e2,0x59000004ea005d,0x5b00a88006a0002,0x5b800740001,0x1006e0000006e,0x80006e]),
(#[0xb1758d817f211,0xaf8f8ec57f211,0xb0fc0ec57f211,0xb145506233211,0xb1774e6233211,0xb14135ea33211,0x9ee1397433211,0xb163b97433211,0xb175717433211,0xb16d3a3233211,0xb17774c633211,0x9eeac37d93211],12,[0x6e0000006e0000,0x88006e0001,0x5c000740001005b,0x740000006d0000,0x760002005b0000,0x5b000005c80aa0,0x4b000200760000,0x5a004f2]),
(#[0x9ee8dde993211,0x9f6443e993211,0xa1c3c3e993211,0xb177738593211,0xb17773f193211,0xaf9174c993211,0xb0fdf4c993211,0xb14550617f991,0xb1774e617f991,0xb14135e97f991,0x9ee139737f991,0xb163b9737f991],12,[0x549005b0001,0x549005900010059,0xae0006f0001,0xae8006b00010077,0x7d300750001,0x5b8003c00010073,0x9c1006d0001,0x4f8006c00010075]),
(#[0xb17571737f991,0xb16d3a317f991,0xb17774c57f991,0xb17774c993991,0x9eeac3ef9f991,0xb1758ecf9f991,0x9f38336181491,0x9ee8c86181491,0x9f642e6181491,0xa1c3ae6181491,0x9ebeb36235491,0x9eeab77435491],12,[0x5b2003c0001,0x100760000005d,0x5d000108f90077,0x77000005a8,0x1005b00000059,0x5d00000502006e,0x77000000370000])],
[(#[0x9ebeb36181611,0x9eeab77381611,0x9eda947796511,0x9f55077796511,0xaf7ae07796511,0xb161827796511,0x9edf537796511,0xb161d37796511,0xb162247796511,0x9f5ab97796511,0xaf7db97796511,0x9ee8807796511],12,[0x77000000370000,0x5b005ba006a0002,0x6a000000780000,0x590000007e0000,0x7e0000007e0000,0x6a0000006a0000,0x590000]),
(#[0x9f63447796511,0xb16b543596511,0xb16bf63596511,0xaf873a3596511,0xb0f3ba3596511,0x9edb877796c91,0xb160e07796c91,0x9ee1397796c91,0xb163b97796c91,0x9ee9c47796c91,0xb16d3a3596c91,0xb16d377946c91],12,[0x5d0001005b0000,0x7500000cdb,0xb69005d0001005d,0x5c005c800740002,0x5b0000005f0000,0x740000005f0000,0xc53005d0001,0x5b]),
(#[0xb171558647212,0xb1716b7b9f992,0xb171708595492,0xb171573593215,0xb17171d173215,0xb1454a3f6b22f,0xb1454b517f22f,0xaf8d82617f22f,0xb0fa02617f22f,0xb142c96f7f22f,0xb16b4ae97f22f,0xb17333e97f22f],12,[0x105d0006b0001,0x5b000105e00075,0x1005d00000943,0x5d000305f0005d,0x306d506f00708,0x730061507e8007d,0x6720673005d0002,0x6e000100780000,0x69b006b000106c9,0x6db005b0001]),
(#[0xb17c60e97f22f,0xb16d3a323322f,0xb17157323322f,0x762e323322f,0xb13392408b9af,0xb141335e8b9af,0xb163b9737f9af,0xb16b51737f9af,0xb1733a737f9af,0xb17c16737f9af,0xb16bf4859652f,0xb16d38864a52f],12,[0x67206a3005d0002,0x69d0680005d0006,0x1006b006980685,0x5f006dd005d0005,0x18066005f506d8,0x4a507f005e8005f,0x4a007f505ed04ad,0x6d50010065804a8,0x6d00678066d0738,0x6c0067d0668073d,0x68d06a5068806a8,0x6e8003d000106a0,0x3d0001003e0000,0x620003b00020618,0x719007b00010711,0x5b0001007f0000,0xc20004b00050722,0x728072007220741]),
(#[0x9f39c8617f237,0xb0c948617f237,0x9f5ab0617f237,0xa1ba30617f237,0xaf7db0617f237,0xb0ea30617f237,0x9ec0496f7f237,0xb142c96f7f237,0xa1c3b0e97f237,0xaf8730e97f237,0x9eeaba3233237,0xb16d3a3233237],12,[0x720000006a0000,0x63a005d0001,0x642005d0001006a,0x6f000100590000,0x6f00000af8,0x1006e0000005b,0x5b00000660005f]),
(#[0xa197b3617f9b7,0xa21133617f9b7,0x9ee139737f9b7,0xb163b9737f9b7,0xa1c3b7737f9b7,0xa23d37737f9b7,0xaf0db7737f9b7,0xaf8737737f9b7,0x9f5ab97796537,0xaf7db97796537,0x9f64388596537,0xb0f3b88596537],12,[0x3c000000590000,0x10550005f0001,0x5b00010648003b,0x1005b00000653,0x7400010550005b,0x5900000092,0xb40005900020059,0xb48006a00010750]),
(#[0x9eeab8864a537,0xb16d38864a537,0xb17155864a538,0xb171558596539,0xb17155864a53b,0xb17155864a541,0xb171558596542,0xb17155864a543,0xb171573596cc3,0xb17171d176cc3,0xb1716b7ba2544,0xb171573596545],12,[0x7600c38004b0002,0x7680c40006f0002,0xce20d91004b0005,0x10cc00c200ce0,0x6b00010ce2005b,0xc18006e00020c20,0x10073000005d0,0x5b000005d8006b,0x10668005d0001,0x79000007b0003d]),
(#[0xb1716b7ba2545,0xb17171d176545,0xb17155864a54b,0x9ee141ad7f9cc,0xb1776e717f9cc,0xb171558649c4c,0xb1715735960cc,0x9ee141ae3654c,0xb1776e723654c,0xb0f826859654c,0xb0fa0c859654c,0x9ee0ad319654c],12,[0x7b8003d0001,0x3006b00000075,0x8c008b809c8006a,0x97009d0005d0005,0x8e8094808d8,0x2005b0000006e,0x208180d68006b,0xb380d70007f,0x1006a0000006e,0xb80005f]),
(#[0xb1632d319654c,0x9ee0fe319654c,0xa2416a319654c,0xb17350319654c,0x9ee0ff099654c,0xa1c83c759654c,0xb0f83c759654c,0xaf8d51759654c,0xb102fe759654c,0xb0fdf9019654c,0xb17155860254c,0xb17155862654c],12,[0x7d000200730000,0x5d000107c80b88,0x2007f000007d1,0x7c207d9007c,0x590000005d,0x100780000006a,0x6d00000b980074,0x6b0000]),
(#[0xb142caee4a54c,0xb16b4aee4a54c,0xb142cb244a54c,0xb142cf264a54c,0x9ed168864a54c,0x9edb88864a54c,0xb160e1864a54c,0xb163ba864a54c,0xb17155864a54c,0xb1ead5864a54c,0xb26455864a54c,0xb171a6864a54c],12,[0x6d0000006b0000,0xcd2006b0001,0x4b0000006b,0xba8006b0003006f,0x6b00000c280baa,0x6b0000006b0000,0x760000004f0000]),
(#[0xb1738c864a54c,0xb17572864a54c,0xb175c3864a54c,0xb171a8364a54c,0xb17158b04a54c,0xb1758d864a54c,0xb17819884a54c,0xb17778cc4a54c,0x9ee139ae9254c,0xb1717086da54c,0xb1715e634654c,0xb16c0f874654c],12,[0xc10006e0001,0x824006e0001006d,0x6d000100750000,0x819006d00010d99,0x8290cf0004d0002,0x47000000760000,0x7b0000006b0000,0x803006b0001]),
(#[0x9ee9e0874654c,0xaf8b70874654c,0xb17356874654c,0xb1758d874654c,0xb17c32874654c,0xaf8d57cb4654c,0xb10304cb4654c,0xb17173454654c,0xb17778cd4654c,0xb1716a35aa54c,0xb0f7f1ce3a54c,0x9ee14f36a654c],12,[0x6b0001007b0000,0x6b0000056b,0x1007f0000007f,0x590001056b005b,0x2006b00000098,0x2082b0d08005b,0x207c00830007b,0x4067008380072,0x7c008400d200072,0x558]),
(#[0x9ee8e87aa654c,0xa1c7eb7aa654c,0xb0f7eb7aa654c,0xaf13d7cea654c,0xb175888a1e54c,0xb1758d9af654c,0xb17591d2f654c,0xb17c8a5af654c,0xb17170d45654c,0xb1758e0a5654c,0xb17591d65654c,0xb17c395e5654c],12,[0x30d2800730001,0x560063808480072,0x1064000720001,0x3f000305600072,0x107c80d500d48,0x5d00010d58007f,0x642005d0001063a,0x8430833007b0003,0xd60003f000107d8,0x84b006e0001,0x6f]),
(#[0xaf8f931b2e54c,0xb1030a5f2e54c,0xb17171d17684c,0xb17171d1769cc,0xb17171d176b4c,0xb16d30eb0eccc,0xb16d3a3332ccc,0xb17155864accc,0xb1715737faccc,0xb17171ccaeccc,0xb1715738f6ccc,0xb1716b78f6ccc],12,[0x5d0001007c0000,0x678005d000100a0,0x20680005d0001,0x68807e0005d,0xe1d005b0002005d,0x30075000007fd,0x5f90d980d9d005b,0x690005d0001,0x5d0000005d]),
(#[0xb17157391accc,0xb1715739aaccc,0xb17171cdaaccc,0xb1715739f2ccc,0xb1716b79f2ccc,0xb16d3a3a16ccc,0xb17171ce3accc,0xb17162d776ccc,0x9eeacab176ccc,0xb16d4c9776ccc,0xb1716b7d76ccc,0xb16d538d76ccc],12,[0x8250e25005d0002,0x4a80dc0005d0003,0xdd8005f00020808,0x610007500010698,0x5d0001007d0000,0x838005b000207ed,0xe2d005d000306a0,0x5d00020de00e28,0x5f000206a80de0,0x5d000106b80de8,0xdf0005b00040570,0x81008000805]),
(#[0x9eead42f76ccc,0xb17171d176ccc,0xb1eaf1d176ccc,0xb2ddf1d176ccc,0xb171c2d176ccc,0xb1744ad176ccc,0xb1749bd176ccc,0xb17c84d176ccc,0xb171723d76ccc,0xb175918f76ccc,0xb17be58f76ccc,0xb17171d296ccc],12,[0x6b00df8005d0002,0x106b8005f0001,0x4f000106c0005d,0x575005d000106c8,0x20615005b0001,0x104ad080d005d,0x5d000100aa005f,0xe00005f00040748,0x20828082d0e08,0x206b80e10005f,0x6d00e28005d])],
[(#[0xb17d29a12eccc,0xb17c3aa32eccc,0x9eeab7ae93ecc,0xb171708ba50cf,0xb1716b7ba2550,0xb17171c57fcd1,0x9ee13061805d1,0xb1774e61805d1,0xb1758ec5805d1,0x9eeac3e9945d1,0xb17774c9945d1,0xb1774e6180751],12,[0x6d8005f0001,0x6e0004700010075,0x10858003f0001,0x7b00030860003d,0x8680a680a70,0x3d0000003e,0x8c1005b0002003e,0x8d9003e000106e8,0xa800aa8003c0002]),
(#[0x9ee1397380751,0xb17774c580751,0xb17774c994751,0x9eeac3efa0751,0xb171547729c51,0xb1716b7ba2251,0xb1716b7ba23d1,0xaf13ba7796551,0xaf8d3a7796551,0xb171551996551,0x9edb888596551,0xb0f7d58596551],12,[0xa7a0ab0005d0002,0xa920ab8003e0003,0xad0003e00030a9a,0x5d000308d10ad8,0x208680aca0ac2,0x1087009e0003d,0x3900020878003f,0x59000008800888,0x7a000000740000,0x7a000000760000]),
(#[0xb1733b8596551,0xb177588596551,0xb171622d96551,0x9ee14ca996551,0xb1776e7596551,0xb17778cb96551,0xb177790196551,0xb1781d8996551,0xb17155864a551,0xb17157364a551,0x9ee1397892551,0xb17c167946551],12,[0x3b0000005b0000,0x108c0007b0001,0x3d000108b8007a,0x1003e00000950,0x3e00010b98003e,0x6b000009a1,0x1002f00000075,0x8900039]),
(#[0xb171573746551,0xb1715587fa551,0xb1715737fa551,0xb1716b77fa551,0xb1717087fa551,0xb171547aae551,0xb171547baa551,0xb1716b79aa551,0xb1715589f2551,0xb1715739f2551,0xb1716b79f2551,0xb1717089f2551],12,[0x890005d0001,0xd9d00730001006b,0x8b80601003b0002,0x109c9006b0001,0x3d00010898003d,0x4b0003d000208a8,0x9e8006b00010578,0x75000100750000,0x9f1007300020618,0x620]),
(#[0xb163b97c16551,0xb1716b7aa6551,0xb1716b7aee551,0xb1716b7b7e551,0x9ee141b7a2551,0xb163c517a2551,0xb17161fda2551,0xb1716233a2551,0x9ee14c79a2551,0x9ee14cafa2551,0xb163ce95a2551,0x9ee14f37a2551],12,[0x2094000750001,0x1064809f9003b,0x3a00020918003f,0x6f000009300880,0x208c800750001,0x108d00b7c007d,0x77000208d8003d,0x3d000108e00b7c,0x908005d000108e8,0x8a00b82003d0003,0x580]),
(#[0xb1716b0fa2551,0x9ee15045a2551,0x9ee8e87ba2551,0x9ee9db7ba2551,0xa1c7eb7ba2551,0xa2416b7ba2551,0xb0f7eb7ba2551,0xb1716b7ba2551,0xb1eaeb7ba2551,0xb2ddeb7ba2551,0xb174447ba2551,0xb1776e7ba2551],12,[0x308f800770001,0x58809000b8a003f,0x5d0001003d0000,0xa10005d00030910,0x5d000105900920,0x938007500010928,0x10940003d0001,0x4f00010948003d,0xa20007500020950,0xa28003d00030958,0x8a80980]),
(#[0xb17c2d7ba2551,0xb1716bb1a2551,0xb1716c53a2551,0xb1716c89a2551,0xb1716f7da2551,0x9ee9e08ba2551,0xaf13d7cfa2551,0xaf8d57cfa2551,0xaf1428cfa2551,0xb173098da2551,0xb17c394ba2551,0xb17774d056551],12,[0x10960005f0001,0x3d00010968003d,0x978003d00010970,0x20980003f0001,0x109880a09007a,0x76000105900076,0x10076000000b2,0x3b00000990005d,0xa1800730001]),
(#[0xb17171d0c2551,0xb1715e3376551,0xb17162d776551,0x9eeacab176551,0xb1716b7d76551,0xb17170f976551,0xb0f7f1d176551,0xb17774d176551,0xb17c33d176551,0xb1716b7f6e551,0xb17774def6551,0xb177779cf6551],12,[0x73000000750000,0x10e2d00750001,0x5d000106f0003b,0x1007500000960,0x77000106f80075,0x3005f000008a8,0x8b009580a20003b,0xd5a086000350006,0x18091006180908,0x5e00a50005d0004,0x5980990]),
(#[0x764f9ef6551,0xb17774e256551,0xb17778e52e551,0xb177791b2e551,0xb1781da32e551,0xb17c3aa32e551,0xb17c8ba32e551,0xb17d2da32e551,0xb1716b7ba2cd1,0xb17171d176cd1,0xb1715479475d1,0x9eeab77893ed1],12,[0xb3809d8003f0018,0x97807b008780859,0x8e009480d4a08d0,0x8c805e00a580958,0x99808f00a390888,0x18090004b804b0,0x36000406480930,0x98806200a310d62,0x10a4100760001,0x3f00020a49003b,0x77000106280a60,0xba003f00010598,0x4b80630003d0002,0x109a800750001,0x5d000107000075,0x47000009b8]),
(#[0xb1716b7ba4651,0xb17171d178651,0xb1716b7ba47d1,0x9eeac3f05d151,0xb1716b7f75151,0xb1716b8095151,0x9eeace8125151,0xb171709125151,0xaf11f1d525151,0xaf8b71d525151,0xb1744d9cfd151,0xb1744ee535151],12,[0x109d0003d0001,0x7d00010708003d,0x9e8005d000209d8,0xa28003b00020a18,0xa30003b00020a00,0xd2c006d00040a08,0x207100a0809f0,0x309f80a38003d,0x71806520a400069,0x10a4800690001,0x7600010a500075,0x653]),
(#[0xb17171d3758d1,0x9ebeb3618165a,0x9eeab7738165a,0x9eda94779655a,0xaf8b54779655a,0xb17162639655a,0x9eeaca079655a,0xb171547796cda,0xb1715477987da,0xb17171cfa47da,0xb1716269a50da,0x9eeaca0da50da],12,[0x370000005f0000,0x10a7a00760001,0x6a00010a82006a,0xac8007e00020a88,0xa6a006e00030a90,0x7600010a980ac0,0xaa8007e00010aa0,0x6080a7000760004,0x7f00010ab80ac2,0xb7b006b00020ad2,0xada]),
(#[0xb171708ba50da,0xaf8b71cfa50da,0xb17170f7a4c68,0xb17171d059868,0xb17171d1790eb,0xb163ba8596cee,0xb160e33596cee,0xb16b543596cee,0xb17155864c66e,0xb1716b7ba47ee,0xb1716a35ad0ee,0x9edaa44fa50ee],12,[0x10ae0006f0001,0x4f00010ae8006b,0xb00006e00010d3c,0x20b18004b0001,0x30cea0d8c006b,0xbcb0c910da0007d,0xca90da8006b0003,0xb28006b00010be3,0xb38007d0001,0xb93007800020076,0xb92]),
(#[0xaf8b644fa50ee,0xa1c838afa50ee,0xaf8da095a50ee,0xb1735001a50ee,0x9ee0ad37a50ee,0xb1632d37a50ee,0x9ee0fe37a50ee,0xa2416a37a50ee,0xb1735037a50ee,0xb164716da50ee,0xb173506da50ee,0x9ee89745a50ee],12,[0xb9b00780001,0x7800000059,0x6a0000005f,0x740000007f,0x6a0000006a,0x5f0000005f,0x59]),
(#[0xaf8b6b45a50ee,0xa1c83c7ba50ee,0xb0f83c7ba50ee,0xb102fe7ba50ee,0xa1c8422da50ee,0xb17170f8350ee,0xb16bf63c590ee,0xb1716342590ee,0xb1716378590ee,0xb0f7e7b0590ee,0xb1623996590ee,0xb171ba96590ee],12,[0x6a000000590000,0x590000006a0000,0x5b0000006a0000,0x6e000200730000,0x6e00020cf20d0b,0x7a00000cfa0d13,0x10780006b0001,0x788006b]),
(#[0xb17d6f96590ee,0xb1716a02590ee,0xb1716a38590ee,0xb1716a6e590ee,0xb163d010590ee,0xb16c0a7c590ee,0xb173517c590ee,0xb17d717c590ee,0x9ee9e0f8590ee,0xb0f7f0f8590ee,0xb171c1f8590ee,0xb17356f8590ee],12,[0x10790007b0001,0x6a00000750005b,0x30758005b0001,0xb600bea0bda006b,0xbfa00730001,0xb70005b0001006a,0x5b0000006a0000,0x6a000000760000]),
(#[0xb17773f8590ee,0xb0f7f12e590ee,0xb0f842d0590ee,0xb0fa28d0590ee,0xb1717272590ee,0xb171708f050ee,0xb1716b84810ee,0xb1716a40c90ee,0xb1716b18c90ee,0xb1717094c90ee,0xb1717100c90ee,0xb17171d05956e],12,[0x6a000000730000,0x10b50006e0001,0x5b00000b70006a,0x20d31006b0001,0x10b880d48007b,0x7d00010d50007f,0xd59007b00010d22,0xd2a0d61007b0002,0xba8004b0001])],
[(#[0xb17171d0596ee,0xb16d38874986e,0xb16d38876d86e,0xb1715587fd86e,0xb1717087fd86e,0xb17155882186e,0xb1715589d186e,0xb17171cdd186e,0xb1715589f586e,0xb1717089f586e,0xb16d388a1986e,0xb1715fe25986e],12,[0x10bb0004f0001,0x6b00020be2006d,0x6d00000bd20bf2,0x10d69006d0001,0x4f00030e24006e,0x20c000bc80dd1,0x107200dc9004d,0x6d00000bc80053,0xbc8004b0001,0x6b]),
(#[0x9eeac3f05986e,0xb171630c5986e,0xb17167b05986e,0xb16d4c965986e,0xb17169965986e,0x7640965986e,0xb16d4e7c5986e,0xb1716b7c5986e,0x76427c5986e,0xb171708c5986e,0x9eead42e5986e,0xb171712e5986e],12,[0x50c08004b0001,0xcfa0e010e09006e,0x6f00000af00cf8,0xbb20bb0004b0003,0x7a0006e00020020,0xdb1006f000c0760,0xc300b000db40b02,0xca20bca0ca00c08,0x607a807980bc8,0xbba0bfa0bb8006b,0x100280c700bf8,0x6f00140c20004b,0xba00b0a0db90cea,0xba20b080dbc0ce8,0xbda0bd20cb00b11,0xbd80bd00cb20b14,0x77b00280c680c60,0x10c20006e0001,0x4f00020728004f,0x7680c20]),
(#[0xb17171d05986e,0xb1eaf1d05986e,0xb26471d05986e,0xb171c2d05986e,0xb173a8d05986e,0xb1758ed05986e,0xb175dfd05986e,0xb171723c5986e,0xb17174225986e,0xb17170f97986e,0xb171c2d17986e,0xb1717087fe2ee],12,[0x10c20004b0001,0x4f00010c28006b,0xc48007600010c30,0xcb80c68004f0002,0x30c90006d0001,0xc980c020e34004f,0x10c20004f0001,0x5d00000c20004b,0x6b0001005d0000,0xd73]),
(#[0xb1717089f62ee,0xb171708d7a2ee,0xb17170921e2ee,0xb17171d6422ee,0xb1717095362ee,0xb17171d178673,0xb17171d1787f3,0xb17171d059873,0xb17171d17b4f3,0xb17171d17b673,0xb17171d4964f3,0xb17171d93a4f3],12,[0xdcb005b0001,0x2006b0000005b,0x10d000d40005b,0x5b00010ddb006b,0xdc5005b00020730,0xd78005500010738,0x30da0004e0001,0xdb00e350dd5005d,0xdc80dcd005b0003,0xddd005d00040740,0xdf80de80dd8])]
])

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def level6 : Table := (219,[
[(#[0x63290d168e40781,0xee099b5e0a40781,0x63290d15ec40a81,0x81d39095ec40a81,0x8b14db5e0a40a81,0xcf6cdb5e0a40a81,0xfb905b5e0a40a81,0xe4ce0d5e0a40a81],8,[0x1007b0002,0x1001d8007d0003,0x520007d00010008,0x19001c007f0002,0x2a007b0001,0x708007d0002007b,0x7b0002003a,0x30]),
(#[0xf7a13c5e0a40a81,0xfbe6c58b0a40a81,0xc9190d123640a81,0xcf814d123640a81,0xe4e2f8923640a81,0xee206c923eb0a81,0xee51c8923eb0a81,0xee51d62d3eb0a81],8,[0x400008007e0002,0x21004a007f0002,0x500052007e0002,0x58005a007f0002,0x590062007d0002,0x10068007e0001,0x7f00021178007d,0x200078]),
(#[0xee60174a3eb0a81,0xee1e0d124084a81,0xee6005924084a81,0xee6013335e84a81,0xee51d6336178a81,0xee6014c86178a81,0xee5ffc5e0f09202,0x63290d16929d802],8,[0x180070007d0002,0x381a08007d0002,0x101a10007d0003,0x7c007f00020040,0x2007d00000048,0x900500080007e,0xac00b40d230063,0x8800a000a900b1,0x77000200900098,0x910090]),
(#[0x81c5cd16929d802,0xc9190d123b09802,0xee51c8923eb1802,0xee51d62d3eb1802,0xee1e0d1241ed802,0xee60059241ed802,0xee60132d41ed802,0xee51d6336179802],8,[0x77000000770000,0xb816b200760004,0x77000100a80098,0x40077000016aa,0xb900a01aec0077,0x17d40077000100b0,0x770000]),
(#[0x10a23bc5e0f08d83,0x10a2a2aa83eb0d83,0x109cd5b5e0e9d803,0x109e1c3de0e9d803,0x109e1cd0b0e9d803,0xe2ba0d123b09803,0x109e7f8923eb1803,0x10a1588923eb1803],8,[0xc80d1b007b0002,0xd027c0007b0003,0xd8007d000100c0,0xe000c0007b0002,0xf80df4007f0002,0x7b0001005f0000,0x7b000013ea]),
(#[0x10a32f5923eb1803,0x109e1d0de3eb1803,0x10a23c95e3eb1803,0x10a15962d3eb1803,0x10a302a2d3eb1803,0x10a23d74a3eb1803,0x10a3056283eb1803,0x10a332f283eb1803],8,[0xe81682007d0002,0x1001184005b0002,0x10108007d0001,0x7d000300c8007d,0x100f00120167a,0x7f000113f2007b,0x168a007f00010128]),
(#[0xee6025de5cb1803,0x10a332f2e5cb1803,0xee6025e76eb1803,0x10a3056376eb1803,0xee494b336179803,0x10a1150b36179803,0x10a1596336179803,0xee5ea6b36179803],8,[0x1100130005b0003,0x16a2007f000200d8,0x1692005d00040118,0x300e000d012bc,0x1381394169a007f,0xe800f0007f0002,0x140202a007f0002,0x14820b2007f0002,0x5f0000]),
(#[0x10a23d7506179803,0x10a23d335e979803,0x109e42c923eb4b03,0x10a20ec923eb4b03,0x109e1cd1490b4b03,0x10a23c59490b4b03,0x10a20fa335cb4b03,0x10a23d4c85cb4b03],8,[0x150259a007d0002,0x20f4221c005b0003,0x142b007b00010158,0x7b0001007b0000,0x108007d00010100,0x7b0001007d0000,0x1483]),
(#[0x10a20fa33617cb03,0x10a23d4c8617cb03,0x10a23d3336308b03,0x10a2a0048617f203,0x10a2a28c8617f203,0x10a2a28d17793203,0x10a2a2ab88593203,0x10a29feb36180583],8,[0x1501fab007d0002,0x148265b007f0002,0x15820dd007b0002,0x12da0007f0001,0x7f00020110007d,0x7f000201183018,0x7d000100f82fa9,0x120]),
(#[0x10a2a2aae6180583,0x10a2a2ab77794583,0x10a2a28d17796503,0x10a2a2ab88596503,0x63290d16929d804,0x81c5cd16929d804,0x109cd5b5e0e9d804,0x109e1c3de0e9d804],8,[0x1280130007d0002,0x1383264007f0002,0x5f0002007d0000,0x7f0000014036c0,0x7d0001007f0000,0x168007b00010160]),
(#[0x109e1cd0b0e9d804,0xc9190d123b09804,0xee51c8923eb1804,0x10a32f5923eb1804,0xee51d62d3eb1804,0x10a302a2d3eb1804,0x10a3056283eb1804,0x10a332f283eb1804],8,[0x1810dc4007e0002,0x7e0001005f0000,0x18ba007d00020198,0x179a007e00010170,0x17801a0007e0002,0x101a8007e0001,0x19ca007e]),
(#[0xee6025de5cb1804,0x10a332f2e5cb1804,0xee6025e76eb1804,0x10a3056376eb1804,0xee1e0d1241ed804,0xee60059241ed804,0xee60132d41ed804,0xee494b336179804],8,[0x18901b0005b0003,0x1d12007f00020160,0x1b62005d00030191,0x7f0002016812b4,0x5f000001b81384,0x10199007d0001,0x7e000317c4007b,0x17001781fb2]),
(#[0x10a1150b36179804,0xee51d6336179804,0xee5ea6b36179804,0x10a2a0048617f204,0x10a2a2130617f204,0x10a2a2139737f204,0x10a2a2aba317f204,0x10a29feb36180584],8,[0x1c01fba007e0002,0x2212005f0001,0x2d50007e0001005f,0x20188007d0001,0x201903218007f,0x201802ef0007d,0x1a030aa006e]),
(#[0x10a2a2aae6180584,0x10a2a2ab77794584,0x10a2a21397796504,0x10a2a2ab88596504,0x63290d16929d805,0x81c5cd16929d805,0x109cd5b5e0e9d805,0x109e1c3de0e9d805],8,[0x1a801b0007d0002,0x325432a4006f0003,0x2007d000001b8,0x1c035f8006e,0x5cc007f0001007f,0x201c8007d0001,0x1d00e9a007d]),
(#[0x109e1cd0b0e9d805,0xc9190d123b09805,0xe2ba0d123b09805,0x109e7f8923eb1805,0xee51c8923eb1805,0x10a1588923eb1805,0x10a32f5923eb1805,0x109e1d0de3eb1805],8,[0xdcc0ea2007e0003,0x2005f000001f1,0x1078c078d005f,0x7e000113fa007b,0x2007b00000218,0x101e016c2007d,0x208007d]),
(#[0x10a23c95e3eb1805,0xee51d62d3eb1805,0x10a15962d3eb1805,0x10a302a2d3eb1805,0x10a23d74a3eb1805,0x10a3056283eb1805,0x10a332f283eb1805,0xee6025de5cb1805],8,[0x210007e0002,0x116ba007f0001,0x7e0002118c007d,0x7f000101e80220,0x228007e00021402,0x16ca007f00010008,0x1f90230005b0004,0x1c801d8])],
[(#[0x10a332f2e5cb1805,0xee6025e76eb1805,0x10a3056376eb1805,0xee1e0d1241ed805,0xee60059241ed805,0xee60132d41ed805,0xee494b336179805,0x10a1150b36179805],8,[0x20116da007f0002,0x128416d2005d0003,0x1354007f000201d0,0x1a64003f00010238,0x10219007d0001,0x7e0002179c007f,0x7e000201e001e8,0x2401fc2]),
(#[0xee51d6336179805,0x10a1596336179805,0xee5ea6b36179805,0x10a23d7506179805,0x10a23d335e979805,0x10a2a0048617f205,0x10a2a2130617f205,0x10a2a2139737f205],8,[0x7e0003005f0000,0x102481fca2224,0x7d00021fd2007d,0x7f0002024925a2,0x7e0001025020b4,0x1f8007d00012d58,0x2e0c3020007f0003,0x200]),
(#[0x10a2a2aba317f205,0x10a29feb36180585,0x10a2a2aae6180585,0x10a2a2ab77794585,0x10a2a21397796505,0x10a2a2ab88596505,0x63290d168e40a86,0xee099b5e0a40a86],8,[0x1f02ef8007d0002,0x30220007e0001,0x1002280230007d,0x238321c007f0002,0x2350b005d0001,0x402403600006e,0x25902700271007c,0x2a0007c00040258,0x26002680280]),
(#[0x109cd5b5e0f09806,0x10a29f1123eb1806,0x10a23bc5e0f08f07,0x10a2a2aa83eb0f07,0xee5ffc5e0f09507,0x63290d15ec41687,0x81d39095ec41687,0x63290d168e41687],8,[0x2890291007b0004,0x7f000402880290,0x278029802a902b0,0xccb0cd3007b0003,0x27b8007b000402e0,0x502d802e827b0,0x3000cc527aa006b,0x6f000302f002f8,0x4030a03580362,0x31203610364006f,0x3a2007d00030310,0x3180398]),
(#[0xcf6cdb5e0a41687,0xee099b5e0a41687,0xcf814d123641687,0x109cd5b5e0e9d687,0x109e1c3de0e9d687,0x109e1cd0b0e9d687,0x109cd5b5e0f09687,0x109e1c3de0f09687],8,[0x43803ea007e0004,0x7c0004032203b8,0x32803c8044003fa,0x4500452006f0004,0x7e000403300332,0x3800368034827d2,0x27d827ca007d0005,0x50370033802b8,0x340035027d4007b,0x79000403880378,0x39003d003d827e0,0xd2d27e8007d0004,0x4000408]),
(#[0x10a1588923eb1687,0x10a29f1123eb1687,0x10a15962d3eb1687,0x10a29fead3eb1687,0x10a1596336179687,0x6318e1dbec89807,0x109cd5095ec89807,0x109e1cd08b889807],8,[0x41027f8007d0004,0x7d000403c00418,0x3a8042004282800,0x27f22810007f0005,0x403f003e002c8,0x430280a2818007f,0x2822007d000403b0,0x45804480460,0x578007b0001005f,0xb980b9a007e0003,0x710]),
(#[0x109e1cd092489807,0x10a23c5892489807,0x109e7f88b0a89807,0xee51c88b0a89807,0x10a15888b0a89807,0x10a32f58b0a89807,0x10a23c9570a89807,0x10a3056210a89807],8,[0xba00ba2007f0002,0x6680ba8007d0002,0x10bea007b0001,0x7b00000bc0005f,0x4680bca007b0002,0x6a80bf0007d0002,0x6f80bd0007e0002]),
(#[0xee1e0d0fe489807,0xee60058fe489807,0xee494b335489807,0x109e1cd0b0b3d807,0x10a23c58b0b3d807,0x109bf8d15eda9807,0x109e1b915eda9807,0x109e7ef5e0ba9807],8,[0x5f0001005f0000,0x46a007e00020bd8,0xbfa007e00020468,0xc0a007d00030bf8,0x7d000106a00c00,0xc7a007e00020478,0xc5a007b00020b91,0xba1]),
(#[0xee51bf5e0ba9807,0x10a157f5e0ba9807,0x10a32ec5e0ba9807,0xee6025d10ba9807,0x10a332f210ba9807,0xee1e03e2e5a9807,0xee5ffc62e5a9807,0xee494b2d37a9807],8,[0x20bd9006f0001,0x3067a0ba9007d,0x4800c620c82007e,0xbb10be1005b0003,0xc8a007f00030478,0x5f00000bb90c6a,0x20bc1006f0001,0x4800812007e]),
(#[0x4e73a1dbedcd807,0x109bf8d15edcd807,0x109cd5095edcd807,0x109e1c3de0bcd807,0x10a23bc5e0bcd807,0x10a32ec5e0bcd807,0x109e1cd0b0bcd807,0x10a23c58b0bcd807],8,[0x3080311005f0003,0x341007e00030489,0x7e000404a00498,0x490033902b90c92,0x4b00c20007e0003,0xca2007e000304a8,0x7e000304c80c38,0x304d00c400caa,0x4c00c290c9a007e,0xc310cb2007f0003,0x4b8]),
(#[0x10a32f58b0bcd807,0x10a23bc5e0bf1807,0x10a23c58b0bf1807,0x109cd5095ef59807,0xee60058b0e0d807,0x63290d15f079807,0x81d39095f079807,0xe2ba0d123a79807],8,[0x2d10cba007f0004,0x7a000204d80c49,0x7b00030cea0d02,0x40c510cfa0d0a,0x4e003490354007d,0xcf4005b0005049a,0x4e80ce10cd90d11,0x369037c007f0003,0x374007e000404e0,0x20d3103710d34,0xd390d3c007f]),
(#[0x63290a3d929d807,0x63263416929d807,0x63289396929d807,0x63290d16929d807,0x6bb40d16929d807,0x6f434d16929d807,0x743f0d16929d807,0x793acd16929d807],8,[0x7f0000007f0000,0x511007b0001,0xd42007f0003007f,0x5f000305d00318,0x104f005d805f4,0x5f000204f8005f,0x5e005fc]),
(#[0x7cca0d16929d807,0xf73d0d16929d807,0x81c5ceab929d807,0x633388d8929d807,0x79489b58929d807,0x63290d16c89d807,0x81c5cd16c89d807,0x81d39096c89d807],8,[0x504065c007a0005,0x30518052c0584,0x5e803280601005f,0x6640d53007e0004,0x5f000105d40d4a,0x2005f000004f8,0x302f12828007f,0xd4a039c2830007a,0x3a42831007f0004,0xd440d52]),
(#[0x63290d17a09d807,0x81d39097a09d807,0x109cd5b5c289d807,0x109cd5b5d6c9d807,0x109e1cd0a6c9d807,0x632914630e9d807,0x81d397e30e9d807,0x109cd59780e9d807],8,[0xd6003a9007d0003,0x3b4007e000604e8,0xd6803b10d5c0d6a,0x500007d00010d59,0x20508007b0001,0x30d710d7c007e,0x5d80ea80eb2006f,0xeb10eb4006f0004,0x7e000105f005f2,0x570]),
(#[0x109cd5b0d0e9d807,0x6331295e0e9d807,0x109cbeede0e9d807,0x109cce1de0e9d807,0xabd45b5e0e9d807,0xc29c5b5e0e9d807,0xcf6cdb5e0e9d807,0xe2a59b5e0e9d807],8,[0x560007b0001,0xd90007d0003004f,0x7b0001051a0528,0x598005d00010538,0xeb80ee2007f0003,0xec0005f00010548,0x5500ec8007f0002]),
(#[0x1063e1b5e0e9d807,0x106f45b5e0e9d807,0x109171b5e0e9d807,0x109cd5b5e0e9d807,0x10a839b5e0e9d807,0x10b39db5e0e9d807,0x109d30d5e0e9d807,0x109d56cde0e9d807],8,[0xed003c9006f0002,0x3d12838007d0004,0x7c000105580ed8,0x560007d00012840,0x10568007d0001,0x7e00030560005f,0x3051005800e38,0x58806080eea007b])],
[(#[0x109d8bf5e0e9d807,0x109dc11de0e9d807,0x109de715e0e9d807,0x10a30135e0e9d807,0x109e1c5730e9d807,0x81d3a0bf0e9d807,0x109cd62540e9d807,0x109e1cc690e9d807],8,[0x5980610007d0002,0x5a00ef2007e0002,0x5b00e22007a0002,0x5b80ef8007d0002,0x3dc2848007b0004,0x4f0002055a0f02,0x7d00040e400e42,0x54806080f080f12,0xd990df4007f0002]),
(#[0x109e1ccba0e9d807,0x109d8c88b0e9d807,0x109dc1b0b0e9d807,0x109de7a8b0e9d807,0xabe8cd0b0e9d807,0xc2b0cd0b0e9d807,0xcf814d0b0e9d807,0xe2ba0d0b0e9d807],8,[0xda10dd400790003,0xe72007e00040530,0x5062004b20da9,0xf180e7a0f82007f,0x7b000404ba0db1,0x5a80db90e6a0e82,0xe200e0005f0004,0x7e000406900692,0xdd90f200ddc0f22,0xf280f2a006f0002,0xde40f32007e0004,0xde10f30]),
(#[0x106528d0b0e9d807,0x10708cd0b0e9d807,0x109e1cd0b0e9d807,0x10a980d0b0e9d807,0x10b4e4d0b0e9d807,0x109e42c8b0e9d807,0x109ead18b0e9d807,0x109f7a20b0e9d807],8,[0xf3a03fc006f0004,0x6f00040f3803f9,0xf4004010dec2850,0xdf10df4007e0002,0xdf90dfc007f0002,0xe010e04005f0002,0xfd80e34007f0005,0x40d710f480409,0xe090f500e4c007e,0x4c2007d00030628,0x5400630]),
(#[0x109fb6e0b0e9d807,0x728d8b0e9d807,0xe4f8cd8b0e9d807,0xee3a0d8b0e9d807,0x109fdcd8b0e9d807,0x10a2e368b0e9d807,0x10a32f58b0e9d807,0x109e1c3df1c9d807],8,[0x4ca0f58007d0003,0xb70005b001e0550,0xd8a038c01c80b7a,0x1d200d80e520160,0x5c203810391063a,0x5700508016a0d80,0x4a2068804780558,0x588047004e004aa,0x538054805680618,0x1c8005b00080592,0xe1101d20f600e5c,0x80520055005a2,0xf6804210e640059,0x578047805b80e19,0x5380079000204e8,0x429007d000305b2,0x7f000504e80f70,0xf7804310e8a0f8a,0x2858007c00050e29,0x5c00eda0f020fe2]),
(#[0x109e1cd0c1c9d807,0xe4c85b62e89d807,0xee099b62e89d807,0x109cd625b3a9d807,0x109d576123a9d807,0x109dc1b123a9d807,0xcf814d123a9d807,0xe2ba0d123a9d807],8,[0xfea2860007e0005,0x50e910f420f4a,0x5c80ec10f2c005f,0x5f000505e205f8,0x6000ed104410f3c,0x610007b000105e8,0x6200faa007e0003,0xfb2007e00020618,0x2005f00000f99,0xfa00fa2007e]),
(#[0x109e1d279589d807,0x109fb7bb3589d807,0x81c5cd1692c1807,0x109e1c3de0ec1807,0x109e1cd0b0ec1807,0xf6eafc5e0f09807,0xf9c3fc5e0f09807,0xfbf3135e0f09807],8,[0xf910fbc007b0003,0xfcc007e00020630,0x664007f00010fc9,0x6380fe2007d0002,0xfda0fea007e0003,0x721007a00020fd1,0x66c007a00030670,0x6f0005067806ac,0x64007180729072c,0x642]),
(#[0xee2ae5230f09807,0x109eea5230f09807,0xee2eb1230f09807,0x109f271230f09807,0xee2eb35a0f09807,0x109f2735a0f09807,0xe4ef5aef0f09807,0xf7abf0210f09807],8,[0x7410744005e0003,0x2007b00000730,0x7380749005e,0x754007f0002007d,0x4007b00000751,0x6d106dc06d40079,0x759005f000406d9,0x6e8075806e9]),
(#[0xc9190d10f709807,0xe2ba0d10f709807,0xc9190d123b09807,0xca858d123b09807,0xcbf20d123b09807,0xcecb0d123b09807,0xe2ba0d123b09807,0xe5930d123b09807],8,[0x77100770001,0x2005f0000007f,0x40ff20ff3005f,0x79510021003005f,0xffa005f00020794,0x2005f00000ff8,0x79c079d005f]),
(#[0xed67cd123b09807,0xc91b6c923b09807,0xe2bc6c923b09807,0xee25a5123b09807,0x109e965123b09807,0xc925dd923b09807,0xe2c6dd923b09807,0xc93953123b09807],8,[0x7a407a5007f0006,0x7a007a207a107a3,0x8611008005f0003,0x1010005f00030791,0x5f000007990869,0x99c099d007f0006,0x7a8087007a90871,0x64807b9003f0002,0x6500879006e0002,0x7c807c9007f0002]),
(#[0xe2da53123b09807,0xfbc58c923b09807,0xee438b923b09807,0x10a074b923b09807,0xee46de123b09807,0x10a0a9e123b09807,0xfbcffd923b09807,0xee2716f33b09807],8,[0x8800881007d0002,0x8400841001f0004,0x5f000206400641,0x7b000206420643,0x7f000208880889,0x7b000207d807d9,0x3f000608900891,0x778080108490779,0x3f000008000848]),
(#[0x109ead6f33b09807,0xee2eaef33b09807,0x109f26ef33b09807,0xee33e7733b09807,0x109f7a7733b09807,0xee3e58733b09807,0x10a0218733b09807,0xee2eb3613b09807],8,[0x9a109a4007b0002,0x7b0002003f0000,0x3f0001089809b1,0xabc007b000308a0,0x5f000108a809a9,0x9b9007b000108b0,0x6f0000]),
(#[0x109f273613b09807,0xee33ebe13b09807,0x109f7abe13b09807,0xee3e5ce13b09807,0x10a021ce13b09807,0xee600af7df09807,0x10a23caf7df09807,0xee600d2edf09807],8,[0xab10ab4007b0004,0x5f000108f208f0,0xac4007b00040920,0x1092808f80aa9,0x7b00020930005f,0x7c000309180acc,0x204f009c009c1,0x309c809c9007d,0x4f809d80ad1005d]),
(#[0x10a23cd2edf09807,0xee601bc36909807,0x10a23dbc36909807,0xc9190d123b2d807,0xe2ba0d123b2d807,0x109e1c3de0f51807,0x10a23bc5e0f51807,0x109cd5b5e0f75807],8,[0x9e00ad9007d0002,0xb410b44005e0004,0x7b000406480b18,0x6500b200b490b4c,0x100a2868006f0003,0x2870006f00031002,0x7b00010ffc1012,0xbf1007d00010be9,0x658007d0001]),
(#[0xc9190d123bbd807,0xe2ba0d123bbd807,0x109e7f8923be1807,0x109e7f8923c4d807,0xee1e0d123cb9807,0x109e1cd123cb9807,0xee1e0d123cdd807,0x109e1cd123cdd807],8,[0x102a103200790004,0x7a000410281030,0x102110381024103a,0x10421052007b0007,0x7a8087209981048,0x105a007d000207a0,0x6005f00001060,0x1051104c1054007f,0x7a807aa1049,0x1064007f0002005f,0x1061]),
(#[0xc9190d123d01807,0xee1e0d123d01807,0x109e1cd123d01807,0x109e7f8923d25807,0x10a32f5923d25807,0x109e7f8923d6d807,0xee51c8923d6d807,0x10a1588923d6d807],8,[0x106a108200790004,0x7b000410681080,0x107010881072108a,0x107c1092007f0004,0x7b000110791090,0x10d2007e0002109a,0x10b2007b00010850,0x10d8007e0001,0x7d]),
(#[0x10a32f5923d6d807,0x10a23c95e3d6d807,0x10a3056283d6d807,0xee6025de5b6d807,0x109e7f8923e45807,0xee51c8923e45807,0x10a1588923e45807,0x10a32f5923e45807],8,[0x84810e2007d0002,0x110b8007d0001,0x5b000410e8007e,0x500066810c010f0,0x11102007b0001,0x7b00001798007e,0x83816e2007e0002])],
[(#[0x109e1d0de3e45807,0x10a23c95e3e45807,0x10a302a2d3e45807,0x10a3056283e45807,0xee6025de5c45807,0x10a332f2e5c45807,0x10a3056376e45807,0x109e7f8923e8d807],8,[0x110b1007b0001,0x7b000210b9007d,0x7e0001083218b8,0x1b60005b000319c8,0x7f0002050810a1,0x7f000210a916ea,0x7b00011d1010fc,0x110a]),
(#[0x10a32f5923e8d807,0x109e7f890fab1807,0xee51c890fab1807,0x10a158890fab1807,0x10a32f590fab1807,0x109e1d0dcfab1807,0x10a23c95cfab1807,0x10a302a2bfab1807],8,[0x81016f2007b0002,0x1140a007f0001,0x7f000016f8007e,0x7601712007e0002,0x11428007f0001,0x7d00021480007f,0x7681700]),
(#[0x10a305626fab1807,0xee51c89208b1807,0x10a15889208b1807,0x10a23c95e08b1807,0x10a30562808b1807,0xee1bac9f3eb1807,0x109e7f79f3eb1807,0xee51c79f3eb1807],8,[0x11708007e0001,0x7b00001718007b,0x11410007b0001,0x5f00021720007b,0x7f00021728172a,0x7e00011192141a,0x1730]),
(#[0x10a15879f3eb1807,0x10a32f49f3eb1807,0x109e7f7f03eb1807,0x10a32f4f03eb1807,0xee51c8413eb1807,0x10a1588413eb1807,0x109d223923eb1807,0x109e4a6123eb1807],8,[0x7d0003007f0000,0x1077811101852,0x7d0002141c007b,0x7a00020780185a,0x7b000006701738,0x20688007d0001,0x118213ec007f]),
(#[0x109e612923eb1807,0x109e68c123eb1807,0x109e705923eb1807,0x10658b8923eb1807,0x1070ef8923eb1807,0x10931b8923eb1807,0x109e7f8923eb1807,0x109e8eb923eb1807],8,[0x113fc007b0001,0x5b00020690007d,0x5f00021191140c,0x5f0003174017fa,0x2174814222878,0x118022880007b,0x7f0002142a007b,0x175014a2]),
(#[0x109f176923eb1807,0x109f3d6123eb1807,0xee31fc123eb1807,0x109f895123eb1807,0xee36bb123eb1807,0xfbc0cd923eb1807,0xee3ce6923eb1807,0xfbcffd923eb1807],8,[0x89811ca007b0002,0x120a1842007e0003,0x1862004f000307b0,0x7b000208a01758,0x4f000108a814aa,0x186a005b00031760,0x7e000306b007c0,0x408b017701872,0x177801701882007f,0x17a]),
(#[0xcfb0c3123eb1807,0xee4eef923eb1807,0x10a12af923eb1807,0xcfb48f123eb1807,0xe2edc8923eb1807,0xee51c8923eb1807,0xef0808923eb1807,0xf29748923eb1807],8,[0x7c81780007f0002,0x17882888007e0003,0x2890007a00031168,0x7f000311711790,0x107d011601212,0x7e00011199007b,0x2898007d00021798,0x28a0007c000317a0,0x116811a1]),
(#[0xf34d88923eb1807,0x1068648923eb1807,0x1073c88923eb1807,0x1095f48923eb1807,0x10a1588923eb1807,0xee5335123eb1807,0x10a16f5123eb1807,0xee53ae923eb1807],8,[0x117011a9007d0002,0x116917a8007f0002,0x17b028a8007d0003,0x28b0007c00011171,0x7f0001007b0000,0x11b1007b000117b8,0x17c0007e0001]),
(#[0xee5701123eb1807,0x10a1ca7123eb1807,0x10a1d9a123eb1807,0x10a1e8d123eb1807,0xf1f571123eb1807,0x10a2bd7123eb1807,0x10a2c50923eb1807,0x10a3202923eb1807],8,[0x17d0005f0001,0x188a007b0002007f,0x2007b000007f8,0x207d817d8007f,0x8001892007b,0x189a007b0003007b,0x80817e0]),
(#[0x106a3b5923eb1807,0x10759f5923eb1807,0x1097cb5923eb1807,0x10a32f5923eb1807,0x10ae935923eb1807,0x10b9f75923eb1807,0x10a33e8923eb1807,0x10a36c1923eb1807],8,[0x17e818a2005f0003,0x28b8006f000407e0,0x307e817f018b2,0x7f018aa28c00077,0x81018ba007b0002,0x81018c2007b0002,0x82818ca005f0002,0x11b918d2007e0003,0x18da007d00030818,0x6b80820]),
(#[0x109e7fa273eb1807,0x10a32f7273eb1807,0x10a23c81a3eb1807,0x10a23c86b3eb1807,0xee60090d3eb1807,0x10a23c90d3eb1807,0xee243c5e3eb1807,0x109e7fc5e3eb1807],8,[0x1432180a007b0002,0x14b218e2007b0003,0x13f1007d00010858,0x11881401007d0002,0x10510007b0001,0x6f00021411007b,0x5b000218101812,0x14311434]),
(#[0x109ead55e3eb1807,0x109eea15e3eb1807,0x109f17a5e3eb1807,0x109f26d5e3eb1807,0x109f7a5de3eb1807,0x109f898de3eb1807,0x109fb71de3eb1807,0x10a0216de3eb1807],8,[0x9a01438007d0002,0x9a81440007b0002,0x145011d2007f0003,0x1458007e000108c0,0x144114ba007b0002,0x8c81449007b0002,0x145914c2007d0003,0x1460007b000209b0,0x9b8]),
(#[0xee51cc5e3eb1807,0x10a158c5e3eb1807,0x10a20f05e3eb1807,0xe51d5cde3eb1807,0x10694895e3eb1807,0x1074ac95e3eb1807,0x1096d895e3eb1807,0x10a23c95e3eb1807],8,[0x3181818005f0002,0x41468007d0001,0x1469182028c8007e,0x122a007f000411a8,0x3088011981470,0x31811a01828007d,0x183028d0006f0003,0x28d8007c000311a8,0x7d000102581478,0x1480]),
(#[0x10a2628de3eb1807,0x10a2901de3eb1807,0x10a32f95e3eb1807,0x10a399e5e3eb1807,0xee51cdf33eb1807,0x10a158df33eb1807,0x10a32faf33eb1807,0xee51d02a3eb1807],8,[0x21488007f0001,0x311b01489007d,0x888149018ea007b,0x8901498007d0002,0x9c018f2005f0003,0x9c8007b000108b0,0x9d018fa007b0002,0x9d81838005f0002]),
(#[0x10a15902a3eb1807,0x10a32fd2a3eb1807,0xee51d1bf3eb1807,0x10a1591bf3eb1807,0x10a23cebf3eb1807,0xee51d2613eb1807,0x10a1592613eb1807,0x10a32ff613eb1807],8,[0x9e014ca007d0002,0x9e8190a007b0004,0x7e000406b008d8,0x320090811d81912,0x91011e0007d0002,0x11e814d2007d0003,0x191a005f00020918,0x14da007b00010930,0x6c01922007e0002]),
(#[0x10a23d0033eb1807,0x10a23d0a53eb1807,0xee51d3f63eb1807,0x10a1593f63eb1807,0xee6011473eb1807,0x10a3038bb3eb1807,0x10a303b433eb1807,0xf7a165d83eb1807],8,[0x126214e2007a0003,0x1848007e000106d0,0x111a10c4007a0004,0x7a0002067812aa,0x7a000206d812a2,0x7d000305181122,0x2093819281932,0x109f01938007d,0x1940005d])],
[(#[0x10a303fb13eb1807,0xf7a16ff83eb1807,0xf7a7a12a3eb1807,0x10a304caa3eb1807,0x10a23f9763eb1807,0x10a3054423eb1807,0xf7a17e353eb1807,0x10a2b1da83eb1807],8,[0x1950195a007f0004,0x3f0003095009f8,0x4095019681972,0x6e819781332005f,0x1980007e00020328,0x1988003e00030670,0x7e000409581388,0x13b014e8199028e0,0x199813a2003f0004,0x7e000109601398,0x19a0]),
(#[0x10a2fdca83eb1807,0x106a116283eb1807,0x1075756283eb1807,0x1097a16283eb1807,0x10a3056283eb1807,0x10ae696283eb1807,0x10b9cd6283eb1807,0x10a332fca3eb1807],8,[0x6e019a8007b0002,0x13a819b0006f0003,0x28e8006f00030328,0x7c000313b019b8,0x1026019c028f0,0x7e000119c8007e,0x19d8005f000119d0,0x19e2007f0001]),
(#[0x10a3059a33eb1807,0x10a3337623eb1807,0x10a3703623eb1807,0x10a39dc623eb1807,0xee1e0d1274b1807,0xee60059274b1807,0x109e7f8934cb1807,0x10a32f5934cb1807],8,[0x319e8007f0001,0x97819f019f2007e,0x96819f8007d0004,0x3e000307000980,0x2097013c01a00,0x41a081a0a005f,0x11791a1001d8005b,0x28f8007b00050520,0x141c143210b41a42,0x1a522900007d0004,0x98814b2]),
(#[0x109e1d0df4cb1807,0xee51d62e4cb1807,0x10a15962e4cb1807,0x10a302a2e4cb1807,0x10a23d74b4cb1807,0x10a332f294cb1807,0xee1e0d1532b1807,0x109e7f896e2b1807],8,[0x1a222908007d0004,0x7f000314a11194,0x311a41a2a2910,0x11b41a322918007d,0x1a3a2920007d0005,0x509901a1811bc,0x10bc1a4a2928007b,0x7f0003146c148a,0x214ea1a5a2930,0x11a601a62004f,0x9a2005b]),
(#[0xee51c896e2b1807,0x10a158896e2b1807,0x10a32f596e2b1807,0x10a23c962e2b1807,0x10a30562ce2b1807,0xee6025ddbab1807,0x10a332f2df0b1807,0xee6012e226b1807],8,[0x1a681a7a006f0003,0x9c8005b000109c0,0x1a701a82007d0003,0x9b8005d000109d0,0x1a881a92007f0003,0x1ab0005b000409f8,0x2052811191121,0x911311c6a007f,0x113c11441aba0059,0x682113911411ab8,0x5300680]),
(#[0xee6025de26b1807,0x10a332f2e26b1807,0x109e1d0425cb1807,0x109e800305cb1807,0xee51d0305cb1807,0x10a1590305cb1807,0x10a32fd305cb1807,0x109e802675cb1807],8,[0x11491ac000590004,0x790003053806e0,0x2068011511c72,0x31159121c007e,0xaba14ac14bc007b,0xad01ac8006f0002,0xad815ba007b0002,0x15c21c7a007d0006,0x6b80a000ae011c1,0x11c914c4007b0002]),
(#[0xee51d2675cb1807,0x10a1592675cb1807,0x10a32ff675cb1807,0xe4f8d7b85cb1807,0xe2edd6335cb1807,0xee570eb35cb1807,0xee5f99b35cb1807,0xee3a23be5cb1807],8,[0x1ad01c82006f0002,0x11e915ca007b0002,0x15d21c8a007f0005,0x306c811f11ad8,0x69012011ae0005b,0x1229122c00790002,0xa81aea005f0004,0x4f000200aa1ae8,0x5b00051af01af2,0xa081af815121bf2,0x6b2]),
(#[0x10a330bbe5cb1807,0xee3a26465cb1807,0x10a330e465cb1807,0xe4f8e6975cb1807,0x10a23df395cb1807,0xee6021705cb1807,0xee6023565cb1807,0xee6023f85cb1807],8,[0x151a1bfa007b0005,0x506ba0a201b00,0xae81b081532005b,0x7f000404aa06c2,0x6ca0af0153a1c32,0x12691b10005b0003,0x1c52007f00030688,0x5b000612e1155c,0x12311b18156c1c92,0x5b000605400698,0xa3812391b281c9a,0x5b0005054806a0,0xa4012491b301574,0x550]),
(#[0xee60253c5cb1807,0xee3e735e5cb1807,0xe50c635e5cb1807,0x10a15a8de5cb1807,0xee5d4cde5cb1807,0xee6025de5cb1807,0xef1665de5cb1807,0xf2a5a5de5cb1807],8,[0x1b382938005b0005,0x5055812591251,0x12711b481ca2005b,0x5b00040a380af8,0x5600a4812791b50,0x706da00790001,0x10a11b582940005b,0x3911299125112d1,0x12811b60005b0003,0x2948005900030560,0x59000412891b68,0x391129912592950]),
(#[0xf35be5de5cb1807,0xf7a165de5cb1807,0xee62855e5cb1807,0xee655e5e5cb1807,0x105e4915e5cb1807,0xee60262f5cb1807,0xee6026805cb1807,0x10a3318b75cb1807],8,[0x12a1126100590003,0x15da005b000506d2,0x4aa06c212911b70,0x12811b78005b0003,0x1b80005b0003063a,0x5b0004065812a9,0x5600a5012c11b88,0x12c91b90005b0003,0x1b98005b00030568,0x7e0005057012d1,0xb0012e91ba81cb2,0xa58]),
(#[0xfbe6effe5cb1807,0xf4cea1305cb1807,0x10a23fb115cb1807,0x10a332d485cb1807,0x10a332dea5cb1807,0xfbe6fe3b5cb1807,0x104782aae5cb1807,0x10a323c2e5cb1807],8,[0x1bb01cc2003f0004,0x6f00040a5812f1,0x6e813a91bb81592,0x157c1cca007f0004,0x7f00070a601311,0x10a91bc01cda2958,0x5133913291371,0x15e21cd22960007f,0x7f00041301159c,0xa681319158c1ce2,0x13211bc800590004,0x7f0003057806f8,0x13291bd01cea]),
(#[0x10a32b5ae5cb1807,0x106a3ef2e5cb1807,0x1075a2f2e5cb1807,0x1097cef2e5cb1807,0x10a332f2e5cb1807,0x10ae96f2e5cb1807,0x10b9faf2e5cb1807,0x10a34222e5cb1807],8,[0x13411cf200790003,0x1cfa006f00040680,0x413311bd81594,0x1be01d0a2968006f,0x2970007700041339,0x21349159c1d02,0x213511d12007f,0x313591d1a007f,0xaa013611d22005f,0x13711d2a007f0002]),
(#[0x10a36fb2e5cb1807,0x10a332fd05cb1807,0x10a3330c35cb1807,0x10a3336245cb1807,0x10a351f4e5cb1807,0x10a39de4e5cb1807,0x10a332f2f6ab1807,0x10a23e1c3e4b1807],8,[0x13691d32007b0004,0x7f0002069806ca,0x7f000213791d42,0x7e000613511d3a,0x13c91be815ea1d4a,0x7e00070a900a70,0xa7813d915a41d52,0x407020a980a80,0x13b915ac1d5a007f,0x1d62007f00030a88,0x7b000213e115e2,0x14c915bc]),
(#[0x10a23e44be4b1807,0xee6025e0e4b1807,0x10a23e5e0e4b1807,0xee6025e1f2b1807,0x10a332f31f2b1807,0xee6025e2cab1807,0x10a2a07436cb1807,0x10a2a09cb6cb1807],8,[0x14d115cc007b0004,0x5b00020ac814d9,0x790002058006a8,0x5b000406d214e1,0x5880af814f11d6a,0x14f91d72007e0003,0x1d82005900030b00,0x7e0003059015f4,0x20b081c001c02,0x4b21c08007e]),
(#[0x10a2a0d466cb1807,0x10a2a0fce6cb1807,0xee6025e36cb1807,0x10a3056336cb1807,0x10a2a09cce6b1807,0x10a2a0d47e6b1807,0x10a2a0fcfe6b1807,0xee6025e4e6b1807],8,[0x1c101d8a007d0004,0x7d000106b80b30,0x1c20005d00031c18,0x7e000305981521,0x404b215291c28,0x4b81c381c3a007f,0x1d92007d000404ba,0x206c804c01c40,0x404c81d9a007e,0xb5815411da2005d,0x5a0]),
(#[0x10a305634e6b1807,0xee601f91f4b1807,0xee6025e5f4b1807,0x10a305635f4b1807,0x10a30564122b1807,0x10a305642d2b1807,0xf7a7aac3e0b1807,0x10a305643e0b1807],8,[0x15491c48007f0004,0x69000704ba0b60,0x1c58156215541c5a,0x305a815601551,0x5b0161c1daa0079,0x163a162a007b0003,0x1dba007f00051c60,0x4c215f91db01604,0x1dc01614003f0005,0x504ca0b681609,0x16211dc81634005b,0x79000205b806f8,0x6e01dd0])],
[(#[0x10a305d4ac0b1807,0x10a31518ec0b1807,0x10a33378ec0b1807,0x10a37038ec0b1807,0xee1e0d123ed5807,0x109e7f8923f65807,0x10a32f5923f65807,0x109e1d0de3f65807],8,[0x16411dd8007e0002,0x1de01662007e0004,0x7f000404d21659,0x16491de8164c1dea,0x1df01654007b0004,0x7e000206f004da,0x7b00040708070a,0x1802180a1a422978,0x1a522980007c0007,0x18aa185a18e21702,0x2988005d000507f0,0x1670174a17521a22]),
(#[0xee51d62d3f65807,0x10a15962d3f65807,0x10a302a2d3f65807,0x10a23d74a3f65807,0x10a332f283f65807,0x10a332f2e5d65807,0xee6025e76f65807,0x10a3056376f65807],8,[0x1a2a2990007e0005,0x4178a17ba16fa,0x17921a322998007b,0x29a0007c000617b2,0x1df817f217e21a3a,0x29a8007b000407ea,0x6183218221a4a,0x170a1a5a29b0007e,0x719ba199219e2,0x1c6a1d6229b8007f,0x16691d021cd21d42,0x1b9a29c0005d0006,0x5c01b5a1b7a1b3a,0x1bc229c8007f0005,0x1e001be21bd2]),
(#[0xee1e0d1240f1807,0xee60059240f1807,0xee6013335ef1807,0xee1e0d12415d807,0xee600592415d807,0xee1e0d124181807,0xee1e0d1241a5807,0xee60059241a5807],8,[0x5f0001005f0000,0xb0005f000416a9,0x16b100b216b4,0x16b9007d0002005f,0x3f000005c8,0x10d9007d0001005f]),
(#[0xee1e0d1241c9807,0xee1e0d10fded807,0xee600590fded807,0xee6005920bed807,0xee1e0c1f41ed807,0xee60049f41ed807,0xee1e0c7041ed807,0xee60054141ed807],8,[0x3f0001005f0000,0x1731007d00011729,0x720173900790002,0x7f0001007f0000,0x172c003f000116f9,0x1719007b0001]),
(#[0xc9190d1241ed807,0xee1e0d1241ed807,0xeed44d1241ed807,0xf319cd1241ed807,0xee206c9241ed807,0xee24389241ed807,0x109e7f89241ed807,0xee27119241ed807],8,[0x5f0000003f0000,0x17fc29d0005d0003,0x1804005f00041744,0x317491801174c,0x174118111e08003f,0x41e09005f0001,0x18091a241a44005f,0x3f00001751]),
(#[0xee28049241ed807,0xee2add9241ed807,0xee2ea99241ed807,0xee33e21241ed807,0xee37ae1241ed807,0xee3ce69241ed807,0xee3e531241ed807,0xe50c431241ed807],8,[0x8b81e11006f0002,0x7301759003f0002,0x7381761003f0002,0x10740005f0001,0x6f00040748005f,0x8d017691e181e2a,0x21771005f0001,0x7c81781007d]),
(#[0xee51c89241ed807,0x10a15889241ed807,0xee5d2c9241ed807,0xee60059241ed807,0xef16459241ed807,0xf2a5859241ed807,0xf35bc59241ed807,0xee62651241ed807],8,[0x17891e20005f0002,0x17911821007d0002,0x1e2129d8007f0006,0x17a91731181910d9,0x21799007d0001,0x317a129e0007d,0x17a9182929e8007d,0x17b11831007d0002,0x1799006f0001]),
(#[0xee653e1241ed807,0xfbecf11241ed807,0x105e4711241ed807,0xee60095e41ed807,0x10a23c95e41ed807,0xee600af341ed807,0xee600be641ed807,0xee600d2a41ed807],8,[0x66017b9007d0002,0x72817e9005f0003,0x17d9007d00020718,0x1a29005f000207d8,0x1a49007d000205d0,0x1a69003f00031a31,0x7f000305d808b0,0x208d01a991e32,0x7481ac9005f]),
(#[0xee600f6141ed807,0xee6010f641ed807,0xf7a7aaa841ed807,0xee1e0d134fed807,0xee60132e4fed807,0xee1e14b05fed807,0xee600d305fed807,0xee3e60b35fed807],8,[0x9301ad1003f0004,0x7b000305e00750,0x41b841ab410f4,0x7581bb91bdc005f,0x29f0003f000305e8,0x7f000317fc1814,0x2182c181c29f8,0x207401864006f,0x207381839006f,0x18711874006f]),
(#[0xf4ce7eb35fed807,0x10a2e44335fed807,0xee6019365fed807,0xee6024495fed807,0xf4ceaaae5fed807,0x10a2e702e5fed807,0xee1e0d124211807,0xee60132d4211807],8,[0x18a118a4002f0004,0x3f00080728072a,0x1894185418ec10e4,0x1891185118e910e1,0x18f11a7c003f0003,0x1c84003f000405f0,0x505f807521919,0x19b119791cfc006f,0x3f000506000758,0x19a1198119e910e9,0x2a00006f00020720,0x2a08007b00021e0a,0x1e24]),
(#[0xee1e0d124259807,0xee1e0d12427d807,0xee494b3360a1807,0x10a1150b360a1807,0xee51d63360a1807,0x10a15963360a1807,0xee5ea6b360a1807,0x10a23d75060a1807],8,[0x1e381e3a007f0002,0x1e401e42007f0002,0x7600768007e0002,0x1e681e8a007e0002,0x21e6000770001,0x1e701e92007e,0x25aa007f0002007e,0x1e80]),
(#[0x10a23d335e8a1807,0xc9190d15d979807,0x109e1cd164579807,0x109e1cd167b79807,0x10a23c5967b79807,0x109e7f896e779807,0xee51c896e779807,0x10a158896e779807],8,[0x26581ea2007f0002,0x7e0002001f0000,0x7e00021ea81eaa,0x7d00021eb01eb2,0x7b00031eb825b2,0x109aa222925ba,0x7b000309d8005f,0x9e0223125ca]),
(#[0x10a32f596e779807,0x10a23c962e779807,0x10a30562ce779807,0xee1e0d178979807,0xee6005978979807,0xee60119dbf79807,0xee494b32bf79807,0x10a1150b2bf79807],8,[0x7c009e8007d0002,0x25c025d2007d0003,0x9f0007d000109b0,0x4f0001001f0000,0x1e64005f00031ed0,0x7e000307701e61,0x3077808021e48,0x1e791e501f32007e]),
(#[0xee51d632bf79807,0x10a159632bf79807,0xee5ea6b2bf79807,0x10a23d74fbf79807,0xee494b32f579807,0x10a1150b2f579807,0xee51d632f579807,0x10a159632f579807],8,[0x7f0002007f0000,0x7f00011e811f3a,0x25fa007f00031e58,0x7f00021e71225a,0x7f00020780080a,0x5f00011e99202a,0x20b2007f00021e62,0x1ea1]),
(#[0xee5ea6b2f579807,0x10a23d74ff579807,0xe2ba10e46179807,0x109e7fdf96179807,0xee51cdf96179807,0x10a158df96179807,0x10a32faf96179807,0x109e1d5526179807],8,[0x7d0002005f0000,0x7700021e9125fc,0x7b000508781fda,0xaba1eb122aa2602,0x1ed1003f000208a8,0x245a007b00040ad0,0x308980ad81eb9,0xae023c22462007e,0x1ed81fe2007e0002]),
(#[0x109e1d6456179807,0x109e801c56179807,0xee51d1c56179807,0x10a1591c56179807,0x10a23cec56179807,0x109e802676179807,0xee51d2676179807,0x10a1592676179807],8,[0x1ef01fea007e0003,0x260a007d000408f8,0x309001ef81ee1,0x33008e01f00006f,0x1ee8246a007f0004,0x7d000308e81f08,0x508f01f10269a,0x224922b22612007f,0x5f000009281ef1,0x247226a2007f0005,0x8f21f112251])],
[(#[0x10a32ff676179807,0xc2b0d7386179807,0xe2ba17386179807,0xee364f336179807,0xee36c8b36179807,0xee3742336179807,0xc9351b336179807,0xee4765336179807],8,[0x1f19247a007e0002,0x81007b2007e0002,0x5f0004005f0000,0x7c007c20a080a0a,0x5f0002004f0000,0x5f00040a100a12,0xa180a1a1ff01ff2,0x7e007e2006f0002]),
(#[0xee47deb36179807,0xc9444b336179807,0xee494b336179807,0xeeff8b336179807,0xf3450b336179807,0xf78a8b336179807,0xee49c4b36179807,0xee4ab7b36179807],8,[0x7f22a10006f0003,0x7fa007e000207e8,0x812007e000207f8,0x2a18007c00040810,0x4081a1ffa2264,0x22692002226c007e,0x200a007e00052000,0x82009380a2200f0,0x828082a005f0002,0x83a2012007e0003,0x830]),
(#[0xee4baab36179807,0xee4c9db36179807,0xee4d17336179807,0xcfb0d0b36179807,0xe2e990b36179807,0xe951d0b36179807,0x1068210b36179807,0x1073850b36179807],8,[0x8400842006f0002,0x848084a007e0002,0x2018201a007e0004,0x5f000008500852,0x6f0002005f0000,0x6f00021f901f92,0x6f00031f981f9a,0x1fa020222a20]),
(#[0x10a1150b36179807,0x10ac790b36179807,0x10b7dd0b36179807,0xee4e0a336179807,0x10a11ca336179807,0x10a1243b36179807,0xee4efd336179807,0x10a12bd336179807],8,[0x2028202a007e0002,0x20302032007e0002,0x2038203a005f0002,0x1f422042007b0004,0x7e00041f402040,0x1f4920481f4c204a,0x20722a28007e0004,0x7b000320501f72,0x41f5820582a30,0x2060207a2a38007e,0x1f61]),
(#[0x10a1336b36179807,0xcfb49cb36179807,0xe2ed5cb36179807,0x10a151cb36179807,0xe2edd6336179807,0xee51d6336179807,0xef0816336179807,0xf34d96336179807],8,[0x229c2a40007e0005,0x420681fa220c2,0x20801f522082007e,0x1f7a005f00021f50,0x208a007e00041f78,0x41f8820881f8a,0x227120922274005f,0x4005f00002090,0x209a227c2a48005f,0x2284005f00061f5a,0x20a022811f6220a2,0x1f60]),
(#[0x1068656336179807,0x1073c96336179807,0x10a1596336179807,0xee524fb36179807,0x10a160fb36179807,0xee53bc336179807,0xee570eb36179807,0x10a1b48336179807],8,[0x1f591f5c005f0002,0x20aa2a50006f0003,0x20b2007e00021f61,0x3005f000020b0,0x20b820ca22a4007e,0x5f0000005f0000,0x20d020e2007e0004,0x9400a2a]),
(#[0x10a1cb4b36179807,0xee5c47336179807,0xee5cc0b36179807,0xee5ea6b36179807,0xef14e6b36179807,0xf35a66b36179807,0xf79fe6b36179807,0xee5f20336179807],8,[0x20d820f2007f0002,0x1f691f6c005f0002,0x1f812a58005f0002,0x5d0004005f0000,0x1f84210a228c2a60,0x21122294005f0006,0x1f89211022911f8c,0xa32211a007f0003,0x5f00000948]),
(#[0xee5f99b36179807,0xee608cb36179807,0xee62ec336179807,0xee64d2336179807,0xee65c5336179807,0xee494cc86179807,0x10a1152486179807,0xee51d7c86179807],8,[0x7d0001005f0000,0x1f9c005f00022122,0x2005f00001f99,0x52128212a007e,0x1ff8201022c9007e,0x7e00040818085a,0x20c01e6822d121f2,0x205822d9005f0003,0x2098]),
(#[0x10a1597c86179807,0xee5ea8486179807,0x10a23d5196179807,0x10a23d60c6179807,0x10a23d6ae6179807,0x109eae3506179807,0x109ebd6506179807,0x109f27b506179807],8,[0x22e121fa007e0005,0x3206020c81e70,0x2108212022e9005f,0x221a259c007f0003,0x25a4007b00041fa9,0x307881fc92222,0x1f39225925ac005d,0x222a25bc007b0004,0x7d000408aa22a9,0x8ca2131223a25dc,0x224a25ea007b0004,0x92a0aaa]),
(#[0x109fb7fd06179807,0x10a029e506179807,0x10a0d0f506179807,0x10a1154d06179807,0xee51da506179807,0x10a159a506179807,0x10a20fe506179807,0x10a21f1506179807],8,[0x22b12614007b0004,0x7b00020ac21fe9,0x7f0003088a261a,0x32001226a2622,0x1f311e78262a007d,0x52059005f0001,0x22c122ba2632005f,0x5d000720612138,0x1e8022b9263a2a68,0x520a11f392139,0x22c226342a70007d,0x20792282]),
(#[0xe51d6ad06179807,0x10a226ad06179807,0x1069497506179807,0x1074ad7506179807,0x1096d97506179807,0x10a23d7506179807,0x10a24ca506179807,0x10a2636d06179807],8,[0x22722642007f0004,0x7f000407882091,0x211120892292264a,0x2099227a005f0002,0x26522a78005d0003,0x2a800077000320a1,0x7d000220a92282,0x7d000220b1265a,0x7f000220b9266a,0x20b12662]),
(#[0x10a290fd06179807,0x10a23d7f26179807,0x10a2a03c36179807,0xee4953be6179807,0x10a11593e6179807,0xee51debe6179807,0x10a159ebe6179807,0xee5eaf3e6179807],8,[0x22a2266c007b0004,0x7d0002079820c9,0x7e000221392692,0x7e000321402302,0x308da0a080b08,0xa180b10234a007e,0xb182148003f0002,0x22f12352007b0004,0x7b00020b202150,0xa100b28]),
(#[0xee60207d6179807,0xee4959c16179807,0x10a115f416179807,0xee51e4c16179807,0x10a15a4c16179807,0xee5eb5416179807,0x10a23e2636179807,0xee51eac46179807],8,[0x214923d2004f0004,0x7d000307b80922,0x2082009380b30,0x109400b38007d,0x7b00020b40005f,0x7b000208fa0b48,0x7d000309480b50,0x5092a215126aa,0x2178215823f2007e,0x7c8090a]),
(#[0x10a15aac46179807,0xee6027c46179807,0xee4960b76179807,0x10a1166376179807,0xee51ebb76179807,0x10a15abb76179807,0xee5ebc376179807,0x10a2a17b26179807],8,[0x218023fa007b0004,0x6f000407d00912,0x7c809322190240a,0xa382169007d0003,0x2171007d00030950,0x5f000109580a48,0x22f9007b00022191,0x2199007d0003091a,0x7e000309600a40,0xa7021c02482]),
(#[0x10a331c326179807,0x10a2a19e96179807,0xfbe6effe6179807,0xfbed1b7e6179807,0xa7dffe6179807,0x10a331ffe6179807,0x10a23d7516f79807,0x10a23cafbe979807],8,[0xa8021c8007e0004,0x7d0003096a0a78,0x609700a5021a1,0x21d101ea01e0003e,0x507f807080aa0,0x4680a9021d8007e,0x3f002004800978,0x76a09880b8a0b80,0x78000e823ba0858,0x242a07f008300170,0x838017a07600992,0x21e8081821a907e8,0xa0008d8080800f2,0x4680a9807c00828,0x7b0048009820820,0x24422432007f0003,0x2672007f000321e1,0x7d0003220822c2,0x898223025c1]),
(#[0x10a23cbeee979807,0x10a23cf69e979807,0xee601752e979807,0x10a23d752e979807,0x10a23dbc0e979807,0x10a23e1c3e979807,0x10a23e265e979807,0x10a23e8b9e979807],8,[0x25e124f2007f0004,0x7d000408c02240,0x8f20ab0225025f0,0x22d822da006f0003,0x2674005b00050860,0x86822e0267122e2,0x26782362007b0003,0x26b2007b00060ac0,0x8fa22f02679249a,0x24b2007b00030878,0x7b000609022681,0xac822f8268824ca,0x880091a])],
[(#[0x10a2a04b9f779807,0x10a2a09c9f779807,0x10a2a0d44f779807,0x10a2a143af779807,0x10a2a09cceb79807,0x10a2a0d47eb79807,0x10a2a143deb79807,0x10a3056412779807],8,[0x7b0001007b0000,0x1007b00000ae8,0x7b00000af8007b,0x7b0001007b0000,0x2562007d00040b58,0x94809402558]),
(#[0x10a305645cb79807,0xee494b33622d807,0x10a1150b3622d807,0xee51d633622d807,0x10a159633622d807,0xee5ea6b3622d807,0x10a23d750622d807,0x10a23d335ea2d807],8,[0x25782592007e0006,0x96009580b682588,0x22cc2a88007d0005,0x4098809902264,0x229c22d42a90007f,0x2a98006f00032201,0x7f0004227c22dc,0x220922a422e42aa0,0x22ec2aa8007d0003,0x2ab0007d0006228c,0x2634266a25fc2672,0x2ab8007b000421f9,0x269122bc225c]),
(#[0xee601333634d807,0x10a29feb36401807,0x10a2a04b66491807,0x10a2a073e6491807,0x10a2a0fc96491807,0x10a2a14376491807,0x10a2a2ab1fa91807,0x10a2a2ab37491807],8,[0x22112214004f0002,0x2309230c007e0002,0x231126ba007b0003,0x26ca007b000309d2,0x7b000109ea0a08,0x2319007b000309f0,0x7e000209f80a38,0x7d0002060826c1,0x61026e0]),
(#[0xee6025e1fb8d807,0x10a332f31fb8d807,0xee494b38758d807,0x10a1150b8758d807,0xee51d638758d807,0x10a159638758d807,0xee5ea6b8758d807,0x10a23d755758d807],8,[0x1ec1277a005b0004,0x7b000406180ae8,0xaf01ec9275a2782,0x2331248c007d0005,0x50a000a220b30,0x235923392494007d,0x6f00020a2a0b38,0x7d00030b4023d4,0x40b482361249c,0xb50234124a4007d,0x26b4007d00040a32,0xaaa235126ac]),
(#[0x10a2a04bcef8d807,0x10a2a0744ef8d807,0x10a2a0fcfef8d807,0x10a2a143def8d807,0xee602638778d807,0xee4960c0778d807,0x10a116640778d807,0xee51ebc0778d807],8,[0x236926ec007d0004,0x7b00020af223a9,0x7b00022389272a,0x7f00042381278a,0xb6023b123a12792,0x23c923cc005f0002,0x23e424bc00790006,0xa580a5a23e124b9,0x23ec24c4007f0006,0xa600a6223e924c1,0x2409240c006f0002]),
(#[0x10a15abc0778d807,0xee5ebc40778d807,0x10a2e5a11778d807,0x10a2a1719778d807,0x10a2a19f2778d807,0xf4ce9b87778d807,0xee603058778d807,0x10a23d942358d807],8,[0x24c924cc007b0002,0x241424d4007b0006,0xa680a6a241124d1,0x245424dc003f0007,0xa700a72245124d9,0x24e4007e00020710,0x24ec007f000624e1,0xa8a241924e9241c,0x243c007e00040a88,0x40a900a922439,0xaa22449244c004f,0x25d4007300040aa0,0x245925cc25b4]),
(#[0x10a23e455358d807,0x10a2a074b798d807,0x10a2a1444798d807,0x10a2a0fd8298d807,0xee6025ed298d807,0x10a332f3d298d807,0x10a2a144bdb8d807,0xee6028cce98d807],8,[0x26a4269c007b0004,0x7b00030ab22471,0x40ae2250126d4,0x24f9251926f4007e,0x2732007b00020b02,0x273a005b00050a10,0xa180a102531271c,0x270c274200730006,0xa300a2825512724,0xb682529007b0003,0x2764005b00060a40,0xa400b5a25492541,0xa48]),
(#[0x10a332f45cf8d807,0x10a2a2ab377f1807,0x10a2a2abb7bf1807,0x10a2a2ac12df1807,0x10a2a2abd2ced807,0x10a2a2ac12eed807,0x109cd5b5e0e9d987,0x109e1c3de0e9d987],8,[0x2774276c007f0006,0xa680a600b622581,0x62026d9007e0002,0x26f926fc007f0003,0x279c007b00030628,0x7e000406302701,0xb280b1027502752,0x274927a4007d0004,0x7c00020b500b38,0x7c00060b702840,0x283a2848285827e4,0xb7802d8]),
(#[0x109e1cd0b0e9d987,0x109e7f8923eb1987,0xee51c8923eb1987,0x10a1588923eb1987,0x10a32f5923eb1987,0x109e1d0de3eb1987,0x10a23c95e3eb1987,0xee51d62d3eb1987],8,[0x286027ec007e0003,0x2978007b00032852,0x7e0002288028f8,0x7b000102f82898,0x2980007e000428b0,0x40b8028c02900,0x287a29082988005d,0x28d8006e000114a1,0x29102990007f0004,0x28a2288a]),
(#[0x10a15962d3eb1987,0x10a302a2d3eb1987,0x10a23d74a3eb1987,0x10a3056283eb1987,0x10a332f283eb1987,0xee6025de5cb1987,0x10a332f2e5cb1987,0xee6025e76eb1987],8,[0x29182998007b0005,0x502e028aa2892,0x28ba292029a0007c,0x7b00040b881df8,0x28d228ca292829a8,0x428f0006e0001,0x28e2293029b0007e,0x2948005b000228ea,0x29b8007f00040b70,0x6130129702960,0x2942293a29c0005d,0xb7802e82952]),
(#[0x10a3056376eb1987,0xee1e0d1241ed987,0xee60059241ed987,0xee60132d41ed987,0xee494b336179987,0x10a1150b36179987,0xee51d6336179987,0x10a1596336179987],8,[0x295a29c8007f0004,0x5d00031e00296a,0x229d029f02a00,0x4030029e0007d,0x29da29f82a08007b,0x2a88007c000529ea,0xb800b882a182a12,0x2a402a90007e0003,0x2a98005d00032a22,0x7e00032a482a32,0x2a522a3a2aa0]),
(#[0xee5ea6b36179987,0x10a23d7506179987,0x10a23d335e979987,0x10a2a00485cb1b07,0x10a2a02d05cb1b07,0x10a2a21305cb1b07,0x10a2a28c85cb1b07,0x10a2a21396eb1b07],8,[0x2a5a2aa8005b0003,0x2ab0007d00042a60,0x420792a802a70,0x2a7a2a6a2ab8005b,0x2ac0007e00022691,0x2ad8007d00010b98,0x10bb0007d0001,0x7f00021321007d,0xbb82ac8]),
(#[0x10a2a2aba2cb1b07,0x10a29feb35e85b07,0x10a2a2aae5e85b07,0x10a29feb35fedb07,0x10a2a2aae5fedb07,0x10a2a2ab771edb07,0x10a2a212a3eb2b87,0x10a29f1124086b87],8,[0xb902ae0007d0002,0x20bc8007d0001,0x10bd01bc8007e,0x7d000218b9007d,0x7f00020be019c9,0x7f00021d112ad2,0x7e000113502ad4,0xc60]),
(#[0x10a2a2aae5e86b87,0x10a29f1123eb2e87,0x10a2a2aae5cb2e87,0x109cd5b60d0b4687,0x109e1c3e0d0b4687,0x109e1cd0dd0b4687,0x109e42c923eb4687,0x10a1588923eb4687],8,[0xc682acc007f0002,0xc802adc006e0002,0xc882ae4006e0003,0x2b40007b00040c78,0x50d800eb80f08,0xee80f102b42007b,0x7e00050d880ee0,0xf200f502aec2b48,0x2b08007e00020e09,0xe10007d00010e01]),
(#[0x10a2cca123eb4687,0x10a2d43923eb4687,0x109e43a2d3eb4687,0x109e8062d3eb4687,0x10a15962d3eb4687,0x10a20fa2d3eb4687,0x10a2cd7ad3eb4687,0x10a2d512d3eb4687],8,[0x20e19007d0001,0x40e212b00007c,0xe700fa80c20007e,0x2af5007d00040e50,0x40fb80c281218,0xc302b142b50007f,0x2b58007b00030db0,0x7b00030e590c38,0x40e612b602804,0xe692afa2b24007e,0xdb8]),
(#[0x10a3a21ad3eb4687,0x10a3a9b2d3eb4687,0x10a23d74a3eb4687,0x10a2a02ca3eb4687,0xb1454a3eb4687,0x10a23c5924088687,0x10a29f1124088687,0x10a23d3335e88687],8,[0x2b68280c007f0004,0x7f00010e282b1c,0x2b28007d00082b04,0xdc80e792b1201f0,0x700180de00db0,0xe892b1a2b30005d,0xd580c790e280b90,0xfd001f0007f0025,0x2ae80e9027dd0d28,0xe302b380d780180,0xde80d9800f92af0,0xc9111580b902b22,0x2b812200c710c99,0xe4800180d3002c0,0xd700fc00e080f90,0xda00dd80df80dc0,0x70db80dd00e81,0xe980ca02b5a007b,0xec80ef00f600f58,0xf702b62007e0005,0x60d600ef80f68,0xea00cb02b54007e,0xf300f180f80])],
[(#[0x10a29feb35e88687,0x10a159633617c687,0x10a23d4c8617c687,0xf2638d123eb5107,0xf319cd123eb5107,0xee206c923eb5107,0x109e42c923eb5107,0xee51c8923eb5107],8,[0x2b6c281c007f0005,0x20d680f780f88,0x70f982b73007d,0x20282b702b78005b,0xfa00f990fb00fc9,0x229d4006f0001,0x2287c2885005d,0x21e0829f4005f,0x228fc290c007f,0x3981e20005f]),
(#[0x10a1588923eb5107,0xf2a585923eb5107,0xf35bc5923eb5107,0xee51d62d3eb5107,0x10a15962d3eb5107,0xf2a5932d3eb5107,0xf35bd32d3eb5107,0x10694932d3eb5107],8,[0x7c0002007d0000,0x7d000103991168,0x29dc005f00031170,0x7b000203a0288c,0x5b0003289428cc,0x30cc1289c29e4,0xcc928ac28d4005b,0x28a429ec005f0003,0x3a0]),
(#[0x1074ad32d3eb5107,0xee60174a3eb5107,0x10a23d74a3eb5107,0xee1e0d124089107,0x109e1cd124089107,0xee6005924089107,0x10a23c5924089107,0xee6013335e89107],8,[0x28b428dc005b0003,0x29fd005f00030272,0x7b00020d402915,0x6f0001291d292d,0x298c007f00032a04,0x6f00021750297c,0x7d00010d481788,0x2a0c006f00031790,0xd502994]),
(#[0x10a23d3335e89107,0xee51d633617d107,0x10a159633617d107,0xf2a59333617d107,0xf35bd333617d107,0xee6014c8617d107,0x10a23d4c8617d107,0xf2638d123eb5287],8,[0x299c29ac006b0003,0x2a34005f00010cd0,0x2a6c2a75007f0005,0x30ff821382a3c,0xff01f582a4c005f,0x2a7c2a85005d0005,0x30ff81f602a54,0x100820582a9c005b,0x2ab42abc007f0005,0x2101020602aa4,0x2b822be0007d]),
(#[0xf319cd123eb5287,0xee206c923eb5287,0x109e42c923eb5287,0xee51c8923eb5287,0x10a1588923eb5287,0xf2a585923eb5287,0xf35bc5923eb5287,0xee51d62d3eb5287],8,[0x2b8b2be8005d0002,0x2b802bb0006f0003,0x2bb8007f00021e40,0x2b90007f00032b88,0x7c000103a80cd8,0xce1007d00022ba8,0xce9007c000103a9,0x2b9a2bf0007f0003,0x3b0]),
(#[0x10a15962d3eb5287,0xf2a5932d3eb5287,0xf35bd32d3eb5287,0x10694932d3eb5287,0x1074ad32d3eb5287,0xee60174a3eb5287,0x10a23d74a3eb5287,0xee1e0d124089287],8,[0x2ba22bf8007b0003,0x2c00007a00030c50,0x5b00040cf12b94,0xcf92ba42bcc2c08,0x2bc42c10007e0004,0x7a000303b02b9c,0x3027a2bac2c18,0xd582bc22bd0005d,0x2bca2bd8007b0002,0x2be2007f0001]),
(#[0x109e1cd124089287,0xee6005924089287,0x10a23c5924089287,0xee6013335e89287,0x10a23d3335e89287,0xee51d633617d287,0x10a159633617d287,0xf2a59333617d287],8,[0x32bec007f0001,0xd600d112c02007f,0xd002c1a007c0002,0x2c142bf4007f0003,0x2bfc007b00030d68,0x7900010d082c0c,0x2c2a007f00022c20,0x2c32006a00041020,0x10181f402c24]),
(#[0xf35bd333617d287,0xee6014c8617d287,0x10a23d4c8617d287,0x10a2a0048617d407,0x10a29feb3617d707,0x10a2a0048617d887,0x10a29feb3617db87,0x10a2a0048617e187],8,[0x2c2c2c3b005d0004,0x5b000410201f48,0x103020402c302c40,0x2c382c48007f0004,0x5b000710382048,0x230023092c502c58,0x2212820282140,0x221402c5a007e,0x20282c60007e,0x2c70007b0004007e,0xb9820182c68]),
(#[0x10a2a0048617e487,0x10a2a02d0617e487,0x10a2a2130617e487,0x10a2a28c8617e487,0x10a2a2139737e487,0x10a2a2aba317e487,0x10a29feb3617ea87,0x10a29feb3617ec07],8,[0xba02c78007e0002,0x2c802c98007d0003,0x10a0007d00012011,0x10c00ba8007d0002,0x10a82ca0007f0002,0x2c882ca8007f0003,0x2c72006e00020d70,0x10e0007d000110d0]),
(#[0x10a2a2aae617ec07,0x10a2a0048617ef07,0x10a2a2139737ef07,0x10a2a2aba317ef07,0x10a2a0048617f087,0xee51c892408b207,0x10a32f592408b207,0xee51d62d408b207],8,[0x10e810f0007e0002,0x22c84007e0001,0x210f83218007f,0x10d782c8d007d,0x7e00052cb0007e,0x17c01a6801983030,0x3038007b00031770,0x7e000417781a70,0x187018f01a783032]),
(#[0x10a302a2d408b207,0x10a305628408b207,0x10a332f28408b207,0xee6025de5e8b207,0x10a332f2e5e8b207,0xee6025e7708b207,0x10a305637708b207,0x10a29feb2bea7207],8,[0x1a0303a007b0006,0x188018c018f81a80,0x1a83040007f0006,0x196819d019501a88,0x1a903042007f0004,0x5b000719701958,0x1b281b9001b03048,0x40d8012711b48,0x1bb01ba83050007e,0x304a005d000612e9,0x1ca01c981d682cbc,0x3052007e00070d88,0x1cb01d702cc401b8,0x7d00041cc01d18,0x111015001e483080]),
(#[0x10a2a2aadbea7207,0x10a2a004860a7207,0x10a2a02d060a7207,0x10a2a213060a7207,0x10a2a28c860a7207,0x10a2a00486137207,0x10a2a02d06137207,0x10a2a21397337207],8,[0x11211508007f0004,0x7e00010d901120,0x2cd0007d00012cc8,0x11118007d0001,0x7e000112d1007e,0x2da1007f00012cca,0x11303088007f0002]),
(#[0x10a2a2aba3137207,0x10a2a2130615b207,0x10a2a28c8615b207,0x10a2a2139735b207,0x10a2a2aba315b207,0x109e7f894957f207,0x10a158894957f207,0x109e1d0e0957f207],8,[0xd982fa8007f0002,0x11148007b0001,0x7900031281007b,0x3113811503090,0xda011402f000079,0x22292d61007b0002,0x22312d69007b0002,0x1012d64007b0004,0x144025b8]),
(#[0x10a23c960957f207,0x10a15962f957f207,0x10a23d74c957f207,0xee5d2c95d97f207,0x109e436b8617f207,0x10a1592b8617f207,0x10a29fdc0617f207,0x1069d97b3617f207],8,[0x1092f08007d0004,0x7d0003145925c0,0x314c825c82d6c,0x14c025d02f0a007b,0x21ed0005f0001,0x112082d78006e,0x7e00011200007d,0x3098005f00012cd4]),
(#[0x10753d7b3617f207,0x107545133617f207,0x10a29ffa6617f207,0x10a29fff7617f207,0x109e807c8617f207,0x109e8fac8617f207,0x109f2f248617f207,0xee3a1cc8617f207],8,[0x2cea30a0006e0002,0x2cf22cf3005d0002,0x2d5230a8007e0003,0x2d5a007e00011fb0,0x2d622d63007b0002,0x21302d72007e0002,0x22d7a007e0001,0x15102d80005f]),
(#[0xee494cc8617f207,0x10a115248617f207,0x10a1597c8617f207,0x10973c048617f207,0x10a2a0048617f207,0x10ae04048617f207,0x10b968048617f207,0x10a2a79c8617f207],8,[0x2d8830b0007f0003,0x1c0007e00041fb0,0x120301fb82d90,0x7700022d98007b,0x7e00012ce830b8,0x2da8007e00012da0,0x32db0005f0001,0x2ce82db82dd9007e])],
[(#[0x10a2cd948617f207,0x10a2d52c8617f207,0x10a302bc8617f207,0x10a3304c8617f207,0x10a33f7c8617f207,0x10a2a0507617f207,0x10a210597617f207,0xee51e28a617f207],8,[0x2dba30c0007e0003,0x2dc0007e00031ff8,0x7e000220002cf0,0x7b000315182dc8,0x220082dca30c8,0x212d92dd2007e,0x123112de0007e,0x6e00011269007e,0x1520]),
(#[0x10a2a1344617f207,0xee51f2fe617f207,0x10a15b5d7617f207,0xee51f6ca617f207,0x10a15b6ca617f207,0xee51f85f617f207,0xee5d5cb0617f207,0x10a211cb0617f207],8,[0x231830d0007b0004,0x7f000312702168,0x31238216830d8,0x127813892170007d,0x21582cf8007e0004,0x7b000303b82178,0x4116021802d00,0x124021882d20007f,0x2190005f000203c0,0x7b00002191]),
(#[0xee5ec930617f207,0xf2abe130617f207,0xf3622130617f207,0x10973e130617f207,0x10a2a2130617f207,0x10ae06130617f207,0x10c4ce130617f207,0x10a2a9ab0617f207],8,[0x13992198007d0003,0x2d28007c00031248,0x7d000303c813a9,0x103d0125013b1,0x7d00012d30007c,0x12c8007d00011280,0x21280006f0001,0x12882d30007c]),
(#[0x10a2e66b0617f207,0x10a3325b0617f207,0x10a3a4430617f207,0x10a3abdb0617f207,0x10a2a2223617f207,0x10a2a2274617f207,0x10a2a2733617f207,0x1069dc3ae617f207],8,[0x15282de9007d0003,0x30e0007d00031290,0x7d0001136021d0,0x2d40007c00021298,0x12a8007d000112a0,0x112b0007d0001,0x7c000212b8007d,0x3c803c9]),
(#[0x1075403ae617f207,0x107547d2e617f207,0x10a2c8e4b617f207,0x10a34264b617f207,0x10a333531617f207,0x10a333582617f207,0x10a342c4e617f207,0x10a2a00496f7f207],8,[0x3d11259007e0002,0x12601261007c0002,0x13c121a0007d0003,0x2df0007e000312c0,0x7e000313c921b0,0x321d82df830e8,0x21e02d4830f0007e,0x21b830f8007e0004,0x7e000513d921e8,0x2cca2f182c843100,0x2db8]),
(#[0x10a2a02d16f7f207,0xee51d634db7f207,0x109e43a35e97f207,0x10a3a21b5e97f207,0x10a3a9b35e97f207,0x10a2a02d2e97f207,0x10a2a2132e97f207,0x10a23fd4ae97f207],8,[0x2f193108007f0003,0x3110004f00032dd8,0x7d000422102e00,0x118014a914b922a8,0x2ddd3118007d0004,0x7d000211b82260,0x5d000522682cf4,0x14b122c82f1b3120,0x14e9007d000311b8,0x7b000603d81250,0x14d914d122f82e18,0x11981188]),
(#[0x10a3a4db0e97f207,0x10a3ac730e97f207,0x10a2a004bf77f207,0x10a2a02d3f77f207,0x10a2a2133f77f207,0x10a2a28cbf77f207,0x10a29feb8057f207,0x10a2a2ab3057f207],8,[0x3d81258007d0002,0x14e12e50006e0003,0x3128007b00031260,0x7b000526b82de2,0x231026b92f203130,0x3138007b00050bf9,0x12380c01231826c0,0x26c13140007b0003,0x3148007d000314f1,0x7d000211c02330,0xda82f28]),
(#[0x10a2a004d717f207,0x10a2a02d5717f207,0x10a2a2135717f207,0x10a2a28cd717f207,0x10a29feb97f7f207,0x10a2a02d67f7f207,0x10a2a21367f7f207,0x10a2a2ab47f7f207],8,[0x151026c8007e0002,0x26d02f30007d0003,0x2f38007d00031519,0x7d0002152826d8,0x7f0003152126e0,0x411f023683150,0x2c023702f48007d,0x3158007f000411f8,0x303e002c82398,0xdb023a02f50007d]),
(#[0x10a2a004eeb7f207,0x10a2a02d6eb7f207,0x10a2a2136eb7f207,0x10a2a28ceeb7f207,0x10a15963a217f207,0x10a23d757217f207,0x10a2a2ab5577f207,0x10a2a2137f97f207],8,[0x15303160007b0003,0x3168007f00050c20,0xc28153923a82f58,0x2f603170007f0005,0x30c30154823b0,0xc3815413178007b,0x13503180007f0002,0x15582f68005d0003,0x2f70007b00041218,0x40db815502e70,0x15612e903188007b,0xc50]),
(#[0x10a2a2138657f207,0x10a2a21393d7f207,0x10a1597d1737f207,0x10a302bd1737f207,0xee51e293737f207,0x10a15a7a3737f207,0x10a2a134d737f207,0xee51f307737f207],8,[0x13283190007f0002,0x11383198007a0003,0x2458007d00031340,0x7e000511c815b8,0x15c023b823c02460,0x31a0006f00041208,0x2120012b823c8,0x412e031a8007f,0x23e024f831b8007d,0x31c8007f000312e8,0x12f023e0]),
(#[0x10a15b5e0737f207,0xee51f6d3737f207,0x10a15b6d3737f207,0x10a2a2097737f207,0xee51f868737f207,0xee5d5cb9737f207,0x10a211cb9737f207,0xee5ec939737f207],8,[0x23e831d0007f0004,0x7f000513101578,0x11d823f02cfa31d8,0x2d02007b000503e8,0x121011e0158023f8,0x2d1a31e0007f0004,0x7f000513002d14,0x130824002d0a31e8,0x31f0007f000203f0,0x2e1c007b00022408,0x31f8005f000511e8,0x1318158824102e24]),
(#[0xf2abe139737f207,0xf3622139737f207,0x10973e139737f207,0x10a2a2139737f207,0x10ae06139737f207,0x10c4ce139737f207,0x10a2a9ab9737f207,0x10a2e66b9737f207],8,[0x2d2a3200005f0005,0x603f813301590,0x2d122e2c3208005f,0x4040013381598,0x2d3a2d1432100077,0x3218007f00021348,0x3220007f00021350,0x3228006f00031358,0x7f000313602448,0x42d3a2d1a2e44,0x15f82e3c3230007f,0x1368]),
(#[0x10a3325b9737f207,0x10a3a4439737f207,0x10a3abdb9737f207,0x10a2a218a737f207,0x10a2a227d737f207,0x10a2a273c737f207,0xee5ed0d1737f207,0x1069dc3b7737f207],8,[0x16003238007f0004,0x7f000411f01390,0x13702d1c2e343240,0x32d42007f0001,0x13782e5c3248007f,0x13803250007f0002,0x13903260007f0002,0x15713268007a0003,0x32700077000313a0,0x3f82d2c]),
(#[0x1075403b7737f207,0x1069e3d37737f207,0x107547d37737f207,0x10a2c8e54737f207,0x10a3a55f1737f207,0x10a3acf71737f207,0x10a23d75a817f207,0x10a332f38817f207],8,[0x2d343278007a0003,0x3280005f00040282,0x304002d3c2e4c,0x28a2d442e54005b,0x24183288007f0004,0x7d000513b815a8,0x243824202e643290,0x2d4c007d000313c8,0x7b000324402430,0x411c82d6a2f0c,0x15d82dea3298007b,0xc20]),
(#[0x10a305a55817f207,0x10a2a2ab9237f207,0x10a2a2ab9597f207,0x10a2a2ab9fb7f207,0x10a23d7fe317f207,0x10a2a0d4d317f207,0x10a2a0def317f207,0x10a2a0fd5317f207],8,[0x2df22dfa007e0005,0x30c8015e82480,0xdc02ef532a0007f,0x2e0a2efd007f0003,0x2f05007a00030dc8,0x7e00040dd01140,0x11d015b124f02f15,0x2f3532a8007b0005,0x415c124882500,0x25082e122f45007d,0x2f5d007d000412d8,0xc9915d126e8]),
(#[0x10a23e4a6317f207,0x10a2a1443317f207,0xee60300a317f207,0x10a23f2e3317f207,0x10a2a213c317f207,0x10a23fd54317f207,0x10a2a2976317f207,0xee603e47317f207],8,[0x11582f6d007d0002,0x2f7832b0007d0005,0x424b8251826f0,0x24b82f8032b8007f,0x2f88007d00030dd8,0x5f00050df024c0,0x137015e12f9032c0,0x2f98007b00060408,0x11e815c924c82e1a,0x32c8007d00051228,0xd282e2a2e322f95,0x2e222fa0007f0004,0xde024d0])],
[(#[0x10973eaba317f207,0x10a2a2aba317f207,0x10ae06aba317f207,0x10c4ceaba317f207,0x10a2aa43a317f207,0x10a2e703a317f207,0x10a332f3a317f207,0x10a3a4dba317f207],8,[0x2e2a32d000770004,0x7d00020de82e4a,0x7d00020df02fa8,0x6f00020df82fb0,0x7d00040e002fb8,0xd282e4a2e322fc0,0x15d12fc8007d0003,0x32d8007700050c99,0xc2811f02e3a2fcd,0x2fc532e0007f0004,0x4082e42]),
(#[0x10a3ac73a317f207,0x10a3bba3a317f207,0x10a2a2b5c317f207,0x10a2a2e35317f207,0x10a305a57317f207,0x10a39d857317f207,0x10a2a213d757f207,0x10a2a2abbe17f207],8,[0x2e522fd8007f0003,0x2fd5007d00030292,0x7d000202c011f8,0x7f00030fd02fe0,0x60fd92e5a2fe5,0x24d82e622fe8005f,0x313c815e924e0,0xdf024e82ff0007d,0x24f826f8007d0002,0x25182ff8007d0003,0xe08]),
(#[0x10a2a213f257f207,0x10a2a2140697f207,0x10a2a2140d57f207,0xee6035c1ad7f207,0x9ee141ad7f207,0x10a2a2141ad7f207,0x10a2a28d9ad7f207,0x1069aeabfad7f207],8,[0x270032e8007e0005,0x41230136815f8,0x124025202e6a007e,0x2528007d00030410,0x6b000812481608,0x254825402e8201f8,0xe10127811781248,0x1882cb8006b001e,0x2e7a01f801112cd8,0x1ec014f02e8a1288,0x12b010a0123812c8,0x15f0114825381270,0x12680bb016201290,0xcd8132011291240,0x420041812c01278,0x16181148007a0002,0x41619007a0001,0xe180ce02e9a006a,0x420]),
(#[0x107512abfad7f207,0x10a332f4e717f207,0x10a305a6b717f207,0x10a33336b717f207,0xb1776e717f207,0x10a305653817f207,0x10a332f53817f207,0x10a305a70817f207],8,[0xe200ce8006a0002,0x20032f0007f0008,0xc30131025802eaa,0x7e000400201318,0xcd8042816402eb0,0x164832f8007f0005,0x25043013b80bb8,0x2cc016683300007f,0x2ce013e010f80190,0x1378020011300119,0x2eba13482ea21300,0x138010a81ec814f8,0x12f01358257012e8,0x12e00bb816501368,0x13d012f816291150,0x20130802d002c8,0x3e00060c501340,0x1609258825782ec8,0x3f000613981388,0x161125902eca3308,0x7e000413a00c38,0x13c0162116412ed0]),
(#[0x10a3bbe71c57f207,0x10a333557c57f207,0x10a3335a8c57f207,0x10a3a560ec57f207,0x10a3acf8ec57f207,0x10a342c74c57f207,0x10a3a57f4c57f207,0x10a3ad174c57f207],8,[0xe283000007d0002,0x2ed23310007b0003,0x3318007e00031631,0x6e000216392ee2,0x7c00020ce00428,0x7f00030ce82ee8,0x40c4016603320,0x2eda30083328007f,0x3330007f00030430,0x29a2eea]),
(#[0x10a3bc474c57f207,0x10a2a21397433207,0x10a2a2aba3233207,0x10a23d335eb0b207,0x10a29feb5eb0b207,0xb14135eb0b207,0x10a2a2ab0eb0b207,0xb16d30eb0b207],8,[0xc483338007f0003,0x3340007f000402d0,0x613e02e442e5c,0x2fe02c8d3348007d,0x70e302fc02f95,0x13f02d9c0208005d,0x2813f913f113f8,0x2c7c3350005d000a,0x261810982cd32cd2,0xc5814900be90be8,0x11001670005f001c,0x140801012d7414a1,0x140901002d7514a0,0x10b125d82dc41420,0x2600143810b025d9,0x14a9144826201108,0x14a81449141913e8,0x5f0004141813e9,0xe3814980bf10bf0,0x1092f12005f001c,0x2f9a021001082f13,0x10b925e02fda1478,0x2688146010b825e1,0x14d1145114881400,0x1489140114e11410,0x14e0141114d01450,0x301470]),
(#[0xee601334dde3207,0x10a2a21397697207,0x10a2a2aba3497207,0xee6025e88b9f207,0x10a3056388b9f207,0x10a2a213f2f9f207,0x10a2a2140df9f207,0xee6035c1b79f207],8,[0x3010335800470004,0x7d00030e402e04,0x414f826f83360,0x26f02ffd3368007d,0x3378005d00060e48,0x15d8153027782cdc,0x2ce4007f00050e50,0x1559153827582780,0x27983380007b0004,0x7b000315681600,0x6157016103388,0x27602e843390006d,0xe5815701540]),
(#[0x10a2a28d9b79f207,0x1069aeabfb79f207,0x107512abfb79f207,0x10a2e704e7b9f207,0x10a2e746b7b9f207,0x10a2e7657cf9f207,0x10a2e76a8cf9f207,0x10a2a2abd3053207],8,[0x16283398007d0003,0x33a0006900061560,0xcf016302e9c2e8c,0x33a8006900070e60,0x155116382e942e74,0x7f00060e680cf8,0x1548277027682eac,0x7f000415881578,0x15a816482edc33b0,0x2eb433b8007e0003,0x2ebc007e00030cf1,0x7600040cf92ee4,0xe702f3c2f2c33c0]),
(#[0x10a2a2abee053207,0x10a2a2abfb853207,0x10a305a71d053207,0x10a2a0048617f987,0x10a2a2139737f987,0x10a2a2aba317f987,0x10a29feb3617fb07,0x10a2a2aae617fb07],8,[0x2f642f54007e0004,0x7d00030e782790,0x40e8015512f74,0xc883004300c007e,0x3109007e00030e88,0x7f000630b83100,0x31e0324830883340,0x7d000416683210,0xe9032d032c83348,0x16781680007f0002,0x16881690007e0002]),
(#[0x10a2a2ab77793b07,0x10a29feb36180107,0x10a2a2aae6180107,0x10a2a2ab77794107,0x10a29feb36180287,0x10a2a2ab77794287,0x10a29feb36180407,0xee1e0d1241f4587],8,[0x16a0301a007f0003,0x16c0007d00011698,0x16c816d0007e0003,0x3024007f00030e98,0x6e00020ea016d8,0x6f000316e02c9c,0x116e82ca42cac,0x3f000016f0007e]),
(#[0xee60059241f4587,0xee60132d41f4587,0xee1e0d12423c587,0xee600592423c587,0xee601333603c587,0x10a29feb360a8587,0x10a2a2aae60a8587,0x10a29feb36138587],8,[0x17701771003f0003,0x3034003f00030ea8,0x7700020eb01870,0x7f00031e1033ca,0x417681e1933d2,0x1e31306433d4007f,0x1700007e00011e29,0x17081b98007e0002,0x1710007e0001]),
(#[0x10a2a2aae615c587,0xee1e0d15d980587,0xee600595d980587,0x10a29feb2bf80587,0x10a2a2aadbf80587,0x10a29feb2f580587,0x10a2a2aae2b80587,0x109e1d7386180587],8,[0x17201b60007b0002,0x5f0001001f0000,0x1890007d00011760,0x19a01ab0007f0002,0x21898007d0001,0x119a81ac0007b,0x1840007e]),
(#[0x10a23cfb86180587,0x10a29fd1e6180587,0x10a29fe116180587,0x109f2f0b36180587,0xee3a1b336180587,0xee47deb36180587,0xee494b336180587,0x10a1150b36180587],8,[0x18481ae0007e0002,0x18503082007e0002,0x17e01858007f0002,0x318b8007d0001,0x18681af81bf0005d,0x187833d8007f0002,0x188030b2007d0003,0x1888007d00011778]),
(#[0xee51d6336180587,0xee5ea6b36180587,0x1069abeb36180587,0x10750feb36180587,0x10973beb36180587,0x10a29feb36180587,0x10ae03eb36180587,0x10b967eb36180587],8,[0xb83112003f0004,0x7e00011ae816b0,0x309a007700031af0,0x6e000417e818a0,0x17f018a830ba33e0,0x30a233e200770003,0x18b8007d000118b0,0x118c0007e0001,0x18c8005f]),
(#[0x10a2a78336180587,0x10a302a336180587,0x10a3303336180587,0x10a2a00486180587,0x10a2a02d06180587,0x10a2a04b66180587,0x10a2a05076180587,0x10a2a073e6180587],8,[0x30c2311c005d0004,0x7e000418d030a2,0x19281bf8012030ca,0x1b001678007e0004,0x6e000218d81930,0x7f000218e03102,0x7e000218e83352,0x7e000218f8312a,0x7d000319002321,0x19081af81c00]),
(#[0x10a2a09c66180587,0x10a23de976180587,0x10a2a0d416180587,0x10a2a0fc96180587,0xee6025de6180587,0x10a2a13956180587,0x10a2a14376180587,0xee602f0b6180587],8,[0x1c083162007e0004,0x7e000219201b08,0x7d000219c81b10,0x7d000219281c10,0x5d000219381c18,0x7e000519401c20,0x1b402161232933e8,0x1b48007d00021948,0x33f0007d00041950,0x19601b202161])],
[(#[0xee602ffe6180587,0x10a23f2d76180587,0xee6035b06180587,0x9ee1306180587,0x10a2a21306180587,0x10a2a28c86180587,0xee603e3b6180587,0x1069aeaae6180587],8,[0x1b282169007d0004,0x7e00030eb81968,0x719881b502171,0x16b831f20218003f,0xec0178019182191,0x1983062007f001c,0x320217a031da0218,0x16a81ed116f81a98,0x2158176817c810c8,0x176017d01ac81838,0x191017300bc01bb8,0x17d817800bd91978,0x7d000304400438,0x2173819801718,0x519901b58007e,0x1b302199326a007f,0x7c00040ec81998,0x4400ed019b03272]),
(#[0x107512aae6180587,0x10973eaae6180587,0x10a2a2aae6180587,0x10ae06aae6180587,0x10b96aaae6180587,0x10a2aa42e6180587,0x10a30562e6180587,0x10a2a2c436180587],8,[0x19b81b38007d0003,0x327a007c00030ed8,0x7e0002026819c0,0x7e000219c81b60,0x5f000219d01b90,0x7c000219d81b60,0x7e00051b68327a,0x1b701c280128329a,0x1b78007e00031920,0xfe019e0]),
(#[0x10a2a2e296180587,0x10a33334b6180587,0x10a39d84b6180587,0x10a29feb46f80587,0x10a29feb87180587,0x10a2a2ab37180587,0x10a2a0d4a7380587,0x10a2a14407380587],8,[0x19e81b80007f0002,0x19f01be8007e0002,0x1b8821a1007e0003,0x2c9c007e00041a00,0x218d030c23124,0x21bf01c00006e,0x31c201c18007d,0x18d819301d88007b,0x1ca030d4007b0003,0x1958]),
(#[0xee6030077380587,0x10a3056377380587,0x10a305a547380587,0xb175717380587,0x10a2a2abb7580587,0x10a2a2abed580587,0x10a2a2abfad80587,0x10a305a71c580587],8,[0x1c9830dc007a0004,0x3e00080ee01970,0x16c0168830e40220,0x38188818481d20,0x1d4830ea007e0005,0x200c6019f00bc8,0x1a0305a1df8003f,0x18d017101a1816e0,0x18b01898012030fa,0x190017001aa030f4,0x16f01858168023c0,0x19082430187818c0,0x18c80bc81d501c78,0xc6019f818d81868,0x3142007b00031840,0x7b00050ee81d68,0xca01da01d98317a,0x1da8007a00020ef0,0x3312007e00060d00,0x1a001dc80bd01dd8,0xef8]),
(#[0xb1758ec580587,0x10a29feb36234587,0x10a29feb3630c587,0x10a2a2aae630c587,0xee60133363e4587,0x10a29feb36498587,0x10a2a2aae6498587,0x10a2a2ab77698587],8,[0x1a8306a003e0020,0x1283322330a0228,0x17081aa8333219c0,0x2578194819e016c8,0x1dc01938196019d0,0x19d817200bd01de0,0x1a0019881dd01940,0x4019980ca80ca0,0x7d00040d0019a8,0x1a18311c312433f8,0x310c33fa006f0004,0x7d00031a381a50,0x30f001a581b38,0x1a603114335a004f,0x23113134007e0004,0x7d00041a701a80,0xf081a881b282319,0xc08313c003b0005,0xf101a901c98]),
(#[0x10a29feb364e0587,0x10a2a2aae64e0587,0x10a2a2ab7774c587,0x10a2a2ab77770587,0x10a29feb87594587,0x10a2a2ab37594587,0x10a29feb9ef94587,0x10a2a2ab4ef94587],8,[0x23213402007f0004,0x7d00051aa00c10,0x1b200c182329340a,0x3194007f00021aa8,0x319c007900031ce8,0x7d00031ab81cf0,0x31bf81c1032ac,0x1c281c0833c2007e,0x1c4023a9007e0004,0x7e00041ad81c30,0xf181c481c3823b1]),
(#[0x10a23d33a2594587,0x10a2a2ab5fd94587,0x10a2a2ab70b94587,0x10a2a2ab74194587,0x10a2a07477794587,0x10a2a09cf7794587,0x10a23dea07794587,0xee6025e77794587],8,[0x1c5031ac007f0002,0x33aa339a007b0004,0x7f00031c581c60,0x31bd01c68308c,0x1ab81c7030940079,0x2501314c007b0005,0x41b001c781d88,0x1d903154316c007e,0x3184007f00021c88,0x31a4005f00041d10,0x1a081ae01690]),
(#[0x10a2a139e7794587,0x10a2a14407794587,0xee602f147794587,0xee6030077794587,0x10a23f2e07794587,0xee6035b97794587,0x10a2a28d17794587,0x10a2a29737794587],8,[0x31b43410007f0005,0x51ca823d92511,0x251931bc32b4007f,0x7f00041ba81cb0,0x1cb823d931c43418,0x31cc32bc003f0006,0xf201bb01cc023e1,0x23e931d4007f0003,0x31f4003f00051cc8,0xf281ad01c802409,0x32cc3420006f0005,0x71bc01cd031e4,0x32c42ca43422006f,0x1cd8320c32443194]),
(#[0xee603e447794587,0x1069aeab77794587,0x107512ab77794587,0x10973eab77794587,0x10a2a2ab77794587,0x10ae06ab77794587,0x10b96aab77794587,0x10a2aa4377794587],8,[0x241131fc007f0004,0x7900050f301ce0,0x1bd81cf832743204,0x3428006f00060f38,0x1be01d00321432d4,0x342a007700040f40,0x21d083284320c,0x21d10321c007f,0x31d183224007f,0x1af01d20322c005f,0x324432e4006f0004,0x1d283284]),
(#[0x10a3056377794587,0x10a332f377794587,0x10a2a2b597794587,0x10a2a2c4c7794587,0x10a2e74547794587,0x10a39d8547794587,0x10a2a2ab88594587,0x10a2a2abb7994587],8,[0x13832dc007f0005,0x51c881db0323c,0x1db816983234007f,0x7f00021ad81d30,0x7f00031d38321c,0x30fe81d40324c,0x1be81d483294007f,0x2419328c007f0003,0x334c006f00041d58,0x50f481d603344,0x24f93364336c007f,0xf501d70]),
(#[0x10a2a2abbaf94587,0x10a2a2ac12b94587,0x10a2a2ac2db94587,0x9eeac3e994587,0x10a2a2ac3e994587,0x10a2e7471c994587,0x10a333371c994587,0x10a2a2ab77848587],8,[0x25113374007f0003,0x3384007d00041d78,0x61b181db01d90,0x1d982529338c007d,0x1e0f581b301dc0,0x337a01b0307a005b,0x1b68339402300130,0x16d01b201ba033a4,0x1ac025411b401b78,0x1b701da01b081d80,0x1b301b100be11dc8,0x1b500d111bc81a10,0x30f680f601b88,0x1da81ac01dd00079,0x1dd833ba007d0004,0x7f00030d110f70,0x40f781de833b4,0x32e432c42cac007f,0x1d28]),
(#[0x10a2a2abedfa0587,0x10a2a2abfb7a0587,0x10a2a2ac131a0587,0x10a305a71cfa0587,0xb1758ecfa0587,0x10a29feb36180707,0x10a2a2ab77794707,0x10a2a2ab77729c07],8,[0x1c383174007e0004,0x7d00030f800cb0,0x50d081c58318c,0x1db81c4032ec007b,0x7f00061c901d30,0xc681de8332c32fc,0x3f00290f881d58,0x16e801b830721e00,0x1cd833041d380238,0x138333c1d2832f4,0x1d78331c1d081ce8,0x16d81c6816a02758,0x1d1827691ca81d40,0x1d301c481c301cb8,0x1c701c500c681df0,0xcb01d581cc81c60,0x1cf000481ce00cb8,0x33f8007c00030d08,0x7f00031df833e2,0x41e00342a3422,0x1e5027103430007f,0x1e58]),
(#[0x10a2a21397795c07,0x10a2a28d17795c07,0x10a2a2ab88595c07,0x10a2a2aba3595c07,0x10a2a21397796207,0x10a2a28d17796207,0x10a2a2ab88596207,0x10a2a2aba3596207],8,[0x7e0000007d0000,0x1e683438006e0002,0x1e783440006f0002,0x7e0000007e0000,0x1e88343a006e0002,0x1e9836c1007f0002]),
(#[0x10a159633630e507,0x10a23d750630e507,0x10a23d335eb0e507,0xee5d3a3363e6507,0x10a2a0048649a507,0x10a2a02d0649a507,0x10a2a2130649a507,0x10a2a28c8649a507],8,[0x344a3513007f0004,0x7d0003215022f1,0x51fe922b13609,0x345a0159360c007b,0x4f000026112678,0x26c83460007e0003,0x3619007d00021ea8,0x3621007d000326d0,0x7d00011ec026d8,0x26e0]),
(#[0x10a2a2139769a507,0x10a2a2aba349a507,0x10a29feb98396507,0x10a2a02d68396507,0x10a2a21368396507,0x10a2a2ab48396507,0x10a2a004eef96507,0x10a2a2136ef96507],8,[0x3468371c007b0004,0x7b00031ec82700,0x20f9026e83748,0x41f182388007d,0x1ed923903631007d,0x2378007d00021f20,0x3639006f00030448,0x7e00020f982380,0x7d00011ed83640,0x3649]),
(#[0x10a15963a2596507,0x10a23d4cf2596507,0x10a2a21386996507,0x10a2a28d06996507,0x10a2a2ab6d596507,0xee494cd17796507,0x10a1152517796507,0x10a1597d17796507],8,[0x6e0002007d0000,0x7f00001ed83650,0x23432007e0001,0x31f303444006e,0x200823b82489007e,0x24913454007e0004,0x7e00041ed820e0,0x1ef020f02499345c])],
[(#[0xee5ea8517796507,0x10a2a05107796507,0x10a2105a07796507,0xee51e2937796507,0x10a2a16267796507,0xee4962f77796507,0x10a2a16777796507,0x10a2a16c87796507],8,[0x211824a1007e0002,0x23c02501007e0002,0x6e0002007d0000,0x7e000325302718,0x321b02421351a,0x21a82429347a007f,0x24313482007e0002,0x24513522007e0003,0x21c0]),
(#[0xee51f3077796507,0xf2abdb877796507,0xf3621b877796507,0x10a15b5e07796507,0x10a16a8e07796507,0x10a2cf7607796507,0x10a2d70e07796507,0xee51f6d37796507],8,[0x21d02448007d0002,0x24393488007e0003,0x352b007c000421d8,0x21e024413484,0x3532006e0003007d,0x6e0003106834c8,0x3107034d0353a,0x107834923543007e,0x1f0034a000770003,0x450]),
(#[0x10a15b6d37796507,0x10a2a20467796507,0x10a2a20977796507,0xee51f8687796507,0xee5ec8e87796507,0x10a2a20e87796507,0xee5d5cb97796507,0x10a211cb97796507],8,[0x34a83562007f0005,0x31f501f081ee8,0x1018349a354a006e,0x34c23552006e0003,0x34b2007e000234bc,0x34da005f00020458,0x34e2007e00020d38,0x4005f00001020,0x1f10356a356b007f,0x1f11]),
(#[0xee5ec9397796507,0xf2abe1397796507,0xf36221397796507,0x10973e1397796507,0x10a2a21397796507,0x10ae061397796507,0x10c4ce1397796507,0x10a2a9ab97796507],8,[0x13583007d0001,0x5d000234e8005b,0x5b000234ba358b,0x7d000034f034bc,0x23c8007d0001,0x359b005d0004006f,0x34f034c23572]),
(#[0x10a2e66b97796507,0x10a3325b97796507,0x10a3a44397796507,0x10a3abdb97796507,0x10a2a218a7796507,0x10a2a21db7796507,0x10a2a222c7796507,0x10a2a227d7796507],8,[0x272035a3007f0003,0x2561007d00032559,0x5d00031f182550,0x31f8034c43593,0x1f8834f8357a007d,0x335c3005d0001,0x102834d2355a006e,0x7d0000007d0000]),
(#[0x10a2a273c7796507,0xf2abe9c47796507,0xf36229c47796507,0x1069dc3b77796507,0x1075403b77796507,0x107547d377796507,0x10a2a2ab81996507,0x10a2a2ab84f96507],8,[0x6a0001007f0000,0x35ab007c00023500,0x34ec005b000334e4,0x6e00041f691f68,0x1f811f7034f435b2,0x35ba35bb005d0005,0x21f891f8834fc,0x41fb835fa006e,0x1fc035083602006e,0x1fd0]),
(#[0x10a23d75a8596507,0x10a23d7fc8596507,0x10a2a04c08596507,0x10a2a05118596507,0x10a2a09d08596507,0x10a23dea18596507,0x10a2a0fd38596507,0xee6025e88596507],8,[0x360a360b00730006,0x1fd81ef01ef13510,0x1ef93612007e0003,0x361a007e00021ee0,0x362a007e00022460,0x3642005f00042509,0x21fe024782728,0x21fe03652006e,0x327303658006e,0x1ff027383660004f]),
(#[0x10a2a14928596507,0x10a2a1b888596507,0x10a23f2e18596507,0x10a2a1e618596507,0xb160e18596507,0x10a23f5ba8596507,0x10a2a213a8596507,0xb163ba8596507],8,[0x35203668006e0007,0x21c0248024d924e1,0x3670007f00021e38,0x3678006e00043528,0x500501fc00240,0x353835583680006e,0x7f001710301088,0x21f036881e882201,0x20681e9901403451,0x2348354020203530,0x20381e6824a92359,0x20f81fe020d01ff0,0x8109010801ed8,0x356802483690007b,0x20901f111fc82470,0x3698006e00020058,0x2209007f00212028,0x36a01e9001513448,0x1ea10148345921f8,0x3560207820b80248,0x23612350357820a8,0x1fa81e7024b12150,0x24681fe820d81e81,0x1ee81ee021001f28,0x1061005820882080]),
(#[0x10a2a28d28596507,0x10a2a29748596507,0xee603e458596507,0x10a2a29c58596507,0x10973eab88596507,0x10a2a2ab88596507,0x10ae06ab88596507,0x10b96aab88596507],8,[0x202836a8006e0002,0x36aa3709006e0005,0x4202835883590,0x1fd0358036b0005f,0x36b8005f00040fa0,0x31038202835a8,0x202035b03588005f,0x202836c0006e0002,0x203036c8007e0002,0x203836d0004f0002]),
(#[0x10a2aa4388596507,0x10a2d03b88596507,0x10a2d7d388596507,0x10a3056388596507,0x10a332f388596507,0x10a3422388596507,0x10a2a2b5a8596507,0x10a2a2c4d8596507],8,[0x36d83711006e0005,0x4205035b03590,0x2070359836da006e,0x36e0006e00042108,0x42110208835b8,0x2478274036e8005f,0x36ea007b000520d0,0x211820e01f1935a0,0x256936f2007e0004,0x6e000220e81f21,0x6e0004202836f8,0x2120202835c036fa]),
(#[0x10a2a2e338596507,0x10a2a213f2996507,0x10a2a28d72996507,0x10a2a21472d96507,0x10a2a2ac52d96507,0x10a2a2147cf96507,0x10a2a2139784a507,0x10a2a28d1784a507],8,[0x20283700005f0002,0x25592748007e0002,0x25312750007d0002,0x252035e0007d0005,0x6218821702538,0x2528257935f0007b,0x2219821702540,0x325482589007d,0x35723552372c005f,0x35c2372d005f0003,0x359a]),
(#[0x10a2a2ab8864a507,0x10a2a2aba364a507,0x10a23d4d17946507,0x10a2a21397946507,0x10a23fd517946507,0x10a3a4db77946507,0x10a3ac7377946507,0x10a2a2aba3746507],8,[0x343a3758006e0006,0x21f036d836aa36f8,0x37083759007f0004,0x7f000522003710,0x221826a926b1344c,0x370d005f00022248,0x356c007b00063554,0x2250222026a12699,0x3715005d00032270,0x7d000322883574,0x4229035bc357c,0x22d0372a375b005d,0x22e8]),
(#[0x10a2a2ab77aae507,0x10a2a21397af6507,0x10a2a28d17af6507,0x10a2a2ab888f6507,0x10a2a2aba38f6507,0x10a2a213d7fa2507,0x10a2a2abbeba2507,0x10a2a214073a2507],8,[0x270835ca007d0004,0x7d000323402338,0x2272027483734,0x327192750006e,0x234827382730006e,0x27293760007d0004,0x7d000223582741,0x7f000323682798,0x323a82759346d,0x46023783472007e]),
(#[0x10a2a2140dfa2507,0x10a2a214331a2507,0x10a2a28db31a2507,0x10a2a214733a2507,0x10a2a2ac533a2507,0x10a2a2147d5a2507,0x10a2a28dfd5a2507,0x10a2a2abb8056507],8,[0x23803724007d0002,0x27a035cc007b0004,0x7b000225502388,0x7f0006256027a1,0x2570239835da35d2,0x7d0005240023e8,0x23e823b0276835ea,0x3744007f00052410,0x258023a0277035ec,0x276135f4007b0003,0x3622007b00032590,0xfa82778]),
(#[0x10a2a2abee056507,0x10a2a2abb8176507,0x10a2a2abbed76507,0x10a2a2abee176507,0x10a2a2ac13376507,0x10a2a2ac19f76507,0x10a2a2ac5d776507,0x10a2a2ab77947587],8,[0x364a363a007b0004,0x7f00050fb02788,0x23682781371a374d,0x3755007d00030fb8,0x5b00050fc02370,0x2380278937223770,0x3765007b00050fc8,0x24a0249023883732,0x373a376d007d0005,0x624a825682390,0x279137423778007d,0x624d024c023a0,0x370434433442005b,0x10402628369c]),
(#[0xb16d377947587,0xee1e0d123eb4c91,0x109e1cd123eb4c91,0xee6005923eb4c91,0x10a23c5923eb4c91,0xee60132d3eb4c91,0x10a23d32d3eb4c91,0xee601333617cc91],8,[0x36142691005f0025,0x3615269025a80159,0x2660025025a90158,0x26503694263836a4,0x259826a9268036e4,0x2609266825a025f9,0x259926a826812699,0x2608266925a125f8,0x264025f025e82698,0x2105800602648,0x2a002a010077,0x27aa005f0003007f,0x7c0000282827ab,0x288a2a0800770003,0x2892007b00012830,0x2a322a3300590003,0x2868])],
[(#[0x10a23d333617cc91,0x10750feb3617f211,0x10a2a7833617f211,0x10a2a28c8617f211,0x107512aae617f211,0x10973eaae617f211,0x10a2aa42e617f211,0x10a2d03ae617f211],8,[0x2a3a2a3b007f0003,0x33e0006a00042870,0x128b828c22a10,0x7e00032a18007e,0x427e128e02940,0x28e8293827b2006e,0x28f0006e00032838,0x7c000102a02840,0x2950007e00022948,0x27e1]),
(#[0x10a29feb36233211,0x10a2a2ab77433211,0x10a2a28d17793211,0x107512ab77793211,0x10a2aa4377793211,0x10a29feb3617f991,0x10a2a2ab7737f991,0x10a2a2ab77793991],8,[0x2a8833f8007e0004,0x76000429002920,0x28482930293a27b8,0x29623420007f0004,0x6b000527e92958,0x296829722d133428,0x2d1b007f00022850,0x2a12007e000327ec,0x7e0003298029a0,0x4285829b029c0,0x29b829c831e1007f,0x2860]),
(#[0x10a2a28d17796511,0x107512ab77796511,0x10a2aa4377796511,0x10a2a2ab77796c91,0x10a2a0048617f9cc,0x10a2a2130617f9cc,0x10a2a2139737f9cc,0x10a2a2aba317f9cc],8,[0x32a58007e0001,0x2a582a2034bb006a,0x2a2834c3007e0003,0x3553005f00032a60,0x7b00052aa82a90,0x30b030a831283131,0x3141007d00052de2,0x2cb830d830d03138,0x32503360007d0006,0x2cc031c8322031b8,0x32a03368007d0006,0x2ae82ffd32b832b0]),
(#[0x10a2a02d0623654c,0x10a2a2130623654c,0x10a2a2139743654c,0x10a2a2aba323654c,0x107548154779654c,0x10a2d0825779654c,0x10a2aa855859654c,0x10a3c37d5859654c],8,[0x2f303619007d0004,0x7d00042d7b2dc9,0x2cd82de92f383621,0x3468371c007f0004,0x7d00052ce02e3c,0x2f6d2fc82f5d3748,0x3480007800042af0,0x12d4a2d4b3481,0x6e00053488007e,0x2df22dfa2e633518,0x3528007b00022b80,0x2b88]),
(#[0x10a2a214f319654c,0x10a2a2150099654c,0x10a2a28e8759654c,0x10a2a298a759654c,0x10a2aa86b759654c,0x10a2d07eb759654c,0x10a3acb6b759654c,0x10a3c37eb759654c],8,[0x35d835d0007f0005,0x62d0827f02ea0,0x2e6a2ec135e0007d,0x42d2027f82e7a,0x2ea935e935e8007f,0x35f0007d00032ea8,0x7d00052e822ec9,0x28002e8a2eb02ed1,0x2ed9007f00032b90,0x7d00032b982808,0x12ba02e922eb8,0x2ba8007f]),
(#[0x107548171c99654c,0x109774171c99654c,0x10a2d0842c99654c,0x10a3a53d7c99654c,0x10a2a2ab8864a54c,0xb17155864a54c,0x10a2a2ad3874654c,0x10a2d07f1cb4654c],8,[0x2e732ee1007c0005,0x32af82e722ee0,0x2a82b002ee9007c,0x28012e9b007d0002,0x28082809007f0002,0x35fa35f8006f0009,0x2d5a2d582fb936c8,0x2200682b082d90,0x2de234602f21006f,0x2de02d502c843628,0x2c682d522c81362a,0x2d882da82cb03668,0x2f442cca2f413670,0x2db02ac02fe92cc8,0x2ad92df22dd02d80,0x2adc2df02dd22d7a,0x62bb82bb02d78,0x2f632f533740007b,0x42e202b102e08,0x2b183003300b005b,0x2bc0]),
(#[0x10a3acb71cb4654c,0xb17171d176ccc,0x10a29feb361805d1,0x10a2a2aae61805d1,0x10a2a2ab777945d1,0x10a29feb36180751,0x10a2a2ab77380751,0x10a2a2ab77794751],8,[0x2e722f73007d0004,0x5f00292bc82b20,0x2ef02c8d37502ffd,0x2ef52c8837552ff8,0x2f802fb037782f78,0x2f552f4d2fe02ef8,0x2f6d2ae030052fd0,0x2fe52efd2f752f00,0x30002fd52f502f48,0x2f702f052f682ae5,0x2b282b382ff02f88,0x2bd000702fa02b30,0x303a007e00022bd8,0x30d1007d00043038,0x52b4030403048,0x305231b931bc003f,0x7e00032b483050,0x6305833da3400,0x33f233ea3408007e,0x4306830783028,0x31b1341a3412007f,0x3070]),
(#[0x10a2a00517796551,0x10a2a21397796551,0x10a2d07d47796551,0x10a2d81547796551,0x10a2a2ab88ba2551,0x10a2a2aba3ba2551,0x10a2a2ace7ba2551,0xb1716b7ba2551],8,[0x30c832a9007e0002,0x31a03228007d0003,0x3291007b000330e0,0x7e00032be030e8,0x42be830f03484,0x3160337833c0007f,0x3168007f00033298,0x7d0008315032d8,0x32f0317035ec3020,0x7831f82b5031d0,0x34683370007f0025,0x32582c9030883019,0x31c0322035d231b0,0x33b03230338032e8,0x3399309031a82ac8,0x3158315032603190,0x2ad432f832383300,0x31d0318831983180,0x31e8281828103288,0x2bf82bf00078]),
(#[0x10a2a2ad38ba2551,0x10a2d07f1cfa2551,0x10a2d8171cfa2551,0x10a3a51f1cfa2551,0x10a3acb71cfa2551,0x10a2a21397796cee,0x10a2a2aba3596cee,0x10a2a214f37a50ee],8,[0x338935f4007b0007,0x2b58330831783391,0x33b8007e00053268,0x2c002b60331033a1,0x331833a9007b0003,0x3328007f00042c08,0x32c1028182b68,0x2c1802b23330007f,0x35a33734007d0002,0x36433760007d0005,0x33450365336e9,0x34b028203470007b]),
(#[0x10a2a28e87ba50ee,0x10a2aa86b7ba50ee,0x10a3acb6b7ba50ee,0x107548171cfa50ee,0x10a2d0842cfa50ee,0x10a2a2ad3f8590ee,0x10a2aa871d0590ee,0x10a3c37f1d0590ee],8,[0x5d0001007b0000,0x34e0005d00022c20,0x3490007800032c28,0x5f000334e134e0,0x63500349a3498,0x364a363a3723006b,0x335802b703508,0x2c3035483538006e,0x35a83540006b0003,0x2c38]),
(#[0xb17171d05986e],1,[0x343a3769006f001f,0x377136583438376c,0x36f83600366036d0,0x365236f0363a3632,0x3638363036fa3602,0x36783688365036f2,0x36b02c502b783680,0x2c402c60008036b8,0x2c48])]
])

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def level7 : Table := (100,[
[(#[0xc2bd690d168e40a81,0x1572c890d168e40a81,0x1574b339b588e40a81,0x1652d139b5e0a40a81],4,[0x240025007f0006,0x20002200210023,0x390000007d0005,0xa002800380029,0x64006509f0007f,0x5900610063005c,0x8005800600062,0x8a10a01420007e,0x3200680088006a,0x30]),
(#[0x16590085b5e0a40a81,0x165901ccd0b0a40a81,0x165901ccd123640a81,0x1652d139b5e0f09802],4,[0x810a8007d0006,0x10004000710090,0x84009a007f0009,0x7900810098007c,0x600180048004a,0xa400aa1998007e,0x3005000a100a8,0xe000e114840077]),
(#[0x16590085b5e0f09802,0x165901cc3de0f09802,0x165901ccd123b09802,0x18ed2b39b5e0f09803],4,[0x11ac149400770009,0xe800d100b000e9,0x500b800d000b1,0xf00e04148c0077,0x77000400c000d8,0xc800f800f91974,0xd340cfd007f0006,0x130014801d001e0]),
(#[0x18f35a85b5e0f09803,0x18f35bcc3de0f09803,0x18f35bccd0b0f09803,0x18f35bccd123b09803],4,[0x1d801e8007d0004,0x7b000501380150,0x16801000e1c0e94,0xf3d007b00040158,0xa01f001f80e0d,0x19851aac1a15007f,0x1c8020002080210,0x12801b001c0]),
(#[0x18f3efe0d123eb1803,0x18f3f4005923eb1803,0x18f3f40132d3eb1803,0x18f3f4013335cb1803],4,[0x23e22a32007f0007,0x16001a002180238,0x240007d00050140,0x110017001800220,0x24f42a3a007b0006,0x118017801900108,0x280c2a42007f0009,0x22802300248272c,0x12001880198]),
(#[0x18f3f4013336179803,0x1652d139b5e0f09804,0x16590085b5e0f09804,0x165901cc3de0f09804],4,[0x3144322a007f0006,0x1b801a802500258,0x2e1150c005f0003,0x2e9007f000502e0,0x260029002e80291,0xdfc159c007f0005,0x26802a002f0]),
(#[0x165901ccd123b09804,0x18f3efe0d123eb1804,0x18f3f4005923eb1804,0x18f3f40132d3eb1804],4,[0x196c1c84005f0005,0x7028803080309,0x33823922b6a007e,0x29802a802f80318,0x3210340007d0005,0x5027002b002c0,0x2d024ec2c52007b,0x27802b8]),
(#[0x18f3f4013335cb1804,0x18f3f4013336179804,0x1652d139b5e0f09805,0x18ed2b39b5e0f09805],4,[0x278c2e22007f0009,0x329033103482724,0x6028002c802d8,0x358313c3172007e,0x4031003000351,0x41910f4149c005f,0xd05007f00060418,0x3b8039903b90d04,0x398]),
(#[0x16590085b5e0f09805,0x18f35a85b5e0f09805,0x165901cc3de0f09805,0x18f35bcc3de0f09805],4,[0x3a10421007f0005,0x5036003a00420,0x3c003a903c1007d,0x7f0005000003a8,0x3c804280dac14a4,0xe9c007f00040368,0x3d003e00de4]),
(#[0x165901ccd123b09805,0x18f35bccd123b09805,0x18f3efe0d123eb1805,0x18f3f4005923eb1805],4,[0x441192c005f0004,0x7f000a03880440,0x46119541a1c1a1d,0x458046004490459,0x7e000703900448,0x4680488239a2a4a,0x603b003d80430,0x3f804710490007d,0x8037003e8]),
(#[0x18f3f40132d3eb1805,0x18f3f4013335cb1805,0x18f3f4013336179805,0x1652d1390968e89807],4,[0x24a42a52007f0005,0x9037803f00408,0x26dc27942a5a007f,0x410047904810498,0x7e000603800400,0x4a104a830e4317a,0x6f000304500438,0x5c00629062c]),
(#[0x18ed2b390968e89807,0x165900850968e89807,0x18f35a850968e89807,0x18f3efe0d0b0a89807],4,[0x5fc0b2c007f0007,0x592058005f90b29,0x631005f00050590,0x568059805c80601,0x6090b31007d0006,0x5a005b005880973,0x1eda1f0a007e0008,0x5d005781ed81f08,0x5a805aa]),
(#[0x18f3f40058b0a89807,0x18f3efe03de0ba9807,0x18f3f3ffc5e0ba9807,0x18f3f4013260ba9807],4,[0x1ef01f10007e0005,0x7057005b812b0,0x1f191f3a1f4a007e,0x61006380e5a1ee1,0x1ee91f21007d0005,0x905e806181060,0x1f341f421f52007f,0x12e21ef91f011f29,0x5f00620]),
(#[0x63290d16929d807,0xc2bd690d16929d807,0x1572c890d16929d807,0x1650e690d16929d807],4,[0x73c0729007f002c,0x73d072804f40360,0x952036a02600774,0x733073204e904f9,0x6c1026a07690712,0xc2078906c806e1,0x4f804e80953036b,0x642056906430568,0x6c0026b07680713,0x6c906e000c30788,0x71906e8071806e9,0x5f000606f106f0,0xba082900b8082c,0x5f000a00bb0828,0x36a090908740360,0x7b0036b090807b1,0x5f000b06fa06fb,0x7c1091105090884,0x70907c009100508,0x56907080568]),
(#[0x18eb4090d16929d807,0x1574b339b58929d807,0x18ed2b39b5e0e9d807,0x18f35a85b5e0e9d807],4,[0x7510b39007d000c,0x7500b38079107f1,0x70306d0079007f0,0x5f0007070206d1,0x93009d009310934,0x8072007220723,0x1f7001181f72007e,0x8a00d080d0a011a,0x370007d000b0860,0x1f79037a1fe81faa,0x80a08d008c00662,0x1007b8]),
(#[0x18f3ee99b5e0e9d807,0x109cd5b5e0e9d807,0x18f35bccd0b0e9d807,0x18f3efe0d0b0e9d807],4,[0x5491fb2007d000a,0x57008e81f801ff0,0x74005e8081808d8,0x1dfa1df0007f002d,0x2701f62052c0370,0x1fca07d001101f92,0x5190531095a037a,0x758027a1f5808fa,0x1f8907c807780822,0xcf005e806980570,0x1006a8065a064a,0x92007f809180830,0x848080007a807e0,0x7a008c807e80780,0xe0812079808e0,0x3801fd41ffa007f,0x3821fd11ff81fa4,0x8520678067a1fa1,0xd001808780850,0x1fdc2002055c007f,0x1fd9200005591fc4,0x8f005f008f21fc1,0x74805f2])],
[(#[0x109e1cd0b0e9d807,0x18f35bccd123a9d807,0x1652d139b59d709807,0x18ed2b39b59d709807],4,[0x1e021e00007f0036,0x524053c09600380,0x76202801f6a0900,0x1201f9c08aa1fe4,0x3821fbc088a0838,0x902052105390962,0x1fe1076002821f68,0x83a01221f9908a8,0x115005f01fb90888,0x115205f206720652,0x1806b006700650,0x94208b0094008b2,0x8ba08b808680898,0x8580842085a0840,0x200c2012007e0009,0x94818c020092010,0x709380928092a,0xb600b610b64005f,0x9d00a180a1a0a1b,0xb550b6c007f000d,0xb510b530b690b54,0xa230b500b520b68,0xa000a200a22]),
(#[0x1652d139b5a7909807,0x18ed2b39b5a7909807,0x1652d139b5bbd09807,0x18ed2b39b5bbd09807],4,[0xb710b74007f0004,0x7f000a09d00b70,0xb790b5c0b5d0b7c,0xb5a0b780b590b5b,0x7f000309f00b58,0x614a814a914ac,0xb9b0b9c0b9d007f,0xb980b9a0b99]),
(#[0x1652d139b5c2909807,0x18ed2b39b5c2909807,0x16590085b5c2909807,0x18f35a85b5c2909807],4,[0x14b114b4007f0003,0xc04007f00061508,0xbaa0be10c010be4,0x14b9007f00050ba8,0x6c00bb015980be9,0xbf10c09007d0004,0xbb80bc8]),
(#[0x1652d139b5dd909807,0x18ed2b39b5dd909807,0x1652d1399780f09807,0x18ed2b399780f09807],4,[0x14c114c4005f0003,0xc3d007f000614c0,0xc3a0c390c3b0c3c,0x14f4007700040c38,0x614c80ca914e1,0xd330cd40d15007f,0xc480c680cb1]),
(#[0x165900859780f09807,0x18f35a859780f09807,0x16590085b0d0f09807,0x18f35a85b0d0f09807],4,[0xcb914e9007f0005,0x406c80c5014d0,0xc700cc10f39007f,0x14f9007b00070c58,0xc8814d80ce10ea1,0x7b000406d00969,0xc900c980ce90ea9]),
(#[0x12da5939b5e0f09807,0x15417139b5e0f09807,0x1663e739b5e0f09807,0x16ca6b39b5e0f09807],4,[0x2881504005f0006,0x28b1500028a1501,0x5f0006007f0000,0xd1c0d1d201a201b,0x5f000715101511,0x20200d240d2d2022,0x15180d210d2b]),
(#[0x16530a2db5e0f09807,0x18ed642db5e0f09807,0x1653a9a5b5e0f09807,0x18ee03a5b5e0f09807],4,[0x2028161c005f0006,0x15200d190eb11529,0x10b410c4007f0009,0xeb90ba915312030,0x40d380e820cb1,0xa7915381539005f,0x10fd007f00060a78,0xa810ec00ec110fc,0xa80]),
(#[0x165404c5b5e0f09807,0x18ee5ec5b5e0f09807,0x16545fe5b5e0f09807,0x18eeb9e5b5e0f09807],4,[0x1559162c005f0006,0x9800a9915480d51,0xee1115c007b0006,0x9880aa10ec80d59,0xd611561006f0005,0x609900a881550,0xed80ef1117c007e,0x9980a900d40]),
(#[0x1655d7c9b5e0f09807,0x18f031c9b5e0f09807,0x15792649b5e0f09807,0x1657aacdb5e0f09807],4,[0x1571163c005f0007,0xaa90d7015700d71,0xef9007b00040aa8,0x60ab00ab10ef8,0x15780d811579007f,0xa06d80a380d80,0x15912038205a007f,0xf000bb015800d89,0x4f80dc80cb8]),
(#[0x18f204cdb5e0f09807,0x157ac059b5e0f09807,0x166a1685b5e0f09807,0x16bf8485b5e0f09807],4,[0x20402062007d0009,0xbb815880d910f11,0x60dc00cc00f08,0xda10f1911a4007f,0x60a400da00f18,0x15a1206a206b007f,0x70db015a00db1,0xf212048207b007f,0x4f90db815a80dc9]),
(#[0x16d09a85b5e0f09807,0x18e24485b5e0f09807,0x16593979b5e0f09807,0x18f39379b5e0f09807],4,[0x20502072007e0006,0xdc015b00dd10f29,0x20822083007c0007,0xdd80f300dd90f31,0x15c1007f000504b0,0x9520de815b80da9,0xde10f49007f0004,0xdf00f40]),
(#[0x179e3699b5e0f09807,0x188d6a99b5e0f09807,0x18f4c705b5e0f09807,0x18f5667db5e0f09807],4,[0x15c91644005f0009,0xa480e4015c80e41,0x6097809790a50,0x15d00e2115d1007f,0xb06d80a600e20,0xf510bc1164c007f,0xf500bc00e290cc9,0xa700a580e280cc8,0xe310f59007d0005,0xa680e300f58]),
(#[0x165900e0d5e0f09807,0x18f35ae0d5e0f09807,0x16590106cde0f09807,0x18f35b06cde0f09807],4,[0x1623208a007f0007,0xf200f0015d810cb,0x2092007e000706e0,0xbc815e010d310e3,0x5f00070f080f48,0xf6015e811011654,0x506e80aa80ae8,0xf6811091119007d,0xab00af0]),
(#[0x1659013bf5e0f09807,0x18f35b3bf5e0f09807,0x165901711de0f09807,0x18f35b711de0f09807],4,[0x11611631005f0007,0x9910af80f7815f8,0x133c007d000506f0,0x9990b000f801169,0x1181165c005f0007,0x9a10ad80fa81600,0x1344007d000606f8,0xae00fb00fa01189,0x9a9]),
(#[0x1659019715e0f09807,0x18f35b9715e0f09807,0x1737b7ffc5e0f09807,0x18f48813c5e0f09807],4,[0x134c0bdc007b0009,0xfe01608125c112c,0x6070009700fd0,0x1244121c1354007a,0x809b10fd80fc0,0x1289166112cc005f,0x9b8104810101610,0x1669007e00060708,0x1038101810800bd0,0x968]),
(#[0x1652d139b5f1d09807,0x18ed2b39b5f1d09807,0x165901cc3df1d09807,0x18f35bcc3df1d09807],4,[0x209a209b005f0008,0x14e5152c14e4152d,0x7f000916701671,0x1534153520a220a3,0x143814291439151c,0x20bb005f00091428,0x15c414ec15dc20aa,0x710144016781584,0x20b220c3007b0007,0x145815b4158c15e4,0x1448])],
[(#[0x165901ccd10f709807,0x18f35bccd10f709807,0x1652d13a25b3b09807,0x18ed2b3a25b3b09807],4,[0x1729177400770005,0xa09c016a01741,0x177c178c1a25007f,0x16c0174917591aab,0x309c816a816b8,0xa990a9c1718005f,0x179c1a2d007f0009,0x16ea16d817991a2b,0xaa10aa416e8]),
(#[0x1659008625b3b09807,0x18f35a8625b3b09807,0x1652d225b123b09807,0x18ed2c25b123b09807],4,[0x172017a1005f0006,0x7180a890af816f0,0x1bb91d7d007d0008,0x16f8170816e017a9,0x5f00030a910b00,0xa0ac80ac91824,0x1a3b1a441a45007f,0x17c01a3a17e917c1,0xad00ad117e8]),
(#[0x16590171b123b09807,0x18f35b71b123b09807,0x1655e474d123b09807,0x18f03e74d123b09807],4,[0x17f017f1005f0005,0xa07200ab80ab9,0x1bc91d841d85007f,0x17e01bc817f917e1,0x90ac00ac117f8,0x188018811884005f,0xa4a0a520a4b0a53,0x7f00090a480a50,0x1a491a4b1a4c1a4d,0xa5a0a5b1a481a4a,0xa58]),
(#[0x1656df0cd123b09807,0x18f1390cd123b09807,0xc9190d123b09807,0x15792790d123b09807],4,[0x17351734007f000c,0x188917331731188c,0xa73188817321730,0x7f00090a700a72,0x1a5318641a541a55,0x1a501a5218611a51,0xb19007f00241860,0xa0b0b1d0b180b1c,0x16cc09c30a0a09c2,0xb1a18ac09e000c8,0x16c909c00a0d0b1b,0x9e209c50a0800ca,0xa0c00cb16c818a9,0x9e309c40a0909c1,0xa280a2b0a2a18a8,0x60a2c0a290a2d,0x38a189c0388005f,0x1898038b1899]),
(#[0x16574590d123b09807,0x18f19f90d123b09807,0x1657ac14d123b09807,0x18f20614d123b09807],4,[0x18b419d4005f0006,0x18b019d018b119d1,0x173c1a5d007f000c,0x17391a5b173d1a5c,0x17381a5a173b1a59,0x6f000a173a1a58,0x18f120c818f420ca,0x17421a6017401a62,0x7f000e09d01940,0x18fc1a741a7d20d2,0x18f91a711a7b20d0,0x174a1a6817481a6a,0x9e81938]),
(#[0xe2ba0d123b09807,0x157ac1a0d123b09807,0x1658dfa0d123b09807,0x18f339a0d123b09807],4,[0xb240b21007f0030,0x17940a130b250b20,0x17950a1209ca0129,0x9f8039009cb0128,0xb230b22191409ec,0x9c8012c17910a15,0x9cd012a17930a10,0x191109e909fa0392,0x9c9012d17900a14,0x9cc012b17920a11,0x191009e809fb0393,0xa350a300a330a32,0x7f000c0a340a31,0x192403901a841a85,0x192103921a811a83,0x192003931a801a82,0x17551754007f000a,0x19d91753175119dc,0x9d019d817521750,0x1a8c1a8d007f000c,0x1a891a8b19ac191c,0x1a881a8a19a91919,0x19a81918]),
(#[0x166a17ccd123b09807,0x16d09bccd123b09807,0x16591894d123b09807,0x18f37294d123b09807],4,[0x20da20db005f0008,0x193119441a941a95,0x5f000a09d81930,0x194c1a9c1aa520e2,0x19491a991aa320e0,0x5f000409e81938,0x9d019581959192c,0x1ac41ac5007f000a,0x19611ab11abb1954,0x9f819601ab01aba]),
(#[0x165901f2c923b09807,0x18f35bf2c923b09807,0x16590299d923b09807,0x18f35c99d923b09807],4,[0x20e81c5c005f0007,0x19f81a911a611bd1,0x1c7c007f000c0a08,0x1bd920f01c641c74,0x1bb21a691ac11759,0x70a101a001ac8,0x1b191b011ce4005f,0xa280acb0b081ae8,0x1cec1cfc007b000a,0x1be01b211b311be9,0xa300ad30b101af0]),
(#[0x165903d13123b09807,0x18f35dd13123b09807,0x1652d139b5e0f2d807,0x18ed2b39b5e0f2d807],4,[0x1b491d3c005f0008,0xadb1b601b481b61,0x7b00080a380ada,0x1bf81b691bf91d44,0xa400ae20ae31b68,0x209a33c8006f0006,0x16701e89201a202a,0x20a233d0007f0007,0x1e091e2920242032,0xd3a]),
(#[0x16590085b5e0f2d807,0x18f35a85b5e0f2d807,0x165901cc3de0f2d807,0x18f35bcc3de0f2d807],4,[0x206a33d8007f0006,0x72804e11e111e91,0x208233e0007c0004,0x7f00071e191e31,0x204a203c20aa33e8,0x507300d8a1678,0x204420b233f0007b,0xd922054]),
(#[0x165901ccd0b0f2d807,0x18f35bccd0b0f2d807,0x165901ccd123b2d807,0x18f35bccd123b2d807],4,[0x20ba33e9007f0008,0x1e99207c205c208c,0x7b000807381e39,0x2064209420c233f1,0x4d11e411e512074,0x20ea33f8006f0007,0x18f21eb120da20cc,0x3400007f000a0b18,0x1ed120e420d420f2,0x18fa1aca1eb91ec9,0xb20]),
(#[0x1652d139b5e0fbd807,0x18ed2b39b5e0fbd807,0x16590085b5e0fbd807,0x18f35a85b5e0fbd807],4,[0x210a217a007f0007,0x20f82108217820fa,0x2182007f00061688,0x2110218021042112,0x214a007f00062101,0x6a0212821192188,0x2162007c00050740,0x68a213121212190]),
(#[0x165901ccd0b0fbd807,0x18f35bccd0b0fbd807,0x165901ccd123bbd807,0x18f35bccd123bbd807],4,[0x216c219a007f0009,0x21692198215c213c,0xa074821592139,0x2144217421a2007b,0x2141217121a02154,0x8069006922151,0x21ba21ac21ca007e,0x18d821b821a921c8,0x21d2007f00080b40,0x21b121d021c421b4,0xb4818e021c1]),
(#[0x18f3efe0d123be1807,0x18f3efe0d123c4d807,0x18f3efe0d123d25807,0x18f3efe0d123d6d807],4,[0x21da21e2007e0009,0x1ad21c8821d821e0,0x619e018c01ad0,0x21f021ea21f2007e,0x8199818c021e8,0x223021fa2232007e,0xba20578189021f8,0x223a007e00080ba0,0x1888220022382202,0xbc00bc20580]),
(#[0x18f3f4005923d6d807,0x18f3efe0d123e45807,0x18f3f4005923e45807,0x18f3f4013335c45807],4,[0x22182240007d0006,0x7500bd00bd80588,0x224a2a62007e0007,0xc10187a22092b68,0x2c50007d00050bf8,0x7580c180c202211,0x225c2a6a007f0009,0x222122292e202254,0x7600c280c30]),
(#[0x18f3efe0d123e8d807,0x1652d139b62ecb1807,0x16590085b62ecb1807,0x165901ccd0fecb1807],4,[0x22622a72007e0007,0xc42185022602a70,0x2a7a006f00060c40,0x153a02e22a7802e0,0x2a8a006f00091538,0x226902f22a8002e8,0x7680d70157015e8,0x227c2a8c006f0008,0x1650165222792a89,0x7701638])],
[(#[0x18f3efe0d10fab1807,0x18f3f400590fab1807,0x18f3f40059208b1807,0x1652d13a0c63eb1807],4,[0x22ea2aba007e0007,0xc78169022c82aa8,0x2ab0007e00050c60,0x7780c80127022e0,0x23102ac0007b0005,0x307800ca01228,0x17182ac82aca004f]),
(#[0x165900860c63eb1807,0x18f3efe0c1f3eb1807,0x18f3f40049f3eb1807,0x18f3efe0c703eb1807],4,[0x23582ad0004f0005,0x807880d601720,0x2ad823722b0a007e,0xe2a173022d122b8,0x2ae0007d00070cc8,0x1038112822d922c0,0x7f000707900fe2,0x22f12ae823e22b12,0xcd80e3a1760]),
(#[0x18f3f4005413eb1807,0x18ed2b956923eb1807,0x18f35ae16923eb1807,0x18ed2c2d4923eb1807],4,[0x23092af0007b0005,0x8079810401140,0x14823a22554007f,0xee01a2a23292339,0x2772007f00070d58,0x1bb8233123410150,0x7e00070d400ed8,0x23602af823b22b1a,0xe580d4a1808]),
(#[0x18f35b794923eb1807,0x1655728cd123eb1807,0x1656df0cd123eb1807,0x18f19f90d123eb1807],4,[0x23692b00007d0005,0x90d080fc81198,0x2b2023ba2b22005f,0x11b811ba181823b8,0x7f00080d680d6a,0x2b3023c202f82b32,0xd780d7a23c002fa,0x3002b3a007e000a,0x23c803022b3823ca,0xe100e12184818c8]),
(#[0x1657ac14d123eb1807,0x18f20614d123eb1807,0x1658dfa0d123eb1807,0x189e81e0d123eb1807],4,[0x3082b42006f000a,0x30a2b4000d0254a,0x11a8196800d22548,0x15823d2007e0006,0xe180e1a015a23d0,0x3102b4a007f0006,0x11b019b803122b48,0x237a2b52006f0007,0xe42183823782b50,0xe40]),
(#[0x18af97e0d123eb1807,0x190505e0d123eb1807,0x19161be0d123eb1807,0x18f3fb44d123eb1807],4,[0x2b623408006f0008,0x184023802b5823da,0x7e00070e480e52,0x23e82b7023ea2b72,0x70e600e621850,0x2b7823f22b7a005f,0xe680e6a187023f0,0x255c3410007e0008,0x23f82b8023822402,0xe721858]),
(#[0x18f43f9cd123eb1807,0x18f483f4d123eb1807,0x18f3f006c923eb1807,0x18f35c2f8923eb1807],4,[0x240a2564007e0007,0x238824082561238a,0x2b92007e00091860,0x24102b880160241a,0xe780fe811c21868,0x253a2c9a007e000a,0x22c8256922092b98,0xe700e8a19e82400,0x168295a007f0008,0xe9223d103ba0398,0x200d00]),
(#[0x18f3f0438923eb1807,0x109e7f8923eb1807,0x18f3f0711923eb1807,0x18f3f0add923eb1807],4,[0x2ba02962007f000b,0xb98237122d02201,0x5f80f5205901a48,0x1e08007f00290b2a,0x296a0c0214281e2a,0xc6a01d1233a10b0,0xcd0013025520e80,0xbe0143a25620d28,0xc4801e4232810c2,0xd10014a23a90d38,0x16e810f824090d20,0xba81a3017980ec2,0x11580eca1a500c38,0xcf80cb00eea0d58,0x2ba82592007e0006,0xf721c001c902428,0x25c22ca2007e0008,0x13701ad81c982bb8,0xf8a11b8]),
(#[0x18f3f0ea9923eb1807,0x18f35cde3123eb1807,0x18f3f13e2123eb1807,0x18f3f17ae123eb1807],4,[0x2bc02602007e0007,0xfba11c813781c08,0x2bc8007d0005065a,0xcf0106011d82430,0x2bd02cb2007d0007,0xfe813801b081c10,0x2bd8007d00040e78,0xff013881ca0]),
(#[0x1659038cd923eb1807,0x18f3f1e53123eb1807,0x1659047fd923eb1807,0x18f35ec43123eb1807],4,[0x24392be0005d0005,0x807a00ff81390,0x24412bf02cba007e,0x12081b501c181ca8,0x2cc2007f00071000,0x11f01b5024492c00,0x7d000607a81008,0x12101b5824512c08,0x7d81020]),
(#[0x165905088923eb1807,0x18f35f088923eb1807,0xee51c8923eb1807,0x18f3f31c8923eb1807],4,[0x26aa03a0006f000a,0x1b48247003ca2c10,0x7b00d800faa1b60,0x26b203a8007b000a,0x1b68247803d22579,0x280da00fb20fa2,0x1e3a1e10007f002d,0x268a03a00290227a,0x14422c1826c20db0,0x10ca0be802a22268,0x3ca00da23590c50,0xdb824580d880de8,0xf6016f011002488,0xd700df80bb017a0,0xe0011600f781b38,0xcb8059812880d60,0xd80060010100f92,0xb050805000e20,0x22d822192c20007d,0x10180c8805a024e0,0xe300fd20ce00608]),
(#[0x10a1588923eb1807,0x18f3f3d2c923eb1807,0x165905d59123eb1807,0x189e86005923eb1807],4,[0x1e421e18007f0028,0x138265201d9234a,0x27120dd8269203a8,0x233010d20bf0144a,0xdf003d20c5801f4,0x24d80dd024600d90,0x17a80f6816f81108,0x11680f801b400bb8,0xe080cc012180c90,0xfda0ce80f9a0d40,0x7e000a00280d98,0x257122112c283418,0x1220249124d122e0,0x7f000705311028,0x1b7024812c302732,0x707b8103011f8,0x24892c38273a006f,0x50807c0104824f8]),
(#[0x18af9c005923eb1807,0x18e2de005923eb1807,0x19050a005923eb1807,0x191620005923eb1807],4,[0x2c403420007f0007,0x1050120025002491,0x3428007c000707c8,0x105824992c482742,0x7e000504b807d0,0x1068126824a92c58,0x2c60005f000507e0,0x7e81070122824b1]),
(#[0x18f3ff645923eb1807,0x18f438585923eb1807,0x18f443bc5923eb1807,0x18f488145923eb1807],4,[0x27423430007c0005,0x6123024b92c68,0x24d125813438007e,0x6053112382500,0x24d925892752007c,0x80fc212402508,0x2c700170277a007e,0xfba1248139824c1,0x65a]),
(#[0x18f4cc6c5923eb1807,0x18f3f4265123eb1807,0x18f3f453e123eb1807,0x18f4cccf1123eb1807],4,[0x1782cca007e000a,0x1b9024c903da03b0,0x300e100fca12f0,0x24a12c78007f0005,0x5095a107a1250,0x125824e12c80007d,0x7e000c0b381080,0x25202c8827822cd2,0x1b981b780ba02518,0x610108805a81318]),
(#[0x18f56c471123eb1807,0x10a32f5923eb1807,0x18f3f40095e3eb1807,0x10a23c95e3eb1807],4,[0x25112c90007d0006,0x7d8109812601b88,0x1e4a1e20007f0030,0x298228214302cda,0xe880c7a10b80c12,0xe500cd80140265a,0x2aa22701452276a,0xe700c6010da0bf8,0xe480e3801622530,0xf70170011102529,0xc401b800ba017b0,0x1ba80d781ba00e60,0x5a8132011700f88,0x10920e780d680e68,0x7e00070d480610,0xb30134805b02970,0x2907f00f580ea0,0x23521e521e30007f,0x3c0015027a201e9,0x145a28420f3027ea,0x234010e229780c08,0xf4003e20c7001fc,0x25880f2825780f10,0xbc81bc017081118,0x13400ef01bf80ef8,0xf480e9813500c98,0xfc20ea80fa20ed0,0x380f18])],
[(#[0x18f3f400af33eb1807,0x18f3f400d2a3eb1807,0x18f3f400f613eb1807,0x18f3f4010f63eb1807],4,[0x25a82ce2007e0006,0x7f813581c181cb0,0x25d82ca8007d0006,0x800139013881cb8,0x26182cea007e0007,0x66013b813b01c30,0x2cf2007a00060808,0x68813d028c228b2,0x810]),
(#[0x18f4887aaa83eb1807,0x10a3056283eb1807,0x18f3efe0d134cb1807,0x18f3f40132e4cb1807],4,[0x2cf8290a007e0008,0x13f005b8140028f8,0x7e002d08181098,0x2b022921e621e58,0x170292a28f203e8,0x14622d00293a1058,0x10ea0c1802ba2288,0x1028107a03f20c80,0x11202920105028e8,0x10681c4010001710,0x140813e80ff01008,0xff810700ca005b8,0x6621098102013f8,0x104000401030066a,0x3440007f0009068a,0x2d08255c256c2d12,0x10b810d81c482541,0x2d1a3448007b0007,0x10e8120225842574,0x820]),
(#[0x165901ccd15d4b1807,0x18f3efe0d16e2b1807,0x18f3f400596e2b1807,0x18f3f401332f0b1807],4,[0x29822d22004f0009,0x254929802d20254c,0x9082810f01c80,0x2d28259c2d2a007f,0x5d81c901c922599,0x7d000911101112,0x1cb025a12d302d3a,0x112011f005e01ca8,0x2d92007f00090830,0x23012d502644280c,0x838113012ba22f9]),
(#[0x18f3f40133326b1807,0x18f35bcd0e45cb1807,0x18f3efe14b05cb1807,0x18f3f400d305cb1807],4,[0x279c2d9a0079000a,0x231923212d58264c,0x8401138114812c2,0x26542774007b0007,0x13381d7a23492351,0x2da2007d000a117a,0x25c925b12d6027ac,0x11c213801cd01d8a,0x29fa007e00081170,0x1dc825d125b92d68,0x84813981378]),
(#[0x18f3efe16e75cb1807,0x18f3f400f675cb1807,0x18f35bcd7385cb1807,0x18f3f4010fc5cb1807],4,[0x27bc2daa007f000a,0x1d00260925e12d70,0x1190067011d213a8,0x2a022ec2007f000a,0x1d18261125f92d78,0x850067813c013a0,0x27c42db2007f0009,0x262126292d80266c,0xb115212e011e2,0x29c22a0a2eca007b,0x263926312d8829d2,0x858069013c813d8]),
(#[0x1659038db335cb1807,0x18f3f1e60b35cb1807,0x16590480b335cb1807,0x18f35ec50b35cb1807],4,[0x1902dba005f000b,0x266101922db82664,0x10a01198119a1d20,0x2dca007f000b0860,0x27c92dc8267427cc,0x1d281d901d922671,0x7f000a1278127a,0x2dd8267c27d42dda,0x12821d28267927d1,0x7f000a08681280,0x2de0268427dc2de2,0x12921d30268127d9,0x8901290]),
(#[0x165905096335cb1807,0x18f35f096335cb1807,0x18f3f3d3a335cb1807,0x165905d66b35cb1807],4,[0x26ac2dea006f0008,0x11821d3826a92de8,0x7b000808701180,0x26b127e926b427ec,0x11a01188118a1d40,0x2dfa3450007f000d,0x22212df0269c27f4,0x26c92709264127e1,0xa0539129812a2,0x26bc27fc2e02007f,0x1d4826b927f92e00,0x87812a812aa]),
(#[0x189e86013335cb1807,0x18af9c013335cb1807,0x19050a013335cb1807,0x191620013335cb1807],4,[0x26c42e0a006f0009,0x273926c12e08273c,0xa088012c812ca,0x28042e1a3458006f,0x274926c92e1026d4,0x9088812d012da,0x26e428142e2a007f,0x12ea26e128112e28,0x5f000b089812e8,0x2e3026ec281c2e32,0x12f21d7026e92819,0x11b008a012f0]),
(#[0x18f3ff653335cb1807,0x18f443bd3335cb1807,0x18f488153335cb1807,0x18f3f4106335cb1807],4,[0x283c3460007f0009,0x28212e38274c270c,0x7053c12fa26f1,0x275427142844007f,0x4c3275127112841,0x28342e4a007f000b,0x28292e4027040198,0x1300119213e026f9,0x2e5a007f00090672,0x28512e5026dc285c,0x960130813122719]),
(#[0x18f45ae7eb35cb1807,0x18f56c47eb35cb1807,0x18f3f4014c85cb1807,0x18f3f4019365cb1807],4,[0x28642e62007f000b,0x276128612e602764,0x131a1d681d581d50,0x2e6a007f000a1318,0x28692e68275c286c,0x1328132a1d602759,0x2eba007f000b0890,0x22292e70294c2954,0x1332283927e12859,0x7f000908a812f8,0x28792e78298c2994,0x13621d901dd02871,0x8b0]),
(#[0x18f3f4021c15cb1807,0x18f3f4024495cb1807,0xee6025de5cb1807,0x18f3f4025de5cb1807],4,[0x29ac2ed2007d000a,0x13aa1dd828812e88,0x8b811e8130013e0,0x2e9029b4007d0008,0x13e813b21db02891,0x5b002f08c011f8,0x2c022aa1e7a1e68,0x29bc03f80180299a,0x14722e9829cc1230,0x12700c2002d22298,0x28a11250040a1200,0x28b9123828991220,0x11f012681cc01358,0x136a11401db81208,0x13f0124813ba11c8,0x10a811f811d80618,0x1260121006a012b0,0x608d808d008c8,0x13f828a92ea00079,0x8e013d21140]),
(#[0x18f45aeaaae5cb1807,0x18f4ccd2aae5cb1807,0x10a332f2e5cb1807,0x18f3efe0d123f65807],4,[0x2ea829ea007d0007,0x8e81400291928d1,0x2eda007f000b06a0,0x28d92eb029e42a12,0x620141029012931,0x7f003608f01328,0x14682ee21e821e70,0x13300c3202c822b2,0x4001130018829a2,0x12d829dc12a01308,0x2da22a0147a29f4,0x28e1131004120c28,0x294112f828c91298,0x291112d012b8019a,0x1dc012781cc81360,0x13c211d0128012e8,0x11e00620141a1300,0x1328129013da1148,0x4812a806800678,0x7e000b069012c0,0x2b9a2aaa2d123468,0x2a182ee82b5a2b12,0x143014501842]),
(#[0x18f3f40132d3f65807,0x18f3f4013335d65807,0x165901ccd1241ed807,0xee1e0d1241ed807],4,[0x2d1a3470007e0009,0x2c422c2a2c7a2ab2,0xc08f814601470,0x2d922e723478007f,0x2ef02e122df22e5a,0x146814782a212a29,0x2d24006f000b0900,0x2d212b44041800e8,0x14902b41041a00ea,0x7f002c15001498,0x2a9416701e8a1e88,0x14ca161814b202e0,0xe02acc14f01522,0x2a9116722b541510,0x14c8161a14b002e2,0x14f2152000e22ac9,0x148017182b511512,0x14e2154014e01542,0x162a15481628154a,0x155a155805c01640,0x62a15c8062815ca]),
(#[0x18f3efe0d1241ed807,0xee60059241ed807,0x18f3f40059241ed807,0x18f3f40133360a1807],4,[0x2adc223c007f000a,0x2ad922392b0c2ba4,0x164814c02b092ba1,0x1e9a1e90007f002d,0x2dec042002e82aa4,0x2a99167a2e0c15a0,0x14d0162214b802f2,0x15b8042a00f22ad1,0x15a82c1115902c19,0x15f0148817202c39,0x156815c014a014e8,0x1560163015f81b48,0x155005c816601658,0x1578063016101602,0x80910090815d0,0x2c812ae12241007d,0x14f814d816682c21,0x2f32007e0006160a,0x16982f082f102f2a,0x16b0]),
(#[0x165901ccd15d979807,0x18f3efe0d16e779807,0x18f3f400596e779807,0x18f3f401332bf79807],4,[0x2f582f5a004f0004,0x7e000816c81820,0x1c981c9a2f602f62,0x17001702181816d0,0x1cb82f78007e0005,0x7091817101ca0,0x2ef82fda2fe2007e,0x175017382f012f19]),
(#[0x18f3f401332f579807,0x18f35bcd0e46179807,0x18f3efe12796179807,0x18f3f400af96179807],4,[0x2fd4322a007f0006,0x178017682f212f39,0x318232d4007f000c,0x2f492f512ffc01c8,0x1b3017ea1be82f41,0x7e0006179017c2,0x1d8a2f69300a3192,0x7e000617b01c10,0x1cc01dc82f71337a,0x9201c08])],
[(#[0x18f3efe16e76179807,0x18f3f400f676179807,0x18f35bcd7386179807,0x18f3f17bbb36179807],4,[0x2f9131a2007e0007,0x17b81c281d082fb0,0x3382007e00061800,0x1c201d102fb92fa9,0x31aa007e00060928,0x17b82fc12fc83012,0x31b2007e00051810,0x18281d981d9a31b0]),
(#[0x1659038db336179807,0x18f3f1eda336179807,0x16590480b336179807,0xee494b336179807],4,[0x301c31ba005f0008,0x1da01da2301931b8,0x7e000918301828,0x303831c0303a31c2,0x1b781b7a1d501d58,0x430007f00091680,0x1d70304104323044,0x184814201b901b92,0x1ea21ea0007f002e,0x2fea19ea16921c48,0x187802f8176001a0,0x304a1858302c1842,0x2fe819e816901c4a,0x187a02fa176201a2,0x3048185a30291840,0x1cd21ad81cd01ada,0x5d01d6818181870,0x18681ba21b0a1b08,0x1ba0180a06381b9a,0x1808063a1b98186a]),
(#[0x18f3f294b336179807,0x18f35ec50b36179807,0x18f3f2d90b36179807,0x10a1150b36179807],4,[0x303431ca007f0008,0x3051303131c83054,0x7e00081ba81baa,0x31d0305c043831d2,0x5018a03059043a,0x312a31da007e0008,0x3068312831d8306a,0x7f00260b400b88,0x169a1c501eaa1ea8,0x1a82ff219f231e2,0x18ba306219001768,0x31e016981c523074,0x176a01aa2ff019f0,0x307118b830601902,0x1cda1ae01cd81ae2,0x1b121b10183018d0,0x17b8197a17ba1978,0xb900b80]),
(#[0x165905096336179807,0x18f35f096336179807,0xee51d6336179807,0x18f3f31d6336179807],4,[0x30b20440006f0008,0x17f017f230b00442,0x7f000e09301898,0x30ba044831ea32e4,0x30b8044a31e832e1,0x17f817e017fa17e2,0x7f002800581920,0x16a21c581eb21eb0,0xf82f5c177019fa,0x307a18f219580440,0x16a01c5a30ca1930,0x177219f800fa2f59,0x307818f0195a0442,0x1ce01aea30c81932,0x182019701ce21ae8,0x17d217401b1a1b18,0x510189817d01742,0x31f22f02007f000a,0x31f02f0031322fdc,0xb7018c031302fd9]),
(#[0x10a1596336179807,0x18f3f3d3a336179807,0x165905d66b36179807,0xee5ea6b36179807],4,[0x1eba1eb8007f0032,0x16aa02012f421c60,0x1b02ffa1a0231fa,0x18fa196004481778,0x1c62311a194a3082,0x31f816a802042f40,0x177a01b22ff81a00,0x308018f81962044a,0x1ce81af231181948,0x1b221b201cea1af0,0x17da17c219801748,0x17d817c01982174a,0xb78005819181908,0x320a3480007e000b,0x32002f0832d93094,0x18c030d131112fd1,0x3212007f00081990,0x452321030c40450,0x28093818a030c1,0x1c681ec21ec0007f,0x1b830021a0a16b2,0x199219c804501780,0x1c6a314a19a030a4,0x1ba30001a0816b0,0x199019ca04521782,0x1afa314819a230a1,0x19c01cf21af81cf0,0x19b01b2a1b281828,0x18a0181019b21812,0x6b8]),
(#[0x18f3f3ea6b36179807,0x189e86013336179807,0x18af9c013336179807,0x19050a013336179807],4,[0x30ac321a007f0008,0x315130a932183154,0x6f00060b4818c0,0x315830c9315a30cc,0x6f0007198818b0,0x30d130dc32223488,0x7199018b83160,0x323030ec3232007e,0x19b818c81d2030e9]),
(#[0x191620013336179807,0x18f3ff653336179807,0x18f443bd3336179807,0x18f488153336179807],4,[0x30f4323a005f0006,0x19c018d030f13238,0x32ec3490007e0009,0x324031623114324a,0xa19a018e830f9,0x311c325232f4005f,0x3119325032f1316a,0x919a819183168,0x3258310c3262007e,0x18021c381daa3101,0x19b01978]),
(#[0x18f3f4106336179807,0x18f3f454bb36179807,0x18f3f4014c86179807,0x18f3f4017506179807],4,[0x30e4327a007e0006,0x19c818c031213270,0x31343282007f0006,0x19d818c031313280,0x32ba32c2007e0009,0x320032782f1032f9,0x71a0819f03248,0x2fe12f1833ba007d,0xb501a5831f13281]),
(#[0x10a23d7506179807,0x18f3f401bbe6179807,0x18f3f4021c16179807,0x18f3f4028b76179807],4,[0x1ed21ec8007f0032,0x2092f521c7033c2,0x1c032d21bb016c2,0x1a781ab004581788,0x1c7a32f21aa032e2,0x1ac816b802142f48,0x4621a2001ca3189,0x31e91a7031f91ab8,0x1cf81be232511a98,0x1bf21b301d801a40,0x1bca1a381a101758,0x17e017c81ac01a18,0xb5800601a881a80,0x3312331a007e0008,0x1da01d981de03290,0x7d00071af81ae0,0x1c2a1de832893352,0x91b281b101c38,0x32a932a13372007d,0x1c401c321db81db0,0x1b701b58]),
(#[0x18f3f401333622d807,0x18f3f401336fb8d807,0x18f3f401338758d807,0x18f3f402452778d807],4,[0x32fc3498007f0008,0x32b132c932ec32dc,0x7b00091c681c50,0x2f89332c3334338c,0x1cc81d021dd82f81,0x33a4007d000a0940,0x330933213301334c,0x1cd81daa1d0a1de8,0x339c007f00071cf0,0x1d12334133993344,0x9481d10]),
(#[0x18f3f4028c0778d807,0x18f3efe0d123eb1987,0x18f3f4005923eb1987,0x18f3f40132d3eb1987],4,[0x336433b4007f000c,0x3369336133b1336c,0x1dc01d181dc21d1a,0x7e00081d481d30,0x340a341034403468,0x1e201e481ea02ee8,0x34283430007c0005,0x91df01e581e68,0x341a34483470007e,0x1e7804d83422343a,0x1df81e60]),
(#[0x18f3f4013335cb1987,0x18f3f4013336179987,0x18f3efe0d12408b207,0x18f3f400592408b207],4,[0x34523478007f0009,0x26992ef0345a3460,0x71e001e701e80,0x349034823498007e,0x1ec01ea83091348a,0x3383590007e000a,0x2b702ba82d2834a2,0x2270228024282b30,0x3403598007d000a,0x2c002c582bf02d30,0x1f58228822982441]),
(#[0x18f3f40132d408b207,0x18f3f4013335e8b207,0x18f3f007a33617f207,0x18f3f31d633617f207],4,[0x34ac359a007b0009,0x2cc02cb82ce02d38,0xd1f60229022a8,0x34bc034835a0007f,0x2e282dc82e7834b4,0x22b0267128792dd8,0x7e00091f6822a0,0x3008319034c435c0,0x2418265827a92fe8,0x35c8007d000a2360,0x304030e831380350,0x24c824f0266026e8,0x2368]),
(#[0x18f438bbeb3617f207,0x18f4441feb3617f207,0x18f3f4014c8617f207,0x10a2a0048617f207],4,[0x34f235d0007e0009,0x27613048302034e8,0x820f825182520,0x34e234fb35d8007e,0x2528276930503030,0x358007e000a2100,0x3230317004683560,0x1f7023c823982819,0x2a18007f002f0068,0x25412248031834a0,0x34c12538356822e8,0x34f023f822f10218,0x2f60259934f823d8,0x319824282f692590,0x31c021f823902209,0x31c823c023e82260,0x22c827b125c925c0,0x23b823f01ed82861,0x23b01ee127802410,0x23601f4825182420,0x21102108]),
(#[0x18f3f4035b0617f207,0x10a2a2130617f207,0x18f438beaae617f207,0x18f44422aae617f207],4,[0x35180470007d000b,0x289028e932a832a0,0x24801f7824502898,0x34a8007d002d0070,0x470022134c80320,0x2498352024b83508,0x25a02f7025a93538,0x244024e822102f79,0x25d0244824a83298,0x1ee828f924c025d9,0x22e128b123082431,0x23111ef128d02888,0x28a8243828a024b0,0x548054025102450,0x2120211800702468,0x29193550007d0006,0x212805491f8028b9,0x29213548007c0005,0x21301f8828c1]),
(#[0x18f3f4014d1737f207,0x18f3f401759737f207,0x18f3f4035b9737f207,0x10a2a2139737f207],4,[0x34cc35e0007f0008,0x2600299829f83378,0x7f000b1f902778,0x338834d534dd35e8,0x2830260829a13330,0xe1f9825e02628,0x478357435f0007f,0x29d8336833603512,0x268028c8261025f8,0x36007826b81fa0,0x34b02a2035f8007f,0x34d0294822500328,0x2718047822f80229,0x352a26f035022698,0x2f802988353226d0,0x2720222033282870,0x267826e033582670,0x29e026f829a82880,0x29c1231826681ef8,0x25f025e027282640,0x1f3028d8270028e0,0x2680263826482620,0x26a0055805502758,0x214021380078])],
[(#[0x18f3f403d51737f207,0x18f438beab7737f207,0x18f44422ab7737f207,0x18f577aeab7737f207],4,[0x351c3600007b0009,0x261829b929b13370,0x827301fa828f0,0x355235243608007b,0x1fb0290829c929e8,0x3610007e000a2148,0x29f0354235343584,0x1fb82630291029d1,0x3618007f00092150,0x2930355a352c357c,0x215805581fc02900]),
(#[0x18f58312ab7737f207,0x10a2a2aba317f207,0x18f3f4013336180587,0x10a29feb36180587],4,[0x353c3620007f0007,0x4ca1fc82938354c,0x2a28007f00362160,0x35882258033034b8,0x2300023134d82950,0x357227f028500480,0x35822800357a2820,0x339028782f882990,0x33b027c827882228,0x2a0127b827d02810,0x27c01f002a112828,0x285827902a092320,0x2900284825f825e8,0x2630279826281f51,0x1fd01fe0286827d8,0x2168008027f81fd8,0x488007e000b2170,0x2e302a482a3835cc,0x2b382b002cc82db8,0x7f002d00882b48,0x2a60033835aa2ee8,0x35c22c982ab82d08,0x35d22b802ae80238,0x2aa82d4035dc2b60,0x2b102a3030082bb0,0x30312b282b702a70,0x2da02bb82d602ca0,0x2b202b781f082e60,0x2b882cd82cb02bd0,0x2b902b181f192cd0,0x21782af81f382c88,0x2180]),
(#[0x10a2a2aae6180587,0x10a2a2ab77794587,0x18f3f4014d17796507,0x18f3f4035b97796507],4,[0x34035b2007e002e,0x36020490024035e2,0x36222c48360a2c68,0x2c782a502ab02d48,0x2bf82c5832a12be8,0x2e902bd82d682ca8,0x2c602ac01f102ea8,0x2bc02ea02be02e98,0x2cf82c702d002ce8,0x2cf02af02bc81f21,0x1ff01fe82c902c08,0x2190218800902c30,0x35ba2ef0007f0036,0x35ec2eb82a680348,0x2e5004982d500248,0x2e3835f42df835fc,0x2e8036142e18361c,0x2a582d902a403331,0x2e2833612dc02e58,0x2da82ed02e882dd0,0x2ed82e402ee02ec0,0x2ec82d582db01f29,0x2eb02e482d782d70,0x2d882d982d801f40,0x20001ff82e682de0,0x21a0219800982e00,0x362c3634007e0009,0x2fc832602fb033a1,0xa30002ff02f91,0x364204a0366b007d,0x30582fb82fa83340,0xa030c02008]),
(#[0x10a2a21397796507,0x18f438beab77796507,0x18f44422ab77796507,0x10a2a2ab88596507],4,[0x362832b9007f0028,0x2f2932b02f200251,0x363a3090312004a0,0x365230d8364830f8,0x3351328833113308,0x3348329130113100,0x301830f033382f09,0x2fa02f9031402fd0,0x56030582fc03108,0x21f100a030a83098,0x6e000721b021a8,0x30683660364c3672,0x721b831483088,0x365a3654367b007e,0x21c0315030a83070,0x2f3032c9007f002c,0x258363132c03680,0x3208327004a82f39,0x3220367032403668,0x33a9332133183678,0x3238339931b02f10,0x3258338031a031b8,0x2f993278317831a8,0x31e02fc832682fa9,0x21d8201031d831d0,0x21e800a832183210,0x21d021c8])]
])

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def level8 : Table := (8,[
[(#[0x218582b339b5e0f09807,0x256d09b339b5e0f09807],2,[0xc00994005f0014,0x68400f000400844,0x42084100c20991,0xc30990068100f2,0x68000f300430840,0x7f001401a802a0,0x6806dc006906dd,0x6c06db068c00f8,0x68900fa006a06d9,0x6b06d8006d06da,0x2a8068800fb]),
(#[0x1652d139b5e0f09807,0x256de7d139b5e0f09807],2,[0x5140511007f0041,0x3e0099c05150510,0x2c3024400a805ec,0x61c027302c20272,0x512069c02b00038,0x5e903e209990513,0x27002c5024100aa,0x27502c0003a0619,0x3e30998069902b2,0x618024000ab05e8,0x2c1027102c4003b,0x2d3069802b30274,0x2d0041102d20410,0x2e2045002300414,0x36302e502e002e3,0x36202e402e10158,0x1c015c03600159,0x6e505bc09a4007f,0x9a1062d06e4062c,0x6e1062906e305b9,0x6e205b809a0062b,0x238062a06e00628,0x373046002600458,0x370016103720160,0x164]),
(#[0x18ed2b39b5e0f09807,0x16590085b5e0f09807],2,[0x51c0519007f003e,0x24c03e8051d0518,0x59064c02cb06ed,0x64d02ca06ec027a,0x6c402bc027b0058,0x24903ea051b051a,0x5c064902cd06eb,0x64b02c806e90278,0x6c102b9027d005a,0x2cc06ea024803eb,0x6e80279005d0648,0x27c005b064a02c9,0x41802db06c002b8,0x41c02d8041902da,0x2eb02ea04680268,0x2ec02e902ed02e8,0x5440521007f0041,0xb005fc05450520,0x8e4033008c40100,0x3f209a905330532,0x381025100ba05f1,0x112004a06210280,0x741031907510350,0x3f309a807790338,0x620025000bb05f0,0x11302810380004b,0x740031807500351,0x420039107780339,0x500030004210390,0x3b302f103a103a0,0x3b202f0016803d1,0x3680310016903d0,0x1b801b001a0]),
(#[0x256dee0085b5e0f09807,0x18f35a85b5e0f09807],2,[0x5c109b1007d0016,0x75907d1063107f1,0x63007f005c009b0,0x17003d9075807d0,0x17103d803c30290,0x1c0037803c20291,0x54c0529007f003c,0x61086c054d0528,0x8cc01080060086d,0x53b053a090c0348,0x38907f9025903fa,0x11a028800740651,0x749032107610358,0x25803fb07b10341,0x750650038807f8,0x7600359011b0289,0x7b0034007480320,0x429039804280399,0x3a903a805080308,0x3cb029803bb02f9,0x3ca029903ba02f8,0x80328]),
(#[0x165901ccd123b09807,0x256dee01ccd123b09807],2,[0x5540551007f003e,0x40204e305550550,0x5009c4040304e2,0x4940a7404d00120,0x5520aac04c00a64,0x9c1040004e50553,0x122040504e00052,0xa6104910a7104d2,0x5309c00aa904c2,0x40404e1040104e4,0x4900a7004d30123,0x4f20aa804c30a60,0x43304f504f004f3,0x43204f404f10443,0x470044004300442,0x21001c804800478,0x9dc0afd007f0016,0xa7c0aec09dd0afc,0x9db0af909d90afb,0x9d80afa0a790ae9,0xa780ae809da0af8,0x22004b002180488]),
(#[0x18f35bccd123b09807,0x256dee01ccd123eb1807],2,[0x55c0559007f004a,0x4eb0b05055d0558,0xb04040a007909ec,0x40b007809ed04ea,0x49c0a8404d80128,0x55a0ad404cc0a6c,0x9e904ed0b03055b,0x4e80b010408007c,0x12a040d007a09eb,0xa6904990a8104da,0x4ec0b020ad104c9,0xb000409007d09e8,0x40c007b09ea04e9,0x4980a8004db012b,0x4fa0ad004c80a68,0x43b04fd04f804fb,0x43a04fc04f9044b,0x4a004480438044a,0x228001004b804a8,0xe80c32007e0018,0xb9c013000900bb2,0x920bb000ea0c30,0xa300ab80b990132,0x66207c208a008f8,0x1d00678066007c0,0x180690]),
(#[0x18f3efe0d123eb1807,0x18f3f4005923eb1807],2,[0xb4a0b48007f0045,0xc80b7209780c3a,0xbba0602083005ca,0x63800800b9206d2,0xbac06a20ba206b8,0xca0b70097a0c38,0xbb80600083205c8,0x63a00820b9006d0,0xba906a00ba006ba,0x9f006f209c80848,0xa2805b009f206f0,0x6700a3806a805e0,0x6f8087006fa0a40,0x6b0017809200872,0x7ea071207100668,0x65a018807da06c8,0x18a07d806ca07e8,0x41056805600658,0xb820b5a0b50007e,0x13800880be200d0,0x7880c0a07a00c02,0xb7809820c400c22,0x608083a05d000da,0x7680bc907c80142,0x7800bd007a80bc1,0x80009d008500bd9,0x7900b18072809f8,0x718087808080730,0x610018009600948,0x958072009500798,0x7b8082808120700,0x640070801900820,0x1e807e00738081a,0x20077001e001d8,0x5780570]),
(#[0x18f3f4013335cb1807,0x18f3f4013336179807],2,[0xb620b60007f004d,0xe00b8a09880c4a,0xbec09320c2c05da,0x918014808580098,0x9000bf408d20bfc,0xc480c1408ea0c1c,0x5d800e20b88098a,0x9a0be909300c29,0xbf9091a014a085a,0xc1909020bf108d0,0xb28093a0c1108e8,0xb4008a80b2a0938,0x942094008b008f0,0x9100972088a0882,0x86008920198096a,0x97008880880089a,0x890019a09680912,0x92808b808980862,0x8d801f801f00200,0x40058805800028,0xb200b6a0b68007f,0xc520af20c7a09ba,0xae0015009e000a0,0xac80c5c0a8a0c64,0xb220c740ab20c6a,0xc500af00c7809b8,0xae2015209e200a2,0xaca0c590a880c61,0xb0a0c710ab00c68,0xa180b320b080b30,0xb100a200ac00b38,0xad80a0a0a020b12,0xada0a080a000a12,0xa500a480a580a10,0xa900a9805a00208,0x59005a800300aa0,0x598])]
])

end SignedData

namespace SignedRootScan
open SignedCompile SignedBasis SignedStock

def roots : List (List W) :=
  (sortedStock canonicalInputs).sublists.filter (fun ws => decide (ws.length ≤ 9) && cuts ws && decide ws.Nodup)

end SignedRootScan

namespace SignedFinish
open WheelSearch SignedBasis SignedStock SignedCompile
  SignedCertificate SignedData

abbrev sc0 (i : Nat) : Prop := checkGroup vocabulary emptyTable level2 1 i = true

set_option maxRecDepth 85000 in
set_option maxHeartbeats 0 in
theorem c2_0 : sc0 0 := by decide +kernel
set_option maxRecDepth 85000 in
set_option maxHeartbeats 0 in
theorem sound2 : ∀ i ws, lookup vocabulary level2 i = some ws → Refutes 2 ws := by
  apply groupsSound vocabulary emptyTable level2 1 (emptySound vocabulary 1)
  intro j
  fin_cases j
  · exact c2_0

abbrev sc1 (i : Nat) : Prop := checkGroup vocabulary level2 level3 2 i = true

set_option maxRecDepth 85000 in
set_option maxHeartbeats 0 in
theorem c3_0 : sc1 0 := by decide +kernel
set_option maxRecDepth 85000 in
set_option maxHeartbeats 0 in
theorem c3_1 : sc1 1 := by decide +kernel
set_option maxRecDepth 85000 in
set_option maxHeartbeats 0 in
theorem sound3 : ∀ i ws, lookup vocabulary level3 i = some ws → Refutes 3 ws := by
  apply groupsSound vocabulary level2 level3 2 (sound2)
  intro j
  fin_cases j
  · exact c3_0
  · exact c3_1

abbrev sc2 (i : Nat) : Prop := checkGroup vocabulary level3 level4 3 i = true

set_option maxRecDepth 85000 in
set_option maxHeartbeats 0 in
theorem c4_0 : sc2 0 := by decide +kernel
set_option maxRecDepth 85000 in
set_option maxHeartbeats 0 in
theorem c4_1 : sc2 1 := by decide +kernel
set_option maxRecDepth 85000 in
set_option maxHeartbeats 0 in
theorem c4_2 : sc2 2 := by decide +kernel
set_option maxRecDepth 85000 in
set_option maxHeartbeats 0 in
theorem c4_3 : sc2 3 := by decide +kernel
set_option maxRecDepth 85000 in
set_option maxHeartbeats 0 in
theorem c4_4 : sc2 4 := by decide +kernel
set_option maxRecDepth 85000 in
set_option maxHeartbeats 0 in
theorem c4_5 : sc2 5 := by decide +kernel
set_option maxRecDepth 85000 in
set_option maxHeartbeats 0 in
theorem c4_6 : sc2 6 := by decide +kernel
set_option maxRecDepth 85000 in
set_option maxHeartbeats 0 in
theorem c4_7 : sc2 7 := by decide +kernel
set_option maxRecDepth 85000 in
set_option maxHeartbeats 0 in
theorem c4_8 : sc2 8 := by decide +kernel
set_option maxRecDepth 85000 in
set_option maxHeartbeats 0 in
theorem c4_9 : sc2 9 := by decide +kernel
set_option maxRecDepth 85000 in
set_option maxHeartbeats 0 in
theorem c4_10 : sc2 10 := by decide +kernel
set_option maxRecDepth 85000 in
set_option maxHeartbeats 0 in
theorem c4_11 : sc2 11 := by decide +kernel
set_option maxRecDepth 85000 in
set_option maxHeartbeats 0 in
theorem c4_12 : sc2 12 := by decide +kernel
set_option maxRecDepth 85000 in
set_option maxHeartbeats 0 in
theorem c4_13 : sc2 13 := by decide +kernel
set_option maxRecDepth 85000 in
set_option maxHeartbeats 0 in
theorem c4_14 : sc2 14 := by decide +kernel
set_option maxRecDepth 85000 in
set_option maxHeartbeats 0 in
theorem c4_15 : sc2 15 := by decide +kernel
set_option maxRecDepth 85000 in
set_option maxHeartbeats 0 in
theorem c4_16 : sc2 16 := by decide +kernel
set_option maxRecDepth 85000 in
set_option maxHeartbeats 0 in
theorem c4_17 : sc2 17 := by decide +kernel
set_option maxRecDepth 85000 in
set_option maxHeartbeats 0 in
theorem c4_18 : sc2 18 := by decide +kernel
set_option maxRecDepth 85000 in
set_option maxHeartbeats 0 in
theorem sound4 : ∀ i ws, lookup vocabulary level4 i = some ws → Refutes 4 ws := by
  apply groupsSound vocabulary level3 level4 3 (sound3)
  intro j
  fin_cases j
  · exact c4_0
  · exact c4_1
  · exact c4_2
  · exact c4_3
  · exact c4_4
  · exact c4_5
  · exact c4_6
  · exact c4_7
  · exact c4_8
  · exact c4_9
  · exact c4_10
  · exact c4_11
  · exact c4_12
  · exact c4_13
  · exact c4_14
  · exact c4_15
  · exact c4_16
  · exact c4_17
  · exact c4_18

abbrev sc3 (i : Nat) : Prop := checkGroup vocabulary level4 level5 4 i = true

set_option maxRecDepth 85000 in
set_option maxHeartbeats 0 in
theorem c5_0 : sc3 0 := by decide +kernel
set_option maxRecDepth 85000 in
set_option maxHeartbeats 0 in
theorem c5_1 : sc3 1 := by decide +kernel
set_option maxRecDepth 85000 in
set_option maxHeartbeats 0 in
theorem c5_2 : sc3 2 := by decide +kernel
set_option maxRecDepth 85000 in
set_option maxHeartbeats 0 in
theorem c5_3 : sc3 3 := by decide +kernel
set_option maxRecDepth 85000 in
set_option maxHeartbeats 0 in
theorem c5_4 : sc3 4 := by decide +kernel
set_option maxRecDepth 85000 in
set_option maxHeartbeats 0 in
theorem c5_5 : sc3 5 := by decide +kernel
set_option maxRecDepth 85000 in
set_option maxHeartbeats 0 in
theorem c5_6 : sc3 6 := by decide +kernel
set_option maxRecDepth 85000 in
set_option maxHeartbeats 0 in
theorem c5_7 : sc3 7 := by decide +kernel
set_option maxRecDepth 85000 in
set_option maxHeartbeats 0 in
theorem c5_8 : sc3 8 := by decide +kernel
set_option maxRecDepth 85000 in
set_option maxHeartbeats 0 in
theorem c5_9 : sc3 9 := by decide +kernel
set_option maxRecDepth 85000 in
set_option maxHeartbeats 0 in
theorem c5_10 : sc3 10 := by decide +kernel
set_option maxRecDepth 85000 in
set_option maxHeartbeats 0 in
theorem c5_11 : sc3 11 := by decide +kernel
set_option maxRecDepth 85000 in
set_option maxHeartbeats 0 in
theorem c5_12 : sc3 12 := by decide +kernel
set_option maxRecDepth 85000 in
set_option maxHeartbeats 0 in
theorem c5_13 : sc3 13 := by decide +kernel
set_option maxRecDepth 85000 in
set_option maxHeartbeats 0 in
theorem c5_14 : sc3 14 := by decide +kernel
set_option maxRecDepth 85000 in
set_option maxHeartbeats 0 in
theorem c5_15 : sc3 15 := by decide +kernel
set_option maxRecDepth 85000 in
set_option maxHeartbeats 0 in
theorem c5_16 : sc3 16 := by decide +kernel
set_option maxRecDepth 85000 in
set_option maxHeartbeats 0 in
theorem c5_17 : sc3 17 := by decide +kernel
set_option maxRecDepth 85000 in
set_option maxHeartbeats 0 in
theorem c5_18 : sc3 18 := by decide +kernel
set_option maxRecDepth 85000 in
set_option maxHeartbeats 0 in
theorem c5_19 : sc3 19 := by decide +kernel
set_option maxRecDepth 85000 in
set_option maxHeartbeats 0 in
theorem c5_20 : sc3 20 := by decide +kernel
set_option maxRecDepth 85000 in
set_option maxHeartbeats 0 in
theorem c5_21 : sc3 21 := by decide +kernel
set_option maxRecDepth 85000 in
set_option maxHeartbeats 0 in
theorem c5_22 : sc3 22 := by decide +kernel
set_option maxRecDepth 85000 in
set_option maxHeartbeats 0 in
theorem c5_23 : sc3 23 := by decide +kernel
set_option maxRecDepth 85000 in
set_option maxHeartbeats 0 in
theorem c5_24 : sc3 24 := by decide +kernel
set_option maxRecDepth 85000 in
set_option maxHeartbeats 0 in
theorem c5_25 : sc3 25 := by decide +kernel
set_option maxRecDepth 85000 in
set_option maxHeartbeats 0 in
theorem c5_26 : sc3 26 := by decide +kernel
set_option maxRecDepth 85000 in
set_option maxHeartbeats 0 in
theorem c5_27 : sc3 27 := by decide +kernel
set_option maxRecDepth 85000 in
set_option maxHeartbeats 0 in
theorem c5_28 : sc3 28 := by decide +kernel
set_option maxRecDepth 85000 in
set_option maxHeartbeats 0 in
theorem c5_29 : sc3 29 := by decide +kernel
set_option maxRecDepth 85000 in
set_option maxHeartbeats 0 in
theorem c5_30 : sc3 30 := by decide +kernel
set_option maxRecDepth 85000 in
set_option maxHeartbeats 0 in
theorem c5_31 : sc3 31 := by decide +kernel
set_option maxRecDepth 85000 in
set_option maxHeartbeats 0 in
theorem c5_32 : sc3 32 := by decide +kernel
set_option maxRecDepth 85000 in
set_option maxHeartbeats 0 in
theorem c5_33 : sc3 33 := by decide +kernel
set_option maxRecDepth 85000 in
set_option maxHeartbeats 0 in
theorem c5_34 : sc3 34 := by decide +kernel
set_option maxRecDepth 85000 in
set_option maxHeartbeats 0 in
theorem c5_35 : sc3 35 := by decide +kernel
set_option maxRecDepth 85000 in
set_option maxHeartbeats 0 in
theorem c5_36 : sc3 36 := by decide +kernel
set_option maxRecDepth 85000 in
set_option maxHeartbeats 0 in
theorem c5_37 : sc3 37 := by decide +kernel
set_option maxRecDepth 85000 in
set_option maxHeartbeats 0 in
theorem c5_38 : sc3 38 := by decide +kernel
set_option maxRecDepth 85000 in
set_option maxHeartbeats 0 in
theorem c5_39 : sc3 39 := by decide +kernel
set_option maxRecDepth 85000 in
set_option maxHeartbeats 0 in
theorem c5_40 : sc3 40 := by decide +kernel
set_option maxRecDepth 85000 in
set_option maxHeartbeats 0 in
theorem c5_41 : sc3 41 := by decide +kernel
set_option maxRecDepth 85000 in
set_option maxHeartbeats 0 in
theorem c5_42 : sc3 42 := by decide +kernel
set_option maxRecDepth 85000 in
set_option maxHeartbeats 0 in
theorem c5_43 : sc3 43 := by decide +kernel
set_option maxRecDepth 85000 in
set_option maxHeartbeats 0 in
theorem c5_44 : sc3 44 := by decide +kernel
set_option maxRecDepth 85000 in
set_option maxHeartbeats 0 in
theorem c5_45 : sc3 45 := by decide +kernel
set_option maxRecDepth 85000 in
set_option maxHeartbeats 0 in
theorem c5_46 : sc3 46 := by decide +kernel
set_option maxRecDepth 85000 in
set_option maxHeartbeats 0 in
theorem c5_47 : sc3 47 := by decide +kernel
set_option maxRecDepth 85000 in
set_option maxHeartbeats 0 in
theorem c5_48 : sc3 48 := by decide +kernel
set_option maxRecDepth 85000 in
set_option maxHeartbeats 0 in
theorem c5_49 : sc3 49 := by decide +kernel
set_option maxRecDepth 85000 in
set_option maxHeartbeats 0 in
theorem c5_50 : sc3 50 := by decide +kernel
set_option maxRecDepth 85000 in
set_option maxHeartbeats 0 in
theorem c5_51 : sc3 51 := by decide +kernel
set_option maxRecDepth 85000 in
set_option maxHeartbeats 0 in
theorem c5_52 : sc3 52 := by decide +kernel
set_option maxRecDepth 85000 in
set_option maxHeartbeats 0 in
theorem c5_53 : sc3 53 := by decide +kernel
set_option maxRecDepth 85000 in
set_option maxHeartbeats 0 in
theorem c5_54 : sc3 54 := by decide +kernel
set_option maxRecDepth 85000 in
set_option maxHeartbeats 0 in
theorem c5_55 : sc3 55 := by decide +kernel
set_option maxRecDepth 85000 in
set_option maxHeartbeats 0 in
theorem c5_56 : sc3 56 := by decide +kernel
set_option maxRecDepth 85000 in
set_option maxHeartbeats 0 in
theorem c5_57 : sc3 57 := by decide +kernel
set_option maxRecDepth 85000 in
set_option maxHeartbeats 0 in
theorem c5_58 : sc3 58 := by decide +kernel
set_option maxRecDepth 85000 in
set_option maxHeartbeats 0 in
theorem c5_59 : sc3 59 := by decide +kernel
set_option maxRecDepth 85000 in
set_option maxHeartbeats 0 in
theorem c5_60 : sc3 60 := by decide +kernel
set_option maxRecDepth 85000 in
set_option maxHeartbeats 0 in
theorem c5_61 : sc3 61 := by decide +kernel
set_option maxRecDepth 85000 in
set_option maxHeartbeats 0 in
theorem c5_62 : sc3 62 := by decide +kernel
set_option maxRecDepth 85000 in
set_option maxHeartbeats 0 in
theorem c5_63 : sc3 63 := by decide +kernel
set_option maxRecDepth 85000 in
set_option maxHeartbeats 0 in
theorem c5_64 : sc3 64 := by decide +kernel
set_option maxRecDepth 85000 in
set_option maxHeartbeats 0 in
theorem c5_65 : sc3 65 := by decide +kernel
set_option maxRecDepth 85000 in
set_option maxHeartbeats 0 in
theorem c5_66 : sc3 66 := by decide +kernel
set_option maxRecDepth 85000 in
set_option maxHeartbeats 0 in
theorem c5_67 : sc3 67 := by decide +kernel
set_option maxRecDepth 85000 in
set_option maxHeartbeats 0 in
theorem c5_68 : sc3 68 := by decide +kernel
set_option maxRecDepth 85000 in
set_option maxHeartbeats 0 in
theorem c5_69 : sc3 69 := by decide +kernel
set_option maxRecDepth 85000 in
set_option maxHeartbeats 0 in
theorem c5_70 : sc3 70 := by decide +kernel
set_option maxRecDepth 85000 in
set_option maxHeartbeats 0 in
theorem c5_71 : sc3 71 := by decide +kernel
set_option maxRecDepth 85000 in
set_option maxHeartbeats 0 in
theorem c5_72 : sc3 72 := by decide +kernel
set_option maxRecDepth 85000 in
set_option maxHeartbeats 0 in
theorem c5_73 : sc3 73 := by decide +kernel
set_option maxRecDepth 85000 in
set_option maxHeartbeats 0 in
theorem c5_74 : sc3 74 := by decide +kernel
set_option maxRecDepth 85000 in
set_option maxHeartbeats 0 in
theorem c5_75 : sc3 75 := by decide +kernel
set_option maxRecDepth 85000 in
set_option maxHeartbeats 0 in
theorem c5_76 : sc3 76 := by decide +kernel
set_option maxRecDepth 85000 in
set_option maxHeartbeats 0 in
theorem c5_77 : sc3 77 := by decide +kernel
set_option maxRecDepth 85000 in
set_option maxHeartbeats 0 in
theorem c5_78 : sc3 78 := by decide +kernel
set_option maxRecDepth 85000 in
set_option maxHeartbeats 0 in
theorem c5_79 : sc3 79 := by decide +kernel
set_option maxRecDepth 85000 in
set_option maxHeartbeats 0 in
theorem c5_80 : sc3 80 := by decide +kernel
set_option maxRecDepth 85000 in
set_option maxHeartbeats 0 in
theorem c5_81 : sc3 81 := by decide +kernel
set_option maxRecDepth 85000 in
set_option maxHeartbeats 0 in
theorem c5_82 : sc3 82 := by decide +kernel
set_option maxRecDepth 85000 in
set_option maxHeartbeats 0 in
theorem c5_83 : sc3 83 := by decide +kernel
set_option maxRecDepth 85000 in
set_option maxHeartbeats 0 in
theorem c5_84 : sc3 84 := by decide +kernel
set_option maxRecDepth 85000 in
set_option maxHeartbeats 0 in
theorem c5_85 : sc3 85 := by decide +kernel
set_option maxRecDepth 85000 in
set_option maxHeartbeats 0 in
theorem c5_86 : sc3 86 := by decide +kernel
set_option maxRecDepth 85000 in
set_option maxHeartbeats 0 in
theorem c5_87 : sc3 87 := by decide +kernel
set_option maxRecDepth 85000 in
set_option maxHeartbeats 0 in
theorem c5_88 : sc3 88 := by decide +kernel
set_option maxRecDepth 85000 in
set_option maxHeartbeats 0 in
theorem c5_89 : sc3 89 := by decide +kernel
set_option maxRecDepth 85000 in
set_option maxHeartbeats 0 in
theorem c5_90 : sc3 90 := by decide +kernel
set_option maxRecDepth 85000 in
set_option maxHeartbeats 0 in
theorem c5_91 : sc3 91 := by decide +kernel
set_option maxRecDepth 85000 in
set_option maxHeartbeats 0 in
theorem c5_92 : sc3 92 := by decide +kernel
set_option maxRecDepth 85000 in
set_option maxHeartbeats 0 in
theorem c5_93 : sc3 93 := by decide +kernel
set_option maxRecDepth 85000 in
set_option maxHeartbeats 0 in
theorem c5_94 : sc3 94 := by decide +kernel
set_option maxRecDepth 85000 in
set_option maxHeartbeats 0 in
theorem c5_95 : sc3 95 := by decide +kernel
set_option maxRecDepth 85000 in
set_option maxHeartbeats 0 in
theorem c5_96 : sc3 96 := by decide +kernel
set_option maxRecDepth 85000 in
set_option maxHeartbeats 0 in
theorem c5_97 : sc3 97 := by decide +kernel
set_option maxRecDepth 85000 in
set_option maxHeartbeats 0 in
theorem c5_98 : sc3 98 := by decide +kernel
set_option maxRecDepth 85000 in
set_option maxHeartbeats 0 in
theorem c5_99 : sc3 99 := by decide +kernel
set_option maxRecDepth 85000 in
set_option maxHeartbeats 0 in
theorem c5_100 : sc3 100 := by decide +kernel
set_option maxRecDepth 85000 in
set_option maxHeartbeats 0 in
theorem c5_101 : sc3 101 := by decide +kernel
set_option maxRecDepth 85000 in
set_option maxHeartbeats 0 in
theorem c5_102 : sc3 102 := by decide +kernel
set_option maxRecDepth 85000 in
set_option maxHeartbeats 0 in
theorem c5_103 : sc3 103 := by decide +kernel
set_option maxRecDepth 85000 in
set_option maxHeartbeats 0 in
theorem c5_104 : sc3 104 := by decide +kernel
set_option maxRecDepth 85000 in
set_option maxHeartbeats 0 in
theorem c5_105 : sc3 105 := by decide +kernel
set_option maxRecDepth 85000 in
set_option maxHeartbeats 0 in
theorem c5_106 : sc3 106 := by decide +kernel
set_option maxRecDepth 85000 in
set_option maxHeartbeats 0 in
theorem c5_107 : sc3 107 := by decide +kernel
set_option maxRecDepth 85000 in
set_option maxHeartbeats 0 in
theorem c5_108 : sc3 108 := by decide +kernel
set_option maxRecDepth 85000 in
set_option maxHeartbeats 0 in
theorem c5_109 : sc3 109 := by decide +kernel
set_option maxRecDepth 85000 in
set_option maxHeartbeats 0 in
theorem c5_110 : sc3 110 := by decide +kernel
set_option maxRecDepth 85000 in
set_option maxHeartbeats 0 in
theorem c5_111 : sc3 111 := by decide +kernel
set_option maxRecDepth 85000 in
set_option maxHeartbeats 0 in
theorem c5_112 : sc3 112 := by decide +kernel
set_option maxRecDepth 85000 in
set_option maxHeartbeats 0 in
theorem c5_113 : sc3 113 := by decide +kernel
set_option maxRecDepth 85000 in
set_option maxHeartbeats 0 in
theorem c5_114 : sc3 114 := by decide +kernel
set_option maxRecDepth 85000 in
set_option maxHeartbeats 0 in
theorem c5_115 : sc3 115 := by decide +kernel
set_option maxRecDepth 85000 in
set_option maxHeartbeats 0 in
theorem c5_116 : sc3 116 := by decide +kernel
set_option maxRecDepth 85000 in
set_option maxHeartbeats 0 in
theorem c5_117 : sc3 117 := by decide +kernel
set_option maxRecDepth 85000 in
set_option maxHeartbeats 0 in
theorem c5_118 : sc3 118 := by decide +kernel
set_option maxRecDepth 85000 in
set_option maxHeartbeats 0 in
theorem c5_119 : sc3 119 := by decide +kernel
set_option maxRecDepth 85000 in
set_option maxHeartbeats 0 in
theorem c5_120 : sc3 120 := by decide +kernel
set_option maxRecDepth 85000 in
set_option maxHeartbeats 0 in
theorem c5_121 : sc3 121 := by decide +kernel
set_option maxRecDepth 85000 in
set_option maxHeartbeats 0 in
theorem c5_122 : sc3 122 := by decide +kernel
set_option maxRecDepth 85000 in
set_option maxHeartbeats 0 in
theorem c5_123 : sc3 123 := by decide +kernel
set_option maxRecDepth 85000 in
set_option maxHeartbeats 0 in
theorem c5_124 : sc3 124 := by decide +kernel
set_option maxRecDepth 85000 in
set_option maxHeartbeats 0 in
theorem c5_125 : sc3 125 := by decide +kernel
set_option maxRecDepth 85000 in
set_option maxHeartbeats 0 in
theorem c5_126 : sc3 126 := by decide +kernel
set_option maxRecDepth 85000 in
set_option maxHeartbeats 0 in
theorem c5_127 : sc3 127 := by decide +kernel
set_option maxRecDepth 85000 in
set_option maxHeartbeats 0 in
theorem c5_128 : sc3 128 := by decide +kernel
set_option maxRecDepth 85000 in
set_option maxHeartbeats 0 in
theorem c5_129 : sc3 129 := by decide +kernel
set_option maxRecDepth 85000 in
set_option maxHeartbeats 0 in
theorem c5_130 : sc3 130 := by decide +kernel
set_option maxRecDepth 85000 in
set_option maxHeartbeats 0 in
theorem c5_131 : sc3 131 := by decide +kernel
set_option maxRecDepth 85000 in
set_option maxHeartbeats 0 in
theorem c5_132 : sc3 132 := by decide +kernel
set_option maxRecDepth 85000 in
set_option maxHeartbeats 0 in
theorem c5_133 : sc3 133 := by decide +kernel
set_option maxRecDepth 85000 in
set_option maxHeartbeats 0 in
theorem c5_134 : sc3 134 := by decide +kernel
set_option maxRecDepth 85000 in
set_option maxHeartbeats 0 in
theorem c5_135 : sc3 135 := by decide +kernel
set_option maxRecDepth 85000 in
set_option maxHeartbeats 0 in
theorem c5_136 : sc3 136 := by decide +kernel
set_option maxRecDepth 85000 in
set_option maxHeartbeats 0 in
theorem c5_137 : sc3 137 := by decide +kernel
set_option maxRecDepth 85000 in
set_option maxHeartbeats 0 in
theorem c5_138 : sc3 138 := by decide +kernel
set_option maxRecDepth 85000 in
set_option maxHeartbeats 0 in
theorem c5_139 : sc3 139 := by decide +kernel
set_option maxRecDepth 85000 in
set_option maxHeartbeats 0 in
theorem c5_140 : sc3 140 := by decide +kernel
set_option maxRecDepth 85000 in
set_option maxHeartbeats 0 in
theorem c5_141 : sc3 141 := by decide +kernel
set_option maxRecDepth 85000 in
set_option maxHeartbeats 0 in
theorem c5_142 : sc3 142 := by decide +kernel
set_option maxRecDepth 85000 in
set_option maxHeartbeats 0 in
theorem c5_143 : sc3 143 := by decide +kernel
set_option maxRecDepth 85000 in
set_option maxHeartbeats 0 in
theorem c5_144 : sc3 144 := by decide +kernel
set_option maxRecDepth 85000 in
set_option maxHeartbeats 0 in
theorem c5_145 : sc3 145 := by decide +kernel
set_option maxRecDepth 85000 in
set_option maxHeartbeats 0 in
theorem c5_146 : sc3 146 := by decide +kernel
set_option maxRecDepth 85000 in
set_option maxHeartbeats 0 in
theorem c5_147 : sc3 147 := by decide +kernel
set_option maxRecDepth 85000 in
set_option maxHeartbeats 0 in
theorem sound5 : ∀ i ws, lookup vocabulary level5 i = some ws → Refutes 5 ws := by
  apply groupsSound vocabulary level4 level5 4 (sound4)
  intro j
  fin_cases j
  · exact c5_0
  · exact c5_1
  · exact c5_2
  · exact c5_3
  · exact c5_4
  · exact c5_5
  · exact c5_6
  · exact c5_7
  · exact c5_8
  · exact c5_9
  · exact c5_10
  · exact c5_11
  · exact c5_12
  · exact c5_13
  · exact c5_14
  · exact c5_15
  · exact c5_16
  · exact c5_17
  · exact c5_18
  · exact c5_19
  · exact c5_20
  · exact c5_21
  · exact c5_22
  · exact c5_23
  · exact c5_24
  · exact c5_25
  · exact c5_26
  · exact c5_27
  · exact c5_28
  · exact c5_29
  · exact c5_30
  · exact c5_31
  · exact c5_32
  · exact c5_33
  · exact c5_34
  · exact c5_35
  · exact c5_36
  · exact c5_37
  · exact c5_38
  · exact c5_39
  · exact c5_40
  · exact c5_41
  · exact c5_42
  · exact c5_43
  · exact c5_44
  · exact c5_45
  · exact c5_46
  · exact c5_47
  · exact c5_48
  · exact c5_49
  · exact c5_50
  · exact c5_51
  · exact c5_52
  · exact c5_53
  · exact c5_54
  · exact c5_55
  · exact c5_56
  · exact c5_57
  · exact c5_58
  · exact c5_59
  · exact c5_60
  · exact c5_61
  · exact c5_62
  · exact c5_63
  · exact c5_64
  · exact c5_65
  · exact c5_66
  · exact c5_67
  · exact c5_68
  · exact c5_69
  · exact c5_70
  · exact c5_71
  · exact c5_72
  · exact c5_73
  · exact c5_74
  · exact c5_75
  · exact c5_76
  · exact c5_77
  · exact c5_78
  · exact c5_79
  · exact c5_80
  · exact c5_81
  · exact c5_82
  · exact c5_83
  · exact c5_84
  · exact c5_85
  · exact c5_86
  · exact c5_87
  · exact c5_88
  · exact c5_89
  · exact c5_90
  · exact c5_91
  · exact c5_92
  · exact c5_93
  · exact c5_94
  · exact c5_95
  · exact c5_96
  · exact c5_97
  · exact c5_98
  · exact c5_99
  · exact c5_100
  · exact c5_101
  · exact c5_102
  · exact c5_103
  · exact c5_104
  · exact c5_105
  · exact c5_106
  · exact c5_107
  · exact c5_108
  · exact c5_109
  · exact c5_110
  · exact c5_111
  · exact c5_112
  · exact c5_113
  · exact c5_114
  · exact c5_115
  · exact c5_116
  · exact c5_117
  · exact c5_118
  · exact c5_119
  · exact c5_120
  · exact c5_121
  · exact c5_122
  · exact c5_123
  · exact c5_124
  · exact c5_125
  · exact c5_126
  · exact c5_127
  · exact c5_128
  · exact c5_129
  · exact c5_130
  · exact c5_131
  · exact c5_132
  · exact c5_133
  · exact c5_134
  · exact c5_135
  · exact c5_136
  · exact c5_137
  · exact c5_138
  · exact c5_139
  · exact c5_140
  · exact c5_141
  · exact c5_142
  · exact c5_143
  · exact c5_144
  · exact c5_145
  · exact c5_146
  · exact c5_147

abbrev sc4 (i : Nat) : Prop := checkGroup vocabulary level5 level6 5 i = true

set_option maxRecDepth 85000 in
set_option maxHeartbeats 0 in
theorem c6_0 : sc4 0 := by decide +kernel
set_option maxRecDepth 85000 in
set_option maxHeartbeats 0 in
theorem c6_1 : sc4 1 := by decide +kernel
set_option maxRecDepth 85000 in
set_option maxHeartbeats 0 in
theorem c6_2 : sc4 2 := by decide +kernel
set_option maxRecDepth 85000 in
set_option maxHeartbeats 0 in
theorem c6_3 : sc4 3 := by decide +kernel
set_option maxRecDepth 85000 in
set_option maxHeartbeats 0 in
theorem c6_4 : sc4 4 := by decide +kernel
set_option maxRecDepth 85000 in
set_option maxHeartbeats 0 in
theorem c6_5 : sc4 5 := by decide +kernel
set_option maxRecDepth 85000 in
set_option maxHeartbeats 0 in
theorem c6_6 : sc4 6 := by decide +kernel
set_option maxRecDepth 85000 in
set_option maxHeartbeats 0 in
theorem c6_7 : sc4 7 := by decide +kernel
set_option maxRecDepth 85000 in
set_option maxHeartbeats 0 in
theorem c6_8 : sc4 8 := by decide +kernel
set_option maxRecDepth 85000 in
set_option maxHeartbeats 0 in
theorem c6_9 : sc4 9 := by decide +kernel
set_option maxRecDepth 85000 in
set_option maxHeartbeats 0 in
theorem c6_10 : sc4 10 := by decide +kernel
set_option maxRecDepth 85000 in
set_option maxHeartbeats 0 in
theorem c6_11 : sc4 11 := by decide +kernel
set_option maxRecDepth 85000 in
set_option maxHeartbeats 0 in
theorem c6_12 : sc4 12 := by decide +kernel
set_option maxRecDepth 85000 in
set_option maxHeartbeats 0 in
theorem c6_13 : sc4 13 := by decide +kernel
set_option maxRecDepth 85000 in
set_option maxHeartbeats 0 in
theorem c6_14 : sc4 14 := by decide +kernel
set_option maxRecDepth 85000 in
set_option maxHeartbeats 0 in
theorem c6_15 : sc4 15 := by decide +kernel
set_option maxRecDepth 85000 in
set_option maxHeartbeats 0 in
theorem c6_16 : sc4 16 := by decide +kernel
set_option maxRecDepth 85000 in
set_option maxHeartbeats 0 in
theorem c6_17 : sc4 17 := by decide +kernel
set_option maxRecDepth 85000 in
set_option maxHeartbeats 0 in
theorem c6_18 : sc4 18 := by decide +kernel
set_option maxRecDepth 85000 in
set_option maxHeartbeats 0 in
theorem c6_19 : sc4 19 := by decide +kernel
set_option maxRecDepth 85000 in
set_option maxHeartbeats 0 in
theorem c6_20 : sc4 20 := by decide +kernel
set_option maxRecDepth 85000 in
set_option maxHeartbeats 0 in
theorem c6_21 : sc4 21 := by decide +kernel
set_option maxRecDepth 85000 in
set_option maxHeartbeats 0 in
theorem c6_22 : sc4 22 := by decide +kernel
set_option maxRecDepth 85000 in
set_option maxHeartbeats 0 in
theorem c6_23 : sc4 23 := by decide +kernel
set_option maxRecDepth 85000 in
set_option maxHeartbeats 0 in
theorem c6_24 : sc4 24 := by decide +kernel
set_option maxRecDepth 85000 in
set_option maxHeartbeats 0 in
theorem c6_25 : sc4 25 := by decide +kernel
set_option maxRecDepth 85000 in
set_option maxHeartbeats 0 in
theorem c6_26 : sc4 26 := by decide +kernel
set_option maxRecDepth 85000 in
set_option maxHeartbeats 0 in
theorem c6_27 : sc4 27 := by decide +kernel
set_option maxRecDepth 85000 in
set_option maxHeartbeats 0 in
theorem c6_28 : sc4 28 := by decide +kernel
set_option maxRecDepth 85000 in
set_option maxHeartbeats 0 in
theorem c6_29 : sc4 29 := by decide +kernel
set_option maxRecDepth 85000 in
set_option maxHeartbeats 0 in
theorem c6_30 : sc4 30 := by decide +kernel
set_option maxRecDepth 85000 in
set_option maxHeartbeats 0 in
theorem c6_31 : sc4 31 := by decide +kernel
set_option maxRecDepth 85000 in
set_option maxHeartbeats 0 in
theorem c6_32 : sc4 32 := by decide +kernel
set_option maxRecDepth 85000 in
set_option maxHeartbeats 0 in
theorem c6_33 : sc4 33 := by decide +kernel
set_option maxRecDepth 85000 in
set_option maxHeartbeats 0 in
theorem c6_34 : sc4 34 := by decide +kernel
set_option maxRecDepth 85000 in
set_option maxHeartbeats 0 in
theorem c6_35 : sc4 35 := by decide +kernel
set_option maxRecDepth 85000 in
set_option maxHeartbeats 0 in
theorem c6_36 : sc4 36 := by decide +kernel
set_option maxRecDepth 85000 in
set_option maxHeartbeats 0 in
theorem c6_37 : sc4 37 := by decide +kernel
set_option maxRecDepth 85000 in
set_option maxHeartbeats 0 in
theorem c6_38 : sc4 38 := by decide +kernel
set_option maxRecDepth 85000 in
set_option maxHeartbeats 0 in
theorem c6_39 : sc4 39 := by decide +kernel
set_option maxRecDepth 85000 in
set_option maxHeartbeats 0 in
theorem c6_40 : sc4 40 := by decide +kernel
set_option maxRecDepth 85000 in
set_option maxHeartbeats 0 in
theorem c6_41 : sc4 41 := by decide +kernel
set_option maxRecDepth 85000 in
set_option maxHeartbeats 0 in
theorem c6_42 : sc4 42 := by decide +kernel
set_option maxRecDepth 85000 in
set_option maxHeartbeats 0 in
theorem c6_43 : sc4 43 := by decide +kernel
set_option maxRecDepth 85000 in
set_option maxHeartbeats 0 in
theorem c6_44 : sc4 44 := by decide +kernel
set_option maxRecDepth 85000 in
set_option maxHeartbeats 0 in
theorem c6_45 : sc4 45 := by decide +kernel
set_option maxRecDepth 85000 in
set_option maxHeartbeats 0 in
theorem c6_46 : sc4 46 := by decide +kernel
set_option maxRecDepth 85000 in
set_option maxHeartbeats 0 in
theorem c6_47 : sc4 47 := by decide +kernel
set_option maxRecDepth 85000 in
set_option maxHeartbeats 0 in
theorem c6_48 : sc4 48 := by decide +kernel
set_option maxRecDepth 85000 in
set_option maxHeartbeats 0 in
theorem c6_49 : sc4 49 := by decide +kernel
set_option maxRecDepth 85000 in
set_option maxHeartbeats 0 in
theorem c6_50 : sc4 50 := by decide +kernel
set_option maxRecDepth 85000 in
set_option maxHeartbeats 0 in
theorem c6_51 : sc4 51 := by decide +kernel
set_option maxRecDepth 85000 in
set_option maxHeartbeats 0 in
theorem c6_52 : sc4 52 := by decide +kernel
set_option maxRecDepth 85000 in
set_option maxHeartbeats 0 in
theorem c6_53 : sc4 53 := by decide +kernel
set_option maxRecDepth 85000 in
set_option maxHeartbeats 0 in
theorem c6_54 : sc4 54 := by decide +kernel
set_option maxRecDepth 85000 in
set_option maxHeartbeats 0 in
theorem c6_55 : sc4 55 := by decide +kernel
set_option maxRecDepth 85000 in
set_option maxHeartbeats 0 in
theorem c6_56 : sc4 56 := by decide +kernel
set_option maxRecDepth 85000 in
set_option maxHeartbeats 0 in
theorem c6_57 : sc4 57 := by decide +kernel
set_option maxRecDepth 85000 in
set_option maxHeartbeats 0 in
theorem c6_58 : sc4 58 := by decide +kernel
set_option maxRecDepth 85000 in
set_option maxHeartbeats 0 in
theorem c6_59 : sc4 59 := by decide +kernel
set_option maxRecDepth 85000 in
set_option maxHeartbeats 0 in
theorem c6_60 : sc4 60 := by decide +kernel
set_option maxRecDepth 85000 in
set_option maxHeartbeats 0 in
theorem c6_61 : sc4 61 := by decide +kernel
set_option maxRecDepth 85000 in
set_option maxHeartbeats 0 in
theorem c6_62 : sc4 62 := by decide +kernel
set_option maxRecDepth 85000 in
set_option maxHeartbeats 0 in
theorem c6_63 : sc4 63 := by decide +kernel
set_option maxRecDepth 85000 in
set_option maxHeartbeats 0 in
theorem c6_64 : sc4 64 := by decide +kernel
set_option maxRecDepth 85000 in
set_option maxHeartbeats 0 in
theorem c6_65 : sc4 65 := by decide +kernel
set_option maxRecDepth 85000 in
set_option maxHeartbeats 0 in
theorem c6_66 : sc4 66 := by decide +kernel
set_option maxRecDepth 85000 in
set_option maxHeartbeats 0 in
theorem c6_67 : sc4 67 := by decide +kernel
set_option maxRecDepth 85000 in
set_option maxHeartbeats 0 in
theorem c6_68 : sc4 68 := by decide +kernel
set_option maxRecDepth 85000 in
set_option maxHeartbeats 0 in
theorem c6_69 : sc4 69 := by decide +kernel
set_option maxRecDepth 85000 in
set_option maxHeartbeats 0 in
theorem c6_70 : sc4 70 := by decide +kernel
set_option maxRecDepth 85000 in
set_option maxHeartbeats 0 in
theorem c6_71 : sc4 71 := by decide +kernel
set_option maxRecDepth 85000 in
set_option maxHeartbeats 0 in
theorem c6_72 : sc4 72 := by decide +kernel
set_option maxRecDepth 85000 in
set_option maxHeartbeats 0 in
theorem c6_73 : sc4 73 := by decide +kernel
set_option maxRecDepth 85000 in
set_option maxHeartbeats 0 in
theorem c6_74 : sc4 74 := by decide +kernel
set_option maxRecDepth 85000 in
set_option maxHeartbeats 0 in
theorem c6_75 : sc4 75 := by decide +kernel
set_option maxRecDepth 85000 in
set_option maxHeartbeats 0 in
theorem c6_76 : sc4 76 := by decide +kernel
set_option maxRecDepth 85000 in
set_option maxHeartbeats 0 in
theorem c6_77 : sc4 77 := by decide +kernel
set_option maxRecDepth 85000 in
set_option maxHeartbeats 0 in
theorem c6_78 : sc4 78 := by decide +kernel
set_option maxRecDepth 85000 in
set_option maxHeartbeats 0 in
theorem c6_79 : sc4 79 := by decide +kernel
set_option maxRecDepth 85000 in
set_option maxHeartbeats 0 in
theorem c6_80 : sc4 80 := by decide +kernel
set_option maxRecDepth 85000 in
set_option maxHeartbeats 0 in
theorem c6_81 : sc4 81 := by decide +kernel
set_option maxRecDepth 85000 in
set_option maxHeartbeats 0 in
theorem c6_82 : sc4 82 := by decide +kernel
set_option maxRecDepth 85000 in
set_option maxHeartbeats 0 in
theorem c6_83 : sc4 83 := by decide +kernel
set_option maxRecDepth 85000 in
set_option maxHeartbeats 0 in
theorem c6_84 : sc4 84 := by decide +kernel
set_option maxRecDepth 85000 in
set_option maxHeartbeats 0 in
theorem c6_85 : sc4 85 := by decide +kernel
set_option maxRecDepth 85000 in
set_option maxHeartbeats 0 in
theorem c6_86 : sc4 86 := by decide +kernel
set_option maxRecDepth 85000 in
set_option maxHeartbeats 0 in
theorem c6_87 : sc4 87 := by decide +kernel
set_option maxRecDepth 85000 in
set_option maxHeartbeats 0 in
theorem c6_88 : sc4 88 := by decide +kernel
set_option maxRecDepth 85000 in
set_option maxHeartbeats 0 in
theorem c6_89 : sc4 89 := by decide +kernel
set_option maxRecDepth 85000 in
set_option maxHeartbeats 0 in
theorem c6_90 : sc4 90 := by decide +kernel
set_option maxRecDepth 85000 in
set_option maxHeartbeats 0 in
theorem c6_91 : sc4 91 := by decide +kernel
set_option maxRecDepth 85000 in
set_option maxHeartbeats 0 in
theorem c6_92 : sc4 92 := by decide +kernel
set_option maxRecDepth 85000 in
set_option maxHeartbeats 0 in
theorem c6_93 : sc4 93 := by decide +kernel
set_option maxRecDepth 85000 in
set_option maxHeartbeats 0 in
theorem c6_94 : sc4 94 := by decide +kernel
set_option maxRecDepth 85000 in
set_option maxHeartbeats 0 in
theorem c6_95 : sc4 95 := by decide +kernel
set_option maxRecDepth 85000 in
set_option maxHeartbeats 0 in
theorem c6_96 : sc4 96 := by decide +kernel
set_option maxRecDepth 85000 in
set_option maxHeartbeats 0 in
theorem c6_97 : sc4 97 := by decide +kernel
set_option maxRecDepth 85000 in
set_option maxHeartbeats 0 in
theorem c6_98 : sc4 98 := by decide +kernel
set_option maxRecDepth 85000 in
set_option maxHeartbeats 0 in
theorem c6_99 : sc4 99 := by decide +kernel
set_option maxRecDepth 85000 in
set_option maxHeartbeats 0 in
theorem c6_100 : sc4 100 := by decide +kernel
set_option maxRecDepth 85000 in
set_option maxHeartbeats 0 in
theorem c6_101 : sc4 101 := by decide +kernel
set_option maxRecDepth 85000 in
set_option maxHeartbeats 0 in
theorem c6_102 : sc4 102 := by decide +kernel
set_option maxRecDepth 85000 in
set_option maxHeartbeats 0 in
theorem c6_103 : sc4 103 := by decide +kernel
set_option maxRecDepth 85000 in
set_option maxHeartbeats 0 in
theorem c6_104 : sc4 104 := by decide +kernel
set_option maxRecDepth 85000 in
set_option maxHeartbeats 0 in
theorem c6_105 : sc4 105 := by decide +kernel
set_option maxRecDepth 85000 in
set_option maxHeartbeats 0 in
theorem c6_106 : sc4 106 := by decide +kernel
set_option maxRecDepth 85000 in
set_option maxHeartbeats 0 in
theorem c6_107 : sc4 107 := by decide +kernel
set_option maxRecDepth 85000 in
set_option maxHeartbeats 0 in
theorem c6_108 : sc4 108 := by decide +kernel
set_option maxRecDepth 85000 in
set_option maxHeartbeats 0 in
theorem c6_109 : sc4 109 := by decide +kernel
set_option maxRecDepth 85000 in
set_option maxHeartbeats 0 in
theorem c6_110 : sc4 110 := by decide +kernel
set_option maxRecDepth 85000 in
set_option maxHeartbeats 0 in
theorem c6_111 : sc4 111 := by decide +kernel
set_option maxRecDepth 85000 in
set_option maxHeartbeats 0 in
theorem c6_112 : sc4 112 := by decide +kernel
set_option maxRecDepth 85000 in
set_option maxHeartbeats 0 in
theorem c6_113 : sc4 113 := by decide +kernel
set_option maxRecDepth 85000 in
set_option maxHeartbeats 0 in
theorem c6_114 : sc4 114 := by decide +kernel
set_option maxRecDepth 85000 in
set_option maxHeartbeats 0 in
theorem c6_115 : sc4 115 := by decide +kernel
set_option maxRecDepth 85000 in
set_option maxHeartbeats 0 in
theorem c6_116 : sc4 116 := by decide +kernel
set_option maxRecDepth 85000 in
set_option maxHeartbeats 0 in
theorem c6_117 : sc4 117 := by decide +kernel
set_option maxRecDepth 85000 in
set_option maxHeartbeats 0 in
theorem c6_118 : sc4 118 := by decide +kernel
set_option maxRecDepth 85000 in
set_option maxHeartbeats 0 in
theorem c6_119 : sc4 119 := by decide +kernel
set_option maxRecDepth 85000 in
set_option maxHeartbeats 0 in
theorem c6_120 : sc4 120 := by decide +kernel
set_option maxRecDepth 85000 in
set_option maxHeartbeats 0 in
theorem c6_121 : sc4 121 := by decide +kernel
set_option maxRecDepth 85000 in
set_option maxHeartbeats 0 in
theorem c6_122 : sc4 122 := by decide +kernel
set_option maxRecDepth 85000 in
set_option maxHeartbeats 0 in
theorem c6_123 : sc4 123 := by decide +kernel
set_option maxRecDepth 85000 in
set_option maxHeartbeats 0 in
theorem c6_124 : sc4 124 := by decide +kernel
set_option maxRecDepth 85000 in
set_option maxHeartbeats 0 in
theorem c6_125 : sc4 125 := by decide +kernel
set_option maxRecDepth 85000 in
set_option maxHeartbeats 0 in
theorem c6_126 : sc4 126 := by decide +kernel
set_option maxRecDepth 85000 in
set_option maxHeartbeats 0 in
theorem c6_127 : sc4 127 := by decide +kernel
set_option maxRecDepth 85000 in
set_option maxHeartbeats 0 in
theorem c6_128 : sc4 128 := by decide +kernel
set_option maxRecDepth 85000 in
set_option maxHeartbeats 0 in
theorem c6_129 : sc4 129 := by decide +kernel
set_option maxRecDepth 85000 in
set_option maxHeartbeats 0 in
theorem c6_130 : sc4 130 := by decide +kernel
set_option maxRecDepth 85000 in
set_option maxHeartbeats 0 in
theorem c6_131 : sc4 131 := by decide +kernel
set_option maxRecDepth 85000 in
set_option maxHeartbeats 0 in
theorem c6_132 : sc4 132 := by decide +kernel
set_option maxRecDepth 85000 in
set_option maxHeartbeats 0 in
theorem c6_133 : sc4 133 := by decide +kernel
set_option maxRecDepth 85000 in
set_option maxHeartbeats 0 in
theorem c6_134 : sc4 134 := by decide +kernel
set_option maxRecDepth 85000 in
set_option maxHeartbeats 0 in
theorem c6_135 : sc4 135 := by decide +kernel
set_option maxRecDepth 85000 in
set_option maxHeartbeats 0 in
theorem c6_136 : sc4 136 := by decide +kernel
set_option maxRecDepth 85000 in
set_option maxHeartbeats 0 in
theorem c6_137 : sc4 137 := by decide +kernel
set_option maxRecDepth 85000 in
set_option maxHeartbeats 0 in
theorem c6_138 : sc4 138 := by decide +kernel
set_option maxRecDepth 85000 in
set_option maxHeartbeats 0 in
theorem c6_139 : sc4 139 := by decide +kernel
set_option maxRecDepth 85000 in
set_option maxHeartbeats 0 in
theorem c6_140 : sc4 140 := by decide +kernel
set_option maxRecDepth 85000 in
set_option maxHeartbeats 0 in
theorem c6_141 : sc4 141 := by decide +kernel
set_option maxRecDepth 85000 in
set_option maxHeartbeats 0 in
theorem c6_142 : sc4 142 := by decide +kernel
set_option maxRecDepth 85000 in
set_option maxHeartbeats 0 in
theorem c6_143 : sc4 143 := by decide +kernel
set_option maxRecDepth 85000 in
set_option maxHeartbeats 0 in
theorem c6_144 : sc4 144 := by decide +kernel
set_option maxRecDepth 85000 in
set_option maxHeartbeats 0 in
theorem c6_145 : sc4 145 := by decide +kernel
set_option maxRecDepth 85000 in
set_option maxHeartbeats 0 in
theorem c6_146 : sc4 146 := by decide +kernel
set_option maxRecDepth 85000 in
set_option maxHeartbeats 0 in
theorem c6_147 : sc4 147 := by decide +kernel
set_option maxRecDepth 85000 in
set_option maxHeartbeats 0 in
theorem c6_148 : sc4 148 := by decide +kernel
set_option maxRecDepth 85000 in
set_option maxHeartbeats 0 in
theorem c6_149 : sc4 149 := by decide +kernel
set_option maxRecDepth 85000 in
set_option maxHeartbeats 0 in
theorem c6_150 : sc4 150 := by decide +kernel
set_option maxRecDepth 85000 in
set_option maxHeartbeats 0 in
theorem c6_151 : sc4 151 := by decide +kernel
set_option maxRecDepth 85000 in
set_option maxHeartbeats 0 in
theorem c6_152 : sc4 152 := by decide +kernel
set_option maxRecDepth 85000 in
set_option maxHeartbeats 0 in
theorem c6_153 : sc4 153 := by decide +kernel
set_option maxRecDepth 85000 in
set_option maxHeartbeats 0 in
theorem c6_154 : sc4 154 := by decide +kernel
set_option maxRecDepth 85000 in
set_option maxHeartbeats 0 in
theorem c6_155 : sc4 155 := by decide +kernel
set_option maxRecDepth 85000 in
set_option maxHeartbeats 0 in
theorem c6_156 : sc4 156 := by decide +kernel
set_option maxRecDepth 85000 in
set_option maxHeartbeats 0 in
theorem c6_157 : sc4 157 := by decide +kernel
set_option maxRecDepth 85000 in
set_option maxHeartbeats 0 in
theorem c6_158 : sc4 158 := by decide +kernel
set_option maxRecDepth 85000 in
set_option maxHeartbeats 0 in
theorem c6_159 : sc4 159 := by decide +kernel
set_option maxRecDepth 85000 in
set_option maxHeartbeats 0 in
theorem c6_160 : sc4 160 := by decide +kernel
set_option maxRecDepth 85000 in
set_option maxHeartbeats 0 in
theorem c6_161 : sc4 161 := by decide +kernel
set_option maxRecDepth 85000 in
set_option maxHeartbeats 0 in
theorem c6_162 : sc4 162 := by decide +kernel
set_option maxRecDepth 85000 in
set_option maxHeartbeats 0 in
theorem c6_163 : sc4 163 := by decide +kernel
set_option maxRecDepth 85000 in
set_option maxHeartbeats 0 in
theorem c6_164 : sc4 164 := by decide +kernel
set_option maxRecDepth 85000 in
set_option maxHeartbeats 0 in
theorem c6_165 : sc4 165 := by decide +kernel
set_option maxRecDepth 85000 in
set_option maxHeartbeats 0 in
theorem c6_166 : sc4 166 := by decide +kernel
set_option maxRecDepth 85000 in
set_option maxHeartbeats 0 in
theorem c6_167 : sc4 167 := by decide +kernel
set_option maxRecDepth 85000 in
set_option maxHeartbeats 0 in
theorem c6_168 : sc4 168 := by decide +kernel
set_option maxRecDepth 85000 in
set_option maxHeartbeats 0 in
theorem c6_169 : sc4 169 := by decide +kernel
set_option maxRecDepth 85000 in
set_option maxHeartbeats 0 in
theorem c6_170 : sc4 170 := by decide +kernel
set_option maxRecDepth 85000 in
set_option maxHeartbeats 0 in
theorem c6_171 : sc4 171 := by decide +kernel
set_option maxRecDepth 85000 in
set_option maxHeartbeats 0 in
theorem c6_172 : sc4 172 := by decide +kernel
set_option maxRecDepth 85000 in
set_option maxHeartbeats 0 in
theorem c6_173 : sc4 173 := by decide +kernel
set_option maxRecDepth 85000 in
set_option maxHeartbeats 0 in
theorem c6_174 : sc4 174 := by decide +kernel
set_option maxRecDepth 85000 in
set_option maxHeartbeats 0 in
theorem c6_175 : sc4 175 := by decide +kernel
set_option maxRecDepth 85000 in
set_option maxHeartbeats 0 in
theorem c6_176 : sc4 176 := by decide +kernel
set_option maxRecDepth 85000 in
set_option maxHeartbeats 0 in
theorem c6_177 : sc4 177 := by decide +kernel
set_option maxRecDepth 85000 in
set_option maxHeartbeats 0 in
theorem c6_178 : sc4 178 := by decide +kernel
set_option maxRecDepth 85000 in
set_option maxHeartbeats 0 in
theorem c6_179 : sc4 179 := by decide +kernel
set_option maxRecDepth 85000 in
set_option maxHeartbeats 0 in
theorem c6_180 : sc4 180 := by decide +kernel
set_option maxRecDepth 85000 in
set_option maxHeartbeats 0 in
theorem c6_181 : sc4 181 := by decide +kernel
set_option maxRecDepth 85000 in
set_option maxHeartbeats 0 in
theorem c6_182 : sc4 182 := by decide +kernel
set_option maxRecDepth 85000 in
set_option maxHeartbeats 0 in
theorem c6_183 : sc4 183 := by decide +kernel
set_option maxRecDepth 85000 in
set_option maxHeartbeats 0 in
theorem c6_184 : sc4 184 := by decide +kernel
set_option maxRecDepth 85000 in
set_option maxHeartbeats 0 in
theorem c6_185 : sc4 185 := by decide +kernel
set_option maxRecDepth 85000 in
set_option maxHeartbeats 0 in
theorem c6_186 : sc4 186 := by decide +kernel
set_option maxRecDepth 85000 in
set_option maxHeartbeats 0 in
theorem c6_187 : sc4 187 := by decide +kernel
set_option maxRecDepth 85000 in
set_option maxHeartbeats 0 in
theorem c6_188 : sc4 188 := by decide +kernel
set_option maxRecDepth 85000 in
set_option maxHeartbeats 0 in
theorem c6_189 : sc4 189 := by decide +kernel
set_option maxRecDepth 85000 in
set_option maxHeartbeats 0 in
theorem c6_190 : sc4 190 := by decide +kernel
set_option maxRecDepth 85000 in
set_option maxHeartbeats 0 in
theorem c6_191 : sc4 191 := by decide +kernel
set_option maxRecDepth 85000 in
set_option maxHeartbeats 0 in
theorem c6_192 : sc4 192 := by decide +kernel
set_option maxRecDepth 85000 in
set_option maxHeartbeats 0 in
theorem c6_193 : sc4 193 := by decide +kernel
set_option maxRecDepth 85000 in
set_option maxHeartbeats 0 in
theorem c6_194 : sc4 194 := by decide +kernel
set_option maxRecDepth 85000 in
set_option maxHeartbeats 0 in
theorem c6_195 : sc4 195 := by decide +kernel
set_option maxRecDepth 85000 in
set_option maxHeartbeats 0 in
theorem c6_196 : sc4 196 := by decide +kernel
set_option maxRecDepth 85000 in
set_option maxHeartbeats 0 in
theorem c6_197 : sc4 197 := by decide +kernel
set_option maxRecDepth 85000 in
set_option maxHeartbeats 0 in
theorem c6_198 : sc4 198 := by decide +kernel
set_option maxRecDepth 85000 in
set_option maxHeartbeats 0 in
theorem c6_199 : sc4 199 := by decide +kernel
set_option maxRecDepth 85000 in
set_option maxHeartbeats 0 in
theorem c6_200 : sc4 200 := by decide +kernel
set_option maxRecDepth 85000 in
set_option maxHeartbeats 0 in
theorem c6_201 : sc4 201 := by decide +kernel
set_option maxRecDepth 85000 in
set_option maxHeartbeats 0 in
theorem c6_202 : sc4 202 := by decide +kernel
set_option maxRecDepth 85000 in
set_option maxHeartbeats 0 in
theorem c6_203 : sc4 203 := by decide +kernel
set_option maxRecDepth 85000 in
set_option maxHeartbeats 0 in
theorem c6_204 : sc4 204 := by decide +kernel
set_option maxRecDepth 85000 in
set_option maxHeartbeats 0 in
theorem c6_205 : sc4 205 := by decide +kernel
set_option maxRecDepth 85000 in
set_option maxHeartbeats 0 in
theorem c6_206 : sc4 206 := by decide +kernel
set_option maxRecDepth 85000 in
set_option maxHeartbeats 0 in
theorem c6_207 : sc4 207 := by decide +kernel
set_option maxRecDepth 85000 in
set_option maxHeartbeats 0 in
theorem c6_208 : sc4 208 := by decide +kernel
set_option maxRecDepth 85000 in
set_option maxHeartbeats 0 in
theorem c6_209 : sc4 209 := by decide +kernel
set_option maxRecDepth 85000 in
set_option maxHeartbeats 0 in
theorem c6_210 : sc4 210 := by decide +kernel
set_option maxRecDepth 85000 in
set_option maxHeartbeats 0 in
theorem c6_211 : sc4 211 := by decide +kernel
set_option maxRecDepth 85000 in
set_option maxHeartbeats 0 in
theorem c6_212 : sc4 212 := by decide +kernel
set_option maxRecDepth 85000 in
set_option maxHeartbeats 0 in
theorem c6_213 : sc4 213 := by decide +kernel
set_option maxRecDepth 85000 in
set_option maxHeartbeats 0 in
theorem c6_214 : sc4 214 := by decide +kernel
set_option maxRecDepth 85000 in
set_option maxHeartbeats 0 in
theorem c6_215 : sc4 215 := by decide +kernel
set_option maxRecDepth 85000 in
set_option maxHeartbeats 0 in
theorem c6_216 : sc4 216 := by decide +kernel
set_option maxRecDepth 85000 in
set_option maxHeartbeats 0 in
theorem c6_217 : sc4 217 := by decide +kernel
set_option maxRecDepth 85000 in
set_option maxHeartbeats 0 in
theorem c6_218 : sc4 218 := by decide +kernel
set_option maxRecDepth 85000 in
set_option maxHeartbeats 0 in
theorem sound6 : ∀ i ws, lookup vocabulary level6 i = some ws → Refutes 6 ws := by
  apply groupsSound vocabulary level5 level6 5 (sound5)
  intro j
  fin_cases j
  · exact c6_0
  · exact c6_1
  · exact c6_2
  · exact c6_3
  · exact c6_4
  · exact c6_5
  · exact c6_6
  · exact c6_7
  · exact c6_8
  · exact c6_9
  · exact c6_10
  · exact c6_11
  · exact c6_12
  · exact c6_13
  · exact c6_14
  · exact c6_15
  · exact c6_16
  · exact c6_17
  · exact c6_18
  · exact c6_19
  · exact c6_20
  · exact c6_21
  · exact c6_22
  · exact c6_23
  · exact c6_24
  · exact c6_25
  · exact c6_26
  · exact c6_27
  · exact c6_28
  · exact c6_29
  · exact c6_30
  · exact c6_31
  · exact c6_32
  · exact c6_33
  · exact c6_34
  · exact c6_35
  · exact c6_36
  · exact c6_37
  · exact c6_38
  · exact c6_39
  · exact c6_40
  · exact c6_41
  · exact c6_42
  · exact c6_43
  · exact c6_44
  · exact c6_45
  · exact c6_46
  · exact c6_47
  · exact c6_48
  · exact c6_49
  · exact c6_50
  · exact c6_51
  · exact c6_52
  · exact c6_53
  · exact c6_54
  · exact c6_55
  · exact c6_56
  · exact c6_57
  · exact c6_58
  · exact c6_59
  · exact c6_60
  · exact c6_61
  · exact c6_62
  · exact c6_63
  · exact c6_64
  · exact c6_65
  · exact c6_66
  · exact c6_67
  · exact c6_68
  · exact c6_69
  · exact c6_70
  · exact c6_71
  · exact c6_72
  · exact c6_73
  · exact c6_74
  · exact c6_75
  · exact c6_76
  · exact c6_77
  · exact c6_78
  · exact c6_79
  · exact c6_80
  · exact c6_81
  · exact c6_82
  · exact c6_83
  · exact c6_84
  · exact c6_85
  · exact c6_86
  · exact c6_87
  · exact c6_88
  · exact c6_89
  · exact c6_90
  · exact c6_91
  · exact c6_92
  · exact c6_93
  · exact c6_94
  · exact c6_95
  · exact c6_96
  · exact c6_97
  · exact c6_98
  · exact c6_99
  · exact c6_100
  · exact c6_101
  · exact c6_102
  · exact c6_103
  · exact c6_104
  · exact c6_105
  · exact c6_106
  · exact c6_107
  · exact c6_108
  · exact c6_109
  · exact c6_110
  · exact c6_111
  · exact c6_112
  · exact c6_113
  · exact c6_114
  · exact c6_115
  · exact c6_116
  · exact c6_117
  · exact c6_118
  · exact c6_119
  · exact c6_120
  · exact c6_121
  · exact c6_122
  · exact c6_123
  · exact c6_124
  · exact c6_125
  · exact c6_126
  · exact c6_127
  · exact c6_128
  · exact c6_129
  · exact c6_130
  · exact c6_131
  · exact c6_132
  · exact c6_133
  · exact c6_134
  · exact c6_135
  · exact c6_136
  · exact c6_137
  · exact c6_138
  · exact c6_139
  · exact c6_140
  · exact c6_141
  · exact c6_142
  · exact c6_143
  · exact c6_144
  · exact c6_145
  · exact c6_146
  · exact c6_147
  · exact c6_148
  · exact c6_149
  · exact c6_150
  · exact c6_151
  · exact c6_152
  · exact c6_153
  · exact c6_154
  · exact c6_155
  · exact c6_156
  · exact c6_157
  · exact c6_158
  · exact c6_159
  · exact c6_160
  · exact c6_161
  · exact c6_162
  · exact c6_163
  · exact c6_164
  · exact c6_165
  · exact c6_166
  · exact c6_167
  · exact c6_168
  · exact c6_169
  · exact c6_170
  · exact c6_171
  · exact c6_172
  · exact c6_173
  · exact c6_174
  · exact c6_175
  · exact c6_176
  · exact c6_177
  · exact c6_178
  · exact c6_179
  · exact c6_180
  · exact c6_181
  · exact c6_182
  · exact c6_183
  · exact c6_184
  · exact c6_185
  · exact c6_186
  · exact c6_187
  · exact c6_188
  · exact c6_189
  · exact c6_190
  · exact c6_191
  · exact c6_192
  · exact c6_193
  · exact c6_194
  · exact c6_195
  · exact c6_196
  · exact c6_197
  · exact c6_198
  · exact c6_199
  · exact c6_200
  · exact c6_201
  · exact c6_202
  · exact c6_203
  · exact c6_204
  · exact c6_205
  · exact c6_206
  · exact c6_207
  · exact c6_208
  · exact c6_209
  · exact c6_210
  · exact c6_211
  · exact c6_212
  · exact c6_213
  · exact c6_214
  · exact c6_215
  · exact c6_216
  · exact c6_217
  · exact c6_218

abbrev sc5 (i : Nat) : Prop := checkGroup vocabulary level6 level7 6 i = true

set_option maxRecDepth 85000 in
set_option maxHeartbeats 0 in
theorem c7_0 : sc5 0 := by decide +kernel
set_option maxRecDepth 85000 in
set_option maxHeartbeats 0 in
theorem c7_1 : sc5 1 := by decide +kernel
set_option maxRecDepth 85000 in
set_option maxHeartbeats 0 in
theorem c7_2 : sc5 2 := by decide +kernel
set_option maxRecDepth 85000 in
set_option maxHeartbeats 0 in
theorem c7_3 : sc5 3 := by decide +kernel
set_option maxRecDepth 85000 in
set_option maxHeartbeats 0 in
theorem c7_4 : sc5 4 := by decide +kernel
set_option maxRecDepth 85000 in
set_option maxHeartbeats 0 in
theorem c7_5 : sc5 5 := by decide +kernel
set_option maxRecDepth 85000 in
set_option maxHeartbeats 0 in
theorem c7_6 : sc5 6 := by decide +kernel
set_option maxRecDepth 85000 in
set_option maxHeartbeats 0 in
theorem c7_7 : sc5 7 := by decide +kernel
set_option maxRecDepth 85000 in
set_option maxHeartbeats 0 in
theorem c7_8 : sc5 8 := by decide +kernel
set_option maxRecDepth 85000 in
set_option maxHeartbeats 0 in
theorem c7_9 : sc5 9 := by decide +kernel
set_option maxRecDepth 85000 in
set_option maxHeartbeats 0 in
theorem c7_10 : sc5 10 := by decide +kernel
set_option maxRecDepth 85000 in
set_option maxHeartbeats 0 in
theorem c7_11 : sc5 11 := by decide +kernel
set_option maxRecDepth 85000 in
set_option maxHeartbeats 0 in
theorem c7_12 : sc5 12 := by decide +kernel
set_option maxRecDepth 85000 in
set_option maxHeartbeats 0 in
theorem c7_13 : sc5 13 := by decide +kernel
set_option maxRecDepth 85000 in
set_option maxHeartbeats 0 in
theorem c7_14 : sc5 14 := by decide +kernel
set_option maxRecDepth 85000 in
set_option maxHeartbeats 0 in
theorem c7_15 : sc5 15 := by decide +kernel
set_option maxRecDepth 85000 in
set_option maxHeartbeats 0 in
theorem c7_16 : sc5 16 := by decide +kernel
set_option maxRecDepth 85000 in
set_option maxHeartbeats 0 in
theorem c7_17 : sc5 17 := by decide +kernel
set_option maxRecDepth 85000 in
set_option maxHeartbeats 0 in
theorem c7_18 : sc5 18 := by decide +kernel
set_option maxRecDepth 85000 in
set_option maxHeartbeats 0 in
theorem c7_19 : sc5 19 := by decide +kernel
set_option maxRecDepth 85000 in
set_option maxHeartbeats 0 in
theorem c7_20 : sc5 20 := by decide +kernel
set_option maxRecDepth 85000 in
set_option maxHeartbeats 0 in
theorem c7_21 : sc5 21 := by decide +kernel
set_option maxRecDepth 85000 in
set_option maxHeartbeats 0 in
theorem c7_22 : sc5 22 := by decide +kernel
set_option maxRecDepth 85000 in
set_option maxHeartbeats 0 in
theorem c7_23 : sc5 23 := by decide +kernel
set_option maxRecDepth 85000 in
set_option maxHeartbeats 0 in
theorem c7_24 : sc5 24 := by decide +kernel
set_option maxRecDepth 85000 in
set_option maxHeartbeats 0 in
theorem c7_25 : sc5 25 := by decide +kernel
set_option maxRecDepth 85000 in
set_option maxHeartbeats 0 in
theorem c7_26 : sc5 26 := by decide +kernel
set_option maxRecDepth 85000 in
set_option maxHeartbeats 0 in
theorem c7_27 : sc5 27 := by decide +kernel
set_option maxRecDepth 85000 in
set_option maxHeartbeats 0 in
theorem c7_28 : sc5 28 := by decide +kernel
set_option maxRecDepth 85000 in
set_option maxHeartbeats 0 in
theorem c7_29 : sc5 29 := by decide +kernel
set_option maxRecDepth 85000 in
set_option maxHeartbeats 0 in
theorem c7_30 : sc5 30 := by decide +kernel
set_option maxRecDepth 85000 in
set_option maxHeartbeats 0 in
theorem c7_31 : sc5 31 := by decide +kernel
set_option maxRecDepth 85000 in
set_option maxHeartbeats 0 in
theorem c7_32 : sc5 32 := by decide +kernel
set_option maxRecDepth 85000 in
set_option maxHeartbeats 0 in
theorem c7_33 : sc5 33 := by decide +kernel
set_option maxRecDepth 85000 in
set_option maxHeartbeats 0 in
theorem c7_34 : sc5 34 := by decide +kernel
set_option maxRecDepth 85000 in
set_option maxHeartbeats 0 in
theorem c7_35 : sc5 35 := by decide +kernel
set_option maxRecDepth 85000 in
set_option maxHeartbeats 0 in
theorem c7_36 : sc5 36 := by decide +kernel
set_option maxRecDepth 85000 in
set_option maxHeartbeats 0 in
theorem c7_37 : sc5 37 := by decide +kernel
set_option maxRecDepth 85000 in
set_option maxHeartbeats 0 in
theorem c7_38 : sc5 38 := by decide +kernel
set_option maxRecDepth 85000 in
set_option maxHeartbeats 0 in
theorem c7_39 : sc5 39 := by decide +kernel
set_option maxRecDepth 85000 in
set_option maxHeartbeats 0 in
theorem c7_40 : sc5 40 := by decide +kernel
set_option maxRecDepth 85000 in
set_option maxHeartbeats 0 in
theorem c7_41 : sc5 41 := by decide +kernel
set_option maxRecDepth 85000 in
set_option maxHeartbeats 0 in
theorem c7_42 : sc5 42 := by decide +kernel
set_option maxRecDepth 85000 in
set_option maxHeartbeats 0 in
theorem c7_43 : sc5 43 := by decide +kernel
set_option maxRecDepth 85000 in
set_option maxHeartbeats 0 in
theorem c7_44 : sc5 44 := by decide +kernel
set_option maxRecDepth 85000 in
set_option maxHeartbeats 0 in
theorem c7_45 : sc5 45 := by decide +kernel
set_option maxRecDepth 85000 in
set_option maxHeartbeats 0 in
theorem c7_46 : sc5 46 := by decide +kernel
set_option maxRecDepth 85000 in
set_option maxHeartbeats 0 in
theorem c7_47 : sc5 47 := by decide +kernel
set_option maxRecDepth 85000 in
set_option maxHeartbeats 0 in
theorem c7_48 : sc5 48 := by decide +kernel
set_option maxRecDepth 85000 in
set_option maxHeartbeats 0 in
theorem c7_49 : sc5 49 := by decide +kernel
set_option maxRecDepth 85000 in
set_option maxHeartbeats 0 in
theorem c7_50 : sc5 50 := by decide +kernel
set_option maxRecDepth 85000 in
set_option maxHeartbeats 0 in
theorem c7_51 : sc5 51 := by decide +kernel
set_option maxRecDepth 85000 in
set_option maxHeartbeats 0 in
theorem c7_52 : sc5 52 := by decide +kernel
set_option maxRecDepth 85000 in
set_option maxHeartbeats 0 in
theorem c7_53 : sc5 53 := by decide +kernel
set_option maxRecDepth 85000 in
set_option maxHeartbeats 0 in
theorem c7_54 : sc5 54 := by decide +kernel
set_option maxRecDepth 85000 in
set_option maxHeartbeats 0 in
theorem c7_55 : sc5 55 := by decide +kernel
set_option maxRecDepth 85000 in
set_option maxHeartbeats 0 in
theorem c7_56 : sc5 56 := by decide +kernel
set_option maxRecDepth 85000 in
set_option maxHeartbeats 0 in
theorem c7_57 : sc5 57 := by decide +kernel
set_option maxRecDepth 85000 in
set_option maxHeartbeats 0 in
theorem c7_58 : sc5 58 := by decide +kernel
set_option maxRecDepth 85000 in
set_option maxHeartbeats 0 in
theorem c7_59 : sc5 59 := by decide +kernel
set_option maxRecDepth 85000 in
set_option maxHeartbeats 0 in
theorem c7_60 : sc5 60 := by decide +kernel
set_option maxRecDepth 85000 in
set_option maxHeartbeats 0 in
theorem c7_61 : sc5 61 := by decide +kernel
set_option maxRecDepth 85000 in
set_option maxHeartbeats 0 in
theorem c7_62 : sc5 62 := by decide +kernel
set_option maxRecDepth 85000 in
set_option maxHeartbeats 0 in
theorem c7_63 : sc5 63 := by decide +kernel
set_option maxRecDepth 85000 in
set_option maxHeartbeats 0 in
theorem c7_64 : sc5 64 := by decide +kernel
set_option maxRecDepth 85000 in
set_option maxHeartbeats 0 in
theorem c7_65 : sc5 65 := by decide +kernel
set_option maxRecDepth 85000 in
set_option maxHeartbeats 0 in
theorem c7_66 : sc5 66 := by decide +kernel
set_option maxRecDepth 85000 in
set_option maxHeartbeats 0 in
theorem c7_67 : sc5 67 := by decide +kernel
set_option maxRecDepth 85000 in
set_option maxHeartbeats 0 in
theorem c7_68 : sc5 68 := by decide +kernel
set_option maxRecDepth 85000 in
set_option maxHeartbeats 0 in
theorem c7_69 : sc5 69 := by decide +kernel
set_option maxRecDepth 85000 in
set_option maxHeartbeats 0 in
theorem c7_70 : sc5 70 := by decide +kernel
set_option maxRecDepth 85000 in
set_option maxHeartbeats 0 in
theorem c7_71 : sc5 71 := by decide +kernel
set_option maxRecDepth 85000 in
set_option maxHeartbeats 0 in
theorem c7_72 : sc5 72 := by decide +kernel
set_option maxRecDepth 85000 in
set_option maxHeartbeats 0 in
theorem c7_73 : sc5 73 := by decide +kernel
set_option maxRecDepth 85000 in
set_option maxHeartbeats 0 in
theorem c7_74 : sc5 74 := by decide +kernel
set_option maxRecDepth 85000 in
set_option maxHeartbeats 0 in
theorem c7_75 : sc5 75 := by decide +kernel
set_option maxRecDepth 85000 in
set_option maxHeartbeats 0 in
theorem c7_76 : sc5 76 := by decide +kernel
set_option maxRecDepth 85000 in
set_option maxHeartbeats 0 in
theorem c7_77 : sc5 77 := by decide +kernel
set_option maxRecDepth 85000 in
set_option maxHeartbeats 0 in
theorem c7_78 : sc5 78 := by decide +kernel
set_option maxRecDepth 85000 in
set_option maxHeartbeats 0 in
theorem c7_79 : sc5 79 := by decide +kernel
set_option maxRecDepth 85000 in
set_option maxHeartbeats 0 in
theorem c7_80 : sc5 80 := by decide +kernel
set_option maxRecDepth 85000 in
set_option maxHeartbeats 0 in
theorem c7_81 : sc5 81 := by decide +kernel
set_option maxRecDepth 85000 in
set_option maxHeartbeats 0 in
theorem c7_82 : sc5 82 := by decide +kernel
set_option maxRecDepth 85000 in
set_option maxHeartbeats 0 in
theorem c7_83 : sc5 83 := by decide +kernel
set_option maxRecDepth 85000 in
set_option maxHeartbeats 0 in
theorem c7_84 : sc5 84 := by decide +kernel
set_option maxRecDepth 85000 in
set_option maxHeartbeats 0 in
theorem c7_85 : sc5 85 := by decide +kernel
set_option maxRecDepth 85000 in
set_option maxHeartbeats 0 in
theorem c7_86 : sc5 86 := by decide +kernel
set_option maxRecDepth 85000 in
set_option maxHeartbeats 0 in
theorem c7_87 : sc5 87 := by decide +kernel
set_option maxRecDepth 85000 in
set_option maxHeartbeats 0 in
theorem c7_88 : sc5 88 := by decide +kernel
set_option maxRecDepth 85000 in
set_option maxHeartbeats 0 in
theorem c7_89 : sc5 89 := by decide +kernel
set_option maxRecDepth 85000 in
set_option maxHeartbeats 0 in
theorem c7_90 : sc5 90 := by decide +kernel
set_option maxRecDepth 85000 in
set_option maxHeartbeats 0 in
theorem c7_91 : sc5 91 := by decide +kernel
set_option maxRecDepth 85000 in
set_option maxHeartbeats 0 in
theorem c7_92 : sc5 92 := by decide +kernel
set_option maxRecDepth 85000 in
set_option maxHeartbeats 0 in
theorem c7_93 : sc5 93 := by decide +kernel
set_option maxRecDepth 85000 in
set_option maxHeartbeats 0 in
theorem c7_94 : sc5 94 := by decide +kernel
set_option maxRecDepth 85000 in
set_option maxHeartbeats 0 in
theorem c7_95 : sc5 95 := by decide +kernel
set_option maxRecDepth 85000 in
set_option maxHeartbeats 0 in
theorem c7_96 : sc5 96 := by decide +kernel
set_option maxRecDepth 85000 in
set_option maxHeartbeats 0 in
theorem c7_97 : sc5 97 := by decide +kernel
set_option maxRecDepth 85000 in
set_option maxHeartbeats 0 in
theorem c7_98 : sc5 98 := by decide +kernel
set_option maxRecDepth 85000 in
set_option maxHeartbeats 0 in
theorem c7_99 : sc5 99 := by decide +kernel
set_option maxRecDepth 85000 in
set_option maxHeartbeats 0 in
theorem sound7 : ∀ i ws, lookup vocabulary level7 i = some ws → Refutes 7 ws := by
  apply groupsSound vocabulary level6 level7 6 (sound6)
  intro j
  fin_cases j
  · exact c7_0
  · exact c7_1
  · exact c7_2
  · exact c7_3
  · exact c7_4
  · exact c7_5
  · exact c7_6
  · exact c7_7
  · exact c7_8
  · exact c7_9
  · exact c7_10
  · exact c7_11
  · exact c7_12
  · exact c7_13
  · exact c7_14
  · exact c7_15
  · exact c7_16
  · exact c7_17
  · exact c7_18
  · exact c7_19
  · exact c7_20
  · exact c7_21
  · exact c7_22
  · exact c7_23
  · exact c7_24
  · exact c7_25
  · exact c7_26
  · exact c7_27
  · exact c7_28
  · exact c7_29
  · exact c7_30
  · exact c7_31
  · exact c7_32
  · exact c7_33
  · exact c7_34
  · exact c7_35
  · exact c7_36
  · exact c7_37
  · exact c7_38
  · exact c7_39
  · exact c7_40
  · exact c7_41
  · exact c7_42
  · exact c7_43
  · exact c7_44
  · exact c7_45
  · exact c7_46
  · exact c7_47
  · exact c7_48
  · exact c7_49
  · exact c7_50
  · exact c7_51
  · exact c7_52
  · exact c7_53
  · exact c7_54
  · exact c7_55
  · exact c7_56
  · exact c7_57
  · exact c7_58
  · exact c7_59
  · exact c7_60
  · exact c7_61
  · exact c7_62
  · exact c7_63
  · exact c7_64
  · exact c7_65
  · exact c7_66
  · exact c7_67
  · exact c7_68
  · exact c7_69
  · exact c7_70
  · exact c7_71
  · exact c7_72
  · exact c7_73
  · exact c7_74
  · exact c7_75
  · exact c7_76
  · exact c7_77
  · exact c7_78
  · exact c7_79
  · exact c7_80
  · exact c7_81
  · exact c7_82
  · exact c7_83
  · exact c7_84
  · exact c7_85
  · exact c7_86
  · exact c7_87
  · exact c7_88
  · exact c7_89
  · exact c7_90
  · exact c7_91
  · exact c7_92
  · exact c7_93
  · exact c7_94
  · exact c7_95
  · exact c7_96
  · exact c7_97
  · exact c7_98
  · exact c7_99

abbrev sc6 (i : Nat) : Prop := checkGroup vocabulary level7 level8 7 i = true

set_option maxRecDepth 85000 in
set_option maxHeartbeats 0 in
theorem c8_0 : sc6 0 := by decide +kernel
set_option maxRecDepth 85000 in
set_option maxHeartbeats 0 in
theorem c8_1 : sc6 1 := by decide +kernel
set_option maxRecDepth 85000 in
set_option maxHeartbeats 0 in
theorem c8_2 : sc6 2 := by decide +kernel
set_option maxRecDepth 85000 in
set_option maxHeartbeats 0 in
theorem c8_3 : sc6 3 := by decide +kernel
set_option maxRecDepth 85000 in
set_option maxHeartbeats 0 in
theorem c8_4 : sc6 4 := by decide +kernel
set_option maxRecDepth 85000 in
set_option maxHeartbeats 0 in
theorem c8_5 : sc6 5 := by decide +kernel
set_option maxRecDepth 85000 in
set_option maxHeartbeats 0 in
theorem c8_6 : sc6 6 := by decide +kernel
set_option maxRecDepth 85000 in
set_option maxHeartbeats 0 in
theorem c8_7 : sc6 7 := by decide +kernel
set_option maxRecDepth 85000 in
set_option maxHeartbeats 0 in
theorem sound8 : ∀ i ws, lookup vocabulary level8 i = some ws → Refutes 8 ws := by
  apply groupsSound vocabulary level7 level8 7 (sound7)
  intro j
  fin_cases j
  · exact c8_0
  · exact c8_1
  · exact c8_2
  · exact c8_3
  · exact c8_4
  · exact c8_5
  · exact c8_6
  · exact c8_7

def routes : List Nat := [16, 40, 42, 43, 64, 0, 32, 56, 58, 59, 80, 8, 96, 97, 100, 24, 104, 105, 116, 48, 106, 113, 108, 50, 112, 107, 109, 51, 120, 121, 124, 72, 88, 89, 92]

def knownRoots : List (List W) := [
[0x3e0,0x7c00,0xf8000,0x210842,0x421084,0x842108,0x1084210,0x1f00000],
[0x3e0,0x7c00,0xf8000,0x210842,0x421084,0x842108,0x1ef7bde,0x1f00000],
[0x3e0,0x7c00,0xf8000,0x210842,0x421084,0x1084210,0x1ef7bde,0x1f00000],
[0x3e0,0x7c00,0xf8000,0x210842,0x842108,0x1084210,0x1ef7bde,0x1f00000],
[0x3e0,0x7c00,0xf8000,0x421084,0x842108,0x1084210,0x1ef7bde,0x1f00000],
[0x3e0,0x7c00,0xf8000,0x210842,0x421084,0x842108,0x1084210,0x1ef7bde,0x1f00000],
[0x3e0,0x7c00,0xf8000,0x210842,0x421084,0x842108,0x1084210,0x1ffffe0],
[0x3e0,0x7c00,0xf8000,0x210842,0x421084,0x842108,0x1ef7bde,0x1ffffe0],
[0x3e0,0x7c00,0xf8000,0x210842,0x421084,0x1084210,0x1ef7bde,0x1ffffe0],
[0x3e0,0x7c00,0xf8000,0x210842,0x842108,0x1084210,0x1ef7bde,0x1ffffe0],
[0x3e0,0x7c00,0xf8000,0x421084,0x842108,0x1084210,0x1ef7bde,0x1ffffe0],
[0x3e0,0x7c00,0xf8000,0x210842,0x421084,0x842108,0x1084210,0x1ef7bde,0x1ffffe0],
[0x3e0,0x7c00,0x210842,0x421084,0x842108,0x1084210,0x1f00000,0x1ffffe0],
[0x3e0,0xf8000,0x210842,0x421084,0x842108,0x1084210,0x1f00000,0x1ffffe0],
[0x7c00,0xf8000,0x210842,0x421084,0x842108,0x1084210,0x1f00000,0x1ffffe0],
[0x3e0,0x7c00,0xf8000,0x210842,0x421084,0x842108,0x1084210,0x1f00000,0x1ffffe0],
[0x3e0,0x7c00,0x210842,0x421084,0x842108,0x1ef7bde,0x1f00000,0x1ffffe0],
[0x3e0,0xf8000,0x210842,0x421084,0x842108,0x1ef7bde,0x1f00000,0x1ffffe0],
[0x7c00,0xf8000,0x210842,0x421084,0x842108,0x1ef7bde,0x1f00000,0x1ffffe0],
[0x3e0,0x7c00,0xf8000,0x210842,0x421084,0x842108,0x1ef7bde,0x1f00000,0x1ffffe0],
[0x3e0,0x7c00,0x210842,0x421084,0x1084210,0x1ef7bde,0x1f00000,0x1ffffe0],
[0x3e0,0xf8000,0x210842,0x421084,0x1084210,0x1ef7bde,0x1f00000,0x1ffffe0],
[0x7c00,0xf8000,0x210842,0x421084,0x1084210,0x1ef7bde,0x1f00000,0x1ffffe0],
[0x3e0,0x7c00,0xf8000,0x210842,0x421084,0x1084210,0x1ef7bde,0x1f00000,0x1ffffe0],
[0x3e0,0x7c00,0x210842,0x842108,0x1084210,0x1ef7bde,0x1f00000,0x1ffffe0],
[0x3e0,0xf8000,0x210842,0x842108,0x1084210,0x1ef7bde,0x1f00000,0x1ffffe0],
[0x7c00,0xf8000,0x210842,0x842108,0x1084210,0x1ef7bde,0x1f00000,0x1ffffe0],
[0x3e0,0x7c00,0xf8000,0x210842,0x842108,0x1084210,0x1ef7bde,0x1f00000,0x1ffffe0],
[0x3e0,0x7c00,0x421084,0x842108,0x1084210,0x1ef7bde,0x1f00000,0x1ffffe0],
[0x3e0,0xf8000,0x421084,0x842108,0x1084210,0x1ef7bde,0x1f00000,0x1ffffe0],
[0x7c00,0xf8000,0x421084,0x842108,0x1084210,0x1ef7bde,0x1f00000,0x1ffffe0],
[0x3e0,0x7c00,0xf8000,0x421084,0x842108,0x1084210,0x1ef7bde,0x1f00000,0x1ffffe0],
[0x3e0,0x7c00,0x210842,0x421084,0x842108,0x1084210,0x1ef7bde,0x1f00000,0x1ffffe0],
[0x3e0,0xf8000,0x210842,0x421084,0x842108,0x1084210,0x1ef7bde,0x1f00000,0x1ffffe0],
[0x7c00,0xf8000,0x210842,0x421084,0x842108,0x1084210,0x1ef7bde,0x1f00000,0x1ffffe0]
]

set_option maxRecDepth 85000 in
set_option maxHeartbeats 0 in
theorem rootsExact : SignedRootScan.roots = knownRoots := by decide +kernel
set_option maxRecDepth 85000 in
set_option maxHeartbeats 0 in
theorem rootsVerified : checkLinks (lookup vocabulary level8) knownRoots routes = true := by decide +kernel

theorem exclusion : SignedWindow.NoFreeEight := by
  intro w oriented valid
  obtain ⟨s,sub,proof⟩ := compress valid
  let stock := sortedStock canonicalInputs
  let ws := stock.filter (· ∈ s)
  have eq : ws.toFinset = s := by
    ext v
    simp only [ws, List.mem_toFinset, List.mem_filter, decide_eq_true_eq, and_iff_right_iff_imp]
    intro hv
    change v ∈ sortedStock canonicalInputs
    rw [←List.mem_toFinset,sortSet]
    exact sub hv
  have nd0 : stock.Nodup := by decide +kernel
  have nd := nd0.filter (· ∈ s)
  have run : live basicOps w 8 ws.toFinset := eq.symm ▸ proof
  have bound := live_card run
  rw [List.toFinset_card_of_nodup nd] at bound
  have member : ws ∈ SignedRootScan.roots := by
    apply List.mem_filter.mpr
    refine ⟨List.mem_sublists.mpr (List.filter_sublist ..), ?_⟩
    simp only [Bool.and_eq_true, decide_eq_true_eq]
    exact ⟨⟨show ws.length ≤ 9 from bound, cuts_full oriented run⟩, show ws.Nodup from nd⟩
  rw [rootsExact] at member
  exact linkSound 8 (lookup vocabulary level8) sound8 knownRoots routes rootsVerified ws member w oriented run

end SignedFinish

namespace ChargedChains
open SignedBasis

def binary (d : Bool) (a b : W) : W := if d then a ||| b else a &&& b

def live (g : W) : Nat → Bool → Finset W → Prop
  | 0, _, stock => stock = {g}
  | k+1, left, stock => live g k left stock ∨
    (∃ (a b : W) (r : Finset W) (d : Bool), a ≠ b ∧ stock = insert a (insert b r) ∧
      binary d a b ∉ stock ∧ live g k left (insert (binary d a b) r)) ∨
    (left = true ∧ ∃ (a : W) (r : Finset W), stock = insert a r ∧ ~~~a ∉ stock ∧
      live g k false (insert (~~~a) r))

def WordLE (p n : Fin 25) (w : W) : Prop := w.getLsbD p.val = true → w.getLsbD n.val = true

def StockLE (p n : Fin 25) (s : Finset W) : Prop := ∀ w ∈ s, WordLE p n w

theorem binaryLE (d : Bool) (p n : Fin 25) {a b : W}
    (ha : WordLE p n a) (hb : WordLE p n b) : WordLE p n (binary d a b) := by
  cases d <;> simp only [binary, Bool.false_eq_true, ite_false, ite_true, WordLE,
    BitVec.getLsbD_and, BitVec.getLsbD_or] at *
  · intro h
    rcases Bool.and_eq_true_iff.mp h with ⟨ap,bp⟩
    exact Bool.and_eq_true_iff.mpr ⟨ha ap,hb bp⟩
  · intro h
    rcases Bool.or_eq_true_iff.mp h with ap|bp
    · exact Bool.or_eq_true_iff.mpr (.inl (ha ap))
    · exact Bool.or_eq_true_iff.mpr (.inr (hb bp))

theorem stepOrder (d : Bool) (p n : Fin 25) {a b : W} {r : Finset W}
    (h : StockLE p n (insert a (insert b r))) : StockLE p n (insert (binary d a b) r) := by
  intro w hw
  rcases Finset.mem_insert.mp hw with rfl|hm
  · exact binaryLE d p n (h _ (by simp)) (h _ (by simp))
  · exact h _ (by simp [hm])

theorem unaryOrder (p n : Fin 25) {a : W} {r : Finset W}
    (h : StockLE p n (insert a r)) (ha : WordLE p n (~~~a)) : StockLE p n (insert (~~~a) r) := by
  intro w hw
  rcases Finset.mem_insert.mp hw with rfl|hm
  · exact ha
  · exact h _ (by simp [hm])

theorem monotoneLive {g : W} {k : Nat} {stock : Finset W}
    (h : live g k false stock) (p n : Fin 25) (ord : StockLE p n stock) : WordLE p n g := by
  induction k generalizing stock with
  | zero =>
    change stock = {g} at h
    exact ord _ (by simp [h])
  | succ k ih =>
    rcases h with skip|⟨a,b,r,d,ne,rfl,fresh,tail⟩|⟨bad,_⟩
    · exact ih skip ord
    · exact ih tail (stepOrder d p n ord)
    · simp at bad

theorem oneNotLive {g : W} {k : Nat} {stock : Finset W}
    (h : live g k true stock) (p1 n1 p2 n2 : Fin 25)
    (o1 : StockLE p1 n1 stock) (o2 : StockLE n1 p2 stock) (o3 : StockLE p2 n2 stock) :
    WordLE p1 n1 g ∨ WordLE p2 n2 g := by
  induction k generalizing stock with
  | zero =>
    change stock = {g} at h
    exact .inl (o1 _ (by simp [h]))
  | succ k ih =>
    rcases h with skip|⟨a,b,r,d,ne,rfl,fresh,tail⟩|⟨_,a,r,rfl,fresh,tail⟩
    · exact ih skip o1 o2 o3
    · exact ih tail (stepOrder d p1 n1 o1) (stepOrder d n1 p2 o2) (stepOrder d p2 n2 o3)
    · cases hbit : a.getLsbD n1.val
      · have ok : WordLE p1 n1 (~~~a) := by
          intro _
          rw [BitVec.getLsbD_not,hbit]
          simp [n1.isLt]
        exact .inl (monotoneLive tail p1 n1 (unaryOrder p1 n1 o1 ok))
      · have hp2 := o2 a (by simp) hbit
        have ok : WordLE p2 n2 (~~~a) := by
          intro h
          rw [BitVec.getLsbD_not,hp2] at h
          simp at h
        exact .inr (monotoneLive tail p2 n2 (unaryOrder p2 n2 o3 ok))

theorem liveCard {g : W} {k : Nat} {left : Bool} {stock : Finset W}
    (h : live g k left stock) : stock.card ≤ k + 1 := by
  induction k generalizing left stock with
  | zero =>
    change stock = {g} at h
    simp [h]
  | succ k ih =>
    rcases h with skip|⟨a,b,r,d,ne,rfl,fresh,tail⟩|⟨_,a,r,rfl,fresh,tail⟩
    · have size := ih skip; omega
    · have nr : binary d a b ∉ r := fun hm => fresh (by simp [hm])
      have size := ih tail
      rw [Finset.card_insert_of_notMem nr] at size
      have ca := Finset.card_insert_le a (insert b r)
      have cb := Finset.card_insert_le b r
      omega
    · have nr : ~~~a ∉ r := fun hm => fresh (by simp [hm])
      have size := ih tail
      rw [Finset.card_insert_of_notMem nr] at size
      have ca := Finset.card_insert_le a r
      omega

end ChargedChains

namespace ChargedChains
open SignedBasis

def build (g : W) : Nat → Bool → Finset W → Prop
  | 0, _, stock => g ∈ stock
  | k+1, left, stock => build g k left stock ∨
    (∃ a ∈ stock, ∃ b ∈ stock, ∃ d, a ≠ b ∧ build g k left (insert (binary d a b) stock)) ∨
    (left = true ∧ ∃ a ∈ stock, build g k false (insert (~~~a) stock))

theorem widenBuild {g : W} {k : Nat} {s : Finset W} (h : build g k false s) :
    build g k true s := by
  induction k generalizing s with
  | zero => exact h
  | succ k ih =>
    rcases h with skip|⟨a,ha,b,hb,d,ne,tail⟩|⟨bad,_⟩
    · exact .inl (ih skip)
    · exact .inr (.inl ⟨a,ha,b,hb,d,ne,ih tail⟩)
    · simp at bad

theorem widenLive {g : W} {k : Nat} {s : Finset W} (h : live g k false s) :
    live g k true s := by
  induction k generalizing s with
  | zero => exact h
  | succ k ih =>
    rcases h with skip|⟨a,b,r,d,ne,eq,fresh,tail⟩|⟨bad,_⟩
    · exact .inl (ih skip)
    · exact .inr (.inl ⟨a,b,r,d,ne,eq,fresh,ih tail⟩)
    · simp at bad

theorem freshStock {z : W} {used stock : Finset W}
    (sub : used ⊆ insert z stock) (needed : ¬ used ⊆ stock) :
    z ∈ used ∧ z ∉ stock ∧ used.erase z ⊆ stock := by
  have usedZ : z ∈ used := by
    by_contra absent
    apply needed
    intro u hu
    exact (Finset.mem_insert.mp (sub hu)).resolve_left (fun e => absent (e ▸ hu))
  have fresh : z ∉ stock := by
    intro old
    exact needed ((Finset.insert_eq_of_mem old) ▸ sub)
  refine ⟨usedZ,fresh,?_⟩
  intro u hu
  exact (Finset.mem_insert.mp (sub (Finset.mem_erase.mp hu).2)).resolve_left
    (Finset.mem_erase.mp hu).1

theorem extract {g : W} {k : Nat} {left : Bool} {s : Finset W}
    (h : build g k left s) : ∃ used ⊆ s, live g k left used := by
  induction k generalizing left s with
  | zero =>
    exact ⟨{g},Finset.singleton_subset_iff.mpr h,rfl⟩
  | succ k ih =>
    rcases h with skip|⟨a,ha,b,hb,d,ne,tail⟩|⟨rfl,a,ha,tail⟩
    · obtain ⟨used,sub,run⟩ := ih skip
      exact ⟨used,sub,.inl run⟩
    · obtain ⟨used,sub,run⟩ := ih tail
      by_cases small : used ⊆ s
      · exact ⟨used,small,.inl run⟩
      · let z := binary d a b
        obtain ⟨hit,fresh,rest⟩ := freshStock sub small
        let relevant := insert a (insert b (used.erase z))
        have hsub : relevant ⊆ s := Finset.insert_subset ha (Finset.insert_subset hb rest)
        refine ⟨relevant,hsub,.inr (.inl ⟨a,b,used.erase z,d,ne,rfl,fun h => fresh (hsub h),?_⟩)⟩
        exact (Finset.insert_erase hit).symm ▸ run
    · obtain ⟨used,sub,run⟩ := ih tail
      by_cases small : used ⊆ s
      · exact ⟨used,small,.inl (widenLive run)⟩
      · let z := ~~~a
        obtain ⟨hit,fresh,rest⟩ := freshStock sub small
        let relevant := insert a (used.erase z)
        have hsub : relevant ⊆ s := Finset.insert_subset ha rest
        refine ⟨relevant,hsub,.inr (.inr ⟨rfl,a,used.erase z,rfl,fun h => fresh (hsub h),?_⟩)⟩
        exact (Finset.insert_erase hit).symm ▸ run

theorem growLive {g : W} {k l : Nat} {flag : Bool} {s : Finset W}
    (h : live g k flag s) (bound : k ≤ l) : live g l flag s := by
  induction bound with
  | refl => exact h
  | step _ ih => exact .inl ih

end ChargedChains

namespace ChargedChains
open SignedBasis

theorem saturate {g : W} {k : Nat} {s : Finset W}
    (h : live g k true s) (full : s.card = k + 1) : live g k false s := by
  induction k generalizing s with
  | zero => exact h
  | succ k ih =>
    rcases h with skip|⟨a,b,r,d,ne,rfl,fresh,tail⟩|⟨_,a,r,rfl,fresh,tail⟩
    · have size := liveCard skip
      omega
    · have nr : binary d a b ∉ r := fun hm => fresh (by simp [hm])
      have size := liveCard tail
      have ca := Finset.card_insert_le a (insert b r)
      have cb := Finset.card_insert_le b r
      rw [Finset.card_insert_of_notMem nr] at size
      have tight : (insert (binary d a b) r).card = k + 1 := by
        rw [Finset.card_insert_of_notMem nr]
        omega
      exact .inr (.inl ⟨a,b,r,d,ne,rfl,fresh,ih tail tight⟩)
    · have nr : ~~~a ∉ r := fun hm => fresh (by simp [hm])
      have size := liveCard tail
      rw [Finset.card_insert_of_notMem nr] at size
      have ca := Finset.card_insert_le a r
      omega

theorem tightOrder {g : W} {k : Nat} {stock : Finset W}
    (run : live g k true stock) (full : stock.card = k + 1) (p n : Fin 25)
    (ord : StockLE p n stock) : WordLE p n g :=
  monotoneLive (saturate run full) p n ord

end ChargedChains

namespace ChargedCompile
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity
  SignedBasis ChargedChains SignedWindow
abbrev V := W

def holds (av : Finset V) (z : V) : Prop := z = 0 ∨ z = ~~~0 ∨ z ∈ av
def reaches (av : Finset V) (z : V) : Prop :=
  holds av z ∨ ∃ a ∈ av, ∃ b ∈ av, ∃ d : Bool, a ≠ b ∧ z = binary d a b

theorem andReach {av : Finset V} {a b : V} (ha : holds av a) (hb : holds av b) :
    reaches av (a &&& b) := by
  rcases ha with rfl | rfl | ha
  · rw [show (0 : V) &&& b = 0 from BitVec.zero_and]; exact .inl (.inl rfl)
  · rw [show (~~~(0 : V)) &&& b = b from BitVec.allOnes_and]; exact .inl hb
  rcases hb with rfl | rfl | hb
  · rw [show a &&& (0 : V) = 0 from BitVec.and_zero]; exact .inl (.inl rfl)
  · rw [show a &&& ~~~(0 : V) = a from BitVec.and_allOnes]; exact .inl (.inr (.inr ha))
  by_cases eq : a = b
  · subst b
    rw [BitVec.and_self]
    exact .inl (.inr (.inr ha))
  · by_cases h0 : a &&& b = 0
    · exact .inl (.inl h0)
    by_cases h1 : a &&& b = ~~~0
    · exact .inl (.inr (.inl h1))
    exact .inr ⟨a,ha,b,hb,false,eq,rfl⟩

theorem orReach {av : Finset V} {a b : V} (ha : holds av a) (hb : holds av b) :
    reaches av (a ||| b) := by
  rcases ha with rfl | rfl | ha
  · rw [show (0 : V) ||| b = b from BitVec.zero_or]; exact .inl hb
  · rw [show (~~~(0 : V)) ||| b = ~~~(0 : V) from BitVec.allOnes_or]; exact .inl (.inr (.inl rfl))
  rcases hb with rfl | rfl | hb
  · rw [show a ||| (0 : V) = a from BitVec.or_zero]; exact .inl (.inr (.inr ha))
  · rw [show a ||| ~~~(0 : V) = ~~~(0 : V) from BitVec.or_allOnes]; exact .inl (.inr (.inl rfl))
  by_cases eq : a = b
  · subst b
    rw [BitVec.or_self]
    exact .inl (.inr (.inr ha))
  · by_cases h0 : a ||| b = 0
    · exact .inl (.inl h0)
    by_cases h1 : a ||| b = ~~~0
    · exact .inl (.inr (.inl h1))
    exact .inr ⟨a,ha,b,hb,true,eq,rfl⟩

private def bit (k : Fin 25) (z : V) : Bool := z[k.val]
private def step (w : List Bool) (g : Gate) : List Bool :=
  w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)]

set_option maxRecDepth 100000 in
private theorem read_bit (w : List V) (i : ℕ) (k : Fin 25) :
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
theorem action_spec (w : List V) (g : Gate) (hg : legal g) (k : Fin 25) :
    step (w.map (bit k)) g = (w ++ [action w g]).map (bit k) := by
  obtain ⟨op,args⟩ := g
  obtain ⟨hop,cap⟩ := hg
  change op = .and ∨ op = .or ∨ op = .not at hop
  change args.length ≤ 2 at cap
  rcases args with _|⟨i,_|⟨j,_|⟨u,tail⟩⟩⟩ <;> simp at cap
  all_goals have bit0 : (0 : V)[k.val] = false := by change (0#49)[k.val] = false; simp
  all_goals rcases hop with rfl|rfl|rfl <;>
    simp only [step, List.map_cons,List.map_nil,read_bit,List.map_append] <;>
    simp only [action, GateOp.eval, List.foldr_cons,List.foldr_nil,List.head?_cons,List.head?_nil,
      List.headD_cons,List.headD_nil,Option.map_some,Option.map_none,Option.getD_some,Option.getD_none,
      List.all_cons,List.all_nil,List.any_cons,List.any_nil,List.map_cons,List.map_nil,id_eq,
      Bool.and_true,Bool.or_false, bit,BitVec.getElem_and,BitVec.getElem_or,BitVec.getElem_not,
      bit0,Bool.not_false]

set_option maxRecDepth 100000 in
theorem available_read {av : Finset V} {w : List V} (hw : ∀ u ∈ w, holds av u) (i : ℕ) :
    holds av (w.getD i 0) := by
  by_cases h : i < w.length
  · exact hw _ (by simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h])
  · rw [List.getD_eq_default _ _ (Nat.le_of_not_gt h)]
    exact .inl rfl

def allowed (g : Gate) : Prop := (g.op = .and ∨ g.op = .or) ∧ g.inputs.length ≤ 2

theorem widen {g : Gate} (h : allowed g) : legal g :=
  ⟨h.1.imp_right Or.inl, h.2⟩

theorem gateReach (w : List V) (av : Finset V) (hw : ∀ u ∈ w, holds av u)
    (g : Gate) (hg : allowed g) : reaches av (action w g) := by
  obtain ⟨op,args⟩ := g
  obtain ⟨hop,cap⟩ := hg
  change op = .and ∨ op = .or at hop
  change args.length ≤ 2 at cap
  rcases args with _|⟨i,_|⟨j,_|⟨u,tail⟩⟩⟩ <;> simp at cap
  all_goals rcases hop with rfl|rfl <;> simp only [action,List.map_nil,List.map_cons,List.foldr_nil,List.foldr_cons,
    show ∀ x : V, x ||| (0 : V) = x from fun x => BitVec.or_zero,
    show ∀ x : V, x &&& ~~~0 = x from fun x => BitVec.and_allOnes]
  all_goals first
    | exact .inl (.inl rfl)
    | exact .inl (.inr (.inl rfl))
    | exact .inl (available_read hw _)
    | exact andReach (available_read hw _) (available_read hw _)
    | exact orReach (available_read hw _) (available_read hw _)

theorem holdsMono {av bv : Finset W} (sub : av ⊆ bv) {z : W} :
    holds av z → holds bv z := fun h => h.imp_right (fun h => h.imp_right (fun h => sub h))

theorem invertGate (w : List W) (av : Finset W) (hw : ∀ u ∈ w, holds av u)
    (g : Gate) (gn : g.op = .not) :
    holds av (action w g) ∨ ∃ a ∈ av, action w g = ~~~a := by
  rcases g with ⟨op,args⟩
  change op = .not at gn
  subst op
  cases args with
  | nil => exact .inl (.inr (.inl rfl))
  | cons n ns =>
    change holds av (~~~(w.getD n 0)) ∨ ∃ a ∈ av, ~~~(w.getD n 0) = ~~~a
    rcases available_read hw n with zero|ones|mem
    · exact .inl (.inr (.inl (by rw [zero])))
    · exact .inl (.inl (by rw [ones,BitVec.not_not]))
    · exact .inr ⟨_,mem,rfl⟩

theorem isNot {g : Gate} (h : SignedCompile.isBinary g = false) : g.op = .not := by
  cases g with
  | mk op args =>
    cases op <;> simp_all [SignedCompile.isBinary]

theorem isMono {g : Gate} (ok : legal g) (mono : SignedCompile.isBinary g = true) :
    allowed g := by
  obtain ⟨legal,size⟩ := ok
  refine ⟨?_,size⟩
  rcases legal with andG|orG|notG
  · exact .inl andG
  · exact .inr orG
  · simp [SignedCompile.isBinary,notG] at mono

set_option maxRecDepth 90000 in
theorem compile (gs : List Gate) (out : Nat) (hg : ∀ g ∈ gs, legal g)
    (w : List W) (av : Finset W) (hw : ∀ u ∈ w, holds av u)
    (he : ∀ k, (gs.foldl step (w.map (bit k))).getD out false = bit k (~~~goal))
    (flag : Bool) (cap : countNot gs ≤ flag.toNat) :
    build (~~~goal) gs.length flag av := by
  induction gs generalizing w av flag with
  | nil =>
    have hv : w.getD out 0 = ~~~goal := by
      apply BitVec.eq_of_getElem_eq
      intro i hi
      simpa only [List.foldl_nil, read_bit, bit] using he ⟨i,hi⟩
    have h := hv ▸ available_read hw out
    rcases h with zero|ones|here
    · exact False.elim ((by decide : ~~~goal ≠ 0) zero)
    · exact False.elim ((by decide : ~~~goal ≠ ~~~0) ones)
    · exact here
  | cons g gs ih =>
    let z := action w g
    have stepOK := action_spec w g (hg g (by simp))
    have nextEval : ∀ k, (gs.foldl step ((w ++ [z]).map (bit k))).getD out false = bit k (~~~goal) := by
      intro k; simpa only [List.foldl_cons, stepOK] using he k
    have tail := ih (fun t ht => hg t (by simp [ht])) (w ++ [z])
    have cont (flag : Bool) (small : countNot gs ≤ flag.toNat) (A : Finset W)
        (hold : ∀ u ∈ w, holds A u) (new : holds A z) :=
      tail A (by
        intro u hu
        rcases List.mem_append.mp hu with hu|hu
        · exact hold u hu
        · exact (List.mem_singleton.mp hu) ▸ new) nextEval flag small
    have enlarged : ∀ u ∈ w, holds (insert z av) u := fun _ hu =>
      holdsMono (Finset.subset_insert _ _) (hw _ hu)
    have new : holds (insert z av) z := .inr (.inr (Finset.mem_insert_self ..))
    cases kind : SignedCompile.isBinary g
    · have stepCnt : countNot (g :: gs) = countNot gs + 1 := by simp [countNot,kind]
      have flagT : flag = true := by
        cases flag <;> simp_all
      subst flag
      have capTail : countNot gs ≤ false.toNat := by simp at cap ⊢; omega
      rcases invertGate w av hw g (isNot kind) with old|⟨a,ha,eq⟩
      · exact .inl (widenBuild (cont false capTail av hw old))
      · exact .inr (.inr ⟨rfl,a,ha,eq ▸ cont false capTail (insert z av) enlarged new⟩)
    · have capTail : countNot gs ≤ flag.toNat := by simpa [countNot,kind] using cap
      rcases gateReach w av hw g (isMono (hg _ (by simp)) kind) with old|⟨a,ha,b,hb,d,ne,eq⟩
      · exact .inl (cont flag capTail av hw old)
      · exact .inr (.inl ⟨a,ha,b,hb,d,ne,eq ▸ cont flag capTail (insert z av) enlarged new⟩)

theorem circuitLive (C : Circuit) (hC : FanInTwo C) (works : PEqualNP.Represents.Represents relation C)
    (few : countNot C.gates ≤ 1) :
    ∃ stock ⊆ inputs.toFinset, live (~~~goal) C.size true stock := by
  apply extract
  apply compile C.gates C.output hC inputs inputs.toFinset
  · intro w hm
    exact .inr (.inr (List.mem_toFinset.mpr hm))
  · intro i
    change C.eval (inputs.map (bit i)) = bit i (~~~goal)
    have eq : inputs.map (bit i) = PEqualNP.Represents.oneEach
      (SignedCompile.row i) (SignedCompile.column i) := (SignedCompile.samples i).1
    have tar : bit i (~~~goal) = relation (SignedCompile.row i) (SignedCompile.column i) :=
      (SignedCompile.samples i).2
    rw [eq,tar]
    exact works _ _
  · exact few

end ChargedCompile

namespace ChargedChains
open SignedBasis

def Agrees (p n : Fin 25) (w : W) : Prop :=
  w.getLsbD p.val = w.getLsbD n.val

def OnlyDiff (s : Finset W) (a : W) (p n : Fin 25) : Prop :=
  ∀ w ∈ s, w ≠ a → Agrees p n w

theorem agreesLE {p n : Fin 25} {w : W} (h : Agrees p n w) : WordLE p n w := by
  intro hp
  exact h.symm.trans hp

theorem diffOfLive {g : W} {k : Nat} {s : Finset W} {a : W} {p n : Fin 25}
    (h : live g k true s) (pos : g.getLsbD p.val = true) (neg : g.getLsbD n.val = false)
    (only : OnlyDiff s a p n) : ¬ Agrees p n a := by
  intro eq
  have eqs (w : W) (hw : w ∈ s) : Agrees p n w := by
    by_cases he : w = a
    · simpa [he] using eq
    · exact only w hw he
  have f : StockLE p n s := fun w hw => agreesLE (eqs w hw)
  have b : StockLE n p s := fun w hw => agreesLE (Eq.symm (eqs w hw))
  rcases oneNotLive h p n p n f b f with hf | hf <;> exact Bool.noConfusion (neg.symm.trans (hf pos))

theorem onlyOrder {s : Finset W} {a : W} {p n : Fin 25}
    (only : OnlyDiff s a p n) (h : WordLE p n a) : StockLE p n s := by
  intro w hw
  by_cases eq : w = a
  · simpa [eq] using h
  · exact agreesLE (only w hw eq)

theorem agreesBinary {p n : Fin 25} {a b : W} (d : Bool)
    (ha : Agrees p n a) (hb : Agrees p n b) : Agrees p n (binary d a b) := by
  cases d <;> simp [Agrees, binary, BitVec.getLsbD_and, BitVec.getLsbD_or] at *
  · rw [ha, hb]
  · rw [ha, hb]

theorem agreesNot {p n : Fin 25} {a : W} (ha : Agrees p n a) : Agrees p n (~~~a) := by
  simp only [Agrees, BitVec.getLsbD_not, p.isLt, n.isLt, decide_true, Bool.true_and] at *
  rw [ha]

theorem conflicts {g : W} {k : Nat} {s : Finset W}
    (h : live g k true s) (tight : s.card = k) (a : W)
    (p n q m : Fin 25)
    (pos : g.getLsbD p.val = true) (neg : g.getLsbD n.val = false)
    (pos' : g.getLsbD q.val = true) (neg' : g.getLsbD m.val = false)
    (only : OnlyDiff s a p n) (only' : OnlyDiff s a q m)
    (hf : WordLE n p a) (hb : WordLE q m a) : False := by
  induction k generalizing s a with
  | zero =>
    change s = {g} at h
    simp [h] at tight
  | succ k ih =>
    have ordered := onlyOrder only' hb
    have impossible : ¬ WordLE q m g := fun h => Bool.noConfusion (neg'.symm.trans (h pos'))
    rcases h with skip | ⟨b,c,r,d,ne,rfl,fresh,tail⟩ | ⟨_,b,r,rfl,fresh,tail⟩
    · exact impossible (tightOrder skip tight q m ordered)
    · let z := binary d b c
      have nz : z ∉ r := fun hm => fresh (by simp [z, hm])
      have card := liveCard tail
      have rb := Finset.card_insert_le b (insert c r)
      have rc := Finset.card_insert_le c r
      have ncard : (insert z r).card = r.card + 1 := Finset.card_insert_of_notMem nz
      change (insert z r).card ≤ k + 1 at card
      have split : (insert z r).card = k ∨ (insert z r).card = k+1 := by omega
      rcases split with remain | full
      · have rc' : c ∉ r := by
          intro hcr
          rw [Finset.insert_eq_of_mem hcr] at tight
          have bound := Finset.card_insert_le b r
          omega
        have rb' : b ∉ r := by
          intro hbr
          have hbc : b ∈ insert c r := by simp [hbr]
          rw [Finset.insert_eq_of_mem hbc] at tight
          omega
        by_cases affected : a = b ∨ a = c
        · have ar : a ∉ r := by rcases affected with rfl | rfl <;> assumption
          have repl (i j : Fin 25) (o : OnlyDiff (insert b (insert c r)) a i j) :
              OnlyDiff (insert z r) z i j := by
            intro w hw wn
            have wr := (Finset.mem_insert.mp hw).resolve_left wn
            exact o w (by simp [wr]) (fun he => ar (he ▸ wr))
          have reverse : OnlyDiff (insert b (insert c r)) a n p :=
            fun w hw hn => Eq.symm (only w hw hn)
          have forward := stepOrder d n p (onlyOrder reverse hf) z (by simp [z])
          have backward := stepOrder d q m ordered z (by simp [z])
          exact ih tail remain z (repl p n only) (repl q m only') forward backward
        · have keep (i j : Fin 25) (o : OnlyDiff (insert b (insert c r)) a i j) :
              OnlyDiff (insert z r) a i j := by
            intro w hw wn
            rcases Finset.mem_insert.mp hw with rfl | hr
            · exact agreesBinary d
                (o b (by simp) (Ne.symm (fun ea => affected (.inl ea))))
                (o c (by simp) (Ne.symm (fun ea => affected (.inr ea))))
            · exact o w (by simp [hr]) wn
          exact ih tail remain a (keep p n only) (keep q m only') hf hb
      · exact impossible (tightOrder tail full q m (stepOrder d q m ordered))
    · by_cases he : b = a
      · subst a
        have order : WordLE p n (~~~b) := by
          intro hp
          have hnb : b.getLsbD n.val = false := by
            cases v : b.getLsbD n.val
            · rfl
            · have bp := hf v
              simp only [BitVec.getLsbD_not, bp, Bool.not_true, Bool.and_false, Bool.false_eq_true] at hp
          simp only [BitVec.getLsbD_not, n.isLt, decide_true, hnb, Bool.not_false, Bool.and_self]
        have rem : StockLE p n r := by
          intro w hw
          by_cases eq : w = b
          · subst w
            have fresh' : ~~~b ∉ r := fun hm => fresh (by simp [hm])
            have size := liveCard tail
            rw [Finset.card_insert_of_notMem fresh'] at size
            rw [Finset.insert_eq_of_mem hw] at tight
            omega
          · exact agreesLE (only w (by simp [hw]) eq)
        exact ((fun h => Bool.noConfusion (neg.symm.trans (h pos))) : ¬ WordLE p n g)
          (monotoneLive tail p n (fun w hw => by
            rcases Finset.mem_insert.mp hw with rfl | wr
            · exact order
            · exact rem w wr))
      · exact impossible
          (monotoneLive tail q m (unaryOrder q m ordered
            (agreesLE (agreesNot (only' b (by simp) he)))))

end ChargedChains

namespace ChargedChains
open SignedBasis

def cover (reverse : Bool) (n : Fin 25) (s : List W) : W :=
  s.foldr (fun w acc =>
    (if w.getLsbD n.val = reverse then (if reverse then ~~~w else w) else 0) ||| acc) 0

def ordered (s : List W) (p n : Fin 25) : Bool := !(cover false n s).getLsbD p.val

theorem coverSpec (reverse : Bool) (n p : Fin 25) (s : List W) :
    (cover reverse n s).getLsbD p.val = true ↔
    ∃ w ∈ s, w.getLsbD n.val = reverse ∧ w.getLsbD p.val = !reverse := by
  induction s with
  | nil => simp [cover]
  | cons w s ih =>
    change ((if w.getLsbD n.val = reverse then (if reverse then ~~~w else w) else 0) |||
      cover reverse n s).getLsbD p.val = true ↔ _
    cases reverse <;> cases hn : w.getLsbD n.val <;> cases hp : w.getLsbD p.val <;>
      simp only [BitVec.getLsbD_or, BitVec.getLsbD_not, BitVec.getLsbD_zero, hn, hp,
        p.isLt, decide_true, Bool.true_and, Bool.false_and, Bool.not_false, Bool.not_true,
        Bool.false_or, Bool.true_or, List.mem_cons, Bool.or_eq_true, ↓reduceIte,
        Bool.false_eq_true, Bool.true_eq_false, ↓reduceDIte, ih] <;>
      grind

theorem orderedSpec (s : List W) (p n : Fin 25) :
    ordered s p n = true ↔ StockLE p n s.toFinset := by
  simp only [ordered, Bool.not_eq_true']
  rw [← Bool.not_eq_true, coverSpec]
  simp only [Bool.not_false, not_exists, List.mem_toFinset, StockLE, WordLE]
  constructor
  · intro h w hw hp
    cases hv : w.getLsbD n.val
    · exact False.elim (h w ⟨hw,hv,hp⟩)
    · rfl
  · intro h w hw
    exact Bool.noConfusion (hw.2.1.symm.trans (h w hw.1 hw.2.2))

def required : W := ~~~goal

def missing (s : List W) (n : Fin 25) : W := required &&& ~~~(cover false n s)

def omissions (s : List W) : W :=
  negativeRows.foldr (fun n acc => missing s n ||| acc) 0

def passes (left : Bool) (k : Nat) (s : List W) : Bool :=
  let allMissing := omissions s
  if !left || s.length == k + 1 then
    allMissing == 0
  else
    negativeRows.all fun n =>
      (missing s n == 0) || ((allMissing &&& cover true n s) == allMissing)

theorem missingSpec (s : List W) (p n : Fin 25) :
    (missing s n).getLsbD p.val = true ↔
      required.getLsbD p.val = true ∧ StockLE p n s.toFinset := by
  simp only [missing, BitVec.getLsbD_and, BitVec.getLsbD_not, p.isLt, decide_true, Bool.true_and,
    Bool.and_eq_true]
  exact and_congr_right (fun _ => orderedSpec s p n)

theorem omissionsSpec (s : List W) (p : Fin 25) :
    (omissions s).getLsbD p.val = true ↔
      ∃ n ∈ negativeRows, required.getLsbD p.val = true ∧ StockLE p n s.toFinset := by
  have step (ns : List (Fin 25)) :
      (ns.foldr (fun n acc => missing s n ||| acc) 0 : W).getLsbD p.val = true ↔
        ∃ n ∈ ns, required.getLsbD p.val = true ∧ StockLE p n s.toFinset := by
    induction ns with
    | nil => simp
    | cons n ns ih =>
      simp only [List.foldr_cons, BitVec.getLsbD_or, Bool.or_eq_true, missingSpec, ih]
      grind
  exact step negativeRows

theorem coveredByReverse (s : List W) (p n : Fin 25) :
    (cover true n s).getLsbD p.val = false ↔ StockLE n p s.toFinset := by
  rw [← Bool.not_eq_true, coverSpec]
  simp only [Bool.not_true, not_exists, List.mem_toFinset, StockLE, WordLE]
  constructor
  · intro h w hw hn
    cases hv : w.getLsbD p.val
    · exact False.elim (h w ⟨hw,hn,hv⟩)
    · rfl
  · intro h w hw
    exact Bool.noConfusion (hw.2.2.symm.trans (h w hw.1 hw.2.1))

theorem rowNegative (n : Fin 25) (hn : n ∈ negativeRows) :
    required.getLsbD n.val = false := by
  have bit := List.all_eq_true.mp negativesCorrect n hn
  simpa only [required, BitVec.getLsbD_eq_getElem n.isLt, Bool.not_eq_true'] using bit

theorem noDrop {p n : Fin 25} (p1 : required.getLsbD p.val = true)
    (n0 : required.getLsbD n.val = false) : ¬ WordLE p n required :=
  fun h => Bool.noConfusion (n0.symm.trans (h p1))

theorem passesSound {left : Bool} {k : Nat} {s : List W} (nd : s.Nodup)
    (run : live required k left s.toFinset) : passes left k s = true := by
  have pure (h : live required k false s.toFinset) : omissions s = 0 := by
    apply BitVec.eq_of_getLsbD_eq
    intro i hi
    have zero : (0 : W).getLsbD i = false := by
      change (0#25).getLsbD i = false
      exact BitVec.getLsbD_zero
    rw [zero]
    by_contra v
    have v' : (omissions s).getLsbD i = true := Bool.eq_true_of_not_eq_false v
    obtain ⟨n,hn,pp,ord⟩ := (omissionsSpec s ⟨i,hi⟩).mp v'
    exact noDrop pp (rowNegative n hn) (monotoneLive h ⟨i,hi⟩ n ord)
  cases left
  · simpa only [passes, Bool.not_false, Bool.true_or, ite_true, beq_iff_eq] using pure run
  · unfold passes
    simp only [Bool.not_true, Bool.false_or, beq_iff_eq]
    split
    next full =>
      have card : s.toFinset.card = k + 1 := by
        rw [List.toFinset_card_of_nodup nd]
        exact full
      exact beq_iff_eq.mpr (pure (saturate run card))
    next _ =>
      apply List.all_eq_true.mpr
      intro n hn
      by_cases empty : missing s n = 0
      · simp only [empty, beq_self_eq_true, Bool.true_or]
      · rw [show (missing s n == 0) = false from Bool.eq_false_of_not_eq_true (fun h => empty (beq_iff_eq.mp h)), Bool.false_or]
        apply beq_iff_eq.mpr
        have someBit : ∃ i : Fin 25, (missing s n).getLsbD i.val = true := by
          by_contra! h
          apply empty
          apply BitVec.eq_of_getLsbD_eq
          intro i hi
          have zero : (0 : W).getLsbD i = false := by
            change (0#25).getLsbD i = false
            exact BitVec.getLsbD_zero
          rw [zero]
          exact Bool.eq_false_of_not_eq_true (h ⟨i,hi⟩)
        obtain ⟨q,hq⟩ := someBit
        obtain ⟨qpos,qord⟩ := (missingSpec s q n).mp hq
        apply BitVec.eq_of_getLsbD_eq
        intro i hi
        rw [BitVec.getLsbD_and]
        cases occ : (omissions s).getLsbD i
        · rfl
        · change (true && (cover true n s).getLsbD i) = true
          simp only [Bool.true_and]
          by_contra back
          let p : Fin 25 := ⟨i,hi⟩
          obtain ⟨m,hm,ppos,pord⟩ := (omissionsSpec s p).mp occ
          have cross := (coveredByReverse s p n).mp (Bool.eq_false_of_not_eq_true back)
          rcases oneNotLive run q n p m qord cross pord with oq | op
          · exact noDrop qpos (rowNegative n hn) oq
          · exact noDrop ppos (rowNegative m hm) op

end ChargedChains

namespace ChargedChains
open SignedBasis

def uncovered (s : List W) (n : Fin 25) : W := required &&& ~~~(scan s n)

def unique (s : List W) (a : W) (orient : Bool) : Bool :=
  negativeRows.any fun n =>
    (a.getLsbD n.val == orient) &&
    ((uncovered (s.erase a) n &&& (if orient then ~~~a else a)) != 0)

def conflicted (s : List W) : Bool := s.any fun a => unique s a false && unique s a true

theorem uniqueWitness (s : List W) (a : W) (orient : Bool)
    (test : unique s a orient = true) :
    ∃ p n : Fin 25, required.getLsbD p.val = true ∧ required.getLsbD n.val = false ∧
      OnlyDiff s.toFinset a p n ∧ a.getLsbD n.val = orient ∧
      a.getLsbD p.val = !orient := by
  obtain ⟨n, hn, nt⟩ := List.any_eq_true.mp test
  obtain ⟨v, nonzero⟩ := Bool.and_eq_true_iff.mp nt
  have nz : (uncovered (s.erase a) n &&& (if orient then ~~~a else a)) ≠ 0 :=
    fun h => by simp [h] at nonzero
  have someBit : ∃ p : Fin 25,
      (uncovered (s.erase a) n &&& (if orient then ~~~a else a)).getLsbD p.val = true := by
    by_contra! h
    apply nz
    apply BitVec.eq_of_getLsbD_eq
    intro i hi
    have zero : (0 : W).getLsbD i = false := by
      change (0#25).getLsbD i = false
      exact BitVec.getLsbD_zero
    exact (Bool.eq_false_of_not_eq_true (h ⟨i,hi⟩)).trans zero.symm
  obtain ⟨p,hp⟩ := someBit
  simp only [uncovered, BitVec.getLsbD_and, BitVec.getLsbD_not, p.isLt, decide_true,
    Bool.true_and, Bool.and_eq_true, Bool.not_eq_true'] at hp
  obtain ⟨⟨pos, lacks⟩, aBit⟩ := hp
  refine ⟨p,n,pos,rowNegative n hn,?_,beq_iff_eq.mp v,?_⟩
  · intro w hw hwa
    by_contra eq
    have whereW : w ∈ s.erase a :=
      (List.mem_erase_of_ne hwa).mpr (List.mem_toFinset.mp hw)
    have d : Differs n p w := by
      simpa only [Agrees, Differs, BitVec.getLsbD_eq_getElem p.isLt,
        BitVec.getLsbD_eq_getElem n.isLt, ne_comm] using eq
    have seen := (scanSpec (s.erase a) n p).mpr ⟨w,whereW,d⟩
    rw [← BitVec.getLsbD_eq_getElem p.isLt] at seen
    exact Bool.noConfusion (lacks.symm.trans seen)
  · cases orient
    · exact aBit
    · simpa only [ite_true, BitVec.getLsbD_not, p.isLt, decide_true,
        Bool.true_and, Bool.not_eq_true', Bool.not_true] using aBit

theorem conflictReject {k : Nat} {s : List W} (nd : s.Nodup) (size : s.length = k)
    (test : conflicted s = true) : ¬ live required k true s.toFinset := by
  intro run
  obtain ⟨a, _, ha⟩ := List.any_eq_true.mp test
  obtain ⟨forward,backward⟩ := Bool.and_eq_true_iff.mp ha
  obtain ⟨p,n,p1,n0,o,an,_⟩ := uniqueWitness s a false forward
  obtain ⟨q,m,q1,m0,o',_,aq⟩ := uniqueWitness s a true backward
  have tight : s.toFinset.card = k := (List.toFinset_card_of_nodup nd).trans size
  exact conflicts run tight a p n q m p1 n0 q1 m0 o o'
    (fun bit => Bool.noConfusion (an.symm.trans bit))
    (fun bit => Bool.noConfusion (aq.symm.trans bit))

end ChargedChains

namespace ChargedChains
open SignedBasis WheelSearch
open WheelSearch.Cycle (pairs pick_two)

def accepts (flag : Bool) (k : Nat) (stock : List W) : Bool :=
  (stock.length ≤ k + 1) && passes flag k stock &&
    (!(flag && stock.length == k) || !(conflicted stock))

theorem acceptsSound {flag : Bool} {k : Nat} {stock : List W} (nd : stock.Nodup)
    (h : live required k flag stock.toFinset) : accepts flag k stock = true := by
  have enough := liveCard h
  rw [List.toFinset_card_of_nodup nd] at enough
  have coverage := passesSound nd h
  simp only [accepts, decide_eq_true_eq, Bool.and_eq_true, enough, coverage, and_self, true_and]
  cases flag
  · rfl
  · by_cases len : stock.length = k
    · have clear : conflicted stock = false := Bool.eq_false_of_not_eq_true
        (fun bad => conflictReject nd len bad h)
      simp [len,clear]
    · have other : (stock.length == k) = false := Bool.eq_false_of_not_eq_true
        (fun same => len (beq_iff_eq.mp same))
      simp [other]

def binarySteps (k : Nat) (left : Bool) (s : List W) : List (List W) :=
  (pairs s).flatMap fun (a,b,r) =>
    [false,true].flatMap fun d =>
      let z := binary d a b
      if z ∈ s then [] else
        (keepChoices a b r).filterMap fun kept =>
          if accepts left k (z :: kept) then some (z :: kept) else none

def unarySteps (k : Nat) (s : List W) : List (List W) :=
  s.flatMap fun a =>
    let z := ~~~a
    if z ∈ s then [] else
      [s.erase a,s].filterMap fun kept =>
        if accepts false k (z :: kept) then some (z :: kept) else none

theorem firstLive {g : W} {k : Nat} {left : Bool} {s : Finset W}
    (h : live g (k+1) left s) :
    s = {g} ∨
      (∃ (a b : W) (r : Finset W) (d : Bool), a ≠ b ∧ s = insert a (insert b r) ∧
        binary d a b ∉ s ∧ live g k left (insert (binary d a b) r)) ∨
      (left = true ∧ ∃ (a : W) (r : Finset W), s = insert a r ∧ ~~~a ∉ s ∧
        live g k false (insert (~~~a) r)) := by
  induction k with
  | zero => exact h
  | succ k ih =>
    rcases h with skip | step
    · rcases ih skip with done | ⟨a,b,r,d,ne,eq,fresh,tail⟩ | ⟨yes,a,r,eq,fresh,tail⟩
      · exact .inl done
      · exact .inr (.inl ⟨a,b,r,d,ne,eq,fresh,.inl tail⟩)
      · exact .inr (.inr ⟨yes,a,r,eq,fresh,.inl tail⟩)
    · exact .inr step

theorem keptUnary {stock : List W} {r : Finset W} {a : W} (nd : stock.Nodup)
    (eq : stock.toFinset = insert a r) :
    ∃ ys ∈ [stock.erase a,stock], ys.Nodup ∧ ys.toFinset = r := by
  by_cases ar : a ∈ r
  · refine ⟨stock, by simp, nd, ?_⟩
    rwa [Finset.insert_eq_of_mem ar] at eq
  · refine ⟨stock.erase a, by simp, nd.erase _, ?_⟩
    ext w
    by_cases e : w = a
    · subst w
      have hn : a ∉ stock.erase a := nd.not_mem_erase
      simp [hn,ar]
    · simp only [List.mem_toFinset, List.mem_erase_of_ne e]
      rw [← List.mem_toFinset,eq]
      simp [e]

theorem nextExists {left : Bool} {k : Nat} {stock : List W} (nd : stock.Nodup)
    (h : live required (k+1) left stock.toFinset) :
    stock = [required] ∨
      (∃ child ∈ binarySteps k left stock, live required k left child.toFinset) ∨
      (left = true ∧ ∃ child ∈ unarySteps k stock, live required k false child.toFinset) := by
  rcases firstLive h with done | ⟨a,b,r,d,ne,shape,fresh,tail⟩ | ⟨yes,a,r,shape,fresh,tail⟩
  · exact .inl (SignedBasis.singleton_list nd done)
  · have ha : a ∈ stock := List.mem_toFinset.mp (by rw [shape]; simp)
    have hb : b ∈ stock := List.mem_toFinset.mp (by rw [shape]; simp)
    obtain ⟨rest, pair, perm⟩ := pick_two ha hb ne
    have entry {a b : W} (perm : stock.Perm (a :: b :: rest)) (inPairs : (a,b,rest) ∈ pairs stock)
        (shape : stock.toFinset = insert a (insert b r))
        (fresh : binary d a b ∉ stock.toFinset)
        (tail : live required k left (insert (binary d a b) r)) :
        ∃ child ∈ binarySteps k left stock, live required k left child.toFinset := by
      obtain ⟨kept, membership, nodup, shapeKept⟩ := SignedBasis.recover_kept perm nd shape
      have absent : binary d a b ∉ kept := fun hh => fresh (by
        rw [shape]
        apply Finset.mem_insert_of_mem
        apply Finset.mem_insert_of_mem
        rw [← shapeKept]
        exact List.mem_toFinset.mpr hh)
      have childND := List.nodup_cons.mpr ⟨absent,nodup⟩
      have childRun : live required k left (binary d a b :: kept).toFinset := by
        simpa only [List.toFinset_cons, shapeKept] using tail
      refine ⟨binary d a b :: kept, ?_, childRun⟩
      apply List.mem_flatMap.mpr
      refine ⟨(a,b,rest),inPairs,List.mem_flatMap.mpr ⟨d,by cases d <;> simp,?_⟩⟩
      rw [if_neg (fun bad => fresh (List.mem_toFinset.mpr bad))]
      exact List.mem_filterMap.mpr ⟨kept,membership,by simp [acceptsSound childND childRun]⟩
    rcases pair with same | flipped
    · exact .inr (.inl (entry perm same shape fresh tail))
    · have eq : binary d a b = binary d b a := by cases d <;> simp [binary,BitVec.and_comm,BitVec.or_comm]
      exact .inr (.inl (entry (perm.trans (.swap _ _ _)) flipped
        (by rw [shape,Finset.insert_comm]) (eq ▸ fresh) (eq ▸ tail)))
  · have ha : a ∈ stock := List.mem_toFinset.mp (by rw [shape]; simp)
    obtain ⟨kept, membership, nodup, shapeKept⟩ := keptUnary nd shape
    have absent : ~~~a ∉ kept := fun hh => fresh (by
      rw [shape]
      apply Finset.mem_insert_of_mem
      rw [← shapeKept]
      exact List.mem_toFinset.mpr hh)
    have childND := List.nodup_cons.mpr ⟨absent,nodup⟩
    have childRun : live required k false (~~~a :: kept).toFinset := by
      simpa only [List.toFinset_cons, shapeKept] using tail
    refine .inr (.inr ⟨yes,~~~a :: kept,?_,childRun⟩)
    apply List.mem_flatMap.mpr
    refine ⟨a,ha,?_⟩
    rw [if_neg (fun bad => fresh (List.mem_toFinset.mpr bad))]
    exact List.mem_filterMap.mpr ⟨kept,membership,by simp [acceptsSound childND childRun]⟩

end ChargedChains

namespace ChargedChains
open SignedBasis SignedSymmetry SignedStock

theorem renameBinary (g : Fin 6) (d : Bool) (a b : W) :
    rename g (binary d a b) = binary d (rename g a) (rename g b) := by
  cases d <;> simp [binary, renameAnd, renameOr]

theorem renameCharged (g : Fin 6) {target : W} {k : Nat} {left : Bool} {stock : Finset W}
    (h : live target k left stock) :
    live (rename g target) k left (stock.image (rename g)) := by
  have freshImage (z : W) (s : Finset W) (fresh : z ∉ s) : rename g z ∉ s.image (rename g) := by
    intro found
    obtain ⟨w, hw, eq⟩ := Finset.mem_image.mp found
    exact fresh ((renameInj g eq) ▸ hw)
  induction k generalizing stock left with
  | zero =>
    change stock = {target} at h
    change stock.image (rename g) = {rename g target}
    simp [h]
  | succ k ih =>
    rcases h with skip | ⟨a,b,r,d,ne,shape,fresh,tail⟩ | ⟨yes,a,r,shape,fresh,tail⟩
    · exact .inl (ih skip)
    · refine .inr (.inl ⟨rename g a,rename g b,r.image (rename g),d,
        fun eq => ne (renameInj g eq), by rw [shape, Finset.image_insert, Finset.image_insert],?_,?_⟩)
      · rw [← renameBinary]
        exact freshImage _ _ fresh
      · simpa only [Finset.image_insert,renameBinary] using ih tail
    · refine .inr (.inr ⟨yes,rename g a,r.image (rename g),by rw [shape,Finset.image_insert],?_,?_⟩)
      · rw [← renameNot]
        exact freshImage _ _ fresh
      · simpa only [Finset.image_insert,renameNot] using ih tail

theorem transportCharged (k : Nat) (left : Bool) (g : Fin 6) (stock : List W)
    (closed : ¬ live required k left (sortedStock (stock.map (fastRename g))).toFinset) :
    ¬ live required k left stock.toFinset := by
  intro run
  have h := renameCharged g run
  have keep : rename g required = required := by simp only [required,renameNot,renameGoal]
  rw [keep,← renameStockSet] at h
  rw [show fastRename g = rename g from funext (fastRename_eq _)] at closed
  exact closed h

end ChargedChains

namespace ChargedChains
open SignedBasis SignedStock SignedSymmetry

def Refuted (k : Nat) (left : Bool) (s : List W) : Prop :=
  ¬ live required k left s.toFinset

def mode (k : Nat) (left : Bool) (s : List W) : Bool :=
  left && !(s.length == k+1)

theorem normalize (k : Nat) (left : Bool) (s : List W) (nd : s.Nodup)
    (h : live required k left s.toFinset) : live required k (mode k left s) s.toFinset := by
  cases left
  · exact h
  · by_cases full : s.length = k + 1
    · have card := (List.toFinset_card_of_nodup nd).trans full
      simpa [mode,full] using saturate h card
    · have differs : (s.length == k + 1) = false :=
        Bool.eq_false_of_not_eq_true (fun he => full (beq_iff_eq.mp he))
      simpa only [mode, differs, Bool.not_false, Bool.and_self] using h

def checkChargedLinks (lower : Bool → Nat → Option (List W)) (k : Nat) (left : Bool) :
    List (List W) → List Nat → Bool
  | [], [] => true
  | s :: tail, e :: more =>
    match lower (mode k left s) (e / 8) with
    | none => false
    | some ref =>
      if g : e % 8 < 6 then
        decide s.Nodup && (sortedStock (s.map (fastRename ⟨e % 8,g⟩)) == ref) &&
          checkChargedLinks lower k left tail more
      else false
  | _, _ => false

theorem chargedLinksSound (lower : Bool → Nat → Option (List W)) (k : Nat) (left : Bool)
    (proved : ∀ f i s, lower f i = some s → Refuted k f s)
    (children : List (List W)) (links : List Nat)
    (checked : checkChargedLinks lower k left children links = true) :
    ∀ s ∈ children, Refuted k left s := by
  induction children generalizing links with
  | nil => simp
  | cons child children ih =>
    cases links with
    | nil => simp [checkChargedLinks] at checked
    | cons link more =>
      unfold checkChargedLinks at checked
      split at checked
      next => simp at checked
      next ref entry =>
        split at checked
        next g =>
          obtain ⟨⟨nd, eq⟩, remainder⟩ := Bool.and_eq_true_iff.mp checked |>.imp_left Bool.and_eq_true_iff.mp
          intro s hs
          rcases List.mem_cons.mp hs with rfl | afterward
          · intro run
            have rr := normalize k left s (of_decide_eq_true nd) run
            have closed := proved _ _ _ entry
            rw [← beq_iff_eq.mp eq] at closed
            exact transportCharged _ _ ⟨link % 8,g⟩ _ closed rr
          · exact ih more remainder s afterward
        next => simp at checked

def checkState (lower : Bool → Nat → Option (List W)) (k : Nat) (left : Bool)
    (entry : List W × List Nat × List Nat) : Bool :=
  let (s,b,u) := entry
  decide s.Nodup && (s != [required]) &&
    checkChargedLinks lower k left (binarySteps k left s) b &&
    (!left || checkChargedLinks lower k false (unarySteps k s) u)

theorem checkStateSound (lower : Bool → Nat → Option (List W)) (k : Nat) (left : Bool)
    (proved : ∀ f i s, lower f i = some s → Refuted k f s)
    (s : List W) (b u : List Nat)
    (checked : checkState lower k left (s,b,u) = true) :
    Refuted (k+1) left s := by
  obtain ⟨⟨⟨nd,notDone⟩,bin⟩,un⟩ := by
    simpa only [checkState, Bool.and_eq_true, decide_eq_true_eq, bne_iff_ne] using checked
  intro run
  rcases ChargedChains.nextExists nd run with done | ⟨child,mem,tail⟩ | ⟨yes,child,mem,tail⟩
  · exact notDone done
  · exact chargedLinksSound lower k left proved _ _ bin child mem tail
  · simp only [yes, Bool.not_true, Bool.false_or] at un
    exact chargedLinksSound lower k false proved _ _ un child mem tail

end ChargedChains

namespace ChargedChains
open SignedBasis

abbrev PackedEntry := Nat × Nat × Nat
abbrev PackedLayer := Nat × List (List PackedEntry)
abbrev PairedLayers := PackedLayer × PackedLayer

def unpack : Nat → Nat → Nat → List Nat
  | 0, _, _ => []
  | fuel+1, width, n =>
    if n ≤ 1 then [] else (n &&& ((1 <<< width)-1)) :: unpack fuel width (n >>> width)

def expand (dict : Array W) (entry : PackedEntry) : List W × List Nat × List Nat :=
  ((unpack 11 8 entry.1).map (dict[·]?.getD 0), unpack 512 13 entry.2.1, unpack 512 13 entry.2.2)

def position (previous : PairedLayers) (left : Bool) : PackedLayer :=
  if left then previous.2 else previous.1

def look (dict : Array W) (previous : PairedLayers) (left : Bool) (i : Nat) : Option (List W) :=
  let groups := (position previous left).2
  (((groups[i / 8]?.getD [])[i % 8]?).map fun e => (expand dict e).1)

def emptyLayers : PairedLayers := ((0, []),(0, []))

def checkGroup (dict : Array W) (previous current : PairedLayers) (k : Nat) (left : Bool) (j : Nat) : Bool :=
  match (position current left).2[j]? with
  | none => false
  | some group => group.all fun e => checkState (look dict previous) k left (expand dict e)

theorem groupSound (dict : Array W) (previous current : PairedLayers) (k : Nat)
    (proved : ∀ left i s, look dict previous left i = some s → Refuted k left s)
    (checked : ∀ left (j : Fin (position current left).1),
      checkGroup dict previous current k left j.val = true)
    (sizes : ∀ left, (position current left).2.length = (position current left).1)
    (left : Bool) (i : Nat) (s : List W)
    (entry : look dict current left i = some s) : Refuted (k+1) left s := by
  cases hg : (position current left).2[i / 8]? with
  | none => simp [look, hg] at entry
  | some group =>
    cases he : group[i % 8]? with
    | none => simp [look, hg, he] at entry
    | some e =>
      have outer : i / 8 < (position current left).1 := by
        rw [← sizes]
        by_contra! beyond
        rw [List.getElem?_eq_none beyond] at hg
        simp at hg
      have hs := checked left ⟨i / 8,outer⟩
      simp only [checkGroup,hg] at hs
      have inside : e ∈ group := List.mem_of_getElem? he
      have ok := List.all_eq_true.mp hs e inside
      simp only [look,hg,he,Option.getD_some,Option.map_some,Option.some.injEq] at entry
      rw [← entry]
      rcases ee : expand dict e with ⟨words,bin,unary⟩
      simp only [ee] at ok ⊢
      exact checkStateSound (look dict previous) k left proved words bin unary ok

theorem emptyCharged (dict : Array W) (k : Nat) :
    ∀ left i s, look dict emptyLayers left i = some s → Refuted k left s := by
  intro left i s h
  cases left <;> simp [look,position,emptyLayers] at h

end ChargedChains

namespace ChargedData
open ChargedChains SignedBasis

def readLimbs : List Nat → Nat
  | [] => 0
  | v :: rest => v + (readLimbs rest <<< 80)

def dictionary : Array W := #[0x2,0x1f,0x200,0x210,0x21f,0x3e0,0x3e2,0x3ff,0x7c00,0x7c02,0x7c1f,0x7fe0,0x10842,0xf8000,0xf8002,0xf801f,0xf83e0,0xffc00,0xfffff,0x100000,0x10001f,0x1003e0,0x107c00,0x108421,0x108423,0x10843f,0x1087e1,0x1087ff,0x10fc21,0x10fc3f,0x10ffe1,0x118c63,0x1f8000,0x1f8421,0x1f843f,0x1f87e1,0x1ffc21,0x200000,0x20001f,0x200040,0x200200,0x200210,0x20021f,0x2003e0,0x202000,0x202008,0x20201f,0x207c00,0x210842,0x21085f,0x210a42,0x210be2,0x210bff,0x212842,0x217c42,0x217c5f,0x217fe2,0x220000,0x220004,0x22001f,0x230842,0x23085f,0x2f8000,0x2f8842,0x2f885f,0x2f8be2,0x2ffc42,0x318c63,0x318fe3,0x31fc63,0x31ffe3,0x3f8c63,0x3f8fe3,0x3ffc63,0x421084,0x42109f,0x4213e4,0x4213ff,0x423084,0x427c84,0x427c9f,0x4f9084,0x4f9086,0x4f909f,0x521084,0x5294a5,0x5294bf,0x5297e5,0x52fca5,0x5f94a5,0x600000,0x621084,0x627c84,0x6318c6,0x6318df,0x631be6,0x6f98c6,0x842108,0x84211f,0x8423e8,0x847d08,0x847d0a,0x862108,0x8fa108,0x8fa11f,0x8fa3e8,0x942108,0x94a529,0x94a7e9,0x94fd29,0x9fa108,0x9fa529,0x9fa7e9,0xa42108,0xa5294a,0xa52bea,0xafa108,0xafa94a,0xc6318c,0xc6319f,0x1084210,0x1084212,0x108421f,0x10843f0,0x10843f2,0x10843ff,0x1087e10,0x10a4210,0x10fc210,0x10fc21f,0x10ffe10,0x1184210,0x1187e10,0x118c631,0x118c63f,0x118c7f1,0x118fe31,0x11fc210,0x11fc631,0x11ffe31,0x1284210,0x1294a52,0x1297e52,0x12fc210,0x12fca52,0x14a5294,0x14a7e94,0x18c6318,0x18fe318,0x1f00000,0x1f0001f,0x1f003e0,0x1f07c00,0x1f08421,0x1f0843f,0x1f087e1,0x1f0fc21,0x1f10842,0x1f18c63,0x1f21084,0x1f213e4,0x1f294a5,0x1f297e5,0x1f42108,0x1f4211f,0x1f423e8,0x1f4a529,0x1f4a7e9,0x1f84210,0x1f8421f,0x1f87e10,0x1f8c631,0x1f8fe31,0x1fc6318,0x1ff8000,0x1ff8421,0x1ff8842,0x1ffc210,0x1ffc631]
set_option maxRecDepth 85000 in
set_option maxHeartbeats 0 in
def pure4 : PackedLayer := (1,[
[(0x19e87645101,0x1,0x1),(0x19d876d5101,0x1,0x1),(0x19d7c645117,0x1,0x1),(0x19d7b645118,0x1,0x1),(0x19e7b645119,0x1,0x1),(0x1957b64511f,0x1,0x1)]
])

set_option maxRecDepth 85000 in
set_option maxHeartbeats 0 in
def mixed4 : PackedLayer := (1,[
[(0x1674f2901,0x1,0x1),(0x1a8674f2a,0x1,0x1)]
])

def level4 : PairedLayers := (pure4,mixed4)

set_option maxRecDepth 85000 in
set_option maxHeartbeats 0 in
def pure5 : PackedLayer := (4,[
[(0x19d7b64511700,0x10080048026018,0x1),(0x19e8564510501,0x2000,0x1),(0x19e786d510501,0x2002,0x1),(0x19d856d510501,0x2008,0x1),(0x19d786d590501,0x200c,0x1),(0x19e7b64511701,0x10000008006020,0x1),(0x19d8764511701,0x8000010009,0x1),(0x19e7864511a01,0x2000,0x1)],
[(0x19d786d511a01,0x2008,0x1),(0x1998764513001,0x2000,0x1),(0x195876d513001,0x2008,0x1),(0x1958764514301,0x2000,0x1),(0x19d7964511705,0x2010,0x1),(0x19d7865511705,0x2012,0x1),(0x19d7864511805,0x2018,0x1),(0x19e7864511905,0x2020,0x1)],
[(0x1957864511f05,0x2028,0x1),(0x19d7864511706,0x2010,0x1),(0x19d7b64511707,0x1,0x1),(0x1957b6451170c,0x2028,0x1),(0x19d7b64511712,0x1,0x1),(0x19d7b64511917,0x2020,0x1),(0x1957c64513017,0x2010,0x1),(0x19d7b64514b17,0x1,0x1)],
[(0x19d7b64535117,0x1,0x1),(0x1957b64513018,0x2018,0x1),(0x19d7864511a19,0x1,0x1),(0x1997b64513019,0x2020,0x1),(0x1957b64514319,0x2020,0x1)]
])

set_option maxRecDepth 85000 in
set_option maxHeartbeats 0 in
def mixed5 : PackedLayer := (4,[
[(0x1674f250301,0x2000,0x1),(0x1804a2d0501,0x2002,0x1),(0x178745c0501,0x1,0x1),(0x178674f2801,0x1,0x1),(0x1a8674f2801,0x2008,0x1),(0x18c674f2b01,0x1,0x1),(0x1a8674f2b01,0x1,0x1),(0x1a8674f3201,0x1,0x1)],
[(0x1a8674e3301,0x1,0x1),(0x18c674f3301,0x1,0x1),(0x1a8674f3401,0x2000,0x1),(0x178674f2504,0x1,0x1),(0x1a8674f3004,0x1,0x1),(0x1a3804a3604,0x1,0x1),(0x18c674f2605,0x1,0x1),(0x1a8674f2605,0x1,0x1)],
[(0x178744f2605,0x1,0x1),(0x1a3804a2e05,0x200a,0x1),(0x1a8674f3107,0x1,0x1),(0x1a3804a3707,0x1,0x1),(0x1a378461b,0x1,0x1),(0x178674f2b26,0x1,0x1),(0x199814d30,0x1,0x1),(0x1a8674f3433,0x1,0x1)],
[(0x1a8614634,0x1,0x1)]
])

def level5 : PairedLayers := (pure5,mixed5)

set_option maxRecDepth 85000 in
set_option maxHeartbeats 0 in
def pure6 : PackedLayer := (9,[
[(0x19d786451170500,0x400006003401a40e0088,0x1),(0x1957b6451301700,0x200005802c81660c8,0x1),(0x19e856151080501,0x4010012,0x1),(0x19d856b51080501,0x403001a,0x1),(0x19e786159080501,0x4022014,0x1),(0x19d856159080501,0x4032022,0x1),(0x19e786451170501,0x401001000880a0070078,0x1),(0x19d7b6451170501,0x2090,0x1)],
[(0x19d856451170501,0x10040060032030,0x1),(0x19d786d51170501,0x201000c0080064040,0x1),(0x19e7861511c0501,0x402003a,0x1),(0x19d8561511c0501,0x4030042,0x1),(0x19d7861591c0501,0x4040044,0x1),(0x199856451300501,0x4010048,0x1),(0x199786d51300501,0x402004a,0x1),(0x195856d51300501,0x4030050,0x1)],
[(0x195786d59300501,0x4040054,0x1),(0x195856451430501,0x4010058,0x1),(0x195786d51430501,0x402005a,0x1),(0x19d7864511a1701,0x203001c01000820d0,0x1),(0x1997b6451301701,0x202802401280960d8,0x1),(0x19d7b6451301701,0x2000,0x1),(0x195876451301701,0x203002401400a2058,0x1),(0x1957b6451431701,0x202802c01680b60e0,0x1)],
[(0x19d7b64514a1701,0x20b8,0x1),(0x19d957b64511701,0x1,0x1),(0x19d7861511c1a01,0x4080042,0x1),(0x199786451301a01,0x4070048,0x1),(0x195786d51301a01,0x4080050,0x1),(0x195786451431a01,0x4070058,0x1),(0x19d786451170705,0x2090,0x1),(0x19e86614a0d0805,0x1,0x1)],
[(0x19e85624a0d0805,0x1,0x1),(0x19d856b4b0d0805,0x1,0x1),(0x19d796151170805,0x40c006a,0x1),(0x19d786152170805,0x40d206c,0x1),(0x19d786151180805,0x40e0072,0x1),(0x19e786151190805,0x40f007a,0x1),(0x1957861511f0805,0x4100082,0x1),(0x19e7a614a210805,0x1,0x1)],
[(0x19d86614a210805,0x1,0x1),(0x19d85624a210805,0x1,0x1),(0x19e78614b210805,0x1,0x1),(0x19d85614b210805,0x1,0x1),(0x19d786151170905,0x40d008a,0x1),(0x19d786451170a05,0x2092,0x1),(0x195786451170c05,0x4100098,0x1),(0x19d786451171205,0x20a0,0x1)],
[(0x19d786451191705,0x81e01500d0,0x1),(0x195796451301705,0x40c00b0,0x1),(0x195786551301705,0x40d00b2,0x1),(0x19d7864514b1705,0x20b8,0x1),(0x19d786453511705,0x20c0,0x1),(0x19d7a7864511705,0x20bc,0x1),(0x195786451301805,0x40e00c8,0x1),(0x19d7861511c1905,0x20d2,0x1)],
[(0x199786451301905,0x40f00d8,0x1),(0x195786451431905,0x40f00e0,0x1),(0x19d7a614a211c05,0x1,0x1),(0x19d78624a211c05,0x1,0x1),(0x195786451301706,0x41100b0,0x1),(0x1957b6451301707,0x2090,0x1),(0x1957b6451301712,0x4140098,0x1),(0x1957b6451301917,0x82a01b00e0,0x1)],
[(0x1957b64514b3017,0x20b8,0x1),(0x1957b6453513017,0x20c0,0x1),(0x195786451301a19,0x20d0,0x1)]
])

set_option maxRecDepth 85000 in
set_option maxHeartbeats 0 in
def mixed6 : PackedLayer := (32,[
[(0x178674f250201,0x4030058,0x1),(0x1a8674f300201,0x4070060,0x1),(0x1a3804a360201,0x4084068,0x1),(0x1674a25080301,0x400000a,0x1),(0x19f613f080301,0x1,0x1),(0x195674f300301,0x2000,0x1),(0x178613a080501,0x401200c,0x1),(0x18f615b080501,0x2012,0x1)],
[(0x18c675b080501,0x1,0x1),(0x17e664a250501,0x1,0x1),(0x178674e250501,0x1,0x1),(0x178674f250501,0x1,0x1),(0x17e674f250501,0x1,0x1),(0x18c674f250501,0x4050070,0x1),(0x1a8674f250501,0x4060078,0x1),(0x178744f250501,0x4020080,0x1)],
[(0x180614a2c0501,0x201a,0x1),(0x178674a2c0501,0x1,0x1),(0x1a3804a2c0501,0x4044088,0x1),(0x180714a2f0501,0x202a,0x1),(0x178744a2f0501,0x2010,0x1),(0x1a3804a2f0501,0x2032,0x1),(0x1a8674e300501,0x2040,0x1),(0x18c674f300501,0x2048,0x1)],
[(0x1a8674f310501,0x40a0090,0x1),(0x1a8674f330501,0x1,0x1),(0x1a3804a350501,0x203a,0x1),(0x180714a360501,0x204a,0x1),(0x1a37f4a360501,0x2044,0x1),(0x1a3804c360501,0x1,0x1),(0x1a655360501,0x1,0x1),(0x1a685360501,0x1,0x1)],
[(0x1ad85360501,0x1,0x1),(0x1ada6360501,0x1,0x1),(0x1a3804a370501,0x80200a4098,0x1),(0x16f4f430501,0x1,0x1),(0x1a355450501,0x1,0x1),(0x1a385450501,0x1,0x1),(0x1a38e450501,0x1,0x1),(0x183674f0501,0x1,0x1)],
[(0x1786e4f0501,0x1,0x1),(0x1856f4f0501,0x1,0x1),(0x1946f4f0501,0x1,0x1),(0x194854f0501,0x1,0x1),(0x1a38e850501,0x1,0x1),(0x178674f250701,0x2000,0x1),(0x1a8674f300701,0x40a0090,0x1),(0x1a3804a360701,0x2098,0x1)],
[(0x178674f1501,0x1,0x1),(0x1a8674f331701,0x1,0x1),(0x19d7b64511701,(readLimbs [0x806600006203041800a8,0x202801800c]),0x1),(0x178674f251a01,0x1,0x1),(0x16f4f301a01,0x1,0x1),(0x1a64a361a01,0x1,0x1),(0x1a355361a01,0x1,0x1),(0x1a478361a01,0x1,0x1)],
[(0x1a578361a01,0x1,0x1),(0x1a678361a01,0x1,0x1),(0x1a778361a01,0x1,0x1),(0x1ad78361a01,0x1,0x1),(0x1a37a361a01,0x1,0x1),(0x1a37e361a01,0x1,0x1),(0x1a38d361a01,0x1,0x1),(0x1a38e361a01,0x1,0x1)],
[(0x1a393361a01,0x1,0x1),(0x1a893361a01,0x1,0x1),(0x1a8a3361a01,0x1,0x1),(0x1ada3361a01,0x1,0x1),(0x1a378381a01,0x1,0x1),(0x1674f431a01,0x1,0x1),(0x1a34a451a01,0x1,0x1),(0x1a378451a01,0x1,0x1)],
[(0x1a378461a01,0x20a0,0x1),(0x17e674f1a01,0x1,0x1),(0x191674f1a01,0x1,0x1),(0x192674f1a01,0x1,0x1),(0x178694f1a01,0x1,0x1),(0x1786f4f1a01,0x1,0x1),(0x178704f1a01,0x1,0x1),(0x194784f1a01,0x1,0x1)],
[(0x193804f1a01,0x1,0x1),(0x1a38e781a01,0x1,0x1),(0x1a38d7e1a01,0x1,0x1),(0x178674f1b01,0x1,0x1),(0x1a861331e01,0x1,0x1),(0x1a378441e01,0x1,0x1),(0x180614c1e01,0x1,0x1),(0x17867571e01,0x1,0x1)],
[(0x178674f2b2501,0x40500a8,0x1),(0x178674f332501,0x2048,0x1),(0x17e67634a2501,0x1,0x1),(0x180614a2f2b01,0x1,0x1),(0x19578674f2b01,0x2030,0x1),(0x1a8674f333001,0x1,0x1),(0x19b804c3001,0x1,0x1),(0x1a1804c3001,0x1,0x1)],
[(0x1a2804c3001,0x1,0x1),(0x199814c3001,0x20b0,0x1),(0x1998a4c3001,0x1,0x1),(0x1b18a4c3001,0x1,0x1),(0x199904c3001,0x1,0x1),(0x1b1994c3001,0x1,0x1),(0x1b2994c3001,0x1,0x1),(0x1afab4c3001,0x1,0x1)],
[(0x19578674f3201,0x2038,0x1),(0x1a861453301,0x1,0x1),(0x1a861463301,0x20c0,0x1),(0x1a8674f4a3301,0x1,0x1),(0x1a88a4a3301,0x1,0x1),(0x1af8a4a3301,0x1,0x1),(0x1afa84a3301,0x1,0x1),(0x1b2a84a3301,0x1,0x1)],
[(0x1b1ab4a3301,0x1,0x1),(0x199804c3301,0x1,0x1),(0x19578674e3301,0x2040,0x1),(0x1a878674f3301,0x2018,0x1),(0x1a895674f3301,0x1,0x1),(0x1a8674f3301,0x8080170050,0x1),(0x199805d3301,0x1,0x1),(0x19578674f3401,0x2050,0x1)],
[(0x1a861443801,0x1,0x1),(0x1958a4c4301,0x1,0x1),(0x195904c4301,0x1,0x1),(0x17e635a4a01,0x1,0x1),(0x17e6f634a01,0x1,0x1),(0x17e70634a01,0x1,0x1),(0x18882634a01,0x1,0x1),(0x19584634a01,0x1,0x1)],
[(0x19988634a01,0x1,0x1),(0x199805d4c01,0x1,0x1),(0x199805f4c01,0x1,0x1),(0x195806a4c01,0x1,0x1),(0x199806b4c01,0x1,0x1),(0x1958a6b4c01,0x1,0x1),(0x195908a4c01,0x1,0x1),(0x1a34a310d0803,0x1,0x1)],
[(0x180614a250804,0x1,0x1),(0x178674a250804,0x2058,0x1),(0x1a8674a300804,0x2060,0x1),(0x1a3804a300804,0x2068,0x1),(0x19f78613f0804,0x2069,0x1),(0x19578674f3004,0x40c0058,0x1),(0x19580614a3604,0x2068,0x1),(0x178674f250705,0x1,0x1)],
[(0x1a8674f300705,0x1,0x1),(0x1a3804a360705,0x1,0x1),(0x18f614a260805,0x2082,0x1),(0x18c674a260805,0x2070,0x1),(0x1a8674a260805,0x2078,0x1),(0x180615b260805,0x2084,0x1),(0x178613a310805,0x1,0x1),(0x1a8664a310805,0x1,0x1)],
[(0x19f78613b0805,0x411208c,0x1),(0x1a8614a3d0805,0x1,0x1),(0x19f78613d0805,0x1,0x1),(0x1a8765e0805,0x1,0x1),(0x1a8674a310a05,0x209a,0x1),(0x1a3804a310a05,0x2092,0x1),(0x19f7861400a05,0x209c,0x1),(0x178674f1405,0x1,0x1)],
[(0x16850301705,0x1,0x1),(0x1674f431905,0x1,0x1),(0x1a34a451905,0x1,0x1),(0x1a378451905,0x1,0x1),(0x1a39f3f1c05,0x1,0x1),(0x1a861451d05,0x20a2,0x1),(0x178674f262505,0x103802001020a8,0x1),(0x180614a2f2605,0x20aa,0x1)],
[(0x178674a2f2605,0x2081,0x1),(0x19578674f2605,0x2078,0x1),(0x1a8674f313005,0x1,0x1),(0x199814b3005,0x20b0,0x1),(0x1a861453105,0x1,0x1),(0x1a3804a373605,0x20ba,0x1),(0x1af6f4a3605,0x1,0x1),(0x1afa34a3605,0x1,0x1)],
[(0x1996b4b3605,0x1,0x1),(0x1a3914b3605,0x1,0x1),(0x1a3994b3605,0x1,0x1),(0x19961563605,0x1,0x1),(0x1a8614a403705,0x1,0x1),(0x1a3784a403705,0x1,0x1),(0x1a378453705,0x20c2,0x1),(0x19561564505,0x1,0x1)],
[(0x180614a250a07,0x1,0x1),(0x1a8674a300a07,0x209a,0x1),(0x19f78613f0a07,0x1,0x1),(0x1a37a361707,0x1,0x1),(0x1a378381707,0x1,0x1),(0x178674f1907,0x1,0x1),(0x1a378361a07,0x1,0x1),(0x178674f1a07,0x1,0x1)],
[(0x1a961301c07,0x1,0x1),(0x1a861331c07,0x1,0x1),(0x180614a1d07,0x1,0x1),(0x1a861301e07,0x1,0x1),(0x180614a1e07,0x1,0x1),(0x19b804a3007,0x1,0x1),(0x199814a3007,0x20b0,0x1),(0x19578674f3107,0x2090,0x1)],
[(0x199804a3307,0x1,0x1),(0x19580614a3707,0x2098,0x1),(0x1a3784a3807,0x1,0x1),(0x1a8614a340b,0x1,0x1),(0x1a3784a340b,0x1,0x1),(0x1957e634a14,0x1,0x1),(0x195814d3017,0x20b0,0x1),(0x1a861383417,0x20c0,0x1)],
[(0x19d957b645117,0x1,0x20a0),(0x1674f301a19,0x1,0x1),(0x1a34a361a19,0x1,0x1),(0x1a378361a19,0x1,0x1),(0x178674f1a19,0x1,0x1),(0x199804c3019,0x1,0x1),(0x195804c4319,0x1,0x1),(0x1997e634a19,0x1,0x1)],
[(0x1a378361b1a,0x20a0,0x1),(0x178674f1b1a,0x1,0x1),(0x1a37836311a,0x1,0x1),(0x1a37837361a,0x20c2,0x1),(0x199614b361a,0x1,0x1),(0x1956b4b361a,0x1,0x1),(0x1956156361a,0x1,0x1),(0x1aea861361a,0x1,0x1)],
[(0x1957a62361a,0x1,0x1),(0x1aea378361a,0x1,0x1),(0x195904a421a,0x1,0x1),(0x195614b451a,0x1,0x1),(0x1a378301e1b,0x20a0,0x1),(0x178674a1e1b,0x1,0x1),(0x19b7861361b,0x1,0x1),(0x1957861461b,0x20a0,0x1)],
[(0x19c614a3f1e,0x1,0x1),(0x19578573f1e,0x1,0x1),(0x195784a481e,0x1,0x1),(0x1957e634a26,0x1,0x1),(0x199804c3130,0x1,0x1),(0x19c9a674a30,0x1,0x1),(0x19996804c30,0x1,0x1),(0x19a99804c30,0x1,0x1)],
[(0x1997b645130,0x1,0x1),(0x199804a3331,0x1,0x1),(0x19578674f3331,0x1,0x1),(0x195804c4331,0x1,0x1),(0x19578674f3433,0x20b8,0x1),(0x1af96784a33,0x1,0x1),(0x1af98784a33,0x1,0x1),(0x1a8614a3834,0x1,0x1)],
[(0x19578614634,0x20c0,0x1),(0x195784a4838,0x1,0x1)]
])

def level6 : PairedLayers := (pure6,mixed6)

set_option maxRecDepth 85000 in
set_option maxHeartbeats 0 in
def pure7 : PackedLayer := (11,[
[(0x19d78615117080500,(readLimbs [0x822011208c04802c0162,0x1000000]),0x1),(0x19578645130170500,(readLimbs [0x101880c806443601e0,0x800]),0x1),(0x19e85614a0d080501,0x402001101203e0200101,0x1),(0x19d856b4a0d080501,0x100c00a4058108,0x1),(0x19e78615117080501,(readLimbs [0x804003002800c80a4128,0x1008004]),0x1),(0x19d7b615117080501,0x407016a,0x1),(0x19d85615117080501,0x402001801401000b004a,0x1),(0x19d78615917080501,(readLimbs [0x5002a0248180098062,0x808]),0x1)],
[(0x19e78614a21080501,0x404005102a04e0274150,0x1),(0x19d85614a21080501,0x40500590320500290158,0x1),(0x19985615130080501,0x80400d0072,0x1),(0x195856b5130080501,0x80600f007a,0x1),(0x19978615930080501,0x80800e2074,0x1),(0x19585615930080501,0x80a00f2082,0x1),(0x19585615143080501,0x8040110092,0x1),(0x19578615943080501,0x8080122094,0x1)],
[(0x19d7861511c170501,(readLimbs [0xa005803002681a01b8,0x812]),0x1),(0x19978645130170501,(readLimbs [0xd007003882801b01c0,0x80c]),0x1),(0x19d78645130170501,0x4150000,0x1),(0x1957b645130170501,0x40701e8,0x1),(0x19585645130170501,0x408006803c01e41100b0,0x1),(0x195786d5130170501,(readLimbs [0xe007804002401640e0,0x812]),0x1),(0x19578645143170501,(readLimbs [0x11009004882e01d01c8,0x80c]),0x1),(0x19d7864514a170501,0x4180198,0x1)],
[(0x19d95786451170501,0x20c8,0x1),(0x19d78614a211c0501,0x40c006106a07403b01d9,0x1),(0x199786151301c0501,0x81400e00da,0x1),(0x195856151301c0501,0x81600f00e2,0x1),(0x195786159301c0501,0x81801000e4,0x1),(0x195786151431c0501,0x81401200ea,0x1),(0x195786451301a1701,(readLimbs [0x1600d807003841d0210,0x826]),0x1),(0x1957b64514a301701,0x4180200,0x1)],
[(0x195786151301c1a01,0x83401c00e2,0x1),(0x19d78615117080705,0x41e016a,0x1),(0x19578645130170705,0x41e01e8,0x1),(0x195786151170c0805,0x84c02e0172,0x1),(0x19d79614a170d0805,0x844022211c,0x1),(0x19e7a614a170d0805,0x41f010208184e0272154,0x1),(0x19d7d614a170d0805,0x1,0x1),(0x19d86614a170d0805,0x83e0280141,0x1)],
[(0x19d7a624a170d0805,0x1,0x1),(0x19d7b624a170d0805,0x1,0x1),(0x19d85624a170d0805,0x10800424290159,0x1),(0x19d78614a180d0805,0x8480242124,0x1),(0x19e78614a190d0805,0x41f00fa07d84a025212c,0x1),(0x19578614a1f0d0805,0x84c0262134,0x1),(0x19986614a300d0805,0x20f8,0x1),(0x19985624a300d0805,0x2100,0x1)],
[(0x195856b4b300d0805,0x2108,0x1),(0x19586614a430d0805,0x20f8,0x1),(0x19585624a430d0805,0x2100,0x1),(0x19d78614a170e0805,0x84602c2164,0x1),(0x19d786151170f0805,0x42d216c,0x1),(0x19d78615117120805,0x42f017a,0x1),(0x19d78615119170805,0x21280c006e03041ba,0x1),(0x19d7a614a21170805,0x21380a005283a01da,0x1)],
[(0x19d78614b21170805,0x21500ac05683b21dc,0x1),(0x19579615130170805,0x8440310192,0x1),(0x19578615230170805,0x8460322194,0x1),(0x19d7861514b170805,0x433019a,0x1),(0x19d78615351170805,0x43401a2,0x1),(0x19d78626151170805,0x43321aa,0x1),(0x19578615130180805,0x84803601b2,0x1),(0x19d78614a21190805,0x10a005083721bc,0x1)],
[(0x19978615130190805,0x84a03801c2,0x1),(0x19578615143190805,0x84a03901ca,0x1),(0x1997a614a30210805,0x2138,0x1),(0x19586614a30210805,0x2140,0x1),(0x19585624a30210805,0x2148,0x1),(0x19978614b30210805,0x2150,0x1),(0x19585614b30210805,0x2158,0x1),(0x1957a614a43210805,0x2138,0x1)],
[(0x19578614b43210805,0x2150,0x1),(0x19578615130170905,0x85803201e2,0x1),(0x19578645130170a05,0x42d01ea,0x1),(0x19578645130171205,0x85e02e01f0,0x1),(0x19578645130191705,0x21800e007203f0210,0x1),(0x1957864514b301705,0x4330200,0x1),(0x19578645351301705,0x4340208,0x1),(0x1957a786451301705,0x4350204,0x1)],
[(0x195786151301c1905,0x4370212,0x1),(0x1957a614a30211c05,0x21d0,0x1),(0x19578624a30211c05,0x21d8,0x1)]
])

set_option maxRecDepth 85000 in
set_option maxHeartbeats 0 in
def mixed7 : PackedLayer := (117,[
[(0x180614a25080201,0x8148114440,0x1),(0x178674a25080201,0x10000130104448,0x1),(0x1a8674a30080201,0x80201a4450,0x1),(0x1a3804a30080201,0x8040164458,0x1),(0x19f78613f080201,0x80441c8460,0x1),(0x19578674f300201,0x10040000680468,0x1),(0x19580614a360201,0x8040724470,0x1),(0x1614a250d080301,0x8060032034,0x1)],
[(0x1a34a300d080301,0x4042438,0x1),(0x195674a30080301,0x4030028,0x1),(0x195614a3f080301,0x2020,0x1),(0x18c714a0d080501,0x101c8104078044,0x1),(0x1725d21080501,0x1,0x1),(0x1917621080501,0x1,0x1),(0x1937621080501,0x1,0x1),(0x17f614a25080501,0x4094054,0x1)],
[(0x180614a25080501,0x205a,0x1),(0x18f614a25080501,0x101c01e8144490,0x1),(0x180634a25080501,0x2062,0x1),(0x180674a25080501,0x40c2064,0x1),(0x18c674a25080501,0x102001a0134498,0x1),(0x1a8674a25080501,0x81c01544a0,0x1),(0x180614c25080501,0x2062,0x1),(0x178674c25080501,0x1,0x1)],
[(0x180615b25080501,0x101c01080f84a8,0x1),(0x1a8664a30080501,0x82c41c44b8,0x1),(0x18c674a30080501,0x41700da,0x1),(0x1a3804c30080501,0x20e8,0x1),(0x1a65530080501,0x20f0,0x1),(0x180615b30080501,0x1,0x1),(0x19f806730080501,0x1,0x1),(0x1ab6b30080501,0x20fa,0x1)],
[(0x1ad6b30080501,0x2102,0x1),(0x1a69330080501,0x1,0x1),(0x1aba630080501,0x1,0x1),(0x1ada630080501,0x2108,0x1),(0x1a8674a31080501,0x106004489c04ea,0x1),(0x1a8674a33080501,0x20c8,0x1),(0x178614a39080501,0x1040822410808c,0x1),(0x19f786139080501,0x82441284c0,0x1)],
[(0x1a8614a3c080501,0x24c8,0x1),(0x19f78613c080501,0x83441a84d0,0x1),(0x178615b3e080501,0x407003a04c82841380a4,0x1),(0x19f78613e080501,0x41520ac,0x1),(0x1a8a34a3f080501,0x1,0x1),(0x178615b3f080501,0x41b20dc,0x1),(0x19f7e613f080501,0x20ec,0x1),(0x19f80613f080501,0x1,0x1)],
[(0x1a89f613f080501,0x1,0x1),(0x19f786140080501,0x203008884509e04f2,0x1),(0x16f4a43080501,0x2118,0x1),(0x1675543080501,0x2119,0x1),(0x1a35543080501,0x2120,0x1),(0x1675d43080501,0x1,0x1),(0x1a86b43080501,0x212a,0x1),(0x1a87243080501,0x1,0x1)],
[(0x189614a080501,0x2142,0x1),(0x183674a080501,0x2138,0x1),(0x18a6b4a080501,0x214a,0x1),(0x1946b4a080501,0x215a,0x1),(0x18a6f4a080501,0x1,0x1),(0x1936f4a080501,0x1,0x1),(0x1946f4a080501,0x2150,0x1),(0x1806154080501,0x2144,0x1)],
[(0x1856755080501,0x2149,0x1),(0x1916755080501,0x1,0x1),(0x18d675d080501,0x1,0x1),(0x1a8765d080501,0x24d8,0x1),(0x1918567080501,0x2159,0x1),(0x1a8726b080501,0x2162,0x1),(0x1998d72080501,0x1,0x1),(0x1999372080501,0x1,0x1)],
[(0x180614a250a0501,0x80682d45c0,0x1),(0x178674a250a0501,0x25c2,0x1),(0x1a8674a300a0501,0x85e89c05c8,0x1),(0x1a3804a300a0501,0x108805c89d05ca,0x1),(0x19f78613f0a0501,0x101105f09e05d0,0x1),(0x178674f130501,0x21380a005043004f8,0x1),(0x180614a160501,0x2182,0x1),(0x178674a160501,0x2141,0x1)],
[(0x178674f25170501,0x2198,0x1),(0x1a8674f30170501,0x2188,0x1),(0x1684f30170501,0x2500,0x1),(0x16f4f30170501,0x42301a0,0x1),(0x1a3804a36170501,0x218a,0x1),(0x1a64a36170501,0x41e01a8,0x1),(0x1a35536170501,0x83c02401b0,0x1),(0x1a47836170501,0x21b8,0x1)],
[(0x1a57836170501,0x21c0,0x1),(0x1a67836170501,0x41f01c8,0x1),(0x1ad7836170501,0x42001d8,0x1),(0x1a37a36170501,0x43c05d8,0x1),(0x1a37e36170501,0x21e8,0x1),(0x1a38536170501,0x41f0128,0x1),(0x1a38d36170501,0x21f0,0x1),(0x1a38e36170501,0x42601f8,0x1)],
[(0x1a39336170501,0x2200,0x1),(0x1a89336170501,0x2208,0x1),(0x1a8a336170501,0x2210,0x1),(0x1ada336170501,0x4210218,0x1),(0x1a37838170501,0x44405e0,0x1),(0x1674f43170501,0x108c0464450508,0x1),(0x1a34a45170501,0x8480460510,0x1),(0x1a37845170501,0x84a0470518,0x1)],
[(0x17e674f170501,0x2248,0x1),(0x185674f170501,0x4290149,0x1),(0x191674f170501,0x2250,0x1),(0x192674f170501,0x42a2258,0x1),(0x178694f170501,0x2260,0x1),(0x1786f4f170501,0x4290268,0x1),(0x194784f170501,0x42b0278,0x1),(0x193804f170501,0x2280,0x1)],
[(0x19d786451170501,(readLimbs [0x1a80d086803000f0,0x2401241880380c8026,0x406004]),0x1),(0x1a38e78170501,0x42c0288,0x1),(0x1a38d7e170501,0x2290,0x1),(0x178674f190501,0x45305e8,0x1),(0x1a378361a0501,0x87004405f0,0x1),(0x178674f1a0501,0x89804c25f8,0x1),(0x180614a251c0501,0x219a,0x1),(0x18a4a301c0501,0x21a2,0x1)],
[(0x1ab4a301c0501,0x21aa,0x1),(0x1674f301c0501,0x1,0x1),(0x16755301c0501,0x1,0x1),(0x18055301c0501,0x21a4,0x1),(0x1a355301c0501,0x2120,0x1),(0x1a855301c0501,0x21b2,0x1),(0x1a961301c0501,0x4374600,0x1),(0x1aa61301c0501,0x21c2,0x1)],
[(0x1ab61301c0501,0x21ca,0x1),(0x1ac61301c0501,0x21d2,0x1),(0x1ad61301c0501,0x21da,0x1),(0x1a862301c0501,0x21e2,0x1),(0x1a863301c0501,0x21ea,0x1),(0x1a872301c0501,0x21f2,0x1),(0x1a37e301c0501,0x1,0x1),(0x1a385301c0501,0x2128,0x1)],
[(0x1a393301c0501,0x220a,0x1),(0x1a893301c0501,0x2202,0x1),(0x1a8a3301c0501,0x2212,0x1),(0x1ada8301c0501,0x221a,0x1),(0x1a861331c0501,0x87a8540608,0x1),(0x1a34a361c0501,0x1,0x1),(0x1a861361c0501,0x2222,0x1),(0x1a378361c0501,0x22a2,0x1)],
[(0x19f78613f1c0501,0x1,0x1),(0x19f613f1c0501,0x1,0x1),(0x1674a431c0501,0x2119,0x1),(0x1804a431c0501,0x222a,0x1),(0x1a34a431c0501,0x1,0x1),(0x1a84a431c0501,0x2232,0x1),(0x1a861431c0501,0x223a,0x1),(0x1a378431c0501,0x1,0x1)],
[(0x1a861451c0501,0x8908554528,0x1),(0x182614a1c0501,0x2262,0x1),(0x18a614a1c0501,0x226a,0x1),(0x18b614a1c0501,0x2272,0x1),(0x194614a1c0501,0x227a,0x1),(0x180634a1c0501,0x224a,0x1),(0x17e674a1c0501,0x1,0x1),(0x180674a1c0501,0x224c,0x1)],
[(0x185674a1c0501,0x2149,0x1),(0x193674a1c0501,0x2282,0x1),(0x180764a1c0501,0x2252,0x1),(0x193804a1c0501,0x2254,0x1),(0x194804a1c0501,0x225c,0x1),(0x180614c1c0501,0x44942b0,0x1),(0x180614f1c0501,0x2264,0x1),(0x178674f1c0501,0x22b2,0x1)],
[(0x18061551c0501,0x226c,0x1),(0x17867551c0501,0x1,0x1),(0x18061581c0501,0x44e82ba,0x1),(0x1a872611c0501,0x4514292,0x1),(0x18076611c0501,0x44f8284,0x1),(0x1958d721c0501,0x1,0x1),(0x19593721c0501,0x1,0x1),(0x19591761c0501,0x1,0x1)],
[(0x195938d1c0501,0x1,0x1),(0x180614a1d0501,0x4534610,0x1),(0x1a861301e0501,0x4540618,0x1),(0x180614a1e0501,0x4560620,0x1),(0x17e614a240501,0x22b4,0x1),(0x188614a240501,0x22bc,0x1),(0x180614a2f250501,0x104c0b085b0538,0x1),(0x178674a2f250501,0x103c82805b4540,0x1)],
[(0x178674f30250501,0x41702c8,0x1),(0x180614a36250501,0x41b02ca,0x1),(0x180614f4a250501,0x22d1,0x1),(0x178674f4a250501,0x22d4,0x1),(0x1807e614a250501,0x45a42d3,0x1),(0x17e78674a250501,0x1,0x1),(0x178674f250501,(readLimbs [0xf200016014c08f0168,0x103401e]),0x1),(0x19578674f250501,0x81c05c0548,0x1)],
[(0x178614a3e2f0501,0x105002845b82dd,0x1),(0x19580614a2f0501,0x41502e2,0x1),(0x19578674a2f0501,0x1,0x1),(0x1a3784a2f0501,0x1,0x1),(0x1a3804a36300501,0x22ea,0x1),(0x1674f43300501,0x1,0x1),(0x1a86145300501,0x4690560,0x1),(0x1a8674f4a300501,0x2358,0x1)],
[(0x1957e664a300501,0x2048,0x1),(0x1a37e674a300501,0x1,0x1),(0x1a87e674a300501,0x1,0x1),(0x1a3807e4a300501,0x1,0x1),(0x19b804a300501,0x45e0628,0x1),(0x1a1804a300501,0x22f8,0x1),(0x1ab804a300501,0x22fd,0x1),(0x1af804a300501,0x22f5,0x1)],
[(0x1b2804a300501,0x2305,0x1),(0x199814a300501,0x8c20ab0630,0x1),(0x1998a4a300501,0x2310,0x1),(0x1a88a4a300501,0x2360,0x1),(0x1af8a4a300501,0x2368,0x1),(0x1b18a4a300501,0x2318,0x1),(0x199904a300501,0x2320,0x1),(0x1b1994a300501,0x2328,0x1)],
[(0x1b2994a300501,0x2330,0x1),(0x1afa84a300501,0x2370,0x1),(0x1b2a84a300501,0x2378,0x1),(0x1afab4a300501,0x2338,0x1),(0x1b1ab4a300501,0x2380,0x1),(0x199804b300501,0x461a558,0x1),(0x199804c300501,0x45e0388,0x1),(0x19578674e300501,0x82c00a0390,0x1)],
[(0x19978674f300501,0x2058,0x1),(0x19f78674f300501,0x2058,0x1),(0x1a878674f300501,0x8160010398,0x1),(0x17e674f300501,0x1,0x1),(0x1957e674f300501,0x2060,0x1),(0x18d674f300501,0x1,0x1),(0x191674f300501,0x1,0x1),(0x192674f300501,0x1,0x1)],
[(0x1a895674f300501,0x40e03a0,0x1),(0x199674f300501,0x1,0x1),(0x1a8674f300501,(readLimbs [0x1903a82a80300900170,0x20700040ba]),0x1),(0x178694f300501,0x1,0x1),(0x194784f300501,0x1,0x1),(0x193804f300501,0x1,0x1),(0x1998055300501,0x2315,0x1),(0x19f8055300501,0x1,0x1)],
[(0x199805d300501,0x464a3b0,0x1),(0x1a3857e300501,0x2160,0x1),(0x1a3997e300501,0x232c,0x1),(0x1a6997e300501,0x466833c,0x1),(0x19578674f310501,0x10600160770638,0x1),(0x199804a330501,0x4710640,0x1),(0x19578674f330501,0x4190058,0x1),(0x19580614a350501,0x41a0342,0x1)],
[(0x1a8614a3f360501,0x1,0x1),(0x1a3784a3f360501,0x1,0x1),(0x1a34a43360501,0x1,0x1),(0x1a86143360501,0x1,0x1),(0x1a37843360501,0x234a,0x1),(0x1a34a45360501,0x1,0x1),(0x1a37845360501,0x10980d487845b0,0x1),(0x1957f614a360501,0x41c0394,0x1)],
[(0x1a380614a360501,0x410039a,0x1),(0x1a880614a360501,0x1,0x1),(0x19578664a360501,0x1,0x1),(0x1a378674a360501,0x2088,0x1),(0x1957e674a360501,0x1,0x1),(0x1996b4a360501,0x2580,0x1),(0x1a380784a360501,0x402035c,0x1),(0x1a5784a360501,0x1,0x1)],
[(0x1ad784a360501,0x1,0x1),(0x1a37e4a360501,0x1,0x1),(0x1a395804a360501,0x23a2,0x1),(0x1a3804a360501,(readLimbs [0x81d03aa2b40440910178,0x20900080d6]),0x1),(0x1a38d4a360501,0x1,0x1),(0x1a38e4a360501,0x1,0x1),(0x1a3914a360501,0x2588,0x1),(0x1a3934a360501,0x1,0x1)],
[(0x1a8934a360501,0x1,0x1),(0x1a3994a360501,0x2590,0x1),(0x1a8a34a360501,0x1,0x1),(0x1ada34a360501,0x1,0x1),(0x19580614c360501,0x20e8,0x1),(0x19578674f360501,0x2058,0x1),(0x1996155360501,0x41e0598,0x1),(0x1956b55360501,0x20f0,0x1)],
[(0x1997e61360501,0x238c,0x1),(0x1998561360501,0x20f8,0x1),(0x1a88561360501,0x2100,0x1),(0x1998d61360501,0x23b4,0x1),(0x1a89961360501,0x1,0x1),(0x199786b360501,0x1,0x1),(0x1a3786b360501,0x2364,0x1),(0x195856b360501,0x20f8,0x1)],
[(0x195936b360501,0x1,0x1),(0x1959176360501,0x1,0x1),(0x1a38578360501,0x4200160,0x1),(0x1a39978360501,0x2374,0x1),(0x1a6a378360501,0x84206f8384,0x1),(0x1959385360501,0x2100,0x1),(0x19580614a370501,0x8440774648,0x1),(0x1a3784a380501,0x2650,0x1)],
[(0x1958a4a430501,0x23c8,0x1),(0x195904a430501,0x23d0,0x1),(0x1958055430501,0x23cd,0x1),(0x195805d430501,0x23d5,0x1),(0x1956155450501,0x42405b8,0x1),(0x1958561450501,0x2128,0x1),(0x1958861450501,0x1,0x1),(0x1958d61450501,0x1,0x1)],
[(0x1958e61450501,0x2130,0x1),(0x18061584a0501,0x23e1,0x1),(0x17e615a4a0501,0x23d8,0x1),(0x199805d4a0501,0x2408,0x1),(0x18a7e614a0501,0x23e2,0x1),(0x18b7e614a0501,0x23ea,0x1),(0x18882614a0501,0x23f0,0x1),(0x19584614a0501,0x23f8,0x1)],
[(0x19988614a0501,0x2400,0x1),(0x17e6b674a0501,0x1,0x1),(0x1857e674a0501,0x2159,0x1),(0x1957e6a4a0501,0x23fa,0x1),(0x195806a4a0501,0x2418,0x1),(0x1997e6b4a0501,0x2402,0x1),(0x199806b4a0501,0x2420,0x1),(0x1958a6b4a0501,0x2428,0x1)],
[(0x1a38e784a0501,0x1,0x1),(0x1a38d7e4a0501,0x1,0x1),(0x1998d804a0501,0x240d,0x1),(0x19990804a0501,0x2415,0x1),(0x19590854a0501,0x2161,0x1),(0x1958d8a4a0501,0x1,0x1),(0x195908a4a0501,0x2430,0x1),(0x17867554f0501,0x23e4,0x1)],
[(0x17867584f0501,0x85447d83f5,0x1),(0x18578674f0501,0x42b0159,0x1),(0x195805d550501,0x1,0x1),(0x1957e6b550501,0x242c,0x1),(0x1957e76550501,0x1,0x1),(0x1957e765d0501,0x1,0x1),(0x1a37836170701,0x25d8,0x1),(0x178674f170701,0x45305e8,0x1)],
[(0x1a861301c0701,0x2600,0x1),(0x180614a1c0701,0x2610,0x1),(0x199804a300701,0x461a630,0x1),(0x178674f300701,0x1,0x1),(0x19578674f300701,0x21700b400a0770638,0x1),(0x19580614a360701,0x42f0648,0x1),(0x1a86133170b01,0x22a0,0x1),(0x1a37833170b01,0x1,0x1)],
[(0x180614c170b01,0x22b0,0x1),(0x178674c170b01,0x1,0x1),(0x1a861301a0b01,0x1,0x1),(0x1a378301a0b01,0x2220,0x1),(0x180614a1a0b01,0x1,0x1),(0x178674a1a0b01,0x2261,0x1),(0x178614c210b01,0x1,0x1),(0x178614a230b01,0x1,0x1)],
[(0x180614c300b01,0x1,0x1),(0x178674c300b01,0x1,0x1),(0x19b7861300b01,0x1,0x1),(0x1a8614a330b01,0x2658,0x1),(0x1a3784a330b01,0x2660,0x1),(0x1997861330b01,0x1,0x1),(0x1957e634a1301,0x11fc0fe8832668,0x1),(0x1957e614a1501,0x23fa,0x1)],
[(0x1674f301a1701,0x10d00684450688,0x1),(0x1a34a361a1701,0x10d406c0460690,0x1),(0x1a378361a1701,0x8720470698,0x1),(0x178674f1a1701,0x89a04d26a0,0x1),(0x196804c301701,0x1,0x1),(0x197804c301701,0x22f0,0x1),(0x199804c301701,0x8c4062a6a8,0x1),(0x19f804c301701,0x22f8,0x1)],
[(0x1a0804c301701,0x460031d,0x1),(0x195814c301701,0x4610670,0x1),(0x1958a4c301701,0x46203c8,0x1),(0x195904c301701,0x46403d0,0x1),(0x1b1954c301701,0x2328,0x1),(0x1aea84c301701,0x1,0x1),(0x1957b6451301701,(readLimbs [0xc17020c10488200101f8,0x805406401400b005902c,0x20c]),0x1),(0x1a86136331701,0x2348,0x1)],
[(0x1a86138331701,0x8d40780678,0x1),(0x1a8804a331701,0x2360,0x1),(0x1ae804a331701,0x1,0x1),(0x1aea84a331701,0x2370,0x1),(0x1b1a84a331701,0x46f0380,0x1),(0x195804c331701,0x2388,0x1),(0x19578674f331701,0x2188,0x1),(0x195805d331701,0x23b0,0x1)],
[(0x195804c431701,0x8f2079a6b0,0x1),(0x17e67634a1701,0x23e0,0x1),(0x17e69634a1701,0x47d03f2,0x1),(0x1997e634a1701,0x120010088426b8,0x1),(0x19588634a1701,0x4800429,0x1),(0x195805d4c1701,0x2408,0x1),(0x195805f4c1701,0x4820435,0x1),(0x195806b4c1701,0x908085042d,0x1)],
[(0x1957e634a1901,0x1,0x1),(0x1674a301c1a01,0x21a1,0x1),(0x1a34a301c1a01,0x2230,0x1),(0x1a861301c1a01,0x223a,0x1),(0x180614a1c1a01,0x226c,0x1),(0x1a378301e1a01,0x8900550720,0x1),(0x178674a1e1a01,0x89c4570728,0x1),(0x1a37836301a01,0x87c06946d0,0x1)],
[(0x197804a301a01,0x1,0x1),(0x199804a301a01,0x2315,0x1),(0x1a8804a301a01,0x1,0x1),(0x1ae804a301a01,0x1,0x1),(0x1aea84a301a01,0x1,0x1),(0x195804c301a01,0x22f0,0x1),(0x178674f301a01,0x1,0x1),(0x19578674f301a01,0x2198,0x1)],
[(0x1958055301a01,0x1,0x1),(0x1a37e78301a01,0x4510290,0x1),(0x195804a331a01,0x1,0x1),(0x199614a361a01,0x43506e0,0x1),(0x1956b4a361a01,0x43506e8,0x1),(0x1a3784a361a01,0x1,0x1),(0x1956155361a01,0x43606f0,0x1),(0x1967861361a01,0x21b8,0x1)],
[(0x1977861361a01,0x21c0,0x1),(0x1997861361a01,0x21c8,0x1),(0x19b7861361a01,0x87406d8730,0x1),(0x1a37861361a01,0x4400364,0x1),(0x1a87861361a01,0x43b0208,0x1),(0x1957a61361a01,0x43c0700,0x1),(0x1957e61361a01,0x21e8,0x1),(0x1958d61361a01,0x21f0,0x1)],
[(0x1958e61361a01,0x21f8,0x1),(0x1959361361a01,0x2200,0x1),(0x1a89561361a01,0x2210,0x1),(0x1957862361a01,0x4370700,0x1),(0x1957863361a01,0x21c0,0x1),(0x195786b361a01,0x21c8,0x1),(0x195786c361a01,0x43a036c,0x1),(0x1959378361a01,0x43b0208,0x1)],
[(0x1a39578361a01,0x4420374,0x1),(0x1a378361a01,(readLimbs [0x6a42400dc0780db06c0,0x110c07605101f81be074]),0x1),(0x1957861381a01,0x2220,0x1),(0x195804a431a01,0x23cd,0x1),(0x195614a451a01,0x4460718,0x1),(0x1957861451a01,0x2238,0x1),(0x1957861461a01,0x4480738,0x1),(0x178674f4a1a01,0x44a03e4,0x1)],
[(0x1807e614a1a01,0x1,0x1),(0x1997e614a1a01,0x2402,0x1),(0x1957e634a1a01,0x1,0x1),(0x17e78674a1a01,0x44f2281,0x1),(0x1957e6b4a1a01,0x1,0x1),(0x195806b4a1a01,0x242d,0x1),(0x19590784a1a01,0x2289,0x1),(0x1958d804a1a01,0x2291,0x1)],
[(0x178674f1a01,(readLimbs [0x7da2701f609c4d90298,0x44f025913c896]),0x1),(0x19578674f1a01,0x1,0x1),(0x178614a231e01,0x1,0x1),(0x1977861301e01,0x1,0x1),(0x19b7861301e01,0x1,0x1),(0x1957861331e01,0x22a0,0x1),(0x1957861441e01,0x22a8,0x1),(0x1957e634a2501,0x2758,0x1)],
[(0x1957e614a2b01,0x1,0x1),(0x199804a333001,0x8c94760788,0x1),(0x19578674f333001,0x8ba0590790,0x1),(0x195804c433001,0x8f407aa798,0x1),(0x199804c4a3001,0x45f0408,0x1),(0x1af98614a3001,0x1,0x1),(0x1af9c614a3001,0x1,0x1),(0x17e67634a3001,0x1,0x1)],
[(0x1957e67634a3001,0x22d0,0x1),(0x17e69634a3001,0x1,0x1),(0x1977e634a3001,0x1,0x1),(0x1997e634a3001,0x1,0x1),(0x1a37e634a3001,0x1,0x1),(0x1a57e634a3001,0x1,0x1),(0x1958e634a3001,0x1,0x1),(0x1aa95634a3001,0x1,0x1)],
[(0x1a898634a3001,0x1,0x1),(0x19998674a3001,0x232b,0x1),(0x19c99674a3001,0x8ccc676768,0x1),(0x19580554c3001,0x22f8,0x1),(0x19580574c3001,0x8c0063a435,0x1),(0x19995804c3001,0x8ca065a770,0x1),(0x199804c3001,(readLimbs [0x8203253bc0c2061a760,0x11980c1466a30020a8c8]),0x1),(0x1957e634a3101,0x1,0x1)],
[(0x19580614a363301,0x1,0x1),(0x1a8614a363301,0x1,0x1),(0x1997861363301,0x1,0x1),(0x1a8614a383301,0x27b8,0x1),(0x195804a433301,0x23d5,0x1),(0x1957861453301,0x2348,0x1),(0x1957861463301,0x46a07c0,0x1),(0x19578674f4a3301,0x2358,0x1)],
[(0x195807e614a3301,0x1,0x1),(0x1987e614a3301,0x1,0x1),(0x1a87e614a3301,0x1,0x1),(0x1a898614a3301,0x1,0x1),(0x1aaa8614a3301,0x1,0x1),(0x1957e634a3301,0x1,0x1),(0x1957e724a3301,0x1,0x1),(0x1958a784a3301,0x2360,0x1)],
[(0x1af95784a3301,0x46e07a8,0x1),(0x1ae99784a3301,0x1,0x1),(0x19585804a3301,0x1,0x1),(0x19578674f3301,0x47403981d40b20f403b8,0x1),(0x1957861443801,0x23c0,0x1),(0x1957e63554a01,0x1,0x1),(0x1957e635d4a01,0x23d8,0x1),(0x1957e6b634a01,0x1,0x1)],
[(0x1957e6c634a01,0x1,0x1),(0x1957e72634a01,0x1,0x1),(0x1957e73634a01,0x1,0x1),(0x1a8614a310d0802,0x24d4,0x1),(0x1a3784a310d0802,0x49784cc,0x1),(0x195614a310d0803,0x4870439,0x1),(0x178614a250d0804,0x12201120882449,0x1),(0x1a8614a300d0804,0x91408a24d4,0x1)],
[(0x1a3784a300d0804,0x91608c24cc,0x1),(0x19580614a300804,0x9160880470,0x1),(0x19578674a300804,0x9140890468,0x1),(0x19578614a3f0804,0x48c0471,0x1),(0x180614a25080705,0x1,0x1),(0x178674a25080705,0x2478,0x1),(0x1a8674a30080705,0x2480,0x1),(0x1a3804a30080705,0x2488,0x1)],
[(0x19f78613f080705,0x2489,0x1),(0x1674f30170705,0x1,0x1),(0x1a34a36170705,0x1,0x1),(0x1a37836170705,0x4bc05f0,0x1),(0x178674f170705,0x25f8,0x1),(0x1a861301c0705,0x4c10618,0x1),(0x180614a1c0705,0x2620,0x1),(0x199804a300705,0x4c50640,0x1)],
[(0x178674f300705,0x1,0x1),(0x19578674f300705,0x4900478,0x1),(0x19580614a360705,0x2488,0x1),(0x1a3784a360705,0x2650,0x1),(0x19176190d0805,0x1,0x1),(0x18c614a260d0805,0x492049824892649584ad,0x1),(0x1a8614a260d0805,0x49404a1,0x1),(0x1aba64a300d0805,0x1,0x1)],
[(0x1a6a1300d0805,0x1,0x1),(0x18c614a310d0805,0x1,0x1),(0x1a8674a310d0805,0x1,0x1),(0x1a8a34a310d0805,0x1,0x1),(0x1a8614a340d0805,0x1,0x1),(0x1a3784a340d0805,0x1,0x1),(0x199725d0d0805,0x1,0x1),(0x199765d0d0805,0x1,0x1)],
[(0x1a8614a310f0805,0x90ec9c24f4,0x1),(0x19f7861310f0805,0x49d24ec,0x1),(0x180614a140805,0x24fa,0x1),(0x1684b30170805,0x2500,0x1),(0x1a39f3f170805,0x2520,0x1),(0x1674a43190805,0x2508,0x1),(0x1a34a43190805,0x2510,0x1),(0x1a86143190805,0x251a,0x1)],
[(0x180674a190805,0x1,0x1),(0x193674a190805,0x1,0x1),(0x1959176190805,0x1,0x1),(0x1a8a34a30210805,0x1,0x1),(0x1624b30210805,0x1,0x1),(0x1a39f30210805,0x2521,0x1),(0x1a8614a31210805,0x1,0x1),(0x195725d210805,0x1,0x1)],
[(0x195765d210805,0x1,0x1),(0x1957672210805,0x1,0x1),(0x180614a26250805,0x492049a25414e0a64542,0x1),(0x178614a3e260805,0x492049229c9504a78544,0x1),(0x19580614a260805,0x494454a,0x1),(0x1a8614a260805,0x1,0x1),(0x1a8674a31300805,0x2550,0x1),(0x1af674a300805,0x1,0x1)],
[(0x1af6f4a300805,0x2570,0x1),(0x1afa34a300805,0x2578,0x1),(0x1afa64a300805,0x1,0x1),(0x19c614b300805,0x1,0x1),(0x199624b300805,0x1,0x1),(0x199674b300805,0x1,0x1),(0x1996b4b300805,0x2580,0x1),(0x199724b300805,0x1,0x1)],
[(0x199764b300805,0x1,0x1),(0x1a8764b300805,0x49b058a,0x1),(0x199774b300805,0x1,0x1),(0x1a3994b300805,0x2590,0x1),(0x1a6994b300805,0x1,0x1),(0x1996156300805,0x2598,0x1),(0x1afab61300805,0x1,0x1),(0x1997a62300805,0x4ab255c,0x1)],
[(0x1a8614a3f310805,0x1,0x1),(0x19f78613f310805,0x1,0x1),(0x1a8614a40310805,0x90ecb405aa,0x1),(0x19f786140310805,0x92c0b525ac,0x1),(0x1a86143310805,0x2560,0x1),(0x1a867614a310805,0x1,0x1),(0x1957f614a310805,0x24ba,0x1),(0x1a880614a310805,0x1,0x1)],
[(0x1aa614a310805,0x1,0x1),(0x1ad614a310805,0x1,0x1),(0x1a8634a310805,0x1,0x1),(0x1a8764a310805,0x24d8,0x1),(0x1a3934a310805,0x1,0x1),(0x1a8a34a310805,0x1,0x1),(0x1ada34a310805,0x1,0x1),(0x1959176310805,0x1,0x1)],
[(0x199784b330805,0x1,0x1),(0x1a8614a340805,0x2658,0x1),(0x1a3784a340805,0x2660,0x1),(0x19578614a3d0805,0x93209944d0,0x1),(0x19f7861403f0805,0x4ad256c,0x1),(0x199674a3f0805,0x1,0x1),(0x1996b4a3f0805,0x1,0x1),(0x199724a3f0805,0x1,0x1)],
[(0x1a3994a3f0805,0x1,0x1),(0x19961553f0805,0x1,0x1),(0x1956b553f0805,0x1,0x1),(0x19576553f0805,0x1,0x1),(0x1998d613f0805,0x1,0x1),(0x19f99613f0805,0x2579,0x1),(0x195766b3f0805,0x1,0x1),(0x1956b4b430805,0x1,0x1)],
[(0x195724b430805,0x1,0x1),(0x1956156430805,0x25b8,0x1),(0x1956b4a470805,0x1,0x1),(0x1956f4a470805,0x1,0x1),(0x195724a470805,0x1,0x1),(0x195754a470805,0x1,0x1),(0x1a8615e4a0805,0x24d8,0x1),(0x19578615b510805,0x1,0x1)],
[(0x1959161560805,0x1,0x1),(0x19591615e0805,0x24da,0x1),(0x178614a250f0a05,0x4b885c5,0x1),(0x1a8614a300f0a05,0x25d4,0x1),(0x1a3784a300f0a05,0x49e25cc,0x1),(0x1684a30170a05,0x2500,0x1),(0x1a86230170a05,0x25da,0x1),(0x1a47830170a05,0x2602,0x1)],
[(0x1a86136170a05,0x25e2,0x1),(0x1a37836170a05,0x260a,0x1),(0x180614a190a05,0x25ea,0x1),(0x178674a190a05,0x2612,0x1),(0x1a861301c0a05,0x25f2,0x1),(0x1a378301c0a05,0x261a,0x1),(0x180614a1c0a05,0x25fa,0x1),(0x178674a1c0a05,0x2622,0x1)],
[(0x1624a30210a05,0x1,0x1),(0x178614a220a05,0x2614,0x1),(0x178614a240a05,0x2624,0x1),(0x19c7861300a05,0x262c,0x1),(0x1997862300a05,0x4ab2634,0x1),(0x19580614a310a05,0x49d063a,0x1),(0x19578674a310a05,0x49c064a,0x1),(0x1a8614a360a05,0x2652,0x1)],
[(0x1a3784a360a05,0x1,0x1),(0x1997861360a05,0x2644,0x1),(0x19578614a400a05,0x49e064c,0x1),(0x199614b300b05,0x1,0x1),(0x1a8614a310b05,0x2658,0x1),(0x1a3784a310b05,0x2660,0x1),(0x17e614a191105,0x1,0x1),(0x178614a1d1105,0x1,0x1)],
[(0x19c614a301105,0x1,0x1),(0x1af784a301105,0x1,0x1),(0x199804a301105,0x1,0x1),(0x199614a361105,0x1,0x1),(0x1997861361105,0x1,0x1),(0x1957e614a1405,0x2668,0x1),(0x1674f30191705,0x4a10688,0x1),(0x1a34a36191705,0x4a20690,0x1)],
[(0x1a37836191705,0x4a30698,0x1),(0x178674f191705,0x26a0,0x1),(0x195814b301705,0x4ab0670,0x1),(0x1a86136311705,0x2560,0x1),(0x1a37836311705,0x26d0,0x1),(0x1a37837361705,0x96c0cf46d8,0x1),(0x1a34b4a361705,0x1,0x1),(0x1ae674a361705,0x1,0x1)],
[(0x1aea34a361705,0x2578,0x1),(0x197614b361705,0x1,0x1),(0x199614b361705,0x9600b306e0,0x1),(0x195624b361705,0x1,0x1),(0x1956b4b361705,0x4b006e8,0x1),(0x195764b361705,0x1,0x1),(0x195774b361705,0x1,0x1),(0x1a3954b361705,0x2590,0x1)],
[(0x1956156361705,0x9660b706f0,0x1),(0x1aea861361705,0x26f8,0x1),(0x1957a62361705,0x2700,0x1),(0x1aea378361705,0x2708,0x1),(0x195904a421705,0x2710,0x1),(0x195614b451705,0x4b70718,0x1),(0x1957e764b1705,0x1,0x1),(0x19d957864511705,0x2680,0x2178)],
[(0x1674a301c1905,0x1,0x1),(0x1804a301c1905,0x268a,0x1),(0x1a34a301c1905,0x2510,0x1),(0x1a84a301c1905,0x2692,0x1),(0x1a861301c1905,0x269a,0x1),(0x1a378301c1905,0x2518,0x1),(0x180614a1c1905,0x26a2,0x1),(0x178674a1c1905,0x1,0x1)],
[(0x199804a301905,0x26a8,0x1),(0x199614a361905,0x2598,0x1),(0x1997861361905,0x1,0x1),(0x195804a431905,0x26b0,0x1),(0x195614a451905,0x4a205b8,0x1),(0x1957861451905,0x2518,0x1),(0x1807e614a1905,0x1,0x1),(0x1997e614a1905,0x26b8,0x1)],
[(0x1a861301d1c05,0x94a0d84722,0x1),(0x180614a1d1c05,0x4d9472a,0x1),(0x1a86131301c05,0x4ac06d2,0x1),(0x1ae674a301c05,0x1,0x1),(0x1aea34a301c05,0x1,0x1),(0x197614b301c05,0x1,0x1),(0x198614b301c05,0x1,0x1),(0x199614b301c05,0x1,0x1)],
[(0x19c614b301c05,0x1,0x1),(0x195624b301c05,0x1,0x1),(0x195724b301c05,0x1,0x1),(0x195764b301c05,0x1,0x1),(0x195774b301c05,0x1,0x1),(0x199784b301c05,0x26e2,0x1),(0x195854b301c05,0x26ea,0x1),(0x1a3954b301c05,0x1,0x1)],
[(0x1956156301c05,0x25b8,0x1),(0x1957856301c05,0x26f2,0x1),(0x1aea861301c05,0x270a,0x1),(0x1957a62301c05,0x2702,0x1),(0x1aea378301c05,0x26fa,0x1),(0x1a8614a311c05,0x1,0x1),(0x195614b361c05,0x1,0x1),(0x197614a3f1c05,0x1,0x1)],
[(0x198614a3f1c05,0x1,0x1),(0x199614a3f1c05,0x1,0x1),(0x19c614a3f1c05,0x4ae2740,0x1),(0x195674a3f1c05,0x1,0x1),(0x195724a3f1c05,0x1,0x1),(0x195754a3f1c05,0x2712,0x1),(0x195764a3f1c05,0x1,0x1),(0x199784a3f1c05,0x1,0x1)],
[(0x195854a3f1c05,0x1,0x1),(0x1a3954a3f1c05,0x4a406fc,0x1),(0x195614f3f1c05,0x1,0x1),(0x19561553f1c05,0x1,0x1),(0x19578553f1c05,0x1,0x1),(0x19561583f1c05,0x4ae274a,0x1),(0x19576613f1c05,0x1,0x1),(0x1958d613f1c05,0x1,0x1)],
[(0x19f95613f1c05,0x9480af270c,0x1),(0x19578723f1c05,0x1,0x1),(0x195614a421c05,0x1,0x1),(0x195614b431c05,0x1,0x1),(0x195784b431c05,0x271a,0x1),(0x195614b451c05,0x1,0x1),(0x195614a471c05,0x1,0x1),(0x195784a471c05,0x1,0x1)],
[(0x195614a491c05,0x2752,0x1),(0x19561604a1c05,0x1,0x1),(0x19591614b1c05,0x1,0x1),(0x19578764b1c05,0x1,0x1),(0x178614a221d05,0x1,0x1),(0x178614a241d05,0x272c,0x1),(0x19c7861301d05,0x2732,0x1),(0x1957861451d05,0x4a5073a,0x1)],
[(0x198614a302405,0x1,0x1),(0x19c614a302405,0x1,0x1),(0x1af784a302405,0x2744,0x1),(0x1958a4a302405,0x274d,0x1),(0x195614a362405,0x1,0x1),(0x195614a452405,0x1,0x1),(0x1957861452405,0x2754,0x1),(0x1ae9878614a2505,0x1,0x1)],
[(0x1957e614a2605,0x2758,0x1),(0x19578614a3e2f05,0x1,0x1),(0x199804a313005,0x4ec0788,0x1),(0x19578674f313005,0x4aa0790,0x1),(0x199614b363005,0x1,0x1),(0x195614b453005,0x1,0x1),(0x1af98614a3005,0x1,0x1),(0x1af9c614a3005,0x1,0x1)],
[(0x1af95624a3005,0x1,0x1),(0x1ae99624a3005,0x1,0x1),(0x1af99624a3005,0x1,0x1),(0x1af96784a3005,0x27a8,0x1),(0x1af98784a3005,0x27b0,0x1),(0x1af9a784a3005,0x276c,0x1),(0x1af9c784a3005,0x1,0x1),(0x19996804a3005,0x2770,0x1)],
[(0x19a99804a3005,0x4ed4778,0x1),(0x1957e764b3005,0x1,0x1),(0x1997864513005,0x2780,0x1),(0x19580614a363105,0x2792,0x1),(0x1a8614a363105,0x1,0x1),(0x1a3784a363105,0x1,0x1),(0x1997861363105,0x278c,0x1),(0x195804a433105,0x2798,0x1)],
[(0x1957861453105,0x2560,0x1),(0x195807e614a3105,0x1,0x1),(0x1987e614a3105,0x1,0x1),(0x1a87e614a3105,0x1,0x1),(0x1a898614a3105,0x1,0x1),(0x1aaa8614a3105,0x1,0x1),(0x1a37e784a3105,0x1,0x1),(0x19580614a373605,0x4ad07a2,0x1)],
[(0x1a3784a373605,0x27ba,0x1),(0x199614a3f3605,0x1,0x1),(0x199784a3f3605,0x1,0x1),(0x195614b433605,0x1,0x1),(0x195614b453605,0x1,0x1),(0x195614a473605,0x1,0x1),(0x195784a473605,0x1,0x1),(0x195614a493605,0x27ca,0x1)],
[(0x1a3784b4a3605,0x2588,0x1),(0x19561594a3605,0x1,0x1),(0x1af95614a3605,0x4af07b2,0x1),(0x1ae99614a3605,0x1,0x1),(0x19591614b3605,0x2588,0x1),(0x19995614b3605,0x2590,0x1),(0x19578764b3605,0x1,0x1),(0x1999678613605,0x27ac,0x1)],
[(0x1ae9978613605,0x27b4,0x1),(0x19578614a403705,0x9680b505a9,0x1),(0x1957861453705,0x4b607c2,0x1),(0x195614a454205,0x1,0x1),(0x1957861454205,0x27cc,0x1),(0x1a86130170a07,0x1,0x1),(0x180614a170a07,0x2610,0x1),(0x178614a210a07,0x1,0x1)],
[(0x180614a300a07,0x1,0x1),(0x19580614a300a07,0x9728b80648,0x1),(0x1997861300a07,0x4c62634,0x1),(0x19578614a3f0a07,0x25d0,0x1),(0x1674a30170b07,0x1,0x1),(0x1a34a30170b07,0x1,0x1),(0x1a86130170b07,0x2618,0x1),(0x1a37830170b07,0x25e0,0x1)],
[(0x180614a170b07,0x2620,0x1),(0x178674a170b07,0x1,0x1),(0x1614a30210b07,0x1,0x1),(0x178614a210b07,0x1,0x1),(0x180614a300b07,0x1,0x1),(0x199614a300b07,0x1,0x1),(0x1a8614a300b07,0x2658,0x1),(0x178674a300b07,0x1,0x1)],
[(0x1a3784a300b07,0x4ca0660,0x1),(0x1997861300b07,0x1,0x1),(0x196804a301707,0x1,0x1),(0x197804a301707,0x2628,0x1),(0x195814a301707,0x4c60670,0x1),(0x195804a331707,0x2640,0x1),(0x197614a361707,0x1,0x1),(0x1967861361707,0x1,0x1)],
[(0x1977861361707,0x1,0x1),(0x1957a61361707,0x25d8,0x1),(0x1957861381707,0x25e0,0x1),(0x195804a301a07,0x2628,0x1),(0x1957861361a07,0x25f0,0x1),(0x1957e614a1a07,0x1,0x1),(0x197614a301c07,0x1,0x1),(0x1967861301c07,0x2600,0x1)],
[(0x1977861301c07,0x1,0x1),(0x1957a61301c07,0x2600,0x1),(0x1957861331c07,0x2608,0x1),(0x1957861301e07,0x2618,0x1),(0x19578614a1e07,0x1,0x1),(0x1977e614a3007,0x1,0x1),(0x1957e614a3307,0x1,0x1),(0x19778614a3607,0x1,0x1)],
[(0x19578614a3807,0x2650,0x1),(0x178614a19100b,0x1,0x1),(0x199614a30100b,0x1,0x1),(0x199784a30100b,0x1,0x1),(0x197614b30170b,0x1,0x1),(0x197614a3f170b,0x1,0x1),(0x198614a3f170b,0x1,0x1),(0x195784c3f170b,0x1,0x1)],
[(0x195784a41170b,0x1,0x1),(0x195784a3f1a0b,0x1,0x1),(0x19578614a1b0b,0x1,0x1),(0x197614a30210b,0x1,0x1),(0x198614a30210b,0x1,0x1),(0x195784c30210b,0x1,0x1),(0x195784a33210b,0x1,0x1),(0x195784a30230b,0x1,0x1)],
[(0x19778614a310b,0x1,0x1),(0x19578614a340b,0x4cb0660,0x1),(0x195804c301917,0x4d506b0,0x1),(0x1957e634a1917,0x26b8,0x1),(0x195614b361a17,0x13701ba0de0718,0x1),(0x195804c313017,0x4ec0798,0x1),(0x19896674a3017,0x1,0x1),(0x19695804c3017,0x2770,0x1)],
[(0x1957b64513017,0x4d00780,0x21f0),(0x195804a333117,0x2788,0x1),(0x1ae96784a3317,0x27a8,0x1),(0x1ae98784a3317,0x27b0,0x1),(0x1957864513317,0x1,0x1),(0x1957861383417,0x4cf07c0,0x1),(0x195784a413817,0x27c8,0x1),(0x1957e634b4a17,0x1,0x1)],
[(0x197967e614a17,0x1,0x1),(0x196957e634a17,0x1,0x1),(0x195804a301a19,0x1,0x1),(0x195614a361a19,0x4d206f0,0x1),(0x1957861361a19,0x2698,0x1),(0x1957e614a1a19,0x1,0x1),(0x1989778614a19,0x1,0x1),(0x1957861361b1a,0x9b00e60738,0x1)],
[(0x195614b301c1a,0x2718,0x1),(0x195614a3f1c1a,0x1,0x1),(0x195784a3f1e1a,0x9d08e90750,0x1),(0x1ae96784a301a,0x1,0x1),(0x1ae98784a301a,0x1,0x1),(0x195786451301a,0x1,0x1),(0x195786136311a,0x26d0,0x1),(0x195786137361a,0x4db07c2,0x1)],
[(0x195784a3f361a,0x1,0x1),(0x195786142361a,0x4e227cc,0x1),(0x19578614b361a,0x1,0x1),(0x195786151361a,0x1,0x1),(0x196957861361a,0x27ac,0x1),(0x1ae957861361a,0x9be0e107b4,0x1),(0x1989678614a1a,0x1,0x1),(0x1ae9878614a1a,0x1,0x1)],
[(0x1957861301e1b,0x4e40738,0x1),(0x19578614a1e1b,0x1,0x1),(0x195784a30231e,0x2750,0x1),(0x1957e634a3130,0x1,0x1),(0x1957e634b4a30,0x1,0x1),(0x1ae989778614a30,0x1,0x1),(0x197967e614a30,0x1,0x1),(0x196957e634a30,0x1,0x1)],
[(0x1957e614a3331,0x1,0x1),(0x1989778614a31,0x1,0x1),(0x1989678614a33,0x1,0x1),(0x1ae9878614a33,0x1,0x1),(0x19578614a3834,0x27b8,0x1)]
])

def level7 : PairedLayers := (pure7,mixed7)

set_option maxRecDepth 85000 in
set_option maxHeartbeats 0 in
def pure8 : PackedLayer := (7,[
[(0x19d78614a170d080500,(readLimbs [0x2441230ac066033219c,0x4000001002048]),0x1),(0x1957861513017080500,(readLimbs [0x83901ca0e807c049024a,0x2000004002]),0x1),(0x19e78614a170d080501,(readLimbs [0x404804409404a8256160,0x9004c040040010810,0x201]),0x1),(0x19d7a614a170d080501,0x4280141,0x1),(0x19d7b614a170d080501,0x405002909805202921a4,0x1),(0x19d85614a170d080501,(readLimbs [0x6204901e04e02a0151,0x8040030019018012]),0x1),(0x19985614a300d080501,(readLimbs [0xa005103205c02f0179,0x804]),0x1),(0x195856b4a300d080501,0x201802c01a40d8180,0x1)],
[(0x19585614a430d080501,(readLimbs [0xe007103e0620320191,0x804]),0x1),(0x19d78614a2117080501,(readLimbs [0x1080ca0dc06e83801f8,0x101c010009004a040832]),0x1),(0x1997861513017080501,(readLimbs [0x80c008806802281a4200,0x2020028014]),0x1),(0x19d7861513017080501,0x8240124000,0x1),(0x1957b61513017080501,0x80a0130252,0x1),(0x1958561513017080501,(readLimbs [0xb006803802801b00aa,0x1018014]),0x1),(0x1957861593017080501,(readLimbs [0xd407805483801580e2,0x203803001a]),0x1),(0x1957861514317080501,(readLimbs [0x80f00b007402c81d4208,0x202003801c]),0x1)],
[(0x19d7861514a17080501,0x82e01741d8,0x1),(0x19d9578615117080501,0x41800c2,0x1),(0x19978614a3021080501,(readLimbs [0xc00d106a0840424228,0x810]),0x1),(0x19585614a3021080501,(readLimbs [0xd00d90720860440230,0x812]),0x1),(0x19578614a4321080501,(readLimbs [0xf00e907608e0474240,0x810]),0x1),(0x195786151301c170501,(readLimbs [0x1b00e007403c8200280,0x2080054034]),0x1),(0x1957864514a30170501,0x82e01f0268,0x1),(0x19578614a30211c0501,(readLimbs [0x1c00e10820a20520291,0x832]),0x1)],
[(0x19d78614a170d080705,0x108404242601a4,0x1),(0x1957861513017080705,0x8420220252,0x1),(0x19578614a170d0c0805,0x108c05a023211c,0x1),(0x19d78614a17120d0805,0x86a03521ac,0x1),(0x19d78614a19170d0805,(readLimbs [0x3601f80d887e43681fc,0x427013a09d858]),0x1),(0x19579614a30170d0805,0x109007203921d4,0x1),(0x1997a614a30170d0805,(readLimbs [0x2e017a0bd884042222c,0x84a]),0x1),(0x19d7a614a30170d0805,0x1,0x1)],
[(0x1957d614a30170d0805,0x2130,0x1),(0x19586614a30170d0805,0x21380b80620430219,0x1),(0x1957a624a30170d0805,0x2140,0x1),(0x1957b624a30170d0805,0x2148,0x1),(0x19585624a30170d0805,0x42a01780c08640440231,0x1),(0x1957a614a43170d0805,(readLimbs [0x3101920c988e0472244,0x84a]),0x1),(0x19d78614b4a170d0805,0x87603d21ec,0x1),(0x19d957a614a170d0805,0x1,0x1)],
[(0x19578614a30180d0805,0x10ac07c03e21f4,0x1),(0x19978614a30190d0805,(readLimbs [0x2e01720b98800402204,0x858]),0x1),(0x19578614a43190d0805,(readLimbs [0x31018a0c5882041220c,0x858]),0x1),(0x19578614a30170e0805,0x10cc074049224c,0x1),(0x19578615130170f0805,0x86804a2254,0x1),(0x1957861513017120805,0x10d404604b025a,0x1),(0x1957861513019170805,(readLimbs [0x4002081300a004c4282,0x86c]),0x1),(0x1957a614a3021170805,(readLimbs [0x42021811108e0510292,0x86e]),0x1)],
[(0x19578614b3021170805,(readLimbs [0x4502301190900522294,0x870]),0x1),(0x1957861514b30170805,0x87604d026a,0x1),(0x1957861535130170805,0x87804e0272,0x1),(0x1957862615130170805,0x87a04d227a,0x1),(0x19578614a3021190805,0x21f810c0868502284,0x1)]
])

set_option maxRecDepth 85000 in
set_option maxHeartbeats 0 in
def mixed8 : PackedLayer := (116,[
[(0x178614a250d080201,(readLimbs [0x200903e01f4268ff0,0x1000002]),0x1),(0x1a8614a300d080201,0x20100088531fb0ff8,0x1),(0x1a3784a300d080201,0x40300210660511fc1000,0x1),(0x19580614a30080201,0x201800000c0df5008,0x1),(0x19578674a30080201,0x40200080141910f75010,0x1),(0x19578614a3f080201,0x20200189ff1029018,0x1),(0x195614a300d080301,(readLimbs [0x407004802801240a2fe8,0x1020010]),0x1),(0x1725d170d080501,0x40c0061,0x1)],
[(0x19176170d080501,0x103401c40e90a0,0x1),(0x178614a250d080501,0x4100082040820c108085,0x1),(0x17e614a250d080501,0x104902641680bc,0x1),(0x18c614a250d080501,(readLimbs [0x1120a106203142a90a8,0x40b0059044028]),0x1),(0x1a8614a250d080501,0x105402a42b90b0,0x1),(0x18c614a300d080501,0x41a00d107603b42d90c8,0x1),(0x1a8634a300d080501,0x41e817c,0x1),(0x1a8674a300d080501,0x836c2e90d0,0x1)],
[(0x1a8a34a300d080501,0x10b006043090d8,0x1),(0x16b55300d080501,0x1,0x1),(0x19176300d080501,0x1,0x1),(0x1a8614a310d080501,0x42401210c6440220310c,0x1),(0x1a8614a330d080501,0x212809485f02fb0e0,0x1),(0x1a3784a330d080501,0x30e8,0x1),(0x16b4a430d080501,0x4320199,0x1),(0x1724a430d080501,0x21a9,0x1)],
[(0x183614a0d080501,0x43801c80e087243f81fd,0x1),(0x1856b4a0d080501,0x10e80748402204,0x1),(0x1936b4a0d080501,0x10ec07a0412224,0x1),(0x18d724a0d080501,0x4422214,0x1),(0x178614a250f080501,(readLimbs [0xc4822491220932721392,0x80e]),0x1),(0x1a8614a300f080501,0x408625113244027313a2,0x1),(0x19f7861300f080501,0x431025912e44227433a4,0x1),(0x180614a13080501,(readLimbs [0x3941f813809a84f5110,0x870]),0x1)],
[(0x180614a2517080501,0x4760282,0x1),(0x1a8674a3017080501,0x45102a2,0x1),(0x1684a3017080501,0x8a422313a8,0x1),(0x16f4a3017080501,0x86405303ba,0x1),(0x1a64a3017080501,0x83805503c2,0x1),(0x1674b3017080501,0x4523118,0x1),(0x1804c3017080501,0x23ca,0x1),(0x167553017080501,0x10cc0a647a03da,0x1)],
[(0x1a3553017080501,0x20e00d00ac07c03ea,0x1),(0x1675d3017080501,0x21a8,0x1),(0x1a9613017080501,0x8fc05753ba,0x1),(0x1aa613017080501,0x47f02c2,0x1),(0x1ab613017080501,0x83e08002ca,0x1),(0x1ad613017080501,0x84008202d2,0x1),(0x1a8623017080501,0x90605b53b0,0x1),(0x1a8633017080501,0x90805c4432,0x1)],
[(0x1a86b3017080501,0x107c06c05d443a,0x1),(0x1a8723017080501,0x86e08502f2,0x1),(0x1a3933017080501,0x2108180110061444a,0x1),(0x1a8a33017080501,0x11881140624452,0x1),(0x1ada33017080501,0x846063045a,0x1),(0x1a84a3317080501,0x246a,0x1),(0x1a8613317080501,0x246017111e95613ca,0x1),(0x1a3783317080501,0x119011c95713c2,0x1)],
[(0x19f78613f17080501,0x11509200548482,0x1),(0x19f613f17080501,0x2488,0x1),(0x1674a4317080501,0x43201981941240935128,0x1),(0x1a34a4317080501,0x21a01981280955130,0x1),(0x1a8614317080501,0x21b02580ce8975138,0x1),(0x182614a17080501,0x4990362,0x1),(0x18a614a17080501,0x87409a036a,0x1),(0x194614a17080501,0x87609c0372,0x1)],
[(0x180634a17080501,0x93a06844f2,0x1),(0x180674a17080501,0x234127c0d109f5140,0x1),(0x185674a17080501,0x10e90800690500,0x1),(0x191674a17080501,0x88206a0512,0x1),(0x193674a17080501,0x43d03512840de8a35148,0x1),(0x194674a17080501,0x87c06b2522,0x1),(0x180614c17080501,0x12940d08a74ac0,0x1),(0x178674c17080501,0x8d84a64ac8,0x1)],
[(0x19d78615117080501,(readLimbs [0x3d41e80f006c0214108,0x4002f0050382041000,0x8006003201c02e405438,0x80]),0x1),(0x180615517080501,0x110115006d854a,0x1),(0x1a8726117080501,0x11141560714392,0x1),(0x180766117080501,0x111115806e837c,0x1),(0x1958d7217080501,0x88c0ad056a,0x1),(0x195937217080501,0x88e0ae0582,0x1),(0x195917617080501,0x95e0af5150,0x1),(0x180614a19080501,0x12c40e6a7a13da,0x1)],
[(0x1804a301a080501,0x23ca,0x1),(0x1a84a301a080501,0x246a,0x1),(0x1a861301a080501,0x259021911e95a13ea,0x1),(0x1a378301a080501,0x23a01fd11c95b13e2,0x1),(0x180614a1a080501,0x259827914e95c13fa,0x1),(0x178674a1a080501,0x23a826514c95d13f2,0x1),(0x178614a20080501,0x43801c213889e44e827c,0x1),(0x178614a2521080501,0x47623b4,0x1)],
[(0x1a8614a3021080501,0x4909170,0x1),(0x1624a3021080501,0x62c1400,0x1),(0x1674a3021080501,0x23c9,0x1),(0x16b4a3021080501,0x23d1,0x1),(0x16f4a3021080501,0x1,0x1),(0x1724a3021080501,0x2060,0x1),(0x1764a3021080501,0x1,0x1),(0x1a34a3021080501,0x2489,0x1)],
[(0x1614b3021080501,0x3160,0x1),(0x1784c3021080501,0x1,0x1),(0x1615d3021080501,0x2060,0x1),(0x176613021080501,0x1,0x1),(0x185613021080501,0x47723dc,0x1),(0x1614a4321080501,0x4320491,0x1),(0x178614321080501,0x493249c,0x1),(0x17e614a21080501,0x93e4b4052c,0x1)],
[(0x180614a21080501,0x24c92789684a6853c,0x1),(0x185614a21080501,0x21d22689404a8854c,0x1),(0x18a614a21080501,0x10f01364b52554,0x1),(0x191614a21080501,0x10341384a12564,0x1),(0x193614a21080501,0x40e01e8,0x1),(0x178614c21080501,0x93a49f8af0,0x1),(0x178766121080501,0x81c0a2251c,0x1),(0x178614a22080501,0x12c4963281140a,0x1)],
[(0x1784a3023080501,0x1,0x1),(0x178614a23080501,0x12cc96895f1412,0x1),(0x180614a3025080501,0x106903a0b905c2,0x1),(0x178614a3e25080501,(readLimbs [0x4b726002da16f0c05198,0x411008a0a816c]),0x1),(0x178614a3f25080501,0x85a0b925cc,0x1),(0x17867614a25080501,0x25d10011764bc45ec,0x1),(0x180614a25080501,(readLimbs [0x8b75190815090204024a,0x17a81205da05817c,0x201440c000517401745b,0x82]),0x1),(0x19580614a25080501,0x20aa30417e8c251a0,0x1)],
[(0x1a8614a25080501,0x4c351a8,0x1),(0x1a8614a3f30080501,0x9f00f95240,0x1),(0x19f78613f30080501,0x26213e49890f99248,0x1),(0x1674a4330080501,0x4350628,0x1),(0x1a34a4330080501,0x27d0,0x1),(0x1a8614330080501,0x21b83181f60fc5260,0x1),(0x1a867614a30080501,0x201a31c9969065268,0x1),(0x1957f614a30080501,(readLimbs [0x80f07f83211bf1025270,0x832]),0x1)],
[(0x19980614a30080501,0x4100702,0x1),(0x19f80614a30080501,0x8200c9270a,0x1),(0x1a380614a30080501,0x20800092000ca4712,0x1),(0x1a880614a30080501,(readLimbs [0xca28083251c31035278,0x820]),0x1),(0x182614a30080501,0x275a,0x1),(0x194614a30080501,0x2762,0x1),(0x19c614a30080501,0x31d8,0x1),(0x1aa614a30080501,0x5075280,0x1)],
[(0x1ad614a30080501,0x5085288,0x1),(0x199624a30080501,0x31e0,0x1),(0x180634a30080501,0x271a,0x1),(0x19580634a30080501,0x8240e44822,0x1),(0x1a8634a30080501,0x5095290,0x1),(0x180674a30080501,0x4e3271c,0x1),(0x19580674a30080501,0x10780260e42724,0x1),(0x18d674a30080501,0x4420728,0x1)],
[(0x191674a30080501,0x2730,0x1),(0x193674a30080501,0x4e6276a,0x1),(0x194674a30080501,0x2739,0x1),(0x1a895674a30080501,0x82a0e80852,0x1),(0x199674a30080501,0x4e911e8,0x1),(0x1a8674a30080501,(readLimbs [0xa36012081d094206025a,0x806d1d40020622094216,0x82a003463]),0x1),(0x1996b4a30080501,0x50511f0,0x1),(0x199724a30080501,0x31f8,0x1)],
[(0x1a8724a30080501,0x2862,0x1),(0x199764a30080501,0x3200,0x1),(0x1a8764a30080501,0x110c21ca411298,0x1),(0x1a3934a30080501,0xa1e11052a0,0x1),(0x1a3994a30080501,0x5111218,0x1),(0x1a6994a30080501,0x3220,0x1),(0x1a8a34a30080501,0xa2411252a8,0x1),(0x1ada34a30080501,0x51312b0,0x1)],
[(0x199614b30080501,0x31e0,0x1),(0x180614c30080501,0x4e34b00,0x1),(0x19580614c30080501,0x20d80582280e448aa,0x1),(0x178674c30080501,0x4eb2b08,0x1),(0x19578674c30080501,0x20b8,0x1),(0x199615530080501,0x8381161228,0x1),(0x1956b5530080501,0x41c08b8,0x1),(0x180615d30080501,0x2212,0x1)],
[(0x19f78676130080501,0x265c,0x1),(0x1a86b6130080501,0x108008a0f14912,0x1),(0x180766130080501,0x4ec876c,0x1),(0x19b786130080501,0x133099f162141a,0x1),(0x1a6786130080501,0x8420cd2674,0x1),(0x1997a6130080501,0x13449bb2471422,0x1),(0x1997e6130080501,0x99e51806f4,0x1),(0x19f95806130080501,0x1,0x1)],
[(0x199856130080501,0x20fa348a320ee88ea,0x1),(0x1a8856130080501,0x210234ca340ef88f2,0x1),(0x1998d6130080501,0x11181ac51b0784,0x1),(0x199936130080501,0x4210238,0x1),(0x1a8996130080501,0x26b9364a380f2491a,0x1),(0x1ab996130080501,0x10881b04db279a,0x1),(0x1aba86130080501,0x108d1b44dc2922,0x1),(0x195856b30080501,0x107c03e91f08fa,0x1)],
[(0x195936b30080501,0x1080042120092a,0x1),(0x195917630080501,0xa4212152b8,0x1),(0x19580614a31080501,0x42440804981e8a851432,0x1),(0x1a8614a31080501,0x1,0x1),(0x19580614a33080501,0x82010448aa,0x1),(0x1a8614a33080501,0x14252c62591442,0x1),(0x19578674a33080501,0x84a01047b0,0x1),(0x199784a33080501,0x32c0,0x1)],
[(0x1a3784a33080501,0x149c2c825a143a,0x1),(0x199786133080501,0x13d4a30965144a,0x1),(0x19578614a3c080501,0x42801420a41ee4f792d8,0x1),(0x19578614a3e080501,0x21583049844c18614,0x1),(0x19f78614a3f080501,0x2130400a06500881c,0x1),(0x1a378614a3f080501,0x280c,0x1),(0x1957e614a3f080501,0x42e08a4,0x1),(0x19580614a3f080501,0x10bc02010428ac,0x1)],
[(0x1a895614a3f080501,0x42c0180,0x1),(0x19578614c3f080501,0x1,0x1),(0x19f9578613f080501,0x10c006090a2854,0x1),(0x19f78613f080501,(readLimbs [0x25c01888210982080262,0x42c80880408340b9217,0x84e106217]),0x1),(0x19578614a40080501,0x2188498a4d28a1452,0x1),(0x1956b4a43080501,0x3338,0x1),(0x195724a43080501,0x3340,0x1),(0x195615543080501,0x86812c1348,0x1)],
[(0x195856143080501,0x10d925052d0954,0x1),(0x1958d6143080501,0x10dd25252f095c,0x1),(0x18061554a080501,0x11052621392a3a,0x1),(0x178615a4a080501,0x5320992,0x1),(0x1a8615d4a080501,0x4431370,0x1),(0x1806b614a080501,0x10ec08893a4a4a,0x1),(0x1786f614a080501,0x87a13129a2,0x1),(0x1a872614a080501,0x5404a0a,0x1)],
[(0x18580614a080501,0x21da4d0a745394a3c,0x1),(0x18a80614a080501,0x10f926a5362a44,0x1),(0x19583614a080501,0x53709da,0x1),(0x19985614a080501,0x53809ea,0x1),(0x195856b4a080501,0x1,0x1),(0x195936b4a080501,0x1,0x1),(0x1958d724a080501,0x1,0x1),(0x19593724a080501,0x1,0x1)],
[(0x195786154080501,0x53c29e4,0x1),(0x199786155080501,0x53e29f4,0x1),(0x195856155080501,0x53f2a5a,0x1),(0x195916155080501,0x54c5380,0x1),(0x19591615d080501,0x88694d5388,0x1),(0x199787261080501,0x88e1332a14,0x1),(0x1958d8561080501,0x11152885452a54,0x1),(0x1674a30170a0501,0x45233a8,0x1)],
[(0x1a86130170a0501,0xa9ca7619a8,0x1),(0x1a37830170a0501,0xaa0a7719aa,0x1),(0x180614a170a0501,0x12c429ea7a19b0,0x1),(0x178674a170a0501,0xaa2a7b19b2,0x1),(0x1614a30210a0501,0x3400,0x1),(0x178614a210a0501,0xaa328119b8,0x1),(0x180614a300a0501,0x55359c0,0x1),(0x19580614a300a0501,(readLimbs [0x48004a4982a8a8519c8,0x896]),0x1)],
[(0x178674a300a0501,0x39c2,0x1),(0x19578674a300a0501,0x22501242aaa8619ca,0x1),(0x1997861300a0501,0x1344aa528419d0,0x1),(0x19578614a3f0a0501,0x22600292ab28a19d8,0x1),(0x1674a30170b0501,0x39e0,0x1),(0x1a34a30170b0501,0x39e8,0x1),(0x1a86130170b0501,0x12c82ac15a19f0,0x1),(0x1a37830170b0501,0x11902ae15b19f8,0x1)],
[(0x180614a170b0501,0x12cc2b015c1a00,0x1),(0x178674a170b0501,0x11b0ab215d1a08,0x1),(0x1614a30210b0501,0x3a10,0x1),(0x178614a210b0501,0xabc15f1a18,0x1),(0x180614a300b0501,0x5601a20,0x1),(0x199614a300b0501,0x68b1a28,0x1),(0x1a8614a300b0501,0xac628c1a30,0x1),(0x178674a300b0501,0x9d65611a38,0x1)],
[(0x1a3784a300b0501,0x149c2c828d1a40,0x1),(0x1997861300b0501,0xac41651a48,0x1),(0x17e614a17110501,0x25a05622b315e9470,0x1),(0x1614a301c110501,0x1,0x1),(0x178614a1c110501,0x24c85722bb15f9478,0x1),(0x17e614a30110501,0x5608b0c,0x1),(0x1957e614a130501,0x53709d84f0acc16714a8,0x1),(0x19578614a160501,0x5370b3a,0x1)],
[(0x1674a301c170501,0x22991e81241891580,0x1),(0x1804a301c170501,0x47703d824c2d09895588,0x1),(0x1a34a301c170501,0x23301f012818a1590,0x1),(0x1a84a301c170501,0x47803e82542d298a5598,0x1),(0x1a861301c170501,0x24002582d498b15a0,0x1),(0x1a378301c170501,0x233821c12e18b55a8,0x1),(0x180614a1c170501,0x24d02a02d698c15b0,0x1),(0x178674a1c170501,0x236928015218c55b8,0x1)],
[(0x1a34a3630170501,0x27d0,0x1),(0x1a8613630170501,0x13181f617714d8,0x1),(0x1a3783630170501,0x22f03f02ee98f14e0,0x1),(0x1674f4a30170501,0x1,0x1),(0x196804a30170501,0x56c1a50,0x1),(0x197804a30170501,0x13302da1901a58,0x1),(0x199804a30170501,0x26903b82dc19115c0,0x1),(0x19f804a30170501,0x99a0ef0b78,0x1)],
[(0x1a8804a30170501,0x267034c2df5790c90,0x1),(0x1ae804a30170501,0x133c2db57a0c98,0x1),(0x1b1804a30170501,0x9a00d50b85,0x1),(0x195814a30170501,0x13442e229a1a60,0x1),(0x1958a4a30170501,0x9a41280b90,0x1),(0x195904a30170501,0x9ac1290b98,0x1),(0x1b1954a30170501,0x4d70ba0,0x1),(0x1aea84a30170501,0x13642ea17b0ca0,0x1)],
[(0x1b1a84a30170501,0x9b40dc0be0,0x1),(0x195804b30170501,0x9ba171b4d0,0x1),(0x195804c30170501,0x13782da17d0ca8,0x1),(0x1674f30170501,(readLimbs [0x650b401480a46961048,0x229814c98a]),0x1),(0x178674f30170501,0x2cb0,0x1),(0x19578674f30170501,0x22881401c017e0cb8,0x1),(0x195674f30170501,0x2748,0x1),(0x19578645130170501,(readLimbs [0x4f027113800204c0110,0x805482c01f80985d803c,0x41800901c002201400a]),0x1)],
[(0x195805530170501,0x13b8254172acc0,0x1),(0x195805d30170501,0x13c0256173abf8,0x1),(0x1a37e7830170501,0x11c40e40f10cc8,0x1),(0x1a3957e30170501,0x9e41748bac,0x1),(0x195804a33170501,0x13d42fa19a1a68,0x1),(0x19580614a36170501,0x4540bf2,0x1),(0x197614a36170501,0x6a11a70,0x1),(0x199614a36170501,0x45508284583362a215c8,0x1)],
[(0x1a3614a36170501,0x1,0x1),(0x195624a36170501,0x3518,0x1),(0x1956b4a36170501,0x22a841422e19c1520,0x1),(0x195764a36170501,0x3528,0x1),(0x1a3784a36170501,0x2ce8,0x1),(0x1a3954a36170501,0x5111538,0x1),(0x1a34a36170501,(readLimbs [0xfd03305a453c2971050,0x11540ac]),0x1),(0x195614b36170501,0x3518,0x1)],
[(0x195615536170501,0x45608b045c25819e1540,0x1),(0x196786136170501,0x8ae19f1a78,0x1),(0x197786136170501,0x11602f51a01a80,0x1),(0x199786136170501,0x22c846423a1a115d0,0x1),(0x1a3786136170501,0x118023c1798d18,0x1),(0x1a8786136170501,0x11680c211a0d20,0x1),(0x1957a6136170501,0x116c34a2aa1a88,0x1),(0x1957e6136170501,0x117023017d8d30,0x1)],
[(0x195856136170501,0x117423211f0968,0x1),(0x1958d6136170501,0x22f046c25e17f8d38,0x1),(0x1958e6136170501,0x8be1300d40,0x1),(0x195936136170501,0x8c01200d48,0x1),(0x1a8956136170501,0x8c411c0d50,0x1),(0x195786236170501,0x8ae1ab1550,0x1),(0x195786336170501,0x8b017a8d60,0x1),(0x195786b36170501,0x116423a11f0d68,0x1)],
[(0x195937836170501,0x11680c21250d78,0x1),(0x1a3957836170501,0x118824617b8d80,0x1),(0x1a37836170501,(readLimbs [0x5702d8a7453020b0a70,0x41602f08640b501d0362,0x805909101741fc0670be,0x8c605a038817c24]),0x1),(0x195786138170501,0x8c81b21a90,0x1),(0x195804a43170501,0x29404a83001b315d8,0x1),(0x195614a45170501,0x23304b03682ad15e0,0x1),(0x195786145170501,0x119c25a1b515e8,0x1),(0x180614f4a170501,0xa621392c09,0x1)],
[(0x178674f4a170501,0x11a828e1818db8,0x1),(0x195805d4a170501,0xa6614a0c28,0x1),(0x1807e614a170501,0x53409a1605302db815f0,0x1),(0x1827e614a170501,0xa6a1360c12,0x1),(0x1997e614a170501,0x53809e84f8b061b915f8,0x1),(0x19588614a170501,0xa7013f2c20,0x1),(0x1957e634a170501,0x2dd0,0x1),(0x17e78674a170501,0x11b88de53a0dd8,0x1)],
[(0x1957e6b4a170501,0x14f42961844de0,0x1),(0x195806b4a170501,0x29f04fc2965870de8,0x1),(0x1957e764a170501,0x54c1570,0x1),(0x19590784a170501,0x8e25440df0,0x1),(0x1958d804a170501,0x239150828a185adf8,0x1),(0x19590804a170501,0xa861460c35,0x1),(0x178674f170501,(readLimbs [0x750e00a640e620c0a78,0x1b4b0546c0c141b0ad6,0xc46b0a481a429046d0a4,0x23701ac8d]),0x1),(0x19578674f170501,0x44d0e08,0x1)],
[(0x1957e614a190501,0x2c40,0x1),(0x195804a301a0501,0x266064032a19a1a98,0x1),(0x1957861361a0501,0x23a06803581b21aa0,0x1),(0x1957e614a1a0501,0x5ba1aa8,0x1),(0x1614a30211c0501,0x1,0x1),(0x1784a30211c0501,0x4770c4c,0x1),(0x178614a211c0501,0x126813458c8c65,0x1),(0x1614a30241c0501,0x1,0x1)],
[(0x178614a241c0501,0x24d82d431d1c257a8,0x1),(0x167614a301c0501,0x1,0x1),(0x180614a301c0501,0x2cb2,0x1),(0x19580614a301c0501,0x4760cba,0x1),(0x197614a301c0501,0x6c51ab0,0x1),(0x198614a301c0501,0x3630,0x1),(0x199614a301c0501,0x3638,0x1),(0x19c614a301c0501,0x3640,0x1)],
[(0x1a3614a301c0501,0x1,0x1),(0x1a8614a301c0501,0x59d56a8,0x1),(0x195624a301c0501,0x3648,0x1),(0x195724a301c0501,0x3650,0x1),(0x195764a301c0501,0x3658,0x1),(0x199784a301c0501,0x8f019b5668,0x1),(0x195854a301c0501,0x8f019c5670,0x1),(0x1a3954a301c0501,0x3678,0x1)],
[(0x195614b301c0501,0x3648,0x1),(0x1956155301c0501,0x8f812c1680,0x1),(0x1957855301c0501,0x8fa19e5688,0x1),(0x1967861301c0501,0x8fc19f5ab8,0x1),(0x1977861301c0501,0xb271c31ac0,0x1),(0x1987861301c0501,0x11fc3211a04e1a,0x1),(0x1997861301c0501,0x12001a45918d0a,0x1),(0x19c7861301c0501,0x2408350b449c457b0,0x1)],
[(0x1a37861301c0501,0x12081101928d22,0x1),(0x1a87861301c0501,0x9120d32d1a,0x1),(0x1957a61301c0501,0x11f8356ad31ac8,0x1),(0x1957e61301c0501,0x23f821819e5958d62,0x1),(0x1958561301c0501,0x240021c25a1988d6a,0x1),(0x1958861301c0501,0x12041a852e0d72,0x1),(0x1958d61301c0501,0x4ad0978,0x1),(0x1959361301c0501,0x12081100ae0d7a,0x1)],
[(0x1a89561301c0501,0x9140d92d82,0x1),(0x1a861301c0501,(readLimbs [0x7e0418b0858020d0a80,0xa21031e88c0d8a635164,0x608506d120418c0980cc,0x245820815]),0x1),(0x1957862301c0501,0x9061a55698,0x1),(0x1957863301c0501,0x9081938d32,0x1),(0x1957872301c0501,0x90a0ad0d3a,0x1),(0x1959378301c0501,0x9120b00d4a,0x1),(0x1a39578301c0501,0x9141948d52,0x1),(0x1957861331c0501,0x123034c9c51ad0,0x1)],
[(0x195614a361c0501,0x48d16b0,0x1),(0x1957861361c0501,0x247023c3351b24e2a,0x1),(0x19578614a3f1c0501,0x2480,0x1),(0x195614a3f1c0501,0x2488,0x1),(0x195614a431c0501,0x4941758,0x1),(0x195784a431c0501,0x92a1b45760,0x1),(0x1957861431c0501,0x24b025c2505b38daa,0x1),(0x195614a451c0501,0x3768,0x1)],
[(0x1957861451c0501,0x24c04b836c9c657b8,0x1),(0x17867614a1c0501,0x12701421b84ddc,0x1),(0x18078614a1c0501,0x9461342dbc,0x1),(0x19978614a1c0501,0x5380dca,0x1),(0x1957e614a1c0501,0x2dd2,0x1),(0x180614a1c0501,(readLimbs [0x98e4598b0416220e0a88,0x82a837689d0dba294380,0x809c056028826a49b098,0x94]),0x1),(0x19580614a1c0501,0x2e0a,0x1),(0x19585614a1c0501,0x2de2,0x1)],
[(0x19588614a1c0501,0x1,0x1),(0x19591614a1c0501,0x4af1790,0x1),(0x19593614a1c0501,0x1,0x1),(0x19578634a1c0501,0x1,0x1),(0x19578764a1c0501,0x4af1798,0x1),(0x19593784a1c0501,0x1,0x1),(0x1957861551c0501,0x53f2dec,0x1),(0x1957872611c0501,0x12ac15c1be8dfc,0x1)],
[(0x1958d78611c0501,0x4b00a29,0x1),(0x1957861301e0501,0x12c83861c51ad8,0x1),(0x19578614a1e0501,0x3ae0,0x1),(0x1957e614a250501,0xb8e1c81800,0x1),(0x19578614a2f0501,0x4c30e42,0x1),(0x19580614a36300501,0x26202e43949e01898,0x1),(0x199614a36300501,0x3820,0x1),(0x1a8614a36300501,0x5e118a0,0x1)],
[(0x19578674a36300501,0x2f02,0x1),(0x1a3784a36300501,0xa181e158a8,0x1),(0x199786136300501,0x26b146c3931e218b0,0x1),(0x195804a43300501,0x29484ac3961e418b8,0x1),(0x195614a45300501,0x3828,0x1),(0x195786145300501,0x131825e1e518c0,0x1),(0x180614f4a300501,0x2e79,0x1),(0x19580614f4a300501,0x9924ba0e81,0x1)],
[(0x178674f4a300501,0x4e60e7c,0x1),(0x19578674f4a300501,0x26383841761d08f38,0x1),(0x19580554a300501,0x13341de14a0ed8,0x1),(0x1807e614a300501,0x5cf4e7b,0x1),(0x195807e614a300501,(readLimbs [0xcb25e07413a0de818c8,0x996]),0x1),(0x1827e614a300501,0x2e8a,0x1),(0x1977e614a300501,0x5d21ae8,0x1),(0x1987e614a300501,0xba49e918d0,0x1)],
[(0x1997e614a300501,0x2e98,0x1),(0x1a37e614a300501,0x2ea0,0x1),(0x1a87e614a300501,0xba89ea18d8,0x1),(0x1aa7e614a300501,0x2eaa,0x1),(0x1958e614a300501,0x2eb0,0x1),(0x19c95614a300501,0x3841,0x1),(0x1aa95614a300501,0x2eb8,0x1),(0x19998614a300501,0x3849,0x1)],
[(0x1a898614a300501,0xbb01eb18e0,0x1),(0x19c99614a300501,0x3851,0x1),(0x1aaa8614a300501,0x5ec18e8,0x1),(0x1957e634a300501,0x5d20f68,0x1),(0x17e78674a300501,0x4ec2769,0x1),(0x1957e78674a300501,0x4ca05e8,0x1),(0x1957e724a300501,0x5d64f70,0x1),(0x1957e764a300501,0x54d1888,0x1)],
[(0x1a37e784a300501,0xa8014118f0,0x1),(0x19980784a300501,0x99c1420e65,0x1),(0x1958a784a300501,0x9a61450f78,0x1),(0x1af95784a300501,0x136439a9f01858,0x1),(0x1ae99784a300501,0x135c39b1d98f88,0x1),(0x1af99784a300501,0x26c036c39c9da9868,0x1),(0x1a3957e4a300501,0x5d74ec2,0x1),(0x19585804a300501,0x26703c4a881dbaf90,0x1)],
[(0x1958a804a300501,0x13401aa1460ee5,0x1),(0x19995804a300501,0x26b83c8bb29dd1878,0x1),(0x199804a300501,(readLimbs [0x310068837460420f0a90,0x23303980de0ef07241ea,0x64cd0a183582660f00ed,0x26c03401e]),0x1),(0x178674f300501,(readLimbs [0x1d1a7587461d66100a98,0x9d80e7276139c1ca]),0x1),(0x19578674f300501,(readLimbs [0xf60f98c0c1e82110aa0,0x3a817e0b805f0014394,0x4e8071]),0x1),(0x1957e614a310501,0x2ef8,0x1),(0x1957e614a330501,0x5ed1af0,0x1),(0x19578614a3f360501,0x27c03e41f25e08f05,0x1)],
[(0x195614a43360501,0x4fa1918,0x1),(0x195786143360501,0x27d83f02525e48f2a,0x1),(0x195614a45360501,0x4fd1920,0x1),(0x195786145360501,0x27f04c03cc9f45990,0x1),(0x1957867614a360501,0x5030f42,0x1),(0x1958078614a360501,0x140420c0060f3c,0x1),(0x19778614a360501,0xa0e1e95af8,0x1),(0x1a378614a360501,0x50f0f52,0x1)],
[(0x1a878614a360501,0x5080880,0x1),(0x1957e614a360501,0x5090f6a,0x1),(0x19580614a360501,(readLimbs [0x9140f9ac7c24c2120aa8,0x142820010b05c80183ce]),0x1),(0x1958d614a360501,0x50c0f72,0x1),(0x1958e614a360501,0x2868,0x1),(0x19591614a360501,0xa1c1211960,0x1),(0x19593614a360501,0x2878,0x1),(0x19995614a360501,0x5111968,0x1)],
[(0x1a895614a360501,0x2890,0x1),(0x19578634a360501,0x5070f4a,0x1),(0x19578764a360501,0x5211970,0x1),(0x19593784a360501,0x5080880,0x1),(0x1a395784a360501,0x5120f5a,0x1),(0x1a3784a360501,(readLimbs [0x9070f1a49c6503201098,0x144c21010e0a004343d8]),0x1),(0x195786b61360501,0x14782401ef8f94,0x1),(0x195857861360501,0x14682441250a21,0x1)],
[(0x199957861360501,0x28e048c3e11f19978,0x1),(0x19578614a380501,0x5271b00,0x1),(0x1957e61554a0501,0x54c0fa8,0x1),(0x1958061554a0501,0x2fb9,0x1),(0x1957e615d4a0501,0xa6414d0fb0,0x1),(0x19580615d4a0501,0x2fc9,0x1),(0x1958878614a0501,0x1,0x1),(0x1958e78614a0501,0x2a00,0x1)],
[(0x195857e614a0501,0x2fba,0x1),(0x195887e614a0501,0x2fc2,0x1),(0x1958d7e614a0501,0x5410fca,0x1),(0x1958e7e614a0501,0x2fd2,0x1),(0x195804a30170701,0x15482e374a1a60,0x1),(0x195786136170701,0xa9c34f1a88,0x1),(0x1957861301c0701,0xaa03571ac8,0x1),(0x1614a3017100b01,0x1,0x1)],
[(0x178614a17100b01,0xabe15f3b08,0x1),(0x178614a30100b01,0x1,0x1),(0x197614a30170b01,0x3b20,0x1),(0x197786130170b01,0x5620e18,0x1),(0x195786133170b01,0x15582ae1650e28,0x1),(0x1957861301a0b01,0x15682b61620d90,0x1),(0x19578614a1a0b01,0x3b50,0x1),(0x19778614a300b01,0x3b80,0x1)],
[(0x19578614a330b01,0xac61641b88,0x1),(0x195804a301a1701,0x2b956443301b31c10,0x1),(0x195614a361a1701,(readLimbs [0x19b0ce06783683741c18,0xad2]),0x1),(0x1957861361a1701,0x2b5068435a1b51c20,0x1),(0x1957e614a1a1701,0x2c226e43781bd3c28,0x1),(0x195804a33301701,0x2b9d5fc3921e41bc8,0x1),(0x195804c4a301701,0x15bc30a1cc0ed8,0x1),(0x1ae98614a301701,0x5cd0e69,0x1)],
[(0x1957e634a301701,0x2e98,0x1),(0x19895674a301701,0x15d1aeadd91bb0,0x1),(0x195804c301701,(readLimbs [0x3770b605c42e37751b90,0x772ae41dc0b9572c300,0xd5730c305cebba16e0ef,0xae8170aba55c030]),0x1),(0x195786136331701,0x2bb85dd3c41e50f2a,0x1),(0x195786138331701,0x15e03cc1f41be8,0x1),(0x19580784a331701,0xaf21ef0f90,0x1),(0x1ae95784a331701,0x15ec3e01f11bd0,0x1),(0x19580614c4a1701,0x2fb9,0x1)],
[(0x1989778614a1701,0x3c30,0x1),(0x197957e614a1701,0x3c00,0x1),(0x1957e634a1701,(readLimbs [0x9f50c39e046fe3730c40,0x160c2cc1f84c207e0308]),0x1),(0x195614a301c1a01,0xb141b41c40,0x1),(0x1957861301c1a01,0x162c3169b50daa,0x1),(0x19578614a1c1a01,0x1,0x1),(0x1957861301e1a01,0x2c686d83881c61cc0,0x1),(0x19578614a1e1a01,0x3cc8,0x1)],
[(0x195786136301a01,0x163c34e1e55c70,0x1),(0x19580784a301a01,0x16483325be0df8,0x1),(0x1ae95784a301a01,0xb281cd9c58,0x1),(0x19578614a361a01,0x59d1c90,0x1),(0x1957861361a01,(readLimbs [0x3940cf869435638f1c38,0x7c23441ef8d7079936c,0x1a30d886bc3521be2d4,0x2d5069036]),0x1),(0x1957e78614a1a01,0x1,0x1),(0x1989578614a1a01,0x3cb0,0x1),(0x1957e614a333001,0xbac9ee1d00,0x1)],
[(0x19580614c4a3001,0x5d42fc9,0x1),(0x1989778614a3001,0x3d08,0x1),(0x197957e614a3001,0xbae9d85cf0,0x1),(0x1957e634a3001,(readLimbs [0x1d64fb0e7c73839b0ef8,0xa75d3aa1c70fd27583f4,0x5d70ea]),0x1),(0x19578614a363301,0x5e10f0a,0x1),(0x19578614a383301,0x5e31d20,0x1),(0x1957e78614a3301,0x2f50,0x1),(0x1989578614a3301,0x5eb1d10,0x1)],
[(0x19578614a310d0802,0x5fb0fe07f0c9d24eb2dc,0x1),(0x19578614a300d0804,(readLimbs [0x2021018804c0460332dc,0xbfe20010017f8402]),0x1),(0x178614a250d080705,0x181040a2043029,0x1),(0x1a8614a300d080705,0xc0c20630e0,0x1),(0x1a3784a300d080705,0xc0e20830e8,0x1),(0x1674a3017080705,0x60919e0,0x1),(0x1a34a3017080705,0x60a19e8,0x1),(0x1a8613017080705,0x18344f2a7d59f0,0x1)],
[(0x1a3783017080705,0x182c4f0a7c59f8,0x1),(0x180614a17080705,0xc1c27f5a00,0x1),(0x178674a17080705,0xc1827e5a08,0x1),(0x1614a3021080705,0x3a10,0x1),(0x178614a21080705,0xc1c6825a18,0x1),(0x180614a30080705,0x3a20,0x1),(0x19580614a30080705,0xc0e2041090,0x1),(0x199614a30080705,0x3a28,0x1)],
[(0x1a8614a30080705,0xcb22885a30,0x1),(0x178674a30080705,0x6101a38,0x1),(0x19578674a30080705,0xc0c2051088,0x1),(0x1a3784a30080705,0x184c4b42875a40,0x1),(0x199786130080705,0x183cd06a895a48,0x1),(0x19578614a3f080705,0x6081091,0x1),(0x195804a30170705,0x183c69634d1a98,0x1),(0x195614a36170705,0x60a1a70,0x1)],
[(0x195786136170705,0x182c6a03521aa0,0x1),(0x1957e614a170705,0x3aa8,0x1),(0x195614a301c0705,0x3ab0,0x1),(0x1957861301c0705,0x18346b035a1ad8,0x1),(0x19578614a1c0705,0x3ae0,0x1),(0x1957e614a300705,0x75d1af0,0x1),(0x19578614a360705,0xc2635f1b00,0x1),(0x178614a140d0805,0x6221112888c44e229115,0x1)],
[(0x1a8a34a30170d0805,0x3158,0x1),(0x1624b30170d0805,0x188c4582233161,0x1),(0x1a39f30170d0805,0x189045a2243169,0x1),(0x1a8614a31170d0805,0x62e1171,0x1),(0x19d7a614a170d0805,(readLimbs [0xc2961b80a506e42601c4,0x42501380a9054]),0x1),(0x195725d170d0805,0xc3c22f1179,0x1),(0x195765d170d0805,0xc3e2301189,0x1),(0x178614a25190d0805,0x1,0x1)],
[(0x1614a43190d0805,0x6251129,0x1),(0x17e614a190d0805,0x6283470,0x1),(0x191614a190d0805,0x6141149,0x1),(0x178614a1b0d0805,0x68f547b,0x1),(0x178614a26250d0805,(readLimbs [0x23231938ccc65232b19c,0x185442aa1571908c9466]),0x1),(0x178614a31250d0805,0xc3221950cb,0x1),(0x19578614a250d0805,0x1,0x1),(0x19978614a250d0805,0x1,0x1)],
[(0x19d78614a250d0805,0x1,0x1),(0x19578614a260d0805,(readLimbs [0xe3411a28d0c68e3491a5,0x30b085942c]),0x1),(0x19578614a270d0805,0x1,0x1),(0x19578614a2b0d0805,0x1,0x1),(0x1a8614a31300d0805,0x31b092046c648324c,0x1),(0x1a899614a300d0805,0x1,0x1),(0x1ab99614a300d0805,0x61710b9,0x1),(0x19c614a300d0805,0xc6e690148b,0x1)],
[(0x199624a300d0805,0x31e9,0x1),(0x199674a300d0805,0xc6e25d1492,0x1),(0x1996b4a300d0805,0x65e1309,0x1),(0x199724a300d0805,0xc3c25f1324,0x1),(0x199764a300d0805,0x30f8,0x1),(0x1a3994a300d0805,0xc722601329,0x1),(0x1a6994a300d0805,0xc3023a1234,0x1),(0x1956b55300d0805,0x6621311,0x1)],
[(0x1957655300d0805,0x6631331,0x1),(0x19f78614a310d0805,0xbf6e4f727d,0x1),(0x1957e614a310d0805,0x30d3,0x1),(0x1a895614a310d0805,0x61b10d9,0x1),(0x1a8614a310d0805,(readLimbs [0x61a32518753f624b90e0,0x88683f8e4a10eb7f149a,0x326]),0x1),(0x199784a330d0805,0xcbb29354a3,0x1),(0x19578614a340d0805,0xc3821d10e9,0x1),(0x1956b4a430d0805,0x3350,0x1)],
[(0x195724a430d0805,0x3360,0x1),(0x19578615b4a0d0805,0x3378,0x1),(0x199615d4a0d0805,0x30f8,0x1),(0x19583614a0d0805,0x1,0x1),(0x19985614a0d0805,0x1,0x1),(0x195726b4a0d0805,0x1,0x1),(0x195856b4a0d0805,0x1,0x1),(0x19578614a300e0805,0x1,0x1)],
[(0x1614b30170f0805,0xc462753401,0x1),(0x178614a190f0805,0x67a33d9a04cf527b940c,0x1),(0x178614a210f0805,0x67e33f9a08cfd27f9414,0x1),(0x19578614a310f0805,(readLimbs [0xe853431a28d0b2869454,0x62011028843fa]),0x1),(0x178614a19100805,0xd1ca8f5b08,0x1),(0x199614a30100805,0x3b10,0x1),(0x199784a30100805,0xd20a935b18,0x1),(0x199786130100805,0x1a465252945b19,0x1)],
[(0x19578614a140805,0x69514aa,0x1),(0x1674a3019170805,0x189452c2b0158a,0x1),(0x1a34a3019170805,0x189852e2b2159a,0x1),(0x1a8613019170805,0x189c56829855aa,0x1),(0x180614a19170805,0xd6c29955ba,0x1),(0x1a8613130170805,0x19305362c214e2,0x1),(0x1a34b4a30170805,0x34f0,0x1),(0x1ae674a30170805,0xc6e29f1618,0x1)],
[(0x1aea34a30170805,0xc722a01620,0x1),(0x197614b30170805,0xd422c51b20,0x1),(0x198614b30170805,0x63b1630,0x1),(0x199614b30170805,0x31f09145442c7166a,0x1),(0x195624b30170805,0xc782a31648,0x1),(0x195674b30170805,0x31e8,0x1),(0x1956b4b30170805,0x18f84ce2a41672,0x1),(0x195724b30170805,0xc7e2681650,0x1)],
[(0x195764b30170805,0xc802a51658,0x1),(0x195774b30170805,0xc842a61660,0x1),(0x1a3954b30170805,0xc862a71678,0x1),(0x195615630170805,0x32289a45502d0168a,0x1),(0x1aea86130170805,0x1aa45a42ab56a2,0x1),(0x1957a6230170805,(readLimbs [0x29a3550b4c5352aa569a,0xc8e]),0x1),(0x1a8614a31170805,0x36a8,0x1),(0x195784b33170805,0x65816b2,0x1)],
[(0x197614a3f170805,0x6d71b28,0x1),(0x198614a3f170805,0xd3e6d81b30,0x1),(0x199614a3f170805,0x19784c22d916fa,0x1),(0x195624a3f170805,0x1,0x1),(0x195674a3f170805,0x65d16d8,0x1),(0x1956b4a3f170805,0x19784c426a1702,0x1),(0x195724a3f170805,0xcbe26c16e0,0x1),(0x195754a3f170805,0xcda2dd1562,0x1)],
[(0x195764a3f170805,0x66316f0,0x1),(0x1a3954a3f170805,0x18904c02e1154c,0x1),(0x195784c3f170805,0xd3f2e25b38,0x1),(0x19561553f170805,0x19844c42e31722,0x1),(0x19576613f170805,0x6661730,0x1),(0x1958d613f170805,0xcc82e7174a,0x1),(0x19f95613f170805,0x31209945406e8155c,0x1),(0x195784a41170805,0x6ea5b40,0x1)],
[(0x195614b43170805,0x33389a455a2eb1762,0x1),(0x195614a47170805,0xcd42ee177a,0x1),(0x19561604a170805,0x3788,0x1),(0x19591614b170805,0x19c05e42ae579a,0x1),(0x19d95786151170805,0x6af157a,0x21a8),(0x1614a3021190805,0x3581,0x1),(0x178613021190805,0x6b1358c,0x1),(0x178614a21190805,0x1ad8d6e6b695bc,0x1)],
[(0x178614a22190805,0x6f417a2,0x1),(0x199614a30190805,0x64515c8,0x1),(0x199786130190805,0x1ae0d742b895d2,0x1),(0x19578614a3f190805,0x1,0x1),(0x195614a43190805,0xc4c26915e0,0x1),(0x195786143190805,0x627113aaecd7a2bb95ea,0x1),(0x17867614a190805,0x62915f2,0x1),(0x19978614a190805,0x6bf15fa,0x1)],
[(0x1957e614a190805,0x1,0x1),(0x19591614a190805,0x62a1380,0x1),(0x19593614a190805,0x1,0x1),(0x195784b301a0805,0xc76ac656b2,0x1),(0x195784a3f1a0805,0x1b615c4aea5b48,0x1),(0x19578614a1b0805,0x3b50,0x1),(0x19578614a200805,0x1,0x1),(0x178614a22210805,0x1b04dea6c197ac,0x1)],
[(0x19578614a25210805,0x1,0x1),(0x1957a614a30210805,0x1,0x1),(0x1a895614a30210805,0x3158,0x1),(0x197614a30210805,0x6d73b58,0x1),(0x198614a30210805,0xd866f81b60,0x1),(0x199614a30210805,0x36c9,0x1),(0x1ae614a30210805,0x6d837c1,0x1),(0x1af614a30210805,0x18e05b46f937d2,0x1)],
[(0x195624a30210805,0x1,0x1),(0x195674a30210805,0x6371711,0x1),(0x1956b4a30210805,0x66a1719,0x1),(0x1956f4a30210805,0x18e04d62e537da,0x1),(0x195724a30210805,0xc5e26c173c,0x1),(0x195764a30210805,0x6301731,0x1),(0x1a3954a30210805,0x18b44722e83694,0x1),(0x195784c30210805,0xd872db9b68,0x1)],
[(0x195615d30210805,0xc5e2dc374c,0x1),(0x195766130210805,0x63116f1,0x1),(0x19f95786130210805,0x1,0x1),(0x199786130210805,0x6df36fc,0x1),(0x195856130210805,0x6e03724,0x1),(0x19f956130210805,0x18b45886e136a4,0x1),(0x19578614a31210805,0x62e1172,0x1),(0x195784a33210805,0xdb72fc5b70,0x1)],
[(0x195614a3f210805,0x6ea37e1,0x1),(0x195614a43210805,0x3771,0x1),(0x195786143210805,0x6ef377c,0x1),(0x195614a47210805,0x19ac5e06fd37f4,0x1),(0x195615d4a210805,0x3180,0x1),(0x19572614a210805,0x6311789,0x1),(0x19978614a210805,0x1,0x1),(0x19585614a210805,0x1,0x1)],
[(0x195784a30230805,0xdf0afc5b78,0x1),(0x19578614a3e250805,0x701180a,0x1),(0x19578614a3f250805,0x1,0x1),(0x1957861514a250805,0x3378,0x1),(0x1ae9578614a250805,0x6ff17fa,0x1),(0x19578614a260805,0x18d446ab001802,0x1),(0x19580614a31300805,0xc6cb13181a,0x1),(0x1a8614a31300805,0x71418aa,0x1)],
[(0x199786131300805,0x1c08e2c30298b2,0x1),(0x199614a3f300805,0xcbe3211912,0x1),(0x19978613f300805,0x19904c8b223914,0x1),(0x195614b43300805,0xcd03051918,0x1),(0x195614a47300805,0xcd83251932,0x1),(0x199614b4a300805,0x3200,0x1),(0x1a8614b4a300805,0xc8226e1942,0x1),(0x19961514a300805,0x1,0x1)],
[(0x19561594a300805,0x3948,0x1),(0x1af95614a300805,0x18e460c32a1862,0x1),(0x1ae99614a300805,0x7063958,0x1),(0x1af99614a300805,0xc743071872,0x1),(0x1957861514b300805,0x1,0x1),(0x19978614b300805,0x1,0x1),(0x19591614b300805,0x320a9c46583115972,0x1),(0x19995614b300805,0x190c6107093968,0x1)],
[(0x199614b300805,(readLimbs [0x23f18518ec6082585458,0x1910484]),0x1),(0x19f95786151300805,0x1,0x1),(0x199786151300805,0x7121892,0x1),(0x199967861300805,0x70b3879cbc61730f997a,0x1),(0x19a997861300805,0x1c34e2070d9884,0x1),(0x1ae997861300805,0x1c30e6030c9982,0x1),(0x1af997861300805,0x191848cb0e3874,0x1),(0x19578614a3f310805,0x3240921492313389c,0x1)],
[(0x19578614a40310805,0x64a125292c3faf31198a,0x1),(0x195786143310805,0x64c1262c5ce3031798c2,0x1),(0x1957867614a310805,0xc9a24f58ca,0x1),(0x19778614a310805,0xca0b1a5b80,0x1),(0x1a378614a310805,0xca225418da,0x1),(0x1957e614a310805,0xca025258d0,0x1),(0x19591614a310805,0xca6a571388,0x1),(0x19593614a310805,0x65112a0,0x1)],
[(0x1a895614a310805,0x65518e0,0x1),(0x1a8614a310805,(readLimbs [0x25a58f29484b228d5460,0x19594a22531370c744a0]),0x1),(0x19578614a340805,0xcb225a1b88,0x1),(0x19578614a3e0805,0x1,0x1),(0x19578614a403f0805,0xcb831f38fc,0x1),(0x195614a433f0805,0x3929,0x1),(0x1957861433f0805,0x7263934,0x1),(0x195614a473f0805,0x19b464e73339a4,0x1)],
[(0x19561554a3f0805,0x3318,0x1),(0x1956b614a3f0805,0x6661949,0x1),(0x1ae9578614a3f0805,0x1,0x1),(0x1b09578614a3f0805,0x1,0x1),(0x19995614a3f0805,0x330099465472b3984,0x1),(0x1957861564a0805,0x6701382,0x1),(0x1957861594a0805,0x1,0x1),(0x19578615e4a0805,0x19b84dca71138a,0x1)],
[(0x1957861604a0805,0x1,0x1),(0x1614a30170f0a05,0x67513a9,0x1),(0x178614a170f0a05,0x3408a04e6d336b9bc,0x1),(0x178614a300f0a05,0x73899c5,0x1),(0x19578614a300f0a05,(readLimbs [0x6721450a28e73339b9dc,0x33989d04e8]),0x1),(0x1784a3017110a05,0x73c9a14,0x1),(0x178614a17110a05,0x3410a3c6813419a1c,0x1),(0x178614a30110a05,0x7449a3c,0x1)],
[(0x198784a30170a05,0x74e5ab2,0x1),(0x196786130170a05,0x19dc69534f5aba,0x1),(0x198786130170a05,0x1a0c6973505ac2,0x1),(0x195786230170a05,(readLimbs [0x2771420a68e993515aca,0xcec]),0x1),(0x195786136170a05,0x67813c8a2469b3525ad2,0x1),(0x1957861301c0a05,0x67c13e8a0c6a73545ada,0x1),(0x19578614a1c0a05,0x7555ae2,0x1),(0x19878614a300a05,0x75d5afa,0x1)],
[(0x19578614a360a05,0x1a1c51035e5b02,0x1),(0x195614b30170b05,0x68b1b20,0x1),(0x195614a3f170b05,0x3b28,0x1),(0x195784a3f170b05,0x1d996ce3681b48,0x1),(0x19578614a190b05,0x3b50,0x1),(0x195614a30210b05,0x3b58,0x1),(0x195784a30210b05,0x1db16da36e1b78,0x1),(0x19578614a310b05,0x1a3051a3701b88,0x1)],
[(0x198614a30171105,0x69017c0,0x1),(0x198784a30171105,0x7659b5c,0x1),(0x1ae784a30171105,0xd223669b64,0x1),(0x195804a30171105,0xd24367bb6d,0x1),(0x195614a36171105,0x69317e0,0x1),(0x195786136171105,0xd283689b74,0x1),(0x195614a301c1105,0x6901750,0x1),(0x1957861301c1105,0xd227699b7c,0x1)],
[(0x195804a30191705,0x1ae05763721c10,0x1),(0x195614a36191705,0x34b8aa05722bc1c18,0x1),(0x195786136191705,0x1a605742bd1c20,0x1),(0x1957e614a191705,0xd7e3731c28,0x1),(0x195614b301c1705,0x3568b1c5a02eb1c40,0x1),(0x195784b301c1705,0x6cd1670b445d83745c42,0x1),(0x195614a3f1c1705,0x1b645c62ee1c48,0x1),(0x195784a3f1c1705,0x36f8b805c82ef1c4a,0x1)],
[(0x195804a31301705,0x1c0862e3751bc8,0x1),(0x195614b36301705,0xe083051918,0x1),(0x1ae98614a301705,0x7061831,0x1),(0x1ae95624a301705,0x7081848,0x1),(0x1ae96784a301705,0x1c2c6ed37a1c58,0x1),(0x1ae98784a301705,0xe1837b1c60,0x1),(0x19695804a301705,0xe1e3765bb8,0x1),(0x195786451301705,0x3578c486f037c1c68,0x2258)],
[(0x195786136311705,0x69b14e0c586303799c70,0x1),(0x195786137361705,0x1a7466437d5c78,0x1),(0x195614a3f361705,0xe423251929,0x1),(0x195784a3f361705,0xe443261c80,0x1),(0x195614a42361705,0xe4e3331bf2,0x1),(0x195786142361705,0x1ab0e6837e9c88,0x1),(0x195614b4a361705,0x69e1528,0x1),(0x19561514a361705,0x3948,0x1)],
[(0x1ae95614a361705,0x1a8065432b1bda,0x1),(0x19578614b361705,0x3c90,0x1),(0x195614b361705,(readLimbs [0x2a41540c9055a2a11ba0,0x6a71530cb4544]),0x1),(0x195786151361705,0x77c5c98,0x1),(0x196957861361705,0xe5e37a9ca0,0x1),(0x1ae957861361705,0x3548aac66037b9ca8,0x1),(0x1957e614b4a1705,0x6ae1bf8,0x1),(0x1989678614a1705,0x7805cb0,0x1)],
[(0x1ae9878614a1705,0x3cb8,0x1),(0x196957e614a1705,0x7801c08,0x1),(0x195614a301c1905,0xd642bc1680,0x1),(0x195784a301c1905,0xd662d11c1a,0x1),(0x1957861301c1905,0x35a0ad457a3829c22,0x1),(0x19578614a1c1905,0x3c2a,0x1),(0x19578614a361905,0x1,0x1),(0x1957e78614a1905,0x1,0x1)],
[(0x1989578614a1905,0x3c30,0x1),(0x1957861301d1c05,0x3600bd85ee3875cc2,0x1),(0x19578614a1d1c05,0x3cca,0x1),(0x195614a30211c05,0x6ee1771,0x1),(0x195784a30211c05,0x6ef1c4c,0x1),(0x19578614a211c05,0x1,0x1),(0x195614a30241c05,0x1bc05f22fd1cd2,0x1),(0x195786130241c05,0x37d1becdfc38a9cd4,0x1)],
[(0x195786131301c05,0xd843181c72,0x1),(0x195614a3f301c05,0xdb83253c82,0x1),(0x19578613f301c05,0x1b9c5d23263c84,0x1),(0x195614b4a301c05,0x3658,0x1),(0x19561514a301c05,0x3788,0x1),(0x1ae95614a301c05,0xd883063c62,0x1),(0x19578614b301c05,0x3c92,0x1),(0x195614b301c05,(readLimbs [0x2ca1841b2060a2ed1628,0x1b3c598]),0x1)],
[(0x195786151301c05,0x78d5c9a,0x1),(0x196957861301c05,0xe1678b9ca2,0x1),(0x1ae957861301c05,0x3690b5061878c9caa,0x1),(0x19578614a311c05,0x36a8,0x1),(0x19578614a3f1c05,0x3c9c,0x1),(0x195614a3f1c05,(readLimbs [0x3273780e565ae3919c52,0xb745e232a36d0ca4dca,0x1b845d02e616f]),0x1),(0x19578614b4a1c05,0x6f21798,0x1),(0x1957861514a1c05,0x1,0x1)],
[(0x1969578614a1c05,0x3cb2,0x1),(0x1ae9578614a1c05,0x3cba,0x1),(0x1957e614a313005,0x79b1d00,0x1),(0x1957e614b4a3005,0x7111ce0,0x1),(0x1ae989578614a3005,0x6ff1ce8,0x1),(0x1989678614a3005,0x79e5d10,0x1),(0x1ae9878614a3005,0x3d18,0x1),(0x196957e614a3005,0x79e1cf8,0x1)],
[(0x19578614a363105,0xe283151d02,0x1),(0x1957e78614a3105,0x71b18f0,0x1),(0x1989578614a3105,0x71c1d08,0x1),(0x19578614a373605,0x7201d22,0x1),(0x19578614a3f3605,0x1,0x1),(0x19578614b4a3605,0xe5032c1970,0x1),(0x1957861514a3605,0x1,0x1),(0x1969578614a3605,0x3d12,0x1)],
[(0x1ae9578614a3605,0x3d1a,0x1),(0x195786130170a07,0x39a8cd567434c3a64,0x1),(0x195614a30170b07,0x73d1a28,0x1),(0x195786130170b07,0x39f0cfc6923521ad8,0x1),(0x19578614a170b07,0x75c1b50,0x1),(0x19578614a300b07,0x1d186903601b88,0x1),(0x195614a3017100b,0x3b10,0x1),(0x195784a3017100b,0xec63681b78,0x1)]
])

def level8 : PairedLayers := (pure8,mixed8)

set_option maxRecDepth 85000 in
set_option maxHeartbeats 0 in
def pure9 : PackedLayer := (2,[
[((readLimbs [0x9578614a30170d080500,0x1]),(readLimbs [0x1d40eb0a005602b215c,0x800001000900603a]),0x1),((readLimbs [0x9978614a30170d080501,0x1]),(readLimbs [0x40a809407803c81e6148,0x1900cc0a0090028824,0x402003]),0x1),((readLimbs [0x9d78614a30170d080501,0x1]),(readLimbs [0xb205c07c03e81f6000,0x816]),0x1),((readLimbs [0x957a614a30170d080501,0x1]),0x8060220111,0x1),((readLimbs [0x957b614a30170d080501,0x1]),(readLimbs [0xc00610800460232164,0x808]),0x1),((readLimbs [0x9585614a30170d080501,0x1]),(readLimbs [0xd209903a0420240121,0x801800e0072040034026,0x202]),0x1),((readLimbs [0x9578614a43170d080501,0x1]),(readLimbs [0x40f80a409404a8256150,0x21010c0f00a003c828,0x402004]),0x1),((readLimbs [0x9d9578614a170d080501,0x1]),0x411008904604e027413b,0x1)],
[((readLimbs [0x9578614a302117080501,0x1]),(readLimbs [0x1580ba0bc05e83001a0,0x4802601340a005482e,0x409007]),0x1),((readLimbs [0x957861514a3017080501,0x1]),0x104002c0164188,0x1),((readLimbs [0x9578614a30170d080705,0x1]),0x20c00640324200164,0x1),((readLimbs [0x9578614a3017120d0805,0x1]),0x20d806805a02d216c,0x1),((readLimbs [0x9578614a3019170d0805,0x1]),(readLimbs [0x2e01a00b886842e81a4,0x1070042021410b0a4054]),0x1),((readLimbs [0x9578614b4a30170d0805,0x1]),0x1098062033219c,0x1)]
])

set_option maxRecDepth 85000 in
set_option maxHeartbeats 0 in
def mixed9 : PackedLayer := (33,[
[(0x19578614a300d080500,0xd0e287343c,0x1),(0x19578614a300d080201,(readLimbs [0x40523fc1fe98523811c8,0x1000006004002800c808,0x802002001]),0x1),(0x178614a130d080501,(readLimbs [0x41f62b107e03f45692b8,0x61030c1f00fa15803e,0x20c]),0x1),(0x178614a25170d080501,(readLimbs [0x42062b908204145792f8,0x420010215c040]),0x1),(0x1a8614a30170d080501,0x42102c00848b043892d8,0x1),(0x1624a30170d080501,0x42202c80948c06591441,0x1),(0x1674a30170d080501,0x8b4026630b,0x1),(0x16b4a30170d080501,0x41100b008c0b60272324,0x1)],
[(0x1724a30170d080501,0x203805c0ba0292311,0x1),(0x1764a30170d080501,0x45e0319,0x1),(0x1a34a30170d080501,0x45f01c9,0x1),(0x1614a43170d080501,(readLimbs [0x43a03280e88ca4669300,0x105802c]),0x1),(0x19d78614a170d080501,(readLimbs [0x372e3070030c1840c0,0x400c4b8026201a97104c,0x24108020122013000013,0x23120012010202212081,0x402002801500ac1000]),0x1),(0x17e614a170d080501,(readLimbs [0x468281011a08f06d9308,0x43d020219c082]),0x1),(0x185614a170d080501,(readLimbs [0x6901f11088d2449824d,0x41900c90f8084]),0x1),(0x191614a170d080501,(readLimbs [0x3f22211b089706e9310,0x40800d110c0d6]),0x1)],
[(0x178614a190d080501,(readLimbs [0x44f827d1be512289344c,0x113c09e86f027913d8de]),0x1),(0x1784a301a0d080501,0x11400e005a881a,0x1),(0x178614a1a0d080501,(readLimbs [0x4688345411208e631454,0x11500aa07102a11548e2]),0x1),(0x178614a30250d080501,(readLimbs [0x47263a11ca0e54749328,0x803501ac7203921d00e4,0x206]),0x1),(0x178614a250d080501,(readLimbs [0x23a60e08e903863a00e4,0x21da0eb00a63b51ce4c8,0xa40aa3b31cc800075a05,0x31cc0eac0a03b10010e,0xea80a23b01d401507640,0x40b005a02d8]),0x1),(0x19578614a250d080501,(readLimbs [0x47766191de0ef4c39348,0x31018c7703ba30c0ee,0x206]),0x1),(0x1614a43300d080501,0x105c02e47b03d9,0x1),(0x19978614a300d080501,(readLimbs [0x800402200900c808405,0x812]),0x1)],
[(0x19d78614a300d080501,0x1,0x1),(0x19f78614a300d080501,(readLimbs [0x483662920a1074c593c8,0x1024102081400b310104]),0x1),(0x17e614a300d080501,0x4840452234a0a0a1851c,0x1),(0x1957e614a300d080501,(readLimbs [0x8e263928a1490c993d0,0x81c80f605022d18c]),0x1),(0x18d614a300d080501,0x41b00d923c11e4a7853d,0x1),(0x191614a300d080501,0x209024010a4912554,0x1),(0x1a895614a300d080501,(readLimbs [0x9326412be15f4ca93d8,0x820010206024c190]),0x1),(0x199614a300d080501,0x12501286701381,0x1)],
[(0x1a8614a300d080501,(readLimbs [0x23c60e88f103a63b00f4,0x11ea0280cb936004c4f8,0x241540082a281c0a8807,0xc805580487e20792548f,0x40c03f003c12a00263]),0x1),(0x19578614a310d080501,(readLimbs [0x4ba85d533251628b345c,0x82e81748cc05d12e9998,0x104c026813604]),0x1),(0x19578614a330d080501,(readLimbs [0xbe05e12f898f0c7b3f0,0x82801500a9024178]),0x1),(0x17861554a0d080501,(readLimbs [0x8d526b13619ab0d686c5,0x41a20d43481a4]),0x1),(0x1614a30170f080501,0x211039c9d86881948,0x1),(0x178614a170f080501,(readLimbs [0x4ea875c3b651232a1952,0x46f07513ac9da]),0x1),(0x178614a300f080501,0x4ee27813ba1e132b195a,0x1),(0x19578614a300f080501,(readLimbs [0x4ef878c3ce51632c1962,0x7000cccc07793c49e6,0x83a01d40f]),0x1)],
[(0x1614a301710080501,0x13d09f4607196a,0x1),(0x1784a301710080501,0x470081a,0x1),(0x178614a1710080501,(readLimbs [0x4fb281241141028c1972,0x43d43883e09f2]),0x1),(0x178614a3010080501,0x48447e13fca0aa09197a,0x1),(0x19578614a13080501,(readLimbs [0x8e0083041c20c9075480,0x13681b4]),0x1),(0x1614a302117080501,(readLimbs [0x5b0328420ac816555e8,0x846]),0x1),(0x17861302117080501,(readLimbs [0x8660849594a1316595f0,0x11900c8]),0x1),(0x178614a2117080501,(readLimbs [0x50f2b3043a21f16655f8,0x87c03e43481a521c]),0x1)],
[(0x167614a3017080501,0x5132b48,0x1),(0x180614a3017080501,0x56a0922,0x1),(0x19580614a3017080501,0x421410020025a16b092a,0x1),(0x197614a3017080501,0x29705b04142991982,0x1),(0x198614a3017080501,0x90c16d14d0,0x1),(0x199614a3017080501,(readLimbs [0xa509785b82eaa9b1608,0x109012c]),0x1),(0x1a3614a3017080501,0x5300b80,0x1),(0x1a8614a3017080501,0xae21345530,0x1)],
[(0x195624a3017080501,0x122426217214e0,0x1),(0x1674a3017080501,(readLimbs [0x8f401100945220e711e8,0x44c04c9230840141212,0x214808c04e07b01d]),0x1),(0x195674a3017080501,0x92812614e8,0x1),(0x1956b4a3017080501,(readLimbs [0x96053033426417654f0,0x848]),0x1),(0x195724a3017080501,0x125c19c17314f8,0x1),(0x195764a3017080501,0x12642661741500,0x1),(0x1a3954a3017080501,0x127026a1771510,0x1),(0x1a34a3017080501,(readLimbs [0x51485a3d452c29211f0,0x1f007611001aa4d8214,0x424014]),0x1)],
[(0x195614b3017080501,0x128026e17814e0,0x1),(0x1957861513017080501,(readLimbs [0x833019000405c01940c8,0x805402d00c093a055066,0xa00d407003c02c40c493,0x82200b024002801]),0x1),(0x19561553017080501,(readLimbs [0xa606784e02f217a5518,0x10a014a]),0x1),(0x19678613017080501,(readLimbs [0x17b08a44e52f6b31198a,0x42a0152450a72]),0x1),(0x19778613017080501,(readLimbs [0x53a0be04662faa0b1992,0x215a2ac22a]),0x1),(0x19978613017080501,(readLimbs [0x53b0bf045a27697e5610,0x85802c45802c122c]),0x1),(0x1a378613017080501,(readLimbs [0x91729e060023113d4c0a,0x42d01902b0162]),0x1),(0x1957a613017080501,(readLimbs [0x182090c515314aa5199a,0x85402e456846ca7c]),0x1)],
[(0x1957e613017080501,(readLimbs [0x11929f860c2451464c5a,0x21580bd15c]),0x1),(0x19585613017080501,(readLimbs [0xd008e15003081288a3a,0x42c01822c016e]),0x1),(0x1958d613017080501,(readLimbs [0xd108e950430c1298c62,0x218a130164]),0x1),(0x19593613017080501,(readLimbs [0xb305c050c30e1484c6a,0x21680c809a]),0x1),(0x1a895613017080501,(readLimbs [0x51f2a206202569494c72,0x21982d023c]),0x1),(0x1a8613017080501,(readLimbs [0x29514989011d023f074a,0x24350a40f747b00a805c,0x698909520bc2248360a5,0xe048085611101ba4300a,0x620b601602a406007d01,0x43441681280]),0x1),(0x195784a3317080501,0x10d417e1905538,0x1),(0x19578613317080501,(readLimbs [0x54b0c784fd322a0c19a2,0x43601b8304258]),0x1)],
[(0x19578614a3f17080501,0x438096964825b1925618,0x1),(0x195614a3f17080501,0x8721931558,0x1),(0x195614a4317080501,(readLimbs [0xcf0a6865032aab81620,0x10ec19a]),0x1),(0x19578614317080501,(readLimbs [0x54e0cb053229c9965628,0x87803c4680341298]),0x1),(0x17867614a17080501,(readLimbs [0x5502cc85492af19a5630,0x87e04406b036129e]),0x1),(0x19978614a17080501,(readLimbs [0x8e10aa066c2a899b5638,0x136c1b6]),0x1),(0x1957e614a17080501,0x16702ac9a35640,0x1),(0x180614a17080501,(readLimbs [0x29402789091d4241075a,0x21182bc90f42a03e51f0,0xe90e02aa6742ae8400a8,0x1234809215321e853c08,0x7e04b021a36407c0d502,0x11150]),0x1)],
[(0x19580614a17080501,0x83e19e0afa,0x1),(0x19585614a17080501,0x4db06e03882aa19f0ac2,0x1),(0x19591614a17080501,(readLimbs [0xe30d08569348abb1648,0x89c]),0x1),(0x19593614a17080501,0x13743441a55650,0x1),(0x19578615517080501,(readLimbs [0xe20712564b4c1598d32,0x9c2]),0x1),(0x19578726117080501,(readLimbs [0xe64a8969c2b715c8d42,0x22501341ca]),0x1),(0x19578614a19080501,0x5600b02,0x1),(0x195784a301a080501,0x22882192da9905658,0x1)],
[(0x1957861301a080501,(readLimbs [0x1a90bea60d322a0d19aa,0x8a40530558584ac4]),0x1),(0x19578614a1a080501,0x5630d5067141c2cd19b2,0x1),(0x1614a3021080501,(readLimbs [0x47047d01640c00ec1218,0x1740c405c0b491852ce,0x46302f]),0x1),(0x178614a3021080501,0x56a2b54,0x1),(0x19578614a3021080501,(readLimbs [0x5922b5c64a5a22d15730,0x45802c215c2d6]),0x1),(0x195614a3021080501,0x8be19336c0,0x1),(0x178614a21080501,(readLimbs [0x2cf03789111da244076a,0xc6660da16883883ed1f6,0x246d4b411c53350674ce,0x503580d499a2338674b3,0xd806e43581b80d68d643,0x11b10]),0x1),(0x19578614a21080501,0x59e2cf4,0x1)],
[(0x19578614a25080501,(readLimbs [0x784d586b03569ac57a8,0x8f0]),0x1),(0x19578614a3f30080501,(readLimbs [0x5b02ef86b63611df5878,0x8f207943d01d035a]),0x1),(0x195614a4330080501,0x23e03383681e017d8,0x1),(0x19578614330080501,(readLimbs [0x5b50f086ce36a9e15888,0x8fa07d4688345366]),0x1),(0x1957861514a30080501,0x3820,0x1),(0x17867614a30080501,0x48504886d8b705bb4e64,0x1),(0x1957867614a30080501,(readLimbs [0x9b92f206f139b1e55890,0x11f81068a803a86dc806]),0x1),(0x19778614a30080501,(readLimbs [0x9be0f306fd41e31319ba,0x90e]),0x1)],
[(0x19978614a30080501,0xb801c05828,0x1),(0x1a378614a30080501,(readLimbs [0x9b0e0879c3849e858a0,0x910]),0x1),(0x1957e614a30080501,(readLimbs [0x8c4df87a43969f158a8,0x90e]),0x1),(0x180614a30080501,(readLimbs [0x8ff47e09251dc2450782,0x28d39888a0dc22843b6,0x4090447a29c37a4840db,0x249221415]),0x1),(0x19580614a30080501,(readLimbs [0x2f605d09291de246078a,0xa22c3728a20ee26c1178,0xe0a44d682f93d40030e6,0x782040ee07203b001136,0x124d10409545]),0x1),(0x1958d614a30080501,0x24c23783881eb0e72,0x1),(0x19591614a30080501,(readLimbs [0xe40f6873d3e4b0618b0,0x1269172]),0x1),(0x19593614a30080501,0x48804d837c3dc1f358b8,0x1)],
[(0x19995614a30080501,0x24e071438e1ef1838,0x1),(0x1a895614a30080501,(readLimbs [0x1c60e407c03ac9f458c0,0x12780f0]),0x1),(0x199614a30080501,(readLimbs [0x8fd0448bf41403081238,0x826412e1c904306b817e,0x24e]),0x1),(0x1a8614a30080501,(readLimbs [0x2fe17b82ec63224b5240,0x22303628bd0faa4011fc,0xd40e5021c35e0c04e8,0x127d11009a03c035c13]),0x1),(0x195786b6130080501,(readLimbs [0xe64dd17d83a51d78fba,0x4a905602c5170]),0x1),(0x19995786130080501,(readLimbs [0x5f80e9c7523b31f85858,0x9680b44e99750bb2]),0x1),(0x199786130080501,(readLimbs [0xad57c09311e424c0792,0x46c91821014808c3015a,0x40c14eac2ac3a30ae4ed,0x927549569d12570768b6,0x580b345983951640e505,0x4b505622d51]),0x1),(0x19578614a31080501,0x12ec1769dd0eea,0x1)],
[(0x19578614a33080501,(readLimbs [0x1de0fc87a542031a19c2,0x12f4180]),0x1),(0x19578614a3f080501,(readLimbs [0x31c06609351e624d079a,0xa0143cb0c64f54792192,0x81e526307a880a9e4264,0x2a32118a0ca062032c0e,0x4c806]),0x1),(0x1957861554a080501,0x271838d3f41fa5928,0x1),(0x19578615d4a080501,(readLimbs [0x8d307203913f81fc5938,0x13501a8]),0x1),(0x195786b614a080501,0x13743f65fe5002,0x1),(0x1957872614a080501,0x26b837c3fa5ff5012,0x1),(0x195786130170a0501,(readLimbs [0x604902a8196623331cc8,0x4e807483c8236]),0x1),(0x195614a30170b0501,0x27a83f44143391cd0,0x1)],
[(0x195786130170b0501,(readLimbs [0x14b0d4882c41820d1cd8,0x27b03dc202]),0x1),(0x19578614a170b0501,0x16a841c33c1ce0,0x1),(0x19578614a300b0501,(readLimbs [0x1000fc883c42033f1ce8,0x9fc]),0x1),(0x195614a301c170501,(readLimbs [0x16e0bc865044634c1b50,0x142829a]),0x1),(0x195784a301c170501,(readLimbs [0x17a0ca8849446b4d1b58,0x28585d42ec]),0x1),(0x1957861301c170501,(readLimbs [0x1840cb0846426a241b60,0xa1810d08e15382fc]),0x1),(0x19578614a1c170501,(readLimbs [0x19b0cf8698428a251b68,0xaaa]),0x1),(0x195614a3630170501,0x28806b83681e01a88,0x1)],
[(0x19578613630170501,(readLimbs [0x1b50f088564362281ac0,0xa2211208e9504364]),0x1),(0x1957e614a30170501,0x5c010c0,0x1),(0x19895614a30170501,0xb8a1c71a99,0x1),(0x19580784a30170501,(readLimbs [0x1d10e9075c42d61d1148,0x518095156c2b8]),0x1),(0x1ae95784a30170501,(readLimbs [0x1d410ba86643c22a1aa0,0x28f047c3a6]),0x1),(0x195804a30170501,(readLimbs [0x11b0908d4069024e1020,0x8542582110b08d58228,0x614c10ca45442c12210d,0xb07683b011c0dd04a036,0x2e15d08e85442521d908,0x51e08d04aca]),0x1),(0x19578614a36170501,0x14d04563611b70,0x1),(0x195614a36170501,(readLimbs [0x1311af04dc6c43491278,0x84c82701e20a684b8424,0x53509804d82661ef097]),0x1)],
[(0x195786136170501,(readLimbs [0x13e0a28d646942501028,0x252c4261621160d90272,0x614e10f44e843b14610e,0xc04ec3ee1400fb051c3c,0x7814a0a4050c2b65420f,0x54409e85242]),0x1),(0x1957e78614a170501,0x2ff080043f22d1b78,0x1),(0x1989578614a170501,0x310088545c3671b80,0x1),(0x1957e614a170501,(readLimbs [0x1631b48d986961601288,0x564c4221f2ab0888428,0x810610085543f65580fd,0x15682a]),0x1),(0x19578614a301c0501,0x15c4456b7e1c18,0x1),(0x195614a301c0501,(readLimbs [0x16c0b90dec2f037f1290,0x5d02e61c50b786d032e,0x5770b8]),0x1),(0x1957861301c0501,(readLimbs [0x1820c50de06e22531030,0x263c458a264d48e042f6,0xa19811545f045318b114,0x386303a657f0e9161436,0x1c1800c6861c3501860d,0x5880c086243]),0x1),(0x19578614a1c0501,(readLimbs [0x2274d50e2070c37212a0,0x86903fc1a011728b5346,0xb4a1a20d0]),0x1)],
[(0x19578614a36300501,(readLimbs [0x1b10e207ac45ea341c80,0xb5e]),0x1),(0x1957e78614a300501,(readLimbs [0x1d00ff88084612361c88,0xb84]),0x1),(0x1989578614a300501,(readLimbs [0x1c811888c946e38d1c90,0xb8c]),0x1),(0x1957e614a300501,(readLimbs [0x1de1c78e2c7141dd12a8,0x8c837c2302e588cc45e,0xe1ab10187103fa5ce0fe,0xb8c1c30eb070439]),0x1),(0x19578614a360501,(readLimbs [0x2354fc8e5c72a39312b0,0x7fc3d82374f308d93e2,0x81e70fa87cc3dc1ed0f9,0x2f807a03e]),0x1),(0x1614a30170d080705,0x63d12188f4c8672d596b,0x1),(0x178614a170d080705,(readLimbs [0x642322198c51532e5973,0x6411210910482]),0x1),(0x178614a300d080705,0x6451248914c9272f597b,0x1)],
[(0x19578614a300d080705,(readLimbs [0x24a1268918c9464d33f0,0xc7623c11e18e848c]),0x1),(0x195614a3017080705,0x63e123893c4a43305cd0,0x1),(0x19578613017080705,(readLimbs [0x6501298cc9668b355cd8,0x63f120093049c]),0x1),(0x19578614a17080705,0x328895059a3365ce0,0x1),(0x19578614a30080705,(readLimbs [0x25512b0c6866eb385ce8,0x1920496]),0x1),(0x19578614a130d0805,0x683141aa0dd9c2ce3674,0x1),(0x1614a3019170d0805,0x6601488af45226bd35f4,0x1),(0x178614a19170d0805,(readLimbs [0x29434a3afcd29294b5fc,0x34a0a5157e]),0x1)],
[(0x19578614a25170d0805,0x199c5a02d03684,0x1),(0x1957a614a30170d0805,(readLimbs [0x2d1011a0bcda24200184,0x84048824612808d85e,0x109c03e25c00f]),0x1),(0x1a895614a30170d0805,0x65812c19b45a42d23714,0x1),(0x197614a30170d0805,0x6a81698aa0da67415a0b,0x1),(0x198614a30170d0805,(readLimbs [0x2a916a0a5cdac7401a13,0xcde]),0x1),(0x199614a30170d0805,(readLimbs [0x2723550b545546d5371c,0xce4]),0x1),(0x195624a30170d0805,0x19c05562d814e9,0x1),(0x195674a30170d0805,(readLimbs [0x2971560b64564edf7a1a,0xce2]),0x1)],
[(0x1956b4a30170d0805,(readLimbs [0x27713f8ab45b42b33724,0xce4]),0x1),(0x195724a30170d0805,(readLimbs [0x2731400ab85b82e035ac,0xcba]),0x1),(0x195764a30170d0805,(readLimbs [0x27413c0ac05ba2b43709,0xcbc]),0x1),(0x1a3954a30170d0805,(readLimbs [0x2981588b7856c6e53524,0x19684ea]),0x1),(0x19578614a31170d0805,0x65b12da96ddcc2e63734,0x1),(0x195784a33170d0805,(readLimbs [0x2b71738ab25d13445a2b,0xcfa]),0x1),(0x195614a43170d0805,(readLimbs [0x27f35c8ba45726e93754,0xcfe]),0x1),(0x195615d4a170d0805,0x65e1410a14d742ec1769,0x1)],
[(0x19d9578614a170d0805,0xd782bc35e4,0x20d8),(0x19978614a170d0805,0x6841422a11ddc2ee3774,0x1),(0x19585614a170d0805,0x3420a1850c6ef1779,0x1),(0x178614a30190d0805,0x1,0x1),(0x19578614a30190d0805,0x197c5862c3361c,0x1),(0x178614a190d0805,(readLimbs [0xec09318a32d1828c9461,0xaa31d18ac6b30ab1a4c2,0x6ec67308b18cc36c0331,0x12b194c26c6130cb004c,0x662931198acc426273]),0x1),(0x19578614a190d0805,0x1,0x1),(0x195784a301a0d0805,(readLimbs [0x2f016b4b665d13465a3b,0x19bd598]),0x1)],
[(0x19578614a1a0d0805,0x1,0x1),(0x19578614a30250d0805,0x19a05e42f23794,0x1),(0x19578614a250d0805,(readLimbs [0xb1b37a4bce5e326b18dc,0x89ade362f43799bc4cd6,0x6819409a045e82f3178]),0x1),(0x19578614a31300d0805,(readLimbs [0x2f637b3c3cded2f6b87c,0x9b14d8e6517b0bd961e,0x336]),0x1),(0x195614a43300d0805,(readLimbs [0x28037e0c745f871d38f4,0xd00]),0x1),(0x19578614b4a300d0805,0x3820,0x1),(0x19561554a300d0805,0x33c0a14e003201909,0x1),(0x1979578614a300d0805,0x66a1914,0x1)],
[(0x1999578614a300d0805,0x33689b54dae661338,0x1),(0x19d9578614a300d0805,0x3340,0x1),(0x19f9578614a300d0805,0x6661848,0x1),(0x19978614a300d0805,(readLimbs [0x26e537399c61430a3854,0xcdc]),0x1),(0x19995614a300d0805,(readLimbs [0x3021920c04e04724386c,0x33a89d4e02]),0x1),(0x199614a300d0805,(readLimbs [0xb0e97d4a3ed1a28f9469,0x8bfcce26f933eaa39d1c,0xe67117f8be44faf03337,0xa0a08ce62821399c0c4d,0x19d84ec67433]),0x1),(0x19578614a310d0805,(readLimbs [0x312b3d2c4a4f4f1093f0,0x8e162467ab8819f9470,0x427a91c3c404fcf1273d,0xc89f1ccc26518929e8e2,0xf327c13da9e4cf8a7b73,0x19ec4]),0x1),(0x19578614a330d0805,0x6661914,0x1)],
[(0x1957861554a0d0805,0x3930,0x1),(0x19578615d4a0d0805,0x3940,0x1),(0x195614a3017100805,0x3468ce8e7a7415cf0,0x1),(0x195784a3017100805,(readLimbs [0x2b71780d01688b465cf8,0xd1c]),0x1),(0x19578613017100805,(readLimbs [0x73e3a14d0e68ab475cf9,0x1a3c676]),0x1),(0x195614a3019170805,(readLimbs [0x2a31608b1069236a1b5a,0xd24]),0x1),(0x19578613019170805,(readLimbs [0x3483a50db069134a5b62,0x693149ab0858a]),0x1),(0x19578614a19170805,0x3638d2c6da34b5b6a,0x1)],
[(0x195614a3021170805,(readLimbs [0x2d516d0ba469c7731ba2,0xd72]),0x1),(0x19578613021170805,(readLimbs [0x2e45750d3cee874f9ba4,0x1b8c5c8]),0x1),(0x19578614a21170805,0x3770bbc5deb751baa,0x1),(0x19578613130170805,(readLimbs [0x3503ac0de06a13585bc2,0x69514aabe0622]),0x1),(0x195614a3f30170805,(readLimbs [0x2f917e0c746b43791ada,0xd5c]),0x1),(0x19578613f30170805,(readLimbs [0xafa18f0d6cef435b9bd2,0x1ad456a]),0x1),(0x195614b4a30170805,0x34b0a805fa35e1bd8,0x1),(0x19561514a30170805,0x35d0bfc60035f1be0,0x1)],
[(0x1ae95614a30170805,(readLimbs [0x3011810d486c037d1aaa,0xd30]),0x1),(0x19578614b30170805,0x3828d846fc3615bf2,0x1),(0x195614b30170805,(readLimbs [0x34c165adfc53234d59c8,0x8ae06a669a1a88a9d6c4,0xe30714d8c2053c2a317d,0x3510a8453]),0x1),(0x19578615130170805,(readLimbs [0x3571b18e006aeb635c02,0x1af0614]),0x2168),(0x19695786130170805,(readLimbs [0x7641c08d526ad3645c0a,0x3858d50eac]),0x1),(0x1ae95786130170805,(readLimbs [0x3553b28e086ab3655c12,0x3520a9161a]),0x1),(0x19578614a31170805,0x1a9854cb831c1a,0x1),(0x19578614a3f170805,0x1d8cf083639c22,0x1)],
[(0x195614a3f170805,(readLimbs [0x3659540d7669eb3b59d0,0x9ac96b86b75a70b3170a,0x2b318f8ae46c06a91af,0x78ae86482aa1908ab464,0x3588ad85682b015]),0x1),(0x19578614b4a170805,(readLimbs [0x2bb5928d9870c3665c32,0xd76]),0x1),(0x1957861514a170805,0xe4c3871c3a,0x1),(0x1969578614a170805,0x7671b48e206ceb695c42,0x1),(0x1ae9578614a170805,0x1da07123685c4a,0x1),(0x19578614a30190805,0x76e1b72,0x1),(0x19578614a190805,(readLimbs [0xb705b7ab2159a33c59e0,0x8b2564a3701b78b2059a,0xd94aca164]),0x1),(0x19578614a30210805,(readLimbs [0xae21680e00f087809c24,0x1b485a4]),0x1)],
[(0x195614a30210805,(readLimbs [0xb829698dea6ef33e59e8,0x1b7d6f26e75c29dd8de0,0x630017e0bac6fa6d41be,0x68b705d82e01808b5c5b,0x36f0b945c22dd17]),0x1),(0x19578614a210805,0x3930e24f0e7899c3c,0x1),(0x19578614a31300805,0x6f717bae2872038a5c82,0x1),(0x19578614a3f300805,0xde43941ca2,0x1),(0x19578614b4a300805,(readLimbs [0x3065938e2c72a38b5caa,0x37f0bf960c]),0x1),(0x1957861514a300805,0x3848bcc6503961cb2,0x1),(0x1969578614a300805,0x78d1c78e5c71ab8f5cba,0x1),(0x1ae9578614a300805,(readLimbs [0x38c1c70e60718b8e5cc2,0xde8]),0x1)],
[(0x19578614a310805,(readLimbs [0xb131c8ac5563433f59f8,0x8e48626b9118a8c69724,0x831958bac5c62c316593,0xe3031458c8c6162]),0x1),(0x19578614a3f0805,(readLimbs [0x2f21940e60f2c7989cb4,0xe46]),0x1)]
])

def level9 : PairedLayers := (pure9,mixed9)

set_option maxRecDepth 85000 in
set_option maxHeartbeats 0 in
def pure10 : PackedLayer := (0,[

])

set_option maxRecDepth 85000 in
set_option maxHeartbeats 0 in
def mixed10 : PackedLayer := (3,[
[(0x1614a30170d080501,(readLimbs [0x40500292b80480242528,0xa188852c2941740a0050,0x2c62018101887242d208,0xb002c06000601c80b402,0x12409004002080e00720,0x8]),0x1),(0x178614a30170d080501,(readLimbs [0x43163190c60634638618,0x431018a18c062]),0x1),((readLimbs [0x9578614a30170d080501,0x1]),(readLimbs [0x60310014c0a4050,0x900d16280d001b2c5978,0x100883240360060b1006,0x2102600804181940ca8a,0x1240442090c98a040823,0x231040a000803200c88,0xa80560300c80648090,0x1003000600100b8014,0x2020011008c07]),0x1),(0x195614a30170d080501,(readLimbs [0x6501d11448ca4b605b1,0x81400a20f80e80a2]),0x1),(0x178614a170d080501,(readLimbs [0xa6612829904a4a6012c,0x50a805502a257804018a,0x900d62bd0be024066815,0x310a9854854a06a15e0a,0xae454206d15d85e41243,0x2ba0bc024c6602a30340,0x1cc54406915c0a800d8,0x607a08e01c023207208c,0x40f807903e81e00f]),0x1),(0x19578614a170d080501,(readLimbs [0x45863391620b14678630,0x80405802c219c0b0]),0x1),(0x178614a300d080501,(readLimbs [0x4a7613029d04c4a70134,0xc0698e742ba1580ae056,0x6c2b615a1b6834873836,0x9a1b5834073236906a8e,0x38c6d40d11cc0da01a83,0xed07403ac1d40e00710,0x83b01d2]),0x1),(0x19578614a300d080501,(readLimbs [0xa861382a104e4a8013c,0xc33499a0cb0108358000,0xd01b63a51a6044081866,0x91b200206ea0da1d20d,0x286e20dd1d18d242244,0x1132040dcc1b03a11b08,0xdc01b83a21b0002c690,0xa804c02806e40d91d0,0x903242040f3064040c18,0x83c019810007]),0x1)],
[(0x19578614a3017080501,(readLimbs [0x9144b22711d20ee07a8,0x10dc06e8700488258138]),0x1),(0x195614a3017080501,(readLimbs [0x3807301001d40dd0548,0x822c0be89d019823110e,0x405204900d011e04e44b,0xe01e006a07a01d81080d,0x21f00d807e03d01]),0x1),(0x19578613017080501,(readLimbs [0x8e306f02a910c0aa0432,0x22211100ec021811c08e,0xb090427826111a86004f,0x2278129044049c12112,0x90095248013d13008d03,0x24a1ac0a6094222224c8,0xfa04503f01f109207c0,0x425a12c0ba84a02e8129,0x898046426813108c04d]),0x1),(0x19578614a17080501,(readLimbs [0xf106f81781ec0ab4558,0xa2390c209f444a2241e6,0xc06144f826913285644d,0x1017013409902b026c11,0xaa02c042216410805944,0x8b685b02d01690]),0x1),(0x19578614a30080501,(readLimbs [0xfc07d01fc2000ac4560,0xa2811000a444522281fc,0x8a405121bc142872451,0x101bd142072051828010,0xd008543a82140ea88305,0x3881ed0ee87703b01d90,0x23c81c50f60794]),0x1),(0x19578614a30170d0805,(readLimbs [0xeb27793dc9d70ef87bc,0x2c01a00d307583bc1ee,0x12c81648b2660]),0x2058),(0x195614a30170d0805,(readLimbs [0xe5870c3729b40dc86d1,0x131d1f04db66da3b6166,0x80e725b939097a8f0270,0xeb3c01c00c767c03a096,0x7c0e805a12dc1ce0e405,0x6a83389700ce05c13301,0x17e4b905f82e49a80b50,0x9760bb25d12e8]),0x1),(0x19578614a170d0805,(readLimbs [0x8f927a43ca1c50c807cc,0x3219f20f42791388990,0x4c246c03099e80f2071,0x9820ad06c43081b]),0x1)],
[(0x19578614a300d0805,(readLimbs [0x4cf07fc3f61f70d7080c,0x833d1fe4fd27d935d202,0x20cf67f83f41f60d7680,0x903441920ca06cc3649b,0x9a50d226]),0x1)]
])

def level10 : PairedLayers := (pure10,mixed10)

end ChargedData

namespace ChargedFinish
open ChargedChains ChargedData SignedBasis

theorem sound3 : ∀ left i s, look dictionary emptyLayers left i = some s → Refuted 3 left s :=
  emptyCharged dictionary 3

abbrev cc0 (i : Nat) : Prop := checkGroup dictionary emptyLayers level4 3 false i = true

set_option maxRecDepth 85000 in
set_option maxHeartbeats 0 in
theorem p4_0 : cc0 0 := by decide +kernel
abbrev cc1 (i : Nat) : Prop := checkGroup dictionary emptyLayers level4 3 true i = true

set_option maxRecDepth 85000 in
set_option maxHeartbeats 0 in
theorem m4_0 : cc1 0 := by decide +kernel
theorem sound4 : ∀ left i s, look dictionary level4 left i = some s → Refuted 4 left s := by
  apply groupSound dictionary emptyLayers level4 3 sound3
  · intro left j
    cases left
    · fin_cases j
      · exact p4_0
    · fin_cases j
      · exact m4_0
  · decide +kernel

abbrev cc2 (i : Nat) : Prop := checkGroup dictionary level4 level5 4 false i = true

set_option maxRecDepth 85000 in
set_option maxHeartbeats 0 in
theorem p5_0 : cc2 0 := by decide +kernel
set_option maxRecDepth 85000 in
set_option maxHeartbeats 0 in
theorem p5_1 : cc2 1 := by decide +kernel
set_option maxRecDepth 85000 in
set_option maxHeartbeats 0 in
theorem p5_2 : cc2 2 := by decide +kernel
set_option maxRecDepth 85000 in
set_option maxHeartbeats 0 in
theorem p5_3 : cc2 3 := by decide +kernel
abbrev cc3 (i : Nat) : Prop := checkGroup dictionary level4 level5 4 true i = true

set_option maxRecDepth 85000 in
set_option maxHeartbeats 0 in
theorem m5_0 : cc3 0 := by decide +kernel
set_option maxRecDepth 85000 in
set_option maxHeartbeats 0 in
theorem m5_1 : cc3 1 := by decide +kernel
set_option maxRecDepth 85000 in
set_option maxHeartbeats 0 in
theorem m5_2 : cc3 2 := by decide +kernel
set_option maxRecDepth 85000 in
set_option maxHeartbeats 0 in
theorem m5_3 : cc3 3 := by decide +kernel
theorem sound5 : ∀ left i s, look dictionary level5 left i = some s → Refuted 5 left s := by
  apply groupSound dictionary level4 level5 4 sound4
  · intro left j
    cases left
    · fin_cases j
      · exact p5_0
      · exact p5_1
      · exact p5_2
      · exact p5_3
    · fin_cases j
      · exact m5_0
      · exact m5_1
      · exact m5_2
      · exact m5_3
  · decide +kernel

abbrev cc4 (i : Nat) : Prop := checkGroup dictionary level5 level6 5 false i = true

set_option maxRecDepth 85000 in
set_option maxHeartbeats 0 in
theorem p6_0 : cc4 0 := by decide +kernel
set_option maxRecDepth 85000 in
set_option maxHeartbeats 0 in
theorem p6_1 : cc4 1 := by decide +kernel
set_option maxRecDepth 85000 in
set_option maxHeartbeats 0 in
theorem p6_2 : cc4 2 := by decide +kernel
set_option maxRecDepth 85000 in
set_option maxHeartbeats 0 in
theorem p6_3 : cc4 3 := by decide +kernel
set_option maxRecDepth 85000 in
set_option maxHeartbeats 0 in
theorem p6_4 : cc4 4 := by decide +kernel
set_option maxRecDepth 85000 in
set_option maxHeartbeats 0 in
theorem p6_5 : cc4 5 := by decide +kernel
set_option maxRecDepth 85000 in
set_option maxHeartbeats 0 in
theorem p6_6 : cc4 6 := by decide +kernel
set_option maxRecDepth 85000 in
set_option maxHeartbeats 0 in
theorem p6_7 : cc4 7 := by decide +kernel
set_option maxRecDepth 85000 in
set_option maxHeartbeats 0 in
theorem p6_8 : cc4 8 := by decide +kernel
abbrev cc5 (i : Nat) : Prop := checkGroup dictionary level5 level6 5 true i = true

set_option maxRecDepth 85000 in
set_option maxHeartbeats 0 in
theorem m6_0 : cc5 0 := by decide +kernel
set_option maxRecDepth 85000 in
set_option maxHeartbeats 0 in
theorem m6_1 : cc5 1 := by decide +kernel
set_option maxRecDepth 85000 in
set_option maxHeartbeats 0 in
theorem m6_2 : cc5 2 := by decide +kernel
set_option maxRecDepth 85000 in
set_option maxHeartbeats 0 in
theorem m6_3 : cc5 3 := by decide +kernel
set_option maxRecDepth 85000 in
set_option maxHeartbeats 0 in
theorem m6_4 : cc5 4 := by decide +kernel
set_option maxRecDepth 85000 in
set_option maxHeartbeats 0 in
theorem m6_5 : cc5 5 := by decide +kernel
set_option maxRecDepth 85000 in
set_option maxHeartbeats 0 in
theorem m6_6 : cc5 6 := by decide +kernel
set_option maxRecDepth 85000 in
set_option maxHeartbeats 0 in
theorem m6_7 : cc5 7 := by decide +kernel
set_option maxRecDepth 85000 in
set_option maxHeartbeats 0 in
theorem m6_8 : cc5 8 := by decide +kernel
set_option maxRecDepth 85000 in
set_option maxHeartbeats 0 in
theorem m6_9 : cc5 9 := by decide +kernel
set_option maxRecDepth 85000 in
set_option maxHeartbeats 0 in
theorem m6_10 : cc5 10 := by decide +kernel
set_option maxRecDepth 85000 in
set_option maxHeartbeats 0 in
theorem m6_11 : cc5 11 := by decide +kernel
set_option maxRecDepth 85000 in
set_option maxHeartbeats 0 in
theorem m6_12 : cc5 12 := by decide +kernel
set_option maxRecDepth 85000 in
set_option maxHeartbeats 0 in
theorem m6_13 : cc5 13 := by decide +kernel
set_option maxRecDepth 85000 in
set_option maxHeartbeats 0 in
theorem m6_14 : cc5 14 := by decide +kernel
set_option maxRecDepth 85000 in
set_option maxHeartbeats 0 in
theorem m6_15 : cc5 15 := by decide +kernel
set_option maxRecDepth 85000 in
set_option maxHeartbeats 0 in
theorem m6_16 : cc5 16 := by decide +kernel
set_option maxRecDepth 85000 in
set_option maxHeartbeats 0 in
theorem m6_17 : cc5 17 := by decide +kernel
set_option maxRecDepth 85000 in
set_option maxHeartbeats 0 in
theorem m6_18 : cc5 18 := by decide +kernel
set_option maxRecDepth 85000 in
set_option maxHeartbeats 0 in
theorem m6_19 : cc5 19 := by decide +kernel
set_option maxRecDepth 85000 in
set_option maxHeartbeats 0 in
theorem m6_20 : cc5 20 := by decide +kernel
set_option maxRecDepth 85000 in
set_option maxHeartbeats 0 in
theorem m6_21 : cc5 21 := by decide +kernel
set_option maxRecDepth 85000 in
set_option maxHeartbeats 0 in
theorem m6_22 : cc5 22 := by decide +kernel
set_option maxRecDepth 85000 in
set_option maxHeartbeats 0 in
theorem m6_23 : cc5 23 := by decide +kernel
set_option maxRecDepth 85000 in
set_option maxHeartbeats 0 in
theorem m6_24 : cc5 24 := by decide +kernel
set_option maxRecDepth 85000 in
set_option maxHeartbeats 0 in
theorem m6_25 : cc5 25 := by decide +kernel
set_option maxRecDepth 85000 in
set_option maxHeartbeats 0 in
theorem m6_26 : cc5 26 := by decide +kernel
set_option maxRecDepth 85000 in
set_option maxHeartbeats 0 in
theorem m6_27 : cc5 27 := by decide +kernel
set_option maxRecDepth 85000 in
set_option maxHeartbeats 0 in
theorem m6_28 : cc5 28 := by decide +kernel
set_option maxRecDepth 85000 in
set_option maxHeartbeats 0 in
theorem m6_29 : cc5 29 := by decide +kernel
set_option maxRecDepth 85000 in
set_option maxHeartbeats 0 in
theorem m6_30 : cc5 30 := by decide +kernel
set_option maxRecDepth 85000 in
set_option maxHeartbeats 0 in
theorem m6_31 : cc5 31 := by decide +kernel
theorem sound6 : ∀ left i s, look dictionary level6 left i = some s → Refuted 6 left s := by
  apply groupSound dictionary level5 level6 5 sound5
  · intro left j
    cases left
    · fin_cases j
      · exact p6_0
      · exact p6_1
      · exact p6_2
      · exact p6_3
      · exact p6_4
      · exact p6_5
      · exact p6_6
      · exact p6_7
      · exact p6_8
    · fin_cases j
      · exact m6_0
      · exact m6_1
      · exact m6_2
      · exact m6_3
      · exact m6_4
      · exact m6_5
      · exact m6_6
      · exact m6_7
      · exact m6_8
      · exact m6_9
      · exact m6_10
      · exact m6_11
      · exact m6_12
      · exact m6_13
      · exact m6_14
      · exact m6_15
      · exact m6_16
      · exact m6_17
      · exact m6_18
      · exact m6_19
      · exact m6_20
      · exact m6_21
      · exact m6_22
      · exact m6_23
      · exact m6_24
      · exact m6_25
      · exact m6_26
      · exact m6_27
      · exact m6_28
      · exact m6_29
      · exact m6_30
      · exact m6_31
  · decide +kernel

abbrev cc6 (i : Nat) : Prop := checkGroup dictionary level6 level7 6 false i = true

set_option maxRecDepth 85000 in
set_option maxHeartbeats 0 in
theorem p7_0 : cc6 0 := by decide +kernel
set_option maxRecDepth 85000 in
set_option maxHeartbeats 0 in
theorem p7_1 : cc6 1 := by decide +kernel
set_option maxRecDepth 85000 in
set_option maxHeartbeats 0 in
theorem p7_2 : cc6 2 := by decide +kernel
set_option maxRecDepth 85000 in
set_option maxHeartbeats 0 in
theorem p7_3 : cc6 3 := by decide +kernel
set_option maxRecDepth 85000 in
set_option maxHeartbeats 0 in
theorem p7_4 : cc6 4 := by decide +kernel
set_option maxRecDepth 85000 in
set_option maxHeartbeats 0 in
theorem p7_5 : cc6 5 := by decide +kernel
set_option maxRecDepth 85000 in
set_option maxHeartbeats 0 in
theorem p7_6 : cc6 6 := by decide +kernel
set_option maxRecDepth 85000 in
set_option maxHeartbeats 0 in
theorem p7_7 : cc6 7 := by decide +kernel
set_option maxRecDepth 85000 in
set_option maxHeartbeats 0 in
theorem p7_8 : cc6 8 := by decide +kernel
set_option maxRecDepth 85000 in
set_option maxHeartbeats 0 in
theorem p7_9 : cc6 9 := by decide +kernel
set_option maxRecDepth 85000 in
set_option maxHeartbeats 0 in
theorem p7_10 : cc6 10 := by decide +kernel
abbrev cc7 (i : Nat) : Prop := checkGroup dictionary level6 level7 6 true i = true

set_option maxRecDepth 85000 in
set_option maxHeartbeats 0 in
theorem m7_0 : cc7 0 := by decide +kernel
set_option maxRecDepth 85000 in
set_option maxHeartbeats 0 in
theorem m7_1 : cc7 1 := by decide +kernel
set_option maxRecDepth 85000 in
set_option maxHeartbeats 0 in
theorem m7_2 : cc7 2 := by decide +kernel
set_option maxRecDepth 85000 in
set_option maxHeartbeats 0 in
theorem m7_3 : cc7 3 := by decide +kernel
set_option maxRecDepth 85000 in
set_option maxHeartbeats 0 in
theorem m7_4 : cc7 4 := by decide +kernel
set_option maxRecDepth 85000 in
set_option maxHeartbeats 0 in
theorem m7_5 : cc7 5 := by decide +kernel
set_option maxRecDepth 85000 in
set_option maxHeartbeats 0 in
theorem m7_6 : cc7 6 := by decide +kernel
set_option maxRecDepth 85000 in
set_option maxHeartbeats 0 in
theorem m7_7 : cc7 7 := by decide +kernel
set_option maxRecDepth 85000 in
set_option maxHeartbeats 0 in
theorem m7_8 : cc7 8 := by decide +kernel
set_option maxRecDepth 85000 in
set_option maxHeartbeats 0 in
theorem m7_9 : cc7 9 := by decide +kernel
set_option maxRecDepth 85000 in
set_option maxHeartbeats 0 in
theorem m7_10 : cc7 10 := by decide +kernel
set_option maxRecDepth 85000 in
set_option maxHeartbeats 0 in
theorem m7_11 : cc7 11 := by decide +kernel
set_option maxRecDepth 85000 in
set_option maxHeartbeats 0 in
theorem m7_12 : cc7 12 := by decide +kernel
set_option maxRecDepth 85000 in
set_option maxHeartbeats 0 in
theorem m7_13 : cc7 13 := by decide +kernel
set_option maxRecDepth 85000 in
set_option maxHeartbeats 0 in
theorem m7_14 : cc7 14 := by decide +kernel
set_option maxRecDepth 85000 in
set_option maxHeartbeats 0 in
theorem m7_15 : cc7 15 := by decide +kernel
set_option maxRecDepth 85000 in
set_option maxHeartbeats 0 in
theorem m7_16 : cc7 16 := by decide +kernel
set_option maxRecDepth 85000 in
set_option maxHeartbeats 0 in
theorem m7_17 : cc7 17 := by decide +kernel
set_option maxRecDepth 85000 in
set_option maxHeartbeats 0 in
theorem m7_18 : cc7 18 := by decide +kernel
set_option maxRecDepth 85000 in
set_option maxHeartbeats 0 in
theorem m7_19 : cc7 19 := by decide +kernel
set_option maxRecDepth 85000 in
set_option maxHeartbeats 0 in
theorem m7_20 : cc7 20 := by decide +kernel
set_option maxRecDepth 85000 in
set_option maxHeartbeats 0 in
theorem m7_21 : cc7 21 := by decide +kernel
set_option maxRecDepth 85000 in
set_option maxHeartbeats 0 in
theorem m7_22 : cc7 22 := by decide +kernel
set_option maxRecDepth 85000 in
set_option maxHeartbeats 0 in
theorem m7_23 : cc7 23 := by decide +kernel
set_option maxRecDepth 85000 in
set_option maxHeartbeats 0 in
theorem m7_24 : cc7 24 := by decide +kernel
set_option maxRecDepth 85000 in
set_option maxHeartbeats 0 in
theorem m7_25 : cc7 25 := by decide +kernel
set_option maxRecDepth 85000 in
set_option maxHeartbeats 0 in
theorem m7_26 : cc7 26 := by decide +kernel
set_option maxRecDepth 85000 in
set_option maxHeartbeats 0 in
theorem m7_27 : cc7 27 := by decide +kernel
set_option maxRecDepth 85000 in
set_option maxHeartbeats 0 in
theorem m7_28 : cc7 28 := by decide +kernel
set_option maxRecDepth 85000 in
set_option maxHeartbeats 0 in
theorem m7_29 : cc7 29 := by decide +kernel
set_option maxRecDepth 85000 in
set_option maxHeartbeats 0 in
theorem m7_30 : cc7 30 := by decide +kernel
set_option maxRecDepth 85000 in
set_option maxHeartbeats 0 in
theorem m7_31 : cc7 31 := by decide +kernel
set_option maxRecDepth 85000 in
set_option maxHeartbeats 0 in
theorem m7_32 : cc7 32 := by decide +kernel
set_option maxRecDepth 85000 in
set_option maxHeartbeats 0 in
theorem m7_33 : cc7 33 := by decide +kernel
set_option maxRecDepth 85000 in
set_option maxHeartbeats 0 in
theorem m7_34 : cc7 34 := by decide +kernel
set_option maxRecDepth 85000 in
set_option maxHeartbeats 0 in
theorem m7_35 : cc7 35 := by decide +kernel
set_option maxRecDepth 85000 in
set_option maxHeartbeats 0 in
theorem m7_36 : cc7 36 := by decide +kernel
set_option maxRecDepth 85000 in
set_option maxHeartbeats 0 in
theorem m7_37 : cc7 37 := by decide +kernel
set_option maxRecDepth 85000 in
set_option maxHeartbeats 0 in
theorem m7_38 : cc7 38 := by decide +kernel
set_option maxRecDepth 85000 in
set_option maxHeartbeats 0 in
theorem m7_39 : cc7 39 := by decide +kernel
set_option maxRecDepth 85000 in
set_option maxHeartbeats 0 in
theorem m7_40 : cc7 40 := by decide +kernel
set_option maxRecDepth 85000 in
set_option maxHeartbeats 0 in
theorem m7_41 : cc7 41 := by decide +kernel
set_option maxRecDepth 85000 in
set_option maxHeartbeats 0 in
theorem m7_42 : cc7 42 := by decide +kernel
set_option maxRecDepth 85000 in
set_option maxHeartbeats 0 in
theorem m7_43 : cc7 43 := by decide +kernel
set_option maxRecDepth 85000 in
set_option maxHeartbeats 0 in
theorem m7_44 : cc7 44 := by decide +kernel
set_option maxRecDepth 85000 in
set_option maxHeartbeats 0 in
theorem m7_45 : cc7 45 := by decide +kernel
set_option maxRecDepth 85000 in
set_option maxHeartbeats 0 in
theorem m7_46 : cc7 46 := by decide +kernel
set_option maxRecDepth 85000 in
set_option maxHeartbeats 0 in
theorem m7_47 : cc7 47 := by decide +kernel
set_option maxRecDepth 85000 in
set_option maxHeartbeats 0 in
theorem m7_48 : cc7 48 := by decide +kernel
set_option maxRecDepth 85000 in
set_option maxHeartbeats 0 in
theorem m7_49 : cc7 49 := by decide +kernel
set_option maxRecDepth 85000 in
set_option maxHeartbeats 0 in
theorem m7_50 : cc7 50 := by decide +kernel
set_option maxRecDepth 85000 in
set_option maxHeartbeats 0 in
theorem m7_51 : cc7 51 := by decide +kernel
set_option maxRecDepth 85000 in
set_option maxHeartbeats 0 in
theorem m7_52 : cc7 52 := by decide +kernel
set_option maxRecDepth 85000 in
set_option maxHeartbeats 0 in
theorem m7_53 : cc7 53 := by decide +kernel
set_option maxRecDepth 85000 in
set_option maxHeartbeats 0 in
theorem m7_54 : cc7 54 := by decide +kernel
set_option maxRecDepth 85000 in
set_option maxHeartbeats 0 in
theorem m7_55 : cc7 55 := by decide +kernel
set_option maxRecDepth 85000 in
set_option maxHeartbeats 0 in
theorem m7_56 : cc7 56 := by decide +kernel
set_option maxRecDepth 85000 in
set_option maxHeartbeats 0 in
theorem m7_57 : cc7 57 := by decide +kernel
set_option maxRecDepth 85000 in
set_option maxHeartbeats 0 in
theorem m7_58 : cc7 58 := by decide +kernel
set_option maxRecDepth 85000 in
set_option maxHeartbeats 0 in
theorem m7_59 : cc7 59 := by decide +kernel
set_option maxRecDepth 85000 in
set_option maxHeartbeats 0 in
theorem m7_60 : cc7 60 := by decide +kernel
set_option maxRecDepth 85000 in
set_option maxHeartbeats 0 in
theorem m7_61 : cc7 61 := by decide +kernel
set_option maxRecDepth 85000 in
set_option maxHeartbeats 0 in
theorem m7_62 : cc7 62 := by decide +kernel
set_option maxRecDepth 85000 in
set_option maxHeartbeats 0 in
theorem m7_63 : cc7 63 := by decide +kernel
set_option maxRecDepth 85000 in
set_option maxHeartbeats 0 in
theorem m7_64 : cc7 64 := by decide +kernel
set_option maxRecDepth 85000 in
set_option maxHeartbeats 0 in
theorem m7_65 : cc7 65 := by decide +kernel
set_option maxRecDepth 85000 in
set_option maxHeartbeats 0 in
theorem m7_66 : cc7 66 := by decide +kernel
set_option maxRecDepth 85000 in
set_option maxHeartbeats 0 in
theorem m7_67 : cc7 67 := by decide +kernel
set_option maxRecDepth 85000 in
set_option maxHeartbeats 0 in
theorem m7_68 : cc7 68 := by decide +kernel
set_option maxRecDepth 85000 in
set_option maxHeartbeats 0 in
theorem m7_69 : cc7 69 := by decide +kernel
set_option maxRecDepth 85000 in
set_option maxHeartbeats 0 in
theorem m7_70 : cc7 70 := by decide +kernel
set_option maxRecDepth 85000 in
set_option maxHeartbeats 0 in
theorem m7_71 : cc7 71 := by decide +kernel
set_option maxRecDepth 85000 in
set_option maxHeartbeats 0 in
theorem m7_72 : cc7 72 := by decide +kernel
set_option maxRecDepth 85000 in
set_option maxHeartbeats 0 in
theorem m7_73 : cc7 73 := by decide +kernel
set_option maxRecDepth 85000 in
set_option maxHeartbeats 0 in
theorem m7_74 : cc7 74 := by decide +kernel
set_option maxRecDepth 85000 in
set_option maxHeartbeats 0 in
theorem m7_75 : cc7 75 := by decide +kernel
set_option maxRecDepth 85000 in
set_option maxHeartbeats 0 in
theorem m7_76 : cc7 76 := by decide +kernel
set_option maxRecDepth 85000 in
set_option maxHeartbeats 0 in
theorem m7_77 : cc7 77 := by decide +kernel
set_option maxRecDepth 85000 in
set_option maxHeartbeats 0 in
theorem m7_78 : cc7 78 := by decide +kernel
set_option maxRecDepth 85000 in
set_option maxHeartbeats 0 in
theorem m7_79 : cc7 79 := by decide +kernel
set_option maxRecDepth 85000 in
set_option maxHeartbeats 0 in
theorem m7_80 : cc7 80 := by decide +kernel
set_option maxRecDepth 85000 in
set_option maxHeartbeats 0 in
theorem m7_81 : cc7 81 := by decide +kernel
set_option maxRecDepth 85000 in
set_option maxHeartbeats 0 in
theorem m7_82 : cc7 82 := by decide +kernel
set_option maxRecDepth 85000 in
set_option maxHeartbeats 0 in
theorem m7_83 : cc7 83 := by decide +kernel
set_option maxRecDepth 85000 in
set_option maxHeartbeats 0 in
theorem m7_84 : cc7 84 := by decide +kernel
set_option maxRecDepth 85000 in
set_option maxHeartbeats 0 in
theorem m7_85 : cc7 85 := by decide +kernel
set_option maxRecDepth 85000 in
set_option maxHeartbeats 0 in
theorem m7_86 : cc7 86 := by decide +kernel
set_option maxRecDepth 85000 in
set_option maxHeartbeats 0 in
theorem m7_87 : cc7 87 := by decide +kernel
set_option maxRecDepth 85000 in
set_option maxHeartbeats 0 in
theorem m7_88 : cc7 88 := by decide +kernel
set_option maxRecDepth 85000 in
set_option maxHeartbeats 0 in
theorem m7_89 : cc7 89 := by decide +kernel
set_option maxRecDepth 85000 in
set_option maxHeartbeats 0 in
theorem m7_90 : cc7 90 := by decide +kernel
set_option maxRecDepth 85000 in
set_option maxHeartbeats 0 in
theorem m7_91 : cc7 91 := by decide +kernel
set_option maxRecDepth 85000 in
set_option maxHeartbeats 0 in
theorem m7_92 : cc7 92 := by decide +kernel
set_option maxRecDepth 85000 in
set_option maxHeartbeats 0 in
theorem m7_93 : cc7 93 := by decide +kernel
set_option maxRecDepth 85000 in
set_option maxHeartbeats 0 in
theorem m7_94 : cc7 94 := by decide +kernel
set_option maxRecDepth 85000 in
set_option maxHeartbeats 0 in
theorem m7_95 : cc7 95 := by decide +kernel
set_option maxRecDepth 85000 in
set_option maxHeartbeats 0 in
theorem m7_96 : cc7 96 := by decide +kernel
set_option maxRecDepth 85000 in
set_option maxHeartbeats 0 in
theorem m7_97 : cc7 97 := by decide +kernel
set_option maxRecDepth 85000 in
set_option maxHeartbeats 0 in
theorem m7_98 : cc7 98 := by decide +kernel
set_option maxRecDepth 85000 in
set_option maxHeartbeats 0 in
theorem m7_99 : cc7 99 := by decide +kernel
set_option maxRecDepth 85000 in
set_option maxHeartbeats 0 in
theorem m7_100 : cc7 100 := by decide +kernel
set_option maxRecDepth 85000 in
set_option maxHeartbeats 0 in
theorem m7_101 : cc7 101 := by decide +kernel
set_option maxRecDepth 85000 in
set_option maxHeartbeats 0 in
theorem m7_102 : cc7 102 := by decide +kernel
set_option maxRecDepth 85000 in
set_option maxHeartbeats 0 in
theorem m7_103 : cc7 103 := by decide +kernel
set_option maxRecDepth 85000 in
set_option maxHeartbeats 0 in
theorem m7_104 : cc7 104 := by decide +kernel
set_option maxRecDepth 85000 in
set_option maxHeartbeats 0 in
theorem m7_105 : cc7 105 := by decide +kernel
set_option maxRecDepth 85000 in
set_option maxHeartbeats 0 in
theorem m7_106 : cc7 106 := by decide +kernel
set_option maxRecDepth 85000 in
set_option maxHeartbeats 0 in
theorem m7_107 : cc7 107 := by decide +kernel
set_option maxRecDepth 85000 in
set_option maxHeartbeats 0 in
theorem m7_108 : cc7 108 := by decide +kernel
set_option maxRecDepth 85000 in
set_option maxHeartbeats 0 in
theorem m7_109 : cc7 109 := by decide +kernel
set_option maxRecDepth 85000 in
set_option maxHeartbeats 0 in
theorem m7_110 : cc7 110 := by decide +kernel
set_option maxRecDepth 85000 in
set_option maxHeartbeats 0 in
theorem m7_111 : cc7 111 := by decide +kernel
set_option maxRecDepth 85000 in
set_option maxHeartbeats 0 in
theorem m7_112 : cc7 112 := by decide +kernel
set_option maxRecDepth 85000 in
set_option maxHeartbeats 0 in
theorem m7_113 : cc7 113 := by decide +kernel
set_option maxRecDepth 85000 in
set_option maxHeartbeats 0 in
theorem m7_114 : cc7 114 := by decide +kernel
set_option maxRecDepth 85000 in
set_option maxHeartbeats 0 in
theorem m7_115 : cc7 115 := by decide +kernel
set_option maxRecDepth 85000 in
set_option maxHeartbeats 0 in
theorem m7_116 : cc7 116 := by decide +kernel
theorem sound7 : ∀ left i s, look dictionary level7 left i = some s → Refuted 7 left s := by
  apply groupSound dictionary level6 level7 6 sound6
  · intro left j
    cases left
    · fin_cases j
      · exact p7_0
      · exact p7_1
      · exact p7_2
      · exact p7_3
      · exact p7_4
      · exact p7_5
      · exact p7_6
      · exact p7_7
      · exact p7_8
      · exact p7_9
      · exact p7_10
    · fin_cases j
      · exact m7_0
      · exact m7_1
      · exact m7_2
      · exact m7_3
      · exact m7_4
      · exact m7_5
      · exact m7_6
      · exact m7_7
      · exact m7_8
      · exact m7_9
      · exact m7_10
      · exact m7_11
      · exact m7_12
      · exact m7_13
      · exact m7_14
      · exact m7_15
      · exact m7_16
      · exact m7_17
      · exact m7_18
      · exact m7_19
      · exact m7_20
      · exact m7_21
      · exact m7_22
      · exact m7_23
      · exact m7_24
      · exact m7_25
      · exact m7_26
      · exact m7_27
      · exact m7_28
      · exact m7_29
      · exact m7_30
      · exact m7_31
      · exact m7_32
      · exact m7_33
      · exact m7_34
      · exact m7_35
      · exact m7_36
      · exact m7_37
      · exact m7_38
      · exact m7_39
      · exact m7_40
      · exact m7_41
      · exact m7_42
      · exact m7_43
      · exact m7_44
      · exact m7_45
      · exact m7_46
      · exact m7_47
      · exact m7_48
      · exact m7_49
      · exact m7_50
      · exact m7_51
      · exact m7_52
      · exact m7_53
      · exact m7_54
      · exact m7_55
      · exact m7_56
      · exact m7_57
      · exact m7_58
      · exact m7_59
      · exact m7_60
      · exact m7_61
      · exact m7_62
      · exact m7_63
      · exact m7_64
      · exact m7_65
      · exact m7_66
      · exact m7_67
      · exact m7_68
      · exact m7_69
      · exact m7_70
      · exact m7_71
      · exact m7_72
      · exact m7_73
      · exact m7_74
      · exact m7_75
      · exact m7_76
      · exact m7_77
      · exact m7_78
      · exact m7_79
      · exact m7_80
      · exact m7_81
      · exact m7_82
      · exact m7_83
      · exact m7_84
      · exact m7_85
      · exact m7_86
      · exact m7_87
      · exact m7_88
      · exact m7_89
      · exact m7_90
      · exact m7_91
      · exact m7_92
      · exact m7_93
      · exact m7_94
      · exact m7_95
      · exact m7_96
      · exact m7_97
      · exact m7_98
      · exact m7_99
      · exact m7_100
      · exact m7_101
      · exact m7_102
      · exact m7_103
      · exact m7_104
      · exact m7_105
      · exact m7_106
      · exact m7_107
      · exact m7_108
      · exact m7_109
      · exact m7_110
      · exact m7_111
      · exact m7_112
      · exact m7_113
      · exact m7_114
      · exact m7_115
      · exact m7_116
  · decide +kernel

abbrev cc8 (i : Nat) : Prop := checkGroup dictionary level7 level8 7 false i = true

set_option maxRecDepth 85000 in
set_option maxHeartbeats 0 in
theorem p8_0 : cc8 0 := by decide +kernel
set_option maxRecDepth 85000 in
set_option maxHeartbeats 0 in
theorem p8_1 : cc8 1 := by decide +kernel
set_option maxRecDepth 85000 in
set_option maxHeartbeats 0 in
theorem p8_2 : cc8 2 := by decide +kernel
set_option maxRecDepth 85000 in
set_option maxHeartbeats 0 in
theorem p8_3 : cc8 3 := by decide +kernel
set_option maxRecDepth 85000 in
set_option maxHeartbeats 0 in
theorem p8_4 : cc8 4 := by decide +kernel
set_option maxRecDepth 85000 in
set_option maxHeartbeats 0 in
theorem p8_5 : cc8 5 := by decide +kernel
set_option maxRecDepth 85000 in
set_option maxHeartbeats 0 in
theorem p8_6 : cc8 6 := by decide +kernel
abbrev cc9 (i : Nat) : Prop := checkGroup dictionary level7 level8 7 true i = true

set_option maxRecDepth 85000 in
set_option maxHeartbeats 0 in
theorem m8_0 : cc9 0 := by decide +kernel
set_option maxRecDepth 85000 in
set_option maxHeartbeats 0 in
theorem m8_1 : cc9 1 := by decide +kernel
set_option maxRecDepth 85000 in
set_option maxHeartbeats 0 in
theorem m8_2 : cc9 2 := by decide +kernel
set_option maxRecDepth 85000 in
set_option maxHeartbeats 0 in
theorem m8_3 : cc9 3 := by decide +kernel
set_option maxRecDepth 85000 in
set_option maxHeartbeats 0 in
theorem m8_4 : cc9 4 := by decide +kernel
set_option maxRecDepth 85000 in
set_option maxHeartbeats 0 in
theorem m8_5 : cc9 5 := by decide +kernel
set_option maxRecDepth 85000 in
set_option maxHeartbeats 0 in
theorem m8_6 : cc9 6 := by decide +kernel
set_option maxRecDepth 85000 in
set_option maxHeartbeats 0 in
theorem m8_7 : cc9 7 := by decide +kernel
set_option maxRecDepth 85000 in
set_option maxHeartbeats 0 in
theorem m8_8 : cc9 8 := by decide +kernel
set_option maxRecDepth 85000 in
set_option maxHeartbeats 0 in
theorem m8_9 : cc9 9 := by decide +kernel
set_option maxRecDepth 85000 in
set_option maxHeartbeats 0 in
theorem m8_10 : cc9 10 := by decide +kernel
set_option maxRecDepth 85000 in
set_option maxHeartbeats 0 in
theorem m8_11 : cc9 11 := by decide +kernel
set_option maxRecDepth 85000 in
set_option maxHeartbeats 0 in
theorem m8_12 : cc9 12 := by decide +kernel
set_option maxRecDepth 85000 in
set_option maxHeartbeats 0 in
theorem m8_13 : cc9 13 := by decide +kernel
set_option maxRecDepth 85000 in
set_option maxHeartbeats 0 in
theorem m8_14 : cc9 14 := by decide +kernel
set_option maxRecDepth 85000 in
set_option maxHeartbeats 0 in
theorem m8_15 : cc9 15 := by decide +kernel
set_option maxRecDepth 85000 in
set_option maxHeartbeats 0 in
theorem m8_16 : cc9 16 := by decide +kernel
set_option maxRecDepth 85000 in
set_option maxHeartbeats 0 in
theorem m8_17 : cc9 17 := by decide +kernel
set_option maxRecDepth 85000 in
set_option maxHeartbeats 0 in
theorem m8_18 : cc9 18 := by decide +kernel
set_option maxRecDepth 85000 in
set_option maxHeartbeats 0 in
theorem m8_19 : cc9 19 := by decide +kernel
set_option maxRecDepth 85000 in
set_option maxHeartbeats 0 in
theorem m8_20 : cc9 20 := by decide +kernel
set_option maxRecDepth 85000 in
set_option maxHeartbeats 0 in
theorem m8_21 : cc9 21 := by decide +kernel
set_option maxRecDepth 85000 in
set_option maxHeartbeats 0 in
theorem m8_22 : cc9 22 := by decide +kernel
set_option maxRecDepth 85000 in
set_option maxHeartbeats 0 in
theorem m8_23 : cc9 23 := by decide +kernel
set_option maxRecDepth 85000 in
set_option maxHeartbeats 0 in
theorem m8_24 : cc9 24 := by decide +kernel
set_option maxRecDepth 85000 in
set_option maxHeartbeats 0 in
theorem m8_25 : cc9 25 := by decide +kernel
set_option maxRecDepth 85000 in
set_option maxHeartbeats 0 in
theorem m8_26 : cc9 26 := by decide +kernel
set_option maxRecDepth 85000 in
set_option maxHeartbeats 0 in
theorem m8_27 : cc9 27 := by decide +kernel
set_option maxRecDepth 85000 in
set_option maxHeartbeats 0 in
theorem m8_28 : cc9 28 := by decide +kernel
set_option maxRecDepth 85000 in
set_option maxHeartbeats 0 in
theorem m8_29 : cc9 29 := by decide +kernel
set_option maxRecDepth 85000 in
set_option maxHeartbeats 0 in
theorem m8_30 : cc9 30 := by decide +kernel
set_option maxRecDepth 85000 in
set_option maxHeartbeats 0 in
theorem m8_31 : cc9 31 := by decide +kernel
set_option maxRecDepth 85000 in
set_option maxHeartbeats 0 in
theorem m8_32 : cc9 32 := by decide +kernel
set_option maxRecDepth 85000 in
set_option maxHeartbeats 0 in
theorem m8_33 : cc9 33 := by decide +kernel
set_option maxRecDepth 85000 in
set_option maxHeartbeats 0 in
theorem m8_34 : cc9 34 := by decide +kernel
set_option maxRecDepth 85000 in
set_option maxHeartbeats 0 in
theorem m8_35 : cc9 35 := by decide +kernel
set_option maxRecDepth 85000 in
set_option maxHeartbeats 0 in
theorem m8_36 : cc9 36 := by decide +kernel
set_option maxRecDepth 85000 in
set_option maxHeartbeats 0 in
theorem m8_37 : cc9 37 := by decide +kernel
set_option maxRecDepth 85000 in
set_option maxHeartbeats 0 in
theorem m8_38 : cc9 38 := by decide +kernel
set_option maxRecDepth 85000 in
set_option maxHeartbeats 0 in
theorem m8_39 : cc9 39 := by decide +kernel
set_option maxRecDepth 85000 in
set_option maxHeartbeats 0 in
theorem m8_40 : cc9 40 := by decide +kernel
set_option maxRecDepth 85000 in
set_option maxHeartbeats 0 in
theorem m8_41 : cc9 41 := by decide +kernel
set_option maxRecDepth 85000 in
set_option maxHeartbeats 0 in
theorem m8_42 : cc9 42 := by decide +kernel
set_option maxRecDepth 85000 in
set_option maxHeartbeats 0 in
theorem m8_43 : cc9 43 := by decide +kernel
set_option maxRecDepth 85000 in
set_option maxHeartbeats 0 in
theorem m8_44 : cc9 44 := by decide +kernel
set_option maxRecDepth 85000 in
set_option maxHeartbeats 0 in
theorem m8_45 : cc9 45 := by decide +kernel
set_option maxRecDepth 85000 in
set_option maxHeartbeats 0 in
theorem m8_46 : cc9 46 := by decide +kernel
set_option maxRecDepth 85000 in
set_option maxHeartbeats 0 in
theorem m8_47 : cc9 47 := by decide +kernel
set_option maxRecDepth 85000 in
set_option maxHeartbeats 0 in
theorem m8_48 : cc9 48 := by decide +kernel
set_option maxRecDepth 85000 in
set_option maxHeartbeats 0 in
theorem m8_49 : cc9 49 := by decide +kernel
set_option maxRecDepth 85000 in
set_option maxHeartbeats 0 in
theorem m8_50 : cc9 50 := by decide +kernel
set_option maxRecDepth 85000 in
set_option maxHeartbeats 0 in
theorem m8_51 : cc9 51 := by decide +kernel
set_option maxRecDepth 85000 in
set_option maxHeartbeats 0 in
theorem m8_52 : cc9 52 := by decide +kernel
set_option maxRecDepth 85000 in
set_option maxHeartbeats 0 in
theorem m8_53 : cc9 53 := by decide +kernel
set_option maxRecDepth 85000 in
set_option maxHeartbeats 0 in
theorem m8_54 : cc9 54 := by decide +kernel
set_option maxRecDepth 85000 in
set_option maxHeartbeats 0 in
theorem m8_55 : cc9 55 := by decide +kernel
set_option maxRecDepth 85000 in
set_option maxHeartbeats 0 in
theorem m8_56 : cc9 56 := by decide +kernel
set_option maxRecDepth 85000 in
set_option maxHeartbeats 0 in
theorem m8_57 : cc9 57 := by decide +kernel
set_option maxRecDepth 85000 in
set_option maxHeartbeats 0 in
theorem m8_58 : cc9 58 := by decide +kernel
set_option maxRecDepth 85000 in
set_option maxHeartbeats 0 in
theorem m8_59 : cc9 59 := by decide +kernel
set_option maxRecDepth 85000 in
set_option maxHeartbeats 0 in
theorem m8_60 : cc9 60 := by decide +kernel
set_option maxRecDepth 85000 in
set_option maxHeartbeats 0 in
theorem m8_61 : cc9 61 := by decide +kernel
set_option maxRecDepth 85000 in
set_option maxHeartbeats 0 in
theorem m8_62 : cc9 62 := by decide +kernel
set_option maxRecDepth 85000 in
set_option maxHeartbeats 0 in
theorem m8_63 : cc9 63 := by decide +kernel
set_option maxRecDepth 85000 in
set_option maxHeartbeats 0 in
theorem m8_64 : cc9 64 := by decide +kernel
set_option maxRecDepth 85000 in
set_option maxHeartbeats 0 in
theorem m8_65 : cc9 65 := by decide +kernel
set_option maxRecDepth 85000 in
set_option maxHeartbeats 0 in
theorem m8_66 : cc9 66 := by decide +kernel
set_option maxRecDepth 85000 in
set_option maxHeartbeats 0 in
theorem m8_67 : cc9 67 := by decide +kernel
set_option maxRecDepth 85000 in
set_option maxHeartbeats 0 in
theorem m8_68 : cc9 68 := by decide +kernel
set_option maxRecDepth 85000 in
set_option maxHeartbeats 0 in
theorem m8_69 : cc9 69 := by decide +kernel
set_option maxRecDepth 85000 in
set_option maxHeartbeats 0 in
theorem m8_70 : cc9 70 := by decide +kernel
set_option maxRecDepth 85000 in
set_option maxHeartbeats 0 in
theorem m8_71 : cc9 71 := by decide +kernel
set_option maxRecDepth 85000 in
set_option maxHeartbeats 0 in
theorem m8_72 : cc9 72 := by decide +kernel
set_option maxRecDepth 85000 in
set_option maxHeartbeats 0 in
theorem m8_73 : cc9 73 := by decide +kernel
set_option maxRecDepth 85000 in
set_option maxHeartbeats 0 in
theorem m8_74 : cc9 74 := by decide +kernel
set_option maxRecDepth 85000 in
set_option maxHeartbeats 0 in
theorem m8_75 : cc9 75 := by decide +kernel
set_option maxRecDepth 85000 in
set_option maxHeartbeats 0 in
theorem m8_76 : cc9 76 := by decide +kernel
set_option maxRecDepth 85000 in
set_option maxHeartbeats 0 in
theorem m8_77 : cc9 77 := by decide +kernel
set_option maxRecDepth 85000 in
set_option maxHeartbeats 0 in
theorem m8_78 : cc9 78 := by decide +kernel
set_option maxRecDepth 85000 in
set_option maxHeartbeats 0 in
theorem m8_79 : cc9 79 := by decide +kernel
set_option maxRecDepth 85000 in
set_option maxHeartbeats 0 in
theorem m8_80 : cc9 80 := by decide +kernel
set_option maxRecDepth 85000 in
set_option maxHeartbeats 0 in
theorem m8_81 : cc9 81 := by decide +kernel
set_option maxRecDepth 85000 in
set_option maxHeartbeats 0 in
theorem m8_82 : cc9 82 := by decide +kernel
set_option maxRecDepth 85000 in
set_option maxHeartbeats 0 in
theorem m8_83 : cc9 83 := by decide +kernel
set_option maxRecDepth 85000 in
set_option maxHeartbeats 0 in
theorem m8_84 : cc9 84 := by decide +kernel
set_option maxRecDepth 85000 in
set_option maxHeartbeats 0 in
theorem m8_85 : cc9 85 := by decide +kernel
set_option maxRecDepth 85000 in
set_option maxHeartbeats 0 in
theorem m8_86 : cc9 86 := by decide +kernel
set_option maxRecDepth 85000 in
set_option maxHeartbeats 0 in
theorem m8_87 : cc9 87 := by decide +kernel
set_option maxRecDepth 85000 in
set_option maxHeartbeats 0 in
theorem m8_88 : cc9 88 := by decide +kernel
set_option maxRecDepth 85000 in
set_option maxHeartbeats 0 in
theorem m8_89 : cc9 89 := by decide +kernel
set_option maxRecDepth 85000 in
set_option maxHeartbeats 0 in
theorem m8_90 : cc9 90 := by decide +kernel
set_option maxRecDepth 85000 in
set_option maxHeartbeats 0 in
theorem m8_91 : cc9 91 := by decide +kernel
set_option maxRecDepth 85000 in
set_option maxHeartbeats 0 in
theorem m8_92 : cc9 92 := by decide +kernel
set_option maxRecDepth 85000 in
set_option maxHeartbeats 0 in
theorem m8_93 : cc9 93 := by decide +kernel
set_option maxRecDepth 85000 in
set_option maxHeartbeats 0 in
theorem m8_94 : cc9 94 := by decide +kernel
set_option maxRecDepth 85000 in
set_option maxHeartbeats 0 in
theorem m8_95 : cc9 95 := by decide +kernel
set_option maxRecDepth 85000 in
set_option maxHeartbeats 0 in
theorem m8_96 : cc9 96 := by decide +kernel
set_option maxRecDepth 85000 in
set_option maxHeartbeats 0 in
theorem m8_97 : cc9 97 := by decide +kernel
set_option maxRecDepth 85000 in
set_option maxHeartbeats 0 in
theorem m8_98 : cc9 98 := by decide +kernel
set_option maxRecDepth 85000 in
set_option maxHeartbeats 0 in
theorem m8_99 : cc9 99 := by decide +kernel
set_option maxRecDepth 85000 in
set_option maxHeartbeats 0 in
theorem m8_100 : cc9 100 := by decide +kernel
set_option maxRecDepth 85000 in
set_option maxHeartbeats 0 in
theorem m8_101 : cc9 101 := by decide +kernel
set_option maxRecDepth 85000 in
set_option maxHeartbeats 0 in
theorem m8_102 : cc9 102 := by decide +kernel
set_option maxRecDepth 85000 in
set_option maxHeartbeats 0 in
theorem m8_103 : cc9 103 := by decide +kernel
set_option maxRecDepth 85000 in
set_option maxHeartbeats 0 in
theorem m8_104 : cc9 104 := by decide +kernel
set_option maxRecDepth 85000 in
set_option maxHeartbeats 0 in
theorem m8_105 : cc9 105 := by decide +kernel
set_option maxRecDepth 85000 in
set_option maxHeartbeats 0 in
theorem m8_106 : cc9 106 := by decide +kernel
set_option maxRecDepth 85000 in
set_option maxHeartbeats 0 in
theorem m8_107 : cc9 107 := by decide +kernel
set_option maxRecDepth 85000 in
set_option maxHeartbeats 0 in
theorem m8_108 : cc9 108 := by decide +kernel
set_option maxRecDepth 85000 in
set_option maxHeartbeats 0 in
theorem m8_109 : cc9 109 := by decide +kernel
set_option maxRecDepth 85000 in
set_option maxHeartbeats 0 in
theorem m8_110 : cc9 110 := by decide +kernel
set_option maxRecDepth 85000 in
set_option maxHeartbeats 0 in
theorem m8_111 : cc9 111 := by decide +kernel
set_option maxRecDepth 85000 in
set_option maxHeartbeats 0 in
theorem m8_112 : cc9 112 := by decide +kernel
set_option maxRecDepth 85000 in
set_option maxHeartbeats 0 in
theorem m8_113 : cc9 113 := by decide +kernel
set_option maxRecDepth 85000 in
set_option maxHeartbeats 0 in
theorem m8_114 : cc9 114 := by decide +kernel
set_option maxRecDepth 85000 in
set_option maxHeartbeats 0 in
theorem m8_115 : cc9 115 := by decide +kernel
theorem sound8 : ∀ left i s, look dictionary level8 left i = some s → Refuted 8 left s := by
  apply groupSound dictionary level7 level8 7 sound7
  · intro left j
    cases left
    · fin_cases j
      · exact p8_0
      · exact p8_1
      · exact p8_2
      · exact p8_3
      · exact p8_4
      · exact p8_5
      · exact p8_6
    · fin_cases j
      · exact m8_0
      · exact m8_1
      · exact m8_2
      · exact m8_3
      · exact m8_4
      · exact m8_5
      · exact m8_6
      · exact m8_7
      · exact m8_8
      · exact m8_9
      · exact m8_10
      · exact m8_11
      · exact m8_12
      · exact m8_13
      · exact m8_14
      · exact m8_15
      · exact m8_16
      · exact m8_17
      · exact m8_18
      · exact m8_19
      · exact m8_20
      · exact m8_21
      · exact m8_22
      · exact m8_23
      · exact m8_24
      · exact m8_25
      · exact m8_26
      · exact m8_27
      · exact m8_28
      · exact m8_29
      · exact m8_30
      · exact m8_31
      · exact m8_32
      · exact m8_33
      · exact m8_34
      · exact m8_35
      · exact m8_36
      · exact m8_37
      · exact m8_38
      · exact m8_39
      · exact m8_40
      · exact m8_41
      · exact m8_42
      · exact m8_43
      · exact m8_44
      · exact m8_45
      · exact m8_46
      · exact m8_47
      · exact m8_48
      · exact m8_49
      · exact m8_50
      · exact m8_51
      · exact m8_52
      · exact m8_53
      · exact m8_54
      · exact m8_55
      · exact m8_56
      · exact m8_57
      · exact m8_58
      · exact m8_59
      · exact m8_60
      · exact m8_61
      · exact m8_62
      · exact m8_63
      · exact m8_64
      · exact m8_65
      · exact m8_66
      · exact m8_67
      · exact m8_68
      · exact m8_69
      · exact m8_70
      · exact m8_71
      · exact m8_72
      · exact m8_73
      · exact m8_74
      · exact m8_75
      · exact m8_76
      · exact m8_77
      · exact m8_78
      · exact m8_79
      · exact m8_80
      · exact m8_81
      · exact m8_82
      · exact m8_83
      · exact m8_84
      · exact m8_85
      · exact m8_86
      · exact m8_87
      · exact m8_88
      · exact m8_89
      · exact m8_90
      · exact m8_91
      · exact m8_92
      · exact m8_93
      · exact m8_94
      · exact m8_95
      · exact m8_96
      · exact m8_97
      · exact m8_98
      · exact m8_99
      · exact m8_100
      · exact m8_101
      · exact m8_102
      · exact m8_103
      · exact m8_104
      · exact m8_105
      · exact m8_106
      · exact m8_107
      · exact m8_108
      · exact m8_109
      · exact m8_110
      · exact m8_111
      · exact m8_112
      · exact m8_113
      · exact m8_114
      · exact m8_115
  · decide +kernel

abbrev cc10 (i : Nat) : Prop := checkGroup dictionary level8 level9 8 false i = true

set_option maxRecDepth 85000 in
set_option maxHeartbeats 0 in
theorem p9_0 : cc10 0 := by decide +kernel
set_option maxRecDepth 85000 in
set_option maxHeartbeats 0 in
theorem p9_1 : cc10 1 := by decide +kernel
abbrev cc11 (i : Nat) : Prop := checkGroup dictionary level8 level9 8 true i = true

set_option maxRecDepth 85000 in
set_option maxHeartbeats 0 in
theorem m9_0 : cc11 0 := by decide +kernel
set_option maxRecDepth 85000 in
set_option maxHeartbeats 0 in
theorem m9_1 : cc11 1 := by decide +kernel
set_option maxRecDepth 85000 in
set_option maxHeartbeats 0 in
theorem m9_2 : cc11 2 := by decide +kernel
set_option maxRecDepth 85000 in
set_option maxHeartbeats 0 in
theorem m9_3 : cc11 3 := by decide +kernel
set_option maxRecDepth 85000 in
set_option maxHeartbeats 0 in
theorem m9_4 : cc11 4 := by decide +kernel
set_option maxRecDepth 85000 in
set_option maxHeartbeats 0 in
theorem m9_5 : cc11 5 := by decide +kernel
set_option maxRecDepth 85000 in
set_option maxHeartbeats 0 in
theorem m9_6 : cc11 6 := by decide +kernel
set_option maxRecDepth 85000 in
set_option maxHeartbeats 0 in
theorem m9_7 : cc11 7 := by decide +kernel
set_option maxRecDepth 85000 in
set_option maxHeartbeats 0 in
theorem m9_8 : cc11 8 := by decide +kernel
set_option maxRecDepth 85000 in
set_option maxHeartbeats 0 in
theorem m9_9 : cc11 9 := by decide +kernel
set_option maxRecDepth 85000 in
set_option maxHeartbeats 0 in
theorem m9_10 : cc11 10 := by decide +kernel
set_option maxRecDepth 85000 in
set_option maxHeartbeats 0 in
theorem m9_11 : cc11 11 := by decide +kernel
set_option maxRecDepth 85000 in
set_option maxHeartbeats 0 in
theorem m9_12 : cc11 12 := by decide +kernel
set_option maxRecDepth 85000 in
set_option maxHeartbeats 0 in
theorem m9_13 : cc11 13 := by decide +kernel
set_option maxRecDepth 85000 in
set_option maxHeartbeats 0 in
theorem m9_14 : cc11 14 := by decide +kernel
set_option maxRecDepth 85000 in
set_option maxHeartbeats 0 in
theorem m9_15 : cc11 15 := by decide +kernel
set_option maxRecDepth 85000 in
set_option maxHeartbeats 0 in
theorem m9_16 : cc11 16 := by decide +kernel
set_option maxRecDepth 85000 in
set_option maxHeartbeats 0 in
theorem m9_17 : cc11 17 := by decide +kernel
set_option maxRecDepth 85000 in
set_option maxHeartbeats 0 in
theorem m9_18 : cc11 18 := by decide +kernel
set_option maxRecDepth 85000 in
set_option maxHeartbeats 0 in
theorem m9_19 : cc11 19 := by decide +kernel
set_option maxRecDepth 85000 in
set_option maxHeartbeats 0 in
theorem m9_20 : cc11 20 := by decide +kernel
set_option maxRecDepth 85000 in
set_option maxHeartbeats 0 in
theorem m9_21 : cc11 21 := by decide +kernel
set_option maxRecDepth 85000 in
set_option maxHeartbeats 0 in
theorem m9_22 : cc11 22 := by decide +kernel
set_option maxRecDepth 85000 in
set_option maxHeartbeats 0 in
theorem m9_23 : cc11 23 := by decide +kernel
set_option maxRecDepth 85000 in
set_option maxHeartbeats 0 in
theorem m9_24 : cc11 24 := by decide +kernel
set_option maxRecDepth 85000 in
set_option maxHeartbeats 0 in
theorem m9_25 : cc11 25 := by decide +kernel
set_option maxRecDepth 85000 in
set_option maxHeartbeats 0 in
theorem m9_26 : cc11 26 := by decide +kernel
set_option maxRecDepth 85000 in
set_option maxHeartbeats 0 in
theorem m9_27 : cc11 27 := by decide +kernel
set_option maxRecDepth 85000 in
set_option maxHeartbeats 0 in
theorem m9_28 : cc11 28 := by decide +kernel
set_option maxRecDepth 85000 in
set_option maxHeartbeats 0 in
theorem m9_29 : cc11 29 := by decide +kernel
set_option maxRecDepth 85000 in
set_option maxHeartbeats 0 in
theorem m9_30 : cc11 30 := by decide +kernel
set_option maxRecDepth 85000 in
set_option maxHeartbeats 0 in
theorem m9_31 : cc11 31 := by decide +kernel
set_option maxRecDepth 85000 in
set_option maxHeartbeats 0 in
theorem m9_32 : cc11 32 := by decide +kernel
theorem sound9 : ∀ left i s, look dictionary level9 left i = some s → Refuted 9 left s := by
  apply groupSound dictionary level8 level9 8 sound8
  · intro left j
    cases left
    · fin_cases j
      · exact p9_0
      · exact p9_1
    · fin_cases j
      · exact m9_0
      · exact m9_1
      · exact m9_2
      · exact m9_3
      · exact m9_4
      · exact m9_5
      · exact m9_6
      · exact m9_7
      · exact m9_8
      · exact m9_9
      · exact m9_10
      · exact m9_11
      · exact m9_12
      · exact m9_13
      · exact m9_14
      · exact m9_15
      · exact m9_16
      · exact m9_17
      · exact m9_18
      · exact m9_19
      · exact m9_20
      · exact m9_21
      · exact m9_22
      · exact m9_23
      · exact m9_24
      · exact m9_25
      · exact m9_26
      · exact m9_27
      · exact m9_28
      · exact m9_29
      · exact m9_30
      · exact m9_31
      · exact m9_32
  · decide +kernel

abbrev cc12 (i : Nat) : Prop := checkGroup dictionary level9 level10 9 true i = true

set_option maxRecDepth 85000 in
set_option maxHeartbeats 0 in
theorem m10_0 : cc12 0 := by decide +kernel
set_option maxRecDepth 85000 in
set_option maxHeartbeats 0 in
theorem m10_1 : cc12 1 := by decide +kernel
set_option maxRecDepth 85000 in
set_option maxHeartbeats 0 in
theorem m10_2 : cc12 2 := by decide +kernel
theorem sound10 : ∀ left i s, look dictionary level10 left i = some s → Refuted 10 left s := by
  apply groupSound dictionary level9 level10 9 sound9
  · intro left j
    cases left
    · fin_cases j
    · fin_cases j
      · exact m10_0
      · exact m10_1
      · exact m10_2
  · decide +kernel

end ChargedFinish

namespace Witness
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity PEqualNP.Represents

def witness : Circuit :=
  ⟨[⟨.or,[0,1]⟩,⟨.and,[10,9]⟩,⟨.or,[0,2]⟩,⟨.and,[12,8]⟩,
    ⟨.or,[0,3]⟩,⟨.and,[14,7]⟩,⟨.and,[4,6]⟩,⟨.or,[11,13]⟩,
    ⟨.or,[15,16]⟩,⟨.or,[17,18]⟩,⟨.not,[19]⟩],20⟩

theorem gatesLegal : FanInTwo witness := by
  intro g hg
  simp only [witness,List.mem_cons,List.not_mem_nil,or_false] at hg
  rcases hg with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp

theorem readsEarlier : NestedCover.ReadsBack 10 witness := by
  unfold NestedCover.ReadsBack NestedCover.gateAt
  decide +kernel

theorem size : witness.size = 11 := rfl

set_option maxRecDepth 12000 in
theorem computes :
    Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 31317475 (5*i.val+j.val)) witness := by
  decide +kernel

end Witness

namespace ChargedRoot
open ChargedChains SignedBasis SignedStock ChargedData
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity PEqualNP.Represents

def roots : List (List W) := (sortedStock inputs).sublists.filter (accepts true 10)

def listed : List (List W) := [
[0x1f,0x3e0,0x7c00,0xf8000,0x108421,0x210842,0x421084,0x842108],
[0x1f,0x3e0,0x7c00,0xf8000,0x108421,0x210842,0x421084,0x1084210],
[0x1f,0x3e0,0x7c00,0xf8000,0x108421,0x210842,0x842108,0x1084210],
[0x1f,0x3e0,0x7c00,0xf8000,0x108421,0x421084,0x842108,0x1084210],
[0x1f,0x3e0,0x7c00,0xf8000,0x210842,0x421084,0x842108,0x1084210],
[0x1f,0x3e0,0x7c00,0xf8000,0x108421,0x210842,0x421084,0x842108,0x1084210],
[0x1f,0x3e0,0x7c00,0x108421,0x210842,0x421084,0x842108,0x1f00000],
[0x1f,0x3e0,0xf8000,0x108421,0x210842,0x421084,0x842108,0x1f00000],
[0x1f,0x7c00,0xf8000,0x108421,0x210842,0x421084,0x842108,0x1f00000],
[0x3e0,0x7c00,0xf8000,0x108421,0x210842,0x421084,0x842108,0x1f00000],
[0x1f,0x3e0,0x7c00,0xf8000,0x108421,0x210842,0x421084,0x842108,0x1f00000],
[0x1f,0x3e0,0x7c00,0x108421,0x210842,0x421084,0x1084210,0x1f00000],
[0x1f,0x3e0,0xf8000,0x108421,0x210842,0x421084,0x1084210,0x1f00000],
[0x1f,0x7c00,0xf8000,0x108421,0x210842,0x421084,0x1084210,0x1f00000],
[0x3e0,0x7c00,0xf8000,0x108421,0x210842,0x421084,0x1084210,0x1f00000],
[0x1f,0x3e0,0x7c00,0xf8000,0x108421,0x210842,0x421084,0x1084210,0x1f00000],
[0x1f,0x3e0,0x7c00,0x108421,0x210842,0x842108,0x1084210,0x1f00000],
[0x1f,0x3e0,0xf8000,0x108421,0x210842,0x842108,0x1084210,0x1f00000],
[0x1f,0x7c00,0xf8000,0x108421,0x210842,0x842108,0x1084210,0x1f00000],
[0x3e0,0x7c00,0xf8000,0x108421,0x210842,0x842108,0x1084210,0x1f00000],
[0x1f,0x3e0,0x7c00,0xf8000,0x108421,0x210842,0x842108,0x1084210,0x1f00000],
[0x1f,0x3e0,0x7c00,0x108421,0x421084,0x842108,0x1084210,0x1f00000],
[0x1f,0x3e0,0xf8000,0x108421,0x421084,0x842108,0x1084210,0x1f00000],
[0x1f,0x7c00,0xf8000,0x108421,0x421084,0x842108,0x1084210,0x1f00000],
[0x3e0,0x7c00,0xf8000,0x108421,0x421084,0x842108,0x1084210,0x1f00000],
[0x1f,0x3e0,0x7c00,0xf8000,0x108421,0x421084,0x842108,0x1084210,0x1f00000],
[0x1f,0x3e0,0x7c00,0x210842,0x421084,0x842108,0x1084210,0x1f00000],
[0x1f,0x3e0,0xf8000,0x210842,0x421084,0x842108,0x1084210,0x1f00000],
[0x1f,0x7c00,0xf8000,0x210842,0x421084,0x842108,0x1084210,0x1f00000],
[0x3e0,0x7c00,0xf8000,0x210842,0x421084,0x842108,0x1084210,0x1f00000],
[0x1f,0x3e0,0x7c00,0xf8000,0x210842,0x421084,0x842108,0x1084210,0x1f00000],
[0x1f,0x3e0,0x7c00,0x108421,0x210842,0x421084,0x842108,0x1084210,0x1f00000],
[0x1f,0x3e0,0xf8000,0x108421,0x210842,0x421084,0x842108,0x1084210,0x1f00000],
[0x1f,0x7c00,0xf8000,0x108421,0x210842,0x421084,0x842108,0x1084210,0x1f00000],
[0x3e0,0x7c00,0xf8000,0x108421,0x210842,0x421084,0x842108,0x1084210,0x1f00000],
[0x1f,0x3e0,0x7c00,0xf8000,0x108421,0x210842,0x421084,0x842108,0x1084210,0x1f00000]
]

def links : List Nat := [0, 2, 3, 32, 48, 8, 72, 73, 84, 112, 24, 74, 81, 76, 114, 26, 80, 75, 77, 115, 27, 88, 89, 92, 120, 40, 96, 97, 100, 128, 56, 64, 65, 68, 104, 16]

set_option maxRecDepth 85000 in
set_option maxHeartbeats 0 in
theorem rootList : roots = listed := by decide +kernel
set_option maxRecDepth 85000 in
set_option maxHeartbeats 0 in
theorem rootLinks : checkChargedLinks (look dictionary level10) 10 true listed links = true := by
  decide +kernel

theorem reject (closed : ∀ left i s, look dictionary level10 left i = some s → Refuted 10 left s)
    {s : Finset W} (sub : s ⊆ inputs.toFinset) : ¬ live required 10 true s := by
  intro run
  let base := sortedStock inputs
  let stock := base.filter (· ∈ s)
  have eq : stock.toFinset = s := by
    ext w
    simp only [stock,List.mem_toFinset,List.mem_filter,decide_eq_true_eq,and_iff_right_iff_imp]
    intro hw
    change w ∈ sortedStock inputs
    rw [← List.mem_toFinset,sortSet]
    exact sub hw
  have distinct : base.Nodup := by decide +kernel
  have nd := distinct.filter (· ∈ s)
  have proof : live required 10 true stock.toFinset := eq.symm ▸ run
  have inside : stock ∈ roots := List.mem_filter.mpr
    ⟨List.mem_sublists.mpr (List.filter_sublist ..), acceptsSound nd proof⟩
  rw [rootList] at inside
  exact chargedLinksSound (look dictionary level10) 10 true closed listed links rootLinks stock inside proof

theorem lower
    (signed : SignedWindow.NoFreeEight)
    (closed : ∀ left i s, look dictionary level10 left i = some s → Refuted 10 left s)
    (C : Circuit) (legal : FanInTwo C) (works : Represents SignedWindow.relation C) :
    11 ≤ C.size := by
  by_contra! small
  have binary := SignedWindow.atLeastNineBinary signed C legal works
  have total := SignedWindow.counts C.gates
  have eq : C.size = C.gates.length := rfl
  have few : SignedWindow.countNot C.gates ≤ 1 := by omega
  obtain ⟨s,sub,run⟩ := ChargedCompile.circuitLive C legal works few
  exact reject closed sub (growLive run (by omega))

theorem exactValue
    (signed : SignedWindow.NoFreeEight)
    (closed : ∀ left i s, look dictionary level10 left i = some s → Refuted 10 left s) :
    (∃ C : Circuit, FanInTwo C ∧ NestedCover.ReadsBack 10 C ∧ C.size ≤ 11 ∧
      Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 31317475 (5 * i.val + j.val)) C) ∧
    (∀ C : Circuit, FanInTwo C → NestedCover.ReadsBack 10 C →
      Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 31317475 (5 * i.val + j.val)) C →
      11 ≤ C.size) := by
  exact ⟨⟨Witness.witness, Witness.gatesLegal, Witness.readsEarlier,
    by rw [Witness.size], Witness.computes⟩,
    fun C hin _ works => lower signed closed C hin works⟩

end ChargedRoot

end PEqualNP.Outside.V_meta_124086__k11_aux

theorem PEqualNP.Outside.V_meta_124086__k11 :
(∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 11 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 31317475 (5 * i.val + j.val)) C) ∧
(∀ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C →
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C →
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 31317475 (5 * i.val + j.val)) C →
  11 ≤ C.size) := by
  exact PEqualNP.Outside.V_meta_124086__k11_aux.ChargedRoot.exactValue
    PEqualNP.Outside.V_meta_124086__k11_aux.SignedFinish.exclusion PEqualNP.Outside.V_meta_124086__k11_aux.ChargedFinish.sound10
