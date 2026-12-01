import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_117259

open PEqualNP.CircuitLowerBounds

abbrev EdgeList : List ℕ :=
  [0, 4, 1, 4, 0, 5, 1, 5, 0, 6, 1, 6, 2, 6, 3, 6, 4, 6, 0, 7, 1, 7, 2, 7, 3, 7, 5, 7]

def target (x : Fin 8 → Bool) : Bool :=
  decide (∃ i < EdgeList.length / 2,
    (List.ofFn x).getD (EdgeList.getD (2 * i) 0) false = true ∧
    (List.ofFn x).getD (EdgeList.getD (2 * i + 1) 0) false = true)

def witness11 : List Gate :=
  [ ⟨GateOp.or, [0, 1]⟩,
    ⟨GateOp.or, [2, 3]⟩,
    ⟨GateOp.or, [8, 9]⟩,
    ⟨GateOp.or, [6, 7]⟩,
    ⟨GateOp.and, [10, 11]⟩,
    ⟨GateOp.or, [8, 6]⟩,
    ⟨GateOp.and, [4, 13]⟩,
    ⟨GateOp.or, [8, 7]⟩,
    ⟨GateOp.and, [5, 15]⟩,
    ⟨GateOp.or, [12, 14]⟩,
    ⟨GateOp.or, [17, 16]⟩ ]

theorem witness11_mono :
    ∀ g ∈ witness11, (g.op = GateOp.and ∨ g.op = GateOp.or) ∧ g.inputs.length ≤ 2 := by
  intro g hg
  simp only [witness11, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

theorem witness11_eval :
    ∀ x : Fin 8 → Bool, Circuit.eval ⟨witness11, 18⟩ (List.ofFn x) = target x := by
  decide +kernel

def isNotGate (g : Gate) : Bool :=
  match g.op with
  | .not => true
  | _ => false

structure Step where
  op : Bool
  a  : ℕ
  fa : Bool
  b  : ℕ
  fb : Bool
deriving DecidableEq

def evalBin (op a b : Bool) : Bool := if op then a && b else a || b

def Step.eval (st : Step) (w : List Bool) : Bool :=
  evalBin st.op (xor (w.getD st.a false) st.fa) (xor (w.getD st.b false) st.fb)

def runSteps (gs : List Step) (w : List Bool) : List Bool :=
  gs.foldl (fun acc st => acc ++ [st.eval acc]) w

structure UProg (n : ℕ) where
  steps   : List Step
  out     : ℕ
  outFlip : Bool

def UProg.eval {n : ℕ} (P : UProg n) (x : Fin n → Bool) : Bool :=
  xor ((runSteps P.steps (List.ofFn x)).getD P.out false) P.outFlip

def Computes {n : ℕ} (P : UProg n) (f : (Fin n → Bool) → Bool) : Prop :=
  ∀ x : Fin n → Bool, P.eval x = f x

def HasUProg (n : ℕ) (f : (Fin n → Bool) → Bool) (k : ℕ) : Prop :=
  ∃ P : UProg n, P.steps.length ≤ k ∧ Computes P f

inductive Val where
  | cst  (b : Bool)
  | wire (idx : ℕ) (flip : Bool)
deriving DecidableEq

def Val.eval (w : List Bool) : Val → Bool
  | .cst b => b
  | .wire i fl => xor (w.getD i false) fl

def Val.neg : Val → Val
  | .cst b => .cst (!b)
  | .wire i fl => .wire i (!fl)

theorem Val.eval_neg (w : List Bool) (v : Val) : v.neg.eval w = !(v.eval w) := by
  cases v with
  | cst b => simp [Val.neg, Val.eval]
  | wire i fl => simp only [Val.neg, Val.eval]; cases w.getD i false <;> cases fl <;> rfl

def Val.xorFlip (v : Val) (f : Bool) : Val := if f then v.neg else v

theorem Val.eval_xorFlip (w : List Bool) (v : Val) (f : Bool) :
    (v.xorFlip f).eval w = xor (v.eval w) f := by
  cases f <;> simp [Val.xorFlip, Val.eval_neg]

def Val.Valid (m : ℕ) : Val → Prop
  | .cst _ => True
  | .wire i _ => i < m

theorem Val.valid_mono {m m' : ℕ} (h : m ≤ m') {v : Val} (hv : v.Valid m) : v.Valid m' := by
  cases v with
  | cst _ => trivial
  | wire i _ => exact lt_of_lt_of_le hv h

theorem Val.valid_neg {m : ℕ} {v : Val} (hv : v.Valid m) : v.neg.Valid m := by
  cases v <;> exact hv

theorem Val.valid_xorFlip {m : ℕ} {v : Val} (hv : v.Valid m) (f : Bool) : (v.xorFlip f).Valid m := by
  cases f <;> simp [Val.xorFlip, Val.valid_neg, hv]

theorem Val.eval_append {w t : List Bool} {v : Val} (hv : v.Valid w.length) :
    v.eval (w ++ t) = v.eval w := by
  cases v with
  | cst _ => rfl
  | wire i fl => simp only [Val.eval, List.getD_append _ _ _ _ hv]

theorem runSteps_append (gs₁ gs₂ : List Step) (w : List Bool) :
    runSteps (gs₁ ++ gs₂) w = runSteps gs₂ (runSteps gs₁ w) := by
  simp [runSteps, List.foldl_append]

theorem runSteps_prefix (gs : List Step) : ∀ w : List Bool,
    ∃ t : List Bool, runSteps gs w = w ++ t ∧ t.length = gs.length := by
  induction gs with
  | nil => intro w; exact ⟨[], by simp [runSteps], rfl⟩
  | cons st gs ih =>
    intro w
    obtain ⟨t, ht, hl⟩ := ih (w ++ [st.eval w])
    refine ⟨st.eval w :: t, ?_, by simp [hl]⟩
    change runSteps gs (w ++ [st.eval w]) = w ++ st.eval w :: t
    rw [ht]; simp

theorem runSteps_length (gs : List Step) (w : List Bool) :
    (runSteps gs w).length = w.length + gs.length := by
  obtain ⟨t, ht, hl⟩ := runSteps_prefix gs w
  rw [ht, List.length_append, hl]

def simpBin (m : ℕ) (op : Bool) (va vb : Val) : Option Step × Val :=
  match va, vb with
  | .cst c, v =>
    if c = op then (none, v) else (none, .cst (!op))
  | v, .cst c =>
    if c = op then (none, v) else (none, .cst (!op))
  | .wire i fi, .wire j fj =>
    if i = j then
      if fi = fj then (none, .wire i fi)
      else (none, .cst (!op))
    else
      (some ⟨op, i, fi, j, fj⟩, .wire m false)

theorem simpBin_sound (m : ℕ) (op : Bool) (va vb : Val) (w : List Bool)
    (hm : w.length = m) (hva : va.Valid m) (hvb : vb.Valid m) :
    let (os, rv) := simpBin m op va vb
    rv.Valid (m + os.toList.length) ∧
    rv.eval (runSteps os.toList w) = evalBin op (va.eval w) (vb.eval w) := by
  cases va with
  | cst c =>
    dsimp [simpBin]
    split_ifs with hc
    · refine ⟨by simpa using hvb, ?_⟩
      cases op <;> cases c <;> simp_all [runSteps, Val.eval, evalBin]
    · refine ⟨trivial, ?_⟩
      cases op <;> cases c <;> simp_all [Val.eval, evalBin]
  | wire i fi =>
    cases vb with
    | cst c =>
      dsimp [simpBin]
      split_ifs with hc
      · refine ⟨by simpa using hva, ?_⟩
        cases op <;> cases c <;> simp_all [runSteps, Val.eval, evalBin]
      · refine ⟨trivial, ?_⟩
        cases op <;> cases c <;> simp_all [Val.eval, evalBin]
    | wire j fj =>
      dsimp [simpBin]
      split_ifs with hij hfij
      · subst hij; subst hfij
        refine ⟨by simpa using hva, ?_⟩
        cases op <;> cases (w.getD i false) <;> cases fi <;> simp [runSteps, Val.eval, evalBin]
      · subst hij
        refine ⟨trivial, ?_⟩
        cases op <;> cases (w.getD i false) <;> cases fi <;> cases fj <;> simp_all [Val.eval, evalBin]
      · refine ⟨by simp [Val.Valid], ?_⟩
        simp only [Option.toList_some, runSteps, List.foldl_cons, List.foldl_nil,
          Val.eval, Step.eval, Bool.xor_false]
        rw [List.getD_append_right _ _ _ _ (by omega), hm, Nat.sub_self]
        rfl

theorem simpBin_valid (m : ℕ) (op : Bool) (va vb : Val)
    (hva : va.Valid m) (hvb : vb.Valid m) :
    (simpBin m op va vb).2.Valid (m + (simpBin m op va vb).1.toList.length) :=
  (simpBin_sound m op va vb (List.replicate m false) (by simp) hva hvb).1

def transGate (m : ℕ) (vals : List Val) (g : Gate) : Option Step × Val :=
  match g.op, g.inputs with
  | .and, [] => (none, .cst true)
  | .and, [i] => (none, vals.getD i (.cst false))
  | .and, [i, j] => simpBin m true (vals.getD i (.cst false)) (vals.getD j (.cst false))
  | .or, [] => (none, .cst false)
  | .or, [i] => (none, vals.getD i (.cst false))
  | .or, [i, j] => simpBin m false (vals.getD i (.cst false)) (vals.getD j (.cst false))
  | .not, [] => (none, .cst true)
  | .not, [i] => (none, (vals.getD i (.cst false)).neg)
  | .not, [i, _] => (none, (vals.getD i (.cst false)).neg)
  | _, _ => (none, .cst false)

def transList (n : ℕ) : List Gate → List Val → List Step → List Val × List Step
  | [], vals, acc => (vals, acc)
  | g :: gs, vals, acc =>
    let (os, rv) := transGate (n + acc.length) vals g
    transList n gs (vals ++ [rv]) (acc ++ os.toList)

theorem transGate_not_none (m : ℕ) (vals : List Val) (g : Gate) (hg : isNotGate g = true)
    (hlen : g.inputs.length ≤ 2) : (transGate m vals g).1 = none := by
  rcases g with ⟨op, ins⟩
  cases op <;> simp [isNotGate] at hg
  match ins, hlen with
  | [], _ => rfl
  | [_], _ => rfl
  | [_, _], _ => rfl

theorem transList_len_le (n : ℕ) (gs : List Gate) (vals : List Val) (acc : List Step)
    (hfan : ∀ g ∈ gs, (g.op = GateOp.and ∨ g.op = GateOp.or ∨ g.op = GateOp.not) ∧ g.inputs.length ≤ 2) :
    (transList n gs vals acc).2.length ≤
      acc.length + gs.countP (fun g => !(isNotGate g)) := by
  induction gs generalizing vals acc with
  | nil => simp [transList]
  | cons g gs ih =>
    simp only [transList, List.countP_cons]
    have hg := hfan g (by simp)
    have hrest : ∀ g' ∈ gs, (g'.op = GateOp.and ∨ g'.op = GateOp.or ∨ g'.op = GateOp.not) ∧ g'.inputs.length ≤ 2 :=
      fun g' h' => hfan g' (by simp [h'])
    have hstep := ih (vals ++ [(transGate (n + acc.length) vals g).2]) (acc ++ (transGate (n + acc.length) vals g).1.toList) hrest
    cases hnot : isNotGate g with
    | true =>
      have hnone := transGate_not_none (n + acc.length) vals g hnot hg.2
      rw [hnone] at hstep ⊢
      simpa using hstep
    | false =>
      have hle : (transGate (n + acc.length) vals g).1.toList.length ≤ 1 := by
        cases (transGate (n + acc.length) vals g).1 <;> simp
      simp only [List.length_append] at hstep
      simp only [Bool.not_false, ↓reduceIte]
      omega

theorem transGate_valid (m : ℕ) (vals : List Val) (g : Gate)
    (hval : ∀ v ∈ vals, v.Valid m) :
    (transGate m vals g).2.Valid (m + (transGate m vals g).1.toList.length) := by
  have hgetValid : ∀ i, (vals.getD i (.cst false)).Valid m := by
    intro i
    by_cases hi : i < vals.length
    · rw [List.getD_eq_getElem _ _ hi]; exact hval _ (List.getElem_mem hi)
    · rw [List.getD_eq_default _ _ (by omega)]; trivial
  rcases g with ⟨op, ins⟩
  cases op <;> (cases ins with
    | nil => simp [transGate, Val.Valid]
    | cons i tl =>
      cases tl with
      | nil =>
        simp only [transGate, Option.toList_none, List.length_nil, Nat.add_zero]
        first | exact hgetValid i | exact Val.valid_neg (hgetValid i) | exact trivial
      | cons j tl2 =>
        cases tl2 with
        | nil =>
          simp only [transGate]
          first
          | exact simpBin_valid m true _ _ (hgetValid i) (hgetValid j)
          | exact simpBin_valid m false _ _ (hgetValid i) (hgetValid j)
          | exact by simpa using Val.valid_neg (hgetValid i)
          | exact trivial
        | cons _ _ => simp [transGate, Val.Valid])

theorem transGate_sound (m : ℕ) (vals : List Val) (g : Gate) (w orig : List Bool)
    (hm : w.length = m)
    (hfan : (g.op = GateOp.and ∨ g.op = GateOp.or ∨ g.op = GateOp.not) ∧ g.inputs.length ≤ 2)
    (hval : ∀ v ∈ vals, v.Valid m)
    (hmatch : orig.length = vals.length ∧ ∀ k, orig.getD k false = (vals.getD k (.cst false)).eval w) :
    let (os, rv) := transGate m vals g
    rv.Valid (m + os.toList.length) ∧
    rv.eval (runSteps os.toList w) = g.op.eval (g.inputs.map fun i => orig.getD i false) := by
  have hgetValid : ∀ i, (vals.getD i (.cst false)).Valid m := by
    intro i
    by_cases hi : i < vals.length
    · rw [List.getD_eq_getElem _ _ hi]; exact hval _ (List.getElem_mem hi)
    · rw [List.getD_eq_default _ _ (by omega)]; trivial
  rcases g with ⟨op, ins⟩
  rcases hfan with ⟨hop, hlen⟩
  dsimp at hop hlen
  rcases hop with rfl | rfl | rfl
  · match ins, hlen with
    | [], _ => refine ⟨trivial, by simp [Val.eval, GateOp.eval]⟩
    | [i], _ =>
      refine ⟨by simpa using hgetValid i, ?_⟩
      change (vals.getD i (.cst false)).eval w = (orig.getD i false && true)
      rw [← hmatch.2 i, Bool.and_true]
    | [i, j], _ =>
      have hs := simpBin_sound m true (vals.getD i (.cst false)) (vals.getD j (.cst false)) w hm (hgetValid i) (hgetValid j)
      refine ⟨hs.1, ?_⟩
      exact hs.2.trans (by
        have h1 := hmatch.2 i; have h2 := hmatch.2 j
        simp only [evalBin, GateOp.eval, List.map_cons, List.map_nil, List.all_cons, List.all_nil,
          Bool.and_true, ← h1, ← h2]; rfl)
  · match ins, hlen with
    | [], _ => refine ⟨trivial, by simp [Val.eval, GateOp.eval]⟩
    | [i], _ =>
      refine ⟨by simpa using hgetValid i, ?_⟩
      change (vals.getD i (.cst false)).eval w = (orig.getD i false || false)
      rw [← hmatch.2 i, Bool.or_false]
    | [i, j], _ =>
      have hs := simpBin_sound m false (vals.getD i (.cst false)) (vals.getD j (.cst false)) w hm (hgetValid i) (hgetValid j)
      refine ⟨hs.1, ?_⟩
      exact hs.2.trans (by
        have h1 := hmatch.2 i; have h2 := hmatch.2 j
        simp only [evalBin, GateOp.eval, List.map_cons, List.map_nil, List.any_cons, List.any_nil,
          Bool.or_false, ← h1, ← h2]; rfl)
  · match ins, hlen with
    | [], _ => refine ⟨trivial, by simp [Val.eval, GateOp.eval]⟩
    | [i], _ =>
      refine ⟨by simpa using Val.valid_neg (hgetValid i), ?_⟩
      change (vals.getD i (.cst false)).neg.eval w = !(orig.getD i false)
      rw [Val.eval_neg, ← hmatch.2 i]
    | [i, j], _ =>
      refine ⟨by simpa using Val.valid_neg (hgetValid i), ?_⟩
      change (vals.getD i (.cst false)).neg.eval w = !(orig.getD i false)
      rw [Val.eval_neg, ← hmatch.2 i]

theorem transList_sound (n : ℕ) (gs : List Gate)
    (hfan : ∀ g ∈ gs, (g.op = GateOp.and ∨ g.op = GateOp.or ∨ g.op = GateOp.not) ∧ g.inputs.length ≤ 2)
    (vals : List Val) (acc : List Step)
    (hval : ∀ v ∈ vals, v.Valid (n + acc.length)) :
    (∀ v ∈ (transList n gs vals acc).1, v.Valid (n + (transList n gs vals acc).2.length)) ∧
    ∀ (x : Fin n → Bool) (orig : List Bool),
      orig.length = vals.length →
      (∀ k, orig.getD k false = (vals.getD k (.cst false)).eval (runSteps acc (List.ofFn x))) →
      let res := transList n gs vals acc
      let orig' := gs.foldl (fun w g => w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)]) orig
      orig'.length = res.1.length ∧
      ∀ k, orig'.getD k false = (res.1.getD k (.cst false)).eval (runSteps res.2 (List.ofFn x)) := by
  induction gs generalizing vals acc with
  | nil =>
    refine ⟨hval, fun x orig hlen hm => ⟨hlen, hm⟩⟩
  | cons g gs ih =>
    have hg := hfan g (by simp)
    have hrest := fun g' (h' : g' ∈ gs) => hfan g' (by simp [h'])
    set stepRes := transGate (n + acc.length) vals g
    have hval' : ∀ v ∈ vals ++ [stepRes.2], v.Valid (n + (acc ++ stepRes.1.toList).length) := by
      intro v hv
      simp only [List.length_append, ← Nat.add_assoc]
      rcases List.mem_append.mp hv with h1 | h2
      · exact Val.valid_mono (Nat.le_add_right _ _) (hval v h1)
      · simp only [List.mem_singleton] at h2; subst h2
        exact transGate_valid (n + acc.length) vals g hval
    obtain ⟨hih_val, hih_ev⟩ := ih hrest (vals ++ [stepRes.2]) (acc ++ stepRes.1.toList) hval'
    refine ⟨hih_val, fun x orig hlen hm => ?_⟩
    have hlen_w : (runSteps acc (List.ofFn x)).length = n + acc.length := by
      rw [runSteps_length, List.length_ofFn]
    have hgs := transGate_sound (n + acc.length) vals g (runSteps acc (List.ofFn x)) orig hlen_w hg hval ⟨hlen, hm⟩
    refine hih_ev x (orig ++ [g.op.eval (g.inputs.map fun i => orig.getD i false)]) (by simp [hlen]) ?_
    intro k
    rw [runSteps_append]
    by_cases hk : k < orig.length
    · rw [List.getD_append _ _ _ _ hk, List.getD_append _ _ _ _ (by omega)]
      have hvk : (vals.getD k (.cst false)).Valid (runSteps acc (List.ofFn x)).length := by
        rw [hlen_w, List.getD_eq_getElem _ _ (by omega)]
        exact hval _ (List.getElem_mem (by omega))
      obtain ⟨t, ht, _⟩ := runSteps_prefix stepRes.1.toList (runSteps acc (List.ofFn x))
      rw [ht, Val.eval_append hvk, hm k]
    · by_cases hk2 : k = orig.length
      · subst hk2
        rw [List.getD_append_right _ _ _ _ le_rfl, Nat.sub_self,
            List.getD_append_right _ _ _ _ (by omega), hlen, Nat.sub_self]
        exact hgs.2.symm
      · have hgt1 : (orig ++ [g.op.eval (g.inputs.map fun i => orig.getD i false)]).length ≤ k := by simp; omega
        have hgt2 : (vals ++ [stepRes.2]).length ≤ k := by simp; omega
        rw [List.getD_eq_default _ _ hgt1, List.getD_eq_default _ _ hgt2]
        rfl

def initVals (n : ℕ) : List Val :=
  (List.range n).map fun i => Val.wire i false

theorem initVals_length (n : ℕ) : (initVals n).length = n := by simp [initVals]

theorem initVals_valid (n : ℕ) : ∀ v ∈ initVals n, v.Valid (n + 0) := by
  intro v hv
  simp only [initVals, List.mem_map, List.mem_range] at hv
  rcases hv with ⟨i, hi, rfl⟩
  simp [Val.Valid, hi]

theorem initVals_eval (n : ℕ) (x : Fin n → Bool) (k : ℕ) :
    (List.ofFn x).getD k false = ((initVals n).getD k (.cst false)).eval (runSteps [] (List.ofFn x)) := by
  simp only [runSteps, List.foldl_nil]
  by_cases hk : k < n
  · have h1 : (initVals n).getD k (.cst false) = Val.wire k false := by
      rw [List.getD_eq_getElem _ _ (by simp [initVals, hk])]
      simp [initVals]
    rw [h1, Val.eval, Bool.xor_false]
  · rw [List.getD_eq_default _ _ (by simp; omega), List.getD_eq_default _ _ (by simp [initVals]; omega)]
    rfl

def valToOut (m : ℕ) : Val → ℕ × Bool
  | .cst b => (m, b)
  | .wire i fl => (i, fl)

theorem circuit_to_uprog {n : ℕ} (gates : List Gate) (o : ℕ) (f : (Fin n → Bool) → Bool)
    (hfan : ∀ g ∈ gates, (g.op = GateOp.and ∨ g.op = GateOp.or ∨ g.op = GateOp.not) ∧ g.inputs.length ≤ 2)
    (hev : ∀ x : Fin n → Bool, Circuit.eval ⟨gates, o⟩ (List.ofFn x) = f x) :
    HasUProg n f (gates.countP (fun g => !(isNotGate g))) := by
  set res := transList n gates (initVals n) []
  set outV := res.1.getD o (.cst false)
  set oPair := valToOut (n + res.2.length) outV
  refine ⟨⟨res.2, oPair.1, oPair.2⟩, ?_, ?_⟩
  · have hlen := transList_len_le n gates (initVals n) [] hfan
    simpa [res] using hlen
  · intro x
    have hsound := (transList_sound n gates hfan (initVals n) [] (initVals_valid n)).2
      x (List.ofFn x) (by simp [initVals_length]) (initVals_eval n x)
    have ho := hsound.2 o
    have hevx : (gates.foldl (fun w g => w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)]) (List.ofFn x)).getD o false = f x :=
      hev x
    rw [hevx] at ho
    rw [ho]
    dsimp [UProg.eval, oPair, outV]
    cases hv : res.1.getD o (.cst false) with
    | cst b =>
      simp only [valToOut, Val.eval]
      have hlen : (runSteps res.2 (List.ofFn x)).length = n + res.2.length := by
        rw [runSteps_length, List.length_ofFn]
      rw [List.getD_eq_default _ _ (by omega)]
      simp
    | wire i fl =>
      simp only [valToOut, Val.eval, res]

def elimStep (m : ℕ) (vals : List Val) (st : Step) : Option Step × Val :=
  simpBin m st.op ((vals.getD st.a (.cst false)).xorFlip st.fa)
                  ((vals.getD st.b (.cst false)).xorFlip st.fb)

def elimList (n : ℕ) : List Step → List Val → List Step → List Val × List Step
  | [], vals, acc => (vals, acc)
  | st :: gs, vals, acc =>
    let (os, rv) := elimStep (n + acc.length) vals st
    elimList n gs (vals ++ [rv]) (acc ++ os.toList)

theorem elimStep_valid (m : ℕ) (vals : List Val) (st : Step)
    (hval : ∀ v ∈ vals, v.Valid m) :
    (elimStep m vals st).2.Valid (m + (elimStep m vals st).1.toList.length) := by
  have hgetValid : ∀ i, (vals.getD i (.cst false)).Valid m := by
    intro i
    by_cases hi : i < vals.length
    · rw [List.getD_eq_getElem _ _ hi]; exact hval _ (List.getElem_mem hi)
    · rw [List.getD_eq_default _ _ (by omega)]; trivial
  exact simpBin_valid m st.op _ _ (Val.valid_xorFlip (hgetValid st.a) st.fa) (Val.valid_xorFlip (hgetValid st.b) st.fb)

theorem elimStep_sound (m : ℕ) (vals : List Val) (st : Step) (w orig : List Bool)
    (hm : w.length = m)
    (hval : ∀ v ∈ vals, v.Valid m)
    (hmatch : orig.length = vals.length ∧ ∀ k, orig.getD k false = (vals.getD k (.cst false)).eval w) :
    let (os, rv) := elimStep m vals st
    rv.Valid (m + os.toList.length) ∧
    rv.eval (runSteps os.toList w) = st.eval orig := by
  have hgetValid : ∀ i, (vals.getD i (.cst false)).Valid m := by
    intro i
    by_cases hi : i < vals.length
    · rw [List.getD_eq_getElem _ _ hi]; exact hval _ (List.getElem_mem hi)
    · rw [List.getD_eq_default _ _ (by omega)]; trivial
  have hs := simpBin_sound m st.op
    ((vals.getD st.a (.cst false)).xorFlip st.fa)
    ((vals.getD st.b (.cst false)).xorFlip st.fb)
    w hm (Val.valid_xorFlip (hgetValid st.a) st.fa) (Val.valid_xorFlip (hgetValid st.b) st.fb)
  refine ⟨hs.1, ?_⟩
  rw [hs.2, Val.eval_xorFlip, Val.eval_xorFlip, ← hmatch.2 st.a, ← hmatch.2 st.b]
  rfl

theorem elimList_sound (n : ℕ) (gs : List Step) (vals : List Val) (acc : List Step)
    (hval : ∀ v ∈ vals, v.Valid (n + acc.length)) :
    (∀ v ∈ (elimList n gs vals acc).1, v.Valid (n + (elimList n gs vals acc).2.length)) ∧
    ∀ (y : Fin n → Bool) (orig : List Bool),
      orig.length = vals.length →
      (∀ k, orig.getD k false = (vals.getD k (.cst false)).eval (runSteps acc (List.ofFn y))) →
      let res := elimList n gs vals acc
      let orig' := runSteps gs orig
      orig'.length = res.1.length ∧
      ∀ k, orig'.getD k false = (res.1.getD k (.cst false)).eval (runSteps res.2 (List.ofFn y)) := by
  induction gs generalizing vals acc with
  | nil =>
    refine ⟨hval, fun y orig hlen hm => ⟨hlen, hm⟩⟩
  | cons st gs ih =>
    set stepRes := elimStep (n + acc.length) vals st
    have hval' : ∀ v ∈ vals ++ [stepRes.2], v.Valid (n + (acc ++ stepRes.1.toList).length) := by
      intro v hv
      simp only [List.length_append, ← Nat.add_assoc]
      rcases List.mem_append.mp hv with h1 | h2
      · exact Val.valid_mono (Nat.le_add_right _ _) (hval v h1)
      · simp only [List.mem_singleton] at h2; subst h2
        exact elimStep_valid (n + acc.length) vals st hval
    obtain ⟨hih_val, hih_ev⟩ := ih (vals ++ [stepRes.2]) (acc ++ stepRes.1.toList) hval'
    refine ⟨hih_val, fun y orig hlen hm => ?_⟩
    have hlen_w : (runSteps acc (List.ofFn y)).length = n + acc.length := by
      rw [runSteps_length, List.length_ofFn]
    have hss := elimStep_sound (n + acc.length) vals st (runSteps acc (List.ofFn y)) orig hlen_w hval ⟨hlen, hm⟩
    refine hih_ev y (orig ++ [st.eval orig]) (by simp [hlen]) ?_
    intro k
    rw [runSteps_append]
    by_cases hk : k < orig.length
    · rw [List.getD_append _ _ _ _ hk, List.getD_append _ _ _ _ (by omega)]
      have hvk : (vals.getD k (.cst false)).Valid (runSteps acc (List.ofFn y)).length := by
        rw [hlen_w, List.getD_eq_getElem _ _ (by omega)]
        exact hval _ (List.getElem_mem (by omega))
      obtain ⟨t, ht, _⟩ := runSteps_prefix stepRes.1.toList (runSteps acc (List.ofFn y))
      rw [ht, Val.eval_append hvk, hm k]
    · by_cases hk2 : k = orig.length
      · subst hk2
        rw [List.getD_append_right _ _ _ _ le_rfl, Nat.sub_self,
            List.getD_append_right _ _ _ _ (by omega), hlen, Nat.sub_self]
        exact hss.2.symm
      · have hgt1 : (orig ++ [st.eval orig]).length ≤ k := by simp; omega
        have hgt2 : (vals ++ [stepRes.2]).length ≤ k := by simp; omega
        rw [List.getD_eq_default _ _ hgt1, List.getD_eq_default _ _ hgt2]
        rfl

theorem elimList_vals_prefix (n : ℕ) (gs : List Step) (vals : List Val) (acc : List Step) :
    ∃ t : List Val, (elimList n gs vals acc).1 = vals ++ t ∧ t.length = gs.length := by
  induction gs generalizing vals acc with
  | nil => exact ⟨[], by simp [elimList], rfl⟩
  | cons st gs ih =>
    set stepRes := elimStep (n + acc.length) vals st
    obtain ⟨t, ht, hl⟩ := ih (vals ++ [stepRes.2]) (acc ++ stepRes.1.toList)
    exact ⟨stepRes.2 :: t, by simpa [elimList, stepRes] using ht, by simp [hl]⟩

def elimDrops (n : ℕ) : List Step → List Val → List Step → ℕ
  | [], _, _ => 0
  | st :: gs, vals, acc =>
    let (os, rv) := elimStep (n + acc.length) vals st
    (if os.isNone then 1 else 0) + elimDrops n gs (vals ++ [rv]) (acc ++ os.toList)

theorem elimList_len_add_drops (n : ℕ) (gs : List Step) (vals : List Val) (acc : List Step) :
    (elimList n gs vals acc).2.length + elimDrops n gs vals acc = acc.length + gs.length := by
  induction gs generalizing vals acc with
  | nil => simp [elimList, elimDrops]
  | cons st gs ih =>
    simp only [elimList, elimDrops, List.length_cons]
    set stepRes := elimStep (n + acc.length) vals st
    have h := ih (vals ++ [stepRes.2]) (acc ++ stepRes.1.toList)
    cases ho : stepRes.1 with
    | none =>
      simp only [ho, Option.toList_none, List.append_nil, Option.isNone_none, ↓reduceIte] at h ⊢
      omega
    | some s =>
      simp only [ho, Option.toList_some, List.length_append, List.length_singleton,
        Option.isNone_some, Bool.false_eq_true, ↓reduceIte] at h ⊢
      omega

def rs {n : ℕ} (i : Fin n) (b : Bool) (f : (Fin n → Bool) → Bool) : (Fin n → Bool) → Bool :=
  fun x => f (Function.update x i b)

def Ind {n : ℕ} (i : Fin n) (f : (Fin n → Bool) → Bool) : Prop :=
  ∀ x : Fin n → Bool, rs i false f x = rs i true f x

instance {n : ℕ} (i : Fin n) (f : (Fin n → Bool) → Bool) : Decidable (Ind i f) := by
  unfold Ind; infer_instance

def IsConst {n : ℕ} (f : (Fin n → Bool) → Bool) : Prop :=
  ∃ b : Bool, ∀ x : Fin n → Bool, f x = b

instance {n : ℕ} (f : (Fin n → Bool) → Bool) : Decidable (IsConst f) := by
  unfold IsConst; infer_instance

def Ess {n : ℕ} (f : (Fin n → Bool) → Bool) : Finset (Fin n) :=
  Finset.univ.filter fun i => ¬ Ind i f

def Has3Cofactors {n : ℕ} (f : (Fin n → Bool) → Bool) (i j : Fin n) : Prop :=
  let c (a b : Bool) := fun x => f (Function.update (Function.update x i a) j b)
  ∃ p1 p2 p3 : Bool × Bool, c p1.1 p1.2 ≠ c p2.1 p2.2 ∧ c p1.1 p1.2 ≠ c p3.1 p3.2 ∧ c p2.1 p2.2 ≠ c p3.1 p3.2

instance {n : ℕ} (f : (Fin n → Bool) → Bool) (i j : Fin n) : Decidable (Has3Cofactors f i j) := by
  unfold Has3Cofactors; infer_instance

def NoFunnel {n : ℕ} (f : (Fin n → Bool) → Bool) : Prop :=
  ∀ i j : Fin n, i ∈ Ess f → j ∈ Ess f → i ≠ j → Has3Cofactors f i j

instance {n : ℕ} (f : (Fin n → Bool) → Bool) : Decidable (NoFunnel f) := by
  unfold NoFunnel; infer_instance

def reads (w : ℕ) (st : Step) : Bool := (st.a == w) || (st.b == w)

def fanout (gs : List Step) (w : ℕ) : ℕ := gs.countP (reads w)

def IsMin {n : ℕ} (P : UProg n) (f : (Fin n → Bool) → Bool) : Prop :=
  Computes P f ∧ ∀ Q : UProg n, Computes Q f → P.steps.length ≤ Q.steps.length

theorem exists_min {n : ℕ} {f : (Fin n → Bool) → Bool} {k : ℕ} (h : HasUProg n f k) :
    ∃ P : UProg n, P.steps.length ≤ k ∧ IsMin P f := by
  classical
  have hex : ∃ s, HasUProg n f s := ⟨k, h⟩
  set s := Nat.find hex
  have hs_le : s ≤ k := Nat.find_min' hex h
  obtain ⟨P, hPlen, hPcomp⟩ := Nat.find_spec hex
  refine ⟨P, hPlen.trans hs_le, hPcomp, fun Q hQ => ?_⟩
  have hsq : s ≤ Q.steps.length := Nat.find_min' hex ⟨Q, le_rfl, hQ⟩
  omega

def restrictProg {m n : ℕ} (P : UProg n) (init : List Val) : UProg m :=
  let res := elimList m P.steps init []
  let outV := (res.1.getD P.out (.cst false)).xorFlip P.outFlip
  let oPair := valToOut (m + res.2.length) outV
  ⟨res.2, oPair.1, oPair.2⟩

theorem restrictProg_len {m n : ℕ} (P : UProg n) (init : List Val) :
    (restrictProg (m := m) P init).steps.length + elimDrops m P.steps init [] = P.steps.length := by
  simpa [restrictProg] using elimList_len_add_drops m P.steps init []

theorem restrictProg_eval {m n : ℕ} (P : UProg n) (init : List Val)
    (hvalid : ∀ v ∈ init, v.Valid (m + 0))
    (hlen : init.length = n)
    (lift : (Fin m → Bool) → (Fin n → Bool))
    (hlift : ∀ (y : Fin m → Bool) (k : ℕ),
      (List.ofFn (lift y)).getD k false = (init.getD k (.cst false)).eval (List.ofFn y)) :
    ∀ y : Fin m → Bool, (restrictProg (m := m) P init).eval y = P.eval (lift y) := by
  intro y
  have hsound := (elimList_sound m P.steps init [] hvalid).2 y (List.ofFn (lift y))
    (by simp [hlen]) (by simpa [runSteps] using hlift y)
  have ho := hsound.2 P.out
  dsimp [restrictProg, UProg.eval]
  rw [ho, ← Val.eval_xorFlip]
  set res := elimList m P.steps init []
  cases hv : (res.1.getD P.out (.cst false)).xorFlip P.outFlip with
  | cst b =>
    simp only [valToOut, Val.eval]
    have hl : (runSteps res.2 (List.ofFn y)).length = m + res.2.length := by
      rw [runSteps_length, List.length_ofFn]
    rw [List.getD_eq_default _ _ (by omega)]
    simp
  | wire i fl =>
    simp [valToOut, Val.eval]

theorem elimStep_none_of_cst_a (m : ℕ) (vals : List Val) (st : Step) (c : Bool)
    (h : vals.getD st.a (.cst false) = .cst c) :
    (elimStep m vals st).1 = none := by
  simp only [elimStep, h]
  cases st.fa <;> simp [Val.xorFlip, Val.neg, simpBin] <;> split_ifs <;> rfl

theorem elimStep_none_of_cst_b (m : ℕ) (vals : List Val) (st : Step) (c : Bool)
    (h : vals.getD st.b (.cst false) = .cst c) :
    (elimStep m vals st).1 = none := by
  simp only [elimStep, h]
  cases va : (vals.getD st.a (.cst false)).xorFlip st.fa <;>
    cases st.fb <;> simp [Val.xorFlip, Val.neg, simpBin] <;> split_ifs <;> rfl

theorem elimStep_none_of_same_wire (m : ℕ) (vals : List Val) (st : Step) (i : ℕ) (f1 f2 : Bool)
    (ha : vals.getD st.a (.cst false) = .wire i f1)
    (hb : vals.getD st.b (.cst false) = .wire i f2) :
    (elimStep m vals st).1 = none := by
  simp only [elimStep, ha, hb]
  cases st.fa <;> cases st.fb <;> simp [Val.xorFlip, Val.neg, simpBin] <;> split_ifs <;> rfl

def StepsWF (n : ℕ) (gs : List Step) : Prop :=
  ∀ j (hj : j < gs.length), gs[j].a < n + j ∧ gs[j].b < n + j ∧ gs[j].a ≠ gs[j].b

theorem elimDrops_pos_of_split (n : ℕ) (pre post : List Step) (st : Step)
    (vals : List Val) (acc : List Step)
    (hnone : (elimStep (n + (elimList n pre vals acc).2.length) (elimList n pre vals acc).1 st).1 = none) :
    1 ≤ elimDrops n (pre ++ st :: post) vals acc := by
  induction pre generalizing vals acc with
  | nil =>
    simp only [List.nil_append, elimDrops]
    simp only [elimList] at hnone
    rw [hnone]
    simp
  | cons s pre ih =>
    simp only [List.cons_append, elimDrops]
    set sr := elimStep (n + acc.length) vals s
    have hrec := ih (vals ++ [sr.2]) (acc ++ sr.1.toList) (by simpa [elimList, sr] using hnone)
    omega

theorem elimList_id_prefix (n : ℕ) (pre : List Step) (vals : List Val) (acc : List Step)
    (hvals : vals = initVals (n + acc.length))
    (hwf : ∀ j (hj : j < pre.length),
      pre[j].a < n + acc.length + j ∧ pre[j].b < n + acc.length + j ∧ pre[j].a ≠ pre[j].b) :
    (elimList n pre vals acc).1 = initVals (n + acc.length + pre.length) ∧
    (elimList n pre vals acc).2.length = acc.length + pre.length := by
  induction pre generalizing vals acc with
  | nil => simp [elimList, hvals]
  | cons st pre ih =>
    have h0 := hwf 0 (by simp)
    simp only [List.getElem_cons_zero, Nat.add_zero] at h0
    have hget : ∀ k < n + acc.length, vals.getD k (.cst false) = .wire k false := by
      intro k hk
      rw [hvals, List.getD_eq_getElem _ _ (by simp [initVals, hk])]
      simp [initVals]
    have ha := hget st.a h0.1
    have hb := hget st.b h0.2.1
    set st' : Step := ⟨st.op, st.a, st.fa, st.b, st.fb⟩
    have hstep : elimStep (n + acc.length) vals st = (some st', .wire (n + acc.length) false) := by
      simp only [elimStep, ha, hb, st']
      cases st.fa <;> cases st.fb <;> simp [Val.xorFlip, Val.neg, simpBin, h0.2.2]
    have hvals' : vals ++ [.wire (n + acc.length) false] = initVals (n + (acc ++ [st']).length) := by
      rw [hvals]
      simp only [initVals, List.length_append, List.length_singleton, ← Nat.add_assoc, List.range_succ, List.map_append, List.map_singleton]
    have hwf' : ∀ j (hj : j < pre.length),
        pre[j].a < n + (acc ++ [st']).length + j ∧
        pre[j].b < n + (acc ++ [st']).length + j ∧
        pre[j].a ≠ pre[j].b := by
      intro j hj
      have hj' := hwf (j + 1) (by simp; omega)
      simp only [List.getElem_cons_succ, List.length_append, List.length_singleton] at hj' ⊢
      refine ⟨by omega, by omega, hj'.2.2⟩
    simp only [elimList, hstep, Option.toList_some]
    obtain ⟨h1, h2⟩ := ih (vals ++ [.wire (n + acc.length) false]) (acc ++ [st']) hvals' hwf'
    refine ⟨?_, ?_⟩
    · simp only [List.length_append, List.length_cons, List.length_nil] at h1 ⊢
      convert h1 using 2; omega
    · simp only [List.length_append, List.length_cons, List.length_nil] at h2 ⊢
      omega

theorem min_wf {n : ℕ} {P : UProg n} {f : (Fin n → Bool) → Bool} (hm : IsMin P f) :
    StepsWF n P.steps := by
  intro j hj
  by_contra hbad
  classical
  have hex : ∃ k, ∃ hk : k < P.steps.length, ¬ (P.steps[k].a < n + k ∧ P.steps[k].b < n + k ∧ P.steps[k].a ≠ P.steps[k].b) :=
    ⟨j, hj, hbad⟩
  set j0 := Nat.find hex
  obtain ⟨hj0, hbad0⟩ := Nat.find_spec hex
  have hpre_wf : ∀ k (hk : k < j0),
      P.steps[k].a < n + k ∧ P.steps[k].b < n + k ∧ P.steps[k].a ≠ P.steps[k].b := by
    intro k hk
    by_contra hc
    exact Nat.find_min hex hk ⟨lt_trans hk hj0, hc⟩
  set pre := P.steps.take j0
  set st := P.steps[j0]
  set post := P.steps.drop (j0 + 1)
  have hsplit : P.steps = pre ++ st :: post :=
    (List.take_append_drop j0 P.steps).symm.trans (by
      congr 1; exact List.drop_eq_getElem_cons hj0)
  have hpre_len : pre.length = j0 := List.length_take_of_le (by omega)
  have hid := elimList_id_prefix n pre (initVals n) [] rfl (by
    intro k hk
    have hkj : k < j0 := by omega
    have := hpre_wf k hkj
    have heq : pre[k] = P.steps[k] := List.getElem_take
    simpa [heq] using this)
  have hdrop : (elimStep (n + (elimList n pre (initVals n) []).2.length) (elimList n pre (initVals n) []).1 st).1 = none := by
    rw [hid.1, hid.2, List.length_nil, Nat.zero_add, hpre_len]
    by_cases ha : st.a < n + j0
    · by_cases hb : st.b < n + j0
      · have heq : st.a = st.b := by
          by_contra hne; exact hbad0 ⟨ha, hb, hne⟩
        have hva : (initVals (n + j0)).getD st.a (.cst false) = .wire st.a false := by
          rw [List.getD_eq_getElem _ _ (by simp [initVals, ha])]; simp [initVals]
        have hvb : (initVals (n + j0)).getD st.b (.cst false) = .wire st.a false := by
          rw [← heq]; exact hva
        exact elimStep_none_of_same_wire _ _ _ _ _ _ hva hvb
      · have hvb : (initVals (n + j0)).getD st.b (.cst false) = .cst false := by
          rw [List.getD_eq_default _ _ (by simp [initVals]; omega)]
        exact elimStep_none_of_cst_b _ _ _ _ hvb
    · have hva : (initVals (n + j0)).getD st.a (.cst false) = .cst false := by
        rw [List.getD_eq_default _ _ (by simp [initVals]; omega)]
      exact elimStep_none_of_cst_a _ _ _ _ hva
  have hdrops : 1 ≤ elimDrops n P.steps (initVals n) [] := by
    rw [hsplit]
    exact elimDrops_pos_of_split n pre post st (initVals n) [] hdrop
  set Q := restrictProg (m := n) P (initVals n)
  have hQlen : Q.steps.length + elimDrops n P.steps (initVals n) [] = P.steps.length :=
    restrictProg_len (m := n) P (initVals n)
  have hQcomp : Computes Q f := by
    intro x
    rw [restrictProg_eval P (initVals n) (initVals_valid n) (initVals_length n) id
      (fun y k => by simpa [runSteps] using initVals_eval n y k)]
    exact hm.1 x
  have hmin := hm.2 Q hQcomp
  omega

def shiftWire (cut w : ℕ) : ℕ := if w > cut then w - 1 else w

def shiftStep (cut : ℕ) (st : Step) : Step :=
  ⟨st.op, shiftWire cut st.a, st.fa, shiftWire cut st.b, st.fb⟩

theorem runSteps_delete_unused (n j : ℕ) (pre post : List Step) (st : Step)
    (hpre_len : pre.length = j)
    (hunused : ∀ s ∈ post, reads (n + j) s = false)
    (w0 : List Bool) (hw0 : w0.length = n) :
    ∀ w, w ≠ n + j →
      (runSteps (pre ++ st :: post) w0).getD w false =
      (runSteps (pre ++ post.map (shiftStep (n + j))) w0).getD (shiftWire (n + j) w) false := by
  have hbase : ∀ (p : List Step) (wo wd : List Bool),
      wo.length = wd.length + 1 →
      n + j < wo.length →
      (∀ w, w ≠ n + j → wo.getD w false = wd.getD (shiftWire (n + j) w) false) →
      (∀ s ∈ p, reads (n + j) s = false) →
      ∀ w, w ≠ n + j →
        (runSteps p wo).getD w false = (runSteps (p.map (shiftStep (n + j))) wd).getD (shiftWire (n + j) w) false := by
    intro p
    induction p with
    | nil =>
      intro wo wd _ _ hmatch _ w hw
      simpa [runSteps] using hmatch w hw
    | cons s p ih =>
      intro wo wd hlen hlt hmatch hun w hw
      have hs := hun s (by simp)
      have ha_ne : s.a ≠ n + j := by
        intro h; simp [reads, h] at hs
      have hb_ne : s.b ≠ n + j := by
        intro h; simp [reads, h] at hs
      have hsev : s.eval wo = (shiftStep (n + j) s).eval wd := by
        simp only [Step.eval, shiftStep, hmatch s.a ha_ne, hmatch s.b hb_ne]
      have hmatch' : ∀ u, u ≠ n + j →
          (wo ++ [s.eval wo]).getD u false = (wd ++ [(shiftStep (n + j) s).eval wd]).getD (shiftWire (n + j) u) false := by
        intro u hu
        by_cases h1 : u < wo.length
        · have h1' : shiftWire (n + j) u < wd.length := by
            unfold shiftWire; split_ifs <;> omega
          rw [List.getD_append _ _ _ _ h1, List.getD_append _ _ _ _ h1']
          exact hmatch u hu
        · by_cases h2 : u = wo.length
          · subst h2
            have hsh : shiftWire (n + j) wo.length = wd.length := by
              unfold shiftWire; split_ifs <;> omega
            rw [hsh, List.getD_append_right _ _ _ _ le_rfl, Nat.sub_self,
                List.getD_append_right _ _ _ _ le_rfl, Nat.sub_self]
            exact hsev
          · have hge : wd.length + 1 ≤ shiftWire (n + j) u := by
              unfold shiftWire; split_ifs <;> omega
            rw [List.getD_eq_default _ _ (by simp; omega), List.getD_eq_default _ _ (by simp; omega)]
      simp only [List.map_cons]
      change (runSteps p (wo ++ [s.eval wo])).getD w false =
        (runSteps (p.map (shiftStep (n + j))) (wd ++ [(shiftStep (n + j) s).eval wd])).getD (shiftWire (n + j) w) false
      exact ih _ _ (by simp [hlen]) (by simp; omega) hmatch' (fun s' hs' => hun s' (by simp [hs'])) w hw
  intro w hw
  rw [runSteps_append, runSteps_append]
  set wpre := runSteps pre w0
  have hwpre_len : wpre.length = n + j := by
    rw [runSteps_length, hw0, hpre_len]
  change (runSteps post (wpre ++ [st.eval wpre])).getD w false =
    (runSteps (post.map (shiftStep (n + j))) wpre).getD (shiftWire (n + j) w) false
  apply hbase post (wpre ++ [st.eval wpre]) wpre (by simp) (by simp [hwpre_len]) _ hunused w hw
  intro u hu
  by_cases h1 : u < n + j
  · have hsh : shiftWire (n + j) u = u := by unfold shiftWire; split_ifs <;> omega
    rw [hsh, List.getD_append _ _ _ _ (by omega)]
  · have hge1 : (wpre ++ [st.eval wpre]).length ≤ u := by simp [hwpre_len]; omega
    have hge2 : wpre.length ≤ shiftWire (n + j) u := by unfold shiftWire; split_ifs <;> omega
    rw [List.getD_eq_default _ _ hge1, List.getD_eq_default _ _ hge2]

theorem min_gate_used {n : ℕ} {P : UProg n} {f : (Fin n → Bool) → Bool} (hm : IsMin P f)
    (j : ℕ) (hj : j < P.steps.length) (hne : n + j ≠ P.out) :
    1 ≤ fanout P.steps (n + j) := by
  by_contra h0
  have hzero : fanout P.steps (n + j) = 0 := by omega
  have hall : ∀ s ∈ P.steps, reads (n + j) s = false := by
    intro s hs
    by_contra h
    have ht : reads (n + j) s = true := by cases eq : reads (n + j) s <;> simp_all
    have hpos : 0 < P.steps.countP (reads (n + j)) := List.countP_pos_iff.mpr ⟨s, hs, ht⟩
    unfold fanout at hzero; omega
  set pre := P.steps.take j
  set st := P.steps[j]
  set post := P.steps.drop (j + 1)
  have hsplit : P.steps = pre ++ st :: post :=
    (List.take_append_drop j P.steps).symm.trans (by congr 1; exact List.drop_eq_getElem_cons hj)
  have hpre_len : pre.length = j := List.length_take_of_le (by omega)
  have hwf := min_wf hm
  set Q : UProg n := ⟨pre ++ post.map (shiftStep (n + j)), shiftWire (n + j) P.out, P.outFlip⟩
  have hQcomp : Computes Q f := by
    intro x
    dsimp [UProg.eval, Q]
    have hdel := runSteps_delete_unused n j pre post st hpre_len
      (fun s hs => hall s (by rw [hsplit]; simp [hs]))
      (List.ofFn x) (List.length_ofFn) P.out hne.symm
    rw [← hsplit] at hdel
    rw [← hdel]
    exact hm.1 x
  have hQlen : Q.steps.length < P.steps.length := by
    dsimp [Q]; simp only [List.length_append, List.length_map, hpre_len, post, List.length_drop]
    omega
  have hmin := hm.2 Q hQcomp
  omega

theorem min_out_ge {n : ℕ} {P : UProg n} {f : (Fin n → Bool) → Bool} (hm : IsMin P f)
    (hpos : 1 ≤ P.steps.length) : n ≤ P.out ∧ P.out < n + P.steps.length := by
  constructor
  · by_contra hlt
    set Q : UProg n := ⟨[], P.out, P.outFlip⟩
    have hQcomp : Computes Q f := by
      intro x
      dsimp [UProg.eval, Q]
      obtain ⟨t, ht, _⟩ := runSteps_prefix P.steps (List.ofFn x)
      have h1 := hm.1 x
      dsimp [UProg.eval] at h1
      rw [ht, List.getD_append _ _ _ _ (by simp; omega)] at h1
      simpa [runSteps] using h1
    have hmin : P.steps.length ≤ Q.steps.length := hm.2 Q hQcomp
    change P.steps.length ≤ 0 at hmin; omega
  · by_contra hge
    set Q : UProg n := ⟨[], n, P.outFlip⟩
    have hQcomp : Computes Q f := by
      intro x
      dsimp [UProg.eval, Q]
      have h1 := hm.1 x
      dsimp [UProg.eval] at h1
      have hlen : (runSteps P.steps (List.ofFn x)).length = n + P.steps.length := by
        rw [runSteps_length, List.length_ofFn]
      rw [List.getD_eq_default _ _ (by omega)] at h1
      rw [List.getD_eq_default _ _ (by simp [runSteps])]
      exact h1
    have hmin : P.steps.length ≤ Q.steps.length := hm.2 Q hQcomp
    change P.steps.length ≤ 0 at hmin; omega

theorem runSteps_agree_away (w : ℕ) (gs : List Step)
    (hun : ∀ s ∈ gs, reads w s = false)
    (a b : List Bool) (hlen : a.length = b.length)
    (hag : ∀ k, k ≠ w → a.getD k false = b.getD k false) :
    ∀ k, k ≠ w → (runSteps gs a).getD k false = (runSteps gs b).getD k false := by
  induction gs generalizing a b with
  | nil => exact hag
  | cons s gs ih =>
    have hs := hun s (by simp)
    have ha_ne : s.a ≠ w := by intro h; simp [reads, h] at hs
    have hb_ne : s.b ≠ w := by intro h; simp [reads, h] at hs
    have hev : s.eval a = s.eval b := by
      unfold Step.eval
      rw [hag s.a ha_ne, hag s.b hb_ne]
    apply ih (fun s' hs' => hun s' (by simp [hs'])) (a ++ [s.eval a]) (b ++ [s.eval b]) (by simp [hlen])
    intro k hk
    by_cases h1 : k < a.length
    · rw [List.getD_append _ _ _ _ h1, List.getD_append _ _ _ _ (by omega)]
      exact hag k hk
    · by_cases h2 : k = a.length
      · subst h2
        rw [List.getD_append_right _ _ _ _ le_rfl, Nat.sub_self,
            List.getD_append_right _ _ _ _ (by omega), ← hlen, Nat.sub_self]
        exact hev
      · rw [List.getD_eq_default _ _ (by simp; omega), List.getD_eq_default _ _ (by simp; omega)]

theorem min_ess_used {n : ℕ} {P : UProg n} {f : (Fin n → Bool) → Bool} (hm : IsMin P f)
    (hpos : 1 ≤ P.steps.length) (i : Fin n) (hi : i ∈ Ess f) :
    1 ≤ fanout P.steps i.val := by
  by_contra h0
  have hzero : fanout P.steps i.val = 0 := by omega
  have hall : ∀ s ∈ P.steps, reads i.val s = false := by
    intro s hs
    by_contra h
    have ht : reads i.val s = true := by cases eq : reads i.val s <;> simp_all
    have hpos' : 0 < P.steps.countP (reads i.val) := List.countP_pos_iff.mpr ⟨s, hs, ht⟩
    unfold fanout at hzero; omega
  have hout := (min_out_ge hm hpos).1
  have hne : P.out ≠ i.val := by omega
  have hind : Ind i f := by
    intro x
    unfold rs
    rw [← hm.1 (Function.update x i false), ← hm.1 (Function.update x i true)]
    dsimp [UProg.eval]
    congr 1
    apply runSteps_agree_away i.val P.steps hall (List.ofFn (Function.update x i false))
      (List.ofFn (Function.update x i true)) (by simp) _ P.out hne
    intro k hk
    by_cases hkn : k < n
    · have hl : ∀ g : Fin n → Bool, (List.ofFn g).getD k false = g ⟨k, hkn⟩ := by
        intro g; rw [List.getD_eq_getElem _ _ (by simp [hkn]), List.getElem_ofFn]
      rw [hl, hl]
      have hki : (⟨k, hkn⟩ : Fin n) ≠ i := by intro heq; apply hk; exact congrArg Fin.val heq
      simp [Function.update, hki]
    · rw [List.getD_eq_default _ _ (by simp; omega), List.getD_eq_default _ _ (by simp; omega)]
  simp [Ess] at hi
  exact hi hind

theorem fanout_sum_wf (n : ℕ) (gs : List Step) (hwf : StepsWF n gs) :
    ∑ w ∈ Finset.range (n + gs.length), fanout gs w = 2 * gs.length := by
  have hstep : ∀ (m : ℕ) (ps : List Step),
      (∀ s ∈ ps, s.a < m ∧ s.b < m ∧ s.a ≠ s.b) →
      ∑ w ∈ Finset.range m, ps.countP (reads w) = 2 * ps.length := by
    intro m ps
    induction ps with
    | nil => intro _; simp
    | cons s ps ih =>
      intro hps
      have hs := hps s (by simp)
      have hrest := ih (fun s' hs' => hps s' (by simp [hs']))
      have hsplit : ∑ w ∈ Finset.range m, (s :: ps).countP (reads w) =
          (∑ w ∈ Finset.range m, if reads w s then 1 else 0) + ∑ w ∈ Finset.range m, ps.countP (reads w) := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun w _ => ?_
        simp [List.countP_cons]; omega
      rw [hsplit, hrest]
      have htwo : ∑ w ∈ Finset.range m, (if reads w s then 1 else 0) = 2 := by
        have hpred : ∀ w ∈ Finset.range m,
            (if reads w s then 1 else 0) = (if w = s.a then 1 else 0) + (if w = s.b then 1 else 0) := by
          intro w _
          by_cases ha : w = s.a
          · subst ha; have hb : s.a ≠ s.b := hs.2.2; simp [reads, hb]
          · by_cases hb : w = s.b
            · subst hb; simp [reads, ha]
            · simp [reads, ha, hb, Ne.symm ha, Ne.symm hb]
        rw [Finset.sum_congr rfl hpred, Finset.sum_add_distrib]
        simp [Finset.mem_range, hs.1, hs.2.1]
      rw [htwo, List.length_cons]; omega
  apply hstep (n + gs.length) gs
  intro s hs
  obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hs
  have hw := hwf j hj
  exact ⟨by omega, by omega, hw.2.2⟩

theorem extra_fanout_bound {n : ℕ} {P : UProg n} {f : (Fin n → Bool) → Bool}
    (hm : IsMin P f) (hpos : 1 ≤ P.steps.length) :
    (Ess f).card + (P.steps.length - 1) +
      (∑ i ∈ Ess f, (fanout P.steps i.val - 1)) +
      (∑ j ∈ (Finset.range P.steps.length).erase (P.out - n), (fanout P.steps (n + j) - 1))
    ≤ 2 * P.steps.length := by
  have hwf := min_wf hm
  have hout := min_out_ge hm hpos
  have hsum := fanout_sum_wf n P.steps hwf
  set S1 : Finset ℕ := (Ess f).image Fin.val
  set S2 : Finset ℕ := ((Finset.range P.steps.length).erase (P.out - n)).image (fun j => n + j)
  have hdisj : Disjoint S1 S2 := by
    rw [Finset.disjoint_left]
    intro w hw1 hw2
    simp only [S1, S2, Finset.mem_image] at hw1 hw2
    rcases hw1 with ⟨i, _, rfl⟩
    rcases hw2 with ⟨j, _, hj⟩
    omega
  have hsub : S1 ∪ S2 ⊆ Finset.range (n + P.steps.length) := by
    intro w hw
    simp only [Finset.mem_union, S1, S2, Finset.mem_image, Finset.mem_range, Finset.mem_erase] at hw ⊢
    rcases hw with ⟨i, _, rfl⟩ | ⟨j, ⟨_, hj⟩, rfl⟩ <;> omega
  have hle : ∑ w ∈ S1 ∪ S2, fanout P.steps w ≤ 2 * P.steps.length := by
    rw [← hsum]
    exact Finset.sum_le_sum_of_subset hsub
  rw [Finset.sum_union hdisj] at hle
  have hs1 : ∑ w ∈ S1, fanout P.steps w = (Ess f).card + ∑ i ∈ Ess f, (fanout P.steps i.val - 1) := by
    rw [Finset.sum_image (fun a _ b _ h => Fin.ext h)]
    have h1 : ∀ i ∈ Ess f, fanout P.steps i.val = 1 + (fanout P.steps i.val - 1) := by
      intro i hi
      have := min_ess_used hm hpos i hi
      omega
    rw [Finset.sum_congr rfl h1, Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul, mul_one]
  have hs2 : ∑ w ∈ S2, fanout P.steps w =
      (P.steps.length - 1) + ∑ j ∈ (Finset.range P.steps.length).erase (P.out - n), (fanout P.steps (n + j) - 1) := by
    rw [Finset.sum_image (fun a _ b _ h => by omega)]
    have h2 : ∀ j ∈ (Finset.range P.steps.length).erase (P.out - n),
        fanout P.steps (n + j) = 1 + (fanout P.steps (n + j) - 1) := by
      intro j hj
      simp only [Finset.mem_erase, Finset.mem_range] at hj
      have hne : n + j ≠ P.out := by omega
      have := min_gate_used hm j hj.2 hne
      omega
    rw [Finset.sum_congr rfl h2, Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul, mul_one]
    have hmem : P.out - n ∈ Finset.range P.steps.length := by
      simp only [Finset.mem_range]; omega
    rw [Finset.card_erase_of_mem hmem, Finset.card_range]
  omega

theorem deps_lb {n : ℕ} {f : (Fin n → Bool) → Bool} {k : ℕ} (h : HasUProg n f k) :
    (Ess f).card ≤ k + 1 := by
  obtain ⟨P, hPlen, hmin⟩ := exists_min h
  by_cases hpos : 1 ≤ P.steps.length
  · have hb := extra_fanout_bound hmin hpos
    omega
  · have h0 : P.steps.length = 0 := by omega

    have hle1 : (Ess f).card ≤ 1 := by
      have hsub : Ess f ⊆ Finset.univ.filter (fun i : Fin n => i.val = P.out) := by
        intro i hi
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        by_contra hne
        simp only [Ess, Finset.mem_filter, Finset.mem_univ, true_and] at hi
        apply hi
        intro x
        unfold rs
        rw [← hmin.1 (Function.update x i false), ← hmin.1 (Function.update x i true)]
        dsimp [UProg.eval]
        have hlen0 : P.steps = [] := List.eq_nil_of_length_eq_zero h0
        simp only [hlen0, runSteps, List.foldl_nil]
        congr 1
        by_cases hpo : P.out < n
        · have hl : ∀ g : Fin n → Bool, (List.ofFn g).getD P.out false = g ⟨P.out, hpo⟩ := by
            intro g; rw [List.getD_eq_getElem _ _ (by simp [hpo]), List.getElem_ofFn]
          rw [hl, hl]
          have hne' : (⟨P.out, hpo⟩ : Fin n) ≠ i := by intro heq; apply hne; exact (congrArg Fin.val heq).symm
          simp [Function.update, hne']
        · rw [List.getD_eq_default _ _ (by simp; omega), List.getD_eq_default _ _ (by simp; omega)]
      have hcard : (Finset.univ.filter (fun i : Fin n => i.val = P.out)).card ≤ 1 := by
        refine Finset.card_le_one.mpr ?_
        intro a ha b hb
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha hb
        exact Fin.ext (ha.trans hb.symm)
      exact (Finset.card_le_card hsub).trans hcard
    omega

def Val.isCst : Val → Bool
  | .cst _ => true
  | .wire _ _ => false

def isDropped (V : List Val) (st : Step) : Bool :=
  (elimStep 0 V st).1.isNone

theorem simpBin_isNone_indep (m1 m2 : ℕ) (op : Bool) (va vb : Val) :
    (simpBin m1 op va vb).1.isNone = (simpBin m2 op va vb).1.isNone := by
  cases va with
  | cst ca => rfl
  | wire ia fia =>
    cases vb with
    | cst cb => rfl
    | wire ib fib =>
      dsimp [simpBin]
      by_cases h1 : ia = ib <;> by_cases h2 : fia = fib <;> simp [h1, h2]

theorem elimList_append (m : ℕ) (gs1 gs2 : List Step) (vals : List Val) (acc : List Step) :
    elimList m (gs1 ++ gs2) vals acc =
      elimList m gs2 (elimList m gs1 vals acc).1 (elimList m gs1 vals acc).2 := by
  induction gs1 generalizing vals acc with
  | nil => rfl
  | cons s gs1 ih =>
    simp only [List.cons_append, elimList]
    exact ih _ _

theorem elimList_getD_lt (m : ℕ) (gs : List Step) (vals : List Val) (acc : List Step)
    (k : ℕ) (hk : k < vals.length) :
    (elimList m gs vals acc).1.getD k (.cst false) = vals.getD k (.cst false) := by
  obtain ⟨t, ht, _⟩ := elimList_vals_prefix m gs vals acc
  rw [ht, List.getD_append _ _ _ _ hk]

theorem elimDrops_eq_countP_aux (m : ℕ) (gs : List Step) (vals : List Val) (acc : List Step)
    (hwf : ∀ j (hj : j < gs.length), gs[j].a < vals.length + j ∧ gs[j].b < vals.length + j) :
    elimDrops m gs vals acc = gs.countP (isDropped (elimList m gs vals acc).1) := by
  induction gs generalizing vals acc with
  | nil => simp [elimDrops]
  | cons st gs ih =>
    have h0 := hwf 0 (by simp)
    simp only [List.getElem_cons_zero, Nat.add_zero] at h0
    set sr := elimStep (m + acc.length) vals st
    set V := (elimList m gs (vals ++ [sr.2]) (acc ++ sr.1.toList)).1
    have hwf' : ∀ j (hj : j < gs.length),
        gs[j].a < (vals ++ [sr.2]).length + j ∧ gs[j].b < (vals ++ [sr.2]).length + j := by
      intro j hj
      have hj' := hwf (j + 1) (by simp; omega)
      simp only [List.getElem_cons_succ, List.length_append, List.length_singleton] at hj' ⊢
      exact ⟨by omega, by omega⟩
    have hrec := ih (vals ++ [sr.2]) (acc ++ sr.1.toList) hwf'
    have hva : vals.getD st.a (.cst false) = V.getD st.a (.cst false) := by
      have h1 := elimList_getD_lt m gs (vals ++ [sr.2]) (acc ++ sr.1.toList) st.a (by simp; omega)
      rw [List.getD_append _ _ _ _ h0.1] at h1
      exact h1.symm
    have hvb : vals.getD st.b (.cst false) = V.getD st.b (.cst false) := by
      have h1 := elimList_getD_lt m gs (vals ++ [sr.2]) (acc ++ sr.1.toList) st.b (by simp; omega)
      rw [List.getD_append _ _ _ _ h0.2] at h1
      exact h1.symm
    have hdrop : sr.1.isNone = isDropped V st := by
      simp only [sr, isDropped, elimStep, hva, hvb]
      exact simpBin_isNone_indep (m + acc.length) 0 st.op _ _
    change (if sr.1.isNone then 1 else 0) + elimDrops m gs (vals ++ [sr.2]) (acc ++ sr.1.toList) =
      (st :: gs).countP (isDropped V)
    rw [hrec, hdrop, List.countP_cons]
    dsimp only [V]
    split_ifs <;> omega

theorem elimDrops_eq_countP {n m : ℕ} (gs : List Step) (init : List Val)
    (hlen : init.length = n) (hwf : StepsWF n gs) :
    elimDrops m gs init [] = gs.countP (isDropped (elimList m gs init []).1) := by
  apply elimDrops_eq_countP_aux m gs init []
  intro j hj
  have h := hwf j hj
  exact ⟨by omega, by omega⟩

theorem elimList_val_at {n m : ℕ} (gs : List Step) (init : List Val)
    (hlen : init.length = n) (hwf : StepsWF n gs) (j : ℕ) (hj : j < gs.length) :
    ∃ k : ℕ, m ≤ k ∧
      (elimList m gs init []).1.getD (n + j) (.cst false) =
        (elimStep k (elimList m gs init []).1 gs[j]).2 ∧
      (isDropped (elimList m gs init []).1 gs[j] = false →
        (elimList m gs init []).1.getD (n + j) (.cst false) = .wire k false) := by
  set pre := gs.take j
  set st := gs[j]
  set post := gs.drop (j + 1)
  have hsplit : gs = pre ++ st :: post :=
    (List.take_append_drop j gs).symm.trans (by congr 1; exact List.drop_eq_getElem_cons hj)
  have hpre_len : pre.length = j := List.length_take_of_le (by omega)
  set rpre := elimList m pre init []
  have hrpre_len : rpre.1.length = n + j := by
    obtain ⟨t, ht, hl⟩ := elimList_vals_prefix m pre init []
    rw [ht, List.length_append, hlen, hl, hpre_len]
  set k := m + rpre.2.length
  set sr := elimStep k rpre.1 st
  have hV_eq : (elimList m gs init []).1 = (elimList m post (rpre.1 ++ [sr.2]) (rpre.2 ++ sr.1.toList)).1 := by
    conv_lhs => rw [hsplit, elimList_append]
    rfl
  have hget_lt : ∀ w < n + j, rpre.1.getD w (.cst false) = (elimList m gs init []).1.getD w (.cst false) := by
    intro w hw
    rw [hV_eq]
    have h1 := elimList_getD_lt m post (rpre.1 ++ [sr.2]) (rpre.2 ++ sr.1.toList) w (by simp [hrpre_len]; omega)
    rw [List.getD_append _ _ _ _ (by omega)] at h1
    exact h1.symm
  have hst_wf := hwf j hj
  have hva : rpre.1.getD st.a (.cst false) = (elimList m gs init []).1.getD st.a (.cst false) :=
    hget_lt st.a hst_wf.1
  have hvb : rpre.1.getD st.b (.cst false) = (elimList m gs init []).1.getD st.b (.cst false) :=
    hget_lt st.b hst_wf.2.1
  have hsr_eq : sr = elimStep k (elimList m gs init []).1 st := by
    simp only [sr, elimStep, hva, hvb]
  have hnj : (elimList m gs init []).1.getD (n + j) (.cst false) = sr.2 := by
    rw [hV_eq]
    have h1 := elimList_getD_lt m post (rpre.1 ++ [sr.2]) (rpre.2 ++ sr.1.toList) (n + j) (by simp [hrpre_len])
    rw [h1, List.getD_append_right _ _ _ _ (by omega), hrpre_len, Nat.sub_self]
    rfl
  refine ⟨k, Nat.le_add_right m _, by rw [hnj, hsr_eq], ?_⟩
  intro hnd
  rw [hnj, hsr_eq]
  have hnd' : (elimStep k (elimList m gs init []).1 st).1.isNone = false := by
    rw [← hnd]; unfold isDropped elimStep; exact simpBin_isNone_indep k 0 st.op _ _
  unfold elimStep at hnd' ⊢
  generalize ((elimList m gs init []).1.getD st.a (.cst false)).xorFlip st.fa = va at hnd' ⊢
  generalize ((elimList m gs init []).1.getD st.b (.cst false)).xorFlip st.fb = vb at hnd' ⊢
  cases va <;> cases vb <;> (simp only [simpBin] at hnd' ⊢; split_ifs at hnd' ⊢ <;> simp at hnd' ⊢)

theorem isDropped_of_cst_a (V : List Val) (st : Step) (c : Bool)
    (h : V.getD st.a (.cst false) = .cst c) : isDropped V st = true := by
  unfold isDropped
  rw [elimStep_none_of_cst_a 0 V st c h]; rfl

theorem isDropped_of_cst_b (V : List Val) (st : Step) (c : Bool)
    (h : V.getD st.b (.cst false) = .cst c) : isDropped V st = true := by
  unfold isDropped
  rw [elimStep_none_of_cst_b 0 V st c h]; rfl

theorem isDropped_of_reads_cst (V : List Val) (st : Step) (w : ℕ)
    (hr : reads w st = true) (hc : (V.getD w (.cst false)).isCst = true) :
    isDropped V st = true := by
  cases hv : V.getD w (.cst false) with
  | wire _ _ => rw [hv] at hc; simp [Val.isCst] at hc
  | cst c =>
    simp only [reads, Bool.or_eq_true, beq_iff_eq] at hr
    rcases hr with ha | hb
    · exact isDropped_of_cst_a V st c (by rw [ha, hv])
    · exact isDropped_of_cst_b V st c (by rw [hb, hv])

theorem isCst_of_not_dropped_false {n m : ℕ} (gs : List Step) (init : List Val)
    (hlen : init.length = n) (hwf : StepsWF n gs) (j : ℕ) (hj : j < gs.length)
    (hc : ((elimList m gs init []).1.getD (n + j) (.cst false)).isCst = true) :
    isDropped (elimList m gs init []).1 gs[j] = true := by
  by_contra hnd
  have hnd' : isDropped (elimList m gs init []).1 gs[j] = false := by
    cases eq : isDropped (elimList m gs init []).1 gs[j] <;> simp_all
  obtain ⟨k, _, _, hwire⟩ := elimList_val_at gs init hlen hwf j hj
  rw [hwire hnd'] at hc
  simp [Val.isCst] at hc

theorem list_countP_eq_fin_card {α : Type*} (l : List α) (p : α → Bool) :
    l.countP p = (Finset.univ.filter fun j : Fin l.length => p (l.get j)).card := by
  induction l with
  | nil => simp
  | cons x xs ih =>
    rw [List.countP_cons, ih]
    have hsplit : (Finset.univ.filter fun j : Fin (x :: xs).length => p ((x :: xs).get j)) =
        (if p x then {0} else ∅) ∪
          (Finset.univ.filter fun j : Fin xs.length => p (xs.get j)).image Fin.succ := by
      ext j
      refine Fin.cases ?_ ?_ j
      · cases h : p x <;> simp [h]
      · intro k
        cases p x <;> simp [Fin.succ_ne_zero]
    rw [hsplit, Finset.card_union_of_disjoint, Finset.card_image_of_injective _ (Fin.succ_injective _)]
    · split_ifs <;> simp [Nat.add_comm]
    · rw [Finset.disjoint_left]
      intro a ha hb
      simp only [Finset.mem_image] at hb
      rcases hb with ⟨k, _, rfl⟩
      split_ifs at ha <;> simp [Fin.succ_ne_zero] at ha

theorem countP_ge_card_of_subset {α : Type*} (l : List α) (p : α → Bool)
    (S : Finset (Fin l.length)) (hS : ∀ j ∈ S, p (l.get j) = true) :
    S.card ≤ l.countP p := by
  rw [list_countP_eq_fin_card]
  exact Finset.card_le_card (fun j hj => by simpa using hS j hj)

theorem min_out_eq_last {n : ℕ} {P : UProg n} {f : (Fin n → Bool) → Bool}
    (hm : IsMin P f) (hpos : 1 ≤ P.steps.length) :
    P.out = n + (P.steps.length - 1) := by
  by_contra hne
  have hwf := min_wf hm
  have hfan : 1 ≤ fanout P.steps (n + (P.steps.length - 1)) :=
    min_gate_used hm (P.steps.length - 1) (by omega) (Ne.symm hne)
  have hzero : fanout P.steps (n + (P.steps.length - 1)) = 0 := by
    unfold fanout
    rw [List.countP_eq_zero]
    intro s hs
    obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hs
    have hw := hwf j hj
    simp only [reads, Bool.or_eq_true, beq_iff_eq]
    omega
  omega

def restrictOneInit (n : ℕ) (i : Fin n) (b : Bool) : List Val :=
  (List.range n).map fun k => if k = i.val then .cst b else .wire k false

theorem restrictOneInit_length (n : ℕ) (i : Fin n) (b : Bool) :
    (restrictOneInit n i b).length = n := by simp [restrictOneInit]

theorem restrictOneInit_valid (n : ℕ) (i : Fin n) (b : Bool) :
    ∀ v ∈ restrictOneInit n i b, v.Valid (n + 0) := by
  intro v hv
  simp only [restrictOneInit, List.mem_map, List.mem_range] at hv
  rcases hv with ⟨k, hk, rfl⟩
  split_ifs <;> simp [Val.Valid, hk]

theorem restrictOneInit_getD (n : ℕ) (i : Fin n) (b : Bool) (k : ℕ) (hk : k < n) :
    (restrictOneInit n i b).getD k (.cst false) = if k = i.val then .cst b else .wire k false := by
  rw [List.getD_eq_getElem _ _ (by simp [restrictOneInit, hk])]
  simp [restrictOneInit]

theorem restrictOne_computes {n : ℕ} {P : UProg n} {f : (Fin n → Bool) → Bool}
    (hc : Computes P f) (i : Fin n) (b : Bool) :
    Computes (restrictProg (m := n) P (restrictOneInit n i b)) (rs i b f) := by
  intro x
  rw [restrictProg_eval P (restrictOneInit n i b) (restrictOneInit_valid n i b)
    (restrictOneInit_length n i b) (fun y => Function.update y i b)]
  · exact hc (Function.update x i b)
  · intro y k
    by_cases hk : k < n
    · rw [List.getD_eq_getElem _ _ (by simp [hk]), List.getElem_ofFn, restrictOneInit_getD n i b k hk]
      by_cases hki : k = i.val
      · simp [hki, Val.eval]
      · have hfin : (⟨k, hk⟩ : Fin n) ≠ i := fun h => hki (congrArg Fin.val h)
        simp only [hki, ↓reduceIte, Function.update, hfin, dite_false, Val.eval, Bool.xor_false]
        rw [List.getD_eq_getElem _ _ (by simp [hk]), List.getElem_ofFn]
    · rw [List.getD_eq_default _ _ (by simp; omega),
          List.getD_eq_default _ _ (by simp [restrictOneInit]; omega)]
      rfl

theorem restrict_one_drops_fanout {n : ℕ} {P : UProg n} {f : (Fin n → Bool) → Bool}
    (hc : Computes P f) (hwf : StepsWF n P.steps) (i : Fin n) (b : Bool) :
    fanout P.steps i.val ≤ elimDrops n P.steps (restrictOneInit n i b) [] ∧
    HasUProg n (rs i b f) (P.steps.length - fanout P.steps i.val) := by
  set init := restrictOneInit n i b
  set V := (elimList n P.steps init []).1
  have hvi : V.getD i.val (.cst false) = .cst b := by
    rw [elimList_getD_lt n P.steps init [] i.val (by simp [init, restrictOneInit, i.isLt])]
    rw [restrictOneInit_getD n i b i.val i.isLt]
    simp
  have hge : fanout P.steps i.val ≤ elimDrops n P.steps init [] := by
    rw [elimDrops_eq_countP P.steps init (restrictOneInit_length n i b) hwf]
    unfold fanout
    rw [list_countP_eq_fin_card, list_countP_eq_fin_card]
    refine Finset.card_le_card ?_
    intro j hj
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
    exact isDropped_of_reads_cst V (P.steps.get j) i.val hj (by rw [hvi]; rfl)
  refine ⟨hge, restrictProg (m := n) P init, ?_, restrictOne_computes hc i b⟩
  have hlen := restrictProg_len (m := n) P init
  omega

theorem min_reads_ess {n : ℕ} {P : UProg n} {f : (Fin n → Bool) → Bool}
    (hm : IsMin P f) (i : Fin n) (hfan : 1 ≤ fanout P.steps i.val) :
    i ∈ Ess f := by
  by_contra hni
  simp only [Ess, Finset.mem_filter, Finset.mem_univ, true_and, not_not] at hni
  have hrs : rs i false f = f := by
    funext x
    by_cases hx : x i = false
    · unfold rs; congr 1; funext k
      by_cases hki : k = i
      · subst hki; simp [hx]
      · simp [Function.update, hki]
    · have hxt : x i = true := by cases eq : x i <;> simp_all
      have := hni x
      rw [this]; unfold rs; congr 1; funext k
      by_cases hki : k = i
      · subst hki; simp [hxt]
      · simp [Function.update, hki]
  obtain ⟨Q, hQlen, hQcomp⟩ := (restrict_one_drops_fanout hm.1 (min_wf hm) i false).2
  rw [hrs] at hQcomp
  have hmin := hm.2 Q hQcomp
  have hle_len : fanout P.steps i.val ≤ P.steps.length := List.countP_le_length
  omega

theorem runSteps_agree_outside (bad : ℕ → Prop) (gs : List Step)
    (hun : ∀ s ∈ gs, ¬ bad s.a ∧ ¬ bad s.b)
    (a b : List Bool) (hlen : a.length = b.length)
    (hag : ∀ k, ¬ bad k → a.getD k false = b.getD k false) :
    ∀ k, ¬ bad k → (runSteps gs a).getD k false = (runSteps gs b).getD k false := by
  induction gs generalizing a b with
  | nil => exact hag
  | cons s gs ih =>
    have hs := hun s (by simp)
    have hev : s.eval a = s.eval b := by
      unfold Step.eval
      rw [hag s.a hs.1, hag s.b hs.2]
    apply ih (fun s' hs' => hun s' (by simp [hs'])) (a ++ [s.eval a]) (b ++ [s.eval b]) (by simp [hlen])
    intro k hk
    by_cases h1 : k < a.length
    · rw [List.getD_append _ _ _ _ h1, List.getD_append _ _ _ _ (by omega)]
      exact hag k hk
    · by_cases h2 : k = a.length
      · subst h2
        rw [List.getD_append_right _ _ _ _ le_rfl, Nat.sub_self,
            List.getD_append_right _ _ _ _ (by omega), ← hlen, Nat.sub_self]
        exact hev
      · rw [List.getD_eq_default _ _ (by simp; omega), List.getD_eq_default _ _ (by simp; omega)]

theorem no_single_shared_gate_of_3cofactors {n : ℕ} {P : UProg n} {f : (Fin n → Bool) → Bool}
    (hm : IsMin P f) (hpos : 1 ≤ P.steps.length)
    (i j : Fin n) (hij : i ≠ j) (h3 : Has3Cofactors f i j)
    (g : ℕ) (hg : g < P.steps.length)
    (hri : reads i.val P.steps[g] = true) (hrj : reads j.val P.steps[g] = true) :
    2 ≤ fanout P.steps i.val ∨ 2 ≤ fanout P.steps j.val := by
  by_contra hboth
  push Not at hboth
  have hwf := min_wf hm
  have hfi1 : fanout P.steps i.val = 1 := by
    have hpos_i : 1 ≤ fanout P.steps i.val := by
      unfold fanout; rw [list_countP_eq_fin_card]
      exact Finset.one_le_card.mpr ⟨⟨g, hg⟩, by simp [hri]⟩
    omega
  have hfj1 : fanout P.steps j.val = 1 := by
    have hpos_j : 1 ≤ fanout P.steps j.val := by
      unfold fanout; rw [list_countP_eq_fin_card]
      exact Finset.one_le_card.mpr ⟨⟨g, hg⟩, by simp [hrj]⟩
    omega
  set pre := P.steps.take g
  set st := P.steps[g]
  set post := P.steps.drop (g + 1)
  have hsplit : P.steps = pre ++ st :: post :=
    (List.take_append_drop g P.steps).symm.trans (by congr 1; exact List.drop_eq_getElem_cons hg)
  have hno_other : ∀ s ∈ pre ++ post, reads i.val s = false ∧ reads j.val s = false := by
    have hcount_split : ∀ w, fanout P.steps w = (if reads w st then 1 else 0) + (pre ++ post).countP (reads w) := by
      intro w; unfold fanout
      conv_lhs => rw [hsplit]
      simp [List.countP_append, List.countP_cons]; omega
    have hi0 : (pre ++ post).countP (reads i.val) = 0 := by
      have h1 := hcount_split i.val
      have hri' : reads i.val st = true := hri
      rw [hfi1, hri'] at h1; simp only [↓reduceIte] at h1; omega
    have hj0 : (pre ++ post).countP (reads j.val) = 0 := by
      have h1 := hcount_split j.val
      have hrj' : reads j.val st = true := hrj
      rw [hfj1, hrj'] at h1; simp only [↓reduceIte] at h1; omega
    intro s hs
    exact ⟨by cases eq : reads i.val s; rfl; exfalso; exact List.countP_eq_zero.mp hi0 s hs eq,
           by cases eq : reads j.val s; rfl; exfalso; exact List.countP_eq_zero.mp hj0 s hs eq⟩

  have hst_ab : (st.a = i.val ∧ st.b = j.val) ∨ (st.a = j.val ∧ st.b = i.val) := by
    have hne := (hwf g hg).2.2
    simp only [reads, Bool.or_eq_true, beq_iff_eq] at hri hrj
    rcases hri with ha | hb <;> rcases hrj with ha' | hb'
    · exfalso; exact hij (Fin.ext (ha.symm.trans ha'))
    · exact Or.inl ⟨ha, hb'⟩
    · exact Or.inr ⟨ha', hb⟩
    · exfalso; exact hij (Fin.ext (hb.symm.trans hb'))
  let gval (a b : Bool) : Bool :=
    evalBin st.op ((if st.a == i.val then a else b) ^^ st.fa) ((if st.b == i.val then a else b) ^^ st.fb)
  have hout := (min_out_ge hm hpos).1
  have hsame : ∀ (p q : Bool × Bool), gval p.1 p.2 = gval q.1 q.2 →
      (fun x => f (Function.update (Function.update x i p.1) j p.2)) =
      (fun x => f (Function.update (Function.update x i q.1) j q.2)) := by
    intro p q hpq
    funext x
    set xp := Function.update (Function.update x i p.1) j p.2
    set xq := Function.update (Function.update x i q.1) j q.2
    rw [← hm.1 xp, ← hm.1 xq]
    dsimp [UProg.eval]
    congr 1
    rw [hsplit, runSteps_append, runSteps_append]
    set bad : ℕ → Prop := fun k => k = i.val ∨ k = j.val
    have hbad_pre : ∀ s ∈ pre, ¬ bad s.a ∧ ¬ bad s.b := by
      intro s hs
      have hno := hno_other s (List.mem_append_left post hs)
      simp only [reads, Bool.or_eq_false_iff, beq_eq_false_iff_ne] at hno
      exact ⟨fun h => h.elim hno.1.1 hno.2.1, fun h => h.elim hno.1.2 hno.2.2⟩
    have hbad_post : ∀ s ∈ post, ¬ bad s.a ∧ ¬ bad s.b := by
      intro s hs
      have hno := hno_other s (List.mem_append_right pre hs)
      simp only [reads, Bool.or_eq_false_iff, beq_eq_false_iff_ne] at hno
      exact ⟨fun h => h.elim hno.1.1 hno.2.1, fun h => h.elim hno.1.2 hno.2.2⟩
    have hinit : ∀ k, ¬ bad k → (List.ofFn xp).getD k false = (List.ofFn xq).getD k false := by
      intro k hk
      by_cases hkn : k < n
      · rw [List.getD_eq_getElem _ _ (by simp [hkn]), List.getElem_ofFn,
            List.getD_eq_getElem _ _ (by simp [hkn]), List.getElem_ofFn]
        have hki : (⟨k, hkn⟩ : Fin n) ≠ i := fun h => hk (Or.inl (congrArg Fin.val h))
        have hkj : (⟨k, hkn⟩ : Fin n) ≠ j := fun h => hk (Or.inr (congrArg Fin.val h))
        simp [xp, xq, Function.update, hki, hkj]
      · rw [List.getD_eq_default _ _ (by simp; omega), List.getD_eq_default _ _ (by simp; omega)]
    have hpre_ag := runSteps_agree_outside bad pre hbad_pre (List.ofFn xp) (List.ofFn xq) (by simp) hinit
    set wp := runSteps pre (List.ofFn xp)
    set wq := runSteps pre (List.ofFn xq)
    have hget_in : ∀ (y : Fin n → Bool) (k : Fin n),
        (runSteps pre (List.ofFn y)).getD k.val false = y k := by
      intro y k
      obtain ⟨t, ht, _⟩ := runSteps_prefix pre (List.ofFn y)
      rw [ht, List.getD_append _ _ _ _ (by simp [k.isLt]), List.getD_eq_getElem _ _ (by simp [k.isLt]), List.getElem_ofFn]
    have hst_ev : ∀ (r : Bool × Bool),
        st.eval (runSteps pre (List.ofFn (Function.update (Function.update x i r.1) j r.2))) = gval r.1 r.2 := by
      intro r
      unfold Step.eval
      dsimp only [gval]
      rcases hst_ab with ⟨ha, hb⟩ | ⟨ha, hb⟩
      · have hne : j.val ≠ i.val := fun h => hij (Fin.ext h.symm)
        rw [ha, hb, hget_in _ i, hget_in _ j]
        simp [Function.update, hij, hne]
      · have hne : j.val ≠ i.val := fun h => hij (Fin.ext h.symm)
        rw [ha, hb, hget_in _ j, hget_in _ i]
        simp [Function.update, hij, hne]
    have hmid_eq : st.eval wp = st.eval wq := by
      rw [hst_ev p, hst_ev q, hpq]
    have hmid_ag : ∀ k, ¬ bad k → (wp ++ [st.eval wp]).getD k false = (wq ++ [st.eval wq]).getD k false := by
      intro k hk
      have hlen : wp.length = wq.length := by simp [wp, wq, runSteps_length]
      by_cases h1 : k < wp.length
      · rw [List.getD_append _ _ _ _ h1, List.getD_append _ _ _ _ (by omega)]
        exact hpre_ag k hk
      · by_cases h2 : k = wp.length
        · subst h2
          rw [List.getD_append_right _ _ _ _ le_rfl, Nat.sub_self,
              List.getD_append_right _ _ _ _ (by omega), ← hlen, Nat.sub_self]
          exact hmid_eq
        · rw [List.getD_eq_default _ _ (by simp; omega), List.getD_eq_default _ _ (by simp; omega)]
    have hpost_ag := runSteps_agree_outside bad post hbad_post (wp ++ [st.eval wp]) (wq ++ [st.eval wq])
      (by simp [wp, wq, runSteps_length]) hmid_ag
    exact hpost_ag P.out (by intro h; rcases h with h | h <;> omega)
  rcases h3 with ⟨p1, p2, p3, h12, h13, h23⟩
  cases e1 : gval p1.1 p1.2 <;> cases e2 : gval p2.1 p2.2 <;> cases e3 : gval p3.1 p3.2
  · exact h12 (hsame p1 p2 (by rw [e1, e2]))
  · exact h12 (hsame p1 p2 (by rw [e1, e2]))
  · exact h13 (hsame p1 p3 (by rw [e1, e3]))
  · exact h23 (hsame p2 p3 (by rw [e2, e3]))
  · exact h23 (hsame p2 p3 (by rw [e2, e3]))
  · exact h13 (hsame p1 p3 (by rw [e1, e3]))
  · exact h12 (hsame p1 p2 (by rw [e1, e2]))
  · exact h12 (hsame p1 p2 (by rw [e1, e2]))

theorem no_funnel_first_gate {n : ℕ} {P : UProg n} {f : (Fin n → Bool) → Bool}
    (hm : IsMin P f) (hpos : 1 ≤ P.steps.length) (hnf : NoFunnel f) :
    ∃ v : Fin n, v ∈ Ess f ∧ reads v.val P.steps[0] = true ∧ 2 ≤ fanout P.steps v.val := by
  have hwf := min_wf hm
  have h0 := hwf 0 (by omega)
  set st0 := P.steps[0]
  have ha_lt : st0.a < n := by omega
  have hb_lt : st0.b < n := by omega
  set ia : Fin n := ⟨st0.a, ha_lt⟩
  set ib : Fin n := ⟨st0.b, hb_lt⟩
  have hab : ia ≠ ib := fun h => h0.2.2 (congrArg Fin.val h)
  have hfa_pos : 1 ≤ fanout P.steps ia.val := by
    unfold fanout; rw [list_countP_eq_fin_card]
    exact Finset.one_le_card.mpr ⟨⟨0, by omega⟩, by simp [reads, ia, st0]⟩
  have hfb_pos : 1 ≤ fanout P.steps ib.val := by
    unfold fanout; rw [list_countP_eq_fin_card]
    exact Finset.one_le_card.mpr ⟨⟨0, by omega⟩, by simp [reads, ib, st0]⟩
  have hia : ia ∈ Ess f := min_reads_ess hm ia hfa_pos
  have hib : ib ∈ Ess f := min_reads_ess hm ib hfb_pos
  have h3 := hnf ia ib hia hib hab
  rcases no_single_shared_gate_of_3cofactors hm hpos ia ib hab h3 0 (by omega)
      (by simp [reads, ia, st0]) (by simp [reads, ib, st0]) with ha2 | hb2
  · exact ⟨ia, hia, by simp [reads, ia, st0], ha2⟩
  · exact ⟨ib, hib, by simp [reads, ib, st0], hb2⟩

theorem no_funnel_lb_ess {n : ℕ} {f : (Fin n → Bool) → Bool}
    (hnf : NoFunnel f) (hcard : 2 ≤ (Ess f).card) :
    ¬ HasUProg n f ((Ess f).card - 1) := by
  intro h
  obtain ⟨P, hPlen, hm⟩ := exists_min h
  have hdlb := deps_lb ⟨P, le_rfl, hm.1⟩
  have hpos : 1 ≤ P.steps.length := by omega
  have heqb := extra_fanout_bound hm hpos
  obtain ⟨v, hv_ess, _, hv_fan⟩ := no_funnel_first_gate hm hpos hnf
  have hsum_pos : 1 ≤ ∑ i ∈ Ess f, (fanout P.steps i.val - 1) := by
    have hle := Finset.single_le_sum (f := fun i : Fin n => fanout P.steps i.val - 1)
      (fun _ _ => Nat.zero_le _) hv_ess
    omega
  omega

theorem isConst_of_out_cst {n m : ℕ} (P : UProg n) (init : List Val) (g : (Fin m → Bool) → Bool)
    (hc : Computes (restrictProg (m := m) P init) g)
    (hcut : ((elimList m P.steps init []).1.getD P.out (.cst false)).isCst = true) :
    IsConst g := by
  cases hv : (elimList m P.steps init []).1.getD P.out (.cst false) with
  | wire _ _ => rw [hv] at hcut; simp [Val.isCst] at hcut
  | cst b =>
    refine ⟨b ^^ P.outFlip, fun x => ?_⟩
    rw [← hc x]
    dsimp [restrictProg, UProg.eval]
    rw [hv]
    cases P.outFlip <;>
      (simp only [Val.xorFlip, Val.neg, valToOut, Bool.false_eq_true, ↓reduceIte]
       rw [List.getD_eq_default _ _ (by rw [runSteps_length, List.length_ofFn])]
       simp)

theorem no_funnel_step {n : ℕ} {P : UProg n} {f : (Fin n → Bool) → Bool}
    (hm : IsMin P f) (hnf : NoFunnel f) (hcard : 3 ≤ (Ess f).card)
    (hnc : ∀ v ∈ Ess f, ∀ c : Bool, ¬ IsConst (rs v c f)) :
    ∃ v ∈ Ess f, ∃ c : Bool,
      HasUProg n (rs v c f) (P.steps.length - 3) ∧
      HasUProg n (rs v (!c) f) (P.steps.length - 2) := by
  have hdlb := deps_lb ⟨P, le_rfl, hm.1⟩
  have hpos : 1 ≤ P.steps.length := by omega
  have hwf := min_wf hm
  obtain ⟨v, hv_ess, hv0, hv_fan⟩ := no_funnel_first_gate hm hpos hnf
  set st0 := P.steps[0]

  let flv : Bool := if st0.a == v.val then st0.fa else st0.fb
  let c : Bool := (!st0.op) ^^ flv
  set init := restrictOneInit n v c
  set V := (elimList n P.steps init []).1
  have hvv : V.getD v.val (.cst false) = .cst c := by
    rw [elimList_getD_lt n P.steps init [] v.val (by simp [init, restrictOneInit, v.isLt])]
    rw [restrictOneInit_getD n v c v.val v.isLt]; simp
  have hv_g0_cst : (V.getD (n + 0) (.cst false)).isCst = true := by
    obtain ⟨k, _, hval0, _⟩ := elimList_val_at P.steps init (restrictOneInit_length n v c) hwf 0 (by omega)
    rw [hval0]
    change (elimStep k V st0).2.isCst = true
    simp only [elimStep]
    have hv0' : reads v.val st0 = true := hv0
    simp only [reads, Bool.or_eq_true, beq_iff_eq] at hv0'
    rcases hv0' with ha | hb
    · have hflv : flv = st0.fa := by simp [flv, ha]
      rw [ha, hvv]
      cases hop : st0.op <;> cases hfa : st0.fa <;>
        simp [c, hflv, hop, hfa, Val.xorFlip, Val.neg, simpBin, Val.isCst]
    · have hne_ab : st0.a ≠ v.val := by
        have h0 := (hwf 0 (by omega)).2.2
        change st0.a ≠ st0.b at h0; omega
      have hflv : flv = st0.fb := by simp [flv, hne_ab]
      rw [hb, hvv]
      cases va : (V.getD st0.a (.cst false)).xorFlip st0.fa <;>
        cases hop : st0.op <;> cases hfb : st0.fb <;>
        simp [c, hflv, hop, hfb, Val.xorFlip, Val.neg, simpBin, Val.isCst]

  have hex_j2 : ∃ j2 : Fin P.steps.length, j2.val ≠ 0 ∧ reads v.val (P.steps.get j2) = true := by
    have hcard_r : 2 ≤ (Finset.univ.filter fun j : Fin P.steps.length => reads v.val (P.steps.get j)).card := by
      rw [← list_countP_eq_fin_card]; exact hv_fan
    have hgt1 : 1 < (Finset.univ.filter fun j : Fin P.steps.length => reads v.val (P.steps.get j)).card := by omega
    obtain ⟨a, ha, b, hb, hab⟩ := Finset.one_lt_card.mp hgt1
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha hb
    by_cases ha0 : a.val = 0
    · exact ⟨b, fun hb0 => hab (Fin.ext (ha0.trans hb0.symm)), hb⟩
    · exact ⟨a, ha0, ha⟩
  obtain ⟨j2, hj2_ne0, hj2_reads⟩ := hex_j2

  have hg0_ne_out : n + 0 ≠ P.out := by
    intro heq
    apply hnc v hv_ess c
    apply isConst_of_out_cst P init (rs v c f) (restrictOne_computes hm.1 v c)
    rw [← heq]; exact hv_g0_cst
  have hfan_g0 : 1 ≤ fanout P.steps (n + 0) := min_gate_used hm 0 (by omega) hg0_ne_out
  have hex_r : ∃ r : Fin P.steps.length, reads (n + 0) (P.steps.get r) = true := by
    have : 1 ≤ (Finset.univ.filter fun j : Fin P.steps.length => reads (n + 0) (P.steps.get j)).card := by
      rw [← list_countP_eq_fin_card]; exact hfan_g0
    obtain ⟨r, hr⟩ := Finset.one_le_card.mp this
    exact ⟨r, by simpa using hr⟩
  obtain ⟨r, hr_reads⟩ := hex_r
  have hr_ne0 : r.val ≠ 0 := by
    intro hr0
    have h0 := hwf 0 (by omega)
    have hr' : reads (n + 0) P.steps[0] = true := by simpa [hr0] using hr_reads
    simp only [reads, Bool.or_eq_true, beq_iff_eq] at hr'
    omega
  have hdrops3 : 3 ≤ elimDrops n P.steps init [] := by
    rw [elimDrops_eq_countP P.steps init (restrictOneInit_length n v c) hwf]
    by_cases hrj2 : r = j2
    ·
      subst hrj2
      have hvr_cst : (V.getD (n + r.val) (.cst false)).isCst = true := by
        obtain ⟨k, _, hvalr, _⟩ := elimList_val_at P.steps init (restrictOneInit_length n v c) hwf r.val r.isLt
        rw [hvalr]
        change (elimStep k V P.steps[r.val]).2.isCst = true
        have hne_ab := (hwf r.val r.isLt).2.2
        have hra : (V.getD P.steps[r.val].a (.cst false)).isCst = true := by
          have hr1 : reads v.val P.steps[r.val] = true := hj2_reads
          have hr2 : reads (n + 0) P.steps[r.val] = true := hr_reads
          simp only [reads, Bool.or_eq_true, beq_iff_eq] at hr1 hr2
          rcases hr1 with h1 | h1 <;> rcases hr2 with h2 | h2
          · omega
          · rw [h1, hvv]; rfl
          · rw [h2]; exact hv_g0_cst
          · omega
        have hrb : (V.getD P.steps[r.val].b (.cst false)).isCst = true := by
          have hr1 : reads v.val P.steps[r.val] = true := hj2_reads
          have hr2 : reads (n + 0) P.steps[r.val] = true := hr_reads
          simp only [reads, Bool.or_eq_true, beq_iff_eq] at hr1 hr2
          rcases hr1 with h1 | h1 <;> rcases hr2 with h2 | h2
          · omega
          · rw [h2]; exact hv_g0_cst
          · rw [h1, hvv]; rfl
          · omega
        cases hva : V.getD P.steps[r.val].a (.cst false) with
        | wire _ _ => rw [hva] at hra; simp [Val.isCst] at hra
        | cst ca =>
          cases hvb : V.getD P.steps[r.val].b (.cst false) with
          | wire _ _ => rw [hvb] at hrb; simp [Val.isCst] at hrb
          | cst cb =>
            simp only [elimStep, hva, hvb]
            cases P.steps[r.val].fa <;> cases P.steps[r.val].fb <;>
              (simp [Val.xorFlip, Val.neg, simpBin, Val.isCst]; split_ifs <;> rfl)
      have hr_ne_out : n + r.val ≠ P.out := by
        intro heq
        apply hnc v hv_ess c
        apply isConst_of_out_cst P init (rs v c f) (restrictOne_computes hm.1 v c)
        rw [← heq]; exact hvr_cst
      have hfan_r : 1 ≤ fanout P.steps (n + r.val) := min_gate_used hm r.val r.isLt hr_ne_out
      have hex_r2 : ∃ r2 : Fin P.steps.length, reads (n + r.val) (P.steps.get r2) = true := by
        have : 1 ≤ (Finset.univ.filter fun j : Fin P.steps.length => reads (n + r.val) (P.steps.get j)).card := by
          rw [← list_countP_eq_fin_card]; exact hfan_r
        obtain ⟨r2, hr2⟩ := Finset.one_le_card.mp this
        exact ⟨r2, by simpa using hr2⟩
      obtain ⟨r2, hr2_reads⟩ := hex_r2
      have hr2_gt : r.val < r2.val := by
        have hw2 := hwf r2.val r2.isLt
        have hr2' : reads (n + r.val) P.steps[r2.val] = true := hr2_reads
        simp only [reads, Bool.or_eq_true, beq_iff_eq] at hr2'
        omega
      set g0 : Fin P.steps.length := ⟨0, by omega⟩
      have hne0r : g0 ≠ r := fun h => hr_ne0 (congrArg Fin.val h).symm
      have hne0r2 : g0 ≠ r2 := fun h => by have := congrArg Fin.val h; dsimp [g0] at this; omega
      have hnerr2 : r ≠ r2 := fun h => by have := congrArg Fin.val h; omega
      have hcard3 : ({g0, r, r2} : Finset (Fin P.steps.length)).card = 3 := by
        simp [hne0r, hne0r2, hnerr2]
      rw [← hcard3]
      apply countP_ge_card_of_subset
      intro j hj
      simp only [Finset.mem_insert, Finset.mem_singleton] at hj
      rcases hj with h | h | h
      · rw [h]; exact isDropped_of_reads_cst V (P.steps.get g0) v.val hv0 (by rw [hvv]; rfl)
      · rw [h]; exact isDropped_of_reads_cst V (P.steps.get r) v.val hj2_reads (by rw [hvv]; rfl)
      · rw [h]; exact isDropped_of_reads_cst V (P.steps.get r2) (n + r.val) hr2_reads hvr_cst
    · set g0 : Fin P.steps.length := ⟨0, by omega⟩
      have hne0j2 : g0 ≠ j2 := fun h => hj2_ne0 (congrArg Fin.val h).symm
      have hne0r : g0 ≠ r := fun h => hr_ne0 (congrArg Fin.val h).symm
      have hcard3 : ({g0, j2, r} : Finset (Fin P.steps.length)).card = 3 := by
        simp [hne0j2, hne0r, Ne.symm hrj2]
      rw [← hcard3]
      apply countP_ge_card_of_subset
      intro j hj
      simp only [Finset.mem_insert, Finset.mem_singleton] at hj
      rcases hj with h | h | h
      · rw [h]; exact isDropped_of_reads_cst V (P.steps.get g0) v.val hv0 (by rw [hvv]; rfl)
      · rw [h]; exact isDropped_of_reads_cst V (P.steps.get j2) v.val hj2_reads (by rw [hvv]; rfl)
      · rw [h]; exact isDropped_of_reads_cst V (P.steps.get r) (n + 0) hr_reads hv_g0_cst
  have hQ1 : HasUProg n (rs v c f) (P.steps.length - 3) := by
    refine ⟨restrictProg (m := n) P init, ?_, restrictOne_computes hm.1 v c⟩
    have hlen := restrictProg_len (m := n) P init
    omega
  have hQ2 : HasUProg n (rs v (!c) f) (P.steps.length - 2) := by
    obtain ⟨Q, hQlen, hQcomp⟩ := (restrict_one_drops_fanout hm.1 hwf v (!c)).2
    exact ⟨Q, by omega, hQcomp⟩
  exact ⟨v, hv_ess, c, hQ1, hQ2⟩

theorem lb_five_of_no_funnel {n : ℕ} {f : (Fin n → Bool) → Bool}
    (hnf : NoFunnel f) (hcard : 3 ≤ (Ess f).card)
    (hnc : ∀ v ∈ Ess f, ∀ c : Bool, ¬ IsConst (rs v c f))
    (hcheck : ∀ v ∈ Ess f, ∀ c : Bool,
      4 ≤ (Ess (rs v c f)).card ∨
      (3 ≤ (Ess (rs v c f)).card ∧ NoFunnel (rs v c f)) ∨
      5 ≤ (Ess (rs v (!c) f)).card ∨
      (4 ≤ (Ess (rs v (!c) f)).card ∧ NoFunnel (rs v (!c) f))) :
    ¬ HasUProg n f 5 := by
  intro h
  obtain ⟨P, hPlen, hm⟩ := exists_min h
  obtain ⟨v, hv, c, h1, h2⟩ := no_funnel_step hm hnf hcard hnc
  have h1' : HasUProg n (rs v c f) 2 := by
    rcases h1 with ⟨Q, hQl, hQc⟩; exact ⟨Q, by omega, hQc⟩
  have h2' : HasUProg n (rs v (!c) f) 3 := by
    rcases h2 with ⟨Q, hQl, hQc⟩; exact ⟨Q, by omega, hQc⟩
  rcases hcheck v hv c with hc1 | ⟨hc2, hnf2⟩ | hc3 | ⟨hc4, hnf4⟩
  · have := deps_lb h1'; omega
  · have hle : HasUProg n (rs v c f) ((Ess (rs v c f)).card - 1) := by
      rcases h1' with ⟨Q, hQl, hQc⟩; exact ⟨Q, by omega, hQc⟩
    exact no_funnel_lb_ess hnf2 (by omega) hle
  · have := deps_lb h2'; omega
  · have hle : HasUProg n (rs v (!c) f) ((Ess (rs v (!c) f)).card - 1) := by
      rcases h2' with ⟨Q, hQl, hQc⟩; exact ⟨Q, by omega, hQc⟩
    exact no_funnel_lb_ess hnf4 (by omega) hle

theorem pair_drops_two {n m : ℕ} {P : UProg n} {f : (Fin n → Bool) → Bool}
    (hm : IsMin P f) (hpos : 1 ≤ P.steps.length)
    (i j : Fin n) (hij : i ≠ j) (h3 : Has3Cofactors f i j)
    (init : List Val) (hlen : init.length = n)
    (hi_cst : (init.getD i.val (.cst false)).isCst = true)
    (hj_cst : (init.getD j.val (.cst false)).isCst = true) :
    2 ≤ elimDrops m P.steps init [] := by
  have hwf := min_wf hm

  have hi_ess : i ∈ Ess f := by
    simp only [Ess, Finset.mem_filter, Finset.mem_univ, true_and]
    intro hind
    rcases h3 with ⟨p1, p2, p3, h12, h13, h23⟩
    have hdep : ∀ a b, (fun x => f (Function.update (Function.update x i a) j b)) =
        (fun x => f (Function.update x j b)) := by
      intro a b; funext x
      have := hind (Function.update x j b)
      unfold rs at this
      have hcomm : Function.update (Function.update x i a) j b = Function.update (Function.update x j b) i a :=
        Function.update_comm hij _ _ _
      rw [hcomm]
      cases a
      · have h0 := this; by_cases hx : (Function.update x j b) i = false
        · congr 1; funext k; by_cases hk : k = i; subst hk; simp [hx]; simp [Function.update, hk]
        · have hxt : (Function.update x j b) i = true := by cases eq : (Function.update x j b) i <;> simp_all
          rw [h0]; congr 1; funext k; by_cases hk : k = i; subst hk; simp [hxt]; simp [Function.update, hk]
      · by_cases hx : (Function.update x j b) i = true
        · congr 1; funext k; by_cases hk : k = i; subst hk; simp [hx]; simp [Function.update, hk]
        · have hxf : (Function.update x j b) i = false := by cases eq : (Function.update x j b) i <;> simp_all
          rw [← this]; congr 1; funext k; by_cases hk : k = i; subst hk; simp [hxf]; simp [Function.update, hk]
    dsimp only at h12 h13 h23
    cases e1 : p1.2 <;> cases e2 : p2.2 <;> cases e3 : p3.2
    · exact h12 (by rw [hdep, hdep, e1, e2])
    · exact h12 (by rw [hdep, hdep, e1, e2])
    · exact h13 (by rw [hdep, hdep, e1, e3])
    · exact h23 (by rw [hdep, hdep, e2, e3])
    · exact h23 (by rw [hdep, hdep, e2, e3])
    · exact h13 (by rw [hdep, hdep, e1, e3])
    · exact h12 (by rw [hdep, hdep, e1, e2])
    · exact h12 (by rw [hdep, hdep, e1, e2])
  have hj_ess : j ∈ Ess f := by
    simp only [Ess, Finset.mem_filter, Finset.mem_univ, true_and]
    intro hind
    rcases h3 with ⟨p1, p2, p3, h12, h13, h23⟩
    have hdep : ∀ a b, (fun x => f (Function.update (Function.update x i a) j b)) =
        (fun x => f (Function.update x i a)) := by
      intro a b; funext x
      have := hind (Function.update x i a)
      unfold rs at this
      cases b
      · by_cases hx : (Function.update x i a) j = false
        · congr 1; funext k; by_cases hk : k = j; subst hk; simp [hx]; simp [Function.update, hk]
        · have hxt : (Function.update x i a) j = true := by cases eq : (Function.update x i a) j <;> simp_all
          rw [this]; congr 1; funext k; by_cases hk : k = j; subst hk; simp [hxt]; simp [Function.update, hk]
      · by_cases hx : (Function.update x i a) j = true
        · congr 1; funext k; by_cases hk : k = j; subst hk; simp [hx]; simp [Function.update, hk]
        · have hxf : (Function.update x i a) j = false := by cases eq : (Function.update x i a) j <;> simp_all
          rw [← this]; congr 1; funext k; by_cases hk : k = j; subst hk; simp [hxf]; simp [Function.update, hk]
    dsimp only at h12 h13 h23
    cases e1 : p1.1 <;> cases e2 : p2.1 <;> cases e3 : p3.1
    · exact h12 (by rw [hdep, hdep, e1, e2])
    · exact h12 (by rw [hdep, hdep, e1, e2])
    · exact h13 (by rw [hdep, hdep, e1, e3])
    · exact h23 (by rw [hdep, hdep, e2, e3])
    · exact h23 (by rw [hdep, hdep, e2, e3])
    · exact h13 (by rw [hdep, hdep, e1, e3])
    · exact h12 (by rw [hdep, hdep, e1, e2])
    · exact h12 (by rw [hdep, hdep, e1, e2])
  have hfi : 1 ≤ fanout P.steps i.val := min_ess_used hm hpos i hi_ess
  have hfj : 1 ≤ fanout P.steps j.val := min_ess_used hm hpos j hj_ess
  set V := (elimList m P.steps init []).1
  have hVi : (V.getD i.val (.cst false)).isCst = true := by
    rw [elimList_getD_lt m P.steps init [] i.val (by omega)]; exact hi_cst
  have hVj : (V.getD j.val (.cst false)).isCst = true := by
    rw [elimList_getD_lt m P.steps init [] j.val (by omega)]; exact hj_cst
  rw [elimDrops_eq_countP P.steps init hlen hwf]
  have hge_fi : fanout P.steps i.val ≤ P.steps.countP (isDropped V) := by
    unfold fanout; rw [list_countP_eq_fin_card, list_countP_eq_fin_card]
    exact Finset.card_le_card fun g hg => by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hg ⊢
      exact isDropped_of_reads_cst V (P.steps.get g) i.val hg hVi
  have hge_fj : fanout P.steps j.val ≤ P.steps.countP (isDropped V) := by
    unfold fanout; rw [list_countP_eq_fin_card, list_countP_eq_fin_card]
    exact Finset.card_le_card fun g hg => by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hg ⊢
      exact isDropped_of_reads_cst V (P.steps.get g) j.val hg hVj
  obtain ⟨gi, hgi⟩ := Finset.one_le_card.mp (by rw [← list_countP_eq_fin_card]; exact hfi)
  obtain ⟨gj, hgj⟩ := Finset.one_le_card.mp (by rw [← list_countP_eq_fin_card]; exact hfj)
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hgi hgj
  change 2 ≤ P.steps.countP (isDropped V)
  by_cases hsame : gi = gj
  · subst hsame
    rcases no_single_shared_gate_of_3cofactors hm hpos i j hij h3 gi.val gi.isLt hgi hgj with ha2 | hb2
    · omega
    · omega
  · have hcard2 : ({gi, gj} : Finset (Fin P.steps.length)).card = 2 := by simp [hsame]
    rw [← hcard2]
    apply countP_ge_card_of_subset
    intro g hg
    simp only [Finset.mem_insert, Finset.mem_singleton] at hg
    rcases hg with h | h
    · subst h; exact isDropped_of_reads_cst V (P.steps.get g) i.val hgi hVi
    · subst h; exact isDropped_of_reads_cst V (P.steps.get g) j.val hgj hVj

def T6 (x : Fin 6 → Bool) : Bool :=
  (x 0 && (x 2 || x 3 || x 4 || x 5)) ||
  (x 1 && (x 4 || x 5)) ||
  (x 2 && x 4) ||
  (x 3 && x 5)

def lift6to8 (y : Fin 6 → Bool) : Fin 8 → Bool
  | ⟨0, _⟩ => false
  | ⟨1, _⟩ => y 0
  | ⟨2, _⟩ => false
  | ⟨3, _⟩ => y 1
  | ⟨4, _⟩ => y 2
  | ⟨5, _⟩ => y 3
  | ⟨6, _⟩ => y 4
  | ⟨7, _⟩ => y 5

def init8to6 : List Val :=
  [.cst false, .wire 0 false, .cst false, .wire 1 false,
   .wire 2 false, .wire 3 false, .wire 4 false, .wire 5 false]

theorem target_lift6to8 (y : Fin 6 → Bool) : target (lift6to8 y) = T6 y := by
  revert y; decide

instance (m : ℕ) (v : Val) : Decidable (v.Valid m) := by
  cases v <;> (unfold Val.Valid; infer_instance)

theorem target_has3_02 : Has3Cofactors target 0 2 := by
  refine ⟨(false, false), (true, false), (false, true), ?_, ?_, ?_⟩
  · intro h
    have h1 := congrFun h (fun i => if i = 4 then true else false)
    revert h1; decide
  · intro h
    have h1 := congrFun h (fun i => if i = 6 then true else false)
    revert h1; decide
  · intro h
    have h1 := congrFun h (fun i => if i = 4 then true else false)
    revert h1; decide

theorem elim_pair (h : HasUProg 8 target 9) : HasUProg 6 T6 7 := by
  obtain ⟨P, hPlen, hm⟩ := exists_min h
  have hdlb : (Ess target).card ≤ P.steps.length + 1 := deps_lb ⟨P, le_rfl, hm.1⟩
  have h0_ess : (0 : Fin 8) ∈ Ess target := by
    simp only [Ess, Finset.mem_filter, Finset.mem_univ, true_and]
    intro hind
    have h1 := hind (fun i => if i = 4 then true else false)
    revert h1; decide
  have h2_ess : (2 : Fin 8) ∈ Ess target := by
    simp only [Ess, Finset.mem_filter, Finset.mem_univ, true_and]
    intro hind
    have h1 := hind (fun i => if i = 6 then true else false)
    revert h1; decide
  have hcard : 2 ≤ (Ess target).card := by
    have hsub : ({0, 2} : Finset (Fin 8)) ⊆ Ess target := by
      intro i hi; simp only [Finset.mem_insert, Finset.mem_singleton] at hi
      rcases hi with rfl | rfl <;> assumption
    exact (by decide : ({0, 2} : Finset (Fin 8)).card = 2) ▸ Finset.card_le_card hsub
  have hpos : 1 ≤ P.steps.length := by omega
  have hdrops := pair_drops_two (m := 6) hm hpos 0 2 (by decide) target_has3_02 init8to6 rfl rfl rfl
  refine ⟨restrictProg (m := 6) P init8to6, ?_, ?_⟩
  · have hlen := restrictProg_len (m := 6) P init8to6
    omega
  · intro y
    rw [restrictProg_eval P init8to6 (by decide) rfl lift6to8]
    · rw [hm.1 (lift6to8 y), target_lift6to8]
    · intro z k
      match k with
      | 0 => simp [init8to6, lift6to8, Val.eval]
      | 1 => simp [init8to6, lift6to8, Val.eval]
      | 2 => simp [init8to6, lift6to8, Val.eval]
      | 3 => simp [init8to6, lift6to8, Val.eval]
      | 4 => simp [init8to6, lift6to8, Val.eval]
      | 5 => simp [init8to6, lift6to8, Val.eval]
      | 6 => simp [init8to6, lift6to8, Val.eval]
      | 7 => simp [init8to6, lift6to8, Val.eval]
      | k + 8 =>
        rw [List.getD_eq_default _ _ (by simp),
            List.getD_eq_default _ _ (by simp [init8to6])]
        rfl

theorem lb_T6_a0 : ¬ HasUProg 6 (rs 0 false T6) 4 := by
  have hnf : NoFunnel (rs 0 false T6) := by decide
  have hc : (Ess (rs 0 false T6)).card = 5 := by decide
  have h := no_funnel_lb_ess hnf (by omega)
  rwa [hc] at h

theorem lb_T6_10 : ¬ HasUProg 6 (rs 1 false T6) 5 :=
  lb_five_of_no_funnel (by decide) (by decide) (by decide) (by decide)

theorem lb_T6_20 : ¬ HasUProg 6 (rs 2 false T6) 5 :=
  lb_five_of_no_funnel (by decide) (by decide) (by decide) (by decide)

theorem lb_T6_30 : ¬ HasUProg 6 (rs 3 false T6) 5 :=
  lb_five_of_no_funnel (by decide) (by decide) (by decide) (by decide)

inductive Formula (n : ℕ) where
  | lit (i : Fin n) (fl : Bool) : Formula n
  | bin (op : Bool) (l r : Formula n) (fl : Bool) : Formula n

def Formula.neg {n : ℕ} : Formula n → Formula n
  | .lit i fl => .lit i (!fl)
  | .bin op l r fl => .bin op l r (!fl)

def Formula.xorFlip {n : ℕ} (F : Formula n) (b : Bool) : Formula n :=
  if b then F.neg else F

def Formula.eval {n : ℕ} : Formula n → (Fin n → Bool) → Bool
  | .lit i fl, x => x i ^^ fl
  | .bin op l r fl, x => evalBin op (l.eval x) (r.eval x) ^^ fl

def Formula.size {n : ℕ} : Formula n → ℕ
  | .lit _ _ => 0
  | .bin _ l r _ => l.size + r.size + 1

def Formula.leaves {n : ℕ} : Formula n → ℕ
  | .lit _ _ => 1
  | .bin _ l r _ => l.leaves + r.leaves

def Formula.vars {n : ℕ} : Formula n → Finset (Fin n)
  | .lit i _ => {i}
  | .bin _ l r _ => l.vars ∪ r.vars

def Formula.leafCount {n : ℕ} (v : Fin n) : Formula n → ℕ
  | .lit i _ => if i = v then 1 else 0
  | .bin _ l r _ => l.leafCount v + r.leafCount v

theorem Formula.eval_neg {n : ℕ} (F : Formula n) (x : Fin n → Bool) :
    F.neg.eval x = !(F.eval x) := by
  cases F <;> simp [Formula.neg, Formula.eval]

theorem Formula.eval_xorFlip {n : ℕ} (F : Formula n) (b : Bool) (x : Fin n → Bool) :
    (F.xorFlip b).eval x = (F.eval x ^^ b) := by
  cases b <;> simp [Formula.xorFlip, Formula.eval_neg]

theorem Formula.size_xorFlip {n : ℕ} (F : Formula n) (b : Bool) :
    (F.xorFlip b).size = F.size := by
  cases b <;> cases F <;> rfl

theorem Formula.leaves_xorFlip {n : ℕ} (F : Formula n) (b : Bool) :
    (F.xorFlip b).leaves = F.leaves := by
  cases b <;> cases F <;> rfl

theorem Formula.vars_xorFlip {n : ℕ} (F : Formula n) (b : Bool) :
    (F.xorFlip b).vars = F.vars := by
  cases b <;> cases F <;> rfl

theorem Formula.leafCount_xorFlip {n : ℕ} (v : Fin n) (F : Formula n) (b : Bool) :
    (F.xorFlip b).leafCount v = F.leafCount v := by
  cases b <;> cases F <;> rfl

theorem Formula.leaves_eq_size_add_one {n : ℕ} (F : Formula n) :
    F.leaves = F.size + 1 := by
  induction F with
  | lit _ _ => rfl
  | bin _ _ _ _ ihl ihr => simp [Formula.leaves, Formula.size]; omega

theorem Formula.leaves_pos {n : ℕ} (F : Formula n) : 1 ≤ F.leaves := by
  rw [Formula.leaves_eq_size_add_one]; omega

theorem Formula.vars_card_le_leaves {n : ℕ} (F : Formula n) :
    F.vars.card ≤ F.leaves := by
  induction F with
  | lit _ _ => simp [Formula.vars, Formula.leaves]
  | bin _ l r _ ihl ihr =>
    simp only [Formula.vars, Formula.leaves]
    exact (Finset.card_union_le l.vars r.vars).trans (Nat.add_le_add ihl ihr)

theorem Formula.mem_vars_iff_leafCount_pos {n : ℕ} (v : Fin n) (F : Formula n) :
    v ∈ F.vars ↔ 1 ≤ F.leafCount v := by
  induction F with
  | lit i _ =>
    simp only [Formula.vars, Finset.mem_singleton, Formula.leafCount]
    by_cases h : v = i
    · subst h; simp
    · have h' : i ≠ v := Ne.symm h; simp [h, h']
  | bin _ l r _ ihl ihr =>
    simp only [Formula.vars, Finset.mem_union, Formula.leafCount, ihl, ihr]
    omega

theorem Formula.eval_agree_on_vars {n : ℕ} (F : Formula n) (x y : Fin n → Bool)
    (h : ∀ i ∈ F.vars, x i = y i) : F.eval x = F.eval y := by
  induction F with
  | lit i fl =>
    simp only [Formula.eval]
    rw [h i (by simp [Formula.vars])]
  | bin op l r fl ihl ihr =>
    simp only [Formula.eval]
    rw [ihl (fun i hi => h i (by simp [Formula.vars, hi])),
        ihr (fun i hi => h i (by simp [Formula.vars, hi]))]

theorem Formula.ess_subset_vars {n : ℕ} (F : Formula n) : Ess F.eval ⊆ F.vars := by
  intro i hi
  by_contra hni
  simp only [Ess, Finset.mem_filter, Finset.mem_univ, true_and] at hi
  apply hi
  intro x
  unfold rs
  apply Formula.eval_agree_on_vars
  intro k hk
  have hki : k ≠ i := fun heq => hni (heq ▸ hk)
  simp [Function.update, hki]

theorem Formula.ess_card_le_leaves {n : ℕ} (F : Formula n) : (Ess F.eval).card ≤ F.leaves :=
  (Finset.card_le_card F.ess_subset_vars).trans F.vars_card_le_leaves

def Formula.compile {n : ℕ} : Formula n → List Step → List Step × (ℕ × Bool)
  | .lit i fl, acc => (acc, (i.val, fl))
  | .bin op l r fl, acc =>
    let (acc1, (wa, fa)) := l.compile acc
    let (acc2, (wb, fb)) := r.compile acc1
    (acc2 ++ [⟨op, wa, fa, wb, fb⟩], (n + acc2.length, fl))

theorem Formula.compile_sound {n : ℕ} (F : Formula n) (acc : List Step) :
    (∃ t : List Step, (F.compile acc).1 = acc ++ t ∧ t.length = F.size) ∧
    (F.compile acc).2.1 < n + (F.compile acc).1.length ∧
    ∀ x : Fin n → Bool,
      ((runSteps (F.compile acc).1 (List.ofFn x)).getD (F.compile acc).2.1 false ^^
        (F.compile acc).2.2) = F.eval x := by
  induction F generalizing acc with
  | lit i fl =>
    refine ⟨⟨[], by simp [Formula.compile], rfl⟩, by simp [Formula.compile]; omega, fun x => ?_⟩
    simp only [Formula.compile, Formula.eval]
    obtain ⟨t, ht, _⟩ := runSteps_prefix acc (List.ofFn x)
    rw [ht, List.getD_append _ _ _ _ (by simp [i.isLt]),
        List.getD_eq_getElem _ _ (by simp [i.isLt]), List.getElem_ofFn]
  | bin op l r fl ihl ihr =>
    set r1 := l.compile acc
    set r2 := r.compile r1.1
    obtain ⟨⟨t1, ht1, hl1⟩, hw1, hev1⟩ := ihl acc
    obtain ⟨⟨t2, ht2, hl2⟩, hw2, hev2⟩ := ihr r1.1
    refine ⟨⟨t1 ++ t2 ++ [⟨op, r1.2.1, r1.2.2, r2.2.1, r2.2.2⟩], ?_, ?_⟩, ?_, ?_⟩
    · simp only [Formula.compile, r1, r2]
      rw [ht2, ht1]; simp [List.append_assoc]
    · simp [Formula.size, hl1, hl2]; omega
    · simp only [Formula.compile, List.length_append, List.length_singleton]; omega
    · intro x
      simp only [Formula.compile, Formula.eval]
      rw [runSteps_append]
      have hlen2 : (runSteps r2.1 (List.ofFn x)).length = n + r2.1.length := by
        rw [runSteps_length, List.length_ofFn]
      change ((runSteps r2.1 (List.ofFn x) ++
        [(⟨op, r1.2.1, r1.2.2, r2.2.1, r2.2.2⟩ : Step).eval (runSteps r2.1 (List.ofFn x))]).getD
        (n + r2.1.length) false ^^ fl) = (evalBin op (l.eval x) (r.eval x) ^^ fl)
      rw [List.getD_append_right _ _ _ _ (by omega), hlen2, Nat.sub_self]
      simp only [List.getD_cons_zero, Step.eval]
      have h1_stay : (runSteps r2.1 (List.ofFn x)).getD r1.2.1 false =
          (runSteps r1.1 (List.ofFn x)).getD r1.2.1 false := by
        rw [ht2, runSteps_append]
        obtain ⟨t, ht, _⟩ := runSteps_prefix t2 (runSteps r1.1 (List.ofFn x))
        rw [ht, List.getD_append _ _ _ _ (by rw [runSteps_length, List.length_ofFn]; exact hw1)]
      rw [h1_stay, hev1 x, hev2 x]

theorem Formula.to_hasUProg {n : ℕ} (F : Formula n) : HasUProg n F.eval F.size := by
  set res := F.compile []
  obtain ⟨⟨t, ht, hl⟩, _, hev⟩ := F.compile_sound []
  refine ⟨⟨res.1, res.2.1, res.2.2⟩, ?_, fun x => hev x⟩
  dsimp [res]; rw [ht]; simp [hl]

theorem runSteps_getD_step {n : ℕ} (gs : List Step) (hwf : StepsWF n gs)
    (w0 : List Bool) (hw0 : w0.length = n) (j : ℕ) (hj : j < gs.length) :
    (runSteps gs w0).getD (n + j) false = gs[j].eval (runSteps gs w0) := by
  set pre := gs.take j
  set st := gs[j]
  set post := gs.drop (j + 1)
  have hsplit : gs = pre ++ st :: post :=
    (List.take_append_drop j gs).symm.trans (by congr 1; exact List.drop_eq_getElem_cons hj)
  have hpre_len : pre.length = j := List.length_take_of_le (by omega)
  have hpre_wlen : (runSteps pre w0).length = n + j := by rw [runSteps_length, hw0, hpre_len]
  have hwfj := hwf j hj
  have hget_pre : ∀ w < n + j, (runSteps gs w0).getD w false = (runSteps pre w0).getD w false := by
    intro w hw
    conv_lhs => rw [hsplit, runSteps_append]
    obtain ⟨t, ht, _⟩ := runSteps_prefix (st :: post) (runSteps pre w0)
    rw [ht, List.getD_append _ _ _ _ (by omega)]
  conv_lhs => rw [hsplit, runSteps_append]
  change (runSteps post (runSteps pre w0 ++ [st.eval (runSteps pre w0)])).getD (n + j) false = _
  obtain ⟨t, ht, _⟩ := runSteps_prefix post (runSteps pre w0 ++ [st.eval (runSteps pre w0)])
  rw [ht, List.getD_append _ _ _ _ (by simp [hpre_wlen]),
      List.getD_append_right _ _ _ _ (by omega), hpre_wlen, Nat.sub_self, List.getD_cons_zero]
  unfold Step.eval
  rw [hget_pre st.a hwfj.1, hget_pre st.b hwfj.2.1]

def wireToFormula {n : ℕ} (gs : List Step) (hwf : StepsWF n gs) :
    (w : ℕ) → w < n + gs.length → Formula n :=
  fun w hw =>
    if hwn : w < n then .lit ⟨w, hwn⟩ false
    else
      let j := w - n
      have hj : j < gs.length := by omega
      have hnj : n + j = w := by omega
      have ha : gs[j].a < w := by have := (hwf j hj).1; omega
      have hb : gs[j].b < w := by have := (hwf j hj).2.1; omega
      .bin gs[j].op
        ((wireToFormula gs hwf gs[j].a (by omega)).xorFlip gs[j].fa)
        ((wireToFormula gs hwf gs[j].b (by omega)).xorFlip gs[j].fb)
        false
termination_by w => w

def wireSubGates {n : ℕ} (gs : List Step) (hwf : StepsWF n gs) :
    (w : ℕ) → w < n + gs.length → Finset ℕ :=
  fun w hw =>
    if hwn : w < n then ∅
    else
      let j := w - n
      have hj : j < gs.length := by omega
      have hnj : n + j = w := by omega
      have ha : gs[j].a < w := by have := (hwf j hj).1; omega
      have hb : gs[j].b < w := by have := (hwf j hj).2.1; omega
      insert j (wireSubGates gs hwf gs[j].a (by omega) ∪ wireSubGates gs hwf gs[j].b (by omega))
termination_by w => w

theorem wireToFormula_eval {n : ℕ} (gs : List Step) (hwf : StepsWF n gs)
    (x : Fin n → Bool) (w : ℕ) (hw : w < n + gs.length) :
    (wireToFormula gs hwf w hw).eval x = (runSteps gs (List.ofFn x)).getD w false := by
  induction w using Nat.strong_induction_on with
  | ind w ih =>
    unfold wireToFormula
    split_ifs with hwn
    · simp only [Formula.eval, Bool.xor_false]
      obtain ⟨t, ht, _⟩ := runSteps_prefix gs (List.ofFn x)
      rw [ht, List.getD_append _ _ _ _ (by simp [hwn]),
          List.getD_eq_getElem _ _ (by simp [hwn]), List.getElem_ofFn]
    · set j := w - n
      have hj : j < gs.length := by omega
      have hwnj : n + j = w := by omega
      have ha : gs[j].a < w := by have := (hwf j hj).1; omega
      have hb : gs[j].b < w := by have := (hwf j hj).2.1; omega
      simp only [Formula.eval, Bool.xor_false, Formula.eval_xorFlip]
      rw [ih gs[j].a ha (by omega), ih gs[j].b hb (by omega)]
      have hstep := runSteps_getD_step gs hwf (List.ofFn x) List.length_ofFn j hj
      rw [hwnj] at hstep
      rw [hstep]; rfl

theorem wireSubGates_bound {n : ℕ} (gs : List Step) (hwf : StepsWF n gs)
    (w : ℕ) (hw : w < n + gs.length) :
    ∀ g ∈ wireSubGates gs hwf w hw, g < gs.length ∧ n + g ≤ w := by
  induction w using Nat.strong_induction_on with
  | ind w ih =>
    unfold wireSubGates
    split_ifs with hwn
    · intro g hg; simp at hg
    · set j := w - n
      have hj : j < gs.length := by omega
      have hwnj : n + j = w := by omega
      have ha : gs[j].a < w := by have := (hwf j hj).1; omega
      have hb : gs[j].b < w := by have := (hwf j hj).2.1; omega
      intro g hg
      simp only [Finset.mem_insert, Finset.mem_union] at hg
      rcases hg with rfl | hga | hgb
      · exact ⟨hj, by omega⟩
      · have h := ih gs[j].a ha (by omega) g hga; exact ⟨h.1, by omega⟩
      · have h := ih gs[j].b hb (by omega) g hgb; exact ⟨h.1, by omega⟩

theorem wireSubGates_parent {n : ℕ} (gs : List Step) (hwf : StepsWF n gs)
    (w : ℕ) (hw : w < n + gs.length) :
    ∀ g ∈ wireSubGates gs hwf w hw,
      n + g = w ∨ ∃ r ∈ wireSubGates gs hwf w hw, ∃ hr : r < gs.length, g < r ∧ reads (n + g) gs[r] = true := by
  induction w using Nat.strong_induction_on with
  | ind w ih =>
    intro g hg
    unfold wireSubGates at hg ⊢
    split_ifs at hg ⊢ with hwn
    · simp at hg
    · set j := w - n
      have hj : j < gs.length := by omega
      have hwnj : n + j = w := by omega
      have ha : gs[j].a < w := by have := (hwf j hj).1; omega
      have hb : gs[j].b < w := by have := (hwf j hj).2.1; omega
      simp only [Finset.mem_insert, Finset.mem_union] at hg
      rcases hg with rfl | hga | hgb
      · exact Or.inl (by omega)
      · rcases ih gs[j].a ha (by omega) g hga with htop | ⟨r, hr_mem, hr_lt, hgr, hreads⟩
        · right
          refine ⟨j, Finset.mem_insert_self _ _, hj, by omega, ?_⟩
          simp only [reads, Bool.or_eq_true, beq_iff_eq]; left; exact htop.symm
        · right
          exact ⟨r, Finset.mem_insert_of_mem (Finset.mem_union_left _ hr_mem), hr_lt, hgr, hreads⟩
      · rcases ih gs[j].b hb (by omega) g hgb with htop | ⟨r, hr_mem, hr_lt, hgr, hreads⟩
        · right
          refine ⟨j, Finset.mem_insert_self _ _, hj, by omega, ?_⟩
          simp only [reads, Bool.or_eq_true, beq_iff_eq]; right; exact htop.symm
        · right
          exact ⟨r, Finset.mem_insert_of_mem (Finset.mem_union_right _ hr_mem), hr_lt, hgr, hreads⟩

theorem wireSubGates_disjoint_of_fanout1 {n : ℕ} (gs : List Step) (hwf : StepsWF n gs)
    (hfan1 : ∀ g < gs.length, fanout gs (n + g) ≤ 1)
    (j : ℕ) (hj : j < gs.length) :
    Disjoint (wireSubGates gs hwf gs[j].a (by have := (hwf j hj).1; omega))
             (wireSubGates gs hwf gs[j].b (by have := (hwf j hj).2.1; omega)) := by
  have hwfj := hwf j hj
  set wa := gs[j].a
  set wb := gs[j].b
  set Sa := wireSubGates gs hwf wa (by omega)
  set Sb := wireSubGates gs hwf wb (by omega)
  rw [Finset.disjoint_iff_inter_eq_empty]
  by_contra hne
  have hnon : (Sa ∩ Sb).Nonempty := Finset.nonempty_iff_ne_empty.mpr hne
  set g := (Sa ∩ Sb).max' hnon
  have hg_mem : g ∈ Sa ∩ Sb := Finset.max'_mem _ hnon
  have hg_a : g ∈ Sa := (Finset.mem_inter.mp hg_mem).1
  have hg_b : g ∈ Sb := (Finset.mem_inter.mp hg_mem).2
  have hg_lt : g < gs.length := (wireSubGates_bound gs hwf wa (by omega) g hg_a).1
  have huniq : ∀ r1 r2 : Fin gs.length,
      reads (n + g) (gs.get r1) = true → reads (n + g) (gs.get r2) = true → r1 = r2 := by
    intro r1 r2 hr1 hr2
    by_contra hneq
    have h2 : 2 ≤ fanout gs (n + g) := by
      unfold fanout
      have hc : ({r1, r2} : Finset (Fin gs.length)).card = 2 := by simp [hneq]
      rw [← hc]
      apply countP_ge_card_of_subset
      intro r hr
      simp only [Finset.mem_insert, Finset.mem_singleton] at hr
      rcases hr with h | h <;> rw [h]
      · exact hr1
      · exact hr2
    have := hfan1 g hg_lt; omega
  rcases wireSubGates_parent gs hwf wa (by omega) g hg_a with hta | ⟨ra, hra_mem, hra_lt, hgra, hrea⟩
  ·
    rcases wireSubGates_parent gs hwf wb (by omega) g hg_b with htb | ⟨rb, hrb_mem, hrb_lt, _, hreb⟩
    · exact hwfj.2.2 (hta.symm.trans htb)
    · have hrb_le : n + rb ≤ wb := (wireSubGates_bound gs hwf wb (by omega) rb hrb_mem).2
      have hrb_ne_j : (⟨rb, hrb_lt⟩ : Fin gs.length) ≠ ⟨j, hj⟩ := by
        intro h; have := congrArg Fin.val h; dsimp at this; omega
      have hj_reads : reads (n + g) (gs.get ⟨j, hj⟩) = true := by
        simp only [List.get_eq_getElem, reads, Bool.or_eq_true, beq_iff_eq]; left; exact hta.symm
      exact hrb_ne_j (huniq ⟨rb, hrb_lt⟩ ⟨j, hj⟩ hreb hj_reads)
  · rcases wireSubGates_parent gs hwf wb (by omega) g hg_b with htb | ⟨rb, hrb_mem, hrb_lt, _, hreb⟩
    · have hra_le : n + ra ≤ wa := (wireSubGates_bound gs hwf wa (by omega) ra hra_mem).2
      have hra_ne_j : (⟨ra, hra_lt⟩ : Fin gs.length) ≠ ⟨j, hj⟩ := by
        intro h; have := congrArg Fin.val h; dsimp at this; omega
      have hj_reads : reads (n + g) (gs.get ⟨j, hj⟩) = true := by
        simp only [List.get_eq_getElem, reads, Bool.or_eq_true, beq_iff_eq]; right; exact htb.symm
      exact hra_ne_j (huniq ⟨ra, hra_lt⟩ ⟨j, hj⟩ hrea hj_reads)
    · have heq_r : (⟨ra, hra_lt⟩ : Fin gs.length) = ⟨rb, hrb_lt⟩ := huniq ⟨ra, hra_lt⟩ ⟨rb, hrb_lt⟩ hrea hreb
      have hrav : ra = rb := congrArg Fin.val heq_r
      have hra_in : ra ∈ Sa ∩ Sb := Finset.mem_inter.mpr ⟨hra_mem, hrav ▸ hrb_mem⟩
      have hle := Finset.le_max' (Sa ∩ Sb) ra hra_in
      omega

theorem wireToFormula_size_and_leaves {n : ℕ} (gs : List Step) (hwf : StepsWF n gs)
    (hfan1 : ∀ g < gs.length, fanout gs (n + g) ≤ 1)
    (w : ℕ) (hw : w < n + gs.length) :
    (wireToFormula gs hwf w hw).size = (wireSubGates gs hwf w hw).card ∧
    ∀ i : Fin n,
      (wireToFormula gs hwf w hw).leafCount i =
        (if w = i.val then 1 else 0) +
        ∑ g ∈ wireSubGates gs hwf w hw, (if hg : g < gs.length then if reads i.val gs[g] then 1 else 0 else 0) := by
  induction w using Nat.strong_induction_on with
  | ind w ih =>
    unfold wireToFormula wireSubGates
    split_ifs with hwn
    · refine ⟨by simp [Formula.size], fun i => ?_⟩
      simp only [Formula.leafCount, Finset.sum_empty, Nat.add_zero]
      by_cases h : w = i.val
      · simp [h]
      · have hfin : (⟨w, hwn⟩ : Fin n) ≠ i := fun heq => h (congrArg Fin.val heq)
        simp [h, hfin]
    · let j := w - n
      have hj : j < gs.length := by omega
      have hwnj : n + j = w := by omega
      have hwfj := hwf j hj
      have ha : gs[j].a < w := by omega
      have hb : gs[j].b < w := by omega
      obtain ⟨hsa, hla⟩ := ih gs[j].a ha (by omega)
      obtain ⟨hsb, hlb⟩ := ih gs[j].b hb (by omega)
      have hdisj := wireSubGates_disjoint_of_fanout1 gs hwf hfan1 j hj
      have hj_na : j ∉ wireSubGates gs hwf gs[j].a (by omega) := by
        intro hmem; have := (wireSubGates_bound gs hwf gs[j].a (by omega) j hmem).2; omega
      have hj_nb : j ∉ wireSubGates gs hwf gs[j].b (by omega) := by
        intro hmem; have := (wireSubGates_bound gs hwf gs[j].b (by omega) j hmem).2; omega
      have hj_nu : j ∉ wireSubGates gs hwf gs[j].a (by omega) ∪ wireSubGates gs hwf gs[j].b (by omega) := by
        intro hmem; rcases Finset.mem_union.mp hmem with h | h
        · exact hj_na h
        · exact hj_nb h
      refine ⟨?_, ?_⟩
      · simp only [Formula.size, Formula.size_xorFlip]
        rw [hsa, hsb, Finset.card_insert_of_notMem hj_nu, Finset.card_union_of_disjoint hdisj]
      · intro i
        have hwi : w ≠ i.val := by omega
        simp only [Formula.leafCount, Formula.leafCount_xorFlip, hwi, ↓reduceIte, Nat.zero_add]
        rw [hla i, hlb i, Finset.sum_insert hj_nu, Finset.sum_union hdisj]
        simp only [hj, ↓reduceDIte]
        have hst_reads : (if gs[j].a = i.val then 1 else 0) + (if gs[j].b = i.val then 1 else 0) =
            if reads i.val gs[j] then 1 else 0 := by
          have hne_ab : gs[j].a ≠ gs[j].b := hwfj.2.2
          by_cases h1 : gs[j].a = i.val
          · have h2 : gs[j].b ≠ i.val := by omega
            simp [reads, h1, h2]
          · by_cases h2 : gs[j].b = i.val
            · simp [reads, h1, h2]
            · simp [reads, h1, h2]
        omega

theorem uprog_to_formula {n : ℕ} (P : UProg n) (hwf : StepsWF n P.steps)
    (hout : n ≤ P.out ∧ P.out < n + P.steps.length)
    (hfan1 : ∀ g < P.steps.length, fanout P.steps (n + g) ≤ 1) :
    ∃ F : Formula n,
      (∀ x, F.eval x = P.eval x) ∧
      F.size ≤ P.steps.length ∧
      ∀ i : Fin n, F.leafCount i ≤ fanout P.steps i.val := by
  set F0 := wireToFormula P.steps hwf P.out hout.2
  set F := F0.xorFlip P.outFlip
  obtain ⟨hsz, hlc⟩ := wireToFormula_size_and_leaves P.steps hwf hfan1 P.out hout.2
  refine ⟨F, ?_, ?_, ?_⟩
  · intro x
    simp only [F, Formula.eval_xorFlip, F0, wireToFormula_eval, UProg.eval]
  · simp only [F, Formula.size_xorFlip, F0, hsz]
    have hsub : wireSubGates P.steps hwf P.out hout.2 ⊆ Finset.range P.steps.length := by
      intro g hg
      simp only [Finset.mem_range]
      exact (wireSubGates_bound P.steps hwf P.out hout.2 g hg).1
    exact (Finset.card_le_card hsub).trans (by simp)
  · intro i
    simp only [F, Formula.leafCount_xorFlip, F0, hlc i]
    have hne : P.out ≠ i.val := by omega
    simp only [hne, ↓reduceIte, Nat.zero_add]
    have hsub : wireSubGates P.steps hwf P.out hout.2 ⊆ Finset.range P.steps.length := by
      intro g hg
      simp only [Finset.mem_range]
      exact (wireSubGates_bound P.steps hwf P.out hout.2 g hg).1
    have hsum_le := Finset.sum_le_sum_of_subset_of_nonneg hsub
      (f := fun g => if hg : g < P.steps.length then if reads i.val P.steps[g] then 1 else 0 else 0)
      (fun _ _ _ => Nat.zero_le _)
    have hsum_eq : ∑ g ∈ Finset.range P.steps.length,
        (if hg : g < P.steps.length then if reads i.val P.steps[g] then 1 else 0 else 0) =
        fanout P.steps i.val := by
      unfold fanout
      rw [list_countP_eq_fin_card, Finset.card_filter]
      refine Finset.sum_bij (fun g hg => (⟨g, Finset.mem_range.mp hg⟩ : Fin P.steps.length)) ?_ ?_ ?_ ?_
      · intro g _; exact Finset.mem_univ _
      · intro a _ b _ h; exact congrArg Fin.val h
      · intro b _; exact ⟨b.val, Finset.mem_range.mpr b.isLt, Fin.ext rfl⟩
      · intro g hg
        have hlt : g < P.steps.length := Finset.mem_range.mp hg
        simp [hlt]
    omega

def f40 : (Fin 6 → Bool) → Bool := rs 4 false T6

def SensOn (f R : (Fin 6 → Bool) → Bool) (nc : Bool) : Finset (Fin 6) :=
  Finset.univ.filter fun i =>
    ∃ x : Fin 6 → Bool, R (Function.update x i false) = nc ∧ R (Function.update x i true) = nc ∧
      f (Function.update x i false) ≠ f (Function.update x i true)

theorem f40_no_const1 : ∀ u : Fin 6, ∀ c : Bool, ¬ IsConst (rs u c f40) := by
  decide

theorem f40_case24_check :
    ∀ u v : Fin 6, ∀ cu cv : Bool, u ≠ v →
      IsConst (rs v cv (rs u (!cu) f40)) →
      rs v (!cv) (rs u (!cu) f40) = rs v (!cv) (rs u cu f40) →
      4 ≤ (Ess (rs u cu f40)).card ∧ NoFunnel (rs u cu f40) := by
  decide

theorem f40_case33_shared_check :
    ∀ u : Fin 6, ¬ ((Ess (rs u false f40)).card ≤ 2 ∧ (Ess (rs u true f40)).card ≤ 2) := by
  decide

theorem f40_case33_sens_check :
    ∀ u : Fin 6, ∀ cu nc : Bool,
      (Ess (rs u cu f40)).card ≤ 3 →
      (∀ x : Fin 6 → Bool, rs u cu f40 x = !nc → f40 x = !nc) →
      4 ≤ (SensOn f40 (rs u cu f40) nc).card := by
  decide

theorem formula_leaves3_shape {n : ℕ} (F : Formula n) (hl : F.leaves = 3) :
    ∃ (op : Bool) (u : Fin n) (flu : Bool) (G : Formula n) (fl : Bool),
      G.leaves = 2 ∧
      (∀ x, F.eval x = (evalBin op (x u ^^ flu) (G.eval x) ^^ fl)) ∧
      u ∈ F.vars ∧ G.vars ⊆ F.vars := by
  cases F with
  | lit _ _ => simp [Formula.leaves] at hl
  | bin op l r fl =>
    simp only [Formula.leaves] at hl
    have hlp := l.leaves_pos
    have hrp := r.leaves_pos
    by_cases hl1 : l.leaves = 1
    · cases l with
      | lit u flu =>
        exact ⟨op, u, flu, r, fl, by omega, fun x => rfl, by simp [Formula.vars], by intro v hv; simp [Formula.vars, hv]⟩
      | bin _ l1 l2 _ =>
        have := l1.leaves_pos; have := l2.leaves_pos; simp [Formula.leaves] at hl1; omega
    · have hr1 : r.leaves = 1 := by omega
      cases r with
      | lit u flu =>
        refine ⟨op, u, flu, l, fl, by omega, fun x => ?_, by simp [Formula.vars], by intro v hv; simp [Formula.vars, hv]⟩
        simp only [Formula.eval]
        congr 1; cases op <;> simp [evalBin, Bool.and_comm, Bool.or_comm]
      | bin _ r1 r2 _ =>
        have := r1.leaves_pos; have := r2.leaves_pos; simp [Formula.leaves] at hr1; omega

theorem f40_no_formula_6leaves (F : Formula 6) (hev : ∀ x, F.eval x = f40 x)
    (hl : F.leaves ≤ 6)
    (hdup : ∀ (L R : Formula 6), (∀ v, L.leafCount v + R.leafCount v = F.leafCount v) →
      (L.vars ∩ R.vars).card ≤ 1) : False := by
  have hf40_ess : (Ess f40).card = 5 := by decide
  cases F with
  | lit i fl =>
    have hle := (Formula.lit i fl).ess_card_le_leaves
    have heq : (Formula.lit i fl).eval = f40 := funext hev
    rw [heq] at hle; simp [Formula.leaves] at hle; omega
  | bin op L R fl =>
    have hleaves_sum : L.leaves + R.leaves ≤ 6 := hl
    have hLpos := L.leaves_pos
    have hRpos := R.leaves_pos
    have hcap : (L.vars ∩ R.vars).card ≤ 1 := hdup L R (fun _ => rfl)

    have hsym : ∀ (A B : Formula 6),
        (∀ x, (evalBin op (A.eval x) (B.eval x) ^^ fl) = f40 x) →
        A.leaves ≤ B.leaves → A.leaves + B.leaves ≤ 6 → (A.vars ∩ B.vars).card ≤ 1 → False := by
      intro A B hAB hle hsum hABcap
      have hApos := A.leaves_pos
      have hBpos := B.leaves_pos
      have hA_le3 : A.leaves ≤ 3 := by omega

      by_cases hA1 : A.leaves = 1
      · cases A with
        | lit u flu =>

          apply f40_no_const1 u ((!op) ^^ flu)
          refine ⟨(!op) ^^ fl, fun x => ?_⟩
          unfold rs
          rw [← hAB (Function.update x u ((!op) ^^ flu))]
          simp only [Formula.eval, Function.update_self]
          cases op <;> cases flu <;> simp [evalBin]
        | bin _ a1 a2 _ =>
          have := a1.leaves_pos; have := a2.leaves_pos; simp [Formula.leaves] at hA1; omega

      · by_cases hA2 : A.leaves = 2
        · cases A with
          | lit _ _ => simp [Formula.leaves] at hA2
          | bin opA a1 a2 flA =>
            have ha1p := a1.leaves_pos; have ha2p := a2.leaves_pos
            simp only [Formula.leaves] at hA2
            have ha1 : a1.leaves = 1 := by omega
            have ha2 : a2.leaves = 1 := by omega
            cases a1 with
            | bin _ x1 x2 _ => have := x1.leaves_pos; have := x2.leaves_pos; simp [Formula.leaves] at ha1; omega
            | lit u1 f1 =>
              cases a2 with
              | bin _ y1 y2 _ => have := y1.leaves_pos; have := y2.leaves_pos; simp [Formula.leaves] at ha2; omega
              | lit u2 f2 =>

                by_cases hu_eq : u1 = u2
                · subst hu_eq

                  by_cases hc : (Formula.bin opA (.lit u1 f1) (.lit u1 f2) flA).eval (fun _ => false) =
                                (Formula.bin opA (.lit u1 f1) (.lit u1 f2) flA).eval (fun _ => true)
                  ·
                    have hsub : Ess f40 ⊆ B.vars := by
                      intro v hv; by_contra hnv
                      simp only [Ess, Finset.mem_filter, Finset.mem_univ, true_and] at hv
                      apply hv; intro x; unfold rs
                      rw [← hAB, ← hAB]
                      have hBeq : B.eval (Function.update x v false) = B.eval (Function.update x v true) :=
                        B.eval_agree_on_vars _ _ (fun k hk => by
                          have hkv : k ≠ v := fun h => hnv (h ▸ hk)
                          simp [Function.update, hkv])
                      have hAeq : ∀ y : Fin 6 → Bool, (Formula.bin opA (.lit u1 f1) (.lit u1 f2) flA).eval y =
                          (Formula.bin opA (.lit u1 f1) (.lit u1 f2) flA).eval (fun _ => false) := by
                        intro y; cases hy : y u1
                        · simp [Formula.eval, hy]
                        · simpa [Formula.eval, hy] using hc.symm
                      rw [hBeq, hAeq (Function.update x v false), hAeq (Function.update x v true)]
                    have hle4 := (Finset.card_le_card hsub).trans B.vars_card_le_leaves
                    omega
                  ·
                    have hex_ctrl : ∃ cu : Bool, (Formula.bin opA (.lit u1 f1) (.lit u1 f2) flA).eval (fun _ => cu) = !op := by
                      cases h0 : (Formula.bin opA (.lit u1 f1) (.lit u1 f2) flA).eval (fun _ => false) <;>
                      cases h1 : (Formula.bin opA (.lit u1 f1) (.lit u1 f2) flA).eval (fun _ => true) <;>
                      cases op <;> simp_all
                    obtain ⟨cu, hcu⟩ := hex_ctrl
                    apply f40_no_const1 u1 cu
                    refine ⟨(!op) ^^ fl, fun x => ?_⟩
                    unfold rs
                    rw [← hAB]
                    have hA_val : (Formula.bin opA (.lit u1 f1) (.lit u1 f2) flA).eval (Function.update x u1 cu) = !op := by
                      simpa [Formula.eval, Function.update_self] using hcu
                    rw [hA_val]; cases op <;> simp [evalBin]
                ·
                  have hnot_both : u1 ∉ B.vars ∨ u2 ∉ B.vars := by
                    by_contra hboth; push Not at hboth
                    have hsub : ({u1, u2} : Finset (Fin 6)) ⊆ (Formula.bin opA (.lit u1 f1) (.lit u2 f2) flA).vars ∩ B.vars := by
                      intro w hw; simp only [Finset.mem_insert, Finset.mem_singleton] at hw
                      rcases hw with rfl | rfl
                      · exact Finset.mem_inter.mpr ⟨by simp [Formula.vars], hboth.1⟩
                      · exact Finset.mem_inter.mpr ⟨by simp [Formula.vars], hboth.2⟩
                    have h2 : 2 ≤ ((Formula.bin opA (.lit u1 f1) (.lit u2 f2) flA).vars ∩ B.vars).card := by
                      calc 2 = ({u1, u2} : Finset (Fin 6)).card := by simp [hu_eq]
                        _ ≤ _ := Finset.card_le_card hsub
                    omega

                  have hpair : ∃ (u v : Fin 6) (flu flv : Bool),
                      u ≠ v ∧ u ∉ B.vars ∧
                      ∀ x, (evalBin op (evalBin opA (x u ^^ flu) (x v ^^ flv) ^^ flA) (B.eval x) ^^ fl) = f40 x := by
                    rcases hnot_both with h1 | h2
                    · exact ⟨u1, u2, f1, f2, hu_eq, h1, fun x => hAB x⟩
                    · refine ⟨u2, u1, f2, f1, Ne.symm hu_eq, h2, fun x => ?_⟩
                      rw [← hAB x]; simp only [Formula.eval]; congr 3
                      cases opA <;> simp [evalBin, Bool.and_comm, Bool.or_comm]
                  obtain ⟨u, v, flu, flv, huv, hu_nB, hform⟩ := hpair
                  let cu : Bool := (!opA) ^^ flu

                  have hnc_A : ((!opA) ^^ flA) = op := by
                    by_contra hne
                    have hctrl : ((!opA) ^^ flA) = !op := by cases op <;> cases opA <;> cases flA <;> simp_all
                    apply f40_no_const1 u cu
                    refine ⟨(!op) ^^ fl, fun x => ?_⟩
                    unfold rs; rw [← hform]
                    have hinner : (evalBin opA (cu ^^ flu) ((Function.update x u cu) v ^^ flv) ^^ flA) = !op := by
                      rw [← hctrl]; congr 1
                      cases opA <;> cases flu <;> simp [cu, evalBin]
                    simpa [Function.update_self, hinner] using (by cases op <;> simp [evalBin] : (evalBin op (!op) (B.eval (Function.update x u cu)) ^^ fl) = ((!op) ^^ fl))

                  have hrs_B : ∀ x, rs u cu f40 x = (B.xorFlip fl).eval x := by
                    intro x; unfold rs; rw [← hform]
                    have hinner : (evalBin opA (cu ^^ flu) ((Function.update x u cu) v ^^ flv) ^^ flA) = op := by
                      rw [← hnc_A]; congr 1
                      cases opA <;> cases flu <;> simp [cu, evalBin]
                    have hB_eq : B.eval (Function.update x u cu) = B.eval x :=
                      B.eval_agree_on_vars _ _ (fun k hk => by
                        have hku : k ≠ u := fun h => hu_nB (h ▸ hk)
                        simp [Function.update, hku])
                    rw [Function.update_self, hinner, hB_eq, Formula.eval_xorFlip]
                    cases op <;> simp [evalBin]

                  let cv : Bool := (!op) ^^ (flv ^^ flA)
                  have hconst_uv : IsConst (rs v cv (rs u (!cu) f40)) := by
                    refine ⟨(!op) ^^ fl, fun x => ?_⟩
                    unfold rs; rw [← hform]
                    set y := Function.update (Function.update x v cv) u (!cu)
                    have hyu : y u = !cu := by simp [y]
                    have hyv : y v = cv := by simp [y, huv.symm]
                    have hinner : (evalBin opA (y u ^^ flu) (y v ^^ flv) ^^ flA) = !op := by
                      rw [hyu, hyv]
                      cases opA <;> cases flu <;> cases flv <;> cases flA <;> cases op <;> rfl
                    rw [hinner]; cases op <;> simp [evalBin]

                  have heq_uv : rs v (!cv) (rs u (!cu) f40) = rs v (!cv) (rs u cu f40) := by
                    funext x; unfold rs; rw [← hform, ← hform]
                    set y1 := Function.update (Function.update x v (!cv)) u (!cu)
                    set y2 := Function.update (Function.update x v (!cv)) u cu
                    have hy1u : y1 u = !cu := by simp [y1]
                    have hy1v : y1 v = !cv := by simp [y1, huv.symm]
                    have hy2u : y2 u = cu := by simp [y2]
                    have hA1 : (evalBin opA (y1 u ^^ flu) (y1 v ^^ flv) ^^ flA) = op := by
                      rw [hy1u, hy1v]
                      cases opA <;> cases flu <;> cases flv <;> cases flA <;> cases op <;> rfl
                    have hA2 : (evalBin opA (y2 u ^^ flu) (y2 v ^^ flv) ^^ flA) = op := by
                      rw [hy2u, ← hnc_A]; congr 1
                      cases opA <;> cases flu <;> simp [cu, evalBin]
                    have hB12 : B.eval y1 = B.eval y2 :=
                      B.eval_agree_on_vars _ _ (fun k hk => by
                        have hku : k ≠ u := fun h => hu_nB (h ▸ hk)
                        simp [y1, y2, Function.update, hku])
                    rw [hA1, hA2, hB12]

                  obtain ⟨hcard4, hnf_R⟩ := f40_case24_check u v cu cv huv hconst_uv heq_uv

                  have hU3 : HasUProg 6 (rs u cu f40) ((Ess (rs u cu f40)).card - 1) := by
                    have hF := (B.xorFlip fl).to_hasUProg
                    have hfeq : (B.xorFlip fl).eval = rs u cu f40 := funext (fun x => (hrs_B x).symm)
                    rw [hfeq] at hF
                    rcases hF with ⟨Q, hQl, hQc⟩
                    have hBsz : (B.xorFlip fl).size ≤ 3 := by
                      rw [Formula.size_xorFlip]; have := B.leaves_eq_size_add_one; omega
                    exact ⟨Q, by omega, hQc⟩
                  exact no_funnel_lb_ess hnf_R (by omega) hU3

        · have hA3 : A.leaves = 3 := by omega
          have hB3 : B.leaves = 3 := by omega
          obtain ⟨opA, u, flu, A2, flA, hA2l, hAev, huA, hA2v⟩ := formula_leaves3_shape A hA3
          obtain ⟨opB, p, flp, B2, flB, hB2l, hBev, hpB, hB2v⟩ := formula_leaves3_shape B hB3

          have hnot_in : ∀ (X Y : Formula 6) (opX : Bool) (w : Fin 6) (flw : Bool) (X2 : Formula 6) (flX : Bool),
              (∀ x, (evalBin op (X.eval x) (Y.eval x) ^^ fl) = f40 x) →
              (∀ x, X.eval x = (evalBin opX (x w ^^ flw) (X2.eval x) ^^ flX)) →
              X.leaves = 3 → Y.leaves = 3 → w ∉ Y.vars → False := by
            intro X Y opX w flw X2 flX hXY hXev hXl hYl hw_nY
            let cw : Bool := (!opX) ^^ flw

            have hncX : ((!opX) ^^ flX) = op := by
              by_contra hne
              have hctrl : ((!opX) ^^ flX) = !op := by cases op <;> cases opX <;> cases flX <;> simp_all
              apply f40_no_const1 w cw
              refine ⟨(!op) ^^ fl, fun x => ?_⟩
              unfold rs; rw [← hXY, hXev]
              have hinner : (evalBin opX (cw ^^ flw) (X2.eval (Function.update x w cw)) ^^ flX) = !op := by
                rw [← hctrl]; congr 1
                cases opX <;> cases flw <;> simp [cw, evalBin]
              simpa [Function.update_self, hinner] using (by cases op <;> simp [evalBin] : (evalBin op (!op) (Y.eval (Function.update x w cw)) ^^ fl) = ((!op) ^^ fl))

            have hrsY : ∀ x, rs w cw f40 x = (Y.eval x ^^ fl) := by
              intro x; unfold rs; rw [← hXY, hXev]
              have hinner : (evalBin opX (cw ^^ flw) (X2.eval (Function.update x w cw)) ^^ flX) = op := by
                rw [← hncX]; congr 1
                cases opX <;> cases flw <;> simp [cw, evalBin]
              have hYeq : Y.eval (Function.update x w cw) = Y.eval x :=
                Y.eval_agree_on_vars _ _ (fun k hk => by
                  have hkw : k ≠ w := fun h => hw_nY (h ▸ hk)
                  simp [Function.update, hkw])
              rw [Function.update_self, hinner, hYeq]
              cases op <;> simp [evalBin]
            have hY_ess : (Ess (rs w cw f40)).card ≤ 3 := by
              have hfeq : (Y.xorFlip fl).eval = rs w cw f40 :=
                funext fun x => by rw [Formula.eval_xorFlip, hrsY]
              have hle := (Y.xorFlip fl).ess_card_le_leaves
              rw [hfeq, Formula.leaves_xorFlip, hYl] at hle; exact hle
            let nc : Bool := op ^^ fl
            have hdom : ∀ x, rs w cw f40 x = !nc → f40 x = !nc := by
              intro x hx
              rw [hrsY] at hx
              have hYv : Y.eval x = !op := by
                cases op <;> cases fl <;> cases h : Y.eval x <;> simp_all [nc]
              rw [← hXY, hYv]
              cases op <;> cases fl <;> simp [nc, evalBin]
            have hsens4 := f40_case33_sens_check w cw nc hY_ess hdom

            have hsub : SensOn f40 (rs w cw f40) nc ⊆ X.vars := by
              intro i hi
              by_contra hni
              simp only [SensOn, Finset.mem_filter, Finset.mem_univ, true_and] at hi
              rcases hi with ⟨x, hR0, hR1, hfne⟩
              apply hfne
              rw [← hXY, ← hXY]
              have hXeq : X.eval (Function.update x i false) = X.eval (Function.update x i true) :=
                X.eval_agree_on_vars _ _ (fun k hk => by
                  have hki : k ≠ i := fun h => hni (h ▸ hk)
                  simp [Function.update, hki])
              have hY0 : Y.eval (Function.update x i false) = op := by
                rw [hrsY] at hR0
                cases op <;> cases fl <;> cases h : Y.eval (Function.update x i false) <;> simp_all [nc]
              have hY1 : Y.eval (Function.update x i true) = op := by
                rw [hrsY] at hR1
                cases op <;> cases fl <;> cases h : Y.eval (Function.update x i true) <;> simp_all [nc]
              rw [hXeq, hY0, hY1]
            have hle3 : (SensOn f40 (rs w cw f40) nc).card ≤ 3 :=
              (Finset.card_le_card hsub).trans (X.vars_card_le_leaves.trans (by omega))
            omega
          by_cases huB : u ∉ B.vars
          · exact hnot_in A B opA u flu A2 flA hAB hAev hA3 hB3 huB
          · by_cases hpA : p ∉ A.vars
            · refine hnot_in B A opB p flp B2 flB (fun x => ?_) hBev hB3 hA3 hpA
              rw [← hAB x]; congr 1; cases op <;> simp [evalBin, Bool.and_comm, Bool.or_comm]
            ·
              push Not at huB hpA
              have hup : u = p := by
                by_contra hne
                have h2 : 2 ≤ (A.vars ∩ B.vars).card := by
                  calc 2 = ({u, p} : Finset (Fin 6)).card := by simp [hne]
                    _ ≤ _ := Finset.card_le_card (fun w hw => by
                        simp only [Finset.mem_insert, Finset.mem_singleton] at hw
                        rcases hw with rfl | rfl
                        · exact Finset.mem_inter.mpr ⟨huA, huB⟩
                        · exact Finset.mem_inter.mpr ⟨hpA, hpB⟩)
                omega
              subst hup

              let cA : Bool := (!opA) ^^ flu
              let cB : Bool := (!opB) ^^ flp
              by_cases hceq : cA = cB
              ·
                apply f40_no_const1 u cA
                refine ⟨evalBin op ((!opA) ^^ flA) ((!opB) ^^ flB) ^^ fl, fun x => ?_⟩
                unfold rs; rw [← hAB, hAev, hBev]
                have h1 : evalBin opA (cA ^^ flu) (A2.eval (Function.update x u cA)) = !opA := by
                  cases opA <;> cases flu <;> simp [cA, evalBin]
                have h2 : evalBin opB (cA ^^ flp) (B2.eval (Function.update x u cA)) = !opB := by
                  rw [hceq]; cases opB <;> cases flp <;> simp [cB, evalBin]
                simp [Function.update_self, h1, h2]
              ·
                have hcard_cA : (Ess (rs u cA f40)).card ≤ 2 := by
                  have hsub : Ess (rs u cA f40) ⊆ B2.vars := by
                    intro v hv; by_contra hnv
                    simp only [Ess, Finset.mem_filter, Finset.mem_univ, true_and] at hv
                    apply hv; intro x; unfold rs
                    rw [← hAB, ← hAB, hAev, hAev, hBev, hBev]
                    have hA1 : evalBin opA ((Function.update (Function.update x v false) u cA) u ^^ flu)
                        (A2.eval (Function.update (Function.update x v false) u cA)) = !opA := by
                      simp only [Function.update_self]; cases opA <;> cases flu <;> simp [cA, evalBin]
                    have hA2' : evalBin opA ((Function.update (Function.update x v true) u cA) u ^^ flu)
                        (A2.eval (Function.update (Function.update x v true) u cA)) = !opA := by
                      simp only [Function.update_self]; cases opA <;> cases flu <;> simp [cA, evalBin]
                    have hB2eq : B2.eval (Function.update (Function.update x v false) u cA) =
                        B2.eval (Function.update (Function.update x v true) u cA) :=
                      B2.eval_agree_on_vars _ _ (fun k hk => by
                        by_cases hku : k = u
                        · subst hku; simp
                        · have hkv : k ≠ v := fun h => hnv (h ▸ hk)
                          simp [Function.update, hku, hkv])
                    rw [hA1, hA2', hB2eq]
                    simp only [Function.update_self]
                  exact (Finset.card_le_card hsub).trans (B2.vars_card_le_leaves.trans (by omega))
                have hcard_cB : (Ess (rs u cB f40)).card ≤ 2 := by
                  have hsub : Ess (rs u cB f40) ⊆ A2.vars := by
                    intro v hv; by_contra hnv
                    simp only [Ess, Finset.mem_filter, Finset.mem_univ, true_and] at hv
                    apply hv; intro x; unfold rs
                    rw [← hAB, ← hAB, hAev, hAev, hBev, hBev]
                    have hB1 : evalBin opB ((Function.update (Function.update x v false) u cB) u ^^ flp)
                        (B2.eval (Function.update (Function.update x v false) u cB)) = !opB := by
                      simp only [Function.update_self]; cases opB <;> cases flp <;> simp [cB, evalBin]
                    have hB2' : evalBin opB ((Function.update (Function.update x v true) u cB) u ^^ flp)
                        (B2.eval (Function.update (Function.update x v true) u cB)) = !opB := by
                      simp only [Function.update_self]; cases opB <;> cases flp <;> simp [cB, evalBin]
                    have hA2eq : A2.eval (Function.update (Function.update x v false) u cB) =
                        A2.eval (Function.update (Function.update x v true) u cB) :=
                      A2.eval_agree_on_vars _ _ (fun k hk => by
                        by_cases hku : k = u
                        · subst hku; simp
                        · have hkv : k ≠ v := fun h => hnv (h ▸ hk)
                          simp [Function.update, hku, hkv])
                    rw [hB1, hB2', hA2eq]
                    simp only [Function.update_self]
                  exact (Finset.card_le_card hsub).trans (A2.vars_card_le_leaves.trans (by omega))
                apply f40_case33_shared_check u
                cases hcA : cA <;> cases hcB : cB
                · exact absurd (hcA.trans hcB.symm) hceq
                · exact ⟨by rwa [hcA] at hcard_cA, by rwa [hcB] at hcard_cB⟩
                · exact ⟨by rwa [hcB] at hcard_cB, by rwa [hcA] at hcard_cA⟩
                · exact absurd (hcA.trans hcB.symm) hceq
    by_cases hLR : L.leaves ≤ R.leaves
    · exact hsym L R hev hLR hleaves_sum hcap
    · refine hsym R L (fun x => ?_) (by omega) (by omega) (by rwa [Finset.inter_comm])
      rw [← hev x]; simp only [Formula.eval]; congr 1
      cases op <;> simp [evalBin, Bool.and_comm, Bool.or_comm]

theorem lb_T6_40 : ¬ HasUProg 6 (rs 4 false T6) 5 := by
  intro h
  change HasUProg 6 f40 5 at h
  obtain ⟨P, hPlen, hm⟩ := exists_min h
  have hnf : NoFunnel f40 := by decide
  have hf40_ess : (Ess f40).card = 5 := by decide
  have hnot4 : ¬ HasUProg 6 f40 4 := by
    have h4 := no_funnel_lb_ess hnf (by omega)
    rwa [hf40_ess] at h4
  have hlen5 : P.steps.length = 5 := by
    by_contra hne
    exact hnot4 ⟨P, by omega, hm.1⟩
  have hpos : 1 ≤ P.steps.length := by omega
  have hwf := min_wf hm
  have hout := min_out_ge hm hpos
  have hout_last := min_out_eq_last hm hpos
  have heqb := extra_fanout_bound hm hpos
  obtain ⟨v0, hv0_ess, _, hv0_fan⟩ := no_funnel_first_gate hm hpos hnf
  have hsum_in_ge1 : 1 ≤ ∑ i ∈ Ess f40, (fanout P.steps i.val - 1) := by
    have := Finset.single_le_sum (f := fun i : Fin 6 => fanout P.steps i.val - 1)
      (fun _ _ => Nat.zero_le _) hv0_ess
    omega
  have hsum_in_le1 : ∑ i ∈ Ess f40, (fanout P.steps i.val - 1) ≤ 1 := by omega
  have hsum_g_eq0 : ∑ j ∈ (Finset.range P.steps.length).erase (P.out - 6), (fanout P.steps (6 + j) - 1) = 0 := by
    omega

  have hfan1 : ∀ g < P.steps.length, fanout P.steps (6 + g) ≤ 1 := by
    intro g hg
    by_cases hgo : g = P.out - 6
    ·
      have hg4 : g = P.steps.length - 1 := by omega
      have h0 : fanout P.steps (6 + g) = 0 := by
        unfold fanout; rw [List.countP_eq_zero]
        intro s hs
        obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp hs
        have hwk := hwf k hk
        simp only [reads, Bool.or_eq_true, beq_iff_eq]; omega
      omega
    · have hmem : g ∈ (Finset.range P.steps.length).erase (P.out - 6) :=
        Finset.mem_erase.mpr ⟨hgo, Finset.mem_range.mpr hg⟩
      have hle := Finset.single_le_sum
        (f := fun j => fanout P.steps (6 + j) - 1) (fun _ _ => Nat.zero_le _) hmem
      omega
  obtain ⟨F, hFev, hFsz, hFlc⟩ := uprog_to_formula P hwf hout hfan1
  have hFev' : ∀ x, F.eval x = f40 x := fun x => (hFev x).trans (hm.1 x)
  have hFleaves : F.leaves ≤ 6 := by rw [F.leaves_eq_size_add_one]; omega

  have hlc_zero_noness : ∀ i : Fin 6, i ∉ Ess f40 → F.leafCount i = 0 := by
    intro i hni
    have hfi0 : fanout P.steps i.val = 0 := by
      by_contra hne
      exact hni (min_reads_ess hm i (by omega))
    have := hFlc i; omega
  apply f40_no_formula_6leaves F hFev' hFleaves
  intro L R hsplit
  have hsub : L.vars ∩ R.vars ⊆ (Ess f40).filter (fun i => 2 ≤ F.leafCount i) := by
    intro i hi
    obtain ⟨hiL, hiR⟩ := Finset.mem_inter.mp hi
    have hL1 := (Formula.mem_vars_iff_leafCount_pos i L).mp hiL
    have hR1 := (Formula.mem_vars_iff_leafCount_pos i R).mp hiR
    have hF2 : 2 ≤ F.leafCount i := by have := hsplit i; omega
    have hi_ess : i ∈ Ess f40 := by
      by_contra hni; have := hlc_zero_noness i hni; omega
    exact Finset.mem_filter.mpr ⟨hi_ess, hF2⟩
  have hcard_le : ((Ess f40).filter (fun i => 2 ≤ F.leafCount i)).card ≤
      ∑ i ∈ Ess f40, (fanout P.steps i.val - 1) := by
    calc ((Ess f40).filter (fun i => 2 ≤ F.leafCount i)).card
        = ∑ i ∈ (Ess f40).filter (fun i => 2 ≤ F.leafCount i), 1 := by simp
      _ ≤ ∑ i ∈ (Ess f40).filter (fun i => 2 ≤ F.leafCount i), (fanout P.steps i.val - 1) := by
          refine Finset.sum_le_sum fun i hi => ?_
          have h2 := (Finset.mem_filter.mp hi).2
          have := hFlc i; omega
      _ ≤ ∑ i ∈ Ess f40, (fanout P.steps i.val - 1) :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) (fun _ _ _ => Nat.zero_le _)
  exact (Finset.card_le_card hsub).trans (hcard_le.trans hsum_in_le1)

def swap2345 : Fin 6 → Fin 6
  | ⟨0, _⟩ => 0
  | ⟨1, _⟩ => 1
  | ⟨2, _⟩ => 3
  | ⟨3, _⟩ => 2
  | ⟨4, _⟩ => 5
  | ⟨5, _⟩ => 4

def initSwap2345 : List Val :=
  [.wire 0 false, .wire 1 false, .wire 3 false, .wire 2 false, .wire 5 false, .wire 4 false]

theorem T6_50_swap (y : Fin 6 → Bool) : rs 5 false T6 (fun i => y (swap2345 i)) = rs 4 false T6 y := by
  revert y; decide

theorem lb_T6_50 : ¬ HasUProg 6 (rs 5 false T6) 5 := by
  intro h
  rcases h with ⟨P, hPlen, hPcomp⟩
  apply lb_T6_40
  refine ⟨restrictProg (m := 6) P initSwap2345, ?_, ?_⟩
  · have hlen := restrictProg_len (m := 6) P initSwap2345
    omega
  · intro y
    rw [restrictProg_eval P initSwap2345 (by decide) rfl (fun z i => z (swap2345 i))]
    · rw [hPcomp, T6_50_swap]
    · intro z k
      match k with
      | 0 => simp [initSwap2345, swap2345, Val.eval]
      | 1 => simp [initSwap2345, swap2345, Val.eval]
      | 2 => simp [initSwap2345, swap2345, Val.eval]
      | 3 => simp [initSwap2345, swap2345, Val.eval]
      | 4 => simp [initSwap2345, swap2345, Val.eval]
      | 5 => simp [initSwap2345, swap2345, Val.eval]
      | k + 6 =>
        rw [List.getD_eq_default _ _ (by simp),
            List.getD_eq_default _ _ (by simp [initSwap2345])]
        rfl

def Val.isWire (u : ℕ) : Val → Bool
  | .cst _ => false
  | .wire i _ => i == u

theorem Val.isWire_xorFlip (u : ℕ) (v : Val) (fl : Bool) :
    (v.xorFlip fl).isWire u = v.isWire u := by
  cases fl <;> cases v <;> rfl

theorem simpBin_flip_cst_left (ka kb : ℕ) (op b : Bool) (va vb : Val)
    (hnc : (simpBin ka op (.cst b) va).2.isCst = false) :
    (simpBin kb op (.cst (!b)) vb).2.isCst = true ∧ (simpBin ka op (.cst b) va).2 = va := by
  cases op <;> cases b <;> simp [simpBin, Val.isCst] at hnc ⊢

theorem simpBin_flip_cst_right (ka kb : ℕ) (op b : Bool) (va vb : Val)
    (hnc : (simpBin ka op va (.cst b)).2.isCst = false) :
    (simpBin kb op vb (.cst (!b))).2.isCst = true ∧ (simpBin ka op va (.cst b)).2 = va := by
  cases va with
  | cst ca => cases op <;> cases b <;> cases ca <;> simp [simpBin, Val.isCst] at hnc
  | wire ia fia =>
    cases vb with
    | cst cb => cases op <;> cases b <;> cases cb <;> simp [simpBin, Val.isCst] at hnc ⊢
    | wire ib fib => cases op <;> cases b <;> simp [simpBin, Val.isCst] at hnc ⊢

theorem flip_cst_of_noncst (st : Step) (_hne : st.a ≠ st.b) (w : ℕ) (b : Bool)
    (Va Vb : List Val) (ka kb : ℕ)
    (hr : reads w st = true)
    (hva : Va.getD w (.cst false) = .cst b)
    (hvb : Vb.getD w (.cst false) = .cst (!b))
    (hnc : (elimStep ka Va st).2.isCst = false) :
    (elimStep kb Vb st).2.isCst = true ∧
    ((st.a = w ∧ (elimStep ka Va st).2 = (Va.getD st.b (.cst false)).xorFlip st.fb) ∨
     (st.b = w ∧ (elimStep ka Va st).2 = (Va.getD st.a (.cst false)).xorFlip st.fa)) := by
  have hxf : ∀ (c fl : Bool), (Val.cst c).xorFlip fl = .cst (c ^^ fl) := by
    intro c fl; cases c <;> cases fl <;> rfl
  have hxneg : ∀ (c fl : Bool), ((!c) ^^ fl) = !(c ^^ fl) := by
    intro c fl; cases c <;> cases fl <;> rfl
  simp only [reads, Bool.or_eq_true, beq_iff_eq] at hr
  rcases hr with ha | hb
  · have hva' : Va.getD st.a (.cst false) = .cst b := by rw [ha, hva]
    have hvb' : Vb.getD st.a (.cst false) = .cst (!b) := by rw [ha, hvb]
    simp only [elimStep, hva', hvb', hxf, hxneg] at hnc ⊢
    obtain ⟨h1, h2⟩ := simpBin_flip_cst_left ka kb st.op (b ^^ st.fa)
      ((Va.getD st.b (.cst false)).xorFlip st.fb) ((Vb.getD st.b (.cst false)).xorFlip st.fb) hnc
    exact ⟨h1, Or.inl ⟨ha, h2⟩⟩
  · have hva' : Va.getD st.b (.cst false) = .cst b := by rw [hb, hva]
    have hvb' : Vb.getD st.b (.cst false) = .cst (!b) := by rw [hb, hvb]
    simp only [elimStep, hva', hvb', hxf, hxneg] at hnc ⊢
    obtain ⟨h1, h2⟩ := simpBin_flip_cst_right ka kb st.op (b ^^ st.fb)
      ((Va.getD st.a (.cst false)).xorFlip st.fa) ((Vb.getD st.a (.cst false)).xorFlip st.fa) hnc
    exact ⟨h1, Or.inr ⟨hb, h2⟩⟩

theorem elimStep_cst_of_both_cst (k : ℕ) (V : List Val) (st : Step)
    (ha : (V.getD st.a (.cst false)).isCst = true)
    (hb : (V.getD st.b (.cst false)).isCst = true) :
    (elimStep k V st).2.isCst = true := by
  cases hva : V.getD st.a (.cst false) with
  | wire _ _ => rw [hva] at ha; simp [Val.isCst] at ha
  | cst ca =>
    cases hvb : V.getD st.b (.cst false) with
    | wire _ _ => rw [hvb] at hb; simp [Val.isCst] at hb
    | cst cb =>
      simp only [elimStep, hva, hvb]
      cases st.fa <;> cases st.fb <;> (simp [Val.xorFlip, Val.neg, simpBin, Val.isCst]; split_ifs <;> rfl)

theorem elimList_fanout_emitted_aux (m u : ℕ) (gs : List Step) (vals : List Val) (acc : List Step)
    (hwf : ∀ j (hj : j < gs.length), gs[j].a < vals.length + j ∧ gs[j].b < vals.length + j) :
    fanout (elimList m gs vals acc).2 u =
      fanout acc u + gs.countP (fun st =>
        let V := (elimList m gs vals acc).1
        !(isDropped V st) && ((V.getD st.a (.cst false)).isWire u || (V.getD st.b (.cst false)).isWire u)) := by
  induction gs generalizing vals acc with
  | nil => simp [elimList, fanout]
  | cons st gs ih =>
    have h0 := hwf 0 (by simp)
    simp only [List.getElem_cons_zero, Nat.add_zero] at h0
    set sr := elimStep (m + acc.length) vals st
    set V := (elimList m gs (vals ++ [sr.2]) (acc ++ sr.1.toList)).1
    have hwf' : ∀ j (hj : j < gs.length),
        gs[j].a < (vals ++ [sr.2]).length + j ∧ gs[j].b < (vals ++ [sr.2]).length + j := by
      intro j hj
      have hj' := hwf (j + 1) (by simp; omega)
      simp only [List.getElem_cons_succ, List.length_append, List.length_singleton] at hj' ⊢
      exact ⟨by omega, by omega⟩
    have hrec := ih (vals ++ [sr.2]) (acc ++ sr.1.toList) hwf'
    have hva : vals.getD st.a (.cst false) = V.getD st.a (.cst false) := by
      have h1 := elimList_getD_lt m gs (vals ++ [sr.2]) (acc ++ sr.1.toList) st.a (by simp; omega)
      rw [List.getD_append _ _ _ _ h0.1] at h1; exact h1.symm
    have hvb : vals.getD st.b (.cst false) = V.getD st.b (.cst false) := by
      have h1 := elimList_getD_lt m gs (vals ++ [sr.2]) (acc ++ sr.1.toList) st.b (by simp; omega)
      rw [List.getD_append _ _ _ _ h0.2] at h1; exact h1.symm
    have hstep_count : fanout sr.1.toList u =
        if !(isDropped V st) && ((V.getD st.a (.cst false)).isWire u || (V.getD st.b (.cst false)).isWire u) then 1 else 0 := by
      have hsr : sr = elimStep (m + acc.length) V st := by simp only [sr, elimStep, hva, hvb]
      have hnd : sr.1.isNone = isDropped V st := by
        rw [hsr]; unfold isDropped elimStep; exact simpBin_isNone_indep (m + acc.length) 0 st.op _ _
      rw [hsr]
      unfold elimStep at hnd ⊢
      have hfa := Val.isWire_xorFlip u (V.getD st.a (.cst false)) st.fa
      have hfb := Val.isWire_xorFlip u (V.getD st.b (.cst false)) st.fb
      rw [← hfa, ← hfb]
      unfold isDropped elimStep
      generalize (V.getD st.a (.cst false)).xorFlip st.fa = va
      generalize (V.getD st.b (.cst false)).xorFlip st.fb = vb
      cases va with
      | cst ca =>
        cases vb <;> (dsimp [simpBin]; by_cases h : ca = st.op <;> simp [h, Option.toList_none, fanout, Val.isWire])
      | wire ia fia =>
        cases vb with
        | cst cb => dsimp [simpBin]; by_cases h : cb = st.op <;> simp [h, Option.toList_none, fanout, Val.isWire]
        | wire ib fib =>
          dsimp [simpBin]
          by_cases hab : ia = ib
          · subst hab; by_cases hff : fia = fib <;> simp [hff, fanout]
          · simp [hab, fanout, reads, Val.isWire]
    change fanout (elimList m gs (vals ++ [sr.2]) (acc ++ sr.1.toList)).2 u =
      fanout acc u + (st :: gs).countP (fun s => !(isDropped V s) && ((V.getD s.a (.cst false)).isWire u || (V.getD s.b (.cst false)).isWire u))
    rw [hrec]
    have hacc_app : fanout (acc ++ sr.1.toList) u = fanout acc u + fanout sr.1.toList u := by
      unfold fanout; exact List.countP_append
    rw [hacc_app, hstep_count, List.countP_cons]
    dsimp only [V]
    split_ifs <;> omega

theorem elimList_fanout_emitted {n m : ℕ} (gs : List Step) (init : List Val)
    (hlen : init.length = n) (hwf : StepsWF n gs) (u : ℕ) :
    fanout (elimList m gs init []).2 u =
      gs.countP (fun st =>
        let V := (elimList m gs init []).1
        !(isDropped V st) && ((V.getD st.a (.cst false)).isWire u || (V.getD st.b (.cst false)).isWire u)) := by
  have h := elimList_fanout_emitted_aux m u gs init [] (fun j hj => by have := hwf j hj; exact ⟨by omega, by omega⟩)
  simpa [fanout] using h

def init00_6 : List Val :=
  [.cst false, .cst false, .wire 2 false, .wire 3 false, .wire 4 false, .wire 5 false]

theorem restrict00_computes {P : UProg 6} {f : (Fin 6 → Bool) → Bool} (hc : Computes P f) :
    Computes (restrictProg (m := 6) P init00_6) (rs 0 false (rs 1 false f)) := by
  intro y
  rw [restrictProg_eval P init00_6 (by decide) rfl (fun z => Function.update (Function.update z 0 false) 1 false)]
  · exact hc _
  · intro z k
    match k with
    | 0 => simp [init00_6, Val.eval]
    | 1 => simp [init00_6, Val.eval]
    | 2 => simp [init00_6, Val.eval]
    | 3 => simp [init00_6, Val.eval]
    | 4 => simp [init00_6, Val.eval]
    | 5 => simp [init00_6, Val.eval]
    | k + 6 =>
      rw [List.getD_eq_default _ _ (by simp), List.getD_eq_default _ _ (by simp [init00_6])]
      rfl

theorem runSteps_eval_eq_of_elim_cst {n : ℕ} (P : UProg n) (init : List Val)
    (hvalid : ∀ v ∈ init, v.Valid (n + 0)) (hlen : init.length = n)
    (lift : (Fin n → Bool) → (Fin n → Bool))
    (hlift : ∀ (y : Fin n → Bool) (k : ℕ),
      (List.ofFn (lift y)).getD k false = (init.getD k (.cst false)).eval (List.ofFn y))
    (w : ℕ) (c : Bool) (hcst : (elimList n P.steps init []).1.getD w (.cst false) = .cst c)
    (y : Fin n → Bool) :
    (runSteps P.steps (List.ofFn (lift y))).getD w false = c := by
  have hsound := (elimList_sound n P.steps init [] hvalid).2 y (List.ofFn (lift y))
    (by simp [hlen]) (by simpa [runSteps] using hlift y)
  rw [hsound.2 w, hcst]; rfl

theorem T6_nf : NoFunnel T6 := by decide
theorem T6_ess_card : (Ess T6).card = 6 := by decide
theorem T6_all_ess (v : Fin 6) : v ∈ Ess T6 := by fin_cases v <;> decide
theorem T6_a0_nf : NoFunnel (rs 0 false T6) := by decide
theorem T6_a0_not0 : (0 : Fin 6) ∉ Ess (rs 0 false T6) := by decide
theorem T6_a0_nc : ¬ IsConst (rs 0 false T6) := by decide
theorem T6_a1_nc : ¬ IsConst (rs 0 true T6) := by decide
theorem T6_00_nc : ¬ IsConst (rs 0 false (rs 1 false T6)) := by decide
theorem T6_a1_ess_card : (Ess (rs 0 true T6)).card = 4 := by decide
theorem T6_00_ess_card : (Ess (rs 0 false (rs 1 false T6))).card = 4 := by decide
theorem T6_a1_not_ind : ∀ v : Fin 6, v ≠ 0 → v ≠ 1 → ¬ Ind v (rs 0 true T6) := by decide
theorem init1_lift6 (z : Fin 6 → Bool) (k : ℕ) :
    (List.ofFn (Function.update z 0 true)).getD k false =
    ((restrictOneInit 6 0 true).getD k (.cst false)).eval (List.ofFn z) := by
  by_cases hk : k < 6
  · rw [List.getD_eq_getElem _ _ (by simp [hk]), List.getElem_ofFn, restrictOneInit_getD 6 0 true k hk]
    by_cases hk0 : k = 0
    · simp [hk0, Val.eval]
    · have hfin : (⟨k, hk⟩ : Fin 6) ≠ 0 := fun h => hk0 (congrArg Fin.val h)
      simp only [Fin.val_zero, hk0, ↓reduceIte, Function.update, hfin, dite_false, Val.eval, Bool.xor_false]
      rw [List.getD_eq_getElem _ _ (by simp [hk]), List.getElem_ofFn]
  · rw [List.getD_eq_default _ _ (by simp; omega), List.getD_eq_default _ _ (by simp [restrictOneInit]; omega)]; rfl

theorem init00_lift6 (z : Fin 6 → Bool) (k : ℕ) :
    (List.ofFn (Function.update (Function.update z 0 false) 1 false)).getD k false =
    (init00_6.getD k (.cst false)).eval (List.ofFn z) := by
  match k with
  | 0 => simp [init00_6, Val.eval]
  | 1 => simp [init00_6, Val.eval]
  | 2 => simp [init00_6, Val.eval]
  | 3 => simp [init00_6, Val.eval]
  | 4 => simp [init00_6, Val.eval]
  | 5 => simp [init00_6, Val.eval]
  | k + 6 =>
    rw [List.getD_eq_default _ _ (by simp), List.getD_eq_default _ _ (by simp [init00_6])]
    rfl

theorem T6_x00_ne_x10 :
    T6 (fun i => if i = 2 then true else false) ≠
    T6 (Function.update (fun i => if i = 2 then true else false) 0 true) := by decide

theorem five_drops_of_r_cst {P : UProg 6} {f : (Fin 6 → Bool) → Bool}
    (hm : IsMin P f) (hwf : StepsWF 6 P.steps)
    (g1 g2 ra rb : Fin P.steps.length)
    (hg12_ne : g1 ≠ g2) (hrg2 : reads 0 (P.steps.get g2) = true)
    (hg2_reads_g1 : reads (6 + g1.val) (P.steps.get g2) = true)
    (hra1 : ra ≠ g1) (hra2 : ra ≠ g2) (hrb1 : rb ≠ g1) (hrb2 : rb ≠ g2) (hrab : ra ≠ rb)
    (hrar : reads (6 + g1.val) (P.steps.get ra) = true ∨ reads (6 + g2.val) (P.steps.get ra) = true)
    (hrbr : reads (6 + g1.val) (P.steps.get rb) = true ∨ reads (6 + g2.val) (P.steps.get rb) = true)
    (initX : List Val) (fX : (Fin 6 → Bool) → Bool)
    (hlenX : initX.length = 6)
    (hcX : Computes (restrictProg (m := 6) P initX) fX) (hncX : ¬ IsConst fX)
    (hXg1 : ((elimList 6 P.steps initX []).1.getD (6 + g1.val) (.cst false)).isCst = true)
    (hXg2 : ((elimList 6 P.steps initX []).1.getD (6 + g2.val) (.cst false)).isCst = true)
    (hdg1 : isDropped (elimList 6 P.steps initX []).1 (P.steps.get g1) = true)
    (hdg2 : isDropped (elimList 6 P.steps initX []).1 (P.steps.get g2) = true)
    (hrac : ((elimList 6 P.steps initX []).1.getD (6 + ra.val) (.cst false)).isCst = true) :
    5 ≤ elimDrops 6 P.steps initX [] := by
  set VX := (elimList 6 P.steps initX []).1
  rw [elimDrops_eq_countP P.steps initX hlenX hwf]
  change 5 ≤ P.steps.countP (isDropped VX)
  have hra_ne_out : 6 + ra.val ≠ P.out := by
    intro heq; apply hncX; apply isConst_of_out_cst P initX fX hcX; rw [← heq]; exact hrac
  have hfan_ra := min_gate_used hm ra.val ra.isLt hra_ne_out
  obtain ⟨r', hr'⟩ := Finset.one_le_card.mp (by rw [← list_countP_eq_fin_card]; exact hfan_ra)
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hr'
  have hr'_gt : ra.val < r'.val := by
    have := hwf r'.val r'.isLt
    have h1 : reads (6 + ra.val) P.steps[r'.val] = true := hr'
    simp only [reads, Bool.or_eq_true, beq_iff_eq] at h1; omega
  have hra_gt_g1 : g1.val < ra.val := by
    have := hwf ra.val ra.isLt
    rcases hrar with h | h
    · have h1 : reads (6 + g1.val) P.steps[ra.val] = true := h
      simp only [reads, Bool.or_eq_true, beq_iff_eq] at h1; omega
    · have hg2_gt_g1 : g1.val < g2.val := by
        have := hwf g2.val g2.isLt
        have h1 : reads (6 + g1.val) P.steps[g2.val] = true := hg2_reads_g1
        simp only [reads, Bool.or_eq_true, beq_iff_eq] at h1; omega
      have h1 : reads (6 + g2.val) P.steps[ra.val] = true := h
      simp only [reads, Bool.or_eq_true, beq_iff_eq] at h1; omega
  have hdrop_ra : isDropped VX (P.steps.get ra) = true := by
    rcases hrar with h | h
    · exact isDropped_of_reads_cst VX (P.steps.get ra) (6 + g1.val) h hXg1
    · exact isDropped_of_reads_cst VX (P.steps.get ra) (6 + g2.val) h hXg2
  have hdrop_rb : isDropped VX (P.steps.get rb) = true := by
    rcases hrbr with h | h
    · exact isDropped_of_reads_cst VX (P.steps.get rb) (6 + g1.val) h hXg1
    · exact isDropped_of_reads_cst VX (P.steps.get rb) (6 + g2.val) h hXg2
  have hdrop_r' : isDropped VX (P.steps.get r') = true :=
    isDropped_of_reads_cst VX (P.steps.get r') (6 + ra.val) hr' hrac
  by_cases hrr' : r' = rb
  · rw [hrr'] at hr' hr'_gt hdrop_r'
    have hrbc : (VX.getD (6 + rb.val) (.cst false)).isCst = true := by
      obtain ⟨kr, _, hvalr, _⟩ := elimList_val_at P.steps initX hlenX hwf rb.val rb.isLt
      dsimp only [VX]; rw [hvalr]
      have h1 : reads (6 + ra.val) P.steps[rb.val] = true := hr'
      have h2 : ∃ w, w ≠ 6 + ra.val ∧ reads w P.steps[rb.val] = true ∧ (VX.getD w (.cst false)).isCst = true := by
        rcases hrbr with h | h
        · exact ⟨6 + g1.val, by omega, h, hXg1⟩
        · exact ⟨6 + g2.val, fun heq => hra2 (Fin.ext (by omega)), h, hXg2⟩
      obtain ⟨w, hwna, hrw, hwc⟩ := h2
      simp only [reads, Bool.or_eq_true, beq_iff_eq] at h1 hrw
      have ha_c : (VX.getD P.steps[rb.val].a (.cst false)).isCst = true := by
        rcases h1 with h1' | h1' <;> rcases hrw with h2' | h2'
        · exact absurd (h2'.symm.trans h1') hwna
        · rw [h1']; exact hrac
        · rw [h2']; exact hwc
        · exact absurd (h2'.symm.trans h1') hwna
      have hb_c : (VX.getD P.steps[rb.val].b (.cst false)).isCst = true := by
        rcases h1 with h1' | h1' <;> rcases hrw with h2' | h2'
        · exact absurd (h2'.symm.trans h1') hwna
        · rw [h2']; exact hwc
        · rw [h1']; exact hrac
        · exact absurd (h2'.symm.trans h1') hwna
      exact elimStep_cst_of_both_cst kr VX P.steps[rb.val] ha_c hb_c
    have hrb_ne_out : 6 + rb.val ≠ P.out := by
      intro heq; apply hncX; apply isConst_of_out_cst P initX fX hcX; rw [← heq]; exact hrbc
    have hfan_rb := min_gate_used hm rb.val rb.isLt hrb_ne_out
    obtain ⟨r'', hr''⟩ := Finset.one_le_card.mp (by rw [← list_countP_eq_fin_card]; exact hfan_rb)
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hr''
    have hr''_gt : rb.val < r''.val := by
      have := hwf r''.val r''.isLt
      have h1 : reads (6 + rb.val) P.steps[r''.val] = true := hr''
      simp only [reads, Bool.or_eq_true, beq_iff_eq] at h1; omega
    have hne_g2_r'' : g2 ≠ r'' := by
      intro heq
      rw [← heq] at hr'' hr''_gt
      have hrb_gt_g1 : g1.val < rb.val := by omega
      have h0' : reads 0 P.steps[g2.val] = true := hrg2
      have h1' : reads (6 + g1.val) P.steps[g2.val] = true := hg2_reads_g1
      have h2' : reads (6 + rb.val) P.steps[g2.val] = true := hr''
      simp only [reads, Bool.or_eq_true, beq_iff_eq] at h0' h1' h2'
      omega
    have hne_g1_r'' : g1 ≠ r'' := fun h => by have := congrArg Fin.val h; omega
    have hne_ra_r'' : ra ≠ r'' := fun h => by have := congrArg Fin.val h; omega
    have hne_rb_r'' : rb ≠ r'' := fun h => by have := congrArg Fin.val h; omega
    have hcard5 : ({g1, g2, ra, rb, r''} : Finset (Fin P.steps.length)).card = 5 := by
      simp [hg12_ne, Ne.symm hra1, Ne.symm hrb1, hne_g1_r'', Ne.symm hra2, Ne.symm hrb2, hne_g2_r'',
        hrab, hne_ra_r'', hne_rb_r'']
    rw [← hcard5]; apply countP_ge_card_of_subset
    intro j hj; simp only [Finset.mem_insert, Finset.mem_singleton] at hj
    rcases hj with h | h | h | h | h <;> rw [h]
    · exact hdg1
    · exact hdg2
    · exact hdrop_ra
    · exact hdrop_rb
    · exact isDropped_of_reads_cst VX (P.steps.get r'') (6 + rb.val) hr'' hrbc
  · have hne_g1_r' : g1 ≠ r' := fun h => by have := congrArg Fin.val h; omega
    have hne_ra_r' : ra ≠ r' := fun h => by have := congrArg Fin.val h; omega
    have hne_g2_r' : g2 ≠ r' := by
      intro heq
      rw [← heq] at hr'
      have h0' : reads 0 P.steps[g2.val] = true := hrg2
      have h1' : reads (6 + g1.val) P.steps[g2.val] = true := hg2_reads_g1
      have h2' : reads (6 + ra.val) P.steps[g2.val] = true := hr'
      simp only [reads, Bool.or_eq_true, beq_iff_eq] at h0' h1' h2'
      omega
    have hcard5 : ({g1, g2, ra, rb, r'} : Finset (Fin P.steps.length)).card = 5 := by
      simp [hg12_ne, Ne.symm hra1, Ne.symm hrb1, hne_g1_r', Ne.symm hra2, Ne.symm hrb2, hne_g2_r',
        hrab, hne_ra_r', Ne.symm hrr']
    rw [← hcard5]; apply countP_ge_card_of_subset
    intro j hj; simp only [Finset.mem_insert, Finset.mem_singleton] at hj
    rcases hj with h | h | h | h | h <;> rw [h]
    · exact hdg1
    · exact hdg2
    · exact hdrop_ra
    · exact hdrop_rb
    · exact hdrop_r'

theorem lb_T6_case2 (P : UProg 6) (hm : IsMin P T6) (hwf : StepsWF 6 P.steps)
    (hout : 6 ≤ P.out ∧ P.out < 6 + P.steps.length) (hlen7 : P.steps.length = 7)
    (g1 g2 : Fin P.steps.length) (hg12 : g1.val < g2.val)
    (hrg1 : reads 0 (P.steps.get g1) = true) (hrg2 : reads 0 (P.steps.get g2) = true)
    (honly0 : ∀ j : Fin P.steps.length, reads 0 (P.steps.get j) = true ↔ j = g1 ∨ j = g2)
    (v : Fin 6) (hv_ne0 : v ≠ 0)
    (hg12_reads_v : reads v.val (P.steps.get g1) = true ∨ reads v.val (P.steps.get g2) = true)
    (hno_other_v : ∀ j : Fin P.steps.length, j ≠ g1 → j ≠ g2 → reads v.val (P.steps.get j) = false)
    (hV1_g1_cst : ((elimList 6 P.steps (restrictOneInit 6 0 true) []).1.getD (6 + g1.val) (.cst false)).isCst = true)
    (hV1_g2_cst : ((elimList 6 P.steps (restrictOneInit 6 0 true) []).1.getD (6 + g2.val) (.cst false)).isCst = true)
    (hdrops1_le4 : elimDrops 6 P.steps (restrictOneInit 6 0 true) [] ≤ 4)
    (r1 r2 : Fin P.steps.length) (hr12_ne : r1 ≠ r2)
    (hr1_g1 : r1 ≠ g1) (hr1_g2 : r1 ≠ g2) (hr2_g1 : r2 ≠ g1) (hr2_g2 : r2 ≠ g2)
    (hr1_reads : reads (6 + g1.val) (P.steps.get r1) = true ∨ reads (6 + g2.val) (P.steps.get r1) = true)
    (hr2_reads : reads (6 + g1.val) (P.steps.get r2) = true ∨ reads (6 + g2.val) (P.steps.get r2) = true)
    (hg2_reads_g1 : reads (6 + g1.val) (P.steps.get g2) = true) : False := by
  have hg12_ne : g1 ≠ g2 := fun h => by have := congrArg Fin.val h; omega
  set init1 := restrictOneInit 6 0 true
  set V1 := (elimList 6 P.steps init1 []).1
  have hV1_0 : V1.getD 0 (.cst false) = .cst true := by
    rw [elimList_getD_lt 6 P.steps init1 [] 0 (by simp [init1, restrictOneInit])]
    rw [restrictOneInit_getD 6 0 true 0 (by omega)]; rfl
  have hg2_not_v : reads v.val (P.steps.get g2) = false := by
    have hne_ab := (hwf g2.val g2.isLt).2.2
    have h0 : reads 0 P.steps[g2.val] = true := hrg2
    have h1 : reads (6 + g1.val) P.steps[g2.val] = true := hg2_reads_g1
    simp only [reads, Bool.or_eq_true, beq_iff_eq] at h0 h1
    simp only [List.get_eq_getElem, reads, Bool.or_eq_false_iff, beq_eq_false_iff_ne]
    have hv0' : v.val ≠ 0 := fun h => hv_ne0 (Fin.ext h)
    rcases h0 with ha | hb <;> rcases h1 with ha' | hb' <;> omega
  have hg1_reads_v : reads v.val (P.steps.get g1) = true := by
    rcases hg12_reads_v with h1 | h2
    · exact h1
    · rw [hg2_not_v] at h2; simp at h2
  cases hV1_g1_eq : V1.getD (6 + g1.val) (.cst false) with
  | wire _ _ => rw [hV1_g1_eq] at hV1_g1_cst; simp [Val.isCst] at hV1_g1_cst
  | cst c1 =>
  cases hV1_g2_eq : V1.getD (6 + g2.val) (.cst false) with
  | wire _ _ => rw [hV1_g2_eq] at hV1_g2_cst; simp [Val.isCst] at hV1_g2_cst
  | cst c2 =>
  have hv_ind_a1 : Ind v (rs 0 true T6) := by
    intro x; unfold rs
    set x0 := Function.update (Function.update x v false) 0 true
    set x1 := Function.update (Function.update x v true) 0 true
    rw [← hm.1 x0, ← hm.1 x1]
    dsimp [UProg.eval]; congr 1
    have hno_v_in : ∀ j : Fin P.steps.length, j ≠ g1 → reads v.val (P.steps.get j) = false := by
      intro j hj1
      by_cases hj2 : j = g2
      · rw [hj2]; exact hg2_not_v
      · exact hno_other_v j hj1 hj2
    have hg1_0 : (runSteps P.steps (List.ofFn x0)).getD (6 + g1.val) false = c1 :=
      runSteps_eval_eq_of_elim_cst P init1 (restrictOneInit_valid 6 0 true)
        (restrictOneInit_length 6 0 true) (fun z => Function.update z 0 true) init1_lift6
        (6 + g1.val) c1 hV1_g1_eq (Function.update x v false)
    have hg1_1 : (runSteps P.steps (List.ofFn x1)).getD (6 + g1.val) false = c1 :=
      runSteps_eval_eq_of_elim_cst P init1 (restrictOneInit_valid 6 0 true)
        (restrictOneInit_length 6 0 true) (fun z => Function.update z 0 true) init1_lift6
        (6 + g1.val) c1 hV1_g1_eq (Function.update x v true)
    have hwire_eq : ∀ w < 6 + P.steps.length, w ≠ v.val →
        (runSteps P.steps (List.ofFn x0)).getD w false = (runSteps P.steps (List.ofFn x1)).getD w false := by
      intro w hw
      induction w using Nat.strong_induction_on with
      | ind w ih =>
        intro hwv
        by_cases hwn : w < 6
        · obtain ⟨t0, ht0, _⟩ := runSteps_prefix P.steps (List.ofFn x0)
          obtain ⟨t1, ht1, _⟩ := runSteps_prefix P.steps (List.ofFn x1)
          rw [ht0, ht1, List.getD_append _ _ _ _ (by simp [hwn]), List.getD_append _ _ _ _ (by simp [hwn]),
              List.getD_eq_getElem _ _ (by simp [hwn]), List.getD_eq_getElem _ _ (by simp [hwn]),
              List.getElem_ofFn, List.getElem_ofFn]
          have hkv : (⟨w, hwn⟩ : Fin 6) ≠ v := fun h => hwv (congrArg Fin.val h)
          by_cases hk0 : (⟨w, hwn⟩ : Fin 6) = 0
          · simp [x0, x1, hk0]
          · simp [x0, x1, Function.update, hk0, hkv]
        · let j : Fin P.steps.length := ⟨w - 6, by omega⟩
          have hwj : w = 6 + j.val := by dsimp [j]; omega
          by_cases hj1 : j = g1
          · rw [hwj, hj1, hg1_0, hg1_1]
          · rw [hwj, runSteps_getD_step P.steps hwf (List.ofFn x0) List.length_ofFn j.val j.isLt,
                runSteps_getD_step P.steps hwf (List.ofFn x1) List.length_ofFn j.val j.isLt]
            have hrf := hno_v_in j hj1
            simp only [List.get_eq_getElem, reads, Bool.or_eq_false_iff, beq_eq_false_iff_ne] at hrf
            have hwfj := hwf j.val j.isLt
            unfold Step.eval
            rw [ih P.steps[j.val].a (by omega) (by omega) hrf.1,
                ih P.steps[j.val].b (by omega) (by omega) hrf.2]
    exact hwire_eq P.out hout.2 (by omega)
  have hv_eq1 : v = 1 := by
    by_contra hv1
    exact T6_a1_not_ind v hv_ne0 hv1 hv_ind_a1
  have hdrop1_set4 : ({g1, g2, r1, r2} : Finset (Fin P.steps.length)).card = 4 := by
    simp [hg12_ne, Ne.symm hr1_g1, Ne.symm hr2_g1, Ne.symm hr1_g2, Ne.symm hr2_g2, hr12_ne]
  have hdrop1_sub : ({g1, g2, r1, r2} : Finset (Fin P.steps.length)) ⊆
      Finset.univ.filter fun j : Fin P.steps.length => isDropped V1 (P.steps.get j) := by
    intro j hj; simp only [Finset.mem_insert, Finset.mem_singleton] at hj
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    rcases hj with h | h | h | h <;> rw [h]
    · exact isDropped_of_reads_cst V1 (P.steps.get g1) 0 hrg1 (by rw [hV1_0]; rfl)
    · exact isDropped_of_reads_cst V1 (P.steps.get g2) 0 hrg2 (by rw [hV1_0]; rfl)
    · rcases hr1_reads with h1 | h1
      · exact isDropped_of_reads_cst V1 (P.steps.get r1) (6 + g1.val) h1 hV1_g1_cst
      · exact isDropped_of_reads_cst V1 (P.steps.get r1) (6 + g2.val) h1 hV1_g2_cst
    · rcases hr2_reads with h2 | h2
      · exact isDropped_of_reads_cst V1 (P.steps.get r2) (6 + g1.val) h2 hV1_g1_cst
      · exact isDropped_of_reads_cst V1 (P.steps.get r2) (6 + g2.val) h2 hV1_g2_cst
  have hdrop1_iff : ∀ j : Fin P.steps.length, isDropped V1 (P.steps.get j) = true ↔
      j = g1 ∨ j = g2 ∨ j = r1 ∨ j = r2 := by
    have hcard_le : (Finset.univ.filter fun j : Fin P.steps.length => isDropped V1 (P.steps.get j)).card ≤ 4 := by
      rw [← list_countP_eq_fin_card, ← elimDrops_eq_countP P.steps init1 (restrictOneInit_length 6 0 true) hwf]
      exact hdrops1_le4
    have heq := Finset.eq_of_subset_of_card_le hdrop1_sub (by rw [hdrop1_set4]; exact hcard_le)
    intro j
    have : j ∈ Finset.univ.filter (fun k : Fin P.steps.length => isDropped V1 (P.steps.get k)) ↔
        j ∈ ({g1, g2, r1, r2} : Finset _) := by rw [heq]
    simpa using this
  have hfive_of_r_cst : ∀ (initX : List Val) (fX : (Fin 6 → Bool) → Bool),
      initX.length = 6 →
      Computes (restrictProg (m := 6) P initX) fX → ¬ IsConst fX →
      let VX := (elimList 6 P.steps initX []).1
      (VX.getD (6 + g1.val) (.cst false)).isCst = true →
      (VX.getD (6 + g2.val) (.cst false)).isCst = true →
      isDropped VX (P.steps.get g1) = true →
      isDropped VX (P.steps.get g2) = true →
      ((VX.getD (6 + r1.val) (.cst false)).isCst = true ∨ (VX.getD (6 + r2.val) (.cst false)).isCst = true) →
      5 ≤ elimDrops 6 P.steps initX [] := by
    intro initX fX hlenX hcX hncX _ hXg1 hXg2 hdg1 hdg2 hr_cst
    rcases hr_cst with hc1 | hc2
    · exact five_drops_of_r_cst hm hwf g1 g2 r1 r2 hg12_ne hrg2 hg2_reads_g1
        hr1_g1 hr1_g2 hr2_g1 hr2_g2 hr12_ne hr1_reads hr2_reads initX fX hlenX hcX hncX hXg1 hXg2 hdg1 hdg2 hc1
    · exact five_drops_of_r_cst hm hwf g1 g2 r2 r1 hg12_ne hrg2 hg2_reads_g1
        hr2_g1 hr2_g2 hr1_g1 hr1_g2 (Ne.symm hr12_ne) hr2_reads hr1_reads initX fX hlenX hcX hncX hXg1 hXg2 hdg1 hdg2 hc2
  have hV1_r1_nc : (V1.getD (6 + r1.val) (.cst false)).isCst = false := by
    cases eq : (V1.getD (6 + r1.val) (.cst false)).isCst
    · rfl
    · exfalso
      have h5 := hfive_of_r_cst init1 (rs 0 true T6) (restrictOneInit_length 6 0 true)
        (restrictOne_computes hm.1 0 true) T6_a1_nc hV1_g1_cst hV1_g2_cst
        (isDropped_of_reads_cst V1 (P.steps.get g1) 0 hrg1 (by rw [hV1_0]; rfl))
        (isDropped_of_reads_cst V1 (P.steps.get g2) 0 hrg2 (by rw [hV1_0]; rfl)) (Or.inl eq)
      omega
  have hV1_r2_nc : (V1.getD (6 + r2.val) (.cst false)).isCst = false := by
    cases eq : (V1.getD (6 + r2.val) (.cst false)).isCst
    · rfl
    · exfalso
      have h5 := hfive_of_r_cst init1 (rs 0 true T6) (restrictOneInit_length 6 0 true)
        (restrictOne_computes hm.1 0 true) T6_a1_nc hV1_g1_cst hV1_g2_cst
        (isDropped_of_reads_cst V1 (P.steps.get g1) 0 hrg1 (by rw [hV1_0]; rfl))
        (isDropped_of_reads_cst V1 (P.steps.get g2) 0 hrg2 (by rw [hV1_0]; rfl)) (Or.inr eq)
      omega
  set V00 := (elimList 6 P.steps init00_6 []).1
  have hV00_0 : V00.getD 0 (.cst false) = .cst false := by
    rw [elimList_getD_lt 6 P.steps init00_6 [] 0 (by simp [init00_6])]; rfl
  have hV00_1 : V00.getD 1 (.cst false) = .cst false := by
    rw [elimList_getD_lt 6 P.steps init00_6 [] 1 (by simp [init00_6])]; rfl
  have hV00_g1_cst : (V00.getD (6 + g1.val) (.cst false)).isCst = true := by
    obtain ⟨k, _, hval, _⟩ := elimList_val_at (n := 6) (m := 6) P.steps init00_6 rfl hwf g1.val g1.isLt
    dsimp only [V00]; rw [hval]
    have h0 : reads 0 P.steps[g1.val] = true := hrg1
    have h1 : reads 1 P.steps[g1.val] = true := by
      have h' := hg1_reads_v; rw [hv_eq1] at h'; exact h'
    simp only [reads, Bool.or_eq_true, beq_iff_eq] at h0 h1
    have ha_c : (V00.getD P.steps[g1.val].a (.cst false)).isCst = true := by
      rcases h0 with ha | hb <;> rcases h1 with ha' | hb'
      · omega
      · rw [ha, hV00_0]; rfl
      · rw [ha', hV00_1]; rfl
      · omega
    have hb_c : (V00.getD P.steps[g1.val].b (.cst false)).isCst = true := by
      rcases h0 with ha | hb <;> rcases h1 with ha' | hb'
      · omega
      · rw [hb', hV00_1]; rfl
      · rw [hb, hV00_0]; rfl
      · omega
    exact elimStep_cst_of_both_cst k V00 P.steps[g1.val] ha_c hb_c
  have hV00_g2_cst : (V00.getD (6 + g2.val) (.cst false)).isCst = true := by
    obtain ⟨k, _, hval, _⟩ := elimList_val_at (n := 6) (m := 6) P.steps init00_6 rfl hwf g2.val g2.isLt
    dsimp only [V00]; rw [hval]
    have h0 : reads 0 P.steps[g2.val] = true := hrg2
    have h1 : reads (6 + g1.val) P.steps[g2.val] = true := hg2_reads_g1
    simp only [reads, Bool.or_eq_true, beq_iff_eq] at h0 h1
    have ha_c : (V00.getD P.steps[g2.val].a (.cst false)).isCst = true := by
      rcases h0 with ha | hb <;> rcases h1 with ha' | hb'
      · omega
      · rw [ha, hV00_0]; rfl
      · rw [ha']; exact hV00_g1_cst
      · omega
    have hb_c : (V00.getD P.steps[g2.val].b (.cst false)).isCst = true := by
      rcases h0 with ha | hb <;> rcases h1 with ha' | hb'
      · omega
      · rw [hb']; exact hV00_g1_cst
      · rw [hb, hV00_0]; rfl
      · omega
    exact elimStep_cst_of_both_cst k V00 P.steps[g2.val] ha_c hb_c
  have hdrops00_le4 : elimDrops 6 P.steps init00_6 [] ≤ 4 := by
    by_contra hge5
    have hU2 : HasUProg 6 (rs 0 false (rs 1 false T6)) 2 := by
      refine ⟨restrictProg (m := 6) P init00_6, ?_, restrict00_computes hm.1⟩
      have hlen := restrictProg_len (m := 6) P init00_6; omega
    have hdlb := deps_lb hU2
    have hcard4 : (Ess (rs 0 false (rs 1 false T6))).card = 4 := T6_00_ess_card
    omega
  cases hV00_g1_eq : V00.getD (6 + g1.val) (.cst false) with
  | wire _ _ => rw [hV00_g1_eq] at hV00_g1_cst; simp [Val.isCst] at hV00_g1_cst
  | cst d1 =>
  cases hV00_g2_eq : V00.getD (6 + g2.val) (.cst false) with
  | wire _ _ => rw [hV00_g2_eq] at hV00_g2_cst; simp [Val.isCst] at hV00_g2_cst
  | cst d2 =>
  have hflip_contra : ∀ (r : Fin P.steps.length) (w : ℕ) (c : Bool),
      (r = r1 ∨ r = r2) → reads w (P.steps.get r) = true →
      V1.getD w (.cst false) = .cst c → V00.getD w (.cst false) = .cst (!c) → False := by
    intro r w c hrr hrw hV1w hV00w
    obtain ⟨k1, _, hval1, _⟩ := elimList_val_at (n := 6) (m := 6) P.steps init1 (restrictOneInit_length 6 0 true) hwf r.val r.isLt
    obtain ⟨k0, _, hval0, _⟩ := elimList_val_at (n := 6) (m := 6) P.steps init00_6 rfl hwf r.val r.isLt
    have hnc_r : (V1.getD (6 + r.val) (.cst false)).isCst = false := by
      rcases hrr with h | h <;> rw [h]; exact hV1_r1_nc; exact hV1_r2_nc
    have hfl := (flip_cst_of_noncst P.steps[r.val] (hwf r.val r.isLt).2.2 w c V1 V00 k1 k0
      hrw hV1w hV00w (by dsimp only [V1] at hnc_r; rwa [← hval1])).1
    have hV00_rc : (V00.getD (6 + r.val) (.cst false)).isCst = true := by
      dsimp only [V00]; rw [hval0]; exact hfl
    have h5 := hfive_of_r_cst init00_6 (rs 0 false (rs 1 false T6)) rfl
      (restrict00_computes hm.1) T6_00_nc hV00_g1_cst hV00_g2_cst
      (isDropped_of_reads_cst V00 (P.steps.get g1) 0 hrg1 (by rw [hV00_0]; rfl))
      (isDropped_of_reads_cst V00 (P.steps.get g2) 0 hrg2 (by rw [hV00_0]; rfl))
      (by rcases hrr with h | h <;> rw [← h]; exact Or.inl hV00_rc; exact Or.inr hV00_rc)
    omega
  set x00 : Fin 6 → Bool := fun i => if i = 2 then true else false
  set x10 : Fin 6 → Bool := Function.update x00 0 true
  have hx00_fix : Function.update (Function.update x00 0 false) 1 false = x00 := by
    funext i; fin_cases i <;> rfl
  have hg1_00 : (runSteps P.steps (List.ofFn x00)).getD (6 + g1.val) false = d1 := by
    have h := runSteps_eval_eq_of_elim_cst P init00_6 (by decide) rfl
      (fun z => Function.update (Function.update z 0 false) 1 false) init00_lift6
      (6 + g1.val) d1 hV00_g1_eq x00
    rwa [hx00_fix] at h
  have hg1_10 : (runSteps P.steps (List.ofFn x10)).getD (6 + g1.val) false = c1 :=
    runSteps_eval_eq_of_elim_cst P init1 (restrictOneInit_valid 6 0 true)
      (restrictOneInit_length 6 0 true) (fun z => Function.update z 0 true) init1_lift6
      (6 + g1.val) c1 hV1_g1_eq x00
  have hg2_00 : (runSteps P.steps (List.ofFn x00)).getD (6 + g2.val) false = d2 := by
    have h := runSteps_eval_eq_of_elim_cst P init00_6 (by decide) rfl
      (fun z => Function.update (Function.update z 0 false) 1 false) init00_lift6
      (6 + g2.val) d2 hV00_g2_eq x00
    rwa [hx00_fix] at h
  have hg2_10 : (runSteps P.steps (List.ofFn x10)).getD (6 + g2.val) false = c2 :=
    runSteps_eval_eq_of_elim_cst P init1 (restrictOneInit_valid 6 0 true)
      (restrictOneInit_length 6 0 true) (fun z => Function.update z 0 true) init1_lift6
      (6 + g2.val) c2 hV1_g2_eq x00
  by_cases hd2 : d2 = c2
  · by_cases hex_g1r : ∃ r : Fin P.steps.length, r ≠ g1 ∧ r ≠ g2 ∧ reads (6 + g1.val) (P.steps.get r) = true
    · obtain ⟨r, hr_g1, hr_g2, hr_rg1⟩ := hex_g1r
      have hrr : r = r1 ∨ r = r2 := by
        have hd := isDropped_of_reads_cst V1 (P.steps.get r) (6 + g1.val) hr_rg1 hV1_g1_cst
        rcases (hdrop1_iff r).mp hd with h | h | h | h
        · exact absurd h hr_g1
        · exact absurd h hr_g2
        · exact Or.inl h
        · exact Or.inr h
      by_cases hd1 : d1 = c1
      · apply T6_x00_ne_x10
        rw [← hm.1 x00, ← hm.1 x10]
        dsimp [UProg.eval]; congr 1
        have hwire_eq : ∀ w < 6 + P.steps.length, w ≠ 0 → w ≠ 1 →
            (runSteps P.steps (List.ofFn x00)).getD w false = (runSteps P.steps (List.ofFn x10)).getD w false := by
          intro w hw
          induction w using Nat.strong_induction_on with
          | ind w ih =>
            intro hw0 hw1
            by_cases hwn : w < 6
            · obtain ⟨t0, ht0, _⟩ := runSteps_prefix P.steps (List.ofFn x00)
              obtain ⟨t1, ht1, _⟩ := runSteps_prefix P.steps (List.ofFn x10)
              rw [ht0, ht1, List.getD_append _ _ _ _ (by simp [hwn]), List.getD_append _ _ _ _ (by simp [hwn]),
                  List.getD_eq_getElem _ _ (by simp [hwn]), List.getD_eq_getElem _ _ (by simp [hwn]),
                  List.getElem_ofFn, List.getElem_ofFn]
              have hfin0 : (⟨w, hwn⟩ : Fin 6) ≠ 0 := fun h => hw0 (congrArg Fin.val h)
              simp [x10, hfin0]
            · let j : Fin P.steps.length := ⟨w - 6, by omega⟩
              have hwj : w = 6 + j.val := by dsimp [j]; omega
              by_cases hj1 : j = g1
              · rw [hwj, hj1, hg1_00, hg1_10, hd1]
              · by_cases hj2 : j = g2
                · rw [hwj, hj2, hg2_00, hg2_10, hd2]
                · rw [hwj, runSteps_getD_step P.steps hwf (List.ofFn x00) List.length_ofFn j.val j.isLt,
                      runSteps_getD_step P.steps hwf (List.ofFn x10) List.length_ofFn j.val j.isLt]
                  have hr0f : reads 0 (P.steps.get j) = false := by
                    cases eq : reads 0 (P.steps.get j)
                    · rfl
                    · exfalso
                      rcases (honly0 j).mp eq with h | h
                      · exact hj1 h
                      · exact hj2 h
                  have hr1f : reads 1 (P.steps.get j) = false := by
                    have h' := hno_other_v j hj1 hj2; rw [hv_eq1] at h'; exact h'
                  simp only [List.get_eq_getElem, reads, Bool.or_eq_false_iff, beq_eq_false_iff_ne] at hr0f hr1f
                  have hwfj := hwf j.val j.isLt
                  unfold Step.eval
                  rw [ih P.steps[j.val].a (by omega) (by omega) hr0f.1 hr1f.1,
                      ih P.steps[j.val].b (by omega) (by omega) hr0f.2 hr1f.2]
        exact hwire_eq P.out hout.2 (by omega) (by omega)
      · have hd1' : d1 = !c1 := by cases d1 <;> cases c1 <;> first | rfl | exact absurd rfl hd1
        exact hflip_contra r (6 + g1.val) c1 hrr hr_rg1 hV1_g1_eq (hd1' ▸ hV00_g1_eq)
    · push Not at hex_g1r
      apply T6_x00_ne_x10
      rw [← hm.1 x00, ← hm.1 x10]
      dsimp [UProg.eval]; congr 1
      have hwire_eq : ∀ w < 6 + P.steps.length, w ≠ 0 → w ≠ 1 → w ≠ 6 + g1.val →
          (runSteps P.steps (List.ofFn x00)).getD w false = (runSteps P.steps (List.ofFn x10)).getD w false := by
        intro w hw
        induction w using Nat.strong_induction_on with
        | ind w ih =>
          intro hw0 hw1 hwg1
          by_cases hwn : w < 6
          · obtain ⟨t0, ht0, _⟩ := runSteps_prefix P.steps (List.ofFn x00)
            obtain ⟨t1, ht1, _⟩ := runSteps_prefix P.steps (List.ofFn x10)
            rw [ht0, ht1, List.getD_append _ _ _ _ (by simp [hwn]), List.getD_append _ _ _ _ (by simp [hwn]),
                List.getD_eq_getElem _ _ (by simp [hwn]), List.getD_eq_getElem _ _ (by simp [hwn]),
                List.getElem_ofFn, List.getElem_ofFn]
            have hfin0 : (⟨w, hwn⟩ : Fin 6) ≠ 0 := fun h => hw0 (congrArg Fin.val h)
            simp [x10, hfin0]
          · let j : Fin P.steps.length := ⟨w - 6, by omega⟩
            have hwj : w = 6 + j.val := by dsimp [j]; omega
            have hj1 : j ≠ g1 := fun h => hwg1 (by rw [hwj, h])
            by_cases hj2 : j = g2
            · rw [hwj, hj2, hg2_00, hg2_10, hd2]
            · rw [hwj, runSteps_getD_step P.steps hwf (List.ofFn x00) List.length_ofFn j.val j.isLt,
                  runSteps_getD_step P.steps hwf (List.ofFn x10) List.length_ofFn j.val j.isLt]
              have hr0f : reads 0 (P.steps.get j) = false := by
                cases eq : reads 0 (P.steps.get j)
                · rfl
                · exfalso
                  rcases (honly0 j).mp eq with h | h
                  · exact hj1 h
                  · exact hj2 h
              have hr1f : reads 1 (P.steps.get j) = false := by
                have h' := hno_other_v j hj1 hj2; rw [hv_eq1] at h'; exact h'
              have hrg1f : reads (6 + g1.val) (P.steps.get j) = false := by
                cases eq : reads (6 + g1.val) (P.steps.get j)
                · rfl
                · exfalso; exact hex_g1r j hj1 hj2 eq
              simp only [List.get_eq_getElem, reads, Bool.or_eq_false_iff, beq_eq_false_iff_ne] at hr0f hr1f hrg1f
              have hwfj := hwf j.val j.isLt
              unfold Step.eval
              rw [ih P.steps[j.val].a (by omega) (by omega) hr0f.1 hr1f.1 hrg1f.1,
                  ih P.steps[j.val].b (by omega) (by omega) hr0f.2 hr1f.2 hrg1f.2]
      have hout_ne_g1 : P.out ≠ 6 + g1.val := by
        have := min_out_eq_last hm (by omega)
        omega
      exact hwire_eq P.out hout.2 (by omega) (by omega) hout_ne_g1
  · have hd2' : d2 = !c2 := by cases d2 <;> cases c2 <;> first | rfl | exact absurd rfl hd2
    have hg2_ne_out : 6 + g2.val ≠ P.out := by
      intro heq; apply T6_a1_nc
      apply isConst_of_out_cst P init1 (rs 0 true T6) (restrictOne_computes hm.1 0 true)
      rw [← heq]; exact hV1_g2_cst
    have hfan_g2 := min_gate_used hm g2.val g2.isLt hg2_ne_out
    obtain ⟨r, hr⟩ := Finset.one_le_card.mp (by rw [← list_countP_eq_fin_card]; exact hfan_g2)
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hr
    have hr_gt : g2.val < r.val := by
      have := hwf r.val r.isLt
      have h1 : reads (6 + g2.val) P.steps[r.val] = true := hr
      simp only [reads, Bool.or_eq_true, beq_iff_eq] at h1; omega
    have hrr : r = r1 ∨ r = r2 := by
      have hd := isDropped_of_reads_cst V1 (P.steps.get r) (6 + g2.val) hr hV1_g2_cst
      rcases (hdrop1_iff r).mp hd with h | h | h | h
      · rw [h] at hr_gt; omega
      · rw [h] at hr_gt; omega
      · exact Or.inl h
      · exact Or.inr h
    exact hflip_contra r (6 + g2.val) c2 hrr hr hV1_g2_eq (hd2' ▸ hV00_g2_eq)

theorem lb_T6_case1 (P : UProg 6) (hm : IsMin P T6) (hwf : StepsWF 6 P.steps)
    (g1 g2 gv : Fin P.steps.length) (hg12 : g1.val < g2.val)
    (hrg2 : reads 0 (P.steps.get g2) = true)
    (honly0 : ∀ j : Fin P.steps.length, reads 0 (P.steps.get j) = true ↔ j = g1 ∨ j = g2)
    (hV1_g1_cst : ((elimList 6 P.steps (restrictOneInit 6 0 true) []).1.getD (6 + g1.val) (.cst false)).isCst = true)
    (hV1_g2_cst : ((elimList 6 P.steps (restrictOneInit 6 0 true) []).1.getD (6 + g2.val) (.cst false)).isCst = true)
    (hdrops1_le4 : elimDrops 6 P.steps (restrictOneInit 6 0 true) [] ≤ 4)
    (hg2_reads_g1 : ¬ reads (6 + g1.val) (P.steps.get g2) = true)
    (hgv_mem : gv = g1 ∨ gv = g2) (hgv_fan2 : 2 ≤ fanout P.steps (6 + gv.val)) : False := by
  have hg12_ne : g1 ≠ g2 := fun h => by have := congrArg Fin.val h; omega
  set init1 := restrictOneInit 6 0 true
  set V1 := (elimList 6 P.steps init1 []).1
  set K : Finset (Fin P.steps.length) :=
    Finset.univ.filter fun j => (V1.getD (6 + j.val) (.cst false)).isCst = true
  set B : Finset (Fin P.steps.length) :=
    Finset.univ.filter fun j => j ∉ K ∧ ∃ k ∈ K, reads (6 + k.val) (P.steps.get j) = true
  have hg1_K : g1 ∈ K := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hV1_g1_cst⟩
  have hg2_K : g2 ∈ K := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hV1_g2_cst⟩
  have hgv_K : gv ∈ K := by rcases hgv_mem with h | h <;> rw [h]; exact hg1_K; exact hg2_K
  have hK_ge2 : 2 ≤ K.card := by
    have hsub : ({g1, g2} : Finset (Fin P.steps.length)) ⊆ K := by
      intro j hj; simp only [Finset.mem_insert, Finset.mem_singleton] at hj
      rcases hj with h | h <;> rw [h]; exact hg1_K; exact hg2_K
    exact (Finset.card_pair hg12_ne) ▸ Finset.card_le_card hsub
  have hKB_disj : Disjoint K B := by
    rw [Finset.disjoint_left]; intro j hjK hjB
    simp only [B, Finset.mem_filter] at hjB; exact hjB.2.1 hjK
  have hKB_le4 : K.card + B.card ≤ 4 := by
    rw [← Finset.card_union_of_disjoint hKB_disj]
    have hle : (K ∪ B).card ≤ P.steps.countP (isDropped V1) := by
      apply countP_ge_card_of_subset
      intro j hj
      rcases Finset.mem_union.mp hj with hjK | hjB
      · simp only [K, Finset.mem_filter] at hjK
        exact isCst_of_not_dropped_false P.steps init1 (restrictOneInit_length 6 0 true) hwf j.val j.isLt hjK.2
      · simp only [B, Finset.mem_filter] at hjB
        obtain ⟨k, hkK, hrk⟩ := hjB.2.2
        simp only [K, Finset.mem_filter] at hkK
        exact isDropped_of_reads_cst V1 (P.steps.get j) (6 + k.val) hrk hkK.2
    rw [elimDrops_eq_countP P.steps init1 (restrictOneInit_length 6 0 true) hwf] at hdrops1_le4
    exact hle.trans hdrops1_le4
  have hK_fan_pos : ∀ k ∈ K, 1 ≤ fanout P.steps (6 + k.val) := by
    intro k hk
    simp only [K, Finset.mem_filter] at hk
    have hne_out : 6 + k.val ≠ P.out := by
      intro heq; apply T6_a1_nc
      apply isConst_of_out_cst P init1 (rs 0 true T6) (restrictOne_computes hm.1 0 true)
      rw [← heq]; exact hk.2
    exact min_gate_used hm k.val k.isLt hne_out
  have hK_ge_g1 : ∀ k ∈ K, g1.val ≤ k.val := by
    intro k hk
    by_contra hlt
    have hpref : ∀ m ≤ g1.val,
        (elimList 6 (P.steps.take m) init1 []).1 =
          init1 ++ (List.range m).map (fun t => Val.wire (6 + t) false) ∧
        (elimList 6 (P.steps.take m) init1 []).2.length = m := by
      intro m hm_le
      induction m with
      | zero => simp [elimList]
      | succ m ihm =>
        obtain ⟨h1, h2⟩ := ihm (by omega)
        have hm_lt : m < P.steps.length := by omega
        have htake : P.steps.take (m + 1) = P.steps.take m ++ [P.steps[m]] := List.take_succ_eq_append_getElem hm_lt
        rw [htake, elimList_append]
        set r := elimList 6 (P.steps.take m) init1 []
        have hr0m : reads 0 (P.steps.get ⟨m, hm_lt⟩) = false := by
          cases eq : reads 0 (P.steps.get ⟨m, hm_lt⟩)
          · rfl
          · exfalso; rcases (honly0 ⟨m, hm_lt⟩).mp eq with h | h <;>
              (have := congrArg Fin.val h; dsimp at this; omega)
        simp only [List.get_eq_getElem, reads, Bool.or_eq_false_iff, beq_eq_false_iff_ne] at hr0m
        have hwfm := hwf m hm_lt
        have hget_r : ∀ w < 6 + m, w ≠ 0 → r.1.getD w (.cst false) = .wire w false := by
          intro w hwm hw0
          rw [h1]
          by_cases hw6 : w < 6
          · rw [List.getD_append _ _ _ _ (by simp [init1, restrictOneInit, hw6]),
                restrictOneInit_getD 6 0 true w hw6]
            simp [hw0]
          · rw [List.getD_append_right _ _ _ _ (by simp [init1, restrictOneInit]; omega),
                List.getD_eq_getElem _ _ (by simp [init1, restrictOneInit]; omega)]
            simp [init1, restrictOneInit]; omega
        have hva := hget_r P.steps[m].a hwfm.1 hr0m.1
        have hvb := hget_r P.steps[m].b hwfm.2.1 hr0m.2
        have hstep : elimStep (6 + r.2.length) r.1 P.steps[m] =
            (some ⟨P.steps[m].op, P.steps[m].a, P.steps[m].fa, P.steps[m].b, P.steps[m].fb⟩, .wire (6 + m) false) := by
          simp only [elimStep, hva, hvb, h2]
          cases P.steps[m].fa <;> cases P.steps[m].fb <;> simp [Val.xorFlip, Val.neg, simpBin, hwfm.2.2]
        simp only [elimList, hstep, Option.toList_some]
        refine ⟨?_, by simp [h2]⟩
        rw [h1, List.range_succ, List.map_append, List.map_singleton, List.append_assoc]
    obtain ⟨h1, _⟩ := hpref g1.val le_rfl
    have hsplit : P.steps = P.steps.take g1.val ++ P.steps.drop g1.val := (List.take_append_drop g1.val P.steps).symm
    have hV1_eq : V1.getD (6 + k.val) (.cst false) = .wire (6 + k.val) false := by
      have hV1_split : V1 = (elimList 6 (P.steps.drop g1.val) (elimList 6 (P.steps.take g1.val) init1 []).1
          (elimList 6 (P.steps.take g1.val) init1 []).2).1 := by
        dsimp only [V1]; rw [← elimList_append, ← hsplit]
      rw [hV1_split, elimList_getD_lt 6 (P.steps.drop g1.val) _ _ (6 + k.val) (by rw [h1]; simp [init1, restrictOneInit]; omega)]
      rw [h1, List.getD_append_right _ _ _ _ (by simp [init1, restrictOneInit]),
          List.getD_eq_getElem _ _ (by simp [init1, restrictOneInit]; omega)]
      simp [init1, restrictOneInit]
    simp only [K, Finset.mem_filter] at hk
    rw [hV1_eq] at hk; simp [Val.isCst] at hk
  by_cases hK4 : 4 ≤ K.card
  · have hKne : K.Nonempty := ⟨g1, hg1_K⟩
    set kmax := K.max' hKne
    have hkmax_K : kmax ∈ K := Finset.max'_mem K hKne
    have hfan_m := hK_fan_pos kmax hkmax_K
    obtain ⟨r, hr⟩ := Finset.one_le_card.mp (by rw [← list_countP_eq_fin_card]; exact hfan_m)
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hr
    have hr_gt : kmax < r := by
      have := hwf r.val r.isLt
      have h1 : reads (6 + kmax.val) P.steps[r.val] = true := hr
      simp only [reads, Bool.or_eq_true, beq_iff_eq] at h1
      exact Fin.lt_def.mpr (by omega)
    have hr_nK : r ∉ K := fun hrK => not_lt_of_ge (Finset.le_max' K r hrK) hr_gt
    have hr_B : r ∈ B := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hr_nK, kmax, hkmax_K, hr⟩
    have hB1 : 1 ≤ B.card := Finset.one_le_card.mpr ⟨r, hr_B⟩
    omega
  · have hsum_out : K.card + 1 ≤ ∑ k ∈ K, fanout P.steps (6 + k.val) := by
      have h1 : ∑ k ∈ K, (1 : ℕ) + 1 ≤ ∑ k ∈ K, fanout P.steps (6 + k.val) := by
        rw [← Finset.add_sum_erase K (fun _ => (1 : ℕ)) hgv_K,
            ← Finset.add_sum_erase K (fun k => fanout P.steps (6 + k.val)) hgv_K]
        have hrest : ∑ k ∈ K.erase gv, (1 : ℕ) ≤ ∑ k ∈ K.erase gv, fanout P.steps (6 + k.val) :=
          Finset.sum_le_sum fun k hk => hK_fan_pos k (Finset.mem_of_mem_erase hk)
        omega
      simpa using h1
    have hsum_eq : ∑ k ∈ K, fanout P.steps (6 + k.val) =
        (∑ r ∈ K, (K.filter fun k => reads (6 + k.val) (P.steps.get r)).card) +
        (∑ r ∈ B, (K.filter fun k => reads (6 + k.val) (P.steps.get r)).card) := by
      have hfan_card : ∀ k ∈ K, fanout P.steps (6 + k.val) =
          ∑ r ∈ K ∪ B, if reads (6 + k.val) (P.steps.get r) then 1 else 0 := by
        intro k hk
        unfold fanout; rw [list_countP_eq_fin_card, Finset.card_filter]
        symm
        refine Finset.sum_subset (Finset.subset_univ _) fun r _ hr_not => ?_
        have hrf : reads (6 + k.val) (P.steps.get r) = false := by
          cases eq : reads (6 + k.val) (P.steps.get r)
          · rfl
          · exfalso; apply hr_not
            by_cases hrK : r ∈ K
            · exact Finset.mem_union_left B hrK
            · exact Finset.mem_union_right K (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hrK, k, hk, eq⟩)
        simp only [List.get_eq_getElem] at hrf
        simp [hrf]
      rw [Finset.sum_congr rfl hfan_card, Finset.sum_comm, Finset.sum_union hKB_disj]
      congr 1 <;> (refine Finset.sum_congr rfl fun r _ => ?_; rw [Finset.card_filter])
    have hB_in_le1 : ∀ r ∈ B, (K.filter fun k => reads (6 + k.val) (P.steps.get r)).card ≤ 1 := by
      intro r hrB
      by_contra hge2
      obtain ⟨k1, hk1, k2, hk2, hk12⟩ := Finset.one_lt_card.mp (by omega : 1 < (K.filter fun k => reads (6 + k.val) (P.steps.get r)).card)
      simp only [Finset.mem_filter] at hk1 hk2
      have hk1K : (V1.getD (6 + k1.val) (.cst false)).isCst = true := (Finset.mem_filter.mp hk1.1).2
      have hk2K : (V1.getD (6 + k2.val) (.cst false)).isCst = true := (Finset.mem_filter.mp hk2.1).2
      have h1 : reads (6 + k1.val) P.steps[r.val] = true := hk1.2
      have h2 : reads (6 + k2.val) P.steps[r.val] = true := hk2.2
      simp only [reads, Bool.or_eq_true, beq_iff_eq] at h1 h2
      have hne_k : 6 + k1.val ≠ 6 + k2.val := fun h => hk12 (Fin.ext (by omega))
      have ha_c : (V1.getD P.steps[r.val].a (.cst false)).isCst = true := by
        rcases h1 with h1' | h1' <;> rcases h2 with h2' | h2'
        · exact absurd (h1'.symm.trans h2') hne_k
        · rw [h1']; exact hk1K
        · rw [h2']; exact hk2K
        · exact absurd (h1'.symm.trans h2') hne_k
      have hb_c : (V1.getD P.steps[r.val].b (.cst false)).isCst = true := by
        rcases h1 with h1' | h1' <;> rcases h2 with h2' | h2'
        · exact absurd (h1'.symm.trans h2') hne_k
        · rw [h2']; exact hk2K
        · rw [h1']; exact hk1K
        · exact absurd (h1'.symm.trans h2') hne_k
      obtain ⟨kr, _, hvalr, _⟩ := elimList_val_at (n := 6) (m := 6) P.steps init1 (restrictOneInit_length 6 0 true) hwf r.val r.isLt
      have hr_cst : (V1.getD (6 + r.val) (.cst false)).isCst = true := by
        dsimp only [V1]; rw [hvalr]; exact elimStep_cst_of_both_cst kr V1 P.steps[r.val] ha_c hb_c
      have hrK : r ∈ K := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hr_cst⟩
      exact (Finset.mem_filter.mp hrB).2.1 hrK
    have hB_sum_le : ∑ r ∈ B, (K.filter fun k => reads (6 + k.val) (P.steps.get r)).card ≤ B.card := by
      calc ∑ r ∈ B, (K.filter fun k => reads (6 + k.val) (P.steps.get r)).card
          ≤ ∑ _r ∈ B, 1 := Finset.sum_le_sum hB_in_le1
        _ = B.card := by simp
    have hin_g1 : (K.filter fun k => reads (6 + k.val) (P.steps.get g1)).card = 0 := by
      rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro k hk hread
      have hge := hK_ge_g1 k hk
      have hwf1 := hwf g1.val g1.isLt
      have h1 : reads (6 + k.val) P.steps[g1.val] = true := hread
      simp only [reads, Bool.or_eq_true, beq_iff_eq] at h1; omega
    have hin_g2_le1 : (K.filter fun k => reads (6 + k.val) (P.steps.get g2)).card ≤ 1 := by
      refine Finset.card_le_one.mpr fun k1 hk1 k2 hk2 => ?_
      simp only [Finset.mem_filter] at hk1 hk2
      have h0 : reads 0 P.steps[g2.val] = true := hrg2
      have h1 : reads (6 + k1.val) P.steps[g2.val] = true := hk1.2
      have h2 : reads (6 + k2.val) P.steps[g2.val] = true := hk2.2
      simp only [reads, Bool.or_eq_true, beq_iff_eq] at h0 h1 h2
      apply Fin.ext; rcases h0 with ha | hb <;> rcases h1 with ha1 | hb1 <;> rcases h2 with ha2 | hb2 <;> omega
    by_cases hK2 : K.card = 2
    · have hK_eq : K = {g1, g2} := (Finset.eq_of_subset_of_card_le
        (fun j hj => by simp only [Finset.mem_insert, Finset.mem_singleton] at hj; rcases hj with h | h <;> rw [h]; exact hg1_K; exact hg2_K)
        (by rw [hK2, Finset.card_pair hg12_ne])).symm
      have hin_g2 : (K.filter fun k => reads (6 + k.val) (P.steps.get g2)).card = 0 := by
        rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
        intro k hk hread
        rw [hK_eq] at hk; simp only [Finset.mem_insert, Finset.mem_singleton] at hk
        rcases hk with h | h
        · rw [h] at hread; exact hg2_reads_g1 hread
        · rw [h] at hread; have hwf2 := hwf g2.val g2.isLt
          have h1 : reads (6 + g2.val) P.steps[g2.val] = true := hread
          simp only [reads, Bool.or_eq_true, beq_iff_eq] at h1; omega
      have hK_sum0 : ∑ r ∈ K, (K.filter fun k => reads (6 + k.val) (P.steps.get r)).card = 0 := by
        calc ∑ r ∈ K, (K.filter fun k => reads (6 + k.val) (P.steps.get r)).card
            = ∑ r ∈ ({g1, g2} : Finset (Fin P.steps.length)), (K.filter fun k => reads (6 + k.val) (P.steps.get r)).card := by
                congr 1
          _ = (K.filter fun k => reads (6 + k.val) (P.steps.get g1)).card +
              (K.filter fun k => reads (6 + k.val) (P.steps.get g2)).card := Finset.sum_pair hg12_ne
          _ = 0 := by rw [hin_g1, hin_g2]
      omega
    · have hK3 : K.card = 3 := by omega
      have hrest1 : (K \ {g1, g2}).card = 1 := by
        have hsub : ({g1, g2} : Finset (Fin P.steps.length)) ⊆ K := by
          intro j hj; simp only [Finset.mem_insert, Finset.mem_singleton] at hj
          rcases hj with h | h <;> rw [h]; exact hg1_K; exact hg2_K
        rw [Finset.card_sdiff, Finset.inter_eq_left.mpr hsub, hK3, Finset.card_pair hg12_ne]
      obtain ⟨k3, hk3_eq⟩ := Finset.card_eq_one.mp hrest1
      have hk3_mem : k3 ∈ K \ {g1, g2} := by rw [hk3_eq]; simp
      have hk3_K : k3 ∈ K := (Finset.mem_sdiff.mp hk3_mem).1
      have hk3_n12 : k3 ∉ ({g1, g2} : Finset (Fin P.steps.length)) := (Finset.mem_sdiff.mp hk3_mem).2
      have hk3_ne1 : k3 ≠ g1 := fun h => hk3_n12 (by simp [h])
      have hk3_ne2 : k3 ≠ g2 := fun h => hk3_n12 (by simp [h])
      have hK_eq : K = {g1, g2, k3} := by
        ext x
        have hx : x ∈ K \ {g1, g2} ↔ x = k3 := by rw [hk3_eq]; simp
        simp only [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton] at hx ⊢
        constructor
        · intro hxK
          by_cases h1 : x = g1; exact Or.inl h1
          by_cases h2 : x = g2; exact Or.inr (Or.inl h2)
          exact Or.inr (Or.inr (hx.mp ⟨hxK, by push Not; exact ⟨h1, h2⟩⟩))
        · rintro (h | h | h) <;> rw [h]; exact hg1_K; exact hg2_K; exact hk3_K
      have hK_sum_le2 : ∑ r ∈ K, (K.filter fun k => reads (6 + k.val) (P.steps.get r)).card ≤ 2 := by
        have hsum3 : ∑ r ∈ K, (K.filter fun k => reads (6 + k.val) (P.steps.get r)).card =
            (K.filter fun k => reads (6 + k.val) (P.steps.get g1)).card +
            (K.filter fun k => reads (6 + k.val) (P.steps.get g2)).card +
            (K.filter fun k => reads (6 + k.val) (P.steps.get k3)).card := by
          calc ∑ r ∈ K, (K.filter fun k => reads (6 + k.val) (P.steps.get r)).card
              = ∑ r ∈ ({g1, g2, k3} : Finset (Fin P.steps.length)), (K.filter fun k => reads (6 + k.val) (P.steps.get r)).card := by
                  congr 1
            _ = (K.filter fun k => reads (6 + k.val) (P.steps.get g1)).card +
                ((K.filter fun k => reads (6 + k.val) (P.steps.get g2)).card +
                 (K.filter fun k => reads (6 + k.val) (P.steps.get k3)).card) := by
                  rw [Finset.sum_insert (by simp [hg12_ne, Ne.symm hk3_ne1]),
                      Finset.sum_pair (Ne.symm hk3_ne2)]
            _ = _ := by omega
        rw [hsum3, hin_g1]
        by_cases hk3_lt : k3.val < g2.val
        · have hin_k3_le1 : (K.filter fun k => reads (6 + k.val) (P.steps.get k3)).card ≤ 1 := by
            have hsub : (K.filter fun k => reads (6 + k.val) (P.steps.get k3)) ⊆ {g1} := by
              intro k hk; simp only [Finset.mem_filter] at hk
              rw [hK_eq] at hk; simp only [Finset.mem_insert, Finset.mem_singleton] at hk ⊢
              rcases hk.1 with h | h | h
              · exact h
              · exfalso; rw [h] at hk; have := hwf k3.val k3.isLt
                have h1 : reads (6 + g2.val) P.steps[k3.val] = true := hk.2
                simp only [reads, Bool.or_eq_true, beq_iff_eq] at h1; omega
              · exfalso; rw [h] at hk; have := hwf k3.val k3.isLt
                have h1 : reads (6 + k3.val) P.steps[k3.val] = true := hk.2
                simp only [reads, Bool.or_eq_true, beq_iff_eq] at h1; omega
            exact (Finset.card_le_card hsub).trans (by simp)
          omega
        · have hin_g2_0 : (K.filter fun k => reads (6 + k.val) (P.steps.get g2)).card = 0 := by
            rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
            intro k hk hread
            rw [hK_eq] at hk; simp only [Finset.mem_insert, Finset.mem_singleton] at hk
            rcases hk with h | h | h
            · rw [h] at hread; exact hg2_reads_g1 hread
            · rw [h] at hread; have := hwf g2.val g2.isLt
              have h1 : reads (6 + g2.val) P.steps[g2.val] = true := hread
              simp only [reads, Bool.or_eq_true, beq_iff_eq] at h1; omega
            · rw [h] at hread; have := hwf g2.val g2.isLt
              have h1 : reads (6 + k3.val) P.steps[g2.val] = true := hread
              simp only [reads, Bool.or_eq_true, beq_iff_eq] at h1; omega
          have hin_k3_le2 : (K.filter fun k => reads (6 + k.val) (P.steps.get k3)).card ≤ 2 := by
            have hsub : (K.filter fun k => reads (6 + k.val) (P.steps.get k3)) ⊆ {g1, g2} := by
              intro k hk; simp only [Finset.mem_filter] at hk
              rw [hK_eq] at hk; simp only [Finset.mem_insert, Finset.mem_singleton] at hk ⊢
              rcases hk.1 with h | h | h
              · exact Or.inl h
              · exact Or.inr h
              · exfalso; rw [h] at hk; have := hwf k3.val k3.isLt
                have h1 : reads (6 + k3.val) P.steps[k3.val] = true := hk.2
                simp only [reads, Bool.or_eq_true, beq_iff_eq] at h1; omega
            exact (Finset.card_le_card hsub).trans (by rw [Finset.card_pair hg12_ne])
          omega
      omega

theorem lb_T6 : ¬ HasUProg 6 T6 7 := by
  intro h
  obtain ⟨P, hPlen, hm⟩ := exists_min h
  have hnf : NoFunnel T6 := T6_nf
  have hT6_ess_card : (Ess T6).card = 6 := T6_ess_card
  have hnot5 : ¬ HasUProg 6 T6 5 := by
    have h5 := no_funnel_lb_ess hnf (by omega)
    rwa [hT6_ess_card] at h5
  have hlen_ge6 : 6 ≤ P.steps.length := by
    by_contra hlt; exact hnot5 ⟨P, by omega, hm.1⟩
  have hpos : 1 ≤ P.steps.length := by omega
  have hwf := min_wf hm
  have hout := min_out_ge hm hpos
  have hout_last := min_out_eq_last hm hpos

  have hfan_other : ∀ v : Fin 6, v ≠ 0 → fanout P.steps v.val = 1 := by
    intro v hv0
    have hv_ess : v ∈ Ess T6 := T6_all_ess v
    have hge1 : 1 ≤ fanout P.steps v.val := min_ess_used hm hpos v hv_ess
    have hle1 : fanout P.steps v.val ≤ 1 := by
      by_contra hge2
      have hU := (restrict_one_drops_fanout hm.1 hwf v false).2
      have hU5 : HasUProg 6 (rs v false T6) 5 := by
        rcases hU with ⟨Q, hQl, hQc⟩; exact ⟨Q, by omega, hQc⟩
      fin_cases v
      · exact hv0 rfl
      · exact lb_T6_10 hU5
      · exact lb_T6_20 hU5
      · exact lb_T6_30 hU5
      · exact lb_T6_40 hU5
      · exact lb_T6_50 hU5
    omega

  obtain ⟨v0, _, _, hv0_fan⟩ := no_funnel_first_gate hm hpos hnf
  have hv0_eq0 : v0 = 0 := by
    by_contra hne; have := hfan_other v0 hne; omega
  have hfan0_ge2 : 2 ≤ fanout P.steps 0 := by rw [hv0_eq0] at hv0_fan; exact hv0_fan
  have hlen_sub_ge5 : 5 ≤ P.steps.length - fanout P.steps 0 := by
    by_contra hlt
    have hU := (restrict_one_drops_fanout hm.1 hwf 0 false).2
    rcases hU with ⟨Q, hQl, hQc⟩
    simp only [Fin.val_zero] at hQl
    exact lb_T6_a0 ⟨Q, by omega, hQc⟩
  have hlen7 : P.steps.length = 7 := by omega
  have hfan0_eq2 : fanout P.steps 0 = 2 := by omega

  have hcard_r0 : (Finset.univ.filter fun j : Fin P.steps.length => reads 0 (P.steps.get j)).card = 2 := by
    rw [← list_countP_eq_fin_card]; exact hfan0_eq2
  obtain ⟨a0, b0, hab0, hset0⟩ := Finset.card_eq_two.mp hcard_r0
  have hex_g12 : ∃ g1 g2 : Fin P.steps.length, g1.val < g2.val ∧
      reads 0 (P.steps.get g1) = true ∧ reads 0 (P.steps.get g2) = true ∧
      ∀ j : Fin P.steps.length, reads 0 (P.steps.get j) = true ↔ j = g1 ∨ j = g2 := by
    have hmem : ∀ j : Fin P.steps.length, reads 0 (P.steps.get j) = true ↔ j = a0 ∨ j = b0 := by
      intro j
      have : j ∈ Finset.univ.filter (fun k : Fin P.steps.length => reads 0 (P.steps.get k)) ↔ j ∈ ({a0, b0} : Finset _) := by
        rw [hset0]
      simpa using this
    by_cases hlt : a0.val < b0.val
    · exact ⟨a0, b0, hlt, (hmem a0).mpr (Or.inl rfl), (hmem b0).mpr (Or.inr rfl), hmem⟩
    · have hgt : b0.val < a0.val := by
        have hne : a0.val ≠ b0.val := fun h => hab0 (Fin.ext h)
        omega
      exact ⟨b0, a0, hgt, (hmem b0).mpr (Or.inr rfl), (hmem a0).mpr (Or.inl rfl), fun j => (hmem j).trans or_comm⟩
  obtain ⟨g1, g2, hg12, hrg1, hrg2, honly0⟩ := hex_g12
  have hg12_ne : g1 ≠ g2 := fun h => by have := congrArg Fin.val h; omega

  set init0 := restrictOneInit 6 0 false
  set V0 := (elimList 6 P.steps init0 []).1
  set Q0 := restrictProg (m := 6) P init0
  have hV0_0 : V0.getD 0 (.cst false) = .cst false := by
    rw [elimList_getD_lt 6 P.steps init0 [] 0 (by simp [init0, restrictOneInit])]
    rw [restrictOneInit_getD 6 0 false 0 (by omega)]; rfl
  have hQ0_comp : Computes Q0 (rs 0 false T6) := restrictOne_computes hm.1 0 false
  have hdrops0_ge2 : 2 ≤ elimDrops 6 P.steps init0 [] := by
    have h1 := (restrict_one_drops_fanout hm.1 hwf 0 false).1
    simp only [Fin.val_zero] at h1
    change fanout P.steps 0 ≤ elimDrops 6 P.steps init0 [] at h1
    omega
  have hdrops0_le2 : elimDrops 6 P.steps init0 [] ≤ 2 := by
    by_contra hgt
    have hlen : Q0.steps.length + elimDrops 6 P.steps init0 [] = P.steps.length :=
      restrictProg_len (m := 6) P init0
    exact lb_T6_a0 ⟨Q0, by omega, hQ0_comp⟩
  have hdrops0_eq2 : elimDrops 6 P.steps init0 [] = 2 := by omega
  have hQ0_len : Q0.steps.length = 5 := by
    have hlen : Q0.steps.length + elimDrops 6 P.steps init0 [] = P.steps.length :=
      restrictProg_len (m := 6) P init0
    omega
  have hdrop0_iff : ∀ j : Fin P.steps.length, isDropped V0 (P.steps.get j) = true ↔ j = g1 ∨ j = g2 := by
    have hcardD : (Finset.univ.filter fun j : Fin P.steps.length => isDropped V0 (P.steps.get j)).card = 2 := by
      rw [← list_countP_eq_fin_card, ← elimDrops_eq_countP P.steps init0 (restrictOneInit_length 6 0 false) hwf]
      exact hdrops0_eq2
    have hsub : ({g1, g2} : Finset (Fin P.steps.length)) ⊆
        Finset.univ.filter fun j : Fin P.steps.length => isDropped V0 (P.steps.get j) := by
      intro j hj; simp only [Finset.mem_insert, Finset.mem_singleton] at hj
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      rcases hj with h | h <;> rw [h]
      · exact isDropped_of_reads_cst V0 (P.steps.get g1) 0 hrg1 (by rw [hV0_0]; rfl)
      · exact isDropped_of_reads_cst V0 (P.steps.get g2) 0 hrg2 (by rw [hV0_0]; rfl)
    have heq := Finset.eq_of_subset_of_card_le hsub (by rw [hcardD, Finset.card_pair hg12_ne])
    intro j
    have : j ∈ Finset.univ.filter (fun k : Fin P.steps.length => isDropped V0 (P.steps.get k)) ↔ j ∈ ({g1, g2} : Finset _) := by
      rw [heq]
    simpa using this
  have hnc_a0 : ¬ IsConst (rs 0 false T6) := T6_a0_nc
  have hnc_a1 : ¬ IsConst (rs 0 true T6) := T6_a1_nc
  have hnc_00 : ¬ IsConst (rs 0 false (rs 1 false T6)) := T6_00_nc

  have hV0_g2_nc : (V0.getD (6 + g2.val) (.cst false)).isCst = false := by
    cases hc : (V0.getD (6 + g2.val) (.cst false)).isCst
    · rfl
    · exfalso
      have hne_out : 6 + g2.val ≠ P.out := by
        intro heq; apply hnc_a0
        apply isConst_of_out_cst P init0 (rs 0 false T6) hQ0_comp
        rw [← heq]; exact hc
      have hfan := min_gate_used hm g2.val g2.isLt hne_out
      obtain ⟨r, hr⟩ := Finset.one_le_card.mp (by rw [← list_countP_eq_fin_card]; exact hfan)
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hr
      have hr_gt : g2.val < r.val := by
        have := hwf r.val r.isLt
        have hr' : reads (6 + g2.val) P.steps[r.val] = true := hr
        simp only [reads, Bool.or_eq_true, beq_iff_eq] at hr'; omega
      have hr_drop := isDropped_of_reads_cst V0 (P.steps.get r) (6 + g2.val) hr hc
      rcases (hdrop0_iff r).mp hr_drop with rfl | rfl <;> omega
  have hV0_g1_nc : (V0.getD (6 + g1.val) (.cst false)).isCst = false := by
    cases hc : (V0.getD (6 + g1.val) (.cst false)).isCst
    · rfl
    · exfalso
      have hne_out : 6 + g1.val ≠ P.out := by
        intro heq; apply hnc_a0
        apply isConst_of_out_cst P init0 (rs 0 false T6) hQ0_comp
        rw [← heq]; exact hc
      have hfan := min_gate_used hm g1.val g1.isLt hne_out
      obtain ⟨r, hr⟩ := Finset.one_le_card.mp (by rw [← list_countP_eq_fin_card]; exact hfan)
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hr
      have hr_gt : g1.val < r.val := by
        have := hwf r.val r.isLt
        have hr' : reads (6 + g1.val) P.steps[r.val] = true := hr
        simp only [reads, Bool.or_eq_true, beq_iff_eq] at hr'; omega
      have hr_drop := isDropped_of_reads_cst V0 (P.steps.get r) (6 + g1.val) hr hc
      rcases (hdrop0_iff r).mp hr_drop with h1 | h2
      · rw [h1] at hr_gt; omega
      · rw [h2] at hr

        obtain ⟨k2, _, hval2, _⟩ := elimList_val_at P.steps init0 (restrictOneInit_length 6 0 false) hwf g2.val g2.isLt
        have hne_ab := (hwf g2.val g2.isLt).2.2
        have hrg2' : reads 0 P.steps[g2.val] = true := hrg2
        have hr' : reads (6 + g1.val) P.steps[g2.val] = true := hr
        simp only [reads, Bool.or_eq_true, beq_iff_eq] at hrg2' hr'
        have ha_c : (V0.getD P.steps[g2.val].a (.cst false)).isCst = true := by
          rcases hrg2' with h1 | h1 <;> rcases hr' with h2 | h2
          · omega
          · rw [h1, hV0_0]; rfl
          · rw [h2]; exact hc
          · omega
        have hb_c : (V0.getD P.steps[g2.val].b (.cst false)).isCst = true := by
          rcases hrg2' with h1 | h1 <;> rcases hr' with h2 | h2
          · omega
          · rw [h2]; exact hc
          · rw [h1, hV0_0]; rfl
          · omega
        have hcst2 : (V0.getD (6 + g2.val) (.cst false)).isCst = true := by
          dsimp only [V0]; rw [hval2]; exact elimStep_cst_of_both_cst k2 V0 P.steps[g2.val] ha_c hb_c
        rw [hcst2] at hV0_g2_nc; simp at hV0_g2_nc

  set init1 := restrictOneInit 6 0 true
  set V1 := (elimList 6 P.steps init1 []).1
  have hV1_0 : V1.getD 0 (.cst false) = .cst true := by
    rw [elimList_getD_lt 6 P.steps init1 [] 0 (by simp [init1, restrictOneInit])]
    rw [restrictOneInit_getD 6 0 true 0 (by omega)]; rfl
  obtain ⟨k10, _, hval10, _⟩ := elimList_val_at P.steps init0 (restrictOneInit_length 6 0 false) hwf g1.val g1.isLt
  obtain ⟨k20, _, hval20, _⟩ := elimList_val_at P.steps init0 (restrictOneInit_length 6 0 false) hwf g2.val g2.isLt
  obtain ⟨k11, _, hval11, _⟩ := elimList_val_at P.steps init1 (restrictOneInit_length 6 0 true) hwf g1.val g1.isLt
  obtain ⟨k21, _, hval21, _⟩ := elimList_val_at P.steps init1 (restrictOneInit_length 6 0 true) hwf g2.val g2.isLt
  have hflip1 := flip_cst_of_noncst P.steps[g1.val] (hwf g1.val g1.isLt).2.2 0 false V0 V1 k10 k11
    hrg1 hV0_0 hV1_0 (by dsimp only [V0] at hV0_g1_nc; rwa [← hval10])
  have hflip2 := flip_cst_of_noncst P.steps[g2.val] (hwf g2.val g2.isLt).2.2 0 false V0 V1 k20 k21
    hrg2 hV0_0 hV1_0 (by dsimp only [V0] at hV0_g2_nc; rwa [← hval20])
  have hV1_g1_cst : (V1.getD (6 + g1.val) (.cst false)).isCst = true := by
    dsimp only [V1]; rw [hval11]; exact hflip1.1
  have hV1_g2_cst : (V1.getD (6 + g2.val) (.cst false)).isCst = true := by
    dsimp only [V1]; rw [hval21]; exact hflip2.1

  have hQ0_min : IsMin Q0 (rs 0 false T6) := by
    refine ⟨hQ0_comp, fun Q hQ => ?_⟩
    by_contra hlt
    exact lb_T6_a0 ⟨Q, by omega, hQ⟩
  have hnf_a0 : NoFunnel (rs 0 false T6) := T6_a0_nf
  obtain ⟨v, hv_ess_a0, _, hv_fan_Q0⟩ := no_funnel_first_gate hQ0_min (by omega) hnf_a0
  have hv_ne0 : v ≠ 0 := by
    intro h0; subst h0; exact T6_a0_not0 hv_ess_a0
  have hfan_v_P : fanout P.steps v.val = 1 := hfan_other v hv_ne0

  have hV0_isWire_other : ∀ j : Fin P.steps.length, j ≠ g1 → j ≠ g2 →
      (V0.getD (6 + j.val) (.cst false)).isWire v.val = false := by
    intro j hj1 hj2
    have hnd : isDropped V0 (P.steps.get j) = false := by
      cases eq : isDropped V0 (P.steps.get j)
      · rfl
      · exfalso
        rcases (hdrop0_iff j).mp eq with h | h
        · exact hj1 h
        · exact hj2 h
    obtain ⟨kj, hkj6, _, hwire⟩ := elimList_val_at P.steps init0 (restrictOneInit_length 6 0 false) hwf j.val j.isLt
    dsimp only [V0]; rw [hwire hnd]
    simp only [Val.isWire, beq_eq_false_iff_ne]; omega
  have hV0_isWire_in : ∀ k < 6, (V0.getD k (.cst false)).isWire v.val = true ↔ k = v.val := by
    intro k hk
    rw [elimList_getD_lt 6 P.steps init0 [] k (by simp [init0, restrictOneInit, hk])]
    rw [restrictOneInit_getD 6 0 false k hk]
    by_cases hk0 : k = 0
    · subst hk0; simp [Val.isWire]; exact fun h => hv_ne0 (Fin.ext h.symm)
    · simp [hk0, Val.isWire]
  have hV0_g1_wire : (V0.getD (6 + g1.val) (.cst false)).isWire v.val = true ↔ reads v.val (P.steps.get g1) = true := by
    have hval_eq : V0.getD (6 + g1.val) (.cst false) = (elimStep k10 V0 P.steps[g1.val]).2 := hval10
    rw [hval_eq]
    rcases hflip1.2 with ⟨ha0, hres⟩ | ⟨hb0, hres⟩
    · rw [hres, Val.isWire_xorFlip]
      have hblt := (hwf g1.val g1.isLt).2.1
      have hreads_b : reads v.val (P.steps.get g1) = true ↔ P.steps[g1.val].b = v.val := by
        simp only [List.get_eq_getElem, reads, Bool.or_eq_true, beq_iff_eq, ha0]
        constructor
        · rintro (h | h)
          · exfalso; exact hv_ne0 (Fin.ext h.symm)
          · exact h
        · intro h; exact Or.inr h
      rw [hreads_b]
      by_cases hbn : P.steps[g1.val].b < 6
      · exact hV0_isWire_in _ hbn
      · set g' : Fin P.steps.length := ⟨P.steps[g1.val].b - 6, by omega⟩
        have hbg' : P.steps[g1.val].b = 6 + g'.val := by dsimp [g']; omega
        have hg'1 : g' ≠ g1 := fun h => by have := congrArg Fin.val h; dsimp [g'] at this; omega
        have hg'2 : g' ≠ g2 := fun h => by have := congrArg Fin.val h; dsimp [g'] at this; omega
        rw [hbg', hV0_isWire_other g' hg'1 hg'2]; simp; omega
    · rw [hres, Val.isWire_xorFlip]
      have halt := (hwf g1.val g1.isLt).1
      have hreads_a : reads v.val (P.steps.get g1) = true ↔ P.steps[g1.val].a = v.val := by
        simp only [List.get_eq_getElem, reads, Bool.or_eq_true, beq_iff_eq, hb0]
        constructor
        · rintro (h | h)
          · exact h
          · exfalso; exact hv_ne0 (Fin.ext h.symm)
        · intro h; exact Or.inl h
      rw [hreads_a]
      by_cases han : P.steps[g1.val].a < 6
      · exact hV0_isWire_in _ han
      · set g' : Fin P.steps.length := ⟨P.steps[g1.val].a - 6, by omega⟩
        have hag' : P.steps[g1.val].a = 6 + g'.val := by dsimp [g']; omega
        have hg'1 : g' ≠ g1 := fun h => by have := congrArg Fin.val h; dsimp [g'] at this; omega
        have hg'2 : g' ≠ g2 := fun h => by have := congrArg Fin.val h; dsimp [g'] at this; omega
        rw [hag', hV0_isWire_other g' hg'1 hg'2]; simp; omega
  have hV0_g2_wire : (V0.getD (6 + g2.val) (.cst false)).isWire v.val = true ↔
      reads v.val (P.steps.get g2) = true ∨ (reads (6 + g1.val) (P.steps.get g2) = true ∧ reads v.val (P.steps.get g1) = true) := by
    have hval_eq : V0.getD (6 + g2.val) (.cst false) = (elimStep k20 V0 P.steps[g2.val]).2 := hval20
    rw [hval_eq]
    have hcheck_w : ∀ w < 6 + g2.val, ((V0.getD w (.cst false)).isWire v.val = true ↔
        w = v.val ∨ (w = 6 + g1.val ∧ reads v.val (P.steps.get g1) = true)) := by
      intro w hw
      by_cases hwn : w < 6
      · rw [hV0_isWire_in w hwn]; constructor
        · intro h; exact Or.inl h
        · rintro (h | ⟨h, _⟩)
          · exact h
          · omega
      · by_cases hw1 : w = 6 + g1.val
        · rw [hw1, hV0_g1_wire]; constructor
          · intro h; exact Or.inr ⟨rfl, h⟩
          · rintro (h | ⟨_, h⟩)
            · omega
            · exact h
        · set g' : Fin P.steps.length := ⟨w - 6, by omega⟩
          have hwg' : w = 6 + g'.val := by dsimp [g']; omega
          have hg'1 : g' ≠ g1 := fun h => hw1 (by rw [hwg', h])
          have hg'2 : g' ≠ g2 := fun h => by have := congrArg Fin.val h; dsimp [g'] at this; omega
          rw [hwg', hV0_isWire_other g' hg'1 hg'2]; simp; constructor <;> omega
    rcases hflip2.2 with ⟨ha0, hres⟩ | ⟨hb0, hres⟩
    · rw [hres, Val.isWire_xorFlip, hcheck_w _ (hwf g2.val g2.isLt).2.1]
      simp only [List.get_eq_getElem, reads, Bool.or_eq_true, beq_iff_eq, ha0]
      have h0v : (0 : ℕ) ≠ v.val := fun h => hv_ne0 (Fin.ext h.symm)
      have h0g : (0 : ℕ) ≠ 6 + g1.val := by omega
      simp [h0v, h0g]
    · rw [hres, Val.isWire_xorFlip, hcheck_w _ (hwf g2.val g2.isLt).1]
      simp only [List.get_eq_getElem, reads, Bool.or_eq_true, beq_iff_eq, hb0]
      have h0v : (0 : ℕ) ≠ v.val := fun h => hv_ne0 (Fin.ext h.symm)
      have h0g : (0 : ℕ) ≠ 6 + g1.val := by omega
      simp [h0v, h0g]

  have hQ0_fan_eq := elimList_fanout_emitted (m := 6) P.steps init0 (restrictOneInit_length 6 0 false) hwf v.val
  change fanout Q0.steps v.val = _ at hQ0_fan_eq
  rw [list_countP_eq_fin_card] at hQ0_fan_eq
  set S_Q0 := Finset.univ.filter fun j : Fin P.steps.length =>
    !(isDropped V0 (P.steps.get j)) &&
      ((V0.getD (P.steps.get j).a (.cst false)).isWire v.val ||
       (V0.getD (P.steps.get j).b (.cst false)).isWire v.val)
  have hS_Q0_card : 2 ≤ S_Q0.card := by rw [← hQ0_fan_eq]; exact hv_fan_Q0

  have hS_Q0_prop : ∀ j ∈ S_Q0, j ≠ g1 ∧ j ≠ g2 ∧
      (reads v.val (P.steps.get j) = true ∨
       (reads (6 + g1.val) (P.steps.get j) = true ∧ (V0.getD (6 + g1.val) (.cst false)).isWire v.val = true) ∨
       (reads (6 + g2.val) (P.steps.get j) = true ∧ (V0.getD (6 + g2.val) (.cst false)).isWire v.val = true)) := by
    intro j hj
    simp only [S_Q0, Finset.mem_filter, Finset.mem_univ, true_and, Bool.and_eq_true, Bool.not_eq_true',
      Bool.or_eq_true] at hj
    have hne1 : j ≠ g1 := fun h => by
      have hd := (hdrop0_iff j).mpr (Or.inl h); rw [hd] at hj; simp at hj
    have hne2 : j ≠ g2 := fun h => by
      have hd := (hdrop0_iff j).mpr (Or.inr h); rw [hd] at hj; simp at hj
    refine ⟨hne1, hne2, ?_⟩
    have hwhich : ∀ w < 6 + j.val, (V0.getD w (.cst false)).isWire v.val = true →
        w = v.val ∨
        (w = 6 + g1.val ∧ (V0.getD (6 + g1.val) (.cst false)).isWire v.val = true) ∨
        (w = 6 + g2.val ∧ (V0.getD (6 + g2.val) (.cst false)).isWire v.val = true) := by
      intro w hw hwi
      by_cases hwn : w < 6
      · exact Or.inl ((hV0_isWire_in w hwn).mp hwi)
      · by_cases hw1 : w = 6 + g1.val
        · exact Or.inr (Or.inl ⟨hw1, hw1 ▸ hwi⟩)
        · by_cases hw2 : w = 6 + g2.val
          · exact Or.inr (Or.inr ⟨hw2, hw2 ▸ hwi⟩)
          · set g' : Fin P.steps.length := ⟨w - 6, by omega⟩
            have hwg' : w = 6 + g'.val := by dsimp [g']; omega
            have hg'1 : g' ≠ g1 := fun h => hw1 (by rw [hwg', h])
            have hg'2 : g' ≠ g2 := fun h => hw2 (by rw [hwg', h])
            rw [hwg', hV0_isWire_other g' hg'1 hg'2] at hwi; simp at hwi
    rcases hj.2 with ha | hb
    · rcases hwhich (P.steps.get j).a (hwf j.val j.isLt).1 ha with h1 | ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact Or.inl (by rw [← h1]; simp [reads])
      · exact Or.inr (Or.inl ⟨by rw [← h1]; simp [reads], h2⟩)
      · exact Or.inr (Or.inr ⟨by rw [← h1]; simp [reads], h2⟩)
    · rcases hwhich (P.steps.get j).b (hwf j.val j.isLt).2.1 hb with h1 | ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact Or.inl (by rw [← h1]; simp [reads])
      · exact Or.inr (Or.inl ⟨by rw [← h1]; simp [reads], h2⟩)
      · exact Or.inr (Or.inr ⟨by rw [← h1]; simp [reads], h2⟩)

  have hg12_reads_v : reads v.val (P.steps.get g1) = true ∨ reads v.val (P.steps.get g2) = true := by
    by_contra hneither
    push Not at hneither
    have h1f : reads v.val (P.steps.get g1) = false := Bool.eq_false_iff.mpr hneither.1
    have h2f : reads v.val (P.steps.get g2) = false := Bool.eq_false_iff.mpr hneither.2
    have hw1f : (V0.getD (6 + g1.val) (.cst false)).isWire v.val = false := by
      cases eq : (V0.getD (6 + g1.val) (.cst false)).isWire v.val
      · rfl
      · exfalso; exact hneither.1 (hV0_g1_wire.mp eq)
    have hw2f : (V0.getD (6 + g2.val) (.cst false)).isWire v.val = false := by
      cases eq : (V0.getD (6 + g2.val) (.cst false)).isWire v.val
      · rfl
      · exfalso; rcases hV0_g2_wire.mp eq with h | ⟨_, h⟩
        · exact hneither.2 h
        · exact hneither.1 h
    have h2_le_1 : 2 ≤ fanout P.steps v.val := by
      unfold fanout; rw [list_countP_eq_fin_card]
      refine hS_Q0_card.trans (Finset.card_le_card fun j hj => ?_)
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      rcases (hS_Q0_prop j hj).2.2 with hv_r | ⟨_, hw1⟩ | ⟨_, hw2⟩
      · exact hv_r
      · rw [hw1f] at hw1; simp at hw1
      · rw [hw2f] at hw2; simp at hw2
    omega

  have hno_other_v : ∀ j : Fin P.steps.length, j ≠ g1 → j ≠ g2 → reads v.val (P.steps.get j) = false := by
    intro j hj1 hj2
    by_contra htr
    have hrt : reads v.val (P.steps.get j) = true := by
      cases eq : reads v.val (P.steps.get j)
      · exact absurd eq htr
      · rfl
    have h2 : 2 ≤ fanout P.steps v.val := by
      unfold fanout
      rcases hg12_reads_v with hg1v | hg2v
      · have hc : ({g1, j} : Finset (Fin P.steps.length)).card = 2 := by simp [Ne.symm hj1]
        rw [← hc]; apply countP_ge_card_of_subset
        intro k hk; simp only [Finset.mem_insert, Finset.mem_singleton] at hk
        rcases hk with h | h <;> rw [h]; exact hg1v; exact hrt
      · have hc : ({g2, j} : Finset (Fin P.steps.length)).card = 2 := by simp [Ne.symm hj2]
        rw [← hc]; apply countP_ge_card_of_subset
        intro k hk; simp only [Finset.mem_insert, Finset.mem_singleton] at hk
        rcases hk with h | h <;> rw [h]; exact hg2v; exact hrt
    omega

  have hdrops1_le4 : elimDrops 6 P.steps init1 [] ≤ 4 := by
    by_contra hge5
    have hU2 : HasUProg 6 (rs 0 true T6) 2 := by
      refine ⟨restrictProg (m := 6) P init1, ?_, restrictOne_computes hm.1 0 true⟩
      have hlen := restrictProg_len (m := 6) P init1; omega
    have hdlb := deps_lb hU2
    have hcard4 : (Ess (rs 0 true T6)).card = 4 := T6_a1_ess_card
    omega

  by_cases hg2_reads_g1 : reads (6 + g1.val) (P.steps.get g2) = true
  · obtain ⟨r1, hr1_mem, r2, hr2_mem, hr12_ne⟩ := Finset.one_lt_card.mp (by omega : 1 < S_Q0.card)
    have hr_prop : ∀ r ∈ S_Q0, r ≠ g1 ∧ r ≠ g2 ∧
        (reads (6 + g1.val) (P.steps.get r) = true ∨ reads (6 + g2.val) (P.steps.get r) = true) := by
      intro r hr
      obtain ⟨h1, h2, h3⟩ := hS_Q0_prop r hr
      refine ⟨h1, h2, ?_⟩
      rcases h3 with hv_r | ⟨hg1_r, _⟩ | ⟨hg2_r, _⟩
      · exfalso; rw [hno_other_v r h1 h2] at hv_r; simp at hv_r
      · exact Or.inl hg1_r
      · exact Or.inr hg2_r
    obtain ⟨hr1_g1, hr1_g2, hr1_reads⟩ := hr_prop r1 hr1_mem
    obtain ⟨hr2_g1, hr2_g2, hr2_reads⟩ := hr_prop r2 hr2_mem
    exact lb_T6_case2 P hm hwf hout hlen7 g1 g2 hg12 hrg1 hrg2 honly0 v hv_ne0 hg12_reads_v hno_other_v
      hV1_g1_cst hV1_g2_cst hdrops1_le4 r1 r2 hr12_ne hr1_g1 hr1_g2 hr2_g1 hr2_g2 hr1_reads hr2_reads hg2_reads_g1
  · have hex_gv_fan2 : ∃ gv : Fin P.steps.length, (gv = g1 ∨ gv = g2) ∧ 2 ≤ fanout P.steps (6 + gv.val) := by
      rcases hg12_reads_v with hg1v | hg2v
      · have hg2_not_v : reads v.val (P.steps.get g2) = false := by
          by_contra htr
          have hrt : reads v.val (P.steps.get g2) = true := by
            cases eq : reads v.val (P.steps.get g2)
            · exact absurd eq htr
            · rfl
          have h2 : 2 ≤ fanout P.steps v.val := by
            unfold fanout; have hc : ({g1, g2} : Finset (Fin P.steps.length)).card = 2 := by simp [hg12_ne]
            rw [← hc]; apply countP_ge_card_of_subset
            intro k hk; simp only [Finset.mem_insert, Finset.mem_singleton] at hk
            rcases hk with h | h <;> rw [h]; exact hg1v; exact hrt
          omega
        have hV0_g2_nw : (V0.getD (6 + g2.val) (.cst false)).isWire v.val = false := by
          cases eq : (V0.getD (6 + g2.val) (.cst false)).isWire v.val
          · rfl
          · exfalso; rcases hV0_g2_wire.mp eq with h | ⟨h, _⟩
            · rw [hg2_not_v] at h; simp at h
            · exact hg2_reads_g1 h
        refine ⟨g1, Or.inl rfl, ?_⟩
        unfold fanout; rw [list_countP_eq_fin_card]
        refine hS_Q0_card.trans (Finset.card_le_card fun j hj => ?_)
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        obtain ⟨hne1, hne2, h3⟩ := hS_Q0_prop j hj
        rcases h3 with hv_r | ⟨hg1_r, _⟩ | ⟨_, hw2⟩
        · exfalso; rw [hno_other_v j hne1 hne2] at hv_r; simp at hv_r
        · exact hg1_r
        · rw [hV0_g2_nw] at hw2; simp at hw2
      · have hg1_not_v : reads v.val (P.steps.get g1) = false := by
          by_contra htr
          have hrt : reads v.val (P.steps.get g1) = true := by
            cases eq : reads v.val (P.steps.get g1)
            · exact absurd eq htr
            · rfl
          have h2 : 2 ≤ fanout P.steps v.val := by
            unfold fanout; have hc : ({g1, g2} : Finset (Fin P.steps.length)).card = 2 := by simp [hg12_ne]
            rw [← hc]; apply countP_ge_card_of_subset
            intro k hk; simp only [Finset.mem_insert, Finset.mem_singleton] at hk
            rcases hk with h | h <;> rw [h]; exact hrt; exact hg2v
          omega
        have hV0_g1_nw : (V0.getD (6 + g1.val) (.cst false)).isWire v.val = false := by
          cases eq : (V0.getD (6 + g1.val) (.cst false)).isWire v.val
          · rfl
          · exfalso; have h := hV0_g1_wire.mp eq; rw [hg1_not_v] at h; simp at h
        refine ⟨g2, Or.inr rfl, ?_⟩
        unfold fanout; rw [list_countP_eq_fin_card]
        refine hS_Q0_card.trans (Finset.card_le_card fun j hj => ?_)
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        obtain ⟨hne1, hne2, h3⟩ := hS_Q0_prop j hj
        rcases h3 with hv_r | ⟨_, hw1⟩ | ⟨hg2_r, _⟩
        · exfalso; rw [hno_other_v j hne1 hne2] at hv_r; simp at hv_r
        · rw [hV0_g1_nw] at hw1; simp at hw1
        · exact hg2_r
    obtain ⟨gv, hgv_mem, hgv_fan2⟩ := hex_gv_fan2
    exact lb_T6_case1 P hm hwf g1 g2 gv hg12 hrg2 honly0 hV1_g1_cst hV1_g2_cst hdrops1_le4 hg2_reads_g1 hgv_mem hgv_fan2

end PEqualNP.Outside.L_meta_117259

theorem PEqualNP.Outside.L_meta_117259 : (∀ (gates : List PEqualNP.CircuitLowerBounds.Gate) (o : ℕ), (∀ g ∈ gates, (g.op = PEqualNP.CircuitLowerBounds.GateOp.and ∨ g.op = PEqualNP.CircuitLowerBounds.GateOp.or ∨ g.op = PEqualNP.CircuitLowerBounds.GateOp.not) ∧ g.inputs.length ≤ 2) → (∀ i j : Fin gates.length, (gates.get i).op = PEqualNP.CircuitLowerBounds.GateOp.not → (gates.get j).op = PEqualNP.CircuitLowerBounds.GateOp.not → i = j) → (∀ x : Fin 8 → Bool, PEqualNP.CircuitLowerBounds.Circuit.eval ⟨gates, o⟩ (List.ofFn x) = decide (∃ i < ([0, 4, 1, 4, 0, 5, 1, 5, 0, 6, 1, 6, 2, 6, 3, 6, 4, 6, 0, 7, 1, 7, 2, 7, 3, 7, 5, 7] : List ℕ).length / 2, (List.ofFn x).getD (([0, 4, 1, 4, 0, 5, 1, 5, 0, 6, 1, 6, 2, 6, 3, 6, 4, 6, 0, 7, 1, 7, 2, 7, 3, 7, 5, 7] : List ℕ).getD (2 * i) 0) false = true ∧ (List.ofFn x).getD (([0, 4, 1, 4, 0, 5, 1, 5, 0, 6, 1, 6, 2, 6, 3, 6, 4, 6, 0, 7, 1, 7, 2, 7, 3, 7, 5, 7] : List ℕ).getD (2 * i + 1) 0) false = true)) → ∃ (gates' : List PEqualNP.CircuitLowerBounds.Gate) (o' : ℕ), (∀ g ∈ gates', (g.op = PEqualNP.CircuitLowerBounds.GateOp.and ∨ g.op = PEqualNP.CircuitLowerBounds.GateOp.or) ∧ g.inputs.length ≤ 2) ∧ gates'.length ≤ gates.length ∧ ∀ x : Fin 8 → Bool, PEqualNP.CircuitLowerBounds.Circuit.eval ⟨gates', o'⟩ (List.ofFn x) = decide (∃ i < ([0, 4, 1, 4, 0, 5, 1, 5, 0, 6, 1, 6, 2, 6, 3, 6, 4, 6, 0, 7, 1, 7, 2, 7, 3, 7, 5, 7] : List ℕ).length / 2, (List.ofFn x).getD (([0, 4, 1, 4, 0, 5, 1, 5, 0, 6, 1, 6, 2, 6, 3, 6, 4, 6, 0, 7, 1, 7, 2, 7, 3, 7, 5, 7] : List ℕ).getD (2 * i) 0) false = true ∧ (List.ofFn x).getD (([0, 4, 1, 4, 0, 5, 1, 5, 0, 6, 1, 6, 2, 6, 3, 6, 4, 6, 0, 7, 1, 7, 2, 7, 3, 7, 5, 7] : List ℕ).getD (2 * i + 1) 0) false = true)) := by
  intro gates o hfan _hnot1 hev
  by_cases h11 : 11 ≤ gates.length
  · exact ⟨PEqualNP.Outside.L_meta_117259.witness11, 18,
      PEqualNP.Outside.L_meta_117259.witness11_mono, h11, PEqualNP.Outside.L_meta_117259.witness11_eval⟩
  · by_cases hnoNot : ∀ g ∈ gates, g.op ≠ PEqualNP.CircuitLowerBounds.GateOp.not
    · refine ⟨gates, o, fun g hg => ?_, le_rfl, hev⟩
      rcases hfan g hg with ⟨h1 | h2 | h3, hlen⟩
      · exact ⟨Or.inl h1, hlen⟩
      · exact ⟨Or.inr h2, hlen⟩
      · exact absurd h3 (hnoNot g hg)
    · exfalso
      push Not at hnoNot
      obtain ⟨g0, hg0_mem, hg0_not⟩ := hnoNot
      have hnot_pos : 1 ≤ gates.countP PEqualNP.Outside.L_meta_117259.isNotGate := by
        rw [Nat.one_le_iff_ne_zero]
        intro h0
        have := List.countP_eq_zero.mp h0 g0 hg0_mem
        simp [PEqualNP.Outside.L_meta_117259.isNotGate, hg0_not] at this
      have hsum : ∀ l : List PEqualNP.CircuitLowerBounds.Gate,
          l.countP PEqualNP.Outside.L_meta_117259.isNotGate +
          l.countP (fun g => !(PEqualNP.Outside.L_meta_117259.isNotGate g)) = l.length := by
        intro l
        induction l with
        | nil => rfl
        | cons g gs ih =>
          simp only [List.countP_cons, List.length_cons]
          cases PEqualNP.Outside.L_meta_117259.isNotGate g <;> simp <;> omega
      have hsum_g := hsum gates
      have hU := PEqualNP.Outside.L_meta_117259.circuit_to_uprog gates o
        PEqualNP.Outside.L_meta_117259.target hfan hev
      have hU9 : PEqualNP.Outside.L_meta_117259.HasUProg 8 PEqualNP.Outside.L_meta_117259.target 9 := by
        rcases hU with ⟨P, hPl, hPc⟩
        exact ⟨P, by omega, hPc⟩
      exact PEqualNP.Outside.L_meta_117259.lb_T6 (PEqualNP.Outside.L_meta_117259.elim_pair hU9)
