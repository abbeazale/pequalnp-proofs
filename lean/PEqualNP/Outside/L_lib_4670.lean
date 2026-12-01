import Mathlib

namespace PEqualNP.Outside.L_lib_4670

def point (mask : Nat) (i : Fin 6) : Bool := mask.testBit i.val

def rel : Finset (Fin 6 → Bool) :=
  Finset.univ.filter (fun p => ((∑ i : Fin 6, if p i = true then 2 ^ (i : Nat) else 0 : Nat) ∈ ({1, 5, 9, 10, 19, 28, 35, 44, 53, 54, 58, 62} : Finset Nat) ↔ (1 : Nat) = 1))
def coeff (p : Fin 6 → Bool) : ZMod 3 :=
  if p = point 1 then 1 else
  if p = point 10 then 1 else
  if p = point 9 then 2 else
  0

set_option maxRecDepth 8000 in
theorem pointOutside : point 2 ∉ rel := by decide +kernel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 0 in
theorem weightsSum : (∑ p ∈ rel, coeff p) = 1 := by decide +kernel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 0 in
theorem coordinates : ∀ i : Fin 6,
    (∑ p ∈ rel, coeff p * (if p i then 1 else 0)) = (if point 2 i then 1 else 0) := by
  decide +kernel

end PEqualNP.Outside.L_lib_4670

theorem PEqualNP.Outside.L_lib_4670 : (¬ (
    let bit : (k : Nat) → Bool → ZMod k := fun k v => if v then 1 else 0
    let InHull : (k : Nat) → Finset (Fin 6 → Bool) → (Fin 6 → Bool) → Prop := fun k R x =>
      ∃ c : (Fin 6 → Bool) → ZMod k,
        (∑ p ∈ R, c p) = 1 ∧ ∀ i, (∑ p ∈ R, c p * bit k (p i)) = bit k (x i)
    let hull : (k : Nat) → Finset (Fin 6 → Bool) → Finset (Fin 6 → Bool) := fun k R =>
      @Finset.filter (Fin 6 → Bool) (fun x => InHull k R x) (fun x => Classical.propDecidable (InHull k R x))
        Finset.univ
    let rel : Finset (Fin 6 → Bool) :=
      Finset.univ.filter (fun p => ((∑ i : Fin 6, if p i = true then 2 ^ (i : Nat) else 0 : Nat) ∈ ({1, 5, 9, 10, 19, 28, 35, 44, 53, 54, 58, 62} : Finset Nat) ↔ (1 : Nat) = 1))
    rel = hull 3 rel)) := by
  intro given
  have equals := given.symm
  have outside := PEqualNP.Outside.L_lib_4670.pointOutside
  change _ = PEqualNP.Outside.L_lib_4670.rel at equals
  apply outside
  rw [← equals]
  apply (@Finset.mem_filter _ _ (fun x => Classical.propDecidable _) _).mpr
  exact ⟨Finset.mem_univ _, PEqualNP.Outside.L_lib_4670.coeff, PEqualNP.Outside.L_lib_4670.weightsSum, PEqualNP.Outside.L_lib_4670.coordinates⟩
