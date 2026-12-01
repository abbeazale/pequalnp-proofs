import Mathlib

namespace PEqualNP.Outside.L_lib_4326

def point (mask : Nat) (i : Fin 7) : Bool := mask.testBit i.val

def rel : Finset (Fin 7 → Bool) :=
  Finset.univ.filter (fun p => ((∑ i : Fin 7, if p i = true then 2 ^ (i : Nat) else 0 : Nat) ∈ ({1, 5, 9, 13, 21, 29, 33, 35, 37, 39, 41, 43, 45, 47, 50, 54, 61, 66, 73, 77, 80, 82, 84, 86, 88, 90, 92, 94, 98, 106, 114, 118, 122, 126} : Finset Nat) ↔ (0 : Nat) = 1))

def coeff (p : Fin 7 → Bool) : ZMod 4 :=
  if p = point 0 then 1 else
  if p = point 3 then 1 else
  if p = point 2 then 3 else
  0

set_option maxRecDepth 8000 in
theorem pointOutside : point 1 ∉ rel := by decide +kernel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 0 in
theorem weightsSum : (∑ p ∈ rel, coeff p) = 1 := by decide +kernel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 0 in
theorem coordinates : ∀ i : Fin 7,
    (∑ p ∈ rel, coeff p * (if p i then 1 else 0)) = (if point 1 i then 1 else 0) := by
  decide +kernel

end PEqualNP.Outside.L_lib_4326

theorem PEqualNP.Outside.L_lib_4326 : (¬ (
    let rel : Finset (Fin 7 → Bool) :=
      Finset.univ.filter (fun p => ((∑ i : Fin 7, if p i = true then 2 ^ (i : Nat) else 0 : Nat) ∈ ({1, 5, 9, 13, 21, 29, 33, 35, 37, 39, 41, 43, 45, 47, 50, 54, 61, 66, 73, 77, 80, 82, 84, 86, 88, 90, 92, 94, 98, 106, 114, 118, 122, 126} : Finset Nat) ↔ (0 : Nat) = 1))
    let bit : (k : Nat) → Bool → ZMod k := fun k v => if v then 1 else 0
    let InHull : (k : Nat) → Finset (Fin 7 → Bool) → (Fin 7 → Bool) → Prop := fun k R x =>
      ∃ c : (Fin 7 → Bool) → ZMod k,
        (∑ p ∈ R, c p) = 1 ∧ ∀ i, (∑ p ∈ R, c p * bit k (p i)) = bit k (x i)
    let hull : (k : Nat) → Finset (Fin 7 → Bool) → Finset (Fin 7 → Bool) := fun k R =>
      @Finset.filter (Fin 7 → Bool) (fun x => InHull k R x) (fun x => Classical.propDecidable (InHull k R x))
        Finset.univ
    hull 4 rel = rel)) := by
  intro equals
  have outside := PEqualNP.Outside.L_lib_4326.pointOutside
  change _ = PEqualNP.Outside.L_lib_4326.rel at equals
  apply outside
  rw [← equals]
  apply (@Finset.mem_filter _ _ (fun x => Classical.propDecidable _) _).mpr
  exact ⟨Finset.mem_univ _, PEqualNP.Outside.L_lib_4326.coeff, PEqualNP.Outside.L_lib_4326.weightsSum, PEqualNP.Outside.L_lib_4326.coordinates⟩
