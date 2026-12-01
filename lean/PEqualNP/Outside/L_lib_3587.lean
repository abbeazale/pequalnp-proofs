import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_3587

def rel : Finset (Fin 4 → Bool) :=
  Finset.univ.filter (fun p =>
    ((∑ i : Fin 4, if p i = true then 2 ^ (i : Nat) else 0 : Nat) ∈
      ({1, 2, 4, 7, 8, 11, 13, 14} : Finset Nat) ↔ (1 : Nat) = 1))

def bit (b : Bool) : ZMod 4 := if b then 1 else 0

def inHull (x : Fin 4 → Bool) : Prop :=
  ∃ c : (Fin 4 → Bool) → ZMod 4,
    (∑ p ∈ rel, c p) = 1 ∧ ∀ i, (∑ p ∈ rel, c p * bit (p i)) = bit (x i)

set_option maxRecDepth 5000 in
theorem relParity : ∀ x : Fin 4 → Bool, x ∈ rel ↔ 2 * (∑ i, bit (x i)) = 2 := by
  decide +kernel

theorem hullParity (x : Fin 4 → Bool) (hx : inHull x) :
    2 * (∑ i, bit (x i)) = 2 := by
  obtain ⟨c, total, coords⟩ := hx
  calc
    2 * (∑ i, bit (x i)) = ∑ i, ∑ p ∈ rel, c p * (2 * bit (p i)) := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i _
      rw [← coords i, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro p _
      ring
    _ = ∑ p ∈ rel, c p * (2 * (∑ i, bit (p i))) := by
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro p _
      rw [← Finset.mul_sum, ← Finset.mul_sum]
    _ = ∑ p ∈ rel, c p * 2 := by
      apply Finset.sum_congr rfl
      intro p hp
      rw [(relParity p).mp hp]
    _ = 2 := by rw [← Finset.sum_mul, total, one_mul]

theorem memHull (x : Fin 4 → Bool) (hx : x ∈ rel) : inHull x := by
  refine ⟨fun p => if p = x then 1 else 0, ?_, ?_⟩
  · simp [Finset.sum_ite_eq', hx]
  · intro i
    simp [ite_mul, Finset.sum_ite_eq', hx]

theorem result :
    @Finset.filter (Fin 4 → Bool) inHull (fun x => Classical.propDecidable (inHull x))
      Finset.univ = rel := by
  ext x
  rw [@Finset.mem_filter _ _ (fun x => Classical.propDecidable (inHull x)) _]
  constructor
  · intro h
    exact (relParity x).mpr (hullParity x h.2)
  · intro h
    exact ⟨Finset.mem_univ _, memHull x h⟩

end PEqualNP.Outside.L_lib_3587

theorem PEqualNP.Outside.L_lib_3587 : (
    let rel : Finset (Fin 4 → Bool) :=
      Finset.univ.filter (fun p => ((∑ i : Fin 4, if p i = true then 2 ^ (i : Nat) else 0 : Nat) ∈ ({1, 2, 4, 7, 8, 11, 13, 14} : Finset Nat) ↔ (1 : Nat) = 1))
    let bit : (k : Nat) → Bool → ZMod k := fun k v => if v then 1 else 0
    let InHull : (k : Nat) → Finset (Fin 4 → Bool) → (Fin 4 → Bool) → Prop := fun k R x =>
      ∃ c : (Fin 4 → Bool) → ZMod k,
        (∑ p ∈ R, c p) = 1 ∧ ∀ i, (∑ p ∈ R, c p * bit k (p i)) = bit k (x i)
    let hull : (k : Nat) → Finset (Fin 4 → Bool) → Finset (Fin 4 → Bool) := fun k R =>
      @Finset.filter (Fin 4 → Bool) (fun x => InHull k R x) (fun x => Classical.propDecidable (InHull k R x))
        Finset.univ
    hull 4 rel = rel) := by
  exact PEqualNP.Outside.L_lib_3587.result
