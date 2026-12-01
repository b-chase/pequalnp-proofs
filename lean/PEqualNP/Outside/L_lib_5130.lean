import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_5130_aux

theorem weighted {n k m : Nat} {R : Finset (Fin n → Bool)}
    (bit : Bool → ZMod k) (x : Fin n → Bool)
    (point : Fin m → Fin n → Bool) (weight : Fin m → ZMod k)
    (member : ∀ j, point j ∈ R) (total : ∑ j, weight j = 1)
    (coord : ∀ i, ∑ j, weight j * bit (point j i) = bit (x i)) :
    ∃ c : (Fin n → Bool) → ZMod k, (∑ p ∈ R, c p) = 1 ∧
      ∀ i, (∑ p ∈ R, c p * bit (p i)) = bit (x i) := by
  classical
  let c (p : Fin n → Bool) : ZMod k := ∑ j, if point j = p then weight j else 0
  have gather (f : (Fin n → Bool) → ZMod k) :
      (∑ p ∈ R, c p * f p) = ∑ j, weight j * f (point j) := by
    simp only [c, Finset.sum_mul, ite_mul, zero_mul]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro j _
    exact Finset.sum_ite_eq_of_mem R (point j) (fun p => weight j * f p) (member j)
  refine ⟨c, ?_, fun i => (gather (fun p => bit (p i))).trans (coord i)⟩
  simpa only [mul_one] using (gather (fun _ => 1)).trans (by simpa only [mul_one] using total)

theorem distinguish {α : Type*} (x : α) {S T : Finset α} (hs : x ∈ S) (ht : x ∉ T) : S ≠ T := by
  intro h
  exact ht (h ▸ hs)

theorem distinguish_symm {α : Type*} (x : α) {S T : Finset α} (hs : x ∈ S) (ht : x ∉ T) : T ≠ S := by
  intro h
  exact ht (h.symm ▸ hs)

end PEqualNP.Outside.L_lib_5130_aux

theorem PEqualNP.Outside.L_lib_5130 : ¬ (
let bit : (k : Nat) → Bool → ZMod k := fun k v => if v then 1 else 0
let InHull : (k : Nat) → Finset (Fin 7 → Bool) → (Fin 7 → Bool) → Prop := fun k R x =>
  ∃ c : (Fin 7 → Bool) → ZMod k,
    (∑ p ∈ R, c p) = 1 ∧ ∀ i, (∑ p ∈ R, c p * bit k (p i)) = bit k (x i)
let hull : (k : Nat) → Finset (Fin 7 → Bool) → Finset (Fin 7 → Bool) := fun k R =>
  @Finset.filter (Fin 7 → Bool) (fun x => InHull k R x) (fun x => Classical.propDecidable (InHull k R x))
    Finset.univ
let rel : Finset (Fin 7 → Bool) :=
  Finset.univ.filter (fun p => ((∑ i : Fin 7, if p i = true then 2 ^ (i : Nat) else 0 : Nat) ∈ ({1, 3, 5, 7, 9, 11, 13, 15, 17, 19, 21, 23, 25, 27, 29, 31, 33, 35, 37, 39, 41, 43, 45, 47, 49, 51, 53, 55, 72, 74, 76, 78, 80, 82, 84, 86, 88, 90, 92, 94, 96, 98, 100, 102, 104, 106, 108, 110, 112, 114, 116, 118, 120, 122, 124, 126} : Finset Nat) ↔ (0 : Nat) = 1))
rel = hull 2 rel
) := by
  apply PEqualNP.Outside.L_lib_5130_aux.distinguish_symm (fun i : Fin 7 => (49 : Nat).testBit i.val)
  · apply (@Finset.mem_filter _ _ (fun x => Classical.propDecidable _) _ _).mpr
    refine ⟨Finset.mem_univ _, ?_⟩
    apply PEqualNP.Outside.L_lib_5130_aux.weighted (k := 2) (fun b => if b then 1 else 0)
      (fun i : Fin 7 => (49 : Nat).testBit i.val)
      (fun j i => ((![0, 8, 57] : Fin 3 → Nat) j).testBit i.val) ((![1, 1, 1] : Fin 3 → ZMod 2))
    · intro j
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
      revert j
      decide +kernel
    · decide +kernel
    · decide +kernel
  · intro h
    have hm := (Finset.mem_filter.mp h).2
    revert hm
    decide +kernel
