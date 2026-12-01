import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_4446_aux

def bit (k : Nat) (v : Bool) : ZMod k := if v then 1 else 0

def InHull (k : Nat) (R : Finset (Fin 4 → Bool)) (x : Fin 4 → Bool) : Prop :=
  ∃ c : (Fin 4 → Bool) → ZMod k,
    (∑ p ∈ R, c p) = 1 ∧ ∀ i, (∑ p ∈ R, c p * bit k (p i)) = bit k (x i)

noncomputable def hull (k : Nat) (R : Finset (Fin 4 → Bool)) : Finset (Fin 4 → Bool) :=
  @Finset.filter (Fin 4 → Bool) (fun x => InHull k R x) (fun x => Classical.propDecidable (InHull k R x)) Finset.univ

def rel : Finset (Fin 4 → Bool) :=
  Finset.univ.filter (fun p => ((∑ i : Fin 4, if p i = true then 2 ^ (i : Nat) else 0 : Nat) ∈ ({0, 1, 2, 6, 9, 13, 14, 15} : Finset Nat) ↔ (1 : Nat) = 1))

def x0 : Fin 4 → Bool := ![true, true, false, false]
def p0 : Fin 4 → Bool := ![false, false, false, false]
def p1 : Fin 4 → Bool := ![true, false, false, false]
def p2 : Fin 4 → Bool := ![false, true, false, false]
def supp : Finset (Fin 4 → Bool) := {p0, p1, p2}
def c0 (p : Fin 4 → Bool) : ZMod 2 := if p = p0 then (1 : ZMod 2) else if p = p1 then (1 : ZMod 2) else if p = p2 then (1 : ZMod 2) else (0 : ZMod 2)

lemma hsub : supp ⊆ rel := by
  intro p hp
  simp only [supp, Finset.mem_insert, Finset.mem_singleton] at hp
  rcases hp with rfl | rfl | rfl <;> decide +kernel

lemma hzero : ∀ p ∈ rel, p ∉ supp → c0 p = (0 : ZMod 2) := by
  intro p _ hp
  simp only [supp, Finset.mem_insert, Finset.mem_singleton, not_or] at hp
  simp [c0, hp]

lemma hc1 : (∑ p ∈ rel, c0 p) = (1 : ZMod 2) := by
  rw [← Finset.sum_subset hsub hzero]
  decide +kernel

lemma hci : ∀ i : Fin 4, (∑ p ∈ rel, c0 p * bit 2 (p i)) = bit 2 (x0 i) := by
  intro i
  rw [← Finset.sum_subset hsub (fun p hp hns => by rw [hzero p hp hns, zero_mul])]
  fin_cases i <;> decide +kernel

lemma hx_not : x0 ∉ rel := by decide +kernel

lemma main : ¬ (rel = hull 2 rel) := by
  intro heq
  have hmem := Finset.ext_iff.mp heq x0
  have hx : x0 ∈ rel := hmem.mpr ((@Finset.mem_filter _ _ (fun x => Classical.propDecidable _) _ _).mpr ⟨Finset.mem_univ _, c0, hc1, hci⟩)
  exact hx_not hx

end PEqualNP.Outside.L_lib_4446_aux

theorem PEqualNP.Outside.L_lib_4446 : ¬ (let bit : (k : Nat) → Bool → ZMod k := fun k v => if v then 1 else 0
let InHull : (k : Nat) → Finset (Fin 4 → Bool) → (Fin 4 → Bool) → Prop := fun k R x =>
  ∃ c : (Fin 4 → Bool) → ZMod k,
    (∑ p ∈ R, c p) = 1 ∧ ∀ i, (∑ p ∈ R, c p * bit k (p i)) = bit k (x i)
let hull : (k : Nat) → Finset (Fin 4 → Bool) → Finset (Fin 4 → Bool) := fun k R =>
  @Finset.filter (Fin 4 → Bool) (fun x => InHull k R x) (fun x => Classical.propDecidable (InHull k R x))
    Finset.univ
let rel : Finset (Fin 4 → Bool) :=
  Finset.univ.filter (fun p => ((∑ i : Fin 4, if p i = true then 2 ^ (i : Nat) else 0 : Nat) ∈ ({0, 1, 2, 6, 9, 13, 14, 15} : Finset Nat) ↔ (1 : Nat) = 1))
rel = hull 2 rel) :=
  PEqualNP.Outside.L_lib_4446_aux.main
