import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_4422_aux

def bit (k : Nat) (v : Bool) : ZMod k := if v then 1 else 0

def InHull (k : Nat) (R : Finset (Fin 4 → Bool)) (x : Fin 4 → Bool) : Prop :=
  ∃ c : (Fin 4 → Bool) → ZMod k,
    (∑ p ∈ R, c p) = 1 ∧ ∀ i, (∑ p ∈ R, c p * bit k (p i)) = bit k (x i)

noncomputable def hull (k : Nat) (R : Finset (Fin 4 → Bool)) : Finset (Fin 4 → Bool) :=
  @Finset.filter (Fin 4 → Bool) (fun x => InHull k R x) (fun x => Classical.propDecidable (InHull k R x)) Finset.univ

def rel : Finset (Fin 4 → Bool) :=
  Finset.univ.filter (fun p => ((∑ i : Fin 4, if p i = true then 2 ^ (i : Nat) else 0 : Nat) ∈ ({} : Finset Nat) ↔ (1 : Nat) = 1))

def evalForm (f : ZMod 3 × (Fin 4 → ZMod 3)) (x : Fin 4 → Bool) : ZMod 3 :=
  f.1 + ∑ i : Fin 4, f.2 i * bit 3 (x i)

lemma inHull_self {R : Finset (Fin 4 → Bool)} {x : Fin 4 → Bool} (hx : x ∈ R) : InHull 3 R x := by
  refine ⟨fun p => if p = x then (1 : ZMod 3) else 0, ?_, ?_⟩
  · simp [hx]
  · intro i; simp [hx, ite_mul]

lemma sep_form {R : Finset (Fin 4 → Bool)} {x : Fin 4 → Bool}
    (f : ZMod 3 × (Fin 4 → ZMod 3))
    (hR : ∀ p ∈ R, evalForm f p = 0) (hx : InHull 3 R x) :
    evalForm f x = 0 := by
  rcases hx with ⟨c, h1, h2⟩
  unfold evalForm at hR ⊢
  have hlin : f.1 + ∑ i : Fin 4, f.2 i * bit 3 (x i) =
      ∑ p ∈ R, c p * (f.1 + ∑ i : Fin 4, f.2 i * bit 3 (p i)) := by
    calc f.1 + ∑ i : Fin 4, f.2 i * bit 3 (x i)
        = (∑ p ∈ R, c p) * f.1 + ∑ i : Fin 4, f.2 i * (∑ p ∈ R, c p * bit 3 (p i)) := by
            rw [h1, one_mul]; congr 1; refine Finset.sum_congr rfl fun i _ => by rw [h2 i]
      _ = ∑ p ∈ R, (c p * f.1 + ∑ i : Fin 4, c p * (f.2 i * bit 3 (p i))) := by
            rw [Finset.sum_mul, Finset.sum_add_distrib]
            congr 1
            simp_rw [Finset.mul_sum]
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun i _ => by ring
      _ = ∑ p ∈ R, c p * (f.1 + ∑ i : Fin 4, f.2 i * bit 3 (p i)) := by
            refine Finset.sum_congr rfl fun p _ => by rw [mul_add, Finset.mul_sum]
  rw [hlin]
  exact Finset.sum_eq_zero fun p hp => by rw [hR p hp, mul_zero]

def forms : List (ZMod 3 × (Fin 4 → ZMod 3)) := [((1 : ZMod 3), (![(0 : ZMod 3), (0 : ZMod 3), (0 : ZMod 3), (0 : ZMod 3)] : Fin 4 → ZMod 3))]

set_option maxRecDepth 100000 in
lemma forms_vanish : ∀ f ∈ forms, ∀ p ∈ rel, evalForm f p = 0 := by decide +kernel

set_option maxRecDepth 100000 in
lemma forms_cut : ∀ x : Fin 4 → Bool, (∀ f ∈ forms, evalForm f x = 0) → x ∈ rel := by decide +kernel

lemma main : rel = hull 3 rel := by
  ext x
  simp only [hull, Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · exact inHull_self
  · intro hx
    exact forms_cut x (fun f hf => sep_form f (forms_vanish f hf) hx)

end PEqualNP.Outside.L_lib_4422_aux

theorem PEqualNP.Outside.L_lib_4422 : (
let bit : (k : Nat) → Bool → ZMod k := fun k v => if v then 1 else 0
let InHull : (k : Nat) → Finset (Fin 4 → Bool) → (Fin 4 → Bool) → Prop := fun k R x =>
  ∃ c : (Fin 4 → Bool) → ZMod k,
    (∑ p ∈ R, c p) = 1 ∧ ∀ i, (∑ p ∈ R, c p * bit k (p i)) = bit k (x i)
let hull : (k : Nat) → Finset (Fin 4 → Bool) → Finset (Fin 4 → Bool) := fun k R =>
  @Finset.filter (Fin 4 → Bool) (fun x => InHull k R x) (fun x => Classical.propDecidable (InHull k R x))
    Finset.univ
let rel : Finset (Fin 4 → Bool) :=
  Finset.univ.filter (fun p => ((∑ i : Fin 4, if p i = true then 2 ^ (i : Nat) else 0 : Nat) ∈ ({} : Finset Nat) ↔ (1 : Nat) = 1))
rel = hull 3 rel
) :=
  PEqualNP.Outside.L_lib_4422_aux.main
