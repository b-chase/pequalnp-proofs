import PEqualNP.Defs
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Fin

namespace PEqualNP.Outside.L_lib_1552_aux

namespace Lower1552Semantic

open PEqualNP.CircuitLowerBounds

private def step (w : List Bool) (g : Gate) : List Bool :=
  w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)]

private def wires (gs : List Gate) (x : List Bool) : List Bool := gs.foldl step x

private theorem wires_snoc (gs : List Gate) (g : Gate) (x : List Bool) :
    wires (gs ++ [g]) x = step (wires gs x) g := by
  simp [wires]

private theorem wires_length (gs : List Gate) (x : List Bool) :
    (wires gs x).length = x.length + gs.length := by
  induction gs using List.reverseRecOn with
  | nil => simp [wires]
  | append_singleton gs g ih => rw [wires_snoc, step]; simp [ih, Nat.add_assoc]

private theorem wire_before (gs : List Gate) (g : Gate) (x : List Bool) {i : ℕ}
    (h : i < x.length + gs.length) :
    (wires (gs ++ [g]) x).getD i false = (wires gs x).getD i false := by
  rw [wires_snoc, step]
  have h' : i < (wires gs x).length := by simpa [wires_length] using h
  simp [List.getD_eq_getElem?_getD, List.getElem?_append_left h']

private theorem wire_last (gs : List Gate) (g : Gate) (x : List Bool) :
    (wires (gs ++ [g]) x).getD (x.length + gs.length) false =
      g.op.eval (g.inputs.map fun i => (wires gs x).getD i false) := by
  rw [wires_snoc, step, ← wires_length]
  simp [List.getD_eq_getElem?_getD]

def LocalSelector (n : ℕ) (full : List Gate) (anchor : List Bool)
    (select : ℕ → Finset ℕ) : Prop :=
  ∀ (pre : List Gate) (g : Gate) (post : List Gate),
    full = pre ++ [g] ++ post → ∀ y : List Bool, y.length = n →
      (∀ i ∈ select pre.length,
        (wires pre y).getD i false = (wires pre anchor).getD i false) →
      g.op.eval (g.inputs.map fun i => (wires pre y).getD i false) =
        g.op.eval (g.inputs.map fun i => (wires pre anchor).getD i false)

theorem extractAux (n : ℕ) (full : List Gate) (anchor : List Bool) (ha : anchor.length = n)
    (select : ℕ → Finset ℕ)
    (prior : ∀ j < full.length, ∀ i ∈ select j, i < n + j)
    (hlocal : LocalSelector n full anchor select) :
    ∀ (pre tail : List Gate), full = pre ++ tail →
      ∀ (P : Finset ℕ), (∀ i ∈ P, i < n + pre.length) →
      ∃ D G : Finset ℕ,
        (∀ i ∈ D, i < n) ∧ (∀ j ∈ G, j < pre.length) ∧
        (∀ i ∈ P, i ∈ D ∨ ∃ j ∈ G, i = n + j) ∧
        (∀ j ∈ G, ∀ i ∈ select j, i ∈ D ∨ ∃ k ∈ G, i = n + k) ∧
        (∀ y : List Bool, y.length = n →
          (∀ i ∈ D, y.getD i false = anchor.getD i false) →
          ∀ i ∈ P, (wires pre y).getD i false = (wires pre anchor).getD i false) := by
  intro pre
  induction pre using List.reverseRecOn with
  | nil =>
    intro tail _ P hb
    refine ⟨P, ∅, hb, by simp, ?_, by simp, ?_⟩
    · intro i hi
      exact Or.inl hi
    · intro y _ eq i hi
      exact eq i hi
  | append_singleton pre g ih =>
    intro tail hfull P hb
    let k := n + pre.length
    have hpre : full = pre ++ (g :: tail) := by simpa [List.append_assoc] using hfull
    have hkfull : pre.length < full.length := by rw [hfull]; simp
    have hsmall : ∀ i ∈ P.erase k, i < k := by
      intro i hi
      have h := hb i (Finset.mem_of_mem_erase hi)
      have hn := Finset.ne_of_mem_erase hi
      dsimp [k] at *
      simp at h
      omega
    have hselect : ∀ i ∈ select pre.length, i < k := by
      intro i hi
      exact prior _ hkfull i hi
    by_cases hmark : k ∈ P
    · let Q := P.erase k ∪ select pre.length
      have hq : ∀ i ∈ Q, i < n + pre.length := by
        intro i hi
        rcases Finset.mem_union.mp hi with hi | hi
        · exact hsmall i hi
        · exact hselect i hi
      obtain ⟨D, G, hD, hG, hcov, hclosed, hstable⟩ := ih (g :: tail) hpre Q hq
      refine ⟨D, insert pre.length G, hD, ?_, ?_, ?_, ?_⟩
      · intro j hj
        rcases Finset.mem_insert.mp hj with rfl | hj
        · simp
        · have := hG j hj
          simp at this ⊢
          omega
      · intro i hi
        by_cases hi' : i = k
        · right
          exact ⟨pre.length, Finset.mem_insert_self _ _, hi'⟩
        · have hie : i ∈ P.erase k := Finset.mem_erase.mpr ⟨hi', hi⟩
          rcases hcov i (Finset.mem_union_left _ hie) with h | ⟨j, hj, h⟩
          · exact Or.inl h
          · exact Or.inr ⟨j, Finset.mem_insert_of_mem hj, h⟩
      · intro j hj i hi
        rcases Finset.mem_insert.mp hj with rfl | hj
        · rcases hcov i (Finset.mem_union_right _ hi) with h | ⟨l, hl, h⟩
          · exact Or.inl h
          · exact Or.inr ⟨l, Finset.mem_insert_of_mem hl, h⟩
        · rcases hclosed j hj i hi with h | ⟨l, hl, h⟩
          · exact Or.inl h
          · exact Or.inr ⟨l, Finset.mem_insert_of_mem hl, h⟩
      · intro y hy eq i hi
        by_cases hi' : i = k
        · subst i
          calc
            (wires (pre ++ [g]) y).getD k false =
                g.op.eval (g.inputs.map fun t => (wires pre y).getD t false) := by
              simpa [k, hy] using wire_last pre g y
            _ = g.op.eval (g.inputs.map fun t => (wires pre anchor).getD t false) := by
              apply hlocal pre g tail hfull y hy
              intro t ht
              exact hstable y hy eq t (Finset.mem_union_right _ ht)
            _ = (wires (pre ++ [g]) anchor).getD k false := by
              simpa [k, ha] using (wire_last pre g anchor).symm
        · have hlt : i < k := hsmall i (Finset.mem_erase.mpr ⟨hi', hi⟩)
          rw [wire_before pre g y (by simpa [k, hy] using hlt),
            wire_before pre g anchor (by simpa [k, ha] using hlt)]
          exact hstable y hy eq i (Finset.mem_union_left _
            (Finset.mem_erase.mpr ⟨hi', hi⟩))
    · have hp : ∀ i ∈ P, i < n + pre.length := by
        intro i hi
        have h := hb i hi
        have hne : i ≠ k := fun e => hmark (e ▸ hi)
        simp at h
        dsimp [k] at hne
        omega
      obtain ⟨D, G, hD, hG, hcov, hclosed, hstable⟩ := ih (g :: tail) hpre P hp
      refine ⟨D, G, hD, ?_, hcov, hclosed, ?_⟩
      · intro j hj
        have := hG j hj
        simp at this ⊢
        omega
      · intro y hy eq i hi
        rw [wire_before pre g y (by simpa [hy] using hp i hi),
          wire_before pre g anchor (by simpa [ha] using hp i hi)]
        exact hstable y hy eq i hi

theorem extract (n : ℕ) (gs : List Gate) (anchor : List Bool) (ha : anchor.length = n)
    (select : ℕ → Finset ℕ)
    (prior : ∀ j < gs.length, ∀ i ∈ select j, i < n + j)
    (hlocal : LocalSelector n gs anchor select)
    (P : Finset ℕ) (bounded : ∀ i ∈ P, i < n + gs.length) :
    ∃ D G : Finset ℕ,
      (∀ i ∈ D, i < n) ∧ (∀ j ∈ G, j < gs.length) ∧
      (∀ i ∈ P, i ∈ D ∨ ∃ j ∈ G, i = n + j) ∧
      (∀ j ∈ G, ∀ i ∈ select j, i ∈ D ∨ ∃ k ∈ G, i = n + k) ∧
      (∀ y : List Bool, y.length = n →
        (∀ i ∈ D, y.getD i false = anchor.getD i false) →
        ∀ i ∈ P, (Circuit.wires ⟨gs, 0⟩ y).getD i false =
          (Circuit.wires ⟨gs, 0⟩ anchor).getD i false) := by
  obtain ⟨D, G, hD, hG, hcov, hclosed, hstable⟩ :=
    extractAux n gs anchor ha select prior hlocal gs [] (by simp) P bounded
  exact ⟨D, G, hD, hG, hcov, hclosed, hstable⟩

theorem hit_of_change (n : ℕ) (gs : List Gate) (anchor y : List Bool)
    (ha : anchor.length = n) (hy : y.length = n) (select : ℕ → Finset ℕ)
    (prior : ∀ j < gs.length, ∀ i ∈ select j, i < n + j)
    (hlocal : LocalSelector n gs anchor select)
    (P : Finset ℕ) (bounded : ∀ i ∈ P, i < n + gs.length)
    (p : ℕ) (hp : p ∈ P)
    (hchange : (Circuit.wires ⟨gs, 0⟩ y).getD p false ≠
      (Circuit.wires ⟨gs, 0⟩ anchor).getD p false) :
    ∃ D G : Finset ℕ,
      (∀ i ∈ D, i < n) ∧ (∀ j ∈ G, j < gs.length) ∧
      (∀ i ∈ P, i ∈ D ∨ ∃ j ∈ G, i = n + j) ∧
      (∀ j ∈ G, ∀ i ∈ select j, i ∈ D ∨ ∃ k ∈ G, i = n + k) ∧
      (∃ i ∈ D, y.getD i false ≠ anchor.getD i false) := by
  obtain ⟨D, G, hD, hG, hcov, hclosed, hstable⟩ :=
    extract n gs anchor ha select prior hlocal P bounded
  refine ⟨D, G, hD, hG, hcov, hclosed, ?_⟩
  by_contra hh
  push_neg at hh
  exact hchange (hstable y hy hh p hp)

theorem one_bit_required (n : ℕ) (gs : List Gate) (anchor y : List Bool)
    (hy : y.length = n) (D : Finset ℕ) (P : Finset ℕ) (p bit : ℕ)
    (hp : p ∈ P)
    (hstable : ∀ z : List Bool, z.length = n →
      (∀ i ∈ D, z.getD i false = anchor.getD i false) →
      ∀ i ∈ P, (Circuit.wires ⟨gs, 0⟩ z).getD i false =
        (Circuit.wires ⟨gs, 0⟩ anchor).getD i false)
    (hdiff : ∀ i ≠ bit, y.getD i false = anchor.getD i false)
    (htap : (Circuit.wires ⟨gs, 0⟩ y).getD p false ≠
      (Circuit.wires ⟨gs, 0⟩ anchor).getD p false) : bit ∈ D := by
  by_contra hb
  apply htap (hstable y hy (by
    intro i hi
    exact hdiff i (fun h => hb (h ▸ hi))) p hp)

theorem pair_required (n : ℕ) (gs : List Gate) (anchor y : List Bool)
    (hy : y.length = n) (D : Finset ℕ) (P : Finset ℕ) (p bit₁ bit₂ : ℕ)
    (hp : p ∈ P)
    (hstable : ∀ z : List Bool, z.length = n →
      (∀ i ∈ D, z.getD i false = anchor.getD i false) →
      ∀ i ∈ P, (Circuit.wires ⟨gs, 0⟩ z).getD i false =
        (Circuit.wires ⟨gs, 0⟩ anchor).getD i false)
    (hdiff : ∀ i, i ≠ bit₁ → i ≠ bit₂ →
      y.getD i false = anchor.getD i false)
    (htap : (Circuit.wires ⟨gs, 0⟩ y).getD p false ≠
      (Circuit.wires ⟨gs, 0⟩ anchor).getD p false) :
    bit₁ ∈ D ∨ bit₂ ∈ D := by
  by_contra hh
  have hh' : bit₁ ∉ D ∧ bit₂ ∉ D := by simpa using hh
  apply htap (hstable y hy (by
    intro i hi
    exact hdiff i (fun h => hh'.1 (h ▸ hi)) (fun h => hh'.2 (h ▸ hi))) p hp)

end Lower1552Semantic
namespace Lower1552Local
open PEqualNP.CircuitLowerBounds

noncomputable def pick (l : List ℕ) (a : ℕ → Bool) (b : Bool) : ℕ :=
  if h : ∃ i ∈ l, a i = b then Classical.choose h else 0

private theorem pick_spec (l : List ℕ) (a : ℕ → Bool) (b : Bool)
    (h : ∃ i ∈ l, a i = b) : pick l a b ∈ l ∧ a (pick l a b) = b := by
  simp only [pick, dif_pos h]
  exact Classical.choose_spec h

noncomputable def selected (g : Gate) (a : ℕ → Bool) : Finset ℕ :=
  match g.op with
  | .and => if h : ∃ i ∈ g.inputs, a i = false then {Classical.choose h}
             else g.inputs.toFinset
  | .or => if h : ∃ i ∈ g.inputs, a i = true then {Classical.choose h}
            else g.inputs.toFinset
  | .not => (g.inputs.take 1).toFinset
  | _ => g.inputs.toFinset

private theorem selected_sub_inputs (g : Gate) (a : ℕ → Bool) :
    ∀ i ∈ selected g a, i ∈ g.inputs := by
  intro i hi
  cases hop : g.op with
  | and =>
      simp only [selected, hop] at hi
      split at hi
      · simp only [Finset.mem_singleton] at hi
        exact hi ▸ (Classical.choose_spec ‹∃ i ∈ g.inputs, a i = false›).1
      · exact List.mem_toFinset.mp hi
  | or =>
      simp only [selected, hop] at hi
      split at hi
      · simp only [Finset.mem_singleton] at hi
        exact hi ▸ (Classical.choose_spec ‹∃ i ∈ g.inputs, a i = true›).1
      · exact List.mem_toFinset.mp hi
  | not => exact List.mem_of_mem_take (List.mem_toFinset.mp (by simpa [selected, hop] using hi))
  | mod m => exact List.mem_toFinset.mp (by simpa [selected, hop] using hi)
  | maj => exact List.mem_toFinset.mp (by simpa [selected, hop] using hi)

theorem selected_polarity (g : Gate) (a : ℕ → Bool)
    (hop : g.op = .and ∨ g.op = .or) (i : ℕ) (hi : i ∈ selected g a) :
    a i = g.op.eval (g.inputs.map a) := by
  rcases hop with hop | hop
  · rw [hop]
    simp only [selected, hop] at hi
    split at hi
    · have h := Classical.choose_spec ‹∃ i ∈ g.inputs, a i = false›
      have : i = Classical.choose ‹∃ i ∈ g.inputs, a i = false› := by simpa using hi
      subst i
      simp only [GateOp.eval, List.all_map, List.all_eq_true]
      have hfalse : (g.inputs.map a).all id = false := by
        by_contra hnot
        have ht : (g.inputs.map a).all id = true := by cases hb : (g.inputs.map a).all id <;> simp_all
        have htrue := List.all_eq_true.mp ht (a (Classical.choose ‹∃ i ∈ g.inputs, a i = false›))
          (List.mem_map.mpr ⟨_, h.1, rfl⟩)
        simp [h.2] at htrue
      simpa [h.2, GateOp.eval] using hfalse.symm
    · have he : ∀ t ∈ g.inputs, a t = true := by
        intro t ht
        cases hb : a t with
        | false => exact False.elim (‹¬ ∃ i ∈ g.inputs, a i = false› ⟨t, ht, hb⟩)
        | true => rfl
      have ht : (g.inputs.map a).all id = true := by
        apply List.all_eq_true.mpr
        intro t ht
        rcases List.mem_map.mp ht with ⟨j, hj, rfl⟩
        exact he j hj
      have hm := List.mem_toFinset.mp hi
      simp [GateOp.eval, he i hm, ht]
  · rw [hop]
    simp only [selected, hop] at hi
    split at hi
    · have h := Classical.choose_spec ‹∃ i ∈ g.inputs, a i = true›
      have : i = Classical.choose ‹∃ i ∈ g.inputs, a i = true› := by simpa using hi
      subst i
      have ht : (g.inputs.map a).any id = true := by
        apply List.any_eq_true.mpr
        exact ⟨a (Classical.choose ‹∃ i ∈ g.inputs, a i = true›),
          List.mem_map.mpr ⟨_, h.1, rfl⟩, h.2⟩
      simp [GateOp.eval, ht, h.2]
    · have he : ∀ t ∈ g.inputs, a t = false := by
        intro t ht
        cases hb : a t with
        | true => exact False.elim (‹¬ ∃ i ∈ g.inputs, a i = true› ⟨t, ht, hb⟩)
        | false => rfl
      have hf : (g.inputs.map a).any id = false := by
        by_contra hnot
        have ht : (g.inputs.map a).any id = true := by cases hb : (g.inputs.map a).any id <;> simp_all
        rcases List.any_eq_true.mp ht with ⟨t, ht, htt⟩
        rcases List.mem_map.mp ht with ⟨j, hj, rfl⟩
        simp [he j hj] at htt
      have hm := List.mem_toFinset.mp hi
      simp [GateOp.eval, he i hm, hf]

theorem selected_stable (g : Gate) (a b : ℕ → Bool)
    (hop : g.op = .and ∨ g.op = .or)
    (hagree : ∀ i ∈ selected g a, b i = a i) :
    g.op.eval (g.inputs.map b) = g.op.eval (g.inputs.map a) := by
  rcases hop with hop | hop
  · rw [hop]
    by_cases h : ∃ i ∈ g.inputs, a i = false
    · let i := Classical.choose h
      have hi : i ∈ g.inputs ∧ a i = false := Classical.choose_spec h
      have hsel : i ∈ selected g a := by
        simp only [selected, hop, dite_eq_left h, Finset.mem_singleton]
        rfl
      have hb : b i = false := (hagree i hsel).trans hi.2
      have hfalse (f : ℕ → Bool) (hfi : f i = false) :
          (g.inputs.map f).all id = false := by
        cases hv : (g.inputs.map f).all id with
        | false => rfl
        | true =>
          have ht := List.all_eq_true.mp hv (f i) (List.mem_map.mpr ⟨i, hi.1, rfl⟩)
          simp [hfi] at ht
      simp [GateOp.eval, hfalse a hi.2, hfalse b hb]
    · have heq : g.inputs.map b = g.inputs.map a := by
        apply List.map_congr_left
        intro i hi
        exact hagree i (by simpa [selected, hop, h] using (List.mem_toFinset.mpr hi))
      simp [GateOp.eval, heq]
  · rw [hop]
    by_cases h : ∃ i ∈ g.inputs, a i = true
    · let i := Classical.choose h
      have hi : i ∈ g.inputs ∧ a i = true := Classical.choose_spec h
      have hsel : i ∈ selected g a := by
        simp only [selected, hop, dite_eq_left h, Finset.mem_singleton]
        rfl
      have hb : b i = true := (hagree i hsel).trans hi.2
      have htrue (f : ℕ → Bool) (hfi : f i = true) :
          (g.inputs.map f).any id = true := by
        apply List.any_eq_true.mpr
        exact ⟨f i, List.mem_map.mpr ⟨i, hi.1, rfl⟩, hfi⟩
      simp [GateOp.eval, htrue a hi.2, htrue b hb]
    · have heq : g.inputs.map b = g.inputs.map a := by
        apply List.map_congr_left
        intro i hi
        exact hagree i (by simpa [selected, hop, h] using (List.mem_toFinset.mpr hi))
      simp [GateOp.eval, heq]

theorem not_stable (g : Gate) (a b : ℕ → Bool) (hop : g.op = .not)
    (hagree : ∀ i ∈ (g.inputs.take 1).toFinset, b i = a i) :
    g.op.eval (g.inputs.map b) = g.op.eval (g.inputs.map a) := by
  cases hin : g.inputs with
  | nil => simp [hop, GateOp.eval, hin]
  | cons i tail =>
      have hi : i ∈ (g.inputs.take 1).toFinset := by simp [hin]
      simpa [hop, GateOp.eval, hin] using congrArg Bool.not (hagree i hi)

noncomputable def selectedConst (g : Gate) (a : ℕ → Bool) (isConst : Prop) : Finset ℕ := by
  classical
  exact match g.op with
    | .not => if isConst then ∅ else (g.inputs.take 1).toFinset
    | _ => selected g a

theorem selectedConst_sub_inputs (g : Gate) (a : ℕ → Bool) (isConst : Prop) :
    ∀ i ∈ selectedConst g a isConst, i ∈ g.inputs := by
  classical
  intro i hi
  cases hop : g.op with
  | not =>
      simp only [selectedConst, hop] at hi
      split at hi
      · simp at hi
      · exact List.mem_of_mem_take (List.mem_toFinset.mp hi)
  | and => exact selected_sub_inputs g a i (by simpa [selectedConst, hop] using hi)
  | or => exact selected_sub_inputs g a i (by simpa [selectedConst, hop] using hi)
  | mod m => exact selected_sub_inputs g a i (by simpa [selectedConst, hop] using hi)
  | maj => exact selected_sub_inputs g a i (by simpa [selectedConst, hop] using hi)

theorem selectedConst_stable (g : Gate) (a b : ℕ → Bool) (isConst : Prop)
    (hop : g.op = .and ∨ g.op = .or ∨ g.op = .not)
    (hconst : isConst → g.op.eval (g.inputs.map b) = g.op.eval (g.inputs.map a))
    (hagree : ∀ i ∈ selectedConst g a isConst, b i = a i) :
    g.op.eval (g.inputs.map b) = g.op.eval (g.inputs.map a) := by
  classical
  rcases hop with hop | hop | hop
  · exact selected_stable g a b (Or.inl hop)
      (by intro i hi; exact hagree i (by simpa [selectedConst, hop] using hi))
  · exact selected_stable g a b (Or.inr hop)
      (by intro i hi; exact hagree i (by simpa [selectedConst, hop] using hi))
  · by_cases h : isConst
    · exact hconst h
    · apply not_stable g a b hop
      intro i hi
      exact hagree i (by simpa [selectedConst, hop, h] using hi)

theorem selectedConst_polarity (g : Gate) (a : ℕ → Bool) (isConst : Prop)
    (hop : g.op = .and ∨ g.op = .or) (i : ℕ) (hi : i ∈ selectedConst g a isConst) :
    a i = g.op.eval (g.inputs.map a) := by
  classical
  exact selected_polarity g a hop i (by
    rcases hop with h | h <;> simpa [selectedConst, h] using hi)

end Lower1552Local

namespace Lower1552Bridge
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity.NestedCover

private theorem eqWires (gs : List Gate) (x : List Bool) :
    Lower1552Semantic.wires gs x = Circuit.wires ⟨gs, 0⟩ x := by
  rfl

private theorem wires_append_before (pre tail : List Gate) (x : List Bool) (i : ℕ)
    (hi : i < x.length + pre.length) :
    (Lower1552Semantic.wires (pre ++ tail) x).getD i false =
      (Lower1552Semantic.wires pre x).getD i false := by
  induction tail using List.reverseRecOn with
  | nil => simp
  | append_singleton tail g ih =>
      rw [show pre ++ (tail ++ [g]) = (pre ++ tail) ++ [g] by simp [List.append_assoc]]
      rw [Lower1552Semantic.wire_before (pre ++ tail) g x (by simp; omega)]
      exact ih

def ConstantAt (n : ℕ) (C : Circuit) (anchor : List Bool) (j : ℕ) : Prop :=
  ∀ y : List Bool, y.length = n →
    (gateAt C j).op.eval ((gateAt C j).inputs.map fun i =>
      (Circuit.wires ⟨C.gates.take j, 0⟩ y).getD i false) =
    (gateAt C j).op.eval ((gateAt C j).inputs.map fun i =>
      (Circuit.wires ⟨C.gates.take j, 0⟩ anchor).getD i false)

noncomputable def selector (n : ℕ) (C : Circuit) (anchor : List Bool) (j : ℕ) : Finset ℕ :=
  Lower1552Local.selectedConst (gateAt C j)
    (fun i => (Circuit.wires ⟨C.gates.take j, 0⟩ anchor).getD i false)
    (ConstantAt n C anchor j)

theorem selector_prior (n : ℕ) (C : Circuit) (anchor : List Bool)
    (hRB : ReadsBack n C) :
    ∀ j < C.gates.length, ∀ i ∈ selector n C anchor j, i < n + j := by
  intro j hj i hi
  exact hRB j hj i (Lower1552Local.selectedConst_sub_inputs _ _ _ i hi)

theorem selector_local (n : ℕ) (C : Circuit) (anchor : List Bool)
    (hFan : PEqualNP.MetaComplexity.FanInTwo C) :
    Lower1552Semantic.LocalSelector n C.gates anchor (selector n C anchor) := by
  intro pre g post hfull y hy heq
  have hgate : gateAt C pre.length = g := by
    simp [gateAt, hfull, List.getD_eq_getElem?_getD]
  have hpre : C.gates.take pre.length = pre := by simp [hfull]
  have hs : selector n C anchor pre.length =
      Lower1552Local.selectedConst g
        (fun i => (Lower1552Semantic.wires pre anchor).getD i false)
        (ConstantAt n C anchor pre.length) := by
    simp only [selector, hgate, hpre]
    rfl
  apply Lower1552Local.selectedConst_stable g
    (fun i => (Lower1552Semantic.wires pre anchor).getD i false)
    (fun i => (Lower1552Semantic.wires pre y).getD i false)
    (ConstantAt n C anchor pre.length)
  · have hmem : g ∈ C.gates := by rw [hfull]; simp
    have hop := (hFan g hmem).1
    simpa [Set.mem_insert_iff, Set.mem_singleton_iff] using hop
  · intro h
    simpa only [ConstantAt, hgate, hpre, ← eqWires] using h y hy
  · intro i hi
    exact heq i (by simpa only [hs] using hi)

end Lower1552Bridge

namespace Lower1552DomainBridge
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity.NestedCover

def DomainConstantAt (n : ℕ) (C : Circuit) (anchor : List Bool)
    (dom : List Bool → Prop) (j : ℕ) : Prop :=
  ∀ y : List Bool, y.length = n → dom y →
    (gateAt C j).op.eval ((gateAt C j).inputs.map fun i =>
      (Circuit.wires ⟨C.gates.take j, 0⟩ y).getD i false) =
    (gateAt C j).op.eval ((gateAt C j).inputs.map fun i =>
      (Circuit.wires ⟨C.gates.take j, 0⟩ anchor).getD i false)

noncomputable def selector (n : ℕ) (C : Circuit) (anchor : List Bool)
    (dom : List Bool → Prop) (j : ℕ) : Finset ℕ :=
  Lower1552Local.selectedConst (gateAt C j)
    (fun i => (Circuit.wires ⟨C.gates.take j, 0⟩ anchor).getD i false)
    (DomainConstantAt n C anchor dom j)

def DomainLocalSelector (n : ℕ) (full : List Gate) (anchor : List Bool)
    (dom : List Bool → Prop) (select : ℕ → Finset ℕ) : Prop :=
  ∀ (pre : List Gate) (g : Gate) (post : List Gate),
    full = pre ++ [g] ++ post → ∀ y : List Bool, y.length = n → dom y →
      (∀ i ∈ select pre.length,
        (Lower1552Semantic.wires pre y).getD i false =
          (Lower1552Semantic.wires pre anchor).getD i false) →
      g.op.eval (g.inputs.map fun i => (Lower1552Semantic.wires pre y).getD i false) =
        g.op.eval (g.inputs.map fun i => (Lower1552Semantic.wires pre anchor).getD i false)

theorem selector_prior (n : ℕ) (C : Circuit) (anchor : List Bool)
    (dom : List Bool → Prop) (hRB : ReadsBack n C) :
    ∀ j < C.gates.length, ∀ i ∈ selector n C anchor dom j, i < n + j := by
  intro j hj i hi
  exact hRB j hj i (Lower1552Local.selectedConst_sub_inputs _ _ _ i hi)

theorem selector_local (n : ℕ) (C : Circuit) (anchor : List Bool)
    (dom : List Bool → Prop) (hFan : PEqualNP.MetaComplexity.FanInTwo C) :
    DomainLocalSelector n C.gates anchor dom (selector n C anchor dom) := by
  intro pre g post hfull y hy hdom heq
  have hgate : gateAt C pre.length = g := by
    simp [gateAt, hfull, List.getD_eq_getElem?_getD]
  have hpre : C.gates.take pre.length = pre := by simp [hfull]
  have hs : selector n C anchor dom pre.length =
      Lower1552Local.selectedConst g
        (fun i => (Lower1552Semantic.wires pre anchor).getD i false)
        (DomainConstantAt n C anchor dom pre.length) := by
    simp only [selector, hgate, hpre]
    rfl
  apply Lower1552Local.selectedConst_stable g
    (fun i => (Lower1552Semantic.wires pre anchor).getD i false)
    (fun i => (Lower1552Semantic.wires pre y).getD i false)
    (DomainConstantAt n C anchor dom pre.length)
  · have hmem : g ∈ C.gates := by rw [hfull]; simp
    have hop := (hFan g hmem).1
    simpa [Set.mem_insert_iff, Set.mem_singleton_iff] using hop
  · intro h
    simpa only [DomainConstantAt, hgate, hpre, ← Lower1552Bridge.eqWires] using h y hy hdom
  · intro i hi
    exact heq i (by simpa only [hs] using hi)

theorem one_bit_required (n : ℕ) (gs : List Gate) (anchor y : List Bool)
    (hy : y.length = n) (dom : List Bool → Prop) (hdom : dom y)
    (D P : Finset ℕ) (p bit : ℕ) (hp : p ∈ P)
    (hstable : ∀ z : List Bool, z.length = n → dom z →
      (∀ i ∈ D, z.getD i false = anchor.getD i false) →
      ∀ i ∈ P, (Circuit.wires ⟨gs, 0⟩ z).getD i false =
        (Circuit.wires ⟨gs, 0⟩ anchor).getD i false)
    (hdiff : ∀ i ≠ bit, y.getD i false = anchor.getD i false)
    (htap : (Circuit.wires ⟨gs, 0⟩ y).getD p false ≠
      (Circuit.wires ⟨gs, 0⟩ anchor).getD p false) : bit ∈ D := by
  by_contra hb
  exact htap (hstable y hy hdom (by
    intro i hi
    exact hdiff i (fun h => hb (h ▸ hi))) p hp)

theorem pair_required (n : ℕ) (gs : List Gate) (anchor y : List Bool)
    (hy : y.length = n) (dom : List Bool → Prop) (hdom : dom y)
    (D P : Finset ℕ) (p bit₁ bit₂ : ℕ) (hp : p ∈ P)
    (hstable : ∀ z : List Bool, z.length = n → dom z →
      (∀ i ∈ D, z.getD i false = anchor.getD i false) →
      ∀ i ∈ P, (Circuit.wires ⟨gs, 0⟩ z).getD i false =
        (Circuit.wires ⟨gs, 0⟩ anchor).getD i false)
    (hdiff : ∀ i, i ≠ bit₁ → i ≠ bit₂ →
      y.getD i false = anchor.getD i false)
    (htap : (Circuit.wires ⟨gs, 0⟩ y).getD p false ≠
      (Circuit.wires ⟨gs, 0⟩ anchor).getD p false) :
    bit₁ ∈ D ∨ bit₂ ∈ D := by
  by_contra hh
  have hh' : bit₁ ∉ D ∧ bit₂ ∉ D := by simpa using hh
  exact htap (hstable y hy hdom (by
    intro i hi
    exact hdiff i (fun h => hh'.1 (h ▸ hi)) (fun h => hh'.2 (h ▸ hi))) p hp)

end Lower1552DomainBridge

namespace Lower1552Rows
private def row {m : ℕ} (x y : Fin m → Bool) : List Bool :=
  List.ofFn x ++ List.ofFn y ++ [false, true]
private theorem row_len {m : ℕ} (x y : Fin m → Bool) : (row x y).length = 2*m+2 := by
  simp only [row, List.length_append, List.length_ofFn, List.length_cons, List.length_nil]
  omega
private theorem row_get_x {m : ℕ} (x y : Fin m → Bool) (i : Fin m) :
    (row x y).getD i.val false = x i := by
  change ((List.ofFn x ++ List.ofFn y) ++ [false, true]).getD i.val false = x i
  rw [List.getD_eq_getElem?_getD,
    List.getElem?_append_left (show i.val < (List.ofFn x ++ List.ofFn y).length by
      simp only [List.length_append, List.length_ofFn]; omega),
    List.getElem?_append_left (show i.val < (List.ofFn x).length by
      simpa only [List.length_ofFn] using i.isLt)]
  simp only [List.getElem?_ofFn, dite_eq_left i.isLt, Option.getD_some]
private theorem row_get_y {m : ℕ} (x y : Fin m → Bool) (i : Fin m) :
    (row x y).getD (m + i.val) false = y i := by
  change ((List.ofFn x ++ List.ofFn y) ++ [false, true]).getD (m + i.val) false = y i
  rw [List.getD_eq_getElem?_getD,
    List.getElem?_append_left (show m + i.val < (List.ofFn x ++ List.ofFn y).length by
      simp only [List.length_append, List.length_ofFn]; omega),
    List.getElem?_append_right (show (List.ofFn x).length ≤ m + i.val by
      simp only [List.length_ofFn]; omega), List.length_ofFn,
    Nat.add_sub_cancel_left]
  simp only [List.getElem?_ofFn, dite_eq_left i.isLt, Option.getD_some]

private theorem row_change_x {m : ℕ} (x x' y : Fin m → Bool) (i : Fin m)
    (heq : ∀ j : Fin m, j ≠ i → x' j = x j) :
    ∀ j : ℕ, j ≠ i.val → (row x' y).getD j false = (row x y).getD j false := by
  intro j hj
  by_cases hjm : j < m
  · let jj : Fin m := ⟨j, hjm⟩
    change (row x' y).getD jj.val false = (row x y).getD jj.val false
    rw [row_get_x, row_get_x]
    exact heq jj (fun h => hj (congrArg Fin.val h))
  · calc
      (row x' y).getD j false = (List.ofFn y ++ [false, true]).getD (j-m) false := by
        rw [show row x' y = List.ofFn x' ++ (List.ofFn y ++ [false, true]) by
          simp [row, List.append_assoc],
          List.getD_append_right _ _ _ _ (by simp only [List.length_ofFn]; omega)]
        simp only [List.length_ofFn]
      _ = (row x y).getD j false := by
        symm
        rw [show row x y = List.ofFn x ++ (List.ofFn y ++ [false, true]) by
          simp [row, List.append_assoc],
          List.getD_append_right _ _ _ _ (by simp only [List.length_ofFn]; omega)]
        simp only [List.length_ofFn]

private theorem row_change_y {m : ℕ} (x y y' : Fin m → Bool) (i : Fin m)
    (heq : ∀ j : Fin m, j ≠ i → y' j = y j) :
    ∀ j : ℕ, j ≠ m + i.val → (row x y').getD j false = (row x y).getD j false := by
  intro j hj
  by_cases hleft : j < m
  · let jj : Fin m := ⟨j, hleft⟩
    change (row x y').getD jj.val false = (row x y).getD jj.val false
    rw [row_get_x, row_get_x]
  · by_cases hmiddle : j < 2*m
    · let jj : Fin m := ⟨j-m, by omega⟩
      have hjj : j = m + jj.val := by dsimp [jj]; omega
      rw [hjj, row_get_y, row_get_y]
      exact heq jj (fun h => hj (by simpa [hjj] using congrArg (fun k : Fin m => m + k.val) h))
    · calc
        (row x y').getD j false = ([false, true] : List Bool).getD (j-2*m) false := by
          rw [row, List.getD_append_right _ _ _ _ (by
            simp only [List.length_append, List.length_ofFn]; omega)]
          simp only [List.length_append, List.length_ofFn]
          congr 1
          omega
        _ = (row x y).getD j false := by
          symm
          rw [row, List.getD_append_right _ _ _ _ (by
            simp only [List.length_append, List.length_ofFn]; omega)]
          simp only [List.length_append, List.length_ofFn]
          congr 1
          omega

private theorem row_change_xy {m : ℕ} (x x' y y' : Fin m → Bool) (i : Fin m)
    (hx : ∀ j : Fin m, j ≠ i → x' j = x j)
    (hy : ∀ j : Fin m, j ≠ i → y' j = y j) :
    ∀ j : ℕ, j ≠ i.val → j ≠ m+i.val →
      (row x' y').getD j false = (row x y).getD j false := by
  intro j hjx hjy
  exact (row_change_x x x' y' i hx j hjx).trans
    (row_change_y x y y' i hy j hjy)

private def ones (m : ℕ) : Fin m → Bool := fun _ => true
private def zeros (m : ℕ) : Fin m → Bool := fun _ => false
private def exceptBit {m : ℕ} (i : Fin m) : Fin m → Bool := fun j => decide (j ≠ i)
private def onlyBit {m : ℕ} (i : Fin m) : Fin m → Bool := fun j => decide (j = i)

theorem and_flip_x {m : ℕ} (i : Fin m) :
    (row (exceptBit i) (ones m)).length = 2*m+2 ∧
    (∀ j ≠ i.val, (row (exceptBit i) (ones m)).getD j false =
      (row (ones m) (ones m)).getD j false) ∧
    decide (∀ j : Fin m, ones m j = true ∧ ones m j = true) = true ∧
    decide (∀ j : Fin m, exceptBit i j = true ∧ ones m j = true) = false := by
  refine ⟨row_len _ _, row_change_x _ _ _ i (by
    intro j hj; simp [exceptBit, ones, hj]) , by simp [ones], ?_⟩
  simp [exceptBit, ones]

theorem and_flip_y {m : ℕ} (i : Fin m) :
    (row (ones m) (exceptBit i)).length = 2*m+2 ∧
    (∀ j ≠ m+i.val, (row (ones m) (exceptBit i)).getD j false =
      (row (ones m) (ones m)).getD j false) ∧
    decide (∀ j : Fin m, ones m j = true ∧ exceptBit i j = true) = false := by
  refine ⟨row_len _ _, row_change_y _ _ _ i (by
    intro j hj; simp [exceptBit, ones, hj]), ?_⟩
  simp [exceptBit, ones]

theorem or_flip_pair {m : ℕ} (i : Fin m) :
    (row (onlyBit i) (onlyBit i)).length = 2*m+2 ∧
    (∀ j, j ≠ i.val → j ≠ m+i.val →
      (row (onlyBit i) (onlyBit i)).getD j false =
        (row (zeros m) (zeros m)).getD j false) ∧
    decide (∃ j : Fin m, zeros m j = true ∧ zeros m j = true) = false ∧
    decide (∃ j : Fin m, onlyBit i j = true ∧ onlyBit i j = true) = true := by
  refine ⟨row_len _ _, row_change_xy _ _ _ _ i (by
    intro j hj; simp [onlyBit, zeros, hj]) (by
    intro j hj; simp [onlyBit, zeros, hj]), by simp [zeros], ?_⟩
  simp [onlyBit]

end Lower1552Rows

namespace Lower1552Raw
open PEqualNP.CircuitLowerBounds
open Lower1552Rows Lower1552DomainBridge

theorem all_and_inputs (m : ℕ) (C : Circuit) (p : ℕ)
    (dom : List Bool → Prop)
    (hdom : ∀ x y : Fin m → Bool, dom (row x y))
    (hAnd : ∀ x y : Fin m → Bool,
      (C.wires (row x y)).getD p false =
      decide (∀ i, x i = true ∧ y i = true))
    (D P : Finset ℕ) (hp : p ∈ P)
    (hstable : ∀ z : List Bool, z.length = 2*m+2 → dom z →
      (∀ i ∈ D, z.getD i false = (row (ones m) (ones m)).getD i false) →
      ∀ i ∈ P, (C.wires z).getD i false =
        (C.wires (row (ones m) (ones m))).getD i false) :
    ∀ i : Fin m, i.val ∈ D ∧ m+i.val ∈ D := by
  intro i
  obtain ⟨hxlen, hxdiff, hxone, hxzero⟩ := and_flip_x i
  obtain ⟨hylen, hydiff, hyzero⟩ := and_flip_y i
  constructor
  · apply Lower1552DomainBridge.one_bit_required (2*m+2) C.gates
      (row (ones m) (ones m)) (row (exceptBit i) (ones m)) hxlen dom
      (hdom _ _) D P p i.val hp hstable hxdiff
    change (C.wires (row (exceptBit i) (ones m))).getD p false ≠
      (C.wires (row (ones m) (ones m))).getD p false
    rw [hAnd, hAnd, hxone, hxzero]
    decide
  · apply Lower1552DomainBridge.one_bit_required (2*m+2) C.gates
      (row (ones m) (ones m)) (row (ones m) (exceptBit i)) hylen dom
      (hdom _ _) D P p (m+i.val) hp hstable hydiff
    change (C.wires (row (ones m) (exceptBit i))).getD p false ≠
      (C.wires (row (ones m) (ones m))).getD p false
    rw [hAnd, hAnd, hxone, hyzero]
    decide

theorem each_or_pair (m : ℕ) (C : Circuit) (q : ℕ)
    (dom : List Bool → Prop)
    (hdom : ∀ x y : Fin m → Bool, dom (row x y))
    (hOr : ∀ x y : Fin m → Bool,
      (C.wires (row x y)).getD q false =
      decide (∃ i, x i = true ∧ y i = true))
    (D P : Finset ℕ) (hq : q ∈ P)
    (hstable : ∀ z : List Bool, z.length = 2*m+2 → dom z →
      (∀ i ∈ D, z.getD i false = (row (zeros m) (zeros m)).getD i false) →
      ∀ i ∈ P, (C.wires z).getD i false =
        (C.wires (row (zeros m) (zeros m))).getD i false) :
    ∀ i : Fin m, i.val ∈ D ∨ m+i.val ∈ D := by
  intro i
  obtain ⟨hlen, hdiff, hzero, hone⟩ := or_flip_pair i
  apply Lower1552DomainBridge.pair_required (2*m+2) C.gates
    (row (zeros m) (zeros m)) (row (onlyBit i) (onlyBit i)) hlen dom
    (hdom _ _) D P q i.val (m+i.val) hq hstable hdiff
  change (C.wires (row (onlyBit i) (onlyBit i))).getD q false ≠
    (C.wires (row (zeros m) (zeros m))).getD q false
  rw [hOr, hOr, hone, hzero]
  decide

end Lower1552Raw

namespace Lower1552DomainCounted

open PEqualNP.CircuitLowerBounds

private def step (w : List Bool) (g : Gate) : List Bool :=
  w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)]

private def wires (gs : List Gate) (x : List Bool) : List Bool := gs.foldl step x

private theorem wires_snoc (gs : List Gate) (g : Gate) (x : List Bool) :
    wires (gs ++ [g]) x = step (wires gs x) g := by
  simp [wires]

private theorem wires_length (gs : List Gate) (x : List Bool) :
    (wires gs x).length = x.length + gs.length := by
  induction gs using List.reverseRecOn with
  | nil => simp [wires]
  | append_singleton gs g ih => rw [wires_snoc, step]; simp [ih, Nat.add_assoc]

private theorem wire_before (gs : List Gate) (g : Gate) (x : List Bool) {i : ℕ}
    (h : i < x.length + gs.length) :
    (wires (gs ++ [g]) x).getD i false = (wires gs x).getD i false := by
  rw [wires_snoc, step]
  have h' : i < (wires gs x).length := by simpa [wires_length] using h
  simp [List.getD_eq_getElem?_getD, List.getElem?_append_left h']

private theorem wire_last (gs : List Gate) (g : Gate) (x : List Bool) :
    (wires (gs ++ [g]) x).getD (x.length + gs.length) false =
      g.op.eval (g.inputs.map fun i => (wires gs x).getD i false) := by
  rw [wires_snoc, step, ← wires_length]
  simp [List.getD_eq_getElem?_getD]

def LocalSelector (n : ℕ) (full : List Gate) (anchor : List Bool)
    (dom : List Bool → Prop) (select : ℕ → Finset ℕ) : Prop :=
  ∀ (pre : List Gate) (g : Gate) (post : List Gate),
    full = pre ++ [g] ++ post → ∀ y : List Bool, y.length = n → dom y →
      (∀ i ∈ select pre.length,
        (wires pre y).getD i false = (wires pre anchor).getD i false) →
      g.op.eval (g.inputs.map fun i => (wires pre y).getD i false) =
        g.op.eval (g.inputs.map fun i => (wires pre anchor).getD i false)

theorem extractAux (n : ℕ) (full : List Gate) (anchor : List Bool) (ha : anchor.length = n)
    (dom : List Bool → Prop) (select : ℕ → Finset ℕ)
    (prior : ∀ j < full.length, ∀ i ∈ select j, i < n + j)
    (hlocal : LocalSelector n full anchor dom select)
    (good : ℕ → Prop) (paid : Gate → Bool)
    (hpay : ∀ (pre : List Gate) (g : Gate) (tail : List Gate),
      full = (pre ++ [g]) ++ tail → good (n + pre.length) →
      (∀ i ∈ select pre.length, good i) ∧
      (select pre.length).card ≤ 1 + (if paid g then 1 else 0)) :
    ∀ (pre tail : List Gate), full = pre ++ tail →
      ∀ (P : Finset ℕ), (∀ i ∈ P, i < n + pre.length) → (∀ i ∈ P, good i) →
      ∃ D : Finset ℕ,
        (∀ i ∈ D, i < n) ∧ D.card ≤ P.card + (pre.filter paid).length ∧
        (∀ y : List Bool, y.length = n → dom y →
          (∀ i ∈ D, y.getD i false = anchor.getD i false) →
          ∀ i ∈ P, (wires pre y).getD i false = (wires pre anchor).getD i false) := by
  intro pre
  induction pre using List.reverseRecOn with
  | nil =>
    intro tail _ P hb hg
    exact ⟨P, hb, by simp, fun y _ _ he i hi => he i hi⟩
  | append_singleton pre g ih =>
    intro tail hfull P hb hg
    let k := n + pre.length
    have hpre : full = pre ++ (g :: tail) := by simpa [List.append_assoc] using hfull
    have hkfull : pre.length < full.length := by rw [hfull]; simp
    have hsmall : ∀ i ∈ P.erase k, i < k := by
      intro i hi
      have h := hb i (Finset.mem_of_mem_erase hi)
      have hn := Finset.ne_of_mem_erase hi
      dsimp [k] at *
      simp at h
      omega
    by_cases hmark : k ∈ P
    · let Q := P.erase k ∪ select pre.length
      obtain ⟨hgood, hstep⟩ := hpay pre g tail hfull (hg k hmark)
      have hq : ∀ i ∈ Q, i < n + pre.length := by
        intro i hi
        rcases Finset.mem_union.mp hi with hi | hi
        · exact hsmall i hi
        · exact prior _ hkfull i hi
      have hqGood : ∀ i ∈ Q, good i := by
        intro i hi
        rcases Finset.mem_union.mp hi with hi | hi
        · exact hg i (Finset.mem_of_mem_erase hi)
        · exact hgood i hi
      obtain ⟨D, hD, hCount, hstable⟩ := ih (g :: tail) hpre Q hq hqGood
      let bump : Nat := if paid g then 1 else 0
      have hqCard : Q.card ≤ P.card + bump := by
        have hp : 0 < P.card := Finset.card_pos.mpr ⟨k, hmark⟩
        have hu := Finset.card_union_le (P.erase k) (select pre.length)
        rw [Finset.card_erase_of_mem hmark] at hu
        change (select pre.length).card ≤ 1 + bump at hstep
        dsimp [Q]
        omega
      have hsCount : ((pre ++ [g]).filter paid).length = (pre.filter paid).length + bump := by
        cases hpg : paid g <;> simp [List.filter_append, bump, hpg]
      refine ⟨D, hD, by rw [hsCount]; omega, ?_⟩
      intro y hy hdom eq i hi
      by_cases hi' : i = k
      · subst i
        calc
          (wires (pre ++ [g]) y).getD k false =
              g.op.eval (g.inputs.map fun t => (wires pre y).getD t false) := by
            simpa [k, hy] using wire_last pre g y
          _ = g.op.eval (g.inputs.map fun t => (wires pre anchor).getD t false) := by
            apply hlocal pre g tail hfull y hy hdom
            intro t ht
            exact hstable y hy hdom eq t (Finset.mem_union_right _ ht)
          _ = (wires (pre ++ [g]) anchor).getD k false := by
            simpa [k, ha] using (wire_last pre g anchor).symm
      · have hlt : i < k := hsmall i (Finset.mem_erase.mpr ⟨hi', hi⟩)
        rw [wire_before pre g y (by simpa [k, hy] using hlt),
          wire_before pre g anchor (by simpa [k, ha] using hlt)]
        exact hstable y hy hdom eq i (Finset.mem_union_left _ (Finset.mem_erase.mpr ⟨hi', hi⟩))
    · have hp : ∀ i ∈ P, i < n + pre.length := by
        intro i hi
        have h := hb i hi
        have hn : i ≠ k := fun e => hmark (e ▸ hi)
        simp at h
        dsimp [k] at hn
        omega
      obtain ⟨D, hD, hCount, hstable⟩ := ih (g :: tail) hpre P hp hg
      refine ⟨D, hD, ?_, ?_⟩
      · simp only [List.filter_append, List.length_append]
        omega
      · intro y hy hdom eq i hi
        rw [wire_before pre g y (by simpa [hy] using hp i hi),
          wire_before pre g anchor (by simpa [ha] using hp i hi)]
        exact hstable y hy hdom eq i hi

theorem extract (n : ℕ) (gs : List Gate) (anchor : List Bool) (ha : anchor.length = n)
    (dom : List Bool → Prop) (select : ℕ → Finset ℕ)
    (prior : ∀ j < gs.length, ∀ i ∈ select j, i < n + j)
    (hlocal : LocalSelector n gs anchor dom select)
    (good : ℕ → Prop) (paid : Gate → Bool)
    (hpay : ∀ (pre : List Gate) (g : Gate) (tail : List Gate),
      gs = (pre ++ [g]) ++ tail → good (n + pre.length) →
      (∀ i ∈ select pre.length, good i) ∧
      (select pre.length).card ≤ 1 + (if paid g then 1 else 0))
    (o : ℕ) (ho : o < n + gs.length) (hgo : good o) :
    ∃ D : Finset ℕ,
      (∀ i ∈ D, i < n) ∧ D.card ≤ 1 + (gs.filter paid).length ∧
      (∀ y : List Bool, y.length = n → dom y →
        (∀ i ∈ D, y.getD i false = anchor.getD i false) →
        (Circuit.wires ⟨gs, 0⟩ y).getD o false =
          (Circuit.wires ⟨gs, 0⟩ anchor).getD o false) := by
  obtain ⟨D, hD, hcount, hstable⟩ :=
    extractAux n gs anchor ha dom select prior hlocal good paid hpay gs [] (by simp) {o}
      (by simpa using ho) (by simpa using hgo)
  exact ⟨D, hD, by simpa using hcount, fun y hy hdom h => hstable y hy hdom h o (by simp)⟩

end Lower1552DomainCounted

namespace Support1552Card

theorem all_bound (m : Nat) (D : Finset Nat)
    (h : ∀ i : Fin m, i.val ∈ D ∧ m+i.val ∈ D) : 2*m ≤ D.card := by
  have hsub : Finset.range (2*m) ⊆ D := by
    intro k hk
    have hk2 := Finset.mem_range.mp hk
    by_cases hkm : k < m
    · exact (h ⟨k,hkm⟩).1
    · have hj : k-m < m := by omega
      have he : m+(k-m)=k := by omega
      simpa only [he] using (h ⟨k-m,hj⟩).2
  simpa using Finset.card_le_card hsub

theorem pairs_bound (m : Nat) (D : Finset Nat)
    (h : ∀ i : Fin m, i.val ∈ D ∨ m+i.val ∈ D) : m ≤ D.card := by
  let pick (i : Fin m) : Nat := if i.val ∈ D then i.val else m+i.val
  have hinj : Function.Injective pick := by
    intro i j he
    apply Fin.ext
    unfold pick at he
    have hi := i.isLt
    have hj := j.isLt
    split at he <;> split at he <;> omega
  have hsub : Finset.univ.image pick ⊆ D := by
    intro k hk
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hk
    unfold pick
    split
    · assumption
    · exact (h i).resolve_left (by assumption)
  have hc := Finset.card_le_card hsub
  rw [Finset.card_image_of_injective _ hinj] at hc
  simpa using hc

end Support1552Card

namespace Accounting1552
open PEqualNP.CircuitLowerBounds


def binAnd (g : Gate) : Bool := match g.op with
  | .and => g.inputs.length == 2
  | _ => false

def binOr (g : Gate) : Bool := match g.op with
  | .or => g.inputs.length == 2
  | _ => false

def isNot (g : Gate) : Bool := @decide (g.op = GateOp.not) (lineDegreeGateOpDecEq g.op GateOp.not)

theorem disjoint_counts (gs : List Gate) :
    (gs.filter binAnd).length + (gs.filter binOr).length +
      (gs.filter isNot).length ≤ gs.length := by
  induction gs with
  | nil => simp
  | cons g gs ih =>
      cases hopen : g.op <;> cases hlen : (g.inputs.length == 2) <;>
        simp [List.filter_cons, binAnd, binOr, isNot, hopen, hlen] <;> omega

theorem size_from_counts (m : Nat) (hm : 2 ≤ m) (C : Circuit)
    (ha : 2*m-1 ≤ (C.gates.filter binAnd).length)
    (ho : m-1 ≤ (C.gates.filter binOr).length) :
    3*m-2 + PEqualNP.NotBracket.notCount C ≤ C.size := by
  have h := disjoint_counts C.gates
  have hnot : (C.gates.filter isNot).length = PEqualNP.NotBracket.notCount C := rfl
  rw [hnot] at h
  change 3*m-2 + PEqualNP.NotBracket.notCount C ≤ C.gates.length
  omega

end Accounting1552

namespace Combine1552
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity.NestedCover
open Lower1552Rows

def domain (m : Nat) (z : List Bool) : Prop := ∃ x y : Fin m → Bool, z = row x y

def high (m : Nat) : List Bool := row (ones m) (ones m)
def low (m : Nat) : List Bool := row (zeros m) (zeros m)

def good (C : Circuit) (anchor : List Bool) (b : Bool) (i : Nat) : Prop :=
  (C.wires anchor).getD i false = b

def PaidOK (m : Nat) (C : Circuit) (anchor : List Bool) (b : Bool)
    (paid : Gate → Bool) : Prop :=
  ∀ (pre : List Gate) (g : Gate) (tail : List Gate),
    C.gates = (pre ++ [g]) ++ tail → good C anchor b (2*m+2 + pre.length) →
    (∀ i ∈ Lower1552DomainBridge.selector (2*m+2) C anchor (domain m) pre.length,
      good C anchor b i) ∧
    (Lower1552DomainBridge.selector (2*m+2) C anchor (domain m) pre.length).card ≤
      1 + (if paid g then 1 else 0)

private theorem determine (m : Nat) (C : Circuit) (anchor : List Bool)
    (ha : anchor.length = 2*m+2) (b : Bool) (paid : Gate → Bool)
    (hFan : PEqualNP.MetaComplexity.FanInTwo C) (hRB : ReadsBack (2*m+2) C)
    (hpay : PaidOK m C anchor b paid)
    (o : Fin (2*m+2+C.size)) (hg : good C anchor b o.val) :
    ∃ D : Finset Nat, D.card ≤ 1 + (C.gates.filter paid).length ∧
      (∀ z : List Bool, z.length = 2*m+2 → domain m z →
        (∀ i ∈ D, z.getD i false = anchor.getD i false) →
        (C.wires z).getD o.val false = (C.wires anchor).getD o.val false) := by
  let sel := Lower1552DomainBridge.selector (2*m+2) C anchor (domain m)
  have hprior := Lower1552DomainBridge.selector_prior (2*m+2) C anchor (domain m) hRB
  have hl : Lower1552DomainCounted.LocalSelector (2*m+2) C.gates anchor (domain m) sel :=
    Lower1552DomainBridge.selector_local (2*m+2) C anchor (domain m) hFan
  obtain ⟨D, _, hcard, hstable⟩ := Lower1552DomainCounted.extract (2*m+2) C.gates anchor ha
    (domain m) sel hprior hl (good C anchor b) paid hpay o.val o.isLt hg
  exact ⟨D, hcard, hstable⟩

theorem lower_conditional (m : Nat) (hm : 2 ≤ m) (C : Circuit)
    (hFan : PEqualNP.MetaComplexity.FanInTwo C) (hRB : ReadsBack (2*m+2) C)
    (p q : Fin (2*m+2+C.size))
    (hAnd : ∀ x y : Fin m → Bool, (C.wires (row x y)).getD p.val false =
      decide (∀ i, x i = true ∧ y i = true))
    (hOr : ∀ x y : Fin m → Bool, (C.wires (row x y)).getD q.val false =
      decide (∃ i, x i = true ∧ y i = true))
    (hpayA : PaidOK m C (high m) true Accounting1552.binAnd)
    (hpayO : PaidOK m C (low m) false Accounting1552.binOr) :
    2*m-1 ≤ (C.gates.filter Accounting1552.binAnd).length ∧
      m-1 ≤ (C.gates.filter Accounting1552.binOr).length ∧
      3*m-2 + PEqualNP.NotBracket.notCount C ≤ C.size := by
  have hd : ∀ x y : Fin m → Bool, domain m (row x y) := fun x y => ⟨x, y, rfl⟩
  have hhi : (high m).length = 2*m+2 := by simp [high, row]; omega
  have hlo : (low m).length = 2*m+2 := by simp [low, row]; omega
  have htrue : good C (high m) true p.val := by
    simpa [good, high, ones] using hAnd (ones m) (ones m)
  have hfalse : good C (low m) false q.val := by
    simpa [good, low, zeros] using hOr (zeros m) (zeros m)
  obtain ⟨D, hDcount, hD⟩ := determine m C (high m) hhi true
    Accounting1552.binAnd hFan hRB hpayA p htrue
  obtain ⟨E, hEcount, hE⟩ := determine m C (low m) hlo false
    Accounting1552.binOr hFan hRB hpayO q hfalse
  have hDA : ∀ i : Fin m, i.val ∈ D ∧ m+i.val ∈ D := by
    apply Lower1552Raw.all_and_inputs m C p.val (domain m) hd hAnd D {p.val} (by simp)
    intro z hz hdz he i hi
    have hi' : i = p.val := Finset.mem_singleton.mp hi
    subst i
    exact hD z hz hdz he
  have hEO : ∀ i : Fin m, i.val ∈ E ∨ m+i.val ∈ E := by
    apply Lower1552Raw.each_or_pair m C q.val (domain m) hd hOr E {q.val} (by simp)
    intro z hz hdz he i hi
    have hi' : i = q.val := Finset.mem_singleton.mp hi
    subst i
    exact hE z hz hdz he
  have ha := Support1552Card.all_bound m D hDA
  have ho := Support1552Card.pairs_bound m E hEO
  have ha' : 2*m-1 ≤ (C.gates.filter Accounting1552.binAnd).length := by omega
  have ho' : m-1 ≤ (C.gates.filter Accounting1552.binOr).length := by omega
  exact ⟨ha', ho', Accounting1552.size_from_counts m hm C ha' ho'⟩

end Combine1552


namespace Extrema1552
open PEqualNP.CircuitLowerBounds

def Row (m : ℕ) (x y : Fin m → Bool) : List Bool :=
  List.ofFn x ++ List.ofFn y ++ [false, true]

def Low (m : ℕ) : List Bool := Row m (fun _ => false) (fun _ => false)
def High (m : ℕ) : List Bool := Row m (fun _ => true) (fun _ => true)
def GateValue (C : Circuit) (j : ℕ) (x : List Bool) : Bool :=
  let pre := C.gates.take j
  let g := C.gates[j]?.getD ⟨.or, []⟩
  g.op.eval (g.inputs.map fun i => (Circuit.wires ⟨pre, 0⟩ x).getD i false)

def DomainConstantAt (m : ℕ) (C : Circuit) (j : ℕ) : Prop :=
  ∀ x y : Fin m → Bool, GateValue C j (Row m x y) = GateValue C j (Low m)

private theorem eval_ao_mono (g : Gate) (hAO : g.op = .and ∨ g.op = .or)
    (a b : ℕ → Bool) (hab : ∀ i, a i ≤ b i) :
    g.op.eval (g.inputs.map a) ≤ g.op.eval (g.inputs.map b) := by
  have help : ∀ (l : List ℕ),
      (l.map a).all id ≤ (l.map b).all id ∧
      (l.map a).any id ≤ (l.map b).any id := by
    intro l
    induction l with
    | nil => simp
    | cons i l ih =>
      simp only [List.map_cons, List.all_cons, List.any_cons]
      have h := hab i
      cases hai : a i <;> cases hbi : b i
      all_goals simp_all [hai, hbi]
      · have hf : false = true := h rfl
        cases hf
  rcases hAO with h | h
  · simpa only [h, GateOp.eval] using (help g.inputs).1
  · simpa only [h, GateOp.eval] using (help g.inputs).2

private theorem wires_snoc (gs : List Gate) (g : Gate) (x : List Bool) :
    (Circuit.wires ⟨gs ++ [g], 0⟩ x) =
      let w := Circuit.wires ⟨gs, 0⟩ x
      w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)] := by
  simp [Circuit.wires, List.foldl_append]

private theorem wires_length (gs : List Gate) (x : List Bool) :
    (Circuit.wires ⟨gs, 0⟩ x).length = x.length + gs.length := by
  induction gs using List.reverseRecOn with
  | nil => simp [Circuit.wires]
  | append_singleton gs g ih => rw [wires_snoc]; simp [ih, Nat.add_assoc]

private theorem append_one_mono (a b : List Bool) (u v : Bool)
    (hlen : a.length = b.length)
    (hab : ∀ i, a.getD i false ≤ b.getD i false) (huv : u ≤ v) :
    ∀ i, (a ++ [u]).getD i false ≤ (b ++ [v]).getD i false := by
  intro i
  by_cases hi : i < a.length
  · rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD,
        List.getElem?_append_left hi, List.getElem?_append_left (hlen ▸ hi)]
    exact hab i
  · rw [List.getD_append_right _ _ _ _ (Nat.le_of_not_gt hi),
        List.getD_append_right _ _ _ _ (by omega)]
    by_cases he : i = a.length
    · subst i; simpa [hlen] using huv
    · have hk : 0 < i - a.length := by omega
      have hindex : i - b.length = i - a.length := by omega
      rw [hindex]
      cases h : i - a.length with
      | zero => omega
      | succ k => cases k <;> simp [List.getD_eq_getElem?_getD]

theorem wires_mono (gs : List Gate) (ha : ∀ g ∈ gs, g.op = .and ∨ g.op = .or)
    (x y : List Bool) (hlen : x.length = y.length)
    (hxy : ∀ i, x.getD i false ≤ y.getD i false) :
    ∀ i, (Circuit.wires ⟨gs, 0⟩ x).getD i false ≤
      (Circuit.wires ⟨gs, 0⟩ y).getD i false := by
  induction gs using List.reverseRecOn with
  | nil => simpa [Circuit.wires] using hxy
  | append_singleton gs g ih =>
    have hpre : ∀ h ∈ gs, h.op = .and ∨ h.op = .or := by
      intro h hh; exact ha h (List.mem_append_left _ hh)
    have hgate : g.op = .and ∨ g.op = .or := ha g (by simp)
    have hp := ih hpre
    intro i
    rw [wires_snoc, wires_snoc]
    have hlen' : (Circuit.wires ⟨gs, 0⟩ x).length =
      (Circuit.wires ⟨gs, 0⟩ y).length := by simp [wires_length, hlen]
    exact append_one_mono _ _ _ _ hlen' hp
      (eval_ao_mono g hgate _ _ hp) i

private theorem ofFn_mono {m : ℕ} (x y : Fin m → Bool)
    (hxy : ∀ i, x i ≤ y i) :
    ∀ j, (List.ofFn x).getD j false ≤ (List.ofFn y).getD j false := by
  intro j
  by_cases hj : j < m
  · simp only [List.getD_eq_getElem?_getD, List.getElem?_ofFn]
    simpa [hj] using hxy ⟨j, hj⟩
  · simp [List.getD_eq_getElem?_getD, List.getElem?_ofFn, hj]

private theorem append_mono (a b c d : List Bool)
    (hab : ∀ i, a.getD i false ≤ b.getD i false)
    (hcd : ∀ i, c.getD i false ≤ d.getD i false)
    (hlen : a.length = b.length) :
    ∀ i, (a ++ c).getD i false ≤ (b ++ d).getD i false := by
  intro i
  by_cases hi : i < a.length
  · rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD,
      List.getElem?_append_left hi, List.getElem?_append_left (hlen ▸ hi)]
    exact hab i
  · rw [List.getD_append_right _ _ _ _ (Nat.le_of_not_gt hi),
      List.getD_append_right _ _ _ _ (by omega)]
    simpa only [hlen] using hcd (i - a.length)

theorem row_sandwich (m : ℕ) (x y : Fin m → Bool) :
    (Row m x y).length = (Low m).length ∧
    (Row m x y).length = (High m).length ∧
    (∀ i, (Low m).getD i false ≤ (Row m x y).getD i false) ∧
    (∀ i, (Row m x y).getD i false ≤ (High m).getD i false) := by
  have llen : ∀ (u v : Fin m → Bool), (Row m u v).length = 2*m+2 := by
    intro u v; simp [Row]; omega
  refine ⟨by simp [Low, llen], by simp [High, llen], ?_, ?_⟩
  · intro i
    exact append_mono _ _ _ _
      (append_mono _ _ _ _ (ofFn_mono _ _ (by intro j; simp))
        (ofFn_mono _ _ (by intro j; simp)) (by simp))
      (by intro j; rfl) (by simp) i
  · intro i
    exact append_mono _ _ _ _
      (append_mono _ _ _ _ (ofFn_mono _ _ (by intro j; simp))
        (ofFn_mono _ _ (by intro j; simp)) (by simp))
      (by intro j; rfl) (by simp) i

private theorem not_eval_antitone (g : Gate) (hnot : g.op = .not)
    (a b : ℕ → Bool) (hab : ∀ i, a i ≤ b i) :
    g.op.eval (g.inputs.map b) ≤ g.op.eval (g.inputs.map a) := by
  cases hg : g.inputs with
  | nil => simp [GateOp.eval, hnot, hg]
  | cons i l =>
    have h := hab i
    cases hai : a i <;> cases hbi : b i
    all_goals simp_all [GateOp.eval, hnot, hg]

theorem gate_antitone (m : ℕ) (C : Circuit) (j : ℕ)
    (hAO : ∀ g ∈ C.gates.take j, g.op = .and ∨ g.op = .or)
    (hnot : (C.gates[j]?.getD ⟨.or, []⟩).op = .not)
    (x y : Fin m → Bool) :
    GateValue C j (High m) ≤ GateValue C j (Row m x y) ∧
    GateValue C j (Row m x y) ≤ GateValue C j (Low m) := by
  obtain ⟨hlenL, hlenH, hlow, hhigh⟩ := row_sandwich m x y
  constructor
  · exact not_eval_antitone _ hnot _ _
      (wires_mono _ hAO _ _ hlenH hhigh)
  · exact not_eval_antitone _ hnot _ _
      (wires_mono _ hAO _ _ hlenL.symm hlow)

theorem not_extrema_or_constant (m : ℕ) (C : Circuit) (j : ℕ)
    (hAO : ∀ g ∈ C.gates.take j, g.op = .and ∨ g.op = .or)
    (hnot : (C.gates[j]?.getD ⟨.or, []⟩).op = .not) :
    DomainConstantAt m C j ∨
      (GateValue C j (Low m) = true ∧ GateValue C j (High m) = false) := by
  by_cases heq : GateValue C j (High m) = GateValue C j (Low m)
  · left
    intro x y
    obtain ⟨h, h'⟩ := gate_antitone m C j hAO hnot x y
    exact le_antisymm h' (heq ▸ h)
  · right
    have h := gate_antitone m C j hAO hnot (fun _ => false) (fun _ => false)
    cases hL : GateValue C j (Low m) <;>
      cases hH : GateValue C j (High m) <;> simp_all [hL, hH]
    · have hr : GateValue C j (Row m (fun _ => false) (fun _ => false)) = false := hL
      have hh := h.1 rfl
      rw [hr] at hh
      cases hh

theorem prefix_ao_of_unique_not (C : Circuit) (j : ℕ) (hj : j < C.gates.length)
    (hfan : PEqualNP.MetaComplexity.FanInTwo C)
    (hcnt : PEqualNP.NotBracket.notCount C ≤ 1)
    (hnot : C.gates[j].op = .not) :
    ∀ g ∈ C.gates.take j, g.op = .and ∨ g.op = .or := by
  let test : Gate → Bool := fun g => @decide (g.op = GateOp.not) (lineDegreeGateOpDecEq g.op GateOp.not)
  have htail : 1 ≤ ((C.gates.drop j).filter test).length := by
    rw [List.drop_eq_getElem_cons hj, List.filter_cons]
    simp [test, hnot]
  have hsum : ((C.gates.take j).filter test).length +
      ((C.gates.drop j).filter test).length ≤ 1 := by
    change (C.gates.filter test).length ≤ 1 at hcnt
    rw [← List.take_append_drop j C.gates, List.filter_append,
      List.length_append] at hcnt
    exact hcnt
  have hzero : ((C.gates.take j).filter test) = [] := by
    apply List.length_eq_zero_iff.mp
    omega
  intro g hg
  have hn : g.op ≠ .not := by
    intro hn
    have hm : g ∈ (C.gates.take j).filter test := by
      simp [test, hg, hn]
    simpa [hzero] using hm
  have hmem : g ∈ C.gates := List.mem_of_mem_take hg
  obtain ⟨hop, _⟩ := hfan g hmem
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hop
  rcases hop with h | h | h
  · exact Or.inl h
  · exact Or.inr h
  · exact (hn h).elim

theorem unique_not_extrema (m : ℕ) (C : Circuit) (j : ℕ)
    (hj : j < C.gates.length)
    (hfan : PEqualNP.MetaComplexity.FanInTwo C)
    (hcnt : PEqualNP.NotBracket.notCount C ≤ 1)
    (hnot : C.gates[j].op = .not) :
    DomainConstantAt m C j ∨
      (GateValue C j (Low m) = true ∧ GateValue C j (High m) = false) := by
  have hop : (C.gates[j]?.getD ⟨.or, []⟩).op = .not := by
    simpa [List.getElem?_eq_getElem hj] using hnot
  exact not_extrema_or_constant m C j (prefix_ao_of_unique_not C j hj hfan hcnt hnot) hop

end Extrema1552

namespace Lower1552GateValue
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity.NestedCover

theorem gate_value_at (n : ℕ) (C : Circuit) (anchor : List Bool)
    (ha : anchor.length = n) (j : ℕ) (hj : j < C.gates.length) :
    (C.wires anchor).getD (n+j) false =
      (gateAt C j).op.eval ((gateAt C j).inputs.map fun i =>
        (Circuit.wires ⟨C.gates.take j, 0⟩ anchor).getD i false) := by
  have hgate : gateAt C j = C.gates[j] := by
    simp [gateAt, List.getD_eq_getElem?_getD, hj]
  have hsplit : C.gates = C.gates.take j ++ [gateAt C j] ++ C.gates.drop (j+1) := by
    have h1 := List.take_append_drop j C.gates
    have h2 : C.gates.drop j = C.gates[j] :: C.gates.drop (j+1) :=
      List.drop_eq_getElem_cons hj
    rw [h2] at h1
    simpa [hgate] using h1.symm
  have hlen : (C.gates.take j).length = j := by
    simp only [List.length_take, Nat.min_eq_left (Nat.le_of_lt hj)]
  have hbefore := Lower1552Bridge.wires_append_before
    (C.gates.take j ++ [gateAt C j]) (C.gates.drop (j+1)) anchor (n+j)
    (by simp [ha, hlen])
  have hlast := Lower1552Semantic.wire_last (C.gates.take j) (gateAt C j) anchor
  change (Lower1552Semantic.wires C.gates anchor).getD (n+j) false = _
  rw [hsplit, hbefore]
  simpa [ha, hlen, Lower1552Bridge.eqWires] using hlast

end Lower1552GateValue

namespace Lower1552Polarity
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity.NestedCover

theorem prefix_wire_at (n : ℕ) (C : Circuit) (anchor : List Bool)
    (ha : anchor.length = n) (j i : ℕ) (hj : j ≤ C.gates.length)
    (hi : i < n+j) :
    (C.wires anchor).getD i false =
      (Circuit.wires ⟨C.gates.take j, 0⟩ anchor).getD i false := by
  have hsplit : C.gates = C.gates.take j ++ C.gates.drop j :=
    (List.take_append_drop j C.gates).symm
  have hlen : (C.gates.take j).length = j := by
    simp only [List.length_take, Nat.min_eq_left hj]
  change (Lower1552Semantic.wires C.gates anchor).getD i false = _
  conv_lhs => rw [hsplit]
  rw [Lower1552Bridge.wires_append_before _ _ _ _ (by simpa [ha, hlen] using hi)]
  rfl

theorem selector_polarity (n : ℕ) (C : Circuit) (anchor : List Bool)
    (ha : anchor.length = n) (dom : List Bool → Prop)
    (hRB : ReadsBack n C) (j : ℕ) (hj : j < C.gates.length)
    (hop : (gateAt C j).op = .and ∨ (gateAt C j).op = .or)
    (i : ℕ) (hi : i ∈ Lower1552DomainBridge.selector n C anchor dom j) :
    (C.wires anchor).getD i false = (C.wires anchor).getD (n+j) false := by
  have hpre : i < n+j := Lower1552DomainBridge.selector_prior n C anchor dom hRB j hj i hi
  rw [prefix_wire_at n C anchor ha j i (Nat.le_of_lt hj) hpre,
    Lower1552GateValue.gate_value_at n C anchor ha j hj]
  exact Lower1552Local.selectedConst_polarity
    (gateAt C j)
    (fun k => (Circuit.wires ⟨C.gates.take j, 0⟩ anchor).getD k false)
    (Lower1552DomainBridge.DomainConstantAt n C anchor dom j)
    hop i hi

end Lower1552Polarity

namespace Lower1552Local
open PEqualNP.CircuitLowerBounds
private theorem false_and_has_witness (g : Gate) (a : ℕ → Bool)
    (hop : g.op = .and) (hfalse : g.op.eval (g.inputs.map a) = false) :
    ∃ i ∈ g.inputs, a i = false := by
  by_contra hh
  have allTrue : ∀ i ∈ g.inputs, a i = true := by
    intro i hi
    cases h : a i with
    | false => exact False.elim (hh ⟨i, hi, h⟩)
    | true => rfl
  have hval : (g.inputs.map a).all id = true := by
    apply List.all_eq_true.mpr
    intro v hv
    rcases List.mem_map.mp hv with ⟨i, hi, rfl⟩
    exact allTrue i hi
  simp [hop, GateOp.eval, hval] at hfalse

private theorem true_or_has_witness (g : Gate) (a : ℕ → Bool)
    (hop : g.op = .or) (htrue : g.op.eval (g.inputs.map a) = true) :
    ∃ i ∈ g.inputs, a i = true := by
  have hv : (g.inputs.map a).any id = true := by simpa [hop, GateOp.eval] using htrue
  obtain ⟨v, hv, hvtrue⟩ := List.any_eq_true.mp hv
  obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hv
  exact ⟨i, hi, hvtrue⟩

theorem selectedConst_and_false (g : Gate) (a : ℕ → Bool) (isConst : Prop)
    (hop : g.op = .and) (hfalse : g.op.eval (g.inputs.map a) = false) :
    (selectedConst g a isConst).card ≤ 1 := by
  classical
  have hw := false_and_has_witness g a hop hfalse
  simp [selectedConst, selected, hop, hw]

theorem selectedConst_or_true (g : Gate) (a : ℕ → Bool) (isConst : Prop)
    (hop : g.op = .or) (htrue : g.op.eval (g.inputs.map a) = true) :
    (selectedConst g a isConst).card ≤ 1 := by
  classical
  have hw := true_or_has_witness g a hop htrue
  simp [selectedConst, selected, hop, hw]

theorem selectedConst_card_two (g : Gate) (a : ℕ → Bool) (isConst : Prop)
    (hlen : g.inputs.length ≤ 2)
    (hop : g.op = .and ∨ g.op = .or ∨ g.op = .not) :
    (selectedConst g a isConst).card ≤ 2 := by
  classical
  rcases hop with hop | hop | hop
  · by_cases h : ∃ i ∈ g.inputs, a i = false
    · simp [selectedConst, selected, hop, h]
    · have hc := List.toFinset_card_le g.inputs
      simpa [selectedConst, selected, hop, h] using hc.trans hlen
  · by_cases h : ∃ i ∈ g.inputs, a i = true
    · simp [selectedConst, selected, hop, h]
    · have hc := List.toFinset_card_le g.inputs
      simpa [selectedConst, selected, hop, h] using hc.trans hlen
  · by_cases h : isConst
    · simp [selectedConst, hop, h]
    · have hc := List.toFinset_card_le (g.inputs.take 1)
      have ht : (g.inputs.take 1).length ≤ 1 := List.length_take_le 1 _
      simpa [selectedConst, hop, h] using le_trans (hc.trans ht) (by omega : 1 ≤ 2)

end Lower1552Local


namespace Combine1552
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity.NestedCover
open Lower1552Rows

private def anchor (m : Nat) (b : Bool) : List Bool := if b then high m else low m
private def paid (b : Bool) (g : Gate) : Bool := if b then Accounting1552.binAnd g else Accounting1552.binOr g

private theorem anchor_length (m : Nat) (b : Bool) : (anchor m b).length = 2*m+2 := by
  cases b <;> simp [anchor, high, low, row] <;> omega

private theorem paidOK (m : Nat) (C : Circuit) (b : Bool)
    (hFan : PEqualNP.MetaComplexity.FanInTwo C) (hRB : ReadsBack (2*m+2) C)
    (hcnt : PEqualNP.NotBracket.notCount C ≤ 1) :
    PaidOK m C (anchor m b) b (paid b) := by
  classical
  intro pre g tail hs hg
  let j := pre.length
  have hj : j < C.gates.length := by simp [j, hs]
  have hgate : gateAt C j = g := by simp [j, hs, gateAt, List.getD_eq_getElem?_getD]
  have hmem : g ∈ C.gates := by rw [hs]; simp
  have hf := hFan g hmem
  have hop : g.op = .and ∨ g.op = .or ∨ g.op = .not := by
    simpa only [Set.mem_insert_iff, Set.mem_singleton_iff] using hf.1
  let a (i : Nat) := (Circuit.wires ⟨C.gates.take j, 0⟩ (anchor m b)).getD i false
  let ct := Lower1552DomainBridge.DomainConstantAt (2*m+2) C (anchor m b) (domain m) j
  have he := Lower1552GateValue.gate_value_at (2*m+2) C (anchor m b) (anchor_length m b) j hj
  rw [hgate] at he
  have he' : g.op.eval (g.inputs.map a) = b := he.symm.trans hg
  have hext : Extrema1552.GateValue C j (anchor m b) = b := by
    simpa [Extrema1552.GateValue, a, ← hgate, gateAt, List.getD_eq_getElem?_getD] using he'
  have hsel : Lower1552DomainBridge.selector (2*m+2) C (anchor m b) (domain m) j =
      Lower1552Local.selectedConst g a ct := by
    simp only [Lower1552DomainBridge.selector, hgate]
    rfl
  have hsmall : g.inputs.length ≤ 1 → (Lower1552Local.selectedConst g a ct).card ≤ 1 := by
    intro hle
    have hs' : Lower1552Local.selectedConst g a ct ⊆ g.inputs.toFinset := by
      intro i hi
      exact List.mem_toFinset.mpr (Lower1552Local.selectedConst_sub_inputs g a ct i hi)
    exact (Finset.card_le_card hs').trans ((List.toFinset_card_le g.inputs).trans hle)
  have htwo := Lower1552Local.selectedConst_card_two g a ct hf.2 hop
  have hao : (g.op = .and ∨ g.op = .or) → ∀ i ∈
      Lower1552DomainBridge.selector (2*m+2) C (anchor m b) (domain m) j,
      good C (anchor m b) b i := by
    intro ho i hi
    have ho' : (gateAt C j).op = .and ∨ (gateAt C j).op = .or := by simpa only [hgate] using ho
    exact (Lower1552Polarity.selector_polarity (2*m+2) C (anchor m b)
      (anchor_length m b) (domain m) hRB j hj ho' i hi).trans hg
  change (∀ i ∈ Lower1552DomainBridge.selector (2*m+2) C (anchor m b) (domain m) j,
      good C (anchor m b) b i) ∧ _
  rcases hop with ho | ho | hn
  · refine ⟨hao (Or.inl ho), ?_⟩
    change (Lower1552DomainBridge.selector (2*m+2) C (anchor m b) (domain m) j).card ≤ _
    rw [hsel]
    cases b
    · simpa [paid, Accounting1552.binOr, ho] using
        Lower1552Local.selectedConst_and_false g a ct ho he'
    · by_cases hl : g.inputs.length = 2
      · simpa [paid, Accounting1552.binAnd, ho, hl] using htwo
      · have hh : g.inputs.length ≤ 1 := by have h := hf.2; omega
        simpa [paid, Accounting1552.binAnd, ho, hl] using hsmall hh
  · refine ⟨hao (Or.inr ho), ?_⟩
    change (Lower1552DomainBridge.selector (2*m+2) C (anchor m b) (domain m) j).card ≤ _
    rw [hsel]
    cases b
    · by_cases hl : g.inputs.length = 2
      · simpa [paid, Accounting1552.binOr, ho, hl] using htwo
      · have hh : g.inputs.length ≤ 1 := by have h := hf.2; omega
        simpa [paid, Accounting1552.binOr, ho, hl] using hsmall hh
    · simpa [paid, Accounting1552.binAnd, ho] using
        Lower1552Local.selectedConst_or_true g a ct ho he'
  · have hjop : C.gates[j].op = .not := by
      have hg' : gateAt C j = C.gates[j] := by simp [gateAt, List.getD_eq_getElem?_getD, hj]
      rw [← hg', hgate, hn]
    have hk : Extrema1552.DomainConstantAt m C j := by
      rcases Extrema1552.unique_not_extrema m C j hj hFan hcnt hjop with hk | hh
      · exact hk
      · exfalso
        cases b
        · have hh' : Extrema1552.GateValue C j (Extrema1552.Low m) = false := hext
          rw [hh.1] at hh'
          cases hh'
        · have hh' : Extrema1552.GateValue C j (Extrema1552.High m) = true := hext
          rw [hh.2] at hh'
          cases hh'
    have hct : ct := by
      intro y _ hdom
      rcases hdom with ⟨x, y, rfl⟩
      change Extrema1552.GateValue C j (Extrema1552.Row m x y) =
        Extrema1552.GateValue C j (anchor m b)
      cases b
      · exact hk x y
      · exact (hk x y).trans (hk (ones m) (ones m)).symm
    have hempty : Lower1552DomainBridge.selector (2*m+2) C (anchor m b) (domain m) j = ∅ := by
      rw [hsel]
      simp [Lower1552Local.selectedConst, hn, hct]
    rw [hempty]
    simp

theorem lower_of_unique_not (m : Nat) (hm : 2 ≤ m) (C : Circuit)
    (hFan : PEqualNP.MetaComplexity.FanInTwo C) (hRB : ReadsBack (2*m+2) C)
    (p q : Fin (2*m+2+C.size))
    (hAnd : ∀ x y : Fin m → Bool, (C.wires (row x y)).getD p.val false =
      decide (∀ i, x i = true ∧ y i = true))
    (hOr : ∀ x y : Fin m → Bool, (C.wires (row x y)).getD q.val false =
      decide (∃ i, x i = true ∧ y i = true))
    (hcnt : PEqualNP.NotBracket.notCount C ≤ 1) :
    2*m-1 ≤ (C.gates.filter Accounting1552.binAnd).length ∧
      m-1 ≤ (C.gates.filter Accounting1552.binOr).length ∧
      3*m-2 + PEqualNP.NotBracket.notCount C ≤ C.size :=
  lower_conditional m hm C hFan hRB p q hAnd hOr
    (paidOK m C true hFan hRB hcnt) (paidOK m C false hFan hRB hcnt)

end Combine1552


namespace Upper1552
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity PEqualNP.MetaComplexity.NestedCover

def step (w : List Bool) (g : Gate) : List Bool :=
  w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)]

def run (w : List Bool) (gs : List Gate) : List Bool := gs.foldl step w

lemma run_length (w : List Bool) (gs : List Gate) : (run w gs).length = w.length + gs.length := by
  induction gs generalizing w with
  | nil => simp [run]
  | cons g gs ih => simp only [run, List.foldl_cons]; rw [← run, ih]; simp [step]; omega

lemma run_append (w : List Bool) (gs hs : List Gate) :
    run w (gs ++ hs) = run (run w gs) hs := by simp [run, List.foldl_append]

lemma run_prefix (w : List Bool) (gs : List Gate) (i : ℕ) (hi : i < w.length) :
    (run w gs).getD i false = w.getD i false := by
  induction gs generalizing w with
  | nil => rfl
  | cons g gs ih =>
    rw [show run w (g :: gs) = run (step w g) gs from rfl,
      ih (step w g) (by simp [step]; omega)]
    simp [step, List.getD_eq_getElem?_getD, List.getElem?_append_left hi]

lemma run_snoc (w : List Bool) (gs : List Gate) (g : Gate) :
    run w (gs ++ [g]) = step (run w gs) g := by simp [run_append, run, step]

lemma run_last (w : List Bool) (gs : List Gate) (g : Gate) :
    (run w (gs ++ [g])).getD (w.length + gs.length) false =
      g.op.eval (g.inputs.map fun i => (run w gs).getD i false) := by
  rw [run_snoc, ← run_length]
  simp [step, List.getD_eq_getElem?_getD]

lemma run_snoc_prefix (w : List Bool) (gs : List Gate) (g : Gate) (i : ℕ)
    (hi : i < w.length + gs.length) :
    (run w (gs ++ [g])).getD i false = (run w gs).getD i false := by
  rw [run_snoc]
  exact run_prefix (run w gs) [g] i (by rw [run_length]; exact hi)

def n (m : ℕ) := 2*m+2

def pairG (m i : ℕ) : Gate := ⟨.and, [i, m+i]⟩
def pairs (m k : ℕ) : List Gate := (List.range k).map (pairG m)

lemma pairs_length (m k : ℕ) : (pairs m k).length = k := by simp [pairs]
lemma pairs_succ (m k : ℕ) : pairs m (k+1) = pairs m k ++ [pairG m k] := by
  simp [pairs, List.range_succ]

private lemma input_len (m : ℕ) (x y : Fin m → Bool) :
    (List.ofFn x ++ List.ofFn y ++ [false,true]).length = n m := by simp [n]; omega

private lemma input_x (m : ℕ) (x y : Fin m → Bool) (i : ℕ) (hi : i < m) :
    (List.ofFn x ++ List.ofFn y ++ [false,true]).getD i false = x ⟨i,hi⟩ := by
  have hlen : i < (List.ofFn x).length := by simpa using hi
  have hout : i < (List.ofFn x ++ List.ofFn y).length := by simp; omega
  rw [List.getD_eq_getElem?_getD, List.getElem?_append_left hout,
    List.getElem?_append_left hlen]
  simp [hi]

private lemma input_y (m : ℕ) (x y : Fin m → Bool) (i : ℕ) (hi : i < m) :
    (List.ofFn x ++ List.ofFn y ++ [false,true]).getD (m+i) false = y ⟨i,hi⟩ := by
  have hi' : m+i < (List.ofFn x ++ List.ofFn y).length := by simp; omega
  rw [List.getD_eq_getElem?_getD, List.getElem?_append_left hi']
  simp [List.getElem?_append_right (show (List.ofFn x).length ≤ m+i by simp), hi]

def prod (m : ℕ) (x y : Fin m → Bool) (i : ℕ) : Bool :=
  if hi : i < m then x ⟨i,hi⟩ && y ⟨i,hi⟩ else false

lemma pairs_eval (m : ℕ) (x y : Fin m → Bool) (k : ℕ) (hk : k ≤ m) :
    ∀ i < k, (run (List.ofFn x ++ List.ofFn y ++ [false,true]) (pairs m k)).getD (n m+i) false =
      prod m x y i := by
  induction k with
  | zero => simp
  | succ k ih =>
    intro i hi
    have hk' : k ≤ m := by omega
    rw [pairs_succ]
    by_cases h : i = k
    · subst i
      have heq : n m + k = (List.ofFn x ++ List.ofFn y ++ [false,true]).length + (pairs m k).length := by
        rw [input_len, pairs_length]
      rw [heq, run_last]
      have he1 : k < n m := by simp [n]; omega
      have he2 : m+k < n m := by simp [n]; omega
      have hp1 := run_prefix (List.ofFn x ++ List.ofFn y ++ [false,true]) (pairs m k) k
        (by rw [input_len]; exact he1)
      have hp2 := run_prefix (List.ofFn x ++ List.ofFn y ++ [false,true]) (pairs m k) (m+k)
        (by rw [input_len]; exact he2)
      simp only [pairG, GateOp.eval, List.map_cons, List.map_nil, List.all_cons,
        List.all_nil, Bool.and_true, id_eq]
      change ((run (List.ofFn x ++ List.ofFn y ++ [false,true]) (pairs m k)).getD k false &&
        (run (List.ofFn x ++ List.ofFn y ++ [false,true]) (pairs m k)).getD (m+k) false) = prod m x y k
      rw [hp1, hp2, input_x m x y k (by omega), input_y m x y k (by omega)]
      simp [prod, show k < m by omega]
    · rw [run_snoc_prefix _ _ _ _ (by rw [input_len, pairs_length]; omega)]
      exact ih hk' i (by omega)


def redG (op : GateOp) (n b j : ℕ) : Gate :=
  ⟨op, [if j=0 then n else b+j-1, n+j+1]⟩
def reds (op : GateOp) (n b k : ℕ) : List Gate :=
  (List.range k).map (redG op n b)
lemma reds_length (op : GateOp) (n b k : ℕ) : (reds op n b k).length = k := by simp [reds]
lemma reds_succ (op : GateOp) (n b k : ℕ) :
    reds op n b (k+1) = reds op n b k ++ [redG op n b k] := by
  simp [reds, List.range_succ]

def agg (op : GateOp) (v : ℕ → Bool) (k : ℕ) : Bool :=
  (List.range k).foldl (fun a i => op.eval [a, v (i+1)]) (v 0)
lemma agg_zero (op : GateOp) (v : ℕ → Bool) : agg op v 0 = v 0 := rfl
lemma agg_succ (op : GateOp) (v : ℕ → Bool) (k : ℕ) :
    agg op v (k+1) = op.eval [agg op v k, v (k+1)] := by
  simp [agg, List.range_succ, List.foldl_append]

lemma reds_eval (m : ℕ) (op : GateOp) (v : ℕ → Bool) (w : List Bool) (b k : ℕ)
    (hm : 1 ≤ m) (hb : n m + m ≤ b) (hw : w.length = b) (hk : k < m)
    (hv : ∀ i < m, w.getD (n m + i) false = v i) :
    (run w (reds op (n m) b k)).getD (if k=0 then n m else b+k-1) false = agg op v k := by
  induction k with
  | zero =>
    change w.getD (n m) false = v 0
    simpa using hv 0 (by omega)
  | succ k ih =>
    have hk' : k < m := by omega
    rw [reds_succ]
    have heq : b+k = w.length + (reds op (n m) b k).length := by
      rw [hw, reds_length]
    have hacc := ih hk'
    have hpair : n m+k+1 < w.length := by omega
    have hkeep := run_prefix w (reds op (n m) b k) (n m+k+1) hpair
    have hidx : (if k+1=0 then n m else b+(k+1)-1) = b+k := by simp
    rw [hidx, heq, run_last]
    simp only [redG, List.map_cons, List.map_nil, agg_succ]
    rw [hacc, hkeep]
    have hval : w.getD (n m+k+1) false = v (k+1) := by
      simpa [Nat.add_assoc] using hv (k+1) (by omega)
    rw [hval]


lemma agg_and (v : ℕ → Bool) (k : ℕ) :
    agg .and v k = (List.range (k+1)).all v := by
  induction k with
  | zero => simp [agg]
  | succ k ih => rw [agg_succ, ih]; simp [List.range_succ, GateOp.eval, Bool.and_assoc]

lemma agg_or (v : ℕ → Bool) (k : ℕ) :
    agg .or v k = (List.range (k+1)).any v := by
  induction k with
  | zero => simp [agg]
  | succ k ih => rw [agg_succ, ih]; simp [List.range_succ, GateOp.eval, Bool.or_assoc]

lemma pair_all (m : ℕ) (x y : Fin m → Bool) :
    (List.range m).all (prod m x y) = decide (∀ i, x i = true ∧ y i = true) := by
  apply Bool.eq_iff_iff.mpr
  simp only [List.all_eq_true, List.mem_range, decide_eq_true_iff]
  constructor
  · intro h i
    have hi := h i.val i.isLt
    simpa [prod, i.isLt] using hi
  · intro h i hi
    have hv := h ⟨i,hi⟩
    simpa [prod, hi] using hv

lemma pair_any (m : ℕ) (x y : Fin m → Bool) :
    (List.range m).any (prod m x y) = decide (∃ i, x i = true ∧ y i = true) := by
  apply Bool.eq_iff_iff.mpr
  simp only [List.any_eq_true, List.mem_range, decide_eq_true_iff]
  constructor
  · rintro ⟨i, hi, hv⟩
    exact ⟨⟨i, hi⟩, by simpa [prod, hi] using hv⟩
  · rintro ⟨i, hi⟩
    exact ⟨i.val, i.isLt, by simpa [prod, i.isLt] using hi⟩

def andBase (m : ℕ) := n m + m
def orBase (m : ℕ) := n m + m + (m-1)
def upper (m : ℕ) : Circuit :=
  ⟨pairs m m ++ reds .and (n m) (andBase m) (m-1) ++
    reds .or (n m) (orBase m) (m-1), n m⟩

lemma upper_size (m : ℕ) (hm : 2 ≤ m) : (upper m).size = 3*m-2 := by
  simp [upper, Circuit.size, pairs_length, reds_length]
  omega

lemma upper_semantic (m : ℕ) (hm : 2 ≤ m) (x y : Fin m → Bool) :
    let z := (upper m).wires (List.ofFn x ++ List.ofFn y ++ [false,true])
    z.getD (andBase m + (m-2)) false = decide (∀ i, x i = true ∧ y i = true) ∧
    z.getD (orBase m + (m-2)) false = decide (∃ i, x i = true ∧ y i = true) := by
  let w0 := List.ofFn x ++ List.ofFn y ++ [false,true]
  let wp := run w0 (pairs m m)
  let wa := run wp (reds .and (n m) (andBase m) (m-1))
  have hwp : wp.length = andBase m := by simp [wp, run_length, andBase, w0, pairs_length, n]; omega
  have hwa : wa.length = orBase m := by simp [wa, run_length, reds_length, hwp, orBase, andBase]
  have hvp : ∀ i < m, wp.getD (n m+i) false = prod m x y i := pairs_eval m x y m (le_refl m)
  have hva : ∀ i < m, wa.getD (n m+i) false = prod m x y i := by
    intro i hi
    rw [show wa.getD (n m+i) false = wp.getD (n m+i) false from
      run_prefix wp (reds .and (n m) (andBase m) (m-1)) _ (by rw [hwp]; simp [andBase]; omega)]
    exact hvp i hi
  have hAnd := reds_eval m .and (prod m x y) wp (andBase m) (m-1)
    (by omega) (by simp [andBase]) hwp (by omega) hvp
  have hOr := reds_eval m .or (prod m x y) wa (orBase m) (m-1)
    (by omega) (by simp [orBase, andBase]) hwa (by omega) hva
  have hlt : andBase m + (m-2) < orBase m := by simp [andBase, orBase]; omega
  have hkeep := run_prefix wa (reds .or (n m) (orBase m) (m-1))
    (andBase m+(m-2)) (by rw [hwa]; exact hlt)
  have hIndexAnd : (if m-1=0 then n m else andBase m+(m-1)-1) = andBase m+(m-2) := by
    simp [show m-1 ≠ 0 by omega]; omega
  have hIndexOr : (if m-1=0 then n m else orBase m+(m-1)-1) = orBase m+(m-2) := by
    simp [show m-1 ≠ 0 by omega]; omega
  rw [hIndexAnd] at hAnd
  rw [hIndexOr] at hOr
  have hFold : (upper m).wires w0 = run wa (reds .or (n m) (orBase m) (m-1)) := by
    change run w0 (pairs m m ++ reds .and (n m) (andBase m) (m-1) ++
      reds .or (n m) (orBase m) (m-1)) = _
    rw [run_append, run_append]
  change ((upper m).wires w0).getD (andBase m+(m-2)) false = _ ∧
    ((upper m).wires w0).getD (orBase m+(m-2)) false = _
  rw [hFold, hkeep]
  change wa.getD (andBase m+(m-2)) false = _ ∧
    (run wa (reds .or (n m) (orBase m) (m-1))).getD (orBase m+(m-2)) false = _
  change wa.getD (andBase m+(m-2)) false = agg .and (prod m x y) (m-1) at hAnd
  rw [hAnd, hOr, agg_and, agg_or, show m-1+1=m by omega, pair_all, pair_any]
  exact ⟨rfl,rfl⟩


private def gd : Gate := ⟨.or, []⟩

private lemma pair_at (m j : ℕ) (hj : j < m) :
    gateAt (upper m) j = pairG m j := by
  change ((pairs m m ++ reds .and (n m) (andBase m) (m-1) ++
    reds .or (n m) (orBase m) (m-1)).getD j gd) = _
  rw [List.getD_append _ _ _ _ (by simp [pairs_length, reds_length]; omega),
    List.getD_append _ _ _ _ (by simp [pairs_length]; omega),
    List.getD_eq_getElem (pairs m m) gd (by simp [pairs_length]; omega)]
  simp [pairs]

private lemma and_at (m k : ℕ) (hk : k < m-1) :
    gateAt (upper m) (m+k) = redG .and (n m) (andBase m) k := by
  change ((pairs m m ++ reds .and (n m) (andBase m) (m-1) ++
    reds .or (n m) (orBase m) (m-1)).getD (m+k) gd) = _
  rw [List.getD_append _ _ _ _ (by simp [pairs_length, reds_length]; omega),
    List.getD_append_right _ _ _ _ (by simp [pairs_length])]
  have hsub : (m+k) - (pairs m m).length = k := by simp [pairs_length]
  rw [hsub, List.getD_eq_getElem (reds .and (n m) (andBase m) (m-1)) gd
    (by simp [reds_length]; omega)]
  simp [reds]

private lemma or_at (m k : ℕ) (hk : k < m-1) :
    gateAt (upper m) (m+(m-1)+k) = redG .or (n m) (orBase m) k := by
  change ((pairs m m ++ reds .and (n m) (andBase m) (m-1) ++
    reds .or (n m) (orBase m) (m-1)).getD (m+(m-1)+k) gd) = _
  rw [List.getD_append_right _ _ _ _ (by simp [pairs_length, reds_length])]
  have hsub : m+(m-1)+k - (pairs m m ++ reds .and (n m) (andBase m) (m-1)).length = k := by
    simp [pairs_length, reds_length]
  rw [hsub, List.getD_eq_getElem (reds .or (n m) (orBase m) (m-1)) gd
    (by simp [reds_length]; omega)]
  simp [reds]

lemma upper_reads (m : ℕ) (hm : 2 ≤ m) : ReadsBack (n m) (upper m) := by
  intro j hj i hi
  have hlen : (upper m).gates.length = m+(m-1)+(m-1) := by
    simp [upper, pairs_length, reds_length]; omega
  rw [hlen] at hj
  by_cases hp : j < m
  · rw [pair_at m j hp] at hi
    simp [pairG] at hi
    rcases hi with rfl | rfl <;> simp [n] <;> omega
  · by_cases ha : j < m+(m-1)
    · have hk : j-m < m-1 := by omega
      have heq : j = m+(j-m) := by omega
      rw [heq, and_at m (j-m) hk] at hi
      simp [redG] at hi
      rcases hi with rfl | rfl
      · split_ifs <;> simp [n, andBase] <;> omega
      · simp [n, andBase]; omega
    · have hk : j-(m+(m-1)) < m-1 := by omega
      have heq : j = m+(m-1)+(j-(m+(m-1))) := by omega
      rw [heq, or_at m (j-(m+(m-1))) hk] at hi
      simp [redG] at hi
      rcases hi with rfl | rfl
      · split_ifs <;> simp [n, orBase, andBase] <;> omega
      · simp [n, orBase, andBase]; omega


lemma upper_gate_types (m : ℕ) (g : Gate) (hg : g ∈ (upper m).gates) :
    (g.op = .and ∨ g.op = .or) ∧ g.inputs.length = 2 := by
  change g ∈ pairs m m ++ reds .and (n m) (andBase m) (m-1) ++
    reds .or (n m) (orBase m) (m-1) at hg
  simp only [List.mem_append] at hg
  rcases hg with (hg | hg) | hg
  · change g ∈ (List.range m).map (pairG m) at hg
    obtain ⟨j, _, rfl⟩ := List.mem_map.mp hg
    simp [pairG]
  · change g ∈ (List.range (m-1)).map (redG .and (n m) (andBase m)) at hg
    obtain ⟨j, _, rfl⟩ := List.mem_map.mp hg
    simp [redG]
  · change g ∈ (List.range (m-1)).map (redG .or (n m) (orBase m)) at hg
    obtain ⟨j, _, rfl⟩ := List.mem_map.mp hg
    simp [redG]

lemma upper_fan (m : ℕ) : FanInTwo (upper m) := by
  intro g hg
  obtain ⟨hop, hlen⟩ := upper_gate_types m g hg
  constructor
  · rcases hop with h | h <;> simp [h]
  · omega

lemma upper_no_not (m : ℕ) : PEqualNP.NotBracket.notCount (upper m) = 0 := by
  unfold PEqualNP.NotBracket.notCount
  classical
  apply List.length_eq_zero_iff.mpr
  apply List.filter_eq_nil_iff.mpr
  intro g hg
  obtain ⟨hop, _⟩ := upper_gate_types m g hg
  rcases hop with h | h <;> simp [h]

lemma upper_witness (m : ℕ) (hm : 2 ≤ m) :
    ∃ C : Circuit, (FanInTwo C ∧ ReadsBack (2*m+2) C ∧
      ∃ p q : Fin (2*m+2+C.size), ∀ x y : Fin m → Bool,
        let z := C.wires (List.ofFn x ++ List.ofFn y ++ [false,true])
        z.getD p.val false = decide (∀ i, x i = true ∧ y i = true) ∧
        z.getD q.val false = decide (∃ i, x i = true ∧ y i = true)) ∧
      PEqualNP.NotBracket.notCount C = 0 ∧ C.size = 3*m-2 := by
  refine ⟨upper m, ⟨upper_fan m, ?_, ?_⟩, upper_no_not m, upper_size m hm⟩
  · simpa [n] using upper_reads m hm
  · have hp : andBase m+(m-2) < 2*m+2+(upper m).size := by
      rw [upper_size m hm]; simp [andBase,n]; omega
    have hq : orBase m+(m-2) < 2*m+2+(upper m).size := by
      rw [upper_size m hm]; simp [orBase,andBase,n]; omega
    exact ⟨⟨_,hp⟩, ⟨_,hq⟩, fun x y => upper_semantic m hm x y⟩


end Upper1552

end PEqualNP.Outside.L_lib_1552_aux

theorem PEqualNP.Outside.L_lib_1552 : (∀ m : Nat, 2 ≤ m →
  let realizes := fun (C : PEqualNP.CircuitLowerBounds.Circuit) =>
    PEqualNP.MetaComplexity.FanInTwo C ∧
    PEqualNP.MetaComplexity.NestedCover.ReadsBack (2*m+2) C ∧
    ∃ p q : Fin (2*m+2+C.size), ∀ x y : Fin m → Bool,
      let z := C.wires (List.ofFn x ++ List.ofFn y ++ [false,true])
      z.getD p.val false = decide (∀ i, x i = true ∧ y i = true) ∧
      z.getD q.val false = decide (∃ i, x i = true ∧ y i = true)
  let nAnd := fun (C : PEqualNP.CircuitLowerBounds.Circuit) =>
    (C.gates.filter (fun g => match g.op with
      | .and => g.inputs.length == 2
      | _ => false)).length
  let nOr := fun (C : PEqualNP.CircuitLowerBounds.Circuit) =>
    (C.gates.filter (fun g => match g.op with
      | .or => g.inputs.length == 2
      | _ => false)).length
  (∃ C, realizes C ∧ PEqualNP.NotBracket.notCount C = 0 ∧ C.size = 3*m-2) ∧
  ∀ C, realizes C → PEqualNP.NotBracket.notCount C ≤ 1 →
    2*m-1 ≤ nAnd C ∧ m-1 ≤ nOr C ∧
    3*m-2 + PEqualNP.NotBracket.notCount C ≤ C.size) := by
  intro m hm
  dsimp only
  refine ⟨PEqualNP.Outside.L_lib_1552_aux.Upper1552.upper_witness m hm, ?_⟩
  intro C hReal hCount
  obtain ⟨hFan, hRB, p, q, hFits⟩ := hReal
  exact PEqualNP.Outside.L_lib_1552_aux.Combine1552.lower_of_unique_not m hm C hFan hRB p q
    (fun x y => (hFits x y).1) (fun x y => (hFits x y).2) hCount
