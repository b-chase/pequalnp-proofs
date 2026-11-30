import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_99137_aux

def wit : PEqualNP.CircuitLowerBounds.Circuit :=
  ⟨[⟨PEqualNP.CircuitLowerBounds.GateOp.and, [2, 4]⟩,
    ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [3, 5]⟩,
    ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [4, 5]⟩,
    ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [0, 6]⟩,
    ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [7, 8]⟩,
    ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [9, 10]⟩,
    ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [1, 4]⟩,
    ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [1, 6]⟩,
    ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [3, 13]⟩,
    ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [0, 14]⟩,
    ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [11, 12]⟩,
    ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [11, 15]⟩,
    ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [14, 16]⟩,
    ⟨PEqualNP.CircuitLowerBounds.GateOp.not, [18]⟩], 19⟩

end PEqualNP.Outside.L_meta_99137_aux

theorem PEqualNP.Outside.L_meta_99137 :
    (∃ C : PEqualNP.CircuitLowerBounds.Circuit,
      PEqualNP.MetaComplexity.FanInTwo C ∧ C.size ≤ 14 ∧
        (∀ (k : ℕ) (g : PEqualNP.CircuitLowerBounds.Gate),
          C.gates[k]? = some g → ∀ a ∈ g.inputs, a < 6 + k) ∧
        ∃ i j : ℕ, i < 6 + C.size ∧ j < 6 + C.size ∧
          (∀ x : Fin 6 → Bool, (C.wires (List.ofFn x)).getD i false
            = (1095268250623 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) ∧
          (∀ x : Fin 6 → Bool, (C.wires (List.ofFn x)).getD j false
            = (18446742977027016704 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x))) := by
  refine ⟨PEqualNP.Outside.L_meta_99137_aux.wit, ?_, ?_, ?_, ?_⟩
  · intro g hg
    simp only [PEqualNP.Outside.L_meta_99137_aux.wit, List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
  · decide
  · intro k g hk
    rw [List.getElem?_eq_some_iff] at hk
    obtain ⟨hlk, hk2⟩ := hk
    have hlk14 : k < 14 := hlk
    interval_cases k
    all_goals subst g
    all_goals decide +revert
  · refine ⟨19, 17, by decide, by decide, ?_, ?_⟩
    · decide +kernel
    · decide +kernel
