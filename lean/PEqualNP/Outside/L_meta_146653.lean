import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_146653 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (1085089346639364867 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6) := by
  refine ⟨⟨[⟨.not, [2]⟩, ⟨.or, [1, 4]⟩, ⟨.and, [5, 4]⟩, ⟨.not, [7]⟩, ⟨.or, [8, 9]⟩, ⟨.and, [6, 10]⟩], 11⟩, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo]
  · decide +kernel
  · decide +kernel
