import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_147076 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (12297848440674582527 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6) := by
  refine ⟨⟨[⟨.and, [3, 1]⟩, ⟨.or, [6, 4]⟩, ⟨.and, [7, 5]⟩, ⟨.not, [8]⟩, ⟨.or, [0, 9]⟩], 10⟩, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo]
  · decide +kernel
  · decide +kernel
