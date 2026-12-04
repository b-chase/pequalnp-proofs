import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_141552 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (17294086799517347920 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 4) := by
  refine ⟨⟨[⟨.or, [4, 0]⟩, ⟨.not, [6]⟩, ⟨.or, [3, 7]⟩, ⟨.and, [8, 2]⟩], 9⟩, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo]
  · decide +kernel
  · decide +kernel
