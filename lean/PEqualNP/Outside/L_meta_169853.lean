import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_169853 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (3526371494989983984 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6) := by
  refine ⟨⟨[⟨.not, [3]⟩, ⟨.and, [6, 4]⟩, ⟨.and, [1, 5]⟩, ⟨.not, [8]⟩, ⟨.or, [9, 7]⟩, ⟨.and, [2, 10]⟩], 11⟩, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo]
  · decide +kernel
  · decide +kernel
