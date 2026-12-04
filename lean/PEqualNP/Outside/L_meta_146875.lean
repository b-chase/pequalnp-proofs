import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_146875 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (6872492341477728095 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6) := by
  refine ⟨⟨[⟨.and, [2, 0]⟩, ⟨.and, [3, 5]⟩, ⟨.not, [4]⟩, ⟨.not, [6]⟩, ⟨.and, [8, 7]⟩, ⟨.or, [10, 9]⟩], 11⟩, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo]
  · decide +kernel
  · decide +kernel
