import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_146845 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18446739383605263291 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6) := by
  refine ⟨⟨[⟨.and, [3, 2]⟩, ⟨.not, [1]⟩, ⟨.or, [4, 0]⟩, ⟨.or, [6, 7]⟩, ⟨.or, [8, 9]⟩], 10⟩, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo]
  · decide +kernel
  · decide +kernel
