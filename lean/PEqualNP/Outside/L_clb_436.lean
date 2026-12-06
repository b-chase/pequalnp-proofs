import Mathlib

theorem PEqualNP.Outside.L_clb_436 :
    ∀ d e : ℕ, 3 ≤ d →
      16 * (4 * d * ((2 * d - 1) * (4 * d - 3)) + 2 * (3 * d * (e + 1)) + Nat.sqrt e * (Nat.sqrt e - 1)) *
          Nat.sqrt e ^ 4 * (e + 1) ^ 2 ≤
        16 * (4 * d * ((2 * d - 1) * (4 * d - 3)) + 6 * d + 1) * (e + 1) ^ 5 := by
  intro d e _hd
  set P := 4 * d * ((2 * d - 1) * (4 * d - 3))
  have hs2 : Nat.sqrt e ^ 2 ≤ e + 1 := by
    have h := Nat.sqrt_le e
    linarith [sq (Nat.sqrt e)]
  have hs4 : Nat.sqrt e ^ 4 ≤ (e + 1) ^ 2 := by
    calc Nat.sqrt e ^ 4 = (Nat.sqrt e ^ 2) ^ 2 := by ring
      _ ≤ (e + 1) ^ 2 := Nat.pow_le_pow_left hs2 2
  have hterm : Nat.sqrt e * (Nat.sqrt e - 1) ≤ e + 1 := by
    calc Nat.sqrt e * (Nat.sqrt e - 1)
        ≤ Nat.sqrt e * Nat.sqrt e := Nat.mul_le_mul_left _ (Nat.sub_le _ _)
      _ ≤ e + 1 := by linarith [Nat.sqrt_le e]
  have hP : P ≤ P * (e + 1) := Nat.le_mul_of_pos_right P (Nat.succ_pos e)
  have hbr : P + 2 * (3 * d * (e + 1)) + Nat.sqrt e * (Nat.sqrt e - 1) ≤ (P + 6 * d + 1) * (e + 1) := by
    linarith
  have h1 : 16 * (P + 2 * (3 * d * (e + 1)) + Nat.sqrt e * (Nat.sqrt e - 1)) * Nat.sqrt e ^ 4 ≤
      16 * ((P + 6 * d + 1) * (e + 1)) * (e + 1) ^ 2 := by
    exact Nat.mul_le_mul (Nat.mul_le_mul_left 16 hbr) hs4
  have h2 := Nat.mul_le_mul_right ((e + 1) ^ 2) h1
  calc 16 * (P + 2 * (3 * d * (e + 1)) + Nat.sqrt e * (Nat.sqrt e - 1)) * Nat.sqrt e ^ 4 * (e + 1) ^ 2
      ≤ 16 * ((P + 6 * d + 1) * (e + 1)) * (e + 1) ^ 2 * (e + 1) ^ 2 := h2
    _ = 16 * (P + 6 * d + 1) * (e + 1) ^ 5 := by ring
