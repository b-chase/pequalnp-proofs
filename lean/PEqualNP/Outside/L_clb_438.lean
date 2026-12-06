import Mathlib

theorem PEqualNP.Outside.L_clb_438 :
    ∀ q A : ℕ, 0 < A → 4 * A ^ 2 ≤ q → Nat.sqrt q ≤ q / A := by
  intro q A hA hq
  rw [Nat.le_div_iff_mul_le hA]
  have hs : Nat.sqrt q * Nat.sqrt q ≤ q := Nat.sqrt_le q
  have hA2 : A * A ≤ q := by nlinarith
  have hmul : (Nat.sqrt q * A) * (Nat.sqrt q * A) ≤ q * q := by
    calc (Nat.sqrt q * A) * (Nat.sqrt q * A)
        = (Nat.sqrt q * Nat.sqrt q) * (A * A) := by ring
      _ ≤ q * q := Nat.mul_le_mul hs hA2
  nlinarith
