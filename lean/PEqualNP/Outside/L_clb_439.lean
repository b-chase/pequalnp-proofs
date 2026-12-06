import Mathlib

theorem PEqualNP.Outside.L_clb_439 :
    ∀ d c q : ℕ, 3 ≤ d → 2 * d * (c + 1) + 2 ≤ Nat.sqrt (Nat.log 2 q) →
      (q ^ d) ^ c + ((2 * d - 3) * Nat.log 2 q - 1) + 3 < Nat.sqrt q ^ Nat.sqrt (Nat.log 2 q) := by
  intro d c q hd hs
  set L := Nat.log 2 q
  set s := Nat.sqrt L
  have hs8 : 8 ≤ s := by nlinarith
  have hL64 : 64 ≤ L := by
    have := Nat.sqrt_le L
    nlinarith
  have hq0 : q ≠ 0 := by
    intro h0
    subst h0
    simp [L] at hL64
  have hpowL : 2 ^ L ≤ q := Nat.pow_log_le_self 2 hq0
  have hq_lt : q < 2 ^ (L + 1) := Nat.lt_pow_succ_log_self (by decide) q
  have hsqrt_ge : 2 ^ (L / 2) ≤ Nat.sqrt q := by
    rw [Nat.le_sqrt]
    calc 2 ^ (L / 2) * 2 ^ (L / 2) = 2 ^ (L / 2 + L / 2) := (pow_add 2 _ _).symm
      _ ≤ 2 ^ L := Nat.pow_le_pow_right (by decide) (by omega)
      _ ≤ q := hpowL
  have hRHS : 2 ^ ((L / 2) * s) ≤ Nat.sqrt q ^ s := by
    calc 2 ^ ((L / 2) * s) = (2 ^ (L / 2)) ^ s := pow_mul 2 (L / 2) s
      _ ≤ Nat.sqrt q ^ s := Nat.pow_le_pow_left hsqrt_ge s
  have hdc_le_s : 2 * d * c ≤ s := by nlinarith
  have hs_le_L : s ≤ L := Nat.sqrt_le_self L
  have h2dc_le_L : 2 * d * c ≤ L := le_trans hdc_le_s hs_le_L
  have hL_half : L - 1 ≤ 2 * (L / 2) := by omega
  have hexp1 : (L + 1) * (d * c) + 2 ≤ (L / 2) * s := by
    have h1 : (L / 2) * (2 * d * (c + 1) + 2) ≤ (L / 2) * s := Nat.mul_le_mul_left _ hs
    have h2 : (L / 2) * (2 * d * (c + 1) + 2) = (2 * (L / 2)) * (d * c + d + 1) := by ring
    have h3 : (L - 1) * (d * c + d + 1) ≤ (2 * (L / 2)) * (d * c + d + 1) :=
      Nat.mul_le_mul_right _ hL_half
    have h4 : (L + 1) * (d * c) + 2 ≤ (L - 1) * (d * c + d + 1) := by
      zify [show 1 ≤ L by omega]
      nlinarith
    omega
  have hterm1 : (q ^ d) ^ c ≤ 2 ^ ((L + 1) * (d * c)) := by
    calc (q ^ d) ^ c = q ^ (d * c) := (pow_mul q d c).symm
      _ ≤ (2 ^ (L + 1)) ^ (d * c) := Nat.pow_le_pow_left hq_lt.le _
      _ = 2 ^ ((L + 1) * (d * c)) := (pow_mul 2 (L + 1) (d * c)).symm
  have hterm1_half : (q ^ d) ^ c < 2 ^ ((L / 2) * s - 1) := by
    have hlt : (L + 1) * (d * c) < (L / 2) * s - 1 := by omega
    exact lt_of_le_of_lt hterm1 (Nat.pow_lt_pow_right (by decide) hlt)
  have hterm2 : ((2 * d - 3) * L - 1) + 3 ≤ 2 ^ ((L / 2) * s - 1) := by
    have h2d_s : 2 * d ≤ s := by nlinarith
    have h2d : 2 * d - 3 ≤ L := le_trans (by omega : 2 * d - 3 ≤ s) hs_le_L
    have hLL : ((2 * d - 3) * L - 1) + 3 ≤ L * L + 3 := by
      have := Nat.mul_le_mul_right L h2d
      omega
    have hL2 : L ≤ 2 ^ L := Nat.lt_two_pow_self.le
    have hLL2 : L * L + 3 ≤ 2 ^ (2 * L + 1) := by
      have h1 : L * L ≤ 2 ^ L * 2 ^ L := Nat.mul_le_mul hL2 hL2
      have h2 : 2 ^ L * 2 ^ L = 2 ^ (2 * L) := by rw [← pow_add]; congr 1; omega
      have h3 : 3 ≤ 2 ^ (2 * L) := by
        calc 3 ≤ 2 ^ 2 := by decide
          _ ≤ 2 ^ (2 * L) := Nat.pow_le_pow_right (by decide) (by omega)
      have h4 : 2 ^ (2 * L) + 2 ^ (2 * L) = 2 ^ (2 * L + 1) := by
        rw [pow_succ]; ring
      omega
    have hexp2 : 2 * L + 1 ≤ (L / 2) * s - 1 := by
      have : 8 ≤ s := hs8
      have : (L / 2) * 8 ≤ (L / 2) * s := Nat.mul_le_mul_left _ hs8
      omega
    exact le_trans (le_trans hLL hLL2) (Nat.pow_le_pow_right (by decide) hexp2)
  have hsum : 2 ^ ((L / 2) * s - 1) + 2 ^ ((L / 2) * s - 1) = 2 ^ ((L / 2) * s) := by
    have hpos : 1 ≤ (L / 2) * s := by
      have : 32 ≤ L / 2 := by omega
      nlinarith
    calc 2 ^ ((L / 2) * s - 1) + 2 ^ ((L / 2) * s - 1)
        = 2 ^ ((L / 2) * s - 1) * 2 := by ring
      _ = 2 ^ ((L / 2) * s - 1 + 1) := (pow_succ 2 _).symm
      _ = 2 ^ ((L / 2) * s) := by congr 1; omega
  omega
