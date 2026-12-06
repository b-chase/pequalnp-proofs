import Mathlib

namespace PEqualNP.Outside.L_clb_437

lemma poly_le_two_pow : ∀ m : ℕ, 100 ≤ m → (2 * m + 1) ^ 10 ≤ 2 ^ m := by
  intro m hm
  induction m, hm using Nat.le_induction with
  | base => norm_num
  | succ k hk ih =>
    have hstep : (2 * (k + 1) + 1) ^ 10 ≤ 2 * (2 * k + 1) ^ 10 := by
      have h1 : 201 * (2 * (k + 1) + 1) ≤ 203 * (2 * k + 1) := by omega
      have h2 : (201 * (2 * (k + 1) + 1)) ^ 10 ≤ (203 * (2 * k + 1)) ^ 10 :=
        Nat.pow_le_pow_left h1 10
      rw [mul_pow, mul_pow] at h2
      have h3 : 203 ^ 10 ≤ 2 * 201 ^ 10 := by norm_num
      have h4 : 201 ^ 10 * (2 * (k + 1) + 1) ^ 10 ≤ 2 * 201 ^ 10 * (2 * k + 1) ^ 10 :=
        le_trans h2 (Nat.mul_le_mul_right _ h3)
      have hpos : 0 < 201 ^ 10 := by norm_num
      nlinarith
    calc (2 * (k + 1) + 1) ^ 10
        ≤ 2 * (2 * k + 1) ^ 10 := hstep
      _ ≤ 2 * 2 ^ k := Nat.mul_le_mul_left 2 ih
      _ = 2 ^ (k + 1) := by ring

end PEqualNP.Outside.L_clb_437

open PEqualNP.Outside.L_clb_437

theorem PEqualNP.Outside.L_clb_437 :
    ∀ B : ℕ, ∃ e0 : ℕ, ∀ q : ℕ, e0 ≤ Nat.log 2 q → 4 * (16 * B * (Nat.log 2 q + 1) ^ 5) ^ 2 ≤ q := by
  intro B
  refine ⟨max 200 (2 * (1024 * B ^ 2)), ?_⟩
  intro q hq
  set k := Nat.log 2 q
  have hk200 : 200 ≤ k := le_trans (le_max_left _ _) hq
  have hkB : 2 * (1024 * B ^ 2) ≤ k := le_trans (le_max_right _ _) hq
  have hq0 : q ≠ 0 := by
    intro h0
    subst h0
    simp [k] at hk200
  have hpow : 2 ^ k ≤ q := Nat.pow_log_le_self 2 hq0
  set m := k / 2
  have hm100 : 100 ≤ m := by omega
  have hmB : 1024 * B ^ 2 ≤ m := by omega
  have hBpow : 1024 * B ^ 2 ≤ 2 ^ m := le_trans hmB (Nat.lt_two_pow_self.le)
  have hk_le : k + 1 ≤ 2 * (k - m) + 1 := by omega
  have hpoly : (k + 1) ^ 10 ≤ 2 ^ (k - m) := by
    calc (k + 1) ^ 10
        ≤ (2 * (k - m) + 1) ^ 10 := Nat.pow_le_pow_left hk_le 10
      _ ≤ 2 ^ (k - m) := poly_le_two_pow (k - m) (by omega)
  have hprod : 1024 * B ^ 2 * (k + 1) ^ 10 ≤ 2 ^ k := by
    calc 1024 * B ^ 2 * (k + 1) ^ 10
        ≤ 2 ^ m * 2 ^ (k - m) := Nat.mul_le_mul hBpow hpoly
      _ = 2 ^ (m + (k - m)) := (pow_add 2 m (k - m)).symm
      _ = 2 ^ k := by congr 1; omega
  calc 4 * (16 * B * (k + 1) ^ 5) ^ 2
      = 1024 * B ^ 2 * (k + 1) ^ 10 := by ring
    _ ≤ 2 ^ k := hprod
    _ ≤ q := hpow
