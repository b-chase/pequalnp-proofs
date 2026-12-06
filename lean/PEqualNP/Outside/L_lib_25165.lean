import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_25165

lemma tri_mono {a b : ℕ} (h : a ≤ b) : a * (a - 1) / 2 ≤ b * (b - 1) / 2 :=
  Nat.div_le_div_right (Nat.mul_le_mul h (Nat.sub_le_sub_right h 1))

lemma pairIdx_lt_iff {p u v : ℕ} (hne : u ≠ v) :
    PEqualNP.UniformTemplate.pairIdx u v < p * (p - 1) / 2 ↔ u < p ∧ v < p := by
  unfold PEqualNP.UniformTemplate.pairIdx
  dsimp only
  have hlohi : min u v < max u v := by
    rcases lt_or_gt_of_ne hne with h | h
    · simp [min_eq_left h.le, max_eq_right h.le, h]
    · simp [min_eq_right h.le, max_eq_left h.le, h]
  have hmax : u < p ∧ v < p ↔ max u v < p := by
    simp [max_lt_iff]
  rw [hmax]
  set lo := min u v
  set hi := max u v
  constructor
  · intro hlt
    by_contra hge
    have hphi : p ≤ hi := le_of_not_gt hge
    have htri := tri_mono hphi
    omega
  · intro hhip
    have hstep : hi * (hi - 1) / 2 + hi = (hi + 1) * hi / 2 := by
      have hhi1 : 1 ≤ hi := by omega
      obtain ⟨m, hm⟩ : ∃ m, hi = m + 1 := ⟨hi - 1, by omega⟩
      rw [hm]
      simp only [Nat.add_sub_cancel]
      have heven : 2 ∣ (m + 1) * m := by
        rcases Nat.even_or_odd m with ⟨k, rfl⟩ | ⟨k, rfl⟩
        · exact ⟨(k + k + 1) * k, by ring⟩
        · exact ⟨(k + 1) * (2 * k + 1), by ring⟩
      rcases heven with ⟨q, hq⟩
      have h1 : (m + 1) * m / 2 = q := by omega
      have h2 : (m + 1 + 1) * (m + 1) = 2 * (q + (m + 1)) := by linarith
      omega
    have htri : (hi + 1) * hi / 2 ≤ p * (p - 1) / 2 := by
      simpa [Nat.add_sub_cancel] using tri_mono hhip
    omega

end PEqualNP.Outside.L_lib_25165

open PEqualNP.Outside.L_lib_25165

theorem PEqualNP.Outside.L_lib_25165 :
    ∀ (p u v : ℕ), PEqualNP.UniformTemplate.adj (2 ^ (p * (p - 1) / 2) - 1) u v = true ↔ (u ≠ v ∧ u < p ∧ v < p) := by
  intro p u v
  unfold PEqualNP.UniformTemplate.adj
  simp only [Bool.and_eq_true, bne_iff_ne, ne_eq, Nat.testBit_two_pow_sub_one, decide_eq_true_eq]
  constructor
  · rintro ⟨hne, hlt⟩
    exact ⟨hne, (pairIdx_lt_iff hne).mp hlt⟩
  · rintro ⟨hne, hu, hv⟩
    exact ⟨hne, (pairIdx_lt_iff hne).mpr ⟨hu, hv⟩⟩
