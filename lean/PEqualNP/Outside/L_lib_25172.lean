import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_25172

lemma testBit_maskOf_aux (p : ℕ → Bool) :
    ∀ (l : List ℕ) (acc t : ℕ),
      Nat.testBit (l.foldl (fun a x => if p x then a ||| (1 <<< x) else a) acc) t =
      (Nat.testBit acc t || (t ∈ l && p t)) := by
  intro l
  induction l with
  | nil => intro acc t; simp
  | cons x xs ih =>
    intro acc t
    simp only [List.foldl_cons, ih, List.mem_cons]
    by_cases hpx : p x = true
    · simp only [hpx, ↓reduceIte, Nat.testBit_or, Nat.testBit_shiftLeft]
      by_cases hxt : t = x
      · subst hxt; simp [hpx]
      · have h0 : (decide (x ≤ t) && Nat.testBit 1 (t - x)) = false := by
          by_cases hle : x ≤ t
          · have hpos : t - x ≠ 0 := by omega
            have htb : Nat.testBit 1 (t - x) = false := by
              rw [Bool.eq_false_iff]
              intro h1
              exact hpos (Nat.testBit_one_eq_true_iff_self_eq_zero.mp h1)
            simp [hle, htb]
          · simp [hle]
        simp [h0, hxt]
    · simp only [Bool.not_eq_true] at hpx
      simp only [hpx, Bool.false_eq_true, ↓reduceIte]
      by_cases hxt : t = x
      · subst hxt; simp [hpx]
      · simp [hxt]

lemma testBit_maskOf {N t : ℕ} (p : ℕ → Bool) (ht : t < N) :
    Nat.testBit (PEqualNP.UniformTemplate.maskOf N p) t = p t := by
  unfold PEqualNP.UniformTemplate.maskOf
  rw [testBit_maskOf_aux]
  simp [List.mem_range, ht]

lemma setDig1_props {n r t v : ℕ} (hr : 2 ≤ r) (hn : 1 ≤ n) (ht : t < n ^ r) (hv : v < n) :
    PEqualNP.UniformTemplate.setDig n t 1 v < n ^ r ∧
    PEqualNP.UniformTemplate.dig n (PEqualNP.UniformTemplate.setDig n t 1 v) 1 = v ∧
    PEqualNP.UniformTemplate.dig n (PEqualNP.UniformTemplate.setDig n t 1 v) 2 =
      PEqualNP.UniformTemplate.dig n t 2 := by
  have hn0 : 0 < n := by omega
  have h1 : PEqualNP.UniformTemplate.setDig n t 1 v = t / n * n + v := by
    unfold PEqualNP.UniformTemplate.setDig PEqualNP.UniformTemplate.dig
    simp only [Nat.sub_self, pow_zero, Nat.div_one, mul_one]
    have hdm := Nat.div_add_mod t n
    have hmul : n * (t / n) = t / n * n := mul_comm n (t / n)
    omega
  refine ⟨?_, ?_, ?_⟩
  · rw [h1]
    have hpow : n ^ r = n ^ (r - 1) * n := by
      rw [← pow_succ]; congr 1; omega
    have hdiv : t / n < n ^ (r - 1) := by
      rw [Nat.div_lt_iff_lt_mul hn0, ← hpow]; exact ht
    rw [hpow]
    have : (t / n + 1) * n ≤ n ^ (r - 1) * n := Nat.mul_le_mul_right n hdiv
    nlinarith
  · rw [h1]
    unfold PEqualNP.UniformTemplate.dig
    simp only [Nat.sub_self, pow_zero, Nat.div_one]
    rw [mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt hv]
  · rw [h1]
    unfold PEqualNP.UniformTemplate.dig
    simp only [show (2 : ℕ) - 1 = 1 by rfl, pow_one]
    rw [mul_comm, Nat.mul_add_div hn0, Nat.div_eq_of_lt hv, add_zero]

end PEqualNP.Outside.L_lib_25172

open PEqualNP.Outside.L_lib_25172

theorem PEqualNP.Outside.L_lib_25172 :
    ∀ (r n m : ℕ) (prv : List ℕ) (p : ℕ → Bool), 2 ≤ r → 1 ≤ n →
      let T : List PEqualNP.UniformTemplate.Rule := [PEqualNP.UniformTemplate.Rule.prev 1, PEqualNP.UniformTemplate.Rule.eq 1 2, PEqualNP.UniformTemplate.Rule.and 1 2, PEqualNP.UniformTemplate.Rule.ex 1 3]
      let c : List ℕ := PEqualNP.UniformTemplate.round n r m T prv
      (∀ t : ℕ, t < n ^ r → (Nat.testBit (PEqualNP.UniformTemplate.getRel prv 1) t = true ↔ p (PEqualNP.UniformTemplate.dig n t 1) = true)) →
      ∀ t : ℕ, t < n ^ r →
        (Nat.testBit (PEqualNP.UniformTemplate.getRel c 4) t = true ↔ p (PEqualNP.UniformTemplate.dig n t 2) = true) := by
  intro r n m prv p hr hn T c hprv t ht
  have hc4 : PEqualNP.UniformTemplate.getRel c 4 =
      PEqualNP.UniformTemplate.maskOf (n ^ r) fun u =>
        (List.range n).any fun v =>
          Nat.testBit
            (PEqualNP.UniformTemplate.getRel prv 1 &&&
              PEqualNP.UniformTemplate.maskOf (n ^ r) fun x =>
                PEqualNP.UniformTemplate.dig n x 1 == PEqualNP.UniformTemplate.dig n x 2)
            (PEqualNP.UniformTemplate.setDig n u 1 v) := by
    simp [c, T, PEqualNP.UniformTemplate.round, PEqualNP.UniformTemplate.evalRule, PEqualNP.UniformTemplate.getRel]
  rw [hc4, testBit_maskOf _ ht]
  simp only [List.any_eq_true, List.mem_range, Nat.testBit_and, Bool.and_eq_true]
  constructor
  · rintro ⟨v, hv, h1, h2⟩
    obtain ⟨hlt, hd1, hd2⟩ := setDig1_props hr hn ht hv
    rw [testBit_maskOf _ hlt, beq_iff_eq, hd1, hd2] at h2
    rw [hprv _ hlt, hd1, h2] at h1
    exact h1
  · intro hp
    set v := PEqualNP.UniformTemplate.dig n t 2
    have hv : v < n := Nat.mod_lt _ (by omega)
    obtain ⟨hlt, hd1, hd2⟩ := setDig1_props hr hn ht hv
    refine ⟨v, hv, ?_, ?_⟩
    · rw [hprv _ hlt, hd1]; exact hp
    · rw [testBit_maskOf _ hlt, beq_iff_eq, hd1, hd2]
