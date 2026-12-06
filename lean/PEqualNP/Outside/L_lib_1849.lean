import Mathlib
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Data.Rat.BigOperators
import Mathlib.Data.Rat.Cast.Order
import PEqualNP.Defs

                                                                     
namespace PEqualNP.Outside.L_lib_1849_aux

open scoped BigOperators

noncomputable section

variable {Ω : Type*} [Fintype Ω]

                                                                         
def interpWeight (c : Ω → ℝ) (n : Ω → ℕ) (x : ℝ) (a : Ω) : ℝ := c a * x ^ n a

def interpSum (W f : Ω → ℝ) : ℝ := ∑ a, W a * f a

def interpZ (W : Ω → ℝ) : ℝ := ∑ a, W a

def interpE (W f : Ω → ℝ) : ℝ := interpSum W f / interpZ W

def interpVar (W f : Ω → ℝ) : ℝ := interpE W (fun a => f a ^ 2) - interpE W f ^ 2

theorem interpZ_pos [Nonempty Ω] {W : Ω → ℝ} (h : ∀ a, 0 < W a) :
    0 < interpZ W := by
  classical
  unfold interpZ
  exact Finset.sum_pos (fun a _ => h a) Finset.univ_nonempty

theorem interpE_scale (W f : Ω → ℝ) {c : ℝ} (hc : c ≠ 0) :
    interpE (fun a => c * W a) f = interpE W f := by
  classical
  have H : (∑ a, c * W a * f a) = c * ∑ a, W a * f a := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl (fun a _ => mul_assoc _ _ _)
  rw [interpE, interpE, interpSum, interpSum, interpZ, interpZ, H, ← Finset.mul_sum]
  by_cases hz : (∑ a, W a) = 0
  · simp [hz]
  · field_simp

theorem interpWeight_hasDerivAt (c : Ω → ℝ) (n : Ω → ℕ) (a : Ω)
    {x : ℝ} (hx : 0 < x) :
    HasDerivAt (fun y => interpWeight c n y a) ((n a : ℝ) * interpWeight c n x a / x) x := by
  have h := ((hasDerivAt_id' x).fun_pow (n a)).const_mul (c a)
  unfold interpWeight
  rw [mul_one] at h
  convert h using 1
  cases hn : n a with
  | zero => simp
  | succ k =>
    simp only [Nat.succ_sub_one, pow_succ]
    field_simp [hx.ne'] <;> ring

theorem interpSum_hasDerivAt (c : Ω → ℝ) (n : Ω → ℕ) (f : Ω → ℝ)
    {x : ℝ} (hx : 0 < x) :
    HasDerivAt (fun y => interpSum (interpWeight c n y) f)
      (interpSum (interpWeight c n x) (fun a => (n a : ℝ) * f a) / x) x := by
  classical
  dsimp only [interpSum]
  have hh : HasDerivAt (fun y => ∑ a, interpWeight c n y a * f a)
      (∑ a, (((n a : ℝ) * interpWeight c n x a) / x) * f a) x :=
    HasDerivAt.fun_sum (fun a _ => (interpWeight_hasDerivAt c n a hx).mul_const (f a))
  convert hh using 1
  simp only [div_eq_mul_inv, Finset.sum_mul]
  exact Finset.sum_congr rfl (fun a _ => by ring)

theorem interpE_hasDerivAt [Nonempty Ω] (c : Ω → ℝ) (n : Ω → ℕ) (f : Ω → ℝ)
    (hc : ∀ a, 0 < c a) (k : ℝ) (hk : ∀ a, (n a : ℝ) = f a + k)
    {x : ℝ} (hx : 0 < x) :
    HasDerivAt (fun y => interpE (interpWeight c n y) f)
      (interpVar (interpWeight c n x) f / x) x := by
  classical
  have hpos : ∀ a, 0 < interpWeight c n x a := fun a =>
    mul_pos (hc a) (pow_pos hx _)
  let W := interpWeight c n x
  have hz : interpZ W ≠ 0 := (interpZ_pos hpos).ne'
  have hd : HasDerivAt (fun y => interpZ (interpWeight c n y))
      (interpSum W (fun a => (n a : ℝ)) / x) x := by
    simpa only [interpSum, interpZ, mul_one] using interpSum_hasDerivAt c n (fun _ => 1) hx
  have hq := (interpSum_hasDerivAt c n f hx).fun_div hd hz
  have eq1 : interpSum W (fun a => (n a : ℝ) * f a) =
      interpSum W (fun a => f a ^ 2) + k * interpSum W f := by
    simp only [interpSum, Finset.mul_sum, ← Finset.sum_add_distrib, hk]
    exact Finset.sum_congr rfl (fun a _ => by ring)
  have eq0 : interpSum W (fun a => (n a : ℝ)) = interpSum W f + k * interpZ W := by
    simp only [interpSum, interpZ, Finset.mul_sum, ← Finset.sum_add_distrib, hk]
    exact Finset.sum_congr rfl (fun a _ => by ring)
  change HasDerivAt (fun y => interpE (interpWeight c n y) f)
    ((interpSum W (fun a => (n a : ℝ) * f a) / x * interpZ W -
      interpSum W f * (interpSum W (fun a => (n a : ℝ)) / x)) / interpZ W ^ 2) x at hq
  rw [eq1, eq0] at hq
  convert hq using 1
  change (interpE W (fun a => f a ^ 2) - interpE W f ^ 2) / x = _
  simp only [interpE]
  field_simp
  <;> ring

theorem interpE_endpoint [Nonempty Ω] (c : Ω → ℝ) (n : Ω → ℕ) (f : Ω → ℝ)
    (hc : ∀ a, 0 < c a) (k : ℝ) (hk : ∀ a, (n a : ℝ) = f a + k)
    {L : ℝ} (hL : 0 ≤ L)
    (h : ∀ x ∈ Set.Ioo (1 : ℝ) 2, L ≤ interpVar (interpWeight c n x) f) :
    L / 2 ≤ interpE (interpWeight c n 2) f - interpE (interpWeight c n 1) f := by
  let F (x : ℝ) := interpE (interpWeight c n x) f
  let F' (x : ℝ) := interpVar (interpWeight c n x) f / x
  have hcont : ContinuousOn F (Set.Icc (1 : ℝ) 2) := by
    intro x hx
    have hx0 : 0 < x := lt_of_lt_of_le (by norm_num) hx.1
    exact (interpE_hasDerivAt c n f hc k hk hx0).continuousAt.continuousWithinAt
  have hderiv (x : ℝ) (hx : x ∈ Set.Ioo (1 : ℝ) 2) : HasDerivAt F (F' x) x :=
    interpE_hasDerivAt c n f hc k hk (lt_trans (by norm_num) hx.1)
  obtain ⟨x, hx, he⟩ := exists_hasDerivAt_eq_slope F F' (show (1 : ℝ) < 2 by norm_num) hcont hderiv
  have hx0 : 0 < x := lt_trans (by norm_num) hx.1
  have hineq : L / 2 ≤ F' x := by
    apply (le_div_iff₀ hx0).2
    calc
      L / 2 * x ≤ L / 2 * 2 := mul_le_mul_of_nonneg_left hx.2.le (by positivity)
      _ = L := by ring
      _ ≤ _ := h x hx
  rw [he] at hineq
  norm_num at hineq
  exact hineq

end
end PEqualNP.Outside.L_lib_1849_aux

namespace PEqualNP.Outside.L_lib_1849_aux

private theorem sum_bool_indicator {α : Type*} [DecidableEq α]
    (S : Finset α) (Q : α → Prop) [DecidablePred Q] :
    S.sum (fun e => if Q e then (1 : ℝ) else 0) = ((S.filter Q).card : ℝ) := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | @insert e S he ih =>
      by_cases hQ : Q e <;> simp [he, hQ, ih]

private theorem first_implies_second {α : Type*} [DecidableEq α]
    (H : Finset α) (D : ℕ) (gap : α → ℝ)
    (hgap : ∀ e ∈ H, gap e ≤ 1)
    (hfirst : (2 : ℝ) * (H.card : ℝ) ≤ (D : ℝ) * H.sum gap) :
    H.card ≤ D * (H.filter (fun e => 1 ≤ (D : ℝ) * gap e)).card := by
  classical
  let T := H.filter (fun e => 1 ≤ (D : ℝ) * gap e)
  have hpoint (e : α) (he : e ∈ H) :
      (D : ℝ) * gap e ≤ 1 + (D : ℝ) *
        (if 1 ≤ (D : ℝ) * gap e then (1 : ℝ) else 0) := by
    by_cases ht : (1 : ℝ) ≤ (D : ℝ) * gap e
    · have hd : (D : ℝ) * gap e ≤ (D : ℝ) := by
        simpa only [mul_one] using
          mul_le_mul_of_nonneg_left (hgap e he) (Nat.cast_nonneg D)
      simp [ht]
      linarith
    · have hd : (D : ℝ) * gap e < 1 := lt_of_not_ge ht
      simp [ht]
      linarith
  have hsum : (D : ℝ) * H.sum gap ≤
      (H.card : ℝ) + (D : ℝ) * (T.card : ℝ) := by
    rw [Finset.mul_sum]
    calc
      H.sum (fun e => (D : ℝ) * gap e) ≤
          H.sum (fun e => 1 + (D : ℝ) *
            (if 1 ≤ (D : ℝ) * gap e then (1 : ℝ) else 0)) :=
        Finset.sum_le_sum (fun e he => hpoint e he)
      _ = (H.card : ℝ) + (D : ℝ) * (T.card : ℝ) := by
        rw [Finset.sum_add_distrib, ← Finset.mul_sum]
        simp [sum_bool_indicator, T]
  have hreal : (H.card : ℝ) ≤ (D : ℝ) * (T.card : ℝ) := by
    linarith
  exact_mod_cast hreal

private theorem second_implies_third {α : Type*} [DecidableEq α]
    (M H E : Finset α) (D h : ℕ)
    (PF PG a : α → ℝ)
    (hHM : H ⊆ M) (_hEM : E ⊆ M)
    (hsecond : H.card ≤ D *
      (H.filter (fun e => 1 ≤ (D : ℝ) * |PF e - PG e|)).card)
    (hbadF : ((M \ E).filter
      (fun e => 1 ≤ (2 : ℝ) * (D : ℝ) * |a e - PF e|)).card ≤ h)
    (hbadG : ((M \ E).filter
      (fun e => 1 ≤ (2 : ℝ) * (D : ℝ) * |a e - PG e|)).card ≤ h) :
    H.card ≤ D * (2 * h + E.card) := by
  classical
  let T := H.filter (fun e => 1 ≤ (D : ℝ) * |PF e - PG e|)
  let badF := (M \ E).filter
    (fun e => 1 ≤ (2 : ℝ) * (D : ℝ) * |a e - PF e|)
  let badG := (M \ E).filter
    (fun e => 1 ≤ (2 : ℝ) * (D : ℝ) * |a e - PG e|)
  have hT : T ⊆ E ∪ (badF ∪ badG) := by
    intro e heT
    have heH : e ∈ H := (Finset.mem_filter.mp heT).1
    have heM : e ∈ M := hHM heH
    have heLarge : (1 : ℝ) ≤ (D : ℝ) * |PF e - PG e| :=
      (Finset.mem_filter.mp heT).2
    by_cases heE : e ∈ E
    · exact Finset.mem_union.mpr (Or.inl heE)
    have heME : e ∈ M \ E := Finset.mem_sdiff.mpr ⟨heM, heE⟩
    by_cases heF : e ∈ badF
    · exact Finset.mem_union.mpr
        (Or.inr (Finset.mem_union.mpr (Or.inl heF)))
    by_cases heG : e ∈ badG
    · exact Finset.mem_union.mpr
        (Or.inr (Finset.mem_union.mpr (Or.inr heG)))
    have hltF : (2 : ℝ) * (D : ℝ) * |a e - PF e| < 1 := by
      apply lt_of_not_ge
      intro hge
      exact heF (Finset.mem_filter.mpr ⟨heME, hge⟩)
    have hltG : (2 : ℝ) * (D : ℝ) * |a e - PG e| < 1 := by
      apply lt_of_not_ge
      intro hge
      exact heG (Finset.mem_filter.mpr ⟨heME, hge⟩)
    have htri : |PF e - PG e| ≤ |a e - PF e| + |a e - PG e| := by
      simpa only [abs_sub_comm (PF e) (a e)] using
        abs_sub_le (PF e) (a e) (PG e)
    have hscale : (D : ℝ) * |PF e - PG e| ≤
        (D : ℝ) * |a e - PF e| + (D : ℝ) * |a e - PG e| := by
      calc
        _ ≤ (D : ℝ) * (|a e - PF e| + |a e - PG e|) :=
          mul_le_mul_of_nonneg_left htri (Nat.cast_nonneg D)
        _ = _ := by ring
    exfalso
    nlinarith
  have hcard : T.card ≤ E.card + badF.card + badG.card := by
    have h1 := Finset.card_le_card hT
    have h2 := Finset.card_union_le E (badF ∪ badG)
    have h3 := Finset.card_union_le badF badG
    omega
  calc
    H.card ≤ D * T.card := hsecond
    _ ≤ D * (E.card + badF.card + badG.card) :=
      Nat.mul_le_mul_left D hcard
    _ ≤ D * (2 * h + E.card) := by
      have hF : badF.card ≤ h := hbadF
      have hG : badG.card ≤ h := hbadG
      exact Nat.mul_le_mul_left D (by omega)

end PEqualNP.Outside.L_lib_1849_aux

namespace PEqualNP.Outside.L_lib_1849_aux

private theorem sum_bool_indicator_rat {α : Type*} [DecidableEq α]
    (S : Finset α) (Q : α → Prop) [DecidablePred Q] :
    S.sum (fun e => if Q e then (1 : ℚ) else 0) = ((S.filter Q).card : ℚ) := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | @insert e S he ih =>
      by_cases hQ : Q e <;> simp [he, hQ, ih]

private theorem first_implies_second_rat {α : Type*} [DecidableEq α]
    (H : Finset α) (D : ℕ) (gap : α → ℚ)
    (hgap : ∀ e ∈ H, gap e ≤ 1)
    (hfirst : (2 : ℚ) * (H.card : ℚ) ≤ (D : ℚ) * H.sum gap) :
    H.card ≤ D * (H.filter (fun e => 1 ≤ (D : ℚ) * gap e)).card := by
  classical
  let T := H.filter (fun e => 1 ≤ (D : ℚ) * gap e)
  have hpoint (e : α) (he : e ∈ H) :
      (D : ℚ) * gap e ≤ 1 + (D : ℚ) *
        (if 1 ≤ (D : ℚ) * gap e then (1 : ℚ) else 0) := by
    by_cases ht : (1 : ℚ) ≤ (D : ℚ) * gap e
    · have hd : (D : ℚ) * gap e ≤ (D : ℚ) := by
        simpa only [mul_one] using
          mul_le_mul_of_nonneg_left (hgap e he) (Nat.cast_nonneg D)
      simp [ht]
      linarith
    · have hd : (D : ℚ) * gap e < 1 := lt_of_not_ge ht
      simp [ht]
      linarith
  have hsum : (D : ℚ) * H.sum gap ≤
      (H.card : ℚ) + (D : ℚ) * (T.card : ℚ) := by
    rw [Finset.mul_sum]
    calc
      H.sum (fun e => (D : ℚ) * gap e) ≤
          H.sum (fun e => 1 + (D : ℚ) *
            (if 1 ≤ (D : ℚ) * gap e then (1 : ℚ) else 0)) :=
        Finset.sum_le_sum (fun e he => hpoint e he)
      _ = (H.card : ℚ) + (D : ℚ) * (T.card : ℚ) := by
        rw [Finset.sum_add_distrib, ← Finset.mul_sum]
        simp [sum_bool_indicator_rat, T]
  have hreal : (H.card : ℚ) ≤ (D : ℚ) * (T.card : ℚ) := by
    linarith
  exact_mod_cast hreal

private theorem second_implies_third_rat {α : Type*} [DecidableEq α]
    (M H E : Finset α) (D h : ℕ)
    (PF PG a : α → ℚ)
    (hHM : H ⊆ M) (_hEM : E ⊆ M)
    (hsecond : H.card ≤ D *
      (H.filter (fun e => 1 ≤ (D : ℚ) * |PF e - PG e|)).card)
    (hbadF : ((M \ E).filter
      (fun e => 1 ≤ (2 : ℚ) * (D : ℚ) * |a e - PF e|)).card ≤ h)
    (hbadG : ((M \ E).filter
      (fun e => 1 ≤ (2 : ℚ) * (D : ℚ) * |a e - PG e|)).card ≤ h) :
    H.card ≤ D * (2 * h + E.card) := by
  classical
  let T := H.filter (fun e => 1 ≤ (D : ℚ) * |PF e - PG e|)
  let badF := (M \ E).filter
    (fun e => 1 ≤ (2 : ℚ) * (D : ℚ) * |a e - PF e|)
  let badG := (M \ E).filter
    (fun e => 1 ≤ (2 : ℚ) * (D : ℚ) * |a e - PG e|)
  have hT : T ⊆ E ∪ (badF ∪ badG) := by
    intro e heT
    have heH : e ∈ H := (Finset.mem_filter.mp heT).1
    have heM : e ∈ M := hHM heH
    have heLarge : (1 : ℚ) ≤ (D : ℚ) * |PF e - PG e| :=
      (Finset.mem_filter.mp heT).2
    by_cases heE : e ∈ E
    · exact Finset.mem_union.mpr (Or.inl heE)
    have heME : e ∈ M \ E := Finset.mem_sdiff.mpr ⟨heM, heE⟩
    by_cases heF : e ∈ badF
    · exact Finset.mem_union.mpr
        (Or.inr (Finset.mem_union.mpr (Or.inl heF)))
    by_cases heG : e ∈ badG
    · exact Finset.mem_union.mpr
        (Or.inr (Finset.mem_union.mpr (Or.inr heG)))
    have hltF : (2 : ℚ) * (D : ℚ) * |a e - PF e| < 1 := by
      apply lt_of_not_ge
      intro hge
      exact heF (Finset.mem_filter.mpr ⟨heME, hge⟩)
    have hltG : (2 : ℚ) * (D : ℚ) * |a e - PG e| < 1 := by
      apply lt_of_not_ge
      intro hge
      exact heG (Finset.mem_filter.mpr ⟨heME, hge⟩)
    have htri : |PF e - PG e| ≤ |a e - PF e| + |a e - PG e| := by
      simpa only [abs_sub_comm (PF e) (a e)] using
        abs_sub_le (PF e) (a e) (PG e)
    have hscale : (D : ℚ) * |PF e - PG e| ≤
        (D : ℚ) * |a e - PF e| + (D : ℚ) * |a e - PG e| := by
      calc
        _ ≤ (D : ℚ) * (|a e - PF e| + |a e - PG e|) :=
          mul_le_mul_of_nonneg_left htri (Nat.cast_nonneg D)
        _ = _ := by ring
    exfalso
    nlinarith
  have hcard : T.card ≤ E.card + badF.card + badG.card := by
    have h1 := Finset.card_le_card hT
    have h2 := Finset.card_union_le E (badF ∪ badG)
    have h3 := Finset.card_union_le badF badG
    omega
  calc
    H.card ≤ D * T.card := hsecond
    _ ≤ D * (E.card + badF.card + badG.card) :=
      Nat.mul_le_mul_left D hcard
    _ ≤ D * (2 * h + E.card) := by
      have hF : badF.card ≤ h := hbadF
      have hG : badG.card ≤ h := hbadG
      exact Nat.mul_le_mul_left D (by omega)

end PEqualNP.Outside.L_lib_1849_aux

                                                                                      
namespace PEqualNP.Outside.L_lib_1849_aux
open scoped BigOperators
noncomputable section
variable {Ω V : Type*} [Fintype Ω]

def lfMoment (W f : Ω → ℝ) : ℝ := ∑ a, W a * f a

def lfWeight (W : Ω → ℝ) (e : Ω ≃ Ω) (a : Ω) : ℝ := W (e a) / (W a + W (e a))

def lfDifference (f : Ω → ℝ) (e : Ω ≃ Ω) (a : Ω) : ℝ := f a - f (e a)

def lfScore (W f : Ω → ℝ) (e : Ω ≃ Ω) (a : Ω) : ℝ := lfWeight W e a * lfDifference f e a

private theorem lfM_add (W f g : Ω → ℝ) :
    lfMoment W (fun a => f a + g a) = lfMoment W f + lfMoment W g := by
  simp only [lfMoment, mul_add, Finset.sum_add_distrib]

private theorem lfM_sub (W f g : Ω → ℝ) :
    lfMoment W (fun a => f a - g a) = lfMoment W f - lfMoment W g := by
  simp only [lfMoment, mul_sub, Finset.sum_sub_distrib]

private theorem lfM_scale (W f : Ω → ℝ) (k : ℝ) :
    lfMoment W (fun a => k * f a) = k * lfMoment W f := by
  unfold lfMoment
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl (fun _ _ => by ring)

private theorem lfM_sum [Fintype V] (W : Ω → ℝ) (g : V → Ω → ℝ) :
    lfMoment W (fun a => ∑ v, g v a) = ∑ v, lfMoment W (g v) := by
  classical
  simp only [lfMoment, Finset.mul_sum]
  exact Finset.sum_comm

private theorem lfM_mono {W f g : Ω → ℝ} (hW : ∀ a, 0 ≤ W a) (h : ∀ a, f a ≤ g a) :
    lfMoment W f ≤ lfMoment W g := by
  exact Finset.sum_le_sum (fun a _ => mul_le_mul_of_nonneg_left (h a) (hW a))

private theorem lfM_nonneg {W f : Ω → ℝ} (hW : ∀ a, 0 ≤ W a) (hf : ∀ a, 0 ≤ f a) :
    0 ≤ lfMoment W f :=
  Finset.sum_nonneg (fun a _ => mul_nonneg (hW a) (hf a))

theorem lf_antisymmetric (W f : Ω → ℝ) (e : Ω ≃ Ω) (he : Function.Involutive e) (a : Ω) :
    W (e a) * lfScore W f e (e a) = -(W a * lfScore W f e a) := by
  unfold lfScore lfWeight lfDifference
  rw [he a, add_comm (W (e a)) (W a)]
  ring

theorem lf_orthogonal (W f g : Ω → ℝ) (e : Ω ≃ Ω) (he : Function.Involutive e)
    (hg : ∀ a, g (e a) = g a) : lfMoment W (fun a => lfScore W f e a * g a) = 0 := by
  classical
  let G (a : Ω) := W a * (lfScore W f e a * g a)
  have hs : (∑ a, G (e a)) = ∑ a, G a := e.sum_comp G
  have hav : (∑ a, G (e a)) = -(∑ a, G a) := by
    rw [← Finset.sum_neg_distrib]
    apply Finset.sum_congr rfl
    intro a _
    dsimp only [G]
    rw [← mul_assoc, hg a, lf_antisymmetric W f e he a]
    ring
  unfold lfMoment
  change (∑ a, G a) = 0
  linarith

theorem lf_moment_zero (W f : Ω → ℝ) (e : Ω ≃ Ω) (he : Function.Involutive e) :
    lfMoment W (lfScore W f e) = 0 := by
  simpa only [mul_one] using lf_orthogonal W f (fun _ => 1) e he (fun _ => rfl)

theorem lf_score_self (W f : Ω → ℝ) (e : Ω ≃ Ω) (he : Function.Involutive e)
    (hW : ∀ a, 0 < W a) :
    lfMoment W (fun a => f a * lfScore W f e a) =
      lfMoment W (fun a => lfScore W f e a ^ 2) := by
  have hinv (a : Ω) : f (e a) - lfScore W f e (e a) = f a - lfScore W f e a := by
    unfold lfScore lfDifference lfWeight
    rw [he a, add_comm (W (e a)) (W a)]
    have hp : W a + W (e a) ≠ 0 := (add_pos (hW a) (hW _)).ne'
    field_simp [hp] <;> ring
  have h := lf_orthogonal W f (fun a => f a - lfScore W f e a) e he hinv
  have hh : (fun a => lfScore W f e a * (f a - lfScore W f e a)) =
      (fun a => f a * lfScore W f e a - lfScore W f e a ^ 2) := by
    funext a; ring
  rw [hh, lfM_sub] at h
  linarith

theorem lf_score_energy (W f : Ω → ℝ) (e : Ω ≃ Ω) (he : Function.Involutive e)
    (hW : ∀ a, 0 < W a) :
    lfMoment W (fun a => lfScore W f e a ^ 2) =
      lfMoment W (fun a => lfWeight W e a * lfDifference f e a ^ 2) / 2 := by
  classical
  let G (a : Ω) := W a * (f a * lfScore W f e a)
  have h : lfMoment W (fun a => f (e a) * lfScore W f e a) =
      -lfMoment W (fun a => f a * lfScore W f e a) := by
    unfold lfMoment
    change (∑ a, W a * (f (e a) * lfScore W f e a)) = -(∑ a, G a)
    rw [← e.sum_comp G, ← Finset.sum_neg_distrib]
    apply Finset.sum_congr rfl
    intro a _
    dsimp only [G]
    rw [show W (e a) * (f (e a) * lfScore W f e (e a)) =
      f (e a) * (W (e a) * lfScore W f e (e a)) by ring,
      lf_antisymmetric W f e he a]
    ring
  have hh : (fun a => lfWeight W e a * lfDifference f e a ^ 2) =
      (fun a => f a * lfScore W f e a - f (e a) * lfScore W f e a) := by
    funext a; unfold lfScore lfDifference; ring
  rw [← lf_score_self W f e he hW, hh, lfM_sub, h]
  ring

theorem lf_weight_lower {W : Ω → ℝ} (hW : ∀ a, 0 < W a) (e : Ω ≃ Ω)
    {L : ℝ} (hL : 0 < L) (hcomp : ∀ a, (W a + W (e a)) / L ≤ W (e a)) (a : Ω) :
    1 / L ≤ lfWeight W e a := by
  apply (le_div_iff₀ (add_pos (hW a) (hW (e a)))).2
  simpa [div_eq_mul_inv, mul_comm] using hcomp a

theorem lf_mixed_lower (W f : Ω → ℝ) (e q : Ω ≃ Ω) (he : Function.Involutive e)
    (hq : Function.Involutive q) (hW : ∀ a, 0 < W a)
    {L : ℝ} (hL : 0 < L)
    (hcomp : ∀ (r : Ω ≃ Ω), r = e ∨ r = q → ∀ a, (W a + W (r a)) / L ≤ W (r a))
    (hmix : ∀ a, (lfDifference f e a - lfDifference f e (q a)) ^ 2 = 4) :
    lfMoment W (fun _ => 1) / L ^ 2 ≤ lfMoment W (fun a => lfScore W f e a ^ 2) := by
  classical
  let B (a : Ω) := lfDifference f e a ^ 2
  have hw (a : Ω) : W (q a) * B (q a) + W a * B a ≥
      2 * ((W a + W (q a)) / L) := by
    have hn : 0 ≤ (W a + W (q a)) / L :=
      div_nonneg (add_nonneg (hW a).le (hW (q a)).le) hL.le
    have h1 := mul_le_mul_of_nonneg_right (hcomp q (Or.inr rfl) a) (show 0 ≤ B (q a) by positivity)
    have h2 : (W a + W (q a)) / L ≤ W a := by
      simpa only [hq a, add_comm] using hcomp q (Or.inr rfl) (q a)
    have h3 := mul_le_mul_of_nonneg_right h2 (show 0 ≤ B a by positivity)
    have h4 : 2 ≤ B (q a) + B a := by
      dsimp only [B]
      nlinarith [hmix a, sq_nonneg (lfDifference f e a + lfDifference f e (q a))]
    calc
      2 * ((W a + W (q a)) / L) ≤ (B (q a) + B a) * ((W a + W (q a)) / L) :=
        mul_le_mul_of_nonneg_right h4 hn
      _ ≤ W (q a) * B (q a) + W a * B a := by nlinarith only [h1, h3]
  have hs := Finset.sum_le_sum (s := (Finset.univ : Finset Ω)) (fun a _ => hw a)
  have hBs : (∑ a, W (q a) * B (q a)) = ∑ a, W a * B a := q.sum_comp (fun a => W a * B a)
  have hWs : (∑ a, W (q a)) = ∑ a, W a := q.sum_comp W
  have rhs : (∑ a, 2 * ((W a + W (q a)) / L)) =
      2 * (((∑ a, W a) + ∑ a, W (q a)) / L) := by
    rw [← Finset.mul_sum]
    congr 1
    simp_rw [div_eq_mul_inv, add_mul, Finset.sum_add_distrib, Finset.sum_mul]
  rw [rhs, hWs, Finset.sum_add_distrib, hBs] at hs
  have hDB : (2 / L) * lfMoment W (fun _ => 1) ≤ lfMoment W B := by
    simp only [lfMoment, mul_one]
    simp only [div_eq_mul_inv] at hs ⊢
    linarith only [hs]
  have hr : (1 / L) * lfMoment W B ≤
      lfMoment W (fun a => lfWeight W e a * lfDifference f e a ^ 2) := by
    rw [← lfM_scale]
    apply lfM_mono (fun a => (hW a).le)
    intro a
    exact mul_le_mul_of_nonneg_right (lf_weight_lower hW e hL (hcomp e (Or.inl rfl)) a) (sq_nonneg _)
  rw [lf_score_energy W f e he hW]
  have hlc := mul_le_mul_of_nonneg_left hDB (show 0 ≤ 1 / L by positivity)
  have hrewrite : (1 / L) * ((2 / L) * lfMoment W (fun _ => 1)) =
      2 * (lfMoment W (fun _ => 1) / L ^ 2) := by field_simp
  rw [hrewrite] at hlc
  linarith

section Bounds
variable [Fintype V]

private theorem lf_neighbor_swap (N : V → Finset V) (hsym : ∀ v w, w ∈ N v ↔ v ∈ N w)
    (z : V → ℝ) : (∑ v, ∑ w ∈ N v, z w) = ∑ v, ∑ w ∈ N v, z v := by
  classical
  calc
    (∑ v, ∑ w ∈ N v, z w) = ∑ v, ∑ w, if w ∈ N v then z w else 0 := by
      apply Finset.sum_congr rfl
      intro v _
      rw [← Finset.sum_filter]
      simp
    _ = ∑ w, ∑ v, if w ∈ N v then z w else 0 := Finset.sum_comm
    _ = ∑ w, ∑ v ∈ N w, z w := by
      apply Finset.sum_congr rfl
      intro w _
      simp_rw [hsym _ w]
      rw [← Finset.sum_filter]
      simp

private theorem lf_vertex_cross (W f g : Ω → ℝ) (hW : ∀ a, 0 ≤ W a) :
    lfMoment W (fun a => f a * g a) ≤
      (lfMoment W (fun a => f a ^ 2) + lfMoment W (fun a => g a ^ 2)) / 2 := by
  have h := lfM_mono (W := W) (f := fun a => f a * g a) (g := fun a => (1/2) * (f a ^ 2 + g a ^ 2)) hW
    (fun a => by nlinarith [sq_nonneg (f a - g a)])
  rw [lfM_scale, lfM_add] at h
  linarith

theorem lf_variance_lower [Nonempty Ω] (W f : Ω → ℝ) (e : V → Ω ≃ Ω)
    (he : ∀ v, Function.Involutive (e v)) (hW : ∀ a, 0 < W a)
    (N : V → Finset V) (hsym : ∀ v w, w ∈ N v ↔ v ∈ N w)
    (hdiag : ∀ v, v ∉ N v) (d : ℕ) (hdeg : ∀ v, (N v).card ≤ d)
    (L : ℝ) (hL : 0 < L)
    (hcomp : ∀ v a, (W a + W (e v a)) / L ≤ W (e v a))
    (hloc : ∀ v w, v ≠ w → w ∉ N v → ∀ a, lfScore W f (e w) (e v a) = lfScore W f (e w) a)
    (A : Finset V)
    (hactive : ∀ v ∈ A, ∃ w, ∀ a, (lfDifference f (e v) a - lfDifference f (e v) (e w a)) ^ 2 = 4) :
    (A.card : ℝ) / ((d + 1 : ℝ) * L ^ 2) ≤
      lfMoment W (fun a => f a ^ 2) / lfMoment W (fun _ => 1) -
        (lfMoment W f / lfMoment W (fun _ => 1)) ^ 2 := by
  classical
  let g (v : V) := lfScore W f (e v)
  let U (a : Ω) := ∑ v, g v a
  let z (v : V) := lfMoment W (fun a => g v a ^ 2)
  let S := ∑ v, z v
  let c (v w : V) := lfMoment W (fun a => g v a * g w a)
  let K : ℝ := (d : ℝ) + 1
  let Z := lfMoment W (fun _ => 1)
  let μ := lfMoment W f / Z
  have hW0 (a : Ω) : 0 ≤ W a := (hW a).le
  have hK : 0 < K := by dsimp [K]; positivity
  have hZ : 0 < Z := by
    dsimp [Z, lfMoment]
    simp only [mul_one]
    exact Finset.sum_pos (fun a _ => hW a) Finset.univ_nonempty
  have hz (v : V) : 0 ≤ z v := lfM_nonneg hW0 (fun _ => sq_nonneg _)
  have hu : lfMoment W U = 0 := by
    dsimp only [U]
    rw [lfM_sum]
    have hc (v : V) : lfMoment W (g v) = 0 := lf_moment_zero W f (e v) (he v)
    simp only [hc, Finset.sum_const_zero]
  have huv : lfMoment W (fun a => f a * U a) = S := by
    dsimp only [U, S]
    simp_rw [Finset.mul_sum]
    rw [lfM_sum]
    exact Finset.sum_congr rfl (fun v _ => lf_score_self W f (e v) (he v) hW)
  have hoff (v w : V) (hvw : v ≠ w) (hw : w ∉ N v) : c v w = 0 :=
    lf_orthogonal W f (g w) (e v) (he v) (hloc v w hvw hw)
  have hdiagc (v : V) : c v v = z v := by simp only [c, z, pow_two]
  have hrow (v : V) : (∑ w, c v w) ≤ z v + ∑ w ∈ N v, (z v + z w) / 2 := by
    have hpoint (w : V) : c v w ≤ (if v = w then z w else 0) +
        (if w ∈ N v then (z v + z w) / 2 else 0) := by
      by_cases heq : v = w
      · subst w
        simp [hdiagc, hdiag]
      · by_cases hin : w ∈ N v
        · simpa only [heq, hin, if_false, if_true, zero_add] using lf_vertex_cross W (g v) (g w) hW0
        · simp [heq, hin, hoff v w heq hin]
    calc
      (∑ w, c v w) ≤ ∑ w, ((if v = w then z w else 0) +
          (if w ∈ N v then (z v + z w) / 2 else 0)) := Finset.sum_le_sum (fun w _ => hpoint w)
      _ = _ := by
        rw [Finset.sum_add_distrib, Fintype.sum_ite_eq, ← Finset.sum_filter]
        simp
  have hpair : lfMoment W (fun a => U a ^ 2) = ∑ v, ∑ w, c v w := by
    dsimp only [U, c]
    simp_rw [pow_two, Finset.sum_mul, Finset.mul_sum]
    rw [lfM_sum]
    exact Finset.sum_congr rfl (fun v _ => lfM_sum W _)
  have hneighbor : (∑ v, ∑ w ∈ N v, z v) ≤ (d : ℝ) * S := by
    calc
      (∑ v, ∑ w ∈ N v, z v) = ∑ v, ((N v).card : ℝ) * z v := by
        apply Finset.sum_congr rfl
        intro v _
        simp [nsmul_eq_mul]
      _ ≤ ∑ v, (d : ℝ) * z v := Finset.sum_le_sum (fun v _ =>
        mul_le_mul_of_nonneg_right (by exact_mod_cast hdeg v) (hz v))
      _ = _ := by rw [Finset.mul_sum]
  have hns : (∑ v, ∑ w ∈ N v, (z v + z w) / 2) = ∑ v, ∑ w ∈ N v, z v := by
    calc
      (∑ v, ∑ w ∈ N v, (z v + z w) / 2) = ((∑ v, ∑ w ∈ N v, z v) + (∑ v, ∑ w ∈ N v, z w)) / 2 := by
        simp_rw [div_eq_mul_inv, add_mul, Finset.sum_add_distrib, Finset.sum_mul]
      _ = _ := by rw [lf_neighbor_swap N hsym z]; ring
  have hpairUp : lfMoment W (fun a => U a ^ 2) ≤ K * S := by
    rw [hpair]
    calc
      (∑ v, ∑ w, c v w) ≤ ∑ v, (z v + ∑ w ∈ N v, (z v + z w) / 2) :=
        Finset.sum_le_sum (fun v _ => hrow v)
      _ = S + ∑ v, ∑ w ∈ N v, z v := by rw [Finset.sum_add_distrib, hns]
      _ ≤ S + (d : ℝ) * S := by linarith only [hneighbor]
      _ = K * S := by dsimp [K]; ring
  have hs : (A.card : ℝ) * (Z / L ^ 2) ≤ S := by
    calc
      (A.card : ℝ) * (Z / L ^ 2) = ∑ v ∈ A, Z / L ^ 2 := by simp [nsmul_eq_mul]
      _ ≤ ∑ v ∈ A, z v := by
        apply Finset.sum_le_sum
        intro v hv
        obtain ⟨w, hw⟩ := hactive v hv
        exact lf_mixed_lower W f (e v) (e w) (he v) (he w) hW hL
          (fun r hr a => by rcases hr with h | h <;> subst r <;> exact hcomp _ a) hw
      _ ≤ S := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun v _ _ => hz v)
  let A2 := lfMoment W (fun a => f a ^ 2)
  let U2 := lfMoment W (fun a => U a ^ 2)
  have hmu : lfMoment W f = μ * Z := by
    dsimp only [μ]
    field_simp [hZ.ne']
  have hn := lfM_nonneg (W := W) (f := fun a => (f a - μ - (1/K) * U a) ^ 2) hW0
    (fun _ => sq_nonneg _)
  have heq : (fun a => (f a - μ - (1/K) * U a) ^ 2) =
      (fun a => (((f a ^ 2 + (μ ^ 2) * 1) + ((1/K)^2) * U a ^ 2) -
        (2*μ) * f a) - (2/K) * (f a * U a) + (2*μ/K) * U a) := by
    funext a
    ring
  rw [heq] at hn
  simp only [lfM_add, lfM_sub, lfM_scale, hu, mul_zero, add_zero, huv] at hn
  change 0 ≤ A2 + μ ^ 2 * Z + (1 / K) ^ 2 * U2 -
      (2 * μ) * lfMoment W f - 2 / K * S at hn
  rw [hmu] at hn
  have hs' := mul_le_mul_of_nonneg_left hpairUp (show 0 ≤ (1/K)^2 by positivity)
  change (1 / K) ^ 2 * U2 ≤ (1 / K) ^ 2 * (K * S) at hs'
  have hkS : (1 / K) ^ 2 * (K * S) = S / K := by field_simp [hK.ne']
  have htS : 2 / K * S = 2 * (S / K) := by ring
  rw [hkS] at hs'
  rw [htS] at hn
  have hEZ : S / K ≤ A2 - μ ^ 2 * Z := by nlinarith only [hn, hs']
  have hfin : (A.card : ℝ) / (K * L ^ 2) * Z ≤ A2 - μ ^ 2 * Z := by
    calc
      (A.card : ℝ) / (K * L ^ 2) * Z = ((A.card : ℝ) * (Z / L ^ 2)) / K := by ring
      _ ≤ S / K := (div_le_div_iff_of_pos_right hK).2 hs
      _ ≤ _ := hEZ
  change (A.card : ℝ) / (K * L ^ 2) ≤ A2 / Z - μ ^ 2
  have heqFin : A2 / Z - μ ^ 2 = (A2 - μ ^ 2 * Z) / Z := by
    field_simp [hZ.ne'] <;> ring
  rw [heqFin]
  exact (le_div_iff₀ hZ).2 hfin

end Bounds
end
end PEqualNP.Outside.L_lib_1849_aux

   
                                                                     
                                                                    
                                                                     
  
namespace PEqualNP.Outside.L_lib_1849.LocalFlip
noncomputable section

abbrev Edge (p : Nat) := Fin p × Fin p
abbrev Mask (p : Nat) := Finset (Fin p)

                                           
def toggle {p : Nat} (v : Fin p) (X : Mask p) : Mask p :=
  if v ∈ X then X.erase v else insert v X

@[simp] theorem mem_toggle_self {p : Nat} (v : Fin p) (X : Mask p) :
    v ∈ toggle v X ↔ v ∉ X := by
  classical
  by_cases hv : v ∈ X <;> simp [toggle, hv]

theorem mem_toggle_other {p : Nat} (v u : Fin p) (X : Mask p)
    (h : u ≠ v) : u ∈ toggle v X ↔ u ∈ X := by
  classical
  by_cases hv : v ∈ X <;> simp [toggle, hv, h, Ne.symm h]

@[simp] theorem toggle_toggle {p : Nat} (v : Fin p) (X : Mask p) :
    toggle v (toggle v X) = X := by
  classical
  ext u
  by_cases hu : u = v
  · subst u
    simp [mem_toggle_self]
  · rw [mem_toggle_other v u (toggle v X) hu, mem_toggle_other v u X hu]

                                                            
def flipEquiv {p : Nat} (v : Fin p) : Mask p ≃ Mask p where
  toFun := toggle v
  invFun := toggle v
  left_inv := toggle_toggle v
  right_inv := toggle_toggle v

                                                  
def equalTerm {p : Nat} (e : Edge p) (X : Mask p) : ℝ :=
  if (e.1 ∈ X ↔ e.2 ∈ X) then 1 else 0

theorem toggle_commute {p : Nat} (v w : Fin p) (X : Mask p) :
    toggle v (toggle w X) = toggle w (toggle v X) := by
  classical
  ext u
  by_cases hv : u = v
  · subst u
    by_cases h : v = w
    · subst w
      rfl
    · simp [mem_toggle_self, mem_toggle_other w v, h, Ne.symm h]
  · by_cases hw : u = w
    · subst u
      simp [mem_toggle_self, mem_toggle_other v w, hv, Ne.symm hv]
    · simp [mem_toggle_other v u, mem_toggle_other w u, hv, hw]

theorem equalTerm_toggle_other {p : Nat} (e : Edge p) (v : Fin p)
    (X : Mask p) (hu : e.1 ≠ v) (hv : e.2 ≠ v) :
    equalTerm e (toggle v X) = equalTerm e X := by
  simp [equalTerm, (mem_toggle_other v e.1 X hu),
    (mem_toggle_other v e.2 X hv)]

                                                                       
                                                                        
                                                                               
theorem equalTerm_mixed_square {p : Nat} (v w : Fin p) (X : Mask p)
    (hvw : v ≠ w) :
    (equalTerm (v,w) X - equalTerm (v,w) (toggle v X) -
      equalTerm (v,w) (toggle w X) +
      equalTerm (v,w) (toggle v (toggle w X))) ^ 2 = (4 : ℝ) := by
  classical
  by_cases hv : v ∈ X <;> by_cases hw : w ∈ X <;>
    simp [equalTerm, toggle, hv, hw, hvw, Ne.symm hvw,
      Finset.mem_erase, Finset.mem_insert] <;> norm_num

                                                        
def score {p : Nat} (H F : Finset (Edge p)) (X : Mask p) : ℝ :=
  H.sum (fun e => (if e ∈ F then (1 : ℝ) else -1) * equalTerm e X)

                                                                       
                                                                      
                                          
theorem score_delta_local_of_nonshared {p : Nat} (H F : Finset (Edge p))
    (v w : Fin p) (X : Mask p)
    (havoid : ∀ e ∈ H,
      (e.1 ≠ w ∧ e.2 ≠ w) ∨ (e.1 ≠ v ∧ e.2 ≠ v)) :
    score H F (toggle w (toggle v X)) - score H F (toggle v X) =
      score H F (toggle w X) - score H F X := by
  classical
  unfold score
  rw [← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro e he
  rcases havoid e he with hw | hv
  · rw [equalTerm_toggle_other e w (toggle v X) hw.1 hw.2,
      equalTerm_toggle_other e w X hw.1 hw.2]
    ring
  · rw [← toggle_commute v w X,
      equalTerm_toggle_other e v (toggle w X) hv.1 hv.2,
      equalTerm_toggle_other e v X hv.1 hv.2]

                                                                     
def edgeFactor {p : Nat} (F G : Finset (Edge p)) (x : ℝ)
    (e : Edge p) : ℝ :=
  if e ∈ F then (if e ∈ G then 2 else x)
  else if e ∈ G then 2 / x else 1

theorem edgeFactor_bounds {p : Nat} (F G : Finset (Edge p))
    (x : ℝ) (e : Edge p) (hx1 : 1 ≤ x) (hx2 : x ≤ 2) :
    1 ≤ edgeFactor F G x e ∧ edgeFactor F G x e ≤ 2 := by
  classical
  by_cases hf : e ∈ F
  · by_cases hg : e ∈ G
    · simp [edgeFactor, hf, hg]
    · simp [edgeFactor, hf, hg, hx1, hx2]
  · by_cases hg : e ∈ G
    · have hxpos : 0 < x := by linarith
      have hlow : 1 ≤ 2 / x := (le_div_iff₀ hxpos).2 (by linarith)
      have hhigh : 2 / x ≤ 2 := (div_le_iff₀ hxpos).2 (by nlinarith)
      simp [edgeFactor, hf, hg, hlow, hhigh]
    · simp [edgeFactor, hf, hg]

                                                              
def weight {p : Nat} (M F G : Finset (Edge p)) (x : ℝ)
    (X : Mask p) : ℝ :=
  M.prod (fun e => if (e.1 ∈ X ↔ e.2 ∈ X) then edgeFactor F G x e else 1)

theorem weight_pos {p : Nat} (M F G : Finset (Edge p)) (x : ℝ)
    (X : Mask p) (hx1 : 1 ≤ x) (hx2 : x ≤ 2) :
    0 < weight M F G x X := by
  classical
  unfold weight
  apply Finset.prod_pos
  intro e he
  split_ifs
  · exact lt_of_lt_of_le (by norm_num : (0 : ℝ) < 1)
      (edgeFactor_bounds F G x e hx1 hx2).1
  · norm_num

private def edgeWeight {p : Nat} (F G : Finset (Edge p)) (x : ℝ)
    (e : Edge p) (X : Mask p) : ℝ :=
  if (e.1 ∈ X ↔ e.2 ∈ X) then edgeFactor F G x e else 1

private theorem weight_eq_prod_edgeWeight {p : Nat}
    (M F G : Finset (Edge p)) (x : ℝ) (X : Mask p) :
    weight M F G x X = M.prod (fun e => edgeWeight F G x e X) := rfl

private theorem edgeWeight_toggle_other {p : Nat}
    (F G : Finset (Edge p)) (x : ℝ) (e : Edge p)
    (v : Fin p) (X : Mask p) (hu : e.1 ≠ v) (hv : e.2 ≠ v) :
    edgeWeight F G x e (toggle v X) = edgeWeight F G x e X := by
  simp [edgeWeight, (mem_toggle_other v e.1 X hu),
    (mem_toggle_other v e.2 X hv)]

                                                           
def nonadjacent {p : Nat} (M : Finset (Edge p))
    (v w : Fin p) : Prop := (v,w) ∉ M ∧ (w,v) ∉ M

                                                                          
def neighbors {p : Nat} (M : Finset (Edge p)) (v : Fin p) : Finset (Fin p) :=
  Finset.univ.filter (fun u => (v,u) ∈ M ∨ (u,v) ∈ M)

theorem mem_neighbors_iff {p : Nat} (M : Finset (Edge p)) (v w : Fin p) :
    w ∈ (Finset.univ.filter (fun u => (v,u) ∈ M ∨ (u,v) ∈ M)) ↔
      (v,w) ∈ M ∨ (w,v) ∈ M := by
  simp

theorem neighbors_symm {p : Nat} (M : Finset (Edge p)) (v w : Fin p) :
    w ∈ neighbors M v ↔ v ∈ neighbors M w := by
  simp [neighbors, or_comm]

theorem nonshared_of_nonadjacent {p : Nat} (M H : Finset (Edge p))
    (hHM : H ⊆ M) (v w : Fin p) (hvw : v ≠ w)
    (hn : nonadjacent M v w) :
    ∀ e ∈ H, (e.1 ≠ w ∧ e.2 ≠ w) ∨ (e.1 ≠ v ∧ e.2 ≠ v) := by
  intro e he
  have heM : e ∈ M := hHM he
  by_cases hw1 : e.1 = w
  · by_cases hv2 : e.2 = v
    · have hEq : e = (w,v) := Prod.ext hw1 hv2
      exact False.elim (hn.2 (hEq ▸ heM))
    · right
      constructor
      · intro hv1
        exact hvw (hv1.symm.trans hw1)
      · exact hv2
  · by_cases hw2 : e.2 = w
    · right
      constructor
      · intro hv1
        have hEq : e = (v,w) := Prod.ext hv1 hw2
        exact False.elim (hn.1 (hEq ▸ heM))
      · intro hv2
        exact hvw (hv2.symm.trans hw2)
    · exact Or.inl ⟨hw1, hw2⟩

                                                                    
                                                
theorem weight_cross_nonadjacent {p : Nat}
    (M F G : Finset (Edge p)) (x : ℝ) (v w : Fin p)
    (hvw : v ≠ w) (hn : nonadjacent M v w) (X : Mask p) :
    weight M F G x (toggle w (toggle v X)) * weight M F G x X =
      weight M F G x (toggle v X) * weight M F G x (toggle w X) := by
  classical
  simp only [weight_eq_prod_edgeWeight, ← Finset.prod_mul_distrib]
  apply Finset.prod_congr rfl
  intro e he
  rcases nonshared_of_nonadjacent M M (by intro z hz; exact hz) v w hvw hn e he with hw | hv
  · rw [edgeWeight_toggle_other F G x e w (toggle v X) hw.1 hw.2,
      edgeWeight_toggle_other F G x e w X hw.1 hw.2]
  · rw [← toggle_commute v w X,
      edgeWeight_toggle_other F G x e v (toggle w X) hv.1 hv.2,
      edgeWeight_toggle_other F G x e v X hv.1 hv.2]
    ring

def active {p : Nat} (H : Finset (Edge p)) (v : Fin p) : Prop :=
  ∃ e ∈ H, e.1 = v ∨ e.2 = v

theorem score_delta_local {p : Nat} (M H F : Finset (Edge p))
    (hHM : H ⊆ M) (v w : Fin p) (hvw : v ≠ w)
    (hn : nonadjacent M v w) (X : Mask p) :
    score H F (toggle w (toggle v X)) - score H F (toggle v X) =
      score H F (toggle w X) - score H F X :=
  score_delta_local_of_nonshared H F v w X
    (nonshared_of_nonadjacent M H hHM v w hvw hn)

   
                                                                           
                                                                   
                                                          
                                                                    
                                                                    
                                                        
                                                                      
                                                       
                                                              
                                                                   
                                                                        
                                                            
                                                  
                                                                   
                                                                      
                                                                 
  
end
end PEqualNP.Outside.L_lib_1849.LocalFlip

                                                                             
                                                                           
                                                                     
namespace PEqualNP.Outside.L_lib_1849_aux.Mixed

open scoped BigOperators

abbrev Edge (p : Nat) := Fin p × Fin p

def toggle {p : Nat} (v : Fin p) (X : Finset (Fin p)) : Finset (Fin p) :=
  if v ∈ X then X.erase v else insert v X

@[simp] theorem mem_toggle_self {p : Nat} (v : Fin p) (X : Finset (Fin p)) :
    v ∈ toggle v X ↔ v ∉ X := by
  by_cases hv : v ∈ X <;> simp [toggle, hv]

@[simp] theorem mem_toggle_of_ne {p : Nat} (v w : Fin p)
    (X : Finset (Fin p)) (h : w ≠ v) :
    w ∈ toggle v X ↔ w ∈ X := by
  by_cases hv : v ∈ X <;> simp [toggle, hv, h]

                                                                
def agree {p : Nat} (e : Edge p) (X : Finset (Fin p)) : ℝ :=
  if (e.1 ∈ X ↔ e.2 ∈ X) then 1 else 0

                                                                            
                                         
def mixed {p : Nat} (e : Edge p) (u v : Fin p)
    (X : Finset (Fin p)) : ℝ :=
  agree e X - agree e (toggle u X) - agree e (toggle v X) +
    agree e (toggle v (toggle u X))

                                                                      
                     
theorem mixed_own {p : Nat} (u v : Fin p) (X : Finset (Fin p))
    (huv : u ≠ v) :
    mixed (u,v) u v X =
      2 * (if (u ∈ X ↔ v ∈ X) then (1 : ℝ) else -1) := by
  classical
  by_cases hu : u ∈ X <;> by_cases hv : v ∈ X <;>
    simp [mixed, agree, mem_toggle_self, mem_toggle_of_ne, huv, huv.symm, hu, hv] <;> norm_num

                                                                   
                                                                          
                                                         
theorem mixed_other {p : Nat} (e : Edge p) (u v : Fin p)
    (X : Finset (Fin p)) (huv : u ≠ v)
    (hforward : e ≠ (u,v)) (hreverse : e ≠ (v,u)) :
    mixed e u v X = 0 := by
  classical
  rcases e with ⟨a,b⟩
  have hf : a ≠ u ∨ b ≠ v := by
    by_cases ha : a = u
    · exact Or.inr (fun hb => hforward (Prod.ext ha hb))
    · exact Or.inl ha
  have hr : a ≠ v ∨ b ≠ u := by
    by_cases ha : a = v
    · exact Or.inr (fun hb => hreverse (Prod.ext ha hb))
    · exact Or.inl ha
  by_cases hau : a = u <;> by_cases hav : a = v <;>
    by_cases hbu : b = u <;> by_cases hbv : b = v <;>
      by_cases ha : a ∈ X <;> by_cases hb : b ∈ X <;>
        simp_all [mixed, agree, mem_toggle_self, mem_toggle_of_ne]

                                                            
def score {p : Nat} (H : Finset (Edge p)) (ε : Edge p → ℝ)
    (X : Finset (Fin p)) : ℝ :=
  ∑ e ∈ H, ε e * agree e X

                                                            
theorem mixed_score {p : Nat} (H : Finset (Edge p)) (ε : Edge p → ℝ)
    (u v : Fin p) (X : Finset (Fin p)) :
    score H ε X - score H ε (toggle u X) -
        score H ε (toggle v X) + score H ε (toggle v (toggle u X)) =
      ∑ e ∈ H, ε e * mixed e u v X := by
  simp only [score]
  rw [← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib,
    ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro e he
  dsimp [mixed]
  ring

                                                                            
                                            
theorem mixed_score_edge {p : Nat} (H : Finset (Edge p)) (ε : Edge p → ℝ)
    (u v : Fin p) (X : Finset (Fin p))
    (huv : u ≠ v) (he : (u,v) ∈ H)
    (hother : ∀ e ∈ H, e ≠ (u,v) → e ≠ (v,u)) :
    score H ε X - score H ε (toggle u X) -
        score H ε (toggle v X) + score H ε (toggle v (toggle u X)) =
      2 * ε (u,v) *
        (if (u ∈ X ↔ v ∈ X) then (1 : ℝ) else -1) := by
  rw [mixed_score]
  rw [Finset.sum_eq_single (u,v)]
  · rw [mixed_own u v X huv]
    ring
  · intro e hmem hne
    rw [mixed_other e u v X huv hne (hother e hmem hne)]
    ring
  · intro hnot
    exact (hnot he).elim

                                                                           
theorem mixed_score_nonedge {p : Nat} (H : Finset (Edge p)) (ε : Edge p → ℝ)
    (u v : Fin p) (X : Finset (Fin p)) (huv : u ≠ v)
    (huvH : (u,v) ∉ H) (hvuH : (v,u) ∉ H) :
    score H ε X - score H ε (toggle u X) -
        score H ε (toggle v X) + score H ε (toggle v (toggle u X)) = 0 := by
  rw [mixed_score]
  apply Finset.sum_eq_zero
  intro e he
  have hef : e ≠ (u,v) := by
    intro h
    exact huvH (h ▸ he)
  have her : e ≠ (v,u) := by
    intro h
    exact hvuH (h ▸ he)
  rw [mixed_other e u v X huv hef her]
  ring

                                       
def delta {p : Nat} (H : Finset (Edge p)) (ε : Edge p → ℝ)
    (v : Fin p) (X : Finset (Fin p)) : ℝ :=
  score H ε X - score H ε (toggle v X)

                                                                             
theorem delta_flip {p : Nat} (H : Finset (Edge p)) (ε : Edge p → ℝ)
    (u v : Fin p) (X : Finset (Fin p)) :
    delta H ε v X - delta H ε v (toggle u X) =
      score H ε X - score H ε (toggle u X) -
        score H ε (toggle v X) + score H ε (toggle v (toggle u X)) := by
  dsimp [delta]
  ring

                                                                          
                                                                       
theorem delta_flip_edge_sq {p : Nat} (H : Finset (Edge p)) (ε : Edge p → ℝ)
    (u v : Fin p) (X : Finset (Fin p))
    (huv : u ≠ v) (he : (u,v) ∈ H)
    (hother : ∀ e ∈ H, e ≠ (u,v) → e ≠ (v,u))
    (hε : (ε (u,v)) ^ 2 = 1) :
    (delta H ε v X - delta H ε v (toggle u X)) ^ 2 = 4 := by
  rw [delta_flip, mixed_score_edge H ε u v X huv he hother]
  have hsign : (if (u ∈ X ↔ v ∈ X) then (1 : ℝ) else -1) ^ 2 = 1 := by
    split_ifs <;> norm_num
  calc
    (2 * ε (u,v) *
      (if (u ∈ X ↔ v ∈ X) then (1 : ℝ) else -1)) ^ 2 =
      4 * (ε (u,v)) ^ 2 *
        (if (u ∈ X ↔ v ∈ X) then (1 : ℝ) else -1) ^ 2 := by ring
    _ = 4 := by rw [hε, hsign]; ring

                                                                 
theorem delta_flip_nonedge {p : Nat} (H : Finset (Edge p)) (ε : Edge p → ℝ)
    (u v : Fin p) (X : Finset (Fin p)) (huv : u ≠ v)
    (huvH : (u,v) ∉ H) (hvuH : (v,u) ∉ H) :
    delta H ε v X = delta H ε v (toggle u X) := by
  have h := mixed_score_nonedge H ε u v X huv huvH hvuH
  rw [← delta_flip] at h
  linarith

end PEqualNP.Outside.L_lib_1849_aux.Mixed

                                                                              
                                                                      
namespace PEqualNP.Outside.L_lib_1849_aux
open PEqualNP.Outside.L_lib_1849.LocalFlip
open scoped BigOperators

noncomputable section

                                                                       
                                                     
def activeVertices {p : Nat} (H : Finset (Edge p)) : Finset (Fin p) :=
  Finset.univ.filter (fun v => ∃ e ∈ H, e.2 = v)

theorem active_card_bound {p : Nat} (M H : Finset (Edge p))
    (d : Nat) (hHM : H ⊆ M)
    (hdeg : ∀ v : Fin p,
      (M.filter (fun e => e.1 = v ∨ e.2 = v)).card ≤ d) :
    H.card ≤ (d+1) * (activeVertices H).card := by
  classical
  have hmap : (H : Set (Edge p)).MapsTo (fun e => e.2) (activeVertices H) := by
    intro e he
    change e ∈ H at he
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨e, he, rfl⟩⟩
  have hsum : H.card = ∑ v ∈ activeVertices H,
      (H.filter (fun e => e.2 = v)).card :=
    Finset.card_eq_sum_card_fiberwise
      (f := fun e : Edge p => e.2) (s := H) (t := activeVertices H) hmap
  have hfiber (v : Fin p) : (H.filter (fun e => e.2 = v)).card ≤ d := by
    have hsub : H.filter (fun e => e.2 = v) ⊆
        M.filter (fun e => e.1 = v ∨ e.2 = v) := by
      intro e he
      obtain ⟨heH, heq⟩ := Finset.mem_filter.mp he
      exact Finset.mem_filter.mpr ⟨hHM heH, Or.inr heq⟩
    exact (Finset.card_le_card hsub).trans (hdeg v)
  calc
    H.card = ∑ v ∈ activeVertices H, (H.filter (fun e => e.2 = v)).card := hsum
    _ ≤ ∑ _v ∈ activeVertices H, d :=
      Finset.sum_le_sum (fun v _ => hfiber v)
    _ = d * (activeVertices H).card := by simp [mul_comm]
    _ ≤ (d+1) * (activeVertices H).card :=
      Nat.mul_le_mul_right _ (Nat.le_succ d)

                                                                          
                                                       
theorem mixed_active_witness {p : Nat} (M H F : Finset (Edge p))
    (hHM : H ⊆ M)
    (hM : M ⊆ (Finset.univ : Finset (Edge p)).filter (fun e => e.1 < e.2)) :
    ∀ v ∈ activeVertices H, ∃ w : Fin p, ∀ X : Mask p,
      (lfDifference (score H F) (flipEquiv v) X -
        lfDifference (score H F) (flipEquiv v) (flipEquiv w X)) ^ 2 = 4 := by
  classical
  intro v hv
  obtain ⟨e, heH, he2⟩ := (Finset.mem_filter.mp hv).2
  rcases e with ⟨u, z⟩
  dsimp at he2
  subst z
  have hord : u < v := (Finset.mem_filter.mp (hM (hHM heH))).2
  have hne : u ≠ v := ne_of_lt hord
  have hrev : (v,u) ∉ H := by
    intro hr
    have hrevord : v < u := (Finset.mem_filter.mp (hM (hHM hr))).2
    exact (lt_asymm hord hrevord)
  refine ⟨u, ?_⟩
  intro X
  let sign : Edge p → ℝ := fun e => if e ∈ F then 1 else -1
  have hsign : (sign (u,v)) ^ 2 = 1 := by
    dsimp [sign]
    by_cases hf : (u,v) ∈ F <;> simp [hf]
  have hother : ∀ e ∈ H, e ≠ (u,v) → e ≠ (v,u) := by
    intro e he _ hrevEq
    exact hrev (hrevEq ▸ he)
  change (PEqualNP.Outside.L_lib_1849_aux.Mixed.delta H sign v X -
    PEqualNP.Outside.L_lib_1849_aux.Mixed.delta H sign v (PEqualNP.Outside.L_lib_1849_aux.Mixed.toggle u X)) ^ 2 = 4
  exact PEqualNP.Outside.L_lib_1849_aux.Mixed.delta_flip_edge_sq H sign u v X hne heH hother hsign

end
end PEqualNP.Outside.L_lib_1849_aux

                                                                              
namespace PEqualNP.Outside.L_lib_1849.LocalFlip
open scoped BigOperators

theorem weight_toggle_le_of_degree {p : ℕ} (M F G : Finset (Edge p)) (d : ℕ)
    (v : Fin p) (X : Mask p) (x : ℝ) (h1 : 1 ≤ x) (h2 : x ≤ 2)
    (hd : (M.filter (fun e => e.1 = v ∨ e.2 = v)).card ≤ d) :
    weight M F G x (toggle v X) ≤ (2:ℝ)^d * weight M F G x X := by
  classical
  let f := fun (e : Edge p) (Y : Mask p) =>
    if e.1 ∈ Y ↔ e.2 ∈ Y then edgeFactor F G x e else (1:ℝ)
  let P := fun (e : Edge p) => e.1 = v ∨ e.2 = v
  have hb (e : Edge p) (Y : Mask p) : 1 ≤ f e Y ∧ f e Y ≤ 2 := by
    dsimp only [f]
    split_ifs
    · exact edgeFactor_bounds F G x e h1 h2
    · norm_num
  have he (e : Edge p) : f e (toggle v X) ≤ (if P e then (2:ℝ) else 1) * f e X := by
    by_cases ht : P e
    · rw [if_pos ht]
      linarith [(hb e (toggle v X)).2, (hb e X).1]
    · have ha : e.1 ≠ v := fun hh => ht (Or.inl hh)
      have hb' : e.2 ≠ v := fun hh => ht (Or.inr hh)
      simp only [if_neg ht, one_mul, f, mem_toggle_other v e.1 X ha, mem_toggle_other v e.2 X hb', le_refl]
  calc
    weight M F G x (toggle v X) ≤ M.prod (fun e => (if P e then (2:ℝ) else 1) * f e X) :=
      Finset.prod_le_prod₀ (fun e _ => le_trans (by norm_num) (hb e (toggle v X)).1) (fun e _ => he e)
    _ = (2:ℝ)^(M.filter P).card * weight M F G x X := by
      rw [Finset.prod_mul_distrib]
      have hp : M.prod (fun e => if P e then (2:ℝ) else 1) = (2:ℝ)^(M.filter P).card := by
        simpa only [Finset.prod_const] using (Finset.prod_filter (s := M) P (fun _ => (2:ℝ))).symm
      rw [hp] <;> rfl
    _ ≤ _ := mul_le_mul_of_nonneg_right
      (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) hd) (weight_pos M F G x X h1 h2).le


theorem weight_le_flip_of_degree {p : ℕ} (M F G : Finset (Edge p)) (d : ℕ)
    (v : Fin p) (X : Mask p) (x : ℝ) (h1 : 1 ≤ x) (h2 : x ≤ 2)
    (hd : (M.filter (fun e => e.1 = v ∨ e.2 = v)).card ≤ d) :
    weight M F G x X ≤ (2:ℝ)^d * weight M F G x (toggle v X) := by
  simpa only [toggle_toggle] using
    weight_toggle_le_of_degree M F G d v (toggle v X) x h1 h2 hd

theorem weight_comparison {p : ℕ} (M F G : Finset (Edge p)) (d : ℕ)
    (v : Fin p) (X : Mask p) (x : ℝ) (h1 : 1 ≤ x) (h2 : x ≤ 2)
    (hd : (M.filter (fun e => e.1 = v ∨ e.2 = v)).card ≤ d) :
    (weight M F G x X + weight M F G x (flipEquiv v X)) / (1+(2:ℝ)^d) ≤
        weight M F G x (flipEquiv v X) := by
  change (weight M F G x X + weight M F G x (toggle v X)) / (1+(2:ℝ)^d) ≤ _
  apply (div_le_iff₀ (by positivity : (0:ℝ) < 1+(2:ℝ)^d)).mpr
  change weight M F G x X + weight M F G x (toggle v X) ≤
    weight M F G x (toggle v X) * (1+(2:ℝ)^d)
  linarith only [weight_le_flip_of_degree M F G d v X x h1 h2 hd]

end PEqualNP.Outside.L_lib_1849.LocalFlip

                                                              
namespace PEqualNP.Outside.L_lib_1849.LocalFlip
open PEqualNP.Outside.L_lib_1849_aux

                                                                          
theorem neighbor_card_bound {p : ℕ} (M : Finset (Edge p)) (v : Fin p) (d : ℕ)
    (hd : (M.filter (fun e => e.1 = v ∨ e.2 = v)).card ≤ d) :
    (neighbors M v).card ≤ d := by
  classical
  let S := M.filter (fun e => e.1 = v ∨ e.2 = v)
  let g : Edge p → Fin p := fun e => if e.1 = v then e.2 else e.1
  have hsub : neighbors M v ⊆ S.image g := by
    intro w hw
    rcases (mem_neighbors_iff M v w).mp hw with hf | hr
    · apply Finset.mem_image.mpr
      exact ⟨(v,w), Finset.mem_filter.mpr ⟨hf, Or.inl rfl⟩, by simp [g]⟩
    · apply Finset.mem_image.mpr
      refine ⟨(w,v), Finset.mem_filter.mpr ⟨hr, Or.inr rfl⟩, ?_⟩
      by_cases heq : w = v <;> simp [g, heq]
  exact (Finset.card_le_card hsub).trans (Finset.card_image_le.trans hd)

theorem not_mem_neighbors_self {p : ℕ} (M : Finset (Edge p))
    (hord : ∀ e ∈ M, e.1 < e.2) (v : Fin p) : v ∉ neighbors M v := by
  intro hv
  rcases (mem_neighbors_iff M v v).mp hv with h | h <;> exact lt_irrefl v (hord _ h)

                                                                                         
theorem concrete_score_local {p : ℕ} (M F G H : Finset (Edge p)) (hHM : H ⊆ M)
    (x : ℝ) (hx : 1 ≤ x) (hx' : x ≤ 2) (v w : Fin p) (hvw : v ≠ w)
    (hnot : w ∉ neighbors M v) (X : Mask p) :
    lfScore (weight M F G x) (score H F) (flipEquiv w) (flipEquiv v X) =
    lfScore (weight M F G x) (score H F) (flipEquiv w) X := by
  let W := weight M F G x
  let f := score H F
  have hn : nonadjacent M v w := ⟨fun h => hnot ((mem_neighbors_iff M v w).mpr (Or.inl h)),
    fun h => hnot ((mem_neighbors_iff M v w).mpr (Or.inr h))⟩
  have hp (Y : Mask p) : 0 < W Y := weight_pos M F G x Y hx hx'
  have hc : W (toggle w (toggle v X)) * W X = W (toggle v X) * W (toggle w X) :=
    weight_cross_nonadjacent M F G x v w hvw hn X
  have hd := score_delta_local M H F hHM v w hvw hn X
  have hden : W (toggle w (toggle v X)) / (W (toggle v X) + W (toggle w (toggle v X))) =
      W (toggle w X) / (W X + W (toggle w X)) := by
    apply (div_eq_div_iff (add_pos (hp _) (hp _)).ne' (add_pos (hp _) (hp _)).ne').mpr
    linarith only [hc]
  change W (toggle w (toggle v X)) / (W (toggle v X) + W (toggle w (toggle v X))) *
      (f (toggle v X) - f (toggle w (toggle v X))) =
    W (toggle w X) / (W X + W (toggle w X)) * (f X - f (toggle w X))
  rw [hden]
  congr 1
  dsimp only [f]
  linarith only [hd]


                                                                          
                                                                            
theorem graph_variance_on_active {p : ℕ} (M F G H : Finset (Edge p)) (d : ℕ)
    (hHM : H ⊆ M) (hord : ∀ e ∈ M, e.1 < e.2)
    (hdeg : ∀ v, (M.filter (fun e => e.1 = v ∨ e.2 = v)).card ≤ d)
    (x : ℝ) (h1 : 1 ≤ x) (h2 : x ≤ 2) (A : Finset (Fin p))
    (hmix : ∀ v ∈ A, ∃ w, ∀ a,
      (lfDifference (score H F) (flipEquiv v) a -
       lfDifference (score H F) (flipEquiv v) (flipEquiv w a))^2 = 4) :
    (A.card : ℝ) / (((d:ℝ)+1) * (1+(2:ℝ)^d)^2) ≤
        interpVar (weight M F G x) (score H F) := by
  have hv := lf_variance_lower (weight M F G x) (score H F) flipEquiv
    (fun v a => toggle_toggle v a) (fun a => weight_pos M F G x a h1 h2)
    (neighbors M) (neighbors_symm M) (not_mem_neighbors_self M hord) d
    (fun v => neighbor_card_bound M v d (hdeg v)) (1+(2:ℝ)^d) (by positivity)
    (fun v a => weight_comparison M F G d v a x h1 h2 (hdeg v))
    (concrete_score_local M F G H hHM x h1 h2) A hmix
  simpa only [interpVar, interpE, interpSum, interpZ, lfMoment, mul_one] using hv


                                                                             
theorem card_variance_transfer (h a d : ℕ) (V : ℝ)
    (hh : h ≤ (d+1) * a)
    (hv : (a:ℝ) / (((d:ℝ)+1) * (1+(2:ℝ)^d)^2) ≤ V) :
    (h:ℝ) / (4*((d:ℝ)+1)^2*(4:ℝ)^d) ≤ V := by
  let k : ℝ := (d:ℝ)+1
  have hk : 0 < k := by dsimp [k]; positivity
  have hc : (h:ℝ) ≤ k*(a:ℝ) := by dsimp only [k]; exact_mod_cast hh
  have hp : (1:ℝ) ≤ (2:ℝ)^d := one_le_pow₀ (by norm_num)
  have hb : (1+(2:ℝ)^d)^2 ≤ 4*(4:ℝ)^d := by
    have hsq : (1+(2:ℝ)^d)^2 ≤ ((2:ℝ)^d+(2:ℝ)^d)^2 := by gcongr <;> linarith
    have he : (4:ℝ)^d = (2:ℝ)^d * (2:ℝ)^d := by
      rw [← mul_pow]; norm_num
    rw [he]; nlinarith only [hsq]
  change (h:ℝ) / (4*k^2*(4:ℝ)^d) ≤ V
  calc
    _ ≤ (k*(a:ℝ))/(4*k^2*(4:ℝ)^d) := div_le_div_of_nonneg_right hc (by positivity)
    _ = (a:ℝ)/(k*(4*(4:ℝ)^d)) := by field_simp [hk.ne'] <;> ring
    _ ≤ (a:ℝ)/(k*(1+(2:ℝ)^d)^2) :=
      div_le_div_of_nonneg_left (by positivity) (by positivity) (mul_le_mul_of_nonneg_left hb hk.le)
    _ ≤ _ := hv


                                                                           
theorem graph_variance_all {p : ℕ} (M F G H : Finset (Edge p)) (d : ℕ)
    (hHM : H ⊆ M)
    (hM : M ⊆ (Finset.univ : Finset (Edge p)).filter (fun e => e.1 < e.2))
    (hdeg : ∀ v, (M.filter (fun e => e.1 = v ∨ e.2 = v)).card ≤ d)
    (x : ℝ) (h1 : 1 ≤ x) (h2 : x ≤ 2) :
    (H.card:ℝ) / (4*((d:ℝ)+1)^2*(4:ℝ)^d) ≤ interpVar (weight M F G x) (score H F) := by
  have ho : ∀ e ∈ M, e.1 < e.2 := fun e he => (Finset.mem_filter.mp (hM he)).2
  apply card_variance_transfer H.card (activeVertices H).card d _
    (active_card_bound M H d hHM hdeg)
  exact graph_variance_on_active M F G H d hHM ho hdeg x h1 h2 (activeVertices H)
    (mixed_active_witness M H F hHM hM)

end PEqualNP.Outside.L_lib_1849.LocalFlip

                                                                            
                                                                           
namespace PEqualNP.Outside.L_lib_1849_aux

open PEqualNP.Outside.L_lib_1849.LocalFlip
open scoped BigOperators

noncomputable section

variable {p : ℕ}

def giCoeffEdge (G : Finset (Edge p)) (X : Mask p) (e : Edge p) : ℝ :=
  if e ∈ G ∧ (e.1 ∈ X ↔ e.2 ∈ X) then 2 else 1

def giOffsetEdge (F G : Finset (Edge p)) (e : Edge p) : ℕ :=
  if e ∈ G ∧ e ∉ F then 1 else 0

def giDegreeEdge (F G : Finset (Edge p)) (X : Mask p) (e : Edge p) : ℕ :=
  if (e ∈ F ∧ e ∉ G ∧ (e.1 ∈ X ↔ e.2 ∈ X)) ∨
     (e ∈ G ∧ e ∉ F ∧ ¬(e.1 ∈ X ↔ e.2 ∈ X)) then 1 else 0

def giC (M G : Finset (Edge p)) (X : Mask p) : ℝ := M.prod (giCoeffEdge G X)

def giN (M F G : Finset (Edge p)) (X : Mask p) : ℕ := M.sum (giDegreeEdge F G X)

def giK (M F G : Finset (Edge p)) : ℕ := M.sum (giOffsetEdge F G)

private theorem giCoeff_pos (M G : Finset (Edge p)) (X : Mask p) : 0 < giC M G X := by
  unfold giC
  apply Finset.prod_pos
  intro e he
  unfold giCoeffEdge
  split_ifs <;> norm_num

private theorem giEdge_eq_mul (F G : Finset (Edge p)) (X : Mask p) (e : Edge p)
    {x : ℝ} (hx : x ≠ 0) :
    giCoeffEdge G X e * x ^ giDegreeEdge F G X e =
      x ^ giOffsetEdge F G e *
        (if (e.1 ∈ X ↔ e.2 ∈ X) then edgeFactor F G x e else 1) := by
  by_cases hf : e ∈ F <;> by_cases hg : e ∈ G <;>
    by_cases heq : (e.1 ∈ X ↔ e.2 ∈ X) <;>
    simp [giCoeffEdge, giDegreeEdge, giOffsetEdge, edgeFactor, hf, hg, heq] <;>
    field_simp [hx] <;> ring

theorem gi_monomial_eq (M F G : Finset (Edge p)) {x : ℝ} (hx : x ≠ 0) :
    interpWeight (giC M G) (giN M F G) x = fun X => x ^ giK M F G * weight M F G x X := by
  funext X
  unfold interpWeight giC giN giK weight
  rw [← Finset.prod_pow_eq_pow_sum, ← Finset.prod_pow_eq_pow_sum,
      ← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
  exact Finset.prod_congr rfl (fun e _ => giEdge_eq_mul F G X e hx)

private theorem giEdge_degree_shift (F G : Finset (Edge p)) (X : Mask p) (e : Edge p) :
    (giDegreeEdge F G X e : ℝ) =
      (if e ∈ (F \ G) ∪ (G \ F) then ((if e ∈ F then (1 : ℝ) else -1) * equalTerm e X) else 0) +
      (giOffsetEdge F G e : ℝ) := by
  by_cases hf : e ∈ F <;> by_cases hg : e ∈ G <;>
    by_cases heq : (e.1 ∈ X ↔ e.2 ∈ X) <;>
    simp [giDegreeEdge, giOffsetEdge, equalTerm, hf, hg, heq, Finset.mem_union, Finset.mem_sdiff]

theorem gi_degree_shift (M F G : Finset (Edge p)) (hF : F ⊆ M) (hG : G ⊆ M) (X : Mask p) :
    (giN M F G X : ℝ) = score ((F \ G) ∪ (G \ F)) F X + (giK M F G : ℝ) := by
  classical
  let H := (F \ G) ∪ (G \ F)
  have hH : H ⊆ M := by
    intro e he
    rcases Finset.mem_union.mp he with h | h
    · exact hF (Finset.mem_sdiff.mp h).1
    · exact hG (Finset.mem_sdiff.mp h).1
  let u (e : Edge p) := (if e ∈ F then (1 : ℝ) else -1) * equalTerm e X
  have hh : (∑ e ∈ M, if e ∈ H then u e else 0) = ∑ e ∈ H, u e := by
    rw [← Finset.sum_filter]
    have hm : M.filter (fun e => e ∈ H) = H := by
      ext e; exact ⟨fun h => (Finset.mem_filter.mp h).2, fun h => Finset.mem_filter.mpr ⟨hH h,h⟩⟩
    rw [hm]
  unfold giN giK score
  push_cast
  simp_rw [giEdge_degree_shift F G X, Finset.sum_add_distrib]
  exact congrArg (fun y : ℝ => y + ∑ e ∈ M, (giOffsetEdge F G e : ℝ)) hh

theorem gi_endpoint_ge (M F G : Finset (Edge p)) (hF : F ⊆ M) (hG : G ⊆ M)
    {L : ℝ} (hL : 0 ≤ L)
    (h : ∀ x ∈ Set.Ioo (1 : ℝ) 2, L ≤ interpVar (weight M F G x) (score ((F \ G) ∪ (G \ F)) F)) :
    L / 2 ≤ interpE (weight M F G 2) (score ((F \ G) ∪ (G \ F)) F) -
      interpE (weight M F G 1) (score ((F \ G) ∪ (G \ F)) F) := by
  let f := score ((F \ G) ∪ (G \ F)) F
  have hn {x : ℝ} (hx : x ≠ 0) (g : Mask p → ℝ) :
      interpE (interpWeight (giC M G) (giN M F G) x) g = interpE (weight M F G x) g := by
    rw [gi_monomial_eq M F G hx, interpE_scale _ _ (pow_ne_zero _ hx)]
  have hl (x : ℝ) (hx : x ∈ Set.Ioo (1 : ℝ) 2) : L ≤ interpVar (interpWeight (giC M G) (giN M F G) x) f := by
    have hx0 : x ≠ 0 := (lt_trans (by norm_num : (0 : ℝ) < 1) hx.1).ne'
    simpa only [interpVar, hn hx0] using h x hx
  have hs := interpE_endpoint (giC M G) (giN M F G) f (giCoeff_pos M G)
    (giK M F G : ℝ) (gi_degree_shift M F G hF hG) hL hl
  rw [hn (show (2 : ℝ) ≠ 0 by norm_num), hn (show (1 : ℝ) ≠ 0 by norm_num)] at hs
  exact hs

def giWeightEnd (B : Finset (Edge p)) (X : Mask p) : ℝ :=
  B.prod (fun e => if (e.1 ∈ X ↔ e.2 ∈ X) then 2 else 1)

theorem giWeight_one (M F G : Finset (Edge p)) (hG : G ⊆ M) (X : Mask p) :
    weight M F G 1 X = giWeightEnd G X := by
  unfold weight giWeightEnd
  rw [show edgeFactor F G 1 = fun e => if e ∈ G then (2 : ℝ) else 1 by
    funext e; by_cases hf : e ∈ F <;> by_cases hg : e ∈ G <;> simp [edgeFactor,hf,hg]]
  symm
  refine Finset.prod_subset_one_on_sdiff hG ?_ ?_
  · intro e he; simp [(Finset.mem_sdiff.mp he).2]
  · intro e he; simp [he]

theorem giWeight_two (M F G : Finset (Edge p)) (hF : F ⊆ M) (X : Mask p) :
    weight M F G 2 X = giWeightEnd F X := by
  unfold weight giWeightEnd
  rw [show edgeFactor F G 2 = fun e => if e ∈ F then (2 : ℝ) else 1 by
    funext e; by_cases hf : e ∈ F <;> by_cases hg : e ∈ G <;> norm_num [edgeFactor,hf,hg]]
  symm
  refine Finset.prod_subset_one_on_sdiff hF ?_ ?_
  · intro e he; simp [(Finset.mem_sdiff.mp he).2]
  · intro e he; simp [he]

end
end PEqualNP.Outside.L_lib_1849_aux

                                                                                   
namespace PEqualNP.Outside.L_lib_1849_aux

open PEqualNP.Outside.L_lib_1849.LocalFlip
open scoped BigOperators

noncomputable section
variable {p : ℕ}

def endpointMass (M B : Finset (Edge p)) (X : Mask p) : ℕ :=
  3 ^ (M.card - B.card) * B.prod (fun e => if (e.1 ∈ X ↔ e.2 ∈ X) then 4 else 2)

def endpointProb (M B : Finset (Edge p)) (e : Edge p) : ℝ :=
  ((Finset.univ.filter (fun X : Mask p => e.1 ∈ X ∧ e.2 ∈ X)).sum (endpointMass M B) : ℕ) /
    ((Finset.univ.sum (endpointMass M B) : ℕ) : ℝ)

def endpointBoth (e : Edge p) (X : Mask p) : ℝ :=
  if e.1 ∈ X ∧ e.2 ∈ X then 1 else 0

def endpointScale (M B : Finset (Edge p)) : ℝ :=
  (3 : ℝ) ^ (M.card - B.card) * (2 : ℝ) ^ B.card

theorem endpointMass_cast (M B : Finset (Edge p)) (X : Mask p) :
    (endpointMass M B X : ℝ) = endpointScale M B * giWeightEnd B X := by
  have h : (∏ e ∈ B, ((if (e.1 ∈ X ↔ e.2 ∈ X) then 4 else 2 : ℕ) : ℝ)) =
      (2 : ℝ) ^ B.card * giWeightEnd B X := by
    unfold giWeightEnd
    rw [← Finset.prod_const, ← Finset.prod_mul_distrib]
    apply Finset.prod_congr rfl
    intro e _
    split_ifs <;> norm_num
  unfold endpointMass endpointScale
  simp only [Nat.cast_mul, Nat.cast_pow, Nat.cast_prod, Nat.cast_ofNat, h]
  ring

theorem endpointProb_eq_E (M B : Finset (Edge p)) (e : Edge p) :
    endpointProb M B e = interpE (giWeightEnd B) (endpointBoth e) := by
  classical
  have h0 : endpointScale M B ≠ 0 := by unfold endpointScale; positivity
  have hmass : (fun X => (endpointMass M B X : ℝ)) = fun X => endpointScale M B * giWeightEnd B X :=
    funext (endpointMass_cast M B)
  rw [← interpE_scale (giWeightEnd B) (endpointBoth e) h0, ← hmass]
  unfold endpointProb interpE interpSum interpZ
  simp only [Nat.cast_sum]
  rw [Finset.sum_filter]
  congr 1
  apply Finset.sum_congr rfl
  intro X _
  unfold endpointBoth
  split_ifs <;> simp

private def endpointCompl (X : Mask p) : Mask p := Finset.univ \ X

private theorem endpointMem_compl (v : Fin p) (X : Mask p) :
    v ∈ endpointCompl X ↔ v ∉ X := by simp [endpointCompl]

private theorem endpointCompl_invol (X : Mask p) : endpointCompl (endpointCompl X) = X := by
  ext v
  simp only [endpointMem_compl, not_not]

private def endpointEquiv (p : ℕ) : Mask p ≃ Mask p where
  toFun := endpointCompl
  invFun := endpointCompl
  left_inv := endpointCompl_invol
  right_inv := endpointCompl_invol

private theorem endpointWeight_invar (B : Finset (Edge p)) (X : Mask p) :
    giWeightEnd B (endpointCompl X) = giWeightEnd B X := by
  unfold giWeightEnd
  apply Finset.prod_congr rfl
  intro e _
  simp only [endpointMem_compl]
  by_cases h1 : e.1 ∈ X <;> by_cases h2 : e.2 ∈ X <;> simp [h1, h2]

private theorem endpointEqual_split (e : Edge p) (X : Mask p) :
    equalTerm e X = endpointBoth e X + endpointBoth e (endpointCompl X) := by
  simp only [equalTerm, endpointBoth, endpointMem_compl]
  by_cases h1 : e.1 ∈ X <;> by_cases h2 : e.2 ∈ X <;> norm_num [h1, h2]

theorem endpointEqual_E (M B : Finset (Edge p)) (e : Edge p) :
    interpE (giWeightEnd B) (equalTerm e) = 2 * endpointProb M B e := by
  classical
  rw [endpointProb_eq_E]
  unfold interpE interpSum
  have inv : (∑ X : Mask p, giWeightEnd B X * endpointBoth e (endpointCompl X)) =
      ∑ X : Mask p, giWeightEnd B X * endpointBoth e X := by
    have h := (endpointEquiv p).sum_comp (fun X => giWeightEnd B X * endpointBoth e X)
    change (∑ X : Mask p, giWeightEnd B (endpointCompl X) * endpointBoth e (endpointCompl X)) = _ at h
    simpa only [endpointWeight_invar] using h
  simp_rw [endpointEqual_split, mul_add, Finset.sum_add_distrib, inv]
  ring

theorem endpointScore_E (M B H F : Finset (Edge p)) :
    interpE (giWeightEnd B) (score H F) =
      2 * H.sum (fun e => (if e ∈ F then (1 : ℝ) else -1) * endpointProb M B e) := by
  classical
  let W := giWeightEnd B
  let s (e : Edge p) := if e ∈ F then (1 : ℝ) else -1
  have hm : interpSum W (score H F) = ∑ e ∈ H, s e * interpSum W (equalTerm e) := by
    change (∑ X, W X * ∑ e ∈ H, s e * equalTerm e X) = _
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro e _
    unfold interpSum
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl (fun _ _ => by ring)
  change interpE W (score H F) = 2 * ∑ e ∈ H, s e * endpointProb M B e
  calc
    interpE W (score H F) = ∑ e ∈ H, s e * interpE W (equalTerm e) := by
      unfold interpE
      rw [hm]
      simp only [div_eq_mul_inv, Finset.sum_mul, mul_assoc]
    _ = _ := by
      simp only [W, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro e _
      rw [endpointEqual_E M B e]
      ring

theorem endpointProb_bounds (M B : Finset (Edge p)) (e : Edge p) :
    0 ≤ endpointProb M B e ∧ endpointProb M B e ≤ 1 := by
  rw [endpointProb_eq_E]
  have hw (X : Mask p) : 0 < giWeightEnd B X := by
    unfold giWeightEnd
    apply Finset.prod_pos
    intro e _
    split_ifs <;> norm_num
  have hz := interpZ_pos hw
  have hb (X : Mask p) : 0 ≤ endpointBoth e X ∧ endpointBoth e X ≤ 1 := by
    unfold endpointBoth
    split_ifs <;> norm_num
  unfold interpE
  constructor
  · apply div_nonneg _ hz.le
    exact Finset.sum_nonneg (fun X _ => mul_nonneg (hw X).le (hb X).1)
  · apply (div_le_iff₀ hz).2
    rw [one_mul]
    exact Finset.sum_le_sum (fun X _ => mul_le_of_le_one_right (hw X).le (hb X).2)

                                                                                
theorem endpointScore_diff (M F G H : Finset (Edge p)) (hF : F ⊆ M) (hG : G ⊆ M) :
    interpE (weight M F G 2) (score H F) - interpE (weight M F G 1) (score H F) =
      2 * H.sum (fun e => (if e ∈ F then (1 : ℝ) else -1) *
        (endpointProb M F e - endpointProb M G e)) := by
  rw [show weight M F G 2 = giWeightEnd F from funext (giWeight_two M F G hF),
      show weight M F G 1 = giWeightEnd G from funext (giWeight_one M F G hG),
      endpointScore_E M F H F, endpointScore_E M G H F]
  simp only [mul_sub, Finset.sum_sub_distrib]

theorem endpointGap_le (M F G : Finset (Edge p)) (e : Edge p) :
    |endpointProb M F e - endpointProb M G e| ≤ 1 := by
  obtain ⟨hf0, hf1⟩ := endpointProb_bounds M F e
  obtain ⟨hg0, hg1⟩ := endpointProb_bounds M G e
  exact abs_le.2 ⟨by linarith, by linarith⟩

end
end PEqualNP.Outside.L_lib_1849_aux

                                                                               
namespace PEqualNP.Outside.L_lib_1849_aux
open PEqualNP.Outside.L_lib_1849.LocalFlip
open scoped BigOperators
noncomputable section
variable {p : ℕ}

def qMass (M B : Finset (Edge p)) (X : Mask p) : ℕ :=
  letI : ∀ P : Prop, Decidable P := Classical.propDecidable
  3 ^ (M.card - B.card) * B.prod (fun e => if (e.1 ∈ X ↔ e.2 ∈ X) then 4 else 2)

def qP (M B : Finset (Edge p)) (e : Edge p) : ℚ :=
  letI : ∀ P : Prop, Decidable P := Classical.propDecidable
  (((Finset.univ.filter (fun X : Mask p => e.1 ∈ X ∧ e.2 ∈ X)).sum (qMass M B) : ℕ) : ℚ) /
    ((Finset.univ.sum (qMass M B) : ℕ) : ℚ)

theorem qMass_eq_endpointMass (M B : Finset (Edge p)) (X : Mask p) :
    qMass M B X = endpointMass M B X := by
  unfold qMass endpointMass
  apply congrArg (fun n : ℕ => 3 ^ (M.card - B.card) * n)
  apply Finset.prod_congr rfl
  intro e _
  by_cases he : (e.1 ∈ X ↔ e.2 ∈ X)
  · simp only [if_pos he]
  · simp only [if_neg he]

theorem qP_cast_real (M B : Finset (Edge p)) (e : Edge p) :
    (qP M B e : ℝ) = endpointProb M B e := by
  have hm : qMass M B = endpointMass M B := funext (qMass_eq_endpointMass M B)
  have hf : (letI : ∀ P : Prop, Decidable P := Classical.propDecidable;
              (Finset.univ : Finset (Mask p)).filter (fun X => e.1 ∈ X ∧ e.2 ∈ X)) =
      (Finset.univ : Finset (Mask p)).filter (fun X => e.1 ∈ X ∧ e.2 ∈ X) := by
    ext X
    simp only [Finset.mem_filter]
  simp only [qP, endpointProb, Rat.cast_div, Rat.cast_natCast, hm, hf]

theorem qP_bounds (M B : Finset (Edge p)) (e : Edge p) :
    0 ≤ qP M B e ∧ qP M B e ≤ 1 := by
  have hr := endpointProb_bounds M B e
  rw [← qP_cast_real] at hr
  exact ⟨by exact_mod_cast hr.1, by exact_mod_cast hr.2⟩

theorem q_gap_cast_real (M F G : Finset (Edge p)) (e : Edge p) :
    ((|qP M F e - qP M G e| : ℚ) : ℝ) = |endpointProb M F e - endpointProb M G e| := by
  simp only [Rat.cast_abs, Rat.cast_sub, qP_cast_real]

theorem q_first_of_real (M F G H : Finset (Edge p)) (D : ℕ)
    (h : (2 : ℝ) * (H.card : ℝ) ≤ (D : ℝ) * H.sum
      (fun e => |endpointProb M F e - endpointProb M G e|)) :
    (2 : ℚ) * (H.card : ℚ) ≤ (D : ℚ) * H.sum
      (fun e => |qP M F e - qP M G e|) := by
  apply (Rat.cast_le (K := ℝ)).mp
  simpa only [Rat.cast_mul, Rat.cast_ofNat, Rat.cast_natCast, Rat.cast_sum, q_gap_cast_real] using h

theorem q_abs_threshold_iff_real (D c : ℕ) (x : ℚ) :
    (1 ≤ (c : ℚ) * (D : ℚ) * |x|) ↔ (1 ≤ (c : ℝ) * (D : ℝ) * |(x : ℝ)|) := by
  rw [← Rat.cast_le (K := ℝ)]
  simp only [Rat.cast_one, Rat.cast_mul, Rat.cast_natCast, Rat.cast_abs]

theorem q_threshold_iff_real (M F G : Finset (Edge p)) (D : ℕ) (e : Edge p) :
    (1 ≤ (D : ℚ) * |qP M F e - qP M G e|) ↔
      (1 ≤ (D : ℝ) * |endpointProb M F e - endpointProb M G e|) := by
  simpa only [Nat.cast_one, one_mul, Rat.cast_sub, qP_cast_real] using
    q_abs_threshold_iff_real D 1 (qP M F e - qP M G e)

end
end PEqualNP.Outside.L_lib_1849_aux

                                                                      
                                                                    
                                                                          

namespace PEqualNP.Outside.L_lib_1849_aux
open PEqualNP.Outside.L_lib_1849.LocalFlip
open scoped BigOperators
noncomputable section

variable {p : Nat}

private def coreH (F G : Finset (Edge p)) := (F \ G) ∪ (G \ F)
private def coreSign (F : Finset (Edge p)) (e : Edge p) : ℝ :=
  if e ∈ F then 1 else -1

private theorem graph_variance_bridge (d : Nat) (M F G : Finset (Edge p))
    (hM : M ⊆ (Finset.univ : Finset (Edge p)).filter (fun e => e.1 < e.2))
    (hdeg : ∀ v : Fin p,
      (M.filter (fun e => e.1 = v ∨ e.2 = v)).card ≤ d)
    (hF : F ⊆ M) (hG : G ⊆ M)
    (x : ℝ) (hx1 : 1 ≤ x) (hx2 : x ≤ 2) :
    ((coreH F G).card : ℝ) /
        ((4 : ℝ) * (d + 1 : ℝ) ^ 2 * 4 ^ d) ≤
      interpVar (weight M F G x) (score (coreH F G) F) := by
  have hHM : coreH F G ⊆ M := by
    intro e he
    rcases Finset.mem_union.mp he with h | h
    · exact hF (Finset.mem_sdiff.mp h).1
    · exact hG (Finset.mem_sdiff.mp h).1
  simpa only [Nat.cast_add, Nat.cast_one] using
    PEqualNP.Outside.L_lib_1849.LocalFlip.graph_variance_all M F G (coreH F G) d hHM hM hdeg x hx1 hx2

private theorem core_stability (d : Nat) (M F G : Finset (Edge p))
    (hM : M ⊆ (Finset.univ : Finset (Edge p)).filter (fun e => e.1 < e.2))
    (hdeg : ∀ v : Fin p,
      (M.filter (fun e => e.1 = v ∨ e.2 = v)).card ≤ d)
    (hF : F ⊆ M) (hG : G ⊆ M) :
    (2 : ℝ) * ((coreH F G).card : ℝ) ≤
      ((64 * (d + 1) ^ 2 * 4 ^ d : Nat) : ℝ) *
        (coreH F G).sum (fun e => |endpointProb M F e - endpointProb M G e|) := by
  classical
  let H := coreH F G
  let K : ℝ := (4 : ℝ) * (d + 1 : ℝ) ^ 2 * 4 ^ d
  have hK : 0 < K := by dsimp [K]; positivity
  have hvar (x : ℝ) (hx : x ∈ Set.Ioo (1 : ℝ) 2) :
      (H.card : ℝ) / K ≤
        interpVar (weight M F G x) (score H F) := by
    exact graph_variance_bridge d M F G hM hdeg hF hG x hx.1.le hx.2.le
  have hH0 : 0 ≤ (H.card : ℝ) / K :=
    div_nonneg (Nat.cast_nonneg _) hK.le
  have hshift := gi_endpoint_ge M F G hF hG hH0 hvar
  change (H.card : ℝ) / K / 2 ≤
    interpE (weight M F G 2) (score (coreH F G) F) -
      interpE (weight M F G 1) (score (coreH F G) F) at hshift
  rw [endpointScore_diff M F G (coreH F G) hF hG] at hshift
  change (H.card : ℝ) / K / 2 ≤
    2 * H.sum (fun e => coreSign F e *
      (endpointProb M F e - endpointProb M G e)) at hshift
  have hsum : H.sum (fun e =>
      coreSign F e * (endpointProb M F e - endpointProb M G e)) ≤
      H.sum (fun e => |endpointProb M F e - endpointProb M G e|) := by
    apply Finset.sum_le_sum
    intro e he
    by_cases hf : e ∈ F
    · simp only [coreSign, if_pos hf, one_mul]
      exact le_abs_self _
    · simp only [coreSign, if_neg hf, neg_one_mul]
      exact neg_le_abs _
  have hD : ((64 * (d + 1) ^ 2 * 4 ^ d : Nat) : ℝ) = 16 * K := by
    dsimp [K]
    push_cast
    ring
  rw [hD]
                                                                   
                                                                 
  have hnonneg : 0 ≤ (H.card : ℝ) := Nat.cast_nonneg _
  have hmain : (H.card : ℝ) / K ≤
      4 * H.sum (fun e => |endpointProb M F e - endpointProb M G e|) := by
    nlinarith [hshift, hsum]
  have hmult : (H.card : ℝ) ≤
      4 * K * H.sum (fun e => |endpointProb M F e - endpointProb M G e|) := by
    calc
      (H.card : ℝ) = K * ((H.card : ℝ) / K) := by
        field_simp [hK.ne']
      _ ≤ K * (4 * H.sum (fun e => |endpointProb M F e - endpointProb M G e|)) :=
        mul_le_mul_of_nonneg_left hmain hK.le
      _ = _ := by ring
  nlinarith [hmult]

end
end PEqualNP.Outside.L_lib_1849_aux

                                                                                  
                                                                                  
                                                                                    
namespace PEqualNP.Outside.L_lib_1849_aux

open PEqualNP.Outside.L_lib_1849.LocalFlip
open scoped BigOperators
noncomputable section
variable {p : Nat}

                                                                          
                                                                            
def postedP (M B : Finset (Edge p)) (e : Edge p) : ℚ :=
  letI : ∀ P : Prop, Decidable P := Classical.propDecidable
  let mass := fun (X : Mask p) =>
    3 ^ (M.card - B.card) *
      B.prod (fun a => if (a.1 ∈ X ↔ a.2 ∈ X) then 4 else 2)
  (((Finset.univ.filter (fun X : Mask p => e.1 ∈ X ∧ e.2 ∈ X)).sum mass : Nat) : ℚ) /
    ((Finset.univ.sum mass : Nat) : ℚ)

                                                                            
                                                                 
theorem postedMass_eq_qMass (M B : Finset (Edge p)) (X : Mask p) :
    (letI : ∀ P : Prop, Decidable P := Classical.propDecidable;
      3 ^ (M.card - B.card) *
        B.prod (fun a => if (a.1 ∈ X ↔ a.2 ∈ X) then 4 else 2)) =
      qMass M B X := by
  unfold qMass
  apply congrArg (fun n : Nat => 3 ^ (M.card - B.card) * n)
  apply Finset.prod_congr rfl
  intro a _
  by_cases heq : (a.1 ∈ X ↔ a.2 ∈ X)
  · simp only [if_pos heq]
  · simp only [if_neg heq]

                                                                      
                                                                          
                                                                           
theorem postedP_eq_qP (M B : Finset (Edge p)) (e : Edge p) :
    postedP M B e = qP M B e := by
  classical
  have hf : (letI : ∀ P : Prop, Decidable P := Classical.propDecidable;
              (Finset.univ : Finset (Mask p)).filter
                (fun X => e.1 ∈ X ∧ e.2 ∈ X)) =
      (Finset.univ : Finset (Mask p)).filter
        (fun X => e.1 ∈ X ∧ e.2 ∈ X) := by
    ext X
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  have hm : (fun X : Mask p =>
      (letI : ∀ P : Prop, Decidable P := Classical.propDecidable;
        3 ^ (M.card - B.card) *
          B.prod (fun a => if (a.1 ∈ X ↔ a.2 ∈ X) then 4 else 2))) =
      qMass M B := by
    funext X
    exact postedMass_eq_qMass M B X
  unfold postedP qP
  simp only [hf, hm]

                                                                            
                                                                        
theorem bad_filter_eq {α : Type*} [DecidableEq α]
    (M E : Finset α) (D : Nat) (a f g : α → ℚ)
    (hfg : ∀ e, f e = g e) :
    (letI : ∀ P : Prop, Decidable P := Classical.propDecidable;
      (M \ E).filter (fun e => 1 ≤ (2 : ℚ) * (D : ℚ) * |a e - f e|)) =
      (M \ E).filter (fun e => 1 ≤ (2 : ℚ) * (D : ℚ) * |a e - g e|) := by
  classical
  ext e
  simp only [Finset.mem_filter, Finset.mem_sdiff, hfg]

end
end PEqualNP.Outside.L_lib_1849_aux

                                                                          
                                                                          
theorem PEqualNP.Outside.L_lib_1849 :
letI : ∀ P : Prop, Decidable P := Classical.propDecidable
∀ (p d : Nat),
let V := Fin p
let Edge := V × V
let Mask := Finset V
let allEdges := (Finset.univ : Finset Edge).filter (fun e => e.1 < e.2)
∀ M : Finset Edge, M ⊆ allEdges →
(∀ v : V, (M.filter (fun e => e.1 = v ∨ e.2 = v)).card ≤ d) →
let D : Nat := 64 * (d+1)^2 * 4^d
let mass := fun (F : Finset Edge) (X : Mask) =>
  3^(M.card-F.card) * F.prod (fun e => if (e.1 ∈ X ↔ e.2 ∈ X) then 4 else 2)
let P := fun (F : Finset Edge) (e : Edge) =>
  (((Finset.univ.filter (fun X : Mask => e.1 ∈ X ∧ e.2 ∈ X)).sum (mass F) : Nat) : ℚ) /
  ((Finset.univ.sum (mass F) : Nat) : ℚ)
∀ F ⊆ M, ∀ G ⊆ M,
let H := (F \ G) ∪ (G \ F)
let gap := fun e => abs (P F e - P G e)
(2 * (H.card : ℚ) ≤ (D : ℚ) * H.sum gap) ∧
(H.card ≤ D * (H.filter (fun e => 1 ≤ (D : ℚ) * gap e)).card) ∧
(∀ (a : Edge → ℚ) (E : Finset Edge) (h : Nat), E ⊆ M →
  let bad := fun B : Finset Edge =>
    ((M \ E).filter (fun e => 1 ≤ (2 : ℚ) * (D : ℚ) * abs (a e - P B e))).card
  bad F ≤ h → bad G ≤ h → H.card ≤ D * (2*h+E.card)) := by
  intro p d
  dsimp only
  intro M hM hdeg
  intro F hF G hG
  let D : Nat := 64 * (d + 1) ^ 2 * 4 ^ d
  let H : Finset (Fin p × Fin p) := (F \ G) ∪ (G \ F)
  have hHM : H ⊆ M := by
    intro e he
    rcases Finset.mem_union.mp he with he | he
    · exact hF (Finset.mem_sdiff.mp he).1
    · exact hG (Finset.mem_sdiff.mp he).1
  have hHcore : H = PEqualNP.Outside.L_lib_1849_aux.coreH F G := by
    ext e
    simp only [H, PEqualNP.Outside.L_lib_1849_aux.coreH,
      Finset.mem_union, Finset.mem_sdiff]
  have hfirstReal := PEqualNP.Outside.L_lib_1849_aux.core_stability
    (p := p) d M F G
    (by convert hM)
    (by convert hdeg)
    hF hG
  have hfirstQ : (2 : ℚ) * (H.card : ℚ) ≤ (D : ℚ) *
      H.sum (fun e => |PEqualNP.Outside.L_lib_1849_aux.qP M F e -
        PEqualNP.Outside.L_lib_1849_aux.qP M G e|) :=
    PEqualNP.Outside.L_lib_1849_aux.q_first_of_real M F G H D
      (by
        rw [hHcore]
        simpa only [D] using hfirstReal)
  have hgap (e : Fin p × Fin p) (_he : e ∈ H) :
      |PEqualNP.Outside.L_lib_1849_aux.qP M F e -
        PEqualNP.Outside.L_lib_1849_aux.qP M G e| ≤ (1 : ℚ) := by
    obtain ⟨hf0, hf1⟩ := PEqualNP.Outside.L_lib_1849_aux.qP_bounds M F e
    obtain ⟨hg0, hg1⟩ := PEqualNP.Outside.L_lib_1849_aux.qP_bounds M G e
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  have hsecondQ := PEqualNP.Outside.L_lib_1849_aux.first_implies_second_rat
    H D (fun e => |PEqualNP.Outside.L_lib_1849_aux.qP M F e -
      PEqualNP.Outside.L_lib_1849_aux.qP M G e|) hgap hfirstQ
  let HR : Finset (Fin p × Fin p) :=
    (letI : ∀ P : Prop, Decidable P := Classical.propDecidable;
      (F \ G) ∪ (G \ F))
  let PR := PEqualNP.Outside.L_lib_1849_aux.postedP M
  have hHR : HR = H := by
    ext e
    simp only [HR, H, Finset.mem_union, Finset.mem_sdiff]
  have hPR (B : Finset (Fin p × Fin p)) (e : Fin p × Fin p) :
      PR B e = PEqualNP.Outside.L_lib_1849_aux.qP M B e :=
    PEqualNP.Outside.L_lib_1849_aux.postedP_eq_qP M B e
  refine ⟨?_, ?_, ?_⟩
  · change (2 : ℚ) * (HR.card : ℚ) ≤ (D : ℚ) * HR.sum (fun e => |PR F e - PR G e|)
    simpa only [hHR, hPR] using hfirstQ
  · let TR := (letI : ∀ P : Prop, Decidable P := Classical.propDecidable;
      HR.filter (fun e => 1 ≤ (D : ℚ) * |PR F e - PR G e|))
    have hTR : TR = H.filter (fun e => 1 ≤ (D : ℚ) *
        |PEqualNP.Outside.L_lib_1849_aux.qP M F e - PEqualNP.Outside.L_lib_1849_aux.qP M G e|) := by
      ext e
      simp only [TR, Finset.mem_filter, hHR, hPR]
    change HR.card ≤ D * TR.card
    rw [hHR, hTR]
    exact hsecondQ
  · intro a E h hEM hbadF hbadG
    change HR.card ≤ D * (2 * h + E.card)
    rw [hHR]
    exact PEqualNP.Outside.L_lib_1849_aux.second_implies_third_rat
      M H E D h
      (PEqualNP.Outside.L_lib_1849_aux.qP M F)
      (PEqualNP.Outside.L_lib_1849_aux.qP M G)
      a hHM hEM hsecondQ
      (by
        let BR := (letI : ∀ P : Prop, Decidable P := Classical.propDecidable;
          (M \ E).filter (fun e => 1 ≤ (2 : ℚ) * (D : ℚ) * |a e - PR F e|))
        change BR.card ≤ h at hbadF
        have heq := PEqualNP.Outside.L_lib_1849_aux.bad_filter_eq M E D a
          (PR F) (PEqualNP.Outside.L_lib_1849_aux.qP M F) (hPR F)
        change BR = _ at heq
        rw [heq] at hbadF
        exact hbadF)
      (by
        let BR := (letI : ∀ P : Prop, Decidable P := Classical.propDecidable;
          (M \ E).filter (fun e => 1 ≤ (2 : ℚ) * (D : ℚ) * |a e - PR G e|))
        change BR.card ≤ h at hbadG
        have heq := PEqualNP.Outside.L_lib_1849_aux.bad_filter_eq M E D a
          (PR G) (PEqualNP.Outside.L_lib_1849_aux.qP M G) (hPR G)
        change BR = _ at heq
        rw [heq] at hbadG
        exact hbadG)
