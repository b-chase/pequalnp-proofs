import Mathlib.Data.Fintype.Pi
import Mathlib.Data.List.OfFn
import Mathlib.Data.List.Sublists
import Mathlib.Data.Nat.Bitwise
import Mathlib.Tactic.ByContra
import Mathlib.Tactic.GRewrite
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.SplitIfs
import Mathlib.Tactic.Tauto
import PEqualNP.Defs

namespace PEqualNP.Outside.V_meta_79364__k12_aux

open PEqualNP.MetaComplexity PEqualNP.CircuitLowerBounds

def mask256 : Nat := 2 ^ 256 - 1

def negD (d w : Nat) : Nat := (w ^^^ mask256) &&& d
def andD (d a b : Nat) : Nat := (a &&& b) &&& d
def orD (d a b : Nat) : Nat := (a ||| b) &&& d
def binD (d : Nat) (isOr : Bool) (a b : Nat) : Nat := if isOr then orD d a b else andD d a b

def kept {α : Type} (b : Bool) (x : α) (xs : List α) : List α :=
  if b then x :: xs else xs

def RunD (d y : Nat) (t : ℕ) (ws : List Nat) : Prop :=
  ∀ P : ℕ → List Nat → Prop, P 0 [y] →
    (∀ {s xs zs}, List.Perm xs zs → P s xs → P s zs) →
    (∀ {s a r} (save : Bool),
      negD d a ≠ 0 → negD d a ≠ d → negD d a ∉ (a :: r) →
      P s (negD d a :: kept save a r) → P (s + 1) (a :: r)) →
    (∀ {s a b r} (c ka kb : Bool),
      (if c then andD d a b else orD d a b) ≠ 0 →
      (if c then andD d a b else orD d a b) ≠ d →
      (if c then andD d a b else orD d a b) ∉ (a :: b :: r) →
      P s ((if c then andD d a b else orD d a b) :: kept ka a (kept kb b r)) →
      P (s + 1) (a :: b :: r)) → P t ws

section
variable {d y : Nat}

theorem Run.done : RunD d y 0 [y] := fun _ dn _ _ _ => dn
theorem Run.perm {s xs zs} (p : List.Perm xs zs) (h : RunD d y s xs) :
    RunD d y s zs := fun P dn q u b => q p (h P dn q u b)
theorem Run.one {s a r} (save : Bool)
    (h0 : negD d a ≠ 0) (hd : negD d a ≠ d) (hm : negD d a ∉ (a :: r))
    (h : RunD d y s (negD d a :: kept save a r)) :
    RunD d y (s + 1) (a :: r) := fun P dn q u b => u save h0 hd hm (h P dn q u b)
theorem Run.two {s a b r} (c ka kb : Bool)
    (h0 : (if c then andD d a b else orD d a b) ≠ 0)
    (hd : (if c then andD d a b else orD d a b) ≠ d)
    (hm : (if c then andD d a b else orD d a b) ∉ (a :: b :: r))
    (h : RunD d y s ((if c then andD d a b else orD d a b) :: kept ka a (kept kb b r))) :
    RunD d y (s + 1) (a :: b :: r) := fun P dn q u v => v c ka kb h0 hd hm (h P dn q u v)

theorem Run.fold {P : ∀ t ws, RunD d y t ws → Prop}
    (done : P 0 [y] Run.done)
    (perm : ∀ {s xs zs} (hp : List.Perm xs zs) (h : RunD d y s xs),
      P s xs h → P s zs (Run.perm hp h))
    (one : ∀ {s a r} (save : Bool)
      (h0 : negD d a ≠ 0) (hd : negD d a ≠ d) (hm : negD d a ∉ (a :: r))
      (h : RunD d y s (negD d a :: kept save a r)),
      P _ _ h → P _ _ (Run.one save h0 hd hm h))
    (two : ∀ {s a b r} (c ka kb : Bool)
      (h0 : (if c then andD d a b else orD d a b) ≠ 0)
      (hd : (if c then andD d a b else orD d a b) ≠ d)
      (hm : (if c then andD d a b else orD d a b) ∉ (a :: b :: r))
      (h : RunD d y s ((if c then andD d a b else orD d a b) :: kept ka a (kept kb b r))),
      P _ _ h → P _ _ (Run.two c ka kb h0 hd hm h))
    {t ws} (h : RunD d y t ws) : P t ws h := by
  have hex := h (fun s xs => ∃ h' : RunD d y s xs, P s xs h')
    ⟨Run.done, done⟩
    (fun hp ⟨h', ih⟩ => ⟨Run.perm hp h', perm hp h' ih⟩)
    (fun k h0 hd hm ⟨h', ih⟩ => ⟨Run.one k h0 hd hm h', one k h0 hd hm h' ih⟩)
    (fun c a b h0 hd hm ⟨h', ih⟩ => ⟨Run.two c a b h0 hd hm h', two c a b h0 hd hm h' ih⟩)
  exact hex.elim fun _ hp => hp
end

theorem kept_map {α β : Type} (e : α → β) (b : Bool) (x : α) (xs : List α) :
    (kept b x xs).map e = kept b (e x) (xs.map e) := by cases b <;> simp [kept]

theorem mem_kept {α : Type} (b : Bool) (x a : α) (xs : List α) :
    a ∈ kept b x xs ↔ (b = true ∧ a = x) ∨ a ∈ xs := by cases b <;> simp [kept]

theorem nodup_kept {α : Type} (b : Bool) (x : α) (xs : List α) (h : xs.Nodup) (hx : x ∉ xs) :
    (kept b x xs).Nodup := by
  cases b
  · simpa [kept] using h
  · simpa [kept] using And.intro hx h

theorem keep_perm {α : Type} {xs ys : List α} (p : xs.Perm ys) (b : Bool) (a : α) :
    (kept b a xs).Perm (kept b a ys) := by cases b <;> simpa [kept] using p

theorem run_len {d y s xs} (h : RunD d y s xs) :
    xs.length ≤ s + 1 := by
  induction h using Run.fold with
  | done => simp
  | perm hp _ ih => rwa [← hp.length_eq]
  | one save _ _ _ _ ih => cases save <;> simp_all [kept] <;> omega
  | two conj ka kb _ _ _ _ ih => cases ka <;> cases kb <;> simp_all [kept] <;> omega

theorem zero_done {d y t ws} (h : RunD d y t ws) :
    t = 0 → ws = [y] := by
  induction h using Run.fold with
  | done => simp
  | perm p _ ih => intro ht; rw [ih ht] at p; exact List.perm_singleton.1 p.symm
  | one => simp
  | two => simp

def IsConst (d w : Nat) : Prop := (w &&& d) = 0 ∨ (w &&& d) = d
def isConstB (d w : Nat) : Bool := (w &&& d == 0) || (w &&& d == d)

theorem isConstB_iff (d w : Nat) : isConstB d w = true ↔ IsConst d w := by
  simp [isConstB, IsConst]

def Avail (d : Nat) (bank : List Nat) (w : Nat) : Prop :=
  IsConst d w ∨ ∃ v ∈ bank, (v &&& d) = (w &&& d)

def availB (d : Nat) (bank : List Nat) (w : Nat) : Bool :=
  let m := w &&& d
  m == 0 || m == d || bank.any (fun v => (v &&& d) == m)

theorem availB_iff (d : Nat) (bank : List Nat) (w : Nat) :
    availB d bank w = true ↔ Avail d bank w := by
  simp [availB, Avail, IsConst, or_assoc]

def NatReach (d : Nat) (roots : List Nat) : Nat → List Nat → Prop
  | 0, bank => bank = roots
  | p + 1, bank =>
    (∃ b a, bank = negD d a :: b ∧ NatReach d roots p b ∧ Avail d b a) ∨
    (∃ b a c op, bank = binD d op a c :: b ∧ NatReach d roots p b ∧ Avail d b a ∧ Avail d b c)

def Lower (d : Nat) (roots : List Nat) (T : Nat) (L : Nat) : Prop :=
  ∀ p bank, NatReach d roots p bank → Avail d bank T → L ≤ p

theorem mask256_bit (i : Nat) : mask256.testBit i = decide (i < 256) := by
  rw [mask256, Nat.testBit_two_pow_sub_one]

theorem negD_and_sub {d d1 : Nat} (hd : d &&& mask256 = d) (hsub : d &&& d1 = d) (a : Nat) :
    negD d1 a &&& d = negD d a := by
  apply Nat.eq_of_testBit_eq; intro i
  have h1 := congrArg (fun v => v.testBit i) hd
  have h2 := congrArg (fun v => v.testBit i) hsub
  simp only [negD, Nat.testBit_and, Nat.testBit_xor] at *
  cases hi : d.testBit i <;> simp_all

theorem andD_and_sub {d d1 : Nat} (hsub : d &&& d1 = d) (a b : Nat) :
    andD d1 a b &&& d = andD d a b := by
  apply Nat.eq_of_testBit_eq; intro i
  have h2 := congrArg (fun v => v.testBit i) hsub
  simp only [andD, Nat.testBit_and] at *
  cases hi : d.testBit i <;> simp_all

theorem orD_and_sub {d d1 : Nat} (hsub : d &&& d1 = d) (a b : Nat) :
    orD d1 a b &&& d = orD d a b := by
  apply Nat.eq_of_testBit_eq; intro i
  have h2 := congrArg (fun v => v.testBit i) hsub
  simp only [orD, Nat.testBit_and, Nat.testBit_or] at *
  cases hi : d.testBit i <;> simp_all

theorem negD_const {d : Nat} (hd : d &&& mask256 = d) {a : Nat} (hc : IsConst d a) :
    IsConst d (negD d a) := by
  rcases hc with h0 | h1
  · right; apply Nat.eq_of_testBit_eq; intro i
    have h0i := congrArg (fun v => v.testBit i) h0
    have hdi := congrArg (fun v => v.testBit i) hd
    simp only [negD, Nat.testBit_and, Nat.testBit_xor, Nat.zero_testBit] at *
    cases h1' : d.testBit i <;> cases h2' : a.testBit i <;> simp_all
  · left; apply Nat.eq_of_testBit_eq; intro i
    have h1i := congrArg (fun v => v.testBit i) h1
    have hdi := congrArg (fun v => v.testBit i) hd
    simp only [negD, Nat.testBit_and, Nat.testBit_xor, Nat.zero_testBit] at *
    cases h1' : d.testBit i <;> cases h2' : a.testBit i <;> simp_all

theorem binD_const_left {d : Nat} {a b : Nat} (op : Bool) (hc : IsConst d a) :
    (binD d op a b &&& d = 0) ∨ (binD d op a b &&& d = d) ∨ (binD d op a b &&& d = b &&& d) := by
  rcases hc with h0 | h1
  · cases op
    · left; apply Nat.eq_of_testBit_eq; intro i
      have h0i := congrArg (fun v => v.testBit i) h0
      simp only [binD, andD, Nat.testBit_and, Nat.zero_testBit, ite_false] at *
      cases h1' : d.testBit i <;> cases h2' : a.testBit i <;> simp_all
    · right; right; apply Nat.eq_of_testBit_eq; intro i
      have h0i := congrArg (fun v => v.testBit i) h0
      simp only [binD, orD, Nat.testBit_and, Nat.testBit_or, Nat.zero_testBit, ite_true] at *
      cases h1' : d.testBit i <;> cases h2' : a.testBit i <;> simp_all
  · cases op
    · right; right; apply Nat.eq_of_testBit_eq; intro i
      have h1i := congrArg (fun v => v.testBit i) h1
      simp only [binD, andD, Nat.testBit_and, ite_false] at *
      cases h1' : d.testBit i <;> cases h2' : a.testBit i <;> simp_all
    · right; left; apply Nat.eq_of_testBit_eq; intro i
      have h1i := congrArg (fun v => v.testBit i) h1
      simp only [binD, orD, Nat.testBit_and, Nat.testBit_or, ite_true] at *
      cases h1' : d.testBit i <;> cases h2' : a.testBit i <;> simp_all

theorem binD_comm (d : Nat) (op : Bool) (a b : Nat) : binD d op a b = binD d op b a := by
  cases op <;> simp [binD, andD, orD, Nat.and_comm, Nat.or_comm]

theorem avail_cons {d : Nat} {bank : List Nat} (z w : Nat) (h : Avail d bank w) :
    Avail d (z :: bank) w := by
  rcases h with hc | ⟨v, hv, he⟩
  · exact Or.inl hc
  · exact Or.inr ⟨v, List.mem_cons_of_mem _ hv, he⟩

theorem avail_of_eq {d : Nat} {bank : List Nat} {v w : Nat}
    (he : v &&& d = w &&& d) (h : Avail d bank v) : Avail d bank w := by
  rcases h with (h0 | h1) | ⟨u, hu, hue⟩
  · exact Or.inl (Or.inl (he.symm.trans h0))
  · exact Or.inl (Or.inr (he.symm.trans h1))
  · exact Or.inr ⟨u, hu, hue.trans he⟩

theorem countP_kept_ge {α : Type} (p : α → Bool) (b : Bool) (a : α) (xs : List α) :
    xs.countP p ≤ (kept b a xs).countP p := by
  cases b <;> simp [kept, List.countP_cons] <;> split <;> omega

theorem contraction {d d1 T : Nat} (hd : d &&& mask256 = d) (hsub : d &&& d1 = d)
    (hnc : ¬ IsConst d T) {s ws} (h : RunD d1 T s ws) {roots p bank}
    (hp : NatReach d roots p bank) (hs : ∀ w ∈ ws, Avail d bank w) :
    ∃ q next, NatReach d roots q next ∧ Avail d next T ∧
      q + ws.countP (isConstB d) ≤ p + s := by
  induction h using Run.fold generalizing p bank with
  | done =>
    have hfalse : isConstB d T = false := by
      cases hc : isConstB d T with
      | false => rfl
      | true => exact absurd ((isConstB_iff d T).1 hc) hnc
    exact ⟨p, bank, hp, hs T (by simp), by simp [hfalse]⟩
  | perm eq _ ih =>
    obtain ⟨q, next, hq, ht, hle⟩ := ih hp (fun w hw => hs w (eq.mem_iff.1 hw))
    rw [eq.countP_eq] at hle
    exact ⟨q, next, hq, ht, hle⟩
  | @one s a r save _ _ _ _ ih =>
    have ha := hs a List.mem_cons_self
    by_cases hca : IsConst d a
    · have hc_neg : IsConst d (negD d1 a) := by
        have e := negD_and_sub hd hsub a
        rcases negD_const hd hca with h0 | h1
        · exact Or.inl (e.trans (by simpa [negD, Nat.and_assoc, Nat.and_self] using h0))
        · exact Or.inr (e.trans (by simpa [negD, Nat.and_assoc, Nat.and_self] using h1))
      have hs' : ∀ w ∈ negD d1 a :: kept save a r, Avail d bank w := by
        intro w hw; rcases List.mem_cons.1 hw with rfl | hw
        · exact Or.inl hc_neg
        · exact hs w (by rw [mem_kept] at hw; rcases hw with ⟨_, rfl⟩ | hw <;> simp [hw])
      obtain ⟨q, next, hq, ht, hle⟩ := ih hp hs'
      have h1 : isConstB d (negD d1 a) = true := (isConstB_iff _ _).2 hc_neg
      have h2 : isConstB d a = true := (isConstB_iff _ _).2 hca
      have hk := countP_kept_ge (isConstB d) save a r
      simp only [List.countP_cons, h1, h2, ite_true] at hle ⊢
      exact ⟨q, next, hq, ht, by omega⟩
    · have hreach' : NatReach d roots (p + 1) (negD d a :: bank) := Or.inl ⟨bank, a, rfl, hp, ha⟩
      have hneg_av : Avail d (negD d a :: bank) (negD d1 a) :=
        Or.inr ⟨negD d a, List.mem_cons_self, by rw [negD_and_sub hd hsub a]; simp [negD, Nat.and_assoc, Nat.and_self]⟩
      have hs' : ∀ w ∈ negD d1 a :: kept save a r, Avail d (negD d a :: bank) w := by
        intro w hw; rcases List.mem_cons.1 hw with rfl | hw
        · exact hneg_av
        · exact avail_cons _ _ (hs w (by rw [mem_kept] at hw; rcases hw with ⟨_, rfl⟩ | hw <;> simp [hw]))
      obtain ⟨q, next, hq, ht, hle⟩ := ih hreach' hs'
      have h2 : isConstB d a = false := by
        cases h : isConstB d a with | false => rfl | true => exact absurd ((isConstB_iff _ _).1 h) hca
      have hk := countP_kept_ge (isConstB d) save a r
      simp only [List.countP_cons, h2, Bool.false_eq_true, ite_false] at hle ⊢
      exact ⟨q, next, hq, ht, by omega⟩
  | @two s a b r conj ka kb _ _ _ _ ih =>
    have ha := hs a List.mem_cons_self
    have hb := hs b (List.mem_cons_of_mem _ List.mem_cons_self)
    set z1 := if conj then andD d1 a b else orD d1 a b
    set z0 := binD d (!conj) a b
    have hz_eq : z1 &&& d = z0 &&& d := by
      cases conj
      · simp only [z1, z0, Bool.false_eq_true, ite_false, Bool.not_false, binD, ite_true]
        rw [orD_and_sub hsub]; simp [orD, Nat.and_assoc, Nat.and_self]
      · simp only [z1, z0, ite_true, Bool.not_true, Bool.false_eq_true, binD, ite_false]
        rw [andD_and_sub hsub]; simp [andD, Nat.and_assoc, Nat.and_self]
    by_cases hcab : IsConst d a ∨ IsConst d b
    · have hz_av : Avail d bank z1 := by
        apply avail_of_eq hz_eq.symm
        rcases hcab with hca | hcb
        · rcases binD_const_left (!conj) hca with h0 | h1 | he
          · exact Or.inl (Or.inl h0)
          · exact Or.inl (Or.inr h1)
          · exact avail_of_eq he.symm hb
        · dsimp only [z0]; rw [binD_comm]
          rcases binD_const_left (!conj) hcb with h0 | h1 | he
          · exact Or.inl (Or.inl h0)
          · exact Or.inl (Or.inr h1)
          · exact avail_of_eq he.symm ha
      have hs' : ∀ w ∈ z1 :: kept ka a (kept kb b r), Avail d bank w := by
        intro w hw; rcases List.mem_cons.1 hw with rfl | hw
        · exact hz_av
        · rw [mem_kept, mem_kept] at hw
          rcases hw with ⟨_, rfl⟩ | ⟨_, rfl⟩ | hw
          · exact ha
          · exact hb
          · exact hs w (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hw))
      obtain ⟨q, next, hq, ht, hle⟩ := ih hp hs'
      have hkr : r.countP (isConstB d) ≤ (kept ka a (kept kb b r)).countP (isConstB d) :=
        le_trans (countP_kept_ge _ kb b r) (countP_kept_ge _ ka a _)
      have hcost : (if isConstB d a = true then 1 else 0) + (if isConstB d b = true then 1 else 0)
          ≤ 1 + (if isConstB d z1 = true then 1 else 0) := by
        rcases hcab with hca | hcb
        · have ha1 : isConstB d a = true := (isConstB_iff _ _).2 hca
          rcases binD_const_left (!conj) hca with h0 | h1 | he
          · have hz1 : isConstB d z1 = true := (isConstB_iff _ _).2 (Or.inl (hz_eq.trans h0))
            simp [ha1, hz1]; split <;> omega
          · have hz1 : isConstB d z1 = true := (isConstB_iff _ _).2 (Or.inr (hz_eq.trans h1))
            simp [ha1, hz1]; split <;> omega
          · have hzb : isConstB d z1 = isConstB d b := by
              simp only [isConstB, hz_eq.trans he]
            simp [ha1, hzb]
        · have hb1 : isConstB d b = true := (isConstB_iff _ _).2 hcb
          have hz_eq' : z1 &&& d = binD d (!conj) b a &&& d := by rw [hz_eq, binD_comm]
          rcases binD_const_left (!conj) hcb with h0 | h1 | he
          · have hz1 : isConstB d z1 = true := (isConstB_iff _ _).2 (Or.inl (hz_eq'.trans h0))
            simp [hb1, hz1]; split <;> omega
          · have hz1 : isConstB d z1 = true := (isConstB_iff _ _).2 (Or.inr (hz_eq'.trans h1))
            simp [hb1, hz1]; split <;> omega
          · have hza : isConstB d z1 = isConstB d a := by
              simp only [isConstB, hz_eq'.trans he]
            simp [hb1, hza]
      simp only [List.countP_cons] at hle ⊢
      exact ⟨q, next, hq, ht, by omega⟩
    · have hna : isConstB d a = false := by
        cases h : isConstB d a with | false => rfl | true => exact absurd (Or.inl ((isConstB_iff _ _).1 h)) hcab
      have hnb : isConstB d b = false := by
        cases h : isConstB d b with | false => rfl | true => exact absurd (Or.inr ((isConstB_iff _ _).1 h)) hcab
      have hreach' : NatReach d roots (p + 1) (z0 :: bank) := Or.inr ⟨bank, a, b, !conj, rfl, hp, ha, hb⟩
      have hz_av : Avail d (z0 :: bank) z1 := Or.inr ⟨z0, List.mem_cons_self, hz_eq.symm⟩
      have hs' : ∀ w ∈ z1 :: kept ka a (kept kb b r), Avail d (z0 :: bank) w := by
        intro w hw; rcases List.mem_cons.1 hw with rfl | hw
        · exact hz_av
        · rw [mem_kept, mem_kept] at hw
          rcases hw with ⟨_, rfl⟩ | ⟨_, rfl⟩ | hw
          · exact avail_cons _ _ ha
          · exact avail_cons _ _ hb
          · exact avail_cons _ _ (hs w (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hw)))
      obtain ⟨q, next, hq, ht, hle⟩ := ih hreach' hs'
      have hkr : r.countP (isConstB d) ≤ (kept ka a (kept kb b r)).countP (isConstB d) :=
        le_trans (countP_kept_ge _ kb b r) (countP_kept_ge _ ka a _)
      simp only [List.countP_cons, hna, hnb, Bool.false_eq_true, ite_false] at hle ⊢
      exact ⟨q, next, hq, ht, by omega⟩

theorem mask_idemp (d w : Nat) : (w &&& d) &&& d = w &&& d := by
  simp [Nat.and_assoc, Nat.and_self]

theorem negD_mask (d a : Nat) : negD d (a &&& d) = negD d a := by
  apply Nat.eq_of_testBit_eq; intro i
  simp only [negD, Nat.testBit_and, Nat.testBit_xor]
  cases d.testBit i <;> simp

theorem andD_mask (d a b : Nat) : andD d (a &&& d) (b &&& d) = andD d a b := by
  apply Nat.eq_of_testBit_eq; intro i
  simp only [andD, Nat.testBit_and]
  cases d.testBit i <;> simp

theorem orD_mask (d a b : Nat) : orD d (a &&& d) (b &&& d) = orD d a b := by
  apply Nat.eq_of_testBit_eq; intro i
  simp only [orD, Nat.testBit_and, Nat.testBit_or]
  cases d.testBit i <;> simp

theorem pull_one {d Y k ws} (hd : d &&& mask256 = d) (hnd : ws.Nodup)
    (hprop : ∀ w ∈ ws, w ≠ 0 ∧ w ≠ d) (h : RunD d Y k ws)
    {b : List Nat} {a : Nat} (ha : Avail d b a) (hsub : ∀ w ∈ ws, w ∈ negD d a :: b.map (· &&& d)) :
    ∃ k' ws', k' ≤ k + 1 ∧ ws'.Nodup ∧ (∀ w ∈ ws', w ≠ 0 ∧ w ≠ d) ∧
      (∀ w ∈ ws', w ∈ b.map (· &&& d)) ∧ RunD d Y k' ws' := by
  set z := negD d a
  by_cases hzm : z ∈ ws
  · by_cases hzb : z ∈ b.map (· &&& d)
    · exact ⟨k, ws, by omega, hnd, hprop, fun w hw => by
        rcases List.mem_cons.1 (hsub w hw) with rfl | hm
        · exact hzb
        · exact hm, h⟩
    · have hzp := hprop z hzm
      have ha_nc : ¬ IsConst d a := by
        intro hc
        rcases negD_const hd hc with h0 | h1
        · exact hzp.1 (by simpa [z, negD, Nat.and_assoc, Nat.and_self] using h0)
        · exact hzp.2 (by simpa [z, negD, Nat.and_assoc, Nat.and_self] using h1)
      obtain ⟨v, hv, hve⟩ := ha.resolve_left ha_nc
      set a' := a &&& d
      have ha'_mem : a' ∈ b.map (· &&& d) := List.mem_map.2 ⟨v, hv, hve⟩
      have ha'_prop : a' ≠ 0 ∧ a' ≠ d := ⟨fun e => ha_nc (Or.inl e), fun e => ha_nc (Or.inr e)⟩
      set rest := ws.erase z
      have hrest_nd : rest.Nodup := hnd.erase z
      have hrest_sub : ∀ w ∈ rest, w ∈ b.map (· &&& d) := by
        intro w hw
        have ⟨hne, hm⟩ := hnd.mem_erase_iff.1 hw
        rcases List.mem_cons.1 (hsub w hm) with rfl | hmb
        · exact absurd rfl hne
        · exact hmb
      have hrest_prop : ∀ w ∈ rest, w ≠ 0 ∧ w ≠ d := fun w hw => hprop w (List.mem_of_mem_erase hw)
      have hp1 : ws.Perm (z :: rest) := List.perm_cons_erase hzm
      have ez : negD d a' = z := negD_mask d a
      have h1 : RunD d Y k (negD d a' :: rest) := by
        rw [ez]; exact Run.perm hp1 h
      have hne0 : negD d a' ≠ 0 := ez.symm ▸ hzp.1
      have hned : negD d a' ≠ d := ez.symm ▸ hzp.2
      by_cases ham : a' ∈ rest
      · have hp2 : rest.Perm (a' :: rest.erase a') := List.perm_cons_erase ham
        have h2 : RunD d Y k (negD d a' :: kept true a' (rest.erase a')) :=
          Run.perm (hp2.cons _) h1
        have hnm : negD d a' ∉ (a' :: rest.erase a') := by
          rw [ez, List.mem_cons]; rintro (e | hm)
          · exact hzb (e ▸ ha'_mem)
          · exact hnd.not_mem_erase (List.mem_of_mem_erase hm)
        refine ⟨k + 1, rest, le_rfl, hrest_nd, hrest_prop, hrest_sub, ?_⟩
        exact Run.perm hp2.symm (Run.one true hne0 hned hnm h2)
      · have h2 : RunD d Y k (negD d a' :: kept false a' rest) := h1
        have hnm : negD d a' ∉ (a' :: rest) := by
          rw [ez, List.mem_cons]; rintro (e | hm)
          · exact hzb (e ▸ ha'_mem)
          · exact hnd.not_mem_erase hm
        refine ⟨k + 1, a' :: rest, le_rfl, List.nodup_cons.2 ⟨ham, hrest_nd⟩, ?_, ?_, Run.one false hne0 hned hnm h2⟩
        · intro w hw; rcases List.mem_cons.1 hw with rfl | hw
          · exact ha'_prop
          · exact hrest_prop w hw
        · intro w hw; rcases List.mem_cons.1 hw with rfl | hw
          · exact ha'_mem
          · exact hrest_sub w hw
  · exact ⟨k, ws, by omega, hnd, hprop, fun w hw => by
      rcases List.mem_cons.1 (hsub w hw) with rfl | hm
      · exact absurd hw hzm
      · exact hm, h⟩

theorem pull_two {d Y k ws} (hnd : ws.Nodup)
    (hprop : ∀ w ∈ ws, w ≠ 0 ∧ w ≠ d) (h : RunD d Y k ws)
    {b : List Nat} {a c : Nat} (op : Bool) (ha : Avail d b a) (hc : Avail d b c)
    (hsub : ∀ w ∈ ws, w ∈ binD d op a c :: b.map (· &&& d)) :
    ∃ k' ws', k' ≤ k + 1 ∧ ws'.Nodup ∧ (∀ w ∈ ws', w ≠ 0 ∧ w ≠ d) ∧
      (∀ w ∈ ws', w ∈ b.map (· &&& d)) ∧ RunD d Y k' ws' := by
  set z := binD d op a c
  have hz_mask : z &&& d = z := by cases op <;> simp [z, binD, andD, orD, Nat.and_assoc, Nat.and_self]
  by_cases hzm : z ∈ ws
  · by_cases hzb : z ∈ b.map (· &&& d)
    · exact ⟨k, ws, by omega, hnd, hprop, fun w hw => by
        rcases List.mem_cons.1 (hsub w hw) with rfl | hm
        · exact hzb
        · exact hm, h⟩
    · have hzp := hprop z hzm
      have ha_nc : ¬ IsConst d a := by
        intro hca
        rcases binD_const_left op hca with h0 | h1 | he
        · exact hzp.1 (hz_mask.symm.trans h0)
        · exact hzp.2 (hz_mask.symm.trans h1)
        · rcases hc with hcc | ⟨v, hv, hve⟩
          · rcases hcc with h0 | h1
            · exact hzp.1 (hz_mask.symm.trans (he.trans h0))
            · exact hzp.2 (hz_mask.symm.trans (he.trans h1))
          · exact hzb (List.mem_map.2 ⟨v, hv, hve.trans (he.symm.trans hz_mask)⟩)
      have hc_nc : ¬ IsConst d c := by
        intro hcc
        have hz' : z = binD d op c a := binD_comm d op a c
        rcases binD_const_left op hcc with h0 | h1 | he
        · exact hzp.1 (hz_mask.symm.trans (by rw [hz']; exact h0))
        · exact hzp.2 (hz_mask.symm.trans (by rw [hz']; exact h1))
        · rcases ha with hca | ⟨v, hv, hve⟩
          · exact absurd hca ha_nc
          · have he' : z &&& d = a &&& d := hz'.symm ▸ he
            exact hzb (List.mem_map.2 ⟨v, hv, hve.trans (he'.symm.trans hz_mask)⟩)
      obtain ⟨va, hva, hvae⟩ := ha.resolve_left ha_nc
      obtain ⟨vc, hvc, hvce⟩ := hc.resolve_left hc_nc
      set a' := a &&& d
      set c' := c &&& d
      have ha'_mem : a' ∈ b.map (· &&& d) := List.mem_map.2 ⟨va, hva, hvae⟩
      have hc'_mem : c' ∈ b.map (· &&& d) := List.mem_map.2 ⟨vc, hvc, hvce⟩
      have ha'_prop : a' ≠ 0 ∧ a' ≠ d := ⟨fun e => ha_nc (Or.inl e), fun e => ha_nc (Or.inr e)⟩
      have hc'_prop : c' ≠ 0 ∧ c' ≠ d := ⟨fun e => hc_nc (Or.inl e), fun e => hc_nc (Or.inr e)⟩
      have hne_ac : a' ≠ c' := by
        intro heq
        dsimp only [a', c'] at heq
        have hz_eq : z = a' := by
          cases op
          · simp only [z, binD, Bool.false_eq_true, ite_false]; rw [← andD_mask, ← heq]; simp [andD, a', Nat.and_assoc, Nat.and_self]
          · simp only [z, binD, ite_true]; rw [← orD_mask, ← heq]; simp [orD, a', Nat.and_assoc, Nat.and_self]
        exact hzb (hz_eq ▸ ha'_mem)
      set rest := ws.erase z
      have hrest_nd : rest.Nodup := hnd.erase z
      have hrest_sub : ∀ w ∈ rest, w ∈ b.map (· &&& d) := by
        intro w hw
        have ⟨hne, hm⟩ := hnd.mem_erase_iff.1 hw
        rcases List.mem_cons.1 (hsub w hm) with rfl | hmb
        · exact absurd rfl hne
        · exact hmb
      have hrest_prop : ∀ w ∈ rest, w ≠ 0 ∧ w ≠ d := fun w hw => hprop w (List.mem_of_mem_erase hw)
      have hp1 : ws.Perm (z :: rest) := List.perm_cons_erase hzm
      have ez : (if !op then andD d a' c' else orD d a' c') = z := by
        cases op
        · simp [z, binD, a', c', andD_mask]
        · simp [z, binD, a', c', orD_mask]
      have h1 : RunD d Y k ((if !op then andD d a' c' else orD d a' c') :: rest) := by
        rw [ez]; exact Run.perm hp1 h
      set ka := decide (a' ∈ rest)
      set kb := decide (c' ∈ rest)
      set tail := (rest.erase a').erase c'
      have htail_nd : tail.Nodup := (hrest_nd.erase a').erase c'
      have hna_tail : a' ∉ tail := by
        intro hm; exact hrest_nd.not_mem_erase (List.mem_of_mem_erase hm)
      have hnc_tail : c' ∉ tail := (hrest_nd.erase a').not_mem_erase
      have hna_mid : a' ∉ kept kb c' tail := by
        rw [mem_kept]; rintro (⟨_, h⟩ | h)
        · exact hne_ac h
        · exact hna_tail h
      have hrest_perm : rest.Perm (kept ka a' (kept kb c' tail)) := by
        refine (List.perm_ext_iff_of_nodup hrest_nd (nodup_kept ka a' _ (nodup_kept kb c' _ htail_nd hnc_tail) hna_mid)).2 ?_
        intro x
        rw [mem_kept, mem_kept, (hrest_nd.erase a').mem_erase_iff, hrest_nd.mem_erase_iff]
        by_cases hxa : x = a' <;> by_cases hxc : x = c' <;> by_cases hxr : x ∈ rest <;>
          simp_all [ka, kb]
      have h2 := Run.perm (hrest_perm.cons _) h1
      have hne0 : (if !op then andD d a' c' else orD d a' c') ≠ 0 := ez.symm ▸ hzp.1
      have hned : (if !op then andD d a' c' else orD d a' c') ≠ d := ez.symm ▸ hzp.2
      have hnm : (if !op then andD d a' c' else orD d a' c') ∉ (a' :: c' :: tail) := by
        rw [ez, List.mem_cons, List.mem_cons]; rintro (e | e | hm)
        · exact hzb (e ▸ ha'_mem)
        · exact hzb (e ▸ hc'_mem)
        · exact hnd.not_mem_erase (List.mem_of_mem_erase (List.mem_of_mem_erase hm))
      have h3 : RunD d Y (k + 1) (a' :: c' :: tail) := Run.two (!op) ka kb hne0 hned hnm h2
      have hnd3 : (a' :: c' :: tail).Nodup :=
        List.nodup_cons.2 ⟨by simp [hne_ac, hna_tail], List.nodup_cons.2 ⟨hnc_tail, htail_nd⟩⟩
      refine ⟨k + 1, a' :: c' :: tail, le_rfl, hnd3, ?_, ?_, h3⟩
      · intro w hw; rcases List.mem_cons.1 hw with rfl | hw
        · exact ha'_prop
        · rcases List.mem_cons.1 hw with rfl | hw
          · exact hc'_prop
          · exact hrest_prop w (List.mem_of_mem_erase (List.mem_of_mem_erase hw))
      · intro w hw; rcases List.mem_cons.1 hw with rfl | hw
        · exact ha'_mem
        · rcases List.mem_cons.1 hw with rfl | hw
          · exact hc'_mem
          · exact hrest_sub w (List.mem_of_mem_erase (List.mem_of_mem_erase hw))
  · exact ⟨k, ws, by omega, hnd, hprop, fun w hw => by
      rcases List.mem_cons.1 (hsub w hw) with rfl | hm
      · exact absurd hw hzm
      · exact hm, h⟩

theorem reach_to_run_aux {d : Nat} {roots : List Nat} {p bank} (hd : d &&& mask256 = d)
    (hr : NatReach d roots p bank) :
    ∀ {Y k ws}, ws.Nodup → (∀ w ∈ ws, w ≠ 0 ∧ w ≠ d) →
      (∀ w ∈ ws, w ∈ bank.map (· &&& d)) → RunD d Y k ws →
      ∃ k' ws', k' ≤ p + k ∧ ws'.Nodup ∧ (∀ w ∈ ws', w ≠ 0 ∧ w ≠ d) ∧
        (∀ w ∈ ws', w ∈ roots.map (· &&& d)) ∧ RunD d Y k' ws' := by
  induction p generalizing bank with
  | zero =>
    intro Y k ws hnd hprop hsub hrun
    subst hr
    exact ⟨k, ws, by omega, hnd, hprop, hsub, hrun⟩
  | succ p ih =>
    intro Y k ws hnd hprop hsub hrun
    rcases hr with ⟨b, a, rfl, hrb, ha⟩ | ⟨b, a, c, op, rfl, hrb, ha, hc⟩
    · have hsub' : ∀ w ∈ ws, w ∈ negD d a :: b.map (· &&& d) := by
        intro w hw; have := hsub w hw; simp only [List.map_cons, negD, Nat.and_assoc, Nat.and_self] at this; exact this
      obtain ⟨k1, ws1, hk1, hnd1, hprop1, hsub1, hrun1⟩ := pull_one hd hnd hprop hrun ha hsub'
      obtain ⟨k2, ws2, hk2, hnd2, hprop2, hsub2, hrun2⟩ := ih hrb hnd1 hprop1 hsub1 hrun1
      exact ⟨k2, ws2, by omega, hnd2, hprop2, hsub2, hrun2⟩
    · have hsub' : ∀ w ∈ ws, w ∈ binD d op a c :: b.map (· &&& d) := by
        intro w hw; have := hsub w hw
        have ez : binD d op a c &&& d = binD d op a c := by cases op <;> simp [binD, andD, orD, Nat.and_assoc, Nat.and_self]
        simpa [List.map_cons, ez] using this
      obtain ⟨k1, ws1, hk1, hnd1, hprop1, hsub1, hrun1⟩ := pull_two hnd hprop hrun op ha hc hsub'
      obtain ⟨k2, ws2, hk2, hnd2, hprop2, hsub2, hrun2⟩ := ih hrb hnd1 hprop1 hsub1 hrun1
      exact ⟨k2, ws2, by omega, hnd2, hprop2, hsub2, hrun2⟩

theorem reach_to_run {d : Nat} {roots : List Nat} {T : Nat} {p bank} (hd : d &&& mask256 = d)
    (hnc : ¬ IsConst d T) (hr : NatReach d roots p bank) (ha : Avail d bank T) :
    ∃ s ws, s ≤ p ∧ ws.Nodup ∧ (∀ w ∈ ws, w ∈ roots.map (· &&& d)) ∧ RunD d (T &&& d) s ws := by
  obtain ⟨v, hv, hve⟩ := ha.resolve_left hnc
  have hprop : ∀ w ∈ [T &&& d], w ≠ 0 ∧ w ≠ d := by
    intro w hw; rw [List.mem_singleton.1 hw]
    exact ⟨fun e => hnc (Or.inl e), fun e => hnc (Or.inr e)⟩
  have hsub : ∀ w ∈ [T &&& d], w ∈ bank.map (· &&& d) := by
    intro w hw; rw [List.mem_singleton.1 hw]; exact List.mem_map.2 ⟨v, hv, hve⟩
  obtain ⟨s, ws, hs, hnd, _, hsub', hrun⟩ := reach_to_run_aux hd hr (List.nodup_singleton _) hprop hsub Run.done
  exact ⟨s, ws, by omega, hnd, hsub', hrun⟩

theorem runD_bits {d y s ws} (hd : d &&& mask256 = d) (h : RunD d y s ws) (i j : Nat)
    (hi : d.testBit i = true) (hj : d.testBit j = true)
    (hw : ∀ w ∈ ws, w.testBit i = w.testBit j) : y.testBit i = y.testBit j := by
  have hmi : mask256.testBit i = true := by
    have := congrArg (fun v => v.testBit i) hd; simp [Nat.testBit_and, hi] at this; exact this
  have hmj : mask256.testBit j = true := by
    have := congrArg (fun v => v.testBit j) hd; simp [Nat.testBit_and, hj] at this; exact this
  induction h using Run.fold with
  | done => exact hw _ (by simp)
  | perm hp _ ih => exact ih (fun w h => hw w (hp.mem_iff.1 h))
  | one save _ _ _ _ ih =>
    apply ih; have ha := hw _ List.mem_cons_self
    intro w hm; cases save <;> simp only [kept, Bool.false_eq_true, ite_false, ite_true, List.mem_cons] at hm
    · rcases hm with rfl | hr
      · simp [negD, ha, hi, hj, hmi, hmj]
      · exact hw _ (by simp [hr])
    · rcases hm with rfl | rfl | hr
      · simp [negD, ha, hi, hj, hmi, hmj]
      · exact ha
      · exact hw _ (by simp [hr])
  | two conj ka kb _ _ _ _ ih =>
    apply ih; have ha := hw _ List.mem_cons_self; have hb := hw _ (List.mem_cons_of_mem _ List.mem_cons_self)
    intro w hm; cases conj <;> cases ka <;> cases kb <;>
      simp only [kept, Bool.false_eq_true, ite_false, ite_true, List.mem_cons] at hm <;>
      rcases hm with rfl | hr <;>
      first | simp [andD, orD, ha, hb, hi, hj] | exact hw _ (by simp only [List.mem_cons]; tauto)

theorem runD_bits_le {d y s ws} (h : RunD d y s ws) (hl : ws.length = s + 1) (i j : Nat)
    (hi : d.testBit i = true) (hj : d.testBit j = true)
    (hw : ∀ w ∈ ws, w.testBit i ≤ w.testBit j) : y.testBit i ≤ y.testBit j := by
  induction h using Run.fold with
  | done => exact hw _ (by simp)
  | perm hp _ ih => exact ih (hp.length_eq.trans hl) (fun w h => hw w (hp.mem_iff.1 h))
  | one save _ _ _ h _ => have hh := run_len h; cases save <;> simp [kept] at hh hl <;> omega
  | two conj ka kb _ _ _ h ih =>
    have hh := run_len h
    cases ka <;> cases kb <;> simp [kept] at hh hl <;> try omega
    apply ih (by simp [kept]; omega)
    have ha := hw _ List.mem_cons_self; have hb := hw _ (List.mem_cons_of_mem _ List.mem_cons_self)
    intro w hm; simp only [kept, Bool.false_eq_true, ite_false, List.mem_cons] at hm
    rcases hm with rfl | hr
    · cases conj <;> simp only [andD, orD, ite_true, Bool.false_eq_true, ite_false, Nat.testBit_and, Nat.testBit_or, hi, hj, Bool.and_true] <;> grind
    · exact hw _ (by simp [hr])

theorem lower_base {d : Nat} {roots : List Nat} {T : Nat} (h : availB d roots T = false) :
    Lower d roots T 1 := by
  intro p bank hr ha
  cases p with
  | zero =>
    dsimp only [NatReach] at hr; rw [hr] at ha
    have ht := (availB_iff d roots T).2 ha
    rw [h] at ht; contradiction
  | succ p => omega

def moveBits (tag d w : Nat) : Nat :=
  ((w &&& tag) <<< d) ||| ((w >>> d) &&& tag) |||
    (w ^^^ ((w &&& tag) ||| (w &&& (tag <<< d))))

theorem moved (tag d i w : Nat) (h : (tag &&& (tag <<< d)) = 0) :
    (moveBits tag d w).testBit i =
      (if tag.testBit i then w.testBit (d + i)
       else if (tag <<< d).testBit i then w.testBit (i - d) else w.testBit i) := by
  have ht := congrArg (fun v : Nat => v.testBit i) h
  simp only [Nat.testBit_and, Nat.zero_testBit] at ht
  simp only [moveBits, Nat.testBit_or, Nat.testBit_shiftLeft, Nat.testBit_and,
    Nat.testBit_shiftRight, Nat.testBit_xor] at *
  by_cases hi : d ≤ i <;> simp [hi] at * <;> grind

theorem move_hom (tag d : Nat) (h : (tag &&& (tag <<< d)) = 0) (a b : Nat) :
    moveBits tag d (a &&& b) = (moveBits tag d a &&& moveBits tag d b) ∧
    moveBits tag d (a ||| b) = (moveBits tag d a ||| moveBits tag d b) ∧
    moveBits tag d (a ^^^ b) = (moveBits tag d a ^^^ moveBits tag d b) := by
  refine ⟨?_, ?_, ?_⟩ <;> apply Nat.eq_of_testBit_eq <;> intro i <;>
    simp only [Nat.testBit_and, Nat.testBit_or, Nat.testBit_xor, moved tag d i _ h] <;>
    split_ifs <;> simp

theorem move_zero (tag d : Nat) (h : (tag &&& (tag <<< d)) = 0) : moveBits tag d 0 = 0 := by
  apply Nat.eq_of_testBit_eq; intro i; rw [moved tag d i 0 h]; split_ifs <;> simp

def applyMoves (ms : List (Nat × Nat)) (w : Nat) : Nat :=
  ms.foldl (fun acc p => moveBits p.1 p.2 acc) w

def moveOK256 (p : Nat × Nat) : Bool :=
  (p.1 &&& (p.1 <<< p.2) == 0) && (moveBits p.1 p.2 mask256 == mask256)

theorem applyMoves_hom (ms : List (Nat × Nat)) (hok : ms.all moveOK256 = true) :
    (∀ a b, applyMoves ms (a &&& b) = applyMoves ms a &&& applyMoves ms b) ∧
    (∀ a b, applyMoves ms (a ||| b) = applyMoves ms a ||| applyMoves ms b) ∧
    (∀ a b, applyMoves ms (a ^^^ b) = applyMoves ms a ^^^ applyMoves ms b) ∧
    applyMoves ms 0 = 0 ∧ applyMoves ms mask256 = mask256 := by
  induction ms with
  | nil => exact ⟨fun _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl, rfl, rfl⟩
  | cons p ps ih =>
    simp only [List.all_cons, Bool.and_eq_true, moveOK256, beq_iff_eq] at hok
    obtain ⟨⟨hz, hm⟩, hps⟩ := hok
    obtain ⟨hand, hor, hxor, h0, h256⟩ := ih hps
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · intro a b; simp only [applyMoves, List.foldl_cons, (move_hom p.1 p.2 hz a b).1]; exact hand _ _
    · intro a b; simp only [applyMoves, List.foldl_cons, (move_hom p.1 p.2 hz a b).2.1]; exact hor _ _
    · intro a b; simp only [applyMoves, List.foldl_cons, (move_hom p.1 p.2 hz a b).2.2]; exact hxor _ _
    · simp only [applyMoves, List.foldl_cons, move_zero p.1 p.2 hz]; exact h0
    · simp only [applyMoves, List.foldl_cons, hm]; exact h256

theorem move_invol (tag d w : Nat) (h : (tag &&& (tag <<< d)) = 0) :
    moveBits tag d (moveBits tag d w) = w := by
  apply Nat.eq_of_testBit_eq; intro i
  have ht := congrArg (fun v : Nat => v.testBit i) h
  simp only [Nat.testBit_and, Nat.zero_testBit] at ht
  rw [moved tag d i _ h]
  by_cases h1 : tag.testBit i = true
  · simp only [h1, ite_true, moved tag d (d + i) w h]
    have h2 : tag.testBit (d + i) = false := by
      have htd := congrArg (fun v : Nat => v.testBit (d + i)) h
      simp only [Nat.testBit_and, Nat.testBit_shiftLeft, Nat.zero_testBit] at htd
      have hge : d ≤ d + i := Nat.le_add_right d i
      have hsub : d + i - d = i := Nat.add_sub_cancel_left d i
      simp [hge, hsub, h1] at htd; exact htd
    have h3 : (tag <<< d).testBit (d + i) = true := by
      simp [Nat.testBit_shiftLeft, Nat.le_add_right, Nat.add_sub_cancel_left, h1]
    simp [h2, h3, Nat.add_sub_cancel_left]
  · simp only [h1, ite_false]
    by_cases h2 : (tag <<< d).testBit i = true
    · simp only [h2, ite_true, moved tag d (i - d) w h]
      rw [Nat.testBit_shiftLeft] at h2
      simp only [Bool.and_eq_true, decide_eq_true_eq] at h2
      simp [h2.2, Nat.add_sub_of_le h2.1]
    · simp [h1, h2, moved tag d i w h]

theorem applyMoves_inj (ms : List (Nat × Nat)) (hok : ms.all moveOK256 = true) :
    Function.Injective (applyMoves ms) := by
  induction ms with
  | nil => intro a b h; exact h
  | cons p ps ih =>
    simp only [List.all_cons, Bool.and_eq_true, moveOK256, beq_iff_eq] at hok
    intro a b h
    simp only [applyMoves, List.foldl_cons] at h
    have h1 := ih hok.2 h
    have := congrArg (moveBits p.1 p.2) h1
    rwa [move_invol p.1 p.2 a hok.1.1, move_invol p.1 p.2 b hok.1.1] at this

theorem applyMoves_runD {d Y s} (ms : List (Nat × Nat)) (hok : ms.all moveOK256 = true)
    (hd : applyMoves ms d = d) (hY : applyMoves ms Y = Y) {ws} (h : RunD d Y s ws) :
    RunD d Y s (ws.map (applyMoves ms)) := by
  obtain ⟨hand, hor, hxor, h0, h256⟩ := applyMoves_hom ms hok
  have hinj := applyMoves_inj ms hok
  have hneg : ∀ a, applyMoves ms (negD d a) = negD d (applyMoves ms a) := fun a => by
    simp only [negD, hand, hxor, h256, hd]
  have hand' : ∀ a b, applyMoves ms (andD d a b) = andD d (applyMoves ms a) (applyMoves ms b) := fun a b => by
    simp only [andD, hand, hd]
  have hor' : ∀ a b, applyMoves ms (orD d a b) = orD d (applyMoves ms a) (applyMoves ms b) := fun a b => by
    simp only [orD, hand, hor, hd]
  rw [← hY]
  induction h using Run.fold with
  | done => exact Run.done
  | perm hp _ ih => exact Run.perm (hp.map _) ih
  | @one s a r save hne0 hned hnm _ ih =>
    have e1 : (negD d a :: kept save a r).map (applyMoves ms) =
        negD d (applyMoves ms a) :: kept save (applyMoves ms a) (r.map (applyMoves ms)) := by
      simp [kept_map, hneg]
    rw [e1] at ih
    refine Run.one save ?_ ?_ ?_ ih
    · intro e; rw [← hneg] at e; exact hne0 (hinj (e.trans h0.symm))
    · intro e; rw [← hneg] at e; exact hned (hinj (e.trans hd.symm))
    · rw [← hneg, ← List.map_cons, List.mem_map]; rintro ⟨x, hx, he⟩; exact hnm (hinj he ▸ hx)
  | @two s a b r conj ka kb hne0 hned hnm _ ih =>
    have eop : applyMoves ms (if conj then andD d a b else orD d a b) =
        (if conj then andD d (applyMoves ms a) (applyMoves ms b) else orD d (applyMoves ms a) (applyMoves ms b)) := by
      cases conj <;> simp [hand', hor']
    have e1 : ((if conj then andD d a b else orD d a b) :: kept ka a (kept kb b r)).map (applyMoves ms) =
        (if conj then andD d (applyMoves ms a) (applyMoves ms b) else orD d (applyMoves ms a) (applyMoves ms b)) ::
          kept ka (applyMoves ms a) (kept kb (applyMoves ms b) (r.map (applyMoves ms))) := by
      simp [kept_map, eop]
    rw [e1] at ih
    refine Run.two conj ka kb ?_ ?_ ?_ ih
    · intro e; rw [← eop] at e; exact hne0 (hinj (e.trans h0.symm))
    · intro e; rw [← eop] at e; exact hned (hinj (e.trans hd.symm))
    · rw [← eop, ← List.map_cons, ← List.map_cons, List.mem_map]; rintro ⟨x, hx, he⟩; exact hnm (hinj he ▸ hx)

theorem reach_map_moves (ms : List (Nat × Nat)) (hok : ms.all moveOK256 = true)
    {d1 d2 : Nat} (hd : applyMoves ms d2 = d1)
    {roots1 roots2 : List Nat} (hroots : ∀ r ∈ roots2, Avail d1 roots1 (applyMoves ms r)) :
    ∀ {p bank}, NatReach d2 roots2 p bank →
      ∃ bank', NatReach d1 roots1 p bank' ∧ ∀ v ∈ bank, Avail d1 bank' (applyMoves ms v) := by
  obtain ⟨hand, hor, hxor, h0, h256⟩ := applyMoves_hom ms hok
  have hav : ∀ {b b' w}, (∀ v ∈ b, Avail d1 b' (applyMoves ms v)) →
      Avail d2 b w → Avail d1 b' (applyMoves ms w) := by
    intro b b' w hbb hw
    rcases hw with (hz | h1) | ⟨v, hv, he⟩
    · exact Or.inl (Or.inl (by rw [← hd, ← hand, hz, h0]))
    · exact Or.inl (Or.inr (by rw [← hd, ← hand, h1]))
    · have hve : applyMoves ms v &&& d1 = applyMoves ms w &&& d1 := by rw [← hd, ← hand, ← hand, he]
      exact avail_of_eq hve (hbb v hv)
  intro p
  induction p with
  | zero =>
    intro bank hr; subst hr
    exact ⟨roots1, rfl, hroots⟩
  | succ p ih =>
    intro bank hr
    rcases hr with ⟨b, a, rfl, hrb, ha⟩ | ⟨b, a, c, op, rfl, hrb, ha, hc⟩
    · obtain ⟨b', hrb', hbb⟩ := ih hrb
      have ha' := hav hbb ha
      refine ⟨negD d1 (applyMoves ms a) :: b', Or.inl ⟨b', applyMoves ms a, rfl, hrb', ha'⟩, ?_⟩
      intro v hv; rcases List.mem_cons.1 hv with rfl | hv
      · exact Or.inr ⟨negD d1 (applyMoves ms a), List.mem_cons_self, by simp only [negD, hand, hxor, h256, hd]⟩
      · exact avail_cons _ _ (hbb v hv)
    · obtain ⟨b', hrb', hbb⟩ := ih hrb
      have ha' := hav hbb ha; have hc' := hav hbb hc
      refine ⟨binD d1 op (applyMoves ms a) (applyMoves ms c) :: b',
        Or.inr ⟨b', applyMoves ms a, applyMoves ms c, op, rfl, hrb', ha', hc'⟩, ?_⟩
      intro v hv; rcases List.mem_cons.1 hv with rfl | hv
      · exact Or.inr ⟨binD d1 op (applyMoves ms a) (applyMoves ms c), List.mem_cons_self, by
          cases op <;> simp only [binD, andD, orD, hand, hor, hd, ite_true, ite_false, Bool.false_eq_true]⟩
      · exact avail_cons _ _ (hbb v hv)

theorem lower_iso {d1 d2 T1 T2 L : Nat} {roots1 roots2 : List Nat}
    (ms : List (Nat × Nat)) (hok : ms.all moveOK256 = true)
    (hd : applyMoves ms d2 = d1) (hT : applyMoves ms T2 = T1)
    (hroots : roots2.all (fun r => availB d1 roots1 (applyMoves ms r)) = true)
    (h1 : Lower d1 roots1 T1 L) : Lower d2 roots2 T2 L := by
  obtain ⟨hand, _, _, h0, _⟩ := applyMoves_hom ms hok
  have hr : ∀ r ∈ roots2, Avail d1 roots1 (applyMoves ms r) := fun r hr =>
    (availB_iff _ _ _).1 (List.all_eq_true.1 hroots r hr)
  intro p bank hreach ha
  obtain ⟨bank', hrb', hbb⟩ := reach_map_moves ms hok hd hr hreach
  apply h1 p bank' hrb'
  rcases ha with (hz | ho) | ⟨v, hv, he⟩
  · exact Or.inl (Or.inl (by rw [← hT, ← hd, ← hand, hz, h0]))
  · exact Or.inl (Or.inr (by rw [← hT, ← hd, ← hand, ho]))
  · have hve : applyMoves ms v &&& d1 = T1 &&& d1 := by rw [← hT, ← hd, ← hand, ← hand, he]
    exact avail_of_eq hve (hbb v hv)

def pairOK (d T : Nat) (p : Nat × Nat) : Bool :=
  d.testBit p.1 && d.testBit p.2 && (T.testBit p.1 != T.testBit p.2)

def essOK (d T : Nat) (roots : List Nat) (a : Nat) (p : Nat × Nat) : Bool :=
  pairOK d T p && roots.all (fun v => (v == a) || (v.testBit p.1 == v.testBit p.2))

theorem countP_ge_sublist (p : Nat → Bool) {xs ys : List Nat}
    (hnd : xs.Nodup) (hsub : ∀ a ∈ xs, a ∈ ys) (hall : ∀ a ∈ xs, p a = true) :
    xs.length ≤ ys.countP p := by
  induction xs generalizing ys with
  | nil => simp
  | cons a xs ih =>
    have ⟨hna, hnd'⟩ := List.nodup_cons.1 hnd
    have ham : a ∈ ys := hsub a List.mem_cons_self
    have hperm : ys.Perm (a :: ys.erase a) := List.perm_cons_erase ham
    rw [hperm.countP_eq, List.countP_cons, hall a List.mem_cons_self]
    have ih' := ih hnd' (fun x hx => by
      have hne : x ≠ a := fun e => hna (e ▸ hx)
      exact (List.mem_erase_of_ne hne).2 (hsub x (List.mem_cons_of_mem _ hx)))
      (fun x hx => hall x (List.mem_cons_of_mem _ hx))
    simp only [ite_true, List.length_cons]
    omega

theorem lower_slice {d dSub T TSub L : Nat} {roots rootsSub : List Nat}
    (hd : d &&& mask256 = d) (hdSub : dSub &&& mask256 = dSub) (hsub : dSub &&& d = dSub)
    (hT : T &&& dSub = TSub &&& dSub)
    (hnc : isConstB d T = false) (hncSub : isConstB dSub TSub = false)
    (hcov : roots.all (availB dSub rootsSub) = true)
    (singles : List (Nat × Nat × Nat))
    (hs_nd : (singles.map Prod.fst).Nodup)
    (hs_ok : singles.all (fun e => isConstB dSub e.1 && essOK d (T &&& d) (roots.map (· &&& d)) e.1 e.2) = true)
    (hprior : Lower dSub rootsSub TSub L) :
    Lower d roots T (L + singles.length) := by
  have hnc' : ¬ IsConst d T := fun h => by rw [(isConstB_iff _ _).2 h] at hnc; contradiction
  have hncSub' : ¬ IsConst dSub (T &&& d) := by
    intro h
    have e : (T &&& d) &&& dSub = TSub &&& dSub := by
      rw [Nat.and_assoc, Nat.and_comm d dSub, hsub, hT]
    rcases h with h0 | h1
    · exact absurd ((isConstB_iff _ _).2 (Or.inl (e.symm.trans h0))) (by simp [hncSub])
    · exact absurd ((isConstB_iff _ _).2 (Or.inr (e.symm.trans h1))) (by simp [hncSub])
  intro p bank hr ha
  obtain ⟨s, ws, hs_le, hnd, hws_sub, hrun⟩ := reach_to_run hd hnc' hr ha
  have hws_av : ∀ w ∈ ws, Avail dSub rootsSub w := by
    intro w hw
    obtain ⟨r, hr_m, rfl⟩ := List.mem_map.1 (hws_sub w hw)
    have hav := (availB_iff _ _ _).1 (List.all_eq_true.1 hcov r hr_m)
    exact avail_of_eq (by rw [Nat.and_assoc, Nat.and_comm d dSub, hsub]) hav
  obtain ⟨q, next, hq, ht, hle⟩ := contraction hdSub hsub hncSub' hrun (p := 0) (bank := rootsSub) rfl hws_av
  have hTSub_av : Avail dSub next TSub := avail_of_eq (by
    rw [Nat.and_assoc, Nat.and_comm d dSub, hsub, hT]) ht
  have hL : L ≤ q := hprior q next hq hTSub_av
  have hsin_mem : ∀ a ∈ singles.map Prod.fst, a ∈ ws := by
    intro a ha
    obtain ⟨⟨a', r1, r2⟩, hm, rfl⟩ := List.mem_map.1 ha
    have hok := List.all_eq_true.1 hs_ok (a', r1, r2) hm
    simp only [Bool.and_eq_true, essOK, pairOK, bne_iff_ne, List.all_eq_true, Bool.or_eq_true, beq_iff_eq] at hok
    obtain ⟨_, ⟨⟨hr1, hr2⟩, hdiff⟩, hiso⟩ := hok
    by_contra hnot
    apply hdiff
    apply runD_bits hd hrun r1 r2 hr1 hr2
    intro w hw
    rcases hiso w (hws_sub w hw) with rfl | heq
    · exact absurd hw hnot
    · exact heq
  have hsin_const : ∀ a ∈ singles.map Prod.fst, isConstB dSub a = true := by
    intro a ha
    obtain ⟨⟨a', r1, r2⟩, hm, rfl⟩ := List.mem_map.1 ha
    have hok := List.all_eq_true.1 hs_ok _ hm
    simp only [Bool.and_eq_true] at hok
    exact hok.1
  have hcnt := countP_ge_sublist (isConstB dSub) hs_nd hsin_mem hsin_const
  simp only [List.length_map] at hcnt
  omega

def runChoices (d : Nat) (pool : List Nat) : Nat → Nat → Option (List Nat)
  | 0, _ => some pool
  | p + 1, bits =>
    let code := bits &&& 1023
    let op := code &&& 3
    let ia := (code >>> 2) &&& 15
    let ib := (code >>> 6) &&& 15
    if ia < pool.length && (op == 2 || ib < pool.length) then
      let a := pool.getD ia 0
      let b := pool.getD ib 0
      let w := if op == 2 then negD d a else binD d (op == 1) a b
      runChoices d (pool ++ [w]) p (bits >>> 10)
    else none

theorem getD_mem {xs : List Nat} {i : Nat} (hi : i < xs.length) : xs.getD i 0 ∈ xs := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi, Option.getD_some]
  exact List.getElem_mem hi

theorem runChoices_sound {d : Nat} {roots : List Nat} :
    ∀ (p bits q : Nat) (bank pool result : List Nat),
      NatReach d roots q bank →
      (∀ v ∈ pool, Avail d bank v) →
      runChoices d pool p bits = some result →
      ∃ bank', NatReach d roots (q + p) bank' ∧ ∀ v ∈ result, Avail d bank' v
  | 0, _, q, bank, pool, result, hr, hsup, hok => by
    simp only [runChoices, Option.some.injEq] at hok; subst hok; exact ⟨bank, hr, hsup⟩
  | p + 1, bits, q, bank, pool, result, hr, hsup, hok => by
    simp only [runChoices] at hok
    split at hok
    · rename_i hcond
      simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.or_eq_true, beq_iff_eq] at hcond
      obtain ⟨hia, hopb⟩ := hcond
      set code := bits &&& 1023
      set op := code &&& 3
      set ia := (code >>> 2) &&& 15
      set ib := (code >>> 6) &&& 15
      set a := pool.getD ia 0
      set b := pool.getD ib 0
      set w := if op == 2 then negD d a else binD d (op == 1) a b
      have ha : Avail d bank a := hsup a (getD_mem hia)
      have hr1 : NatReach d roots (q + 1) (w :: bank) := by
        by_cases h2 : op = 2
        · simp only [w, h2, beq_self_eq_true, ite_true]
          exact Or.inl ⟨bank, a, rfl, hr, ha⟩
        · have hib : ib < pool.length := hopb.resolve_left h2
          have hb : Avail d bank b := hsup b (getD_mem hib)
          simp only [w, h2, beq_iff_eq, ite_false]
          exact Or.inr ⟨bank, a, b, (op == 1), rfl, hr, ha, hb⟩
      have hsup1 : ∀ v ∈ pool ++ [w], Avail d (w :: bank) v := by
        intro v hv; rcases List.mem_append.1 hv with hv | hv
        · exact avail_cons _ _ (hsup v hv)
        · rw [List.mem_singleton.1 hv]; exact Or.inr ⟨w, List.mem_cons_self, rfl⟩
      obtain ⟨bank', hrb', hsb'⟩ := runChoices_sound p (bits >>> 10) (q + 1) (w :: bank) (pool ++ [w]) result hr1 hsup1 hok
      exact ⟨bank', by simpa [Nat.add_assoc, Nat.add_comm 1] using hrb', hsb'⟩
    · contradiction

def checkCutEntry (dSub : Nat) (rootsSub : List Nat) (LSub s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  let p := (hint >>> 8) &&& 15
  decide (s + p < LSub + ws.countP (isConstB dSub)) &&
  match runChoices dSub rootsSub p (hint >>> 12) with
  | none => false
  | some pool => ws.all (availB dSub pool)

theorem checkCutEntry_sound {d dSub T TSub LSub s : Nat} {rootsSub ws : List Nat}
    (hdSub : dSub &&& mask256 = dSub) (hsub : dSub &&& d = dSub)
    (hT : T &&& dSub = TSub &&& dSub) (hncSub : isConstB dSub TSub = false)
    (hprior : Lower dSub rootsSub TSub LSub) (hint : Nat)
    (hchk : checkCutEntry dSub rootsSub LSub s ws hint = true) :
    ¬ RunD d (T &&& d) s ws := by
  intro hrun
  simp only [checkCutEntry, Bool.and_eq_true, decide_eq_true_eq] at hchk
  obtain ⟨hineq, hmatch⟩ := hchk
  cases hrc : runChoices dSub rootsSub ((hint >>> 8) &&& 15) (hint >>> 12) with
  | none => rw [hrc] at hmatch; contradiction
  | some pool =>
    rw [hrc] at hmatch
    have hsup0 : ∀ v ∈ rootsSub, Avail dSub rootsSub v := fun v hv => Or.inr ⟨v, hv, rfl⟩
    obtain ⟨bank, hrb, hsb⟩ := runChoices_sound _ _ 0 rootsSub rootsSub pool rfl hsup0 hrc
    simp only [Nat.zero_add] at hrb
    have hws_av : ∀ w ∈ ws, Avail dSub bank w := by
      intro w hw
      have hav := (availB_iff _ _ _).1 (List.all_eq_true.1 hmatch w hw)
      rcases hav with hc | ⟨v, hv, he⟩
      · exact Or.inl hc
      · exact avail_of_eq he (hsb v hv)
    have hnc' : ¬ IsConst dSub (T &&& d) := by
      intro h; have e : (T &&& d) &&& dSub = TSub &&& dSub := by rw [Nat.and_assoc, Nat.and_comm d dSub, hsub, hT]
      rcases h with h0 | h1
      · exact absurd ((isConstB_iff _ _).2 (Or.inl (e.symm.trans h0))) (by simp [hncSub])
      · exact absurd ((isConstB_iff _ _).2 (Or.inr (e.symm.trans h1))) (by simp [hncSub])
    obtain ⟨q, next, hq, ht, hle⟩ := contraction hdSub hsub hnc' hrun hrb hws_av
    have hL := hprior q next hq (avail_of_eq (by rw [Nat.and_assoc, Nat.and_comm d dSub, hsub, hT]) ht)
    omega

def coversP (pairs : List (Nat × Nat)) (s : Nat) (ws : List Nat) : Bool :=
  if ws.length == s + 1 then
    pairs.all (fun p => ws.any (fun w => !w.testBit p.1 && w.testBit p.2))
  else
    pairs.all (fun p => ws.any (fun w => w.testBit p.1 != w.testBit p.2))

theorem coversP_ok {d T s : Nat} (hd : d &&& mask256 = d)
    (pairs : List (Nat × Nat))
    (hpairs : pairs.all (fun p => d.testBit p.1 && d.testBit p.2 && !(T &&& d).testBit p.1 && (T &&& d).testBit p.2) = true)
    {ws : List Nat} (h : RunD d (T &&& d) s ws) : coversP pairs s ws = true := by
  unfold coversP
  by_cases hl : ws.length = s + 1
  · simp only [hl, beq_self_eq_true, ite_true, List.all_eq_true, List.any_eq_true]
    intro ⟨u, v⟩ hm
    have hp := List.all_eq_true.1 hpairs (u, v) hm
    simp only [Bool.and_eq_true, Bool.not_eq_true'] at hp
    by_contra! hall
    have hle := runD_bits_le h hl v u hp.1.1.2 hp.1.1.1 (fun w hw => by
      have hbad := hall w hw
      cases hu : w.testBit u <;> cases hv : w.testBit v <;> simp_all)
    rw [hp.1.2, hp.2] at hle; contradiction
  · simp only [hl, beq_iff_eq, ite_false, List.all_eq_true, List.any_eq_true, bne_iff_ne]
    intro ⟨u, v⟩ hm
    have hp := List.all_eq_true.1 hpairs (u, v) hm
    simp only [Bool.and_eq_true, Bool.not_eq_true'] at hp
    by_contra! hall
    have heq := runD_bits hd h u v hp.1.1.1 hp.1.1.2 hall
    rw [hp.1.2, hp.2] at heq; contradiction

def unorientedCov (pairs : List (Nat × Nat)) (ws : List Nat) : Bool :=
  pairs.all (fun p => ws.any (fun w => w.testBit p.1 != w.testBit p.2))

theorem unorientedCov_ok {d T s : Nat} (hd : d &&& mask256 = d)
    (pairs : List (Nat × Nat))
    (hpairs : pairs.all (fun p => d.testBit p.1 && d.testBit p.2 && !(T &&& d).testBit p.1 && (T &&& d).testBit p.2) = true)
    {ws : List Nat} (h : RunD d (T &&& d) s ws) : unorientedCov pairs ws = true := by
  simp only [unorientedCov, List.all_eq_true, List.any_eq_true, bne_iff_ne]
  intro ⟨u, v⟩ hm
  have hp := List.all_eq_true.1 hpairs (u, v) hm
  simp only [Bool.and_eq_true, Bool.not_eq_true'] at hp
  by_contra! hall
  have heq := runD_bits hd h u v hp.1.1.1 hp.1.1.2 hall
  rw [hp.1.2, hp.2] at heq; contradiction

def maskP (m : Nat) : Nat := 2 ^ m - 1

def projBit (rs : List Nat) (w : Nat) : Nat :=
  rs.foldr (fun r acc => (acc <<< 1) ||| (if w.testBit r then 1 else 0)) 0

theorem projBit_testBit (rs : List Nat) (w : Nat) (i : Nat) :
    (projBit rs w).testBit i = if h : i < rs.length then w.testBit rs[i] else false := by
  induction rs generalizing i with
  | nil => simp [projBit]
  | cons r rs ih =>
    cases i with
    | zero =>
      simp only [projBit, List.foldr_cons, Nat.testBit_or, Nat.testBit_shiftLeft,
        Nat.not_le.2 Nat.zero_lt_one, decide_false, Bool.false_and, Bool.false_or,
        List.length_cons, Nat.zero_lt_succ, dite_true, List.getElem_cons_zero]
      cases w.testBit r <;> simp
    | succ i =>
      simp only [projBit, List.foldr_cons, Nat.testBit_or, Nat.testBit_shiftLeft,
        Nat.succ_le_succ (Nat.zero_le i), decide_true, Bool.true_and, Nat.add_sub_cancel,
        List.length_cons, Nat.succ_lt_succ_iff, List.getElem_cons_succ]
      have h1 : (if w.testBit r = true then 1 else 0).testBit (i + 1) = false := by
        cases w.testBit r <;> simp [Nat.testBit_succ]
      rw [h1, Bool.or_false]; exact ih i

theorem projBit_negD {dm : Nat} (hd : dm &&& mask256 = dm) {rs : List Nat}
    (hrs : ∀ r ∈ rs, dm.testBit r = true) (w : Nat) :
    projBit rs (negD dm w) = projBit rs w ^^^ maskP rs.length := by
  apply Nat.eq_of_testBit_eq; intro i
  rw [projBit_testBit, Nat.testBit_xor, projBit_testBit, maskP, Nat.testBit_two_pow_sub_one]
  by_cases hi : i < rs.length
  · have hdr := hrs rs[i] (List.getElem_mem hi)
    have hmr : mask256.testBit rs[i] = true := by
      have := congrArg (fun v => v.testBit rs[i]) hd; simp [Nat.testBit_and, hdr] at this; exact this
    simp [hi, negD, hdr, hmr]
  · simp [hi]

theorem projBit_andD {dm : Nat} {rs : List Nat} (hrs : ∀ r ∈ rs, dm.testBit r = true) (a b : Nat) :
    projBit rs (andD dm a b) = projBit rs a &&& projBit rs b := by
  apply Nat.eq_of_testBit_eq; intro i
  rw [projBit_testBit, Nat.testBit_and, projBit_testBit, projBit_testBit]
  by_cases hi : i < rs.length
  · simp [hi, andD, hrs rs[i] (List.getElem_mem hi)]
  · simp [hi]

theorem projBit_orD {dm : Nat} {rs : List Nat} (hrs : ∀ r ∈ rs, dm.testBit r = true) (a b : Nat) :
    projBit rs (orD dm a b) = projBit rs a ||| projBit rs b := by
  apply Nat.eq_of_testBit_eq; intro i
  rw [projBit_testBit, Nat.testBit_or, projBit_testBit, projBit_testBit]
  by_cases hi : i < rs.length
  · simp [hi, orD, hrs rs[i] (List.getElem_mem hi)]
  · simp [hi]

theorem foldl_or_testBit {α : Type} (g : α → Nat) (xs : List α) (acc i : Nat) :
    (xs.foldl (fun a x => a ||| g x) acc).testBit i = (acc.testBit i || xs.any (fun x => (g x).testBit i)) := by
  induction xs generalizing acc with
  | nil => simp
  | cons x xs ih =>
    simp only [List.foldl_cons, ih, Nat.testBit_or, List.any_cons, Bool.or_assoc]

def coversD (mp s : Nat) (dws : List (Nat × Nat × Nat)) : Bool :=
  if dws.length == s + 1 then
    dws.foldl (fun acc d => acc ||| ((d.2.1 ^^^ mp) &&& d.2.2)) 0 == mp
  else
    dws.foldl (fun acc d => acc ||| (d.2.1 ^^^ d.2.2)) 0 == mp

theorem coversD_eq (pairs : List (Nat × Nat)) (s : Nat) (ws : List Nat) :
    coversD (maskP pairs.length) s (ws.map (fun w => (w, projBit (pairs.map Prod.fst) w, projBit (pairs.map Prod.snd) w))) =
      coversP pairs s ws := by
  set r1s := pairs.map Prod.fst
  set r2s := pairs.map Prod.snd
  set mp := maskP pairs.length
  have hr1 : r1s.length = pairs.length := List.length_map _
  have hr2 : r2s.length = pairs.length := List.length_map _
  unfold coversD coversP
  simp only [List.length_map]
  split
  · apply Bool.eq_iff_iff.2
    rw [beq_iff_eq, List.all_eq_true]
    constructor
    · intro heq pr hpr
      obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.1 hpr
      have hb := congrArg (fun v => v.testBit i) heq
      rw [foldl_or_testBit, Nat.zero_testBit, Bool.false_or, List.any_map] at hb
      simp only [mp, maskP, Nat.testBit_two_pow_sub_one, hi, decide_true] at hb
      obtain ⟨w, hw, hwt⟩ := List.any_eq_true.1 hb
      simp only [Function.comp_def, Nat.testBit_and, Nat.testBit_xor, projBit_testBit, hr1, hr2, hi, dite_true,
        Nat.testBit_two_pow_sub_one, decide_true, Bool.xor_true] at hwt
      exact List.any_eq_true.2 ⟨w, hw, by simpa [r1s, r2s] using hwt⟩
    · intro hall
      apply Nat.eq_of_testBit_eq; intro i
      rw [foldl_or_testBit, Nat.zero_testBit, Bool.false_or, List.any_map]
      simp only [mp, maskP, Nat.testBit_two_pow_sub_one]
      by_cases hi : i < pairs.length
      · simp only [hi, decide_true]
        obtain ⟨w, hw, hwt⟩ := List.any_eq_true.1 (hall pairs[i] (List.getElem_mem hi))
        exact List.any_eq_true.2 ⟨w, hw, by
          simp only [Function.comp_def, Nat.testBit_and, Nat.testBit_xor, projBit_testBit, hr1, hr2, hi, dite_true,
            Nat.testBit_two_pow_sub_one, decide_true, Bool.xor_true, r1s, r2s, List.getElem_map]
          exact hwt⟩
      · simp only [hi, decide_false, List.any_eq_false]
        intro w _
        simp only [Function.comp_def, Nat.testBit_and, Nat.testBit_xor, projBit_testBit, hr1, hr2, hi, dite_false,
          Nat.testBit_two_pow_sub_one, decide_false, Bool.xor_false, Bool.and_false, not_false_eq_true, Bool.false_eq_true]
  · apply Bool.eq_iff_iff.2
    rw [beq_iff_eq, List.all_eq_true]
    constructor
    · intro heq pr hpr
      obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.1 hpr
      have hb := congrArg (fun v => v.testBit i) heq
      rw [foldl_or_testBit, Nat.zero_testBit, Bool.false_or, List.any_map] at hb
      simp only [mp, maskP, Nat.testBit_two_pow_sub_one, hi, decide_true] at hb
      obtain ⟨w, hw, hwt⟩ := List.any_eq_true.1 hb
      simp only [Function.comp_def, Nat.testBit_xor, projBit_testBit, hr1, hr2, hi, dite_true] at hwt
      exact List.any_eq_true.2 ⟨w, hw, by simpa [r1s, r2s, bne] using hwt⟩
    · intro hall
      apply Nat.eq_of_testBit_eq; intro i
      rw [foldl_or_testBit, Nat.zero_testBit, Bool.false_or, List.any_map]
      simp only [mp, maskP, Nat.testBit_two_pow_sub_one]
      by_cases hi : i < pairs.length
      · simp only [hi, decide_true]
        obtain ⟨w, hw, hwt⟩ := List.any_eq_true.1 (hall pairs[i] (List.getElem_mem hi))
        exact List.any_eq_true.2 ⟨w, hw, by
          simp only [Function.comp_def, Nat.testBit_xor, projBit_testBit, hr1, hr2, hi, dite_true, r1s, r2s, List.getElem_map]
          simpa [bne] using hwt⟩
      · simp only [hi, decide_false, List.any_eq_false]
        intro w _
        simp only [Function.comp_def, Nat.testBit_xor, projBit_testBit, hr1, hr2, hi, dite_false,
          Bool.xor_false, Bool.false_eq_true, not_false_eq_true]

theorem erase_map_inj {α β : Type} [BEq α] [LawfulBEq α] [BEq β] [LawfulBEq β]
    (f : α → β) (hinj : Function.Injective f) (xs : List α) (a : α) :
    (xs.map f).erase (f a) = (xs.erase a).map f := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.map_cons, List.erase_cons]
    by_cases h : x = a
    · subst h; simp
    · have hf : (f x == f a) = false := beq_false_of_ne (fun e => h (hinj e))
      have hx : (x == a) = false := beq_false_of_ne h
      simp [hf, hx, ih]

def value6 (a b c d e f : Bool) : Nat :=
  let x := b.toNat + c.toNat
  let y := (!e).toNat + (!f).toNat
  if a then (if d then y else max x (max y (x + y - 1))) else (if d then 0 else x)

theorem value6_and : ∀ a b c d e f g h i j l m : Bool,
    value6 (a && g) (b && h) (c && i) (d && j) (e && l) (f && m)
      ≤ value6 a b c d e f + value6 g h i j l m := by decide +kernel

theorem value6_or : ∀ a b c d e f g h i j l m : Bool,
    value6 (a || g) (b || h) (c || i) (d || j) (e || l) (f || m)
      ≤ value6 a b c d e f + value6 g h i j l m := by decide +kernel

theorem score_bound {d y s ws} (h : RunD d y s ws) (hl : ws.length = s + 1)
    (v : Nat → Nat) (hand : ∀ a b, v (andD d a b) ≤ v a + v b)
    (hor : ∀ a b, v (orD d a b) ≤ v a + v b) : v y ≤ (ws.map v).sum := by
  induction h using Run.fold with
  | done => simp
  | perm p _ ih => rw [← (p.map v).sum_eq]; exact ih (p.length_eq.trans hl)
  | one save _ _ _ h _ => have hh := run_len h; cases save <;> simp [kept] at hh hl <;> omega
  | two conj ka kb _ _ _ h ih =>
    have hh := run_len h; cases ka <;> cases kb <;> simp [kept] at hh hl <;> try omega
    have ih' := ih (by simp [kept]; omega)
    cases conj <;> simp [kept] at ih' ⊢ <;>
      first | grw [← Nat.add_assoc, ← hand]; exact ih' | grw [← Nat.add_assoc, ← hor]; exact ih'

def eval6 (a b c d e f v : Nat) := value6 (v.testBit a) (v.testBit b) (v.testBit c)
    (v.testBit d) (v.testBit e) (v.testBit f)

theorem eval6_bound {dm y s ws} (h : RunD dm y s ws) (hl : ws.length = s + 1)
    (a b c d e f : Nat)
    (ha : dm.testBit a = true) (hb : dm.testBit b = true) (hc : dm.testBit c = true)
    (hd : dm.testBit d = true) (he : dm.testBit e = true) (hf : dm.testBit f = true) :
    eval6 a b c d e f y ≤ (ws.map (eval6 a b c d e f)).sum := by
  apply score_bound h hl
  · intro v w
    simpa only [eval6, andD, Nat.testBit_and, ha, hb, hc, hd, he, hf, Bool.and_true] using value6_and
      (v.testBit a) (v.testBit b) (v.testBit c) (v.testBit d) (v.testBit e) (v.testBit f)
      (w.testBit a) (w.testBit b) (w.testBit c) (w.testBit d) (w.testBit e) (w.testBit f)
  · intro v w
    simpa only [eval6, orD, Nat.testBit_and, Nat.testBit_or, ha, hb, hc, hd, he, hf, Bool.and_true] using value6_or
      (v.testBit a) (v.testBit b) (v.testBit c) (v.testBit d) (v.testBit e) (v.testBit f)
      (w.testBit a) (w.testBit b) (w.testBit c) (w.testBit d) (w.testBit e) (w.testBit f)

def sumBelow (v : Nat → Nat) : List Nat → Nat → Bool
  | [], n => n != 0
  | w :: ws, n => decide (v w < n) && sumBelow v ws (n - v w)

theorem sumBelow_iff (v : Nat → Nat) (ws : List Nat) (n : Nat) :
    sumBelow v ws n = true ↔ (ws.map v).sum < n := by
  induction ws generalizing n with
  | nil => simp [sumBelow]
  | cons w ws ih => rw [sumBelow, Bool.and_eq_true, decide_eq_true_eq, ih, List.map_cons, List.sum_cons]; omega

def scoreCheck (dm y s : Nat) (ws : List Nat) (code : Nat) : Bool :=
  let a := code &&& 255
  let b := (code >>> 8) &&& 255
  let c := (code >>> 16) &&& 255
  let d := (code >>> 24) &&& 255
  let e := (code >>> 32) &&& 255
  let f := (code >>> 40) &&& 255
  dm.testBit a && dm.testBit b && dm.testBit c && dm.testBit d && dm.testBit e && dm.testBit f &&
    ws.length == s + 1 && sumBelow (eval6 a b c d e f) ws (eval6 a b c d e f y)

theorem scoreCheck_no {dm y s ws} (h : RunD dm y s ws) (code : Nat) :
    scoreCheck dm y s ws code = false := by
  unfold scoreCheck
  by_cases hok : dm.testBit (code &&& 255) = true ∧ dm.testBit ((code >>> 8) &&& 255) = true ∧
      dm.testBit ((code >>> 16) &&& 255) = true ∧ dm.testBit ((code >>> 24) &&& 255) = true ∧
      dm.testBit ((code >>> 32) &&& 255) = true ∧ dm.testBit ((code >>> 40) &&& 255) = true ∧
      ws.length = s + 1
  · obtain ⟨ha, hb, hc, hd, he, hf, hl⟩ := hok
    simp only [ha, hb, hc, hd, he, hf, hl, beq_self_eq_true, Bool.true_and]
    by_contra hbad
    have hsum := (sumBelow_iff _ _ _).1 (Bool.eq_true_of_not_eq_false hbad)
    exact (Nat.not_lt_of_ge (eval6_bound h hl _ _ _ _ _ _ ha hb hc hd he hf)) hsum
  · by_contra hbad
    have ht := Bool.eq_true_of_not_eq_false hbad
    simp only [Bool.and_eq_true, beq_iff_eq] at ht
    exact hok ⟨ht.1.1.1.1.1.1.1, ht.1.1.1.1.1.1.2, ht.1.1.1.1.1.2, ht.1.1.1.1.2, ht.1.1.1.2, ht.1.1.2, ht.1.2⟩

def scr (dm y s : Nat) (pool : List Nat) (zs : List Nat) : Bool :=
  zs.length == s + 1 && pool.any (scoreCheck dm y s zs)

theorem scr_no {dm y s : Nat} (pool : List Nat) {zs : List Nat}
    (h : RunD dm y s zs) : scr dm y s pool zs = false := by
  unfold scr; rw [Bool.and_eq_false_iff]; right; rw [List.any_eq_false]
  intro x _; rw [scoreCheck_no h x]; simp

def nextD (dm : Nat) (slack : Nat) (ws : List Nat) (f : List Nat → Bool) : Bool :=
  ws.any fun a =>
    let ra := ws.erase a
    (slack ≥ 1 &&
      (let w := negD dm a
       w != 0 && w != dm && !(ws.contains w) &&
         (f (w :: ra) || (slack ≥ 2 && f (w :: a :: ra))))) ||
    ra.any fun b =>
      a ≤ b && (let r := ra.erase b
        [false, true].any fun conj =>
          let w := if conj then andD dm a b else orD dm a b
          w != 0 && w != dm && !(ws.contains w) &&
            (f (w :: r) || (slack ≥ 1 && (f (w :: a :: r) || f (w :: b :: r))) ||
              (slack ≥ 2 && f (w :: a :: b :: r))))

theorem nextD_one {dm y a rest} {save : Bool} {s ws} (p : (a :: rest).Perm ws)
    (h0 : negD dm a ≠ 0) (hd : negD dm a ≠ dm) (hnm : negD dm a ∉ (a :: rest))
    (h : RunD dm y s (negD dm a :: kept save a rest))
    (f : List Nat → Bool) (hf : ∀ ys, RunD dm y s ys → f ys = true) :
    nextD dm (s + 2 - ws.length) ws f = true := by
  have ha := p.mem_iff.1 List.mem_cons_self
  have pr : rest.Perm (ws.erase a) := (p.trans (List.perm_cons_erase ha)).cons_inv
  have hh := run_len h; have hl := p.length_eq; simp only [List.length_cons] at hl hh
  have hsl : 1 ≤ s + 2 - ws.length := by cases save <;> simp [kept] at hh <;> omega
  have hnc : ws.contains (negD dm a) = false := by
    cases h : ws.contains (negD dm a) with
    | false => rfl
    | true => exact absurd (p.mem_iff.2 (by simpa using h)) hnm
  have h0b : (negD dm a != 0) = true := bne_iff_ne.2 h0
  have hdb : (negD dm a != dm) = true := bne_iff_ne.2 hd
  apply List.any_eq_true.2 ⟨a, ha, ?_⟩
  rw [Bool.or_eq_true]; left; rw [Bool.and_eq_true]; refine ⟨decide_eq_true hsl, ?_⟩
  simp only [h0b, hdb, hnc, Bool.not_false, Bool.true_and]
  have ht := hf _ (Run.perm ((keep_perm pr save a).cons _) h)
  cases save with
  | false => simp [kept] at ht; simp [ht]
  | true => simp [kept] at ht hh; simp [ht, show 2 ≤ s + 2 - ws.length by omega]

theorem nextD_two_sorted {dm y a b rest} {conj ka kb : Bool} {s ws} (hab : a ≤ b)
    (p : (a :: b :: rest).Perm ws)
    (h0 : (if conj then andD dm a b else orD dm a b) ≠ 0)
    (hd : (if conj then andD dm a b else orD dm a b) ≠ dm)
    (hnm : (if conj then andD dm a b else orD dm a b) ∉ (a :: b :: rest))
    (h : RunD dm y s ((if conj then andD dm a b else orD dm a b) :: kept ka a (kept kb b rest)))
    (f : List Nat → Bool) (hf : ∀ ys, RunD dm y s ys → f ys = true) :
    nextD dm (s + 2 - ws.length) ws f = true := by
  have ha := p.mem_iff.1 List.mem_cons_self
  have pp := (p.trans (List.perm_cons_erase ha)).cons_inv
  have hb := pp.mem_iff.1 List.mem_cons_self
  have pr := (pp.trans (List.perm_cons_erase hb)).cons_inv
  have hh := run_len h; have hl := p.length_eq; simp only [List.length_cons] at hl hh
  have hnc : ws.contains (if conj then andD dm a b else orD dm a b) = false := by
    cases h : ws.contains (if conj then andD dm a b else orD dm a b) with
    | false => rfl
    | true => exact absurd (p.mem_iff.2 (by simpa using h)) hnm
  have h0b : ((if conj then andD dm a b else orD dm a b) != 0) = true := bne_iff_ne.2 h0
  have hdb : ((if conj then andD dm a b else orD dm a b) != dm) = true := bne_iff_ne.2 hd
  apply List.any_eq_true.2 ⟨a, ha, ?_⟩
  rw [Bool.or_eq_true]; right; apply List.any_eq_true.2 ⟨b, hb, ?_⟩
  rw [Bool.and_eq_true]; refine ⟨decide_eq_true hab, ?_⟩
  apply List.any_eq_true.2 ⟨conj, by cases conj <;> simp, ?_⟩
  simp only [h0b, hdb, hnc, Bool.not_false, Bool.true_and]
  have ht := hf _ (Run.perm ((keep_perm (keep_perm pr kb b) ka a).cons _) h)
  cases ka <;> cases kb <;> simp [kept] at ht hh <;>
    simp only [ht, Bool.true_or, Bool.or_true, Bool.and_true] <;>
    first | (simp [show 2 ≤ s + 2 - ws.length by omega]) | (simp [show 1 ≤ s + 2 - ws.length by omega])

theorem nextD_two {dm y a b rest} {conj ka kb : Bool} {s ws} (p : (a :: b :: rest).Perm ws)
    (h0 : (if conj then andD dm a b else orD dm a b) ≠ 0)
    (hd : (if conj then andD dm a b else orD dm a b) ≠ dm)
    (hnm : (if conj then andD dm a b else orD dm a b) ∉ (a :: b :: rest))
    (h : RunD dm y s ((if conj then andD dm a b else orD dm a b) :: kept ka a (kept kb b rest)))
    (f : List Nat → Bool) (hf : ∀ ys, RunD dm y s ys → f ys = true) :
    nextD dm (s + 2 - ws.length) ws f = true := by
  rcases le_total a b with hab | hba
  · exact nextD_two_sorted hab p h0 hd hnm h f hf
  · have he : (if conj then andD dm a b else orD dm a b) = (if conj then andD dm b a else orD dm b a) := by
      cases conj <;> simp [andD, orD, Nat.and_comm, Nat.or_comm]
    have hnm' : (if conj then andD dm b a else orD dm b a) ∉ (b :: a :: rest) := by
      rw [← he]; intro hm; exact hnm ((List.Perm.swap _ _ _).mem_iff.1 hm)
    apply nextD_two_sorted (conj := conj) (ka := kb) (kb := ka) hba ((List.Perm.swap _ _ _).trans p)
      (he ▸ h0) (he ▸ hd) hnm' _ f hf
    rw [he] at h; apply Run.perm (List.Perm.cons _ ?_) h
    cases ka <;> cases kb <;> simp [kept]; exact List.Perm.swap _ _ _

theorem nextD_complete {dm y t ws} (h : RunD dm y t ws) :
    ∀ s, t = s + 1 → ∀ zs, ws.Perm zs → ∀ f : List Nat → Bool,
      (∀ ys, RunD dm y s ys → f ys = true) →
      nextD dm (s + 2 - zs.length) zs f = true := by
  induction h using Run.fold with
  | done => simp
  | perm p _ ih => intro s he zs q; exact ih s he zs (p.trans q)
  | one save h0 hd hnm h _ => intro s he zs p f hf; cases he; exact nextD_one p h0 hd hnm h f hf
  | two conj ka kb h0 hd hnm h _ => intro s he zs p f hf; cases he; exact nextD_two p h0 hd hnm h f hf

def span (f : Nat → Bool) : Nat → Nat → Bool
  | 0, _ => true
  | n + 1, i => f i && span f n (i + 1)

theorem span_ok {f n o} (h : span f n o = true) : ∀ i, o ≤ i → i < o + n → f i = true := by
  induction n generalizing o with
  | zero => omega
  | succ n ih =>
    simp only [span, Bool.and_eq_true] at h; intro i hi hj
    rcases Nat.eq_or_lt_of_le hi with rfl | hi
    · exact h.1
    · exact ih h.2 i (by omega) (by omega)

theorem range_split {P : Nat → Prop} {lo mid hi : Nat}
    (h1 : ∀ i, lo ≤ i → i < mid → P i) (h2 : ∀ i, mid ≤ i → i < hi → P i) :
    ∀ i, lo ≤ i → i < hi → P i := fun i hlo hhi =>
  if h : i < mid then h1 i hlo h else h2 i (Nat.le_of_not_lt h) hhi

def fld (T w i : Nat) : Nat :=
  (T >>> (w * i)) &&& (if w == 32 then 4294967295 else if w == 52 then 4503599627370495 else if w == 256 then mask256 else 2 ^ w - 1)

def bsr (read : Nat → Nat) (h : Nat) : Nat → Nat → Nat → Nat
  | 0, lo, _ => lo
  | f + 1, lo, hi =>
    if lo + 1 < hi then
      (if read ((lo + hi) / 2) ≤ h then bsr read h f ((lo + hi) / 2) hi
       else bsr read h f lo ((lo + hi) / 2))
    else lo

def hw256 (seed w : Nat) : Nat :=
  let x := (((w &&& 4294967295) ^^^ seed) * 2654435761 +
            (((w >>> 32) &&& 4294967295) ^^^ seed) * 2246822521 +
            (((w >>> 64) &&& 4294967295) ^^^ seed) * 3266489917 +
            (((w >>> 96) &&& 4294967295) ^^^ seed) * 668265263 +
            (((w >>> 128) &&& 4294967295) ^^^ seed) * 374761393 +
            (((w >>> 160) &&& 4294967295) ^^^ seed) * 1274126177 +
            (((w >>> 192) &&& 4294967295) ^^^ seed) * 2869860233 +
            (((w >>> 224) &&& 4294967295) ^^^ seed) * 1640531527) &&& 4294967295
  let y := ((x ^^^ (x >>> 16)) * 2246822519) &&& 4294967295
  ((y ^^^ (y >>> 13)) * 3266489917) &&& 4294967295

def hz (seed : Nat) : List Nat → Nat
  | [] => 0
  | w :: t => hw256 seed w + hz seed t

def hk (seed : Nat) (zs : List Nat) : Nat := hz seed zs &&& 4294967295

def found (S : Nat → Nat → List Nat) (N : Nat → Nat) (idx : Nat → List Nat → Nat)
    (s : Nat) (zs : List Nat) : Bool :=
  decide (idx s zs < N s) && zs.isPerm (S s (idx s zs))

def foundH (S : Nat → Nat → List Nat) (N : Nat → Nat) (htAt : Nat → Nat → Nat)
    (idxH : Nat → Nat → Nat) (s h : Nat) (zs : List Nat) : Bool :=
  let i := idxH s h
  decide (i < N s) && (htAt s i == h) && zs.isPerm (S s i)

def nextD_decor (dm mp : Nat) (slack : Nat) (dws : List (Nat × Nat × Nat))
    (f : List (Nat × Nat × Nat) → Bool) : Bool :=
  dws.any fun da =>
    let a := da.1
    let ra := dws.erase da
    (slack ≥ 1 &&
      (let w := negD dm a
       w != 0 && w != dm && !(dws.any (fun x => x.1 == w)) &&
         let dw := (w, da.2.1 ^^^ mp, da.2.2 ^^^ mp)
         (f (dw :: ra) || (slack ≥ 2 && f (dw :: da :: ra))))) ||
    ra.any fun db =>
      let b := db.1
      a ≤ b && (let r := ra.erase db
        [false, true].any fun conj =>
          let w := if conj then andD dm a b else orD dm a b
          w != 0 && w != dm && !(dws.any (fun x => x.1 == w)) &&
            let dw := if conj then (w, da.2.1 &&& db.2.1, da.2.2 &&& db.2.2)
                      else (w, da.2.1 ||| db.2.1, da.2.2 ||| db.2.2)
            (f (dw :: r) || (slack ≥ 1 && (f (dw :: da :: r) || f (dw :: db :: r))) ||
              (slack ≥ 2 && f (dw :: da :: db :: r))))

theorem nextD_decor_gen (dm mp : Nat) (dec : Nat → Nat × Nat × Nat)
    (hfst : ∀ w, (dec w).1 = w)
    (hneg : ∀ a, (negD dm a, (dec a).2.1 ^^^ mp, (dec a).2.2 ^^^ mp) = dec (negD dm a))
    (hbin : ∀ (c : Bool) a b,
      (if c then (if c then andD dm a b else orD dm a b, (dec a).2.1 &&& (dec b).2.1, (dec a).2.2 &&& (dec b).2.2)
       else (if c then andD dm a b else orD dm a b, (dec a).2.1 ||| (dec b).2.1, (dec a).2.2 ||| (dec b).2.2)) =
      dec (if c then andD dm a b else orD dm a b))
    (slack : Nat) (ws : List Nat) (g : List (Nat × Nat × Nat) → Bool) :
    nextD_decor dm mp slack (ws.map dec) g = nextD dm slack ws (fun zs => g (zs.map dec)) := by
  have hinj : Function.Injective dec := fun x y h => by rw [← hfst x, ← hfst y, h]
  have herase : ∀ (l : List Nat) x, (l.map dec).erase (dec x) = (l.erase x).map dec :=
    fun l x => erase_map_inj dec hinj l x
  have hcont : ∀ (l : List Nat) w, (l.map dec).any (fun x => x.1 == w) = l.contains w := by
    intro l w; apply Bool.eq_iff_iff.2; simp [hfst]
  unfold nextD_decor nextD
  simp only [List.any_map, Function.comp_def, hfst, herase, hcont, hneg, hbin, List.map_cons]

theorem nextD_decor_eq {dm : Nat} (hd : dm &&& mask256 = dm)
    (pairs : List (Nat × Nat))
    (hr1 : ∀ r ∈ pairs.map Prod.fst, dm.testBit r = true)
    (hr2 : ∀ r ∈ pairs.map Prod.snd, dm.testBit r = true)
    (slack : Nat) (ws : List Nat) (g : List (Nat × Nat × Nat) → Bool) :
    let dec := fun w => (w, projBit (pairs.map Prod.fst) w, projBit (pairs.map Prod.snd) w)
    nextD_decor dm (maskP pairs.length) slack (ws.map dec) g =
      nextD dm slack ws (fun zs => g (zs.map dec)) := by
  intro dec
  apply nextD_decor_gen
  · intro w; rfl
  · intro a
    simp only [dec, projBit_negD hd hr1, projBit_negD hd hr2, List.length_map]
  · intro c a b
    cases c <;> simp only [dec, ↓reduceIte, Bool.false_eq_true, projBit_andD hr1, projBit_andD hr2,
      projBit_orD hr1, projBit_orD hr2]

def colB (mp : Nat) (d : Bool) (p : Nat × Nat) : Nat :=
  if d then (p.1 ^^^ mp) &&& p.2 else p.1 ^^^ p.2

def addC (x : Nat) (c : Nat × Nat × Nat) : Nat × Nat × Nat :=
  (c.1 ||| x, c.2.1 ||| (c.1 &&& x), c.2.2 ||| (c.2.1 &&& x))

def cov3 (mp : Nat) (d : Bool) (dws : List (Nat × Nat × Nat)) : Nat × Nat × Nat :=
  dws.foldl (fun c dw => addC (colB mp d dw.2) c) (0, 0, 0)

def takeOne (c : Nat × Nat × Nat) (x : Nat) : Nat := (c.1 ^^^ x) ||| c.2.1
def takeTwo (c : Nat × Nat × Nat) (x y : Nat) : Nat :=
  (c.1 ^^^ (x ||| y)) ||| (c.2.1 &&& (x ^^^ y)) ||| c.2.2

theorem cov3_bit (mp : Nat) (d : Bool) (dws : List (Nat × Nat × Nat)) (i : Nat) :
    let k := dws.countP (fun dw => (colB mp d dw.2).testBit i)
    (cov3 mp d dws).1.testBit i = decide (1 ≤ k) ∧
    (cov3 mp d dws).2.1.testBit i = decide (2 ≤ k) ∧
    (cov3 mp d dws).2.2.testBit i = decide (3 ≤ k) := by
  have hgen : ∀ (xs : List (Nat × Nat × Nat)) (c : Nat × Nat × Nat) (k0 : Nat),
      (c.1.testBit i = decide (1 ≤ k0) ∧ c.2.1.testBit i = decide (2 ≤ k0) ∧ c.2.2.testBit i = decide (3 ≤ k0)) →
      let k := k0 + xs.countP (fun dw => (colB mp d dw.2).testBit i)
      (xs.foldl (fun acc dw => addC (colB mp d dw.2) acc) c).1.testBit i = decide (1 ≤ k) ∧
      (xs.foldl (fun acc dw => addC (colB mp d dw.2) acc) c).2.1.testBit i = decide (2 ≤ k) ∧
      (xs.foldl (fun acc dw => addC (colB mp d dw.2) acc) c).2.2.testBit i = decide (3 ≤ k) := by
    intro xs
    induction xs with
    | nil => intro c k0 ⟨h1, h2, h3⟩; simp [h1, h2, h3]
    | cons dw xs ih =>
      intro c k0 ⟨h1, h2, h3⟩
      simp only [List.foldl_cons, List.countP_cons]
      have hc : (addC (colB mp d dw.2) c).1.testBit i =
            decide (1 ≤ k0 + (if (colB mp d dw.2).testBit i then 1 else 0)) ∧
          (addC (colB mp d dw.2) c).2.1.testBit i =
            decide (2 ≤ k0 + (if (colB mp d dw.2).testBit i then 1 else 0)) ∧
          (addC (colB mp d dw.2) c).2.2.testBit i =
            decide (3 ≤ k0 + (if (colB mp d dw.2).testBit i then 1 else 0)) := by
        simp only [addC, Nat.testBit_or, Nat.testBit_and, h1, h2, h3]
        cases hb : (colB mp d dw.2).testBit i <;>
          rcases k0 with _ | _ | _ | k0 <;>
          simp [hb, Nat.le_add_left]
      have ih' := ih (addC (colB mp d dw.2) c) (k0 + (if (colB mp d dw.2).testBit i then 1 else 0)) hc
      cases hb : (colB mp d dw.2).testBit i <;> simp only [hb, ↓reduceIte, Bool.false_eq_true, Nat.add_zero] at ih' ⊢
      · exact ih'
      · simpa only [Nat.add_assoc, Nat.add_comm 1] using ih'
  simpa only [cov3, Nat.zero_testBit, Nat.zero_add] using hgen dws (0, 0, 0) 0 (by simp)

theorem cov3_perm (mp : Nat) (d : Bool) {xs ys : List (Nat × Nat × Nat)} (p : xs.Perm ys) :
    cov3 mp d xs = cov3 mp d ys := by
  have heq : ∀ i, (cov3 mp d xs).1.testBit i = (cov3 mp d ys).1.testBit i ∧
      (cov3 mp d xs).2.1.testBit i = (cov3 mp d ys).2.1.testBit i ∧
      (cov3 mp d xs).2.2.testBit i = (cov3 mp d ys).2.2.testBit i := by
    intro i
    obtain ⟨a1, a2, a3⟩ := cov3_bit mp d xs i
    obtain ⟨b1, b2, b3⟩ := cov3_bit mp d ys i
    rw [p.countP_eq] at a1 a2 a3
    exact ⟨a1.trans b1.symm, a2.trans b2.symm, a3.trans b3.symm⟩
  apply Prod.ext
  · exact Nat.eq_of_testBit_eq (fun i => (heq i).1)
  · apply Prod.ext
    · exact Nat.eq_of_testBit_eq (fun i => (heq i).2.1)
    · exact Nat.eq_of_testBit_eq (fun i => (heq i).2.2)

theorem takeOne_eq (mp : Nat) (d : Bool) (a : Nat × Nat × Nat) (rest : List (Nat × Nat × Nat)) :
    takeOne (cov3 mp d (a :: rest)) (colB mp d a.2) = (cov3 mp d rest).1 := by
  apply Nat.eq_of_testBit_eq; intro i
  obtain ⟨h1, h2, _⟩ := cov3_bit mp d (a :: rest) i
  obtain ⟨r1, _, _⟩ := cov3_bit mp d rest i
  simp only [takeOne, Nat.testBit_or, Nat.testBit_xor, h1, h2, r1, List.countP_cons]
  set k := rest.countP (fun dw => (colB mp d dw.2).testBit i)
  cases ha : (colB mp d a.2).testBit i <;> simp only [ha, Bool.false_eq_true, ↓reduceIte] <;>
    rcases k with _ | _ | _ | k
  · decide
  · decide
  · decide
  · simp only [show 1 ≤ k + 3 by omega, show 2 ≤ k + 3 by omega, decide_true, Bool.xor_false, Bool.or_true]
  · decide
  · decide
  · decide
  · simp only [show 1 ≤ k + 3 + 1 by omega, show 2 ≤ k + 3 + 1 by omega, show 1 ≤ k + 3 by omega,
      decide_true, Bool.xor_true, Bool.or_true, Bool.or_false]

theorem takeTwo_eq (mp : Nat) (d : Bool) (a b : Nat × Nat × Nat) (rest : List (Nat × Nat × Nat)) :
    takeTwo (cov3 mp d (a :: b :: rest)) (colB mp d a.2) (colB mp d b.2) = (cov3 mp d rest).1 := by
  apply Nat.eq_of_testBit_eq; intro i
  obtain ⟨h1, h2, h3⟩ := cov3_bit mp d (a :: b :: rest) i
  obtain ⟨r1, _, _⟩ := cov3_bit mp d rest i
  simp only [takeTwo, Nat.testBit_or, Nat.testBit_and, Nat.testBit_xor, h1, h2, h3, r1, List.countP_cons]
  set k := rest.countP (fun dw => (colB mp d dw.2).testBit i)
  cases ha : (colB mp d a.2).testBit i <;> cases hb : (colB mp d b.2).testBit i <;>
    simp only [ha, hb, Bool.false_eq_true, ↓reduceIte] <;>
    rcases k with _ | _ | _ | k <;>
    (first | decide | simp only [
      show 1 ≤ k + 3 by omega, show 2 ≤ k + 3 by omega, show 3 ≤ k + 3 by omega,
      show 1 ≤ k + 3 + 1 by omega, show 2 ≤ k + 3 + 1 by omega, show 3 ≤ k + 3 + 1 by omega,
      show 1 ≤ k + 3 + 1 + 1 by omega, show 2 ≤ k + 3 + 1 + 1 by omega, show 3 ≤ k + 3 + 1 + 1 by omega,
      decide_true, Bool.xor_true, Bool.xor_false, Bool.or_true, Bool.or_false, Bool.and_true, Bool.and_false])

theorem cov3_coversD (mp s : Nat) (dw : Nat × Nat × Nat) (rest : List (Nat × Nat × Nat)) :
    let d := (dw :: rest).length == s + 1
    ((cov3 mp d rest).1 ||| colB mp d dw.2 == mp) = coversD mp s (dw :: rest) := by
  intro d
  have e : ∀ b : Bool, ((cov3 mp b rest).1 ||| colB mp b dw.2) =
      (dw :: rest).foldl (fun acc x => acc ||| colB mp b x.2) 0 := by
    intro b; apply Nat.eq_of_testBit_eq; intro i
    obtain ⟨h1, _, _⟩ := cov3_bit mp b rest i
    rw [foldl_or_testBit, Nat.zero_testBit, Bool.false_or, Nat.testBit_or, h1, List.any_cons]
    have hp : decide (1 ≤ rest.countP (fun dw => (colB mp b dw.2).testBit i)) =
        rest.any (fun x => (colB mp b x.2).testBit i) := by
      rw [Bool.eq_iff_iff, decide_eq_true_eq, Nat.succ_le_iff, List.countP_pos_iff, List.any_eq_true]
    rw [hp, Bool.or_comm]
  have hf : ∀ b : Bool, (cov3 mp b rest).1 ||| colB mp b dw.2 =
      (dw :: rest).foldl (fun acc x => acc ||| (if b then (x.2.1 ^^^ mp) &&& x.2.2 else x.2.1 ^^^ x.2.2)) 0 := by
    intro b; simpa only [colB] using e b
  unfold coversD
  dsimp only [d]
  cases (dw :: rest).length == s + 1
  · simpa only [Bool.false_eq_true, ↓reduceIte] using congrArg (· == mp) (hf false)
  · simpa only [↓reduceIte] using congrArg (· == mp) (hf true)

def nextD_cov (dm mp s slack : Nat) (dws : List (Nat × Nat × Nat))
    (f : List (Nat × Nat × Nat) → Bool) : Bool :=
  let len := dws.length
  let covF := cov3 mp false dws
  let covT := cov3 mp true dws
  let du0 := len == s + 1
  let du1 := len + 1 == s + 1
  let db0 := len - 1 == s + 1
  let db1 := len == s + 1
  let db2 := len + 1 == s + 1
  dws.any fun da =>
    let a := da.1
    (slack ≥ 1 &&
      (let pneg := (da.2.1 ^^^ mp, da.2.2 ^^^ mp)
       let uok0 := (takeOne (if du0 then covT else covF) (colB mp du0 da.2) ||| colB mp du0 pneg) == mp
       let uok1 := slack ≥ 2 && (((if du1 then covT.1 else covF.1) ||| colB mp du1 pneg) == mp)
       (uok0 || uok1) &&
       (let w := negD dm a
        w != 0 && w != dm && !(dws.any (fun x => x.1 == w)) &&
          let dw := (w, pneg)
          let ra := dws.erase da
          ((uok0 && f (dw :: ra)) || (uok1 && f (dw :: da :: ra)))))) ||
    (dws.erase da).any fun db =>
      let b := db.1
      a ≤ b &&
        [false, true].any fun conj =>
          let pz := if conj then (da.2.1 &&& db.2.1, da.2.2 &&& db.2.2)
                    else (da.2.1 ||| db.2.1, da.2.2 ||| db.2.2)
          let ok0 := (takeTwo (if db0 then covT else covF) (colB mp db0 da.2) (colB mp db0 db.2) ||| colB mp db0 pz) == mp
          let ok1a := slack ≥ 1 && ((takeOne (if db1 then covT else covF) (colB mp db1 db.2) ||| colB mp db1 pz) == mp)
          let ok1b := slack ≥ 1 && ((takeOne (if db1 then covT else covF) (colB mp db1 da.2) ||| colB mp db1 pz) == mp)
          let ok2 := slack ≥ 2 && (((if db2 then covT.1 else covF.1) ||| colB mp db2 pz) == mp)
          (ok0 || ok1a || ok1b || ok2) &&
          (let w := if conj then andD dm a b else orD dm a b
           w != 0 && w != dm && !(dws.any (fun x => x.1 == w)) &&
             let dw := (w, pz)
             let r := (dws.erase da).erase db
             ((ok0 && f (dw :: r)) || (ok1a && f (dw :: da :: r)) || (ok1b && f (dw :: db :: r)) || (ok2 && f (dw :: da :: db :: r))))

theorem nextD_cov_eq (dm mp s slack : Nat) (dws : List (Nat × Nat × Nat))
    (g : List (Nat × Nat × Nat) → Bool) :
    nextD_cov dm mp s slack dws g =
      nextD_decor dm mp slack dws (fun dzs => coversD mp s dzs && g dzs) := by
  unfold nextD_cov nextD_decor
  dsimp only
  apply Bool.eq_iff_iff.2; simp only [List.any_eq_true, Bool.or_eq_true, Bool.and_eq_true]
  constructor
  · rintro ⟨da, hda, hrest⟩
    refine ⟨da, hda, ?_⟩
    rcases hrest with ⟨hsl, _, ⟨⟨hw0, hwdm⟩, hnw⟩, hfx⟩ | ⟨db, hdb, hab, conj, hcj, _, ⟨⟨hw0, hwdm⟩, hnw⟩, hfx⟩
    · left
      refine ⟨hsl, ⟨⟨hw0, hwdm⟩, hnw⟩, ?_⟩
      set dw := (negD dm da.1, da.2.1 ^^^ mp, da.2.2 ^^^ mp)
      set ra := dws.erase da
      have hp : dws.Perm (da :: ra) := List.perm_cons_erase hda
      have hcov0 : ((takeOne (if dws.length == s + 1 then cov3 mp true dws else cov3 mp false dws)
          (colB mp (dws.length == s + 1) da.2) ||| colB mp (dws.length == s + 1) (da.2.1 ^^^ mp, da.2.2 ^^^ mp)) == mp) =
          coversD mp s (dw :: ra) := by
        have hl : (dw :: ra).length = dws.length := by simp [hp.length_eq]
        have hc : ∀ d, cov3 mp d dws = cov3 mp d (da :: ra) := fun d => cov3_perm mp d hp
        have hc0 := cov3_coversD mp s dw ra
        rw [hl] at hc0
        cases hd : (dws.length == s + 1) <;> simp only [hd, Bool.false_eq_true, ↓reduceIte] at hc0 ⊢
        · rw [hc false, takeOne_eq, hc0]
        · rw [hc true, takeOne_eq, hc0]
      have hcov1 :
          (((if dws.length + 1 == s + 1 then (cov3 mp true dws).1 else (cov3 mp false dws).1) |||
            colB mp (dws.length + 1 == s + 1) (da.2.1 ^^^ mp, da.2.2 ^^^ mp)) == mp) =
          coversD mp s (dw :: da :: ra) := by
        have hl : (dw :: da :: ra).length = dws.length + 1 := by simp [hp.length_eq]
        have hc : ∀ d, cov3 mp d dws = cov3 mp d (da :: ra) := fun d => cov3_perm mp d hp
        have hc1 := cov3_coversD mp s dw (da :: ra)
        rw [hl] at hc1
        cases hd : (dws.length + 1 == s + 1) <;> simp only [hd, Bool.false_eq_true, ↓reduceIte] at hc1 ⊢
        · rw [hc false, hc1]
        · rw [hc true, hc1]
      rcases hfx with ⟨hu0, hf0⟩ | ⟨⟨hsl2, hu1⟩, hf1⟩
      · left; exact ⟨hcov0 ▸ hu0, hf0⟩
      · right; exact ⟨hsl2, hcov1 ▸ hu1, hf1⟩
    · right
      refine ⟨db, hdb, hab, conj, hcj, ⟨⟨hw0, hwdm⟩, hnw⟩, ?_⟩
      set pz := if conj then (da.2.1 &&& db.2.1, da.2.2 &&& db.2.2) else (da.2.1 ||| db.2.1, da.2.2 ||| db.2.2)
      set w := if conj then andD dm da.1 db.1 else orD dm da.1 db.1
      set dw := (w, pz)
      have hdw : (if conj = true then (w, da.2.1 &&& db.2.1, da.2.2 &&& db.2.2)
                  else (w, da.2.1 ||| db.2.1, da.2.2 ||| db.2.2)) = dw := by cases conj <;> rfl
      simp only [hdw]
      set ra := dws.erase da
      set r := ra.erase db
      have hp : dws.Perm (da :: db :: r) := (List.perm_cons_erase hda).trans (List.Perm.cons _ (List.perm_cons_erase hdb))
      have hlen_r : (dw :: r).length = dws.length - 1 := by
        have := hp.length_eq; simp only [List.length_cons] at this ⊢; omega
      have hlen_a : (dw :: da :: r).length = dws.length := by
        have := hp.length_eq; simp only [List.length_cons] at this ⊢; omega
      have hlen_b : (dw :: db :: r).length = dws.length := by
        have := hp.length_eq; simp only [List.length_cons] at this ⊢; omega
      have hlen_ab : (dw :: da :: db :: r).length = dws.length + 1 := by
        have := hp.length_eq; simp only [List.length_cons] at this ⊢; omega
      have hc2 : ∀ d, cov3 mp d dws = cov3 mp d (da :: db :: r) := fun d => cov3_perm mp d hp
      have hcov0 := cov3_coversD mp s dw r
      rw [hlen_r] at hcov0
      have hcov0' : ((takeTwo (if dws.length - 1 == s + 1 then cov3 mp true dws else cov3 mp false dws)
          (colB mp (dws.length - 1 == s + 1) da.2) (colB mp (dws.length - 1 == s + 1) db.2) |||
          colB mp (dws.length - 1 == s + 1) pz) == mp) = coversD mp s (dw :: r) := by
        cases hd : (dws.length - 1 == s + 1) <;> simp only [hd, Bool.false_eq_true, ↓reduceIte] at hcov0 ⊢
        · rw [hc2 false, takeTwo_eq, hcov0]
        · rw [hc2 true, takeTwo_eq, hcov0]
      have hc_a : ∀ d, cov3 mp d dws = cov3 mp d (db :: da :: r) :=
        fun d => cov3_perm mp d (hp.trans (List.Perm.swap _ _ _))
      have hcov1a := cov3_coversD mp s dw (da :: r)
      rw [hlen_a] at hcov1a
      have hcov1a' : ((takeOne (if dws.length == s + 1 then cov3 mp true dws else cov3 mp false dws)
          (colB mp (dws.length == s + 1) db.2) ||| colB mp (dws.length == s + 1) pz) == mp) = coversD mp s (dw :: da :: r) := by
        cases hd : (dws.length == s + 1) <;> simp only [hd, Bool.false_eq_true, ↓reduceIte] at hcov1a ⊢
        · rw [hc_a false, takeOne_eq, hcov1a]
        · rw [hc_a true, takeOne_eq, hcov1a]
      have hcov1b := cov3_coversD mp s dw (db :: r)
      rw [hlen_b] at hcov1b
      have hcov1b' : ((takeOne (if dws.length == s + 1 then cov3 mp true dws else cov3 mp false dws)
          (colB mp (dws.length == s + 1) da.2) ||| colB mp (dws.length == s + 1) pz) == mp) = coversD mp s (dw :: db :: r) := by
        cases hd : (dws.length == s + 1) <;> simp only [hd, Bool.false_eq_true, ↓reduceIte] at hcov1b ⊢
        · rw [hc2 false, takeOne_eq, hcov1b]
        · rw [hc2 true, takeOne_eq, hcov1b]
      have hcov2 := cov3_coversD mp s dw (da :: db :: r)
      rw [hlen_ab] at hcov2
      have hcov2' : (((if dws.length + 1 == s + 1 then (cov3 mp true dws).1 else (cov3 mp false dws).1) |||
          colB mp (dws.length + 1 == s + 1) pz) == mp) = coversD mp s (dw :: da :: db :: r) := by
        cases hd : (dws.length + 1 == s + 1) <;> simp only [hd, Bool.false_eq_true, ↓reduceIte] at hcov2 ⊢
        · rw [hc2 false, hcov2]
        · rw [hc2 true, hcov2]
      rcases hfx with ((⟨hu0, hf0⟩ | ⟨⟨hsl1, hu1a⟩, hf1a⟩) | ⟨⟨hsl1, hu1b⟩, hf1b⟩) | ⟨⟨hsl2, hu2⟩, hf2⟩
      · left; left; exact ⟨hcov0' ▸ hu0, hf0⟩
      · left; right; exact ⟨hsl1, Or.inl ⟨hcov1a' ▸ hu1a, hf1a⟩⟩
      · left; right; exact ⟨hsl1, Or.inr ⟨hcov1b' ▸ hu1b, hf1b⟩⟩
      · right; exact ⟨hsl2, hcov2' ▸ hu2, hf2⟩
  · rintro ⟨da, hda, hrest⟩
    refine ⟨da, hda, ?_⟩
    rcases hrest with ⟨hsl, ⟨⟨hw0, hwdm⟩, hnw⟩, hfx⟩ | ⟨db, hdb, hab, conj, hcj, ⟨⟨hw0, hwdm⟩, hnw⟩, hfx⟩
    · left
      set dw := (negD dm da.1, da.2.1 ^^^ mp, da.2.2 ^^^ mp)
      set ra := dws.erase da
      have hp : dws.Perm (da :: ra) := List.perm_cons_erase hda
      have hcov0 : ((takeOne (if dws.length == s + 1 then cov3 mp true dws else cov3 mp false dws)
          (colB mp (dws.length == s + 1) da.2) ||| colB mp (dws.length == s + 1) (da.2.1 ^^^ mp, da.2.2 ^^^ mp)) == mp) =
          coversD mp s (dw :: ra) := by
        have hl : (dw :: ra).length = dws.length := by simp [hp.length_eq]
        have hc : ∀ d, cov3 mp d dws = cov3 mp d (da :: ra) := fun d => cov3_perm mp d hp
        have hc0 := cov3_coversD mp s dw ra; rw [hl] at hc0
        cases hd : (dws.length == s + 1) <;> simp only [hd, Bool.false_eq_true, ↓reduceIte] at hc0 ⊢
        · rw [hc false, takeOne_eq, hc0]
        · rw [hc true, takeOne_eq, hc0]
      have hcov1 : (((if dws.length + 1 == s + 1 then (cov3 mp true dws).1 else (cov3 mp false dws).1) |||
            colB mp (dws.length + 1 == s + 1) (da.2.1 ^^^ mp, da.2.2 ^^^ mp)) == mp) =
          coversD mp s (dw :: da :: ra) := by
        have hl : (dw :: da :: ra).length = dws.length + 1 := by simp [hp.length_eq]
        have hc : ∀ d, cov3 mp d dws = cov3 mp d (da :: ra) := fun d => cov3_perm mp d hp
        have hc1 := cov3_coversD mp s dw (da :: ra); rw [hl] at hc1
        cases hd : (dws.length + 1 == s + 1) <;> simp only [hd, Bool.false_eq_true, ↓reduceIte] at hc1 ⊢
        · rw [hc false, hc1]
        · rw [hc true, hc1]
      rcases hfx with ⟨hc0, hg0⟩ | ⟨hsl2, hc1, hg1⟩
      · have hu0 : ((takeOne _ _ ||| _) == mp) = true := hcov0.symm ▸ hc0
        exact ⟨hsl, Or.inl hu0, ⟨⟨hw0, hwdm⟩, hnw⟩, Or.inl ⟨hu0, hg0⟩⟩
      · have hu1 : ((_ ||| _) == mp) = true := hcov1.symm ▸ hc1
        exact ⟨hsl, Or.inr ⟨hsl2, hu1⟩, ⟨⟨hw0, hwdm⟩, hnw⟩, Or.inr ⟨⟨hsl2, hu1⟩, hg1⟩⟩
    · right
      refine ⟨db, hdb, hab, conj, hcj, ?_⟩
      set pz := if conj then (da.2.1 &&& db.2.1, da.2.2 &&& db.2.2) else (da.2.1 ||| db.2.1, da.2.2 ||| db.2.2)
      set w := if conj then andD dm da.1 db.1 else orD dm da.1 db.1
      set dw := (w, pz)
      have hdw : (if conj = true then (w, da.2.1 &&& db.2.1, da.2.2 &&& db.2.2)
                  else (w, da.2.1 ||| db.2.1, da.2.2 ||| db.2.2)) = dw := by cases conj <;> rfl
      simp only [hdw] at hfx
      set ra := dws.erase da
      set r := ra.erase db
      have hp : dws.Perm (da :: db :: r) := (List.perm_cons_erase hda).trans (List.Perm.cons _ (List.perm_cons_erase hdb))
      have hlen_r : (dw :: r).length = dws.length - 1 := by
        have := hp.length_eq; simp only [List.length_cons] at this ⊢; omega
      have hlen_a : (dw :: da :: r).length = dws.length := by
        have := hp.length_eq; simp only [List.length_cons] at this ⊢; omega
      have hlen_b : (dw :: db :: r).length = dws.length := by
        have := hp.length_eq; simp only [List.length_cons] at this ⊢; omega
      have hlen_ab : (dw :: da :: db :: r).length = dws.length + 1 := by
        have := hp.length_eq; simp only [List.length_cons] at this ⊢; omega
      have hc2 : ∀ d, cov3 mp d dws = cov3 mp d (da :: db :: r) := fun d => cov3_perm mp d hp
      have hcov0 := cov3_coversD mp s dw r; rw [hlen_r] at hcov0
      have hcov0' : ((takeTwo (if dws.length - 1 == s + 1 then cov3 mp true dws else cov3 mp false dws)
          (colB mp (dws.length - 1 == s + 1) da.2) (colB mp (dws.length - 1 == s + 1) db.2) |||
          colB mp (dws.length - 1 == s + 1) pz) == mp) = coversD mp s (dw :: r) := by
        cases hd : (dws.length - 1 == s + 1) <;> simp only [hd, Bool.false_eq_true, ↓reduceIte] at hcov0 ⊢
        · rw [hc2 false, takeTwo_eq, hcov0]
        · rw [hc2 true, takeTwo_eq, hcov0]
      have hc_a : ∀ d, cov3 mp d dws = cov3 mp d (db :: da :: r) :=
        fun d => cov3_perm mp d (hp.trans (List.Perm.swap _ _ _))
      have hcov1a := cov3_coversD mp s dw (da :: r); rw [hlen_a] at hcov1a
      have hcov1a' : ((takeOne (if dws.length == s + 1 then cov3 mp true dws else cov3 mp false dws)
          (colB mp (dws.length == s + 1) db.2) ||| colB mp (dws.length == s + 1) pz) == mp) = coversD mp s (dw :: da :: r) := by
        cases hd : (dws.length == s + 1) <;> simp only [hd, Bool.false_eq_true, ↓reduceIte] at hcov1a ⊢
        · rw [hc_a false, takeOne_eq, hcov1a]
        · rw [hc_a true, takeOne_eq, hcov1a]
      have hcov1b := cov3_coversD mp s dw (db :: r); rw [hlen_b] at hcov1b
      have hcov1b' : ((takeOne (if dws.length == s + 1 then cov3 mp true dws else cov3 mp false dws)
          (colB mp (dws.length == s + 1) da.2) ||| colB mp (dws.length == s + 1) pz) == mp) = coversD mp s (dw :: db :: r) := by
        cases hd : (dws.length == s + 1) <;> simp only [hd, Bool.false_eq_true, ↓reduceIte] at hcov1b ⊢
        · rw [hc2 false, takeOne_eq, hcov1b]
        · rw [hc2 true, takeOne_eq, hcov1b]
      have hcov2 := cov3_coversD mp s dw (da :: db :: r); rw [hlen_ab] at hcov2
      have hcov2' : (((if dws.length + 1 == s + 1 then (cov3 mp true dws).1 else (cov3 mp false dws).1) |||
          colB mp (dws.length + 1 == s + 1) pz) == mp) = coversD mp s (dw :: da :: db :: r) := by
        cases hd : (dws.length + 1 == s + 1) <;> simp only [hd, Bool.false_eq_true, ↓reduceIte] at hcov2 ⊢
        · rw [hc2 false, hcov2]
        · rw [hc2 true, hcov2]
      rcases hfx with (⟨hc0, hg0⟩ | ⟨hsl1, ⟨hc1a, hg1a⟩ | ⟨hc1b, hg1b⟩⟩) | ⟨hsl2, hc2', hg2⟩
      · have u0 : ((takeTwo _ _ _ ||| _) == mp) = true := hcov0'.symm ▸ hc0
        exact ⟨Or.inl (Or.inl (Or.inl u0)), ⟨⟨hw0, hwdm⟩, hnw⟩, Or.inl (Or.inl (Or.inl ⟨u0, hg0⟩))⟩
      · have u1a : ((takeOne _ _ ||| _) == mp) = true := hcov1a'.symm ▸ hc1a
        exact ⟨Or.inl (Or.inl (Or.inr ⟨hsl1, u1a⟩)), ⟨⟨hw0, hwdm⟩, hnw⟩, Or.inl (Or.inl (Or.inr ⟨⟨hsl1, u1a⟩, hg1a⟩))⟩
      · have u1b : ((takeOne _ _ ||| _) == mp) = true := hcov1b'.symm ▸ hc1b
        exact ⟨Or.inl (Or.inr ⟨hsl1, u1b⟩), ⟨⟨hw0, hwdm⟩, hnw⟩, Or.inl (Or.inr ⟨⟨hsl1, u1b⟩, hg1b⟩)⟩
      · have u2 : ((_ ||| _) == mp) = true := hcov2'.symm ▸ hc2'
        exact ⟨Or.inr ⟨hsl2, u2⟩, ⟨⟨hw0, hwdm⟩, hnw⟩, Or.inr ⟨⟨hsl2, u2⟩, hg2⟩⟩

def bar (dm Y : Nat) (pairs : List (Nat × Nat)) (r1s r2s : List Nat) (mp : Nat)
    (SD : Nat → Nat → List (Nat × Nat × Nat)) (S : Nat → Nat → List Nat)
    (N : Nat → Nat) (htAt idxH : Nat → Nat → Nat)
    (ori : List Nat → List Nat) (seed : Nat) (pool : List Nat) (cutHitH : Nat → Nat → List Nat → Bool) : Nat → Nat → Bool
  | 0, i => !(S 0 i == [Y])
  | s + 1, i =>
    let dws := SD (s + 1) i
    !(nextD_cov dm mp s (s + 2 - dws.length) dws fun dzs =>
        let zs := dzs.map Prod.fst
        !(scr dm Y s pool zs) &&
        (let cz := ori zs
         let h := hk seed cz
         !(cutHitH s h cz) && !(foundH S N htAt idxH s h cz)))

theorem bar_all {dm T : Nat} {pairs r1s r2s mp SD S N htAt idxH ori seed pool cutHitH cap}
    (hd : dm &&& mask256 = dm)
    (hr1_eq : r1s = pairs.map Prod.fst) (hr2_eq : r2s = pairs.map Prod.snd) (hmp_eq : mp = maskP pairs.length)
    (hSD : ∀ s j, SD s j = (S s j).map (fun w => (w, projBit r1s w, projBit r2s w)))
    (hpairs : pairs.all (fun p => dm.testBit p.1 && dm.testBit p.2 && !(T &&& dm).testBit p.1 && (T &&& dm).testBit p.2) = true)
    (hr : ∀ {u ys}, RunD dm (T &&& dm) u ys → RunD dm (T &&& dm) u (ori ys))
    (hcut : ∀ {u ys}, cutHitH u (hk seed ys) ys = true → ¬ RunD dm (T &&& dm) u ys)
    (hc : ∀ s ≤ cap, ∀ i < N s, bar dm (T &&& dm) pairs r1s r2s mp SD S N htAt idxH ori seed pool cutHitH s i = true) :
    ∀ s ≤ cap, ∀ i < N s, ¬ RunD dm (T &&& dm) s (S s i) := by
  subst hr1_eq hr2_eq hmp_eq
  have hr1 : ∀ r ∈ pairs.map Prod.fst, dm.testBit r = true := by
    intro r hr'; obtain ⟨p, hp, rfl⟩ := List.mem_map.1 hr'
    have h := List.all_eq_true.1 hpairs p hp; simp only [Bool.and_eq_true] at h; exact h.1.1.1
  have hr2 : ∀ r ∈ pairs.map Prod.snd, dm.testBit r = true := by
    intro r hr'; obtain ⟨p, hp, rfl⟩ := List.mem_map.1 hr'
    have h := List.all_eq_true.1 hpairs p hp; simp only [Bool.and_eq_true] at h; exact h.1.1.2
  intro s
  induction s using Nat.strong_induction_on with
  | ind s ih =>
    intro hs i hi hh
    have hb := hc s hs i hi
    cases s with
    | zero => simp [bar, zero_done hh rfl] at hb
    | succ s =>
      by_contra! hn
      let F (zs : List Nat) :=
        coversP pairs s zs && !(scr dm (T &&& dm) s pool zs) &&
        (let cz := ori zs
         let h := hk seed cz
         !(cutHitH s h cz) && !(foundH S N htAt idxH s h cz))
      have hF (zs) (hz : RunD dm (T &&& dm) s zs) : F zs = true := by
        have hcz := hr hz
        have hcutf : cutHitH s (hk seed (ori zs)) (ori zs) = false := by
          cases h : cutHitH s (hk seed (ori zs)) (ori zs) with
          | false => rfl
          | true => exact absurd hcz (hcut h)
        simp only [F, coversP_ok hd pairs hpairs hz, scr_no pool hz, hcutf, Bool.not_false, Bool.true_and, foundH]
        simp only [Bool.not_eq_true', Bool.and_eq_false_imp, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq]
        rintro ⟨hj, _⟩
        by_contra! hp
        have p := List.isPerm_iff.1 (Bool.eq_true_of_not_eq_false hp)
        exact ih s (by omega) (by omega) _ hj (Run.perm p hcz)
      have hN := nextD_complete hh s rfl _ (List.Perm.refl _) F hF
      dsimp only [bar] at hb
      rw [hSD, List.length_map, nextD_cov_eq, nextD_decor_eq hd pairs hr1 hr2] at hb
      have hFeq : (fun zs => coversD (maskP pairs.length) s (zs.map (fun w => (w, projBit (pairs.map Prod.fst) w, projBit (pairs.map Prod.snd) w))) &&
          (let zs' := (zs.map (fun w => (w, projBit (pairs.map Prod.fst) w, projBit (pairs.map Prod.snd) w))).map Prod.fst
           !(scr dm (T &&& dm) s pool zs') &&
           (let cz := ori zs'
            let h := hk seed cz
            !(cutHitH s h cz) && !(foundH S N htAt idxH s h cz)))) = F := by
        funext zs
        have hfst : (zs.map (fun w => (w, projBit (pairs.map Prod.fst) w, projBit (pairs.map Prod.snd) w))).map Prod.fst = zs := by
          simp [List.map_map, Function.comp_def]
        rw [coversD_eq, hfst]
        simp only [F, Bool.and_assoc]
      rw [hFeq, hN] at hb
      contradiction

def pickMin (seed : Nat) (orig : List Nat) : List (List (Nat × Nat)) → List Nat → Nat → List Nat
  | [], best, _ => best
  | ms :: rest, best, bestH =>
    let img := orig.map (applyMoves ms)
    let h := hk seed img
    if h < bestH then pickMin seed orig rest img h else pickMin seed orig rest best bestH

theorem pickMin_runD {dm Y u} (seed : Nat) (orig : List Nat) (h0 : RunD dm Y u orig) :
    ∀ (syms : List (List (Nat × Nat))) (best : List Nat) (bestH : Nat),
      syms.all (fun ms => ms.all moveOK256 && (applyMoves ms dm == dm) && (applyMoves ms Y == Y)) = true →
      RunD dm Y u best →
      RunD dm Y u (pickMin seed orig syms best bestH)
  | [], _, _, _, hb => hb
  | ms :: rest, best, bestH, hok, hb => by
    simp only [List.all_cons, Bool.and_eq_true, beq_iff_eq] at hok
    unfold pickMin; dsimp only; split
    · exact pickMin_runD seed orig h0 rest _ _ hok.2 (applyMoves_runD ms hok.1.1.1 hok.1.1.2 hok.1.2 h0)
    · exact pickMin_runD seed orig h0 rest best bestH hok.2 hb

def gvN (w : List Nat) (g : Gate) : Nat :=
  match g.op with
  | .and => g.inputs.foldr (fun i acc => andD mask256 (w.getD i 0) acc) mask256
  | .or  => g.inputs.foldr (fun i acc => orD mask256 (w.getD i 0) acc) 0
  | .not => match g.inputs with | [] => mask256 | i :: _ => negD mask256 (w.getD i 0)
  | _ => 0

def execN (gs : List Gate) (w : List Nat) : List Nat :=
  gs.foldl (fun l g => l ++ [gvN l g]) w

theorem gvN_bit (w : List Nat) (g : Gate) (r : Nat) (hr : r < 256)
    (hop : g.op ∈ ({GateOp.and, GateOp.or, GateOp.not} : Set GateOp)) :
    (gvN w g).testBit r = g.op.eval (g.inputs.map fun i => (w.map (·.testBit r)).getD i false) := by
  have hm : mask256.testBit r = true := by simp [mask256_bit, hr]
  have hgd : ∀ i, (w.map (·.testBit r)).getD i false = (w.getD i 0).testBit r := by
    intro i; simp only [List.getD_eq_getElem?_getD, List.getElem?_map]
    cases w[i]? with | none => simp | some v => rfl
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hop
  rcases hop with h | h | h
  · simp only [gvN, GateOp.eval, h]
    induction g.inputs with
    | nil => simp [hm]
    | cons i l ih =>
      rw [List.foldr_cons, List.map_cons, List.all_cons, id_eq, andD, Nat.testBit_and, Nat.testBit_and, hm, Bool.and_true, hgd, ih]
  · simp only [gvN, GateOp.eval, h]
    induction g.inputs with
    | nil => simp
    | cons i l ih =>
      rw [List.foldr_cons, List.map_cons, List.any_cons, id_eq, orD, Nat.testBit_and, Nat.testBit_or, hm, Bool.and_true, hgd, ih]
  · simp only [gvN, GateOp.eval, h]
    cases g.inputs with
    | nil => simp [hm]
    | cons i l => simp only [List.map_cons, List.headD_cons, negD, Nat.testBit_and, Nat.testBit_xor, hm, Bool.and_true, Bool.xor_true, hgd]

theorem execN_bit (gs : List Gate) (w : List Nat) (r : Nat) (hr : r < 256)
    (hfan : ∀ g ∈ gs, g.op ∈ ({GateOp.and, GateOp.or, GateOp.not} : Set GateOp)) :
    (execN gs w).map (·.testBit r) =
      gs.foldl (fun l g => l ++ [g.op.eval (g.inputs.map fun i => l.getD i false)]) (w.map (·.testBit r)) := by
  induction gs generalizing w with
  | nil => rfl
  | cons g gs ih =>
    simp only [execN, List.foldl_cons] at ih ⊢
    rw [ih _ (fun g' hg' => hfan g' (List.mem_cons_of_mem _ hg'))]
    simp [gvN_bit w g r hr (hfan g List.mem_cons_self)]

theorem execN_reach (gs : List Gate) (roots : List Nat)
    (hfan : ∀ g ∈ gs, g.op ∈ ({GateOp.and, GateOp.or, GateOp.not} : Set GateOp) ∧ g.inputs.length ≤ 2) :
    ∀ (p : Nat) (w bank : List Nat), NatReach mask256 roots p bank →
      (∀ v ∈ w, Avail mask256 bank v) →
      ∃ p' bank', p' ≤ p + gs.length ∧ NatReach mask256 roots p' bank' ∧
        ∀ v ∈ execN gs w, Avail mask256 bank' v := by
  induction gs with
  | nil => intro p w bank hr hsup; exact ⟨p, bank, by omega, hr, hsup⟩
  | cons g gs ih =>
    intro p w bank hr hsup
    have hav_gd : ∀ i, Avail mask256 bank (w.getD i 0) := by
      intro i; by_cases hi : i < w.length
      · exact hsup _ (getD_mem hi)
      · rw [List.getD_eq_default _ _ (by omega)]; exact Or.inl (Or.inl (by simp))
    have hstep : ∃ p1 bank1, p1 ≤ p + 1 ∧ NatReach mask256 roots p1 bank1 ∧
        (∀ v ∈ w ++ [gvN w g], Avail mask256 bank1 v) := by
      have hg := hfan g List.mem_cons_self
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hg
      obtain ⟨hop, hlen⟩ := hg
      have hand_m : ∀ a, andD mask256 a mask256 &&& mask256 = a &&& mask256 := fun a => by
        simp [andD, Nat.and_assoc, Nat.and_self]
      have hor_0 : ∀ a, orD mask256 a 0 &&& mask256 = a &&& mask256 := fun a => by
        simp [orD, Nat.and_assoc, Nat.and_self]
      have lift_w : ∀ z, (∀ v ∈ w, Avail mask256 (z :: bank) v) := fun z v hv => avail_cons z v (hsup v hv)
      rcases hop with h | h | h
      · rcases hgi : g.inputs with _ | ⟨i, _ | ⟨j, _ | ⟨k, l⟩⟩⟩
        · exact ⟨p, bank, by omega, hr, fun v hv => by
            rcases List.mem_append.1 hv with hv | hv; · exact hsup v hv
            · rw [List.mem_singleton.1 hv]; exact Or.inl (Or.inr (by simp [gvN, h, hgi]))⟩
        · exact ⟨p, bank, by omega, hr, fun v hv => by
            rcases List.mem_append.1 hv with hv | hv; · exact hsup v hv
            · rw [List.mem_singleton.1 hv]; simp only [gvN, h, hgi, List.foldr_cons, List.foldr_nil]
              exact avail_of_eq (hand_m _).symm (hav_gd i)⟩
        · refine ⟨p + 1, binD mask256 false (w.getD i 0) (w.getD j 0) :: bank, le_rfl,
            Or.inr ⟨bank, _, _, false, rfl, hr, hav_gd i, hav_gd j⟩, fun v hv => ?_⟩
          rcases List.mem_append.1 hv with hv | hv; · exact lift_w _ v hv
          · rw [List.mem_singleton.1 hv]; simp only [gvN, h, hgi, List.foldr_cons, List.foldr_nil]
            exact Or.inr ⟨_, List.mem_cons_self, by simp [binD, andD, Nat.and_assoc, Nat.and_self]⟩
        · rw [hgi] at hlen; simp at hlen
      · rcases hgi : g.inputs with _ | ⟨i, _ | ⟨j, _ | ⟨k, l⟩⟩⟩
        · exact ⟨p, bank, by omega, hr, fun v hv => by
            rcases List.mem_append.1 hv with hv | hv; · exact hsup v hv
            · rw [List.mem_singleton.1 hv]; exact Or.inl (Or.inl (by simp [gvN, h, hgi]))⟩
        · exact ⟨p, bank, by omega, hr, fun v hv => by
            rcases List.mem_append.1 hv with hv | hv; · exact hsup v hv
            · rw [List.mem_singleton.1 hv]; simp only [gvN, h, hgi, List.foldr_cons, List.foldr_nil]
              exact avail_of_eq (hor_0 _).symm (hav_gd i)⟩
        · refine ⟨p + 1, binD mask256 true (w.getD i 0) (w.getD j 0) :: bank, le_rfl,
            Or.inr ⟨bank, _, _, true, rfl, hr, hav_gd i, hav_gd j⟩, fun v hv => ?_⟩
          rcases List.mem_append.1 hv with hv | hv; · exact lift_w _ v hv
          · rw [List.mem_singleton.1 hv]; simp only [gvN, h, hgi, List.foldr_cons, List.foldr_nil]
            exact Or.inr ⟨_, List.mem_cons_self, by apply Nat.eq_of_testBit_eq; intro r; simp [binD, orD]; cases mask256.testBit r <;> simp⟩
        · rw [hgi] at hlen; simp at hlen
      · rcases hgi : g.inputs with _ | ⟨i, l⟩
        · exact ⟨p, bank, by omega, hr, fun v hv => by
            rcases List.mem_append.1 hv with hv | hv; · exact hsup v hv
            · rw [List.mem_singleton.1 hv]; exact Or.inl (Or.inr (by simp [gvN, h, hgi]))⟩
        · refine ⟨p + 1, negD mask256 (w.getD i 0) :: bank, le_rfl,
            Or.inl ⟨bank, _, rfl, hr, hav_gd i⟩, fun v hv => ?_⟩
          rcases List.mem_append.1 hv with hv | hv; · exact lift_w _ v hv
          · rw [List.mem_singleton.1 hv]; simp only [gvN, h, hgi]; exact Or.inr ⟨_, List.mem_cons_self, rfl⟩
    obtain ⟨p1, bank1, hp1, hr1, hsup1⟩ := hstep
    obtain ⟨p2, bank2, hp2, hr2, hsup2⟩ := ih (fun g' hg' => hfan g' (List.mem_cons_of_mem _ hg')) p1 _ bank1 hr1 hsup1
    exact ⟨p2, bank2, by simp; omega, hr2, hsup2⟩

def xs256 : List Nat :=
  [0xaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa,
   0xcccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccc,
   0xf0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0,
   0xff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00,
   0xffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000,
   0xffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000,
   0xffffffffffffffff0000000000000000ffffffffffffffff0000000000000000,
   0xffffffffffffffffffffffffffffffff00000000000000000000000000000000]

def pt8 (r : Nat) : Fin 8 → Bool := fun i => r.testBit i.val

theorem xs256_bits : ∀ r : Fin 256, xs256.map (·.testBit r.val) = List.ofFn (pt8 r.val) := by
  decide +kernel

theorem lower_to_circuit (f : (Fin 8 → Bool) → Bool) (T lb : Nat)
    (hT : ∀ r : Fin 256, T.testBit r.val = f (pt8 r.val))
    (hlow : Lower mask256 xs256 T lb) :
    ∀ t : ℕ, HasCircuitSize 8 f t → lb ≤ t := by
  rintro t ⟨C, hfan, hsz, hev⟩
  have hsup0 : ∀ v ∈ xs256, Avail mask256 xs256 v := fun v hv => Or.inr ⟨v, hv, rfl⟩
  obtain ⟨p, bank, hp, hr, hsup⟩ := execN_reach C.gates xs256 hfan 0 xs256 xs256 rfl hsup0
  have hout : (execN C.gates xs256).getD C.output 0 &&& mask256 = T &&& mask256 := by
    apply Nat.eq_of_testBit_eq; intro r
    rw [Nat.testBit_and, Nat.testBit_and, mask256_bit]
    by_cases hlt : r < 256
    · simp only [hlt, decide_true, Bool.and_true]
      have h1 := execN_bit C.gates xs256 r hlt (fun g hg => (hfan g hg).1)
      have h2 := congrArg (fun l => l.getD C.output false) h1
      rw [xs256_bits ⟨r, hlt⟩] at h2
      have hgd : ((execN C.gates xs256).map (·.testBit r)).getD C.output false =
          ((execN C.gates xs256).getD C.output 0).testBit r := by
        simp only [List.getD_eq_getElem?_getD, List.getElem?_map]
        cases (execN C.gates xs256)[C.output]? with | none => simp | some v => rfl
      rw [hgd] at h2
      have h3 : (C.wires (List.ofFn (pt8 r))).getD C.output false = f (pt8 r) := hev (pt8 r)
      exact h2.trans (h3.trans (hT ⟨r, hlt⟩).symm)
    · simp [hlt]
  have hav_out : Avail mask256 bank ((execN C.gates xs256).getD C.output 0) := by
    by_cases hi : C.output < (execN C.gates xs256).length
    · exact hsup _ (getD_mem hi)
    · rw [List.getD_eq_default _ _ (by omega)]; exact Or.inl (Or.inl (by simp))
  have hL := hlow p bank hr (avail_of_eq hout hav_out)
  show lb ≤ t
  have : C.gates.length ≤ t := hsz
  omega
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl

theorem lower_of_noRunFull {d T L cap : Nat} {roots : List Nat}
    (pairs : List (Nat × Nat))
    (hd : d &&& mask256 = d)
    (hnc : isConstB d T = false)
    (hnd : (roots.map (· &&& d)).Nodup)
    (hpairs : pairs.all (fun p => d.testBit p.1 && d.testBit p.2 && !(T &&& d).testBit p.1 && (T &&& d).testBit p.2) = true)
    (hprop : ∀ zs ∈ (roots.map (· &&& d)).sublists, zs ≠ roots.map (· &&& d) → unorientedCov pairs zs = false)
    (hfull : ∀ s ≤ cap, RunD d (T &&& d) s (roots.map (· &&& d)) → False)
    (hL : L ≤ cap + 1) :
    Lower d roots T L := by
  intro p bank hr ha; by_contra! hsmall
  have hnc' : ¬ IsConst d T := fun h => by rw [(isConstB_iff _ _).2 h] at hnc; contradiction
  obtain ⟨s, ws, hs_le, hndw, hws_sub, hrun⟩ := reach_to_run hd hnc' hr ha
  have hperm_sub : ∃ zs, zs.Sublist (roots.map (· &&& d)) ∧ ws.Perm zs := by
    refine ⟨(roots.map (· &&& d)).filter (fun x => decide (x ∈ ws)), List.filter_sublist, ?_⟩
    refine (List.perm_ext_iff_of_nodup hndw (List.Nodup.filter _ hnd)).2 ?_
    intro x; simp only [List.mem_filter, decide_eq_true_eq]
    exact ⟨fun hx => ⟨hws_sub x hx, hx⟩, fun h => h.2⟩
  obtain ⟨zs, hsub, hpz⟩ := hperm_sub
  have hrun' := Run.perm hpz hrun
  by_cases heq : zs = roots.map (· &&& d)
  · subst heq; exact hfull s (by omega) hrun'
  · have hcov := unorientedCov_ok hd pairs hpairs hrun'
    have hbad := hprop zs (List.mem_sublists.2 hsub) heq
    rw [hcov] at hbad; contradiction

theorem noRunFull_of_bar {d T cap seed mp : Nat} {roots r1s r2s pool : List Nat}
    (m : Nat) (pairs : List (Nat × Nat))
    {SD : Nat → Nat → List (Nat × Nat × Nat)} {SS : Nat → Nat → List Nat}
    {NN : Nat → Nat} {htAt idxH : Nat → Nat → Nat} {cutHitH : Nat → Nat → List Nat → Bool}
    (hd : d &&& mask256 = d)
    (hr1 : r1s = pairs.map Prod.fst) (hr2 : r2s = pairs.map Prod.snd) (hmp : mp = maskP pairs.length)
    (hSD : ∀ s j, SD s j = (SS s j).map (fun w => (w, projBit r1s w, projBit r2s w)))
    (hpairs : pairs.all (fun p => d.testBit p.1 && d.testBit p.2 && !(T &&& d).testBit p.1 && (T &&& d).testBit p.2) = true)
    (hcut : ∀ {u ys}, cutHitH u (hk seed ys) ys = true → ¬ RunD d (T &&& d) u ys)
    (hchk : ∀ s ≤ cap, ∀ i < NN s, bar d (T &&& d) pairs r1s r2s mp SD SS NN htAt idxH id seed pool cutHitH s i = true)
    (hlen : (roots.map (· &&& d)).length = m)
    (hroot : span (fun s => scr d (T &&& d) s pool (roots.map (· &&& d)) || cutHitH s (hk seed (roots.map (· &&& d))) (roots.map (· &&& d)) || found SS NN (fun s zs => idxH s (hk seed zs)) s (roots.map (· &&& d))) (cap - (m - 1) + 1) (m - 1) = true) :
    ∀ s ≤ cap, RunD d (T &&& d) s (roots.map (· &&& d)) → False := by
  intro s hs h
  have hmin : m - 1 ≤ s := by have hl := run_len h; rw [hlen] at hl; omega
  have hr := span_ok hroot s hmin (by omega)
  rw [scr_no pool h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hch | hf
  · exact hcut hch h
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all hd hr1 hr2 hmp hSD hpairs (fun h => h) hcut hchk s hs _ hf.1 (Run.perm hf.2 h)

theorem cutOK {d T dSub TSub L u : Nat} {rootsSub ys : List Nat} {hint : Nat}
    (hL : Lower dSub rootsSub TSub L)
    (hc : checkCutEntry dSub rootsSub L u ys hint = true)
    (h1 : dSub &&& mask256 = dSub := by decide +kernel)
    (h2 : dSub &&& d = dSub := by decide +kernel)
    (h3 : T &&& dSub = TSub &&& dSub := by decide +kernel)
    (h4 : isConstB dSub TSub = false := by decide +kernel) :
    ¬ RunD d (T &&& d) u ys :=
  checkCutEntry_sound h1 h2 h3 h4 hL _ hc

def dom_61 : Nat := 0xa0a0a0a
def goal_61 : Nat := 0xa080800
def roots_61 : List Nat := [xs256.getD 1 0, xs256.getD 3 0, xs256.getD 4 0]
namespace S_61
def pairsG : List (Nat × Nat) := [(3,11),(3,19),(9,11),(9,25),(17,19),(17,25)]
def r1sG : List Nat := [3,3,9,9,17,17]
def r2sG : List Nat := [11,19,11,25,19,25]
def mpG : Nat := 0x3f
def pool6G : List Nat := [9908776407819]
def xsM : List Nat := roots_61.map (· &&& dom_61)
def goalM : Nat := goal_61 &&& dom_61
def NN : Nat → Nat
| 3 => 1
| _ => 0
def SS : Nat → Nat → List Nat
| 3, 0 => [0x8080808,0xa000a00,0xa0a0000]
| _, _ => []
def SD (s j : Nat) : List (Nat × Nat × Nat) := (SS s j).map (fun w => (w, projBit r1sG w, projBit r2sG w))
theorem SD_eq (s j : Nat) : SD s j = (SS s j).map (fun w => (w, projBit r1sG w, projBit r2sG w)) := rfl
def htAt (_ _ : Nat) : Nat := 0xb18eb449
def idxH (_ _ : Nat) : Nat := 0
def idx (_ : Nat) (_ : List Nat) : Nat := 0
def cutHitH (_ _ : Nat) (_ : List Nat) : Bool := false
theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_61 goalM u ys := by simp [cutHitH] at h
def Z (s : Nat) := bar dom_61 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH id 0 pool6G cutHitH s
private abbrev Zok (s lo hi : Nat) := ∀ i, lo ≤ i → i < hi → Z s i = true
set_option maxHeartbeats 0 in
private theorem z3 : Zok 3 0 1 := span_ok (by decide +kernel : span (Z 3) 1 0 = true)
theorem checked (s : Nat) (hs : s ≤ 3) : ∀ i < NN s, Z s i = true := by
  interval_cases s
  · exact fun _ h => by simp [NN] at h
  · exact fun _ h => by simp [NN] at h
  · exact fun _ h => by simp [NN] at h
  · exact fun i h => z3 i (Nat.zero_le i) h
def RootG (s : Nat) : Bool :=
  scr dom_61 goalM s pool6G xsM || cutHitH s (hk 0 xsM) xsM || found SS NN idx s xsM
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 2 2 = true := by decide +kernel
theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel
theorem noRunFull : ∀ s ≤ 3, RunD dom_61 goalM s xsM → False :=
  noRunFull_of_bar 3 pairsG (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) cutHitH_sound checked (by decide +kernel) rootChecked
theorem noCircuit : Lower dom_61 roots_61 goal_61 4 :=
  lower_of_noRunFull pairsG (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) proper_failG noRunFull (by omega)
end S_61
theorem low_61 : Lower dom_61 roots_61 goal_61 4 := S_61.noCircuit
def dom_62 : Nat := 0xc0c0c0c
def goal_62 : Nat := 0xc080800
def roots_62 : List Nat := [xs256.getD 0 0, xs256.getD 3 0, xs256.getD 4 0]
namespace S_62
def pairsG : List (Nat × Nat) := [(3,11),(3,19),(10,11),(10,26),(18,19),(18,26)]
def r1sG : List Nat := [3,3,10,10,18,18]
def r2sG : List Nat := [11,19,11,26,19,26]
def mpG : Nat := 0x3f
def pool6G : List Nat := [11008304878347]
def xsM : List Nat := roots_62.map (· &&& dom_62)
def goalM : Nat := goal_62 &&& dom_62
def NN : Nat → Nat
| 3 => 1
| _ => 0
def SS : Nat → Nat → List Nat
| 3, 0 => [0x8080808,0xc000c00,0xc0c0000]
| _, _ => []
def SD (s j : Nat) : List (Nat × Nat × Nat) := (SS s j).map (fun w => (w, projBit r1sG w, projBit r2sG w))
theorem SD_eq (s j : Nat) : SD s j = (SS s j).map (fun w => (w, projBit r1sG w, projBit r2sG w)) := rfl
def htAt (_ _ : Nat) : Nat := 0x5a4cf9db
def idxH (_ _ : Nat) : Nat := 0
def idx (_ : Nat) (_ : List Nat) : Nat := 0
def cutHitH (_ _ : Nat) (_ : List Nat) : Bool := false
theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_62 goalM u ys := by simp [cutHitH] at h
def Z (s : Nat) := bar dom_62 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH id 0 pool6G cutHitH s
private abbrev Zok (s lo hi : Nat) := ∀ i, lo ≤ i → i < hi → Z s i = true
set_option maxHeartbeats 0 in
private theorem z3 : Zok 3 0 1 := span_ok (by decide +kernel : span (Z 3) 1 0 = true)
theorem checked (s : Nat) (hs : s ≤ 3) : ∀ i < NN s, Z s i = true := by
  interval_cases s
  · exact fun _ h => by simp [NN] at h
  · exact fun _ h => by simp [NN] at h
  · exact fun _ h => by simp [NN] at h
  · exact fun i h => z3 i (Nat.zero_le i) h
def RootG (s : Nat) : Bool :=
  scr dom_62 goalM s pool6G xsM || cutHitH s (hk 0 xsM) xsM || found SS NN idx s xsM
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 2 2 = true := by decide +kernel
theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel
theorem noRunFull : ∀ s ≤ 3, RunD dom_62 goalM s xsM → False :=
  noRunFull_of_bar 3 pairsG (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) cutHitH_sound checked (by decide +kernel) rootChecked
theorem noCircuit : Lower dom_62 roots_62 goal_62 4 :=
  lower_of_noRunFull pairsG (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) proper_failG noRunFull (by omega)
end S_62
theorem low_62 : Lower dom_62 roots_62 goal_62 4 := S_62.noCircuit
def dom_63 : Nat := 0xf000f00
def goal_63 : Nat := 0xe000800
def roots_63 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 4 0]
namespace S_63
def pairsG : List (Nat × Nat) := [(9,11),(9,25),(10,11),(10,26),(24,25),(24,26)]
def r1sG : List Nat := [9,9,10,10,24,24]
def r2sG : List Nat := [11,25,11,26,25,26]
def mpG : Nat := 0x3f
def pool6G : List Nat := [11034175346955]
def xsM : List Nat := roots_63.map (· &&& dom_63)
def goalM : Nat := goal_63 &&& dom_63
def NN : Nat → Nat
| 3 => 1
| _ => 0
def SS : Nat → Nat → List Nat
| 3, 0 => [0xa000a00,0xc000c00,0xf000000]
| _, _ => []
def SD (s j : Nat) : List (Nat × Nat × Nat) := (SS s j).map (fun w => (w, projBit r1sG w, projBit r2sG w))
theorem SD_eq (s j : Nat) : SD s j = (SS s j).map (fun w => (w, projBit r1sG w, projBit r2sG w)) := rfl
def htAt (_ _ : Nat) : Nat := 0xd96d8bcf
def idxH (_ _ : Nat) : Nat := 0
def idx (_ : Nat) (_ : List Nat) : Nat := 0
def cutHitH (_ _ : Nat) (_ : List Nat) : Bool := false
theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_63 goalM u ys := by simp [cutHitH] at h
def Z (s : Nat) := bar dom_63 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH id 0 pool6G cutHitH s
private abbrev Zok (s lo hi : Nat) := ∀ i, lo ≤ i → i < hi → Z s i = true
set_option maxHeartbeats 0 in
private theorem z3 : Zok 3 0 1 := span_ok (by decide +kernel : span (Z 3) 1 0 = true)
theorem checked (s : Nat) (hs : s ≤ 3) : ∀ i < NN s, Z s i = true := by
  interval_cases s
  · exact fun _ h => by simp [NN] at h
  · exact fun _ h => by simp [NN] at h
  · exact fun _ h => by simp [NN] at h
  · exact fun i h => z3 i (Nat.zero_le i) h
def RootG (s : Nat) : Bool :=
  scr dom_63 goalM s pool6G xsM || cutHitH s (hk 0 xsM) xsM || found SS NN idx s xsM
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 2 2 = true := by decide +kernel
theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel
theorem noRunFull : ∀ s ≤ 3, RunD dom_63 goalM s xsM → False :=
  noRunFull_of_bar 3 pairsG (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) cutHitH_sound checked (by decide +kernel) rootChecked
theorem noCircuit : Lower dom_63 roots_63 goal_63 4 :=
  lower_of_noRunFull pairsG (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) proper_failG noRunFull (by omega)
end S_63
theorem low_63 : Lower dom_63 roots_63 goal_63 4 := S_63.noCircuit
def dom_64 : Nat := 0xf0f0000
def goal_64 : Nat := 0xe080000
def roots_64 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 3 0]
namespace S_64
def pairsG : List (Nat × Nat) := [(17,19),(17,25),(18,19),(18,26),(24,25),(24,26)]
def r1sG : List Nat := [17,17,18,18,24,24]
def r2sG : List Nat := [19,25,19,26,25,26]
def mpG : Nat := 0x3f
def pool6G : List Nat := [19864628107539]
def xsM : List Nat := roots_64.map (· &&& dom_64)
def goalM : Nat := goal_64 &&& dom_64
def NN : Nat → Nat
| 3 => 1
| _ => 0
def SS : Nat → Nat → List Nat
| 3, 0 => [0xa0a0000,0xc0c0000,0xf000000]
| _, _ => []
def SD (s j : Nat) : List (Nat × Nat × Nat) := (SS s j).map (fun w => (w, projBit r1sG w, projBit r2sG w))
theorem SD_eq (s j : Nat) : SD s j = (SS s j).map (fun w => (w, projBit r1sG w, projBit r2sG w)) := rfl
def htAt (_ _ : Nat) : Nat := 0xe01ba45f
def idxH (_ _ : Nat) : Nat := 0
def idx (_ : Nat) (_ : List Nat) : Nat := 0
def cutHitH (_ _ : Nat) (_ : List Nat) : Bool := false
theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_64 goalM u ys := by simp [cutHitH] at h
def Z (s : Nat) := bar dom_64 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH id 0 pool6G cutHitH s
private abbrev Zok (s lo hi : Nat) := ∀ i, lo ≤ i → i < hi → Z s i = true
set_option maxHeartbeats 0 in
private theorem z3 : Zok 3 0 1 := span_ok (by decide +kernel : span (Z 3) 1 0 = true)
theorem checked (s : Nat) (hs : s ≤ 3) : ∀ i < NN s, Z s i = true := by
  interval_cases s
  · exact fun _ h => by simp [NN] at h
  · exact fun _ h => by simp [NN] at h
  · exact fun _ h => by simp [NN] at h
  · exact fun i h => z3 i (Nat.zero_le i) h
def RootG (s : Nat) : Bool :=
  scr dom_64 goalM s pool6G xsM || cutHitH s (hk 0 xsM) xsM || found SS NN idx s xsM
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 2 2 = true := by decide +kernel
theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel
theorem noRunFull : ∀ s ≤ 3, RunD dom_64 goalM s xsM → False :=
  noRunFull_of_bar 3 pairsG (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) cutHitH_sound checked (by decide +kernel) rootChecked
theorem noCircuit : Lower dom_64 roots_64 goal_64 4 :=
  lower_of_noRunFull pairsG (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) proper_failG noRunFull (by omega)
end S_64
theorem low_64 : Lower dom_64 roots_64 goal_64 4 := S_64.noCircuit
def dom_65 : Nat := 0x22222222
def goal_65 : Nat := 0x22202000
def roots_65 : List Nat := [xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0]
namespace S_65
def pairsG : List (Nat × Nat) := [(5,13),(5,21),(9,13),(9,25),(17,21),(17,25)]
def r1sG : List Nat := [5,5,9,9,17,17]
def r2sG : List Nat := [13,21,13,25,21,25]
def mpG : Nat := 0x3f
def pool6G : List Nat := [9917366342925]
def xsM : List Nat := roots_65.map (· &&& dom_65)
def goalM : Nat := goal_65 &&& dom_65
def NN : Nat → Nat
| 3 => 1
| _ => 0
def SS : Nat → Nat → List Nat
| 3, 0 => [0x20202020,0x22002200,0x22220000]
| _, _ => []
def SD (s j : Nat) : List (Nat × Nat × Nat) := (SS s j).map (fun w => (w, projBit r1sG w, projBit r2sG w))
theorem SD_eq (s j : Nat) : SD s j = (SS s j).map (fun w => (w, projBit r1sG w, projBit r2sG w)) := rfl
def htAt (_ _ : Nat) : Nat := 0x109c70e2
def idxH (_ _ : Nat) : Nat := 0
def idx (_ : Nat) (_ : List Nat) : Nat := 0
def cutHitH (_ _ : Nat) (_ : List Nat) : Bool := false
theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_65 goalM u ys := by simp [cutHitH] at h
def Z (s : Nat) := bar dom_65 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH id 0 pool6G cutHitH s
private abbrev Zok (s lo hi : Nat) := ∀ i, lo ≤ i → i < hi → Z s i = true
set_option maxHeartbeats 0 in
private theorem z3 : Zok 3 0 1 := span_ok (by decide +kernel : span (Z 3) 1 0 = true)
theorem checked (s : Nat) (hs : s ≤ 3) : ∀ i < NN s, Z s i = true := by
  interval_cases s
  · exact fun _ h => by simp [NN] at h
  · exact fun _ h => by simp [NN] at h
  · exact fun _ h => by simp [NN] at h
  · exact fun i h => z3 i (Nat.zero_le i) h
def RootG (s : Nat) : Bool :=
  scr dom_65 goalM s pool6G xsM || cutHitH s (hk 0 xsM) xsM || found SS NN idx s xsM
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 2 2 = true := by decide +kernel
theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel
theorem noRunFull : ∀ s ≤ 3, RunD dom_65 goalM s xsM → False :=
  noRunFull_of_bar 3 pairsG (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) cutHitH_sound checked (by decide +kernel) rootChecked
theorem noCircuit : Lower dom_65 roots_65 goal_65 4 :=
  lower_of_noRunFull pairsG (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) proper_failG noRunFull (by omega)
end S_65
theorem low_65 : Lower dom_65 roots_65 goal_65 4 := S_65.noCircuit
def dom_72 : Nat := 0xc0c0c0c0
def goal_72 : Nat := 0xc0808000
def roots_72 : List Nat := [xs256.getD 0 0, xs256.getD 3 0, xs256.getD 4 0]
namespace S_72
def pairsG : List (Nat × Nat) := [(7,15),(7,23),(14,15),(14,30),(22,23),(22,30)]
def r1sG : List Nat := [7,7,14,14,22,22]
def r2sG : List Nat := [15,23,15,30,23,30]
def mpG : Nat := 0x3f
def pool6G : List Nat := [15423598630671]
def xsM : List Nat := roots_72.map (· &&& dom_72)
def goalM : Nat := goal_72 &&& dom_72
def NN : Nat → Nat
| 3 => 1
| _ => 0
def SS : Nat → Nat → List Nat
| 3, 0 => [0x80808080,0xc000c000,0xc0c00000]
| _, _ => []
def SD (s j : Nat) : List (Nat × Nat × Nat) := (SS s j).map (fun w => (w, projBit r1sG w, projBit r2sG w))
theorem SD_eq (s j : Nat) : SD s j = (SS s j).map (fun w => (w, projBit r1sG w, projBit r2sG w)) := rfl
def htAt (_ _ : Nat) : Nat := 0xcdd0a111
def idxH (_ _ : Nat) : Nat := 0
def idx (_ : Nat) (_ : List Nat) : Nat := 0
def cutHitH (_ _ : Nat) (_ : List Nat) : Bool := false
theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_72 goalM u ys := by simp [cutHitH] at h
def Z (s : Nat) := bar dom_72 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH id 0 pool6G cutHitH s
private abbrev Zok (s lo hi : Nat) := ∀ i, lo ≤ i → i < hi → Z s i = true
set_option maxHeartbeats 0 in
private theorem z3 : Zok 3 0 1 := span_ok (by decide +kernel : span (Z 3) 1 0 = true)
theorem checked (s : Nat) (hs : s ≤ 3) : ∀ i < NN s, Z s i = true := by
  interval_cases s
  · exact fun _ h => by simp [NN] at h
  · exact fun _ h => by simp [NN] at h
  · exact fun _ h => by simp [NN] at h
  · exact fun i h => z3 i (Nat.zero_le i) h
def RootG (s : Nat) : Bool :=
  scr dom_72 goalM s pool6G xsM || cutHitH s (hk 0 xsM) xsM || found SS NN idx s xsM
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 2 2 = true := by decide +kernel
theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel
theorem noRunFull : ∀ s ≤ 3, RunD dom_72 goalM s xsM → False :=
  noRunFull_of_bar 3 pairsG (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) cutHitH_sound checked (by decide +kernel) rootChecked
theorem noCircuit : Lower dom_72 roots_72 goal_72 4 :=
  lower_of_noRunFull pairsG (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) proper_failG noRunFull (by omega)
end S_72
theorem low_72 : Lower dom_72 roots_72 goal_72 4 := S_72.noCircuit
def dom_81 : Nat := 0xff00000000
def goal_81 : Nat := 0xe800000000
def roots_81 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0]
namespace S_81
def pairsG : List (Nat × Nat) := [(33,35),(33,37),(34,35),(34,38),(36,37),(36,38)]
def r1sG : List Nat := [33,33,34,34,36,36]
def r2sG : List Nat := [35,37,35,38,37,38]
def mpG : Nat := 0x3f
def pool6G : List Nat := [37525735744803]
def xsM : List Nat := roots_81.map (· &&& dom_81)
def goalM : Nat := goal_81 &&& dom_81
def NN : Nat → Nat
| 3 => 1
| _ => 0
def SS : Nat → Nat → List Nat
| 3, 0 => [0xaa00000000,0xcc00000000,0xf000000000]
| _, _ => []
def SD (s j : Nat) : List (Nat × Nat × Nat) := (SS s j).map (fun w => (w, projBit r1sG w, projBit r2sG w))
theorem SD_eq (s j : Nat) : SD s j = (SS s j).map (fun w => (w, projBit r1sG w, projBit r2sG w)) := rfl
def htAt (_ _ : Nat) : Nat := 0xf4bca8e0
def idxH (_ _ : Nat) : Nat := 0
def idx (_ : Nat) (_ : List Nat) : Nat := 0
def cutHitH (_ _ : Nat) (_ : List Nat) : Bool := false
theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_81 goalM u ys := by simp [cutHitH] at h
def Z (s : Nat) := bar dom_81 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH id 0 pool6G cutHitH s
private abbrev Zok (s lo hi : Nat) := ∀ i, lo ≤ i → i < hi → Z s i = true
set_option maxHeartbeats 0 in
private theorem z3 : Zok 3 0 1 := span_ok (by decide +kernel : span (Z 3) 1 0 = true)
theorem checked (s : Nat) (hs : s ≤ 3) : ∀ i < NN s, Z s i = true := by
  interval_cases s
  · exact fun _ h => by simp [NN] at h
  · exact fun _ h => by simp [NN] at h
  · exact fun _ h => by simp [NN] at h
  · exact fun i h => z3 i (Nat.zero_le i) h
def RootG (s : Nat) : Bool :=
  scr dom_81 goalM s pool6G xsM || cutHitH s (hk 0 xsM) xsM || found SS NN idx s xsM
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 2 2 = true := by decide +kernel
theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel
theorem noRunFull : ∀ s ≤ 3, RunD dom_81 goalM s xsM → False :=
  noRunFull_of_bar 3 pairsG (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) cutHitH_sound checked (by decide +kernel) rootChecked
theorem noCircuit : Lower dom_81 roots_81 goal_81 4 :=
  lower_of_noRunFull pairsG (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) proper_failG noRunFull (by omega)
end S_81
theorem low_81 : Lower dom_81 roots_81 goal_81 4 := S_81.noCircuit
def dom_90 : Nat := 0xff0000000000
def goal_90 : Nat := 0xe80000000000
def roots_90 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0]
namespace S_90
def pairsG : List (Nat × Nat) := [(41,43),(41,45),(42,43),(42,46),(44,45),(44,46)]
def r1sG : List Nat := [41,41,42,42,44,44]
def r2sG : List Nat := [43,45,43,46,45,46]
def mpG : Nat := 0x3f
def pool6G : List Nat := [46356323249451]
def xsM : List Nat := roots_90.map (· &&& dom_90)
def goalM : Nat := goal_90 &&& dom_90
def NN : Nat → Nat
| 3 => 1
| _ => 0
def SS : Nat → Nat → List Nat
| 3, 0 => [0xaa0000000000,0xcc0000000000,0xf00000000000]
| _, _ => []
def SD (s j : Nat) : List (Nat × Nat × Nat) := (SS s j).map (fun w => (w, projBit r1sG w, projBit r2sG w))
theorem SD_eq (s j : Nat) : SD s j = (SS s j).map (fun w => (w, projBit r1sG w, projBit r2sG w)) := rfl
def htAt (_ _ : Nat) : Nat := 0x43b97811
def idxH (_ _ : Nat) : Nat := 0
def idx (_ : Nat) (_ : List Nat) : Nat := 0
def cutHitH (_ _ : Nat) (_ : List Nat) : Bool := false
theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_90 goalM u ys := by simp [cutHitH] at h
def Z (s : Nat) := bar dom_90 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH id 0 pool6G cutHitH s
private abbrev Zok (s lo hi : Nat) := ∀ i, lo ≤ i → i < hi → Z s i = true
set_option maxHeartbeats 0 in
private theorem z3 : Zok 3 0 1 := span_ok (by decide +kernel : span (Z 3) 1 0 = true)
theorem checked (s : Nat) (hs : s ≤ 3) : ∀ i < NN s, Z s i = true := by
  interval_cases s
  · exact fun _ h => by simp [NN] at h
  · exact fun _ h => by simp [NN] at h
  · exact fun _ h => by simp [NN] at h
  · exact fun i h => z3 i (Nat.zero_le i) h
def RootG (s : Nat) : Bool :=
  scr dom_90 goalM s pool6G xsM || cutHitH s (hk 0 xsM) xsM || found SS NN idx s xsM
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 2 2 = true := by decide +kernel
theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel
theorem noRunFull : ∀ s ≤ 3, RunD dom_90 goalM s xsM → False :=
  noRunFull_of_bar 3 pairsG (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) cutHitH_sound checked (by decide +kernel) rootChecked
theorem noCircuit : Lower dom_90 roots_90 goal_90 4 :=
  lower_of_noRunFull pairsG (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) proper_failG noRunFull (by omega)
end S_90
theorem low_90 : Lower dom_90 roots_90 goal_90 4 := S_90.noCircuit
def dom_99 : Nat := 0xff000000000000
def goal_99 : Nat := 0xe8000000000000
def roots_99 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0]
namespace S_99
def pairsG : List (Nat × Nat) := [(49,51),(49,53),(50,51),(50,54),(52,53),(52,54)]
def r1sG : List Nat := [49,49,50,50,52,52]
def r2sG : List Nat := [51,53,51,54,53,54]
def mpG : Nat := 0x3f
def pool6G : List Nat := [55186910754099]
def xsM : List Nat := roots_99.map (· &&& dom_99)
def goalM : Nat := goal_99 &&& dom_99
def NN : Nat → Nat
| 3 => 1
| _ => 0
def SS : Nat → Nat → List Nat
| 3, 0 => [0xaa000000000000,0xcc000000000000,0xf0000000000000]
| _, _ => []
def SD (s j : Nat) : List (Nat × Nat × Nat) := (SS s j).map (fun w => (w, projBit r1sG w, projBit r2sG w))
theorem SD_eq (s j : Nat) : SD s j = (SS s j).map (fun w => (w, projBit r1sG w, projBit r2sG w)) := rfl
def htAt (_ _ : Nat) : Nat := 0xafe496ad
def idxH (_ _ : Nat) : Nat := 0
def idx (_ : Nat) (_ : List Nat) : Nat := 0
def cutHitH (_ _ : Nat) (_ : List Nat) : Bool := false
theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_99 goalM u ys := by simp [cutHitH] at h
def Z (s : Nat) := bar dom_99 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH id 0 pool6G cutHitH s
private abbrev Zok (s lo hi : Nat) := ∀ i, lo ≤ i → i < hi → Z s i = true
set_option maxHeartbeats 0 in
private theorem z3 : Zok 3 0 1 := span_ok (by decide +kernel : span (Z 3) 1 0 = true)
theorem checked (s : Nat) (hs : s ≤ 3) : ∀ i < NN s, Z s i = true := by
  interval_cases s
  · exact fun _ h => by simp [NN] at h
  · exact fun _ h => by simp [NN] at h
  · exact fun _ h => by simp [NN] at h
  · exact fun i h => z3 i (Nat.zero_le i) h
def RootG (s : Nat) : Bool :=
  scr dom_99 goalM s pool6G xsM || cutHitH s (hk 0 xsM) xsM || found SS NN idx s xsM
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 2 2 = true := by decide +kernel
theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel
theorem noRunFull : ∀ s ≤ 3, RunD dom_99 goalM s xsM → False :=
  noRunFull_of_bar 3 pairsG (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) cutHitH_sound checked (by decide +kernel) rootChecked
theorem noCircuit : Lower dom_99 roots_99 goal_99 4 :=
  lower_of_noRunFull pairsG (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) proper_failG noRunFull (by omega)
end S_99
theorem low_99 : Lower dom_99 roots_99 goal_99 4 := S_99.noCircuit
def dom_105 : Nat := 0xf000f0000000000
def goal_105 : Nat := 0xe00080000000000
def roots_105 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 4 0]
namespace S_105
def pairsG : List (Nat × Nat) := [(41,43),(41,57),(42,43),(42,58),(56,57),(56,58)]
def r1sG : List Nat := [41,41,42,42,56,56]
def r2sG : List Nat := [43,57,43,58,57,58]
def mpG : Nat := 0x3f
def pool6G : List Nat := [46356525365547]
def xsM : List Nat := roots_105.map (· &&& dom_105)
def goalM : Nat := goal_105 &&& dom_105
def NN : Nat → Nat
| 3 => 1
| _ => 0
def SS : Nat → Nat → List Nat
| 3, 0 => [0xa000a0000000000,0xc000c0000000000,0xf00000000000000]
| _, _ => []
def SD (s j : Nat) : List (Nat × Nat × Nat) := (SS s j).map (fun w => (w, projBit r1sG w, projBit r2sG w))
theorem SD_eq (s j : Nat) : SD s j = (SS s j).map (fun w => (w, projBit r1sG w, projBit r2sG w)) := rfl
def htAt (_ _ : Nat) : Nat := 0x81ab80f7
def idxH (_ _ : Nat) : Nat := 0
def idx (_ : Nat) (_ : List Nat) : Nat := 0
def cutHitH (_ _ : Nat) (_ : List Nat) : Bool := false
theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_105 goalM u ys := by simp [cutHitH] at h
def Z (s : Nat) := bar dom_105 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH id 0 pool6G cutHitH s
private abbrev Zok (s lo hi : Nat) := ∀ i, lo ≤ i → i < hi → Z s i = true
set_option maxHeartbeats 0 in
private theorem z3 : Zok 3 0 1 := span_ok (by decide +kernel : span (Z 3) 1 0 = true)
theorem checked (s : Nat) (hs : s ≤ 3) : ∀ i < NN s, Z s i = true := by
  interval_cases s
  · exact fun _ h => by simp [NN] at h
  · exact fun _ h => by simp [NN] at h
  · exact fun _ h => by simp [NN] at h
  · exact fun i h => z3 i (Nat.zero_le i) h
def RootG (s : Nat) : Bool :=
  scr dom_105 goalM s pool6G xsM || cutHitH s (hk 0 xsM) xsM || found SS NN idx s xsM
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 2 2 = true := by decide +kernel
theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel
theorem noRunFull : ∀ s ≤ 3, RunD dom_105 goalM s xsM → False :=
  noRunFull_of_bar 3 pairsG (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) cutHitH_sound checked (by decide +kernel) rootChecked
theorem noCircuit : Lower dom_105 roots_105 goal_105 4 :=
  lower_of_noRunFull pairsG (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) proper_failG noRunFull (by omega)
end S_105
theorem low_105 : Lower dom_105 roots_105 goal_105 4 := S_105.noCircuit
def dom_106 : Nat := 0xf0f000000000000
def goal_106 : Nat := 0xe08000000000000
def roots_106 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 3 0]
namespace S_106
def pairsG : List (Nat × Nat) := [(49,51),(49,57),(50,51),(50,58),(56,57),(56,58)]
def r1sG : List Nat := [49,49,50,50,56,56]
def r2sG : List Nat := [51,57,51,58,57,58]
def mpG : Nat := 0x3f
def pool6G : List Nat := [55186978126131]
def xsM : List Nat := roots_106.map (· &&& dom_106)
def goalM : Nat := goal_106 &&& dom_106
def NN : Nat → Nat
| 3 => 1
| _ => 0
def SS : Nat → Nat → List Nat
| 3, 0 => [0xa0a000000000000,0xc0c000000000000,0xf00000000000000]
| _, _ => []
def SD (s j : Nat) : List (Nat × Nat × Nat) := (SS s j).map (fun w => (w, projBit r1sG w, projBit r2sG w))
theorem SD_eq (s j : Nat) : SD s j = (SS s j).map (fun w => (w, projBit r1sG w, projBit r2sG w)) := rfl
def htAt (_ _ : Nat) : Nat := 0xf8f9a44e
def idxH (_ _ : Nat) : Nat := 0
def idx (_ : Nat) (_ : List Nat) : Nat := 0
def cutHitH (_ _ : Nat) (_ : List Nat) : Bool := false
theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_106 goalM u ys := by simp [cutHitH] at h
def Z (s : Nat) := bar dom_106 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH id 0 pool6G cutHitH s
private abbrev Zok (s lo hi : Nat) := ∀ i, lo ≤ i → i < hi → Z s i = true
set_option maxHeartbeats 0 in
private theorem z3 : Zok 3 0 1 := span_ok (by decide +kernel : span (Z 3) 1 0 = true)
theorem checked (s : Nat) (hs : s ≤ 3) : ∀ i < NN s, Z s i = true := by
  interval_cases s
  · exact fun _ h => by simp [NN] at h
  · exact fun _ h => by simp [NN] at h
  · exact fun _ h => by simp [NN] at h
  · exact fun i h => z3 i (Nat.zero_le i) h
def RootG (s : Nat) : Bool :=
  scr dom_106 goalM s pool6G xsM || cutHitH s (hk 0 xsM) xsM || found SS NN idx s xsM
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 2 2 = true := by decide +kernel
theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel
theorem noRunFull : ∀ s ≤ 3, RunD dom_106 goalM s xsM → False :=
  noRunFull_of_bar 3 pairsG (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) cutHitH_sound checked (by decide +kernel) rootChecked
theorem noCircuit : Lower dom_106 roots_106 goal_106 4 :=
  lower_of_noRunFull pairsG (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) proper_failG noRunFull (by omega)
end S_106
theorem low_106 : Lower dom_106 roots_106 goal_106 4 := S_106.noCircuit
def dom_117 : Nat := 0x3300330000000000
def goal_117 : Nat := 0x3200200000000000
def roots_117 : List Nat := [xs256.getD 0 0, xs256.getD 2 0, xs256.getD 4 0]
namespace S_117
def pairsG : List (Nat × Nat) := [(41,45),(41,57),(44,45),(44,60),(56,57),(56,60)]
def r1sG : List Nat := [41,41,44,44,56,56]
def r2sG : List Nat := [45,57,45,60,57,60]
def mpG : Nat := 0x3f
def pool6G : List Nat := [48555548752173]
def xsM : List Nat := roots_117.map (· &&& dom_117)
def goalM : Nat := goal_117 &&& dom_117
def NN : Nat → Nat
| 3 => 1
| _ => 0
def SS : Nat → Nat → List Nat
| 3, 0 => [0x2200220000000000,0x3000300000000000,0x3300000000000000]
| _, _ => []
def SD (s j : Nat) : List (Nat × Nat × Nat) := (SS s j).map (fun w => (w, projBit r1sG w, projBit r2sG w))
theorem SD_eq (s j : Nat) : SD s j = (SS s j).map (fun w => (w, projBit r1sG w, projBit r2sG w)) := rfl
def htAt (_ _ : Nat) : Nat := 0xe4edd8f9
def idxH (_ _ : Nat) : Nat := 0
def idx (_ : Nat) (_ : List Nat) : Nat := 0
def cutHitH (_ _ : Nat) (_ : List Nat) : Bool := false
theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_117 goalM u ys := by simp [cutHitH] at h
def Z (s : Nat) := bar dom_117 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH id 0 pool6G cutHitH s
private abbrev Zok (s lo hi : Nat) := ∀ i, lo ≤ i → i < hi → Z s i = true
set_option maxHeartbeats 0 in
private theorem z3 : Zok 3 0 1 := span_ok (by decide +kernel : span (Z 3) 1 0 = true)
theorem checked (s : Nat) (hs : s ≤ 3) : ∀ i < NN s, Z s i = true := by
  interval_cases s
  · exact fun _ h => by simp [NN] at h
  · exact fun _ h => by simp [NN] at h
  · exact fun _ h => by simp [NN] at h
  · exact fun i h => z3 i (Nat.zero_le i) h
def RootG (s : Nat) : Bool :=
  scr dom_117 goalM s pool6G xsM || cutHitH s (hk 0 xsM) xsM || found SS NN idx s xsM
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 2 2 = true := by decide +kernel
theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel
theorem noRunFull : ∀ s ≤ 3, RunD dom_117 goalM s xsM → False :=
  noRunFull_of_bar 3 pairsG (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) cutHitH_sound checked (by decide +kernel) rootChecked
theorem noCircuit : Lower dom_117 roots_117 goal_117 4 :=
  lower_of_noRunFull pairsG (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) proper_failG noRunFull (by omega)
end S_117
theorem low_117 : Lower dom_117 roots_117 goal_117 4 := S_117.noCircuit
def dom_118 : Nat := 0x3333000000000000
def goal_118 : Nat := 0x3220000000000000
def roots_118 : List Nat := [xs256.getD 0 0, xs256.getD 2 0, xs256.getD 3 0]
namespace S_118
def pairsG : List (Nat × Nat) := [(49,53),(49,57),(52,53),(52,60),(56,57),(56,60)]
def r1sG : List Nat := [49,49,52,52,56,56]
def r2sG : List Nat := [53,57,53,60,57,60]
def mpG : Nat := 0x3f
def pool6G : List Nat := [57386001512757]
def xsM : List Nat := roots_118.map (· &&& dom_118)
def goalM : Nat := goal_118 &&& dom_118
def NN : Nat → Nat
| 3 => 1
| _ => 0
def SS : Nat → Nat → List Nat
| 3, 0 => [0x2222000000000000,0x3030000000000000,0x3300000000000000]
| _, _ => []
def SD (s j : Nat) : List (Nat × Nat × Nat) := (SS s j).map (fun w => (w, projBit r1sG w, projBit r2sG w))
theorem SD_eq (s j : Nat) : SD s j = (SS s j).map (fun w => (w, projBit r1sG w, projBit r2sG w)) := rfl
def htAt (_ _ : Nat) : Nat := 0x48bb6a20
def idxH (_ _ : Nat) : Nat := 0
def idx (_ : Nat) (_ : List Nat) : Nat := 0
def cutHitH (_ _ : Nat) (_ : List Nat) : Bool := false
theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_118 goalM u ys := by simp [cutHitH] at h
def Z (s : Nat) := bar dom_118 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH id 0 pool6G cutHitH s
private abbrev Zok (s lo hi : Nat) := ∀ i, lo ≤ i → i < hi → Z s i = true
set_option maxHeartbeats 0 in
private theorem z3 : Zok 3 0 1 := span_ok (by decide +kernel : span (Z 3) 1 0 = true)
theorem checked (s : Nat) (hs : s ≤ 3) : ∀ i < NN s, Z s i = true := by
  interval_cases s
  · exact fun _ h => by simp [NN] at h
  · exact fun _ h => by simp [NN] at h
  · exact fun _ h => by simp [NN] at h
  · exact fun i h => z3 i (Nat.zero_le i) h
def RootG (s : Nat) : Bool :=
  scr dom_118 goalM s pool6G xsM || cutHitH s (hk 0 xsM) xsM || found SS NN idx s xsM
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 2 2 = true := by decide +kernel
theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel
theorem noRunFull : ∀ s ≤ 3, RunD dom_118 goalM s xsM → False :=
  noRunFull_of_bar 3 pairsG (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) cutHitH_sound checked (by decide +kernel) rootChecked
theorem noCircuit : Lower dom_118 roots_118 goal_118 4 :=
  lower_of_noRunFull pairsG (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) proper_failG noRunFull (by omega)
end S_118
theorem low_118 : Lower dom_118 roots_118 goal_118 4 := S_118.noCircuit
def dom_123 : Nat := 0x5000500050005000
def goal_123 : Nat := 0x5000400040000000
def roots_123 : List Nat := [xs256.getD 1 0, xs256.getD 4 0, xs256.getD 5 0]
namespace S_123
def pairsG : List (Nat × Nat) := [(14,30),(14,46),(28,30),(28,60),(44,46),(44,60)]
def r1sG : List Nat := [14,14,28,28,44,44]
def r2sG : List Nat := [30,46,30,60,46,60]
def mpG : Nat := 0x3f
def pool6G : List Nat := [30847197261342]
def xsM : List Nat := roots_123.map (· &&& dom_123)
def goalM : Nat := goal_123 &&& dom_123
def NN : Nat → Nat
| 3 => 1
| _ => 0
def SS : Nat → Nat → List Nat
| 3, 0 => [0x4000400040004000,0x5000000050000000,0x5000500000000000]
| _, _ => []
def SD (s j : Nat) : List (Nat × Nat × Nat) := (SS s j).map (fun w => (w, projBit r1sG w, projBit r2sG w))
theorem SD_eq (s j : Nat) : SD s j = (SS s j).map (fun w => (w, projBit r1sG w, projBit r2sG w)) := rfl
def htAt (_ _ : Nat) : Nat := 0x287be17d
def idxH (_ _ : Nat) : Nat := 0
def idx (_ : Nat) (_ : List Nat) : Nat := 0
def cutHitH (_ _ : Nat) (_ : List Nat) : Bool := false
theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_123 goalM u ys := by simp [cutHitH] at h
def Z (s : Nat) := bar dom_123 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH id 0 pool6G cutHitH s
private abbrev Zok (s lo hi : Nat) := ∀ i, lo ≤ i → i < hi → Z s i = true
set_option maxHeartbeats 0 in
private theorem z3 : Zok 3 0 1 := span_ok (by decide +kernel : span (Z 3) 1 0 = true)
theorem checked (s : Nat) (hs : s ≤ 3) : ∀ i < NN s, Z s i = true := by
  interval_cases s
  · exact fun _ h => by simp [NN] at h
  · exact fun _ h => by simp [NN] at h
  · exact fun _ h => by simp [NN] at h
  · exact fun i h => z3 i (Nat.zero_le i) h
def RootG (s : Nat) : Bool :=
  scr dom_123 goalM s pool6G xsM || cutHitH s (hk 0 xsM) xsM || found SS NN idx s xsM
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 2 2 = true := by decide +kernel
theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel
theorem noRunFull : ∀ s ≤ 3, RunD dom_123 goalM s xsM → False :=
  noRunFull_of_bar 3 pairsG (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) cutHitH_sound checked (by decide +kernel) rootChecked
theorem noCircuit : Lower dom_123 roots_123 goal_123 4 :=
  lower_of_noRunFull pairsG (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) proper_failG noRunFull (by omega)
end S_123
theorem low_123 : Lower dom_123 roots_123 goal_123 4 := S_123.noCircuit
def dom_124 : Nat := 0x5050000050500000
def goal_124 : Nat := 0x5040000040000000
def roots_124 : List Nat := [xs256.getD 1 0, xs256.getD 3 0, xs256.getD 5 0]
namespace S_124
def pairsG : List (Nat × Nat) := [(22,30),(22,54),(28,30),(28,60),(52,54),(52,60)]
def r1sG : List Nat := [22,22,28,28,52,52]
def r2sG : List Nat := [30,54,30,60,54,60]
def mpG : Nat := 0x3f
def pool6G : List Nat := [30881691219486]
def xsM : List Nat := roots_124.map (· &&& dom_124)
def goalM : Nat := goal_124 &&& dom_124
def NN : Nat → Nat
| 3 => 1
| _ => 0
def SS : Nat → Nat → List Nat
| 3, 0 => [0x4040000040400000,0x5000000050000000,0x5050000000000000]
| _, _ => []
def SD (s j : Nat) : List (Nat × Nat × Nat) := (SS s j).map (fun w => (w, projBit r1sG w, projBit r2sG w))
theorem SD_eq (s j : Nat) : SD s j = (SS s j).map (fun w => (w, projBit r1sG w, projBit r2sG w)) := rfl
def htAt (_ _ : Nat) : Nat := 0x54047624
def idxH (_ _ : Nat) : Nat := 0
def idx (_ : Nat) (_ : List Nat) : Nat := 0
def cutHitH (_ _ : Nat) (_ : List Nat) : Bool := false
theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_124 goalM u ys := by simp [cutHitH] at h
def Z (s : Nat) := bar dom_124 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH id 0 pool6G cutHitH s
private abbrev Zok (s lo hi : Nat) := ∀ i, lo ≤ i → i < hi → Z s i = true
set_option maxHeartbeats 0 in
private theorem z3 : Zok 3 0 1 := span_ok (by decide +kernel : span (Z 3) 1 0 = true)
theorem checked (s : Nat) (hs : s ≤ 3) : ∀ i < NN s, Z s i = true := by
  interval_cases s
  · exact fun _ h => by simp [NN] at h
  · exact fun _ h => by simp [NN] at h
  · exact fun _ h => by simp [NN] at h
  · exact fun i h => z3 i (Nat.zero_le i) h
def RootG (s : Nat) : Bool :=
  scr dom_124 goalM s pool6G xsM || cutHitH s (hk 0 xsM) xsM || found SS NN idx s xsM
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 2 2 = true := by decide +kernel
theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel
theorem noRunFull : ∀ s ≤ 3, RunD dom_124 goalM s xsM → False :=
  noRunFull_of_bar 3 pairsG (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) cutHitH_sound checked (by decide +kernel) rootChecked
theorem noCircuit : Lower dom_124 roots_124 goal_124 4 :=
  lower_of_noRunFull pairsG (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) proper_failG noRunFull (by omega)
end S_124
theorem low_124 : Lower dom_124 roots_124 goal_124 4 := S_124.noCircuit
def dom_127 : Nat := 0x5500550000000000
def goal_127 : Nat := 0x5400400000000000
def roots_127 : List Nat := [xs256.getD 1 0, xs256.getD 2 0, xs256.getD 4 0]
namespace S_127
def pairsG : List (Nat × Nat) := [(42,46),(42,58),(44,46),(44,60),(56,58),(56,60)]
def r1sG : List Nat := [42,42,44,44,56,56]
def r2sG : List Nat := [46,58,46,60,58,60]
def mpG : Nat := 0x3f
def pool6G : List Nat := [48559843719726]
def xsM : List Nat := roots_127.map (· &&& dom_127)
def goalM : Nat := goal_127 &&& dom_127
def NN : Nat → Nat
| 3 => 1
| _ => 0
def SS : Nat → Nat → List Nat
| 3, 0 => [0x4400440000000000,0x5000500000000000,0x5500000000000000]
| _, _ => []
def SD (s j : Nat) : List (Nat × Nat × Nat) := (SS s j).map (fun w => (w, projBit r1sG w, projBit r2sG w))
theorem SD_eq (s j : Nat) : SD s j = (SS s j).map (fun w => (w, projBit r1sG w, projBit r2sG w)) := rfl
def htAt (_ _ : Nat) : Nat := 0x854ef49d
def idxH (_ _ : Nat) : Nat := 0
def idx (_ : Nat) (_ : List Nat) : Nat := 0
def cutHitH (_ _ : Nat) (_ : List Nat) : Bool := false
theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_127 goalM u ys := by simp [cutHitH] at h
def Z (s : Nat) := bar dom_127 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH id 0 pool6G cutHitH s
private abbrev Zok (s lo hi : Nat) := ∀ i, lo ≤ i → i < hi → Z s i = true
set_option maxHeartbeats 0 in
private theorem z3 : Zok 3 0 1 := span_ok (by decide +kernel : span (Z 3) 1 0 = true)
theorem checked (s : Nat) (hs : s ≤ 3) : ∀ i < NN s, Z s i = true := by
  interval_cases s
  · exact fun _ h => by simp [NN] at h
  · exact fun _ h => by simp [NN] at h
  · exact fun _ h => by simp [NN] at h
  · exact fun i h => z3 i (Nat.zero_le i) h
def RootG (s : Nat) : Bool :=
  scr dom_127 goalM s pool6G xsM || cutHitH s (hk 0 xsM) xsM || found SS NN idx s xsM
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 2 2 = true := by decide +kernel
theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel
theorem noRunFull : ∀ s ≤ 3, RunD dom_127 goalM s xsM → False :=
  noRunFull_of_bar 3 pairsG (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) cutHitH_sound checked (by decide +kernel) rootChecked
theorem noCircuit : Lower dom_127 roots_127 goal_127 4 :=
  lower_of_noRunFull pairsG (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) proper_failG noRunFull (by omega)
end S_127
theorem low_127 : Lower dom_127 roots_127 goal_127 4 := S_127.noCircuit
def dom_128 : Nat := 0x5555000000000000
def goal_128 : Nat := 0x5440000000000000
def roots_128 : List Nat := [xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0]
namespace S_128
def pairsG : List (Nat × Nat) := [(50,54),(50,58),(52,54),(52,60),(56,58),(56,60)]
def r1sG : List Nat := [50,50,52,52,56,56]
def r2sG : List Nat := [54,58,54,60,58,60]
def mpG : Nat := 0x3f
def pool6G : List Nat := [57390296480310]
def xsM : List Nat := roots_128.map (· &&& dom_128)
def goalM : Nat := goal_128 &&& dom_128
def NN : Nat → Nat
| 3 => 1
| _ => 0
def SS : Nat → Nat → List Nat
| 3, 0 => [0x4444000000000000,0x5050000000000000,0x5500000000000000]
| _, _ => []
def SD (s j : Nat) : List (Nat × Nat × Nat) := (SS s j).map (fun w => (w, projBit r1sG w, projBit r2sG w))
theorem SD_eq (s j : Nat) : SD s j = (SS s j).map (fun w => (w, projBit r1sG w, projBit r2sG w)) := rfl
def htAt (_ _ : Nat) : Nat := 0x55fcf97e
def idxH (_ _ : Nat) : Nat := 0
def idx (_ : Nat) (_ : List Nat) : Nat := 0
def cutHitH (_ _ : Nat) (_ : List Nat) : Bool := false
theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_128 goalM u ys := by simp [cutHitH] at h
def Z (s : Nat) := bar dom_128 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH id 0 pool6G cutHitH s
private abbrev Zok (s lo hi : Nat) := ∀ i, lo ≤ i → i < hi → Z s i = true
set_option maxHeartbeats 0 in
private theorem z3 : Zok 3 0 1 := span_ok (by decide +kernel : span (Z 3) 1 0 = true)
theorem checked (s : Nat) (hs : s ≤ 3) : ∀ i < NN s, Z s i = true := by
  interval_cases s
  · exact fun _ h => by simp [NN] at h
  · exact fun _ h => by simp [NN] at h
  · exact fun _ h => by simp [NN] at h
  · exact fun i h => z3 i (Nat.zero_le i) h
def RootG (s : Nat) : Bool :=
  scr dom_128 goalM s pool6G xsM || cutHitH s (hk 0 xsM) xsM || found SS NN idx s xsM
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 2 2 = true := by decide +kernel
theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel
theorem noRunFull : ∀ s ≤ 3, RunD dom_128 goalM s xsM → False :=
  noRunFull_of_bar 3 pairsG (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) cutHitH_sound checked (by decide +kernel) rootChecked
theorem noCircuit : Lower dom_128 roots_128 goal_128 4 :=
  lower_of_noRunFull pairsG (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) proper_failG noRunFull (by omega)
end S_128
theorem low_128 : Lower dom_128 roots_128 goal_128 4 := S_128.noCircuit
def dom_156 : Nat := 0xf0f0f0f
def goal_156 : Nat := 0xe080800
def roots_156 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 3 0, xs256.getD 4 0]
namespace S_156
def pairsG : List (Nat × Nat) := [(3,11),(3,19),(9,11),(9,25),(10,11),(10,26),(17,19),(17,25),(18,19),(18,26),(24,25),(24,26)]
def r1sG : List Nat := [3,3,9,9,10,10,17,17,18,18,24,24]
def r2sG : List Nat := [11,19,11,25,11,26,19,25,19,26,25,26]
def mpG : Nat := 0xfff
def pool6G : List Nat := [9908776407819, 11008304878347, 11034175346955, 19864628107539]
def xsM : List Nat := roots_156.map (· &&& dom_156)
def goalM : Nat := goal_156 &&& dom_156
def NN : Nat → Nat
| 3 => 4
| 4 => 18
| 5 => 11
| 6 => 1
| _ => 0
def HT : Nat → Nat → Nat
| 3, 0 => 0xf6403dd2a806f8e89b8d36a328b7eea6
| 4, 0 => 0xfb236624f7654b06f27bfa63ef2a42eacb9141e8c1bc9e2ab387ec88a70e2a43a4cd442aa0f0fe00a0705ef59ad1e5af96427f1086753f2029dcfbda17a28c2716f374ce06d8a0f2
| 5, 0 => 0xfe59022bde06fcd59d277db17ce430df6a5fbd6e5ca6efbe4dec476039a061352543baa60650cdc405d02eb9
| 6, 0 => 0x9d277db1
| _, _ => 0
def dictB : Nat → Nat
| 0 => 0x5050505000000000303030300000000000f000f0000000000000f0f000000000a0a0a0a000000000f000000000000000c0c0c0c000000000f000f00000000000c0c0000000000000a0a0000000000000f0f0000000000000c000c00000000000a000a000000000008080808
| _ => 0
def stateB : Nat → Nat → Nat
| 3, 0 => 0x85294874146540432104
| 4, 0 => 0x387295687595037db4365295039cb4067da4387915365905372915367415367405069ca4687945036dc4367105675945362905079ba4
| 5, 0 => 0x369c43675950367943679450379b43687953672950679a40367d4367915367905
| 6, 0 => 0x36794
| _, _ => 0
def stateW : Nat → Nat
| 3 => 20
| 4 => 24
| 5 => 24
| 6 => 20
| _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 32)) 64 (i % 32)
def dictP1B : Nat → Nat
| 0 => 0xf30ccc3c303f0cfc00333c3c3000c0fc003000c003
| _ => 0
def dictP2B : Nat → Nat
| 0 => 0xa204881420155dfea8b77ebdb625cafeaa3549d157
| _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 64)) 12 (i % 64)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 64)) 12 (i % 64)
def wireDAt (i : Nat) : Nat × Nat × Nat := if i < 14 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool := (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 14 0 = true := by decide +kernel
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 14 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt; split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h; simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 14 then wireAt i else 0
def stateWiresD : Nat → Nat → List (Nat × Nat × Nat)
  | 0, _ => []
  | n + 1, ids => wireDAt (fld ids 4 0) :: stateWiresD n (ids >>> 4)
def stateWiresS : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireSAt (fld ids 4 0) :: stateWiresS n (ids >>> 4)
def SD (s j : Nat) : List (Nat × Nat × Nat) :=
  let packed := fld (stateB s (j / 64)) (stateW s) (j % 64)
  stateWiresD (packed &&& 15) (packed >>> 4)
def SS (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 64)) (stateW s) (j % 64)
  stateWiresS (packed &&& 15) (packed >>> 4)
theorem stateWiresD_eq (n ids : Nat) :
    stateWiresD n ids = (stateWiresS n ids).map (fun w => (w, projBit r1sG w, projBit r2sG w)) := by
  induction n generalizing ids with
  | zero => rfl
  | succ n ih => simp [stateWiresD, stateWiresS, wireSAt, wireDAt_eq, ih]
theorem SD_eq (s j : Nat) :
    SD s j = (SS s j).map (fun w => (w, projBit r1sG w, projBit r2sG w)) := stateWiresD_eq _ _
def htAt (s i : Nat) : Nat := fld (HT s (i / 64)) 32 (i % 64)
def idxH (s h : Nat) : Nat := bsr (htAt s) h 6 0 (NN s)
def idx (s : Nat) (zs : List Nat) : Nat := idxH s (hk 0 zs)
def hintDict : Nat → Nat
| 0 => 0x4e
| _ => 0
def hintAt (i : Nat) : Nat := fld (hintDict (i / 64)) 2 (i % 64)
def CM : Nat → Nat
| 4 => 16
| 5 => 12
| _ => 0
def CV : Nat → Nat → Nat
| 4, 0 => 0x28403929
| 5, 0 => 0x462309
| _, _ => 0
def cvAt (s i : Nat) : Nat := fld (CV s (i / 1024)) 2 (i % 1024)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
| 0 => checkCutEntry dom_64 roots_64 4 s ws hint
| 1 => checkCutEntry dom_61 roots_61 4 s ws hint
| 2 => checkCutEntry dom_62 roots_62 4 s ws hint
| 3 => checkCutEntry dom_63 roots_63 4 s ws hint
| _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let m := CM s
  if m == 0 then false else
  checkCutByIdx s ws (hintAt (cvAt s (h % m))) ||
  checkCutByIdx s ws (hintAt (cvAt s ((((h ^^^ (h >>> 16)) * 2654435761) >>> 8) % m))) ||
  checkCutByIdx s ws (hintAt (cvAt s ((((h ^^^ (h >>> 13)) * 2246822519) >>> 8) % m)))
theorem checkCutByIdx_sound {u ys hint} (hc : checkCutByIdx u ys hint = true) : ¬ RunD dom_156 goalM u ys := by
  unfold checkCutByIdx at hc; split at hc
  · exact cutOK low_64 hc
  · exact cutOK low_61 hc
  · exact cutOK low_62 hc
  · exact cutOK low_63 hc
  · contradiction
theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_156 goalM u ys := by
  unfold cutHitH at h; dsimp only at h; split at h
  · contradiction
  · simp only [Bool.or_eq_true] at h
    rcases h with (h | h) | h <;> exact checkCutByIdx_sound h
def Z (s : Nat) := bar dom_156 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH id 0 pool6G cutHitH s
private abbrev Zok (s lo hi : Nat) := ∀ i, lo ≤ i → i < hi → Z s i = true
set_option maxHeartbeats 0 in
private theorem z3 : Zok 3 0 4 := span_ok (by decide +kernel : span (Z 3) 4 0 = true)
set_option maxHeartbeats 0 in
private theorem z4 : Zok 4 0 18 := span_ok (by decide +kernel : span (Z 4) 18 0 = true)
set_option maxHeartbeats 0 in
private theorem z5 : Zok 5 0 11 := span_ok (by decide +kernel : span (Z 5) 11 0 = true)
set_option maxHeartbeats 0 in
private theorem z6 : Zok 6 0 1 := span_ok (by decide +kernel : span (Z 6) 1 0 = true)
theorem checked (s : Nat) (hs : s ≤ 6) : ∀ i < NN s, Z s i = true := by
  interval_cases s
  · exact fun _ h => by simp [NN] at h
  · exact fun _ h => by simp [NN] at h
  · exact fun _ h => by simp [NN] at h
  · exact fun i h => z3 i (Nat.zero_le i) h
  · exact fun i h => z4 i (Nat.zero_le i) h
  · exact fun i h => z5 i (Nat.zero_le i) h
  · exact fun i h => z6 i (Nat.zero_le i) h
def RootG (s : Nat) : Bool :=
  scr dom_156 goalM s pool6G xsM || cutHitH s (hk 0 xsM) xsM || found SS NN idx s xsM
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 4 3 = true := by decide +kernel
theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel
theorem noRunFull : ∀ s ≤ 6, RunD dom_156 goalM s xsM → False :=
  noRunFull_of_bar 4 pairsG (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) cutHitH_sound checked (by decide +kernel) rootChecked
theorem noCircuit : Lower dom_156 roots_156 goal_156 7 :=
  lower_of_noRunFull pairsG (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) proper_failG noRunFull (by omega)
end S_156
theorem low_156 : Lower dom_156 roots_156 goal_156 7 := S_156.noCircuit
def dom_157 : Nat := 0x33333333
def goal_157 : Nat := 0x22202000
def roots_157 : List Nat := [xs256.getD 0 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0]
theorem low_157 : Lower dom_157 roots_157 goal_157 5 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0x22222222, 12, 13)] (by decide +kernel) (by decide +kernel) low_65
def dom_158 : Nat := 0xaaaaaaaa
def goal_158 : Nat := 0xaaa8a800
def roots_158 : List Nat := [xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0]
theorem low_158 : Lower dom_158 roots_158 goal_158 5 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0x88888888, 9, 11)] (by decide +kernel) (by decide +kernel) low_65
def dom_159 : Nat := 0xf0f0f0f0
def goal_159 : Nat := 0xe0a0a000
def roots_159 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 3 0, xs256.getD 4 0]
theorem low_159 : Lower dom_159 roots_159 goal_159 5 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0xc0c0c0c0, 28, 30)] (by decide +kernel) (by decide +kernel) low_72
def dom_162 : Nat := 0xff000000ff
def goal_162 : Nat := 0xe800000000
def roots_162 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 5 0]
theorem low_162 : Lower dom_162 roots_162 goal_162 5 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0xff00000000, 3, 35)] (by decide +kernel) (by decide +kernel) low_81
def dom_166 : Nat := 0xcccc0000cccc
def goal_166 : Nat := 0xc8c800008800
def roots_166 : List Nat := [xs256.getD 0 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 5 0]
namespace S_166
def pairsG : List (Nat × Nat) := [(3,11),(3,35),(6,38),(7,15),(7,39),(10,11),(14,15),(14,46),(34,35),(34,38),(42,43),(42,46)]
def r1sG : List Nat := [3,3,6,7,7,10,14,14,34,34,42,42]
def r2sG : List Nat := [11,35,38,15,39,11,15,46,35,38,43,46]
def mpG : Nat := 0xfff
def pool6G : List Nat := [37396517620515]
def xsM : List Nat := roots_166.map (· &&& dom_166)
def goalM : Nat := goal_166 &&& dom_166
def NN : Nat → Nat
| _ => 0
def SS : Nat → Nat → List Nat
| _, _ => []
def SD (s j : Nat) : List (Nat × Nat × Nat) := (SS s j).map (fun w => (w, projBit r1sG w, projBit r2sG w))
theorem SD_eq (s j : Nat) : SD s j = (SS s j).map (fun w => (w, projBit r1sG w, projBit r2sG w)) := rfl
def HT : Nat → Nat → Nat
| _, _ => 0
def htAt (s i : Nat) : Nat := fld (HT s (i / 64)) 32 (i % 64)
def idxH (s h : Nat) : Nat := bsr (htAt s) h 2 0 (NN s)
def idx (s : Nat) (zs : List Nat) : Nat := idxH s (hk 0 zs)
def cutHitH (_ _ : Nat) (_ : List Nat) : Bool := false
theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_166 goalM u ys := by simp [cutHitH] at h
def Z (s : Nat) := bar dom_166 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH id 0 pool6G cutHitH s
private abbrev Zok (s lo hi : Nat) := ∀ i, lo ≤ i → i < hi → Z s i = true
theorem checked (s : Nat) (hs : s ≤ 3) : ∀ i < NN s, Z s i = true := by
  interval_cases s
  · exact fun _ h => by simp [NN] at h
  · exact fun _ h => by simp [NN] at h
  · exact fun _ h => by simp [NN] at h
  · exact fun _ h => by simp [NN] at h
def RootG (s : Nat) : Bool :=
  scr dom_166 goalM s pool6G xsM || cutHitH s (hk 0 xsM) xsM || found SS NN idx s xsM
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 1 3 = true := by decide +kernel
theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel
theorem noRunFull : ∀ s ≤ 3, RunD dom_166 goalM s xsM → False :=
  noRunFull_of_bar 4 pairsG (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) cutHitH_sound checked (by decide +kernel) rootChecked
theorem noCircuit : Lower dom_166 roots_166 goal_166 4 :=
  lower_of_noRunFull pairsG (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) proper_failG noRunFull (by omega)
end S_166
theorem low_166 : Lower dom_166 roots_166 goal_166 4 := S_166.noCircuit
def dom_167 : Nat := 0xf0f00000f0f0
def goal_167 : Nat := 0xe0e00000a000
def roots_167 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 3 0, xs256.getD 5 0]
namespace S_167
def pairsG : List (Nat × Nat) := [(5,13),(5,37),(6,38),(7,15),(7,39),(12,13),(14,15),(14,46),(36,37),(36,38),(44,45),(44,46)]
def r1sG : List Nat := [5,5,6,7,7,12,14,14,36,36,44,44]
def r2sG : List Nat := [13,37,38,15,39,13,15,46,37,38,45,46]
def mpG : Nat := 0xfff
def pool6G : List Nat := [39604130811173]
def xsM : List Nat := roots_167.map (· &&& dom_167)
def goalM : Nat := goal_167 &&& dom_167
def NN : Nat → Nat
| _ => 0
def SS : Nat → Nat → List Nat
| _, _ => []
def SD (s j : Nat) : List (Nat × Nat × Nat) := (SS s j).map (fun w => (w, projBit r1sG w, projBit r2sG w))
theorem SD_eq (s j : Nat) : SD s j = (SS s j).map (fun w => (w, projBit r1sG w, projBit r2sG w)) := rfl
def HT : Nat → Nat → Nat
| _, _ => 0
def htAt (s i : Nat) : Nat := fld (HT s (i / 64)) 32 (i % 64)
def idxH (s h : Nat) : Nat := bsr (htAt s) h 2 0 (NN s)
def idx (s : Nat) (zs : List Nat) : Nat := idxH s (hk 0 zs)
def cutHitH (_ _ : Nat) (_ : List Nat) : Bool := false
theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_167 goalM u ys := by simp [cutHitH] at h
def Z (s : Nat) := bar dom_167 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH id 0 pool6G cutHitH s
private abbrev Zok (s lo hi : Nat) := ∀ i, lo ≤ i → i < hi → Z s i = true
theorem checked (s : Nat) (hs : s ≤ 3) : ∀ i < NN s, Z s i = true := by
  interval_cases s
  · exact fun _ h => by simp [NN] at h
  · exact fun _ h => by simp [NN] at h
  · exact fun _ h => by simp [NN] at h
  · exact fun _ h => by simp [NN] at h
def RootG (s : Nat) : Bool :=
  scr dom_167 goalM s pool6G xsM || cutHitH s (hk 0 xsM) xsM || found SS NN idx s xsM
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 1 3 = true := by decide +kernel
theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel
theorem noRunFull : ∀ s ≤ 3, RunD dom_167 goalM s xsM → False :=
  noRunFull_of_bar 4 pairsG (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) cutHitH_sound checked (by decide +kernel) rootChecked
theorem noCircuit : Lower dom_167 roots_167 goal_167 4 :=
  lower_of_noRunFull pairsG (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) proper_failG noRunFull (by omega)
end S_167
theorem low_167 : Lower dom_167 roots_167 goal_167 4 := S_167.noCircuit
def dom_168 : Nat := 0xff000000ff00
def goal_168 : Nat := 0xe8000000a800
def roots_168 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 5 0]
theorem low_168 : Lower dom_168 roots_168 goal_168 5 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0xff0000000000, 14, 46)] (by decide +kernel) (by decide +kernel) low_90
def dom_172 : Nat := 0xcc00cc00cc00cc
def goal_172 : Nat := 0xc800c800880000
def roots_172 : List Nat := [xs256.getD 0 0, xs256.getD 2 0, xs256.getD 4 0, xs256.getD 5 0]
namespace S_172
def pairsG : List (Nat × Nat) := [(3,19),(3,35),(6,38),(7,23),(7,39),(18,19),(22,23),(22,54),(34,35),(34,38),(50,51),(50,54)]
def r1sG : List Nat := [3,3,6,7,7,18,22,22,34,34,50,50]
def r2sG : List Nat := [19,35,38,23,39,19,23,54,35,38,51,54]
def mpG : Nat := 0xfff
def pool6G : List Nat := [37396651840291]
def xsM : List Nat := roots_172.map (· &&& dom_172)
def goalM : Nat := goal_172 &&& dom_172
def NN : Nat → Nat
| _ => 0
def SS : Nat → Nat → List Nat
| _, _ => []
def SD (s j : Nat) : List (Nat × Nat × Nat) := (SS s j).map (fun w => (w, projBit r1sG w, projBit r2sG w))
theorem SD_eq (s j : Nat) : SD s j = (SS s j).map (fun w => (w, projBit r1sG w, projBit r2sG w)) := rfl
def HT : Nat → Nat → Nat
| _, _ => 0
def htAt (s i : Nat) : Nat := fld (HT s (i / 64)) 32 (i % 64)
def idxH (s h : Nat) : Nat := bsr (htAt s) h 2 0 (NN s)
def idx (s : Nat) (zs : List Nat) : Nat := idxH s (hk 0 zs)
def cutHitH (_ _ : Nat) (_ : List Nat) : Bool := false
theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_172 goalM u ys := by simp [cutHitH] at h
def Z (s : Nat) := bar dom_172 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH id 0 pool6G cutHitH s
private abbrev Zok (s lo hi : Nat) := ∀ i, lo ≤ i → i < hi → Z s i = true
theorem checked (s : Nat) (hs : s ≤ 3) : ∀ i < NN s, Z s i = true := by
  interval_cases s
  · exact fun _ h => by simp [NN] at h
  · exact fun _ h => by simp [NN] at h
  · exact fun _ h => by simp [NN] at h
  · exact fun _ h => by simp [NN] at h
def RootG (s : Nat) : Bool :=
  scr dom_172 goalM s pool6G xsM || cutHitH s (hk 0 xsM) xsM || found SS NN idx s xsM
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 1 3 = true := by decide +kernel
theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel
theorem noRunFull : ∀ s ≤ 3, RunD dom_172 goalM s xsM → False :=
  noRunFull_of_bar 4 pairsG (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) cutHitH_sound checked (by decide +kernel) rootChecked
theorem noCircuit : Lower dom_172 roots_172 goal_172 4 :=
  lower_of_noRunFull pairsG (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) proper_failG noRunFull (by omega)
end S_172
theorem low_172 : Lower dom_172 roots_172 goal_172 4 := S_172.noCircuit
def dom_173 : Nat := 0xf000f000f000f0
def goal_173 : Nat := 0xe000e000a00000
def roots_173 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 4 0, xs256.getD 5 0]
namespace S_173
def pairsG : List (Nat × Nat) := [(5,21),(5,37),(6,38),(7,23),(7,39),(20,21),(22,23),(22,54),(36,37),(36,38),(52,53),(52,54)]
def r1sG : List Nat := [5,5,6,7,7,20,22,22,36,36,52,52]
def r2sG : List Nat := [21,37,38,23,39,21,23,54,37,38,53,54]
def mpG : Nat := 0xfff
def pool6G : List Nat := [39604265030949]
def xsM : List Nat := roots_173.map (· &&& dom_173)
def goalM : Nat := goal_173 &&& dom_173
def NN : Nat → Nat
| _ => 0
def SS : Nat → Nat → List Nat
| _, _ => []
def SD (s j : Nat) : List (Nat × Nat × Nat) := (SS s j).map (fun w => (w, projBit r1sG w, projBit r2sG w))
theorem SD_eq (s j : Nat) : SD s j = (SS s j).map (fun w => (w, projBit r1sG w, projBit r2sG w)) := rfl
def HT : Nat → Nat → Nat
| _, _ => 0
def htAt (s i : Nat) : Nat := fld (HT s (i / 64)) 32 (i % 64)
def idxH (s h : Nat) : Nat := bsr (htAt s) h 2 0 (NN s)
def idx (s : Nat) (zs : List Nat) : Nat := idxH s (hk 0 zs)
def cutHitH (_ _ : Nat) (_ : List Nat) : Bool := false
theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_173 goalM u ys := by simp [cutHitH] at h
def Z (s : Nat) := bar dom_173 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH id 0 pool6G cutHitH s
private abbrev Zok (s lo hi : Nat) := ∀ i, lo ≤ i → i < hi → Z s i = true
theorem checked (s : Nat) (hs : s ≤ 3) : ∀ i < NN s, Z s i = true := by
  interval_cases s
  · exact fun _ h => by simp [NN] at h
  · exact fun _ h => by simp [NN] at h
  · exact fun _ h => by simp [NN] at h
  · exact fun _ h => by simp [NN] at h
def RootG (s : Nat) : Bool :=
  scr dom_173 goalM s pool6G xsM || cutHitH s (hk 0 xsM) xsM || found SS NN idx s xsM
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 1 3 = true := by decide +kernel
theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel
theorem noRunFull : ∀ s ≤ 3, RunD dom_173 goalM s xsM → False :=
  noRunFull_of_bar 4 pairsG (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) cutHitH_sound checked (by decide +kernel) rootChecked
theorem noCircuit : Lower dom_173 roots_173 goal_173 4 :=
  lower_of_noRunFull pairsG (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) proper_failG noRunFull (by omega)
end S_173
theorem low_173 : Lower dom_173 roots_173 goal_173 4 := S_173.noCircuit
def dom_174 : Nat := 0xff000000ff0000
def goal_174 : Nat := 0xe8000000a80000
def roots_174 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 5 0]
theorem low_174 : Lower dom_174 roots_174 goal_174 5 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0xff000000000000, 22, 54)] (by decide +kernel) (by decide +kernel) low_99
def dom_175 : Nat := 0xa0a0a0a0a0a0a0a
def goal_175 : Nat := 0xa0808080a080800
def roots_175 : List Nat := [xs256.getD 1 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0]
theorem low_175 : Lower dom_175 roots_175 goal_175 5 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0xa0a0a0a00000000, 3, 35)] (by decide +kernel) (by decide +kernel) low_61
def dom_176 : Nat := 0xc0c0c0c0c0c0c0c
def goal_176 : Nat := 0xc0808080c080800
def roots_176 : List Nat := [xs256.getD 0 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0]
theorem low_176 : Lower dom_176 roots_176 goal_176 5 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0xc0c0c0c00000000, 3, 35)] (by decide +kernel) (by decide +kernel) low_62
def dom_179 : Nat := 0x2222222222222222
def goal_179 : Nat := 0x2220202022202000
def roots_179 : List Nat := [xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0]
theorem low_179 : Lower dom_179 roots_179 goal_179 5 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0x2222222200000000, 5, 37)] (by decide +kernel) (by decide +kernel) low_65
def dom_180 : Nat := 0x3030303030303030
def goal_180 : Nat := 0x3020202020202000
def roots_180 : List Nat := [xs256.getD 0 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0]
namespace S_180
def pairsG : List (Nat × Nat) := [(5,13),(5,21),(5,37),(12,13),(20,21),(28,29),(28,60),(36,37),(44,45),(44,60),(52,53),(52,60)]
def r1sG : List Nat := [5,5,5,12,20,28,28,36,44,44,52,52]
def r2sG : List Nat := [13,21,37,13,21,29,60,37,45,60,53,60]
def mpG : Nat := 0xfff
def pool6G : List Nat := [30808676766989, 30808542553365, 39604367133989, 48400862811405]
def xsM : List Nat := roots_180.map (· &&& dom_180)
def goalM : Nat := goal_180 &&& dom_180
def NN : Nat → Nat
| 4 => 5
| 5 => 1
| _ => 0
def SS : Nat → Nat → List Nat
| 4, 0 => [0x2020202020202020,0x3000300030003000,0x3030000030300000,0x3030303000000000]
| 4, 1 => [0x30303030,0x2020202020202020,0x3000300030003000,0x3030000030300000]
| 4, 2 => [0x1010101010101010,0x3000300030003000,0x3030000030300000,0x3030303000000000]
| 4, 3 => [0x303000003030,0x2020202020202020,0x3000300030003000,0x3030303000000000]
| 4, 4 => [0x30003000300030,0x2020202020202020,0x3030000030300000,0x3030303000000000]
| 5, 0 => [0x2020202020202020,0x3000300030003000,0x3030000030300000,0x3030303000000000]
| _, _ => []
def SD (s j : Nat) : List (Nat × Nat × Nat) := (SS s j).map (fun w => (w, projBit r1sG w, projBit r2sG w))
theorem SD_eq (s j : Nat) : SD s j = (SS s j).map (fun w => (w, projBit r1sG w, projBit r2sG w)) := rfl
def HT : Nat → Nat → Nat
| 4, 0 => 0xe1fbf28ba961bf3d5f5edfac3be4d2de249482eb
| 5, 0 => 0x249482eb
| _, _ => 0
def htAt (s i : Nat) : Nat := fld (HT s (i / 64)) 32 (i % 64)
def idxH (s h : Nat) : Nat := bsr (htAt s) h 4 0 (NN s)
def idx (s : Nat) (zs : List Nat) : Nat := idxH s (hk 0 zs)
def cutHitH (_ _ : Nat) (_ : List Nat) : Bool := false
theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_180 goalM u ys := by simp [cutHitH] at h
def Z (s : Nat) := bar dom_180 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH id 0 pool6G cutHitH s
private abbrev Zok (s lo hi : Nat) := ∀ i, lo ≤ i → i < hi → Z s i = true
set_option maxHeartbeats 0 in
private theorem z4 : Zok 4 0 5 := span_ok (by decide +kernel : span (Z 4) 5 0 = true)
set_option maxHeartbeats 0 in
private theorem z5 : Zok 5 0 1 := span_ok (by decide +kernel : span (Z 5) 1 0 = true)
theorem checked (s : Nat) (hs : s ≤ 5) : ∀ i < NN s, Z s i = true := by
  interval_cases s
  · exact fun _ h => by simp [NN] at h
  · exact fun _ h => by simp [NN] at h
  · exact fun _ h => by simp [NN] at h
  · exact fun _ h => by simp [NN] at h
  · exact fun i h => z4 i (Nat.zero_le i) h
  · exact fun i h => z5 i (Nat.zero_le i) h
def RootG (s : Nat) : Bool :=
  scr dom_180 goalM s pool6G xsM || cutHitH s (hk 0 xsM) xsM || found SS NN idx s xsM
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 3 3 = true := by decide +kernel
theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel
theorem noRunFull : ∀ s ≤ 5, RunD dom_180 goalM s xsM → False :=
  noRunFull_of_bar 4 pairsG (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) cutHitH_sound checked (by decide +kernel) rootChecked
theorem noCircuit : Lower dom_180 roots_180 goal_180 6 :=
  lower_of_noRunFull pairsG (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) proper_failG noRunFull (by omega)
end S_180
theorem low_180 : Lower dom_180 roots_180 goal_180 6 := S_180.noCircuit
def dom_181 : Nat := 0x3300330033003300
def goal_181 : Nat := 0x3200200022002000
def roots_181 : List Nat := [xs256.getD 0 0, xs256.getD 2 0, xs256.getD 4 0, xs256.getD 5 0]
theorem low_181 : Lower dom_181 roots_181 goal_181 5 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0x3300330000000000, 28, 60)] (by decide +kernel) (by decide +kernel) low_117
def dom_182 : Nat := 0x3333000033330000
def goal_182 : Nat := 0x3220000022200000
def roots_182 : List Nat := [xs256.getD 0 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 5 0]
theorem low_182 : Lower dom_182 roots_182 goal_182 5 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0x3333000000000000, 28, 60)] (by decide +kernel) (by decide +kernel) low_118
def dom_183 : Nat := 0x3333333300000000
def goal_183 : Nat := 0x3220202000000000
def roots_183 : List Nat := [xs256.getD 0 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0]
theorem low_183 : Lower dom_183 roots_183 goal_183 5 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0x3333000000000000, 41, 57)] (by decide +kernel) (by decide +kernel) low_118
def dom_185 : Nat := 0x5050505050505050
def goal_185 : Nat := 0x5040404040000000
def roots_185 : List Nat := [xs256.getD 1 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0]
theorem low_185 : Lower dom_185 roots_185 goal_185 5 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0x5050000050500000, 14, 30)] (by decide +kernel) (by decide +kernel) low_124
def dom_186 : Nat := 0x5500550055005500
def goal_186 : Nat := 0x5400400044000000
def roots_186 : List Nat := [xs256.getD 1 0, xs256.getD 2 0, xs256.getD 4 0, xs256.getD 5 0]
theorem low_186 : Lower dom_186 roots_186 goal_186 5 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0x5500550000000000, 14, 46)] (by decide +kernel) (by decide +kernel) low_127
def dom_187 : Nat := 0x5555000055550000
def goal_187 : Nat := 0x5440000044000000
def roots_187 : List Nat := [xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 5 0]
theorem low_187 : Lower dom_187 roots_187 goal_187 5 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0x5555000000000000, 22, 54)] (by decide +kernel) (by decide +kernel) low_128
def dom_188 : Nat := 0x5555555500000000
def goal_188 : Nat := 0x5440404000000000
def roots_188 : List Nat := [xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0]
theorem low_188 : Lower dom_188 roots_188 goal_188 5 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0x5555000000000000, 42, 58)] (by decide +kernel) (by decide +kernel) low_128
def dom_190 : Nat := 0xc0c0c0c0c0c0c0c0
def goal_190 : Nat := 0xc0c0c0c0c0808000
def roots_190 : List Nat := [xs256.getD 0 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0]
theorem low_190 : Lower dom_190 roots_190 goal_190 5 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0xc0c0c0c000000000, 6, 38)] (by decide +kernel) (by decide +kernel) low_72
def dom_194 : Nat := 0xf000f000f000f000
def goal_194 : Nat := 0xf000e000e000a000
def roots_194 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 4 0, xs256.getD 5 0]
theorem low_194 : Lower dom_194 roots_194 goal_194 5 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0xa000a000a000a000, 12, 13)] (by decide +kernel) (by decide +kernel) low_123
def dom_195 : Nat := 0xf0f00000f0f00000
def goal_195 : Nat := 0xf0e00000e0a00000
def roots_195 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 3 0, xs256.getD 5 0]
theorem low_195 : Lower dom_195 roots_195 goal_195 5 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0xa0a00000a0a00000, 20, 21)] (by decide +kernel) (by decide +kernel) low_124
def dom_198 : Nat := 0xff00ff0000000000
def goal_198 : Nat := 0xfe00e80000000000
def roots_198 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 4 0]
namespace S_198
def pairsG : List (Nat × Nat) := [(41,43),(41,45),(41,57),(42,43),(42,46),(42,58),(44,45),(44,46),(44,60),(56,57),(56,58),(56,60)]
def r1sG : List Nat := [41,41,41,42,42,42,44,44,44,56,56,56]
def r2sG : List Nat := [43,45,57,43,46,58,45,46,60,57,58,60]
def mpG : Nat := 0xfff
def pool6G : List Nat := [46356323249451, 46356525365547, 48555548752173, 48559843719726]
def xsM : List Nat := roots_198.map (· &&& dom_198)
def goalM : Nat := goal_198 &&& dom_198
def NN : Nat → Nat
| 3 => 4
| 4 => 18
| 5 => 11
| 6 => 1
| _ => 0
def HT : Nat → Nat → Nat
| 3, 0 => 0xfb42c7ca793ee57a2c6476940e4f75e9
| 4, 0 => 0xd3587edad039d55ecbf6f2afbe17fc5cb5802cf4a595b6c7963ac8a78adc0e5d867e0ff4832e1a8857d7bffc53288ccb4dfad4ff4383a6762a660aca1261f7ac0c510a1f033e23bf
| 5, 0 => 0xf316577bede89fafba931c86afe2fd1b952954b1819a91417b89a3b46225065041ce2e0d3780e7b928d28183
| 6, 0 => 0x41ce2e0d
| _, _ => 0
def dictB : Nat → Nat
| 0 => 0xf000f00000000000000ff000000000055005500000000003300330000000000aa00aa0000000000ff00cc0000000000f000f00000000000ff00000000000000fc00fc0000000000ee00ee0000000000ff00f00000000000ff00aa0000000000fa00fa0000000000cc00cc0000000000
| _ => 0
def stateB : Nat → Nat → Nat
| 3, 0 => 0x38594827446514432104
| 4, 0 => 0x827095079ac4267405867495070bc4069ad4261705060bd4651095865795009dc4361095365095617405657495387095327095067ba4
| 5, 0 => 0x6170956570953670950679a40670b48670952670950709c40670940609d4674095
| 6, 0 => 0x67094
| _, _ => 0
def stateW : Nat → Nat
| 3 => 20
| 4 => 24
| 5 => 24
| 6 => 20
| _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 32)) 64 (i % 32)
def dictP1B : Nat → Nat
| 0 => 0xe3f1ffff8fc7007e381c0e001f803ffc0e071c7038
| _ => 0
def dictP2B : Nat → Nat
| 0 => 0x62d0dbdb0b4624ffbd9d2f24dfb6ffff6f6fbdf4b9
| _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 64)) 12 (i % 64)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 64)) 12 (i % 64)
def wireDAt (i : Nat) : Nat × Nat × Nat := if i < 14 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool := (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 14 0 = true := by decide +kernel
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 14 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt; split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h; simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 14 then wireAt i else 0
def stateWiresD : Nat → Nat → List (Nat × Nat × Nat)
  | 0, _ => []
  | n + 1, ids => wireDAt (fld ids 4 0) :: stateWiresD n (ids >>> 4)
def stateWiresS : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireSAt (fld ids 4 0) :: stateWiresS n (ids >>> 4)
def SD (s j : Nat) : List (Nat × Nat × Nat) :=
  let packed := fld (stateB s (j / 64)) (stateW s) (j % 64)
  stateWiresD (packed &&& 15) (packed >>> 4)
def SS (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 64)) (stateW s) (j % 64)
  stateWiresS (packed &&& 15) (packed >>> 4)
theorem stateWiresD_eq (n ids : Nat) :
    stateWiresD n ids = (stateWiresS n ids).map (fun w => (w, projBit r1sG w, projBit r2sG w)) := by
  induction n generalizing ids with
  | zero => rfl
  | succ n ih => simp [stateWiresD, stateWiresS, wireSAt, wireDAt_eq, ih]
theorem SD_eq (s j : Nat) :
    SD s j = (SS s j).map (fun w => (w, projBit r1sG w, projBit r2sG w)) := stateWiresD_eq _ _
def htAt (s i : Nat) : Nat := fld (HT s (i / 64)) 32 (i % 64)
def idxH (s h : Nat) : Nat := bsr (htAt s) h 6 0 (NN s)
def idx (s : Nat) (zs : List Nat) : Nat := idxH s (hk 0 zs)
def hintDict : Nat → Nat
| 0 => 0xc9
| _ => 0
def hintAt (i : Nat) : Nat := fld (hintDict (i / 64)) 2 (i % 64)
def CM : Nat → Nat
| 4 => 16
| 5 => 12
| _ => 0
def CV : Nat → Nat → Nat
| 4, 0 => 0x4804828b
| 5, 0 => 0x1608b0
| _, _ => 0
def cvAt (s i : Nat) : Nat := fld (CV s (i / 1024)) 2 (i % 1024)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
| 0 => checkCutEntry dom_127 roots_127 4 s ws hint
| 1 => checkCutEntry dom_117 roots_117 4 s ws hint
| 2 => checkCutEntry dom_105 roots_105 4 s ws hint
| 3 => checkCutEntry dom_90 roots_90 4 s ws hint
| _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let m := CM s
  if m == 0 then false else
  checkCutByIdx s ws (hintAt (cvAt s (h % m))) ||
  checkCutByIdx s ws (hintAt (cvAt s ((((h ^^^ (h >>> 16)) * 2654435761) >>> 8) % m))) ||
  checkCutByIdx s ws (hintAt (cvAt s ((((h ^^^ (h >>> 13)) * 2246822519) >>> 8) % m)))
theorem checkCutByIdx_sound {u ys hint} (hc : checkCutByIdx u ys hint = true) : ¬ RunD dom_198 goalM u ys := by
  unfold checkCutByIdx at hc; split at hc
  · exact cutOK low_127 hc
  · exact cutOK low_117 hc
  · exact cutOK low_105 hc
  · exact cutOK low_90 hc
  · contradiction
theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_198 goalM u ys := by
  unfold cutHitH at h; dsimp only at h; split at h
  · contradiction
  · simp only [Bool.or_eq_true] at h
    rcases h with (h | h) | h <;> exact checkCutByIdx_sound h
def Z (s : Nat) := bar dom_198 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH id 0 pool6G cutHitH s
private abbrev Zok (s lo hi : Nat) := ∀ i, lo ≤ i → i < hi → Z s i = true
set_option maxHeartbeats 0 in
private theorem z3 : Zok 3 0 4 := span_ok (by decide +kernel : span (Z 3) 4 0 = true)
set_option maxHeartbeats 0 in
private theorem z4 : Zok 4 0 18 := span_ok (by decide +kernel : span (Z 4) 18 0 = true)
set_option maxHeartbeats 0 in
private theorem z5 : Zok 5 0 11 := span_ok (by decide +kernel : span (Z 5) 11 0 = true)
set_option maxHeartbeats 0 in
private theorem z6 : Zok 6 0 1 := span_ok (by decide +kernel : span (Z 6) 1 0 = true)
theorem checked (s : Nat) (hs : s ≤ 6) : ∀ i < NN s, Z s i = true := by
  interval_cases s
  · exact fun _ h => by simp [NN] at h
  · exact fun _ h => by simp [NN] at h
  · exact fun _ h => by simp [NN] at h
  · exact fun i h => z3 i (Nat.zero_le i) h
  · exact fun i h => z4 i (Nat.zero_le i) h
  · exact fun i h => z5 i (Nat.zero_le i) h
  · exact fun i h => z6 i (Nat.zero_le i) h
def RootG (s : Nat) : Bool :=
  scr dom_198 goalM s pool6G xsM || cutHitH s (hk 0 xsM) xsM || found SS NN idx s xsM
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 4 3 = true := by decide +kernel
theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel
theorem noRunFull : ∀ s ≤ 6, RunD dom_198 goalM s xsM → False :=
  noRunFull_of_bar 4 pairsG (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) cutHitH_sound checked (by decide +kernel) rootChecked
theorem noCircuit : Lower dom_198 roots_198 goal_198 7 :=
  lower_of_noRunFull pairsG (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) proper_failG noRunFull (by omega)
end S_198
theorem low_198 : Lower dom_198 roots_198 goal_198 7 := S_198.noCircuit
def dom_199 : Nat := 0xffff000000000000
def goal_199 : Nat := 0xfee8000000000000
def roots_199 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0]
namespace S_199
def pairsG : List (Nat × Nat) := [(49,51),(49,53),(49,57),(50,51),(50,54),(50,58),(52,53),(52,54),(52,60),(56,57),(56,58),(56,60)]
def r1sG : List Nat := [49,49,49,50,50,50,52,52,52,56,56,56]
def r2sG : List Nat := [51,53,57,51,54,58,53,54,60,57,58,60]
def mpG : Nat := 0xfff
def pool6G : List Nat := [55186910754099, 55186978126131, 57386001512757, 57390296480310]
def xsM : List Nat := roots_199.map (· &&& dom_199)
def goalM : Nat := goal_199 &&& dom_199
def NN : Nat → Nat
| 3 => 4
| 4 => 18
| 5 => 11
| 6 => 1
| _ => 0
def HT : Nat → Nat → Nat
| 3, 0 => 0xfdeaa0baa246c3ca2bf68fc726f2950c
| 4, 0 => 0xe27ba65fdf559624d7054776bbf91622b973b20db149a717a6493d129b9c40ae925630098d52354e8ab96ad188ae2adf4d557b793f626e772e7f989a23d29c36179cf3120402599d
| 5, 0 => 0xd86075d9cffc9fecc4d1ea3184d5305c843a3e9560ddbe935db7ae5847c6446436e36e872c367223132906c8
| 6, 0 => 0xd86075d9
| _, _ => 0
def dictB : Nat → Nat
| 0 => 0xf0f00000000000000ff00000000000055550000000000003333000000000000cccc000000000000ff00000000000000fafa000000000000fff0000000000000fcfc000000000000aaaa000000000000ffcc000000000000ffaa000000000000f0f0000000000000eeee000000000000
| _ => 0
def stateB : Nat → Nat → Nat
| 3, 0 => 0x62794857046354432104
| 4, 0 => 0x381045385145631945851045687945287195094dc4084ad4685945281095014ac4321945871095089bd4019bc4081ba4621945857945
| 5, 0 => 0x819440819b42819458719453819458109458519450894d40194c40814a4681945
| 6, 0 => 0x81944
| _, _ => 0
def stateW : Nat → Nat
| 3 => 20
| 4 => 24
| 5 => 24
| 6 => 20
| _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 32)) 64 (i % 32)
def dictP1B : Nat → Nat
| 0 => 0xe3f1ffff8fc7038e001c7fc01f8007e38e071c003f
| _ => 0
def dictP2B : Nat → Nat
| 0 => 0x62d0dbdb0b464b9f24bdfff6dfb24ffbdf6f9d26ff
| _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 64)) 12 (i % 64)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 64)) 12 (i % 64)
def wireDAt (i : Nat) : Nat × Nat × Nat := if i < 14 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool := (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 14 0 = true := by decide +kernel
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 14 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt; split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h; simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 14 then wireAt i else 0
def stateWiresD : Nat → Nat → List (Nat × Nat × Nat)
  | 0, _ => []
  | n + 1, ids => wireDAt (fld ids 4 0) :: stateWiresD n (ids >>> 4)
def stateWiresS : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireSAt (fld ids 4 0) :: stateWiresS n (ids >>> 4)
def SD (s j : Nat) : List (Nat × Nat × Nat) :=
  let packed := fld (stateB s (j / 64)) (stateW s) (j % 64)
  stateWiresD (packed &&& 15) (packed >>> 4)
def SS (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 64)) (stateW s) (j % 64)
  stateWiresS (packed &&& 15) (packed >>> 4)
theorem stateWiresD_eq (n ids : Nat) :
    stateWiresD n ids = (stateWiresS n ids).map (fun w => (w, projBit r1sG w, projBit r2sG w)) := by
  induction n generalizing ids with
  | zero => rfl
  | succ n ih => simp [stateWiresD, stateWiresS, wireSAt, wireDAt_eq, ih]
theorem SD_eq (s j : Nat) :
    SD s j = (SS s j).map (fun w => (w, projBit r1sG w, projBit r2sG w)) := stateWiresD_eq _ _
def htAt (s i : Nat) : Nat := fld (HT s (i / 64)) 32 (i % 64)
def idxH (s h : Nat) : Nat := bsr (htAt s) h 6 0 (NN s)
def idx (s : Nat) (zs : List Nat) : Nat := idxH s (hk 0 zs)
def hintDict : Nat → Nat
| 0 => 0xb4
| _ => 0
def hintAt (i : Nat) : Nat := fld (hintDict (i / 64)) 2 (i % 64)
def CM : Nat → Nat
| 4 => 16
| 5 => 12
| _ => 0
def CV : Nat → Nat → Nat
| 4, 0 => 0x18d70
| 5, 0 => 0x710c18
| _, _ => 0
def cvAt (s i : Nat) : Nat := fld (CV s (i / 1024)) 2 (i % 1024)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
| 0 => checkCutEntry dom_128 roots_128 4 s ws hint
| 1 => checkCutEntry dom_118 roots_118 4 s ws hint
| 2 => checkCutEntry dom_106 roots_106 4 s ws hint
| 3 => checkCutEntry dom_99 roots_99 4 s ws hint
| _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let m := CM s
  if m == 0 then false else
  checkCutByIdx s ws (hintAt (cvAt s (h % m))) ||
  checkCutByIdx s ws (hintAt (cvAt s ((((h ^^^ (h >>> 16)) * 2654435761) >>> 8) % m))) ||
  checkCutByIdx s ws (hintAt (cvAt s ((((h ^^^ (h >>> 13)) * 2246822519) >>> 8) % m)))
theorem checkCutByIdx_sound {u ys hint} (hc : checkCutByIdx u ys hint = true) : ¬ RunD dom_199 goalM u ys := by
  unfold checkCutByIdx at hc; split at hc
  · exact cutOK low_128 hc
  · exact cutOK low_118 hc
  · exact cutOK low_106 hc
  · exact cutOK low_99 hc
  · contradiction
theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_199 goalM u ys := by
  unfold cutHitH at h; dsimp only at h; split at h
  · contradiction
  · simp only [Bool.or_eq_true] at h
    rcases h with (h | h) | h <;> exact checkCutByIdx_sound h
def Z (s : Nat) := bar dom_199 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH id 0 pool6G cutHitH s
private abbrev Zok (s lo hi : Nat) := ∀ i, lo ≤ i → i < hi → Z s i = true
set_option maxHeartbeats 0 in
private theorem z3 : Zok 3 0 4 := span_ok (by decide +kernel : span (Z 3) 4 0 = true)
set_option maxHeartbeats 0 in
private theorem z4 : Zok 4 0 18 := span_ok (by decide +kernel : span (Z 4) 18 0 = true)
set_option maxHeartbeats 0 in
private theorem z5 : Zok 5 0 11 := span_ok (by decide +kernel : span (Z 5) 11 0 = true)
set_option maxHeartbeats 0 in
private theorem z6 : Zok 6 0 1 := span_ok (by decide +kernel : span (Z 6) 1 0 = true)
theorem checked (s : Nat) (hs : s ≤ 6) : ∀ i < NN s, Z s i = true := by
  interval_cases s
  · exact fun _ h => by simp [NN] at h
  · exact fun _ h => by simp [NN] at h
  · exact fun _ h => by simp [NN] at h
  · exact fun i h => z3 i (Nat.zero_le i) h
  · exact fun i h => z4 i (Nat.zero_le i) h
  · exact fun i h => z5 i (Nat.zero_le i) h
  · exact fun i h => z6 i (Nat.zero_le i) h
def RootG (s : Nat) : Bool :=
  scr dom_199 goalM s pool6G xsM || cutHitH s (hk 0 xsM) xsM || found SS NN idx s xsM
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 4 3 = true := by decide +kernel
theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel
theorem noRunFull : ∀ s ≤ 6, RunD dom_199 goalM s xsM → False :=
  noRunFull_of_bar 4 pairsG (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) cutHitH_sound checked (by decide +kernel) rootChecked
theorem noCircuit : Lower dom_199 roots_199 goal_199 7 :=
  lower_of_noRunFull pairsG (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) proper_failG noRunFull (by omega)
end S_199
theorem low_199 : Lower dom_199 roots_199 goal_199 7 := S_199.noCircuit
def dom_200 : Nat := 0xffffffff
def goal_200 : Nat := 0xeea8a800
def roots_200 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0]
theorem low_200 : Lower dom_200 roots_200 goal_200 8 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0xf0f0f0f0, 9, 13)] (by decide +kernel) (by decide +kernel) low_156
def dom_201 : Nat := 0xffff0000ffff
def goal_201 : Nat := 0xe8e80000a800
def roots_201 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 5 0]
namespace S_201
def pairsG : List (Nat × Nat) := [(3,11),(3,35),(5,13),(5,37),(6,38),(7,15),(7,39),(9,11),(9,13),(10,11),(12,13),(14,15),(14,46),(33,35),(33,37),(34,35),(34,38),(36,37),(36,38),(41,43),(41,45),(42,43),(42,46),(44,45),(44,46)]
def r1sG : List Nat := [3,3,5,5,6,7,7,9,9,10,12,14,14,33,33,34,34,36,36,41,41,42,42,44,44]
def r2sG : List Nat := [11,35,13,37,38,15,39,11,13,11,13,15,46,35,37,35,38,37,38,43,45,43,46,45,46]
def mpG : Nat := 0x1ffffff
def pool6G : List Nat := [37396517620515]
def xsM : List Nat := roots_201.map (· &&& dom_201)
def goalM : Nat := goal_201 &&& dom_201
def NN : Nat → Nat
| 5 => 4
| 6 => 1
| _ => 0
def SS : Nat → Nat → List Nat
| 5, 0 => [0xf0f00000f0f,0xaaaa0000aaaa,0xcccc0000cccc,0xff000000ff00,0xffff00000000]
| 5, 1 => [0x555500005555,0xcccc0000cccc,0xf0f00000f0f0,0xff000000ff00,0xffff00000000]
| 5, 2 => [0x333300003333,0xaaaa0000aaaa,0xf0f00000f0f0,0xff000000ff00,0xffff00000000]
| 5, 3 => [0x888800008888,0xaaaa0000aaaa,0xcccc0000cccc,0xf0f00000f0f0,0xff000000ff00,0xffff00000000]
| 6, 0 => [0xaaaa0000aaaa,0xcccc0000cccc,0xf0f00000f0f0,0xff000000ff00,0xffff00000000]
| _, _ => []
def SD (s j : Nat) : List (Nat × Nat × Nat) := (SS s j).map (fun w => (w, projBit r1sG w, projBit r2sG w))
theorem SD_eq (s j : Nat) : SD s j = (SS s j).map (fun w => (w, projBit r1sG w, projBit r2sG w)) := rfl
def HT : Nat → Nat → Nat
| 5, 0 => 0xd8a49cbcb516b4f79c80e8fc604d81f9
| 6, 0 => 0x97976643
| _, _ => 0
def htAt (s i : Nat) : Nat := fld (HT s (i / 64)) 32 (i % 64)
def idxH (s h : Nat) : Nat := bsr (htAt s) h 4 0 (NN s)
def idx (s : Nat) (zs : List Nat) : Nat := idxH s (hk 0 zs)
def hintDict : Nat → Nat
| 0 => 0xe1
| _ => 0
def hintAt (i : Nat) : Nat := fld (hintDict (i / 64)) 2 (i % 64)
def CM : Nat → Nat
| 4 => 2
| 5 => 18
| _ => 0
def CV : Nat → Nat → Nat
| 4, 0 => 0x0
| 5, 0 => 0x48a240257
| _, _ => 0
def cvAt (s i : Nat) : Nat := fld (CV s (i / 1024)) 2 (i % 1024)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
| 0 => checkCutEntry dom_168 roots_168 5 s ws hint
| 1 => checkCutEntry dom_167 roots_167 4 s ws hint
| 2 => checkCutEntry dom_90 roots_90 4 s ws hint
| 3 => checkCutEntry dom_162 roots_162 5 s ws hint
| _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let m := CM s
  if m == 0 then false else
  checkCutByIdx s ws (hintAt (cvAt s (h % m))) ||
  checkCutByIdx s ws (hintAt (cvAt s ((((h ^^^ (h >>> 16)) * 2654435761) >>> 8) % m))) ||
  checkCutByIdx s ws (hintAt (cvAt s ((((h ^^^ (h >>> 13)) * 2246822519) >>> 8) % m)))
theorem checkCutByIdx_sound {u ys hint} (hc : checkCutByIdx u ys hint = true) : ¬ RunD dom_201 goalM u ys := by
  unfold checkCutByIdx at hc; split at hc
  · exact cutOK low_168 hc
  · exact cutOK low_167 hc
  · exact cutOK low_90 hc
  · exact cutOK low_162 hc
  · contradiction
theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_201 goalM u ys := by
  unfold cutHitH at h; dsimp only at h; split at h
  · contradiction
  · simp only [Bool.or_eq_true] at h
    rcases h with (h | h) | h <;> exact checkCutByIdx_sound h
def Z (s : Nat) := bar dom_201 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH id 0 pool6G cutHitH s
private abbrev Zok (s lo hi : Nat) := ∀ i, lo ≤ i → i < hi → Z s i = true
set_option maxHeartbeats 0 in
private theorem z5 : Zok 5 0 4 := span_ok (by decide +kernel : span (Z 5) 4 0 = true)
set_option maxHeartbeats 0 in
private theorem z6 : Zok 6 0 1 := span_ok (by decide +kernel : span (Z 6) 1 0 = true)
theorem checked (s : Nat) (hs : s ≤ 6) : ∀ i < NN s, Z s i = true := by
  interval_cases s
  · exact fun _ h => by simp [NN] at h
  · exact fun _ h => by simp [NN] at h
  · exact fun _ h => by simp [NN] at h
  · exact fun _ h => by simp [NN] at h
  · exact fun _ h => by simp [NN] at h
  · exact fun i h => z5 i (Nat.zero_le i) h
  · exact fun i h => z6 i (Nat.zero_le i) h
def RootG (s : Nat) : Bool :=
  scr dom_201 goalM s pool6G xsM || cutHitH s (hk 0 xsM) xsM || found SS NN idx s xsM
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 3 4 = true := by decide +kernel
theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel
theorem noRunFull : ∀ s ≤ 6, RunD dom_201 goalM s xsM → False :=
  noRunFull_of_bar 5 pairsG (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) cutHitH_sound checked (by decide +kernel) rootChecked
theorem noCircuit : Lower dom_201 roots_201 goal_201 7 :=
  lower_of_noRunFull pairsG (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) proper_failG noRunFull (by omega)
end S_201
theorem low_201 : Lower dom_201 roots_201 goal_201 7 := S_201.noCircuit
def dom_202 : Nat := 0xff00ff00ff00ff
def goal_202 : Nat := 0xe800e800a80000
def roots_202 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 4 0, xs256.getD 5 0]
namespace S_202
def pairsG : List (Nat × Nat) := [(3,19),(3,35),(5,21),(5,37),(6,38),(7,23),(7,39),(17,19),(17,21),(18,19),(20,21),(22,23),(22,54),(33,35),(33,37),(34,35),(34,38),(36,37),(36,38),(49,51),(49,53),(50,51),(50,54),(52,53),(52,54)]
def r1sG : List Nat := [3,3,5,5,6,7,7,17,17,18,20,22,22,33,33,34,34,36,36,49,49,50,50,52,52]
def r2sG : List Nat := [19,35,21,37,38,23,39,19,21,19,21,23,54,35,37,35,38,37,38,51,53,51,54,53,54]
def mpG : Nat := 0x1ffffff
def pool6G : List Nat := [37396651840291]
def xsM : List Nat := roots_202.map (· &&& dom_202)
def goalM : Nat := goal_202 &&& dom_202
def NN : Nat → Nat
| 5 => 4
| 6 => 1
| _ => 0
def SS : Nat → Nat → List Nat
| 5, 0 => [0x55005500550055,0xcc00cc00cc00cc,0xf000f000f000f0,0xff000000ff0000,0xff00ff00000000]
| 5, 1 => [0x88008800880088,0xaa00aa00aa00aa,0xcc00cc00cc00cc,0xf000f000f000f0,0xff000000ff0000,0xff00ff00000000]
| 5, 2 => [0x33003300330033,0xaa00aa00aa00aa,0xf000f000f000f0,0xff000000ff0000,0xff00ff00000000]
| 5, 3 => [0xf000f000f000f,0xaa00aa00aa00aa,0xcc00cc00cc00cc,0xff000000ff0000,0xff00ff00000000]
| 6, 0 => [0xaa00aa00aa00aa,0xcc00cc00cc00cc,0xf000f000f000f0,0xff000000ff0000,0xff00ff00000000]
| _, _ => []
def SD (s j : Nat) : List (Nat × Nat × Nat) := (SS s j).map (fun w => (w, projBit r1sG w, projBit r2sG w))
theorem SD_eq (s j : Nat) : SD s j = (SS s j).map (fun w => (w, projBit r1sG w, projBit r2sG w)) := rfl
def HT : Nat → Nat → Nat
| 5, 0 => 0xfb639711d497ddc7909bc3fe287a5545
| 6, 0 => 0xfeadc637
| _, _ => 0
def htAt (s i : Nat) : Nat := fld (HT s (i / 64)) 32 (i % 64)
def idxH (s h : Nat) : Nat := bsr (htAt s) h 4 0 (NN s)
def idx (s : Nat) (zs : List Nat) : Nat := idxH s (hk 0 zs)
def hintDict : Nat → Nat
| 0 => 0xc9
| _ => 0
def hintAt (i : Nat) : Nat := fld (hintDict (i / 64)) 2 (i % 64)
def CM : Nat → Nat
| 4 => 2
| 5 => 18
| _ => 0
def CV : Nat → Nat → Nat
| 4, 0 => 0x0
| 5, 0 => 0x5a44c20a0
| _, _ => 0
def cvAt (s i : Nat) : Nat := fld (CV s (i / 1024)) 2 (i % 1024)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
| 0 => checkCutEntry dom_174 roots_174 5 s ws hint
| 1 => checkCutEntry dom_173 roots_173 4 s ws hint
| 2 => checkCutEntry dom_99 roots_99 4 s ws hint
| 3 => checkCutEntry dom_162 roots_162 5 s ws hint
| _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let m := CM s
  if m == 0 then false else
  checkCutByIdx s ws (hintAt (cvAt s (h % m))) ||
  checkCutByIdx s ws (hintAt (cvAt s ((((h ^^^ (h >>> 16)) * 2654435761) >>> 8) % m))) ||
  checkCutByIdx s ws (hintAt (cvAt s ((((h ^^^ (h >>> 13)) * 2246822519) >>> 8) % m)))
theorem checkCutByIdx_sound {u ys hint} (hc : checkCutByIdx u ys hint = true) : ¬ RunD dom_202 goalM u ys := by
  unfold checkCutByIdx at hc; split at hc
  · exact cutOK low_174 hc
  · exact cutOK low_173 hc
  · exact cutOK low_99 hc
  · exact cutOK low_162 hc
  · contradiction
theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_202 goalM u ys := by
  unfold cutHitH at h; dsimp only at h; split at h
  · contradiction
  · simp only [Bool.or_eq_true] at h
    rcases h with (h | h) | h <;> exact checkCutByIdx_sound h
def Z (s : Nat) := bar dom_202 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH id 0 pool6G cutHitH s
private abbrev Zok (s lo hi : Nat) := ∀ i, lo ≤ i → i < hi → Z s i = true
set_option maxHeartbeats 0 in
private theorem z5 : Zok 5 0 4 := span_ok (by decide +kernel : span (Z 5) 4 0 = true)
set_option maxHeartbeats 0 in
private theorem z6 : Zok 6 0 1 := span_ok (by decide +kernel : span (Z 6) 1 0 = true)
theorem checked (s : Nat) (hs : s ≤ 6) : ∀ i < NN s, Z s i = true := by
  interval_cases s
  · exact fun _ h => by simp [NN] at h
  · exact fun _ h => by simp [NN] at h
  · exact fun _ h => by simp [NN] at h
  · exact fun _ h => by simp [NN] at h
  · exact fun _ h => by simp [NN] at h
  · exact fun i h => z5 i (Nat.zero_le i) h
  · exact fun i h => z6 i (Nat.zero_le i) h
def RootG (s : Nat) : Bool :=
  scr dom_202 goalM s pool6G xsM || cutHitH s (hk 0 xsM) xsM || found SS NN idx s xsM
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 3 4 = true := by decide +kernel
theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel
theorem noRunFull : ∀ s ≤ 6, RunD dom_202 goalM s xsM → False :=
  noRunFull_of_bar 5 pairsG (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) cutHitH_sound checked (by decide +kernel) rootChecked
theorem noCircuit : Lower dom_202 roots_202 goal_202 7 :=
  lower_of_noRunFull pairsG (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) proper_failG noRunFull (by omega)
end S_202
theorem low_202 : Lower dom_202 roots_202 goal_202 7 := S_202.noCircuit
def dom_203 : Nat := 0xf0f0f0f0f0f0f0f
def goal_203 : Nat := 0xe0808080e080800
def roots_203 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0]
theorem low_203 : Lower dom_203 roots_203 goal_203 8 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0xf0f0f0f00000000, 3, 35)] (by decide +kernel) (by decide +kernel) low_156
def dom_204 : Nat := 0x3333333333333333
def goal_204 : Nat := 0x3220202022202000
def roots_204 : List Nat := [xs256.getD 0 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0]
namespace S_204
def pairsG : List (Nat × Nat) := [(5,13),(5,21),(5,37),(9,13),(9,25),(12,13),(17,21),(17,25),(20,21),(24,25),(28,29),(28,60),(33,37),(36,37),(41,45),(41,57),(44,45),(44,60),(49,53),(49,57),(52,53),(52,60),(56,57),(56,60)]
def r1sG : List Nat := [5,5,5,9,9,12,17,17,20,24,28,28,33,36,41,41,44,44,49,49,52,52,56,56]
def r2sG : List Nat := [13,21,37,13,25,13,21,25,21,25,29,60,37,37,45,57,45,60,53,57,53,60,57,60]
def mpG : Nat := 0xffffff
def pool6G : List Nat := [39604367133989, 9917366342925, 39604367136037]
def xsM : List Nat := roots_204.map (· &&& dom_204)
def goalM : Nat := goal_204 &&& dom_204
def NN : Nat → Nat
| 5 => 3
| 6 => 7
| 7 => 1
| _ => 0
def SS : Nat → Nat → List Nat
| 5, 0 => [0x33003300330033,0x1111111111111111,0x3030303030303030,0x3333000033330000,0x3333333300000000]
| 5, 1 => [0x333300003333,0x1111111111111111,0x3030303030303030,0x3300330033003300,0x3333333300000000]
| 5, 2 => [0x333300003333,0x33003300330033,0x2222222222222222,0x3030303030303030,0x3333333300000000]
| 6, 0 => [0x1111111111111111,0x3030303030303030,0x3300330033003300,0x3333000033330000,0x3333333300000000]
| 6, 1 => [0x2222222222222222,0x3030303030303030,0x3300000033000000,0x3300330033003300,0x3333000033330000,0x3333333300000000]
| 6, 2 => [0x2200220022002200,0x2222222222222222,0x3030303030303030,0x3300330033003300,0x3333000033330000,0x3333333300000000]
| 6, 3 => [0x33333333,0x2222222222222222,0x3030303030303030,0x3300330033003300,0x3333000033330000]
| 6, 4 => [0x2222000022220000,0x2222222222222222,0x3030303030303030,0x3300330033003300,0x3333000033330000,0x3333333300000000]
| 6, 5 => [0x33003300330033,0x2222222222222222,0x3030303030303030,0x3333000033330000,0x3333333300000000]
| 6, 6 => [0x333300003333,0x2222222222222222,0x3030303030303030,0x3300330033003300,0x3333333300000000]
| 7, 0 => [0x2222222222222222,0x3030303030303030,0x3300330033003300,0x3333000033330000,0x3333333300000000]
| _, _ => []
def SD (s j : Nat) : List (Nat × Nat × Nat) := (SS s j).map (fun w => (w, projBit r1sG w, projBit r2sG w))
theorem SD_eq (s j : Nat) : SD s j = (SS s j).map (fun w => (w, projBit r1sG w, projBit r2sG w)) := rfl
def HT : Nat → Nat → Nat
| 5, 0 => 0xd1a58a125a6a0d551e7ca4f3
| 6, 0 => 0xcd03010d911598ab55c3199d3343f3dc30cfc5b829bd32af19da1bee
| 7, 0 => 0x8c730fa6
| _, _ => 0
def htAt (s i : Nat) : Nat := fld (HT s (i / 64)) 32 (i % 64)
def idxH (s h : Nat) : Nat := bsr (htAt s) h 4 0 (NN s)
def idx (s : Nat) (zs : List Nat) : Nat := idxH s (hk 0 zs)
def hintDict : Nat → Nat
| 0 => 0x20008000400010000210000050003a10061000007e1000006
| _ => 0
def hintAt (i : Nat) : Nat := fld (hintDict (i / 64)) 16 (i % 64)
def CM : Nat → Nat
| 5 => 24
| 6 => 28
| _ => 0
def CV : Nat → Nat → Nat
| 5, 0 => 0x7029456104278a00232000a3
| 6, 0 => 0x800008a8a088b00008c82808b0cb
| _, _ => 0
def cvAt (s i : Nat) : Nat := fld (CV s (i / 1024)) 4 (i % 1024)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
| 0 => checkCutEntry dom_180 roots_180 6 s ws hint
| 1 => checkCutEntry dom_65 roots_65 4 s ws hint
| 2 => checkCutEntry dom_179 roots_179 5 s ws hint
| 3 => checkCutEntry dom_117 roots_117 4 s ws hint
| 4 => checkCutEntry dom_181 roots_181 5 s ws hint
| 5 => checkCutEntry dom_118 roots_118 4 s ws hint
| 6 => checkCutEntry dom_182 roots_182 5 s ws hint
| 7 => checkCutEntry dom_183 roots_183 5 s ws hint
| 8 => checkCutEntry dom_157 roots_157 5 s ws hint
| _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let m := CM s
  if m == 0 then false else
  checkCutByIdx s ws (hintAt (cvAt s (h % m))) ||
  checkCutByIdx s ws (hintAt (cvAt s ((((h ^^^ (h >>> 16)) * 2654435761) >>> 8) % m))) ||
  checkCutByIdx s ws (hintAt (cvAt s ((((h ^^^ (h >>> 13)) * 2246822519) >>> 8) % m)))
theorem checkCutByIdx_sound {u ys hint} (hc : checkCutByIdx u ys hint = true) : ¬ RunD dom_204 goalM u ys := by
  unfold checkCutByIdx at hc; split at hc
  · exact cutOK low_180 hc
  · exact cutOK low_65 hc
  · exact cutOK low_179 hc
  · exact cutOK low_117 hc
  · exact cutOK low_181 hc
  · exact cutOK low_118 hc
  · exact cutOK low_182 hc
  · exact cutOK low_183 hc
  · exact cutOK low_157 hc
  · contradiction
theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_204 goalM u ys := by
  unfold cutHitH at h; dsimp only at h; split at h
  · contradiction
  · simp only [Bool.or_eq_true] at h
    rcases h with (h | h) | h <;> exact checkCutByIdx_sound h
def Z (s : Nat) := bar dom_204 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH id 0 pool6G cutHitH s
private abbrev Zok (s lo hi : Nat) := ∀ i, lo ≤ i → i < hi → Z s i = true
set_option maxHeartbeats 0 in
private theorem z5 : Zok 5 0 3 := span_ok (by decide +kernel : span (Z 5) 3 0 = true)
set_option maxHeartbeats 0 in
private theorem z6 : Zok 6 0 7 := span_ok (by decide +kernel : span (Z 6) 7 0 = true)
set_option maxHeartbeats 0 in
private theorem z7 : Zok 7 0 1 := span_ok (by decide +kernel : span (Z 7) 1 0 = true)
theorem checked (s : Nat) (hs : s ≤ 7) : ∀ i < NN s, Z s i = true := by
  interval_cases s
  · exact fun _ h => by simp [NN] at h
  · exact fun _ h => by simp [NN] at h
  · exact fun _ h => by simp [NN] at h
  · exact fun _ h => by simp [NN] at h
  · exact fun _ h => by simp [NN] at h
  · exact fun i h => z5 i (Nat.zero_le i) h
  · exact fun i h => z6 i (Nat.zero_le i) h
  · exact fun i h => z7 i (Nat.zero_le i) h
def RootG (s : Nat) : Bool :=
  scr dom_204 goalM s pool6G xsM || cutHitH s (hk 0 xsM) xsM || found SS NN idx s xsM
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 4 4 = true := by decide +kernel
theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel
theorem noRunFull : ∀ s ≤ 7, RunD dom_204 goalM s xsM → False :=
  noRunFull_of_bar 5 pairsG (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) cutHitH_sound checked (by decide +kernel) rootChecked
theorem noCircuit : Lower dom_204 roots_204 goal_204 8 :=
  lower_of_noRunFull pairsG (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) proper_failG noRunFull (by omega)
end S_204
theorem low_204 : Lower dom_204 roots_204 goal_204 8 := S_204.noCircuit
def dom_205 : Nat := 0x5555555555555555
def goal_205 : Nat := 0x5440404044000000
def roots_205 : List Nat := [xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0]
theorem low_205 : Lower dom_205 roots_205 goal_205 6 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0x5555555500000000, 6, 38)] (by decide +kernel) (by decide +kernel) low_188
def dom_206 : Nat := 0xaaaaaaaaaaaaaaaa
def goal_206 : Nat := 0xaaa8a8a8aaa8a800
def roots_206 : List Nat := [xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0]
theorem low_206 : Lower dom_206 roots_206 goal_206 6 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0x8888888888888888, 9, 11)] (by decide +kernel) (by decide +kernel) low_179
def dom_207 : Nat := 0xcccccccccccccccc
def goal_207 : Nat := 0xccc8c8c8cc888800
def roots_207 : List Nat := [xs256.getD 0 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0]
namespace S_207
def pairsG : List (Nat × Nat) := [(3,11),(3,19),(3,35),(6,38),(7,15),(7,23),(7,39),(10,11),(10,26),(14,15),(14,30),(14,46),(18,19),(18,26),(22,23),(22,30),(22,54),(34,35),(34,38),(42,43),(42,46),(42,58),(50,51),(50,54),(50,58)]
def r1sG : List Nat := [3,3,3,6,7,7,7,10,10,14,14,14,18,18,22,22,22,34,34,42,42,42,50,50,50]
def r2sG : List Nat := [11,19,35,38,15,23,39,11,26,15,30,46,19,26,23,30,54,35,38,43,46,58,51,54,58]
def mpG : Nat := 0x1ffffff
def pool6G : List Nat := [46192610642723, 54988837884707]
def xsM : List Nat := roots_207.map (· &&& dom_207)
def goalM : Nat := goal_207 &&& dom_207
def NN : Nat → Nat
| 5 => 3
| 6 => 1
| _ => 0
def SS : Nat → Nat → List Nat
| 5, 0 => [0x4444444444444444,0xc0c0c0c0c0c0c0c0,0xcc00cc00cc00cc00,0xcccc0000cccc0000,0xcccccccc00000000]
| 5, 1 => [0xcc00cc00cc00cc,0x8888888888888888,0xc0c0c0c0c0c0c0c0,0xcccc0000cccc0000,0xcccccccc00000000]
| 5, 2 => [0xcccc0000cccc,0x8888888888888888,0xc0c0c0c0c0c0c0c0,0xcc00cc00cc00cc00,0xcccccccc00000000]
| 6, 0 => [0x8888888888888888,0xc0c0c0c0c0c0c0c0,0xcc00cc00cc00cc00,0xcccc0000cccc0000,0xcccccccc00000000]
| _, _ => []
def SD (s j : Nat) : List (Nat × Nat × Nat) := (SS s j).map (fun w => (w, projBit r1sG w, projBit r2sG w))
theorem SD_eq (s j : Nat) : SD s j = (SS s j).map (fun w => (w, projBit r1sG w, projBit r2sG w)) := rfl
def HT : Nat → Nat → Nat
| 5, 0 => 0xcd2fa11d9eb88bec9dfa80ec
| 6, 0 => 0x1055aba8
| _, _ => 0
def htAt (s i : Nat) : Nat := fld (HT s (i / 64)) 32 (i % 64)
def idxH (s h : Nat) : Nat := bsr (htAt s) h 3 0 (NN s)
def idx (s : Nat) (zs : List Nat) : Nat := idxH s (hk 0 zs)
def hintDict : Nat → Nat
| 0 => 0x21
| _ => 0
def hintAt (i : Nat) : Nat := fld (hintDict (i / 64)) 2 (i % 64)
def CM : Nat → Nat
| 5 => 15
| _ => 0
def CV : Nat → Nat → Nat
| 5, 0 => 0x4000584
| _, _ => 0
def cvAt (s i : Nat) : Nat := fld (CV s (i / 1024)) 2 (i % 1024)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
| 0 => checkCutEntry dom_190 roots_190 5 s ws hint
| 1 => checkCutEntry dom_62 roots_62 4 s ws hint
| 2 => checkCutEntry dom_176 roots_176 5 s ws hint
| _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let m := CM s
  if m == 0 then false else
  checkCutByIdx s ws (hintAt (cvAt s (h % m))) ||
  checkCutByIdx s ws (hintAt (cvAt s ((((h ^^^ (h >>> 16)) * 2654435761) >>> 8) % m))) ||
  checkCutByIdx s ws (hintAt (cvAt s ((((h ^^^ (h >>> 13)) * 2246822519) >>> 8) % m)))
theorem checkCutByIdx_sound {u ys hint} (hc : checkCutByIdx u ys hint = true) : ¬ RunD dom_207 goalM u ys := by
  unfold checkCutByIdx at hc; split at hc
  · exact cutOK low_190 hc
  · exact cutOK low_62 hc
  · exact cutOK low_176 hc
  · contradiction
theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_207 goalM u ys := by
  unfold cutHitH at h; dsimp only at h; split at h
  · contradiction
  · simp only [Bool.or_eq_true] at h
    rcases h with (h | h) | h <;> exact checkCutByIdx_sound h
def Z (s : Nat) := bar dom_207 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH id 0 pool6G cutHitH s
private abbrev Zok (s lo hi : Nat) := ∀ i, lo ≤ i → i < hi → Z s i = true
set_option maxHeartbeats 0 in
private theorem z5 : Zok 5 0 3 := span_ok (by decide +kernel : span (Z 5) 3 0 = true)
set_option maxHeartbeats 0 in
private theorem z6 : Zok 6 0 1 := span_ok (by decide +kernel : span (Z 6) 1 0 = true)
theorem checked (s : Nat) (hs : s ≤ 6) : ∀ i < NN s, Z s i = true := by
  interval_cases s
  · exact fun _ h => by simp [NN] at h
  · exact fun _ h => by simp [NN] at h
  · exact fun _ h => by simp [NN] at h
  · exact fun _ h => by simp [NN] at h
  · exact fun _ h => by simp [NN] at h
  · exact fun i h => z5 i (Nat.zero_le i) h
  · exact fun i h => z6 i (Nat.zero_le i) h
def RootG (s : Nat) : Bool :=
  scr dom_207 goalM s pool6G xsM || cutHitH s (hk 0 xsM) xsM || found SS NN idx s xsM
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 3 4 = true := by decide +kernel
theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel
theorem noRunFull : ∀ s ≤ 6, RunD dom_207 goalM s xsM → False :=
  noRunFull_of_bar 5 pairsG (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) cutHitH_sound checked (by decide +kernel) rootChecked
theorem noCircuit : Lower dom_207 roots_207 goal_207 7 :=
  lower_of_noRunFull pairsG (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) proper_failG noRunFull (by omega)
end S_207
theorem low_207 : Lower dom_207 roots_207 goal_207 7 := S_207.noCircuit
def dom_208 : Nat := 0xf0f0f0f0f0f0f0f0
def goal_208 : Nat := 0xf0e0e0e0e0a0a000
def roots_208 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0]
namespace S_208
def pairsG : List (Nat × Nat) := [(5,13),(5,21),(5,37),(6,38),(7,15),(7,23),(7,39),(12,13),(14,15),(14,30),(14,46),(20,21),(22,23),(22,30),(22,54),(28,29),(28,30),(28,60),(36,37),(36,38),(44,45),(44,46),(44,60),(52,53),(52,54),(52,60)]
def r1sG : List Nat := [5,5,5,6,7,7,7,12,14,14,14,20,22,22,22,28,28,28,36,36,44,44,44,52,52,52]
def r2sG : List Nat := [13,21,37,38,15,23,39,13,15,30,46,21,23,30,54,29,30,60,37,38,45,46,60,53,54,60]
def mpG : Nat := 0x3ffffff
def pool6G : List Nat := [48408813767973, 30816761419021, 39612854965541, 24210967498005, 48408661659405, 30808037264661, 24249470618910]
def xsM : List Nat := roots_208.map (· &&& dom_208)
def goalM : Nat := goal_208 &&& dom_208
def NN : Nat → Nat
| 4 => 9
| 5 => 73
| 6 => 141
| 7 => 27
| 8 => 1
| _ => 0
def HT : Nat → Nat → Nat
| 4, 0 => 0xec44ff728912809b870120c977b5420b61f3335b4a9b83aa3abc4c6b28b91a810618457a
| 5, 0 => 0xdbc51757da6b5ca2d733ad9dd446c232d102db92cfc7ddbacd5d1632ccd150d3c96bad99c87dfac3c76f1e16c555ed04c2909a47bd3479b2bc5e7ffab96d9606b0e01992afbee1f1ad0ff0cdaa19ef3ca7c2b522a18ee855a054b0369d854361914749668e4fcb4f8af474ea86a76347868e30bc83f16ab07fe5c0f57f03b89374f45ea4748f13e56bff237a627953a36200496761e7ff905ed38e435ae225aa5a691b6e5a041c9859cd63da573c604a564e9da7561aa08455579957520a45154ad671554905866038901acb3617b8a324a49a011ec1741c1e4869e01b1baebc17226733109da3680e52658e0d238d200d0b43490c0ecb5005bcd5d901ca0813
| 5, 1 => 0xffafbb7cfe637871f5316c7ded0c8758ecc1a189eb7a94a9e6d9be3fe3e366b0e3b35e84
| 6, 0 => 0x6060f52c5eec39645edc1db95e71f4775e5d810f5a7d26d45a041c9858c91ec058bd649756d76174544f077152e5f8db526cee9f4f40337b4f29401c4e1e73b54da001774d651dd74d44da1d4c8ade154c0995c64b4f079c4ad774e94a52ad354a41ca7e4a0e18464905866047ef1f25423ee7c43e288f363ab87ccf3aa7b9cb39e15a9839bc305e3851d29137f3cfec37c0f7172cdb81c42c4fbc652bb09e622ae89a792955f13c287d544127fc665525c928a622ec6daa20eb857b208b42d2201238961f9f19681ce57d721cb2e5441c4fc30c1b04bb5d18ec019813fc3b4110d1540b10250d100e2118f00ca165b908e701fb069acdae0527605101819af1
| 6, 1 => 0xe211491fdf4fdeaddf1a71cbdc4decfadbe739e1daf5b8d6d9ebe083d897e385d7fec57dca34781fc6984c2ec4f06565c323e683bfe3d7afbf18f9a9bab2b57bb9445ca9b8dc3524b4d604e9b3c8f5abb33a3d56b188b0a7b187008bb111bf26ad9a20dea98c83d8a7c2b522a6db5a80a6d13417a023a8399d1c650e9c1ca7e49a66252699eb2ca49972226898960d73979ed3f6969dd862964567449624ce26960c844f958916929520383f94ee7fc89452b09592f813028e28a1578d8c4ee48c9db35e8bdd5f288afbe6338ad94afb85068565801a445775c841c27567ff197414817a718a6a006ff067cd6e3113c96dd0d1206cb49f8a64e7447261f7298f
| 6, 2 => 0xfe622e93f499f30af0c5b4f8eec7e8ebed622b7dec7b903deb7a94a9e9bad26ce730baf2e61091d8e3e366b0e37e67dae31713a5
| 7, 0 => 0xe7ed7a6ae75ec215e37e67dae1bea59ddbe739e1d6aa40c2d451c02bc2384b50c0c2381da9ecc681a98c83d88ea1ab938e28a1578afbe63376742f8776636c836c1854ab610006834256806642459daf3055a5c222ec6daa20a014fc1f9f19681dccfbd717a2ec991453963d
| 8, 0 => 0x17a2ec99
| _, _ => 0
def dictB : Nat → Nat
| 0 => 0xf000a000f000a000f0f0a000f0f0a000f0f0a0a0f0f0a0a0a0a00000a0a00000000000005050f0f000f000f000f000f00000f0f00000f0f0f0f0f000f0f0f000303030303030303050505050505050501010101010101010f0a0f0a0f0a0f0a0a000a000a000a00000000000f0f0f0f0f0000000f0000000e000e000e000e000e0e0e0e0e000000000f0f00000f0f000f0f0f0f0f0a0a0a0e0e0e0e0e0a0a0a0f0f0f0f0f0000000f0f0f0f0a0a0a0a0c0c0c0c0c0c0c0c0a0a0a0a050505050f0f0f0f000000000f0a0a0a0f0a0a0a0e0e00000e0e00000f0f0f0f0e0000000f0f00000f0f00000f000f000f000f000e0e0e0e0e0e0e0e0a0a0a0a0a0a0a0a0
| 1 => 0xf0f0f0f0c0c0c0c0f000f0f0f000f0f0f0f000f0f0f000f0f0f0c0c0f0f0c0c0e0e0e0e0c0c0c0c000000000f000f000e0c0e0c0e0c0e0c05050505000000000f000f000f0000000c0c0c0c0c0000000f0f00000f0000000f0f00000000000000000000050f050f0a0a0a0a000000000f0f00000a0a00000f0f0a0a0e0e0a0a00000000050505050f0f0f0f0f0f00000e0000000e0000000f000f000a000a000f0f0f0f0f000a000f0a00000f0a00000404040404040404000f0f0f000f0f0f0f0f0f0f0a0a0000000f050f000f050f0f0f0f0f0f0a00000f0f0f0f0a000a000f0f0f0f0f000f000f000f000000000000050f0f00050f0f0f0a0f000f0a0f000
| 2 => 0xa0a0a0a0f0a0f0a0f000f000f0c0f0c0f0c0f0c0e0e0c0c0e0e0c0c0f0c00000f0c0000000000000f0f00000f0f0f0f00000f0f0c0c0f0f0c0c0f0f0f000f000c000c000c0f0c0f0c0f0c0f0f0f00000c0c00000f0a0f0a0a0a0a0a0f0f0f0f000f000f0f0f0a0a0a0a0a0a0f000c000f000c000f0f0a0a0f0f00000
| _ => 0
def stateB : Nat → Nat → Nat
| 4, 0 => 0x7061809050e0c10f00a003890039068706080a8b0e0c10c5162818202a001821221038604042a8406080805
| 5, 0 => 0x141c18604258003042403351a1c18212018003042592f5000c1162e4940073c080175000c1012c49450706c41016001c1962e6943830c088816161cc1112018383220480060ec01821201800706181015161c1820201800706080af5001c194265d40090068c9255c8c3911201858a06084806000c4803449438304056806001d502005d40070400a995141c18258059587067c4806000cf890049528754084806000c1165249400730240285009c182005d4007062402654a1c182120183830c080896007410938494002005cc92500084963249401822240125000808032494007005cd195001c496346540030424b125001c1802a6940070200d1950090182005d402344240195141c1822205800a0e080995001c1090085458706084806000d00900494007067c0175007810900494003005cd125000c496344940030200d125001ce82385d4003042401b50028383026940070458b995001cc11005d40070608b155000ca092649438222042806
| 5, 1 => 0x118706dc4806161c1826c01802a042401255c1da821201802e682401a500084803249558706084806001c4803465400706800175
| 6, 0 => 0x10c3831200d3000e0c100265d8007060960900c0170704444806001cc030400bb00000c1002e494000060849624a000073c084805001c182005cd300000c10100494587060888900e000070600b9a500003831258d280001c18100694007060848074c00023068848050e0c111022403800f0818212018007060808500c0038304404806001c18282240300001e0021201403f0e0c1092cc0038202240196001ca021200cb0000283830405400b0e0c10900c003be04240196000c109006493000ef418900698007780c48034c003831200d196000038328249a804e1c18212018007048848032c0118304240126001ce830400bb0006084802c49850706c410900e000070609d805001c1111200cb00001d502120140005cd010900a1c18604444807001da021200cb000e0c1111201802e0e0c1002ec005070608017600283830424b300001c1090065400a0e0c10100c003830c084806001c10900649300060848024e9800706084805ec000070609c805001c18212014300481c18212018003280848024c003830424b3860001383042402800e0c089006980000e0c1162ea0000706080965
| 6, 1 => 0x1c1b41200d3000090182120140000e0e70900a01f870424019600003831200d2800e0c10901298007060828900c003831200d126001c1820058bb000f34109006580000e0c14c00a00383047c4806001c1cb042403000e0c101200180000e0cf8900a000070608b295001c1940400bb000e0c10112598507060888900e0018212009926006018212009300141c1090065800706d410900c0038304dc4806000c10900689300141c18212018000062401a24a0038304884966000c109004a5300001ce82127140490e0848032c0218706084806001c1b1042403000e0c111005d800706088892cc01f87062401a6001c1820070bb00001c1002e654007060888100c000070424b195000039822240280001c182005540490e0c10900c0038290240196001c1b40424b300001c101006540000e0c1092ca00383051c48060074182120093000e0e309006980000e0c10100a003830424b126001ce831200d3000e0d5021201802e060848024c0050304240126008c3821200cb00461c19112018007071410900c01707062401a600283831200d300001c1a012014000140c10964a0038388084806
| 6, 2 => 0xb918706084807001c1a21200d30a0e0c12c1201c003044448024c003830400b996000c10900709300000848032494007042401a32c00383222401a6000c109004a7b00001c48034654000060848024a0118706080176
| 7, 0 => 0x383042401360e6018212018003042401250e0c10900698007062401a50e0c10900c99f87060848060e0e6821201839d060848065c1c1821201850706084806001c182005d400706084965001c182020143bc060848060e0c10900659187060848060e0c10900598383040448060e0ca0212018383048848060e0c11112018383042401c6001c1090065438368084806001c1821201438304240126
| 8, 0 => 0x706084805
| _, _ => 0
def stateW : Nat → Nat
| 4 => 39
| 5 => 46
| 6 => 53
| 7 => 46
| 8 => 39
| _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 32)) 64 (i % 32)
def dictP1B : Nat → Nat
| 0 => 0xff1dde07f87ffe3fe1ff83ff78001dde0038780001dde3fc00001ce0000000000e0e000380000000ffffc000000e00000380707700ffe23fff8000000000700000ffe0000038000001dc23fc7fffff00003fc7fffffe0003fc0000ffe1e00700000ff1fffc73878000e000383f800e0fe1dc00000000fffff8c787f1f01ffff3ff80ffe221fffff88ffe22007387f7000000003ffff00e00000007000000003f07f80ffe01dc000077ffe0003fc0077001dde003ff88ff00000038077001c003fc0000e0fe000738780001ddfc000077
| 1 => 0x1dc7387801cfdfe000777800fc00003f800ff01ffc7c77ff1c01c038c7f7fe01c000700077ff1e1ff80007700e1c0383f800
| _ => 0
def dictP2B : Nat → Nat
| 0 => 0xffdddf27fa7ddf3fe9bbebff7a6f5ddf001a3914e7dfe76a44089ce9801296648f0f8803c24000004e888940044f0b608bd7fbf70048803fffe6e0068802728591fff9f76c3ba224a59821bc5dffffb71b9ac5c6effff9bbfec5ddfff9f767204004f11776f3bfb394e8e47d3fbb3f5fefdc8098220048e458c586e0f01777f3ffb3b5a221f6b66089080002f7bff7042064401bbb390e880031a7916f79931b05db3ffffffdbdfffffff9933feddff4a5dde0952244ff91132d7bbf7607e88bffe64cf0fe88a73a7916f7fffc9499f7
| 1 => 0x266cef7a7d5defdfe5a9ff7ad0fc88001ba22ff917753d77fd9cc9c41ad7f7ef0dc882f69df7ff971bbd6d9f798e9c43d7fa66
| _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 64)) 26 (i % 64)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 64)) 26 (i % 64)
def wireDAt (i : Nat) : Nat × Nat × Nat := if i < 80 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool := (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 80 0 = true := by decide +kernel
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 80 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt; split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h; simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 80 then wireAt i else 0
def stateWiresD : Nat → Nat → List (Nat × Nat × Nat)
  | 0, _ => []
  | n + 1, ids => wireDAt (fld ids 7 0) :: stateWiresD n (ids >>> 7)
def stateWiresS : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireSAt (fld ids 7 0) :: stateWiresS n (ids >>> 7)
def SD (s j : Nat) : List (Nat × Nat × Nat) :=
  let packed := fld (stateB s (j / 64)) (stateW s) (j % 64)
  stateWiresD (packed &&& 15) (packed >>> 4)
def SS (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 64)) (stateW s) (j % 64)
  stateWiresS (packed &&& 15) (packed >>> 4)
theorem stateWiresD_eq (n ids : Nat) :
    stateWiresD n ids = (stateWiresS n ids).map (fun w => (w, projBit r1sG w, projBit r2sG w)) := by
  induction n generalizing ids with
  | zero => rfl
  | succ n ih => simp [stateWiresD, stateWiresS, wireSAt, wireDAt_eq, ih]
theorem SD_eq (s j : Nat) :
    SD s j = (SS s j).map (fun w => (w, projBit r1sG w, projBit r2sG w)) := stateWiresD_eq _ _
def htAt (s i : Nat) : Nat := fld (HT s (i / 64)) 32 (i % 64)
def idxH (s h : Nat) : Nat := bsr (htAt s) h 9 0 (NN s)
def idx (s : Nat) (zs : List Nat) : Nat := idxH s (hk 0 zs)
def hintDict : Nat → Nat
| 0 => 0x182200001044000040080000401000010a20000204400004208020480200001022080032440082201004148020086900400003144021220100000000070010220a0000002000050800000e100868804000021040c0060882800c110400004200000184000000003410812000000000a000000110a4210000041104000000040000000e1020900000000010008220a81104810000000020441205
| _ => 0
def hintAt (i : Nat) : Nat := fld (hintDict (i / 64)) 31 (i % 64)
def CM : Nat → Nat
| 3 => 4
| 4 => 38
| 5 => 453
| 6 => 406
| 7 => 6
| _ => 0
def CV : Nat → Nat → Nat
| 3, 0 => 0x40080
| 4, 0 => 0x30411c50441c93002072c01c018400400b10410000700110210a000
| 5, 0 => 0x478128618444b0ca1c62db10a20760051211818700011618600119610700000a0075872e11c010410a6151c01c66060072c65c60160061cd0005c62841840cd20704029334e00d00b1041c618059f1952c00064410041c058b2810045464013c01961c42c404b3953803520131861162c611f00e70300018054b0062c60073c010734a00048918700b2d61cf28054710b0000432807141045001042c73411c71c018a10718000e4812cd18a04d61b00018049660d0162d10047c610058d1861163441002c62c60001d01c080029d18a2cd1ca28e0060003552c065300500b3400041c010a0090430061802c12c40086c04801006046812c600601410428e6001864863cd2973d82902c000601201150400729418d30f5400041871c018400718b5861801ca3401c01c000440b0041c410b10659218b3442872c618000618d38700b0523442802c600a01628664810335828b2ca
| 6, 0 => 0x28604604038100b00454b2cf58b90a2c60000002a528a1ca1c00189c00581c62ca61634a18e6011c000b28704604034400b78a28604028004a1182c43cb18128a18404000d60100001400758118a28000060700018b60710094a2c634018629628b6061c038d91418698100d18000660a0042c618b02359829604a1c628f6182c000001601534010b39660a58a58100b00034b1811002c12d800f04600b18628b10100000b0012c11012800401802d504410b04060a01661604d0001162c604a2962c050011600100b04104b60f10605810b04058a0002cd2e20401c734600610a1070540211cb1e200b34b0002c700404118605468a10054d78b28b19801884058d00419604a0581860013802e35951870462e704b00028004600604718001500d39a2d601800000a0002c4000041506
| 7, 0 => 0x41001
| _, _ => 0
def cvAt (s i : Nat) : Nat := fld (CV s (i / 1024)) 6 (i % 1024)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
| 0 => checkCutEntry dom_180 roots_180 6 s ws hint
| 1 => checkCutEntry dom_123 roots_123 4 s ws hint
| 2 => checkCutEntry dom_124 roots_124 4 s ws hint
| 3 => checkCutEntry dom_185 roots_185 5 s ws hint
| 4 => checkCutEntry dom_194 roots_194 5 s ws hint
| 5 => checkCutEntry dom_195 roots_195 5 s ws hint
| 6 => checkCutEntry dom_72 roots_72 4 s ws hint
| 7 => checkCutEntry dom_159 roots_159 5 s ws hint
| 8 => checkCutEntry dom_190 roots_190 5 s ws hint
| _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let m := CM s
  if m == 0 then false else
  checkCutByIdx s ws (hintAt (cvAt s (h % m))) ||
  checkCutByIdx s ws (hintAt (cvAt s ((((h ^^^ (h >>> 16)) * 2654435761) >>> 8) % m))) ||
  checkCutByIdx s ws (hintAt (cvAt s ((((h ^^^ (h >>> 13)) * 2246822519) >>> 8) % m)))
theorem checkCutByIdx_sound {u ys hint} (hc : checkCutByIdx u ys hint = true) : ¬ RunD dom_208 goalM u ys := by
  unfold checkCutByIdx at hc; split at hc
  · exact cutOK low_180 hc
  · exact cutOK low_123 hc
  · exact cutOK low_124 hc
  · exact cutOK low_185 hc
  · exact cutOK low_194 hc
  · exact cutOK low_195 hc
  · exact cutOK low_72 hc
  · exact cutOK low_159 hc
  · exact cutOK low_190 hc
  · contradiction
theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_208 goalM u ys := by
  unfold cutHitH at h; dsimp only at h; split at h
  · contradiction
  · simp only [Bool.or_eq_true] at h
    rcases h with (h | h) | h <;> exact checkCutByIdx_sound h
def Z (s : Nat) := bar dom_208 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH id 0 pool6G cutHitH s
private abbrev Zok (s lo hi : Nat) := ∀ i, lo ≤ i → i < hi → Z s i = true
set_option maxHeartbeats 0 in
private theorem z4 : Zok 4 0 9 := span_ok (by decide +kernel : span (Z 4) 9 0 = true)
set_option maxHeartbeats 0 in
private theorem z5_0 : Zok 5 0 32 := span_ok (by decide +kernel : span (Z 5) 32 0 = true)
set_option maxHeartbeats 0 in
private theorem z5_32 : Zok 5 32 64 := span_ok (by decide +kernel : span (Z 5) 32 32 = true)
set_option maxHeartbeats 0 in
private theorem z5_64 : Zok 5 64 73 := span_ok (by decide +kernel : span (Z 5) 9 64 = true)
private theorem z5 : Zok 5 0 73 := (range_split z5_0 (range_split z5_32 z5_64))
set_option maxHeartbeats 0 in
private theorem z6_0 : Zok 6 0 32 := span_ok (by decide +kernel : span (Z 6) 32 0 = true)
set_option maxHeartbeats 0 in
private theorem z6_32 : Zok 6 32 64 := span_ok (by decide +kernel : span (Z 6) 32 32 = true)
set_option maxHeartbeats 0 in
private theorem z6_64 : Zok 6 64 96 := span_ok (by decide +kernel : span (Z 6) 32 64 = true)
set_option maxHeartbeats 0 in
private theorem z6_96 : Zok 6 96 128 := span_ok (by decide +kernel : span (Z 6) 32 96 = true)
set_option maxHeartbeats 0 in
private theorem z6_128 : Zok 6 128 141 := span_ok (by decide +kernel : span (Z 6) 13 128 = true)
private theorem z6 : Zok 6 0 141 := (range_split (range_split z6_0 z6_32) (range_split z6_64 (range_split z6_96 z6_128)))
set_option maxHeartbeats 0 in
private theorem z7 : Zok 7 0 27 := span_ok (by decide +kernel : span (Z 7) 27 0 = true)
set_option maxHeartbeats 0 in
private theorem z8 : Zok 8 0 1 := span_ok (by decide +kernel : span (Z 8) 1 0 = true)
theorem checked (s : Nat) (hs : s ≤ 8) : ∀ i < NN s, Z s i = true := by
  interval_cases s
  · exact fun _ h => by simp [NN] at h
  · exact fun _ h => by simp [NN] at h
  · exact fun _ h => by simp [NN] at h
  · exact fun _ h => by simp [NN] at h
  · exact fun i h => z4 i (Nat.zero_le i) h
  · exact fun i h => z5 i (Nat.zero_le i) h
  · exact fun i h => z6 i (Nat.zero_le i) h
  · exact fun i h => z7 i (Nat.zero_le i) h
  · exact fun i h => z8 i (Nat.zero_le i) h
def RootG (s : Nat) : Bool :=
  scr dom_208 goalM s pool6G xsM || cutHitH s (hk 0 xsM) xsM || found SS NN idx s xsM
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 5 4 = true := by decide +kernel
theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel
theorem noRunFull : ∀ s ≤ 8, RunD dom_208 goalM s xsM → False :=
  noRunFull_of_bar 5 pairsG (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) cutHitH_sound checked (by decide +kernel) rootChecked
theorem noCircuit : Lower dom_208 roots_208 goal_208 9 :=
  lower_of_noRunFull pairsG (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) proper_failG noRunFull (by omega)
end S_208
theorem low_208 : Lower dom_208 roots_208 goal_208 9 := S_208.noCircuit
def dom_209 : Nat := 0xff00ff00ff00ff00
def goal_209 : Nat := 0xfe00e800ee00a800
def roots_209 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 4 0, xs256.getD 5 0]
theorem low_209 : Lower dom_209 roots_209 goal_209 8 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0xff00ff0000000000, 14, 46)] (by decide +kernel) (by decide +kernel) low_198
def dom_210 : Nat := 0xffff0000ffff0000
def goal_210 : Nat := 0xfee80000eea80000
def roots_210 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 5 0]
theorem low_210 : Lower dom_210 roots_210 goal_210 8 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0xffff000000000000, 22, 54)] (by decide +kernel) (by decide +kernel) low_199
def dom_211 : Nat := 0xffffffff00000000
def goal_211 : Nat := 0xfee8e8e800000000
def roots_211 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0]
theorem low_211 : Lower dom_211 roots_211 goal_211 8 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0xffff000000000000, 41, 57)] (by decide +kernel) (by decide +kernel) low_199
def dom_212 : Nat := 0xffffffffffffffff
def goal_212 : Nat := 0xfee8e8e8eea8a800
def roots_212 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0]
namespace S_212
def pairsG : List (Nat × Nat) := [(3,11),(3,19),(3,35),(5,13),(5,21),(5,37),(6,38),(7,15),(7,23),(7,39),(9,11),(9,13),(9,25),(10,11),(10,26),(12,13),(14,15),(14,30),(14,46),(17,19),(17,21),(17,25),(18,19),(18,26),(20,21),(22,23),(22,30),(22,54),(24,25),(24,26),(28,29),(28,30),(28,60),(33,35),(33,37),(34,35),(34,38),(36,37),(36,38),(41,43),(41,45),(41,57),(42,43),(42,46),(42,58),(44,45),(44,46),(44,60),(49,51),(49,53),(49,57),(50,51),(50,54),(50,58),(52,53),(52,54),(52,60),(56,57),(56,58),(56,60)]
def r1sG : List Nat := [3,3,3,5,5,5,6,7,7,7,9,9,9,10,10,12,14,14,14,17,17,17,18,18,20,22,22,22,24,24,28,28,28,33,33,34,34,36,36,41,41,41,42,42,42,44,44,44,49,49,49,50,50,50,52,52,52,56,56,56]
def r2sG : List Nat := [11,19,35,13,21,37,38,15,23,39,11,13,25,11,26,13,15,30,46,19,21,25,19,26,21,23,30,54,25,26,29,30,60,35,37,35,38,37,38,43,45,57,43,46,58,45,46,60,51,53,57,51,54,58,53,54,60,57,58,60]
def mpG : Nat := 0xfffffffffffffff
def pool6G : List Nat := [9908776407819, 19821510659347, 18713325145365, 11025484747531, 15414756051725, 9917366342925, 9917198633741, 18704735210259, 18730471066905, 19834210552602, 11034006850827, 18730471197465]
def xsM : List Nat := roots_212.map (· &&& dom_212)
def goalM : Nat := goal_212 &&& dom_212
def NN : Nat → Nat
| 4 => 2
| 5 => 45
| 6 => 241
| 7 => 1236
| 8 => 1499
| 9 => 409
| 10 => 37
| 11 => 1
| _ => 0
def HT : Nat → Nat → Nat
| 4, 0 => 0xc502a02a7c693eb2
| 5, 0 => 0xf9318f9ff1f13c55ee70f88ae4f45920e085c07dd90f720fd6b8d3bed4ee1e3fd36d1c0dd1887628c82de81ec1d960d4bf9d3d10b6ec56d4b626ac05b1912e50ad71b4fda6933369a199af7aa0f0dd67a09f3d43a0167c8c9c5af7a89a5fad7b9467ab5694313fa47e24990375ff2a696859fb6a66bc17ed64c44cca6451341d63b0a5e85dcdddaf5bd4046653d5854f4f7898d0419edc4b32e10cd12fe435561c568f101a21d7a0112a3843089b8d5e06df3758
| 6, 0 => 0x3c4994403baf762d3b3f8b253a3eedf5394e7fe13920318f362770773518966b347864903320cb483317613e30d6ee9b301a89c32f3895a42ec579292c55f09d2c31f5cf2a91d19829963fa2282ca35b27e0802226fd94ba26d0f04e255df6e023b6cd89230c225f225af271214cd07620b705b81e7f35ed1def1b9a1d7662441c8ce37d1c886d3d1ba948a71b7a4a671a58f6f21759dfdf16c1f29b16908d6d1177772d110f1b8b0f166abf0e5012370e355f330cd63c130c34d0fa0bdb3a7b0b84ae260b0afe6709f1c69a09423a3707c2cac4073a564206a6d966063a11b704966a8803b9f80301fed10f01fda1fd0189d2a1014eed4b0097bbb5002066d0
| 6, 1 => 0x7b2b30e3793a1a9778e7171174d305fc74b208d473b9da80737b449b728c6d6770586c2c6f6a51c66f64b02e6f30affa6da9446e6c92a63f6bb3e8dc6a6441b168b257ac6874e3596545f492646db1e3626c8130612ecc6460ee6e6d6036827c5fe2b76f5eef3f0d5e628fab5e04321c5d5de4655d2d90945ba325ae5af12b2356d255ab564ab0b45626a65355a97da7555b12b752866a2a527fd3c950f669b44facadd24f8f50f84e7802b54dae1c7f4c90ee034bbe0bed4a9703754a8154b248429f4b480f27c1469994e9456cb05d455ffa4443f2a11d4362ddb3426b30e5418da664410e50db4033abfb3ed5f1413e03e2e63d40a70d3d0729113cbd46f0
| 6, 2 => 0xc7c59658c533b4d1c30f33b1c30c8605c090f639c077b4e0bf310275be991f8bbe79b5fcbdbd6663bd7f1049bd7932e0bcedd976b9e5b9b6b76c74b2b649853bb27a47bab2295451b1ca1eb0b0c70c52aff7e8a5afa96d3aad081730ab306df1aa5592a3aa122586a9ed8766a9b6a433a91dff75a721e590a65bce1ea5c311f8a44b3164a21bd256a119c750a06a5a9f9d56fc7c99b212339815503b97c1ff5397b7bfca9751815994a127299483c62993ac4ead92d8472b9280c1b09244243e90af7732901933678bc804018b96770e8b4127bd885191c9884bb46087ad524984da2c5281e86dc6804d35497e5aed707e0002897d21d0ec7cc306e37c4617c4
| 6, 3 => 0xffcdeb36ff6a9288feeafc8cfe3c9211fdc35937fd3d288efbac9749f8a05c8df81592f2f6e229a0f6ab6e7df6624a5af5e7b769f4aa6f6ff392650ff2cff410f14003c1f0b86037f0958d94edc14705ec5e9ebeea227afae8c19d1ae85d4a64e8367996e67bca27e1c763b4e06669dedeefdadfddace97ddd07e74edb14c5bcd729ab19d6de0fcad3b8e93ed3810bf4d1187153d0d5b3fad0711402d066e34ad00c88e4d000288ecedf90b3ce9b0034ce53e49cce2abbc5ccd1528fcb761b51ca0d5f87
| 7, 0 => 0xea972140e902a790e4dc3790dc98f6f0d3845b30ccc44ef0c6089920c3ec4430bc85f860b7020b30acbb2260a94aa3f09c76a24099202360974dc2b0940112f08f028a108e5856e08a6e9bf0872fd460827396d080b1c9d07f4a6b807bd78930788e6eb075eba6e07533b9f072956f6070b1e6e06dd2dd306dcb84906d9fae5069c6e41067c24d60669a04c064ae03f0636e01c05d13fa104aa635f04a94148047dd647047c21650460a4dc037f7d9b036ff95f034dd29f0347623702bec56c027d9ac10256190b020641310206136901feebc101e5092c01c0270e01a376f4017a482e01653c27015f53a3013a6247011dad3400cc8ff90048be4600284081
| 7, 1 => 0x1b65691e1b6022b21b5a878e1b50f2381b069f261af8fde01ad374001abca5451a9f7a9f1a3f374d19ceeb4319cedbb719b1772219a6968d199da092196590b41950acc519324a28193167e31904382118f717e11894cce91847ec1a1809c7ab176a6aab174c69561740ddf5170ec0dc16e6462416ddffd41698b50c1697d48d1684f7e3168240251632b64815f1c4441558cf61150da0f114365d061414611e13e689f813df9f841359b616135368e1134589961335e1171300de8e12c78a6f12c1ad06129060d9122bcd861210c976120872261205d35111aa663411586338114ddf1010f57e8b10e1d916106e08280f27e5990f0d4fb40f0acfbb0ef1ccac
| 7, 2 => 0x2753b5422733e9272730b63927071bf426d8fe4026b9c30e2635f55226354891259c029a25324b0e24eeb1e324d4919b24cca05d2494efaa248c71e4248a436a248324d1246b6263245937d024280ad924074a7723fd792323ef3a6823358005229ad0dc2213164e21fa324821ef5af321d18b0821c1104f21c012c821b173032174438f212cd3b020f3483a208e554b2077bacd20766d032051e7e5204ca4dd2037e4e920334a9f1fca8ef01eea1be21ec8aee61ebb35181e9947f51e5351dd1dc3c82c1dc1f4411da7e4381d55106a1ce9a45f1cdd90ec1ccdb7751cc859f81ca5810e1ca30c031c93266e1c63da9f1c340a111c0f1d011bf895f31b93e2ab
| 7, 3 => 0x346f72c5343d454c34365ad8342c9cd933f7060d33f1e1c833a34ee73310d66f3292e9a1328bff2d3272c8b5325ab66c3240ecf83232b95e31ff430731af1e8c317be4913145408430fe730730c0e3de305ad192301320f33004c2e12fe8097b2fbbe5a42fb0449a2fa1de342f2111b52f0bf8892ea338ba2e3f35ed2e204ac32e000c4f2dcd112a2dbacc412db572612db328092d8150e82d490cff2cf3401c2cf0939f2ce9a92b2cd70bbc2cbf0e292cafb4dc2bddf0ba2b959a752b3bec152a9da7c22a1aa4b12966d2e9294da9a1292725fb29263b97290dc1fc28a5fc0028915b362863177f284f3984281df86d27ef748f2784f1ae27849696277ffc4c
| 7, 4 => 0x3f88d9fe3f5959d13f4b185a3f49be1b3f44f1fc3f43a68e3f1f6a3a3eff6bc23e93be093de078813d8d2e783d344c403d036aec3c5719663c3c5deb3c3b51c93bb142e23b9b30b73b89f0953b73e1ce3b5ae7cf3b44c88d3b1d1ff53ad9241e3aba269d3a4042543a2f6e5c3a1b702a39fd51e139f93a0339f45be639df9b4e39d8b0da39d26ae939a8c25839a76819396904ee394bf4b43945a4e939424ecc39224d8b384a9089383dfdc73825519837fd0c6e37d2b88d378b1f693767fee53751748e36ee8fe136dbb33736a1519f36816c3a36773b29363ec39b35efea6735e79a9335b8ab163592a5cd35809b38355d589a354db90e34d9ceae349dec52
| 7, 5 => 0x4cb6d1b34c95b5ea4c61d20a4b67f60c4b3eb8c34ae80b9f4ab75fce4a2dcca84a2a24544a22bc1649f3e8e649de90dd49966d5a4922427248bb416748ac4c8b4874b3c1485059224801c08847ba21a547ae2ebb475115a0473a69374725e50646a60b7e469bd438468b5a8f46680c01462c5bf546285a15460014eb45f3700445bf834945890662452f321045235bb144ed244444e747fe44e5fc904445f5bc43606117432f847a432d926642e2b5b542e11afb42d6a24242b517c242b1b0e642a7997c42a5c0ee425f6a864254696d42082e5741838f0441584b6d41473085411fe18e40e5109f40cf69a1409afb0a40090d073ffa71cf3fd29f4f3fa61c1c
| 7, 6 => 0x5b98aba55b51d0f05afa966d5aea1dd15adcdf535aa8b6825aa31a675a29263d5a284a7a599c603d5980fa50596be88e594f02ea591cd76f59047b7658d0e45c58a599ac586bda0b5853c7c25826a1e45774f5e75763654c57474b3556ea822856d01e0056cdf67d560f666a55c721275575b14b55527f67551ede45549c4a10548bd25454489d1c540c2c9453ae83b7535db682534339d9532e8e5a52e9a4f552e2ba8152b1e1455297a1f952849c01527e9803526ccd2a524fae905186f0ac515b545d51409a93513af770511f285e511bc448505b7e35501bb8274f5bc1ad4ed5d72b4e60155c4e0c2db54de885e54dd80c3c4dca35954d4cc6984d067030
| 7, 7 => 0x683080b06822e22367dfe0d267ad468e67721b4267564519672b84e2671dd471671351396710778966ee77ae66e23f3e66c87af76696621a6669cd75664a2b58660bdf1e65c6d52d6574c7c265692ecd655a14be65526b27651e4455648ccf5f6424dcd463e8cde2638032ef6347edf363376167630bd31662fc7c4262adf6dd6255147d62418a3b6234631f622eec2a61cb1f8e6153f925612120e5609210ff6069891c605836f860512d23604570695fd271c05fcaa07c5f7bc94a5f6eca8d5f5627165e75b1e55e3733d55e1ccfad5df006375debee595d401db25d0640e45d05e3cf5cd771515cc840d75c704c7f5c4d37095c05a3625be0abe95bafca95
| 7, 8 => 0x7865de8078549c8577f331fe77d305957780020277477ab77726d95477162bed7712faa176f7e9d7760f5018760466f975e6c16475d24a7e755301ad74e28da87404a01473cb3dee73b19908736c374a733795c0732b9ff872dc1eec72c3887e721790c1720a162b71d41e26716d0d7e715f581a71192cd370f1c2cd7033505570166ba07014c6656fecfa3c6fb27d016f418cb96f3eb4ae6ef4b1226e7d8eb16e385cdb6dba71636d95dbfb6d8236d46d8057586d7209046d0a715e6cb88d5e6b9574176b76d6d16b63315c6b4fa9f06b0e1b226a88bc6b699ae0f668da2c5168cf1bbf68ab37c66877d1b0686dd2926865cb546855289168504cdf684d63c6
| 7, 9 => 0x86c9c6aa8651484e85ca341a85bcd73285a5ce11859ad757858e9ee784dc76aa84d5e8a384aea86f83fc86c583ee561583e4ffaf83e39cba83d6b92583b08a9f83a38c24839f6f72839a3e21838e1cbb8373a6118285a77e822c929881dbd1be81764cd280ffaf4a80f3a7c380c4919280baf52d80aef24c80ad61c18078b7c6805312b28027de1880264698801d5ae07ff66e2e7fef48d97fc585e17f15e8c57e7ed1697e7ab98b7e42a9ad7da473347d93ac147d2891817cf6a3d07c984e027c946e947c3c841b7bde52e07b8b9dd47b74a0807b69a88c7b6495ae7b5151c17aff71d67a6fb2b57a51b1097a2f28c879e6980979b5a8fb79a6f6167956c7d8
| 7, 10 => 0x9537e4fc94ed238194e85c8794d77b9694b0c6a294a5dcf99484241894579495942a2e9b94136c3b93bf019f93bd44a9935adac0934d9a7992d62a6f928be35b9280ab2d926febfe926e4c15926a6aa29268e3589251c463921aaa7b91d8a98e91b54bd591b3931c916fe827916881b69136817890807dcf8fe982298f91c2898f5f166a8f27fcde8e9b7bba8e7dbecf8e789f388da110cb8d18ff7c8d0988df8cdb50948cc6ba8e8c8d813e8c770d108c6c1cac8c5f5a3e8c12f5d38b9d1a1b8b6c481a8acdf8ce8abbc06689ef6c8789ec026089bd7e8289747cf7894e4ec188a41f1a88155d9687c8d696877e27c08772f845872577ac8700550186ceb267
| 7, 11 => 0xa0cd75b5a0af90cea0883167a079ea48a071f7d4a0678ea09ffc89569fbdc67f9fb835309fae82749fad3a959f6754d69f25176f9ed9a4709ed174df9e9e17279e4e13759e2b79169e1682d89e095bbc9deec2ba9de680519dc692129d31413a9d2719349cfecc209cef09569ce0c2cc9cb0631a9c84afcf9c350e349c25983d9c1a69069c1833a29bfa97499be10acf9bdc455e9ba074dc9b43c32a9b0d3acc9ac745849a54ebc19a2db4da9a16083599fdb16a99c4fed4992d389b991adcf398ab57d99861d0c79829c0e9981766859798ab22978cf2c39784c332976d7f7697305e8c96fe29de96ab1266962214d695b4d8289565c66b954c785b95441d24
| 7, 12 => 0xacc2d800acb61592acac8069ac57fc30ac4db981abfd2f56abf0c94cabc55f25ab8610a7ab6c3729ab408d15ab24b422aabf557caa7c72abaa3e2fe3a9f5a8e2a970b76ca9699172a8fda833a89bcc30a869de2ba81a20cda7c3f843a7ba7a59a7b08424a787c876a7166653a7158dc8a6d7a0daa6aa3af4a682c5f6a67292f8a66be68ea64cdfeda64b37b3a6230923a530902ba52602c1a50107d4a4da1ca9a4ae1ae3a473cae1a46fb5b4a43c6a1aa3f62ac6a3b8d8daa388d653a3533f39a33db5cea2c4552ba2a6f17ea2861255a28318cea26f745ca226aa59a1cd0826a19cdf87a17a38c3a1795844a1501bbda1106185a1068613a0f530d6a0e17c9d
| 7, 13 => 0xbb519e89bae634d7bae39826bac51c7bbac16392ba5072e4b9f022d3b9b812f5b966d72db8b88c1bb81323f8b7ef6676b7aea8cfb78719e0b75758d6b7539fa4b7470f7eb7290deeb701cdbab6e48e24b6c8541bb66d0d2db63e5dd7b5c665a7b5b6ddacb59ad878b583a84eb55c38feb55bc7adb524c21eb5210e34b4a237a7b45da9ddb44dccd1b4246695b41b8e6eb3b19614b396e679b38db083b31210d2b30dc996b2cac251b2bfcbe4b2b09c27b255b140b20c0729b1fa5232b118b59ab1105cbdb092ecd7b07f59f3b03a6833afe87dddafafb02baf130d6eaee957a3ae9ffe35ae32be94ad6fbad0ad6f663fad5585faad3cc5c8acfb7940acdb6821
| 7, 14 => 0xc7d0bccdc798c8f6c77d21b7c75831a4c70b8c90c6d9814ac6ac1ddbc666da02c6556585c61e7fdbc60582e7c5c2a016c5b861ddc5b6d7d5c562ac46c56168f4c52f259fc5145e32c504d637c497287dc4880708c44a96bcc40f942ec3fcf61dc3e1f99bc347f0e2c33ffc1ac31f817ec30687a8c2ef2ad8c27dc984c27bc231c23b2adfc170b4d4c13cd480c1064c22c0d30a02c0aae140c0a97d45bfbddf07bfb9f84cbf921d0abf8ccf9dbf2649f1bf13ee49bf090413bedbbecfbed0188cbe6a2628be4e7604be458891be28d64abdcf909ebd860419bd7dd488bced2b25bc72daf5bbf5be39bbe4260fbbde3d58bbd1c0b5bb9a7e7ebb97ffe7bb6f838e
| 7, 15 => 0xd50da944d4d347acd472c550d4468677d3eda1cdd3e7bc6ed377a8e6d36acd4fd334aec1d2f48a96d26f3b59d2510d86d23a102cd15f7fd1d14f9a3cd0c5f288d07ad16bd0591cb5d00bcc9ccf826212cf4012f7cef6b989ced06f4ece9f7699ce583e3dce52c2c1ce39a9b2cdeebdf6cdb38bafcda9cd42cd93811ccd5d6e95cd523494cd4ac0f0cd322375cc87323acc7bd74ccc5240d0cc1c1a79cbff0737cba7d8e9cb8f7ea7cb05ba83cafa192acaef9889cae87479cad32dffcab6b434ca1b6db9c9ececbec9cefcf1c9b96ad9c99cf67ec991c138c990016fc9844f9dc9402535c9234f82c8e7314cc8d0d4ecc8c533e2c8c090bdc890aa02c7f3614a
| 7, 16 => 0xe2eb5ef0e2e47c65e2dcbe91e2b1ac91e2afdcd0e2714d8be1f4508be1c13bd3e1a8306de12fe55de108984fe0e3a6f3e0c31e03e08a7349e075530ae05a3c69e03a2464e0262310dfdfe716dfbeea0edfa7e515df79accadf6747f4df5740e9df55dceedf0d661cdee3e47cded5563edeab415ade6657f5de20c7b8de16d12fdd79b772dd4e50e1dcf5cc6fdc84896bdc4c798ddc0d2fdbdbed2a07da6e53f8da5c9c56da46de27da22a678da1c83f6d9cd26c4d9a10f88d98ff7cfd986c1d9d8f0528cd8d73105d8c5c4a8d8a5901fd82651f3d811915bd73edcebd73b4978d6c067dbd6b5f963d6333061d62c9d71d55ecff7d536503ed52eec54d524b814
| 7, 17 => 0xef11e2d4ef057c5eeee3aa89eedeb19feeb0cfb4ee8be60aee85f743ee7c5e0fee6901eaee4d889fee38f5fbee008896edee5eb5edb429e9ecf1c615ecc735faec55c28bec127ea3ec117f61ec0a0249ec09ce3eebfe943debb3f839eb442c9ceae8060beac87c82ea74f6d2ea471956e9e74c92e9db0af1e98681b5e956528ce93b46e2e8eca435e8d4735fe858ed7ee819eac2e7c204b7e7aeecf8e766bd3fe6a3f296e65a17c9e645b2ede60da30fe5fce19fe5fc926be5e024c8e5cf3c3de585e0f3e57a844de56d7965e542746fe5331a29e48a10c0e47a65c4e453a80be41886dce3ece852e3c0bddbe37e36afe37bb509e3257760e3193e0be2f7174b
| 7, 18 => 0xfc22f5b4fc0120f2fbfab08afbc2e625fb92d7a4fb7bc9e4fb7b5732fb6fe6effb5f65e1fb2f6194fb09675efafa36e4fadf1158fac50f4cfab98f84faa2428cfa23e218fa000945f966b515f95afcb6f94087e1f90ed560f8fe687ff8c8f3b5f8c3e3d0f8aff9aff8a05c8df885a989f8791c59f8684caff7c04217f7a08db9f772556ef7122717f6e5c9cbf6cc1ebff6c4a225f69dd018f6522e0bf5a1b89cf58d0b92f56c6905f52a0300f4eaa403f4e0c3dcf4d6253af42fcbdef41ced42f3e278d2f3c7caaaf3bda5caf3567febf3218dcef2fe068bf2b6b48af2152c9af2009445f1b1b6d2f11b9b02f106220ef0e048f5f09dd137efb8f2bbef9c7123
| 7, 19 => 0xff642170ff604e90ff5f1aa0ff06eb46fe93608efe8bd149fe832330fe77830cfe6479c4fe5b50b0fe2aa4dffe10a39cfdfc9689fd846f6bfcdb44bffcc8efcefc4c50affc497d3bfc40a4f7fc3c6b1a
| 8, 0 => 0x95df5e2093a6638093132af092a28da091797b2090b7f6e0906712008fb908b08fa36dc08ab6d7708a39c33088288490878ae910860467e07f5be9307e37459075f1dbe072c662f06f5cb6406f3565906e7aaa106e370c406d9515e06a8269c06a1b634065f67570619196905b06d0805a13c8e0560952e054948360524615704d7c9bc04b9a7a004aa7d99041138d503f75fc203ec03db03ce67eb03b5db0a0395c1ae0382947e0381b239037cb1bb034762370320a0410301463102dacfa702bdf07c0255d88c01e40b0701dd772d01bfe58f01bbbdf3019a8f7b016d54ed015f0b3201522df90146e4bd0144d5c2011e4a3500fc12a400956cf700225dbe
| 8, 1 => 0x165b328b1659530f15f334d815cb87ef156b1d7315574b4b14ec621014d521c514c1154714b2b735146e6fce144fd288143c2d131411e0b0140469ad13e716d91399309c134ebbc71316903312ce3f17127d0ad71251654e120f291e11f7015311e9d20611a81776118e328f1184337d1181008f1141d24511294896111f450010b8dc89102698ec0fec4cf00f32cbc30f24dbf10f23270f0e9c8cde0e5147c60e4dc3790e3d90e20e3b7af20e025a7e0de5f5140de017ab0d65cb160d51d2ca0cc635910ca0f0bd0c4a7c9e0c105d1e0c0a8f5b0bf72f460bf13dbf0bda3ad50bb8f85a0b90f82f0b86f2940b72825c0afbe3840a8a89f909e6887c097a94b1
| 8, 2 => 0x213eda37212bfd8d21050dba2102383520799db8206bca0a2037e4e9200e905c1fffd50b1fd0e58e1fc21e691f94de841f681af11f5482721f52e9f01f46757e1f24869b1f1816d51eee36a81edd62b01ebfbd1b1eab46351e8d8fa21e86a52e1e535bbc1e513c5c1e4036461e16f9421df3993d1dd0d3661d7dbc9c1ce4a3a11cab00c21c9fcb551c8761d11c516bde1c4a5cb31c3913bd1bff68e21bb51aa31b9c84351b6f4c471b5fe2331b5887e61aee08471a409a211a3853d11a2b3d331a1a6db419f2288a19f14ea218e05ee6187095191867f4ee1860837217fa326617e9398b17d3a8451790b103175274b61740ddf51739f3811711589216b18528
| 8, 3 => 0x2c6815f92c6718722c5878ad2c325ecf2c2cfcb62bd3d95a2b49c88c2b355af52b1c67ba2adeea932ada50492aae093f2aa38eef2a17230229e2ba4929d15005299dc98d29953c522993f0e429919c8e298f9c8e2987ee03296fb49028f6569728cf69e528c8449028c66dee2826f45a27dd78ce27c9439a2790aa0927849696276f5fa22757cd202753b54227302e4526b622ab2689edcc260d3ad326018d3825f524d9256d6a4b25157fd2250586c0245f61b7244d9c37244a94b92444a63c23f90cae23f7b26f23d86d8d23a673e9238d0a5f2376f65b23318afb22e5c81d22dd9c6f22849e58227aadef22594fbd2256374d222302e321e7e39f216cb159
| 8, 4 => 0x375ed9ef3756ba863716cfb236fda2e436ad8673360959ae35cd1cb235667cf535431d64353855f53537c33e35097289349f9481347b0390340695923403aaf433b9d02733afd81033a6f48533a5771b335c686c331ccc1f330fb494330e09b03307437932d90b2e32cd31c332c4fe1732967a393275c0e4320ac7c231fabaec31da1e2231d09d7731a15ff631585bd531289bc4310fc65e30dba4e530d9a072309653ae30953be43087b0fd301b4f30300a08d92fdf99d22fd950b82fb2d2162f73a6072f4b077e2f3e62872f2a44052ed918702e9640122e90b6592e89edc02e630f1b2de3fdb12dd69f792d7be25a2cee44e12cc751cc2cafb4dc2c873083
| 8, 5 => 0x419f1677413acc7e412176d3411e40d34116475840bee8ae40b05f58408ea03d408982724087dbe7405fb0c0405dbee940467b2d3fda33643fd8712b3f93c9a23f8854bb3effb81c3e98e7723e4a54913de7b0ed3de16d213dad445f3d89c2593d7ed8b03d538e003d39ef4b3d3304d73d19ce5f3d01bc163cadc9783ca648b13ca118073c9ff8e63c7ce8243c4865a03c33d6773c22ea3b3bec462e3b59a6e43b2ac01a3af3a6323af21cf83ae573663aabc88b3a96f6d63a956a9a3a58942c3a48e3de3a26ee5839f2ba4e39baff43394a3e643937bc03390f1c1938fd636638c27de0385c780b382856923814ed8237b3066f379799493790aed5377ef1f4
| 8, 6 => 0x4c5024264b9d68fa4b766f4b4b5c14854b589ae84ab9d3724aa177794a71857b4a25e4864a22bc164a1157794a005f7b49a6716c493ac3b34935119c48d5850d4896c23648877e2b487dafae4840508d47f9071347aa7096477712de475e4ae9471e196c46ef7e8f46e2577346e0a92046acd7f2469f8dc9467e9fa74630f63f460a3cf14601ed79460014eb45c5e96345b9be8345659483455dab8645375c3844ff99d644f364bd44d00fbe449cd8e944797093447894d04429bd9e441cbee143ecaa9343cab73043b1e66943a0413b4379bb71436d21c54354c5cc432eb7d442a41218429dfa8b4279be3742436e0941ee120641df4a2f41d8e7be41b06365
| 8, 7 => 0x57c2535a570bba4b5708d7b456b80a7f562ba0d155f1f5f655e5be6d55c7212755bdbdb855a7d8bb558f1149555e657854fcdd1b54e144a954c9c50354a924f6549aee90547de7ae53fdafd953a491e0539ba3725373877353655a82533fca99533a48e55325d67d5310e3cf52b615aa52a54c9552a00cbd5280cb065274006a5265b5da52302b285179578f516681b25142d9e2513260395115791050ed0f0250e8d52550a71a95509a75ae5095ad0c5070ea0c5060c42d501125b04feda9404f8336ab4f4b8eaf4f44e2454f09e03f4dfefe784df760f34d8820a54d85aaed4d7d10134d5c1d6c4d5189744d4cc6984d2997b24cfe41334c91d4914c82ff22
| 8, 8 => 0x609fa22d606e26d16064c6ba606094e160577c94602ecfe760297a8d602294d4600291ce5fe58a065fcaaa5b5fbd89db5fb410995f4beef85f32d7fe5f2d05cb5f1da7095ef2ffa25edff8535e54ea6a5e1719f45e04bc2c5dea3f835db874785dac17c55d899b745d26c8885d259dad5d1a24855d13d2d45cf6b43a5ce98a335cd3a3785ccfd6855cc63c8b5ca126525c9df0a55c8a91cb5c84f6825c3529ec5c2df6565c1f92535bc62e085bb07ba45ba0d6f05b8664f05b69fb4c5af69b395ac883415ac2bdd15aa083165a9efa375a02c757590fcb6c59071b0658dcc8e05888abe25884bc7d58835dd858793242586d80c95809c1c35804a27557e62651
| 8, 9 => 0x6bb4926f6baf563c6ba7b7c36b7488136b56c53b6b079a8b6aff3ca26aeeffe26aa4d6ae6a78286e6a6da5366a6acb866a6812cd6a48cbab6a46b8846a3d494a6a3c933b6a22cef46a15d03769fb96a6698bccf06983dcf76966331b68cf1bbf6892f403686b18c1682bfeef681a341667e7235c67c92c8d675b6b07674321df66da86ec66cc8f4a66a241f0666e14956656d03f6639be7665a19c17654fbc2c654bd6ac64fd5ca464d43aec64a8d99a649e550a6478bd5164737a356466d632640d7c4863c3dd1963ab812063414cc8632cc5bd62c91e8a6275f97a62434ce662261b1a619187d2617723aa61769d33617039366146425661396d0860ec1faf
| 8, 10 => 0x76634029765ddd0e761ddc7b75d93dbb75800e4175740678756eba80754b13bf752e722374e44ef474a29c50748785c17482d78d743fb6dd741511a773c1703073b146497373072a73611b2b730cd0fe72f46970727991e6724f051f721920ec71c02d0371b77d337189faf7718944e87174c4037165c2347149479a7121f86e711a110070cc5d0170c0338170b46ece709371c6705df93970561d6e7027a3286f8519926ecbe27e6ea4696b6e8fd38c6e5600656e4a0a9d6e465bb16e4586ba6e089db06dfe710f6dde67116d7024346d4a9fa66ceb863c6ce88fe56ce300d06cd5f1d46cc85ffa6c2c1c146c20ec996c102d726bf756046bed48006bc8268f
| 8, 11 => 0x81f364f781ee806181e94c2481dcbcaa81d50d8881bdf17c81b02cbc819cfdaa818aa94881554ef68151889281243dbd80efac8f80ed22a680e9a90980d369d080a6b6008017d8a28014452f800362678002a3cc7fcd13147fa5de957f847c737f38a6dd7f0599287ee46b817ed5da367ec61fbd7ec3fc897eaba5be7e1866a67e0f4bf57dfdb3cb7dbb1f2d7d444f657cc6b97e7cc0b8257cbe966b7cb11bd57c3588bc7bc0327d7b460c137ae023937ada55ff7acea8d27a39cc7f79c324ca795ebaf67932186c792a8503790494b778f2453078e4c853786b38fd785b5dc9783ce1a578190eae7818816977dc886876cdbb4976b284f47682c8f97672650e
| 8, 12 => 0x8bfe73178bc45aa78bbd781c8b9428508b8c730b8b88d8878b80563e8b3e72138b23a5348b090faa8ad87bbd8acd4c428ac804728a94049e8a6515218a605d838a01a7df89e00c0f897f6bf789636f008951e17d894016a4893f59a58936793f8921bf35888e48928866cd2e8836caa788303ca087f271d887e661d38756dac2873f53ac87310d22871f32c0870cbf0686f9c36f86e0b01586c693bf86b277ca8685588a864ad3db86274c98860f975385a3252a855d85228558b1f4853625bb85335ed684d153e2845a0347844dfbc08415492a83d30bc383465b70831fd9de831335db8312bfd882fba22f82c95b0e82c7a00d82838e12827a0b3f8212023d
| 8, 13 => 0x9574fe7895410b84950f9fd294eb7a5a94b1e40394a6dbda949672319428207793f5546b93ebe9d393c9c27e93c101c2934df289934028149318fcda92ec168692cd07eb92c17150928250db92645da19241d580923fe26a9214429992037a4e91d812cc91c97d0b917bfffc9170cc5491263cdd90cd77e3907353799063dcdc90365aa09035a4918fce73958fce58178f8d17918f7cee4d8f6d49d08f3313808f2a66ff8f1eaea48ef76e188e8aa2648e6c051e8e6003538e5b4b4e8e5380048e46751c8e03496f8dd01b918da3898f8d8377b98d53617b8d49c0848d4241908d17d27f8d0c501e8cf73bd48ca1ad308c5732668c2457bb8c1d527c8c09a0b3
| 8, 14 => 0xa1795844a173ffb6a1521810a12a2524a0ee5034a0921a63a04741a99ffc99e99ff8600c9feb22ce9fcc85889f94292b9f8f62319f63c9d99f2b29c29f178a5e9efffe3a9e9e17279e7ab4539e6607499e644a539e4af2179e01e06a9df4a0239db68ca59db0101a9d52b7a99d32e9059ce6e8149c5c517f9c4fe8a59c24f0b89becf7ba9bd702429b5a68079b40d5f39ac893a99a9fda0f9a9087d39a8ab2899a38c8339a0aaae199cf0288998420119962392199502bfb990d2d5f97de781597c00526976dc038971798a69713225697065fe89703a59496ff757496d9844d96b9fb7d96a84686969de2ce9699e906961b8ce495cac1cc95b8b6cb95a031b1
| 8, 15 => 0xab276d9aab14ce56ab0f4a7fab03ad1baa95efd7aa738b32aa64cc29aa5343e5a9dd19f3a9a58bb0a974641ba9451cd1a921b9fda8bd8882a88b301fa83d1d27a803fbcba7ec764da7ce1edea76c5c45a7507ec3a73d757ba72b020ea7193735a703a096a6834b08a65d6b22a6464af9a61ea928a61b69e9a5eac8d4a5cb9269a5c9c859a5b44076a580fe56a52278f2a519a0aea51566d1a4fbf16ba4d3ac41a4c82232a4a6212fa487fc17a46bd35ba4574e54a4085d4ba3d43e45a3d20e19a3c1e29da320434aa3181a7ca312892da30c7f67a308d671a2a187e7a27d84f2a24f5580a24a204ba23fb0cca233f86da22bc8dca2206eb6a20cc12aa1d76436
| 8, 16 => 0xb6a28b26b66c64cfb595de88b56b2d6bb5665b26b5237855b517bffab4b245ebb4a1113bb4730997b472d8f0b4651674b442a527b3ed40d4b3a4adddb342d1dab2d6d7e1b2d48020b2720a49b26afdedb2618003b243aba0b220385fb1ec87bdb1c7cff2b1be8125b1858461b17ce436b129cba0b1003524b0fe28d3b0fc6831b0d54851b0ca0ecdb07a3252b055cd3db0411f2bafb2f69cafa80d7eaf812253af7569f8af64a888af55208daf15b01caef8356aaeaa3b58ae9ae112ae6e8e16ae5fde84ae3243f1ae0f37b3ad6189a3ad56d1fead273f50acf9cefeace93808acce13daac205deeabe3bc05abe32e5faba82215ab7c880bab57669aab569678
| 8, 17 => 0xc2a17eb2c29b8c5cc29377b4c2769c49c2720abcc1d01398c1b393f9c18b93cec1832a47c120e7d1c10f927cc0d11b9cc09985dec0844eeac02340dcc019d9acc012ef38c00ac5d9bfcb11f3bfae409dbf8a80dfbf618e58bf5df39abf589181bef4d27bbecabffbbe3dec23be34b62dbd599584bd0dfbf6bcbf85afbca157dcbbff1752bbf28bb7bb7220ccbb54cd05bb5056b5bb04c93dbae16dddba8361ebb9d2ac68b9905d4db9663fc6b9504dceb94cd431b94703dfb920b9a4b8a746f4b88e04c3b87f161bb87b6231b8094a93b800e150b7fc8ba4b7e64b6bb7e3cb72b7a27eeab7826dcbb739cee5b7294ae5b6ff01dab6e80480b6e5c2aeb6b66a8c
| 8, 18 => 0xd0029384cfd62b49cf92bec5cf2bc84ecee20bfaceb9902fce88ff45ce19e26fce110831cdad8d52cd75c1b6cd656d9bcd24cf2eccc8361fcc1ae4bacc0b533dcba81102cb51e6eacb29559fcadabd9fcaaa86bfca8a6ebaca5ef2c3ca44cdc0ca33d547ca05cf67c9f5defdc925a094c9112bd2c910e0a0c86eb22fc7c7325fc7c31799c79430cfc78ab2e5c77243acc75fa0e5c719e09fc6a244dfc69cc3e3c652fe82c64b7952c5c596dec5b68ca3c5a155afc56d67f5c56c2225c4fa1021c4e8c8a2c4e818b8c497287dc496be8fc48ddb6ac46cde62c45de2a8c43f30e0c405353dc403d142c3ef3f91c332a3b8c3183304c3144c49c2e018fec2a7e6fa
| 8, 19 => 0xda33301bd9d76ebed9a38f85d974a008d933cd49d9008749d8894051d875befed850d2ecd83c1423d8143714d804743fd7c83129d7bdf21ed7800639d74f4531d74c93a3d742fb1ed742106bd73f36bbd6f9467ad6d7038fd6a6c461d6a60ce1d6910ff9d67d8c72d65a4c9fd64ede93d62ebda7d5e4bf92d5c98f56d5b00773d58f7a23d547f3a9d541111dd4ebd36ad4a6c69cd42b5547d4178d14d414e7ccd3f166c1d3ed928ed3b370b2d308bbccd2fb7cf3d29d12e3d29a66f4d25e903cd23fcea0d20021b2d1ff374ed1d46408d1b2923ad1532385d13c1336d1367df5d10ddfacd0f27efcd0b7c292d0ac8891d069a5c0d05ded65d05d924dd009b1f0
| 8, 20 => 0xe53fa432e51559a2e4a4ec5ae495ec34e48a395ae4742c6ee462ec4ce3b666c1e337ab5ee3193e0be2f46be1e2cd579de2b89705e2aa8adde2a173c3e281be0fe2673528e24fb2fbe23b25cee21b4a83e1fcad3de193f18ee1142212e10bc449e0a8a4dee095db65e07b19cce069aa8ce0552c7de047725fdfdd55e8dfd66b74dfb4aeeedf7a62d9df7a4d56df6783d8df5f79fcdf5036e0df45e587df435f83dec0964ade949838de91a6cdde8faccbde6d3798ddee7c35dd76e809dd71d824dd4f2f28dd4e50e1dd164103dce115d6dcdfa678dcd001c4dc6e366bdc362477dc2018a5db7c98dcdb7a1313db729679db6be558db4bc46cdb00225fda3ae216
| 8, 21 => 0xf0594ed8f0295541f02189f7f01364eeeffee0bdeff02d35ef6cd2a0ef645646eefaadb5eedc106feecc6bbbee7354c0ee22d07fedc043b5ed9e1cf5ed4e6031ed1ef173ec4f3617ec0d1212ebaf9df9eb8aac9deb84d551eb837f81eb3178f3eb1c58b4eb0a1485eaf8d493eae88f97eae12a0eeabf7ad6ea5c8abbea304d79ea02152ee9fe4693e9b46bc6e9b3e6d5e9af64f6e9a14c28e99ac8b4e957359ce9495eeae8e208bee8d45cdce8d36d86e8c7cd62e8ab9b06e8a37b88e8241411e81dedb3e80744cbe7f5568be7d4b9c1e76cb9c0e72b8f15e70e37b4e6b43585e690ef4de6516b48e613307be60d47f7e60c008ee60683a1e5cba188e5bca11d
| 8, 22 => 0xfb5c8789fb5793bafb45c8e1fb407053fb0926dffb01cc92fa9ce71cfa8c12f2fa1e2bb9fa185c84fa13f327f9f82415f9ac8208f9ac3e51f9781cd8f95d9a0af95112fef8f4b3def844f800f7aed2e2f7ace6f2f7391113f6b9844df6b107f3f6b0d3e8f6a3314cf6585a88f63a8cf5f637da35f628c21cf5ee674df5b9f3c6f58fcd6af54b140bf53d6fa2f53b3863f51bfc7cf4db1d50f4985656f46a308af462fd60f417b47af3e6407ff3e24c8cf3d7ad19f39786fef3905b85f37bffedf34a8132f2fbb7cdf27783c3f24e3c90f2354144f234bc7ef231f057f21c0a4ef20dc2e9f1e63a07f1854842f149f7f4f10e7de6f0ecb897f0e40943f0872a72
| 8, 23 => 0xffc081bbffa919b7ffa6f234ff9a1ad7ff6b6315ff56a0e6feed2ba1fee8adcefee86221fed88958fea01cdefe9de840fe64ab74fe5f6b76fe548ae1fdfca068fdb5efddfda50c35fd47beaefd3c0c74fcc07068fc58bc7cfc491001fc41b505fbfed234fbfab08afbc2a0ac
| 9, 0 => 0x294acd3d28dc5e1e289a9ee7285fdabd2752066c26f1625d26401c1a261d4b1c24992e3423b91f4a2312c8362237b6ad21e7e39f21e0f92b214ded3a209a3a821f9367ba1f59bcdf1f435eee1ef6d8321df5c1711d6438c71c8b89a61c0cce43197bced7194d88d518b19f4816b762c8149a928d148d8e2614219a5b13d838591346a0ed131fb43b11a8177611066d0110c01f130f5183430f0b00f60e756d950e28b7e30d81d5510cd4e8ae0c847cd70c05c1740a86ba2c0a501f610a1268bf0947228808fb908b08a3a6120824eaaf06f015ab06a1b63405fe996405ecce8b05b02c8905a8d23c051a398c049f29bf039bb98801e016bd017a7de500ff6032
| 9, 1 => 0x5196843950a71a95508a08cc4ed0c3484ec3c48b4e14276f4dfbcb764d7d10134c9517b04bf93f014bf116334be1d2284b7a839e4b04c49349ab50f849203d6048bb709c47d8f9f1477712de4746fe904723edce46dadc2146d40f6e46890bd14528e45c44b08622446204ed44193cab4369838a425a0c1941a4a88e4074225c3fdf5b9f3f76de853f469a2b3e4dfa2f3dc3d1c93db50f5a3d32b0d13bb6cc083b82aa8f3b3d59583ab10e833aa1b16539a6739a39801e1a35f0ce3635e54bd535c36d64357aa8e735550ee934fd5372349b9d9432cdfa0431fabaec313fc8e53130f376300a08d92ef19a632d2ba4022cee44e12cca088d2adeea932aae093f
| 9, 2 => 0x7bc58cfa7bc116aa7b760e9a7b7362ab7a2c1f3c7a280f4679bd942679a953e378c15b80779a0ada77928be6776f65a4764ebd6d75fdcae5754bdc587511d13074e44ef474e398e5747c4c6b742ae2a173b3b95671ea27896ff2dc566f8670116f7b40966d7024346cde30f46ca0662c6bed48006b7488136a8c8fb06a648f8569e1532a68fbf01468318d3867dd921467cdce3267c12a2f65be8c9c659da0e36383ce8a62aba81f628d2bfb62695904615f102960e2464a606e26d15f884a535d5d1b545b1ca7575b0bd16259d563e859022cb8587ad1f6579b78f25738da3b570b2e6355ffa09255a70f9154b85d2353dc1746533dc7e0521e188851abb55d
| 9, 3 => 0x9df4f8339d931c309d3bf9179d2956859cde740e9cbb48439caa7ff89c7082b59b507f7a9b1a59239a144f7a99d16ca999c5b44e99130ac8990250f898fa85ae9845ce5798012fd797f0c62e97827474969a7c11963378b596275be8940a74aa9328c792930dd2d892d7424a928d677d91ad589391a0c91991053e4690ce524290adb57890048acc8fe7336b8f69eb048e22586f8d3a600c8c9a6aa18c7c13328b7a6f7a8a7986bd8a4ce43f89dfac878981a0958954158388b6519f87ba73bb86a0af6d86274c988621f40a850f202e84e0d22983d91e1683123ea78129cea381196ab8810a45d3801b0c227ee6bc877e6875da7e5a57b67e1a0cd47c8c6c69
| 9, 4 => 0xcac0df56cab9f4e2ca04f944c910e0a0c7f1128cc7c7325fc7b836a5c7668b59c6a9cf1dc5fbd2afc52a6795c3f3d9dbc27b7ac6c1d0508fc18f0a2ac14990d0c019d9acbceab14abba73acebba36ddbbafcd2e7bae824d5ba59fc46b8d9499bb8c58168b7fdd7a8b7751984b71476a9b5bbd400b4ca3976b4841f9db44b7e13b36385b0b2befc85b21361efb1e47b25b10d15f9afc0a658afbc6c7baf7ab1ebaf38630eadbf2026acea348caca763a2ac205deeaa738b32aa1b5c49a9451cd1a7c62758a78a5cdda67e07eca531b833a4d3ac41a2857dbfa251188fa23695c1a1be9e50a14f4c30a0ad0ba69fb6a57c9f9280049f31563f9e92ef7d9e14341a
| 9, 5 => 0xf137f4f7f0f870f2ef09f1f6ee646882ed519087ed0e3ad2eca3b2e7ec2dc183eb4faa88eafc3227eac70dbdea0e8982e9f73c8ae9ea652de9679bf4e960d79ee938ac77e916f51ae899f82fe7f5568be7cfb1abe710babee691ff5be612eb02e5f2ca16e5aa06f8e586c52fe4ed3172e46e760fe3a15d54e3867dace1ea00c8e1015249e0a8a4dee088248be0709500dea61869de5a765cdc5adb46dbe70567db5ec83cdaa9992eda31578cd9eb63f6d9b4a09cd9b29c29d98911a4d76f3bc9d6c9fea2d581c349d57160a1d5317464d505f86dd4acd511d3b7e64ad26e3809d05d924dd0485b59cf8f1e62cee6368aceac3ae7cd1da1f3ccd20865cbb69826
| 9, 6 => 0xfebeba24fea01cdefe37612ffd8220adfd1e896dfc3e5639fb8b0eedfb0926dffad87eb7fa13d84afa0b5bf0f9831619f9737165f96ea8c3f8ea2167f7c48487f6560bcaf62a852bf5d73ceaf58f9541f44851d2f37a7330f34a8132f2fbb7cdf213bf6a
| 10, 0 => 0xf6d4c72df6560bcaf56e1367eb4faa88e94d1e13e68e0b11e45ba646d3b7e64acac0df56b9df68b8b74e694caf7ab1eba9d85be9a5f78524a2ecd4019a10f0ae9428a63f90ce52428981a09587337213866c92a4846499d0824110847e5abf007785369e65c3ad01647c6992604e153b56981bdd521e18883be6ce8f35550ee92db9cde02bf4f2e423f48e7f177bee5809472288
| 11, 0 => 0x9428a63f
| _, _ => 0
def dictB : Nat → Nat
| 0 => 0xeeeeee00eeeeee00ff888888ff8888881111111111111111fffafafaffaaaaaaeeecececeeccccccffecec00ffecec00ffa0a0a0ffa0a0a03333333333333333ffaaaaaaffaaaaaaffccccccffcccccc0077777700777777ececececececececeeeeeeeeeeeeeeee888888888888888855555555555555550f0f0f0f0f0f0f0f00ffff0000ffff00ffaaaa00ffaaaa00ccccccccccccccccffffffffaaaa0000ffff0000ffff0000ff00ff00ff00ff009999999999999999ffffff00ffffff00aaaaaaaaaaaaaaaaffffffff00000000f0e0e0e0f0e0e0e0ffeeeeee00000000ff000000ff000000f0f0f0f0f0f0f0f0cc888888cc888888aaaaaa00aaaaaa00
| 1 => 0xffffff00fffffffafafafaaaaaaaaaaaaaaaaaaaaa0000003f3f3f003f3f3faa00aa00aa00aa000055555500555555f0a0a0a0f0a0a0a0ffff5555ffff55555555000055550000ffffffffaa00aa00fafafafa00000000f8f8f8f8f8f8f8f8ffeaeaeaffeaeaeaffecececffecececcc808080cc8080805555aaaa5555aaaaffc0c0c0ffc0c0c000000000ffffffffeee0e0e0ee000000fff0f0f0ff00000000ff00ff00ff00ffeaeaeaeaeaeaeaeafafafafafafafafaa0a0a0a0a0a0a0a0fcfcfcfc0000000055aa55aa55aa55aa0000ffff0000fffffcfcfcfcfcfcfcfcc0c0c0c0c0c0c0c0fffcfcfcffcccccceeeaeaeaeeaaaaaaffeeeeeeffeeeeee
| 2 => 0xaa888888aa88888800333333003333331313131313131313ee888888ee888888ffaa0000ffaa00005555ffff5555ffffeeee0000eeee000015151515151515155555ffff00000000ccc8c8c8cc888888cc00cc00cc00cc00ffff000000000000111111111111ffff55ff55ff55ff55ffffffffffffff0000eeeeeeeeee00ee00ffffccccffffccccffaaffaaffaaffaaeeccaa00eeccaa000505050555555555ffffaaaaffffaaaaffccffccffccffcceeaacc00eeaacc00aaaaaaaaaa00aa00555555ff555555ffff00ff00000000001111111111ff11ff00ff55ff00ff55ff0055ffff0055ffffff00aa00ff00aa00aaaa0000aaaa0000005f5f5f005f5f5f
| 3 => 0xeeeeeeeeaaaaaaaa3333000033330000eeeecccceeeeccccff555555ff555555dddddddddddddddd4444444444444444aaa0a0a0aa0000005544444455444444ffff9999ffff9999ff99ff99ff99ff99f8f8f8f8888888884444888844448888aabbbbbbaabbbbbbccc0c0c0cc000000cccc0000cccc00004488448844884488ffffffffff00ff00eaeaea00eaeaea00eeeeeeeeeeee0000ececec00ececec00ff55ff55ff55ff5555005500550055001111113311111133ffeeeeeeffaaaaaaaa888888aa000000ffeeeeeeffcccccccc888888cc00000055ff55ff00000000ee00ee00ee00ee00e0e0e0e0e0e0e0e0fff8f8f8ff888888ffeeeeeeff000000
| 4 => 0x33003300330033005555777755557777faaafaaafaaafaaa2222222222222222ea00ea00ea00ea00ffcceeccffcceeccccffccffccffccffffccccccff000000eeaaeeaaeeaaeeaa5050505050505050f555f555f555f555ffffffff555555554455445544554455ffccaa88ffccaa88eeeeaaaaeeeeaaaaffeeccccffeeccccf0e0c0c0f0e0c0c0ccccffffccccffffffff00ffffff00ffaa00ff00aa00ff00f0f0f0f00000000000aaaaaa00aaaaaaeecccccceecccccc000f0f0f00ffffffffa0eca0ffa0eca0ffecff00ffecff00ecec0000ecec0000ff00ffffff00fffffcfcf0f0cccc0000ffcc0000ffcc0000aaaaaaaa00000000eecceecceecceecc
| 5 => 0x13135f5f13135f5feecceeccaa00aa00eeeeccccaaaa0000aaff0000aaff0000111133335555ffff5555444455554444ffaa8888ffaa8888ececa0a0ececa0a0ffaacc88ffaacc885555555555ff55fffaf0faf0aa00aa00ffaaaaaaff000000faaaf000faaaf000ee000000ee0000000055555500ffffff88aa88aa88aa88aa050f050f55ff55ff4444555544445555fccca888fccca888aa88aa88aa88aa88f0f00000f0f00000eac0eac0eac0eac01111333311113333cc00ff00cc00ff00f0f0f0f0a0a0a0a0f888f888f888f888aaaaffffaaaaffff7777555577775555eeeeeeee00000000ffaaff00ffaaff005555555500000000ff00cc00ff00cc00
| 6 => 0xaaffaaffaaffaaffeeee4444eeee444430303030303030301155115511551155aaaa8888aaaa88885544554455445544ffc0eac0ffc0eac00555055505550555bbaabbaabbaabbaae0e0c0c0e0e0c0c0ff444444ff4444447755775577557755eeeeeeeeccccccccfcfcfcfccccccccc1133113355ff55ffff111111ff111111135f135f135f135fffffaa00ffffaa00f0c0e0c0f0c0e0c0fca8cc88fca8cc88eeeeeecceeeeeecc0033333300fffffff000f000f000f00005050f0f5555ffff8888aaaa8888aaaafafaf0f0aaaa0000eaeac0c0eaeac0c0fafafafaaa00aa00ec00ec00ec00ec00003311330033113355ff000055ff0000aa000000aa000000
| 7 => 0xff005500ff005500faf0aa00faf0aa00bbbbaaaabbbbaaaaf0a0c080f0a0c080aaaa0000ffffffffffeac0c0ffeac0c0aa00aa00ffffffffeca8eca8eca8eca8cccccccc00000000fafafafaaaaa00005555005555550055fcccfcccfcccfccceca0eca0eca0eca05500555555005555eaea0000eaea00001133113311331133ccff0000ccff0000e0c0e0c0e0c0e0c01111555511115555fafaaaaafafaaaaaaaaaaaaa8888888800113333001133331111111155555555eeee0000aaaa00000505555505055555eeccccccaa00000000eeeeee00eeeeeefefef0f0eeee0000aaaa00aaaaaa00aaff550000ff55000013ff13ff13ff13fffafa0000aaaa0000
| 8 => 0x5500ff005500ff000055337700553377ec000000ec000000fa00fa00aa00aa001111ffff1111ffff0033557700335577fef0fef0ee00ee00aa00aaaaaa00aaaa5577557755775577eeaaeeaacc00cc00ffffffffccccccccf5f55555f5f55555dd00dd00dd00dd00f0c0c0c0f0c0c0c0ff88aa88ff88aa88ffffec00ffffec00f0808080f0808080fac8aa88fac8aa88ffeca0a0ffeca0a0fcf0fcf0cc00cc0011ff11ff11ff11fff0c0a080f0c0a080ffffffffaaaaaaaaeeeeaaaacccc0000faf0f0f0aa000000ee44ee44ee44ee44faaac888faaac888ddccddccddccddcc3333333300000000ececa8a8ececa8a8fcfcccccfcfccccc1313ffff1313ffff
| 9 => 0xffffee00ffffee00dcdcdcdcdcdcdcdcf5f5f5f555555555ffeeff00ffeeff00eeaa0000eeaa0000fa00aa00fa00aa00dd55dd55dd55dd55fcf0cc00fcf0cc005555555555550000a8a8a8a888888888eeeeeeeeeecceeccee00aa00ee00aa00dddd5555dddd5555ddddddddcccccccc55555555550055005555555577777777ffcccccc000000005555550055555500ffaaeeaaffaaeeaaeeeeeeeeeeeeccccdddddddd55555555a888a888a888a888a8a88888a8a88888ffeeaaaaffeeaaaaffaaa0a0ffaaa0a0555555555555fffff8f88888f8f88888ff88888800000000dddd0000dddd0000ee00ee00aa00aa00ffa0aaa0ffa0aaa0ddddccccddddcccc
| 10 => 0x5500000055000000fcccf000fcccf000ffaaaaaa000000005555555544444444d5d5d5d5d5d5d5d5faaa0000faaa0000bbbbbbbbaaaaaaaa
| _ => 0
def stateB : Nat → Nat → Nat
| 4, 0 => 0xc030280400a040180802005
| 5, 0 => 0x360582804095000d4040d0383d400061a0340e0f50305c0605068018000b01024562e50001804300c0ad40c33018081a0060302064021881d80006050c0301050203806020681d80c2f070081a076000280409128b94000605824202b50303806020980580c0b050905a0760302c580a120858000605898301050001804091589540c0e01808540d60001814090809540c16070080207600018520d1403d40817018081a0060009c040d0383d4000601098302550001848230383d4000603860200f50302c440a0108580c200180802006000183c020987d4000604078041d50302c380a0106d80c1a0c8081a0760001804110c03d40c160b83804136030581c020981d80c0801814020760001810020985540006010500e0f50001804130903d4000606844200f50303806050681d8000c058280409500018100301025410040180802076
| 6, 0 => 0x1810160b80826c000602c1402090758000a0115c221812b01810160c8081a0770302c580a011580ee0005828040d241318000625828920d0830000c030104c3e126000189455088404ac0003020060209075800060580828072230000c0b010344c1860001816020984888c0001044302b128b980054050081a0729b0000c4e011483025600018061f0681c20c00030280407180618000a088602025173000a20605828040960002c143e011401ac00000181a070803d410040b80c040d03b800000627938044d5000d8160a010483ac00030380602068458000b050081a3d263000000625928044950002c143e0112030c000302004110c0fd80c0e018081a070c3818102f0b8081a07700018160d0884088c000300c04072386180c0e018081a0103b8181003010340e1570002c2612080ac5cc0005918040d0391580006058080e0915b0000c160b8081a0060001804072086088c00030340e3b0810d800062101c82180830000c110c04056256000182e030680020c060400c040d03901c0c080b80c041300b8000c030107c1a116000180407000607ec0005808241d158b98000b050f8043d0c30181003010340e3c70001814020983460c00030081a3b1d09580000030081a1107a8000c38010dc302b60001816020389830c000302c14030102580c0e01808720d03b82c080a018080207700018040d038601ec000104c242b128b9800061c0286e180830185e03010340e007
| 6, 1 => 0x2c143e011b41ac000305c043b0c0958000c0582822180830000c0b0f008262b60001806020a1b00ec0003090040d0383d80006010340e1107b0000c6b011a8302560001810030886020c060405c06050681dc0c03010340e0034b8000c0b0f028261060001806020f81c30c00030080e5d1589580c0b30008c60d03b8181668050081a6770302ccc0a011940ee000001804070c03d4000605808225d15b0000c03010a81a006000081a64088ac4ac06040cc06020681dc00360582822180830000c0b05008122b600018161e050083ac0003020160a0102580000030203c0209a8000c0b01044304460001806070006020c000316c140203975800060590822180830000c0b0f00826636000181402068c030c0000018160d13041400060f028041312b01806020f9881a0770302cc20a010340ee00030080e3b0c10d80c17018081a001d3818c00a011641a077000182e030100030c0003860202b128b980c080b05c040d2fb81806020681c005e700018160a0110412c00030581c020681d80c0b0500c0a0103b81806020681c003a70002c2218080ac5cc06040c832020681dc000605008225d12b0000c0206904563a600018164e2906020c000302c140209971800060700c1a070830000c5b0101ca418600018164e2683420c000310804072d061800060f02804132cb0000c0803860203f60302006020681cb0e0000018040d13095400060180800110c30000c0b0500826156
| 6, 2 => 0x302c3c020998c0ee000002c1402048b940c0b050085a0d03b8000c020a04456256030582e0e010340ee000302cec0a01025800360582804072eb0000c0a01044304360302c580a010841ae000001814021806140c0e018081a2303b818400e018081a0770002c04640886056c000302c840203975800060b808821815b0000c4b05008825d60001804130681c1ec0003028ea0209895800060b8288218083018160a0104cb80770001896022d06056c00030081a410891180c1e05008265903b8000c0a010346074600018960a2d06020c060400c040d3981dc00000302c040915a8000c0206800223f6030202c170104c0ee060588814023901dc0006040081a070ab0181019010340e407000000c0b0502420a000313ce211080ad8000601034460707b0000c0b050081225600018160206898e0c060b80c041306801c0c03010340e000eb8000006058084c1850001810020681c80c0604064040d03861c0006010340e1207b000de0605828040960001814020a01c86c000316c0e3b0c04180c03010a8dc0d03b8000c0b0b8ec301060001814020984886c00058781402098b980c160180826070038000c0b359a830106000000c0a010244aa060b80c040d11801c0c200b80c040d0038181c03010340e3a7000181c030101c30c0000018040d180ad40c20018081a070038000c0b03860204460001896410c04056c00030281a110810d80006270ec301012b00000060503460105
| 6, 3 => 0xc29010340e0f6000081a57088ac4ac000316c14110c041800060406404070c30000c023d9e85625600018040d038401ec000504c2410128b98000601044302b12b0000c0a0101c12256030202e03010a81ae06058701402069e5c0006050081a2318301810160b8080207700018040d038a01ec00030200414038fd80c081000c040103b818162c050083607700018040d1d84486c00030200413090fd8000d0884056251730001402090744a2e60001816120e84056c060b80c040d00061c0c08018081a073c38000c7705828040960305c06020680400e000302c0413068998000609848202b12b0000c0a03860204360001806020680074c00030201a11080fd80c080c8081a3103b800180b050080e5d60305c1c030104c1ae000302c9c021d9758000604078060209b0000c0209074562560001816750104c56c0604078040d03855c0006058081a2313301816320500862077000181a072084088c060700c04130681dc00060400c04072eb01816170f0280413700018160a010ec12c060b80c043906801c0006050483a1012b0000c0d03800203f6
| 7, 0 => 0x181692050080e1870001814030104cb212700018040d0384456257000181602088605625700018160209988242b70001894022a81c502570001816910681c202b700018160203968302b703240b60a0123c1a0780302cc00a0104c1a07800018148e0386020257000000c0b01034763a6000006c0b0503422106000000c5b0501c301060001816020681c563a7000191a0b06844202b70001804070c1f85625700018140203a30302570002c1402459b41a07700018160a0118cc412700018160a088602025700018040d038ad142570302c1403010340e408000000c0b052240e1060302c1403010340e888000181687050081a0770302c2e0a01808260180302c580a010340e1180302d0c0a010510a078000000c0b01034224460003016023e8340e2b700019080a010443025700018160a03968301070001810030104c0e1870302c442c050081a078000181683010340e2b7000000c030681c0010600018160a0394830107000d8160a0681c3010700000160209848562e60001816820500822187000000c0b21034221060302c1403010340e3c8030202c03010340e11800018160d038dc202b70001814070c1f820257000000c02038605625600018040d40844562570001816022c81c302b7000d81402400340e25700018047f0681c56257000000c5b210081a07600018160a268340e1070001814020688c0e4370001816020681c3044700018160208860fc2b700018960a0101cb418700018960206904302b7000181a071d8405625700030160a3e8340e107000000c0b011ecf42b600018160229044302b700018167c050080e187000189c02068ec30257
| 7, 1 => 0xc6b01034d4256000d8160a400340e107000000c5b0103476116000182e0a0681c20257000000c0b2100828076000181aa5038405625700018160a012902218700018140209a8c242570302c1403010340e4c800018160208a84302b700018160a4a8080e1870302c5817050081a0780002c040d088dc562e700018161701034222b700018160a01044303f70002c140d038407e2e7000182c0a010342225700018164e068ec30107000000c0801834221060312d440a0103482188000000c070c040562560302c5e17050081a078001bc160a0104542187000000c0b2100826126000000c4b050082841600144160a1f008260d700000160a01044302e600018164e069c476107000181475010340e257000189c0240034762570302c1403010340e158000180602068445625700018160a5000822187000000c030107c1a07600018960a01104309f700018160a0101d3c1870002c140d1d844202e7000189c0a010500e25700018149d01034222570001810030681c30107000001402088604a2e6000181402088613825700018166b01034223f70302c06021526c1a078000181402098340e4370302d3442010340e28800018047b0684456257030202e030103446078030204017018081a07800018160a0101c825d7000189e0b2700876187000189c0a0104c2425700018169903860202b70302d3017050081a078000000c0b08860202b60001814024b83422257000000006010340e0f5000181403068442025700018040d08a585625700018048e038605625700018160a4a80822187002500c0b050443010700030160a0104c0e18700018160206845262b7
| 7, 2 => 0x1814020983422257000000c0b0681c2044600019080a038602025700018160a010340eb17000000c4b06904202b60002c140203948302e700018160a0101cba2b700018040d03ac056257000000c4e068ec2025600018169a210081a11700018100b050080e5d70001816820501c3010700018040d090445625700000de0b230082612600018060203904302b700018160a010340eaf70001814030104c2425700018160a0104c1a8a7000181402068455c257030202e030104c1a07800018160a568081a077000181a07088405625700018160a012b0221870001816025584c242b7000181402038483a257000000c1701034762560001816070c1f8202b7058102e0a018081a07800018960a011f48218700018160a012a81a11700000180b050342210600018960b01044302b700018960a0103482a9700030160a0110422187000182e020681c5625700018140206aa022257000000c4b05008920d60001816540104c242b7000006c0b05008280760002c0602038ec302e700018160a010ec2218700018160a0180828117000191a0b010500e2b70001814030390430107000000c4a011542225600018165b0501c3010700018960a01104302b700018160d5281c202b70002c14022c81c302e700018102f018081a07700018047b0681c56257000006c0b05008261260002c140208860fc2e70001814021d84430257000191a0b0104c242b7000000c0b0529c22186000281a071d8404a2e700030160a0681c3010700018160a2101c3010700000160a011ecf42e6000181019018081a07700018960b05044301070001814a6010340e257000181402088dc30257
| 7, 3 => 0xc0b35834d41060000014070c0404a2e60001814070c270202570001810020681c223f70001816420101c5018700018164a011542225700018140d2a844202570302c2e1e050081a07800000160208860562e600018160208861382b70001814025584430257000181616050342210700018160a010340ebf70302cd00a018081a07800018160a012f81a1170001814970681c2025700018160a012f41a11700018040d11844562570001816025e01c302b700018160a010340ebb700018960a011045018700018160206845742b70001816024b834222b700018164e4003476107000000c080180828076000000c0b27008a418600018160306844202b70302806022c9881a07800019725b050081a07700018160a012e01a11700018160a01808241d70001816070c04056257000000c172d8081a3b60001816b7050080e18700018960a01034b4187000181402068443a257000000c0e018081a07600018940a01044302570002c04910681c562e700018b602400340e3b700000160a08860202e600018160a088613810700018160a0101d6c187000000c08018082612600018140206844d4257000000c0b270089a0d60300c040d039047618800018140203ab0302570001816035a8081a077000000c0a01034823a60001816b4050080e1870001816030104cc612700018160a598080e187000000c080101c303f6000181402550340e25700000160a012240e2e600018160a0104d6412700018164e01104761870302c580a010340e12800018160a011b41a11700018143e01034222570002c140203968302e7000181402038ec30257000181403010500e257
| 7, 4 => 0x18160a010340ec8700018160a010510a11700018700b01044302b7000182c020681c5625700018160a038dc30107000281a07088404a2e7000000c4a2a81c2025600018164a210081a1170001814024084430257000181402318342225700018160a0184c241070001814071d86020257000181413068442025700018040d03b1c562570001804070c0fc5625700018160a630081a117000000c5b0681c7610600019205b050080e1870001816021d844302b70302c3c0a018082607800018160a013141a1170002c143e620081a077000000c0b0b834761060302c14024b851860780001816020681d742b7000181602088dc302b7000193a020681c5625700144160a1f0080e1870001816170681c202b7000182e0a0104c1a25700018160a03860203f70000004070c0ac4a2e60001804070c27056257000189e5b050081a11700018700b0504430107000182c0a0681c2025700018160209a8c242b70001814025f0340e25700018040d2a84456257000d8160a0101c501870302c1403010340e58800000180b050082807600018101e018081a0770302c5816050081a07800018161601034222b7000000c0b251542210600018041303848562570001816160b828041370001804970681c5625700018060d038405625700018160a5001c3010700018160a011400e187000181642010340ec27000181402528443025700018160206b04222b70001814025c0340e25700018160a1d8443010700018160a0130022187000181675010340e2b70002c140d03b00202e70302c2c19050081a07800000180b0500826126000000c0b27008283b600018160a088dc30107
| 7, 5 => 0x18140208a583025700018160a01164c4127000181602068443a2b7000001646011401a076000006c0b05008221860002c140306844202e7000191a0b01044302b70001814020a1540e2570302d300a010340eca80001814020384430257000000c0b05008225d60302c0602319881a0780302c2c17050081a5f80302c1402591881a0780001816d0050081a0770001810030101c5018700018160a368340e10700018160a010340ecf700018040d089a856257000181602550340e2b7000000c030101c001860002c147b06844202e700018160a0101c308a700030160203904302b70001814020a2140e25700018163e01034222b700018164a0504430107000199c0b27009000d7000181603010500e2b70302c580a0104c1a07800018160209834222b7000000c0b21008221860302d3442013341a07800018169a210340e10700018160a660081a077000181a070904056257000180602658340e007000181602038dc302b7000081a07088ac4a2e700018160a03ab0301070302c320a0104c1a0780001816030104c242b70302c6419050081a0780002c04070c1f8562e700018160a01050aa1170001804071d86056257000189e0a011c4222b700030160a011f40e187000181402628340e257000180413068445625700018140d089a82025700030160a010340ea9700018960b03860202b700030160a03904301070302cccb4050081a078000181602038483a2b700018160a010340eca700018140d5401c202570001814020a03422257000000006058081a26500018960a0132482187000189c0a010443025700028060203904302e70001896a205008fa0d7
| 7, 6 => 0x1814020681db0257030280602519641a0780001814023e8342225700018160a01808f67a70002c1402038607e2e7000000c080180822186000000c170503482106000189e5b050340e10700018160a5281c30107000181a550384056257000000c0b0f0280413600018140206b5c0e2570312c14023eb581a4180002c140d09044202e700018164e0504430107000000c4b01034b42b60001816170104c1a2b70001804ab03860562570001816160681c202b70001816d5050081a1170001816025e8340e2b700018b60a010501a077030202e03010e41a07800018160a31834221070002c14021d844302e70001814a5038602025700018160a03b003010700018160a01808221870001814020681c504370001810020681c243f70002804070c2704a2e70001816025c0340e2b700028040d2a8444a2e700018164a2a81c2025700018160a013502218700018040d038745625700018140269834222570002c2c0a01034222e7000000c4b05034b41060000016070c040562e60001816070c270202b7001440c0b05008241d70002804970681c4a2e700144160a010340e4c700000de0b2300822186000181403010443025700018160d2a844202b70001814d2010342225700018160a0104cda127000000c0a0101cba25600030160a0101c5018700018160255844302b700018160a010340ed170001816970681c202b700144160a0122c22187000181402068453e2570001814023d8443025700018165401044302b700018140d0387420257000187c020681c5625700018940a038602025700018164e010ec501870001804130681c5625700018140d039a820257
| 7, 7 => 0x18960b251540e107000181003010340e3a700018160a3d844301070001814020681db4257000000c0a010342243600018160a013781a1170302c2e0a01808fe0d80001814020998c24257000000c4e010ec3025600018140208861ba25700018143e0104c1a25700018140215034222570001804140681c56257000000006050081a30500018160a0101cba257000000c0b2101c30106000081a07090ac4a2e700000160206990222b600018040708860562570302c2cb4050081a078000182e03010340e0070001816020a2140e2b70302d680a010340eb180001804074086056257000189e0a01324e211700018048b06844562570001814020681db825700028040d089a84a2e700000180b0500822186000189e0a3881c202b700018260d0384056257000000c4b05104301060001814020681c30437000189e0b06844202b70001816c6010340e2b700018160a0107c1a1170001810020688c0e3f7000181602628340e2b700018160a5a8081a1170302006020681c22188000281a07090404a2e700018160a0136c22187000189c0a0386020257000000c1701034822b600018140708860202570001816025281c302b70001816020a034222b700018040d208445625700018164a210340e1070002c14030104c242e70001814630681c202570002804071d8604a2e70002c1a0708840562e7000280413068444a2e700018160240844302b700018140206845b42570001816d9210081a077000d8160a012000e187000182e0a0101c302570001804a503860562570302c660a018081a07800000161701034762e60001816071d860202b700018161306844202b7
| 7, 8 => 0x1806020386056257000181017018081a1170001816020681dce2b70002c140231834222e700019a4020681c5625700018164a012acaa1170002c14071d860202e700018160a01104241d70001884023e8340e4170002c140203b00302e70302c06025198c1a07800018149d0101c30257000000c0b35808d41860001816170501c301070302c140251ac81a078000281a55038404a2e700018160a3e834221070002c04070c270562e70001816020681c224470302d680a0104c1a078030202e03010340e188000181002098340e3f700018160a0101c8e187000181403038602025700018160a011241a11700018160269834222b70001814024584c2425700018160a013981a07700018164e012007618700018160301044302b7030202e0301034020780001816d201034222b700018164e010ec307e700018160a010340ee57000000c0b0101cba2b600018140d03a7c2025703338164e010347618800018160a720081a07700028040d038744a2e7000181603010518607700018160203b8c302b700019205b010340e3b70002c140d2a844202e70001816023d844302b70001816e2050082218700018140d088405625700018160a010500ee1700018160d03874202b7000006c0b0501c3010600018160a018443010700018160208a58302b7000181003010340e5e7000191a0b03860202b70302c2e0a018141a07800018161605008227a70001816020a1540e2b700018160203844302b7000000c0b0101c3044603028063e700081a0780001814b5010340e25700018160a068453e10700018164e0103446527000000c4b01104302b600018140206b7c22257
| 7, 9 => 0xc4f051c42210600018160203b6c302b70001816020998c242b700018160208861ba2b7000d8160a010340ef0700018163e0104c1a2b700018160215034222b7000181402088603a25700018040d1404456257030202c03010340e2880001814020a01c5625700018700a018082218700008260d038ac4a2e7000d8160a0103446117000181402089a830257000182c03010340e007001bc160a1f008260d700018040d6f844562570302c580a010340e79800000180b0501c3010600000a80a011b41a07600018160a0f8340e1070001816020681db82b700018140d089e82025700018160277834222b7000181402098485625700018047d0681c562571b02c1402403b81a078000280407088604a2e700018160a03b6c301070302c3c0a0122c1a0780001814020681dda2570001806020688c0e00700018160a0998c241070001816ec01034222b7000000c0b270ec3010600018160a03bac301070001896a20500882187000181a0720840562570002c1a0709040562e700018160708860202b7000181402098443025700028260d038404a2e700018b60a0101c30dd7000000c0b2500892076000000c5b0101c7618600018b60a010340eea70002c041306844562e7000000c0b0b8087618600018164e010ec302570001814024c83422257000002e0a01034822e60001816170101c302b70001814020681dd2257030280602099640e12800018147d0681c20257000000c080181c30106000189e023881c502b700018960b050080e5d70602c14023eb581a0780302806023fba01a07800018164e0104c1a5270001816023e834222b70001804d30681c56257
| 7, 10 => 0x302c580a010340e1880002c14023e834222e700018160a4c834221070001816020681c2444700018169d0101c302b7000000c4b05008b41860001804c9068445625703020160a010340e58800018160a0101c765d7000181402798340e2570002c140d20844202e700018040d7b8445625700018160a0100022187000181003010344611700018160a010340e407000181698050081a11700018060203904761870302c320a010340e18800018160a248340e10700018160a010340e8870002c143e7b0081a07700018165b0101c76187000d81402038ec3025700018160206845ea2b700018040d0886056257000180602098340e00700018160303860202b7030e01403010340e3a80302c1402488510a0780001816024584c242b7001440c0b050443010700018040d38844562570302c14033a8081a0780001814f401034222570000000060582804095000181402039a830257000000c4b25008aa4160002c040d03874562e700018140240034222570001804070c3745625700018042a0681c5625700018160a013cc1a11700018960a0110476187000d8160a0101c309c7000000c4f011c4222b60002c140301044302e700018140d08860202570001894022a81c2225700018160a0104c3e127000d8160a010ec2218700018160a010483a2b700018140d388442025700018160a011b40e18700018143e0101c3025700018100b05008241d70002c1402068453e2e700018140d6f81c2025700018140206845e4257000000c0a0681c2043600018040d089e85625700019d8020681c56257030280602153c41a07800018169a210080e18703338160a010340ef08
| 7, 11 => 0x18164a210080e1870001816022c834222b700018160d089e8202b70001814020a1c40e2570302d6e0a013f01a078000185e0a010340e2570002c140203bec821870001814024584430257000189c020688c762570001814023181c302570302c2e0a01808280780002c040708860562e70001816020681dda2b700018320a010340e257000181413038602025700018160a011042218700019f45b050081a077000000c5b0118c1a076000189e0b050443010700018160a630080e187000181020018081a07700018160a088603a1070002c140203be47618700018964a050088218700018160209844302b700000a25405008261260002c260d03840562e700018160a089a8301070302c2e0a018082612800018164e0101ca41870001814990681c202570302c1403010340eb18000000c170500882186000181403012f41a07700018160a01051f00770001810030101c309c700030160a0103446117000189e5b050080e187000181402208443025700018160a2c83422107000190802038ec3025700018162c050081a11700018164e0103476f070001816020681dd22b700018167d0681c202b70002c140708860202e700018160a01050e211700018162f050081a117000181017018340e10700018160a0118c221870002c14630681c202e7000000c4e210081a416000000c420103482116000181619050081a11700018160a09844301070002c14024581c7a1870001804990684456257000d8160a012a81a077000181016018081a1170302c06020998c0e1280302c382c050081a0780302c140209ac80e1280302c9c02403b81a3b8000d8160a0104c1a117
| 7, 12 => 0xc4f3881c202b60002c140303860202e70302c9c0a010510a07800018160a47034221070001814020a30c0e2570302c14020f9881a07800144160a010454218700018160240034222b700018164e012a81a3b700018160a010340e4570001814020996424257000d8160a038ec3010700018160d08860202b700018160206844fc2b7000000c17210081a416000181403010510a077000000c38050346e106000181016018082607700018148e068442025700018160d38844202b700018163e0101c302b700018160a010500f007000000c5b0503422106000000c0a010502225600018960a013141a41700018160a039a83010700018040d2d04456257000000c080c8081a076000181403630081a07700018166b0180822187000181402088613e257001bc160a1f0080e18700018160a7f80822187000d8160a010340e1d700018040d290445625700018160a40034221070302c140301034e607800018160a7f0080e18700018160a010518611700018160a06844fc1070001810030104c1a117000180413038605625700030160a0101c309c70302c2c170500826078000181adf0384056257000189e0b01044302b7000181602088603a2b700018960a06954821070302c580a010340e88800028040d089e84a2e700018b60a0681c30107000182e0e018081a077000181602089a8302b70001814026484c242570001814020681c982570001816ef0681c202b700018160206bf40e2b700018160a010340e157000000c0206844562560001816020688c0e4470002c14020998c242e70001810160b8081a0770001896020688c822b70302c320a010340e408
| 7, 13 => 0xc5b05008261260002c047d0681c562e7000183c0a010340e25700018160a210342210700018160a010a81a007000000c020681c8244600018160220844302b70002c1a0720840562e7000d8160a010501a07700018160a3181c30107000d8160a0101c22187000000c420681c821060001806020987c1a07700019320d03840562570302d300a010340e67800018101701808260d700018164e050080e5d7000000c0d0884056256000181016018340e10700018160a010f42218700018160a0101c225d7000181617050081a5f70302c1403010340eca8000000c0a010483a256000181003010340e1d7000d8160a098340e107000000c0b051d4041360002c1402459401a0770001810020681c503f7000181402820342225700019e8020681c562570001a02020681c56257000000c020681c003f600018160a20844301070302cd603010340e3a8000181642010501a07700018160a038003010700018161e050081a11700018140208862062570001804800681c562570302c2e0a018f8040d800000160a1f0081a3d6000181602798340e2b7000181602098340e44700018960209834822b7000181a070c0405625700018160247034222b7000189c02098347625700018160a01052040770001814026b81c3025700018960a010501a41700018169906844202b7000181a7103840562570001814420101c82187000000c38010346e2b6000181402088605625700018048e06844562570002c14024581c901870001814800681c20257000000c0b010340e26600018170101034222b700030160a0104c1a11700028040d088604a2e7000181692050081a117
| 7, 14 => 0x3240b60a010340e2880001816b4050081a1170001810030101c22187000000c0801034223f60002c140240034222e70001814070c27c2025700018100b0504430107000000c0b01050222b600018161e05008260770302cd098050081a0780002c140d08860202e70002c140206844fc2e70302c14020681c0069800018048b038605625700019080a0684420257000000c03010340e476000181602088613e2b7000000c0a0984820256000181003098340e10700018160203904302b700018160a0104c250b700018160a0996424107000189e0b03860202b700018160a0107c0e1870002c140d38844202e70001814ec0101c302570302d240a014281a078000000c080f0081a076000181682050342210700018160a5a8080e187004240c0b05044301070302d680a010340e1880001810020681c303f70002c040d089e8562e700018040720860562570001816590681c202b70001816020681c982b700018140214044302570001814020681cb025700018040d08a8456257000280413038604a2e700018164e012ac7618700018160a088613e1070001816020a1c40e2b700018162f010340e2b7001bc0c0b05008241d7001bc160a010340e4c700018160a01808265f700018160245844302b7000000c5b050082807600030160a010340e1d70001814460104c24257000181602840340e2b7000181619010340e2b700018161303860202b700018165b0503422107001bc160a0122c221870002c14022c834222e70001896022c8340e2b700018160a838081a07700018160a014181a1170001814072086020257030202c03010340e5f800018160a828081a077
| 7, 15 => 0x18160a500342210700018160a011401a117000000c0b010483a2b60001814020681c2243700018161e050340e107000189c02038ec3025700018165b0500828077000000c0a010340e306000181711210081a077000081a070c0ac4a2e700000140d088404a2e600018168e0681c202b700018160208862062b700030160a010501a07700018160a21008280770302d680a01034ca07800018165b0500826127000181402648443025700030160a0101c2218700018960a03904301070001814070c04056257000191c0d0384056257000000c0b050483a10600018161e0500c041370002804800681c4a2e700018160a2100826127000000c1701034823b600018164e010501a3b7000000c020a01c5625600018160a011202218700030160a098340e1070001814024883422257000281a070c0404a2e700018960a01034465a7000181692050340e10703440160a01051860780001804070c27c5625700018160d08840562570001816800681c202b70001816b7050081a1170002c040d08860562e70302c3c0a010340e15800018160a01050d80770001816020a30c0e2b700018160a010483a25700000a254050082218600018160d039f8202b7000000c0209848562560001814026f81c3025700018160209964242b70302c3c0a0143c1a07800018160a018080e5d700018160a6b81c3010700018160a870081a07700000160a1f0081a4860002c040d38844562e7000000c0a0101c3043600018170d050081a07700001280b0500942186000181003010501a07700018164e01034a418700018150c010340e25700030160a013141a07700018160a08860202b7
| 7, 16 => 0x1814022d0443025700018140203c60302570001816020a01c5625700018040d03a705625700018160a0101e2e187000000c0a011ecf42560001816ec0101c302b70302006020681c5018800018160a011341a1170001814028b0340e25700018040d1d8445625700030160a011f41a1170001806020681c00187004540c0b05044301070002c1402088613e2e700018960a3e8348210700018960b06844202b7000000c42011641a076000181602098485625700018040d088dc56257000d8160a0101c30dd7000d8160a010a81a0770302c14031f008260d800018160214044302b70001816020681cb02b7000181603010ec22187000000c4b2d8081a3b60002c060d038ec202e700018960a0104c1a5a70002c041303860562e70001816026f844302b700018160a010340e53700018167c05008260d7000000c0a0104430256030202e03010340e3a800018160a01164221870002c14590681c202e70001814023f8342225700019080a010500e25700018040d088fc562570001816420101c30dd700018160720860202b7000181017018080e187000d8160a01034227a700019205b050081a1170002c14023181c302e700018161e010340e2b70001804070c40c5625700019080a0104c2425700018160a8a008221870001814028983422257000193442010340e41700018160a06844203f700000040d088ac4a2e600018b60a0101c5018700018160a038f43010700018960a0110430dd7030202c03014481a0780302c320a0103462078000199c0b27008761870312c160a01051860780002c140220844302e7000000c4e01034a425600018960203904302b7
| 7, 17 => 0x1810030101c30dd700018160264844302b7000181003010a81a077000000c0b0529c2612600018160a010500e3f70001814020998824257000181721210081a077030200602099881a0780302c14020681c001d800018160290034222b7000000c0b27034a410600018160a03920301070302c400a01808020780001814910681c2025700018164e038ec3010700018140203948302570001816b7050340e1070001814460104430257000181402068463e25700018940a068442025700018160248834222b70002c1a070c040562e700018160a0104c243f7000000c5b010340e526000000c38050086e1860001814020681c74257000181402470443025700018160a010340f1e7000000c42010340e5a60002c1a7103840562e700018100301034227a700018160a010523a077000000c5b05008221860302c063e8e0081a0780302c1402151b81a07800018160a0104c251b700018164e011f41a3b70002804070c27c4a2e7000000c080681c203f6000000c0b05009121160001804071406056257000180602038ec3025700018160a01168221870002c140d03968202e7000001402098484a2e60001896023e834822b7000000c030103400116000000c4f050089a0760001816070c27c202b700018160a01148221870001804df03860562570002c140d03948202e70002c140209964242e700018160a010340f1a700018d60a0104430257000d8160a01034221870000014020695c2225600018160a8c8081a077000000c0b09848202b600018160a8a0080e1870302c1403010340e78800018160a6f81c30107000181602068446e2b700018140208860fc257
| 7, 18 => 0x18162c050080e18700018160a08860fc107000000c0b01044302b600018960a069043010700018140208a8430257000181603012f81a077000000c0b051ecf4106000000c0b050080e096000000c020681c764360002c040720860562e7000d8160a012001a117000182e0a0103422257000000c4f27008e23b6000181a07080fc562570001816023f834222b700018040d528445625700019205b050340e1070302c380a018081a078000000c420101c82186000181619050080e187000189e023881c222b70002c1402068447e2e7000180499038605625700018160d088dc202b70001816027e81c302b700018160a010ec241d7000000c020886056256000000c17018081a006000181016018080e187000001a07080ac4a2e6000181725010340e2b700030160a0101c30dd700030160a010a81a077000d8160a0104c0e1870302c3d24050081a07800018160291834222b700018960b010500e2b70001804ab06844562570001804c9038605625700018167c05008221870002c140720860202e70001814020681c2443700018160a280340e107000189c02318340e2570001816020681c504470002c3c0a010340e2e700018164e010ec30dd7000189e4e051c40e1070302c1403010340ee9800018960b0104c242b700018100301034221870001804910681c5625700018160a7e81c30107000000c0a08860202560302d440a010340ea9800030160a01034227a70302c2e0a01808540d80001816024c844302b700000160d08840562e60302c2c1705008020780302c06023fc881a07800018700a01034223f700000160a010483a2e60302c580a01034e4078
| 7, 19 => 0x181603038ec301070302d300a010340e1180001816420681c3010700000160a09848202e600018140301104221870001a4e5b050081a077000189c0a06844202570001816df03860202b700018165b050082218700028060d03904202e7000191a0203904302b700018160a0104ca012700018160206a94222b700018166b050443010700018160a2c81c3010700018960a012001a41700030160a010342218700018160a0101e4c187001bc0c0b050443010700018160a2100822187
| 8, 0 => 0x2120b05008260d40b80000060500c040720861c00000302c140206b6c22e00000189c0a0681c20257001440c0b050081a113d400000060596c140203861c000005828040d038dc5ce00000181617050081a07700018160a098340e410840000006050340e1108095c00000302c040d5281c56e000302c143e700081a078000000c0b050081aeb08b8000c0b0104cc60d038ae000060580c040d038a05700000018160a012ac261270001816024c8340e1115c0000c0a013241a070909600000050081a071d8945ce0000030160a010340e18700000de06058280e18083800000605828840203861c00066702c1402400340f00000018160a03860fc107000000006058080e1815b00000062582c140208861c00000302c040d4084456e00000d8160a012001a077000000c17050081a0712b800000605808fe0d038adc0000030081aa5038ac4ae00000181654050082612700018160a630081a0720c0000006058340e3b080adc000605828040d2a8a0230000312c160a013240e18800018160a013141a0720c0000c0b01035ee07088ae000000302c1402088605ce000002c14020681c7e2e7000181402098340e2b12c000000605938040d1d861c00000001810030103422c000302c1402470340e1180000000060101c302b12b00000060582804133d845c00000302c140d5281c20e000313c160a01034222b800018160a0998c1a07084000000605008f60d03895c0006058081a07088605700000018164e0503422107000181446010340e1112c00000512a028040d03849c00060582806020981c310060585c1403010340e129000000c0b270081a711db800000b050081a074e0b9c00000302e500a010340ee000001804ab0681c5625700018160a0101c761881c0000c0b010340e810c0ae00000030e014020681c6ee0003028048e0681c22258
| 8, 1 => 0xc0b011ec1a1115b800000605b88140206845c000003028040d118444ae0605828060209a8c1a079000000c0b2702804130938000c0a0104c1a0714096000000302c14020984822e000302c06020681c302b8000000c0b050081a115d3800000605828049706845c0000000d8160a0681c20c0000018160a0183422107000000c0b01034229615b8000c0b2d828040d03846000000302c140209a0424e00000191a0b0681c202b700018167c0500c040d08c000a20605828040d08862000060580916130681c5700000018160a0386020257000000c0b050081a079538000c0b4c02806020681e000060582804ab03860570000002c1402488340e2e700018160a210081a0708c0000006058081a07088adc00000305cb60a010340ee00000000c0b010340e446000000c84050080e1812b800160a012001a071d8ba000000001896020690456c003782c14024584c1a078000000c0b051ec1a110838000006059280455038a1c0000000189c02068ec4ac000302c14030681c30108000000c0b4102804070c380000000302c840d038418000605808260d03904570000302c14024598c1a078000000c020681c222b12b800000605828040d03ac1c00060582804071d8a0310000302c14020987c1a0780302c2e0a018081a2303c81816200b82806020681e40000030081a07408ac4ae000302c14020681c3a2b800018160a010501a0720c018160a01808260d03846400000302c04070c1f856e0000000180b050081a11600018100b050081a070ec0000c0a01034aa07140960000605938140203904310000302c940a0681c202580302c14030104c1a0740c8000c0b05008260d038f60000000018960a0690420c000302c14020390422188000000c0b050081a0794b8000c0b050080e81208620000605828048b06904230000001814020684822257
| 8, 2 => 0xc03010340e2b12b800000605829400203861c000003028040d03b1c4ae000001816023d8340e2b700018166b050081a2308c0000c0b05008280d038ae000000302c14021d84430e0000018b60a010340e12700000160a0681c7610173800000b050081a07600b9c00062582c940a0681c2100000144a80a0104c1a077000000c0b050081a075d38000c0b05009a60d03906000000302c14a6010340ee060585c14030104c1a07900018100b05008280d03c0000c0b050080e110c0ae000000302c1402088dc30e0000018149d010340e257000000006059ac040d35300000060585c140d03841c00000002804070c0945cc00000181402038613825700018164e050340e1012c000000605cb414020681dc0006059f01403010340f00000018160a0104d46127000000c0a01034aa1112b8000c08058280407088620000605829a4020681c830000302c14030103422a18000000c0b0b028040d08b8000c0b0504c1a07080ae0000642028040d038444b000000000c0b03860202b600018160a011f41a4108c000000605008260709095c00000302804970681c4ae0000018160a010340e477000000c0a018340e1012b8000c0b0500826590384a000000302c147b0681c20e0003020160a098340e10800018160a012441a071dc000000605828ea020681dc00000302c9c024003476e000302d040a010340e11800018162c0500c040d03c00000060580c040d088adc000605828047f740340f0000302c5e0a018081a078000000c0b0101c302b12b80000060593814020a01dc000605828052c0681c7b0000302c940a0103422378000000c0b05008280708b800000605828052b06845c00000302c149d0103422e000302c320a018081a07800000000b05008221817300000060582804110c271c00000302c040d03b8c56e000302c140203844309f8
| 8, 3 => 0xc0b05009540d03b80000000602c140d03841800000312c16020386056e000302c14a0010340e11800002120b050080e810c3800000c05828040720861c00000302c143e0103422e0000018140206aa00e25700018160a01034461112c00000060582804071d861c00000302c1403010500ee0000018160a0104c1a117000181602069540e2815c0000c0b050fa38020681e0000b05008260d039045d00000018140d038482025700018160a011fc1a071dc00000060582804071b861c0000050081a07088945ce000302c14020688c0e5a8000000c0b010340eb015b8000006058281a076d841c00000001894022a81c4ac00000000c0b2703476106000000c0b050340eeb083800000625a88140206905c000605828040d1181ca500000018160206848222b7000000c0b0500c0413093800de060582804070c272000000582804070c1f85ce00000181402038ec30257000000006058294e070c30000006058340e11080adc0000030280413068444ae000302c1402153c41a078000000c4b058280e180838000c0b05008265906846000510302c14020981c31000000000c5b010340e3b6000000c0b050080e120eb80000000302c2e02068ed800000302c9c02068ec4ae000302804c9098340e258000000c0b050081a0763b80000060585c040d038adc00062782c1402648342300000018160a0101c303f7000000c380582804110c380000060b028040d03895c00000001810030681c20c00058280413318340e2e800018160a018081a072fc0000c0b010340e1115896000062782c140d0384057000030288c020681c2425800018160a0180916070c40000006058281a1208841c00000302c1402958340ee000302c06020688c0e3b800018160a0104c1a0724400000000302c94022a845800000002c1402038605cc000302c040d11b7c0e2b8
| 8, 4 => 0x18960b010340e1115c0000006050081a0735095c000605828040d038003100000018160a069542210700018160a018080e1881c000000605828040d08cc5c00000302c14025584430e0000018960a01034823b7000000c0b0504c0e12083800000b0500c040d088b9c00060596c14020681c2500000018160a4b8340e107000000c0b01034461115b800000605828040d03cc1c0006058293a020681c4b0000302c04130681c502b80001816030104c1a071dc0000c0b050080e184e096000001b02c1402068ec22e0028818160a0681c3010800018161e0500c040d03c0000c0b050081a5508896000060582884020681c25000000181654050082218700018160a0101c82186ec0000c0b05008540d039060000605808260d6f81c5700000018160a011b41a077000000c0a1f0081a0712b8000006058294e0d03845c000605828047f910340f000000181402098340e25700018166b05008260d08c0000c0b0500900071d8620000005828047b068445ce000302c9c0a0101c5018800018160a0125c1a0712c000000605828040d08875c00000302c940a0104430e000302c1402038a022188001bc0c0b05008260d08c01816169782806020681e400060582804071d860fd0000582806020681c302e8000000c0b050081a113538000c0b0122c1a07208ae000000302d3442010340ee066702c14020681c76189000000c020681c242b12b8000c0b050081a07088fe000060582804630681c510000001816020681db62b700018164a05009560d08c000000605828040756061c00000302c1402068465ce001b02c14020681c7618800018160a010340e811fc018160a01809160d03846400060500826590681c4b0000302c140206904227a800000160a010340e1117380000061c028060206845c000003028040d089a84ae0000018b60a0103446077
| 8, 5 => 0x1bc0c0b050081a070ec000000605828046306845c000605828040d089e8570000001814025281c3025700018160a760081a0715c0000c0a23008260d03896000000302c14020681e62e0000018160a038ec301070302c2e0a01809160d03c8000c0b05009920708862000000302c140203b0030e0000018160a098342210700000160a0122c1a071eb8000c0805828040d089ea000060582806020681d390000002c2e0a010340e2e700018160a210081a2303c0000c0a010340e410c096000000302c94022a81c4ae0000018140d2a81c20257000000c5b05008260d03b8000c0b0500923340681e0000642028040d038484b00000018169d010340e2b700000000625828040d2d300000060585c140209835c00000002c04070c0ac5cc0000018160203861382b7000000c0a012ac0e1812b800000605858140d03841c00060582804071d8604b00000018160a012f81a07700018160a3e8340e410840000006058081a55088adc0006058280413068444b0000002c14023d8340e2e7000000c0b050081a0008b80000060582804bd0681dc0000030081a23038ac4ae000001806020681c823b7000000c0b2d8081a071db8000036050081a071d895c00060582804130681cb50000001816020981c242b7000000c0b0125c1a0715b8000c0b05008fa0d038ae000062782c040d038a05700000018160a014cc1a117000000c0b018340e1015b8000c0b05008260d0394a000000302c14029903422e000302c140206bdc82118000000c0b05009700d03b800000605828040d03cb9c00000302c14020a01c24e0000018960b270081a3b700000a206058281a110838000006050081a070e895c0000031281402038604ae060402c14020681c5018900018160a0103482110c40000000058280e18080b9800000302c14070c27020e000312c14023e8340e418
| 8, 6 => 0xa20605828041309380000060582804d303849c00000302804140681c4ae0000018160206844d42b700018160a01034221815c000000a010340e12128b9c0000031381402038604ae000302c14020981c8218800019080a01034460712c0000006050080e110c095c00060402c1402068443100000018160a010510a077000000c0b25108040d03b8000006050080e810c095c000605828040d38844570000002c14020681df6417000000c0a0122c1a1112b800000605008c60d03895c00000302c1a070904056e000002c040d03844562e7000000c0b05008f6113d380000060504c1a0708095c00000302c14020690422e000302d680a018081a07800018160a0104c1a0785c00000062782c140d08841c00000302c14c6010340ee000302c14132c8340e10800018160a0101c30dd15c000000b050081a077c8edc000605828042a0681c57000000181602038ec302b7000000c4b25028040d20b80000060582804c50681dc00000302c04130684456e0003028040d038a056258000000c0b05034226a0838000c080582804070c376000000302c9c020681ca4e0003020160a010a81a078000000c0b0500a660d03b80000000305c14020690580c08058280413310340f2000302c040d0384856258000000c4f2d828040d03b80000060582804a503861c00000302c14020a03422e000001814020690422257000000c02069540e2b12b8000c0b0500c040714062000060580992130681c570000001908020681c76257000181402458340e1812c000000b050081a12088b9c00000302c9c0a0104430e000312814020681c22258000000c0b0b0081a0715b800000b050340e11080b9c000000018164a2a81c20c000302c047d0681c822b8000000c0b0500902110c38000c0a018081a23039060000605828040d089a84b0000302cb60a0103446078
| 8, 7 => 0xc0a01034222b12b800000b05009160d03921c00000302c040d0387456e0000018160a0134c1a11700000160a0104c0e12173800000b050092e0d038b9c0000000d8160a0101c30c0000018160a01808221870302c1402403b81a071dc8000c4e050081a07088960000005828060d038405ce00000191a0b0101c302b70001816030122c1a071dc000000605829a40206845c00002882c14020684542e000302cd60a0101c221880000000060582804072eb0000c0b05008549b0681e000001b02c140d038ec20e000302c9c0a0101c307e8000000c0b0529c1a070938000c0b05034aa07080960006f0302c14020384431000030280602098340e418000000c0b05008fa070938000c0b050080e110c1fa000060596c1402098340f00000018160a01034229f70001814020681c302b12c000000605828047b039e9c00000312c164a011540ee000302c1402459641a0780302c2e0a01808720d03c800000605828047b08861c0c0b0500c040d03844f520000018160a0681c3a107000000c0b1f0081a0715b80000060592814070c041c0006058081a23038ac4b00037818160a098340e10800018160a21008260d03c000000605808260d038adc00000001816420101c30c000312c160a0101c7618800018160a010340e121fc0000006058281a0735041c00000302c140208a5830e000302c040d038446e2b8000000c0b3580c040d08b800006f058287c020681dc00000302c14ff0103422e06058280602458340e129000000c0b053f8040d03b800000605828040d560a1c00000302c14020a1540ee000302c14020681c3a258000000c0b050080e110c38000006278280471038adc0006059281402038604b0000001804130681c56257000022a0b05009ee0708b80000000312c140220861800000313c16020684456e000302c04132c8340e2b8
| 8, 8 => 0x18160a010501a0712c000000605828060203861c00064682c040d038445700000018160a0103422da7000000c0b050081a079b3800de0b05009160d0386200006050081a23038ec4b000000181617050080e18700018160245834e20715c0000c0b0500c040d4084600006059381402038604b00000018160a010347a11700018160206bdc0e4115c0000c0b050080e110c09600000050081a55038945ce000302c1403011fc1a078000000c4f05008e207143800000605828040d03b61c0c0b0b0280602458340f20000018160a011f41a11700018160a0104c0e1815c000000605009a60d03895c00000585814020681c5ce0605828060206bdc0e1190001816020681c821815c000160a011f41a07208ba000000302c140d2084420e0000000de0b230080e18600018160a0103450110c400000060500c04070c095c00000302c1a550384056e000302c14020688c0e3f800018160a098340e1012c0000c0805828041303862000000302c140206b5c0ee0000018160a010340ee7700018700b050081a2308c0000006058281a0700041c00060582805350681c910000302c1402458340e5a8000000c0a690081a0712b80000060593884020681dc00000302c04ab0386056e060582806020681c22189000000c0b210081a0708b8000c8405008260d038960000605828048b0681ca50000302c1402069c4501180302c1403010340e810c4800005105828048b03861c000605828040d038f4310000302c14020681c76f08000000c0a010340e9f12b8000c0b05009000d03906000000302ca8020386056e000302c14020688c76118000000c0a210081a0720b8000c4b058081a07090ae000000312c9c0a0103482e000002c140203861382e700002120b050081a810c38000c0b050340e410c042000000312c14020690422e000002c140206954222e7
| 8, 9 => 0x18160a0122c0e410c40000c0b050340e18080ae000000302c140206b7c22e000302c1403010340e118000021206058281a11083800000605828040d03b69c00000302c140203b6c30e000302c1402098340f1b800018160a013241a7108c000000605828041331849c000000018164e010ec30c0000018160a0104430dd700018100b050340e180840000006058287c0209835c00000302c140203bac30e000302c14020983476118000000c0b05008540d08b800000605808280d038adc0000030081a07208ac4ae0000018160a010342337700018160a069c40e1015c0000006050081a2808895c0000058081a07090ac5ce0000018160203844302b7000001402098340e2517380000060593804ab068edc00003782c8c020681c22e000302806020681c22258000000c0b0101d021815b800160a0104cb20d038ba000062582c140d2a81c2100000018160245834222b7000000c0b050081a076e38000c0b012ac1a07088ae0000005828040d089a85ce000302c1403010340e5e8000000c0b098340e1015b8021206058281a070c0420000003028047d0681c4ae00000000c08018080e18600000de0b05009160d08b8000c4b058081a23038ae000000302c14ec0103422e000313c160a0101c302b800018700b050081a5508c000180b050081a230390600000030281a07208404ae0003028040d038a030258000181654010340e1115c000000b050340e12080b9c00000302c9c0a0386020e000302c1403010340e3a8000000c0b0501c22180838000006058081a41088adc000605808260d038ac4b00003028040d3881c50258000181602458340e1815c000000605828c60d03841c00000582804071d8605ce060585c1403010340e28900018160a0101c76184e4000000b05008260d088b9c00062582c940a0101c31000000d8160a010340e117
| 8, 10 => 0xc0a01034221812b8000c4b05808260d038ae000000302c14030386020e000602c1402098340e41800018160a1f0081a071dc000000605938040d1d845c006f0302c140206844f500605a8814020681c82189000000c0b0500916130938000c0b05008260d038ee000000302c14020681e6ee000312c160a010501a0780001814030122c1a0720c0000006050081a7108895c000605009920d038604b00000000a254050081a116000000c0b05008280720b8000c0b0b828060206846000060582804590681c5100000018160a0681d3e107000000c0a01035be0712b8000c0b050080e410c27e0000005828040d038745ce00000000c0a010340e43600000009405828040d50b0000006050080e186e895c000605008260d038ec4b000000181402150340e257000000c0b0529c260d03b8000c0b050081a07240620000005828040d039a85ce00030280413310340e25800000000627828047108b0000006058281a11080adc0c0b0500826590681c7720000018160a0104c82127000000c0a0103482111bb81816170500c040d7b81e400000302006020681c22e000302c1403011ec1a118000000c08058281a1108380000062782804c93881dc00002895014020681c30e0000018048b0681c562570302c2e0a018081a070c48000c0b05008260d038fe000000302c2e42010340ee000302c1501010340e2b800018160a018081a114b40000c38058280413068460000000030160a0101c30c000001816020681c822b7000000c0b054e0040d03b8000c0b050081a1115896000000313c160d0384056e060582806024584c1a079000000c0b050083e0d03b8000c0b05009920d088620000003028040d089e84ae000001814ec010340e2570302c2e0a018081a0103c8000c0b05009540d038ee000000582804130681c5ce0000018160a5a8081a077
| 8, 11 => 0x18160a018081a1208c00000060592804ab2a81dc0c0b050081a07208ec312000302c040d6f81c302b8000000c0b0500826110c38000c0b050092f3b0681e000000302c15140103422e000002c14130681c202e7000191a0b010340e1215c0000c0b050081a113d09600006050091c0d038a04b0000302c14030681c22108000181602069c40e2815c0000006059ac040d089a9c0006059ac140206844310000312c160a01034222b800018160a0104ca00d03c00000062d828040d038a1c00000302c140d038f420e000302c14025581c7618800018160a764e8040d03c01816160500c040d038a24006f0302c140206844310000302c14020390431038000000c0b05009320d08b80000066702c9c02068edc000084818160a0104c24e000302c040d1181c762b800018166b050081a7108c000000605828040d03ba5c00000302c147d0681c20e000302c14023e81c8218800000160a0103482111738000006258081a07208adc000605828040d03905530000302ca80a0101c76188000000c0b210081a070938000006270081a071d895c00000302c1402248340ee00000181602698340e2b700018160a012f81a071dc00000060580c04070c0adc000605828040d038ec3b0000302c140203904302b8000000c0b690081a0715b8000c0b0500c047b0681e0000028818160a0104430e0003028040d11a940e258000000c0b0527404070c3800000605009920d08895c00000312c14020690424e000302c14020688c0ec080002c14020681c8218174000000c05828040d03845c000003028040d7b8444ae0000018960a0681c8210700000160a069540e101738000006050340e1015895c00004a02c14024583422e0000018160a014e41a117000189c0a010340e1212c0000c0b35828040d089ea000000302c14020692022e000302c140255834aa118
| 8, 12 => 0xc0b05035be070838000006050081a5a08895c000003028040d03c604ae0000018166b010340e6a700018160a01034221812c000000605828040d03c5dc000605828048b068ec230000302c140206bdc0e528000181402098354a0712c0000c0b05008c6620681e000000302c040d089e856e000001816ec010340e2b7000181402069540e1112c0000c0b0504c1a071d842000060582804130681d8100000018160a01035b628700018160a010340e5a0c40000c0a01034aa0740896000060585814020681c23000004540c0b050342210700000de0b230081a070938000c0a018081a0709096000000302c84020688c0ee000302c14020681ca4188000000c0a0104c0e1812b8000c0b012641a07140ae000000313c160a0104430e0000018160a01044301d7000000c0b01034501115b8000c0b012ac1a07090ae000000302c0602068ec22e0000018160a010500e2b7000001602098340e2b173800000605828041135061c00060500956130681c4b0000302c9c02400340e3b8000000c0b01035be1115b8000c0b050080e186e896000060580c040d03844570000302c1402150340e258000000c0a012641a0712b800000605828040d7e81dc0000000181402068444ac0000018100b0500828077000000c4b050081a2320b800000605828045906845c00000302c14024001c24e0000018160a06844f4107000181654010340e1215c0000c0b018081af7038ee000000302c14020984856e000001816023e8340e2b700000160a0101c2218173800000605828040d03bb5c000627028040d1181c4b00000018160d03904202b70001816020681c501815c00000060402c140209849c0000030202e03010340ee000302c06020681c761880001814020688c0e1112c00000060582805390681dc00000582804630681c5ce00000d8160a010340e127
| 8, 13 => 0x6c0b050080e3b0c38000c0b2d828040d038a2000000302c040d0886056e00000181446010342225700018160a0180826070940000c4e05008260d0389600000030281a71038404ae000302804130681c2225800000160a010340e9f1738000c4f05938140206846000060585c14030681c21000000000c38050081a376000000c0a012381a1112b8000c0a0104c1a0740896000060582884020681c51000000181602069c4222b7000181402458340e3b12c0000c0b013241a070c0ae000000302c14f40103422e0037818160a0104c0e188000000c0b0b8081a071db80000060582a7a0206845c000000018b60a0103422c0000018160a808081a117000000c0b050080e6a0c38000c0b0b028060206846000000302006020681c24e00000000c4f051c40e1060001814030104cb20d03c0000c3805828040708862000000302c14024003422e0000018160203861ba2b7000181602098340e3b15c000000605808540d038adc000605118040d038604b0000302c0413310340e2b800018160a0122c1a071fc0000006010340e2815895c00000302c140d0886020e000001806020681c76257000000c0b050081a113f3800000605828040d2d045c00000302c94022a81c22e00000d8160a010344607700018160a018081a2308c0000c0b05008280d038ee000060582804c9068444b00000018160a01034a4117000000c0206b7c0e2b12b8000c8d058081a23038ae00c0b0500c04130681c5120000018960a01034aa4170302e780a0104cb20d03c800000635828040d08895c00000302c140d3884420e000302c140d0384056258000000c0b050f804070c38000c0b050080e3b08862000000316c14020681c30e000302c14020390450188000000c0b05450040d03b8000c0b050080e811d862000000302c04ef0681c56e000302c140206bdc0e5a8
| 8, 14 => 0x601034222b12b0000c0b010344607088ae00000030202c03010340ee000312c160a0681c202b800018160a0134c1a071dc00000062582804590681dc0006058280407140605700037818160a0681c3010800018160a210081a070c400000360582804130681dc000605828060209834230000002c14023e8340e2e7000000c0b052641a070838000c8d05808260d038ae0000003009920d038ac4ae000302c14d2010340e3b800018100b050080e280c4000000605828044108861c00000302cf80a0103422e000002c140d03904202e7000000c0206bdc0e2b12b8000c0b0500826070c096000000302c14020380030e00000181003010344607700019080a010340e2812c0000c0b25028040708862000060500826a30681c4b000000181698050081a077000000c0b054f4040d03b8000006010340e1815895c00060582804c903904310000302c2c17050081a0780001816a205008fa0d03c0000000030281a11080958000605a0814020681c510000302c1402658340e00800018960b050080e186ec00000060590804130681dc000028818160a0386020e000001816024c834222b7000000c02069c40e2b12b800000c05828040d03849c000003029e8020681c4ae0003028040d03844d425800018160a01034223715c000000605404040d03895c0006058801403010340f00000018160264834222b7000000c0a012001a0712b80000060582804f30681dc00000302c040d7b84456e00000000c4f011c40e2b600000160a018080e18173800000625828041306905c0006058280602038613900000018160a0681c90107000000c0a0681c301012b800000605828048e06845c00066702c1402038ec3100000018164e0103476127000000c0b0500826280938000006059381a071d841c00060500c040d1181c4b0000001814020681ca4257
| 8, 15 => 0x18160a0104d640d03c00000000302c14020a0458000605828063e010340f006058280413318340e41900019080a010340e1812c0000c0b0500c04130681e0000003028048b038604ae0000018960a010340e5a7000000c0b0500822184fb8000006058081a52088adc0006058081a55038445700000018160a0101c82187000000c0b3e028040d03b80000062782c14070c041c000605828047d0681c770000001816030681c7610700018160a011fc1a0720c0000c0b018081a07090ae000000302c04130386056e000001814030103482117000000c0b06b7c0e1015b80000060596c140206845c00003782c8c02098340ee00030280602098340e258000000c8d010340e4115b800000c05828040d1181dc00000302cd60a0684420e069f82c14020998c1a07900000160a01034227a173800000605828053e06845c0000030280407208604ae000302c04ab098340e2b8000000c0b050099213093800000605828b20d03841c00000302c14020681c98e0000018160a010340f26700000de06058281a11083800000605828840206845c00000302c580a010340ee00000000c0b01034222b600144160a0122c260d03c0000c0b010340e2815896000060585814030104c0f000000181402068454225700018140301035ee0720c000000b010340e41158b9c00000302c14020a1c40ee000302c140d2a81c22108000000c0b17828040d03b8000c0b2702804ab03862000000302c14024584430e0000018164e01034463b70001816540104c1a0715c000000605828046303861c00060582804ab038443100000018160a014201a077000181403010340e410c40000c0b0500c1a0709042000000001884020681c82c00000181619050081a077000000c0b0504c0e180838000c0b2d828040d038620000b0500c040d038445d0000001804990681c56257
| 8, 16 => 0xc0b01034222b12b800000605809000d038adc0c0b05008fad60681c8320003028048b0681c22258000000c0b0681c301015b8000006058081a073f0adc00000302c040d0396856e000585c1403010340e2e800018160a0101c76186ec0000006059380413068edc000605828042a0681c770000302c06020688c0e2b8000189e0b270281a0708400000060582804d703861c0000030291c0d038404ae0000018160d3881c202b700018700b050081a113d40000c0b0104c1a07088ae000060585c14030104c1b000000000c5b050340e10600000000605008280712b00000060582804110c0adc00060585814030681c210000302c04130681d022b8000000c17050081a0720b8000006050081a0746095c0006058081a070c0ac4b0000302c9c0a010501a078000000c0a0101c309f12b8000006058281a1108095c00060582804140681c2300000018100b050082218700018160a018081a070ec000000605829000d03841c000605828040d038a07f0000002c140206844302e700018160a012ac1a1115c000000642028040d08895c00000302c14020a30c0ee0000018160a0681cfc107000000c0b050340e5a08380000000302804130909580000030200602098340ee000302c1402068ec227a800018160a7a0081a0712c0000006058281a0729041c00000302c14020996424e0000018160a010340e5f7000000c4f058080e1815b800000b050081a71088b9c00060582804630681c230000302c14a0010340e288000000c0b41028040d08b8000c0b05008c60d03a06000060582804910681c570000302c1402400340e2580000212060582804110c38000000030081a0715895800060580c0413318340f0000302c140d038602025800018160a0122c1a07604000160a0104c1a071d8ba00006058296a020681c770000001816022c8340e2b7
| 8, 17 => 0x18140206bdc0e3b12c0000c0b0500c040708862000060582804070c1f85700000018160a01034223f7000000c4b2d828040d03b8000000030340e10158958000605828060203a043100000018160a0101c7a187000000c0b051180413093800006f05828040d08a85c000605828060245834230000312c160a012001a0780001814020681c761812c0000006058294e0d03861c00060582806130681c2100000000160a01034222e6000000c0b050081a114e3800000605828054003861c00062582c140d03860210000302c940a760081a07800018160a010340e114fc0000c0b050081af7038fe000000302c14a00103422e0000002120b0500902186000000c0b0501c8218083800000605828040d03a79c00000302c3c0a010340ee00000181402038620625700018160a010340e181fc0000c3805828040d088620000000028040d088945cc00000181602470340e2b700018160209a8c1a0715c018160a01809160d03862400510302c140203861390000302c140206bdc76118000000c4f05008e2071db80000062782c9c02068edc00000302d320d0384056e00000000c0b06844202b6000000c4b050080e410c38000006050080e1815895c00062782c040d0384457000000181602068ec226a700018160a0103476110c40000006012381a0715895c000000018160a010483ac00001bc0c0b050082612700018960b010340e2815c000000605828050406845c00000302de8020681c56e000302c14460101c82188000000c0b05254040d08b800000605c04040d038adc00004a018160a0684420e0000030160a0104c1a0770000014020681c3025173800000605a4814020681dc00060582804a3318340f0000302c1402069c476118000000c0b052381a0708380000060582804110c40dc0c0805828040d0384431206058581403010340e5f9
| 8, 18 => 0x18160a012001a3b08c0000006058080e184f8adc000005828040d039485ce000302c14022c9881a07800018160a012ac1a110c40000c0b050080e181589600000058281a71038405ce001b02c14020688c0e3b800000000605808261215b000000605a08140d03841c00000302c14026f81c30e000001806020681c822b7000021206058280e18083800000605828040d56045c00000302c150c010340ee000302c14020981c7618800018164e05008fa0d03c0000006050080e280c095c000605828047d0681c23000004540c0b0500822187000000c4b05008fa0d20b80000062582c040d088adc00008482c140206a0422e0000018160a0103423437000000c0b0501c309f083800000c05828040d20845c00062782c149d010340f0000002c06020681c762e7000000c0b0122c0e1815b800000605828040d1d845c000000018160a0984820c0000018160a0103422377000000c0a018340e4108380000060596c140d03841c00000302c14020a01c4ae0000018960a01034822b7000000c0a010340e9c12b800006f05828048b03861c00000302c14ec0101c30e000002c14022c8340e2e700018160a0101c309f12c000000605828054206845c00060580c04130681c57000000181402068ec22257000000006058294e0d08b0000c4b058081a070c0ae000000302c14420681c20e000302c149da08081a07800030160a010340e410c400000062582c140d08841c00000302c04072086056e0003028040d0384456258000000c0b05008261212b8000006050081a111b895c000625028040d038a04b00028818160a0104c1a118000000c0b0500850110c3800000605828040d03961c00060582806020a0340f0000582806020681c242e8000000c0b0103422a115b800000b0500826070c0b9c00062582c14f4010340f00000018160a4a8081a077
| 8, 19 => 0x18140206a940e1812c0000006058081abc038adc0006058281a071d860210000302c14020681d80188000000c4b050081a411438000c0a010340e113d0960000000018164e01034a4c0000018960b0500826127000000c0b050080e480c380000062582c14024b835c0c0b0b82806020681c75200000181402488340e257000189e0b050081a113540000c0b2702804070c37600006058281a71038ec210000302804800681c7625800018160a0104cc6070940000c0b050081a2320846000000302c9c02038ec30e000302c14020384430dd8000000c0b0681c202b12b8000c4e050081a07140960000605828040d1181c010000001816b7050081a077000181402458340e1212c0000c0b0500c04d30681e00000031281402068444ae000002c040d03860562e7000181402558340e1812c0000006058280413090b9c00000002c140d088405cc0000018160a010340eb670000000512a02804070c3000a20605828040d03876000060585c14030101c3100000018160a010340f43700018160a01b48040d03c000000b01034e207158b9c000605809160d03844570000001814020681d5825700018160a0104cda0d03c000009405828040d08a85c00000302c14026484430e00058581403010340e2e8000000c0b0500a400d08b8000c4f0582804071d862000000302c14070c04056e060585e880a018081a079000000c0b5a028040d03b80000060582966020681dc00000001810020681c7ec06058581403014481a07900000160a012001a0717380000060402c14070c041c00000302c9c020690476e0000018164e05009220d700000000605808280715b00000060582805420681dc00000302c14024883422e000002c140d03860202e700000160a010340e7e173800000b050081a072d0b9c000003028040d038ec4ae0000019080a0681c20257
| 8, 20 => 0x18140206bdc0e1112c0000006010340e3f15895c000605828060206844f500028818160a098340e108000000c0b0500a2c0d03b80000064816c14020681dc00000302c040d1d84456e000313814020681c302580001814020681c221812c0000006058081a111b8adc00002882c143e010340ee0000018160a0681c203f70000000020681c5625173000000605828040d52845c00062582c1402038605700000018700b050342210700018160a0104cc60d08c0000c0a010340e810c096000000302c1545010340ee00000d8160a010340e28700018160a018081a2808c0000c8d058081a07140ae00006050081a71038444b000058280602098340e2e80000000060582804110c300000512a028040d03845c0006058280407140604b00000018160a0681d381070000001150582804f708b01816170500c040d0384640000058280407208605ce000302c140203904309c8000000c0b052801a070838006c0b05008260d038ee000000302c1402280340ee0000018160a011fc1a1170302c2e0a018081a0740c8000006050081aa508895c0006058081a071d860570000302c14020695482118000000c0b050347611083800009405828040d03a85c00000302c140206b0022e0003028040d1181c82258000000c4f27028047103b800000627828047103845c00000302c140d088dc20e0000018160a013f40e18700018160a0125c1a0720c00000000302804110c09580000000281a07080945cc0000018160203862062b70302c1403010340e280c4800000605908040d038a1c00000302c1525010340ee000302d440a0101c82188000000c0b0500a260d08b8000c0b050081af703b02000000302c14029183422e0000018960b050082807700000000b01034222b173000000605009560d08895c00000302804c9038604ae000312c160a0101c309f8
| 8, 21 => 0x18160a400340e3b0840000c0b0500992070c096000000302c14020394830e0000018160a010340e8a700000180b010340e4115b8000c0a0104c1a0720896000000302c14460104430e0000018164a0503422107000006c0b050081a070c38000c0b0500c040d08862000000001816420103422c000323416020681c302b8000000c0b050081a071d38000006058081a071b8adc00000302804070c1f84ae000302c14024581c76188000000c0b050340eac083800000605828044d0681dc00060582804990681c2300000018040d038ec5625700000180b05008fa0d03b800010905828040d40849c0006059281402068444b000004540c0b0501c3010700000160a0101c309f1738000c0a0122c1a5503896000000302c1483010340ee000302c14020688c222b8000000c4b058340e1015b800000605928045503905c00000602c140d0390420e000302c14030101c30dd800018160a01808540d03c0000006058080e280c0adc00000302c0602038ec30e00030280413318340e258000000c0b210081a070c38000c0805828040d1184600c0b0500c0413310340f20000000160a0104c242e6000181403010340e2812c00000062582804c906905c0006058280407208ec31000000189c0a0103422257000000c0b0137c0e1815b800000a018081a07208b9c0006058280413069042300000018700b01034222b7000000c0b050340e370838000c0b05008260d0380200000000181402038604ac0000018166b0500822187000000c0a01035021112b800000605828045903861c00510302c140203844310000001814023f8340e25700000de060582804110c380000060582804110c1f9c00000312c14020690430e0000018140d038ec20257000000c0b010340e9c15b8000c0a013241a07088960000000018160a011ecf4c0003028040d0384856258
| 8, 22 => 0x18160a0128cb20d03c00000003782c8c020684580000030280602068444ae060582806020688c0e119000000c0b05008f60d08b8000c08058280413068460000605938140d3881c2100005828040d038ec302e800018160a069c40e110840000c0b050097a0d03906000000602c14020681c50e0000018160255834222b7000000c0b013240e1815b8000c0b050081a0720876000060592814020390431000002500c0b0500822187004240c0b050340e12084000005105828048b06845c00000302c9c02318340ee000001814023d834222570001816020681c227a15c000000605950040d088adc0000030288c02038604ae0000018940a0681c20257000000c0b012441a0715b800000605938040d1d8a1c000000018160a0886020c00001bc1646010340e187004540c0b050340e110840000c0a018081a070c09600000030e01402068446ee000313c164e050080e188000000c0a01034229612b8000006058280414038edc000605809160d03848570000313c160a0101c22188000000c0a012380e1812b8000c0b012ac1a070c0ae000000302c1402068468ce0003028048b098340e25800018960b050080e280c400000001b02c14020684580006058287c020681c83000000000c5b050080e18600144160a0122c1a070c40000c0b0b028060203862000000323416020684456e000302c140203861382b800018160a0104c1a0720c0000006050081a0708895c00000302c1402088604ae0000018160a0104c761270001814020688c0e2b12c0000c080582804070c272000060582804590681c230000302ca8020681c302b800000000605828048903b000000605828041331049c00000302006020681c50e000302c14022c8340e818000000c0b052441a0708380000060582804072d061c000605828060206bdc23000000000c03010340e006
| 8, 23 => 0xc0b01034e207088ae0000005828040d1d8445ce0000018140d5281c2025700018160a069540e410840000c4b0592814020684600006059381501010340f00000018160a0104542187000000c5b050081a0708b8000006058281a0760041c0006058081a7103a045700000018160a018081a1170302c2c0a018081a0708c80000060400c040d03861c000005828040d088dc5ce00000181617050081a11700018164e050081a1112c01816160500c040d03a06400000001814070c0404ac000302c1402400340e1180001816020688c0e4115c0000c0b270281a070c042000000302c04990386056e000302c140209834222b800018160a0681c22180840000c0b050081a07089fa000000001816020886056c0000000160d03840562e6
| 9, 0 => 0x302c14020681c242580302c1402558340e3b8000181402069540e2570302c14026484c1a078000181616050081a0770302c14023e8340e4180302c1446010340e1280302ca80a010340e3b8000181603010340e2b70302c14020681c822b8001440c0b050081a11700018160a4e8081a07700000160a0101c302e600018160a0101c309c700018160a01034aa1170001814020688c0e25700018160a0104c0e12700018160a0125c1a0770313c160a010340e28800018160a018340e10728818160a010340e18837818160a010340e1280312c164e050081a0780312c160a010340e1180302c14020681c222e800018160a01034461170302c1402098340e28800000180b050081a0760302c14020681c22a180302c1402458340e4180001814020681c2425700018160a010340edb7000000c0b270081a3b600018160a010340eeb70001816020681c222b700018960b050080e1870001816020681d022b70302c1402069540e2884a018160a010340e11800018160a0101c302e7000000c08018081a0760313c160a010340e2b800018160a010342411700018164e050340e10700018160a0681c221070302c1402648340e1280002c14020681c762e70312c164a050081a07800018160a018081a077000181617050081a0770302c9c0a010340e2580302c14020681c222580302c1402098340e2b8000000c0b0101c302b600000de0b230081a076000181403010340e25700018160a011ec1a07703020160a0104c1a0780302c1446010340e118000181602558340e2b700144160a0122c1a077000181654010340e2b784818160a0104c1a078000000c0b0501c30106
| 9, 1 => 0x189e0b050340e107000181602098340e2b784818160a010340e18800018160a010501a0770001814020681c822570002c14020681c242e700018164e050080e18700018160a0101c2218700018160a0101d021870302c9c0a012ac1a07800018160a0122c1a11700018160a0118c1a0770302c1402558340e11800018160a098340e1070312c160a01034460780302c14020681c502b80302ca80a010340e11803020160a010340e28800018160a0103482117000181602069540e2b70302c1402098340e25800018160a010340e0070302c1402458340e1880302c940a010340e1180302c1402648340e4180302c140245834e20780302c140206bdc0e4180302c14460104c1a078001440c0b050340e1070302c14020681c8218800018160a069540e10700018160a012ac0e1870002c1403010340e2e703338160a010340e3b80001816020688c0e2b7000d8160a010340e3b70302c1402069540e258000181654050080e1870312c160a010340e12800018160a010340e1d700018164a050080e18737818160a0104c1a07800018160a010340e6a70302c14020681c242e8030e0160a010340e1180302c940a012ac1a07800018160a1f0081a0770302c14020681c761180302c14020688c0e2580302c14020681c8228800018160a0104c1a0770302c14020681d023b80302c14020681c223780001816020681c242b7000181402098340e257000189e0b050081a1170302c1402099641a07800018160a01034226a70313c160a013241a07800018160a0681c241070002c14020681c222e7000000c0b25008aa07600018160a0101c7618700018160a0104c1a117
| 9, 2 => 0x18160a01035ee117000000c4f05008e20760313c160a010340e3b800018160a0681c202b700018100b050340e1070302c9c0a010340e12800018160a01034221870302c14020681c241180302c14020681d0212800018160a01034e21170302c14020681c562580302c1402648340e18800018160a01035be077004240c0b050340e1070302c140264834e207800018160a0101c30dd70302c1402098340e3b800018160a010a81a0770302c1402099881a0780001814020681c50257004540c0b050081a117000181602458340e2b7001bc160a0122c1a07700018160a01034227a700018160a760081a0770001816020681c822b700018160a01034501170302c1402558340e1280002c1402098340e2e70302c1403010340e1180302c1403010340e81800018160a010340e3d70302ca80a010340e12800018160a011f41a07700002120b050081a8160302c14023d8340e11800018160a0681c821070302c14020681c501880302c14020681c229680302c1402069c40e2880302c14020688c0e3b800018960a010340e4170002c1402069540e2e70001814020681c5625700018160a0134c1a0770302c1446010340e41800018160a018080e18700018160a690081a07700018160a010340e9f700018160a01034222b70312c160a0104c1a07800018100b050081a1170302c9c0a010340e1180302c1402098340e2e80302c14020681d02118000189e0b010340e2b70302c14020681c761280302c14020681c302b8004240c0b050081a11703020160a010340e1880302c1402069c40e2b8000181402458340e25700018160a010340e4170312c160a01034aa078
| 9, 3 => 0x181402470340e257000181602069c40e2b70312c160a010340e28800018160a7a0081a0770302c14020681c226a8000000c5b050081a07600018160a808081a0770302c2c0a018081a07800018160a010342225700018160a012001a07700018160a0681c3010700018160a010340e7e700018160a010340e5a70302c140301034460780302c1402648340e25800018160a010340e52700018160a230081a1170302c9c0a0104c1a07800018160a069c40e1070302c1402098340e1180302c1402098340e8180302c14020681c302580302c1402458340e3b8004540c0b050340e1070302c1446010340e188000189e0b050080e1870001816020681c502b7000181603010340e3b70302c14020681c823b800018160206b7c0e2b70302c144601034e2078000000c0a010340e25600018166b050081a11700018160a011641a07728818160a010340e118001bc0c0b050081a1170302c1402069540e1180302c1402069540e8180302c1403010340e12800018160a0104c0e1870312c160a010340e2b80302c14025584c1a07837818160a010340e18800018160a012641a077000000c0b050081a1160302c14020681c502580002c14020681c822e70302ca80a0104c1a0780302c9c0a0103446078000000c0a01034222560302c14020688c0e1180302d440a010340e418001440c0b050080e187000181402648340e25700018140206bdc0e25700018160a010340e4870302c140255834aa0780001814020681c3025700018164e010340e3b7000181402069c40e25700000a254050081a0760302ca80a01034aa0780302c2e0a018081a07800018160a013241a117
| 9, 4 => 0x160a010340e2e600018160a010340e9c700018160a500081a07700018160a01034761170302c14020681c222b800018160a01034223770302c940a010340e2880000014020681c4a2e603020160a010340e1180302c140206bdc0e3b8000000c0b0681c202b60302c14020681c7618884818160a010340e1180302c1402069c40e3b800018160a0101c310370001816020681c5625700000160a01034222e600018160a0101c302b700018160a0681c2025700018100b050080e1870002c14020681c302e70302c1402558340e2b800019080a010340e2570002c1402069c40e2e70302c1402458340e118000181682050081a077004240c0b050080e1870302c14020681c76288000000c0b05008280760302c9c0a010340e41800018160a0101c309f70302c14020681c821180302c14020681d02418000000c0b0500826126000181403010340e41700018165b050081a07728818160a010340e128001bc0c0b050340e10700018160a210081a077000000c0b010340e2b600018960b050081a11700018160a0122c0e1870312c160a013241a07800018160a01034222e7000000c020681c562560302c14030104c1a0780312c160a010340e18800018160a0101c8218700018160a0103422a170302c14020681c302e8000000c0a0681c202560001816024c8340e2b7000000c0b01034222b6000181602648340e2b70302c940a010340e418002500c0b050081a11700018160206bdc0e2b700018160a012381a0770302c140209a8c1a0780001816020681c302b7000181446010340e257000000c0b05034221060313c164e050081a0780313c160a010340e118
| 9, 5 => 0x1bc0c0b050080e18700018160a0101c307e70001816020681c762b70302c140245834aa07800018160a010354a0770302c14020998c1a0780302c1403010340e28800018164e050081a117000000c0b050080e186000022a0b05009ee07600018160a010350211700018160a011fc1a07700018140206a940e2570302c1402069540e41800018160a0681c761070302c1402648340e11800018160a010340ec070302c14020681c242b80302c140206bdc0e118000000c0a0101c3025603020160a010340e1280302c9c0a010340e1880302c14020681c221880000016020681c562e6000181402558340e2570302c14020681d021880302c14020681c762580302c9c0a01034e20780302c1402069c40e11884818160a010340e1280302c1402069c40e8180302c14020688c0e41800018940a010340e257000000c0b05008221868a818160a010340e11800000160a0681c202e600018160a012ac1a11700018160a013240e1870302c14020681c227a8000181654050081a11700018160a012441a0770302c1402400340e3b80302c9c0a010340e2880302c1402458340e12800018164a050081a1170302c14020681c501180302c1402558340e18800018160a010340eac70302ca80a010340e188004540c0b050080e1870302c14020681c8212800018960b010340e2b700424160a010340e81700030160a010340e41700018160a010340e3b700018160a010340e3770001814020681c76257000000c0b0529c1a07600018960b050340e10728818160a0104c1a07800018160a0101c5018700018160a010340e3f700018700b050081a1170302c14030122c1a078
| 9, 6 => 0x6c0b050081a07600018160a018081a117000191a0b010340e2b70302cd60a010340e11800018160a0101c3025737818160a010340e1180302c140301035ee07800018160a011ec1a1170302c14020681c5012800018160a230080e18700018164a050340e1070302c1403010340e188000000c0b210081a0760312c160a010340e3b800018160a01034229670302c14024584c1a07800018160a010340e1170302c940a010340e258000000c4b050081a4160302c14020688c0e2b803020160a0103446078000189c0a010340e2570302c1402098340e4180001814020681c222570001814020681d02257
| 10, 0 => 0x18164e050081a0770302c14020681c22e0605828040d03a05c00060582804070c3018160a012ac1a0770302ca80a010340ee060592814020681dc0c0b050081a071db800160a010340e2e60312c160a010340ee0605828040d038b9c0006058081a0715b0000c0b050340e1060302c14020681c4ae06058288c020681dcde0605828040d03b8000c0b050081a0760001814020681c4ac000302c14020684580c0b05009920d03b818160a01035ee0770302c14020681c30e0605828040d3881de2a0605828040d03b818160a010340e2870302c14020681c56e060402c14020681de120605828040d03b818160a0122c1a0770302c14020681c82e062782c14020681dc0c0b05008260d03b9440c0b050081a0770302c1402069540ee0605828040d1181dc0c0b050081a07093818160a018081a077
| 11, 0 => 0xc0b050081a076
| _, _ => 0
def stateW : Nat → Nat
| 4 => 49
| 5 => 58
| 6 => 67
| 7 => 76
| 8 => 85
| 9 => 76
| 10 => 67
| 11 => 58
| _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 32)) 64 (i % 32)
def dictP1B : Nat → Nat
| 0 => 0x1fffffe0fffffff1c7e3e600381fbf0070386003800001fffffe01f8fc3f000038000001c001f8fc780fc7e0400000001c00003b8ffffc79ffffe040ff80001ffc00000ffffffe00001c001c7e3e6000000001c0e061cf0783ffe070387fe3f1fffe381c19fec763ff000000000000380ff80387ffc01fbfe000001fe0703c00000001ffffffff000000000000000fc0e061f00000001ff007e0ff803ff00703860e3f1fff1c7e3e7cf3f9fff0000000000003b81f8fc7800000000e07fc07f03fe3bf000fffe0007ffff1f8fc79cfc7e3ff00000000e0703c0ff8fc79fec763c7007038600381fbfe3f1f9ffeff7fff03f1f800eff7c00e000001f0000387fc0e061f1008000fc7e3e7f0381fbf0381c180ec763c7e381c01fec76000e000001f00003b8fc7e3e7f1389c38e070387f0381fbfe381c19fec763c71fffffe0ffffc780381c180ec763ff03f1f9e0eff7fff000000000000387ff8fc79ffc7e040e3f1f9e30f87c071ffff800ffffc00e070381f0381c000381c180ec763c7ffffffe00380000fff0001fff80000e00ff81f007fc00fc0e061f1008387fffff81fffffc00007038600381fbfffffffe000000000000001ce0703f8e3f1f9e00000000e000001f00000001c0e061cf0783f8000000000000387007038000381c00
| 1 => 0x3f1f9e00381fbffc70001f138000003f1c180eff63c7ff8fc79ffc7e040ff8fc79ffc7e3c70381c180ec76040000000000000000e381c19fec76040fffe061fff88387fc0ffe1f107ff871c0e0600000038703800000ec003871c7e3e601389fbf00000000000000003800000ec000000001c0000076387ffffffff007fc0000703800e3f1c0003f1f9e0ef800000381c000ec76000ff8fff9ffc7fc40e00fc01f007e000fc0e067f1008038e3f1f9ff0381fbf000000000000000e3f1f9ffec763c7000000000000000ffffc7e000000000001f8000077c0000000000e0703f8fc0e061f0000387e3f1f9ff00000000000000000003871c7e3e601389c38fc7e3e7f1389c00000000000000387e070001f0380000ff8ffffffc7ffff03f00000ef80000ff8fc79f1c0e000ff8fffe000000000000000000003870001c0000076000fff000000000000fc0e061f107ffffffffc7fffffe3ffffffffffff8000003f1f9e00077c00fff1c19ffff63c7e07ff87f03fffbf03803800ec01c00e381c19ffc7e040fff0387fff81fbfe38ff99fec7ffc70071c00003f6000007038600001c00ff8fc7fffc7e3ffe00ff8000000000fc0e061fff883ff1fffc7e0fffe3ff1f8fffe0fc7ffffe000381f0001c000070000003800001fffffe0ffffc47
| 2 => 0xfc7fffff13ffc470381f9800001c0003f1c18003800001ff00000ff80000fc0e3e7ffc7ffffff81c19ffc76040e070001f038038703800000ec003b8e071c01f03f6387ff8fc79ffffe3ff1c0e3e000001c00e070387f0000000007e001c03f80000000000000000001f8fc780fffffff0070006003803bfe3f1c1fffffe3ff038fc780ec7e0400380001cec00387000038000001f871c00001cf00000000003800e071fc0fc0e3e7f1009c38000ff800007fc001c0e060000003b8000e001c0078387007fffe003fffffffffc79ffffe04003f1f9e00000000e07ff81f03ffc00ff8fc7800000000e001c01f0076000e00e381f0009c00ff8ffffffc7fc78007e387c03f9fbf007038600381c38000038000071c00e381f99fec77fc71ff1c7e0fff63ffe381c19f00000000071f86003f7fbf1c0e061cf078040ff8fc79ffc7e040fffffffffc7e0401f81c780fc76040e380381fec01f8703f03860ef81fbfe3f1c19feff63c70000001ce0703c0038fffe0ec7fffffff007ffff803ff000ff800007fc001c0e06000000000007038600381fbf0381c180ec763c703f1f9e0fffffffe001c01f00763b8e38ff81fec7fc0003800000ec00000e00fffff007ffff1f8e0600ec00000e380001fec000000070386000000000381f980ec77fc7
| 3 => 0xe00fc01f007e0001c00381cf001c00fc70387f1381fbf0000001c00703800070001ffffffffe070001fe3f03c00000381ffffffff0001c00000763bf0381c18000000001c7e3e600380000ff80079ffc00040038fc19cec7e3c70001c00000763b8e00fc79f007e04000700000e380000fc7e067f13880381ff00000ff8000000000000e0703c0fc0fc79f107e0401c70387cf381fbf0070386000003871c0e3e601009c38fc0e061ffc7e04003f000000380000e38fc7830c7e0400381c180000000003f1f9e0eff7fff1ffe0600ef800000070006003803bfff80001ffc00000fffe3fffff89fff1c70000003800001ff03fe0ff81fff03f1c180eff60401c0e061c1008038ff8e079ffc08040007000000380387e38fc19fec7e040e000381fe071fc0ff81c783fc06040e07e387f0389fbf00000000e0703c0e381c19fec76040ff8fff9ffc7fc4003f1f9e0ec763c71f8fc780ec763c7fc7e067ffffe3fffc0e061f1008000fffe3fffff89c47fff0381fff81c000000001ce0703c00001c01c007638703f1f980eff7fc71c7e3e60fffffff000e001c0078000e381f9fffc7ffff000038600001fbf1c7e0600038000000700000e3f03c01c7e3e600001c000001c00000760001c7e06601388038fff0001fff80000000000000000000
| 4 => 0xfff1f81ffff7c001f8fc79cfc7e3c7ff8fc79ffc7e040e3fff81fefffc000070000003800000000381c0001c00ff8fc79ffc7e0401c01c01cf076000ff8fc79ffc0000000000000000038703f1f9e0ec77fc7000038000001c00ff8fc79ffc7e040ff8fc780ec763c7ff8fc79f007e000ff8fc79fffffc78e381c1800000000ff8fc01ffc7e000e071f87f03f7fbf03f1f9e0eff63c7ff8fc79ffc7e040000000000000387000000000000387e3f0387fef81fbfe070001f03803b8ff8fc79ffc7ffff1c00001cf000387e00000000000000ff80001ffc000000001f8000001c00e000381f0001fb8ff81c19ffc763c7e00ff81f007fc001f8e3fe0fc09c78000000000000000000e38000001c00fc0fffff107ffff1c7fc7e013fe0781c0ffe000077c00000038600001fbfffffc7fffffe0780071f8600076000ffffffe0ec763c7ff8fc79ffc7e040e00fc01f007e0000000001ce0703c0e000381f0001f87fff1c01ffff60000000001c00003800000381ce001f87e380001fec003b81c0fc6000076000fffe07ffff883ff0000001ce000380ffffffe00381fbf03f03860ec000001c0e060000000000381f980ec77c400070001c03f0387e38fc19fec7e3c7fc7e3e60000000003800000ec003bf1f81c19cfc763c7fc7fffff13fffff
| 5 => 0xe000001f0000000038e001cec78000e07038600000000ff8fc780ec76040ff8fc79ffc7e3c00070001c0380000fc7e3e600381fbf
| _ => 0
def dictP2B : Nat → Nat
| 0 => 0xdb6dfe0b5dafffbdfefff5b7dbfff24f27ae5378133604b25ae0158ac3f20427805021bc89090485008040040942a125c7138bb8fffda51fffe5152db09001ac824000fffffff5825beedbdfefff080402649dbedffcf5fafffffffffffffffffffffffffffffffff4201000a6834380db0b5afac83eeadfb4da51fea753c00000000f7fbfd9b6f67b74fca65260ff6fb75fca652600db007e0b5803762df6ffedf7fbfffbdfefffdf7fbfff042212443118bb8dfbfdff08040264d6bd82fa7de43360006dfe0005aeeddfbfdffefdfefff09048508e0703c0ffffffffeef77e76ff7ffefffffffffffffffffffffff6ff7f80fffffd9bf2d968bf6eb7787900800100000000fffffffffffffff6ff7ffefeef77e7fffff81fffffd9bf66b325f7b3dbb8b46a32551309838f6fb7aff7fbffbffbddedbfeef77c70d26974091488784fb7dfeefdfefff6ff7ffeffffffff009048a02492787db0d851ac86404062d168a30e874070db6d800b5dad9bf6fb781f7fbfd9b4b95cdaaecf67c7fffffff5b7c1376fff9201fffa5112f24ff81f4a7fc89909848b02492787fffff81fffffd9b24f27ae5379bfbffffffff080402649d2e975cf178bf8fffffff08040264f249201f4a250009d2e975cf178bf8429148aa6cb678724f27805379bd9b
| 1 => 0x6ff7ffe5b7dbfffb468201513010106ff5edaffff77d7fb4da51fca65040db9dcdbaecf67c74b05850ac864040246232450201220db0d851ac864040fff968bfffb7797f2dff8bf6efff8f9dbedff0a4d27e74b0148aac83668524f27ae5379bfbf4b05850ac8642404b91000aeca4102429580aa6ce4306ffffffffca7feed2df6f80df7fbd9b6ff7ffefffe53764fb7d80efdfed9bfb4ffd1fca7fcc9d20d801a4864000900802500000020fffffffffffffff20d068a50201204ffffffffeef77e7429148aa4824204dfbd87f080402646247f80f4a7fc890d26974cf178bf8ffffffffeef77e7ffffffffca6526420d068a52693787042212401108838b0482011020100062d168af6eb7787f6f9201f7fa5112db0fdffac87eeed6ff1200fffa5112d20900120804000db0fdff080402644b95cdaaecf67c74205c80a4876481fff92010800000090080010001ac89dfbd87fafde4376ffffffffffe53766ff7ffefca7feedfffdedbffff77d7f6fffaff7ffffbf6bd3780feebfd8b4201000a4824000fffb7affffbffbffbdffdbfeefffcf66f5e80f7ff759324f27ae5021beaddb0d87fac864264f24ff81000400009008001035801120db487e0b5c03760906dfe0805aeedf24b781f4a3fc8924f0200537811120994cda084c2447
| 2 => 0xb04cedb102434456bd7fda5825becd6ff5eda5b7c13562df02005b781112900a125a483eca9db0d851ac864040f6f968bf7fb77974fb3124efdbcbbaf6fde8bf7ff7797db0d851afde4152bd6eff55825bee9f6fb7aff4a25224b4feb01d77f999a6241200f4a2500009048500b5daddb04b04ae035927b7429100aa7da41164b05850ac864040db9b58beecbef8f20d278a5269bf8f9d28001cf1201102946fd0de27bfc9900a125000088284207d80a487ec899d2e9754b158bf8909ed8bc64faf8f24f6ffe537dbfffff6da51fdb650506ff7ffe08040264f6fff81f7fffd9bdb0d85108040040f24de81f4a77481b04a30150209808db0f975ac86c868b4fefafd77fbfbf2462324513098382046f80d427bc89fbdffdbfeefffcf4fb5cfeafdf67f7fbddedbfca6524466f7faef7ffffbf990c8518c060040db0f951ec87c8c8fffffffac8642644b05850ac864040fbdb78bfeebff8f6ff37aefffbffbffffdedbffff77d79d2c851cf1703d04b97dfeaecfefeffff927ffffa53762046f805025bc899d2e9750804026004b25ae0359afbf6bd5edafeef77c7009048a0359ad9ff66ffa5f7b7ffb9fffff81fffffd9b4fb1000efda4112f24fffff4a7feeddfbf975aece4362fbd9201feea510224f27ae000002246bd7fdafeefffcf
| 3 => 0xf24da01f4a65000bd6a781df33bd99b4fa7af5379bfbf942c801c717039024f0200f7fbfd9bfffda51ffff53d22042780f7fbfd9b46b7daee7dfefbf4b95cda08040244bdfefff5b7c1376db09051ac824040db9fddbeecfefcf4627da4e797efb9d20d851a48640402df0200df7a11129428025011000304fb1000afda41120906950ce078bc8900c85100040040bdfa7afdf7bbfbf24f27ae024927a70002124000088289008001a48240006ff12005b7811124205850208440406bd5eda582412440db6dfe0b5dafffffffb75fffe537224f022e53781336fb49201fca25000bdf827f1b781376bdf82015b7811122df27fe5b79bfff6ff5a50fffe5152942a1254110883899080510800004024f068a53793797db0d851ac864040fb4ffd1fea7ffc94b0105028804040b4fa7af5379bfbf0d24850cf1703d0fb4da51fca65040fb4fb51fca6d8486ff7ffeaecf67e7dfbfdffaecf67e79428025a7da4132f249201f4a25000b9d825b18681046fffb781fffbfd9b990e951ce078bc8d6bdc8be7df67976ff7fdaffffffdf04221240359adbb900e901c4078888420148aa483ec8d00925ae0249afafbdfeb755b7c13722df4a50df7f13d2bdfefff5825beed4207d80e487ec89042002401100030dfb9001afda4112204020050201000
| 4 => 0xfffff81fffffd9bdb9dcdbaecf67c7df2f975ac864260fffff81fffffd9b66f1200f7fa5112b04a781d423bc89db0dcd1ac8764c1df2dc81ef976591db0d851ac86404004b25ae024927a76ff7ffefeefffef6243780f4a3fc89db9d851aece4142db9dcdbaecf67c7db0d851ac864040db0d851fdb6d858fbddedb08040244db0d801ac864000f6fffaff7ffffbf6ff7ffeffff77f7db9dcdbac864244009258a4249af8f04b048a43592797fffb7affffbffbff6fb325f7fbdbbadb0d851ac87ecc99db848bcf5b2797f2d968b00000204db99001aeca41026247f805025bc89f66b7a5f7b3ffb9db9dcdbaecf67c7d20fd81a487ec890902174080088684201000e4824000b04ef815025bc89900edff0005aeed042487401140070ff6fff5fca7fee920427ae5021beaddf2d875ad96407066f7faea48766a5fffffffaecf67e7df2d851ef964150d20dc81a4876481990c851ce0703c0f2db78bf6ebff8ffffff81fffffd9b9008001c6030380b9da78bde6bbf8ffffb325fffbdbbadf2fdf5ac8766e19db807f0b580376990a101ce038b88fffffff5b7dbfff6ff37aeaeca4326bd6eb75582412606b47fd0fca7fcc9b4fce8bd77f3797db9dcdbaecf67c7b46a325000000204fb35aeefdbefbfdfbdcdbefdf67d7b04efff1025beed
| 5 => 0xd209001a4824000db9f901eecfc98af6fb7af00000224db0d851ac864040db0d851ae8743c0b4f8201d77a1112b4fa7af5379bfbf
| _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 64)) 60 (i % 64)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 64)) 60 (i % 64)
def wireDAt (i : Nat) : Nat × Nat × Nat := if i < 327 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool := (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 327 0 = true := by decide +kernel
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 327 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt; split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h; simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 327 then wireAt i else 0
def stateWiresD : Nat → Nat → List (Nat × Nat × Nat)
  | 0, _ => []
  | n + 1, ids => wireDAt (fld ids 9 0) :: stateWiresD n (ids >>> 9)
def stateWiresS : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireSAt (fld ids 9 0) :: stateWiresS n (ids >>> 9)
def SD (s j : Nat) : List (Nat × Nat × Nat) :=
  let packed := fld (stateB s (j / 64)) (stateW s) (j % 64)
  stateWiresD (packed &&& 15) (packed >>> 4)
def SS (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 64)) (stateW s) (j % 64)
  stateWiresS (packed &&& 15) (packed >>> 4)
theorem stateWiresD_eq (n ids : Nat) :
    stateWiresD n ids = (stateWiresS n ids).map (fun w => (w, projBit r1sG w, projBit r2sG w)) := by
  induction n generalizing ids with
  | zero => rfl
  | succ n ih => simp [stateWiresD, stateWiresS, wireSAt, wireDAt_eq, ih]
theorem SD_eq (s j : Nat) :
    SD s j = (SS s j).map (fun w => (w, projBit r1sG w, projBit r2sG w)) := stateWiresD_eq _ _
def htAt (s i : Nat) : Nat := fld (HT s (i / 64)) 32 (i % 64)
def idxH (s h : Nat) : Nat := bsr (htAt s) h 12 0 (NN s)
def idx (s : Nat) (zs : List Nat) : Nat := idxH s (hk 1 zs)
def hintDict : Nat → Nat
| 0 => 0x86882201818010121080c000000420d91530413040001401100800411008542c0321860a00324c8206caa1842182e00c9320c180007004402c5504c4302c4082201860000000841000a090840984324c83140001c05101800000284120a60980606c5404c4303000000000553441100c08000000001800514c020464a82641800580a430c140062982406c53044130400000010810000e00880c008290040600000000190028262102000c932083800a080c408c932041300c01926418a00000304410000000c204160090c305000000000253441100c10000002420c0000000017a2982601816050c104c140000082208164304130500000070820000000009702a61086098543041305001926410a00000018410000001420c00000000090000000008b2541320c38000019021e00000c010c62a82621826010d430c1c000010823145304c0304
| 1 => 0x1c01102008c9320c00000020821800000c010d070140318000000008404006098040c0000081101001906010a0014d200810000000421800001011040029a821020014c2048000084a1040c005150c2050500c0118000000320450000500440800314c420400000000118694c204c0000a290040800028062050028a4010600006008818000001421800000c810600000030836550c104c1710a688260800018022030000020880000002004300009082406000000a102001022090180141320838000001c20c003208020600290209060010d43081e18a290060a00324c82130500c86182800811048040000000034000000e10286282421828000600880400649904001a5150c3050d282861828000000006000a68804080020480215c6a902018201802430c1400a68044180002802203002820710200000000020000700c406005404120c
| 2 => 0xb03881200c00002088040400430412050001c0110000148304800000901c42800514802020021a2010180000430414000019221c000004010c0000020881e00c9320c00000919240600000c8100002a24010700951300c001ca418260000304c0200ca18a40980620c1300c021a80882600001044020c0029a841020004110080400a6a08404000000210300000408818000030440c000300440e0653081300c0a886418063149104c03226008260195320403000029a421020000e0288130086a1860b45404803040021a401018004110081400090044280001802204002906090a640c1300c1c000500c4000005840204a41902098000000000008000700440d40314c1303002984090700000204416a26418060000540412020002c209020000043041d0240082600000180220200000050868000e02884c0060980428000000e103
| 3 => 0x820868480e018c00002088042800048412010021a861028000000002c000018220400414c0203000000000683945200c000062982408000010010c00218801038000e008808000010022a000000000e0028242101000064048100000180208000480a20700082201018000000007014208806000043440201002184090280000008454000901440c0003802207000000308a04806008c00000018221c00028062040000007086b2545320c000060902406000000000f00182601018000a01881b0086a02600025148030000210209098015120080000a0a1040400514c0202001826010600081200818000008220200000000120000c0110000041100810000500c40400028022060028a4010280151300818000500440e004350c206a61902098006948304c00000000c2060a304c03000000c01102800c531080c00a898041800304c0204
| 4 => 0xc4182209800001201881800a4a1840a005308120600218601038000002840400a890040c0030441200000000708a00945300c000005004400000000610c000240510a304c0104c00000008021a00544c0200c021280980650c8104c0000640824000004806202a8882201800000a01880c00a418240c00038062140710a421800000e018808004090040149304c030000000420868000000008400a018a4080050508204002a220100520c8404c00000320240000424402010001c031030014520083718409006000a314c4300c0990401800000032042c000002421a005048420507014011800001201881400a488040a0053402204a8a8a40180008c5310c00044290860000048062000700c0118063480104c0000000242180020480214001024010760548314c0000091024060051101206a4a9001180000164308140064982406000000610d
| 5 => 0xca9908218001951300c00000001c20180324413000000c8490a04948304c03026418060000504c820000280031020000004841c000700c40a00214842000000007086000120088180007004428000280620100000208868000e028818000000003e00535082020b08220180058c1300c00240500c60000324c52030d2a260180000c13008080005004404c830080300a018a6098082945200c00002088042791320413000018260107544c8200c00006288240545304c0300001904010a0000000006c000b182409452048030000024031020010d10480c000001420600520412040000c0110a64480104c001ca2980600000380a20000000420866154c204c00000000c20a00504c42020008220103e454c200c00000700c408000000e10e00000600810014043485000002102180a544c030000000070808000a0088170a649906000041480201
| 6 => 0x2a020902001093008041c208806001600841300000140110a000163148100001212428000280620700000010868014141081000a808241a06425083000001c05100800000084382c4090060000000c51030002403103800c82108501c808826000e00841300a8a8a6018060508104c10008090840200000061010020262101e054c210c000ca8900600000480e20700000840868194d200c00000000000c16324c83000002c2090002945300c031880a0060e00414c0201000000508700148304838000000004806520c130000004861028014c10483298a29026000030441202000000508a018c1300c0000860824260000041105002a2641070000001843b026420260000001091140000c86102e04c8104c0000609024030d1044030100000010838000010045400a8990400000480e20600000640870000a01885000a688040400314c4202
| 7 => 0x6298220981800811048000064882400000004110c0b014209800000002841c00a690040400530412040728282180000c13008341c050826010c514c0305c429a20980001450088129a40900600000480220700000408870000a00884c00208804000a40441300050042098062151104c0004a89006010940441300002a26010260109320c030086990600000008410300102209028090d430c0000a898040589500c53000001c051016254c104c00000010021b5154002300c018a609810014d4008100000000000000290c205a2a024018162041100c5000a021a40e0053041207ca1922098000000048438000b08240a0030441203000000308381881200c03284298260181324c830000280649030014c1048080003004426005140e20400000840820580e104c00000001420006324c830000000608808000e01881c000001c20e00404c4201
| 8 => 0x290209028000e0188031020880600000090120000282861028001200881400a808240f95420c030200024011000480e028c000000000052000480a2020901c011800000e02881d8a6088260200048c52030001c0510a06841100c00000018a208000010010d002886490a63041100c5000000000200003841200000008088143149300c1400a69084040000841200002984090a06951200c032884882600c820041300a61908098000085210854000500c426005204120d001822090261548304c0000091824060a505043000021a421018014d10481000a2a0240800038062010020220900000c830081b2a6420060000304c0201001906210a000c510481000848804074d53002300002a2601068094c204c01926408060000314c42000021220900800000000a8008498040600000000050029a031020010910480c00a898041c0003806213
| 9 => 0x2028010a0000021040834a0a0860000000c41040000009080000001004180086902406c83004130000288609020001202880328868826000e54480300012128418032141410c0000002102058c54441300000000908a43149400c1400a610a400000480a2040028801102000024348518a608826058d50085300c2a984018000948304c0202208806050c51500305002184210284841100c0024a61026018930041300000240710281949300c0000a800440945510023000d1926418052145304c00000320240584544c8300c0aa0641806054c214c00000700440a000010d1140001c011098001203880000a021242812028023000000c8690a0000032044c00a408240400505042020018a62106000003144072a84180608064350c300032908098263081104c00006298841b8d5204130064202209800000a10480300629826080a53081300
| 10 => 0x42080801494008000042908428c5310803006290240180001454008000084a1040000038c820000000620830000004841400a2804400000480e20400292601028015130085000a49804000052441200000004088a00000200418000010a2060000100106002a20110000109104800000020820400000c010100014829000015121080000a89004280051480207000008688000140324800000900440800000c51020020a821038014103880000a680440000000c41070029a801010000000845000a0014400000000001400210601020000a43080000051904000050412204000000000180000204418000000422600028c12000001c051028000010044c00000802020051002200000000000380000104408000020820e0000006100000000108280000404400000001420a00320c0200002a2621000000010041400001002080000012104
| 11 => 0xc609000010021480c000018a21a0002900200002a04010000002400850000020020e000000000100000620818000020040c00a290040000304c02050002c40100000c5310850000121a4000000040102000000001680000048408000718840000320c520000000428820000010041000010804000053441200000004088000101400814000018020a00000061130029a011010000030041c00a21924000040500207000006488a0000040040000a018a40000200412000018a6210381901400c00000910040000000801050028a6010280000310408000908240000430c020500290201000000030044c00a298040000000061150021a8610a0015030481c000000005e000000a1130000007082800004004150a4218060000000c010300292621020001200880800a8902400005300620000298209068000620080000001002000000002100
| 12 => 0x190809000014d40081c0080a00400005304020000000648830000e200800000910a40000028c420000000420830000043441400a608240000540c1205001826010380012320800000000003a0000881200000006208980000324403106088060195210c03000028042901000c0104800000b1904000053101207000002008000140314850000010021c000480e202000004008a000120288140064100400000008010100280869000000021440800a021a40a005200620000004821030014831480000a08144000000908204002800310000002320800000708040000514c820400004401000014d0288000003210408000000e11300290809020014900880000a690040000501092000001c8090000905410c0000a020a400005110120000280429000014c404817226008060000000c01060028a6410000000434410000010820800500c5202
| 13 => 0x2028010200002310800000b108400003144120100292621000000e21080000a2a0040a00434842010029a2010003945400c00000710a4000043480201000006008761540424c00006288240600000c4114000002008a0014910080800a0988401094204030000000000100010c21481400a6a00400c4204803000029a8010280140048800000720a400000004010300000600800000041041800a221240145300803000029260101000c0100818000018821800058c5202000044210061480100c00000710240000314c12010128a8018000002214800000008020e00000c8103002824210000148404808000008222600000c9103000004208280000214400000b18240400524c0204000008688380000200408000b1884000000901204c8900201800010d104804000000003c00001091060002c6010000002414800000008220e0005901200
| 14 => 0x2c6490005812104c00000310a400000000002b42982601800000632080000a010a428000008411400108209000000030440000a080c40000530412140000062080e54c4200c00000b0824040030441201000008408340500100c01922088060000048c42000028a01101000120188501ca200460000500c921400292201000014c20080000a2814400000004111460102401800014430480000050804000053484200409002018000101200808240708260000029012000021a8610000002404808000118a40000520412000001c8090152545300c0000a400440000000c11060002c40901000000000b000a082440000415042040021a809000001220480000a080c40400058812040028a0710000006300802986290260000000801130021880102800003104342401082600c130080300ca8244018000000410410000021a20cc531081300
| 15 => 0x29a09102801054108500001192401805140a3000002c429000000020441000a881c40a00314c1202000146290000144028800000010a20a00524c02140000040881000000000b800a68824040a51002300000006008a00000414400000721840a0002881200002022010100000400408000018a200000190d200090142098000140038800000010020e00000c51050001c6010000000320410000908040000018812000019040900001494008161a860806000001900200002926010360145320c00000520240400424c82000021a86102001480388000000000050000190920000004601000014c41481400a62024000002884200002984010302945400c00000510a4000020040206002128410a000000000880080a0040c00000841000000c649000000a4048100003218400005240e200000000000a8014104880800a210240000314c4205
| 16 => 0x42182601800000021041c000718240000009082020002486102e5412300c0000a600440000039082000000482100000c520080000a69004280000909200000008608300141320810000010a20200000c510c001088090200149100810000b10240000400c52030028a8010200012314800000320042800058c12000001440100614c0200c000000190205094204130000202209010000042440000a420a4001251002300002028010160145038c010a42182600004340220360980201800000a30080000848044060052504200848822018063081100c0000a69024000032100200002022010261500200c0000a420240012514c030000298849000000230480290429826000042501200002a06010061540324c000009108400005444120000290869000008440480800a019040000321052000029a4010300149008810000020220c0052041214
| 17 => 0x2988290000000400410000b18a40000000c810c002004290080145204800000720240800400c52010001c8210300150008800000020222800514c1200002804290265402410c00008680440200214c02000002c2010000101200810000520840000000c810d6428a8018065504200c000000190203853004030000282641010015130081424a2900600000090820000288071000000031040000868824018540040300c29804098000151304800000318a40000524022020020a82102800c020080000a2a0040400038c5200ca8046218000145420808006208240000400062030001c8410220041100c0000841804054d51480300001902010000006104800000018221a000010d102a29824018000012300800008088240800520c5214caa086018061540434c000086a18404005110d20000282821000000021044c00a60144000003904200
| 18 => 0x86080000004004500084880400000010810700000608828010c100800008688040000000c4105000006288380000420414000018a228000010c1020018a409000000000004c00a808240000414022010028a01102800c841080000a000c4040001908200002920310000105410808000720040000048c1200ca9888018000105410800000918a40200009002000000440103800000284561a8608260185400c0300002926210100012304804008408240800019082020021a641000015130081c00a8004404000090c20000000000130000641480034a299060101400413000028a641010014d41080000641824000041402203000006088a0000a41081800a680c4000040006201002a0031000014001881400a001c40800000c9101001904290000150100800000000004e00404c82030028a841020000041040000a610a42800000c110c
| 19 => 0x8288a00108310800000020a20800420c020000108609000010020080000821804000043080200001822010000000414408000021821800420402000020020900000c1200800000021020000000c810500000828828000041441c0086082400000010411400000820828000032041c00421804000032440200001884090000101100800006220040000410802000010a6090000000430450000020220e00300402000000086082000c0204800004088040000400c0200000006088380100100800000021022800001011050021020900000c420080000400804000000085114
| _ => 0
def hintAt (i : Nat) : Nat := fld (hintDict (i / 64)) 41 (i % 64)
def CM : Nat → Nat
| 4 => 13
| 5 => 215
| 6 => 3045
| 7 => 20568
| 8 => 17269
| 9 => 1201
| 10 => 7
| _ => 0
def CV : Nat → Nat → Nat
| 4, 0 => 0x1008000028060020100000200000000003
| 5, 0 => 0x158198630220240a05308e0482080003c0041000000a120000000020382503601c0001580400013c0580605016c0b00508001027832054000028200361801f01600000407001086038228130a2078000000020040000505a0901700b01c0701a01400c1780400401c06c020000000a403038070050058000840b8100190600140f05d02a0081302400a0781b00000a0bc0381700e008040030b80580705900a0a40983f0b417c000580640800b00004e0b00200300209c0284a0420e41000001e184000000aa0201503104e1240f83a0a00ac00035034108018230201300001601a000040160020740280501e07c0b0080880941d80e06e1381005409605c000170000f405816034004020000700602b8130140f02685201800002801044118050220c408002006
| 6, 0 => 0x2b80205207900801d3a032108000aa81714c3440e0f01980005c0b302e0d8520f017034c0b8780008f84a0bc2860800a01b0341540009a0100811d94c2aa0004714236e244488000de288580200ec30d190cb0c0318ef9ce0846740415504e02c089e50fe000148d94160e01c0c936a8f10d81a0d82cc0981328a95c520763b061c000d02e86a4368800944e45c0000e2288628a0180584188ce24032c420602b0928000002165f05708016856c4283a1662d8a016630a33c1187c00453c510de2d83c8af938152020988e5180038d985703c4308c00112e08c0000a1be30ce48d42161645b91a4ba6287981a04e108c71c93240006f00048275c028802e62f4f806b000000890f70943549900a0006fc9425a042014118d00000003004a2982f4110cb0004c11f0081a8158690140005f44a08902c070a91c5242000860040941280015901c0000202924406cf01892bc810519630fe290100a23882640022202e7740082210c2d0149750d60200014f1802887d8380c82fcfb00032205cf688b0500e88e00504e654c81041682992e8a403c164670d928c2d08d1fb3f87240e0ff0382e01c1220006f44b99a42c1fc3c8a42802f07b82b0082d010800000238680b0242400441071961a41d80118a7646888d46c0a4020001780200f00014a30c178a204e0005993224625c0182b000038709091b838c0212a012000ce0d21b63500c81c000340321cf070464000480340000002114a0003706d104000598c00d20690692902e0043d0dc00868d24038166468000761664b85c01742e1a410035132110008b30083a45f800316010ff0041860bc129490521bc7c0081e44ecb2a652da0780e86b116038000171a04b4039d20084347ba2f0500007c1750f0000fd24f1ba9a05a0000d20d00f06923e6c0ac008052558370420420006e13b34a0d8659251a02c84b0000463901086734a7a44b17219a5c82508a04452c0001f0d01002004e026664071960ec1a4b28200cc8cc5000001e288859fd06235c1184a0686dc3a17803c0a49a1961461f4fc23b4aa0203e17f4161a42c00a430400001390940006a0d00000703e04d3c8268e1807000134a5859082050268660ea7609b0ba14a02020a40000190338000641ec2d1402e04545394f1a804c0d8383420a4ec9220dc3c8390000f80383b07600a468f8249004870020202004648d1223a600c0025b13a05c1c0003ae10480049010578ea8093564c48d9df00a0380b80014c0000217c2ca1c07900034e31c3f9480004d45200043a210ce0650001e8b697c0165000022a0ca800029f34262a0008a41f802c4a09c15e98c0b87812c0040e12c1ca364b89c64600006d0643d02ccea0040f4014038f211c21c001a80367d45c2791860f44d9ee196038070940925603e0040000002108017e3488d94924c1a4a19961542885c04207c124001d303c6e8268004cc2ec148cb010078281b50003043308e1440d8008001008d03e089166588e79ff36e3dc681500f29ac0017700005c1902225e0202f12a07a570049ab28035c028210006dc339351ee180340381422902106d0002e0248771868140015b3f807c89800052234b980520e4f00f10f000598000cc3be0202109d3962000001703c2fd0e0eb19c001020b814e938510492dc1f8008f4290708178d51f407c338ce186168349d90d63700389016a5f8ce80b2f201430027000008f69ba12e4c00388002843c878000008bc7b82238a000662773060001106b02e1584b0f704e0003f8d40381f0248210000c4000220321085e000040001308850002445e0c50bc28d1c0002e631c0980503c2e01f0364b20786c23903c52d2700009205c951f11805647588e0000390f83e1282c86d1320400a40014b4520000002b3661383486b0ce3cce38b300032cd80b307a000c88a40520a40b85111a30c000071900012f8a201c218d181902e510191bc
| 6, 1 => 0x9c0386500000a5f00017600a2cc07064476020071f60101c4008b700040003912268468e906e0da2d05f84a17e3accc8951e039c8119b2160000010918a09cf08491401d46c95000007800a3f2283e02485f3ba020041490f437007000000238ca07a0c00a4dc8de2a61fc3b82214c480671d319e288cc00e0923384780f01601c0880b43609c421220a22343ea471f68981b06b0001b88e8bf16e2f82b104000250d4000330134321193701ec058171f61d4149a601c288700440167b41c003158000bf9ac0ce1e80400009c36c9a194370408511240a032c2d1691664600016e0089340000000e0042808309205ca90a30e00145e8d20ec80c001af0002e047096148304ce8003dc7100004d0160a4790b306c5383e08e0005bc1f82829267c590280000803006d14482c0e064008138698000881690486a14405c021453b2268629541760705f978000334ac8a4000000b280e0ce62c269b033619c530d010c8503487c4c6000f383d14e37c0e0ba0ba421228dc0800e0dd8cb1c619c148282e48f4fd90006c10ce9804114010f68001a65b8b88000b02f0d28dc0bc0ecf900f02e3848000025e250001b32fc3703206a2c8594020083366ad0f0944a6088651961848406801a25e23d36821254390cb8291de290af00000042c2681c170025090f501c4bc628002f4690ee0382ba104e50093c41a4368cd11c2f8800974dc468041522745f802000376700b29fb1b81ec071b70001e8000791d41089e1eb1a05c83a8b43081b83b04918a4e4020d50de350a42280000d8190c521c1a084849136104649223509d461935064890109df25409c0706b1a40ac34800002548d29290524304a0bc0d666c028680f41a40f00509c66c6611324a18c1601404e3c87283819609c020864140ec109001fc135258e702e0003e8001387a4000440844bcb500e19c0005180e2d83440f0020163581d8db170680071a00342fc139400e6960001703107d4000001d6000001052e6374ae00e3162c9108ce000000a580022c010541e7038260c30041d8000781f044a0000d8410644f463a3121e740c187f28019c070f5144180000832562688a9853466280000005201c1900026819c89872000000981990002843b1432924409a0d33de3d4249341961d46e07f0002886e80019e2dc108051d60d5012513ae068ef00041e004138710089e0508b72163380e1c22cc0e0001032347380b8000884501404a1e00f8a781e4522340002101c48c6588e0524004f9321d60005f8bf1b61b80388a2aa3a4098b018a0504001c37a0e0358110bc000540930da2384d07c1b82889e80004e214020b8000918f30b81480105c01e0f01780400e000000758041be2cc450bb37c6047d98a3c20ac1d89a01c01c00066002344020081aa000d08f21840d80006a00025c5d1393da1242b0c43105208884a0026887014930a3990a0d128e55c911313261cc4a0382761f8088fb3ec000cc00046e62cd922f0ec554248000521a4510001065240018a0e49809587e10e3809e8520d62f05980f0841347d89a04e00042087362248600fb41c194b68750ca28c100f801c2cc3481f244330390d010c1e9280dc106000568d02be0700000037a0005e85c06c454b815203e19000096000000119660101243f8941a4020eb00e12c078fe06914e2b139a0602e88c0d0072ae000c684a01c134a00cb0de000520a7486070000d01946bcbe1e40d22012601c436648e30840b6488d48b71da6802d01c3682dca693b30886cc21bb16e9d8221670321983483e1a83e4f18a403c2d8002140ae1b4001681a46690b0cb2ca0000f00a0000c8700ce00a650368c611a1d44080004a7640f10000019c670004f4704028661501590f08e1d6704b802001c0146187a2d40003e1e738836430038226670020383000380412801005c071272c20380000e0f8378598312d60e00409c2727f067800
| 6, 2 => 0x17142124d419600202c42085050038ea00002c0786e0da0d2020428bf1121fc4184a010000040493323140008e27c0a47f8fd1c04d01381504e084a81f73500004c8380000005b8001765993213a09a194b28990000a50887b1000fc108860c8480af9f91dc1a02f0ab202014f08010f40840215e1462cc591830883dc158040000780021e000010531c4010000b7a273660700d05d418158001c60403ac000000002780f00a214000270171b40ec9a0bf1a00010d80a16605c5d0641b86144193c10c514e880e182038a01820f42e05c13b124340270cb0ae3a0000761ee014000000b221804076140020000801c00009a1501441f41e80102e2186580b2840009fa294e44689300e436038000381f032c3c8691124b8a420e0bc44c4005124c3140e08e1120003e0df0142e0c506900a8780d0cb2cc2383f92b03c0003687f434684001202e4238700a80001ac3b16636c57c040000f4198008841b6330178000ce334748c50540c90688f4725608382101c28c9f038392630ed8b91b80007a9ac2bc4d00020e0466c80f8172a69784b0d53900380d00142a038ef9af11c238730491fa2fc32873144468e60791280c8a50000ac0000017e0340d4788320ec6140100017a8d46b09b1860003381c1ee108951980349483b0b600060c6e17b0aa000f50bd4de2107d9b10502900981c116628652161bc0e0041163323387587f19c4d00b9d2144648268002a426c0888c04209c731701be1384e10610a5fc4d0000641240405e19c7ccb886b0ec5cc2f0672920d8cd04a000370e50640f4478319600e06ac6682b2dc7ac3e00001e8d43280400006c000ac0be074000640cc0a45a89919a54c0f0690f4129338860004983c0d217030d2b0281e8038730a201c0a4710000705000f08d2587104789d25c09c468761a87f0869ef0506509a8d012e20cb81400001080b91716c81c0200e0883301380046e0203c06e0283c8af92505c5b8fa8cd2fc290670061ac500070000009b075878144638240041de0201906d0008041487f146104590642ca1745f8fb0a21ac7b86916809c438b710c310430081240008d80b3f62383d0bf0081bc3280447408c6502115e1f08d94a12c000448b20000387b0003f009c071342ca25093a3600402c000003be1a06013a18a1a401032000344d18081a01cd1d8561800809118f2aa8f8640140000000f067116000c700000037c0001b12e050348000849a40f884154000d700a02e0148d81b02e1fc0013c0dc2903b02f39a1e86e0941900905f8f512e1c12a00400044000842000640c28a23d81bcd48000003792981c1000a83c017010748f68492903d0070a1084394d5131070105101ed0ce318d40693701b52e07509a1e02522c040044b709829a23cfa01c180604d20000f80e02108000a0090985609401c0ba4400032c6715c06230c34a6210c5ccada2d3882906a0860000545116c0920783d86938c2c8070a3364820059223a60bc000f30002840f1840420149b93413a274351324846a0028c74d40011e8050020a45b134334200210000084e4029ad45c134838cc27200455028422218931291340d8748c73b41dc0403b370918d002b12c6a03286b234368af0600ea7f0321f518a8acde00028a06c000b3422000000322645980718e336238a09e11e60149f99e0f22c4100942400285a00418c04c681bd1c09c40200001c038790d2070544998c011c584be9070000005f84e056288111f914479c0000f01c1807f8110000000b00007e0005914d0001e07205b148278178b4168738210e20ac44c580cb0360004c8692e40a00006e32e2009a14d0ca0140d01715c1b43499f17e0108702732c300001a54320002112a0261a4148012f01a4e11f61869c0038e01306081095a0005980012201c4ace8201
| 7, 0 => 0x1e00005f94f38202000000822a69213bb7a6b44280d024c0440442a2b8195450c9307030002a51e0a1cea82372824c43a046aa2fd7500a30e085660dc064a1c1e80a5e4000a68f70224f8b88003f433c10000490328ef96636e134aa8a419e0d43b05c0003dd5704224c0e14d08e000000190752fa2b0860db0225347817d02261c2883217e5340894d010bb8721cf720a20c38007fac59090b33602e06b1840144ec0000036e594003985346a0d08290640ac340c05024d40888e516fa07ba8e1b80000000001260cc384130e48d5408a000164ef80047c3705c17e364288b98002921780a9340f42f43180e1a008c471d90a017ce287a1ee0780005c05205c6e1b707a001cd02b16d0309f1d947c0f5a503d48ac10001872f0028a68006660254388e0005ccd783252664d168ba47c1d512bb91a43700003247c3200b983502290ec83d61620c71a76298ad4f71b73b21ad148082ec0001944469e7646fac05aa5f54980033603d631840347c0390f71701d06182e3086ed5b2c03be010210d03a6108118a400067ca480a7a2000348f707a811659cf064a09378671b80c8868a41a0290c3a3e4f62ecfe0841c805c648860fc44c330210640653c12d0320f432973012000b31c2050fe0000000e8238000001d60007704a3640447930d000e2c000291082900d06429200194a8b50e4d4430d0424540a11b26a4765a98a41c05a460237064cfc0008e46e0a58d00029a3e55b05d1c0028c381729a190101836946dd458c30642d8001a85aa18d6e9371e03b4ee87c014a1c7808030e5d07f8e03041401e864064069020652600a42828517c291438f9200288e10231e05946728a014db43195a29a71549af46740003d00a1be37dbd9330004b4628230f40a56594209aa007229d00038c110d0196b711701982d08c0000f0f446d438861a03d0173b4014314b99340084013b0593d22a99d82e6245689a90c000a200d00011c0018208200000002017176a1d470b483e028b281a44e61c672481f24205128750e6405f9151c00e00016d3060a4d001711c52142a95028cd4f6b4a160a2cd09fe45ac18ec8f917a73c982376084f003b5636ecdd658ba2962e14ea3e0ca52184b9922a6643e8d664a8511b85e4aa1287bb1b16c234003012dc9c5419f817c9f81d80005cbd0419250f454c0007c6501c5458a453003c0532c8722c04001955c320b98042580002cc0d4a0000d7b313b2684000ae34e66cf80d65160ac0b8e45140ac140003202ec601c917e2351b9905142e8e09a360ed8cb99d911c890d78cd28e610331500dcad5198c35800ac913d9212140d200a000000a485c064b00000000e4ab92c8bf0640647226d128a2c9497d01410a2b0001c64c5441a122461ca394d0007a46e1871a0128510002ec3c119800516a389c8171c61907dab54be05c470d63828f8544558e6000ed000336a1d3d000510280798002fa36945949000ad87599339c0a48d0006344240b9a151036d4080033eb080718e3f00849a8000b2c683388e05208c0b8f03429b43e2a03364d03280a0bca69410591a820d5294d54276418a9d1000001582b0464000c8c5900a78cd89100e000cd8a18684a4432912184943a9302cc3155b0500a068461be01da6dc67875148000250b812c3819ebc4000ab43bcad1b637cd080019ab75022ea10c000e282e5a21fd0694b148534191094080245200074e68400137000554b9c5501c8b48d00a56c3491d1008de140c39fc170598079a52128441907a682f885f83d0ea331db0d64081d57c1cf12c810ad2cb872ad8989203f85d8282ee0766ddc797c06481257930070331c1823364f18078db6204ec0019b000b243a953198f10c3b41034c601912d2501643202b38a639442a00224dc2c00f408ad0670650007098642e794ab83b800412954c29000002fc9694b3260ac6d94c606000782281b63912a99063803ce483d
| 7, 1 => 0x17e2cca80113763ad7506900037c0b83d85c3dc0794850c108d780047208d64ab600003c1904a1e005c000321ee9e80487f01206858022012b005f8290f4000b329805266d8e127022001560f70003e4001af30408c521a538e52c8d8cb0005998c800000a28d08090460a4782521b8235438a42ec0b9c083d01e0455a8003e04489323e3fa2ec4ea8c2a60003301a0008105e8420da08d470142a607da094b1fa4ed4d0b01800758f9b70002fc001ed1be9544680027c1e87826c064290671794cca68521dc0840009a1dd50e2fc6e4692e67f4400201fe38df312374a4d4c600053470400155082250191a80d02fdf40f736e000759a81902906982f3d2b006288e1f2684320f018a4685200e18a03c781a84a6400ea29a0003fa188000003b0680320ca3242ca8a4ec0ecbb1cf0102187b8600003a46b0001e0c10e28000e4bc14007a6900b8fe0c50a00b8040000007242c817046344001832ccc04149877e20a1098a418677d3f0634145c8320000820011f0111be038378c00642eca6a9812c4944d032000000390193644957a817580000038dc0563413301f3203162800050e684f68ca07a6a46781a0f41e94c0c01a42e8c10001480a49318300803cdc00f11c03c5d88401e4251b00005c3dc68aa13421e85583219208c89ad11da0011f0911762b0000b610618ca193c02e4897100a24a000c1b04012054b980011d1214f0bf000534b9155000708149872000005d869000b2d0b01135e02c600d05fe064511a151629014ac139e3400014d07054c628a300008c79a8701c5cc0b83201e594f493b0004480002b29a000000751a0020190722a036c3c8a20140c9c10092740447b80b452a1c7ca87530948db8a61682104a1721b8c34212c057c67cc996f06428d7503d5d4290469c20129be0005f306d3cdb8660ea3c03180f0001edb828b2aa8dc55af63000f42f800568044000005ba00007b371e03e46e190014c3036808000c61a728a01003c2682945073c0b83246e30c52011032b30910a2138a68611a428401c6f14b36f01c7901a42e61c000233b2638340bf4a46a00000802a211c8b030bed65730003dad890204d654b89488dc5cca1c7813c02e0009a94b6825f54e98e198238fd0000505b83d0645d4028111200fc2908b950000b740036319e9e8149930cc1d467ab506452c001870f50043c4336bacdcbe8e0000a291a8d1642cf5021224fc000c739407b034088dc000ca93d01a2184e0a68445240b8002a0084000c128f5106dc7b8a41585d4bc0c03da19002179522000628cc17e25010aa052240c8da093600100001119c00000000458704078ce29037c07b7e65c1b8000170ea1402136d534064891f05801d40c8000b26082682b17aa69d58a51483f4050290003dc00009526250001480004b41904d0f21705dbbc1481e03d0e33940006e35961c2109a0d60bc108cf8090f408ca42732ae8f91d9d9216a7cb6b330007b43681553473ca40110004c14522800000136044000b19d2148012594451506e02ec4e2c82520c8158f70ac269ba9471b88b4e28695340a05f94310c0500ca882e8239b2064212465491268b2001db8000f4a1c488380ca1b45216e50a97c0044a0007e0190a44cc810053a10520000000a042685f193c190caccb89630e640370230000a43d0f2244c38b725400003c1e80007a1a0190040f4b312400802860cbe9b01da0f5a514d032948a680058000015a8756c0c8f6a5064ad0d589348862cc048df0e4055290b607a66004b0b290630673c80006dcf6800000000761e431c1a42c9b016c1a0000001484484a02e18ac5c67a8a376bbcdb8d0128c84cf9df0003d0c1ac62684941028b7ee0f45dae030ef180a8964da2fc14ae63da2ed53c054521e8f800a19e02008c720b854102004000ee9438b65b8001f78002debda0e8dc306d557c2340006c83a86902e6ed211ed0840c8981ab
| 7, 2 => 0x67a1b89385c4be55d212370002e98fb3118067cad0a7522c040028b8f05c05907c0f40012a8f06806c80c9390220002f8170006146e0000006a1a18510642fdcc28b1b8330003240000b95a8f70000200b9c30106c0a029a17e340bc09c0be340c38004b83507817630e61c1905f000348003980007655b2db2d260c5a017010021400321ee7e4000d007653cb987a4f40806b00005208cec8eb582a60780ed1da001b2395350a686881902e05cf68292aabd819287000ab00400a0ca2cccd8002fb1464480050e598c10141b8a1d451c2274638100000141f0e384a0d27654105c0b8194ff00938e0001594b484a80d919b47c60c6d171714a802b0f7052948000635f0509d310021a638070c447ce20a81a82eca0414bd7094ae5bb80451664ce78da1766c94d2dc11c2d94c01902a0006512501cd281729a05c6a18faf658068478017000a0819000022050d08a23da0006629a052b780014302e34d1b86600a0f46e1cb1663e83a84a0eaa40470da8a81b0000ca1b8068790a20b85d9290d045e86c0b95702ec100027f3ce424041660105d11f1585929e876b590004d57228529a02861c305c4238780fd500cbc7bb9888ea693f237786638a59d90ec05c348002aa2698d0f702aad8a43200a00007828b608f24000864769c59a8000642d0418000887886a8cd174b200027c39e5a8b99fc1b80ec0bac750e43da117308436df930d01e08c283640001c9c786557a000d0a358c02080013539a0000a1d95102180008e0880280ca06032340ea0d005c1b008b5547473c581035486c000086046028e7b395620045d03d50e2fd7a88e364f5c5f80831c5941480047cbe4e78a438e3dc002015b43c0000e412c3c0db97f0f47b4d08c00105f43ab930400385d029154210000cb1b860da086e008a1c0000f45a0005139c0647b4e7896530b19498230eaaf5770650002cc0008330a238351571e8a75d30000006404186500020c649313da775888a42681b91f18e516164780090640a4048f04220c846832084c40000a45a0289120290bc2b9488fa01005d7f80030a37c1480426a3b4000bc142ad40e11a0d2358ab86b2688ec3a80a6da3d0f6a850221416480025ab18782e60ea000bb24e3c47e84193e1cab0955b1d5d44ea060233dce34002ab0ea8f85d0172420c9020f736ee90ddb503a45cc802873dac31441150fc291a2364000164148231e0064dbbf250ee501122d00033c62976100704001491f4285750c90b2695878a40005405f9833600c8729a43c2068dd88e0ea0284028501e638a6a3e1a20f5738bd1885001e84e3002f5298170850c05b19b328dccc8032064028d22b65802fc000003508bc1e9001266a1428f017a51c6e49033e0380026f0f20ac118cd0142f4438bb3506842c95031cc8952a4218a05c000171a0a28942f5128411088321002380027b18a9980024e050080000a15682103a89a1b80003d135534534000a429a341ed242056340521d910c5b5f7b751480a4729df0a03e8118d15621945220456ca319ab951707905c3c750e05ce08a46c681080038000a08321820640005d8c564928ca48233f4068341d93502e1458f002a6dc801b751c5d06986a50e05144017194b440528729a2f5119613067102513a02246c76a620003451f0ea60e3544a82b4ce51ce08694e24542c96660e08c3d00a0000ac470000524249107a0f4520db8801602cd449b229a5b9179ed000ad8860081481084682b712b50a4bcb0643391780f24c258a68293082003e0a40102b00b93726a3912cb515684a02c863574514b883d30e03c5a0942006bc051660469ec62a045d48dc5d800000810928153da36850a95008000000750eaa609a9d90008116c000516524c9a871ca0003d02e1a0b81488961b8915520a22e42dc001fd36ea180030d4e4b11021c55261e80022400066ccd9e7010000931375962988d1ed2fa0f4052d1
| 7, 3 => 0x847b54c03804684c0008024c2ccdd80e01e684a693702e1fd4d08d0000008f85630e521148505f05089300f2cc8109a19738a3708c115342690280003645b8003c002a8e86828705c0f4049a40ea524720000d2ea8002c01485c980981364340b898e17eab8680c350e3699eab1064044d780001602cf6a871c0a295032247ca2cb71d95144b4780000222384043217e2909e00061ca4c003741fa19000065064bb81908e11c0f4488e42aa638211b20b20010502102e74c528f20840105c36305c300a407807a00048832348641450930700e14400002a0241922851e6ec6828744e3c04300050e330000076482900282e5a2258190321daa1c004682008dc002bf56a000a82341662383e15502e20d022556442008980007a74cf902e6547b42f904321089148c3526028e50001701b16041a000000000f73940380000050a314000c5542000c728d000748001af0d0a1d68bc12f00f8001cf1e0521120a15fca2c000002fe6854c0bf11ce48170001708e9658008505b62ac7c05218dbca5229a488000ed36e6a0801431b820c171b20c8268088005143400c81703225c9838b21238d3601950efb89a29a040b2c178c57245f49d2987e60a4281d929a344002a03162ec878051760c81903211a7494397602e4004887e534cd45a0232e61cc7811329a595439d94e24c07c88e0fa3c01483d58c46c190196b00a4b985129ac6a021b050e4303627b3064d4ec8070d22886d80b1c87917c1a901417c003b90560f4051bd001129168230012aca68595163b40b8d064c3d0a98425ee229791870000840000000061c7d8291b4df55bb010222459184d0140201480002e00014a3a170554252040000687616f16630ca28ca0003e57b8490be4dcf72040003c06f0961e0244800712005cc2c14d1660004980018a1643d0000466c5510d26d82dc171b7292000780802682903430e0007e88a8900ea2b18300025c554331551062e0e585901c3705e842464000d1939000330000cf0ea00047019046340a394d0008a014abc1ee0b80783211cbc43c3070643945d80000008c793bd50e0c83586426a321601875806c8a3800324064190325fc020001724aac48e28ab000f1d141cb0ea000078291746902503276ca1c2e27e02e244003ba3566c86fa832e82182c8e30f48e97241a11c251808d10000254888e78217c000001c6a1cd78d007a6380016111ccecdd9cf332028cc87a3820445d000000ad49a88d0a04b03d1a422a3405600f1a06a1a50d01b6685489b78802801000062c4314d1424b8ce09a2830ea2901e8420da1f0a58b003420d211494c41643d16d29a044002042cc749bf96e0707c4682802600009b80a580218000a41487f0680b6710a1c62b8284a3c04220446e0443d22d326000a6953798554a38601eea85212323a017c948f01583b4000322e6a1c9312d17a0f4f78a4180001849305ea3dc919485e81e89285c412a45a298e0ac2fc001cf034000fe00000037ca106e1863140a0c534a0a4000a339e6c8848231c46847688e594294564631be4a8e10752dc8017207c7d80280009a18aa38b88722e67e94883238a001140004d8370401732986dc3900004600059a8a5002ec1180050ea441736b540000520cc0640c8c39870b802000000000bc43d0ba66602805015304fa0be800346000118510843581707553a234a194d3fa1e9378171288286e2f90005380b8c324a6406e2cb19c09c6103d5805406531100008c3a8000561a4001482b61711bab901c358c20f75643e50203275c369168322fa450b99c50e4348c3a8b36e2500414326a3440b8312444946e07505217173921474425459250563c16033500008ddc3e32004e8101b230ea20d98321d8ca00005009c5206a1b71660445f1fd0946dc0422d3f8a1c078bf0f42e8318cf2b60c95603d3f0a1d6e8c302e2cc6e0f754a448320000008b45c2145980f414973
| 7, 4 => 0x2420f43499803c01d4684239e6c81902030e5b814bd31b8d3c1c1265807f57c023034540282bd57e64c5215317400000086046001592080e46ec9d04107a8dca68db548a006f322000ee5510f910c5f4021d3000a2c798bb26a21052000000640a81d9000cb0680da1765cc48a6c1e4000403981b816512310142a1dcca9a290a289514032e381d419317e238ba36436e1fc4200009c044071c15300107cb3110ca609186c1a01908002e02e1446f83d0000001180a4083a56c0325160206d0320bc1d5d50c50525d8ed2a8014a4c0297d2804643f9c54182389e0cf0c8244418424245506503d10c001ea83d3a40a4522ba1c01414598e596201413161ee498470f0000b44a009530e5d5659850e4bb80000917a0286f8a410c020681c10a033cb303b4de000001cf05273d4000029a0c80034a5560007d00012818c103aa1e6534601a12eabbc32004000000a014d260738f68b33f81b9e00f75a86845d84e27619c792377583dc00190032370860713f41d4c100f0002fcd99731e02d4ba823292598190007e8a1d451750d2a3011a480e4714170002e6648000d02e60f47b85c0001a4000a4582d44c00830105cc5f80011c61ca6c69364000a69a16907b400050064000e128b2a00f44889a5000013d88e2902051407c064239aa0c51b4810358848a4a1c000501286dc001730640008932a262525aa80f0f428549b122aab2c7807c1a80f4190f022a001438000cea2838a8122c2fc82814602044fd08029a5404a89a1664d41587a0002846e14d3be9480492000e0f57723a47c54102041200cecaaa4200002817086180024d20002768d1450835306400017d5803b0de9762e64d0a9ac65fa68468b24034000fd0dc064170581352923700006701ca209c800000ca87c28729a454001c3052460d0884336000d2ab60be1640517229000092aea5800a5e50832aa0689612601e4c01aa1a53402807122336001149c52744d09380011c6dc000005800200736d3821d4000501e0218119353823800019957a424a18c50fe0014530328ad14e09783420287932200045560b1b22a244040193080446dab2606001e49c50522381e8f74f6ab07b85c1b87384707b1a0300f6800468b00079fa4ba2516018b0f818c9c84a63e05cc50e03b2508c3817296c189b8640143b8680752923c076b4126a000630a12e26111e0f7000c35ec309000a445a02994c1401c072268748000f71c605c3d0d056a6c8420293480003590032077ca5c96884194052551f2108898c5494b34053bb5d4024923d3408de0088006e64490401107a03c000d60c6245a105c1e00011206e158a1c078a489e000001c133eae8798000641fd488df1a23c06e0d11980ac66844694245600140001d4000290320c85981f02e3003200f530284780325c81a0670f905c1e15041a290c943e17358c268598280920006891b25a4ec0c8193b219400130010a8c4e2871c84e8000001e43dc11974000a2c3192618a33c1493a3da0685b0001b80101e8800003dcec80005201c4a1a1376fc81ea3751a5c5e999b350a69cc22f50e1a1720bb052078070140c87b4d0a930003dc66a5f0320017c0001c014019187000000118420007647a12202e4d16d18e3432a8781a818a5a411811526e7d4d95044805cb7800000bb815aef012349d3c2005c340670e01e00015b2810000adf78001c82901ec3b60838cd78910648f062990014b555b3a01485f8988000001096002e1a0000b92cb47c5d4318dc0c831467a2401e140e78eb0007b4348a424a810428633f47b82804a000000710a4046ba83f80000040143a884e62189d0080004642828b1929380012829a000148dc364000190591dab00cd9340a097c0b8d42685e0ee8756402fc000bf3f8000330dc3066080c81a0080ac5f86c29a6a1252cd000c10000c00940a00b8df032b909bb405300006da2947c531442b65165a4758c0
| 7, 5 => 0x14045c520652f6000ba88d49c8dd2a8c5052520470001d29f850adc50ebe1cd2820000011f20430f088408940006dcb914b36e001601f1000a1c7e86d272a68be8692f04914f8e53b2aa102125000001ccb5205ce51688f03500696013469e0008fa080ea0388603206408cf210c25a2ccd91d22501e85229c0006dc2c9cf084020feb121a2290a79837dc02862804292000c122d5301b09a0dc28400000000064814e128824664c5d8941b8c1cbe8000340003e3012ca0c8001b70644c40013736ea05c30dc0a061400063014000002910cc191668000b2be4191f156c7b45c134064a45508d61e44d1b300028499c7f83d0b80ad498c91e00a4002b20008f89b82e034690f680031c2181786f0120004682e2989e8223d44840381c004064001b829a02ec10d91d91980a43708e05c554210df00008c5d8311e03c03d08019e8f9610dc0640007805929a7b439004000025cb0e426a6dc7b8230642180480046e420eca6b522000c388400005c4700017466c0b87f1a8359271b217e2ec9d09638a2906e0003b29cd1182b0009f814a3e30602000064596455438d1516c5c28166106164c730736e0000ca9a000b900703d58c6848db680da5bc0bb0817e1640c875046284ee97636e7b43f8232603c14284911a51d472bb07a000b694047c1e8a687522c239bda540503c8329042923c04d1852001086717357710820a8b192a1c9b8f01f40006029807b00c7902906437d0425970a604001353502857b8ac5aa244d40001068f036bb55f8b941185e5c8d29450b4524000a5b690521709a8d00f0315120bb0005200025534230c929b70c6238fe97d4d8ec8c9829022b597007508405cf81d24081791782902a0000029302ed28704060001957728d1006859f2420161c00003d7dc7f0b32d630e001021fa10cb00300f03f44d4028e00da0b8c185001e44945ac034208c0007f014384171fa2d4b18c38bb7de0010218728ad941497d0de821508192e4800e10350d6448432870b246d3d07f0000002e190546001258962846c82102e5804b0721345020001404d2e87100002314c0016682050e49cec0055105980008e1a200031a751a0029332a50467084a00905d118f69ed0ca170e08f066a5d0000000080009a86e0847042c9fa3d2764db8dc2181412fc626026d1441265c48b414a370144d0688dc14c0a4704040641c8d086411c0241e8001b8aa0599d947c4d5438f000002003ba7000b2116a981481dcbc36d18106804aa10147140000001200015b4c0003422809a032d05458e51e01f03a83d02ebfd6311b0164e8eca085f22754387a04666c4880927a18c0ba876fc140680ba0005b4d90001221d4002881e4010000e32720000ba0428003d8b1d30f853419329342bd40cb4c450539753d401461d9905c0003c004a821a020411ba4474a1dd90ae02e6be583621c6a458082350e05d602c61c86c87827b0ca000982c0882b703d28b24c03d4294827c6dc079a12a0000b50a238a748211340105d80402b014ba94c0000b2029332bf2486f41482e6642380580050e050088006260005c1001e04b8c719f3040007117f4485c1428002a033c520c0522a1ca80790ea53636a2d000128cd8e40c638cb0a8b5903c8418630d2604781b2516af89a80f1440002e0424080a4d919c01e00000113200a4c650321a2001910320f4339600322aa0805d8f000067c681f02500a0fe000148a1c0b98327c000000f00f2e24719cf14830d6e8000f46088ab7b0141a5ec850000660251870840202680a0dc0f4dd8d6034738040df3f8039604120760000aa503560008d1376a27640022426e0656c06585e1d5021e401208c043b4106fd4509d91ee6807a25550a494a680f2fca1d5c0001028ec0d00038a10828042172749529a1550bb956176052108670232da00145b1a3be6a0d89e90164e8778001f4a459099b50e4984306d0bc0003aad5
| 7, 6 => 0x3920f40519b2a64008481a000a056c0c50527147182b22a4ea38ac80348a00ca281d20806e09650e6dc1e800530f14800d01a82554386351660c002821588b96e2d260e708282f8558239600080422c14c19001e0119d2241f4ecd57029032c183f28b0e433d7200947c54d5b800886bc05f9d91c82b0cb8000001b42f88018a0011a3552e6c2c1eac804639462900052a206f8bf636001751345646846807f3686c8760281480c81e8800640c81e80a02e709d332236e0ac000f071254c5f05010c5b0781d905621c5203816c454088291a43dcfd13b448028002da39e30c820324b8054001742a0811439780c6ad8051cf0641994000f29aa2d408f70ce0a5400002e6000e787c11c03c6a1bb134f74d91b21b88d06606c0c85f89d82956461c1c1330e4290bc1fa3644d0630e06ee8907183d05203d58a936c4b00dbbf20c00f5a5a87178f3caaa9a1084e82e000000a2c002663201d1020d21ee371caae60001fca4814174748001400001ac78065280324e93270140104a1f05301e82f80010ca1d489b20b805c000283a4a689688e24a3140018e53417d5a0e2382bb8471fc2eabd86e0f7010595310153409289a2c5000381601873701d8089c529ab3cc38f087e410c806650e0011f0006b21e82f2dd3643cc6893556c6401e9fd11c370338381a0290ed0da1eea2943a373060f47bb1801310cdb81a56e08c518b41c8c9ce29a1000142539841286c81188e36e42c6784d5808117505001e014b98ff50a61c2e1f011c4d411a8d45208cb528b1024dd6c2f859c000421720560f4000db5dc430042c045ab88401a52900851428820808c7800000000227800032a885306550e0a4418324081d40025329a1a4e7b812de3003e3ea25051c3418e30e0c80880018a26831a8e00003d48800076ab8599555264c0771d90000e12ab001540685d2820526a15f2f61763501e9431b84e80028509a0546280060e000e2b3a517024ba2cb180000000413e2000210211661083e0a406482002873774020f0b0119c6a1b58c907a6dc000004a87643613533e05ca79501220f54018a1b8540a7c346900b80ba99064218ecacb11c038ea166000e009a03204e330a29a8016024508073f8080aa80001ea1d02299764268e783d12a2382c8b40008902f878514a447ba98000c28dbb600008f8000a26af09c1c00a00a4b43d1fa408288c800a012354ed0e3000e1d360000f43709e1c26ea0f54d8080000007804a0004544b16f0d26411688d3e023815b6324c05d479423645345a0c31e021048a9826e0642e32a200d6d6409c42438c00020292aac2e153052000590295ec4a83e0dc50e8b64f00a0eaa45600323bee7c211fa27430d548230000a4848381584a05e09101c764628000eaa4c159a10d0cd42f2eb0001c4cf81903864c0514950e2e0488c55dc1959d8005f01e8000640506ed8087f7444f0e380020403da41201b8e8000303260a282532039e1960d42b2aa1b8118000461d0f12b41ee2ec000ee224728d90c5064371673422f0a2065800448a040036f61a3c17727b062290783c902e50c6780f0b850d1d02917061ceebd700048cd080017803814ba06ac0649880a57a6dc0d0172e30d050b1c064a680010029e0c81400039e5d8479d21600014504d3642196e9756c603c1493a1ee8dc7ca8b37605c62bda0644d1659000520015728202230c001b20003f80bb263488900a97f1440c89d1661968a0158dc0bea84472a500038cd400f1980f47cb1250a684170a40100a40bbfa0b2000b793002a8101027a000028268000ea001de069504bb0d0afa0f4000688cc18b16c0c80a38405c5fac061a6dd768ed50e5140010e296314ec8f21b88f8194276d6708b32042926912720811a4c18200a000050a78cf0f4108b880043a66c781653647143bc0d3a44d03fa0c4f89e97aa5f02a064000632680000003836e0645d82302a56c14900
| 7, 7 => 0x1e170118190008a14c0ba84c0013b1753942913d8a42ec000a68e41da0003200054aa206fa3e064219560fe5160e1600040524d44d03d24a025020c31220c8508fd4083157129301ebc143851000410000f82a68d86f800734164190b30343723b2cb0460240000f02e301428ac000b003a8175a8001438751b80003e94d084068b99a817e3dc6038226a390000c58d00f40fa6700044d520ed02e1411aa3e18aa20e283d0ee03d4287f6f474c85859084340c39fd2083454797224c4d4078ac0009bd8216602e000d096e0521794d041000a2c002851e8190118c00f8000b9b160463c14215561220d439fd2840c896817094da43f957000a00470000000ac43205032764170000000c86314201c6850205c5ea0008a8a35f0021429151e110943987862c445a142308210002c200073d1e08451645c0001139e0004a2e410601d870235140023c98736e0f467a3a384bd87b8290a01ccc70195f0020661b20006c8d89875143380b8000bed9154038000044272ae0c6f3d42014504b48328293f43292930a446001678074641e8ab80a11a8111f2a312c2446032e1be4f43a8a40e0a7d70b041acc100ba9a0eac98ac042434ab8c29b4694a80600230b3194822122ec244b0a3630e0c80006e210fd42e0ed18a6a0561b261a2386e1b70008f81900832662c0785950a5347f1121fa0f4000631fa30ce78d0186a1dc3ac03da5b95580047c1e89ba3419000021014580d18780324780000008e336c114982e50e3dd4900a54a000223170b803d88287000244960ed00e3dd061fc17018c360420000001948106505c3288e23a754a69260001294d19b81a0b8000000004a811a870d07046a0941ee3dccd9fc1708a14387a5107f4000b300033cfd1700ea3720733505632848800290a159f80023e0008d8c50650cc000641e066c9a075008810191a430e044ad1d93421d4038e0350a15a70fb5c0d11400321a28b43d0084b27b4700b33860019a8e05020383d0b63da289409d43505340b8790002389a0c93aa7198607a032ddcc3a7b0641904a229516bc85d8c2028028cda3603268c600002a00006e00f5343350b4a8014328000422362d0489c13649c55b0004aa6848ea4e046251752010003941480011c0f4a687f50ea44192c0032a340012d4087e9e4af950e610750f25422983ca5c6320a46e0001ee069b796d1bea083a9a87860007800046e03d609871a0140b886338a238c983231c70408a0455c01c9a0381e6cdc5f8653da1397807a0521e9882850e40c8372cb0165b80014307a3f4dd88e36e6c8211cf3820015636410c0a4521853e0238ee8cc0fe1fc6f8a411c9b1119271600e0148eb0000244092d5941e87800067e81021023268640538d00640285e8150b20c8e114d0c8108210680000a45f85c56c60de229131c4d4d083d2369fa2e0753b00c83e38f0089bd0200014851c860322183c0c38ce29a73cee22c500001e080a2a608ce10097925b4d904a123005488c30842ba0203223ea203d08d15c955428b300a000508f93f48a0050d60524f1918150c0764058d10c6000e29e1052908211901b49541708e73603c0000a200000349c911c7b95ebd927c800000293f40f43489a32005ce79b7064608320df0a0db8190862321bc26baa10667c5c3ee36ec184708626a1916614826e8bcc38e12ca2f4e791402e9d83a84a2e44d5b28005103408400051073c2809139e010c983203e2282cc5501e4380002e61c6c85eb351a0000280000be0007b8000008115c0a202e068e780055624c0b9120ea370148171ac0015704a0004b4210a1568684780428fa2e80b93a516000471c1478045450bb2e48108639450b218002b13141acd08bb4f67e8158c90004dd600145aa370e085945e001700d510c0a1be0a40000003943f3840287503d364a88ee28b0520006800f15c4981197330e068df21d5422ee10b353426e195029
| 7, 8 => 0x62e0e15b24200a6dc7ca375800688d8090ca3c0688dc213034000ce46e534e08c51ee56cbab52064024c98002444c01eb980143cca58d11e04d42e0000f8280670661902ec4700002a97c560ca590a206288d0004d1168eb00033c0001950861cbb0171a26a1410f05167b43d2b2200554213f90cc0013d03d0ca540f69871c44300c886536690a11c146e66c348a417e64c5da8a39ea24db8803366dc66008580b7069000000000800231ee331270c55450947ba041b83dc1c24e0f03703d0043a4f244d0a10940205f8f435231052221000331143380002f8d08dc81872448ae650854cb932d084344930b3640ed40402e0004d0c80590004d01c23203224c14abb0c61807906928ab2c0b8230d24306e0b611c5c00015041002d8796647c0297a2347e02e0bb07a70eb9826be91ee46c8c85c3f27646283200803c7ca9a6080c89e0421c66a145155452001601534be765169431484243287c2faac8000090000657a9e429a0280b8000d2300cdaee0a03c9439870000d556a8c87ab003a8112a0c2872a62038044c180f29ac04cd8910100005218260c6ed411c1580191429a8000b7c680df36ed15061ab44e0ac6b0e0166690b99e42a028c62a3d084adc87017370259a506908472c11bc97c22517507c064a689a9762901986e229408a343aaea0ca3ec0000414803e0106d0ea0681e9d92e8908c199b0000522ca8f3eaca8a40006680f40046e0002fc0000f000010c38f716a724391481e00ad6c1261748b545a870528a0a4aa42762f41487a02a2189108109410805a1b0f2774860003a43e4ca04211ccd04d17d09a535022873600380008e00a0640b88e0f10b1690f739c84c17286000c88c70320d2a01d123255cb440419639e520673cd064314072870f4201950192702000c8001e0b100000025a8a0d4059502b706d80017e1ed600005c9074c9808000244000806c8a040786c0b28b4a6af8426a74d593734a8a0a3b2d342b90159b72901341483252225004934000764d088d26854c680b326e88c69029176488ef8e004003c988791046f0dc175734a681e9354740500000a30a00136b313b2e6c000bb364cc01939a26a2e0000c570e05c4e000684ca06a8cf10231487a7b22a660042886c833c0b8660700006e1350821643a93707a6f4148501b4ef8600003be2cd440423b2f801780406431625ab617440c72b9c66a5bd43c422581d47803d0f6a1c9a86e0007663e16e212028001a402ea1cc0b9402ea716580029a025139b374a09d7513b0520022b276326038000171ee38c7504251f0f40000010e342240001e000145a7b5020240025f50e190b30a151e8f8d90005643a01480946e3ddcc02e0220200014903260c7b8000001d5490cf0ea5c8072e151000145809008000d08b319e25c0217d0004b4710f73f40003308019a020000832005080002e50e0a4c98cc5203706e0000f850c190a6000bfc6005c0003e8000720e83c00421950a61ddc99f0002907908e2dc1a5e213055a33c0006307ae70cdb061340000280f69c3c85d200296748948215222180a22d39a1985984d8220f40b8001da2e96000027a2591982900032cbb0b418a5412a9486945345314510632d1e0004e6a30d40cc0006e00503d0008a13793d0e451ca80b4070a9d6c2ba34218071940000bfd600c81e0c28e2b181ac2181e8e304608163a66530464a6800700b70768d0408218172c01a4d105f83d4a2330fb313274d8894ace17485ca4be000a0b80a23b000218f4a910000005600f1b6dd4d78002a01ad910f08b6a1d032ee070234ba82b3e0a48681b729a2d81c00026acad5594f596000d4248530e1c0d0b466ae484700b1261900016f000a68000200000c9369cf66e639782ae31c29112000514b05439b73b2810db18e0ea14059b1400053591800088238001b21062e85f87d0000215e07f000598a39b238a1641900f8e41e8c3804
| 7, 9 => 0x5d1f80b817166001a7ada1ee4ecc806e2a630c118db01e0003a9f00007b4d083234254db0832052190c71d907603c9336483e3815b03d0228dcd085f6c6749440322442d1f01835804c1ca05e05c66c00032636e684b00818630c9a02228e05cfd0420000540a0e5014340800211e0b00d90f70400264b8506441640013a6f67c161949040c5c190002cca45978cd252170a6a04122821661c52aa1381936d0f86dc000672eaaad43a3e3b420c2c81a03208cdb9c1000a600000a07a340618fa0a066c3f973376331871a41ee4a80d1091accc4000912e2b603a9350323443e85e1a4128190d014205c0042800000007945106044149900b25087b8e517033d140001f45847b82e00006902000170ab8000a41984d4470be1282900aa883f21d49322d16c434678dc1a21fcc0a240fe2284a0db064a6a4886d0000c8000cd620f340486600e2e852340510c04db95079e1e8780d05e0a1a129b7148010f70f764ead09ab0905c05c3d2871da8d0ba86a20127c00284000e241917129a000551662f033c4b01150e0adbf823384be00733d364028d412c2000c87ba883764d4190ce53a0a450aa10009e8001cf106a144b0811922008c0002900647184d580ae43e8bb36401d90a8b51661c078000ca77c050325800f42fb3450e0c9a50005ba0021c89153a2907b80000037c288b31440a4118637c4269f6934000000a4bd00001bcac8e42b608c209cf348a3c9a1850ea084192500001ca330ba05cad83e9cf010000212e64004945f8c34de0787b8b41e023814851342c0d4382e00003c940000002ece90192aa05c0003d4f6748e91b2000024358cf3be39061bba30aa8884976522000b8930664064021355d02fc3aa9a0122bc14b191065249613c01ca1c0013306468c359a0128ab8c387a076f81730d233c708bb0941ee5556d32605c234000c55d4f78d78d60e40f42814230e0100000a0000287b8f95221e8be800450064dc059484028e135509a6bc52155240ec0bc0a21ee195a122f09a340381876f40007b9a135e0b8dba883646855d9b736f238660757aa6dc11a13916494430d050ec1018aa55baee97a87029aa200031810608d6090e000001692ee1480643b17300061d458a46aa2843e0830d24c82828a14461c0025d8623b0fe07a040690968df394ba86296d2e405d480753504744eb2a11ce9c9b8420bc08d44130540640002df268535021fc0b25341594730e3408412731c524680a40006843f9508aaa2d6602302202cb2c4811c0010683d35e2b0780004722e07845b0148f01428a1e4a280009450a4341930358018d050210b80c80028590a198118f010017c00204412a1c520635dc4e4190173fa51c618d6750145670de0466bc7b98729a08c6200a1a067d45c3207c0a49a0bb382044003690d61f0d98c516831546c1c3504c0078b405c77c1484201489d5c18511c2dc1c2870001b9b28096ea30116b4a5145bc2e0f0218a4cb911023e61c001090a07b4780e2224a055fa982fc4d19f8005102f5781701a0358b2884000534000001f600068020728ef43f83d252a6c000bf4102fc3e1751c8954000a210c0286a9cf10c164ada81510ca1ed08051601c69109108239e32f72fa1398487c88e37114817560b01dd99f128d0c1196419c2d00000f65054000329032b38682915164611d0004906910203d66a001141a80004d0a68cd57a05c0d0172961e80d1b81a4000003f517e39c0013705c6bd4088e02e5546805d010b71671b80463492faae6b4000088e0814830039000006a0a68dc26a000648865ca2689a0e4000540378bf580d95602a00320c8048005145343c8861be0641491510c1d4618751763b8003228ee0004716e0e85b95097339e4e4eca5c4644b49801708424d361451649e8be9a1128425aa93526e2001e8597c4a2cbb8c5446d4caa8c53ba66c000006c80247bc8d28e000efb250141ac9a0f7
| 7, 10 => 0x6744d0858ce0000ac190753a6764b902930e08d45a880004e82500a36e050003350f4044ef8142f87640e28729020d6b85c1eea2c67894662a28190003700009d18e58c6140baac000a60b72932722cc6b07c2a06dcd080001ea613784e0006842107f0c633c7d04234a6bc7187f26a0006e4160841d4040750deb2d688de4486c8a48500f403a5705f53c178d19f05ccad0940830643b4001b21b84014c0074be1946782e0001a471af64081ac7b8f71348dc8d832698ab80007f012cd4d09871c6000a69bf51e000001af0b20f5a68177ee2384b2131941d4113041b437c170f73b861c6a0635180015e8633b25cc14a8738a8a11a01a1e4df814aea0ea3109d29a0e461d47859000908000002b0639a28bb1e0000d40f2000a680223e750d058580a5c8338002ad26eaa85205066a0f414829000290a68420000000002b0ea79c000dc3640800ab641c03dd031300643b46a000000201720a458030028242000cb8190666060000043901e05cbc0112e44109893a382390b2c4e3b2315b2000292000000ff0c6711ac8bb0ca67c3aacb5980741423e04605d2a8293364923613131ca1c0013c0140f4b68f7008370a6b0117e8e811800364c40780cf2108a54a0e4148534f817d00038c3d0235b8000670832aa02814acd1286d03d14d0008103d0d051270834ad65be4c05b0f04741d46494d50ea1c089ed30ef2c002c052200007c1b0108125000e11c8a03ca870344e48f9cf4740c86e1af00000026add3260000013b0b290a229ce0000f5892081a03c06e1500006089f28750ef2ce78f75341e8000bb1346017501a0000000036130e044210230124249d18701405c1e9b766e314048c506425cc38078d40003d97d4640654587f0007049a80a01430c00304928908210000002b85228a29a6dd559da31c1ea2d800134020190755880005a230350314070234f4000029c07d005ca6ac03260d41e87574ea04598c307a8905d2d568008c7bb5512c028001871e0be0c3b6f200358513340d203d1d1d91ee0016b00012c5cd7a30130e764e4800210348c38f7730c9014a8500060cb702b1c64d4000b55ec1641482950e001c90a40461705786e00018c190001f26857a22c174a00003190f2a287b8a1148f400008a5103e4d0869514811822871a86c95a3a811c1289682929a1645d25f0424480518300066c31b8a5148e9429009064b5e4a040b203c0019b1743505f8003b250c7b82e7cabe4660002a0424003200a04d44718e30e46ca3acb0529087286939e7f4670801f2d290b8bb45886c3aab364a1d45d8f73da128432c00ce2fc2c8bf5b01a1339a8422890933956420001f1cf290590000280c80001493440881041b2a4a661d9603d21829157131350a4ca713e52253476af64844240029a606ff19031d3200283214b16a330fd1b247c0b97804209a60d5709112c000000d12cc00000100064709168221921053b084000cd404ae4200000a6134052268f6800580690340751a01fcdd8da122268520002be5d80501753861c603224fea454e11550a0001ea9a27e28949800534a251d0080007b4520c91c01418f029014ce16e9661483385600a01c470002a030ec759da0404ec04598c545e05c1e9b240800062895142638348a13f86383d2292ee0a400023114000000752fa010050cf498e6015817704a4d5202b34206543828148170281b420029c7b84229240d689496680000d06545a1adc20096685f46028571000032051218141941c117e28cd92800466a1440d0062bb862800056de8761f0000ac8c18325c819059a2d34279c1006446ead83ea87766c680028a2189383227b208c1c052901e0290280d1262524303c707ad4d4d00039e17007a3a0d2318798c394ca1c1180a73aa04c38000568a4678294ea0c808aac29060c6837f000b800036d484434ec86351461c3b3f60643c14584268af25948943761647180f
| 7, 11 => 0x2688b40498702e0acdf1b240837c0004d50a7f4280070b83dc002591802015b30c20e0f40b83d3b2c58a48290a001d212d747c7b4aa817464001bbc93000a282c8b61967149a8ac07a211d88001963b1602c8198e2c9f23a052494211b72f01d5e002922aac85d8140880ad5b8090d60c8bc99b01ebd81923729a08c0c8000003dc6e00e12c3dc0b80f1b4f512f8c01227e16003d26e7b4a80f010043968823464a480003d29a08cec9cf19aad57022817eaac0007c3be3c0000681f2554001550ea431422b71605254c2526aa181d7ad7064198282f60523c18085c0f80a43d14d0e40282514d1542443a86510008c6e0f776e0800038e1e67b4a6b2a1421c94988e52403d508a40140281e80000005c1e99b028ddc3d34a1a0000400cf50a685428083425400003d0c85d89a98746830c370cf6760b8c38ac1280000d1af00064cc02ae30e8f800032218000070003b2890e20bd7a0424b2b98640bcc67bd217a0514703d032b2c0028a1a24320c1175421e83a9122e237cb828b606b00148bf6060447c93150403c9d00010ca405209407a60c08a55172a1c26a8700026d6583236408c001501de810b709151c290078226aab00469191e0134000ea1c80681eb1900099c0b9341a0e6052122012108ecb2a2e061c610004a403d02930284315ff3400d4b6067a8447c1e92f80b0141b1bc01138a5d948a362b4c38f823318a01d578292c8164c923750ede57b30e01e3440c8c050e9081902e336290d79a8666a140b97950ac0c479d92703f4190e30b8141c20001663b4669a14f8218001506ac000000081480c815950476f346882926090859ad111c52462a870dc05c5a1b00da2ecbb07c616000c719b0c68dcd08e71483f40bacb0142501590c046d7d45800000a006b3bb3501b47b8c80709f99883b3a64e9250a46c6d64a69a163420000153534c89b581a052e78002920d83700001707a00098267142748ec8910126c973377000c10e09932cc1409a8a4000a68c387519e0014398701c000470bf286608f80176140e0a0287046029908081e0594000092007094d0bb166448be893176314c382950ac85808002da05dad8e416ea81041c107a04503075370348a825f2ca9c47b94f148000b980018000094a0c534b187e07d0f4104aa9250f80a4db886148139978ce1eeab8002c40d23c00500f000a1c1e88e29a7f09a8c511522835abb50e000650bb29a28cdc1783b25f40000066c7046e21d19ea80a682302e78811ab93b08b451000000c10348d617c4d46833a1ee290048632a05d4000870648b5458a35c4a209d8cf29a4d0a403d6d4ab8e082e5c639940af21a4370360321e002080183000e1c08b652e00140012216c001020913060b8a5acd1e028c91273534521438c52882886484244697c521a1000bb49a8bb8087083d0000da4a53d4135342381918003229049b1a0c65cc3582922e001dd2955e89d80049845e73c1480a22482116a3e1a49887a9cf15cdccb786e1b41e98a8f0516eec143ba31c0003283239e238760b30286dda08a4000a1c149c7360534001fa29073d43a0821c000c708e63205462a8a526b2000304000c34148862cc28a3d00000008cf8242016290524451b821800086148201528650462383e9f021ca581a8173e0000aaab6000000d9315500194001b2056a1cdbb760006380b8d00b2064000095ca08cc380017408c6db7311c0b8f08140007b44a8f7180001af8001acb682502e084a3cd413a1ee370000cb2f02fc518002ea4940016d290000781660fe13a24a3e02e4c4000dc000a1c522045802500b80038419032ac00128100d0070fe68411bb13761a4673aa064300a408e102f2634800534b04000bf16654c050000ce0100514d6c41a5780f826e7c12f80018a20ce08002720b85c00a5dc7c010129580001450df0d8508c1883000340680000fe290cc41404033c61b241ac290a1a87
| 7, 12 => 0x5202800135000000650c50eae84100d61226c8aa96539f1740aac01288c8e50ec47c0b80c8cf2ec00014a8852218c0008e0006c8a69e40525209a1870468f8be9b20322f44a000010000d7a9a012a798201e000064e59b250e1ac0031c2e4a611600009a0009a08657e0000481102a30147829778ab01e88e2f01c892ac8278180f6800166749e73c958c938d090c10c52c1907f03276471c340b073c469871001b5020e538a0f4001cb360704118d20c6e9c0212a28a640158f92dc0000006d3641463532836e044ee9a837a380000001b4239b98b60004303f2760dc3c1389cf1480287c8b30001f00000739ea2ca69a10003c0d402e07a8b5490320004e492a87276a14ec9530bf21cc732b5229b49a2b11b8a78fd2242f2534071901c8c15040001dc3e94386d1ee03cfe8d01c82fc318004288ed6e90919e5c09a00011c0280024e2dc1f06e06b2123411f0001480005c00a1e00003907c450001808191a08518b28536e3140d063516734581af35030c6201730e5f40a8b51c860cc38a4000e6c020501760000032607a690679a11e430c8e8005266015007119e0000008a224ae97aae02322fc87af43840c8ec8001b817c92c290e24f9970f03842d1600dc09a37d5403d03266d17175320b9142b45122c58d906530eaaca14a530800008a9324866d6033350ea6007ace50e190f694d32e598e190c16037c75aea382400ef866336368ba0dc692508688dc29a000521c41060acd08001661fc76859502029d509a5961e96a00025a01007029008001868001a2ac5773040dc3a40030d01e9ece29a80f8a040203d16a0280020429aa4c000f20d2c0c3a94b02e8b41c0291e06dc000090103dc349030cc5f46e0ca1488f89d07517608c022282983146805c47c7483d183780161910005562914595347208c841a82680011d3062cc48c320085901904a1c5008314268232a00c9e22805ce314600000b2000ec8d05308f8a9800064a4c7bbc65302440012c2002180028b44e2f5f187522401c11b1d02e000508e30cc0246f80f56a51cd910c6842104a94d09a0000d288034520931c553e66d0431a0b8044e0a874760002214b50ace0508bd3b26dc1580400000061af905200000282000b04508171da62d2a80e0529ec6700f5161e8bf0001a0a20723c65f2f6c673065084dc981cf00032441a7a1ee3706000088ac843d04a48433cc38ce000e65a52ff10061c0d08d3de1fc118b81f452d020001b8540cd86d410028ac130364480600ac45aa396000e2aa000cda230b818c3606005252c2f9f047297c000bf530111e50631e0b70b228f7741b94102b49aa1c003d616aa54d907e19c3704b00040820c6800e02a5343aba8580a8964175422c043ac7405c6394907536e1700004a0521ac511095bac400002965c000488f00fe6c06807f300001411550000000029001c0a419287138000dbb0b05205c118170288f86f8ea02e064cdaf82840f46003d28061c5c3aa2920291a8003200a4001dc0f428484a2336e000b2a8804638ca1b013420200000a5961b03ac2300897cd895736e685020643200c89a998186f2480185000d14e9059000cb5732cb5e02e04d02b00074c0425f1b9058001711e0000eca9d03e0f5bd83d36c3902c817028194be80a0121e8c19402ea6f545a8730e140723d1212594078841b8001450071c0000190504086c8598ce0006dc149b21e00ad7a88839e421428231a0570c391d1b4238d40631be001283fa56a0206e1667a65c4323480101f86802e364109b23946607900884d2fa000521494f661cfd16634237c598ac1e69bc3a9492dc1a03ab300122002c8f7186dec3d1ee268014040001b8000aa80f50e210a18320000380785c358538ff2ee51a5405db9b02ec808a800046ba53b364382a1c2c8cd1984246fabf00051c7e8002e6dec1407636e218e59c11ac5413d2980082854d02307a0004b075
| 7, 13 => 0x78edec1702f51033ce7032000ad440060000001588b3502b902210b572e641c0c504a520000002124ec798910005880006e2124b4a422c0622cc002981e44e4002a022a8a05241f00003c4707a0ea001721f20000c94d07507a0106282016c4dd3d8b40284417504242ebc52a8a0350a70051760401c8172880287757123a02e141441ed148be084be41e06a0000110e41d41c1af668480050cf0f8e8c00000000000a6a6f14837067ab601e0511b84250e6413d2b42ca4801191b0143dd020140944989aaea65ceb46835632005c118000be9090220c02e2381e80019c66c3f8320000540792139e330690c51e068514800526a8810237580190c186f07a1f1548ed2f0268319340404d1438200b8f64cf80a02a070000bb0005402100a2aa0003b19b10c29c148c350a010b31b20086dd49a04000f75fe8204b23dce100f02a0a400000364974190000642c00014d0002106c3771a4db48012a168b508007f3d21594386e008000001730ea00144042410b00520006b86383aa630c8b006d0df5303e42c8b630a0000006538a4845e80039ea2d1687a0400a4ba0f812818d14aea4841e9454522ec0c8d0c993b2000660203888446701c5220c8360d02f02384080f056001508f083414000153500001378201fa00136000056508f68151e00440b8002681e8b69395248dc2f14d36e201ad9478c23202c81741073d808a1000109439e711c025b200002260c000222dc1d414948268710bb0d4001191438b93421d4000662442e825069064a443a97d095254da1c462c0c94d14d3648a0101a80000001900001ca216c00f81e000c38003201d59280000033c14a3e376a049a2f20fc4d4c38171d2a28000a45f29741ea9e122000020741f208dcc2cb00038c7ba8717e5cc9a08430e8a40bb6f56c001458d15020ac4b0000700a4dc38b534d4c193b7716038148dc0503f4b88d00525f44080024ad3c4a1430b2d7414bba29a0209f27b0c85f54407732666d9810919e988190005c862d528cf5b00a4078231c00389d13e4081a4bb0a410c714c70115341c95707f332068e10bf4ec1a21ba3a1e00f4000ff0b8000902935f6684050004126849e0003f81080d0f70006843d05000050c039f00003e5678091e00a4cbb4a0102914880a562a21aa06359a2cd99a8136e2cc9e08e5141f83707c90462c368c530e03c4d000000dcd1196e084300d40bb45aa69438002442e46e0cf5340009b9340006c93680012eb9d3b078128000470428d852543807000190d439800003ce217826e3c8d0a7f0c8069c51af0101ccb342b36407c600291a228c418640703ddc3ada2e205c368ec00051c0514d084065119081c4315119a11c6138968df1e0748050f028e08c330003208a15e0490521b419075000a44f8287000a2d02287320269940691e030c0429107a1b4330e51f219817050000770c808e6aa3440000050a3811d0152ecbbc003cc2eab9807a876e6ad88001103438daa0c52ca9081494d360eb8a4ae03650d8002d828432c0000a3362442204a1ac691cd2ac4787143c9352061e4821281de6dc9004d04694894896052938c72914600441498730e2fc80019212000cb9551ee61cfc8425300017b0171b8a1d1197339e0015b00005204605b3d114a1c8480056c5ccd09932e652d441d93f8344599874a02e0a49af29602543987108a940000a19a60d440801663714d0001e405c48a3a3260011b9df1dc1294d12c1da024000914081e40007901c3354393e55c1709e0bb39e02145000392000a69cf2ec0001002318a51c9a0000ea524c38231e033dfb85f1da5214684a5b61b05e07438866ca400014818015a8a0000680007a51417c66823064a617c322607138002ee17e638078ed0cc0c8418006444dc682a10cc195a781a1b80006288347c820638650470e0560c5548291d40650006bcbb0df50cea02c93a0b88105db947120649aa04
| 7, 14 => 0xd203948838320499b40b5046a1d799a876c5b846adc1225e0190003200c86686d0dc0f54389538ac34fd10d02254c5e01902e0541934a0c8e94a68f065e0015e82b2682b0598084288a076091364000d03e7562200603e02508514d1cf5800a47bae429a2011f059342715dcc755421a0101fd2781402680000e784598004e2c119da7d0007e8560c00147c0191798b25b4b48b31783c14580a1b80004701a1da65c003622000201923e0bf17cbb0001f6cd4fdaab8500000d06b0b261c869500caa2cb983214200062b0e3ce3c1458592960285d271342038aa891092ab8001730000c8051fa0eac904b044126dc9b80801e403ccd9b271ea94001450467640000a07a5e40ab227300c9d29d21e4540f808670c0002c86550e474fe800000345dd0002683dccb8781c81d4000910ca2fc0006350639116804010b64499ed00073e440a43642380b9502a64a00007e0642349087f2303154394f1a45981928855ccb05b17d464000050693fa8900a80e78e4b50c08626e00004a28126a04780f716c684790694d83dc5d03d5fe0a4000098200c8473162cc0a4000dc12a8218886e67a5f5489500c833d868235227480529a542664a41b78680c88a912014020670005980f400287000128001c138a0d5048943429bc08c4900a2b10528531c05c514671681fc3a81936061c0002e59017c048a402e290bb2e9012000ec94b5d4108d415711c5d157000558520848a70001e9b2128272a60c99c20461703d17400066cc3c08260234d21dd2786846489717e02d4d0ba000000b80de890a28a10000000c49f1d94980105a1c7262e9d020f71e03dc5e83215e0001185976e000000042a00a4002f416e3585081502f078000002105547c80e0003c0002248ae03db780029008ce28b626ea142caca1ee7c0c700f1843c01d87e0380c9298000003f5270233c246cc18cf434424053360461ac6d80e68e7159000f30a714089874ec08d428bb0000b81945d194764b9000160a10680dc6503dc601350140c8321901b40c86e023198a10d40327163319d0b35006854c1121da7554298717e000a38002a00c8782370dcdcc691761ee520d08b51c8000c10ec4aa180363df38ea1c0b8bf2d4ac4c194814c001b1ac005c1f00a0f202e2394d17d0148f89d3e81e8b054f000580014d08501863001e8910326a0ba99229a9bcec8114525e0d43f7000140520040f608cc9879010d647c875450068250150ce7e8078bd0a06ec8904218e000dc0096f24d5751761e0f08002e41a01e9212879083cd42a5551625ccd8c4350370d40000140a4a697229a338e798405ca1c900f71980bcc1a80290164038001920c83009117064ca38591a2201908c52985f4051c978e0f5ed9741983349a9421f41fc0b883738340a40000003dc6d8290000000c8d2746540ba0e3000134f80291e04b59a13445c5843308d0b260d9897e50e6801903d0dc000da2040005cc8f8232927c02f0c01348c89a0c336e6dc3d2ac3c81b4e50d62451048c0003460ed50978258250ab8a40fc48d291871f24d1e08006623a00d04231c4d5458093421e4bfab9350000bc1502f03f8be94207ae906f83d12a01011a0e010a2000029606891a09a42920000b80014c6c01911b7d202902008484af4000001a08b8d931c0528a4758bf59251c3b9305a2164b28323844d0000080528903d04a1480f4dba8b1280014288e3b2d880b8002aa164c99261c82fcd882e29a174e2a8705233c2803d2783417cba50100c8148592621e8720c83bac58191660000000500f166000508df000ad4661b75de0004017d832a2c6711f0ea694941550008b5ba07f5e4684ec2c050e60cdb9b209461c15a3a2a02c07822d45e3340d18333800014000484001441d51e01f00ca24376a2cbf0f30b82cd1795c29a0a5408001b805cd0a851082e0330c51c6be0c288e064ca1631555a8000c39554f43c03a820
| 7, 15 => 0xbc6f42e19000033d1445a26a1c5c781a000d89cb8b80346852a9ed148b54c982b45a1ac000092623c9663883640f4000b8032170431393b2001060231e03b4c60942dc0000d40c87c1a17300045e1e8a10e08ac6dc9292a084ef0bb0000d6a157880025a1950405e18a108002cb448000931902609f08484945a4d51bb042fa4f9179a81343bc918dc1ca2345dc58268a34c100001cccc0008636e0c817b2e87aba88e8001485d84b015046c600b871000a90980176ba1e950190522cec330000fe001122550f852000075000a8015a87568054a38643841082800031c684d40ce1b888cc827a0569d83d1007322905eaa04f6a805f9a804e788a6bfd02e2396097601e4e97c2ab09ad20471fa0b89f89120a0003580007f2f122d79a520840647b9500947b4582875160293dbd422a000001855a4290040175b03453f800284fb4d78bf3f41655aa87268b040401104660d4c2ea00a3dc0033f046448d08e32603cc000000000285da2e516a00002330841401e976122028701700009e9450325f23dc118745741f0348591a23716f2ae2cc344000ac2ae080a680a4aa33c1ea4f5ec0013d2b61768c87d91539e000148f069e024000000f4598fe3055dc3f5838a1186a28088b8170a4d602e063e2012a992052194f88e4092010c384e000b00d09844082fc9c808274690580003b25c8953033424f11f0753b21400b94860e6c8470f722e77d4d0cf11ca28ec8ce4241718624c02e5d0db01f052a84369571449543848c02e2351f09450a7c0319b200003cdb9282e65083d3a926a73c520911c802031b332ec4a00cac07301e84210051402462832000000629bb1a04547200a02a3147b8e4064290fd1a80002357a83250e42cf6aff0643ddd01835160013d81700061ca38cb342789b70080000a4782cb18008c78032084810e9000070b70a9bb1452a88a40607c4ad80006d01e0000014f05c2914394d0148cc7b9c12767a471a9a19ef582d8dc2d2108a187328e2191600030e5f43d1fd74e0f4c399339ea9050a8739e1a42b01118aa21230082ec2903a8bf12897c000750eacec149490b2000d42080f8328793b800055400083364370921cf014370e08041fe290901d23be1780018771e165da9870140b8f8918000055500000004d000287342684b28d650c20034ac01988bd438c3010a28681501765154d3d73640000c9876660201e8910342887d02308816472b270e83e0358860005d83d1a82f018c3d0960b879c2f9151c7248bc00500005c3a814000000340942ae1cc4708355c5552604d12c3723e2291ee2180708e5346900c82e2440200010c2962fc790bd0000005d0005de4ecb48001223b51b8dc07a0201da9256c000c38426ac5cc9d023106c100014775e708a99c53420286f8000f2765178cf336afc4700f28628c21100180594000cf5da19543be02fa164cd80006473c430000004e54422c00058436800526724a28e472a0000d04202e00140a7617618c7198e1a2000d182f18603d438bf1da134db8f761cb3c053d460e4d06b19909a801753021763f543b4102ed4c00000032300f80172aa0000493c30820c1924e4d848c7b96505264d25b15000a1d4c0720bc330680d024a0a408ac01e00001496e028fdc6a808014f4cec9f0000975b203211c06867a28014401bb8d2320000431af000a2c000b505c3580003214c000f6985000000191341e004476800000a1c682980849cc7192c3426c8118005f0001c395000e2e80003251400036075210a74430a750e0e1438000d6a1ddd00003e785a296a040890fe0ba05c52c000df1c8455df8231ee5b9ec8e35b6a480505e53453414ac03880ac7512d36e520b9a2d0c87c0be9c726071067176170514718f90ca2cc000c34fcbd4ab9492aa30cb8817676164470bb1f2a1d601150f509402000014be1600002e018c000325006840d16e29b055378233b2a98488cf
| 7, 16 => 0x4f80ac5e0dc10c7e42f97345a3c143823122000d431f2f03c0c394902e108002f32ec0286e17643a3143214700052036b2500030c792cd646394001af8565b56608e1f2a1cd91997640106797418a7c0028846a6a2d590a4014a146f82944605c190ca5ec024000c950e064148b9084000171dc3f82ea4d882166000000d00520381ab274583c00019617e764319871362183d17d30e001cdb64144109468000b20f461aea000284250a4000ac8670b36b4e28b7204716000e7aa12e051cb90c50bc204758298183fc190cf00067daeacb248024928f70eaeb17a9b004052143b0005219034b2c02ef2c14a88014b00ec24239e17180ad8000909498005ec33ce694891ef0c3aa0418a068040f7064c9c90023010e28000f001408cf2126000a1ca683d5803c0efa3e30ea5c580095801c88b94b1e8000d09cf0f43f978884342ad0320273eec009ac010000000030140808c0000a09a000c81d92e63d00c98e5003b411c832002449ca6c2863c0000d10420000a0b51fa5b8a980b33e0011f14211c25149829000028d7a8b02a310400420001c8cd8d06c6344072e233e8ca1d47e7141fc34be6526cdc3fab219c000ec8000001a01187c000000d085a53a6013b1c18860001482050ec394092211c4005d1b7750000f8908144a78000420344011697b10c000f13f53643e4433e53c82e0041b75102047c80001e001801c540c3414580a50e764000cd00897d7244c176399438e40e837d451a13260a0088b844e340c1800106b18cdc42660c54e78d005c2c13b1431d45983680029a0e0050320011b81e80a5100f5488b4056aa41113a3006e03e81578e52ca6a1118a1706902f38a5940a86519e0002839819e000400075f261c1195b452a68170aa166a2c6f9c10e40003caf81567643683b2962a89e07a2520012800026806452327652064172c069e2192ac4607a1283f83d09a5f4678a4514a803f99b0002b150134530ab8ab042000000710090004a43d00f62e000149d200000000063014a1d6580050e0a5658637b0a14041bd7390e1450e301e1711f021084748598192f0200c38d0478000048ba1e4328e100e24c6dc000f056e0ac0528b1ee61c1ea7a0001d4e80f36da000ec9d95481e817832000c5cc3a3a408b2e54953620d1c001d20f401c4d242504084780640288f93780003e164003058e6250001b719e250ac05f61c190a68005883c0271740002397b022000448673711280003d000014774a5b1f10c000000bf0000003e2da0004ce1605c336520f68005262dc5c2041540000ba53326001a38005961b41592a17a97c170f70005e0002870648a4118b80001080708e064001293980641361682901d1d8022bc18a044000a45301eca88f00003447b8001425340008d30451ca68b45147c41494936e540b92521b40006d0503b4ccd5006b00002102281140029ca8f7530001781232543dd1694d29a1ea1f01905ca1c0a80017e8d43d14d000020192a40ea0381180000005ce9091032948280002783803f80a0eacb8ba8d03be31441a7a042554003a75240c840a811be1091d0321800007c92630e53400065122084bb068000a485223a1e421ccd80407a6c83c8df01ec301482e50403c781875968449ac2d50aa2c079a156c714520420c80f4000bb034000192a2000290211b7336b88928000123c0b8a254f6244049757d8001a9b190442d086000526000000d61e0000e29080ca0000016f2680ec6003202e0c8000a4000410b30002002117a00549cd90a385c50a19000155000068070291282b0040321e82fc0392a6d43dc2b1931b864000011000a8007a29944000191554f80691d3711b80f4390d1000a682b2091da00000000056a206fac80008b40a23a016178318f8064000521b1100025808c0000000118755227114397655c0006600936e000419fa6a289ce2ac81be0000408e0f889149a9c5162191b9d9
| 7, 17 => 0x5dc5202100073c3dc0000055cebc04864408fcc6e2930120ac9aba0326b20c5a045c00000c850022820000171b85340408e3e0540dc06829aab8a8059872c150224f0527049b8df4846a00000a34273cdb90000061d03296208140119b20646dded9c12ed0e42c3210ce17148acb0b267c0c800252000d80b306442d020cf31c7c88aba55d40000002906453400029652028c38004741400030f07ac4e5200026a218e781126e4001192a0005f54634e27a764841be000020e093a0466ad520ce350000ec80031c32d6abfc1a8568d08f02664006827e1c81c8aa94800051cdb0642fc0259ba7b81ccb8a68f9166fbc193e102e2d851af818a8640018b052eacb98000d61417720410c000b99ce0001a400000172fb007b56654001121651a2a48001396c89740d22d0005c54d14d046000929ed2e6211f59301560281910965e6bc9d05019e108431873943700395526a3c11b0f71ee2181e85c19c3309a800102538c38871b866c6801e39e3c80d0a40643c0e280f0d6108949836423c8a682b642251600000bc1a8898175ec1a40008e1f8000c384a0f408d211b712a001489472ac1d47bc340003597c9c5014a1c9d03e0460000288e3a4054052f2000684251cf7644e8b625f4aaa285f8b318aa20640171c8001098911b8000000690000a54402881c7081123e196ba8780291e40207926f0320c84316629e0552e0232e40b859ae70da55c7b80000050d6697f1da3c0341096620f41922f1a0e59bb8175340218780a0004d0dba8136f1fc6792d0000000b97664860ccd8bc29a020ec80000052c9d0001b8690e08bd11c1e80c82e01070c5d0641581657827b254570d407201003c280b6000adc6d88e2345553b0ca50e0c96c8046c40a5141a80002896034561861d3f1cf0f48dc0030a01ebe0591a430a3c0e28757405bcdd8d01ee2914313417a2107c86415474833a4a2ea1d91b8002e403c681a15ca380800054746c8509348008bcaa87f0fe7c0fe8dc14805c002a00004d4928f9272a2c9a0655141904b00002254ce13092e2598210593641f0000bb000108e099f61a011bfa3e000b0000000000828dbbd5260b1942a9a1762ec0528719e1b83583233600034287168e98158d50cc5246b15025036d1f0da2862c0701c50d2a28000005eac803313a2744e42ca2817666c003170004a4dd80a596520780640320000014d3da0207b80807c3c0039cb30e5b00026f5701e8be82b0da0241199209400150b3f26aa1d8200019c069640173260003649616c00142af801258419008200608002ae484400158001a0219fd8007fa2906aace0321e8078dc2e47f58387501e5480890950e171c0aa10121e8780d01660007b8ba4664c40b8150142c8d1a3e06418c8102e1142846f8381ee300078000eaa803d9871b802094a980007f42fa424747140213400072c910001e41d64d17d336400fe8ba084000118f20101b54d1c53f8a1d4d07219ea1464a7a2685e21c8a166c0000405c0108680f8a417629c3188d044000760731422c0678191a07e4473ca0007645814753e5d10219f38e5141902b0285f51f0002361e46104d0ea340e5a2d010165168635446bd1402e2b26dc4b2c29067b44028554008c10a7b00e520119901760c8d087a522420000f702e0018f9dd000c04000f75b84c1169ed788614e93030560440015746e430ec8191a8a20b2b9b22a1343a8f739e24c1199b0468144700029a812070192e605c488f47cc0014c1b70520514413d0d208c801370ead2c248f340201014865000291f102b85aa684728b0caab54230411c044e3b4b0525141e8cf00033800008000a44020000ca2c04b89134233c4718e1a00003a80030ed90000d009c08c1e8001fa1fc210000eab382e0de596d783a8000c64b56d8f35223b0002a4044ca910084194b01142fd512a140886c6087145d0a20f45f52fa9d5842cc2c95c0229e800000
| 7, 18 => 0x2682b0000a454ca812103d02aaf4210320fec4c0bc9d000064148006089b48008000089c5da8a50017153982534108100190002024d8001de1b171ac0198371120f4290000d213e1be05c118001487041ea9007a010d415d29e3e4e11492365348587a1701b43fab12962386787c10c0a4001240848b8050230646605200051ecd4792871260f58600019e238dba887c43a41186592e285a987f464b18343f70fe09c0b8003703dc000751ee3351a81f2120a512000836000780001d216000096200b005f9b736e03800a8a03246dd50d4490000059933c261d4e8e40643c03944d190b009e10c4aa37c430113465b800229530a1c00008000000ec8870420f4190ee07a109120200c861c3d2f00343706a023474339d9a7b06460c5d8816c4b6c758910320204d064014494560863f446c6e0234be9086817d41401c919282909ec9a8f703455c001a16a686d610001481d4070a4064c913189626851c15b215c44d8b71b8000bc5440b63e01e442009812400001c226aa000017d1c62e989b0406408dca84d212454a418c00000004800046064340001e01d4b92d1000525502623644e8560c98a6000cc9c52680011683d53ee84471532e80acc90fd51694899ac63960ac660001b46c80400e7708c8021ed1c024496148596065299340e4684c10eb19e2a058019200331468962ec3c80429a2e60b9688001e0200ee1a301e05e0f0b319e07032064166ded1b9823605b00007002a2b0c39df50814011c5e0002504890c064ab8000b0176000bc0df3b27e1790eb106a200002350a5910d0110000013d009008194840d0148b740027b60a000c58bf350a844217d0002ce3e448678000a425511c0c82805e094614680bb0006841e966052d906e3012a0c04520d026a5d8000691a21e4d78b307a1645108d298ad8cdb0e6ea2fc0d2d450e2cc5d9641a81a00b80047c38c681c21765a80023a6663d84b29307a3dc8617356ca144b3635100002514d0520209d0002e600014aa5148a280c80051620c0b8b326e164b22b1052345b78b636e0640bbca6063c011972022a60fe8292120015a9fa622064001126243717b2a045e21991c587fe57c9b9cf76c3d15b3875f067c8d13074aa1d1f07462603d2f817516b88668230466c4ec8000fcb183a8042e67e000204002000a6b670008e800000000c040007f5c06dc660630b8370001b80011d83307c04617114b472744b0e28cf5203dc00078350281b200a0d86717c000742300000b8608811f2832290370002740460003a276148d111f0bf07a4dc000000ea6a01ea131b849cbb07d0640006b2852fa000618f766e0281c2802e673d4d2a759a3581905c1488903194b39f1ac052980d26bc0a000252a28a682905cd20910f73262580019b8b005c930634848101a8c35505bd1900925ac10079507c0190f6abf2444d0e78006440017a038000314028d63b32c47000e0703687b800094001e30323f0140ec8df1860000030903205c0b8001b84885222855655ce90001f4258050a1046a60618cf10861c15a8778661cf382304605ccd89136ebc07da2f45e108a59fc652e700504253008c2fa8a50e908000da6de000a116530ea14be8ac1764945c02100803d4c07829a810e11bb18033c2686e2dc30c470c55164015e00001238d670ae23eb080002e010288000db570370a4b041800a5600f7000314040002ea1401e9c101c164ec8050143c0a3080046000051a529a1b543a870ea0001e9e70709bd7a8f7550000900001f2684328002c2afc000001a03912e0f70ee5d4f5aad4ba690d90fd3b20b8a80a402e2500a06900000050091148b704a0b6516000420a10142c011aa60cabc04707a22461ccfa7e4f4128000718631802109a16cb817218700012847059276ed88a850022ac86e2850463805834501417e198001a2140678171ee4f8658801e42383d85c2740000b8c529a14019204
| 7, 19 => 0x3649647600b12c025602738086a0670943a40f46811f50e6406e0323f418d5b1120c80f49b94d6ee064170000006a06606d321241438cf1e01a4a923202ee90102b62160654583d1ee876138c64f6200000090fa05c801354ba7c0be99b8885c40b9f00000e01580019e068780e478021815943574ad8002f80001b4331a13c84e94380b07b090a10dc3b2370f684205234067b331ee064780d014c01c1931c58c021438a426826c0017d3a26a14580e1d617068107046b109a178770129119b20002709aa760f494ce296669e1c1401d22ae1d434c352441704b01738a8f9458003e0b385828b01e3c03d1205a8000fd19f11c3b88a83d3460f55804d4aa33c08a23000180001370fe0a41388e3e00001900a040020d21553fa0c87f3190d2338048f9000610020292b461c000752900f405011000b7c0c8291488100791b448811590002e2c906f9fc000190ec1cf2686f18b01a3247c0a68bd01400028344542054a78290000003483d010540149cf00e661642ee032001712421ee000bf0b20b8e1dc507550e61c2c80a000191a41d902a8f8470e440801ce08ce5808b4db9e40010881e8152903dc36900094b50988235220ad3d1c116630ca694d000e50601d201e6dc34b5900003ca68171600002f9370004203d11a45a73c46832452190e08001aca4c752552684648006c07aa300043b364535d38000281e86718e8eccc44a1000003c0ad3064ec0009a1083261281909b61eccd688f7084000b99d93b24001488e0ea5080ba87052b012e000064a1c3aaf5622b80058d62ca5480a8dc29a1d49a0a62064d5d12ee000a2c000b052a1a07802935e0a4560231b8440051150646608d87f59a3703d1080002fc3784a0f444cbc0325185fc1184425a0c8089a83061b97a91a76c340db817170000c71e91b83dc471000b2b4c118f01f21c85608000800040a8f8380387b92816c0012a88600066c053b13dc8b459a041584314536b2904484a02302229143b6c1c63a80008e20049415a875327044a0002841e800000602020390dc63e288a28a44081e85800f6da7640b9b77d26e93d9300144a033112510290b78f01e005c680f346a18c330291eeb446e00000018cd412d2e71cca105938a0c81445b1b8291c107c1c648014a91000a3c982a911a039a381e17018c67af227443c468f05a2b007b8701d803c171302680f4002840520000015860e000000655583e82e45b744000000bd26a0007b8670c61d46f9831680e1951cd03c3b4680320523c1368231761c85703d0b252dee2870e403d65063350a28000003fa5ccf82b16f21e8a697f1e44e89c8001600000290018a6dd82228308b2cd900a046891738bf45a2103a817686a0411b987986c8c3ae11f42691429a8f85600004256805cf81a11061e8368b35c86c8042c89386cc08aa10c64546e03807a0c8631830be0540c8a454afa89a01a000001148d036ea18580003c8a1cb3019052195488325c81f41786a292c81a8075382b78004a136043ca839818008c049761c83705000951652c7d0592f04b4e203d8903443f85f000c502e2850ca000ec88d26a5c81c0f72e6aad9235101c8746a1a40000a4000044083fcbb06302e1805d9875dc369742873263d00012534205c1e99b0c6aad1ba8526e021169a80f44a42517d30602811800146164a7b1018a50902029296b00860000e8001a793024a2ccba13455c60c3587a4503f56004a14869034094176314000c0000000058001da69000059084078b993c8785200000a5569c4192824a4110523630121e8c71553b2e29c603d90273c7b9c57887f4db8b05a8b0145934364000ad8b3250988dba8b1ee60d852ac1eec40a835d29a3e4a413e5d40a41ea5403414019000690bc83a8111483c18880a2605354381709cb00388326c43c00007201e000489d9010e80000002aa19cd08c32685346800001e1a13d80009473c76b07
| 7, 20 => 0xc8a14719e454e128ab80f0522cd640c551a571441a12b40f4148003040c8800174a414000059084b00a19870003b0d40832921d4ec9d936eb8828019170000679341e0a80040f0408554818a150e61cc947b7112b1e4ba02b85c4e128e3502d94d0a48e005e073410100200732e39c1c4a414d17c1701104e
| 8, 0 => 0x39e2da6f03276c0380b8291666865caa802eba40000f1da000be80077a38dcc8e30000017c0005ce17c002ca0c60f414b3d05223997204032000471a118ab9e620110f4000002950008117ac62000000471936180b9609c152603d7380a2aa1080883d02e065b1a880000a40b8005c837000155584a68003040c80251b85f5e20680c990094a593d28b0000543d0005cea680b86b166a21fb8b007a0b8170f0512b48d085f7712e000320342238eca87580a2c2f800000d54e080051605560293962a69441a8450a60d0999122a70c388e02eb00c3a040150256014d07a73c05147759088d0b09558002620005aa238268f76a2ae0003d37421913d8290002440029a0460b97288300000014a04408c040b83d5ce0b8eccdc6c602476b160be0017c16d540b00e2a8e52202980aca0006640405c64e1e960a870000a47b81729a0f4432855141e8002c053a1d41944a02ae986805c17e05c001d9526065602a30528100d2a3342d754517d046a48118c500005c0508e01e2c07b81702e08c0002996e6854587a510000050293832c8000170e4be26a30e5e03b4000001a0000d08dc964ae8052040006842ca9117e3dd4e0006ea00011943046ab0782ea00003c4728865c051b7a8710ca14051a1534a294382e0f403d7c341000d56613295340c800341012a1d640296fc05d498f032005c0005f0460200b80a69c238148231f4d547688e11c108c3aa0046b8937800682341601cf38a5f4e0817000080100f700008032086728238beb0164e71d602c128ea2c6e1b24f8a4c02020790be03232e65c0ad8634e0beac4c394702e3c004a882ded04b98f050a0383a83d0000a6604c5694000048d01e0b01d2042516001d7943972812713412e6a2d601e4580d88002856383dd518d00f5260e2987052e99720ed4080540d2875820657c064052238c3819268705a52ab6c48dd608505112f9b1a8b6321e000286000001458190006394980a032a1c0006b30ed2949a8002e0c94900f07ae94a40a47fac353f48f26e534001d972a2d000355382044002cb0a03dc0000028f0880b808000b30000f7064fbd939900f88113e2805a464c0000007a7044701a332a784300038e0017ab19866536110f9000afc782912fb1747bb217c4f95f40f784e38c000290f40b979be13b205cc39c5608000002c000038c002c82aa000210320522394c04296661c0a9250140c8d0b5535061ca680004003c078005393149d1a10a01703d0b302e73ca38d039e2918b2cb26e0a5458005811c0000d0408290e7b5502e02572ac4268ae46e2932a0cec00042996a4d4683d45a8dd43cb211c000fd015582000e28dc1e038d4c4142facb94e8f960808c0d00026e0004729a2ec61c7b8a4014a213e298000a4e4780056e0a4780000467046e03d000200280005880c80028b012b088e9c5022810682cb34261d020327dc8a49a83239e0f43d00a1ee1400ace626818c0000f5be0019d81a0012c9b22ae9648f8c98919680006814d9000a48003d6c8be031a870be0006e0196c405543b30000d3807c76000000159cf010eb0171ed07a290cfa93514f1c68287538b9157059408a2d0214d02e536312e518b2e13e14726e00160a9a5c46dd458ed8e0000628bf05220ca83370e4340e2800052c1c1493a526cb83d0291b9300be8c51e0d8c0018750448c2f08e0003dd0200011c8b40014d5c803cd0af850aa1c0b8f71ee0015628811c7163680e5d52e0000002ec001291870a0000171a1022fa4002c00141925fbea0000002e1c700e31545a8830e0a4000f01e05f4472850e4cbce29875d40009b8190b20017c28856abc080187342c34472f85800a40034e98060d6000911c3700000a0b268545271000cc24c0290b931c088000f414076a52000a2c1e800558a1d6081a052f20a83271e005ca68172fa73c07017516bc00aa8701e2380002953c218d080850c239f128a
| 8, 1 => 0x736c114297d02ed899488e1c66dce7a9839e34173cb80005f5608202da1400baf8000a607b80926ee50580bf50c3dd5f8721f2045711a1694a19f70005940014580f8f83b4471340006a0aa85f17e0002100002e4007c88a56cb0019291000a2c2f832084a69168173263c1440c5064b90e284a2000a54385f32661c860f00562ecd088e11c38e590191ee1911228926e714be81766e190171224fc51d5f800524000bebb61e005c2e1a81ee71c1902001e000a82f51e0d6476ac101453543817000ae17c2f800073c2827a290a1d9714d522a2c471a858034004819000e20d40325f2000d0b4e34238d4234e2e61650217d6120f40883202e5361b3ef52205ce28195ce53c2800007a000d40000000c8001cf1f217d4d0d0580535020297b868560017570000be8a40d6ff4000000c85540ba8800001d3e00a168000319990520f5492c0580add49a911e05340003211c50e1c05c5260a40033d2fa70414800872ab190af176c345601c758061c07a040be0015128b000a240b800408a4543a935208a078000514a1c7182900805c7b8171486380008e0008f8e380050ead80002b4f400058298694b024783201ea1c628dc990a085b304540a486e2a905264d9da850010cc472931c6a1c1193a0b200007aa2748a29970741be000192f85ecc9c3234e8fcd54e2ae756f1398a9a130e021690861e0a4c7814d5f0000d900030e3701703d408054ecaf899cbe02caf9065290281875c8000323015ec3b59d9c55a4a2d37800022b89aab01342534680dc012000210f707a2397b0c5000c9543bc707abe1752ea6fc1e8be81a000a300028b6464d54488e84aa02112ae4fc0c8c99c57d2d09562930001f51499300005c7b80896af8a112041eea080728055c00149cd450e201a88005c4716593d32fa81017008000011f10000945542f9fd89f1b47ccc51ee0c8510326fce91ea3d302289c11ac030e05c0000e1480009b8f002e024b68d0052810a808e36050c6fac000070414800000038521b728a684d08507c48a45dac07dc0f47b8006c6684ec80062e0216c29355c3b411817166001168f00f43c078147032ab46e3e502e28d14aaf3b20c80ca871609f0000502e6f20628b00f40541482944e03d5b0f00001080bacb6c40ae071472ec535cc817100bd65aac85808117529c00864d992936883dc283e95342914aac00d6a20101a85c43440029c064b041e976160239972a31e0001feb130e45d8bb04203203c280b638217c070e300e0017b4980c67159c1341b8ad8002855105e14d4cb7dc684052ca66e71ca3aee0beaa65a02e5f002143ae22689bc2108e000171db0006e109d438170e451d79ad230ed540480005cd55024bf0003e5430f901ca20bb1cf89ebe01e82300003d451c10d6b957e9a10521e149c621eeb2945a932aa3c1603b6000a2c7829c0002380028263e1e8e0a933420c8c99a802e6861cb04640c9d45aee55c0a560cd40347147b8f71760a46e042504a2d9c0000a0e200a335022bbca6a915bcbe0628084f80c91401a05200008a9a1e0e84e9344408c047b95539e2d9721c714829047063000b9c0b8230a00c8ec88e3420f43203d4f6a1d49ccf516a217714d1da0a54584200003d488e3148b911f29c5260296021300002847199788add40b2571438e5c0e302ea2c0d0111745540002350a2c07b9d9000000e2a879a6bd8628d0000b00192290004dd4f2f84fc5d87b87c50002807880000810e2a980f40809ba9150aa48ec80a50e67d93993148e943228602efb94402905c239600a45e0d554388e872b440493552031404ae42180b97b85010c2c21b287332704628505629f8c834e516000598e30d671c0ba2d1a0e90e08d139e8dde40294f87061806430e3c06f8001a005cc3cbc0dcd387808618a0a46842228f1d87b8d0408054d09d92ecced4502939f0945229300071c6807a008000148115880017c293
| 8, 2 => 0x52000a687a000a24ec8091a0b7c28000342f894080f36038c04ae738abe4c3b556200014880018a0a4be80a000045549471b80541e8593f4a687b9d9596ef4001a80000a53e2c000003c0c88007a05ce28004a8a70bc06b1e0238689c50645d9501c70013196f81714864c3d02e44e000eca9a8441d1500a456c141443ea682a4c59800977088d400a8d82d42c99b342010280f746ed88784b211c1663b2c0000cf400341964000004b274a22980a936aa20193842580a209b83d5223c008ab514804459ac01da810470dc148314e2a0408531011a8b7de238b6bb85800015780a0840ca1ca871e0238b9b314f46853d08e0000a462b1614400051000502c8cc38a400e535dd07a1eeb000b8f7790535d79500002912a29a4f8a456000f53aa4c7829a552140053410f408c0028b34217d563551e061d4599302a3c0000005dc1714e2c06de314522ee550a20d94bf0000acc98f711c7154c2a37c273c471a11e0165688f00001d5b20ed000cb80028b2ec170c1ca61daa217c4b2608bc0054626c68b4800005802ec003631483dc2c80a01264d5b3e95e0b200793702ee981eab91e0908c8032516238000295800457ca767ca0a4e7b5b3420296c00f5ce001724b25809f00b94d000a2c4718700066400023084abca382e1a205d498000320017c2930001640aa9338205d21023332b9059af910cbb8d09b7012219571a160806a5d8f40147f40500e7d27042101739e03da508e052d8da0b5b5160f45988e6c623811850000b20781934f8a4c0bb271228f84700000005c2ca8b000a1c002cb53037d429b707a239444ac052704b7af876c61c3d1c5046000000093b2684000005e2d8c9d2f80b29e8d080a76c039601355803b4cc8005dc9f14383d96473d0200f6ac67c0b83278e0b9b19b7516b2c001a16ab2f5459a153805c9a4bf0b2002614b41da2fc04a9618a0696008e014a21808d134310d7c000510764e0a7101473c0c8ed67a4dc781550649f14505c01464c001e46c4ab40014717e31560ab64f41926baf038afdc2c81516c2380036302e5f4fd02e1ee3b5ab1301ee5d9dd0dc510a80078f93320f5560ed1e03c0c980a000a20beb300b89c565864408140e280f7deb001480938a3707bb2e144c4d4d34b38aa81a0be4100001e29935d4811452f02ec0017c0290228109ba883827163680051713ce7b276c6b914380021868484a8b000dbddb433000028001765a237031aed5903a80cba529ac043d0f70000254d0dc10c3458b2d608503a572e50326a07bac06849ec6288e0f4000002933263b5612881eeb00583043204c10222d0345f5cca8b5150cc320630004dd3d1a10003c0d40089643c00017d1b87040bbef02e810e78ba0b21e8003273425f4aa8c51e073d45aea02a3423f03d512715020000c8a69600043426a02cb3a38f1882cac0694704a680a38b188d0acb30e05d658f005cced64000000d28be9470469f800000000a20f6be901e76545b950000514501150e81145b04714a1d4e2b6502a0958a9a0010040baf80148f14597d56ca45ee0c50ea5f4194645241d0e7ac8000bc1451003421b8000001eeee9498000000014c2f61c6ba82fa2950e0214380f546170d40080b20680028787c0554102b000555464310b25340028138aa1c2c8005265340000f530a2d440f02aa14148a881605b40480a28e05ddb34a0b8e9197000122001dc06e8600a5458659ac024521cf0a0109502b65220f4190233060c8c383d00038d5c02b022764048f06c8340929764da025b1af800029015a9c0323dcbe8178c8044000006b2be13e4c09b6a682cb2a0be3dc070007b88f9b227b17e0018080001e0a545b2f100a1ce2ccb632a2cc388e1b82382fa8d00071d7508e01e2d07838214871cc3acb00005d600f93320554208e8fc4d1f480000008c04b3b000238bb0000c6ff5442b7527025020002ec4dc7ba950085b40488e
| 8, 3 => 0x29a534581500001e99d8f005c17c0029a014000003411605f560bee29a2d95780055c3dd471a128e684001a1274b2c043046c8069b803d000a49a99a1014a2c004dd02e765821d9320a3213b4e29a0647b800148a4d9717d4f40000008e02205c104c4122f9432000000a1d0234428617d13c960944b5db433588e547baf33426c13f2925260c8d08291f234000023500a1c323e20f4a24002c01760a40b809332a10782ac0be001b1800342fa4d0ac8702000bb0086462c0000a4000140211a12fa3b40028877a8b49d2920008b4284e70beb4400287880b88e78f74525f565a873826402fad68632ec00298964ced4580050a3c09b8179aa1400aa8626a6840014d27408c002937287e87802902e4ea72a933f4ce19ba8798e6a07ba8b10cb2d7100052429140aea16000007987452a1d369d934208c0b80068289c1e8f71ee0000029a516a1d8814d022055c10e3244b2d5d0c51b800143b4e5105f57a9cf5f10f8048a44080000020409b069e442508423942832964b44002b71e0a4ca688e526aa174b6366a2fc0bbc826ad38c380030e6400005c5f2a394594869c5b580c25000a2c078bf000b897b02311c8f960a91326685d23e82aa73c0529a0009d8bb0002a03c0000326c60c80000056c0c8db87550a5340c8008020013b0b61e07487b9006c6b050208e05c61c044c00520b82faea3428101901150e810682815052f149937408c70d09c156e0c9f02875023dcd08196e6000318cf1b8ed80028917e534078325ca68560204530171432985260225e1b7970000002980526856017d9b00b8fe3b829ab057508e0006a03ab2a0002c0210325c4cba3f282580be1f485f0082fc1ebb6790764000a2012069f087a02ead8002f8408cec5b2931f4028148b53a45f50244e00000142af02fa0b80a82b510a1d65a875b005d499a100e8100a9475f00540005c51735d60a9c30e73c0037002273c470f7580ba876a8b1e0a4c0897d50e0015703d0e4714768001c6164d828b530b940b88e0000013d93455c00076cb23c861dc58090000000039b50e23960a049966847b800000068c9cb618a73c002ea02e23876b8169e024050b000038cc828528e3584304202e001bacbc50cbe6602871eed4d65a040008116f28707a0000005c75e05e601cf5f8810bb2041c653584ac036445411aae02e2397eb2707ab0007ac00469ec001b239e0a4780b05d4a2c3d000988050002040640000528b26ebd8002710f431407900996ab1948004f6ed951875588a80718635581e8cd81a39e000d08f00005355727a3baa60002040ca000e2ba55102000bb6206401c78017000238000118ea3414407a11c1409b80a8c49bd4c0327360c8628b611c00008c334a4001438203420c89d4c02e6d380000011c8b612aab0009c478000382bdc52000084d38418231ee2c1f118730ea4cbc3951a02cc17000976a2d602b611cad82c947000c587688389ef8c051cf1e0001458f7702b9032ac0608288001e4332b214e28839ee64beca66c62d04198750e2cc000000f4bc26ba870fa00019293676664bead8980000000b0100be5f08000140540701a5163b47b80f052a1d80947084045604e05806c9439a117ec680000e0529ec781a11e00b81488e0641909d0003fc714071a1634e6c00147000000a3a8536e05c000f702e0a54d4b2032b4565ba51440a571023558a083a8e339e0005f9903500c8d08002f00240000046e8f8ccb631e10d0002881eeac4ba08e1e0f50088005040f47bcb84f87054535502e9ed7b287538001441a13f40ca6b440510a4c3d0f039e04407b3730e73e6f8170105f5498294ec5d01480064e05d4980a02e05c76b8b590238cf8001c6a04d09a1580685751a11221080cb56010cec003953f48100781501e0009d0bf000238510175800285801961ad8c172715cac9c0000046eba85b06350a00198000364ba949ae57705f5502e4
| 8, 4 => 0x56a0017ca935d45f4aab5b5bc715b205c3b2a600005064efa557187898c817203267aa68e2a8718b0d09aaa302ea626a1c169c001822ef608be19b97d0283c142ac85be001428293263c1a0ae738a024190758660002f8830000f40014d52ac058b93a580000a3ba4010d543aae732664d48ac1580b000028702eb9d97293268ba800199520c800b8176400280000f4f403d498097cab0176b371ee3c14c05987205d5b8008623fc0002e2ec38c0b88e01e08c000230000440000051464df48640562386780050e3dc1eac00001917c29e28e684048230002c0bb2042a05f54828b38e3702c81a5bea4e6d288790fb96cbea0000c93d4b91e0290ecb1001eb04bb0631eeb0078008000a48580630be51dfe87a010fa5f48005000005d0005353681494d0141b9dd0170a0028c3809676a68000002ec0011488e0c8fa4078bf5feb003182e512715498ed29a0c84705f8fcc9de285056c0009b8006760014c08e78e04415842000289752a3556be1b11a101ea600034126e370000007de0a411a0400017c1486352cbb81e9c10bea203196d1e0051ca3b80bca20051c551014058059682bb87b8297170951486b000a4d4408e0a0371938b6000000a429a39e0542f2c051aa141e88e29a0f4328006debe143337866020aa86306471d4388001cb2cbea4e000641e420401ea210201a064e502caf8052000000ed38ab7c000090a0fb96033738a6c99382e5ea065b1c8f3f4a25918cf5b0c556000f2fa054e08110a11f98f0f711c238782b6526a0035ce9520a4ccc85c11cb014108e56e0a57c0f7510000a69a1594a600022d00028c7b8b33820b8d0a0400000160000514164148f050aaa55b000268df86e2d61c6164fd08651403c148a45265543d28b0143e4472e9526b023805c0000f5724c011cba94994d99abe46e000064bf0d41cf1b8025ab03296805c004381e0038073c8342e86128177c4b78beb440011d80ba870be17d0200011cff40002e360bb48004a3fa370a3a93000a489b8322fab326286502e6859380067600146c4329a1b93d815518a1ca18b3014a09404756c83714148b0522d0a6adf5c4001b18ba02e3703580032005d458f70c86854c0d056a194e78191b8cd502086484000d0be8274314768292fa6414528b02235a6f0d01c6401440000321b8148003420018abf30000c8078cf93035a669903f43400d00900008d4e2f95ceb799a8f7010494861a10000540b8756465347ba8b5100a65d82302ec54002b81e07b4002875260c81902e1da238b998e022d05463515d20017c01750e21943c5a3261700c83d3642894d42710005e658f711cc7d71000676be54c01528e684ccac056e2190208e3820394418711ca4c3ea887c451c584b23b2474d08297cadbc1e80001d0cd9d1930000c9e428611c140be98755c53404a8b00e71c004a602ed047b8324083c16b28b01438d8188e7d0811b194d1eeb747b8f745aa61c404284a714000420003dd880f75b24301e8c502208c1eb9555d2c81e8234fcd396028805ced964288046a2c912950283c02f95500037144c8f3b2534d080f2748a4320ed01e001659a81480f5469c1034abc5f811408fe9db3104080b94588052608c172cb94d2c80536f10ca280028b14861ca692217e0207805f1601d47b83d52673c00000000aac054ce7ea001498862da0018194d000a4c0b8a24f6044003e21c6765458f75f80a4c3bd44fcbb8c82e501f13c0a9d21000682f8d000061c00293676be1b19e43da3c00b8500460f543147452a1d60000000a2d450423260007802950061c191fc3b28b40014d02e764190191f2810e280005cdbc7800f5106845f9931e0020000f71f4dbc15a9e0524749a000408cdc0029329ab217c46202a6840bb16526239459a1244370038174102185b3353b2a2c14aa35d4c9c0000a408a28e2a9c2fa6854401700005d4c01900800008a82032a043a80e
| 8, 5 => 0x11c109f480a0beabc0d19947cbe004aca5946a01e8f03b28dd49b6f1ee0b975143052a21b181929ade97c11d02ebc11b814032b2cb9c7e5021096008e5f073d57a8750e8114d304342684003e20f42384726f50c3c00000a5465d8002a9056a1811b4a5f09ed870ed5003c07baff38aa38a40a30012ecd08dc98e00149aaf07a05c0bb3b1b8b29498b01b8a68e7c3840861c08a37408a04e785955cbe03700a516d74a797d742a201917d01066c190423428b5752ba1e0ae8a3cb46825cc9a25234264c0036f11c51cc83630003700b80f526ced5600905249400476342f8960291000c8c002c807a029808593b2a1c7b8f911c0443a27b0a051d77355012000be80000003da7a7a29aa18b6a870120c831a295e2488003ea122239602ac014b00088ba0a00000434e5d4a05f731c000fa5d2800342fcc0a29338a455600000c80002fa04886a044700a11c5f41197d1e005c003271eeb0414af802e05da105f000c9d80a874080283e42231c064e09a14f4b0143ac03201ac0bb376de000053170520017c1875b0c054345d5048de1bb4a0520f414ba40006a0003291da0295bba452473cc3a041ee0a5438175e02c0193630a0be0000291e00440429a5f0165442885104dd9d8009844d07bbd47fa28d7501933202059aa30b25f4e09fc11d1885fbfd84ab20213d3580950000f002853545ab56e0c48783c745ad8d6598e9b83426a8df014bdc322046c6addf7ae40000003d2b55d52d80ccbb00e5347802e26e0c94514d000a44a38a40c8b219a87402e0018080a0011fa5fb13022000a682e408bc145b591e003c688bf56c684050500bf2d87bbe92faa215782e56e02a66a80342a09809a10525d85fa9a11cc815b0593f92cc048005ce0001e82998033d93ac01600a4680235c85f4001350ea1e9f08420f48b4a6809000a21a507530e9c5020591b84dde41c525a3dc472880000c87827c38a61c280d02ec05d7c0177483dc0d000000b20002a828e218c981551052160ae76b72b94501969400051050010a040a14d08451d93a8697ef8878008000a619dad8014df8c382905c03cbeac00f4d04210590643c0524405e053419190032a0831be962e7640b97d1ef0942cbaf000bac522983420a40543302e4c4688425010880896d5e6314002ca408ee808a2795c810628f71f2a45e9aae0010cd4d17d47cc81570291461700001702a2d9020911ee0a4000f0052a44d08a466eb60002b6166290d41cf05ca68049a111cb9c3180f000191b832750c0c8190501ee8a14428b1b80005803d02e38d9d94d000b740480055e0c8a832e8c8c9e6dcdb29a001498000c8064aa82b3dabe15733704603d4c2c15313057c00f01e3700aa0428e08ce283d3b200143aa865c05c194b2964be0782af3b2534718005830948482300ecb80507a0001f18110c64ebdc68b94969004d080a6880002f97d51066db18f95f04d1aa20411c0a41e8e37c000116800510a79600235460000536f3420f54396d000b8945ad10560299d85c51651c7b8b4514d566d08e50205c322872740a40005f0a0d56590cf39e001e83e900005db680003208cc981126e17d540b334336a6ba822aaa60d92f839ebd56b43752638c2108e166b04d08f05ce010431a147c8118c8424f8e9047000052341f4ba65731f9149d95804014c0005fee0549a7c5f0a626618711c000beb040460a6271ed30e765501a1166a100780039e0c9452b602205df10005166863086330ed39714b28440000bcb828edf80b864040055458295cf2f9552ea55005c003a670c028682803820c8472040000004700a0321e1c12040bea01f48dc6ba08ce785928e3b5798000be05c47059000b040d3af268ebc1914769438dba8008683b45228b0142b092cd797e0c804a810526a11f1c5000b00002cb2a0a4c0b87822a03c0b832160a2c2108e5ac7657c007342021bd2377022901480f24419160382
| 8, 6 => 0x2ec8dd76a295a41b8bb0654f732c0414711c0adab08029a1f2111875566843a0a430e0f4053b3046a74c80320143dc7801739e810a6832606171568008c8810d09a8596001aaa8b0f4d38a38ed5100ac1ebe15ce2c00008e530064780230c80a545a04552c05710a42440000029e29a0c96902926ea1db83270008107bb1959068404b046c6fb94329372818d4e4b2580d8cc60000ea000149995340017b29352603c473443da76592af9526a06049a15f0000d081930e7641936f5268108601751671452000728c845200018a8a0001a80000014383d10c000e78f91c6a2ce19c53423dc0034176c8115aaf8886001ca08e0a0a2c31af851acec318df7ca000598f0342001458295f00b87ba0402f0e4d09550a0b540505c0e8fbc0a94d7d4001cc0170140014981705c4dd388b0534d54ee930000704bea870c6a1c5828b502e6d768000b21080b85c39eeda720175305f4d0880510e556432e3320547b8a326ecb9570298c4c9ca6a3e000f866e14d38eab1603c7000000148230520680b9a85804c4e08325d4a69c53b807b3140880f02e0a4470d069ca207d0095ce0019eaac00071407be25469bc003c899608caaa9a11c68411aae00017dd20bf0120000b8201e00010208e29a0294997d5820003a9d95963709b8080001d57faae1ee069b11fa512810148f73b2291c58005f005c002040be0000a815084ad940af84fc3dd6017d00005e66b5d502eb03584201ea1c6e00002a704004221e00265f0321da8114282966e0000794d1e0be0c9b0130efbce38f0000a1d9ab98000b907812211c03cc3ac0056290041a1046a2144c980012f4002875d51c10207a02ea70000a402e0a47b81a580238052f91da0014386405c00004a86000685d78001b868407229046064001b71c6340e281702a001f1000000000a683d07ab01441a876c1080d017646000148321745349686445acdd0220407af200000000005d6580011c03c2f9502ec370d400776ced80034e342fbd442e25d4024780004a8a4c1188e980a4c520ed84ab0043059218f20ec859790a61d2ca90000016f28e67a024079355beba8e79c124671c00000012000a69d951735d40a9239e6a10226d010038000f7000aa1212c17883d143b632facdc000a353c000a3b040525f40429361ced840029148a4cbc011000a1cc81a132017c282f050051da22b6174e956e8090323b41497d51673de28d6056b4545ae2012c0545aea26e08e45809916000004222fb33c1484202e1640006e2600f408bd41c65d97380440932c171fd29abda0d05c5aaa00520f730e534004d1052a2c682df028a20e794d64e054430ed10c0a5a983200008d4c1375ec05573ac805247538a9601c0017ca8802e2187ba04596239443e43b2a000b8075883145205f1c6be09b800260684d099977005cd098702e000000a40f8bb80b8096aa9482c8002fa0c80a8f76f402814c430000209ac019b05d943cac0a018ceccb55f051d411d9408190781d900ef200bad6034fbd9e8f050c2383d042516c5945a8810c3c017282034810780000126421b17d2fa0adf72f87c42d8682c11e0ced750420005f4004dd4f43c0e092231c109c1000766a2d148e31663e47bb0100037142a29000025aa9d91667f1749342f0555f101711c3e80b83256e000c6304682ad8a2829014b04be8bb02e5d8c3a04084766681873ba5f4db9c500008c00023056a240bacb00067db78f7968fbca68a41c723c149471daab95103d01202a6b9a85040002cb230ca5d8c180f4f4b8832a9a7745347bb1730e8114280950e000000e39942389d00000064c0ba04408a2e6b8a43420019d81900005e6a0e330eab9774cb5dc000eca872eca681eb4b4080a575280100ee26c0321000c8e38d107a8109d000000a003a80e7eb094522df0001c94392d30ea1c07b6d0dc3c0522c011c8f8ecbe39806841917d50f0882ca7c2f005c6e00a
| 8, 7 => 0xcb8000501e0000000f05107641e87c02e128d0ac0844534e285f61a315503af00008cc980002ea200516f60619004acb2e68117c4620000001ea7a3260291680f5eca60470595140a4769cf1da0004702950ea4da74be5c40000ccc711c05de41870848118b0801480f46829e5263c1608c56c6f11499475800c82c80a5881ac8603d5b03703d0b0160a34000802ec001f718756e01cd8362306a340b832964a203d0295ec000bea7a1da1641900910ca2cc9aae5833380b92230e17d412c03f4028000f707ae65431d9786a2c6e0b05048b0051470b2d8944a8b50ca2d6407555ec320d33769c025440f71e00295c84229aebc003e57d45f43eca918a239a73c80b8a2c0bb6d34217d752c05ca371724427d01e86b2f950ea2d4097d1ef2f4074b229ac581ea875cea1c35af048402543b035260a57c0dc30e5402cc765d4f4165800732ca46e00f01261c1e800516245939371da9f0118290eb189a20002eca1d622f811c0ad45a7e148002593d3500a4c0a993306d8ce28328733354c000514140783e1084c054e8170f8000783552680006e0190105d8a385f5f0bf1c401728e71c14c5d0003719c1d95303c01914d50e4e99383d052a1e530001f4c9cbeae25ba2186e0ed45054000029408ba87baac000218780000013497c178594d447b880522ab9729c15f2a4c71aac31c08d4c0042ecb0149c3e602171f103d1ee61e6b8171d40c81ea8105ca4e20281000028c99cf8c4d107b9b00460f4679ed4520019397d05c3c1e42045800000004205205c7b80002e76400083514b00471871eebe031a87510be5498175d73597528501e1e80b823510001498c500135c6e0f06020000bac001203d5b02901e0001703d000fa800000526a70048005f0be0190d07a6cece78dc0840015b800000f89388dc0103c00b8002ec61d3e298990370a3817868000688295f0d38003f36260a414a8a000f8a1a3af2aa0b94608e54689d5b2f807a6a04700038aa697c00058064143ae2034b00d422d39e109f700e07a000520503b268514be41e83c0bb293000045750a400135cd0b372fa0025a2d52440023100a0a11f9880b00bf350d085c00017c171a301c05c050d064e3b580a8b3501913d2ea0469ec0005c834a2c148638026854449838a684863a41c6000ec81700017c3aa9a540f40003e20007f080000948b01572a34082381eaf80003b4d08d0964028000bb9710c4fe8f050ea60001c7510811728ed29a3c143b19001394689875f26dc580174092c949cd950ea158205c64e51560000040e087b80050ea2160b7a1be6c0628320000002f8170c83142127a4fc05c2f8f78fc065a088e5160f404a0499cb0190800014a1d138151ee71408800000a1408a045c83c1dea0411c685020a230e0b8d08000011f0190d00140006280900038d7c4ac0f4534c99765f03dd6005c5b1314c99a300005c191c576c8b4e2b6396c3dd5d0f70140a4000a211cb063200929a0005d01711c3dc6b00038e3c0042c08c42905200010c0a5601b729a2fc0000008532c078b0408fdc000dc0be1788601730ea21b208e5f0ad9023411461f40038102ed2a2134e29a0c8119485ced8e709430000b9400d049ce295bc624f83dc800f00472c8e7cb263c34102000332a4c3aa911ef260281c55d405c0023e01eabc07ac002e18d7c000052370d0800012d299701111c811710006081d1f146202e9f160000000abce28000145f400290729189439cf1b80217c01711c5f5600b61011f89b82b1580002e050582050000f07d2535fe81705264c3d0f04fd2c86b2f802e0f4beae70640ba368005260c90236465c000190238c4e919dae5342fdcbb000510a4e5fb5451661c31ae4526a2c0c84265d3347b9d9408c059d017342c417b8630c608d571a15f0a4c520a2580adc07bef0000c8ec800342238d0aae0467140ab0e51417dab4c406403ce78e3408024158b4
| 8, 8 => 0x129a583232017c474381c7374718dc510fa47ba046c4a69b7c36000adc0029a3420c8194b807a000b68000223dc004a929a5b56001711c3c09bbe8500b881ec01866939b1000032ba80006311c6840000f448be54429300061caaacb0a053619943052811640295509e8c38008ba3b514817101068680004532e18380a000fa40baf839eb04c9817964000e0a8b000f88000fa0643b565b3633e8dda78290641d42f87a0c8a2dc10000b8fbc6281739e1717a93045ab89d7aac1b8c1ce28f06461e85b07a5343714445a0001409801767664c319d98293746e29a4580001e97653451c0003d6ac2c0212c12683e4678005aa140001d955cfb8629a13b205c0500a14808d44a93094a1c173fa000a68100b6684be1db08e61c5cca38bf6c6ba8054ac35018c0d0091e07657c22d3b20242e287000a2c472a300068665b8b342028b69c5948140001cf0ca029438295220014405c0a00015b3631b805d9702300eab94c0096aa0c9469c51c6b7ce0a93526290089c56642198819346e2c07806e3f4d6d78ac01a23d0ccaf855219043282000f20ec9c56763b43c204148812608000003b56500007a811488ed516a1404b6402e0021c97d45a2900aaf8898b05430915900a5d78d15240014c1a10bebe00bb4b02a534c3b270b2050002c130e000d0cb269cbc00b9a156e9b516800046a1d6033b5800a40508053421831b2e580a1c088000001d03229e318028cc8007900284723c022d14000b35260c9a08320645f410000320be0323a550c3c1e431c000002048326080297c2c05f0401c300069c0005d8299ad1398a8bf98e0c8320110325f57b023510a180b8425f2238004b5022a4c172043428dcc38f055205d5c2f850b34c002a300038c430d1342190000231e06854528b72abe00005c5300a6198320006646288e5162900002e000536670321e00a40bb417b86840b809510705492ca6640f5aa28b02e686600175266404736465cbe02c8f91481641e8000b3128d42932fa1657b08e26e3dd4d2045f05f4000f7702b05bab4e50e5d9cc40100001ca6817320038ec9cf0f43dc7191d11c8102fc7030e73c0abd302e684000000012c83919f02e0000b80a01217d38a0497c5f4a84a91ee029ca01769ca087ba81014a058badd0f0685490ed904315918504fca200781511c3dc370641f48b57208e01c685412803323c0000f77c453544bc7526a2d0208050ca1c14ac1064534a68232fa3c00aa981a003c0008e1ee2394383d38e0002fb1739e05e00a8847c73c002ee5806845daac3423c0052f86820282512d21261d6605c61ad380cae50141d431aac342c10000321a05554588e0f4a01c594d6c4ad83a83d1da60c00187580cb804199014be0149a135008d5b0001000253d22d11c0002cb041480005d4b239e001dc31a1ef188000000b801c0032e51a50c0485c534be4c388e9ccab8510170b20002f9c555e370bb00a6384d4280651b8a2c4302e064be4e2acb51405c0001700076414ac81ee238470f79b8200000f08ec810004253c83dd0206e160a60d9155064001e3850728a404014d2453547b864000a0549a870002c00b83d7fa0013e0f058861cd08728c40a4cc8b0014684002247caa200ba9853c06538aee16c0a4a6a8886c000d08290dc9ed458a2342be2111cf064290782ee5802fcd09736c46a1a080a3820281480856a4256580a0a0c8ce2adf01200047288064684d0a041b80a4d085f056ab1f48a4596064d0a98364a2d4c0860003403d1a866c2383d01705cb01a705f3b2000d08003b2f8cc81a166e0a638301000a680005f62461c62a895028106e00a50a0b804a82320c30432f900005e5e829594a4d4581a5be3702133d1ac2380028b1b8000561d918a0000029a01cd0491000010001d205026eced4582962c00000337408c109b817872bd94088e4f800142a930108dd9dac102e370001786ab2c871a7c
| 8, 9 => 0x1eeee0e78290840451688e0c6001b6acb36e140000000220003d0233423c08485930e8102e2e4326714e78d00401b8048f058105102000000684d41a1594a694c2c002e001dd47e342a2c6802329a3ddf705f5268100000a408219848f00000b8e7c300a0051b18800be5f40ab191a0a2db19c70009f82e02b6383714c2d61600440010c26acde753e9010b000aa2d02ed8cc98ac9832c8a39d9526a4cd0800834f218fa93290001168646880645b43900000149a0401289015800502000d8291274a3067a9c0000000000a580c0cbe9a10f4b015fac20d6685a0b880343dc2e0003b23ddf00a4526c05d230464ebb95019911c810118bf084000078080000000bcd6526029e82de5ca371438dc5cac8c14800146a21c580066c51cd405059808d1685c5220014d2ca1eeab00014d5160c993b3d000abd4d08e29af880c8175463c004bef9acba54594d52603c0b81902e68545bef02e73cc80235800000500411c314e3ac134205c1488e38333419280000b58be8ba8da3c0158ac2a03700aa3e11c028864304083b44317d5800007680f14851c2e4cf502a6156000000dbc5f8745802cc001cf00071c00009688f940b83d02e6857c0b300008c5f80f16608c1ebd464e0a5440f755c0282f80016c64d5b0861e0a2cd088e6a80289d0800c8685b1ad516c0015493a0009ecbeb993326861129898e108a681751002980b0402e291a0bba76c08c5faf50dc5da6b0f711c9bc000001603714d44c1da38cbb08e320a8ddc4be1f4a2d500296e0a4c67a7b94912814814790fa55d2ed382ed9ca8e3580a0878327000b082117d028810000005f200000011652c5d438294fca00c80dc30e765b11a12190893e28756c8102f8b017f1f807cb275e0440ba870f40a4000f002e2cd4e064770b200ca043209c462c6200051cdbb2e5801ad8201766e10a008591487045131c000a2814817000adca68635f003c1e97d3429f1041760000a4100a41eea09a0b540c8140149a117ed55458d162c08d938000be08d43ae4364bc00029801420011ab6534a21022f81b8000002874f873c0c85c00000145817000e6c000009300f521351511370049c502e811a21d90003c0768000109e819000000238002b8728045438f7290fa40017d2ecc3102287000a1ca680f1e0238319876e0fe9f7ac05800013d2ab07a0007ba85524000190f039e17d45ac450266c04af829a76558aae50ed05490b35260002c81199a340002935e08107688e38a0a400017176290000dc9c8b940707a16cc9c31ab539e05d4881705261d5000f5143700a8f7000001f701a07a0000b97d00000151886952e90320c555e05e5923e458d29ad88e000ba82e03d5c43713e00033200003be46aa33c3d341534a60be9c5000e9814b4b00038cec80a540238052ab526a4c6e00000e0242117d6089091222d06402400204000fa85f83256ea218bb3b62ca4c5fa8701c3c143029000000001990e87749d1d97de05c0780060205e64b0d0c8025589550000c8a6a875e00014488e1ee2ecc830402a0c8473880000010214f1e0a4ca68e3580d05b1ae2000001a0a0417e0f41e8d0262a694d0dc0dc2c035a871eeb2144029064239450df0c83e4582c00464e07828056ca2caa808012d8cf68320be3e40001799a0ad9383238aa2e1f187084001e994d0001901180a4f4be13d00a0003b4d081411c23949a8551000165bc84fc23943b4e1ee06a12990342024431d950aa4c1e8291482ed753e516d1f90214d558291a52855271f8050ff632a4c3a0800320002100029aa60051a10ea05d1bc5a50ca283d07a408192630d15143c0be8001e00647b9870000c85f800001188a68f01a06a1f280e1ef2ecee96d45abe04008e0f46840b82e1c6a2c212871da064193074f692840023748000784b651605c524b753038df72f83360219b8f78e0341498f929a0287bbe5046171020002aa8f9a985f
| 8, 10 => 0x1f40015000050eb9c004b7000a4d6097d6820025aa87148ab83a000012ff4d922897c0c8001d90085f4a6c015f0a45bd49697064c430ed9880b9020f051608c3d27e53021993b0d3f4684470c506438c001901e0c9cc3a7a07a2015b2ae0d6c04042c85be0000030478f1881917d0012cd43800546a4c000290a0028678425c4684719c71a03de5a85f2681913da4202e7142814d964c08c3a9155e218ec8006c4345458d17c601c0780018a17d442c001c0007828702e3e42c84a58123d970003432f4aab81052cbda08ed014a8db19a10a02c00503d0000f414af36022447698e320c8c11b415e0fa4432e21ee00211086084244000321ef1b5d9ac1504108780001480a59b8f0274a057814763ccb8072e2000a0148b045f10e5a0bef001005450000140a4a6b040523c0be85050e05cc3a040e4ed8bb1486c6ac548bee0522001ea3e14881015b4f26e3dcbe819516135e44c25c45ccd0886148e05972ea4087140ba8b582000a6ae402e05d020a45226856003d58018d1f00a6132d8a694d1a00000008e23ab01a53e01225f5971d9000dc1643ee58000014cb5064d38193af000239f78ed28e064431473823b414a9326e371450a3010140769472a0371ca8001ee4d00c8b016c370173e265ca68a3a7c30e3b4a68ac54051c3230400033ce793a7c600212af802e0a4001d91e08b4780009baad8003fd9590940003232605d4d1cf72a291124d4000f88a39cf1668a40b8321b876414b010dc0557220438a2381eade0000026ba8806405da20f02f0684a6a715903b5e835311c001428a47dc08c2cadf999208000501ee0c83a2041bebc181976596d898e42299aa480c8f72ec190a686b00023a30b3b964a680000f7d41d4678000a00002f8000005f5490d13428100780011c00098075014128004c200803c0b8f9274068ec8005100381e94d000be00bae751c1e8e08008346847baf91e00008aa04000000d094d594d040482324a000c3a8b7b80005803201451e669c50c608da2032886b206782902e89cccbb6064a695b1875ce01cbe80039e1656228514803ce2832556811f128802ea294393a01e0001ea9c326d3943aea516bf00033b10033d7480058000000332064bc0e78000003dc0b8f05d51007c8631eefba27a917de23949b6484aa8c002871eea61db00900e000000640465cc802c05f07041908e046340e2a8a1e0a222e9cf07a170f2008056810d0800046d282e2872f0a684004a68651c561505340a42f8648c4684f200002e0000bac00001918180029a3149122850ea4db785f0009f0e281700005da22811e01903700e0a061c002ca3209f02f8f9000e09f71cf5047140b8b6032be0a8023320e040cb82694001369c51ac0015b2932ec3b4001a10d6fa83a07a7d32a400000034e2cc38d055c1c89147502ea4c318003b2554ec80a38202832023408024472c0342ed8d82046c60c80b80f11cbe17c80056e7653d12252ad88042cb6da2387ca8802eb54118193b25f400063000a290228240805d42ae2046245fa8f000e0807bb0e7d2810001550b2010a6acc0001902f27a7b870582000502028174345011000797d084e09409505161940003230ea200028b0ea3c014a9c5160015b38b5f2f880b8170c6a68281cf1e0810862040be1e871a2d05276647a880002397100026ea20148b0064765f70007100a4002c105d2e82ca0429aa2d7c28510ccf46787502e05040131608ebce7817046140000f900073c0028b342a694902964e0025614d046c0d7ac8f05218cc81a129a128052cb964038d080051673c71987646b000b85c02e6849aa2851005d488290b20a44700007a03cec937342a606b0233c8a08ecad15260a4322931c71b5600005408111b8005845544740e50c200d40f039e2399b3b61a0a78fd0320643dcc3a8e02322c7b80f50a715458800c6cd4e7a9300008ca680a7d310078000342b9c47000
| 8, 11 => 0x6c6ba811bb6526b0945000594be0002cb516a4c003635f0b013d8f0580a45452880be2190203232732d45a290003dcdb8091b803c0b80010c6c0000000527041198e01073c192d1534dbc0029a9803dc119a102e1b831a8707a02548ab611c18d650590dc0200700045a3b53b000580555ee42203464c05000057324190f0688000149a13b22901900056c0557c17d07a0290400f6e62c00001906417cc81a11e08f948800546024471cf0124d143999022b94783e91000c9442ea1ee001f10000120f55643e1da4dc6e1095f0a15570170120007d4a6022e625900056ede8e7ac005273c0b81159438c000ac1d402183817582b9c001c1010c34000800c69c414b5538e5350206b3ba2fc00147594000d097d260a058a9766c6a6067a8b014238002a81e0bc02842260200148cb20012080034a7c00a54d0c50b20ca212880843c113bf7602ebc4708001d23c472803420025abe328ea204731250e0f51208e3b200149b3b6c8d285813750af887cac17300640028b1ee764002cb634000c3976534001dd01975ea4d7c1a129ab115b04238a00000000582685664b850abe05faac5166400000001ebe00ba8c000a1e1c00022a03d4428900018d45bb60003c1d7af81a0764003e24e21d4002985f04dc0037e6a731c0508e02e0b892b010a07156081744e05548b1786c2903200045ac9d428ed16ca20079c55c800047122660000e2a7a1140007b8090000f548b23558fa40029364e22944bd4000a614398e0000f4e282940850d6fa80000c8c148d016c5f5368bf982bb81e85907aa1c580000a0d1019015056f88ec80055c00213823000e542f9cf032001898425260006f8b00340293d43939eb001e8bf504b9cec80006468414cdb29e244a6aae01248807c340000000ba873b2044079930dc001441b00f43e5739a12183c1b18045b205c191a192c0240000064223904287012fa94133738e0557c34e5f2cc96585c16c5d8430290f4a2c390ed0462c0cca92326b00a6af80002382c8085ac764e7a850c68b6272c15106656427b0000214c08687205c00009526f50473275f002a2524e00071452019530714bc1991c60003200081c3400b82e0009ed9db41582d8df1000408000d40004264540005f3b28b01e80002e0009ba8b7140019700926e0f4e7a2d0643dc1004253451c1488e5162cd0200e50ea09b1891342000e788e342010002040140000a08e5acb0180ae417618da18a407a3c16022d10d13c7b8005588f18099301c2d1ca04a50e190c9a88046000c388e998e29971345f000041a7a8c408c8614f0461095734e02ecc84708e50eab0001a150e3b4078005342ee008005161e8004c4100534074be39e00193800000219813a59aeba811b8101e000210230000f4002fc2861ba6b00705200011a98382c5dc080002ecee5231a5940000d2b51b80001e84a39e7646814d06423868398958164928000bef214c285580165438e30140b83e17602ea14148070be000bb05f166a1e310d006473db9cb25d4adc7182902ed8804a936c4cb90222d7d405c2820440861d020043825355b8232e84ddf0a7b11ca1c049cf0340c8432f87d003c0007a01e0000d3272db1686806e68808c433c80408b40006455ca09429c530ed280b81995200160b043da238aa8b0000370782921da0000029511c73c1905f0463b5498f044ed057b8000221647c8007dc76471aad00e0f56581578a3dc471377dcf16412c0594a697f8f0516a14191cf0a0140ec82352605d4d2b6526000ec800000de80c85e1a021804a9332600149b8a9ba0296027e1b8000190004de165490d030ec9d0216d00029031bc838a5d80bb550004006834a07a7645f8006e00a49100003461d45a88022be0472c00bea2cc38501ee4242f81733ed04002c102eb6591a8b6200007804d57e05c0003d5980a55f8000b20f56605f66ccd573c5d502a1400000350e942e1d9
| 8, 12 => 0xd618c1eaf802ea1d7c0195aa0f59bb15526765600d02fa3c039281160ba9570f05d2ce14999338a17c0001a596028003e27ee810681a816066cad1c5540c10118290006dc781cf000a1478000000000003bd9642fce08170520647b8592747919d1c100070411800000a1c1480f0000f516aa07c518948c625341e0781225263418180e67400148af84081080002e1ee1642828540871d411a116c64d713381e05f42800a582a6800029516765438ed5827040baf80000c8471c7148bd5403041ee68478017000bdc192c0218b0144422160cdd7c8f000138d020170f4192598f01a008c6e03d26a0695783205251d504cc38e3dc780171e0f71aaac01da108003011e0b90d09a1484000e283d0522cd73adf0005f5480591ee3e8d0aae72ac9c92976530000053701e00001480e000c80049a81f2a28a6b559765346805f3425d8fd496326c9e2d4b200028948bc46aa2396e029828fa5511a100803c0d2894de0f62d29357402949a9301e714e38590523c00cad6000001513e10beb6000011200069a73a14e2b05563f707b2e9f10001e03fc049a172a2ecb980a502290a3cc01ef22c0b8005f261c0029656c641438005020019701738aba9450005b2a68b79fa046b9d5043902e3c09aaff702a1ceca983827040006e04605ca38001e0765499fd50a5f54c2c03828dc002cc988a34681475164d40bc372fa03c001375300441eaf81b8290078175260c840252748a2c58000001088471a10323706e00011ca4e2d02e02eb04c385f064d28148004f80014d0290007141482938af100028b1c6001459b70c6001b1800000024cc820342ee00bbea3b2b009a8a439e00165032510000584335accec76a915caa6814aae5cab296114d2ec908103635260f55700818a61c00000790bd40028b0012c9604d50c800231323046a2d8e4375d46dc683ee01e684c3a04012be007c8f686a4d1e0dc1ee371602f818a0a4041cf50e18c561873c803cd0b623f40a4aa8c556cbe66e80061c2397c0f01a0555880e31e0a4ce0a881748a51e03d5300f4370f036ea10470a45dc000e38fa5f20a5450a4502ee8c3b250120540014d0000014d19b36ec04000c526ef5059a7a5d473c3d1a1000001773b6596bd86e1a1046bd40047624400003a9d17ea05fa9e46fcab4781d9646c709bac05f21b9782e4342bd4d0a8711cba87bca40d63b5f11a150eb593e1c51e00000028800008c00000032fb87b8000340f6009d910005c6286e3509c5d7ac056c0a5f00002e60442fb4f1220f40bbb651608da50ed50010965aa81e0a4cec80026081200cb25300b9410f000003d608869880018085e10cb325d80036ea1c472cc5f20000899321803cecc8f1e00ac14be2694b9d518dc1eeb9cd094d8c4a04e7a936764e9470f74080507802e3371a4c399007a054d0b7e29a554001a11ee3c00880845217c148005c8a020717d612764079a10008103d02950e05c3aa8107aa1c000236c8001a700029aa2db808e174c81b133a1e09e9fb81901014000000408821499a100051d7c08e04608c474ca3fad29780866ba2c0d095511ca2c6e0860105b48617d51073cfe0000be73c118dc1da05c0000011ce50000005800c815a861600ad440003824dce287411cf514ea9a0be028520a21e03d1a185f6aaaac2c8b6350a2c0000065cc10781d907a0ad432881600009d000262000c399311c8100a8f0148001b1b3855c064211a101ebe14d1c52442182680001200014800052d555000030ea2c213ac0dc4dd45b0401e0285f9a1512341439a12fa66d9705936438c580590f4425753b6000001470b47481e8002892a0e094c0a477ab058080003418c598153da534dbb1a05c190000174087640b80097ca68322b65dc37144b010840680c83d0d6c040c8a4000554780d0342201ac80429a9ec6e28e1003707682b0143c014b5901c0f5500230c60014094d0beaba71af1
| 8, 13 => 0x53ca60322e42fa5f546b3a0b8b21db0329aa71431a8b502068d08500006845fcae53ccdc0001734205c050f778a68549ae95168b414a275460247a0177ded455b0dc0006841eaf81e0a105db1c7a061c0029a2600a4e280a28e4554717d3820c9ca14d5260282c82e964d28b98290007140015011c05e5e00029a685c5b0138336c000000012c8781746ea06577000000a4c9d05f1eea1c1480f56d0cc470ed76c714190f77280001180e56c000000b6010a219488e2ec20000000534810beaaf01003df4000032b7871af65ca06612832022a1d44b82511068a68f76c6038c3b015cf188c831200005d442ca11c03c470b0408a45c58177143dc0d3af332a193d80002efa5acccb524c4c2f8e31e0dd4be8235f05d942800000f1dd22040b20025e3201ee024913bd0223dd881c1540b016b00007a05c52204408cecd08171da5b468b551004c04728b02ea043d3b611c7140000030e0f4a382361801d601a151000014b63504a044028132600143aea30e001f700930e3416faf81a2c05148e30c600032280064c4d458320841e80aa2d02e3dc001a816cb002cbea1ee340054db53073c0003228e4d43aae7046ab8a3a8b0be61c148f91da1900cbb60a00001594d022684688230002886800026e0010205c02a4964b03201461dd0b6347cc4d4c029526c9cd43635e0a68050000c803c0ca8866eb046807c38a8110400f350291440f01b8a28c3817148be17e9c547c05c3d000122045720df29a3b41932e1c600149bb602ec10800000222900a8320640c8e08f75340ac0029359608c782a05045d80a0296eab016080074929142a800be2381487a89cc845b2af7168a5f72ae11ca1cd0b7a9d0c599c14d11ca25a728b1a03dcaa82302e0a6198001e0a1400000000be1a8a8b4086a0000f75940ca1c0d00b20a414850034715753e22deb295b1ed886d05f501951673d6f22d5f00000bb1365c0004714d0b2bd80d0007f45e026a9102e3de0097638aaa0050f7012b7ce3c225f0bb80b83201ef8e1b16d0a04d4f6a047480c8629d996af88000002fa1e9020005ca000001a101c05da73160d6a2cdbb6239ea2c9683206405d9d0170b3191490006a20000b87a1004e9640003b217c78187382ee85608e56a3c00001902ebd9721a18f8a2c583646c8ebcd08c563e6c867809336706708236032ca1b0f0122a21428291da0681e80a342765c08094080a5514cc964a11818bf770684c38e30a09c49a98c0c723c053ba89e6dc3d36301e5f400015844a4c07a871e00000b8863202382f83d1da0adf700a0004dc14b19743188001a80127146801701408ce39875d6b7c210005f00f4d09a1516164520f01e03b5d20000a0001822041a0ab00503d1e03c00027b012664193545c41acc382363e8b4e0a98608b281582355c3c13d31638e0680b811014165e280002eb00001225820b9020b0408a4ca69a101ca209a8e32ec61c9b88638233d388bb7c07049a8326c8a058e0171a2024cca89000a706801a02e3e4148b30006860d18c11c3c1023e919eb7d498d0504ad4ec82e584f10051a10f43c145be011c314523b6516ee83247e0be2c076a6f53405c0029811ca2c004eb11ccdc584223428b5cabc839e5f512303000a28050196824e9e419b70405caa82b38a6841007a07aa2d994cc40868516aad24aa6011ae5682be40a88e5d43c0a6b945f0288372931c60642c85911c1647847e50aaa00029861c000003428c42fcfe9c10c8025e42d150c0c8100595220289a0f010c810470595dc494000b001ebe16ca8b0009bcd082950ebd8040296c71344334e76cb7d5194750af4d710326b61400bcc00a0001721d90f43e8c99c517ec9d498324080002c8dc65ceb116ab9538290053200ea0ac04000000ad8e2ca4046a2c31b239966864b2e569c341b101700003cc80175f28b4210f0000a04523100841400528a540290212f801c61c0014d
| 8, 14 => 0x17e4c00482e6060015b03d032641a500f5eaba9452930840017c0d01e0a14079c16b28101918715817e198072aaa20472f805c0800b864596ab98202b0c600007ae256cab9498295f053d7382e0003c1493541e0a80684c77903c0d0832012028522c028a044f69870002389a9c51e8000002861eeab8d08f965c068c38a216aed8c800000076468019000a319eaf8502810038b6052b640b8001e005d75409000a609680002a3c02f94d1e03e65f00f516684a69760004dc000dc6e051c0acd0326024119378c4d08250f750f2c40029300029004bef76c704ec97d00005cd0ac001ca44e79d900005dd2c620eae98c8029000290d080076cc1c042df514052560004083c000193010e50d093a0ca000002b600017dd61c16e064d9d820000a44000dc1e0d8c0001728e000051a14086840bad16c89ec3a832000d11c508e580c9e3207a000a2c2828852605c2c8420c600011c5a0000f4401931da3140b8506b20007b97600003d4c2c12ab050190001daa4e5ba8b598d4c001d976c64d60b8800005d91809000521aa87a50e0003a937382000002e54f605c2500017eb02592884080c96f93a0f40280bbe5046140968a402eb00070b00006dc5f8f0518a1d493af02a0259747630e18c1e8dc5160014c28750aa1d5b091608520d0863704ff4118007c0d55710324783b4c3a2d546db4471a138237d5ba9811cab1408b4774140000f70b87640c8c5342e60a6b3d0f47047b86e3b22d9b18645800b8d0ac85ce5d8148006080380029316c080002045f073c781c50008f0fe000012c5cd08291e04dce78009168dd8e02930e00259000000d550208e052000be800000109168291c62d9148005800c8318000851f93da880a0bd80046239e03c1e8000000254882914805ccda7c000d441e8640002c0ba000844a08002c001ea1e198201481e8bb02917617d68b4e36ea2d4104238a640004221a0000e08007c401d4c02b55c000d80000570898200005cf88000091480c82c9cf602a4d604316c63b57c0806c6bb98214d510028002f800e170001b70000ad4c375510e60079c150a3b40002911c000051fa39e74a709a11aca717e87a10cbe4d088e01e534c3ccf00073c0c8b3602b28000001ee0a40b9e43b21406e27b886239f71a17ca3c173a92014000d0b165f00a4000005800645b1fc0002180385f0c806991ac01ee38ce0af911c1080013438a3c031bba1ee3c1499a1510a4c11be900073c00176342c65899905ba0c8e7ad605217d45a3c1e00000783d244b09783025c41e00700069c8b4d0a82014c0d51be95aab2ce2a8a36ea14c3ab726e002592f80004dc8a987064190aa80001ea2e592042da18d722715312b9609a1790dc05f8151a11f01e86404619180a040561719d8000c62edb80f0342b002f80f0c8000431226debaa590295f05343a8002fa534ec8f061a0ba1f1c50003dc000005d4a142f8f700123d658f92126400013765c6c90200902e5e07b8001eebe1db0176a8f8956355350714e7ac15d41e97c0420c8000170f750ace8283010143b5f7b2001405d971434089f9d0a7a6c65cc14ba48c52f0be8423b253462a9a346a1942a711a2001d20503832084002902abe0190b62f07159d0005ce23982187000a2d44a87964a687b80a526a2c11b6d8e0000000326c4a4c0c8dc5cab014427c64e1d66a8155f0244000ed0c60000b80f0dd2c8c3ad85223700c88e0b2064004ce526b00581931ee8b63f0b37d2a1c0a8175ce05e12817012b2041800160a4c0031751471540a8b18a38e00aca50abaa6b9a1064a48078326071880030100016408817618a1cb7ae75023149d000012a4c472c81a2431620421a200014bb65260014597300135d540c536e51c7827e572b882f8f01e0000088000a04dcc981701e2381eac10000f549c34350ac46e43729a0280007a0845e06828b770a04002042742445980e98808d021d9
| 8, 15 => 0x3c82900b8001e07040023e0be9eda1ac0660340682d26942c1dc1cf53801c0722995c705408e3148000052ff63e0013d82e1a0684170bf50e5f40a83d1b8a4c1480f9b4a2cd09fc1a0a209d0f70b80adb22f33b28b4403040460016a8295fe000e2af91e0165570001e03c14400a5044dc210f762a1ac14bfd02ea1540832160ed8040c5052a045608e3b2a62590002741923100000038d4e0f0682a5993c424088b4119a138a0007828b0be2d80ba964484e9499c1000a4c7813a174bb831cb9148000000c50002380bb1f55eed87b8e30c8000e29c5148b740b9a196c0b8119cf1a23b4680645943c0400005300017882302ee85db2d8000a200c83253471c0881a608000c3af828e17c8485958000136aa0342064ccaa3342be15f8f70004304703d0c600028199608000a802911cdc017000000685653171e00015fa88654314912b70000015b2c81ee3b5602e755c00257007526c9c0000f11ca682fb4b16008c1904239e0018927b0b23ddb102b87c05c0cc14000514d43e85acc797c38b9827142505f1ee0247b8cf39e0c8001d901423940af84ecba949a043b33700b8170b8001750a405cb016017d1ee3b4c398762a1e8c9a7c5d43dd511b02aaba4bb0591e0a040018711c3710200f0000a4402c039e5f47800050ecdd518f700068404c1a0845f43aaf99b8c10e2a8b02e028054b31c6024040bb2122392735b45a4c0002882ec0ad6588600005d452c005208c3182906405c321cf0a0a2d62204268a4c7824e16c03c1905010cb95b7acb000bb81482b0003c14c086408370148b6624f205fa9302e000119a10011a4c9b8a046a28370ed624be4000df1a076419019342f1cd0a04646a2c14817000315e23275a20695a8000010ddd21c51a01400b800526000193a557e0f4078f75041ad439250b2001738f02fa03d7c0bb66e1e0a3cb26ac5351400053419076b420c60265b2ea6c530405304502290d0a980bea60002c058064d488000520013d937000b7ce08174a909548b4a149025c5a4e5f2c12320f46ba00011a8a1ee000001254083c27002b30e000599e45163701901796408c0018701cf20470ed16c18ca2800000640471c584e17d7880a18ab009bbfd0012d5a5017000a4c1910c02f09cba0f0000b8814c330529f9499870dc05c000b0502200052a85d4fa8d09353272c80ab423b21097c01753400000137000c0407a883202386e3620640c8372d27dcbe01181a6400014d08e62a05cbb08e590764192820b2a682f8295350500008e408554bb34129aa4c71a938443c18cbc800073c0000801ea4dd217d6c6a05d7a9307af917c00f0005f4194c3212a6a1b8b601e3dc7680889ca205da9a6c837d7c40e326290003015800002f0f7540664bea2d3269f98206401539de3a815260ac0cb811a2a8daab2f064a4c11bea50aa44782c01480c814a883820b942ac07e6a20ec9a1000b79ca2911eeb20003e94083b407acb6020013d82918a239450643365d8000326083c00000950e03949a7a11c08db18320460007b8f0000cb8c3c755ea000782935160f54e8f050e000118005161900519001ea20580000007065a147014b040a06304602a592e51e00282808e02e0025cb4a21861c37176682d8c002c05d4b040032e11cd2971204000f1c0d00001eada1f02938a715b18170fa6a0a408e326c11499cf0648105d2e7148dbc2ca7b81c8dc8499369ea2c118f77dcb000b87c50e5d8472c034208d49c0999e239458e338e03c0b8003420013e0f75c4001024bc2ec05c5b2f10464561ba874de9bc194ae350000000f91be8114980907a03e6d00a3429ec4000f2e600144399010000472814083c25c82b000b015b0d6000b053e31a50a3dc9887a28e08c3708605c239a79471eefa4472c10eaa21db2881a11280bb10350a2c4180059605db7a7c3506844746c1600f55028629a064003191e08101e83245a3b4001cf
| 8, 16 => 0x20439e1e8088ed1e00261294d5c4001498000406857b063022001781475162fd780801b8288c38005ce0003d0040000a41ea8106417c002045160ad660001e0810e7842000d0d7c0f0342ad41908e0940290233050cb287b80029aa1d729fc000ced4d01798e16549af86420a5642dc02ebe07b97d39ea1c004b80f833c000807421ae12ae5526b287800036008d458096600a42c85f64731d9b8297c405c3a81753000031aae29ab0149aff5cedbc4745d872c9d458003200c87bb4e860e6078023008000d08005ac00234800510764372375162eca68006e08dcc38591e0811444693262900398701cd0d02304160a2c00187408ad9e388e246b9d46a7b000a154d00f00010804b3802efa40029302a038c80095c8001e3a8102e9e944029094ed98e27c0009f9a214d000045752f8530a8c048080005f4522e72440006e187646be4001e400000007a9a11c08c7bbd005201d7c46238271ca69c550b0e66c0c51e0165021c55145f57e29d1eeced819905a32f2690c5694be0001900220653d0000b8a206802301eed800187046a08c3a866320a40a85c5ca17d9d8290f4c341483d52205d7514d6de0002e2881e0ad40019064e05ce28f739eb9cbe9833420a47800f0a001c5b34402e0002f8592fa06404a8611c60c004b6000be19b08e000108079471e03595887a0c91282e2b107aa1d76b6f160d05aaa9a11ca44003ef0001657cc22064dcc000001a000000000502c040b88e0bc219498e30a0eb1389c50000a55b0005806840ba87000be17c2b702e37180ccd1a12580508e25aa2c0008e000a48e09a11e11f8e78001da17c284386aaa1c5f9fd11c0514580002ecb8683092fa0280000032061c0ccbd02ef154081784445414993158520001550f4c05711a8000000210860b23dc0015029aa2c1483250eb0011cb7000d88a38171aca294e8000b25f619ae7000d51d9a9338a0025a8f7052024c3a878fcf20052a836e2b0a39c501e684d0a930a0ed94633550405071ae50caad54908e55ca697c0630f4764d92871e02c1488005260440032700005df4aa30143c145af858008c002a01b803c002878f86859714d0011882e0095d406502176342a1d970000f43c0320501771f8050f000103a624335b87640000a07aa6814cd41b800080282408e080000a0c69ea63a81064ee80000002eab9f4ac038aa2c91199014ba814ac0916000470f707aa28a384255c001440003204d0682c05ac03cad288964b00e08177dc238e280f52605e6e82930e1080502e1e0d29021cf0f400003a8550118a594e87045563f28a01403c1e829510a1c000290a0170402f839e0000029a0be51cd80f00bc5357c03d0c80a5c408e0000c8000cf166c38598f7790a602c81726803973a882fad8c280f700050ce7a8b7049f01eacb1e006612800582a1d9e842034ed975291022218e78595752c86e00072aa20ec8197de38d6005c05224544229100c65c128b1ee080472f8000000471cf790bf4158001da2880003d3b2c06610b65245d819000052ff53881751664c782b7000000a69cf4085f414ab65d4c8d7580007a4756b0190320007b9a110cb45a50644f64dc003c7014000000bf000171f7a2d0000a40c81a11cab8c3a89000684191cf29a2d8a1c4a5e0fa4358001e00100003d332764470177704240000a38aced123b818a08c2e0c560e8b4472ea
| 9, 0 => 0x5f0b9d51a044087640001702e8110201700005d022043b2238002f83b20025f9a1530764ec9d902ea2c470000520004728b58068447293000be0d0a8b3b2be14c1d93427654c2040000004708e5267640b9d93b2764000170000000b8f73b2000ec9a1000001e401702ec9c7829802e5f54c28b0000017c08e38a001021a1530811021a1530a2cd080038a17d970000011884728b0002380ba865f0764004dd1ee764d09a165ccb949b2e0bea2e5928b582000d088e11ca4c2fa98000a614c00011ca2e6ea04516a60d081702ea4c0b9d9000a2c004b25263dd4980002e685020175268114c1c500005d7c0170000014c000408a4cec8b05f005cd08003432c80b88e0000017c1a1000686591d9526239a70173425f50208e5f00014c0009648100b9a10006840b8005f0d8c0b8f000005d4c0172fa68544017516000ec829516a20000173b200078298904000470f702e2396f000530a2d458008448100029302e001458000007657c204516810582de5f005d0228b5f00a400029000810beaf83b2a4c0ba986c605d4c20400005e1100002e000472885813744717d02ed38d0a93516a2c00017516be000204530a2c0028b00071447017408684d09d95163dc00363526a20d0a04000764002f8516be07b800516a4ce2a045f0be00001751605cd097d3b3188470003422390234e02e238d09d9408a61f74627d308945a984080025927b516a600bb2751076549bb65f03c145800000765a71d9408764002933b2000ec8004f72ca6e9d9530be0ec817000fba592044086854597d5300000bc82408fa4d081753005d4c1d93b2238d09d9408764ec9a111c23945a9834205d7c1d9526a60eca8811c000000004080000029852605c0017d3b200000000530a18000295269ec0b81765cb00470f7408a197380053076549a983b20000017d53005c0b9a14092c9459a15f0b9c7bb4e964239db0000522c14c2f8408a4cec8171ee9ec47293580b025928b51681149a7b6c62380bb6300005c473e9582a60000171ee714d080011c238d0ade02e17cd0af8342a2c0027b530fa40b8005f0be1020005269ecd09a102ea4d49a86000b00470175bc05e594b23b2714ec88e3b2c9d3da931ef20945a7b000f22113b65260a61128b0003dc000006c605c7ba98526239519d911cc9d43462516be000286000811499a1342810001a1526764002937dc05cd0a8b964765db0009640a4ec800409089498009043c1442de790001f49d90000000ba8b5f00a545a0411c5f40ba88000a607b88e530684000297dc0014980002ea20d0a98000a61f728b3b2a2d0229876cbe1022c0000238004223b2a2cec9d9510b000ba045f005d458005462380b80002e2390208e5bd209971d9580be000029000be00b9a13b2000d0a88000715e434e0002397c1c540805d022043b205cd0af8342be0148002fa000472c1516239023e90002393d88e342001459a10006854c28b5309ed45aa30007653d97d02e810eca04582a2d45800000be10208e00005d022a352605c002040bea4cd09a1342764001d95f0a4d021d95472fe590007d2a2c0ba93000a60d0bc8000a60e2b6302e00047000342764d0a883b32c80028b160a2cd081797ea4d45a8b000001601d997ea2d4c1d95166840008e3b27644700096405d0208e000002591a1408a180034e408a2e592044092fd02327342812311a11e0a61024bf02e71659000408a616000011c00102000342765022e779017d499d91e0b78ec9a13b2b04002885800000000000076414a9311c764d0af8052764ec9a19052c8ec9c54080026ea9302e23a312c03423dd0208e11c000eca98342000d0800582be10229811ca2c001a15300000020464ea2cd0cb25165f40028b9040a502017408eda59204516685498003b2b9cd0800000a2d7c1a15f005c470175162380017d000a2c4701751623949b279bafb90205f5268104708e
| 9, 1 => 0x8e516001499c53423c17c28b34205c002f8526810002045ce7640000005223a5f8000006844700002e0a4eca9302e001022935ce17c0008e000000002c0408a60000003b22394580000005cd0cdd000b057c01751005c471d91e0239f708e02e8114c4b2342000d08003b23c0471d9408a2d02000964000149a152605d498171600000000002ea60d0800408a2d4c02902e81149cb2342ed8ec81711c715e432e00068545a8b4080000b8005f0a2e3128b02e9ecd09d90000010227b16023847000516a2cec80011c05d4c2a3408a4c0028b5272c80b88e40823a5900040805d4588e526a4c000b0516000ec9d9000810d0a04
| 10, 0 => 0xec8003b2000001d9
| _, _ => 0
def cvAt (s i : Nat) : Nat := fld (CV s (i / 1024)) 11 (i % 1024)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
| 0 => checkCutEntry dom_208 roots_208 9 s ws hint
| 1 => checkCutEntry dom_198 roots_198 7 s ws hint
| 2 => checkCutEntry dom_209 roots_209 8 s ws hint
| 3 => checkCutEntry dom_199 roots_199 7 s ws hint
| 4 => checkCutEntry dom_210 roots_210 8 s ws hint
| 5 => checkCutEntry dom_211 roots_211 8 s ws hint
| 6 => checkCutEntry dom_204 roots_204 8 s ws hint
| 7 => checkCutEntry dom_200 roots_200 8 s ws hint
| 8 => checkCutEntry dom_179 roots_179 5 s ws hint
| 9 => checkCutEntry dom_186 roots_186 5 s ws hint
| 10 => checkCutEntry dom_187 roots_187 5 s ws hint
| 11 => checkCutEntry dom_188 roots_188 5 s ws hint
| 12 => checkCutEntry dom_202 roots_202 7 s ws hint
| 13 => checkCutEntry dom_201 roots_201 7 s ws hint
| 14 => checkCutEntry dom_207 roots_207 7 s ws hint
| 15 => checkCutEntry dom_205 roots_205 6 s ws hint
| 16 => checkCutEntry dom_65 roots_65 4 s ws hint
| 17 => checkCutEntry dom_158 roots_158 5 s ws hint
| 18 => checkCutEntry dom_206 roots_206 6 s ws hint
| 19 => checkCutEntry dom_156 roots_156 7 s ws hint
| 20 => checkCutEntry dom_203 roots_203 8 s ws hint
| 21 => checkCutEntry dom_180 roots_180 6 s ws hint
| 22 => checkCutEntry dom_175 roots_175 5 s ws hint
| 23 => checkCutEntry dom_123 roots_123 4 s ws hint
| 24 => checkCutEntry dom_185 roots_185 5 s ws hint
| 25 => checkCutEntry dom_124 roots_124 4 s ws hint
| 26 => checkCutEntry dom_61 roots_61 4 s ws hint
| 27 => checkCutEntry dom_127 roots_127 4 s ws hint
| 28 => checkCutEntry dom_128 roots_128 4 s ws hint
| 29 => checkCutEntry dom_181 roots_181 5 s ws hint
| 30 => checkCutEntry dom_182 roots_182 5 s ws hint
| 31 => checkCutEntry dom_62 roots_62 4 s ws hint
| 32 => checkCutEntry dom_90 roots_90 4 s ws hint
| 33 => checkCutEntry dom_168 roots_168 5 s ws hint
| 34 => checkCutEntry dom_99 roots_99 4 s ws hint
| 35 => checkCutEntry dom_174 roots_174 5 s ws hint
| 36 => checkCutEntry dom_176 roots_176 5 s ws hint
| 37 => checkCutEntry dom_162 roots_162 5 s ws hint
| 38 => checkCutEntry dom_117 roots_117 4 s ws hint
| 39 => checkCutEntry dom_118 roots_118 4 s ws hint
| 40 => checkCutEntry dom_183 roots_183 5 s ws hint
| 41 => checkCutEntry dom_172 roots_172 4 s ws hint
| 42 => checkCutEntry dom_157 roots_157 5 s ws hint
| 43 => checkCutEntry dom_194 roots_194 5 s ws hint
| 44 => checkCutEntry dom_195 roots_195 5 s ws hint
| 45 => checkCutEntry dom_81 roots_81 4 s ws hint
| 46 => checkCutEntry dom_166 roots_166 4 s ws hint
| 47 => checkCutEntry dom_190 roots_190 5 s ws hint
| _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let m := CM s
  if m == 0 then false else
  checkCutByIdx s ws (hintAt (cvAt s (h % m))) ||
  checkCutByIdx s ws (hintAt (cvAt s ((((h ^^^ (h >>> 16)) * 2654435761) >>> 8) % m))) ||
  checkCutByIdx s ws (hintAt (cvAt s ((((h ^^^ (h >>> 13)) * 2246822519) >>> 8) % m)))
theorem checkCutByIdx_sound {u ys hint} (hc : checkCutByIdx u ys hint = true) : ¬ RunD dom_212 goalM u ys := by
  unfold checkCutByIdx at hc; split at hc
  · exact cutOK low_208 hc
  · exact cutOK low_198 hc
  · exact cutOK low_209 hc
  · exact cutOK low_199 hc
  · exact cutOK low_210 hc
  · exact cutOK low_211 hc
  · exact cutOK low_204 hc
  · exact cutOK low_200 hc
  · exact cutOK low_179 hc
  · exact cutOK low_186 hc
  · exact cutOK low_187 hc
  · exact cutOK low_188 hc
  · exact cutOK low_202 hc
  · exact cutOK low_201 hc
  · exact cutOK low_207 hc
  · exact cutOK low_205 hc
  · exact cutOK low_65 hc
  · exact cutOK low_158 hc
  · exact cutOK low_206 hc
  · exact cutOK low_156 hc
  · exact cutOK low_203 hc
  · exact cutOK low_180 hc
  · exact cutOK low_175 hc
  · exact cutOK low_123 hc
  · exact cutOK low_185 hc
  · exact cutOK low_124 hc
  · exact cutOK low_61 hc
  · exact cutOK low_127 hc
  · exact cutOK low_128 hc
  · exact cutOK low_181 hc
  · exact cutOK low_182 hc
  · exact cutOK low_62 hc
  · exact cutOK low_90 hc
  · exact cutOK low_168 hc
  · exact cutOK low_99 hc
  · exact cutOK low_174 hc
  · exact cutOK low_176 hc
  · exact cutOK low_162 hc
  · exact cutOK low_117 hc
  · exact cutOK low_118 hc
  · exact cutOK low_183 hc
  · exact cutOK low_172 hc
  · exact cutOK low_157 hc
  · exact cutOK low_194 hc
  · exact cutOK low_195 hc
  · exact cutOK low_81 hc
  · exact cutOK low_166 hc
  · exact cutOK low_190 hc
  · contradiction
theorem cutHitH_sound {u ys} (h : cutHitH u (hk 1 ys) ys = true) : ¬ RunD dom_212 goalM u ys := by
  unfold cutHitH at h; dsimp only at h; split at h
  · contradiction
  · simp only [Bool.or_eq_true] at h
    rcases h with (h | h) | h <;> exact checkCutByIdx_sound h
def Z (s : Nat) := bar dom_212 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH id 1 pool6G cutHitH s
private abbrev Zok (s lo hi : Nat) := ∀ i, lo ≤ i → i < hi → Z s i = true
set_option maxHeartbeats 0 in
private theorem z4 : Zok 4 0 2 := span_ok (by decide +kernel : span (Z 4) 2 0 = true)
set_option maxHeartbeats 0 in
private theorem z5_0 : Zok 5 0 32 := span_ok (by decide +kernel : span (Z 5) 32 0 = true)
set_option maxHeartbeats 0 in
private theorem z5_32 : Zok 5 32 45 := span_ok (by decide +kernel : span (Z 5) 13 32 = true)
private theorem z5 : Zok 5 0 45 := (range_split z5_0 z5_32)
set_option maxHeartbeats 0 in
private theorem z6_0 : Zok 6 0 32 := span_ok (by decide +kernel : span (Z 6) 32 0 = true)
set_option maxHeartbeats 0 in
private theorem z6_32 : Zok 6 32 64 := span_ok (by decide +kernel : span (Z 6) 32 32 = true)
set_option maxHeartbeats 0 in
private theorem z6_64 : Zok 6 64 96 := span_ok (by decide +kernel : span (Z 6) 32 64 = true)
set_option maxHeartbeats 0 in
private theorem z6_96 : Zok 6 96 128 := span_ok (by decide +kernel : span (Z 6) 32 96 = true)
set_option maxHeartbeats 0 in
private theorem z6_128 : Zok 6 128 160 := span_ok (by decide +kernel : span (Z 6) 32 128 = true)
set_option maxHeartbeats 0 in
private theorem z6_160 : Zok 6 160 192 := span_ok (by decide +kernel : span (Z 6) 32 160 = true)
set_option maxHeartbeats 0 in
private theorem z6_192 : Zok 6 192 224 := span_ok (by decide +kernel : span (Z 6) 32 192 = true)
set_option maxHeartbeats 0 in
private theorem z6_224 : Zok 6 224 241 := span_ok (by decide +kernel : span (Z 6) 17 224 = true)
private theorem z6 : Zok 6 0 241 := (range_split (range_split (range_split z6_0 z6_32) (range_split z6_64 z6_96)) (range_split (range_split z6_128 z6_160) (range_split z6_192 z6_224)))
set_option maxHeartbeats 0 in
private theorem z7_0 : Zok 7 0 32 := span_ok (by decide +kernel : span (Z 7) 32 0 = true)
set_option maxHeartbeats 0 in
private theorem z7_32 : Zok 7 32 64 := span_ok (by decide +kernel : span (Z 7) 32 32 = true)
set_option maxHeartbeats 0 in
private theorem z7_64 : Zok 7 64 96 := span_ok (by decide +kernel : span (Z 7) 32 64 = true)
set_option maxHeartbeats 0 in
private theorem z7_96 : Zok 7 96 128 := span_ok (by decide +kernel : span (Z 7) 32 96 = true)
set_option maxHeartbeats 0 in
private theorem z7_128 : Zok 7 128 160 := span_ok (by decide +kernel : span (Z 7) 32 128 = true)
set_option maxHeartbeats 0 in
private theorem z7_160 : Zok 7 160 192 := span_ok (by decide +kernel : span (Z 7) 32 160 = true)
set_option maxHeartbeats 0 in
private theorem z7_192 : Zok 7 192 224 := span_ok (by decide +kernel : span (Z 7) 32 192 = true)
set_option maxHeartbeats 0 in
private theorem z7_224 : Zok 7 224 256 := span_ok (by decide +kernel : span (Z 7) 32 224 = true)
set_option maxHeartbeats 0 in
private theorem z7_256 : Zok 7 256 288 := span_ok (by decide +kernel : span (Z 7) 32 256 = true)
set_option maxHeartbeats 0 in
private theorem z7_288 : Zok 7 288 320 := span_ok (by decide +kernel : span (Z 7) 32 288 = true)
set_option maxHeartbeats 0 in
private theorem z7_320 : Zok 7 320 352 := span_ok (by decide +kernel : span (Z 7) 32 320 = true)
set_option maxHeartbeats 0 in
private theorem z7_352 : Zok 7 352 384 := span_ok (by decide +kernel : span (Z 7) 32 352 = true)
set_option maxHeartbeats 0 in
private theorem z7_384 : Zok 7 384 416 := span_ok (by decide +kernel : span (Z 7) 32 384 = true)
set_option maxHeartbeats 0 in
private theorem z7_416 : Zok 7 416 448 := span_ok (by decide +kernel : span (Z 7) 32 416 = true)
set_option maxHeartbeats 0 in
private theorem z7_448 : Zok 7 448 480 := span_ok (by decide +kernel : span (Z 7) 32 448 = true)
set_option maxHeartbeats 0 in
private theorem z7_480 : Zok 7 480 512 := span_ok (by decide +kernel : span (Z 7) 32 480 = true)
set_option maxHeartbeats 0 in
private theorem z7_512 : Zok 7 512 544 := span_ok (by decide +kernel : span (Z 7) 32 512 = true)
set_option maxHeartbeats 0 in
private theorem z7_544 : Zok 7 544 576 := span_ok (by decide +kernel : span (Z 7) 32 544 = true)
set_option maxHeartbeats 0 in
private theorem z7_576 : Zok 7 576 608 := span_ok (by decide +kernel : span (Z 7) 32 576 = true)
set_option maxHeartbeats 0 in
private theorem z7_608 : Zok 7 608 640 := span_ok (by decide +kernel : span (Z 7) 32 608 = true)
set_option maxHeartbeats 0 in
private theorem z7_640 : Zok 7 640 672 := span_ok (by decide +kernel : span (Z 7) 32 640 = true)
set_option maxHeartbeats 0 in
private theorem z7_672 : Zok 7 672 704 := span_ok (by decide +kernel : span (Z 7) 32 672 = true)
set_option maxHeartbeats 0 in
private theorem z7_704 : Zok 7 704 736 := span_ok (by decide +kernel : span (Z 7) 32 704 = true)
set_option maxHeartbeats 0 in
private theorem z7_736 : Zok 7 736 768 := span_ok (by decide +kernel : span (Z 7) 32 736 = true)
set_option maxHeartbeats 0 in
private theorem z7_768 : Zok 7 768 800 := span_ok (by decide +kernel : span (Z 7) 32 768 = true)
set_option maxHeartbeats 0 in
private theorem z7_800 : Zok 7 800 832 := span_ok (by decide +kernel : span (Z 7) 32 800 = true)
set_option maxHeartbeats 0 in
private theorem z7_832 : Zok 7 832 864 := span_ok (by decide +kernel : span (Z 7) 32 832 = true)
set_option maxHeartbeats 0 in
private theorem z7_864 : Zok 7 864 896 := span_ok (by decide +kernel : span (Z 7) 32 864 = true)
set_option maxHeartbeats 0 in
private theorem z7_896 : Zok 7 896 928 := span_ok (by decide +kernel : span (Z 7) 32 896 = true)
set_option maxHeartbeats 0 in
private theorem z7_928 : Zok 7 928 960 := span_ok (by decide +kernel : span (Z 7) 32 928 = true)
set_option maxHeartbeats 0 in
private theorem z7_960 : Zok 7 960 992 := span_ok (by decide +kernel : span (Z 7) 32 960 = true)
set_option maxHeartbeats 0 in
private theorem z7_992 : Zok 7 992 1024 := span_ok (by decide +kernel : span (Z 7) 32 992 = true)
set_option maxHeartbeats 0 in
private theorem z7_1024 : Zok 7 1024 1056 := span_ok (by decide +kernel : span (Z 7) 32 1024 = true)
set_option maxHeartbeats 0 in
private theorem z7_1056 : Zok 7 1056 1088 := span_ok (by decide +kernel : span (Z 7) 32 1056 = true)
set_option maxHeartbeats 0 in
private theorem z7_1088 : Zok 7 1088 1120 := span_ok (by decide +kernel : span (Z 7) 32 1088 = true)
set_option maxHeartbeats 0 in
private theorem z7_1120 : Zok 7 1120 1152 := span_ok (by decide +kernel : span (Z 7) 32 1120 = true)
set_option maxHeartbeats 0 in
private theorem z7_1152 : Zok 7 1152 1184 := span_ok (by decide +kernel : span (Z 7) 32 1152 = true)
set_option maxHeartbeats 0 in
private theorem z7_1184 : Zok 7 1184 1216 := span_ok (by decide +kernel : span (Z 7) 32 1184 = true)
set_option maxHeartbeats 0 in
private theorem z7_1216 : Zok 7 1216 1236 := span_ok (by decide +kernel : span (Z 7) 20 1216 = true)
private theorem z7 : Zok 7 0 1236 := (range_split (range_split (range_split (range_split (range_split z7_0 z7_32) (range_split z7_64 z7_96)) (range_split (range_split z7_128 z7_160) (range_split z7_192 (range_split z7_224 z7_256)))) (range_split (range_split (range_split z7_288 z7_320) (range_split z7_352 (range_split z7_384 z7_416))) (range_split (range_split z7_448 z7_480) (range_split z7_512 (range_split z7_544 z7_576))))) (range_split (range_split (range_split (range_split z7_608 z7_640) (range_split z7_672 (range_split z7_704 z7_736))) (range_split (range_split z7_768 z7_800) (range_split z7_832 (range_split z7_864 z7_896)))) (range_split (range_split (range_split z7_928 z7_960) (range_split z7_992 (range_split z7_1024 z7_1056))) (range_split (range_split z7_1088 z7_1120) (range_split z7_1152 (range_split z7_1184 z7_1216))))))
set_option maxHeartbeats 0 in
private theorem z8_0 : Zok 8 0 32 := span_ok (by decide +kernel : span (Z 8) 32 0 = true)
set_option maxHeartbeats 0 in
private theorem z8_32 : Zok 8 32 64 := span_ok (by decide +kernel : span (Z 8) 32 32 = true)
set_option maxHeartbeats 0 in
private theorem z8_64 : Zok 8 64 96 := span_ok (by decide +kernel : span (Z 8) 32 64 = true)
set_option maxHeartbeats 0 in
private theorem z8_96 : Zok 8 96 128 := span_ok (by decide +kernel : span (Z 8) 32 96 = true)
set_option maxHeartbeats 0 in
private theorem z8_128 : Zok 8 128 160 := span_ok (by decide +kernel : span (Z 8) 32 128 = true)
set_option maxHeartbeats 0 in
private theorem z8_160 : Zok 8 160 192 := span_ok (by decide +kernel : span (Z 8) 32 160 = true)
set_option maxHeartbeats 0 in
private theorem z8_192 : Zok 8 192 224 := span_ok (by decide +kernel : span (Z 8) 32 192 = true)
set_option maxHeartbeats 0 in
private theorem z8_224 : Zok 8 224 256 := span_ok (by decide +kernel : span (Z 8) 32 224 = true)
set_option maxHeartbeats 0 in
private theorem z8_256 : Zok 8 256 288 := span_ok (by decide +kernel : span (Z 8) 32 256 = true)
set_option maxHeartbeats 0 in
private theorem z8_288 : Zok 8 288 320 := span_ok (by decide +kernel : span (Z 8) 32 288 = true)
set_option maxHeartbeats 0 in
private theorem z8_320 : Zok 8 320 352 := span_ok (by decide +kernel : span (Z 8) 32 320 = true)
set_option maxHeartbeats 0 in
private theorem z8_352 : Zok 8 352 384 := span_ok (by decide +kernel : span (Z 8) 32 352 = true)
set_option maxHeartbeats 0 in
private theorem z8_384 : Zok 8 384 416 := span_ok (by decide +kernel : span (Z 8) 32 384 = true)
set_option maxHeartbeats 0 in
private theorem z8_416 : Zok 8 416 448 := span_ok (by decide +kernel : span (Z 8) 32 416 = true)
set_option maxHeartbeats 0 in
private theorem z8_448 : Zok 8 448 480 := span_ok (by decide +kernel : span (Z 8) 32 448 = true)
set_option maxHeartbeats 0 in
private theorem z8_480 : Zok 8 480 512 := span_ok (by decide +kernel : span (Z 8) 32 480 = true)
set_option maxHeartbeats 0 in
private theorem z8_512 : Zok 8 512 544 := span_ok (by decide +kernel : span (Z 8) 32 512 = true)
set_option maxHeartbeats 0 in
private theorem z8_544 : Zok 8 544 576 := span_ok (by decide +kernel : span (Z 8) 32 544 = true)
set_option maxHeartbeats 0 in
private theorem z8_576 : Zok 8 576 608 := span_ok (by decide +kernel : span (Z 8) 32 576 = true)
set_option maxHeartbeats 0 in
private theorem z8_608 : Zok 8 608 640 := span_ok (by decide +kernel : span (Z 8) 32 608 = true)
set_option maxHeartbeats 0 in
private theorem z8_640 : Zok 8 640 672 := span_ok (by decide +kernel : span (Z 8) 32 640 = true)
set_option maxHeartbeats 0 in
private theorem z8_672 : Zok 8 672 704 := span_ok (by decide +kernel : span (Z 8) 32 672 = true)
set_option maxHeartbeats 0 in
private theorem z8_704 : Zok 8 704 736 := span_ok (by decide +kernel : span (Z 8) 32 704 = true)
set_option maxHeartbeats 0 in
private theorem z8_736 : Zok 8 736 768 := span_ok (by decide +kernel : span (Z 8) 32 736 = true)
set_option maxHeartbeats 0 in
private theorem z8_768 : Zok 8 768 800 := span_ok (by decide +kernel : span (Z 8) 32 768 = true)
set_option maxHeartbeats 0 in
private theorem z8_800 : Zok 8 800 832 := span_ok (by decide +kernel : span (Z 8) 32 800 = true)
set_option maxHeartbeats 0 in
private theorem z8_832 : Zok 8 832 864 := span_ok (by decide +kernel : span (Z 8) 32 832 = true)
set_option maxHeartbeats 0 in
private theorem z8_864 : Zok 8 864 896 := span_ok (by decide +kernel : span (Z 8) 32 864 = true)
set_option maxHeartbeats 0 in
private theorem z8_896 : Zok 8 896 928 := span_ok (by decide +kernel : span (Z 8) 32 896 = true)
set_option maxHeartbeats 0 in
private theorem z8_928 : Zok 8 928 960 := span_ok (by decide +kernel : span (Z 8) 32 928 = true)
set_option maxHeartbeats 0 in
private theorem z8_960 : Zok 8 960 992 := span_ok (by decide +kernel : span (Z 8) 32 960 = true)
set_option maxHeartbeats 0 in
private theorem z8_992 : Zok 8 992 1024 := span_ok (by decide +kernel : span (Z 8) 32 992 = true)
set_option maxHeartbeats 0 in
private theorem z8_1024 : Zok 8 1024 1056 := span_ok (by decide +kernel : span (Z 8) 32 1024 = true)
set_option maxHeartbeats 0 in
private theorem z8_1056 : Zok 8 1056 1088 := span_ok (by decide +kernel : span (Z 8) 32 1056 = true)
set_option maxHeartbeats 0 in
private theorem z8_1088 : Zok 8 1088 1120 := span_ok (by decide +kernel : span (Z 8) 32 1088 = true)
set_option maxHeartbeats 0 in
private theorem z8_1120 : Zok 8 1120 1152 := span_ok (by decide +kernel : span (Z 8) 32 1120 = true)
set_option maxHeartbeats 0 in
private theorem z8_1152 : Zok 8 1152 1184 := span_ok (by decide +kernel : span (Z 8) 32 1152 = true)
set_option maxHeartbeats 0 in
private theorem z8_1184 : Zok 8 1184 1216 := span_ok (by decide +kernel : span (Z 8) 32 1184 = true)
set_option maxHeartbeats 0 in
private theorem z8_1216 : Zok 8 1216 1248 := span_ok (by decide +kernel : span (Z 8) 32 1216 = true)
set_option maxHeartbeats 0 in
private theorem z8_1248 : Zok 8 1248 1280 := span_ok (by decide +kernel : span (Z 8) 32 1248 = true)
set_option maxHeartbeats 0 in
private theorem z8_1280 : Zok 8 1280 1312 := span_ok (by decide +kernel : span (Z 8) 32 1280 = true)
set_option maxHeartbeats 0 in
private theorem z8_1312 : Zok 8 1312 1344 := span_ok (by decide +kernel : span (Z 8) 32 1312 = true)
set_option maxHeartbeats 0 in
private theorem z8_1344 : Zok 8 1344 1376 := span_ok (by decide +kernel : span (Z 8) 32 1344 = true)
set_option maxHeartbeats 0 in
private theorem z8_1376 : Zok 8 1376 1408 := span_ok (by decide +kernel : span (Z 8) 32 1376 = true)
set_option maxHeartbeats 0 in
private theorem z8_1408 : Zok 8 1408 1440 := span_ok (by decide +kernel : span (Z 8) 32 1408 = true)
set_option maxHeartbeats 0 in
private theorem z8_1440 : Zok 8 1440 1472 := span_ok (by decide +kernel : span (Z 8) 32 1440 = true)
set_option maxHeartbeats 0 in
private theorem z8_1472 : Zok 8 1472 1499 := span_ok (by decide +kernel : span (Z 8) 27 1472 = true)
private theorem z8 : Zok 8 0 1499 := (range_split (range_split (range_split (range_split (range_split z8_0 z8_32) (range_split z8_64 (range_split z8_96 z8_128))) (range_split (range_split z8_160 (range_split z8_192 z8_224)) (range_split z8_256 (range_split z8_288 z8_320)))) (range_split (range_split (range_split z8_352 (range_split z8_384 z8_416)) (range_split z8_448 (range_split z8_480 z8_512))) (range_split (range_split z8_544 (range_split z8_576 z8_608)) (range_split z8_640 (range_split z8_672 z8_704))))) (range_split (range_split (range_split (range_split z8_736 (range_split z8_768 z8_800)) (range_split z8_832 (range_split z8_864 z8_896))) (range_split (range_split z8_928 (range_split z8_960 z8_992)) (range_split z8_1024 (range_split z8_1056 z8_1088)))) (range_split (range_split (range_split z8_1120 (range_split z8_1152 z8_1184)) (range_split z8_1216 (range_split z8_1248 z8_1280))) (range_split (range_split z8_1312 (range_split z8_1344 z8_1376)) (range_split z8_1408 (range_split z8_1440 z8_1472))))))
set_option maxHeartbeats 0 in
private theorem z9_0 : Zok 9 0 32 := span_ok (by decide +kernel : span (Z 9) 32 0 = true)
set_option maxHeartbeats 0 in
private theorem z9_32 : Zok 9 32 64 := span_ok (by decide +kernel : span (Z 9) 32 32 = true)
set_option maxHeartbeats 0 in
private theorem z9_64 : Zok 9 64 96 := span_ok (by decide +kernel : span (Z 9) 32 64 = true)
set_option maxHeartbeats 0 in
private theorem z9_96 : Zok 9 96 128 := span_ok (by decide +kernel : span (Z 9) 32 96 = true)
set_option maxHeartbeats 0 in
private theorem z9_128 : Zok 9 128 160 := span_ok (by decide +kernel : span (Z 9) 32 128 = true)
set_option maxHeartbeats 0 in
private theorem z9_160 : Zok 9 160 192 := span_ok (by decide +kernel : span (Z 9) 32 160 = true)
set_option maxHeartbeats 0 in
private theorem z9_192 : Zok 9 192 224 := span_ok (by decide +kernel : span (Z 9) 32 192 = true)
set_option maxHeartbeats 0 in
private theorem z9_224 : Zok 9 224 256 := span_ok (by decide +kernel : span (Z 9) 32 224 = true)
set_option maxHeartbeats 0 in
private theorem z9_256 : Zok 9 256 288 := span_ok (by decide +kernel : span (Z 9) 32 256 = true)
set_option maxHeartbeats 0 in
private theorem z9_288 : Zok 9 288 320 := span_ok (by decide +kernel : span (Z 9) 32 288 = true)
set_option maxHeartbeats 0 in
private theorem z9_320 : Zok 9 320 352 := span_ok (by decide +kernel : span (Z 9) 32 320 = true)
set_option maxHeartbeats 0 in
private theorem z9_352 : Zok 9 352 384 := span_ok (by decide +kernel : span (Z 9) 32 352 = true)
set_option maxHeartbeats 0 in
private theorem z9_384 : Zok 9 384 409 := span_ok (by decide +kernel : span (Z 9) 25 384 = true)
private theorem z9 : Zok 9 0 409 := (range_split (range_split (range_split z9_0 (range_split z9_32 z9_64)) (range_split z9_96 (range_split z9_128 z9_160))) (range_split (range_split z9_192 (range_split z9_224 z9_256)) (range_split (range_split z9_288 z9_320) (range_split z9_352 z9_384))))
set_option maxHeartbeats 0 in
private theorem z10_0 : Zok 10 0 32 := span_ok (by decide +kernel : span (Z 10) 32 0 = true)
set_option maxHeartbeats 0 in
private theorem z10_32 : Zok 10 32 37 := span_ok (by decide +kernel : span (Z 10) 5 32 = true)
private theorem z10 : Zok 10 0 37 := (range_split z10_0 z10_32)
set_option maxHeartbeats 0 in
private theorem z11 : Zok 11 0 1 := span_ok (by decide +kernel : span (Z 11) 1 0 = true)
theorem checked (s : Nat) (hs : s ≤ 11) : ∀ i < NN s, Z s i = true := by
  interval_cases s
  · exact fun _ h => by simp [NN] at h
  · exact fun _ h => by simp [NN] at h
  · exact fun _ h => by simp [NN] at h
  · exact fun _ h => by simp [NN] at h
  · exact fun i h => z4 i (Nat.zero_le i) h
  · exact fun i h => z5 i (Nat.zero_le i) h
  · exact fun i h => z6 i (Nat.zero_le i) h
  · exact fun i h => z7 i (Nat.zero_le i) h
  · exact fun i h => z8 i (Nat.zero_le i) h
  · exact fun i h => z9 i (Nat.zero_le i) h
  · exact fun i h => z10 i (Nat.zero_le i) h
  · exact fun i h => z11 i (Nat.zero_le i) h
def RootG (s : Nat) : Bool :=
  scr dom_212 goalM s pool6G xsM || cutHitH s (hk 1 xsM) xsM || found SS NN idx s xsM
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 7 5 = true := by decide +kernel
theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel
theorem noRunFull : ∀ s ≤ 11, RunD dom_212 goalM s xsM → False :=
  noRunFull_of_bar 6 pairsG (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) cutHitH_sound checked (by decide +kernel) rootChecked
theorem noCircuit : Lower dom_212 roots_212 goal_212 12 :=
  lower_of_noRunFull pairsG (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) proper_failG noRunFull (by omega)
end S_212
theorem low_212 : Lower dom_212 roots_212 goal_212 12 := S_212.noCircuit
def dom_full := dom_212
def roots_full := roots_212
def goal_full := goal_212
theorem low_full : Lower dom_full roots_full goal_full 12 := low_212
def pt6 (r : Nat) : Fin 6 → Bool := fun i => r.testBit i.val
theorem roots_full_bits : ∀ r : Fin 64, roots_full.map (·.testBit r.val) = List.ofFn (pt6 r.val) := by decide +kernel
theorem dom_full_lt : ∀ r : Fin 64, dom_full.testBit r.val = true := by decide +kernel
theorem lower_to_circuit6 (f : (Fin 6 → Bool) → Bool) (T lb : Nat)
    (hT : ∀ r : Fin 64, T.testBit r.val = f (pt6 r.val))
    (hncT : ¬ IsConst dom_full T)
    (hlow : Lower dom_full roots_full T lb) :
    ∀ t : ℕ, HasCircuitSize 6 f t → lb ≤ t := by
  rintro t ⟨C, hfan, hsz, hev⟩
  have hsup0 : ∀ v ∈ roots_full, Avail mask256 roots_full v := fun v hv => Or.inr ⟨v, hv, rfl⟩
  obtain ⟨p, bank, hp, hr, hsup⟩ := execN_reach C.gates roots_full hfan 0 roots_full roots_full rfl hsup0
  set out := (execN C.gates roots_full).getD C.output 0
  have hout : out &&& dom_full = T &&& dom_full := by
    apply Nat.eq_of_testBit_eq; intro r
    rw [Nat.testBit_and, Nat.testBit_and]
    by_cases hlt : r < 64
    · rw [dom_full_lt ⟨r, hlt⟩, Bool.and_true, Bool.and_true]
      have h1 := execN_bit C.gates roots_full r (by omega) (fun g hg => (hfan g hg).1)
      have h2 := congrArg (fun l => l.getD C.output false) h1
      rw [roots_full_bits ⟨r, hlt⟩] at h2
      have hgd : ((execN C.gates roots_full).map (·.testBit r)).getD C.output false =
          out.testBit r := by
        simp only [out, List.getD_eq_getElem?_getD, List.getElem?_map]
        cases (execN C.gates roots_full)[C.output]? with | none => simp | some v => rfl
      rw [hgd] at h2
      exact h2.trans ((hev (pt6 r)).trans (hT ⟨r, hlt⟩).symm)
    · have hd : dom_full.testBit r = false := by
        apply Nat.testBit_lt_two_pow
        have h64 : dom_full < 2 ^ 64 := by decide
        exact lt_of_lt_of_le h64 (Nat.pow_le_pow_right (by omega) (by omega))
      rw [hd, Bool.and_false, Bool.and_false]
  have hav_out : Avail mask256 bank out := by
    by_cases hi : C.output < (execN C.gates roots_full).length
    · exact hsup _ (getD_mem hi)
    · rw [show out = 0 from List.getD_eq_default _ _ (by omega)]; exact Or.inl (Or.inl (by simp))
  have hd63 : dom_full &&& mask256 = dom_full := by decide
  have hm256 : mask256 &&& mask256 = mask256 := by decide
  have houtm : (out &&& mask256) &&& dom_full = T &&& dom_full := by
    rw [Nat.and_assoc, Nat.and_comm mask256 dom_full, hd63, hout]
  have hnc_m : ¬ IsConst dom_full (out &&& mask256) := fun hc => hncT (by rcases hc with h0 | h1; exact Or.inl (houtm.symm.trans h0); exact Or.inr (houtm.symm.trans h1))
  have hnc_256 : ¬ IsConst mask256 out := fun hc => hnc_m (by
    rcases hc with h0 | h1
    · exact Or.inl (by rw [h0]; simp)
    · exact Or.inr (by rw [h1, Nat.and_comm, hd63]))
  obtain ⟨s, ws, hs, _, hws, hrun⟩ := reach_to_run hm256 hnc_256 hr hav_out
  have hws63 : ∀ w ∈ ws, Avail dom_full roots_full w := fun w hw => by
    obtain ⟨u, hu, rfl⟩ := List.mem_map.1 (hws w hw)
    exact Or.inr ⟨u, hu, by rw [Nat.and_assoc, Nat.and_comm mask256 dom_full, hd63]⟩
  obtain ⟨q, next, hq, hav_q, hqp⟩ := contraction hd63 hd63 hnc_m hrun (show NatReach dom_full roots_full 0 roots_full from rfl) hws63
  have hL := hlow q next hq (avail_of_eq houtm hav_q)
  show lb ≤ t
  have : C.gates.length ≤ t := hsz
  omega
def wit : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨PEqualNP.CircuitLowerBounds.GateOp.and, [3, 4]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [1, 6]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [6, 1]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [5, 7]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [4, 5]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [3, 10]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [7, 2]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [0, 12]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [11, 13]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [9, 2]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [8, 14]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [16, 15]⟩], 17⟩
theorem upper : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18368187167364655104 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 12 :=
  ⟨wit, by simp [wit, PEqualNP.MetaComplexity.FanInTwo], by decide, by decide +kernel⟩
theorem hT6 : ∀ r : Fin 64, goal_full.testBit r.val = (18368187167364655104 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex (pt6 r.val)) := by decide +kernel
theorem lower : ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18368187167364655104 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 12 ≤ t :=
  lower_to_circuit6 (fun x : Fin 6 → Bool => (18368187167364655104 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) goal_full 12 hT6 (by unfold IsConst; decide) low_full
end PEqualNP.Outside.V_meta_79364__k12_aux
theorem PEqualNP.Outside.V_meta_79364__k12 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18368187167364655104 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 12 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18368187167364655104 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 12 ≤ t) :=
  ⟨PEqualNP.Outside.V_meta_79364__k12_aux.upper, PEqualNP.Outside.V_meta_79364__k12_aux.lower⟩
