import PEqualNP.Defs
import PEqualNP.Library.LRAT.LinkN2

namespace PEqualNP.Outside.V_meta_108582__k10_aux

namespace Whirlybird108582Mono





section Live

variable {α : Type} [DecidableEq α]

def build (ops : α → α → Finset α) (goal : α) : ℕ → Finset α → Prop
  | 0, available => goal ∈ available
  | k + 1, available => build ops goal k available ∨
    ∃ a ∈ available, ∃ b ∈ available, a ≠ b ∧
      ∃ z ∈ ops a b, build ops goal k (insert z available)

def live (ops : α → α → Finset α) (goal : α) : ℕ → Finset α → Prop
  | 0, s => s = {goal}
  | k + 1, s => live ops goal k s ∨
    ∃ a ∈ s, ∃ b ∈ s, a ≠ b ∧ ∃ z ∈ ops a b, z ∉ s ∧
      ∃ rest : Finset α, s = insert a (insert b rest) ∧ live ops goal k (insert z rest)

theorem compress {ops : α → α → Finset α} {goal : α} {k : ℕ} {available : Finset α}
    (h : build ops goal k available) : ∃ s ⊆ available, live ops goal k s := by
  induction k generalizing available with
  | zero =>
    exact ⟨{goal}, Finset.singleton_subset_iff.mpr h, rfl⟩
  | succ k ih =>
    rcases h with skip | ⟨a, ha, b, hb, hab, z, hz, tail⟩
    · obtain ⟨s, hs, hrun⟩ := ih skip
      exact ⟨s, hs, Or.inl hrun⟩
    · obtain ⟨t, ht, hrun⟩ := ih tail
      by_cases sub : t ⊆ available
      · exact ⟨t, sub, Or.inl hrun⟩
      · have hzmem : z ∈ t := by
          by_contra hn
          apply sub
          intro u hu
          rcases Finset.mem_insert.mp (ht hu) with rfl | ok
          · exact False.elim (hn hu)
          · exact ok
        have hzout : z ∉ available := by
          intro hh
          exact sub ((Finset.insert_eq_of_mem hh) ▸ ht)
        let rest := t.erase z
        have hrest : rest ⊆ available := by
          intro u hu
          have hu' := Finset.mem_erase.mp hu
          exact (Finset.mem_insert.mp (ht hu'.2)).resolve_left hu'.1
        let s := insert a (insert b rest)
        have hs : s ⊆ available := Finset.insert_subset ha (Finset.insert_subset hb hrest)
        refine ⟨s, hs, Or.inr ⟨a, by simp [s], b, by simp [s], hab, z, hz,
          fun h => hzout (hs h), rest, rfl, ?_⟩⟩
        simpa [rest, Finset.insert_erase hzmem] using hrun

theorem live_card {ops : α → α → Finset α} {goal : α} {k : ℕ} {s : Finset α}
    (h : live ops goal k s) : s.card ≤ k + 1 := by
  induction k generalizing s with
  | zero => change s = {goal} at h; simp [h]
  | succ k ih =>
    rcases h with skip | ⟨a, ha, b, hb, hab, z, hz, hout, rest, rfl, tail⟩
    · exact (ih skip).trans (by omega)
    · have hzrest : z ∉ rest := fun hm => hout (by simp [hm])
      have htail := ih tail
      rw [Finset.card_insert_of_notMem hzrest] at htail
      have h₁ := Finset.card_insert_le a (insert b rest)
      have h₂ := Finset.card_insert_le b rest
      omega

theorem live_separates {ops : α → α → Finset α} {goal : α} (D : α → Prop)
    (hd : D goal) (hops : ∀ a b, ∀ z ∈ ops a b, D z → D a ∨ D b)
    {k : ℕ} {s : Finset α} (h : live ops goal k s) : ∃ w ∈ s, D w := by
  induction k generalizing s with
  | zero => change s = {goal} at h; exact ⟨goal, by simp [h], hd⟩
  | succ k ih =>
    rcases h with skip | ⟨a, ha, b, hb, hab, z, hz, hout, rest, rfl, tail⟩
    · exact ih skip
    · obtain ⟨w, hw, hD⟩ := ih tail
      rcases Finset.mem_insert.mp hw with rfl | hw
      · rcases hops a b w hz hD with h | h
        · exact ⟨a, ha, h⟩
        · exact ⟨b, hb, h⟩
      · exact ⟨w, by simp [hw], hD⟩

theorem first_live {ops : α → α → Finset α} {goal : α} {k : ℕ} {s : Finset α}
    (h : live ops goal (k + 1) s) :
    s = {goal} ∨
    ∃ a ∈ s, ∃ b ∈ s, a ≠ b ∧ ∃ z ∈ ops a b, z ∉ s ∧
      ∃ rest : Finset α, s = insert a (insert b rest) ∧ live ops goal k (insert z rest) := by
  induction k with
  | zero => exact h
  | succ k ih =>
    rcases h with skip | step
    · rcases ih skip with done | ⟨a, ha, b, hb, hab, z, hz, hn, r, hs, tail⟩
      · exact .inl done
      · exact .inr ⟨a, ha, b, hb, hab, z, hz, hn, r, hs, Or.inl tail⟩
    · exact .inr step

end Live





abbrev W := BitVec 80
def ops (x y : W) : List W := [x &&& y, x ||| y]

def sep (x : W) : BitVec 40 := x.setWidth 40 &&& ~~~((x >>> 40).setWidth 40)
def cuts (ws : List W) : BitVec 40 := ws.foldr (fun w v => sep w ||| v) 0
def target : W := (0 : BitVec 40) ++ (-1 : BitVec 40)

abbrev basicOps (a b : W) : Finset W := (ops a b).toFinset

def differs (i : Fin 40) (w : W) : Prop :=
  w.getLsbD i.val = true ∧ w.getLsbD (40 + i.val) = false

theorem ops_differs (i : Fin 40) (a b : W) (z : W) (hz : z ∈ basicOps a b)
    (hd : differs i z) : differs i a ∨ differs i b := by
  simp only [basicOps, ops, List.mem_toFinset, List.mem_cons, List.not_mem_nil, or_false] at hz
  unfold differs at hd ⊢
  rcases hz with rfl | rfl
  · simp only [BitVec.getLsbD_and, Bool.and_eq_true, Bool.and_eq_false_iff] at hd
    obtain ⟨⟨ha, hb⟩, hf⟩ := hd
    rcases hf with hf | hf
    · exact .inl ⟨ha, hf⟩
    · exact .inr ⟨hb, hf⟩
  · simp only [BitVec.getLsbD_or, Bool.or_eq_true, Bool.or_eq_false_iff] at hd
    obtain ⟨ht, hfa, hfb⟩ := hd
    rcases ht with ht | ht
    · exact .inl ⟨ht, hfa⟩
    · exact .inr ⟨ht, hfb⟩

theorem sep_spec (a : W) (i : Fin 40) : (sep a).getLsbD i.val = true ↔ differs i a := by
  have hi : i.val < 40 := i.isLt
  simp [sep, differs, hi, Nat.add_comm]

theorem cuts_spec (ws : List W) (i : Fin 40) :
    (cuts ws).getLsbD i.val = true ↔ ∃ w ∈ ws, differs i w := by
  induction ws with
  | nil => simp [cuts]
  | cons a rest ih =>
    change (sep a ||| cuts rest).getLsbD i.val = true ↔ _
    rw [BitVec.getLsbD_or, Bool.or_eq_true, ih, sep_spec]
    simp

theorem cuts_full {g : W} (hg : g = target) {k : ℕ} {ws : List W}
    (h : live basicOps g k ws.toFinset) : cuts ws = -1 := by
  have hd : ∀ i, differs i g := by subst hg; unfold differs; decide +kernel
  apply BitVec.eq_of_getElem_eq
  intro j hj
  have hw := live_separates (differs ⟨j, hj⟩) (hd ⟨j,hj⟩) (ops_differs ⟨j, hj⟩) h
  have hbit := (cuts_spec ws ⟨j, hj⟩).mpr (by simpa using hw)
  change (cuts ws)[j] = (BitVec.allOnes 40)[j]
  rw [BitVec.getElem_allOnes]
  simpa only [BitVec.getLsbD_eq_getElem hj] using hbit

theorem ops_swap (a b : W) : basicOps a b = basicOps b a := by
  ext z
  simp only [basicOps, ops, List.mem_toFinset, List.mem_cons, List.not_mem_nil, or_false]
  rw [BitVec.and_comm a b, BitVec.or_comm a b]

def keepChoices (a b : W) (r : List W) : List (List W) := [r, a :: r, b :: r, a :: b :: r]

theorem recover_kept {ws r : List W} {a b : W} {needed : Finset W}
    (hp : ws.Perm (a :: b :: r)) (hn : ws.Nodup)
    (hs : ws.toFinset = insert a (insert b needed)) :
    ∃ kept ∈ keepChoices a b r, kept.Nodup ∧ kept.toFinset = needed := by
  have habr := hp.nodup_iff.mp hn
  have hbase : ws.toFinset = insert a (insert b r.toFinset) := by
    ext v
    simp [hp.mem_iff]
  have henne : ∀ v, v ∈ r ↔ v ∈ needed ∧ v ≠ a ∧ v ≠ b := by
    intro v
    have he : (v ∈ insert a (insert b r.toFinset)) ↔ v ∈ insert a (insert b needed) := by
      rw [← hbase, ← hs]
    simp only [Finset.mem_insert, List.mem_toFinset] at he
    simp only [List.nodup_cons, List.mem_cons, not_or] at habr
    grind
  by_cases ha : a ∈ needed <;> by_cases hb : b ∈ needed
  · refine ⟨a :: b :: r, by simp [keepChoices], habr, ?_⟩
    ext v; simp [henne]; grind
  · refine ⟨a :: r, by simp [keepChoices], ?_, ?_⟩
    · simp_all [List.nodup_cons]
    · ext v; simp [henne]; grind
  · refine ⟨b :: r, by simp [keepChoices], (List.nodup_cons.mp habr).2, ?_⟩
    ext v; simp [henne]; grind
  · refine ⟨r, by simp [keepChoices], (List.nodup_cons.mp (List.nodup_cons.mp habr).2).2, ?_⟩
    ext v; simp [henne]; grind

theorem singleton_list {goal : W} {ws : List W} (hn : ws.Nodup) (hs : ws.toFinset = {goal}) : ws = [goal] := by
  have hc := List.toFinset_card_of_nodup hn
  rw [hs] at hc
  cases ws with
  | nil => simp at hc
  | cons w ws =>
    cases ws with
    | nil => simpa using hs
    | cons => simp at hc





noncomputable section Fast

def M60 : ℕ := 1099511627775
def P60 : ℕ := 1099511627776

def nsep (x : ℕ) : ℕ :=
  Nat.land (Nat.mod x P60) (Nat.sub M60 (Nat.mod (Nat.shiftRight x 40) P60))

def ncuts (ws : List ℕ) : ℕ :=
  List.rec (motive := fun _ => ℕ) 0 (fun w _ ih => Nat.lor (nsep w) ih) ws

def len (ws : List ℕ) : ℕ :=
  List.rec (motive := fun _ => ℕ) 0 (fun _ _ ih => Nat.succ ih) ws

def nisGoal (ws : List ℕ) : Bool :=
  List.rec (motive := fun _ => Bool) false
    (fun w t _ => List.rec (motive := fun _ => Bool)
      (Nat.beq w M60) (fun _ _ _ => false) t) ws


def frc (w : ℕ) (k : ℕ → Bool) : Bool :=
  Nat.rec (motive := fun _ => Bool) (k Nat.zero) (fun m _ => k (Nat.succ m)) w


def revK (xs : List ℕ) (acc : List ℕ) (k : List ℕ → Bool) : Bool :=
  List.rec (motive := fun _ => List ℕ → Bool) (fun acc => k acc) (fun x _ ih acc => ih (x :: acc))
    xs acc


def insK (w : ℕ) (l : List ℕ) (k : List ℕ → Bool) : Bool :=
  List.rec (motive := fun _ => (List ℕ → Bool) → Bool) (fun k => k [w])
    (fun x xs ih k => Bool.rec (ih (fun l2 => k (x :: l2))) (k (w :: x :: xs)) (Nat.ble w x)) l k

def call (next : List ℕ → Bool) (c : List ℕ) : Bool := Bool.rec false true (next c)

def orB (x y : Bool) : Bool := Bool.rec y true x


def one0 (next : List ℕ → Bool) (base : ℕ) (pre mid post : List ℕ) (w : ℕ) : Bool :=
  Bool.rec false
    (frc w (fun w2 => revK mid post (fun m => revK pre m (fun r =>
      insK w2 r (fun c => call next c)))))
    (Nat.beq (Nat.lor (nsep w) base) M60)

def pair0 (next : List ℕ → Bool) (a b _sa _sb base : ℕ) (pre mid post : List ℕ) : Bool :=
  orB (one0 next base pre mid post (Nat.land a b))
    (one0 next base pre mid post (Nat.lor a b))


def oneG (next : List ℕ → Bool) (extra a b sa sb base : ℕ) (pre mid post : List ℕ) (w : ℕ) :
    Bool :=
  frc w (fun w2 => revK mid post (fun m => revK pre m (fun r =>
    orB (Bool.rec false (insK w2 r (fun c => call next c))
      (Nat.beq (Nat.lor (nsep w2) base) M60))
    (orB (Bool.rec false (insK a r (fun r1 => insK w2 r1 (fun c => call next c)))
      (Nat.beq (Nat.lor (Nat.lor (nsep w2) base) sa) M60))
    (orB (Bool.rec false (insK b r (fun r1 => insK w2 r1 (fun c => call next c)))
      (Nat.beq (Nat.lor (Nat.lor (nsep w2) base) sb) M60))
      (Bool.rec false
        (insK b r (fun r1 => insK a r1 (fun r2 => insK w2 r2 (fun c => call next c))))
        (Nat.ble 2 extra)))))))

def pairG (next : List ℕ → Bool) (extra a b sa sb base : ℕ) (pre mid post : List ℕ) : Bool :=
  orB (oneG next extra a b sa sb base pre mid post (Nat.land a b))
    (oneG next extra a b sa sb base pre mid post (Nat.lor a b))


def innerAux (P : ℕ → ℕ → ℕ → ℕ → ℕ → List ℕ → List ℕ → List ℕ → Bool) (a sa : ℕ)
    (pre : List ℕ) (preCut : ℕ) (rest mid : List ℕ) (midCut : ℕ) : Bool :=
  List.rec (motive := fun _ => List ℕ → ℕ → Bool) (fun _ _ => false)
    (fun b post ih mid midCut =>
      Bool.rec (ih (b :: mid) (Nat.lor midCut (nsep b))) true
        (P a b sa (nsep b) (Nat.lor (Nat.lor preCut midCut) (ncuts post)) pre mid post))
    rest mid midCut


def outerAux (P : ℕ → ℕ → ℕ → ℕ → ℕ → List ℕ → List ℕ → List ℕ → Bool) (ws pre : List ℕ)
    (preCut : ℕ) : Bool :=
  List.rec (motive := fun _ => List ℕ → ℕ → Bool) (fun _ _ => false)
    (fun a rest ih pre preCut =>
      Bool.rec (ih (a :: pre) (Nat.lor preCut (nsep a))) true
        (innerAux P a (nsep a) pre preCut rest [] 0))
    ws pre preCut

def stepF (k1 : ℕ) (next : List ℕ → Bool) (ws : List ℕ) : Bool :=
  Bool.rec
    (Bool.rec (outerAux (pairG next (Nat.sub (Nat.succ (Nat.succ k1)) (len ws))) ws [] 0)
      (outerAux (pair0 next) ws [] 0) (Nat.beq (len ws) (Nat.succ (Nat.succ k1))))
    true (nisGoal ws)

def nopt (k : ℕ) (ws : List ℕ) : Bool :=
  Nat.rec (motive := fun _ => List ℕ → Bool) (fun ws => nisGoal ws)
    (fun k1 ih ws => stepF k1 ih ws) k ws


def ins (w : ℕ) : List ℕ → List ℕ
  | [] => [w]
  | x :: xs => if Nat.ble w x = true then w :: x :: xs else x :: ins w xs

def cutR (l : List ℕ) : ℕ := l.foldr (fun x c => Nat.lor c (nsep x)) 0

def baseOf (pre mid post : List ℕ) : ℕ := Nat.lor (Nat.lor (cutR pre) (cutR mid)) (ncuts post)

def rOf (pre mid post : List ℕ) : List ℕ := pre.reverse ++ (mid.reverse ++ post)

def opsN (a b : ℕ) : List ℕ :=
  [Nat.land a b, Nat.lor a b]

abbrev Split := List ℕ × ℕ × List ℕ × ℕ × List ℕ

def innerS (pre : List ℕ) (a : ℕ) : List ℕ → List ℕ → List Split
  | [], _ => []
  | b :: post, mid => (pre, a, mid, b, post) :: innerS pre a post (b :: mid)

def outerS : List ℕ → List ℕ → List Split
  | [], _ => []
  | a :: rest, pre => innerS pre a rest [] ++ outerS rest (a :: pre)

def kids0 (base : ℕ) (r : List ℕ) (w : ℕ) : List (List ℕ) :=
  if Nat.beq (Nat.lor (nsep w) base) M60 = true then [ins w r] else []

def kidsG (extra a b sa sb base : ℕ) (r : List ℕ) (w : ℕ) : List (List ℕ) :=
  (if Nat.beq (Nat.lor (nsep w) base) M60 = true then [ins w r] else []) ++
  ((if Nat.beq (Nat.lor (Nat.lor (nsep w) base) sa) M60 = true then [ins w (ins a r)] else []) ++
  ((if Nat.beq (Nat.lor (Nat.lor (nsep w) base) sb) M60 = true then [ins w (ins b r)] else []) ++
   (if Nat.ble 2 extra = true then [ins w (ins a (ins b r))] else [])))

def kidsPair0 (t : Split) : List (List ℕ) :=
  (opsN t.2.1 t.2.2.2.1).flatMap (kids0 (baseOf t.1 t.2.2.1 t.2.2.2.2) (rOf t.1 t.2.2.1 t.2.2.2.2))

def kidsPairG (extra : ℕ) (t : Split) : List (List ℕ) :=
  (opsN t.2.1 t.2.2.2.1).flatMap
    (kidsG extra t.2.1 t.2.2.2.1 (nsep t.2.1) (nsep t.2.2.2.1) (baseOf t.1 t.2.2.1 t.2.2.2.2)
      (rOf t.1 t.2.2.1 t.2.2.2.2))

def kidsL (k1 : ℕ) (ws : List ℕ) : List (List ℕ) :=
  if Nat.beq (len ws) (Nat.succ (Nat.succ k1)) = true then (outerS ws []).flatMap kidsPair0
  else (outerS ws []).flatMap (kidsPairG (Nat.sub (Nat.succ (Nat.succ k1)) (len ws)))

theorem brec {α : Type} (f t : α) (c : Bool) :
    (Bool.rec (motive := fun _ => α) f t c) = if c = true then t else f := by
  cases c <;> rfl

theorem frc_eq (w : ℕ) (k : ℕ → Bool) : frc w k = k w := by
  cases w <;> rfl

theorem revK_eq (xs : List ℕ) : ∀ (acc : List ℕ) (k : List ℕ → Bool),
    revK xs acc k = k (xs.reverse ++ acc) := by
  induction xs with
  | nil => intro acc k; rfl
  | cons x xs ih =>
    intro acc k
    have e : revK (x :: xs) acc k = revK xs (x :: acc) k := rfl
    rw [e, ih]
    simp

theorem insK_eq (w : ℕ) (l : List ℕ) : ∀ k : List ℕ → Bool, insK w l k = k (ins w l) := by
  induction l with
  | nil => intro k; rfl
  | cons x xs ih =>
    intro k
    have e : insK w (x :: xs) k =
        Bool.rec (insK w xs (fun l2 => k (x :: l2))) (k (w :: x :: xs)) (Nat.ble w x) := rfl
    rw [e, brec, ih]
    by_cases h : Nat.ble w x = true <;> simp [ins, h]

theorem call_eq (next : List ℕ → Bool) (c : List ℕ) : call next c = next c := by
  unfold call
  cases next c <;> rfl

theorem orB_eq (x y : Bool) : orB x y = (x || y) := by
  cases x <;> rfl

theorem one0_eq (next : List ℕ → Bool) (base : ℕ) (pre mid post : List ℕ) (w : ℕ) :
    one0 next base pre mid post w = (kids0 base (rOf pre mid post) w).any next := by
  unfold one0 kids0 rOf
  rw [brec]
  generalize Nat.beq (Nat.lor (nsep w) base) M60 = c
  cases c <;> simp [frc_eq, revK_eq, insK_eq, call_eq]

theorem oneG_eq (next : List ℕ → Bool) (extra a b sa sb base : ℕ) (pre mid post : List ℕ)
    (w : ℕ) :
    oneG next extra a b sa sb base pre mid post w =
      (kidsG extra a b sa sb base (rOf pre mid post) w).any next := by
  unfold oneG kidsG rOf
  simp only [frc_eq, revK_eq, insK_eq, call_eq, orB_eq, brec, List.any_append]
  generalize Nat.beq (Nat.lor (nsep w) base) M60 = c1
  generalize Nat.beq (Nat.lor (Nat.lor (nsep w) base) sa) M60 = c2
  generalize Nat.beq (Nat.lor (Nat.lor (nsep w) base) sb) M60 = c3
  generalize Nat.ble 2 extra = c4
  cases c1 <;> cases c2 <;> cases c3 <;> cases c4 <;> simp

theorem pair0_eq (next : List ℕ → Bool) (a b sa sb base : ℕ) (pre mid post : List ℕ) :
    pair0 next a b sa sb base pre mid post =
      ((opsN a b).flatMap (kids0 base (rOf pre mid post))).any next := by
  unfold pair0 opsN
  simp only [orB_eq, one0_eq, List.flatMap_cons, List.flatMap_nil, List.any_append,
    List.any_nil, Bool.or_false]

theorem pairG_eq (next : List ℕ → Bool) (extra a b sa sb base : ℕ) (pre mid post : List ℕ) :
    pairG next extra a b sa sb base pre mid post =
      ((opsN a b).flatMap (kidsG extra a b sa sb base (rOf pre mid post))).any next := by
  unfold pairG opsN
  simp only [orB_eq, oneG_eq, List.flatMap_cons, List.flatMap_nil, List.any_append,
    List.any_nil, Bool.or_false]

def HP (P : ℕ → ℕ → ℕ → ℕ → ℕ → List ℕ → List ℕ → List ℕ → Bool) (t : Split) : Bool :=
  P t.2.1 t.2.2.2.1 (nsep t.2.1) (nsep t.2.2.2.1) (baseOf t.1 t.2.2.1 t.2.2.2.2)
    t.1 t.2.2.1 t.2.2.2.2

theorem innerAux_eq (P : ℕ → ℕ → ℕ → ℕ → ℕ → List ℕ → List ℕ → List ℕ → Bool) (a : ℕ)
    (pre : List ℕ) : ∀ rest mid : List ℕ,
    innerAux P a (nsep a) pre (cutR pre) rest mid (cutR mid) =
      (innerS pre a rest mid).any (HP P) := by
  intro rest
  induction rest with
  | nil => intro mid; rfl
  | cons b post ih =>
    intro mid
    have e : innerAux P a (nsep a) pre (cutR pre) (b :: post) mid (cutR mid) =
        Bool.rec (innerAux P a (nsep a) pre (cutR pre) post (b :: mid)
            (Nat.lor (cutR mid) (nsep b)))
          true (P a b (nsep a) (nsep b) (Nat.lor (Nat.lor (cutR pre) (cutR mid)) (ncuts post))
            pre mid post) := rfl
    have c : Nat.lor (cutR mid) (nsep b) = cutR (b :: mid) := rfl
    rw [e, brec, c, ih]
    simp only [innerS, List.any_cons, HP, baseOf]
    cases P a b (nsep a) (nsep b) (Nat.lor (Nat.lor (cutR pre) (cutR mid)) (ncuts post))
      pre mid post <;> simp

theorem outerAux_eq (P : ℕ → ℕ → ℕ → ℕ → ℕ → List ℕ → List ℕ → List ℕ → Bool) :
    ∀ ws pre : List ℕ, outerAux P ws pre (cutR pre) = (outerS ws pre).any (HP P) := by
  intro ws
  induction ws with
  | nil => intro pre; rfl
  | cons a rest ih =>
    intro pre
    have e : outerAux P (a :: rest) pre (cutR pre) =
        Bool.rec (outerAux P rest (a :: pre) (Nat.lor (cutR pre) (nsep a))) true
          (innerAux P a (nsep a) pre (cutR pre) rest [] 0) := rfl
    have c : Nat.lor (cutR pre) (nsep a) = cutR (a :: pre) := rfl
    have z : (0 : ℕ) = cutR [] := rfl
    rw [e, brec, c, ih, z, innerAux_eq]
    simp only [outerS, List.any_append]
    cases (innerS pre a rest []).any (HP P) <;> simp

theorem HP_pair0 (next : List ℕ → Bool) :
    HP (pair0 next) = fun t => (kidsPair0 t).any next := by
  funext t
  simp only [HP, pair0_eq, kidsPair0]

theorem HP_pairG (next : List ℕ → Bool) (extra : ℕ) :
    HP (pairG next extra) = fun t => (kidsPairG extra t).any next := by
  funext t
  simp only [HP, pairG_eq, kidsPairG]

theorem stepF_eq (k1 : ℕ) (next : List ℕ → Bool) (ws : List ℕ) :
    stepF k1 next ws = (nisGoal ws || (kidsL k1 ws).any next) := by
  have z : (0 : ℕ) = cutR [] := rfl
  unfold stepF kidsL
  rw [brec, brec, z, outerAux_eq, outerAux_eq, HP_pair0, HP_pairG]
  cases nisGoal ws
  · cases Nat.beq (len ws) (Nat.succ (Nat.succ k1)) <;> simp [List.any_flatMap]
  · simp

theorem nopt_zero (ws : List ℕ) : nopt 0 ws = nisGoal ws := rfl

theorem nopt_succ (k : ℕ) (ws : List ℕ) :
    nopt (k + 1) ws = (nisGoal ws || (kidsL k ws).any (nopt k)) := by
  rw [← stepF_eq]
  rfl

end Fast



noncomputable section Bridge

theorem beq_of_eq {a b : ℕ} (h : a = b) : Nat.beq a b = true := h ▸ Nat.beq_refl a

theorem negOne60 : (-1 : BitVec 40).toNat = M60 := by decide

theorem nsep_toNat (w : W) : nsep w.toNat = (sep w).toNat := by
  simp only [nsep, sep, BitVec.toNat_and, BitVec.toNat_not, BitVec.toNat_setWidth,
    BitVec.toNat_ushiftRight]
  rfl

theorem ncuts_cons (w : ℕ) (ws : List ℕ) : ncuts (w :: ws) = Nat.lor (nsep w) (ncuts ws) := rfl

theorem cuts_cons (a : W) (l : List W) : cuts (a :: l) = sep a ||| cuts l := rfl

theorem ncuts_map (l : List W) : ncuts (l.map BitVec.toNat) = (cuts l).toNat := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    rw [List.map_cons, ncuts_cons, cuts_cons, BitVec.toNat_or, ih, nsep_toNat]
    rfl

theorem ncuts_append (l1 l2 : List ℕ) : ncuts (l1 ++ l2) = Nat.lor (ncuts l1) (ncuts l2) := by
  induction l1 with
  | nil =>
    have e : ncuts ([] : List ℕ) = 0 := rfl
    rw [List.nil_append, e]
    exact (Nat.zero_or _).symm
  | cons a l ih =>
    rw [List.cons_append, ncuts_cons, ih, ncuts_cons]
    exact (Nat.or_assoc _ _ _).symm

theorem cutR_eq (l : List ℕ) : cutR l = ncuts l := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    have e : cutR (a :: l) = Nat.lor (cutR l) (nsep a) := rfl
    rw [e, ih, ncuts_cons]
    exact Nat.or_comm _ _

theorem ncuts_reverse (l : List ℕ) : ncuts l.reverse = ncuts l := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    have e1 : ncuts [a] = nsep a ||| 0 := rfl
    have e2 : ncuts (a :: l) = nsep a ||| ncuts l := rfl
    rw [List.reverse_cons, ncuts_append, ih, e1, e2]
    change (ncuts l ||| (nsep a ||| 0)) = (nsep a ||| ncuts l)
    rw [Nat.or_zero, Nat.or_comm]

theorem baseOf_map (xs ys zs : List W) :
    baseOf (xs.map BitVec.toNat).reverse (ys.map BitVec.toNat).reverse (zs.map BitVec.toNat) =
      (cuts (xs ++ (ys ++ zs))).toNat := by
  rw [← ncuts_map, List.map_append, List.map_append, ncuts_append, ncuts_append]
  unfold baseOf
  rw [cutR_eq, cutR_eq, ncuts_reverse, ncuts_reverse]
  exact Nat.or_assoc _ _ _

theorem opsN_map (a b : W) : opsN a.toNat b.toNat = (ops a b).map BitVec.toNat := by
  simp only [opsN, ops, List.map_cons, List.map_nil, BitVec.toNat_and, BitVec.toNat_or]
  rfl

theorem len_eq (l : List ℕ) : len l = l.length := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    have e : len (a :: l) = Nat.succ (len l) := rfl
    rw [e, ih]
    rfl

def insW (w : W) : List W → List W
  | [] => [w]
  | x :: xs => if Nat.ble w.toNat x.toNat = true then w :: x :: xs else x :: insW w xs

theorem insW_map (w : W) (l : List W) :
    (insW w l).map BitVec.toNat = ins w.toNat (l.map BitVec.toNat) := by
  induction l with
  | nil => rfl
  | cons x xs ih =>
    simp only [insW, ins, List.map_cons]
    split_ifs
    · rfl
    · rw [List.map_cons, ih]

theorem insW_perm (w : W) (l : List W) : (insW w l).Perm (w :: l) := by
  induction l with
  | nil => exact .refl _
  | cons x xs ih =>
    simp only [insW]
    split_ifs
    · exact .refl _
    · exact (ih.cons x).trans (.swap _ _ _)

theorem mem_innerS (pre : List ℕ) (a b : ℕ) (zs : List ℕ) : ∀ ys mid : List ℕ,
    (pre, a, ys.reverse ++ mid, b, zs) ∈ innerS pre a (ys ++ b :: zs) mid := by
  intro ys
  induction ys with
  | nil => intro mid; simp [innerS]
  | cons y ys ih =>
    intro mid
    simp only [List.cons_append, innerS, List.reverse_cons, List.append_assoc]
    exact List.mem_cons_of_mem _ (ih (y :: mid))

theorem mem_outerS (a b : ℕ) (ys zs : List ℕ) : ∀ xs pre : List ℕ,
    (xs.reverse ++ pre, a, ys.reverse, b, zs) ∈ outerS (xs ++ a :: (ys ++ b :: zs)) pre := by
  intro xs
  induction xs with
  | nil =>
    intro pre
    simp only [List.nil_append, List.reverse_nil, outerS]
    exact List.mem_append_left _ (by simpa using mem_innerS pre a b zs ys [])
  | cons x xs ih =>
    intro pre
    simp only [List.cons_append, outerS, List.reverse_cons, List.append_assoc]
    exact List.mem_append_right _ (ih (x :: pre))

theorem split_two {α : Type} {a b : α} {l : List α} (ha : a ∈ l) (hb : b ∈ l) (hne : a ≠ b) :
    (∃ xs ys zs, l = xs ++ a :: (ys ++ b :: zs)) ∨ (∃ xs ys zs, l = xs ++ b :: (ys ++ a :: zs)) := by
  obtain ⟨s, t, rfl⟩ := List.append_of_mem ha
  rcases List.mem_append.mp hb with h | h
  · obtain ⟨s1, s2, rfl⟩ := List.append_of_mem h
    exact .inr ⟨s1, s2, t, by simp⟩
  · rcases List.mem_cons.mp h with h | h
    · exact absurd h.symm hne
    · obtain ⟨t1, t2, rfl⟩ := List.append_of_mem h
      exact .inl ⟨s, t1, t2, rfl⟩

theorem nisGoal_goal {g : W} (hg : g = target) : nisGoal [g.toNat] = true := by
  subst hg
  decide +kernel

theorem mem_kids0 {base w : ℕ} {r : List ℕ} (h : Nat.beq (Nat.lor (nsep w) base) M60 = true) :
    ins w r ∈ kids0 base r w := by
  unfold kids0
  rw [ite_eq_left_of_eq_true _ _ (eq_true h)]
  exact List.mem_singleton.mpr rfl

theorem mem_kidsG1 {extra a b sa sb base w : ℕ} {r : List ℕ}
    (h : Nat.beq (Nat.lor (nsep w) base) M60 = true) :
    ins w r ∈ kidsG extra a b sa sb base r w := by
  unfold kidsG
  refine List.mem_append_left _ ?_
  rw [ite_eq_left_of_eq_true _ _ (eq_true h)]
  exact List.mem_singleton.mpr rfl

theorem mem_kidsG2 {extra a b sa sb base w : ℕ} {r : List ℕ}
    (h : Nat.beq (Nat.lor (Nat.lor (nsep w) base) sa) M60 = true) :
    ins w (ins a r) ∈ kidsG extra a b sa sb base r w := by
  unfold kidsG
  refine List.mem_append_right _ (List.mem_append_left _ ?_)
  rw [ite_eq_left_of_eq_true _ _ (eq_true h)]
  exact List.mem_singleton.mpr rfl

theorem mem_kidsG3 {extra a b sa sb base w : ℕ} {r : List ℕ}
    (h : Nat.beq (Nat.lor (Nat.lor (nsep w) base) sb) M60 = true) :
    ins w (ins b r) ∈ kidsG extra a b sa sb base r w := by
  unfold kidsG
  refine List.mem_append_right _ (List.mem_append_right _ (List.mem_append_left _ ?_))
  rw [ite_eq_left_of_eq_true _ _ (eq_true h)]
  exact List.mem_singleton.mpr rfl

theorem mem_kidsG4 {extra a b sa sb base w : ℕ} {r : List ℕ} (h : Nat.ble 2 extra = true) :
    ins w (ins a (ins b r)) ∈ kidsG extra a b sa sb base r w := by
  unfold kidsG
  refine List.mem_append_right _ (List.mem_append_right _ (List.mem_append_right _ ?_))
  rw [ite_eq_left_of_eq_true _ _ (eq_true h)]
  exact List.mem_singleton.mpr rfl

theorem mem_kidsL {k : ℕ} {wsN : List ℕ} {t : Split} {w : ℕ} {c : List ℕ}
    (ht : t ∈ outerS wsN []) (hw : w ∈ opsN t.2.1 t.2.2.2.1)
    (h0 : Nat.beq (len wsN) (Nat.succ (Nat.succ k)) = true →
      c ∈ kids0 (baseOf t.1 t.2.2.1 t.2.2.2.2) (rOf t.1 t.2.2.1 t.2.2.2.2) w)
    (hG : ¬ Nat.beq (len wsN) (Nat.succ (Nat.succ k)) = true →
      c ∈ kidsG (Nat.sub (Nat.succ (Nat.succ k)) (len wsN)) t.2.1 t.2.2.2.1 (nsep t.2.1)
        (nsep t.2.2.2.1) (baseOf t.1 t.2.2.1 t.2.2.2.2) (rOf t.1 t.2.2.1 t.2.2.2.2) w) :
    c ∈ kidsL k wsN := by
  unfold kidsL
  split_ifs with hd
  · exact List.mem_flatMap.mpr ⟨t, ht, List.mem_flatMap.mpr ⟨w, hw, h0 hd⟩⟩
  · exact List.mem_flatMap.mpr ⟨t, ht, List.mem_flatMap.mpr ⟨w, hw, hG hd⟩⟩

theorem guard1 {z : W} {r : List W} (h : cuts (z :: r) = -1) :
    Nat.beq (Nat.lor (nsep z.toNat) (cuts r).toNat) M60 = true := by
  rw [cuts_cons] at h
  have e := congrArg BitVec.toNat h
  rw [BitVec.toNat_or, ← nsep_toNat, negOne60] at e
  exact beq_of_eq e

theorem guard2 {z a : W} {r : List W} (h : cuts (z :: a :: r) = -1) :
    Nat.beq (Nat.lor (Nat.lor (nsep z.toNat) (cuts r).toNat) (nsep a.toNat)) M60 = true := by
  rw [cuts_cons, cuts_cons] at h
  have e := congrArg BitVec.toNat h
  rw [BitVec.toNat_or, BitVec.toNat_or, ← nsep_toNat, ← nsep_toNat, negOne60] at e
  refine beq_of_eq (Eq.trans ?_ e)
  change (nsep z.toNat ||| (cuts r).toNat ||| nsep a.toNat) =
    (nsep z.toNat ||| (nsep a.toNat ||| (cuts r).toNat))
  rw [Nat.or_assoc, Nat.or_comm (cuts r).toNat]

theorem child_of_split {g : W} (hg : g = target) {k : ℕ} {ws xs ys zs : List W}
    {a b z : W} {needed : Finset W} (hn : ws.Nodup)
    (hsplit : ws = xs ++ a :: (ys ++ b :: zs)) (hz : z ∈ basicOps a b) (hout : z ∉ ws.toFinset)
    (hs : ws.toFinset = insert a (insert b needed))
    (tail : live basicOps g k (insert z needed)) :
    ∃ cW : List W, cW.Nodup ∧ cW.length ≤ k + 1 ∧ live basicOps g k cW.toFinset ∧
      cW.map BitVec.toNat ∈ kidsL k (ws.map BitVec.toNat) := by
  have p1 : (xs ++ a :: (ys ++ b :: zs)).Perm (a :: (xs ++ (ys ++ b :: zs))) := List.perm_middle
  have p2 : (xs ++ (ys ++ b :: zs)).Perm (b :: (xs ++ (ys ++ zs))) := by
    rw [← List.append_assoc, ← List.append_assoc]
    exact List.perm_middle
  have perm : ws.Perm (a :: b :: (xs ++ (ys ++ zs))) := hsplit ▸ p1.trans (p2.cons a)
  obtain ⟨kept, hk, hnk, hfin⟩ := recover_kept perm hn hs
  have hznew : z ∉ kept := by
    intro hu
    apply hout
    rw [hs]
    exact Finset.mem_insert_of_mem
      (Finset.mem_insert_of_mem (hfin ▸ (List.mem_toFinset.mpr hu)))
  have hnd : (z :: kept).Nodup := List.nodup_cons.mpr ⟨hznew, hnk⟩
  have hl2 : live basicOps g k (z :: kept).toFinset := by
    simpa [hfin] using tail
  have hc := live_card hl2
  rw [List.toFinset_card_of_nodup hnd, List.length_cons] at hc
  have hcut := cuts_full hg hl2
  have hlen2 := perm.length_eq
  simp only [List.length_cons] at hlen2
  have hmap : ws.map BitVec.toNat = xs.map BitVec.toNat ++
      a.toNat :: (ys.map BitVec.toNat ++ b.toNat :: zs.map BitVec.toNat) := by
    rw [hsplit]
    simp
  have ht := mem_outerS a.toNat b.toNat (ys.map BitVec.toNat) (zs.map BitVec.toNat)
    (xs.map BitVec.toNat) []
  rw [List.append_nil, ← hmap] at ht
  have hzN : z.toNat ∈ opsN a.toNat b.toNat := by
    rw [opsN_map]
    exact List.mem_map_of_mem (List.mem_toFinset.mp hz)
  have hr : rOf (xs.map BitVec.toNat).reverse (ys.map BitVec.toNat).reverse
      (zs.map BitVec.toNat) = (xs ++ (ys ++ zs)).map BitVec.toNat := by
    simp [rOf]
  have hbase := baseOf_map xs ys zs
  have hlenN : len (ws.map BitVec.toNat) = ws.length := by
    rw [len_eq, List.length_map]
  have live_of (cW : List W) (hp : cW.Perm (z :: kept)) :
      cW.Nodup ∧ cW.length ≤ k + 1 ∧ live basicOps g k cW.toFinset := by
    refine ⟨hp.nodup_iff.mpr hnd, ?_, ?_⟩
    · rw [hp.length_eq, List.length_cons]
      exact hc
    · have e : cW.toFinset = (z :: kept).toFinset := List.toFinset_eq_of_perm _ _ hp
      rw [e]
      exact hl2
  simp only [keepChoices, List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl
  · refine ⟨insW z (xs ++ (ys ++ zs)), (live_of _ (insW_perm _ _)).1, (live_of _ (insW_perm _ _)).2.1,
      (live_of _ (insW_perm _ _)).2.2, ?_⟩
    rw [insW_map]
    refine mem_kidsL ht hzN ?_ ?_
    · intro _
      simp only [hr, hbase]
      exact mem_kids0 (guard1 hcut)
    · intro _
      simp only [hr, hbase]
      exact mem_kidsG1 (guard1 hcut)
  · have hp : (insW z (insW a (xs ++ (ys ++ zs)))).Perm (z :: a :: (xs ++ (ys ++ zs))) :=
      (insW_perm _ _).trans ((insW_perm _ _).cons z)
    refine ⟨_, (live_of _ hp).1, (live_of _ hp).2.1, (live_of _ hp).2.2, ?_⟩
    rw [insW_map, insW_map]
    refine mem_kidsL ht hzN ?_ ?_
    · intro hd
      exfalso
      rw [hlenN] at hd
      have := Nat.eq_of_beq_eq_true hd
      simp only [List.length_cons] at hc
      omega
    · intro _
      simp only [hr, hbase]
      exact mem_kidsG2 (guard2 hcut)
  · have hp : (insW z (insW b (xs ++ (ys ++ zs)))).Perm (z :: b :: (xs ++ (ys ++ zs))) :=
      (insW_perm _ _).trans ((insW_perm _ _).cons z)
    refine ⟨_, (live_of _ hp).1, (live_of _ hp).2.1, (live_of _ hp).2.2, ?_⟩
    rw [insW_map, insW_map]
    refine mem_kidsL ht hzN ?_ ?_
    · intro hd
      exfalso
      rw [hlenN] at hd
      have := Nat.eq_of_beq_eq_true hd
      simp only [List.length_cons] at hc
      omega
    · intro _
      simp only [hr, hbase]
      exact mem_kidsG3 (guard2 hcut)
  · have hp : (insW z (insW a (insW b (xs ++ (ys ++ zs))))).Perm
        (z :: a :: b :: (xs ++ (ys ++ zs))) :=
      (insW_perm _ _).trans (((insW_perm _ _).trans ((insW_perm _ _).cons a)).cons z)
    refine ⟨_, (live_of _ hp).1, (live_of _ hp).2.1, (live_of _ hp).2.2, ?_⟩
    rw [insW_map, insW_map, insW_map]
    simp only [List.length_cons] at hc
    refine mem_kidsL ht hzN ?_ ?_
    · intro hd
      exfalso
      rw [hlenN] at hd
      have := Nat.eq_of_beq_eq_true hd
      omega
    · intro _
      simp only [hr]
      refine mem_kidsG4 ?_
      rw [hlenN]
      apply Nat.ble_eq_true_of_le
      change 2 ≤ k + 2 - ws.length
      omega

theorem child_exists {g : W} (hg : g = target) {k : ℕ} {ws : List W}
    (hn : ws.Nodup) (hl : live basicOps g (k + 1) ws.toFinset) :
    ws = [g] ∨ ∃ cW : List W, cW.Nodup ∧ cW.length ≤ k + 1 ∧ live basicOps g k cW.toFinset ∧
      cW.map BitVec.toNat ∈ kidsL k (ws.map BitVec.toNat) := by
  rcases first_live hl with done | ⟨a, ha, b, hb, hab, z, hz, hout, needed, hs, tail⟩
  · exact .inl (singleton_list hn done)
  · right
    rcases split_two (List.mem_toFinset.mp ha) (List.mem_toFinset.mp hb) hab with
      ⟨xs, ys, zs, e⟩ | ⟨xs, ys, zs, e⟩
    · exact child_of_split hg hn e hz hout hs tail
    · exact child_of_split hg hn e (ops_swap a b ▸ hz) hout
        (by rw [hs, Finset.insert_comm]) tail

theorem nopt_complete {g : W} (hg : g = target) : ∀ (k : ℕ) (ws : List W),
    ws.Nodup → live basicOps g k ws.toFinset → nopt k (ws.map BitVec.toNat) = true := by
  intro k
  induction k with
  | zero =>
    intro ws hn h
    have e := singleton_list hn h
    rw [e]
    exact nisGoal_goal hg
  | succ k ih =>
    intro ws hn hl
    rw [nopt_succ]
    rcases child_exists hg hn hl with e | ⟨cW, hcn, _, hcl, hmem⟩
    · rw [e]
      have := nisGoal_goal hg
      simp only [List.map_cons, List.map_nil, this, Bool.true_or]
    · have := ih cW hcn hcl
      rw [Bool.or_eq_true]
      exact .inr (List.any_eq_true.mpr ⟨_, hmem, this⟩)


def rootsN (n : ℕ) (insN : List ℕ) : List (List ℕ) :=
  insN.sublists.filter (fun ws => Nat.ble ws.length (n + 1) && Nat.beq (ncuts ws) M60)

def allKids (m : ℕ) (insN : List ℕ) : List (List ℕ) := (rootsN (m + 1) insN).flatMap (kidsL m)

def isort (l : List ℕ) : List ℕ := l.foldr ins []


def sortK (l : List ℕ) (k : List ℕ → Bool) : Bool :=
  List.rec (motive := fun _ => (List ℕ → Bool) → Bool) (fun k => k [])
    (fun x _ ih k => ih (fun s => frc x (fun x2 => insK x2 s k))) l k

theorem sortK_eq (l : List ℕ) : ∀ k : List ℕ → Bool, sortK l k = k (isort l) := by
  induction l with
  | nil => intro k; rfl
  | cons x xs ih =>
    intro k
    have e : sortK (x :: xs) k = sortK xs (fun s => frc x (fun x2 => insK x2 s k)) := rfl
    rw [e, ih, frc_eq, insK_eq]
    rfl

def isortW (l : List W) : List W := l.foldr insW []

theorem isortW_map (l : List W) :
    (isortW l).map BitVec.toNat = isort (l.map BitVec.toNat) := by
  induction l with
  | nil => rfl
  | cons x xs ih =>
    have e1 : isortW (x :: xs) = insW x (isortW xs) := rfl
    have e2 : isort (x.toNat :: xs.map BitVec.toNat) =
        ins x.toNat (isort (xs.map BitVec.toNat)) := rfl
    rw [List.map_cons, e1, e2, insW_map, ih]

theorem isortW_perm (l : List W) : (isortW l).Perm l := by
  induction l with
  | nil => exact .refl _
  | cons x xs ih => exact (insW_perm x (isortW xs)).trans (ih.cons x)


def dead (m : ℕ) (c : List ℕ) : Bool := sortK c (fun c2 => Bool.rec true false (nopt m c2))

theorem dead_eq (m : ℕ) (c : List ℕ) : dead m c = !nopt m (isort c) := by
  unfold dead
  rw [sortK_eq, brec]
  cases nopt m (isort c) <;> rfl

theorem refute (m : ℕ) (inputs : List W) (hnd : inputs.Nodup)
    (h0 : (rootsN (m + 1) (inputs.map BitVec.toNat)).all (fun ws => !nisGoal ws) = true)
    (hk : (allKids m (inputs.map BitVec.toNat)).all (dead m) = true) :
    ∀ t, t = target → build basicOps t (m + 1) inputs.toFinset → False := by
  intro g hg hb
  classical
  obtain ⟨s, hs, hl⟩ := compress hb
  let ws := inputs.filter (· ∈ s)
  have eq : ws.toFinset = s := by
    ext w
    simp only [ws, List.mem_toFinset, List.mem_filter, decide_eq_true_eq, and_iff_right_iff_imp]
    exact fun hw => List.mem_toFinset.mp (hs hw)
  have hnd2 : ws.Nodup := hnd.filter _
  have hl2 : live basicOps g (m + 1) ws.toFinset := eq.symm ▸ hl
  have sz := live_card hl2
  rw [List.toFinset_card_of_nodup hnd2] at sz
  have hroot : ws.map BitVec.toNat ∈ rootsN (m + 1) (inputs.map BitVec.toNat) := by
    unfold rootsN
    refine List.mem_filter.mpr ⟨List.mem_sublists.mpr ((List.filter_sublist).map _), ?_⟩
    rw [Bool.and_eq_true]
    refine ⟨?_, ?_⟩
    · apply Nat.ble_eq_true_of_le
      rw [List.length_map]
      exact sz
    · rw [ncuts_map, cuts_full hg hl2, negOne60]
      exact Nat.beq_refl _
  rcases child_exists hg hnd2 hl2 with e | ⟨cW, hcn, _, hcl, hmem⟩
  · have h1 := List.all_eq_true.mp h0 _ hroot
    rw [e] at h1
    have h2 := nisGoal_goal hg
    simp only [List.map_cons, List.map_nil, h2] at h1
    exact absurd h1 (by decide)
  · have hd := List.all_eq_true.mp hk _ (List.mem_flatMap.mpr ⟨_, hroot, hmem⟩)
    have hp := isortW_perm cW
    have e : (isortW cW).toFinset = cW.toFinset := List.toFinset_eq_of_perm _ _ hp
    have run := nopt_complete hg m (isortW cW) (hp.nodup_iff.mpr hcn) (e ▸ hcl)
    rw [isortW_map] at run
    rw [dead_eq, run] at hd
    exact absurd hd (by decide)

theorem all_chunk {α : Type} (p : α → Bool) (l : List α) (i n : ℕ)
    (h1 : ((l.drop i).take n).all p = true) (h2 : (l.drop (i + n)).all p = true) :
    (l.drop i).all p = true := by
  have e : (l.drop i).take n ++ l.drop (i + n) = l.drop i := by
    rw [← List.drop_drop]
    exact List.take_append_drop n (l.drop i)
  rw [← e, List.all_append, h1, h2]
  rfl

theorem all_first {α : Type} (p : α → Bool) (l : List α) (n : ℕ)
    (h1 : (l.take n).all p = true) (h2 : (l.drop n).all p = true) : l.all p = true := by
  have e : l.take n ++ l.drop n = l := List.take_append_drop n l
  rw [← e, List.all_append, h1, h2]
  rfl

theorem all_next {α : Type} (p : α → Bool) (l : List α) (i n j : ℕ) (hj : i + n = j)
    (h1 : ((l.drop i).take n).all p = true) (h2 : (l.drop j).all p = true) :
    (l.drop i).all p = true := by
  subst hj
  exact all_chunk p l i n h1 h2

end Bridge



open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

def holds (av : Finset W) (z : W) : Prop :=
  z = 0 ∨ z = BitVec.allOnes 80 ∨ z ∈ av

theorem holds_insert {av : Finset W} {z a : W} (h : holds av z) : holds (insert a av) z := by
  rcases h with h | h | h
  · exact .inl h
  · exact .inr (.inl h)
  · exact .inr (.inr (Finset.mem_insert_of_mem h))

def reachable (av : Finset W) (z : W) : Prop :=
  holds av z ∨ ∃ a ∈ av, ∃ b ∈ av, a ≠ b ∧ ∃ w ∈ basicOps a b, holds (insert w av) z

theorem or_all (x : W) : x ||| BitVec.allOnes 80 = BitVec.allOnes 80 := by
  apply BitVec.eq_of_getElem_eq
  intro i hi
  rw [BitVec.getElem_or, BitVec.getElem_allOnes, Bool.or_true]

theorem all_or (x : W) : BitVec.allOnes 80 ||| x = BitVec.allOnes 80 := by
  apply BitVec.eq_of_getElem_eq
  intro i hi
  rw [BitVec.getElem_or, BitVec.getElem_allOnes, Bool.true_or]

theorem and_reach {av : Finset W} {x y : W} (hx : holds av x) (hy : holds av y) :
    reachable av (x &&& y) := by
  rcases hx with rfl | rfl | ha
  · rw [show (0 : W) &&& y = 0 from BitVec.zero_and]
    exact .inl (.inl rfl)
  · rw [BitVec.allOnes_and]
    exact .inl hy
  rcases hy with rfl | rfl | hb
  · rw [show x &&& (0 : W) = 0 from BitVec.and_zero]
    exact .inl (.inl rfl)
  · rw [BitVec.and_allOnes]
    exact .inl (.inr (.inr ha))
  by_cases h : x = y
  · subst h
    rw [BitVec.and_self]
    exact .inl (.inr (.inr ha))
  · exact .inr ⟨x, ha, y, hb, h, x &&& y, by simp [basicOps, ops],
      .inr (.inr (Finset.mem_insert_self _ _))⟩

theorem or_reach {av : Finset W} {x y : W} (hx : holds av x) (hy : holds av y) :
    reachable av (x ||| y) := by
  rcases hx with rfl | rfl | ha
  · rw [show (0 : W) ||| y = y from BitVec.zero_or]
    exact .inl hy
  · rw [all_or]
    exact .inl (.inr (.inl rfl))
  rcases hy with rfl | rfl | hb
  · rw [show x ||| (0 : W) = x from BitVec.or_zero]
    exact .inl (.inr (.inr ha))
  · rw [or_all]
    exact .inl (.inr (.inl rfl))
  by_cases h : x = y
  · subst h
    rw [BitVec.or_self]
    exact .inl (.inr (.inr ha))
  · exact .inr ⟨x, ha, y, hb, h, x ||| y, by simp [basicOps, ops],
      .inr (.inr (Finset.mem_insert_self _ _))⟩

def bit (k : Fin 80) (z : W) : Bool := z[k.val]

def step (w : List Bool) (g : Gate) : List Bool :=
  w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)]

theorem read_bit (w : List W) (i : ℕ) (k : Fin 80) :
    (w.map (bit k)).getD i false = bit k (w.getD i 0) := by
  by_cases h : i < w.length
  · simp [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_eq_getElem h]
  · simp [List.getD_eq_getElem?_getD, List.getElem?_map,
      List.getElem?_eq_none (Nat.le_of_not_gt h), bit]

theorem bit_zero (k : Fin 80) : (0 : W)[k.val] = false := by
  change (0#80)[k.val] = false
  simp

theorem bit_ones (k : Fin 80) : (BitVec.allOnes 80)[k.val] = true := by
  rw [BitVec.getElem_allOnes]

def legal (g : Gate) : Prop := (g.op = .and ∨ g.op = .or) ∧ g.inputs.length ≤ 2

def action (w : List W) (g : Gate) : W := match g.op with
  | .and => (g.inputs.map fun i => w.getD i 0).foldr (· &&& ·) (BitVec.allOnes 80)
  | .or => (g.inputs.map fun i => w.getD i 0).foldr (· ||| ·) 0
  | _ => 0

set_option maxRecDepth 5000 in
theorem action_spec (w : List W) (g : Gate) (hg : legal g) (k : Fin 80) :
    step (w.map (bit k)) g = (w ++ [action w g]).map (bit k) := by
  obtain ⟨op, args⟩ := g
  obtain ⟨hop, cap⟩ := hg
  change op = .and ∨ op = .or at hop
  change args.length ≤ 2 at cap
  rcases args with _ | ⟨i, _ | ⟨j, _ | ⟨u, tail⟩⟩⟩ <;> simp at cap
  all_goals rcases hop with rfl | rfl <;>
    simp only [step, List.map_cons, List.map_nil, read_bit, List.map_append] <;>
    simp only [action, GateOp.eval, List.foldr_cons, List.foldr_nil, List.all_cons, List.all_nil,
      List.any_cons, List.any_nil, List.map_cons, List.map_nil, id_eq, Bool.and_true,
      Bool.or_false, bit, BitVec.getElem_and, BitVec.getElem_or, bit_zero k, bit_ones k]

theorem available_read {av : Finset W} {w : List W} (hw : ∀ u ∈ w, holds av u) (i : ℕ) :
    holds av (w.getD i 0) := by
  by_cases h : i < w.length
  · exact hw _ (by simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h])
  · rw [List.getD_eq_default _ _ (Nat.le_of_not_gt h)]
    exact .inl rfl

set_option maxRecDepth 5000 in
theorem gate_reach (w : List W) (av : Finset W) (hw : ∀ u ∈ w, holds av u)
    (g : Gate) (hg : legal g) : reachable av (action w g) := by
  obtain ⟨op, args⟩ := g
  obtain ⟨hop, cap⟩ := hg
  change op = .and ∨ op = .or at hop
  change args.length ≤ 2 at cap
  rcases args with _ | ⟨i, _ | ⟨j, _ | ⟨u, tail⟩⟩⟩ <;> simp at cap
  all_goals rcases hop with rfl | rfl <;> simp only [action, List.map_nil, List.map_cons,
    List.foldr_nil, List.foldr_cons,
    show ∀ x : W, x ||| (0 : W) = x from fun x => BitVec.or_zero,
    show ∀ x : W, x &&& BitVec.allOnes 80 = x from fun x => BitVec.and_allOnes]
  all_goals first
    | exact .inl (.inl rfl)
    | exact .inl (.inr (.inl rfl))
    | exact .inl (available_read hw _)
    | exact and_reach (available_read hw _) (available_read hw _)
    | exact or_reach (available_read hw _) (available_read hw _)

set_option maxRecDepth 4000 in
theorem compile (gs : List Gate) (out : ℕ) (hg : ∀ g ∈ gs, legal g)
    (w : List W) (av : Finset W) (hw : ∀ u ∈ w, holds av u)
    (he : ∀ k, (gs.foldl step (w.map (bit k))).getD out false = bit k target) :
    build basicOps target gs.length av := by
  induction gs generalizing w av with
  | nil =>
    have hv : w.getD out 0 = target := by
      apply BitVec.eq_of_getElem_eq
      intro i hi
      simpa only [List.foldl_nil, read_bit, bit] using he ⟨i, hi⟩
    have h := hv ▸ available_read hw out
    rcases h with zero | ones | mem
    · exact False.elim ((by decide : target ≠ 0) zero)
    · exact False.elim ((by decide : target ≠ BitVec.allOnes 80) ones)
    · exact mem
  | cons g gs ih =>
    let z := action w g
    have stepOK := action_spec w g (hg g (by simp))
    have nextEval : ∀ k, (gs.foldl step ((w ++ [z]).map (bit k))).getD out false =
        bit k target := by
      intro k
      simpa only [List.foldl_cons, stepOK] using he k
    have tail := ih (fun t ht => hg t (by simp [ht])) (w ++ [z])
    have cont (A : Finset W) (hold : ∀ u ∈ w, holds A u) (new : holds A z) :=
      tail A (by
        intro u hu
        rcases List.mem_append.mp hu with hu | hu
        · exact hold u hu
        · exact (List.mem_singleton.mp hu) ▸ new) nextEval
    change build basicOps target (gs.length + 1) av
    rcases gate_reach w av hw g (hg g (by simp)) with existing | ⟨a, ha, b, hb, ne, new, op, rep⟩
    · exact Or.inl (cont av hw existing)
    · exact Or.inr ⟨a, ha, b, hb, ne, new, op,
        cont (insert new av) (fun u hu => holds_insert (hw u hu)) rep⟩


def inputs : List W := [896944962939070396203008, 428973677928446646255647, 116992821252922257966048, 194988035421538082620415, 38997607084340694514688, 857947355855828138622975, 935942570024477315268608]

def sampleRows : List ℕ := [42, 42, 42, 42, 42, 44, 44, 44, 44, 44, 48, 48, 48, 48, 48, 67, 67, 67, 67, 67, 68, 68, 68, 68, 68, 72, 72, 72, 72, 72, 80, 80, 80, 80, 80, 98, 98, 98, 98, 98, 31, 39, 41, 66, 97, 31, 39, 41, 66, 97, 31, 39, 41, 66, 97, 31, 39, 41, 66, 97, 31, 39, 41, 66, 97, 31, 39, 41, 66, 97, 31, 39, 41, 66, 97, 31, 39, 41, 66, 97]
def sample (k : Fin 80) (i : Fin 7) : Bool := (sampleRows.getD k.val 0).testBit i.val

def table (x : Fin 7 → Bool) : Bool := (340282366683253975791454381737122988032 : ℕ).testBit (tableIndex x)

set_option maxRecDepth 4096 in
theorem sample_inputs : ∀ k : Fin 80, inputs.map (bit k) = List.ofFn (sample k) := by decide

set_option maxRecDepth 4096 in
theorem sample_target : ∀ k : Fin 80, table (sample k) = bit k target := by decide


theorem noMonoCap (s : ℕ) (impossible : build basicOps target s inputs.toFinset → False)
    (C : Circuit) (hmono : ∀ g ∈ C.gates, legal g) (hsize : C.size ≤ s)
    (hev : ∀ x : Fin 7 → Bool, C.eval (List.ofFn x) = table x) : False := by
  have he : ∀ k : Fin 80,
      (C.gates.foldl step (inputs.map (bit k))).getD C.output false = bit k target := by
    intro k
    have h := hev (sample k)
    rw [← sample_inputs k, sample_target k] at h
    exact h
  have run := compile C.gates C.output hmono inputs inputs.toFinset
    (fun u hu => .inr (.inr (List.mem_toFinset.mpr hu))) he
  have lift : ∀ {a b : ℕ}, a ≤ b → build basicOps target a inputs.toFinset →
      build basicOps target b inputs.toFinset := by
    intro a b h hr
    induction h with
    | refl => exact hr
    | step _ ih => exact Or.inl ih
  exact impossible (lift hsize run)

set_option maxRecDepth 32000 in
theorem roots_ok :
    (rootsN 8 (inputs.map BitVec.toNat)).all (fun ws => !nisGoal ws) = true := by decide

end Whirlybird108582Mono


namespace Whirlybird108582Mono
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
abbrev roots9 := allKids 8 (inputs.map BitVec.toNat)
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem check9_0 : (((roots9.drop 0).take 1).all (dead 8)) = true := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem check9_1 : (((roots9.drop 1).take 1).all (dead 8)) = true := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem check9_2 : (((roots9.drop 2).take 1).all (dead 8)) = true := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem check9_3 : (((roots9.drop 3).take 1).all (dead 8)) = true := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem check9_4 : (((roots9.drop 4).take 1).all (dead 8)) = true := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem check9_5 : (((roots9.drop 5).take 1).all (dead 8)) = true := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem check9_6 : (((roots9.drop 6).take 1).all (dead 8)) = true := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem check9_7 : (((roots9.drop 7).take 1).all (dead 8)) = true := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem check9_8 : (((roots9.drop 8).take 1).all (dead 8)) = true := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem check9_9 : (((roots9.drop 9).take 1).all (dead 8)) = true := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem check9_10 : (((roots9.drop 10).take 1).all (dead 8)) = true := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem check9_11 : (((roots9.drop 11).take 1).all (dead 8)) = true := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem check9_12 : (((roots9.drop 12).take 1).all (dead 8)) = true := by decide +kernel
end Whirlybird108582Mono


namespace Whirlybird108582Mono
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem check9_13 : (((roots9.drop 13).take 1).all (dead 8)) = true := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem check9_14 : (((roots9.drop 14).take 1).all (dead 8)) = true := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem check9_15 : (((roots9.drop 15).take 1).all (dead 8)) = true := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem check9_16 : (((roots9.drop 16).take 1).all (dead 8)) = true := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem check9_17 : (((roots9.drop 17).take 1).all (dead 8)) = true := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem check9_18 : (((roots9.drop 18).take 1).all (dead 8)) = true := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem check9_19 : (((roots9.drop 19).take 1).all (dead 8)) = true := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem check9_20 : (((roots9.drop 20).take 1).all (dead 8)) = true := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem check9_21 : (((roots9.drop 21).take 1).all (dead 8)) = true := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem check9_22 : (((roots9.drop 22).take 1).all (dead 8)) = true := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem check9_23 : (((roots9.drop 23).take 1).all (dead 8)) = true := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem check9_24 : (((roots9.drop 24).take 1).all (dead 8)) = true := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem check9_25 : (((roots9.drop 25).take 1).all (dead 8)) = true := by decide +kernel
end Whirlybird108582Mono


namespace Whirlybird108582Mono
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem check9_26 : (((roots9.drop 26).take 1).all (dead 8)) = true := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem check9_27 : (((roots9.drop 27).take 1).all (dead 8)) = true := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem check9_28 : (((roots9.drop 28).take 1).all (dead 8)) = true := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem check9_29 : (((roots9.drop 29).take 1).all (dead 8)) = true := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem check9_30 : (((roots9.drop 30).take 1).all (dead 8)) = true := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem check9_31 : (((roots9.drop 31).take 1).all (dead 8)) = true := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem check9_32 : (((roots9.drop 32).take 1).all (dead 8)) = true := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem check9_33 : (((roots9.drop 33).take 1).all (dead 8)) = true := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem check9_34 : (((roots9.drop 34).take 1).all (dead 8)) = true := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem check9_35 : (((roots9.drop 35).take 1).all (dead 8)) = true := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem check9_36 : (((roots9.drop 36).take 1).all (dead 8)) = true := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem check9_37 : (((roots9.drop 37).take 1).all (dead 8)) = true := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem check9_38 : (((roots9.drop 38).take 1).all (dead 8)) = true := by decide +kernel
end Whirlybird108582Mono


namespace Whirlybird108582Mono
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem check9_39 : (((roots9.drop 39).take 1).all (dead 8)) = true := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem check9_40 : (((roots9.drop 40).take 1).all (dead 8)) = true := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem check9_41 : (((roots9.drop 41).take 1).all (dead 8)) = true := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem check9_42 : (((roots9.drop 42).take 1).all (dead 8)) = true := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem check9_43 : (((roots9.drop 43).take 1).all (dead 8)) = true := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem check9_44 : (((roots9.drop 44).take 1).all (dead 8)) = true := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem check9_45 : (((roots9.drop 45).take 1).all (dead 8)) = true := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem check9_46 : (((roots9.drop 46).take 1).all (dead 8)) = true := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem check9_47 : (((roots9.drop 47).take 1).all (dead 8)) = true := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem check9_48 : (((roots9.drop 48).take 1).all (dead 8)) = true := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem check9_49 : (((roots9.drop 49).take 1).all (dead 8)) = true := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem check9_50 : (((roots9.drop 50).take 1).all (dead 8)) = true := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem check9_51 : (((roots9.drop 51).take 1).all (dead 8)) = true := by decide +kernel
end Whirlybird108582Mono


namespace Whirlybird108582Mono
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem end9_52 : (roots9.drop 52).all (dead 8) = true := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem end9_51 : (roots9.drop 51).all (dead 8) = true := all_next (dead 8) roots9 51 1 52 rfl check9_51 end9_52
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem end9_50 : (roots9.drop 50).all (dead 8) = true := all_next (dead 8) roots9 50 1 51 rfl check9_50 end9_51
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem end9_49 : (roots9.drop 49).all (dead 8) = true := all_next (dead 8) roots9 49 1 50 rfl check9_49 end9_50
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem end9_48 : (roots9.drop 48).all (dead 8) = true := all_next (dead 8) roots9 48 1 49 rfl check9_48 end9_49
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem end9_47 : (roots9.drop 47).all (dead 8) = true := all_next (dead 8) roots9 47 1 48 rfl check9_47 end9_48
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem end9_46 : (roots9.drop 46).all (dead 8) = true := all_next (dead 8) roots9 46 1 47 rfl check9_46 end9_47
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem end9_45 : (roots9.drop 45).all (dead 8) = true := all_next (dead 8) roots9 45 1 46 rfl check9_45 end9_46
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem end9_44 : (roots9.drop 44).all (dead 8) = true := all_next (dead 8) roots9 44 1 45 rfl check9_44 end9_45
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem end9_43 : (roots9.drop 43).all (dead 8) = true := all_next (dead 8) roots9 43 1 44 rfl check9_43 end9_44
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem end9_42 : (roots9.drop 42).all (dead 8) = true := all_next (dead 8) roots9 42 1 43 rfl check9_42 end9_43
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem end9_41 : (roots9.drop 41).all (dead 8) = true := all_next (dead 8) roots9 41 1 42 rfl check9_41 end9_42
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem end9_40 : (roots9.drop 40).all (dead 8) = true := all_next (dead 8) roots9 40 1 41 rfl check9_40 end9_41
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem end9_39 : (roots9.drop 39).all (dead 8) = true := all_next (dead 8) roots9 39 1 40 rfl check9_39 end9_40
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem end9_38 : (roots9.drop 38).all (dead 8) = true := all_next (dead 8) roots9 38 1 39 rfl check9_38 end9_39
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem end9_37 : (roots9.drop 37).all (dead 8) = true := all_next (dead 8) roots9 37 1 38 rfl check9_37 end9_38
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem end9_36 : (roots9.drop 36).all (dead 8) = true := all_next (dead 8) roots9 36 1 37 rfl check9_36 end9_37
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem end9_35 : (roots9.drop 35).all (dead 8) = true := all_next (dead 8) roots9 35 1 36 rfl check9_35 end9_36
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem end9_34 : (roots9.drop 34).all (dead 8) = true := all_next (dead 8) roots9 34 1 35 rfl check9_34 end9_35
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem end9_33 : (roots9.drop 33).all (dead 8) = true := all_next (dead 8) roots9 33 1 34 rfl check9_33 end9_34
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem end9_32 : (roots9.drop 32).all (dead 8) = true := all_next (dead 8) roots9 32 1 33 rfl check9_32 end9_33
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem end9_31 : (roots9.drop 31).all (dead 8) = true := all_next (dead 8) roots9 31 1 32 rfl check9_31 end9_32
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem end9_30 : (roots9.drop 30).all (dead 8) = true := all_next (dead 8) roots9 30 1 31 rfl check9_30 end9_31
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem end9_29 : (roots9.drop 29).all (dead 8) = true := all_next (dead 8) roots9 29 1 30 rfl check9_29 end9_30
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem end9_28 : (roots9.drop 28).all (dead 8) = true := all_next (dead 8) roots9 28 1 29 rfl check9_28 end9_29
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem end9_27 : (roots9.drop 27).all (dead 8) = true := all_next (dead 8) roots9 27 1 28 rfl check9_27 end9_28
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem end9_26 : (roots9.drop 26).all (dead 8) = true := all_next (dead 8) roots9 26 1 27 rfl check9_26 end9_27
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem end9_25 : (roots9.drop 25).all (dead 8) = true := all_next (dead 8) roots9 25 1 26 rfl check9_25 end9_26
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem end9_24 : (roots9.drop 24).all (dead 8) = true := all_next (dead 8) roots9 24 1 25 rfl check9_24 end9_25
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem end9_23 : (roots9.drop 23).all (dead 8) = true := all_next (dead 8) roots9 23 1 24 rfl check9_23 end9_24
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem end9_22 : (roots9.drop 22).all (dead 8) = true := all_next (dead 8) roots9 22 1 23 rfl check9_22 end9_23
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem end9_21 : (roots9.drop 21).all (dead 8) = true := all_next (dead 8) roots9 21 1 22 rfl check9_21 end9_22
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem end9_20 : (roots9.drop 20).all (dead 8) = true := all_next (dead 8) roots9 20 1 21 rfl check9_20 end9_21
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem end9_19 : (roots9.drop 19).all (dead 8) = true := all_next (dead 8) roots9 19 1 20 rfl check9_19 end9_20
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem end9_18 : (roots9.drop 18).all (dead 8) = true := all_next (dead 8) roots9 18 1 19 rfl check9_18 end9_19
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem end9_17 : (roots9.drop 17).all (dead 8) = true := all_next (dead 8) roots9 17 1 18 rfl check9_17 end9_18
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem end9_16 : (roots9.drop 16).all (dead 8) = true := all_next (dead 8) roots9 16 1 17 rfl check9_16 end9_17
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem end9_15 : (roots9.drop 15).all (dead 8) = true := all_next (dead 8) roots9 15 1 16 rfl check9_15 end9_16
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem end9_14 : (roots9.drop 14).all (dead 8) = true := all_next (dead 8) roots9 14 1 15 rfl check9_14 end9_15
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem end9_13 : (roots9.drop 13).all (dead 8) = true := all_next (dead 8) roots9 13 1 14 rfl check9_13 end9_14
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem end9_12 : (roots9.drop 12).all (dead 8) = true := all_next (dead 8) roots9 12 1 13 rfl check9_12 end9_13
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem end9_11 : (roots9.drop 11).all (dead 8) = true := all_next (dead 8) roots9 11 1 12 rfl check9_11 end9_12
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem end9_10 : (roots9.drop 10).all (dead 8) = true := all_next (dead 8) roots9 10 1 11 rfl check9_10 end9_11
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem end9_9 : (roots9.drop 9).all (dead 8) = true := all_next (dead 8) roots9 9 1 10 rfl check9_9 end9_10
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem end9_8 : (roots9.drop 8).all (dead 8) = true := all_next (dead 8) roots9 8 1 9 rfl check9_8 end9_9
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem end9_7 : (roots9.drop 7).all (dead 8) = true := all_next (dead 8) roots9 7 1 8 rfl check9_7 end9_8
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem end9_6 : (roots9.drop 6).all (dead 8) = true := all_next (dead 8) roots9 6 1 7 rfl check9_6 end9_7
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem end9_5 : (roots9.drop 5).all (dead 8) = true := all_next (dead 8) roots9 5 1 6 rfl check9_5 end9_6
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem end9_4 : (roots9.drop 4).all (dead 8) = true := all_next (dead 8) roots9 4 1 5 rfl check9_4 end9_5
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem end9_3 : (roots9.drop 3).all (dead 8) = true := all_next (dead 8) roots9 3 1 4 rfl check9_3 end9_4
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem end9_2 : (roots9.drop 2).all (dead 8) = true := all_next (dead 8) roots9 2 1 3 rfl check9_2 end9_3
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem end9_1 : (roots9.drop 1).all (dead 8) = true := all_next (dead 8) roots9 1 1 2 rfl check9_1 end9_2
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem end9_0 : (roots9.drop 0).all (dead 8) = true := all_next (dead 8) roots9 0 1 1 rfl check9_0 end9_1
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem impossible9 : ∀ t, t = target → build basicOps t 9 inputs.toFinset → False :=
  refute 8 inputs (by decide) roots_ok end9_0
end Whirlybird108582Mono


namespace Whirlybird108582Sign





section Live

variable {α : Type} [DecidableEq α]

def build (ops : α → α → Finset α) (goal : α) : ℕ → Finset α → Prop
  | 0, available => goal ∈ available
  | k + 1, available => build ops goal k available ∨
    ∃ a ∈ available, ∃ b ∈ available, a ≠ b ∧
      ∃ z ∈ ops a b, build ops goal k (insert z available)

def live (ops : α → α → Finset α) (goal : α) : ℕ → Finset α → Prop
  | 0, s => s = {goal}
  | k + 1, s => live ops goal k s ∨
    ∃ a ∈ s, ∃ b ∈ s, a ≠ b ∧ ∃ z ∈ ops a b, z ∉ s ∧
      ∃ rest : Finset α, s = insert a (insert b rest) ∧ live ops goal k (insert z rest)

theorem compress {ops : α → α → Finset α} {goal : α} {k : ℕ} {available : Finset α}
    (h : build ops goal k available) : ∃ s ⊆ available, live ops goal k s := by
  induction k generalizing available with
  | zero =>
    exact ⟨{goal}, Finset.singleton_subset_iff.mpr h, rfl⟩
  | succ k ih =>
    rcases h with skip | ⟨a, ha, b, hb, hab, z, hz, tail⟩
    · obtain ⟨s, hs, hrun⟩ := ih skip
      exact ⟨s, hs, Or.inl hrun⟩
    · obtain ⟨t, ht, hrun⟩ := ih tail
      by_cases sub : t ⊆ available
      · exact ⟨t, sub, Or.inl hrun⟩
      · have hzmem : z ∈ t := by
          by_contra hn
          apply sub
          intro u hu
          rcases Finset.mem_insert.mp (ht hu) with rfl | ok
          · exact False.elim (hn hu)
          · exact ok
        have hzout : z ∉ available := by
          intro hh
          exact sub ((Finset.insert_eq_of_mem hh) ▸ ht)
        let rest := t.erase z
        have hrest : rest ⊆ available := by
          intro u hu
          have hu' := Finset.mem_erase.mp hu
          exact (Finset.mem_insert.mp (ht hu'.2)).resolve_left hu'.1
        let s := insert a (insert b rest)
        have hs : s ⊆ available := Finset.insert_subset ha (Finset.insert_subset hb hrest)
        refine ⟨s, hs, Or.inr ⟨a, by simp [s], b, by simp [s], hab, z, hz,
          fun h => hzout (hs h), rest, rfl, ?_⟩⟩
        simpa [rest, Finset.insert_erase hzmem] using hrun

theorem live_card {ops : α → α → Finset α} {goal : α} {k : ℕ} {s : Finset α}
    (h : live ops goal k s) : s.card ≤ k + 1 := by
  induction k generalizing s with
  | zero => change s = {goal} at h; simp [h]
  | succ k ih =>
    rcases h with skip | ⟨a, ha, b, hb, hab, z, hz, hout, rest, rfl, tail⟩
    · exact (ih skip).trans (by omega)
    · have hzrest : z ∉ rest := fun hm => hout (by simp [hm])
      have htail := ih tail
      rw [Finset.card_insert_of_notMem hzrest] at htail
      have h₁ := Finset.card_insert_le a (insert b rest)
      have h₂ := Finset.card_insert_le b rest
      omega

theorem live_separates {ops : α → α → Finset α} {goal : α} (D : α → Prop)
    (hd : D goal) (hops : ∀ a b, ∀ z ∈ ops a b, D z → D a ∨ D b)
    {k : ℕ} {s : Finset α} (h : live ops goal k s) : ∃ w ∈ s, D w := by
  induction k generalizing s with
  | zero => change s = {goal} at h; exact ⟨goal, by simp [h], hd⟩
  | succ k ih =>
    rcases h with skip | ⟨a, ha, b, hb, hab, z, hz, hout, rest, rfl, tail⟩
    · exact ih skip
    · obtain ⟨w, hw, hD⟩ := ih tail
      rcases Finset.mem_insert.mp hw with rfl | hw
      · rcases hops a b w hz hD with h | h
        · exact ⟨a, ha, h⟩
        · exact ⟨b, hb, h⟩
      · exact ⟨w, by simp [hw], hD⟩

theorem first_live {ops : α → α → Finset α} {goal : α} {k : ℕ} {s : Finset α}
    (h : live ops goal (k + 1) s) :
    s = {goal} ∨
    ∃ a ∈ s, ∃ b ∈ s, a ≠ b ∧ ∃ z ∈ ops a b, z ∉ s ∧
      ∃ rest : Finset α, s = insert a (insert b rest) ∧ live ops goal k (insert z rest) := by
  induction k with
  | zero => exact h
  | succ k ih =>
    rcases h with skip | step
    · rcases ih skip with done | ⟨a, ha, b, hb, hab, z, hz, hn, r, hs, tail⟩
      · exact .inl done
      · exact .inr ⟨a, ha, b, hb, hab, z, hz, hn, r, hs, Or.inl tail⟩
    · exact .inr step

end Live





abbrev W := BitVec 198
def ops (x y : W) : List W := [x &&& y, x ||| y, x &&& ~~~y, y &&& ~~~x]

def sep (x : W) : BitVec 99 := ((x >>> 99) ^^^ x).setWidth 99
def cuts (ws : List W) : BitVec 99 := ws.foldr (fun w v => sep w ||| v) 0
def target : W := (0 : BitVec 99) ++ (-1 : BitVec 99)

abbrev basicOps (a b : W) : Finset W := (ops a b).toFinset

def differs (i : Fin 99) (w : W) : Prop :=
  w.getLsbD (99+i.val) ≠ w.getLsbD i.val

set_option maxRecDepth 100000 in
theorem ops_differs (i : Fin 99) (a b : W) (z : W) (hz : z ∈ basicOps a b)
    (hd : differs i z) : differs i a ∨ differs i b := by
  simp only [basicOps, ops, List.mem_toFinset, List.mem_cons, List.not_mem_nil, or_false] at hz
  by_contra! fail
  obtain ⟨ha,hb⟩ := fail
  apply hd
  unfold differs at ha hb
  simp only [not_not] at ha hb
  have hi : 99+i.val < 198 := by omega
  have hi' : i.val < 198 := by omega
  rcases hz with rfl | rfl | rfl | rfl <;>
    simp only [BitVec.getLsbD_and, BitVec.getLsbD_or, BitVec.getLsbD_not, hi, hi', decide_true,
      Bool.true_and, ha, hb]

set_option maxRecDepth 100000 in
theorem cuts_spec (ws : List W) (i : Fin 99) :
    (cuts ws).getLsbD i.val = true ↔ ∃ w ∈ ws, differs i w := by
  induction ws with
  | nil => simp [cuts]
  | cons a rest ih =>
    change (sep a ||| cuts rest).getLsbD i.val = true ↔ _
    rw [BitVec.getLsbD_or, Bool.or_eq_true, ih]
    have bx (p q : Bool) : Bool.xor p q = true ↔ p ≠ q := by cases p <;> cases q <;> decide
    simp [sep, i.isLt, differs, Nat.add_comm, bx]

set_option maxRecDepth 100000 in
theorem cuts_full {g : W} (hg : g = target ∨ g = ~~~target) {k : ℕ} {ws : List W}
    (h : live basicOps g k ws.toFinset) : cuts ws = -1 := by
  have hd : ∀ i, differs i g := by rcases hg with rfl | rfl <;> unfold differs <;> decide
  apply BitVec.eq_of_getElem_eq
  intro j hj
  have hw := live_separates (differs ⟨j, hj⟩) (hd ⟨j,hj⟩) (ops_differs ⟨j, hj⟩) h
  have hbit := (cuts_spec ws ⟨j, hj⟩).mpr (by simpa using hw)
  change (cuts ws)[j] = (BitVec.allOnes 99)[j]
  rw [BitVec.getElem_allOnes]
  simpa only [BitVec.getLsbD_eq_getElem hj] using hbit

theorem ops_swap (a b : W) : basicOps a b = basicOps b a := by
  ext z
  simp only [basicOps, ops, List.mem_toFinset, List.mem_cons, List.not_mem_nil, or_false]
  rw [BitVec.and_comm a b, BitVec.or_comm a b]
  tauto

def keepChoices (a b : W) (r : List W) : List (List W) := [r, a :: r, b :: r, a :: b :: r]

theorem recover_kept {ws r : List W} {a b : W} {needed : Finset W}
    (hp : ws.Perm (a :: b :: r)) (hn : ws.Nodup)
    (hs : ws.toFinset = insert a (insert b needed)) :
    ∃ kept ∈ keepChoices a b r, kept.Nodup ∧ kept.toFinset = needed := by
  have habr := hp.nodup_iff.mp hn
  have hbase : ws.toFinset = insert a (insert b r.toFinset) := by
    ext v
    simp [hp.mem_iff]
  have henne : ∀ v, v ∈ r ↔ v ∈ needed ∧ v ≠ a ∧ v ≠ b := by
    intro v
    have he : (v ∈ insert a (insert b r.toFinset)) ↔ v ∈ insert a (insert b needed) := by
      rw [← hbase, ← hs]
    simp only [Finset.mem_insert, List.mem_toFinset] at he
    simp only [List.nodup_cons, List.mem_cons, not_or] at habr
    grind
  by_cases ha : a ∈ needed <;> by_cases hb : b ∈ needed
  · refine ⟨a :: b :: r, by simp [keepChoices], habr, ?_⟩
    ext v; simp [henne]; grind
  · refine ⟨a :: r, by simp [keepChoices], ?_, ?_⟩
    · simp_all [List.nodup_cons]
    · ext v; simp [henne]; grind
  · refine ⟨b :: r, by simp [keepChoices], (List.nodup_cons.mp habr).2, ?_⟩
    ext v; simp [henne]; grind
  · refine ⟨r, by simp [keepChoices], (List.nodup_cons.mp (List.nodup_cons.mp habr).2).2, ?_⟩
    ext v; simp [henne]; grind

theorem singleton_list {goal : W} {ws : List W} (hn : ws.Nodup) (hs : ws.toFinset = {goal}) : ws = [goal] := by
  have hc := List.toFinset_card_of_nodup hn
  rw [hs] at hc
  cases ws with
  | nil => simp at hc
  | cons w ws =>
    cases ws with
    | nil => simpa using hs
    | cons => simp at hc





noncomputable section Fast

def M60 : ℕ := 633825300114114700748351602687
def P60 : ℕ := 633825300114114700748351602688

def nsep (x : ℕ) : ℕ :=
  Nat.xor (Nat.mod (Nat.shiftRight x 99) P60) (Nat.mod x P60)

def ncuts (ws : List ℕ) : ℕ :=
  List.rec (motive := fun _ => ℕ) 0 (fun w _ ih => Nat.lor (nsep w) ih) ws

def len (ws : List ℕ) : ℕ :=
  List.rec (motive := fun _ => ℕ) 0 (fun _ _ ih => Nat.succ ih) ws

def orBGoal (x y : Bool) : Bool := Bool.rec y true x

def nisGoal (ws : List ℕ) : Bool :=
  List.rec (motive := fun _ => Bool) false
    (fun w t _ => List.rec (motive := fun _ => Bool)
      (orBGoal (Nat.beq w M60) (Nat.beq w (M60 * P60))) (fun _ _ _ => false) t) ws


def frc (w : ℕ) (k : ℕ → Bool) : Bool :=
  Nat.rec (motive := fun _ => Bool) (k Nat.zero) (fun m _ => k (Nat.succ m)) w


def revK (xs : List ℕ) (acc : List ℕ) (k : List ℕ → Bool) : Bool :=
  List.rec (motive := fun _ => List ℕ → Bool) (fun acc => k acc) (fun x _ ih acc => ih (x :: acc))
    xs acc


def insK (w : ℕ) (l : List ℕ) (k : List ℕ → Bool) : Bool :=
  List.rec (motive := fun _ => (List ℕ → Bool) → Bool) (fun k => k [w])
    (fun x xs ih k => Bool.rec (ih (fun l2 => k (x :: l2))) (k (w :: x :: xs)) (Nat.ble w x)) l k

def call (next : List ℕ → Bool) (c : List ℕ) : Bool := Bool.rec false true (next c)

def orB (x y : Bool) : Bool := Bool.rec y true x


def one0 (next : List ℕ → Bool) (base : ℕ) (pre mid post : List ℕ) (w : ℕ) : Bool :=
  Bool.rec false
    (frc w (fun w2 => revK mid post (fun m => revK pre m (fun r =>
      insK w2 r (fun c => call next c)))))
    (Nat.beq (Nat.lor (nsep w) base) M60)

def andnot (a b : ℕ) : ℕ := Nat.land a (Nat.sub (P60 * P60 - 1) b)

def pair0 (next : List ℕ → Bool) (a b _sa _sb base : ℕ) (pre mid post : List ℕ) : Bool :=
  orB (one0 next base pre mid post (Nat.land a b))
    (orB (one0 next base pre mid post (Nat.lor a b))
      (orB (one0 next base pre mid post (andnot a b))
        (one0 next base pre mid post (andnot b a))))


def oneG (next : List ℕ → Bool) (extra a b sa sb base : ℕ) (pre mid post : List ℕ) (w : ℕ) :
    Bool :=
  frc w (fun w2 => revK mid post (fun m => revK pre m (fun r =>
    orB (Bool.rec false (insK w2 r (fun c => call next c))
      (Nat.beq (Nat.lor (nsep w2) base) M60))
    (orB (Bool.rec false (insK a r (fun r1 => insK w2 r1 (fun c => call next c)))
      (Nat.beq (Nat.lor (Nat.lor (nsep w2) base) sa) M60))
    (orB (Bool.rec false (insK b r (fun r1 => insK w2 r1 (fun c => call next c)))
      (Nat.beq (Nat.lor (Nat.lor (nsep w2) base) sb) M60))
      (Bool.rec false
        (insK b r (fun r1 => insK a r1 (fun r2 => insK w2 r2 (fun c => call next c))))
        (Nat.ble 2 extra)))))))

def pairG (next : List ℕ → Bool) (extra a b sa sb base : ℕ) (pre mid post : List ℕ) : Bool :=
  orB (oneG next extra a b sa sb base pre mid post (Nat.land a b))
    (orB (oneG next extra a b sa sb base pre mid post (Nat.lor a b))
      (orB (oneG next extra a b sa sb base pre mid post (andnot a b))
        (oneG next extra a b sa sb base pre mid post (andnot b a))))


def innerAux (P : ℕ → ℕ → ℕ → ℕ → ℕ → List ℕ → List ℕ → List ℕ → Bool) (a sa : ℕ)
    (pre : List ℕ) (preCut : ℕ) (rest mid : List ℕ) (midCut : ℕ) : Bool :=
  List.rec (motive := fun _ => List ℕ → ℕ → Bool) (fun _ _ => false)
    (fun b post ih mid midCut =>
      Bool.rec (ih (b :: mid) (Nat.lor midCut (nsep b))) true
        (P a b sa (nsep b) (Nat.lor (Nat.lor preCut midCut) (ncuts post)) pre mid post))
    rest mid midCut


def outerAux (P : ℕ → ℕ → ℕ → ℕ → ℕ → List ℕ → List ℕ → List ℕ → Bool) (ws pre : List ℕ)
    (preCut : ℕ) : Bool :=
  List.rec (motive := fun _ => List ℕ → ℕ → Bool) (fun _ _ => false)
    (fun a rest ih pre preCut =>
      Bool.rec (ih (a :: pre) (Nat.lor preCut (nsep a))) true
        (innerAux P a (nsep a) pre preCut rest [] 0))
    ws pre preCut

def stepF (k1 : ℕ) (next : List ℕ → Bool) (ws : List ℕ) : Bool :=
  Bool.rec
    (Bool.rec (outerAux (pairG next (Nat.sub (Nat.succ (Nat.succ k1)) (len ws))) ws [] 0)
      (outerAux (pair0 next) ws [] 0) (Nat.beq (len ws) (Nat.succ (Nat.succ k1))))
    true (nisGoal ws)

def nopt (k : ℕ) (ws : List ℕ) : Bool :=
  Nat.rec (motive := fun _ => List ℕ → Bool) (fun ws => nisGoal ws)
    (fun k1 ih ws => stepF k1 ih ws) k ws


def ins (w : ℕ) : List ℕ → List ℕ
  | [] => [w]
  | x :: xs => if Nat.ble w x = true then w :: x :: xs else x :: ins w xs

def cutR (l : List ℕ) : ℕ := l.foldr (fun x c => Nat.lor c (nsep x)) 0

def baseOf (pre mid post : List ℕ) : ℕ := Nat.lor (Nat.lor (cutR pre) (cutR mid)) (ncuts post)

def rOf (pre mid post : List ℕ) : List ℕ := pre.reverse ++ (mid.reverse ++ post)

def opsN (a b : ℕ) : List ℕ :=
  [Nat.land a b, Nat.lor a b, andnot a b, andnot b a]

abbrev Split := List ℕ × ℕ × List ℕ × ℕ × List ℕ

def innerS (pre : List ℕ) (a : ℕ) : List ℕ → List ℕ → List Split
  | [], _ => []
  | b :: post, mid => (pre, a, mid, b, post) :: innerS pre a post (b :: mid)

def outerS : List ℕ → List ℕ → List Split
  | [], _ => []
  | a :: rest, pre => innerS pre a rest [] ++ outerS rest (a :: pre)

def kids0 (base : ℕ) (r : List ℕ) (w : ℕ) : List (List ℕ) :=
  if Nat.beq (Nat.lor (nsep w) base) M60 = true then [ins w r] else []

def kidsG (extra a b sa sb base : ℕ) (r : List ℕ) (w : ℕ) : List (List ℕ) :=
  (if Nat.beq (Nat.lor (nsep w) base) M60 = true then [ins w r] else []) ++
  ((if Nat.beq (Nat.lor (Nat.lor (nsep w) base) sa) M60 = true then [ins w (ins a r)] else []) ++
  ((if Nat.beq (Nat.lor (Nat.lor (nsep w) base) sb) M60 = true then [ins w (ins b r)] else []) ++
   (if Nat.ble 2 extra = true then [ins w (ins a (ins b r))] else [])))

def kidsPair0 (t : Split) : List (List ℕ) :=
  (opsN t.2.1 t.2.2.2.1).flatMap (kids0 (baseOf t.1 t.2.2.1 t.2.2.2.2) (rOf t.1 t.2.2.1 t.2.2.2.2))

def kidsPairG (extra : ℕ) (t : Split) : List (List ℕ) :=
  (opsN t.2.1 t.2.2.2.1).flatMap
    (kidsG extra t.2.1 t.2.2.2.1 (nsep t.2.1) (nsep t.2.2.2.1) (baseOf t.1 t.2.2.1 t.2.2.2.2)
      (rOf t.1 t.2.2.1 t.2.2.2.2))

def kidsL (k1 : ℕ) (ws : List ℕ) : List (List ℕ) :=
  if Nat.beq (len ws) (Nat.succ (Nat.succ k1)) = true then (outerS ws []).flatMap kidsPair0
  else (outerS ws []).flatMap (kidsPairG (Nat.sub (Nat.succ (Nat.succ k1)) (len ws)))

theorem brec {α : Type} (f t : α) (c : Bool) :
    (Bool.rec (motive := fun _ => α) f t c) = if c = true then t else f := by
  cases c <;> rfl

theorem frc_eq (w : ℕ) (k : ℕ → Bool) : frc w k = k w := by
  cases w <;> rfl

theorem revK_eq (xs : List ℕ) : ∀ (acc : List ℕ) (k : List ℕ → Bool),
    revK xs acc k = k (xs.reverse ++ acc) := by
  induction xs with
  | nil => intro acc k; rfl
  | cons x xs ih =>
    intro acc k
    have e : revK (x :: xs) acc k = revK xs (x :: acc) k := rfl
    rw [e, ih]
    simp

theorem insK_eq (w : ℕ) (l : List ℕ) : ∀ k : List ℕ → Bool, insK w l k = k (ins w l) := by
  induction l with
  | nil => intro k; rfl
  | cons x xs ih =>
    intro k
    have e : insK w (x :: xs) k =
        Bool.rec (insK w xs (fun l2 => k (x :: l2))) (k (w :: x :: xs)) (Nat.ble w x) := rfl
    rw [e, brec, ih]
    by_cases h : Nat.ble w x = true <;> simp [ins, h]

theorem call_eq (next : List ℕ → Bool) (c : List ℕ) : call next c = next c := by
  unfold call
  cases next c <;> rfl

theorem orB_eq (x y : Bool) : orB x y = (x || y) := by
  cases x <;> rfl

theorem one0_eq (next : List ℕ → Bool) (base : ℕ) (pre mid post : List ℕ) (w : ℕ) :
    one0 next base pre mid post w = (kids0 base (rOf pre mid post) w).any next := by
  unfold one0 kids0 rOf
  rw [brec]
  generalize Nat.beq (Nat.lor (nsep w) base) M60 = c
  cases c <;> simp [frc_eq, revK_eq, insK_eq, call_eq]

theorem oneG_eq (next : List ℕ → Bool) (extra a b sa sb base : ℕ) (pre mid post : List ℕ)
    (w : ℕ) :
    oneG next extra a b sa sb base pre mid post w =
      (kidsG extra a b sa sb base (rOf pre mid post) w).any next := by
  unfold oneG kidsG rOf
  simp only [frc_eq, revK_eq, insK_eq, call_eq, orB_eq, brec, List.any_append]
  generalize Nat.beq (Nat.lor (nsep w) base) M60 = c1
  generalize Nat.beq (Nat.lor (Nat.lor (nsep w) base) sa) M60 = c2
  generalize Nat.beq (Nat.lor (Nat.lor (nsep w) base) sb) M60 = c3
  generalize Nat.ble 2 extra = c4
  cases c1 <;> cases c2 <;> cases c3 <;> cases c4 <;> simp

theorem pair0_eq (next : List ℕ → Bool) (a b sa sb base : ℕ) (pre mid post : List ℕ) :
    pair0 next a b sa sb base pre mid post =
      ((opsN a b).flatMap (kids0 base (rOf pre mid post))).any next := by
  unfold pair0 opsN
  simp only [orB_eq, one0_eq, List.flatMap_cons, List.flatMap_nil, List.any_append,
    List.any_nil, Bool.or_false]

theorem pairG_eq (next : List ℕ → Bool) (extra a b sa sb base : ℕ) (pre mid post : List ℕ) :
    pairG next extra a b sa sb base pre mid post =
      ((opsN a b).flatMap (kidsG extra a b sa sb base (rOf pre mid post))).any next := by
  unfold pairG opsN
  simp only [orB_eq, oneG_eq, List.flatMap_cons, List.flatMap_nil, List.any_append,
    List.any_nil, Bool.or_false]

def HP (P : ℕ → ℕ → ℕ → ℕ → ℕ → List ℕ → List ℕ → List ℕ → Bool) (t : Split) : Bool :=
  P t.2.1 t.2.2.2.1 (nsep t.2.1) (nsep t.2.2.2.1) (baseOf t.1 t.2.2.1 t.2.2.2.2)
    t.1 t.2.2.1 t.2.2.2.2

theorem innerAux_eq (P : ℕ → ℕ → ℕ → ℕ → ℕ → List ℕ → List ℕ → List ℕ → Bool) (a : ℕ)
    (pre : List ℕ) : ∀ rest mid : List ℕ,
    innerAux P a (nsep a) pre (cutR pre) rest mid (cutR mid) =
      (innerS pre a rest mid).any (HP P) := by
  intro rest
  induction rest with
  | nil => intro mid; rfl
  | cons b post ih =>
    intro mid
    have e : innerAux P a (nsep a) pre (cutR pre) (b :: post) mid (cutR mid) =
        Bool.rec (innerAux P a (nsep a) pre (cutR pre) post (b :: mid)
            (Nat.lor (cutR mid) (nsep b)))
          true (P a b (nsep a) (nsep b) (Nat.lor (Nat.lor (cutR pre) (cutR mid)) (ncuts post))
            pre mid post) := rfl
    have c : Nat.lor (cutR mid) (nsep b) = cutR (b :: mid) := rfl
    rw [e, brec, c, ih]
    simp only [innerS, List.any_cons, HP, baseOf]
    cases P a b (nsep a) (nsep b) (Nat.lor (Nat.lor (cutR pre) (cutR mid)) (ncuts post))
      pre mid post <;> simp

theorem outerAux_eq (P : ℕ → ℕ → ℕ → ℕ → ℕ → List ℕ → List ℕ → List ℕ → Bool) :
    ∀ ws pre : List ℕ, outerAux P ws pre (cutR pre) = (outerS ws pre).any (HP P) := by
  intro ws
  induction ws with
  | nil => intro pre; rfl
  | cons a rest ih =>
    intro pre
    have e : outerAux P (a :: rest) pre (cutR pre) =
        Bool.rec (outerAux P rest (a :: pre) (Nat.lor (cutR pre) (nsep a))) true
          (innerAux P a (nsep a) pre (cutR pre) rest [] 0) := rfl
    have c : Nat.lor (cutR pre) (nsep a) = cutR (a :: pre) := rfl
    have z : (0 : ℕ) = cutR [] := rfl
    rw [e, brec, c, ih, z, innerAux_eq]
    simp only [outerS, List.any_append]
    cases (innerS pre a rest []).any (HP P) <;> simp

theorem HP_pair0 (next : List ℕ → Bool) :
    HP (pair0 next) = fun t => (kidsPair0 t).any next := by
  funext t
  simp only [HP, pair0_eq, kidsPair0]

theorem HP_pairG (next : List ℕ → Bool) (extra : ℕ) :
    HP (pairG next extra) = fun t => (kidsPairG extra t).any next := by
  funext t
  simp only [HP, pairG_eq, kidsPairG]

theorem stepF_eq (k1 : ℕ) (next : List ℕ → Bool) (ws : List ℕ) :
    stepF k1 next ws = (nisGoal ws || (kidsL k1 ws).any next) := by
  have z : (0 : ℕ) = cutR [] := rfl
  unfold stepF kidsL
  rw [brec, brec, z, outerAux_eq, outerAux_eq, HP_pair0, HP_pairG]
  cases nisGoal ws
  · cases Nat.beq (len ws) (Nat.succ (Nat.succ k1)) <;> simp [List.any_flatMap]
  · simp

theorem nopt_zero (ws : List ℕ) : nopt 0 ws = nisGoal ws := rfl

theorem nopt_succ (k : ℕ) (ws : List ℕ) :
    nopt (k + 1) ws = (nisGoal ws || (kidsL k ws).any (nopt k)) := by
  rw [← stepF_eq]
  rfl

end Fast



noncomputable section Bridge

theorem beq_of_eq {a b : ℕ} (h : a = b) : Nat.beq a b = true := h ▸ Nat.beq_refl a

theorem negOne60 : (-1 : BitVec 99).toNat = M60 := by decide

theorem nsep_toNat (w : W) : nsep w.toNat = (sep w).toNat := by
  simp only [nsep, sep, BitVec.toNat_setWidth, BitVec.toNat_xor, BitVec.toNat_ushiftRight]
  rw [Nat.xor_mod_two_pow]
  rfl

theorem ncuts_cons (w : ℕ) (ws : List ℕ) : ncuts (w :: ws) = Nat.lor (nsep w) (ncuts ws) := rfl

theorem cuts_cons (a : W) (l : List W) : cuts (a :: l) = sep a ||| cuts l := rfl

theorem ncuts_map (l : List W) : ncuts (l.map BitVec.toNat) = (cuts l).toNat := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    rw [List.map_cons, ncuts_cons, cuts_cons, BitVec.toNat_or, ih, nsep_toNat]
    rfl

theorem ncuts_append (l1 l2 : List ℕ) : ncuts (l1 ++ l2) = Nat.lor (ncuts l1) (ncuts l2) := by
  induction l1 with
  | nil =>
    have e : ncuts ([] : List ℕ) = 0 := rfl
    rw [List.nil_append, e]
    exact (Nat.zero_or _).symm
  | cons a l ih =>
    rw [List.cons_append, ncuts_cons, ih, ncuts_cons]
    exact (Nat.or_assoc _ _ _).symm

theorem cutR_eq (l : List ℕ) : cutR l = ncuts l := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    have e : cutR (a :: l) = Nat.lor (cutR l) (nsep a) := rfl
    rw [e, ih, ncuts_cons]
    exact Nat.or_comm _ _

theorem ncuts_reverse (l : List ℕ) : ncuts l.reverse = ncuts l := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    have e1 : ncuts [a] = nsep a ||| 0 := rfl
    have e2 : ncuts (a :: l) = nsep a ||| ncuts l := rfl
    rw [List.reverse_cons, ncuts_append, ih, e1, e2]
    change (ncuts l ||| (nsep a ||| 0)) = (nsep a ||| ncuts l)
    rw [Nat.or_zero, Nat.or_comm]

theorem baseOf_map (xs ys zs : List W) :
    baseOf (xs.map BitVec.toNat).reverse (ys.map BitVec.toNat).reverse (zs.map BitVec.toNat) =
      (cuts (xs ++ (ys ++ zs))).toNat := by
  rw [← ncuts_map, List.map_append, List.map_append, ncuts_append, ncuts_append]
  unfold baseOf
  rw [cutR_eq, cutR_eq, ncuts_reverse, ncuts_reverse]
  exact Nat.or_assoc _ _ _

theorem opsN_map (a b : W) : opsN a.toNat b.toNat = (ops a b).map BitVec.toNat := by
  simp only [opsN, ops, List.map_cons, List.map_nil, BitVec.toNat_and, BitVec.toNat_or, BitVec.toNat_not, andnot]
  rfl

theorem len_eq (l : List ℕ) : len l = l.length := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    have e : len (a :: l) = Nat.succ (len l) := rfl
    rw [e, ih]
    rfl

def insW (w : W) : List W → List W
  | [] => [w]
  | x :: xs => if Nat.ble w.toNat x.toNat = true then w :: x :: xs else x :: insW w xs

theorem insW_map (w : W) (l : List W) :
    (insW w l).map BitVec.toNat = ins w.toNat (l.map BitVec.toNat) := by
  induction l with
  | nil => rfl
  | cons x xs ih =>
    simp only [insW, ins, List.map_cons]
    split_ifs
    · rfl
    · rw [List.map_cons, ih]

theorem insW_perm (w : W) (l : List W) : (insW w l).Perm (w :: l) := by
  induction l with
  | nil => exact .refl _
  | cons x xs ih =>
    simp only [insW]
    split_ifs
    · exact .refl _
    · exact (ih.cons x).trans (.swap _ _ _)

theorem mem_innerS (pre : List ℕ) (a b : ℕ) (zs : List ℕ) : ∀ ys mid : List ℕ,
    (pre, a, ys.reverse ++ mid, b, zs) ∈ innerS pre a (ys ++ b :: zs) mid := by
  intro ys
  induction ys with
  | nil => intro mid; simp [innerS]
  | cons y ys ih =>
    intro mid
    simp only [List.cons_append, innerS, List.reverse_cons, List.append_assoc]
    exact List.mem_cons_of_mem _ (ih (y :: mid))

theorem mem_outerS (a b : ℕ) (ys zs : List ℕ) : ∀ xs pre : List ℕ,
    (xs.reverse ++ pre, a, ys.reverse, b, zs) ∈ outerS (xs ++ a :: (ys ++ b :: zs)) pre := by
  intro xs
  induction xs with
  | nil =>
    intro pre
    simp only [List.nil_append, List.reverse_nil, outerS]
    exact List.mem_append_left _ (by simpa using mem_innerS pre a b zs ys [])
  | cons x xs ih =>
    intro pre
    simp only [List.cons_append, outerS, List.reverse_cons, List.append_assoc]
    exact List.mem_append_right _ (ih (x :: pre))

theorem split_two {α : Type} {a b : α} {l : List α} (ha : a ∈ l) (hb : b ∈ l) (hne : a ≠ b) :
    (∃ xs ys zs, l = xs ++ a :: (ys ++ b :: zs)) ∨ (∃ xs ys zs, l = xs ++ b :: (ys ++ a :: zs)) := by
  obtain ⟨s, t, rfl⟩ := List.append_of_mem ha
  rcases List.mem_append.mp hb with h | h
  · obtain ⟨s1, s2, rfl⟩ := List.append_of_mem h
    exact .inr ⟨s1, s2, t, by simp⟩
  · rcases List.mem_cons.mp h with h | h
    · exact absurd h.symm hne
    · obtain ⟨t1, t2, rfl⟩ := List.append_of_mem h
      exact .inl ⟨s, t1, t2, rfl⟩

theorem nisGoal_goal {g : W} (hg : g = target ∨ g = ~~~target) : nisGoal [g.toNat] = true := by
  rcases hg with rfl | rfl <;> decide

theorem mem_kids0 {base w : ℕ} {r : List ℕ} (h : Nat.beq (Nat.lor (nsep w) base) M60 = true) :
    ins w r ∈ kids0 base r w := by
  unfold kids0
  rw [ite_eq_left_of_eq_true _ _ (eq_true h)]
  exact List.mem_singleton.mpr rfl

theorem mem_kidsG1 {extra a b sa sb base w : ℕ} {r : List ℕ}
    (h : Nat.beq (Nat.lor (nsep w) base) M60 = true) :
    ins w r ∈ kidsG extra a b sa sb base r w := by
  unfold kidsG
  refine List.mem_append_left _ ?_
  rw [ite_eq_left_of_eq_true _ _ (eq_true h)]
  exact List.mem_singleton.mpr rfl

theorem mem_kidsG2 {extra a b sa sb base w : ℕ} {r : List ℕ}
    (h : Nat.beq (Nat.lor (Nat.lor (nsep w) base) sa) M60 = true) :
    ins w (ins a r) ∈ kidsG extra a b sa sb base r w := by
  unfold kidsG
  refine List.mem_append_right _ (List.mem_append_left _ ?_)
  rw [ite_eq_left_of_eq_true _ _ (eq_true h)]
  exact List.mem_singleton.mpr rfl

theorem mem_kidsG3 {extra a b sa sb base w : ℕ} {r : List ℕ}
    (h : Nat.beq (Nat.lor (Nat.lor (nsep w) base) sb) M60 = true) :
    ins w (ins b r) ∈ kidsG extra a b sa sb base r w := by
  unfold kidsG
  refine List.mem_append_right _ (List.mem_append_right _ (List.mem_append_left _ ?_))
  rw [ite_eq_left_of_eq_true _ _ (eq_true h)]
  exact List.mem_singleton.mpr rfl

theorem mem_kidsG4 {extra a b sa sb base w : ℕ} {r : List ℕ} (h : Nat.ble 2 extra = true) :
    ins w (ins a (ins b r)) ∈ kidsG extra a b sa sb base r w := by
  unfold kidsG
  refine List.mem_append_right _ (List.mem_append_right _ (List.mem_append_right _ ?_))
  rw [ite_eq_left_of_eq_true _ _ (eq_true h)]
  exact List.mem_singleton.mpr rfl

theorem mem_kidsL {k : ℕ} {wsN : List ℕ} {t : Split} {w : ℕ} {c : List ℕ}
    (ht : t ∈ outerS wsN []) (hw : w ∈ opsN t.2.1 t.2.2.2.1)
    (h0 : Nat.beq (len wsN) (Nat.succ (Nat.succ k)) = true →
      c ∈ kids0 (baseOf t.1 t.2.2.1 t.2.2.2.2) (rOf t.1 t.2.2.1 t.2.2.2.2) w)
    (hG : ¬ Nat.beq (len wsN) (Nat.succ (Nat.succ k)) = true →
      c ∈ kidsG (Nat.sub (Nat.succ (Nat.succ k)) (len wsN)) t.2.1 t.2.2.2.1 (nsep t.2.1)
        (nsep t.2.2.2.1) (baseOf t.1 t.2.2.1 t.2.2.2.2) (rOf t.1 t.2.2.1 t.2.2.2.2) w) :
    c ∈ kidsL k wsN := by
  unfold kidsL
  split_ifs with hd
  · exact List.mem_flatMap.mpr ⟨t, ht, List.mem_flatMap.mpr ⟨w, hw, h0 hd⟩⟩
  · exact List.mem_flatMap.mpr ⟨t, ht, List.mem_flatMap.mpr ⟨w, hw, hG hd⟩⟩

theorem guard1 {z : W} {r : List W} (h : cuts (z :: r) = -1) :
    Nat.beq (Nat.lor (nsep z.toNat) (cuts r).toNat) M60 = true := by
  rw [cuts_cons] at h
  have e := congrArg BitVec.toNat h
  rw [BitVec.toNat_or, ← nsep_toNat, negOne60] at e
  exact beq_of_eq e

theorem guard2 {z a : W} {r : List W} (h : cuts (z :: a :: r) = -1) :
    Nat.beq (Nat.lor (Nat.lor (nsep z.toNat) (cuts r).toNat) (nsep a.toNat)) M60 = true := by
  rw [cuts_cons, cuts_cons] at h
  have e := congrArg BitVec.toNat h
  rw [BitVec.toNat_or, BitVec.toNat_or, ← nsep_toNat, ← nsep_toNat, negOne60] at e
  refine beq_of_eq (Eq.trans ?_ e)
  change (nsep z.toNat ||| (cuts r).toNat ||| nsep a.toNat) =
    (nsep z.toNat ||| (nsep a.toNat ||| (cuts r).toNat))
  rw [Nat.or_assoc, Nat.or_comm (cuts r).toNat]

theorem child_of_split {g : W} (hg : g = target ∨ g = ~~~target) {k : ℕ} {ws xs ys zs : List W}
    {a b z : W} {needed : Finset W} (hn : ws.Nodup)
    (hsplit : ws = xs ++ a :: (ys ++ b :: zs)) (hz : z ∈ basicOps a b) (hout : z ∉ ws.toFinset)
    (hs : ws.toFinset = insert a (insert b needed))
    (tail : live basicOps g k (insert z needed)) :
    ∃ cW : List W, cW.Nodup ∧ cW.length ≤ k + 1 ∧ live basicOps g k cW.toFinset ∧
      cW.map BitVec.toNat ∈ kidsL k (ws.map BitVec.toNat) := by
  have p1 : (xs ++ a :: (ys ++ b :: zs)).Perm (a :: (xs ++ (ys ++ b :: zs))) := List.perm_middle
  have p2 : (xs ++ (ys ++ b :: zs)).Perm (b :: (xs ++ (ys ++ zs))) := by
    rw [← List.append_assoc, ← List.append_assoc]
    exact List.perm_middle
  have perm : ws.Perm (a :: b :: (xs ++ (ys ++ zs))) := hsplit ▸ p1.trans (p2.cons a)
  obtain ⟨kept, hk, hnk, hfin⟩ := recover_kept perm hn hs
  have hznew : z ∉ kept := by
    intro hu
    apply hout
    rw [hs]
    exact Finset.mem_insert_of_mem
      (Finset.mem_insert_of_mem (hfin ▸ (List.mem_toFinset.mpr hu)))
  have hnd : (z :: kept).Nodup := List.nodup_cons.mpr ⟨hznew, hnk⟩
  have hl2 : live basicOps g k (z :: kept).toFinset := by
    simpa [hfin] using tail
  have hc := live_card hl2
  rw [List.toFinset_card_of_nodup hnd, List.length_cons] at hc
  have hcut := cuts_full hg hl2
  have hlen2 := perm.length_eq
  simp only [List.length_cons] at hlen2
  have hmap : ws.map BitVec.toNat = xs.map BitVec.toNat ++
      a.toNat :: (ys.map BitVec.toNat ++ b.toNat :: zs.map BitVec.toNat) := by
    rw [hsplit]
    simp
  have ht := mem_outerS a.toNat b.toNat (ys.map BitVec.toNat) (zs.map BitVec.toNat)
    (xs.map BitVec.toNat) []
  rw [List.append_nil, ← hmap] at ht
  have hzN : z.toNat ∈ opsN a.toNat b.toNat := by
    rw [opsN_map]
    exact List.mem_map_of_mem (List.mem_toFinset.mp hz)
  have hr : rOf (xs.map BitVec.toNat).reverse (ys.map BitVec.toNat).reverse
      (zs.map BitVec.toNat) = (xs ++ (ys ++ zs)).map BitVec.toNat := by
    simp [rOf]
  have hbase := baseOf_map xs ys zs
  have hlenN : len (ws.map BitVec.toNat) = ws.length := by
    rw [len_eq, List.length_map]
  have live_of (cW : List W) (hp : cW.Perm (z :: kept)) :
      cW.Nodup ∧ cW.length ≤ k + 1 ∧ live basicOps g k cW.toFinset := by
    refine ⟨hp.nodup_iff.mpr hnd, ?_, ?_⟩
    · rw [hp.length_eq, List.length_cons]
      exact hc
    · have e : cW.toFinset = (z :: kept).toFinset := List.toFinset_eq_of_perm _ _ hp
      rw [e]
      exact hl2
  simp only [keepChoices, List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl
  · refine ⟨insW z (xs ++ (ys ++ zs)), (live_of _ (insW_perm _ _)).1, (live_of _ (insW_perm _ _)).2.1,
      (live_of _ (insW_perm _ _)).2.2, ?_⟩
    rw [insW_map]
    refine mem_kidsL ht hzN ?_ ?_
    · intro _
      simp only [hr, hbase]
      exact mem_kids0 (guard1 hcut)
    · intro _
      simp only [hr, hbase]
      exact mem_kidsG1 (guard1 hcut)
  · have hp : (insW z (insW a (xs ++ (ys ++ zs)))).Perm (z :: a :: (xs ++ (ys ++ zs))) :=
      (insW_perm _ _).trans ((insW_perm _ _).cons z)
    refine ⟨_, (live_of _ hp).1, (live_of _ hp).2.1, (live_of _ hp).2.2, ?_⟩
    rw [insW_map, insW_map]
    refine mem_kidsL ht hzN ?_ ?_
    · intro hd
      exfalso
      rw [hlenN] at hd
      have := Nat.eq_of_beq_eq_true hd
      simp only [List.length_cons] at hc
      omega
    · intro _
      simp only [hr, hbase]
      exact mem_kidsG2 (guard2 hcut)
  · have hp : (insW z (insW b (xs ++ (ys ++ zs)))).Perm (z :: b :: (xs ++ (ys ++ zs))) :=
      (insW_perm _ _).trans ((insW_perm _ _).cons z)
    refine ⟨_, (live_of _ hp).1, (live_of _ hp).2.1, (live_of _ hp).2.2, ?_⟩
    rw [insW_map, insW_map]
    refine mem_kidsL ht hzN ?_ ?_
    · intro hd
      exfalso
      rw [hlenN] at hd
      have := Nat.eq_of_beq_eq_true hd
      simp only [List.length_cons] at hc
      omega
    · intro _
      simp only [hr, hbase]
      exact mem_kidsG3 (guard2 hcut)
  · have hp : (insW z (insW a (insW b (xs ++ (ys ++ zs))))).Perm
        (z :: a :: b :: (xs ++ (ys ++ zs))) :=
      (insW_perm _ _).trans (((insW_perm _ _).trans ((insW_perm _ _).cons a)).cons z)
    refine ⟨_, (live_of _ hp).1, (live_of _ hp).2.1, (live_of _ hp).2.2, ?_⟩
    rw [insW_map, insW_map, insW_map]
    simp only [List.length_cons] at hc
    refine mem_kidsL ht hzN ?_ ?_
    · intro hd
      exfalso
      rw [hlenN] at hd
      have := Nat.eq_of_beq_eq_true hd
      omega
    · intro _
      simp only [hr]
      refine mem_kidsG4 ?_
      rw [hlenN]
      apply Nat.ble_eq_true_of_le
      change 2 ≤ k + 2 - ws.length
      omega

theorem child_exists {g : W} (hg : g = target ∨ g = ~~~target) {k : ℕ} {ws : List W}
    (hn : ws.Nodup) (hl : live basicOps g (k + 1) ws.toFinset) :
    ws = [g] ∨ ∃ cW : List W, cW.Nodup ∧ cW.length ≤ k + 1 ∧ live basicOps g k cW.toFinset ∧
      cW.map BitVec.toNat ∈ kidsL k (ws.map BitVec.toNat) := by
  rcases first_live hl with done | ⟨a, ha, b, hb, hab, z, hz, hout, needed, hs, tail⟩
  · exact .inl (singleton_list hn done)
  · right
    rcases split_two (List.mem_toFinset.mp ha) (List.mem_toFinset.mp hb) hab with
      ⟨xs, ys, zs, e⟩ | ⟨xs, ys, zs, e⟩
    · exact child_of_split hg hn e hz hout hs tail
    · exact child_of_split hg hn e (ops_swap a b ▸ hz) hout
        (by rw [hs, Finset.insert_comm]) tail

theorem nopt_complete {g : W} (hg : g = target ∨ g = ~~~target) : ∀ (k : ℕ) (ws : List W),
    ws.Nodup → live basicOps g k ws.toFinset → nopt k (ws.map BitVec.toNat) = true := by
  intro k
  induction k with
  | zero =>
    intro ws hn h
    have e := singleton_list hn h
    rw [e]
    exact nisGoal_goal hg
  | succ k ih =>
    intro ws hn hl
    rw [nopt_succ]
    rcases child_exists hg hn hl with e | ⟨cW, hcn, _, hcl, hmem⟩
    · rw [e]
      have := nisGoal_goal hg
      simp only [List.map_cons, List.map_nil, this, Bool.true_or]
    · have := ih cW hcn hcl
      rw [Bool.or_eq_true]
      exact .inr (List.any_eq_true.mpr ⟨_, hmem, this⟩)


def rootsN (n : ℕ) (insN : List ℕ) : List (List ℕ) :=
  insN.sublists.filter (fun ws => Nat.ble ws.length (n + 1) && Nat.beq (ncuts ws) M60)

def allKids (m : ℕ) (insN : List ℕ) : List (List ℕ) := (rootsN (m + 1) insN).flatMap (kidsL m)

def isort (l : List ℕ) : List ℕ := l.foldr ins []


def sortK (l : List ℕ) (k : List ℕ → Bool) : Bool :=
  List.rec (motive := fun _ => (List ℕ → Bool) → Bool) (fun k => k [])
    (fun x _ ih k => ih (fun s => frc x (fun x2 => insK x2 s k))) l k

theorem sortK_eq (l : List ℕ) : ∀ k : List ℕ → Bool, sortK l k = k (isort l) := by
  induction l with
  | nil => intro k; rfl
  | cons x xs ih =>
    intro k
    have e : sortK (x :: xs) k = sortK xs (fun s => frc x (fun x2 => insK x2 s k)) := rfl
    rw [e, ih, frc_eq, insK_eq]
    rfl

def isortW (l : List W) : List W := l.foldr insW []

theorem isortW_map (l : List W) :
    (isortW l).map BitVec.toNat = isort (l.map BitVec.toNat) := by
  induction l with
  | nil => rfl
  | cons x xs ih =>
    have e1 : isortW (x :: xs) = insW x (isortW xs) := rfl
    have e2 : isort (x.toNat :: xs.map BitVec.toNat) =
        ins x.toNat (isort (xs.map BitVec.toNat)) := rfl
    rw [List.map_cons, e1, e2, insW_map, ih]

theorem isortW_perm (l : List W) : (isortW l).Perm l := by
  induction l with
  | nil => exact .refl _
  | cons x xs ih => exact (insW_perm x (isortW xs)).trans (ih.cons x)


def dead (m : ℕ) (c : List ℕ) : Bool := sortK c (fun c2 => Bool.rec true false (nopt m c2))

theorem dead_eq (m : ℕ) (c : List ℕ) : dead m c = !nopt m (isort c) := by
  unfold dead
  rw [sortK_eq, brec]
  cases nopt m (isort c) <;> rfl

theorem refute (m : ℕ) (inputs : List W) (hnd : inputs.Nodup)
    (h0 : (rootsN (m + 1) (inputs.map BitVec.toNat)).all (fun ws => !nisGoal ws) = true)
    (hk : (allKids m (inputs.map BitVec.toNat)).all (dead m) = true) :
    ∀ t, (t = target ∨ t = ~~~target) → build basicOps t (m + 1) inputs.toFinset → False := by
  intro g hg hb
  classical
  obtain ⟨s, hs, hl⟩ := compress hb
  let ws := inputs.filter (· ∈ s)
  have eq : ws.toFinset = s := by
    ext w
    simp only [ws, List.mem_toFinset, List.mem_filter, decide_eq_true_eq, and_iff_right_iff_imp]
    exact fun hw => List.mem_toFinset.mp (hs hw)
  have hnd2 : ws.Nodup := hnd.filter _
  have hl2 : live basicOps g (m + 1) ws.toFinset := eq.symm ▸ hl
  have sz := live_card hl2
  rw [List.toFinset_card_of_nodup hnd2] at sz
  have hroot : ws.map BitVec.toNat ∈ rootsN (m + 1) (inputs.map BitVec.toNat) := by
    unfold rootsN
    refine List.mem_filter.mpr ⟨List.mem_sublists.mpr ((List.filter_sublist).map _), ?_⟩
    rw [Bool.and_eq_true]
    refine ⟨?_, ?_⟩
    · apply Nat.ble_eq_true_of_le
      rw [List.length_map]
      exact sz
    · rw [ncuts_map, cuts_full hg hl2, negOne60]
      exact Nat.beq_refl _
  rcases child_exists hg hnd2 hl2 with e | ⟨cW, hcn, _, hcl, hmem⟩
  · have h1 := List.all_eq_true.mp h0 _ hroot
    rw [e] at h1
    have h2 := nisGoal_goal hg
    simp only [List.map_cons, List.map_nil, h2] at h1
    exact absurd h1 (by decide)
  · have hd := List.all_eq_true.mp hk _ (List.mem_flatMap.mpr ⟨_, hroot, hmem⟩)
    have hp := isortW_perm cW
    have e : (isortW cW).toFinset = cW.toFinset := List.toFinset_eq_of_perm _ _ hp
    have run := nopt_complete hg m (isortW cW) (hp.nodup_iff.mpr hcn) (e ▸ hcl)
    rw [isortW_map] at run
    rw [dead_eq, run] at hd
    exact absurd hd (by decide)

theorem all_chunk {α : Type} (p : α → Bool) (l : List α) (i n : ℕ)
    (h1 : ((l.drop i).take n).all p = true) (h2 : (l.drop (i + n)).all p = true) :
    (l.drop i).all p = true := by
  have e : (l.drop i).take n ++ l.drop (i + n) = l.drop i := by
    rw [← List.drop_drop]
    exact List.take_append_drop n (l.drop i)
  rw [← e, List.all_append, h1, h2]
  rfl

theorem all_first {α : Type} (p : α → Bool) (l : List α) (n : ℕ)
    (h1 : (l.take n).all p = true) (h2 : (l.drop n).all p = true) : l.all p = true := by
  have e : l.take n ++ l.drop n = l := List.take_append_drop n l
  rw [← e, List.all_append, h1, h2]
  rfl

theorem all_next {α : Type} (p : α → Bool) (l : List α) (i n j : ℕ) (hj : i + n = j)
    (h1 : ((l.drop i).take n).all p = true) (h2 : (l.drop j).all p = true) :
    (l.drop i).all p = true := by
  subst hj
  exact all_chunk p l i n h1 h2

end Bridge



open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

def holds (av : Finset W) (z : W) : Prop :=
  z = 0 ∨ z = ~~~0 ∨ ∃ a ∈ av, z = a ∨ z = ~~~a

set_option maxRecDepth 100000 in
theorem holds_insert {av : Finset W} {z a : W} (h : holds av z) : holds (insert a av) z := by
  rcases h with h|h|⟨u,hu,he⟩
  · exact .inl h
  · exact .inr (.inl h)
  · exact .inr (.inr ⟨u,Finset.mem_insert_of_mem hu,he⟩)

set_option maxRecDepth 100000 in
theorem holds_not {av : Finset W} {z : W} (h : holds av z) : holds av (~~~z) := by
  rcases h with rfl|rfl|⟨a,ha,he⟩
  · exact .inr (.inl rfl)
  · exact .inl BitVec.not_not
  · rcases he with he|he <;> rw [he]
    · exact .inr (.inr ⟨a, ha, .inr rfl⟩)
    · exact .inr (.inr ⟨a, ha, .inl BitVec.not_not⟩)

def reachable (av : Finset W) (z : W) : Prop :=
  holds av z ∨ ∃ a ∈ av, ∃ b ∈ av, a ≠ b ∧ ∃ w ∈ basicOps a b, holds (insert w av) z

set_option maxRecDepth 100000 in
theorem reachable_not {av : Finset W} {z : W} (h : reachable av z) : reachable av (~~~z) := by
  rcases h with h|⟨a,ha,b,hb,ne,w,hop,hw⟩
  · exact .inl (holds_not h)
  · exact .inr ⟨a,ha,b,hb,ne,w,hop,holds_not hw⟩

set_option maxRecDepth 100000 in
theorem and_reach {av : Finset W} {x y : W} (hx : holds av x) (hy : holds av y) :
    reachable av (x &&& y) := by
  have const : holds av (0 : W) := .inl rfl
  have oldx := hx
  rcases hx with rfl|rfl|⟨a,ha,ea⟩
  · rw [show (0 : W) &&& y = 0 from BitVec.zero_and]; exact .inl const
  · change reachable av (BitVec.allOnes 198 &&& y)
    rw [BitVec.allOnes_and]; exact .inl hy
  rcases hy with rfl|rfl|⟨b,hb,eb⟩
  · rw [show x &&& (0 : W) = 0 from BitVec.and_zero]; exact .inl const
  · change reachable av (x &&& BitVec.allOnes 198)
    rw [BitVec.and_allOnes]; exact .inl oldx
  by_cases h : a = b
  · subst b
    rcases ea with ea|ea <;> rcases eb with eb|eb <;> rw [ea,eb] <;>
      simp only [BitVec.and_self, BitVec.and_not_self, BitVec.not_and_self] <;>
      first | exact .inl const | exact .inl (.inr (.inr ⟨a,ha,.inl rfl⟩)) |
        exact .inl (.inr (.inr ⟨a,ha,.inr rfl⟩))
  have add (w : W) (hw : w ∈ basicOps a b) (z : W) (hz : z = w ∨ z = ~~~w) :
      reachable av z :=
    .inr ⟨a,ha,b,hb,h,w,hw,.inr (.inr ⟨w,Finset.mem_insert_self ..,hz⟩)⟩
  rcases ea with ea|ea <;> rcases eb with eb|eb <;> rw [ea,eb]
  · exact add _ (by simp [basicOps,ops] : a &&& b ∈ basicOps a b) _ (.inl rfl)
  · exact add _ (by simp [basicOps,ops] : a &&& ~~~b ∈ basicOps a b) _ (.inl rfl)
  · exact add _ (by simp [basicOps,ops] : b &&& ~~~a ∈ basicOps a b) _ (.inl (BitVec.and_comm ..))
  · exact add _ (by simp [basicOps,ops] : a ||| b ∈ basicOps a b) _ (.inr BitVec.not_or.symm)

set_option maxRecDepth 100000 in
theorem or_reach {av : Finset W} {x y : W} (hx : holds av x) (hy : holds av y) :
    reachable av (x ||| y) := by
  simpa only [BitVec.not_and, BitVec.not_not] using reachable_not (and_reach (holds_not hx) (holds_not hy))

private def bit (k : Fin 198) (z : W) : Bool := z[k.val]
private def step (w : List Bool) (g : Gate) : List Bool :=
  w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)]

set_option maxRecDepth 100000 in
private theorem read_bit (w : List W) (i : ℕ) (k : Fin 198) :
    (w.map (bit k)).getD i false = bit k (w.getD i 0) := by
  by_cases h : i < w.length
  · simp [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_eq_getElem h]
  · simp [List.getD_eq_getElem?_getD, List.getElem?_map,
      List.getElem?_eq_none (Nat.le_of_not_gt h), bit]

def legal (g : Gate) : Prop := (g.op = .and ∨ g.op = .or ∨ g.op = .not) ∧ g.inputs.length ≤ 2

def action (w : List W) (g : Gate) : W := match g.op with
  | .not => ~~~(g.inputs.head?.map (fun i => w.getD i 0)).getD 0
  | .and => (g.inputs.map fun i => w.getD i 0).foldr (· &&& ·) (~~~0)
  | .or => (g.inputs.map fun i => w.getD i 0).foldr (· ||| ·) 0
  | _ => 0

set_option maxRecDepth 100000 in
theorem action_spec (w : List W) (g : Gate) (hg : legal g) (k : Fin 198) :
    step (w.map (bit k)) g = (w ++ [action w g]).map (bit k) := by
  obtain ⟨op,args⟩ := g
  obtain ⟨hop,cap⟩ := hg
  change op = .and ∨ op = .or ∨ op = .not at hop
  change args.length ≤ 2 at cap
  rcases args with _|⟨i,_|⟨j,_|⟨u,tail⟩⟩⟩ <;> simp at cap
  all_goals have bit0 : (0 : W)[k.val] = false := by change (0 : W)[k.val] = false; simp
  all_goals rcases hop with rfl|rfl|rfl <;>
    simp only [step, List.map_cons,List.map_nil,read_bit,List.map_append] <;>
    simp only [action, GateOp.eval, List.foldr_cons,List.foldr_nil,List.head?_cons,List.head?_nil,
      List.headD_cons,List.headD_nil,Option.map_some,Option.map_none,Option.getD_some,Option.getD_none,
      List.all_cons,List.all_nil,List.any_cons,List.any_nil,List.map_cons,List.map_nil,id_eq,
      Bool.and_true,Bool.or_false, bit,BitVec.getElem_and,BitVec.getElem_or,BitVec.getElem_not,
      bit0,Bool.not_false]

def isBinary (g : Gate) : Bool := match g.op with
  | .not => false
  | _ => true
def binaryCost (gs : List Gate) := (gs.filter isBinary).length

set_option maxRecDepth 100000 in
theorem available_read {av : Finset W} {w : List W} (hw : ∀ u ∈ w, holds av u) (i : ℕ) :
    holds av (w.getD i 0) := by
  by_cases h : i < w.length
  · exact hw _ (by simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h])
  · rw [List.getD_eq_default _ _ (Nat.le_of_not_gt h)]
    exact .inl rfl

set_option maxRecDepth 100000 in
theorem gate_reach (w : List W) (av : Finset W) (hw : ∀ u ∈ w, holds av u)
    (g : Gate) (hg : legal g) :
    if isBinary g then reachable av (action w g) else holds av (action w g) := by
  obtain ⟨op,args⟩ := g
  obtain ⟨hop,cap⟩ := hg
  change op = .and ∨ op = .or ∨ op = .not at hop
  change args.length ≤ 2 at cap
  rcases args with _|⟨i,_|⟨j,_|⟨u,tail⟩⟩⟩ <;> simp at cap
  all_goals rcases hop with rfl|rfl|rfl <;> simp only [isBinary,Bool.false_eq_true,ite_false,ite_true,
    action,List.head?_nil,List.head?_cons,List.map_nil,List.map_cons,List.foldr_nil,List.foldr_cons,
    Option.map_none,Option.map_some,Option.getD_none,Option.getD_some,
    show ∀ x : W, x ||| (0 : W) = x from fun x => BitVec.or_zero,
    show ∀ x : W, x &&& ~~~0 = x from fun x => BitVec.and_allOnes]
  all_goals first
    | exact .inl (.inl rfl)
    | exact .inl (.inr (.inl rfl))
    | exact .inr (.inl rfl)
    | exact .inl (available_read hw _)
    | exact holds_not (available_read hw _)
    | exact and_reach (available_read hw _) (available_read hw _)
    | exact or_reach (available_read hw _) (available_read hw _)

set_option maxRecDepth 100000 in
theorem compile (gs : List Gate) (out : ℕ) (hg : ∀ g ∈ gs, legal g)
    (w : List W) (av : Finset W) (hw : ∀ u ∈ w, holds av u)
    (he : ∀ k, (gs.foldl step (w.map (bit k))).getD out false = bit k (target)) :
    ∃ t, (t = target ∨ t = ~~~target) ∧ build basicOps t (binaryCost gs) av := by
  induction gs generalizing w av with
  | nil =>
    have hv : w.getD out 0 = target := by
      apply BitVec.eq_of_getElem_eq
      intro i hi
      simpa only [List.foldl_nil, read_bit, bit] using he ⟨i,hi⟩
    have h := hv ▸ available_read hw out
    rcases h with zero|ones|⟨t,ht,eq|eq⟩
    · exact False.elim ((by decide : target ≠ 0) zero)
    · exact False.elim ((by decide : target ≠ ~~~0) ones)
    · exact ⟨t, .inl eq.symm, ht⟩
    · exact ⟨t, .inr (by simpa only [BitVec.not_not] using congrArg (fun w : W => ~~~w) eq.symm), ht⟩
  | cons g gs ih =>
    let z := action w g
    have stepOK := action_spec w g (hg g (by simp))
    have nextEval : ∀ k, (gs.foldl step ((w ++ [z]).map (bit k))).getD out false = bit k (target) := by
      intro k; simpa only [List.foldl_cons, stepOK] using he k
    have tail := ih (fun t ht => hg t (by simp [ht])) (w ++ [z])
    have cont (A : Finset W) (hold : ∀ u ∈ w, holds A u) (new : holds A z) :=
      tail A (by
        intro u hu
        rcases List.mem_append.mp hu with hu|hu
        · exact hold u hu
        · exact (List.mem_singleton.mp hu) ▸ new) nextEval
    have stepClass := gate_reach w av hw g (hg g (by simp))
    cases neg : isBinary g
    · simp only [neg,Bool.false_eq_true,ite_false] at stepClass
      simpa [binaryCost,neg] using cont av hw stepClass
    · simp only [neg,ite_true] at stepClass
      have len : binaryCost (g::gs) = binaryCost gs+1 := by simp [binaryCost,neg]
      rw [len]
      rcases stepClass with existing|⟨a,ha,b,hb,ne,new,op,rep⟩
      · obtain ⟨t,ht,run⟩ := cont av hw existing
        exact ⟨t,ht,Or.inl run⟩
      · obtain ⟨t,ht,run⟩ := cont (insert new av) (fun u hu => holds_insert (hw u hu)) rep
        exact ⟨t,ht,Or.inr ⟨a,ha,b,hb,ne,new,op,run⟩⟩

def inputs : List W := [376672439498359402686426660796802001097509317611207117923925, 1520237050093621887549599898927014013112255747970533132185, 1496213722911711600757481283063496136259253628827678, 381627308967071284968110009742609982728638113648213984, 1427247692373653219491982419447200222046322688, 400165618754784687919053459356997051282389352400814527392384, 401734127940862352413275933499167688071376213410250359133567]

def sampleRows : List ℕ := [67, 68, 69, 70, 71, 72, 73, 42, 74, 43, 75, 44, 76, 45, 77, 46, 78, 47, 79, 48, 80, 49, 81, 50, 82, 51, 83, 52, 84, 53, 85, 54, 86, 55, 87, 56, 88, 57, 89, 58, 90, 59, 91, 60, 92, 61, 93, 62, 94, 63, 95, 48, 49, 42, 50, 98, 43, 51, 99, 44, 52, 100, 45, 53, 101, 46, 54, 102, 47, 55, 103, 42, 44, 56, 104, 43, 45, 57, 105, 68, 72, 80, 67, 69, 73, 81, 67, 70, 74, 82, 98, 98, 100, 104, 112, 99, 101, 105, 113, 3, 4, 5, 6, 7, 8, 9, 10, 10, 11, 11, 12, 12, 13, 13, 14, 14, 15, 15, 16, 16, 17, 17, 18, 18, 19, 19, 20, 20, 21, 21, 22, 22, 23, 23, 24, 24, 25, 25, 26, 26, 27, 27, 28, 28, 29, 29, 30, 30, 31, 31, 32, 33, 34, 34, 34, 35, 35, 35, 36, 36, 36, 37, 37, 37, 38, 38, 38, 39, 39, 39, 40, 40, 40, 40, 41, 41, 41, 41, 64, 64, 64, 65, 65, 65, 65, 66, 66, 66, 66, 66, 96, 96, 96, 96, 97, 97, 97, 97]
def sample (k : Fin 198) (i : Fin 7) : Bool := (sampleRows.getD k.val 0).testBit i.val

def table (x : Fin 7 → Bool) : Bool := (340282366683253975791454381737122988032 : ℕ).testBit (tableIndex x)

set_option maxRecDepth 4096 in
theorem sample_inputs : ∀ k : Fin 198, inputs.map (bit k) = List.ofFn (sample k) := by decide

set_option maxRecDepth 4096 in
theorem sample_target : ∀ k : Fin 198, table (sample k) = bit k target := by decide


theorem noSignedCap (s : ℕ)
    (impossible : ∀ t, (t = target ∨ t = ~~~target) → build basicOps t s inputs.toFinset → False)
    (C : Circuit) (hlegal : ∀ g ∈ C.gates, legal g) (hsize : binaryCost C.gates ≤ s)
    (hev : ∀ x : Fin 7 → Bool, C.eval (List.ofFn x) = table x) : False := by
  have he : ∀ k : Fin 198,
      (C.gates.foldl step (inputs.map (bit k))).getD C.output false = bit k target := by
    intro k
    have h := hev (sample k)
    rw [← sample_inputs k, sample_target k] at h
    exact h
  obtain ⟨t, ht, run⟩ := compile C.gates C.output hlegal inputs inputs.toFinset
    (fun u hu => .inr (.inr ⟨u, List.mem_toFinset.mpr hu, .inl rfl⟩)) he
  have lift : ∀ {a b : ℕ}, a ≤ b → build basicOps t a inputs.toFinset →
      build basicOps t b inputs.toFinset := by
    intro a b h hr
    induction h with
    | refl => exact hr
    | step _ ih => exact Or.inl ih
  exact impossible t ht (lift hsize run)

set_option maxRecDepth 32000 in
theorem roots_ok :
    (rootsN 7 (inputs.map BitVec.toNat)).all (fun ws => !nisGoal ws) = true := by decide

end Whirlybird108582Sign


namespace Whirlybird108582Sign
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
abbrev roots8 := allKids 7 (inputs.map BitVec.toNat)
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem check8_0 : (((roots8.drop 0).take 1).all (dead 7)) = true := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem check8_1 : (((roots8.drop 1).take 1).all (dead 7)) = true := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem check8_2 : (((roots8.drop 2).take 1).all (dead 7)) = true := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem check8_3 : (((roots8.drop 3).take 1).all (dead 7)) = true := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem check8_4 : (((roots8.drop 4).take 1).all (dead 7)) = true := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem check8_5 : (((roots8.drop 5).take 1).all (dead 7)) = true := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem check8_6 : (((roots8.drop 6).take 1).all (dead 7)) = true := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem check8_7 : (((roots8.drop 7).take 1).all (dead 7)) = true := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem check8_8 : (((roots8.drop 8).take 1).all (dead 7)) = true := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem check8_9 : (((roots8.drop 9).take 1).all (dead 7)) = true := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem check8_10 : (((roots8.drop 10).take 1).all (dead 7)) = true := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem check8_11 : (((roots8.drop 11).take 1).all (dead 7)) = true := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem check8_12 : (((roots8.drop 12).take 1).all (dead 7)) = true := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem check8_13 : (((roots8.drop 13).take 1).all (dead 7)) = true := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem check8_14 : (((roots8.drop 14).take 1).all (dead 7)) = true := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem check8_15 : (((roots8.drop 15).take 1).all (dead 7)) = true := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem check8_16 : (((roots8.drop 16).take 1).all (dead 7)) = true := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem check8_17 : (((roots8.drop 17).take 1).all (dead 7)) = true := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem check8_18 : (((roots8.drop 18).take 1).all (dead 7)) = true := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem check8_19 : (((roots8.drop 19).take 1).all (dead 7)) = true := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem check8_20 : (((roots8.drop 20).take 1).all (dead 7)) = true := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem check8_21 : (((roots8.drop 21).take 1).all (dead 7)) = true := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem check8_22 : (((roots8.drop 22).take 1).all (dead 7)) = true := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem check8_23 : (((roots8.drop 23).take 1).all (dead 7)) = true := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem check8_24 : (((roots8.drop 24).take 1).all (dead 7)) = true := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem check8_25 : (((roots8.drop 25).take 1).all (dead 7)) = true := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem check8_26 : (((roots8.drop 26).take 1).all (dead 7)) = true := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem check8_27 : (((roots8.drop 27).take 1).all (dead 7)) = true := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem check8_28 : (((roots8.drop 28).take 1).all (dead 7)) = true := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem check8_29 : (((roots8.drop 29).take 1).all (dead 7)) = true := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem check8_30 : (((roots8.drop 30).take 1).all (dead 7)) = true := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem check8_31 : (((roots8.drop 31).take 1).all (dead 7)) = true := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem check8_32 : (((roots8.drop 32).take 1).all (dead 7)) = true := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem check8_33 : (((roots8.drop 33).take 1).all (dead 7)) = true := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem check8_34 : (((roots8.drop 34).take 1).all (dead 7)) = true := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem check8_35 : (((roots8.drop 35).take 1).all (dead 7)) = true := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem check8_36 : (((roots8.drop 36).take 1).all (dead 7)) = true := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem check8_37 : (((roots8.drop 37).take 1).all (dead 7)) = true := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem check8_38 : (((roots8.drop 38).take 1).all (dead 7)) = true := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem check8_39 : (((roots8.drop 39).take 1).all (dead 7)) = true := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem check8_40 : (((roots8.drop 40).take 1).all (dead 7)) = true := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem check8_41 : (((roots8.drop 41).take 1).all (dead 7)) = true := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem check8_42 : (((roots8.drop 42).take 1).all (dead 7)) = true := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem check8_43 : (((roots8.drop 43).take 1).all (dead 7)) = true := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem check8_44 : (((roots8.drop 44).take 1).all (dead 7)) = true := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem check8_45 : (((roots8.drop 45).take 1).all (dead 7)) = true := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem check8_46 : (((roots8.drop 46).take 1).all (dead 7)) = true := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem check8_47 : (((roots8.drop 47).take 1).all (dead 7)) = true := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem check8_48 : (((roots8.drop 48).take 1).all (dead 7)) = true := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem check8_49 : (((roots8.drop 49).take 1).all (dead 7)) = true := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem check8_50 : (((roots8.drop 50).take 1).all (dead 7)) = true := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem check8_51 : (((roots8.drop 51).take 1).all (dead 7)) = true := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem check8_52 : (((roots8.drop 52).take 1).all (dead 7)) = true := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem check8_53 : (((roots8.drop 53).take 1).all (dead 7)) = true := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem check8_54 : (((roots8.drop 54).take 1).all (dead 7)) = true := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem check8_55 : (((roots8.drop 55).take 1).all (dead 7)) = true := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem check8_56 : (((roots8.drop 56).take 1).all (dead 7)) = true := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem check8_57 : (((roots8.drop 57).take 1).all (dead 7)) = true := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem check8_58 : (((roots8.drop 58).take 1).all (dead 7)) = true := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem check8_59 : (((roots8.drop 59).take 1).all (dead 7)) = true := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem check8_60 : (((roots8.drop 60).take 1).all (dead 7)) = true := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem check8_61 : (((roots8.drop 61).take 1).all (dead 7)) = true := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem check8_62 : (((roots8.drop 62).take 1).all (dead 7)) = true := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem check8_63 : (((roots8.drop 63).take 1).all (dead 7)) = true := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem check8_64 : (((roots8.drop 64).take 1).all (dead 7)) = true := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem check8_65 : (((roots8.drop 65).take 1).all (dead 7)) = true := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem check8_66 : (((roots8.drop 66).take 1).all (dead 7)) = true := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem check8_67 : (((roots8.drop 67).take 1).all (dead 7)) = true := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem check8_68 : (((roots8.drop 68).take 1).all (dead 7)) = true := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem check8_69 : (((roots8.drop 69).take 1).all (dead 7)) = true := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem check8_70 : (((roots8.drop 70).take 1).all (dead 7)) = true := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem check8_71 : (((roots8.drop 71).take 1).all (dead 7)) = true := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem check8_72 : (((roots8.drop 72).take 1).all (dead 7)) = true := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem check8_73 : (((roots8.drop 73).take 1).all (dead 7)) = true := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem check8_74 : (((roots8.drop 74).take 1).all (dead 7)) = true := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem check8_75 : (((roots8.drop 75).take 1).all (dead 7)) = true := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem check8_76 : (((roots8.drop 76).take 1).all (dead 7)) = true := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem check8_77 : (((roots8.drop 77).take 1).all (dead 7)) = true := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem check8_78 : (((roots8.drop 78).take 1).all (dead 7)) = true := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem check8_79 : (((roots8.drop 79).take 1).all (dead 7)) = true := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem check8_80 : (((roots8.drop 80).take 1).all (dead 7)) = true := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem check8_81 : (((roots8.drop 81).take 1).all (dead 7)) = true := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem check8_82 : (((roots8.drop 82).take 1).all (dead 7)) = true := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem check8_83 : (((roots8.drop 83).take 1).all (dead 7)) = true := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem check8_84 : (((roots8.drop 84).take 1).all (dead 7)) = true := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem check8_85 : (((roots8.drop 85).take 1).all (dead 7)) = true := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem check8_86 : (((roots8.drop 86).take 1).all (dead 7)) = true := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem check8_87 : (((roots8.drop 87).take 1).all (dead 7)) = true := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem check8_88 : (((roots8.drop 88).take 1).all (dead 7)) = true := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem check8_89 : (((roots8.drop 89).take 1).all (dead 7)) = true := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem check8_90 : (((roots8.drop 90).take 1).all (dead 7)) = true := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem check8_91 : (((roots8.drop 91).take 1).all (dead 7)) = true := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem check8_92 : (((roots8.drop 92).take 1).all (dead 7)) = true := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem check8_93 : (((roots8.drop 93).take 1).all (dead 7)) = true := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem check8_94 : (((roots8.drop 94).take 1).all (dead 7)) = true := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem check8_95 : (((roots8.drop 95).take 1).all (dead 7)) = true := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem check8_96 : (((roots8.drop 96).take 1).all (dead 7)) = true := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem check8_97 : (((roots8.drop 97).take 1).all (dead 7)) = true := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem check8_98 : (((roots8.drop 98).take 1).all (dead 7)) = true := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem check8_99 : (((roots8.drop 99).take 1).all (dead 7)) = true := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem check8_100 : (((roots8.drop 100).take 1).all (dead 7)) = true := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem check8_101 : (((roots8.drop 101).take 1).all (dead 7)) = true := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem check8_102 : (((roots8.drop 102).take 1).all (dead 7)) = true := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem check8_103 : (((roots8.drop 103).take 1).all (dead 7)) = true := by decide +kernel
end Whirlybird108582Sign


namespace Whirlybird108582Sign
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem end8_104 : (roots8.drop 104).all (dead 7) = true := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem end8_103 : (roots8.drop 103).all (dead 7) = true := all_next (dead 7) roots8 103 1 104 rfl check8_103 end8_104
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem end8_102 : (roots8.drop 102).all (dead 7) = true := all_next (dead 7) roots8 102 1 103 rfl check8_102 end8_103
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem end8_101 : (roots8.drop 101).all (dead 7) = true := all_next (dead 7) roots8 101 1 102 rfl check8_101 end8_102
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem end8_100 : (roots8.drop 100).all (dead 7) = true := all_next (dead 7) roots8 100 1 101 rfl check8_100 end8_101
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem end8_99 : (roots8.drop 99).all (dead 7) = true := all_next (dead 7) roots8 99 1 100 rfl check8_99 end8_100
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem end8_98 : (roots8.drop 98).all (dead 7) = true := all_next (dead 7) roots8 98 1 99 rfl check8_98 end8_99
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem end8_97 : (roots8.drop 97).all (dead 7) = true := all_next (dead 7) roots8 97 1 98 rfl check8_97 end8_98
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem end8_96 : (roots8.drop 96).all (dead 7) = true := all_next (dead 7) roots8 96 1 97 rfl check8_96 end8_97
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem end8_95 : (roots8.drop 95).all (dead 7) = true := all_next (dead 7) roots8 95 1 96 rfl check8_95 end8_96
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem end8_94 : (roots8.drop 94).all (dead 7) = true := all_next (dead 7) roots8 94 1 95 rfl check8_94 end8_95
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem end8_93 : (roots8.drop 93).all (dead 7) = true := all_next (dead 7) roots8 93 1 94 rfl check8_93 end8_94
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem end8_92 : (roots8.drop 92).all (dead 7) = true := all_next (dead 7) roots8 92 1 93 rfl check8_92 end8_93
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem end8_91 : (roots8.drop 91).all (dead 7) = true := all_next (dead 7) roots8 91 1 92 rfl check8_91 end8_92
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem end8_90 : (roots8.drop 90).all (dead 7) = true := all_next (dead 7) roots8 90 1 91 rfl check8_90 end8_91
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem end8_89 : (roots8.drop 89).all (dead 7) = true := all_next (dead 7) roots8 89 1 90 rfl check8_89 end8_90
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem end8_88 : (roots8.drop 88).all (dead 7) = true := all_next (dead 7) roots8 88 1 89 rfl check8_88 end8_89
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem end8_87 : (roots8.drop 87).all (dead 7) = true := all_next (dead 7) roots8 87 1 88 rfl check8_87 end8_88
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem end8_86 : (roots8.drop 86).all (dead 7) = true := all_next (dead 7) roots8 86 1 87 rfl check8_86 end8_87
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem end8_85 : (roots8.drop 85).all (dead 7) = true := all_next (dead 7) roots8 85 1 86 rfl check8_85 end8_86
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem end8_84 : (roots8.drop 84).all (dead 7) = true := all_next (dead 7) roots8 84 1 85 rfl check8_84 end8_85
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem end8_83 : (roots8.drop 83).all (dead 7) = true := all_next (dead 7) roots8 83 1 84 rfl check8_83 end8_84
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem end8_82 : (roots8.drop 82).all (dead 7) = true := all_next (dead 7) roots8 82 1 83 rfl check8_82 end8_83
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem end8_81 : (roots8.drop 81).all (dead 7) = true := all_next (dead 7) roots8 81 1 82 rfl check8_81 end8_82
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem end8_80 : (roots8.drop 80).all (dead 7) = true := all_next (dead 7) roots8 80 1 81 rfl check8_80 end8_81
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem end8_79 : (roots8.drop 79).all (dead 7) = true := all_next (dead 7) roots8 79 1 80 rfl check8_79 end8_80
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem end8_78 : (roots8.drop 78).all (dead 7) = true := all_next (dead 7) roots8 78 1 79 rfl check8_78 end8_79
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem end8_77 : (roots8.drop 77).all (dead 7) = true := all_next (dead 7) roots8 77 1 78 rfl check8_77 end8_78
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem end8_76 : (roots8.drop 76).all (dead 7) = true := all_next (dead 7) roots8 76 1 77 rfl check8_76 end8_77
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem end8_75 : (roots8.drop 75).all (dead 7) = true := all_next (dead 7) roots8 75 1 76 rfl check8_75 end8_76
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem end8_74 : (roots8.drop 74).all (dead 7) = true := all_next (dead 7) roots8 74 1 75 rfl check8_74 end8_75
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem end8_73 : (roots8.drop 73).all (dead 7) = true := all_next (dead 7) roots8 73 1 74 rfl check8_73 end8_74
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem end8_72 : (roots8.drop 72).all (dead 7) = true := all_next (dead 7) roots8 72 1 73 rfl check8_72 end8_73
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem end8_71 : (roots8.drop 71).all (dead 7) = true := all_next (dead 7) roots8 71 1 72 rfl check8_71 end8_72
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem end8_70 : (roots8.drop 70).all (dead 7) = true := all_next (dead 7) roots8 70 1 71 rfl check8_70 end8_71
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem end8_69 : (roots8.drop 69).all (dead 7) = true := all_next (dead 7) roots8 69 1 70 rfl check8_69 end8_70
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem end8_68 : (roots8.drop 68).all (dead 7) = true := all_next (dead 7) roots8 68 1 69 rfl check8_68 end8_69
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem end8_67 : (roots8.drop 67).all (dead 7) = true := all_next (dead 7) roots8 67 1 68 rfl check8_67 end8_68
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem end8_66 : (roots8.drop 66).all (dead 7) = true := all_next (dead 7) roots8 66 1 67 rfl check8_66 end8_67
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem end8_65 : (roots8.drop 65).all (dead 7) = true := all_next (dead 7) roots8 65 1 66 rfl check8_65 end8_66
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem end8_64 : (roots8.drop 64).all (dead 7) = true := all_next (dead 7) roots8 64 1 65 rfl check8_64 end8_65
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem end8_63 : (roots8.drop 63).all (dead 7) = true := all_next (dead 7) roots8 63 1 64 rfl check8_63 end8_64
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem end8_62 : (roots8.drop 62).all (dead 7) = true := all_next (dead 7) roots8 62 1 63 rfl check8_62 end8_63
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem end8_61 : (roots8.drop 61).all (dead 7) = true := all_next (dead 7) roots8 61 1 62 rfl check8_61 end8_62
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem end8_60 : (roots8.drop 60).all (dead 7) = true := all_next (dead 7) roots8 60 1 61 rfl check8_60 end8_61
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem end8_59 : (roots8.drop 59).all (dead 7) = true := all_next (dead 7) roots8 59 1 60 rfl check8_59 end8_60
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem end8_58 : (roots8.drop 58).all (dead 7) = true := all_next (dead 7) roots8 58 1 59 rfl check8_58 end8_59
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem end8_57 : (roots8.drop 57).all (dead 7) = true := all_next (dead 7) roots8 57 1 58 rfl check8_57 end8_58
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem end8_56 : (roots8.drop 56).all (dead 7) = true := all_next (dead 7) roots8 56 1 57 rfl check8_56 end8_57
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem end8_55 : (roots8.drop 55).all (dead 7) = true := all_next (dead 7) roots8 55 1 56 rfl check8_55 end8_56
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem end8_54 : (roots8.drop 54).all (dead 7) = true := all_next (dead 7) roots8 54 1 55 rfl check8_54 end8_55
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem end8_53 : (roots8.drop 53).all (dead 7) = true := all_next (dead 7) roots8 53 1 54 rfl check8_53 end8_54
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem end8_52 : (roots8.drop 52).all (dead 7) = true := all_next (dead 7) roots8 52 1 53 rfl check8_52 end8_53
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem end8_51 : (roots8.drop 51).all (dead 7) = true := all_next (dead 7) roots8 51 1 52 rfl check8_51 end8_52
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem end8_50 : (roots8.drop 50).all (dead 7) = true := all_next (dead 7) roots8 50 1 51 rfl check8_50 end8_51
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem end8_49 : (roots8.drop 49).all (dead 7) = true := all_next (dead 7) roots8 49 1 50 rfl check8_49 end8_50
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem end8_48 : (roots8.drop 48).all (dead 7) = true := all_next (dead 7) roots8 48 1 49 rfl check8_48 end8_49
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem end8_47 : (roots8.drop 47).all (dead 7) = true := all_next (dead 7) roots8 47 1 48 rfl check8_47 end8_48
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem end8_46 : (roots8.drop 46).all (dead 7) = true := all_next (dead 7) roots8 46 1 47 rfl check8_46 end8_47
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem end8_45 : (roots8.drop 45).all (dead 7) = true := all_next (dead 7) roots8 45 1 46 rfl check8_45 end8_46
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem end8_44 : (roots8.drop 44).all (dead 7) = true := all_next (dead 7) roots8 44 1 45 rfl check8_44 end8_45
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem end8_43 : (roots8.drop 43).all (dead 7) = true := all_next (dead 7) roots8 43 1 44 rfl check8_43 end8_44
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem end8_42 : (roots8.drop 42).all (dead 7) = true := all_next (dead 7) roots8 42 1 43 rfl check8_42 end8_43
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem end8_41 : (roots8.drop 41).all (dead 7) = true := all_next (dead 7) roots8 41 1 42 rfl check8_41 end8_42
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem end8_40 : (roots8.drop 40).all (dead 7) = true := all_next (dead 7) roots8 40 1 41 rfl check8_40 end8_41
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem end8_39 : (roots8.drop 39).all (dead 7) = true := all_next (dead 7) roots8 39 1 40 rfl check8_39 end8_40
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem end8_38 : (roots8.drop 38).all (dead 7) = true := all_next (dead 7) roots8 38 1 39 rfl check8_38 end8_39
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem end8_37 : (roots8.drop 37).all (dead 7) = true := all_next (dead 7) roots8 37 1 38 rfl check8_37 end8_38
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem end8_36 : (roots8.drop 36).all (dead 7) = true := all_next (dead 7) roots8 36 1 37 rfl check8_36 end8_37
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem end8_35 : (roots8.drop 35).all (dead 7) = true := all_next (dead 7) roots8 35 1 36 rfl check8_35 end8_36
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem end8_34 : (roots8.drop 34).all (dead 7) = true := all_next (dead 7) roots8 34 1 35 rfl check8_34 end8_35
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem end8_33 : (roots8.drop 33).all (dead 7) = true := all_next (dead 7) roots8 33 1 34 rfl check8_33 end8_34
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem end8_32 : (roots8.drop 32).all (dead 7) = true := all_next (dead 7) roots8 32 1 33 rfl check8_32 end8_33
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem end8_31 : (roots8.drop 31).all (dead 7) = true := all_next (dead 7) roots8 31 1 32 rfl check8_31 end8_32
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem end8_30 : (roots8.drop 30).all (dead 7) = true := all_next (dead 7) roots8 30 1 31 rfl check8_30 end8_31
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem end8_29 : (roots8.drop 29).all (dead 7) = true := all_next (dead 7) roots8 29 1 30 rfl check8_29 end8_30
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem end8_28 : (roots8.drop 28).all (dead 7) = true := all_next (dead 7) roots8 28 1 29 rfl check8_28 end8_29
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem end8_27 : (roots8.drop 27).all (dead 7) = true := all_next (dead 7) roots8 27 1 28 rfl check8_27 end8_28
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem end8_26 : (roots8.drop 26).all (dead 7) = true := all_next (dead 7) roots8 26 1 27 rfl check8_26 end8_27
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem end8_25 : (roots8.drop 25).all (dead 7) = true := all_next (dead 7) roots8 25 1 26 rfl check8_25 end8_26
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem end8_24 : (roots8.drop 24).all (dead 7) = true := all_next (dead 7) roots8 24 1 25 rfl check8_24 end8_25
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem end8_23 : (roots8.drop 23).all (dead 7) = true := all_next (dead 7) roots8 23 1 24 rfl check8_23 end8_24
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem end8_22 : (roots8.drop 22).all (dead 7) = true := all_next (dead 7) roots8 22 1 23 rfl check8_22 end8_23
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem end8_21 : (roots8.drop 21).all (dead 7) = true := all_next (dead 7) roots8 21 1 22 rfl check8_21 end8_22
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem end8_20 : (roots8.drop 20).all (dead 7) = true := all_next (dead 7) roots8 20 1 21 rfl check8_20 end8_21
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem end8_19 : (roots8.drop 19).all (dead 7) = true := all_next (dead 7) roots8 19 1 20 rfl check8_19 end8_20
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem end8_18 : (roots8.drop 18).all (dead 7) = true := all_next (dead 7) roots8 18 1 19 rfl check8_18 end8_19
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem end8_17 : (roots8.drop 17).all (dead 7) = true := all_next (dead 7) roots8 17 1 18 rfl check8_17 end8_18
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem end8_16 : (roots8.drop 16).all (dead 7) = true := all_next (dead 7) roots8 16 1 17 rfl check8_16 end8_17
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem end8_15 : (roots8.drop 15).all (dead 7) = true := all_next (dead 7) roots8 15 1 16 rfl check8_15 end8_16
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem end8_14 : (roots8.drop 14).all (dead 7) = true := all_next (dead 7) roots8 14 1 15 rfl check8_14 end8_15
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem end8_13 : (roots8.drop 13).all (dead 7) = true := all_next (dead 7) roots8 13 1 14 rfl check8_13 end8_14
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem end8_12 : (roots8.drop 12).all (dead 7) = true := all_next (dead 7) roots8 12 1 13 rfl check8_12 end8_13
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem end8_11 : (roots8.drop 11).all (dead 7) = true := all_next (dead 7) roots8 11 1 12 rfl check8_11 end8_12
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem end8_10 : (roots8.drop 10).all (dead 7) = true := all_next (dead 7) roots8 10 1 11 rfl check8_10 end8_11
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem end8_9 : (roots8.drop 9).all (dead 7) = true := all_next (dead 7) roots8 9 1 10 rfl check8_9 end8_10
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem end8_8 : (roots8.drop 8).all (dead 7) = true := all_next (dead 7) roots8 8 1 9 rfl check8_8 end8_9
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem end8_7 : (roots8.drop 7).all (dead 7) = true := all_next (dead 7) roots8 7 1 8 rfl check8_7 end8_8
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem end8_6 : (roots8.drop 6).all (dead 7) = true := all_next (dead 7) roots8 6 1 7 rfl check8_6 end8_7
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem end8_5 : (roots8.drop 5).all (dead 7) = true := all_next (dead 7) roots8 5 1 6 rfl check8_5 end8_6
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem end8_4 : (roots8.drop 4).all (dead 7) = true := all_next (dead 7) roots8 4 1 5 rfl check8_4 end8_5
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem end8_3 : (roots8.drop 3).all (dead 7) = true := all_next (dead 7) roots8 3 1 4 rfl check8_3 end8_4
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem end8_2 : (roots8.drop 2).all (dead 7) = true := all_next (dead 7) roots8 2 1 3 rfl check8_2 end8_3
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem end8_1 : (roots8.drop 1).all (dead 7) = true := all_next (dead 7) roots8 1 1 2 rfl check8_1 end8_2
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem end8_0 : (roots8.drop 0).all (dead 7) = true := all_next (dead 7) roots8 0 1 1 rfl check8_0 end8_1
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem impossible8 : ∀ t, (t = target ∨ t = ~~~target) → build basicOps t 8 inputs.toFinset → False :=
  refute 7 inputs (by decide) roots_ok end8_0
end Whirlybird108582Sign


namespace Whirlybird108582Join
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

private theorem binary_pay (gs : List Gate) (h : ∃ g ∈ gs, g.op = .not) :
    Whirlybird108582Sign.binaryCost gs < gs.length := by
  induction gs with
  | nil => simp at h
  | cons g gs ih =>
    unfold Whirlybird108582Sign.binaryCost
    rw [List.filter_cons]
    by_cases hg : g.op = .not
    · simp only [Whirlybird108582Sign.isBinary, hg, Bool.false_eq_true, ite_false, List.length_cons]
      exact Nat.lt_succ_of_le (List.length_filter_le _ _)
    · have ht : ∃ t ∈ gs, t.op = .not := by
        obtain ⟨t, ht, he⟩ := h
        rcases List.mem_cons.mp ht with e|ht
        · exact False.elim (hg (e ▸ he))
        · exact ⟨t, ht, he⟩
      have hp := ih ht
      unfold Whirlybird108582Sign.binaryCost at hp
      split <;> simp only [List.length_cons] <;> omega


theorem lower (s : ℕ) (h : HasCircuitSize 7
    (fun x : Fin 7 → Bool => (340282366683253975791454381737122988032 : ℕ).testBit (tableIndex x)) s) : 10 ≤ s := by
  by_contra! hs
  obtain ⟨C, hlegal, hsize, hev⟩ := h
  by_cases hn : ∃ g ∈ C.gates, g.op = .not
  · apply Whirlybird108582Sign.noSignedCap 8 Whirlybird108582Sign.impossible8 C _ _ hev
    · exact hlegal
    · have hp := binary_pay C.gates hn
      change C.gates.length ≤ s at hsize
      omega
  · apply Whirlybird108582Mono.noMonoCap 9 (Whirlybird108582Mono.impossible9 _ rfl) C _ (by omega) hev
    intro g hg
    obtain ⟨hop, hfan⟩ := hlegal g hg
    change g.op = .and ∨ g.op = .or ∨ g.op = .not at hop
    exact ⟨hop.elim Or.inl (fun hor => hor.elim Or.inr (fun he => False.elim (hn ⟨g, hg, he⟩))), hfan⟩

end Whirlybird108582Join

namespace Whirlybird108582Upper
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

def witness : Circuit := ⟨[⟨.or, [2, 4]⟩, ⟨.or, [0, 5]⟩, ⟨.and, [1, 8]⟩, ⟨.or, [7, 9]⟩, ⟨.or, [3, 4]⟩, ⟨.and, [5, 11]⟩, ⟨.or, [6, 12]⟩, ⟨.and, [10, 13]⟩, ⟨.and, [3, 6]⟩, ⟨.or, [14, 15]⟩], 16⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem upper : HasCircuitSize 7 (fun x : Fin 7 → Bool => (340282366683253975791454381737122988032 : ℕ).testBit (tableIndex x)) 10 := by
  refine ⟨witness, ?_, by decide, ?_⟩
  · letI := PEqualNP.MetaComplexity.NestedCover.gateOpDecEq
    intro g hg
    simp only [witness,List.mem_cons,List.not_mem_nil,or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
  · decide +kernel
end Whirlybird108582Upper

end PEqualNP.Outside.V_meta_108582__k10_aux

theorem PEqualNP.Outside.V_meta_108582__k10 :
  PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (340282366683253975791454381737122988032 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 10 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (340282366683253975791454381737122988032 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 10 ≤ t := by
  exact ⟨PEqualNP.Outside.V_meta_108582__k10_aux.Whirlybird108582Upper.upper, PEqualNP.Outside.V_meta_108582__k10_aux.Whirlybird108582Join.lower⟩
