import PEqualNP.Defs

namespace PEqualNP.Outside.V_meta_109693__k12
open PEqualNP.CircuitLowerBounds
abbrev Sig := BitVec 128
def zero : Sig := 0
def one : Sig := BitVec.allOnes 128
def neg (a : Sig) : Sig := ~~~a
def bin (d : Nat) (a b : Sig) : Sig :=
  if d=0 then a &&& b else if d=1 then a ||| b else if d=2 then a &&& ~~~b else ~~~a &&& b
def proper (a : Sig) : Prop := a ≠ zero ∧ a ≠ one
def allowed (u : Bool) (d : Nat) : Prop := d<2 ∨ (u=true ∧ d<4)
def flipOp (d : Nat) := if d=2 then 3 else if d=3 then 2 else d
theorem allowed_four {u d} (h : allowed u d) : d=0 ∨ d=1 ∨ (u=true ∧ d=2) ∨ (u=true ∧ d=3) := by
  rcases h with h | ⟨h,j⟩
  · omega
  · have : d=0 ∨ d=1 ∨ d=2 ∨ d=3 := by omega
    rcases this with h1 | h1 | h1 | h1
    · exact Or.inl h1
    · exact Or.inr (Or.inl h1)
    · exact Or.inr (Or.inr (Or.inl ⟨h,h1⟩))
    · exact Or.inr (Or.inr (Or.inr ⟨h,h1⟩))
theorem bin_flip {u d} (h : allowed u d) (a b : Sig) : bin d a b = bin (flipOp d) b a := by
  rcases allowed_four h with rfl | rfl | ⟨_,rfl⟩ | ⟨_,rfl⟩ <;> simp [bin,flipOp,BitVec.and_comm,BitVec.or_comm]
theorem flip_flip {u d} (h : allowed u d) : allowed u (flipOp d) ∧ flipOp (flipOp d)=d := by
  rcases allowed_four h with rfl | rfl | ⟨hu,rfl⟩ | ⟨hu,rfl⟩
  all_goals simp_all [flipOp,allowed]
def Live (u : Bool) (target : Sig) : Nat → Finset Sig → Prop
  | 0,S => S={target} ∧ proper target
  | k+1,S => ∃ (U : Finset Sig) (a b : Sig) (d : Nat), allowed u d ∧ S=insert a (insert b U) ∧
      proper a ∧ proper b ∧ a ≠ b ∧
      bin d a b ∉ insert a (insert b U) ∧ Live u target k (insert (bin d a b) U)
theorem Live.stop {u} {target : Sig} (hp : proper target) : Live u target 0 {target} := ⟨rfl,hp⟩
theorem Live.binary {u} {target : Sig} {k : Nat} {U : Finset Sig} {a b : Sig} {d : Nat} (hd : allowed u d)
    (ha : proper a) (hb : proper b) (hab : a ≠ b)
    (hfresh : bin d a b ∉ insert a (insert b U)) (tail : Live u target k (insert (bin d a b) U)) :
    Live u target (k+1) (insert a (insert b U)) :=
  ⟨U,a,b,d,hd,rfl,ha,hb,hab,hfresh,tail⟩
theorem Live.ind {u} {target : Sig} {motive : ∀ (k : Nat) (S : Finset Sig), Live u target k S → Prop}
    (stop : ∀ (hp : proper target), motive 0 {target} (Live.stop hp))
    (binary : ∀ {k : Nat} {U : Finset Sig} {a b : Sig} {d : Nat} (hd : allowed u d)
      (ha : proper a) (hb : proper b) (hab : a ≠ b)
      (hfresh : bin d a b ∉ insert a (insert b U)) (tail : Live u target k (insert (bin d a b) U)),
      motive k (insert (bin d a b) U) tail →
      motive (k+1) (insert a (insert b U)) (Live.binary hd ha hb hab hfresh tail))
    {k : Nat} {S : Finset Sig} (h : Live u target k S) : motive k S h := by
  induction k generalizing S with
  | zero =>
    obtain ⟨rfl,hp⟩ := h
    exact stop hp
  | succ k ih =>
    obtain ⟨U,a,b,d,hd,rfl,ha,hb,hab,hf,tail⟩ := h
    exact binary hd ha hb hab hf tail (ih tail)
private lemma live_proper {u target k S} (h : Live u target k S) : ∀ a ∈ S, proper a := by
  induction h using Live.ind with
  | stop hp => simpa using hp
  | binary hd ha hb hab hf _ ih =>
    simp only [Finset.forall_mem_insert]
    exact ⟨ha,hb,fun a h => ih a (Finset.mem_insert_of_mem h)⟩
private lemma live_size {u target k S} (h : Live u target k S) : S.card ≤ k+1 := by
  induction h using Live.ind with
  | stop hp => simp
  | @binary k U a b d hd ha hb hab hf _ ih =>
    have hu : bin d a b ∉ U := fun hm => hf (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hm))
    rw [Finset.card_insert_of_notMem hu] at ih
    have h1 := Finset.card_insert_le (a := a) (s := insert b U)
    have h2 := Finset.card_insert_le (a := b) (s := U)
    omega
def bit (i : Fin 128) (a : Sig) : Bool := a.getLsbD i.val
private lemma bit_zero (i) : bit i zero = false := by simp [bit,zero]
private lemma bit_one (i) : bit i one = true := by unfold bit one; rw [BitVec.getLsbD_allOnes]; simp
private lemma bit_neg (i) (a : Sig) : bit i (neg a) = !(bit i a) := by simp [bit,neg,i.isLt]
private lemma bit_bin (i d) (a b : Sig) : bit i (bin d a b) =
    (if d=0 then bit i a && bit i b else if d=1 then bit i a || bit i b else
      if d=2 then bit i a && !(bit i b) else !(bit i a) && bit i b) := by
  unfold bin
  split_ifs <;> simp [bit]
theorem bit_ext {a b : Sig} (h : ∀ i, bit i a = bit i b) : a=b :=
  BitVec.eq_of_getLsbD_eq fun j hj => h ⟨j,hj⟩
def nrm (u : Bool) (a : Sig) : Sig := if u && bit 0 a then neg a else a
theorem nrm_false (a : Sig) : nrm false a = a := rfl
theorem nrm_bit (a : Sig) : bit 0 (nrm true a) = false := by
  cases h : bit 0 a <;> simp [nrm,h,bit_neg]
theorem nrm_id {u} {a : Sig} (h : bit 0 a = false) : nrm u a = a := by simp [nrm,h]
theorem neg_neg' (a : Sig) : neg (neg a) = a := by simp [neg]
theorem nrm_neg (a : Sig) : nrm true (neg a) = nrm true a := by
  cases h : bit 0 a <;> simp [nrm,h,bit_neg,neg_neg']
theorem proper_neg {a : Sig} (h : proper (neg a)) : proper a := by
  refine ⟨?_,?_⟩
  · rintro rfl
    exact h.2 (by simp [neg,zero,one])
  · rintro rfl
    exact h.1 (by simp [neg,zero,one])
theorem proper_nrm {u} {a : Sig} (h : proper (nrm u a)) : proper a := by
  unfold nrm at h
  split at h
  · exact proper_neg h
  · exact h
def prime (d : Bool) (a b : Sig) := if d then a ||| b else a &&& b
theorem bit_prime (i) (d : Bool) (a b : Sig) : bit i (prime d a b) =
    (if d then bit i a || bit i b else bit i a && bit i b) := by cases d <;> simp [prime,bit]
theorem nrm_prime (d : Bool) (a b : Sig) :
    ∃ e, e<4 ∧ nrm true (prime d a b) = bin e (nrm true a) (nrm true b) := by
  refine ⟨if d then (if bit 0 a then (if bit 0 b then 0 else 2) else (if bit 0 b then 3 else 1))
    else (if bit 0 a then (if bit 0 b then 1 else 3) else (if bit 0 b then 2 else 0)),?_,?_⟩
  · split_ifs <;> omega
  · apply bit_ext
    intro i
    cases d <;> cases ha : bit 0 a <;> cases hb : bit 0 b <;>
      simp only [nrm,bit_prime,ha,hb,bit_bin,bit_neg,Bool.true_and,Bool.false_and,Bool.and_true,Bool.and_false,Bool.false_or,
        Bool.or_false,Bool.true_or,Bool.or_true,Bool.false_eq_true,ite_true,ite_false] <;>
      cases hx : bit i a <;> cases hy : bit i b <;> simp [hx,hy,bit_neg,bit_prime]
def gv (w : List Sig) (g : Gate) : Sig :=
  let xs := g.inputs.map (fun i => w.getD i zero)
  match g.op with
  | .and => xs.foldr (prime false) one
  | .or => xs.foldr (prime true) zero
  | .not => neg (xs.headD zero)
  | _ => zero
def execute (gs : List Gate) (w : List Sig) : List Sig :=
  gs.foldl (fun l g => l ++ [gv l g]) w
def represented (w : List Sig) (v : Sig) : Prop := v ∈ w ∨ ¬proper v
def Repr (u : Bool) (w : List Sig) (v : Sig) : Prop := represented w (nrm u v)
private lemma bin_laws (a : Sig) :
    bin 0 a one = a ∧ bin 1 a zero = a ∧
    bin 0 a zero = zero ∧ bin 1 a one = one ∧
    bin 0 a a = a ∧ bin 1 a a = a ∧ bin 2 a a = zero ∧ bin 3 a a = zero ∧ bin 2 a zero = a ∧
    bin 3 zero a = a ∧ bin 2 zero a = zero ∧ bin 3 a zero = zero ∧ bin 0 zero a = zero ∧ bin 1 zero a = a ∧
    bin 0 one a = a ∧ bin 1 one a = one := by
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩ <;> apply bit_ext <;> intro i <;>
    simp [bit_bin,bit_zero,bit_one]
private lemma neg_laws : neg zero = one ∧ neg one = zero := by simp [neg,zero,one]
private lemma operand_cases {w : List Sig} {a : Sig} (h : represented w a) :
    a = zero ∨ a = one ∨ a ∈ w ∧ proper a := by
  by_cases hz : a = zero
  · exact Or.inl hz
  by_cases ho : a = one
  · exact Or.inr (Or.inl ho)
  exact Or.inr (Or.inr ⟨h.resolve_right (fun x => x ⟨hz,ho⟩),hz,ho⟩)
def witness (u : Bool) (w : List Sig) (z : Sig) : Prop :=
  ∃ d a b, allowed u d ∧ a ∈ w ∧ b ∈ w ∧ proper a ∧ proper b ∧ a ≠ b ∧ z = bin d a b
private lemma bin_rep {u w a b} (d : Nat) (hd : allowed u d) (ha : represented w a) (hb : represented w b)
    (no : u=true → a ≠ one ∧ b ≠ one) :
    represented w (bin d a b) ∨ witness u w (bin d a b) := by
  have rz : represented w zero := Or.inr (fun h => h.1 rfl)
  have ro : represented w one := Or.inr (fun h => h.2 rfl)
  obtain ⟨a1,a2,a3,a4,a5,a6,a7,a8,a9,a10,a11,a12,a13,a14,a15,a16⟩ := bin_laws a
  obtain ⟨b1,b2,b3,b4,b5,b6,b7,b8,b9,b10,b11,b12,b13,b14,b15,b16⟩ := bin_laws b
  by_cases he : a=b
  · subst b
    left
    rcases allowed_four hd with rfl | rfl | ⟨_,rfl⟩ | ⟨_,rfl⟩
    · exact a5.symm ▸ ha
    · exact a6.symm ▸ ha
    · exact a7.symm ▸ rz
    · exact a8.symm ▸ rz
  rcases operand_cases ha with rfl | rfl | ⟨ham,hap⟩
  · left
    rcases allowed_four hd with rfl | rfl | ⟨_,rfl⟩ | ⟨_,rfl⟩
    · exact b13.symm ▸ rz
    · exact b14.symm ▸ hb
    · exact b11.symm ▸ rz
    · exact b10.symm ▸ hb
  · left
    rcases allowed_four hd with rfl | rfl | ⟨hu,rfl⟩ | ⟨hu,rfl⟩
    · exact b15.symm ▸ hb
    · exact b16.symm ▸ ro
    · exact absurd rfl (no hu).1
    · exact absurd rfl (no hu).1
  rcases operand_cases hb with rfl | rfl | ⟨hbm,hbp⟩
  · left
    rcases allowed_four hd with rfl | rfl | ⟨_,rfl⟩ | ⟨_,rfl⟩
    · exact a3.symm ▸ rz
    · exact a2.symm ▸ ha
    · exact a9.symm ▸ ha
    · exact a12.symm ▸ rz
  · left
    rcases allowed_four hd with rfl | rfl | ⟨hu,rfl⟩ | ⟨hu,rfl⟩
    · exact a1.symm ▸ ha
    · exact a4.symm ▸ ro
    · exact absurd rfl (no hu).2
    · exact absurd rfl (no hu).2
  exact Or.inr ⟨d,a,b,hd,ham,hbm,hap,hbp,he,rfl⟩
theorem norm_ne_one (a : Sig) : nrm true a ≠ one := by
  intro h
  have := nrm_bit a
  rw [h,bit_one] at this
  exact Bool.noConfusion this
theorem prime_rep {u w a b} (d : Bool) (ha : Repr u w a) (hb : Repr u w b) :
    Repr u w (prime d a b) ∨ witness u w (nrm u (prime d a b)) := by
  cases u
  · have e : prime d a b = bin (if d then 1 else 0) a b := by cases d <;> rfl
    have h := bin_rep (u:=false) (if d then 1 else 0) (Or.inl (by split <;> omega)) ha hb (by simp)
    unfold Repr
    simp only [nrm_false] at h ⊢
    rwa [e]
  · obtain ⟨e,he,eq⟩ := nrm_prime d a b
    unfold Repr
    rw [eq]
    exact bin_rep e (Or.inr ⟨rfl,he⟩) ha hb (fun _ => ⟨norm_ne_one a,norm_ne_one b⟩)
theorem repr_const {u w} {v : Sig} (h : v=zero ∨ v=one) : Repr u w v := by
  refine Or.inr fun hp => ?_
  have := proper_nrm hp
  rcases h with rfl | rfl
  · exact this.1 rfl
  · exact this.2 rfl
private lemma get_rep {u} (w : List Sig) (i : Nat) : Repr u (w.map (nrm u)) (w.getD i zero) := by
  simp only [List.getD_eq_getElem?_getD]
  cases h : w[i]? with
  | none => exact repr_const (Or.inl rfl)
  | some a => exact Or.inl (List.mem_map_of_mem (List.mem_of_getElem? h))
theorem repr_neg {w a} (h : Repr true w a) : Repr true w (neg a) := by
  unfold Repr
  rwa [nrm_neg]
def isNot (g : Gate) : Bool := match g.op with
  | .not => true
  | _ => false
private lemma gate_rep (u : Bool) (w : List Sig) (g : Gate)
    (h : g.op ∈ ({GateOp.and,GateOp.or,GateOp.not} : Set GateOp) ∧ g.inputs.length≤2)
    (mono : u=false → isNot g=false) :
    Repr u (w.map (nrm u)) (gv w g) ∨ (isNot g=false ∧ witness u (w.map (nrm u)) (nrm u (gv w g))) := by
  obtain ⟨o,l⟩ := g
  simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at h
  obtain ⟨ho,hl⟩ := h
  have prim (d : Bool) : Repr u (w.map (nrm u)) ((l.map (fun i => w.getD i zero)).foldr (prime d) (if d then zero else one)) ∨
      witness u (w.map (nrm u)) (nrm u ((l.map (fun i => w.getD i zero)).foldr (prime d) (if d then zero else one))) := by
    have unit (v : Sig) : prime d v (if d then zero else one) = v := by
      apply bit_ext
      intro i
      cases d <;> simp [bit_prime,bit_zero,bit_one]
    cases l with
    | nil => exact Or.inl (repr_const (by cases d <;> simp))
    | cons i l =>
      cases l with
      | nil =>
        simp only [List.map_cons,List.map_nil,List.foldr_cons,List.foldr_nil,unit]
        exact Or.inl (get_rep w i)
      | cons j l =>
        cases l with
        | cons a l => simp at hl
        | nil =>
          simp only [List.map_cons,List.map_nil,List.foldr_cons,List.foldr_nil,unit]
          exact prime_rep d (get_rep w i) (get_rep w j)
  rcases ho with rfl | rfl | rfl
  · exact (prim false).imp id (fun h => ⟨rfl,h⟩)
  · exact (prim true).imp id (fun h => ⟨rfl,h⟩)
  · cases u
    · exact absurd (mono rfl) (by simp [isNot])
    left
    cases l with
    | nil => exact repr_const (Or.inr (by simp [gv,neg_laws]))
    | cons i l => exact repr_neg (get_rep w i)
private lemma pull_gate {u target} {w : List Sig} {z : Sig} {k S c} (h : Live u target k S)
    (hz : represented w z ∨ (c=1 ∧ witness u w z)) (sub : ∀ a ∈ S, a ∈ w++[z]) :
    ∃ k' S', k' ≤ k+c ∧ Live u target k' S' ∧ ∀ a ∈ S', a ∈ w := by
  by_cases hm : z ∈ S
  · by_cases hw : z ∈ w
    · refine ⟨k,S,by omega,h,?_⟩
      intro a ha
      have hu : a ∈ w ∨ a = z := by simpa using sub a ha
      rcases hu with hu | rfl
      · exact hu
      · exact hw
    · have hp := live_proper h z hm
      rcases hz with hr | ⟨rfl,d,a,b,hd,ha,hb,pa,pb,hab,eq⟩
      · exact False.elim ((hr.resolve_left hw) hp)
      · subst z
        let U := S.erase (bin d a b)
        have ht : Live u target k (insert (bin d a b) U) := by simpa [U,Finset.insert_erase hm] using h
        have hu : ∀ v ∈ U, v ∈ w := by
          intro v hv
          obtain ⟨hne,hm⟩ := Finset.mem_erase.mp hv
          simpa [hne] using sub v hm
        have hf : bin d a b ∉ insert a (insert b U) := by
          intro hh
          rcases Finset.mem_insert.mp hh with eq | u
          · exact hw (eq.symm ▸ ha)
          rcases Finset.mem_insert.mp u with eq | u
          · exact hw (eq.symm ▸ hb)
          · exact hw (hu _ u)
        exact ⟨_,_,Nat.le_refl _,Live.binary hd pa pb hab hf ht,by simpa using And.intro ha (And.intro hb hu)⟩
  · refine ⟨k,S,by omega,h,?_⟩
    intro a ha
    have hn : a ≠ z := fun hh => hm (hh ▸ ha)
    simpa [hn] using sub a ha
private lemma extract {u target} (gs : List Gate) (w : List Sig)
    (legal : ∀ g ∈ gs, g.op ∈ ({GateOp.and,GateOp.or,GateOp.not} : Set GateOp) ∧ g.inputs.length≤2)
    (mono : u=false → ∀ g ∈ gs, isNot g=false)
    (hp : proper target) (hout : target ∈ (execute gs w).map (nrm u)) :
    ∃ k S, k ≤ gs.countP (fun g => !isNot g) ∧ Live u target k S ∧ ∀ a ∈ S, a ∈ w.map (nrm u) := by
  induction gs generalizing w with
  | nil => exact ⟨0,{target},by simp,Live.stop hp,by simpa [execute] using hout⟩
  | cons g gs ih =>
    obtain ⟨k,S,hk,ht,hs⟩ := ih (w++[gv w g]) (fun a ha => legal a (by simp [ha]))
      (fun hu a ha => mono hu a (by simp [ha])) hout
    have rep := gate_rep u w g (legal g (by simp)) (fun hu => mono hu g (by simp))
    rw [List.map_append] at hs
    have rep' : represented (w.map (nrm u)) (nrm u (gv w g)) ∨
        ((if isNot g then 0 else 1)=1 ∧ witness u (w.map (nrm u)) (nrm u (gv w g))) :=
      rep.imp id (fun h => ⟨by simp [h.1],h.2⟩)
    obtain ⟨l,T,hl,hu,hT⟩ := pull_gate ht rep' hs
    refine ⟨l,T,?_,hu,hT⟩
    rw [List.countP_cons]
    cases hn : isNot g <;> simp [hn] at hl ⊢ <;> omega
private lemma b_read (i) (w : List Sig) (j : Nat) :
    (w.map (bit i)).getD j false = bit i (w.getD j zero) := by
  simp only [List.getD_eq_getElem?_getD,List.getElem?_map]
  cases w[j]? with
  | none => exact (bit_zero _).symm
  | some a => rfl
private lemma run_bit (i) (g : Gate) (w : List Sig)
    (hg : g.op ∈ ({GateOp.and,GateOp.or,GateOp.not} : Set GateOp)) :
    bit i (gv w g) = g.op.eval (g.inputs.map fun j => (w.map (bit i)).getD j false) := by
  obtain ⟨o,l⟩ := g
  simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at hg
  simp only [b_read]
  rcases hg with rfl | rfl | rfl
  · induction l with
    | nil => exact bit_one _
    | cons a l ih =>
      change bit i (prime false _ _) = (_ && _)
      rw [bit_prime]; exact congrArg (fun x => bit i (w.getD a zero) && x) ih
  · induction l with
    | nil => exact bit_zero _
    | cons a l ih =>
      change bit i (prime true _ _) = (_ || _)
      rw [bit_prime]; exact congrArg (fun x => bit i (w.getD a zero) || x) ih
  · cases l with
    | nil =>
      change bit i (neg zero) = !false
      rw [bit_neg,bit_zero]
    | cons a l => exact bit_neg _ _
private lemma execute_bits (gs : List Gate) (i) (w : List Sig)
    (hg : ∀ g ∈ gs, g.op ∈ ({GateOp.and,GateOp.or,GateOp.not} : Set GateOp)) :
    (execute gs w).map (bit i) =
    gs.foldl (fun (l : List Bool) g => l++[g.op.eval (g.inputs.map fun j => l.getD j false)]) (w.map (bit i)) := by
  induction gs generalizing w with
  | nil => rfl
  | cons g gs ih =>
    change (execute gs (w++[gv w g])).map _ = _
    rw [ih _ (fun a ha => hg a (by simp [ha]))]
    simp only [List.foldl_cons,List.map_append,List.map_singleton,run_bit i g w (hg g (by simp))]
abbrev Wire (R : Type) := R → Bool
def inv {R} (a : Wire R) : Wire R := fun r => !(a r)
def combine {R} (isOr : Bool) (a b : Wire R) : Wire R :=
  if isOr then fun r => a r || b r else fun r => a r && b r
def comb {R} (d : Nat) (a b : Wire R) : Wire R :=
  if d=0 then combine false a b else if d=1 then combine true a b else
    if d=2 then combine false a (inv b) else combine false (inv a) b
def Constant {R} (a : Wire R) : Prop := ∃ b : Bool, a = fun _ => b
noncomputable def cost {R} (a : Wire R) : Nat := by
  classical exact if Constant a then 1 else 0
noncomputable def mass {R} (xs : List (Wire R)) : Nat := (xs.map cost).sum
def Available {R} (u : Bool) (pool : List (Wire R)) (v : Wire R) : Prop :=
  v ∈ pool ∨ Constant v ∨ (u=true ∧ inv v ∈ pool)
def supply {R} (u : Bool) (pool xs : List (Wire R)) := ∀ a ∈ xs, Available u pool a
def Reach {R} (u : Bool) (roots : List (Wire R)) : Nat → List (Wire R) → Prop
  | 0,b => b=roots
  | p+1,c => ∃ (op : Bool) (bank : List (Wire R)) (a b : Wire R), Reach u roots p bank ∧ Available u bank a ∧
      Available u bank b ∧ c=combine op a b :: bank
theorem Reach.start {R u} {roots : List (Wire R)} : Reach u roots 0 roots := rfl
theorem Reach.two {R u} {roots : List (Wire R)} {p bank a b} (op : Bool) (h : Reach u roots p bank)
    (ha : Available u bank a) (hb : Available u bank b) : Reach u roots (p+1) (combine op a b :: bank) :=
  ⟨op,bank,a,b,h,ha,hb,rfl⟩
theorem Reach.ind {R u} {roots : List (Wire R)} {motive : ∀ p bank, Reach u roots p bank → Prop}
    (start : motive 0 roots Reach.start)
    (two : ∀ {p bank a b} (op : Bool) (h : Reach u roots p bank) (ha : Available u bank a)
      (hb : Available u bank b), motive p bank h →
      motive (p+1) (combine op a b :: bank) (Reach.two op h ha hb))
    {p bank} (h : Reach u roots p bank) : motive p bank h := by
  induction p generalizing bank with
  | zero =>
    obtain rfl := h
    exact start
  | succ p ih =>
    obtain ⟨op,bank,a,b,h,ha,hb,rfl⟩ := h
    exact two op h ha hb (ih h)
def kept {α : Type} (save : Bool) (x : α) (xs : List α) := if save then x::xs else xs
def Run {R} (u : Bool) (goal : Wire R) : Nat → List (Wire R) → Prop
  | 0,zs => List.Perm [goal] zs
  | s+1,zs => ∃ (op : Nat) (ka kb : Bool) (a b : Wire R) (rest : List (Wire R)), allowed u op ∧ (a::b::rest).Perm zs ∧
      Run u goal s (comb op a b :: kept ka a (kept kb b rest))
theorem Run.stop {R u} {goal : Wire R} : Run u goal 0 [goal] := List.Perm.refl _
theorem Run.perm {R u} {goal : Wire R} {s : Nat} {xs zs : List (Wire R)} (p : xs.Perm zs)
    (h : Run u goal s xs) : Run u goal s zs := by
  cases s with
  | zero => exact List.Perm.trans h p
  | succ s =>
    obtain ⟨op,ka,kb,a,b,rest,hd,q,h⟩ := h
    exact ⟨op,ka,kb,a,b,rest,hd,q.trans p,h⟩
theorem Run.two {R u} {goal : Wire R} {s : Nat} {a b : Wire R} {rest : List (Wire R)} (op : Nat) (hd : allowed u op) (ka kb : Bool)
    (h : Run u goal s (comb op a b :: kept ka a (kept kb b rest))) : Run u goal (s+1) (a::b::rest) :=
  ⟨op,ka,kb,a,b,rest,hd,List.Perm.refl _,h⟩
theorem Run.ind {R u} {goal : Wire R} {motive : ∀ s ws, Run u goal s ws → Prop}
    (stop : motive 0 [goal] Run.stop)
    (perm : ∀ {s xs zs} (p : List.Perm xs zs) (h : Run u goal s xs), motive s xs h → motive s zs (Run.perm p h))
    (two : ∀ {s a b rest} (op : Nat) (hd : allowed u op) (ka kb : Bool) (h : Run u goal s (comb op a b :: kept ka a (kept kb b rest))),
      motive s _ h → motive (s+1) (a::b::rest) (Run.two op hd ka kb h))
    {s ws} (h : Run u goal s ws) : motive s ws h := by
  induction s generalizing ws with
  | zero => exact perm h Run.stop stop
  | succ s ih =>
    obtain ⟨op,ka,kb,a,b,rest,hd,p,h⟩ := h
    exact perm p (Run.two op hd ka kb h) (two op hd ka kb h (ih h))
theorem mass_cons {R} (a : Wire R) (xs) : mass (a::xs)=cost a + mass xs := by
  simp [mass]
theorem mass_kept {R} (a : Wire R) (xs) (k : Bool) : mass xs ≤ mass (kept k a xs) := by
  cases k <;> simp [kept,mass_cons]
theorem inv_constant {R} {a : Wire R} (h : Constant a) : Constant (inv a) := by
  obtain ⟨v,rfl⟩ := h
  exact ⟨!v,rfl⟩
theorem inv_inv' {R} (a : Wire R) : inv (inv a)=a := by
  funext r
  simp [inv]
theorem cost_inv {R} (a : Wire R) : cost (inv a)=cost a := by
  have : Constant (inv a) ↔ Constant a := ⟨fun h => inv_inv' a ▸ inv_constant h,inv_constant⟩
  by_cases h : Constant a
  · simp only [cost,if_pos h,if_pos (this.mpr h)]
  · simp only [cost,if_neg h,if_neg (fun x => h (this.mp x))]
theorem avail_inv {R u} {bank : List (Wire R)} {a} (hu : u=true) (h : Available u bank a) : Available u bank (inv a) := by
  rcases h with h | h | ⟨_,h⟩
  · exact Or.inr (Or.inr ⟨hu,(inv_inv' a).symm ▸ h⟩)
  · exact Or.inr (Or.inl (inv_constant h))
  · exact Or.inl h
theorem both_constant {R} {a b : Wire R} (op) (h : Constant a) (g : Constant b) :
    Constant (combine op a b) := by
  obtain ⟨v,rfl⟩ := h
  obtain ⟨w,rfl⟩ := g
  cases op <;> exact ⟨_,rfl⟩
theorem from_constant {R u} (op) {a b : Wire R} {bank}
    (h : Constant a ∨ Constant b) (ha : Available u bank a) (hb : Available u bank b) :
    Available u bank (combine op a b) := by
  rcases h with ⟨v,rfl⟩ | ⟨v,rfl⟩
  · cases op <;> cases v
    · exact Or.inr (Or.inl ⟨false, by funext x; simp [combine]⟩)
    · simpa [combine] using hb
    · simpa [combine] using hb
    · exact Or.inr (Or.inl ⟨true, by funext x; simp [combine]⟩)
  · cases op <;> cases v
    · exact Or.inr (Or.inl ⟨false, by funext x; simp [combine]⟩)
    · simpa [combine] using ha
    · simpa [combine] using ha
    · exact Or.inr (Or.inl ⟨true, by funext x; simp [combine]⟩)
theorem available_cons {R u} {bank v} (w : Wire R) (h : Available u bank v) :
    Available u (w::bank) v :=
  h.imp (List.mem_cons_of_mem _) (Or.imp id (And.imp id (List.mem_cons_of_mem _)))
theorem extend_two {R u} (roots : List (Wire R)) {p bank a b} (op) (hp : Reach u roots p bank)
    (ha : Available u bank a) (hb : Available u bank b) :
    ∃ q next, Reach u roots q next ∧ Available u next (combine op a b) ∧
        (∀ v, Available u bank v → Available u next v) ∧
        q+cost a+cost b ≤ p+1+cost (combine op a b) := by
  classical
  by_cases c : Constant a ∨ Constant b
  · refine ⟨p,bank,hp,from_constant op c ha hb,fun _ h => h,?_⟩
    by_cases ca : Constant a <;> by_cases cb : Constant b
    · simp [cost,ca,cb,both_constant op ca cb]
    · simp [cost,ca,cb]
    · simp [cost,ca,cb]
    · exact False.elim (c.elim ca cb)
  · have ca : ¬Constant a := fun h => c (Or.inl h)
    have cb : ¬Constant b := fun h => c (Or.inr h)
    exact ⟨p+1,_,Reach.two op hp ha hb,Or.inl (by simp),fun _ h => available_cons _ h,
      by simp [cost,ca,cb]⟩
theorem comb_prime {R u} {bank : List (Wire R)} {d a b} (hd : allowed u d) (ha : Available u bank a) (hb : Available u bank b) :
    ∃ op x y, comb d a b=combine op x y ∧ Available u bank x ∧ Available u bank y ∧ cost x=cost a ∧ cost y=cost b := by
  rcases allowed_four hd with rfl | rfl | ⟨hu,rfl⟩ | ⟨hu,rfl⟩
  · exact ⟨false,a,b,rfl,ha,hb,rfl,rfl⟩
  · exact ⟨true,a,b,rfl,ha,hb,rfl,rfl⟩
  · exact ⟨false,a,inv b,rfl,ha,avail_inv hu hb,rfl,cost_inv b⟩
  · exact ⟨false,inv a,b,rfl,avail_inv hu ha,hb,cost_inv a,rfl⟩
theorem extend_comb {R u} (roots : List (Wire R)) {p bank a b} (d) (hd : allowed u d) (hp : Reach u roots p bank)
    (ha : Available u bank a) (hb : Available u bank b) :
    ∃ q next, Reach u roots q next ∧ Available u next (comb d a b) ∧
        (∀ v, Available u bank v → Available u next v) ∧
        q+cost a+cost b ≤ p+1+cost (comb d a b) := by
  obtain ⟨op,x,y,e,hx,hy,cx,cy⟩ := comb_prime hd ha hb
  rw [e,←cx,←cy]
  exact extend_two roots op hp hx hy
theorem mem_kept {α : Type} {k : Bool} {x a : α} {xs} (h : x ∈ kept k a xs) :
    x=a ∨ x∈xs := by cases k <;> simp_all [kept]
theorem contraction {R u} {goal : Wire R} (nc : ¬Constant goal) {s ws}
    (h : Run u goal s ws) (roots : List (Wire R)) {p bank}
    (hp : Reach u roots p bank) (hs : supply u bank ws) :
    ∃ q next, Reach u roots q next ∧ Available u next goal ∧ q+mass ws ≤ p+s := by
  classical
  induction h using Run.ind generalizing p bank with
  | stop =>
    exact ⟨p,bank,hp,hs _ (by simp),by simp [mass,cost,nc]⟩
  | perm eq _ ih =>
    have hsub : supply u bank _ := fun v hv => hs v (eq.mem_iff.mp hv)
    obtain ⟨q,W,hW,hv,hl⟩ := ih hp hsub
    exact ⟨q,W,hW,hv,by simpa only [mass,←(eq.map cost).sum_eq] using hl⟩
  | @two s a b rest op hd ka kb _ ih =>
    obtain ⟨r,T,hT,hz,inc,le⟩ := extend_comb roots op hd hp (hs a (by simp)) (hs b (by simp))
    have ht : supply u T (comb op a b :: kept ka a (kept kb b rest)) := by
      intro v h
      rcases List.mem_cons.mp h with rfl | hh
      · exact hz
      · apply inc v
        apply hs
        rcases mem_kept hh with rfl | hh
        · simp
        · exact List.mem_cons_of_mem _ (List.mem_cons.mpr (mem_kept hh))
    obtain ⟨q,W,hW,hv,hl⟩ := ih hT ht
    have hlen := mass_kept a (kept kb b rest) ka
    have hlen' := mass_kept b rest kb
    rw [mass_cons] at hl
    refine ⟨q,W,hW,hv,?_⟩
    rw [mass_cons,mass_cons]
    omega
def restrictRows {R S : Type} (rows : S → R) (a : Wire R) : Wire S :=
  fun r => a (rows r)
theorem restrict_kept {R S : Type} (rows : S → R) (k : Bool) (a : Wire R) (ws) :
    (kept k a ws).map (restrictRows rows) =
    kept k (restrictRows rows a) (ws.map (restrictRows rows)) := by
  cases k <;> simp [kept]
theorem restrict_comb {R S : Type} (rows : S → R) (d) (a b : Wire R) :
    restrictRows rows (comb d a b) = comb d (restrictRows rows a) (restrictRows rows b) := by
  unfold comb
  split_ifs <;> rfl
theorem restrict_run {R S : Type} {u} (rows : S → R) {goal s ws} (h : Run u goal s ws) :
    Run u (restrictRows rows goal) s (ws.map (restrictRows rows)) := by
  induction h using Run.ind with
  | stop => exact Run.stop
  | perm p _ ih => exact Run.perm (p.map _) ih
  | two op hd ka kb _ ih =>
    simp only [List.map_cons,restrict_kept,restrict_comb] at ih ⊢
    exact Run.two op hd ka kb ih
theorem projected_bound {R S : Type} {u} (rows : S → R) {goal s ws} (h : Run u goal s ws)
    (nc : ¬Constant (restrictRows rows goal)) {roots : List (Wire S)} {p bank L}
    (hp : Reach u roots p bank) (hs : supply u bank (ws.map (restrictRows rows)))
    (hl : ∀ q bs, Reach u roots q bs → Available u bs (restrictRows rows goal) → L ≤ q) :
    L + mass (ws.map (restrictRows rows)) ≤ p+s := by
  obtain ⟨q,bs,hq,ht,hle⟩ := contraction nc (restrict_run rows h) roots hp hs
  have hqle := hl q bs hq ht
  omega
abbrev Row := Fin 128
def observe (a : Sig) : Wire Row := fun r => bit r a
def table (f : Wire Row) : Sig :=
  (BitVec.ofBoolListLE (List.ofFn f)).cast (List.length_ofFn)
theorem bit_table (f : Wire Row) (r : Row) : bit r (table f) = f r := by
  simp only [bit,table,BitVec.getLsbD_cast,BitVec.getLsbD_ofBoolListLE,List.getD_eq_getElem?_getD,List.getElem?_ofFn]; simp [r.isLt]
theorem table_observe (v : Sig) : table (observe v) = v := by
  apply BitVec.eq_of_getLsbD_eq
  intro j hj
  exact bit_table (observe v) ⟨j,hj⟩
theorem observe_table (f : Wire Row) : observe (table f) = f := by
  funext r
  exact bit_table f r
theorem obs_neg (a : Sig) : observe (neg a) = inv (observe a) := by
  funext r
  exact bit_neg _ _
theorem obs_bin (d : Nat) (a b : Sig) :
    observe (bin d a b) = comb d (observe a) (observe b) := by
  funext r
  simp only [observe,bit_bin,comb]
  split_ifs <;> rfl
theorem map_kept {α β : Type} (f : α → β) (d : Bool) (a : α) (l : List α) :
    (kept d a l).map f = kept d (f a) (l.map f) := by cases d <;> rfl
theorem kept_nd {α : Type} (k : Bool) (a : α) (l : List α)
    (hn : l.Nodup) (ha : a ∉ l) : (kept k a l).Nodup := by cases k <;> simp [kept,hn,ha]
theorem kept_fin (k : Bool) (a : Sig) (l : List Sig) :
    (kept k a l).toFinset = if k then insert a l.toFinset else l.toFinset := by
  cases k <;> simp [kept]
theorem list_run {u} {T : Sig} {k S} (h : Live u T k S) (v : List Sig)
    (hv : v.Nodup) (eqv : v.toFinset = S) : Run u (observe T) k (v.map observe) := by
  classical
  induction h using Live.ind generalizing v with
  | stop hp =>
    have eq : [T].Perm v := by
      apply List.perm_of_nodup_nodup_toFinset_eq (by simp) hv
      simpa [eqv]
    exact Run.perm (eq.map _) Run.stop
  | @binary k U a b d hd ha hb hab fresh _ ih =>
    let rest := ((U.erase a).erase b).toList
    let ka := decide (a ∈ U)
    let kb := decide (b ∈ U)
    let mid := kept kb b rest
    let tail := kept ka a mid
    have er : rest.toFinset = (U.erase a).erase b := by simp [rest]
    have ar : a ∉ rest := by simp [rest]
    have br : b ∉ rest := by simp [rest]
    have hr : rest.Nodup := Finset.nodup_toList _
    have bm := kept_nd kb b rest hr br
    have am : a ∉ mid := by cases h : kb <;> simp [mid,kept,h,hab,ar]
    have nd := kept_nd ka a mid bm am
    have ht : tail.toFinset = U := by
      change (kept ka a (kept kb b rest)).toFinset = U
      rw [kept_fin,kept_fin,er]
      ext j
      by_cases aa : a ∈ U <;> by_cases bb : b ∈ U <;> by_cases aj : j=a <;>
        by_cases bj : j=b <;> simp_all [ka,kb]
    have hf : bin d a b ∉ tail := by
      intro hz
      exact fresh (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (ht ▸ List.mem_toFinset.mpr hz)))
    have progress := ih (bin d a b::tail) (List.nodup_cons.mpr ⟨hf,nd⟩) (by simp [ht])
    change Run _ _ _ ((bin d a b::kept ka a (kept kb b rest)).map observe) at progress
    rw [List.map_cons,map_kept,map_kept,obs_bin] at progress
    have perm : (a::b::rest).Perm v := by
      apply List.perm_of_nodup_nodup_toFinset_eq (by simp [hab,ar,br,hr]) hv
      ext j
      by_cases ja : j=a <;> by_cases jb : j=b <;> simp_all [er]
    exact Run.perm (perm.map _) (Run.two d hd ka kb progress)
theorem table_inv (f : Wire Row) : table (inv f) = neg (table f) := by
  rw [←table_observe (neg (table f)),obs_neg,observe_table]
theorem table_prime (d : Bool) (f g : Wire Row) :
    table (combine d f g) = prime d (table f) (table g) := by
  apply bit_ext
  intro r
  rw [bit_table,bit_prime,bit_table,bit_table]
  cases d <;> rfl
theorem available_rep {u} {bank : List (Wire Row)} {a} (h : Available u bank a) :
    Repr u ((bank.map table).map (nrm u)) (table a) := by
  rcases h with hm | ⟨b,rfl⟩ | ⟨rfl,hm⟩
  · exact Or.inl (List.mem_map_of_mem (List.mem_map_of_mem hm))
  · apply repr_const
    cases b
    · exact Or.inl (bit_ext fun i => (bit_table _ i).trans (bit_zero i).symm)
    · exact Or.inr (bit_ext fun i => (bit_table _ i).trans (bit_one i).symm)
  · have := table_inv a
    refine Or.inl ?_
    rw [←nrm_neg,←this]
    exact List.mem_map_of_mem (List.mem_map_of_mem hm)
theorem reach_live_sub {u} {roots : List (Wire Row)} {p bank}
    (h : Reach u roots p bank) {T k S} (run : Live u T k S)
    (sub : ∀ a ∈ S, a ∈ (bank.map table).map (nrm u)) :
    ∃ l V, l ≤ p+k ∧ Live u T l V ∧ ∀ a ∈ V, a ∈ (roots.map table).map (nrm u) := by
  induction h using Reach.ind generalizing k S with
  | start => exact ⟨k,S,by omega,run,sub⟩
  | @two p bank a b d h ha hb ih =>
    rw [List.map_cons,List.map_cons,table_prime] at sub
    have rep := prime_rep d (available_rep ha) (available_rep hb)
    obtain ⟨k',S',hk,run',sub'⟩ := pull_gate (c:=1) run (rep.imp id (fun h => ⟨rfl,h⟩))
      (fun a hm => by simpa [or_comm] using sub a hm)
    obtain ⟨l,V,hl,hr,hs⟩ := ih run' sub'
    exact ⟨l,V,by omega,hr,hs⟩
def plainWord (a : Sig) : Bool := !(bit 0 a)
theorem nrm_map {u} {w : List Sig} (h : w.all plainWord=true) : w.map (nrm u)=w := by
  have e : w.map (nrm u) = w.map id := by
    apply List.map_congr_left
    intro a ha
    exact nrm_id (by simpa [plainWord] using List.all_eq_true.mp h a ha)
  rw [e,List.map_id]
theorem reach_live {u} {roots : List Sig} {p bank T} (hp : proper T) (nT : plainWord T=true) (nR : roots.all plainWord=true)
    (h : Reach u (roots.map observe) p bank) (hit : Available u bank (observe T)) :
    ∃ k S, k ≤ p ∧ Live u T k S ∧ ∀ a ∈ S, a ∈ roots := by
  have hm := available_rep hit
  rw [table_observe] at hm
  unfold Repr at hm
  rw [nrm_id (by simpa [plainWord] using nT)] at hm
  have mem := hm.resolve_right (fun hn => hn hp)
  obtain ⟨l,V,hl,hr,hs⟩ := reach_live_sub h (Live.stop hp) (by simpa using mem)
  refine ⟨l,V,by omega,hr,?_⟩
  have e : (roots.map observe).map table = roots := by simp [List.map_map,Function.comp_def,table_observe]
  rw [e,nrm_map nR] at hs
  exact hs
theorem live_row_difference {u T k S} (h : Live u T k S) {r s : Row}
    (diff : bit r T ≠ bit s T) : ∃ a ∈ S, bit r a ≠ bit s a := by
  induction h using Live.ind with
  | stop hp => exact ⟨_,by simp,diff⟩
  | @binary k U a b d hd ha hb hab hf _ ih =>
    obtain ⟨v,hv,hd⟩ := ih
    rcases Finset.mem_insert.mp hv with rfl | hu
    · by_cases aeq : bit r a = bit s a
      · refine ⟨b,by simp,?_⟩
        intro beq
        exact hd (by rw [bit_bin,bit_bin,aeq,beq])
      · exact ⟨a,by simp,aeq⟩
    · exact ⟨v,Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hu),hd⟩
theorem raw_required {u T k S} (h : Live u T k S) (roots : List Sig) (a : Sig)
    (sub : ∀ v ∈ S, v ∈ roots) (r s : Row) (diff : bit r T ≠ bit s T)
    (isolated : ∀ v ∈ roots, v ≠ a → bit r v = bit s v) : a ∈ S := by
  obtain ⟨v,hv,hd⟩ := live_row_difference h diff
  by_cases veq : v=a
  · simpa [veq] using hv
  · exact False.elim (hd (isolated v (sub v hv) veq))
def rename (f : Row → Row) (a : Sig) := table fun r => bit (f r) a
theorem bit_rename (f : Row → Row) (a : Sig) (r : Row) :
    bit r (rename f a) = bit (f r) a := bit_table _ _
theorem observe_rename (f : Row → Row) (a : Sig) :
    observe (rename f a) = restrictRows f (observe a) := by funext r; exact bit_rename f a r
theorem rename_bin (f : Row → Row) (d : Nat) (a b : Sig) :
    rename f (bin d a b) = bin d (rename f a) (rename f b) := by
  apply bit_ext
  intro r
  simp only [bit_rename,bit_bin]
theorem rename_inj (f : Row → Row) (onto : Function.Surjective f) :
    Function.Injective (rename f) := by
  intro a b h
  apply BitVec.eq_of_getLsbD_eq
  intro j hj
  obtain ⟨r,hr⟩ := onto ⟨j,hj⟩
  have he := congrArg (bit r) h
  change bit ⟨j,hj⟩ a = bit ⟨j,hj⟩ b
  rw [bit_rename,bit_rename,hr] at he
  exact he
theorem rename_constants (f : Row → Row) : rename f zero = zero ∧ rename f one = one := by
  constructor <;> apply BitVec.eq_of_getLsbD_eq <;> intro j hj
  · exact (bit_rename f zero ⟨j,hj⟩).trans ((bit_zero _).trans (bit_zero ⟨j,hj⟩).symm)
  · exact (bit_rename f one ⟨j,hj⟩).trans ((bit_one _).trans (bit_one ⟨j,hj⟩).symm)
theorem live_rename {u T k S} (h : Live u T k S) (f : Row → Row) (onto : Function.Surjective f) :
    Live u (rename f T) k (S.image (rename f)) := by
  have inj := rename_inj f onto
  obtain ⟨fz,fo⟩ := rename_constants f
  have pp (v) (p : proper v) : proper (rename f v) :=
    ⟨fun e => p.1 (inj (e.trans fz.symm)),fun e => p.2 (inj (e.trans fo.symm))⟩
  induction h using Live.ind with
  | stop hp => simpa using Live.stop (pp _ hp)
  | @binary k U a b d hd ha hb hab hf _ ih =>
    have fresh : rename f (bin d a b) ∉ (insert a (insert b U)).image (rename f) := by
      intro hm
      obtain ⟨v,hv,eq⟩ := Finset.mem_image.mp hm
      exact hf (inj eq ▸ hv)
    simp only [Finset.image_insert,rename_bin] at fresh ih ⊢
    exact Live.binary hd (pp _ ha) (pp _ hb) (fun hh => hab (inj hh)) fresh ih
theorem mono_row_difference {u T k S} (h : Live u T k S) (none : u=false) {r s : Row}
    (pos : bit r T = true) (negRow : bit s T = false) :
    ∃ a ∈ S, bit r a = true ∧ bit s a = false := by
  induction h using Live.ind with
  | stop hp => exact ⟨_,by simp,pos,negRow⟩
  | @binary k U a b d hd ha hb hab hf _ ih =>
    obtain ⟨v,hv,hp,hn⟩ := ih
    rcases Finset.mem_insert.mp hv with rfl | hu
    · rw [bit_bin] at hp hn
      subst none
      rcases allowed_four hd with rfl | rfl | ⟨h,_⟩ | ⟨h,_⟩
      · cases p : bit r a <;> cases q : bit s a <;> cases u : bit r b <;> cases z : bit s b <;> simp_all
      · cases p : bit r a <;> cases q : bit s a <;> cases u : bit r b <;> cases z : bit s b <;> simp_all
      · exact Bool.noConfusion h
      · exact Bool.noConfusion h
    · exact ⟨v,Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hu),hp,hn⟩
def Lower (u : Bool) (roots : List Sig) (T : Sig) (L : Nat) : Prop :=
  ∀ p bank, Reach u (roots.map observe) p bank → Available u bank (observe T) → L ≤ p
theorem reach_up {R u} {roots : List (Wire R)} {p bank} (h : Reach false roots p bank) : Reach u roots p bank := by
  have up {bank : List (Wire R)} {a} (h : Available false bank a) : Available u bank a :=
    h.imp id (Or.imp id (fun h => Bool.noConfusion h.1))
  induction h using Reach.ind with
  | start => exact Reach.start
  | two op h ha hb ih => exact Reach.two op ih (up ha) (up hb)
theorem lower_down {u roots T L} (h : Lower true roots T L) : Lower u roots T L := by
  cases u
  · exact fun p bank hr ha => h p bank (reach_up hr) (ha.imp id (Or.imp id (fun h => Bool.noConfusion h.1)))
  · exact h
def Impossible (u : Bool) (T : Sig) (cap : Nat) (S : Finset Sig) : Prop :=
  ∀ k, k ≤ cap → ¬Live u T k S
def Essential (T : Sig) (roots : List Sig) (a : Sig) : Prop :=
  ∃ r s : Row, bit r T ≠ bit s T ∧ ∀ v ∈ roots, v ≠ a → bit r v = bit s v
theorem lower_impossible {u roots T L} (hp : proper T) (nT : plainWord T=true) (nR : roots.all plainWord=true)
    (essential : ∀ a ∈ roots, Essential T roots a)
    (noRun : Impossible u T L roots.toFinset) : Lower u roots T (L+1) := by
  intro p bank h ha
  obtain ⟨k,S,hk,run,hs⟩ := reach_live hp nT nR h ha
  have he : roots.toFinset = S := by
    ext a
    rw [List.mem_toFinset]
    refine ⟨fun hm => ?_,hs a⟩
    obtain ⟨r,s,hd,iso⟩ := essential _ hm
    exact raw_required run roots a hs r s hd iso
  by_contra! small
  exact noRun k (by omega) (he.symm ▸ run)
theorem observe_proper {v : Sig} (hv : proper v) : ¬Constant (observe v) := by
  rintro ⟨b,h⟩
  have hr : Repr false [] v := by
    apply repr_const
    cases b
    · exact Or.inl (bit_ext fun i => (congrFun h i).trans (bit_zero i).symm)
    · exact Or.inr (bit_ext fun i => (congrFun h i).trans (bit_one i).symm)
  have hr' : represented [] v := hr
  exact (hr'.resolve_left (by simp)) hv
theorem mass_append {R} (a b : List (Wire R)) : mass (a++b) = mass a + mass b := by
  simp [mass]
theorem mass_constants {R} (xs : List (Wire R)) (hc : ∀ x ∈ xs, Constant x) :
    mass xs = xs.length := by
  induction xs with
  | nil => simp [mass]
  | cons a xs ih =>
    have ha := hc a (by simp)
    simp only [mass_cons,List.length_cons,cost,if_pos ha,ih (fun x hx => hc x (by simp [hx]))]
    omega
theorem lower_slice {u} {roots other : List Sig} {T G : Sig} (pT : proper T) (nT : plainWord T=true) (nR : roots.all plainWord=true) (pG : proper G)
    (r : Row → Row) (eq : rename r T = G)
    (covered : ∀ a ∈ roots, Available u (other.map observe) (observe (rename r a)))
    (singles : Finset Sig) (necessary : ∀ a ∈ singles, Essential T roots a)
    (constant : ∀ a ∈ singles, Constant (observe (rename r a)))
    (L : Nat) (prior : Lower u other G L) : Lower u roots T (L + singles.card) := by
  classical
  intro p bank hh ha
  obtain ⟨k,S,hk,run,sub⟩ := reach_live pT nT nR hh ha
  have subS : singles ⊆ S := by
    intro a hs
    obtain ⟨i,j,hd,hiso⟩ := necessary a hs
    exact raw_required run roots a sub i j hd hiso
  let front := singles.toList ++ (S \ singles).toList
  have nd : front.Nodup := by
    simp only [front,List.nodup_append]
    refine ⟨Finset.nodup_toList _,Finset.nodup_toList _,?_⟩
    intro a ha b hb he
    subst b
    exact (Finset.mem_sdiff.mp (Finset.mem_toList.mp hb)).2 (Finset.mem_toList.mp ha)
  have fe : front.toFinset=S := by ext a; simp [front,Finset.union_sdiff_of_subset subS]
  have run' := list_run run front nd fe
  have gc : restrictRows r (observe T) = observe G := (observe_rename _ _).symm.trans (congrArg observe eq)
  have supp : supply u (other.map observe) ((front.map observe).map (restrictRows r)) := by
    intro v hv
    obtain ⟨_,hm,rfl⟩ := List.mem_map.mp hv
    obtain ⟨a,hmem,rfl⟩ := List.mem_map.mp hm
    rw [←observe_rename]
    exact covered a (sub _ (fe ▸ List.mem_toFinset.mpr hmem))
  have bound := projected_bound r run' (gc ▸ observe_proper pG) Reach.start supp
    (L:=L) (gc ▸ prior)
  have massLo : singles.card ≤ mass ((front.map observe).map (restrictRows r)) := by
    simp only [front,List.map_append,mass_append]
    let xs := (singles.toList.map observe).map (restrictRows r)
    have only : ∀ v ∈ xs, Constant v := by
      intro v hv
      obtain ⟨_,hm,rfl⟩ := List.mem_map.mp hv
      obtain ⟨a,hmem,rfl⟩ := List.mem_map.mp hm
      rw [←observe_rename]
      exact constant _ (Finset.mem_toList.mp hmem)
    have sz := mass_constants xs only
    simp only [xs,List.length_map,Finset.length_toList] at sz
    change singles.card ≤ mass xs + _
    rw [sz]
    omega
  omega
def childTwo (ws : List Sig) (a b : Sig) (d : Nat) (ka kb : Bool) : List Sig :=
  bin d a b :: kept ka a (kept kb b ((ws.erase a).erase b))
theorem erase_fin {l : List Sig} (h : l.Nodup) (a : Sig) : (l.erase a).toFinset = l.toFinset.erase a := by
  ext x
  simp [h.mem_erase_iff]
theorem enum_step {u} {T : Sig} {cap : Nat} {ws : List Sig} (hn : ws.Nodup) (out : T ∉ ws)
    (twoStep : ∀ a ∈ ws, ∀ b ∈ ws, ∀ d, allowed u d → ∀ ka kb, a ≠ b → bin d a b ∉ ws →
      proper (bin d a b) → (childTwo ws a b d ka kb).length ≤ cap →
      Impossible u T (cap-1) (childTwo ws a b d ka kb).toFinset) :
    Impossible u T cap ws.toFinset := by
  classical
  intro k hk h
  generalize he : ws.toFinset = S at h
  induction h using Live.ind with
  | stop hp =>
    have mem : T ∈ ws.toFinset := he.symm ▸ Finset.mem_singleton_self _
    exact out (List.mem_toFinset.mp mem)
  | @binary k U a b d hd ha hb hab hf tail _ =>
    have am : a ∈ ws := List.mem_toFinset.mp (he.symm ▸ Finset.mem_insert_self _ _)
    have bm : b ∈ ws := List.mem_toFinset.mp (he.symm ▸ Finset.mem_insert_of_mem (Finset.mem_insert_self _ _))
    have fresh : bin d a b ∉ ws := fun h => hf (he ▸ List.mem_toFinset.mpr h)
    have hz := live_proper tail _ (Finset.mem_insert_self _ _)
    let ka := decide (a ∈ U)
    let kb := decide (b ∈ U)
    let rest := (ws.erase a).erase b
    have er : rest.toFinset = (ws.toFinset.erase a).erase b := by
      rw [show rest=(ws.erase a).erase b by rfl,erase_fin (hn.erase _) b,
        erase_fin hn a]
    have ke : (kept ka a (kept kb b rest)).toFinset = U := by
      rw [kept_fin,kept_fin,er,he]
      ext j
      by_cases aa : a ∈ U <;> by_cases bb : b ∈ U <;> by_cases ja : j=a <;>
        by_cases jb : j=b <;> simp_all [ka,kb]
    have rn : rest.Nodup := (hn.erase _).erase _
    have ar : a ∉ rest := fun h => (hn.not_mem_erase) (List.mem_of_mem_erase h)
    have br : b ∉ rest := (hn.erase a).not_mem_erase
    have nk := kept_nd kb b rest rn br
    have ax : a ∉ kept kb b rest := by cases kb <;> simp [kept,ar,hab]
    have nd : (childTwo ws a b d ka kb).Nodup := by
      refine List.nodup_cons.mpr ⟨?_,kept_nd ka a _ nk ax⟩
      intro h
      exact hf (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (ke ▸ List.mem_toFinset.mpr h)))
    have eq : (childTwo ws a b d ka kb).toFinset = insert (bin d a b) U := by
      change (bin d a b::kept ka a (kept kb b rest)).toFinset = _
      simp [ke]
    have sc := live_size tail
    have len : (childTwo ws a b d ka kb).length ≤ cap := by
      rw [←List.toFinset_card_of_nodup nd,eq]
      omega
    exact twoStep a am b bm d hd ka kb hab fresh hz len k (by omega) (eq.symm ▸ tail)
def Sep (T : Sig) (width : Nat) (pos negRow : Fin width → Row)
    (asig : Sig → BitVec width × BitVec width) : Prop :=
  (∀ i, bit (pos i) T = true ∧ bit (negRow i) T = false) ∧
  ∀ w i, (asig w).1.getLsbD i.val = bit (pos i) w ∧
    (asig w).2.getLsbD i.val = bit (negRow i) w
def column {n} (oriented : Bool) (s : BitVec n × BitVec n) : BitVec n :=
  if oriented then s.1 &&& ~~~s.2 else s.1 ^^^ s.2
def covered {n} (oriented : Bool) (sig : Sig → BitVec n × BitVec n) : List Sig → BitVec n
  | [] => 0
  | a::ws => column oriented (sig a) ||| covered oriented sig ws
theorem covered_bit {n : Nat} {oriented : Bool} {sig : Sig → BitVec n × BitVec n} {ws : List Sig} {i : Fin n} :
    (covered oriented sig ws).getLsbD i.val = true ↔
    ∃ a ∈ ws, (column oriented (sig a)).getLsbD i.val = true := by
  induction ws with
  | nil => simp [covered]
  | cons a ws ih =>
    simp only [covered,BitVec.getLsbD_or,Bool.or_eq_true,ih,List.mem_cons,exists_eq_or_imp]
theorem cover_sound {u T k S} (h : Live u T k S) {ws : List Sig} (he : ws.toFinset=S)
    {width : Nat} {r s : Fin width → Row} {sig} (correct : Sep T width r s sig)
    (oriented : Bool) (zeroNot : oriented=true → u=false) :
    covered oriented sig ws = BitVec.allOnes width := by
  apply BitVec.eq_of_getLsbD_eq
  intro j hj
  let i : Fin width := ⟨j,hj⟩
  have yes := (correct.1 i).1
  have no := (correct.1 i).2
  rw [BitVec.getLsbD_allOnes]; simp only [hj,decide_true]
  apply (covered_bit (i:=i)).mpr
  cases oriented with
  | false =>
    obtain ⟨a,ha,hd⟩ := live_row_difference h (show bit (r i) T ≠ bit (s i) T by simp [yes,no])
    refine ⟨a,List.mem_toFinset.mp (he.symm ▸ ha),?_⟩
    simp only [column,Bool.false_eq_true,ite_false,BitVec.getLsbD_xor,(correct.2 a i).1,(correct.2 a i).2]
    cases hx : bit (r i) a <;> cases hy : bit (s i) a <;> simp_all
  | true =>
    obtain ⟨a,ha,hp,hn⟩ := mono_row_difference h (zeroNot rfl) yes no
    refine ⟨a,List.mem_toFinset.mp (he.symm ▸ ha),?_⟩
    simp only [column,ite_true,BitVec.getLsbD_and,BitVec.getLsbD_not,i.isLt,decide_true,
      Bool.true_and,(correct.2 a i).1,(correct.2 a i).2,hp,hn,Bool.not_false,Bool.and_self]
theorem cover_required {u T ws k} (h : Live u T k (List.toFinset ws)) {n : Nat} {r s : Fin n → Row} {sig}
    (correct : Sep T n r s sig) :
    covered (!u) sig ws = BitVec.allOnes n := by
  apply cover_sound h rfl correct
  simp
def Slice (u : Bool) (raw : List Sig) (T d : Sig) (L : Nat) : Prop :=
  ∃ (f : Row → Row) (roots : List Sig), (∀ r, bit (f r) d = true) ∧
    (∀ a ∈ raw, Available u (roots.map observe) (restrictRows f (observe a))) ∧
    ¬Constant (restrictRows f (observe T)) ∧
    ∀ p bank, Reach u (roots.map observe) p bank → Available u bank (restrictRows f (observe T)) → L ≤ p
def masked (d a : Sig) := a &&& d
def availableB (u : Bool) (d : Sig) (pool : List Sig) (a : Sig) :=
  let m := masked d a
  m == zero || m == d || (pool.map (masked d)).any (fun v => v==m) ||
    (u && (let c := masked d (neg a); (pool.map (masked d)).any (fun v => v==c)))
theorem masked_eq {f : Row → Row} {d a b : Sig} (dom : ∀ r, bit (f r) d = true)
    (eq : masked d a = masked d b) :
    restrictRows f (observe a) = restrictRows f (observe b) := by
  funext r
  have h := congrArg (bit (f r)) eq
  change bit (f r) a = bit (f r) b
  simpa only [bit,masked,BitVec.getLsbD_and,show d.getLsbD (f r).val = true from dom r,
    Bool.and_true] using h
theorem masked_zero {f : Row → Row} {d a : Sig} (dom : ∀ r, bit (f r) d = true)
    (eq : masked d a = zero) : restrictRows f (observe a) = fun _ => false := by
  funext r
  have he := congrArg (bit (f r)) eq
  change bit (f r) a = false
  rw [bit_zero] at he
  simpa only [bit,masked,BitVec.getLsbD_and,show d.getLsbD (f r).val = true from dom r,
    Bool.and_true] using he
theorem masked_one {f : Row → Row} {d a : Sig} (dom : ∀ r, bit (f r) d = true)
    (eq : masked d a = d) : restrictRows f (observe a) = fun _ => true := by
  funext r
  have he := congrArg (bit (f r)) eq
  change bit (f r) a = true
  rw [dom r] at he
  simpa only [bit,masked,BitVec.getLsbD_and,show d.getLsbD (f r).val = true from dom r,
    Bool.and_true] using he
def poolSupply (u : Bool) (f : Row → Row) (bank : List (Wire Row)) (pool : List Sig) :=
  ∀ a ∈ pool, Available u bank (restrictRows f (observe a))
theorem availableB_sound {u} {f : Row → Row} {d a : Sig} {bank pool}
    (dom : ∀ r, bit (f r) d = true) (supplyB : poolSupply u f bank pool)
    (check : availableB u d pool a = true) : Available u bank (restrictRows f (observe a)) := by
  simp only [availableB,List.any_map,Function.comp_def,Bool.or_eq_true,Bool.and_eq_true,beq_iff_eq,List.any_eq_true] at check
  rcases check with ((hz | ho) | ⟨v,hv,he⟩) | ⟨hu,v,hv,he⟩
  · exact Or.inr (Or.inl ⟨false,masked_zero dom hz⟩)
  · exact Or.inr (Or.inl ⟨true,masked_one dom ho⟩)
  · exact masked_eq dom he ▸ supplyB v hv
  · have h := avail_inv hu (masked_eq dom he ▸ supplyB v hv)
    rw [obs_neg] at h
    have e : inv (restrictRows f (inv (observe a))) = restrictRows f (observe a) := by
      funext r
      simp [inv,restrictRows]
    rwa [e] at h
def W (a : Nat) : Sig := BitVec.ofNat 128 a
def full : Nat := 0xffffffffffffffffffffffffffffffff
def xN : Nat → Nat
  | 0 => 0xaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa
  | 1 => 0xcccccccccccccccccccccccccccccccc
  | 2 => 0xf0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0
  | 3 => 0xff00ff00ff00ff00ff00ff00ff00ff00
  | 4 => 0xffff0000ffff0000ffff0000ffff0000
  | 5 => 0xffffffff00000000ffffffff00000000
  | _ => 0xffffffffffffffff0000000000000000
def nb (o a b : Nat) : Nat :=
  bif Nat.beq o 0 then Nat.land a b else bif Nat.beq o 1 then Nat.lor a b else
    bif Nat.beq o 2 then Nat.xor a (Nat.land a b) else Nat.xor b (Nat.land a b)
theorem bit_W (r : Row) (a : Nat) : bit r (W a) = a.testBit r.val := by
  unfold bit W
  rw [BitVec.getLsbD_ofNat]
  simp [r.isLt]
theorem tb_land (a b i : Nat) : (Nat.land a b).testBit i = (a.testBit i && b.testBit i) := Nat.testBit_and ..
theorem tb_lor (a b i : Nat) : (Nat.lor a b).testBit i = (a.testBit i || b.testBit i) := Nat.testBit_or ..
theorem tb_xor (a b i : Nat) : (Nat.xor a b).testBit i = (a.testBit i ^^ b.testBit i) := Nat.testBit_xor ..
theorem nbeq {a b : Nat} (h : a ≠ b) : Nat.beq a b = false := by
  cases e : Nat.beq a b
  · rfl
  · exact absurd (Nat.eq_of_beq_eq_true e) h
theorem W_nb (o a b : Nat) : W (nb o a b) = bin o (W a) (W b) := by
  apply bit_ext
  intro r
  rw [bit_bin,bit_W,bit_W,bit_W]
  by_cases h0 : o = 0
  · subst h0
    exact tb_land a b _
  by_cases h1 : o = 1
  · subst h1
    exact tb_lor a b _
  by_cases h2 : o = 2
  · subst h2
    change (Nat.xor a (Nat.land a b)).testBit r.val = _
    rw [tb_xor,tb_land]
    cases a.testBit r.val <;> cases b.testBit r.val <;> rfl
  · unfold nb
    rw [nbeq h0,nbeq h1,nbeq h2,if_neg h0,if_neg h1,if_neg h2]
    change (Nat.xor b (Nat.land a b)).testBit r.val = _
    rw [tb_xor,tb_land]
    cases a.testBit r.val <;> cases b.testBit r.val <;> rfl
theorem bin_four (u : Bool) (o : Nat) (h : (u || Nat.blt o 2) = true) : ∃ e, allowed u e ∧ ∀ a b, bin o a b = bin e a b := by
  cases u
  · refine ⟨o,Or.inl ?_,fun _ _ => rfl⟩
    simpa only [Bool.false_or,Nat.blt_eq] using h
  · by_cases h : o < 4
    · exact ⟨o,Or.inr ⟨rfl,h⟩,fun _ _ => rfl⟩
    · refine ⟨3,Or.inr ⟨rfl,by omega⟩,fun a b => ?_⟩
      have h0 : o ≠ 0 := by omega
      have h1 : o ≠ 1 := by omega
      have h2 : o ≠ 2 := by omega
      simp [bin,h0,h1,h2]
theorem W_zero : W 0 = zero := rfl
theorem W_full : W full = one := by
  apply bit_ext
  intro r
  rw [bit_W,bit_one]
  revert r
  decide +kernel
theorem W_inj {a b : Nat} (ha : a < 2^128) (hb : b < 2^128) (h : W a = W b) : a = b := by
  have := congrArg BitVec.toNat h
  simpa only [W,BitVec.toNat_ofNat,Nat.mod_eq_of_lt ha,Nat.mod_eq_of_lt hb] using this
def rootsW (R : List Nat) : List Sig := R.map fun i => W (xN i)
def LowN (u : Bool) (R : List Nat) (T L : Nat) : Prop := Lower u (rootsW R) (W T) L
abbrev SliceD := Nat × Nat × List Nat
def SliceN (u : Bool) (R : List Nat) (T : Nat) (s : SliceD) : Prop :=
  Slice u (rootsW R) (W T) (W s.1) s.2.1 ∧ ∀ v ∈ s.2.2, v ∈ R
def baseOK (T : Nat) (R : List Nat) (E : List (Nat × Nat × Nat)) : Bool :=
  decide (T < 2^128) && !(T.testBit 0) && (E.map Prod.fst == R) && !R.isEmpty && decide (rootsW R).Nodup &&
  R.all (fun i => !((xN i).testBit 0)) &&
  E.all (fun e => decide (e.2.1 < 128) && decide (e.2.2 < 128) && (T.testBit e.2.1 != T.testBit e.2.2) &&
    R.all (fun i => i == e.1 || (xN i).testBit e.2.1 == (xN i).testBit e.2.2))
abbrev BaseP (T : Nat) (R : List Nat) : Prop :=
  T < 2^128 ∧ plainWord (W T) = true ∧ (rootsW R).Nodup ∧ (rootsW R).all plainWord = true ∧
  (∀ a ∈ rootsW R, Essential (W T) (rootsW R) a) ∧ proper (W T)
theorem BaseP.lt {T R} (h : BaseP T R) : T < 2^128 := h.1
theorem BaseP.plain {T R} (h : BaseP T R) : plainWord (W T) = true := h.2.1
theorem BaseP.nodup {T R} (h : BaseP T R) : (rootsW R).Nodup := h.2.2.1
theorem BaseP.plainR {T R} (h : BaseP T R) : (rootsW R).all plainWord = true := h.2.2.2.1
theorem BaseP.ess {T R} (h : BaseP T R) : ∀ a ∈ rootsW R, Essential (W T) (rootsW R) a := h.2.2.2.2.1
theorem BaseP.prop {T R} (h : BaseP T R) : proper (W T) := h.2.2.2.2.2
theorem baseOK_ok {T R E} (h : baseOK T R E = true) : BaseP T R := by
  simp only [baseOK,Bool.and_eq_true,decide_eq_true_eq,beq_iff_eq,Bool.not_eq_true',List.all_eq_true] at h
  obtain ⟨⟨⟨⟨⟨⟨hT,h0⟩,hE⟩,hne⟩,nd⟩,pr⟩,he⟩ := h
  have ess : ∀ a ∈ rootsW R, Essential (W T) (rootsW R) a := by
    intro a ha
    obtain ⟨i,hi,rfl⟩ := List.mem_map.mp ha
    rw [←hE] at hi
    obtain ⟨e,hem,rfl⟩ := List.mem_map.mp hi
    obtain ⟨⟨⟨h1,h2⟩,h3⟩,h4⟩ := he e hem
    refine ⟨⟨e.2.1,h1⟩,⟨e.2.2,h2⟩,?_,?_⟩
    · rw [bit_W,bit_W]
      simpa using h3
    · intro v hv hne
      obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hv
      rw [bit_W,bit_W]
      have := h4 j hj
      simp only [Bool.or_eq_true,beq_iff_eq] at this
      rcases this with rfl | this
      · exact absurd rfl hne
      · exact this
  refine ⟨hT,?_,nd,?_,ess,?_⟩
  · have : bit 0 (W T) = false := (bit_W 0 T).trans h0
    simp [plainWord,this]
  · rw [List.all_eq_true]
    intro a ha
    obtain ⟨i,hi,rfl⟩ := List.mem_map.mp ha
    have : bit 0 (W (xN i)) = false := (bit_W 0 _).trans (by simpa using pr i hi)
    simp [plainWord,this]
  · cases R with
    | nil => simp at hne
    | cons i R =>
      obtain ⟨r,s,hd,_⟩ := ess (W (xN i)) (by simp [rootsW])
      constructor
      · intro hh
        rw [hh,bit_zero,bit_zero] at hd
        exact hd rfl
      · intro hh
        rw [hh,bit_one,bit_one] at hd
        exact hd rfl
theorem lowOf {u T R E K} (hB : baseOK T R E = true) (h : Impossible u (W T) K (rootsW R).toFinset) :
    LowN u R T (K+1) := by
  have b := baseOK_ok hB
  exact lower_impossible b.prop b.plain b.plainR b.ess h
theorem lowCount {u T R E K} (hB : baseOK T R E = true) (h : K + 2 ≤ R.length) : LowN u R T (K+1) := by
  apply lowOf hB
  intro k hk run
  have b := baseOK_ok hB
  have := live_size run
  rw [List.toFinset_card_of_nodup b.nodup,rootsW,List.length_map] at this
  omega
def rowOf : List Nat → Nat → Nat → Nat
  | [],w,_ => w
  | v::vs,w,r => rowOf vs (w + ((r % 2) <<< v)) (r / 2)
def sliceChk (R : List Nat) (T : Nat) (R' : List Nat) (G d : Nat) (vs : List Nat) (w : Nat) : Bool :=
  vs.all (fun v => R.contains v) &&
  (List.range 128).all (fun r => let q := rowOf vs w r
    Nat.blt q 128 && d.testBit q && (T.testBit q == G.testBit r)) &&
  R.all (fun i => (List.range 128).all (fun r => !((xN i).testBit (rowOf vs w r))) ||
    (List.range 128).all (fun r => (xN i).testBit (rowOf vs w r)) ||
    R'.any (fun j => (List.range 128).all (fun r => (xN i).testBit (rowOf vs w r) == (xN j).testBit r)))
theorem mkSlice {u R T E R' G E' d L vs w} (_hB : baseOK T R E = true) (hB' : baseOK G R' E' = true)
    (hL : LowN u R' G L) (h : sliceChk R T R' G d vs w = true) : SliceN u R T (d,L,vs) := by
  have b' := baseOK_ok hB'
  simp only [sliceChk,Bool.and_eq_true,List.all_eq_true,List.mem_range,Bool.or_eq_true,beq_iff_eq,
    Bool.not_eq_true',List.any_eq_true,Nat.blt_eq,List.contains_eq_mem,decide_eq_true_eq] at h
  obtain ⟨⟨hv,hr⟩,hR⟩ := h
  let f : Row → Row := fun r => ⟨rowOf vs w r.val,(hr r.val r.isLt).1.1⟩
  have fe (r : Row) (a : Nat) : bit (f r) (W a) = a.testBit (rowOf vs w r.val) := bit_W _ _
  have obs : restrictRows f (observe (W T)) = observe (W G) := by
    funext r
    change bit (f r) (W T) = bit r (W G)
    rw [fe,bit_W]
    exact (hr r.val r.isLt).2
  refine ⟨⟨f,rootsW R',?_,?_,?_,?_⟩,hv⟩
  · intro r
    rw [fe]
    exact (hr r.val r.isLt).1.2
  · intro a ha
    obtain ⟨i,hi,rfl⟩ := List.mem_map.mp ha
    rcases hR i hi with (h | h) | ⟨j,hj,h⟩
    · refine Or.inr (Or.inl ⟨false,funext fun r => ?_⟩)
      exact (fe r _).trans (h r.val r.isLt)
    · refine Or.inr (Or.inl ⟨true,funext fun r => ?_⟩)
      exact (fe r _).trans (h r.val r.isLt)
    · have e : restrictRows f (observe (W (xN i))) = observe (W (xN j)) := by
        funext r
        exact (fe r _).trans ((h r.val r.isLt).trans (bit_W r _).symm)
      rw [e]
      exact Or.inl (List.mem_map_of_mem (List.mem_map_of_mem hj))
  · rw [obs]
    exact observe_proper b'.prop
  · rw [obs]
    exact hL
def opOK (u : Bool) (o : Nat) : Bool := u || Nat.blt o 2
def av (u : Bool) (d : Nat) (P : List Nat) (v : Nat) : Bool :=
  let m := Nat.land v d
  Nat.beq m 0 || Nat.beq m d || (bif u then P.any (fun x => Nat.beq x m || Nat.beq x (Nat.xor d m)) else P.any (Nat.beq m))
def cn (d v : Nat) : Nat :=
  let m := Nat.land v d
  bif Nat.beq m 0 || Nat.beq m d then 1 else 0
def sumc (d : Nat) : List Nat → Nat
  | [] => 0
  | v::l => Nat.add (cn d v) (sumc d l)
def mkPool (u : Bool) (P : List Nat) : List (Nat × Nat × Nat) → List Nat
  | [] => P
  | c::cs => mkPool u (bif opOK u c.1 then P ++ [nb c.1 (P.getD c.2.1 0) (P.getD c.2.2 0)] else P) cs
def initPool (d : Nat) (vs : List Nat) : List Nat := vs.map fun v => Nat.land (xN v) d
abbrev RF (f : Row → Row) (v : Nat) : Wire Row := restrictRows f (observe (W v))
def PS (u : Bool) (f : Row → Row) (bank : List (Wire Row)) (P : List Nat) : Prop :=
  ∀ v ∈ P, Available u bank (RF f v)
theorem rf_apply (f : Row → Row) (v : Nat) (r : Row) : RF f v r = v.testBit (f r).val := bit_W _ _
theorem rf_land {f : Row → Row} {d : Nat} (dom : ∀ r, bit (f r) (W d) = true) (v : Nat) :
    RF f (Nat.land v d) = RF f v := by
  funext r
  have h := dom r
  rw [bit_W] at h
  rw [rf_apply,rf_apply]
  have : (Nat.land v d).testBit (f r).val = (v.testBit (f r).val && d.testBit (f r).val) := Nat.testBit_and ..
  rw [this,h,Bool.and_true]
theorem rf_zero {f : Row → Row} : RF f 0 = fun _ => false := by
  funext r
  rw [rf_apply]
  exact Nat.zero_testBit _
theorem rf_dom {f : Row → Row} {d : Nat} (dom : ∀ r, bit (f r) (W d) = true) : RF f d = fun _ => true := by
  funext r
  exact dom r
theorem rf_xor {f : Row → Row} {d : Nat} (dom : ∀ r, bit (f r) (W d) = true) (m : Nat) :
    RF f (Nat.xor d m) = inv (RF f m) := by
  funext r
  have h := dom r
  rw [bit_W] at h
  change RF f (Nat.xor d m) r = !(RF f m r)
  rw [rf_apply,rf_apply]
  have : (Nat.xor d m).testBit (f r).val = ((d.testBit (f r).val) ^^ (m.testBit (f r).val)) := Nat.testBit_xor ..
  rw [this,h,Bool.true_xor]
theorem cn_ok {f : Row → Row} {d : Nat} (dom : ∀ r, bit (f r) (W d) = true) (v : Nat) : cn d v ≤ cost (RF f v) := by
  change (bif (Nat.beq (Nat.land v d) 0 || Nat.beq (Nat.land v d) d) then 1 else 0) ≤ _
  cases h : (Nat.beq (Nat.land v d) 0 || Nat.beq (Nat.land v d) d)
  · exact Nat.zero_le _
  · have c : Constant (RF f v) := by
      rw [←rf_land dom v]
      rw [Bool.or_eq_true] at h
      rcases h with h | h
      · rw [Nat.eq_of_beq_eq_true h,rf_zero]
        exact ⟨false,rfl⟩
      · rw [Nat.eq_of_beq_eq_true h,rf_dom dom]
        exact ⟨true,rfl⟩
    rw [cost,if_pos c]
    exact Nat.le_refl 1
theorem av_ok {u} {f : Row → Row} {d : Nat} (dom : ∀ r, bit (f r) (W d) = true) {bank P v} (hP : PS u f bank P)
    (h : av u d P v = true) : Available u bank (RF f v) := by
  rw [←rf_land dom v]
  cases u
  · simp only [av,Bool.cond_false,Bool.or_eq_true,List.any_eq_true] at h
    rcases h with (h | h) | ⟨x,hx,h⟩
    · rw [Nat.eq_of_beq_eq_true h,rf_zero]; exact Or.inr (Or.inl ⟨false,rfl⟩)
    · rw [Nat.eq_of_beq_eq_true h,rf_dom dom]; exact Or.inr (Or.inl ⟨true,rfl⟩)
    · rw [Nat.eq_of_beq_eq_true h]; exact hP x hx
  · simp only [av,Bool.cond_true,Bool.or_eq_true,List.any_eq_true] at h
    rcases h with (h | h) | ⟨x,hx,h | h⟩
    · rw [Nat.eq_of_beq_eq_true h,rf_zero]; exact Or.inr (Or.inl ⟨false,rfl⟩)
    · rw [Nat.eq_of_beq_eq_true h,rf_dom dom]; exact Or.inr (Or.inl ⟨true,rfl⟩)
    · rw [←Nat.eq_of_beq_eq_true h]; exact hP x hx
    · have e := hP x hx
      rw [Nat.eq_of_beq_eq_true h,rf_xor dom] at e
      have e' := avail_inv rfl e
      rwa [inv_inv'] at e'
theorem rf_nb (f : Row → Row) (o a b : Nat) : RF f (nb o a b) = comb o (RF f a) (RF f b) := by
  unfold RF
  rw [W_nb,obs_bin,restrict_comb]
theorem pay_nb {u} {f : Row → Row} {roots bank p P} (o a b : Nat) (ho : opOK u o = true) (hr : Reach u roots p bank) (hP : PS u f bank P)
    (ha : Available u bank (RF f a)) (hb : Available u bank (RF f b)) :
    ∃ next, Reach u roots (p+1) next ∧ PS u f next P ∧ Available u next (RF f (nb o a b)) ∧
      ∀ v, Available u bank v → Available u next v := by
  obtain ⟨e,he,heq⟩ := bin_four u o ho
  have hn : RF f (nb o a b) = comb e (RF f a) (RF f b) := by
    unfold RF
    rw [W_nb,heq,obs_bin,restrict_comb]
  obtain ⟨op,x,y,e1,hx,hy,_,_⟩ := comb_prime (d:=e) he ha hb
  refine ⟨_,Reach.two op hr hx hy,fun v hv => available_cons _ (hP v hv),?_,fun v hv => available_cons _ hv⟩
  rw [hn,e1]
  exact Or.inl (by simp)
theorem getD_ps {u} {f : Row → Row} {bank P} (hP : PS u f bank P) (i : Nat) : Available u bank (RF f (P.getD i 0)) := by
  rw [List.getD_eq_getElem?_getD]
  cases h : P[i]? with
  | none => exact Or.inr (Or.inl ⟨false,rf_zero⟩)
  | some a => exact hP a (List.mem_of_getElem? h)
theorem mkPool_ok {u} {f : Row → Row} {roots} (cs : List (Nat × Nat × Nat)) {bank p P} (hr : Reach u roots p bank)
    (hP : PS u f bank P) : ∃ next, Reach u roots (p+cs.length) next ∧ PS u f next (mkPool u P cs) := by
  induction cs generalizing bank p P with
  | nil => exact ⟨bank,hr,hP⟩
  | cons c cs ih =>
    have big : ∃ next, Reach u roots (p+1) next ∧ PS u f next (bif opOK u c.1 then P ++ [nb c.1 (P.getD c.2.1 0) (P.getD c.2.2 0)] else P) := by
      cases ho : opOK u c.1
      · refine ⟨_,Reach.two false hr (Or.inr (Or.inl ⟨false,rfl⟩)) (Or.inr (Or.inl ⟨false,rfl⟩)),fun v hv => available_cons _ (hP v hv)⟩
      · obtain ⟨next,h1,h2,h3,_⟩ := pay_nb c.1 _ _ ho hr hP (getD_ps hP c.2.1) (getD_ps hP c.2.2)
        refine ⟨next,h1,?_⟩
        intro v hv
        rw [cond_true] at hv
        rcases List.mem_append.mp hv with hv | hv
        · exact h2 v hv
        · rw [List.mem_singleton.mp hv]
          exact h3
    obtain ⟨next,h1,this⟩ := big
    obtain ⟨out,o1,o2⟩ := ih h1 this
    exact ⟨out,by rw [List.length_cons,show p+(cs.length+1) = p+1+cs.length by omega]; exact o1,o2⟩
abbrev CutV := Nat × Nat × Nat × List Nat
def keepB (u : Bool) (d : Nat) (P : List Nat) (ka : Bool) (a : Nat) : Bool := bif ka then av u d P a else true
def keepC (d : Nat) (ka : Bool) (a : Nat) : Nat := bif ka then cn d a else 0
def cutEval (u : Bool) (k : Nat) (rest : List Nat) (a b z : Nat) (ka kb : Bool) : CutV → Bool
  | (d, L, p, P) =>
    let kp := Nat.add k p
    Nat.blt kp (Nat.add L (Nat.add rest.length 3)) &&
    let sc := Nat.add L (Nat.add (Nat.add (sumc d rest) (cn d z)) (Nat.add (keepC d ka a) (keepC d kb b)))
    Nat.blt kp sc &&
    (bif av u d P z then true else Nat.blt (Nat.add kp 1) sc && av u d P a && av u d P b) &&
    keepB u d P ka a && keepB u d P kb b && rest.all (av u d P)
def same (u : Bool) (p : Nat × Nat) (v : Nat) : Bool :=
  bif u then Nat.testBit v p.1 == Nat.testBit v p.2 else !(Nat.testBit v p.1) || Nat.testBit v p.2
def sepEval (u : Bool) (rest : List Nat) (a b z : Nat) (ka kb : Bool) (p : Nat × Nat) : Bool :=
  same u p z && (!ka || same u p a) && (!kb || same u p b) && rest.all (same u p)
def sepOK (T : Nat) (p : Nat × Nat) : Bool := Nat.blt p.1 128 && Nat.blt p.2 128 && T.testBit p.1 && !(T.testBit p.2)
def kidW (rest : List Nat) (a b z : Nat) (ka kb : Bool) : List Sig :=
  W z :: kept ka (W a) (kept kb (W b) (rest.map W))
theorem sumc_ok {f : Row → Row} {d : Nat} (dom : ∀ r, bit (f r) (W d) = true) (l : List Nat) :
    sumc d l ≤ mass (l.map (RF f)) := by
  induction l with
  | nil => simp [sumc]
  | cons v l ih =>
    rw [List.map_cons,mass_cons]
    exact Nat.add_le_add (cn_ok dom v) ih
theorem mass_keep {f : Row → Row} {d : Nat} (dom : ∀ r, bit (f r) (W d) = true) (ka : Bool) (a : Nat) (l : List (Wire Row)) :
    keepC d ka a + mass l ≤ mass (kept ka (RF f a) l) := by
  cases ka
  · simp [keepC,kept]
  · rw [kept,if_pos rfl,mass_cons]
    exact Nat.add_le_add_right (cn_ok dom a) _
theorem kid_map (f : Row → Row) (rest : List Nat) (a b z : Nat) (ka kb : Bool) :
    ((kidW rest a b z ka kb).map observe).map (restrictRows f) =
      RF f z :: kept ka (RF f a) (kept kb (RF f b) (rest.map (RF f))) := by
  cases ka <;> cases kb <;> simp [kidW,kept,List.map_map,Function.comp_def,RF]
def CutP (u : Bool) (_R : List Nat) (T : Nat) (c : CutV) : Prop :=
  ∃ (f : Row → Row) (roots : List Sig) (bank : List (Wire Row)), (∀ r, bit (f r) (W c.1) = true) ∧
    ¬Constant (restrictRows f (observe (W T))) ∧ Reach u (roots.map observe) c.2.2.1 bank ∧ PS u f bank c.2.2.2 ∧
    ∀ p bank, Reach u (roots.map observe) p bank → Available u bank (restrictRows f (observe (W T))) → c.2.1 ≤ p
theorem cut_sound {u R T c k rest a b o ka kb} (hc : CutP u R T c) (ho : opOK u o = true)
    (nd : (kidW rest a b (nb o a b) ka kb).Nodup)
    (h : cutEval u k rest a b (nb o a b) ka kb c = true) :
    Impossible u (W T) k (kidW rest a b (nb o a b) ka kb).toFinset := by
  rcases c with ⟨d,L,p,P⟩
  obtain ⟨f,roots,bank,dom,nc,hr,hP,lo⟩ := hc
  simp only [cutEval,Bool.and_eq_true,List.all_eq_true] at h
  obtain ⟨_,⟨⟨⟨⟨hkp,hzb⟩,h2⟩,h3⟩,h1⟩⟩ := h
  have key : ∃ q bank', Reach u (roots.map observe) q bank' ∧ PS u f bank' P ∧ Available u bank' (RF f (nb o a b)) ∧
      k + q < L + ((sumc d rest + cn d (nb o a b)) + (keepC d ka a + keepC d kb b)) := by
    cases hz : av u d P (nb o a b)
    · rw [hz,Bool.cond_false,Bool.and_eq_true,Bool.and_eq_true,Nat.blt_eq] at hzb
      obtain ⟨next,n1,n2,n3,_⟩ := pay_nb o a b ho hr hP (av_ok dom hP hzb.1.2) (av_ok dom hP hzb.2)
      exact ⟨_,next,n1,n2,n3,hzb.1.1⟩
    · exact ⟨_,bank,hr,hP,av_ok dom hP hz,Nat.blt_eq.mp hkp⟩
  obtain ⟨q,bank',r1,r2,r3,r4⟩ := key
  intro k' hk run
  have supp : supply u bank' (((kidW rest a b (nb o a b) ka kb).map observe).map (restrictRows f)) := by
    rw [kid_map]
    intro v hv
    rcases List.mem_cons.mp hv with rfl | hv
    · exact r3
    have kb' : ∀ v ∈ kept kb (RF f b) (rest.map (RF f)), Available u bank' v := by
      intro v hv
      cases kb
      · obtain ⟨x,hx,rfl⟩ := List.mem_map.mp hv
        exact av_ok dom r2 (h1 x hx)
      · rcases List.mem_cons.mp hv with rfl | hv
        · exact av_ok dom r2 h3
        · obtain ⟨x,hx,rfl⟩ := List.mem_map.mp hv
          exact av_ok dom r2 (h1 x hx)
    cases ka
    · exact kb' v hv
    · rcases List.mem_cons.mp hv with rfl | hv
      · exact av_ok dom r2 h2
      · exact kb' v hv
  have bound := projected_bound f (list_run run _ nd rfl) nc r1 supp lo
  rw [kid_map,mass_cons] at bound
  have m1 := mass_keep dom ka a (kept kb (RF f b) (rest.map (RF f)))
  have m2 := mass_keep dom kb b (rest.map (RF f))
  have m3 := sumc_ok dom rest
  have m4 := cn_ok dom (nb o a b)
  dsimp at *; omega
theorem kid_mem {rest : List Nat} {a b z : Nat} {ka kb : Bool} {v : Sig} (hv : v ∈ kidW rest a b z ka kb) :
    ∃ x, v = W x ∧ (x = z ∨ (ka = true ∧ x = a) ∨ (kb = true ∧ x = b) ∨ x ∈ rest) := by
  rcases List.mem_cons.mp hv with rfl | hv
  · exact ⟨z,rfl,Or.inl rfl⟩
  have low : ∀ v ∈ kept kb (W b) (rest.map W), ∃ x, v = W x ∧ ((kb = true ∧ x = b) ∨ x ∈ rest) := by
    intro v hv
    cases kb
    · obtain ⟨x,hx,e⟩ := List.mem_map.mp hv
      exact ⟨x,e.symm,Or.inr hx⟩
    · rcases List.mem_cons.mp hv with e | hv
      · exact ⟨b,e,Or.inl ⟨rfl,rfl⟩⟩
      · obtain ⟨x,hx,e⟩ := List.mem_map.mp hv
        exact ⟨x,e.symm,Or.inr hx⟩
  cases ka
  · obtain ⟨x,h1,h2⟩ := low v hv
    exact ⟨x,h1,Or.inr (Or.inr h2)⟩
  · rcases List.mem_cons.mp hv with e | hv
    · exact ⟨a,e,Or.inr (Or.inl ⟨rfl,rfl⟩)⟩
    · obtain ⟨x,h1,h2⟩ := low v hv
      exact ⟨x,h1,Or.inr (Or.inr h2)⟩
theorem sep_sound {u T k rest a b o ka kb p} (hT : sepOK T p = true)
    (h : sepEval u rest a b (nb o a b) ka kb p = true) :
    Impossible u (W T) k (kidW rest a b (nb o a b) ka kb).toFinset := by
  simp only [sepOK,Bool.and_eq_true,Nat.blt_eq,Bool.not_eq_true'] at hT
  obtain ⟨⟨⟨p1,p2⟩,t1⟩,t2⟩ := hT
  simp only [sepEval,Bool.and_eq_true,Bool.or_eq_true,Bool.not_eq_true',List.all_eq_true] at h
  obtain ⟨⟨⟨h1,h2⟩,h3⟩,h4⟩ := h
  have all : ∀ v ∈ kidW rest a b (nb o a b) ka kb, ∃ x, v = W x ∧ same u p x = true := by
    intro v hv
    obtain ⟨x,rfl,hx⟩ := kid_mem hv
    refine ⟨x,rfl,?_⟩
    rcases hx with rfl | ⟨q,rfl⟩ | ⟨q,rfl⟩ | hx
    · exact h1
    · subst q; exact h2.resolve_left (by simp)
    · subst q; exact h3.resolve_left (by simp)
    · exact h4 x hx
  intro k' _ run
  cases u
  · obtain ⟨v,hv,hp,hn⟩ := mono_row_difference run rfl (r:=⟨p.1,p1⟩) (s:=⟨p.2,p2⟩) (by rw [bit_W]; exact t1) (by rw [bit_W]; exact t2)
    obtain ⟨x,rfl,hx⟩ := all v (List.mem_toFinset.mp hv)
    rw [bit_W] at hp hn
    simp only [same,cond_false,Bool.or_eq_true,Bool.not_eq_true'] at hx
    rcases hx with hx | hx
    · rw [hx] at hp; exact Bool.noConfusion hp
    · rw [hx] at hn; exact Bool.noConfusion hn
  · obtain ⟨v,hv,hne⟩ := live_row_difference run (r:=⟨p.1,p1⟩) (s:=⟨p.2,p2⟩) (by rw [bit_W,bit_W,t1,t2]; simp)
    obtain ⟨x,rfl,hx⟩ := all v (List.mem_toFinset.mp hv)
    apply hne
    rw [bit_W,bit_W]
    simpa only [same,cond_true,beq_iff_eq] using hx
def KWOwn (S : Finset Sig) (T : Sig) (owns : Sig → Row → Row → Prop) : Prop :=
  (∀ p n, bit p T = true → bit n T = false → ∃ v, owns v p n) ∧
  (∀ v p n, owns v p n → v ∈ S ∧ bit p v = true ∧ bit n v = false) ∧
  (∀ v w p n, owns v p n → owns w p n → v = w) ∧
  (∀ v p n p' n', owns v p n → owns v p' n' → owns v p n')
abbrev KWRooms (S : Finset Sig) (T : Sig) := {o : Sig → Row → Row → Prop // KWOwn S T o}
def KWRooms.owns {S T} (H : KWRooms S T) : Sig → Row → Row → Prop := H.1
theorem KWRooms.total {S T} (H : KWRooms S T) : ∀ p n, bit p T = true → bit n T = false → ∃ v, H.owns v p n := H.2.1
theorem KWRooms.valid {S T} (H : KWRooms S T) {v p n} : H.owns v p n → v ∈ S ∧ bit p v = true ∧ bit n v = false := H.2.2.1 v p n
theorem KWRooms.unique {S T} (H : KWRooms S T) {v w p n} : H.owns v p n → H.owns w p n → v = w := H.2.2.2.1 v w p n
theorem KWRooms.rect {S T} (H : KWRooms S T) {v p n p' n'} : H.owns v p n → H.owns v p' n' → H.owns v p n' := H.2.2.2.2 v p n p' n'
theorem kwLeaf (T : Sig) : Nonempty (KWRooms {T} T) := by
  refine ⟨⟨fun v p n => v = T ∧ bit p T = true ∧ bit n T = false,?_,?_,?_,?_⟩⟩
  · intro p n hp hn
    exact ⟨T,rfl,hp,hn⟩
  · rintro v p n ⟨rfl,hp,hn⟩
    exact ⟨by simp,hp,hn⟩
  · rintro v w p n ⟨rfl,_⟩ ⟨rfl,_⟩
    rfl
  · rintro v p n p' n' ⟨rfl,hp,_⟩ ⟨_,_,hn⟩
    exact ⟨rfl,hp,hn⟩
theorem kwFork {T : Sig} {U : Finset Sig} {a b : Sig} {d : Nat} (d01 : d=0 ∨ d=1) (hab : a ≠ b) (ha : a ∉ U) (hb : b ∉ U)
    (hz : bin d a b ∉ U) (H : KWRooms (insert (bin d a b) U) T) : Nonempty (KWRooms (insert a (insert b U)) T) := by
  classical
  let z := bin d a b
  let own : Sig → Row → Row → Prop := fun v p n => (v ∈ U ∧ H.owns v p n) ∨
    (H.owns z p n ∧ v = (if d=0 then (if bit n a = false then a else b) else (if bit p a = true then a else b)))
  have pickU : ∀ (p n : Row), (if d=0 then (if bit n a = false then a else b) else (if bit p a = true then a else b)) ∉ U := by
    intro p n
    split <;> split <;> assumption
  refine ⟨⟨own,?_,?_,?_,?_⟩⟩
  · intro p n hp hn
    obtain ⟨v,hv⟩ := H.total p n hp hn
    rcases Finset.mem_insert.mp (H.valid hv).1 with e | hm
    · refine ⟨_,Or.inr ⟨?_,rfl⟩⟩
      rw [show v = z from e] at hv
      exact hv
    · exact ⟨v,Or.inl ⟨hm,hv⟩⟩
  · intro v p n h
    rcases h with ⟨hm,hv⟩ | ⟨hv,rfl⟩
    · exact ⟨Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hm),(H.valid hv).2⟩
    · obtain ⟨_,hp,hn⟩ := H.valid hv
      change bit p (bin d a b) = true at hp
      change bit n (bin d a b) = false at hn
      rw [bit_bin] at hp hn
      rcases d01 with rfl | rfl
      · cases pa : bit p a <;> cases na : bit n a <;> cases pb : bit p b <;> cases nb' : bit n b <;> simp_all
      · cases pa : bit p a <;> cases na : bit n a <;> cases pb : bit p b <;> cases nb' : bit n b <;> simp_all
  · intro v w p n h1 h2
    rcases h1 with ⟨vU,hv⟩ | ⟨hv,rfl⟩ <;> rcases h2 with ⟨wU,hw⟩ | ⟨hw,rfl⟩
    · exact H.unique hv hw
    · exact absurd (show z ∈ U by rw [←H.unique hv hw]; exact vU) hz
    · exact absurd (show z ∈ U by rw [←H.unique hw hv]; exact wU) hz
    · rfl
  · intro v p n p' n' h1 h2
    rcases h1 with ⟨vU,hv⟩ | ⟨hv,e1⟩ <;> rcases h2 with ⟨wU,hw⟩ | ⟨hw,e2⟩
    · exact Or.inl ⟨vU,H.rect hv hw⟩
    · exact absurd (e2 ▸ vU) (pickU p' n')
    · exact absurd (e1 ▸ wU) (pickU p n)
    · refine Or.inr ⟨H.rect hv hw,?_⟩
      by_cases h : d=0
      · rw [if_pos h] at e2 ⊢
        exact e2
      · rw [if_neg h] at e1 ⊢
        exact e1
theorem kwTight {T : Sig} {k : Nat} {S : Finset Sig} (run : Live false T k S) (tight : S.card=k+1) :
    Nonempty (KWRooms S T) := by
  induction k generalizing S with
  | zero =>
    obtain ⟨rfl,_⟩ := run
    exact kwLeaf T
  | succ k ih =>
    obtain ⟨U,a,b,d,hd,rfl,_,_,hab,hfresh,tail⟩ := run
    have fresh : bin d a b ∉ U := fun h => hfresh (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem h))
    have li := live_size tail
    rw [Finset.card_insert_of_notMem fresh] at li
    have le1 := Finset.card_insert_le a (insert b U)
    have le2 := Finset.card_insert_le b U
    have ha : a ∉ U := by
      intro h
      rw [Finset.insert_eq_of_mem (Finset.mem_insert_of_mem h : a ∈ insert b U)] at tight
      omega
    have hb : b ∉ U := by
      intro h
      rw [Finset.insert_eq_of_mem h] at tight le1
      omega
    have eq : (insert (bin d a b) U).card=k+1 := by
      rw [Finset.card_insert_of_notMem fresh]
      omega
    obtain ⟨H⟩ := ih tail eq
    have d01 : d=0 ∨ d=1 := by
      rcases hd with h | ⟨h,_⟩
      · omega
      · exact Bool.noConfusion h
    exact kwFork d01 hab ha hb fresh H
def only (l : List Nat) (p n a : Nat) : Bool :=
  Nat.blt p 128 && Nat.blt n 128 && l.all (fun x => !(Nat.testBit x p) || Nat.testBit x n || Nat.beq x a)
abbrev KwD := Nat × Nat × Nat × Nat × Nat × Nat
def findW (l : List Nat) (p n : Nat) : Nat := (l.find? (fun x => Nat.testBit x p && !(Nat.testBit x n))).getD 0
def kwOK (T : Nat) (q : KwD) : Bool :=
  T.testBit q.1 && T.testBit q.2.2.2.1 && T.testBit q.2.2.2.2.2 && !(T.testBit q.2.1) && !(T.testBit q.2.2.1) && !(T.testBit q.2.2.2.2.1)
def kwList (l : List Nat) (q : KwD) : Bool :=
  let a := findW l q.1 q.2.2.1
  let b := findW l q.1 q.2.2.2.2.1
  only l q.1 q.2.2.1 a && only l q.2.2.2.1 q.2.1 a &&
  (bif Nat.beq q.1 q.2.2.2.2.2 && Nat.beq q.2.1 q.2.2.2.2.1 then !(Nat.testBit a q.1 && !(Nat.testBit a q.2.1))
   else only l q.1 q.2.2.2.2.1 b && only l q.2.2.2.2.2 q.2.1 b && !(Nat.beq a b))
theorem only_own {l : List Nat} {T p n a : Nat} (H : KWRooms ((l.map W).toFinset) (W T))
    (h : only l p n a = true) (tp : T.testBit p = true) (tn : T.testBit n = false) :
    ∃ (hp : p < 128) (hn : n < 128), H.owns (W a) ⟨p,hp⟩ ⟨n,hn⟩ := by
  simp only [only,Bool.and_eq_true,Nat.blt_eq,List.all_eq_true,Bool.or_eq_true,Bool.not_eq_true'] at h
  obtain ⟨⟨hp,hn⟩,hl⟩ := h
  refine ⟨hp,hn,?_⟩
  obtain ⟨v,hv⟩ := H.total ⟨p,hp⟩ ⟨n,hn⟩ (by rw [bit_W]; exact tp) (by rw [bit_W]; exact tn)
  obtain ⟨hm,h1,h2⟩ := H.valid hv
  obtain ⟨x,hx,rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hm)
  rw [bit_W] at h1 h2
  rcases hl x hx with (h | h) | h
  · rw [h] at h1; exact Bool.noConfusion h1
  · rw [h] at h2; exact Bool.noConfusion h2
  · rw [Nat.eq_of_beq_eq_true h] at hv
    exact hv
theorem kw_sound {T k : Nat} {l : List Nat} (nd : (l.map W).Nodup) (size : l.length = k+1) (lt : ∀ x ∈ l, x < 2^128) (q : KwD)
    (hT : kwOK T q = true) (h : kwList l q = true) : Impossible false (W T) k (l.map W).toFinset := by
  intro k' hk run
  have lb := live_size run
  rw [List.toFinset_card_of_nodup nd,List.length_map] at lb
  obtain ⟨H⟩ := kwTight run (by rw [List.toFinset_card_of_nodup nd,List.length_map]; omega)
  simp only [kwOK,Bool.and_eq_true,Bool.not_eq_true'] at hT
  obtain ⟨⟨⟨⟨⟨t1,t2⟩,t3⟩,t4⟩,t5⟩,t6⟩ := hT
  simp only [kwList,Bool.and_eq_true] at h
  obtain ⟨⟨h1,h2⟩,h3⟩ := h
  obtain ⟨hp,hna,o1⟩ := only_own H h1 t1 t5
  obtain ⟨hpa,hn,o2⟩ := only_own H h2 t2 t4
  have own := H.rect o1 o2
  cases hc : (Nat.beq q.1 q.2.2.2.2.2 && Nat.beq q.2.1 q.2.2.2.2.1)
  · rw [hc,cond_false] at h3
    simp only [Bool.and_eq_true,Bool.not_eq_true'] at h3
    obtain ⟨⟨h4,h5⟩,h6⟩ := h3
    obtain ⟨_,hnb,o3⟩ := only_own H h4 t1 t6
    obtain ⟨hpb,_,o4⟩ := only_own H h5 t3 t4
    have own' := H.rect o3 o4
    have ee := H.unique own own'
    have mem : ∀ {a : Nat}, W a ∈ (l.map W).toFinset → ∃ x ∈ l, W x = W a := by
      intro a ha
      obtain ⟨x,hx,e⟩ := List.mem_map.mp (List.mem_toFinset.mp ha)
      exact ⟨x,hx,e⟩
    have fw : ∀ p n, findW l p n < 2^128 := by
      intro p n
      unfold findW
      cases hf : l.find? (fun x => Nat.testBit x p && !(Nat.testBit x n)) with
      | none => exact Nat.two_pow_pos 128
      | some x => exact lt x (List.mem_of_find?_eq_some hf)
    have := W_inj (fw _ _) (fw _ _) ee
    rw [this,Nat.beq_refl] at h6
    exact Bool.noConfusion h6
  · rw [hc,cond_true] at h3
    have v := (H.valid own).2
    rw [bit_W,bit_W] at v
    rw [v.1,v.2] at h3
    exact Bool.noConfusion h3
abbrev StD := List Nat × List (List Nat)
def picks : List Nat → List (Nat × List Nat)
  | [] => []
  | x::xs => (x,xs) :: (picks xs).map fun p => (p.1,x::p.2)
def pairs : List Nat → List (Nat × Nat × List Nat)
  | [] => []
  | x::xs => ((picks xs).map fun p => (x,p.1,p.2)) ++ (pairs xs).map fun p => (p.1,p.2.1,x::p.2.2)
theorem picks_ok {l : List Nat} {a : Nat} (h : a ∈ l) : ∃ p ∈ picks l, p.1 = a ∧ (a::p.2).Perm l := by
  induction l with
  | nil => cases h
  | cons x xs ih =>
    rcases List.mem_cons.mp h with rfl | h
    · exact ⟨(a,xs),by simp [picks],rfl,List.Perm.refl _⟩
    · obtain ⟨p,hp,rfl,q⟩ := ih h
      refine ⟨(p.1,x::p.2),?_,rfl,?_⟩
      · simp only [picks,List.mem_cons,List.mem_map]
        exact Or.inr ⟨p,hp,rfl⟩
      · exact (List.Perm.swap x p.1 p.2).trans (q.cons x)
theorem pairs_ok {l : List Nat} {a b : Nat} (ha : a ∈ l) (hb : b ∈ l) (hab : a ≠ b) :
    ∃ p ∈ pairs l, (p.1::p.2.1::p.2.2).Perm l ∧ ((p.1 = a ∧ p.2.1 = b) ∨ (p.1 = b ∧ p.2.1 = a)) := by
  induction l with
  | nil => cases ha
  | cons x xs ih =>
    have first (c : Nat) (hc : c ∈ xs) : ∃ p ∈ pairs (x::xs), (p.1::p.2.1::p.2.2).Perm (x::xs) ∧ p.1 = x ∧ p.2.1 = c := by
      obtain ⟨p,hp,rfl,q⟩ := picks_ok hc
      refine ⟨(x,p.1,p.2),?_,q.cons x,rfl,rfl⟩
      simp only [pairs,List.mem_append,List.mem_map]
      exact Or.inl ⟨p,hp,rfl⟩
    rcases List.mem_cons.mp ha with rfl | ha2
    · rcases List.mem_cons.mp hb with rfl | hb
      · exact absurd rfl hab
      · obtain ⟨p,h1,h2,h3,h4⟩ := first b hb
        exact ⟨p,h1,h2,Or.inl ⟨h3,h4⟩⟩
    · rcases List.mem_cons.mp hb with e | hb
      · subst e
        obtain ⟨p,h1,h2,h3,h4⟩ := first a ha2
        exact ⟨p,h1,h2,Or.inr ⟨h3,h4⟩⟩
      · obtain ⟨p,hp,q,e⟩ := ih ha2 hb
        refine ⟨(p.1,p.2.1,x::p.2.2),?_,?_,e⟩
        · simp only [pairs,List.mem_append,List.mem_map]
          exact Or.inr ⟨p,hp,rfl⟩
        · exact ((List.Perm.swap x p.2.1 p.2.2).cons p.1).trans ((List.Perm.swap x p.1 _).trans (q.cons x))
def mem1 (z : Nat) (l : List Nat) : Bool := l.any fun x => Nat.beq x z
def beqL : List Nat → List Nat → Bool
  | [],[] => true
  | x::xs,y::ys => Nat.beq x y && beqL xs ys
  | _,_ => false
theorem beqL_ok {a b : List Nat} (h : beqL a b = true) : a = b := by
  induction a generalizing b with
  | nil => cases b with
    | nil => rfl
    | cons => simp [beqL] at h
  | cons x xs ih => cases b with
    | nil => simp [beqL] at h
    | cons y ys =>
      simp only [beqL,Bool.and_eq_true] at h
      rw [Nat.eq_of_beq_eq_true h.1,ih h.2]
def ins (z : Nat) : List Nat → List Nat
  | [] => [z]
  | x::xs => bif Nat.ble z x then z::x::xs else x :: ins z xs
theorem mem_ins {z v : Nat} {l : List Nat} : v ∈ ins z l ↔ v = z ∨ v ∈ l := by
  induction l with
  | nil => simp [ins]
  | cons x xs ih =>
    unfold ins
    cases Nat.ble z x
    · simp only [cond_false,List.mem_cons,ih]
      tauto
    · simp
def kidN (rest : List Nat) (a b z : Nat) (ka kb : Bool) : List Nat :=
  ins z (bif ka then ins a (bif kb then ins b rest else rest) else bif kb then ins b rest else rest)
theorem kid_fin (rest : List Nat) (a b z : Nat) (ka kb : Bool) :
    ((kidN rest a b z ka kb).map W).toFinset = (kidW rest a b z ka kb).toFinset := by
  ext v
  cases ka <;> cases kb <;> simp [kidN,kidW,kept,mem_ins] <;> aesop
def keeps : List (Bool × Bool) := [(true,true),(true,false),(false,true),(false,false)]
def bl (b : Bool) : Nat := bif b then 1 else 0
def mkCut (u : Bool) (Z : List SliceD) (c : Nat × List (Nat × Nat × Nat)) : CutV :=
  let s := Z.getD c.1 (0,0,[])
  (s.1,s.2.1,c.2.length,mkPool u (initPool s.1 s.2.2) c.2)
inductive RTree (α : Type)
  | empty
  | leaf (v : α)
  | node (l r : RTree α)
def RTree.get? {α : Type} : RTree α → Nat → Option α
  | .empty, _ => none
  | .leaf v, _ => some v
  | .node l r, i => bif Nat.beq (Nat.land i 1) 0 then l.get? (Nat.shiftRight i 1) else r.get? (Nat.shiftRight i 1)
def RTree.All {α : Type} (P : α → Prop) : RTree α → Prop
  | .empty => True
  | .leaf v => P v
  | .node l r => l.All P ∧ r.All P
theorem RTree.get_all {α : Type} {P : α → Prop} {t : RTree α} (h : t.All P) {i : Nat} {v : α}
    (hg : t.get? i = some v) : P v := by
  induction t generalizing i with
  | empty => cases hg
  | leaf x => cases hg; exact h
  | node l r ihl ihr =>
    unfold RTree.get? at hg
    cases hb : Nat.beq (Nat.land i 1) 0
    · rw [hb, Bool.cond_false] at hg; exact ihr h.2 hg
    · rw [hb, Bool.cond_true] at hg; exact ihl h.1 hg
def RTree.allB {α : Type} (p : α → Bool) : RTree α → Bool
  | .empty => true
  | .leaf v => p v
  | .node l r => l.allB p && r.allB p
theorem RTree.allB_ok {α : Type} {p : α → Bool} {t : RTree α} (h : t.allB p = true) :
    t.All (fun v => p v = true) := by
  induction t with
  | empty => trivial
  | leaf v => exact h
  | node l r ihl ihr =>
    simp only [RTree.allB, Bool.and_eq_true] at h
    exact ⟨ihl h.1, ihr h.2⟩
def RTree.map {α β : Type} (f : α → β) : RTree α → RTree β
  | .empty => .empty
  | .leaf v => .leaf (f v)
  | .node l r => .node (l.map f) (r.map f)
theorem RTree.all_map {α β : Type} {f : α → β} {P : α → Prop} {Q : β → Prop} {t : RTree α}
    (ht : t.All P) (hf : ∀ x, P x → Q (f x)) : (t.map f).All Q := by
  induction t with
  | empty => trivial
  | leaf v => exact hf v ht
  | node l r ihl ihr => exact ⟨ihl ht.1, ihr ht.2⟩
inductive BTree (α : Type)
  | leaf (xs : List α)
  | node (l r : BTree α)
def BTree.get {α : Type} : BTree α → Nat → List α
  | .leaf xs, _ => xs
  | .node l r, i => bif Nat.beq (Nat.land i 1) 0 then l.get (Nat.shiftRight i 1) else r.get (Nat.shiftRight i 1)
def h6Aux (acc : Nat) : List Nat → Nat
  | [] => Nat.land acc 63
  | x :: xs =>
    let v := Nat.land (Nat.xor (Nat.shiftRight x 29) (Nat.xor (Nat.shiftRight x 61) (Nat.xor (Nat.shiftRight x 97) (Nat.shiftRight x 117)))) 63
    h6Aux (Nat.land (Nat.xor (Nat.mul acc 3) v) 63) xs
def h6 (s : List Nat) : Nat := h6Aux 0 s
abbrev Tabs := Nat × Nat × RTree CutV × RTree (Nat × Nat) × RTree KwD
def Tabs.nc (t : Tabs) : Nat := t.1
def Tabs.ns (t : Tabs) : Nat := t.2.1
def Tabs.cuts (t : Tabs) : RTree CutV := t.2.2.1
def Tabs.seps (t : Tabs) : RTree (Nat × Nat) := t.2.2.2.1
def Tabs.kws (t : Tabs) : RTree KwD := t.2.2.2.2
abbrev StP := List Nat × List Nat
def hintOK (u : Bool) (k : Nat) (next : BTree StP) (t : Tabs) (rest : List Nat) (a b z : Nat) (ka kb : Bool) (i : Nat) : Bool :=
  bif Nat.beq i 0 then
    let kid := kidN rest a b z ka kb
    (next.get (h6 kid)).any (fun p => beqL kid p.1)
  else bif Nat.blt (i - 1) t.ns then (match t.seps.get? (i - 1) with
    | some q => sepEval u rest a b z ka kb q
    | none => false)
  else bif Nat.blt (i - 1 - t.ns) t.nc then (match t.cuts.get? (i - 1 - t.ns) with
    | some c => cutEval u k rest a b z ka kb c
    | none => false)
  else (match t.kws.get? (i - 1 - t.ns - t.nc) with
    | some q => !u && Nat.beq (kidN rest a b z ka kb).length (k+1) && kwList (kidN rest a b z ka kb) q
    | none => false)
def kidOK (u : Bool) (k : Nat) (next : BTree StP) (t : Tabs) (rest : List Nat) (hints : List Nat)
    (a b z : Nat) (kk : Bool × Bool) : Bool :=
  Nat.blt k (Nat.add (Nat.add rest.length (Nat.add (bl kk.1) (bl kk.2))) 0) ||
  hints.any (hintOK u k next t rest a b z kk.1 kk.2)
def opsOf (u : Bool) : List Nat := bif u then [0,1,2,3] else [0,1]
def pairOK (u : Bool) (k : Nat) (next : BTree StP) (t : Tabs) (s : List Nat)
    (p : Nat × Nat × List Nat) (hints : List Nat) : Bool :=
  (opsOf u).all fun o =>
    let z := nb o p.1 p.2.1
    mem1 z s || Nat.beq z 0 || Nat.beq z full ||
      keeps.all (kidOK u k next t p.2.2 hints p.1 p.2.1 z)
def asc : List Nat → Bool
  | [] => true
  | [x] => Nat.blt x (2^128)
  | x::y::l => Nat.blt x y && asc (y::l)
theorem asc_ok {l : List Nat} (h : asc l = true) : l.Pairwise (· < ·) ∧ ∀ x ∈ l, x < 2^128 := by
  induction l with
  | nil => simp
  | cons x l ih =>
    cases l with
    | nil =>
      simp only [asc,Nat.blt_eq] at h
      simpa using h
    | cons y l =>
      simp only [asc,Bool.and_eq_true,Nat.blt_eq] at h
      obtain ⟨i1,i2⟩ := ih h.2
      have hy := List.pairwise_cons.mp i1
      refine ⟨List.pairwise_cons.mpr ⟨?_,i1⟩,?_⟩
      · intro v hv
        rcases List.mem_cons.mp hv with rfl | hv
        · exact h.1
        · exact h.1.trans (hy.1 v hv)
      · intro v hv
        rcases List.mem_cons.mp hv with rfl | hv
        · exact h.1.trans (i2 y (by simp))
        · exact i2 v hv
theorem asc_nodup {l : List Nat} (h : asc l = true) : l.Nodup ∧ (l.map W).Nodup := by
  obtain ⟨h1,h2⟩ := asc_ok h
  have nd : l.Nodup := h1.imp (fun h => Nat.ne_of_lt h)
  refine ⟨nd,?_⟩
  refine nd.map_on ?_
  intro x hx y hy e
  exact W_inj (h2 x hx) (h2 y hy) e
def stOK (u : Bool) (T : Nat) (t : Tabs) (k : Nat) (next : BTree StP) (st : List Nat × List Nat) : Bool :=
  asc st.1 && !(mem1 T st.1) &&
  (pairs st.1).all (fun pr => pairOK u k next t st.1 pr st.2)
abbrev TabsP (u : Bool) (R : List Nat) (T : Nat) (t : Tabs) : Prop :=
  t.cuts.All (CutP u R T) ∧ t.seps.All (fun q => sepOK T q = true) ∧ t.kws.All (fun q => kwOK T q = true)
theorem TabsP.c {u R T t} (h : TabsP u R T t) : t.cuts.All (CutP u R T) := h.1
theorem TabsP.s {u R T t} (h : TabsP u R T t) : t.seps.All (fun q => sepOK T q = true) := h.2.1
theorem TabsP.k {u R T t} (h : TabsP u R T t) : t.kws.All (fun q => kwOK T q = true) := h.2.2
theorem cutsGoodT {u R T} {Z : List SliceD} {C : RTree (Nat × List (Nat × Nat × Nat))}
    (hZ : ∀ s ∈ Z, SliceN u R T s)
    (hC : C.allB (fun c => Nat.blt c.1 Z.length) = true) : (C.map (mkCut u Z)).All (CutP u R T) := by
  refine RTree.all_map (RTree.allB_ok hC) ?_
  intro q hq
  have hi : q.1 < Z.length := by simpa only [Nat.blt_eq] using hq
  have hm : Z.getD q.1 (0,0,[]) ∈ Z := by
    rw [List.getD_eq_getElem?_getD,List.getElem?_eq_getElem hi]
    exact List.getElem_mem hi
  obtain ⟨⟨f,roots,dom,base,nc,lo⟩,hv⟩ := hZ _ hm
  have ps : PS u f (roots.map observe) (initPool (Z.getD q.1 (0,0,[])).1 (Z.getD q.1 (0,0,[])).2.2) := by
    intro v hv'
    obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hv'
    rw [rf_land dom]
    exact base _ (List.mem_map_of_mem (hv j hj))
  obtain ⟨bank,b1,b2⟩ := mkPool_ok q.2 (Reach.start (u:=u) (roots:=roots.map observe)) ps
  refine ⟨f,roots,bank,dom,nc,?_,b2,lo⟩
  simpa [mkCut] using b1
def LevelNT (u : Bool) (T k : Nat) (D : BTree StP) : Prop :=
  ∀ b, ∀ p ∈ D.get b, Impossible u (W T) k ((p.1).map W).toFinset
theorem stStep {u R T E t k next st} (hB : baseOK T R E = true) (ht : TabsP u R T t)
    (hn : LevelNT u T k next)
    (h : stOK u T t k next st = true) : Impossible u (W T) (k+1) (st.1.map W).toFinset := by
  have b := baseOK_ok hB
  simp only [stOK,Bool.and_eq_true,Bool.not_eq_true'] at h
  obtain ⟨⟨ha,hT⟩,hz⟩ := h
  obtain ⟨nd,ndW⟩ := asc_nodup ha
  have lt := (asc_ok ha).2
  have hTm : W T ∉ st.1.map W := by
    intro hm
    obtain ⟨x,hx,e⟩ := List.mem_map.mp hm
    have := W_inj (lt x hx) b.lt e
    subst this
    have : mem1 x st.1 = true := List.any_eq_true.mpr ⟨x,hx,Nat.beq_refl x⟩
    rw [hT] at this
    exact Bool.noConfusion this
  apply enum_step ndW hTm
  intro a' ha' b' hb' d hd ka kb hab fresh hprop hlen
  obtain ⟨a,ham,rfl⟩ := List.mem_map.mp ha'
  obtain ⟨c,hcm,rfl⟩ := List.mem_map.mp hb'
  have hac : a ≠ c := fun h => hab (by rw [h])
  have inOps : ∀ {o : Nat}, allowed u o → o ∈ opsOf u := by
    intro o h
    cases u
    · rcases h with h | ⟨h,_⟩
      · have : o = 0 ∨ o = 1 := by omega
        simpa [opsOf] using this
      · exact Bool.noConfusion h
    · have : o = 0 ∨ o = 1 ∨ o = 2 ∨ o = 3 := by rcases h with h | ⟨_,h⟩ <;> omega
      simpa [opsOf] using this
  have opk : ∀ {o : Nat}, allowed u o → opOK u o = true := by
    intro o h
    cases u
    · rcases h with h | ⟨h,_⟩
      · simpa only [opOK,Bool.false_or,Nat.blt_eq] using h
      · exact Bool.noConfusion h
    · rfl
  obtain ⟨p,hp,perm,ho⟩ := pairs_ok ham hcm hac
  have hx : pairOK u k next t st.1 p st.2 = true := List.all_eq_true.mp hz p hp
  have core : ∀ (o : Nat) (ja jb : Bool), allowed u o → W (nb o p.1 p.2.1) = bin d (W a) (W c) →
      (p.2.2.length + (bl ja + bl jb) ≤ k) →
      Impossible u (W T) k (kidW p.2.2 p.1 p.2.1 (nb o p.1 p.2.1) ja jb).toFinset := by
    intro o ja jb ho4 hW hl
    have hf := List.all_eq_true.mp hx o (inOps ho4)
    simp only [Bool.or_eq_true] at hf
    have pm (v : Nat) : v ∈ st.1 ↔ v = p.1 ∨ v = p.2.1 ∨ v ∈ p.2.2 := by
      rw [←perm.mem_iff]
      simp
    rcases hf with ((hf | hf) | hf) | hf
    · exfalso
      obtain ⟨y,hy,e⟩ := List.any_eq_true.mp hf
      apply fresh
      rw [←hW,←Nat.eq_of_beq_eq_true e]
      exact List.mem_map_of_mem hy
    · exfalso
      apply hprop.1
      rw [←hW,Nat.eq_of_beq_eq_true hf]
      rfl
    · exfalso
      apply hprop.2
      rw [←hW,Nat.eq_of_beq_eq_true hf]
      exact W_full
    have hk := List.all_eq_true.mp hf (ja,jb) (by cases ja <;> cases jb <;> simp [keeps])
    simp only [kidOK,Bool.or_eq_true] at hk
    have ndp : ((p.1::p.2.1::p.2.2).map W).Nodup := (perm.map W).nodup_iff.mpr ndW
    simp only [List.map_cons,List.nodup_cons,List.mem_cons,not_or] at ndp
    have nk : (kidW p.2.2 p.1 p.2.1 (nb o p.1 p.2.1) ja jb).Nodup := by
      have n1 := kept_nd jb (W p.2.1) _ ndp.2.2 ndp.2.1
      have n2 : W p.1 ∉ kept jb (W p.2.1) (p.2.2.map W) := by
        cases jb
        · exact ndp.1.2
        · simp only [kept,ite_true,List.mem_cons,not_or]
          exact ndp.1
      refine List.nodup_cons.mpr ⟨?_,kept_nd ja _ _ n1 n2⟩
      intro hm
      apply fresh
      rw [←hW]
      have sub : W (nb o p.1 p.2.1) ∈ (p.1::p.2.1::p.2.2).map W := by
        rcases mem_kept hm with h | h
        · rw [h]; simp
        · rcases mem_kept h with h | h
          · rw [h]; simp
          · simp [h]
      exact (perm.map W).mem_iff.mp sub
    rcases hk with hk | hk
    · exfalso
      rw [Nat.blt_eq] at hk
      have : k < p.2.2.length + (bl ja + bl jb) + 0 := hk
      omega
    · obtain ⟨i,_,hi⟩ := List.any_eq_true.mp hk
      unfold hintOK at hi
      have sub : ∀ x ∈ kidN p.2.2 p.1 p.2.1 (nb o p.1 p.2.1) ja jb, x < 2^128 := by
        intro x hx
        have hx' : x = nb o p.1 p.2.1 ∨ x ∈ st.1 := by
          unfold kidN at hx
          rw [mem_ins] at hx
          rcases hx with hx | hx
          · exact Or.inl hx
          · right
            rw [pm]
            cases ja <;> cases jb <;> simp only [Bool.cond_true,Bool.cond_false,mem_ins] at hx <;> tauto
        rcases hx' with rfl | hx'
        · have l1 : p.1 < 2^128 := lt _ ((pm _).mpr (Or.inl rfl))
          have l2 : p.2.1 < 2^128 := lt _ ((pm _).mpr (Or.inr (Or.inl rfl)))
          have la : Nat.land p.1 p.2.1 < 2^128 := Nat.lt_of_le_of_lt (Nat.and_le_left) l1
          unfold nb
          cases Nat.beq o 0 <;> cases Nat.beq o 1 <;> cases Nat.beq o 2 <;>
            first | exact la | exact Nat.or_lt_two_pow l1 l2 | exact Nat.xor_lt_two_pow l1 la | exact Nat.xor_lt_two_pow l2 la
        · exact lt x hx'
      cases h0 : Nat.beq i 0
      · rw [h0,Bool.cond_false] at hi
        cases h1 : Nat.blt (i - 1) t.ns
        · rw [h1,Bool.cond_false] at hi
          cases h2 : Nat.blt (i - 1 - t.ns) t.nc
          · rw [h2,Bool.cond_false] at hi
            cases hg : t.kws.get? (i - 1 - t.ns - t.nc) with
            | none => rw [hg] at hi; exact Bool.noConfusion hi
            | some q =>
              rw [hg] at hi
              simp only [Bool.and_eq_true,Bool.not_eq_true'] at hi
              obtain ⟨⟨hu,hlen⟩,hkw⟩ := hi
              rw [←kid_fin]
              have sz := Nat.eq_of_beq_eq_true hlen
              have nd' : ((kidN p.2.2 p.1 p.2.1 (nb o p.1 p.2.1) ja jb).map W).Nodup := by
                apply List.dedup_eq_self.mp
                apply (List.dedup_sublist _).eq_of_length
                have c1 : ((kidN p.2.2 p.1 p.2.1 (nb o p.1 p.2.1) ja jb).map W).toFinset.card = (kidW p.2.2 p.1 p.2.1 (nb o p.1 p.2.1) ja jb).length := by
                  rw [kid_fin,List.toFinset_card_of_nodup nk]
                rw [List.card_toFinset] at c1
                rw [c1,List.length_map]
                have il : ∀ (z : Nat) (l : List Nat), (ins z l).length = l.length + 1 := by
                  intro z l
                  induction l with
                  | nil => rfl
                  | cons x xs ih =>
                    unfold ins
                    cases Nat.ble z x
                    · rw [Bool.cond_false,List.length_cons,ih,List.length_cons]
                    · rfl
                unfold kidN kidW
                cases ja <;> cases jb <;> simp [kept,il]
              subst hu
              exact kw_sound nd' sz sub q (RTree.get_all ht.k hg) hkw
          · rw [h2,Bool.cond_true] at hi
            cases hg : t.cuts.get? (i - 1 - t.ns) with
            | none => rw [hg] at hi; exact Bool.noConfusion hi
            | some c =>
              rw [hg] at hi
              exact cut_sound (RTree.get_all ht.c hg) (opk ho4) nk hi
        · rw [h1,Bool.cond_true] at hi
          cases hg : t.seps.get? (i - 1) with
          | none => rw [hg] at hi; exact Bool.noConfusion hi
          | some q =>
            rw [hg] at hi
            exact sep_sound (RTree.get_all ht.s hg) hi
      · rw [h0,Bool.cond_true] at hi
        obtain ⟨q, hq, e⟩ := List.any_eq_true.mp hi
        rw [←kid_fin, beqL_ok e]
        exact hn _ q hq
  have rp : (((st.1.map W).erase (W a)).erase (W c)).Perm (p.2.2.map W) := by
    have e : (W a :: W c :: p.2.2.map W).Perm (st.1.map W) := by
      rcases ho with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
      · exact perm.map W
      · exact (List.Perm.swap _ _ _).trans (perm.map W)
    have e1 := e.erase (W a)
    rw [List.erase_cons_head] at e1
    have e2 := e1.erase (W c)
    rw [List.erase_cons_head] at e2
    exact e2.symm
  have lenr : (((st.1.map W).erase (W a)).erase (W c)).length = p.2.2.length := by
    rw [rp.length_eq,List.length_map]
  have fits : p.2.2.length + (bl ka + bl kb) ≤ k := by
    have h := hlen
    unfold childTwo at h
    cases ka <;> cases kb <;> simp [kept,lenr] at h <;> simp [bl] <;> omega
  rw [Nat.add_sub_cancel]
  rcases ho with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · have r := core d ka kb hd (W_nb _ _ _) fits
    have e : (childTwo (st.1.map W) (W p.1) (W p.2.1) d ka kb).toFinset = (kidW p.2.2 p.1 p.2.1 (nb d p.1 p.2.1) ka kb).toFinset := by
      unfold childTwo kidW
      rw [W_nb]
      ext v
      cases ka <;> cases kb <;> simp [kept,rp.mem_iff]
    rw [e]
    exact r
  · have hfl := flip_flip hd
    have r := core (flipOp d) kb ka hfl.1 (by rw [W_nb]; exact (bin_flip hd _ _).symm) (by omega)
    have e : (childTwo (st.1.map W) (W p.2.1) (W p.1) d ka kb).toFinset = (kidW p.2.2 p.1 p.2.1 (nb (flipOp d) p.1 p.2.1) kb ka).toFinset := by
      unfold childTwo kidW
      rw [W_nb,bin_flip hd]
      ext v
      cases ka <;> cases kb <;> simp [kept,rp.mem_iff] <;> tauto
    rw [e]
    exact r
def bad2 (f : Nat → Bool) : List Nat → Option (List Nat)
  | [] => some []
  | x :: xs =>
    match bad2 f xs with
    | none => none
    | some bs =>
      bif f x then some bs
      else match bs with
        | [] => some [x]
        | [y] => some [x, y]
        | _ => none
theorem bad2_ok {f : Nat → Bool} {l bs : List Nat} (h : bad2 f l = some bs) :
    ∀ x ∈ l, x ∉ bs → f x = true := by
  induction l generalizing bs with
  | nil => intro x hx; cases hx
  | cons a xs ih =>
    unfold bad2 at h
    cases hb : bad2 f xs with
    | none => rw [hb] at h; cases h
    | some bs' =>
      rw [hb] at h; dsimp at h
      cases hfa : f a
      · rw [hfa, Bool.cond_false] at h
        cases bs' with
        | nil =>
          injection h with h; subst h; intro x hx hnx
          rcases List.mem_cons.mp hx with rfl | hx
          · exact False.elim (hnx (by simp))
          · exact ih hb x hx (by simp)
        | cons y ys =>
          cases ys with
          | nil =>
            injection h with h; subst h; intro x hx hnx
            rcases List.mem_cons.mp hx with rfl | hx
            · exact False.elim (hnx (by simp))
            · exact ih hb x hx (fun hxy => hnx (by simp at hxy ⊢; right; exact hxy))
          | cons _ _ => cases h
      · rw [hfa, Bool.cond_true] at h
        injection h with h; subst h; intro x hx hnx
        rcases List.mem_cons.mp hx with rfl | hx
        · exact hfa
        · exact ih hb x hx hnx
def allIn2 (a b : Nat) : List Nat → Bool
  | [] => true
  | x :: xs => (Nat.beq x a || Nat.beq x b) && allIn2 a b xs
theorem allIn2_ok {a b : Nat} {bs : List Nat} (h : allIn2 a b bs = true) :
    ∀ x ∈ bs, x = a ∨ x = b := by
  induction bs with
  | nil => intro x hx; cases hx
  | cons y ys ih =>
    simp only [allIn2, Bool.and_eq_true, Bool.or_eq_true] at h
    intro x hx
    rcases List.mem_cons.mp hx with rfl | hx
    · exact h.1.imp Nat.eq_of_beq_eq_true Nat.eq_of_beq_eq_true
    · exact ih h.2 x hx
theorem not_mem1_ok {x : Nat} {l : List Nat} (h : !(mem1 x l) = true) : x ∉ l := by
  intro hm
  have : mem1 x l = true := List.any_eq_true.mpr ⟨x, hm, Nat.beq_refl x⟩
  rw [this] at h; exact Bool.noConfusion h
theorem sumc_perm {d : Nat} {l1 l2 : List Nat} (hp : l1.Perm l2) : sumc d l1 = sumc d l2 := by
  induction hp with
  | nil => rfl
  | cons x _ ih => simp only [sumc, ih]
  | swap x y l => simp only [sumc, Nat.add_eq]; omega
  | trans _ _ ih1 ih2 => exact ih1.trans ih2
def splitHints (t : Tabs) : List Nat → Bool × List (Nat × Nat) × List CutV × List KwD
  | [] => (false, [], [], [])
  | i :: hs =>
    let r := splitHints t hs
    bif Nat.beq i 0 then (true, r.2.1, r.2.2.1, r.2.2.2)
    else bif Nat.blt (i - 1) t.ns then
      match t.seps.get? (i - 1) with
      | some q => (r.1, q :: r.2.1, r.2.2.1, r.2.2.2)
      | none => r
    else bif Nat.blt (i - 1 - t.ns) t.nc then
      match t.cuts.get? (i - 1 - t.ns) with
      | some c => (r.1, r.2.1, c :: r.2.2.1, r.2.2.2)
      | none => r
    else
      match t.kws.get? (i - 1 - t.ns - t.nc) with
      | some q => (r.1, r.2.1, r.2.2.1, q :: r.2.2.2)
      | none => r
theorem splitHints_ok {t : Tabs} {hs : List Nat} :
    ((splitHints t hs).1 = true → ∃ i ∈ hs, Nat.beq i 0 = true) ∧
    (∀ q ∈ (splitHints t hs).2.1, ∃ i ∈ hs, Nat.beq i 0 = false ∧ Nat.blt (i - 1) t.ns = true ∧ t.seps.get? (i - 1) = some q) ∧
    (∀ c ∈ (splitHints t hs).2.2.1, ∃ i ∈ hs, Nat.beq i 0 = false ∧ Nat.blt (i - 1) t.ns = false ∧ Nat.blt (i - 1 - t.ns) t.nc = true ∧ t.cuts.get? (i - 1 - t.ns) = some c) ∧
    (∀ q ∈ (splitHints t hs).2.2.2, ∃ i ∈ hs, Nat.beq i 0 = false ∧ Nat.blt (i - 1) t.ns = false ∧ Nat.blt (i - 1 - t.ns) t.nc = false ∧ t.kws.get? (i - 1 - t.ns - t.nc) = some q) := by
  induction hs with
  | nil => simp [splitHints]
  | cons i hs ih =>
    obtain ⟨h0, h1, h2, h3⟩ := ih
    have lift0 : (splitHints t hs).1 = true → ∃ j ∈ i :: hs, Nat.beq j 0 = true :=
      fun h => let ⟨j, hj, e⟩ := h0 h; ⟨j, List.mem_cons_of_mem _ hj, e⟩
    have lift1 : ∀ q ∈ (splitHints t hs).2.1, ∃ j ∈ i :: hs, Nat.beq j 0 = false ∧ Nat.blt (j - 1) t.ns = true ∧ t.seps.get? (j - 1) = some q :=
      fun q hq => let ⟨j, hj, e⟩ := h1 q hq; ⟨j, List.mem_cons_of_mem _ hj, e⟩
    have lift2 : ∀ c ∈ (splitHints t hs).2.2.1, ∃ j ∈ i :: hs, Nat.beq j 0 = false ∧ Nat.blt (j - 1) t.ns = false ∧ Nat.blt (j - 1 - t.ns) t.nc = true ∧ t.cuts.get? (j - 1 - t.ns) = some c :=
      fun c hc => let ⟨j, hj, e⟩ := h2 c hc; ⟨j, List.mem_cons_of_mem _ hj, e⟩
    have lift3 : ∀ q ∈ (splitHints t hs).2.2.2, ∃ j ∈ i :: hs, Nat.beq j 0 = false ∧ Nat.blt (j - 1) t.ns = false ∧ Nat.blt (j - 1 - t.ns) t.nc = false ∧ t.kws.get? (j - 1 - t.ns - t.nc) = some q :=
      fun q hq => let ⟨j, hj, e⟩ := h3 q hq; ⟨j, List.mem_cons_of_mem _ hj, e⟩
    unfold splitHints
    cases hi0 : Nat.beq i 0
    · simp only [Bool.cond_false]
      cases hi1 : Nat.blt (i - 1) t.ns
      · simp only [Bool.cond_false]
        cases hi2 : Nat.blt (i - 1 - t.ns) t.nc
        · simp only [Bool.cond_false]
          cases hg : t.kws.get? (i - 1 - t.ns - t.nc) with
          | none => exact ⟨lift0, lift1, lift2, lift3⟩
          | some q0 =>
            refine ⟨lift0, lift1, lift2, fun q hq => ?_⟩
            rcases List.mem_cons.mp hq with rfl | hq
            · exact ⟨i, List.mem_cons_self .., hi0, hi1, hi2, hg⟩
            · exact lift3 q hq
        · simp only [Bool.cond_true]
          cases hg : t.cuts.get? (i - 1 - t.ns) with
          | none => exact ⟨lift0, lift1, lift2, lift3⟩
          | some c0 =>
            refine ⟨lift0, lift1, fun c hc => ?_, lift3⟩
            rcases List.mem_cons.mp hc with rfl | hc
            · exact ⟨i, List.mem_cons_self .., hi0, hi1, hi2, hg⟩
            · exact lift2 c hc
      · simp only [Bool.cond_true]
        cases hg : t.seps.get? (i - 1) with
        | none => exact ⟨lift0, lift1, lift2, lift3⟩
        | some q0 =>
          refine ⟨lift0, fun q hq => ?_, lift2, lift3⟩
          rcases List.mem_cons.mp hq with rfl | hq
          · exact ⟨i, List.mem_cons_self .., hi0, hi1, hg⟩
          · exact lift1 q hq
    · simp only [Bool.cond_true]
      exact ⟨fun _ => ⟨i, List.mem_cons_self .., hi0⟩, lift1, lift2, lift3⟩
abbrev SepS := (Nat × Nat) × List Nat
abbrev CutS := Nat × Nat × Nat × List Nat × List Nat × Nat
abbrev SepP := (Nat × Nat) × Bool × Bool
abbrev CutP0 := Nat × Nat × Nat × List Nat × Nat × Nat × Bool × Bool
def mkSepsS (u : Bool) (s : List Nat) (ss : List (Nat × Nat)) : List SepS :=
  ss.filterMap fun q => match bad2 (same u q) s with | some bs => some (q, bs) | none => none
def mkCutsS (u : Bool) (k : Nat) (s : List Nat) (cs : List CutV) : List CutS :=
  let sLen1 := Nat.add s.length 1
  cs.filterMap fun c => match c with
    | (d, L, pr, P) =>
      bif Nat.blt (Nat.add k pr) (Nat.add L sLen1) then
        match bad2 (av u d P) s with | some bs => some (d, L, pr, P, bs, sumc d s) | none => none
      else none
def mkSepsP (a b : Nat) (sepsS : List SepS) : List SepP :=
  sepsS.filterMap fun q => bif allIn2 a b q.2 then some (q.1, !(mem1 a q.2), !(mem1 b q.2)) else none
def mkCutsP (k a b : Nat) (cutsS : List CutS) : List CutP0 :=
  cutsS.filterMap fun c => match c with
    | (d, L, pr, P, bs, tot) =>
      bif allIn2 a b bs then some (d, Nat.add k pr, Nat.add L tot, P, cn d a, cn d b, !(mem1 a bs), !(mem1 b bs)) else none
def mkSepsZ (u : Bool) (z : Nat) (sepsP : List SepP) : List (Bool × Bool) :=
  sepsP.filterMap fun q => bif same u q.1 z then some q.2 else none
def mkCutsZ (u : Bool) (z : Nat) (cutsP : List CutP0) : List (Nat × Nat × Nat × Nat × Bool × Bool × Bool) :=
  cutsP.filterMap fun c => match c with
    | (d, kp, lt, P, ca, cb, ava, avb) =>
      let ltz := Nat.add lt (cn d z)
      bif Nat.blt kp ltz then
        let avz := av u d P z
        bif avz || (ava && avb) then some (kp, ltz, ca, cb, ava, avb, avz) else none
      else none
def pairOKF (u : Bool) (k : Nat) (next : BTree StP) (un : Bool) (sepsS : List SepS) (cutsS : List CutS)
    (kws : List KwD) (s : List Nat) (p : Nat × Nat × List Nat) : Bool :=
  let a := p.1; let b := p.2.1; let rest := p.2.2
  let sepsP := mkSepsP a b sepsS
  let cutsP := mkCutsP k a b cutsS
  (opsOf u).all fun o =>
    let z := nb o a b
    mem1 z s || Nat.beq z 0 || Nat.beq z full ||
      let sepsZ := mkSepsZ u z sepsP
      sepsZ.any (fun q => q.1 && q.2) ||
        let remK := keeps.filter fun kk =>
          !(Nat.blt k (Nat.add rest.length (Nat.add (bl kk.1) (bl kk.2))) ||
            sepsZ.any (fun q => (!kk.1 || q.1) && (!kk.2 || q.2)))
        remK.isEmpty ||
          let cutsZ := mkCutsZ u z cutsP
          remK.all fun kk =>
            cutsZ.any (fun c => match c with
              | (kp, ltz, ca, cb, ava, avb, avz) =>
                (!kk.1 || ava) && (!kk.2 || avb) &&
                Nat.blt (Nat.add (bif avz then kp else Nat.add kp 1)
                  (Nat.add (bif kk.1 then 0 else ca) (bif kk.2 then 0 else cb))) ltz) ||
            (un && (let kid := kidN rest a b z kk.1 kk.2; (next.get (h6 kid)).any (fun q => beqL kid q.1))) ||
            (!u && !kws.isEmpty && (let kid := kidN rest a b z kk.1 kk.2; Nat.beq kid.length (Nat.add k 1) && kws.any (kwList kid)))
def stOKF (u : Bool) (T : Nat) (t : Tabs) (k : Nat) (next : BTree StP) (st : StP) : Bool :=
  asc st.1 && !(mem1 T st.1) &&
  let sh := splitHints t st.2
  (pairs st.1).all (pairOKF u k next sh.1 (mkSepsS u st.1 sh.2.1) (mkCutsS u k st.1 sh.2.2.1) sh.2.2.2 st.1)
theorem pairs_perm : ∀ (l : List Nat), ∀ q ∈ pairs l, (q.1 :: q.2.1 :: q.2.2).Perm l
  | [], _, hq => by cases hq
  | x :: xs, q, hq => by
    simp only [pairs, List.mem_append, List.mem_map] at hq
    rcases hq with ⟨⟨y, r⟩, hy, rfl⟩ | ⟨⟨a, b, r⟩, hab, rfl⟩
    · have hp1 : ∀ (m : List Nat), ∀ pr ∈ picks m, (pr.1 :: pr.2).Perm m := by
        intro m; induction m with
        | nil => intro pr hpr; cases hpr
        | cons z zs ihz =>
          intro pr hpr; simp only [picks, List.mem_cons, List.mem_map] at hpr
          rcases hpr with rfl | ⟨⟨w, rw_⟩, hw, rfl⟩
          · exact List.Perm.refl _
          · exact (List.Perm.swap _ _ _).trans ((ihz _ hw).cons z)
      exact (hp1 xs _ hy).cons x
    · have h1 := (pairs_perm xs (a, b, r) hab).cons x
      exact ((List.Perm.swap x b r).cons a).trans ((List.Perm.swap x a (b :: r)).trans h1)
theorem stOKF_sound {u T t k next st} (h : stOKF u T t k next st = true) :
    stOK u T t k next st = true := by
  unfold stOKF at h; simp only [Bool.and_eq_true] at h
  obtain ⟨⟨ha, hT⟩, hpairs⟩ := h
  unfold stOK; simp only [Bool.and_eq_true, ha, hT, true_and]
  obtain ⟨nd, _⟩ := asc_nodup ha
  obtain ⟨hsh0, hsh1, hsh2, hsh3⟩ := splitHints_ok (t := t) (hs := st.2)
  rw [List.all_eq_true]; intro p hp
  have hpf := List.all_eq_true.mp hpairs p hp
  have hperm : (p.1 :: p.2.1 :: p.2.2).Perm st.1 := pairs_perm st.1 p hp
  have hndp : (p.1 :: p.2.1 :: p.2.2).Nodup := hperm.nodup_iff.mpr nd
  simp only [List.nodup_cons, List.mem_cons, not_or] at hndp
  have hlen : p.2.2.length + 2 = st.1.length := by have := hperm.length_eq; simp at this; omega
  unfold pairOK; unfold pairOKF at hpf; rw [List.all_eq_true] at hpf ⊢
  intro o ho; have hfo := hpf o ho; simp only [Bool.or_eq_true] at hfo ⊢
  rcases hfo with ((hz | h0) | hf) | hrest
  · exact Or.inl (Or.inl (Or.inl hz))
  · exact Or.inl (Or.inl (Or.inr h0))
  · exact Or.inl (Or.inr hf)
  · right; rw [List.all_eq_true]; intro kk hkk; simp only [kidOK, Bool.or_eq_true]
    cases hbud : Nat.blt k (Nat.add p.2.2.length (Nat.add (bl kk.1) (bl kk.2)))
    · right
      let sepsZ := mkSepsZ u (nb o p.1 p.2.1) (mkSepsP p.1 p.2.1 (mkSepsS u st.1 (splitHints t st.2).2.1))
      have sep_hit : ∀ qr ∈ sepsZ, (!kk.1 || qr.1) && (!kk.2 || qr.2) = true →
          st.2.any (hintOK u k next t p.2.2 p.1 p.2.1 (nb o p.1 p.2.1) kk.1 kk.2) = true := by
        intro qr hqr hqok
        simp only [sepsZ, mkSepsZ, mkSepsP, mkSepsS, List.mem_filterMap] at hqr
        obtain ⟨⟨q0, sa, sb⟩, ⟨⟨q1, bs⟩, ⟨q2, hq2, hbad⟩, hall⟩, hsz⟩ := hqr
        cases hbd : bad2 (same u q2) st.1 with
        | none => rw [hbd] at hbad; cases hbad
        | some bs' =>
          rw [hbd] at hbad; cases hbad
          cases ha2 : allIn2 p.1 p.2.1 bs with
          | false => rw [ha2, Bool.cond_false] at hall; cases hall
          | true =>
            rw [ha2, Bool.cond_true] at hall; cases hall
            cases hsz' : same u q1 (nb o p.1 p.2.1) with
            | false => rw [hsz', Bool.cond_false] at hsz; cases hsz
            | true =>
              rw [hsz', Bool.cond_true] at hsz; cases hsz
              obtain ⟨i, hi, hi0, hi1, hg⟩ := hsh1 q1 hq2
              rw [List.any_eq_true]; refine ⟨i, hi, ?_⟩
              simp only [hintOK, hi0, Bool.cond_false, hi1, Bool.cond_true, hg, sepEval, hsz', true_and, Bool.and_eq_true]
              simp only [Bool.and_eq_true] at hqok
              refine ⟨⟨?_, ?_⟩, ?_⟩
              · cases hkk1 : kk.1
                · rfl
                · rw [hkk1] at hqok
                  have h1 : !(mem1 p.1 bs) = true := by simpa using hqok.1
                  simpa using bad2_ok hbd p.1 (hperm.mem_iff.mp (by simp)) (not_mem1_ok h1)
              · cases hkk2 : kk.2
                · rfl
                · rw [hkk2] at hqok
                  have h2 : !(mem1 p.2.1 bs) = true := by simpa using hqok.2
                  simpa using bad2_ok hbd p.2.1 (hperm.mem_iff.mp (by simp)) (not_mem1_ok h2)
              · rw [List.all_eq_true]; intro x hx
                apply bad2_ok hbd x (hperm.mem_iff.mp (by simp [hx]))
                intro hxb; rcases allIn2_ok ha2 x hxb with rfl | rfl
                · exact hndp.1.2 hx
                · exact hndp.2.1 hx
      rcases hrest with hsepsAll | hrest
      · obtain ⟨qr, hqr, hqok⟩ := List.any_eq_true.mp hsepsAll
        simp only [Bool.and_eq_true] at hqok
        exact sep_hit qr hqr (by simp [hqok.1, hqok.2])
      · cases hseps1 : sepsZ.any (fun q => (!kk.1 || q.1) && (!kk.2 || q.2))
        · have hmemRem : kk ∈ keeps.filter (fun kk =>
              !(Nat.blt k (Nat.add p.2.2.length (Nat.add (bl kk.1) (bl kk.2))) ||
                sepsZ.any (fun q => (!kk.1 || q.1) && (!kk.2 || q.2)))) := by
            rw [List.mem_filter]; refine ⟨hkk, ?_⟩; simp only [hbud, Bool.false_or, hseps1, Bool.not_false]
          rcases hrest with hempty | hallRem
          · rw [List.isEmpty_iff] at hempty; rw [hempty] at hmemRem; cases hmemRem
          · have hkk_ok := List.all_eq_true.mp hallRem kk hmemRem
            simp only [Bool.or_eq_true] at hkk_ok
            rcases hkk_ok with (hcut | hnext) | hkw
            · obtain ⟨cz, hcz, hczok⟩ := List.any_eq_true.mp hcut
              simp only [mkCutsZ, mkCutsP, mkCutsS, List.mem_filterMap] at hcz
              obtain ⟨⟨d, kp, lt, P, ca, cb, ava, avb⟩, ⟨⟨d1, L, pr, P1, bs, tot⟩, ⟨⟨d2, L2, pr2, P2⟩, hc2, hbad⟩, hall⟩, hczm⟩ := hcz
              cases hlt0 : Nat.blt (Nat.add k pr2) (Nat.add L2 (Nat.add st.1.length 1)) with
              | false => rw [hlt0, Bool.cond_false] at hbad; cases hbad
              | true =>
                rw [hlt0, Bool.cond_true] at hbad
                cases hbd : bad2 (av u d2 P2) st.1 with
                | none => rw [hbd] at hbad; cases hbad
                | some bs' =>
                  rw [hbd] at hbad; cases hbad
                  cases ha2 : allIn2 p.1 p.2.1 bs with
                  | false => rw [ha2, Bool.cond_false] at hall; cases hall
                  | true =>
                    rw [ha2, Bool.cond_true] at hall; cases hall
                    cases hlt1 : Nat.blt (Nat.add k pr2) (Nat.add (Nat.add L2 (sumc d2 st.1)) (cn d2 (nb o p.1 p.2.1))) with
                    | false => rw [hlt1, Bool.cond_false] at hczm; cases hczm
                    | true =>
                      rw [hlt1, Bool.cond_true] at hczm
                      cases hav0 : av u d2 P2 (nb o p.1 p.2.1) || (!(mem1 p.1 bs) && !(mem1 p.2.1 bs)) with
                      | false => rw [hav0, Bool.cond_false] at hczm; cases hczm
                      | true =>
                        rw [hav0, Bool.cond_true] at hczm; cases hczm
                        obtain ⟨i, hi, hi0, hi1, hi2, hg⟩ := hsh2 (d2, L2, pr2, P2) hc2
                        rw [List.any_eq_true]; refine ⟨i, hi, ?_⟩
                        simp only [hintOK, hi0, Bool.cond_false, hi1, Bool.cond_false, hi2, Bool.cond_true, hg, cutEval, Bool.and_eq_true]
                        have hsum : sumc d2 st.1 = cn d2 p.1 + cn d2 p.2.1 + sumc d2 p.2.2 := by
                          rw [←sumc_perm hperm]; simp only [sumc, Nat.add_eq]; omega
                        have hrest_av : p.2.2.all (av u d2 P2) = true := by
                          rw [List.all_eq_true]; intro x hx
                          apply bad2_ok hbd x (hperm.mem_iff.mp (by simp [hx]))
                          intro hxb; rcases allIn2_ok ha2 x hxb with rfl | rfl
                          · exact hndp.1.2 hx
                          · exact hndp.2.1 hx
                        simp only [Bool.and_eq_true, Bool.or_eq_true, Nat.blt_eq, Nat.add_eq] at hczok hlt0
                        have hka : keepB u d2 P2 kk.1 p.1 = true := by
                          cases hkk1 : kk.1
                          · rfl
                          · rw [hkk1] at hczok
                            have h1 : !(mem1 p.1 bs) = true := by simpa using hczok.1.1
                            simpa [keepB] using bad2_ok hbd p.1 (hperm.mem_iff.mp (by simp)) (not_mem1_ok h1)
                        have hkb : keepB u d2 P2 kk.2 p.2.1 = true := by
                          cases hkk2 : kk.2
                          · rfl
                          · rw [hkk2] at hczok
                            have h2 : !(mem1 p.2.1 bs) = true := by simpa using hczok.1.2
                            simpa [keepB] using bad2_ok hbd p.2.1 (hperm.mem_iff.mp (by simp)) (not_mem1_ok h2)
                        have hsc : (bif av u d2 P2 (nb o p.1 p.2.1) then k + pr2 else k + pr2 + 1) <
                            L2 + ((sumc d2 p.2.2 + cn d2 (nb o p.1 p.2.1)) + (keepC d2 kk.1 p.1 + keepC d2 kk.2 p.2.1)) := by
                          have h1 := hczok.2
                          cases hkk1 : kk.1 <;> cases hkk2 : kk.2 <;> simp only [hkk1, hkk2, keepC, Bool.cond_true, Bool.cond_false] at h1 ⊢ <;> omega
                        refine ⟨?_, ⟨⟨⟨⟨?_, ?_⟩, hka⟩, hkb⟩, hrest_av⟩⟩
                        · rw [Nat.blt_eq]; simp only [Nat.add_eq]; omega
                        · rw [Nat.blt_eq]; simp only [Nat.add_eq]
                          cases havz : av u d2 P2 (nb o p.1 p.2.1) <;> simp only [havz, Bool.cond_true, Bool.cond_false] at hsc <;> omega
                        · cases havz : av u d2 P2 (nb o p.1 p.2.1)
                          · rw [havz, Bool.false_or, Bool.and_eq_true] at hav0
                            simp only [havz, Bool.cond_false, Bool.and_eq_true, Nat.blt_eq, Nat.add_eq] at hsc ⊢
                            exact ⟨⟨hsc, bad2_ok hbd p.1 (hperm.mem_iff.mp (by simp)) (not_mem1_ok hav0.1)⟩,
                              bad2_ok hbd p.2.1 (hperm.mem_iff.mp (by simp)) (not_mem1_ok hav0.2)⟩
                          · rfl
            · simp only [Bool.and_eq_true] at hnext
              obtain ⟨i, hi, hi0⟩ := hsh0 hnext.1
              rw [List.any_eq_true]; refine ⟨i, hi, ?_⟩
              simp only [hintOK, hi0, Bool.cond_true]; exact hnext.2
            · simp only [Bool.and_eq_true] at hkw
              obtain ⟨q, hq, hqok⟩ := List.any_eq_true.mp hkw.2.2
              obtain ⟨i, hi, hi0, hi1, hi2, hg⟩ := hsh3 q hq
              rw [List.any_eq_true]; refine ⟨i, hi, ?_⟩
              simp only [hintOK, hi0, Bool.cond_false, hi1, Bool.cond_false, hi2, Bool.cond_false, hg, Bool.and_eq_true]
              exact ⟨⟨hkw.1.1, hkw.2.1⟩, hqok⟩
        · obtain ⟨qr, hqr, hqok⟩ := List.any_eq_true.mp hseps1
          exact sep_hit qr hqr hqok
    · exact Or.inl (by simpa [Nat.add_zero] using hbud)
def stOKP (u : Bool) (T : Nat) (t : Tabs) (k : Nat) (next : BTree StP) (p : StP) : Bool :=
  stOKF u T t k next p
def levelOKP (u : Bool) (T : Nat) (t : Tabs) (k : Nat) (next : BTree StP) (D : List StP) : Bool :=
  D.all (stOKP u T t k next)
theorem levelLeaf {u R T E t k next xs} (hB : baseOK T R E = true) (ht : TabsP u R T t)
    (hI : LevelNT u T k next) (h : levelOKP u T t k next xs = true) :
    LevelNT u T (k+1) (.leaf xs) := by
  intro _ p hp
  exact stStep hB ht hI (stOKF_sound (List.all_eq_true.mp h p hp))
theorem levelEmpty {u T k} : LevelNT u T k (.leaf []) := by
  intro _ _ hp; cases hp
theorem levelNode {u T k l r} (hl : LevelNT u T k l) (hr : LevelNT u T k r) :
    LevelNT u T k (.node l r) := by
  intro b p hp
  unfold BTree.get at hp
  cases hb : Nat.beq (Nat.land b 1) 0
  · rw [hb, Bool.cond_false] at hp; exact hr _ p hp
  · rw [hb, Bool.cond_true] at hp; exact hl _ p hp
theorem levelLeafChunks {u R T E t k next} (hB : baseOK T R E = true) (ht : TabsP u R T t)
    (hI : LevelNT u T k next) (cs : List (List StP))
    (h : ∀ c ∈ cs, levelOKP u T t k next c = true) :
    LevelNT u T (k+1) (.leaf cs.flatten) := by
  intro _ p hp
  obtain ⟨c, hc, hp⟩ := List.mem_flatten.mp hp
  exact stStep hB ht hI (stOKF_sound (List.all_eq_true.mp (h c hc) p hp))
theorem lowSearchT {u R T E K D} (hB : baseOK T R E = true) (hI : LevelNT u T K D)
    (b : Nat) (h : (D.get b).any (fun p => beqL (R.map xN) (p.1)) = true) : LowN u R T (K+1) := by
  apply lowOf hB
  obtain ⟨q, hq, e⟩ := List.any_eq_true.mp h
  have := hI b q hq
  rw [←beqL_ok e] at this
  simpa only [rootsW,List.map_map,Function.comp_def] using this
def wiresLe (r s : Row) (w : List Sig) : Prop :=
  ∀ i, bit r (w.getD i zero) = true → bit s (w.getD i zero) = true
theorem mono_step {r s : Row} {w : List Sig} {g : Gate}
    (hg : g.op ∈ ({GateOp.and, GateOp.or, GateOp.not} : Set GateOp))
    (hnot : isNot g = false) (hle : wiresLe r s w) :
    wiresLe r s (w ++ [gv w g]) := by
  have hv : bit r (gv w g) = true → bit s (gv w g) = true := by
    obtain ⟨o, l⟩ := g
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hg
    rcases hg with rfl | rfl | rfl
    · clear hnot
      induction l with
      | nil => simp [gv, bit_one]
      | cons a l ih =>
        change bit r (prime false _ _) = true → bit s (prime false _ _) = true
        simp only [bit_prime, Bool.false_eq_true, ite_false, Bool.and_eq_true]
        exact fun ⟨h1, h2⟩ => ⟨hle a h1, ih h2⟩
    · clear hnot
      induction l with
      | nil => simp [gv, bit_zero]
      | cons a l ih =>
        change bit r (prime true _ _) = true → bit s (prime true _ _) = true
        simp only [bit_prime, ite_true, Bool.or_eq_true]
        exact fun h => h.elim (fun h1 => Or.inl (hle a h1)) (fun h2 => Or.inr (ih h2))
    · simp [isNot] at hnot
  intro i
  simp only [List.getD_eq_getElem?_getD]
  by_cases hi : i < w.length
  · rw [List.getElem?_append_left hi]
    simpa only [List.getD_eq_getElem?_getD] using hle i
  · by_cases heq : i = w.length
    · subst heq
      rw [List.getElem?_append_right (Nat.le_refl _), Nat.sub_self]
      simpa using hv
    · rw [List.getElem?_eq_none (by simp; omega)]
      simp [bit_zero]
theorem mono_exec {r s : Row} (gs : List Gate) (w : List Sig)
    (hleg : ∀ g ∈ gs, g.op ∈ ({GateOp.and, GateOp.or, GateOp.not} : Set GateOp))
    (hnot : ∀ g ∈ gs, isNot g = false) (hle : wiresLe r s w) :
    wiresLe r s (execute gs w) := by
  induction gs generalizing w with
  | nil => exact hle
  | cons g gs ih =>
    exact ih (w ++ [gv w g])
      (fun a ha => hleg a (by simp [ha]))
      (fun a ha => hnot a (by simp [ha]))
      (mono_step (hleg g (by simp)) (hnot g (by simp)) hle)
theorem execute_append (gs1 gs2 : List Gate) (w : List Sig) :
    execute (gs1 ++ gs2) w = execute gs2 (execute gs1 w) :=
  List.foldl_append ..
theorem split_one_not (gs : List Gate) (h1 : gs.countP isNot = 1) :
    ∃ gs1 g gs2, gs = gs1 ++ g :: gs2 ∧ isNot g = true ∧
      (∀ x ∈ gs1, isNot x = false) ∧ (∀ x ∈ gs2, isNot x = false) := by
  induction gs with
  | nil => simp at h1
  | cons x xs ih =>
    rw [List.countP_cons] at h1
    cases hx : isNot x
    · simp only [hx, Bool.false_eq_true, ↓reduceIte, Nat.add_zero] at h1
      obtain ⟨gs1, g, gs2, rfl, hg, h1', h2'⟩ := ih h1
      exact ⟨x :: gs1, g, gs2, rfl, hg, fun a ha => by rcases List.mem_cons.mp ha with rfl | ha; exact hx; exact h1' a ha, h2'⟩
    · simp only [hx, ↓reduceIte] at h1
      have h0 : xs.countP isNot = 0 := by omega
      have hall : ∀ y ∈ xs, isNot y = false := by
        intro y hy
        cases hy' : isNot y
        · rfl
        · have : 0 < xs.countP isNot := List.countP_pos_iff.mpr ⟨y, hy, hy'⟩
          omega
      exact ⟨[], x, xs, rfl, hx, by simp, hall⟩
theorem wiresLe_append_not {r s : Row} {w : List Sig} {h : Sig}
    (hle : wiresLe r s w) (hn : bit r (neg h) = true → bit s (neg h) = true) :
    wiresLe r s (w ++ [neg h]) := by
  intro i
  simp only [List.getD_eq_getElem?_getD]
  by_cases hi : i < w.length
  · rw [List.getElem?_append_left hi]
    simpa only [List.getD_eq_getElem?_getD] using hle i
  · by_cases heq : i = w.length
    · subst heq
      rw [List.getElem?_append_right (Nat.le_refl _), Nat.sub_self]
      simpa using hn
    · rw [List.getElem?_eq_none (by simp; omega)]
      simp [bit_zero]
theorem one_not_collapse {gs : List Gate} {w0 : List Sig} {outIdx : Nat} {T : Sig}
    (hleg : ∀ g ∈ gs, g.op ∈ ({GateOp.and, GateOp.or, GateOp.not} : Set GateOp))
    (h1 : gs.countP isNot = 1)
    (h0r : ∀ r : Row, wiresLe ⟨0, by omega⟩ r w0)
    (hr1 : ∀ r : Row, wiresLe r ⟨127, by omega⟩ w0)
    (hT0 : bit ⟨0, by omega⟩ T = true) (hT1 : bit ⟨127, by omega⟩ T = false)
    (hout : (execute gs w0).getD outIdx zero = T) :
    ∃ gs1, gs1.length < gs.length ∧
      (∀ g ∈ gs1, g ∈ gs) ∧
      (∀ g ∈ gs1, isNot g = false) ∧
      (∃ i, (execute gs1 w0).getD i zero = neg T) := by
  obtain ⟨gs1, g, gs2, rfl, hgnot, h1not, h2not⟩ := split_one_not gs h1
  have hleg1 : ∀ x ∈ gs1, x.op ∈ ({GateOp.and, GateOp.or, GateOp.not} : Set GateOp) :=
    fun x hx => hleg x (by simp [hx])
  have hleg2 : ∀ x ∈ gs2, x.op ∈ ({GateOp.and, GateOp.or, GateOp.not} : Set GateOp) :=
    fun x hx => hleg x (by simp [hx])
  let w1 := execute gs1 w0
  have hgop : g.op = .not := by cases ho : g.op <;> simp [isNot, ho] at hgnot ⊢
  let h : Sig := (g.inputs.map (fun i => w1.getD i zero)).headD zero
  have hgv : gv w1 g = neg h := by simp [gv, hgop, h]
  have hw2 : execute (gs1 ++ g :: gs2) w0 = execute gs2 (w1 ++ [neg h]) := by
    rw [execute_append]
    change execute gs2 (w1 ++ [gv w1 g]) = _
    rw [hgv]
  have hout2 : (execute gs2 (w1 ++ [neg h])).getD outIdx zero = T := hw2 ▸ hout
  have h0w1 : ∀ r : Row, wiresLe ⟨0, by omega⟩ r w1 :=
    fun r => mono_exec gs1 w0 hleg1 h1not (h0r r)
  have hrw1 : ∀ r : Row, wiresLe r ⟨127, by omega⟩ w1 :=
    fun r => mono_exec gs1 w0 hleg1 h1not (hr1 r)
  have h_eq : h = neg T := by
    have h01_ne : bit ⟨0, by omega⟩ h ≠ bit ⟨127, by omega⟩ h := by
      intro heq
      have hle_all : wiresLe ⟨0, by omega⟩ ⟨127, by omega⟩ (w1 ++ [neg h]) :=
        wiresLe_append_not (h0w1 ⟨127, by omega⟩) (by rw [bit_neg, bit_neg, heq]; exact id)
      have hfinal := mono_exec gs2 (w1 ++ [neg h]) hleg2 h2not hle_all outIdx
      rw [hout2, hT0, hT1] at hfinal
      exact Bool.noConfusion (hfinal rfl)
    have hle_h : bit ⟨0, by omega⟩ h = true → bit ⟨127, by omega⟩ h = true := by
      cases hi : g.inputs with
      | nil => simp [h, hi, bit_zero]
      | cons idx _ =>
        simp only [h, hi, List.map_cons, List.headD_cons]
        exact h0w1 ⟨127, by omega⟩ idx
    have hh0 : bit ⟨0, by omega⟩ h = false := by
      cases hb : bit ⟨0, by omega⟩ h
      · rfl
      · exact False.elim (h01_ne (hb.trans (hle_h hb).symm))
    have hh1 : bit ⟨127, by omega⟩ h = true := by
      cases hb : bit ⟨127, by omega⟩ h
      · exact False.elim (h01_ne (hh0.trans hb.symm))
      · rfl
    apply bit_ext
    intro r
    rw [bit_neg]
    cases hbr : bit r h
    · have hle_r : wiresLe ⟨0, by omega⟩ r (w1 ++ [neg h]) :=
        wiresLe_append_not (h0w1 r) (by rw [bit_neg, bit_neg, hh0, hbr]; exact id)
      have hfin := mono_exec gs2 (w1 ++ [neg h]) hleg2 h2not hle_r outIdx
      rw [hout2, hT0] at hfin
      rw [hfin rfl]; rfl
    · have hle_r : wiresLe r ⟨127, by omega⟩ (w1 ++ [neg h]) :=
        wiresLe_append_not (hrw1 r) (by rw [bit_neg, bit_neg, hbr, hh1]; exact id)
      have hfin := mono_exec gs2 (w1 ++ [neg h]) hleg2 h2not hle_r outIdx
      rw [hout2, hT1] at hfin
      cases htr : bit r T
      · rfl
      · exact Bool.noConfusion (hfin htr)
  refine ⟨gs1, by simp, fun x hx => by simp [hx], h1not, ?_⟩
  cases hi : g.inputs with
  | nil =>
    have : h = zero := by simp [h, hi]
    rw [this] at h_eq
    have := congrArg (bit ⟨127, by omega⟩) h_eq
    rw [bit_zero, bit_neg, hT1] at this
    exact Bool.noConfusion this
  | cons idx _ =>
    refine ⟨idx, ?_⟩
    simpa [h, hi, w1] using h_eq
abbrev RE {α : Type} : RTree α := RTree.empty
abbrev RL {α : Type} := @RTree.leaf α
abbrev RN {α : Type} := @RTree.node α
abbrev BL {α : Type} := @BTree.leaf α
abbrev BN {α : Type} := @BTree.node α
abbrev LL {u R T E t k next xs} := @levelLeaf u R T E t k next xs
abbrev LN {u T k l r} := @levelNode u T k l r
abbrev K := levelOKP
def w0:=0xff00ff00ff00ff00ff00ff00ff00ff00
def w1:=0xf0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0
def w2:=0xffff0000ffff0000ffff0000ffff0000
def w3:=0xffffffff00000000ffffffff00000000
def w4:=0xffffffffffffffff0000000000000000
def w5:=0xcccccccccccccccccccccccccccccccc
def w6:=0xaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa
def w7:=0xc0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0
def w8:=0xffff000000000000ffff000000000000
def w9:=0xffffffff000000000000000000000000
def w10:=0xffaaffaaffaaffaaffaaffaaffaaffaa
def w11:=0xff000000ff000000ff000000ff000000
def w12:=0xffffaaaaffffaaaaffffaaaaffffaaaa
def w13:=0xcccccccccccccccc0000000000000000
def w14:=0xffff0000ffff00000000000000000000
def w15:=0xffffaaaa00000000ffffaaaa00000000
def w16:=0xfffffffffffffffff0f0f0f0f0f0f0f0
def w17:=0xff00ff00ff00ff000000000000000000
def w18:=0x88888888888888888888888888888888
def w19:=0xffaaffaa00000000ffaaffaa00000000
def w20:=0xa0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0
def w21:=0xffffaaaaffffaaaa0000000000000000
def w22:=0xfff0fff0fff0fff0fff0fff0fff0fff0
def w23:=0xfff00000fff00000fff00000fff00000
def w24:=0xffffffff00000000f0f0f0f000000000
def w25:=0xff00ff0000000000ff00ff0000000000
def w26:=0xffaaffaaffaaffaa0000000000000000
def w27:=0xffff0000ffff0000ffff000000000000
def w28:=0xffff0000ff000000ffff0000ff000000
def w29:=0xffc0c0c0ffc0c0c0ffc0c0c0ffc0c0c0
def w30:=0xfff0fff000000000fff0fff000000000
def w31:=0xffffffffffffffffff00ff00ff00ff00
def w32:=0xffffaaaaaaaaaaaaffffaaaaaaaaaaaa
def w33:=0xffffffffff00ff00ff00ff00ff00ff00
def w34:=0x80808080808080808080808080808080
def w35:=0xffffffffffffffffffff000000000000
def w36:=0xaa00aa00aa00aa00aa00aa00aa00aa00
def w37:=0xcc00cc00cc00cc00cc00cc00cc00cc00
def w38:=0xf000f000f000f000f000f000f000f000
def w39:=0xffff0000ffff0000f0f00000f0f00000
def w40:=0xffffffff00000000ff00ff0000000000
def w41:=0xffff0000000000000000000000000000
def w42:=0xffffffffffff0000ffffffffffff0000
def w43:=0xffff0000ffff0000ff000000ff000000
def w44:=0xffffff00ff00ff00ffffff00ff00ff00
def w45:=0xffffffffffffffffffffffff00000000
def w46:=0x2a2a2a2a2a2a2a2a2a2a2a2a2a2a2a2a
def w47:=0xffffffff00000000ffff000000000000
def w48:=0xfffffffff0f0f0f0fffffffff0f0f0f0
def w49:=0xffffc0c0c0c0c0c0ffffc0c0c0c0c0c0
def w50:=0xffffccccccccccccffff000000000000
def w51:=0xffffffffff000000ff000000ff000000
def w52:=0xffffffff80808080ffffffff80808080
def w53:=0xffffffffff00ff00ffffffffff00ff00
def w54:=0x4c4c4c4c4c4c4c4c4c4c4c4c4c4c4c4c
def w55:=0x70707070707070707070707070707070
def w56:=0xff00ff00ff00ff00ff00ff0000000000
def w57:=0xffffaaaa000000000000000000000000
def w58:=0xffffffffff000000fff0f0f0ff000000
def w59:=0xaaaaaaaa00000000aaaaaaaa
def w60:=0xffeaffeac0c0c0c0ffeaffeac0c0c0c0
def w61:=0xfff0f0f0fff0f0f0fff0f0f0fff0f0f0
def w62:=0xfff0fff0f0f0f0f0fff0fff0f0f0f0f0
def w63:=0xffffffaaffffffaaff00ff00ff00ff00
def w64:=0xeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaea
def w65:=0xff80ff80ff80ff80ff80ff80ff80ff80
def w66:=0xffc0ffc0c0c0c0c0ffc0ffc0c0c0c0c0
def w67:=0xffffaaaaffffaaaaaaaaaaaaaaaaaaaa
def w68:=0xffffeaeac0c0c0c0ffffeaeac0c0c0c0
def w69:=0xffffff00ffffff00ff00ff00ff00ff00
def w70:=0xffffff00ffffff00ffffff00ffffff00
def w71:=0xffffffaaff00ff00ffffaaaa00000000
def w72:=0xffffffaaff00ff00ffffffaaff00ff00
def w73:=0xffffffffff00ff000000000000000000
def w74:=0xffffffffffff00000000000000000000
def w75:=0xffffffffffffffffffff0000ffff0000
def w76:=0xe0e0e0e0e0e0e0e0e0e0e0e0e0e0e0e0
def w77:=0xff00ff00ff000000ff00ff00ff000000
def w78:=0xffaaffaa000000000000000000000000
def w79:=0xfff0fff0fff0fff00000000000000000
def w80:=0xffff0000f0f00000ffff0000f0f00000
def w81:=0xffffff00ff00ff00ff00ff00ff00ff00
def w82:=0xffffffaaff00ff00ff00ff00ff00ff00
def w83:=0xffffffffaaaaaaaaffffffffaaaaaaaa
def w84:=0xfffffffff0f0f0f00000000000000000
def w85:=0xcccccccc00000000cccccccc
def w86:=0xf0f0f0f000000000f0f0f0f0
def w87:=0xcccccccc88888888cccccccc88888888
def w88:=0xeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeee
def w89:=0xf0f0f0f0a0a0a0a0f0f0f0f0a0a0a0a0
def w90:=0xff00ff00ff00ff00ff000000ff000000
def w91:=0xffff0000ff000000ff000000ff000000
def w92:=0xffffaaaaffffaaaaffffaaaaaaaaaaaa
def w93:=0xfffff0f0f0f0f0f0f0f0f0f0f0f0f0f0
def w94:=0xffffff0000000000ffffff0000000000
def w95:=0xffffffaa00000000ff00ff0000000000
def w96:=0xffffffffffff0000ffff0000ffff0000
def w97:=0x44444444444444444444444444444444
def w98:=0xcccccccc00000000cccccccc00000000
def w99:=0xcccccccc44444444cccccccc44444444
def w100:=0xcccccccccccccccccc00cc00cc00cc00
def w101:=0xf0f0f0f000000000f0f0f0f000000000
def w102:=0xf0f0f0f050505050f0f0f0f050505050
def w103:=0xffaaffaaffaaffaaffaaffaa00000000
def w104:=0xffffaaaaaaaaaaaa0000000000000000
def w105:=0xffffaaaaffffaaaaffffaaaa00000000
def w106:=0xfffff0f0fffff0f0fffff0f0fffff0f0
def w107:=0xfffffafaf0f0f0f0f0f0f0f0f0f0f0f0
def w108:=0xffffff00ff00ff00ffff000000000000
def w109:=0xffffff00ffffff000000000000000000
def w110:=0x40404040404040404040404040404040
def w111:=0x50505050505050505050505050505050
def w112:=0x7f7f7f7f000000007f7f7f7f00000000
def w113:=0xaaaaaaaa00000000aaaaaaaa00000000
def w114:=0xc8c8c8c8c8c8c8c8c8c8c8c8c8c8c8c8
def w115:=0xccccccccc0c0c0c0ccccccccc0c0c0c0
def w116:=0xf0f0c0c0f0f0c0c0f0f0c0c0f0f0c0c0
def w117:=0xf8f8f8f8f8f8f8f8f8f8f8f8f8f8f8f8
def w118:=0xff00000000000000ff00000000000000
def w119:=0xff000000ff0000000000000000000000
def w120:=0xff00aa0000000000ff00aa0000000000
def w121:=0xff00aa00ff00aa000000000000000000
def w122:=0xff00ff00000000000000000000000000
def w123:=0xff00ff00ff000000ff000000ff000000
def w124:=0xffc0ffc0ffc0c0c0ffc0ffc0ffc0c0c0
def w125:=0xffccccccffccccccff000000ff000000
def w126:=0xffccffccccccccccff00ff0000000000
def w127:=0xffccffccff00ff00ffccffccff00ff00
def w128:=0xfff0000000000000fff0000000000000
def w129:=0xfff0fff0ff00ff00fff0fff0ff00ff00
def w130:=0xfff0fff0fff00000fff0fff0fff00000
def w131:=0xfffaaaaafffaaaaafffaaaaafffaaaaa
def w132:=0xfffafffafffafffaf0f0f0f0f0f0f0f0
def w133:=0xffff000000000000f0f0000000000000
def w134:=0xffff0000ff0000000000000000000000
def w135:=0xffffaaaa00000000f0f0a0a000000000
def w136:=0xffffaaaaffaaaaaaffffaaaaffaaaaaa
def w137:=0xffffaaaaffffaaaaf0f0a0a0f0f0a0a0
def w138:=0xffffaaaaffffaaaafafaaaaafafaaaaa
def w139:=0xffffaaaaffffaaaaff00aa00ff00aa00
def w140:=0xffffc0c0ffc0c0c0ffffc0c0ffc0c0c0
def w141:=0xfffff0f000000000fffff0f000000000
def w142:=0xfffff0f0fffff0f00000000000000000
def w143:=0xfffff0f0fffff0f0f0f0f0f0f0f0f0f0
def w144:=0xfffffafafffffafaf0f0f0f0f0f0f0f0
def w145:=0xffffff00ffff0000ffff0000ffff0000
def w146:=0xffffffaaffaaffaaff00ff00ff00ff00
def w147:=0xffffffaaffaaffaaffff000000000000
def w148:=0xffffffaaffff0000ffff0000ffff0000
def w149:=0xfffffff0ffff0000fff0fff000000000
def w150:=0xffffffffa0a0a0a0ffffffffa0a0a0a0
def w151:=0xffffffffc0c0c0c0ffffffffc0c0c0c0
def w152:=0xfffffffff0f0f0f0f0f0f0f0f0f0f0f0
def w153:=0xffffffffff000000ffffffff00000000
def w154:=0xfffffffffff00000fff00000fff00000
def w155:=0xffffffffffff0000f0f0f0f0f0f00000
def w156:=0xffffffffffff0000ffffffff00000000
def w157:=0xffffffffffffffffff00000000000000
def w158:=0xffffffffffffffffff000000ff000000
def w159:=0xffffffffffffffffff00ff0000000000
def w160:=0x888888880000000088888888
def w161:=0xa0a0a0a000000000a0a0a0a0
def w162:=0xc0c0c0c000000000c0c0c0c0
def w163:=0xeaeaeaea00000000eaeaeaea
def w164:=0xea00ea00ea00ea00ea00ea00ea00ea
def w165:=0xee00ee00ee00ee00ee00ee00ee00ee
def w166:=0xa0a0a0aaaaaaaaa0a0a0a0aaaaaaaaa
def w167:=0xaaa0aaa0aaa0aaa0aaa0aaa0aaa0aaa
def w168:=0xc0c0c0c4c4c4c4c0c0c0c0c4c4c4c4c
def w169:=0xc0c0c0c8c8c8c8c0c0c0c0c8c8c8c8c
def w170:=0xccc0ccc0ccc0ccc0ccc0ccc0ccc0ccc
def w171:=0xe0e0e0e0e0e0e0e0e0e0e0e0e0e0e0e
def w172:=0x22222222222222222222222222222222
def w173:=0x22222222aaaaaaaa22222222aaaaaaaa
def w174:=0x22aa22aa22aa22aa22aa22aa22aa22aa
def w175:=0x2aaa2aaa2aaa2aaa2aaa2aaa2aaa2aaa
def w176:=0x30303030707070703030303070707070
def w177:=0x30303030b0b0b0b030303030b0b0b0b0
def w178:=0x30f030f030f030f030f030f030f030f0
def w179:=0x3f003f003f003f003f003f003f003f00
def w180:=0x3f3f3f3f2a2a2a2a3f3f3f3f2a2a2a2a
def w181:=0x44cc44cc44cc44cc44cc44cc44cc44cc
def w182:=0x4ccc4ccc4ccc4ccc4ccc4ccc4ccc4ccc
def w183:=0x50f050f050f050f050f050f050f050f0
def w184:=0x55555555000000005555555500000000
def w185:=0x5f005f005f005f005f005f005f005f00
def w186:=0x6a6a6a6a6a6a6a6a6a6a6a6a6a6a6a6a
def w187:=0x70f070f070f070f070f070f070f070f0
def w188:=0x77007700770077007700770077007700
def w189:=0x7f007f007f007f007f007f007f007f00
def w190:=0x88008800880088008800880088008800
def w191:=0x88888888808080808888888880808080
def w192:=0x8c8c8c8c8c8c8c8c8c8c8c8c8c8c8c8c
def w193:=0xa000a000a000a000a000a000a000a000
def w194:=0xa8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8
def w195:=0xaaaa8888aaaa8888aaaa8888aaaa8888
def w196:=0xaaaaa0a0aaaaa0a0aaaaa0a0aaaaa0a0
def w197:=0xaaaaaaaaa0a0a0a0aaaaaaaaa0a0a0a0
def w198:=0xaaaaaaaaaaaa0000aaaaaaaaaaaa0000
def w199:=0xb0b0b0b0b0b0b0b0b0b0b0b0b0b0b0b0
def w200:=0xc000c000c000c000c000c000c000c000
def w201:=0xc0c0c0c040404040c0c0c0c040404040
def w202:=0xc0c0c0c080808080c0c0c0c080808080
def w203:=0xc0c0c0c0eaeaeaeac0c0c0c0eaeaeaea
def w204:=0xcccc8888cccc8888cccc8888cccc8888
def w205:=0xccccc0c0ccccc0c0ccccc0c0ccccc0c0
def w206:=0xcccccccccccc0000cccccccccccc0000
def w207:=0xeeeeeeeee0e0e0e0eeeeeeeee0e0e0e0
def w208:=0xf0f0a0a0f0f0a0a0f0f0a0a0f0f0a0a0
def w209:=0xfafafafafafafafafafafafafafafafa
def w210:=0xfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfc
def w211:=0xff00ff00ff000000ff00ff0000000000
def w212:=0xff00ff00ff00aa00ff00ff0000000000
def w213:=0xff00ff00ff00ff00ff00000000000000
def w214:=0xff00ff00ff00ff00ff00aa0000000000
def w215:=0xff55ff55ff00ff00ff55ff55ff00ff00
def w216:=0xff88ff88ff80ff80ff88ff88ff80ff80
def w217:=0xff88ff88ff88ff88ff88ff88ff88ff88
def w218:=0xffaaffaaf0a0f0a0ffaaffaaf0a0f0a0
def w219:=0xffaaffaaffaaffaaf0a0f0a0f0a0f0a0
def w220:=0xffc0c0c0ffc0c0c00000000000000000
def w221:=0xffc0ffc0c0c0c0c00000000000000000
def w222:=0xffeaeaeaffeaeaeaffeaeaeaffeaeaea
def w223:=0xffeaffeac0c0c0c00000000000000000
def w224:=0xffeaffeac0c0c0c0c0c0c0c0c0c0c0c0
def w225:=0xffeaffeaeaeaeaeaffeaffeaeaeaeaea
def w226:=0xffeeffeeccccccccffaaffaa00000000
def w227:=0xfff00000fff000000000000000000000
def w228:=0xfff0f0f0f0f0f0f0fff0f0f0f0f0f0f0
def w229:=0xfff0f0f0fff0f0f0f0f0f0f0f0f0f0f0
def w230:=0xfff0faf0f0f0f0f0fff0faf0f0f0f0f0
def w231:=0xfff0fff0000000000000000000000000
def w232:=0xfff0fff0f0f0f0f0f0f0f0f0f0f0f0f0
def w233:=0xfffafffaf0f0f0f0fffafffaf0f0f0f0
def w234:=0xffff000000000000ff00000000000000
def w235:=0xffff0000f0f000000000000000000000
def w236:=0xffff0000ffff0000ff00000000000000
def w237:=0xffffaaaa00000000aaaaaaaa00000000
def w238:=0xffffaaaa00000000ff00aa0000000000
def w239:=0xffffaaaaaaaaaaaaaaaaaaaaaaaaaaaa
def w240:=0xffffaaaaf0f0a0a00000000000000000
def w241:=0xffffaaaaf0f0a0a0ffffaaaaf0f0a0a0
def w242:=0xffffaaaafafaaaaaffffaaaafafaaaaa
def w243:=0xffffaaaaff00aa000000000000000000
def w244:=0xffffaaaaff00aa00ffffaaaaff00aa00
def w245:=0xffffaaaaffaaaaaa0000000000000000
def w246:=0xffffaaaaffffaaaaff00aa0000000000
def w247:=0xffffaaaaffffaaaaffaaaaaaffaaaaaa
def w248:=0xffffc0c0c0c0c0c00000000000000000
def w249:=0xffffc0c0c0c0c0c0c0c0c0c0c0c0c0c0
def w250:=0xffffc0c0c0c0c0c0f0f0c0c0c0c0c0c0
def w251:=0xffffccccffccccccffff0000ff000000
def w252:=0xffffccccffffccccffffccccffffcccc
def w253:=0xffffeaeac0c0c0c00000000000000000
def w254:=0xffffeaeac0c0c0c0c0c0c0c0c0c0c0c0
def w255:=0xffffeaeac0c0c0c0f0f0e0e0c0c0c0c0
def w256:=0xffffeaeaeaeaeaeaffffeaeaeaeaeaea
def w257:=0xffffeeeeccccccccffffaaaa00000000
def w258:=0xfffff0f0000000000000000000000000
def w259:=0xfffff0f0f0f0f0f0fffff0f0f0f0f0f0
def w260:=0xfffffafaf0f0f0f0fffffafaf0f0f0f0
def w261:=0xffffff00000000000000000000000000
def w262:=0xffffff0000000000ff00ff0000000000
def w263:=0xffffff00ff00ff000000000000000000
def w264:=0xffffff00ffff0000ff00ff0000000000
def w265:=0xffffff00ffffff00ffffff0000000000
def w266:=0xffffff00ffffff00ffffff00ff00ff00
def w267:=0xffffffaaff00ff000000000000000000
def w268:=0xffffffaaffff0000ffaaffaa00000000
def w269:=0xffffffaaffffaaaaff00ff0000000000
def w270:=0xffffffc0c0c0c0c0ffffffc0c0c0c0c0
def w271:=0xffffffff00000000ff00000000000000
def w272:=0xffffffff88888888ffffffff88888888
def w273:=0xffffffffe0e0e0e0ffffffffe0e0e0e0
def w274:=0xffffffffff00ff00ffff0000ff000000
def w275:=0xffffffffff00ff00ffffff00ff00ff00
def w276:=0xffffffffffff0000ff00ff00ff000000
def w277:=0xffffffffffffaaaaffffffff00000000
def w278:=0xffffffffffffffffffaaffaa00000000
def w279:=0xffffffffffffffffffff0000ff000000
def w280:=0xffffffffffffffffffffaaaa00000000
def s1_T : Nat := 0xe8e8e8e8e8e8e8e8e8e8e8e8e8e8e8e8
def s1_R : List Nat := [0,1,2]
def s1_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,1,5)]
theorem s1_B : baseOK s1_T s1_R s1_E = true := rfl
def s1_Z : List SliceD := []
theorem s1_Y : ∀ s ∈ s1_Z, SliceN true s1_R s1_T s := by
  intro s hs; cases hs
def s1_C : RTree (Nat × List (Nat × Nat × Nat)) := RE
def s1_t : Tabs := (0,6,s1_C.map (mkCut true s1_Z),(RN (RN (RN (RL (5,4)) (RL (6,2))) (RL (3,2))) (RN (RN (RL (6,4)) (RL (5,1))) (RL (3,1)))),RE)
theorem s1_W : TabsP true s1_R s1_T s1_t := ⟨cutsGoodT s1_Y (rfl),RTree.allB_ok (rfl),RTree.allB_ok (rfl)⟩
noncomputable def s1_D2 : BTree StP := BL []
theorem s1_I2 : LevelNT true s1_T 2 s1_D2 := levelEmpty
noncomputable def s1_G3x0:=[([w6,w5,w1],[1,3,2,4,5,6])]
noncomputable def s1_D3:=(BL s1_G3x0)
set_option maxHeartbeats 0 in theorem s1_C3x0 : K true s1_T s1_t 2 s1_D2 s1_G3x0 = true := rfl
theorem s1_I3 : LevelNT true s1_T 3 s1_D3 := (LL s1_B s1_W s1_I2 s1_C3x0)
theorem s1_L : LowN true s1_R s1_T 4 := lowSearchT s1_B s1_I3 63 (rfl)
def s2_T : Nat := 0xe880e880e880e880e880e880e880e880
def s2_R : List Nat := [0,1,2,3]
def s2_E : List (Nat × Nat × Nat) := [(0,6,7),(1,5,7),(2,3,7),(3,3,11)]
theorem s2_B : baseOK s2_T s2_R s2_E = true := rfl
def s2_Z : List SliceD := [(0xcccccccccccccccccccccccccccccccc,4,[0,2,3]),(0xaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa,4,[1,2,3]),(0xff00ff00ff00ff00ff00ff00ff00ff00,4,[0,1,2]),(0xf0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0,4,[0,1,3])]
theorem s2_Y : ∀ s ∈ s2_Z, SliceN true s2_R s2_T s := by
  unfold s2_Z
  simp only [List.forall_mem_cons]
  exact ⟨mkSlice (w:=2) s2_B s1_B s1_L rfl,mkSlice (w:=1) s2_B s1_B s1_L rfl,mkSlice (w:=8) s2_B s1_B s1_L rfl,mkSlice (w:=4) s2_B s1_B s1_L rfl,by simp⟩
def s2_C : RTree (Nat × List (Nat × Nat × Nat)) := (RN (RN (RL (2,[])) (RL (3,[]))) (RN (RL (0,[])) (RL (1,[]))))
def s2_t : Tabs := (4,12,s2_C.map (mkCut true s2_Z),(RN (RN (RN (RN (RL (13,12)) (RL (14,6))) (RL (7,5))) (RN (RN (RL (7,6)) (RL (13,5))) (RL (11,3)))) (RN (RN (RN (RL (14,12)) (RL (11,9))) (RL (7,3))) (RN (RN (RL (13,9)) (RL (14,10))) (RL (11,10))))),RE)
theorem s2_W : TabsP true s2_R s2_T s2_t := ⟨cutsGoodT s2_Y (rfl),RTree.allB_ok (rfl),RTree.allB_ok (rfl)⟩
noncomputable def s2_D2 : BTree StP := BL []
theorem s2_I2 : LevelNT true s2_T 2 s2_D2 := levelEmpty
noncomputable def s2_G3x0:=[([w182,w6,w1,w0],[1,2,4,6,5,3,8]),([w175,w5,w1,w0],[1,4,3,6,2,5,8]),([w18,w36,w37,w1],[1,2,4,3,6,12,14,13]),([w189,w6,w5,w1],[3,5,6,1,4,2,8]),([w187,w6,w5,w0],[8,4,6,1,3,5,2]),([w20,w36,w5,w38],[3,2,7,5,13,10,15]),([w18,w20,w7,w0],[1,2,9,7,14,11,16]),([w6,w7,w37,w38],[1,7,3,5,8,13,15])]
noncomputable def s2_D3:=(BL s2_G3x0)
set_option maxHeartbeats 0 in theorem s2_C3x0 : K true s2_T s2_t 2 s2_D2 s2_G3x0 = true := rfl
theorem s2_I3 : LevelNT true s2_T 3 s2_D3 := (LL s2_B s2_W s2_I2 s2_C3x0)
noncomputable def s2_G4x0:=[([w55,w6,w5,w1,w0],[7,1,8,11,10,2,4,9]),([w20,w36,w5,w1,w0],[2,3,12,5,8,10,9,13,16,15,0]),([w183,w6,w5,w1,w0],[10,8,3,5,7,9,2,6]),([w178,w6,w5,w1,w0],[8,10,3,5,7,11,1,4]),([w6,w7,w5,w38,w0],[1,3,4,7,6,10,15,14,13,0]),([w18,w20,w5,w1,w0],[9,1,12,8,11,7,2,14,16,15,0])]
noncomputable def s2_G4x1:=[([w34,w6,w5,w1,w0],[7,1,8,11,4,3,5,6,9,2,10,13,0]),([w54,w6,w5,w1,w0],[11,1,7,8,4,12,2,9]),([w46,w6,w5,w1,w0],[9,2,7,10,12,4,1,11])]
noncomputable def s2_G4x2:=[([w190,w6,w5,w1,w0],[4,1,3,6,5,2,8,10,7,12,15,0]),([w193,w6,w5,w1,w0],[2,3,8,5,6,1,4,11,10,9,7,14,0]),([w181,w6,w5,w1,w0],[4,1,6,3,11,9,2,12]),([w6,w200,w5,w1,w0],[1,4,3,6,5,10,8,2,12,9,16,0]),([w174,w6,w5,w1,w0],[12,2,5,6,9,11,1,4]),([w167,w6,w5,w1,w0],[2,12,5,6,9,7,3,10]),([w170,w6,w5,w1,w0],[1,4,3,6,11,7,5,8]),([w18,w6,w37,w1,w0],[4,2,11,5,12,6,1,14,13,16,0]),([w18,w36,w5,w1,w0],[4,6,1,9,3,2,14,16,13,0])]
noncomputable def s2_G4x3:=[([w20,w6,w5,w38,w0],[2,5,6,8,12,7,15,13,16,0]),([w188,w6,w5,w1,w0],[6,1,4,3,5,2,9,12]),([w185,w6,w5,w1,w0],[5,8,3,10,6,12,2,7]),([w179,w6,w5,w1,w0],[3,4,1,6,5,10,7,8])]
noncomputable def s2_G4x4:=[([w20,w6,w7,w5,w0],[7,4,8,11,12,10,9,15,14,16,0]),([w36,w6,w37,w5,w1],[6,9,5,11,3,4,12,13,14,16,0]),([w18,w6,w7,w1,w0],[9,7,2,4,10,1,14,16,15,0]),([w6,w37,w5,w38,w1],[1,8,7,5,11,6,13,14,15,0]),([w6,w7,w37,w1,w0],[1,5,4,3,8,10,11,13,14,15,0]),([w36,w6,w5,w38,w1],[2,10,7,3,9,6,13,16,15,0])]
noncomputable def s2_D4:=(BN (BL s2_G4x0) (BN (BN (BL s2_G4x1) (BN (BL s2_G4x2) (BL s2_G4x3))) (BL s2_G4x4)))
set_option maxHeartbeats 0 in theorem s2_C4x0 : K true s2_T s2_t 3 s2_D3 s2_G4x0 = true := rfl
set_option maxHeartbeats 0 in theorem s2_C4x1 : K true s2_T s2_t 3 s2_D3 s2_G4x1 = true := rfl
set_option maxHeartbeats 0 in theorem s2_C4x2 : K true s2_T s2_t 3 s2_D3 s2_G4x2 = true := rfl
set_option maxHeartbeats 0 in theorem s2_C4x3 : K true s2_T s2_t 3 s2_D3 s2_G4x3 = true := rfl
set_option maxHeartbeats 0 in theorem s2_C4x4 : K true s2_T s2_t 3 s2_D3 s2_G4x4 = true := rfl
theorem s2_I4 : LevelNT true s2_T 4 s2_D4 := (LN (LL s2_B s2_W s2_I3 s2_C4x0) (LN (LN (LL s2_B s2_W s2_I3 s2_C4x1) (LN (LL s2_B s2_W s2_I3 s2_C4x2) (LL s2_B s2_W s2_I3 s2_C4x3))) (LL s2_B s2_W s2_I3 s2_C4x4)))
noncomputable def s2_G5x0:=[([w6,w7,w5,w1,w0],[1,9,3,7,10,4,14,8,15,11,16,13,0]),([w18,w6,w5,w1,w0],[4,9,6,7,1,2,14,12,16,11,15,13,0]),([w6,w5,w38,w1,w0],[1,2,3,5,6,7,15,13,8,10,16,14,0]),([w36,w6,w5,w1,w0],[2,6,10,4,3,9,13,12,16,5,14,15,0]),([w20,w6,w5,w1,w0],[2,7,5,11,8,12,15,9,16,10,14,13,0]),([w6,w37,w5,w1,w0],[1,12,8,4,11,5,13,14,3,6,16,15,0])]
noncomputable def s2_D5:=(BL s2_G5x0)
set_option maxHeartbeats 0 in theorem s2_C5x0 : K true s2_T s2_t 4 s2_D4 s2_G5x0 = true := rfl
theorem s2_I5 : LevelNT true s2_T 5 s2_D5 := (LL s2_B s2_W s2_I4 s2_C5x0)
noncomputable def s2_G6x0:=[([w6,w5,w1,w0],[1,2,12,9,3,4,5,7,16,8,10,11,6,14,15,13,0])]
noncomputable def s2_D6:=(BL s2_G6x0)
set_option maxHeartbeats 0 in theorem s2_C6x0 : K true s2_T s2_t 5 s2_D5 s2_G6x0 = true := rfl
theorem s2_I6 : LevelNT true s2_T 6 s2_D6 := (LL s2_B s2_W s2_I5 s2_C6x0)
theorem s2_L : LowN true s2_R s2_T 7 := lowSearchT s2_B s2_I6 5 (rfl)
def s3_T : Nat := 0xe888e880e888e880e888e880e888e880
def s3_R : List Nat := [0,1,2,3,4]
def s3_E : List (Nat × Nat × Nat) := [(0,6,7),(1,5,7),(2,3,7),(3,3,11),(4,3,19)]
theorem s3_B : baseOK s3_T s3_R s3_E = true := rfl
def s3_Z : List SliceD := [(0xffff0000ffff0000ffff0000ffff,7,[0,1,2,3])]
theorem s3_Y : ∀ s ∈ s3_Z, SliceN true s3_R s3_T s := by
  unfold s3_Z
  simp only [List.forall_mem_cons]
  exact ⟨mkSlice (w:=0) s3_B s2_B s2_L rfl,by simp⟩
def s3_C : RTree (Nat × List (Nat × Nat × Nat)) := (RL (0,[]))
def s3_t : Tabs := (1,0,s3_C.map (mkCut true s3_Z),RE,RE)
theorem s3_W : TabsP true s3_R s3_T s3_t := ⟨cutsGoodT s3_Y (rfl),RTree.allB_ok (rfl),RTree.allB_ok (rfl)⟩
noncomputable def s3_D6 : BTree StP := BL []
theorem s3_I6 : LevelNT true s3_T 6 s3_D6 := levelEmpty
noncomputable def s3_G7x0:=[([w6,w5,w1,w0,w2],[1])]
noncomputable def s3_D7:=(BL s3_G7x0)
set_option maxHeartbeats 0 in theorem s3_C7x0 : K true s3_T s3_t 6 s3_D6 s3_G7x0 = true := rfl
theorem s3_I7 : LevelNT true s3_T 7 s3_D7 := (LL s3_B s3_W s3_I6 s3_C7x0)
theorem s3_L : LowN true s3_R s3_T 8 := lowSearchT s3_B s3_I7 48 (rfl)
def s4_T : Nat := 0xe8a8e8a8e8a8e8a8e8a8e8a8e8a8e8a8
def s4_R : List Nat := [0,1,2,3]
def s4_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,1,5),(3,6,14)]
theorem s4_B : baseOK s4_T s4_R s4_E = true := rfl
def s4_Z : List SliceD := [(0xff00ff00ff00ff00ff00ff00ff00ff00,4,[0,1,2])]
theorem s4_Y : ∀ s ∈ s4_Z, SliceN true s4_R s4_T s := by
  unfold s4_Z
  simp only [List.forall_mem_cons]
  exact ⟨mkSlice (w:=8) s4_B s1_B s1_L rfl,by simp⟩
def s4_C : RTree (Nat × List (Nat × Nat × Nat)) := (RL (0,[]))
def s4_t : Tabs := (1,0,s4_C.map (mkCut true s4_Z),RE,RE)
theorem s4_W : TabsP true s4_R s4_T s4_t := ⟨cutsGoodT s4_Y (rfl),RTree.allB_ok (rfl),RTree.allB_ok (rfl)⟩
noncomputable def s4_D3 : BTree StP := BL []
theorem s4_I3 : LevelNT true s4_T 3 s4_D3 := levelEmpty
noncomputable def s4_G4x0:=[([w6,w5,w1,w0],[1])]
noncomputable def s4_D4:=(BL s4_G4x0)
set_option maxHeartbeats 0 in theorem s4_C4x0 : K true s4_T s4_t 3 s4_D3 s4_G4x0 = true := rfl
theorem s4_I4 : LevelNT true s4_T 4 s4_D4 := (LL s4_B s4_W s4_I3 s4_C4x0)
theorem s4_L : LowN true s4_R s4_T 5 := lowSearchT s4_B s4_I4 5 (rfl)
def s5_T : Nat := 0xeee8eee8eee8eee8eee8eee8eee8eee8
def s5_R : List Nat := [0,1,2,3]
def s5_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,1,5),(3,1,9)]
theorem s5_B : baseOK s5_T s5_R s5_E = true := rfl
def s5_Z : List SliceD := [(0xf0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f,4,[0,1,3])]
theorem s5_Y : ∀ s ∈ s5_Z, SliceN true s5_R s5_T s := by
  unfold s5_Z
  simp only [List.forall_mem_cons]
  exact ⟨mkSlice (w:=0) s5_B s1_B s1_L rfl,by simp⟩
def s5_C : RTree (Nat × List (Nat × Nat × Nat)) := (RL (0,[]))
def s5_t : Tabs := (1,0,s5_C.map (mkCut true s5_Z),RE,RE)
theorem s5_W : TabsP true s5_R s5_T s5_t := ⟨cutsGoodT s5_Y (rfl),RTree.allB_ok (rfl),RTree.allB_ok (rfl)⟩
noncomputable def s5_D3 : BTree StP := BL []
theorem s5_I3 : LevelNT true s5_T 3 s5_D3 := levelEmpty
noncomputable def s5_G4x0:=[([w6,w5,w1,w0],[1])]
noncomputable def s5_D4:=(BL s5_G4x0)
set_option maxHeartbeats 0 in theorem s5_C4x0 : K true s5_T s5_t 3 s5_D3 s5_G4x0 = true := rfl
theorem s5_I4 : LevelNT true s5_T 4 s5_D4 := (LL s5_B s5_W s5_I3 s5_C4x0)
theorem s5_L : LowN true s5_R s5_T 5 := lowSearchT s5_B s5_I4 5 (rfl)
def s6_T : Nat := 0xeee8eae8eee8eae8eee8eae8eee8eae8
def s6_R : List Nat := [0,1,2,3,4]
def s6_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,1,5),(3,1,9),(4,10,26)]
theorem s6_B : baseOK s6_T s6_R s6_E = true := rfl
def s6_Z : List SliceD := [(0xf0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f,5,[0,1,3,4]),(0xff000000ff000000ff000000ff,4,[0,1,2]),(0xffff0000ffff0000ffff0000ffff0000,5,[0,1,2,3])]
theorem s6_Y : ∀ s ∈ s6_Z, SliceN true s6_R s6_T s := by
  unfold s6_Z
  simp only [List.forall_mem_cons]
  exact ⟨mkSlice (w:=0) s6_B s4_B s4_L rfl,mkSlice (w:=0) s6_B s1_B s1_L rfl,mkSlice (w:=16) s6_B s5_B s5_L rfl,by simp⟩
def s6_C : RTree (Nat × List (Nat × Nat × Nat)) := (RN (RN (RL (1,[])) (RL (0,[]))) (RL (2,[])))
def s6_t : Tabs := (3,20,s6_C.map (mkCut true s6_Z),(RN (RN (RN (RN (RN (RL (6,10)) (RL (19,18))) (RL (5,1))) (RN (RL (5,4)) (RL (6,12)))) (RN (RN (RN (RL (9,1)) (RL (3,0))) (RL (21,20))) (RN (RL (3,2)) (RL (26,18))))) (RN (RN (RN (RN (RL (6,4)) (RL (19,17))) (RL (9,10))) (RN (RL (3,1)) (RL (25,17)))) (RN (RN (RN (RL (6,2)) (RL (11,10))) (RL (22,20))) (RN (RL (21,17)) (RL (9,8)))))),RE)
theorem s6_W : TabsP true s6_R s6_T s6_t := ⟨cutsGoodT s6_Y (rfl),RTree.allB_ok (rfl),RTree.allB_ok (rfl)⟩
noncomputable def s6_D3 : BTree StP := BL []
theorem s6_I3 : LevelNT true s6_T 3 s6_D3 := levelEmpty
noncomputable def s6_G4x0:=[([w171,w6,w5,w0,w2],[7,6,3,11,12,14,21,1,20,13,22]),([w6,w5,w117,w0,w2],[5,2,4,3,8,11,12,14,10,16,13,1]),([w6,w5,w1,w217,w2],[5,2,4,3,8,11,12,14,10,16,13,1]),([w165,w6,w5,w1,w2],[7,6,9,4,17,18,8,21,5,2,1,10,22,23])]
noncomputable def s6_D4:=(BL s6_G4x0)
set_option maxHeartbeats 0 in theorem s6_C4x0 : K true s6_T s6_t 3 s6_D3 s6_G4x0 = true := rfl
theorem s6_I4 : LevelNT true s6_T 4 s6_D4 := (LL s6_B s6_W s6_I3 s6_C4x0)
noncomputable def s6_G5x0:=[([w18,w6,w5,w1,w0,w2],[9,3,2,5,4,11,12,8,14,7,6,21,10,16,13,1,22,23,0]),([w6,w5,w88,w1,w0,w2],[9,3,15,7,6,4,17,18,8,10,5,2,21,1,22,23,0]),([w172,w6,w5,w1,w0,w2],[9,3,15,4,2,7,17,12,8,5,6,19,1,21,22]),([w97,w6,w5,w1,w0,w2],[4,15,3,8,5,6,11,18,7,2,19,1,21,22])]
noncomputable def s6_D5:=(BL s6_G5x0)
set_option maxHeartbeats 0 in theorem s6_C5x0 : K true s6_T s6_t 4 s6_D4 s6_G5x0 = true := rfl
theorem s6_I5 : LevelNT true s6_T 5 s6_D5 := (LL s6_B s6_W s6_I4 s6_C5x0)
noncomputable def s6_G6x0:=[([w6,w5,w1,w0,w2],[21,23,5,3,15,2,7,22,6,9,4,1,0])]
noncomputable def s6_D6:=(BL s6_G6x0)
set_option maxHeartbeats 0 in theorem s6_C6x0 : K true s6_T s6_t 5 s6_D5 s6_G6x0 = true := rfl
theorem s6_I6 : LevelNT true s6_T 6 s6_D6 := (LL s6_B s6_W s6_I5 s6_C6x0)
theorem s6_L : LowN true s6_R s6_T 7 := lowSearchT s6_B s6_I6 48 (rfl)
def s7_T : Nat := 0xfeeafeeafeeafeeafeeafeeafeeafeea
def s7_R : List Nat := [0,1,2,3]
def s7_E : List (Nat × Nat × Nat) := [(0,0,1),(1,4,6),(2,2,6),(3,2,10)]
theorem s7_B : baseOK s7_T s7_R s7_E = true := rfl
def s7_Z : List SliceD := [(0x55555555555555555555555555555555,4,[1,2,3])]
theorem s7_Y : ∀ s ∈ s7_Z, SliceN true s7_R s7_T s := by
  unfold s7_Z
  simp only [List.forall_mem_cons]
  exact ⟨mkSlice (w:=0) s7_B s1_B s1_L rfl,by simp⟩
def s7_C : RTree (Nat × List (Nat × Nat × Nat)) := (RL (0,[]))
def s7_t : Tabs := (1,0,s7_C.map (mkCut true s7_Z),RE,RE)
theorem s7_W : TabsP true s7_R s7_T s7_t := ⟨cutsGoodT s7_Y (rfl),RTree.allB_ok (rfl),RTree.allB_ok (rfl)⟩
noncomputable def s7_D3 : BTree StP := BL []
theorem s7_I3 : LevelNT true s7_T 3 s7_D3 := levelEmpty
noncomputable def s7_G4x0:=[([w6,w5,w1,w0],[1])]
noncomputable def s7_D4:=(BL s7_G4x0)
set_option maxHeartbeats 0 in theorem s7_C4x0 : K true s7_T s7_t 3 s7_D3 s7_G4x0 = true := rfl
theorem s7_I4 : LevelNT true s7_T 4 s7_D4 := (LL s7_B s7_W s7_I3 s7_C4x0)
theorem s7_L : LowN true s7_R s7_T 5 := lowSearchT s7_B s7_I4 5 (rfl)
def s8_T : Nat := 0xfeeafcc0feeafcc0feeafcc0feeafcc0
def s8_R : List Nat := [0,1,2,3,4]
def s8_E : List (Nat × Nat × Nat) := [(0,16,17),(1,4,6),(2,2,6),(3,2,10),(4,1,17)]
theorem s8_B : baseOK s8_T s8_R s8_E = true := rfl
def s8_Z : List SliceD := [(0xaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa,5,[4,1,2,3])]
theorem s8_Y : ∀ s ∈ s8_Z, SliceN true s8_R s8_T s := by
  unfold s8_Z
  simp only [List.forall_mem_cons]
  exact ⟨mkSlice (w:=1) s8_B s7_B s7_L rfl,by simp⟩
def s8_C : RTree (Nat × List (Nat × Nat × Nat)) := (RL (0,[]))
def s8_t : Tabs := (1,0,s8_C.map (mkCut true s8_Z),RE,RE)
theorem s8_W : TabsP true s8_R s8_T s8_t := ⟨cutsGoodT s8_Y (rfl),RTree.allB_ok (rfl),RTree.allB_ok (rfl)⟩
noncomputable def s8_D4 : BTree StP := BL []
theorem s8_I4 : LevelNT true s8_T 4 s8_D4 := levelEmpty
noncomputable def s8_G5x0:=[([w6,w5,w1,w0,w2],[1])]
noncomputable def s8_D5:=(BL s8_G5x0)
set_option maxHeartbeats 0 in theorem s8_C5x0 : K true s8_T s8_t 4 s8_D4 s8_G5x0 = true := rfl
theorem s8_I5 : LevelNT true s8_T 5 s8_D5 := (LL s8_B s8_W s8_I4 s8_C5x0)
theorem s8_L : LowN true s8_R s8_T 6 := lowSearchT s8_B s8_I5 48 (rfl)
def s9_T : Nat := 0xeae8eae8eae8eae8eae8eae8eae8eae8
def s9_R : List Nat := [0,1,2,3]
def s9_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,1,5),(3,1,9)]
theorem s9_B : baseOK s9_T s9_R s9_E = true := rfl
def s9_Z : List SliceD := [(0xff00ff00ff00ff00ff00ff00ff00ff,4,[0,1,2])]
theorem s9_Y : ∀ s ∈ s9_Z, SliceN true s9_R s9_T s := by
  unfold s9_Z
  simp only [List.forall_mem_cons]
  exact ⟨mkSlice (w:=0) s9_B s1_B s1_L rfl,by simp⟩
def s9_C : RTree (Nat × List (Nat × Nat × Nat)) := (RL (0,[]))
def s9_t : Tabs := (1,0,s9_C.map (mkCut true s9_Z),RE,RE)
theorem s9_W : TabsP true s9_R s9_T s9_t := ⟨cutsGoodT s9_Y (rfl),RTree.allB_ok (rfl),RTree.allB_ok (rfl)⟩
noncomputable def s9_D3 : BTree StP := BL []
theorem s9_I3 : LevelNT true s9_T 3 s9_D3 := levelEmpty
noncomputable def s9_G4x0:=[([w6,w5,w1,w0],[1])]
noncomputable def s9_D4:=(BL s9_G4x0)
set_option maxHeartbeats 0 in theorem s9_C4x0 : K true s9_T s9_t 3 s9_D3 s9_G4x0 = true := rfl
theorem s9_I4 : LevelNT true s9_T 4 s9_D4 := (LL s9_B s9_W s9_I3 s9_C4x0)
theorem s9_L : LowN true s9_R s9_T 5 := lowSearchT s9_B s9_I4 5 (rfl)
def s10_T : Nat := 0xe888e000e888e000e888e000e888e000
def s10_R : List Nat := [0,1,2,3,4]
def s10_E : List (Nat × Nat × Nat) := [(0,12,13),(1,12,14),(2,9,13),(3,5,13),(4,3,19)]
theorem s10_B : baseOK s10_T s10_R s10_E = true := rfl
def s10_Z : List SliceD := [(0xf0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0,5,[3,0,1,4])]
theorem s10_Y : ∀ s ∈ s10_Z, SliceN true s10_R s10_T s := by
  unfold s10_Z
  simp only [List.forall_mem_cons]
  exact ⟨mkSlice (w:=4) s10_B s4_B s4_L rfl,by simp⟩
def s10_C : RTree (Nat × List (Nat × Nat × Nat)) := (RL (0,[]))
def s10_t : Tabs := (1,0,s10_C.map (mkCut true s10_Z),RE,RE)
theorem s10_W : TabsP true s10_R s10_T s10_t := ⟨cutsGoodT s10_Y (rfl),RTree.allB_ok (rfl),RTree.allB_ok (rfl)⟩
noncomputable def s10_D4 : BTree StP := BL []
theorem s10_I4 : LevelNT true s10_T 4 s10_D4 := levelEmpty
noncomputable def s10_G5x0:=[([w6,w5,w1,w0,w2],[1])]
noncomputable def s10_D5:=(BL s10_G5x0)
set_option maxHeartbeats 0 in theorem s10_C5x0 : K true s10_T s10_t 4 s10_D4 s10_G5x0 = true := rfl
theorem s10_I5 : LevelNT true s10_T 5 s10_D5 := (LL s10_B s10_W s10_I4 s10_C5x0)
theorem s10_L : LowN true s10_R s10_T 6 := lowSearchT s10_B s10_I5 48 (rfl)
def s11_T : Nat := 0xeae8e8e8ea80c080eae8e8e8ea80c080
def s11_R : List Nat := [0,1,2,3,4,5]
def s11_E : List (Nat × Nat × Nat) := [(0,6,7),(1,5,7),(2,3,7),(3,6,14),(4,9,25),(5,3,35)]
theorem s11_B : baseOK s11_T s11_R s11_E = true := rfl
def s11_Z : List SliceD := [(0xffff0000ffff0000ffff0000ffff,8,[1,2,0,5,3]),(0xff000000ff000000ff000000ff0000,7,[0,1,2,5]),(0xcccccccccccccccccccccccccccccccc,7,[2,0,5,3,4]),(0xf0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0,7,[1,0,5,3,4]),(0xaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa,6,[3,1,2,5,4]),(0xff00ff0000000000ff00ff0000000000,5,[0,1,2,4]),(0xffffffff00000000ffffffff,6,[0,3,1,2,4]),(0xaa00aa00aa00aa00aa00aa00aa00aa00,5,[4,1,2,5]),(0xcccccccc00000000cccccccc,5,[2,0,3,4]),(0xf0f0f0f000000000f0f0f0f0,5,[1,0,3,4])]
theorem s11_Y : ∀ s ∈ s11_Z, SliceN true s11_R s11_T s := by
  unfold s11_Z
  simp only [List.forall_mem_cons]
  exact ⟨mkSlice (w:=0) s11_B s3_B s3_L rfl,mkSlice (w:=16) s11_B s2_B s2_L rfl,mkSlice (w:=2) s11_B s6_B s6_L rfl,mkSlice (w:=4) s11_B s6_B s6_L rfl,mkSlice (w:=1) s11_B s8_B s8_L rfl,mkSlice (w:=40) s11_B s9_B s9_L rfl,mkSlice (w:=0) s11_B s10_B s10_L rfl,mkSlice (w:=9) s11_B s7_B s7_L rfl,mkSlice (w:=2) s11_B s4_B s4_L rfl,mkSlice (w:=4) s11_B s4_B s4_L rfl,by simp⟩
def s11_C : RTree (Nat × List (Nat × Nat × Nat)) := (RN (RN (RN (RN (RN (RN (RN (RL (5,[])) (RL (1,[(0,0,1),(2,2,4)]))) (RL (1,[(2,0,3),(2,1,4)]))) (RN (RN (RL (0,[(0,1,2),(3,5,0)])) (RL (1,[(0,0,3)]))) (RL (0,[(0,0,1)])))) (RN (RN (RN (RL (2,[])) (RL (2,[(0,0,1),(1,2,5)]))) (RL (0,[(0,0,1),(1,2,5)]))) (RN (RL (1,[(0,0,2)])) (RL (0,[(0,0,3)]))))) (RN (RN (RN (RN (RL (7,[])) (RL (1,[(0,0,1)]))) (RL (1,[(0,1,2),(1,0,4),(3,3,5)]))) (RN (RN (RL (1,[(0,1,2),(2,0,4)])) (RL (0,[(2,2,3)]))) (RL (1,[(0,2,3)])))) (RN (RN (RN (RL (2,[(0,0,1)])) (RL (0,[(0,1,2),(0,0,1)]))) (RL (1,[(2,0,3),(0,2,3)]))) (RN (RL (0,[(0,0,2),(0,1,5),(1,4,6)])) (RL (0,[(0,1,3)])))))) (RN (RN (RN (RN (RN (RL (9,[])) (RL (0,[(0,0,2),(0,1,2),(0,0,1)]))) (RL (0,[(0,0,2),(0,1,5),(1,3,6)]))) (RN (RN (RL (1,[(0,0,1),(0,1,2)])) (RL (0,[(2,2,3),(2,1,5)]))) (RL (0,[(0,0,1),(1,3,5)])))) (RN (RN (RN (RL (1,[(0,0,1),(0,2,4)])) (RL (0,[(0,1,2)]))) (RL (2,[(1,0,1),(3,2,5)]))) (RN (RL (0,[(2,1,3)])) (RL (0,[(0,1,3),(2,2,5)]))))) (RN (RN (RN (RN (RL (1,[])) (RL (0,[(0,0,2),(0,0,1)]))) (RL (0,[(0,0,1),(1,2,5),(3,4,6)]))) (RN (RN (RL (0,[(2,0,3)])) (RL (0,[(2,2,3),(0,0,3)]))) (RL (0,[(0,0,3),(2,2,5)])))) (RN (RN (RN (RL (2,[(2,0,1)])) (RL (0,[(2,1,2)]))) (RL (0,[(0,0,1),(3,2,5)]))) (RN (RL (1,[(0,0,1),(0,2,4),(1,3,5)])) (RL (1,[(0,0,1),(0,2,4),(2,3,5)]))))))) (RN (RN (RN (RN (RN (RN (RL (8,[])) (RL (0,[(0,0,2),(0,1,2)]))) (RL (1,[(0,1,2),(1,0,4)]))) (RN (RN (RL (3,[(2,0,1)])) (RL (0,[(1,2,3)]))) (RL (1,[(0,1,2),(1,3,4)])))) (RN (RN (RN (RL (6,[])) (RL (1,[(0,0,2),(2,1,4)]))) (RL (0,[(0,0,1),(1,2,5),(3,3,6)]))) (RN (RL (3,[(3,0,1)])) (RL (1,[(0,1,3)]))))) (RN (RN (RN (RN (RL (0,[])) (RL (1,[(0,0,1),(0,1,2),(1,0,5)]))) (RL (2,[(1,0,1),(3,3,5)]))) (RN (RN (RL (1,[(2,1,3)])) (RL (1,[(2,0,3)]))) (RL (0,[(0,0,1),(3,3,5)])))) (RN (RN (RN (RL (0,[(0,0,1),(3,5,2)])) (RL (1,[(0,0,2),(0,1,2)]))) (RL (1,[(0,1,2),(3,0,4)]))) (RN (RL (0,[(0,0,2),(0,1,5)])) (RL (1,[(0,0,2),(0,1,2),(1,0,5)])))))) (RN (RN (RN (RN (RN (RL (4,[])) (RL (0,[(0,0,2)]))) (RL (3,[(0,0,1),(1,2,5)]))) (RN (RN (RL (2,[(3,0,1)])) (RL (1,[(2,0,3),(2,2,4)]))) (RL (1,[(0,1,2),(3,3,4)])))) (RN (RN (RN (RL (3,[(0,0,1)])) (RL (0,[(2,2,3),(0,1,3)]))) (RL (2,[(0,0,1),(1,3,5)]))) (RN (RL (1,[(2,2,3)])) (RL (1,[(0,2,3),(2,0,4)]))))) (RN (RN (RN (RN (RL (3,[])) (RL (0,[(2,0,2)]))) (RL (2,[(1,0,1)]))) (RN (RN (RL (1,[(1,0,3)])) (RL (1,[(2,0,3),(0,1,3)]))) (RL (1,[(0,1,3),(2,0,4)])))) (RN (RN (RN (RL (0,[(0,0,2),(3,5,1)])) (RL (0,[(0,2,3)]))) (RL (1,[(0,1,2)]))) (RN (RL (0,[(2,2,3),(2,0,5)])) (RL (0,[(0,0,2),(0,1,5),(2,3,6)]))))))))
def s11_t : Tabs := (88,55,s11_C.map (mkCut true s11_Z),(RN (RN (RN (RN (RN (RN (RL (14,6)) (RL (57,41))) (RN (RL (25,13)) (RL (27,26)))) (RN (RN (RL (14,10)) (RL (7,19))) (RL (27,19)))) (RN (RN (RN (RL (35,34)) (RL (7,4))) (RN (RL (27,11)) (RL (43,41)))) (RN (RN (RL (35,19)) (RL (30,28))) (RL (7,2))))) (RN (RN (RN (RN (RL (37,33)) (RL (37,21))) (RN (RL (7,3)) (RL (23,22)))) (RN (RN (RL (35,11)) (RL (51,19))) (RL (38,34)))) (RN (RN (RN (RL (35,33)) (RL (25,21))) (RN (RL (29,28)) (RL (45,41)))) (RN (RN (RL (7,5)) (RL (7,22))) (RL (30,26)))))) (RN (RN (RN (RN (RN (RL (25,9)) (RL (14,13))) (RN (RL (7,6)) (RL (25,56)))) (RN (RN (RL (14,12)) (RL (7,21))) (RL (29,21)))) (RN (RN (RN (RL (35,3)) (RL (7,1))) (RN (RL (29,13)) (RL (51,50)))) (RN (RN (RL (37,5)) (RL (7,11))) (RL (14,11))))) (RN (RN (RN (RN (RL (25,24)) (RL (51,49))) (RN (RL (57,49)) (RL (35,2)))) (RN (RN (RL (38,6)) (RL (7,13))) (RL (38,36)))) (RN (RN (RN (RL (25,17)) (RL (14,28))) (RL (37,36))) (RN (RN (RL (25,11)) (RL (53,49))) (RL (53,52))))))),RE)
theorem s11_W : TabsP true s11_R s11_T s11_t := ⟨cutsGoodT s11_Y (rfl),RTree.allB_ok (rfl),RTree.allB_ok (rfl)⟩
noncomputable def s11_D4 : BTree StP := BL []
theorem s11_I4 : LevelNT true s11_T 4 s11_D4 := levelEmpty
noncomputable def s11_G5x0:=[([w5,w64,w1,w0,w2,w52],[4,34,2,30,5,7,8,18,1,16,9,17,3,13,60]),([w55,w6,w5,w0,w2,w52],[4,9,7,8,2,10,3,5,6,1,17,16,11,13]),([w46,w5,w1,w65,w2,w3],[10,4,9,18,5,3,2,7,6,8,16,17,11,13]),([w186,w5,w1,w0,w2,w3],[4,7,2,8,30,6,34,1,16,17,3,11,13,64,63,62,61,56]),([w112,w6,w5,w1,w65,w2],[4,10,9,5,3,2,7,6,1,13,16,17,8,56]),([w46,w5,w1,w0,w2,w52],[10,4,9,1,5,2,7,18,8,30,16,17,29,11,13]),([w54,w6,w1,w0,w2,w52],[4,10,2,7,9,1,5,3,15,16,8,17,11,13])]
noncomputable def s11_D5:=(BL s11_G5x0)
set_option maxHeartbeats 0 in theorem s11_C5x0 : K true s11_T s11_t 4 s11_D4 s11_G5x0 = true := rfl
theorem s11_I5 : LevelNT true s11_T 5 s11_D5 := (LL s11_B s11_W s11_I4 s11_C5x0)
noncomputable def s11_G6x0:=[([w6,w203,w5,w1,w0,w2,w3],[18,15,8,2,3,32,7,1,19,20,33,30,16,17,65,59]),([w55,w20,w6,w5,w0,w2,w3],[9,8,22,12,10,1,19,14,5,2,4,59,6,29,38,46,16,11,13]),([w176,w6,w5,w1,w0,w2,w3],[10,4,1,2,7,14,8,6,19,5,9,29,16,41,11,13,64,59,62,61]),([w6,w7,w5,w102,w0,w2,w3],[4,17,3,1,6,8,19,5,7,57,29,41,16,48,11,13,58,56]),([w59,w46,w5,w1,w0,w2,w3],[10,9,8,2,5,1,18,7,33,3,20,65,37,29,6,32,16,17]),([w20,w6,w5,w1,w0,w2,w52],[10,1,2,6,26,9,4,22,5,7,23,128,3,30,8,13,65,63,60,0]),([w177,w6,w5,w1,w0,w2,w3],[4,15,1,2,12,9,5,7,8,22,3,30,16,6,11,13,58,56,64,62]),([w86,w55,w6,w5,w0,w2,w3],[4,7,1,2,10,8,6,19,22,5,29,12,57,16,11,13,56,63])]
noncomputable def s11_G6x1:=[([w6,w7,w5,w1,w65,w2,w3],[4,8,2,6,1,12,5,3,14,99,23,10,17,11,13,60,66,84,0]),([w163,w6,w7,w5,w1,w0,w2],[18,12,1,2,8,32,3,98,58,11,13,5,15,92,57,97]),([w20,w6,w5,w102,w0,w2,w3],[10,1,2,31,6,15,19,4,8,5,58,17,16,7,9,11,13,56,59]),([w6,w201,w5,w1,w0,w2,w3],[4,1,2,6,8,15,3,5,7,29,10,9,16,17,19,11,13,65,59,62,61]),([w6,w7,w5,w1,w0,w2,w52],[4,8,2,6,1,5,3,7,14,91,9,16,11,13,56,86,90,65,0]),([w55,w34,w6,w5,w0,w2,w3],[8,2,6,4,9,7,10,1,19,3,5,17,29,38,46,41,16,11,13,61,0]),([w6,w7,w99,w1,w0,w2,w3],[4,1,20,16,7,12,15,3,5,37,57,23,42,36,17,35,63,56]),([w180,w6,w5,w1,w0,w2,w3],[18,10,9,8,2,7,3,32,1,6,16,17,11,13,62,61,65,56]),([w34,w5,w64,w1,w0,w2,w3],[2,6,8,4,34,30,5,18,7,1,15,19,47,16,9,17,3,11,13,60,0])]
noncomputable def s11_G6x2:=[([w85,w54,w6,w1,w0,w2,w3],[4,3,1,20,2,9,5,15,21,14,37,6,17,35,56,65]),([w164,w6,w7,w5,w1,w2,w3],[4,1,6,18,8,2,12,3,14,93,11,10,89,94]),([w169,w6,w5,w1,w0,w2,w3],[4,3,1,5,21,6,19,8,2,14,15,29,17,11,13,56,62]),([w46,w18,w7,w1,w0,w2,w3],[1,18,2,12,25,7,6,4,24,3,10,16,9,40,17,11,13,59]),([w46,w110,w5,w1,w0,w2,w3],[1,12,8,2,4,6,7,37,29,5,10,9,18,51,16,17,11,13,59,0])]
noncomputable def s11_G6x3:=[([w6,w7,w5,w89,w0,w2,w3],[4,8,3,2,6,1,9,5,7,58,31,16,39,17,11,13,59,57,56]),([w54,w18,w6,w1,w0,w2,w3],[10,8,21,6,9,1,15,3,24,2,14,4,5,38,44,17,11,13,64]),([w6,w202,w5,w1,w0,w2,w3],[4,1,2,6,10,9,8,5,3,18,15,19,7,16,17,11,13,62,65,56,61]),([w112,w34,w6,w5,w1,w0,w2],[1,2,4,10,7,9,5,3,6,118,11,18,15,19,8,56,119,0]),([w18,w6,w5,w1,w0,w2,w52],[9,1,2,14,25,10,4,21,24,3,5,7,91,34,8,13,65,64,60,0]),([w18,w6,w99,w1,w0,w2,w3],[9,2,1,10,12,20,15,3,4,24,57,38,16,40,17,35,56,59]),([w168,w6,w5,w1,w0,w2,w3],[4,9,5,3,2,1,6,8,14,10,15,42,17,11,13,62,61]),([w18,w20,w6,w7,w0,w2,w3],[25,2,12,10,7,1,3,6,4,5,16,23,59,39,17,40,11,13,57,122]),([w46,w5,w1,w0,w2,w3,w83],[1,2,7,10,9,3,8,6,5,32,4,16,17,11,13,18,51,12,58]),([w20,w7,w5,w64,w0,w2,w3],[1,2,12,7,18,30,5,4,3,8,14,117,23,39,15,9,11])]
noncomputable def s11_G6x4:=[([w46,w34,w5,w1,w0,w2,w3],[1,2,6,10,4,9,8,5,18,3,37,29,47,7,16,17,11,13,61,0]),([w54,w34,w6,w1,w0,w2,w3],[2,1,6,4,10,7,9,15,8,5,3,16,37,38,44,42,17,11,13,61,0]),([w34,w6,w5,w1,w0,w2,w52],[1,2,10,4,9,5,3,7,86,8,11,90,56,65,0]),([w55,w18,w6,w7,w0,w2,w3],[1,2,10,12,25,6,19,3,24,4,17,5,16,7,41,11,13,63]),([w54,w20,w6,w7,w0,w2,w3],[8,2,9,6,15,5,4,14,1,3,7,16,23,39,17,42,12,11,13,64]),([w46,w20,w7,w5,w0,w2,w3],[18,1,2,12,3,8,14,4,5,9,7,39,17,10,31,16,11,13,59]),([w34,w6,w5,w1,w65,w2,w3],[2,6,10,4,9,5,3,7,66,1,44,46,11,84,56,0]),([w18,w7,w64,w1,w0,w2,w3],[25,2,12,7,1,18,23,6,24,3,125,34,5,10,19,11,64]),([w6,w7,w87,w1,w0,w2,w3],[4,1,2,7,6,25,10,3,5,34,57,23,40,16,17,11,13,56,63])]
noncomputable def s11_D6:=(BN (BL s11_G6x0) (BN (BN (BL s11_G6x1) (BL s11_G6x2)) (BN (BL s11_G6x3) (BL s11_G6x4))))
set_option maxHeartbeats 0 in theorem s11_C6x0 : K true s11_T s11_t 5 s11_D5 s11_G6x0 = true := rfl
set_option maxHeartbeats 0 in theorem s11_C6x1 : K true s11_T s11_t 5 s11_D5 s11_G6x1 = true := rfl
set_option maxHeartbeats 0 in theorem s11_C6x2 : K true s11_T s11_t 5 s11_D5 s11_G6x2 = true := rfl
set_option maxHeartbeats 0 in theorem s11_C6x3 : K true s11_T s11_t 5 s11_D5 s11_G6x3 = true := rfl
set_option maxHeartbeats 0 in theorem s11_C6x4 : K true s11_T s11_t 5 s11_D5 s11_G6x4 = true := rfl
theorem s11_I6 : LevelNT true s11_T 6 s11_D6 := (LN (LL s11_B s11_W s11_I5 s11_C6x0) (LN (LN (LL s11_B s11_W s11_I5 s11_C6x1) (LL s11_B s11_W s11_I5 s11_C6x2)) (LN (LL s11_B s11_W s11_I5 s11_C6x3) (LL s11_B s11_W s11_I5 s11_C6x4))))
noncomputable def s11_G7x0:=[([w6,w199,w5,w1,w0,w2,w3],[60,7,6,2,27,4,15,14,5,1,22,26,31,68,23,33,20,43,36,66,72,65,56]),([w6,w5,w1,w129,w2,w3],[57,60,58,4,7,18,2,8,56,36,9,31,61,62]),([w85,w20,w6,w5,w1,w0,w2,w3],[8,2,4,27,1,14,7,49,9,21,22,58,26,5,56,57,6,3,20,35,0]),([w20,w6,w5,w1,w0,w2,w3,w150],[10,1,2,20,7,22,4,5,9,27,15,26,14,58,3,16,35,6,56]),([w59,w18,w6,w5,w1,w0,w2,w3],[9,1,33,10,25,21,19,12,57,24,3,28,60,32,17,56,0]),([w55,w6,w5,w1,w0,w2,w3],[120,7,6,5,23,10,8,12,1,19,2,70,22,20,67,9,65,56,71,0])]
noncomputable def s11_G7x1:=[([w34,w20,w6,w5,w1,w0,w2,w3],[1,2,6,7,26,14,22,4,9,5,15,23,68,3,30,10,8,11,13,80,81,60,72,58,0]),([w54,w20,w6,w5,w1,w0,w2,w3],[8,2,6,1,14,4,9,5,21,22,15,26,10,23,68,3,30,11,13,59,0]),([w18,w20,w6,w5,w1,w0,w2,w3],[1,2,12,9,10,25,6,21,22,14,4,60,64,5,23,8,13,66,63,121,0]),([w86,w18,w6,w5,w1,w0,w2,w3],[8,2,4,28,1,6,3,23,10,22,21,57,25,24,56,58,12,15,11,13,0]),([w86,w97,w6,w5,w1,w0,w2,w3],[8,2,1,6,3,4,7,15,23,22,57,27,24,56,12,10,11,13,58,83,82]),([w6,w5,w89,w1,w0,w2,w3],[58,60,7,2,5,6,8,4,15,22,9,1,36,21,56,26,31,64,62,61,0]),([w55,w18,w6,w5,w1,w0,w2,w3],[8,2,12,1,6,10,4,24,22,21,19,25,9,5,7,67,34,14,11,13,59,0]),([w6,w7,w5,w1,w0,w2,w3,w151],[4,8,2,18,1,7,3,58,5,20,57,105,106,6,56]),([w18,w6,w5,w1,w0,w2,w3,w272],[9,1,2,3,25,10,4,21,24,28,6,19,57,7,17,11,13,12,56]),([w59,w6,w7,w5,w1,w0,w2,w3],[1,33,8,7,3,5,58,2,32,20,57,56,6,59,88,87,0])]
noncomputable def s11_G7x2:=[([w161,w20,w6,w5,w1,w0,w2,w3],[10,1,2,26,12,15,22,9,4,5,7,58,14,3,16,8,6,11,13,56,0]),([w59,w6,w5,w101,w1,w0,w2],[100,10,58,56,5,15,12,19,2,32,8,1,57,14,9,28,7,59,131]),([w18,w6,w7,w1,w0,w2,w3],[74,12,6,10,53,3,1,24,20,67,2,57,28,59,126,25,4,0]),([w6,w87,w5,w1,w0,w2,w3],[57,60,3,2,8,6,4,1,19,21,31,5,10,25,56,22,23,45,63,62,61,0]),([w192,w6,w5,w1,w0,w2,w3],[60,12,3,2,28,4,19,43,5,1,21,25,45,67,14,20,33,48,66,71,65,56]),([w59,w20,w6,w5,w1,w0,w2,w3],[10,1,33,9,26,22,15,12,58,5,7,27,60,54,16,56,0]),([w20,w6,w7,w5,w0,w2,w3],[133,6,9,55,7,4,1,5,20,14,2,12,68,58,27,59,132,26,0]),([w6,w5,w102,w1,w0,w2,w3],[58,139,7,10,56,5,19,2,4,138,8,11,64,0]),([w34,w6,w7,w5,w1,w0,w2,w3],[1,2,6,8,4,12,7,3,5,67,18,9,16,14,11,13,73,74,70,69,57,66,85,0]),([w46,w6,w7,w5,w1,w0,w2,w3],[1,2,6,8,12,7,3,18,76,75,4,10,14,11,69,59,63,0]),([w6,w7,w5,w1,w0,w2,w3,w83],[8,2,1,6,5,7,3,32,57,58,59,11,13,12,79,137,56,69,74,0])]
noncomputable def s11_G7x3:=[([w34,w6,w5,w1,w0,w2,w3],[66,6,9,5,1,7,3,20,2,10,23,12,85,14,56,18,15,19,65,69,72,71,0]),([w54,w6,w5,w1,w0,w2,w3],[129,3,14,23,5,9,8,6,1,15,2,68,21,12,20,73,10,65,56,72,0]),([w46,w6,w5,w1,w0,w2,w3],[76,10,9,12,7,3,1,6,20,18,2,75,69,4,81,65,56,66,0]),([w173,w6,w5,w1,w0,w2,w3],[57,111,3,9,20,12,1,10,2,14,15,58,110]),([w34,w18,w6,w5,w1,w0,w2,w3],[1,2,6,3,25,12,10,21,4,24,66,19,5,7,34,9,14,11,75,60,71,57,67,0]),([w160,w18,w6,w5,w1,w0,w2,w3],[9,1,2,25,12,19,21,10,4,24,3,20,57,6,7,14,17,35,56,0]),([w6,w7,w5,w64,w1,w0,w2,w3],[8,2,6,1,18,7,3,12,89,95,4,15,14,11,69,63,59,96,57,0]),([w110,w6,w7,w5,w1,w0,w2,w3],[8,2,12,1,6,4,5,3,14,101,70,18,23,15,11,67,102,68,59,0]),([w59,w6,w98,w5,w1,w0,w2],[143,9,57,56,5,15,19,12,2,32,1,8,58,6,10,27,3,59,142]),([w6,w99,w5,w1,w0,w2,w3],[57,88,3,9,20,1,15,5,56,2,23,87,63,0])]
noncomputable def s11_G7x4:=[([w85,w111,w6,w5,w1,w0,w2,w3],[8,2,1,14,7,4,3,19,49,21,58,28,5,56,6,9,20,35,57,77,78]),([w162,w6,w7,w5,w1,w0,w2,w3],[4,8,2,18,1,7,3,58,5,57,107,12,109,11,56]),([w6,w5,w1,w215,w2,w3],[57,56,58,4,2,8,59,18,7,36,9,31,62,61]),([w6,w5,w1,w127,w2,w3],[57,60,3,4,58,18,15,56,2,45,31,62,61]),([w166,w6,w5,w1,w0,w2,w3],[57,115,9,10,19,6,1,8,7,12,2,58,114,11])]
noncomputable def s11_D7:=(BN (BN (BL s11_G7x0) (BL s11_G7x1)) (BN (BL s11_G7x2) (BN (BL s11_G7x3) (BL s11_G7x4))))
set_option maxHeartbeats 0 in theorem s11_C7x0 : K true s11_T s11_t 6 s11_D6 s11_G7x0 = true := rfl
set_option maxHeartbeats 0 in theorem s11_C7x1 : K true s11_T s11_t 6 s11_D6 s11_G7x1 = true := rfl
set_option maxHeartbeats 0 in theorem s11_C7x2 : K true s11_T s11_t 6 s11_D6 s11_G7x2 = true := rfl
set_option maxHeartbeats 0 in theorem s11_C7x3 : K true s11_T s11_t 6 s11_D6 s11_G7x3 = true := rfl
set_option maxHeartbeats 0 in theorem s11_C7x4 : K true s11_T s11_t 6 s11_D6 s11_G7x4 = true := rfl
theorem s11_I7 : LevelNT true s11_T 7 s11_D7 := (LN (LN (LL s11_B s11_W s11_I6 s11_C7x0) (LL s11_B s11_W s11_I6 s11_C7x1)) (LN (LL s11_B s11_W s11_I6 s11_C7x2) (LN (LL s11_B s11_W s11_I6 s11_C7x3) (LL s11_B s11_W s11_I6 s11_C7x4))))
noncomputable def s11_G8x0:=[([w20,w6,w5,w1,w0,w2,w3],[80,10,6,63,20,5,7,1,2,14,4,15,68,58,26,22,12,59,9,27,56,130,0]),([w113,w6,w5,w1,w0,w2,w3],[57,136,3,20,7,58,1,12,10,9,18,59,50,56,135]),([w59,w6,w5,w1,w0,w2,w3],[56,141,15,19,24,5,2,12,8,7,57,1,10,9,3,59,58,52,20,140,0]),([w86,w6,w5,w1,w0,w2,w3],[58,83,56,4,18,10,27,3,8,15,2,57,1,6,11,63,82,0])]
noncomputable def s11_G8x1:=[([w85,w6,w5,w1,w0,w2,w3],[57,77,3,4,20,2,56,18,28,7,9,58,1,14,64,78,0]),([w6,w7,w5,w1,w0,w2,w3],[103,4,12,18,64,6,8,63,1,7,3,104,57,5,20,14,59,56,58,0]),([w6,w98,w5,w1,w0,w2,w3],[58,113,5,9,10,20,64,3,1,14,15,27,112,59,56,0]),([w111,w6,w5,w1,w0,w2,w3],[60,12,10,134,8,63,1,7,2,4,3,19,5,21,14,33,9,58,20,70,62,56,0]),([w184,w6,w5,w1,w0,w2,w3],[57,60,27,28,58,18,4,36,6,31,1,8,43,62,12,52,61,56,0]),([w6,w5,w1,w0,w2,w3,w83],[56,79,10,9,60,24,7,2,57,3,8,14,6,1,5,50,58,12,61,0]),([w6,w5,w101,w1,w0,w2,w3],[57,108,24,10,9,63,1,8,6,28,19,7,116,11,59,56,0]),([w18,w6,w5,w1,w0,w2,w3],[124,9,12,64,6,20,19,2,1,24,4,3,67,57,25,21,10,28,59,56,123,0]),([w97,w6,w5,w1,w0,w2,w3],[60,12,9,127,36,8,64,1,4,15,2,6,24,22,3,33,10,57,20,73,62,56,0])]
noncomputable def s11_D8:=(BN (BL s11_G8x0) (BL s11_G8x1))
set_option maxHeartbeats 0 in theorem s11_C8x0 : K true s11_T s11_t 7 s11_D7 s11_G8x0 = true := rfl
set_option maxHeartbeats 0 in theorem s11_C8x1 : K true s11_T s11_t 7 s11_D7 s11_G8x1 = true := rfl
theorem s11_I8 : LevelNT true s11_T 8 s11_D8 := (LN (LL s11_B s11_W s11_I7 s11_C8x0) (LL s11_B s11_W s11_I7 s11_C8x1))
noncomputable def s11_G9x0:=[([w6,w5,w1,w0,w2,w3],[62,10,9,4,12,3,5,8,7,1,6,63,61,14,20,64,0])]
noncomputable def s11_D9:=(BL s11_G9x0)
set_option maxHeartbeats 0 in theorem s11_C9x0 : K true s11_T s11_t 8 s11_D8 s11_G9x0 = true := rfl
theorem s11_I9 : LevelNT true s11_T 9 s11_D9 := (LL s11_B s11_W s11_I8 s11_C9x0)
theorem s11_L : LowN true s11_R s11_T 10 := lowSearchT s11_B s11_I9 47 (rfl)
def stop_T : Nat := 0xffffffeaffc0c0c0fff0000000000000
def stop_R : List Nat := [0,1,2,3,4,5,6]
def stop_E : List (Nat × Nat × Nat) := [(0,96,97),(1,68,70),(2,48,52),(3,48,56),(4,36,52),(5,20,52),(6,6,70)]
theorem stop_B : baseOK stop_T stop_R stop_E = true := rfl
def stop_Z : List SliceD := [(0x55555555555555555555555555555555,10,[6,4,5,2,1,3])]
theorem stop_Y : ∀ s ∈ stop_Z, SliceN true stop_R stop_T s := by
  unfold stop_Z
  simp only [List.forall_mem_cons]
  exact ⟨mkSlice (w:=0) stop_B s11_B s11_L rfl,by simp⟩
def stop_C : RTree (Nat × List (Nat × Nat × Nat)) := (RL (0,[]))
def stop_t : Tabs := (1,0,stop_C.map (mkCut true stop_Z),RE,RE)
theorem stop_W : TabsP true stop_R stop_T stop_t := ⟨cutsGoodT stop_Y (rfl),RTree.allB_ok (rfl),RTree.allB_ok (rfl)⟩
noncomputable def stop_D9 : BTree StP := BL []
theorem stop_I9 : LevelNT true stop_T 9 stop_D9 := levelEmpty
noncomputable def stop_G10x0:=[([w6,w5,w1,w0,w2,w3,w4],[1])]
noncomputable def stop_D10:=(BL stop_G10x0)
set_option maxHeartbeats 0 in theorem stop_C10x0 : K true stop_T stop_t 9 stop_D9 stop_G10x0 = true := rfl
theorem stop_I10 : LevelNT true stop_T 10 stop_D10 := (LL stop_B stop_W stop_I9 stop_C10x0)
theorem stop_L : LowN true stop_R stop_T 11 := lowSearchT stop_B stop_I10 53 (rfl)
def m1_T : Nat := 0xe8e8e8e8e8e8e8e8e8e8e8e8e8e8e8e8
def m1_R : List Nat := [0,1,2]
def m1_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,1,5)]
theorem m1_B : baseOK m1_T m1_R m1_E = true := rfl
def m1_Z : List SliceD := []
theorem m1_Y : ∀ s ∈ m1_Z, SliceN false m1_R m1_T s := by
  intro s hs; cases hs
def m1_C : RTree (Nat × List (Nat × Nat × Nat)) := RE
def m1_t : Tabs := (0,6,m1_C.map (mkCut false m1_Z),(RN (RN (RN (RL (5,4)) (RL (6,2))) (RL (3,1))) (RN (RN (RL (6,4)) (RL (5,1))) (RL (3,2)))),RE)
theorem m1_W : TabsP false m1_R m1_T m1_t := ⟨cutsGoodT m1_Y (rfl),RTree.allB_ok (rfl),RTree.allB_ok (rfl)⟩
noncomputable def m1_D2 : BTree StP := BL []
theorem m1_I2 : LevelNT false m1_T 2 m1_D2 := levelEmpty
noncomputable def m1_G3x0:=[([w6,w5,w1],[1,3,5,2,4,6])]
noncomputable def m1_D3:=(BL m1_G3x0)
set_option maxHeartbeats 0 in theorem m1_C3x0 : K false m1_T m1_t 2 m1_D2 m1_G3x0 = true := rfl
theorem m1_I3 : LevelNT false m1_T 3 m1_D3 := (LL m1_B m1_W m1_I2 m1_C3x0)
theorem m1_L : LowN false m1_R m1_T 4 := lowSearchT m1_B m1_I3 63 (rfl)
def m2_T : Nat := 0xe880e880e880e880e880e880e880e880
def m2_R : List Nat := [0,1,2,3]
def m2_E : List (Nat × Nat × Nat) := [(0,6,7),(1,5,7),(2,3,7),(3,3,11)]
theorem m2_B : baseOK m2_T m2_R m2_E = true := rfl
def m2_Z : List SliceD := [(0xcccccccccccccccccccccccccccccccc,4,[0,2,3]),(0xaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa,4,[1,2,3]),(0xff00ff00ff00ff00ff00ff00ff00ff00,4,[0,1,2])]
theorem m2_Y : ∀ s ∈ m2_Z, SliceN false m2_R m2_T s := by
  unfold m2_Z
  simp only [List.forall_mem_cons]
  exact ⟨mkSlice (w:=2) m2_B m1_B m1_L rfl,mkSlice (w:=1) m2_B m1_B m1_L rfl,mkSlice (w:=8) m2_B m1_B m1_L rfl,by simp⟩
def m2_C : RTree (Nat × List (Nat × Nat × Nat)) := (RN (RN (RL (0,[])) (RL (2,[]))) (RL (1,[])))
def m2_t : Tabs := (3,12,m2_C.map (mkCut false m2_Z),(RN (RN (RN (RN (RL (11,3)) (RL (11,10))) (RL (13,9))) (RN (RN (RL (13,12)) (RL (11,9))) (RL (14,10)))) (RN (RN (RN (RL (7,3)) (RL (13,5))) (RL (14,6))) (RN (RN (RL (14,12)) (RL (7,6))) (RL (7,5))))),(RN (RN (RL (11,12,10,13,9,14)) (RL (7,9,5,11,3,13))) (RN (RL (7,12,6,13,5,14)) (RL (7,10,6,11,3,14)))))
theorem m2_W : TabsP false m2_R m2_T m2_t := ⟨cutsGoodT m2_Y (rfl),RTree.allB_ok (rfl),RTree.allB_ok (rfl)⟩
noncomputable def m2_D2 : BTree StP := BL []
theorem m2_I2 : LevelNT false m2_T 2 m2_D2 := levelEmpty
noncomputable def m2_G3x0:=[([w18,w36,w37,w1],[3,2,4,16,13]),([w20,w36,w5,w38],[2,4,1,8,14,16]),([w18,w20,w7,w0],[3,1,4,17,13]),([w6,w7,w37,w38],[3,2,1,9,13,16])]
noncomputable def m2_D3:=(BL m2_G3x0)
set_option maxHeartbeats 0 in theorem m2_C3x0 : K false m2_T m2_t 2 m2_D2 m2_G3x0 = true := rfl
theorem m2_I3 : LevelNT false m2_T 3 m2_D3 := (LL m2_B m2_W m2_I2 m2_C3x0)
noncomputable def m2_G4x0:=[([w20,w6,w7,w5,w0],[1,5,7,9,6,10,13,14,0]),([w36,w6,w37,w5,w1],[2,10,6,8,7,5,13,14,0]),([w20,w6,w5,w38,w0],[4,8,2,7,1,14,16,0]),([w18,w6,w7,w1,w0],[1,6,4,5,17,18,0]),([w6,w37,w5,w38,w1],[3,9,1,8,13,17,0]),([w6,w7,w37,w1,w0],[3,8,9,5,12,16,17,0]),([w18,w6,w37,w1,w0],[2,7,4,10,16,18,0]),([w36,w6,w5,w38,w1],[4,11,1,6,2,14,17,0]),([w20,w36,w5,w1,w0],[8,11,9,6,16,17,0]),([w18,w36,w5,w1,w0],[5,2,3,6,13,16,0]),([w6,w7,w5,w38,w0],[3,12,2,5,1,13,16,0]),([w18,w20,w5,w1,w0],[1,10,3,7,13,17,0])]
noncomputable def m2_D4:=(BL m2_G4x0)
set_option maxHeartbeats 0 in theorem m2_C4x0 : K false m2_T m2_t 3 m2_D3 m2_G4x0 = true := rfl
theorem m2_I4 : LevelNT false m2_T 4 m2_D4 := (LL m2_B m2_W m2_I3 m2_C4x0)
noncomputable def m2_G5x0:=[([w6,w7,w5,w1,w0],[3,6,12,10,9,5,1,13,16,18,0]),([w18,w6,w5,w1,w0],[5,1,2,10,7,3,6,13,16,17,0]),([w6,w5,w38,w1,w0],[3,8,4,9,2,12,1,11,15,19,18,0]),([w36,w6,w5,w1,w0],[4,5,11,2,14,8,6,7,17,19,0]),([w20,w6,w5,w1,w0],[4,10,8,1,9,6,11,7,14,16,19,0]),([w6,w37,w5,w1,w0],[3,7,9,5,12,10,2,13,17,18,0])]
noncomputable def m2_D5:=(BL m2_G5x0)
set_option maxHeartbeats 0 in theorem m2_C5x0 : K false m2_T m2_t 4 m2_D4 m2_G5x0 = true := rfl
theorem m2_I5 : LevelNT false m2_T 5 m2_D5 := (LL m2_B m2_W m2_I4 m2_C5x0)
noncomputable def m2_G6x0:=[([w6,w5,w1,w0],[3,8,6,7,5,1,4,9,13,12,11,10,2,14,15,0])]
noncomputable def m2_D6:=(BL m2_G6x0)
set_option maxHeartbeats 0 in theorem m2_C6x0 : K false m2_T m2_t 5 m2_D5 m2_G6x0 = true := rfl
theorem m2_I6 : LevelNT false m2_T 6 m2_D6 := (LL m2_B m2_W m2_I5 m2_C6x0)
theorem m2_L : LowN false m2_R m2_T 7 := lowSearchT m2_B m2_I6 5 (rfl)
def m3_T : Nat := 0xe888e880e888e880e888e880e888e880
def m3_R : List Nat := [0,1,2,3,4]
def m3_E : List (Nat × Nat × Nat) := [(0,6,7),(1,5,7),(2,3,7),(3,3,11),(4,3,19)]
theorem m3_B : baseOK m3_T m3_R m3_E = true := rfl
def m3_Z : List SliceD := [(0xffff0000ffff0000ffff0000ffff,7,[0,1,2,3])]
theorem m3_Y : ∀ s ∈ m3_Z, SliceN false m3_R m3_T s := by
  unfold m3_Z
  simp only [List.forall_mem_cons]
  exact ⟨mkSlice (w:=0) m3_B m2_B m2_L rfl,by simp⟩
def m3_C : RTree (Nat × List (Nat × Nat × Nat)) := (RL (0,[]))
def m3_t : Tabs := (1,0,m3_C.map (mkCut false m3_Z),RE,RE)
theorem m3_W : TabsP false m3_R m3_T m3_t := ⟨cutsGoodT m3_Y (rfl),RTree.allB_ok (rfl),RTree.allB_ok (rfl)⟩
noncomputable def m3_D6 : BTree StP := BL []
theorem m3_I6 : LevelNT false m3_T 6 m3_D6 := levelEmpty
noncomputable def m3_G7x0:=[([w6,w5,w1,w0,w2],[1])]
noncomputable def m3_D7:=(BL m3_G7x0)
set_option maxHeartbeats 0 in theorem m3_C7x0 : K false m3_T m3_t 6 m3_D6 m3_G7x0 = true := rfl
theorem m3_I7 : LevelNT false m3_T 7 m3_D7 := (LL m3_B m3_W m3_I6 m3_C7x0)
theorem m3_L : LowN false m3_R m3_T 8 := lowSearchT m3_B m3_I7 48 (rfl)
def m4_T : Nat := 0xeae8ea80eae8ea80eae8ea80eae8ea80
def m4_R : List Nat := [0,1,2,3,4]
def m4_E : List (Nat × Nat × Nat) := [(0,6,7),(1,5,7),(2,3,7),(3,1,9),(4,3,19)]
theorem m4_B : baseOK m4_T m4_R m4_E = true := rfl
def m4_Z : List SliceD := [(0xff00ff00ff00ff00ff00ff00ff00ff,7,[0,1,2,4])]
theorem m4_Y : ∀ s ∈ m4_Z, SliceN false m4_R m4_T s := by
  unfold m4_Z
  simp only [List.forall_mem_cons]
  exact ⟨mkSlice (w:=0) m4_B m2_B m2_L rfl,by simp⟩
def m4_C : RTree (Nat × List (Nat × Nat × Nat)) := (RL (0,[]))
def m4_t : Tabs := (1,0,m4_C.map (mkCut false m4_Z),RE,RE)
theorem m4_W : TabsP false m4_R m4_T m4_t := ⟨cutsGoodT m4_Y (rfl),RTree.allB_ok (rfl),RTree.allB_ok (rfl)⟩
noncomputable def m4_D6 : BTree StP := BL []
theorem m4_I6 : LevelNT false m4_T 6 m4_D6 := levelEmpty
noncomputable def m4_G7x0:=[([w6,w5,w1,w0,w2],[1])]
noncomputable def m4_D7:=(BL m4_G7x0)
set_option maxHeartbeats 0 in theorem m4_C7x0 : K false m4_T m4_t 6 m4_D6 m4_G7x0 = true := rfl
theorem m4_I7 : LevelNT false m4_T 7 m4_D7 := (LL m4_B m4_W m4_I6 m4_C7x0)
theorem m4_L : LowN false m4_R m4_T 8 := lowSearchT m4_B m4_I7 48 (rfl)
def m5_T : Nat := 0xeae8eac0eae8eac0eae8eac0eae8eac0
def m5_R : List Nat := [0,1,2,3,4]
def m5_E : List (Nat × Nat × Nat) := [(0,8,9),(1,4,6),(2,2,6),(3,1,9),(4,3,19)]
theorem m5_B : baseOK m5_T m5_R m5_E = true := rfl
def m5_Z : List SliceD := []
theorem m5_Y : ∀ s ∈ m5_Z, SliceN false m5_R m5_T s := by
  intro s hs; cases hs
def m5_C : RTree (Nat × List (Nat × Nat × Nat)) := RE
def m5_t : Tabs := (0,13,m5_C.map (mkCut false m5_Z),(RN (RN (RN (RN (RL (6,5)) (RL (21,5))) (RN (RL (19,18)) (RL (9,17)))) (RN (RN (RL (6,3)) (RL (6,10))) (RL (21,17)))) (RN (RN (RN (RL (9,10)) (RL (19,3))) (RL (19,17))) (RN (RN (RL (9,12)) (RL (9,5))) (RL (9,3))))),(RL (6,17,4,19,2,21)))
theorem m5_W : TabsP false m5_R m5_T m5_t := ⟨cutsGoodT m5_Y (rfl),RTree.allB_ok (rfl),RTree.allB_ok (rfl)⟩
noncomputable def m5_D4 : BTree StP := BL []
theorem m5_I4 : LevelNT false m5_T 4 m5_D4 := levelEmpty
noncomputable def m5_G5x0:=[([w6,w5,w1,w0,w2],[1,3,8,2,9,6,5,7,10,11,13,4,14,12])]
noncomputable def m5_D5:=(BL m5_G5x0)
set_option maxHeartbeats 0 in theorem m5_C5x0 : K false m5_T m5_t 4 m5_D4 m5_G5x0 = true := rfl
theorem m5_I5 : LevelNT false m5_T 5 m5_D5 := (LL m5_B m5_W m5_I4 m5_C5x0)
theorem m5_L : LowN false m5_R m5_T 6 := lowSearchT m5_B m5_I5 48 (rfl)
def m6_T : Nat := 0xeae8eae8eae8eae8eae8eae8eae8eae8
def m6_R : List Nat := [0,1,2,3]
def m6_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,1,5),(3,1,9)]
theorem m6_B : baseOK m6_T m6_R m6_E = true := rfl
def m6_Z : List SliceD := []
theorem m6_Y : ∀ s ∈ m6_Z, SliceN false m6_R m6_T s := by
  intro s hs; cases hs
def m6_C : RTree (Nat × List (Nat × Nat × Nat)) := RE
def m6_t : Tabs := (0,7,m6_C.map (mkCut false m6_Z),(RN (RN (RN (RL (5,4)) (RL (9,1))) (RN (RL (5,1)) (RL (6,10)))) (RN (RN (RL (3,1)) (RL (6,12))) (RL (3,10)))),(RN (RL (3,4,2,5,1,6)) (RL (5,2,4,3,1,6))))
theorem m6_W : TabsP false m6_R m6_T m6_t := ⟨cutsGoodT m6_Y (rfl),RTree.allB_ok (rfl),RTree.allB_ok (rfl)⟩
noncomputable def m6_D3 : BTree StP := BL []
theorem m6_I3 : LevelNT false m6_T 3 m6_D3 := levelEmpty
noncomputable def m6_G4x0:=[([w6,w5,w1,w0],[4,6,3,7,5,1,2,8,9])]
noncomputable def m6_D4:=(BL m6_G4x0)
set_option maxHeartbeats 0 in theorem m6_C4x0 : K false m6_T m6_t 3 m6_D3 m6_G4x0 = true := rfl
theorem m6_I4 : LevelNT false m6_T 4 m6_D4 := (LL m6_B m6_W m6_I3 m6_C4x0)
theorem m6_L : LowN false m6_R m6_T 5 := lowSearchT m6_B m6_I4 5 (rfl)
def m7_T : Nat := 0xeae8e8e8eae8e8e8eae8e8e8eae8e8e8
def m7_R : List Nat := [0,1,2,3,4]
def m7_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,1,5),(3,17,25),(4,9,25)]
theorem m7_B : baseOK m7_T m7_R m7_E = true := rfl
def m7_Z : List SliceD := [(0xffff0000ffff0000ffff0000ffff0000,5,[0,1,2,3])]
theorem m7_Y : ∀ s ∈ m7_Z, SliceN false m7_R m7_T s := by
  unfold m7_Z
  simp only [List.forall_mem_cons]
  exact ⟨mkSlice (w:=16) m7_B m6_B m6_L rfl,by simp⟩
def m7_C : RTree (Nat × List (Nat × Nat × Nat)) := (RL (0,[]))
def m7_t : Tabs := (1,0,m7_C.map (mkCut false m7_Z),RE,RE)
theorem m7_W : TabsP false m7_R m7_T m7_t := ⟨cutsGoodT m7_Y (rfl),RTree.allB_ok (rfl),RTree.allB_ok (rfl)⟩
noncomputable def m7_D4 : BTree StP := BL []
theorem m7_I4 : LevelNT false m7_T 4 m7_D4 := levelEmpty
noncomputable def m7_G5x0:=[([w6,w5,w1,w0,w2],[1])]
noncomputable def m7_D5:=(BL m7_G5x0)
set_option maxHeartbeats 0 in theorem m7_C5x0 : K false m7_T m7_t 4 m7_D4 m7_G5x0 = true := rfl
theorem m7_I5 : LevelNT false m7_T 5 m7_D5 := (LL m7_B m7_W m7_I4 m7_C5x0)
theorem m7_L : LowN false m7_R m7_T 6 := lowSearchT m7_B m7_I5 48 (rfl)
def m8_T : Nat := 0xeee8eee8eee8eee8eee8eee8eee8eee8
def m8_R : List Nat := [0,1,2,3]
def m8_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,1,5),(3,1,9)]
theorem m8_B : baseOK m8_T m8_R m8_E = true := rfl
def m8_Z : List SliceD := [(0xf0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f,4,[0,1,3])]
theorem m8_Y : ∀ s ∈ m8_Z, SliceN false m8_R m8_T s := by
  unfold m8_Z
  simp only [List.forall_mem_cons]
  exact ⟨mkSlice (w:=0) m8_B m1_B m1_L rfl,by simp⟩
def m8_C : RTree (Nat × List (Nat × Nat × Nat)) := (RL (0,[]))
def m8_t : Tabs := (1,0,m8_C.map (mkCut false m8_Z),RE,RE)
theorem m8_W : TabsP false m8_R m8_T m8_t := ⟨cutsGoodT m8_Y (rfl),RTree.allB_ok (rfl),RTree.allB_ok (rfl)⟩
noncomputable def m8_D3 : BTree StP := BL []
theorem m8_I3 : LevelNT false m8_T 3 m8_D3 := levelEmpty
noncomputable def m8_G4x0:=[([w6,w5,w1,w0],[1])]
noncomputable def m8_D4:=(BL m8_G4x0)
set_option maxHeartbeats 0 in theorem m8_C4x0 : K false m8_T m8_t 3 m8_D3 m8_G4x0 = true := rfl
theorem m8_I4 : LevelNT false m8_T 4 m8_D4 := (LL m8_B m8_W m8_I3 m8_C4x0)
theorem m8_L : LowN false m8_R m8_T 5 := lowSearchT m8_B m8_I4 5 (rfl)
def m9_T : Nat := 0xe8a8e8a8e8a8e8a8e8a8e8a8e8a8e8a8
def m9_R : List Nat := [0,1,2,3]
def m9_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,1,5),(3,6,14)]
theorem m9_B : baseOK m9_T m9_R m9_E = true := rfl
def m9_Z : List SliceD := []
theorem m9_Y : ∀ s ∈ m9_Z, SliceN false m9_R m9_T s := by
  intro s hs; cases hs
def m9_C : RTree (Nat × List (Nat × Nat × Nat)) := RE
def m9_t : Tabs := (0,7,m9_C.map (mkCut false m9_Z),(RN (RN (RN (RL (5,4)) (RL (5,1))) (RN (RL (3,1)) (RL (3,10)))) (RN (RN (RL (14,12)) (RL (14,6))) (RL (14,10)))),(RN (RL (3,12,10,5,1,14)) (RL (5,10,4,3,1,14))))
theorem m9_W : TabsP false m9_R m9_T m9_t := ⟨cutsGoodT m9_Y (rfl),RTree.allB_ok (rfl),RTree.allB_ok (rfl)⟩
noncomputable def m9_D3 : BTree StP := BL []
theorem m9_I3 : LevelNT false m9_T 3 m9_D3 := levelEmpty
noncomputable def m9_G4x0:=[([w6,w5,w1,w0],[7,2,5,3,4,6,1,8,9])]
noncomputable def m9_D4:=(BL m9_G4x0)
set_option maxHeartbeats 0 in theorem m9_C4x0 : K false m9_T m9_t 3 m9_D3 m9_G4x0 = true := rfl
theorem m9_I4 : LevelNT false m9_T 4 m9_D4 := (LL m9_B m9_W m9_I3 m9_C4x0)
theorem m9_L : LowN false m9_R m9_T 5 := lowSearchT m9_B m9_I4 5 (rfl)
def m10_T : Nat := 0xeee8eae8eee8eae8eee8eae8eee8eae8
def m10_R : List Nat := [0,1,2,3,4]
def m10_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,1,5),(3,1,9),(4,10,26)]
theorem m10_B : baseOK m10_T m10_R m10_E = true := rfl
def m10_Z : List SliceD := [(0xffff0000ffff0000ffff0000ffff0000,5,[0,1,2,3]),(0xffff0000ffff0000ffff0000ffff,5,[0,1,2,3]),(0xf0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f,5,[0,1,3,4])]
theorem m10_Y : ∀ s ∈ m10_Z, SliceN false m10_R m10_T s := by
  unfold m10_Z
  simp only [List.forall_mem_cons]
  exact ⟨mkSlice (w:=16) m10_B m8_B m8_L rfl,mkSlice (w:=0) m10_B m6_B m6_L rfl,mkSlice (w:=0) m10_B m9_B m9_L rfl,by simp⟩
def m10_C : RTree (Nat × List (Nat × Nat × Nat)) := (RN (RN (RL (0,[])) (RL (2,[]))) (RL (1,[])))
def m10_t : Tabs := (3,9,m10_C.map (mkCut false m10_Z),(RN (RN (RN (RN (RL (5,4)) (RL (6,10))) (RL (3,10))) (RN (RL (5,1)) (RL (26,10)))) (RN (RN (RL (3,1)) (RL (9,1))) (RN (RL (26,18)) (RL (6,12))))),(RN (RN (RL (5,10,4,9,1,6)) (RL (3,12,10,5,1,6))) (RL (9,18,10,3,1,26))))
theorem m10_W : TabsP false m10_R m10_T m10_t := ⟨cutsGoodT m10_Y (rfl),RTree.allB_ok (rfl),RTree.allB_ok (rfl)⟩
noncomputable def m10_D5 : BTree StP := BL []
theorem m10_I5 : LevelNT false m10_T 5 m10_D5 := levelEmpty
noncomputable def m10_G6x0:=[([w6,w5,w1,w0,w2],[5,8,3,10,6,9,12,4,1,2,7,13,11,15,14])]
noncomputable def m10_D6:=(BL m10_G6x0)
set_option maxHeartbeats 0 in theorem m10_C6x0 : K false m10_T m10_t 5 m10_D5 m10_G6x0 = true := rfl
theorem m10_I6 : LevelNT false m10_T 6 m10_D6 := (LL m10_B m10_W m10_I5 m10_C6x0)
theorem m10_L : LowN false m10_R m10_T 7 := lowSearchT m10_B m10_I6 48 (rfl)
def m11_T : Nat := 0xe888e000e888e000e888e000e888e000
def m11_R : List Nat := [0,1,2,3,4]
def m11_E : List (Nat × Nat × Nat) := [(0,12,13),(1,12,14),(2,9,13),(3,5,13),(4,3,19)]
theorem m11_B : baseOK m11_T m11_R m11_E = true := rfl
def m11_Z : List SliceD := [(0xf0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0,5,[3,0,1,4])]
theorem m11_Y : ∀ s ∈ m11_Z, SliceN false m11_R m11_T s := by
  unfold m11_Z
  simp only [List.forall_mem_cons]
  exact ⟨mkSlice (w:=4) m11_B m9_B m9_L rfl,by simp⟩
def m11_C : RTree (Nat × List (Nat × Nat × Nat)) := (RL (0,[]))
def m11_t : Tabs := (1,0,m11_C.map (mkCut false m11_Z),RE,RE)
theorem m11_W : TabsP false m11_R m11_T m11_t := ⟨cutsGoodT m11_Y (rfl),RTree.allB_ok (rfl),RTree.allB_ok (rfl)⟩
noncomputable def m11_D4 : BTree StP := BL []
theorem m11_I4 : LevelNT false m11_T 4 m11_D4 := levelEmpty
noncomputable def m11_G5x0:=[([w6,w5,w1,w0,w2],[1])]
noncomputable def m11_D5:=(BL m11_G5x0)
set_option maxHeartbeats 0 in theorem m11_C5x0 : K false m11_T m11_t 4 m11_D4 m11_G5x0 = true := rfl
theorem m11_I5 : LevelNT false m11_T 5 m11_D5 := (LL m11_B m11_W m11_I4 m11_C5x0)
theorem m11_L : LowN false m11_R m11_T 6 := lowSearchT m11_B m11_I5 48 (rfl)
def m12_T : Nat := 0xfeeafeeafeeafeeafeeafeeafeeafeea
def m12_R : List Nat := [0,1,2,3]
def m12_E : List (Nat × Nat × Nat) := [(0,0,1),(1,4,6),(2,2,6),(3,2,10)]
theorem m12_B : baseOK m12_T m12_R m12_E = true := rfl
def m12_Z : List SliceD := []
theorem m12_Y : ∀ s ∈ m12_Z, SliceN false m12_R m12_T s := by
  intro s hs; cases hs
def m12_C : RTree (Nat × List (Nat × Nat × Nat)) := RE
def m12_t : Tabs := (0,9,m12_C.map (mkCut false m12_Z),(RN (RN (RN (RN (RL (6,4)) (RL (10,2))) (RL (10,8))) (RN (RL (1,4)) (RL (6,2)))) (RN (RN (RL (1,2)) (RL (12,8))) (RN (RL (1,8)) (RL (12,4))))),(RL (6,8,4,10,2,12)))
theorem m12_W : TabsP false m12_R m12_T m12_t := ⟨cutsGoodT m12_Y (rfl),RTree.allB_ok (rfl),RTree.allB_ok (rfl)⟩
noncomputable def m12_D3 : BTree StP := BL []
theorem m12_I3 : LevelNT false m12_T 3 m12_D3 := levelEmpty
noncomputable def m12_G4x0:=[([w6,w5,w1,w0],[2,1,6,9,3,4,5,7,8,10])]
noncomputable def m12_D4:=(BL m12_G4x0)
set_option maxHeartbeats 0 in theorem m12_C4x0 : K false m12_T m12_t 3 m12_D3 m12_G4x0 = true := rfl
theorem m12_I4 : LevelNT false m12_T 4 m12_D4 := (LL m12_B m12_W m12_I3 m12_C4x0)
theorem m12_L : LowN false m12_R m12_T 5 := lowSearchT m12_B m12_I4 5 (rfl)
def m13_T : Nat := 0xfeeafcc0feeafcc0feeafcc0feeafcc0
def m13_R : List Nat := [0,1,2,3,4]
def m13_E : List (Nat × Nat × Nat) := [(0,16,17),(1,4,6),(2,2,6),(3,2,10),(4,1,17)]
theorem m13_B : baseOK m13_T m13_R m13_E = true := rfl
def m13_Z : List SliceD := [(0xaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa,5,[4,1,2,3])]
theorem m13_Y : ∀ s ∈ m13_Z, SliceN false m13_R m13_T s := by
  unfold m13_Z
  simp only [List.forall_mem_cons]
  exact ⟨mkSlice (w:=1) m13_B m12_B m12_L rfl,by simp⟩
def m13_C : RTree (Nat × List (Nat × Nat × Nat)) := (RL (0,[]))
def m13_t : Tabs := (1,0,m13_C.map (mkCut false m13_Z),RE,RE)
theorem m13_W : TabsP false m13_R m13_T m13_t := ⟨cutsGoodT m13_Y (rfl),RTree.allB_ok (rfl),RTree.allB_ok (rfl)⟩
noncomputable def m13_D4 : BTree StP := BL []
theorem m13_I4 : LevelNT false m13_T 4 m13_D4 := levelEmpty
noncomputable def m13_G5x0:=[([w6,w5,w1,w0,w2],[1])]
noncomputable def m13_D5:=(BL m13_G5x0)
set_option maxHeartbeats 0 in theorem m13_C5x0 : K false m13_T m13_t 4 m13_D4 m13_G5x0 = true := rfl
theorem m13_I5 : LevelNT false m13_T 5 m13_D5 := (LL m13_B m13_W m13_I4 m13_C5x0)
theorem m13_L : LowN false m13_R m13_T 6 := lowSearchT m13_B m13_I5 48 (rfl)
def m14_T : Nat := 0xeae8e8e8ea80c080eae8e8e8ea80c080
def m14_R : List Nat := [0,1,2,3,4,5]
def m14_E : List (Nat × Nat × Nat) := [(0,6,7),(1,5,7),(2,3,7),(3,6,14),(4,9,25),(5,3,35)]
theorem m14_B : baseOK m14_T m14_R m14_E = true := rfl
def m14_Z : List SliceD := [(0xffff0000ffff0000ffff0000ffff,8,[1,2,0,5,3]),(0xffff0000ffff0000ffff0000ffff0000,8,[0,1,2,3,5]),(0xff000000ff000000ff000000ff0000,7,[0,1,2,5]),(0xff00ff00ff00ff00ff00ff00ff00ff00,6,[0,1,2,4,5]),(0xffffffff00000000ffffffff00000000,6,[0,1,2,3,4]),(0xf0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0,7,[1,0,5,3,4]),(0xffffffff00000000ffffffff,6,[0,3,1,2,4]),(0xcccccccccccccccccccccccccccccccc,7,[2,0,5,3,4]),(0xaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa,6,[3,1,2,5,4]),(0xf0f0f0f000000000f0f0f0f0,5,[1,0,3,4]),(0xcccccccc00000000cccccccc,5,[2,0,3,4])]
theorem m14_Y : ∀ s ∈ m14_Z, SliceN false m14_R m14_T s := by
  unfold m14_Z
  simp only [List.forall_mem_cons]
  exact ⟨mkSlice (w:=0) m14_B m3_B m3_L rfl,mkSlice (w:=16) m14_B m4_B m4_L rfl,mkSlice (w:=16) m14_B m2_B m2_L rfl,mkSlice (w:=8) m14_B m5_B m5_L rfl,mkSlice (w:=32) m14_B m7_B m7_L rfl,mkSlice (w:=4) m14_B m10_B m10_L rfl,mkSlice (w:=0) m14_B m11_B m11_L rfl,mkSlice (w:=2) m14_B m10_B m10_L rfl,mkSlice (w:=1) m14_B m13_B m13_L rfl,mkSlice (w:=4) m14_B m9_B m9_L rfl,mkSlice (w:=2) m14_B m9_B m9_L rfl,by simp⟩
def m14_C : RTree (Nat × List (Nat × Nat × Nat)) := (RN (RN (RN (RN (RN (RL (4,[])) (RL (2,[(0,1,2)]))) (RN (RL (1,[])) (RL (1,[(0,0,1)])))) (RN (RN (RL (3,[])) (RL (1,[(0,0,2),(0,1,2)]))) (RL (0,[(0,0,3),(1,4,5)])))) (RN (RN (RN (RL (5,[])) (RL (2,[(0,0,3)]))) (RL (1,[(0,0,1),(0,1,2)]))) (RN (RN (RL (9,[])) (RL (0,[]))) (RL (0,[(0,1,3)]))))) (RN (RN (RN (RN (RL (7,[])) (RL (0,[(1,2,3)]))) (RL (6,[]))) (RN (RN (RL (2,[])) (RL (0,[(0,1,2)]))) (RL (0,[(0,1,3),(1,4,5)])))) (RN (RN (RN (RL (8,[])) (RL (0,[(0,2,3)]))) (RL (0,[(0,0,3)]))) (RN (RN (RL (10,[])) (RL (0,[(0,0,2)]))) (RL (0,[(0,0,1)]))))))
def m14_t : Tabs := (25,34,m14_C.map (mkCut false m14_Z),(RN (RN (RN (RN (RN (RN (RL (14,6)) (RL (7,5))) (RL (25,28))) (RN (RL (37,33)) (RL (38,34)))) (RN (RN (RL (35,3)) (RL (35,11))) (RN (RL (25,26)) (RL (35,41))))) (RN (RN (RN (RL (37,5)) (RL (14,12))) (RN (RL (25,24)) (RL (14,26)))) (RN (RN (RL (25,13)) (RL (25,56))) (RN (RL (14,11)) (RL (25,9)))))) (RN (RN (RN (RN (RN (RL (25,49)) (RL (7,3))) (RL (37,36))) (RN (RL (38,6)) (RL (37,13)))) (RN (RN (RL (25,41)) (RL (25,19))) (RN (RL (14,13)) (RL (14,28))))) (RN (RN (RN (RL (35,34)) (RL (25,21))) (RN (RL (35,33)) (RL (38,36)))) (RN (RN (RL (25,11)) (RL (7,6))) (RN (RL (14,10)) (RL (25,17))))))),(RN (RN (RN (RN (RN (RL (38,11,34,14,6,35)) (RL (37,26,44,25,33,14))) (RL (35,6,33,7,3,37))) (RN (RN (RL (25,6,24,7,17,14)) (RL (14,49,10,37,6,25))) (RL (35,13,33,7,11,37)))) (RN (RN (RN (RL (14,21,12,7,6,25)) (RL (35,6,34,7,3,38))) (RL (37,11,33,7,13,35))) (RN (RL (14,33,13,35,11,37)) (RL (35,28,42,25,33,14))))) (RN (RN (RN (RN (RL (14,33,12,35,10,37)) (RL (7,34,6,35,3,38))) (RL (38,13,36,14,6,37))) (RN (RL (14,33,28,35,26,37)) (RL (7,33,21,35,19,37)))) (RN (RN (RN (RL (14,19,11,7,6,25)) (RL (25,6,56,7,17,14))) (RL (37,6,33,7,5,35))) (RN (RL (37,3,33,7,5,35)) (RL (7,36,6,37,5,38)))))))
theorem m14_W : TabsP false m14_R m14_T m14_t := ⟨cutsGoodT m14_Y (rfl),RTree.allB_ok (rfl),RTree.allB_ok (rfl)⟩
noncomputable def m14_D5 : BTree StP := BL []
theorem m14_I5 : LevelNT false m14_T 5 m14_D5 := levelEmpty
noncomputable def m14_G6x0:=[([w6,w7,w5,w1,w65,w2,w3],[13,1,8,3,2,10,17,4,7,5,6,70,65,60]),([w6,w7,w5,w89,w0,w2,w3],[13,9,5,1,8,20,4,27,3,7,2,6,38,35,36]),([w6,w7,w5,w1,w0,w2,w52],[13,1,8,3,2,5,17,4,7,6,35,66,65,60]),([w6,w7,w87,w1,w0,w2,w3],[17,12,22,30,4,8,1,7,5,9,2,6,38,36,35,37])]
noncomputable def m14_D6:=(BL m14_G6x0)
set_option maxHeartbeats 0 in theorem m14_C6x0 : K false m14_T m14_t 5 m14_D5 m14_G6x0 = true := rfl
theorem m14_I6 : LevelNT false m14_T 6 m14_D6 := (LL m14_B m14_W m14_I5 m14_C6x0)
noncomputable def m14_G7x0:=[([w34,w6,w5,w1,w0,w2,w3],[8,2,14,5,15,61,1,13,9,3,7,17,4,12,6,39,43,35]),([w6,w5,w1,w129,w2,w3],[42,6,4,41,12,11,26,48,39,19,16,1,35]),([w18,w6,w7,w1,w0,w2,w3],[69,2,14,10,29,18,1,8,5,11,28,45,37,63,68]),([w6,w87,w5,w1,w0,w2,w3],[15,22,8,4,3,11,67,35,1,9,7,19,5,37,61,0]),([w6,w7,w5,w64,w1,w0,w2,w3],[8,1,5,2,10,78,3,7,6,63,64,66,68,71,73]),([w6,w5,w89,w1,w0,w2,w3],[14,20,7,4,5,72,35,11,1,12,8,16,3,38,36,61,0]),([w20,w6,w7,w5,w0,w2,w3],[60,2,15,10,4,9,7,1,11,25,3,55,36,20,71,62]),([w6,w5,w1,w127,w2,w3],[42,9,11,47,39,3,41,1,6,19,16,29,35]),([w34,w6,w7,w5,w1,w0,w2,w3],[8,1,5,13,2,10,17,4,3,7,6,45,66,65,60,0]),([w6,w7,w5,w1,w0,w2,w3,w83],[8,1,2,4,3,18,5,23,63,7,6,79,35,73,61,0])]
noncomputable def m14_D7:=(BL m14_G7x0)
set_option maxHeartbeats 0 in theorem m14_C7x0 : K false m14_T m14_t 6 m14_D6 m14_G7x0 = true := rfl
theorem m14_I7 : LevelNT false m14_T 7 m14_D7 := (LL m14_B m14_W m14_I6 m14_C7x0)
noncomputable def m14_G8x0:=[([w6,w7,w5,w1,w0,w2,w3],[51,11,5,24,1,10,36,2,41,50,37,4,3,38,35,42,64,0]),([w6,w98,w5,w1,w0,w2,w3],[41,4,9,2,19,36,6,46,16,26,1,11,33,38,37,39,43,77,76,0]),([w20,w6,w5,w1,w0,w2,w3],[14,20,7,21,56,37,13,60,1,3,12,4,8,6,62,10,25,16,2,36,40,39,44,35,72,0]),([w113,w6,w5,w1,w0,w2,w3],[53,14,15,44,2,12,13,1,9,24,31,10,23,38,62,36,37,54,80,64]),([w6,w5,w1,w0,w2,w3,w83],[38,30,27,32,35,1,8,18,52,12,23,9,3,7,5,67,62,40,0]),([w6,w5,w101,w1,w0,w2,w3],[42,18,12,2,16,37,6,49,19,21,11,1,34,38,36,39,43,75,74,0]),([w18,w6,w5,w1,w0,w2,w3],[15,22,21,59,14,10,31,18,13,9,63,1,28,69,3,2,58,36,37,40,39,44,35,70,0])]
noncomputable def m14_D8:=(BL m14_G8x0)
set_option maxHeartbeats 0 in theorem m14_C8x0 : K false m14_T m14_t 7 m14_D7 m14_G8x0 = true := rfl
theorem m14_I8 : LevelNT false m14_T 8 m14_D8 := (LL m14_B m14_W m14_I7 m14_C8x0)
noncomputable def m14_G9x0:=[([w6,w5,w1,w0,w2,w3],[40,14,15,10,4,2,12,11,5,9,37,57,36,3,0])]
noncomputable def m14_D9:=(BL m14_G9x0)
set_option maxHeartbeats 0 in theorem m14_C9x0 : K false m14_T m14_t 8 m14_D8 m14_G9x0 = true := rfl
theorem m14_I9 : LevelNT false m14_T 9 m14_D9 := (LL m14_B m14_W m14_I8 m14_C9x0)
theorem m14_L : LowN false m14_R m14_T 10 := lowSearchT m14_B m14_I9 47 (rfl)
def m15_T : Nat := 0xe888e888e888e888e888e888e888e888
def m15_R : List Nat := [0,1,2,3]
def m15_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,9,13),(3,5,13)]
theorem m15_B : baseOK m15_T m15_R m15_E = true := rfl
def m15_Z : List SliceD := [(0xf0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0,4,[0,1,3])]
theorem m15_Y : ∀ s ∈ m15_Z, SliceN false m15_R m15_T s := by
  unfold m15_Z
  simp only [List.forall_mem_cons]
  exact ⟨mkSlice (w:=4) m15_B m1_B m1_L rfl,by simp⟩
def m15_C : RTree (Nat × List (Nat × Nat × Nat)) := (RL (0,[]))
def m15_t : Tabs := (1,0,m15_C.map (mkCut false m15_Z),RE,RE)
theorem m15_W : TabsP false m15_R m15_T m15_t := ⟨cutsGoodT m15_Y (rfl),RTree.allB_ok (rfl),RTree.allB_ok (rfl)⟩
noncomputable def m15_D3 : BTree StP := BL []
theorem m15_I3 : LevelNT false m15_T 3 m15_D3 := levelEmpty
noncomputable def m15_G4x0:=[([w6,w5,w1,w0],[1])]
noncomputable def m15_D4:=(BL m15_G4x0)
set_option maxHeartbeats 0 in theorem m15_C4x0 : K false m15_T m15_t 3 m15_D3 m15_G4x0 = true := rfl
theorem m15_I4 : LevelNT false m15_T 4 m15_D4 := (LL m15_B m15_W m15_I3 m15_C4x0)
theorem m15_L : LowN false m15_R m15_T 5 := lowSearchT m15_B m15_I4 5 (rfl)
def m16_T : Nat := 0xe8a8e888e8a8e888e8a8e888e8a8e888
def m16_R : List Nat := [0,1,2,3,4]
def m16_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,9,13),(3,5,13),(4,5,21)]
theorem m16_B : baseOK m16_T m16_R m16_E = true := rfl
def m16_Z : List SliceD := [(0xffff0000ffff0000ffff0000ffff,5,[0,1,2,3]),(0xffff0000ffff0000ffff0000ffff0000,5,[0,1,2,3]),(0xf0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0,5,[0,1,3,4])]
theorem m16_Y : ∀ s ∈ m16_Z, SliceN false m16_R m16_T s := by
  unfold m16_Z
  simp only [List.forall_mem_cons]
  exact ⟨mkSlice (w:=0) m16_B m15_B m15_L rfl,mkSlice (w:=16) m16_B m9_B m9_L rfl,mkSlice (w:=4) m16_B m6_B m6_L rfl,by simp⟩
def m16_C : RTree (Nat × List (Nat × Nat × Nat)) := (RN (RN (RL (0,[])) (RL (2,[]))) (RL (1,[])))
def m16_t : Tabs := (3,8,m16_C.map (mkCut false m16_Z),(RN (RN (RN (RL (13,12)) (RL (13,5))) (RN (RL (14,10)) (RL (3,17)))) (RN (RN (RL (14,12)) (RL (3,18))) (RN (RL (14,6)) (RL (21,17))))),(RN (RN (RL (13,22,12,21,5,14)) (RL (3,12,10,13,1,14))) (RL (21,10,22,3,17,14))))
theorem m16_W : TabsP false m16_R m16_T m16_t := ⟨cutsGoodT m16_Y (rfl),RTree.allB_ok (rfl),RTree.allB_ok (rfl)⟩
noncomputable def m16_D5 : BTree StP := BL []
theorem m16_I5 : LevelNT false m16_T 5 m16_D5 := levelEmpty
noncomputable def m16_G6x0:=[([w6,w5,w1,w0,w2],[6,7,11,4,1,9,8,2,5,10,13,3,12,14])]
noncomputable def m16_D6:=(BL m16_G6x0)
set_option maxHeartbeats 0 in theorem m16_C6x0 : K false m16_T m16_t 5 m16_D5 m16_G6x0 = true := rfl
theorem m16_I6 : LevelNT false m16_T 6 m16_D6 := (LL m16_B m16_W m16_I5 m16_C6x0)
theorem m16_L : LowN false m16_R m16_T 7 := lowSearchT m16_B m16_I6 48 (rfl)
def m17_T : Nat := 0xfeeefeeafeeefeeafeeefeeafeeefeea
def m17_R : List Nat := [0,1,2,3,4]
def m17_E : List (Nat × Nat × Nat) := [(0,0,1),(1,4,6),(2,2,6),(3,2,10),(4,2,18)]
theorem m17_B : baseOK m17_T m17_R m17_E = true := rfl
def m17_Z : List SliceD := []
theorem m17_Y : ∀ s ∈ m17_Z, SliceN false m17_R m17_T s := by
  intro s hs; cases hs
def m17_C : RTree (Nat × List (Nat × Nat × Nat)) := RE
def m17_t : Tabs := (0,11,m17_C.map (mkCut false m17_Z),(RN (RN (RN (RN (RL (1,2)) (RL (18,2))) (RL (10,8))) (RN (RN (RL (1,8)) (RL (12,20))) (RL (10,2)))) (RN (RN (RN (RL (1,4)) (RL (12,24))) (RL (6,2))) (RN (RL (1,16)) (RL (6,20))))),(RN (RL (6,8,4,10,2,12)) (RL (10,4,8,6,2,12))))
theorem m17_W : TabsP false m17_R m17_T m17_t := ⟨cutsGoodT m17_Y (rfl),RTree.allB_ok (rfl),RTree.allB_ok (rfl)⟩
noncomputable def m17_D4 : BTree StP := BL []
theorem m17_I4 : LevelNT false m17_T 4 m17_D4 := levelEmpty
noncomputable def m17_G5x0:=[([w6,w5,w1,w0,w2],[1,8,10,7,9,11,12,2,6,3,4,5,13])]
noncomputable def m17_D5:=(BL m17_G5x0)
set_option maxHeartbeats 0 in theorem m17_C5x0 : K false m17_T m17_t 4 m17_D4 m17_G5x0 = true := rfl
theorem m17_I5 : LevelNT false m17_T 5 m17_D5 := (LL m17_B m17_W m17_I4 m17_C5x0)
theorem m17_L : LowN false m17_R m17_T 6 := lowSearchT m17_B m17_I5 48 (rfl)
def m18_T : Nat := 0xeae8ea88eae8ea88eae8ea88eae8ea88
def m18_R : List Nat := [0,1,2,3,4]
def m18_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,10,14),(3,1,9),(4,5,21)]
theorem m18_B : baseOK m18_T m18_R m18_E = true := rfl
def m18_Z : List SliceD := [(0xffff0000ffff0000ffff0000ffff,5,[0,1,3,2]),(0xffff0000ffff0000ffff0000ffff0000,5,[0,1,2,3])]
theorem m18_Y : ∀ s ∈ m18_Z, SliceN false m18_R m18_T s := by
  unfold m18_Z
  simp only [List.forall_mem_cons]
  exact ⟨mkSlice (w:=0) m18_B m9_B m9_L rfl,mkSlice (w:=16) m18_B m6_B m6_L rfl,by simp⟩
def m18_C : RTree (Nat × List (Nat × Nat × Nat)) := (RN (RL (0,[])) (RL (1,[])))
def m18_t : Tabs := (2,10,m18_C.map (mkCut false m18_Z),(RN (RN (RN (RN (RL (9,8)) (RL (21,5))) (RL (3,6))) (RN (RL (3,1)) (RL (14,6)))) (RN (RN (RN (RL (14,12)) (RL (9,17))) (RL (21,17))) (RN (RL (14,10)) (RL (22,6))))),(RN (RN (RL (14,17,10,21,6,9)) (RL (21,6,20,3,5,22))) (RL (3,12,10,9,1,14))))
theorem m18_W : TabsP false m18_R m18_T m18_t := ⟨cutsGoodT m18_Y (rfl),RTree.allB_ok (rfl),RTree.allB_ok (rfl)⟩
noncomputable def m18_D5 : BTree StP := BL []
theorem m18_I5 : LevelNT false m18_T 5 m18_D5 := levelEmpty
noncomputable def m18_G6x0:=[([w6,w5,w1,w0,w2],[5,10,2,12,4,3,6,7,1,8,15,9,13,14,11])]
noncomputable def m18_D6:=(BL m18_G6x0)
set_option maxHeartbeats 0 in theorem m18_C6x0 : K false m18_T m18_t 5 m18_D5 m18_G6x0 = true := rfl
theorem m18_I6 : LevelNT false m18_T 6 m18_D6 := (LL m18_B m18_W m18_I5 m18_C6x0)
theorem m18_L : LowN false m18_R m18_T 7 := lowSearchT m18_B m18_I6 48 (rfl)
def m19_T : Nat := 0xeae8ea88eae8ea80eae8ea88eae8ea80
def m19_R : List Nat := [0,1,2,3,4,5]
def m19_E : List (Nat × Nat × Nat) := [(0,6,7),(1,5,7),(2,3,7),(3,1,9),(4,3,19),(5,3,35)]
theorem m19_B : baseOK m19_T m19_R m19_E = true := rfl
def m19_Z : List SliceD := [(0xff00ff00ff00ff00ff00ff00ff00ff,8,[0,1,2,4,5]),(0xffffffff00000000ffffffff,8,[0,1,2,3,4]),(0xffff0000ffff0000ffff0000ffff,7,[0,3,1,2,5]),(0xffff000000000000ffff000000000000,5,[0,1,2,3]),(0xf0f0f0f000000000f0f0f0f0,5,[0,1,3,4]),(0xaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa,6,[3,1,2,4,5]),(0xffff000000000000ffff,5,[0,3,1,2]),(0xcccc0000cccc0000cccc0000cccc,5,[0,2,3,5]),(0xffffffff00000000ffffffff00000000,7,[0,1,2,3,4]),(0xf0f0f0f000000000f0f0f0f000000000,5,[0,1,3,4]),(0xf0f0000000000000f0f0,4,[0,1,3])]
theorem m19_Y : ∀ s ∈ m19_Z, SliceN false m19_R m19_T s := by
  unfold m19_Z
  simp only [List.forall_mem_cons]
  exact ⟨mkSlice (w:=0) m19_B m3_B m3_L rfl,mkSlice (w:=0) m19_B m4_B m4_L rfl,mkSlice (w:=0) m19_B m16_B m16_L rfl,mkSlice (w:=48) m19_B m6_B m6_L rfl,mkSlice (w:=4) m19_B m8_B m8_L rfl,mkSlice (w:=1) m19_B m17_B m17_L rfl,mkSlice (w:=0) m19_B m15_B m15_L rfl,mkSlice (w:=2) m19_B m6_B m6_L rfl,mkSlice (w:=32) m19_B m18_B m18_L rfl,mkSlice (w:=36) m19_B m8_B m8_L rfl,mkSlice (w:=4) m19_B m1_B m1_L rfl,by simp⟩
def m19_C : RTree (Nat × List (Nat × Nat × Nat)) := (RN (RN (RN (RN (RN (RN (RL (3,[])) (RL (0,[(1,0,1)]))) (RL (0,[(1,0,2),(0,1,5)]))) (RN (RL (0,[])) (RL (0,[(1,3,4)])))) (RN (RN (RL (9,[])) (RL (1,[(1,1,4)]))) (RN (RL (0,[(1,0,1),(0,2,5)])) (RL (0,[(1,0,2)]))))) (RN (RN (RN (RN (RL (5,[])) (RL (0,[(0,0,1)]))) (RL (0,[(1,3,4),(0,5,0)]))) (RN (RL (1,[(0,0,1),(0,1,2)])) (RL (1,[(0,1,2)])))) (RN (RN (RL (10,[])) (RL (0,[(1,2,4),(0,5,0)]))) (RN (RL (0,[(1,2,4)])) (RL (2,[(1,3,4)])))))) (RN (RN (RN (RN (RN (RL (7,[])) (RL (1,[(0,0,1)]))) (RL (0,[(1,3,4),(0,5,1)]))) (RN (RL (8,[])) (RL (0,[(0,1,2)])))) (RN (RN (RL (2,[])) (RL (1,[(1,1,4),(0,2,5)]))) (RN (RL (1,[(1,0,1),(0,2,5)])) (RL (0,[(0,0,2)]))))) (RN (RN (RN (RL (4,[])) (RL (0,[(1,1,2)]))) (RN (RL (6,[])) (RL (1,[(1,0,4)])))) (RN (RN (RL (1,[])) (RL (0,[(1,2,4),(0,5,1)]))) (RN (RL (1,[(0,0,2)])) (RL (1,[(1,0,1)])))))))
def m19_t : Tabs := (35,34,m19_C.map (mkCut false m19_Z),(RN (RN (RN (RN (RN (RN (RL (14,6)) (RL (9,24))) (RL (21,49))) (RN (RL (19,18)) (RL (22,38)))) (RN (RN (RL (14,12)) (RL (7,6))) (RN (RL (9,12)) (RL (35,37))))) (RN (RN (RN (RL (19,17)) (RL (9,3))) (RN (RL (22,6)) (RL (35,33)))) (RN (RN (RL (9,10)) (RL (9,1))) (RN (RL (9,33)) (RL (9,40)))))) (RN (RN (RN (RN (RN (RL (9,17)) (RL (14,38))) (RL (21,5))) (RN (RL (14,42)) (RL (7,3)))) (RN (RN (RL (21,37)) (RL (7,5))) (RN (RL (35,3)) (RL (21,20))))) (RN (RN (RN (RL (19,3)) (RL (14,28))) (RN (RL (9,8)) (RL (14,26)))) (RN (RN (RL (21,17)) (RL (9,5))) (RN (RL (14,10)) (RL (14,44))))))),(RN (RN (RN (RN (RN (RL (19,37,17,35,3,21)) (RL (14,17,8,22,6,9))) (RL (21,42,20,9,49,14))) (RN (RN (RL (14,17,12,19,10,21)) (RL (19,6,18,7,3,22))) (RL (19,12,18,9,17,14)))) (RN (RN (RN (RL (14,49,42,21,6,9)) (RL (9,6,12,7,1,14))) (RL (7,17,5,19,3,21))) (RN (RL (14,3,12,7,6,9)) (RL (14,17,10,21,6,9))))) (RN (RN (RN (RN (RL (9,38,8,35,1,14)) (RL (14,5,12,7,6,9))) (RL (14,17,26,21,6,9))) (RN (RN (RL (22,3,18,7,6,19)) (RL (14,17,12,19,26,21))) (RL (21,38,20,7,37,22)))) (RN (RN (RN (RL (9,6,8,35,1,14)) (RL (9,6,28,7,1,14))) (RL (21,3,17,7,5,19))) (RN (RL (14,3,10,7,6,9)) (RL (7,12,6,9,5,14)))))))
theorem m19_W : TabsP false m19_R m19_T m19_t := ⟨cutsGoodT m19_Y (rfl),RTree.allB_ok (rfl),RTree.allB_ok (rfl)⟩
noncomputable def m19_D4 : BTree StP := BL []
theorem m19_I4 : LevelNT false m19_T 4 m19_D4 := levelEmpty
noncomputable def m19_G5x0:=[([w6,w5,w1,w216,w2],[7,8,1,4,5,3,16,23,9,11,13,18,35,74])]
noncomputable def m19_D5:=(BL m19_G5x0)
set_option maxHeartbeats 0 in theorem m19_C5x0 : K false m19_T m19_t 4 m19_D4 m19_G5x0 = true := rfl
theorem m19_I5 : LevelNT false m19_T 5 m19_D5 := (LL m19_B m19_W m19_I4 m19_C5x0)
noncomputable def m19_G6x0:=[([w6,w5,w76,w0,w2,w273],[7,2,4,1,22,17,70,3,10,72,21,11]),([w6,w5,w76,w0,w2,w48],[7,2,4,1,22,17,70,3,10,72,21,11]),([w6,w5,w1,w65,w2,w3],[7,6,10,2,32,3,14,8,1,74,4,13,15,73]),([w18,w6,w115,w1,w0,w2],[19,5,8,11,10,30,14,3,4,12,1,78,2,38]),([w18,w6,w7,w1,w0,w2,w42],[2,20,13,3,6,1,19,31,8,85,76,80]),([w6,w5,w207,w1,w0,w2],[7,2,10,3,1,4,70,22,11,72,13,37]),([w191,w6,w5,w1,w0,w2],[2,16,18,7,3,5,8,1,14,74,4,13,42,35,0])]
noncomputable def m19_D6:=(BL m19_G6x0)
set_option maxHeartbeats 0 in theorem m19_C6x0 : K false m19_T m19_t 5 m19_D5 m19_G6x0 = true := rfl
theorem m19_I6 : LevelNT false m19_T 6 m19_D6 := (LL m19_B m19_W m19_I5 m19_C6x0)
noncomputable def m19_G7x0:=[([w197,w6,w5,w1,w0,w2],[15,5,16,11,17,27,57,18,41,7,35,72,50,1,4,2,36,70,0]),([w198,w6,w5,w1,w0,w2],[41,2,7,8,3,1,16,6,53,11,5,84,36]),([w194,w6,w5,w1,w0,w2,w3],[19,39,36,5,10,4,75,1,29,2,38]),([w195,w6,w5,w1,w0,w2,w3],[2,36,8,35,5,16,13,1,74,3,25,38,71]),([w6,w5,w208,w1,w0,w2,w3],[20,24,35,9,70,16,6,12,71,3,37,36,42]),([w6,w115,w5,w1,w0,w2],[2,21,10,18,8,12,1,3,58,11,41,72,9,4,73,37,36,35,0]),([w6,w206,w5,w1,w0,w2],[41,9,8,20,2,36,52,10,18,34,37,42]),([w196,w6,w5,w1,w0,w2,w3],[2,39,5,7,3,16,84,1,35,74,38,36]),([w6,w5,w116,w1,w0,w2,w3],[41,9,23,25,1,14,12,3,35,20,71,37,75,36,82]),([w6,w7,w5,w1,w0,w2,w48],[2,21,4,12,1,70,18,3,73,38,35]),([w6,w7,w5,w1,w0,w2,w42],[41,9,2,1,3,83,12,6,21,8,14,35,71,36,80,0]),([w18,w20,w6,w5,w1,w0,w2,w3],[19,6,10,14,11,5,38,4,24,1,12,2,15,37,72,77,86]),([w18,w6,w5,w1,w0,w2,w48],[19,11,10,13,72,1,5,4,17,38,78,7,30,2,70,0]),([w18,w6,w5,w1,w0,w2,w42],[19,16,20,8,7,30,78,6,1,2,77,26,35,38,46,0]),([w6,w5,w76,w1,w0,w2,w3],[36,15,9,3,6,14,1,37,47,48,12,2,73,35,0]),([w6,w5,w88,w1,w0,w2,w48],[2,70,4,7,10,17,1,3,22,72,21,11,49,65,35,0]),([w18,w6,w5,w1,w117,w0,w2,w3],[19,6,13,14,4,5,1,7,2,15,72,38,76,81,77])]
noncomputable def m19_G7x1:=[([w6,w5,w76,w0,w2,w3],[36,15,9,8,37,3,6,47,1,48,12,2,35,0]),([w34,w6,w5,w1,w0,w2,w3],[2,6,10,7,14,3,74,5,1,13,4,8,15,35,73,0]),([w6,w114,w1,w0,w2,w3],[38,2,37,12,17,5,4,51,14,6,1,3,26,15,71,39]),([w18,w6,w7,w1,w0,w2,w3],[70,19,4,20,17,12,3,27,14,1,2,6,37,32,15,76,38,45,0]),([w6,w114,w5,w1,w0,w2,w3],[38,2,12,4,17,1,37,18,39,51,71]),([w6,w204,w5,w1,w0,w2,w3],[19,35,16,12,6,9,26,81,8,5,1,38,70,36]),([w6,w7,w5,w1,w0,w2,w151],[2,21,4,70,12,1,17,3,73,39,18,35]),([w18,w6,w7,w5,w1,w0,w2,w3],[19,6,14,7,4,1,8,38,11,2,15,72,37,45,76]),([w20,w6,w7,w5,w0,w2,w3],[70,11,29,31,17,1,6,3,2,28,71,24,10,15,37]),([w20,w6,w5,w1,w0,w2,w48],[24,5,11,9,3,73,70,4,22,12,2,38,35]),([w20,w6,w5,w1,w0,w2,w42],[24,5,87,7,9,25,3,10,1,2,82,22,13,6,71,35,46]),([w20,w6,w5,w1,w0,w2,w150],[24,5,11,71,9,22,10,13,18,70,3,2,37]),([w6,w5,w116,w0,w2,w3],[36,35,12,1,3,16,30,23,20,56,25,75,37,43,71,89,90]),([w6,w205,w5,w1,w0,w2,w3],[36,38,12,9,23,35,1,8,27,28,79,39,43,78])]
noncomputable def m19_D7:=(BN (BL m19_G7x0) (BL m19_G7x1))
set_option maxHeartbeats 0 in theorem m19_C7x0 : K false m19_T m19_t 6 m19_D6 m19_G7x0 = true := rfl
set_option maxHeartbeats 0 in theorem m19_C7x1 : K false m19_T m19_t 6 m19_D6 m19_G7x1 = true := rfl
theorem m19_I7 : LevelNT false m19_T 7 m19_D7 := (LN (LL m19_B m19_W m19_I6 m19_C7x0) (LL m19_B m19_W m19_I6 m19_C7x1))
noncomputable def m19_G8x0:=[([w6,w5,w1,w0,w2,w12,w3],[35,5,1,33,8,37,16,6,3,23,62,9,70,36,40,43,0]),([w6,w7,w5,w1,w0,w2,w3],[31,6,2,61,21,1,60,11,29,36,17,4,70,3,9,14,15,71,37,35,44,0]),([w20,w6,w5,w1,w0,w2,w3],[24,6,5,14,7,64,50,4,3,28,71,22,13,2,37,11,9,1,10,15,36,35,44,0]),([w6,w5,w1,w0,w2,w252,w3],[36,13,35,23,16,3,1,20,8,55,9,25,75,41,43,71,0]),([w6,w5,w1,w209,w0,w2,w3],[38,2,37,5,17,13,4,63,39,1,3,18,26,40,88,42,0]),([w6,w5,w1,w0,w2,w48],[13,2,5,3,4,1,49,11,41,10,17,9,44,18,35,40,0]),([w6,w5,w1,w0,w2,w42],[2,7,5,8,16,3,9,59,39,14,40,1,6,44,25,36,0]),([w18,w6,w5,w1,w0,w2,w3],[19,10,6,68,69,14,4,7,8,20,77,26,2,11,13,33,1,15,37,79,38,40,35,0]),([w6,w5,w88,w1,w0,w2,w3],[36,15,10,6,3,37,9,67,66,7,1,2,40,0]),([w6,w5,w1,w210,w0,w2,w3],[36,38,2,12,54,4,10,5,39,29,40,42,0]),([w6,w5,w1,w0,w2,w106,w3],[38,7,35,23,27,1,28,5,8,9,40,83,79,43,39,42,44,91,0])]
noncomputable def m19_D8:=(BL m19_G8x0)
set_option maxHeartbeats 0 in theorem m19_C8x0 : K false m19_T m19_t 7 m19_D7 m19_G8x0 = true := rfl
theorem m19_I8 : LevelNT false m19_T 8 m19_D8 := (LL m19_B m19_W m19_I7 m19_C8x0)
noncomputable def m19_G9x0:=[([w6,w5,w1,w0,w2,w3],[7,6,10,2,3,14,43,42,5,8,11,1,13,40,9,4,15,0])]
noncomputable def m19_D9:=(BL m19_G9x0)
set_option maxHeartbeats 0 in theorem m19_C9x0 : K false m19_T m19_t 8 m19_D8 m19_G9x0 = true := rfl
theorem m19_I9 : LevelNT false m19_T 9 m19_D9 := (LL m19_B m19_W m19_I8 m19_C9x0)
theorem m19_L : LowN false m19_R m19_T 10 := lowSearchT m19_B m19_I9 47 (rfl)
def m20_T : Nat := 0xe8a8e888e8a0e880e8a8e888e8a0e880
def m20_R : List Nat := [0,1,2,3,4,5]
def m20_E : List (Nat × Nat × Nat) := [(0,6,7),(1,5,7),(2,3,7),(3,3,11),(4,5,21),(5,3,35)]
theorem m20_B : baseOK m20_T m20_R m20_E = true := rfl
def m20_Z : List SliceD := [(0xffff0000ffff0000ffff0000ffff,8,[0,1,2,3,5])]
theorem m20_Y : ∀ s ∈ m20_Z, SliceN false m20_R m20_T s := by
  unfold m20_Z
  simp only [List.forall_mem_cons]
  exact ⟨mkSlice (w:=0) m20_B m3_B m3_L rfl,by simp⟩
def m20_C : RTree (Nat × List (Nat × Nat × Nat)) := (RL (0,[]))
def m20_t : Tabs := (1,0,m20_C.map (mkCut false m20_Z),RE,RE)
theorem m20_W : TabsP false m20_R m20_T m20_t := ⟨cutsGoodT m20_Y (rfl),RTree.allB_ok (rfl),RTree.allB_ok (rfl)⟩
noncomputable def m20_D7 : BTree StP := BL []
theorem m20_I7 : LevelNT false m20_T 7 m20_D7 := levelEmpty
noncomputable def m20_G8x0:=[([w6,w5,w1,w0,w2,w3],[1])]
noncomputable def m20_D8:=(BL m20_G8x0)
set_option maxHeartbeats 0 in theorem m20_C8x0 : K false m20_T m20_t 7 m20_D7 m20_G8x0 = true := rfl
theorem m20_I8 : LevelNT false m20_T 8 m20_D8 := (LL m20_B m20_W m20_I7 m20_C8x0)
theorem m20_L : LowN false m20_R m20_T 9 := lowSearchT m20_B m20_I8 47 (rfl)
def m21_T : Nat := 0xeae8eac8eae8eac8eae8eac8eae8eac8
def m21_R : List Nat := [0,1,2,3,4]
def m21_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,2,6),(3,1,9),(4,5,21)]
theorem m21_B : baseOK m21_T m21_R m21_E = true := rfl
def m21_Z : List SliceD := []
theorem m21_Y : ∀ s ∈ m21_Z, SliceN false m21_R m21_T s := by
  intro s hs; cases hs
def m21_C : RTree (Nat × List (Nat × Nat × Nat)) := RE
def m21_t : Tabs := (0,8,m21_C.map (mkCut false m21_Z),(RN (RN (RN (RL (9,12)) (RL (6,12))) (RN (RL (3,18)) (RL (6,10)))) (RN (RN (RL (21,17)) (RL (3,17))) (RN (RL (21,5)) (RL (9,17))))),(RN (RN (RL (3,20,2,21,1,6)) (RL (21,2,20,3,17,6))) (RL (3,12,2,9,1,6))))
theorem m21_W : TabsP false m21_R m21_T m21_t := ⟨cutsGoodT m21_Y (rfl),RTree.allB_ok (rfl),RTree.allB_ok (rfl)⟩
noncomputable def m21_D4 : BTree StP := BL []
theorem m21_I4 : LevelNT false m21_T 4 m21_D4 := levelEmpty
noncomputable def m21_G5x0:=[([w6,w5,w1,w0,w2],[1,6,7,4,8,3,5,2,9,11,10])]
noncomputable def m21_D5:=(BL m21_G5x0)
set_option maxHeartbeats 0 in theorem m21_C5x0 : K false m21_T m21_t 4 m21_D4 m21_G5x0 = true := rfl
theorem m21_I5 : LevelNT false m21_T 5 m21_D5 := (LL m21_B m21_W m21_I4 m21_C5x0)
theorem m21_L : LowN false m21_R m21_T 6 := lowSearchT m21_B m21_I5 48 (rfl)
def m22_T : Nat := 0xe8a8c888e8a8c888e8a8c888e8a8c888
def m22_R : List Nat := [0,1,2,3,4]
def m22_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,10,14),(3,6,14),(4,5,21)]
theorem m22_B : baseOK m22_T m22_R m22_E = true := rfl
def m22_Z : List SliceD := []
theorem m22_Y : ∀ s ∈ m22_Z, SliceN false m22_R m22_T s := by
  intro s hs; cases hs
def m22_C : RTree (Nat × List (Nat × Nat × Nat)) := RE
def m22_t : Tabs := (0,7,m22_C.map (mkCut false m22_Z),(RN (RN (RN (RL (14,12)) (RL (3,10))) (RN (RL (14,10)) (RL (14,22)))) (RN (RN (RL (21,20)) (RL (3,17))) (RL (21,17)))),(RN (RN (RL (3,28,10,21,1,14)) (RL (21,10,20,3,17,14))) (RL (14,17,12,3,10,21))))
theorem m22_W : TabsP false m22_R m22_T m22_t := ⟨cutsGoodT m22_Y (rfl),RTree.allB_ok (rfl),RTree.allB_ok (rfl)⟩
noncomputable def m22_D4 : BTree StP := BL []
theorem m22_I4 : LevelNT false m22_T 4 m22_D4 := levelEmpty
noncomputable def m22_G5x0:=[([w6,w5,w1,w0,w2],[5,6,7,4,3,2,1,8,9,10])]
noncomputable def m22_D5:=(BL m22_G5x0)
set_option maxHeartbeats 0 in theorem m22_C5x0 : K false m22_T m22_t 4 m22_D4 m22_G5x0 = true := rfl
theorem m22_I5 : LevelNT false m22_T 5 m22_D5 := (LL m22_B m22_W m22_I4 m22_C5x0)
theorem m22_L : LowN false m22_R m22_T 6 := lowSearchT m22_B m22_I5 48 (rfl)
def m23_T : Nat := 0xeae8e8e8ea88c888eae8e8e8ea88c888
def m23_R : List Nat := [0,1,2,3,4,5]
def m23_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,10,14),(3,6,14),(4,9,25),(5,5,37)]
theorem m23_B : baseOK m23_T m23_R m23_E = true := rfl
def m23_Z : List SliceD := [(0xf0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0,7,[1,0,5,3,4]),(0xff00ff00ff00ff00ff00ff00ff00ff00,6,[0,1,2,4,5]),(0xffff0000ffff0000ffff0000ffff0000,7,[0,1,2,3,5]),(0xffffffff00000000ffffffff00000000,6,[0,1,2,3,4]),(0xff000000ff000000ff000000ff,5,[0,1,2,5]),(0xffffffff00000000ffffffff,6,[0,1,3,2,4]),(0xffff0000ffff0000ffff0000ffff,7,[1,0,2,5,3])]
theorem m23_Y : ∀ s ∈ m23_Z, SliceN false m23_R m23_T s := by
  unfold m23_Z
  simp only [List.forall_mem_cons]
  exact ⟨mkSlice (w:=4) m23_B m10_B m10_L rfl,mkSlice (w:=8) m23_B m21_B m21_L rfl,mkSlice (w:=16) m23_B m18_B m18_L rfl,mkSlice (w:=32) m23_B m7_B m7_L rfl,mkSlice (w:=0) m23_B m15_B m15_L rfl,mkSlice (w:=0) m23_B m22_B m22_L rfl,mkSlice (w:=0) m23_B m16_B m16_L rfl,by simp⟩
def m23_C : RTree (Nat × List (Nat × Nat × Nat)) := (RN (RN (RN (RL (0,[])) (RL (4,[]))) (RN (RL (2,[])) (RL (6,[])))) (RN (RN (RL (1,[])) (RL (5,[]))) (RL (3,[]))))
def m23_t : Tabs := (7,20,m23_C.map (mkCut false m23_Z),(RN (RN (RN (RN (RN (RL (14,6)) (RL (37,36))) (RL (3,17))) (RN (RL (25,49)) (RL (14,28)))) (RN (RN (RN (RL (14,13)) (RL (25,13))) (RL (14,26))) (RN (RL (14,10)) (RL (3,2))))) (RN (RN (RN (RN (RL (37,5)) (RL (25,28))) (RL (3,6))) (RN (RL (25,41)) (RL (38,36)))) (RN (RN (RN (RL (37,33)) (RL (38,6))) (RL (25,24))) (RN (RL (3,33)) (RL (25,26)))))),(RN (RN (RL (14,49,10,37,6,25)) (RL (14,33,13,3,10,37))) (RN (RL (14,17,13,3,6,25)) (RL (38,13,36,14,6,37)))))
theorem m23_W : TabsP false m23_R m23_T m23_t := ⟨cutsGoodT m23_Y (rfl),RTree.allB_ok (rfl),RTree.allB_ok (rfl)⟩
noncomputable def m23_D5 : BTree StP := BL []
theorem m23_I5 : LevelNT false m23_T 5 m23_D5 := levelEmpty
noncomputable def m23_G6x0:=[([w6,w5,w76,w0,w2,w3],[3,5,10,19,4,1,2,7,9,12,28,8,6,30,29])]
noncomputable def m23_D6:=(BL m23_G6x0)
set_option maxHeartbeats 0 in theorem m23_C6x0 : K false m23_T m23_t 5 m23_D5 m23_G6x0 = true := rfl
theorem m23_I6 : LevelNT false m23_T 6 m23_D6 := (LL m23_B m23_W m23_I5 m23_C6x0)
noncomputable def m23_G7x0:=[([w18,w6,w5,w1,w0,w2,w3],[31,5,11,2,6,1,18,14,28,3,17,4,13,21,22,23,24]),([w6,w5,w88,w1,w0,w2,w3],[11,5,6,2,10,30,3,1,9,16,4,8,29,25,28,26,0])]
noncomputable def m23_D7:=(BL m23_G7x0)
set_option maxHeartbeats 0 in theorem m23_C7x0 : K false m23_T m23_t 6 m23_D6 m23_G7x0 = true := rfl
theorem m23_I7 : LevelNT false m23_T 7 m23_D7 := (LL m23_B m23_W m23_I6 m23_C7x0)
noncomputable def m23_G8x0:=[([w6,w5,w1,w0,w2,w3],[3,5,15,4,23,7,20,21,1,2,12,24,25,27,22,26,0])]
noncomputable def m23_D8:=(BL m23_G8x0)
set_option maxHeartbeats 0 in theorem m23_C8x0 : K false m23_T m23_t 7 m23_D7 m23_G8x0 = true := rfl
theorem m23_I8 : LevelNT false m23_T 8 m23_D8 := (LL m23_B m23_W m23_I7 m23_C8x0)
theorem m23_L : LowN false m23_R m23_T 9 := lowSearchT m23_B m23_I8 47 (rfl)
def m24_T : Nat := 0xeeeaeee8eeeaece8eeeaeee8eeeaece8
def m24_R : List Nat := [0,1,2,3,4,5]
def m24_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,1,5),(3,2,10),(4,1,17),(5,9,41)]
theorem m24_B : baseOK m24_T m24_R m24_E = true := rfl
def m24_Z : List SliceD := [(0xffff0000ffff0000ffff0000ffff,7,[1,0,2,3,5])]
theorem m24_Y : ∀ s ∈ m24_Z, SliceN false m24_R m24_T s := by
  unfold m24_Z
  simp only [List.forall_mem_cons]
  exact ⟨mkSlice (w:=0) m24_B m10_B m10_L rfl,by simp⟩
def m24_C : RTree (Nat × List (Nat × Nat × Nat)) := (RL (0,[]))
def m24_t : Tabs := (1,0,m24_C.map (mkCut false m24_Z),RE,RE)
theorem m24_W : TabsP false m24_R m24_T m24_t := ⟨cutsGoodT m24_Y (rfl),RTree.allB_ok (rfl),RTree.allB_ok (rfl)⟩
noncomputable def m24_D6 : BTree StP := BL []
theorem m24_I6 : LevelNT false m24_T 6 m24_D6 := levelEmpty
noncomputable def m24_G7x0:=[([w6,w5,w1,w0,w2,w3],[1])]
noncomputable def m24_D7:=(BL m24_G7x0)
set_option maxHeartbeats 0 in theorem m24_C7x0 : K false m24_T m24_t 6 m24_D6 m24_G7x0 = true := rfl
theorem m24_I7 : LevelNT false m24_T 7 m24_D7 := (LL m24_B m24_W m24_I6 m24_C7x0)
theorem m24_L : LowN false m24_R m24_T 8 := lowSearchT m24_B m24_I7 47 (rfl)
def m25_T : Nat := 0xeae8eac8eae8eac0eae8eac8eae8eac0
def m25_R : List Nat := [0,1,2,3,4,5]
def m25_E : List (Nat × Nat × Nat) := [(0,8,9),(1,4,6),(2,2,6),(3,1,9),(4,3,19),(5,3,35)]
theorem m25_B : baseOK m25_T m25_R m25_E = true := rfl
def m25_Z : List SliceD := [(0xff00ff00ff00ff00ff00ff00ff00ff,7,[1,2,0,4,5])]
theorem m25_Y : ∀ s ∈ m25_Z, SliceN false m25_R m25_T s := by
  unfold m25_Z
  simp only [List.forall_mem_cons]
  exact ⟨mkSlice (w:=0) m25_B m16_B m16_L rfl,by simp⟩
def m25_C : RTree (Nat × List (Nat × Nat × Nat)) := (RL (0,[]))
def m25_t : Tabs := (1,0,m25_C.map (mkCut false m25_Z),RE,RE)
theorem m25_W : TabsP false m25_R m25_T m25_t := ⟨cutsGoodT m25_Y (rfl),RTree.allB_ok (rfl),RTree.allB_ok (rfl)⟩
noncomputable def m25_D6 : BTree StP := BL []
theorem m25_I6 : LevelNT false m25_T 6 m25_D6 := levelEmpty
noncomputable def m25_G7x0:=[([w6,w5,w1,w0,w2,w3],[1])]
noncomputable def m25_D7:=(BL m25_G7x0)
set_option maxHeartbeats 0 in theorem m25_C7x0 : K false m25_T m25_t 6 m25_D6 m25_G7x0 = true := rfl
theorem m25_I7 : LevelNT false m25_T 7 m25_D7 := (LL m25_B m25_W m25_I6 m25_C7x0)
theorem m25_L : LowN false m25_R m25_T 8 := lowSearchT m25_B m25_I7 47 (rfl)
def m26_T : Nat := 0xe8a8c888e8a0c800e8a8c888e8a0c800
def m26_R : List Nat := [0,1,2,3,4,5]
def m26_E : List (Nat × Nat × Nat) := [(0,10,11),(1,9,11),(2,10,14),(3,3,11),(4,5,21),(5,3,35)]
theorem m26_B : baseOK m26_T m26_R m26_E = true := rfl
def m26_Z : List SliceD := [(0xffff0000ffff0000ffff0000ffff0000,7,[0,2,1,3,5])]
theorem m26_Y : ∀ s ∈ m26_Z, SliceN false m26_R m26_T s := by
  unfold m26_Z
  simp only [List.forall_mem_cons]
  exact ⟨mkSlice (w:=16) m26_B m16_B m16_L rfl,by simp⟩
def m26_C : RTree (Nat × List (Nat × Nat × Nat)) := (RL (0,[]))
def m26_t : Tabs := (1,0,m26_C.map (mkCut false m26_Z),RE,RE)
theorem m26_W : TabsP false m26_R m26_T m26_t := ⟨cutsGoodT m26_Y (rfl),RTree.allB_ok (rfl),RTree.allB_ok (rfl)⟩
noncomputable def m26_D6 : BTree StP := BL []
theorem m26_I6 : LevelNT false m26_T 6 m26_D6 := levelEmpty
noncomputable def m26_G7x0:=[([w6,w5,w1,w0,w2,w3],[1])]
noncomputable def m26_D7:=(BL m26_G7x0)
set_option maxHeartbeats 0 in theorem m26_C7x0 : K false m26_T m26_t 6 m26_D6 m26_G7x0 = true := rfl
theorem m26_I7 : LevelNT false m26_T 7 m26_D7 := (LL m26_B m26_W m26_I6 m26_C7x0)
theorem m26_L : LowN false m26_R m26_T 8 := lowSearchT m26_B m26_I7 47 (rfl)
def m27_T : Nat := 0xfeeefaaafeecfaa0feeefaaafeecfaa0
def m27_R : List Nat := [0,1,2,3,4,5]
def m27_E : List (Nat × Nat × Nat) := [(0,4,5),(1,16,18),(2,1,5),(3,1,9),(4,2,18),(5,1,33)]
theorem m27_B : baseOK m27_T m27_R m27_E = true := rfl
def m27_Z : List SliceD := [(0xcccccccccccccccccccccccccccccccc,6,[4,0,2,3,5])]
theorem m27_Y : ∀ s ∈ m27_Z, SliceN false m27_R m27_T s := by
  unfold m27_Z
  simp only [List.forall_mem_cons]
  exact ⟨mkSlice (w:=2) m27_B m17_B m17_L rfl,by simp⟩
def m27_C : RTree (Nat × List (Nat × Nat × Nat)) := (RL (0,[]))
def m27_t : Tabs := (1,0,m27_C.map (mkCut false m27_Z),RE,RE)
theorem m27_W : TabsP false m27_R m27_T m27_t := ⟨cutsGoodT m27_Y (rfl),RTree.allB_ok (rfl),RTree.allB_ok (rfl)⟩
noncomputable def m27_D5 : BTree StP := BL []
theorem m27_I5 : LevelNT false m27_T 5 m27_D5 := levelEmpty
noncomputable def m27_G6x0:=[([w6,w5,w1,w0,w2,w3],[1])]
noncomputable def m27_D6:=(BL m27_G6x0)
set_option maxHeartbeats 0 in theorem m27_C6x0 : K false m27_T m27_t 5 m27_D5 m27_G6x0 = true := rfl
theorem m27_I6 : LevelNT false m27_T 6 m27_D6 := (LL m27_B m27_W m27_I5 m27_C6x0)
theorem m27_L : LowN false m27_R m27_T 7 := lowSearchT m27_B m27_I6 47 (rfl)
def mtop_T : Nat := 0xffffffeaffc0c0c0fff0000000000000
def mtop_R : List Nat := [0,1,2,3,4,5,6]
def mtop_E : List (Nat × Nat × Nat) := [(0,96,97),(1,68,70),(2,48,52),(3,48,56),(4,36,52),(5,20,52),(6,6,70)]
theorem mtop_B : baseOK mtop_T mtop_R mtop_E = true := rfl
def mtop_Z : List SliceD := [(0x55555555555555555555555555555555,10,[6,4,5,2,1,3]),(0xcccccccccccccccccccccccccccccccc,10,[6,5,4,2,3,0]),(0x33333333333333333333333333333333,9,[5,4,6,3,0,2]),(0xc0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c,8,[5,6,3,4,0]),(0xaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa,9,[6,5,4,2,1,3]),(0x3030303030303030303030303030303,8,[5,6,3,4,0]),(0xffffffff00000000ffffffff00000000,8,[6,4,3,2,0,1]),(0x55550000555500005555000055550000,7,[5,6,3,2,1]),(0xaaaa0000aaaa0000aaaa0000aaaa0000,7,[5,6,3,2,1]),(0xf0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0,8,[6,5,4,1,3,0]),(0xff00ff00ff00ff00ff00ff00ff00ff,8,[6,5,2,4,1,0]),(0x55005500550055005500550055005500,6,[6,4,5,1,2]),(0xffffffffffffffff0000000000000000,7,[5,1,3,4,2,0]),(0x30303030303030303030303030303030,7,[5,4,6,3,0]),(0xcccccccccccccccc0000000000000000,6,[2,5,3,4,0]),(0xf0f0f0f0f0f0f0f00000000000000000,6,[1,5,3,4,0]),(0xcc00cc00cc00cc00cc00cc00cc00cc,7,[6,2,5,4,0]),(0xaa00aa00aa00aa00aa00aa00aa00aa,6,[5,6,2,1,4]),(0x2000200020002000200020002000200,4,[4,5,6]),(0x550000005500000055000000550000,5,[5,2,6,1]),(0x550055000000000055005500000000,5,[4,2,6,1]),(0x550055005500550055005500550055,6,[2,6,4,5,1]),(0xff00ff0000000000ff00ff00000000,6,[6,4,2,0,1]),(0x1000100010001000100010001000100,4,[4,5,6]),(0xa000a000a000a000a000a000a000a000,5,[6,4,5,1])]
theorem mtop_Y : ∀ s ∈ mtop_Z, SliceN false mtop_R mtop_T s := by
  unfold mtop_Z
  simp only [List.forall_mem_cons]
  exact ⟨mkSlice (w:=0) mtop_B m14_B m14_L rfl,mkSlice (w:=2) mtop_B m19_B m19_L rfl,mkSlice (w:=0) mtop_B m20_B m20_L rfl,mkSlice (w:=2) mtop_B m3_B m3_L rfl,mkSlice (w:=1) mtop_B m23_B m23_L rfl,mkSlice (w:=0) mtop_B m3_B m3_L rfl,mkSlice (w:=32) mtop_B m24_B m24_L rfl,mkSlice (w:=16) mtop_B m10_B m10_L rfl,mkSlice (w:=17) mtop_B m10_B m10_L rfl,mkSlice (w:=4) mtop_B m25_B m25_L rfl,mkSlice (w:=0) mtop_B m26_B m26_L rfl,mkSlice (w:=8) mtop_B m7_B m7_L rfl,mkSlice (w:=64) mtop_B m27_B m27_L rfl,mkSlice (w:=4) mtop_B m16_B m16_L rfl,mkSlice (w:=66) mtop_B m17_B m17_L rfl,mkSlice (w:=68) mtop_B m17_B m17_L rfl,mkSlice (w:=2) mtop_B m16_B m16_L rfl,mkSlice (w:=1) mtop_B m22_B m22_L rfl,mkSlice (w:=9) mtop_B m1_B m1_L rfl,mkSlice (w:=16) mtop_B m9_B m9_L rfl,mkSlice (w:=32) mtop_B m9_B m9_L rfl,mkSlice (w:=0) mtop_B m11_B m11_L rfl,mkSlice (w:=32) mtop_B m21_B m21_L rfl,mkSlice (w:=8) mtop_B m1_B m1_L rfl,mkSlice (w:=13) mtop_B m6_B m6_L rfl,by simp⟩
def mtop_C : RTree (Nat × List (Nat × Nat × Nat)) := (RN (RN (RN (RN (RN (RN (RN (RN (RL (24,[])) (RL (0,[(1,3,5),(0,0,6)]))) (RN (RL (3,[(0,0,2)])) (RL (0,[(1,3,5),(0,0,5)])))) (RN (RN (RL (17,[])) (RL (0,[(0,2,5),(1,0,6)]))) (RL (1,[(1,1,4),(0,2,6),(1,5,7)])))) (RN (RN (RN (RL (10,[])) (RL (1,[(0,1,2),(0,0,6),(1,5,7)]))) (RN (RL (2,[(1,1,4)])) (RL (8,[(0,3,4),(1,2,5)])))) (RN (RN (RL (4,[(0,0,4)])) (RL (1,[(1,2,5),(0,1,2)]))) (RL (3,[(1,0,1),(0,2,5)]))))) (RN (RN (RN (RN (RL (8,[])) (RL (0,[(1,2,3),(0,1,6)]))) (RN (RL (0,[(0,1,2),(0,0,6),(1,3,7)])) (RL (0,[(0,0,4),(0,2,5)])))) (RN (RN (RL (3,[(1,3,4),(0,1,5)])) (RL (0,[(0,3,4),(1,3,5),(0,2,7)]))) (RL (4,[(0,1,5)])))) (RN (RN (RN (RL (6,[(0,3,5)])) (RL (0,[(0,2,5)]))) (RL (5,[(1,2,4)]))) (RN (RN (RL (2,[(1,1,4),(0,0,6)])) (RL (2,[(1,3,4),(1,2,5),(0,2,6)]))) (RL (1,[(1,2,5),(0,1,6),(0,0,7),(1,4,8)])))))) (RN (RN (RN (RN (RN (RL (7,[])) (RL (0,[(0,1,5),(1,3,6)]))) (RN (RL (3,[(1,2,4),(0,1,5)])) (RL (0,[(0,0,4),(0,1,2),(1,6,7)])))) (RN (RN (RL (3,[(1,2,4)])) (RL (0,[(0,3,4),(1,0,3),(0,2,7)]))) (RL (3,[(1,0,1)])))) (RN (RN (RN (RL (1,[])) (RL (1,[(0,1,2),(0,0,2)]))) (RN (RL (0,[(1,0,5),(0,1,2),(0,2,6)])) (RL (0,[(0,3,4),(0,2,5),(1,6,7)])))) (RN (RN (RL (0,[(1,0,5),(0,6,1)])) (RL (2,[(1,1,4),(1,3,5)]))) (RL (1,[(0,1,2),(0,0,6),(1,3,7)]))))) (RN (RN (RN (RN (RL (6,[])) (RL (0,[(1,0,3),(0,1,6)]))) (RN (RL (0,[(0,1,2),(0,0,6),(1,5,7)])) (RL (0,[(0,3,4),(0,0,2),(1,3,7)])))) (RN (RN (RL (2,[(0,1,2)])) (RL (2,[(1,3,5),(0,2,3)]))) (RL (4,[(0,3,4),(0,2,5)])))) (RN (RN (RN (RL (0,[(0,1,2),(0,0,6)])) (RL (0,[(0,0,5)]))) (RL (1,[(1,1,4),(0,2,6)]))) (RN (RN (RL (2,[(1,0,1)])) (RL (0,[(0,0,4),(0,1,5),(1,6,7)]))) (RL (4,[(0,0,5)]))))))) (RN (RN (RN (RN (RN (RN (RL (23,[])) (RL (0,[(1,0,2),(0,5,6)]))) (RN (RL (5,[])) (RL (0,[(0,0,4),(0,0,2)])))) (RN (RN (RL (0,[])) (RL (1,[(1,2,5),(0,1,6)]))) (RL (2,[(1,3,4),(0,1,3)])))) (RN (RN (RN (RL (7,[(0,1,4)])) (RL (1,[(0,1,2)]))) (RN (RL (0,[(1,0,2),(0,6,1)])) (RL (0,[(0,3,4),(0,1,2)])))) (RN (RN (RL (3,[(1,2,4),(0,2,3)])) (RL (2,[(1,1,4),(1,2,5),(0,6,7)]))) (RL (1,[(0,1,2),(0,0,6),(1,4,7)]))))) (RN (RN (RN (RN (RL (14,[])) (RL (0,[(1,0,3),(0,1,2)]))) (RN (RL (2,[(1,0,1),(0,2,6)])) (RL (0,[(0,0,4),(0,1,5)])))) (RN (RN (RL (11,[(0,3,4)])) (RL (9,[(0,0,4)]))) (RL (3,[(1,1,3),(0,2,5)])))) (RN (RN (RN (RL (21,[])) (RL (3,[(1,0,3)]))) (RL (5,[(1,3,4)]))) (RN (RN (RL (0,[(0,1,2),(0,0,2)])) (RL (9,[(1,4,5)]))) (RL (1,[(0,1,2),(0,0,1)])))))) (RN (RN (RN (RN (RN (RL (22,[])) (RL (0,[(1,3,5),(0,1,2)]))) (RN (RL (3,[(1,0,1),(0,3,5)])) (RL (0,[(0,0,4),(0,0,5)])))) (RN (RN (RL (13,[(1,1,4)])) (RL (0,[(0,3,4),(1,0,3),(0,1,2)]))) (RL (5,[(1,2,4),(0,0,5)])))) (RN (RN (RN (RL (6,[(0,0,5)])) (RL (0,[(1,0,5),(0,1,2)]))) (RL (1,[(1,4,5),(1,1,4),(0,2,7)]))) (RN (RN (RL (0,[(0,0,4)])) (RL (1,[(1,4,5),(0,1,6)]))) (RL (1,[(1,2,5),(0,1,6),(0,0,7)]))))) (RN (RN (RN (RN (RL (3,[])) (RL (0,[(1,0,5)]))) (RN (RL (0,[(0,1,2),(1,0,6)])) (RL (2,[(1,1,2)])))) (RN (RN (RL (2,[(1,1,4),(0,2,6)])) (RL (1,[(1,2,5),(0,1,6),(1,4,7)]))) (RL (4,[(0,3,4),(0,2,5),(1,6,7)])))) (RN (RN (RN (RL (3,[(1,3,4),(0,0,5)])) (RL (3,[(1,0,3),(0,1,5)]))) (RL (2,[(0,2,3)]))) (RN (RN (RL (0,[(0,3,4),(1,0,3)])) (RL (0,[(1,3,5),(0,1,6),(0,1,2)]))) (RL (1,[(0,1,2),(1,5,6)])))))))) (RN (RN (RN (RN (RN (RN (RN (RL (19,[])) (RL (0,[(1,0,2)]))) (RN (RL (2,[(1,3,4),(0,0,6)])) (RL (0,[(1,3,5)])))) (RN (RN (RL (8,[(0,1,4)])) (RL (0,[(0,2,5),(1,3,6)]))) (RL (1,[(1,4,5),(0,2,4),(0,1,2)])))) (RN (RN (RN (RL (6,[(1,1,4)])) (RL (1,[(0,1,2),(1,4,6)]))) (RN (RL (5,[(1,2,4),(0,1,5)])) (RL (0,[(0,3,4),(0,1,2),(1,6,7)])))) (RN (RN (RL (7,[(0,3,4),(1,2,5)])) (RL (1,[(1,2,5),(0,1,4),(0,1,6)]))) (RL (2,[(0,0,3)]))))) (RN (RN (RN (RN (RL (16,[])) (RL (0,[(1,0,3)]))) (RN (RL (3,[(1,1,3),(0,0,5)])) (RL (0,[(1,3,5),(0,2,6),(0,1,2)])))) (RN (RN (RL (3,[(0,1,3)])) (RL (0,[(0,3,4),(1,3,5),(0,1,7)]))) (RL (3,[(1,1,3)])))) (RN (RN (RN (RL (4,[(0,0,1)])) (RL (0,[(0,0,5),(1,0,5)]))) (RL (3,[(1,3,4),(0,2,3)]))) (RN (RN (RL (0,[(0,3,4)])) (RL (4,[(0,3,4),(1,0,3)]))) (RL (1,[(1,2,5),(0,1,6),(0,0,1)])))))) (RN (RN (RN (RN (RN (RL (15,[])) (RL (1,[(1,2,4),(0,1,6)]))) (RN (RL (0,[(0,1,2)])) (RL (0,[(0,0,4),(0,1,2)])))) (RN (RN (RL (3,[(0,0,1)])) (RL (0,[(0,3,4),(1,0,3),(0,1,7)]))) (RL (1,[(0,2,4),(0,1,2)])))) (RN (RN (RN (RL (7,[(0,3,4)])) (RL (1,[(1,1,2)]))) (RN (RL (2,[(1,0,1),(0,6,3)])) (RL (0,[(0,3,4),(0,2,5)])))) (RN (RN (RL (10,[(0,2,4)])) (RL (1,[(1,4,5),(0,1,6),(0,1,2)]))) (RL (1,[(0,1,2),(0,0,6)]))))) (RN (RN (RN (RN (RL (9,[])) (RL (0,[(0,0,2),(1,3,6)]))) (RN (RL (3,[(0,2,3)])) (RL (0,[(0,3,4),(0,0,2)])))) (RN (RN (RL (4,[(0,3,4)])) (RL (0,[(0,3,4),(1,3,5)]))) (RL (1,[(0,0,2),(1,5,6)])))) (RN (RN (RN (RL (8,[(0,3,4)])) (RL (0,[(1,2,5),(0,0,6)]))) (RL (3,[(0,1,2)]))) (RN (RN (RL (1,[(1,4,5),(0,1,2),(0,0,1)])) (RL (0,[(1,3,5),(0,2,6)]))) (RL (2,[(0,1,3)]))))))) (RN (RN (RN (RN (RN (RN (RL (20,[])) (RL (0,[(0,1,5),(1,0,6)]))) (RN (RL (0,[(1,0,5),(0,6,2)])) (RL (0,[(0,0,4),(0,0,1)])))) (RN (RN (RL (4,[(1,0,1),(0,2,6)])) (RL (0,[(0,3,4),(0,1,5)]))) (RL (6,[(0,3,5),(1,2,6)])))) (RN (RN (RN (RL (12,[])) (RL (1,[(0,1,2),(1,5,6),(0,0,7)]))) (RN (RL (1,[(1,4,5),(0,1,2)])) (RL (0,[(0,3,4),(0,0,5)])))) (RN (RN (RL (3,[(0,0,3)])) (RL (2,[(1,1,4),(1,3,5),(0,1,7)]))) (RL (1,[(1,2,5),(1,1,4),(0,2,7)]))))) (RN (RN (RN (RN (RL (11,[])) (RL (0,[(1,0,3),(0,2,6)]))) (RN (RL (2,[(1,3,4)])) (RL (2,[(1,0,2)])))) (RN (RN (RL (3,[(1,2,4),(0,0,5)])) (RL (0,[(0,3,4),(1,3,5),(0,0,5)]))) (RL (2,[(1,1,2),(0,0,6)])))) (RN (RN (RN (RL (2,[])) (RL (3,[(1,0,3),(0,2,5)]))) (RL (2,[(1,3,4),(0,2,6)]))) (RN (RN (RL (12,[(0,1,4)])) (RL (2,[(1,3,4),(1,3,5)]))) (RL (0,[(1,0,3),(0,1,2),(0,2,6)])))))) (RN (RN (RN (RN (RN (RL (18,[])) (RL (0,[(1,2,3)]))) (RN (RL (0,[(0,0,1)])) (RL (0,[(0,0,4),(0,2,5),(1,6,7)])))) (RN (RN (RL (0,[(0,0,2)])) (RL (0,[(0,3,4),(1,3,5),(0,1,2)]))) (RL (4,[(0,0,4),(0,2,5)])))) (RN (RN (RN (RL (13,[])) (RL (0,[(1,0,5),(0,4,6)]))) (RL (10,[(0,0,4)]))) (RN (RN (RL (2,[(0,0,1)])) (RL (1,[(1,4,5),(0,2,4),(0,1,6),(0,1,2)]))) (RL (1,[(1,2,5),(0,1,6),(0,0,7),(1,3,8)]))))) (RN (RN (RN (RN (RL (4,[])) (RL (0,[(0,1,2),(0,0,1)]))) (RN (RL (4,[(1,0,1)])) (RL (0,[(0,3,4),(0,0,1)])))) (RN (RN (RL (2,[(0,0,2)])) (RL (0,[(0,3,4),(0,1,5),(1,6,7)]))) (RL (2,[(1,0,2),(0,1,6)])))) (RN (RN (RN (RL (3,[(1,3,4)])) (RL (0,[(1,2,5)]))) (RL (0,[(1,2,5),(0,1,6)]))) (RN (RN (RL (3,[(0,2,3),(0,0,3)])) (RL (0,[(1,3,5),(0,1,6)]))) (RL (0,[(0,1,5)])))))))))
def mtop_t : Tabs := (214,79,mtop_C.map (mkCut false mtop_Z),(RN (RN (RN (RN (RN (RN (RN (RL (52,49)) (RL (104,74))) (RL (97,81))) (RN (RL (112,48)) (RL (56,41)))) (RN (RN (RN (RL (70,100)) (RL (70,46))) (RL (52,39))) (RN (RL (97,100)) (RL (97,49))))) (RN (RN (RN (RN (RL (70,6)) (RL (52,29))) (RL (88,83))) (RN (RL (97,37)) (RL (112,98)))) (RN (RN (RN (RL (88,72)) (RL (52,23))) (RL (52,45))) (RN (RL (70,98)) (RL (97,41)))))) (RN (RN (RN (RN (RN (RL (56,49)) (RL (97,40))) (RL (104,40))) (RN (RL (88,73)) (RL (70,22)))) (RN (RN (RN (RL (104,100)) (RL (70,77))) (RL (97,85))) (RN (RL (70,68)) (RL (97,48))))) (RN (RN (RN (RN (RL (52,22)) (RL (104,44))) (RL (97,72))) (RN (RL (97,98)) (RL (88,77)))) (RN (RN (RN (RL (52,38)) (RL (52,30))) (RL (56,30))) (RN (RL (52,100)) (RL (70,47))))))) (RN (RN (RN (RN (RN (RN (RL (88,85)) (RL (70,30))) (RL (88,76))) (RN (RL (104,72)) (RL (104,98)))) (RN (RN (RN (RL (70,74)) (RL (97,67))) (RL (88,28))) (RN (RL (112,80)) (RL (56,50))))) (RN (RN (RN (RN (RL (88,24)) (RL (88,25))) (RL (52,28))) (RN (RL (56,24)) (RL (56,47)))) (RN (RN (RN (RL (70,84)) (RL (52,46))) (RL (52,50))) (RN (RL (56,40)) (RL (104,76)))))) (RN (RN (RN (RN (RN (RL (70,76)) (RL (56,39))) (RL (52,84))) (RN (RL (70,69)) (RL (52,24)))) (RN (RN (RN (RL (52,37)) (RL (56,23))) (RL (52,85))) (RN (RL (70,38)) (RL (97,73))))) (RN (RN (RN (RN (RL (97,96)) (RL (112,82))) (RL (70,82))) (RN (RL (112,96)) (RL (70,75)))) (RN (RN (RL (97,65)) (RL (88,74))) (RN (RL (70,14)) (RL (88,75)))))))),(RN (RN (RN (RN (RN (RN (RN (RN (RL (56,85,49,88,24,52)) (RL (56,96,48,104,40,112))) (RL (52,98,48,70,20,97))) (RN (RL (56,81,48,88,24,97)) (RL (88,44,72,56,24,104)))) (RN (RN (RL (52,73,37,88,20,97)) (RL (56,85,48,88,25,52))) (RN (RL (104,48,96,56,40,112)) (RL (56,65,49,70,22,97))))) (RN (RN (RN (RL (112,38,96,52,48,70)) (RL (56,80,49,88,30,112))) (RN (RL (97,24,96,56,37,88)) (RL (97,22,84,52,33,70)))) (RN (RN (RL (52,67,48,70,28,97)) (RL (88,49,80,56,24,112))) (RN (RL (52,82,48,70,84,112)) (RL (52,98,48,70,22,112)))))) (RN (RN (RN (RN (RN (RL (97,22,65,52,33,70)) (RL (52,66,48,70,68,112))) (RL (112,37,100,52,48,97))) (RN (RL (52,72,100,88,28,104)) (RL (104,48,96,56,72,112)))) (RN (RN (RL (56,80,48,88,24,112)) (RL (56,72,48,104,37,88))) (RN (RL (88,48,72,56,24,104)) (RL (52,74,48,70,38,88))))) (RN (RN (RN (RL (104,84,96,88,72,97)) (RL (104,84,96,88,72,52))) (RN (RL (97,24,65,56,33,88)) (RL (52,98,48,70,84,97)))) (RN (RN (RL (52,75,48,70,37,88)) (RL (104,85,96,88,76,97))) (RN (RL (97,22,65,52,39,70)) (RL (56,73,41,88,24,97))))))) (RN (RN (RN (RN (RN (RN (RL (104,85,96,88,72,97)) (RL (56,96,48,104,44,52))) (RL (52,72,48,104,37,88))) (RN (RL (52,82,48,70,20,112)) (RL (56,64,33,88,24,97)))) (RN (RN (RL (112,72,96,88,80,97)) (RL (88,39,77,52,24,70))) (RN (RL (56,80,49,88,30,52)) (RL (88,100,80,104,72,112))))) (RN (RN (RN (RL (56,100,48,104,40,52)) (RL (88,49,81,56,72,52))) (RN (RL (56,100,48,104,24,52)) (RL (56,84,49,70,23,52)))) (RN (RN (RL (104,22,72,52,40,70)) (RL (52,72,33,88,22,104))) (RN (RL (52,74,48,70,28,97)) (RL (112,37,96,52,49,70)))))) (RN (RN (RN (RN (RN (RL (88,38,72,52,24,70)) (RL (104,48,72,52,40,112))) (RL (88,33,80,56,28,97))) (RN (RL (104,84,100,88,72,97)) (RL (112,37,96,52,49,97)))) (RN (RN (RL (88,39,73,52,24,70)) (RL (88,41,72,56,24,104))) (RN (RL (104,81,100,88,76,97)) (RL (88,37,72,52,22,70))))) (RN (RN (RN (RL (97,22,65,52,37,70)) (RL (97,22,81,52,37,70))) (RN (RL (88,37,72,52,28,97)) (RL (70,48,66,52,6,112)))) (RN (RN (RL (52,72,37,88,84,97)) (RL (112,46,96,56,48,70))) (RN (RL (88,48,72,52,24,112)) (RL (88,40,72,56,24,97)))))))) (RN (RN (RN (RN (RN (RN (RN (RL (112,22,80,52,48,70)) (RL (112,44,96,52,48,104))) (RL (112,72,98,88,82,97))) (RN (RL (88,96,80,104,72,112)) (RL (104,48,96,56,72,52)))) (RN (RN (RL (52,98,48,70,36,112)) (RL (70,49,68,56,6,97))) (RN (RL (52,72,44,88,84,104)) (RL (104,84,96,88,72,112))))) (RN (RN (RN (RL (52,67,48,70,85,97)) (RL (97,24,81,56,41,88))) (RN (RL (56,69,49,88,24,52)) (RL (88,37,76,52,24,97)))) (RN (RN (RL (52,74,48,70,37,88)) (RL (52,72,38,88,22,97))) (RN (RL (112,24,80,52,48,88)) (RL (97,24,65,56,33,70)))))) (RN (RN (RN (RN (RN (RL (88,49,80,56,28,97)) (RL (88,100,84,104,72,52))) (RL (56,72,40,88,24,97))) (RN (RL (56,96,49,70,39,52)) (RL (97,22,85,52,33,70)))) (RN (RN (RL (104,48,96,56,40,97)) (RL (56,72,46,88,30,104))) (RN (RL (97,28,65,52,37,88)) (RL (56,96,48,104,44,112))))) (RN (RN (RN (RL (112,37,96,52,48,97)) (RL (104,22,72,52,44,70))) (RN (RL (52,72,36,88,20,97)) (RL (56,81,49,88,24,97)))) (RN (RN (RL (88,49,81,56,24,97)) (RL (70,48,66,52,28,112))) (RN (RL (56,80,49,88,40,112)) (RL (56,80,49,88,40,52))))))) (RN (RN (RN (RN (RN (RN (RL (70,49,66,52,6,97)) (RL (56,96,49,70,39,112))) (RL (52,98,48,70,6,112))) (RN (RL (52,72,37,88,22,104)) (RL (112,73,98,88,82,97)))) (RN (RN (RL (88,100,80,104,73,52)) (RL (88,49,81,56,28,97))) (RN (RL (52,74,48,70,76,56)) (RL (56,84,49,88,25,52))))) (RN (RN (RN (RL (52,98,48,70,100,112)) (RL (88,48,81,56,72,112))) (RN (RL (88,37,72,52,24,70)) (RL (56,68,49,70,7,52)))) (RN (RN (RL (56,81,49,88,24,52)) (RL (52,69,100,70,28,97))) (RN (RL (56,65,33,88,24,97)) (RL (88,41,72,56,24,97)))))) (RN (RN (RN (RN (RL (88,37,72,52,24,97)) (RL (104,48,96,56,41,97))) (RN (RL (56,85,49,88,28,52)) (RL (97,22,80,52,33,70)))) (RN (RN (RL (104,85,100,88,72,97)) (RL (88,37,72,52,28,70))) (RN (RL (88,37,73,52,24,97)) (RL (52,72,36,88,28,97))))) (RN (RN (RN (RL (52,67,48,70,20,97)) (RL (56,76,48,88,24,52))) (RN (RL (88,49,65,56,24,97)) (RL (70,48,68,56,6,97)))) (RN (RN (RL (88,39,72,52,24,70)) (RL (70,48,66,52,44,112))) (RN (RL (52,74,48,70,44,88)) (RL (97,22,69,52,37,70))))))))))
theorem mtop_W : TabsP false mtop_R mtop_T mtop_t := ⟨cutsGoodT mtop_Y (rfl),RTree.allB_ok (rfl),RTree.allB_ok (rfl)⟩
noncomputable def mtop_D3 : BTree StP := BL []
theorem mtop_I3 : LevelNT false mtop_T 3 mtop_D3 := levelEmpty
noncomputable def mtop_G4x0:=[([w7,w10,w8,w58,w4],[20,15,6,1,9,52,5,2,24]),([w7,w23,w71,w3,w4],[4,17,13,8,5,9,1,81,80])]
noncomputable def mtop_D4:=(BL mtop_G4x0)
set_option maxHeartbeats 0 in theorem mtop_C4x0 : K false mtop_T mtop_t 3 mtop_D3 mtop_G4x0 = true := rfl
theorem mtop_I4 : LevelNT false mtop_T 4 mtop_D4 := (LL mtop_B mtop_W mtop_I3 mtop_C4x0)
noncomputable def mtop_G5x0:=[([w7,w22,w2,w71,w3,w4],[39,5,2,17,12,8,4,81,83,0]),([w7,w11,w19,w8,w4,w16],[15,3,8,2,27,344,21,24,331,392]),([w5,w1,w10,w8,w58,w4],[20,15,2,6,5,25,24,9,12,84,0]),([w0,w2,w255,w3,w4],[28,11,13,7,1,18,15,6,27,3,91,412]),([w0,w30,w2,w68,w4],[28,2,47,13,15,18,6,11,360,1,82,86,80]),([w5,w1,w23,w71,w3,w4],[14,23,17,29,13,5,9,81,93,83,0]),([w7,w17,w23,w15,w3,w4],[4,17,13,1,2,5,9,11,81,384,0]),([w0,w23,w68,w3,w4],[1,2,18,5,13,7,27,6,11,82,17,384]),([w5,w1,w11,w8,w95,w4],[37,15,23,5,1,27,6,2,82,25,31,335]),([w7,w11,w10,w8,w24,w4],[20,15,6,16,3,9,12,1,5,24,331,0]),([w6,w0,w29,w8,w24,w4],[20,12,1,21,11,5,15,9,16,24,331]),([w1,w19,w29,w8,w4],[1,12,25,3,5,27,24,17,295,299,331]),([w6,w7,w0,w8,w58,w4],[20,12,1,6,8,13,5,4,15,9,52,24,0]),([w7,w10,w2,w3,w58,w4],[9,28,15,6,52,1,20,12,2,122,0]),([w1,w11,w60,w8,w4],[1,2,5,24,3,15,6,27,295,299,344,314])]
noncomputable def mtop_D5:=(BL mtop_G5x0)
set_option maxHeartbeats 0 in theorem mtop_C5x0 : K false mtop_T mtop_t 4 mtop_D4 mtop_G5x0 = true := rfl
theorem mtop_I5 : LevelNT false mtop_T 5 mtop_D5 := (LL mtop_B mtop_W mtop_I4 mtop_C5x0)
noncomputable def mtop_G6x0:=[([w7,w11,w10,w39,w3,w4],[20,15,7,21,68,2,8,5,16,298,24,9,1,321,364,353]),([w0,w60,w22,w2,w3,w4],[15,52,8,6,1,2,295,26,13,337,5,24,91,351]),([w1,w0,w66,w2,w15,w4],[2,7,13,5,1,27,12,6,8,301,308,81,82,80]),([w5,w1,w17,w23,w15,w3,w4],[4,23,3,2,5,17,13,80,14,9,11,87,0]),([w5,w1,w11,w10,w8,w24,w4],[20,15,29,6,16,3,37,9,2,25,24,5,80,83,0]),([w13,w1,w11,w19,w8,w4],[1,53,37,23,21,27,3,12,10,6,307,2,299,314]),([w5,w1,w11,w2,w95,w3,w4],[28,1,37,15,23,7,6,80,38,82,294,0]),([w6,w124,w2,w3,w4,w16],[68,76,27,1,3,8,5,16,21,24,406,331,308]),([w10,w29,w2,w3,w4,w16],[20,68,76,8,1,21,5,3,16,24,7,308,331]),([w7,w17,w30,w2,w12,w3,w4],[14,28,11,2,17,1,19,8,4,26,83,360]),([w0,w22,w2,w68,w3,w4],[15,8,18,6,2,1,320,13,337,5,329,91,0]),([w5,w1,w11,w19,w8,w4,w16],[37,23,15,3,27,21,24,2,25,295,392,0])]
noncomputable def mtop_G6x1:=[([w7,w0,w10,w8,w2,w24,w4],[4,6,39,47,1,5,2,8,14,9,13,312,0]),([w6,w7,w0,w2,w3,w154,w4],[14,2,7,8,5,6,24,43,20,4,52,316,89,139]),([w6,w7,w0,w2,w3,w58,w4],[9,54,6,8,52,28,20,12,82,4,89,93,0]),([w7,w17,w23,w12,w3,w4],[4,7,17,11,19,295,18,5,9,1,2,81,310,0]),([w1,w0,w29,w8,w32,w3,w4],[11,5,1,16,4,17,87,8,18,88,83,405]),([w7,w0,w23,w21,w3,w4],[15,20,7,2,19,35,8,51,11,26,310,9,81,80,82,300]),([w1,w0,w29,w2,w15,w3,w4],[11,54,17,5,1,18,8,80,82,83,295]),([w1,w11,w0,w32,w50,w3,w4],[10,17,34,11,16,6,1,87,19,8,18,315,341]),([w7,w17,w22,w2,w15,w3,w4],[4,17,12,2,5,8,11,329,360,81,83,0]),([w7,w0,w23,w2,w15,w3,w4],[9,6,1,2,18,8,5,11,81,80,320,295])]
noncomputable def mtop_G6x2:=[([w7,w0,w30,w2,w15,w4],[14,41,6,18,2,8,1,13,5,301,11,80,360,83,82,0]),([w1,w11,w60,w2,w3,w4],[1,7,5,2,24,3,6,8,26,15,295,302,344,314,0]),([w5,w1,w11,w8,w63,w3,w4],[20,1,6,16,15,5,37,9,2,82,25,31,336,0]),([w5,w1,w11,w8,w146,w3,w4],[20,1,6,16,15,5,37,9,2,82,25,31,336,0]),([w7,w1,w11,w19,w8,w4],[15,2,5,8,1,3,299,24,6,295,27,12,0]),([w1,w0,w29,w8,w12,w3,w4],[11,5,1,16,4,17,82,8,18,129,83]),([w1,w11,w0,w12,w50,w3,w4],[10,17,55,11,16,1,35,82,8,18,6,315,299]),([w7,w0,w19,w8,w2,w4,w16],[4,7,3,8,21,2,13,344,14,26,334,419,0]),([w1,w10,w29,w8,w3,w4],[1,25,5,3,27,24,16,12,17,302,425,405,401,0]),([w7,w1,w0,w2,w147,w3,w4],[4,17,2,5,1,13,16,14,9,302,3,94,129]),([w5,w1,w148,w3,w33,w4],[23,4,1,2,5,22,6,15,83,294,13,300]),([w7,w1,w0,w2,w71,w3,w4],[4,17,39,12,32,1,8,13,80,81,83,0]),([w6,w0,w23,w49,w3,w4],[2,1,5,16,47,8,27,13,6,356,298,80,301]),([w6,w0,w2,w250,w3,w4],[3,41,16,1,6,8,7,27,13,300,5,2,298,91]),([w1,w19,w29,w2,w3,w4],[1,12,3,27,6,25,26,295,17,24,5,7,302,331,0]),([w6,w7,w0,w2,w149,w3,w4],[14,21,2,12,16,26,5,20,8,4,9,11,31,80,89,139])]
noncomputable def mtop_G6x3:=[([w7,w0,w19,w2,w24,w4],[4,47,15,7,6,3,8,13,301,26,14,52,2,5,334]),([w5,w1,w0,w8,w32,w51,w4],[4,1,6,10,34,8,41,20,9,45,83,44,81,335]),([w5,w1,w0,w8,w2,w95,w4],[4,1,23,6,2,5,7,14,82,13,25,39,36,84,0]),([w7,w11,w10,w2,w24,w3,w4],[9,28,15,6,1,20,2,3,12,334,331,353,0]),([w5,w1,w19,w8,w2,w33,w4],[1,14,23,6,2,5,7,4,82,13,36,294,299]),([w6,w0,w29,w2,w24,w3,w4],[9,54,6,21,8,22,12,331,82,80,308,0]),([w1,w0,w60,w8,w2,w4],[1,2,5,26,13,3,6,27,7,295,366,299,84,0]),([w0,w60,w2,w3,w4,w16],[4,47,15,2,1,28,42,3,13,26,30,344,337,94]),([w7,w0,w26,w2,w24,w3,w4],[4,15,2,28,13,8,9,22,1,122,301]),([w1,w26,w29,w2,w3,w4],[20,15,7,1,16,25,17,5,3,24,295,302,129,406]),([w1,w0,w223,w2,w3,w4],[2,24,1,22,314,17,42,3,13,26,15,94,91,93,84,351]),([w1,w0,w224,w2,w3,w4],[2,7,24,5,1,314,3,26,6,13,302,93,91,84]),([w6,w7,w1,w0,w8,w51,w4],[12,11,5,34,8,24,1,20,4,15,9,6,22,335]),([w7,w11,w10,w8,w3,w4,w16],[20,15,21,1,2,3,5,9,12,8,24,331,353,0]),([w6,w0,w29,w8,w3,w4,w16],[20,54,1,11,21,5,16,18,9,24,331,0]),([w0,w2,w68,w3,w4,w16],[47,14,3,15,2,13,32,1,18,42,381,11,49,299,321,0])]
noncomputable def mtop_G6x4:=[([w5,w1,w10,w8,w51,w4],[1,20,15,2,6,24,305,10,335,9,12,83,361]),([w7,w0,w2,w135,w3,w4],[14,41,6,3,13,8,18,301,11,22,1,9,2,5,80,0]),([w5,w1,w22,w2,w71,w3,w4],[39,5,17,27,3,8,13,81,83,94,93,0]),([w5,w1,w10,w2,w3,w58,w4],[9,28,25,15,6,38,20,24,22,80,12,86,84,0]),([w7,w11,w19,w2,w3,w4,w16],[15,7,3,8,21,2,27,344,24,331,364,334,0]),([w7,w0,w23,w15,w3,w4],[41,9,6,2,18,8,5,13,325,11,80,81,82,301,334,0]),([w6,w5,w1,w0,w8,w58,w4],[20,25,6,10,12,34,5,4,15,9,22,24,84,0]),([w6,w1,w0,w29,w8,w9,w4],[1,20,12,11,5,24,43,8,18,15,9,401,307]),([w1,w0,w2,w253,w3,w4],[2,36,13,1,313,22,15,294,3,42,329,93,91,84,107]),([w1,w0,w2,w254,w3,w4],[2,15,28,1,22,13,294,3,6,300,93,91,107]),([w7,w0,w2,w15,w24,w4],[14,47,13,1,11,5,41,8,18,3,6,9,301,80]),([w6,w7,w11,w0,w8,w24,w4],[20,1,15,6,8,5,16,19,80,4,9,11,24,0]),([w5,w1,w0,w8,w12,w51,w4],[4,1,6,10,7,5,22,18,20,9,29,36,335,86])]
noncomputable def mtop_D6:=(BN (BN (BN (BL mtop_G6x0) (BL mtop_G6x1)) (BL mtop_G6x2)) (BN (BL mtop_G6x3) (BL mtop_G6x4)))
set_option maxHeartbeats 0 in theorem mtop_C6x0 : K false mtop_T mtop_t 5 mtop_D5 mtop_G6x0 = true := rfl
set_option maxHeartbeats 0 in theorem mtop_C6x1 : K false mtop_T mtop_t 5 mtop_D5 mtop_G6x1 = true := rfl
set_option maxHeartbeats 0 in theorem mtop_C6x2 : K false mtop_T mtop_t 5 mtop_D5 mtop_G6x2 = true := rfl
set_option maxHeartbeats 0 in theorem mtop_C6x3 : K false mtop_T mtop_t 5 mtop_D5 mtop_G6x3 = true := rfl
set_option maxHeartbeats 0 in theorem mtop_C6x4 : K false mtop_T mtop_t 5 mtop_D5 mtop_G6x4 = true := rfl
theorem mtop_I6 : LevelNT false mtop_T 6 mtop_D6 := (LN (LN (LN (LL mtop_B mtop_W mtop_I5 mtop_C6x0) (LL mtop_B mtop_W mtop_I5 mtop_C6x1)) (LL mtop_B mtop_W mtop_I5 mtop_C6x2)) (LN (LL mtop_B mtop_W mtop_I5 mtop_C6x3) (LL mtop_B mtop_W mtop_I5 mtop_C6x4)))
noncomputable def mtop_G7x0:=[([w5,w1,w11,w19,w8,w4],[83,46,15,263,2,25,24,6,10,3,27,299,5,17,84,426,0]),([w13,w1,w11,w0,w8,w12,w3,w4],[10,4,17,1,64,11,16,35,55,18,6,82,98,83,315,0]),([w13,w1,w0,w2,w105,w3,w4],[315,11,36,19,10,8,1,3,4,14,12,87,17,306,83]),([w5,w1,w0,w2,w135,w3,w4],[80,14,6,10,12,8,18,3,301,13,22,9,2,11,5,100,114,105,0]),([w5,w1,w0,w2,w238,w3,w4],[87,15,5,2,1,13,14,7,18,329,11,6,80,114,300,100,96]),([w5,w1,w0,w2,w12,w9,w3,w35],[14,29,6,2,11,1,59,36,9,4,83,19,313,402]),([w5,w1,w0,w2,w95,w3,w4],[82,28,15,1,319,14,7,13,6,80,84,96,100,91,0])]
noncomputable def mtop_G7x1:=[([w13,w1,w11,w10,w8,w3,w4],[1,307,53,21,37,9,10,3,17,12,2,16,6,341,311,88,0]),([w13,w1,w0,w10,w27,w3,w4],[307,1,13,36,4,21,2,15,17,16,14,312,9,3,324]),([w5,w1,w0,w2,w268,w3,w4],[81,9,1,21,7,2,33,15,10,397,3,4,5,297,100,328]),([w5,w1,w0,w2,w147,w3,w4],[81,4,46,5,17,2,13,16,83,303,3,44,94,0]),([w5,w1,w0,w23,w15,w3,w4],[87,5,2,12,13,14,23,18,80,9,17,11,6,325,91,334,0]),([w5,w1,w11,w0,w8,w21,w3,w4],[4,1,64,35,25,10,15,18,5,20,9,55,31,80,81,83,336,0]),([w5,w1,w0,w2,w246,w3,w4],[81,9,10,7,35,310,15,19,1,11,4,2,16,5,80,100,92]),([w5,w1,w25,w2,w15,w72,w4],[87,5,81,1,65,27,39,79,80,2,3,13,12,17,97,337,324]),([w5,w1,w0,w2,w269,w3,w4],[81,9,10,7,67,310,15,1,2,16,322,4,38,100,93]),([w5,w1,w0,w2,w71,w3,w4],[81,4,10,17,32,58,1,13,319,12,39,83,94,0]),([w7,w1,w11,w0,w8,w32,w3,w4],[4,6,1,8,18,41,5,34,11,87,16,19,17,109,83,315,0]),([w13,w1,w0,w27,w92,w3,w4],[315,11,36,10,17,4,35,1,3,14,8,18,12,306,83,87,324]),([w5,w1,w11,w0,w8,w104,w3,w4],[4,1,48,5,25,18,15,6,10,20,9,34,19,16,31,80,84,336,0]),([w7,w1,w11,w0,w2,w15,w3,w4],[6,27,1,18,8,5,80,11,295,81,83,82,320,417,334,0]),([w7,w1,w17,w0,w2,w15,w3,w4],[4,1,13,12,18,5,17,80,295,81,83,82,329,0]),([w6,w7,w0,w128,w2,w3,w4],[327,2,5,19,26,8,4,11,14,18,20,80,9,6,24,89,139,312,306]),([w6,w7,w11,w0,w39,w3,w4],[80,7,9,21,54,15,8,5,16,320,85,82,347,298,338,0]),([w6,w7,w0,w133,w2,w3,w4],[326,3,6,4,8,22,16,19,5,9,20,80,14,11,2,299,338,94,0]),([w6,w7,w0,w8,w39,w3,w4],[20,3,1,54,42,16,8,2,299,18,4,13,368,5,14,9,85,298])]
noncomputable def mtop_G7x2:=[([w6,w7,w17,w30,w2,w3,w4],[302,14,12,17,2,8,13,28,1,11,20,26,4,16,313,86,327,0]),([w6,w5,w1,w11,w0,w8,w24,w4],[20,25,6,10,15,16,5,19,80,48,4,9,34,29,11,24,84,0]),([w6,w7,w0,w8,w2,w24,w4],[296,1,11,19,5,47,8,3,4,9,18,20,14,6,80,85,391,336,0]),([w6,w13,w1,w17,w0,w8,w2,w9],[4,1,19,44,17,8,10,3,18,20,70,14,21,345,83,90,307]),([w6,w1,w0,w2,w50,w44,w3,w4],[10,19,21,33,3,6,27,1,18,82,8,80,323,346,342]),([w7,w0,w26,w2,w3,w4,w16],[4,15,7,3,2,13,28,8,339,321,9,30,22,264,0]),([w5,w1,w11,w10,w8,w3,w4,w16],[20,37,21,25,15,29,3,5,9,2,16,24,302,353,0]),([w7,w0,w30,w2,w12,w3,w4],[14,28,80,41,2,19,8,6,16,349,11,26,83,306,295,313,316,0]),([w7,w1,w25,w0,w2,w15,w4],[295,6,8,49,1,18,80,27,7,301,2,13,12,5,81,0]),([w7,w1,w0,w27,w12,w3,w4],[332,11,5,26,8,1,18,4,2,14,17,12,83,82,324,315]),([w7,w11,w10,w2,w3,w4,w16],[7,20,15,21,1,321,22,3,2,9,12,5,16,24,308,0]),([w5,w1,w0,w2,w15,w24,w4],[80,14,23,6,12,10,3,18,13,301,22,9,11,5,84,105,0]),([w5,w1,w0,w2,w15,w40,w4],[87,5,2,12,23,1,14,319,6,9,11,81,80,91]),([w6,w0,w29,w2,w3,w4,w16],[54,9,308,16,11,21,1,22,8,5,24,80,371,304,0])]
noncomputable def mtop_G7x3:=[([w6,w7,w0,w2,w3,w155,w4],[321,3,12,7,21,1,4,2,22,8,9,32,20,15,33,24,93,82,368]),([w6,w5,w1,w2,w69,w153,w4],[81,9,21,10,7,23,1,12,298,16,5,297,112,89,82,309]),([w5,w1,w0,w26,w2,w24,w3,w4],[9,15,2,28,13,8,22,80,20,83,301,0]),([w7,w0,w23,w12,w3,w4],[80,9,41,7,17,19,259,18,2,6,11,5,306,81,398,316,0]),([w7,w0,w2,w21,w3,w4,w16],[15,7,3,14,71,19,2,8,80,321,9,30,22,313]),([w6,w1,w11,w0,w8,w49,w3,w4],[1,5,8,18,19,11,41,34,4,16,17,6,379,342,88,177,86,341]),([w7,w0,w10,w30,w2,w3,w4],[9,28,122,15,13,2,8,26,1,6,312,14,16,302]),([w7,w1,w11,w19,w2,w3,w4],[295,6,9,1,26,3,15,2,8,7,299,24,5,12,0]),([w5,w1,w11,w10,w2,w24,w3,w4],[9,28,25,37,15,6,22,80,24,86,106,334,353,0]),([w7,w0,w2,w137,w3,w4],[80,14,7,21,41,19,1,258,2,16,42,3,9,11,306,22,93,321,0]),([w7,w0,w2,w21,w144,w3,w4],[15,7,11,14,19,80,25,321,3,9,2,30,22,26,120,313]),([w6,w7,w0,w30,w8,w2,w3,w4],[28,2,20,8,1,19,11,17,4,14,33,83,80,428,300,327]),([w7,w1,w0,w103,w2,w3,w4],[295,17,4,15,2,8,7,13,26,3,5,9,339,302,93]),([w6,w1,w11,w0,w8,w50,w3,w4],[1,8,18,6,53,27,10,19,34,342,16,346,88,143,86,341,0]),([w6,w1,w0,w28,w251,w3,w4],[82,1,21,16,11,22,6,318,8,3,53,48,27,87])]
noncomputable def mtop_G7x4:=[([w7,w0,w10,w8,w2,w3,w4,w16],[4,21,1,2,8,3,13,5,14,9,33,363,308,312,368,0]),([w13,w1,w0,w26,w14,w2,w3],[4,10,67,7,326,3,1,17,9,2,15,39,40,59,88,82,314,369]),([w5,w1,w19,w2,w3,w33,w4],[82,12,5,1,83,14,23,13,7,6,80,91,294,299,0]),([w5,w1,w25,w2,w72,w3,w4],[82,5,81,1,27,67,13,58,8,352,38,80,83]),([w5,w1,w120,w2,w72,w3,w4],[87,63,81,1,27,13,58,8,352,38,80,83]),([w5,w1,w212,w2,w21,w3,w4],[81,20,313,37,1,30,16,7,35,2,25,10,15,3,19]),([w5,w1,w56,w2,w21,w3,w4],[81,20,7,10,35,25,2,1,30,16,5,3,310,4,9,15,19,329]),([w1,w0,w66,w225,w2,w3,w4],[87,15,2,5,1,6,26,20,13,295,7,310,301]),([w7,w0,w22,w2,w15,w3,w4],[41,6,8,18,325,2,13,5,1,27,11,80,295,81,83,301,0]),([w13,w1,w56,w2,w12,w3,w4],[315,11,7,10,19,21,1,4,35,310,2,12,18,81,83]),([w5,w1,w0,w2,w21,w3,w35],[14,306,11,36,19,5,25,1,4,9,2,10,31,87,303,313]),([w6,w7,w77,w2,w3,w4,w16],[321,3,12,7,8,21,1,22,20,308,5,15,9,16,24,30,85,304,0]),([w5,w1,w0,w2,w104,w3,w35],[2,313,33,13,5,1,4,11,14,10,17,9,31,36,303,87,90,85])]
noncomputable def mtop_G7x5:=[([w5,w0,w61,w2,w15,w3,w4],[83,6,27,1,10,23,80,34,5,297,2,81,399,320,358]),([w5,w0,w62,w2,w15,w3,w4],[83,6,10,27,1,23,80,13,5,81,325,12,301]),([w5,w0,w230,w2,w15,w3,w4],[83,6,10,27,1,23,80,13,5,81,325,12,301]),([w5,w1,w0,w79,w2,w21,w3],[87,36,31,14,3,28,19,1,9,2,8,80,11,16,81,91,300]),([w6,w5,w1,w0,w8,w2,w51,w4],[20,1,44,6,8,10,5,22,16,294,4,7,14,9,29,83,0]),([w6,w5,w1,w0,w8,w91,w9,w4],[31,10,20,48,6,8,1,18,5,22,335,12,4,15,9,34,29,86]),([w1,w0,w60,w2,w3,w4],[123,15,2,5,38,17,1,3,13,27,295,6,26,366,337,91,84,420,299,302,0]),([w1,w0,w2,w68,w3,w4],[110,2,5,15,13,1,3,6,18,7,27,320,11,329,17,315,337,91,84,299,0]),([w7,w1,w0,w2,w105,w3,w4],[332,11,5,19,26,8,1,18,4,14,2,12,17,83,80]),([w6,w1,w0,w29,w8,w3,w4],[302,1,4,17,11,8,5,24,18,15,16,87,342,88,86,388,375,0]),([w7,w0,w19,w22,w2,w3,w4],[15,6,9,295,1,26,2,122,8,13,7,5,12,24,301,0]),([w13,w1,w11,w0,w2,w15,w3,w4],[10,23,45,6,18,1,27,17,82,80,81,83,319,399,334,309]),([w5,w1,w0,w2,w32,w9,w3,w35],[9,2,29,6,8,1,11,19,44,4,14,17,83,90,313,402]),([w5,w1,w11,w19,w2,w3,w4,w16],[27,37,15,21,7,23,3,24,26,12,295,80,364,334,0]),([w5,w1,w2,w15,w82,w3,w4],[87,63,1,2,13,12,14,200,156,11,6,3,294,324,80]),([w6,w7,w0,w23,w8,w3,w4],[296,1,2,18,5,8,4,13,9,11,20,356,6,24,80,81,0])]
noncomputable def mtop_G7x6:=[([w1,w0,w66,w2,w12,w3,w4],[295,6,26,1,27,2,5,19,8,12,38,349,84,310,91,83,0]),([w7,w1,w0,w27,w92,w3,w4],[332,11,5,26,8,1,18,4,2,14,17,12,83,87,324,315]),([w7,w1,w11,w10,w8,w3,w4],[302,6,20,1,24,3,16,15,2,5,341,9,12,335,0]),([w7,w1,w0,w10,w27,w3,w4],[4,15,17,2,302,1,13,8,5,26,3,14,9,312,16,324]),([w5,w1,w0,w19,w2,w24,w4],[80,15,23,6,14,10,7,3,22,13,301,5,82,334,0]),([w1,w0,w126,w2,w12,w3,w4],[2,21,309,1,7,19,50,10,65,12,25,35,6,80,82,84,83,301]),([w6,w1,w0,w66,w8,w2,w3,w4],[2,1,5,4,8,17,19,60,87,88,295,86,302])]
noncomputable def mtop_G7x7:=[([w13,w1,w11,w19,w2,w3,w4],[1,307,24,37,21,9,6,10,23,3,12,2,7,299,88,314,0]),([w7,w1,w56,w2,w12,w3,w4],[295,17,2,18,5,1,4,8,12,19,306,3,81,83,315]),([w13,w1,w25,w0,w2,w15,w4],[23,10,12,6,301,13,65,1,2,7,309,62,49,17,82,80,81]),([w5,w0,w2,w57,w107,w3,w4],[4,15,2,28,294,1,13,22,3,6,300,199,80,152]),([w6,w1,w0,w28,w140,w3,w4],[82,1,21,16,11,6,22,8,3,15,342,87,385,347,304]),([w6,w1,w0,w2,w140,w3,w4],[82,1,21,7,11,16,6,8,3,342,385,87,308,304]),([w6,w1,w0,w2,w248,w3,w4],[2,12,299,6,16,25,21,7,3,1,301,13,107,326,95,93,91]),([w6,w1,w0,w2,w249,w3,w4],[2,12,1,7,25,5,13,301,16,6,3,308,107,95,93,91,300]),([w7,w0,w26,w132,w2,w3,w4],[15,7,3,339,17,25,2,13,20,295,9,24,26,80,302]),([w5,w1,w0,w27,w21,w3,w4],[306,11,15,18,25,5,1,2,4,9,10,20,35,26,31,80,83,324,313]),([w13,w1,w11,w0,w8,w32,w3,w4],[10,48,17,4,1,11,6,16,34,19,18,87,113,83,315,0]),([w5,w1,w0,w148,w9,w3,w4],[9,29,15,2,294,83,6,1,4,23,3,13,300,0]),([w7,w1,w11,w0,w8,w12,w3,w4],[4,6,1,16,11,5,41,55,82,8,17,18,101,83,315,0]),([w13,w1,w0,w27,w12,w3,w4],[315,11,36,10,17,4,35,1,3,14,8,18,12,306,83,82,324]),([w6,w0,w2,w49,w3,w4,w16],[54,3,27,47,8,371,16,2,13,21,5,41,1,80,94,308,321,300,0]),([w6,w13,w1,w0,w8,w14,w9],[294,3,12,10,19,18,23,1,4,22,296,90,14,9,42,21,33,307]),([w13,w1,w0,w103,w2,w3,w4],[10,307,2,24,21,7,8,1,17,4,14,13,9,15,3,16,98,82]),([w5,w1,w10,w91,w2,w3,w4],[82,28,7,1,37,15,9,16,6,298,80,96,341,84,299,326]),([w5,w1,w0,w15,w9,w96,w4],[9,29,23,2,6,294,3,1,12,4,22,13,305,11,337]),([w5,w0,w2,w21,w107,w3,w4],[14,80,7,15,10,35,19,3,25,294,1,9,2])]
noncomputable def mtop_G7x8:=[([w1,w0,w125,w2,w12,w3,w4],[10,21,11,7,309,1,64,12,37,25,18,6,35,80,83,82,319]),([w7,w0,w23,w131,w2,w3,w4],[87,5,26,11,306,9,1,2,6,81,16,91,103,295,407]),([w6,w1,w0,w29,w2,w9,w3,w4],[9,1,12,11,8,5,24,7,400,20,22,15,307,82,421,0]),([w7,w1,w0,w19,w14,w2,w3,w4],[14,1,2,21,7,3,31,30,26,4,366,80,397,355]),([w5,w1,w0,w8,w2,w63,w3,w4],[4,1,6,39,5,2,25,13,9,82,81,300,303,0]),([w6,w7,w0,w130,w2,w3,w4],[295,8,7,6,20,12,16,2,1,11,5,4,302,81,80,139,351]),([w5,w1,w0,w8,w2,w146,w3,w4],[4,1,6,39,5,2,25,13,14,9,82,33,300,303,0]),([w5,w1,w0,w2,w12,w3,w51,w4],[14,1,6,10,45,7,5,22,294,4,9,83,80,91,358,0]),([w5,w1,w2,w82,w9,w3,w4],[9,31,23,1,294,28,13,22,6,3,7,300,15,25,80]),([w5,w1,w10,w8,w2,w3,w33,w4],[4,1,6,2,39,5,13,83,14,82,300,305,341,0]),([w6,w7,w0,w23,w2,w9,w3,w4],[14,2,1,24,8,5,7,6,20,4,9,52,296,82,316,0]),([w1,w0,w29,w222,w2,w3,w4],[87,7,17,11,5,1,20,16,307,8,308,130,295,423])]
noncomputable def mtop_G7x9:=[([w5,w0,w61,w2,w21,w3,w4],[81,20,7,10,35,80,23,15,1,16,5,9,55,309,320]),([w5,w0,w62,w2,w21,w3,w4],[81,20,7,10,35,80,23,1,15,16,5,9,19,309,300]),([w5,w1,w2,w82,w3,w4],[82,28,1,15,9,13,7,39,2,14,8,294,6,3,80,156,324]),([w5,w1,w0,w30,w2,w15,w4],[87,28,2,12,13,9,23,80,14,18,17,11,295,91,337,378,300,0]),([w6,w7,w1,w0,w2,w3,w51,w4],[12,7,11,28,8,6,20,1,24,22,294,4,15,9,93,0]),([w7,w1,w0,w2,w57,w3,w4],[15,2,28,294,22,6,4,7,13,3,82,300,93,0]),([w6,w7,w11,w0,w8,w3,w4,w16],[20,8,32,19,1,18,15,80,4,9,21,16,11,24,336,338,0]),([w6,w1,w0,w220,w2,w3,w4],[307,1,24,3,16,21,7,17,11,8,12,107,422,95,96,92,315]),([w6,w1,w0,w221,w2,w3,w4],[2,12,299,6,25,26,21,1,3,13,301,7,107,314,95,96,84]),([w1,w10,w29,w2,w3,w4],[130,7,5,25,12,17,16,1,27,190,3,307,24,400,133,354,375,0]),([w7,w0,w2,w12,w24,w3,w4],[14,28,80,41,2,19,9,6,22,1,8,349,3,11,306,313,0]),([w1,w0,w2,w15,w68,w3,w4],[2,365,5,13,12,1,3,6,381,17,110,11,380]),([w5,w1,w17,w30,w2,w12,w3,w4],[9,25,28,2,19,11,14,3,80,4,87,83,378,0]),([w6,w7,w17,w23,w2,w3,w4],[295,9,8,17,7,11,16,2,51,1,296,20,4,81,0]),([w6,w7,w0,w23,w14,w3,w4],[14,298,21,2,31,7,8,26,11,5,20,1,4,9,370,24,80,327]),([w6,w0,w66,w2,w3,w4,w16],[308,16,12,2,21,47,8,5,1,13,30,340,80,310]),([w6,w5,w1,w145,w3,w33,w4],[294,2,15,22,23,1,10,6,83,4,7,13,80])]
noncomputable def mtop_G7x10:=[([w1,w0,w10,w2,w49,w3,w4],[1,13,5,16,15,2,6,27,7,3,308,300,383,116,95]),([w7,w0,w26,w22,w2,w3,w4],[15,7,295,17,2,8,20,13,26,122,9,24,339,302]),([w7,w1,w0,w78,w2,w3,w4],[15,2,314,17,7,4,3,13,6,1,9,26,5,80,295,101,0]),([w1,w0,w10,w2,w50,w3,w4],[10,323,39,6,2,53,17,34,3,72,359,1,8,21,82]),([w13,w1,w0,w2,w21,w9,w3],[14,29,31,2,25,294,22,9,6,4,3,19,1,10,7,87]),([w6,w7,w11,w0,w2,w24,w3,w4],[9,28,8,22,6,80,15,308,82,338,0]),([w6,w7,w17,w0,w2,w24,w3,w4],[4,15,8,13,22,21,3,5,9,80,82,308,360]),([w6,w7,w0,w8,w2,w24,w3,w4],[9,3,6,8,1,11,19,20,5,4,14,2,391,299,80,85,300,336]),([w1,w0,w2,w49,w256,w3,w4],[2,296,5,18,15,1,13,8,3,6,300,87,298])]
noncomputable def mtop_G7x11:=[([w7,w0,w10,w2,w24,w3,w4],[4,28,15,13,1,6,22,2,8,9,301,3,14,363,122,312,0]),([w7,w1,w11,w26,w2,w3,w4],[7,25,2,15,17,20,295,16,3,1,5,9,24,326,101,302,0]),([w5,w1,w0,w10,w8,w2,w24,w4],[4,47,6,29,39,2,25,5,34,14,9,84,83,312,0]),([w5,w1,w0,w10,w8,w2,w40,w4],[4,1,6,39,29,7,5,2,14,9,82,13,83,36,84]),([w1,w0,w2,w12,w50,w3,w4],[306,11,21,55,25,18,1,2,87,6,33,10,35,27,299,0]),([w6,w7,w0,w30,w14,w2,w3,w4],[9,2,21,12,8,11,1,26,5,14,16,20,4,31,80,327,0]),([w6,w5,w1,w0,w2,w149,w3,w4],[25,2,21,9,12,29,26,5,16,20,4,15,11,31,92,93,99,0]),([w13,w1,w0,w26,w2,w9,w3],[4,10,294,8,2,22,1,13,9,24,3,6,14,29,7,82]),([w1,w0,w2,w12,w49,w3,w4],[306,2,5,18,8,1,41,19,3,298,111,6,299]),([w5,w1,w0,w23,w2,w15,w3,w4],[14,2,5,23,18,6,80,11,81,9,83,87,0]),([w6,w7,w0,w30,w2,w9,w4],[9,316,2,12,6,8,13,26,11,28,1,14,20,4,313,82,327]),([w6,w1,w11,w0,w2,w50,w3,w4],[1,72,8,6,21,11,16,82,10,17,323,86,88,296,342,0])]
noncomputable def mtop_G7x12:=[([w13,w1,w0,w19,w8,w2,w4],[1,23,2,299,72,21,4,6,10,3,39,33,82,88,307,314,355,0]),([w13,w1,w0,w26,w8,w2,w3,w4],[10,4,1,2,25,3,13,9,16,294,359,88,311,303,369]),([w5,w1,w11,w10,w8,w9,w4],[335,1,24,20,6,3,29,83,15,37,9,2,12,88,361,305,0]),([w13,w1,w0,w2,w15,w9,w4],[294,23,10,12,3,6,1,4,22,319,14,9,29,87,98]),([w5,w1,w17,w22,w2,w15,w3,w4],[4,23,3,5,2,83,87,81,11,378,80,0]),([w6,w0,w22,w2,w49,w3,w4],[41,300,6,16,27,2,1,47,13,8,5,298,80,89,301,0]),([w6,w13,w1,w0,w2,w108,w3,w4],[10,3,19,61,4,1,16,18,17,307,20,81,87,86,345]),([w5,w1,w11,w0,w8,w12,w9,w4],[4,1,7,6,10,18,5,22,64,20,9,55,29,11,36,84,335,0]),([w7,w0,w10,w23,w2,w3,w4],[14,7,122,17,295,16,1,6,24,9,5,312,351,356,298]),([w7,w0,w10,w39,w2,w3,w4],[4,7,21,321,3,1,16,42,14,2,9,8,30,5,298,299,363,368,0]),([w5,w1,w0,w19,w8,w14,w4],[297,4,1,21,2,26,34,3,355,23,15,14,33,84,81]),([w5,w1,w0,w26,w8,w14,w3,w4],[4,1,2,25,30,34,5,16,3,15,14,9,303,81,83,369]),([w13,w1,w0,w10,w8,w14,w3,w4],[1,4,33,12,3,2,34,21,359,9,8,84,355,369,294]),([w7,w0,w2,w15,w3,w4,w16],[41,3,9,42,8,18,340,13,11,14,21,2,321,49,80,299,0]),([w1,w0,w2,w15,w257,w3,w4],[2,10,12,17,13,3,6,1,27,18,23,337,299,110,83]),([w6,w5,w1,w0,w28,w47,w4],[81,9,1,6,10,23,3,330,5,17,4,318,88,90,85,80,92])]
noncomputable def mtop_G7x13:=[([w1,w0,w19,w226,w2,w3,w4],[1,12,2,6,9,3,10,26,23,13,337,299,123]),([w13,w1,w17,w0,w2,w21,w3],[87,15,7,19,10,25,309,1,9,35,80,81,329]),([w5,w1,w0,w2,w21,w3,w84],[80,14,43,15,1,7,3,23,19,294,2,9,29,87,84]),([w6,w7,w0,w22,w2,w3,w74,w4],[12,2,7,8,5,33,1,14,24,20,4,52,82,89,351]),([w6,w5,w1,w2,w44,w3,w157],[81,20,1,5,296,23,19,2,16,86,318,89,82]),([w7,w0,w19,w2,w3,w4,w16],[15,3,7,4,42,8,340,13,21,2,30,14,1,26,344,299,0])]
noncomputable def mtop_G7x14:=[([w7,w0,w10,w22,w8,w2,w3,w4],[4,6,39,1,5,2,8,14,9,13,122,302,312,298,295,356]),([w7,w1,w0,w26,w8,w2,w3,w4],[4,2,17,25,5,1,13,3,9,16,302,88,148,383,295,0]),([w13,w1,w11,w26,w2,w3,w4],[10,7,326,3,25,1,37,9,311,16,2,24,15,88,98]),([w7,w1,w0,w2,w15,w9,w4],[294,3,7,13,4,6,8,12,325,14,9,2,1,5,80,101]),([w5,w1,w17,w23,w12,w3,w4],[87,51,7,18,14,11,19,3,81,4,9,8,2,17,80,310,0]),([w5,w1,w0,w2,w240,w3,w4],[14,2,15,7,10,6,28,80,294,13,1,3,9,92,114]),([w5,w1,w0,w2,w243,w3,w4],[87,15,7,75,19,28,11,1,8,18,310,14,9,51,80,114,105]),([w5,w1,w0,w2,w267,w3,w4],[82,15,7,4,13,28,1,352,9,96,80,91,105]),([w13,w1,w0,w2,w57,w3,w4],[2,294,10,15,22,1,4,3,13,35,9,14,82,7,100,103,329])]
noncomputable def mtop_G7x15:=[([w7,w1,w0,w10,w8,w14,w3,w4],[4,21,1,2,30,34,8,3,5,15,14,9,16,31,302,355]),([w7,w1,w0,w10,w27,w2,w3,w4],[4,17,1,2,26,5,8,14,16,9,3,312,302,324]),([w5,w1,w11,w10,w39,w3,w4],[80,7,68,15,9,21,10,294,2,16,5,298,82,364,353,0]),([w6,w7,w25,w0,w2,w24,w4],[80,15,14,6,47,7,8,16,2,5,301,13,85,308,300]),([w13,w1,w0,w78,w2,w3,w4],[2,314,15,10,17,7,4,3,1,9,6,13,14,25,22,98,94]),([w5,w1,w0,w23,w21,w3,w4],[87,15,7,14,26,51,11,19,80,8,9,2,28,91,310,300,0]),([w5,w1,w11,w2,w72,w3,w4],[82,5,81,1,58,27,39,8,83,80,6,22,352]),([w5,w1,w11,w2,w63,w3,w4],[82,28,7,81,9,1,37,16,15,80,22,91,304,0]),([w5,w1,w0,w28,w21,w3,w4],[87,31,28,16,1,20,22,3,318,9,15,10,80,86,91,84,300]),([w5,w1,w17,w2,w139,w3,w4],[87,81,28,9,1,11,19,7,25,4,15,16,80,329]),([w5,w1,w17,w2,w63,w3,w4],[82,7,15,4,39,81,1,2,319,80,91]),([w5,w0,w2,w15,w107,w3,w4],[80,14,28,48,11,12,10,1,25,199,6,2,18,3,294,301]),([w5,w1,w121,w2,w63,w3,w4],[87,7,15,60,81,9,1,37,322,80,25]),([w5,w1,w0,w28,w245,w3,w4],[87,31,28,16,1,20,22,3,318,9,15,10,80,86,91,88,300])]
noncomputable def mtop_G7x16:=[([w5,w1,w0,w19,w8,w2,w9,w4],[1,4,23,6,3,10,7,14,9,29,36,13,5,294,88,86,0]),([w1,w0,w29,w2,w12,w3,w4],[295,11,17,7,54,27,18,1,5,8,190,315,91,415,308,320,0]),([w6,w1,w0,w2,w270,w3,w4],[82,1,5,2,15,13,8,16,6,308,7,17,87,99,301]),([w1,w0,w19,w60,w2,w3,w4],[1,12,2,21,6,416,13,3,26,382,381,123]),([w7,w1,w0,w19,w8,w2,w4],[295,6,33,3,26,1,4,7,2,5,299,13,88,80,355,0]),([w5,w1,w2,w21,w82,w3,w4],[87,36,15,14,19,3,1,294,9,2,80,313]),([w6,w1,w0,w29,w8,w2,w3,w4],[1,5,11,8,18,27,17,87,16,375,88,388,86,0]),([w6,w7,w1,w0,w2,w108,w3,w4],[3,19,1,5,16,4,8,18,17,20,317,302,81,80,86]),([w6,w5,w1,w0,w8,w51,w4],[83,46,15,9,23,50,24,34,6,10,25,5,305,12,11,22,361,373,0]),([w6,w5,w1,w123,w8,w9,w4],[37,374,1,24,20,3,6,29,83,23,12,11,15,9,305,361]),([w5,w1,w0,w10,w8,w2,w9,w35],[4,1,6,39,2,29,17,44,14,9,13,3,83,305,359]),([w5,w1,w2,w57,w82,w3,w4],[15,294,2,28,1,22,13,27,6,3,200,300,80,91]),([w7,w0,w23,w2,w12,w3,w4],[7,9,11,5,6,18,2,295,306,81,1,91,0]),([w7,w0,w39,w2,w12,w3,w4],[14,7,21,11,18,298,42,3,299,5,80,321]),([w7,w0,w39,w2,w138,w3,w4],[14,3,7,42,299,80,16,5,30,11,2,1,22,321]),([w6,w7,w1,w11,w0,w8,w9,w4],[12,20,1,8,5,19,11,24,43,22,18,4,15,9,6,34,335,0])]
noncomputable def mtop_G7x17:=[([w5,w1,w10,w2,w3,w51,w4],[83,9,29,15,6,294,7,1,22,20,24,12,80,0]),([w5,w1,w78,w2,w3,w33,w4],[15,4,1,2,294,22,13,83,23,6,5,300,80,0]),([w5,w1,w214,w2,w15,w3,w4],[83,4,10,1,365,2,5,17,13,3,23,319,81]),([w6,w1,w124,w2,w3,w4],[129,16,1,5,3,25,12,179,24,17,89,7,307,354,288,99,0]),([w1,w0,w2,w32,w50,w3,w4],[296,2,21,34,18,25,1,11,6,87,33,10,19,27,323,0]),([w5,w1,w11,w0,w8,w32,w9,w4],[4,1,69,8,6,10,18,48,41,20,9,34,29,19,83,44,84,335,0]),([w5,w1,w0,w10,w23,w8,w3,w4],[4,6,43,53,5,2,25,14,9,91,39,88,356,295]),([w5,w1,w26,w2,w3,w33,w4],[82,83,14,1,13,7,15,294,80,20,91,86]),([w7,w0,w22,w2,w21,w3,w4],[15,7,310,51,11,8,16,2,35,19,20,9,1,80,81,82,306,313,300,0]),([w6,w5,w1,w0,w2,w3,w154,w4],[2,14,31,43,5,25,6,7,20,4,24,22,316,94,93,96,99,0]),([w6,w5,w1,w0,w2,w3,w58,w4],[54,9,6,25,10,38,28,20,12,4,91,93,96,0]),([w7,w17,w22,w2,w12,w3,w4],[7,4,17,295,12,16,11,1,5,2,8,19,18,310,81,83,0]),([w1,w0,w2,w32,w49,w3,w4],[296,2,5,18,41,8,1,13,3,87,325,6,299]),([w5,w1,w0,w19,w8,w2,w4,w16],[4,23,3,7,34,21,2,26,14,25,33,295,299,82,0])]
noncomputable def mtop_D7:=(BN (BN (BN (BN (BN (BL mtop_G7x0) (BL mtop_G7x1)) (BL mtop_G7x2)) (BN (BL mtop_G7x3) (BL mtop_G7x4))) (BN (BL mtop_G7x5) (BN (BL mtop_G7x6) (BL mtop_G7x7)))) (BN (BN (BN (BL mtop_G7x8) (BL mtop_G7x9)) (BN (BN (BL mtop_G7x10) (BL mtop_G7x11)) (BL mtop_G7x12))) (BN (BN (BL mtop_G7x13) (BN (BL mtop_G7x14) (BL mtop_G7x15))) (BN (BL mtop_G7x16) (BL mtop_G7x17)))))
set_option maxHeartbeats 0 in theorem mtop_C7x0 : K false mtop_T mtop_t 6 mtop_D6 mtop_G7x0 = true := rfl
set_option maxHeartbeats 0 in theorem mtop_C7x1 : K false mtop_T mtop_t 6 mtop_D6 mtop_G7x1 = true := rfl
set_option maxHeartbeats 0 in theorem mtop_C7x2 : K false mtop_T mtop_t 6 mtop_D6 mtop_G7x2 = true := rfl
set_option maxHeartbeats 0 in theorem mtop_C7x3 : K false mtop_T mtop_t 6 mtop_D6 mtop_G7x3 = true := rfl
set_option maxHeartbeats 0 in theorem mtop_C7x4 : K false mtop_T mtop_t 6 mtop_D6 mtop_G7x4 = true := rfl
set_option maxHeartbeats 0 in theorem mtop_C7x5 : K false mtop_T mtop_t 6 mtop_D6 mtop_G7x5 = true := rfl
set_option maxHeartbeats 0 in theorem mtop_C7x6 : K false mtop_T mtop_t 6 mtop_D6 mtop_G7x6 = true := rfl
set_option maxHeartbeats 0 in theorem mtop_C7x7 : K false mtop_T mtop_t 6 mtop_D6 mtop_G7x7 = true := rfl
set_option maxHeartbeats 0 in theorem mtop_C7x8 : K false mtop_T mtop_t 6 mtop_D6 mtop_G7x8 = true := rfl
set_option maxHeartbeats 0 in theorem mtop_C7x9 : K false mtop_T mtop_t 6 mtop_D6 mtop_G7x9 = true := rfl
set_option maxHeartbeats 0 in theorem mtop_C7x10 : K false mtop_T mtop_t 6 mtop_D6 mtop_G7x10 = true := rfl
set_option maxHeartbeats 0 in theorem mtop_C7x11 : K false mtop_T mtop_t 6 mtop_D6 mtop_G7x11 = true := rfl
set_option maxHeartbeats 0 in theorem mtop_C7x12 : K false mtop_T mtop_t 6 mtop_D6 mtop_G7x12 = true := rfl
set_option maxHeartbeats 0 in theorem mtop_C7x13 : K false mtop_T mtop_t 6 mtop_D6 mtop_G7x13 = true := rfl
set_option maxHeartbeats 0 in theorem mtop_C7x14 : K false mtop_T mtop_t 6 mtop_D6 mtop_G7x14 = true := rfl
set_option maxHeartbeats 0 in theorem mtop_C7x15 : K false mtop_T mtop_t 6 mtop_D6 mtop_G7x15 = true := rfl
set_option maxHeartbeats 0 in theorem mtop_C7x16 : K false mtop_T mtop_t 6 mtop_D6 mtop_G7x16 = true := rfl
set_option maxHeartbeats 0 in theorem mtop_C7x17 : K false mtop_T mtop_t 6 mtop_D6 mtop_G7x17 = true := rfl
theorem mtop_I7 : LevelNT false mtop_T 7 mtop_D7 := (LN (LN (LN (LN (LN (LL mtop_B mtop_W mtop_I6 mtop_C7x0) (LL mtop_B mtop_W mtop_I6 mtop_C7x1)) (LL mtop_B mtop_W mtop_I6 mtop_C7x2)) (LN (LL mtop_B mtop_W mtop_I6 mtop_C7x3) (LL mtop_B mtop_W mtop_I6 mtop_C7x4))) (LN (LL mtop_B mtop_W mtop_I6 mtop_C7x5) (LN (LL mtop_B mtop_W mtop_I6 mtop_C7x6) (LL mtop_B mtop_W mtop_I6 mtop_C7x7)))) (LN (LN (LN (LL mtop_B mtop_W mtop_I6 mtop_C7x8) (LL mtop_B mtop_W mtop_I6 mtop_C7x9)) (LN (LN (LL mtop_B mtop_W mtop_I6 mtop_C7x10) (LL mtop_B mtop_W mtop_I6 mtop_C7x11)) (LL mtop_B mtop_W mtop_I6 mtop_C7x12))) (LN (LN (LL mtop_B mtop_W mtop_I6 mtop_C7x13) (LN (LL mtop_B mtop_W mtop_I6 mtop_C7x14) (LL mtop_B mtop_W mtop_I6 mtop_C7x15))) (LN (LL mtop_B mtop_W mtop_I6 mtop_C7x16) (LL mtop_B mtop_W mtop_I6 mtop_C7x17)))))
noncomputable def mtop_G8x0:=[([w6,w5,w1,w0,w8,w2,w9,w3,w35],[9,1,2,8,6,29,57,11,20,3,19,17,83,4,14,90,394,305,0]),([w6,w5,w1,w11,w0,w8,w2,w9,w4],[20,1,44,8,6,10,16,5,22,4,7,14,9,29,11,294,88,83,141,296,0]),([w6,w5,w1,w0,w2,w94,w9,w4],[294,3,44,19,1,4,5,23,6,22,357,45,84,14,9,2,80,90]),([w6,w5,w1,w17,w0,w8,w2,w9,w4],[4,1,44,19,3,10,8,18,32,83,20,14,9,29,90,81,294,345,0]),([w5,w1,w0,w10,w8,w2,w9,w4],[294,10,4,7,6,3,39,1,22,5,8,81,141,2,29,13,36,86,0]),([w5,w1,w11,w0,w8,w12,w3,w4],[81,46,4,6,10,18,41,50,64,5,17,297,55,11,8,83,80,82,97,84,303,0]),([w5,w1,w0,w2,w15,w72,w3,w4],[87,5,1,14,12,13,17,10,297,254,319,97,95,0]),([w5,w1,w0,w2,w105,w3,w4],[14,97,37,10,17,41,32,1,18,332,8,19,11,36,303,3,4,100,93,91,95,0]),([w6,w13,w1,w11,w0,w8,w3,w4],[307,10,23,6,53,1,18,19,17,4,87,48,34,16,15,311,102,86,346,0]),([w6,w5,w1,w0,w79,w2,w9,w3],[294,3,12,6,9,1,23,22,13,85,7,4,300,15,24,91,86]),([w6,w5,w1,w25,w0,w2,w24,w4],[80,15,14,6,10,25,16,301,5,22,13,2,90,308,300,106,89,0]),([w5,w1,w11,w10,w8,w3,w4],[83,6,10,15,177,2,1,24,16,3,88,27,341,5,17,305,0]),([w5,w1,w0,w19,w2,w9,w3,w4],[311,1,15,9,2,6,29,23,3,24,5,300,4,14,12,13,106,88,86,294,0]),([w5,w1,w0,w10,w27,w3,w4],[83,4,10,15,37,17,16,1,5,23,312,24,36,14,2,25,3,350,115,0]),([w13,w1,w0,w2,w15,w3,w4],[2,10,12,62,23,6,1,4,87,21,3,13,315,9,319,136,98,11,84,103,340,0]),([w6,w5,w1,w0,w23,w2,w9,w3,w4],[2,14,8,7,5,6,10,24,85,20,316,4,9,22,91,296,86,0]),([w6,w5,w1,w0,w2,w142,w9,w3],[294,3,12,6,9,1,23,22,40,2,85,4,34,7,15,5,84,80]),([w6,w5,w1,w0,w43,w2,w9,w3,w4],[2,12,1,27,8,5,22,90,7,6,10,81,85,296,105,91,86]),([w6,w5,w1,w0,w91,w2,w9,w3,w4],[9,1,31,8,28,22,6,7,10,294,20,12,4,15,91,90,85,80,86,0]),([w5,w1,w0,w27,w92,w3,w4],[14,46,74,32,11,17,97,37,10,332,41,8,19,115,3,4,303,36,18,0])]
noncomputable def mtop_G8x1:=[([w5,w1,w0,w2,w15,w3,w4,w16],[80,21,27,110,2,12,13,42,3,8,18,11,49,294,340,136,299,0]),([w5,w1,w0,w2,w15,w3,w4,w31],[87,1,32,12,14,23,13,2,18,319,9,10,11,81,80,136,297,0]),([w6,w7,w0,w30,w2,w3,w4],[28,2,25,12,20,82,13,11,1,26,103,248,14,362,86,408,16,6,91,139,0]),([w6,w7,w1,w0,w27,w3,w4],[150,85,3,5,15,16,104,8,20,26,4,302,80,14,11,370,343,0]),([w5,w1,w0,w41,w2,w32,w3,w4],[2,301,13,5,33,1,14,8,6,12,10,11,4,20,9,3,108,44,80,206]),([w5,w1,w0,w2,w32,w3,w4,w35],[296,2,18,1,4,8,19,59,11,44,9,10,14,84,303,87,90,112,115,158,305,0]),([w7,w1,w0,w10,w2,w3,w4,w45],[302,4,1,24,2,17,8,28,16,15,3,14,9,312,26,13,116,133,324,0]),([w5,w1,w0,w10,w8,w2,w3,w4,w35],[4,1,57,2,10,13,16,3,14,9,17,323,305,86,81,359,303,350,0]),([w13,w1,w25,w0,w2,w12,w3,w4],[349,10,6,49,38,1,2,35,19,8,309,27,12,17,80,81,83,118,98,0]),([w6,w7,w11,w0,w2,w3,w4,w16],[80,7,9,21,8,15,1,371,16,5,22,24,11,85,347,304,308,0]),([w6,w7,w17,w0,w2,w3,w4,w16],[80,7,4,15,8,13,21,18,3,5,308,1,9,85,30,22,329,304,0]),([w6,w7,w0,w8,w2,w3,w4,w16],[296,3,8,5,18,19,2,4,1,9,11,33,20,14,21,80,246,85,304,0]),([w6,w7,w1,w0,w8,w2,w9,w4],[294,3,44,1,19,5,11,4,22,43,18,6,317,8,20,7,14,9,85,0]),([w6,w5,w1,w0,w2,w141,w9,w4],[294,3,12,25,9,6,1,85,13,5,4,7,20,300,15,84,92,80]),([w6,w5,w1,w213,w8,w2,w3,w4],[81,296,20,1,3,10,23,5,17,19,4,86,2,112,89])]
noncomputable def mtop_G8x2:=[([w5,w1,w0,w10,w22,w8,w2,w3,w4],[4,6,43,25,34,5,17,80,14,9,39,312,323,116,302,295,0]),([w5,w1,w25,w0,w2,w21,w3,w4],[81,20,7,35,10,30,25,310,1,15,322,4,2,38,16,120,0]),([w7,w0,w10,w2,w3,w4,w16],[4,15,39,32,1,13,116,266,7,3,8,321,2,14,9,413,42,30,28,22,265,308,312,0]),([w5,w1,w0,w2,w15,w260,w3,w4],[80,48,2,6,14,12,110,17,25,18,299,1,3,380,136,333]),([w6,w13,w1,w0,w14,w2,w9,w3],[294,3,9,1,70,12,10,36,8,35,4,14,22,20,2,42,21,304,98,0]),([w6,w5,w1,w11,w0,w8,w3,w4,w16],[20,25,19,21,11,18,15,5,29,80,48,4,9,302,34,16,24,336,338,0])]
noncomputable def mtop_G8x3:=[([w5,w1,w0,w19,w233,w2,w3,w4],[83,80,6,13,123,2,12,27,25,382,1,7,145]),([w7,w0,w2,w12,w3,w4,w16],[80,14,28,7,11,19,111,3,49,18,9,2,306,42,22,321,93,0]),([w6,w5,w1,w2,w81,w3,w4],[82,28,1,14,7,11,13,80,15,16,2,9,6,3,299,303,300]),([w7,w1,w0,w19,w2,w3,w4],[123,12,2,5,3,7,13,1,8,4,21,295,6,80,9,26,88,396,101,299,300,0]),([w5,w1,w0,w26,w22,w2,w3,w4],[82,15,7,20,13,8,17,295,5,26,80,9,2,24,171,302,339,0]),([w5,w1,w0,w10,w2,w24,w3,w4],[80,9,28,15,10,13,2,6,22,301,14,3,8,363,106,84,86,312,0]),([w5,w1,w0,w10,w2,w40,w3,w4],[82,83,15,9,7,24,1,80,14,13,5,6,91,84,301,0]),([w6,w7,w1,w0,w2,w109,w3,w4],[82,7,3,15,8,13,28,4,80,26,2,101,1,9,104,301]),([w6,w7,w1,w0,w28,w2,w3,w4],[82,1,5,16,11,22,8,6,104,80,3,27,81,304,330,338,0]),([w6,w7,w1,w0,w43,w2,w3,w4],[82,7,85,11,5,14,8,80,2,26,16,9,15,296,104]),([w6,w7,w1,w0,w41,w2,w3,w4],[2,301,5,13,1,7,8,16,20,12,6,3,308,80,4,15,300,0]),([w6,w13,w1,w25,w0,w8,w2,w3,w4],[1,20,21,2,19,8,6,60,87,328,389,113,393,348,81,307]),([w6,w13,w1,w56,w2,w3,w4],[90,1,3,12,16,102,85,27,89,7,17,10,8,21,309,0])]
noncomputable def mtop_G8x4:=[([w6,w5,w1,w0,w30,w14,w2,w3,w4],[2,14,21,12,10,8,11,26,5,9,16,85,20,4,327,88,80,0]),([w6,w5,w1,w11,w0,w2,w24,w3,w4],[9,28,25,10,6,22,80,15,308,84,90,338,0]),([w6,w5,w1,w17,w0,w2,w24,w3,w4],[10,15,27,8,13,22,21,80,3,5,90,106,304,85,308,0]),([w6,w5,w1,w0,w8,w2,w24,w3,w4],[9,2,28,25,29,19,11,6,80,20,4,14,34,84,90,203,299,336,0]),([w6,w5,w1,w0,w8,w2,w40,w3,w4],[2,9,1,5,19,8,29,11,83,20,80,4,14,6,90,88,164,301]),([w5,w1,w0,w10,w79,w2,w3,w4],[82,15,7,14,1,17,39,307,21,80,3,8,84,339,91]),([w5,w1,w0,w2,w12,w24,w3,w4],[80,9,28,10,12,2,19,6,118,14,11,22,3,306,349,119,299,313,0]),([w5,w1,w0,w2,w12,w40,w3,w4],[87,28,9,1,2,12,19,322,14,8,11,7,6,81,80,306,0]),([w6,w5,w0,w61,w14,w2,w3,w4],[81,85,7,23,10,4,2,297,12,1,21,52,16,5,80,89,86]),([w6,w5,w0,w62,w14,w2,w3,w4],[81,85,7,23,10,4,2,297,12,1,21,38,16,5,80,89,86]),([w6,w5,w0,w41,w2,w93,w3,w4],[2,301,5,13,23,7,1,4,16,12,6,3,10,196,80,298,152]),([w6,w5,w0,w229,w14,w2,w3,w4],[81,85,7,23,10,4,3,297,12,1,21,26,16,5,80,89]),([w6,w5,w0,w14,w2,w93,w3,w4],[294,3,33,1,4,23,10,12,7,21,14,297,80,5,85])]
noncomputable def mtop_G8x5:=[([w13,w1,w0,w10,w14,w2,w3,w4],[294,10,39,4,67,12,3,1,9,2,26,40,8,31,7,328,84,82,307,0]),([w5,w1,w56,w2,w12,w3,w4],[81,4,10,7,17,37,5,18,1,97,12,8,310,2,19,0]),([w6,w7,w0,w2,w3,w42,w4,w16],[321,3,9,1,21,22,8,2,12,32,4,33,20,15,24,30,372,304,142,0]),([w6,w5,w1,w25,w2,w3,w33,w4],[82,86,14,1,5,80,50,13,15,7,8,30,60,6,91,106,294,298]),([w5,w1,w0,w10,w23,w2,w3,w4],[82,7,14,5,16,8,6,2,80,295,9,17,130,312,93,302,298,0]),([w5,w1,w0,w10,w80,w2,w3,w4],[80,14,83,6,16,1,48,5,7,17,323,2,82,295,298]),([w5,w1,w0,w10,w39,w2,w3,w4],[80,14,7,21,10,294,3,16,8,42,377,2,5,0]),([w5,w1,w0,w10,w28,w2,w3,w4],[82,83,5,1,16,6,166,38,318,91]),([w5,w1,w0,w10,w43,w2,w3,w4],[82,7,14,5,1,328,15,16,6,297,80,84,91,86]),([w5,w1,w0,w10,w41,w2,w3,w4],[301,10,4,6,15,13,7,3,16,1,8,5,14,2,80,116,298,339]),([w7,w1,w0,w14,w2,w12,w3,w4],[14,315,7,3,21,2,8,1,18,298,4,49,26,12,59,5,314,80]),([w6,w7,w1,w0,w2,w40,w3,w4],[82,8,15,2,5,85,9,24,13,80,14,11,7,296,129]),([w7,w1,w0,w14,w2,w67,w3,w4],[304,3,14,7,21,1,30,16,2,12,298,4,26,31,5,80]),([w6,w7,w1,w0,w2,w47,w3,w4],[2,109,9,5,19,85,153,3,4,24,101,295,330]),([w6,w5,w1,w0,w8,w2,w3,w157],[81,296,20,1,11,5,23,19,10,2,4,86,6,112,89,99,0])]
noncomputable def mtop_G8x6:=[([w6,w13,w1,w0,w8,w2,w44,w3,w4],[10,4,6,8,1,3,33,19,18,21,20,17,81,87,113,86,102,318,346,0]),([w5,w1,w0,w23,w131,w2,w3,w4],[87,14,7,5,11,16,6,306,2,8,80,9,26,93,295,307,407,0]),([w5,w1,w0,w2,w67,w3,w156,w4],[304,14,1,21,2,30,33,11,10,5,297,4,9,31,36,112,83,115,84]),([w5,w1,w0,w26,w14,w2,w3,w4],[81,4,40,7,2,25,326,1,28,3,14,9,15,16,84,83,0]),([w7,w1,w0,w2,w12,w3,w4,w45],[332,11,28,19,8,1,26,4,18,14,2,12,17,83,111,324,295,315,0]),([w5,w1,w0,w8,w2,w12,w9,w4],[294,10,4,6,3,1,11,18,5,7,14,22,84,9,29,36,306,86,0]),([w5,w1,w0,w2,w21,w3,w277,w4],[14,303,1,36,11,19,15,10,35,313,4,9,2,25,3,95,0])]
noncomputable def mtop_G8x7:=[([w6,w5,w1,w2,w81,w9,w3,w4],[294,3,31,10,9,23,1,6,7,28,4,13,22,15,12,91,2,80]),([w5,w1,w11,w0,w2,w15,w3,w4],[83,6,4,10,1,23,18,5,297,11,81,80,97,110,87,84,319,320,358,0]),([w5,w1,w17,w0,w2,w15,w3,w4],[83,4,10,1,32,17,58,23,18,81,319,80,87,84,297,0]),([w6,w5,w1,w0,w2,w9,w3,w35],[305,1,19,11,27,6,36,57,90,85,3,10,8,17,83,296,0]),([w6,w5,w1,w0,w8,w14,w9,w4],[296,3,23,18,12,10,19,1,5,294,4,90,14,9,2,34,29,22,84,86,0]),([w6,w5,w1,w0,w30,w2,w9,w4],[316,2,44,24,14,6,10,12,23,11,85,5,9,26,4,13,327,0]),([w6,w5,w1,w0,w22,w2,w3,w74,w4],[25,20,12,2,22,24,5,33,307,4,81,86,93,154,94,0]),([w5,w1,w0,w2,w57,w15,w3,w4],[380,14,13,63,1,11,10,12,6,3,18,198,108,2,294,313,0]),([w6,w7,w0,w14,w2,w143,w3,w4],[304,3,7,14,21,12,16,298,8,85,20,5,4,26,30,80]),([w5,w1,w0,w19,w2,w3,w4,w16],[80,15,21,2,123,42,27,13,30,3,8,7,26,182,106,314,299,301,0]),([w5,w1,w0,w19,w2,w3,w4,w31],[82,12,1,14,7,23,328,13,86,91,106,80,145]),([w7,w1,w0,w2,w15,w3,w4],[110,5,2,12,13,3,1,17,4,8,18,101,9,80,365,11,325,84,0]),([w6,w13,w1,w0,w8,w2,w9,w4],[294,3,44,10,23,1,18,6,4,22,11,296,19,14,29,33,90,92,311,0]),([w5,w1,w0,w12,w9,w3,w96,w4],[9,29,31,2,294,28,6,22,305,1,4,20,11,12,19,119,0]),([w6,w7,w0,w22,w14,w2,w3,w4],[317,52,8,11,5,12,2,1,4,26,14,9,320,20,21,16,31,80,302,0])]
noncomputable def mtop_G8x8:=[([w5,w1,w0,w19,w8,w2,w3,w4],[81,4,1,10,6,299,23,3,5,17,86,2,88,123,305,297,0]),([w13,w1,w0,w14,w2,w12,w3,w4],[40,315,7,2,59,4,309,18,1,84,9,3,12,8,26,35]),([w13,w1,w0,w2,w12,w3,w4,w45],[315,11,10,36,19,8,35,1,3,4,14,12,18,17,83,87,306,324,309,0]),([w5,w1,w0,w2,w15,w9,w3,w4],[9,29,2,12,23,319,1,6,11,5,14,13,97,325,4,3,84,138,105]),([w6,w7,w1,w25,w0,w8,w2,w3,w4],[20,1,5,8,2,19,60,17,109,4,295,80,348,81,92,82,298,302,0]),([w13,w1,w0,w14,w2,w67,w3,w4],[40,350,7,3,9,1,2,26,12,294,4,84,16,31,35,99,306]),([w6,w5,w1,w0,w8,w2,w9,w33,w4],[4,1,44,19,5,8,6,10,22,20,18,7,14,9,29,11,294,305,0])]
noncomputable def mtop_G8x9:=[([w7,w1,w25,w0,w2,w12,w3,w4],[80,27,35,19,7,295,1,8,5,2,26,49,349,12,310,81,0]),([w5,w1,w0,w23,w2,w12,w3,w4],[87,14,7,5,11,18,6,81,306,9,2,8,80,83,0]),([w5,w1,w0,w80,w2,w12,w3,w4],[80,14,7,17,10,5,11,18,299,1,3,2,309]),([w5,w1,w0,w39,w2,w12,w3,w4],[80,14,7,21,10,11,18,42,299,3,2,49,5,314,118,0]),([w5,w1,w0,w28,w2,w12,w3,w4],[87,5,1,81,10,18,195,11,6,27,3,97,318,22]),([w5,w1,w0,w43,w2,w12,w3,w4],[87,14,7,5,1,18,81,297,2,8,80,12,26,309]),([w5,w1,w0,w41,w2,w12,w3,w4],[326,4,1,7,3,6,10,18,12,14,8,5,9,2,80,299,111]),([w6,w5,w1,w0,w231,w2,w3,w4],[295,9,1,23,6,26,3,12,10,13,85,4,15,95,94,84]),([w6,w5,w1,w0,w130,w2,w3,w4],[81,307,20,25,2,24,22,12,6,16,5,4,10,86,100,99,0]),([w5,w1,w0,w80,w2,w242,w3,w4],[80,14,7,17,10,5,2,18,299,1,3,11,309,118]),([w5,w1,w0,w39,w2,w138,w3,w4],[80,14,7,21,10,3,299,42,16,30,11,2,22,5,314,118,0]),([w5,w1,w0,w28,w2,w136,w3,w4],[87,5,1,11,16,97,6,27,318,176,10,3,18,22]),([w5,w1,w0,w43,w2,w247,w3,w4],[87,14,7,5,1,11,297,26,6,80,2,16,309,99]),([w5,w1,w0,w41,w2,w239,w3,w4],[2,301,6,4,1,13,15,16,7,10,3,108,224,11,5,80]),([w5,w1,w0,w41,w2,w67,w3,w4],[326,3,7,21,4,1,19,15,2,8,5,298,20,9,16,80,189,108])]
noncomputable def mtop_G8x10:=[([w6,w7,w0,w2,w9,w3,w4,w16],[321,3,12,9,8,42,7,1,22,4,2,13,20,5,15,85,24,30,80,142,300]),([w6,w7,w1,w11,w0,w8,w3,w4],[307,5,8,1,24,18,19,11,4,15,17,80,34,16,104,88,86,143,302,346,0]),([w6,w13,w1,w0,w27,w3,w4],[90,1,3,26,13,102,85,27,17,15,8,303,10,11,16,21,36,87,0]),([w6,w5,w1,w0,w2,w258,w3,w4],[298,23,1,16,6,3,12,4,85,7,13,5,15,301,94,95,91]),([w6,w5,w1,w0,w14,w2,w3,w84],[294,43,3,23,1,4,21,2,12,7,14,29,85,304,80,84]),([w6,w5,w1,w0,w2,w271,w3,w4],[83,90,2,12,1,24,38,85,10,316,6,13,5,86,95,107,91,84,296]),([w6,w5,w1,w17,w2,w40,w3,w4],[83,90,2,12,1,27,24,8,61,11,85,7,10,13,322,81,296]),([w13,w1,w0,w10,w2,w3,w4,w45],[307,1,24,2,4,21,16,17,36,14,8,303,9,3,13,82,167,0]),([w5,w1,w0,w2,w21,w3,w4,w45],[306,11,15,4,1,18,28,2,25,9,10,20,35,30,26,31,126,120,81,83,324,313,0]),([w6,w7,w1,w56,w2,w3,w4],[192,12,3,85,7,5,104,89,20,16,8,15,4,295,81,0]),([w6,w13,w1,w0,w2,w40,w3,w4],[82,8,90,2,15,1,6,61,24,13,11,7,85,87,296,98]),([w6,w13,w1,w0,w2,w47,w3,w4],[305,1,2,31,10,8,19,6,90,3,98,27,85]),([w6,w100,w1,w0,w2,w40,w3,w4],[82,90,2,32,1,8,15,24,13,80,11,7,296,299])]
noncomputable def mtop_G8x11:=[([w13,w1,w0,w19,w2,w3,w4],[1,2,12,4,21,82,10,6,23,3,7,328,13,9,145,25,26,340,88,311,113,382,0]),([w5,w1,w0,w22,w2,w21,w3,w4],[87,15,7,20,16,19,28,11,8,80,81,9,2,310,126,306,313,300,0]),([w5,w1,w0,w27,w12,w3,w4],[14,46,74,32,11,23,19,97,332,37,17,41,10,18,303,3,4,25,36,115,0]),([w6,w1,w0,w66,w2,w3,w4],[144,12,25,5,2,38,292,6,89,16,1,27,15,13,179,354,95,84,295,301,300,0]),([w6,w7,w1,w0,w8,w2,w44,w3,w4],[4,1,5,8,19,18,6,33,20,3,17,317,379,81,80,109,86,104,346]),([w6,w13,w1,w0,w2,w109,w3,w4],[82,1,3,15,10,13,7,8,26,98,9,87,2,21,80,294,102]),([w6,w13,w1,w0,w28,w2,w3,w4],[82,1,21,11,16,22,6,8,318,102,80,3,87,90,81]),([w6,w13,w1,w0,w43,w2,w3,w4],[82,21,1,90,11,7,8,2,26,16,87,15,6,296,85,102]),([w6,w13,w1,w0,w41,w2,w3,w4],[299,2,12,23,6,16,1,4,21,3,7,301,14,9,13,87,326,100,103]),([w6,w100,w1,w0,w43,w2,w3,w4],[82,90,1,11,7,21,8,2,80,26,16,15,6,296,85,299])]
noncomputable def mtop_G8x12:=[([w5,w1,w11,w19,w2,w3,w4],[86,1,27,6,23,15,10,88,37,106,7,5,2,3,299,25,24,26,311,0]),([w5,w1,w0,w10,w2,w3,w4,w35],[305,1,4,31,2,17,26,13,8,14,10,312,9,303,3,36,82,106,86,84]),([w5,w1,w25,w0,w2,w15,w4],[81,23,46,13,6,4,65,10,257,12,62,2,7,80,84,39,17,87,325,324,0]),([w6,w1,w0,w126,w2,w3,w4],[90,2,12,1,38,25,82,10,27,21,16,50,6,389,13,89,279,328,301,0]),([w6,w5,w1,w17,w23,w2,w3,w4],[81,9,296,23,5,2,16,3,11,17,85,4,24,89,0]),([w6,w5,w1,w0,w227,w2,w3,w4],[302,1,20,17,7,8,10,3,12,85,16,5,4,15,94,295,95,92]),([w6,w5,w1,w0,w23,w14,w3,w4],[298,21,2,14,22,23,24,85,5,9,26,10,11,4,15,320,88,80,327,0]),([w6,w5,w1,w0,w235,w2,w3,w4],[301,3,7,6,23,13,1,4,12,16,5,85,298,15,95,100,91,92]),([w6,w5,w1,w0,w80,w14,w3,w4],[333,3,7,10,15,23,21,4,85,1,298,88,5,14,9,80,92]),([w6,w5,w1,w11,w2,w44,w3,w4],[82,81,5,1,16,80,58,27,86,10,6,22,318,88]),([w6,w5,w1,w11,w2,w69,w3,w4],[82,81,9,1,16,37,5,80,22,15,297,91,88]),([w6,w5,w1,w0,w2,w261,w3,w4],[298,23,1,16,6,3,12,10,4,7,13,301,15,2,95,100,93,91,96,300]),([w6,w5,w1,w0,w134,w28,w3,w4],[304,3,10,16,12,32,1,23,4,30,318,80,22,15,9,21,31,166,92]),([w6,w5,w1,w0,w134,w2,w3,w4],[298,21,16,1,20,3,31,7,10,8,32,12,297,4,15,309,95,100,93,91,92]),([w6,w5,w1,w0,w28,w14,w3,w4],[304,3,10,16,30,1,32,23,4,318,80,22,14,9,21,88,90,92]),([w6,w5,w1,w17,w43,w2,w3,w4],[81,90,2,1,16,3,12,85,27,10,11,5,297,21]),([w6,w5,w1,w17,w2,w69,w3,w4],[82,81,4,1,7,15,18,80,297,3,2,5,91]),([w5,w1,w0,w8,w2,w32,w9,w4],[374,2,4,1,10,6,18,3,8,77,5,296,14,20,9,29,69,11,44,19,84,0]),([w6,w5,w1,w0,w2,w263,w3,w4],[82,15,3,7,4,13,80,28,1,298,16,9,96,91]),([w6,w5,w1,w8,w2,w81,w3,w4],[323,2,5,23,18,1,10,27,6,33,194,297,19,57,11,80,156,303,294]),([w6,w5,w1,w0,w14,w2,w153,w4],[81,9,40,23,7,21,1,3,298,26,12,32,4,10,16,309,297,112,89,0]),([w6,w5,w1,w119,w2,w69,w3,w4],[81,9,21,10,7,23,1,12,26,298,37,16,5,297,80,112,89,309,0]),([w6,w5,w1,w0,w91,w2,w3,w4],[82,7,5,1,8,297,27,16,31,80,96,15,91,100,0])]
noncomputable def mtop_G8x13:=[([w7,w1,w0,w10,w14,w2,w3,w4],[294,3,7,4,21,1,2,15,16,30,298,14,9,8,26,5,31,80,403,302,0]),([w5,w1,w0,w103,w2,w3,w4],[81,4,10,86,37,1,15,7,17,13,5,8,339,2,26,3,100,93,0]),([w5,w1,w17,w22,w2,w12,w3,w4],[87,81,4,11,5,16,3,7,8,19,83,12,18,310,0]),([w5,w1,w0,w79,w2,w12,w3,w4],[87,36,14,12,3,19,1,8,21,294,9,2,18,80,83,319,0]),([w5,w1,w0,w2,w12,w3,w4,w159],[81,4,10,7,35,11,1,18,310,12,2,19,73,83,87,319,0]),([w5,w1,w0,w2,w12,w3,w4,w35],[306,11,36,4,59,10,1,18,2,14,9,81,303,87,162,158,305,0]),([w6,w7,w0,w2,w9,w3,w152,w4],[294,3,12,9,8,7,13,85,4,117,20,300,284,15,24,80]),([w5,w1,w11,w0,w8,w32,w3,w4],[83,6,4,10,1,18,41,8,48,88,50,5,34,17,87,11,16,297,97,303,0])]
noncomputable def mtop_G8x14:=[([w7,w1,w0,w2,w12,w9,w3,w4],[294,3,9,6,12,8,28,1,2,19,22,4,14,316,80,101,0]),([w5,w1,w0,w8,w14,w12,w3,w4],[306,4,1,21,2,18,8,3,49,5,297,14,41,9,40,59,33,115]),([w5,w1,w0,w27,w2,w12,w3,w4],[14,306,11,17,1,10,2,5,18,26,83,4,9,303,97]),([w6,w7,w0,w2,w24,w3,w4],[9,28,2,15,8,244,13,103,11,1,22,80,424,20,3,12,4,14,6,85,390,0]),([w6,w5,w1,w0,w8,w2,w44,w9,w4],[4,1,19,5,8,18,6,10,3,69,20,47,14,9,29,81,294,92,373,345]),([w5,w1,w0,w8,w14,w67,w3,w4],[306,3,1,4,33,5,2,30,18,297,14,21,15,9,40,31,115,88]),([w6,w5,w1,w0,w8,w2,w3,w33,w4],[4,1,6,8,10,18,19,5,83,20,80,14,60,300,164,305,297,0]),([w13,w1,w11,w0,w2,w12,w3,w4],[10,309,7,21,1,11,27,6,45,18,169,22,35,80,83,118,84,183,315,0]),([w13,w1,w17,w0,w2,w12,w3,w4],[87,10,12,7,18,19,1,8,309,3,322,80,81,83,0]),([w13,w1,w0,w8,w2,w12,w3,w4],[306,11,21,4,1,10,2,8,18,6,9,33,299,3,17,35,84,87,0]),([w5,w1,w0,w2,w12,w3,w84,w4],[80,14,43,55,1,294,3,7,11,29,97,12,62,118,0]),([w5,w1,w0,w2,w12,w3,w73,w4],[87,51,7,14,18,1,10,12,3,19,4,11,97,310,84,298,0]),([w5,w1,w0,w2,w21,w63,w3,w4],[87,15,7,20,10,16,19,5,303,1,9,80,322,0]),([w6,w7,w25,w0,w2,w3,w4,w16],[80,15,14,5,8,7,310,1,21,13,2,30,308,16,340,85,0])]
noncomputable def mtop_G8x15:=[([w5,w1,w0,w10,w2,w3,w84,w4],[80,83,14,1,7,13,294,15,6,2,24,22,82]),([w5,w1,w0,w10,w2,w3,w73,w4],[82,83,4,15,7,13,1,51,80,14,39,91,84,298]),([w5,w1,w11,w0,w2,w21,w3,w4],[66,320,16,1,9,22,25,35,10,11,84,4,20,309,120,132,304,0]),([w5,w1,w17,w0,w2,w21,w3,w4],[81,4,10,7,25,15,18,1,322,32,310,20,3,84,0]),([w5,w1,w0,w8,w2,w21,w3,w4],[306,11,4,1,5,25,18,2,10,84,9,20,35,3,120,80,81,162,108,0]),([w5,w1,w121,w0,w2,w21,w3,w4],[75,56,60,15,81,7,35,310,1,3,322,84,0]),([w6,w7,w17,w22,w2,w3,w4],[25,7,12,17,20,2,251,5,16,252,250,133,11,24,1,4,13,317,81,86,295,427,0]),([w5,w1,w0,w8,w2,w104,w3,w4],[296,2,4,1,5,18,25,10,11,6,227,88,3,16,108,80,0]),([w5,w1,w0,w2,w57,w21,w3,w4],[294,10,15,3,36,4,35,19,1,9,2,22,20,40,320,120,84,313,0]),([w6,w5,w1,w25,w2,w44,w3,w4],[82,81,5,1,80,2,35,13,58,86,27,38,318]),([w6,w5,w1,w118,w2,w44,w3,w4],[81,20,1,296,5,23,19,2,16,86,58,6,80,318,89,0]),([w6,w5,w1,w41,w2,w81,w3,w4],[301,6,10,20,25,7,3,12,13,16,1,194,5,2,80,298,156]),([w6,w5,w1,w14,w2,w81,w3,w4],[294,3,33,1,14,23,10,12,7,21,297,80,5,31,90]),([w6,w5,w1,w211,w14,w2,w3,w4],[81,9,40,2,7,21,23,1,26,298,12,3,16,5,297,112,90,89,309]),([w6,w5,w1,w56,w14,w2,w3,w4],[81,90,1,2,16,27,85,12,26,10,3,5,297,21,112])]
noncomputable def mtop_G8x16:=[([w5,w1,w0,w2,w21,w3,w48,w4],[80,14,43,15,1,19,3,7,333,2,35,9,29,126,83,0]),([w5,w1,w0,w2,w21,w3,w4,w16],[80,15,7,3,294,19,71,8,2,22,120,30,126,313,0]),([w5,w1,w11,w0,w2,w12,w9,w3,w4],[14,1,6,10,7,5,22,45,83,4,9,80,84,322,376,294,320,358,0]),([w5,w1,w0,w2,w21,w3,w53,w4],[87,15,9,38,10,19,3,1,8,18,5,20,322,81,11,80,318,0]),([w5,w1,w0,w2,w21,w3,w4,w31],[87,15,7,20,16,1,19,10,11,32,309,313,80,126]),([w5,w1,w0,w8,w2,w12,w9,w3,w4],[14,29,2,1,6,11,5,9,4,3,84,19,97,108,138,316,0]),([w5,w1,w0,w2,w21,w144,w3,w4],[80,15,7,120,3,19,27,35,2,25,294,30,22,126,313,0]),([w5,w1,w11,w10,w2,w3,w4,w16],[80,7,21,27,130,42,25,3,16,2,22,294,5,106,178,0]),([w6,w1,w0,w29,w2,w3,w4],[157,7,25,5,54,255,17,11,89,16,1,27,307,24,129,354,95,92,0])]
noncomputable def mtop_G8x17:=[([w5,w0,w61,w2,w12,w3,w4],[81,118,18,5,2,10,1,7,12,27,83,55,80,96,376,0]),([w5,w1,w0,w2,w12,w3,w4,w158],[81,4,10,7,11,1,18,12,310,6,2,83,19,66,87,132,319,316]),([w5,w0,w62,w2,w12,w3,w4],[81,118,10,62,5,2,1,7,12,27,83,19,80,96,316,0]),([w5,w1,w17,w2,w12,w3,w4,w31],[87,81,4,7,10,18,12,1,11,19,32,322,3,0]),([w6,w7,w1,w0,w2,w3,w73,w4],[82,8,15,7,3,13,4,18,51,1,80,11,104,14,129,298]),([w6,w7,w1,w0,w2,w3,w74,w4],[314,7,3,12,32,8,1,33,4,2,24,14,104,109,80,101,154,89,0]),([w5,w1,w0,w26,w2,w3,w4,w16],[80,20,15,7,3,13,161,28,2,8,326,9,30,22,314,0]),([w5,w1,w0,w26,w2,w3,w4,w31],[82,83,14,7,1,13,15,309,80,20,91,86,171]),([w7,w1,w0,w2,w21,w3,w4],[120,7,15,3,19,28,2,8,4,16,101,20,80,320,9,1,11,313,310,93,306,0]),([w5,w1,w0,w30,w2,w12,w3,w4],[87,28,9,2,12,19,8,14,80,16,11,26,6,316,306,93,84,313,0]),([w6,w7,w0,w23,w2,w3,w4],[20,2,7,17,8,82,1,16,11,5,296,24,103,6,249,395,81,9,91,139,0]),([w6,w7,w0,w22,w2,w9,w3,w4],[316,13,2,14,6,1,12,8,7,11,5,24,85,20,4,9,82,295,317,0]),([w6,w7,w0,w39,w2,w3,w4],[14,3,7,42,8,1,49,16,321,28,2,80,103,11,20,298,4,9,85,299,245,0]),([w6,w5,w1,w25,w0,w8,w2,w9,w4],[20,1,2,44,19,5,8,29,60,4,7,14,9,6,38,81,409,348,83,141])]
noncomputable def mtop_G8x18:=[([w6,w5,w1,w0,w30,w8,w2,w3,w4],[25,28,2,9,19,11,6,83,80,20,4,14,34,16,144,281,84,85,327,0]),([w7,w1,w11,w10,w2,w3,w4],[130,7,5,12,16,6,188,3,2,133,9,1,8,15,24,294,17,84,323,302,0]),([w7,w1,w0,w10,w2,w9,w3,w4],[294,4,15,3,6,1,28,22,13,7,9,2,80,24,300,0]),([w5,w1,w0,w10,w30,w2,w3,w4],[82,28,15,9,2,13,8,26,80,312,14,16,302,93,84,0]),([w5,w1,w0,w19,w2,w3,w4,w278],[81,1,4,396,2,12,10,7,21,3,13,23,26,145]),([w6,w5,w0,w61,w8,w2,w3,w4],[81,296,20,25,6,1,11,10,2,55,4,86,5,80,89,85]),([w6,w5,w0,w62,w8,w2,w3,w4],[81,348,11,20,1,10,23,6,2,86,19,4,5,80,89,85]),([w6,w5,w0,w228,w8,w2,w3,w4],[81,296,20,25,6,10,1,11,2,19,4,86,5,80,89,85])]
noncomputable def mtop_G8x19:=[([w7,w0,w10,w22,w2,w3,w4],[122,15,7,17,14,16,267,1,5,24,2,9,8,13,133,295,298,300,302,0]),([w7,w1,w0,w26,w2,w3,w4],[148,7,15,3,13,4,2,16,5,8,295,1,17,80,9,302,294,88,93,101,0]),([w6,w1,w0,w8,w2,w49,w3,w4],[317,2,5,1,18,8,19,3,11,33,131,4,17,6,323,88,379,0]),([w6,w7,w1,w0,w8,w14,w3,w4],[317,3,19,5,33,1,8,2,18,4,9,30,12,15,14,21,34,304,85,88,0]),([w6,w7,w1,w0,w27,w2,w3,w4],[370,11,18,5,8,1,2,4,26,104,14,20,85,150,80,302,343,0]),([w6,w13,w1,w0,w28,w3,w4],[82,1,21,8,102,11,16,6,3,10,15,22,80,87,90,318,0]),([w6,w13,w1,w77,w2,w3,w4],[98,21,16,1,3,12,102,10,89,23,6,165,25,27,24,7,90,103,314]),([w6,w13,w1,w90,w2,w3,w4],[98,90,1,3,12,26,85,13,89,8,6,27,10]),([w6,w5,w1,w0,w8,w2,w9,w35],[296,2,23,18,5,19,1,4,17,29,11,9,6,3,44,14,10,305,90,394,345,0]),([w6,w5,w1,w90,w2,w9,w3,w4],[83,294,13,1,22,11,27,90,12,3,7,6,24,85,86,88]),([w6,w5,w1,w0,w145,w9,w3,w4],[83,294,20,2,1,29,23,12,22,6,4,24,13,90,89,0]),([w6,w5,w1,w123,w2,w9,w3,w4],[83,294,20,1,11,29,23,12,3,7,6,15,24,22,90,89,0]),([w5,w1,w0,w14,w2,w15,w3,w4],[315,4,2,40,23,32,1,3,12,18,14,84,9,21,10,97,352,294,80]),([w6,w7,w1,w11,w0,w2,w9,w3,w4],[9,1,8,28,22,6,12,7,11,24,294,20,4,15,82,85,80,0]),([w6,w7,w1,w17,w0,w2,w9,w3,w4],[12,4,8,3,7,13,85,5,82,20,15,9,24,22,294,307,104]),([w6,w7,w1,w0,w8,w2,w9,w3,w4],[2,9,1,8,5,19,11,20,3,101,4,14,6,386,325,294,327]),([w6,w13,w1,w17,w0,w2,w9,w3],[307,10,12,70,3,4,1,17,8,322,7,14,13,20,21,83,82,102,0]),([w6,w1,w0,w8,w2,w50,w3,w4],[296,2,21,1,19,18,8,3,6,10,11,4,33,323,17,88,131,92,0]),([w6,w5,w1,w0,w2,w44,w3,w4,w35],[4,1,19,57,18,8,10,3,82,20,17,14,9,86,303,305,81,296,345]),([w6,w5,w1,w0,w8,w9,w96,w4],[294,3,44,10,4,6,23,1,5,9,24,11,305,13,7,29,84,374,414,0])]
noncomputable def mtop_G8x20:=[([w5,w1,w0,w10,w8,w2,w9,w3,w4],[4,1,2,29,6,3,83,13,141,88,5,294,305,0]),([w5,w1,w0,w22,w2,w15,w3,w4],[87,5,12,17,14,2,13,8,80,18,325,11,110,81,136,319,0]),([w6,w13,w1,w11,w0,w8,w2,w3,w4],[1,8,18,6,27,10,17,113,16,21,82,89,387,86,102,296,0]),([w6,w13,w1,w0,w2,w94,w3,w4],[82,1,21,2,45,13,8,299,10,6,3,90,16,88,87,80,86,294]),([w6,w13,w1,w17,w0,w8,w2,w3,w4],[10,4,8,1,3,17,61,19,18,16,307,20,81,113,87,90,86,0]),([w5,w1,w0,w19,w8,w2,w4],[81,46,4,23,7,10,6,3,261,26,2,25,5,299,13,84,17,350,0]),([w5,w1,w0,w26,w8,w2,w3,w4],[81,4,10,1,17,5,3,37,23,13,16,83,148,2,25,404,339,312,294,0]),([w5,w1,w0,w2,w15,w9,w4],[46,48,63,23,11,4,22,201,3,29,294,12,18,6,325,10,25,84,358,80,81,138,319,0]),([w6,w13,w1,w0,w2,w3,w73],[82,1,21,102,14,11,7,13,3,8,10,15,18,6,80,87,304,305]),([w6,w13,w1,w0,w2,w3,w74],[98,2,40,102,12,4,23,7,1,3,154,33,25,10,307,24,82,113,103,89,314,311]),([w6,w5,w1,w0,w23,w8,w3,w4],[296,56,23,6,18,2,4,53,11,5,9,29,80,86,14,13,81,88,270,0]),([w6,w5,w1,w0,w2,w265,w3,w4],[83,14,2,1,5,19,17,23,343,26,3,303,4,34,36,95,94,84]),([w6,w5,w1,w0,w2,w264,w3,w4],[81,9,21,2,1,16,12,298,23,10,38,4,26,5,297,95,100,93,309]),([w6,w5,w1,w0,w2,w108,w3,w4],[81,4,10,23,17,32,1,3,19,16,86,297,317,25,95,345,0]),([w6,w5,w1,w0,w14,w27,w3,w4],[303,1,26,3,27,85,5,15,16,10,90,8,21,2,297,115,88]),([w6,w5,w1,w0,w2,w262,w3,w4],[82,2,15,5,1,8,13,298,16,80,7,14,96,301,100])]
noncomputable def mtop_G8x21:=[([w5,w1,w0,w10,w8,w14,w3,w4],[297,10,4,43,5,31,21,2,3,34,1,8,30,15,14,9,88,86,294,0]),([w5,w1,w0,w10,w27,w2,w3,w4],[83,14,10,37,1,17,5,16,23,350,36,2,25,3,82,115,312,0]),([w7,w1,w0,w8,w2,w32,w3,w4],[317,2,5,18,1,8,19,4,11,9,17,109,3,16,87,299,0]),([w6,w13,w1,w0,w2,w47,w4],[98,90,2,19,1,7,85,3,31,8,27,10,17,6,305,113,82]),([w6,w5,w1,w0,w2,w9,w47,w4],[294,3,10,19,7,8,1,5,90,24,22,27,6,11,305,85,84]),([w13,w1,w0,w10,w8,w2,w3,w4],[323,10,4,6,39,2,1,17,3,8,9,13,33,21,82,307,84,312,294,0]),([w6,w5,w1,w11,w0,w8,w9,w4],[83,46,22,23,9,50,6,29,24,43,48,15,25,34,11,5,305,19,12,92,361,373,0])]
noncomputable def mtop_G8x22:=[([w5,w1,w0,w19,w14,w2,w3,w4],[81,14,40,7,37,21,1,23,26,30,3,2,297,5,15,25,80,328,0]),([w5,w1,w25,w0,w2,w15,w3,w4],[83,4,6,10,1,23,13,301,35,2,81,12,319,84,110,97,0]),([w5,w1,w120,w0,w2,w15,w3,w4],[63,81,13,1,4,10,301,11,23,6,319,12,110,83,84,0]),([w5,w1,w0,w8,w2,w32,w9,w3,w4],[9,2,29,1,6,8,3,11,19,4,14,20,5,84,97,108,138,325,0]),([w5,w1,w0,w14,w2,w237,w3,w4],[294,3,10,36,4,1,21,15,2,18,9,32,297,14,40,8,84,90,88]),([w6,w7,w0,w14,w2,w3,w4,w16],[304,3,7,14,8,12,308,16,20,5,1,4,21,85,26,30,22,80]),([w6,w5,w1,w17,w30,w2,w3,w4],[83,14,85,13,5,16,11,12,17,23,2,25,302,26,4,10,89,81,327,0]),([w6,w5,w1,w0,w8,w2,w24,w4],[296,56,23,6,18,3,4,11,19,9,29,5,80,14,34,90,84,203,86,336,0]),([w6,w5,w1,w0,w8,w2,w40,w4],[296,2,18,5,23,1,19,4,29,11,9,80,14,6,10,83,90,84,164,305,0]),([w6,w7,w1,w0,w28,w3,w4],[82,8,15,5,1,16,104,3,11,6,80,27,22,85,304,330,0]),([w6,w7,w1,w77,w2,w3,w4],[109,7,5,89,104,8,6,12,16,24,165,27,1,85,101,299,308,0]),([w6,w7,w1,w90,w2,w3,w4],[109,186,5,85,12,7,3,89,13,4,101,86])]
noncomputable def mtop_G8x23:=[([w13,w1,w0,w26,w2,w3,w4],[161,2,15,7,13,3,10,16,4,311,1,25,17,9,113,82,88,326,0]),([w5,w1,w0,w19,w22,w2,w3,w4],[82,12,5,2,17,8,7,295,27,26,13,80,123,24,307,145,0]),([w5,w1,w0,w23,w12,w3,w4],[87,14,7,5,11,18,19,12,2,80,9,8,306,6,17,93,398,316,0]),([w5,w1,w0,w28,w12,w3,w4],[87,5,1,41,16,27,97,10,11,3,6,195,19,18,22,318,0]),([w5,w1,w0,w2,w57,w3,w4],[46,4,15,2,28,198,13,22,6,10,294,8,36,3,108,300,11,93,329,91,320,313,0]),([w6,w7,w0,w22,w2,w3,w42,w4],[295,17,8,20,2,1,5,26,12,7,11,4,24,33,302,81,82,89,351,372,0]),([w6,w7,w1,w11,w0,w8,w2,w3,w4],[8,5,1,18,4,6,109,11,82,16,17,298,86,143,104,296,0]),([w6,w7,w1,w17,w0,w8,w2,w3,w4],[4,1,8,19,18,5,3,17,16,317,20,302,81,109,80,86,82,298,0]),([w6,w13,w1,w0,w8,w14,w3,w4],[304,3,10,12,33,1,19,23,35,4,30,296,18,90,9,34,21,84,0]),([w6,w13,w1,w0,w27,w2,w3,w4],[303,1,36,11,21,27,16,3,102,17,8,85,10,90,87,0]),([w5,w1,w0,w28,w136,w3,w4],[87,5,1,41,16,27,97,10,11,3,6,176,19,18,22,318,0])]
noncomputable def mtop_G8x24:=[([w5,w1,w0,w218,w2,w3,w4],[80,182,15,43,5,86,1,14,6,2,8,13,7,366,106]),([w5,w1,w0,w219,w2,w3,w4],[80,83,14,161,7,13,15,2,1,17,16,5,93,308,295]),([w5,w1,w11,w26,w2,w3,w4],[83,46,16,15,5,37,17,20,10,88,23,7,2,326,25,24,3,0]),([w5,w1,w0,w26,w132,w2,w3,w4],[81,148,2,7,24,26,25,13,80,17,15,27,161,83,0]),([w7,w1,w11,w0,w2,w12,w3,w4],[80,7,17,27,169,5,18,295,11,6,1,22,12,84,83,188,315,310,320,0]),([w7,w1,w17,w0,w2,w12,w3,w4],[80,4,7,19,18,1,12,8,17,5,295,3,418,81,83,315,0]),([w7,w1,w0,w8,w2,w12,w3,w4],[332,11,5,33,1,4,19,8,18,3,9,17,2,299,81,111,80,0]),([w6,w1,w0,w125,w2,w3,w4],[89,1,53,23,22,37,21,268,10,16,12,27,307,11,6,25,7,328,48,82,107,92,347,387,311,0]),([w6,w5,w1,w0,w128,w2,w3,w4],[327,2,5,19,26,23,56,4,11,14,6,40,18,9,29,94,24,95,96,99,312,306,0]),([w6,w5,w1,w11,w0,w39,w3,w4],[80,7,9,21,10,25,320,16,5,30,90,347,89,82,86,298,338,0]),([w6,w5,w1,w0,w133,w2,w3,w4],[326,47,2,23,5,19,56,4,6,3,16,299,14,34,11,338,94,95,93,91,0]),([w6,w5,w1,w0,w8,w39,w3,w4],[296,56,3,34,5,23,18,2,4,9,21,29,80,14,86,16,90,377,88,0]),([w6,w5,w1,w11,w8,w44,w3,w4],[83,4,6,10,346,23,1,3,48,18,78,34,17,5,88,80,297,305,373]),([w6,w5,w1,w0,w27,w70,w3,w4],[83,4,10,17,2,16,5,1,343,23,36,3,303,80,115,89]),([w6,w5,w1,w0,w236,w2,w3,w4],[81,90,2,1,16,12,27,85,10,38,297,21,5,95,92]),([w6,w5,w1,w0,w234,w2,w3,w4],[301,2,5,13,1,20,7,16,8,12,6,10,298,4,15,38,96,95,100,93,91,300]),([w6,w5,w1,w0,w8,w43,w3,w4],[296,2,5,23,18,1,4,34,297,80,14,9,6,88,90,82,92]),([w6,w5,w1,w0,w27,w266,w3,w4],[83,14,10,17,16,5,1,23,343,3,36,4,2,80,303,115])]
noncomputable def mtop_G8x25:=[([w7,w1,w0,w10,w8,w2,w3,w4],[323,4,6,2,39,1,5,3,8,13,9,17,33,80,302,84,116,312,294,0]),([w5,w1,w0,w10,w28,w3,w4],[82,83,5,1,16,15,38,6,166,24,318,80,91]),([w5,w1,w0,w78,w2,w3,w4],[83,14,37,46,6,10,15,81,7,5,13,314,2,26,3,100,93,84,0]),([w13,w1,w0,w2,w21,w3,w4],[40,2,15,7,87,4,3,19,1,16,333,71,8,126,9,303,84,10,11,98,103,306,0]),([w6,w7,w1,w0,w2,w47,w4],[109,153,5,85,19,7,3,4,24,8,9,2,82,101,295,330]),([w6,w5,w1,w0,w14,w2,w40,w3,w4],[2,1,27,8,7,5,11,35,90,12,30,10,85,86,296,80,84]),([w6,w5,w1,w0,w43,w2,w40,w3,w4],[2,1,5,8,15,7,90,82,80,86,296,81]),([w13,w1,w11,w10,w2,w3,w4],[1,74,53,21,9,37,23,323,7,10,12,167,17,3,2,183,6,294,130,88,307,0]),([w5,w1,w0,w2,w241,w3,w4],[80,110,43,6,27,12,2,48,1,3,97,11,7,5,333,118,0]),([w5,w1,w0,w2,w137,w3,w4],[80,120,27,21,7,11,19,41,2,16,42,118,3,306,22,294,0]),([w5,w1,w0,w2,w244,w3,w4],[87,5,1,14,97,11,19,10,3,38,18,12,80,81,297,0]),([w5,w1,w0,w2,w139,w3,w4],[87,28,1,15,9,7,19,2,11,16,81,80,8,306,93,95,316,0]),([w5,w1,w0,w2,w72,w3,w4],[82,5,1,14,39,12,13,9,22,80,3,81,92,95,83,297,91,94,325,0]),([w5,w1,w0,w2,w63,w3,w4],[82,28,1,15,9,7,13,2,16,81,80,8,91,95,309,300,324,0]),([w6,w5,w0,w8,w2,w93,w3,w4],[323,2,5,23,18,4,1,10,6,3,33,19,196,11,297,85,80,152,294])]
noncomputable def mtop_G8x26:=[([w5,w1,w0,w26,w2,w9,w3,w4],[83,294,4,13,1,2,25,22,15,29,9,24,0]),([w13,w1,w0,w2,w12,w9,w3,w4],[294,29,9,2,12,8,3,1,19,322,14,4,22,36,87,98,0]),([w6,w1,w0,w2,w49,w3,w4],[131,2,41,5,25,47,289,6,1,3,16,13,298,296,11,17,300,95,96,91,99,299,0]),([w5,w1,w11,w10,w2,w9,w3,w4],[83,294,20,1,6,29,15,22,37,9,2,24,12,7,88,0]),([w5,w1,w0,w78,w2,w9,w3,w4],[83,294,4,2,29,15,6,1,23,9,25,24,3,13,119,300,0]),([w6,w7,w1,w0,w2,w94,w3,w4],[82,1,5,2,45,13,8,17,299,80,3,27,16,84,86,85,294,0]),([w5,w1,w0,w2,w57,w9,w3,w4],[9,29,31,2,294,3,6,28,4,13,300,1,15,23,25,11,119,0]),([w6,w1,w0,w2,w50,w3,w4],[90,2,43,1,19,276,21,11,10,25,6,53,299,34,18,17,94,393,96,92,84,342,0]),([w6,w13,w1,w0,w8,w2,w9,w3,w4],[2,29,20,8,1,3,19,6,11,102,98,4,14,90,319,294,304]),([w6,w5,w1,w77,w2,w3,w4,w16],[314,3,7,23,12,21,56,5,22,308,9,15,29,16,24,30,80,304,84,94,165,99,0]),([w6,w5,w1,w0,w28,w3,w4,w279],[305,1,20,16,3,31,6,10,25,19,82,22,4,9,318,330,90,86,0]),([w6,w5,w1,w0,w28,w3,w4,w75],[81,9,1,23,6,10,3,31,330,38,17,4,82,318,88,90,86,305,0]),([w13,w1,w0,w10,w2,w9,w3,w4],[294,10,4,15,3,6,36,9,22,13,1,311,14,29,24,82,0]),([w5,w1,w0,w2,w21,w9,w3,w4],[294,29,15,3,9,2,25,19,22,28,1,4,20,10,11,7,32,80,84,105,300,0]),([w6,w5,w1,w0,w2,w47,w275,w4],[81,9,10,23,6,1,19,330,31,17,3,4,5,22,80,0])]
noncomputable def mtop_G8x27:=[([w5,w1,w10,w2,w3,w33,w4],[82,1,5,15,14,7,13,39,2,86,80,8,6,3,294,114,0]),([w5,w1,w10,w2,w9,w3,w33,w4],[9,294,1,15,2,28,22,13,6,7,3,300,20,24,80,119,0]),([w6,w5,w0,w61,w2,w9,w3,w4],[83,85,15,23,10,4,2,1,52,376,6,12,14,24,34,5,89,80,81,296]),([w6,w5,w0,w62,w2,w9,w3,w4],[83,85,15,23,10,4,2,1,38,316,6,12,14,24,13,5,89,80,81,348]),([w6,w5,w1,w0,w2,w47,w53,w4],[81,9,10,23,6,330,1,19,31,3,17,4,5,80,92,0]),([w6,w5,w0,w232,w2,w9,w3,w4],[83,294,20,1,13,23,22,12,6,3,7,4,15,24,85,89,80,99]),([w5,w1,w0,w10,w8,w2,w3,w4,w16],[4,21,2,25,34,3,29,5,33,14,9,80,377,116,83,312,0]),([w5,w1,w0,w10,w8,w2,w3,w4,w31],[4,1,32,39,13,10,83,14,6,82,383,323,328,312,297,0]),([w7,w0,w22,w2,w12,w3,w4],[80,41,7,17,27,5,16,2,8,260,1,19,11,332,18,81,83,295,316,0])]
noncomputable def mtop_G8x28:=[([w5,w1,w0,w2,w15,w3,w4,w280],[365,11,63,13,4,1,10,12,23,3,319,14,9,17,2,97,136,110,95,0]),([w6,w7,w0,w22,w8,w2,w3,w4],[317,5,8,2,18,19,1,4,11,33,17,20,80,86,302,81,247,0]),([w6,w5,w1,w0,w2,w3,w155,w4],[294,56,3,12,7,21,23,32,22,4,9,29,2,15,33,24,304,91,96,93,0]),([w6,w5,w1,w0,w2,w3,w51,w4],[83,14,1,23,45,7,50,10,6,24,5,9,311,25,11,22,93,294,91,0]),([w6,w5,w1,w0,w2,w3,w274,w4],[81,9,10,23,6,330,1,3,19,31,38,17,4,5,92]),([w6,w5,w1,w17,w2,w3,w33,w4],[82,86,4,1,51,8,15,13,7,80,18,14,91,106,294,298]),([w6,w5,w1,w0,w2,w3,w276,w4],[81,20,25,10,367,12,6,33,1,2,86,22,4,100,93,99]),([w5,w1,w0,w8,w14,w32,w3,w4],[296,2,4,21,1,18,34,3,10,32,33,9,88,41,14,49,59,315,115]),([w6,w5,w1,w122,w2,w3,w33,w4],[83,294,4,10,23,12,7,1,13,50,15,6,22,80,0]),([w5,w1,w0,w27,w2,w92,w3,w4],[306,11,14,17,1,10,2,5,18,26,97,4,303]),([w6,w13,w1,w0,w2,w3,w73,w4],[82,8,15,3,7,10,13,18,1,102,14,11,80,87,304,305]),([w13,w1,w0,w8,w2,w32,w3,w4],[296,2,21,4,1,10,11,6,8,18,9,113,16,3,17,19,87,299,0]),([w6,w13,w1,w0,w2,w3,w74,w4],[314,3,7,23,12,10,1,311,33,98,2,4,40,92]),([w6,w5,w1,w0,w8,w2,w9,w47,w4],[9,1,2,8,5,19,29,11,20,3,374,4,14,6,84,90,296]),([w6,w5,w0,w2,w93,w9,w3,w4],[294,3,31,9,1,23,6,22,13,300,12,85,7,5,4,15,152,80])]
noncomputable def mtop_D8:=(BN (BN (BN (BN (BL mtop_G8x0) (BN (BL mtop_G8x1) (BL mtop_G8x2))) (BN (BN (BL mtop_G8x3) (BL mtop_G8x4)) (BN (BL mtop_G8x5) (BL mtop_G8x6)))) (BN (BL mtop_G8x7) (BN (BN (BN (BL mtop_G8x8) (BL mtop_G8x9)) (BL mtop_G8x10)) (BN (BN (BL mtop_G8x11) (BL mtop_G8x12)) (BL mtop_G8x13))))) (BN (BN (BN (BN (BL mtop_G8x14) (BL mtop_G8x15)) (BN (BL mtop_G8x16) (BL mtop_G8x17))) (BN (BN (BL mtop_G8x18) (BL mtop_G8x19)) (BN (BL mtop_G8x20) (BL mtop_G8x21)))) (BN (BN (BL mtop_G8x22) (BN (BN (BL mtop_G8x23) (BL mtop_G8x24)) (BL mtop_G8x25))) (BN (BL mtop_G8x26) (BN (BL mtop_G8x27) (BL mtop_G8x28))))))
set_option maxHeartbeats 0 in theorem mtop_C8x0 : K false mtop_T mtop_t 7 mtop_D7 mtop_G8x0 = true := rfl
set_option maxHeartbeats 0 in theorem mtop_C8x1 : K false mtop_T mtop_t 7 mtop_D7 mtop_G8x1 = true := rfl
set_option maxHeartbeats 0 in theorem mtop_C8x2 : K false mtop_T mtop_t 7 mtop_D7 mtop_G8x2 = true := rfl
set_option maxHeartbeats 0 in theorem mtop_C8x3 : K false mtop_T mtop_t 7 mtop_D7 mtop_G8x3 = true := rfl
set_option maxHeartbeats 0 in theorem mtop_C8x4 : K false mtop_T mtop_t 7 mtop_D7 mtop_G8x4 = true := rfl
set_option maxHeartbeats 0 in theorem mtop_C8x5 : K false mtop_T mtop_t 7 mtop_D7 mtop_G8x5 = true := rfl
set_option maxHeartbeats 0 in theorem mtop_C8x6 : K false mtop_T mtop_t 7 mtop_D7 mtop_G8x6 = true := rfl
set_option maxHeartbeats 0 in theorem mtop_C8x7 : K false mtop_T mtop_t 7 mtop_D7 mtop_G8x7 = true := rfl
set_option maxHeartbeats 0 in theorem mtop_C8x8 : K false mtop_T mtop_t 7 mtop_D7 mtop_G8x8 = true := rfl
set_option maxHeartbeats 0 in theorem mtop_C8x9 : K false mtop_T mtop_t 7 mtop_D7 mtop_G8x9 = true := rfl
set_option maxHeartbeats 0 in theorem mtop_C8x10 : K false mtop_T mtop_t 7 mtop_D7 mtop_G8x10 = true := rfl
set_option maxHeartbeats 0 in theorem mtop_C8x11 : K false mtop_T mtop_t 7 mtop_D7 mtop_G8x11 = true := rfl
set_option maxHeartbeats 0 in theorem mtop_C8x12 : K false mtop_T mtop_t 7 mtop_D7 mtop_G8x12 = true := rfl
set_option maxHeartbeats 0 in theorem mtop_C8x13 : K false mtop_T mtop_t 7 mtop_D7 mtop_G8x13 = true := rfl
set_option maxHeartbeats 0 in theorem mtop_C8x14 : K false mtop_T mtop_t 7 mtop_D7 mtop_G8x14 = true := rfl
set_option maxHeartbeats 0 in theorem mtop_C8x15 : K false mtop_T mtop_t 7 mtop_D7 mtop_G8x15 = true := rfl
set_option maxHeartbeats 0 in theorem mtop_C8x16 : K false mtop_T mtop_t 7 mtop_D7 mtop_G8x16 = true := rfl
set_option maxHeartbeats 0 in theorem mtop_C8x17 : K false mtop_T mtop_t 7 mtop_D7 mtop_G8x17 = true := rfl
set_option maxHeartbeats 0 in theorem mtop_C8x18 : K false mtop_T mtop_t 7 mtop_D7 mtop_G8x18 = true := rfl
set_option maxHeartbeats 0 in theorem mtop_C8x19 : K false mtop_T mtop_t 7 mtop_D7 mtop_G8x19 = true := rfl
set_option maxHeartbeats 0 in theorem mtop_C8x20 : K false mtop_T mtop_t 7 mtop_D7 mtop_G8x20 = true := rfl
set_option maxHeartbeats 0 in theorem mtop_C8x21 : K false mtop_T mtop_t 7 mtop_D7 mtop_G8x21 = true := rfl
set_option maxHeartbeats 0 in theorem mtop_C8x22 : K false mtop_T mtop_t 7 mtop_D7 mtop_G8x22 = true := rfl
set_option maxHeartbeats 0 in theorem mtop_C8x23 : K false mtop_T mtop_t 7 mtop_D7 mtop_G8x23 = true := rfl
set_option maxHeartbeats 0 in theorem mtop_C8x24 : K false mtop_T mtop_t 7 mtop_D7 mtop_G8x24 = true := rfl
set_option maxHeartbeats 0 in theorem mtop_C8x25 : K false mtop_T mtop_t 7 mtop_D7 mtop_G8x25 = true := rfl
set_option maxHeartbeats 0 in theorem mtop_C8x26 : K false mtop_T mtop_t 7 mtop_D7 mtop_G8x26 = true := rfl
set_option maxHeartbeats 0 in theorem mtop_C8x27 : K false mtop_T mtop_t 7 mtop_D7 mtop_G8x27 = true := rfl
set_option maxHeartbeats 0 in theorem mtop_C8x28 : K false mtop_T mtop_t 7 mtop_D7 mtop_G8x28 = true := rfl
theorem mtop_I8 : LevelNT false mtop_T 8 mtop_D8 := (LN (LN (LN (LN (LL mtop_B mtop_W mtop_I7 mtop_C8x0) (LN (LL mtop_B mtop_W mtop_I7 mtop_C8x1) (LL mtop_B mtop_W mtop_I7 mtop_C8x2))) (LN (LN (LL mtop_B mtop_W mtop_I7 mtop_C8x3) (LL mtop_B mtop_W mtop_I7 mtop_C8x4)) (LN (LL mtop_B mtop_W mtop_I7 mtop_C8x5) (LL mtop_B mtop_W mtop_I7 mtop_C8x6)))) (LN (LL mtop_B mtop_W mtop_I7 mtop_C8x7) (LN (LN (LN (LL mtop_B mtop_W mtop_I7 mtop_C8x8) (LL mtop_B mtop_W mtop_I7 mtop_C8x9)) (LL mtop_B mtop_W mtop_I7 mtop_C8x10)) (LN (LN (LL mtop_B mtop_W mtop_I7 mtop_C8x11) (LL mtop_B mtop_W mtop_I7 mtop_C8x12)) (LL mtop_B mtop_W mtop_I7 mtop_C8x13))))) (LN (LN (LN (LN (LL mtop_B mtop_W mtop_I7 mtop_C8x14) (LL mtop_B mtop_W mtop_I7 mtop_C8x15)) (LN (LL mtop_B mtop_W mtop_I7 mtop_C8x16) (LL mtop_B mtop_W mtop_I7 mtop_C8x17))) (LN (LN (LL mtop_B mtop_W mtop_I7 mtop_C8x18) (LL mtop_B mtop_W mtop_I7 mtop_C8x19)) (LN (LL mtop_B mtop_W mtop_I7 mtop_C8x20) (LL mtop_B mtop_W mtop_I7 mtop_C8x21)))) (LN (LN (LL mtop_B mtop_W mtop_I7 mtop_C8x22) (LN (LN (LL mtop_B mtop_W mtop_I7 mtop_C8x23) (LL mtop_B mtop_W mtop_I7 mtop_C8x24)) (LL mtop_B mtop_W mtop_I7 mtop_C8x25))) (LN (LL mtop_B mtop_W mtop_I7 mtop_C8x26) (LN (LL mtop_B mtop_W mtop_I7 mtop_C8x27) (LL mtop_B mtop_W mtop_I7 mtop_C8x28))))))
noncomputable def mtop_G9x0:=[([w6,w5,w1,w25,w0,w2,w3,w4,w16],[80,15,14,21,10,25,7,310,13,2,5,30,106,308,16,340,94,193,99,0]),([w6,w5,w1,w11,w0,w8,w3,w4],[83,6,20,25,10,181,45,18,1,34,24,11,19,5,92,16,17,143,362,297,305,0]),([w5,w1,w25,w0,w2,w12,w3,w4],[81,35,4,10,7,19,1,8,37,5,87,12,97,2,38,16,111,80,84,354,316,0]),([w6,w13,w1,w25,w0,w2,w3,w4],[89,23,1,30,38,10,35,87,20,2,13,193,12,16,6,328,102,25,4,21,280,81,103,128,92,98,99,340,311,0]),([w5,w1,w0,w2,w15,w3,w4],[46,4,2,5,62,12,242,13,10,17,3,8,84,110,6,97,11,149,93,0]),([w6,w5,w1,w0,w22,w2,w9,w3,w4],[316,13,14,6,23,7,10,12,85,2,11,5,24,4,91,127,94,81,317,0]),([w6,w5,w1,w0,w2,w3,w4,w159],[85,89,12,10,38,27,35,2,16,240,1,8,11,13,73,81,90,107,147,296,0]),([w6,w5,w1,w0,w2,w3,w4,w35],[90,2,1,19,27,158,31,57,85,10,11,36,8,18,305,96,92,84,107,94,303,0]),([w6,w5,w1,w0,w2,w106,w9,w3,w4],[294,3,9,23,6,12,1,22,34,11,85,7,5,4,15,40,2,84,127,86,80,300,0]),([w6,w5,w1,w0,w2,w70,w9,w3,w4],[294,10,4,23,7,6,3,45,28,1,19,22,80,14,2,84,357,105,89,0]),([w6,w5,w1,w0,w14,w2,w9,w3,w4],[294,3,29,9,31,8,2,22,28,1,4,14,20,12,7,10,40,11,32,92,304,105,84,108,300,320,0]),([w6,w5,w1,w0,w41,w2,w9,w3,w4],[294,29,3,9,31,23,6,7,28,1,4,2,13,300,12,15,11,105,108,117,0]),([w6,w13,w1,w0,w2,w3,w4,w45],[90,1,3,12,16,85,102,27,17,36,8,10,303,11,13,21,134,94,89,0])]
noncomputable def mtop_G9x1:=[([w6,w5,w1,w25,w0,w8,w2,w3,w4],[81,35,20,25,10,1,19,297,5,2,16,88,4,92,17,348,184,163,89,82,80,86,303,0]),([w6,w5,w1,w118,w0,w8,w2,w3,w4],[81,296,23,1,4,6,10,11,2,17,19,5,86,88,112,163,89,0]),([w6,w5,w1,w56,w2,w3,w4],[89,1,12,2,16,5,210,13,92,17,8,10,85,27,7,100,192,0]),([w6,w5,w1,w0,w8,w2,w259,w3,w4],[317,2,25,5,18,19,1,4,131,11,6,33,3,323,80,135,85,362]),([w6,w7,w1,w0,w2,w70,w3,w4],[82,8,5,1,16,45,101,2,7,27,3,80,13,17,125,86,94,294,343,0]),([w6,w7,w1,w0,w14,w2,w3,w4],[121,2,7,8,28,12,287,3,14,1,26,4,16,31,298,304,9,30,11,22,32,296,101,88,125,93,89,80,104,0]),([w5,w1,w0,w10,w14,w2,w3,w4],[88,4,10,7,21,37,3,8,1,298,26,32,15,14,40,30,39,333,82,9,2,297,86,303,116,80,403,0]),([w5,w1,w0,w10,w22,w2,w3,w4],[82,15,9,17,7,16,8,5,24,80,96,14,13,93,295,155,298,300,302,0]),([w6,w7,w0,w2,w3,w4,w16],[3,15,7,8,42,20,80,28,11,94,142,13,93,16,12,4,14,9,2,30,22,85,89,0]),([w6,w5,w1,w11,w0,w14,w2,w3,w4],[298,40,16,9,21,8,22,1,66,88,297,12,4,89,309,10,26,121,132,0]),([w6,w5,w1,w17,w0,w14,w2,w3,w4],[81,4,10,7,21,8,298,18,1,3,12,32,20,88,9,40,26,297,309,204,89,0]),([w6,w5,w1,w0,w8,w2,w44,w3,w4],[297,10,5,25,4,43,34,6,1,18,225,317,3,19,17,80,88,82,92,404,0]),([w6,w5,w1,w0,w8,w14,w2,w3,w4],[296,11,1,4,57,8,2,10,297,5,14,88,9,40,3,108,92,84,121,0]),([w6,w5,w1,w119,w0,w14,w2,w3,w4],[81,9,40,23,7,21,1,298,3,26,12,32,4,10,16,297,309,88,112,121,89,0])]
noncomputable def mtop_G9x2:=[([w6,w5,w1,w0,w22,w2,w3,w42,w4],[81,20,25,307,2,24,5,22,17,12,10,33,4,86,91,140,96,372,0]),([w6,w5,w1,w0,w8,w2,w9,w4],[37,20,1,44,19,43,5,294,23,10,6,11,202,3,18,22,317,138,25,34,29,84,0]),([w6,w5,w1,w0,w14,w2,w3,w48,w4],[333,3,43,23,4,21,12,2,47,1,29,85,5,15,9,304,80,84,94,124,81,0]),([w6,w5,w1,w0,w14,w2,w3,w4,w16],[304,3,7,10,12,90,27,21,16,30,308,8,80,5,26,22,85,84,124,0]),([w6,w5,w1,w0,w14,w2,w3,w53,w4],[304,10,4,32,23,1,3,12,18,297,80,15,9,21,30,38,31,84,89,92,0]),([w6,w5,w1,w0,w14,w2,w3,w4,w31],[296,7,10,8,12,11,32,1,2,90,27,328,35,26,16,80,84,124,86,0]),([w6,w5,w1,w0,w43,w2,w3,w4,w31],[82,7,90,1,11,32,8,80,2,26,16,15,296,132,86,0]),([w6,w5,w1,w0,w2,w40,w3,w4,w31],[82,8,15,90,2,32,1,24,13,80,11,7,296,147,81,0])]
noncomputable def mtop_G9x3:=[([w6,w5,w1,w0,w41,w8,w2,w3,w4],[323,2,4,57,10,23,1,6,18,3,33,197,297,19,11,88,108,303,294,0]),([w5,w1,w0,w10,w2,w3,w4,w45],[83,4,2,1,13,28,23,15,26,17,10,312,37,14,25,3,16,36,350,155,116,96,159,0]),([w6,w5,w1,w0,w2,w142,w3,w4],[85,84,12,7,3,40,103,1,8,4,34,9,2,81,88,80,0]),([w6,w5,w1,w0,w2,w24,w3,w4],[117,12,2,219,20,13,8,11,28,103,80,3,6,22,99,390,411,96,84,304,0]),([w6,w5,w1,w0,w2,w40,w3,w4],[2,9,29,12,82,8,5,1,7,90,11,35,80,24,14,86,13,147,20,4,6,10,300,85,84,92,305,0]),([w6,w5,w1,w0,w2,w47,w3,w4],[84,9,2,1,5,19,10,17,8,90,3,305,31,4,153,85,6,88,187,81,91,92,0]),([w5,w1,w0,w14,w2,w12,w3,w4],[14,40,84,7,37,21,18,1,298,3,8,32,12,2,26,333,4,87,9,10,49,297,303,111,80,81,97,151,314,0]),([w5,w1,w0,w2,w12,w3,w4,w45],[97,14,37,10,17,41,25,28,18,332,1,19,11,36,159,3,4,303,35,160,111,81,0]),([w6,w5,w1,w17,w22,w2,w3,w4],[85,89,12,10,27,5,16,2,3,7,8,17,11,272,24,13,81,94,317,0]),([w6,w5,w1,w0,w79,w2,w3,w4],[85,3,12,7,10,103,8,208,1,13,4,14,21,20,91,9,11,2,16,307,96,317,0]),([w5,w1,w0,w14,w2,w67,w3,w4],[88,4,10,7,3,21,189,2,26,12,1,32,298,40,8,30,333,22,16,87,297,303,80,112,151,314,0]),([w6,w5,w1,w0,w27,w3,w4],[2,15,20,1,17,92,10,162,32,16,90,4,13,83,85,8,3,14,11,36,191,95,150,0])]
noncomputable def mtop_G9x4:=[([w6,w13,w1,w0,w2,w70,w3,w4],[82,1,21,8,98,9,2,45,16,10,7,3,13,6,80,128,294,303,0]),([w6,w13,w1,w0,w14,w2,w3,w4],[2,40,7,8,4,275,21,31,124,3,85,1,26,309,9,30,16,88,304,12,10,11,22,35,121,98,128,89,82,102,296,0]),([w6,w5,w1,w25,w0,w2,w9,w3,w4],[83,14,29,23,12,2,1,316,6,24,73,7,4,30,13,311,105,117,89,147,92,81,294,0]),([w5,w1,w0,w22,w2,w12,w3,w4],[87,14,7,5,17,12,16,2,8,19,80,9,11,332,18,93,160,81,316,0]),([w6,w7,w1,w0,w2,w3,w4,w45],[85,180,3,12,28,16,104,8,20,26,4,14,302,11,13,137,89,370,343,0]),([w6,w5,w1,w0,w22,w8,w2,w3,w4],[317,25,5,43,11,19,4,17,18,2,9,80,20,56,14,34,86,214,135,94,0]),([w5,w1,w0,w19,w2,w3,w4],[1,4,21,2,15,262,6,10,38,13,3,8,86,12,26,88,123,106,93,114,0]),([w6,w7,w1,w25,w0,w2,w3,w4],[144,89,12,2,7,25,5,16,293,13,20,1,35,104,4,30,38,6,81,125,93,101,85,298,295,300,0]),([w6,w5,w1,w0,w23,w2,w3,w4],[157,2,7,17,8,20,271,16,6,103,22,5,296,24,81,11,91,95,92,99,395,0]),([w6,w5,w1,w0,w80,w2,w3,w4],[103,2,5,92,19,10,216,14,16,17,8,80,1,11,83,20,3,7,4,85,298,95,0]),([w6,w5,w1,w0,w39,w2,w3,w4],[121,2,7,8,20,42,16,220,3,49,103,80,21,11,299,298,99,95,96,92,294,0]),([w6,w5,w1,w0,w2,w109,w3,w4],[84,4,10,7,21,37,12,82,1,3,88,26,5,354,13,9,2,80,297,100,96,92,294,303,0]),([w6,w5,w1,w0,w28,w2,w3,w4],[20,1,82,3,23,5,10,92,50,16,6,80,172,22,318,25,11,86,95,175,99,0]),([w6,w5,w1,w0,w43,w2,w3,w4],[2,14,40,82,28,8,7,1,12,90,6,11,80,297,26,16,20,4,9,132,84,91,85,95,92,0]),([w6,w5,w1,w0,w2,w44,w3,w4],[82,1,14,16,5,8,45,13,3,9,22,80,81,92,86,297,91,95,94,84,357,0]),([w6,w5,w1,w0,w41,w2,w3,w4],[37,20,1,28,23,197,12,22,108,10,6,308,13,11,16,299,25,3,7,93,300,303,95,94,96,91,0]),([w6,w5,w1,w0,w2,w69,w3,w4],[82,28,1,8,15,9,16,2,13,80,7,81,297,91,95,132,84,300,303,0]),([w6,w5,w1,w0,w8,w2,w3,w4,w35],[296,2,23,1,4,18,57,19,10,11,9,33,3,158,14,84,305,90,135,131,86,92,0])]
noncomputable def mtop_G9x5:=[([w5,w1,w11,w0,w2,w12,w3,w4],[81,4,6,10,18,1,50,7,5,169,12,83,8,11,22,87,80,84,111,97,0]),([w5,w1,w17,w0,w2,w12,w3,w4],[81,4,10,18,32,1,19,8,7,17,58,12,87,83,80,322,111,84,97,0]),([w5,w1,w0,w8,w2,w12,w3,w4],[84,4,10,11,5,1,256,43,17,3,332,8,18,37,297,6,19,87,80,81,149,299,0]),([w6,w7,w0,w22,w2,w3,w4],[12,7,17,8,2,20,82,1,16,5,11,24,94,253,93,15,133,13,91,85,81,86,0]),([w6,w7,w1,w0,w2,w3,w53,w4],[82,8,5,1,15,104,3,13,27,11,38,80,18,6,137,81,94,304,330,0]),([w6,w7,w1,w0,w2,w3,w4,w31],[82,85,2,15,32,8,7,13,80,11,16,94,137,81,86,93,296,367,0]),([w6,w7,w1,w0,w2,w3,w42,w4],[109,7,4,2,5,104,12,6,8,33,140,1,24,3,367,94,101,137,89,295,314,0]),([w6,w7,w1,w0,w2,w3,w4,w75],[109,185,85,7,19,3,42,31,4,8,9,2,22,17,101,137,89,295,330,0])]
noncomputable def mtop_G9x6:=[([w5,w1,w0,w2,w12,w3,w48,w4],[80,170,43,5,2,41,19,97,1,14,6,11,3,62,7,333,0]),([w5,w1,w0,w2,w12,w3,w4,w16],[80,170,5,2,18,12,19,7,11,3,111,21,306,42,49,22,93,294,0]),([w5,w1,w0,w2,w12,w3,w53,w4],[87,14,1,5,97,10,11,19,3,38,18,12,81,80,297,0]),([w5,w1,w0,w2,w12,w3,w4,w31],[87,14,1,7,32,18,10,12,19,2,8,9,11,306,35,81,80,160,322,0]),([w5,w1,w0,w10,w2,w3,w48,w4],[80,83,168,14,6,2,13,1,15,7,8,5,43,333,0]),([w5,w1,w0,w10,w2,w3,w4,w16],[80,168,15,7,5,13,2,16,3,8,116,21,294,42,30,22,93,312,0]),([w5,w1,w0,w10,w2,w3,w53,w4],[82,83,14,10,38,1,13,5,15,39,6,80,352,114,95,0]),([w5,w1,w0,w10,w2,w3,w4,w31],[82,1,15,14,7,32,13,16,8,86,91,96,6,309,80,155,114,311,0]),([w7,w1,w0,w2,w12,w3,w4],[111,7,5,11,18,125,19,12,4,101,3,9,1,80,2,8,17,84,0]),([w6,w5,w1,w11,w0,w2,w3,w4,w16],[80,7,25,21,9,10,371,16,24,5,22,15,11,347,99,96,84,94,205,304,308,0]),([w6,w5,w1,w17,w0,w2,w3,w4,w16],[80,7,24,90,10,27,8,5,13,18,3,21,308,30,22,85,106,174,329,304,0]),([w6,w5,w1,w0,w8,w2,w3,w4,w16],[296,2,23,18,5,19,4,56,3,9,21,29,11,33,80,14,34,218,94,135,86,99,304,0]),([w6,w5,w1,w0,w8,w2,w3,w4,w31],[296,23,1,4,32,18,2,19,10,11,9,33,80,14,6,230,86,89,135,99,0])]
noncomputable def mtop_G9x7:=[([w6,w5,w1,w0,w2,w3,w42,w4,w16],[294,3,9,23,56,21,7,12,22,32,4,29,2,15,86,33,24,30,372,304,142,84,140,0]),([w6,w5,w1,w0,w2,w70,w3,w4,w45],[83,14,10,343,23,1,17,2,28,16,36,3,19,4,82,34,303,159,96,0]),([w6,w5,w1,w0,w2,w3,w53,w4,w75],[81,9,23,10,6,330,1,19,31,3,38,17,4,82,51,96,305,0]),([w6,w5,w1,w0,w2,w3,w42,w4,w31],[81,20,25,10,7,1,12,33,367,2,86,4,6,32,22,91,140,96,311,0]),([w6,w5,w1,w0,w14,w2,w3,w4,w45],[304,3,10,12,16,1,90,27,28,26,30,303,8,21,2,85,159,84,124,121,0]),([w6,w7,w1,w11,w0,w2,w3,w4],[157,89,45,6,25,7,16,243,11,4,1,5,101,24,22,17,88,125,86,93,104,85,298,302,0]),([w6,w7,w1,w17,w0,w2,w3,w4],[173,89,12,18,32,8,1,3,291,13,7,4,17,20,85,81,125,86,93,101,104,295,298,0]),([w6,w7,w1,w0,w8,w2,w3,w4],[131,2,5,25,290,1,17,3,33,19,4,11,296,104,88,18,6,101,125,92,89,80,85,0]),([w6,w5,w1,w0,w2,w141,w3,w4],[103,88,10,5,2,12,9,3,17,13,8,80,1,81,85,84,4,300,0]),([w5,w1,w0,w10,w8,w2,w3,w4],[88,4,10,17,37,163,1,5,3,8,43,86,13,323,6,2,39,82,80,297,0]),([w7,w1,w0,w10,w2,w3,w4],[116,15,39,5,13,7,4,2,125,3,1,17,109,9,133,8,80,0]),([w6,w5,w1,w11,w0,w8,w2,w3,w4],[81,46,4,6,10,50,181,17,88,5,83,11,143,92,297,296,84,80,303,0]),([w6,w5,w1,w0,w2,w94,w3,w4],[84,4,2,1,19,17,10,82,3,213,8,6,45,80,16,357,88,92,99,0]),([w6,w5,w1,w17,w0,w8,w2,w3,w4],[81,4,10,23,1,32,17,3,19,297,16,86,25,317,85,88,204,89,82,92,0]),([w6,w13,w1,w0,w2,w9,w3,w4],[2,29,12,274,4,127,8,42,11,13,36,85,1,294,3,14,22,24,92,311,20,10,117,89,82,98,102,0]),([w6,w5,w1,w25,w0,w14,w2,w3,w4],[81,9,40,23,2,7,21,1,298,12,26,4,35,38,16,5,297,88,309,184,121,89,0]),([w6,w5,w1,w0,w28,w3,w4],[20,1,3,82,23,5,10,15,16,92,50,6,80,22,25,172,11,86,95,175,99,0]),([w6,w5,w1,w77,w2,w3,w4],[84,89,16,1,12,6,92,10,8,27,24,5,7,88,93,100,235,99,0]),([w6,w5,w1,w90,w2,w3,w4],[84,89,1,10,8,6,12,26,13,85,27,5,7,92,88,100,186,86,0]),([w6,w5,w1,w0,w2,w47,w4],[84,4,2,1,5,19,7,10,17,8,90,3,31,153,88,9,6,81,85,187,91,0])]
noncomputable def mtop_G9x8:=[([w6,w5,w0,w61,w2,w3,w4],[103,89,12,16,2,52,8,212,24,1,10,5,81,4,11,34,86,0]),([w6,w5,w0,w62,w2,w3,w4],[103,89,12,16,2,38,8,241,13,1,10,5,81,4,11,86,0]),([w6,w5,w1,w0,w14,w2,w69,w3,w4],[328,7,1,14,21,23,2,10,12,26,32,30,297,25,80,4,22,16,31,298,88,0]),([w6,w5,w1,w0,w41,w14,w2,w3,w4],[294,3,40,33,23,4,1,2,12,7,21,297,14,5,31,88,121,0]),([w6,w5,w1,w0,w14,w2,w3,w156,w4],[304,40,14,3,33,23,1,12,5,2,297,21,26,4,9,30,31,84,0]),([w6,w13,w1,w11,w0,w2,w3,w4],[89,45,23,22,1,10,6,282,205,21,11,16,4,24,98,82,25,7,311,86,103,84,128,102,99,347,309,0]),([w6,w13,w1,w17,w0,w2,w3,w4],[89,1,13,18,278,10,12,4,21,90,7,3,8,82,85,20,61,17,81,86,311,128,174,98,102,309,0]),([w6,w13,w1,w0,w8,w2,w3,w4],[2,23,1,4,21,19,43,317,10,6,3,277,135,11,17,102,25,18,34,84,82,98,128,92,103,89,99,0]),([w5,w1,w11,w10,w2,w3,w4],[88,46,7,5,37,27,16,96,24,6,130,2,10,3,12,86,8,178,0]),([w6,w5,w1,w0,w22,w14,w2,w3,w4],[317,7,23,11,21,4,12,2,26,85,5,30,298,15,9,10,16,80,124,94,86,320,0]),([w6,w5,w1,w0,w14,w2,w143,w3,w4],[304,3,7,40,14,21,23,85,12,16,4,30,298,5,26,80,124,0]),([w6,w5,w1,w0,w30,w2,w3,w4],[144,28,25,12,20,2,13,269,6,11,103,26,408,86,16,91,84,99,362,0]),([w5,w1,w0,w26,w2,w3,w4],[4,10,15,7,17,2,39,83,13,8,32,1,148,3,88,171,93,114,0]),([w13,w1,w0,w2,w12,w3,w4],[170,2,21,7,18,1,11,19,128,4,12,6,9,10,98,3,8,35,87,84,0]),([w6,w5,w1,w0,w8,w14,w3,w4],[37,20,1,21,43,223,228,3,34,10,31,317,25,32,30,297,12,19,18,2,40,92,57,304,86,0]),([w6,w5,w1,w0,w27,w2,w3,w4],[14,2,1,32,92,162,10,17,16,90,11,303,85,4,150,8,20,3,36,83,191,95,91,84,0]),([w13,w1,w0,w10,w2,w3,w4],[168,39,15,6,10,13,7,17,4,113,8,1,9,3,2,167,128,21,82,88,0]),([w5,w1,w0,w2,w21,w3,w4],[40,7,11,4,15,19,35,8,120,1,2,5,16,84,20,126,9,10,22,3,151,93,0])]
noncomputable def mtop_G9x9:=[([w6,w13,w1,w0,w2,w3,w53,w4],[82,1,8,21,14,38,102,10,13,3,15,11,18,6,80,87,134,304,305,0]),([w6,w13,w1,w0,w2,w3,w4,w31],[82,1,90,2,15,8,7,61,13,11,16,6,87,134,296,311,0]),([w6,w13,w1,w0,w2,w3,w42,w4],[98,10,4,21,2,102,12,1,7,23,140,33,25,3,307,24,6,113,134,94,89,314,311,0]),([w6,w13,w1,w0,w2,w3,w4,w75],[98,85,3,19,90,26,1,31,8,27,22,10,2,17,6,305,113,134,94,89,0]),([w6,w5,w1,w0,w2,w9,w3,w4,w16],[294,3,12,10,7,8,42,90,27,22,13,85,5,2,24,30,80,142,119,127,86,117,0]),([w6,w5,w1,w11,w0,w2,w9,w3,w4],[83,14,29,23,45,6,50,1,7,24,5,311,11,22,25,9,105,117,85,80,84,294,298,0]),([w6,w5,w1,w17,w0,w2,w9,w3,w4],[83,4,10,15,8,1,13,22,322,32,3,85,20,12,7,14,24,29,51,92,105,89,81,307,294,0]),([w6,w100,w1,w0,w2,w3,w4,w31],[82,90,1,2,32,15,8,13,7,11,16,80,231,296,311,0]),([w6,w5,w1,w0,w2,w9,w3,w4,w31],[311,12,1,2,85,10,7,8,32,90,27,6,24,22,13,91,322,119,127,81,296,0]),([w6,w5,w1,w0,w8,w2,w9,w3,w4],[37,29,20,25,6,19,1,11,202,5,138,3,92,84,386,305,10,34,357,83,105,117,85,108,304,0]),([w6,w5,w1,w0,w2,w9,w3,w4,w75],[294,3,10,31,7,8,6,27,1,19,90,22,305,11,85,84,119,127,117,0]),([w6,w5,w1,w122,w0,w2,w9,w3,w4],[83,294,20,25,2,29,12,6,22,1,4,15,24,13,105,117,89,0]),([w5,w1,w0,w10,w2,w9,w3,w4],[4,10,15,37,23,7,28,294,6,13,1,22,9,311,3,24,29,82,14,2,25,36,105,300,141,80,86,84,0]),([w5,w1,w0,w2,w12,w9,w3,w4],[14,29,37,25,12,28,294,6,11,7,1,19,9,316,22,105,3,4,87,10,36,322,201,81,80,84,0]),([w6,w5,w1,w0,w2,w3,w4,w158],[85,89,12,10,27,6,2,7,16,211,1,11,8,13,66,81,90,107,132,296,0]),([w6,w5,w1,w17,w2,w3,w4,w31],[85,89,12,10,27,7,2,3,16,32,8,1,11,233,61,13,81,90,296,0])]
noncomputable def mtop_G9x10:=[([w6,w7,w1,w0,w2,w9,w3,w4],[117,12,2,28,8,285,9,11,13,1,4,14,24,7,6,294,20,85,3,22,300,93,89,80,101,0]),([w6,w5,w1,w0,w2,w3,w84,w4],[85,3,12,7,29,103,92,6,83,20,8,1,4,14,13,11,43,80,114,0]),([w6,w5,w1,w0,w2,w3,w73,w4],[4,10,12,3,7,82,23,1,51,92,50,13,80,15,305,25,237,14,11,18,304,100,86,84,410,0]),([w5,w1,w0,w8,w2,w32,w3,w4],[88,4,10,6,11,43,206,1,17,3,317,8,5,18,19,37,297,87,80,112,149,299,0]),([w6,w5,w1,w0,w2,w3,w74,w4],[84,4,2,40,92,12,32,1,238,7,8,3,14,311,88,10,33,154,314,93,96,91,0]),([w6,w5,w1,w0,w2,w3,w33,w4],[82,1,14,7,8,5,15,13,18,80,11,86,6,147,305,91,92,320,0]),([w6,w5,w1,w0,w2,w9,w3,w152,w4],[294,3,12,29,9,6,23,22,85,13,4,7,5,15,24,300,221,127,80,0]),([w6,w5,w1,w0,w2,w9,w3,w33,w4],[305,12,1,9,28,23,13,11,7,6,10,14,316,4,24,91,119,80,92,294,0]),([w6,w5,w1,w0,w2,w9,w3,w96,w4],[294,29,9,3,31,23,6,7,28,1,4,2,22,305,14,11,84,119,0])]
noncomputable def mtop_D9:=(BN (BN (BN (BL mtop_G9x0) (BL mtop_G9x1)) (BN (BL mtop_G9x2) (BN (BL mtop_G9x3) (BL mtop_G9x4)))) (BN (BN (BN (BL mtop_G9x5) (BL mtop_G9x6)) (BL mtop_G9x7)) (BN (BL mtop_G9x8) (BN (BL mtop_G9x9) (BL mtop_G9x10)))))
set_option maxHeartbeats 0 in theorem mtop_C9x0 : K false mtop_T mtop_t 8 mtop_D8 mtop_G9x0 = true := rfl
set_option maxHeartbeats 0 in theorem mtop_C9x1 : K false mtop_T mtop_t 8 mtop_D8 mtop_G9x1 = true := rfl
set_option maxHeartbeats 0 in theorem mtop_C9x2 : K false mtop_T mtop_t 8 mtop_D8 mtop_G9x2 = true := rfl
set_option maxHeartbeats 0 in theorem mtop_C9x3 : K false mtop_T mtop_t 8 mtop_D8 mtop_G9x3 = true := rfl
set_option maxHeartbeats 0 in theorem mtop_C9x4 : K false mtop_T mtop_t 8 mtop_D8 mtop_G9x4 = true := rfl
set_option maxHeartbeats 0 in theorem mtop_C9x5 : K false mtop_T mtop_t 8 mtop_D8 mtop_G9x5 = true := rfl
set_option maxHeartbeats 0 in theorem mtop_C9x6 : K false mtop_T mtop_t 8 mtop_D8 mtop_G9x6 = true := rfl
set_option maxHeartbeats 0 in theorem mtop_C9x7 : K false mtop_T mtop_t 8 mtop_D8 mtop_G9x7 = true := rfl
set_option maxHeartbeats 0 in theorem mtop_C9x8 : K false mtop_T mtop_t 8 mtop_D8 mtop_G9x8 = true := rfl
set_option maxHeartbeats 0 in theorem mtop_C9x9 : K false mtop_T mtop_t 8 mtop_D8 mtop_G9x9 = true := rfl
set_option maxHeartbeats 0 in theorem mtop_C9x10 : K false mtop_T mtop_t 8 mtop_D8 mtop_G9x10 = true := rfl
theorem mtop_I9 : LevelNT false mtop_T 9 mtop_D9 := (LN (LN (LN (LL mtop_B mtop_W mtop_I8 mtop_C9x0) (LL mtop_B mtop_W mtop_I8 mtop_C9x1)) (LN (LL mtop_B mtop_W mtop_I8 mtop_C9x2) (LN (LL mtop_B mtop_W mtop_I8 mtop_C9x3) (LL mtop_B mtop_W mtop_I8 mtop_C9x4)))) (LN (LN (LN (LL mtop_B mtop_W mtop_I8 mtop_C9x5) (LL mtop_B mtop_W mtop_I8 mtop_C9x6)) (LL mtop_B mtop_W mtop_I8 mtop_C9x7)) (LN (LL mtop_B mtop_W mtop_I8 mtop_C9x8) (LN (LL mtop_B mtop_W mtop_I8 mtop_C9x9) (LL mtop_B mtop_W mtop_I8 mtop_C9x10)))))
noncomputable def mtop_G10x0:=[([w5,w1,w0,w2,w12,w3,w4],[14,46,7,11,17,10,5,19,95,18,111,12,4,2,160,84,9,6,3,96,0]),([w6,w13,w1,w0,w2,w3,w4],[146,12,2,17,7,8,1,134,10,13,3,4,14,9,6,16,11,22,21,95,0]),([w6,w5,w1,w0,w2,w9,w3,w4],[9,2,29,12,23,119,117,1,28,6,11,36,13,127,4,14,24,92,25,3,10,22,93,96,84,0]),([w6,w5,w1,w0,w2,w106,w3,w4],[84,146,21,11,7,8,12,1,16,94,2,93,80,3,34,5,81,88,96,85,0]),([w6,w5,w1,w0,w2,w3,w4,w45],[92,2,20,1,12,17,10,209,180,16,28,85,4,14,283,8,3,11,13,35,36,83,107,94,96,0]),([w5,w1,w0,w10,w2,w3,w4],[4,10,15,7,17,2,39,95,1,116,5,13,3,8,88,155,9,6,96,0]),([w6,w5,w1,w0,w22,w2,w3,w4],[146,12,7,5,8,93,2,16,80,17,11,94,273,24,96,13,85,0]),([w6,w5,w1,w0,w2,w3,w48,w4],[146,92,2,12,5,215,13,1,6,94,8,7,93,3,11,43,86,80,96,85,0]),([w6,w5,w1,w0,w2,w3,w4,w16],[146,12,2,7,28,93,8,80,3,13,217,94,16,11,42,30,22,99,96,0]),([w6,w5,w1,w0,w2,w3,w53,w4],[92,20,10,12,6,3,82,25,1,5,50,38,89,80,14,13,239,11,18,107,94,0]),([w6,w5,w1,w0,w2,w3,w4,w31],[20,1,82,8,7,10,12,2,32,16,13,222,89,11,85,4,14,6,9,35,107,90,94,93,84,92,0]),([w6,w5,w1,w0,w2,w3,w42,w4],[84,10,7,12,3,229,6,92,1,5,8,27,2,33,234,88,114,86,96,0]),([w6,w5,w1,w0,w2,w3,w4,w75],[84,4,2,1,51,19,7,8,10,17,185,3,31,85,286,9,6,22,88,81,114,107,94,96,0]),([w6,w5,w1,w25,w0,w2,w3,w4],[89,1,30,6,16,25,2,38,4,232,10,35,12,13,92,144,5,81,95,100,93,84,0]),([w6,w5,w1,w11,w0,w2,w3,w4],[89,45,6,25,22,1,4,10,16,207,11,24,5,84,7,157,86,95,100,93,92,0]),([w6,w5,w1,w17,w0,w2,w3,w4],[89,1,13,18,32,25,4,12,10,236,17,3,7,173,81,86,95,93,84,92,0]),([w6,w5,w1,w0,w8,w2,w3,w4],[2,20,1,5,23,226,43,19,149,10,17,3,131,11,92,84,25,18,6,34,95,93,96,0]),([w6,w5,w1,w0,w2,w70,w3,w4],[84,4,10,7,17,37,45,82,8,1,5,3,16,89,88,19,9,2,80,95,107,94,0]),([w6,w5,w1,w0,w14,w2,w3,w4],[14,2,40,7,23,21,151,31,121,1,3,26,124,4,32,16,84,25,12,9,10,11,30,22,95,93,96,92,0]),([w6,w7,w1,w0,w2,w3,w4],[94,12,2,5,7,8,13,137,1,3,4,16,6,15,11,22,17,95,84,92,0])]
noncomputable def mtop_D10:=(BL mtop_G10x0)
set_option maxHeartbeats 0 in theorem mtop_C10x0 : K false mtop_T mtop_t 9 mtop_D9 mtop_G10x0 = true := rfl
theorem mtop_I10 : LevelNT false mtop_T 10 mtop_D10 := (LL mtop_B mtop_W mtop_I9 mtop_C10x0)
noncomputable def mtop_G11x0:=[([w6,w5,w1,w0,w2,w3,w4],[2,12,20,1,17,7,23,10,100,13,114,3,5,16,94,25,6,11,22,0])]
noncomputable def mtop_D11:=(BL mtop_G11x0)
set_option maxHeartbeats 0 in theorem mtop_C11x0 : K false mtop_T mtop_t 10 mtop_D10 mtop_G11x0 = true := rfl
theorem mtop_I11 : LevelNT false mtop_T 11 mtop_D11 := (LL mtop_B mtop_W mtop_I10 mtop_C11x0)
theorem mtop_L : LowN false mtop_R mtop_T 12 := lowSearchT mtop_B mtop_I11 53 (rfl)
def target (x : Fin 7 → Bool) : Bool := (340282365257070589665949995298361180160 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)
def theInputs : List Sig := rootsW [0,1,2,3,4,5,6]
def graph : Sig := W stop_T
theorem sameT : mtop_T = stop_T := rfl
theorem graph_eq_T : stop_T = 340282365257070589665949995298361180160 := rfl
theorem graph_0 : bit ⟨0, by omega⟩ graph = false := by decide +kernel
theorem graph_proper : proper graph := (baseOK_ok stop_B).prop
def sample (r : Row) (i : Fin 7) : Bool := bit r (theInputs.getD i.val zero)
theorem theList : List.ofFn (fun i : Fin 7 => theInputs.getD i.val zero) = theInputs := rfl
theorem sampled (r : Row) : List.ofFn (sample r) = theInputs.map (bit r) := by
  rw [←theList,List.map_ofFn]
  rfl
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem theTable : ∀ r : Row, bit r graph = target (sample r) := by unfold target; decide +kernel
theorem theEval (C : Circuit) (h : PEqualNP.MetaComplexity.FanInTwo C)
    (i : Nat) (r : Row) : bit r ((execute C.gates theInputs).getD i zero) =
      (C.wires (List.ofFn (sample r))).getD i false := by
  rw [←b_read,execute_bits _ _ _ (fun g hg => (h g hg).1),sampled]
  rfl

theorem countP_part {α : Type} (p : α → Bool) (l : List α) :
    l.countP p + l.countP (fun x => !p x) = l.length := by
  induction l with
  | nil => simp
  | cons x xs ih =>
    rw [List.countP_cons, List.countP_cons, List.length_cons]
    cases p x <;> simp <;> omega

theorem goal_eq (C : Circuit) (legal : PEqualNP.MetaComplexity.FanInTwo C)
    (computes : ∀ x : Fin 7 → Bool, C.eval (List.ofFn x) = target x) :
    (execute C.gates theInputs).getD C.output zero = graph := by
  apply BitVec.eq_of_getLsbD_eq
  intro j hj
  let r : Row := ⟨j, hj⟩
  exact (theEval C legal C.output r).trans ((computes (sample r)).trans (theTable r).symm)

theorem physical_true (C : Circuit) (legal : PEqualNP.MetaComplexity.FanInTwo C)
    (computes : ∀ x : Fin 7 → Bool, C.eval (List.ofFn x) = target x) :
    ∃ k, k ≤ C.gates.countP (fun g => !isNot g) ∧ Live true graph k theInputs.toFinset := by
  have b := baseOK_ok stop_B
  have geq := goal_eq C legal computes
  have out := get_rep (u:=true) (execute C.gates theInputs) C.output
  rw [geq] at out
  unfold Repr at out
  have ng : nrm true graph = graph := by
    change (if true && bit ⟨0, by omega⟩ graph then neg graph else graph) = graph
    rw [graph_0]
    rfl
  rw [ng] at out
  obtain ⟨k, S, hk, run, sub⟩ := extract (u:=true) C.gates theInputs legal (by simp) graph_proper
    (out.resolve_right (fun h => h graph_proper))
  have ns : theInputs.all plainWord = true := b.plainR
  rw [nrm_map ns] at sub
  have eq : S = theInputs.toFinset := by
    ext a
    constructor
    · exact fun h => List.mem_toFinset.mpr (sub a h)
    · intro ha
      obtain ⟨r, s, hd, iso⟩ := b.ess a (List.mem_toFinset.mp ha)
      exact raw_required run theInputs a sub r s hd iso
  exact ⟨k, hk, eq ▸ run⟩

theorem physical_false (C : Circuit) (legal : PEqualNP.MetaComplexity.FanInTwo C)
    (h0 : ∀ g ∈ C.gates, isNot g = false)
    (computes : ∀ x : Fin 7 → Bool, C.eval (List.ofFn x) = target x) :
    ∃ k, k ≤ C.gates.length ∧ Live false graph k theInputs.toFinset := by
  have b := baseOK_ok stop_B
  have geq := goal_eq C legal computes
  have out := get_rep (u:=false) (execute C.gates theInputs) C.output
  rw [geq] at out
  unfold Repr at out
  rw [nrm_false] at out
  obtain ⟨k, S, hk, run, sub⟩ := extract (u:=false) C.gates theInputs legal (fun _ => h0) graph_proper
    (out.resolve_right (fun h => h graph_proper))
  have ns : theInputs.all plainWord = true := b.plainR
  rw [nrm_map ns] at sub
  have eq : S = theInputs.toFinset := by
    ext a
    constructor
    · exact fun h => List.mem_toFinset.mpr (sub a h)
    · intro ha
      obtain ⟨r, s, hd, iso⟩ := b.ess a (List.mem_toFinset.mp ha)
      exact raw_required run theInputs a sub r s hd iso
  exact ⟨k, Nat.le_trans hk List.countP_le_length, eq ▸ run⟩

theorem excludes {u : Bool} {L : Nat} (low : LowN u [0,1,2,3,4,5,6] stop_T L) :
    ∀ k, k < L → ¬Live u graph k theInputs.toFinset := by
  intro k small run
  have steps := list_run run theInputs (by decide +kernel) rfl
  obtain ⟨q, bank, built, hit, limit⟩ := contraction (observe_proper graph_proper)
    steps (theInputs.map observe) Reach.start (fun _ h => Or.inl h)
  have bound := low q bank built hit
  omega

theorem tooSmall (h : PEqualNP.MetaComplexity.HasCircuitSize 7 target 11) : False := by
  classical
  obtain ⟨C, legal, hs, correct⟩ := h
  have hs' : C.gates.length ≤ 11 := hs
  by_cases h0 : C.gates.countP isNot = 0
  · have hnot : ∀ g ∈ C.gates, isNot g = false := by
      intro g hg
      cases hng : isNot g
      · rfl
      · have : 0 < C.gates.countP isNot := List.countP_pos_iff.mpr ⟨g, hg, hng⟩
        omega
    obtain ⟨k, hk, run⟩ := physical_false C legal hnot correct
    exact excludes (u:=false) (L:=12) mtop_L k (by omega) run
  · have hpart := countP_part isNot C.gates
    obtain ⟨k, hk, run⟩ := physical_true C legal correct
    exact excludes (u:=true) (L:=11) stop_L k (by omega) run

open PEqualNP.MetaComplexity

def tableWitness : Circuit := ⟨[⟨.or, [3, 6]⟩, ⟨.or, [0, 3]⟩, ⟨.or, [2, 7]⟩, ⟨.and, [5, 4]⟩, ⟨.and, [3, 4]⟩, ⟨.and, [10, 9]⟩, ⟨.and, [1, 2]⟩, ⟨.or, [11, 5]⟩, ⟨.and, [8, 14]⟩, ⟨.or, [15, 13]⟩, ⟨.and, [6, 16]⟩, ⟨.or, [17, 12]⟩], 18⟩

set_option maxHeartbeats 0 in
theorem upper : HasCircuitSize 7 target 12 := by
  refine ⟨tableWitness, by simp [FanInTwo, tableWitness], by decide, ?_⟩
  decide +kernel

theorem lower (t : ℕ) (h : HasCircuitSize 7 target t) : 12 ≤ t := by
  by_contra! small
  obtain ⟨C, legal, size, eval⟩ := h
  apply tooSmall
  exact ⟨C, legal, by omega, eval⟩

end PEqualNP.Outside.V_meta_109693__k12

theorem PEqualNP.Outside.V_meta_109693__k12 : (PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (340282365257070589665949995298361180160 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 12 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (340282365257070589665949995298361180160 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 12 ≤ t) :=
  ⟨PEqualNP.Outside.V_meta_109693__k12.upper, PEqualNP.Outside.V_meta_109693__k12.lower⟩
