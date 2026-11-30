import PEqualNP.Defs

namespace PEqualNP.Outside.V_meta_114121__k11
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
def w1:=0xffff0000ffff0000ffff0000ffff0000
def w2:=0xffffffff00000000ffffffff00000000
def w3:=0xffffffffffffffff0000000000000000
def w4:=0xaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa
def w5:=0xcccccccccccccccccccccccccccccccc
def w6:=0xf0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0
def w7:=0xfff0fff0fff0fff0fff0fff0fff0fff0
def w8:=0xffffaaaaffffaaaaffffaaaaffffaaaa
def w9:=0xffffffffccccccccffffffffcccccccc
def w10:=0xffff000000000000ffff000000000000
def w11:=0xffff0000ffff00000000000000000000
def w12:=0xffffffff000000000000000000000000
def w13:=0xfffafffafffafffafffafffafffafffa
def w14:=0xfffcfffcfffcfffcfffcfffcfffcfffc
def w15:=0x88888888888888888888888888888888
def w16:=0xa0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0
def w17:=0xaa00aa00aa00aa00aa00aa00aa00aa00
def w18:=0xc0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0
def w19:=0xcc00cc00cc00cc00cc00cc00cc00cc00
def w20:=0xf000f000f000f000f000f000f000f000
def w21:=0xff000000ff000000ff000000ff000000
def w22:=0xff00ff0000000000ff00ff0000000000
def w23:=0xffaaffaaffaaffaaffaaffaaffaaffaa
def w24:=0xffccffccffccffccffccffccffccffcc
def w25:=0xfff0fff0fff0fff00000000000000000
def w26:=0xfffafffa00000000fffafffa00000000
def w27:=0xfffc0000fffc0000fffc0000fffc0000
def w28:=0xffffaaaaffffaaaa0000000000000000
def w29:=0xffffffffcccccccc0000000000000000
def w30:=0xffff0000cccc0000ffff0000cccc0000
def w31:=0xffffaaaa00000000ffffaaaa00000000
def w32:=0xffff0000ffff0000ff000000ff000000
def w33:=0xffff0000ffff0000ffff000000000000
def w34:=0xffffffff00000000ff00ff0000000000
def w35:=0xffffffff00000000ffff000000000000
def w36:=0xffffffffffff00000000000000000000
def w37:=0xff00ff00ff00ff000000000000000000
def w38:=0xfff00000fff00000fff00000fff00000
def w39:=0xfff0fff000000000fff0fff000000000
def w40:=0xff00ff00ff00ff00ff000000ff000000
def w41:=0xff00ff00ff00ff00ff00ff0000000000
def w42:=0xffaaffaa00000000ffaaffaa00000000
def w43:=0xffaaffaaffaaffaa0000000000000000
def w44:=0xffcc0000ffcc0000ffcc0000ffcc0000
def w45:=0xffccffccffccffcc0000000000000000
def w46:=0xfffafffafffafffa0000000000000000
def w47:=0xfffcfffcfffcfffc0000000000000000
def w48:=0xfffff0f0f0f0f0f0fffff0f0f0f0f0f0
def w49:=0xfffff0f0fcfcf0f0fffff0f0fcfcf0f0
def w50:=0xfffffafaf0f0f0f0fffffafaf0f0f0f0
def w51:=0xffffffffffff0000ffffffffffff0000
def w52:=0xffffffffffffffffff00ff00ff00ff00
def w53:=0xffffffffffffffffffff0000ffff0000
def w54:=0xffffffffffffffffffffffff00000000
def w55:=0xaaa0aaa0aaa0aaa0aaa0aaa0aaa0aaa
def w56:=0xccc0ccc0ccc0ccc0ccc0ccc0ccc0ccc
def w57:=0x22aa22aa22aa22aa22aa22aa22aa22aa
def w58:=0x2a2a2a2a2a2a2a2a2a2a2a2a2a2a2a2a
def w59:=0x2aaa2aaa2aaa2aaa2aaa2aaa2aaa2aaa
def w60:=0x30f030f030f030f030f030f030f030f0
def w61:=0x3f003f003f003f003f003f003f003f00
def w62:=0x44cc44cc44cc44cc44cc44cc44cc44cc
def w63:=0x4c4c4c4c4c4c4c4c4c4c4c4c4c4c4c4c
def w64:=0x4ccc4ccc4ccc4ccc4ccc4ccc4ccc4ccc
def w65:=0x50f050f050f050f050f050f050f050f0
def w66:=0x5f005f005f005f005f005f005f005f00
def w67:=0x70707070707070707070707070707070
def w68:=0x70f070f070f070f070f070f070f070f0
def w69:=0x77007700770077007700770077007700
def w70:=0x7f007f007f007f007f007f007f007f00
def w71:=0x80808080808080808080808080808080
def w72:=0x88008800880088008800880088008800
def w73:=0xa000a000a000a000a000a000a000a000
def w74:=0xc000c000c000c000c000c000c000c000
def w75:=0xff00ff00ff000000ff00ff00ff000000
def w76:=0xfff0f0f0fff0f0f0fff0f0f0fff0f0f0
def w77:=0xfff0fff0f0f0f0f0fff0fff0f0f0f0f0
def w78:=0xfff0fff0fff00000fff0fff0fff00000
def w79:=0xfff0fff0fff0fff0f0f0f0f0f0f0f0f0
def w80:=0xfffafffaf0f0f0f0fffafffaf0f0f0f0
def w81:=0xfffafffafffafffaaaaaaaaaaaaaaaaa
def w82:=0xfffcf0f0fffcf0f0fffcf0f0fffcf0f0
def w83:=0xfffcfffcfffcfffccccccccccccccccc
def w84:=0xffff0000000000000000000000000000
def w85:=0xffff0000cccc00000000000000000000
def w86:=0xffff0000ff000000ffff0000ff000000
def w87:=0xffffaaaa000000000000000000000000
def w88:=0xffffaaaaaaaaaaaaffffaaaaaaaaaaaa
def w89:=0xffffaaaacccc88880000000000000000
def w90:=0xffffaaaacccc8888ffffaaaacccc8888
def w91:=0xffffaaaaeeeeaaaaffffaaaaeeeeaaaa
def w92:=0xffffaaaaffffaaaaaaaaaaaaaaaaaaaa
def w93:=0xffffaaaaffffaaaaffffaaaa00000000
def w94:=0xffffaaaaffffaaaaffffaaaaaaaaaaaa
def w95:=0xffffccccccccccccffffcccccccccccc
def w96:=0xffffeeeeccccccccffffeeeecccccccc
def w97:=0xfffff0f0f0f0f0f00000000000000000
def w98:=0xfffff0f0fcfcf0f00000000000000000
def w99:=0xfffffafaf0f0f0f00000000000000000
def w100:=0xfffffafafcfcf8f80000000000000000
def w101:=0xfffffafafcfcf8f8fffffafafcfcf8f8
def w102:=0xffffff0000000000ffffff0000000000
def w103:=0xffffff00ffffff000000000000000000
def w104:=0xffffff00ffffff00ffffff00ffffff00
def w105:=0xffffffffcccccccccccccccccccccccc
def w106:=0xffffffffccccccccffff0000cccc0000
def w107:=0xffffffffccccccccffffcccccccccccc
def w108:=0xffffffffff00ff000000000000000000
def w109:=0xffffffffff00ff00ffffffffff00ff00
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
noncomputable def s1_G3x0:=[([w4,w5,w6],[1,3,2,4,5,6])]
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
noncomputable def s2_G3x0:=[([w64,w4,w6,w0],[1,2,4,6,5,3,8]),([w59,w5,w6,w0],[1,4,3,6,2,5,8]),([w15,w17,w19,w6],[1,2,4,3,6,12,14,13]),([w70,w4,w5,w6],[3,5,6,1,4,2,8]),([w68,w4,w5,w0],[8,4,6,1,3,5,2]),([w16,w17,w5,w20],[3,2,7,5,13,10,15]),([w15,w16,w18,w0],[1,2,9,7,14,11,16]),([w4,w18,w19,w20],[1,7,3,5,8,13,15])]
noncomputable def s2_D3:=(BL s2_G3x0)
set_option maxHeartbeats 0 in theorem s2_C3x0 : K true s2_T s2_t 2 s2_D2 s2_G3x0 = true := rfl
theorem s2_I3 : LevelNT true s2_T 3 s2_D3 := (LL s2_B s2_W s2_I2 s2_C3x0)
noncomputable def s2_G4x0:=[([w67,w4,w5,w6,w0],[7,1,8,11,10,2,4,9]),([w16,w17,w5,w6,w0],[2,3,12,5,8,10,9,13,16,15,0]),([w65,w4,w5,w6,w0],[10,8,3,5,7,9,2,6]),([w60,w4,w5,w6,w0],[8,10,3,5,7,11,1,4]),([w4,w18,w5,w20,w0],[1,3,4,7,6,10,15,14,13,0]),([w15,w16,w5,w6,w0],[9,1,12,8,11,7,2,14,16,15,0])]
noncomputable def s2_G4x1:=[([w71,w4,w5,w6,w0],[7,1,8,11,4,3,5,6,9,2,10,13,0]),([w63,w4,w5,w6,w0],[11,1,7,8,4,12,2,9]),([w58,w4,w5,w6,w0],[9,2,7,10,12,4,1,11])]
noncomputable def s2_G4x2:=[([w72,w4,w5,w6,w0],[4,1,3,6,5,2,8,10,7,12,15,0]),([w73,w4,w5,w6,w0],[2,3,8,5,6,1,4,11,10,9,7,14,0]),([w62,w4,w5,w6,w0],[4,1,6,3,11,9,2,12]),([w4,w74,w5,w6,w0],[1,4,3,6,5,10,8,2,12,9,16,0]),([w57,w4,w5,w6,w0],[12,2,5,6,9,11,1,4]),([w55,w4,w5,w6,w0],[2,12,5,6,9,7,3,10]),([w56,w4,w5,w6,w0],[1,4,3,6,11,7,5,8]),([w15,w4,w19,w6,w0],[4,2,11,5,12,6,1,14,13,16,0]),([w15,w17,w5,w6,w0],[4,6,1,9,3,2,14,16,13,0])]
noncomputable def s2_G4x3:=[([w16,w4,w5,w20,w0],[2,5,6,8,12,7,15,13,16,0]),([w69,w4,w5,w6,w0],[6,1,4,3,5,2,9,12]),([w66,w4,w5,w6,w0],[5,8,3,10,6,12,2,7]),([w61,w4,w5,w6,w0],[3,4,1,6,5,10,7,8])]
noncomputable def s2_G4x4:=[([w16,w4,w18,w5,w0],[7,4,8,11,12,10,9,15,14,16,0]),([w17,w4,w19,w5,w6],[6,9,5,11,3,4,12,13,14,16,0]),([w15,w4,w18,w6,w0],[9,7,2,4,10,1,14,16,15,0]),([w4,w19,w5,w20,w6],[1,8,7,5,11,6,13,14,15,0]),([w4,w18,w19,w6,w0],[1,5,4,3,8,10,11,13,14,15,0]),([w17,w4,w5,w20,w6],[2,10,7,3,9,6,13,16,15,0])]
noncomputable def s2_D4:=(BN (BL s2_G4x0) (BN (BN (BL s2_G4x1) (BN (BL s2_G4x2) (BL s2_G4x3))) (BL s2_G4x4)))
set_option maxHeartbeats 0 in theorem s2_C4x0 : K true s2_T s2_t 3 s2_D3 s2_G4x0 = true := rfl
set_option maxHeartbeats 0 in theorem s2_C4x1 : K true s2_T s2_t 3 s2_D3 s2_G4x1 = true := rfl
set_option maxHeartbeats 0 in theorem s2_C4x2 : K true s2_T s2_t 3 s2_D3 s2_G4x2 = true := rfl
set_option maxHeartbeats 0 in theorem s2_C4x3 : K true s2_T s2_t 3 s2_D3 s2_G4x3 = true := rfl
set_option maxHeartbeats 0 in theorem s2_C4x4 : K true s2_T s2_t 3 s2_D3 s2_G4x4 = true := rfl
theorem s2_I4 : LevelNT true s2_T 4 s2_D4 := (LN (LL s2_B s2_W s2_I3 s2_C4x0) (LN (LN (LL s2_B s2_W s2_I3 s2_C4x1) (LN (LL s2_B s2_W s2_I3 s2_C4x2) (LL s2_B s2_W s2_I3 s2_C4x3))) (LL s2_B s2_W s2_I3 s2_C4x4)))
noncomputable def s2_G5x0:=[([w4,w18,w5,w6,w0],[1,9,3,7,10,4,14,8,15,11,16,13,0]),([w15,w4,w5,w6,w0],[4,9,6,7,1,2,14,12,16,11,15,13,0]),([w4,w5,w20,w6,w0],[1,2,3,5,6,7,15,13,8,10,16,14,0]),([w17,w4,w5,w6,w0],[2,6,10,4,3,9,13,12,16,5,14,15,0]),([w16,w4,w5,w6,w0],[2,7,5,11,8,12,15,9,16,10,14,13,0]),([w4,w19,w5,w6,w0],[1,12,8,4,11,5,13,14,3,6,16,15,0])]
noncomputable def s2_D5:=(BL s2_G5x0)
set_option maxHeartbeats 0 in theorem s2_C5x0 : K true s2_T s2_t 4 s2_D4 s2_G5x0 = true := rfl
theorem s2_I5 : LevelNT true s2_T 5 s2_D5 := (LL s2_B s2_W s2_I4 s2_C5x0)
noncomputable def s2_G6x0:=[([w4,w5,w6,w0],[1,2,12,9,3,4,5,7,16,8,10,11,6,14,15,13,0])]
noncomputable def s2_D6:=(BL s2_G6x0)
set_option maxHeartbeats 0 in theorem s2_C6x0 : K true s2_T s2_t 5 s2_D5 s2_G6x0 = true := rfl
theorem s2_I6 : LevelNT true s2_T 6 s2_D6 := (LL s2_B s2_W s2_I5 s2_C6x0)
theorem s2_L : LowN true s2_R s2_T 7 := lowSearchT s2_B s2_I6 5 (rfl)
def s3_T : Nat := 0xe8a8e880e8a8e880e8a8e880e8a8e880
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
noncomputable def s3_G7x0:=[([w4,w5,w6,w0,w1],[1])]
noncomputable def s3_D7:=(BL s3_G7x0)
set_option maxHeartbeats 0 in theorem s3_C7x0 : K true s3_T s3_t 6 s3_D6 s3_G7x0 = true := rfl
theorem s3_I7 : LevelNT true s3_T 7 s3_D7 := (LL s3_B s3_W s3_I6 s3_C7x0)
theorem s3_L : LowN true s3_R s3_T 8 := lowSearchT s3_B s3_I7 48 (rfl)
def s4_T : Nat := 0xe8a8e888e8a8e880e8a8e888e8a8e880
def s4_R : List Nat := [0,1,2,3,4,5]
def s4_E : List (Nat × Nat × Nat) := [(0,6,7),(1,5,7),(2,3,7),(3,3,11),(4,3,19),(5,3,35)]
theorem s4_B : baseOK s4_T s4_R s4_E = true := rfl
def s4_Z : List SliceD := [(0xffffffff00000000ffffffff,8,[0,1,2,3,4])]
theorem s4_Y : ∀ s ∈ s4_Z, SliceN true s4_R s4_T s := by
  unfold s4_Z
  simp only [List.forall_mem_cons]
  exact ⟨mkSlice (w:=0) s4_B s3_B s3_L rfl,by simp⟩
def s4_C : RTree (Nat × List (Nat × Nat × Nat)) := (RL (0,[]))
def s4_t : Tabs := (1,0,s4_C.map (mkCut true s4_Z),RE,RE)
theorem s4_W : TabsP true s4_R s4_T s4_t := ⟨cutsGoodT s4_Y (rfl),RTree.allB_ok (rfl),RTree.allB_ok (rfl)⟩
noncomputable def s4_D7 : BTree StP := BL []
theorem s4_I7 : LevelNT true s4_T 7 s4_D7 := levelEmpty
noncomputable def s4_G8x0:=[([w4,w5,w6,w0,w1,w2],[1])]
noncomputable def s4_D8:=(BL s4_G8x0)
set_option maxHeartbeats 0 in theorem s4_C8x0 : K true s4_T s4_t 7 s4_D7 s4_G8x0 = true := rfl
theorem s4_I8 : LevelNT true s4_T 8 s4_D8 := (LL s4_B s4_W s4_I7 s4_C8x0)
theorem s4_L : LowN true s4_R s4_T 9 := lowSearchT s4_B s4_I8 47 (rfl)
def stop_T : Nat := 0xfffffffafffc0000ff00000000000000
def stop_R : List Nat := [0,1,2,3,4,5,6]
def stop_E : List (Nat × Nat × Nat) := [(0,96,97),(1,80,82),(2,80,84),(3,48,56),(4,40,56),(5,24,56),(6,18,82)]
theorem stop_B : baseOK stop_T stop_R stop_E = true := rfl
def stop_Z : List SliceD := [(0x55555555555555555555555555555555,9,[6,4,5,3,2,1])]
theorem stop_Y : ∀ s ∈ stop_Z, SliceN true stop_R stop_T s := by
  unfold stop_Z
  simp only [List.forall_mem_cons]
  exact ⟨mkSlice (w:=0) stop_B s4_B s4_L rfl,by simp⟩
def stop_C : RTree (Nat × List (Nat × Nat × Nat)) := (RL (0,[]))
def stop_t : Tabs := (1,0,stop_C.map (mkCut true stop_Z),RE,RE)
theorem stop_W : TabsP true stop_R stop_T stop_t := ⟨cutsGoodT stop_Y (rfl),RTree.allB_ok (rfl),RTree.allB_ok (rfl)⟩
noncomputable def stop_D8 : BTree StP := BL []
theorem stop_I8 : LevelNT true stop_T 8 stop_D8 := levelEmpty
noncomputable def stop_G9x0:=[([w4,w5,w6,w0,w1,w2,w3],[1])]
noncomputable def stop_D9:=(BL stop_G9x0)
set_option maxHeartbeats 0 in theorem stop_C9x0 : K true stop_T stop_t 8 stop_D8 stop_G9x0 = true := rfl
theorem stop_I9 : LevelNT true stop_T 9 stop_D9 := (LL stop_B stop_W stop_I8 stop_C9x0)
theorem stop_L : LowN true stop_R stop_T 10 := lowSearchT stop_B stop_I9 53 (rfl)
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
noncomputable def m1_G3x0:=[([w4,w5,w6],[1,3,5,2,4,6])]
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
noncomputable def m2_G3x0:=[([w15,w17,w19,w6],[3,2,4,16,13]),([w16,w17,w5,w20],[2,4,1,8,14,16]),([w15,w16,w18,w0],[3,1,4,17,13]),([w4,w18,w19,w20],[3,2,1,9,13,16])]
noncomputable def m2_D3:=(BL m2_G3x0)
set_option maxHeartbeats 0 in theorem m2_C3x0 : K false m2_T m2_t 2 m2_D2 m2_G3x0 = true := rfl
theorem m2_I3 : LevelNT false m2_T 3 m2_D3 := (LL m2_B m2_W m2_I2 m2_C3x0)
noncomputable def m2_G4x0:=[([w16,w4,w18,w5,w0],[1,5,7,9,6,10,13,14,0]),([w17,w4,w19,w5,w6],[2,10,6,8,7,5,13,14,0]),([w16,w4,w5,w20,w0],[4,8,2,7,1,14,16,0]),([w15,w4,w18,w6,w0],[1,6,4,5,17,18,0]),([w4,w19,w5,w20,w6],[3,9,1,8,13,17,0]),([w4,w18,w19,w6,w0],[3,8,9,5,12,16,17,0]),([w15,w4,w19,w6,w0],[2,7,4,10,16,18,0]),([w17,w4,w5,w20,w6],[4,11,1,6,2,14,17,0]),([w16,w17,w5,w6,w0],[8,11,9,6,16,17,0]),([w15,w17,w5,w6,w0],[5,2,3,6,13,16,0]),([w4,w18,w5,w20,w0],[3,12,2,5,1,13,16,0]),([w15,w16,w5,w6,w0],[1,10,3,7,13,17,0])]
noncomputable def m2_D4:=(BL m2_G4x0)
set_option maxHeartbeats 0 in theorem m2_C4x0 : K false m2_T m2_t 3 m2_D3 m2_G4x0 = true := rfl
theorem m2_I4 : LevelNT false m2_T 4 m2_D4 := (LL m2_B m2_W m2_I3 m2_C4x0)
noncomputable def m2_G5x0:=[([w4,w18,w5,w6,w0],[3,6,12,10,9,5,1,13,16,18,0]),([w15,w4,w5,w6,w0],[5,1,2,10,7,3,6,13,16,17,0]),([w4,w5,w20,w6,w0],[3,8,4,9,2,12,1,11,15,19,18,0]),([w17,w4,w5,w6,w0],[4,5,11,2,14,8,6,7,17,19,0]),([w16,w4,w5,w6,w0],[4,10,8,1,9,6,11,7,14,16,19,0]),([w4,w19,w5,w6,w0],[3,7,9,5,12,10,2,13,17,18,0])]
noncomputable def m2_D5:=(BL m2_G5x0)
set_option maxHeartbeats 0 in theorem m2_C5x0 : K false m2_T m2_t 4 m2_D4 m2_G5x0 = true := rfl
theorem m2_I5 : LevelNT false m2_T 5 m2_D5 := (LL m2_B m2_W m2_I4 m2_C5x0)
noncomputable def m2_G6x0:=[([w4,w5,w6,w0],[3,8,6,7,5,1,4,9,13,12,11,10,2,14,15,0])]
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
noncomputable def m3_G7x0:=[([w4,w5,w6,w0,w1],[1])]
noncomputable def m3_D7:=(BL m3_G7x0)
set_option maxHeartbeats 0 in theorem m3_C7x0 : K false m3_T m3_t 6 m3_D6 m3_G7x0 = true := rfl
theorem m3_I7 : LevelNT false m3_T 7 m3_D7 := (LL m3_B m3_W m3_I6 m3_C7x0)
theorem m3_L : LowN false m3_R m3_T 8 := lowSearchT m3_B m3_I7 48 (rfl)
def m4_T : Nat := 0xe8a8e888e8a0e880e8a8e888e8a0e880
def m4_R : List Nat := [0,1,2,3,4,5]
def m4_E : List (Nat × Nat × Nat) := [(0,6,7),(1,5,7),(2,3,7),(3,3,11),(4,5,21),(5,3,35)]
theorem m4_B : baseOK m4_T m4_R m4_E = true := rfl
def m4_Z : List SliceD := [(0xffff0000ffff0000ffff0000ffff,8,[0,1,2,3,5])]
theorem m4_Y : ∀ s ∈ m4_Z, SliceN false m4_R m4_T s := by
  unfold m4_Z
  simp only [List.forall_mem_cons]
  exact ⟨mkSlice (w:=0) m4_B m3_B m3_L rfl,by simp⟩
def m4_C : RTree (Nat × List (Nat × Nat × Nat)) := (RL (0,[]))
def m4_t : Tabs := (1,0,m4_C.map (mkCut false m4_Z),RE,RE)
theorem m4_W : TabsP false m4_R m4_T m4_t := ⟨cutsGoodT m4_Y (rfl),RTree.allB_ok (rfl),RTree.allB_ok (rfl)⟩
noncomputable def m4_D7 : BTree StP := BL []
theorem m4_I7 : LevelNT false m4_T 7 m4_D7 := levelEmpty
noncomputable def m4_G8x0:=[([w4,w5,w6,w0,w1,w2],[1])]
noncomputable def m4_D8:=(BL m4_G8x0)
set_option maxHeartbeats 0 in theorem m4_C8x0 : K false m4_T m4_t 7 m4_D7 m4_G8x0 = true := rfl
theorem m4_I8 : LevelNT false m4_T 8 m4_D8 := (LL m4_B m4_W m4_I7 m4_C8x0)
theorem m4_L : LowN false m4_R m4_T 9 := lowSearchT m4_B m4_I8 47 (rfl)
def m5_T : Nat := 0xe8a8e880e8a8e880e8a8e880e8a8e880
def m5_R : List Nat := [0,1,2,3,4]
def m5_E : List (Nat × Nat × Nat) := [(0,6,7),(1,5,7),(2,3,7),(3,3,11),(4,3,19)]
theorem m5_B : baseOK m5_T m5_R m5_E = true := rfl
def m5_Z : List SliceD := [(0xffff0000ffff0000ffff0000ffff,7,[0,1,2,3])]
theorem m5_Y : ∀ s ∈ m5_Z, SliceN false m5_R m5_T s := by
  unfold m5_Z
  simp only [List.forall_mem_cons]
  exact ⟨mkSlice (w:=0) m5_B m2_B m2_L rfl,by simp⟩
def m5_C : RTree (Nat × List (Nat × Nat × Nat)) := (RL (0,[]))
def m5_t : Tabs := (1,0,m5_C.map (mkCut false m5_Z),RE,RE)
theorem m5_W : TabsP false m5_R m5_T m5_t := ⟨cutsGoodT m5_Y (rfl),RTree.allB_ok (rfl),RTree.allB_ok (rfl)⟩
noncomputable def m5_D6 : BTree StP := BL []
theorem m5_I6 : LevelNT false m5_T 6 m5_D6 := levelEmpty
noncomputable def m5_G7x0:=[([w4,w5,w6,w0,w1],[1])]
noncomputable def m5_D7:=(BL m5_G7x0)
set_option maxHeartbeats 0 in theorem m5_C7x0 : K false m5_T m5_t 6 m5_D6 m5_G7x0 = true := rfl
theorem m5_I7 : LevelNT false m5_T 7 m5_D7 := (LL m5_B m5_W m5_I6 m5_C7x0)
theorem m5_L : LowN false m5_R m5_T 8 := lowSearchT m5_B m5_I7 48 (rfl)
def m6_T : Nat := 0xe8a8e888e8a8e880e8a8e888e8a8e880
def m6_R : List Nat := [0,1,2,3,4,5]
def m6_E : List (Nat × Nat × Nat) := [(0,6,7),(1,5,7),(2,3,7),(3,3,11),(4,3,19),(5,3,35)]
theorem m6_B : baseOK m6_T m6_R m6_E = true := rfl
def m6_Z : List SliceD := [(0xffffffff00000000ffffffff,8,[0,1,2,3,4])]
theorem m6_Y : ∀ s ∈ m6_Z, SliceN false m6_R m6_T s := by
  unfold m6_Z
  simp only [List.forall_mem_cons]
  exact ⟨mkSlice (w:=0) m6_B m5_B m5_L rfl,by simp⟩
def m6_C : RTree (Nat × List (Nat × Nat × Nat)) := (RL (0,[]))
def m6_t : Tabs := (1,0,m6_C.map (mkCut false m6_Z),RE,RE)
theorem m6_W : TabsP false m6_R m6_T m6_t := ⟨cutsGoodT m6_Y (rfl),RTree.allB_ok (rfl),RTree.allB_ok (rfl)⟩
noncomputable def m6_D7 : BTree StP := BL []
theorem m6_I7 : LevelNT false m6_T 7 m6_D7 := levelEmpty
noncomputable def m6_G8x0:=[([w4,w5,w6,w0,w1,w2],[1])]
noncomputable def m6_D8:=(BL m6_G8x0)
set_option maxHeartbeats 0 in theorem m6_C8x0 : K false m6_T m6_t 7 m6_D7 m6_G8x0 = true := rfl
theorem m6_I8 : LevelNT false m6_T 8 m6_D8 := (LL m6_B m6_W m6_I7 m6_C8x0)
theorem m6_L : LowN false m6_R m6_T 9 := lowSearchT m6_B m6_I8 47 (rfl)
def m7_T : Nat := 0xe888e888e888e888e888e888e888e888
def m7_R : List Nat := [0,1,2,3]
def m7_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,9,13),(3,5,13)]
theorem m7_B : baseOK m7_T m7_R m7_E = true := rfl
def m7_Z : List SliceD := [(0xf0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0,4,[0,1,3])]
theorem m7_Y : ∀ s ∈ m7_Z, SliceN false m7_R m7_T s := by
  unfold m7_Z
  simp only [List.forall_mem_cons]
  exact ⟨mkSlice (w:=4) m7_B m1_B m1_L rfl,by simp⟩
def m7_C : RTree (Nat × List (Nat × Nat × Nat)) := (RL (0,[]))
def m7_t : Tabs := (1,0,m7_C.map (mkCut false m7_Z),RE,RE)
theorem m7_W : TabsP false m7_R m7_T m7_t := ⟨cutsGoodT m7_Y (rfl),RTree.allB_ok (rfl),RTree.allB_ok (rfl)⟩
noncomputable def m7_D3 : BTree StP := BL []
theorem m7_I3 : LevelNT false m7_T 3 m7_D3 := levelEmpty
noncomputable def m7_G4x0:=[([w4,w5,w6,w0],[1])]
noncomputable def m7_D4:=(BL m7_G4x0)
set_option maxHeartbeats 0 in theorem m7_C4x0 : K false m7_T m7_t 3 m7_D3 m7_G4x0 = true := rfl
theorem m7_I4 : LevelNT false m7_T 4 m7_D4 := (LL m7_B m7_W m7_I3 m7_C4x0)
theorem m7_L : LowN false m7_R m7_T 5 := lowSearchT m7_B m7_I4 5 (rfl)
def m8_T : Nat := 0xe8a8e8a8e8a8e8a8e8a8e8a8e8a8e8a8
def m8_R : List Nat := [0,1,2,3]
def m8_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,1,5),(3,6,14)]
theorem m8_B : baseOK m8_T m8_R m8_E = true := rfl
def m8_Z : List SliceD := []
theorem m8_Y : ∀ s ∈ m8_Z, SliceN false m8_R m8_T s := by
  intro s hs; cases hs
def m8_C : RTree (Nat × List (Nat × Nat × Nat)) := RE
def m8_t : Tabs := (0,7,m8_C.map (mkCut false m8_Z),(RN (RN (RN (RL (5,4)) (RL (5,1))) (RN (RL (3,1)) (RL (3,10)))) (RN (RN (RL (14,12)) (RL (14,6))) (RL (14,10)))),(RN (RL (3,12,10,5,1,14)) (RL (5,10,4,3,1,14))))
theorem m8_W : TabsP false m8_R m8_T m8_t := ⟨cutsGoodT m8_Y (rfl),RTree.allB_ok (rfl),RTree.allB_ok (rfl)⟩
noncomputable def m8_D3 : BTree StP := BL []
theorem m8_I3 : LevelNT false m8_T 3 m8_D3 := levelEmpty
noncomputable def m8_G4x0:=[([w4,w5,w6,w0],[7,2,5,3,4,6,1,8,9])]
noncomputable def m8_D4:=(BL m8_G4x0)
set_option maxHeartbeats 0 in theorem m8_C4x0 : K false m8_T m8_t 3 m8_D3 m8_G4x0 = true := rfl
theorem m8_I4 : LevelNT false m8_T 4 m8_D4 := (LL m8_B m8_W m8_I3 m8_C4x0)
theorem m8_L : LowN false m8_R m8_T 5 := lowSearchT m8_B m8_I4 5 (rfl)
def m9_T : Nat := 0xeae8eae8eae8eae8eae8eae8eae8eae8
def m9_R : List Nat := [0,1,2,3]
def m9_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,1,5),(3,1,9)]
theorem m9_B : baseOK m9_T m9_R m9_E = true := rfl
def m9_Z : List SliceD := []
theorem m9_Y : ∀ s ∈ m9_Z, SliceN false m9_R m9_T s := by
  intro s hs; cases hs
def m9_C : RTree (Nat × List (Nat × Nat × Nat)) := RE
def m9_t : Tabs := (0,7,m9_C.map (mkCut false m9_Z),(RN (RN (RN (RL (5,4)) (RL (9,1))) (RN (RL (5,1)) (RL (6,10)))) (RN (RN (RL (3,1)) (RL (6,12))) (RL (3,10)))),(RN (RL (3,4,2,5,1,6)) (RL (5,2,4,3,1,6))))
theorem m9_W : TabsP false m9_R m9_T m9_t := ⟨cutsGoodT m9_Y (rfl),RTree.allB_ok (rfl),RTree.allB_ok (rfl)⟩
noncomputable def m9_D3 : BTree StP := BL []
theorem m9_I3 : LevelNT false m9_T 3 m9_D3 := levelEmpty
noncomputable def m9_G4x0:=[([w4,w5,w6,w0],[4,6,3,7,5,1,2,8,9])]
noncomputable def m9_D4:=(BL m9_G4x0)
set_option maxHeartbeats 0 in theorem m9_C4x0 : K false m9_T m9_t 3 m9_D3 m9_G4x0 = true := rfl
theorem m9_I4 : LevelNT false m9_T 4 m9_D4 := (LL m9_B m9_W m9_I3 m9_C4x0)
theorem m9_L : LowN false m9_R m9_T 5 := lowSearchT m9_B m9_I4 5 (rfl)
def m10_T : Nat := 0xe8a8e888e8a8e888e8a8e888e8a8e888
def m10_R : List Nat := [0,1,2,3,4]
def m10_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,9,13),(3,5,13),(4,5,21)]
theorem m10_B : baseOK m10_T m10_R m10_E = true := rfl
def m10_Z : List SliceD := [(0xffff0000ffff0000ffff0000ffff,5,[0,1,2,3]),(0xffff0000ffff0000ffff0000ffff0000,5,[0,1,2,3]),(0xf0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0,5,[0,1,3,4])]
theorem m10_Y : ∀ s ∈ m10_Z, SliceN false m10_R m10_T s := by
  unfold m10_Z
  simp only [List.forall_mem_cons]
  exact ⟨mkSlice (w:=0) m10_B m7_B m7_L rfl,mkSlice (w:=16) m10_B m8_B m8_L rfl,mkSlice (w:=4) m10_B m9_B m9_L rfl,by simp⟩
def m10_C : RTree (Nat × List (Nat × Nat × Nat)) := (RN (RN (RL (0,[])) (RL (2,[]))) (RL (1,[])))
def m10_t : Tabs := (3,8,m10_C.map (mkCut false m10_Z),(RN (RN (RN (RL (13,12)) (RL (13,5))) (RN (RL (14,10)) (RL (3,17)))) (RN (RN (RL (14,12)) (RL (3,18))) (RN (RL (14,6)) (RL (21,17))))),(RN (RN (RL (13,22,12,21,5,14)) (RL (3,12,10,13,1,14))) (RL (21,10,22,3,17,14))))
theorem m10_W : TabsP false m10_R m10_T m10_t := ⟨cutsGoodT m10_Y (rfl),RTree.allB_ok (rfl),RTree.allB_ok (rfl)⟩
noncomputable def m10_D5 : BTree StP := BL []
theorem m10_I5 : LevelNT false m10_T 5 m10_D5 := levelEmpty
noncomputable def m10_G6x0:=[([w4,w5,w6,w0,w1],[6,7,11,4,1,9,8,2,5,10,13,3,12,14])]
noncomputable def m10_D6:=(BL m10_G6x0)
set_option maxHeartbeats 0 in theorem m10_C6x0 : K false m10_T m10_t 5 m10_D5 m10_G6x0 = true := rfl
theorem m10_I6 : LevelNT false m10_T 6 m10_D6 := (LL m10_B m10_W m10_I5 m10_C6x0)
theorem m10_L : LowN false m10_R m10_T 7 := lowSearchT m10_B m10_I6 48 (rfl)
def m11_T : Nat := 0xe8a8e8a8e8a8e888e8a8e8a8e8a8e888
def m11_R : List Nat := [0,1,2,3,4,5]
def m11_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,9,13),(3,5,13),(4,5,21),(5,5,37)]
theorem m11_B : baseOK m11_T m11_R m11_E = true := rfl
def m11_Z : List SliceD := [(0xffffffff00000000ffffffff,7,[0,1,2,3,4])]
theorem m11_Y : ∀ s ∈ m11_Z, SliceN false m11_R m11_T s := by
  unfold m11_Z
  simp only [List.forall_mem_cons]
  exact ⟨mkSlice (w:=0) m11_B m10_B m10_L rfl,by simp⟩
def m11_C : RTree (Nat × List (Nat × Nat × Nat)) := (RL (0,[]))
def m11_t : Tabs := (1,0,m11_C.map (mkCut false m11_Z),RE,RE)
theorem m11_W : TabsP false m11_R m11_T m11_t := ⟨cutsGoodT m11_Y (rfl),RTree.allB_ok (rfl),RTree.allB_ok (rfl)⟩
noncomputable def m11_D6 : BTree StP := BL []
theorem m11_I6 : LevelNT false m11_T 6 m11_D6 := levelEmpty
noncomputable def m11_G7x0:=[([w4,w5,w6,w0,w1,w2],[1])]
noncomputable def m11_D7:=(BL m11_G7x0)
set_option maxHeartbeats 0 in theorem m11_C7x0 : K false m11_T m11_t 6 m11_D6 m11_G7x0 = true := rfl
theorem m11_I7 : LevelNT false m11_T 7 m11_D7 := (LL m11_B m11_W m11_I6 m11_C7x0)
theorem m11_L : LowN false m11_R m11_T 8 := lowSearchT m11_B m11_I7 47 (rfl)
def m12_T : Nat := 0xeeeaece8eeeaece8eeeaece8eeeaece8
def m12_R : List Nat := [0,1,2,3,4]
def m12_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,1,5),(3,2,10),(4,1,17)]
theorem m12_B : baseOK m12_T m12_R m12_E = true := rfl
def m12_Z : List SliceD := []
theorem m12_Y : ∀ s ∈ m12_Z, SliceN false m12_R m12_T s := by
  intro s hs; cases hs
def m12_C : RTree (Nat × List (Nat × Nat × Nat)) := RE
def m12_t : Tabs := (0,7,m12_C.map (mkCut false m12_Z),(RN (RN (RN (RL (3,1)) (RL (5,9))) (RN (RL (3,18)) (RL (10,18)))) (RN (RN (RL (5,12)) (RL (6,18))) (RL (6,20)))),(RN (RN (RL (6,1,4,3,2,5)) (RL (3,4,2,5,1,6))) (RL (5,2,4,3,1,6))))
theorem m12_W : TabsP false m12_R m12_T m12_t := ⟨cutsGoodT m12_Y (rfl),RTree.allB_ok (rfl),RTree.allB_ok (rfl)⟩
noncomputable def m12_D4 : BTree StP := BL []
theorem m12_I4 : LevelNT false m12_T 4 m12_D4 := levelEmpty
noncomputable def m12_G5x0:=[([w4,w5,w6,w0,w1],[2,6,1,7,3,4,5,8,10,9])]
noncomputable def m12_D5:=(BL m12_G5x0)
set_option maxHeartbeats 0 in theorem m12_C5x0 : K false m12_T m12_t 4 m12_D4 m12_G5x0 = true := rfl
theorem m12_I5 : LevelNT false m12_T 5 m12_D5 := (LL m12_B m12_W m12_I4 m12_C5x0)
theorem m12_L : LowN false m12_R m12_T 6 := lowSearchT m12_B m12_I5 48 (rfl)
def m13_T : Nat := 0xa888a880a888a880a888a880a888a880
def m13_R : List Nat := [0,1,2,3,4]
def m13_E : List (Nat × Nat × Nat) := [(0,6,7),(1,5,7),(2,3,7),(3,3,11),(4,3,19)]
theorem m13_B : baseOK m13_T m13_R m13_E = true := rfl
def m13_Z : List SliceD := []
theorem m13_Y : ∀ s ∈ m13_Z, SliceN false m13_R m13_T s := by
  intro s hs; cases hs
def m13_C : RTree (Nat × List (Nat × Nat × Nat)) := RE
def m13_t : Tabs := (0,10,m13_C.map (mkCut false m13_Z),(RN (RN (RN (RN (RL (13,12)) (RL (13,25))) (RL (7,3))) (RN (RL (7,22)) (RL (7,21)))) (RN (RN (RN (RL (11,10)) (RL (13,21))) (RL (11,3))) (RN (RL (11,9)) (RL (19,3))))),(RN (RL (7,9,5,11,3,13)) (RL (11,5,9,7,3,13))))
theorem m13_W : TabsP false m13_R m13_T m13_t := ⟨cutsGoodT m13_Y (rfl),RTree.allB_ok (rfl),RTree.allB_ok (rfl)⟩
noncomputable def m13_D4 : BTree StP := BL []
theorem m13_I4 : LevelNT false m13_T 4 m13_D4 := levelEmpty
noncomputable def m13_G5x0:=[([w4,w5,w6,w0,w1],[3,10,7,9,6,8,1,2,4,5,11,12])]
noncomputable def m13_D5:=(BL m13_G5x0)
set_option maxHeartbeats 0 in theorem m13_C5x0 : K false m13_T m13_t 4 m13_D4 m13_G5x0 = true := rfl
theorem m13_I5 : LevelNT false m13_T 5 m13_D5 := (LL m13_B m13_W m13_I4 m13_C5x0)
theorem m13_L : LowN false m13_R m13_T 6 := lowSearchT m13_B m13_I5 48 (rfl)
def m14_T : Nat := 0xa8a8a888a8a0a880a8a8a888a8a0a880
def m14_R : List Nat := [0,1,2,3,4,5]
def m14_E : List (Nat × Nat × Nat) := [(0,6,7),(1,5,7),(2,3,7),(3,3,11),(4,5,21),(5,3,35)]
theorem m14_B : baseOK m14_T m14_R m14_E = true := rfl
def m14_Z : List SliceD := []
theorem m14_Y : ∀ s ∈ m14_Z, SliceN false m14_R m14_T s := by
  intro s hs; cases hs
def m14_C : RTree (Nat × List (Nat × Nat × Nat)) := RE
def m14_t : Tabs := (0,11,m14_C.map (mkCut false m14_Z),(RN (RN (RN (RN (RL (13,12)) (RL (11,19))) (RL (7,3))) (RN (RN (RL (7,22)) (RL (21,37))) (RL (7,37)))) (RN (RN (RN (RL (11,10)) (RL (13,37))) (RL (11,25))) (RN (RL (7,38)) (RL (13,41))))),(RN (RN (RL (7,9,5,11,3,13)) (RL (11,5,9,7,3,13))) (RL (13,3,9,7,5,11))))
theorem m14_W : TabsP false m14_R m14_T m14_t := ⟨cutsGoodT m14_Y (rfl),RTree.allB_ok (rfl),RTree.allB_ok (rfl)⟩
noncomputable def m14_D5 : BTree StP := BL []
theorem m14_I5 : LevelNT false m14_T 5 m14_D5 := levelEmpty
noncomputable def m14_G6x0:=[([w4,w5,w6,w0,w1,w2],[3,9,7,8,11,13,6,10,2,1,4,5,12,14])]
noncomputable def m14_D6:=(BL m14_G6x0)
set_option maxHeartbeats 0 in theorem m14_C6x0 : K false m14_T m14_t 5 m14_D5 m14_G6x0 = true := rfl
theorem m14_I6 : LevelNT false m14_T 6 m14_D6 := (LL m14_B m14_W m14_I5 m14_C6x0)
theorem m14_L : LowN false m14_R m14_T 7 := lowSearchT m14_B m14_I6 47 (rfl)
def m15_T : Nat := 0xeaeaeae8eaeaeae8eaeaeae8eaeaeae8
def m15_R : List Nat := [0,1,2,3,4]
def m15_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,1,5),(3,1,9),(4,1,17)]
theorem m15_B : baseOK m15_T m15_R m15_E = true := rfl
def m15_Z : List SliceD := [(0xffff0000ffff0000ffff0000ffff,5,[0,1,2,3])]
theorem m15_Y : ∀ s ∈ m15_Z, SliceN false m15_R m15_T s := by
  unfold m15_Z
  simp only [List.forall_mem_cons]
  exact ⟨mkSlice (w:=0) m15_B m9_B m9_L rfl,by simp⟩
def m15_C : RTree (Nat × List (Nat × Nat × Nat)) := (RL (0,[]))
def m15_t : Tabs := (1,0,m15_C.map (mkCut false m15_Z),RE,RE)
theorem m15_W : TabsP false m15_R m15_T m15_t := ⟨cutsGoodT m15_Y (rfl),RTree.allB_ok (rfl),RTree.allB_ok (rfl)⟩
noncomputable def m15_D4 : BTree StP := BL []
theorem m15_I4 : LevelNT false m15_T 4 m15_D4 := levelEmpty
noncomputable def m15_G5x0:=[([w4,w5,w6,w0,w1],[1])]
noncomputable def m15_D5:=(BL m15_G5x0)
set_option maxHeartbeats 0 in theorem m15_C5x0 : K false m15_T m15_t 4 m15_D4 m15_G5x0 = true := rfl
theorem m15_I5 : LevelNT false m15_T 5 m15_D5 := (LL m15_B m15_W m15_I4 m15_C5x0)
theorem m15_L : LowN false m15_R m15_T 6 := lowSearchT m15_B m15_I5 48 (rfl)
def mtop_T : Nat := 0xfffffffafffc0000ff00000000000000
def mtop_R : List Nat := [0,1,2,3,4,5,6]
def mtop_E : List (Nat × Nat × Nat) := [(0,96,97),(1,80,82),(2,80,84),(3,48,56),(4,40,56),(5,24,56),(6,18,82)]
theorem mtop_B : baseOK mtop_T mtop_R mtop_E = true := rfl
def mtop_Z : List SliceD := [(0xf0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f,9,[6,4,5,3,0,1]),(0x33333333333333333333333333333333,9,[6,5,4,3,2,0]),(0x55555555555555555555555555555555,9,[6,4,5,3,2,1]),(0xcccccccccccccccccccccccccccccccc,8,[6,4,5,3,0,2]),(0xaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa,8,[6,5,4,3,1,2]),(0xff00ff00ff00ff0000000000000000,6,[4,5,2,0,1]),(0x550055005500550055005500550055,6,[6,4,2,5,1]),(0x330033003300330033003300330033,6,[6,5,2,4,0]),(0xff00ff00ff00ff00ff00ff00ff00ff,7,[6,4,5,2,0,1]),(0x80808080808080808080808080808080,5,[6,4,5,3]),(0x4000400040004000400040004000400,4,[4,5,6]),(0x550055005500550000000000000000,5,[4,2,5,1]),(0x55550000555500005555000055550000,6,[6,3,5,1,2]),(0xaaaa0000aaaa0000aaaa0000aaaa0000,6,[6,3,5,1,2]),(0x2000200020002000200020002000200,4,[4,5,6]),(0x330033003300330000000000000000,5,[5,2,4,0]),(0xcccccccc00000000cccccccc00000000,6,[6,3,4,0,2])]
theorem mtop_Y : ∀ s ∈ mtop_Z, SliceN false mtop_R mtop_T s := by
  unfold mtop_Z
  simp only [List.forall_mem_cons]
  exact ⟨mkSlice (w:=0) mtop_B m4_B m4_L rfl,mkSlice (w:=0) mtop_B m6_B m6_L rfl,mkSlice (w:=0) mtop_B m6_B m6_L rfl,mkSlice (w:=2) mtop_B m11_B m11_L rfl,mkSlice (w:=1) mtop_B m11_B m11_L rfl,mkSlice (w:=64) mtop_B m12_B m12_L rfl,mkSlice (w:=0) mtop_B m13_B m13_L rfl,mkSlice (w:=0) mtop_B m13_B m13_L rfl,mkSlice (w:=0) mtop_B m14_B m14_L rfl,mkSlice (w:=7) mtop_B m8_B m8_L rfl,mkSlice (w:=10) mtop_B m1_B m1_L rfl,mkSlice (w:=64) mtop_B m9_B m9_L rfl,mkSlice (w:=16) mtop_B m15_B m15_L rfl,mkSlice (w:=17) mtop_B m15_B m15_L rfl,mkSlice (w:=9) mtop_B m1_B m1_L rfl,mkSlice (w:=64) mtop_B m9_B m9_L rfl,mkSlice (w:=34) mtop_B m15_B m15_L rfl,by simp⟩
def mtop_C : RTree (Nat × List (Nat × Nat × Nat)) := (RN (RN (RN (RN (RN (RN (RN (RL (9,[])) (RL (0,[(1,1,4),(0,2,6)]))) (RL (0,[(0,1,2)]))) (RN (RN (RL (0,[])) (RL (0,[(1,2,5),(0,1,6)]))) (RL (2,[(0,0,2)])))) (RN (RN (RN (RL (7,[])) (RL (3,[(0,2,3)]))) (RL (0,[(1,3,5),(1,3,4)]))) (RN (RL (0,[(1,1,2)])) (RL (1,[(1,3,5),(0,1,6)]))))) (RN (RN (RN (RN (RL (16,[])) (RL (2,[(1,2,5),(0,1,6),(1,4,7)]))) (RL (1,[(0,1,2),(1,4,6)]))) (RN (RL (0,[(1,1,2),(0,0,6)])) (RL (0,[(1,3,4)])))) (RN (RN (RN (RL (3,[])) (RL (0,[(1,3,4),(1,2,5)]))) (RL (0,[(1,0,1)]))) (RN (RL (1,[(1,3,4)])) (RL (0,[(1,1,4),(1,2,5)])))))) (RN (RN (RN (RN (RN (RL (15,[])) (RL (1,[(1,2,5),(0,1,6),(1,4,7)]))) (RL (1,[(0,1,2)]))) (RN (RL (0,[(0,0,3)])) (RL (0,[(1,0,2)])))) (RN (RN (RN (RL (6,[])) (RL (2,[(1,3,5),(0,1,6)]))) (RL (2,[(0,0,1)]))) (RN (RL (2,[(1,2,5),(0,0,6)])) (RL (1,[(1,2,5)]))))) (RN (RN (RN (RN (RL (12,[])) (RL (2,[(1,3,5)]))) (RL (2,[(1,2,5),(0,1,6)]))) (RN (RL (0,[(1,0,1),(0,2,6)])) (RL (0,[(1,3,4),(0,0,6)])))) (RN (RN (RN (RL (2,[])) (RL (0,[(1,2,5)]))) (RL (1,[(1,3,5)]))) (RN (RL (0,[(0,1,3)])) (RL (1,[(1,2,5),(1,3,4)]))))))) (RN (RN (RN (RN (RN (RN (RL (10,[])) (RL (1,[(1,2,5),(0,1,6)]))) (RL (2,[(0,1,2)]))) (RN (RN (RL (0,[(1,0,2),(0,1,6)])) (RL (1,[(1,3,5),(0,1,6),(1,4,7)]))) (RL (1,[(0,0,1)])))) (RN (RN (RN (RL (13,[])) (RL (0,[(1,3,5),(0,1,6)]))) (RL (0,[(0,0,1)]))) (RN (RL (0,[(1,2,5),(0,0,6)])) (RL (0,[(1,1,4)]))))) (RN (RN (RN (RN (RL (11,[])) (RL (0,[(1,3,5)]))) (RL (1,[(1,1,2)]))) (RN (RL (0,[(1,3,5),(0,2,3)])) (RL (1,[(1,2,5),(0,0,6)])))) (RN (RN (RN (RL (8,[])) (RL (0,[(1,3,5),(0,0,6)]))) (RL (0,[(1,0,1),(0,3,6)]))) (RN (RL (3,[(1,3,4)])) (RL (0,[(1,1,4),(1,2,5),(0,6,7)])))))) (RN (RN (RN (RN (RN (RL (14,[])) (RL (0,[(1,1,4),(0,0,6)]))) (RL (2,[(0,1,2),(1,4,6)]))) (RN (RL (1,[(1,1,2),(0,0,6)])) (RL (0,[(1,0,2),(0,3,6)])))) (RN (RN (RN (RL (4,[])) (RL (2,[(1,3,5),(0,1,6),(1,4,7)]))) (RL (1,[(0,0,2)]))) (RN (RL (2,[(1,3,4)])) (RL (0,[(1,1,4),(1,3,5)]))))) (RN (RN (RN (RN (RL (5,[])) (RL (4,[(0,2,3)]))) (RL (4,[(1,3,4)]))) (RN (RL (0,[(1,3,4),(0,1,3)])) (RL (1,[(1,3,5),(0,0,6)])))) (RN (RN (RN (RL (1,[])) (RL (2,[(1,2,5)]))) (RL (0,[(0,0,2)]))) (RN (RL (0,[(0,2,3)])) (RL (0,[(1,3,4),(0,2,6)]))))))))
def mtop_t : Tabs := (82,44,mtop_C.map (mkCut false mtop_Z),(RN (RN (RN (RN (RN (RN (RL (84,81)) (RL (97,67))) (RL (100,70))) (RN (RN (RL (82,80)) (RL (82,19))) (RL (56,49)))) (RN (RN (RN (RL (97,96)) (RL (88,24))) (RL (82,24))) (RN (RL (82,67)) (RL (112,96))))) (RN (RN (RN (RN (RL (97,33)) (RL (97,73))) (RL (104,98))) (RN (RN (RL (88,81)) (RL (56,42))) (RL (56,51)))) (RN (RN (RN (RL (100,68)) (RL (97,80))) (RL (82,98))) (RN (RL (56,24)) (RL (97,98)))))) (RN (RN (RN (RN (RN (RL (100,98)) (RL (56,28))) (RL (82,66))) (RN (RN (RL (56,26)) (RL (97,35))) (RL (104,40)))) (RN (RN (RN (RL (82,26)) (RL (56,44))) (RL (56,41))) (RN (RL (112,80)) (RL (100,52))))) (RN (RN (RN (RN (RL (56,55)) (RL (82,74))) (RL (84,20))) (RN (RN (RL (82,81)) (RL (56,25))) (RL (84,69)))) (RN (RN (RN (RL (56,40)) (RL (112,48))) (RL (100,36))) (RN (RL (84,68)) (RL (82,50))))))),(RN (RN (RN (RN (RN (RN (RL (84,98,80,100,68,82)) (RL (104,52,96,56,40,100))) (RN (RL (112,24,80,56,48,82)) (RL (56,81,49,88,24,97)))) (RN (RN (RL (104,51,98,56,40,97)) (RL (82,40,96,56,48,100))) (RL (56,80,40,82,24,112)))) (RN (RN (RN (RL (112,67,96,82,80,97)) (RL (100,80,96,84,69,97))) (RL (82,40,98,56,26,100))) (RN (RN (RL (100,81,96,84,68,97)) (RL (56,67,41,82,24,97))) (RL (56,81,49,88,40,82))))) (RN (RN (RN (RN (RL (88,49,81,56,24,82)) (RL (82,40,98,56,50,97))) (RL (104,48,96,56,40,97))) (RN (RN (RL (112,26,48,82,80,56)) (RL (56,69,40,84,24,100))) (RL (112,40,96,56,48,100)))) (RN (RN (RN (RL (100,80,96,84,68,97)) (RL (88,51,80,56,25,82))) (RL (97,24,80,56,33,84))) (RN (RN (RL (82,40,98,56,26,104)) (RL (97,24,80,56,48,82))) (RL (56,67,40,82,24,97)))))) (RN (RN (RN (RN (RN (RL (88,53,81,56,24,84)) (RL (97,24,81,56,49,82))) (RN (RL (112,24,80,56,48,84)) (RL (82,40,96,56,48,97)))) (RN (RN (RL (82,40,98,56,18,100)) (RL (104,50,98,56,40,82))) (RL (56,96,24,97,40,112)))) (RN (RN (RN (RL (82,41,67,56,18,97)) (RL (112,41,96,56,48,97))) (RL (112,40,96,56,48,97))) (RN (RN (RL (84,96,80,100,68,112)) (RL (56,67,40,82,26,97))) (RL (100,80,96,84,36,82))))) (RN (RN (RN (RN (RL (97,26,67,56,33,82)) (RL (88,50,80,56,24,82))) (RL (56,68,40,84,24,100))) (RN (RN (RL (56,81,48,88,26,97)) (RL (97,24,80,56,48,84))) (RL (97,24,80,56,33,82)))) (RN (RN (RN (RL (82,40,98,56,18,97)) (RL (104,51,96,56,42,97))) (RL (84,96,80,100,20,97))) (RN (RN (RL (104,50,96,56,40,82)) (RL (84,41,69,56,20,97))) (RL (56,98,50,104,40,82))))))))
theorem mtop_W : TabsP false mtop_R mtop_T mtop_t := ⟨cutsGoodT mtop_Y (rfl),RTree.allB_ok (rfl),RTree.allB_ok (rfl)⟩
noncomputable def mtop_D3 : BTree StP := BL []
theorem mtop_I3 : LevelNT false mtop_T 3 mtop_D3 := levelEmpty
noncomputable def mtop_G4x0:=[([w0,w26,w27,w10,w3],[21,14,27,5,9,3,45,143])]
noncomputable def mtop_D4:=(BL mtop_G4x0)
set_option maxHeartbeats 0 in theorem mtop_C4x0 : K false mtop_T mtop_t 3 mtop_D3 mtop_G4x0 = true := rfl
theorem mtop_I4 : LevelNT false mtop_T 4 mtop_D4 := (LL mtop_B mtop_W mtop_I3 mtop_C4x0)
noncomputable def mtop_G5x0:=[([w21,w26,w14,w1,w2,w3],[21,14,5,27,3,18,29,46,154]),([w22,w13,w27,w1,w2,w3],[21,26,29,9,27,7,14,46,134]),([w0,w1,w100,w2,w3],[16,25,8,7,15,26,5,19,37,9,11,157,46]),([w0,w13,w27,w10,w2,w3],[21,23,27,29,7,3,45,54,0]),([w0,w26,w27,w1,w2,w3],[21,14,27,5,3,29,9,143,134,0]),([w0,w26,w14,w10,w1,w3],[21,39,27,14,18,3,45,49,0])]
noncomputable def mtop_D5:=(BL mtop_G5x0)
set_option maxHeartbeats 0 in theorem mtop_C5x0 : K false mtop_T mtop_t 4 mtop_D4 mtop_G5x0 = true := rfl
theorem mtop_I5 : LevelNT false mtop_T 5 mtop_D5 := (LL mtop_B mtop_W mtop_I4 mtop_C5x0)
noncomputable def mtop_G6x0:=[([w0,w26,w14,w1,w2,w3],[21,8,5,46,18,14,3,9,27,29,148,143,152,0]),([w0,w13,w14,w11,w1,w2,w3],[7,27,14,26,8,46,131,3,15,151,54,143,148]),([w5,w0,w1,w99,w2,w3],[19,8,7,9,37,1,18,15,146,25,5,26,45,11,46]),([w5,w0,w38,w26,w1,w2,w3],[6,4,5,14,18,1,3,45,134,48,149]),([w0,w1,w101,w2,w3],[6,7,22,19,45,16,10,25,3,129,11,37,132,57,56,145,46,58,130,0]),([w22,w13,w14,w1,w2,w3],[21,18,14,46,26,27,131,29,3,7,55,49,134,0]),([w5,w21,w7,w26,w1,w2,w3],[6,9,14,5,4,18,3,46,48,149,0])]
noncomputable def mtop_G6x1:=[([w0,w46,w14,w1,w2,w3],[46,29,7,15,27,9,16,40,8,143,21,131,49]),([w6,w0,w1,w89,w2,w3],[1,8,7,19,37,5,24,16,15,9,157,11,45,46]),([w4,w0,w1,w98,w2,w3],[25,7,5,37,8,16,15,2,3,45,19,9,146,11,46]),([w21,w13,w14,w1,w2,w3],[21,7,29,46,3,27,14,131,5,18,54,130,0]),([w0,w13,w27,w1,w2,w3],[21,7,46,29,3,9,15,143,14,148,151,0]),([w4,w0,w25,w1,w2,w29],[46,18,1,17,15,3,45,47,2,16,8,9]),([w6,w0,w1,w28,w2,w29],[1,13,5,11,15,26,2,19,8,17,20,45,33,50,46,51]),([w4,w0,w7,w27,w10,w2,w3],[21,5,12,4,7,29,45,16,33,23,3,0]),([w4,w22,w7,w27,w1,w2,w3],[21,5,14,4,26,29,9,7,48,136,0]),([w0,w13,w47,w1,w2,w3],[46,18,14,8,25,7,40,15,148,3,131,47,54]),([w0,w13,w14,w10,w1,w2,w3],[21,7,9,27,23,3,16,131,46,49,0]),([w5,w0,w7,w26,w10,w1,w3],[6,31,4,14,16,9,3,45,7,18,39,0]),([w5,w0,w25,w1,w28,w2],[48,28,14,2,6,8,7,45,50,1,5]),([w4,w0,w39,w27,w1,w2,w3],[4,21,5,14,2,3,45,9,29,33,130,136]),([w0,w13,w14,w1,w12,w2,w3],[18,21,8,15,29,131,46,152,49,143,148])]
noncomputable def mtop_D6:=(BN (BL mtop_G6x0) (BL mtop_G6x1))
set_option maxHeartbeats 0 in theorem mtop_C6x0 : K false mtop_T mtop_t 5 mtop_D5 mtop_G6x0 = true := rfl
set_option maxHeartbeats 0 in theorem mtop_C6x1 : K false mtop_T mtop_t 5 mtop_D5 mtop_G6x1 = true := rfl
theorem mtop_I6 : LevelNT false mtop_T 6 mtop_D6 := (LN (LL mtop_B mtop_W mtop_I5 mtop_C6x0) (LL mtop_B mtop_W mtop_I5 mtop_C6x1))
noncomputable def mtop_G7x0:=[([w4,w6,w40,w1,w2,w9,w3],[129,47,1,13,6,25,5,10,2,20,16,3,45,51]),([w4,w5,w7,w1,w34,w2,w3],[46,47,1,6,18,8,48,2,12,4,26,127,136]),([w5,w6,w41,w1,w8,w2,w3],[133,2,17,6,25,1,28,14,24,132,9,11,45,53]),([w4,w5,w7,w32,w1,w2,w3],[46,3,47,2,15,7,1,48,12,4,6,127,147]),([w5,w0,w7,w13,w11,w1,w2,w3],[12,10,3,8,14,4,26,131,48,7,137,0]),([w5,w0,w80,w1,w2,w3],[45,50,8,6,25,5,7,3,18,34,126,56,57,127,134]),([w4,w0,w7,w14,w1,w12,w2,w3],[13,4,5,21,15,12,8,29,46,131,164,0]),([w5,w6,w0,w1,w93,w2,w3],[50,4,2,17,142,24,1,9,14,32,28,11,60]),([w5,w22,w7,w1,w8,w2,w3],[6,133,2,17,1,4,26,28,14,9,132,13,53]),([w6,w22,w24,w1,w8,w2,w3],[2,133,21,17,1,19,14,24,132,9,27,28,45,53]),([w4,w6,w0,w1,w35,w9,w3],[4,13,1,6,129,47,5,2,10,20,16,30,51]),([w5,w6,w0,w33,w94,w2,w3],[4,17,2,32,9,50,1,24,14,142,11,48,47]),([w4,w0,w7,w27,w1,w2,w3],[46,3,14,21,5,29,9,15,130,7,45,153,151,0]),([w4,w6,w0,w1,w35,w107,w3],[4,13,1,6,129,47,5,2,10,20,16,30,51]),([w4,w6,w0,w1,w2,w106,w3],[47,129,4,1,13,6,5,10,2,20,30,59,57])]
noncomputable def mtop_G7x1:=[([w6,w0,w1,w90,w2,w3],[45,6,19,7,22,1,16,10,3,25,129,2,11,20,132,145,106,46,58,57,56,130,0]),([w5,w0,w7,w1,w31,w2,w3],[48,23,3,6,2,127,9,1,45,7,55,149]),([w4,w0,w7,w14,w10,w1,w2,w3],[21,5,7,4,12,13,3,45,2,16,33,23,47,0]),([w5,w22,w7,w13,w1,w2,w3],[46,18,3,12,14,6,50,4,26,1,7,48,131,134,0]),([w4,w0,w7,w47,w1,w2,w3],[46,14,18,5,4,8,131,3,9,7,45,15,164,0]),([w4,w6,w0,w11,w1,w2,w29,w3],[4,1,17,5,22,19,15,2,51,128,45,46,49,135]),([w6,w0,w24,w1,w31,w2,w3],[127,1,21,23,7,27,3,45,2,16,55,53,142,154]),([w4,w21,w7,w14,w1,w2,w3],[46,21,14,5,4,29,3,131,18,12,7,48,130,0]),([w4,w0,w25,w14,w1,w2,w3],[46,29,3,7,27,15,12,16,45,2,21,47,130]),([w4,w0,w25,w83,w1,w2,w3],[46,25,18,15,3,7,12,8,45,2,16,6,47,130])]
noncomputable def mtop_G7x2:=[([w5,w6,w0,w33,w8,w2,w3],[4,17,2,32,9,5,24,1,50,142,11,14,48]),([w4,w5,w0,w7,w11,w1,w12,w2],[12,4,1,41,22,2,5,10,26,47,42,6,32,30,136,127]),([w4,w5,w6,w0,w10,w11,w12],[4,128,6,1,12,22,2,11,17,52,5,13,10,16,34,19,127,51,133]),([w6,w21,w23,w1,w2,w9,w3],[6,1,13,129,17,11,10,140,5,2,3,25,16,20,45,55]),([w5,w0,w1,w50,w2,w3],[45,23,11,3,34,6,9,7,22,127,19,5,25,111,56,128,57,145,0]),([w4,w21,w7,w1,w2,w9,w3],[46,6,47,1,23,5,4,2,3,13,17,10,16,20,130,55]),([w4,w0,w25,w1,w2,w9,w3],[46,16,25,10,17,5,8,1,9,2,3,6,47,45,130,0]),([w6,w0,w43,w1,w2,w9,w3],[1,13,140,6,17,25,45,2,11,10,24,5,16,20,55,129,138]),([w4,w6,w0,w85,w1,w2,w3],[4,1,7,5,28,138,20,3,15,2,11,146,45,60,46]),([w6,w0,w1,w28,w2,w9,w3],[45,11,13,10,5,30,2,8,172,19,1,26,17,28,129,138,0]),([w4,w6,w0,w11,w1,w2,w29],[128,4,1,17,22,5,2,11,156,19,15,51,3,45,46,49]),([w5,w0,w7,w26,w1,w2,w3],[48,18,3,6,14,9,5,8,134,45,144,152,0])]
noncomputable def mtop_G7x3:=[([w6,w0,w45,w1,w8,w2,w3],[2,133,17,19,45,20,1,9,3,25,28,15,24,174,53]),([w6,w0,w1,w8,w2,w29,w3],[128,11,17,15,1,37,13,22,2,19,25,171,45,0]),([w5,w6,w0,w1,w28,w12,w2],[4,128,6,1,8,9,2,5,13,11,10,150,45,48,51,163]),([w5,w0,w7,w13,w10,w1,w2,w3],[6,12,17,4,16,23,3,1,45,5,50,0]),([w5,w0,w7,w1,w28,w2,w3],[48,13,14,9,4,8,2,15,50,1,7,24,5,45,127,150,0]),([w4,w6,w0,w30,w11,w2,w3],[4,139,7,38,1,5,11,155,24,3,10,45,54,46,52,49]),([w4,w5,w0,w7,w1,w2,w36,w3],[12,22,4,10,23,5,14,147,144,137,54,49]),([w5,w0,w7,w1,w8,w12,w2,w3],[4,2,28,9,5,1,10,6,20,22,50,46,127,170,150]),([w6,w0,w42,w1,w2,w9,w3],[6,1,8,16,25,140,45,3,11,2,129,20]),([w5,w21,w7,w1,w8,w2,w3],[6,10,9,2,7,24,1,28,4,130,133,14,53,149,127]),([w5,w0,w25,w1,w8,w2,w3],[48,13,7,25,15,5,9,2,1,22,3,6,45,50,28,127,0]),([w6,w0,w24,w1,w8,w12,w2,w3],[2,4,28,9,5,1,21,15,20,22,50,46,127,173,150]),([w4,w0,w7,w1,w2,w29,w3],[46,47,1,18,8,5,20,45,2,17,15,9,146,156,0]),([w5,w6,w0,w1,w31,w12,w3],[4,128,31,6,2,16,34,9,22,127,1,20,45,48,51]),([w6,w0,w23,w1,w2,w29,w3],[46,17,1,18,8,20,9,140,2,15,128,45]),([w6,w0,w24,w1,w28,w2,w3],[50,45,15,2,26,27,28,5,9,133,1,24,8,46,127,150]),([w4,w0,w39,w14,w1,w2,w3],[46,3,29,33,5,131,21,45,12,18,8,14,47,130,0]),([w4,w0,w30,w1,w49,w2,w3],[11,6,129,7,5,1,3,25,10,16,45,138,130,57])]
noncomputable def mtop_G7x4:=[([w4,w0,w82,w1,w2,w3],[45,47,27,21,38,7,9,3,5,16,15,57,142,56,120]),([w4,w22,w7,w14,w1,w2,w3],[46,3,29,5,4,14,47,12,21,18,26,2,7,48,66,0]),([w4,w5,w0,w78,w1,w2,w3],[4,6,33,31,13,8,12,15,132,3,157,130,56,57,58]),([w5,w0,w1,w31,w50,w2,w3],[127,16,25,2,6,3,9,45,22,19,7,128,56]),([w5,w6,w0,w1,w87,w2,w3],[4,2,127,10,18,6,24,1,9,8,7,46,146,45]),([w4,w0,w1,w49,w2,w3],[45,6,7,19,38,5,16,3,10,139,25,11,113,57,51,129,56,46,58,0]),([w0,w13,w14,w1,w2,w3],[46,14,18,21,3,5,29,7,27,9,8,15,160,56,161,0]),([w4,w5,w7,w1,w34,w3],[46,47,1,4,2,26,6,18,12,48,7,8,127,136]),([w4,w5,w0,w1,w97,w2,w3],[127,12,8,1,7,6,25,45,3,138,18,46]),([w5,w21,w7,w13,w1,w2,w3],[6,48,14,23,12,4,50,3,1,5,7,46,68,0]),([w5,w0,w25,w13,w1,w2,w3],[48,18,14,12,6,1,7,8,134,50,45,5,3]),([w5,w0,w25,w81,w1,w2,w3],[48,18,25,15,7,12,1,6,8,132,45,3,50]),([w6,w0,w1,w31,w2,w9,w3],[23,6,1,25,127,45,3,11,2,16,20,129,46]),([w5,w0,w7,w46,w1,w2,w3],[48,18,50,15,1,6,5,137,45,16,8,0]),([w5,w0,w38,w13,w1,w2,w3],[6,48,14,23,12,131,3,45,7,15,54,134,0]),([w4,w5,w7,w32,w2,w3],[46,47,1,3,2,4,18,15,12,48,7,6,127,147]),([w4,w5,w0,w7,w1,w2,w36],[144,31,14,4,23,22,10,3,9,147,46,54,49,52,137])]
noncomputable def mtop_G7x5:=[([w4,w0,w7,w11,w1,w2,w9,w3],[4,1,17,5,22,26,2,47,10,3,156,139,45,46,167]),([w4,w22,w7,w1,w2,w9,w3],[46,13,3,5,8,1,20,4,47,2,26,17,16,55,132,136,139]),([w6,w0,w23,w30,w1,w2,w3],[6,1,7,129,11,10,3,16,25,45,2,55,146,52,138,155]),([w6,w0,w1,w31,w96,w2,w3],[127,1,3,23,25,45,6,2,9,31,7,16,20,129,46]),([w6,w0,w23,w11,w1,w2,w9,w3],[1,4,17,5,9,2,11,8,128,3,24,140,176,155]),([w4,w0,w7,w30,w1,w2,w3],[46,3,1,7,10,6,5,139,2,45,16,53,136]),([w6,w0,w44,w1,w8,w2,w3],[21,1,7,27,15,24,19,45,133,2,142]),([w6,w0,w30,w1,w8,w2,w3],[129,11,3,10,2,28,7,25,5,1,45,138,24,46,50]),([w6,w0,w30,w1,w91,w2,w3],[1,11,3,10,7,16,129,12,45,25,2,5,20,138,46]),([w4,w0,w7,w14,w11,w1,w2,w3],[5,7,4,12,22,26,2,14,3,15,47,45,46,153,151,0]),([w5,w0,w7,w13,w1,w12,w2,w3],[12,8,6,10,18,4,1,46,20,50,144,152,0]),([w5,w6,w0,w1,w28,w12,w2,w3],[4,2,13,10,5,9,1,11,8,128,45,50,48,51,162])]
noncomputable def mtop_D7:=(BN (BN (BL mtop_G7x0) (BN (BL mtop_G7x1) (BL mtop_G7x2))) (BN (BL mtop_G7x3) (BN (BL mtop_G7x4) (BL mtop_G7x5))))
set_option maxHeartbeats 0 in theorem mtop_C7x0 : K false mtop_T mtop_t 6 mtop_D6 mtop_G7x0 = true := rfl
set_option maxHeartbeats 0 in theorem mtop_C7x1 : K false mtop_T mtop_t 6 mtop_D6 mtop_G7x1 = true := rfl
set_option maxHeartbeats 0 in theorem mtop_C7x2 : K false mtop_T mtop_t 6 mtop_D6 mtop_G7x2 = true := rfl
set_option maxHeartbeats 0 in theorem mtop_C7x3 : K false mtop_T mtop_t 6 mtop_D6 mtop_G7x3 = true := rfl
set_option maxHeartbeats 0 in theorem mtop_C7x4 : K false mtop_T mtop_t 6 mtop_D6 mtop_G7x4 = true := rfl
set_option maxHeartbeats 0 in theorem mtop_C7x5 : K false mtop_T mtop_t 6 mtop_D6 mtop_G7x5 = true := rfl
theorem mtop_I7 : LevelNT false mtop_T 7 mtop_D7 := (LN (LN (LL mtop_B mtop_W mtop_I6 mtop_C7x0) (LN (LL mtop_B mtop_W mtop_I6 mtop_C7x1) (LL mtop_B mtop_W mtop_I6 mtop_C7x2))) (LN (LL mtop_B mtop_W mtop_I6 mtop_C7x3) (LN (LL mtop_B mtop_W mtop_I6 mtop_C7x4) (LL mtop_B mtop_W mtop_I6 mtop_C7x5))))
noncomputable def mtop_G8x0:=[([w4,w5,w0,w38,w7,w1,w2,w3],[46,3,12,14,23,5,6,131,4,48,2,7,15,58,132,0]),([w4,w5,w6,w41,w1,w2,w3],[55,49,1,13,11,3,96,17,52,8,6,53,45,0]),([w5,w6,w22,w0,w1,w8,w2,w3],[48,50,2,17,26,6,9,1,14,11,13,132,45,51,53,0]),([w4,w6,w22,w24,w1,w2,w3],[55,2,17,8,21,52,1,53,66,12,13,5,27,19,14,3,45,117,127,158,0]),([w5,w6,w0,w1,w31,w2,w3],[4,2,6,16,17,48,9,3,22,45,19,1,5,127,51,11,109,110,57,145,0]),([w4,w5,w6,w0,w11,w1,w12,w2],[128,4,6,1,12,22,2,10,26,11,31,41,135,20,42,19,47,51,49,0]),([w4,w6,w0,w24,w11,w1,w2,w3],[50,135,4,1,22,7,3,2,15,5,24,19,45,47,54,46,49]),([w4,w5,w22,w7,w1,w2,w3],[55,17,6,8,2,12,52,53,1,13,4,5,26,14,136,46,131,127,0]),([w4,w6,w0,w1,w12,w2,w9,w3],[129,11,23,1,6,5,4,140,13,10,49,16,8,20,46,50,45]),([w5,w6,w0,w23,w11,w1,w2,w3],[50,10,2,175,4,1,3,9,8,11,24,14,7,54,53,161,127,128,0]),([w4,w5,w0,w25,w7,w1,w2,w3],[46,47,18,15,4,7,3,132,12,45,16,14,6,130,50,0]),([w4,w5,w6,w0,w11,w1,w12,w2,w3],[4,12,1,22,5,2,10,11,19,165,166,54,47,50,49,127]),([w4,w6,w0,w1,w2,w9,w3,w53],[47,129,4,1,13,6,5,10,2,20,16,30,46,51,0]),([w4,w5,w0,w7,w11,w1,w2,w3],[47,10,1,12,4,5,2,22,26,14,139,3,7,45,131,50,46,153,0])]
noncomputable def mtop_G8x1:=[([w6,w0,w1,w8,w2,w9,w3],[45,6,19,17,22,1,28,2,11,10,24,129,25,20,132,145,105,46,53,55,56,130,0]),([w4,w5,w6,w0,w10,w1,w12,w3],[128,4,6,1,13,5,17,19,12,44,127,2,10,16,20,34,51,52,0]),([w6,w0,w23,w1,w2,w9,w3],[45,6,1,18,8,17,25,11,10,2,3,140,5,16,20,129,55,121,0]),([w4,w5,w6,w0,w1,w34,w2,w3],[46,47,2,6,8,18,1,48,12,11,19,26,127,141,0]),([w4,w5,w6,w0,w1,w35,w2,w3],[50,4,2,54,6,13,47,67,30,140,57,0]),([w4,w0,w7,w1,w2,w9,w3],[46,5,18,3,1,10,17,4,20,2,8,127,16,45,55,136,0]),([w5,w6,w0,w11,w1,w8,w2,w3],[145,19,2,10,3,9,4,7,1,133,22,5,14,24,48,51]),([w5,w6,w0,w1,w8,w2,w3,w54],[50,4,142,24,2,17,1,9,5,32,28,11,14,48,0]),([w4,w6,w21,w0,w1,w2,w9,w3],[46,47,1,6,23,5,2,10,3,13,19,17,16,20,45,130,51,49,0]),([w4,w6,w37,w0,w1,w2,w9,w3],[46,47,1,5,13,4,2,8,20,36,17,10,16,3,130,45,49,55]),([w4,w6,w0,w10,w1,w2,w9,w3],[127,1,4,6,13,17,5,129,11,30,16,20,45,49,51]),([w5,w6,w0,w11,w1,w92,w2,w3],[135,4,2,10,9,3,19,14,22,1,133,7,24,48,47,54]),([w5,w6,w0,w42,w1,w2,w3],[50,4,2,8,17,6,108,3,9,101,1,18,14,57,58,51,127,134,0]),([w4,w5,w6,w0,w1,w103,w2,w3],[48,50,1,4,7,14,46,2,8,36,15,54,128,49]),([w4,w5,w6,w0,w86,w1,w2,w3],[46,7,1,3,127,4,15,48,18,9,49,52,45]),([w4,w5,w6,w0,w32,w1,w2,w3],[46,47,1,3,7,15,12,48,2,11,19,6,127,141,0]),([w4,w5,w6,w0,w84,w1,w2,w3],[127,4,1,13,10,3,12,7,5,138,6,2,8,45,46]),([w4,w0,w7,w14,w1,w2,w3],[46,3,29,5,14,21,12,18,4,7,2,8,15,45,47,136,0]),([w4,w5,w6,w0,w33,w2,w3],[47,4,49,1,24,17,62,50,11,32,56,0])]
noncomputable def mtop_G8x2:=[([w5,w6,w21,w0,w1,w8,w2,w3],[48,6,7,2,10,9,50,24,51,19,13,45,53,130,132,127,0]),([w5,w6,w37,w0,w1,w8,w2,w3],[48,50,2,10,9,4,1,35,24,132,13,7,6,45,51,53]),([w5,w6,w0,w10,w1,w8,w2,w3],[30,4,2,133,17,6,5,1,9,28,128,11,45,51]),([w4,w6,w0,w44,w1,w2,w3],[47,4,1,21,28,15,118,5,3,119,7,49,56,58,142,0]),([w4,w6,w0,w30,w1,w2,w3],[4,1,6,7,5,46,28,3,10,45,11,139,49,125,19,83,52,56,51,129,0]),([w4,w5,w7,w1,w2,w3,w52],[46,47,1,4,2,6,8,18,26,48,12,7,15,61,127,147,0]),([w5,w0,w7,w1,w8,w2,w3],[48,9,7,6,2,22,28,4,1,24,15,133,45,107,58,149,0]),([w6,w0,w24,w1,w8,w2,w3],[45,21,7,2,19,22,28,15,24,133,1,27,9,53,104,46,154,0]),([w4,w5,w0,w7,w1,w2,w51,w3],[144,6,31,14,4,22,23,9,10,3,147,54,55,49,53,137,0])]
noncomputable def mtop_G8x3:=[([w4,w6,w0,w24,w10,w1,w2,w3],[127,1,21,4,17,13,5,16,3,49,168,45,53,52]),([w4,w5,w6,w0,w1,w2,w36],[51,49,4,22,10,1,65,23,11,5,9,14,64,54,58,46,137,141,0]),([w4,w6,w0,w11,w1,w2,w9,w3],[135,4,1,26,5,17,22,19,10,2,11,30,47,45,51,46,49,159,0]),([w5,w6,w0,w23,w10,w1,w2,w3],[127,1,6,4,17,13,12,16,3,2,5,128,45,23,52]),([w4,w5,w0,w7,w10,w1,w2,w3],[127,6,12,4,1,17,13,3,16,5,2,45,33,23,139,52,0]),([w4,w5,w6,w0,w1,w102,w2,w3],[46,3,54,2,9,18,4,127,7,8,6,52,48,45]),([w4,w5,w6,w0,w32,w2,w3],[46,47,1,3,2,15,12,18,48,11,19,7,6,49,127,141,0]),([w4,w5,w6,w75,w1,w2,w3],[51,49,52,13,10,3,54,53,6,45]),([w4,w5,w6,w40,w1,w2,w3],[51,53,52,13,10,6,2,90,54,3,45,49,0]),([w6,w0,w23,w24,w1,w2,w3],[52,1,8,31,21,7,53,4,15,85,84,2,12,18,3,55,74,127,134]),([w4,w5,w6,w0,w1,w34,w3],[46,47,1,2,6,8,12,18,26,48,11,19,7,51,127,141,0]),([w4,w5,w6,w0,w1,w35,w3],[50,4,54,2,6,13,47,67,30,57,0])]
noncomputable def mtop_G8x4:=[([w4,w5,w21,w7,w1,w2,w3],[55,10,6,13,1,3,53,52,2,4,12,5,46,14,7,23,131,127,144,0]),([w4,w5,w0,w25,w1,w2,w3],[47,13,27,10,1,6,5,2,12,3,50,7,16,8,137,63,132,127,0]),([w4,w5,w0,w76,w1,w2,w3],[45,52,6,23,12,4,1,3,2,7,15,55,53,159]),([w4,w5,w0,w77,w1,w2,w3],[45,52,6,8,12,2,4,1,7,3,18,34,55,128,53]),([w4,w5,w0,w79,w1,w2,w3],[45,52,8,6,12,1,25,7,2,3,18,15,55,53,127,137]),([w4,w0,w24,w7,w1,w2,w3],[46,3,52,12,1,2,15,18,45,21,7,8,53,127,136]),([w4,w5,w0,w39,w7,w1,w2,w3],[46,3,12,18,8,5,131,14,4,6,48,1,33,52,130,0]),([w4,w5,w0,w1,w48,w2,w3],[45,6,7,19,38,12,5,16,34,3,127,25,11,49,80,81,51,128,56,58,135,0]),([w5,w6,w21,w23,w1,w2,w3],[53,6,1,13,10,7,52,68,12,2,55,3,25,23,45,116,128,0]),([w4,w6,w22,w0,w1,w2,w9,w3],[46,47,1,20,8,5,13,26,17,49,11,16,45,55,132,129,139,0]),([w5,w0,w7,w13,w1,w2,w3],[48,12,18,14,6,3,4,8,7,1,5,15,45,50,134,0]),([w5,w6,w0,w43,w1,w2,w3],[52,10,2,13,4,100,1,99,55,8,6,5,9,7,24,57,59,51,127,138,0]),([w4,w6,w0,w45,w1,w2,w3],[50,4,2,17,8,1,122,13,5,20,19,53,15,3,49,56,51,127,0]),([w4,w5,w6,w0,w10,w11,w2,w3],[135,4,12,1,17,5,24,11,22,127,13,2,43,16,38,3,52,49,0]),([w4,w5,w6,w0,w33,w1,w2,w3],[47,4,1,17,49,24,62,50,11,32,133,56,0]),([w5,w0,w23,w7,w1,w2,w3],[46,3,18,12,52,1,8,6,2,7,15,55,45,53,127,134]),([w5,w6,w0,w1,w28,w2,w3],[4,2,10,13,98,112,8,11,9,14,1,163,24,5,19,51,48,7,169,0]),([w4,w5,w0,w10,w1,w48,w2,w3],[127,27,30,12,16,17,5,6,13,128,11,23,45,54,49])]
noncomputable def mtop_G8x5:=[([w4,w5,w0,w7,w1,w12,w2,w3],[47,23,1,4,5,6,10,2,12,127,8,46,13,20,131,144,0]),([w4,w6,w0,w10,w1,w95,w2,w3],[30,127,4,1,13,17,5,6,16,129,11,49,45]),([w5,w6,w0,w23,w1,w12,w2,w3],[50,128,8,6,1,12,2,10,4,20,46,18,54]),([w4,w5,w6,w0,w1,w2,w108,w3],[46,47,23,2,4,1,48,15,35,8,49,135,51]),([w5,w6,w0,w10,w1,w88,w2,w3],[30,127,4,1,9,16,17,6,2,54,11,13,45,128]),([w4,w5,w6,w0,w1,w2,w36,w3],[4,23,1,49,51,10,22,11,5,65,64,14,137,141,54,0]),([w5,w6,w0,w1,w8,w12,w2,w3],[128,4,2,6,28,10,9,5,11,1,22,20,32,48,50,45,51,162,0]),([w4,w6,w0,w24,w1,w12,w2,w3],[50,23,1,4,158,21,49,47,13,15,20,8,45,46,160,127,135,0]),([w4,w6,w0,w1,w2,w29,w3],[4,13,1,17,5,46,15,19,20,8,45,2,127,71,70,11,49,52,128,51,0]),([w4,w6,w0,w1,w12,w2,w105,w3],[128,4,23,1,6,5,10,11,8,49,13,46,20,140,50,45])]
noncomputable def mtop_D8:=(BN (BN (BL mtop_G8x0) (BL mtop_G8x1)) (BN (BN (BL mtop_G8x2) (BL mtop_G8x3)) (BN (BL mtop_G8x4) (BL mtop_G8x5))))
set_option maxHeartbeats 0 in theorem mtop_C8x0 : K false mtop_T mtop_t 7 mtop_D7 mtop_G8x0 = true := rfl
set_option maxHeartbeats 0 in theorem mtop_C8x1 : K false mtop_T mtop_t 7 mtop_D7 mtop_G8x1 = true := rfl
set_option maxHeartbeats 0 in theorem mtop_C8x2 : K false mtop_T mtop_t 7 mtop_D7 mtop_G8x2 = true := rfl
set_option maxHeartbeats 0 in theorem mtop_C8x3 : K false mtop_T mtop_t 7 mtop_D7 mtop_G8x3 = true := rfl
set_option maxHeartbeats 0 in theorem mtop_C8x4 : K false mtop_T mtop_t 7 mtop_D7 mtop_G8x4 = true := rfl
set_option maxHeartbeats 0 in theorem mtop_C8x5 : K false mtop_T mtop_t 7 mtop_D7 mtop_G8x5 = true := rfl
theorem mtop_I8 : LevelNT false mtop_T 8 mtop_D8 := (LN (LN (LL mtop_B mtop_W mtop_I7 mtop_C8x0) (LL mtop_B mtop_W mtop_I7 mtop_C8x1)) (LN (LN (LL mtop_B mtop_W mtop_I7 mtop_C8x2) (LL mtop_B mtop_W mtop_I7 mtop_C8x3)) (LN (LL mtop_B mtop_W mtop_I7 mtop_C8x4) (LL mtop_B mtop_W mtop_I7 mtop_C8x5))))
noncomputable def mtop_G9x0:=[([w4,w5,w0,w7,w1,w2,w3],[6,31,10,13,4,1,46,12,3,7,8,2,53,72,14,73,52,0]),([w4,w6,w0,w1,w2,w9,w3],[4,13,1,6,5,46,17,57,3,45,10,11,2,8,124,123,19,16,20,49,58,0]),([w5,w6,w0,w1,w8,w2,w3],[4,2,10,6,48,7,9,24,1,13,19,103,102,22,56,11,51,58,0]),([w4,w6,w0,w24,w1,w2,w3],[1,13,4,21,7,5,46,3,9,57,45,8,2,19,15,52,16,114,115,49,0]),([w4,w5,w6,w0,w1,w12,w2,w3],[4,23,1,12,93,94,92,5,2,19,32,47,8,10,11,128,13,6,140,57,46,51,0]),([w4,w5,w6,w0,w1,w2,w3,w54],[47,4,49,1,13,24,95,17,50,11,32,59,60,0]),([w5,w6,w0,w23,w1,w2,w3],[6,1,10,4,18,7,91,8,97,56,52,2,11,3,9,5,46,54,0]),([w4,w5,w6,w0,w1,w2,w109,w3],[46,1,49,4,18,3,9,6,48,35,19,8,15,59,57,52,135,0]),([w4,w5,w6,w0,w1,w2,w3,w52],[46,47,1,12,2,6,8,18,26,48,11,19,7,15,59,60,61,127,141,0]),([w4,w5,w6,w0,w1,w2,w51,w3],[51,49,4,22,10,3,1,69,23,11,5,9,14,6,82,54,59,58,137,141,0]),([w4,w5,w6,w0,w1,w2,w3,w53],[50,4,54,2,10,6,13,47,89,30,59,60,0]),([w4,w5,w6,w22,w0,w1,w2,w3],[55,2,26,35,52,8,12,76,49,1,11,13,17,6,14,53,56,57,51,127,0]),([w4,w5,w6,w21,w0,w1,w2,w3],[55,10,2,6,52,13,53,1,75,12,5,19,3,36,7,23,51,56,57,49,127,0]),([w4,w5,w6,w37,w0,w1,w2,w3],[52,10,13,1,4,12,6,53,63,35,2,55,8,5,36,3,56,57,51,49,127,137,0]),([w4,w5,w6,w0,w10,w1,w2,w3],[4,30,12,1,5,17,13,127,6,77,11,79,54,2,23,78,19,36,35,52,56,57,46,135,0]),([w4,w5,w6,w0,w1,w104,w2,w3],[46,2,54,4,7,3,9,36,8,15,11,6,48,59,56,60,52,128,0]),([w4,w5,w6,w0,w11,w1,w2,w3],[4,12,1,7,31,22,135,26,10,2,50,11,30,88,86,19,14,87,139,56,46,49,0])]
noncomputable def mtop_D9:=(BL mtop_G9x0)
set_option maxHeartbeats 0 in theorem mtop_C9x0 : K false mtop_T mtop_t 8 mtop_D8 mtop_G9x0 = true := rfl
theorem mtop_I9 : LevelNT false mtop_T 9 mtop_D9 := (LL mtop_B mtop_W mtop_I8 mtop_C9x0)
noncomputable def mtop_G10x0:=[([w4,w5,w6,w0,w1,w2,w3],[4,13,1,10,31,6,60,7,61,59,8,9,2,19,3,11,0])]
noncomputable def mtop_D10:=(BL mtop_G10x0)
set_option maxHeartbeats 0 in theorem mtop_C10x0 : K false mtop_T mtop_t 9 mtop_D9 mtop_G10x0 = true := rfl
theorem mtop_I10 : LevelNT false mtop_T 10 mtop_D10 := (LL mtop_B mtop_W mtop_I9 mtop_C10x0)
theorem mtop_L : LowN false mtop_R mtop_T 11 := lowSearchT mtop_B mtop_I10 53 (rfl)
def target (x : Fin 7 → Bool) : Bool := (340282366524792815207149147427021258752 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)
def theInputs : List Sig := rootsW [0,1,2,3,4,5,6]
def graph : Sig := W stop_T
theorem sameT : mtop_T = stop_T := rfl
theorem graph_eq_T : stop_T = 340282366524792815207149147427021258752 := rfl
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

theorem tooSmall (h : PEqualNP.MetaComplexity.HasCircuitSize 7 target 10) : False := by
  classical
  obtain ⟨C, legal, hs, correct⟩ := h
  have hs' : C.gates.length ≤ 10 := hs
  by_cases h0 : C.gates.countP isNot = 0
  · have hnot : ∀ g ∈ C.gates, isNot g = false := by
      intro g hg
      cases hng : isNot g
      · rfl
      · have : 0 < C.gates.countP isNot := List.countP_pos_iff.mpr ⟨g, hg, hng⟩
        omega
    obtain ⟨k, hk, run⟩ := physical_false C legal hnot correct
    exact excludes (u:=false) (L:=11) mtop_L k (by omega) run
  · have hpart := countP_part isNot C.gates
    obtain ⟨k, hk, run⟩ := physical_true C legal correct
    exact excludes (u:=true) (L:=10) stop_L k (by omega) run

open PEqualNP.MetaComplexity

def tableWitness : Circuit := ⟨[⟨.or, [3, 2]⟩, ⟨.or, [1, 7]⟩, ⟨.or, [7, 0]⟩, ⟨.and, [6, 9]⟩, ⟨.and, [4, 8]⟩, ⟨.or, [10, 4]⟩, ⟨.and, [5, 12]⟩, ⟨.or, [3, 6]⟩, ⟨.and, [13, 14]⟩, ⟨.and, [11, 6]⟩, ⟨.or, [16, 15]⟩], 17⟩

set_option maxHeartbeats 0 in
theorem upper : HasCircuitSize 7 target 11 := by
  refine ⟨tableWitness, by simp [FanInTwo, tableWitness], by decide, ?_⟩
  decide +kernel

theorem lower (t : ℕ) (h : HasCircuitSize 7 target t) : 11 ≤ t := by
  by_contra! small
  obtain ⟨C, legal, size, eval⟩ := h
  apply tooSmall
  exact ⟨C, legal, by omega, eval⟩

end PEqualNP.Outside.V_meta_114121__k11

theorem PEqualNP.Outside.V_meta_114121__k11 : (PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (340282366524792815207149147427021258752 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 11 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (340282366524792815207149147427021258752 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 11 ≤ t) :=
  ⟨PEqualNP.Outside.V_meta_114121__k11.upper, PEqualNP.Outside.V_meta_114121__k11.lower⟩
