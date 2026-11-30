import PEqualNP.Defs

namespace PEqualNP.Outside.V_meta_113054__k11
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
def w1:=0xaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa
def w2:=0xffffffff00000000ffffffff00000000
def w3:=0xffffffffffffffff0000000000000000
def w4:=0xcccccccccccccccccccccccccccccccc
def w5:=0xf0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0
def w6:=0xffff0000ffff0000ffff0000ffff0000
def w7:=0xffffccccffffccccffffccccffffcccc
def w8:=0xfffff0f0fffff0f0fffff0f0fffff0f0
def w9:=0xffaaffaaffaaffaaffaaffaaffaaffaa
def w10:=0xffffffffffff0000ffffffffffff0000
def w11:=0xffffffffff00ff00ffffffffff00ff00
def w12:=0xffffffffaaaaaaaaffffffffaaaaaaaa
def w13:=0xfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfc
def w14:=0xc0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0
def w15:=0xffccffccffccffccffccffccffccffcc
def w16:=0xfff0fff0fff0fff0fff0fff0fff0fff0
def w17:=0xffffff00ffff0000ffffff00ffff0000
def w18:=0xffffffffccccccccffffffffcccccccc
def w19:=0xfffffffff0f0f0f0fffffffff0f0f0f0
def w20:=0xcc00cc00cc00cc00cc00cc00cc00cc00
def w21:=0xf000f000f000f000f000f000f000f000
def w22:=0xff00ff0000000000ff00ff0000000000
def w23:=0xffccffccccccccccffccffcccccccccc
def w24:=0xfff0fff0f0f0f0f0fff0fff0f0f0f0f0
def w25:=0xffffc0c0ffffc0c0ffffc0c0ffffc0c0
def w26:=0xffffff00ffffff00ffffff00ffffff00
def w27:=0xcccccccccc00cc00cccccccccc00cc00
def w28:=0xf0f0f0f0f000f000f0f0f0f0f000f000
def w29:=0xffccffccff00ff00ffccffccff00ff00
def w30:=0xfff0fff0ff00ff00fff0fff0ff00ff00
def w31:=0xffffccccffff0000ffffccccffff0000
def w32:=0xfffff0f0ffff0000fffff0f0ffff0000
def w33:=0xfffffcfcfffffcfcfffffcfcfffffcfc
def w34:=0xffffffffcc00cc00ffffffffcc00cc00
def w35:=0xfffffffff000f000fffffffff000f000
def w36:=0xccccccccc0c0c0c0ccccccccc0c0c0c0
def w37:=0xf0f0f0f0c0c0c0c0f0f0f0f0c0c0c0c0
def w38:=0xcccccccc00000000cccccccc00000000
def w39:=0xf0f0f0f000000000f0f0f0f000000000
def w40:=0xff00cc00ff00cc00ff00cc00ff00cc00
def w41:=0xff00f000ff00f000ff00f000ff00f000
def w42:=0xfcfcfcfcccccccccfcfcfcfccccccccc
def w43:=0xfcfcfcfcf0f0f0f0fcfcfcfcf0f0f0f0
def w44:=0xfcfc0000fcfc0000fcfc0000fcfc
def w45:=0xfc00fc00fc00fc00fc00fc00fc00fc
def w46:=0xffaaffaaaaaaaaaaffaaffaaaaaaaaaa
def w47:=0xfffcfffcfffcfffcfffcfffcfffcfffc
def w48:=0xffff0000ffaa0000ffff0000ffaa0000
def w49:=0xffffffccffffffccffffffccffffffcc
def w50:=0xfffffff0fffffff0fffffff0fffffff0
def w51:=0xffffffffff00cc00ffffffffff00cc00
def w52:=0xffffffffff00f000ffffffffff00f000
def w53:=0xffffffffffaaffaa0000000000000000
def w54:=0xffffffffffaaffaaffffffffffaaffaa
def w55:=0xcc00cc00cc00cc00cc00cc00cc00cc
def w56:=0xf000f000f000f000f000f000f000f0
def w57:=0xc0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c
def w58:=0x30303030303030303030303030303030
def w59:=0x88888888888888888888888888888888
def w60:=0xccccc0c0ccccc0c0ccccc0c0ccccc0c0
def w61:=0xeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeee
def w62:=0xf0f0c0c0f0f0c0c0f0f0c0c0f0f0c0c0
def w63:=0xf0fcf0fcf0fcf0fcf0fcf0fcf0fcf0fc
def w64:=0xf8f8f8f8f8f8f8f8f8f8f8f8f8f8f8f8
def w65:=0xfc00fc00fc00fc00fc00fc00fc00fc00
def w66:=0xfcfc0000fcfc0000fcfc0000fcfc0000
def w67:=0xff00ff00cc00cc00ff00ff00cc00cc00
def w68:=0xff00ff00f000f000ff00ff00f000f000
def w69:=0xff00ff00ff00cc00ff00ff00ff00cc00
def w70:=0xff00ff00ff00f000ff00ff00ff00f000
def w71:=0xff88ff88ff88ff88ff88ff88ff88ff88
def w72:=0xffc0ffc0ffc0ffc0ffc0ffc0ffc0ffc0
def w73:=0xffffcc00ffffcc00ffffcc00ffffcc00
def w74:=0xffffcccc00000000ffffcccc00000000
def w75:=0xffffccccffffcc00ffffccccffffcc00
def w76:=0xfffff000fffff000fffff000fffff000
def w77:=0xfffff0f000000000fffff0f000000000
def w78:=0xfffff0f0fffff000fffff0f0fffff000
def w79:=0xfffffcfcccccccccfffffcfccccccccc
def w80:=0xfffffcfcf0f0f0f0fffffcfcf0f0f0f0
def w81:=0xfffffcfcffffccccfffffcfcffffcccc
def w82:=0xfffffcfcfffff0f0fffffcfcfffff0f0
def w83:=0xffffffccff00ff00ffffffccff00ff00
def w84:=0xffffffccffff0000ffffffccffff0000
def w85:=0xffffffccffffccccffffffccffffcccc
def w86:=0xfffffff0ff00ff00fffffff0ff00ff00
def w87:=0xfffffff0ffff0000fffffff0ffff0000
def w88:=0xfffffff0fffff0f0fffffff0fffff0f0
def w89:=0xffffffffc0c0c0c0ffffffffc0c0c0c0
def w90:=0xffffffffffffcccc0000000000000000
def w91:=0xffffffffffffccccffffffffffffcccc
def w92:=0xfffffffffffff0f00000000000000000
def w93:=0xfffffffffffff0f0fffffffffffff0f0
def w94:=0xcccc0000cccc0000cccc0000cccc
def w95:=0xf0f00000f0f00000f0f00000f0f0
def w96:=0xffcc0000ffcc0000ffcc0000ffcc
def w97:=0xaa00aa00aa00aa00aa00aa00aa00aa
def w98:=0xee00ee00ee00ee00ee00ee00ee00ee
def w99:=0xfa00fa00fa00fa00fa00fa00fa00fa
def w100:=0xff00cc00ff00cc00ff00cc00ff00cc
def w101:=0xa0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a
def w102:=0xe0e0e0e0e0e0e0e0e0e0e0e0e0e0e0e
def w103:=0xf000f000f000f000f000f000f000f00
def w104:=0xf0a0f0a0f0a0f0a0f0a0f0a0f0a0f0a
def w105:=0xf0c0f0c0f0c0f0c0f0c0f0c0f0c0f0c
def w106:=0xf0f0c0c0f0f0c0c0f0f0c0c0f0f0c0c
def w107:=0x22222222222222222222222222222222
def w108:=0x32323232323232323232323232323232
def w109:=0x33003300330033003300330033003300
def w110:=0x33223322332233223322332233223322
def w111:=0x44444444444444444444444444444444
def w112:=0x44cc44cc44cc44cc44cc44cc44cc44cc
def w113:=0x4c4c4c4c4c4c4c4c4c4c4c4c4c4c4c4c
def w114:=0x50505050505050505050505050505050
def w115:=0x50f050f050f050f050f050f050f050f0
def w116:=0x55005500550055005500550055005500
def w117:=0x5f005f005f005f005f005f005f005f00
def w118:=0x70707070707070707070707070707070
def w119:=0x77007700770077007700770077007700
def w120:=0xa0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0
def w121:=0xaa00aa00aa00aa00aa00aa00aa00aa00
def w122:=0xc0ccc0ccc0ccc0ccc0ccc0ccc0ccc0cc
def w123:=0xc0f0c0f0c0f0c0f0c0f0c0f0c0f0c0f0
def w124:=0xc8c8c8c8c8c8c8c8c8c8c8c8c8c8c8c8
def w125:=0xcc0ccc0ccc0ccc0ccc0ccc0ccc0ccc0c
def w126:=0xcc88cc88cc88cc88cc88cc88cc88cc88
def w127:=0xccccccccccccc0c0ccccccccccccc0c0
def w128:=0xccfcccfcccfcccfcccfcccfcccfcccfc
def w129:=0xcf00cf00cf00cf00cf00cf00cf00cf00
def w130:=0xcfcccfcccfcccfcccfcccfcccfcccfcc
def w131:=0xe0e0e0e0e0e0e0e0e0e0e0e0e0e0e0e0
def w132:=0xeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaea
def w133:=0xecececececececececececececececec
def w134:=0xee00ee00ee00ee00ee00ee00ee00ee00
def w135:=0xeecceecceecceecceecceecceecceecc
def w136:=0xf030f030f030f030f030f030f030f030
def w137:=0xf0a0f0a0f0a0f0a0f0a0f0a0f0a0f0a0
def w138:=0xf0f0f0f0f0f0c0c0f0f0f0f0f0f0c0c0
def w139:=0xf0f0fcfcf0f0fcfcf0f0fcfcf0f0fcfc
def w140:=0xf300f300f300f300f300f300f300f300
def w141:=0xf3f0f3f0f3f0f3f0f3f0f3f0f3f0f3f0
def w142:=0xfa00fa00fa00fa00fa00fa00fa00fa00
def w143:=0xfaf0faf0faf0faf0faf0faf0faf0faf0
def w144:=0xfafafafafafafafafafafafafafafafa
def w145:=0xff00ff00ff000000ff00ff00ff000000
def w146:=0xff00fff0ff00fff0ff00fff0ff00fff0
def w147:=0xff0cff0cff0cff0cff0cff0cff0cff0c
def w148:=0xff30ff30ff30ff30ff30ff30ff30ff30
def w149:=0xffa0ffa0ffa0ffa0ffa0ffa0ffa0ffa0
def w150:=0xffccffcc00000000ffccffcc00000000
def w151:=0xffccffccffccccccffccffccffcccccc
def w152:=0xffeeffeeffaaffaaffeeffeeffaaffaa
def w153:=0xfff0fff000000000fff0fff000000000
def w154:=0xfff0fff0fff0f0f0fff0fff0fff0f0f0
def w155:=0xfffafffaffaaffaafffafffaffaaffaa
def w156:=0xfffcfffcccccccccfffcfffccccccccc
def w157:=0xfffcfffcf0f0f0f0fffcfffcf0f0f0f0
def w158:=0xffff00f0ffff00f0ffff00f0ffff00f0
def w159:=0xffff8888ffff8888ffff8888ffff8888
def w160:=0xffffaaaaffffaaaaffffaaaaffffaaaa
def w161:=0xffffccccf0f0c0c0ffffccccf0f0c0c0
def w162:=0xffffccccff00cc00ffffccccff00cc00
def w163:=0xffffccccffffc0c0ffffccccffffc0c0
def w164:=0xfffff0f0ccccc0c0fffff0f0ccccc0c0
def w165:=0xfffff0f0ff00f000fffff0f0ff00f000
def w166:=0xfffff0f0ffffc0c0fffff0f0ffffc0c0
def w167:=0xffffff0000000000ffffff0000000000
def w168:=0xffffffccccccccccffffffcccccccccc
def w169:=0xfffffff0f0f0f0f0fffffff0f0f0f0f0
def w170:=0xfffffffffcfcfcfcfffffffffcfcfcfc
def w171:=0xffffffffffccffccffffffffffccffcc
def w172:=0xfffffffffff0fff0fffffffffff0fff0
def w173:=0xffffffffffffff000000000000000000
def w174:=0xffffffffffffff00ffffffffffffff00
def s1_T : Nat := 0xeaa8eaa8eaa8eaa8eaa8eaa8eaa8eaa8
def s1_R : List Nat := [0,1,2,3]
def s1_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,1,5),(3,1,9)]
theorem s1_B : baseOK s1_T s1_R s1_E = true := rfl
def s1_Z : List SliceD := []
theorem s1_Y : ∀ s ∈ s1_Z, SliceN true s1_R s1_T s := by
  intro s hs; cases hs
def s1_C : RTree (Nat × List (Nat × Nat × Nat)) := RE
def s1_t : Tabs := (0,22,s1_C.map (mkCut true s1_Z),(RN (RN (RN (RN (RN (RL (3,1)) (RL (9,0))) (RL (9,8))) (RN (RN (RL (9,1)) (RL (7,6))) (RL (7,1)))) (RN (RN (RN (RL (5,1)) (RL (13,12))) (RL (13,1))) (RN (RL (3,2)) (RL (3,6))))) (RN (RN (RN (RN (RL (14,12)) (RL (5,0))) (RL (5,6))) (RN (RN (RL (14,6)) (RL (11,10))) (RL (3,10)))) (RN (RN (RN (RL (5,4)) (RL (3,0))) (RL (11,1))) (RN (RL (14,10)) (RL (9,10)))))),RE)
theorem s1_W : TabsP true s1_R s1_T s1_t := ⟨cutsGoodT s1_Y (rfl),RTree.allB_ok (rfl),RTree.allB_ok (rfl)⟩
noncomputable def s1_D2 : BTree StP := BL []
theorem s1_I2 : LevelNT true s1_T 2 s1_D2 := levelEmpty
noncomputable def s1_G3x0:=[([w1,w4,w5,w149],[2,1,7,8,9,15,5,3]),([w1,w133,w5,w0],[2,1,7,5,6,10]),([w1,w4,w5,w148],[4,7,1,2,5,6]),([w1,w128,w5,w0],[2,1,4,9,5,6])]
noncomputable def s1_G3x1:=[([w118,w1,w4,w0],[7,1,2,3,6,5,4]),([w1,w4,w64,w0],[4,2,9,3,5,6,10,1]),([w99,w1,w4,w5],[9,2,1,4,5,6]),([w113,w1,w5,w0],[4,1,2,9,3,6,5]),([w1,w14,w13,w0],[4,5,6,9,10,2,13])]
noncomputable def s1_G3x2:=[([w1,w4,w5,w71],[4,2,9,3,8,10,5,1]),([w112,w1,w5,w0],[4,1,2,9,3,6,5]),([w1,w20,w5,w15],[4,3,8,7,16,2,12]),([w1,w135,w5,w0],[4,16,1,2,3,8]),([w1,w126,w5,w0],[4,1,2,9,3,8]),([w1,w4,w5,w140],[4,1,2,9,3,6,5]),([w1,w122,w5,w0],[4,1,2,9,3,6,5]),([w102,w1,w4,w0],[4,2,1,3,5,6,7]),([w1,w4,w143,w0],[4,6,7,1,2,14,3,5])]
noncomputable def s1_G3x3:=[([w1,w4,w141,w0],[4,1,2,3,9,7,6,5]),([w1,w4,w131,w0],[7,1,3,8,9,6,5]),([w108,w1,w5,w0],[2,1,4,5,6,7]),([w115,w1,w4,w0],[7,1,2,3,6,5,4]),([w110,w1,w5,w0],[2,1,7,3,8,9]),([w1,w130,w5,w0],[4,9,1,2,3,8]),([w1,w4,w5,w142],[4,5,6,7,1,2])]
noncomputable def s1_G3x4:=[([w1,w4,w5,w147],[4,7,3,8,2,5,1]),([w1,w4,w63,w0],[4,3,2,9,5,6,7,1]),([w1,w124,w5,w0],[4,1,2,9,3,6,5]),([w1,w4,w136,w0],[4,1,2,9,3,8])]
noncomputable def s1_G3x5:=[([w1,w4,w137,w0],[2,1,7,3,8,9]),([w1,w4,w21,w16],[4,1,2,7,19,11]),([w1,w123,w4,w0],[7,1,8,3,9,6,5]),([w119,w1,w4,w5],[4,1,2,9,3,6,5]),([w117,w1,w4,w5],[4,1,2,9,3,6,5]),([w104,w1,w4,w0],[4,3,1,2,5,6,7]),([w1,w4,w129,w5],[4,1,9,6,8,3,7,2]),([w1,w125,w5,w0],[4,1,2,9,3,8]),([w1,w4,w134,w5],[4,5,6,7,1,8,3]),([w98,w1,w4,w5],[9,2,1,5,6,3,8])]
noncomputable def s1_D3:=(BN (BL s1_G3x0) (BN (BN (BL s1_G3x1) (BN (BL s1_G3x2) (BL s1_G3x3))) (BN (BL s1_G3x4) (BL s1_G3x5))))
set_option maxHeartbeats 0 in theorem s1_C3x0 : K true s1_T s1_t 2 s1_D2 s1_G3x0 = true := rfl
set_option maxHeartbeats 0 in theorem s1_C3x1 : K true s1_T s1_t 2 s1_D2 s1_G3x1 = true := rfl
set_option maxHeartbeats 0 in theorem s1_C3x2 : K true s1_T s1_t 2 s1_D2 s1_G3x2 = true := rfl
set_option maxHeartbeats 0 in theorem s1_C3x3 : K true s1_T s1_t 2 s1_D2 s1_G3x3 = true := rfl
set_option maxHeartbeats 0 in theorem s1_C3x4 : K true s1_T s1_t 2 s1_D2 s1_G3x4 = true := rfl
set_option maxHeartbeats 0 in theorem s1_C3x5 : K true s1_T s1_t 2 s1_D2 s1_G3x5 = true := rfl
theorem s1_I3 : LevelNT true s1_T 3 s1_D3 := (LN (LL s1_B s1_W s1_I2 s1_C3x0) (LN (LN (LL s1_B s1_W s1_I2 s1_C3x1) (LN (LL s1_B s1_W s1_I2 s1_C3x2) (LL s1_B s1_W s1_I2 s1_C3x3))) (LN (LL s1_B s1_W s1_I2 s1_C3x4) (LL s1_B s1_W s1_I2 s1_C3x5))))
noncomputable def s1_G4x0:=[([w1,w4,w5,w0,w16],[4,1,2,7,9,8,6,3,5,0]),([w1,w4,w5,w13,w0],[4,5,6,7,9,2,8,1,3,0]),([w120,w1,w4,w5,w0],[2,5,1,6,4,3,7,15,8,0]),([w101,w1,w4,w5,w0],[2,1,6,5,7,3,8,4,18]),([w58,w1,w4,w5,w0],[7,5,4,6,2,3,1,8,13,0]),([w56,w1,w4,w5,w0],[7,2,4,1,9,3,6,5,8,11,0])]
noncomputable def s1_G4x1:=[([w59,w1,w4,w5,w0],[3,5,8,6,7,1,10,2,4,0]),([w1,w4,w61,w5,w0],[3,5,8,6,10,7,1,4,2,0]),([w107,w1,w4,w5,w0],[8,3,6,5,4,1,2,7,20]),([w111,w1,w4,w5,w0],[3,8,5,6,7,2,4,1,20]),([w1,w4,w21,w5,w0],[4,1,2,19,7,8,6,5,3,0]),([w121,w1,w4,w5,w0],[2,3,1,8,9,5,7,14,6,0]),([w97,w1,w4,w5,w0],[2,1,8,3,4,5,6,9,17]),([w1,w20,w4,w5,w0],[4,22,3,8,2,6,5,1,0]),([w55,w1,w4,w5,w0],[4,3,7,8,9,1,6,2,5,12,0])]
noncomputable def s1_G4x2:=[([w109,w1,w4,w5,w0],[4,3,9,8,7,2,5,1,6,12,0]),([w116,w1,w4,w5,w0],[1,2,3,8,9,6,4,5,17]),([w1,w4,w5,w144,w0],[1,5,2,6,4,15,3,7,8,0]),([w103,w1,w4,w5,w0],[4,2,9,1,8,5,3,6,11,0])]
noncomputable def s1_G4x3:=[([w1,w14,w4,w5,w0],[4,5,6,21,7,2,8,3,1,0]),([w114,w1,w4,w5,w0],[1,2,5,6,4,8,7,3,18]),([w57,w1,w4,w5,w0],[4,5,7,6,1,8,3,2,13,0]),([w1,w4,w5,w0,w15],[4,3,8,7,9,2,6,1,5,0]),([w1,w4,w5,w0,w9],[2,3,1,8,9,14,5,4,6,0])]
noncomputable def s1_D4:=(BN (BL s1_G4x0) (BN (BN (BL []) (BN (BL s1_G4x1) (BL s1_G4x2))) (BL s1_G4x3)))
set_option maxHeartbeats 0 in theorem s1_C4x0 : K true s1_T s1_t 3 s1_D3 s1_G4x0 = true := rfl
set_option maxHeartbeats 0 in theorem s1_C4x1 : K true s1_T s1_t 3 s1_D3 s1_G4x1 = true := rfl
set_option maxHeartbeats 0 in theorem s1_C4x2 : K true s1_T s1_t 3 s1_D3 s1_G4x2 = true := rfl
set_option maxHeartbeats 0 in theorem s1_C4x3 : K true s1_T s1_t 3 s1_D3 s1_G4x3 = true := rfl
theorem s1_I4 : LevelNT true s1_T 4 s1_D4 := (LN (LL s1_B s1_W s1_I3 s1_C4x0) (LN (LN levelEmpty (LN (LL s1_B s1_W s1_I3 s1_C4x1) (LL s1_B s1_W s1_I3 s1_C4x2))) (LL s1_B s1_W s1_I3 s1_C4x3)))
noncomputable def s1_G5x0:=[([w1,w4,w5,w0],[4,2,1,8,3,6,5,7,9,0])]
noncomputable def s1_D5:=(BL s1_G5x0)
set_option maxHeartbeats 0 in theorem s1_C5x0 : K true s1_T s1_t 4 s1_D4 s1_G5x0 = true := rfl
theorem s1_I5 : LevelNT true s1_T 5 s1_D5 := (LL s1_B s1_W s1_I4 s1_C5x0)
theorem s1_L : LowN true s1_R s1_T 6 := lowSearchT s1_B s1_I5 5 (rfl)
def s2_T : Nat := 0xfeeeeeeafeeeeeeafeeeeeeafeeeeeea
def s2_R : List Nat := [0,1,2,3,4]
def s2_E : List (Nat × Nat × Nat) := [(0,0,1),(1,4,6),(2,2,6),(3,2,10),(4,2,18)]
theorem s2_B : baseOK s2_T s2_R s2_E = true := rfl
def s2_Z : List SliceD := [(0x55555555555555555555555555555555,6,[1,2,3,4])]
theorem s2_Y : ∀ s ∈ s2_Z, SliceN true s2_R s2_T s := by
  unfold s2_Z
  simp only [List.forall_mem_cons]
  exact ⟨mkSlice (w:=0) s2_B s1_B s1_L rfl,by simp⟩
def s2_C : RTree (Nat × List (Nat × Nat × Nat)) := (RL (0,[]))
def s2_t : Tabs := (1,0,s2_C.map (mkCut true s2_Z),RE,RE)
theorem s2_W : TabsP true s2_R s2_T s2_t := ⟨cutsGoodT s2_Y (rfl),RTree.allB_ok (rfl),RTree.allB_ok (rfl)⟩
noncomputable def s2_D5 : BTree StP := BL []
theorem s2_I5 : LevelNT true s2_T 5 s2_D5 := levelEmpty
noncomputable def s2_G6x0:=[([w1,w4,w5,w0,w6],[1])]
noncomputable def s2_D6:=(BL s2_G6x0)
set_option maxHeartbeats 0 in theorem s2_C6x0 : K true s2_T s2_t 5 s2_D5 s2_G6x0 = true := rfl
theorem s2_I6 : LevelNT true s2_T 6 s2_D6 := (LL s2_B s2_W s2_I5 s2_C6x0)
theorem s2_L : LowN true s2_R s2_T 7 := lowSearchT s2_B s2_I6 48 (rfl)
def s3_T : Nat := 0xeac8eac8eac8eac8eac8eac8eac8eac8
def s3_R : List Nat := [0,1,2,3]
def s3_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,2,6),(3,1,9)]
theorem s3_B : baseOK s3_T s3_R s3_E = true := rfl
def s3_Z : List SliceD := []
theorem s3_Y : ∀ s ∈ s3_Z, SliceN true s3_R s3_T s := by
  intro s hs; cases hs
def s3_C : RTree (Nat × List (Nat × Nat × Nat)) := RE
def s3_t : Tabs := (0,9,s3_C.map (mkCut true s3_Z),(RN (RN (RN (RN (RL (3,2)) (RL (9,5))) (RL (9,8))) (RN (RL (9,12)) (RL (6,12)))) (RN (RN (RL (3,1)) (RL (6,4))) (RN (RL (6,2)) (RL (9,1))))),RE)
theorem s3_W : TabsP true s3_R s3_T s3_t := ⟨cutsGoodT s3_Y (rfl),RTree.allB_ok (rfl),RTree.allB_ok (rfl)⟩
noncomputable def s3_D2 : BTree StP := BL []
theorem s3_I2 : LevelNT true s3_T 2 s3_D2 := levelEmpty
noncomputable def s3_G3x0:=[([w1,w4,w5,w0],[1,2,4,5,8,3,6,7,9])]
noncomputable def s3_D3:=(BL s3_G3x0)
set_option maxHeartbeats 0 in theorem s3_C3x0 : K true s3_T s3_t 2 s3_D2 s3_G3x0 = true := rfl
theorem s3_I3 : LevelNT true s3_T 3 s3_D3 := (LL s3_B s3_W s3_I2 s3_C3x0)
theorem s3_L : LowN true s3_R s3_T 4 := lowSearchT s3_B s3_I3 5 (rfl)
def s4_T : Nat := 0xeaeaeac8eaeaeac8eaeaeac8eaeaeac8
def s4_R : List Nat := [0,1,2,3,4]
def s4_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,2,6),(3,1,9),(4,1,17)]
theorem s4_B : baseOK s4_T s4_R s4_E = true := rfl
def s4_Z : List SliceD := [(0xffff0000ffff0000ffff0000ffff,4,[0,1,2,3])]
theorem s4_Y : ∀ s ∈ s4_Z, SliceN true s4_R s4_T s := by
  unfold s4_Z
  simp only [List.forall_mem_cons]
  exact ⟨mkSlice (w:=0) s4_B s3_B s3_L rfl,by simp⟩
def s4_C : RTree (Nat × List (Nat × Nat × Nat)) := (RL (0,[]))
def s4_t : Tabs := (1,0,s4_C.map (mkCut true s4_Z),RE,RE)
theorem s4_W : TabsP true s4_R s4_T s4_t := ⟨cutsGoodT s4_Y (rfl),RTree.allB_ok (rfl),RTree.allB_ok (rfl)⟩
noncomputable def s4_D3 : BTree StP := BL []
theorem s4_I3 : LevelNT true s4_T 3 s4_D3 := levelEmpty
noncomputable def s4_G4x0:=[([w1,w4,w5,w0,w6],[1])]
noncomputable def s4_D4:=(BL s4_G4x0)
set_option maxHeartbeats 0 in theorem s4_C4x0 : K true s4_T s4_t 3 s4_D3 s4_G4x0 = true := rfl
theorem s4_I4 : LevelNT true s4_T 4 s4_D4 := (LL s4_B s4_W s4_I3 s4_C4x0)
theorem s4_L : LowN true s4_R s4_T 5 := lowSearchT s4_B s4_I4 48 (rfl)
def s5_T : Nat := 0xeaaac888eaaac888eaaac888eaaac888
def s5_R : List Nat := [0,1,2,3,4]
def s5_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,10,14),(3,6,14),(4,1,17)]
theorem s5_B : baseOK s5_T s5_R s5_E = true := rfl
def s5_Z : List SliceD := [(0xff00ff00ff00ff00ff00ff00ff00ff00,4,[0,1,2,4])]
theorem s5_Y : ∀ s ∈ s5_Z, SliceN true s5_R s5_T s := by
  unfold s5_Z
  simp only [List.forall_mem_cons]
  exact ⟨mkSlice (w:=8) s5_B s3_B s3_L rfl,by simp⟩
def s5_C : RTree (Nat × List (Nat × Nat × Nat)) := (RL (0,[]))
def s5_t : Tabs := (1,0,s5_C.map (mkCut true s5_Z),RE,RE)
theorem s5_W : TabsP true s5_R s5_T s5_t := ⟨cutsGoodT s5_Y (rfl),RTree.allB_ok (rfl),RTree.allB_ok (rfl)⟩
noncomputable def s5_D3 : BTree StP := BL []
theorem s5_I3 : LevelNT true s5_T 3 s5_D3 := levelEmpty
noncomputable def s5_G4x0:=[([w1,w4,w5,w0,w6],[1])]
noncomputable def s5_D4:=(BL s5_G4x0)
set_option maxHeartbeats 0 in theorem s5_C4x0 : K true s5_T s5_t 3 s5_D3 s5_G4x0 = true := rfl
theorem s5_I4 : LevelNT true s5_T 4 s5_D4 := (LL s5_B s5_W s5_I3 s5_C4x0)
theorem s5_L : LowN true s5_R s5_T 5 := lowSearchT s5_B s5_I4 48 (rfl)
def s6_T : Nat := 0xe8e8e8e8e8e8e8e8e8e8e8e8e8e8e8e8
def s6_R : List Nat := [0,1,2]
def s6_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,1,5)]
theorem s6_B : baseOK s6_T s6_R s6_E = true := rfl
def s6_Z : List SliceD := []
theorem s6_Y : ∀ s ∈ s6_Z, SliceN true s6_R s6_T s := by
  intro s hs; cases hs
def s6_C : RTree (Nat × List (Nat × Nat × Nat)) := RE
def s6_t : Tabs := (0,6,s6_C.map (mkCut true s6_Z),(RN (RN (RN (RL (5,4)) (RL (6,2))) (RL (3,2))) (RN (RN (RL (6,4)) (RL (5,1))) (RL (3,1)))),RE)
theorem s6_W : TabsP true s6_R s6_T s6_t := ⟨cutsGoodT s6_Y (rfl),RTree.allB_ok (rfl),RTree.allB_ok (rfl)⟩
noncomputable def s6_D2 : BTree StP := BL []
theorem s6_I2 : LevelNT true s6_T 2 s6_D2 := levelEmpty
noncomputable def s6_G3x0:=[([w1,w4,w5],[1,3,2,4,5,6])]
noncomputable def s6_D3:=(BL s6_G3x0)
set_option maxHeartbeats 0 in theorem s6_C3x0 : K true s6_T s6_t 2 s6_D2 s6_G3x0 = true := rfl
theorem s6_I3 : LevelNT true s6_T 3 s6_D3 := (LL s6_B s6_W s6_I2 s6_C3x0)
theorem s6_L : LowN true s6_R s6_T 4 := lowSearchT s6_B s6_I3 63 (rfl)
def s7_T : Nat := 0xeae8eae8eae8eae8eae8eae8eae8eae8
def s7_R : List Nat := [0,1,2,3]
def s7_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,1,5),(3,1,9)]
theorem s7_B : baseOK s7_T s7_R s7_E = true := rfl
def s7_Z : List SliceD := [(0xff00ff00ff00ff00ff00ff00ff00ff,4,[0,1,2])]
theorem s7_Y : ∀ s ∈ s7_Z, SliceN true s7_R s7_T s := by
  unfold s7_Z
  simp only [List.forall_mem_cons]
  exact ⟨mkSlice (w:=0) s7_B s6_B s6_L rfl,by simp⟩
def s7_C : RTree (Nat × List (Nat × Nat × Nat)) := (RL (0,[]))
def s7_t : Tabs := (1,0,s7_C.map (mkCut true s7_Z),RE,RE)
theorem s7_W : TabsP true s7_R s7_T s7_t := ⟨cutsGoodT s7_Y (rfl),RTree.allB_ok (rfl),RTree.allB_ok (rfl)⟩
noncomputable def s7_D3 : BTree StP := BL []
theorem s7_I3 : LevelNT true s7_T 3 s7_D3 := levelEmpty
noncomputable def s7_G4x0:=[([w1,w4,w5,w0],[1])]
noncomputable def s7_D4:=(BL s7_G4x0)
set_option maxHeartbeats 0 in theorem s7_C4x0 : K true s7_T s7_t 3 s7_D3 s7_G4x0 = true := rfl
theorem s7_I4 : LevelNT true s7_T 4 s7_D4 := (LL s7_B s7_W s7_I3 s7_C4x0)
theorem s7_L : LowN true s7_R s7_T 5 := lowSearchT s7_B s7_I4 5 (rfl)
def s8_T : Nat := 0xeeeaece8eeeaece8eeeaece8eeeaece8
def s8_R : List Nat := [0,1,2,3,4]
def s8_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,1,5),(3,2,10),(4,1,17)]
theorem s8_B : baseOK s8_T s8_R s8_E = true := rfl
def s8_Z : List SliceD := [(0xff00ff00ff00ff00ff00ff00ff00ff,5,[0,1,2,4])]
theorem s8_Y : ∀ s ∈ s8_Z, SliceN true s8_R s8_T s := by
  unfold s8_Z
  simp only [List.forall_mem_cons]
  exact ⟨mkSlice (w:=0) s8_B s7_B s7_L rfl,by simp⟩
def s8_C : RTree (Nat × List (Nat × Nat × Nat)) := (RL (0,[]))
def s8_t : Tabs := (1,0,s8_C.map (mkCut true s8_Z),RE,RE)
theorem s8_W : TabsP true s8_R s8_T s8_t := ⟨cutsGoodT s8_Y (rfl),RTree.allB_ok (rfl),RTree.allB_ok (rfl)⟩
noncomputable def s8_D4 : BTree StP := BL []
theorem s8_I4 : LevelNT true s8_T 4 s8_D4 := levelEmpty
noncomputable def s8_G5x0:=[([w1,w4,w5,w0,w6],[1])]
noncomputable def s8_D5:=(BL s8_G5x0)
set_option maxHeartbeats 0 in theorem s8_C5x0 : K true s8_T s8_t 4 s8_D4 s8_G5x0 = true := rfl
theorem s8_I5 : LevelNT true s8_T 5 s8_D5 := (LL s8_B s8_W s8_I4 s8_C5x0)
theorem s8_L : LowN true s8_R s8_T 6 := lowSearchT s8_B s8_I5 48 (rfl)
def s9_T : Nat := 0xfeeeeeeafcecece8feeeeeeafcecece8
def s9_R : List Nat := [0,1,2,3,4,5]
def s9_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,1,5),(3,2,10),(4,2,18),(5,1,33)]
theorem s9_B : baseOK s9_T s9_R s9_E = true := rfl
def s9_Z : List SliceD := [(0x555555550000000055555555,6,[1,2,3,4]),(0xffffffff00000000ffffffff00000000,7,[0,1,2,3,4]),(0xf0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f,5,[1,0,5,3,4]),(0x33333333333333333333333333333333,5,[0,2,3,4,5]),(0x33003300330033003300330033003300,4,[0,2,4,5]),(0xf000f000f000f000f000f000f000f,4,[0,1,4,5]),(0x33330000333300003333000033330000,4,[0,2,3,5]),(0xf0f00000f0f00000f0f00000f0f,4,[0,1,3,5]),(0xff00ff00ff00ff00ff00ff00ff00ff,6,[0,1,2,4,5]),(0xffff0000ffff0000ffff0000ffff,6,[0,1,2,3,5]),(0xff000000ff000000ff000000ff,5,[0,1,2,5])]
theorem s9_Y : ∀ s ∈ s9_Z, SliceN true s9_R s9_T s := by
  unfold s9_Z
  simp only [List.forall_mem_cons]
  exact ⟨mkSlice (w:=0) s9_B s1_B s1_L rfl,mkSlice (w:=32) s9_B s2_B s2_L rfl,mkSlice (w:=0) s9_B s4_B s4_L rfl,mkSlice (w:=0) s9_B s5_B s5_L rfl,mkSlice (w:=8) s9_B s3_B s3_L rfl,mkSlice (w:=0) s9_B s3_B s3_L rfl,mkSlice (w:=16) s9_B s3_B s3_L rfl,mkSlice (w:=0) s9_B s3_B s3_L rfl,mkSlice (w:=0) s9_B s8_B s8_L rfl,mkSlice (w:=0) s9_B s8_B s8_L rfl,mkSlice (w:=0) s9_B s7_B s7_L rfl,by simp⟩
def s9_C : RTree (Nat × List (Nat × Nat × Nat)) := (RN (RN (RN (RN (RN (RN (RL (4,[])) (RL (0,[(2,1,3),(1,2,4)]))) (RN (RL (0,[(0,0,1)])) (RL (1,[(1,1,2),(0,3,5)])))) (RN (RN (RL (1,[])) (RL (1,[(2,1,2)]))) (RL (1,[(1,1,4),(3,3,5)])))) (RN (RN (RN (RL (7,[])) (RL (1,[(1,1,3),(3,2,5)]))) (RL (0,[(1,0,3)]))) (RN (RN (RL (1,[(1,1,2),(3,4,5)])) (RL (1,[(1,1,2),(0,4,5)]))) (RL (0,[(2,1,2)]))))) (RN (RN (RN (RN (RL (10,[])) (RL (1,[(1,1,2)]))) (RL (0,[(1,0,2),(2,4,3)]))) (RN (RN (RL (8,[])) (RL (1,[(0,1,2),(1,0,5)]))) (RL (1,[(2,1,4)])))) (RN (RN (RN (RL (3,[])) (RL (1,[(3,1,2)]))) (RL (1,[(1,1,4)]))) (RN (RN (RL (1,[(1,1,2),(3,3,5)])) (RL (0,[(0,0,1),(1,3,4)]))) (RL (0,[(1,1,3)])))))) (RN (RN (RN (RN (RN (RL (6,[])) (RL (1,[(1,1,3),(3,4,5)]))) (RL (0,[(2,0,2)]))) (RN (RN (RL (0,[])) (RL (0,[(2,0,1)]))) (RL (0,[(2,0,3)])))) (RN (RN (RN (RL (2,[])) (RL (0,[(1,0,2)]))) (RL (1,[(1,1,4),(3,2,5)]))) (RN (RN (RL (0,[(1,0,1),(2,4,3)])) (RL (0,[(0,0,1),(1,2,4)]))) (RL (0,[(2,1,2),(1,3,4)]))))) (RN (RN (RN (RN (RL (5,[])) (RL (1,[(1,1,3)]))) (RL (1,[(2,1,3)]))) (RN (RN (RL (0,[(1,0,1)])) (RL (0,[(1,0,1),(0,3,4)]))) (RL (0,[(1,1,2)])))) (RN (RN (RN (RL (9,[])) (RL (0,[(3,0,1)]))) (RL (0,[(1,0,3),(2,4,2)]))) (RN (RN (RL (0,[(1,0,1),(2,4,2)])) (RL (0,[(1,0,1),(0,2,4)]))) (RL (0,[(2,1,3)])))))))
def s9_t : Tabs := (49,35,s9_C.map (mkCut true s9_Z),(RN (RN (RN (RN (RN (RN (RL (3,2)) (RL (11,9))) (RL (5,12))) (RN (RL (28,12)) (RL (3,17)))) (RN (RN (RL (33,32)) (RL (14,12))) (RN (RL (33,1)) (RL (10,34))))) (RN (RN (RN (RN (RL (5,4)) (RL (13,9))) (RL (18,16))) (RN (RL (10,40)) (RL (42,34)))) (RN (RN (RL (18,2)) (RL (13,12))) (RN (RL (28,24)) (RL (6,0)))))) (RN (RN (RN (RN (RN (RL (6,4)) (RL (19,17))) (RL (50,34))) (RN (RL (28,20)) (RL (6,34)))) (RN (RN (RL (10,2)) (RL (10,12))) (RN (RL (5,1)) (RL (6,36))))) (RN (RN (RN (RL (6,2)) (RL (21,20))) (RN (RL (28,56)) (RL (3,1)))) (RN (RN (RL (10,8)) (RL (22,20))) (RN (RL (5,20)) (RL (42,40))))))),RE)
theorem s9_W : TabsP true s9_R s9_T s9_t := ⟨cutsGoodT s9_Y (rfl),RTree.allB_ok (rfl),RTree.allB_ok (rfl)⟩
noncomputable def s9_D4 : BTree StP := BL []
theorem s9_I4 : LevelNT true s9_T 4 s9_D4 := levelEmpty
noncomputable def s9_G5x0:=[([w44,w1,w4,w5,w65,w2],[20,7,2,13,4,6,1,19,18,17,5,37,30,26,29,36]),([w45,w1,w4,w5,w66,w2],[23,6,8,13,4,18,1,2,27,16,5,36,11,26,7,37]),([w44,w45,w1,w4,w5,w2],[20,7,6,2,4,13,1,5,37,18,27,22,30,12,36])]
noncomputable def s9_D5:=(BL s9_G5x0)
set_option maxHeartbeats 0 in theorem s9_C5x0 : K true s9_T s9_t 4 s9_D4 s9_G5x0 = true := rfl
theorem s9_I5 : LevelNT true s9_T 5 s9_D5 := (LL s9_B s9_W s9_I4 s9_C5x0)
noncomputable def s9_G6x0:=[([w1,w4,w5,w65,w13,w6,w2],[3,7,13,6,5,2,9,4,84,1,17,16,39,42,36,38,83,0]),([w1,w4,w5,w66,w13,w0,w2],[3,6,13,18,5,2,10,4,80,1,16,17,7,40,42,37,38,79,0]),([w44,w1,w4,w5,w0,w2],[49,37,1,6,4,23,19,48,21,15,10,36,43,46]),([w96,w1,w4,w5,w0,w2],[54,37,1,4,36,69,3,21,38,9,8,41]),([w1,w4,w5,w63,w0,w6,w2],[1,2,7,13,8,4,36,5,37,3,11,26,39,45,43,44]),([w1,w4,w5,w139,w0,w6,w2],[1,2,6,13,19,4,37,5,36,3,30,26,40,45,46,44]),([w45,w1,w4,w5,w6,w2],[51,36,1,7,4,20,8,50,24,15,9,37,46,43]),([w100,w1,w4,w5,w6,w2],[59,36,1,4,37,21,60,3,38,10,8,41])]
noncomputable def s9_G6x1:=[([w44,w1,w4,w5,w13,w0,w2],[3,6,13,18,5,2,4,10,48,37,7,1,17,40,42,49,0]),([w4,w132,w5,w0,w6,w2],[36,40,20,52,7,32,13,28,14,78,22,15,6,39,37]),([w1,w4,w5,w0,w25,w2],[82,39,37,1,14,8,15,5,36,22,25,11,12,40]),([w45,w1,w4,w5,w13,w6,w2],[3,7,13,27,5,2,4,9,50,36,6,1,16,39,42,51,0]),([w105,w1,w4,w5,w0,w6,w2],[1,2,7,14,9,20,8,72,36,39,45]),([w106,w1,w4,w5,w0,w6,w2],[1,2,6,10,23,19,14,57,37,40,45]),([w1,w4,w5,w0,w158,w2],[65,37,1,38,8,2,40,35,5,11,12,36]),([w1,w4,w5,w146,w6,w2],[68,36,1,39,2,38,5,37,3,25,11,12]),([w1,w4,w5,w72,w6,w2],[81,36,40,1,14,37,5,28,8,22,25,11,12,39])]
noncomputable def s9_D6:=(BN (BL s9_G6x0) (BL s9_G6x1))
set_option maxHeartbeats 0 in theorem s9_C6x0 : K true s9_T s9_t 5 s9_D5 s9_G6x0 = true := rfl
set_option maxHeartbeats 0 in theorem s9_C6x1 : K true s9_T s9_t 5 s9_D5 s9_G6x1 = true := rfl
theorem s9_I6 : LevelNT true s9_T 6 s9_D6 := (LN (LL s9_B s9_W s9_I5 s9_C6x0) (LL s9_B s9_W s9_I5 s9_C6x1))
noncomputable def s9_G7x0:=[([w57,w1,w4,w5,w0,w6,w2],[36,77,7,1,6,10,37,76,3,2,9,4,31,41,47]),([w94,w1,w4,w5,w0,w6,w2],[37,61,38,1,6,4,62,3,24,7,36,40,0]),([w1,w4,w5,w0,w16,w6,w2],[39,63,36,8,1,38,5,18,2,3,15,16,11,12,41]),([w58,w1,w4,w5,w0,w6,w2],[39,75,9,3,10,6,40,74,1,4,7,2,17,16,31,42,47]),([w55,w1,w4,w5,w0,w6,w2],[36,53,38,1,7,4,55,3,21,6,37,39,0]),([w1,w4,w5,w0,w15,w6,w2],[36,73,38,1,7,33,3,71,14,21,9,16,41,42,0]),([w1,w14,w4,w5,w0,w6,w2],[36,52,40,3,14,37,5,1,2,4,22,8,25,11,12,39,46,43,44,0]),([w1,w4,w5,w0,w6,w7,w2],[37,56,38,1,6,34,3,58,14,24,10,17,41,42,0]),([w95,w1,w4,w5,w0,w6,w2],[37,67,38,19,3,2,5,41,9,1,17,8,11,15,12,29,43,44,0]),([w56,w1,w4,w5,w0,w6,w2],[36,64,38,8,18,3,2,5,41,10,1,16,11,15,12,44,0]),([w1,w4,w5,w13,w0,w6,w2],[47,6,7,3,10,9,70,2,4,1,36,5,21,24,37,41,17,16,22,46,43,0]),([w1,w4,w5,w0,w6,w8,w2],[40,66,37,19,1,38,5,2,3,15,17,8,11,12,29,41])]
noncomputable def s9_D7:=(BL s9_G7x0)
set_option maxHeartbeats 0 in theorem s9_C7x0 : K true s9_T s9_t 6 s9_D6 s9_G7x0 = true := rfl
theorem s9_I7 : LevelNT true s9_T 7 s9_D7 := (LL s9_B s9_W s9_I6 s9_C7x0)
noncomputable def s9_G8x0:=[([w1,w4,w5,w0,w6,w2],[45,28,14,10,6,3,9,7,44,15,38,2,1,23,20,4,8,19,0])]
noncomputable def s9_D8:=(BL s9_G8x0)
set_option maxHeartbeats 0 in theorem s9_C8x0 : K true s9_T s9_t 7 s9_D7 s9_G8x0 = true := rfl
theorem s9_I8 : LevelNT true s9_T 8 s9_D8 := (LL s9_B s9_W s9_I7 s9_C8x0)
theorem s9_L : LowN true s9_R s9_T 9 := lowSearchT s9_B s9_I8 47 (rfl)
def stop_T : Nat := 0xfffffffcffaac0000000000000000000
def stop_R : List Nat := [0,1,2,3,4,5,6]
def stop_E : List (Nat × Nat × Nat) := [(0,80,81),(1,76,78),(2,74,78),(3,70,78),(4,65,81),(5,66,98),(6,14,78)]
theorem stop_B : baseOK stop_T stop_R stop_E = true := rfl
def stop_Z : List SliceD := [(0xffffffffffffffff0000000000000000,9,[4,5,3,1,2,0])]
theorem stop_Y : ∀ s ∈ stop_Z, SliceN true stop_R stop_T s := by
  unfold stop_Z
  simp only [List.forall_mem_cons]
  exact ⟨mkSlice (w:=64) stop_B s9_B s9_L rfl,by simp⟩
def stop_C : RTree (Nat × List (Nat × Nat × Nat)) := (RL (0,[]))
def stop_t : Tabs := (1,0,stop_C.map (mkCut true stop_Z),RE,RE)
theorem stop_W : TabsP true stop_R stop_T stop_t := ⟨cutsGoodT stop_Y (rfl),RTree.allB_ok (rfl),RTree.allB_ok (rfl)⟩
noncomputable def stop_D8 : BTree StP := BL []
theorem stop_I8 : LevelNT true stop_T 8 stop_D8 := levelEmpty
noncomputable def stop_G9x0:=[([w1,w4,w5,w0,w6,w2,w3],[1])]
noncomputable def stop_D9:=(BL stop_G9x0)
set_option maxHeartbeats 0 in theorem stop_C9x0 : K true stop_T stop_t 8 stop_D8 stop_G9x0 = true := rfl
theorem stop_I9 : LevelNT true stop_T 9 stop_D9 := (LL stop_B stop_W stop_I8 stop_C9x0)
theorem stop_L : LowN true stop_R stop_T 10 := lowSearchT stop_B stop_I9 53 (rfl)
def m1_T : Nat := 0xeaa8eaa8eaa8eaa8eaa8eaa8eaa8eaa8
def m1_R : List Nat := [0,1,2,3]
def m1_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,1,5),(3,1,9)]
theorem m1_B : baseOK m1_T m1_R m1_E = true := rfl
def m1_Z : List SliceD := []
theorem m1_Y : ∀ s ∈ m1_Z, SliceN false m1_R m1_T s := by
  intro s hs; cases hs
def m1_C : RTree (Nat × List (Nat × Nat × Nat)) := RE
def m1_t : Tabs := (0,8,m1_C.map (mkCut false m1_Z),(RN (RN (RN (RL (5,4)) (RL (5,1))) (RN (RL (3,1)) (RL (3,10)))) (RN (RN (RL (14,12)) (RL (14,6))) (RN (RL (14,10)) (RL (9,1))))),(RN (RN (RN (RL (5,10,4,9,1,14)) (RL (3,12,10,5,1,14))) (RL (3,12,2,9,1,14))) (RN (RN (RL (5,10,6,3,1,14)) (RL (9,6,8,3,1,14))) (RL (3,12,6,5,1,14)))))
theorem m1_W : TabsP false m1_R m1_T m1_t := ⟨cutsGoodT m1_Y (rfl),RTree.allB_ok (rfl),RTree.allB_ok (rfl)⟩
noncomputable def m1_D4 : BTree StP := BL []
theorem m1_I4 : LevelNT false m1_T 4 m1_D4 := levelEmpty
noncomputable def m1_G5x0:=[([w1,w4,w5,w0],[7,2,5,3,4,6,8,1,10,11,14,9,12,13])]
noncomputable def m1_D5:=(BL m1_G5x0)
set_option maxHeartbeats 0 in theorem m1_C5x0 : K false m1_T m1_t 4 m1_D4 m1_G5x0 = true := rfl
theorem m1_I5 : LevelNT false m1_T 5 m1_D5 := (LL m1_B m1_W m1_I4 m1_C5x0)
theorem m1_L : LowN false m1_R m1_T 6 := lowSearchT m1_B m1_I5 5 (rfl)
def m2_T : Nat := 0xeae8eae8eae8eae8eae8eae8eae8eae8
def m2_R : List Nat := [0,1,2,3]
def m2_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,1,5),(3,1,9)]
theorem m2_B : baseOK m2_T m2_R m2_E = true := rfl
def m2_Z : List SliceD := []
theorem m2_Y : ∀ s ∈ m2_Z, SliceN false m2_R m2_T s := by
  intro s hs; cases hs
def m2_C : RTree (Nat × List (Nat × Nat × Nat)) := RE
def m2_t : Tabs := (0,7,m2_C.map (mkCut false m2_Z),(RN (RN (RN (RL (5,4)) (RL (9,1))) (RN (RL (5,1)) (RL (6,10)))) (RN (RN (RL (3,1)) (RL (6,12))) (RL (3,10)))),(RN (RL (3,4,2,5,1,6)) (RL (5,2,4,3,1,6))))
theorem m2_W : TabsP false m2_R m2_T m2_t := ⟨cutsGoodT m2_Y (rfl),RTree.allB_ok (rfl),RTree.allB_ok (rfl)⟩
noncomputable def m2_D3 : BTree StP := BL []
theorem m2_I3 : LevelNT false m2_T 3 m2_D3 := levelEmpty
noncomputable def m2_G4x0:=[([w1,w4,w5,w0],[4,6,3,7,5,1,2,8,9])]
noncomputable def m2_D4:=(BL m2_G4x0)
set_option maxHeartbeats 0 in theorem m2_C4x0 : K false m2_T m2_t 3 m2_D3 m2_G4x0 = true := rfl
theorem m2_I4 : LevelNT false m2_T 4 m2_D4 := (LL m2_B m2_W m2_I3 m2_C4x0)
theorem m2_L : LowN false m2_R m2_T 5 := lowSearchT m2_B m2_I4 5 (rfl)
def m3_T : Nat := 0xe8e8e8e8e8e8e8e8e8e8e8e8e8e8e8e8
def m3_R : List Nat := [0,1,2]
def m3_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,1,5)]
theorem m3_B : baseOK m3_T m3_R m3_E = true := rfl
def m3_Z : List SliceD := []
theorem m3_Y : ∀ s ∈ m3_Z, SliceN false m3_R m3_T s := by
  intro s hs; cases hs
def m3_C : RTree (Nat × List (Nat × Nat × Nat)) := RE
def m3_t : Tabs := (0,6,m3_C.map (mkCut false m3_Z),(RN (RN (RN (RL (5,4)) (RL (6,2))) (RL (3,1))) (RN (RN (RL (6,4)) (RL (5,1))) (RL (3,2)))),RE)
theorem m3_W : TabsP false m3_R m3_T m3_t := ⟨cutsGoodT m3_Y (rfl),RTree.allB_ok (rfl),RTree.allB_ok (rfl)⟩
noncomputable def m3_D2 : BTree StP := BL []
theorem m3_I2 : LevelNT false m3_T 2 m3_D2 := levelEmpty
noncomputable def m3_G3x0:=[([w1,w4,w5],[1,3,5,2,4,6])]
noncomputable def m3_D3:=(BL m3_G3x0)
set_option maxHeartbeats 0 in theorem m3_C3x0 : K false m3_T m3_t 2 m3_D2 m3_G3x0 = true := rfl
theorem m3_I3 : LevelNT false m3_T 3 m3_D3 := (LL m3_B m3_W m3_I2 m3_C3x0)
theorem m3_L : LowN false m3_R m3_T 4 := lowSearchT m3_B m3_I3 63 (rfl)
def m4_T : Nat := 0xeeeaeae8eeeaeae8eeeaeae8eeeaeae8
def m4_R : List Nat := [0,1,2,3,4]
def m4_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,1,5),(3,1,9),(4,1,17)]
theorem m4_B : baseOK m4_T m4_R m4_E = true := rfl
def m4_Z : List SliceD := [(0xf0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f,6,[0,1,3,4]),(0xff00ff00ff00ff00ff00ff00ff00ff,5,[0,1,2,4]),(0xffff0000ffff0000ffff0000ffff,5,[0,1,2,3]),(0xff000000ff000000ff000000ff,4,[0,1,2])]
theorem m4_Y : ∀ s ∈ m4_Z, SliceN false m4_R m4_T s := by
  unfold m4_Z
  simp only [List.forall_mem_cons]
  exact ⟨mkSlice (w:=0) m4_B m1_B m1_L rfl,mkSlice (w:=0) m4_B m2_B m2_L rfl,mkSlice (w:=0) m4_B m2_B m2_L rfl,mkSlice (w:=0) m4_B m3_B m3_L rfl,by simp⟩
def m4_C : RTree (Nat × List (Nat × Nat × Nat)) := (RN (RN (RL (0,[])) (RL (2,[]))) (RN (RL (1,[])) (RL (3,[]))))
def m4_t : Tabs := (4,16,m4_C.map (mkCut false m4_Z),(RN (RN (RN (RN (RL (5,1)) (RL (6,12))) (RN (RL (26,18)) (RL (5,28)))) (RN (RN (RL (6,18)) (RL (3,1))) (RN (RL (26,10)) (RL (3,2))))) (RN (RN (RN (RL (6,10)) (RL (5,20))) (RN (RL (9,1)) (RL (5,4)))) (RN (RN (RL (9,10)) (RL (6,20))) (RN (RL (17,1)) (RL (3,18)))))),(RN (RN (RN (RN (RL (9,18,10,17,1,26)) (RL (5,10,4,9,1,6))) (RL (5,10,4,3,1,6))) (RN (RL (5,10,12,3,1,6)) (RL (3,20,18,5,1,6)))) (RN (RN (RL (17,10,18,3,1,26)) (RL (3,12,10,5,1,6))) (RN (RL (5,18,20,3,1,6)) (RL (5,18,4,17,1,6))))))
theorem m4_W : TabsP false m4_R m4_T m4_t := ⟨cutsGoodT m4_Y (rfl),RTree.allB_ok (rfl),RTree.allB_ok (rfl)⟩
noncomputable def m4_D4 : BTree StP := BL []
theorem m4_I4 : LevelNT false m4_T 4 m4_D4 := levelEmpty
noncomputable def m4_G5x0:=[([w1,w4,w64,w0,w6],[4,9,1,5,8,7,2,6,10,3,21]),([w1,w4,w5,w71,w6],[4,9,1,5,8,7,2,6,10,3,21]),([w1,w4,w5,w0,w159],[4,9,1,5,8,7,2,6,10,3,21])]
noncomputable def m4_D5:=(BL m4_G5x0)
set_option maxHeartbeats 0 in theorem m4_C5x0 : K false m4_T m4_t 4 m4_D4 m4_G5x0 = true := rfl
theorem m4_I5 : LevelNT false m4_T 5 m4_D5 := (LL m4_B m4_W m4_I4 m4_C5x0)
noncomputable def m4_G6x0:=[([w1,w4,w5,w0,w6,w7],[4,2,5,6,1,12,10,24,21,3,29]),([w1,w4,w5,w0,w9,w6],[2,9,7,13,23,11,1,8,4,3,26,19]),([w59,w1,w4,w5,w0,w6],[2,5,8,4,21,6,1,7,9,14,3,25,0]),([w1,w4,w61,w5,w0,w6],[2,5,8,4,21,6,1,7,15,11,3,18,17,19,22]),([w1,w4,w5,w0,w6,w160],[12,3,5,13,24,11,1,6,16,2,27,18]),([w1,w4,w5,w0,w15,w6],[4,2,8,10,7,9,1,23,22,3,28])]
noncomputable def m4_D6:=(BL m4_G6x0)
set_option maxHeartbeats 0 in theorem m4_C6x0 : K false m4_T m4_t 5 m4_D5 m4_G6x0 = true := rfl
theorem m4_I6 : LevelNT false m4_T 6 m4_D6 := (LL m4_B m4_W m4_I5 m4_C6x0)
noncomputable def m4_G7x0:=[([w1,w4,w5,w0,w6],[4,2,9,5,8,17,7,6,10,3,20,11,1,12,0])]
noncomputable def m4_D7:=(BL m4_G7x0)
set_option maxHeartbeats 0 in theorem m4_C7x0 : K false m4_T m4_t 6 m4_D6 m4_G7x0 = true := rfl
theorem m4_I7 : LevelNT false m4_T 7 m4_D7 := (LL m4_B m4_W m4_I6 m4_C7x0)
theorem m4_L : LowN false m4_R m4_T 8 := lowSearchT m4_B m4_I7 48 (rfl)
def m5_T : Nat := 0xa8a8a888a888a880a8a8a888a888a880
def m5_R : List Nat := [0,1,2,3,4,5]
def m5_E : List (Nat × Nat × Nat) := [(0,6,7),(1,5,7),(2,3,7),(3,3,11),(4,3,19),(5,3,35)]
theorem m5_B : baseOK m5_T m5_R m5_E = true := rfl
def m5_Z : List SliceD := [(0xaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa,8,[1,2,3,4,5])]
theorem m5_Y : ∀ s ∈ m5_Z, SliceN false m5_R m5_T s := by
  unfold m5_Z
  simp only [List.forall_mem_cons]
  exact ⟨mkSlice (w:=1) m5_B m4_B m4_L rfl,by simp⟩
def m5_C : RTree (Nat × List (Nat × Nat × Nat)) := (RL (0,[]))
def m5_t : Tabs := (1,0,m5_C.map (mkCut false m5_Z),RE,RE)
theorem m5_W : TabsP false m5_R m5_T m5_t := ⟨cutsGoodT m5_Y (rfl),RTree.allB_ok (rfl),RTree.allB_ok (rfl)⟩
noncomputable def m5_D7 : BTree StP := BL []
theorem m5_I7 : LevelNT false m5_T 7 m5_D7 := levelEmpty
noncomputable def m5_G8x0:=[([w1,w4,w5,w0,w6,w2],[1])]
noncomputable def m5_D8:=(BL m5_G8x0)
set_option maxHeartbeats 0 in theorem m5_C8x0 : K false m5_T m5_t 7 m5_D7 m5_G8x0 = true := rfl
theorem m5_I8 : LevelNT false m5_T 8 m5_D8 := (LL m5_B m5_W m5_I7 m5_C8x0)
theorem m5_L : LowN false m5_R m5_T 9 := lowSearchT m5_B m5_I8 47 (rfl)
def m6_T : Nat := 0xfeeeeeeafcecece8feeeeeeafcecece8
def m6_R : List Nat := [0,1,2,3,4,5]
def m6_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,1,5),(3,2,10),(4,2,18),(5,1,33)]
theorem m6_B : baseOK m6_T m6_R m6_E = true := rfl
def m6_Z : List SliceD := [(0xffffffff00000000ffffffff,8,[1,2,0,3,4])]
theorem m6_Y : ∀ s ∈ m6_Z, SliceN false m6_R m6_T s := by
  unfold m6_Z
  simp only [List.forall_mem_cons]
  exact ⟨mkSlice (w:=0) m6_B m4_B m4_L rfl,by simp⟩
def m6_C : RTree (Nat × List (Nat × Nat × Nat)) := (RL (0,[]))
def m6_t : Tabs := (1,0,m6_C.map (mkCut false m6_Z),RE,RE)
theorem m6_W : TabsP false m6_R m6_T m6_t := ⟨cutsGoodT m6_Y (rfl),RTree.allB_ok (rfl),RTree.allB_ok (rfl)⟩
noncomputable def m6_D7 : BTree StP := BL []
theorem m6_I7 : LevelNT false m6_T 7 m6_D7 := levelEmpty
noncomputable def m6_G8x0:=[([w1,w4,w5,w0,w6,w2],[1])]
noncomputable def m6_D8:=(BL m6_G8x0)
set_option maxHeartbeats 0 in theorem m6_C8x0 : K false m6_T m6_t 7 m6_D7 m6_G8x0 = true := rfl
theorem m6_I8 : LevelNT false m6_T 8 m6_D8 := (LL m6_B m6_W m6_I7 m6_C8x0)
theorem m6_L : LowN false m6_R m6_T 9 := lowSearchT m6_B m6_I8 47 (rfl)
def m7_T : Nat := 0xa8888880a8888880a8888880a8888880
def m7_R : List Nat := [0,1,2,3,4]
def m7_E : List (Nat × Nat × Nat) := [(0,6,7),(1,5,7),(2,3,7),(3,3,11),(4,3,19)]
theorem m7_B : baseOK m7_T m7_R m7_E = true := rfl
def m7_Z : List SliceD := [(0xaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa,6,[1,2,3,4])]
theorem m7_Y : ∀ s ∈ m7_Z, SliceN false m7_R m7_T s := by
  unfold m7_Z
  simp only [List.forall_mem_cons]
  exact ⟨mkSlice (w:=1) m7_B m1_B m1_L rfl,by simp⟩
def m7_C : RTree (Nat × List (Nat × Nat × Nat)) := (RL (0,[]))
def m7_t : Tabs := (1,0,m7_C.map (mkCut false m7_Z),RE,RE)
theorem m7_W : TabsP false m7_R m7_T m7_t := ⟨cutsGoodT m7_Y (rfl),RTree.allB_ok (rfl),RTree.allB_ok (rfl)⟩
noncomputable def m7_D5 : BTree StP := BL []
theorem m7_I5 : LevelNT false m7_T 5 m7_D5 := levelEmpty
noncomputable def m7_G6x0:=[([w1,w4,w5,w0,w6],[1])]
noncomputable def m7_D6:=(BL m7_G6x0)
set_option maxHeartbeats 0 in theorem m7_C6x0 : K false m7_T m7_t 5 m7_D5 m7_G6x0 = true := rfl
theorem m7_I6 : LevelNT false m7_T 6 m7_D6 := (LL m7_B m7_W m7_I5 m7_C6x0)
theorem m7_L : LowN false m7_R m7_T 7 := lowSearchT m7_B m7_I6 48 (rfl)
def m8_T : Nat := 0xaaa8a8a8a8a8a888aaa8a8a8a8a8a888
def m8_R : List Nat := [0,1,2,3,4,5]
def m8_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,9,13),(3,5,13),(4,5,21),(5,5,37)]
theorem m8_B : baseOK m8_T m8_R m8_E = true := rfl
def m8_Z : List SliceD := [(0x33333333333333333333333333333333,7,[0,2,3,4,5])]
theorem m8_Y : ∀ s ∈ m8_Z, SliceN false m8_R m8_T s := by
  unfold m8_Z
  simp only [List.forall_mem_cons]
  exact ⟨mkSlice (w:=0) m8_B m7_B m7_L rfl,by simp⟩
def m8_C : RTree (Nat × List (Nat × Nat × Nat)) := (RL (0,[]))
def m8_t : Tabs := (1,0,m8_C.map (mkCut false m8_Z),RE,RE)
theorem m8_W : TabsP false m8_R m8_T m8_t := ⟨cutsGoodT m8_Y (rfl),RTree.allB_ok (rfl),RTree.allB_ok (rfl)⟩
noncomputable def m8_D6 : BTree StP := BL []
theorem m8_I6 : LevelNT false m8_T 6 m8_D6 := levelEmpty
noncomputable def m8_G7x0:=[([w1,w4,w5,w0,w6,w2],[1])]
noncomputable def m8_D7:=(BL m8_G7x0)
set_option maxHeartbeats 0 in theorem m8_C7x0 : K false m8_T m8_t 6 m8_D6 m8_G7x0 = true := rfl
theorem m8_I7 : LevelNT false m8_T 7 m8_D7 := (LL m8_B m8_W m8_I6 m8_C7x0)
theorem m8_L : LowN false m8_R m8_T 8 := lowSearchT m8_B m8_I7 47 (rfl)
def m9_T : Nat := 0xa8a8a888a8a0a880a8a8a888a8a0a880
def m9_R : List Nat := [0,1,2,3,4,5]
def m9_E : List (Nat × Nat × Nat) := [(0,6,7),(1,5,7),(2,3,7),(3,3,11),(4,5,21),(5,3,35)]
theorem m9_B : baseOK m9_T m9_R m9_E = true := rfl
def m9_Z : List SliceD := []
theorem m9_Y : ∀ s ∈ m9_Z, SliceN false m9_R m9_T s := by
  intro s hs; cases hs
def m9_C : RTree (Nat × List (Nat × Nat × Nat)) := RE
def m9_t : Tabs := (0,11,m9_C.map (mkCut false m9_Z),(RN (RN (RN (RN (RL (13,12)) (RL (11,19))) (RL (7,3))) (RN (RN (RL (7,22)) (RL (21,37))) (RL (7,37)))) (RN (RN (RN (RL (11,10)) (RL (13,37))) (RL (11,25))) (RN (RL (7,38)) (RL (13,41))))),(RN (RN (RL (7,9,5,11,3,13)) (RL (11,5,9,7,3,13))) (RL (13,3,9,7,5,11))))
theorem m9_W : TabsP false m9_R m9_T m9_t := ⟨cutsGoodT m9_Y (rfl),RTree.allB_ok (rfl),RTree.allB_ok (rfl)⟩
noncomputable def m9_D5 : BTree StP := BL []
theorem m9_I5 : LevelNT false m9_T 5 m9_D5 := levelEmpty
noncomputable def m9_G6x0:=[([w1,w4,w5,w0,w6,w2],[3,9,7,8,11,13,6,10,2,1,4,5,12,14])]
noncomputable def m9_D6:=(BL m9_G6x0)
set_option maxHeartbeats 0 in theorem m9_C6x0 : K false m9_T m9_t 5 m9_D5 m9_G6x0 = true := rfl
theorem m9_I6 : LevelNT false m9_T 6 m9_D6 := (LL m9_B m9_W m9_I5 m9_C6x0)
theorem m9_L : LowN false m9_R m9_T 7 := lowSearchT m9_B m9_I6 47 (rfl)
def m10_T : Nat := 0xa888a880a888a880a888a880a888a880
def m10_R : List Nat := [0,1,2,3,4]
def m10_E : List (Nat × Nat × Nat) := [(0,6,7),(1,5,7),(2,3,7),(3,3,11),(4,3,19)]
theorem m10_B : baseOK m10_T m10_R m10_E = true := rfl
def m10_Z : List SliceD := []
theorem m10_Y : ∀ s ∈ m10_Z, SliceN false m10_R m10_T s := by
  intro s hs; cases hs
def m10_C : RTree (Nat × List (Nat × Nat × Nat)) := RE
def m10_t : Tabs := (0,10,m10_C.map (mkCut false m10_Z),(RN (RN (RN (RN (RL (13,12)) (RL (13,25))) (RL (7,3))) (RN (RL (7,22)) (RL (7,21)))) (RN (RN (RN (RL (11,10)) (RL (13,21))) (RL (11,3))) (RN (RL (11,9)) (RL (19,3))))),(RN (RL (7,9,5,11,3,13)) (RL (11,5,9,7,3,13))))
theorem m10_W : TabsP false m10_R m10_T m10_t := ⟨cutsGoodT m10_Y (rfl),RTree.allB_ok (rfl),RTree.allB_ok (rfl)⟩
noncomputable def m10_D4 : BTree StP := BL []
theorem m10_I4 : LevelNT false m10_T 4 m10_D4 := levelEmpty
noncomputable def m10_G5x0:=[([w1,w4,w5,w0,w6],[3,10,7,9,6,8,1,2,4,5,11,12])]
noncomputable def m10_D5:=(BL m10_G5x0)
set_option maxHeartbeats 0 in theorem m10_C5x0 : K false m10_T m10_t 4 m10_D4 m10_G5x0 = true := rfl
theorem m10_I5 : LevelNT false m10_T 5 m10_D5 := (LL m10_B m10_W m10_I4 m10_C5x0)
theorem m10_L : LowN false m10_R m10_T 6 := lowSearchT m10_B m10_I5 48 (rfl)
def mtop_T : Nat := 0xfffffffcffaac0000000000000000000
def mtop_R : List Nat := [0,1,2,3,4,5,6]
def mtop_E : List (Nat × Nat × Nat) := [(0,80,81),(1,76,78),(2,74,78),(3,70,78),(4,65,81),(5,66,98),(6,14,78)]
theorem mtop_B : baseOK mtop_T mtop_R mtop_E = true := rfl
def mtop_Z : List SliceD := [(0x55555555555555555555555555555555,9,[6,5,3,4,1,2]),(0xffffffffffffffff0000000000000000,9,[4,5,3,1,2,0]),(0xaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa,8,[6,4,5,1,2,3]),(0xaaaa0000aaaa0000aaaa0000aaaa,7,[6,5,1,2,3]),(0x33333333333333333333333333333333,7,[6,4,5,3,2,0]),(0x3030303030303030303030303030303,6,[6,4,3,5,0])]
theorem mtop_Y : ∀ s ∈ mtop_Z, SliceN false mtop_R mtop_T s := by
  unfold mtop_Z
  simp only [List.forall_mem_cons]
  exact ⟨mkSlice (w:=0) mtop_B m5_B m5_L rfl,mkSlice (w:=64) mtop_B m6_B m6_L rfl,mkSlice (w:=1) mtop_B m8_B m8_L rfl,mkSlice (w:=1) mtop_B m7_B m7_L rfl,mkSlice (w:=0) mtop_B m9_B m9_L rfl,mkSlice (w:=0) mtop_B m10_B m10_L rfl,by simp⟩
def mtop_C : RTree (Nat × List (Nat × Nat × Nat)) := (RN (RN (RN (RN (RN (RN (RN (RL (5,[])) (RL (0,[(0,1,4),(1,2,6)]))) (RL (1,[(1,1,2),(0,3,6)]))) (RN (RL (1,[(1,0,4)])) (RL (0,[(0,4,5)])))) (RN (RN (RN (RL (0,[(1,3,4)])) (RL (1,[(1,1,3),(0,4,6)]))) (RL (0,[(1,1,2)]))) (RN (RL (0,[(0,1,5),(1,4,6)])) (RL (0,[(0,2,4)]))))) (RN (RN (RN (RN (RL (0,[])) (RL (0,[(1,1,4)]))) (RL (1,[(1,1,4)]))) (RN (RL (1,[(1,1,2),(0,4,6)])) (RL (1,[(0,3,4),(1,3,4)])))) (RN (RN (RL (0,[(1,3,5),(1,1,3)])) (RL (0,[(0,1,2)]))) (RN (RL (1,[(1,1,2)])) (RL (1,[(1,0,3),(1,0,1)])))))) (RN (RN (RN (RN (RN (RL (2,[])) (RL (1,[(0,1,3),(1,0,6)]))) (RL (0,[(1,1,5),(0,4,6),(1,3,7)]))) (RN (RL (1,[(1,0,1)])) (RL (0,[(0,4,5),(1,3,6),(1,4,5)])))) (RN (RN (RN (RL (0,[(1,3,5)])) (RL (1,[(0,2,4)]))) (RL (1,[(0,1,2),(1,4,6)]))) (RN (RL (0,[(0,1,5),(1,2,6)])) (RL (0,[(1,2,4)]))))) (RN (RN (RN (RN (RL (0,[(0,1,2),(1,6,3)])) (RL (0,[(1,1,4),(0,5,6)]))) (RL (1,[(1,0,2)]))) (RN (RL (1,[(1,0,4),(1,0,1)])) (RL (0,[(1,4,5)])))) (RN (RN (RL (0,[(1,3,4),(1,1,3)])) (RL (1,[(1,2,5)]))) (RN (RL (1,[(0,1,4)])) (RL (0,[(0,1,4),(1,5,6)]))))))) (RN (RN (RN (RN (RN (RN (RL (3,[])) (RL (1,[(0,1,3),(1,6,2)]))) (RL (0,[(1,1,5),(0,4,6)]))) (RN (RL (0,[(1,1,5)])) (RL (0,[(0,4,5),(1,3,6)])))) (RN (RN (RN (RL (0,[(0,1,2),(1,6,5)])) (RL (0,[(0,2,5)]))) (RL (1,[(0,1,2),(1,0,6)]))) (RN (RL (1,[(0,1,4),(1,3,6)])) (RL (1,[(0,2,3)]))))) (RN (RN (RN (RN (RL (1,[])) (RL (1,[(1,1,3)]))) (RL (0,[(1,2,3)]))) (RN (RL (0,[(1,1,2),(0,5,6)])) (RL (1,[(0,3,4)])))) (RN (RN (RL (0,[(0,1,4),(1,3,6)])) (RL (0,[(0,1,4)]))) (RN (RL (1,[(0,1,4),(1,0,6)])) (RL (1,[(1,2,4)])))))) (RN (RN (RN (RN (RN (RL (4,[])) (RL (1,[(0,1,3)]))) (RL (1,[(1,1,4),(0,3,6)]))) (RN (RL (0,[(1,1,3)])) (RL (0,[(0,4,5),(1,4,5)])))) (RN (RN (RN (RL (0,[(0,1,5),(1,3,6)])) (RL (0,[(1,2,5)]))) (RL (1,[(0,1,2)]))) (RN (RL (1,[(0,1,4),(1,6,2)])) (RL (1,[(1,2,3)]))))) (RN (RN (RN (RN (RL (0,[(0,1,2),(1,6,4)])) (RL (0,[(1,1,4),(0,5,6),(1,3,7)]))) (RL (0,[(1,1,2),(0,4,6)]))) (RN (RL (0,[(0,1,5)])) (RL (1,[(1,3,4)])))) (RN (RN (RL (1,[(1,0,3)])) (RL (1,[(1,1,5)]))) (RN (RL (1,[(0,1,2),(1,3,6)])) (RL (1,[(0,1,3),(1,4,6)]))))))))
def mtop_t : Tabs := (76,53,mtop_C.map (mkCut false mtop_Z),(RN (RN (RN (RN (RN (RN (RL (81,17)) (RL (81,72))) (RN (RL (81,82)) (RL (98,66)))) (RN (RN (RL (78,71)) (RL (88,84))) (RL (88,74)))) (RN (RN (RN (RL (78,14)) (RL (81,75))) (RN (RL (78,86)) (RL (98,82)))) (RN (RN (RL (112,80)) (RL (81,76))) (RL (81,73))))) (RN (RN (RN (RN (RL (78,75)) (RL (98,75))) (RN (RL (81,84)) (RL (81,86)))) (RN (RN (RL (81,80)) (RL (100,71))) (RL (88,72)))) (RN (RN (RN (RL (98,96)) (RL (100,97))) (RL (104,40))) (RN (RN (RL (104,72)) (RL (100,36))) (RL (100,76)))))) (RN (RN (RN (RN (RN (RL (81,71)) (RL (112,86))) (RN (RL (88,82)) (RL (104,76)))) (RN (RN (RL (98,67)) (RL (78,46))) (RL (100,68)))) (RN (RN (RN (RL (100,96)) (RL (98,97))) (RL (98,70))) (RN (RN (RL (78,76)) (RL (81,74))) (RL (98,71))))) (RN (RN (RN (RN (RL (104,97)) (RL (81,97))) (RN (RL (98,74)) (RL (100,84)))) (RN (RN (RL (78,77)) (RL (100,77))) (RL (88,76)))) (RN (RN (RN (RL (112,96)) (RL (81,77))) (RL (104,73))) (RN (RN (RL (98,34)) (RL (100,69))) (RL (104,74))))))),(RN (RN (RN (RN (RN (RN (RL (104,71,97,78,72,98)) (RL (98,76,96,78,66,104))) (RN (RL (100,75,96,78,69,98)) (RL (112,72,96,78,70,98)))) (RN (RN (RL (88,71,82,78,72,81)) (RL (81,76,97,78,67,100))) (RL (112,76,96,88,80,100)))) (RN (RN (RN (RL (78,97,74,100,71,104)) (RL (98,76,96,78,74,104))) (RL (88,71,84,78,72,81))) (RN (RN (RL (112,69,96,81,80,100)) (RL (112,72,96,88,80,104))) (RL (78,96,74,100,86,104))))) (RN (RN (RN (RN (RL (78,96,76,98,74,100)) (RL (100,74,96,78,76,104))) (RN (RL (88,71,84,78,74,81)) (RL (112,69,74,81,80,78)))) (RN (RN (RL (98,76,96,78,66,100)) (RL (112,72,96,88,80,98))) (RL (88,96,80,104,72,112)))) (RN (RN (RN (RL (100,74,96,78,68,98)) (RL (78,96,70,104,74,112))) (RL (88,97,80,104,72,81))) (RN (RN (RL (88,96,80,104,72,81)) (RL (112,72,96,88,70,100))) (RL (100,74,96,78,68,104)))))) (RN (RN (RN (RN (RN (RL (112,67,96,81,80,98)) (RL (88,71,74,81,82,78))) (RN (RL (112,72,96,81,80,104)) (RL (78,96,74,100,71,98)))) (RN (RN (RL (88,71,80,78,74,81)) (RL (104,80,96,78,72,112))) (RL (100,74,96,78,69,98)))) (RN (RN (RN (RL (112,71,96,81,86,98)) (RL (104,80,96,88,72,98))) (RL (104,71,96,78,73,98))) (RN (RN (RL (88,71,80,78,76,81)) (RL (112,72,96,88,80,100))) (RL (88,71,76,81,84,78))))) (RN (RN (RN (RN (RL (100,74,96,78,76,98)) (RL (112,74,96,88,80,98))) (RL (88,71,82,78,76,81))) (RN (RN (RL (98,76,96,78,74,100)) (RL (78,96,76,98,86,104))) (RL (98,76,96,78,70,100)))) (RN (RN (RN (RL (78,97,71,104,76,98)) (RL (81,74,97,78,69,98))) (RL (100,74,96,78,70,98))) (RN (RN (RL (98,77,96,78,67,100)) (RL (112,72,96,88,70,98))) (RL (98,76,96,78,67,100))))))))
theorem mtop_W : TabsP false mtop_R mtop_T mtop_t := ⟨cutsGoodT mtop_Y (rfl),RTree.allB_ok (rfl),RTree.allB_ok (rfl)⟩
noncomputable def mtop_D5 : BTree StP := BL []
theorem mtop_I5 : LevelNT false mtop_T 5 mtop_D5 := levelEmpty
noncomputable def mtop_G6x0:=[([w4,w9,w16,w6,w2,w35,w3],[2,19,16,14,6,1,8,7,31,3,131,147]),([w1,w4,w0,w8,w35,w10,w3],[12,4,13,1,36,31,5,11,6,7,18,16,55,54]),([w1,w4,w0,w8,w52,w10,w3],[12,4,13,1,36,31,5,11,6,7,50,16,55,143]),([w1,w13,w0,w25,w26,w2,w3],[17,14,16,10,5,7,15,21,2,1,29,22,130,57]),([w1,w0,w75,w8,w2,w3],[4,3,24,1,7,23,11,21,6,136,14,26,132]),([w27,w5,w0,w48,w2,w3],[46,20,5,6,14,1,4,3,141,7,8,15,19,136]),([w4,w28,w0,w6,w2,w53],[45,20,5,6,14,11,4,3,133,7,8,2,15,161]),([w1,w5,w0,w7,w34,w10,w3],[3,4,13,1,36,20,5,11,7,6,18,23,55,57]),([w1,w0,w47,w6,w25,w2,w3],[17,10,5,2,14,13,1,9,21,15,16,131,178]),([w1,w0,w7,w78,w2,w3],[4,3,10,14,1,23,11,6,132,21,31,54]),([w4,w28,w0,w48,w2,w3],[45,5,15,7,6,1,133,14,3,8,4,17,49,140]),([w5,w9,w15,w6,w2,w34,w3],[2,17,16,3,7,1,8,6,20,14,131,180,136]),([w1,w5,w0,w7,w51,w10,w3],[3,4,13,1,36,20,5,11,7,6,32,23,55,139]),([w27,w5,w0,w6,w2,w53],[46,20,5,6,14,11,4,3,141,7,8,15,2,155])]
noncomputable def mtop_D6:=(BL mtop_G6x0)
set_option maxHeartbeats 0 in theorem mtop_C6x0 : K false mtop_T mtop_t 5 mtop_D5 mtop_G6x0 = true := rfl
theorem mtop_I6 : LevelNT false mtop_T 6 mtop_D6 := (LL mtop_B mtop_W mtop_I5 mtop_C6x0)
noncomputable def mtop_G7x0:=[([w5,w0,w46,w23,w6,w2,w3],[133,6,9,1,7,22,14,2,8,18,3,5,19,20,10,26,61]),([w1,w37,w0,w15,w6,w2,w3],[2,43,12,17,5,131,8,1,21,138,9,15,153,54]),([w1,w13,w0,w6,w25,w2,w3],[130,4,38,1,13,14,2,21,16,11,10,15,135,104,151,171,168,0]),([w4,w37,w0,w9,w6,w2,w3],[2,131,15,7,1,6,9,8,17,16,3,130,33,4,147]),([w1,w0,w6,w7,w80,w2,w3],[160,9,6,1,30,14,4,2,23,3,25,11,34,15,134,130]),([w1,w5,w0,w7,w76,w2,w3],[31,145,7,19,4,25,23,10,39,14,1,21,54,55,171,154]),([w1,w5,w0,w7,w17,w2,w3],[136,6,9,1,10,14,19,25,7,5,2,26,3,18,20,23,132,55]),([w1,w5,w0,w23,w17,w2,w3],[131,2,5,19,10,12,8,6,1,21,7,132,9,20,26]),([w1,w5,w0,w7,w32,w2,w3],[130,4,3,1,10,14,25,7,23,11,15,9,55,22,137,54]),([w1,w4,w5,w0,w6,w35,w10,w3],[12,4,13,1,6,19,5,31,41,8,55,7,54,170,0])]
noncomputable def mtop_G7x1:=[([w1,w5,w0,w6,w7,w2,w35,w3],[19,4,25,14,23,6,41,1,44,2,7,54,55,170,154,152]),([w1,w5,w0,w6,w7,w2,w51,w3],[3,4,1,35,23,11,25,7,2,6,32,139,55,54,136,0]),([w1,w5,w29,w6,w2,w18,w3],[2,134,18,3,1,35,12,43,9,8,5,54,29,136]),([w1,w4,w30,w6,w8,w2,w3],[130,4,12,10,1,3,28,13,16,2,9,137,15,54,131]),([w1,w5,w0,w32,w81,w2,w3],[130,4,3,1,10,14,25,7,23,11,15,9,2,22,13,137,54])]
noncomputable def mtop_G7x2:=[([w1,w4,w0,w16,w6,w25,w2,w3],[17,10,5,2,3,7,15,1,9,13,19,21,16,131,176,0]),([w1,w62,w0,w6,w33,w2,w3],[139,4,12,1,10,25,23,11,7,2,15,13,9,130,22,54]),([w1,w5,w40,w6,w49,w2,w3],[139,3,18,1,20,2,47,25,6,11,12,13,7,10,26,136]),([w1,w5,w0,w6,w85,w2,w3],[136,6,9,1,10,14,19,7,47,25,2,26,3,18,20,13,132]),([w1,w28,w0,w6,w7,w2,w3],[133,6,10,1,4,14,3,23,11,25,54,13,15,132,0]),([w1,w138,w0,w6,w7,w2,w3],[130,4,10,1,3,7,25,6,15,23,11,9,2,13,134,138]),([w1,w5,w69,w6,w7,w2,w3],[139,4,3,1,10,25,23,11,7,6,2,13,32,9,136]),([w1,w5,w29,w6,w7,w2,w3],[134,3,9,24,1,6,25,14,2,13,23,4,54,11,136]),([w1,w5,w0,w17,w85,w2,w3],[136,6,9,1,10,14,19,7,47,25,2,26,3,18,20,13,132]),([w1,w4,w5,w0,w6,w84,w2,w3],[43,3,18,1,12,9,5,11,13,6,31,154,139,143]),([w1,w5,w0,w6,w161,w2,w3],[150,4,19,27,34,5,1,2,14,6,130,9,30,7,15]),([w1,w5,w0,w6,w162,w2,w3],[141,3,4,1,24,14,25,6,20,36,5,2,136,132,56,54]),([w1,w4,w37,w0,w6,w2,w11,w3],[2,17,5,3,7,1,8,24,4,6,29,54,138,130]),([w1,w4,w6,w8,w86,w2,w3],[53,12,4,1,130,3,28,7,16,2,15,10,9,137,140]),([w1,w5,w0,w6,w163,w2,w3],[30,157,4,1,39,14,23,19,21,7,2,13,15,137,88,130]),([w1,w5,w0,w6,w75,w2,w3],[136,4,3,1,24,6,14,13,23,11,25,54,132,0])]
noncomputable def mtop_G7x3:=[([w1,w5,w0,w6,w7,w2,w90],[139,4,3,1,10,25,23,11,7,6,2,13,32,9,134]),([w1,w4,w5,w6,w86,w2,w3],[130,12,10,1,3,9,7,27,2,15,5,36,137,22,54,140]),([w1,w5,w0,w6,w81,w2,w3],[130,4,3,1,10,14,25,7,23,11,15,9,2,22,13,137,54]),([w1,w5,w0,w15,w6,w25,w2,w3],[19,10,5,2,14,6,1,13,9,17,21,15,16,131,177,0])]
noncomputable def mtop_G7x4:=[([w5,w0,w9,w23,w6,w2,w3],[2,20,131,6,1,14,8,7,16,3,133,33,9,26]),([w4,w5,w30,w6,w2,w12,w3],[2,144,21,1,3,7,24,11,27,5,4,30,137,14,8]),([w1,w20,w4,w0,w8,w2,w10,w3],[17,3,16,4,6,5,13,7,146,1,18,55,54,169,158]),([w1,w5,w0,w31,w7,w2,w3],[134,3,9,24,1,6,25,14,2,23,4,26,11,32,54,55,142]),([w1,w5,w0,w31,w2,w18,w3],[2,134,18,3,1,43,12,32,9,7,5,54,29,142]),([w4,w5,w30,w155,w6,w2,w3],[2,135,15,1,7,14,8,4,3,22,16,130,33,54]),([w1,w14,w13,w0,w6,w26,w2,w3],[17,10,5,37,12,18,1,15,27,22,13,16,54,130,138,0]),([w1,w4,w0,w6,w164,w2,w3],[138,4,17,27,34,5,1,2,3,7,130,9,10,15,6]),([w1,w4,w41,w0,w8,w2,w10,w3],[12,1,4,40,7,11,5,6,16,145,36,55,143,131,0]),([w1,w0,w23,w6,w8,w2,w3],[136,9,7,6,10,1,14,16,11,13,28,3,20,2,132,55,140]),([w1,w0,w23,w24,w6,w2,w3],[131,2,5,10,12,6,8,21,1,132,9,3,7,20,26]),([w1,w13,w0,w6,w2,w89,w3],[135,2,5,34,17,4,18,8,12,1,30,156,54,139]),([w1,w43,w0,w6,w7,w2,w3],[130,4,3,30,1,14,25,15,23,11,9,134,2,13,54,135]),([w1,w43,w0,w6,w2,w18,w3],[135,2,5,18,3,30,8,1,12,4,134,54]),([w4,w5,w67,w9,w6,w2,w3],[2,131,32,6,1,7,9,8,17,16,3,155,46,4,142]),([w1,w4,w21,w0,w8,w2,w10,w3],[12,4,1,40,7,11,5,6,18,16,36,145,55,54,0]),([w1,w42,w0,w6,w2,w19,w3],[135,2,5,18,12,30,8,3,1,4,137,54]),([w1,w4,w0,w32,w2,w19,w3],[135,2,5,18,12,30,6,3,1,4,137,54]),([w4,w37,w0,w6,w2,w12,w3],[2,138,21,7,3,1,24,6,27,5,11,134,9,8,144]),([w1,w5,w0,w7,w11,w10,w3],[133,19,14,6,15,23,36,2,3,4,5,13,1,55,141])]
noncomputable def mtop_G7x5:=[([w1,w5,w23,w6,w2,w11,w3],[2,133,12,6,1,35,18,8,3,5,7,31,19,9,132]),([w1,w4,w5,w0,w25,w26,w2,w3],[22,17,5,27,2,16,15,7,21,19,10,1,6,29,55,130,57,0]),([w1,w4,w0,w6,w8,w2,w34,w3],[17,4,16,28,3,35,1,18,7,2,6,54,55,169,158,152]),([w1,w5,w40,w0,w6,w33,w2,w3],[20,5,11,25,4,3,1,12,7,10,2,22,13,15,23,54,139]),([w1,w0,w24,w6,w7,w2,w3],[136,6,9,1,10,14,19,7,23,25,2,26,18,20,3,13,132]),([w4,w5,w9,w30,w6,w2,w3],[135,2,15,1,7,14,11,4,8,3,16,22,130,33]),([w1,w4,w5,w0,w6,w87,w2,w3],[12,10,1,3,18,9,5,11,13,7,22,20,165,139,143]),([w1,w5,w0,w15,w6,w2,w34,w3],[2,3,17,5,35,1,8,12,6,18,142,54,0]),([w5,w0,w23,w6,w2,w12,w3],[2,18,3,1,7,132,14,30,19,9,5,6,35,48,17,8,27]),([w4,w5,w0,w9,w6,w2,w34,w3],[2,20,1,6,7,3,8,16,17,4,32,33,147,131,130,0]),([w1,w4,w5,w6,w83,w2,w3],[138,2,17,5,24,9,27,6,1,3,136,20,36,54]),([w1,w4,w5,w26,w11,w10,w3],[133,12,6,20,19,4,16,18,3,5,7,1,55,15,141])]
noncomputable def mtop_G7x6:=[([w1,w4,w0,w157,w6,w2,w3],[135,2,13,5,17,18,30,3,8,1,14,9,31,139,57,154,143]),([w1,w5,w6,w7,w83,w2,w3],[52,3,4,1,134,14,19,25,24,9,23,2,6,136,138]),([w1,w4,w0,w6,w80,w2,w3],[152,9,27,34,17,5,1,3,4,2,130,14,30,15,57]),([w1,w4,w0,w6,w82,w2,w3],[134,9,12,30,3,1,4,23,28,11,6,15,2,13,54]),([w1,w4,w0,w6,w8,w2,w35,w3],[12,4,1,44,28,16,11,6,18,2,7,50,54,55,133,0]),([w1,w4,w0,w6,w8,w2,w52,w3],[12,4,1,44,16,11,28,6,2,7,50,143,55,54,133,0]),([w1,w4,w5,w17,w2,w11,w3],[2,133,12,6,1,35,18,4,3,5,7,31,19,9,132]),([w1,w4,w41,w0,w6,w33,w2,w3],[31,5,11,28,4,12,1,3,10,6,2,13,15,23,54,143]),([w1,w4,w30,w6,w2,w19,w3],[135,2,5,18,12,30,8,3,1,6,137,9,54]),([w1,w4,w24,w6,w2,w11,w3],[2,133,12,6,1,35,18,8,3,5,7,31,19,9,132]),([w14,w13,w0,w6,w2,w12,w3],[2,9,144,1,30,17,5,27,4,12,24,151,8,138]),([w1,w4,w0,w31,w8,w2,w3],[134,9,3,28,24,16,12,6,11,5,4,26,54,32,55]),([w4,w0,w46,w24,w6,w2,w3],[133,12,6,1,20,9,2,7,8,18,3,26,5,19,10,63]),([w4,w43,w0,w9,w6,w2,w3],[2,135,15,1,6,14,8,4,11,3,16,22,130,33]),([w4,w5,w0,w9,w31,w2,w3],[2,147,26,5,6,32,8,14,11,1,4,3,134,33,9,16]),([w4,w5,w0,w9,w6,w2,w35,w3],[2,31,7,1,6,14,8,16,19,4,33,147,56,131,0]),([w1,w4,w5,w0,w6,w34,w10,w3],[17,3,4,13,1,7,5,20,18,8,55,6,57,169,0]),([w1,w4,w0,w16,w6,w2,w35,w3],[2,12,19,5,44,1,8,3,7,41,131,54,0])]
noncomputable def mtop_G7x7:=[([w4,w5,w29,w6,w2,w12,w3],[2,144,21,12,1,6,35,11,27,5,4,134,3,48,8]),([w4,w5,w0,w17,w2,w12,w3],[2,18,3,1,7,132,14,48,17,35,9,5,6,19,27,55]),([w4,w28,w0,w6,w2,w12,w3],[40,144,18,3,1,7,24,11,5,4,27,132,6,14,2,8]),([w1,w4,w5,w0,w87,w2,w3],[131,2,5,13,17,18,3,10,1,7,139,9,22,20,58,165,143]),([w1,w4,w0,w8,w11,w10,w3],[133,36,12,15,11,5,7,3,1,2,4,16,13,55,141]),([w1,w4,w5,w0,w6,w2,w92],[135,30,12,4,1,39,8,2,21,137,26,58,59]),([w1,w5,w0,w6,w168,w2,w3],[136,6,9,1,10,14,2,18,3,5,34,19,27,132,20,26,56,54]),([w1,w4,w5,w0,w6,w2,w173],[133,12,6,24,21,19,8,7,4,40,59,3,37,31,54,58,144]),([w1,w21,w5,w0,w7,w2,w10,w3],[19,14,23,7,5,4,13,145,1,41,170,154,55,54]),([w1,w5,w0,w6,w79,w2,w3],[152,9,27,34,19,5,1,4,2,14,130,3,10,15,56,54]),([w4,w5,w0,w46,w17,w2,w3],[133,6,12,1,20,9,2,7,8,3,18,26,5,19,10,60]),([w4,w5,w0,w32,w2,w12,w3],[2,144,21,1,3,7,24,11,27,5,4,30,137,14,55]),([w36,w5,w0,w6,w2,w12,w3],[2,150,21,7,1,6,24,14,4,27,5,11,137,8]),([w27,w5,w0,w6,w2,w12,w3],[37,144,3,4,1,14,35,132,7,5,6,2,11,8,27]),([w1,w4,w5,w0,w6,w2,w90],[131,2,32,21,38,1,6,8,134,3,9,10,58,59]),([w1,w20,w5,w0,w7,w2,w10,w3],[3,4,1,37,6,11,5,7,18,23,36,146,55,57,0]),([w1,w4,w5,w69,w6,w2,w3],[131,2,5,32,17,21,8,6,1,7,3,134,10,9]),([w1,w4,w5,w70,w6,w2,w3],[131,2,5,17,10,39,14,8,4,1,21,137,26]),([w5,w42,w0,w9,w6,w2,w3],[2,135,22,14,1,4,8,3,11,16,15,130,7,33])]
noncomputable def mtop_G7x8:=[([w4,w5,w0,w9,w32,w2,w3],[2,135,15,1,7,14,8,4,3,11,16,22,130,33]),([w1,w37,w0,w6,w7,w2,w3],[130,4,10,1,3,7,25,15,23,11,9,134,2,13,54,57,138]),([w1,w4,w41,w16,w6,w2,w3],[2,159,12,19,5,10,1,8,7,31,3,140,54]),([w1,w4,w0,w8,w17,w2,w3],[136,12,6,10,9,1,28,16,11,7,26,3,2,20,132,55,140]),([w1,w4,w0,w24,w17,w2,w3],[131,2,5,17,10,14,8,6,1,21,7,132,9,3,26,20]),([w1,w4,w0,w154,w6,w2,w3],[131,2,5,17,10,14,8,6,1,21,7,132,9,26,20,56]),([w1,w4,w0,w31,w82,w2,w3],[134,9,24,12,1,3,6,23,28,13,11,4,2,32,54]),([w1,w36,w0,w16,w6,w2,w3],[135,30,12,8,5,19,2,1,21,15,9,157,54,150]),([w1,w5,w0,w156,w6,w2,w3],[131,2,5,13,19,18,8,10,1,3,143,9,22,20,56,54,165,139])]
noncomputable def mtop_G7x9:=[([w4,w21,w9,w16,w6,w2,w3],[2,31,131,7,1,14,8,19,16,6,161,45,3,49,0]),([w1,w4,w0,w73,w8,w2,w3],[20,136,6,17,4,28,16,3,1,38,21,54,10,22,158,55,171]),([w1,w4,w29,w6,w8,w2,w3],[134,9,24,12,1,3,6,16,28,13,11,4,2,20,54]),([w1,w4,w0,w6,w166,w2,w3],[153,4,10,6,17,16,21,1,13,38,3,2,134,125,130]),([w1,w60,w0,w6,w33,w2,w3],[139,4,12,1,10,25,23,11,7,2,15,13,9,130,22,54]),([w1,w4,w41,w6,w50,w2,w3],[143,12,10,1,18,2,16,28,6,11,3,31,13,7,140]),([w1,w4,w0,w6,w88,w2,w3],[136,12,10,6,9,1,16,11,7,13,28,2,20,3,132,140]),([w1,w4,w0,w6,w165,w2,w3],[133,12,6,10,1,4,28,3,36,5,7,2,15,140,132]),([w1,w4,w70,w6,w8,w2,w3],[143,4,12,10,1,28,6,16,11,2,13,140,9,7]),([w1,w4,w0,w6,w169,w2,w3],[136,12,6,10,1,9,2,7,34,27,19,5,18,20,3,132]),([w1,w4,w0,w17,w88,w2,w3],[136,12,10,6,9,1,16,11,7,13,28,3,2,20,132,140]),([w1,w4,w0,w6,w78,w2,w3],[133,12,4,10,1,3,13,16,11,28,132,54,21,0]),([w5,w42,w0,w6,w2,w12,w3],[2,144,21,3,1,7,24,11,27,5,4,30,137,14,8]),([w1,w14,w0,w47,w6,w2,w3],[2,17,10,5,131,8,21,1,13,138,12,9,22,15,54,172,0]),([w1,w14,w0,w6,w33,w2,w3],[139,4,12,1,10,25,23,11,7,2,15,13,9,130,22,54]),([w1,w5,w40,w0,w7,w2,w10,w3],[3,1,4,37,6,11,5,7,23,146,36,55,139,142,0]),([w1,w27,w0,w6,w8,w2,w3],[136,4,24,14,1,3,7,13,16,11,28,132,18,54,55,0]),([w1,w127,w0,w6,w8,w2,w3],[30,4,130,14,1,6,28,16,11,9,15,2,13,137,54,55,138]),([w1,w36,w0,w6,w8,w2,w3],[30,4,130,14,1,6,28,16,11,9,15,2,13,137,54,55,138])]
noncomputable def mtop_G7x10:=[([w4,w0,w24,w6,w2,w12,w3],[2,18,3,1,7,132,14,48,17,35,9,5,6,19,8,27]),([w1,w5,w40,w15,w6,w2,w3],[2,163,3,17,5,20,6,1,8,12,136,10,26,54]),([w1,w5,w0,w151,w6,w2,w3],[131,2,5,19,10,8,6,21,1,14,7,132,9,20,26,56]),([w4,w5,w68,w9,w6,w2,w3],[2,131,26,7,1,6,14,8,4,16,19,20,161,9,45]),([w4,w5,w0,w9,w17,w2,w3],[2,20,131,6,14,1,8,7,16,3,133,26,9,55]),([w4,w28,w0,w9,w6,w2,w3],[45,131,15,7,1,6,14,8,16,3,4,49,133,2]),([w4,w5,w29,w152,w6,w2,w3],[2,147,26,1,6,14,4,8,20,47,134,3,33,9,57]),([w1,w4,w0,w32,w8,w2,w3],[130,4,12,10,1,3,28,16,2,15,9,137,22,54,55,131]),([w1,w42,w0,w6,w8,w2,w3],[130,4,10,14,1,3,28,13,16,2,9,137,15,54,55,131]),([w1,w14,w13,w0,w6,w2,w11,w3],[2,17,5,12,1,4,8,24,135,29,54,130,138]),([w1,w14,w13,w0,w6,w2,w10,w3],[21,17,5,34,1,4,12,8,139,151,168,135]),([w1,w4,w0,w6,w8,w2,w92],[30,12,4,1,137,9,6,17,28,16,2,31,7,13,143]),([w20,w5,w9,w15,w6,w2,w3],[46,20,142,6,1,3,8,16,17,155,14,2,26,7,0]),([w4,w5,w9,w29,w6,w2,w3],[147,2,20,6,1,9,14,11,8,16,4,155,3,33,26,179]),([w36,w5,w0,w9,w6,w2,w3],[2,135,15,1,7,6,14,8,9,19,16,130,4,33]),([w4,w0,w9,w24,w6,w2,w3],[2,20,131,14,1,6,8,7,16,3,133,26,33,9]),([w27,w5,w0,w9,w6,w2,w3],[46,20,147,6,1,14,8,7,16,155,3,4,2]),([w1,w5,w30,w6,w7,w2,w3],[130,4,3,1,10,14,25,7,23,11,15,9,2,22,13,137,54])]
noncomputable def mtop_G7x11:=[([w1,w4,w5,w0,w25,w2,w10,w3],[17,9,8,16,6,7,5,13,4,151,19,1,55,57,168]),([w1,w5,w0,w6,w7,w2,w34,w3],[3,4,1,35,25,23,11,7,18,2,6,32,54,55,136,0]),([w1,w36,w5,w0,w6,w2,w11,w3],[2,12,19,5,1,6,8,24,4,7,29,54,150,130]),([w4,w5,w0,w31,w2,w12,w3],[2,144,21,12,1,6,24,11,27,5,4,43,134,3,55]),([w4,w5,w0,w6,w2,w11,w53],[2,133,6,14,11,20,7,8,5,3,4,15,33,141,0]),([w4,w28,w0,w6,w2,w54,w3],[45,133,7,1,6,15,14,3,4,8,2,20,5,161,54,0]),([w1,w4,w5,w0,w6,w2,w51,w3],[2,17,5,35,3,4,1,8,7,32,6,29,54,163,56]),([w1,w4,w5,w0,w6,w2,w52,w3],[2,12,4,1,44,5,19,8,7,50,29,159,54,56]),([w4,w5,w0,w48,w2,w11,w3],[33,133,6,14,1,20,7,5,3,19,8,4,17,15,141,0]),([w14,w13,w0,w9,w6,w2,w3],[2,135,22,1,4,17,8,16,14,15,130,9,33,147]),([w1,w4,w5,w0,w84,w2,w3],[142,2,5,43,17,3,18,1,13,6,139,9,31,58,154,143]),([w27,w5,w0,w6,w2,w54,w3],[46,141,7,3,1,15,6,14,4,20,8,2,5,54,155,0]),([w4,w43,w0,w6,w2,w12,w3],[2,144,21,12,1,6,24,11,27,5,4,30,134,3,8]),([w1,w0,w6,w8,w79,w2,w3],[130,4,10,1,14,3,28,7,16,2,34,15,9,137,55,162])]
noncomputable def mtop_D7:=(BN (BN (BN (BL mtop_G7x0) (BN (BN (BL mtop_G7x1) (BL mtop_G7x2)) (BL mtop_G7x3))) (BN (BL mtop_G7x4) (BL mtop_G7x5))) (BN (BN (BL mtop_G7x6) (BL mtop_G7x7)) (BN (BN (BN (BL mtop_G7x8) (BL mtop_G7x9)) (BL mtop_G7x10)) (BL mtop_G7x11))))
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
theorem mtop_I7 : LevelNT false mtop_T 7 mtop_D7 := (LN (LN (LN (LL mtop_B mtop_W mtop_I6 mtop_C7x0) (LN (LN (LL mtop_B mtop_W mtop_I6 mtop_C7x1) (LL mtop_B mtop_W mtop_I6 mtop_C7x2)) (LL mtop_B mtop_W mtop_I6 mtop_C7x3))) (LN (LL mtop_B mtop_W mtop_I6 mtop_C7x4) (LL mtop_B mtop_W mtop_I6 mtop_C7x5))) (LN (LN (LL mtop_B mtop_W mtop_I6 mtop_C7x6) (LL mtop_B mtop_W mtop_I6 mtop_C7x7)) (LN (LN (LN (LL mtop_B mtop_W mtop_I6 mtop_C7x8) (LL mtop_B mtop_W mtop_I6 mtop_C7x9)) (LL mtop_B mtop_W mtop_I6 mtop_C7x10)) (LL mtop_B mtop_W mtop_I6 mtop_C7x11))))
noncomputable def mtop_G8x0:=[([w1,w14,w4,w5,w0,w6,w26,w2,w3],[22,17,5,37,18,1,15,21,19,27,10,40,54,13,16,138,130,55,0]),([w1,w4,w13,w0,w6,w8,w2,w3],[149,4,28,16,11,3,13,10,1,12,2,54,9,130,15,55,131]),([w4,w5,w13,w0,w6,w2,w12,w3],[2,144,21,1,30,5,4,11,12,27,3,24,151,8,56,138,0]),([w1,w5,w0,w23,w6,w2,w3],[2,18,3,17,10,1,85,61,6,14,9,135,7,13,20,5,19,22,29,133,8,140,142,132,0]),([w1,w4,w5,w0,w23,w6,w2,w3],[131,2,18,32,5,17,3,6,1,8,26,138,136,9,10]),([w1,w4,w5,w22,w0,w17,w2,w3],[131,42,17,2,14,6,10,8,1,21,7,132,3,9,26,20,0]),([w1,w4,w5,w0,w47,w6,w2,w3],[148,2,5,13,11,21,1,12,10,174,3,9,8,22,15,54,56,131,149,0]),([w1,w4,w5,w0,w6,w11,w10,w3],[133,12,6,19,20,5,1,4,13,3,7,55,8,15,141,0])]
noncomputable def mtop_G8x1:=[([w1,w5,w0,w6,w7,w2,w19,w3],[148,19,4,25,5,34,14,1,2,18,6,9,137,30,7,31,23,140,0]),([w1,w5,w0,w6,w7,w2,w11,w3],[141,3,7,23,11,25,4,24,1,6,14,2,20,133,132,55,0]),([w1,w4,w37,w0,w6,w2,w3],[54,9,10,5,2,126,124,3,17,8,21,4,1,38,29,153,15,13,57,134,0]),([w4,w5,w22,w0,w9,w6,w2,w3],[131,42,2,7,6,14,20,8,1,133,3,26,33,16,0]),([w1,w4,w5,w0,w6,w49,w2,w3],[138,18,3,2,47,17,6,15,27,5,9,10,13,136,1,26,58]),([w1,w21,w5,w0,w6,w7,w2,w3],[167,31,1,4,39,14,25,7,19,5,10,41,2,13,23,145,55,0]),([w4,w5,w0,w16,w6,w2,w12,w3],[2,150,41,14,1,30,5,7,145,3,24,9,11,8,27,56]),([w1,w4,w5,w0,w6,w2,w89,w3],[135,2,34,5,17,4,21,1,39,8,30,38,139,18,54,56,156,143,0]),([w1,w4,w5,w0,w6,w2,w34,w3],[156,2,18,35,3,1,38,5,4,8,17,54,6,29,133,56,158,0]),([w1,w5,w0,w6,w7,w2,w91,w3],[139,4,3,1,11,25,23,7,13,6,2,32,9,134,10,62,136,0]),([w4,w5,w0,w9,w16,w6,w2,w3],[135,2,22,5,14,7,1,8,15,11,141,3,33,16,56,0]),([w1,w20,w5,w0,w6,w7,w2,w3],[146,6,20,1,4,3,25,54,5,11,7,15,10,2,18,13,23,55,152,0]),([w1,w4,w5,w0,w6,w31,w2,w3],[160,21,6,24,1,12,13,5,54,11,134,3,9,32,67,55,0]),([w1,w4,w5,w0,w6,w2,w18,w11,w3],[2,17,5,3,1,4,8,35,7,32,6,54,29,134,138,133,0]),([w1,w4,w5,w6,w26,w2,w11,w3],[133,12,6,1,24,18,19,7,40,16,3,4,27,37,20,55,132,141,0]),([w1,w4,w5,w22,w6,w2,w11,w3],[133,12,6,1,35,2,18,19,8,4,5,7,31,3,9,132,141,0])]
noncomputable def mtop_G8x2:=[([w1,w39,w5,w0,w6,w7,w2,w3],[130,4,42,25,14,11,10,3,7,1,15,9,2,22,13,23,137,54,55,140,0]),([w1,w4,w0,w6,w8,w50,w2,w3],[143,12,10,1,18,16,11,13,9,28,7,2,15,140,3,64,0]),([w1,w4,w5,w0,w6,w33,w2,w3],[139,4,25,13,5,11,12,1,3,10,2,15,9,130,22,23,54,58,131,0]),([w1,w4,w0,w16,w6,w8,w2,w3],[159,12,10,1,9,28,17,5,7,2,15,13,3,140,16,55,54,0]),([w1,w4,w5,w30,w6,w2,w3],[54,21,10,5,2,81,80,12,4,3,8,7,1,11,22,29,15,141,13,131,137,0]),([w1,w4,w5,w16,w6,w2,w11,w3],[150,2,19,5,12,8,1,20,9,141,7,54,24,31]),([w4,w5,w0,w6,w2,w12,w18,w3],[2,18,138,3,1,5,7,43,11,4,27,134,6,35,8,56,146,0])]
noncomputable def mtop_G8x3:=[([w1,w4,w5,w0,w16,w6,w2,w10,w3],[12,1,34,5,11,8,7,41,3,9,159,145,55,148,141,131]),([w1,w4,w39,w0,w6,w2,w19,w3],[135,2,5,18,12,11,8,30,4,1,39,3,137,54,0]),([w4,w5,w13,w0,w9,w6,w2,w3],[2,135,15,5,17,4,1,22,8,9,130,14,3,33,16,147,0]),([w1,w5,w0,w6,w74,w7,w2,w3],[160,9,6,1,24,19,52,25,14,4,16,2,3,23,134,55,130,138,0]),([w1,w4,w0,w8,w2,w10,w3],[3,4,34,2,1,14,55,76,7,9,6,11,16,149,5,66,40,53,132,134,137,0]),([w1,w4,w5,w67,w0,w6,w2,w3],[131,37,5,32,17,18,3,8,1,6,7,10,146,2,56,61,54,142,133,0])]
noncomputable def mtop_G8x4:=[([w1,w5,w0,w15,w6,w2,w18,w3],[135,2,17,5,43,3,18,8,1,14,9,153,6,20,138,61,0]),([w1,w4,w0,w6,w8,w33,w2,w3],[143,4,16,17,28,13,3,14,10,2,1,15,9,130,23,64,167,136,0]),([w4,w5,w0,w9,w6,w2,w18,w3],[135,2,17,16,3,32,9,1,8,6,134,7,33,0]),([w4,w5,w22,w0,w6,w2,w12,w3],[42,2,138,18,3,7,1,132,14,6,35,9,8,27,0]),([w1,w5,w40,w0,w6,w7,w2,w3],[146,6,20,1,19,4,3,25,7,5,2,15,10,22,13,23,148,55,54,160,0]),([w1,w4,w5,w0,w6,w50,w2,w3],[138,18,2,16,17,3,7,15,27,1,9,10,13,140,14,22,58]),([w1,w4,w22,w0,w6,w8,w2,w3],[136,12,6,42,11,28,9,10,7,13,16,3,2,1,20,132,140,55,0]),([w1,w4,w5,w0,w6,w32,w2,w3],[130,4,12,10,1,3,7,21,13,5,11,137,22,162,65,55,0]),([w1,w4,w5,w0,w30,w6,w2,w3],[135,2,5,10,12,11,1,8,3,7,15,29,141,22,54,56,145,0]),([w1,w4,w22,w0,w24,w6,w2,w3],[131,42,2,17,14,10,6,8,1,21,132,9,3,7,26,20,0]),([w1,w4,w5,w0,w24,w6,w2,w3],[131,2,19,5,22,12,18,1,8,9,7,138,140,10,20]),([w1,w4,w5,w13,w0,w6,w2,w11,w3],[2,17,5,24,1,4,3,8,20,14,31,54,29,130,138,0]),([w1,w4,w5,w13,w0,w6,w2,w10,w3],[21,34,1,5,11,4,8,12,3,139,151,55,168,135,0]),([w1,w5,w0,w15,w6,w7,w2,w3],[163,3,2,23,11,14,6,13,25,1,15,9,136,10,55,54,0])]
noncomputable def mtop_G8x5:=[([w1,w4,w5,w0,w6,w25,w2,w3],[130,4,38,1,13,39,21,2,16,10,17,15,103,55,135,57,151,136,0]),([w1,w38,w5,w0,w6,w2,w18,w3],[134,3,18,2,1,43,38,12,32,54,8,5,9,29,153,142,0]),([w4,w5,w22,w0,w46,w6,w2,w3],[42,2,131,12,6,20,21,8,1,132,7,3,26,9,10,0]),([w1,w4,w5,w0,w6,w73,w2,w3],[136,6,38,21,1,13,4,3,25,16,54,17,10,158,58,55,0]),([w1,w4,w5,w0,w150,w6,w2,w3],[142,2,5,17,18,3,43,8,1,6,13,14,9,139,31,56,61,57,59,154,143,0]),([w1,w4,w0,w6,w8,w2,w18,w3],[149,18,17,16,2,6,32,28,1,9,34,7,134,3,10,136,0]),([w1,w4,w5,w0,w6,w76,w2,w3],[145,7,39,10,1,4,12,21,13,16,54,19,28,173,58,55,0]),([w1,w4,w5,w0,w6,w17,w2,w3],[136,12,6,10,1,9,19,18,13,5,7,3,132,26,20,60,140,0]),([w1,w14,w5,w0,w6,w7,w2,w3],[148,4,22,1,19,25,5,9,7,2,15,13,130,39,10,23,57,55,136,0]),([w1,w38,w5,w0,w6,w7,w2,w3],[134,3,9,16,24,25,54,11,13,14,5,2,6,4,23,55,136,142,0])]
noncomputable def mtop_G8x6:=[([w1,w4,w0,w6,w8,w2,w11,w3],[133,12,6,11,16,4,28,24,1,7,3,2,20,141,132,55,0]),([w1,w4,w0,w6,w8,w2,w93,w3],[143,4,12,1,30,11,28,16,6,2,13,9,137,7,31,64,140,0]),([w1,w4,w0,w6,w8,w2,w19,w3],[137,18,12,30,1,6,2,16,17,4,28,31,7,34,55,139,54,140,0]),([w1,w5,w13,w0,w6,w2,w18,w3],[135,2,18,34,5,17,1,3,8,4,10,143,38,54,156]),([w1,w5,w0,w16,w6,w7,w2,w3],[148,19,25,5,22,14,2,7,1,41,9,15,13,140,10,23]),([w1,w4,w5,w0,w15,w6,w2,w10,w3],[3,34,1,5,11,8,6,18,12,9,163,146,55,149,133,142]),([w4,w5,w0,w9,w6,w2,w19,w3],[135,2,19,16,14,4,1,22,8,6,31,137,9,33,0]),([w4,w5,w0,w9,w6,w2,w11,w3],[133,6,14,1,20,2,7,8,3,16,4,141,15,33,58,56,0]),([w1,w4,w5,w0,w72,w6,w2,w3],[131,2,5,19,10,12,6,8,1,21,15,132,3,9,57,56]),([w1,w14,w13,w0,w6,w2,w3],[54,9,10,5,2,106,105,12,17,8,21,4,1,38,22,29,15,13,131,130,0]),([w1,w4,w0,w16,w6,w2,w19,w3],[135,2,19,5,30,12,41,8,1,31,3,9,157,7,150,63,0]),([w14,w4,w5,w0,w9,w6,w2,w3],[135,2,51,22,5,4,1,8,9,15,130,33,16,147,0]),([w38,w4,w5,w0,w9,w6,w2,w3],[147,2,16,11,3,4,26,1,8,134,9,32,6,14,33,56,0])]
noncomputable def mtop_G8x7:=[([w1,w5,w13,w0,w6,w7,w2,w3],[148,4,25,13,5,11,14,1,3,10,2,54,9,130,22,15,23,55,131]),([w1,w5,w0,w7,w2,w10,w3],[4,3,1,52,2,14,55,114,6,9,7,11,23,148,5,68,13,37,132,137,134,0]),([w1,w4,w5,w0,w7,w2,w10,w3],[163,4,3,2,34,1,6,5,11,9,8,55,36,23,68,133,57,134,0]),([w1,w4,w5,w0,w6,w77,w2,w3],[130,4,12,1,3,10,27,7,2,5,15,36,11,9,22,152,55,54,59,140,0]),([w1,w36,w5,w0,w6,w2,w3],[54,9,30,5,2,89,87,19,8,14,7,21,4,1,29,157,15,13,56,137,0]),([w1,w27,w5,w0,w6,w2,w3],[54,37,20,5,93,86,3,6,4,8,14,18,1,132,11,24,7,2,13,56,0]),([w4,w39,w5,w0,w6,w2,w12,w3],[42,2,9,144,14,7,1,27,3,137,4,30,24,11,8,145,0]),([w1,w4,w13,w0,w6,w2,w19,w3],[135,2,34,5,17,18,3,1,8,4,30,54,139,156]),([w1,w14,w5,w0,w15,w6,w2,w3],[131,2,5,22,19,8,21,1,39,13,149,12,9,17,10,15,57,172,0]),([w1,w14,w4,w5,w0,w6,w2,w11,w3],[51,2,5,24,1,4,8,135,29,57,130,133,138,150,0]),([w1,w14,w4,w5,w0,w6,w2,w10,w3],[21,17,5,34,1,4,8,139,19,151,135,55,143,0]),([w1,w4,w5,w29,w6,w2,w3],[54,21,24,5,2,119,118,12,6,13,3,4,1,11,8,20,29,133,142,134,0]),([w1,w4,w5,w0,w17,w2,w3],[2,18,3,12,10,1,60,95,6,9,7,135,13,17,20,5,19,26,133,55,142,140,132,0]),([w1,w4,w28,w0,w6,w2,w3],[54,10,4,40,5,74,12,8,3,11,6,132,18,1,2,7,13,75,0])]
noncomputable def mtop_G8x8:=[([w4,w21,w5,w0,w6,w2,w12,w3],[40,144,44,5,19,7,1,14,41,145,2,10,4,8,27,56]),([w1,w4,w0,w6,w77,w8,w2,w3],[130,4,12,1,53,28,3,7,42,11,15,9,10,2,16,137,162,55,0]),([w1,w4,w5,w0,w32,w2,w3],[54,9,10,5,2,83,65,12,3,7,21,4,1,13,11,22,29,15,166,55,131,137,0]),([w1,w4,w5,w0,w6,w2,w19,w11,w3],[2,19,5,12,1,4,8,44,7,54,50,29,137,150,141,0]),([w1,w14,w4,w0,w16,w6,w2,w3],[131,2,5,22,17,8,21,1,38,15,148,3,9,19,10,13,54,175,0]),([w1,w14,w4,w0,w6,w8,w2,w3],[149,4,22,1,17,28,5,9,6,2,13,130,38,10,15,16,54,55,136,0]),([w1,w38,w4,w0,w6,w8,w2,w3],[134,9,3,16,28,11,24,6,12,13,5,4,54,2,32,55,136,130,0]),([w4,w5,w0,w6,w2,w11,w54,w3],[2,133,6,14,1,20,7,11,8,5,3,4,15,33,141,0]),([w20,w4,w5,w0,w6,w2,w12,w3],[37,144,35,5,17,6,1,3,18,146,24,2,4,8,27,55]),([w1,w4,w5,w0,w6,w167,w2,w3],[136,12,6,1,9,10,2,19,7,27,5,26,36,3,18,20,55,132,60,59,140,0]),([w4,w5,w0,w9,w15,w6,w2,w3],[2,135,26,1,3,17,16,8,6,15,133,14,49,33,9,142,0]),([w1,w60,w4,w0,w6,w8,w2,w3],[149,4,17,16,28,22,9,6,2,13,5,130,54,10,15,0])]
noncomputable def mtop_G8x9:=[([w1,w4,w21,w0,w16,w6,w2,w3],[131,40,31,5,19,12,7,8,1,10,141,3,2,145,0]),([w1,w4,w0,w24,w6,w2,w3],[2,18,3,12,10,1,63,96,6,9,7,135,13,17,20,5,19,26,29,133,8,142,140,132,0]),([w1,w5,w0,w6,w7,w49,w2,w3],[139,3,1,10,18,47,11,6,9,25,15,2,13,136,14,26,62,0]),([w1,w4,w21,w0,w6,w8,w2,w3],[145,7,31,1,4,12,28,10,11,6,5,54,2,18,13,16,55,152,0]),([w1,w4,w5,w0,w153,w6,w2,w3],[131,2,5,17,18,13,3,7,8,1,10,139,9,22,20,56,63,54,59,165,143,0]),([w4,w39,w5,w0,w9,w6,w2,w3],[135,42,2,14,11,4,22,8,1,15,3,130,7,33,16,56,0]),([w4,w5,w0,w15,w6,w2,w12,w3],[2,138,18,3,1,24,5,6,11,27,146,10,12,9,48,8,56]),([w1,w20,w4,w0,w6,w8,w2,w3],[146,20,6,17,5,28,4,3,13,16,38,18,54,10,2,55,130,167,0])]
noncomputable def mtop_G8x10:=[([w1,w5,w42,w0,w6,w2,w3],[54,9,10,5,2,79,78,3,8,7,21,4,1,11,22,14,29,15,166,13,56,131,137,0]),([w4,w21,w5,w0,w9,w6,w2,w3],[45,31,131,5,7,14,1,8,19,161,2,15,6,4,16,0]),([w1,w4,w0,w15,w6,w8,w2,w3],[149,17,16,28,6,9,15,18,2,1,13,3,10,136]),([w1,w20,w5,w0,w15,w6,w2,w3],[131,37,5,20,17,6,3,8,1,133,26,12,10,2,146,142,0]),([w1,w5,w0,w6,w7,w33,w2,w3],[139,4,19,25,5,13,9,1,15,2,23,3,130,14,10,22,62,167,136,0]),([w1,w4,w5,w40,w0,w6,w2,w3],[131,2,5,20,17,6,3,8,1,7,4,15,146,10,29,55,54,142,0]),([w1,w4,w5,w0,w29,w6,w2,w3],[142,24,2,5,3,11,6,1,8,12,20,29,133,26,57,56,146,153,0]),([w1,w4,w5,w41,w0,w6,w2,w3],[131,31,8,5,17,39,14,7,1,2,4,10,145,29,55,54,0]),([w1,w4,w5,w68,w0,w6,w2,w3],[131,40,5,17,10,39,14,8,1,7,41,145,2,26,20,54,56,63,141,0]),([w1,w4,w5,w145,w0,w6,w2,w3],[131,2,5,17,10,14,6,8,1,21,132,3,9,7,26,20,55,60,59,0]),([w20,w4,w5,w0,w9,w6,w2,w3],[46,20,131,5,6,3,1,8,17,15,155,7,2,4,16,147,0]),([w1,w4,w41,w0,w6,w8,w2,w3],[145,7,31,1,17,4,14,10,28,6,5,2,13,16,149,55,54,162,0]),([w1,w4,w39,w0,w6,w8,w2,w3],[130,4,12,1,10,28,3,42,13,11,9,137,2,15,16,54,55,140,131,0])]
noncomputable def mtop_G8x11:=[([w1,w4,w5,w0,w6,w2,w170,w3],[135,2,18,5,11,10,12,8,1,4,3,6,134,56]),([w1,w20,w4,w5,w0,w6,w2,w10,w3],[17,3,5,1,4,6,13,8,18,7,146,158,55,57,0]),([w1,w4,w5,w15,w6,w2,w11,w3],[138,2,17,5,3,8,1,31,9,133,6,54,24,20]),([w1,w4,w5,w0,w6,w2,w171,w3],[130,2,4,12,1,3,10,6,8,5,17,7,21,15,29,54,134]),([w1,w4,w5,w0,w6,w2,w91,w3],[131,17,5,8,32,21,6,2,1,7,3,134,9,10,58,54,0]),([w1,w36,w5,w0,w6,w2,w19,w3],[135,2,19,5,30,4,12,8,1,21,137,39,18,54]),([w1,w27,w5,w0,w6,w2,w11,w3],[37,141,3,7,1,24,4,12,8,5,6,20,11,2,133,54,132,0]),([w1,w4,w37,w0,w6,w2,w18,w3],[135,2,18,17,5,3,8,1,10,4,134,38,54,57]),([w1,w5,w0,w6,w7,w2,w18,w3],[139,18,3,2,7,23,11,1,25,4,34,32,134,10,6,55,136,0]),([w1,w4,w5,w0,w6,w74,w2,w3],[152,9,27,17,5,24,3,1,6,2,14,134,4,32,36,55,57,59,138,136,0]),([w1,w4,w5,w0,w6,w2,w35,w3],[156,2,41,44,12,1,39,5,4,8,19,54,7,29,133,154,56,0]),([w1,w4,w21,w5,w0,w6,w2,w10,w3],[12,19,5,1,4,7,13,8,41,6,145,173,55,54,0]),([w1,w4,w5,w0,w6,w2,w172,w3],[130,12,4,30,1,3,2,8,5,7,19,6,21,15,29,57,134]),([w1,w4,w5,w0,w6,w2,w93,w3],[135,12,30,4,1,19,8,5,2,21,137,6,26,58,57,0]),([w1,w4,w5,w0,w26,w2,w10,w3],[132,3,14,34,37,1,18,36,6,5,55,8,27,7,21,40,16,138,60,0]),([w1,w4,w5,w0,w6,w2,w174,w3],[133,12,6,1,24,21,19,7,8,4,5,40,3,37,31,54,58,144,0]),([w1,w4,w28,w0,w6,w2,w11,w3],[40,133,12,6,1,24,4,3,8,5,7,11,2,20,141,54,132,0]),([w1,w62,w5,w0,w6,w7,w2,w3],[148,4,19,25,5,22,1,9,2,7,15,13,130,39,10,23,54,0])]
noncomputable def mtop_G8x12:=[([w14,w4,w5,w0,w6,w2,w12,w3],[2,144,21,30,1,5,17,4,27,24,151,19,8,55,132,138,150,0]),([w38,w4,w5,w0,w6,w2,w12,w3],[144,21,16,2,3,4,1,43,12,27,11,134,6,24,8,5,146,0]),([w1,w5,w22,w0,w6,w7,w2,w3],[140,3,7,42,11,25,9,6,10,23,14,2,1,20,13,26,132,136,55,0]),([w1,w5,w22,w0,w23,w6,w2,w3],[131,42,2,19,12,6,10,8,1,21,132,9,7,20,26,0]),([w4,w5,w0,w6,w2,w12,w19,w3],[2,150,18,1,7,5,14,9,11,44,27,6,137,30,8,56,145,0]),([w4,w5,w0,w6,w2,w12,w11,w3],[2,132,3,14,1,4,17,35,6,27,5,44,7,19,8,144,56,138,150,0]),([w1,w4,w5,w0,w8,w2,w10,w3],[159,4,2,34,1,14,7,5,11,9,8,55,36,16,66,141,54,137,0]),([w1,w4,w5,w13,w0,w6,w26,w2,w3],[10,5,37,11,18,1,15,3,12,27,40,54,22,13,16,130,55,138,0]),([w1,w4,w5,w0,w31,w2,w3],[54,9,24,5,2,120,67,12,6,13,3,21,1,11,32,29,4,164,55,142,134,0]),([w1,w4,w43,w0,w6,w2,w3],[54,9,30,5,2,117,116,12,8,3,6,21,4,1,11,29,15,164,13,135,134,0])]
noncomputable def mtop_D8:=(BN (BN (BN (BL mtop_G8x0) (BN (BL mtop_G8x1) (BL mtop_G8x2))) (BN (BL mtop_G8x3) (BN (BL mtop_G8x4) (BL mtop_G8x5)))) (BN (BN (BL mtop_G8x6) (BN (BL mtop_G8x7) (BL mtop_G8x8))) (BN (BN (BL mtop_G8x9) (BL mtop_G8x10)) (BN (BL mtop_G8x11) (BL mtop_G8x12)))))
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
theorem mtop_I8 : LevelNT false mtop_T 8 mtop_D8 := (LN (LN (LN (LL mtop_B mtop_W mtop_I7 mtop_C8x0) (LN (LL mtop_B mtop_W mtop_I7 mtop_C8x1) (LL mtop_B mtop_W mtop_I7 mtop_C8x2))) (LN (LL mtop_B mtop_W mtop_I7 mtop_C8x3) (LN (LL mtop_B mtop_W mtop_I7 mtop_C8x4) (LL mtop_B mtop_W mtop_I7 mtop_C8x5)))) (LN (LN (LL mtop_B mtop_W mtop_I7 mtop_C8x6) (LN (LL mtop_B mtop_W mtop_I7 mtop_C8x7) (LL mtop_B mtop_W mtop_I7 mtop_C8x8))) (LN (LN (LL mtop_B mtop_W mtop_I7 mtop_C8x9) (LL mtop_B mtop_W mtop_I7 mtop_C8x10)) (LN (LL mtop_B mtop_W mtop_I7 mtop_C8x11) (LL mtop_B mtop_W mtop_I7 mtop_C8x12)))))
noncomputable def mtop_G9x0:=[([w1,w4,w5,w0,w6,w2,w18,w3],[2,18,17,3,1,34,123,122,135,7,4,6,10,5,134,19,9,8,32,29,54,55,143,153,0]),([w1,w4,w5,w0,w15,w6,w2,w3],[2,17,3,10,5,1,135,18,12,6,13,9,113,8,112,15,149,19,22,29,133,54,55,0]),([w4,w5,w0,w6,w2,w12,w3],[55,30,14,1,4,3,2,101,21,7,6,11,24,8,27,5,0]),([w1,w4,w39,w5,w0,w6,w2,w3],[54,9,10,5,2,84,12,77,3,8,7,21,4,1,11,22,29,15,166,13,56,131,137,0]),([w1,w4,w0,w6,w8,w2,w3],[55,13,7,3,4,1,70,14,11,28,9,6,16,2,15,49,64,0]),([w1,w5,w0,w6,w7,w2,w3],[55,22,4,14,1,6,69,11,3,25,9,7,23,2,15,13,62,0]),([w1,w4,w5,w0,w6,w7,w2,w3],[55,22,4,1,3,69,11,6,9,15,148,25,23,2,54,13,133,62,0]),([w1,w20,w4,w5,w0,w6,w2,w3],[54,37,20,5,110,3,111,6,4,18,17,8,1,133,38,10,2,13,56,0]),([w1,w4,w5,w0,w6,w8,w2,w3],[55,22,14,1,4,70,11,7,9,149,28,16,2,15,54,13,141,64,0]),([w1,w4,w5,w13,w0,w6,w2,w3],[54,9,10,5,2,109,108,12,3,8,21,4,1,11,22,29,15,13,131,56,130,0]),([w4,w5,w0,w9,w6,w2,w3],[55,22,1,7,100,14,6,2,3,4,9,11,8,15,33,16,0]),([w1,w4,w5,w0,w16,w6,w2,w3],[2,19,22,12,5,1,148,41,3,7,9,8,115,15,129,141,17,10,29,13,54,55,131,0]),([w1,w4,w5,w0,w6,w2,w19,w3],[2,19,18,12,1,30,90,71,9,135,6,7,31,8,5,17,139,29,4,34,137,54,55,157,0]),([w1,w4,w5,w0,w6,w2,w11,w3],[2,12,3,1,94,82,4,20,6,8,133,7,17,24,29,5,166,19,31,54,55,164,132,0]),([w1,w4,w5,w0,w6,w2,w10,w3],[55,21,34,1,7,6,72,14,11,3,4,5,8,134,137,132,73,54,0]),([w1,w4,w5,w22,w0,w6,w2,w3],[2,12,3,1,98,97,18,20,6,135,9,7,13,17,5,133,19,8,10,26,29,54,55,142,140,132,0]),([w1,w4,w5,w0,w6,w26,w2,w3],[55,22,14,1,6,18,92,3,11,7,15,16,37,40,133,162,27,21,13,91,54,160,153,157,0]),([w1,w14,w4,w5,w0,w6,w2,w3],[54,9,51,5,10,2,107,8,102,6,4,21,1,7,22,29,15,13,131,130,0]),([w1,w38,w4,w5,w0,w6,w2,w3],[54,9,24,5,2,121,3,99,6,13,12,21,1,11,8,32,29,4,164,56,142,134,0]),([w1,w4,w21,w5,w0,w6,w2,w3],[54,40,31,5,127,12,128,7,4,41,19,8,1,141,39,10,2,13,56,0])]
noncomputable def mtop_D9:=(BL mtop_G9x0)
set_option maxHeartbeats 0 in theorem mtop_C9x0 : K false mtop_T mtop_t 8 mtop_D8 mtop_G9x0 = true := rfl
theorem mtop_I9 : LevelNT false mtop_T 9 mtop_D9 := (LL mtop_B mtop_W mtop_I8 mtop_C9x0)
noncomputable def mtop_G10x0:=[([w1,w4,w5,w0,w6,w2,w3],[2,12,10,4,3,1,59,58,6,21,7,13,17,5,55,19,15,22,29,8,0])]
noncomputable def mtop_D10:=(BL mtop_G10x0)
set_option maxHeartbeats 0 in theorem mtop_C10x0 : K false mtop_T mtop_t 9 mtop_D9 mtop_G10x0 = true := rfl
theorem mtop_I10 : LevelNT false mtop_T 10 mtop_D10 := (LL mtop_B mtop_W mtop_I9 mtop_C10x0)
theorem mtop_L : LowN false mtop_R mtop_T 11 := lowSearchT mtop_B mtop_I10 53 (rfl)
def target (x : Fin 7 → Bool) : Bool := (340282366683150914994459447513992658944 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)
def theInputs : List Sig := rootsW [0,1,2,3,4,5,6]
def graph : Sig := W stop_T
theorem sameT : mtop_T = stop_T := rfl
theorem graph_eq_T : stop_T = 340282366683150914994459447513992658944 := rfl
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

def tableWitness : Circuit := ⟨[⟨.or, [3, 1]⟩, ⟨.or, [3, 5]⟩, ⟨.or, [7, 2]⟩, ⟨.and, [5, 9]⟩, ⟨.or, [8, 0]⟩, ⟨.and, [11, 6]⟩, ⟨.or, [4, 10]⟩, ⟨.and, [8, 1]⟩, ⟨.and, [2, 14]⟩, ⟨.or, [15, 13]⟩, ⟨.and, [16, 12]⟩], 17⟩

set_option maxHeartbeats 0 in
theorem upper : HasCircuitSize 7 target 11 := by
  refine ⟨tableWitness, by simp [FanInTwo, tableWitness], by decide, ?_⟩
  decide +kernel

theorem lower (t : ℕ) (h : HasCircuitSize 7 target t) : 11 ≤ t := by
  by_contra! small
  obtain ⟨C, legal, size, eval⟩ := h
  apply tooSmall
  exact ⟨C, legal, by omega, eval⟩

end PEqualNP.Outside.V_meta_113054__k11

theorem PEqualNP.Outside.V_meta_113054__k11 : (PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (340282366683150914994459447513992658944 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 11 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (340282366683150914994459447513992658944 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 11 ≤ t) :=
  ⟨PEqualNP.Outside.V_meta_113054__k11.upper, PEqualNP.Outside.V_meta_113054__k11.lower⟩
