import PEqualNP.Defs

namespace PEqualNP.Outside.V_meta_112537__k11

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
def w0:=0xf0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0
def w1:=0xaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa
def w2:=0xcccccccccccccccccccccccccccccccc
def w3:=0xff00ff00ff00ff00ff00ff00ff00ff00
def w4:=0xffff0000ffff0000ffff0000ffff0000
def w5:=0xffffffff00000000ffffffff00000000
def w6:=0xa0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0
def w7:=0xc0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0
def w8:=0xf000f000f000f000f000f000f000f0
def w9:=0xf000f000f000f000f000f000f000f000
def w10:=0xaaaa0000aaaa0000aaaa0000aaaa0000
def w11:=0xaaaaaaaa00000000aaaaaaaa00000000
def w12:=0xcccc0000cccc0000cccc0000cccc0000
def w13:=0xcccccccc00000000cccccccc00000000
def w14:=0x88888888888888888888888888888888
def w15:=0x2a2a2a2a2a2a2a2a2a2a2a2a2a2a2a2a
def w16:=0x4c4c4c4c4c4c4c4c4c4c4c4c4c4c4c4c
def w17:=0x80808080808080808080808080808080
def w18:=0xaa00aa00aa00aa00aa00aa00aa00aa00
def w19:=0xaa0aaa0aaa0aaa0aaa0aaa0aaa0aaa0a
def w20:=0xcc00cc00cc00cc00cc00cc00cc00cc00
def w21:=0xcc0ccc0ccc0ccc0ccc0ccc0ccc0ccc0c
def w22:=0x22222222aaaaaaaa22222222aaaaaaaa
def w23:=0x2222aaaa2222aaaa2222aaaa2222aaaa
def w24:=0x44444444cccccccc44444444cccccccc
def w25:=0x4444cccc4444cccc4444cccc4444cccc
def w26:=0xaaaa0000aaaa0000aaaa0000aaaa
def w27:=0xaaaaaaaa00000000aaaaaaaa
def w28:=0xcccccccc00000000cccccccc
def w29:=0xcccc0000cccc0000cccc0000cccc
def w30:=0xaaaa2222aaaa2222aaaa2222aaaa2222
def w31:=0xaaaaaaaa22222222aaaaaaaa22222222
def w32:=0xcccc4444cccc4444cccc4444cccc4444
def w33:=0xcccccccc44444444cccccccc44444444
def w34:=0xf0f00000f0f00000f0f00000f0f00000
def w35:=0xf0f0f0f000000000f0f0f0f000000000
def w36:=0xf0f00000f0f00000f0f00000f0f0000
def w37:=0xf0f0000ffff00000f0f0000ffff0000
def w38:=0xf0f0f0f000000000f0f0f0f00000000
def w39:=0xf0fffff000000000f0fffff00000000
def w40:=0xffff000000000000ffff000000000000
def w41:=0xa000a000a000a000a000a000a000a0
def w42:=0xc000c000c000c000c000c000c000c0
def w43:=0xff000000ff000000ff000000ff0000
def w44:=0xff00ff0000000000ff00ff00000000
def w45:=0xa0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a
def w46:=0xc0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c
def w47:=0x22a222a222a222a222a222a222a222a2
def w48:=0x44c444c444c444c444c444c444c444c4
def w49:=0xffa0ffa0ffa0ffa0ffa0ffa0ffa0ffa0
def w50:=0xffc0ffc0ffc0ffc0ffc0ffc0ffc0ffc0
def w51:=0xfff00000fff00000fff00000fff0000
def w52:=0xfff0fff000000000fff0fff00000000
def w53:=0x50f050f050f050f050f050f050f050f0
def w54:=0x88880000888800008888000088880000
def w55:=0x88888888000000008888888800000000
def w56:=0xa0a0a0a0aaaaaaaaa0a0a0a0aaaaaaaa
def w57:=0xa0a0aaaaa0a0aaaaa0a0aaaaa0a0aaaa
def w58:=0xaaa0aaa0aaa0aaa0aaa0aaa0aaa0aaa0
def w59:=0xc0c0c0c0ccccccccc0c0c0c0cccccccc
def w60:=0xc0c0ccccc0c0ccccc0c0ccccc0c0cccc
def w61:=0xccc0ccc0ccc0ccc0ccc0ccc0ccc0ccc0
def w62:=0xff000000ff000000ff000000ff000000
def w63:=0xff00ff0000000000ff00ff0000000000
def w64:=0xff0fff00ff0fff00ff0fff00ff0fff00
def w65:=0xff0fff0fff00ff00ff0fff0fff00ff00
def w66:=0xffaaff00ffaaff00ffaaff00ffaaff00
def w67:=0xffaaffaaff00ff00ffaaffaaff00ff00
def w68:=0xffccff00ffccff00ffccff00ffccff00
def w69:=0xffccffccff00ff00ffccffccff00ff00
def w70:=0xfff0fff0fff0fff0fff0fff0fff0fff0
def w71:=0xfffff000fffff000fffff000fffff000
def w72:=0xfffffffff000f000fffffffff000f000
def w73:=0xffffffffffffffff0000000000000000
def w74:=0xaa00aa00aa00aa00aa00aa00aa00aa
def w75:=0xcc00cc00cc00cc00cc00cc00cc00cc
def w76:=0xf000f000f000f000f000f000f000f00
def w77:=0x2a2a22222a2a22222a2a22222a2a2222
def w78:=0x2a2a2a2a222222222a2a2a2a22222222
def w79:=0x2f2f0000afaf00002f2f0000afaf0000
def w80:=0x2f2fafaf000000002f2fafaf00000000
def w81:=0x30f030f030f030f030f030f030f030f0
def w82:=0x4c4c44444c4c44444c4c44444c4c4444
def w83:=0x4c4c4c4c444444444c4c4c4c44444444
def w84:=0x4f4f0000cfcf00004f4f0000cfcf0000
def w85:=0x4f4fcfcf000000004f4fcfcf00000000
def w86:=0x50505050505050505050505050505050
def w87:=0x55005500550055005500550055005500
def w88:=0x5f005f005f005f005f005f005f005f00
def w89:=0x77007700770077007700770077007700
def w90:=0x80808080888888888080808088888888
def w91:=0x80808888808088888080888880808888
def w92:=0x88088808880888088808880888088808
def w93:=0xa0a02020a0a02020a0a02020a0a02020
def w94:=0xa0a0a0a020202020a0a0a0a020202020
def w95:=0xa2a2a2a2a2a2a2a2a2a2a2a2a2a2a2a2
def w96:=0xaa00aa00aaaaaaaaaa00aa00aaaaaaaa
def w97:=0xaa00aaaaaa00aaaaaa00aaaaaa00aaaa
def w98:=0xaf0faa00af0faa00af0faa00af0faa00
def w99:=0xaf0faf0faa00aa00af0faf0faa00aa00
def w100:=0xb0b03030b0b03030b0b03030b0b03030
def w101:=0xb0b0b0b030303030b0b0b0b030303030
def w102:=0xbbbb000033330000bbbb000033330000
def w103:=0xbbbb333300000000bbbb333300000000
def w104:=0xc0c04040c0c04040c0c04040c0c04040
def w105:=0xc0c0c0c040404040c0c0c0c040404040
def w106:=0xc4c4c4c4c4c4c4c4c4c4c4c4c4c4c4c4
def w107:=0xcc00cc00cccccccccc00cc00cccccccc
def w108:=0xcc00cccccc00cccccc00cccccc00cccc
def w109:=0xcf0fcc00cf0fcc00cf0fcc00cf0fcc00
def w110:=0xcf0fcf0fcc00cc00cf0fcf0fcc00cc00
def w111:=0xd0d05050d0d05050d0d05050d0d05050
def w112:=0xd0d0d0d050505050d0d0d0d050505050
def w113:=0xdddd000055550000dddd000055550000
def w114:=0xdddd555500000000dddd555500000000
def w115:=0xeeeeaaaacccc0000eeeeaaaacccc0000
def w116:=0xeeeeccccaaaa0000eeeeccccaaaa0000
def w117:=0xf000f000ff00ff00f000f000ff00ff00
def w118:=0xf000ff00f000ff00f000ff00f000ff00
def w119:=0xf300f300f300f300f300f300f300f300
def w120:=0xf500f500f500f500f500f500f500f500
def w121:=0xff0aff0aff0aff0aff0aff0aff0aff0a
def w122:=0xff0cff0cff0cff0cff0cff0cff0cff0c
def w123:=0xffff5050ffff5050ffff5050ffff5050
def w124:=0xffff5500ffff5500ffff5500ffff5500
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
noncomputable def s1_G3x0:=[([w1,w2,w0],[1,3,2,4,5,6])]
noncomputable def s1_D3:=(BL s1_G3x0)
theorem s1_C3x0 : K true s1_T s1_t 2 s1_D2 s1_G3x0 = true := rfl
theorem s1_I3 : LevelNT true s1_T 3 s1_D3 := (LL s1_B s1_W s1_I2 s1_C3x0)
theorem s1_L : LowN true s1_R s1_T 4 := lowSearchT s1_B s1_I3 63 (rfl)
def s2_T : Nat := 0xeae8eae8eae8eae8eae8eae8eae8eae8
def s2_R : List Nat := [0,1,2,3]
def s2_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,1,5),(3,1,9)]
theorem s2_B : baseOK s2_T s2_R s2_E = true := rfl
def s2_Z : List SliceD := [(0xff00ff00ff00ff00ff00ff00ff00ff,4,[0,1,2])]
theorem s2_Y : ∀ s ∈ s2_Z, SliceN true s2_R s2_T s := by
  unfold s2_Z
  simp only [List.forall_mem_cons]
  exact ⟨mkSlice (w:=0) s2_B s1_B s1_L rfl,by simp⟩
def s2_C : RTree (Nat × List (Nat × Nat × Nat)) := (RL (0,[]))
def s2_t : Tabs := (1,0,s2_C.map (mkCut true s2_Z),RE,RE)
theorem s2_W : TabsP true s2_R s2_T s2_t := ⟨cutsGoodT s2_Y (rfl),RTree.allB_ok (rfl),RTree.allB_ok (rfl)⟩
noncomputable def s2_D3 : BTree StP := BL []
theorem s2_I3 : LevelNT true s2_T 3 s2_D3 := levelEmpty
noncomputable def s2_G4x0:=[([w1,w2,w0,w3],[1])]
noncomputable def s2_D4:=(BL s2_G4x0)
theorem s2_C4x0 : K true s2_T s2_t 3 s2_D3 s2_G4x0 = true := rfl
theorem s2_I4 : LevelNT true s2_T 4 s2_D4 := (LL s2_B s2_W s2_I3 s2_C4x0)
theorem s2_L : LowN true s2_R s2_T 5 := lowSearchT s2_B s2_I4 5 (rfl)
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
noncomputable def s3_G3x0:=[([w1,w2,w0,w3],[1,2,4,5,8,3,6,7,9])]
noncomputable def s3_D3:=(BL s3_G3x0)
theorem s3_C3x0 : K true s3_T s3_t 2 s3_D2 s3_G3x0 = true := rfl
theorem s3_I3 : LevelNT true s3_T 3 s3_D3 := (LL s3_B s3_W s3_I2 s3_C3x0)
theorem s3_L : LowN true s3_R s3_T 4 := lowSearchT s3_B s3_I3 5 (rfl)
def s4_T : Nat := 0xa880a880a880a880a880a880a880a880
def s4_R : List Nat := [0,1,2,3]
def s4_E : List (Nat × Nat × Nat) := [(0,6,7),(1,5,7),(2,3,7),(3,3,11)]
theorem s4_B : baseOK s4_T s4_R s4_E = true := rfl
def s4_Z : List SliceD := [(0xaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa,4,[1,2,3])]
theorem s4_Y : ∀ s ∈ s4_Z, SliceN true s4_R s4_T s := by
  unfold s4_Z
  simp only [List.forall_mem_cons]
  exact ⟨mkSlice (w:=1) s4_B s1_B s1_L rfl,by simp⟩
def s4_C : RTree (Nat × List (Nat × Nat × Nat)) := (RL (0,[]))
def s4_t : Tabs := (1,0,s4_C.map (mkCut true s4_Z),RE,RE)
theorem s4_W : TabsP true s4_R s4_T s4_t := ⟨cutsGoodT s4_Y (rfl),RTree.allB_ok (rfl),RTree.allB_ok (rfl)⟩
noncomputable def s4_D3 : BTree StP := BL []
theorem s4_I3 : LevelNT true s4_T 3 s4_D3 := levelEmpty
noncomputable def s4_G4x0:=[([w1,w2,w0,w3],[1])]
noncomputable def s4_D4:=(BL s4_G4x0)
theorem s4_C4x0 : K true s4_T s4_t 3 s4_D3 s4_G4x0 = true := rfl
theorem s4_I4 : LevelNT true s4_T 4 s4_D4 := (LL s4_B s4_W s4_I3 s4_C4x0)
theorem s4_L : LowN true s4_R s4_T 5 := lowSearchT s4_B s4_I4 5 (rfl)
def s5_T : Nat := 0xeaaac880eaaac880eaaac880eaaac880
def s5_R : List Nat := [0,1,2,3,4]
def s5_E : List (Nat × Nat × Nat) := [(0,6,7),(1,5,7),(2,3,7),(3,3,11),(4,1,17)]
theorem s5_B : baseOK s5_T s5_R s5_E = true := rfl
def s5_Z : List SliceD := [(0xcccccccccccccccccccccccccccccccc,5,[0,2,3,4]),(0xff00ff00ff00ff00ff00ff00ff00ff00,4,[0,1,2,4]),(0xf0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0,4,[0,1,3,4]),(0xffff0000ffff0000ffff0000ffff,5,[1,0,2,3])]
theorem s5_Y : ∀ s ∈ s5_Z, SliceN true s5_R s5_T s := by
  unfold s5_Z
  simp only [List.forall_mem_cons]
  exact ⟨mkSlice (w:=2) s5_B s2_B s2_L rfl,mkSlice (w:=8) s5_B s3_B s3_L rfl,mkSlice (w:=4) s5_B s3_B s3_L rfl,mkSlice (w:=0) s5_B s4_B s4_L rfl,by simp⟩
def s5_C : RTree (Nat × List (Nat × Nat × Nat)) := (RN (RN (RN (RL (1,[])) (RL (0,[(2,0,3)]))) (RL (3,[]))) (RN (RL (2,[])) (RL (0,[]))))
def s5_t : Tabs := (5,23,s5_C.map (mkCut true s5_Z),(RN (RN (RN (RN (RN (RL (7,5)) (RL (7,2))) (RL (17,3))) (RN (RN (RL (14,10)) (RL (25,24))) (RL (7,6)))) (RN (RN (RN (RL (11,9)) (RL (11,2))) (RL (17,9))) (RN (RN (RL (11,3)) (RL (29,13))) (RL (17,13))))) (RN (RN (RN (RN (RL (17,16)) (RL (25,9))) (RL (14,6))) (RN (RN (RL (7,3)) (RL (29,28))) (RL (21,5)))) (RN (RN (RN (RL (14,12)) (RL (21,20))) (RL (11,10))) (RN (RL (17,1)) (RL (17,20)))))),RE)
theorem s5_W : TabsP true s5_R s5_T s5_t := ⟨cutsGoodT s5_Y (rfl),RTree.allB_ok (rfl),RTree.allB_ok (rfl)⟩
noncomputable def s5_D3 : BTree StP := BL []
theorem s5_I3 : LevelNT true s5_T 3 s5_D3 := levelEmpty
noncomputable def s5_G4x0:=[([w1,w2,w0,w3,w123],[2,1,6,4,7,10,12,17,3,5,25]),([w53,w1,w2,w3,w4],[3,6,14,2,7,12,1,8,9,11,24]),([w1,w2,w0,w3,w124],[2,1,7,13,5,4,6,19,3,8,26]),([w88,w1,w2,w0,w4],[2,1,6,12,7,8,5,3,11,9,15])]
noncomputable def s5_D4:=(BL s5_G4x0)
set_option maxHeartbeats 0 in theorem s5_C4x0 : K true s5_T s5_t 3 s5_D3 s5_G4x0 = true := rfl
theorem s5_I4 : LevelNT true s5_T 4 s5_D4 := (LL s5_B s5_W s5_I3 s5_C4x0)
noncomputable def s5_G5x0:=[([w18,w1,w2,w0,w3,w4],[4,5,18,3,14,6,13,1,24,7,2,9,25,0]),([w86,w1,w2,w0,w3,w4],[1,7,8,10,4,2,3,25,5,12,9,11,26,0]),([w6,w1,w2,w0,w3,w4],[4,7,8,1,14,10,5,2,13,6,16,12,3,9,11,24,0]),([w26,w1,w2,w0,w3],[4,5,10,1,6,7,8,2,3,28,20,21,26,25,24]),([w1,w2,w9,w0,w3,w4],[4,2,8,22,23,1,3,13,9,24,25]),([w87,w1,w2,w0,w3,w4],[1,6,8,4,5,2,24,10,13,3,9,14,26,0])]
noncomputable def s5_D5:=(BL s5_G5x0)
set_option maxHeartbeats 0 in theorem s5_C5x0 : K true s5_T s5_t 4 s5_D4 s5_G5x0 = true := rfl
theorem s5_I5 : LevelNT true s5_T 5 s5_D5 := (LL s5_B s5_W s5_I4 s5_C5x0)
noncomputable def s5_G6x0:=[([w1,w2,w0,w3,w4],[2,27,8,5,10,26,6,4,7,1,25,24,3,14,11,0])]
noncomputable def s5_D6:=(BL s5_G6x0)
theorem s5_C6x0 : K true s5_T s5_t 5 s5_D5 s5_G6x0 = true := rfl
theorem s5_I6 : LevelNT true s5_T 6 s5_D6 := (LL s5_B s5_W s5_I5 s5_C6x0)
theorem s5_L : LowN true s5_R s5_T 7 := lowSearchT s5_B s5_I6 48 (rfl)
def s6_T : Nat := 0xe8a8e8a8e8a8e8a8e8a8e8a8e8a8e8a8
def s6_R : List Nat := [0,1,2,3]
def s6_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,1,5),(3,6,14)]
theorem s6_B : baseOK s6_T s6_R s6_E = true := rfl
def s6_Z : List SliceD := [(0xff00ff00ff00ff00ff00ff00ff00ff00,4,[0,1,2])]
theorem s6_Y : ∀ s ∈ s6_Z, SliceN true s6_R s6_T s := by
  unfold s6_Z
  simp only [List.forall_mem_cons]
  exact ⟨mkSlice (w:=8) s6_B s1_B s1_L rfl,by simp⟩
def s6_C : RTree (Nat × List (Nat × Nat × Nat)) := (RL (0,[]))
def s6_t : Tabs := (1,0,s6_C.map (mkCut true s6_Z),RE,RE)
theorem s6_W : TabsP true s6_R s6_T s6_t := ⟨cutsGoodT s6_Y (rfl),RTree.allB_ok (rfl),RTree.allB_ok (rfl)⟩
noncomputable def s6_D3 : BTree StP := BL []
theorem s6_I3 : LevelNT true s6_T 3 s6_D3 := levelEmpty
noncomputable def s6_G4x0:=[([w1,w2,w0,w3],[1])]
noncomputable def s6_D4:=(BL s6_G4x0)
theorem s6_C4x0 : K true s6_T s6_t 3 s6_D3 s6_G4x0 = true := rfl
theorem s6_I4 : LevelNT true s6_T 4 s6_D4 := (LL s6_B s6_W s6_I3 s6_C4x0)
theorem s6_L : LowN true s6_R s6_T 5 := lowSearchT s6_B s6_I4 5 (rfl)
def s7_T : Nat := 0xe888e888e888e888e888e888e888e888
def s7_R : List Nat := [0,1,2,3]
def s7_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,9,13),(3,5,13)]
theorem s7_B : baseOK s7_T s7_R s7_E = true := rfl
def s7_Z : List SliceD := [(0xf0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0,4,[0,1,3])]
theorem s7_Y : ∀ s ∈ s7_Z, SliceN true s7_R s7_T s := by
  unfold s7_Z
  simp only [List.forall_mem_cons]
  exact ⟨mkSlice (w:=4) s7_B s1_B s1_L rfl,by simp⟩
def s7_C : RTree (Nat × List (Nat × Nat × Nat)) := (RL (0,[]))
def s7_t : Tabs := (1,0,s7_C.map (mkCut true s7_Z),RE,RE)
theorem s7_W : TabsP true s7_R s7_T s7_t := ⟨cutsGoodT s7_Y (rfl),RTree.allB_ok (rfl),RTree.allB_ok (rfl)⟩
noncomputable def s7_D3 : BTree StP := BL []
theorem s7_I3 : LevelNT true s7_T 3 s7_D3 := levelEmpty
noncomputable def s7_G4x0:=[([w1,w2,w0,w3],[1])]
noncomputable def s7_D4:=(BL s7_G4x0)
theorem s7_C4x0 : K true s7_T s7_t 3 s7_D3 s7_G4x0 = true := rfl
theorem s7_I4 : LevelNT true s7_T 4 s7_D4 := (LL s7_B s7_W s7_I3 s7_C4x0)
theorem s7_L : LowN true s7_R s7_T 5 := lowSearchT s7_B s7_I4 5 (rfl)
def s8_T : Nat := 0xe888e080e888e080e888e080e888e080
def s8_R : List Nat := [0,1,2,3,4]
def s8_E : List (Nat × Nat × Nat) := [(0,6,7),(1,5,7),(2,3,7),(3,5,13),(4,3,19)]
theorem s8_B : baseOK s8_T s8_R s8_E = true := rfl
def s8_Z : List SliceD := [(0xff00ff00ff00ff00ff00ff00ff00ff00,5,[2,0,1,4]),(0xffff0000ffff0000ffff0000ffff,5,[2,0,1,3]),(0xffff0000ffff0000ffff0000ffff0000,5,[0,1,2,3]),(0xcccccccccccccccccccccccccccccccc,4,[0,2,3,4]),(0xaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa,4,[1,2,3,4]),(0xf0f00000f0f00000f0f00000f0f0,4,[0,1,3])]
theorem s8_Y : ∀ s ∈ s8_Z, SliceN true s8_R s8_T s := by
  unfold s8_Z
  simp only [List.forall_mem_cons]
  exact ⟨mkSlice (w:=8) s8_B s6_B s6_L rfl,mkSlice (w:=0) s8_B s4_B s4_L rfl,mkSlice (w:=16) s8_B s7_B s7_L rfl,mkSlice (w:=2) s8_B s3_B s3_L rfl,mkSlice (w:=1) s8_B s3_B s3_L rfl,mkSlice (w:=4) s8_B s1_B s1_L rfl,by simp⟩
def s8_C : RTree (Nat × List (Nat × Nat × Nat)) := (RN (RN (RN (RL (0,[])) (RL (4,[]))) (RL (3,[]))) (RN (RN (RL (2,[])) (RL (5,[]))) (RL (1,[]))))
def s8_t : Tabs := (6,17,s8_C.map (mkCut true s8_Z),(RN (RN (RN (RN (RN (RL (14,12)) (RL (19,11))) (RL (14,10))) (RN (RL (13,5)) (RL (30,28)))) (RN (RN (RL (13,9)) (RL (13,25))) (RN (RL (7,6)) (RL (19,3))))) (RN (RN (RN (RL (7,5)) (RL (19,18))) (RN (RL (13,12)) (RL (29,28)))) (RN (RN (RL (7,3)) (RL (14,6))) (RN (RL (13,21)) (RL (19,17)))))),RE)
theorem s8_W : TabsP true s8_R s8_T s8_t := ⟨cutsGoodT s8_Y (rfl),RTree.allB_ok (rfl),RTree.allB_ok (rfl)⟩
noncomputable def s8_D3 : BTree StP := BL []
theorem s8_I3 : LevelNT true s8_T 3 s8_D3 := levelEmpty
noncomputable def s8_G4x0:=[([w89,w1,w2,w0,w4],[7,2,4,5,17,6,3,10,1,8,16,11])]
noncomputable def s8_D4:=(BL s8_G4x0)
theorem s8_C4x0 : K true s8_T s8_t 3 s8_D3 s8_G4x0 = true := rfl
theorem s8_I4 : LevelNT true s8_T 4 s8_D4 := (LL s8_B s8_W s8_I3 s8_C4x0)
noncomputable def s8_G5x0:=[([w14,w1,w2,w0,w3,w4],[3,5,15,4,6,12,1,7,2,9,14,13,11,8,18,21,19,20,0])]
noncomputable def s8_D5:=(BL s8_G5x0)
theorem s8_C5x0 : K true s8_T s8_t 4 s8_D4 s8_G5x0 = true := rfl
theorem s8_I5 : LevelNT true s8_T 5 s8_D5 := (LL s8_B s8_W s8_I4 s8_C5x0)
noncomputable def s8_G6x0:=[([w1,w2,w0,w3,w4],[23,10,18,4,2,6,19,1,12,3,5,9,20,22,0])]
noncomputable def s8_D6:=(BL s8_G6x0)
theorem s8_C6x0 : K true s8_T s8_t 5 s8_D5 s8_G6x0 = true := rfl
theorem s8_I6 : LevelNT true s8_T 6 s8_D6 := (LL s8_B s8_W s8_I5 s8_C6x0)
theorem s8_L : LowN true s8_R s8_T 7 := lowSearchT s8_B s8_I6 48 (rfl)
def s9_T : Nat := 0xe8a8a8a8e8a8a8a8e8a8a8a8e8a8a8a8
def s9_R : List Nat := [0,1,2,3,4]
def s9_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,1,5),(3,22,30),(4,14,30)]
theorem s9_B : baseOK s9_T s9_R s9_E = true := rfl
def s9_Z : List SliceD := [(0xffff0000ffff0000ffff0000ffff0000,5,[0,1,2,3])]
theorem s9_Y : ∀ s ∈ s9_Z, SliceN true s9_R s9_T s := by
  unfold s9_Z
  simp only [List.forall_mem_cons]
  exact ⟨mkSlice (w:=16) s9_B s6_B s6_L rfl,by simp⟩
def s9_C : RTree (Nat × List (Nat × Nat × Nat)) := (RL (0,[]))
def s9_t : Tabs := (1,0,s9_C.map (mkCut true s9_Z),RE,RE)
theorem s9_W : TabsP true s9_R s9_T s9_t := ⟨cutsGoodT s9_Y (rfl),RTree.allB_ok (rfl),RTree.allB_ok (rfl)⟩
noncomputable def s9_D4 : BTree StP := BL []
theorem s9_I4 : LevelNT true s9_T 4 s9_D4 := levelEmpty
noncomputable def s9_G5x0:=[([w1,w2,w0,w3,w4],[1])]
noncomputable def s9_D5:=(BL s9_G5x0)
theorem s9_C5x0 : K true s9_T s9_t 4 s9_D4 s9_G5x0 = true := rfl
theorem s9_I5 : LevelNT true s9_T 5 s9_D5 := (LL s9_B s9_W s9_I4 s9_C5x0)
theorem s9_L : LowN true s9_R s9_T 6 := lowSearchT s9_B s9_I5 48 (rfl)
def s10_T : Nat := 0xe8e8e8a8e8e8e8a8e8e8e8a8e8e8e8a8
def s10_R : List Nat := [0,1,2,3,4]
def s10_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,1,5),(3,6,14),(4,6,22)]
theorem s10_B : baseOK s10_T s10_R s10_E = true := rfl
def s10_Z : List SliceD := [(0xffff0000ffff0000ffff0000ffff,5,[0,1,2,3])]
theorem s10_Y : ∀ s ∈ s10_Z, SliceN true s10_R s10_T s := by
  unfold s10_Z
  simp only [List.forall_mem_cons]
  exact ⟨mkSlice (w:=0) s10_B s6_B s6_L rfl,by simp⟩
def s10_C : RTree (Nat × List (Nat × Nat × Nat)) := (RL (0,[]))
def s10_t : Tabs := (1,0,s10_C.map (mkCut true s10_Z),RE,RE)
theorem s10_W : TabsP true s10_R s10_T s10_t := ⟨cutsGoodT s10_Y (rfl),RTree.allB_ok (rfl),RTree.allB_ok (rfl)⟩
noncomputable def s10_D4 : BTree StP := BL []
theorem s10_I4 : LevelNT true s10_T 4 s10_D4 := levelEmpty
noncomputable def s10_G5x0:=[([w1,w2,w0,w3,w4],[1])]
noncomputable def s10_D5:=(BL s10_G5x0)
theorem s10_C5x0 : K true s10_T s10_t 4 s10_D4 s10_G5x0 = true := rfl
theorem s10_I5 : LevelNT true s10_T 5 s10_D5 := (LL s10_B s10_W s10_I4 s10_C5x0)
theorem s10_L : LowN true s10_R s10_T 6 := lowSearchT s10_B s10_I5 48 (rfl)
def s11_T : Nat := 0xa8808880a8808880a8808880a8808880
def s11_R : List Nat := [0,1,2,3,4]
def s11_E : List (Nat × Nat × Nat) := [(0,6,7),(1,5,7),(2,3,7),(3,3,11),(4,13,29)]
theorem s11_B : baseOK s11_T s11_R s11_E = true := rfl
def s11_Z : List SliceD := [(0xffff0000ffff0000ffff0000ffff0000,5,[0,1,2,3])]
theorem s11_Y : ∀ s ∈ s11_Z, SliceN true s11_R s11_T s := by
  unfold s11_Z
  simp only [List.forall_mem_cons]
  exact ⟨mkSlice (w:=16) s11_B s4_B s4_L rfl,by simp⟩
def s11_C : RTree (Nat × List (Nat × Nat × Nat)) := (RL (0,[]))
def s11_t : Tabs := (1,0,s11_C.map (mkCut true s11_Z),RE,RE)
theorem s11_W : TabsP true s11_R s11_T s11_t := ⟨cutsGoodT s11_Y (rfl),RTree.allB_ok (rfl),RTree.allB_ok (rfl)⟩
noncomputable def s11_D4 : BTree StP := BL []
theorem s11_I4 : LevelNT true s11_T 4 s11_D4 := levelEmpty
noncomputable def s11_G5x0:=[([w1,w2,w0,w3,w4],[1])]
noncomputable def s11_D5:=(BL s11_G5x0)
theorem s11_C5x0 : K true s11_T s11_t 4 s11_D4 s11_G5x0 = true := rfl
theorem s11_I5 : LevelNT true s11_T 5 s11_D5 := (LL s11_B s11_W s11_I4 s11_C5x0)
theorem s11_L : LowN true s11_R s11_T 6 := lowSearchT s11_B s11_I5 48 (rfl)
def s12_T : Nat := 0xe888e080e080e000e888e080e080e000
def s12_R : List Nat := [0,1,2,3,4,5]
def s12_E : List (Nat × Nat × Nat) := [(0,12,13),(1,12,14),(2,9,13),(3,5,13),(4,7,23),(5,7,39)]
theorem s12_B : baseOK s12_T s12_R s12_E = true := rfl
def s12_Z : List SliceD := [(0xaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa,7,[2,1,4,5,3]),(0xcccccccccccccccccccccccccccccccc,7,[2,0,4,5,3]),(0xffff0000ffff0000ffff0000ffff0000,7,[0,1,2,3,5]),(0xffffffff00000000ffffffff00000000,7,[0,1,2,3,4]),(0xf0f0f0f000000000f0f0f0f0,5,[3,0,1,4]),(0xf0f00000f0f00000f0f00000f0f0,5,[3,0,1,5]),(0xcccccccc00000000cccccccc00000000,4,[0,2,3,4]),(0xcccc0000cccc0000cccc0000cccc0000,4,[0,2,3,5]),(0xff00000000000000ff00000000000000,4,[0,1,2]),(0xf0f0000000000000f0f00000,4,[0,1,3]),(0xaaaaaaaa00000000aaaaaaaa00000000,4,[1,2,3,4]),(0xf0f0000000000000f0f000000000,4,[0,1,3]),(0xaaaa0000aaaa0000aaaa0000aaaa0000,4,[1,2,3,5]),(0xffff000000000000ffff0000,5,[2,0,1,3]),(0xffff000000000000ffff00000000,5,[2,0,1,3]),(0xf0f0000000000000f0f0000000000000,4,[0,1,3]),(0xff00ff00ff00ff00ff00ff00ff00ff00,6,[2,0,1,4,5]),(0xf0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0,6,[3,0,1,4,5]),(0xffffffff00000000ffffffff,6,[2,3,0,1,4]),(0xffff0000ffff0000ffff0000ffff,6,[2,3,0,1,5]),(0x880088008800880088008800880088,4,[2,4,5])]
theorem s12_Y : ∀ s ∈ s12_Z, SliceN true s12_R s12_T s := by
  unfold s12_Z
  simp only [List.forall_mem_cons]
  exact ⟨mkSlice (w:=1) s12_B s5_B s5_L rfl,mkSlice (w:=2) s12_B s5_B s5_L rfl,mkSlice (w:=16) s12_B s8_B s8_L rfl,mkSlice (w:=32) s12_B s8_B s8_L rfl,mkSlice (w:=4) s12_B s6_B s6_L rfl,mkSlice (w:=4) s12_B s6_B s6_L rfl,mkSlice (w:=34) s12_B s3_B s3_L rfl,mkSlice (w:=18) s12_B s3_B s3_L rfl,mkSlice (w:=56) s12_B s1_B s1_L rfl,mkSlice (w:=20) s12_B s1_B s1_L rfl,mkSlice (w:=33) s12_B s3_B s3_L rfl,mkSlice (w:=36) s12_B s1_B s1_L rfl,mkSlice (w:=17) s12_B s3_B s3_L rfl,mkSlice (w:=16) s12_B s4_B s4_L rfl,mkSlice (w:=32) s12_B s4_B s4_L rfl,mkSlice (w:=52) s12_B s1_B s1_L rfl,mkSlice (w:=8) s12_B s9_B s9_L rfl,mkSlice (w:=4) s12_B s10_B s10_L rfl,mkSlice (w:=0) s12_B s11_B s11_L rfl,mkSlice (w:=0) s12_B s11_B s11_L rfl,mkSlice (w:=3) s12_B s1_B s1_L rfl,by simp⟩
def s12_C : RTree (Nat × List (Nat × Nat × Nat)) := (RN (RN (RN (RN (RN (RN (RL (20,[])) (RL (1,[(0,0,2)]))) (RN (RL (0,[])) (RL (0,[(3,0,3),(1,5,4)])))) (RN (RN (RL (13,[])) (RL (5,[(0,2,3)]))) (RL (1,[(3,0,2)])))) (RN (RN (RN (RL (5,[])) (RL (1,[(0,0,3)]))) (RL (6,[]))) (RN (RN (RL (14,[])) (RL (0,[(3,0,2),(1,5,4)]))) (RL (0,[(3,0,2)]))))) (RN (RN (RN (RN (RL (4,[])) (RL (2,[(0,0,1)]))) (RL (7,[]))) (RN (RN (RL (19,[])) (RL (0,[(0,0,2),(3,5,3)]))) (RL (2,[(0,0,3)])))) (RN (RN (RN (RL (11,[])) (RL (1,[(0,2,3)]))) (RL (0,[(2,0,4)]))) (RN (RN (RL (2,[])) (RL (0,[(0,0,3),(3,5,2)]))) (RL (1,[(3,0,3),(1,5,4)])))))) (RN (RN (RN (RN (RN (RL (15,[])) (RL (1,[(0,0,2),(3,5,3)]))) (RN (RL (12,[])) (RL (0,[(0,2,3)])))) (RN (RN (RL (17,[])) (RL (0,[(0,0,2)]))) (RL (1,[(3,0,3)])))) (RN (RN (RN (RL (16,[])) (RL (1,[(0,0,3),(3,5,2)]))) (RL (1,[(2,0,4)]))) (RN (RN (RL (3,[])) (RL (0,[(0,0,3)]))) (RL (0,[(3,0,3)]))))) (RN (RN (RN (RN (RL (8,[])) (RL (1,[(3,0,2),(1,5,4)]))) (RL (10,[]))) (RN (RN (RL (18,[])) (RL (3,[(2,2,3)]))) (RL (3,[(0,0,3)])))) (RN (RN (RN (RL (9,[])) (RL (4,[(0,2,3)]))) (RL (3,[(0,0,1)]))) (RN (RN (RL (1,[])) (RL (2,[(2,2,3)]))) (RL (4,[(0,1,3)])))))))
def s12_t : Tabs := (50,54,s12_C.map (mkCut true s12_Z),(RN (RN (RN (RN (RN (RN (RL (13,12)) (RL (59,27))) (RN (RL (13,37)) (RL (13,25)))) (RN (RN (RL (14,10)) (RL (15,12))) (RL (59,43)))) (RN (RN (RN (RL (51,35)) (RL (14,7))) (RN (RL (46,44)) (RL (62,60)))) (RN (RN (RL (23,22)) (RL (23,27))) (RL (29,21))))) (RN (RN (RN (RN (RL (13,5)) (RL (59,58))) (RN (RL (45,41)) (RL (61,53)))) (RN (RN (RL (51,19)) (RL (15,10))) (RL (45,44)))) (RN (RN (RN (RL (23,7)) (RL (30,26))) (RL (30,28))) (RN (RN (RL (39,37)) (RL (13,41))) (RL (51,43)))))) (RN (RN (RN (RN (RN (RL (14,12)) (RL (46,38))) (RN (RL (13,21)) (RL (15,11)))) (RN (RN (RL (51,50)) (RL (13,7))) (RL (15,7)))) (RN (RN (RN (RL (14,6)) (RL (46,42))) (RN (RL (29,25)) (RL (61,60)))) (RN (RN (RL (51,49)) (RL (39,3))) (RL (45,37))))) (RN (RN (RN (RN (RL (13,9)) (RL (59,57))) (RN (RL (23,19)) (RL (61,57)))) (RN (RN (RL (23,21)) (RL (13,1))) (RL (29,28)))) (RN (RN (RN (RL (39,7)) (RL (30,22))) (RL (39,35))) (RN (RN (RL (39,38)) (RL (23,3))) (RL (51,27))))))),RE)
theorem s12_W : TabsP true s12_R s12_T s12_t := ⟨cutsGoodT s12_Y (rfl),RTree.allB_ok (rfl),RTree.allB_ok (rfl)⟩
noncomputable def s12_D4 : BTree StP := BL []
theorem s12_I4 : LevelNT true s12_T 4 s12_D4 := levelEmpty
noncomputable def s12_G5x0:=[([w8,w14,w6,w7,w4,w5],[10,3,7,8,1,2,5,55,17,19,21,59,57]),([w22,w79,w1,w2,w0,w3],[12,9,2,20,6,3,62,4,18,55]),([w23,w80,w1,w2,w0,w3],[2,9,6,15,4,3,61,17,20,73,55]),([w8,w47,w10,w2,w0,w5],[10,2,7,8,12,4,3,55,17,21,19,58,62]),([w8,w47,w11,w2,w0,w4],[10,2,8,7,12,4,3,55,18,15,22,58,61]),([w14,w19,w21,w0,w4,w5],[1,2,4,16,7,8,5,55,13,17,21,19]),([w25,w85,w1,w2,w0,w3],[1,4,3,16,9,6,61,32,20,72,55]),([w15,w6,w7,w12,w3,w5],[3,4,7,16,5,8,6,10,2,21,31,17,55,62]),([w15,w6,w7,w13,w3,w4],[3,13,8,7,5,6,10,2,55,16,21,32,18,57]),([w6,w10,w7,w13,w3],[1,10,11,3,2,16,7,34,8,12,29,22,38,55]),([w6,w11,w7,w12,w3],[13,7,3,2,10,5,15,1,8,6,30,61,55,31])]
noncomputable def s12_G5x1:=[([w24,w84,w1,w2,w0,w3],[13,4,1,20,3,6,62,9,31,55]),([w16,w6,w10,w7,w3,w5],[10,6,7,8,3,11,55,18,17]),([w16,w6,w11,w7,w3,w4],[10,6,8,7,3,5,55,17,18]),([w8,w48,w1,w12,w0,w5],[1,7,5,8,13,9,19,3,55,17,16,58,62]),([w8,w48,w1,w13,w0,w4],[1,8,11,7,13,9,22,3,55,18,16,58,61])]
noncomputable def s12_D5:=(BN (BL s12_G5x0) (BL s12_G5x1))
set_option maxHeartbeats 0 in theorem s12_C5x0 : K true s12_T s12_t 4 s12_D4 s12_G5x0 = true := rfl
set_option maxHeartbeats 0 in theorem s12_C5x1 : K true s12_T s12_t 4 s12_D4 s12_G5x1 = true := rfl
theorem s12_I5 : LevelNT true s12_T 5 s12_D5 := (LN (LL s12_B s12_W s12_I4 s12_C5x0) (LL s12_B s12_W s12_I4 s12_C5x1))
noncomputable def s12_G6x0:=[([w14,w56,w2,w0,w3,w4,w5],[1,4,26,7,8,20,10,2,3,5,38,55,12,23,21,18,17,59,66]),([w17,w1,w7,w12,w0,w3,w5],[26,7,8,5,1,10,3,2,4,55,13,21,31,19,17,56,62]),([w17,w1,w7,w13,w0,w3,w4],[26,8,7,11,1,10,3,2,4,55,13,23,32,22,18,56,61]),([w15,w1,w7,w12,w0,w3,w5],[5,3,8,7,6,4,16,55,2,13,1,21,31,19,17,62,56,0]),([w15,w1,w7,w13,w0,w3,w4],[11,3,7,8,6,4,13,55,2,16,1,23,32,22,18,61,56,0]),([w1,w7,w12,w0,w3,w50,w5],[1,7,8,10,5,4,34,2,55,25,19,3,6,58,62,56]),([w1,w7,w13,w0,w3,w50,w4],[1,8,7,10,11,25,4,55,2,34,6,3,61,56]),([w8,w14,w1,w7,w0,w4,w5],[7,8,3,1,14,5,2,4,55,6,17,13,28,27,21,19,59,57,0]),([w8,w14,w1,w21,w0,w4,w5],[7,8,12,1,5,4,2,3,55,15,17,13,9,28,27,21,19,0]),([w6,w1,w7,w12,w3,w5],[55,61,3,7,5,6,11,8,10,2,31,0]),([w6,w1,w7,w13,w3,w4],[55,62,3,8,11,6,5,7,10,2,32,0]),([w1,w2,w110,w0,w3,w4,w5],[1,10,4,12,3,8,7,38,5,15,42,66,20,18,17,60,70,68])]
noncomputable def s12_G6x1:=[([w14,w1,w2,w0,w65,w4,w5],[4,3,7,8,1,2,50,5,6,55,13,12,9,28,27,23,21,19,63,59,56,85]),([w15,w6,w2,w0,w3,w4,w5],[3,2,7,8,14,5,11,55,6,41,9,18,17]),([w8,w6,w1,w7,w2,w4,w5],[6,5,10,4,3,9,14,56,57,55,59,0]),([w8,w6,w19,w2,w0,w4,w5],[2,7,5,8,11,14,13,12,10,55,6,64]),([w10,w31,w2,w0,w3],[55,61,14,22,2,43,13,1,18,37,68,74]),([w8,w10,w1,w21,w2,w0,w5],[8,7,16,5,15,9,1,4,58,12,55,3,17,62,0]),([w8,w11,w1,w21,w2,w0,w4],[7,8,13,11,12,9,1,4,58,15,55,3,18,61,0]),([w8,w19,w1,w12,w2,w0,w5],[8,7,15,11,5,16,2,9,4,13,58,55,0]),([w8,w19,w1,w13,w2,w0,w4],[7,8,12,5,11,13,2,9,4,16,58,55,0])]
noncomputable def s12_G6x2:=[([w8,w1,w7,w21,w0,w4,w5],[1,7,8,5,12,10,14,13,55,3,4,17,19,58,57]),([w23,w1,w2,w114,w0,w3,w5],[2,4,3,38,34,15,10,13,21,67,20,73]),([w22,w1,w2,w112,w0,w3,w4],[2,3,7,12,10,6,16,4,20,62,75,0]),([w22,w1,w2,w113,w0,w3,w4],[12,4,3,39,40,2,10,16,23,63,20,75]),([w30,w11,w2,w0,w3],[55,62,4,14,2,16,1,43,37,19,17,69,72]),([w1,w105,w33,w2,w0,w3,w4],[1,6,10,3,4,20,56,16,61,9,11]),([w1,w7,w32,w0,w3,w5],[56,55,1,13,8,6,3,4,62,10,5,19,73]),([w1,w7,w33,w0,w3,w4],[56,55,1,16,7,6,3,4,61,10,11,22,75]),([w42,w1,w7,w12,w0,w3,w5],[1,7,8,13,5,3,10,2,4,55,6,31,19,17,56,62,58]),([w42,w1,w7,w13,w0,w3,w4],[1,8,7,13,11,3,10,2,4,55,6,32,22,18,56,61,58]),([w1,w99,w2,w0,w3,w4,w5],[2,14,13,6,20,8,19,7,10,5,37,16,31,32,55,66])]
noncomputable def s12_G6x3:=[([w14,w6,w7,w0,w3,w4,w5],[10,26,7,8,5,11,1,55,2,3,18,17,59,57,0]),([w23,w1,w7,w0,w3,w5],[55,61,2,3,7,5,6,4,8,11,15,10,13,73]),([w22,w1,w7,w0,w3,w4],[55,62,2,3,8,11,6,4,7,5,12,10,16,75]),([w23,w1,w2,w111,w0,w3,w5],[2,3,8,15,10,6,13,4,24,5,61,73,0]),([w1,w104,w32,w2,w0,w3,w5],[1,6,10,3,4,24,56,13,62,9,5]),([w10,w1,w7,w13,w0,w3],[61,55,7,5,1,16,6,4,3,18,11,62,32,0]),([w11,w1,w7,w12,w0,w3],[62,55,8,11,1,13,6,4,3,17,5,61,31,0])]
noncomputable def s12_G6x4:=[([w8,w17,w1,w2,w0,w4,w5],[7,8,1,6,2,5,11,10,55,3,13,12,4,23,21]),([w16,w14,w6,w0,w3,w4,w5],[10,3,7,8,12,5,11,2,55,1,42,15,9,18,17]),([w8,w92,w1,w2,w0,w4,w5],[7,8,1,2,5,11,13,9,12,4,55,10,14,16,21]),([w8,w16,w1,w2,w0,w4,w5],[1,7,8,10,6,4,3,5,12,15,55,17,2,19,56,57]),([w8,w15,w1,w2,w0,w4,w5],[2,7,8,6,9,22,3,5,13,16,17,1,41,23,21,19,55,56,57]),([w8,w48,w1,w2,w0,w4,w5],[1,7,8,13,9,3,22,5,14,55,17,2,16,19,56,57,0]),([w8,w47,w1,w2,w0,w4,w5],[2,7,8,10,5,12,4,6,55,17,1,43,21,19,56,57,0]),([w19,w1,w21,w2,w0,w4,w5],[9,7,12,6,3,13,58,4,5,55,16,15,0]),([w17,w6,w10,w2,w0,w3,w5],[26,11,7,8,10,2,14,55,1,12,3,18,9,17]),([w17,w6,w11,w2,w0,w3,w4],[26,5,8,7,10,2,14,55,1,12,3,17,9,18]),([w16,w6,w10,w2,w0,w3,w5],[10,6,8,7,3,11,15,9,55,12,2,1,18,17,0]),([w16,w6,w11,w2,w0,w3,w4],[10,6,7,8,3,5,12,9,55,15,2,1,17,18,0])]
noncomputable def s12_G6x5:=[([w8,w10,w1,w13,w2,w0],[61,55,11,1,16,7,8,12,4,62,2,18,22,9,58]),([w8,w11,w1,w12,w2,w0],[62,55,5,1,13,8,3,7,4,15,61,17,2,19,9,58]),([w93,w30,w1,w2,w0,w3,w5],[2,6,14,9,24,56,72,12,62,55,58]),([w6,w10,w2,w9,w5],[55,61,1,12,2,11,8,9,18,64,56,71]),([w6,w11,w2,w9,w4],[55,62,1,15,2,5,7,9,17,64,56,71]),([w25,w6,w2,w0,w3,w5],[55,1,7,10,6,8,11,30,9,14,12,16,38,59,72]),([w24,w6,w2,w0,w3,w4],[55,1,8,10,6,7,5,29,9,14,15,13,39,57,74]),([w6,w19,w2,w0,w3,w4,w5],[2,7,8,6,14,5,11,55,12,9,31,32,60,64]),([w14,w1,w59,w0,w3,w4,w5],[2,4,26,7,8,14,1,20,3,5,13,9,6,28,27,19,18,17,71,59,66,70]),([w25,w1,w100,w2,w0,w3,w5],[1,6,8,16,9,3,61,24,72,14,12,0])]
noncomputable def s12_G6x6:=[([w10,w1,w13,w2,w116,w0,w3],[22,29,12,16,1,9,2,3,11,61,32,20,63]),([w11,w1,w12,w2,w115,w0,w3],[19,30,15,13,1,9,2,3,5,20,63,31,67]),([w14,w6,w7,w3,w4,w5],[55,1,2,5,7,10,11,8,26,29,22,19,23,21,30,59,6,57]),([w6,w10,w13,w2,w0,w3],[55,86,10,2,12,11,8,3,6,9,95,18,32,56,0]),([w6,w11,w12,w2,w0,w3],[61,55,7,5,2,15,3,9,6,10,17,31,94,56,0]),([w25,w1,w103,w2,w0,w3,w5],[1,9,6,19,30,16,12,67,27,20,72]),([w24,w1,w101,w2,w0,w3,w4],[1,6,7,13,9,3,62,20,74,14,15,0]),([w24,w1,w102,w2,w0,w3,w4],[13,9,6,22,29,1,15,63,28,20,74]),([w15,w14,w7,w0,w3,w4,w5],[5,11,13,3,7,8,1,55,2,4,16,37,18,17]),([w16,w1,w7,w0,w3,w4,w5],[6,1,5,8,10,7,12,4,3,55,41,15,19,18,17,56,57]),([w94,w31,w1,w2,w0,w3,w4],[2,6,14,9,20,56,74,15,61,55,58])]
noncomputable def s12_G6x7:=[([w8,w1,w32,w2,w0,w5],[58,13,4,55,62,1,3,9,73,56]),([w8,w1,w33,w2,w0,w4],[58,16,4,55,61,1,3,9,75,56])]
noncomputable def s12_G6x8:=[([w90,w1,w2,w0,w3,w4,w5],[4,3,7,8,1,10,20,2,5,13,12,6,23,21,19,18,17,55,60,66]),([w6,w30,w2,w0,w3,w5],[56,55,2,12,8,11,3,6,9,10,14,72]),([w6,w31,w2,w0,w3,w4],[56,55,2,15,7,5,3,6,9,10,14,74]),([w8,w25,w1,w2,w0,w5],[55,61,6,1,3,16,11,8,4,9,7,12,14,60]),([w8,w24,w1,w2,w0,w4],[55,62,6,1,3,13,5,7,4,9,8,15,14,60]),([w1,w7,w12,w9,w5],[55,61,2,13,40,11,8,1,4,64,56]),([w1,w7,w13,w9,w4],[55,62,2,34,1,5,7,13,10,4,64,56]),([w8,w23,w1,w2,w0,w5],[55,61,3,2,7,15,9,13,11,8,4,10,60,73]),([w8,w30,w1,w2,w0,w5],[58,12,9,55,62,2,6,4,72,56]),([w8,w22,w1,w2,w0,w4],[55,62,3,2,8,12,9,16,5,7,4,10,60,75]),([w8,w31,w1,w2,w0,w4],[58,15,9,55,61,2,6,4,3,56]),([w83,w1,w2,w0,w3,w4,w5],[1,10,4,6,8,7,12,5,9,3,15,2,20,19,18,17,71,66]),([w78,w1,w2,w0,w3,w4,w5],[2,9,6,7,8,19,3,5,13,16,1,41,23,21,20,18,17,70,66])]
noncomputable def s12_G6x9:=[([w41,w6,w10,w2,w0,w3,w5],[2,11,7,12,8,10,6,14,55,3,1,31,9,32]),([w41,w6,w11,w2,w0,w3,w4],[2,5,8,12,7,10,6,14,55,3,1,32,9,31]),([w1,w32,w13,w0,w3],[55,62,10,4,1,8,11,2,9,3,32,73]),([w1,w7,w21,w0,w3,w4,w5],[1,5,8,3,10,7,12,4,55,13,19,18,17,58,57,56])]
noncomputable def s12_G6x10:=[([w15,w17,w2,w0,w3,w4,w5],[3,7,8,1,10,4,2,5,13,55,41,37,16,6,23,21,19,18,17]),([w16,w17,w1,w0,w3,w4,w5],[3,5,8,1,7,10,2,4,55,21,41,42,12,15,19,18,17]),([w39,w1,w20,w2,w0,w3,w4],[1,7,8,4,10,20,12,3,15,58,35,9,6,18,67,66]),([w37,w1,w20,w2,w0,w3,w5],[1,7,4,8,35,20,3,15,12,58,9,13,6,17,63,65]),([w39,w14,w1,w2,w0,w3,w4],[4,8,3,5,20,1,2,26,27,21,19,17,7,13,12,9,6,28,23,18,67,56,88]),([w37,w14,w1,w2,w0,w3,w5],[4,7,3,8,20,1,2,26,28,23,18,5,13,12,9,6,27,21,19,17,63,67,92]),([w6,w10,w2,w0,w3,w49,w5],[7,8,2,14,10,11,3,55,1,18,9,6,17]),([w6,w11,w2,w0,w3,w49,w4],[8,7,2,14,10,5,3,55,1,17,9,6,18]),([w1,w2,w109,w0,w3,w4,w5],[1,10,4,12,3,7,8,39,11,15,42,65,24,18,17,60,70,69])]
noncomputable def s12_G6x11:=[([w16,w6,w1,w7,w3,w4,w5],[6,7,8,9,12,3,5,10,1,4,19,15,18,17,55,56,57,0]),([w15,w6,w7,w2,w3,w4,w5],[3,4,7,16,8,6,5,11,14,2,18,17,55,64,0]),([w39,w18,w1,w2,w0,w3,w4],[2,4,7,8,36,25,13,6,9,16,1,3,37,12,20,66,67,72,60]),([w1,w98,w2,w0,w3,w4,w5],[2,14,13,6,24,7,22,10,8,11,37,16,31,32,55,65]),([w37,w18,w1,w2,w0,w3,w5],[2,4,7,8,36,6,16,20,13,12,1,9,3,37,19,34,63,67,74,60]),([w8,w14,w6,w2,w0,w4,w5],[7,8,10,2,5,11,55,3,1,12,23,21,59,57,0]),([w8,w14,w19,w2,w0,w4,w5],[7,8,13,2,5,11,55,4,16,1,6,12,23,21,0])]
noncomputable def s12_G6x12:=[([w14,w1,w60,w0,w3,w4,w5],[2,4,26,7,8,14,1,24,3,11,13,9,6,28,27,22,18,17,71,65,57,70]),([w14,w57,w2,w0,w3,w4,w5],[1,4,26,8,7,24,10,2,3,11,39,55,12,23,21,18,17,65,57]),([w6,w10,w7,w2,w3,w5],[55,1,11,8,3,7,10,14,9,59,6,16,56,18,17,86,0]),([w6,w11,w7,w2,w3,w4],[55,1,5,7,3,8,10,14,6,57,13,56,17,61,18,0]),([w91,w1,w2,w0,w3,w4,w5],[4,3,7,8,1,10,24,2,11,13,12,6,23,21,22,18,17,55,60,65]),([w14,w1,w2,w0,w64,w4,w5],[4,3,7,8,1,2,50,11,6,55,13,12,9,28,27,23,21,22,56,65,57,90]),([w1,w12,w33,w0,w3],[55,61,10,4,1,12,5,9,2,31,3,75]),([w82,w1,w2,w0,w3,w4,w5],[1,10,4,6,7,8,12,11,9,3,15,2,24,22,18,17,65,71]),([w77,w1,w2,w0,w3,w4,w5],[2,9,6,7,8,22,3,11,13,16,1,41,23,21,24,18,17,65,70])]
noncomputable def s12_D6:=(BN (BN (BN (BL s12_G6x0) (BL s12_G6x1)) (BN (BL s12_G6x2) (BN (BL s12_G6x3) (BL s12_G6x4)))) (BN (BN (BL s12_G6x5) (BL s12_G6x6)) (BN (BN (BL s12_G6x7) (BN (BN (BL s12_G6x8) (BL [])) (BL s12_G6x9))) (BN (BN (BL s12_G6x10) (BL s12_G6x11)) (BL s12_G6x12)))))
set_option maxHeartbeats 0 in theorem s12_C6x0 : K true s12_T s12_t 5 s12_D5 s12_G6x0 = true := rfl
set_option maxHeartbeats 0 in theorem s12_C6x1 : K true s12_T s12_t 5 s12_D5 s12_G6x1 = true := rfl
set_option maxHeartbeats 0 in theorem s12_C6x2 : K true s12_T s12_t 5 s12_D5 s12_G6x2 = true := rfl
set_option maxHeartbeats 0 in theorem s12_C6x3 : K true s12_T s12_t 5 s12_D5 s12_G6x3 = true := rfl
set_option maxHeartbeats 0 in theorem s12_C6x4 : K true s12_T s12_t 5 s12_D5 s12_G6x4 = true := rfl
set_option maxHeartbeats 0 in theorem s12_C6x5 : K true s12_T s12_t 5 s12_D5 s12_G6x5 = true := rfl
set_option maxHeartbeats 0 in theorem s12_C6x6 : K true s12_T s12_t 5 s12_D5 s12_G6x6 = true := rfl
theorem s12_C6x7 : K true s12_T s12_t 5 s12_D5 s12_G6x7 = true := rfl
set_option maxHeartbeats 0 in theorem s12_C6x8 : K true s12_T s12_t 5 s12_D5 s12_G6x8 = true := rfl
set_option maxHeartbeats 0 in theorem s12_C6x9 : K true s12_T s12_t 5 s12_D5 s12_G6x9 = true := rfl
set_option maxHeartbeats 0 in theorem s12_C6x10 : K true s12_T s12_t 5 s12_D5 s12_G6x10 = true := rfl
set_option maxHeartbeats 0 in theorem s12_C6x11 : K true s12_T s12_t 5 s12_D5 s12_G6x11 = true := rfl
set_option maxHeartbeats 0 in theorem s12_C6x12 : K true s12_T s12_t 5 s12_D5 s12_G6x12 = true := rfl
theorem s12_I6 : LevelNT true s12_T 6 s12_D6 := (LN (LN (LN (LL s12_B s12_W s12_I5 s12_C6x0) (LL s12_B s12_W s12_I5 s12_C6x1)) (LN (LL s12_B s12_W s12_I5 s12_C6x2) (LN (LL s12_B s12_W s12_I5 s12_C6x3) (LL s12_B s12_W s12_I5 s12_C6x4)))) (LN (LN (LL s12_B s12_W s12_I5 s12_C6x5) (LL s12_B s12_W s12_I5 s12_C6x6)) (LN (LN (LL s12_B s12_W s12_I5 s12_C6x7) (LN (LN (LL s12_B s12_W s12_I5 s12_C6x8) levelEmpty) (LL s12_B s12_W s12_I5 s12_C6x9))) (LN (LN (LL s12_B s12_W s12_I5 s12_C6x10) (LL s12_B s12_W s12_I5 s12_C6x11)) (LL s12_B s12_W s12_I5 s12_C6x12)))))
noncomputable def s12_G7x0:=[([w14,w6,w2,w0,w3,w4,w5],[55,1,9,26,5,7,2,11,8,10,29,28,27,23,21,39,38,30,59,6,57,71,0]),([w43,w11,w1,w2,w0,w3,w4],[58,55,12,9,61,13,11,63,20,15,1,4])]
noncomputable def s12_G7x1:=[([w1,w7,w2,w9,w4,w5],[55,1,4,5,7,13,56,11,8,14,59,57,10,70,22,19,0]),([w1,w12,w2,w9,w0,w5],[55,61,13,40,5,1,11,3,59,10,2,4,64,56,0]),([w1,w13,w2,w9,w0,w4],[55,62,10,1,34,11,5,2,57,12,4,64,56,0]),([w52,w1,w2,w0,w3,w4],[55,57,10,15,4,1,63,2,3,68,60,69,65]),([w53,w1,w2,w0,w3,w4,w5],[55,10,5,7,14,2,11,8,6,13,4,16,22,19,40,34,77,65,69,66,68]),([w18,w1,w2,w34,w0,w3,w4,w5],[2,8,36,6,10,9,5,13,12,25,4,24,1,56,37,16,7,49,34,11,65,72,63,55,60,82,0]),([w10,w1,w2,w0,w3,w66,w5],[55,58,59,12,9,16,1,8,72,4,15,24,29,67]),([w81,w1,w2,w0,w3,w4,w5],[55,10,1,5,7,14,11,8,3,12,9,15,39,38,29,30,76,65,69,66,68])]
noncomputable def s12_G7x2:=[([w8,w1,w7,w2,w0,w4,w5],[56,1,6,13,3,5,57,14,4,55,59,76,10,19,0]),([w1,w20,w2,w34,w0,w3,w4,w5],[1,8,35,3,15,4,5,12,13,58,9,29,65,7,24,17,11,56,73,63,0]),([w8,w1,w21,w2,w0,w4,w5],[58,13,9,7,4,8,12,10,5,11,1,55,76,15,0]),([w14,w1,w2,w34,w0,w3,w4,w5],[3,8,4,5,1,2,24,26,28,23,29,56,13,12,65,9,6,27,21,22,7,49,17,11,57,87,78,0]),([w8,w10,w1,w2,w0,w3,w5],[55,61,12,33,8,1,16,7,58,4,22,9]),([w8,w11,w1,w2,w0,w3,w4],[55,62,15,25,7,1,13,8,58,4,19,9])]
noncomputable def s12_G7x3:=[([w1,w32,w2,w0,w3,w5],[55,4,1,10,5,3,8,11,56,6,9,63,15,17,58,73,0]),([w1,w33,w2,w0,w3,w4],[55,4,1,10,11,3,7,5,56,6,9,67,12,18,58,75,0]),([w46,w1,w2,w9,w4,w5],[55,56,1,10,5,2,11,12,64,14,9,59,57]),([w29,w1,w2,w9,w0,w5],[56,55,6,16,5,1,11,8,12,10,3,14,64,59,58]),([w28,w1,w2,w9,w0,w4],[56,55,6,13,11,1,5,7,3,10,14,64,57,61,58])]
noncomputable def s12_G7x4:=[([w1,w2,w0,w65,w4,w5],[56,1,2,9,6,58,13,4,5,12,3,66,85,59,103,55,0]),([w6,w1,w2,w9,w0,w4,w5],[55,56,2,6,5,12,11,59,57,71,14,9]),([w27,w29,w1,w2,w0,w3],[56,55,4,12,9,3,6,7,16,23,68,63,67]),([w1,w7,w12,w0,w3,w5],[61,13,2,5,6,4,1,55,3,33,8,25,10,64,0]),([w1,w7,w13,w0,w3,w4],[62,10,5,2,11,6,3,55,7,1,13,4,33,64,25,0]),([w1,w13,w2,w0,w3,w69,w4],[55,58,13,4,57,12,75,1,7,10,2,20,34,63]),([w8,w1,w2,w0,w4,w5],[56,6,1,2,9,58,13,4,5,12,55,57,3,59])]
noncomputable def s12_G7x5:=[([w10,w1,w13,w2,w0,w3],[55,22,38,29,34,5,61,11,12,62,2,16,1,65,0]),([w26,w1,w13,w2,w0,w3],[55,62,4,10,3,8,6,11,1,2,12,32,63,56,0]),([w11,w1,w12,w2,w0,w3],[55,4,30,40,5,11,1,62,13,39,19,61,15,2,65,0]),([w27,w1,w12,w2,w0,w3],[55,61,4,10,3,7,6,5,1,2,15,31,67,56,0]),([w8,w1,w7,w2,w0,w3,w4,w5],[1,5,13,14,57,55,56,59,36,10,4,19,60,0])]
noncomputable def s12_G7x6:=[([w54,w1,w2,w0,w3,w5],[55,59,1,16,9,3,5,2,19,21,30,13,12,31,6,66,64]),([w55,w1,w2,w0,w3,w4],[55,57,1,13,9,12,2,11,22,29,3,10,15,32,65,64]),([w25,w1,w2,w0,w3,w5],[55,4,1,16,5,6,8,11,61,9,3,14,12,17,72,66,67,0]),([w24,w1,w2,w0,w3,w4],[55,4,1,13,11,6,7,5,62,9,3,14,15,18,74,65,63,0]),([w23,w1,w2,w0,w3,w5],[55,9,2,15,5,3,8,11,61,4,6,10,13,17,73,66,67,0]),([w30,w1,w2,w0,w3,w5],[55,9,2,14,5,6,8,11,56,3,4,63,16,17,58,72,0]),([w22,w1,w2,w0,w3,w4],[55,9,2,12,11,3,7,5,62,4,6,10,16,18,75,65,63,0]),([w31,w1,w2,w0,w3,w4],[55,9,2,14,11,6,7,5,56,4,13,67,37,18,74,58,60,0])]
noncomputable def s12_G7x7:=[([w1,w2,w0,w121,w4,w5],[56,1,2,9,6,60,22,13,5,12,55,19,57,3,59]),([w8,w18,w1,w2,w0,w4,w5],[55,12,7,5,8,11,13,36,4,10,6,2,16,22,19,56,60,3,59,57,72,74,77]),([w26,w8,w1,w2,w0,w5],[56,3,58,4,15,8,13,2,9,55,28,7,5,6,59,62,0]),([w27,w8,w1,w2,w0,w4],[56,3,58,4,12,7,16,2,9,55,5,27,6,57,61,0]),([w38,w1,w20,w2,w0,w3,w4,w5],[1,7,10,12,3,14,5,4,8,58,35,9,55,11,15,20,18,17,59,75,66,0]),([w23,w1,w12,w2,w0,w3,w5],[55,59,73,4,3,67,2,15,10,8,6,13,23]),([w22,w1,w13,w2,w0,w3,w4],[55,57,75,4,3,63,2,12,10,7,6,16,21]),([w38,w14,w1,w2,w0,w3,w4,w5],[3,7,1,2,4,8,20,5,26,55,19,11,13,12,63,9,6,28,27,23,21,46,18,17,59,68,80,0]),([w19,w1,w2,w0,w3,w4,w5],[55,58,2,14,7,5,13,8,11,60,9,16,0])]
noncomputable def s12_G7x8:=[([w8,w14,w1,w2,w0,w4,w5],[55,3,4,5,7,1,11,8,2,29,30,28,27,23,21,22,19,6,13,12,59,9,102,57,98,60,76,0]),([w38,w18,w1,w2,w0,w3,w4,w5],[2,7,14,25,13,6,10,9,8,36,4,55,11,1,37,16,20,46,34,74,63,60,68,0]),([w8,w1,w2,w9,w0,w4,w5],[55,56,1,2,5,13,11,12,59,57,10,14]),([w58,w1,w2,w0,w3,w4,w5],[55,58,12,59,2,4,10,57,5,60]),([w56,w1,w2,w0,w3,w4,w5],[56,2,6,9,12,3,5,20,66,10,59,35,4,55,38,60,84,0]),([w97,w1,w2,w0,w3,w4,w5],[55,58,9,15,59,2,11,4,13,8,60]),([w8,w1,w20,w2,w0,w4,w5],[55,58,13,9,12,7,5,8,35,11,1,14,6,15,59,76,57])]
noncomputable def s12_G7x9:=[([w6,w10,w2,w0,w3,w5],[61,12,1,10,6,9,2,55,3,33,8,35,64,14,0]),([w6,w11,w2,w0,w3,w4],[62,15,1,10,6,9,2,55,3,25,7,35,64,14,0]),([w1,w12,w2,w0,w3,w68,w5],[55,58,16,4,33,59,15,1,10,8,2,24,73]),([w8,w10,w1,w2,w0,w5],[61,12,1,6,4,77,7,2,11,8,9,16,3,58,55,22,60,0]),([w8,w11,w1,w2,w0,w4],[62,15,1,6,4,77,8,2,5,7,9,13,3,58,55,19,60,0]),([w52,w1,w2,w9,w0,w4],[55,62,10,15,11,1,5,2,57,14,4,3,64,68])]
noncomputable def s12_G7x10:=[([w17,w6,w1,w2,w0,w3,w4,w5],[26,5,11,2,7,14,6,8,10,55,9,12,1,18,17,0]),([w16,w6,w1,w2,w0,w3,w4,w5],[6,5,11,3,9,10,7,8,12,55,15,2,1,18,17,64,0]),([w28,w10,w1,w2,w0,w3],[55,61,9,14,6,22,3,7,2,18,1,16,68,56,0]),([w28,w26,w1,w2,w0,w3],[56,55,9,13,4,6,3,7,15,21,68,63,67]),([w29,w11,w1,w2,w0,w3],[55,62,9,14,6,19,3,8,2,17,1,13,69,56,0]),([w44,w1,w12,w2,w0,w3,w5],[58,55,61,10,4,15,5,1,63,24,57]),([w6,w1,w7,w2,w0,w3,w4,w5],[3,5,11,14,6,10,59,55,56,57,0]),([w1,w2,w9,w0,w4,w72],[55,56,1,13,5,7,12,2,11,10,14,64,58,67,66])]
noncomputable def s12_G7x11:=[([w8,w6,w1,w2,w0,w4,w5],[56,6,2,3,12,5,11,10,9,77,59,57,55,14,0]),([w8,w19,w1,w2,w0,w4,w5],[58,12,9,7,4,8,13,14,5,11,77,55,2,16,0]),([w1,w7,w2,w0,w3,w50,w4,w5],[1,5,11,10,7,14,8,6,4,55,36,13,2,3,25,34,60,0]),([w8,w1,w12,w2,w0,w3,w5],[55,61,13,33,8,1,2,7,15,5,10,4,58]),([w8,w1,w13,w2,w0,w3,w4],[55,62,10,25,7,2,12,8,11,1,13,4,58]),([w14,w1,w2,w0,w3,w40,w4,w5],[4,3,1,2,7,54,53,20,51,52,26,56,66,13,12,9,6,5,11,78,59,93]),([w6,w1,w2,w9,w4,w5],[55,2,9,5,7,12,56,11,8,10,59,57,71,21,18,17,0]),([w45,w1,w2,w9,w4,w5],[55,56,1,2,14,5,11,13,64,10,4,59,57]),([w10,w1,w2,w9,w0,w5],[55,61,12,5,1,2,11,3,59,18,37,14,4,64,56,0]),([w26,w1,w2,w9,w0,w5],[56,55,3,15,5,2,11,8,13,6,10,14,64,59,58]),([w11,w1,w2,w9,w0,w4],[55,62,15,11,1,2,5,13,57,17,14,4,3,64,56,0]),([w27,w1,w2,w9,w0,w4],[56,55,3,12,11,2,5,7,10,6,14,64,57,61,58])]
noncomputable def s12_G7x12:=[([w14,w1,w7,w0,w3,w4,w5],[55,2,4,26,5,7,1,11,8,14,29,28,27,23,21,22,19,30,59,6,57,70,0]),([w43,w1,w13,w2,w0,w3,w4],[58,55,13,4,61,12,11,10,20,63,1]),([w17,w1,w7,w2,w0,w3,w4,w5],[26,5,11,1,10,7,3,8,14,55,4,13,2,18,17,0]),([w15,w1,w7,w2,w0,w3,w4,w5],[3,5,11,6,4,14,7,13,8,55,16,1,2,18,17,64,0]),([w1,w2,w9,w0,w71,w5],[55,56,1,10,5,12,11,8,2,16,14,15,64,58,65,63]),([w1,w2,w9,w0,w4,w5],[55,59,10,14,1,2,5,11,57,60,69,68]),([w1,w2,w118,w0,w4,w5],[55,67,13,12,4,5,57,1,2,10,69]),([w1,w2,w117,w0,w4,w5],[55,56,1,4,10,2,11,12,59,63])]
noncomputable def s12_G7x13:=[([w41,w6,w1,w2,w0,w3,w4,w5],[2,5,11,12,7,6,8,10,9,55,14,3,1,35,31,32,60,0]),([w6,w1,w7,w2,w3,w4,w5],[55,4,9,3,5,7,14,11,8,10,56,6,18,17,59,57,0]),([w29,w6,w1,w2,w0,w3,w5],[56,55,6,7,5,23,12,3,8,11,14,9,59,62,0]),([w28,w6,w1,w2,w0,w3,w4],[56,55,6,8,11,21,15,3,7,5,14,9,57,61,0]),([w45,w1,w7,w2,w3,w4,w5],[55,56,1,9,4,6,13,5,3,19,57,10,59])]
noncomputable def s12_G7x14:=[([w8,w1,w12,w2,w0,w5],[61,13,6,2,9,1,7,76,5,3,11,4,15,8,55,58,0]),([w8,w1,w13,w2,w0,w4],[62,10,5,76,8,3,11,2,6,12,7,13,4,55,1,9,58,0]),([w1,w2,w0,w122,w4,w5],[56,1,2,9,6,58,13,4,5,12,55,57,3,59]),([w51,w1,w2,w0,w3,w5],[55,59,10,12,4,1,67,2,3,69,60,68,66]),([w1,w21,w2,w0,w3,w4,w5],[55,58,1,10,7,5,12,8,11,60,4,15,0]),([w39,w1,w2,w0,w3,w4],[67,13,12,20,6,59,1,2,63,9,3,4,88,97,69,58,0]),([w37,w1,w2,w0,w3,w5],[63,59,10,1,9,2,12,6,3,67,4,20,92,101,58,69,64,0]),([w1,w61,w2,w0,w3,w4,w5],[55,58,13,59,1,4,57,10,3,6,5,60]),([w1,w59,w2,w0,w3,w4,w5],[56,1,6,9,13,3,5,19,66,14,20,59,36,55,60,80,0]),([w1,w108,w2,w0,w3,w4,w5],[55,58,4,16,59,1,11,9,12,8,60])]
noncomputable def s12_G7x15:=[([w1,w106,w2,w0,w3,w4,w5],[55,56,1,6,9,13,5,3,19,57,59])]
noncomputable def s12_G7x16:=[([w17,w1,w2,w0,w3,w4,w5],[55,26,5,7,11,8,1,10,4,14,2,29,22,19,30,13,12,65,69,66,68,0]),([w16,w1,w2,w0,w3,w4,w5],[55,1,10,7,5,6,8,11,4,12,29,15,22,19,30,2,65,69,66,68,0]),([w25,w1,w2,w0,w3,w4,w5],[55,59,72,9,6,28,16,67,12,4,3,66]),([w24,w1,w2,w0,w3,w4,w5],[55,57,74,9,6,27,13,63,3,4,15,65]),([w15,w1,w2,w0,w3,w4,w5],[55,2,14,7,5,3,8,11,9,13,16,6,22,19,29,30,1,65,69,66,68,0]),([w95,w1,w2,w0,w3,w4,w5],[55,56,2,3,4,12,5,6,57,19,59,10]),([w23,w1,w2,w0,w3,w4,w5],[55,59,73,4,3,23,15,10,67,6,13,66]),([w22,w1,w2,w0,w3,w4,w5],[55,57,75,4,3,21,12,10,63,6,16,65])]
noncomputable def s12_G7x17:=[([w6,w1,w12,w2,w0,w3,w5],[55,61,2,7,5,15,3,6,11,8,10,31,9,56,0]),([w6,w1,w13,w2,w0,w3,w4],[55,62,2,8,11,12,3,6,5,7,10,32,9,56,0]),([w10,w1,w7,w2,w0,w3,w5],[55,61,1,7,5,16,6,3,11,8,14,18,4,56,0]),([w10,w1,w13,w2,w0,w3,w5],[55,61,9,1,16,5,38,34,63,12,18,4,2,57]),([w10,w1,w13,w2,w0,w3,w4],[55,61,22,29,12,9,11,16,1,63,32,2]),([w26,w1,w7,w2,w0,w3,w5],[56,55,3,7,5,10,6,8,13,28,4,62,19,59,0]),([w11,w1,w7,w2,w0,w3,w4],[55,62,1,8,11,13,6,3,5,7,14,17,4,56,0]),([w11,w1,w12,w2,w0,w3,w4],[55,61,19,40,39,15,2,63,13,73,17,1]),([w11,w1,w12,w2,w0,w3,w5],[55,61,19,2,15,9,5,30,63,13,1,31,57]),([w27,w1,w7,w2,w0,w3,w4],[56,55,3,8,11,10,6,7,16,27,4,61,22,57,0])]
noncomputable def s12_G7x18:=[([w25,w10,w1,w2,w0,w3,w5],[55,59,72,9,6,67,1,16,12,8,28,4,3]),([w24,w11,w1,w2,w0,w3,w4],[55,57,74,9,6,63,1,13,3,7,27,4,15])]
noncomputable def s12_G7x19:=[([w1,w20,w2,w35,w0,w3,w4,w5],[1,7,35,3,12,4,15,30,58,16,9,5,66,8,20,18,56,75,59,0]),([w36,w14,w1,w2,w0,w3,w4,w5],[3,8,1,2,4,7,24,11,26,55,22,5,13,12,67,9,6,28,27,23,21,48,18,17,69,57,79,0]),([w8,w6,w1,w2,w0,w3,w4,w5],[2,5,11,12,10,9,55,56,59,35,57,14,60,0]),([w14,w1,w2,w35,w0,w3,w4,w5],[3,7,4,11,1,2,20,26,27,21,30,56,13,12,66,9,6,28,23,19,8,47,18,5,59,91,89,0]),([w36,w18,w1,w2,w0,w3,w4,w5],[2,8,14,13,6,11,10,7,9,36,4,67,5,1,37,16,24,48,40,34,55,72,63,60,0]),([w1,w7,w2,w9,w0,w4,w5],[55,56,1,3,5,13,11,59,57,70,10,4]),([w6,w1,w2,w0,w3,w49,w4,w5],[2,5,11,14,7,10,8,3,9,55,35,1,12,6,18,17,60,0]),([w18,w1,w2,w35,w0,w3,w4,w5],[2,7,36,6,13,25,9,16,11,4,34,21,1,66,56,37,12,8,20,47,74,81,0]),([w11,w1,w2,w0,w3,w67,w4],[55,58,57,13,9,12,74,1,7,2,4,20,30,63]),([w36,w1,w20,w2,w0,w3,w4,w5],[1,8,10,12,3,11,14,7,4,58,35,9,55,5,15,24,18,17,65,73,63,0])]
noncomputable def s12_G7x20:=[([w46,w6,w1,w2,w3,w4,w5],[55,56,2,4,9,3,5,12,11,6,59,14,57]),([w1,w2,w0,w119,w4,w5],[55,56,1,4,10,2,5,12,19,57,65]),([w8,w1,w2,w9,w4,w5],[55,58,13,12,7,1,5,2,8,4,60,70]),([w51,w1,w2,w9,w0,w5],[55,61,13,12,5,1,11,2,59,10,14,4,3,64,69]),([w1,w60,w2,w0,w3,w4,w5],[56,1,6,9,13,3,11,22,65,14,24,57,36,55,60,79,0]),([w1,w2,w0,w64,w4,w5],[56,1,2,9,6,58,13,4,11,12,65,3,90,57,99,55,0]),([w96,w1,w2,w0,w3,w4,w5],[55,58,9,12,57,2,5,4,16,7,60]),([w1,w107,w2,w0,w3,w4,w5],[55,58,4,13,57,1,5,9,15,7,60])]
noncomputable def s12_G7x21:=[([w44,w10,w1,w2,w0,w3,w5],[58,55,61,12,9,16,5,1,15,24,57,4]),([w29,w8,w1,w2,w0,w5],[56,6,58,9,16,8,12,1,4,55,23,5,3,59,62,57,0]),([w28,w8,w1,w2,w0,w4],[56,6,58,9,13,7,1,15,4,55,5,21,3,57,61,0]),([w1,w2,w0,w120,w4,w5],[55,59,10,14,1,9,2,5,57,11,69,68]),([w42,w1,w7,w2,w0,w3,w4,w5],[1,5,11,13,7,3,8,36,10,55,4,6,2,14,18,17,60,0]),([w57,w1,w2,w0,w3,w4,w5],[56,2,6,9,12,3,11,24,65,10,57,35,4,55,39,60,83,0])]
noncomputable def s12_D7:=(BN (BN (BN (BN (BL s12_G7x0) (BN (BL s12_G7x1) (BL s12_G7x2))) (BN (BL s12_G7x3) (BN (BL s12_G7x4) (BN (BL s12_G7x5) (BL s12_G7x6))))) (BN (BN (BN (BL s12_G7x7) (BL s12_G7x8)) (BL s12_G7x9)) (BL s12_G7x10))) (BN (BN (BN (BL s12_G7x11) (BL s12_G7x12)) (BN (BL s12_G7x13) (BL s12_G7x14))) (BN (BN (BL s12_G7x15) (BN (BN (BL s12_G7x16) (BL s12_G7x17)) (BL s12_G7x18))) (BN (BL s12_G7x19) (BN (BL s12_G7x20) (BL s12_G7x21))))))
theorem s12_C7x0 : K true s12_T s12_t 6 s12_D6 s12_G7x0 = true := rfl
set_option maxHeartbeats 0 in theorem s12_C7x1 : K true s12_T s12_t 6 s12_D6 s12_G7x1 = true := rfl
set_option maxHeartbeats 0 in theorem s12_C7x2 : K true s12_T s12_t 6 s12_D6 s12_G7x2 = true := rfl
set_option maxHeartbeats 0 in theorem s12_C7x3 : K true s12_T s12_t 6 s12_D6 s12_G7x3 = true := rfl
set_option maxHeartbeats 0 in theorem s12_C7x4 : K true s12_T s12_t 6 s12_D6 s12_G7x4 = true := rfl
set_option maxHeartbeats 0 in theorem s12_C7x5 : K true s12_T s12_t 6 s12_D6 s12_G7x5 = true := rfl
set_option maxHeartbeats 0 in theorem s12_C7x6 : K true s12_T s12_t 6 s12_D6 s12_G7x6 = true := rfl
set_option maxHeartbeats 0 in theorem s12_C7x7 : K true s12_T s12_t 6 s12_D6 s12_G7x7 = true := rfl
set_option maxHeartbeats 0 in theorem s12_C7x8 : K true s12_T s12_t 6 s12_D6 s12_G7x8 = true := rfl
set_option maxHeartbeats 0 in theorem s12_C7x9 : K true s12_T s12_t 6 s12_D6 s12_G7x9 = true := rfl
set_option maxHeartbeats 0 in theorem s12_C7x10 : K true s12_T s12_t 6 s12_D6 s12_G7x10 = true := rfl
set_option maxHeartbeats 0 in theorem s12_C7x11 : K true s12_T s12_t 6 s12_D6 s12_G7x11 = true := rfl
set_option maxHeartbeats 0 in theorem s12_C7x12 : K true s12_T s12_t 6 s12_D6 s12_G7x12 = true := rfl
set_option maxHeartbeats 0 in theorem s12_C7x13 : K true s12_T s12_t 6 s12_D6 s12_G7x13 = true := rfl
set_option maxHeartbeats 0 in theorem s12_C7x14 : K true s12_T s12_t 6 s12_D6 s12_G7x14 = true := rfl
theorem s12_C7x15 : K true s12_T s12_t 6 s12_D6 s12_G7x15 = true := rfl
set_option maxHeartbeats 0 in theorem s12_C7x16 : K true s12_T s12_t 6 s12_D6 s12_G7x16 = true := rfl
set_option maxHeartbeats 0 in theorem s12_C7x17 : K true s12_T s12_t 6 s12_D6 s12_G7x17 = true := rfl
theorem s12_C7x18 : K true s12_T s12_t 6 s12_D6 s12_G7x18 = true := rfl
set_option maxHeartbeats 0 in theorem s12_C7x19 : K true s12_T s12_t 6 s12_D6 s12_G7x19 = true := rfl
set_option maxHeartbeats 0 in theorem s12_C7x20 : K true s12_T s12_t 6 s12_D6 s12_G7x20 = true := rfl
set_option maxHeartbeats 0 in theorem s12_C7x21 : K true s12_T s12_t 6 s12_D6 s12_G7x21 = true := rfl
theorem s12_I7 : LevelNT true s12_T 7 s12_D7 := (LN (LN (LN (LN (LL s12_B s12_W s12_I6 s12_C7x0) (LN (LL s12_B s12_W s12_I6 s12_C7x1) (LL s12_B s12_W s12_I6 s12_C7x2))) (LN (LL s12_B s12_W s12_I6 s12_C7x3) (LN (LL s12_B s12_W s12_I6 s12_C7x4) (LN (LL s12_B s12_W s12_I6 s12_C7x5) (LL s12_B s12_W s12_I6 s12_C7x6))))) (LN (LN (LN (LL s12_B s12_W s12_I6 s12_C7x7) (LL s12_B s12_W s12_I6 s12_C7x8)) (LL s12_B s12_W s12_I6 s12_C7x9)) (LL s12_B s12_W s12_I6 s12_C7x10))) (LN (LN (LN (LL s12_B s12_W s12_I6 s12_C7x11) (LL s12_B s12_W s12_I6 s12_C7x12)) (LN (LL s12_B s12_W s12_I6 s12_C7x13) (LL s12_B s12_W s12_I6 s12_C7x14))) (LN (LN (LL s12_B s12_W s12_I6 s12_C7x15) (LN (LN (LL s12_B s12_W s12_I6 s12_C7x16) (LL s12_B s12_W s12_I6 s12_C7x17)) (LL s12_B s12_W s12_I6 s12_C7x18))) (LN (LL s12_B s12_W s12_I6 s12_C7x19) (LN (LL s12_B s12_W s12_I6 s12_C7x20) (LL s12_B s12_W s12_I6 s12_C7x21))))))
noncomputable def s12_G8x0:=[([w8,w1,w2,w0,w3,w4,w5],[58,13,12,7,8,9,4,55,1,5,2,11,10,14,60,64,44,77,76,0]),([w8,w1,w2,w0,w4,w5],[1,2,7,8,56,6,9,5,10,11,14,3,4,58,13,77,12,76,20,59,57,0]),([w38,w1,w2,w0,w3,w4,w5],[59,63,10,14,1,2,9,6,3,68,20,5,80,84,11,58,4,66,55,0]),([w43,w1,w2,w0,w3,w4,w5],[59,11,10,12,60,20,67,1,55,2,6,3,4,69,9,0]),([w1,w2,w0,w63,w3,w4,w5],[58,55,13,12,25,4,57,1,10,2,68,60]),([w1,w2,w34,w0,w3,w4,w5],[56,1,2,6,9,10,65,12,24,3,62,4,58,69,87,96,64,68,0])]
noncomputable def s12_G8x1:=[([w1,w2,w0,w3,w70,w4,w5],[56,60,5,10,11,14,1,2,9,55,6,3,59,57,4,45,0]),([w29,w1,w2,w0,w3,w5],[16,9,6,11,1,69,23,14,55,8,56,3,10,33,70,5,7,58,2,20,60,63,0]),([w28,w1,w2,w0,w3,w4],[13,9,6,7,68,21,14,55,1,25,56,3,20,70,11,10,2,67,64,60,65,58,0]),([w6,w1,w2,w0,w3,w4,w5],[2,6,5,11,56,9,71,7,8,12,55,3,10,14,25,33,59,57,39,38,35,60,0]),([w45,w1,w2,w0,w3,w4,w5],[56,14,5,11,2,71,9,6,1,55,64,13,3,10,59,57,60,0]),([w10,w1,w2,w0,w3,w4,w5],[59,11,12,29,67,22,71,1,2,20,16,55,6,69,9,33,60,0]),([w11,w1,w2,w0,w3,w4,w5],[57,5,15,30,63,19,71,1,2,20,13,55,6,68,9,25,60,0]),([w1,w12,w2,w0,w3,w5],[1,10,9,6,11,55,2,15,61,5,7,8,3,70,40,20,33,4,67,69,60,0]),([w1,w13,w2,w0,w3,w4],[1,10,9,6,5,55,2,12,62,11,8,3,20,70,34,25,38,57,4,68,60,0])]
noncomputable def s12_G8x2:=[([w46,w1,w2,w0,w3,w4,w5],[56,10,5,11,1,70,3,4,2,55,64,12,6,14,59,57,60,0]),([w1,w7,w2,w0,w3,w4,w5],[1,6,5,11,56,4,70,7,3,8,13,55,14,10,25,33,59,57,22,19,36,60,0]),([w1,w12,w2,w0,w3,w4,w5],[59,10,11,40,67,39,1,70,2,55,15,3,69,4,20,33,60,0]),([w1,w13,w2,w0,w3,w4,w5],[57,10,5,34,63,38,1,70,2,55,12,3,68,4,20,25,60,0]),([w1,w2,w0,w62,w3,w4,w5],[58,55,13,12,33,4,59,1,10,69,60]),([w1,w2,w0,w3,w40,w4,w5],[58,59,9,13,12,6,4,1,2,3,56,66,20,93,68,104,69,0]),([w1,w2,w9,w0,w4,w5],[1,10,2,14,5,11,55,6,56,7,24,20,3,59,57,4,69,68,0])]
noncomputable def s12_G8x3:=[([w76,w1,w2,w0,w3,w4,w5],[55,59,35,36,33,25,57,13,12,1,44,60,0]),([w36,w1,w2,w0,w3,w4,w5],[57,67,10,14,1,2,9,6,3,69,24,11,79,83,65,5,58,4,55,0]),([w1,w2,w35,w0,w3,w4,w5],[56,1,2,6,9,10,66,12,20,3,61,4,58,68,91,100,69,64,0])]
noncomputable def s12_G8x4:=[([w1,w20,w2,w0,w3,w4,w5],[55,9,1,25,33,35,14,7,3,58,8,12,15,13,29,30,70,64,65,66,0]),([w75,w1,w2,w0,w3,w4,w5],[55,58,13,4,2,3,5,7,60,1,10,12,36,11,8,70]),([w10,w1,w2,w0,w3,w5],[2,14,4,29,11,55,1,6,61,8,5,7,16,71,20,33,9,69,60,67,0]),([w26,w1,w2,w0,w3,w5],[15,4,3,11,2,69,28,10,55,8,56,6,14,33,71,5,7,58,1,20,60,63,0]),([w11,w1,w2,w0,w3,w4],[2,14,4,30,5,55,1,6,62,11,8,13,20,71,25,19,57,9,68,60,0]),([w27,w1,w2,w0,w3,w4],[12,4,3,7,68,27,10,55,2,25,56,6,20,71,11,14,1,67,64,60,65,58,0]),([w14,w1,w2,w0,w3,w4,w5],[55,4,3,1,2,5,7,11,8,89,26,78,13,12,9,6,28,27,23,21,18,17,70,64,65,69,66,68,0]),([w1,w2,w9,w0,w3,w4,w5],[55,1,10,12,25,33,7,56,2,24,20,14,59,45,60,57,69,68,0]),([w44,w1,w2,w0,w3,w4,w5],[57,10,5,15,60,24,63,1,55,2,6,3,4,68,9,0]),([w18,w1,w2,w0,w3,w4,w5],[55,4,2,25,33,36,10,7,6,8,58,13,16,12,71,64,65,66,81,82,0]),([w74,w1,w2,w0,w3,w4,w5],[55,58,12,9,1,6,5,7,60,2,14,13,35,11,8,71])]
noncomputable def s12_D8:=(BN (BN (BL s12_G8x0) (BL s12_G8x1)) (BN (BL s12_G8x2) (BN (BL []) (BN (BL s12_G8x3) (BL s12_G8x4)))))
set_option maxHeartbeats 0 in theorem s12_C8x0 : K true s12_T s12_t 7 s12_D7 s12_G8x0 = true := rfl
set_option maxHeartbeats 0 in theorem s12_C8x1 : K true s12_T s12_t 7 s12_D7 s12_G8x1 = true := rfl
set_option maxHeartbeats 0 in theorem s12_C8x2 : K true s12_T s12_t 7 s12_D7 s12_G8x2 = true := rfl
set_option maxHeartbeats 0 in theorem s12_C8x3 : K true s12_T s12_t 7 s12_D7 s12_G8x3 = true := rfl
set_option maxHeartbeats 0 in theorem s12_C8x4 : K true s12_T s12_t 7 s12_D7 s12_G8x4 = true := rfl
theorem s12_I8 : LevelNT true s12_T 8 s12_D8 := (LN (LN (LL s12_B s12_W s12_I7 s12_C8x0) (LL s12_B s12_W s12_I7 s12_C8x1)) (LN (LL s12_B s12_W s12_I7 s12_C8x2) (LN levelEmpty (LN (LL s12_B s12_W s12_I7 s12_C8x3) (LL s12_B s12_W s12_I7 s12_C8x4)))))
noncomputable def s12_G9x0:=[([w1,w2,w0,w3,w4,w5],[1,10,2,14,9,6,5,11,20,8,68,3,7,69,25,33,71,70,4,0])]
noncomputable def s12_D9:=(BL s12_G9x0)
theorem s12_C9x0 : K true s12_T s12_t 8 s12_D8 s12_G9x0 = true := rfl
theorem s12_I9 : LevelNT true s12_T 9 s12_D9 := (LL s12_B s12_W s12_I8 s12_C9x0)
theorem s12_L : LowN true s12_R s12_T 10 := lowSearchT s12_B s12_I9 47 (rfl)
def stop_T : Nat := 0xfffcff00ff000000e0e0000000000000
def stop_R : List Nat := [0,1,2,3,4,5,6]
def stop_E : List (Nat × Nat × Nat) := [(0,52,53),(1,52,54),(2,49,53),(3,80,88),(4,37,53),(5,21,53),(6,24,88)]
theorem stop_B : baseOK stop_T stop_R stop_E = true := rfl
def stop_Z : List SliceD := [(0x55555555555555555555555555555555,10,[4,5,6,3,1,2])]
theorem stop_Y : ∀ s ∈ stop_Z, SliceN true stop_R stop_T s := by
  unfold stop_Z
  simp only [List.forall_mem_cons]
  exact ⟨mkSlice (w:=0) stop_B s12_B s12_L rfl,by simp⟩
def stop_C : RTree (Nat × List (Nat × Nat × Nat)) := (RL (0,[]))
def stop_t : Tabs := (1,0,stop_C.map (mkCut true stop_Z),RE,RE)
theorem stop_W : TabsP true stop_R stop_T stop_t := ⟨cutsGoodT stop_Y (rfl),RTree.allB_ok (rfl),RTree.allB_ok (rfl)⟩
noncomputable def stop_D8 : BTree StP := BL []
theorem stop_I8 : LevelNT true stop_T 8 stop_D8 := levelEmpty
noncomputable def stop_G9x0:=[([w1,w2,w0,w3,w4,w5,w73],[1])]
noncomputable def stop_D9:=(BL stop_G9x0)
theorem stop_C9x0 : K true stop_T stop_t 8 stop_D8 stop_G9x0 = true := rfl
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
noncomputable def m1_G3x0:=[([w1,w2,w0],[1,3,5,2,4,6])]
noncomputable def m1_D3:=(BL m1_G3x0)
theorem m1_C3x0 : K false m1_T m1_t 2 m1_D2 m1_G3x0 = true := rfl
theorem m1_I3 : LevelNT false m1_T 3 m1_D3 := (LL m1_B m1_W m1_I2 m1_C3x0)
theorem m1_L : LowN false m1_R m1_T 4 := lowSearchT m1_B m1_I3 63 (rfl)
def m2_T : Nat := 0xe888e080e888e080e888e080e888e080
def m2_R : List Nat := [0,1,2,3,4]
def m2_E : List (Nat × Nat × Nat) := [(0,6,7),(1,5,7),(2,3,7),(3,5,13),(4,3,19)]
theorem m2_B : baseOK m2_T m2_R m2_E = true := rfl
def m2_Z : List SliceD := [(0xf0f00000f0f00000f0f00000f0f0,4,[0,1,3])]
theorem m2_Y : ∀ s ∈ m2_Z, SliceN false m2_R m2_T s := by
  unfold m2_Z
  simp only [List.forall_mem_cons]
  exact ⟨mkSlice (w:=4) m2_B m1_B m1_L rfl,by simp⟩
def m2_C : RTree (Nat × List (Nat × Nat × Nat)) := (RL (0,[]))
def m2_t : Tabs := (1,12,m2_C.map (mkCut false m2_Z),(RN (RN (RN (RN (RL (13,12)) (RL (13,21))) (RL (14,6))) (RN (RN (RL (7,3)) (RL (19,17))) (RL (13,5)))) (RN (RN (RN (RL (14,12)) (RL (19,18))) (RL (13,25))) (RN (RN (RL (14,10)) (RL (19,11))) (RL (19,3))))),(RN (RN (RL (7,25,5,19,3,13)) (RL (7,12,6,13,5,14))) (RN (RL (13,26,12,19,3,14)) (RL (7,26,6,19,3,14)))))
theorem m2_W : TabsP false m2_R m2_T m2_t := ⟨cutsGoodT m2_Y (rfl),RTree.allB_ok (rfl),RTree.allB_ok (rfl)⟩
noncomputable def m2_D4 : BTree StP := BL []
theorem m2_I4 : LevelNT false m2_T 4 m2_D4 := levelEmpty
noncomputable def m2_G5x0:=[([w14,w1,w2,w0,w3,w4],[6,9,3,8,5,4,1,2,15,16,14])]
noncomputable def m2_D5:=(BL m2_G5x0)
theorem m2_C5x0 : K false m2_T m2_t 4 m2_D4 m2_G5x0 = true := rfl
theorem m2_I5 : LevelNT false m2_T 5 m2_D5 := (LL m2_B m2_W m2_I4 m2_C5x0)
noncomputable def m2_G6x0:=[([w1,w2,w0,w3,w4],[13,12,10,1,11,2,5,7,3,6,14,4,17,0])]
noncomputable def m2_D6:=(BL m2_G6x0)
theorem m2_C6x0 : K false m2_T m2_t 5 m2_D5 m2_G6x0 = true := rfl
theorem m2_I6 : LevelNT false m2_T 6 m2_D6 := (LL m2_B m2_W m2_I5 m2_C6x0)
theorem m2_L : LowN false m2_R m2_T 7 := lowSearchT m2_B m2_I6 48 (rfl)
def m3_T : Nat := 0xa8808880a8808880a8808880a8808880
def m3_R : List Nat := [0,1,2,3,4]
def m3_E : List (Nat × Nat × Nat) := [(0,6,7),(1,5,7),(2,3,7),(3,3,11),(4,13,29)]
theorem m3_B : baseOK m3_T m3_R m3_E = true := rfl
def m3_Z : List SliceD := []
theorem m3_Y : ∀ s ∈ m3_Z, SliceN false m3_R m3_T s := by
  intro s hs; cases hs
def m3_C : RTree (Nat × List (Nat × Nat × Nat)) := RE
def m3_t : Tabs := (0,9,m3_C.map (mkCut false m3_Z),(RN (RN (RN (RN (RL (29,28)) (RL (7,21))) (RL (29,25))) (RN (RL (7,6)) (RL (29,21)))) (RN (RN (RL (11,10)) (RL (7,3))) (RN (RL (11,9)) (RL (11,3))))),(RN (RL (7,25,21,11,3,29)) (RL (11,21,9,7,3,29))))
theorem m3_W : TabsP false m3_R m3_T m3_t := ⟨cutsGoodT m3_Y (rfl),RTree.allB_ok (rfl),RTree.allB_ok (rfl)⟩
noncomputable def m3_D4 : BTree StP := BL []
theorem m3_I4 : LevelNT false m3_T 4 m3_D4 := levelEmpty
noncomputable def m3_G5x0:=[([w1,w2,w0,w3,w4],[9,1,5,8,2,6,7,10,3,4,11])]
noncomputable def m3_D5:=(BL m3_G5x0)
theorem m3_C5x0 : K false m3_T m3_t 4 m3_D4 m3_G5x0 = true := rfl
theorem m3_I5 : LevelNT false m3_T 5 m3_D5 := (LL m3_B m3_W m3_I4 m3_C5x0)
theorem m3_L : LowN false m3_R m3_T 6 := lowSearchT m3_B m3_I5 48 (rfl)
def m4_T : Nat := 0xe8a8e8a8e8a8e8a8e8a8e8a8e8a8e8a8
def m4_R : List Nat := [0,1,2,3]
def m4_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,1,5),(3,6,14)]
theorem m4_B : baseOK m4_T m4_R m4_E = true := rfl
def m4_Z : List SliceD := []
theorem m4_Y : ∀ s ∈ m4_Z, SliceN false m4_R m4_T s := by
  intro s hs; cases hs
def m4_C : RTree (Nat × List (Nat × Nat × Nat)) := RE
def m4_t : Tabs := (0,7,m4_C.map (mkCut false m4_Z),(RN (RN (RN (RL (5,4)) (RL (5,1))) (RN (RL (3,1)) (RL (3,10)))) (RN (RN (RL (14,12)) (RL (14,6))) (RL (14,10)))),(RN (RL (3,12,10,5,1,14)) (RL (5,10,4,3,1,14))))
theorem m4_W : TabsP false m4_R m4_T m4_t := ⟨cutsGoodT m4_Y (rfl),RTree.allB_ok (rfl),RTree.allB_ok (rfl)⟩
noncomputable def m4_D3 : BTree StP := BL []
theorem m4_I3 : LevelNT false m4_T 3 m4_D3 := levelEmpty
noncomputable def m4_G4x0:=[([w1,w2,w0,w3],[7,2,5,3,4,6,1,8,9])]
noncomputable def m4_D4:=(BL m4_G4x0)
theorem m4_C4x0 : K false m4_T m4_t 3 m4_D3 m4_G4x0 = true := rfl
theorem m4_I4 : LevelNT false m4_T 4 m4_D4 := (LL m4_B m4_W m4_I3 m4_C4x0)
theorem m4_L : LowN false m4_R m4_T 5 := lowSearchT m4_B m4_I4 5 (rfl)
def m5_T : Nat := 0xa880a880a880a880a880a880a880a880
def m5_R : List Nat := [0,1,2,3]
def m5_E : List (Nat × Nat × Nat) := [(0,6,7),(1,5,7),(2,3,7),(3,3,11)]
theorem m5_B : baseOK m5_T m5_R m5_E = true := rfl
def m5_Z : List SliceD := []
theorem m5_Y : ∀ s ∈ m5_Z, SliceN false m5_R m5_T s := by
  intro s hs; cases hs
def m5_C : RTree (Nat × List (Nat × Nat × Nat)) := RE
def m5_t : Tabs := (0,9,m5_C.map (mkCut false m5_Z),(RN (RN (RN (RN (RL (13,12)) (RL (11,3))) (RL (11,9))) (RN (RL (11,10)) (RL (7,3)))) (RN (RN (RL (7,5)) (RL (13,9))) (RN (RL (7,6)) (RL (13,5))))),(RL (7,9,5,11,3,13)))
theorem m5_W : TabsP false m5_R m5_T m5_t := ⟨cutsGoodT m5_Y (rfl),RTree.allB_ok (rfl),RTree.allB_ok (rfl)⟩
noncomputable def m5_D3 : BTree StP := BL []
theorem m5_I3 : LevelNT false m5_T 3 m5_D3 := levelEmpty
noncomputable def m5_G4x0:=[([w1,w2,w0,w3],[1,2,6,9,3,4,5,7,8,10])]
noncomputable def m5_D4:=(BL m5_G4x0)
theorem m5_C4x0 : K false m5_T m5_t 3 m5_D3 m5_G4x0 = true := rfl
theorem m5_I4 : LevelNT false m5_T 4 m5_D4 := (LL m5_B m5_W m5_I3 m5_C4x0)
theorem m5_L : LowN false m5_R m5_T 5 := lowSearchT m5_B m5_I4 5 (rfl)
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
noncomputable def m6_G4x0:=[([w1,w2,w0,w3],[4,6,3,7,5,1,2,8,9])]
noncomputable def m6_D4:=(BL m6_G4x0)
theorem m6_C4x0 : K false m6_T m6_t 3 m6_D3 m6_G4x0 = true := rfl
theorem m6_I4 : LevelNT false m6_T 4 m6_D4 := (LL m6_B m6_W m6_I3 m6_C4x0)
theorem m6_L : LowN false m6_R m6_T 5 := lowSearchT m6_B m6_I4 5 (rfl)
def m7_T : Nat := 0xeaaac880eaaac880eaaac880eaaac880
def m7_R : List Nat := [0,1,2,3,4]
def m7_E : List (Nat × Nat × Nat) := [(0,6,7),(1,5,7),(2,3,7),(3,3,11),(4,1,17)]
theorem m7_B : baseOK m7_T m7_R m7_E = true := rfl
def m7_Z : List SliceD := [(0xffff0000ffff0000ffff0000ffff,5,[1,0,2,3]),(0xcccccccccccccccccccccccccccccccc,5,[0,2,3,4])]
theorem m7_Y : ∀ s ∈ m7_Z, SliceN false m7_R m7_T s := by
  unfold m7_Z
  simp only [List.forall_mem_cons]
  exact ⟨mkSlice (w:=0) m7_B m5_B m5_L rfl,mkSlice (w:=2) m7_B m6_B m6_L rfl,by simp⟩
def m7_C : RTree (Nat × List (Nat × Nat × Nat)) := (RN (RL (0,[])) (RL (1,[])))
def m7_t : Tabs := (2,12,m7_C.map (mkCut false m7_Z),(RN (RN (RN (RN (RL (14,12)) (RL (14,26))) (RL (7,3))) (RN (RN (RL (7,5)) (RL (14,22))) (RL (11,10)))) (RN (RN (RN (RL (17,16)) (RL (17,5))) (RL (11,3))) (RN (RN (RL (7,6)) (RL (17,9))) (RL (11,9))))),(RN (RL (7,28,6,17,5,14)) (RL (11,28,10,17,9,14))))
theorem m7_W : TabsP false m7_R m7_T m7_t := ⟨cutsGoodT m7_Y (rfl),RTree.allB_ok (rfl),RTree.allB_ok (rfl)⟩
noncomputable def m7_D5 : BTree StP := BL []
theorem m7_I5 : LevelNT false m7_T 5 m7_D5 := levelEmpty
noncomputable def m7_G6x0:=[([w1,w2,w0,w3,w4],[9,11,3,2,14,4,6,10,13,5,8,1,15,7,12,16])]
noncomputable def m7_D6:=(BL m7_G6x0)
theorem m7_C6x0 : K false m7_T m7_t 5 m7_D5 m7_G6x0 = true := rfl
theorem m7_I6 : LevelNT false m7_T 6 m7_D6 := (LL m7_B m7_W m7_I5 m7_C6x0)
theorem m7_L : LowN false m7_R m7_T 7 := lowSearchT m7_B m7_I6 48 (rfl)
def m8_T : Nat := 0xe8a8a8a8e8a8a8a8e8a8a8a8e8a8a8a8
def m8_R : List Nat := [0,1,2,3,4]
def m8_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,1,5),(3,22,30),(4,14,30)]
theorem m8_B : baseOK m8_T m8_R m8_E = true := rfl
def m8_Z : List SliceD := [(0xffff0000ffff0000ffff0000ffff0000,5,[0,1,2,3])]
theorem m8_Y : ∀ s ∈ m8_Z, SliceN false m8_R m8_T s := by
  unfold m8_Z
  simp only [List.forall_mem_cons]
  exact ⟨mkSlice (w:=16) m8_B m4_B m4_L rfl,by simp⟩
def m8_C : RTree (Nat × List (Nat × Nat × Nat)) := (RL (0,[]))
def m8_t : Tabs := (1,0,m8_C.map (mkCut false m8_Z),RE,RE)
theorem m8_W : TabsP false m8_R m8_T m8_t := ⟨cutsGoodT m8_Y (rfl),RTree.allB_ok (rfl),RTree.allB_ok (rfl)⟩
noncomputable def m8_D4 : BTree StP := BL []
theorem m8_I4 : LevelNT false m8_T 4 m8_D4 := levelEmpty
noncomputable def m8_G5x0:=[([w1,w2,w0,w3,w4],[1])]
noncomputable def m8_D5:=(BL m8_G5x0)
theorem m8_C5x0 : K false m8_T m8_t 4 m8_D4 m8_G5x0 = true := rfl
theorem m8_I5 : LevelNT false m8_T 5 m8_D5 := (LL m8_B m8_W m8_I4 m8_C5x0)
theorem m8_L : LowN false m8_R m8_T 6 := lowSearchT m8_B m8_I5 48 (rfl)
def m9_T : Nat := 0xe888e080e080e000e888e080e080e000
def m9_R : List Nat := [0,1,2,3,4,5]
def m9_E : List (Nat × Nat × Nat) := [(0,12,13),(1,12,14),(2,9,13),(3,5,13),(4,7,23),(5,7,39)]
theorem m9_B : baseOK m9_T m9_R m9_E = true := rfl
def m9_Z : List SliceD := [(0xffff0000ffff0000ffff0000ffff0000,7,[0,1,2,3,5]),(0xffffffff00000000ffffffff00000000,7,[0,1,2,3,4]),(0x880088008800880088008800880088,4,[2,4,5]),(0xffff0000ffff0000ffff0000ffff,6,[2,3,0,1,5]),(0xf0f00000f0f00000f0f00000f0f0,5,[3,0,1,5]),(0xffffffff00000000ffffffff,6,[2,3,0,1,4]),(0xf0f0f0f000000000f0f0f0f0,5,[3,0,1,4]),(0xcccccccccccccccccccccccccccccccc,7,[2,0,4,5,3]),(0xff00ff00ff00ff00ff00ff00ff00ff00,6,[2,0,1,4,5]),(0xaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa,7,[2,1,4,5,3]),(0xf0f0000000000000f0f000000000,4,[0,1,3]),(0xf0f0000000000000f0f00000,4,[0,1,3])]
theorem m9_Y : ∀ s ∈ m9_Z, SliceN false m9_R m9_T s := by
  unfold m9_Z
  simp only [List.forall_mem_cons]
  exact ⟨mkSlice (w:=16) m9_B m2_B m2_L rfl,mkSlice (w:=32) m9_B m2_B m2_L rfl,mkSlice (w:=3) m9_B m1_B m1_L rfl,mkSlice (w:=0) m9_B m3_B m3_L rfl,mkSlice (w:=4) m9_B m4_B m4_L rfl,mkSlice (w:=0) m9_B m3_B m3_L rfl,mkSlice (w:=4) m9_B m4_B m4_L rfl,mkSlice (w:=2) m9_B m7_B m7_L rfl,mkSlice (w:=8) m9_B m8_B m8_L rfl,mkSlice (w:=1) m9_B m7_B m7_L rfl,mkSlice (w:=36) m9_B m1_B m1_L rfl,mkSlice (w:=20) m9_B m1_B m1_L rfl,by simp⟩
def m9_C : RTree (Nat × List (Nat × Nat × Nat)) := (RN (RN (RN (RN (RL (2,[])) (RL (8,[]))) (RN (RL (11,[])) (RL (0,[(0,0,1)])))) (RN (RN (RL (6,[])) (RL (5,[]))) (RN (RL (0,[])) (RL (1,[(0,0,4)]))))) (RN (RN (RN (RL (4,[])) (RL (9,[]))) (RN (RL (7,[])) (RL (1,[(0,0,1)])))) (RN (RN (RL (10,[])) (RL (3,[]))) (RN (RL (1,[])) (RL (0,[(0,0,4)]))))))
def m9_t : Tabs := (16,40,m9_C.map (mkCut false m9_Z),(RN (RN (RN (RN (RN (RN (RL (14,12)) (RL (13,57))) (RL (23,19))) (RN (RL (13,21)) (RL (39,35)))) (RN (RN (RN (RL (51,49)) (RL (14,11))) (RL (13,7))) (RN (RL (13,27)) (RL (14,42))))) (RN (RN (RN (RN (RL (51,50)) (RL (14,28))) (RL (23,21))) (RN (RL (13,37)) (RL (13,53)))) (RN (RN (RN (RL (51,19)) (RL (14,40))) (RL (14,38))) (RN (RL (51,43)) (RL (13,44)))))) (RN (RN (RN (RN (RN (RL (13,12)) (RL (23,27))) (RL (39,37))) (RN (RL (14,10)) (RL (14,22)))) (RN (RN (RN (RL (39,7)) (RL (51,58))) (RL (39,38))) (RN (RL (13,43)) (RL (14,26))))) (RN (RN (RN (RN (RL (51,35)) (RL (14,44))) (RL (13,5))) (RN (RL (14,6)) (RL (23,22)))) (RN (RN (RN (RL (23,7)) (RL (14,24))) (RL (13,9))) (RN (RL (51,27)) (RL (13,28))))))),(RN (RN (RN (RN (RL (13,38,12,39,5,14)) (RL (13,38,12,39,37,14))) (RN (RL (23,57,21,51,19,13)) (RL (14,21,12,23,22,13)))) (RN (RN (RL (14,53,12,51,6,13)) (RL (13,38,44,39,5,14))) (RN (RL (23,43,19,13,7,51)) (RL (14,57,12,51,42,13))))) (RN (RN (RN (RL (51,7,35,23,19,39)) (RL (13,22,12,23,21,14))) (RN (RL (39,27,35,13,7,51)) (RL (14,37,12,39,38,13)))) (RN (RN (RL (13,22,12,23,5,14)) (RL (13,22,28,23,5,14))) (RN (RL (13,58,12,51,9,14)) (RL (13,58,12,51,41,14)))))))
theorem m9_W : TabsP false m9_R m9_T m9_t := ⟨cutsGoodT m9_Y (rfl),RTree.allB_ok (rfl),RTree.allB_ok (rfl)⟩
noncomputable def m9_D4 : BTree StP := BL []
theorem m9_I4 : LevelNT false m9_T 4 m9_D4 := levelEmpty
noncomputable def m9_G5x0:=[([w6,w10,w7,w13,w3],[13,23,19,6,4,9,29,16,8,41,14]),([w6,w11,w7,w12,w3],[14,26,18,8,7,11,30,15,6,41,13])]
noncomputable def m9_D5:=(BL m9_G5x0)
theorem m9_C5x0 : K false m9_T m9_t 4 m9_D4 m9_G5x0 = true := rfl
theorem m9_I5 : LevelNT false m9_T 5 m9_D5 := (LL m9_B m9_W m9_I4 m9_C5x0)
noncomputable def m9_G6x0:=[([w1,w7,w12,w9,w5],[41,44,2,7,3,43,1,13,46]),([w1,w7,w13,w9,w4],[41,45,2,4,3,42,1,14,46]),([w14,w6,w7,w3,w4,w5],[41,13,40,6,21,4,8,7,5,9,11,14,39,42,43]),([w6,w10,w13,w2,w0,w3],[9,4,1,16,41,6,57,2,43,0]),([w6,w11,w12,w2,w0,w3],[11,7,1,15,41,8,60,2,42,0]),([w6,w10,w2,w9,w5],[41,31,1,9,42,7,11,6,4,43,59]),([w6,w11,w2,w9,w4],[41,32,1,11,43,4,9,8,7,42,59]),([w6,w10,w7,w2,w3,w5],[14,21,8,7,29,41,6,4,9,11,42,5,57,0]),([w6,w11,w7,w2,w3,w4],[13,21,6,4,30,41,8,7,11,9,43,5,60,0]),([w6,w1,w7,w12,w3,w5],[41,14,8,1,15,6,11,7,3,42,21,18,60,0]),([w6,w1,w7,w13,w3,w4],[41,13,6,1,16,8,9,4,3,43,21,19,57,0]),([w10,w1,w7,w13,w0,w3],[9,16,13,1,8,41,4,2,57,12,42,0]),([w11,w1,w7,w12,w0,w3],[11,15,44,1,18,7,12,41,6,43,24,2,0])]
noncomputable def m9_D6:=(BL m9_G6x0)
set_option maxHeartbeats 0 in theorem m9_C6x0 : K false m9_T m9_t 5 m9_D5 m9_G6x0 = true := rfl
theorem m9_I6 : LevelNT false m9_T 6 m9_D6 := (LL m9_B m9_W m9_I5 m9_C6x0)
noncomputable def m9_G7x0:=[([w1,w7,w2,w9,w4,w5],[41,2,4,8,7,6,9,44,3,45,46,11,0]),([w1,w12,w2,w9,w0,w5],[41,44,2,3,26,4,20,1,7,42,43,0]),([w1,w13,w2,w9,w0,w4],[41,45,2,3,23,7,20,1,4,43,42,0]),([w58,w1,w2,w0,w3,w4,w5],[41,45,1,4,5,10,49,42,3,44,43]),([w6,w10,w2,w0,w3,w5],[42,16,31,15,1,18,12,41,11,43,6,5,10,59,65,58,0]),([w6,w11,w2,w0,w3,w4],[43,15,18,32,12,16,41,5,9,42,1,8,10,59,66,58,0]),([w1,w12,w2,w0,w3,w68,w5],[41,13,44,22,6,2,18,1,25,3,7]),([w10,w1,w13,w2,w0,w3],[41,13,9,1,16,4,2,14,23,57,43,19,10,42,0]),([w11,w1,w12,w2,w0,w3],[41,14,11,1,15,44,7,13,26,2,18,10,43,60,0]),([w10,w1,w2,w0,w3,w66,w5],[41,13,1,16,6,22,27,25,42,2,18,15,10,61]),([w6,w1,w2,w9,w0,w4,w5],[41,1,42,11,7,8,43,6,5,3,9,4]),([w1,w7,w12,w0,w3,w5],[44,3,7,18,15,2,1,12,20,41,43,22,58,42,0]),([w1,w7,w13,w0,w3,w4],[45,22,4,2,16,1,19,12,20,41,42,3,58,43,0]),([w1,w13,w2,w0,w3,w69,w4],[41,14,45,28,8,2,19,1,17,3,4]),([w14,w6,w2,w0,w3,w4,w5],[41,32,30,21,6,1,4,8,7,3,9,11,31,29,42,43,58,0]),([w54,w1,w2,w0,w3,w5],[41,13,42,2,15,1,11,18,10,12]),([w55,w1,w2,w0,w3,w4],[41,14,43,2,16,1,9,19,10,12]),([w1,w2,w9,w0,w4,w72],[41,44,5,2,3,4,8,28,1,19,27,7,42])]
noncomputable def m9_G7x1:=[([w17,w1,w2,w0,w3,w4,w5],[41,21,59,1,4,8,3,7,6,2,5,9,11]),([w14,w1,w7,w0,w3,w4,w5],[41,35,13,2,6,21,4,8,7,5,9,11,12,36,14,42,43,58,0]),([w6,w1,w7,w2,w3,w4,w5],[41,13,30,6,21,4,8,7,3,9,11,5,14,29,42,43,0]),([w1,w7,w2,w9,w0,w4,w5],[41,45,2,4,3,44,5,46,7,42,43]),([w6,w1,w12,w2,w0,w3,w5],[41,11,15,8,1,7,6,42,3,10,60,67,0]),([w6,w1,w13,w2,w0,w3,w4],[41,9,16,6,1,4,8,43,3,10,57,68,0]),([w10,w1,w7,w2,w0,w3,w5],[41,42,2,12,7,8,11,24,6,9,4,5,57,0]),([w10,w1,w13,w2,w0,w3,w5],[14,41,23,2,4,57,9,1,43,19,10]),([w10,w1,w13,w2,w0,w3,w4],[13,9,41,44,23,2,7,19,10,57]),([w11,w1,w7,w2,w0,w3,w4],[41,43,2,4,12,6,9,24,8,11,7,5,44,56,0]),([w11,w1,w12,w2,w0,w3,w4],[13,41,44,1,11,26,7,18,10,60]),([w11,w1,w12,w2,w0,w3,w5],[14,11,41,45,2,15,12,44,18,10]),([w14,w1,w2,w0,w3,w40,w4,w5],[33,27,1,2,8,6,17,21,41,10,12,42,51,53,61]),([w6,w1,w2,w9,w4,w5],[41,1,9,4,8,17,6,7,25,11,59,5,10,42,43,0]),([w10,w1,w2,w9,w0,w5],[41,42,2,4,5,1,17,11,9,12,0]),([w11,w1,w2,w9,w0,w4],[41,43,2,7,5,1,25,9,11,12,0]),([w11,w1,w2,w0,w3,w67,w4],[41,14,1,15,8,28,27,17,43,2,19,16,10,61]),([w1,w2,w9,w0,w71,w5],[41,45,5,2,3,4,6,22,1,18,27,7,43]),([w1,w61,w2,w0,w3,w4,w5],[41,45,2,4,5,10,49,42,3,44,43])]
noncomputable def m9_D7:=(BN (BL m9_G7x0) (BL m9_G7x1))
set_option maxHeartbeats 0 in theorem m9_C7x0 : K false m9_T m9_t 6 m9_D6 m9_G7x0 = true := rfl
set_option maxHeartbeats 0 in theorem m9_C7x1 : K false m9_T m9_t 6 m9_D6 m9_G7x1 = true := rfl
theorem m9_I7 : LevelNT false m9_T 7 m9_D7 := (LN (LL m9_B m9_W m9_I6 m9_C7x0) (LL m9_B m9_W m9_I6 m9_C7x1))
noncomputable def m9_G8x0:=[([w1,w2,w0,w3,w70,w4,w5],[42,5,3,43,49,4,7,2,1,10,12,24,20,34,41,0]),([w6,w1,w2,w0,w3,w4,w5],[9,16,1,8,41,38,5,29,15,42,12,18,6,43,59,37,30,11,50,58,49,47,48,69,70,0]),([w10,w1,w2,w0,w3,w4,w5],[44,13,9,5,1,50,2,12,41,42,10,22,17,47,49,48,0]),([w11,w1,w2,w0,w3,w4,w5],[45,14,11,5,1,50,17,2,12,41,10,28,51,48,49,47,0]),([w1,w2,w0,w63,w3,w4,w5],[41,45,14,2,3,1,5,43,48,50,46,47]),([w1,w12,w2,w0,w3,w5],[13,26,16,2,3,41,1,18,6,44,15,20,8,46,10,17,14,0]),([w1,w13,w2,w0,w3,w4],[14,23,15,2,3,41,1,19,45,6,16,17,20,46,10,43,0]),([w1,w2,w34,w0,w3,w4,w5],[45,5,2,12,3,44,25,1,10,20,62,24,52,47,48])]
noncomputable def m9_G8x1:=[([w1,w20,w2,w0,w3,w4,w5],[41,13,2,3,6,4,9,18,19,8,7,11,72,5,14,47,48,50,46,42,61]),([w1,w7,w2,w0,w3,w4,w5],[9,16,2,8,14,3,44,41,12,15,6,45,22,5,46,13,58,49,0]),([w1,w12,w2,w0,w3,w4,w5],[44,3,13,26,2,41,1,20,18,10,42,17,47,46,49,48,0]),([w1,w13,w2,w0,w3,w4,w5],[45,3,14,23,2,41,1,20,19,17,10,48,51,46,49,47,0]),([w10,w1,w2,w0,w3,w5],[13,9,16,1,5,41,2,22,6,44,4,8,10,12,50,17,49,55,0]),([w11,w1,w2,w0,w3,w4],[14,11,15,1,5,41,2,28,45,6,17,7,10,12,50,43,49,0]),([w1,w2,w35,w0,w3,w4,w5],[44,5,2,12,3,45,17,1,10,20,63,24,51,48,47]),([w14,w1,w2,w0,w3,w4,w5],[41,13,21,2,1,6,4,8,7,9,11,10,12,14,53,52,51,46,54,62,63,0]),([w1,w2,w9,w0,w3,w4,w5],[41,2,1,5,34,15,3,25,45,16,8,48,42,47,44]),([w1,w2,w0,w62,w3,w4,w5],[41,44,13,2,3,1,5,42,47,50,46,48]),([w1,w2,w0,w3,w40,w4,w5],[42,27,3,33,1,5,2,48,12,17,61,10,47,51,50,46,49,64,0]),([w1,w2,w9,w0,w4,w5],[2,5,1,3,4,7,41,12,8,45,25,20,17,42,48,47,44,0]),([w18,w1,w2,w0,w3,w4,w5],[41,13,1,15,6,16,3,22,28,5,8,26,71,14,23,46,42,47,48,50,61])]
noncomputable def m9_D8:=(BN (BL m9_G8x0) (BL m9_G8x1))
set_option maxHeartbeats 0 in theorem m9_C8x0 : K false m9_T m9_t 7 m9_D7 m9_G8x0 = true := rfl
set_option maxHeartbeats 0 in theorem m9_C8x1 : K false m9_T m9_t 7 m9_D7 m9_G8x1 = true := rfl
theorem m9_I8 : LevelNT false m9_T 8 m9_D8 := (LN (LL m9_B m9_W m9_I7 m9_C8x0) (LL m9_B m9_W m9_I7 m9_C8x1))
noncomputable def m9_G9x0:=[([w1,w2,w0,w3,w4,w5],[9,16,1,3,2,8,24,5,17,6,15,48,12,46,10,50,47,0])]
noncomputable def m9_D9:=(BL m9_G9x0)
theorem m9_C9x0 : K false m9_T m9_t 8 m9_D8 m9_G9x0 = true := rfl
theorem m9_I9 : LevelNT false m9_T 9 m9_D9 := (LL m9_B m9_W m9_I8 m9_C9x0)
theorem m9_L : LowN false m9_R m9_T 10 := lowSearchT m9_B m9_I9 47 (rfl)
def mtop_T : Nat := 0xfffcff00ff000000e0e0000000000000
def mtop_R : List Nat := [0,1,2,3,4,5,6]
def mtop_E : List (Nat × Nat × Nat) := [(0,52,53),(1,52,54),(2,49,53),(3,80,88),(4,37,53),(5,21,53),(6,24,88)]
theorem mtop_B : baseOK mtop_T mtop_R mtop_E = true := rfl
def mtop_Z : List SliceD := [(0x55555555555555555555555555555555,10,[4,5,6,3,1,2])]
theorem mtop_Y : ∀ s ∈ mtop_Z, SliceN false mtop_R mtop_T s := by
  unfold mtop_Z
  simp only [List.forall_mem_cons]
  exact ⟨mkSlice (w:=0) mtop_B m9_B m9_L rfl,by simp⟩
def mtop_C : RTree (Nat × List (Nat × Nat × Nat)) := (RL (0,[]))
def mtop_t : Tabs := (1,0,mtop_C.map (mkCut false mtop_Z),RE,RE)
theorem mtop_W : TabsP false mtop_R mtop_T mtop_t := ⟨cutsGoodT mtop_Y (rfl),RTree.allB_ok (rfl),RTree.allB_ok (rfl)⟩
noncomputable def mtop_D9 : BTree StP := BL []
theorem mtop_I9 : LevelNT false mtop_T 9 mtop_D9 := levelEmpty
noncomputable def mtop_G10x0:=[([w1,w2,w0,w3,w4,w5,w73],[1])]
noncomputable def mtop_D10:=(BL mtop_G10x0)
theorem mtop_C10x0 : K false mtop_T mtop_t 9 mtop_D9 mtop_G10x0 = true := rfl
theorem mtop_I10 : LevelNT false mtop_T 10 mtop_D10 := (LL mtop_B mtop_W mtop_I9 mtop_C10x0)
theorem mtop_L : LowN false mtop_R mtop_T 11 := lowSearchT mtop_B mtop_I10 53 (rfl)


def target (x : Fin 7 → Bool) : Bool := (340266769826871932849465535979627479040 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)
def theInputs : List Sig := rootsW [0,1,2,3,4,5,6]
def graph : Sig := W stop_T
theorem sameT : mtop_T = stop_T := rfl
theorem graph_eq_T : stop_T = 340266769826871932849465535979627479040 := rfl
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

def tableWitness : Circuit := ⟨[⟨.or, [6, 0]⟩, ⟨.or, [5, 4]⟩, ⟨.or, [7, 1]⟩, ⟨.and, [9, 5]⟩, ⟨.and, [6, 8]⟩, ⟨.and, [1, 6]⟩, ⟨.and, [4, 10]⟩, ⟨.or, [12, 2]⟩, ⟨.and, [3, 11]⟩, ⟨.and, [14, 13]⟩, ⟨.or, [16, 15]⟩], 17⟩

set_option maxHeartbeats 0 in
theorem upper : HasCircuitSize 7 target 11 := by
  refine ⟨tableWitness, by simp [FanInTwo, tableWitness], by decide, ?_⟩
  decide +kernel

theorem lower (t : ℕ) (h : HasCircuitSize 7 target t) : 11 ≤ t := by
  by_contra! small
  obtain ⟨C, legal, size, eval⟩ := h
  apply tooSmall
  exact ⟨C, legal, by omega, eval⟩

end PEqualNP.Outside.V_meta_112537__k11

theorem PEqualNP.Outside.V_meta_112537__k11 : (PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (340266769826871932849465535979627479040 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 11 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (340266769826871932849465535979627479040 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 11 ≤ t) :=
  ⟨PEqualNP.Outside.V_meta_112537__k11.upper, PEqualNP.Outside.V_meta_112537__k11.lower⟩
