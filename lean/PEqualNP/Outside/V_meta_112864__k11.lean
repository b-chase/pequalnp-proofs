import PEqualNP.Defs

namespace PEqualNP.Outside.V_meta_112864__k11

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
def w0:=0xaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa
def w1:=0xcccccccccccccccccccccccccccccccc
def w2:=0xf0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0
def w3:=0xff00ff00ff00ff00ff00ff00ff00ff00
def w4:=0xffff0000ffff0000ffff0000ffff0000
def w5:=0xffffffff00000000ffffffff00000000
def w6:=0xffffccccffffccccffffccccffffcccc
def w7:=0xfffffffff0f0f0f0fffffffff0f0f0f0
def w8:=0xfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfc
def w9:=0xaa00aa00aa00aa00aa00aa00aa00aa00
def w10:=0xaa00aa00aa00aa00aa00aa00aa00aa
def w11:=0xaaaa8888aaaa8888aaaa8888aaaa8888
def w12:=0xaaaaaaaaa0a0a0a0aaaaaaaaa0a0a0a0
def w13:=0xffccffccffccffccffccffccffccffcc
def w14:=0xfff0fff0fff0fff0fff0fff0fff0fff0
def w15:=0xeeeecccceeeecccceeeecccceeeecccc
def w16:=0xfafafafaf0f0f0f0fafafafaf0f0f0f0
def w17:=0xf0f0f0f000000000f0f0f0f00000000
def w18:=0x33330000333300003333000033330000
def w19:=0x88888888888888888888888888888888
def w20:=0xa0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0
def w21:=0xaaaa0000aaaa0000aaaa0000aaaa0000
def w22:=0xaaaaaaaa00000000aaaaaaaa00000000
def w23:=0xf000f000f000f000f000f000f000f00
def w24:=0xf0f0c0c0f0f0c0c0f0f0c0c0f0f0c0c
def w25:=0x33003300330033003300330033003300
def w26:=0x33333333303030303333333330303030
def w27:=0xc0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c
def w28:=0x30303030303030303030303030303030
def w29:=0xcfcccfcccfcccfcccfcccfcccfcccfcc
def w30:=0xeecceecceecceecceecceecceecceecc
def w31:=0xf3f0f3f0f3f0f3f0f3f0f3f0f3f0f3f0
def w32:=0xfaf0faf0faf0faf0faf0faf0faf0faf0
def w33:=0xa0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a
def w34:=0xf0c0f0c0f0c0f0c0f0c0f0c0f0c0f0c
def w35:=0x22222222222222222222222222222222
def w36:=0x33303330333033303330333033303330
def w37:=0xa8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8
def w38:=0xaaaaaaaa00000000aaaaaaaa
def w39:=0xaaaa0000aaaa0000aaaa0000aaaa
def w40:=0xaa88aa88aa88aa88aa88aa88aa88aa88
def w41:=0xaaa0aaa0aaa0aaa0aaa0aaa0aaa0aaa0
def w42:=0xecececececececececececececececec
def w43:=0xf8f8f8f8f8f8f8f8f8f8f8f8f8f8f8f8
def w44:=0xffffff00ffffff00ffffff00ffffff00
def w45:=0xffffffffff00ff00ffffffffff00ff00
def w46:=0xff00ff0000000000ff00ff00
def w47:=0xffccffcc00000000ffccffcc
def w48:=0xff000000ff000000ff000000ff00
def w49:=0xfff00000fff00000fff00000fff0
def w50:=0xc0e0c0e0c0e0c0e0c0e0c0e0c0e0c0e
def w51:=0x30323032303230323032303230323032
def w52:=0xcceecceecceecceecceecceecceeccee
def w53:=0xf0faf0faf0faf0faf0faf0faf0faf0fa
def w54:=0x2020202020202020202020202020202
def w55:=0xa0a08080a0a08080a0a08080a0a0808
def w56:=0xe0e0c0c0e0e0c0c0e0e0c0c0e0e0c0c
def w57:=0x22222222202020202222222220202020
def w58:=0x32323232303030303232323230303030
def w59:=0x88aa88aa88aa88aa88aa88aa88aa88aa
def w60:=0xa0aaa0aaa0aaa0aaa0aaa0aaa0aaa0aa
def w61:=0xaaaaaa00aaaaaa00aaaaaa00aaaaaa00
def w62:=0xaaaaaaaaaa00aa00aaaaaaaaaa00aa00
def w63:=0xccccccccc0c0c0c0ccccccccc0c0c0c0
def w64:=0xeeeeeeeeececececeeeeeeeeecececec
def w65:=0xf0f0c0c0f0f0c0c0f0f0c0c0f0f0c0c0
def w66:=0xfafaf8f8fafaf8f8fafaf8f8fafaf8f8
def w67:=0xfc00fc00fc00fc00fc00fc00fc00fc00
def w68:=0xffffffffffff0000ffffffffffff0000
def w69:=0xcc00cc00cc00cc00cc00cc00cc00cc
def w70:=0xf000f000f000f000f000f000f000f0
def w71:=0xfc00fc00fc00fc00fc00fc00fc00fc
def w72:=0x3000300030003000300030003000300
def w73:=0xe0c0e0c0e0c0e0c0e0c0e0c0e0c0e0c
def w74:=0xf0f0f000f0f0f000f0f0f000f0f0f00
def w75:=0x32303230323032303230323032303230
def w76:=0x33333333330033003333333333003300
def w77:=0x54fc54fc54fc54fc54fc54fc54fc54fc
def w78:=0x888888888a8a8a8a888888888a8a8a8a
def w79:=0xa0a0a2a2a0a0a2a2a0a0a2a2a0a0a2a2
def w80:=0xaaa8aaa8aaa8aaa8aaa8aaa8aaa8aaa8
def w81:=0xc0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0
def w82:=0xcc00cc00cc00cc00cc00cc00cc00cc00
def w83:=0xccfcccfcccfcccfcccfcccfcccfcccfc
def w84:=0xeeeceeeceeeceeeceeeceeeceeeceeec
def w85:=0xf000f000f000f000f000f000f000f000
def w86:=0xf0fcf0fcf0fcf0fcf0fcf0fcf0fcf0fc
def w87:=0xfaf8faf8faf8faf8faf8faf8faf8faf8
def w88:=0xfcccfcccfcccfcccfcccfcccfcccfccc
def w89:=0xfcf0fcf0fcf0fcf0fcf0fcf0fcf0fcf0
def w90:=0xfefcfefcfefcfefcfefcfefcfefcfefc
def w91:=0xffc0ffc0ffc0ffc0ffc0ffc0ffc0ffc0
def w92:=0xffccffccf0c0f0c0ffccffccf0c0f0c0
def w93:=0xffccffccffc0ffc0ffccffccffc0ffc0
def w94:=0xfff0ccc0fff0ccc0fff0ccc0fff0ccc0
def w95:=0xfff0ffc0fff0ffc0fff0ffc0fff0ffc0
def w96:=0xfffcfffcfffcfffcfffcfffcfffcfffc
def w97:=0xffff8888ffff8888ffff8888ffff8888
def w98:=0xffffc0c0ffffc0c0ffffc0c0ffffc0c0
def w99:=0xffffcc00ffffcc00ffffcc00ffffcc00
def w100:=0xfffff000fffff000fffff000fffff000
def w101:=0xfffff0f0fffff0f0fffff0f0fffff0f0
def w102:=0xffffffffa0a0a0a0ffffffffa0a0a0a0
def w103:=0xffffffffc0c0c0c0ffffffffc0c0c0c0
def w104:=0xffffffffcc00cc00ffffffffcc00cc00
def w105:=0xffffffffccccccccffffffffcccccccc
def w106:=0xfffffffff000f000fffffffff000f000
def w107:=0xffffffffffffffff0000000000000000
def w108:=0xa0a0a0a000000000a0a0a0a
def w109:=0xf0c0f0c000000000f0c0f0c
def w110:=0xaa88aa8800000000aa88aa88
def w111:=0xcccccccc00000000cccccccc
def w112:=0xf0f0f0f000000000f0f0f0f0
def w113:=0xfcfcfcfc00000000fcfcfcfc
def w114:=0xfffcfffc00000000fffcfffc
def w115:=0x2222000022220000222200002222
def w116:=0x3330000033300000333000003330
def w117:=0xaaa00000aaa00000aaa00000aaa0
def w118:=0xcccc0000cccc0000cccc0000cccc
def w119:=0xf0f00000f0f00000f0f00000f0f0
def w120:=0xfcfc0000fcfc0000fcfc0000fcfc
def w121:=0xfffc0000fffc0000fffc0000fffc
def w122:=0xa222a000a222a000a222a000a222a
def w123:=0x2200220a2a0a2a002200220a2a0a2a
def w124:=0xaa008800aa008800aa008800aa0088
def w125:=0xaa00aa00a000a000aa00aa00a000a0
def w126:=0x3030300030303000303030003030300
def w127:=0x3030303030003000303030303000300
def w128:=0x3fc03fc03fc03fc03fc03fc03fc03fc
def w129:=0x50005000f000f00050005000f000f00
def w130:=0x80a080a080a080a080a080a080a080a
def w131:=0xa080a080a080a080a080a080a080a08
def w132:=0xa0a0a0a0a000a000a0a0a0a0a000a00
def w133:=0xe0e0e0c0e0e0e0c0e0e0e0c0e0e0e0c
def w134:=0xf0f0f0f0f000f000f0f0f0f0f000f00
def w135:=0x11003300110033001100330011003300
def w136:=0x20222022202220222022202220222022
def w137:=0x22202220222022202220222022202220
def w138:=0x22222200222222002222220022222200
def w139:=0x2a2a2a2a2a2a2a2a2a2a2a2a2a2a2a2a
def w140:=0x32323232323032303232323232303230
def w141:=0x33333300333333003333330033333300
def w142:=0x3f003f003f003f003f003f003f003f00
def w143:=0x3f3f0f0f333300003f3f0f0f33330000
def w144:=0x45444544cfcccfcc45444544cfcccfcc
def w145:=0x5150f3f05150f3f05150f3f05150f3f0
def w146:=0x554455445f4c5f4c554455445f4c5f4c
def w147:=0x55507770555077705550777055507770
def w148:=0x5f4c5f4c5f4c5f4c5f4c5f4c5f4c5f4c
def w149:=0x5f5f4c4c5f5f4c4c5f5f4c4c5f5f4c4c
def w150:=0x5f5f5f5f5f005f005f5f5f5f5f005f00
def w151:=0x77707770777077707770777077707770
def w152:=0x77777700777777007777770077777700
def w153:=0x77777777707070707777777770707070
def w154:=0x888888aa888888aa888888aa888888aa
def w155:=0x8888aaaa8888aaaa8888aaaa8888aaaa
def w156:=0x888a888a888a888a888a888a888a888a
def w157:=0x8a888a888a888a888a888a888a888a88
def w158:=0x8f888f888f888f888f888f888f888f88
def w159:=0xa0a0a0a0a0aaa0aaa0a0a0a0a0aaa0aa
def w160:=0xa0a0a0a0aaaaaaaaa0a0a0a0aaaaaaaa
def w161:=0xa0a2a0a2a0a2a0a2a0a2a0a2a0a2a0a2
def w162:=0xa2a0a2a0a2a0a2a0a2a0a2a0a2a0a2a0
def w163:=0xaa88aa88a080a080aa88aa88a080a080
def w164:=0xaaa08880aaa08880aaa08880aaa08880
def w165:=0xb3a0b3a0b3a0b3a0b3a0b3a0b3a0b3a0
def w166:=0xc0c0c0c0cfcccfccc0c0c0c0cfcccfcc
def w167:=0xc0c0f3f0c0c0f3f0c0c0f3f0c0c0f3f0
def w168:=0xccccccccfcfcfcfcccccccccfcfcfcfc
def w169:=0xcccceeeecccceeeecccceeeecccceeee
def w170:=0xccccfcfcccccfcfcccccfcfcccccfcfc
def w171:=0xcfcccfcc00000000cfcccfcc00000000
def w172:=0xcfcfcfcccfcfcfcccfcfcfcccfcfcfcc
def w173:=0xcfcfcfcfcf00cf00cfcfcfcfcf00cf00
def w174:=0xcfcfcfcfcfcccfcccfcfcfcfcfcccfcc
def w175:=0xee00cc00ee00cc00ee00cc00ee00cc00
def w176:=0xeeeeeecceeeeeecceeeeeecceeeeeecc
def w177:=0xf0f0f0f0fafafafaf0f0f0f0fafafafa
def w178:=0xf0f0f0f0fcfcfcfcf0f0f0f0fcfcfcfc
def w179:=0xf0f0fcfcf0f0fcfcf0f0fcfcf0f0fcfc
def w180:=0xf3f00000f3f00000f3f00000f3f00000
def w181:=0xf3f3f300f3f3f300f3f3f300f3f3f300
def w182:=0xf3f3f3f0f3f3f3f0f3f3f3f0f3f3f3f0
def w183:=0xf3f3f3f3f3f0f3f0f3f3f3f3f3f0f3f0
def w184:=0xfa00fa00f000f000fa00fa00f000f000
def w185:=0xfafafafafaf0faf0fafafafafaf0faf0
def w186:=0xfcfcfc00fcfcfc00fcfcfc00fcfcfc00
def w187:=0xfcfcfcfcfc00fc00fcfcfcfcfc00fc00
def w188:=0xfefefcfcfefefcfcfefefcfcfefefcfc
def w189:=0xfefefefefcfcfcfcfefefefefcfcfcfc
def w190:=0xff55cc44ff55cc44ff55cc44ff55cc44
def w191:=0xff55ff55f050f050ff55ff55f050f050
def w192:=0xffaaff88ffaaff88ffaaff88ffaaff88
def w193:=0xffaaffaaffa0ffa0ffaaffaaffa0ffa0
def w194:=0xffff0000ffffccccffff0000ffffcccc
def w195:=0xffff00ccffff00ccffff00ccffff00cc
def w196:=0xffff0c0cffff0c0cffff0c0cffff0c0c
def w197:=0xfffffa00fffff000fffffa00fffff000
def w198:=0xfffffc00fffffc00fffffc00fffffc00
def w199:=0xfffffcfcfffffcfcfffffcfcfffffcfc
def w200:=0xffffffff0000f0f0ffffffff0000f0f0
def w201:=0xffffffff00f000f0ffffffff00f000f0
def w202:=0xffffffff30303030ffffffff30303030
def w203:=0xffffffffee00cc00ffffffffee00cc00
def w204:=0xfffffffffc00fc00fffffffffc00fc00
def w205:=0xfffffffffcfcfcfcfffffffffcfcfcfc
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
noncomputable def s1_G3x0:=[([w0,w1,w2],[1,3,2,4,5,6])]
noncomputable def s1_D3:=(BL s1_G3x0)
theorem s1_C3x0 : K true s1_T s1_t 2 s1_D2 s1_G3x0 = true := rfl
theorem s1_I3 : LevelNT true s1_T 3 s1_D3 := (LL s1_B s1_W s1_I2 s1_C3x0)
theorem s1_L : LowN true s1_R s1_T 4 := lowSearchT s1_B s1_I3 63 (rfl)
def s2_T : Nat := 0xeee8eee8eee8eee8eee8eee8eee8eee8
def s2_R : List Nat := [0,1,2,3]
def s2_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,1,5),(3,1,9)]
theorem s2_B : baseOK s2_T s2_R s2_E = true := rfl
def s2_Z : List SliceD := [(0xf0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f,4,[0,1,3])]
theorem s2_Y : ∀ s ∈ s2_Z, SliceN true s2_R s2_T s := by
  unfold s2_Z
  simp only [List.forall_mem_cons]
  exact ⟨mkSlice (w:=0) s2_B s1_B s1_L rfl,by simp⟩
def s2_C : RTree (Nat × List (Nat × Nat × Nat)) := (RL (0,[]))
def s2_t : Tabs := (1,0,s2_C.map (mkCut true s2_Z),RE,RE)
theorem s2_W : TabsP true s2_R s2_T s2_t := ⟨cutsGoodT s2_Y (rfl),RTree.allB_ok (rfl),RTree.allB_ok (rfl)⟩
noncomputable def s2_D3 : BTree StP := BL []
theorem s2_I3 : LevelNT true s2_T 3 s2_D3 := levelEmpty
noncomputable def s2_G4x0:=[([w0,w1,w2,w3],[1])]
noncomputable def s2_D4:=(BL s2_G4x0)
theorem s2_C4x0 : K true s2_T s2_t 3 s2_D3 s2_G4x0 = true := rfl
theorem s2_I4 : LevelNT true s2_T 4 s2_D4 := (LL s2_B s2_W s2_I3 s2_C4x0)
theorem s2_L : LowN true s2_R s2_T 5 := lowSearchT s2_B s2_I4 5 (rfl)
def s3_T : Nat := 0xa880a880a880a880a880a880a880a880
def s3_R : List Nat := [0,1,2,3]
def s3_E : List (Nat × Nat × Nat) := [(0,6,7),(1,5,7),(2,3,7),(3,3,11)]
theorem s3_B : baseOK s3_T s3_R s3_E = true := rfl
def s3_Z : List SliceD := [(0xaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa,4,[1,2,3])]
theorem s3_Y : ∀ s ∈ s3_Z, SliceN true s3_R s3_T s := by
  unfold s3_Z
  simp only [List.forall_mem_cons]
  exact ⟨mkSlice (w:=1) s3_B s1_B s1_L rfl,by simp⟩
def s3_C : RTree (Nat × List (Nat × Nat × Nat)) := (RL (0,[]))
def s3_t : Tabs := (1,0,s3_C.map (mkCut true s3_Z),RE,RE)
theorem s3_W : TabsP true s3_R s3_T s3_t := ⟨cutsGoodT s3_Y (rfl),RTree.allB_ok (rfl),RTree.allB_ok (rfl)⟩
noncomputable def s3_D3 : BTree StP := BL []
theorem s3_I3 : LevelNT true s3_T 3 s3_D3 := levelEmpty
noncomputable def s3_G4x0:=[([w0,w1,w2,w3],[1])]
noncomputable def s3_D4:=(BL s3_G4x0)
theorem s3_C4x0 : K true s3_T s3_t 3 s3_D3 s3_G4x0 = true := rfl
theorem s3_I4 : LevelNT true s3_T 4 s3_D4 := (LL s3_B s3_W s3_I3 s3_C4x0)
theorem s3_L : LowN true s3_R s3_T 5 := lowSearchT s3_B s3_I4 5 (rfl)
def s4_T : Nat := 0xeae8eae8eae8eae8eae8eae8eae8eae8
def s4_R : List Nat := [0,1,2,3]
def s4_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,1,5),(3,1,9)]
theorem s4_B : baseOK s4_T s4_R s4_E = true := rfl
def s4_Z : List SliceD := [(0xff00ff00ff00ff00ff00ff00ff00ff,4,[0,1,2])]
theorem s4_Y : ∀ s ∈ s4_Z, SliceN true s4_R s4_T s := by
  unfold s4_Z
  simp only [List.forall_mem_cons]
  exact ⟨mkSlice (w:=0) s4_B s1_B s1_L rfl,by simp⟩
def s4_C : RTree (Nat × List (Nat × Nat × Nat)) := (RL (0,[]))
def s4_t : Tabs := (1,0,s4_C.map (mkCut true s4_Z),RE,RE)
theorem s4_W : TabsP true s4_R s4_T s4_t := ⟨cutsGoodT s4_Y (rfl),RTree.allB_ok (rfl),RTree.allB_ok (rfl)⟩
noncomputable def s4_D3 : BTree StP := BL []
theorem s4_I3 : LevelNT true s4_T 3 s4_D3 := levelEmpty
noncomputable def s4_G4x0:=[([w0,w1,w2,w3],[1])]
noncomputable def s4_D4:=(BL s4_G4x0)
theorem s4_C4x0 : K true s4_T s4_t 3 s4_D3 s4_G4x0 = true := rfl
theorem s4_I4 : LevelNT true s4_T 4 s4_D4 := (LL s4_B s4_W s4_I3 s4_C4x0)
theorem s4_L : LowN true s4_R s4_T 5 := lowSearchT s4_B s4_I4 5 (rfl)
def s5_T : Nat := 0xe888e888e888e888e888e888e888e888
def s5_R : List Nat := [0,1,2,3]
def s5_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,9,13),(3,5,13)]
theorem s5_B : baseOK s5_T s5_R s5_E = true := rfl
def s5_Z : List SliceD := [(0xf0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0,4,[0,1,3])]
theorem s5_Y : ∀ s ∈ s5_Z, SliceN true s5_R s5_T s := by
  unfold s5_Z
  simp only [List.forall_mem_cons]
  exact ⟨mkSlice (w:=4) s5_B s1_B s1_L rfl,by simp⟩
def s5_C : RTree (Nat × List (Nat × Nat × Nat)) := (RL (0,[]))
def s5_t : Tabs := (1,0,s5_C.map (mkCut true s5_Z),RE,RE)
theorem s5_W : TabsP true s5_R s5_T s5_t := ⟨cutsGoodT s5_Y (rfl),RTree.allB_ok (rfl),RTree.allB_ok (rfl)⟩
noncomputable def s5_D3 : BTree StP := BL []
theorem s5_I3 : LevelNT true s5_T 3 s5_D3 := levelEmpty
noncomputable def s5_G4x0:=[([w0,w1,w2,w3],[1])]
noncomputable def s5_D4:=(BL s5_G4x0)
theorem s5_C4x0 : K true s5_T s5_t 3 s5_D3 s5_G4x0 = true := rfl
theorem s5_I4 : LevelNT true s5_T 4 s5_D4 := (LL s5_B s5_W s5_I3 s5_C4x0)
theorem s5_L : LowN true s5_R s5_T 5 := lowSearchT s5_B s5_I4 5 (rfl)
def s6_T : Nat := 0xeac8e8c0eac8e8c0eac8e8c0eac8e8c0
def s6_R : List Nat := [0,1,2,3,4]
def s6_E : List (Nat × Nat × Nat) := [(0,10,11),(1,4,6),(2,2,6),(3,3,11),(4,3,19)]
theorem s6_B : baseOK s6_T s6_R s6_E = true := rfl
def s6_Z : List SliceD := [(0xaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa,5,[1,3,2,4]),(0xf0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f,5,[0,1,3,4]),(0xff00ff00ff00ff00ff00ff00ff00ff00,5,[0,1,2,4]),(0xffff0000ffff0000ffff0000ffff,5,[1,2,0,3])]
theorem s6_Y : ∀ s ∈ s6_Z, SliceN true s6_R s6_T s := by
  unfold s6_Z
  simp only [List.forall_mem_cons]
  exact ⟨mkSlice (w:=1) s6_B s2_B s2_L rfl,mkSlice (w:=0) s6_B s3_B s3_L rfl,mkSlice (w:=8) s6_B s4_B s4_L rfl,mkSlice (w:=0) s6_B s5_B s5_L rfl,by simp⟩
def s6_C : RTree (Nat × List (Nat × Nat × Nat)) := (RN (RN (RL (0,[])) (RL (2,[]))) (RN (RL (1,[])) (RL (3,[]))))
def s6_t : Tabs := (4,11,s6_C.map (mkCut true s6_Z),(RN (RN (RN (RN (RL (13,12)) (RL (19,17))) (RL (6,2))) (RN (RN (RL (19,18)) (RL (6,18))) (RL (11,3)))) (RN (RN (RN (RL (6,4)) (RL (19,3))) (RL (13,5))) (RN (RL (13,9)) (RL (25,9))))),RE)
theorem s6_W : TabsP true s6_R s6_T s6_t := ⟨cutsGoodT s6_Y (rfl),RTree.allB_ok (rfl),RTree.allB_ok (rfl)⟩
noncomputable def s6_D5 : BTree StP := BL []
theorem s6_I5 : LevelNT true s6_T 5 s6_D5 := levelEmpty
noncomputable def s6_G6x0:=[([w0,w1,w2,w3,w4],[1,3,2,13,6,14,15,9,12,10,4,5,7,8,11])]
noncomputable def s6_D6:=(BL s6_G6x0)
theorem s6_C6x0 : K true s6_T s6_t 5 s6_D5 s6_G6x0 = true := rfl
theorem s6_I6 : LevelNT true s6_T 6 s6_D6 := (LL s6_B s6_W s6_I5 s6_C6x0)
theorem s6_L : LowN true s6_R s6_T 7 := lowSearchT s6_B s6_I6 48 (rfl)
def s7_T : Nat := 0xa888a880a888a880a888a880a888a880
def s7_R : List Nat := [0,1,2,3,4]
def s7_E : List (Nat × Nat × Nat) := [(0,6,7),(1,5,7),(2,3,7),(3,3,11),(4,3,19)]
theorem s7_B : baseOK s7_T s7_R s7_E = true := rfl
def s7_Z : List SliceD := [(0xffff0000ffff0000ffff0000ffff,5,[0,1,2,3])]
theorem s7_Y : ∀ s ∈ s7_Z, SliceN true s7_R s7_T s := by
  unfold s7_Z
  simp only [List.forall_mem_cons]
  exact ⟨mkSlice (w:=0) s7_B s3_B s3_L rfl,by simp⟩
def s7_C : RTree (Nat × List (Nat × Nat × Nat)) := (RL (0,[]))
def s7_t : Tabs := (1,0,s7_C.map (mkCut true s7_Z),RE,RE)
theorem s7_W : TabsP true s7_R s7_T s7_t := ⟨cutsGoodT s7_Y (rfl),RTree.allB_ok (rfl),RTree.allB_ok (rfl)⟩
noncomputable def s7_D4 : BTree StP := BL []
theorem s7_I4 : LevelNT true s7_T 4 s7_D4 := levelEmpty
noncomputable def s7_G5x0:=[([w0,w1,w2,w3,w4],[1])]
noncomputable def s7_D5:=(BL s7_G5x0)
theorem s7_C5x0 : K true s7_T s7_t 4 s7_D4 s7_G5x0 = true := rfl
theorem s7_I5 : LevelNT true s7_T 5 s7_D5 := (LL s7_B s7_W s7_I4 s7_C5x0)
theorem s7_L : LowN true s7_R s7_T 6 := lowSearchT s7_B s7_I5 48 (rfl)
def s8_T : Nat := 0xfeeefae8feeefae8feeefae8feeefae8
def s8_R : List Nat := [0,1,2,3,4]
def s8_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,1,5),(3,1,9),(4,1,17)]
theorem s8_B : baseOK s8_T s8_R s8_E = true := rfl
def s8_Z : List SliceD := [(0x33333333333333333333333333333333,5,[0,2,3,4]),(0xf0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f,5,[0,1,4,3]),(0xff00ff00ff00ff00ff00ff00ff00ff,5,[0,1,2,4]),(0xffff0000ffff0000ffff0000ffff,5,[0,2,1,3])]
theorem s8_Y : ∀ s ∈ s8_Z, SliceN true s8_R s8_T s := by
  unfold s8_Z
  simp only [List.forall_mem_cons]
  exact ⟨mkSlice (w:=0) s8_B s4_B s4_L rfl,mkSlice (w:=0) s8_B s4_B s4_L rfl,mkSlice (w:=0) s8_B s2_B s2_L rfl,mkSlice (w:=0) s8_B s2_B s2_L rfl,by simp⟩
def s8_C : RTree (Nat × List (Nat × Nat × Nat)) := (RN (RN (RL (0,[])) (RL (2,[]))) (RN (RL (1,[])) (RL (3,[]))))
def s8_t : Tabs := (4,12,s8_C.map (mkCut true s8_Z),(RN (RN (RN (RN (RL (5,4)) (RL (17,1))) (RL (5,1))) (RN (RN (RL (3,1)) (RL (12,24))) (RL (9,1)))) (RN (RN (RN (RL (6,4)) (RL (18,24))) (RL (12,4))) (RN (RN (RL (6,2)) (RL (18,10))) (RL (18,2))))),RE)
theorem s8_W : TabsP true s8_R s8_T s8_t := ⟨cutsGoodT s8_Y (rfl),RTree.allB_ok (rfl),RTree.allB_ok (rfl)⟩
noncomputable def s8_D5 : BTree StP := BL []
theorem s8_I5 : LevelNT true s8_T 5 s8_D5 := levelEmpty
noncomputable def s8_G6x0:=[([w0,w1,w2,w3,w4],[1,14,2,6,8,13,16,15,3,7,9,4,5,10,11,12])]
noncomputable def s8_D6:=(BL s8_G6x0)
theorem s8_C6x0 : K true s8_T s8_t 5 s8_D5 s8_G6x0 = true := rfl
theorem s8_I6 : LevelNT true s8_T 6 s8_D6 := (LL s8_B s8_W s8_I5 s8_C6x0)
theorem s8_L : LowN true s8_R s8_T 7 := lowSearchT s8_B s8_I6 48 (rfl)
def s9_T : Nat := 0xe8a8e8a8e8a8e8a8e8a8e8a8e8a8e8a8
def s9_R : List Nat := [0,1,2,3]
def s9_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,1,5),(3,6,14)]
theorem s9_B : baseOK s9_T s9_R s9_E = true := rfl
def s9_Z : List SliceD := [(0xff00ff00ff00ff00ff00ff00ff00ff00,4,[0,1,2])]
theorem s9_Y : ∀ s ∈ s9_Z, SliceN true s9_R s9_T s := by
  unfold s9_Z
  simp only [List.forall_mem_cons]
  exact ⟨mkSlice (w:=8) s9_B s1_B s1_L rfl,by simp⟩
def s9_C : RTree (Nat × List (Nat × Nat × Nat)) := (RL (0,[]))
def s9_t : Tabs := (1,0,s9_C.map (mkCut true s9_Z),RE,RE)
theorem s9_W : TabsP true s9_R s9_T s9_t := ⟨cutsGoodT s9_Y (rfl),RTree.allB_ok (rfl),RTree.allB_ok (rfl)⟩
noncomputable def s9_D3 : BTree StP := BL []
theorem s9_I3 : LevelNT true s9_T 3 s9_D3 := levelEmpty
noncomputable def s9_G4x0:=[([w0,w1,w2,w3],[1])]
noncomputable def s9_D4:=(BL s9_G4x0)
theorem s9_C4x0 : K true s9_T s9_t 3 s9_D3 s9_G4x0 = true := rfl
theorem s9_I4 : LevelNT true s9_T 4 s9_D4 := (LL s9_B s9_W s9_I3 s9_C4x0)
theorem s9_L : LowN true s9_R s9_T 5 := lowSearchT s9_B s9_I4 5 (rfl)
def s10_T : Nat := 0xe8a8c888e8a8c888e8a8c888e8a8c888
def s10_R : List Nat := [0,1,2,3,4]
def s10_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,10,14),(3,6,14),(4,5,21)]
theorem s10_B : baseOK s10_T s10_R s10_E = true := rfl
def s10_Z : List SliceD := [(0xff00ff00ff00ff00ff00ff00ff00ff00,5,[1,0,2,4])]
theorem s10_Y : ∀ s ∈ s10_Z, SliceN true s10_R s10_T s := by
  unfold s10_Z
  simp only [List.forall_mem_cons]
  exact ⟨mkSlice (w:=8) s10_B s9_B s9_L rfl,by simp⟩
def s10_C : RTree (Nat × List (Nat × Nat × Nat)) := (RL (0,[]))
def s10_t : Tabs := (1,0,s10_C.map (mkCut true s10_Z),RE,RE)
theorem s10_W : TabsP true s10_R s10_T s10_t := ⟨cutsGoodT s10_Y (rfl),RTree.allB_ok (rfl),RTree.allB_ok (rfl)⟩
noncomputable def s10_D4 : BTree StP := BL []
theorem s10_I4 : LevelNT true s10_T 4 s10_D4 := levelEmpty
noncomputable def s10_G5x0:=[([w0,w1,w2,w3,w4],[1])]
noncomputable def s10_D5:=(BL s10_G5x0)
theorem s10_C5x0 : K true s10_T s10_t 4 s10_D4 s10_G5x0 = true := rfl
theorem s10_I5 : LevelNT true s10_T 5 s10_D5 := (LL s10_B s10_W s10_I4 s10_C5x0)
theorem s10_L : LowN true s10_R s10_T 6 := lowSearchT s10_B s10_I5 48 (rfl)
def s11_T : Nat := 0xeaeaeae8eaeaeae8eaeaeae8eaeaeae8
def s11_R : List Nat := [0,1,2,3,4]
def s11_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,1,5),(3,1,9),(4,1,17)]
theorem s11_B : baseOK s11_T s11_R s11_E = true := rfl
def s11_Z : List SliceD := [(0xffff0000ffff0000ffff0000ffff,5,[0,1,2,3])]
theorem s11_Y : ∀ s ∈ s11_Z, SliceN true s11_R s11_T s := by
  unfold s11_Z
  simp only [List.forall_mem_cons]
  exact ⟨mkSlice (w:=0) s11_B s4_B s4_L rfl,by simp⟩
def s11_C : RTree (Nat × List (Nat × Nat × Nat)) := (RL (0,[]))
def s11_t : Tabs := (1,0,s11_C.map (mkCut true s11_Z),RE,RE)
theorem s11_W : TabsP true s11_R s11_T s11_t := ⟨cutsGoodT s11_Y (rfl),RTree.allB_ok (rfl),RTree.allB_ok (rfl)⟩
noncomputable def s11_D4 : BTree StP := BL []
theorem s11_I4 : LevelNT true s11_T 4 s11_D4 := levelEmpty
noncomputable def s11_G5x0:=[([w0,w1,w2,w3,w4],[1])]
noncomputable def s11_D5:=(BL s11_G5x0)
theorem s11_C5x0 : K true s11_T s11_t 4 s11_D4 s11_G5x0 = true := rfl
theorem s11_I5 : LevelNT true s11_T 5 s11_D5 := (LL s11_B s11_W s11_I4 s11_C5x0)
theorem s11_L : LowN true s11_R s11_T 6 := lowSearchT s11_B s11_I5 48 (rfl)
def s12_T : Nat := 0xeac8eac8eac8eac8eac8eac8eac8eac8
def s12_R : List Nat := [0,1,2,3]
def s12_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,2,6),(3,1,9)]
theorem s12_B : baseOK s12_T s12_R s12_E = true := rfl
def s12_Z : List SliceD := []
theorem s12_Y : ∀ s ∈ s12_Z, SliceN true s12_R s12_T s := by
  intro s hs; cases hs
def s12_C : RTree (Nat × List (Nat × Nat × Nat)) := RE
def s12_t : Tabs := (0,9,s12_C.map (mkCut true s12_Z),(RN (RN (RN (RN (RL (3,2)) (RL (9,5))) (RL (9,8))) (RN (RL (9,12)) (RL (6,12)))) (RN (RN (RL (3,1)) (RL (6,4))) (RN (RL (6,2)) (RL (9,1))))),RE)
theorem s12_W : TabsP true s12_R s12_T s12_t := ⟨cutsGoodT s12_Y (rfl),RTree.allB_ok (rfl),RTree.allB_ok (rfl)⟩
noncomputable def s12_D2 : BTree StP := BL []
theorem s12_I2 : LevelNT true s12_T 2 s12_D2 := levelEmpty
noncomputable def s12_G3x0:=[([w0,w1,w2,w3],[1,2,4,5,8,3,6,7,9])]
noncomputable def s12_D3:=(BL s12_G3x0)
theorem s12_C3x0 : K true s12_T s12_t 2 s12_D2 s12_G3x0 = true := rfl
theorem s12_I3 : LevelNT true s12_T 3 s12_D3 := (LL s12_B s12_W s12_I2 s12_C3x0)
theorem s12_L : LowN true s12_R s12_T 4 := lowSearchT s12_B s12_I3 5 (rfl)
def s13_T : Nat := 0xeae8eac8eae8eac8eae8eac8eae8eac8
def s13_R : List Nat := [0,1,2,3,4]
def s13_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,2,6),(3,1,9),(4,5,21)]
theorem s13_B : baseOK s13_T s13_R s13_E = true := rfl
def s13_Z : List SliceD := [(0xff00ff00ff00ff00ff00ff00ff00ff,5,[1,0,2,4])]
theorem s13_Y : ∀ s ∈ s13_Z, SliceN true s13_R s13_T s := by
  unfold s13_Z
  simp only [List.forall_mem_cons]
  exact ⟨mkSlice (w:=0) s13_B s9_B s9_L rfl,by simp⟩
def s13_C : RTree (Nat × List (Nat × Nat × Nat)) := (RL (0,[]))
def s13_t : Tabs := (1,0,s13_C.map (mkCut true s13_Z),RE,RE)
theorem s13_W : TabsP true s13_R s13_T s13_t := ⟨cutsGoodT s13_Y (rfl),RTree.allB_ok (rfl),RTree.allB_ok (rfl)⟩
noncomputable def s13_D4 : BTree StP := BL []
theorem s13_I4 : LevelNT true s13_T 4 s13_D4 := levelEmpty
noncomputable def s13_G5x0:=[([w0,w1,w2,w3,w4],[1])]
noncomputable def s13_D5:=(BL s13_G5x0)
theorem s13_C5x0 : K true s13_T s13_t 4 s13_D4 s13_G5x0 = true := rfl
theorem s13_I5 : LevelNT true s13_T 5 s13_D5 := (LL s13_B s13_W s13_I4 s13_C5x0)
theorem s13_L : LowN true s13_R s13_T 6 := lowSearchT s13_B s13_I5 48 (rfl)
def s14_T : Nat := 0xeae8eac8eae0e8c0eae8eac8eae0e8c0
def s14_R : List Nat := [0,1,2,3,4,5]
def s14_E : List (Nat × Nat × Nat) := [(0,10,11),(1,4,6),(2,2,6),(3,3,11),(4,5,21),(5,3,35)]
theorem s14_B : baseOK s14_T s14_R s14_E = true := rfl
def s14_Z : List SliceD := [(0xffff0000ffff0000ffff0000ffff,7,[0,1,2,3,5]),(0x33333333333333333333333333333333,6,[0,3,2,4,5]),(0xaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa,7,[3,1,2,4,5]),(0xa0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a,5,[3,1,5,4]),(0xff00ff00ff00ff00ff00ff00ff00ff,6,[1,2,0,4,5]),(0xff00ff00ff00ff00ff00ff00ff00ff00,6,[0,1,2,4,5]),(0xff00000000000000ff00,4,[0,1,2]),(0xff00000000000000ff000000000000,4,[0,1,2]),(0xaa00aa00aa00aa00aa00aa00aa00aa,4,[1,2,4,5]),(0xff00ff0000000000ff00ff00,5,[0,1,2,4]),(0xff00ff0000000000ff00ff00000000,5,[1,0,2,4]),(0x222222220000000022222222,4,[2,3,4]),(0x22222222222222222222222222222222,5,[3,2,4,5]),(0xa0a00000a0a00000a0a00000a0a,4,[1,3,5]),(0xff000000ff000000ff000000ff00,5,[0,1,2,5]),(0xffff000000000000ffff000000000000,5,[0,1,2,3]),(0xff000000ff000000ff000000ff0000,5,[2,0,1,5]),(0xffff0000ffff0000ffff0000ffff0000,6,[0,2,1,3,5]),(0x333333330000000033333333,5,[0,2,3,4]),(0xffffffff00000000ffffffff,7,[0,2,1,3,4]),(0xf0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f,6,[0,3,1,5,4])]
theorem s14_Y : ∀ s ∈ s14_Z, SliceN true s14_R s14_T s := by
  unfold s14_Z
  simp only [List.forall_mem_cons]
  exact ⟨mkSlice (w:=0) s14_B s6_B s6_L rfl,mkSlice (w:=0) s14_B s7_B s7_L rfl,mkSlice (w:=1) s14_B s8_B s8_L rfl,mkSlice (w:=1) s14_B s4_B s4_L rfl,mkSlice (w:=0) s14_B s10_B s10_L rfl,mkSlice (w:=8) s14_B s11_B s11_L rfl,mkSlice (w:=8) s14_B s1_B s1_L rfl,mkSlice (w:=48) s14_B s1_B s1_L rfl,mkSlice (w:=1) s14_B s12_B s12_L rfl,mkSlice (w:=8) s14_B s4_B s4_L rfl,mkSlice (w:=32) s14_B s9_B s9_L rfl,mkSlice (w:=1) s14_B s1_B s1_L rfl,mkSlice (w:=1) s14_B s4_B s4_L rfl,mkSlice (w:=1) s14_B s1_B s1_L rfl,mkSlice (w:=8) s14_B s4_B s4_L rfl,mkSlice (w:=48) s14_B s4_B s4_L rfl,mkSlice (w:=16) s14_B s9_B s9_L rfl,mkSlice (w:=16) s14_B s13_B s13_L rfl,mkSlice (w:=0) s14_B s3_B s3_L rfl,mkSlice (w:=0) s14_B s6_B s6_L rfl,mkSlice (w:=0) s14_B s7_B s7_L rfl,by simp⟩
def s14_C : RTree (Nat × List (Nat × Nat × Nat)) := (RN (RN (RN (RN (RN (RL (13,[])) (RL (19,[]))) (RN (RL (18,[])) (RL (2,[(1,1,3)])))) (RN (RN (RL (5,[])) (RL (8,[]))) (RL (4,[])))) (RN (RN (RN (RL (11,[])) (RL (6,[]))) (RN (RL (7,[])) (RL (0,[(0,0,1)])))) (RN (RN (RL (15,[])) (RL (4,[(1,1,4)]))) (RL (17,[]))))) (RN (RN (RN (RN (RL (10,[])) (RL (0,[]))) (RN (RL (12,[])) (RL (0,[(1,2,3)])))) (RN (RN (RL (14,[])) (RL (5,[(1,2,4)]))) (RL (3,[])))) (RN (RN (RN (RL (16,[])) (RL (2,[]))) (RN (RL (1,[])) (RL (1,[(1,2,4)])))) (RN (RN (RL (9,[])) (RL (3,[(1,1,3)]))) (RL (20,[]))))))
def s14_t : Tabs := (28,60,s14_C.map (mkCut true s14_Z),(RN (RN (RN (RN (RN (RN (RL (35,3)) (RL (22,20))) (RN (RL (11,9)) (RL (25,28)))) (RN (RN (RL (6,4)) (RL (51,19))) (RN (RL (21,49)) (RL (11,1))))) (RN (RN (RN (RL (41,9)) (RL (6,3))) (RN (RL (6,2)) (RL (13,37)))) (RN (RN (RL (13,9)) (RL (21,19))) (RL (6,10))))) (RN (RN (RN (RN (RL (11,3)) (RL (14,42))) (RN (RL (25,24)) (RL (6,16)))) (RN (RN (RL (7,3)) (RL (38,34))) (RN (RL (7,5)) (RL (21,52))))) (RN (RN (RN (RL (11,10)) (RL (15,9))) (RN (RL (35,33)) (RL (22,18)))) (RN (RN (RL (41,40)) (RL (53,52))) (RL (38,36)))))) (RN (RN (RN (RN (RN (RL (21,5)) (RL (41,33))) (RN (RL (14,12)) (RL (6,9)))) (RN (RN (RL (21,20)) (RL (51,50))) (RN (RL (21,17)) (RL (13,1))))) (RN (RN (RN (RL (13,12)) (RL (45,44))) (RN (RL (25,17)) (RL (11,19)))) (RN (RN (RL (6,20)) (RL (25,19))) (RL (6,5))))) (RN (RN (RN (RN (RL (25,9)) (RL (53,37))) (RN (RL (35,34)) (RL (6,32)))) (RN (RN (RL (6,34)) (RL (14,28))) (RN (RL (14,10)) (RL (35,50))))) (RN (RN (RN (RL (13,5)) (RL (27,26))) (RN (RL (35,49)) (RL (39,37)))) (RN (RN (RL (35,19)) (RL (25,26))) (RL (23,19))))))),RE)
theorem s14_W : TabsP true s14_R s14_T s14_t := ⟨cutsGoodT s14_Y (rfl),RTree.allB_ok (rfl),RTree.allB_ok (rfl)⟩
noncomputable def s14_D4 : BTree StP := BL []
theorem s14_I4 : LevelNT true s14_T 4 s14_D4 := levelEmpty
noncomputable def s14_G5x0:=[([w0,w1,w31,w16,w3,w4],[9,6,13,3,2,25,7,1,10,4,18,14,68,61]),([w163,w0,w1,w2,w3,w4],[9,3,21,2,19,17,10,4,6,7,14,29,72,73,76,77,78,75]),([w123,w0,w1,w2,w3,w4],[17,2,9,3,21,6,42,4,7,14,29,63,81,76,78,75]),([w50,w0,w1,w3,w4,w7],[6,9,3,13,4,7,1,10,2,61,18,14,69,68,67]),([w0,w84,w2,w3,w6,w5],[7,11,27,14,8,1,20,3,5,21,30,13,12,66,70,67]),([w40,w12,w1,w2,w3,w4],[7,21,9,10,3,2,4,63,37,30,14,29,65]),([w78,w12,w1,w2,w3,w4],[7,9,10,3,4,8,2,17,63,30,14]),([w146,w0,w1,w2,w3,w4],[19,17,2,3,10,27,4,8,7,24,80,68]),([w58,w0,w16,w8,w3,w4],[7,8,2,4,10,17,3,63,19,46]),([w0,w1,w2,w16,w3,w197],[9,6,3,7,17,79,18,10,25,8,73])]
noncomputable def s14_G5x1:=[([w9,w11,w1,w2,w66,w5],[6,1,30,5,3,61,15,10,13,25,11]),([w26,w0,w15,w2,w3,w7],[7,4,3,6,8,2,63,20]),([w0,w1,w87,w3,w4,w7],[9,6,11,12,3,4,10,13,2,30,37,18,14,68,76,69,67]),([w80,w1,w2,w67,w4,w5],[9,6,3,1,11,2,46,8,31,4,12,54,53,16,81,64,62]),([w26,w0,w43,w3,w4,w7],[19,17,3,6,2,4,8,9,10,46,11,21,74,72]),([w133,w0,w1,w3,w4,w5],[6,11,1,9,3,4,20,2,5,10,18,14,16,72,65,62]),([w144,w0,w1,w2,w3,w4],[6,17,11,8,2,7,25,3,4,10,24,62,77]),([w0,w1,w15,w2,w3,w203],[6,20,13,8,11,79,24,12,3,73,61]),([w59,w41,w1,w2,w4,w5],[6,8,4,5,27,13,1,9,29,2,14,12,16,81,64]),([w11,w12,w1,w2,w3],[25,2,7,3,8,24,21,9,71,63])]
noncomputable def s14_G5x2:=[([w57,w9,w12,w1,w2,w4],[8,2,7,4,37,63,27,1,9,14]),([w9,w12,w1,w64,w2,w4],[7,2,37,4,8,63,19,1,9,27,24])]
noncomputable def s14_G5x3:=[([w145,w0,w1,w2,w3,w5],[9,6,20,13,3,1,32,5,18,25,66,72,73]),([w10,w50,w0,w1,w4,w7],[9,2,13,3,6,8,7,1,4,10,19,14,61,68,71]),([w0,w166,w1,w2,w3,w4],[6,17,11,8,2,7,25,3,4,10,24,77,73]),([w0,w167,w1,w2,w3,w5],[7,13,9,3,24,1,8,6,5,10,15,25,75,78]),([w0,w30,w32,w8,w4,w5],[10,9,1,11,2,13,20,5,50,14,31,32,64,16,70]),([w58,w0,w2,w16,w3,w6],[7,3,6,8,4,2,69,10]),([w128,w0,w1,w2,w4,w5],[6,9,3,11,1,2,19,46,8,15,31,4,12,16,75,62]),([w147,w0,w1,w2,w3,w5],[9,6,20,13,3,1,11,5,18,35,66,80,73]),([w37,w9,w30,w2,w4,w5],[4,11,5,2,3,9,1,7,30,81,50,31,12,16,70,74]),([w37,w9,w1,w32,w4,w5],[10,9,4,5,1,8,11,2,6,50,14,32,16,74,70]),([w41,w11,w1,w2,w3,w5],[6,9,13,1,5,8,61,30,37,18,12,65,75,81])]
noncomputable def s14_G5x4:=[([w51,w0,w2,w3,w6,w5],[7,11,8,4,1,6,3,2,5,10,15,12,69,66,67]),([w60,w40,w1,w2,w4,w5],[7,9,10,5,11,2,8,4,1,17,14,12,16,70,81,62]),([w24,w0,w1,w16,w3,w6],[6,13,8,7,3,1,61,10]),([w79,w11,w1,w2,w3,w5],[6,13,8,7,1,3,5,9,61,37,12]),([w55,w9,w11,w1,w2,w5],[3,1,6,5,30,61,11,10,12,13]),([w24,w0,w42,w3,w6,w5],[15,3,7,1,5,13,8,61,20,64])]
noncomputable def s14_G5x5:=[([w56,w0,w1,w15,w3,w7],[6,8,7,3,13,1,61,20]),([w0,w29,w15,w2,w3,w5],[6,20,4,1,24,11,2,8,3,5,12,66,63]),([w56,w0,w15,w8,w3,w5],[6,3,1,5,20,13,8,61,15,46]),([w164,w0,w1,w2,w3,w5],[9,13,1,6,20,21,5,18,62,7,76,12,72,78,77]),([w122,w0,w1,w2,w3,w5],[9,1,13,21,7,47,5,18,6,61,62,12,72,77]),([w10,w51,w0,w2,w6,w5],[11,1,4,3,7,8,6,2,5,10,15,12,63,66,71]),([w140,w0,w2,w3,w4,w5],[9,7,1,10,11,8,2,3,4,5,20,12,16,72,75])]
noncomputable def s14_D5:=(BN (BN (BN (BL s14_G5x0) (BL s14_G5x1)) (BN (BL s14_G5x2) (BL s14_G5x3))) (BN (BL s14_G5x4) (BL s14_G5x5)))
set_option maxHeartbeats 0 in theorem s14_C5x0 : K true s14_T s14_t 4 s14_D4 s14_G5x0 = true := rfl
set_option maxHeartbeats 0 in theorem s14_C5x1 : K true s14_T s14_t 4 s14_D4 s14_G5x1 = true := rfl
theorem s14_C5x2 : K true s14_T s14_t 4 s14_D4 s14_G5x2 = true := rfl
set_option maxHeartbeats 0 in theorem s14_C5x3 : K true s14_T s14_t 4 s14_D4 s14_G5x3 = true := rfl
set_option maxHeartbeats 0 in theorem s14_C5x4 : K true s14_T s14_t 4 s14_D4 s14_G5x4 = true := rfl
set_option maxHeartbeats 0 in theorem s14_C5x5 : K true s14_T s14_t 4 s14_D4 s14_G5x5 = true := rfl
theorem s14_I5 : LevelNT true s14_T 5 s14_D5 := (LN (LN (LN (LL s14_B s14_W s14_I4 s14_C5x0) (LL s14_B s14_W s14_I4 s14_C5x1)) (LN (LL s14_B s14_W s14_I4 s14_C5x2) (LL s14_B s14_W s14_I4 s14_C5x3))) (LN (LL s14_B s14_W s14_I4 s14_C5x4) (LL s14_B s14_W s14_I4 s14_C5x5)))
noncomputable def s14_G6x0:=[([w19,w41,w1,w2,w3,w4,w5],[13,8,2,5,6,1,20,9,74,37,60,30,19,18,14,12,4,16,65]),([w26,w19,w0,w2,w3,w4,w7],[3,4,19,8,6,2,17,69,27,7,10,67,0]),([w26,w21,w0,w1,w2,w3,w7],[8,2,7,6,3,4,17,12,63,71,0]),([w11,w0,w1,w2,w3,w192,w5],[9,11,5,6,13,71,18,4,21,30,3,8,64,66,63]),([w125,w12,w0,w1,w2,w3,w4],[27,21,4,17,7,71,5,3,9,8,37,29,61,62,63,68]),([w153,w0,w1,w2,w3,w4,w7],[7,10,3,9,4,8,2,17,69,14]),([w0,w1,w2,w32,w13,w4,w5],[6,1,17,8,20,3,13,64,62,18,10,74,72]),([w129,w0,w1,w2,w16,w3,w4],[6,17,4,9,2,7,10,68,25,3,14,73]),([w0,w1,w83,w2,w3,w6,w5],[6,11,1,5,13,7,66,10,14,2,15,12,72])]
noncomputable def s14_G6x1:=[([w47,w20,w0,w1,w2,w3,w4],[18,4,3,2,56,15,21,19,63,76,12,6,20,24,29,68,62]),([w47,w33,w0,w1,w2,w3,w4],[18,4,3,2,10,21,6,17,63,62,68,9,12,7,24,29,76]),([w50,w0,w1,w2,w3,w4,w5],[6,9,3,2,1,23,7,13,5,10,4,81,15,18,14,16,65,78,75,0]),([w58,w0,w1,w2,w16,w3,w4],[7,10,3,2,8,4,17,69,9,1,0]),([w25,w0,w1,w2,w16,w3,w4],[7,4,10,2,25,5,1,9,6,68,23,14,74,69,0]),([w71,w72,w0,w1,w2,w4,w5],[6,4,5,9,3,11,19,2,1,8,10,17,13,30,15,45,14,12,16,0]),([w0,w1,w2,w181,w3,w4,w5],[9,6,13,3,1,4,7,11,22,5,33,10,15,26,12,16,72,73]),([w36,w0,w1,w2,w3,w6,w5],[7,13,8,1,6,11,5,3,66,10,15,12]),([w12,w0,w1,w64,w2,w3,w4],[8,2,21,19,4,3,7,63,22,20,1,9,24,27,0]),([w57,w12,w0,w1,w2,w3,w4],[8,2,21,3,4,9,7,63,19,27,20,1,14,0])]
noncomputable def s14_G6x2:=[([w19,w61,w1,w2,w3,w4,w5],[11,5,19,4,22,13,1,30,61,7,64,48,18,14,32,12,41,65]),([w35,w26,w0,w2,w3,w4,w7],[3,2,9,17,20,8,4,40,63,12,67,69]),([w36,w9,w0,w1,w2,w4,w5],[4,5,13,20,10,8,3,1,11,2,66,24,12,16,64]),([w21,w0,w1,w2,w31,w3,w5],[9,3,5,2,7,23,13,6,71,4,24,18,66,64,63,0]),([w22,w0,w1,w2,w31,w3,w4],[9,3,4,23,1,7,13,71,5,6,18,61,62,0]),([w47,w0,w1,w2,w8,w3,w4],[10,4,3,7,2,18,11,69,19,9,12,62,68,17,44,29,76]),([w114,w0,w1,w2,w8,w3,w4],[15,1,3,2,10,9,4,5,11,8,12,16,30,45,17,14,13,62,65])]
noncomputable def s14_G6x3:=[([w75,w9,w0,w1,w2,w4,w5],[4,5,13,20,10,8,3,1,11,2,9,6,24,23,12,16,66,64]),([w0,w1,w2,w67,w96,w4,w5],[6,1,2,9,3,11,19,46,34,8,22,15,23,31,26,4,12,54,53,16,0]),([w0,w1,w16,w8,w3,w4],[61,22,11,5,7,10,3,2,4,9,25,19,18,8,69,14,68,0]),([w0,w1,w2,w186,w3,w4,w5],[9,6,11,1,34,4,19,23,18,28,41,22,10,15,33,32,12,73,78]),([w27,w74,w0,w1,w3,w4,w5],[6,4,5,1,11,9,7,2,10,18,61,65,39,15,14,41,72,75]),([w11,w0,w1,w2,w66,w3,w5],[3,1,9,15,5,8,6,61,34,10,2,13,25,11,0]),([w26,w12,w0,w1,w2,w3,w4],[8,21,7,1,3,17,67,63,19,61,62,0]),([w0,w1,w2,w93,w4,w7],[71,7,63,3,10,79,17,18,8,4,62]),([w0,w1,w2,w182,w3,w4,w5],[9,6,3,2,1,23,8,7,4,5,10,15,13,14,11,25,16,78,75])]
noncomputable def s14_G6x4:=[([w0,w42,w2,w3,w6,w5],[61,8,1,5,19,21,22,20,27,63,15,4,28,12,64,66,0]),([w0,w165,w1,w2,w3,w4,w5],[7,13,9,3,1,2,21,19,5,8,20,4,14,12,16,72,65,78,75]),([w77,w9,w0,w1,w2,w4,w5],[9,11,2,1,17,4,5,10,13,20,3,19,14,12,16,65,80]),([w49,w19,w0,w1,w2,w3,w5],[13,2,5,1,32,19,9,10,15,18,66,14,7,27,64,30,35,74]),([w49,w35,w0,w1,w2,w3,w5],[13,5,1,32,20,7,9,61,18,66,64,14,6,28,35,72]),([w57,w0,w1,w2,w3,w4,w7],[3,2,8,7,4,9,12,20,63,19,6,27,14,1]),([w10,w0,w1,w2,w191,w4,w7],[27,4,25,6,7,17,2,68,71,9,61]),([w0,w1,w52,w2,w3,w4,w7],[7,2,6,4,27,12,1,5,63,68,20,19,24,76,0]),([w0,w1,w65,w8,w3,w6,w5],[6,3,1,5,10,11,8,13,61,15,14,26,29,2,12,64]),([w40,w0,w1,w2,w3,w4,w7],[9,2,12,1,10,4,79,63,30,14,62,76,0]),([w0,w1,w64,w2,w3,w4,w7],[7,3,2,27,4,63,8,19,12,20,9,24,1,62,68]),([w78,w0,w1,w2,w3,w4,w7],[9,3,4,17,2,6,8,63,10,7,15,14,0])]
noncomputable def s14_G6x5:=[([w151,w0,w1,w2,w3,w4,w5],[6,9,13,3,1,2,11,5,19,4,7,65,30,10,15,18,14,35,16,72,78,75]),([w47,w28,w0,w1,w2,w3,w4],[10,7,1,4,3,2,17,11,69,12,18,24,29,68,62]),([w41,w0,w1,w2,w3,w6,w5],[21,1,13,5,20,14,2,79,70,12,64,61,0]),([w0,w1,w43,w3,w4,w7],[6,9,3,11,12,4,19,22,5,2,25,74,33,88,10,35,8,32,18,77,0]),([w0,w1,w30,w2,w32,w4,w5],[10,20,1,17,8,13,3,64,62,70,74,0]),([w11,w0,w1,w2,w3,w7],[61,71,8,25,12,3,5,1,6,9,63,0]),([w10,w50,w0,w1,w2,w4,w5],[9,4,5,23,3,6,8,7,2,10,19,15,13,14,16,81,64,66,62,68,0]),([w10,w0,w1,w2,w6,w7],[71,63,3,12,2,4,24,14,8,25,1,6,7,61,66]),([w27,w0,w1,w3,w14,w4,w7],[6,13,4,20,1,9,25,2,18,61,71,7,68,10,52,14])]
noncomputable def s14_G6x6:=[([w0,w1,w2,w87,w3,w4,w5],[9,6,1,3,2,11,10,13,4,5,30,37,80,38,23,18,14,21,16,65,78,75,77,62,0]),([w10,w0,w1,w2,w31,w4,w5],[9,1,23,3,7,13,64,8,6,62,66,68]),([w18,w0,w1,w2,w31,w3,w5],[6,3,5,13,2,9,23,7,71,4,19,18,66,64,69,0]),([w35,w36,w0,w2,w3,w4,w5],[9,11,3,2,1,7,13,5,8,20,4,80,6,24,14,21,40,12,16,66]),([w0,w1,w15,w2,w3,w7],[61,8,3,6,1,5,7,2,12,24,4,20,63,79,0]),([w152,w0,w1,w2,w3,w4,w5],[6,13,9,3,1,4,32,22,5,33,10,15,7,30,12,16,67,72]),([w0,w1,w30,w2,w14,w4,w5],[10,20,2,13,3,17,8,62,64,29,70,76]),([w59,w0,w1,w2,w14,w4,w5],[9,1,8,6,13,3,64,29,62,81,22,70,0])]
noncomputable def s14_G6x7:=[([w0,w1,w15,w2,w188,w3,w5],[6,8,5,20,1,3,11,61,34,15,26,2,13,12]),([w0,w1,w2,w95,w6,w5],[71,6,14,61,8,20,79,13,3,29,5,64]),([w9,w12,w1,w2,w4],[61,71,19,9,10,37,8,1,7,27,25,63,0]),([w0,w1,w2,w16,w189,w3,w4],[7,3,4,10,2,8,9,63,22,19,23,1,17,14]),([w25,w41,w0,w1,w2,w4,w5],[4,5,29,13,20,1,8,27,9,2,22,66,42,14,12,16,64,68,0])]
noncomputable def s14_G6x8:=[([w130,w0,w1,w2,w3,w4,w5],[9,3,1,2,6,13,5,21,10,4,7,11,30,15,18,14,12,16,72,65,78,75]),([w132,w0,w1,w2,w3,w4,w5],[17,5,33,8,2,6,4,34,11,10,7,13,37,38,31,12,36,73,77]),([w0,w15,w2,w8,w3,w5],[61,8,9,1,5,6,20,22,63,15,11,18,24,28,12,66,0]),([w0,w1,w2,w184,w16,w3,w4],[9,6,2,7,17,3,25,79,10,18,14,8,64,68,0]),([w162,w0,w1,w2,w3,w4,w5],[27,21,3,1,2,13,18,5,7,20,4,6,40,14,12,16,73,76,78,75]),([w159,w0,w1,w2,w3,w4,w5],[27,11,8,2,5,7,17,28,4,34,20,19,6,14,31,12,36,76,62]),([w20,w40,w1,w2,w3,w4,w5],[9,1,7,3,2,4,10,21,70,30,59,37,15,14,29,12,5,16,65]),([w20,w62,w1,w2,w3,w4,w5],[9,7,2,5,34,4,37,63,6,30,62,49,15,18,14,31,29,12,36,65])]
noncomputable def s14_G6x9:=[([w20,w0,w1,w31,w3,w4,w5],[9,8,1,2,7,3,19,5,13,20,21,4,6,27,11,14,55,16,62,76]),([w33,w0,w1,w31,w3,w4,w5],[9,21,1,3,2,23,13,10,38,5,4,7,62,18,14,55,16,80,76]),([w39,w36,w0,w1,w2,w3,w5],[1,11,2,40,10,13,23,66,24,4,16,64,42,12,79,61,67]),([w38,w36,w0,w1,w2,w3,w4],[11,2,8,5,20,1,15,13,3,21,4,79,16,42,24,67]),([w12,w0,w1,w2,w3,w13,w4],[21,4,25,1,19,3,18,71,7,63,29,62,65,61,0]),([w49,w27,w0,w1,w2,w3,w5],[19,2,5,8,1,13,7,9,10,61,14,32,15,18,25,66,64]),([w0,w1,w2,w3,w92,w4],[79,71,6,7,18,17,12,25,62,68,80,0]),([w0,w1,w2,w66,w3,w6,w5],[6,3,1,14,2,11,5,15,8,61,10,13,25,64,66]),([w109,w34,w0,w1,w2,w3,w4],[6,9,4,17,2,3,7,8,10,68,14]),([w12,w0,w1,w2,w3,w193,w4],[9,21,4,7,17,71,5,35,27,37,8,3,62,68,61]),([w150,w0,w1,w2,w3,w4,w5],[7,18,11,8,2,5,10,33,4,34,28,15,17,31,35,36,76,73])]
noncomputable def s14_G6x10:=[([w138,w0,w1,w2,w3,w4,w5],[13,4,3,1,21,9,7,22,5,20,6,17,27,40,14,32,12,16,73,78]),([w9,w0,w30,w2,w8,w4,w5],[4,5,11,17,2,10,20,3,9,1,7,31,12,16,73,70,74,0]),([w9,w0,w1,w2,w90,w4,w5],[4,5,9,10,11,3,20,8,2,1,6,22,13,23,14,26,12,16,66,80,64,68,62]),([w0,w30,w2,w8,w3,w4,w5],[7,9,1,3,2,4,10,17,11,5,48,20,31,29,12,16,70,76,73]),([w0,w1,w2,w90,w3,w4,w5],[6,1,3,2,9,20,13,11,4,5,10,23,18,14,26,12,16,65,80,78,75,77,62]),([w10,w26,w0,w1,w2,w4,w7],[4,8,7,3,6,12,71,17,63,1,62,61]),([w27,w36,w0,w2,w3,w4,w5],[6,8,2,1,7,3,5,13,9,10,4,17,11,24,14,15,52,16,66,72]),([w154,w0,w1,w2,w3,w4,w5],[11,27,3,1,4,6,13,18,5,22,19,7,10,15,14,32,12,16,72,75])]
noncomputable def s14_G6x11:=[([w10,w9,w1,w2,w8,w4,w5],[1,2,10,7,5,11,19,9,61,30,6,14,12,16,70,74,65,81,64]),([w9,w0,w1,w32,w8,w4,w5],[4,5,9,13,1,10,20,8,11,2,6,14,32,16,73,74,70,0]),([w37,w9,w1,w2,w4,w5],[61,63,19,3,1,5,2,4,11,9,8,14,12,16,73,65,0]),([w0,w1,w32,w8,w3,w4,w5],[6,11,1,2,8,5,20,13,9,4,49,10,18,14,32,16,74,72,73]),([w28,w76,w0,w2,w3,w4,w5],[7,4,5,3,2,6,9,11,1,10,65,63,39,15,29,12,16,76,67]),([w34,w0,w1,w2,w3,w4,w7],[6,17,33,3,2,4,7,8,68,10]),([w124,w11,w0,w1,w2,w3,w5],[11,9,5,13,6,71,4,18,3,30,15,64,63,61,66]),([w12,w0,w1,w2,w3,w6],[63,71,3,24,14,8,4,2,7,21,61,0]),([w0,w1,w171,w29,w2,w3,w4],[6,11,8,4,17,15,71,25,5,3,7,12,62,79])]
noncomputable def s14_G6x12:=[([w37,w9,w1,w2,w3,w4,w5],[9,11,1,2,4,5,19,74,18,73,65,48,49,14,29,12,16,70]),([w0,w1,w2,w187,w3,w4,w5],[9,6,26,5,28,2,22,10,18,36,34,30,15,14,31,35,73,77]),([w28,w0,w2,w3,w13,w6,w5],[7,4,1,10,2,11,3,24,15,5,69,71,29,51,12,66]),([w28,w0,w1,w31,w3,w4,w5],[7,8,2,5,10,3,1,11,4,23,9,26,13,15,24,32,16,62,72]),([w36,w19,w0,w2,w3,w4,w5],[13,8,2,5,9,19,11,1,3,6,4,27,33,7,24,23,10,15,12,16,80]),([w137,w0,w1,w2,w3,w4,w5],[11,2,3,1,9,7,8,5,23,20,4,6,27,21,40,14,12,16,76,73,78,75]),([w0,w1,w2,w8,w3,w198,w5],[6,1,54,4,15,9,2,5,11,22,30,10,45,23,18,26,28,12,16]),([w127,w0,w1,w2,w3,w4,w5],[6,3,1,4,9,19,2,5,26,8,17,13,30,10,15,11,14,12,16,73,77]),([w27,w26,w0,w2,w3,w4,w7],[7,10,3,4,8,2,17,69,23,12,67]),([w156,w0,w1,w2,w3,w4,w5],[9,13,3,1,2,6,11,5,19,4,7,30,10,15,18,14,12,16,65,72,78,75])]
noncomputable def s14_G6x13:=[([w77,w0,w1,w2,w3,w4,w5],[9,10,11,15,1,2,13,4,5,18,62,30,14,12,16,65,76]),([w0,w1,w173,w2,w3,w4,w5],[9,6,11,8,2,5,17,15,4,34,10,28,14,23,35,36,76,73]),([w0,w1,w2,w180,w31,w3,w5],[9,6,3,5,13,24,4,71,7,19,14,18,79,64]),([w0,w42,w2,w3,w13,w4,w5],[19,21,1,2,4,20,27,5,3,70,30,29,76,12,56,16,73,65]),([w0,w29,w2,w8,w3,w4,w5],[9,7,1,8,2,4,10,17,11,15,3,5,31,39,12,16,70,73]),([w17,w0,w1,w2,w31,w3,w4],[6,9,3,4,23,1,7,71,13,15,5,18,61,62]),([w0,w1,w84,w2,w3,w4,w5],[7,11,2,3,1,27,20,13,5,4,30,80,21,40,9,8,26,12,16,65,78,75,77,62,0]),([w0,w1,w174,w2,w3,w4,w5],[6,11,8,2,1,7,3,4,17,10,5,15,9,39,24,12,16,62,72,77])]
noncomputable def s14_G6x14:=[([w10,w0,w1,w52,w2,w4,w7],[2,25,1,6,7,5,4,12,27,68,20,19,24,63,74,0]),([w0,w1,w2,w16,w3,w6],[61,8,3,7,1,5,6,14,2,4,25,10,69,79,0]),([w0,w1,w31,w8,w3,w4,w5],[6,11,3,1,2,5,9,13,7,19,4,10,15,23,18,14,76,32,16,73]),([w26,w0,w2,w8,w3,w4,w5],[9,7,8,2,1,4,10,34,15,63,18,12,16,76,62]),([w0,w1,w43,w3,w14,w4,w5],[9,6,13,1,2,5,11,8,19,4,30,10,37,15,18,14,29,3,32,16,72,76]),([w75,w0,w1,w2,w3,w4,w5],[7,1,10,13,8,2,11,5,3,4,9,20,24,23,12,16,78,75]),([w11,w0,w1,w2,w3,w14,w5],[9,5,24,2,15,13,71,6,18,61,64,66,63,0]),([w18,w26,w0,w1,w2,w3,w7],[6,3,19,8,4,2,12,63,7,71]),([w0,w1,w176,w2,w3,w4,w5],[7,11,4,3,1,17,20,13,5,22,48,80,21,40,9,24,32,12,16,65,76,75,77,62,0])]
noncomputable def s14_G6x15:=[([w55,w0,w1,w2,w3,w6,w5],[3,1,6,8,5,13,14,10,61,15,7,11,2,12]),([w10,w51,w0,w1,w2,w4,w5],[4,5,11,8,7,3,6,2,17,1,10,19,15,39,12,16,68,74,81,62,0]),([w10,w0,w1,w29,w2,w4,w5],[11,1,8,6,17,64,3,7,62,39,66,70,68]),([w121,w0,w1,w2,w8,w3,w5],[19,2,3,1,6,9,4,5,11,8,14,16,30,10,15,45,17,13,12,64,65]),([w27,w0,w29,w2,w3,w4,w5],[6,3,2,1,7,8,4,9,5,10,39,23,11,17,15,31,25,16,64,72]),([w79,w0,w1,w2,w3,w6,w5],[21,3,1,13,5,19,8,20,61,6,12,0]),([w24,w17,w0,w1,w2,w3,w6],[6,3,7,1,8,5,14,61,71,15])]
noncomputable def s14_G6x16:=[([w56,w0,w1,w15,w2,w3,w5],[6,20,8,1,3,5,13,61,11,2,0]),([w0,w63,w2,w8,w3,w4,w7],[7,3,4,2,10,9,8,17,69,19,23,18,14,1,74,62]),([w23,w40,w0,w1,w2,w4,w5],[4,5,9,17,10,8,2,3,11,21,1,22,66,47,14,12,16,62,0]),([w0,w1,w2,w86,w3,w4,w7],[9,7,10,22,8,17,2,4,69,14]),([w24,w0,w1,w8,w3,w6,w5],[6,3,1,5,7,8,13,11,15,61,10,64,70]),([w0,w1,w2,w8,w3,w4,w204],[6,2,53,5,19,22,9,4,11,18,30,10,45,23,14,26,35,16,69]),([w24,w11,w0,w1,w2,w3,w5],[3,9,6,2,8,13,67,61,15,63,64,0]),([w36,w0,w1,w2,w3,w4,w7],[7,10,2,23,12,5,1,4,68,62,52,24,61,67])]
noncomputable def s14_G6x17:=[([w149,w0,w1,w2,w3,w6,w5],[6,20,3,1,8,5,13,61,14,2,12,75]),([w18,w0,w1,w29,w2,w3,w5],[6,11,8,5,2,7,3,4,71,17,19,39,69,64,66]),([w54,w37,w1,w2,w3,w4,w5],[3,1,2,22,5,11,10,61,19,9,14,8,12,16,74,70]),([w73,w0,w1,w2,w3,w4,w5],[6,1,17,33,3,4,20,2,8,5,11,10,25,26,16,77,62]),([w26,w0,w2,w8,w3,w4,w7],[7,3,4,2,10,8,17,9,69,19,62,74]),([w24,w28,w0,w1,w3,w6,w5],[6,3,1,7,8,5,13,61,26,14,10,15,67])]
noncomputable def s14_G6x18:=[([w24,w20,w0,w1,w3,w6,w5],[8,1,15,3,7,5,13,61,11,6,20,67,0]),([w0,w1,w2,w53,w3,w6,w5],[6,1,7,5,11,14,2,4,61,66,10,15,25,72,0]),([w10,w0,w1,w2,w190,w6,w5],[11,1,24,14,6,7,29,5,71,13,66,63]),([w21,w0,w1,w29,w2,w3,w5],[11,8,5,2,6,17,4,7,3,71,39,63,64,66,0]),([w22,w0,w1,w29,w2,w3,w4],[11,8,4,5,6,7,3,1,71,17,25,39,69,62,68,61,0]),([w33,w34,w0,w1,w3,w4,w5],[21,9,8,4,1,17,2,10,3,38,5,80,7,25,12,14,16,68]),([w9,w11,w1,w2,w5],[63,71,13,11,30,3,6,24,10,61,1,5,0]),([w10,w24,w0,w1,w2,w6,w5],[5,3,6,8,7,14,71,13,61,2,64,63]),([w110,w40,w0,w1,w2,w3,w4],[11,4,9,2,21,63,10,79,1,30,14,62])]
noncomputable def s14_G6x19:=[([w73,w9,w0,w1,w2,w4,w5],[9,4,5,17,10,20,3,2,8,1,11,6,14,25,26,16,68,62]),([w135,w0,w1,w15,w2,w3,w5],[7,13,5,11,1,6,3,20,66,8,46,12,73]),([w39,w34,w0,w1,w2,w3,w5],[9,1,17,3,4,10,2,19,8,79,16,42,31,25,66,67]),([w38,w34,w0,w1,w2,w3,w4],[9,2,17,1,38,42,26,68,62,25,16,14,79,63,67]),([w36,w0,w2,w8,w3,w4,w5],[9,7,8,2,1,10,4,23,11,5,15,3,33,13,12,16,70,65]),([w80,w1,w2,w8,w3,w4,w5],[6,3,1,2,9,19,4,5,11,8,30,15,45,17,14,13,12,16,70,65,0]),([w34,w28,w0,w1,w3,w4,w5],[6,4,1,3,7,8,2,17,11,10,5,13,12,9,25,15,51,16,70,68]),([w148,w0,w1,w2,w3,w4,w5],[7,17,2,1,10,3,21,27,4,8,5,15,44,12,16,80,65,77,62]),([w23,w0,w1,w15,w2,w3,w5],[6,5,20,1,24,4,2,11,7,66,26,12,70,61,0])]
noncomputable def s14_G6x20:=[([w34,w0,w1,w8,w3,w4,w5],[6,11,4,1,3,9,26,2,19,5,70,7,12,10,15,17,18,14,16,65]),([w24,w0,w1,w8,w3,w4,w5],[6,11,3,1,2,5,22,19,33,61,8,10,15,16,70,64]),([w131,w0,w1,w2,w3,w4,w5],[9,1,3,4,6,21,8,2,26,10,5,7,11,30,38,14,12,16,62,72,77]),([w34,w9,w0,w1,w2,w4,w5],[9,4,5,17,10,20,3,2,8,1,68,14,25,16,62]),([w0,w1,w175,w15,w2,w3,w5],[6,13,1,20,11,24,79,7,28,8,3,12,62,66,0]),([w161,w0,w1,w2,w3,w4,w5],[9,21,1,8,2,7,3,4,27,20,5,6,37,19,17,14,12,16,81,65,77,62]),([w10,w0,w1,w2,w53,w6,w5],[1,24,2,6,7,4,5,14,11,66,10,15,25,61,70,0]),([w24,w22,w0,w1,w2,w3,w6],[3,1,6,7,8,5,13,14,61,71,0]),([w116,w36,w0,w1,w2,w3,w5],[7,11,3,5,6,13,1,8,66,10,15,12]),([w49,w0,w1,w2,w8,w3,w5],[19,2,5,8,1,6,9,32,61,14,10,15,18,13,35,66,64]),([w34,w0,w1,w2,w3,w6,w5],[6,1,7,26,14,4,2,5,66,10,64,15,51,25,69,67]),([w0,w1,w2,w183,w3,w4,w5],[9,6,3,1,2,7,8,5,13,10,4,15,39,14,11,25,16,72,65,78,75])]
noncomputable def s14_G6x21:=[([w19,w0,w29,w2,w3,w4,w5],[11,1,8,2,9,10,15,17,3,4,5,7,27,21,31,12,16,64,72]),([w35,w0,w29,w2,w3,w4,w5],[9,11,5,2,8,17,7,3,4,1,20,6,39,21,40,31,12,16,80,64,72]),([w51,w0,w1,w2,w3,w4,w5],[7,11,2,1,10,8,3,4,17,5,15,39,12,16,81,72,65,77,62,0]),([w126,w0,w1,w2,w3,w4,w5],[6,3,2,1,9,19,4,23,8,5,17,13,10,15,14,11,12,16,73,78]),([w0,w1,w172,w2,w3,w4,w5],[6,11,8,2,1,7,3,4,17,10,5,15,9,39,24,12,16,72,65,77,62]),([w0,w1,w2,w8,w3,w6,w7],[7,3,6,8,1,2,4,63,22,61,19,10]),([w55,w11,w0,w1,w2,w3,w5],[3,1,9,8,5,15,13,61,6,11,10,2,12,0]),([w0,w1,w2,w185,w3,w4,w5],[9,6,5,34,2,13,17,10,8,4,49,80,38,14,31,11,25,36,65,72,78,75,62,0]),([w158,w0,w1,w2,w3,w4,w5],[6,17,1,33,11,8,2,15,4,3,10,5,12,16,72,65,77,67]),([w17,w0,w1,w29,w2,w3,w4],[6,8,4,5,11,7,3,1,71,17,15,39,68,61,62,0]),([w34,w20,w0,w1,w3,w4,w5],[4,1,9,3,21,20,2,8,19,27,5,11,12,6,25,26,14,16,70])]
noncomputable def s14_G6x22:=[([w0,w1,w2,w3,w94,w5],[79,71,6,7,14,24,28,13,64,66,80,0]),([w60,w0,w1,w2,w13,w4,w5],[29,1,3,19,17,8,64,7,62,81,22,18,74,0]),([w33,w24,w0,w1,w3,w6,w5],[3,1,13,6,8,5,61,14,21,10,7,38,67]),([w143,w0,w1,w2,w3],[79,61,9,10,63,19,62,11,65,75]),([w136,w0,w1,w2,w3,w4,w5],[11,1,8,2,9,7,3,4,19,20,5,6,27,21,17,14,12,16,76,65,77,67]),([w37,w9,w1,w2,w8,w4,w5],[19,1,2,3,5,4,10,61,8,14,12,63,16]),([w117,w41,w0,w1,w2,w3,w5],[9,5,21,13,1,27,79,20,61,12]),([w157,w0,w1,w2,w3,w4,w5],[11,9,1,8,2,17,21,4,10,38,3,5,7,14,12,16,77,62])]
noncomputable def s14_D6:=(BN (BN (BN (BN (BN (BL s14_G6x0) (BN (BL s14_G6x1) (BL s14_G6x2))) (BN (BL s14_G6x3) (BL s14_G6x4))) (BN (BL s14_G6x5) (BL s14_G6x6))) (BN (BN (BN (BL s14_G6x7) (BL s14_G6x8)) (BL s14_G6x9)) (BN (BN (BN (BL s14_G6x10) (BL s14_G6x11)) (BL s14_G6x12)) (BN (BL s14_G6x13) (BL s14_G6x14))))) (BN (BN (BN (BN (BL s14_G6x15) (BL s14_G6x16)) (BL s14_G6x17)) (BL s14_G6x18)) (BN (BN (BL s14_G6x19) (BL s14_G6x20)) (BN (BL s14_G6x21) (BL s14_G6x22)))))
set_option maxHeartbeats 0 in theorem s14_C6x0 : K true s14_T s14_t 5 s14_D5 s14_G6x0 = true := rfl
set_option maxHeartbeats 0 in theorem s14_C6x1 : K true s14_T s14_t 5 s14_D5 s14_G6x1 = true := rfl
set_option maxHeartbeats 0 in theorem s14_C6x2 : K true s14_T s14_t 5 s14_D5 s14_G6x2 = true := rfl
set_option maxHeartbeats 0 in theorem s14_C6x3 : K true s14_T s14_t 5 s14_D5 s14_G6x3 = true := rfl
set_option maxHeartbeats 0 in theorem s14_C6x4 : K true s14_T s14_t 5 s14_D5 s14_G6x4 = true := rfl
set_option maxHeartbeats 0 in theorem s14_C6x5 : K true s14_T s14_t 5 s14_D5 s14_G6x5 = true := rfl
set_option maxHeartbeats 0 in theorem s14_C6x6 : K true s14_T s14_t 5 s14_D5 s14_G6x6 = true := rfl
set_option maxHeartbeats 0 in theorem s14_C6x7 : K true s14_T s14_t 5 s14_D5 s14_G6x7 = true := rfl
set_option maxHeartbeats 0 in theorem s14_C6x8 : K true s14_T s14_t 5 s14_D5 s14_G6x8 = true := rfl
set_option maxHeartbeats 0 in theorem s14_C6x9 : K true s14_T s14_t 5 s14_D5 s14_G6x9 = true := rfl
set_option maxHeartbeats 0 in theorem s14_C6x10 : K true s14_T s14_t 5 s14_D5 s14_G6x10 = true := rfl
set_option maxHeartbeats 0 in theorem s14_C6x11 : K true s14_T s14_t 5 s14_D5 s14_G6x11 = true := rfl
set_option maxHeartbeats 0 in theorem s14_C6x12 : K true s14_T s14_t 5 s14_D5 s14_G6x12 = true := rfl
set_option maxHeartbeats 0 in theorem s14_C6x13 : K true s14_T s14_t 5 s14_D5 s14_G6x13 = true := rfl
set_option maxHeartbeats 0 in theorem s14_C6x14 : K true s14_T s14_t 5 s14_D5 s14_G6x14 = true := rfl
set_option maxHeartbeats 0 in theorem s14_C6x15 : K true s14_T s14_t 5 s14_D5 s14_G6x15 = true := rfl
set_option maxHeartbeats 0 in theorem s14_C6x16 : K true s14_T s14_t 5 s14_D5 s14_G6x16 = true := rfl
set_option maxHeartbeats 0 in theorem s14_C6x17 : K true s14_T s14_t 5 s14_D5 s14_G6x17 = true := rfl
set_option maxHeartbeats 0 in theorem s14_C6x18 : K true s14_T s14_t 5 s14_D5 s14_G6x18 = true := rfl
set_option maxHeartbeats 0 in theorem s14_C6x19 : K true s14_T s14_t 5 s14_D5 s14_G6x19 = true := rfl
set_option maxHeartbeats 0 in theorem s14_C6x20 : K true s14_T s14_t 5 s14_D5 s14_G6x20 = true := rfl
set_option maxHeartbeats 0 in theorem s14_C6x21 : K true s14_T s14_t 5 s14_D5 s14_G6x21 = true := rfl
set_option maxHeartbeats 0 in theorem s14_C6x22 : K true s14_T s14_t 5 s14_D5 s14_G6x22 = true := rfl
theorem s14_I6 : LevelNT true s14_T 6 s14_D6 := (LN (LN (LN (LN (LN (LL s14_B s14_W s14_I5 s14_C6x0) (LN (LL s14_B s14_W s14_I5 s14_C6x1) (LL s14_B s14_W s14_I5 s14_C6x2))) (LN (LL s14_B s14_W s14_I5 s14_C6x3) (LL s14_B s14_W s14_I5 s14_C6x4))) (LN (LL s14_B s14_W s14_I5 s14_C6x5) (LL s14_B s14_W s14_I5 s14_C6x6))) (LN (LN (LN (LL s14_B s14_W s14_I5 s14_C6x7) (LL s14_B s14_W s14_I5 s14_C6x8)) (LL s14_B s14_W s14_I5 s14_C6x9)) (LN (LN (LN (LL s14_B s14_W s14_I5 s14_C6x10) (LL s14_B s14_W s14_I5 s14_C6x11)) (LL s14_B s14_W s14_I5 s14_C6x12)) (LN (LL s14_B s14_W s14_I5 s14_C6x13) (LL s14_B s14_W s14_I5 s14_C6x14))))) (LN (LN (LN (LN (LL s14_B s14_W s14_I5 s14_C6x15) (LL s14_B s14_W s14_I5 s14_C6x16)) (LL s14_B s14_W s14_I5 s14_C6x17)) (LL s14_B s14_W s14_I5 s14_C6x18)) (LN (LN (LL s14_B s14_W s14_I5 s14_C6x19) (LL s14_B s14_W s14_I5 s14_C6x20)) (LN (LL s14_B s14_W s14_I5 s14_C6x21) (LL s14_B s14_W s14_I5 s14_C6x22)))))
noncomputable def s14_G7x0:=[([w108,w0,w1,w2,w3,w4],[61,62,6,21,8,3,20,67,1,7,63,9,72,75]),([w0,w1,w2,w32,w3,w4,w5],[61,62,18,4,6,20,5,1,13,23,64,8,72,0]),([w12,w0,w1,w2,w3,w4],[61,9,2,8,25,3,35,1,4,19,27,62,7,18,63,14,65,0]),([w26,w0,w1,w2,w3,w4,w7],[62,7,4,12,25,17,6,8,3,67,63,2,74,77,0]),([w33,w25,w0,w1,w2,w3,w4,w5],[4,5,23,3,9,2,10,21,38,1,63,62,7,18,14,29,12,16,74,65,0]),([w0,w1,w2,w8,w3,w6,w5],[70,3,1,2,7,28,5,4,15,8,69,22,10,61,11,44,14,12,64,66,78,0]),([w17,w0,w1,w2,w8,w3,w4],[61,63,15,10,1,5,3,2,4,22,9,8,12,16,18,14,28,11,62,68]),([w0,w1,w2,w89,w3,w4,w5],[70,62,4,7,18,2,8,5,19,22,23,64,6,69]),([w0,w1,w2,w178,w3,w4,w5],[70,62,4,7,9,3,2,67,23,69,6,19,8,22]),([w11,w0,w1,w2,w3,w6,w5],[63,64,5,13,24,14,3,8,11,6,15,61,67,0]),([w134,w0,w1,w2,w3,w4,w5],[62,6,17,66,7,9,26,67,68,21,8,80,72,0])]
noncomputable def s14_G7x1:=[([w69,w0,w1,w2,w3,w4,w7],[71,63,7,12,1,18,68,20,6,62,3,17,61,79,64,0]),([w49,w0,w1,w2,w3,w5],[66,67,9,6,28,7,61,13,64,68,0]),([w0,w63,w1,w2,w3,w4,w7],[63,67,12,7,3,62,17,4,20,6,8,1,2,61,77,0]),([w19,w0,w1,w2,w3,w4,w7],[61,69,3,19,1,2,10,4,8,9,5,7,6,18,14,35,12,67,82,83,0]),([w35,w0,w1,w2,w3,w4,w7],[63,61,12,3,1,20,40,2,4,8,9,5,18,14,35,67,69,83,82,0]),([w28,w0,w1,w2,w3,w6,w5],[61,69,7,8,2,6,1,5,3,11,10,4,14,15,24,28,12,64,66,78,67,0]),([w0,w1,w2,w31,w3,w4,w5],[64,6,18,5,23,13,7,3,2,1,62,8,4,81,72,65,78,0]),([w0,w1,w2,w3,w4,w106],[61,62,7,11,22,9,64,6,3,26,1,29,72,77]),([w0,w1,w2,w3,w4,w7],[61,62,7,12,8,3,6,67,1,69,9,72,75])]
noncomputable def s14_G7x2:=[([w21,w0,w1,w2,w3,w7],[61,9,8,2,6,3,4,17,7,1,71,63,79,24,20,12,0]),([w39,w0,w1,w2,w3,w7],[61,71,19,18,1,2,8,10,3,6,40,12,63,74,67,75,70]),([w10,w0,w1,w2,w3,w4,w7],[61,71,9,12,1,68,7,25,27,6,62,70,69,64,0]),([w0,w1,w2,w16,w3,w4],[61,33,7,10,8,17,2,3,4,1,69,68,25,0]),([w12,w0,w1,w2,w3,w4,w7],[61,62,4,9,8,25,3,12,27,19,7,17,63,67,0])]
noncomputable def s14_G7x3:=[([w22,w0,w1,w2,w3,w4,w6],[61,71,13,5,6,69,1,7,8,67,25,11,79]),([w20,w0,w1,w2,w3,w6,w5],[61,63,8,2,44,19,1,5,3,21,20,15,4,6,14,28,12,64,66,67,0]),([w33,w0,w1,w2,w3,w6,w5],[61,63,14,8,2,10,38,1,5,3,21,4,7,44,28,12,64,66,67,0]),([w9,w0,w1,w2,w32,w4,w5],[61,62,4,9,10,20,5,1,23,13,17,64,6,8,70,0]),([w28,w25,w0,w1,w2,w3,w4,w5],[7,4,5,10,2,11,1,3,15,23,69,62,65,9,17,24,29,12,16,76,0]),([w0,w1,w2,w67,w8,w3,w4,w5],[6,1,2,9,11,19,22,4,5,18,28,30,10,15,45,23,14,26,12,3,16,65,61,69,73,0]),([w27,w0,w1,w2,w3,w4,w44,w5],[6,1,20,9,13,5,22,33,26,61,10,41,75,11,18,25,2,73,65,72,0]),([w25,w0,w1,w2,w14,w4,w5],[64,6,5,9,20,23,13,3,4,68,29,8,62,22,66,74,72,0])]
noncomputable def s14_G7x4:=[([w0,w1,w2,w43,w3,w4,w5],[74,69,3,15,2,10,1,22,9,4,5,11,33,41,18,8,32,73,65,78,75,0]),([w9,w0,w1,w2,w14,w4,w5],[61,68,64,20,13,5,10,23,17,29,62,8,4,63,0]),([w120,w0,w1,w2,w8,w3,w4,w5],[19,22,1,6,3,5,11,9,33,32,61,41,2,10,15,26,8,12,75]),([w27,w0,w1,w2,w3,w14,w4,w5],[6,1,2,20,5,9,8,13,4,61,64,28,65,10,18,14,26,16,72,0]),([w0,w1,w2,w3,w14,w6,w5],[71,6,79,20,13,24,14,28,2,61,64,66,69,62,0]),([w18,w0,w1,w2,w3,w7],[61,9,6,8,2,3,4,17,19,71,1,69,79,7,10,12,0])]
noncomputable def s14_G7x5:=[([w28,w0,w1,w2,w3,w4,w5,w45],[7,2,10,5,4,17,11,34,28,63,23,62,9,15,24,35,36,1,65,76,0]),([w41,w0,w1,w2,w3,w4,w5],[74,66,9,2,1,21,5,42,68,27,13,8,14,12,16,72,75,0]),([w33,w35,w1,w2,w3,w4,w5],[61,63,20,10,9,2,4,1,5,8,6,18,7,14,28,21,12,16]),([w18,w0,w1,w2,w8,w3,w5],[61,69,36,15,10,4,3,1,5,22,9,8,14,18,28,11,12,64,66]),([w61,w0,w1,w2,w3,w4,w5],[61,68,9,67,11,20,17,13,64,21,72,65,0]),([w19,w0,w1,w2,w3,w4,w44,w5],[11,5,9,19,13,1,22,33,6,61,32,41,75,7,10,15,18,12,2,73,65,72,0]),([w35,w0,w1,w2,w3,w4,w44,w5],[13,1,21,4,5,7,9,20,18,22,61,6,65,40,33,32,12,2,41,73,75,70,0]),([w10,w0,w1,w2,w4,w6,w5],[61,71,8,33,13,6,5,3,66,7,64,11,70])]
noncomputable def s14_G7x6:=[([w19,w0,w1,w2,w3,w14,w4,w5],[2,5,13,8,1,19,9,74,6,7,65,10,15,18,14,11,35,4,16,72,64,86,87,0]),([w35,w0,w1,w2,w3,w14,w4,w5],[1,2,13,8,5,20,9,40,28,4,61,6,65,18,14,11,35,16,70,64,0]),([w39,w0,w1,w2,w3,w14,w5],[61,79,9,42,71,13,10,23,66,64,28,63,73,0]),([w38,w0,w1,w2,w3,w14,w4],[71,61,15,27,68,13,1,20,35,23,5,62,64,70,0]),([w0,w1,w2,w3,w4,w102],[61,62,19,18,21,8,7,3,67,37,1,63,75]),([w25,w20,w0,w1,w2,w3,w4,w5],[4,5,7,21,2,27,3,19,1,63,20,62,18,6,9,14,29,12,16,76,65,0])]
noncomputable def s14_G7x7:=[([w0,w1,w2,w8,w3,w4,w5,w7],[6,3,2,9,19,4,34,69,61,31,8,10,15,14,36,62,0]),([w0,w1,w2,w8,w3,w4,w5,w45],[7,2,9,11,10,4,5,34,15,18,28,69,62,17,14,31,35,36,1,65,0]),([w0,w1,w2,w8,w3,w4,w5,w68],[7,3,9,11,19,22,43,33,61,31,32,34,69,64,10,15,8,62,79]),([w20,w0,w1,w2,w3,w13,w4,w5],[1,2,18,3,7,21,4,63,19,20,5,6,65,9,44,29,12,16,76,62,0]),([w33,w0,w1,w2,w3,w13,w4,w5],[1,2,17,3,21,10,4,38,18,5,63,7,65,9,44,29,12,16,74,62,0]),([w0,w1,w2,w8,w3,w4,w5,w205],[7,3,2,1,19,4,22,11,9,10,69,15,23,14,31,8,12,34,16,5,62,0]),([w0,w1,w2,w3,w6,w7],[71,6,7,3,8,14,61,12,25,1,2,63,4,72,0])]
noncomputable def s14_G7x8:=[([w54,w0,w1,w2,w3,w4,w5],[61,22,4,1,5,9,7,3,28,36,10,43,70,20,34,19,18,14,31,73,65,77,67,0]),([w9,w0,w1,w2,w8,w3,w4,w5],[4,5,9,11,2,1,10,20,70,73,6,61,18,14,29,12,16,65,0]),([w10,w0,w1,w2,w8,w3,w4,w5],[2,1,27,11,4,5,19,18,6,21,61,65,81,10,15,14,29,12,16,70,0]),([w37,w0,w1,w2,w3,w4,w5],[61,63,9,22,21,3,1,5,2,4,19,15,28,6,18,14,12,16,73,65,0]),([w0,w1,w2,w8,w3,w13,w4,w5],[7,1,2,10,4,11,5,3,15,18,69,17,9,44,29,76,12,16,73,65,0]),([w11,w0,w1,w2,w3,w4,w5],[61,63,64,11,15,67,13,3,9,8,6]),([w0,w1,w83,w2,w3,w4,w5],[74,66,33,10,1,2,11,5,15,22,3,13,68,4,7,12,16,0])]
noncomputable def s14_G7x9:=[([w9,w0,w1,w2,w8,w4,w5],[61,63,3,22,5,1,10,4,2,20,8,6,9,11,14,12,16,73,0]),([w10,w0,w1,w2,w8,w4,w5],[61,63,9,8,22,29,1,5,2,4,19,6,27,10,11,15,14,12,16,65,81,0]),([w0,w1,w2,w3,w13,w4,w7],[71,7,79,10,17,25,18,12,1,61,62,63,68,64,0]),([w0,w1,w2,w86,w3,w4,w5],[70,66,1,10,2,9,15,11,4,69,17,22,8,5,14,12,16,0]),([w17,w0,w1,w2,w3,w4,w6],[61,71,15,69,13,5,1,8,67,7,6,11,79]),([w0,w1,w2,w179,w3,w4,w5],[61,69,64,7,11,22,67,3,9,19,6,8]),([w48,w0,w1,w2,w8,w3,w4,w5],[19,5,18,28,6,1,33,32,2,22,61,73,66,4,10,15,13,12,16,75]),([w0,w1,w2,w8,w3,w4,w5],[61,69,15,10,3,1,2,4,5,22,9,8,18,14,28,11,12,16,73,65]),([w36,w0,w1,w2,w3,w4,w5],[66,10,11,1,7,2,23,13,3,5,68,8,21,4,15,24,12,16,80,72,73,75,0])]
noncomputable def s14_G7x10:=[([w9,w0,w1,w2,w4,w7],[71,61,20,8,12,3,10,1,6,9,63,62,67,70,64,0]),([w10,w0,w1,w2,w4,w7],[61,9,2,8,3,6,4,7,1,68,17,27,63,62,25,19,12,14,0]),([w21,w0,w1,w2,w8,w3,w5],[61,63,7,2,4,3,1,5,15,22,28,20,11,19,16,9,18,12,64,66,0]),([w39,w0,w1,w2,w8,w3,w5],[61,63,9,2,4,19,8,10,1,5,22,18,6,11,16,42,28,12,64,66]),([w22,w0,w1,w2,w8,w3,w4],[61,69,7,2,1,5,3,4,10,22,19,8,15,16,9,18,14,35,11,62,68,0]),([w38,w0,w1,w2,w8,w3,w4],[63,61,21,9,22,5,1,15,42,3,2,4,35,16,18,14,62,68,69]),([w23,w0,w1,w2,w8,w3,w4,w5],[6,4,5,9,2,1,19,8,11,61,70,28,10,15,18,14,26,12,16,65,73,0]),([w27,w0,w1,w2,w3,w4,w7],[61,63,7,3,10,1,2,4,8,9,5,12,18,14,25,62,68,67,77,0]),([w70,w0,w1,w2,w3,w6,w5],[71,61,6,14,2,28,66,10,7,64,8,13,69,79,62,0]),([w141,w0,w1,w2,w3,w4,w5],[64,7,13,68,6,21,23,67,66,9,3,80,76,0])]
noncomputable def s14_G7x11:=[([w25,w0,w1,w2,w8,w3,w4,w5],[7,4,5,11,1,2,19,3,9,10,70,18,76,15,23,14,29,12,16,65,73,0]),([w72,w0,w1,w2,w8,w3,w4,w5],[6,4,5,2,1,19,3,9,11,8,22,30,10,15,45,23,14,26,12,16,65,73,0]),([w0,w1,w2,w3,w4,w202],[61,62,7,11,8,3,6,67,1,31,69,77,75]),([w0,w1,w168,w2,w3,w4,w5],[61,62,19,69,6,9,67,3,22,11,8])]
noncomputable def s14_G7x12:=[([w20,w0,w1,w2,w3,w4,w5,w45],[27,2,21,20,18,4,5,34,19,28,63,62,6,14,31,35,36,1,65,76,0]),([w33,w0,w1,w2,w3,w4,w5,w45],[17,2,9,5,4,10,21,38,28,34,63,62,7,14,31,35,36,1,65,74,0]),([w0,w1,w42,w2,w3,w4,w5],[63,61,7,21,3,1,22,5,19,2,4,20,28,27,12,16,73,65,0]),([w28,w0,w1,w2,w3,w13,w4,w5],[7,1,10,2,4,11,3,17,69,5,62,18,65,15,23,29,12,16,76,0]),([w0,w1,w65,w2,w3,w6,w5],[61,67,14,6,8,64,13,5,7,10,3,1,2,69,78,0])]
noncomputable def s14_G7x13:=[([w10,w25,w0,w1,w2,w4,w5],[81,13,4,5,9,6,68,64,23,7,11,62,70,74,66,0]),([w10,w0,w1,w2,w53,w4,w5],[81,9,5,4,66,19,26,17,6,68,11,1,10,74,7,15,14,25,16,70,0]),([w142,w0,w1,w2,w4,w5],[70,64,74,6,9,62,11,65,67,69,76,78]),([w18,w9,w0,w1,w2,w3,w5],[61,71,13,4,17,10,5,70,9,64,66,2,37]),([w10,w23,w0,w1,w2,w4,w5],[81,17,4,5,7,68,64,9,6,11,26,62,74,70,66,0]),([w34,w0,w1,w2,w3,w4,w5],[66,10,9,1,26,7,4,17,8,68,3,2,5,62,15,14,25,16,80,72,0]),([w24,w0,w1,w2,w3,w4,w5],[61,64,6,5,1,13,67,7,3,8,9,0]),([w37,w0,w1,w2,w8,w3,w4,w5],[22,2,1,9,21,3,5,19,4,61,15,6,70,14,8,12,16,0]),([w54,w0,w1,w2,w8,w3,w4,w5],[3,4,5,7,22,1,2,10,61,8,63,19,20,14,12,16,0]),([w0,w1,w2,w8,w3,w4,w7],[61,8,7,33,1,2,5,10,4,22,3,69,19,18,35,12,62,68,77,0])]
noncomputable def s14_G7x14:=[([w48,w27,w0,w1,w2,w3,w4,w5],[19,5,18,13,1,7,26,33,22,2,10,61,66,73,4,11,15,25,16,75]),([w18,w0,w1,w2,w3,w5,w7],[79,63,71,19,4,17,9,2,6,67,3,61]),([w17,w18,w0,w1,w2,w3],[61,79,10,9,1,63,15,2,12,14,11,72,66,74,68,0]),([w0,w1,w2,w88,w3,w4,w5],[61,62,6,11,22,26,19,5,1,3,64,7,29]),([w10,w17,w0,w1,w2,w4],[63,61,9,11,68,15,1,2,10,27,12,16,6,19,14,65,74,70]),([w0,w1,w2,w3,w4,w103],[74,62,70,7,67,3,31,13,6,77,78,75]),([w0,w1,w2,w3,w4,w104],[70,64,69,7,9,8,22,11,6,23,62,46,4,2,77])]
noncomputable def s14_G7x15:=[([w10,w9,w1,w2,w4,w5],[64,68,27,11,15,20,10,13,62,7,74,6,19,66,70,0]),([w9,w0,w1,w30,w2,w4,w5],[63,64,5,13,20,10,4,2,17,26,62,7,3,11,74,0]),([w10,w0,w1,w52,w2,w4,w5],[81,13,4,5,6,27,66,7,23,68,11,2,20,70,19,15,24,12,16,74,0]),([w22,w0,w1,w2,w3,w6],[69,7,11,3,70,1,8,13,5,6,2,71,61,79,25,10,14,0]),([w38,w0,w1,w2,w3,w6],[63,71,15,3,8,1,24,14,38,13,2,61,69,72,67,62]),([w71,w0,w1,w2,w8,w3,w4,w5],[6,2,1,4,5,9,11,10,28,18,15,3,30,45,17,14,13,12,22,16,73,65,0])]
noncomputable def s14_G7x16:=[([w17,w21,w0,w1,w2,w3],[61,63,9,79,20,1,2,16,12,19,24,6,11,70,66,76,68]),([w27,w23,w0,w1,w2,w3,w4,w5],[6,4,5,7,1,8,9,2,26,10,61,64,65,11,13,15,18,14,25,16,72,0]),([w0,w1,w2,w177,w3,w4],[63,74,9,6,8,1,2,10,4,71,18,13,37,14,67,65,77,72,75]),([w0,w1,w2,w8,w3,w14,w4,w5],[6,1,2,20,5,9,4,8,19,28,61,18,72,14,13,11,35,16,73,65,0]),([w21,w0,w1,w2,w3,w5,w7],[61,71,63,9,4,7,3,2,67,24,6,17,79]),([w47,w0,w1,w2,w3,w4],[62,66,6,18,21,7,63,17,67,68,0])]
noncomputable def s14_G7x17:=[([w18,w9,w0,w1,w2,w5],[61,9,70,4,8,20,10,2,1,13,5,71,17,12,66,67,62]),([w10,w0,w1,w2,w3,w6,w5],[71,63,14,13,24,6,2,66,11,7,64,61,62,0]),([w0,w1,w2,w3,w14,w4,w7],[71,61,7,9,5,1,35,23,68,6,20,62,69,64,0]),([w23,w17,w0,w1,w2,w3,w4],[61,71,7,17,5,11,68,15,1,26,4,6,62,69,0]),([w0,w1,w2,w8,w3,w4,w44,w5],[7,1,9,28,22,5,19,20,33,11,61,32,41,75,18,13,12,2,73,65,0]),([w0,w1,w2,w3,w196,w5],[70,64,67,6,13,9,8,7,3,2,32,61,69,62]),([w39,w17,w0,w1,w2,w3],[61,63,9,11,19,2,42,1,5,79,10,3,8,75,67,76,68]),([w0,w1,w2,w91,w4,w5],[74,66,69,10,18,15,2,1,24,35,16,73,65,72]),([w0,w1,w2,w3,w195,w5],[70,64,67,7,18,66,6,11,17,69,65,78]),([w0,w1,w2,w3,w6,w5],[70,64,67,6,13,7,8,14,3,2,61,11,69,62])]
noncomputable def s14_G7x18:=[([w115,w0,w1,w2,w3,w5],[63,64,5,7,3,9,8,10,13,67,6,61,2,11]),([w46,w28,w0,w1,w2,w3,w4,w5],[10,4,7,1,2,17,28,23,11,34,69,62,68,5,9,15,24,12,16]),([w25,w18,w0,w1,w2,w3,w5],[71,6,13,4,70,5,66,9,19,23,2,64,61,69,0]),([w11,w0,w1,w2,w3,w5],[63,24,18,13,11,1,2,8,3,15,5,6,64,61,12,65,0]),([w155,w0,w1,w2,w3,w5],[61,63,9,11,19,47,2,1,5,66,3,8,12,76,65,62]),([w0,w1,w2,w3,w97,w5],[64,69,15,18,13,24,5,85,3,8,6,2,12,84,67]),([w9,w0,w1,w2,w6,w5],[71,63,10,3,14,8,24,20,13,6,2,64,61,67,62,0]),([w10,w0,w1,w2,w6,w5],[63,3,1,11,8,6,7,13,5,2,66,24,64,61,15,14,12,0]),([w10,w0,w1,w2,w4,w5,w7],[63,71,3,17,7,2,4,8,27,6,68,62,74]),([w17,w0,w1,w2,w3,w6],[63,15,11,3,10,8,1,5,13,2,71,61,7,79,14,0]),([w139,w1,w2,w3,w4,w5],[61,69,21,9,2,13,1,4,5,18,62,14,12,16,65,78,75]),([w23,w18,w0,w1,w2,w3,w5],[61,71,7,4,17,5,11,19,26,79,64,6,70,0])]
noncomputable def s14_G7x19:=[([w0,w1,w15,w2,w3,w5],[63,6,20,11,3,1,13,8,5,2,61,66,24,12,0]),([w0,w1,w169,w2,w3,w5],[61,70,7,11,3,10,1,2,71,5,17,13,20,12,67,65,76,62]),([w0,w1,w2,w3,w13,w6,w5],[71,6,13,70,4,2,66,7,44,26,69,10,11,64,61,62,0]),([w10,w18,w0,w1,w2,w5],[61,63,9,36,66,19,1,10,27,11,14,6,15,12,65,70,74]),([w24,w0,w1,w2,w3,w6,w5],[64,6,5,14,24,13,7,3,8,67,61,1,70,78,0])]
noncomputable def s14_G7x20:=[([w25,w21,w0,w1,w2,w3,w5],[63,71,4,6,13,9,66,7,2,23,5,24,64,74,0]),([w25,w22,w0,w1,w2,w3,w4],[79,81,5,4,6,13,7,11,71,23,9,1,25,69,74,0]),([w18,w22,w0,w1,w2,w3],[61,79,10,9,1,69,36,19,14,15,25,11,74,68,72,66]),([w23,w0,w1,w2,w13,w4,w5],[64,7,5,21,17,68,10,26,4,18,8,3,62,22,66,70,76,0]),([w0,w1,w29,w2,w3,w4,w5],[64,6,5,21,17,7,3,26,62,4,8,2,1,81,72,65,77,0]),([w0,w1,w170,w2,w3,w4,w5],[61,64,6,5,11,1,22,18,67,19,26,3,7,8]),([w26,w0,w1,w2,w3,w4,w5],[63,62,7,4,2,17,67,6,8,3,11,0]),([w76,w0,w1,w2,w3,w4,w5],[63,66,67,7,11,6,13,9,62,76,65,0])]
noncomputable def s14_G7x21:=[([w23,w21,w0,w1,w2,w3,w5],[79,71,74,4,7,6,5,26,17,11,64,24,70,0]),([w23,w22,w0,w1,w2,w3,w4],[61,71,5,7,17,11,68,6,1,26,4,25,62,69,0]),([w0,w1,w2,w8,w3,w96,w4,w5],[6,1,2,3,9,19,4,5,11,8,30,10,15,45,17,14,13,12,22,16,61,65,73,69,0]),([w0,w1,w2,w8,w3,w4,w199,w5],[7,3,1,2,15,5,34,11,10,9,61,14,26,8,32,12,22,4,16,64,0]),([w74,w0,w1,w2,w3,w4,w5],[61,68,9,67,6,7,17,11,64,72,65,0])]
noncomputable def s14_G7x22:=[([w23,w19,w0,w1,w2,w3,w4,w5],[2,5,6,9,1,11,8,19,4,74,64,13,7,21,10,15,18,14,12,16,72,66,0]),([w23,w35,w0,w1,w2,w3,w4,w5],[4,5,20,9,1,26,40,2,21,8,61,64,13,6,18,14,12,16,70,65,0]),([w17,w9,w0,w1,w2,w4],[63,74,9,8,5,2,10,20,71,4,1,17,13,14,68,67,64]),([w0,w1,w2,w53,w3,w4,w5],[81,66,33,10,26,5,15,17,68,74,1,7,11,2,25,16,72,75,0]),([w39,w0,w1,w2,w3,w13,w5],[71,63,19,11,66,17,2,10,18,26,4,64,62,74,0]),([w38,w0,w1,w2,w3,w13,w4],[63,79,21,47,71,17,18,26,62,1,15,68,61,0]),([w17,w25,w0,w1,w2,w3,w4],[63,71,15,5,13,4,9,23,6,79,62,76,0])]
noncomputable def s14_G7x23:=[([w17,w9,w0,w1,w2,w3,w4],[63,71,17,5,13,20,4,10,74,62,1,9,68]),([w38,w18,w0,w1,w2,w3],[63,61,21,9,1,15,47,2,4,79,27,3,8,62,67,66]),([w0,w1,w2,w3,w98,w5],[74,64,69,7,14,3,67,6,8,78,62]),([w0,w1,w2,w8,w3,w4,w6,w5],[7,3,1,11,15,5,22,61,10,8,32,69,12,16,64,0]),([w46,w0,w1,w2,w8,w3,w4,w5],[10,4,18,28,15,2,1,31,11,34,6,69,62,68,5,30,17,14,12,16]),([w0,w1,w2,w3,w194,w5],[70,64,62,6,13,7,3,14,23,8,2,69,76,67]),([w160,w0,w1,w2,w3,w4],[63,61,21,9,15,42,2,4,27,68,3,14,8,73,65,75])]
noncomputable def s14_G7x24:=[([w48,w19,w0,w1,w2,w3,w4,w5],[13,5,32,19,18,1,33,6,2,22,61,66,73,4,7,10,15,12,16,75]),([w48,w35,w0,w1,w2,w3,w4,w5],[13,5,21,2,1,20,18,7,9,22,61,73,66,4,6,40,14,32,12,16,75]),([w46,w20,w0,w1,w2,w3,w4,w5],[18,4,15,28,2,27,1,34,19,21,63,62,68,5,6,20,14,31,12,16]),([w46,w33,w0,w1,w2,w3,w4,w5],[18,4,10,28,2,1,34,6,17,31,21,63,62,68,5,7,38,14,12,16]),([w113,w0,w1,w2,w8,w3,w4,w5],[19,22,2,9,11,6,3,5,4,31,43,69,1,30,10,15,23,14,8,34,36,62]),([w0,w1,w2,w3,w99,w5],[70,62,67,6,11,8,9,7,2,22,23,46,69,76]),([w0,w1,w2,w3,w100,w5],[61,62,18,6,7,11,22,26,5,1,3,75,29]),([w0,w1,w2,w3,w4,w201],[74,62,66,6,7,13,67,12,68,77]),([w0,w1,w2,w3,w4,w200],[61,62,7,33,32,8,3,12,75,6,26,1,72])]
noncomputable def s14_G7x25:=[([w9,w0,w1,w2,w13,w4,w5],[63,64,5,13,20,10,4,17,26,62,18,66,3,61,0]),([w0,w1,w30,w2,w3,w4,w5],[63,64,7,5,11,10,2,4,17,26,62,13,3,76,0]),([w0,w1,w52,w2,w3,w4,w5],[81,66,20,13,4,6,27,23,1,68,70,2,19,24,12,16,76,62,0]),([w40,w0,w1,w2,w3,w4,w5],[70,66,21,1,4,9,2,10,68,17,11,47,14,3,12,16,76,62,0]),([w59,w0,w1,w2,w3,w4,w5],[63,64,5,13,9,23,6,4,2,11,19,3,62,81,76,0]),([w60,w0,w1,w2,w3,w4,w5],[61,62,18,4,21,26,5,1,19,81,7,8,64,72,0]),([w12,w0,w1,w2,w3,w4,w5],[63,61,62,9,7,67,8,3,21,27]),([w62,w0,w1,w2,w3,w4,w5],[63,66,9,67,11,10,17,13,62,37,76,65,0])]
noncomputable def s14_D7:=(BN (BN (BN (BN (BL s14_G7x0) (BN (BL s14_G7x1) (BL s14_G7x2))) (BN (BL s14_G7x3) (BL s14_G7x4))) (BN (BN (BL s14_G7x5) (BN (BL s14_G7x6) (BL s14_G7x7))) (BN (BN (BL s14_G7x8) (BL s14_G7x9)) (BN (BN (BL s14_G7x10) (BL s14_G7x11)) (BL s14_G7x12))))) (BN (BN (BN (BL s14_G7x13) (BN (BL s14_G7x14) (BL s14_G7x15))) (BN (BL s14_G7x16) (BL s14_G7x17))) (BN (BN (BL s14_G7x18) (BL s14_G7x19)) (BN (BN (BN (BL s14_G7x20) (BL s14_G7x21)) (BL s14_G7x22)) (BN (BN (BL s14_G7x23) (BL s14_G7x24)) (BL s14_G7x25))))))
set_option maxHeartbeats 0 in theorem s14_C7x0 : K true s14_T s14_t 6 s14_D6 s14_G7x0 = true := rfl
set_option maxHeartbeats 0 in theorem s14_C7x1 : K true s14_T s14_t 6 s14_D6 s14_G7x1 = true := rfl
set_option maxHeartbeats 0 in theorem s14_C7x2 : K true s14_T s14_t 6 s14_D6 s14_G7x2 = true := rfl
set_option maxHeartbeats 0 in theorem s14_C7x3 : K true s14_T s14_t 6 s14_D6 s14_G7x3 = true := rfl
set_option maxHeartbeats 0 in theorem s14_C7x4 : K true s14_T s14_t 6 s14_D6 s14_G7x4 = true := rfl
set_option maxHeartbeats 0 in theorem s14_C7x5 : K true s14_T s14_t 6 s14_D6 s14_G7x5 = true := rfl
set_option maxHeartbeats 0 in theorem s14_C7x6 : K true s14_T s14_t 6 s14_D6 s14_G7x6 = true := rfl
set_option maxHeartbeats 0 in theorem s14_C7x7 : K true s14_T s14_t 6 s14_D6 s14_G7x7 = true := rfl
set_option maxHeartbeats 0 in theorem s14_C7x8 : K true s14_T s14_t 6 s14_D6 s14_G7x8 = true := rfl
set_option maxHeartbeats 0 in theorem s14_C7x9 : K true s14_T s14_t 6 s14_D6 s14_G7x9 = true := rfl
set_option maxHeartbeats 0 in theorem s14_C7x10 : K true s14_T s14_t 6 s14_D6 s14_G7x10 = true := rfl
set_option maxHeartbeats 0 in theorem s14_C7x11 : K true s14_T s14_t 6 s14_D6 s14_G7x11 = true := rfl
set_option maxHeartbeats 0 in theorem s14_C7x12 : K true s14_T s14_t 6 s14_D6 s14_G7x12 = true := rfl
set_option maxHeartbeats 0 in theorem s14_C7x13 : K true s14_T s14_t 6 s14_D6 s14_G7x13 = true := rfl
set_option maxHeartbeats 0 in theorem s14_C7x14 : K true s14_T s14_t 6 s14_D6 s14_G7x14 = true := rfl
set_option maxHeartbeats 0 in theorem s14_C7x15 : K true s14_T s14_t 6 s14_D6 s14_G7x15 = true := rfl
set_option maxHeartbeats 0 in theorem s14_C7x16 : K true s14_T s14_t 6 s14_D6 s14_G7x16 = true := rfl
set_option maxHeartbeats 0 in theorem s14_C7x17 : K true s14_T s14_t 6 s14_D6 s14_G7x17 = true := rfl
set_option maxHeartbeats 0 in theorem s14_C7x18 : K true s14_T s14_t 6 s14_D6 s14_G7x18 = true := rfl
set_option maxHeartbeats 0 in theorem s14_C7x19 : K true s14_T s14_t 6 s14_D6 s14_G7x19 = true := rfl
set_option maxHeartbeats 0 in theorem s14_C7x20 : K true s14_T s14_t 6 s14_D6 s14_G7x20 = true := rfl
set_option maxHeartbeats 0 in theorem s14_C7x21 : K true s14_T s14_t 6 s14_D6 s14_G7x21 = true := rfl
set_option maxHeartbeats 0 in theorem s14_C7x22 : K true s14_T s14_t 6 s14_D6 s14_G7x22 = true := rfl
set_option maxHeartbeats 0 in theorem s14_C7x23 : K true s14_T s14_t 6 s14_D6 s14_G7x23 = true := rfl
set_option maxHeartbeats 0 in theorem s14_C7x24 : K true s14_T s14_t 6 s14_D6 s14_G7x24 = true := rfl
set_option maxHeartbeats 0 in theorem s14_C7x25 : K true s14_T s14_t 6 s14_D6 s14_G7x25 = true := rfl
theorem s14_I7 : LevelNT true s14_T 7 s14_D7 := (LN (LN (LN (LN (LL s14_B s14_W s14_I6 s14_C7x0) (LN (LL s14_B s14_W s14_I6 s14_C7x1) (LL s14_B s14_W s14_I6 s14_C7x2))) (LN (LL s14_B s14_W s14_I6 s14_C7x3) (LL s14_B s14_W s14_I6 s14_C7x4))) (LN (LN (LL s14_B s14_W s14_I6 s14_C7x5) (LN (LL s14_B s14_W s14_I6 s14_C7x6) (LL s14_B s14_W s14_I6 s14_C7x7))) (LN (LN (LL s14_B s14_W s14_I6 s14_C7x8) (LL s14_B s14_W s14_I6 s14_C7x9)) (LN (LN (LL s14_B s14_W s14_I6 s14_C7x10) (LL s14_B s14_W s14_I6 s14_C7x11)) (LL s14_B s14_W s14_I6 s14_C7x12))))) (LN (LN (LN (LL s14_B s14_W s14_I6 s14_C7x13) (LN (LL s14_B s14_W s14_I6 s14_C7x14) (LL s14_B s14_W s14_I6 s14_C7x15))) (LN (LL s14_B s14_W s14_I6 s14_C7x16) (LL s14_B s14_W s14_I6 s14_C7x17))) (LN (LN (LL s14_B s14_W s14_I6 s14_C7x18) (LL s14_B s14_W s14_I6 s14_C7x19)) (LN (LN (LN (LL s14_B s14_W s14_I6 s14_C7x20) (LL s14_B s14_W s14_I6 s14_C7x21)) (LL s14_B s14_W s14_I6 s14_C7x22)) (LN (LN (LL s14_B s14_W s14_I6 s14_C7x23) (LL s14_B s14_W s14_I6 s14_C7x24)) (LL s14_B s14_W s14_I6 s14_C7x25))))))
noncomputable def s14_G8x0:=[([w0,w1,w2,w3,w4,w5,w105],[63,62,6,67,7,11,3,31,8,23,77,4,2,72]),([w0,w1,w2,w3,w4,w6,w5],[64,6,13,5,67,8,33,7,61,21,78,3,70,1,0]),([w70,w0,w1,w2,w3,w4,w5],[74,68,31,2,10,66,7,1,8,15,28,13,22,3,14,5,58,35,16,72,73,77,0]),([w0,w1,w2,w3,w4,w7],[6,9,8,2,17,61,12,4,7,3,67,25,10,5,1,62,35,77,14,75,0]),([w112,w0,w1,w2,w3,w4,w5],[61,62,6,2,9,8,7,67,43,3,77,69,0]),([w46,w0,w1,w2,w3,w4,w5],[79,62,9,17,7,6,63,21,64,68,77,65,67,0])]
noncomputable def s14_G8x1:=[([w0,w1,w2,w3,w14,w4,w5],[66,10,23,1,20,68,33,2,74,28,13,8,5,29,4,35,16,73,72,78,0]),([w28,w0,w1,w2,w3,w4,w5],[61,6,8,2,11,23,17,7,1,4,5,69,10,15,3,43,34,36,9,39,24,28,62,65,77,0]),([w20,w0,w1,w2,w3,w4,w5],[61,27,2,8,19,20,21,1,5,4,63,3,18,31,43,34,36,6,14,28,62,80,65,77,0]),([w33,w0,w1,w2,w3,w4,w5],[61,9,2,8,6,21,1,5,4,63,10,3,38,18,31,43,34,36,14,28,62,76,65,77,80,0]),([w39,w0,w1,w2,w3,w4,w5],[61,67,11,9,64,19,8,3,78,40,10,70,1]),([w38,w0,w1,w2,w3,w4,w5],[63,62,27,67,15,21,3,8,77,9,38,74,2]),([w0,w1,w2,w3,w4,w44,w5],[64,68,20,9,21,1,6,61,13,78,67,65,72,73,0]),([w0,w1,w2,w8,w3,w4,w5],[7,3,1,2,63,9,43,10,4,5,61,15,22,28,33,36,18,31,8,32,34,41,62,45,65,75,0]),([w0,w1,w2,w3,w4,w101,w5],[61,64,7,18,67,6,8,32,26,3,5,1,78,76])]
noncomputable def s14_G8x2:=[([w17,w0,w1,w2,w3,w4],[15,9,3,2,10,61,21,77,13,4,1,8,5,7,33,79,32,22,63,12,16,75,0]),([w9,w0,w1,w2,w4,w5],[9,13,4,5,80,3,64,20,17,2,10,8,62,1,61,11,63,67,6,14,12,16,0]),([w10,w0,w1,w2,w4,w5],[9,11,2,1,80,3,79,8,4,5,19,43,15,13,33,36,61,27,31,32,41,63,67,10,6,7,0]),([w27,w0,w1,w2,w3,w4,w5],[70,3,1,69,7,26,13,10,9,2,4,61,33,8,22,5,41,11,15,39,18,25,65,73,75,78,0]),([w118,w0,w1,w2,w3,w4,w5],[70,64,7,11,3,1,67,6,8,78,33,61,69,0]),([w111,w0,w1,w2,w3,w4,w5],[70,62,7,11,3,67,6,4,31,8,77,1,23,2,76,78,0]),([w0,w1,w2,w3,w13,w4,w5],[66,10,26,68,2,1,7,21,70,18,17,3,15,46,44,5,4,12,16,73,76,77,0]),([w0,w81,w1,w2,w3,w4,w5],[61,69,7,10,17,23,13,26,4,2,5,1,15,9,11,45,24,25,16,80,65,73,78,77,0]),([w0,w1,w2,w3,w4,w5,w7],[62,7,17,4,67,3,9,6,63,43,77,8,74,2,0]),([w0,w1,w2,w3,w4,w5,w45],[62,66,10,9,21,2,7,63,17,67,77,65,76,73,0]),([w0,w1,w2,w3,w4,w5,w68],[79,67,3,9,21,13,7,6,61,63,64,78,0]),([w0,w1,w2,w3,w6,w5],[6,21,3,1,13,14,2,67,5,8,7,70,24,10,64,44,69,78,15,12,76,65,62,0])]
noncomputable def s14_G8x3:=[([w18,w0,w1,w2,w3,w5],[19,21,3,1,63,9,78,36,10,5,4,13,61,7,15,18,43,31,8,34,79,14,0])]
noncomputable def s14_G8x4:=[([w25,w0,w1,w2,w3,w4,w5],[62,6,13,4,64,9,5,7,21,70,23,3,57,1,2,65,76,0]),([w23,w0,w1,w2,w3,w4,w5],[62,7,17,4,64,21,5,6,9,74,26,8,1,58,2,65,72,0]),([w119,w0,w1,w2,w3,w4,w5],[74,64,9,6,8,67,7,5,32,3,78,2,26,1,72,77,0])]
noncomputable def s14_G8x5:=[([w0,w82,w1,w2,w3,w4,w5],[70,64,28,7,62,9,4,5,6,3,23,46,8,22,2,65,76,78,77,69,0]),([w69,w0,w1,w2,w3,w4,w5],[70,66,11,20,1,69,2,4,6,3,19,18,17,57,44,22,8,12,16,73,76,78,0]),([w21,w0,w1,w2,w3,w5],[9,13,3,1,43,2,80,78,6,20,5,8,79,4,74,31,34,63,19,24,16,62,0]),([w39,w0,w1,w2,w3,w5],[9,11,1,3,4,19,61,42,67,2,13,5,8,80,63,10,18,64,27,16,12,78,62,0]),([w22,w0,w1,w2,w3,w4],[9,13,3,2,80,1,77,32,7,10,22,61,5,4,33,79,8,15,25,16,69,75,0]),([w38,w0,w1,w2,w3,w4],[9,11,3,2,1,15,61,42,67,5,13,4,8,80,63,27,21,18,62,16,38,14,77,75,0]),([w19,w0,w1,w2,w3,w4,w5],[69,11,3,80,1,15,9,10,2,4,5,61,8,33,13,32,22,41,7,18,12,65,73,75,78,0]),([w35,w0,w1,w2,w3,w4,w5],[63,21,1,3,7,9,2,4,5,61,13,20,40,33,8,32,22,41,18,12,72,80,73,65,78,75,0]),([w0,w1,w85,w2,w3,w4,w5],[61,62,6,18,11,22,64,7,5,26,3,1,8,29,72,65,78,77,0]),([w48,w0,w1,w2,w3,w4,w5],[79,62,6,7,9,75,21,13,61,66,73,78,65,0]),([w9,w0,w1,w2,w3,w4,w5],[62,17,13,4,64,80,5,10,20,9,11,70,74,1,2,65,0]),([w10,w0,w1,w2,w3,w4,w5],[68,27,11,2,1,66,80,19,13,74,6,7,70,15,14,31,4,12,16,73,0])]
noncomputable def s14_D8:=(BN (BN (BL s14_G8x0) (BL s14_G8x1)) (BN (BL s14_G8x2) (BN (BL s14_G8x3) (BN (BL s14_G8x4) (BL s14_G8x5)))))
set_option maxHeartbeats 0 in theorem s14_C8x0 : K true s14_T s14_t 7 s14_D7 s14_G8x0 = true := rfl
set_option maxHeartbeats 0 in theorem s14_C8x1 : K true s14_T s14_t 7 s14_D7 s14_G8x1 = true := rfl
set_option maxHeartbeats 0 in theorem s14_C8x2 : K true s14_T s14_t 7 s14_D7 s14_G8x2 = true := rfl
theorem s14_C8x3 : K true s14_T s14_t 7 s14_D7 s14_G8x3 = true := rfl
set_option maxHeartbeats 0 in theorem s14_C8x4 : K true s14_T s14_t 7 s14_D7 s14_G8x4 = true := rfl
set_option maxHeartbeats 0 in theorem s14_C8x5 : K true s14_T s14_t 7 s14_D7 s14_G8x5 = true := rfl
theorem s14_I8 : LevelNT true s14_T 8 s14_D8 := (LN (LN (LL s14_B s14_W s14_I7 s14_C8x0) (LL s14_B s14_W s14_I7 s14_C8x1)) (LN (LL s14_B s14_W s14_I7 s14_C8x2) (LN (LL s14_B s14_W s14_I7 s14_C8x3) (LN (LL s14_B s14_W s14_I7 s14_C8x4) (LL s14_B s14_W s14_I7 s14_C8x5)))))
noncomputable def s14_G9x0:=[([w0,w1,w2,w3,w4,w5],[6,9,21,8,2,5,13,41,17,10,4,15,3,80,78,33,43,77,7,31,32,22,34,36,0])]
noncomputable def s14_D9:=(BL s14_G9x0)
theorem s14_C9x0 : K true s14_T s14_t 8 s14_D8 s14_G9x0 = true := rfl
theorem s14_I9 : LevelNT true s14_T 9 s14_D9 := (LL s14_B s14_W s14_I8 s14_C9x0)
theorem s14_L : LowN true s14_R s14_T 10 := lowSearchT s14_B s14_I9 47 (rfl)
def stop_T : Nat := 0xffffffccffff0000faf0f80000000000
def stop_R : List Nat := [0,1,2,3,4,5,6]
def stop_E : List (Nat × Nat × Nat) := [(0,42,43),(1,41,43),(2,40,44),(3,35,43),(4,36,52),(5,11,43),(6,16,80)]
theorem stop_B : baseOK stop_T stop_R stop_E = true := rfl
def stop_Z : List SliceD := [(0xaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa,10,[5,4,6,3,1,2])]
theorem stop_Y : ∀ s ∈ stop_Z, SliceN true stop_R stop_T s := by
  unfold stop_Z
  simp only [List.forall_mem_cons]
  exact ⟨mkSlice (w:=1) stop_B s14_B s14_L rfl,by simp⟩
def stop_C : RTree (Nat × List (Nat × Nat × Nat)) := (RL (0,[]))
def stop_t : Tabs := (1,0,stop_C.map (mkCut true stop_Z),RE,RE)
theorem stop_W : TabsP true stop_R stop_T stop_t := ⟨cutsGoodT stop_Y (rfl),RTree.allB_ok (rfl),RTree.allB_ok (rfl)⟩
noncomputable def stop_D8 : BTree StP := BL []
theorem stop_I8 : LevelNT true stop_T 8 stop_D8 := levelEmpty
noncomputable def stop_G9x0:=[([w0,w1,w2,w3,w4,w5,w107],[1])]
noncomputable def stop_D9:=(BL stop_G9x0)
theorem stop_C9x0 : K true stop_T stop_t 8 stop_D8 stop_G9x0 = true := rfl
theorem stop_I9 : LevelNT true stop_T 9 stop_D9 := (LL stop_B stop_W stop_I8 stop_C9x0)
theorem stop_L : LowN true stop_R stop_T 10 := lowSearchT stop_B stop_I9 53 (rfl)
def m1_T : Nat := 0xeae8eae8eae8eae8eae8eae8eae8eae8
def m1_R : List Nat := [0,1,2,3]
def m1_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,1,5),(3,1,9)]
theorem m1_B : baseOK m1_T m1_R m1_E = true := rfl
def m1_Z : List SliceD := []
theorem m1_Y : ∀ s ∈ m1_Z, SliceN false m1_R m1_T s := by
  intro s hs; cases hs
def m1_C : RTree (Nat × List (Nat × Nat × Nat)) := RE
def m1_t : Tabs := (0,7,m1_C.map (mkCut false m1_Z),(RN (RN (RN (RL (5,4)) (RL (9,1))) (RN (RL (5,1)) (RL (6,10)))) (RN (RN (RL (3,1)) (RL (6,12))) (RL (3,10)))),(RN (RL (3,4,2,5,1,6)) (RL (5,2,4,3,1,6))))
theorem m1_W : TabsP false m1_R m1_T m1_t := ⟨cutsGoodT m1_Y (rfl),RTree.allB_ok (rfl),RTree.allB_ok (rfl)⟩
noncomputable def m1_D3 : BTree StP := BL []
theorem m1_I3 : LevelNT false m1_T 3 m1_D3 := levelEmpty
noncomputable def m1_G4x0:=[([w0,w1,w2,w3],[4,6,3,7,5,1,2,8,9])]
noncomputable def m1_D4:=(BL m1_G4x0)
theorem m1_C4x0 : K false m1_T m1_t 3 m1_D3 m1_G4x0 = true := rfl
theorem m1_I4 : LevelNT false m1_T 4 m1_D4 := (LL m1_B m1_W m1_I3 m1_C4x0)
theorem m1_L : LowN false m1_R m1_T 5 := lowSearchT m1_B m1_I4 5 (rfl)
def m2_T : Nat := 0xfeeefae8feeefae8feeefae8feeefae8
def m2_R : List Nat := [0,1,2,3,4]
def m2_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,1,5),(3,1,9),(4,1,17)]
theorem m2_B : baseOK m2_T m2_R m2_E = true := rfl
def m2_Z : List SliceD := [(0x33333333333333333333333333333333,5,[0,2,3,4]),(0xf0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f,5,[0,1,4,3])]
theorem m2_Y : ∀ s ∈ m2_Z, SliceN false m2_R m2_T s := by
  unfold m2_Z
  simp only [List.forall_mem_cons]
  exact ⟨mkSlice (w:=0) m2_B m1_B m1_L rfl,mkSlice (w:=0) m2_B m1_B m1_L rfl,by simp⟩
def m2_C : RTree (Nat × List (Nat × Nat × Nat)) := (RN (RL (0,[])) (RL (1,[])))
def m2_t : Tabs := (2,11,m2_C.map (mkCut false m2_Z),(RN (RN (RN (RN (RL (3,1)) (RL (12,24))) (RL (5,20))) (RN (RN (RL (3,10)) (RL (18,10))) (RL (18,24)))) (RN (RN (RN (RL (5,1)) (RL (12,20))) (RL (17,1))) (RN (RL (9,1)) (RL (6,10))))),(RN (RN (RL (5,8,4,9,1,12)) (RL (18,1,16,3,2,17))) (RL (12,1,8,5,4,9))))
theorem m2_W : TabsP false m2_R m2_T m2_t := ⟨cutsGoodT m2_Y (rfl),RTree.allB_ok (rfl),RTree.allB_ok (rfl)⟩
noncomputable def m2_D5 : BTree StP := BL []
theorem m2_I5 : LevelNT false m2_T 5 m2_D5 := levelEmpty
noncomputable def m2_G6x0:=[([w0,w1,w2,w3,w4],[3,7,8,6,10,12,13,2,9,11,1,4,5,14,16,15])]
noncomputable def m2_D6:=(BL m2_G6x0)
theorem m2_C6x0 : K false m2_T m2_t 5 m2_D5 m2_G6x0 = true := rfl
theorem m2_I6 : LevelNT false m2_T 6 m2_D6 := (LL m2_B m2_W m2_I5 m2_C6x0)
theorem m2_L : LowN false m2_R m2_T 7 := lowSearchT m2_B m2_I6 48 (rfl)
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
noncomputable def m3_G3x0:=[([w0,w1,w2],[1,3,5,2,4,6])]
noncomputable def m3_D3:=(BL m3_G3x0)
theorem m3_C3x0 : K false m3_T m3_t 2 m3_D2 m3_G3x0 = true := rfl
theorem m3_I3 : LevelNT false m3_T 3 m3_D3 := (LL m3_B m3_W m3_I2 m3_C3x0)
theorem m3_L : LowN false m3_R m3_T 4 := lowSearchT m3_B m3_I3 63 (rfl)
def m4_T : Nat := 0xeee8eee8eee8eee8eee8eee8eee8eee8
def m4_R : List Nat := [0,1,2,3]
def m4_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,1,5),(3,1,9)]
theorem m4_B : baseOK m4_T m4_R m4_E = true := rfl
def m4_Z : List SliceD := [(0xf0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f,4,[0,1,3])]
theorem m4_Y : ∀ s ∈ m4_Z, SliceN false m4_R m4_T s := by
  unfold m4_Z
  simp only [List.forall_mem_cons]
  exact ⟨mkSlice (w:=0) m4_B m3_B m3_L rfl,by simp⟩
def m4_C : RTree (Nat × List (Nat × Nat × Nat)) := (RL (0,[]))
def m4_t : Tabs := (1,0,m4_C.map (mkCut false m4_Z),RE,RE)
theorem m4_W : TabsP false m4_R m4_T m4_t := ⟨cutsGoodT m4_Y (rfl),RTree.allB_ok (rfl),RTree.allB_ok (rfl)⟩
noncomputable def m4_D3 : BTree StP := BL []
theorem m4_I3 : LevelNT false m4_T 3 m4_D3 := levelEmpty
noncomputable def m4_G4x0:=[([w0,w1,w2,w3],[1])]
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
noncomputable def m5_G4x0:=[([w0,w1,w2,w3],[1,2,6,9,3,4,5,7,8,10])]
noncomputable def m5_D4:=(BL m5_G4x0)
theorem m5_C4x0 : K false m5_T m5_t 3 m5_D3 m5_G4x0 = true := rfl
theorem m5_I4 : LevelNT false m5_T 4 m5_D4 := (LL m5_B m5_W m5_I3 m5_C4x0)
theorem m5_L : LowN false m5_R m5_T 5 := lowSearchT m5_B m5_I4 5 (rfl)
def m6_T : Nat := 0xeac8e8c0eac8e8c0eac8e8c0eac8e8c0
def m6_R : List Nat := [0,1,2,3,4]
def m6_E : List (Nat × Nat × Nat) := [(0,10,11),(1,4,6),(2,2,6),(3,3,11),(4,3,19)]
theorem m6_B : baseOK m6_T m6_R m6_E = true := rfl
def m6_Z : List SliceD := [(0xaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa,5,[1,3,2,4]),(0xf0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f,5,[0,1,3,4])]
theorem m6_Y : ∀ s ∈ m6_Z, SliceN false m6_R m6_T s := by
  unfold m6_Z
  simp only [List.forall_mem_cons]
  exact ⟨mkSlice (w:=1) m6_B m4_B m4_L rfl,mkSlice (w:=0) m6_B m5_B m5_L rfl,by simp⟩
def m6_C : RTree (Nat × List (Nat × Nat × Nat)) := (RN (RL (0,[])) (RL (1,[])))
def m6_t : Tabs := (2,12,m6_C.map (mkCut false m6_Z),(RN (RN (RN (RN (RL (13,12)) (RL (6,20))) (RL (11,9))) (RN (RN (RL (6,3)) (RL (6,18))) (RL (11,3)))) (RN (RN (RN (RL (6,5)) (RL (19,3))) (RL (13,9))) (RN (RN (RL (19,18)) (RL (13,21))) (RL (25,9))))),(RN (RN (RL (13,3,9,6,5,11)) (RL (6,9,12,11,2,13))) (RL (19,12,18,13,21,6))))
theorem m6_W : TabsP false m6_R m6_T m6_t := ⟨cutsGoodT m6_Y (rfl),RTree.allB_ok (rfl),RTree.allB_ok (rfl)⟩
noncomputable def m6_D5 : BTree StP := BL []
theorem m6_I5 : LevelNT false m6_T 5 m6_D5 := levelEmpty
noncomputable def m6_G6x0:=[([w0,w1,w2,w3,w4],[2,3,12,4,1,10,14,13,5,8,11,6,7,17,9,15,16])]
noncomputable def m6_D6:=(BL m6_G6x0)
theorem m6_C6x0 : K false m6_T m6_t 5 m6_D5 m6_G6x0 = true := rfl
theorem m6_I6 : LevelNT false m6_T 6 m6_D6 := (LL m6_B m6_W m6_I5 m6_C6x0)
theorem m6_L : LowN false m6_R m6_T 7 := lowSearchT m6_B m6_I6 48 (rfl)
def m7_T : Nat := 0xe888e888e888e888e888e888e888e888
def m7_R : List Nat := [0,1,2,3]
def m7_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,9,13),(3,5,13)]
theorem m7_B : baseOK m7_T m7_R m7_E = true := rfl
def m7_Z : List SliceD := [(0xf0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0,4,[0,1,3])]
theorem m7_Y : ∀ s ∈ m7_Z, SliceN false m7_R m7_T s := by
  unfold m7_Z
  simp only [List.forall_mem_cons]
  exact ⟨mkSlice (w:=4) m7_B m3_B m3_L rfl,by simp⟩
def m7_C : RTree (Nat × List (Nat × Nat × Nat)) := (RL (0,[]))
def m7_t : Tabs := (1,0,m7_C.map (mkCut false m7_Z),RE,RE)
theorem m7_W : TabsP false m7_R m7_T m7_t := ⟨cutsGoodT m7_Y (rfl),RTree.allB_ok (rfl),RTree.allB_ok (rfl)⟩
noncomputable def m7_D3 : BTree StP := BL []
theorem m7_I3 : LevelNT false m7_T 3 m7_D3 := levelEmpty
noncomputable def m7_G4x0:=[([w0,w1,w2,w3],[1])]
noncomputable def m7_D4:=(BL m7_G4x0)
theorem m7_C4x0 : K false m7_T m7_t 3 m7_D3 m7_G4x0 = true := rfl
theorem m7_I4 : LevelNT false m7_T 4 m7_D4 := (LL m7_B m7_W m7_I3 m7_C4x0)
theorem m7_L : LowN false m7_R m7_T 5 := lowSearchT m7_B m7_I4 5 (rfl)
def m8_T : Nat := 0xa888a880a888a880a888a880a888a880
def m8_R : List Nat := [0,1,2,3,4]
def m8_E : List (Nat × Nat × Nat) := [(0,6,7),(1,5,7),(2,3,7),(3,3,11),(4,3,19)]
theorem m8_B : baseOK m8_T m8_R m8_E = true := rfl
def m8_Z : List SliceD := []
theorem m8_Y : ∀ s ∈ m8_Z, SliceN false m8_R m8_T s := by
  intro s hs; cases hs
def m8_C : RTree (Nat × List (Nat × Nat × Nat)) := RE
def m8_t : Tabs := (0,10,m8_C.map (mkCut false m8_Z),(RN (RN (RN (RN (RL (13,12)) (RL (13,25))) (RL (7,3))) (RN (RL (7,22)) (RL (7,21)))) (RN (RN (RN (RL (11,10)) (RL (13,21))) (RL (11,3))) (RN (RL (11,9)) (RL (19,3))))),(RN (RL (7,9,5,11,3,13)) (RL (11,5,9,7,3,13))))
theorem m8_W : TabsP false m8_R m8_T m8_t := ⟨cutsGoodT m8_Y (rfl),RTree.allB_ok (rfl),RTree.allB_ok (rfl)⟩
noncomputable def m8_D4 : BTree StP := BL []
theorem m8_I4 : LevelNT false m8_T 4 m8_D4 := levelEmpty
noncomputable def m8_G5x0:=[([w0,w1,w2,w3,w4],[3,10,7,9,6,8,1,2,4,5,11,12])]
noncomputable def m8_D5:=(BL m8_G5x0)
theorem m8_C5x0 : K false m8_T m8_t 4 m8_D4 m8_G5x0 = true := rfl
theorem m8_I5 : LevelNT false m8_T 5 m8_D5 := (LL m8_B m8_W m8_I4 m8_C5x0)
theorem m8_L : LowN false m8_R m8_T 6 := lowSearchT m8_B m8_I5 48 (rfl)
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
noncomputable def m9_G4x0:=[([w0,w1,w2,w3],[7,2,5,3,4,6,1,8,9])]
noncomputable def m9_D4:=(BL m9_G4x0)
theorem m9_C4x0 : K false m9_T m9_t 3 m9_D3 m9_G4x0 = true := rfl
theorem m9_I4 : LevelNT false m9_T 4 m9_D4 := (LL m9_B m9_W m9_I3 m9_C4x0)
theorem m9_L : LowN false m9_R m9_T 5 := lowSearchT m9_B m9_I4 5 (rfl)
def m10_T : Nat := 0xe8a8c888e8a8c888e8a8c888e8a8c888
def m10_R : List Nat := [0,1,2,3,4]
def m10_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,10,14),(3,6,14),(4,5,21)]
theorem m10_B : baseOK m10_T m10_R m10_E = true := rfl
def m10_Z : List SliceD := []
theorem m10_Y : ∀ s ∈ m10_Z, SliceN false m10_R m10_T s := by
  intro s hs; cases hs
def m10_C : RTree (Nat × List (Nat × Nat × Nat)) := RE
def m10_t : Tabs := (0,7,m10_C.map (mkCut false m10_Z),(RN (RN (RN (RL (14,12)) (RL (3,10))) (RN (RL (14,10)) (RL (14,22)))) (RN (RN (RL (21,20)) (RL (3,17))) (RL (21,17)))),(RN (RN (RL (3,28,10,21,1,14)) (RL (21,10,20,3,17,14))) (RL (14,17,12,3,10,21))))
theorem m10_W : TabsP false m10_R m10_T m10_t := ⟨cutsGoodT m10_Y (rfl),RTree.allB_ok (rfl),RTree.allB_ok (rfl)⟩
noncomputable def m10_D4 : BTree StP := BL []
theorem m10_I4 : LevelNT false m10_T 4 m10_D4 := levelEmpty
noncomputable def m10_G5x0:=[([w0,w1,w2,w3,w4],[5,6,7,4,3,2,1,8,9,10])]
noncomputable def m10_D5:=(BL m10_G5x0)
theorem m10_C5x0 : K false m10_T m10_t 4 m10_D4 m10_G5x0 = true := rfl
theorem m10_I5 : LevelNT false m10_T 5 m10_D5 := (LL m10_B m10_W m10_I4 m10_C5x0)
theorem m10_L : LowN false m10_R m10_T 6 := lowSearchT m10_B m10_I5 48 (rfl)
def m11_T : Nat := 0xeaeaeae8eaeaeae8eaeaeae8eaeaeae8
def m11_R : List Nat := [0,1,2,3,4]
def m11_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,1,5),(3,1,9),(4,1,17)]
theorem m11_B : baseOK m11_T m11_R m11_E = true := rfl
def m11_Z : List SliceD := [(0xffff0000ffff0000ffff0000ffff,5,[0,1,2,3])]
theorem m11_Y : ∀ s ∈ m11_Z, SliceN false m11_R m11_T s := by
  unfold m11_Z
  simp only [List.forall_mem_cons]
  exact ⟨mkSlice (w:=0) m11_B m1_B m1_L rfl,by simp⟩
def m11_C : RTree (Nat × List (Nat × Nat × Nat)) := (RL (0,[]))
def m11_t : Tabs := (1,0,m11_C.map (mkCut false m11_Z),RE,RE)
theorem m11_W : TabsP false m11_R m11_T m11_t := ⟨cutsGoodT m11_Y (rfl),RTree.allB_ok (rfl),RTree.allB_ok (rfl)⟩
noncomputable def m11_D4 : BTree StP := BL []
theorem m11_I4 : LevelNT false m11_T 4 m11_D4 := levelEmpty
noncomputable def m11_G5x0:=[([w0,w1,w2,w3,w4],[1])]
noncomputable def m11_D5:=(BL m11_G5x0)
theorem m11_C5x0 : K false m11_T m11_t 4 m11_D4 m11_G5x0 = true := rfl
theorem m11_I5 : LevelNT false m11_T 5 m11_D5 := (LL m11_B m11_W m11_I4 m11_C5x0)
theorem m11_L : LowN false m11_R m11_T 6 := lowSearchT m11_B m11_I5 48 (rfl)
def m12_T : Nat := 0xeae8eac8eae0e8c0eae8eac8eae0e8c0
def m12_R : List Nat := [0,1,2,3,4,5]
def m12_E : List (Nat × Nat × Nat) := [(0,10,11),(1,4,6),(2,2,6),(3,3,11),(4,5,21),(5,3,35)]
theorem m12_B : baseOK m12_T m12_R m12_E = true := rfl
def m12_Z : List SliceD := [(0xaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa,7,[3,1,2,4,5]),(0xffff0000ffff0000ffff0000ffff,7,[0,1,2,3,5]),(0xffffffff00000000ffffffff,7,[0,2,1,3,4]),(0xffff000000000000ffff,5,[1,2,0,3]),(0x33333333333333333333333333333333,6,[0,3,2,4,5]),(0xa0a00000a0a00000a0a00000a0a,4,[1,3,5]),(0xa0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a,5,[3,1,5,4]),(0xff00ff0000000000ff00ff00,5,[0,1,2,4]),(0xf0f00000f0f00000f0f00000f0f,5,[0,1,3,5]),(0x222222220000000022222222,4,[2,3,4]),(0xff000000ff000000ff000000ff00,5,[0,1,2,5]),(0xff00000000000000ff000000000000,4,[0,1,2]),(0x22222222222222222222222222222222,5,[3,2,4,5]),(0xff00ff0000000000ff00ff00000000,5,[1,0,2,4]),(0xff000000ff000000ff000000ff0000,5,[2,0,1,5]),(0xff00ff00ff00ff00ff00ff00ff00ff,6,[1,2,0,4,5]),(0xf0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f,6,[0,3,1,5,4]),(0xffff000000000000ffff000000000000,5,[0,1,2,3]),(0xff00ff00ff00ff00ff00ff00ff00ff00,6,[0,1,2,4,5])]
theorem m12_Y : ∀ s ∈ m12_Z, SliceN false m12_R m12_T s := by
  unfold m12_Z
  simp only [List.forall_mem_cons]
  exact ⟨mkSlice (w:=1) m12_B m2_B m2_L rfl,mkSlice (w:=0) m12_B m6_B m6_L rfl,mkSlice (w:=0) m12_B m6_B m6_L rfl,mkSlice (w:=0) m12_B m7_B m7_L rfl,mkSlice (w:=0) m12_B m8_B m8_L rfl,mkSlice (w:=1) m12_B m3_B m3_L rfl,mkSlice (w:=1) m12_B m1_B m1_L rfl,mkSlice (w:=8) m12_B m1_B m1_L rfl,mkSlice (w:=0) m12_B m5_B m5_L rfl,mkSlice (w:=1) m12_B m3_B m3_L rfl,mkSlice (w:=8) m12_B m1_B m1_L rfl,mkSlice (w:=48) m12_B m3_B m3_L rfl,mkSlice (w:=1) m12_B m1_B m1_L rfl,mkSlice (w:=32) m12_B m9_B m9_L rfl,mkSlice (w:=16) m12_B m9_B m9_L rfl,mkSlice (w:=0) m12_B m10_B m10_L rfl,mkSlice (w:=0) m12_B m8_B m8_L rfl,mkSlice (w:=48) m12_B m1_B m1_L rfl,mkSlice (w:=8) m12_B m11_B m11_L rfl,by simp⟩
def m12_C : RTree (Nat × List (Nat × Nat × Nat)) := (RN (RN (RN (RN (RN (RL (14,[])) (RL (0,[]))) (RL (10,[]))) (RN (RN (RL (12,[])) (RL (2,[(0,0,3)]))) (RL (2,[])))) (RN (RN (RN (RL (9,[])) (RL (0,[(1,2,4)]))) (RL (4,[]))) (RN (RN (RL (11,[])) (RL (0,[(1,1,3)]))) (RL (1,[]))))) (RN (RN (RN (RN (RL (13,[])) (RL (15,[]))) (RL (7,[]))) (RN (RN (RL (5,[])) (RL (1,[(0,0,4),(1,5,2)]))) (RL (16,[])))) (RN (RN (RN (RL (17,[])) (RL (1,[(0,0,3)]))) (RL (6,[]))) (RN (RN (RL (8,[])) (RL (3,[]))) (RL (18,[]))))))
def m12_t : Tabs := (24,36,m12_C.map (mkCut false m12_Z),(RN (RN (RN (RN (RN (RN (RL (11,3)) (RL (13,44))) (RL (21,37))) (RN (RL (35,34)) (RL (6,4)))) (RN (RN (RL (41,9)) (RL (6,34))) (RN (RL (6,5)) (RL (13,37))))) (RN (RN (RN (RN (RL (13,12)) (RL (41,37))) (RL (11,9))) (RN (RL (21,49)) (RL (35,19)))) (RN (RN (RL (6,42)) (RL (6,2))) (RN (RL (35,49)) (RL (41,40)))))) (RN (RN (RN (RN (RN (RL (13,5)) (RL (21,19))) (RL (21,5))) (RN (RL (35,3)) (RL (6,3)))) (RN (RN (RL (21,20)) (RL (6,19))) (RN (RL (6,20)) (RL (6,28))))) (RN (RN (RN (RN (RL (25,9)) (RL (25,19))) (RL (25,17))) (RN (RL (25,26)) (RL (6,36)))) (RN (RN (RL (6,12)) (RL (13,9))) (RN (RL (25,24)) (RL (11,10))))))),(RN (RN (RN (RN (RN (RL (25,5,17,13,9,21)) (RL (11,49,9,35,3,25))) (RL (13,42,12,41,9,6))) (RN (RN (RL (41,3,33,11,9,35)) (RL (21,9,5,25,17,13))) (RL (6,9,2,13,5,11)))) (RN (RN (RN (RL (13,26,12,25,9,6)) (RL (13,49,9,35,3,25))) (RL (35,12,34,13,37,6))) (RN (RN (RL (35,28,34,25,49,6)) (RL (13,28,10,25,9,6))) (RL (11,33,3,41,9,35))))) (RN (RN (RN (RN (RL (21,34,20,35,19,6)) (RL (13,49,9,21,5,25))) (RL (35,9,33,11,3,41))) (RN (RN (RL (11,12,10,13,9,6)) (RL (35,20,34,21,49,6))) (RL (21,34,20,35,49,6)))) (RN (RN (RN (RL (11,28,10,25,9,6)) (RL (13,3,4,11,9,6))) (RL (21,26,20,25,17,6))) (RN (RN (RL (6,49,4,35,3,21)) (RL (6,49,4,35,2,21))) (RL (6,9,4,11,3,13)))))))
theorem m12_W : TabsP false m12_R m12_T m12_t := ⟨cutsGoodT m12_Y (rfl),RTree.allB_ok (rfl),RTree.allB_ok (rfl)⟩
noncomputable def m12_D4 : BTree StP := BL []
theorem m12_I4 : LevelNT false m12_T 4 m12_D4 := levelEmpty
noncomputable def m12_G5x0:=[([w11,w12,w1,w2,w3],[26,13,1,3,2,16,42,43,39])]
noncomputable def m12_D5:=(BL m12_G5x0)
theorem m12_C5x0 : K false m12_T m12_t 4 m12_D4 m12_G5x0 = true := rfl
theorem m12_I5 : LevelNT false m12_T 5 m12_D5 := (LL m12_B m12_W m12_I4 m12_C5x0)
noncomputable def m12_G6x0:=[([w0,w1,w2,w95,w6,w5],[43,3,42,14,2,9,5,45,7,37]),([w41,w0,w1,w2,w3,w6,w5],[26,2,9,14,10,37,45,21,42,73,69,40,63]),([w0,w1,w2,w3,w94,w5],[7,43,12,14,15,3,45,24,63,37,53,49,71]),([w0,w15,w2,w8,w3,w5],[12,8,10,7,2,15,5,3,9,20,61,50,63,79]),([w0,w1,w43,w3,w4,w7],[22,13,7,3,18,20,5,12,11,1,4,6,14,61,8]),([w0,w1,w30,w2,w32,w4,w5],[17,9,6,36,10,19,35,4,1,61,74,62,82]),([w11,w0,w1,w2,w3,w7],[42,43,1,5,11,21,25,2,39,0]),([w0,w42,w2,w3,w6,w5],[7,12,13,30,10,20,4,61,9,5,26,31,15,2,63,83]),([w0,w1,w2,w3,w92,w4],[43,12,21,11,3,8,46,19,66,38,53,51,72]),([w0,w1,w2,w16,w3,w6],[12,1,39,2,30,4,18,3,6,11,5,37,63,65]),([w0,w1,w2,w32,w13,w4,w5],[3,4,35,9,19,5,1,6,8,37,2,38,41]),([w9,w12,w1,w2,w4],[43,13,4,2,11,10,1,23,6,61,15]),([w37,w9,w1,w2,w4,w5],[22,13,17,16,9,5,1,6,10,4,62,2,41,14,21,61]),([w12,w0,w1,w2,w3,w6],[39,43,2,4,15,16,23,1,42,0]),([w0,w1,w16,w8,w3,w4],[22,39,1,4,16,18,14,11,6,3,2,20,13,8,7,63]),([w0,w1,w2,w93,w4,w7],[43,12,39,1,4,46,8,3,6,38]),([w0,w1,w15,w2,w3,w7],[12,2,11,10,4,1,61,5,3,9,7,38,66,65]),([w40,w0,w1,w2,w3,w4,w7],[13,1,6,21,18,38,46,14,11,76,64,40,39,66]),([w0,w1,w30,w2,w14,w4,w5],[12,7,19,9,2,4,6,1,38,41,37,50]),([w9,w11,w1,w2,w5],[43,26,5,1,15,41,3,9,6,25,80,68])]
noncomputable def m12_D6:=(BL m12_G6x0)
set_option maxHeartbeats 0 in theorem m12_C6x0 : K false m12_T m12_t 5 m12_D5 m12_G6x0 = true := rfl
theorem m12_I6 : LevelNT false m12_T 6 m12_D6 := (LL m12_B m12_W m12_I5 m12_C6x0)
noncomputable def m12_G7x0:=[([w0,w1,w2,w32,w3,w4,w5],[37,13,3,5,9,24,2,15,4,38,70,8,62,47,51,49,67,0]),([w12,w0,w1,w2,w3,w4],[42,13,7,11,1,2,18,10,4,39,16,32,8,14,64,38,52,61,0]),([w22,w0,w1,w2,w3,w4,w6],[39,43,12,2,3,23,1,10,11,65,24,47,45,40]),([w0,w63,w1,w2,w3,w4,w7],[39,40,12,21,1,38,2,4,3,61,48,0]),([w0,w1,w2,w8,w3,w6,w5],[39,7,12,1,10,62,2,5,6,3,50,37,61]),([w0,w1,w2,w89,w3,w4,w5],[39,37,13,16,2,4,38,3,8,5]),([w20,w0,w1,w2,w3,w6,w5],[67,1,5,15,12,26,2,9,10,61,31,7,50,40,0]),([w9,w0,w1,w2,w32,w4,w5],[15,5,4,6,9,38,25,70,10,19,37,62,56,61,0]),([w21,w0,w1,w2,w3,w7],[44,8,55,2,4,1,9,32,19,10,7,15,11,3,39,40,66,38,45,0]),([w11,w0,w1,w2,w3,w6,w5],[39,26,37,15,1,2,40,3,65,24,41]),([w19,w0,w1,w2,w3,w4,w7],[61,1,4,7,27,11,5,14,3,6,20,13,16,8,18,40,66,0]),([w0,w1,w2,w3,w4,w106],[48,8,37,7,3,40,1,16,44,47]),([w0,w1,w2,w16,w3,w4],[13,12,1,4,11,55,2,19,18,10,66,3,6,15,39,20,46,61,58,37,65,0]),([w12,w0,w1,w2,w3,w4,w7],[42,13,38,2,11,16,1,40,61,32,19,48]),([w0,w1,w2,w43,w3,w4,w5],[61,22,4,33,1,14,27,20,5,6,18,13,16,8,2,63,47,68,0]),([w9,w0,w1,w2,w14,w4,w5],[70,10,25,6,7,2,19,5,4,38,9,37,41,52,56,0]),([w0,w1,w2,w3,w14,w6,w5],[43,12,14,24,45,3,7,42,9,39,37,69,54,46,63,0])]
noncomputable def m12_G7x1:=[([w37,w0,w1,w2,w3,w4,w5],[42,39,7,8,17,20,10,1,5,31,16,14,4,62,52,0]),([w11,w0,w1,w2,w3,w4,w5],[42,39,26,37,1,3,40,25,2]),([w9,w0,w1,w2,w4,w7],[43,4,9,1,25,11,2,55,6,21,15,41,61,38,0]),([w21,w0,w1,w2,w8,w3,w5],[61,22,20,4,9,17,8,2,5,7,10,65,31,3,41,37,45,0]),([w22,w0,w1,w2,w8,w3,w4],[39,17,7,1,4,27,16,5,20,6,3,14,13,8,2,22,38,46,58,40,61,0]),([w41,w0,w1,w2,w3,w4,w5],[13,22,46,17,48,9,2,73,10,14,21,38,63,51,52,0]),([w9,w0,w1,w2,w8,w4,w5],[17,62,6,22,2,5,4,13,41,9,1,14,28,21,38,61,0]),([w0,w1,w2,w3,w13,w4,w7],[43,12,21,19,6,46,8,39,3,44,38,66,54,45,64,0]),([w61,w0,w1,w2,w3,w4,w5],[42,15,22,46,40,37,25,63,45,77]),([w0,w1,w2,w3,w4,w102],[40,13,26,1,12,50,9,18,55,2,10,8,7,47,61,64]),([w0,w1,w2,w3,w6,w7],[43,12,1,11,2,14,4,3,42,21,39,47,37,61,0]),([w0,w1,w42,w2,w3,w4,w5],[12,7,17,27,20,61,9,4,5,34,1,67,64,53,0]),([w0,w1,w65,w2,w3,w6,w5],[42,3,37,14,40,1,5,2,62,41,44,0])]
noncomputable def m12_G7x2:=[([w0,w1,w2,w88,w3,w4,w5],[7,37,3,5,48,4,1,38,16]),([w0,w1,w2,w3,w14,w4,w7],[43,3,15,25,9,5,48,46,16,7,44,54,38,39]),([w9,w0,w1,w30,w2,w4,w5],[11,4,5,9,6,37,23,81,18,24,10,62,57,75,74,0]),([w21,w0,w1,w2,w3,w5,w7],[39,43,32,8,4,2,44,15,11,1,40]),([w0,w1,w2,w3,w4,w103],[48,38,3,40,1,28,47,2,44]),([w0,w1,w2,w3,w4,w104],[41,37,23,16,4,38,13,2,3,8,49,50]),([w0,w1,w2,w8,w3,w4,w7],[3,18,20,5,44,8,61,7,16,6,10,1,14,4,48,38,46]),([w22,w0,w1,w2,w3,w6],[39,7,30,4,10,2,5,3,12,6,1,18,43,11,24,63,65,0]),([w0,w1,w2,w91,w4,w5],[48,17,6,15,52,47,44,11,8,49])]
noncomputable def m12_G7x3:=[([w0,w1,w2,w3,w98,w5],[48,37,3,40,1,14,47,2,44]),([w11,w0,w1,w2,w3,w5],[39,7,8,15,18,1,10,2,5,42,26,31,3,68,52,37,69,0]),([w9,w0,w1,w2,w13,w4,w5],[11,4,5,9,37,6,23,41,18,38,1,24,8,52,57,75,0]),([w0,w1,w2,w3,w97,w5],[40,13,26,2,3,47,10,59,6,8,4,16,1,7,18,84,63]),([w9,w0,w1,w2,w6,w5],[43,41,2,4,9,14,5,1,6,37,0]),([w0,w1,w15,w2,w3,w5],[41,21,29,3,10,9,1,18,24,45,63,15,5,65,50,38,61,0]),([w0,w1,w2,w3,w13,w6,w5],[43,12,39,45,30,4,6,3,11,54,37,44]),([w0,w1,w2,w3,w99,w5],[39,37,13,16,2,40,23,3,8,50]),([w0,w1,w2,w3,w100,w5],[48,8,38,5,3,7,37,1,44,51]),([w0,w1,w30,w2,w3,w4,w5],[7,41,37,6,5,9,4,38,11,62,1,50,51,49,0]),([w40,w0,w1,w2,w3,w4,w5],[22,41,17,76,19,6,14,1,45,28,21,64,37,49,38,52,0]),([w12,w0,w1,w2,w3,w4,w5],[39,42,13,38,2,32,40,23,8]),([w62,w0,w1,w2,w3,w4,w5],[39,11,45,15,25,40,38,23,64,46,78])]
noncomputable def m12_D7:=(BN (BN (BL m12_G7x0) (BL m12_G7x1)) (BN (BL m12_G7x2) (BL m12_G7x3)))
set_option maxHeartbeats 0 in theorem m12_C7x0 : K false m12_T m12_t 6 m12_D6 m12_G7x0 = true := rfl
set_option maxHeartbeats 0 in theorem m12_C7x1 : K false m12_T m12_t 6 m12_D6 m12_G7x1 = true := rfl
set_option maxHeartbeats 0 in theorem m12_C7x2 : K false m12_T m12_t 6 m12_D6 m12_G7x2 = true := rfl
set_option maxHeartbeats 0 in theorem m12_C7x3 : K false m12_T m12_t 6 m12_D6 m12_G7x3 = true := rfl
theorem m12_I7 : LevelNT false m12_T 7 m12_D7 := (LN (LN (LL m12_B m12_W m12_I6 m12_C7x0) (LL m12_B m12_W m12_I6 m12_C7x1)) (LN (LL m12_B m12_W m12_I6 m12_C7x2) (LL m12_B m12_W m12_I6 m12_C7x3)))
noncomputable def m12_G8x0:=[([w0,w1,w2,w3,w14,w4,w5],[45,13,7,17,10,6,15,9,46,24,48,2,47,51,63,71,0]),([w0,w1,w2,w3,w4,w5,w105],[39,38,12,40,28,2,4,3,1]),([w20,w0,w1,w2,w3,w4,w5],[50,13,29,17,9,27,16,53,7,64,1,14,5,4,8,28,22,20,40,61,52,67,0]),([w0,w1,w2,w3,w4,w6,w5],[37,3,24,40,14,12,1,42,23,2,51,47,49,62,0]),([w0,w1,w2,w3,w4,w7],[13,12,1,4,11,5,7,38,3,2,19,48,14,10,18,40,6,44,37,0]),([w0,w1,w2,w3,w4,w44,w5],[37,13,26,46,9,11,42,3,51,40,47,49,63,62,0]),([w0,w1,w2,w8,w3,w4,w5],[12,27,29,4,34,8,62,7,17,33,20,5,61,6,14,44,13,1,28,37,41,52,49,38,71,0]),([w0,w1,w2,w3,w4,w101,w5],[42,37,3,22,40,8,1,5,2,44])]
noncomputable def m12_G8x1:=[([w9,w0,w1,w2,w4,w5],[22,14,17,10,19,2,6,9,38,4,5,53,1,24,37,41,21,40,56,57,0]),([w0,w82,w1,w2,w3,w4,w5],[39,7,37,13,16,2,4,5,3,8,38,53,0]),([w0,w1,w2,w3,w13,w4,w5],[45,11,12,30,10,17,46,6,19,23,41,1,50,49,64,62,0]),([w0,w81,w1,w2,w3,w4,w5],[39,44,6,19,24,5,34,15,4,11,17,53,52,0]),([w21,w0,w1,w2,w3,w5],[22,15,29,5,17,3,9,8,39,51,4,1,10,21,53,45,44,0]),([w22,w0,w1,w2,w3,w4],[11,8,17,2,15,42,3,23,49,6,4,5,53,46,10,16,1,20,37,41,0]),([w19,w0,w1,w2,w3,w4,w5],[22,47,27,29,6,53,4,1,14,7,17,72,3,16,8,28,20,5,40,63,52,61,0]),([w0,w1,w85,w2,w3,w4,w5],[48,37,3,8,7,4,38,5,1,0]),([w0,w1,w2,w3,w4,w5,w7],[38,12,19,40,21,1,3,39,25,2,49,50,51,61,0]),([w0,w1,w2,w3,w4,w5,w45],[38,13,45,11,12,39,23,6,15,49,40,50,51,64,62,0]),([w0,w1,w2,w3,w4,w5,w68],[60,37,12,11,13,1,40,23,2,39,3,44,51,62]),([w0,w1,w2,w3,w6,w5],[7,33,15,1,5,39,12,30,10,2,4,37,18,6,24,40,38,0]),([w9,w0,w1,w2,w3,w4,w5],[37,19,24,5,38,4,25,9,53,6,23,41,62,0])]
noncomputable def m12_D8:=(BN (BL m12_G8x0) (BL m12_G8x1))
set_option maxHeartbeats 0 in theorem m12_C8x0 : K false m12_T m12_t 7 m12_D7 m12_G8x0 = true := rfl
set_option maxHeartbeats 0 in theorem m12_C8x1 : K false m12_T m12_t 7 m12_D7 m12_G8x1 = true := rfl
theorem m12_I8 : LevelNT false m12_T 8 m12_D8 := (LN (LL m12_B m12_W m12_I7 m12_C8x0) (LL m12_B m12_W m12_I7 m12_C8x1))
noncomputable def m12_G9x0:=[([w0,w1,w2,w3,w4,w5],[7,33,15,17,29,8,27,12,11,4,6,1,5,53,51,49,20,0])]
noncomputable def m12_D9:=(BL m12_G9x0)
theorem m12_C9x0 : K false m12_T m12_t 8 m12_D8 m12_G9x0 = true := rfl
theorem m12_I9 : LevelNT false m12_T 9 m12_D9 := (LL m12_B m12_W m12_I8 m12_C9x0)
theorem m12_L : LowN false m12_R m12_T 10 := lowSearchT m12_B m12_I9 47 (rfl)
def mtop_T : Nat := 0xffffffccffff0000faf0f80000000000
def mtop_R : List Nat := [0,1,2,3,4,5,6]
def mtop_E : List (Nat × Nat × Nat) := [(0,42,43),(1,41,43),(2,40,44),(3,35,43),(4,36,52),(5,11,43),(6,16,80)]
theorem mtop_B : baseOK mtop_T mtop_R mtop_E = true := rfl
def mtop_Z : List SliceD := [(0xaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa,10,[5,4,6,3,1,2])]
theorem mtop_Y : ∀ s ∈ mtop_Z, SliceN false mtop_R mtop_T s := by
  unfold mtop_Z
  simp only [List.forall_mem_cons]
  exact ⟨mkSlice (w:=1) mtop_B m12_B m12_L rfl,by simp⟩
def mtop_C : RTree (Nat × List (Nat × Nat × Nat)) := (RL (0,[]))
def mtop_t : Tabs := (1,0,mtop_C.map (mkCut false mtop_Z),RE,RE)
theorem mtop_W : TabsP false mtop_R mtop_T mtop_t := ⟨cutsGoodT mtop_Y (rfl),RTree.allB_ok (rfl),RTree.allB_ok (rfl)⟩
noncomputable def mtop_D9 : BTree StP := BL []
theorem mtop_I9 : LevelNT false mtop_T 9 mtop_D9 := levelEmpty
noncomputable def mtop_G10x0:=[([w0,w1,w2,w3,w4,w5,w107],[1])]
noncomputable def mtop_D10:=(BL mtop_G10x0)
theorem mtop_C10x0 : K false mtop_T mtop_t 9 mtop_D9 mtop_G10x0 = true := rfl
theorem mtop_I10 : LevelNT false mtop_T 10 mtop_D10 := (LL mtop_B mtop_W mtop_I9 mtop_C10x0)
theorem mtop_L : LowN false mtop_R mtop_T 11 := lowSearchT mtop_B mtop_I10 53 (rfl)


def target (x : Fin 7 → Bool) : Bool := (340282362880300966328156000714628268032 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)
def theInputs : List Sig := rootsW [0,1,2,3,4,5,6]
def graph : Sig := W stop_T
theorem sameT : mtop_T = stop_T := rfl
theorem graph_eq_T : stop_T = 340282362880300966328156000714628268032 := rfl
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

def tableWitness : Circuit := ⟨[⟨.or, [3, 4]⟩, ⟨.and, [5, 0]⟩, ⟨.and, [3, 8]⟩, ⟨.and, [1, 5]⟩, ⟨.or, [4, 10]⟩, ⟨.or, [6, 9]⟩, ⟨.or, [6, 2]⟩, ⟨.and, [13, 5]⟩, ⟨.and, [12, 11]⟩, ⟨.and, [7, 14]⟩, ⟨.or, [15, 16]⟩], 17⟩

set_option maxHeartbeats 0 in
theorem upper : HasCircuitSize 7 target 11 := by
  refine ⟨tableWitness, by simp [FanInTwo, tableWitness], by decide, ?_⟩
  decide +kernel

theorem lower (t : ℕ) (h : HasCircuitSize 7 target t) : 11 ≤ t := by
  by_contra! small
  obtain ⟨C, legal, size, eval⟩ := h
  apply tooSmall
  exact ⟨C, legal, by omega, eval⟩

end PEqualNP.Outside.V_meta_112864__k11

theorem PEqualNP.Outside.V_meta_112864__k11 : (PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (340282362880300966328156000714628268032 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 11 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (340282362880300966328156000714628268032 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 11 ≤ t) :=
  ⟨PEqualNP.Outside.V_meta_112864__k11.upper, PEqualNP.Outside.V_meta_112864__k11.lower⟩
