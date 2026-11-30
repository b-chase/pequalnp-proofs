import PEqualNP.Defs

namespace PEqualNP.Outside.V_meta_109461__k12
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
def w3:=0xffff0000ffff0000ffff0000ffff0000
def w4:=0xff00ff00ff00ff00ff00ff00ff00ff00
def w5:=0xffffffff00000000ffffffff00000000
def w6:=0xffffffffffffffff0000000000000000
def w7:=0xffffffff000000000000000000000000
def w8:=0xcccccccc00000000cccccccc00000000
def w9:=0xcc00cc00cc00cc00cc00cc00cc00cc00
def w10:=0xcccccccccccccccc0000000000000000
def w11:=0xf000f000f000f000f000f000f000f000
def w12:=0xc0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0
def w13:=0xc000c000c000c000c000c000c000c000
def w14:=0x2aaa2aaa2aaa2aaa2aaa2aaa2aaa2aaa
def w15:=0xcccc0000cccc0000cccc0000cccc0000
def w16:=0xcccccccccccccccccccccccc00000000
def w17:=0xff00ff0000000000ff00ff0000000000
def w18:=0xffff0000ffff0000ffff000000000000
def w19:=0xaaaa0000aaaa0000aaaa0000aaaa0000
def w20:=0xccc0ccc0ccc0ccc0ccc0ccc0ccc0ccc
def w21:=0x30f030f030f030f030f030f030f030f0
def w22:=0x88888888888888888888888888888888
def w23:=0xe0e0e0e0e0e0e0e0e0e0e0e0e0e0e0e0
def w24:=0xf0f0f0f0f0f0f0f00000000000000000
def w25:=0xf0f0f0f0f0f0f0f0f0f0f0f000000000
def w26:=0xff00ff00cc00cc00ff00ff00cc00cc00
def w27:=0xff00ff00ff00ff00ff00ff0000000000
def w28:=0xffccffccffccffccffccffccffccffcc
def w29:=0xffffffffccccccccffffffffcccccccc
def w30:=0xffffffffffffffffffffffff00000000
def w31:=0x3f003f003f003f003f003f003f003f00
def w32:=0xeeee0000eeee0000eeee0000eeee0000
def w33:=0xeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeee
def w34:=0xfff00000fff00000fff00000fff00000
def w35:=0xfff0fff0fff0fff0fff0fff0fff0fff0
def w36:=0xcc00cc00cc00cc00cc00cc00cc00cc
def w37:=0xf0f0f0f0f0f0f0f0c0c0c0c0c0c0c0c0
def w38:=0xfcf0fcf0fcf0fcf0fcf0fcf0fcf0fcf0
def w39:=0xfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfc
def w40:=0xffccffcc00000000ffccffcc00000000
def w41:=0xffffffffffffffffcccccccccccccccc
def w42:=0xf000f000f000f000f000f000f000f0
def w43:=0xcccccccccc00cc00cccccccccc00cc00
def w44:=0xee00ee00ee00ee00ee00ee00ee00ee00
def w45:=0xf0f0f0f000000000f0f0f0f000000000
def w46:=0xc0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c
def w47:=0xf000f000f000f000f000f000f000f00
def w48:=0x30303030303030303030303030303030
def w49:=0x33003300330033003300330033003300
def w50:=0xccc0ccc0ccc0ccc0ccc0ccc0ccc0ccc0
def w51:=0xccccccccccccccccc0c0c0c0c0c0c0c0
def w52:=0xeeeeeeee00000000eeeeeeee00000000
def w53:=0xfcccfcccfcccfcccfcccfcccfcccfccc
def w54:=0xfcfc0000fcfc0000fcfc0000fcfc0000
def w55:=0xffc0ffc0ffc0ffc0ffc0ffc0ffc0ffc0
def w56:=0xffffffffcccccccccccccccccccccccc
def w57:=0xfc00fc00fc00fc00fc00fc00fc00fc00
def w58:=0xfcfcfcfcfcfcfcfccccccccccccccccc
def w59:=0xff00ff00ff00ff000000000000000000
def w60:=0xff88ff88ff88ff88ff88ff88ff88ff88
def w61:=0xffaaffaaffaaffaaffaaffaaffaaffaa
def w62:=0xffccffccccccccccffccffcccccccccc
def w63:=0xffffffff00000000cccccccc00000000
def w64:=0xffffffffcccccccc0000000000000000
def w65:=0xffffffffff00ff00ffffffffff00ff00
def w66:=0x3fff00003fff00003fff00003fff0000
def w67:=0x3fff3fff000000003fff3fff00000000
def w68:=0xa8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8
def w69:=0xaaaaaaaa00000000aaaaaaaa00000000
def w70:=0xc0ccc0ccc0ccc0ccc0ccc0ccc0ccc0cc
def w71:=0xc0f0c0f0c0f0c0f0c0f0c0f0c0f0c0f0
def w72:=0xcc0ccc0ccc0ccc0ccc0ccc0ccc0ccc0c
def w73:=0xcccccccc000000000000000000000000
def w74:=0xcf00cf00cf00cf00cf00cf00cf00cf00
def w75:=0xf030f030f030f030f030f030f030f030
def w76:=0xf300f300f300f300f300f300f300f300
def w77:=0xfcfcfcfc00000000fcfcfcfc00000000
def w78:=0xfcfcfcfcfcfcfcfc0000000000000000
def w79:=0xff000000ff000000ff000000ff000000
def w80:=0xffaa0000ffaa0000ffaa0000ffaa0000
def w81:=0xffff000000000000ffff000000000000
def w82:=0xffffaaaaffffaaaaffffaaaaffffaaaa
def w83:=0xffffccccffffccccffffccccffffcccc
def w84:=0xffffff00ffffff00ffffff00ffffff00
def w85:=0xffffffffccccccccffffffff00000000
def w86:=0xffffffffffffffffcccccccc00000000
def w87:=0xfffffffffffffffff0f0f0f0f0f0f0f0
def w88:=0xc000c000c000c000c000c000c000c0
def w89:=0xc000c000c000c000c000c000c000c00
def w90:=0x2aaa00002aaa00002aaa00002aaa0000
def w91:=0x2aaa2aaa000000002aaa2aaa00000000
def w92:=0x30003000300030003000300030003000
def w93:=0x88880000888800008888000088880000
def w94:=0xaa00aa00aa00aa00aa00aa00aa00aa00
def w95:=0xaa88aa88aa88aa88aa88aa88aa88aa88
def w96:=0xaaaa8888aaaa8888aaaa8888aaaa8888
def w97:=0xaaaaaa00aaaaaa00aaaaaa00aaaaaa00
def w98:=0xcc88cc88cc88cc88cc88cc88cc88cc88
def w99:=0xcccc8888cccc8888cccc8888cccc8888
def w100:=0xcccccc00cccccc00cccccc00cccccc00
def w101:=0xe000e000e000e000e000e000e000e000
def w102:=0xe0e00000e0e00000e0e00000e0e00000
def w103:=0xf0c0f0c0f0c0f0c0f0c0f0c0f0c0f0c0
def w104:=0xf0f00000f0f00000f0f0000000000000
def w105:=0xf0f00000f0f00000f0f00000f0f00000
def w106:=0xf8f8f0f0f8f8f0f0f8f8f0f0f8f8f0f0
def w107:=0xf8f8f8f8f8f8f8f8f8f8f8f8f8f8f8f8
def w108:=0xfafafafafafafafafafafafafafafafa
def w109:=0xff000000ff000000ff00000000000000
def w110:=0xff88ff00ff88ff00ff88ff00ff88ff00
def w111:=0xffaaff00ffaaff00ffaaff00ffaaff00
def w112:=0xfff0fff000000000fff0fff000000000
def w113:=0xfff0fff0f0f0f0f0fff0fff0f0f0f0f0
def w114:=0xfff0fff0fff0fff00000000000000000
def w115:=0xfff0fff0fff0fff0ff00ff00ff00ff00
def w116:=0xffff0000aaaa0000ffff0000aaaa0000
def w117:=0xffff8888ffff8888ffff8888ffff8888
def w118:=0xffffaaaa00000000ffffaaaa00000000
def w119:=0xffffc000ffffc000ffffc000ffffc000
def w120:=0xfffff0f0fffff0f0fffff0f0fffff0f0
def w121:=0xffffffff00000000f0f0f0f000000000
def w122:=0xffffffff88888888ffffffff88888888
def w123:=0xffffffffaaaaaaaaffffffffaaaaaaaa
def w124:=0xffffffffc000c000ffffffffc000c000
def w125:=0xffffffffcc00cc00ffffffffcc00cc00
def w126:=0xfffffffff0f0f0f0ffffffff00000000
def w127:=0xfffffffff0f0f0f0fffffffff0f0f0f0
def w128:=0xffffffffff00ff000000000000000000
def w129:=0xffffffffffffffffff00ff0000000000
def w130:=0xffffffffffffffffff00ff00ff00ff00
def w131:=0x2aaa2aaa000000002aaa2aaa
def w132:=0x2aaa00002aaa00002aaa00002aaa
def w133:=0xfc00fc00fc00fc00fc00fc00fc00fc
def w134:=0xff000000ff000000ff000000ff0000
def w135:=0xff0000ffff000000ff0000ffff0000
def w136:=0xff00ff0000000000ff00ff00000000
def w137:=0xffffff0000000000ffffff00000000
def w138:=0xa0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a
def w139:=0xc0ccccc0c0ccccc0c0ccccc0c0ccccc
def w140:=0xf0f00000f0f00000f0f00000f0f0000
def w141:=0xf0f0f0f000000000f0f0f0f00000000
def w142:=0xf0fffff000000000f0fffff00000000
def w143:=0x22222222222222222222222222222222
def w144:=0x2222aaaa2222aaaa2222aaaa2222aaaa
def w145:=0x30303030f0f0f0f030303030f0f0f0f0
def w146:=0x33330000333300003333000033330000
def w147:=0x33330000ffff000033330000ffff0000
def w148:=0x33333333000000003333333300000000
def w149:=0x3ccc3ccc3ccc3ccc3ccc3ccc3ccc3ccc
def w150:=0x3cf03cf03cf03cf03cf03cf03cf03cf0
def w151:=0x3fc03fc03fc03fc03fc03fc03fc03fc0
def w152:=0x44444444444444444444444444444444
def w153:=0x4444cccc4444cccc4444cccc4444cccc
def w154:=0x70707070707070707070707070707070
def w155:=0x77007700770077007700770077007700
def w156:=0x77770000777700007777000077770000
def w157:=0xaaa0aaa0aaa0aaa0aaa0aaa0aaa0aaa0
def w158:=0xaaaaa0a0aaaaa0a0aaaaa0a0aaaaa0a0
def w159:=0xaaaaaaaa88888888aaaaaaaa88888888
def w160:=0xaaaaaaaaaa00aa00aaaaaaaaaa00aa00
def w161:=0xaaaaaaaaaaaa0000aaaaaaaaaaaa0000
def w162:=0xc0c0c0c0f0f0f0f0c0c0c0c0f0f0f0f0
def w163:=0xc0c0ccccc0c0ccccc0c0ccccc0c0cccc
def w164:=0xc8c8c8c8c8c8c8c8c8c8c8c8c8c8c8c8
def w165:=0xcc00cccccc00cccccc00cccccc00cccc
def w166:=0xcc00ff00cc00ff00cc00ff00cc00ff00
def w167:=0xcccc0000cccc0000cccc000000000000
def w168:=0xccccc0c0ccccc0c0ccccc0c0ccccc0c0
def w169:=0xcccccccc88888888cccccccc88888888
def w170:=0xccccccccc0c0c0c0ccccccccc0c0c0c0
def w171:=0xcccccccccc00cc00cccccccc00000000
def w172:=0xcccccccccccc0000cccccccccccc0000
def w173:=0xccccccccccccccccc0c0c0c000000000
def w174:=0xcccccccccccccccccc00cc00cc00cc00
def w175:=0xccccffff00000000ccccffff00000000
def w176:=0xccf0ccf0ccf0ccf0ccf0ccf0ccf0ccf0
def w177:=0xe0e0e0e000000000e0e0e0e000000000
def w178:=0xeeaaeeaaeeaaeeaaeeaaeeaaeeaaeeaa
def w179:=0xeecceecceecceecceecceecceecceecc
def w180:=0xeeeeaaaaeeeeaaaaeeeeaaaaeeeeaaaa
def w181:=0xeeeecccceeeecccceeeecccceeeecccc
def w182:=0xeeeeeeeeaaaaaaaaeeeeeeeeaaaaaaaa
def w183:=0xeeeeeeeecccccccceeeeeeeecccccccc
def w184:=0xf000f000f0f0f0f0f000f000f0f0f0f0
def w185:=0xf000f000ff00ff00f000f000ff00ff00
def w186:=0xf0ccf0ccf0ccf0ccf0ccf0ccf0ccf0cc
def w187:=0xf0f00000ffff0000f0f00000ffff0000
def w188:=0xf0f0f000f0f0f000f0f0f000f0f0f000
def w189:=0xf0f0f0f0000000000000000000000000
def w190:=0xf0f0f0f0f0f0f0f0c0c0c0c000000000
def w191:=0xfafa0000fafa0000fafa0000fafa0000
def w192:=0xfafaf0f0fafaf0f0fafaf0f0fafaf0f0
def w193:=0xfcccfccc00000000fcccfccc00000000
def w194:=0xfcccfcccfcccfccc0000000000000000
def w195:=0xfcfcf0f0fcfcf0f0fcfcf0f0fcfcf0f0
def w196:=0xfcfcfcfc000000000000000000000000
def w197:=0xfcfcfcfc00000000cccccccc00000000
def w198:=0xfcfcfcfccccccccc0000000000000000
def w199:=0xfcfcfcfcccccccccfcfcfcfccccccccc
def w200:=0xfcfcfcfcf0f0f0f0cccccccc00000000
def w201:=0xfcfcfcfcf0f0f0f0f0f0f0f0f0f0f0f0
def w202:=0xff00ff00000000000000000000000000
def w203:=0xff00ff00cc00cc00ff00ff0000000000
def w204:=0xff0fff0fff00ff00ff0fff0fff00ff00
def w205:=0xff33ff00ff33ff00ff33ff00ff33ff00
def w206:=0xffcc0000ffcc0000ffcc0000ffcc0000
def w207:=0xffccff00ffccff00ffccff00ffccff00
def w208:=0xffccffcc000000000000000000000000
def w209:=0xffccffcc00000000cccccccc00000000
def w210:=0xffccffcccccccccc0000000000000000
def w211:=0xffccffccccccccccff00ff0000000000
def w212:=0xffccffccff00ff00ff00ff00ff00ff00
def w213:=0xffccffccffccffcc0000000000000000
def w214:=0xffccffccffccffcccccccccccccccccc
def w215:=0xfff0000000000000fff0000000000000
def w216:=0xfff00000fff000000000000000000000
def w217:=0xfff0fff0000000000000000000000000
def w218:=0xfff0fff0f0f0f0f0f0f0f0f0f0f0f0f0
def w219:=0xfff0fff0ff00ff00ff00ff00ff00ff00
def w220:=0xffff0000ffff0000ffff0000cccc0000
def w221:=0xffffcc00ffffcc00ffffcc00ffffcc00
def w222:=0xffffff0000000000ffffff0000000000
def w223:=0xffffff00ff00ff00ffffff00ff00ff00
def w224:=0xffffff00ffff0000ffffff00ffff0000
def w225:=0xffffffff00000000c0c0c0c000000000
def w226:=0xffffffff00000000cc00cc0000000000
def w227:=0xffffffff00000000f000f00000000000
def w228:=0xffffffff00000000ff00ff0000000000
def w229:=0xffffffffaaaa0000ffffffffaaaa0000
def w230:=0xffffffffc0c0c0c00000000000000000
def w231:=0xffffffffc0c0c0c0ffffffffc0c0c0c0
def w232:=0xffffffffcc00cc000000000000000000
def w233:=0xfffffffff000f0000000000000000000
def w234:=0xfffffffff000f000fffffffff000f000
def w235:=0xfffffffff0f0f0f00000000000000000
def w236:=0xfffffffff0f0f0f0f0f0f0f0f0f0f0f0
def w237:=0xffffffffff000000ffffffffff000000
def w238:=0xffffffffff00ff00ff00ff00ff00ff00
def w239:=0xffffffffff00ff00ffffffff00000000
def w240:=0xffffffffffff0000ffffffffffff0000
def w241:=0xffffffffffffffffc0c0c0c0c0c0c0c0
def w242:=0xffffffffffffffffcc00cc00cc00cc00
def w243:=0xfffffffffffffffff000f000f000f000
def w244:=0xfffffffffffffffff0f0f0f000000000
def w245:=0xffffffffffffffffffffffffcccccccc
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
set_option maxHeartbeats 0 in theorem s1_C3x0 : K true s1_T s1_t 2 s1_D2 s1_G3x0 = true := rfl
theorem s1_I3 : LevelNT true s1_T 3 s1_D3 := (LL s1_B s1_W s1_I2 s1_C3x0)
theorem s1_L : LowN true s1_R s1_T 4 := lowSearchT s1_B s1_I3 63 (rfl)
def s2_T : Nat := 0xfeeafeeafeeafeeafeeafeeafeeafeea
def s2_R : List Nat := [0,1,2,3]
def s2_E : List (Nat × Nat × Nat) := [(0,0,1),(1,4,6),(2,2,6),(3,2,10)]
theorem s2_B : baseOK s2_T s2_R s2_E = true := rfl
def s2_Z : List SliceD := [(0x55555555555555555555555555555555,4,[1,2,3])]
theorem s2_Y : ∀ s ∈ s2_Z, SliceN true s2_R s2_T s := by
  unfold s2_Z
  simp only [List.forall_mem_cons]
  exact ⟨mkSlice (w:=0) s2_B s1_B s1_L rfl,by simp⟩
def s2_C : RTree (Nat × List (Nat × Nat × Nat)) := (RL (0,[]))
def s2_t : Tabs := (1,0,s2_C.map (mkCut true s2_Z),RE,RE)
theorem s2_W : TabsP true s2_R s2_T s2_t := ⟨cutsGoodT s2_Y (rfl),RTree.allB_ok (rfl),RTree.allB_ok (rfl)⟩
noncomputable def s2_D3 : BTree StP := BL []
theorem s2_I3 : LevelNT true s2_T 3 s2_D3 := levelEmpty
noncomputable def s2_G4x0:=[([w0,w1,w2,w4],[1])]
noncomputable def s2_D4:=(BL s2_G4x0)
set_option maxHeartbeats 0 in theorem s2_C4x0 : K true s2_T s2_t 3 s2_D3 s2_G4x0 = true := rfl
theorem s2_I4 : LevelNT true s2_T 4 s2_D4 := (LL s2_B s2_W s2_I3 s2_C4x0)
theorem s2_L : LowN true s2_R s2_T 5 := lowSearchT s2_B s2_I4 5 (rfl)
def s3_T : Nat := 0xe888e888e888e888e888e888e888e888
def s3_R : List Nat := [0,1,2,3]
def s3_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,9,13),(3,5,13)]
theorem s3_B : baseOK s3_T s3_R s3_E = true := rfl
def s3_Z : List SliceD := [(0xf0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0,4,[0,1,3])]
theorem s3_Y : ∀ s ∈ s3_Z, SliceN true s3_R s3_T s := by
  unfold s3_Z
  simp only [List.forall_mem_cons]
  exact ⟨mkSlice (w:=4) s3_B s1_B s1_L rfl,by simp⟩
def s3_C : RTree (Nat × List (Nat × Nat × Nat)) := (RL (0,[]))
def s3_t : Tabs := (1,0,s3_C.map (mkCut true s3_Z),RE,RE)
theorem s3_W : TabsP true s3_R s3_T s3_t := ⟨cutsGoodT s3_Y (rfl),RTree.allB_ok (rfl),RTree.allB_ok (rfl)⟩
noncomputable def s3_D3 : BTree StP := BL []
theorem s3_I3 : LevelNT true s3_T 3 s3_D3 := levelEmpty
noncomputable def s3_G4x0:=[([w0,w1,w2,w4],[1])]
noncomputable def s3_D4:=(BL s3_G4x0)
set_option maxHeartbeats 0 in theorem s3_C4x0 : K true s3_T s3_t 3 s3_D3 s3_G4x0 = true := rfl
theorem s3_I4 : LevelNT true s3_T 4 s3_D4 := (LL s3_B s3_W s3_I3 s3_C4x0)
theorem s3_L : LowN true s3_R s3_T 5 := lowSearchT s3_B s3_I4 5 (rfl)
def s4_T : Nat := 0xeee8eee8eee8eee8eee8eee8eee8eee8
def s4_R : List Nat := [0,1,2,3]
def s4_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,1,5),(3,1,9)]
theorem s4_B : baseOK s4_T s4_R s4_E = true := rfl
def s4_Z : List SliceD := [(0xf0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f,4,[0,1,3])]
theorem s4_Y : ∀ s ∈ s4_Z, SliceN true s4_R s4_T s := by
  unfold s4_Z
  simp only [List.forall_mem_cons]
  exact ⟨mkSlice (w:=0) s4_B s1_B s1_L rfl,by simp⟩
def s4_C : RTree (Nat × List (Nat × Nat × Nat)) := (RL (0,[]))
def s4_t : Tabs := (1,0,s4_C.map (mkCut true s4_Z),RE,RE)
theorem s4_W : TabsP true s4_R s4_T s4_t := ⟨cutsGoodT s4_Y (rfl),RTree.allB_ok (rfl),RTree.allB_ok (rfl)⟩
noncomputable def s4_D3 : BTree StP := BL []
theorem s4_I3 : LevelNT true s4_T 3 s4_D3 := levelEmpty
noncomputable def s4_G4x0:=[([w0,w1,w2,w4],[1])]
noncomputable def s4_D4:=(BL s4_G4x0)
set_option maxHeartbeats 0 in theorem s4_C4x0 : K true s4_T s4_t 3 s4_D3 s4_G4x0 = true := rfl
theorem s4_I4 : LevelNT true s4_T 4 s4_D4 := (LL s4_B s4_W s4_I3 s4_C4x0)
theorem s4_L : LowN true s4_R s4_T 5 := lowSearchT s4_B s4_I4 5 (rfl)
def s5_T : Nat := 0xeee8eac0eee8eac0eee8eac0eee8eac0
def s5_R : List Nat := [0,1,2,3,4]
def s5_E : List (Nat × Nat × Nat) := [(0,8,9),(1,4,6),(2,2,6),(3,1,9),(4,3,19)]
theorem s5_B : baseOK s5_T s5_R s5_E = true := rfl
def s5_Z : List SliceD := [(0xaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa,5,[3,1,2,4]),(0xcccccccccccccccccccccccccccccccc,5,[2,0,3,4]),(0xf0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f,5,[0,3,1,4]),(0xc0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c,4,[0,3,4]),(0xff00ff00ff00ff00ff00ff00ff00ff,5,[1,2,0,4]),(0xaa00aa00aa00aa00aa00aa00aa00aa,4,[1,2,4]),(0xffff0000ffff0000ffff0000ffff0000,5,[0,1,2,3]),(0xf0f00000f0f00000f0f00000f0f0000,4,[0,1,3]),(0xff000000ff000000ff000000ff0000,4,[0,1,2])]
theorem s5_Y : ∀ s ∈ s5_Z, SliceN true s5_R s5_T s := by
  unfold s5_Z
  simp only [List.forall_mem_cons]
  exact ⟨mkSlice (w:=1) s5_B s2_B s2_L rfl,mkSlice (w:=2) s5_B s2_B s2_L rfl,mkSlice (w:=0) s5_B s3_B s3_L rfl,mkSlice (w:=2) s5_B s1_B s1_L rfl,mkSlice (w:=0) s5_B s3_B s3_L rfl,mkSlice (w:=1) s5_B s1_B s1_L rfl,mkSlice (w:=16) s5_B s4_B s4_L rfl,mkSlice (w:=16) s5_B s1_B s1_L rfl,mkSlice (w:=16) s5_B s1_B s1_L rfl,by simp⟩
def s5_C : RTree (Nat × List (Nat × Nat × Nat)) := (RN (RN (RN (RN (RL (5,[])) (RL (2,[]))) (RL (1,[]))) (RN (RL (3,[])) (RL (4,[])))) (RN (RN (RL (7,[])) (RL (8,[]))) (RN (RL (0,[])) (RL (6,[])))))
def s5_t : Tabs := (9,29,s5_C.map (mkCut true s5_Z),(RN (RN (RN (RN (RN (RL (9,8)) (RL (19,18))) (RN (RL (19,17)) (RL (13,12)))) (RN (RN (RL (9,1)) (RL (19,1))) (RN (RL (6,5)) (RL (14,10))))) (RN (RN (RN (RL (21,5)) (RL (13,5))) (RN (RL (11,3)) (RL (14,12)))) (RN (RN (RL (21,17)) (RL (7,5))) (RL (7,3))))) (RN (RN (RN (RN (RL (6,4)) (RL (25,17))) (RN (RL (19,3)) (RL (6,18)))) (RN (RN (RL (6,2)) (RL (11,10))) (RL (9,17)))) (RN (RN (RN (RL (9,5)) (RL (6,20))) (RN (RL (26,18)) (RL (22,18)))) (RN (RN (RL (21,20)) (RL (22,20))) (RL (26,10)))))),RE)
theorem s5_W : TabsP true s5_R s5_T s5_t := ⟨cutsGoodT s5_Y (rfl),RTree.allB_ok (rfl),RTree.allB_ok (rfl)⟩
noncomputable def s5_D3 : BTree StP := BL []
theorem s5_I3 : LevelNT true s5_T 3 s5_D3 := levelEmpty
noncomputable def s5_G4x0:=[([w0,w1,w106,w4,w3],[2,1,6,8,11,7,3,13,5,20,4,14]),([w0,w1,w2,w110,w3],[2,1,15,8,5,7,3,13,20,4,36])]
noncomputable def s5_D4:=(BL s5_G4x0)
set_option maxHeartbeats 0 in theorem s5_C4x0 : K true s5_T s5_t 3 s5_D3 s5_G4x0 = true := rfl
theorem s5_I4 : LevelNT true s5_T 4 s5_D4 := (LL s5_B s5_W s5_I3 s5_C4x0)
noncomputable def s5_G5x0:=[([w156,w0,w1,w2,w4,w3],[7,18,6,2,1,8,11,3,13,10,21,4,34,33]),([w19,w0,w15,w1,w2,w4],[5,15,3,1,12,16,2,31,14,13,6,26,4,33,34]),([w93,w0,w1,w2,w4,w3],[6,5,2,1,8,7,3,17,9,10,13,11,20,4,14,38,36,0]),([w153,w0,w1,w2,w4,w3],[6,11,7,1,3,5,22,8,2,9,21,4,14,37,33]),([w144,w0,w1,w2,w4,w3],[15,5,12,2,16,3,6,23,1,7,4])]
noncomputable def s5_D5:=(BL s5_G5x0)
set_option maxHeartbeats 0 in theorem s5_C5x0 : K true s5_T s5_t 4 s5_D4 s5_G5x0 = true := rfl
theorem s5_I5 : LevelNT true s5_T 5 s5_D5 := (LL s5_B s5_W s5_I4 s5_C5x0)
noncomputable def s5_G6x0:=[([w36,w0,w1,w2,w4,w3],[30,32,3,1,17,6,7,10,35,4,14,5]),([w138,w0,w1,w2,w4,w3],[32,19,3,30,2,31,9,5,10,25,8]),([w19,w0,w1,w2,w4,w3],[31,2,30,5,6,7,9,12,18,1,22,16,4,34,0]),([w0,w1,w2,w4,w35,w3],[32,8,3,30,31,2,1,17,19,9,10]),([w22,w0,w1,w2,w4,w3],[32,3,5,30,6,10,8,1,7,15,11,18,2,24,4,37,0]),([w0,w15,w1,w2,w4,w3],[31,1,5,17,15,12,2,28,35,23,34,3,4,33,0])]
noncomputable def s5_D6:=(BL s5_G6x0)
set_option maxHeartbeats 0 in theorem s5_C6x0 : K true s5_T s5_t 5 s5_D5 s5_G6x0 = true := rfl
theorem s5_I6 : LevelNT true s5_T 6 s5_D6 := (LL s5_B s5_W s5_I5 s5_C6x0)
noncomputable def s5_G7x0:=[([w0,w1,w2,w4,w3],[1,2,6,12,19,16,3,9,35,7,32,8,27,29,30,31,0])]
noncomputable def s5_D7:=(BL s5_G7x0)
set_option maxHeartbeats 0 in theorem s5_C7x0 : K true s5_T s5_t 6 s5_D6 s5_G7x0 = true := rfl
theorem s5_I7 : LevelNT true s5_T 7 s5_D7 := (LL s5_B s5_W s5_I6 s5_C7x0)
theorem s5_L : LowN true s5_R s5_T 8 := lowSearchT s5_B s5_I7 48 (rfl)
def s6_T : Nat := 0xeae8eae8eae8eae8eae8eae8eae8eae8
def s6_R : List Nat := [0,1,2,3]
def s6_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,1,5),(3,1,9)]
theorem s6_B : baseOK s6_T s6_R s6_E = true := rfl
def s6_Z : List SliceD := [(0xff00ff00ff00ff00ff00ff00ff00ff,4,[0,1,2])]
theorem s6_Y : ∀ s ∈ s6_Z, SliceN true s6_R s6_T s := by
  unfold s6_Z
  simp only [List.forall_mem_cons]
  exact ⟨mkSlice (w:=0) s6_B s1_B s1_L rfl,by simp⟩
def s6_C : RTree (Nat × List (Nat × Nat × Nat)) := (RL (0,[]))
def s6_t : Tabs := (1,0,s6_C.map (mkCut true s6_Z),RE,RE)
theorem s6_W : TabsP true s6_R s6_T s6_t := ⟨cutsGoodT s6_Y (rfl),RTree.allB_ok (rfl),RTree.allB_ok (rfl)⟩
noncomputable def s6_D3 : BTree StP := BL []
theorem s6_I3 : LevelNT true s6_T 3 s6_D3 := levelEmpty
noncomputable def s6_G4x0:=[([w0,w1,w2,w4],[1])]
noncomputable def s6_D4:=(BL s6_G4x0)
set_option maxHeartbeats 0 in theorem s6_C4x0 : K true s6_T s6_t 3 s6_D3 s6_G4x0 = true := rfl
theorem s6_I4 : LevelNT true s6_T 4 s6_D4 := (LL s6_B s6_W s6_I3 s6_C4x0)
theorem s6_L : LowN true s6_R s6_T 5 := lowSearchT s6_B s6_I4 5 (rfl)
def s7_T : Nat := 0xe8a8e8a8e8a8e8a8e8a8e8a8e8a8e8a8
def s7_R : List Nat := [0,1,2,3]
def s7_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,1,5),(3,6,14)]
theorem s7_B : baseOK s7_T s7_R s7_E = true := rfl
def s7_Z : List SliceD := [(0xff00ff00ff00ff00ff00ff00ff00ff00,4,[0,1,2])]
theorem s7_Y : ∀ s ∈ s7_Z, SliceN true s7_R s7_T s := by
  unfold s7_Z
  simp only [List.forall_mem_cons]
  exact ⟨mkSlice (w:=8) s7_B s1_B s1_L rfl,by simp⟩
def s7_C : RTree (Nat × List (Nat × Nat × Nat)) := (RL (0,[]))
def s7_t : Tabs := (1,0,s7_C.map (mkCut true s7_Z),RE,RE)
theorem s7_W : TabsP true s7_R s7_T s7_t := ⟨cutsGoodT s7_Y (rfl),RTree.allB_ok (rfl),RTree.allB_ok (rfl)⟩
noncomputable def s7_D3 : BTree StP := BL []
theorem s7_I3 : LevelNT true s7_T 3 s7_D3 := levelEmpty
noncomputable def s7_G4x0:=[([w0,w1,w2,w4],[1])]
noncomputable def s7_D4:=(BL s7_G4x0)
set_option maxHeartbeats 0 in theorem s7_C4x0 : K true s7_T s7_t 3 s7_D3 s7_G4x0 = true := rfl
theorem s7_I4 : LevelNT true s7_T 4 s7_D4 := (LL s7_B s7_W s7_I3 s7_C4x0)
theorem s7_L : LowN true s7_R s7_T 5 := lowSearchT s7_B s7_I4 5 (rfl)
def s8_T : Nat := 0xe8a8e888e8a8e888e8a8e888e8a8e888
def s8_R : List Nat := [0,1,2,3,4]
def s8_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,9,13),(3,5,13),(4,5,21)]
theorem s8_B : baseOK s8_T s8_R s8_E = true := rfl
def s8_Z : List SliceD := [(0xf0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0,5,[0,1,3,4]),(0xff000000ff000000ff000000ff00,4,[0,1,2]),(0xffff0000ffff0000ffff0000ffff0000,5,[0,1,2,3])]
theorem s8_Y : ∀ s ∈ s8_Z, SliceN true s8_R s8_T s := by
  unfold s8_Z
  simp only [List.forall_mem_cons]
  exact ⟨mkSlice (w:=4) s8_B s6_B s6_L rfl,mkSlice (w:=8) s8_B s1_B s1_L rfl,mkSlice (w:=16) s8_B s7_B s7_L rfl,by simp⟩
def s8_C : RTree (Nat × List (Nat × Nat × Nat)) := (RN (RN (RL (1,[])) (RL (0,[]))) (RL (2,[])))
def s8_t : Tabs := (3,18,s8_C.map (mkCut true s8_Z),(RN (RN (RN (RN (RN (RL (3,2)) (RL (3,0))) (RL (14,22))) (RN (RL (14,12)) (RL (19,17)))) (RN (RN (RL (21,17)) (RL (13,12))) (RN (RL (14,10)) (RL (21,20))))) (RN (RN (RN (RN (RL (3,1)) (RL (7,17))) (RL (13,9))) (RN (RL (14,6)) (RL (21,22)))) (RN (RN (RL (13,5)) (RL (19,18))) (RN (RL (21,5)) (RL (14,28)))))),RE)
theorem s8_W : TabsP true s8_R s8_T s8_t := ⟨cutsGoodT s8_Y (rfl),RTree.allB_ok (rfl),RTree.allB_ok (rfl)⟩
noncomputable def s8_D3 : BTree StP := BL []
theorem s8_I3 : LevelNT true s8_T 3 s8_D3 := levelEmpty
noncomputable def s8_G4x0:=[([w0,w1,w23,w4,w3],[1,2,10,4,8,6,7,3,14,12,13,9]),([w0,w1,w44,w2,w3],[1,2,4,10,3,7,12,6,13,14,20]),([w155,w0,w1,w2,w3],[1,2,3,8,11,5,10,9,12,13,19]),([w154,w0,w1,w4,w3],[1,2,3,4,8,11,5,10,12,18,9])]
noncomputable def s8_D4:=(BL s8_G4x0)
set_option maxHeartbeats 0 in theorem s8_C4x0 : K true s8_T s8_t 3 s8_D3 s8_G4x0 = true := rfl
theorem s8_I4 : LevelNT true s8_T 4 s8_D4 := (LL s8_B s8_W s8_I3 s8_C4x0)
noncomputable def s8_G5x0:=[([w22,w0,w1,w2,w4,w3],[10,4,8,5,11,7,6,3,1,2,14,15,16,9,19,21,20,0]),([w0,w1,w33,w2,w4,w3],[10,4,8,1,2,7,6,3,14,11,12,5,13,9,19,21,20,0]),([w143,w0,w1,w2,w4,w3],[7,3,6,8,4,5,1,11,2,17,12,16,9,19,20]),([w152,w0,w1,w2,w4,w3],[10,4,8,7,6,11,2,3,1,5,17,15,13,9,19,20])]
noncomputable def s8_D5:=(BL s8_G5x0)
set_option maxHeartbeats 0 in theorem s8_C5x0 : K true s8_T s8_t 4 s8_D4 s8_G5x0 = true := rfl
theorem s8_I5 : LevelNT true s8_T 5 s8_D5 := (LL s8_B s8_W s8_I4 s8_C5x0)
noncomputable def s8_G6x0:=[([w0,w1,w2,w4,w3],[19,3,1,2,21,6,20,11,5,7,4,0])]
noncomputable def s8_D6:=(BL s8_G6x0)
set_option maxHeartbeats 0 in theorem s8_C6x0 : K true s8_T s8_t 5 s8_D5 s8_G6x0 = true := rfl
theorem s8_I6 : LevelNT true s8_T 6 s8_D6 := (LL s8_B s8_W s8_I5 s8_C6x0)
theorem s8_L : LowN true s8_R s8_T 7 := lowSearchT s8_B s8_I6 48 (rfl)
def s9_T : Nat := 0xe8e8e888e8e8e888e8e8e888e8e8e888
def s9_R : List Nat := [0,1,2,3,4]
def s9_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,9,13),(3,5,13),(4,5,21)]
theorem s9_B : baseOK s9_T s9_R s9_E = true := rfl
def s9_Z : List SliceD := [(0xffff0000ffff0000ffff0000ffff,5,[0,1,2,3])]
theorem s9_Y : ∀ s ∈ s9_Z, SliceN true s9_R s9_T s := by
  unfold s9_Z
  simp only [List.forall_mem_cons]
  exact ⟨mkSlice (w:=0) s9_B s3_B s3_L rfl,by simp⟩
def s9_C : RTree (Nat × List (Nat × Nat × Nat)) := (RL (0,[]))
def s9_t : Tabs := (1,0,s9_C.map (mkCut true s9_Z),RE,RE)
theorem s9_W : TabsP true s9_R s9_T s9_t := ⟨cutsGoodT s9_Y (rfl),RTree.allB_ok (rfl),RTree.allB_ok (rfl)⟩
noncomputable def s9_D4 : BTree StP := BL []
theorem s9_I4 : LevelNT true s9_T 4 s9_D4 := levelEmpty
noncomputable def s9_G5x0:=[([w0,w1,w2,w4,w3],[1])]
noncomputable def s9_D5:=(BL s9_G5x0)
set_option maxHeartbeats 0 in theorem s9_C5x0 : K true s9_T s9_t 4 s9_D4 s9_G5x0 = true := rfl
theorem s9_I5 : LevelNT true s9_T 5 s9_D5 := (LL s9_B s9_W s9_I4 s9_C5x0)
theorem s9_L : LowN true s9_R s9_T 6 := lowSearchT s9_B s9_I5 48 (rfl)
def s10_T : Nat := 0xe888a000e888a000e888a000e888a000
def s10_R : List Nat := [0,1,2,3,4]
def s10_E : List (Nat × Nat × Nat) := [(0,12,13),(1,17,19),(2,9,13),(3,5,13),(4,3,19)]
theorem s10_B : baseOK s10_T s10_R s10_E = true := rfl
def s10_Z : List SliceD := [(0xcccccccccccccccccccccccccccccccc,5,[0,4,2,3])]
theorem s10_Y : ∀ s ∈ s10_Z, SliceN true s10_R s10_T s := by
  unfold s10_Z
  simp only [List.forall_mem_cons]
  exact ⟨mkSlice (w:=2) s10_B s3_B s3_L rfl,by simp⟩
def s10_C : RTree (Nat × List (Nat × Nat × Nat)) := (RL (0,[]))
def s10_t : Tabs := (1,0,s10_C.map (mkCut true s10_Z),RE,RE)
theorem s10_W : TabsP true s10_R s10_T s10_t := ⟨cutsGoodT s10_Y (rfl),RTree.allB_ok (rfl),RTree.allB_ok (rfl)⟩
noncomputable def s10_D4 : BTree StP := BL []
theorem s10_I4 : LevelNT true s10_T 4 s10_D4 := levelEmpty
noncomputable def s10_G5x0:=[([w0,w1,w2,w4,w3],[1])]
noncomputable def s10_D5:=(BL s10_G5x0)
set_option maxHeartbeats 0 in theorem s10_C5x0 : K true s10_T s10_t 4 s10_D4 s10_G5x0 = true := rfl
theorem s10_I5 : LevelNT true s10_T 5 s10_D5 := (LL s10_B s10_W s10_I4 s10_C5x0)
theorem s10_L : LowN true s10_R s10_T 6 := lowSearchT s10_B s10_I5 48 (rfl)
def s11_T : Nat := 0xeae8eac0eae8eac0eae8eac0eae8eac0
def s11_R : List Nat := [0,1,2,3,4]
def s11_E : List (Nat × Nat × Nat) := [(0,8,9),(1,4,6),(2,2,6),(3,1,9),(4,3,19)]
theorem s11_B : baseOK s11_T s11_R s11_E = true := rfl
def s11_Z : List SliceD := [(0xffff0000ffff0000ffff0000ffff0000,5,[0,1,2,3])]
theorem s11_Y : ∀ s ∈ s11_Z, SliceN true s11_R s11_T s := by
  unfold s11_Z
  simp only [List.forall_mem_cons]
  exact ⟨mkSlice (w:=16) s11_B s6_B s6_L rfl,by simp⟩
def s11_C : RTree (Nat × List (Nat × Nat × Nat)) := (RL (0,[]))
def s11_t : Tabs := (1,0,s11_C.map (mkCut true s11_Z),RE,RE)
theorem s11_W : TabsP true s11_R s11_T s11_t := ⟨cutsGoodT s11_Y (rfl),RTree.allB_ok (rfl),RTree.allB_ok (rfl)⟩
noncomputable def s11_D4 : BTree StP := BL []
theorem s11_I4 : LevelNT true s11_T 4 s11_D4 := levelEmpty
noncomputable def s11_G5x0:=[([w0,w1,w2,w4,w3],[1])]
noncomputable def s11_D5:=(BL s11_G5x0)
set_option maxHeartbeats 0 in theorem s11_C5x0 : K true s11_T s11_t 4 s11_D4 s11_G5x0 = true := rfl
theorem s11_I5 : LevelNT true s11_T 5 s11_D5 := (LL s11_B s11_W s11_I4 s11_C5x0)
theorem s11_L : LowN true s11_R s11_T 6 := lowSearchT s11_B s11_I5 48 (rfl)
def s12_T : Nat := 0xe8a8e888e8a0c000e8a8e888e8a0c000
def s12_R : List Nat := [0,1,2,3,4,5]
def s12_E : List (Nat × Nat × Nat) := [(0,20,21),(1,12,14),(2,10,14),(3,6,14),(4,5,21),(5,3,35)]
theorem s12_B : baseOK s12_T s12_R s12_E = true := rfl
def s12_Z : List SliceD := [(0xaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa,8,[1,2,4,5,3]),(0xffff0000ffff0000ffff0000ffff0000,7,[0,2,1,3,5]),(0xffffffff00000000ffffffff00000000,7,[0,1,2,3,4]),(0xf0f00000f0f00000f0f00000f0f0,5,[1,3,0,5]),(0xff00000000000000ff0000000000,4,[0,1,2]),(0xff00000000000000ff000000,4,[0,1,2]),(0xff00ff0000000000ff00ff00,5,[1,2,0,4]),(0xff000000ff000000ff000000ff00,5,[1,2,0,5]),(0x88888888888888888888888888888888,5,[5,2,3,4]),(0xff00ff00ff00ff00ff00ff00ff00ff00,6,[1,2,0,4,5]),(0xcccccccc00000000cccccccc,5,[2,3,0,4]),(0xffff000000000000ffff00000000,5,[0,1,2,3]),(0xffff000000000000ffff0000,5,[0,2,1,3]),(0xffff000000000000ffff000000000000,5,[0,1,2,3]),(0xffff0000ffff0000ffff0000ffff,6,[1,0,2,3,5]),(0xcccccccccccccccccccccccccccccccc,6,[0,2,3,5,4]),(0xf0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0,6,[0,1,3,4,5])]
theorem s12_Y : ∀ s ∈ s12_Z, SliceN true s12_R s12_T s := by
  unfold s12_Z
  simp only [List.forall_mem_cons]
  exact ⟨mkSlice (w:=1) s12_B s5_B s5_L rfl,mkSlice (w:=16) s12_B s8_B s8_L rfl,mkSlice (w:=32) s12_B s8_B s8_L rfl,mkSlice (w:=4) s12_B s3_B s3_L rfl,mkSlice (w:=40) s12_B s1_B s1_L rfl,mkSlice (w:=24) s12_B s1_B s1_L rfl,mkSlice (w:=8) s12_B s3_B s3_L rfl,mkSlice (w:=8) s12_B s3_B s3_L rfl,mkSlice (w:=3) s12_B s2_B s2_L rfl,mkSlice (w:=8) s12_B s9_B s9_L rfl,mkSlice (w:=2) s12_B s3_B s3_L rfl,mkSlice (w:=32) s12_B s3_B s3_L rfl,mkSlice (w:=16) s12_B s3_B s3_L rfl,mkSlice (w:=48) s12_B s7_B s7_L rfl,mkSlice (w:=0) s12_B s10_B s10_L rfl,mkSlice (w:=2) s12_B s11_B s11_L rfl,mkSlice (w:=4) s12_B s11_B s11_L rfl,by simp⟩
def s12_C : RTree (Nat × List (Nat × Nat × Nat)) := (RN (RN (RN (RN (RN (RN (RN (RL (16,[])) (RL (0,[(0,0,2)]))) (RL (0,[(2,1,4)]))) (RN (RL (0,[(0,1,4),(3,5,0)])) (RL (0,[(0,3,4)])))) (RN (RN (RL (1,[])) (RL (0,[(3,1,2),(3,5,0)]))) (RN (RL (0,[(0,0,4)])) (RL (0,[(0,0,1),(0,4,5),(2,2,6)]))))) (RN (RN (RN (RN (RL (10,[])) (RL (0,[(2,0,1),(2,4,5)]))) (RL (2,[(3,2,3)]))) (RN (RL (2,[(0,2,3)])) (RL (1,[(2,1,2),(2,3,5)])))) (RN (RN (RL (0,[(0,0,4),(0,5,1)])) (RL (0,[(0,2,4)]))) (RN (RL (1,[(0,1,3)])) (RL (0,[(2,0,4)])))))) (RN (RN (RN (RN (RN (RL (3,[])) (RL (0,[(0,0,3),(3,5,1)]))) (RL (0,[(3,1,4)]))) (RN (RL (0,[(0,0,4),(3,5,1)])) (RL (0,[(2,3,4),(3,5,1)])))) (RN (RN (RL (11,[])) (RL (0,[(1,1,4),(0,2,5)]))) (RN (RL (4,[])) (RL (0,[(2,0,1)]))))) (RN (RN (RN (RN (RL (7,[])) (RL (0,[(1,1,4),(0,5,0)]))) (RL (0,[(0,1,2),(3,5,0)]))) (RN (RL (0,[(0,0,1)])) (RL (0,[(0,0,1),(0,4,5),(1,3,6)])))) (RN (RN (RL (0,[])) (RL (0,[(2,2,4)]))) (RN (RL (2,[(0,1,2)])) (RL (0,[(0,1,4),(2,0,4)]))))))) (RN (RN (RN (RN (RN (RN (RL (9,[])) (RL (0,[(0,0,3)]))) (RL (0,[(2,1,4),(3,5,0)]))) (RN (RL (0,[(0,0,1),(3,5,4)])) (RL (0,[(2,3,4)])))) (RN (RN (RL (12,[])) (RL (0,[(0,1,3)]))) (RN (RL (1,[(0,1,2)])) (RL (0,[(0,0,1),(0,4,5),(1,2,6)]))))) (RN (RN (RN (RN (RL (15,[])) (RL (0,[(1,1,4)]))) (RL (0,[(0,1,2)]))) (RN (RL (1,[(0,2,3)])) (RL (0,[(0,0,1),(0,4,5),(2,3,6)])))) (RN (RN (RL (14,[])) (RL (0,[(2,1,4),(0,5,0)]))) (RN (RL (2,[(0,1,3)])) (RL (1,[(2,1,2)])))))) (RN (RN (RN (RN (RN (RL (6,[])) (RL (2,[(2,1,2),(2,3,5)]))) (RL (0,[(3,1,4),(3,5,0)]))) (RN (RL (0,[(0,1,4),(0,0,4)])) (RL (0,[(2,0,4),(3,5,1)])))) (RN (RN (RL (2,[])) (RL (0,[(3,1,3),(1,4,5)]))) (RN (RL (5,[])) (RL (0,[(0,0,4),(2,1,4)]))))) (RN (RN (RN (RL (8,[])) (RL (0,[(3,1,2)]))) (RN (RL (0,[(0,1,4)])) (RL (2,[(2,1,2)])))) (RN (RN (RL (13,[])) (RL (0,[(2,2,4),(3,5,0)]))) (RN (RL (0,[(3,1,3)])) (RL (1,[(3,2,3)]))))))))
def s12_t : Tabs := (71,58,s12_C.map (mkCut true s12_Z),(RN (RN (RN (RN (RN (RN (RL (21,20)) (RL (21,25))) (RN (RL (45,41)) (RL (51,49)))) (RN (RN (RL (21,5)) (RL (14,44))) (RN (RL (35,11)) (RL (30,26))))) (RN (RN (RN (RL (35,19)) (RL (14,2))) (RN (RL (39,37)) (RL (43,41)))) (RN (RN (RL (45,37)) (RL (30,22))) (RL (14,8))))) (RN (RN (RN (RN (RL (35,34)) (RL (14,26))) (RN (RL (23,22)) (RL (30,28)))) (RN (RN (RL (27,26)) (RL (14,28))) (RL (43,11)))) (RN (RN (RN (RL (27,11)) (RL (14,22))) (RN (RL (35,7)) (RL (35,22)))) (RN (RN (RL (14,12)) (RL (51,50))) (RL (51,19)))))) (RN (RN (RN (RN (RN (RL (21,17)) (RL (14,11))) (RN (RL (21,19)) (RL (53,49)))) (RN (RN (RL (27,25)) (RL (14,42))) (RN (RL (23,7)) (RL (35,26))))) (RN (RN (RN (RL (27,19)) (RL (14,38))) (RN (RL (29,13)) (RL (46,44)))) (RN (RN (RL (14,10)) (RL (46,38))) (RL (53,37))))) (RN (RN (RN (RN (RL (35,3)) (RL (14,4))) (RN (RL (23,19)) (RL (45,44)))) (RN (RN (RL (45,13)) (RL (14,7))) (RL (39,7)))) (RN (RN (RN (RL (35,33)) (RL (14,13))) (RN (RL (29,28)) (RL (29,25)))) (RN (RN (RL (14,6)) (RL (46,42))) (RL (35,41))))))),RE)
theorem s12_W : TabsP true s12_R s12_T s12_t := ⟨cutsGoodT s12_Y (rfl),RTree.allB_ok (rfl),RTree.allB_ok (rfl)⟩
noncomputable def s12_D3 : BTree StP := BL []
theorem s12_I3 : LevelNT true s12_T 3 s12_D3 := levelEmpty
noncomputable def s12_G4x0:=[([w90,w91,w1,w2,w4],[1,3,34,11,40,8,6,5,55,58,2])]
noncomputable def s12_D4:=(BL s12_G4x0)
set_option maxHeartbeats 0 in theorem s12_C4x0 : K true s12_T s12_t 3 s12_D3 s12_G4x0 = true := rfl
theorem s12_I4 : LevelNT true s12_T 4 s12_D4 := (LL s12_B s12_W s12_I3 s12_C4x0)
noncomputable def s12_G5x0:=[([w66,w67,w0,w1,w2,w4],[3,15,14,16,1,4,2,6,10,8,5,69,67]),([w91,w14,w1,w2,w4,w3],[15,2,6,9,8,14,4,16,3,23,25,5,1,10,0]),([w131,w14,w1,w2,w4,w3],[15,14,2,16,10,6,9,1,4,5,3,47,8]),([w90,w14,w1,w2,w4,w5],[15,14,16,4,2,10,6,8,1,9,5,3,23,25,0]),([w132,w14,w1,w2,w4,w5],[15,8,2,4,6,9,11,7,1,3,5,47,14,23,25]),([w14,w66,w1,w2,w4,w5],[3,15,14,16,1,9,4,2,6,8,10,5,23,25]),([w150,w0,w1,w4,w3,w5],[3,2,8,11,7,29,4,9,12,15,13,5,60,72]),([w14,w1,w2,w4,w3,w124],[1,2,10,13,3,6,8,7,4,11,18,9,23,5]),([w14,w1,w2,w4,w119,w5],[1,2,10,13,3,6,8,7,4,11,18,14,23,5]),([w149,w0,w2,w4,w3,w5],[1,10,6,3,29,4,9,7,18,16,11,2,23,25,5,70]),([w14,w67,w1,w2,w4,w3],[1,15,4,2,6,3,9,8,16,23,25,5,10,14]),([w151,w0,w1,w2,w3,w5],[1,10,2,6,3,9,8,12,7,4,19,18,5,59])]
noncomputable def s12_D5:=(BL s12_G5x0)
set_option maxHeartbeats 0 in theorem s12_C5x0 : K true s12_T s12_t 4 s12_D4 s12_G5x0 = true := rfl
theorem s12_I5 : LevelNT true s12_T 5 s12_D5 := (LL s12_B s12_W s12_I4 s12_C5x0)
noncomputable def s12_G6x0:=[([w0,w9,w1,w176,w2,w3,w5],[1,17,7,14,4,22,3,62,11,38,8,13,5]),([w42,w0,w1,w74,w2,w3,w5],[11,10,9,4,1,7,14,8,13,3,6,16,2,29,25,12,5,63,60]),([w20,w48,w0,w2,w4,w3,w5],[1,4,6,13,3,9,7,12,10,21,2,11,5,66]),([w48,w0,w72,w2,w4,w3,w5],[19,6,13,7,4,9,12,3,1,10,15,2,11,5,66]),([w42,w31,w0,w1,w2,w3,w5],[11,10,21,9,28,1,7,4,6,3,13,2,14,25,5,60])]
noncomputable def s12_G6x1:=[([w31,w0,w13,w1,w2,w3,w5],[1,9,4,8,2,13,6,3,16,10,11,44,36,37,39,38,18,7,23,5,73]),([w31,w0,w1,w11,w2,w3,w5],[1,6,4,10,9,12,3,16,7,2,11,59,44,36,18,17,39,5]),([w0,w1,w74,w11,w2,w3,w5],[1,10,9,6,4,3,13,2,8,7,11,24,18,25,14,22,63,23,5,60]),([w47,w0,w71,w1,w4,w3,w5],[1,8,9,4,11,7,10,2,3,12,14,6,17,60,23,5,63]),([w21,w0,w13,w1,w4,w3,w5],[11,7,4,10,2,13,6,1,14,9,3,18,23,34,29,37,35,42,8,5,73]),([w21,w0,w1,w11,w4,w3,w5],[11,2,4,10,9,12,1,14,7,3,8,59,34,29,13,35,5]),([w31,w0,w9,w1,w2,w3,w5],[1,13,7,2,4,11,9,12,16,8,3,64,10,37,38,18,5]),([w46,w21,w0,w1,w4,w3,w5],[1,13,6,3,7,4,9,12,15,20,11,10,2,5,64]),([w67,w0,w13,w1,w2,w4,w3],[1,9,10,4,2,6,3,13,8,23,5,11,15,14,16,18,7,74,112,68,0]),([w36,w31,w0,w1,w2,w3,w5],[1,2,26,4,12,3,7,20,10,11,6,8,9,15,5,64,60])]
noncomputable def s12_G6x2:=[([w21,w0,w9,w1,w11,w3,w5],[11,4,14,9,13,1,7,12,18,3,8,2,10,6,25,35,5,59]),([w0,w13,w2,w53,w4,w3,w5],[11,9,4,10,2,6,15,1,7,3,8,40,14,16,43,41,18,33,23,25,5,0]),([w20,w0,w12,w2,w4,w3,w5],[1,10,9,6,4,15,3,13,7,12,19,64,11,29,36,43,41,5]),([w20,w0,w9,w11,w2,w3,w5],[1,7,4,15,6,3,22,12,18,24,2,8,25,17,5,64]),([w0,w1,w11,w186,w2,w3,w5],[15,1,4,10,9,3,12,6,65,44,16,39,25,2,5]),([w0,w13,w1,w2,w4,w3,w124],[1,7,2,10,13,3,6,8,4,11,41,42,38,18,9,23,5,113,69,74,68,0]),([w0,w9,w1,w11,w38,w3,w5],[1,7,4,14,3,13,9,27,8,11,2,15,6,18,12,17,35,5,65])]
noncomputable def s12_G6x3:=[([w14,w12,w1,w2,w4,w3,w5],[1,6,9,4,3,16,26,28,10,19,2,8,15,14,18,7,25,5]),([w0,w13,w1,w2,w55,w3,w5],[1,9,4,2,10,13,3,6,16,8,44,19,15,14,39,38,18,7,12,5,0])]
noncomputable def s12_G6x4:=[([w21,w0,w12,w1,w4,w3,w5],[11,2,7,12,6,14,8,1,9,4,3,59,19,29,37,35,42,10,5]),([w46,w0,w1,w75,w4,w3,w5],[1,13,6,3,9,12,7,4,2,11,10,14,5,64]),([w0,w12,w72,w2,w4,w3,w5],[1,10,6,26,4,7,3,28,13,21,19,11,64,14,5,60]),([w88,w31,w0,w1,w2,w3,w5],[1,26,28,10,2,6,7,3,4,8,19,21,20,11,25,18,5,60,0])]
noncomputable def s12_G6x5:=[([w0,w9,w11,w2,w53,w3,w5],[1,4,9,15,3,6,22,12,2,24,8,10,25,14,13,18,7,5,62]),([w0,w71,w1,w11,w4,w3,w5],[11,2,4,10,22,17,6,1,8,9,3,24,60,23,16,25,5,63]),([w66,w0,w13,w1,w2,w4,w5],[3,4,9,10,2,13,1,6,8,7,5,11,15,14,16,18,23,67,115,69,0]),([w89,w21,w0,w1,w4,w3,w5],[1,7,27,11,9,2,4,8,29,3,10,6,15,23,5,59,0]),([w49,w0,w70,w2,w4,w3,w5],[1,12,26,2,4,3,16,17,24,7,10,15,13,6,5,66,61,60]),([w20,w49,w0,w2,w4,w3,w5],[1,7,4,2,12,6,22,3,24,17,8,10,9,13,5,66])]
noncomputable def s12_G6x6:=[([w14,w9,w1,w2,w4,w3,w5],[1,2,9,4,14,11,7,12,3,27,15,6,32,13,8,5]),([w20,w0,w9,w2,w4,w3,w5],[1,8,7,2,4,9,11,12,15,3,13,66,29,6,41,17,5]),([w0,w13,w1,w38,w4,w3,w5],[1,9,4,8,13,3,12,14,2,7,17,34,11,15,16,35,42,18,32,5,0]),([w14,w1,w2,w4,w3,w5],[1,15,14,16,9,4,2,3,8,6,12,7,13,30,10,11,17,31,0]),([w14,w13,w1,w2,w4,w3,w5],[9,4,1,2,10,13,3,6,8,11,15,14,16,18,7,23,5,73,0]),([w20,w0,w13,w2,w4,w3,w5],[1,9,4,2,10,13,3,6,15,8,18,40,11,29,36,43,41,7,23,5,73]),([w0,w13,w1,w2,w4,w119,w5],[1,4,2,10,13,3,6,8,7,11,43,35,39,18,9,23,5,116,72,74,68,0]),([w0,w9,w1,w2,w76,w3,w5],[1,2,4,13,7,22,11,12,6,3,8,24,15,25,18,60,5,59]),([w36,w0,w1,w2,w76,w3,w5],[1,2,4,7,3,12,22,15,6,24,8,16,29,10,5,61,66,60]),([w0,w70,w9,w2,w4,w3,w5],[1,8,26,27,2,7,11,4,3,17,10,60,16,5,59]),([w14,w1,w11,w2,w4,w3,w5],[15,1,9,8,4,12,7,24,3,22,14,16,33,6,2,5]),([w20,w92,w0,w2,w4,w3,w5],[1,9,12,4,10,6,3,24,22,29,8,2,18,17,13,5,0])]
noncomputable def s12_G6x7:=[([w0,w12,w1,w75,w4,w3,w5],[1,2,6,9,4,19,26,12,20,3,8,11,15,64,23,10,7,5,60]),([w47,w21,w0,w1,w4,w3,w5],[1,8,7,27,11,9,10,4,2,3,17,6,59,23,5])]
noncomputable def s12_D6:=(BN (BL s12_G6x0) (BN (BN (BN (BL s12_G6x1) (BL s12_G6x2)) (BL s12_G6x3)) (BN (BL s12_G6x4) (BN (BL s12_G6x5) (BN (BL s12_G6x6) (BL s12_G6x7))))))
set_option maxHeartbeats 0 in theorem s12_C6x0 : K true s12_T s12_t 5 s12_D5 s12_G6x0 = true := rfl
set_option maxHeartbeats 0 in theorem s12_C6x1 : K true s12_T s12_t 5 s12_D5 s12_G6x1 = true := rfl
set_option maxHeartbeats 0 in theorem s12_C6x2 : K true s12_T s12_t 5 s12_D5 s12_G6x2 = true := rfl
set_option maxHeartbeats 0 in theorem s12_C6x3 : K true s12_T s12_t 5 s12_D5 s12_G6x3 = true := rfl
set_option maxHeartbeats 0 in theorem s12_C6x4 : K true s12_T s12_t 5 s12_D5 s12_G6x4 = true := rfl
set_option maxHeartbeats 0 in theorem s12_C6x5 : K true s12_T s12_t 5 s12_D5 s12_G6x5 = true := rfl
set_option maxHeartbeats 0 in theorem s12_C6x6 : K true s12_T s12_t 5 s12_D5 s12_G6x6 = true := rfl
set_option maxHeartbeats 0 in theorem s12_C6x7 : K true s12_T s12_t 5 s12_D5 s12_G6x7 = true := rfl
theorem s12_I6 : LevelNT true s12_T 6 s12_D6 := (LN (LL s12_B s12_W s12_I5 s12_C6x0) (LN (LN (LN (LL s12_B s12_W s12_I5 s12_C6x1) (LL s12_B s12_W s12_I5 s12_C6x2)) (LL s12_B s12_W s12_I5 s12_C6x3)) (LN (LL s12_B s12_W s12_I5 s12_C6x4) (LN (LL s12_B s12_W s12_I5 s12_C6x5) (LN (LL s12_B s12_W s12_I5 s12_C6x6) (LL s12_B s12_W s12_I5 s12_C6x7))))))
noncomputable def s12_G7x0:=[([w145,w0,w1,w2,w4,w3,w5],[63,1,9,6,16,3,12,7,10,4,15,125,62,68,8,5]),([w48,w0,w1,w11,w2,w4,w3,w5],[19,9,4,12,7,24,6,3,10,61,64,2,8,14,22,5,60,71,0]),([w0,w1,w2,w204,w3,w5],[63,65,1,2,25,13,30,59,15,14,8,16,3,68,102]),([w42,w0,w12,w1,w2,w4,w3,w5],[11,9,28,1,7,10,4,6,61,19,8,60,2,3,14,26,25,5,64,71,0]),([w68,w1,w2,w4,w3,w5],[66,61,63,14,1,20,12,9,4,15,21,7,16,18,5,60,70]),([w21,w0,w1,w2,w4,w3,w5],[11,10,6,7,4,21,13,30,1,12,14,3,77,57,48,31,60,64,68,2,72,70,71,0]),([w0,w1,w2,w77,w4,w3],[66,68,61,3,13,14,21,2,11,15,4,67,60]),([w0,w9,w1,w2,w38,w4,w3,w5],[1,7,4,11,9,12,14,3,8,13,21,27,15,16,32,2,5,65,59,77,64,80,0]),([w137,w0,w1,w2,w4,w3],[62,61,8,63,1,2,14,69,6,15,10,16,68,67]),([w135,w0,w1,w2,w4,w5],[68,61,8,62,63,14,1,2,69,15,16,6,67])]
noncomputable def s12_G7x1:=[([w0,w1,w75,w2,w4,w3,w5],[65,1,10,4,3,20,12,15,13,6,7,9,110,62,5,64,71,75,0]),([w0,w162,w1,w2,w4,w3,w5],[66,62,9,3,1,7,28,8,6,16,15,4,68,25,5]),([w133,w0,w1,w2,w3,w5],[66,61,63,10,14,1,60,4,8,2,3,12,7,5,59,67]),([w0,w71,w1,w2,w4,w3,w5],[66,16,9,12,11,6,7,31,10,21,1,17,63,3,28,56,59,72,67,71,76,0]),([w0,w1,w2,w205,w3,w5],[66,61,62,8,6,19,69,2,40,34,10,5]),([w21,w0,w9,w1,w2,w4,w3,w5],[11,9,12,1,7,4,14,8,13,21,3,27,2,10,6,32,5,66,59,60,0]),([w42,w0,w9,w1,w2,w3,w5],[65,1,17,14,27,9,11,12,7,21,6,13,118,62,8,16,2,3,5,63,59,78,0])]
noncomputable def s12_G7x2:=[([w0,w12,w1,w2,w4,w55,w3,w5],[1,9,4,11,7,12,16,2,10,8,17,19,3,26,28,15,14,18,6,5,60,76,0]),([w0,w1,w2,w76,w4,w3,w5],[61,11,8,4,15,6,7,12,2,24,3,17,22,127,126,20,9,5,64,68,71,75,0])]
noncomputable def s12_G7x3:=[([w0,w12,w1,w11,w2,w4,w3,w5],[1,26,4,6,10,22,12,3,24,19,61,28,7,64,20,8,17,5,60,71,0]),([w0,w1,w11,w2,w53,w4,w3,w5],[1,7,4,15,11,9,12,2,6,20,24,3,22,10,14,16,33,5,62,66,75,59,79,0]),([w0,w9,w1,w11,w2,w3,w5],[1,9,4,6,8,13,2,3,7,12,78,62,27,21,22,30,61,11,24,20,49,50,31,64,79,80,65,0]),([w0,w1,w103,w2,w4,w3,w5],[66,65,1,12,4,9,8,15,6,16,3,62,19,26,7,5]),([w36,w0,w1,w11,w2,w3,w5],[62,3,24,10,15,7,4,22,20,12,13,6,121,65,2,8,16,5,61,64,78,0]),([w0,w166,w1,w2,w3,w5],[66,65,2,1,69,9,8,15,61,34,5,68]),([w0,w12,w9,w1,w2,w4,w3,w5],[1,9,28,11,7,27,2,13,19,3,64,26,12,60,21,10,17,5,59,71,0]),([w0,w1,w2,w57,w4,w3,w5],[66,61,11,4,12,9,8,3,15,2,14,7,63,5]),([w36,w46,w0,w1,w2,w4,w3,w5],[1,26,4,12,3,7,13,2,66,9,60,21,11,10,17,5,59,75,0]),([w139,w0,w1,w2,w4,w3,w5],[61,11,6,4,1,13,7,12,2,14,9,97,69,65,5]),([w0,w1,w185,w2,w3,w5],[63,61,62,1,2,4,14,8,68,79,15,16,73])]
noncomputable def s12_G7x4:=[([w31,w0,w12,w1,w2,w4,w3,w5],[1,7,12,11,9,4,16,2,10,8,17,19,3,26,28,6,21,20,18,5,60,0]),([w46,w0,w9,w1,w2,w4,w3,w5],[1,9,4,11,7,12,13,2,63,3,59,8,15,27,17,5,60,71,0]),([w0,w1,w175,w2,w4,w3],[66,69,62,1,2,8,61,68,34,64,67]),([w0,w13,w12,w1,w2,w4,w3,w5],[1,9,4,6,3,13,26,28,19,2,10,11,16,21,20,18,8,7,5,81,104,84,61,89,63,0]),([w0,w1,w2,w54,w4,w5],[66,69,1,6,20,11,59,9,8,15,14,70,63,60]),([w0,w72,w1,w2,w4,w3,w5],[65,1,2,4,3,12,14,7,13,6,21,9,92,62,5,64,71,77,0]),([w142,w0,w1,w2,w4,w3],[62,61,8,63,1,2,14,69,6,68,15,16,67]),([w0,w1,w187,w2,w4,w5],[63,69,1,2,62,59,10,14,6,15,16,8,68,67]),([w36,w0,w12,w1,w2,w4,w3,w5],[1,26,4,2,12,3,7,13,63,19,9,60,8,11,15,28,17,5,59,71,0]),([w147,w0,w1,w2,w4,w5],[68,61,8,62,63,14,1,2,69,15,16,6,67]),([w0,w50,w1,w2,w4,w3,w5],[65,1,2,28,14,7,8,3,13,4,9,16,19,62,129,59,12,5]),([w0,w165,w1,w2,w4,w3,w5],[86,61,1,11,14,13,16,2,69,106,9,30,60])]
noncomputable def s12_G7x5:=[([w42,w48,w0,w1,w2,w4,w3,w5],[11,9,28,1,7,12,10,6,61,4,64,20,17,3,8,5,60,77,0])]
noncomputable def s12_G7x6:=[([w0,w1,w2,w57,w3,w5],[66,61,63,1,9,8,14,15,2,4,11,7,12,3,5]),([w31,w0,w1,w2,w4,w3,w5],[1,8,2,9,4,16,11,10,17,7,12,3,76,21,30,20,45,46,31,59,64,68,6,72,70,71,0]),([w0,w1,w74,w2,w4,w3,w5],[66,2,9,12,14,1,7,13,11,27,8,10,63,3,111,21,4,5,60,72,71,77,0]),([w47,w0,w9,w1,w2,w4,w3,w5],[1,7,27,11,9,8,4,2,65,66,3,16,18,23,5,59,71,78,62,0]),([w49,w0,w1,w11,w2,w4,w3,w5],[1,22,12,4,7,24,2,3,8,60,9,64,18,16,5,59,71,78,0])]
noncomputable def s12_G7x7:=[([w0,w13,w9,w1,w2,w4,w3,w5],[1,9,4,11,7,2,12,3,27,8,13,14,10,6,18,32,17,5,66,59,80,65,63,88,0]),([w0,w9,w1,w11,w2,w4,w3,w5],[1,7,27,11,9,12,2,8,65,24,4,66,3,6,18,13,22,5,59,71,0]),([w0,w70,w1,w2,w4,w3,w5],[61,11,4,13,16,10,26,3,12,2,7,94,20,17,30,1,53,62,70,71,76,0]),([w0,w163,w1,w2,w4,w3,w5],[65,1,2,4,14,12,26,19,6,30,69,99,59,16,13])]
noncomputable def s12_G7x8:=[([w0,w13,w1,w2,w4,w3,w5],[1,9,4,10,2,6,3,21,13,17,7,12,71,30,11,68,20,31,15,14,16,72,74,75,77,76,0]),([w89,w0,w9,w1,w2,w4,w3,w5],[1,7,27,11,9,12,2,13,3,8,14,4,15,16,18,32,17,5,71,59,0]),([w0,w1,w2,w4,w40,w3],[66,62,65,1,2,3,4,10,6,16,15,32,59,68,70,67]),([w0,w13,w1,w11,w2,w4,w3,w5],[1,9,4,10,12,11,7,24,3,2,8,22,18,17,13,33,6,5,75,64,65,87,62,79,0]),([w20,w0,w1,w2,w4,w3,w5],[1,2,13,9,12,6,3,31,7,15,20,17,75,62,11,51,54,30,59,10,72,67,70,71,0]),([w20,w0,w1,w11,w2,w4,w3,w5],[1,7,4,12,9,11,15,2,6,20,24,3,22,10,17,13,33,5,64,60,59,0]),([w92,w0,w1,w11,w2,w4,w3,w5],[1,22,12,4,7,24,3,10,6,2,15,9,18,8,14,16,33,5,71,64,0]),([w0,w1,w2,w4,w34,w5],[69,62,1,10,59,16,101,19,14,13,9,17,33,70,64,67]),([w0,w1,w184,w2,w4,w3,w5],[85,1,10,63,11,6,16,15,109,68,4,8,5,65])]
noncomputable def s12_G7x9:=[([w47,w49,w0,w1,w2,w4,w3,w5],[1,7,27,11,9,12,8,2,65,4,24,64,6,13,22,3,18,5,59,76,0]),([w88,w0,w12,w1,w2,w4,w3,w5],[1,26,28,6,7,19,4,13,3,10,8,16,11,15,14,18,2,5,71,60,0])]
noncomputable def s12_D7:=(BN (BN (BL s12_G7x0) (BL s12_G7x1)) (BN (BN (BN (BL s12_G7x2) (BL s12_G7x3)) (BL s12_G7x4)) (BN (BL s12_G7x5) (BN (BL s12_G7x6) (BN (BN (BL s12_G7x7) (BL s12_G7x8)) (BL s12_G7x9))))))
set_option maxHeartbeats 0 in theorem s12_C7x0 : K true s12_T s12_t 6 s12_D6 s12_G7x0 = true := rfl
set_option maxHeartbeats 0 in theorem s12_C7x1 : K true s12_T s12_t 6 s12_D6 s12_G7x1 = true := rfl
set_option maxHeartbeats 0 in theorem s12_C7x2 : K true s12_T s12_t 6 s12_D6 s12_G7x2 = true := rfl
set_option maxHeartbeats 0 in theorem s12_C7x3 : K true s12_T s12_t 6 s12_D6 s12_G7x3 = true := rfl
set_option maxHeartbeats 0 in theorem s12_C7x4 : K true s12_T s12_t 6 s12_D6 s12_G7x4 = true := rfl
set_option maxHeartbeats 0 in theorem s12_C7x5 : K true s12_T s12_t 6 s12_D6 s12_G7x5 = true := rfl
set_option maxHeartbeats 0 in theorem s12_C7x6 : K true s12_T s12_t 6 s12_D6 s12_G7x6 = true := rfl
set_option maxHeartbeats 0 in theorem s12_C7x7 : K true s12_T s12_t 6 s12_D6 s12_G7x7 = true := rfl
set_option maxHeartbeats 0 in theorem s12_C7x8 : K true s12_T s12_t 6 s12_D6 s12_G7x8 = true := rfl
set_option maxHeartbeats 0 in theorem s12_C7x9 : K true s12_T s12_t 6 s12_D6 s12_G7x9 = true := rfl
theorem s12_I7 : LevelNT true s12_T 7 s12_D7 := (LN (LN (LL s12_B s12_W s12_I6 s12_C7x0) (LL s12_B s12_W s12_I6 s12_C7x1)) (LN (LN (LN (LL s12_B s12_W s12_I6 s12_C7x2) (LL s12_B s12_W s12_I6 s12_C7x3)) (LL s12_B s12_W s12_I6 s12_C7x4)) (LN (LL s12_B s12_W s12_I6 s12_C7x5) (LN (LL s12_B s12_W s12_I6 s12_C7x6) (LN (LN (LL s12_B s12_W s12_I6 s12_C7x7) (LL s12_B s12_W s12_I6 s12_C7x8)) (LL s12_B s12_W s12_I6 s12_C7x9))))))
noncomputable def s12_G8x0:=[([w0,w1,w2,w4,w35,w3,w5],[65,1,8,4,59,3,7,62,128,9,17,14,13,16,12,33,2,6,5,64,67,0]),([w48,w0,w1,w2,w4,w3,w5],[66,13,9,12,1,63,6,14,20,61,10,7,11,4,3,120,2,29,8,5,81,60,0]),([w146,w0,w1,w2,w4,w3,w5],[66,61,1,2,65,69,67,8,15,9,34,70,63,0]),([w148,w0,w1,w2,w4,w3,w5],[66,62,30,52,17,13,11,6,2,70,10,15,7,12,1,69,74,59,0]),([w42,w0,w1,w2,w4,w3,w5],[62,21,1,9,65,28,3,91,10,17,6,7,14,59,2,12,37,4,5,64,82,0]),([w141,w0,w1,w2,w4,w3,w5],[63,61,3,8,62,90,2,14,70,4,40,68,67,0]),([w134,w0,w1,w2,w4,w3,w5],[61,62,49,1,31,2,105,14,19,13,16,67,9,69,64,0]),([w0,w1,w2,w17,w4,w3,w5],[85,63,1,2,10,107,6,16,11,70,15,8,68,67,60,0]),([w0,w1,w2,w39,w4,w3,w5],[66,61,63,1,14,20,12,9,4,15,21,11,7,3,18,10,2,5,73,60,67,70,0]),([w0,w1,w105,w2,w4,w3,w5],[61,1,51,6,69,96,65,14,67,17,13,45,19,12,4,64,59,70,0])]
noncomputable def s12_G8x1:=[([w46,w0,w1,w2,w4,w3,w5],[61,11,6,4,117,7,13,9,15,21,3,2,12,63,17,114,10,1,29,5,81,60,0]),([w0,w1,w2,w4,w28,w3,w5],[66,65,2,1,9,62,3,4,12,10,15,32,8,6,16,7,13,5,59,70,0]),([w0,w12,w1,w2,w4,w3,w5],[1,6,9,4,81,13,61,2,10,63,17,3,8,16,26,28,12,7,84,89,19,11,18,5,60,0]),([w0,w15,w1,w2,w4,w3,w5],[61,6,31,19,65,20,69,123,1,67,2,13,12,34,64]),([w0,w8,w1,w2,w4,w3,w5],[63,3,48,46,68,124,15,62,70,10,6,1,13,7,9,59,67,64,0]),([w0,w1,w2,w79,w4,w3,w5],[86,61,8,14,103,16,13,1,19,2,67,69,60,70,0]),([w0,w1,w2,w4,w81,w3,w5],[74,63,61,10,14,1,11,2,62,15,16,6,8,70,67])]
noncomputable def s12_G8x2:=[([w49,w0,w1,w2,w4,w3,w5],[66,17,22,12,24,3,2,63,6,16,8,65,4,7,9,122,13,21,36,5,59,83,0]),([w0,w9,w1,w2,w4,w3,w5],[1,2,9,4,14,83,7,12,65,63,13,8,11,80,27,88,3,21,32,5,59,62,0]),([w36,w0,w1,w2,w4,w3,w5],[62,3,20,26,65,4,1,119,10,12,2,13,15,64,8,36,9,7,5,83,59,0]),([w47,w0,w1,w2,w4,w3,w5],[61,11,10,27,93,7,8,9,16,13,62,1,2,3,12,4,95,6,20,37,5,64,82,0]),([w140,w0,w1,w2,w4,w3,w5],[65,31,11,10,59,6,69,98,1,13,67,7,17,14,12,64,0]),([w0,w1,w45,w2,w4,w3,w5],[63,52,13,30,62,2,100,21,11,14,70,10,6,7,1,59,69,74]),([w0,w1,w11,w2,w4,w3,w5],[1,15,9,12,8,82,4,7,65,2,6,3,79,61,22,87,24,62,20,33,5,64,0]),([w136,w0,w1,w2,w4,w3,w5],[63,65,50,3,30,8,108,1,15,6,16,70,4,59,68,0])]
noncomputable def s12_D8:=(BN (BL s12_G8x0) (BN (BL s12_G8x1) (BL s12_G8x2)))
set_option maxHeartbeats 0 in theorem s12_C8x0 : K true s12_T s12_t 7 s12_D7 s12_G8x0 = true := rfl
set_option maxHeartbeats 0 in theorem s12_C8x1 : K true s12_T s12_t 7 s12_D7 s12_G8x1 = true := rfl
set_option maxHeartbeats 0 in theorem s12_C8x2 : K true s12_T s12_t 7 s12_D7 s12_G8x2 = true := rfl
theorem s12_I8 : LevelNT true s12_T 8 s12_D8 := (LN (LL s12_B s12_W s12_I7 s12_C8x0) (LN (LL s12_B s12_W s12_I7 s12_C8x1) (LL s12_B s12_W s12_I7 s12_C8x2)))
noncomputable def s12_G9x0:=[([w0,w1,w2,w4,w3,w5],[1,15,2,13,9,12,73,6,14,4,7,3,8,67,70,11,5,0])]
noncomputable def s12_D9:=(BL s12_G9x0)
set_option maxHeartbeats 0 in theorem s12_C9x0 : K true s12_T s12_t 8 s12_D8 s12_G9x0 = true := rfl
theorem s12_I9 : LevelNT true s12_T 9 s12_D9 := (LL s12_B s12_W s12_I8 s12_C9x0)
theorem s12_L : LowN true s12_R s12_T 10 := lowSearchT s12_B s12_I9 47 (rfl)
def stop_T : Nat := 0xfffeeeeefcf00000ffc0000000000000
def stop_R : List Nat := [0,1,2,3,4,5,6]
def stop_E : List (Nat × Nat × Nat) := [(0,96,97),(1,52,54),(2,50,54),(3,48,56),(4,38,54),(5,22,54),(6,20,84)]
theorem stop_B : baseOK stop_T stop_R stop_E = true := rfl
def stop_Z : List SliceD := [(0x55555555555555555555555555555555,10,[4,5,6,1,2,3])]
theorem stop_Y : ∀ s ∈ stop_Z, SliceN true stop_R stop_T s := by
  unfold stop_Z
  simp only [List.forall_mem_cons]
  exact ⟨mkSlice (w:=0) stop_B s12_B s12_L rfl,by simp⟩
def stop_C : RTree (Nat × List (Nat × Nat × Nat)) := (RL (0,[]))
def stop_t : Tabs := (1,0,stop_C.map (mkCut true stop_Z),RE,RE)
theorem stop_W : TabsP true stop_R stop_T stop_t := ⟨cutsGoodT stop_Y (rfl),RTree.allB_ok (rfl),RTree.allB_ok (rfl)⟩
noncomputable def stop_D9 : BTree StP := BL []
theorem stop_I9 : LevelNT true stop_T 9 stop_D9 := levelEmpty
noncomputable def stop_G10x0:=[([w0,w1,w2,w4,w3,w5,w6],[1])]
noncomputable def stop_D10:=(BL stop_G10x0)
set_option maxHeartbeats 0 in theorem stop_C10x0 : K true stop_T stop_t 9 stop_D9 stop_G10x0 = true := rfl
theorem stop_I10 : LevelNT true stop_T 10 stop_D10 := (LL stop_B stop_W stop_I9 stop_C10x0)
theorem stop_L : LowN true stop_R stop_T 11 := lowSearchT stop_B stop_I10 53 (rfl)
def m1_T : Nat := 0xfeeafeeafeeafeeafeeafeeafeeafeea
def m1_R : List Nat := [0,1,2,3]
def m1_E : List (Nat × Nat × Nat) := [(0,0,1),(1,4,6),(2,2,6),(3,2,10)]
theorem m1_B : baseOK m1_T m1_R m1_E = true := rfl
def m1_Z : List SliceD := []
theorem m1_Y : ∀ s ∈ m1_Z, SliceN false m1_R m1_T s := by
  intro s hs; cases hs
def m1_C : RTree (Nat × List (Nat × Nat × Nat)) := RE
def m1_t : Tabs := (0,9,m1_C.map (mkCut false m1_Z),(RN (RN (RN (RN (RL (6,4)) (RL (10,2))) (RL (10,8))) (RN (RL (1,4)) (RL (6,2)))) (RN (RN (RL (1,2)) (RL (12,8))) (RN (RL (1,8)) (RL (12,4))))),(RL (6,8,4,10,2,12)))
theorem m1_W : TabsP false m1_R m1_T m1_t := ⟨cutsGoodT m1_Y (rfl),RTree.allB_ok (rfl),RTree.allB_ok (rfl)⟩
noncomputable def m1_D3 : BTree StP := BL []
theorem m1_I3 : LevelNT false m1_T 3 m1_D3 := levelEmpty
noncomputable def m1_G4x0:=[([w0,w1,w2,w4],[2,1,6,9,3,4,5,7,8,10])]
noncomputable def m1_D4:=(BL m1_G4x0)
set_option maxHeartbeats 0 in theorem m1_C4x0 : K false m1_T m1_t 3 m1_D3 m1_G4x0 = true := rfl
theorem m1_I4 : LevelNT false m1_T 4 m1_D4 := (LL m1_B m1_W m1_I3 m1_C4x0)
theorem m1_L : LowN false m1_R m1_T 5 := lowSearchT m1_B m1_I4 5 (rfl)
def m2_T : Nat := 0xe8e8e8e8e8e8e8e8e8e8e8e8e8e8e8e8
def m2_R : List Nat := [0,1,2]
def m2_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,1,5)]
theorem m2_B : baseOK m2_T m2_R m2_E = true := rfl
def m2_Z : List SliceD := []
theorem m2_Y : ∀ s ∈ m2_Z, SliceN false m2_R m2_T s := by
  intro s hs; cases hs
def m2_C : RTree (Nat × List (Nat × Nat × Nat)) := RE
def m2_t : Tabs := (0,6,m2_C.map (mkCut false m2_Z),(RN (RN (RN (RL (5,4)) (RL (6,2))) (RL (3,1))) (RN (RN (RL (6,4)) (RL (5,1))) (RL (3,2)))),RE)
theorem m2_W : TabsP false m2_R m2_T m2_t := ⟨cutsGoodT m2_Y (rfl),RTree.allB_ok (rfl),RTree.allB_ok (rfl)⟩
noncomputable def m2_D2 : BTree StP := BL []
theorem m2_I2 : LevelNT false m2_T 2 m2_D2 := levelEmpty
noncomputable def m2_G3x0:=[([w0,w1,w2],[1,3,5,2,4,6])]
noncomputable def m2_D3:=(BL m2_G3x0)
set_option maxHeartbeats 0 in theorem m2_C3x0 : K false m2_T m2_t 2 m2_D2 m2_G3x0 = true := rfl
theorem m2_I3 : LevelNT false m2_T 3 m2_D3 := (LL m2_B m2_W m2_I2 m2_C3x0)
theorem m2_L : LowN false m2_R m2_T 4 := lowSearchT m2_B m2_I3 63 (rfl)
def m3_T : Nat := 0xe888e888e888e888e888e888e888e888
def m3_R : List Nat := [0,1,2,3]
def m3_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,9,13),(3,5,13)]
theorem m3_B : baseOK m3_T m3_R m3_E = true := rfl
def m3_Z : List SliceD := [(0xf0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0,4,[0,1,3])]
theorem m3_Y : ∀ s ∈ m3_Z, SliceN false m3_R m3_T s := by
  unfold m3_Z
  simp only [List.forall_mem_cons]
  exact ⟨mkSlice (w:=4) m3_B m2_B m2_L rfl,by simp⟩
def m3_C : RTree (Nat × List (Nat × Nat × Nat)) := (RL (0,[]))
def m3_t : Tabs := (1,0,m3_C.map (mkCut false m3_Z),RE,RE)
theorem m3_W : TabsP false m3_R m3_T m3_t := ⟨cutsGoodT m3_Y (rfl),RTree.allB_ok (rfl),RTree.allB_ok (rfl)⟩
noncomputable def m3_D3 : BTree StP := BL []
theorem m3_I3 : LevelNT false m3_T 3 m3_D3 := levelEmpty
noncomputable def m3_G4x0:=[([w0,w1,w2,w4],[1])]
noncomputable def m3_D4:=(BL m3_G4x0)
set_option maxHeartbeats 0 in theorem m3_C4x0 : K false m3_T m3_t 3 m3_D3 m3_G4x0 = true := rfl
theorem m3_I4 : LevelNT false m3_T 4 m3_D4 := (LL m3_B m3_W m3_I3 m3_C4x0)
theorem m3_L : LowN false m3_R m3_T 5 := lowSearchT m3_B m3_I4 5 (rfl)
def m4_T : Nat := 0xeee8eee8eee8eee8eee8eee8eee8eee8
def m4_R : List Nat := [0,1,2,3]
def m4_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,1,5),(3,1,9)]
theorem m4_B : baseOK m4_T m4_R m4_E = true := rfl
def m4_Z : List SliceD := [(0xf0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f,4,[0,1,3])]
theorem m4_Y : ∀ s ∈ m4_Z, SliceN false m4_R m4_T s := by
  unfold m4_Z
  simp only [List.forall_mem_cons]
  exact ⟨mkSlice (w:=0) m4_B m2_B m2_L rfl,by simp⟩
def m4_C : RTree (Nat × List (Nat × Nat × Nat)) := (RL (0,[]))
def m4_t : Tabs := (1,0,m4_C.map (mkCut false m4_Z),RE,RE)
theorem m4_W : TabsP false m4_R m4_T m4_t := ⟨cutsGoodT m4_Y (rfl),RTree.allB_ok (rfl),RTree.allB_ok (rfl)⟩
noncomputable def m4_D3 : BTree StP := BL []
theorem m4_I3 : LevelNT false m4_T 3 m4_D3 := levelEmpty
noncomputable def m4_G4x0:=[([w0,w1,w2,w4],[1])]
noncomputable def m4_D4:=(BL m4_G4x0)
set_option maxHeartbeats 0 in theorem m4_C4x0 : K false m4_T m4_t 3 m4_D3 m4_G4x0 = true := rfl
theorem m4_I4 : LevelNT false m4_T 4 m4_D4 := (LL m4_B m4_W m4_I3 m4_C4x0)
theorem m4_L : LowN false m4_R m4_T 5 := lowSearchT m4_B m4_I4 5 (rfl)
def m5_T : Nat := 0xeee8eac0eee8eac0eee8eac0eee8eac0
def m5_R : List Nat := [0,1,2,3,4]
def m5_E : List (Nat × Nat × Nat) := [(0,8,9),(1,4,6),(2,2,6),(3,1,9),(4,3,19)]
theorem m5_B : baseOK m5_T m5_R m5_E = true := rfl
def m5_Z : List SliceD := [(0xaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa,5,[3,1,2,4]),(0xf0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f,5,[0,3,1,4]),(0xff00ff00ff00ff00ff00ff00ff00ff,5,[1,2,0,4]),(0xcccccccccccccccccccccccccccccccc,5,[2,0,3,4]),(0xffff0000ffff0000ffff0000ffff0000,5,[0,1,2,3])]
theorem m5_Y : ∀ s ∈ m5_Z, SliceN false m5_R m5_T s := by
  unfold m5_Z
  simp only [List.forall_mem_cons]
  exact ⟨mkSlice (w:=1) m5_B m1_B m1_L rfl,mkSlice (w:=0) m5_B m3_B m3_L rfl,mkSlice (w:=0) m5_B m3_B m3_L rfl,mkSlice (w:=2) m5_B m1_B m1_L rfl,mkSlice (w:=16) m5_B m4_B m4_L rfl,by simp⟩
def m5_C : RTree (Nat × List (Nat × Nat × Nat)) := (RN (RN (RN (RL (0,[])) (RL (4,[]))) (RL (3,[]))) (RN (RL (2,[])) (RL (1,[]))))
def m5_t : Tabs := (5,22,m5_C.map (mkCut false m5_Z),(RN (RN (RN (RN (RN (RL (6,10)) (RL (19,3))) (RL (9,12))) (RN (RN (RL (6,5)) (RL (9,3))) (RL (6,18)))) (RN (RN (RN (RL (26,18)) (RL (9,10))) (RL (6,4))) (RN (RL (6,3)) (RL (19,17))))) (RN (RN (RN (RN (RL (21,5)) (RL (9,8))) (RL (19,18))) (RN (RN (RL (26,10)) (RL (9,1))) (RL (9,17)))) (RN (RN (RN (RL (21,17)) (RL (6,20))) (RL (6,12))) (RN (RL (9,5)) (RL (21,20)))))),(RN (RN (RN (RL (21,10,20,9,5,26)) (RL (9,18,8,19,17,26))) (RN (RL (6,17,4,19,2,21)) (RL (19,12,18,9,17,6)))) (RN (RN (RL (9,18,8,19,1,26)) (RL (19,5,17,6,3,21))) (RL (6,17,4,19,18,21)))))
theorem m5_W : TabsP false m5_R m5_T m5_t := ⟨cutsGoodT m5_Y (rfl),RTree.allB_ok (rfl),RTree.allB_ok (rfl)⟩
noncomputable def m5_D4 : BTree StP := BL []
theorem m5_I4 : LevelNT false m5_T 4 m5_D4 := levelEmpty
noncomputable def m5_G5x0:=[([w19,w0,w15,w1,w2,w4],[14,7,2,3,18,5,13,4,1,23,29])]
noncomputable def m5_D5:=(BL m5_G5x0)
set_option maxHeartbeats 0 in theorem m5_C5x0 : K false m5_T m5_t 4 m5_D4 m5_G5x0 = true := rfl
theorem m5_I5 : LevelNT false m5_T 5 m5_D5 := (LL m5_B m5_W m5_I4 m5_C5x0)
noncomputable def m5_G6x0:=[([w19,w0,w1,w2,w4,w3],[14,1,15,11,4,3,18,6,31,23,8,28,29,0]),([w0,w1,w2,w4,w35,w3],[5,9,17,10,8,15,2,1,6,12,28,33,34]),([w22,w0,w1,w2,w4,w3],[7,21,2,6,5,9,28,16,3,4,17,20,1,30]),([w0,w15,w1,w2,w4,w3],[13,9,3,10,22,11,2,4,1,32,25,28,23,24,0])]
noncomputable def m5_D6:=(BL m5_G6x0)
set_option maxHeartbeats 0 in theorem m5_C6x0 : K false m5_T m5_t 5 m5_D5 m5_G6x0 = true := rfl
theorem m5_I6 : LevelNT false m5_T 6 m5_D6 := (LL m5_B m5_W m5_I5 m5_C6x0)
noncomputable def m5_G7x0:=[([w0,w1,w2,w4,w3],[5,7,8,6,16,2,19,3,4,26,27,23,24,12,1,25,0])]
noncomputable def m5_D7:=(BL m5_G7x0)
set_option maxHeartbeats 0 in theorem m5_C7x0 : K false m5_T m5_t 6 m5_D6 m5_G7x0 = true := rfl
theorem m5_I7 : LevelNT false m5_T 7 m5_D7 := (LL m5_B m5_W m5_I6 m5_C7x0)
theorem m5_L : LowN false m5_R m5_T 8 := lowSearchT m5_B m5_I7 48 (rfl)
def m6_T : Nat := 0xe8a8e8a8e8a8e8a8e8a8e8a8e8a8e8a8
def m6_R : List Nat := [0,1,2,3]
def m6_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,1,5),(3,6,14)]
theorem m6_B : baseOK m6_T m6_R m6_E = true := rfl
def m6_Z : List SliceD := []
theorem m6_Y : ∀ s ∈ m6_Z, SliceN false m6_R m6_T s := by
  intro s hs; cases hs
def m6_C : RTree (Nat × List (Nat × Nat × Nat)) := RE
def m6_t : Tabs := (0,7,m6_C.map (mkCut false m6_Z),(RN (RN (RN (RL (5,4)) (RL (5,1))) (RN (RL (3,1)) (RL (3,10)))) (RN (RN (RL (14,12)) (RL (14,6))) (RL (14,10)))),(RN (RL (3,12,10,5,1,14)) (RL (5,10,4,3,1,14))))
theorem m6_W : TabsP false m6_R m6_T m6_t := ⟨cutsGoodT m6_Y (rfl),RTree.allB_ok (rfl),RTree.allB_ok (rfl)⟩
noncomputable def m6_D3 : BTree StP := BL []
theorem m6_I3 : LevelNT false m6_T 3 m6_D3 := levelEmpty
noncomputable def m6_G4x0:=[([w0,w1,w2,w4],[7,2,5,3,4,6,1,8,9])]
noncomputable def m6_D4:=(BL m6_G4x0)
set_option maxHeartbeats 0 in theorem m6_C4x0 : K false m6_T m6_t 3 m6_D3 m6_G4x0 = true := rfl
theorem m6_I4 : LevelNT false m6_T 4 m6_D4 := (LL m6_B m6_W m6_I3 m6_C4x0)
theorem m6_L : LowN false m6_R m6_T 5 := lowSearchT m6_B m6_I4 5 (rfl)
def m7_T : Nat := 0xeae8eae8eae8eae8eae8eae8eae8eae8
def m7_R : List Nat := [0,1,2,3]
def m7_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,1,5),(3,1,9)]
theorem m7_B : baseOK m7_T m7_R m7_E = true := rfl
def m7_Z : List SliceD := []
theorem m7_Y : ∀ s ∈ m7_Z, SliceN false m7_R m7_T s := by
  intro s hs; cases hs
def m7_C : RTree (Nat × List (Nat × Nat × Nat)) := RE
def m7_t : Tabs := (0,7,m7_C.map (mkCut false m7_Z),(RN (RN (RN (RL (5,4)) (RL (9,1))) (RN (RL (5,1)) (RL (6,10)))) (RN (RN (RL (3,1)) (RL (6,12))) (RL (3,10)))),(RN (RL (3,4,2,5,1,6)) (RL (5,2,4,3,1,6))))
theorem m7_W : TabsP false m7_R m7_T m7_t := ⟨cutsGoodT m7_Y (rfl),RTree.allB_ok (rfl),RTree.allB_ok (rfl)⟩
noncomputable def m7_D3 : BTree StP := BL []
theorem m7_I3 : LevelNT false m7_T 3 m7_D3 := levelEmpty
noncomputable def m7_G4x0:=[([w0,w1,w2,w4],[4,6,3,7,5,1,2,8,9])]
noncomputable def m7_D4:=(BL m7_G4x0)
set_option maxHeartbeats 0 in theorem m7_C4x0 : K false m7_T m7_t 3 m7_D3 m7_G4x0 = true := rfl
theorem m7_I4 : LevelNT false m7_T 4 m7_D4 := (LL m7_B m7_W m7_I3 m7_C4x0)
theorem m7_L : LowN false m7_R m7_T 5 := lowSearchT m7_B m7_I4 5 (rfl)
def m8_T : Nat := 0xe8a8e888e8a8e888e8a8e888e8a8e888
def m8_R : List Nat := [0,1,2,3,4]
def m8_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,9,13),(3,5,13),(4,5,21)]
theorem m8_B : baseOK m8_T m8_R m8_E = true := rfl
def m8_Z : List SliceD := [(0xffff0000ffff0000ffff0000ffff,5,[0,1,2,3]),(0xffff0000ffff0000ffff0000ffff0000,5,[0,1,2,3]),(0xf0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0,5,[0,1,3,4])]
theorem m8_Y : ∀ s ∈ m8_Z, SliceN false m8_R m8_T s := by
  unfold m8_Z
  simp only [List.forall_mem_cons]
  exact ⟨mkSlice (w:=0) m8_B m3_B m3_L rfl,mkSlice (w:=16) m8_B m6_B m6_L rfl,mkSlice (w:=4) m8_B m7_B m7_L rfl,by simp⟩
def m8_C : RTree (Nat × List (Nat × Nat × Nat)) := (RN (RN (RL (0,[])) (RL (2,[]))) (RL (1,[])))
def m8_t : Tabs := (3,8,m8_C.map (mkCut false m8_Z),(RN (RN (RN (RL (13,12)) (RL (13,5))) (RN (RL (14,10)) (RL (3,17)))) (RN (RN (RL (14,12)) (RL (3,18))) (RN (RL (14,6)) (RL (21,17))))),(RN (RN (RL (13,22,12,21,5,14)) (RL (3,12,10,13,1,14))) (RL (21,10,22,3,17,14))))
theorem m8_W : TabsP false m8_R m8_T m8_t := ⟨cutsGoodT m8_Y (rfl),RTree.allB_ok (rfl),RTree.allB_ok (rfl)⟩
noncomputable def m8_D5 : BTree StP := BL []
theorem m8_I5 : LevelNT false m8_T 5 m8_D5 := levelEmpty
noncomputable def m8_G6x0:=[([w0,w1,w2,w4,w3],[6,7,11,4,1,9,8,2,5,10,13,3,12,14])]
noncomputable def m8_D6:=(BL m8_G6x0)
set_option maxHeartbeats 0 in theorem m8_C6x0 : K false m8_T m8_t 5 m8_D5 m8_G6x0 = true := rfl
theorem m8_I6 : LevelNT false m8_T 6 m8_D6 := (LL m8_B m8_W m8_I5 m8_C6x0)
theorem m8_L : LowN false m8_R m8_T 7 := lowSearchT m8_B m8_I6 48 (rfl)
def m9_T : Nat := 0xe8e8e888e8e8e888e8e8e888e8e8e888
def m9_R : List Nat := [0,1,2,3,4]
def m9_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,9,13),(3,5,13),(4,5,21)]
theorem m9_B : baseOK m9_T m9_R m9_E = true := rfl
def m9_Z : List SliceD := [(0xffff0000ffff0000ffff0000ffff,5,[0,1,2,3])]
theorem m9_Y : ∀ s ∈ m9_Z, SliceN false m9_R m9_T s := by
  unfold m9_Z
  simp only [List.forall_mem_cons]
  exact ⟨mkSlice (w:=0) m9_B m3_B m3_L rfl,by simp⟩
def m9_C : RTree (Nat × List (Nat × Nat × Nat)) := (RL (0,[]))
def m9_t : Tabs := (1,0,m9_C.map (mkCut false m9_Z),RE,RE)
theorem m9_W : TabsP false m9_R m9_T m9_t := ⟨cutsGoodT m9_Y (rfl),RTree.allB_ok (rfl),RTree.allB_ok (rfl)⟩
noncomputable def m9_D4 : BTree StP := BL []
theorem m9_I4 : LevelNT false m9_T 4 m9_D4 := levelEmpty
noncomputable def m9_G5x0:=[([w0,w1,w2,w4,w3],[1])]
noncomputable def m9_D5:=(BL m9_G5x0)
set_option maxHeartbeats 0 in theorem m9_C5x0 : K false m9_T m9_t 4 m9_D4 m9_G5x0 = true := rfl
theorem m9_I5 : LevelNT false m9_T 5 m9_D5 := (LL m9_B m9_W m9_I4 m9_C5x0)
theorem m9_L : LowN false m9_R m9_T 6 := lowSearchT m9_B m9_I5 48 (rfl)
def m10_T : Nat := 0xe888a000e888a000e888a000e888a000
def m10_R : List Nat := [0,1,2,3,4]
def m10_E : List (Nat × Nat × Nat) := [(0,12,13),(1,17,19),(2,9,13),(3,5,13),(4,3,19)]
theorem m10_B : baseOK m10_T m10_R m10_E = true := rfl
def m10_Z : List SliceD := [(0xcccccccccccccccccccccccccccccccc,5,[0,4,2,3])]
theorem m10_Y : ∀ s ∈ m10_Z, SliceN false m10_R m10_T s := by
  unfold m10_Z
  simp only [List.forall_mem_cons]
  exact ⟨mkSlice (w:=2) m10_B m3_B m3_L rfl,by simp⟩
def m10_C : RTree (Nat × List (Nat × Nat × Nat)) := (RL (0,[]))
def m10_t : Tabs := (1,0,m10_C.map (mkCut false m10_Z),RE,RE)
theorem m10_W : TabsP false m10_R m10_T m10_t := ⟨cutsGoodT m10_Y (rfl),RTree.allB_ok (rfl),RTree.allB_ok (rfl)⟩
noncomputable def m10_D4 : BTree StP := BL []
theorem m10_I4 : LevelNT false m10_T 4 m10_D4 := levelEmpty
noncomputable def m10_G5x0:=[([w0,w1,w2,w4,w3],[1])]
noncomputable def m10_D5:=(BL m10_G5x0)
set_option maxHeartbeats 0 in theorem m10_C5x0 : K false m10_T m10_t 4 m10_D4 m10_G5x0 = true := rfl
theorem m10_I5 : LevelNT false m10_T 5 m10_D5 := (LL m10_B m10_W m10_I4 m10_C5x0)
theorem m10_L : LowN false m10_R m10_T 6 := lowSearchT m10_B m10_I5 48 (rfl)
def m11_T : Nat := 0xe8a8e888e8a0c000e8a8e888e8a0c000
def m11_R : List Nat := [0,1,2,3,4,5]
def m11_E : List (Nat × Nat × Nat) := [(0,20,21),(1,12,14),(2,10,14),(3,6,14),(4,5,21),(5,3,35)]
theorem m11_B : baseOK m11_T m11_R m11_E = true := rfl
def m11_Z : List SliceD := [(0xaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa,8,[1,2,4,5,3]),(0xffff0000ffff0000ffff0000ffff0000,7,[0,2,1,3,5]),(0xffffffff00000000ffffffff00000000,7,[0,1,2,3,4]),(0xff00ff00ff00ff00ff00ff00ff00ff00,6,[1,2,0,4,5]),(0xffff0000ffff0000ffff0000ffff,6,[1,0,2,3,5]),(0xffffffff00000000ffffffff,6,[2,0,1,3,4]),(0xf0f00000f0f00000f0f00000f0f0,5,[1,3,0,5]),(0xcccccccc00000000cccccccc,5,[2,3,0,4]),(0xff00ff0000000000ff00ff00,5,[1,2,0,4]),(0xff000000ff000000ff000000ff00,5,[1,2,0,5])]
theorem m11_Y : ∀ s ∈ m11_Z, SliceN false m11_R m11_T s := by
  unfold m11_Z
  simp only [List.forall_mem_cons]
  exact ⟨mkSlice (w:=1) m11_B m5_B m5_L rfl,mkSlice (w:=16) m11_B m8_B m8_L rfl,mkSlice (w:=32) m11_B m8_B m8_L rfl,mkSlice (w:=8) m11_B m9_B m9_L rfl,mkSlice (w:=0) m11_B m10_B m10_L rfl,mkSlice (w:=0) m11_B m10_B m10_L rfl,mkSlice (w:=4) m11_B m3_B m3_L rfl,mkSlice (w:=2) m11_B m3_B m3_L rfl,mkSlice (w:=8) m11_B m3_B m3_L rfl,mkSlice (w:=8) m11_B m3_B m3_L rfl,by simp⟩
def m11_C : RTree (Nat × List (Nat × Nat × Nat)) := (RN (RN (RN (RN (RN (RL (6,[])) (RL (0,[(0,3,4)]))) (RN (RL (4,[])) (RL (5,[])))) (RN (RN (RL (8,[])) (RL (0,[(1,0,4)]))) (RL (0,[(1,1,4)])))) (RN (RN (RN (RL (1,[])) (RL (0,[(0,0,2)]))) (RL (1,[(0,2,3)]))) (RN (RN (RL (0,[])) (RL (0,[(0,0,4)]))) (RL (0,[(0,1,3)]))))) (RN (RN (RN (RN (RL (7,[])) (RL (0,[(0,0,3)]))) (RN (RL (0,[(0,1,4)])) (RL (0,[(0,0,1)])))) (RN (RN (RL (3,[])) (RL (0,[(0,0,4),(0,1,4)]))) (RL (0,[(0,1,2)])))) (RN (RN (RN (RL (2,[])) (RL (0,[(1,0,4),(0,3,5)]))) (RL (2,[(0,2,3)]))) (RN (RN (RL (9,[])) (RL (0,[(1,0,1)]))) (RL (0,[(0,2,4)]))))))
def m11_t : Tabs := (26,34,m11_C.map (mkCut false m11_Z),(RN (RN (RN (RN (RN (RN (RL (21,20)) (RL (14,22))) (RL (35,37))) (RN (RL (35,33)) (RL (21,28)))) (RN (RN (RL (21,37)) (RL (35,41))) (RN (RL (14,6)) (RL (35,7))))) (RN (RN (RN (RL (45,13)) (RL (21,7))) (RN (RL (21,17)) (RL (35,49)))) (RN (RN (RL (14,10)) (RL (45,41))) (RN (RL (21,19)) (RL (14,38)))))) (RN (RN (RN (RN (RN (RL (27,11)) (RL (14,54))) (RL (21,25))) (RN (RL (45,37)) (RL (21,13)))) (RN (RN (RL (14,12)) (RL (21,5))) (RN (RL (35,3)) (RL (14,42))))) (RN (RN (RN (RL (35,34)) (RL (35,19))) (RN (RL (27,26)) (RL (21,49)))) (RN (RN (RL (27,19)) (RL (35,11))) (RN (RL (27,25)) (RL (14,28))))))),(RN (RN (RN (RN (RL (45,11,41,14,13,35)) (RL (27,13,19,14,11,21))) (RN (RL (27,37,25,35,19,45)) (RL (21,26,20,27,17,14)))) (RN (RN (RL (45,19,41,21,13,35)) (RL (14,19,10,21,6,27))) (RN (RL (14,37,44,35,38,45)) (RL (27,28,26,21,25,14))))) (RN (RN (RN (RL (27,37,25,35,11,21)) (RL (14,57,12,27,10,45))) (RN (RL (21,11,19,14,5,27)) (RL (21,42,20,35,49,14)))) (RN (RN (RL (14,19,22,27,26,21)) (RL (27,7,19,14,11,21))) (RL (45,11,37,14,13,35))))))
theorem m11_W : TabsP false m11_R m11_T m11_t := ⟨cutsGoodT m11_Y (rfl),RTree.allB_ok (rfl),RTree.allB_ok (rfl)⟩
noncomputable def m11_D6 : BTree StP := BL []
theorem m11_I6 : LevelNT false m11_T 6 m11_D6 := levelEmpty
noncomputable def m11_G7x0:=[([w0,w1,w2,w57,w3,w5],[36,35,2,3,11,1,12,9,6,7,13,5,66,41]),([w0,w1,w11,w2,w53,w4,w3,w5],[25,26,14,3,4,18,6,2,5,35,39,62,69]),([w0,w9,w1,w11,w2,w4,w3,w5],[25,24,26,12,2,15,3,4,9,5,35,39,36,65]),([w0,w9,w1,w11,w2,w3,w5],[25,24,26,27,8,15,10,4,3,2,56,5,35,36,28,20,69,68,67,64]),([w0,w1,w103,w2,w4,w3,w5],[25,20,62,6,2,13,4,11,3,9,36,37,35,40,61]),([w68,w1,w2,w4,w3,w5],[35,36,2,3,17,12,1,15,6,7,13,8,5,66]),([w0,w1,w2,w54,w4,w5],[36,35,3,1,8,9,7,15,6,13,12,63,41,40,38]),([w0,w1,w2,w57,w4,w3,w5],[36,35,2,3,11,1,12,9,66,5]),([w0,w1,w2,w77,w4,w3],[36,35,2,11,10,6,14,7,1,13,12,17,62,40,37]),([w0,w13,w1,w2,w4,w3,w5],[19,4,15,3,8,65,1,14,10,16,2,9,18,5,41,37,38]),([w0,w1,w2,w4,w40,w3],[36,1,21,40,4,11,54,7,13,6,8,2,22,35,37,61,64]),([w0,w1,w2,w4,w34,w5],[35,39,4,14,18,1,10,16,7,6,13,61,41,36,38]),([w0,w9,w1,w2,w38,w4,w3,w5],[24,1,5,12,2,21,4,7,3,36,61,63,68]),([w0,w50,w1,w2,w4,w3,w5],[19,39,4,35,11,14,63,1,12,9,5,42,36,38])]
noncomputable def m11_D7:=(BL m11_G7x0)
set_option maxHeartbeats 0 in theorem m11_C7x0 : K false m11_T m11_t 6 m11_D6 m11_G7x0 = true := rfl
theorem m11_I7 : LevelNT false m11_T 7 m11_D7 := (LL m11_B m11_W m11_I6 m11_C7x0)
noncomputable def m11_G8x0:=[([w0,w1,w2,w4,w35,w3,w5],[35,39,4,9,19,14,6,7,18,10,47,1,5,0]),([w0,w9,w1,w2,w4,w3,w5],[24,5,23,12,57,2,1,7,21,73,11,3,10,4,36,45,17,35,39,63,38,61,74,0]),([w0,w1,w2,w4,w28,w3,w5],[36,5,3,1,7,11,21,8,55,4,13,2,40,20,43,61,64,0]),([w0,w12,w1,w2,w4,w3,w5],[19,29,1,8,60,10,15,4,17,16,23,62,13,3,2,5,63,20,65,72,40,43,37,59,38,0]),([w0,w15,w1,w2,w4,w3,w5],[35,12,15,8,3,9,53,1,6,10,14,37,71,7,38,61,40]),([w0,w8,w1,w2,w4,w3,w5],[36,4,10,11,30,52,39,6,38,31,16,8,2,22,37,35,70,64]),([w0,w1,w45,w2,w4,w3,w5],[36,17,10,1,49,39,4,11,7,38,8,2,22,37,65]),([w0,w1,w11,w2,w4,w3,w5],[26,20,16,1,44,3,6,18,75,4,9,8,2,35,46,15,36,62,37,42,0]),([w0,w1,w2,w17,w4,w3,w5],[39,21,1,36,4,23,51,11,13,38,8,2,22,37,35,42,64]),([w0,w1,w2,w79,w4,w3,w5],[42,18,12,6,14,35,50,1,16,9,37,13,10,3,38,36,39,67]),([w0,w1,w2,w4,w81,w3,w5],[36,35,27,34,28,39,7,6,1,38,41,37]),([w0,w1,w2,w39,w4,w3,w5],[35,36,2,3,17,1,12,15,58,5,0]),([w0,w1,w105,w2,w4,w3,w5],[35,1,16,14,10,48,33,42,7,37,32,23,9,3,8,38,36,70,67])]
noncomputable def m11_D8:=(BL m11_G8x0)
set_option maxHeartbeats 0 in theorem m11_C8x0 : K false m11_T m11_t 7 m11_D7 m11_G8x0 = true := rfl
theorem m11_I8 : LevelNT false m11_T 8 m11_D8 := (LL m11_B m11_W m11_I7 m11_C8x0)
noncomputable def m11_G9x0:=[([w0,w1,w2,w4,w3,w5],[19,7,8,1,9,3,41,10,6,4,11,14,37,2,5,38,0])]
noncomputable def m11_D9:=(BL m11_G9x0)
set_option maxHeartbeats 0 in theorem m11_C9x0 : K false m11_T m11_t 8 m11_D8 m11_G9x0 = true := rfl
theorem m11_I9 : LevelNT false m11_T 9 m11_D9 := (LL m11_B m11_W m11_I8 m11_C9x0)
theorem m11_L : LowN false m11_R m11_T 10 := lowSearchT m11_B m11_I9 47 (rfl)
def m12_T : Nat := 0xeee8eac8eee8eac8eee8eac8eee8eac8
def m12_R : List Nat := [0,1,2,3,4]
def m12_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,2,6),(3,1,9),(4,5,21)]
theorem m12_B : baseOK m12_T m12_R m12_E = true := rfl
def m12_Z : List SliceD := [(0xffff0000ffff0000ffff0000ffff0000,5,[0,1,2,3]),(0xf0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f,5,[0,1,3,4]),(0xff00ff00ff00ff00ff00ff00ff00ff,5,[1,0,2,4])]
theorem m12_Y : ∀ s ∈ m12_Z, SliceN false m12_R m12_T s := by
  unfold m12_Z
  simp only [List.forall_mem_cons]
  exact ⟨mkSlice (w:=16) m12_B m4_B m4_L rfl,mkSlice (w:=0) m12_B m6_B m6_L rfl,mkSlice (w:=0) m12_B m6_B m6_L rfl,by simp⟩
def m12_C : RTree (Nat × List (Nat × Nat × Nat)) := (RN (RN (RL (0,[])) (RL (1,[]))) (RL (2,[])))
def m12_t : Tabs := (3,23,m12_C.map (mkCut false m12_Z),(RN (RN (RN (RN (RN (RL (6,10)) (RL (3,18))) (RL (9,12))) (RN (RN (RL (3,5)) (RL (9,17))) (RL (6,12)))) (RN (RN (RN (RL (26,10)) (RL (6,20))) (RL (9,5))) (RN (RN (RL (26,24)) (RL (9,8))) (RL (3,2))))) (RN (RN (RN (RN (RL (21,5)) (RL (3,17))) (RL (21,20))) (RN (RN (RL (21,17)) (RL (9,24))) (RL (6,4)))) (RN (RN (RN (RL (26,18)) (RL (6,18))) (RL (9,1))) (RN (RL (9,10)) (RL (6,5)))))),(RN (RN (RN (RL (21,10,20,9,5,26)) (RL (26,5,28,3,18,9))) (RN (RL (9,18,10,3,1,26)) (RL (21,10,28,3,17,6)))) (RN (RN (RL (3,12,2,9,1,6)) (RL (26,5,24,3,10,21))) (RN (RL (6,17,2,21,5,3)) (RL (21,10,17,6,5,26))))))
theorem m12_W : TabsP false m12_R m12_T m12_t := ⟨cutsGoodT m12_Y (rfl),RTree.allB_ok (rfl),RTree.allB_ok (rfl)⟩
noncomputable def m12_D4 : BTree StP := BL []
theorem m12_I4 : LevelNT false m12_T 4 m12_D4 := levelEmpty
noncomputable def m12_G5x0:=[([w0,w1,w107,w4,w3],[8,1,2,4,7,5,6,3,11,10]),([w0,w1,w2,w60,w3],[8,1,2,4,16,6,3,11,10,7]),([w0,w1,w2,w4,w34],[5,9,1,2,3,12,7,10,8,32,28,27]),([w0,w1,w2,w4,w80],[5,9,1,2,3,11,7,6,15,30,33]),([w0,w1,w32,w2,w4],[5,9,4,2,1,3,11,17,6,13,18]),([w0,w1,w2,w54,w4],[5,9,4,2,1,3,12,10,19,8,31,13])]
noncomputable def m12_D5:=(BL m12_G5x0)
set_option maxHeartbeats 0 in theorem m12_C5x0 : K false m12_T m12_t 4 m12_D4 m12_G5x0 = true := rfl
theorem m12_I5 : LevelNT false m12_T 5 m12_D5 := (LL m12_B m12_W m12_I4 m12_C5x0)
noncomputable def m12_G6x0:=[([w0,w1,w2,w39,w4,w3],[8,4,2,5,3,12,1,10,31,13,19,25,0]),([w0,w1,w2,w108,w4,w3],[5,11,3,2,4,9,7,31,10,32,29,27]),([w0,w1,w2,w4,w61,w3],[1,5,3,2,9,33,6,14,22,7,11,25,26,0]),([w19,w0,w1,w2,w4,w3],[18,21,1,6,28,4,14,15,23,24,29]),([w0,w1,w2,w4,w35,w3],[5,9,3,2,15,1,7,32,28,27,0]),([w22,w0,w1,w2,w4,w3],[1,2,4,8,3,16,6,27,10,12,7,24,0]),([w0,w1,w33,w2,w4,w3],[1,2,4,8,30,16,6,3,29,26,25,0]),([w0,w15,w1,w2,w4,w3],[17,20,12,4,9,5,28,6,14,24,1,30]),([w0,w1,w2,w4,w28,w3],[8,1,2,6,10,13,4,7,33,27,34,24])]
noncomputable def m12_D6:=(BL m12_G6x0)
set_option maxHeartbeats 0 in theorem m12_C6x0 : K false m12_T m12_t 5 m12_D5 m12_G6x0 = true := rfl
theorem m12_I6 : LevelNT false m12_T 6 m12_D6 := (LL m12_B m12_W m12_I5 m12_C6x0)
noncomputable def m12_G7x0:=[([w0,w1,w2,w4,w3],[5,9,4,2,1,3,11,6,7,10,26,24,8,25,0])]
noncomputable def m12_D7:=(BL m12_G7x0)
set_option maxHeartbeats 0 in theorem m12_C7x0 : K false m12_T m12_t 6 m12_D6 m12_G7x0 = true := rfl
theorem m12_I7 : LevelNT false m12_T 7 m12_D7 := (LL m12_B m12_W m12_I6 m12_C7x0)
theorem m12_L : LowN false m12_R m12_T 8 := lowSearchT m12_B m12_I7 48 (rfl)
def m13_T : Nat := 0xfeeefeeafeeefeeafeeefeeafeeefeea
def m13_R : List Nat := [0,1,2,3,4]
def m13_E : List (Nat × Nat × Nat) := [(0,0,1),(1,4,6),(2,2,6),(3,2,10),(4,2,18)]
theorem m13_B : baseOK m13_T m13_R m13_E = true := rfl
def m13_Z : List SliceD := []
theorem m13_Y : ∀ s ∈ m13_Z, SliceN false m13_R m13_T s := by
  intro s hs; cases hs
def m13_C : RTree (Nat × List (Nat × Nat × Nat)) := RE
def m13_t : Tabs := (0,11,m13_C.map (mkCut false m13_Z),(RN (RN (RN (RN (RL (1,2)) (RL (18,2))) (RL (10,8))) (RN (RN (RL (1,8)) (RL (12,20))) (RL (10,2)))) (RN (RN (RN (RL (1,4)) (RL (12,24))) (RL (6,2))) (RN (RL (1,16)) (RL (6,20))))),(RN (RL (6,8,4,10,2,12)) (RL (10,4,8,6,2,12))))
theorem m13_W : TabsP false m13_R m13_T m13_t := ⟨cutsGoodT m13_Y (rfl),RTree.allB_ok (rfl),RTree.allB_ok (rfl)⟩
noncomputable def m13_D4 : BTree StP := BL []
theorem m13_I4 : LevelNT false m13_T 4 m13_D4 := levelEmpty
noncomputable def m13_G5x0:=[([w0,w1,w2,w4,w3],[1,8,10,7,9,11,12,2,6,3,4,5,13])]
noncomputable def m13_D5:=(BL m13_G5x0)
set_option maxHeartbeats 0 in theorem m13_C5x0 : K false m13_T m13_t 4 m13_D4 m13_G5x0 = true := rfl
theorem m13_I5 : LevelNT false m13_T 5 m13_D5 := (LL m13_B m13_W m13_I4 m13_C5x0)
theorem m13_L : LowN false m13_R m13_T 6 := lowSearchT m13_B m13_I5 48 (rfl)
def m14_T : Nat := 0xeee8eac8eee8eac0eee8eac8eee8eac0
def m14_R : List Nat := [0,1,2,3,4,5]
def m14_E : List (Nat × Nat × Nat) := [(0,8,9),(1,4,6),(2,2,6),(3,1,9),(4,3,19),(5,3,35)]
theorem m14_B : baseOK m14_T m14_R m14_E = true := rfl
def m14_Z : List SliceD := [(0xffffffff00000000ffffffff,8,[0,1,2,3,4]),(0xffffffff00000000ffffffff00000000,8,[0,1,2,3,4]),(0xf0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f,7,[0,3,1,4,5]),(0xff00ff00ff00ff00ff00ff00ff00ff,7,[1,2,0,4,5]),(0xffff000000000000ffff000000000000,5,[0,1,2,3]),(0xaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa,6,[3,1,2,4,5]),(0xcccccccccccccccccccccccccccccccc,6,[2,0,3,4,5]),(0xaa00aa00aa00aa00aa00aa00aa00aa,5,[1,2,4,5]),(0xc0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c,5,[0,3,4,5]),(0xff00000000000000ff000000000000,4,[0,1,2]),(0xf0f0000000000000f0f000000000000,4,[0,1,3])]
theorem m14_Y : ∀ s ∈ m14_Z, SliceN false m14_R m14_T s := by
  unfold m14_Z
  simp only [List.forall_mem_cons]
  exact ⟨mkSlice (w:=0) m14_B m5_B m5_L rfl,mkSlice (w:=32) m14_B m12_B m12_L rfl,mkSlice (w:=0) m14_B m8_B m8_L rfl,mkSlice (w:=0) m14_B m8_B m8_L rfl,mkSlice (w:=48) m14_B m4_B m4_L rfl,mkSlice (w:=1) m14_B m13_B m13_L rfl,mkSlice (w:=2) m14_B m13_B m13_L rfl,mkSlice (w:=1) m14_B m7_B m7_L rfl,mkSlice (w:=2) m14_B m7_B m7_L rfl,mkSlice (w:=48) m14_B m2_B m2_L rfl,mkSlice (w:=48) m14_B m2_B m2_L rfl,by simp⟩
def m14_C : RTree (Nat × List (Nat × Nat × Nat)) := (RN (RN (RN (RN (RN (RN (RL (0,[])) (RL (1,[(0,0,4)]))) (RL (0,[(0,1,4)]))) (RN (RN (RL (8,[])) (RL (0,[(0,0,1)]))) (RL (0,[(1,2,4)])))) (RN (RN (RN (RL (6,[])) (RL (1,[(1,0,2)]))) (RL (0,[(1,1,4)]))) (RN (RL (1,[(1,0,1),(0,4,5)])) (RL (0,[(1,1,2),(0,4,5)]))))) (RN (RN (RN (RN (RL (7,[])) (RL (1,[(1,0,3)]))) (RL (1,[(0,1,4)]))) (RN (RL (10,[])) (RL (0,[(1,3,4),(0,0,5)])))) (RN (RN (RN (RL (2,[])) (RL (1,[(1,0,1)]))) (RL (1,[(1,2,3),(0,4,5)]))) (RN (RL (1,[(0,0,1),(1,2,5)])) (RL (0,[(1,0,4)])))))) (RN (RN (RN (RN (RN (RL (4,[])) (RL (0,[(1,0,3),(0,4,5)]))) (RL (0,[(1,3,4)]))) (RN (RN (RL (9,[])) (RL (1,[(0,0,1),(1,3,5)]))) (RL (0,[(1,2,4),(0,1,5)])))) (RN (RN (RN (RL (3,[])) (RL (0,[(1,0,2)]))) (RL (0,[(1,2,3)]))) (RN (RL (1,[(1,1,2),(0,4,5)])) (RL (0,[(1,1,2)]))))) (RN (RN (RN (RN (RL (5,[])) (RL (0,[(1,0,3)]))) (RL (0,[(1,1,3)]))) (RN (RL (1,[(1,0,3),(0,4,5)])) (RL (1,[(1,1,2)])))) (RN (RN (RN (RL (1,[])) (RL (1,[(0,0,1)]))) (RL (1,[(1,2,3)]))) (RN (RL (1,[(1,1,3)])) (RL (0,[(0,0,4)])))))))
def m14_t : Tabs := (42,37,m14_C.map (mkCut false m14_Z),(RN (RN (RN (RN (RN (RN (RL (9,5)) (RL (21,28))) (RL (9,40))) (RN (RL (35,3)) (RL (6,36)))) (RN (RN (RN (RL (26,24)) (RL (6,50))) (RL (9,17))) (RN (RL (6,5)) (RL (19,3))))) (RN (RN (RN (RN (RL (26,10)) (RL (6,12))) (RL (9,10))) (RN (RL (6,4)) (RL (19,17)))) (RN (RN (RL (21,20)) (RL (35,49))) (RN (RL (21,5)) (RL (21,49)))))) (RN (RN (RN (RN (RN (RL (26,18)) (RL (9,24))) (RL (9,3))) (RN (RL (6,10)) (RL (26,42)))) (RN (RN (RL (21,37)) (RL (6,18))) (RN (RL (9,12)) (RL (26,50))))) (RN (RN (RN (RN (RL (21,17)) (RL (9,49))) (RL (9,33))) (RN (RL (6,34)) (RL (35,34)))) (RN (RN (RL (6,3)) (RL (19,18))) (RN (RL (9,8)) (RL (6,2))))))),(RN (RN (RN (RN (RN (RL (26,5,24,6,18,9)) (RL (6,17,28,19,2,21))) (RL (9,50,8,35,3,26))) (RN (RN (RL (26,3,18,9,10,19)) (RL (9,18,28,19,1,26))) (RL (19,5,17,6,3,21)))) (RN (RN (RN (RL (21,10,20,9,5,26)) (RL (6,17,5,19,18,21))) (RL (6,17,20,19,2,21))) (RN (RN (RL (6,17,4,19,18,21)) (RL (21,42,17,6,37,26))) (RL (19,37,17,35,3,21))))) (RN (RN (RN (RN (RL (35,12,42,9,33,6)) (RL (21,42,20,9,37,26))) (RL (9,50,8,35,1,26))) (RN (RN (RL (6,49,4,35,3,21)) (RL (35,12,34,9,37,6))) (RL (21,3,17,6,5,19)))) (RN (RN (RN (RL (21,10,20,9,17,6)) (RL (26,5,24,6,10,21))) (RL (21,10,28,9,5,26))) (RN (RN (RL (9,18,24,19,1,26)) (RL (19,12,18,9,17,6))) (RL (19,42,18,35,3,26)))))))
theorem m14_W : TabsP false m14_R m14_T m14_t := ⟨cutsGoodT m14_Y (rfl),RTree.allB_ok (rfl),RTree.allB_ok (rfl)⟩
noncomputable def m14_D5 : BTree StP := BL []
theorem m14_I5 : LevelNT false m14_T 5 m14_D5 := levelEmpty
noncomputable def m14_G6x0:=[([w0,w1,w2,w110,w3,w5],[13,8,6,17,2,9,3,1,5,7,82,4,12,45,80]),([w0,w1,w106,w4,w3,w5],[13,14,6,2,9,32,1,3,5,82,7,20,80,45])]
noncomputable def m14_D6:=(BL m14_G6x0)
set_option maxHeartbeats 0 in theorem m14_C6x0 : K false m14_T m14_t 5 m14_D5 m14_G6x0 = true := rfl
theorem m14_I6 : LevelNT false m14_T 6 m14_D6 := (LL m14_B m14_W m14_I5 m14_C6x0)
noncomputable def m14_G7x0:=[([w0,w1,w2,w192,w4,w3,w5],[14,1,6,13,3,31,82,2,80,5,7,17,25,20,38,45]),([w0,w1,w2,w4,w80,w3,w5],[21,33,12,5,9,85,11,16,4,1,49,18,81,41,90,42]),([w0,w1,w2,w4,w111,w3,w5],[10,40,5,26,25,16,9,81,28,4,12,36,88,39,86]),([w68,w0,w1,w2,w4,w3,w5],[8,1,6,5,80,2,3,17,42,99,12,20,52,38]),([w96,w0,w1,w2,w4,w3,w5],[8,18,39,11,26,46,86,2,16,5,1,38]),([w19,w0,w1,w2,w4,w120,w5],[21,23,14,89,11,4,2,26,39,86,15,22,1]),([w0,w1,w2,w195,w4,w3,w5],[14,1,23,37,6,9,11,2,81,46,7,17,20,85,45,87]),([w157,w0,w1,w2,w4,w3,w5],[13,30,6,12,94,3,9,1,5,80,24,40,42,39]),([w158,w0,w1,w2,w4,w3,w5],[48,13,1,4,3,19,2,9,6,47,32,80,42]),([w97,w0,w1,w2,w4,w3,w5],[48,11,40,4,26,21,2,27,9,10,64,83,42,47,85]),([w0,w1,w32,w2,w4,w3,w5],[86,12,11,24,1,4,9,2,16,27,42,50,84,41]),([w0,w1,w2,w54,w4,w3,w5],[22,23,14,2,81,9,7,1,11,42,51,8,87,41]),([w0,w1,w2,w4,w34,w3,w5],[48,13,19,18,8,7,9,5,47,1,81,103,41,60,84]),([w0,w1,w2,w191,w4,w3,w5],[21,25,12,7,26,80,5,4,40,16,27,2,1,20,83,38,45]),([w0,w1,w2,w107,w4,w3,w5],[14,1,13,3,84,7,2,15,52,5,8,80,82,38])]
noncomputable def m14_G7x1:=[([w93,w0,w1,w2,w4,w3,w5],[8,1,6,17,5,9,82,7,13,2,3,4,12,20,45,80,0]),([w0,w98,w1,w2,w4,w3,w5],[8,18,6,82,7,3,25,41,4,83,1,12,20,39,38]),([w0,w164,w1,w2,w4,w3,w5],[18,8,6,97,7,3,9,31,2,5,41,16,1,20,39,38,85]),([w0,w99,w1,w2,w4,w3,w5],[8,39,1,16,6,40,2,89,4,11,38]),([w0,w1,w32,w2,w4,w5],[1,50,3,11,4,24,42,41,9,15,10,16,2,27,86,84,92]),([w0,w1,w2,w54,w4,w5],[8,1,17,23,51,3,15,2,42,7,9,81,11,22,10,66,84,100,95]),([w0,w15,w1,w2,w4,w84,w5],[22,14,23,83,2,28,11,21,4,6,39,3,24,10,81,85]),([w0,w100,w1,w2,w4,w3,w5],[48,13,1,6,16,10,2,82,8,3,41,47,38]),([w0,w1,w2,w4,w80,w5],[40,16,25,12,3,49,5,4,15,9,1,33,18,21,81,91,71,96]),([w19,w0,w15,w1,w2,w4,w5],[81,23,2,17,4,22,6,11,21,26,41,19,1,12,20,85,89]),([w0,w1,w2,w4,w60,w3,w5],[8,93,15,19,5,25,3,79,7,4,10,18,83,82,38]),([w0,w1,w2,w4,w206,w3,w5],[22,1,7,5,83,6,46,2,17,11,8,24,12,20,80,38,45]),([w0,w1,w2,w4,w207,w3,w5],[10,6,19,85,5,30,25,3,7,82,17,12,38,45]),([w0,w50,w1,w2,w4,w3,w5],[19,94,10,6,23,31,3,21,27,46,7,17,20,39,38,83]),([w0,w168,w1,w2,w4,w3,w5],[47,14,46,1,22,2,6,24,4,63,80,41,39,89]),([w95,w0,w1,w2,w4,w3,w5],[8,6,30,5,102,18,7,3,11,4,40,84,39,10,12,38,42,88])]
noncomputable def m14_D7:=(BN (BL m14_G7x0) (BL m14_G7x1))
set_option maxHeartbeats 0 in theorem m14_C7x0 : K false m14_T m14_t 6 m14_D6 m14_G7x0 = true := rfl
set_option maxHeartbeats 0 in theorem m14_C7x1 : K false m14_T m14_t 6 m14_D6 m14_G7x1 = true := rfl
theorem m14_I7 : LevelNT false m14_T 7 m14_D7 := (LN (LL m14_B m14_W m14_I6 m14_C7x0) (LL m14_B m14_W m14_I6 m14_C7x1))
noncomputable def m14_G8x0:=[([w0,w1,w2,w4,w35,w3,w5],[13,14,29,61,43,27,15,24,10,46,3,40,59,47,1,5,81,82,44,48,92,0]),([w0,w1,w2,w4,w3,w82,w5],[40,39,34,11,32,5,6,2,1,4,68,29,87,44,43,0]),([w0,w1,w2,w4,w28,w3,w5],[46,6,17,30,35,4,43,57,7,10,18,3,12,40,53,88,0]),([w0,w15,w1,w2,w4,w3,w5],[22,14,1,56,24,2,9,23,46,35,85,15,4,10,81,54,41,43,83,0]),([w0,w1,w2,w4,w61,w3,w5],[41,25,12,18,3,73,43,4,16,5,15,1,72,21,81,91,44,90,0]),([w19,w0,w1,w2,w4,w3,w5],[21,10,5,70,4,9,19,40,11,2,88,3,27,34,14,28,1,81,69,42,44,80,0]),([w0,w1,w2,w4,w3,w83,w5],[46,39,1,16,5,8,26,7,23,2,58,10,29,90,44,43,0]),([w0,w1,w2,w108,w4,w3,w5],[40,14,5,6,8,74,2,44,1,3,11,75,4,85,84,0]),([w22,w0,w1,w2,w4,w3,w5],[8,18,77,3,13,7,15,19,5,93,9,2,29,4,1,80,78,10,84,83,44,43,39,82,0]),([w0,w1,w33,w2,w4,w3,w5],[41,10,76,13,2,3,15,19,42,9,4,1,24,27,98,44,43,38,84,92,0]),([w0,w1,w2,w4,w3,w84,w5],[48,13,10,19,2,43,26,8,21,28,55,39,40,45,83,0]),([w0,w1,w2,w39,w4,w3,w5],[42,1,17,8,15,65,11,7,3,44,2,9,10,22,101,67,43,95,91,87,0]),([w0,w1,w2,w4,w3,w120,w5],[47,14,13,1,44,2,6,4,62,22,23,46,39,45,80,0])]
noncomputable def m14_D8:=(BL m14_G8x0)
set_option maxHeartbeats 0 in theorem m14_C8x0 : K false m14_T m14_t 7 m14_D7 m14_G8x0 = true := rfl
theorem m14_I8 : LevelNT false m14_T 8 m14_D8 := (LL m14_B m14_W m14_I7 m14_C8x0)
noncomputable def m14_G9x0:=[([w0,w1,w2,w4,w3,w5],[13,8,1,3,45,7,15,5,19,2,4,44,43,38,10,0])]
noncomputable def m14_D9:=(BL m14_G9x0)
set_option maxHeartbeats 0 in theorem m14_C9x0 : K false m14_T m14_t 8 m14_D8 m14_G9x0 = true := rfl
theorem m14_I9 : LevelNT false m14_T 9 m14_D9 := (LL m14_B m14_W m14_I8 m14_C9x0)
theorem m14_L : LowN false m14_R m14_T 10 := lowSearchT m14_B m14_I9 47 (rfl)
def m15_T : Nat := 0xe888a888e888a888e888a888e888a888
def m15_R : List Nat := [0,1,2,3,4]
def m15_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,9,13),(3,5,13),(4,14,30)]
theorem m15_B : baseOK m15_T m15_R m15_E = true := rfl
def m15_Z : List SliceD := [(0xf0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0,5,[0,1,3,4])]
theorem m15_Y : ∀ s ∈ m15_Z, SliceN false m15_R m15_T s := by
  unfold m15_Z
  simp only [List.forall_mem_cons]
  exact ⟨mkSlice (w:=4) m15_B m6_B m6_L rfl,by simp⟩
def m15_C : RTree (Nat × List (Nat × Nat × Nat)) := (RL (0,[]))
def m15_t : Tabs := (1,0,m15_C.map (mkCut false m15_Z),RE,RE)
theorem m15_W : TabsP false m15_R m15_T m15_t := ⟨cutsGoodT m15_Y (rfl),RTree.allB_ok (rfl),RTree.allB_ok (rfl)⟩
noncomputable def m15_D4 : BTree StP := BL []
theorem m15_I4 : LevelNT false m15_T 4 m15_D4 := levelEmpty
noncomputable def m15_G5x0:=[([w0,w1,w2,w4,w3],[1])]
noncomputable def m15_D5:=(BL m15_G5x0)
set_option maxHeartbeats 0 in theorem m15_C5x0 : K false m15_T m15_t 4 m15_D4 m15_G5x0 = true := rfl
theorem m15_I5 : LevelNT false m15_T 5 m15_D5 := (LL m15_B m15_W m15_I4 m15_C5x0)
theorem m15_L : LowN false m15_R m15_T 6 := lowSearchT m15_B m15_I5 48 (rfl)
def m16_T : Nat := 0xe8e8e8a8e8e8e8a8e8e8e8a8e8e8e8a8
def m16_R : List Nat := [0,1,2,3,4]
def m16_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,1,5),(3,6,14),(4,6,22)]
theorem m16_B : baseOK m16_T m16_R m16_E = true := rfl
def m16_Z : List SliceD := [(0xffff0000ffff0000ffff0000ffff,5,[0,1,2,3])]
theorem m16_Y : ∀ s ∈ m16_Z, SliceN false m16_R m16_T s := by
  unfold m16_Z
  simp only [List.forall_mem_cons]
  exact ⟨mkSlice (w:=0) m16_B m6_B m6_L rfl,by simp⟩
def m16_C : RTree (Nat × List (Nat × Nat × Nat)) := (RL (0,[]))
def m16_t : Tabs := (1,0,m16_C.map (mkCut false m16_Z),RE,RE)
theorem m16_W : TabsP false m16_R m16_T m16_t := ⟨cutsGoodT m16_Y (rfl),RTree.allB_ok (rfl),RTree.allB_ok (rfl)⟩
noncomputable def m16_D4 : BTree StP := BL []
theorem m16_I4 : LevelNT false m16_T 4 m16_D4 := levelEmpty
noncomputable def m16_G5x0:=[([w0,w1,w2,w4,w3],[1])]
noncomputable def m16_D5:=(BL m16_G5x0)
set_option maxHeartbeats 0 in theorem m16_C5x0 : K false m16_T m16_t 4 m16_D4 m16_G5x0 = true := rfl
theorem m16_I5 : LevelNT false m16_T 5 m16_D5 := (LL m16_B m16_W m16_I4 m16_C5x0)
theorem m16_L : LowN false m16_R m16_T 6 := lowSearchT m16_B m16_I5 48 (rfl)
def m17_T : Nat := 0xe8e8e888e8a8c888e8e8e888e8a8c888
def m17_R : List Nat := [0,1,2,3,4,5]
def m17_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,10,14),(3,6,14),(4,5,21),(5,13,45)]
theorem m17_B : baseOK m17_T m17_R m17_E = true := rfl
def m17_Z : List SliceD := [(0xf0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0,8,[0,1,3,4,5]),(0xff00ff00ff00ff00ff00ff00ff00ff,6,[0,1,2,4,5]),(0xff00ff00ff00ff00ff00ff00ff00ff00,6,[1,0,2,4,5]),(0xff00000000000000ff000000,4,[0,1,2]),(0xff00000000000000ff00000000000000,4,[0,1,2]),(0xffff0000ffff0000ffff0000ffff,6,[1,0,2,3,5]),(0xff000000ff000000ff000000ff00,5,[1,0,2,5]),(0xff000000ff000000ff000000ff0000,5,[0,1,2,5])]
theorem m17_Y : ∀ s ∈ m17_Z, SliceN false m17_R m17_T s := by
  unfold m17_Z
  simp only [List.forall_mem_cons]
  exact ⟨mkSlice (w:=4) m17_B m12_B m12_L rfl,mkSlice (w:=0) m17_B m15_B m15_L rfl,mkSlice (w:=8) m17_B m16_B m16_L rfl,mkSlice (w:=24) m17_B m2_B m2_L rfl,mkSlice (w:=56) m17_B m2_B m2_L rfl,mkSlice (w:=0) m17_B m15_B m15_L rfl,mkSlice (w:=8) m17_B m6_B m6_L rfl,mkSlice (w:=16) m17_B m6_B m6_L rfl,by simp⟩
def m17_C : RTree (Nat × List (Nat × Nat × Nat)) := (RN (RN (RN (RN (RN (RN (RL (4,[])) (RL (0,[(0,1,2),(1,4,5)]))) (RL (0,[(1,1,2),(0,4,5)]))) (RN (RN (RL (0,[])) (RL (0,[(0,0,3),(1,4,5)]))) (RL (0,[(1,2,3)])))) (RN (RN (RN (RL (1,[])) (RL (0,[(0,0,4)]))) (RL (0,[(0,1,4)]))) (RN (RL (0,[(1,0,1),(0,3,5)])) (RL (0,[(0,3,4)]))))) (RN (RN (RN (RN (RL (2,[])) (RL (0,[(1,0,4),(0,3,5)]))) (RL (0,[(0,1,3)]))) (RN (RN (RL (0,[(1,0,1),(0,2,5)])) (RL (0,[(1,0,2)]))) (RL (0,[(0,2,4),(1,5,3)])))) (RN (RN (RN (RL (7,[])) (RL (0,[(1,0,3)]))) (RL (0,[(1,1,4),(0,2,5)]))) (RN (RL (0,[(0,0,1),(1,3,5)])) (RL (0,[(1,1,2)])))))) (RN (RN (RN (RN (RN (RL (3,[])) (RL (0,[(0,1,2),(1,5,3)]))) (RL (0,[(1,3,4)]))) (RN (RN (RL (0,[(1,0,1)])) (RL (0,[(0,0,3),(1,5,2)]))) (RL (0,[(0,2,4)])))) (RN (RN (RN (RL (5,[])) (RL (0,[(1,0,3),(0,4,5)]))) (RL (0,[(1,1,4)]))) (RN (RL (0,[(0,0,1),(1,4,5)])) (RL (0,[(0,3,4),(1,5,2)]))))) (RN (RN (RN (RN (RL (6,[])) (RL (0,[(1,0,4)]))) (RL (0,[(1,1,3)]))) (RN (RN (RL (0,[(1,0,1),(0,4,5)])) (RL (0,[(0,0,2)]))) (RL (0,[(1,2,4)])))) (RN (RN (RN (RL (0,[(0,0,1)])) (RL (0,[(0,0,3)]))) (RL (0,[(0,2,3),(1,5,4)]))) (RN (RL (0,[(0,0,1),(1,5,2)])) (RL (0,[(0,1,2)])))))))
def m17_t : Tabs := (44,34,m17_C.map (mkCut false m17_Z),(RN (RN (RN (RN (RN (RN (RL (14,10)) (RL (54,60))) (RL (21,13))) (RN (RL (3,9)) (RL (14,38)))) (RN (RN (RL (14,22)) (RL (45,44))) (RN (RL (3,42)) (RL (14,44))))) (RN (RN (RN (RL (45,37)) (RL (54,52))) (RN (RL (3,10)) (RL (21,28)))) (RN (RN (RL (21,20)) (RL (21,37))) (RN (RL (3,33)) (RL (3,25)))))) (RN (RN (RN (RN (RN (RL (21,17)) (RL (3,50))) (RL (21,22))) (RN (RL (14,12)) (RL (54,50)))) (RN (RN (RL (54,22)) (RL (3,18))) (RN (RL (14,13)) (RL (3,37))))) (RN (RN (RN (RL (54,38)) (RL (3,17))) (RN (RL (21,5)) (RL (21,52)))) (RN (RN (RL (45,13)) (RL (45,41))) (RN (RL (14,6)) (RL (3,38))))))),(RN (RN (RN (RN (RL (14,25,13,3,10,21)) (RL (14,37,44,3,6,45))) (RL (45,22,44,21,13,54))) (RN (RN (RL (45,22,44,21,37,14)) (RL (21,38,52,3,5,54))) (RL (54,13,38,21,22,45)))) (RN (RN (RN (RL (45,22,37,14,13,54)) (RL (21,10,20,3,17,14))) (RL (21,38,22,3,5,54))) (RN (RN (RL (54,13,52,14,38,21)) (RL (54,13,52,3,22,45))) (RL (21,10,22,3,17,14))))))
theorem m17_W : TabsP false m17_R m17_T m17_t := ⟨cutsGoodT m17_Y (rfl),RTree.allB_ok (rfl),RTree.allB_ok (rfl)⟩
noncomputable def m17_D4 : BTree StP := BL []
theorem m17_I4 : LevelNT false m17_T 4 m17_D4 := levelEmpty
noncomputable def m17_G5x0:=[([w0,w1,w101,w102,w5],[14,13,3,6,2,5,4,8,18,84,80])]
noncomputable def m17_D5:=(BL m17_G5x0)
set_option maxHeartbeats 0 in theorem m17_C5x0 : K false m17_T m17_t 4 m17_D4 m17_G5x0 = true := rfl
theorem m17_I5 : LevelNT false m17_T 5 m17_D5 := (LL m17_B m17_W m17_I4 m17_C5x0)
noncomputable def m17_G6x0:=[([w0,w1,w23,w32,w4,w5],[13,17,14,2,6,3,1,4,8,5,18,20,15,80]),([w0,w1,w23,w52,w4,w3],[13,14,2,5,6,12,1,8,20,18,3,4,15,80,79]),([w0,w1,w177,w23,w4,w3],[32,30,5,17,6,8,1,2,3,4,14,18,11,20,80]),([w0,w9,w1,w2,w40,w3],[11,35,1,2,16,7,4,33,36,38,79,83]),([w19,w0,w1,w2,w4,w118],[20,35,1,2,16,80,3,10,12,36]),([w69,w0,w1,w2,w4,w116],[36,15,1,2,16,8,10,89,35,28,12]),([w0,w1,w44,w32,w2,w5],[13,17,14,2,6,3,1,4,8,5,18,20,15,80]),([w0,w1,w44,w52,w2,w3],[13,17,14,6,2,3,1,8,4,7,16,15,80]),([w0,w1,w32,w52,w2,w4],[13,9,12,6,1,2,3,18,8,4,16,10,80,15,36]),([w0,w1,w102,w23,w4,w5],[13,14,5,6,17,24,3,4,1,8,18,15,80,84,0]),([w0,w1,w101,w23,w3,w5],[14,13,4,8,5,2,3,6,18,26,12,20,84,80,0]),([w0,w8,w1,w2,w26,w3],[13,36,2,1,12,7,6,87,29,16,35]),([w0,w1,w23,w44,w3,w5],[13,17,14,2,6,3,1,4,8,5,18,20,15,80])]
noncomputable def m17_D6:=(BL m17_G6x0)
set_option maxHeartbeats 0 in theorem m17_C6x0 : K false m17_T m17_t 5 m17_D5 m17_G6x0 = true := rfl
theorem m17_I6 : LevelNT false m17_T 6 m17_D6 := (LL m17_B m17_W m17_I5 m17_C6x0)
noncomputable def m17_G7x0:=[([w0,w1,w2,w111,w3,w5],[36,9,26,76,16,10,3,35,27,11,1,2,4,40,80,37]),([w96,w0,w1,w2,w4,w3,w5],[36,20,1,5,2,8,10,4,80,3,35]),([w159,w0,w1,w2,w4,w3,w5],[35,15,1,18,4,5,10,24,6,3,12,82,2,36,87]),([w0,w1,w2,w3,w223,w5],[36,9,64,11,16,10,1,2,3,23,35,7,40,37,81,79]),([w97,w0,w1,w2,w4,w3,w5],[36,9,1,2,16,82,38,35,10,41,79,37]),([w0,w1,w2,w26,w3,w5],[35,9,7,1,4,57,5,2,12,3,19,11,6,81,86,0]),([w0,w1,w2,w4,w3,w237],[36,9,7,1,5,58,8,11,2,6,10,38,80,39]),([w0,w1,w2,w4,w3,w222],[36,9,7,1,11,2,16,10,35,38,83,41,37,79,90]),([w0,w1,w2,w4,w3,w229],[35,9,11,1,21,5,75,8,2,6,10,3,80,40]),([w0,w1,w181,w2,w4,w3,w5],[11,31,5,8,2,80,3,6,21,1,81,22,24,83,36,40]),([w0,w1,w183,w2,w4,w3,w5],[36,13,6,2,1,12,7,15,89,4,5,3,82,44,39])]
noncomputable def m17_G7x1:=[([w0,w1,w44,w33,w2,w3,w5],[17,1,6,13,9,79,18,14,3,2,4,45,0]),([w0,w1,w180,w2,w4,w3,w5],[5,20,34,2,6,23,1,10,38,80,8,3,15,36]),([w0,w1,w182,w2,w4,w3,w5],[36,15,8,1,5,2,10,13,87,4,3,81,44,40]),([w0,w1,w23,w33,w4,w3,w5],[5,8,4,79,1,18,15,14,11,2,3,6,80,0]),([w0,w99,w1,w2,w4,w3,w5],[36,22,6,2,14,3,80,12,7,1,5,35,42]),([w0,w169,w1,w2,w4,w3,w5],[35,13,2,14,3,7,12,1,5,84,4,42,36]),([w0,w1,w32,w2,w4,w5],[9,11,47,40,6,2,8,21,16,3,4,79,12,10,1,15,37,81,83]),([w0,w1,w52,w2,w4,w3],[36,13,6,10,2,3,46,8,1,5,7,4,12,80]),([w0,w100,w1,w2,w4,w3,w5],[36,11,2,1,3,81,35,38,7,41,79,37]),([w19,w0,w1,w2,w4,w82,w5],[36,20,1,2,16,80,3,10,35,4,0]),([w0,w1,w44,w2,w3,w5],[13,9,5,2,19,8,45,4,12,6,79,3,1,7,88,39,80]),([w0,w1,w2,w4,w116,w5],[35,9,11,1,21,2,16,8,69,4,10,3,38,37,82,79,0]),([w0,w1,w2,w4,w3,w125],[35,9,7,1,2,4,67,17,6,19,11,37,85,39]),([w0,w1,w2,w4,w3,w118],[36,9,6,7,1,11,2,3,72,12,5,10,40,80,0])]
noncomputable def m17_G7x2:=[([w0,w1,w2,w4,w117,w5],[36,14,49,16,1,2,4,3,12,35,22,37,79]),([w22,w0,w1,w2,w4,w117,w5],[5,8,2,81,14,3,6,21,1,17,4,35,7,19,49]),([w0,w1,w2,w4,w3,w122],[35,14,2,13,6,3,48,1,12,5,4,8,80]),([w22,w0,w1,w2,w4,w3,w122],[5,2,17,6,14,21,81,3,1,4,8,35,7,19,48]),([w0,w8,w1,w2,w4,w3,w29],[36,13,2,12,1,7,6,87,3,5,29,35,0])]
noncomputable def m17_G7x3:=[([w0,w1,w23,w4,w3,w5],[13,17,14,2,6,3,1,79,4,8,5,18,20,80,15,84,35,0]),([w0,w1,w188,w4,w3,w5],[36,9,7,1,5,11,2,10,35,38,83,41,79,90]),([w0,w1,w32,w33,w2,w4,w5],[5,2,8,13,14,4,79,1,18,15,3,6,47,0]),([w0,w1,w52,w33,w2,w4,w3],[5,2,13,12,14,6,79,1,3,18,4,46,0]),([w69,w0,w1,w2,w4,w3,w123],[36,15,1,5,2,10,8,89,4,28,12,35,0])]
noncomputable def m17_G7x4:=[([w0,w98,w1,w2,w4,w3,w5],[36,11,2,19,12,1,6,7,83,4,35,39,37,79,88]),([w0,w1,w178,w2,w4,w3,w5],[79,1,9,4,6,19,3,17,2,13,82,8,26,39,83]),([w0,w15,w1,w2,w4,w83,w5],[35,22,2,3,80,21,36,4,1,24,12,41,38]),([w0,w43,w1,w2,w4,w3,w5],[36,11,2,1,25,9,7,84,4,35,38,37,39,79,82]),([w0,w172,w1,w2,w4,w3,w5],[36,13,1,5,9,81,7,3,12,35,41,79,43]),([w0,w1,w2,w60,w3,w5],[13,5,50,17,9,6,1,3,79,4,8,2,19,7,88]),([w22,w0,w1,w2,w60,w3,w5],[17,1,6,81,21,14,3,2,4,7,8,16,19,35,50]),([w94,w0,w1,w2,w61,w3,w5],[36,9,26,4,19,3,27,12,82,1,11,2,16,35,37,79,88]),([w0,w1,w2,w4,w221,w5],[36,19,11,24,12,68,4,7,9,1,2,35,3,39,80,37]),([w0,w9,w1,w2,w28,w3,w5],[36,11,2,1,4,85,7,3,35,38,0]),([w0,w1,w2,w4,w40,w3],[36,9,7,1,51,16,11,2,35,38,10,85,37,41,0]),([w0,w1,w2,w4,w224,w5],[36,9,61,11,4,10,1,2,12,25,35,7,39,37,82,79]),([w0,w1,w179,w2,w4,w3,w5],[13,79,1,4,7,9,6,2,14,5,8,39,84,40,36]),([w95,w0,w1,w2,w4,w3,w5],[36,9,1,85,4,7,16,35,10,2,37,42,38]),([w160,w0,w1,w2,w4,w3,w5],[36,9,1,16,80,4,7,35,3,2,43,37,38]),([w161,w0,w1,w2,w4,w3,w5],[36,20,1,5,2,87,10,11,3,23,35,40,81,86])]
noncomputable def m17_D7:=(BN (BL m17_G7x0) (BN (BL m17_G7x1) (BN (BL m17_G7x2) (BN (BL m17_G7x3) (BL m17_G7x4)))))
set_option maxHeartbeats 0 in theorem m17_C7x0 : K false m17_T m17_t 6 m17_D6 m17_G7x0 = true := rfl
set_option maxHeartbeats 0 in theorem m17_C7x1 : K false m17_T m17_t 6 m17_D6 m17_G7x1 = true := rfl
set_option maxHeartbeats 0 in theorem m17_C7x2 : K false m17_T m17_t 6 m17_D6 m17_G7x2 = true := rfl
set_option maxHeartbeats 0 in theorem m17_C7x3 : K false m17_T m17_t 6 m17_D6 m17_G7x3 = true := rfl
set_option maxHeartbeats 0 in theorem m17_C7x4 : K false m17_T m17_t 6 m17_D6 m17_G7x4 = true := rfl
theorem m17_I7 : LevelNT false m17_T 7 m17_D7 := (LN (LL m17_B m17_W m17_I6 m17_C7x0) (LN (LL m17_B m17_W m17_I6 m17_C7x1) (LN (LL m17_B m17_W m17_I6 m17_C7x2) (LN (LL m17_B m17_W m17_I6 m17_C7x3) (LL m17_B m17_W m17_I6 m17_C7x4)))))
noncomputable def m17_G8x0:=[([w0,w9,w1,w2,w4,w3,w5],[41,13,1,9,8,19,17,66,3,6,7,86,2,4,35,83,0]),([w0,w1,w2,w4,w3,w82,w5],[36,5,10,6,9,1,2,22,73,3,12,7,35,80,0]),([w0,w1,w2,w4,w28,w3,w5],[36,7,9,1,4,2,65,12,16,35,10,11,37,85,0]),([w0,w1,w2,w4,w3,w5,w29],[35,7,15,1,4,2,5,56,12,3,19,11,6,81,86,0]),([w0,w15,w1,w2,w4,w3,w5],[38,22,2,6,10,5,53,8,20,23,35,7,1,3,79,81,0]),([w0,w8,w1,w2,w4,w3,w5],[36,13,25,15,55,4,12,10,1,2,7,8,3,5,81,79,0]),([w0,w1,w2,w4,w61,w3,w5],[36,19,11,6,2,12,77,1,4,3,27,9,26,35,37,85,0]),([w19,w0,w1,w2,w4,w3,w5],[38,20,2,6,22,21,5,74,8,4,35,10,1,3,79,80,0]),([w69,w0,w1,w2,w4,w3,w5],[36,15,23,13,71,5,3,10,1,2,4,7,6,82,79,0]),([w0,w1,w2,w4,w3,w83,w5],[36,21,20,5,8,1,54,19,2,4,3,11,24,80,41,35,0]),([w0,w1,w2,w4,w3,w5,w123],[35,10,13,2,3,1,5,70,4,12,21,9,8,82,79,0]),([w22,w0,w1,w2,w4,w3,w5],[5,8,2,4,42,18,6,14,3,1,17,81,21,19,82,36,83,80,39,40,35,0]),([w0,w1,w33,w2,w4,w3,w5],[5,2,8,4,13,14,44,79,6,17,3,1,18,20,15,36,86,39,40,35,80,0]),([w0,w1,w2,w17,w4,w3,w5],[35,9,7,1,4,60,2,12,5,36,10,11,25,39,82,79,0]),([w0,w1,w2,w79,w4,w3,w5],[36,9,7,1,38,2,5,10,11,35,80,41,0]),([w0,w1,w2,w4,w81,w3,w5],[35,9,7,1,5,63,11,2,3,23,36,10,38,81,79,0]),([w0,w1,w2,w4,w3,w84,w5],[36,9,11,59,5,10,1,2,38,35,7,41,83,79,0]),([w0,w1,w2,w4,w3,w5,w65],[36,9,7,1,4,2,62,12,25,35,10,11,3,37,82,79,0]),([w0,w1,w2,w4,w3,w5,w240],[36,9,5,1,52,11,10,2,23,3,35,7,4,81,79,0]),([w94,w0,w1,w2,w4,w3,w5],[39,9,17,1,8,7,4,78,6,35,11,5,79,10,2,25,82,0])]
noncomputable def m17_D8:=(BL m17_G8x0)
set_option maxHeartbeats 0 in theorem m17_C8x0 : K false m17_T m17_t 7 m17_D7 m17_G8x0 = true := rfl
theorem m17_I8 : LevelNT false m17_T 8 m17_D8 := (LL m17_B m17_W m17_I7 m17_C8x0)
noncomputable def m17_G9x0:=[([w0,w1,w2,w4,w3,w5],[13,17,9,1,6,43,3,19,8,5,4,2,7,0])]
noncomputable def m17_D9:=(BL m17_G9x0)
set_option maxHeartbeats 0 in theorem m17_C9x0 : K false m17_T m17_t 8 m17_D8 m17_G9x0 = true := rfl
theorem m17_I9 : LevelNT false m17_T 9 m17_D9 := (LL m17_B m17_W m17_I8 m17_C9x0)
theorem m17_L : LowN false m17_R m17_T 10 := lowSearchT m17_B m17_I9 47 (rfl)
def m18_T : Nat := 0xe8e8e8a8e8c8e888e8e8e8a8e8c8e888
def m18_R : List Nat := [0,1,2,3,4,5]
def m18_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,9,13),(3,5,13),(4,6,22),(5,5,37)]
theorem m18_B : baseOK m18_T m18_R m18_E = true := rfl
def m18_Z : List SliceD := [(0xffff0000ffff0000ffff0000ffff,7,[0,1,2,3,5])]
theorem m18_Y : ∀ s ∈ m18_Z, SliceN false m18_R m18_T s := by
  unfold m18_Z
  simp only [List.forall_mem_cons]
  exact ⟨mkSlice (w:=0) m18_B m8_B m8_L rfl,by simp⟩
def m18_C : RTree (Nat × List (Nat × Nat × Nat)) := (RL (0,[]))
def m18_t : Tabs := (1,0,m18_C.map (mkCut false m18_Z),RE,RE)
theorem m18_W : TabsP false m18_R m18_T m18_t := ⟨cutsGoodT m18_Y (rfl),RTree.allB_ok (rfl),RTree.allB_ok (rfl)⟩
noncomputable def m18_D6 : BTree StP := BL []
theorem m18_I6 : LevelNT false m18_T 6 m18_D6 := levelEmpty
noncomputable def m18_G7x0:=[([w0,w1,w2,w4,w3,w5],[1])]
noncomputable def m18_D7:=(BL m18_G7x0)
set_option maxHeartbeats 0 in theorem m18_C7x0 : K false m18_T m18_t 6 m18_D6 m18_G7x0 = true := rfl
theorem m18_I7 : LevelNT false m18_T 7 m18_D7 := (LL m18_B m18_W m18_I6 m18_C7x0)
theorem m18_L : LowN false m18_R m18_T 8 := lowSearchT m18_B m18_I7 47 (rfl)
def m19_T : Nat := 0xeaaae888eaaae888eaaae888eaaae888
def m19_R : List Nat := [0,1,2,3,4]
def m19_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,9,13),(3,5,13),(4,1,17)]
theorem m19_B : baseOK m19_T m19_R m19_E = true := rfl
def m19_Z : List SliceD := [(0xf0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0,5,[0,1,3,4])]
theorem m19_Y : ∀ s ∈ m19_Z, SliceN false m19_R m19_T s := by
  unfold m19_Z
  simp only [List.forall_mem_cons]
  exact ⟨mkSlice (w:=4) m19_B m7_B m7_L rfl,by simp⟩
def m19_C : RTree (Nat × List (Nat × Nat × Nat)) := (RL (0,[]))
def m19_t : Tabs := (1,0,m19_C.map (mkCut false m19_Z),RE,RE)
theorem m19_W : TabsP false m19_R m19_T m19_t := ⟨cutsGoodT m19_Y (rfl),RTree.allB_ok (rfl),RTree.allB_ok (rfl)⟩
noncomputable def m19_D4 : BTree StP := BL []
theorem m19_I4 : LevelNT false m19_T 4 m19_D4 := levelEmpty
noncomputable def m19_G5x0:=[([w0,w1,w2,w4,w3],[1])]
noncomputable def m19_D5:=(BL m19_G5x0)
set_option maxHeartbeats 0 in theorem m19_C5x0 : K false m19_T m19_t 4 m19_D4 m19_G5x0 = true := rfl
theorem m19_I5 : LevelNT false m19_T 5 m19_D5 := (LL m19_B m19_W m19_I4 m19_C5x0)
theorem m19_L : LowN false m19_R m19_T 6 := lowSearchT m19_B m19_I5 48 (rfl)
def m20_T : Nat := 0xe888a888e888a000e888a888e888a000
def m20_R : List Nat := [0,1,2,3,4,5]
def m20_E : List (Nat × Nat × Nat) := [(0,12,13),(1,17,19),(2,9,13),(3,5,13),(4,3,19),(5,3,35)]
theorem m20_B : baseOK m20_T m20_R m20_E = true := rfl
def m20_Z : List SliceD := [(0xf0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0,7,[0,3,1,4,5])]
theorem m20_Y : ∀ s ∈ m20_Z, SliceN false m20_R m20_T s := by
  unfold m20_Z
  simp only [List.forall_mem_cons]
  exact ⟨mkSlice (w:=4) m20_B m8_B m8_L rfl,by simp⟩
def m20_C : RTree (Nat × List (Nat × Nat × Nat)) := (RL (0,[]))
def m20_t : Tabs := (1,0,m20_C.map (mkCut false m20_Z),RE,RE)
theorem m20_W : TabsP false m20_R m20_T m20_t := ⟨cutsGoodT m20_Y (rfl),RTree.allB_ok (rfl),RTree.allB_ok (rfl)⟩
noncomputable def m20_D6 : BTree StP := BL []
theorem m20_I6 : LevelNT false m20_T 6 m20_D6 := levelEmpty
noncomputable def m20_G7x0:=[([w0,w1,w2,w4,w3,w5],[1])]
noncomputable def m20_D7:=(BL m20_G7x0)
set_option maxHeartbeats 0 in theorem m20_C7x0 : K false m20_T m20_t 6 m20_D6 m20_G7x0 = true := rfl
theorem m20_I7 : LevelNT false m20_T 7 m20_D7 := (LL m20_B m20_W m20_I6 m20_C7x0)
theorem m20_L : LowN false m20_R m20_T 8 := lowSearchT m20_B m20_I7 47 (rfl)
def m21_T : Nat := 0xe8a8c888e0a0c000e8a8c888e0a0c000
def m21_R : List Nat := [0,1,2,3,4,5]
def m21_E : List (Nat × Nat × Nat) := [(0,20,21),(1,12,14),(2,10,14),(3,6,14),(4,5,21),(5,3,35)]
theorem m21_B : baseOK m21_T m21_R m21_E = true := rfl
def m21_Z : List SliceD := []
theorem m21_Y : ∀ s ∈ m21_Z, SliceN false m21_R m21_T s := by
  intro s hs; cases hs
def m21_C : RTree (Nat × List (Nat × Nat × Nat)) := RE
def m21_t : Tabs := (0,12,m21_C.map (mkCut false m21_Z),(RN (RN (RN (RN (RL (14,13)) (RL (14,42))) (RL (14,7))) (RN (RN (RL (35,34)) (RL (14,38))) (RL (35,33)))) (RN (RN (RN (RL (21,22)) (RL (14,22))) (RL (21,17))) (RN (RN (RL (14,11)) (RL (21,37))) (RL (14,28))))),(RN (RN (RL (14,49,12,35,10,21)) (RL (35,28,34,21,33,14))) (RL (21,42,20,35,17,14))))
theorem m21_W : TabsP false m21_R m21_T m21_t := ⟨cutsGoodT m21_Y (rfl),RTree.allB_ok (rfl),RTree.allB_ok (rfl)⟩
noncomputable def m21_D5 : BTree StP := BL []
theorem m21_I5 : LevelNT false m21_T 5 m21_D5 := levelEmpty
noncomputable def m21_G6x0:=[([w0,w1,w2,w4,w3,w5],[1,4,12,5,2,7,3,13,6,14,8,9,10,11,15])]
noncomputable def m21_D6:=(BL m21_G6x0)
set_option maxHeartbeats 0 in theorem m21_C6x0 : K false m21_T m21_t 5 m21_D5 m21_G6x0 = true := rfl
theorem m21_I6 : LevelNT false m21_T 6 m21_D6 := (LL m21_B m21_W m21_I5 m21_C6x0)
theorem m21_L : LowN false m21_R m21_T 7 := lowSearchT m21_B m21_I6 47 (rfl)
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
noncomputable def m22_G5x0:=[([w0,w1,w2,w4,w3],[5,6,7,4,3,2,1,8,9,10])]
noncomputable def m22_D5:=(BL m22_G5x0)
set_option maxHeartbeats 0 in theorem m22_C5x0 : K false m22_T m22_t 4 m22_D4 m22_G5x0 = true := rfl
theorem m22_I5 : LevelNT false m22_T 5 m22_D5 := (LL m22_B m22_W m22_I4 m22_C5x0)
theorem m22_L : LowN false m22_R m22_T 6 := lowSearchT m22_B m22_I5 48 (rfl)
def m23_T : Nat := 0xeeeaeaeaeec8eac0eeeaeaeaeec8eac0
def m23_R : List Nat := [0,1,2,3,4,5]
def m23_E : List (Nat × Nat × Nat) := [(0,8,9),(1,4,6),(2,2,6),(3,1,9),(4,3,19),(5,1,33)]
theorem m23_B : baseOK m23_T m23_R m23_E = true := rfl
def m23_Z : List SliceD := []
theorem m23_Y : ∀ s ∈ m23_Z, SliceN false m23_R m23_T s := by
  intro s hs; cases hs
def m23_C : RTree (Nat × List (Nat × Nat × Nat)) := RE
def m23_t : Tabs := (0,14,m23_C.map (mkCut false m23_Z),(RN (RN (RN (RN (RL (6,5)) (RL (6,36))) (RN (RL (9,1)) (RL (26,50)))) (RN (RN (RL (9,12)) (RL (6,18))) (RL (33,1)))) (RN (RN (RN (RL (6,3)) (RL (6,10))) (RN (RL (19,3)) (RL (26,42)))) (RN (RN (RL (19,18)) (RL (6,34))) (RL (19,17))))),(RN (RL (9,18,8,19,1,26)) (RL (19,10,18,9,3,26))))
theorem m23_W : TabsP false m23_R m23_T m23_t := ⟨cutsGoodT m23_Y (rfl),RTree.allB_ok (rfl),RTree.allB_ok (rfl)⟩
noncomputable def m23_D5 : BTree StP := BL []
theorem m23_I5 : LevelNT false m23_T 5 m23_D5 := levelEmpty
noncomputable def m23_G6x0:=[([w0,w1,w2,w4,w3,w5],[1,13,3,6,10,7,16,4,5,11,14,2,8,9,12,15])]
noncomputable def m23_D6:=(BL m23_G6x0)
set_option maxHeartbeats 0 in theorem m23_C6x0 : K false m23_T m23_t 5 m23_D5 m23_G6x0 = true := rfl
theorem m23_I6 : LevelNT false m23_T 6 m23_D6 := (LL m23_B m23_W m23_I5 m23_C6x0)
theorem m23_L : LowN false m23_R m23_T 7 := lowSearchT m23_B m23_I6 47 (rfl)
def m24_T : Nat := 0xeeeaece8eeeaece8eeeaece8eeeaece8
def m24_R : List Nat := [0,1,2,3,4]
def m24_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,1,5),(3,2,10),(4,1,17)]
theorem m24_B : baseOK m24_T m24_R m24_E = true := rfl
def m24_Z : List SliceD := []
theorem m24_Y : ∀ s ∈ m24_Z, SliceN false m24_R m24_T s := by
  intro s hs; cases hs
def m24_C : RTree (Nat × List (Nat × Nat × Nat)) := RE
def m24_t : Tabs := (0,7,m24_C.map (mkCut false m24_Z),(RN (RN (RN (RL (3,1)) (RL (5,9))) (RN (RL (3,18)) (RL (10,18)))) (RN (RN (RL (5,12)) (RL (6,18))) (RL (6,20)))),(RN (RN (RL (6,1,4,3,2,5)) (RL (3,4,2,5,1,6))) (RL (5,2,4,3,1,6))))
theorem m24_W : TabsP false m24_R m24_T m24_t := ⟨cutsGoodT m24_Y (rfl),RTree.allB_ok (rfl),RTree.allB_ok (rfl)⟩
noncomputable def m24_D4 : BTree StP := BL []
theorem m24_I4 : LevelNT false m24_T 4 m24_D4 := levelEmpty
noncomputable def m24_G5x0:=[([w0,w1,w2,w4,w3],[2,6,1,7,3,4,5,8,10,9])]
noncomputable def m24_D5:=(BL m24_G5x0)
set_option maxHeartbeats 0 in theorem m24_C5x0 : K false m24_T m24_t 4 m24_D4 m24_G5x0 = true := rfl
theorem m24_I5 : LevelNT false m24_T 5 m24_D5 := (LL m24_B m24_W m24_I4 m24_C5x0)
theorem m24_L : LowN false m24_R m24_T 6 := lowSearchT m24_B m24_I5 48 (rfl)
def mtop_T : Nat := 0xfffeeeeefcf00000ffc0000000000000
def mtop_R : List Nat := [0,1,2,3,4,5,6]
def mtop_E : List (Nat × Nat × Nat) := [(0,96,97),(1,52,54),(2,50,54),(3,48,56),(4,38,54),(5,22,54),(6,20,84)]
theorem mtop_B : baseOK mtop_T mtop_R mtop_E = true := rfl
def mtop_Z : List SliceD := [(0x55555555555555555555555555555555,10,[4,5,6,1,2,3]),(0xffff0000ffff0000ffff0000ffff0000,10,[5,6,2,3,1,0]),(0xaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa,10,[5,6,4,2,3,1]),(0xf0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0,8,[4,6,5,1,0,3]),(0xff00ff0000000000ff00ff00000000,6,[6,1,2,4,0]),(0xf0f0f0f0f0f0f0f0000000000000000,6,[5,1,3,4,0]),(0xff00ff00ff00ff00ff00ff00ff00ff00,8,[4,5,6,1,0,2]),(0xf0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f,8,[5,6,3,4,1,0]),(0xff00ff00ff00ff00ff00ff00ff00ff,8,[6,5,2,4,1,0]),(0x33333333333333333333333333333333,7,[4,5,6,0,2,3]),(0x8080808080808080808080808080808,5,[5,6,3,4]),(0xf000f000f000f000f000f000f000f00,7,[5,4,6,1,0]),(0x400040004000400040004000400040,4,[4,5,6]),(0x30303030303030303030303030303030,6,[4,6,5,0,3]),(0xffffffff00000000ffffffff00000000,7,[6,4,3,1,2,0]),(0xf0f0f0f000000000f0f0f0f000000000,6,[4,6,1,0,3]),(0x80008000800080008000800080008000,4,[4,5,6]),(0x33003300330033003300330033003300,6,[4,5,6,0,2]),(0xff00ff00ff00ff000000000000000000,6,[4,5,1,0,2]),(0x30003000300030003000300030003000,5,[4,5,6,0]),(0xf000f000f000f000f000f000f000f0,7,[6,4,5,1,0]),(0xffff0000ffff00000000000000000000,6,[2,5,1,3,0])]
theorem mtop_Y : ∀ s ∈ mtop_Z, SliceN false mtop_R mtop_T s := by
  unfold mtop_Z
  simp only [List.forall_mem_cons]
  exact ⟨mkSlice (w:=0) mtop_B m11_B m11_L rfl,mkSlice (w:=16) mtop_B m14_B m14_L rfl,mkSlice (w:=1) mtop_B m17_B m17_L rfl,mkSlice (w:=4) mtop_B m18_B m18_L rfl,mkSlice (w:=32) mtop_B m19_B m19_L rfl,mkSlice (w:=64) mtop_B m19_B m19_L rfl,mkSlice (w:=8) mtop_B m18_B m18_L rfl,mkSlice (w:=0) mtop_B m20_B m20_L rfl,mkSlice (w:=0) mtop_B m20_B m20_L rfl,mkSlice (w:=0) mtop_B m21_B m21_L rfl,mkSlice (w:=3) mtop_B m3_B m3_L rfl,mkSlice (w:=8) mtop_B m8_B m8_L rfl,mkSlice (w:=6) mtop_B m2_B m2_L rfl,mkSlice (w:=4) mtop_B m22_B m22_L rfl,mkSlice (w:=32) mtop_B m23_B m23_L rfl,mkSlice (w:=36) mtop_B m24_B m24_L rfl,mkSlice (w:=15) mtop_B m2_B m2_L rfl,mkSlice (w:=8) mtop_B m22_B m22_L rfl,mkSlice (w:=72) mtop_B m24_B m24_L rfl,mkSlice (w:=12) mtop_B m6_B m6_L rfl,mkSlice (w:=4) mtop_B m8_B m8_L rfl,mkSlice (w:=80) mtop_B m13_B m13_L rfl,by simp⟩
def mtop_C : RTree (Nat × List (Nat × Nat × Nat)) := (RN (RN (RN (RN (RN (RN (RN (RN (RN (RL (12,[])) (RL (0,[(0,4,5)]))) (RL (1,[(1,1,2)]))) (RN (RL (2,[(1,0,1),(0,5,6),(0,3,6)])) (RL (1,[(0,3,4),(1,6,2)])))) (RN (RN (RL (2,[(1,0,1),(0,5,6)])) (RL (2,[(0,1,4),(1,0,6)]))) (RN (RL (2,[(0,0,4),(1,1,6)])) (RL (2,[(0,0,3),(1,1,6)]))))) (RN (RN (RN (RL (8,[])) (RL (2,[(1,0,1),(0,3,6),(0,2,6)]))) (RN (RL (1,[(1,1,4),(0,0,6)])) (RL (2,[(1,4,5),(0,1,6)])))) (RN (RN (RL (0,[(0,1,3),(1,2,6)])) (RL (0,[(0,1,2),(0,4,6),(1,5,7)]))) (RN (RL (1,[(0,1,2),(1,6,4)])) (RL (0,[(1,1,4)])))))) (RN (RN (RN (RN (RN (RL (17,[])) (RL (2,[(1,3,4)]))) (RL (2,[(0,3,5),(1,1,6)]))) (RN (RL (0,[(0,1,5),(1,1,5),(0,3,7)])) (RL (0,[(0,3,5)])))) (RN (RN (RL (0,[(1,1,2),(0,4,6)])) (RL (2,[(1,1,4),(0,0,6)]))) (RN (RL (0,[(1,1,5)])) (RL (2,[(0,0,3)]))))) (RN (RN (RN (RL (1,[(1,0,1),(0,4,6)])) (RL (0,[(1,1,2),(0,0,6),(0,4,7),(0,5,7)]))) (RN (RL (0,[(0,3,4),(1,5,6)])) (RL (1,[(1,3,4),(0,1,4)])))) (RN (RN (RL (2,[(1,0,4),(0,5,6)])) (RL (2,[(0,4,5),(1,1,6)]))) (RN (RL (2,[(0,1,3),(1,1,3)])) (RL (0,[(1,2,3)]))))))) (RN (RN (RN (RN (RN (RN (RL (4,[])) (RL (1,[(0,2,3),(1,6,0)]))) (RL (0,[(0,1,5)]))) (RN (RL (0,[(1,2,5)])) (RL (0,[(0,3,5),(1,4,6),(0,1,3)])))) (RN (RN (RL (2,[(0,0,4)])) (RL (1,[(0,2,4)]))) (RN (RL (3,[(0,2,3)])) (RL (1,[(1,2,3),(0,6,0)]))))) (RN (RN (RN (RL (0,[])) (RL (2,[(0,3,5)]))) (RN (RL (2,[(0,1,5),(1,1,5),(0,3,7)])) (RL (0,[(0,1,3),(1,1,3),(0,5,7)])))) (RN (RN (RL (2,[(0,0,5),(1,0,5)])) (RL (1,[(0,3,4),(0,0,4)]))) (RN (RL (1,[(0,1,2),(1,6,3)])) (RL (0,[(1,1,4),(0,2,6)])))))) (RN (RN (RN (RN (RN (RL (3,[])) (RL (1,[(1,2,3)]))) (RL (7,[(0,1,4)]))) (RN (RL (2,[(1,1,3),(0,5,6)])) (RL (0,[(0,1,3)])))) (RN (RN (RL (2,[(0,0,5),(1,1,6)])) (RL (0,[(0,1,2),(0,3,6),(1,5,7)]))) (RN (RL (1,[(1,0,3)])) (RL (2,[(1,3,4),(0,2,6)]))))) (RN (RN (RN (RL (0,[(1,3,4),(0,1,3)])) (RL (1,[(1,1,3)]))) (RN (RL (1,[(0,0,3)])) (RL (2,[(1,4,5)])))) (RN (RN (RL (1,[(1,0,1),(0,2,6)])) (RL (0,[(0,2,3)]))) (RN (RL (1,[(0,1,2),(1,1,2)])) (RL (1,[(1,2,4),(0,1,6)])))))))) (RN (RN (RN (RN (RN (RN (RN (RL (5,[])) (RL (1,[(0,2,3),(1,6,4)]))) (RL (0,[(1,2,4),(0,1,6)]))) (RN (RL (2,[(0,0,1),(1,5,6)])) (RL (1,[(0,0,4),(0,3,4),(1,7,2)])))) (RN (RN (RL (2,[(0,1,4)])) (RL (1,[(0,1,3),(1,0,6)]))) (RN (RL (1,[(0,0,3),(1,6,1)])) (RL (2,[(1,3,4),(0,0,6)]))))) (RN (RN (RN (RL (1,[])) (RL (2,[(1,0,1),(0,4,6),(0,2,6)]))) (RN (RL (0,[(0,2,3),(0,2,4)])) (RL (1,[(1,3,4),(0,0,6)])))) (RN (RN (RL (1,[(1,0,4),(0,3,6)])) (RL (0,[(0,3,5),(1,1,6)]))) (RN (RL (2,[(0,1,3),(1,4,6)])) (RL (1,[(1,0,2)])))))) (RN (RN (RN (RN (RN (RL (6,[])) (RL (2,[(1,3,4),(0,5,6)]))) (RL (0,[(0,3,4),(1,1,6)]))) (RN (RL (0,[(0,1,5),(1,1,5)])) (RL (1,[(0,0,4),(0,1,6)])))) (RN (RN (RL (2,[(0,1,5),(1,0,6)])) (RL (1,[(1,1,3),(0,0,6)]))) (RN (RL (0,[(1,3,4)])) (RL (1,[(0,0,2),(1,6,4)]))))) (RN (RN (RN (RL (0,[(0,3,4),(0,2,3)])) (RL (2,[(1,0,1),(0,2,6),(0,4,7)]))) (RN (RL (1,[(0,0,3),(1,6,4)])) (RL (1,[(1,3,4)])))) (RN (RN (RL (1,[(1,0,1),(0,3,6)])) (RL (1,[(1,0,4),(1,6,1)]))) (RN (RL (2,[(0,0,4),(1,5,6)])) (RL (2,[(1,1,5),(0,3,6)]))))))) (RN (RN (RN (RN (RN (RN (RL (11,[])) (RL (1,[(0,2,3),(1,6,1)]))) (RL (0,[(0,3,4),(1,2,6)]))) (RN (RL (0,[(1,1,5),(0,3,6)])) (RL (0,[(0,3,5),(1,4,6)])))) (RN (RN (RL (1,[(0,1,4),(1,1,4),(0,2,7)])) (RL (1,[(1,1,3),(0,4,6)]))) (RN (RL (1,[(0,0,3),(1,0,3)])) (RL (0,[(1,4,5),(0,2,6)]))))) (RN (RN (RN (RL (0,[(1,1,2),(0,6,3)])) (RL (0,[(1,1,2),(0,0,6),(0,4,7)]))) (RN (RL (8,[(0,1,4)])) (RL (0,[(1,3,5),(0,2,3),(0,1,6)])))) (RN (RN (RL (2,[(0,0,5),(1,0,5),(0,4,7)])) (RL (1,[(0,3,4),(1,6,1)]))) (RN (RL (0,[(0,2,4),(1,1,6)])) (RL (2,[(0,1,3)])))))) (RN (RN (RN (RN (RL (14,[])) (RL (1,[(0,2,4),(1,3,6)]))) (RN (RL (0,[(0,2,4),(1,5,6)])) (RL (1,[(1,3,4),(0,1,6)])))) (RN (RN (RL (1,[(0,1,4),(1,0,6)])) (RL (1,[(0,0,1),(1,6,4)]))) (RN (RL (0,[(0,2,5)])) (RL (1,[(0,0,2),(1,1,6)]))))) (RN (RN (RN (RL (2,[(1,0,1),(0,2,6)])) (RL (1,[(0,1,3),(1,6,4)]))) (RN (RL (0,[(0,1,5),(1,4,6)])) (RL (2,[(1,0,5)])))) (RN (RN (RL (2,[(1,0,1),(0,5,6),(0,2,6)])) (RL (1,[(1,0,4)]))) (RN (RL (0,[(1,2,4)])) (RL (0,[(1,3,4),(0,2,6)]))))))))) (RN (RN (RN (RN (RN (RN (RN (RN (RL (15,[])) (RL (2,[(0,3,4),(1,5,6)]))) (RL (2,[(1,1,3),(0,0,6)]))) (RN (RL (1,[(1,0,1)])) (RL (2,[(0,1,5),(1,0,6),(0,4,7)])))) (RN (RN (RL (1,[(0,0,4),(1,0,4),(0,3,7)])) (RL (1,[(0,1,3),(1,0,6),(0,4,7)]))) (RN (RL (0,[(0,1,5),(1,2,6)])) (RL (0,[(1,4,5),(0,0,6)]))))) (RN (RN (RN (RL (7,[])) (RL (1,[(0,2,4),(1,1,6)]))) (RN (RL (1,[(1,1,4),(0,2,6)])) (RL (0,[(0,1,3),(1,1,3)])))) (RN (RN (RL (1,[(0,0,4),(1,1,6)])) (RL (0,[(0,1,2),(1,5,6)]))) (RN (RL (1,[(0,1,2)])) (RL (1,[(1,0,2),(0,4,6)])))))) (RN (RN (RN (RN (RN (RL (13,[])) (RL (0,[(1,4,5)]))) (RL (1,[(0,2,4),(1,0,6)]))) (RN (RL (2,[(0,0,4),(1,0,4),(0,5,7)])) (RL (2,[(1,4,5),(0,0,6)])))) (RN (RN (RL (0,[(0,2,3),(1,1,6)])) (RL (0,[(1,2,5),(0,1,6)]))) (RN (RL (1,[(1,2,4)])) (RL (1,[(1,2,4),(0,0,6)]))))) (RN (RN (RN (RL (21,[])) (RL (0,[(0,3,4)]))) (RN (RL (1,[(1,2,4),(0,0,4)])) (RL (0,[(1,3,5),(0,2,3)])))) (RN (RN (RL (4,[(0,2,3)])) (RL (1,[(0,3,4),(1,0,6)]))) (RN (RL (0,[(0,2,4),(1,2,4)])) (RL (1,[(1,1,4)]))))))) (RN (RN (RN (RN (RN (RN (RL (10,[])) (RL (0,[(0,4,5),(1,2,6)]))) (RL (2,[(0,3,5),(1,4,6)]))) (RN (RL (1,[(1,0,3),(0,4,6)])) (RL (0,[(0,2,3),(1,2,3),(0,4,7)])))) (RN (RN (RL (0,[(1,1,2),(0,0,6)])) (RL (0,[(1,2,5),(0,3,6)]))) (RN (RL (2,[(1,3,5),(0,0,5)])) (RL (2,[(1,3,4),(0,1,6)]))))) (RN (RN (RN (RL (0,[(0,1,2)])) (RL (2,[(1,0,1),(0,2,6),(0,3,7)]))) (RN (RL (0,[(0,1,3),(0,2,6)])) (RL (2,[(1,1,5)])))) (RN (RN (RL (1,[(0,0,4),(1,0,4)])) (RL (0,[(0,3,5),(0,1,3)]))) (RN (RL (2,[(0,1,3),(1,0,6)])) (RL (1,[(1,0,2),(0,1,6)])))))) (RN (RN (RN (RN (RN (RL (19,[])) (RL (2,[(1,3,5),(0,1,6)]))) (RL (0,[(0,3,4),(1,5,6),(0,2,3)]))) (RN (RL (2,[(0,1,3),(1,1,3),(0,5,7)])) (RL (2,[(0,0,5)])))) (RN (RN (RL (0,[(1,2,3),(0,4,6)])) (RL (6,[(0,2,3)]))) (RN (RL (2,[(1,0,4),(0,1,6)])) (RL (1,[(0,0,2),(1,1,6),(0,4,7)]))))) (RN (RN (RN (RL (2,[(1,0,5),(0,1,6)])) (RL (0,[(0,2,4)]))) (RN (RL (2,[(0,0,4),(1,3,6)])) (RL (1,[(0,3,4)])))) (RN (RN (RL (2,[(1,0,1),(0,3,6)])) (RL (1,[(0,1,4)]))) (RN (RL (2,[(1,1,3)])) (RL (2,[(1,1,5),(0,0,6)])))))))) (RN (RN (RN (RN (RN (RN (RN (RL (18,[])) (RL (2,[(0,1,3),(1,5,6)]))) (RL (1,[(1,1,2),(0,0,6)]))) (RN (RL (1,[(0,0,1)])) (RL (0,[(0,2,3),(1,2,3)])))) (RN (RN (RL (2,[(1,0,1)])) (RL (2,[(1,1,4)]))) (RN (RL (2,[(0,0,4),(1,0,4)])) (RL (0,[(1,4,5),(0,1,6)]))))) (RN (RN (RN (RL (2,[(0,0,1)])) (RL (2,[(1,0,1),(0,2,6),(0,5,7)]))) (RN (RL (1,[(0,1,4),(1,1,4)])) (RL (0,[(1,3,5),(0,1,6)])))) (RN (RN (RL (0,[(1,1,3),(0,5,6)])) (RL (2,[(1,0,5),(0,4,6)]))) (RN (RL (0,[(1,3,4),(0,1,6)])) (RL (2,[(1,0,3),(0,1,6)])))))) (RN (RN (RN (RN (RN (RL (9,[])) (RL (1,[(1,2,3),(0,4,6)]))) (RL (2,[(0,3,5),(1,0,6)]))) (RN (RL (1,[(1,1,2),(0,4,6)])) (RL (1,[(0,0,4)])))) (RN (RN (RL (1,[(1,0,4),(0,1,6)])) (RL (1,[(0,2,4),(0,1,4)]))) (RN (RL (2,[(1,3,5)])) (RL (1,[(0,0,2)]))))) (RN (RN (RN (RL (0,[(1,2,3),(0,6,1)])) (RL (5,[(0,2,3)]))) (RN (RL (0,[(1,1,5),(0,2,6)])) (RL (0,[(1,3,5)])))) (RN (RN (RL (0,[(1,1,2),(0,5,6)])) (RL (2,[(0,1,5)]))) (RN (RL (0,[(0,2,4),(1,2,4),(0,3,7)])) (RL (2,[(0,4,5)]))))))) (RN (RN (RN (RN (RN (RN (RL (16,[])) (RL (1,[(0,2,3)]))) (RL (0,[(1,1,2)]))) (RN (RL (2,[(0,1,5),(1,1,5)])) (RL (2,[(0,4,5),(1,3,6)])))) (RN (RN (RL (0,[(1,2,4),(0,6,3)])) (RL (1,[(1,0,3),(0,1,6)]))) (RN (RL (2,[(1,0,4)])) (RL (1,[(1,2,3),(0,6,1)]))))) (RN (RN (RN (RL (2,[])) (RL (2,[(1,0,1),(0,2,6),(0,3,7),(0,4,7)]))) (RN (RL (1,[(0,2,4),(1,3,6),(0,1,4)])) (RL (1,[(0,0,4),(0,1,4)])))) (RN (RN (RL (0,[(0,1,3),(0,2,3)])) (RL (0,[(0,3,5),(1,2,6)]))) (RN (RL (1,[(0,1,2),(1,6,0)])) (RL (0,[(0,4,5),(1,1,6)])))))) (RN (RN (RN (RN (RL (20,[])) (RL (2,[(1,0,1),(0,3,6),(0,4,6)]))) (RN (RL (0,[(0,1,4)])) (RL (0,[(1,3,5),(0,2,6)])))) (RN (RN (RL (0,[(1,1,3),(0,2,6)])) (RL (0,[(0,1,2),(0,4,6)]))) (RN (RL (2,[(1,3,5),(0,0,6)])) (RL (2,[(1,0,3)]))))) (RN (RN (RN (RL (2,[(1,0,1),(0,4,6)])) (RL (1,[(0,1,3)]))) (RN (RL (1,[(0,0,3),(1,6,2)])) (RL (0,[(1,1,3)])))) (RN (RN (RL (2,[(1,0,1),(0,5,6),(0,4,6)])) (RL (2,[(0,4,5),(1,0,6)]))) (RN (RL (0,[(1,3,4),(0,1,3),(0,2,6)])) (RL (2,[(0,3,4)]))))))))))
def mtop_t : Tabs := (270,62,mtop_C.map (mkCut false mtop_Z),(RN (RN (RN (RN (RN (RN (RL (84,68)) (RL (56,52))) (RN (RL (54,22)) (RL (56,22)))) (RN (RN (RL (54,50)) (RL (56,26))) (RN (RL (97,67)) (RL (54,23))))) (RN (RN (RN (RL (90,82)) (RL (84,52))) (RN (RL (90,89)) (RL (54,46)))) (RN (RN (RL (84,82)) (RL (97,45))) (RN (RL (56,50)) (RL (90,83)))))) (RN (RN (RN (RN (RL (54,39)) (RL (54,30))) (RN (RL (84,112)) (RL (56,49)))) (RN (RN (RL (90,88)) (RL (90,74))) (RN (RL (97,35)) (RL (84,69))))) (RN (RN (RN (RL (97,96)) (RL (98,34))) (RN (RL (84,80)) (RL (56,28)))) (RN (RN (RL (84,88)) (RL (97,75))) (RL (98,108)))))) (RN (RN (RN (RN (RN (RL (56,88)) (RL (97,100))) (RN (RL (97,104)) (RL (97,49)))) (RN (RN (RL (97,33)) (RL (97,69))) (RN (RL (84,28)) (RL (97,108))))) (RN (RN (RN (RL (56,104)) (RL (97,41))) (RN (RL (84,22)) (RL (56,38)))) (RN (RN (RL (56,48)) (RL (98,112))) (RN (RL (84,70)) (RL (56,108)))))) (RN (RN (RN (RN (RL (54,53)) (RL (98,100))) (RN (RL (84,81)) (RL (98,70)))) (RN (RN (RL (98,96)) (RL (90,30))) (RN (RL (97,112)) (RL (90,22))))) (RN (RN (RN (RL (84,20)) (RL (56,112))) (RN (RL (90,26)) (RL (90,27)))) (RN (RN (RL (97,65)) (RL (98,66))) (RL (54,52))))))),(RN (RN (RN (RN (RN (RN (RL (90,52,82,56,26,84)) (RL (90,52,82,56,22,84))) (RL (54,74,38,90,30,98))) (RN (RL (54,100,52,98,38,84)) (RL (90,38,74,54,26,98)))) (RN (RN (RL (90,100,88,98,74,84)) (RL (56,70,40,84,26,98))) (RN (RL (54,104,52,98,38,56)) (RL (54,88,50,84,30,56))))) (RN (RN (RN (RN (RL (54,88,50,84,22,56)) (RL (54,108,52,98,34,56))) (RL (56,83,48,90,88,97))) (RN (RL (56,75,40,90,88,97)) (RL (90,104,88,98,74,56)))) (RN (RN (RL (56,69,40,84,24,97)) (RL (84,38,68,54,22,98))) (RN (RL (56,83,48,90,24,97)) (RL (54,112,52,98,50,84)))))) (RN (RN (RN (RN (RN (RL (54,88,52,90,50,84)) (RL (90,108,88,98,66,84))) (RL (90,53,89,54,26,84))) (RN (RL (56,75,40,90,24,97)) (RL (56,71,40,84,26,97)))) (RN (RN (RL (84,51,80,54,20,97)) (RL (84,39,68,54,22,97))) (RN (RL (54,69,38,84,22,97)) (RL (90,100,88,98,70,84))))) (RN (RN (RN (RN (RL (84,39,68,54,20,97)) (RL (56,70,40,84,88,98))) (RL (54,89,53,90,50,84))) (RN (RL (54,89,53,90,22,56)) (RL (90,52,82,56,30,84)))) (RN (RN (RL (56,69,40,84,88,97)) (RL (56,82,48,90,24,98))) (RN (RL (84,39,68,54,52,97)) (RL (54,70,38,84,22,97))))))))
theorem mtop_W : TabsP false mtop_R mtop_T mtop_t := ⟨cutsGoodT mtop_Y (rfl),RTree.allB_ok (rfl),RTree.allB_ok (rfl)⟩
noncomputable def mtop_D6 : BTree StP := BL []
theorem mtop_I6 : LevelNT false mtop_T 6 mtop_D6 := levelEmpty
noncomputable def mtop_G7x0:=[([w0,w1,w104,w109,w5,w6],[120,2,4,88,214,7,11,10,23,25,64,343,215,63,68])]
noncomputable def mtop_D7:=(BL mtop_G7x0)
set_option maxHeartbeats 0 in theorem mtop_C7x0 : K false mtop_T mtop_t 6 mtop_D6 mtop_G7x0 = true := rfl
theorem mtop_I7 : LevelNT false mtop_T 7 mtop_D7 := (LL mtop_B mtop_W mtop_I6 mtop_C7x0)
noncomputable def mtop_G8x0:=[([w0,w10,w2,w4,w62,w3,w5,w6],[63,30,16,7,71,4,3,8,10,68,17,338,76,70,67,65]),([w0,w1,w2,w193,w4,w3,w5,w6],[63,10,21,13,1,3,2,7,76,68,8,15,339,16,67,81,65]),([w0,w8,w2,w26,w3,w5,w6],[64,29,3,27,275,6,67,96,41,11,4,23,117,12,9,1,358]),([w0,w1,w2,w4,w18,w7,w5,w6],[352,4,6,9,2,5,37,12,64,7,3,66,1,100,65,67,343]),([w0,w1,w25,w4,w3,w7,w5,w6],[333,66,4,3,5,7,2,24,12,6,1,64,67,103,65]),([w0,w16,w25,w4,w3,w5,w6],[65,67,4,3,2,5,39,127,1,7,64,12,10,16,334,339]),([w0,w1,w2,w4,w114,w3,w7,w5],[335,64,6,11,9,26,14,17,3,7,4,66,2,12,1,63]),([w0,w1,w2,w200,w4,w3,w5,w6],[68,6,72,2,5,1,7,24,14,337,21,36,347,73]),([w0,w1,w2,w197,w4,w3,w5,w6],[63,2,10,21,1,20,14,3,68,36,8,339,15,16,70,81,74]),([w0,w16,w2,w4,w18,w5,w6],[65,67,4,2,39,5,125,7,87,64,10])]
noncomputable def mtop_G8x1:=[([w0,w1,w2,w78,w4,w3,w7,w5],[341,4,22,6,5,13,34,2,3,333,9,63,18,33,38,1,77]),([w0,w8,w1,w2,w26,w3,w5,w6],[63,27,1,7,3,41,68,71,8,70,64,96,117,353]),([w0,w8,w2,w58,w4,w3,w5,w6],[63,6,2,7,76,68,21,1,22,10,3,347,72,69,65,67]),([w0,w1,w2,w17,w3,w5,w128,w6],[334,4,47,3,8,29,12,69,18,17,66,64,1,349,63]),([w0,w1,w2,w58,w4,w3,w7,w5,w6],[34,6,13,33,17,3,22,2,5,63,18,9,1,344,65,64,69]),([w0,w16,w1,w25,w4,w3,w5,w6],[339,2,3,5,39,7,64,1,10,65,67,127,16,334]),([w0,w16,w1,w2,w4,w18,w5,w6],[65,67,3,2,5,10,7,125,87,64,39,334]),([w0,w8,w2,w78,w4,w3,w5,w6],[341,3,29,4,25,11,50,36,13,34,2,6,18,28,33,342,9,5,190,345]),([w0,w1,w2,w26,w3,w7,w5,w6],[333,4,5,3,18,22,41,12,9,64,6,67,1,63,70]),([w0,w10,w1,w2,w203,w3,w5,w6],[63,6,16,5,9,338,7,256,23,8,30,32,17,72]),([w0,w10,w1,w2,w27,w3,w5,w6],[63,28,30,20,16,66,4,3,335,10,8,65,77,94,336]),([w0,w43,w2,w17,w3,w5,w6],[67,4,1,69,136,8,29,12,38,16,7,35,3,64,70,71,66,135,334]),([w0,w43,w1,w2,w17,w3,w5,w6],[63,38,1,61,14,16,3,71,8,70,35,69,136,64,66]),([w0,w8,w1,w25,w4,w3,w5,w6],[68,1,14,2,24,7,3,64,339,21,10,16,67,69,65,334]),([w0,w8,w1,w2,w4,w18,w5,w6],[343,28,2,1,39,5,21,64,50,3,18,67,16,93,68,65,66,334,340]),([w0,w1,w2,w4,w220,w5,w6],[63,65,4,64,16,10,12,68,22,66,67])]
noncomputable def mtop_G8x2:=[([w0,w1,w2,w27,w3,w7,w5,w6],[335,64,6,4,9,5,2,12,7,3,8,66,1,63]),([w0,w8,w2,w4,w62,w3,w5,w6],[63,27,1,71,7,3,41,68,21,31,8,338,76,67]),([w0,w8,w1,w2,w27,w3,w5,w6],[63,6,28,10,23,2,5,338,9,21,64,3,66,1,94,68,74]),([w0,w1,w2,w115,w3,w7,w5,w6],[335,34,9,6,4,2,5,12,26,17,3,1,65,66,11,141,78,64]),([w0,w1,w2,w219,w3,w7,w5,w6],[333,66,4,19,6,5,7,3,20,239,12,11,9,1,65,64]),([w0,w1,w2,w4,w3,w7,w5,w129],[335,4,20,6,67,65,2,3,8,9,5,7,66,63,1]),([w0,w1,w2,w196,w4,w3,w5,w6],[336,6,4,2,28,5,8,36,1,20,10,18,15,334,19,86,75,73,81,346]),([w0,w1,w2,w4,w112,w3,w7,w6],[333,66,4,3,23,24,7,12,17,6,64,8,1,63]),([w0,w10,w1,w2,w26,w3,w5,w6],[63,30,16,7,3,71,68,17,4,10,8,70,76,77,96]),([w0,w16,w1,w2,w27,w3,w5,w6],[338,65,8,3,7,2,1,64,66,10,71,126,77]),([w0,w10,w1,w24,w2,w4,w3,w7,w5],[34,3,33,56,4,2,22,6,5,63,18,64,1,26,37,17,65,76]),([w0,w10,w2,w58,w4,w3,w5,w6],[63,6,16,4,68,76,22,7,30,36,65,356,72,69,336]),([w0,w1,w2,w198,w4,w3,w5,w6],[63,16,4,3,65,64,70,36,10,7,8,68,81,346])]
noncomputable def mtop_G8x3:=[([w0,w10,w2,w4,w40,w3,w5,w6],[338,20,6,18,8,16,21,9,5,3,71,34,63,13,67,65,1,10,277,335]),([w0,w1,w2,w26,w3,w5,w64,w6],[63,6,7,25,4,23,17,64,68,70,12,8,345,96]),([w0,w10,w1,w2,w4,w18,w5,w6],[348,30,2,28,5,37,4,20,10,66,19,16,64,65,93,67,334,340]),([w0,w1,w2,w4,w3,w227,w5,w6],[70,67,4,1,2,9,334,5,8,3,76,65,83,66,81]),([w0,w1,w24,w4,w3,w121,w5,w6],[337,11,3,13,45,9,2,1,28,4,66,357,20,24,12,78,64]),([w0,w16,w2,w27,w3,w5,w6],[65,67,4,3,2,5,8,126,1,7,10,64,12,16,338]),([w0,w167,w1,w2,w4,w18,w5,w6],[351,2,14,7,37,46,5,1,13,210,39,15,19,368,6,64,65]),([w0,w1,w2,w4,w217,w3,w5,w6],[346,3,4,2,5,28,8,12,64,6,19,10,68,1,334,66]),([w0,w1,w2,w4,w211,w3,w5,w6],[63,6,18,16,4,5,338,23,3,9,8,71,17,76]),([w0,w10,w1,w25,w4,w3,w5,w6],[68,30,2,5,37,7,19,4,66,356,20,64,3,339,67]),([w0,w1,w2,w4,w216,w34,w5,w6],[345,4,2,15,34,3,39,6,16,66,38,344,70,33,17,69,367]),([w0,w1,w2,w4,w62,w3,w7,w5,w6],[18,13,6,22,17,5,3,1,41,63,20,67,15,9,350,71,66])]
noncomputable def mtop_G8x4:=[([w0,w1,w2,w4,w209,w3,w5,w6],[63,10,21,66,20,1,3,7,31,8,68,16,67,70,81,339]),([w0,w1,w25,w4,w18,w5,w6],[65,67,4,2,1,39,5,207,7,64,12,10,16,68,334,340]),([w0,w10,w37,w4,w3,w5,w6],[65,3,21,14,25,66,260,32,101,13,22,7,12,30,5,147,354]),([w0,w10,w1,w37,w4,w3,w5,w6],[63,25,30,13,66,3,7,72,22,101,147,65,355]),([w0,w1,w37,w4,w3,w7,w5,w6],[335,21,9,6,14,17,65,7,22,1,12,20,66,3,5,63]),([w0,w1,w2,w4,w34,w7,w5,w6],[344,4,15,6,33,17,24,7,64,3,2,66,63,8,1]),([w0,w1,w2,w4,w3,w7,w126,w6],[333,4,2,5,18,24,3,52,11,6,67,64,43,65,69]),([w0,w51,w24,w4,w3,w5,w6],[65,4,3,66,16,186,13,1,10,2,19,140,72,12,63,11,44,78,64,337]),([w0,w51,w1,w24,w4,w3,w5,w6],[63,2,1,68,19,10,72,44,66,16,3,140,78]),([w0,w1,w104,w4,w18,w5,w6],[65,4,2,5,212,6,37,88,25,120,14,11,7,13,10,43,66,343,213,77,0]),([w0,w8,w2,w4,w3,w5,w56,w6],[63,27,20,1,2,7,3,70,11,46,8,68,15,25,64,67,336,339]),([w0,w8,w1,w190,w4,w3,w5,w6],[68,1,14,2,24,9,347,21,20,357,3,7,5,72,69,65,71]),([w0,w1,w38,w4,w3,w7,w5,w6],[335,64,6,4,9,18,2,29,12,3,17,26,1,63,69]),([w0,w1,w2,w4,w3,w7,w85,w6],[335,64,6,4,9,18,2,48,3,8,5,12,17,1,71]),([w0,w51,w2,w4,w3,w7,w5,w6],[344,4,19,6,5,2,7,44,64,3,8,66,63,14,1]),([w0,w43,w2,w4,w3,w7,w5,w6],[350,6,4,23,66,35,26,7,64,3,2,12,1,9,67,135,70]),([w0,w1,w2,w212,w3,w7,w5,w6],[333,66,4,19,6,5,24,7,3,20,1,11,14,235,70]),([w0,w8,w2,w4,w3,w5,w64,w6],[342,6,2,28,9,4,8,11,25,12,64,29,18,3,5,345,67])]
noncomputable def mtop_G8x5:=[([w0,w8,w1,w2,w17,w4,w3,w7,w6],[18,6,20,57,21,8,3,63,9,66,41,55,15,2,5,71,67]),([w0,w1,w2,w194,w4,w3,w5,w6],[63,2,4,15,1,7,3,76,10,68,8,346,16,81,77]),([w0,w1,w201,w4,w3,w7,w5,w6],[333,4,5,3,18,2,22,9,11,6,64,36,17,14,26,1,71,63]),([w0,w1,w2,w4,w208,w3,w5,w6],[336,6,31,2,18,8,5,4,1,20,28,10,15,334,19,75,73,346]),([w0,w1,w25,w27,w3,w5,w6],[65,67,4,3,2,39,206,1,7,66,16,12,10,64,334,340]),([w0,w1,w2,w55,w3,w7,w5,w6],[365,21,6,18,5,49,60,15,8,12,1,2,362,20,3,13,19,151,73]),([w0,w8,w38,w4,w3,w5,w6],[64,18,26,3,51,12,257,9,74,2,16,259,4,6,40,69,363]),([w0,w8,w10,w2,w4,w3,w7,w5,w6],[6,19,4,21,18,14,3,2,5,66,20,8,1,64,15,9,118,71]),([w0,w50,w1,w2,w4,w3,w7,w5,w6],[6,19,7,2,24,3,14,17,8,66,344,64,63,1]),([w0,w16,w1,w2,w4,w3,w7,w5,w6],[6,9,7,2,8,5,3,64,66,352,1,65,67,336,85]),([w0,w1,w2,w4,w215,w34,w5,w6],[337,11,33,10,59,48,18,43,26,4,64,42,350,15,70,78,66,366]),([w0,w1,w2,w4,w210,w3,w5,w6],[63,2,4,20,1,7,3,70,10,31,8,336,68,16,15,81,77]),([w0,w1,w2,w4,w3,w7,w5,w86],[333,66,19,6,21,24,14,7,3,39,5,20,2,8,13,12,1]),([w0,w173,w2,w4,w3,w5,w6],[65,3,72,14,64,66,2,300,8,10,5,1,86]),([w0,w171,w2,w4,w3,w5,w6],[64,71,3,28,8,66,16,23,2,224,67,6,10,86])]
noncomputable def mtop_G8x6:=[([w0,w1,w2,w4,w3,w225,w5,w6],[333,21,18,24,3,14,15,2,12,5,8,1,19,65,20,13,73,83,336]),([w0,w1,w2,w4,w3,w226,w5,w6],[333,4,5,3,2,18,8,12,15,9,65,20,11,19,17,1,73,83,81]),([w0,w10,w2,w4,w3,w63,w5,w6],[336,28,2,8,5,1,32,21,27,12,66,20,13,19,65,337]),([w0,w1,w4,w113,w3,w7,w5,w6],[333,18,5,4,3,22,9,11,64,17,12,43,67,6,63,69,66]),([w0,w1,w4,w218,w3,w7,w5,w6],[6,333,4,18,5,2,22,9,3,11,64,67,12,1,63,76]),([w0,w1,w2,w4,w3,w5,w230,w6],[334,4,19,2,5,1,65,18,8,3,9,20,14,12,17,15,83,68,73,81,364]),([w0,w1,w2,w4,w3,w5,w232,w6],[341,4,6,47,23,29,26,28,12,17,3,342,64,18,9,83,73,81,345]),([w0,w1,w2,w4,w40,w3,w7,w6],[359,21,6,13,17,18,8,335,1,31,2,5,20,3,63,15,9,73]),([w0,w1,w2,w4,w3,w5,w233,w6],[70,2,1,4,5,334,9,8,65,3,76,83,64,81]),([w0,w73,w2,w4,w3,w5,w56,w6],[336,6,28,2,8,9,5,32,1,20,46,334,18,70,15,74]),([w0,w10,w2,w55,w3,w5,w6],[20,4,54,21,28,49,22,16,362,36,10,74,1,150,5,34,18,15,19,204,203]),([w0,w8,w1,w37,w4,w3,w5,w6],[63,10,20,1,3,7,70,22,72,21,16,68,13,335,65,71]),([w0,w1,w37,w4,w3,w63,w5,w6],[63,7,2,1,27,21,20,3,66,22,12,68,13,337,65,101]),([w0,w1,w2,w27,w18,w5,w6],[65,67,4,2,1,39,5,209,7,64,12,10,16,63,334,340]),([w0,w1,w2,w109,w18,w5,w6],[67,88,2,4,1,39,13,217,5,7,11,10,64,218,351,0]),([w0,w10,w2,w4,w3,w5,w56,w6],[63,2,30,7,20,32,3,46,70,27,25,8,68,15,336,339]),([w0,w16,w2,w4,w3,w7,w5,w6],[352,4,6,9,2,5,8,12,64,7,3,66,1,85,65,67,336])]
noncomputable def mtop_D8:=(BN (BN (BN (BL mtop_G8x0) (BL mtop_G8x1)) (BN (BL mtop_G8x2) (BL mtop_G8x3))) (BN (BL mtop_G8x4) (BN (BL mtop_G8x5) (BL mtop_G8x6))))
set_option maxHeartbeats 0 in theorem mtop_C8x0 : K false mtop_T mtop_t 7 mtop_D7 mtop_G8x0 = true := rfl
set_option maxHeartbeats 0 in theorem mtop_C8x1 : K false mtop_T mtop_t 7 mtop_D7 mtop_G8x1 = true := rfl
set_option maxHeartbeats 0 in theorem mtop_C8x2 : K false mtop_T mtop_t 7 mtop_D7 mtop_G8x2 = true := rfl
set_option maxHeartbeats 0 in theorem mtop_C8x3 : K false mtop_T mtop_t 7 mtop_D7 mtop_G8x3 = true := rfl
set_option maxHeartbeats 0 in theorem mtop_C8x4 : K false mtop_T mtop_t 7 mtop_D7 mtop_G8x4 = true := rfl
set_option maxHeartbeats 0 in theorem mtop_C8x5 : K false mtop_T mtop_t 7 mtop_D7 mtop_G8x5 = true := rfl
set_option maxHeartbeats 0 in theorem mtop_C8x6 : K false mtop_T mtop_t 7 mtop_D7 mtop_G8x6 = true := rfl
theorem mtop_I8 : LevelNT false mtop_T 8 mtop_D8 := (LN (LN (LN (LL mtop_B mtop_W mtop_I7 mtop_C8x0) (LL mtop_B mtop_W mtop_I7 mtop_C8x1)) (LN (LL mtop_B mtop_W mtop_I7 mtop_C8x2) (LL mtop_B mtop_W mtop_I7 mtop_C8x3))) (LN (LL mtop_B mtop_W mtop_I7 mtop_C8x4) (LN (LL mtop_B mtop_W mtop_I7 mtop_C8x5) (LL mtop_B mtop_W mtop_I7 mtop_C8x6))))
noncomputable def mtop_G9x0:=[([w0,w8,w2,w39,w4,w3,w5,w6],[163,29,27,6,91,2,152,13,5,1,4,7,26,341,164,9,36,11,339,63,69,149,0]),([w0,w1,w2,w27,w3,w5,w6],[78,2,6,4,94,5,121,23,11,8,1,9,63,7,122,75,77,0]),([w0,w10,w1,w24,w2,w4,w3,w5,w6],[68,76,30,2,34,14,25,3,4,356,42,65,75,72,145,69,64,349,348,0]),([w0,w10,w1,w2,w17,w4,w3,w5,w6],[63,6,18,71,9,38,30,8,4,28,5,23,17,338,76,66,99,67,0]),([w0,w1,w2,w39,w4,w3,w7,w5,w6],[341,6,4,5,22,34,2,3,13,333,33,17,63,18,9,1,69,0]),([w0,w1,w2,w4,w35,w3,w7,w5,w6],[344,4,6,15,17,7,24,33,64,3,2,12,66,8,1,63,0]),([w0,w1,w2,w115,w3,w5,w6],[4,2,177,5,15,1,73,179,11,26,80,9,3,10,68,71,141,74,75,65,0]),([w0,w1,w2,w4,w3,w5,w6,w244],[64,69,4,6,2,14,301,65,37,1,19,287,7,5,83,74,0]),([w0,w1,w2,w4,w62,w3,w5,w6],[63,7,16,31,8,153,15,1,3,68,70,185,17,78,67,73,0]),([w0,w1,w2,w4,w3,w5,w6,w129],[65,4,78,3,2,159,1,161,11,38,160,66,63,73,74,80,340,0]),([w0,w1,w2,w4,w3,w5,w231,w6],[19,4,3,26,202,5,35,80,11,1,200,14,10,336,7,15,65,201,13,74,68,334,79,73,0]),([w0,w1,w2,w4,w3,w5,w125,w6],[64,26,241,6,23,248,35,1,29,9,79,4,7,12,41,40,74,254,63,73,0]),([w0,w10,w1,w2,w4,w3,w5,w29,w6],[63,25,30,7,23,3,338,4,8,68,70,72,17,89,349,0]),([w0,w1,w2,w4,w3,w7,w5,w29,w6],[341,6,4,23,5,22,18,41,3,9,333,1,64,12,63,84,70,0]),([w0,w1,w2,w17,w3,w5,w65,w6],[64,29,38,1,11,137,165,35,78,4,47,162,69,5,8,3,63,71,66,0]),([w0,w10,w1,w2,w4,w3,w5,w6,w30],[348,30,28,2,5,4,37,20,10,66,351,19,64,98,89,67,74,65,0]),([w0,w1,w2,w4,w3,w7,w5,w6,w30],[352,4,6,9,5,2,64,37,12,7,3,66,1,85,84,65,67,343,0])]
noncomputable def mtop_G9x1:=[([w0,w8,w1,w2,w4,w3,w5,w6,w30],[343,6,28,21,2,5,50,64,3,39,16,67,18,351,98,91,65,66,74,0]),([w0,w1,w2,w26,w3,w5,w6],[4,6,13,242,79,16,17,113,5,8,12,10,64,7,9,68,1,14,114,75,0]),([w0,w8,w1,w2,w4,w3,w5,w29,w6],[63,27,23,1,7,3,8,70,116,68,64,74,41,115,91,77,353,342,0]),([w0,w1,w2,w58,w4,w3,w5,w6],[63,6,2,7,33,10,13,175,69,1,322,22,75,65,0]),([w0,w1,w2,w4,w3,w5,w64,w29,w6],[63,7,25,4,3,23,106,17,64,1,68,70,110,77,0]),([w0,w16,w1,w2,w4,w3,w5,w6,w30],[65,67,1,2,10,95,7,87,64,66,16,85,0]),([w0,w1,w2,w78,w4,w3,w5,w6],[31,25,3,14,63,13,38,7,315,4,5,9,332,2,6,341,72,317,75,1,73,77,0]),([w0,w8,w1,w24,w2,w4,w3,w5,w6],[68,76,2,1,34,3,14,24,42,21,9,347,357,72,69,65,0]),([w0,w8,w1,w2,w17,w4,w3,w5,w6],[63,6,18,27,13,76,8,21,3,1,338,9,38,73,67,71,99,66,340,0])]
noncomputable def mtop_G9x2:=[([w0,w8,w2,w4,w3,w5,w29,w6],[64,29,3,8,12,115,9,116,41,67,5,1,11,32,74,27,6,272,358,0]),([w0,w1,w2,w4,w3,w5,w85,w6],[64,22,104,5,67,6,25,109,23,7,9,4,12,1,105,85,79,92,355,0]),([w0,w1,w24,w2,w4,w3,w7,w5,w6],[344,4,6,34,5,2,9,36,1,33,17,44,65,18,3,11,75,145,68,77,69,0]),([w0,w1,w2,w17,w4,w3,w7,w5,w6],[350,31,6,20,18,24,4,67,5,9,35,3,63,8,11,1,15,73,65,0]),([w0,w1,w189,w2,w4,w3,w7,w5,w6],[62,333,4,5,34,2,36,15,3,9,8,18,65,11,19,17,1,69,238,66,0]),([w0,w1,w25,w4,w3,w5,w6],[69,4,3,2,124,1,19,24,14,123,11,5,7,68,13,10,103,73,0]),([w0,w1,w2,w4,w3,w121,w5,w6],[64,6,11,78,24,192,23,194,2,32,5,72,1,193,63,82,0]),([w0,w1,w2,w4,w3,w228,w5,w6],[69,4,3,8,7,232,19,233,12,5,38,1,40,70,11,71,65,13,17,231,334,73,82]),([w0,w1,w2,w4,w3,w5,w6,w245],[63,65,4,64,16,10,12,66,3,22,249,67,83,80,79,0]),([w0,w1,w2,w4,w114,w3,w5,w6],[66,4,3,78,2,7,292,1,69,294,72,11,14,293,63,0]),([w0,w1,w2,w4,w40,w3,w5,w6],[69,27,3,31,264,9,1,273,5,11,8,7,29,16,68,71,274,13,359,73,65,0]),([w0,w10,w1,w2,w4,w3,w5,w85,w6],[354,30,5,22,7,48,9,6,109,71,32,105,23,10,104,335,74,64,65,0]),([w0,w1,w2,w4,w3,w5,w126,w6],[64,69,4,24,3,52,7,10,182,11,181,1,67,42,43,68,180,74,79,75,348,0]),([w0,w1,w2,w4,w3,w5,w239,w6],[66,78,4,2,23,1,26,225,77,6,223,7,10,83,74,0]),([w0,w1,w2,w4,w18,w5,w6],[2,13,27,93,5,32,7,42,37,66,64,12,14,67,65,128,11,25,15,9,38,100,74,68,88,80,79,0]),([w0,w16,w2,w4,w3,w5,w6,w30],[65,67,4,1,2,87,85,10,66,16,95,64,0])]
noncomputable def mtop_G9x3:=[([w0,w1,w2,w4,w3,w5,w6,w86],[65,3,111,66,25,27,12,112,2,13,14,19,1,107,5,6,85,80,90,353,0]),([w0,w1,w2,w77,w4,w3,w5,w6],[29,27,3,36,63,23,7,2,6,174,296,9,11,5,26,75,1,334,72,32,178,73,65,0]),([w0,w8,w1,w2,w59,w4,w3,w5,w6],[63,6,18,13,10,2,76,21,3,1,8,66,28,16,67,342,71,97,152,334]),([w0,w1,w2,w26,w3,w5,w29,w6],[63,7,64,1,4,23,113,3,8,68,25,17,70,114,77,0])]
noncomputable def mtop_G9x4:=[([w0,w1,w38,w4,w3,w5,w6],[4,2,6,63,29,23,7,10,255,75,26,1,262,12,79,9,40,74,261,64,0]),([w0,w8,w1,w2,w4,w3,w5,w6,w41],[63,6,27,13,7,2,71,68,14,1,22,21,3,16,347,72,91,66,336,0]),([w0,w1,w2,w4,w3,w63,w5,w6,w41],[63,6,7,20,66,21,22,143,14,1,13,68,90,65,0]),([w0,w1,w11,w2,w4,w3,w7,w5,w6],[333,31,58,53,26,2,5,15,4,35,65,76,3,9,6,1,63]),([w0,w170,w1,w2,w4,w3,w5,w6],[63,6,2,7,71,9,304,21,1,23,10,8,74,86,75,73,77,333]),([w0,w51,w2,w4,w3,w5,w6],[78,2,6,11,139,5,10,138,32,23,1,8,63,74,102,64,75,0]),([w0,w51,w1,w2,w4,w3,w5,w6],[63,6,2,7,5,10,138,23,71,1,139,8,74,75,65,360,0]),([w0,w43,w2,w4,w3,w5,w6],[69,3,8,12,16,119,9,132,14,2,1,70,74,11,32,23,133,77,73,0]),([w0,w43,w1,w2,w4,w3,w5,w6],[70,2,1,13,8,7,132,14,69,3,74,119,16,133,77,75,73,361,0]),([w0,w174,w1,w2,w4,w3,w5,w6],[70,2,1,10,5,4,23,229,72,8,69,3,14,228,86,75,65,333]),([w0,w73,w1,w2,w4,w3,w7,w5,w6],[333,18,3,5,22,2,4,15,6,9,11,24,334,20,1,19,82,148,130,71,0]),([w0,w1,w45,w2,w4,w3,w7,w5,w6],[333,4,5,3,18,24,2,19,12,64,6,8,65,11,1,69,142,337]),([w0,w1,w2,w4,w18,w5,w6,w30],[88,67,2,100,10,65,1,5,93,32,64,0]),([w0,w10,w1,w45,w2,w4,w3,w5,w6],[68,76,37,3,34,4,2,30,5,65,64,16,10,72,336,150,333]),([w0,w1,w25,w4,w3,w5,w6,w30],[65,67,4,1,2,123,103,10,66,16,124,64,0]),([w0,w9,w1,w2,w4,w3,w7,w5,w6],[341,53,4,20,24,29,18,2,6,35,335,63,3,8,15,1,70,82,0]),([w0,w73,w1,w2,w4,w3,w5,w6],[72,3,2,5,28,71,4,8,265,148,11,10,1,23,14,6,9,334,86,75,73]),([w0,w10,w1,w2,w4,w3,w7,w5,w6],[335,13,6,34,17,33,4,5,30,37,9,2,18,3,22,72,64,82,89,92,65,71,0]),([w0,w1,w37,w4,w3,w5,w6],[69,3,22,313,2,12,13,1,144,14,19,5,7,11,10,68,108,73,65,0]),([w0,w1,w2,w4,w34,w5,w6],[69,4,3,2,8,7,299,1,78,12,10,63,72,11,15,16,288,64,66,0])]
noncomputable def mtop_G9x5:=[([w0,w1,w4,w113,w3,w5,w6],[4,35,3,5,10,75,16,157,158,11,79,7,43,72,12,63,9,8,156,64,74,73,0]),([w0,w10,w1,w2,w59,w4,w3,w5,w6],[63,6,2,28,71,66,4,30,23,10,16,8,67,97,76,334,342]),([w0,w1,w2,w199,w4,w3,w5,w6],[63,2,7,1,64,4,297,69,3,8,68,75,79,0]),([w0,w1,w2,w4,w214,w3,w5,w6],[63,66,7,31,16,8,3,68,21,1,221,78,80,70,0]),([w0,w1,w2,w27,w3,w5,w6,w30],[65,67,122,121,2,10,1,5,64,94,0]),([w0,w9,w8,w2,w4,w3,w5,w6],[72,18,2,3,26,21,51,243,9,16,244,12,149,4,23,41,6,10,40,1,73,341,77,0]),([w0,w8,w1,w2,w4,w3,w5,w6,w86],[358,6,2,9,5,27,7,3,112,14,11,25,107,111,72,1,333,74,66,77,0]),([w0,w16,w2,w4,w3,w5,w6],[2,13,27,6,95,5,32,87,72,11,1,9,7,66,25,14,8,67,15,85,65,71,0]),([w0,w8,w1,w45,w2,w4,w3,w5,w6],[68,76,3,2,8,64,7,21,5,1,333,65,72,69,339]),([w0,w1,w2,w53,w4,w3,w5,w6],[63,2,13,1,321,76,8,3,320,69,79,15,67,83,333,0]),([w0,w1,w2,w4,w112,w3,w5,w6],[64,69,4,1,8,7,291,11,290,78,3,72,23,63,289,0]),([w0,w10,w2,w4,w28,w3,w5,w6],[71,20,28,2,6,10,25,280,279,5,9,1,29,8,72,21,32,13,340,63,67,65,335,0]),([w0,w1,w2,w4,w213,w3,w5,w6],[69,4,2,1,271,13,269,14,11,7,8,68,19,5,3,71,334,10,270,73,77,0]),([w0,w12,w1,w2,w4,w3,w7,w5,w6],[333,18,3,22,5,2,12,15,65,21,17,20,63,13,24,6,1,69,82,337,0]),([w0,w8,w1,w2,w4,w3,w7,w5,w6],[333,29,3,18,24,15,21,2,9,6,5,8,20,1,41,71,66,82,91,90,67,72,0])]
noncomputable def mtop_G9x6:=[([w0,w1,w37,w4,w3,w5,w6,w41],[63,6,2,7,14,65,21,144,22,1,20,13,68,108,66,0]),([w0,w1,w2,w4,w3,w7,w5,w127,w6],[333,5,4,3,24,18,19,67,11,6,43,64,17,12,9,63,84,69,337]),([w0,w1,w2,w4,w3,w7,w5,w6,w87],[360,6,4,5,2,66,19,44,7,3,14,12,1,64,63,84,0]),([w0,w1,w2,w4,w3,w7,w5,w65,w6],[361,64,6,9,4,26,7,2,12,1,35,66,3,23,137,84,67,0]),([w0,w1,w2,w59,w4,w3,w7,w5,w6],[335,6,4,20,34,2,66,9,17,1,63,26,3,12,67,337]),([w0,w1,w2,w4,w3,w7,w5,w6,w130],[335,9,6,4,65,17,7,20,3,11,26,5,1,66,12,131,84,78,334]),([w0,w1,w2,w202,w4,w3,w7,w5,w6],[333,31,18,3,15,24,2,5,4,6,40,9,20,8,1,63,67,0]),([w0,w1,w2,w4,w3,w5,w6,w241],[65,3,14,21,22,16,199,12,208,2,13,7,15,19,5,1,349,102,6,80,74,197,68,79,0]),([w0,w1,w2,w4,w3,w5,w6,w242],[65,4,3,2,79,9,247,5,1,15,245,24,74,11,14,246,63,0]),([w0,w1,w2,w4,w28,w3,w7,w5,w6],[359,13,6,21,18,17,22,1,335,2,31,5,20,3,63,15,9,73,0]),([w0,w10,w2,w4,w3,w5,w6,w41],[66,3,25,21,65,258,14,9,146,2,13,7,12,30,5,6,22,134,354,0]),([w0,w10,w1,w2,w4,w3,w5,w6,w41],[63,6,25,13,7,14,146,66,22,68,30,2,74,134,65,89,355,336,0]),([w0,w1,w2,w4,w3,w7,w5,w6,w41],[335,19,6,21,14,17,7,65,9,1,22,12,20,66,3,2,5,63,84,333,0]),([w0,w1,w2,w4,w3,w5,w234,w6],[70,8,64,1,11,323,4,35,69,3,79,310,77,0]),([w0,w1,w2,w4,w3,w5,w6,w243],[70,2,65,4,1,45,325,26,79,66,3,76,324,80,0]),([w0,w1,w24,w4,w3,w5,w6,w87],[66,4,3,13,2,184,1,69,187,14,7,19,11,16,45,6,44,183,68,72,78,0])]
noncomputable def mtop_G9x7:=[([w0,w1,w2,w55,w3,w5,w6],[54,49,196,8,5,13,12,73,205,10,1,80,14,7,11,68,19,16,151,74,65,0]),([w0,w12,w10,w2,w4,w3,w5,w6],[65,3,21,14,22,18,234,16,74,4,2,89,12,15,19,20,13,10,5,1,336,102,236,0]),([w0,w8,w10,w2,w4,w3,w5,w6],[72,3,2,5,28,21,27,71,8,4,25,118,278,29,13,6,9,1,85,65,77,340,0]),([w0,w50,w1,w2,w4,w3,w5,w6],[63,2,7,1,330,69,8,74,3,329,23,75,64,0]),([w0,w16,w1,w2,w4,w3,w5,w6],[72,3,25,5,27,13,95,2,87,71,8,6,9,14,1,85,77,65,0]),([w0,w1,w2,w4,w3,w5,w235,w6],[78,6,2,4,306,40,12,308,9,42,24,72,11,19,63,307,77,5,1,337,75,82]),([w0,w1,w2,w4,w3,w5,w128,w6],[66,4,19,3,2,69,154,1,230,14,7,17,8,13,11,71,172,70,82,0]),([w0,w1,w2,w4,w3,w5,w56,w6],[63,2,7,237,13,1,27,14,68,8,15,3,129,70,90,92,343,0]),([w0,w1,w2,w4,w3,w63,w5,w6],[6,19,29,316,36,2,63,27,11,143,8,5,7,1,65,15,9,90,70,333,33,74,82,336,0]),([w0,w1,w2,w4,w3,w5,w64,w6],[13,6,4,63,2,5,7,31,106,14,92,9,1,8,64,15,25,335,110,68,70,74,82,342,0]),([w0,w1,w2,w4,w3,w7,w5,w56,w6],[333,5,3,31,19,24,2,7,8,6,335,17,129,15,9,14,1,63,84,70,0]),([w0,w1,w2,w4,w3,w7,w5,w236,w6],[333,6,4,5,18,2,24,19,3,8,11,64,17,12,337,1,63,84,76]),([w0,w1,w2,w4,w3,w7,w5,w238,w6],[335,4,6,20,17,34,11,24,66,1,9,40,3,12,2,8,240,76,334])]
noncomputable def mtop_D9:=(BN (BN (BL mtop_G9x0) (BN (BL mtop_G9x1) (BL mtop_G9x2))) (BN (BN (BL mtop_G9x3) (BL mtop_G9x4)) (BN (BL mtop_G9x5) (BN (BL mtop_G9x6) (BL mtop_G9x7)))))
set_option maxHeartbeats 0 in theorem mtop_C9x0 : K false mtop_T mtop_t 8 mtop_D8 mtop_G9x0 = true := rfl
set_option maxHeartbeats 0 in theorem mtop_C9x1 : K false mtop_T mtop_t 8 mtop_D8 mtop_G9x1 = true := rfl
set_option maxHeartbeats 0 in theorem mtop_C9x2 : K false mtop_T mtop_t 8 mtop_D8 mtop_G9x2 = true := rfl
set_option maxHeartbeats 0 in theorem mtop_C9x3 : K false mtop_T mtop_t 8 mtop_D8 mtop_G9x3 = true := rfl
set_option maxHeartbeats 0 in theorem mtop_C9x4 : K false mtop_T mtop_t 8 mtop_D8 mtop_G9x4 = true := rfl
set_option maxHeartbeats 0 in theorem mtop_C9x5 : K false mtop_T mtop_t 8 mtop_D8 mtop_G9x5 = true := rfl
set_option maxHeartbeats 0 in theorem mtop_C9x6 : K false mtop_T mtop_t 8 mtop_D8 mtop_G9x6 = true := rfl
set_option maxHeartbeats 0 in theorem mtop_C9x7 : K false mtop_T mtop_t 8 mtop_D8 mtop_G9x7 = true := rfl
theorem mtop_I9 : LevelNT false mtop_T 9 mtop_D9 := (LN (LN (LL mtop_B mtop_W mtop_I8 mtop_C9x0) (LN (LL mtop_B mtop_W mtop_I8 mtop_C9x1) (LL mtop_B mtop_W mtop_I8 mtop_C9x2))) (LN (LN (LL mtop_B mtop_W mtop_I8 mtop_C9x3) (LL mtop_B mtop_W mtop_I8 mtop_C9x4)) (LN (LL mtop_B mtop_W mtop_I8 mtop_C9x5) (LN (LL mtop_B mtop_W mtop_I8 mtop_C9x6) (LL mtop_B mtop_W mtop_I8 mtop_C9x7)))))
noncomputable def mtop_G10x0:=[([w0,w1,w2,w4,w3,w5,w29,w6],[13,6,70,7,14,8,31,25,253,1,285,5,10,17,15,9,286,32,67,68,64,80,75,79,73,0]),([w0,w1,w2,w4,w3,w5,w6,w41],[2,6,13,63,33,7,21,5,27,312,276,36,1,9,22,311,66,68,80,75,70,79,73,0]),([w0,w1,w2,w4,w28,w3,w5,w6],[69,3,8,31,16,7,283,13,1,281,2,29,19,68,11,5,10,282,71,73,66,0]),([w0,w1,w45,w2,w4,w3,w5,w6],[69,4,37,3,33,295,2,1,298,11,19,5,68,7,13,142,65,0]),([w0,w9,w1,w2,w4,w3,w5,w6],[79,2,4,6,19,24,314,284,72,29,35,12,9,1,7,15,40,10,263,69,63,75,67,0]),([w0,w10,w1,w2,w4,w3,w5,w6],[13,25,6,250,14,252,76,5,22,32,9,7,1,2,15,10,251,80,75,72,79,73,0]),([w0,w1,w2,w4,w3,w7,w5,w6],[6,19,40,32,82,130,11,2,22,1,17,7,9,5,12,15,24,84,33,37,80,75,79,73,0]),([w0,w1,w2,w4,w3,w5,w6,w30],[4,15,6,98,5,2,27,128,65,1,9,14,37,67,11,25,198,64,42,38,66,80,75,79,73,0]),([w0,w1,w2,w39,w4,w3,w5,w6],[75,2,6,4,7,5,10,170,168,13,14,1,63,36,8,69,9,169,72,79,64,0]),([w0,w1,w2,w4,w35,w3,w5,w6],[69,4,3,16,8,7,327,12,331,78,2,10,1,63,11,15,72,328,64,0]),([w0,w1,w2,w4,w3,w5,w127,w6],[78,6,11,24,302,42,17,5,305,32,19,14,10,43,303,9,72,63,75,77,0]),([w0,w1,w2,w4,w3,w5,w6,w87],[78,2,6,4,188,5,191,23,11,45,14,1,8,189,63,72,75,64,0]),([w0,w1,w2,w4,w3,w5,w65,w6],[69,4,3,8,2,7,19,1,166,171,11,14,35,167,13,70,71,77,73,0]),([w0,w1,w2,w4,w3,w5,w6,w130],[69,4,3,2,26,7,19,226,1,219,11,17,40,9,131,70,5,38,71,73,65,0]),([w0,w1,w24,w2,w4,w3,w5,w6],[69,4,1,2,309,33,176,45,24,9,36,42,7,68,11,5,3,220,65,0]),([w0,w1,w2,w17,w4,w3,w5,w6],[78,6,4,16,15,38,35,99,31,155,5,8,7,63,1,11,9,195,67,0]),([w0,w1,w2,w59,w4,w3,w5,w6],[78,2,6,4,15,97,11,222,26,29,1,10,63,7,9,40,173,67,0]),([w0,w12,w1,w2,w4,w3,w5,w6],[69,22,3,17,7,211,14,1,227,13,11,10,12,74,15,19,5,65,216,68,0]),([w0,w8,w1,w2,w4,w3,w5,w6],[29,27,15,6,268,266,76,9,25,7,2,1,11,5,8,267,80,75,72,79,73,0]),([w0,w1,w11,w2,w4,w3,w5,w6],[69,4,3,26,16,35,318,31,326,7,13,1,67,79,11,15,76,319,68,0])]
noncomputable def mtop_D10:=(BL mtop_G10x0)
set_option maxHeartbeats 0 in theorem mtop_C10x0 : K false mtop_T mtop_t 9 mtop_D9 mtop_G10x0 = true := rfl
theorem mtop_I10 : LevelNT false mtop_T 10 mtop_D10 := (LL mtop_B mtop_W mtop_I9 mtop_C10x0)
noncomputable def mtop_G11x0:=[([w0,w1,w2,w4,w3,w5,w6],[4,15,6,2,86,5,22,81,9,11,1,33,7,17,10,26,83,0])]
noncomputable def mtop_D11:=(BL mtop_G11x0)
set_option maxHeartbeats 0 in theorem mtop_C11x0 : K false mtop_T mtop_t 10 mtop_D10 mtop_G11x0 = true := rfl
theorem mtop_I11 : LevelNT false mtop_T 11 mtop_D11 := (LL mtop_B mtop_W mtop_I10 mtop_C11x0)
theorem mtop_L : LowN false mtop_R mtop_T 12 := lowSearchT mtop_B mtop_I11 53 (rfl)

def target (x : Fin 7 → Bool) : Bool := (340276828475290105990705991144150401024 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)
def theInputs : List Sig := rootsW [0,1,2,3,4,5,6]
def graph : Sig := W stop_T
theorem sameT : mtop_T = stop_T := rfl
theorem graph_eq_T : stop_T = 340276828475290105990705991144150401024 := rfl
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

def tableWitness : Circuit := ⟨[⟨.or, [2, 1]⟩, ⟨.or, [3, 1]⟩, ⟨.or, [3, 2]⟩, ⟨.and, [7, 6]⟩, ⟨.and, [5, 8]⟩, ⟨.or, [0, 1]⟩, ⟨.and, [12, 6]⟩, ⟨.or, [11, 10]⟩, ⟨.and, [13, 5]⟩, ⟨.and, [4, 9]⟩, ⟨.and, [14, 16]⟩, ⟨.or, [17, 15]⟩], 18⟩

set_option maxHeartbeats 0 in
theorem upper : HasCircuitSize 7 target 12 := by
  refine ⟨tableWitness, by simp [FanInTwo, tableWitness], by decide, ?_⟩
  decide +kernel

theorem lower (t : ℕ) (h : HasCircuitSize 7 target t) : 12 ≤ t := by
  by_contra! small
  obtain ⟨C, legal, size, eval⟩ := h
  apply tooSmall
  exact ⟨C, legal, by omega, eval⟩

end PEqualNP.Outside.V_meta_109461__k12

theorem PEqualNP.Outside.V_meta_109461__k12 : (PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (340276828475290105990705991144150401024 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 12 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (340276828475290105990705991144150401024 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 12 ≤ t) :=
  ⟨PEqualNP.Outside.V_meta_109461__k12.upper, PEqualNP.Outside.V_meta_109461__k12.lower⟩
