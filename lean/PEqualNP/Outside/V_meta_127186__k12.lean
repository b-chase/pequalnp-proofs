import PEqualNP.Defs

namespace PEqualNP.Outside.V_meta_127186__k12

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
  · simp only [cost,ite_eq_left h,ite_eq_left (this.mpr h)]
  · simp only [cost,ite_eq_right h,ite_eq_right (fun x => h (this.mp x))]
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
      simp [eqv]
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
      by_cases ja : j=a <;> by_cases jb : j=b <;> simp_all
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
def column {n} (oriented : Bool) (s : BitVec n × BitVec n) : BitVec n :=
  if oriented then s.1 &&& ~~~s.2 else s.1 ^^^ s.2
def covered {n} (oriented : Bool) (sig : Sig → BitVec n × BitVec n) : List Sig → BitVec n
  | [] => 0
  | a::ws => column oriented (sig a) ||| covered oriented sig ws
def Slice (u : Bool) (raw : List Sig) (T d : Sig) (L : Nat) : Prop :=
  ∃ (f : Row → Row) (roots : List Sig), (∀ r, bit (f r) d = true) ∧
    (∀ a ∈ raw, Available u (roots.map observe) (restrictRows f (observe a))) ∧
    ¬Constant (restrictRows f (observe T)) ∧
    ∀ p bank, Reach u (roots.map observe) p bank → Available u bank (restrictRows f (observe T)) → L ≤ p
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
    rw [nbeq h0,nbeq h1,nbeq h2,ite_eq_right h0,ite_eq_right h1,ite_eq_right h2]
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
    rw [cost,ite_eq_left c]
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
        rw [Bool.cond_true] at hv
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
  · rw [kept,ite_eq_left rfl,mass_cons]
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
    simp only [same,Bool.cond_false,Bool.or_eq_true,Bool.not_eq_true'] at hx
    rcases hx with hx | hx
    · rw [hx] at hp; exact Bool.noConfusion hp
    · rw [hx] at hn; exact Bool.noConfusion hn
  · obtain ⟨v,hv,hne⟩ := live_row_difference run (r:=⟨p.1,p1⟩) (s:=⟨p.2,p2⟩) (by rw [bit_W,bit_W,t1,t2]; simp)
    obtain ⟨x,rfl,hx⟩ := all v (List.mem_toFinset.mp hv)
    apply hne
    rw [bit_W,bit_W]
    simpa only [same,Bool.cond_true,beq_iff_eq] using hx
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
      · rw [ite_eq_left h] at e2 ⊢
        exact e2
      · rw [ite_eq_right h] at e1 ⊢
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
  · rw [hc,Bool.cond_false] at h3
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
  · rw [hc,Bool.cond_true] at h3
    have v := (H.valid own).2
    rw [bit_W,bit_W] at v
    rw [v.1,v.2] at h3
    exact Bool.noConfusion h3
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
    · simp only [Bool.cond_false,List.mem_cons,ih]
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
def stK {α : Type} (n : Nat) (f : Nat → α) : α :=
  Nat.rec (motive := fun _ => α) (f 0) (fun m _ => f m) (Nat.succ n)
theorem stK_eq {α : Type} (n : Nat) (f : Nat → α) : stK n f = f n := by
  cases n <;> rfl
def avF (u : Bool) (d : Nat) (P : List Nat) (v : Nat) : Bool :=
  stK (Nat.land v d) fun m =>
    Bool.rec (motive := fun _ => Bool)
      (Bool.rec (motive := fun _ => Bool)
        (Bool.rec (motive := fun _ => Bool)
          (P.any (Nat.beq m))
          (stK (Nat.xor d m) fun dm => P.any (fun x => Nat.beq x m || Nat.beq x dm)) u)
        true (Nat.beq m d))
      true (Nat.beq m 0)
theorem avF_eq (u : Bool) (d : Nat) (P : List Nat) (v : Nat) : avF u d P v = av u d P v := by
  unfold avF av
  dsimp only
  simp only [stK_eq]
  cases h0 : Nat.beq (Nat.land v d) 0 <;> cases hd : Nat.beq (Nat.land v d) d <;> cases u <;> simp [h0, hd]
def cnF (d v : Nat) : Nat :=
  stK (Nat.land v d) fun m =>
    Bool.rec (motive := fun _ => Nat)
      (Bool.rec (motive := fun _ => Nat) 0 1 (Nat.beq m d))
      1 (Nat.beq m 0)
theorem cnF_eq (d v : Nat) : cnF d v = cn d v := by
  unfold cnF cn
  dsimp only
  simp only [stK_eq]
  cases h0 : Nat.beq (Nat.land v d) 0 <;> cases hd : Nat.beq (Nat.land v d) d <;> simp [h0, hd]
def btreeGetF {α : Type} : BTree α → Nat → List α
  | .leaf xs, _ => xs
  | .node l r, i => stK i fun i =>
    Bool.rec (motive := fun _ => List α)
      (btreeGetF r (Nat.shiftRight i 1))
      (btreeGetF l (Nat.shiftRight i 1))
      (Nat.beq (Nat.land i 1) 0)
theorem btreeGetF_eq {α : Type} (t : BTree α) (i : Nat) : btreeGetF t i = t.get i := by
  induction t generalizing i with
  | leaf xs => rfl
  | node l r ihl ihr =>
    unfold btreeGetF BTree.get
    rw [stK_eq]
    cases Nat.beq (Nat.land i 1) 0 <;> simp [ihl, ihr]
def h6AuxF (acc : Nat) : List Nat → Nat
  | [] => Nat.land acc 63
  | x :: xs =>
    stK (Nat.land (Nat.xor (Nat.mul acc 3)
      (Nat.land (Nat.xor (Nat.shiftRight x 29) (Nat.xor (Nat.shiftRight x 61)
        (Nat.xor (Nat.shiftRight x 97) (Nat.shiftRight x 117)))) 63)) 63) fun acc' =>
      h6AuxF acc' xs
theorem h6AuxF_eq (acc : Nat) (l : List Nat) : h6AuxF acc l = h6Aux acc l := by
  induction l generalizing acc with
  | nil => rfl
  | cons x xs ih =>
    unfold h6AuxF h6Aux
    rw [stK_eq]
    exact ih _
def sumcF (d : Nat) : List Nat → Nat
  | [] => 0
  | v :: l => Nat.add (cnF d v) (sumcF d l)
theorem sumcF_eq (d : Nat) (l : List Nat) : sumcF d l = sumc d l := by
  induction l with
  | nil => rfl
  | cons v l ih => simp [sumcF, sumc, cnF_eq, ih]
def mkCutsSF (u : Bool) (k : Nat) (s : List Nat) (cs : List CutV) : List CutS :=
  let sLen1 := Nat.add s.length 1
  cs.filterMap fun c => match c with
    | (d, L, pr, P) =>
      Bool.rec (motive := fun _ => Option CutS) none
        (match bad2 (avF u d P) s with | some bs => some (d, L, pr, P, bs, sumcF d s) | none => none)
        (Nat.blt (Nat.add k pr) (Nat.add L sLen1))
theorem mkCutsSF_eq (u : Bool) (k : Nat) (s : List Nat) (cs : List CutV) :
    mkCutsSF u k s cs = mkCutsS u k s cs := by
  unfold mkCutsSF mkCutsS
  dsimp only
  congr 1; funext c
  rcases c with ⟨d, L, pr, P⟩
  have hav : avF u d P = av u d P := funext (avF_eq u d P)
  cases h : Nat.blt (Nat.add k pr) (Nat.add L (Nat.add s.length 1)) <;> simp [h, hav, sumcF_eq]
def mkCutsPF (k a b : Nat) (cutsS : List CutS) : List CutP0 :=
  cutsS.filterMap fun c => match c with
    | (d, L, pr, P, bs, tot) =>
      Bool.rec (motive := fun _ => Option CutP0) none
        (some (d, Nat.add k pr, Nat.add L tot, P, cnF d a, cnF d b, !(mem1 a bs), !(mem1 b bs)))
        (allIn2 a b bs)
theorem mkCutsPF_eq (k a b : Nat) (cutsS : List CutS) :
    mkCutsPF k a b cutsS = mkCutsP k a b cutsS := by
  unfold mkCutsPF mkCutsP
  congr 1; funext c
  rcases c with ⟨d, L, pr, P, bs, tot⟩
  cases h : allIn2 a b bs <;> simp [h, cnF_eq]
def mkCutsZF (u : Bool) (z : Nat) (cutsP : List CutP0) : List (Nat × Nat × Nat × Nat × Bool × Bool × Bool) :=
  cutsP.filterMap fun c => match c with
    | (d, kp, lt, P, ca, cb, ava, avb) =>
      stK (Nat.add lt (cnF d z)) fun ltz =>
        Bool.rec (motive := fun _ => Option (Nat × Nat × Nat × Nat × Bool × Bool × Bool)) none
          (let avz := avF u d P z
           Bool.rec (motive := fun _ => Option (Nat × Nat × Nat × Nat × Bool × Bool × Bool)) none
             (some (kp, ltz, ca, cb, ava, avb, avz)) (avz || (ava && avb)))
          (Nat.blt kp ltz)
theorem mkCutsZF_eq (u : Bool) (z : Nat) (cutsP : List CutP0) :
    mkCutsZF u z cutsP = mkCutsZ u z cutsP := by
  unfold mkCutsZF mkCutsZ
  congr 1; funext c
  rcases c with ⟨d, kp, lt, P, ca, cb, ava, avb⟩
  dsimp only
  simp only [stK_eq, cnF_eq, avF_eq]
  cases Nat.blt kp (Nat.add lt (cn d z))
  · rfl
  · cases av u d P z <;> cases ava <;> cases avb <;> rfl
def pairOKK (u : Bool) (k : Nat) (next : BTree StP) (un : Bool) (sepsS : List SepS) (cutsS : List CutS)
    (kws : List KwD) (s : List Nat) (p : Nat × Nat × List Nat) : Bool :=
  let a := p.1; let b := p.2.1; let rest := p.2.2
  let sepsP := mkSepsP a b sepsS
  let cutsP := mkCutsPF k a b cutsS
  (opsOf u).all fun o =>
    stK (nb o a b) fun z =>
      mem1 z s || Nat.beq z 0 || Nat.beq z full ||
        let sepsZ := mkSepsZ u z sepsP
        sepsZ.any (fun q => q.1 && q.2) ||
          let remK := keeps.filter fun kk =>
            !(Nat.blt k (Nat.add rest.length (Nat.add (bl kk.1) (bl kk.2))) ||
              sepsZ.any (fun q => (!kk.1 || q.1) && (!kk.2 || q.2)))
          remK.isEmpty ||
            let cutsZ := mkCutsZF u z cutsP
            remK.all fun kk =>
              cutsZ.any (fun c => match c with
                | (kp, ltz, ca, cb, ava, avb, avz) =>
                  (!kk.1 || ava) && (!kk.2 || avb) &&
                  Nat.blt (Nat.add (bif avz then kp else Nat.add kp 1)
                    (Nat.add (bif kk.1 then 0 else ca) (bif kk.2 then 0 else cb))) ltz) ||
              (let kid := kidN rest a b z kk.1 kk.2
               (un && stK (h6AuxF 0 kid) fun hk => (btreeGetF next hk).any (fun q => beqL kid q.1)) ||
               (!u && !kws.isEmpty && (Nat.beq kid.length (Nat.add k 1) && kws.any (kwList kid))))
theorem pairOKK_eq (u : Bool) (k : Nat) (next : BTree StP) (un : Bool) (sepsS : List SepS) (cutsS : List CutS)
    (kws : List KwD) (s : List Nat) (p : Nat × Nat × List Nat) :
    pairOKK u k next un sepsS cutsS kws s p = pairOKF u k next un sepsS cutsS kws s p := by
  unfold pairOKK pairOKF
  dsimp only
  simp only [mkCutsPF_eq]
  congr 1; funext o
  simp only [stK_eq, mkCutsZF_eq, h6AuxF_eq, btreeGetF_eq, h6, Bool.or_assoc]
def stOKK (u : Bool) (T : Nat) (t : Tabs) (k : Nat) (next : BTree StP) (st : StP) : Bool :=
  asc st.1 && !(mem1 T st.1) &&
  let sh := splitHints t st.2
  (pairs st.1).all (pairOKK u k next sh.1 (mkSepsS u st.1 sh.2.1) (mkCutsSF u k st.1 sh.2.2.1) sh.2.2.2 st.1)
theorem stOKK_eq (u : Bool) (T : Nat) (t : Tabs) (k : Nat) (next : BTree StP) (st : StP) :
    stOKK u T t k next st = stOKF u T t k next st := by
  unfold stOKK stOKF
  simp only [mkCutsSF_eq]
  congr 1; congr 1; funext p
  exact pairOKK_eq ..
def stOKP (u : Bool) (T : Nat) (t : Tabs) (k : Nat) (next : BTree StP) (p : StP) : Bool :=
  stOKK u T t k next p
def levelOKP (u : Bool) (T : Nat) (t : Tabs) (k : Nat) (next : BTree StP) (D : List StP) : Bool :=
  D.all (stOKP u T t k next)
theorem levelLeaf {u R T E t k next xs} (hB : baseOK T R E = true) (ht : TabsP u R T t)
    (hI : LevelNT u T k next) (h : levelOKP u T t k next xs = true) :
    LevelNT u T (k+1) (.leaf xs) := by
  intro _ p hp
  exact stStep hB ht hI (stOKF_sound (stOKK_eq u T t k next p ▸ List.all_eq_true.mp h p hp))
theorem levelEmpty {u T k} : LevelNT u T k (.leaf []) := by
  intro _ _ hp; cases hp
theorem levelNode {u T k l r} (hl : LevelNT u T k l) (hr : LevelNT u T k r) :
    LevelNT u T k (.node l r) := by
  intro b p hp
  unfold BTree.get at hp
  cases hb : Nat.beq (Nat.land b 1) 0
  · rw [hb, Bool.cond_false] at hp; exact hr _ p hp
  · rw [hb, Bool.cond_true] at hp; exact hl _ p hp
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


theorem wiresLe_of_all {r s : Row} {w0 : List Sig}
    (h : w0.all (fun w => !bit r w || bit s w) = true) : wiresLe r s w0 := by
  intro i hi
  simp only [List.getD_eq_getElem?_getD] at hi ⊢
  by_cases hlt : i < w0.length
  · rw [List.getElem?_eq_getElem hlt, Option.getD_some] at hi ⊢
    have hm := List.all_eq_true.mp h w0[i] (List.getElem_mem hlt)
    simp only [Bool.or_eq_true, Bool.not_eq_true'] at hm
    rcases hm with h0 | h1
    · rw [hi] at h0; exact Bool.noConfusion h0
    · exact h1
  · rw [List.getElem?_eq_none (Nat.le_of_not_lt hlt), Option.getD_none, bit_zero] at hi
    exact Bool.noConfusion hi

theorem one_drop_implies_one_not {gs : List Gate} {w0 : List Sig} {outIdx : Nat} {T : Sig}
    {r0 r1 : Row}
    (hleg : ∀ g ∈ gs, g.op ∈ ({GateOp.and, GateOp.or, GateOp.not} : Set GateOp))
    (hle01 : wiresLe r0 r1 w0)
    (hT0 : bit r0 T = true) (hT1 : bit r1 T = false)
    (hout : (execute gs w0).getD outIdx zero = T) :
    1 ≤ gs.countP isNot := by
  by_contra hlt
  have h0 : gs.countP isNot = 0 := by omega
  have hno : ∀ g ∈ gs, isNot g = false := fun g hg =>
    Bool.eq_false_iff.mpr (List.countP_eq_zero.mp h0 g hg)
  have hfin := mono_exec gs w0 hleg hno hle01 outIdx
  rw [hout, hT0, hT1] at hfin
  exact Bool.noConfusion (hfin rfl)

theorem two_drops_implies_two_nots {gs : List Gate} {w0 : List Sig} {outIdx : Nat} {T : Sig}
    {r0 r1 r2 r3 : Row}
    (hleg : ∀ g ∈ gs, g.op ∈ ({GateOp.and, GateOp.or, GateOp.not} : Set GateOp))
    (hle01 : wiresLe r0 r1 w0) (hle12 : wiresLe r1 r2 w0) (hle23 : wiresLe r2 r3 w0)
    (hT0 : bit r0 T = true) (hT1 : bit r1 T = false)
    (hT2 : bit r2 T = true) (hT3 : bit r3 T = false)
    (hout : (execute gs w0).getD outIdx zero = T) :
    2 ≤ gs.countP isNot := by
  have hge1 := one_drop_implies_one_not hleg hle01 hT0 hT1 hout
  by_contra hlt
  have h1 : gs.countP isNot = 1 := by omega
  obtain ⟨gs1, g, gs2, rfl, hgnot, h1not, h2not⟩ := split_one_not gs h1
  have hleg1 : ∀ x ∈ gs1, x.op ∈ ({GateOp.and, GateOp.or, GateOp.not} : Set GateOp) :=
    fun x hx => hleg x (by simp [hx])
  have hleg2 : ∀ x ∈ gs2, x.op ∈ ({GateOp.and, GateOp.or, GateOp.not} : Set GateOp) :=
    fun x hx => hleg x (by simp [hx])
  let w1 := execute gs1 w0
  have hgop : g.op = .not := by cases ho : g.op <;> simp [isNot, ho] at hgnot ⊢
  let h : Sig := (g.inputs.map (fun i => w1.getD i zero)).headD zero
  have hgv : gv w1 g = neg h := by simp [gv, hgop, h]
  have hout2 : (execute gs2 (w1 ++ [neg h])).getD outIdx zero = T := by
    rw [execute_append] at hout
    change (execute gs2 (w1 ++ [gv w1 g])).getD outIdx zero = T at hout
    rwa [hgv] at hout
  have hw01 : wiresLe r0 r1 w1 := mono_exec gs1 w0 hleg1 h1not hle01
  have hw12 : wiresLe r1 r2 w1 := mono_exec gs1 w0 hleg1 h1not hle12
  have hw23 : wiresLe r2 r3 w1 := mono_exec gs1 w0 hleg1 h1not hle23
  have hh_mono : ∀ {a b : Row}, wiresLe a b w1 → bit a h = true → bit b h = true := by
    intro a b hab
    cases hi : g.inputs with
    | nil => simp [h, hi, bit_zero]
    | cons idx _ => simp only [h, hi, List.map_cons, List.headD_cons]; exact hab idx
  cases hb1 : bit r1 h
  · have hb0 : bit r0 h = false := by
      cases h0 : bit r0 h
      · rfl
      · have := hh_mono hw01 h0; rw [hb1] at this; exact Bool.noConfusion this
    have hle_neg : wiresLe r0 r1 (w1 ++ [neg h]) :=
      wiresLe_append_not hw01 (by rw [bit_neg, bit_neg, hb0, hb1]; exact id)
    have hfin := mono_exec gs2 (w1 ++ [neg h]) hleg2 h2not hle_neg outIdx
    rw [hout2, hT0, hT1] at hfin; exact Bool.noConfusion (hfin rfl)
  · have hb2 : bit r2 h = true := hh_mono hw12 hb1
    have hb3 : bit r3 h = true := hh_mono hw23 hb2
    have hle_neg : wiresLe r2 r3 (w1 ++ [neg h]) :=
      wiresLe_append_not hw23 (by rw [bit_neg, bit_neg, hb2, hb3]; exact id)
    have hfin := mono_exec gs2 (w1 ++ [neg h]) hleg2 h2not hle_neg outIdx
    rw [hout2, hT2, hT3] at hfin; exact Bool.noConfusion (hfin rfl)

namespace LB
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
def w3:=0xffff0000ffff0000ffff0000ffff0000
def w4:=0xff00ff00ff00ff00ff00ff00ff00ff00
def w5:=0xffffff00ffffff00ffffff00ffffff00
def w6:=0xcccc0000cccc0000cccc0000cccc0000
def w7:=0x33003300330033003300330033003300
def w8:=0xcccc0000cccc0000cccc0000cccc
def w9:=0xcccccc00cccccc00cccccc00cccccc00
def w10:=0xf0f0f000f0f0f000f0f0f000f0f0f00
def w11:=0xff000000ff000000ff000000ff0000
def w12:=0xaaaaaa00aaaaaa00aaaaaa00aaaaaa00
def w13:=0x33333300333333003333330033333300
def w14:=0xffccff00ffccff00ffccff00ffccff00
def w15:=0xfff0fff0fff0fff0fff0fff0fff0fff0
def w16:=0xaaa0aaa0aaa0aaa0aaa0aaa0aaa0aaa0
def w17:=0xff000000ff000000ff000000ff00
def w18:=0xf000f000f000f000f000f000f000f00
def w19:=0x33330000333300003333000033330000
def w20:=0xffccffccffccffccffccffccffccffcc
def w21:=0xaaaa2222aaaa2222aaaa2222aaaa2222
def w22:=0xffff3300ffff3300ffff3300ffff3300
def w23:=0xf0f00000f0f00000f0f00000f0f0000
def w24:=0xaa88aa88aa88aa88aa88aa88aa88aa88
def w25:=0xf0f0f000f0f0f000f0f0f000f0f0f000
def w26:=0xff000000ff000000ff000000ff000000
def w27:=0xffffccccffffccccffffccccffffcccc
def w28:=0xcc00cc00cc00cc00cc00cc00cc00cc
def w29:=0xfffff0f0fffff0f0fffff0f0fffff0f0
def w30:=0x3300ff003300ff003300ff003300ff00
def w31:=0xaa00aa00aa00aa00aa00aa00aa00aa00
def w32:=0xccff0000ccff0000ccff0000ccff0000
def w33:=0xf0f0fcfcf0f0fcfcf0f0fcfcf0f0fcfc
def w34:=0xc0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c
def w35:=0x33303330333033303330333033303330
def w36:=0xfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfc
def w37:=0xaa00aa00aa00aa00aa00aa00aa00aa
def w38:=0x3333cccc3333cccc3333cccc3333cccc
def w39:=0xaa88aa00aa88aa00aa88aa00aa88aa00
def w40:=0xa2a2a2a2a2a2a2a2a2a2a2a2a2a2a2a2
def w41:=0xfaf0faf0faf0faf0faf0faf0faf0faf0
def w42:=0xcc00cc00cc00cc00cc00cc00cc00cc00
def w43:=0xf0f03030f0f03030f0f03030f0f03030
def w44:=0xffcc0000ffcc0000ffcc0000ffcc0000
def w45:=0xccffccccccffccccccffccccccffcccc
def w46:=0xffff00ccffff00ccffff00ccffff00cc
def w47:=0x330000003300000033000000330000
def w48:=0xffff0000ffff0000ffff0000ffff00
def w49:=0xa0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a
def w50:=0x3333ff003333ff003333ff003333ff00
def w51:=0xaaaa2200aaaa2200aaaa2200aaaa2200
def w52:=0xff00ffccff00ffccff00ffccff00ffcc
def w53:=0xfff00000fff00000fff00000fff00000
def w54:=0xffcc0000ffcc0000ffcc0000ffcc
def w55:=0xfff00000fff00000fff00000fff0
def w56:=0xfafafafafafafafafafafafafafafafa
def w57:=0xff0fff00ff0fff00ff0fff00ff0fff00
def w58:=0xff33ff00ff33ff00ff33ff00ff33ff00
def w59:=0xf0000000f0000000f0000000f0000
def w60:=0xff00cc00ff00cc00ff00cc00ff00cc
def w61:=0xff00f000ff00f000ff00f000ff00f0
def w62:=0xf0f03000f0f03000f0f03000f0f0300
def w63:=0xcc00cccccc00cccccc00cccccc00cccc
def w64:=0xf3f30000f3f30000f3f30000f3f30000
def w65:=0xffff0f00ffff0f00ffff0f00ffff0f00
def w66:=0xffffcc00ffffcc00ffffcc00ffffcc00
def w67:=0xcc000000cc000000cc000000cc
def w68:=0xffcccc00ffcccc00ffcccc00ffcccc
def w69:=0x55505550555055505550555055505550
def w70:=0xcccf0000cccf0000cccf0000cccf0000
def w71:=0xf0f03000f0f03000f0f03000f0f03000
def w72:=0xff003300ff003300ff003300ff003300
def w73:=0xff0cff0cff0cff0cff0cff0cff0cff0c
def w74:=0xff330000ff330000ff330000ff330000
def w75:=0xfffcff00fffcff00fffcff00fffcff00
def w76:=0xffff0c0cffff0c0cffff0c0cffff0c0c
def w77:=0xffffffccffffffccffffffccffffffcc
def w78:=0xfcfc0000fcfc0000fcfc0000fcfc
def w79:=0xf0f0f0c0f0f0f0c0f0f0f0c0f0f0f0c
def w80:=0x33333030333330303333303033333030
def w81:=0x88888888888888888888888888888888
def w82:=0x88aa88aa88aa88aa88aa88aa88aa88aa
def w83:=0xcceecceecceecceecceecceecceeccee
def w84:=0xf0ff0000f0ff0000f0ff0000f0ff0000
def w85:=0xf0fff0f0f0fff0f0f0fff0f0f0fff0f0
def w86:=0xf3f0f3f0f3f0f3f0f3f0f3f0f3f0f3f0
def w87:=0xffaaffaaffaaffaaffaaffaaffaaffaa
def w88:=0xffff3330ffff3330ffff3330ffff3330
def w89:=0xfffffff0fffffff0fffffff0fffffff0
def w90:=0xcc000000cc000000cc000000cc0000
def w91:=0x3000300030003000300030003000300
def w92:=0xf0a0f0a0f0a0f0a0f0a0f0a0f0a0f0a
def w93:=0xf0c0f0c0f0c0f0c0f0c0f0c0f0c0f0c
def w94:=0x22222222222222222222222222222222
def w95:=0x33333330333333303333333033333330
def w96:=0x55005500550055005500550055005500
def w97:=0xa0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0
def w98:=0xaa88aaaaaa88aaaaaa88aaaaaa88aaaa
def w99:=0xaaa0aaaaaaa0aaaaaaa0aaaaaaa0aaaa
def w100:=0xaaaaaa22aaaaaa22aaaaaa22aaaaaa22
def w101:=0xbbaabbaabbaabbaabbaabbaabbaabbaa
def w102:=0xccccccc0ccccccc0ccccccc0ccccccc0
def w103:=0xccffcc00ccffcc00ccffcc00ccffcc00
def w104:=0xf0f0f0fcf0f0f0fcf0f0f0fcf0f0f0fc
def w105:=0xfcfc0000fcfc0000fcfc0000fcfc0000
def w106:=0xffcc3300ffcc3300ffcc3300ffcc3300
def w107:=0xffccccccffccccccffccccccffcccccc
def w108:=0xfffcfffcfffcfffcfffcfffcfffcfffc
def w109:=0xa000a000a000a000a000a000a000a
def w110:=0xcccccc00cccccc00cccccc00cccccc
def w111:=0xfa00fa00fa00fa00fa00fa00fa00fa
def w112:=0xa000a000a000a000a000a000a000a00
def w113:=0xf0c0f000f0c0f000f0c0f000f0c0f00
def w114:=0xf0fcfcc0f0fcfcc0f0fcfcc0f0fcfcc
def w115:=0x11001100110011001100110011001100
def w116:=0x30303030303030303030303030303030
def w117:=0x3300ffcc3300ffcc3300ffcc3300ffcc
def w118:=0x3330fff03330fff03330fff03330fff0
def w119:=0x50505050505050505050505050505050
def w120:=0x50f050f050f050f050f050f050f050f0
def w121:=0x555f5500555f5500555f5500555f5500
def w122:=0x55775500557755005577550055775500
def w123:=0xa0aaa0aaa0aaa0aaa0aaa0aaa0aaa0aa
def w124:=0xaaaa0a00aaaa0a00aaaa0a00aaaa0a00
def w125:=0xaaaaaa88aaaaaa88aaaaaa88aaaaaa88
def w126:=0xaaaaaaa0aaaaaaa0aaaaaaa0aaaaaaa0
def w127:=0xc0c0ccccc0c0ccccc0c0ccccc0c0cccc
def w128:=0xcccc00cccccc00cccccc00cccccc00cc
def w129:=0xccccffccccccffccccccffccccccffcc
def w130:=0xcfcccfcccfcccfcccfcccfcccfcccfcc
def w131:=0xcfcfcccccfcfcccccfcfcccccfcfcccc
def w132:=0xeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeee
def w133:=0xf0faf0faf0faf0faf0faf0faf0faf0fa
def w134:=0xf0fff000f0fff000f0fff000f0fff000
def w135:=0xf300f300f300f300f300f300f300f300
def w136:=0xfa00fa00fa00fa00fa00fa00fa00fa00
def w137:=0xff0cff00ff0cff00ff0cff00ff0cff00
def w138:=0xff33cc00ff33cc00ff33cc00ff33cc00
def w139:=0xfff0f0f0fff0f0f0fff0f0f0fff0f0f0
def w140:=0xfff30000fff30000fff30000fff30000
def w141:=0xffff000cffff000cffff000cffff000c
def w142:=0xc0c00000c0c00000c0c00000c0c
def w143:=0xcfcc0000cfcc0000cfcc0000cfcc
def w144:=0xf3f00000f3f00000f3f00000f3f0
def w145:=0xff0c0000ff0c0000ff0c0000ff0c
def w146:=0xfffc0000fffc0000fffc0000fffc
def w147:=0xc000c000c000c000c000c000c000c
def w148:=0xfff00000fff00000fff00000fff00
def w149:=0x33ff000033ff000033ff000033ff00
def w150:=0xcf00cc00cf00cc00cf00cc00cf00cc
def w151:=0xf3000000f3000000f3000000f30000
def w152:=0xf300f000f300f000f300f000f300f0
def w153:=0xfc00fc00fc00fc00fc00fc00fc00fc
def w154:=0xff000c00ff000c00ff000c00ff000c
def w155:=0xff00fc00ff00fc00ff00fc00ff00fc
def w156:=0x3030000030300000303000003030000
def w157:=0xb0a0b0a0b0a0b0a0b0a0b0a0b0a0b0a
def w158:=0xc0c00000c0c00000c0c00000c0c0000
def w159:=0xc0cff0c0c0cff0c0c0cff0c0c0cff0c
def w160:=0xcff0c0c0cff0c0c0cff0c0c0cff0c0c
def w161:=0xf00cfcc0f00cfcc0f00cfcc0f00cfcc
def w162:=0xf0f0c0c0f0f0c0c0f0f0c0c0f0f0c0c
def w163:=0xf0f0fcc0f0f0fcc0f0f0fcc0f0f0fcc
def w164:=0xf0fcf000f0fcf000f0fcf000f0fcf00
def w165:=0xfcf00cc0fcf00cc0fcf00cc0fcf00cc
def w166:=0x22002200220022002200220022002200
def w167:=0x2a2a2a2a2a2a2a2a2a2a2a2a2a2a2a2a
def w168:=0x32323232323232323232323232323232
def w169:=0x33023302330233023302330233023302
def w170:=0x33223322332233223322332233223322
def w171:=0x33303300333033003330330033303300
def w172:=0x333333cc333333cc333333cc333333cc
def w173:=0x33aa33aa33aa33aa33aa33aa33aa33aa
def w174:=0x33cc33cc33cc33cc33cc33cc33cc33cc
def w175:=0x33ff000033ff000033ff000033ff0000
def w176:=0x33ff00cc33ff00cc33ff00cc33ff00cc
def w177:=0x33ff30f033ff30f033ff30f033ff30f0
def w178:=0x44444444444444444444444444444444
def w179:=0x4c4c4c4c4c4c4c4c4c4c4c4c4c4c4c4c
def w180:=0x54545454545454545454545454545454
def w181:=0x5550ddd05550ddd05550ddd05550ddd0
def w182:=0x55aa55aa55aa55aa55aa55aa55aa55aa
def w183:=0x5d5d5d005d5d5d005d5d5d005d5d5d00
def w184:=0xa8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8
def w185:=0xaaa0eeecaaa0eeecaaa0eeecaaa0eeec
def w186:=0xaaa8aa00aaa8aa00aaa8aa00aaa8aa00
def w187:=0xaaa8aaa0aaa8aaa0aaa8aaa0aaa8aaa0
def w188:=0xaaaa2220aaaa2220aaaa2220aaaa2220
def w189:=0xaeaeae0caeaeae0caeaeae0caeaeae0c
def w190:=0xb0b0b0b0b0b0b0b0b0b0b0b0b0b0b0b0
def w191:=0xc0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0
def w192:=0xc0ccc0ccc0ccc0ccc0ccc0ccc0ccc0cc
def w193:=0xc8c8c8c8c8c8c8c8c8c8c8c8c8c8c8c8
def w194:=0xcc00ff00cc00ff00cc00ff00cc00ff00
def w195:=0xcc33cccccc33cccccc33cccccc33cccc
def w196:=0xccc0ccc0ccc0ccc0ccc0ccc0ccc0ccc0
def w197:=0xccccc0c0ccccc0c0ccccc0c0ccccc0c0
def w198:=0xccccff00ccccff00ccccff00ccccff00
def w199:=0xccceccceccceccceccceccceccceccce
def w200:=0xccfeccfeccfeccfeccfeccfeccfeccfe
def w201:=0xcf0fcc00cf0fcc00cf0fcc00cf0fcc00
def w202:=0xcfcc0000cfcc0000cfcc0000cfcc0000
def w203:=0xcfcc0f00cfcc0f00cfcc0f00cfcc0f00
def w204:=0xd0d0d0d0d0d0d0d0d0d0d0d0d0d0d0d0
def w205:=0xeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaea
def w206:=0xecececececececececececececececec
def w207:=0xf000ff00f000ff00f000ff00f000ff00
def w208:=0xf0f0fff0f0f0fff0f0f0fff0f0f0fff0
def w209:=0xf0f30000f0f30000f0f30000f0f30000
def w210:=0xf0fcf0fcf0fcf0fcf0fcf0fcf0fcf0fc
def w211:=0xf2f0f2f0f2f0f2f0f2f0f2f0f2f0f2f0
def w212:=0xf2f2f2f2f2f2f2f2f2f2f2f2f2f2f2f2
def w213:=0xf3f00000f3f00000f3f00000f3f00000
def w214:=0xf3f3f0f0f3f3f0f0f3f3f0f0f3f3f0f0
def w215:=0xf3f3f300f3f3f300f3f3f300f3f3f300
def w216:=0xf4f4f4f4f4f4f4f4f4f4f4f4f4f4f4f4
def w217:=0xf500f500f500f500f500f500f500f500
def w218:=0xf5f0f5f0f5f0f5f0f5f0f5f0f5f0f5f0
def w219:=0xfcf0fcf0fcf0fcf0fcf0fcf0fcf0fcf0
def w220:=0xfcfcf0f0fcfcf0f0fcfcf0f0fcfcf0f0
def w221:=0xff00cc00ff00cc00ff00cc00ff00cc00
def w222:=0xff00ccccff00ccccff00ccccff00cccc
def w223:=0xff00f000ff00f000ff00f000ff00f000
def w224:=0xff00ff0cff00ff0cff00ff0cff00ff0c
def w225:=0xff00fffcff00fffcff00fffcff00fffc
def w226:=0xff030000ff030000ff030000ff030000
def w227:=0xff03ff00ff03ff00ff03ff00ff03ff00
def w228:=0xff0aff0aff0aff0aff0aff0aff0aff0a
def w229:=0xff0c0000ff0c0000ff0c0000ff0c0000
def w230:=0xff0c0c0cff0c0c0cff0c0c0cff0c0c0c
def w231:=0xff0fff0cff0fff0cff0fff0cff0fff0c
def w232:=0xff33f030ff33f030ff33f030ff33f030
def w233:=0xff33ff30ff33ff30ff33ff30ff33ff30
def w234:=0xffcc00ccffcc00ccffcc00ccffcc00cc
def w235:=0xffcfff00ffcfff00ffcfff00ffcfff00
def w236:=0xfff03330fff03330fff03330fff03330
def w237:=0xfff3ff00fff3ff00fff3ff00fff3ff00
def w238:=0xfffc0000fffc0000fffc0000fffc0000
def w239:=0xfffcfff0fffcfff0fffcfff0fffcfff0
def w240:=0xffff00fcffff00fcffff00fcffff00fc
def w241:=0xffff0f0cffff0f0cffff0f0cffff0f0c
def w242:=0xfffffcfcfffffcfcfffffcfcfffffcfc
def w243:=0xffffff0cffffff0cffffff0cffffff0c
def w244:=0xffffffff00000000ffffffff00000000
def s1_T : Nat := 0x18181818181818181818181818181818
def s1_R : List Nat := [0,1,2]
def s1_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,0,4)]
theorem s1_B : baseOK s1_T s1_R s1_E = true := rfl
def s1_Z : List SliceD := []
theorem s1_Y : ∀ s ∈ s1_Z, SliceN true s1_R s1_T s := by
  intro s hs; cases hs
def s1_C : RTree (Nat × List (Nat × Nat × Nat)) := RE
def s1_t : Tabs := (0,9,s1_C.map (mkCut true s1_Z),(RN (RN (RN (RN (RL (4,5)) (RL (4,2))) (RL (4,0))) (RN (RL (4,6)) (RL (3,0)))) (RN (RN (RL (3,2)) (RL (3,7))) (RN (RL (3,1)) (RL (4,1))))),RE)
theorem s1_W : TabsP true s1_R s1_T s1_t := ⟨cutsGoodT s1_Y (rfl),RTree.allB_ok (rfl),RTree.allB_ok (rfl)⟩
noncomputable def s1_D1 : BTree StP := BL []
theorem s1_I1 : LevelNT true s1_T 1 s1_D1 := levelEmpty
noncomputable def s1_G2x0:=[([w1,w206,w0],[3,2,6,5,1]),([w184,w2,w0],[1,2,5,6]),([w1,w2,w212],[1,2,4,3,6]),([w1,w2,w204],[3,4,2,1,5])]
noncomputable def s1_G2x1:=[([w34,w116,w1],[1,2,9]),([w1,w190,w2],[2,1,3,4,5]),([w1,w193,w0],[1,4,3,5,6]),([w2,w205,w0],[1,2,4,6,5]),([w179,w1,w0],[1,2,4,3]),([w167,w2,w0],[1,2,4,3]),([w1,w2,w216],[1,4,3,2,6]),([w168,w1,w0],[3,4,1,2]),([w180,w2,w0],[1,2,3,4]),([w81,w132,w0],[6,5,7]),([w49,w119,w2],[3,4,8])]
noncomputable def s1_D2:=(BN (BL s1_G2x0) (BL s1_G2x1))
set_option maxHeartbeats 0 in theorem s1_C2x0 : K true s1_T s1_t 1 s1_D1 s1_G2x0 = true := rfl
set_option maxHeartbeats 0 in theorem s1_C2x1 : K true s1_T s1_t 1 s1_D1 s1_G2x1 = true := rfl
theorem s1_I2 : LevelNT true s1_T 2 s1_D2 := (LN (LL s1_B s1_W s1_I1 s1_C2x0) (LL s1_B s1_W s1_I1 s1_C2x1))
noncomputable def s1_G3x0:=[([w97,w1,w2,w0],[3,4,1,6,2,8,5,0]),([w49,w1,w2,w0],[3,4,2,6,5,1,0]),([w119,w1,w2,w0],[4,3,1,5,2,6,0]),([w1,w2,w0,w56],[4,3,1,8,6,2,5,0]),([w116,w1,w2,w0],[2,1,3,5,4,6,0]),([w1,w2,w0,w36],[1,2,9,3,6,4,5,0]),([w1,w191,w2,w0],[1,2,3,6,9,5,4,0]),([w34,w1,w2,w0],[1,2,4,6,5,3,0]),([w81,w1,w2,w0],[5,6,2,4,3,1,0]),([w1,w2,w132,w0],[6,5,2,4,1,3,0]),([w94,w1,w2,w0],[5,6,1,4,3,2,7,0]),([w178,w1,w2,w0],[5,6,2,3,1,4,7,0])]
noncomputable def s1_D3:=(BL s1_G3x0)
set_option maxHeartbeats 0 in theorem s1_C3x0 : K true s1_T s1_t 2 s1_D2 s1_G3x0 = true := rfl
theorem s1_I3 : LevelNT true s1_T 3 s1_D3 := (LL s1_B s1_W s1_I2 s1_C3x0)
noncomputable def s1_G4x0:=[([w1,w2,w0],[1,2,3,4,5,6,0])]
noncomputable def s1_D4:=(BL s1_G4x0)
theorem s1_C4x0 : K true s1_T s1_t 3 s1_D3 s1_G4x0 = true := rfl
theorem s1_I4 : LevelNT true s1_T 4 s1_D4 := (LL s1_B s1_W s1_I3 s1_C4x0)
theorem s1_L : LowN true s1_R s1_T 5 := lowSearchT s1_B s1_I4 63 (rfl)
def s2_T : Nat := 0x82828282828282828282828282828282
def s2_R : List Nat := [0,1,2]
def s2_E : List (Nat × Nat × Nat) := [(0,0,1),(1,1,3),(2,1,5)]
theorem s2_B : baseOK s2_T s2_R s2_E = true := rfl
def s2_Z : List SliceD := []
theorem s2_Y : ∀ s ∈ s2_Z, SliceN true s2_R s2_T s := by
  intro s hs; cases hs
def s2_C : RTree (Nat × List (Nat × Nat × Nat)) := RE
def s2_t : Tabs := (0,7,s2_C.map (mkCut true s2_Z),(RN (RN (RN (RL (1,0)) (RL (1,5))) (RN (RL (1,3)) (RL (7,3)))) (RN (RN (RL (7,6)) (RL (1,4))) (RL (7,5)))),RE)
theorem s2_W : TabsP true s2_R s2_T s2_t := ⟨cutsGoodT s2_Y (rfl),RTree.allB_ok (rfl),RTree.allB_ok (rfl)⟩
noncomputable def s2_D0 : BTree StP := BL []
theorem s2_I0 : LevelNT true s2_T 0 s2_D0 := levelEmpty
noncomputable def s2_G1x0:=[([w94,w97],[1,4]),([w49,w81],[1,3,2])]
noncomputable def s2_D1:=(BL s2_G1x0)
theorem s2_C1x0 : K true s2_T s2_t 0 s2_D0 s2_G1x0 = true := rfl
theorem s2_I1 : LevelNT true s2_T 1 s2_D1 := (LL s2_B s2_W s2_I0 s2_C1x0)
noncomputable def s2_G2x0:=[([w97,w1,w2],[3,4,2,1,0]),([w49,w1,w2],[4,3,1,2,0]),([w81,w1,w0],[3,4,1,2,6,0]),([w94,w1,w0],[5,1,3,4,2,0])]
noncomputable def s2_D2:=(BL s2_G2x0)
set_option maxHeartbeats 0 in theorem s2_C2x0 : K true s2_T s2_t 1 s2_D1 s2_G2x0 = true := rfl
theorem s2_I2 : LevelNT true s2_T 2 s2_D2 := (LL s2_B s2_W s2_I1 s2_C2x0)
noncomputable def s2_G3x0:=[([w1,w2,w0],[1,2,3,5,4,7,0])]
noncomputable def s2_D3:=(BL s2_G3x0)
theorem s2_C3x0 : K true s2_T s2_t 2 s2_D2 s2_G3x0 = true := rfl
theorem s2_I3 : LevelNT true s2_T 3 s2_D3 := (LL s2_B s2_W s2_I2 s2_C3x0)
theorem s2_L : LowN true s2_R s2_T 4 := lowSearchT s2_B s2_I3 63 (rfl)
def s3_T : Nat := 0xacacacacacacacacacacacacacacacac
def s3_R : List Nat := [0,1,2]
def s3_E : List (Nat × Nat × Nat) := [(0,4,5),(1,0,2),(2,1,5)]
theorem s3_B : baseOK s3_T s3_R s3_E = true := rfl
def s3_Z : List SliceD := []
theorem s3_Y : ∀ s ∈ s3_Z, SliceN true s3_R s3_T s := by
  intro s hs; cases hs
def s3_C : RTree (Nat × List (Nat × Nat × Nat)) := RE
def s3_t : Tabs := (0,6,s3_C.map (mkCut true s3_Z),(RN (RN (RN (RL (2,1)) (RL (5,1))) (RL (3,6))) (RN (RN (RL (2,0)) (RL (2,4))) (RL (5,4)))),RE)
theorem s3_W : TabsP true s3_R s3_T s3_t := ⟨cutsGoodT s3_Y (rfl),RTree.allB_ok (rfl),RTree.allB_ok (rfl)⟩
noncomputable def s3_D1 : BTree StP := BL []
theorem s3_I1 : LevelNT true s3_T 1 s3_D1 := levelEmpty
noncomputable def s3_G2x0:=[([w1,w2,w0],[2,4,5,1,3,6])]
noncomputable def s3_D2:=(BL s3_G2x0)
theorem s3_C2x0 : K true s3_T s3_t 1 s3_D1 s3_G2x0 = true := rfl
theorem s3_I2 : LevelNT true s3_T 2 s3_D2 := (LL s3_B s3_W s3_I1 s3_C2x0)
theorem s3_L : LowN true s3_R s3_T 3 := lowSearchT s3_B s3_I2 63 (rfl)
def s4_T : Nat := 0x89a089a089a089a089a089a089a089a0
def s4_R : List Nat := [0,1,2,3]
def s4_E : List (Nat × Nat × Nat) := [(0,4,5),(1,8,10),(2,1,5),(3,0,8)]
theorem s4_B : baseOK s4_T s4_R s4_E = true := rfl
def s4_Z : List SliceD := [(0x33333333333333333333333333333333,5,[0,2,3]),(0xf0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f,4,[3,0,1]),(0xaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa,3,[1,2,3])]
theorem s4_Y : ∀ s ∈ s4_Z, SliceN true s4_R s4_T s := by
  unfold s4_Z
  simp only [List.forall_mem_cons]
  exact ⟨mkSlice (w:=0) s4_B s1_B s1_L rfl,mkSlice (w:=0) s4_B s2_B s2_L rfl,mkSlice (w:=1) s4_B s3_B s3_L rfl,by simp⟩
def s4_C : RTree (Nat × List (Nat × Nat × Nat)) := (RN (RN (RN (RN (RN (RL (2,[])) (RL (0,[(3,1,2)]))) (RN (RL (1,[(0,0,1)])) (RL (0,[(1,0,2),(2,3,1)])))) (RN (RN (RL (1,[(2,0,2)])) (RL (0,[(2,1,2)]))) (RL (0,[(1,1,2),(2,3,0)])))) (RN (RN (RN (RL (0,[])) (RL (0,[(1,1,2)]))) (RN (RL (0,[(1,0,2)])) (RL (0,[(2,0,1),(3,3,2)])))) (RN (RN (RL (1,[(2,0,2),(0,0,1)])) (RL (1,[(2,0,1)]))) (RL (1,[(0,0,2)]))))) (RN (RN (RN (RN (RL (1,[])) (RL (0,[(2,0,1)]))) (RN (RL (0,[(0,0,2)])) (RL (0,[(1,0,1)])))) (RN (RN (RL (0,[(2,0,2)])) (RL (0,[(0,1,2)]))) (RL (0,[(3,0,2)])))) (RN (RN (RN (RL (0,[(0,0,2),(1,3,1)])) (RL (1,[(2,0,1),(0,0,2)]))) (RL (0,[(2,0,1),(1,3,2)]))) (RN (RN (RL (0,[(1,1,2),(0,3,0)])) (RL (0,[(2,0,2),(3,0,2)]))) (RL (0,[(3,1,2),(2,1,2)]))))))
def s4_t : Tabs := (27,30,s4_C.map (mkCut true s4_Z),(RN (RN (RN (RN (RN (RL (8,10)) (RL (7,6))) (RN (RL (11,9)) (RL (8,4)))) (RN (RN (RL (5,1)) (RL (15,3))) (RN (RL (7,3)) (RL (8,14))))) (RN (RN (RN (RL (5,4)) (RL (8,3))) (RN (RL (15,14)) (RL (5,2)))) (RN (RN (RL (8,0)) (RL (7,14))) (RL (5,3))))) (RN (RN (RN (RN (RL (8,12)) (RL (5,6))) (RN (RL (5,13)) (RL (11,10)))) (RN (RN (RL (15,13)) (RL (11,14))) (RN (RL (5,9)) (RL (11,13))))) (RN (RN (RN (RL (8,9)) (RL (8,1))) (RN (RL (7,13)) (RL (7,10)))) (RN (RN (RL (11,3)) (RL (15,12))) (RL (11,2)))))),RE)
theorem s4_W : TabsP true s4_R s4_T s4_t := ⟨cutsGoodT s4_Y (rfl),RTree.allB_ok (rfl),RTree.allB_ok (rfl)⟩
noncomputable def s4_D1 : BTree StP := BL []
theorem s4_I1 : LevelNT true s4_T 1 s4_D1 := levelEmpty
noncomputable def s4_G2x0:=[([w7,w16,w41],[9,1,4]),([w7,w16,w56],[9,1,4]),([w18,w7,w16],[6,1,3,4]),([w7,w82,w41],[4,5,9]),([w7,w101,w41],[5,4,1,3,37]),([w91,w7,w16],[3,4,1])]
noncomputable def s4_D2:=(BL s4_G2x0)
set_option maxHeartbeats 0 in theorem s4_C2x0 : K true s4_T s4_t 1 s4_D1 s4_G2x0 = true := rfl
theorem s4_I2 : LevelNT true s4_T 2 s4_D2 := (LL s4_B s4_W s4_I1 s4_C2x0)
noncomputable def s4_G3x0:=[([w1,w199,w0,w4],[3,1,4,2,13,33]),([w35,w69,w0,w4],[3,1,2,13,8,12,4,31]),([w35,w31,w1,w0],[1,2,9,13,4,14,8]),([w7,w16,w0],[3,4,1,6,2,37,0]),([w7,w69,w0,w15],[3,4,1,6,5,50,38]),([w109,w7,w1,w0],[3,4,9,6,5,42,38]),([w7,w16,w0,w4],[3,4,2,9,6,7,37,0])]
noncomputable def s4_G3x1:=[([w37,w35,w1,w0],[1,13,2,12,8,3,31]),([w7,w16,w1,w0],[1,6,2,3,5,34,37,0]),([w7,w1,w0,w41],[3,9,1,6,37,2]),([w169,w1,w0,w4],[3,4,1,2,15,33]),([w1,w83,w0,w15],[1,18,4,7,8,6,5]),([w16,w2,w41,w4],[1,7,9,14,32,0])]
noncomputable def s4_G3x2:=[([w115,w82,w0,w4],[2,5,3,24,7,31]),([w7,w1,w56,w15],[3,2,9,1,5,7,4,34,0]),([w111,w7,w1,w0],[4,3,2,5,12]),([w1,w200,w0,w4],[1,4,3,5,2,33]),([w7,w1,w41,w4],[3,2,5,11,9,1,7]),([w7,w1,w211,w4],[3,2,5,11,6,1,7]),([w7,w1,w0,w136],[3,1,6,5,11,22,2,34]),([w16,w2,w56,w4],[1,7,9,14,4,0]),([w182,w2,w0,w4],[1,3,2,16,9,15,19,5,32,31]),([w18,w16,w2,w4],[3,1,6,32,7,12,0])]
noncomputable def s4_G3x3:=[([w7,w69,w0,w4],[2,5,3,4,12])]
noncomputable def s4_G3x4:=[([w37,w7,w31,w0],[2,5,11,4,19,33]),([w18,w1,w83,w0],[18,4,1,6,2]),([w37,w173,w1,w0],[2,5,1,6,19,33]),([w112,w7,w1,w0],[1,9,2,5,4,34]),([w18,w7,w1,w86],[8,2,3,4,26,32]),([w91,w7,w1,w15],[3,4,5,46,32,0]),([w49,w18,w7,w1],[2,8,1,9,4]),([w7,w123,w1,w0],[6,1,2,5,3]),([w7,w1,w41],[3,1,9,5,2,37,0]),([w7,w31,w1,w41],[1,9,2,5,11,8]),([w7,w82,w31,w0],[4,2,8,5,31,0]),([w18,w7,w1,w15],[3,4,6,5,32,46,0])]
noncomputable def s4_G3x5:=[([w7,w1,w0,w133],[3,4,9,6,2]),([w7,w16,w0,w15],[3,4,9,6,7,8,0]),([w7,w120,w31,w1],[1,9,2,5,4,34]),([w92,w7,w1,w4],[5,2,3,4,12]),([w7,w31,w101,w0],[2,8,4,5,1,11,3,37,0]),([w157,w7,w1,w4],[5,2,3,4,12]),([w35,w16,w0,w4],[1,3,2,4,6,10,14,38])]
noncomputable def s4_D3:=(BN (BN (BL s4_G3x0) (BL s4_G3x1)) (BN (BL s4_G3x2) (BN (BL s4_G3x3) (BN (BL s4_G3x4) (BL s4_G3x5)))))
set_option maxHeartbeats 0 in theorem s4_C3x0 : K true s4_T s4_t 2 s4_D2 s4_G3x0 = true := rfl
set_option maxHeartbeats 0 in theorem s4_C3x1 : K true s4_T s4_t 2 s4_D2 s4_G3x1 = true := rfl
set_option maxHeartbeats 0 in theorem s4_C3x2 : K true s4_T s4_t 2 s4_D2 s4_G3x2 = true := rfl
theorem s4_C3x3 : K true s4_T s4_t 2 s4_D2 s4_G3x3 = true := rfl
set_option maxHeartbeats 0 in theorem s4_C3x4 : K true s4_T s4_t 2 s4_D2 s4_G3x4 = true := rfl
set_option maxHeartbeats 0 in theorem s4_C3x5 : K true s4_T s4_t 2 s4_D2 s4_G3x5 = true := rfl
theorem s4_I3 : LevelNT true s4_T 3 s4_D3 := (LN (LN (LL s4_B s4_W s4_I2 s4_C3x0) (LL s4_B s4_W s4_I2 s4_C3x1)) (LN (LL s4_B s4_W s4_I2 s4_C3x2) (LN (LL s4_B s4_W s4_I2 s4_C3x3) (LN (LL s4_B s4_W s4_I2 s4_C3x4) (LL s4_B s4_W s4_I2 s4_C3x5)))))
noncomputable def s4_G4x0:=[([w92,w1,w2,w0,w4],[1,8,6,4,3,10,31]),([w109,w1,w2,w0,w4],[1,3,4,6,7,10,5,8,38,0]),([w16,w1,w2,w0,w4],[9,2,10,7,1,3,6,39,34,0]),([w49,w7,w1,w0,w4],[1,8,9,2,3,4,5,6,7,27,11,0]),([w7,w1,w0,w4,w15],[3,4,2,9,6,12,5,35,45,0])]
noncomputable def s4_G4x1:=[([w1,w2,w0,w218,w4],[3,1,8,10,6,9,31,2,11,32]),([w1,w2,w0,w41,w4],[3,1,7,6,10,39,2,0]),([w7,w1,w0,w86,w4],[3,4,8,2,26,29,6,12,5,35,33,0]),([w16,w2,w0,w4],[1,17,2,10,6,39,38,0]),([w35,w1,w0,w4],[1,17,4,13,2,8,10,6,33,0]),([w31,w1,w2,w0,w15],[1,6,2,3,7,4,14,8,28,5,32,31,0]),([w37,w1,w2,w0,w15],[1,10,4,11,7,6,3,32,5,31,0]),([w1,w2,w0,w4,w228],[3,1,4,2,6,8,21,7,42,32,31,0]),([w7,w1,w0,w15],[3,4,1,6,2,8,35,7,5,45,51,0]),([w69,w2,w0,w4,w15],[1,3,6,10,2,14,5,8,32,38,43,0])]
noncomputable def s4_G4x2:=[([w35,w1,w0,w4,w15],[3,1,4,6,10,35,13,33,0])]
noncomputable def s4_G4x3:=[([w49,w18,w1,w2,w4],[1,2,10,9,5,3,21,6,11,31,32,0]),([w37,w1,w83,w0,w4],[2,5,1,7,4,18,8,16,36]),([w115,w7,w1,w0,w4],[5,2,3,11,1,4,12,40,31,0]),([w7,w1,w0,w56,w4],[1,6,8,3,5,7,22,4,11,2,0]),([w37,w31,w2,w0,w4],[1,2,5,9,3,18,31,11,4,15,7,0]),([w31,w1,w2,w41,w4],[1,9,2,7,3,11,14,20,31,32,0]),([w7,w96,w1,w0,w4],[2,5,1,3,31,12,4,8,16,40])]
noncomputable def s4_G4x4:=[([w1,w2,w56,w4,w15],[1,3,2,11,5,14,9,13,25,32,34,0]),([w112,w1,w2,w0,w4],[9,2,1,5,7,4,8,3,11,15,34,0]),([w1,w83,w0,w4],[1,4,18,2,5,7,8,6,33,0]),([w7,w1,w101,w0,w4],[2,5,8,4,24,1,9,12,3,36,35,0]),([w18,w7,w1,w0,w4],[3,4,6,5,32,2,8,12,21,0]),([w123,w1,w2,w0,w4],[6,5,2,1,7,10,3,0]),([w1,w2,w41,w4],[3,1,2,13,7,11,9,14,34,39,0]),([w91,w7,w1,w0,w4],[3,4,5,2,6,30,12,8,52,0])]
noncomputable def s4_G4x5:=[([w7,w31,w1,w0,w4],[2,5,1,3,31,7,4,8,23,35,0]),([w37,w96,w2,w0,w4],[1,2,5,3,18,31,7,15,16,54,0]),([w7,w82,w1,w0,w4],[2,5,8,4,1,7,3,36,31,0]),([w170,w1,w0,w4],[17,4,13,2,6,8,10,33,31,32]),([w1,w2,w0,w133,w4],[3,1,4,6,7,10,2,0]),([w16,w2,w0,w4,w15],[1,3,6,10,2,14,7,32,31,38,0]),([w37,w7,w1,w0,w4],[2,5,4,3,1,7,16,41,31,0]),([w166,w7,w1,w0,w4],[2,5,3,11,4,24,1,7,44,35,0])]
noncomputable def s4_G4x6:=[([w111,w1,w2,w0,w4],[4,1,3,5,2,15,7,31,33,0])]
noncomputable def s4_G4x7:=[([w1,w2,w0,w217,w4],[3,1,2,5,11,9,15,8,7,57]),([w120,w31,w1,w2,w4],[1,2,9,7,3,15,4,8,20,31,34,0]),([w18,w31,w1,w2,w0],[1,6,7,10,3,39,2,4,31]),([w92,w1,w2,w4],[3,6,13,2,10,4,1,8,17,31,55,0]),([w37,w7,w1,w0],[2,5,1,6,11,4,8,12,3,41,40,0]),([w7,w31,w1,w0],[1,6,5,2,8,3,36,37,0]),([w37,w18,w1,w2,w0],[1,6,5,4,11,10,8,3,2,32,0]),([w31,w2,w0,w4,w87],[1,2,9,23,3,4,11,15,19,17,5,7,31,39,0]),([w18,w1,w2,w4,w15],[3,1,4,6,5,32,12,13,0])]
noncomputable def s4_G4x8:=[([w7,w1,w0,w4,w87],[2,5,4,1,12,23,8,3,36,31,35,0]),([w18,w7,w1,w0],[6,1,3,4,8,5,35,2,33,0]),([w1,w2,w0,w136,w4],[3,1,5,7,9,31,22,4,15,25,34,32,0]),([w69,w2,w0,w4],[1,17,2,13,8,6,10,31,32,43,0])]
noncomputable def s4_D4:=(BN (BN (BL s4_G4x0) (BL s4_G4x1)) (BN (BN (BL s4_G4x2) (BN (BN (BL s4_G4x3) (BL s4_G4x4)) (BL s4_G4x5))) (BN (BL s4_G4x6) (BN (BL s4_G4x7) (BL s4_G4x8)))))
set_option maxHeartbeats 0 in theorem s4_C4x0 : K true s4_T s4_t 3 s4_D3 s4_G4x0 = true := rfl
set_option maxHeartbeats 0 in theorem s4_C4x1 : K true s4_T s4_t 3 s4_D3 s4_G4x1 = true := rfl
theorem s4_C4x2 : K true s4_T s4_t 3 s4_D3 s4_G4x2 = true := rfl
set_option maxHeartbeats 0 in theorem s4_C4x3 : K true s4_T s4_t 3 s4_D3 s4_G4x3 = true := rfl
set_option maxHeartbeats 0 in theorem s4_C4x4 : K true s4_T s4_t 3 s4_D3 s4_G4x4 = true := rfl
set_option maxHeartbeats 0 in theorem s4_C4x5 : K true s4_T s4_t 3 s4_D3 s4_G4x5 = true := rfl
theorem s4_C4x6 : K true s4_T s4_t 3 s4_D3 s4_G4x6 = true := rfl
set_option maxHeartbeats 0 in theorem s4_C4x7 : K true s4_T s4_t 3 s4_D3 s4_G4x7 = true := rfl
set_option maxHeartbeats 0 in theorem s4_C4x8 : K true s4_T s4_t 3 s4_D3 s4_G4x8 = true := rfl
theorem s4_I4 : LevelNT true s4_T 4 s4_D4 := (LN (LN (LL s4_B s4_W s4_I3 s4_C4x0) (LL s4_B s4_W s4_I3 s4_C4x1)) (LN (LN (LL s4_B s4_W s4_I3 s4_C4x2) (LN (LN (LL s4_B s4_W s4_I3 s4_C4x3) (LL s4_B s4_W s4_I3 s4_C4x4)) (LL s4_B s4_W s4_I3 s4_C4x5))) (LN (LL s4_B s4_W s4_I3 s4_C4x6) (LN (LL s4_B s4_W s4_I3 s4_C4x7) (LL s4_B s4_W s4_I3 s4_C4x8)))))
noncomputable def s4_G5x0:=[([w1,w2,w0,w4,w15],[3,1,2,10,4,6,49,32,5,31,0]),([w7,w1,w0,w4],[3,4,5,2,1,6,8,35,33,0]),([w31,w1,w2,w0,w4],[1,2,6,5,7,3,40,31,39,4,20,36,32,0]),([w37,w1,w2,w0,w4],[1,2,5,36,11,7,6,4,31,3,16,32,40,0]),([w49,w1,w2,w0,w4],[1,7,8,9,2,3,32,11,48,31,6,10,0]),([w1,w2,w0,w4,w87],[1,2,13,31,8,10,4,11,6,41,20,3,7,32,36,0]),([w96,w1,w2,w0,w4],[1,2,5,6,8,3,10,31,44,4,7,16,53,40,0]),([w1,w2,w0,w56,w4],[1,7,8,9,13,3,32,11,56,31,2,14,0]),([w18,w1,w2,w0,w4],[3,6,4,1,10,5,47,32,2,31,0])]
noncomputable def s4_D5:=(BL s4_G5x0)
set_option maxHeartbeats 0 in theorem s4_C5x0 : K true s4_T s4_t 4 s4_D4 s4_G5x0 = true := rfl
theorem s4_I5 : LevelNT true s4_T 5 s4_D5 := (LL s4_B s4_W s4_I4 s4_C5x0)
noncomputable def s4_G6x0:=[([w1,w2,w0,w4],[3,1,2,7,33,4,5,6,10,32,8,0])]
noncomputable def s4_D6:=(BL s4_G6x0)
theorem s4_C6x0 : K true s4_T s4_t 5 s4_D5 s4_G6x0 = true := rfl
theorem s4_I6 : LevelNT true s4_T 6 s4_D6 := (LL s4_B s4_W s4_I5 s4_C6x0)
theorem s4_L : LowN true s4_R s4_T 7 := lowSearchT s4_B s4_I6 5 (rfl)
def s5_T : Nat := 0x7a207a207a207a207a207a207a207a2
def s5_R : List Nat := [0,1,2,3]
def s5_E : List (Nat × Nat × Nat) := [(0,0,1),(1,1,3),(2,3,7),(3,0,8)]
theorem s5_B : baseOK s5_T s5_R s5_E = true := rfl
def s5_Z : List SliceD := [(0xcccccccccccccccccccccccccccccccc,5,[0,2,3])]
theorem s5_Y : ∀ s ∈ s5_Z, SliceN true s5_R s5_T s := by
  unfold s5_Z
  simp only [List.forall_mem_cons]
  exact ⟨mkSlice (w:=2) s5_B s1_B s1_L rfl,by simp⟩
def s5_C : RTree (Nat × List (Nat × Nat × Nat)) := (RL (0,[]))
def s5_t : Tabs := (1,0,s5_C.map (mkCut true s5_Z),RE,RE)
theorem s5_W : TabsP true s5_R s5_T s5_t := ⟨cutsGoodT s5_Y (rfl),RTree.allB_ok (rfl),RTree.allB_ok (rfl)⟩
noncomputable def s5_D4 : BTree StP := BL []
theorem s5_I4 : LevelNT true s5_T 4 s5_D4 := levelEmpty
noncomputable def s5_G5x0:=[([w1,w2,w0,w4],[1])]
noncomputable def s5_D5:=(BL s5_G5x0)
theorem s5_C5x0 : K true s5_T s5_t 4 s5_D4 s5_G5x0 = true := rfl
theorem s5_I5 : LevelNT true s5_T 5 s5_D5 := (LL s5_B s5_W s5_I4 s5_C5x0)
theorem s5_L : LowN true s5_R s5_T 6 := lowSearchT s5_B s5_I5 5 (rfl)
def s6_T : Nat := 0x800a800a800a800a800a800a800a800a
def s6_R : List Nat := [0,1,2,3]
def s6_E : List (Nat × Nat × Nat) := [(0,0,1),(1,13,15),(2,1,5),(3,1,9)]
theorem s6_B : baseOK s6_T s6_R s6_E = true := rfl
def s6_Z : List SliceD := [(0xcccccccccccccccccccccccccccccccc,4,[0,2,3])]
theorem s6_Y : ∀ s ∈ s6_Z, SliceN true s6_R s6_T s := by
  unfold s6_Z
  simp only [List.forall_mem_cons]
  exact ⟨mkSlice (w:=2) s6_B s2_B s2_L rfl,by simp⟩
def s6_C : RTree (Nat × List (Nat × Nat × Nat)) := (RL (0,[]))
def s6_t : Tabs := (1,0,s6_C.map (mkCut true s6_Z),RE,RE)
theorem s6_W : TabsP true s6_R s6_T s6_t := ⟨cutsGoodT s6_Y (rfl),RTree.allB_ok (rfl),RTree.allB_ok (rfl)⟩
noncomputable def s6_D3 : BTree StP := BL []
theorem s6_I3 : LevelNT true s6_T 3 s6_D3 := levelEmpty
noncomputable def s6_G4x0:=[([w1,w2,w0,w4],[1])]
noncomputable def s6_D4:=(BL s6_G4x0)
theorem s6_C4x0 : K true s6_T s6_t 3 s6_D3 s6_G4x0 = true := rfl
theorem s6_I4 : LevelNT true s6_T 4 s6_D4 := (LL s6_B s6_W s6_I3 s6_C4x0)
theorem s6_L : LowN true s6_R s6_T 5 := lowSearchT s6_B s6_I4 5 (rfl)
def s7_T : Nat := 0x2e2e2e2e2e2e2e2e2e2e2e2e2e2e2e2e
def s7_R : List Nat := [0,1,2]
def s7_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,2,6)]
theorem s7_B : baseOK s7_T s7_R s7_E = true := rfl
def s7_Z : List SliceD := []
theorem s7_Y : ∀ s ∈ s7_Z, SliceN true s7_R s7_T s := by
  intro s hs; cases hs
def s7_C : RTree (Nat × List (Nat × Nat × Nat)) := RE
def s7_t : Tabs := (0,4,s7_C.map (mkCut true s7_Z),(RN (RN (RL (1,0)) (RL (5,4))) (RN (RL (2,0)) (RL (5,7)))),RE)
theorem s7_W : TabsP true s7_R s7_T s7_t := ⟨cutsGoodT s7_Y (rfl),RTree.allB_ok (rfl),RTree.allB_ok (rfl)⟩
noncomputable def s7_D1 : BTree StP := BL []
theorem s7_I1 : LevelNT true s7_T 1 s7_D1 := levelEmpty
noncomputable def s7_G2x0:=[([w1,w2,w0],[1,2,4,3])]
noncomputable def s7_D2:=(BL s7_G2x0)
theorem s7_C2x0 : K true s7_T s7_t 1 s7_D1 s7_G2x0 = true := rfl
theorem s7_I2 : LevelNT true s7_T 2 s7_D2 := (LL s7_B s7_W s7_I1 s7_C2x0)
theorem s7_L : LowN true s7_R s7_T 3 := lowSearchT s7_B s7_I2 63 (rfl)
def s8_T : Nat := 0x38a038a038a038a038a038a038a038a
def s8_R : List Nat := [0,1,2,3]
def s8_E : List (Nat × Nat × Nat) := [(0,0,1),(1,5,7),(2,1,5),(3,0,8)]
theorem s8_B : baseOK s8_T s8_R s8_E = true := rfl
def s8_Z : List SliceD := [(0xf0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f,3,[0,3,1])]
theorem s8_Y : ∀ s ∈ s8_Z, SliceN true s8_R s8_T s := by
  unfold s8_Z
  simp only [List.forall_mem_cons]
  exact ⟨mkSlice (w:=0) s8_B s7_B s7_L rfl,by simp⟩
def s8_C : RTree (Nat × List (Nat × Nat × Nat)) := (RL (0,[]))
def s8_t : Tabs := (1,10,s8_C.map (mkCut true s8_Z),(RN (RN (RN (RN (RL (8,10)) (RL (3,2))) (RL (1,5))) (RN (RL (7,5)) (RL (7,6)))) (RN (RN (RN (RL (1,0)) (RL (3,10))) (RL (8,0))) (RN (RL (8,12)) (RL (3,11))))),RE)
theorem s8_W : TabsP true s8_R s8_T s8_t := ⟨cutsGoodT s8_Y (rfl),RTree.allB_ok (rfl),RTree.allB_ok (rfl)⟩
noncomputable def s8_D2 : BTree StP := BL []
theorem s8_I2 : LevelNT true s8_T 2 s8_D2 := levelEmpty
noncomputable def s8_G3x0:=[([w2,w0,w4,w87],[1,5,3,2,4,7,6]),([w1,w2,w36,w4],[2,6,8,9,1]),([w37,w2,w0,w4],[1,3,4,5,10])]
noncomputable def s8_D3:=(BL s8_G3x0)
set_option maxHeartbeats 0 in theorem s8_C3x0 : K true s8_T s8_t 2 s8_D2 s8_G3x0 = true := rfl
theorem s8_I3 : LevelNT true s8_T 3 s8_D3 := (LL s8_B s8_W s8_I2 s8_C3x0)
noncomputable def s8_G4x0:=[([w1,w2,w0,w4],[2,1,3,4,6,5,8,7,11,0])]
noncomputable def s8_D4:=(BL s8_G4x0)
theorem s8_C4x0 : K true s8_T s8_t 3 s8_D3 s8_G4x0 = true := rfl
theorem s8_I4 : LevelNT true s8_T 4 s8_D4 := (LL s8_B s8_W s8_I3 s8_C4x0)
theorem s8_L : LowN true s8_R s8_T 5 := lowSearchT s8_B s8_I4 5 (rfl)
def s9_T : Nat := 0x88a088a088a088a088a088a088a088a0
def s9_R : List Nat := [0,1,2,3]
def s9_E : List (Nat × Nat × Nat) := [(0,4,5),(1,9,11),(2,1,5),(3,3,11)]
theorem s9_B : baseOK s9_T s9_R s9_E = true := rfl
def s9_Z : List SliceD := []
theorem s9_Y : ∀ s ∈ s9_Z, SliceN true s9_R s9_T s := by
  intro s hs; cases hs
def s9_C : RTree (Nat × List (Nat × Nat × Nat)) := RE
def s9_t : Tabs := (0,8,s9_C.map (mkCut true s9_Z),(RN (RN (RN (RL (5,4)) (RL (7,13))) (RN (RL (5,3)) (RL (11,3)))) (RN (RN (RL (11,10)) (RL (11,9))) (RN (RL (5,1)) (RL (5,9))))),RE)
theorem s9_W : TabsP true s9_R s9_T s9_t := ⟨cutsGoodT s9_Y (rfl),RTree.allB_ok (rfl),RTree.allB_ok (rfl)⟩
noncomputable def s9_D2 : BTree StP := BL []
theorem s9_I2 : LevelNT true s9_T 2 s9_D2 := levelEmpty
noncomputable def s9_G3x0:=[([w1,w2,w0,w4],[1,2,4,6,7,3,5,8])]
noncomputable def s9_D3:=(BL s9_G3x0)
theorem s9_C3x0 : K true s9_T s9_t 2 s9_D2 s9_G3x0 = true := rfl
theorem s9_I3 : LevelNT true s9_T 3 s9_D3 := (LL s9_B s9_W s9_I2 s9_C3x0)
theorem s9_L : LowN true s9_R s9_T 4 := lowSearchT s9_B s9_I3 5 (rfl)
def s10_T : Nat := 0x88f088f088f088f088f088f088f088f0
def s10_R : List Nat := [0,1,2,3]
def s10_E : List (Nat × Nat × Nat) := [(0,10,11),(1,9,11),(2,0,4),(3,3,11)]
theorem s10_B : baseOK s10_T s10_R s10_E = true := rfl
def s10_Z : List SliceD := [(0xaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa,3,[1,2,3])]
theorem s10_Y : ∀ s ∈ s10_Z, SliceN true s10_R s10_T s := by
  unfold s10_Z
  simp only [List.forall_mem_cons]
  exact ⟨mkSlice (w:=1) s10_B s3_B s3_L rfl,by simp⟩
def s10_C : RTree (Nat × List (Nat × Nat × Nat)) := (RL (0,[]))
def s10_t : Tabs := (1,0,s10_C.map (mkCut true s10_Z),RE,RE)
theorem s10_W : TabsP true s10_R s10_T s10_t := ⟨cutsGoodT s10_Y (rfl),RTree.allB_ok (rfl),RTree.allB_ok (rfl)⟩
noncomputable def s10_D2 : BTree StP := BL []
theorem s10_I2 : LevelNT true s10_T 2 s10_D2 := levelEmpty
noncomputable def s10_G3x0:=[([w1,w2,w0,w4],[1])]
noncomputable def s10_D3:=(BL s10_G3x0)
theorem s10_C3x0 : K true s10_T s10_t 2 s10_D2 s10_G3x0 = true := rfl
theorem s10_I3 : LevelNT true s10_T 3 s10_D3 := (LL s10_B s10_W s10_I2 s10_C3x0)
theorem s10_L : LowN true s10_R s10_T 4 := lowSearchT s10_B s10_I3 5 (rfl)
def s11_T : Nat := 0x8183cd008183cd008183cd008183cd00
def s11_R : List Nat := [0,1,2,3,4]
def s11_E : List (Nat × Nat × Nat) := [(0,8,9),(1,9,11),(2,8,12),(3,0,8),(4,0,16)]
theorem s11_B : baseOK s11_T s11_R s11_E = true := rfl
def s11_Z : List SliceD := [(0xaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa,7,[1,2,3,4]),(0xf0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f,6,[3,0,1,4]),(0xff00ff00ff00ff00ff00ff00ff00ff,5,[4,0,1,2]),(0x55555555555555555555555555555555,5,[3,1,2,4]),(0xf0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0,4,[1,0,3,4]),(0x3030303030303030303030303030303,3,[4,3,0]),(0xcccccccccccccccccccccccccccccccc,4,[0,2,3,4]),(0xc0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0,3,[0,3,4]),(0x5050505050505050505050505050505,3,[3,4,1])]
theorem s11_Y : ∀ s ∈ s11_Z, SliceN true s11_R s11_T s := by
  unfold s11_Z
  simp only [List.forall_mem_cons]
  exact ⟨mkSlice (w:=1) s11_B s4_B s4_L rfl,mkSlice (w:=0) s11_B s5_B s5_L rfl,mkSlice (w:=0) s11_B s6_B s6_L rfl,mkSlice (w:=0) s11_B s8_B s8_L rfl,mkSlice (w:=4) s11_B s9_B s9_L rfl,mkSlice (w:=0) s11_B s7_B s7_L rfl,mkSlice (w:=2) s11_B s10_B s10_L rfl,mkSlice (w:=6) s11_B s3_B s3_L rfl,mkSlice (w:=0) s11_B s7_B s7_L rfl,by simp⟩
def s11_C : RTree (Nat × List (Nat × Nat × Nat)) := (RN (RN (RN (RN (RN (RN (RN (RN (RL (5,[])) (RL (0,[(3,0,2),(1,2,3),(3,4,5)]))) (RL (2,[(2,0,2),(0,0,3)]))) (RN (RL (1,[(3,2,3)])) (RL (0,[(0,2,3),(1,2,3),(0,5,0)])))) (RN (RN (RL (1,[(1,0,3),(2,4,2)])) (RL (0,[(3,1,2)]))) (RN (RL (0,[(1,0,2),(1,2,3)])) (RL (0,[(3,0,2)]))))) (RN (RN (RN (RN (RL (8,[])) (RL (0,[(2,0,3),(3,4,2)]))) (RL (0,[(0,2,3)]))) (RN (RL (0,[(1,0,2),(0,4,3)])) (RL (0,[(3,1,2),(1,4,3)])))) (RN (RN (RL (1,[(1,2,3)])) (RL (0,[(3,0,2),(1,4,3),(3,1,5)]))) (RN (RL (0,[(0,0,3),(1,2,3),(2,5,1)])) (RL (0,[(1,0,2),(2,2,3),(2,4,5)])))))) (RN (RN (RN (RN (RN (RL (4,[])) (RL (0,[(2,2,3),(0,4,0)]))) (RL (1,[(2,0,2),(3,4,3)]))) (RN (RL (0,[(2,0,2),(1,4,3)])) (RL (0,[(1,1,2),(2,2,3)])))) (RN (RN (RL (1,[(3,0,3)])) (RL (0,[(1,1,2),(1,2,3),(0,5,0)]))) (RN (RL (0,[(0,0,3),(1,0,3)])) (RL (0,[(2,0,1),(1,4,3)]))))) (RN (RN (RN (RL (0,[(1,2,3),(0,4,0)])) (RL (0,[(1,2,3),(3,2,3)]))) (RN (RL (2,[(0,0,3)])) (RL (0,[(1,2,3),(0,4,0),(0,1,4)])))) (RN (RN (RL (1,[(0,0,3)])) (RL (0,[(0,2,3),(1,2,3)]))) (RN (RL (2,[(0,0,1),(2,0,3)])) (RL (0,[(3,0,2),(3,4,3),(1,2,3)]))))))) (RN (RN (RN (RN (RN (RN (RL (2,[])) (RL (0,[(3,0,2),(1,2,3),(0,5,0)]))) (RL (0,[(2,0,3)]))) (RN (RL (0,[(2,0,2)])) (RL (0,[(0,2,3),(1,2,3),(3,4,5)])))) (RN (RN (RL (0,[(1,2,3),(2,4,1)])) (RL (0,[(1,0,1)]))) (RN (RL (0,[(2,0,3),(3,0,3)])) (RL (0,[(2,0,1)]))))) (RN (RN (RN (RN (RL (2,[(2,0,2)])) (RL (1,[(0,0,1),(1,0,3)]))) (RL (0,[(3,0,2),(3,4,3)]))) (RN (RL (0,[(1,2,3),(0,4,0),(3,1,4)])) (RL (0,[(1,1,2),(1,4,3),(3,0,5)])))) (RN (RN (RL (0,[(3,2,3),(2,0,3)])) (RL (0,[(1,1,2),(1,2,3)]))) (RN (RL (0,[(1,0,3)])) (RL (0,[(3,0,2),(1,4,1)])))))) (RN (RN (RN (RN (RN (RL (1,[])) (RL (0,[(2,0,3),(1,4,1),(3,2,3)]))) (RL (1,[(1,0,2),(0,4,1)]))) (RN (RL (0,[(0,0,3),(3,0,2)])) (RL (0,[(1,2,3),(2,4,0),(3,1,4)])))) (RN (RN (RL (0,[(3,2,3)])) (RL (0,[(3,0,2),(1,4,3),(3,0,5)]))) (RN (RL (0,[(1,1,2)])) (RL (0,[(1,0,2),(3,4,3)]))))) (RN (RN (RN (RL (0,[(0,0,3),(1,4,2)])) (RL (1,[(2,0,2)]))) (RN (RL (2,[(0,1,3)])) (RL (0,[(3,1,2),(1,2,3),(0,5,0)])))) (RN (RN (RL (0,[(1,0,3),(2,4,2)])) (RL (0,[(3,1,3)]))) (RN (RL (0,[(1,0,2),(1,4,3)])) (RL (0,[(1,1,2),(2,4,0),(1,3,5)])))))))) (RN (RN (RN (RN (RN (RN (RN (RL (7,[])) (RL (0,[(3,0,2),(1,2,3)]))) (RL (0,[(1,2,3),(0,4,1)]))) (RN (RL (0,[(1,0,1),(3,1,3)])) (RL (0,[(1,1,2),(1,4,3),(0,0,5)])))) (RN (RN (RL (0,[(2,0,3),(1,4,1)])) (RL (1,[(2,1,2)]))) (RN (RL (1,[(1,0,2)])) (RL (0,[(1,0,1),(0,4,3),(1,2,5)]))))) (RN (RN (RN (RN (RL (2,[(0,0,2)])) (RL (0,[(2,0,3),(3,0,3),(1,4,5)]))) (RL (0,[(2,0,1),(3,4,3)]))) (RN (RL (0,[(2,0,3),(1,4,2)])) (RL (0,[(3,1,2),(1,2,3)])))) (RN (RN (RL (0,[(1,2,3)])) (RL (0,[(3,0,2),(1,4,3),(0,1,5)]))) (RN (RL (2,[(0,0,1),(2,0,2)])) (RL (0,[(1,0,2),(2,2,3)])))))) (RN (RN (RN (RN (RN (RL (3,[])) (RL (0,[(2,0,3),(1,4,1),(1,2,3)]))) (RL (0,[(2,0,3),(2,4,2)]))) (RN (RL (0,[(2,0,2),(3,4,3)])) (RL (0,[(1,1,2),(0,4,3)])))) (RN (RN (RL (1,[(2,0,2),(1,4,3)])) (RL (1,[(0,0,1)]))) (RN (RL (0,[(3,0,2),(1,4,3)])) (RL (0,[(0,0,2)]))))) (RN (RN (RN (RL (3,[(1,0,3)])) (RL (0,[(1,0,1),(2,0,1)]))) (RN (RL (2,[(0,1,2)])) (RL (0,[(2,0,3),(2,4,2),(1,1,5)])))) (RN (RN (RL (0,[(3,0,3),(1,4,2)])) (RL (0,[(3,1,3),(1,4,2)]))) (RN (RL (0,[(3,0,3)])) (RL (0,[(3,0,2),(3,4,3),(1,2,3),(0,6,0)]))))))) (RN (RN (RN (RN (RN (RN (RL (6,[])) (RL (0,[(0,0,3),(1,2,3),(2,5,0)]))) (RL (0,[(0,0,3)]))) (RN (RL (2,[(0,0,1)])) (RL (0,[(1,1,2),(1,4,3)])))) (RN (RN (RL (2,[(2,0,3)])) (RL (0,[(2,1,3),(2,4,2)]))) (RN (RL (0,[(0,0,3),(3,2,3)])) (RL (0,[(2,0,1),(3,4,2)]))))) (RN (RN (RN (RN (RL (1,[(1,0,3)])) (RL (0,[(1,1,2),(3,4,3)]))) (RL (0,[(2,0,1),(1,4,2)]))) (RN (RL (1,[(2,0,3)])) (RL (0,[(1,2,3),(2,4,0),(0,1,4)])))) (RN (RN (RL (0,[(0,0,3),(1,2,3)])) (RL (0,[(1,2,3),(0,4,0),(3,2,3)]))) (RN (RL (0,[(1,1,3)])) (RL (0,[(3,0,2),(1,4,3),(0,0,3)])))))) (RN (RN (RN (RN (RN (RL (0,[])) (RL (0,[(2,0,3),(3,4,1)]))) (RL (0,[(2,2,3)]))) (RN (RL (0,[(1,0,2),(2,4,3)])) (RL (0,[(1,1,2),(2,4,3)])))) (RN (RN (RL (3,[(2,0,3)])) (RL (0,[(0,0,3),(1,4,2),(0,0,5)]))) (RN (RL (2,[(0,0,2),(2,0,3)])) (RL (0,[(1,0,2),(1,2,3),(0,5,0)]))))) (RN (RN (RN (RL (0,[(1,2,3),(2,4,0)])) (RL (0,[(2,0,3),(1,2,3),(2,5,1)]))) (RN (RL (0,[(1,2,3),(2,0,3)])) (RL (0,[(1,0,2),(1,4,3),(3,1,5)])))) (RN (RN (RL (0,[(1,0,2)])) (RL (0,[(1,1,3),(2,4,0)]))) (RN (RL (0,[(0,0,3),(3,4,2)])) (RL (0,[(3,0,2),(0,0,3),(1,5,2)])))))))))
def s11_t : Tabs := (140,56,s11_C.map (mkCut true s11_Z),(RN (RN (RN (RN (RN (RN (RL (8,9)) (RL (16,20))) (RN (RL (16,18)) (RL (17,19)))) (RN (RN (RL (17,25)) (RL (8,28))) (RL (11,27)))) (RN (RN (RN (RL (14,12)) (RL (8,2))) (RN (RL (24,18)) (RL (23,3)))) (RN (RN (RL (23,7)) (RL (10,12))) (RL (8,26))))) (RN (RN (RN (RN (RL (8,12)) (RL (23,5))) (RN (RL (24,25)) (RL (16,28)))) (RN (RN (RL (16,0)) (RL (10,0))) (RL (14,26)))) (RN (RN (RN (RL (8,0)) (RL (14,6))) (RN (RL (17,1)) (RL (11,19)))) (RN (RN (RL (17,21)) (RL (24,28))) (RL (11,25)))))) (RN (RN (RN (RN (RN (RL (23,22)) (RL (31,7))) (RN (RL (10,2)) (RL (16,12)))) (RN (RN (RL (15,7)) (RL (14,22))) (RL (14,7)))) (RN (RN (RN (RL (23,21)) (RL (11,3))) (RN (RL (24,26)) (RL (31,29)))) (RN (RN (RL (17,9)) (RL (16,26))) (RL (10,18))))) (RN (RN (RN (RN (RL (23,19)) (RL (16,2))) (RN (RL (31,27)) (RL (16,4)))) (RN (RN (RL (11,9)) (RL (15,13))) (RL (14,20)))) (RN (RN (RN (RL (10,26)) (RL (31,30))) (RN (RL (24,0)) (RL (10,6)))) (RN (RN (RL (14,30)) (RL (8,4))) (RL (15,9))))))),RE)
theorem s11_W : TabsP true s11_R s11_T s11_t := ⟨cutsGoodT s11_Y (rfl),RTree.allB_ok (rfl),RTree.allB_ok (rfl)⟩
noncomputable def s11_D2 : BTree StP := BL []
theorem s11_I2 : LevelNT true s11_T 2 s11_D2 := levelEmpty
noncomputable def s11_G3x0:=[([w10,w39,w9,w3],[2,1,5,17,3,4]),([w10,w24,w9,w3],[2,1,12,3,4,8,13]),([w121,w9,w0,w3],[5,2,1,3,20,6]),([w10,w16,w9,w3],[2,1,12,6,3,20]),([w122,w9,w0,w3],[2,1,12,8,5,13,4,3]),([w10,w99,w9,w3],[2,1,12,6,3,20]),([w50,w39,w2,w0],[1,2,7,5,3,4,18]),([w10,w1,w9,w32],[2,1,12,6,3,4])]
noncomputable def s11_D3:=(BL s11_G3x0)
set_option maxHeartbeats 0 in theorem s11_C3x0 : K true s11_T s11_t 2 s11_D2 s11_G3x0 = true := rfl
theorem s11_I3 : LevelNT true s11_T 3 s11_D3 := (LL s11_B s11_W s11_I2 s11_C3x0)
noncomputable def s11_G4x0:=[([w39,w6,w2,w0,w5],[3,4,1,2,7,26,10,17,0]),([w13,w1,w6,w0,w14],[1,3,2,18,4,10,5,21,13,57]),([w48,w10,w1,w2,w3],[19,9,10,2,5,3,1,6,12,59]),([w171,w1,w0,w75,w3],[1,4,8,2,18,3,10,5,6,11,57]),([w13,w24,w0,w3,w5],[1,3,2,4,12,17,18,10,7,13]),([w117,w1,w2,w0,w5],[2,6,4,11,10,1,3,5]),([w1,w2,w32,w0,w14],[1,7,2,10,8,12,5,4,3,57]),([w10,w1,w6,w2,w14],[2,4,1,10,14,57,26,21,13])]
noncomputable def s11_G4x1:=[([w8,w24,w2,w0,w5],[1,7,10,3,2,25,16,4,5]),([w54,w24,w2,w0,w5],[2,17,4,11,10,1,5,3]),([w68,w21,w2,w0,w4],[1,2,6,4,3,10,7,5,57]),([w1,w2,w70,w0,w5],[1,5,4,2,7,10,3,8,6,57]),([w62,w51,w2,w4,w22],[6,10,14,1,2,3,4,11,13,5,16]),([w62,w51,w2,w4,w3],[1,2,5,4,3,6,10,9]),([w10,w1,w9,w15,w3],[2,12,3,9,1,20,17,14,8,57,0]),([w10,w124,w2,w4,w3],[1,2,5,3,4,6,10,9]),([w13,w1,w32,w0,w5],[1,3,2,4,5,18,10,7,13,59]),([w13,w1,w103,w0,w3],[2,1,4,3,7,9,60,59]),([w39,w9,w0,w14,w3],[8,15,2,1,11,3,9,12,5,18])]
noncomputable def s11_G4x2:=[([w21,w2,w0,w4,w22],[1,3,6,10,14,8,4,16,60,64,57]),([w8,w10,w1,w6,w4],[1,14,4,2,12,5,10,6,21,58,57]),([w10,w1,w6,w9,w4],[2,1,4,3,14,6,8,5,112]),([w8,w10,w1,w9,w4],[16,6,14,2,1,25,4,3,30,21,58]),([w186,w2,w0,w75,w3],[12,3,8,4,7,2,1,26,11,64]),([w24,w6,w2,w0,w5],[1,3,2,7,10,4,17,13]),([w50,w1,w2,w25,w4],[1,2,5,8,3,4,14,28,57]),([w68,w1,w2,w43,w4],[2,1,3,4,7,10,57,58]),([w8,w114,w1,w2,w4],[1,14,2,10,3,25,27,12,60,61,57]),([w12,w2,w32,w0,w5],[5,3,4,6,1,2,7,26,10,11]),([w1,w6,w0,w14,w22],[1,3,18,2,5,10,12,4,8,59,57]),([w8,w13,w1,w25,w4],[1,3,14,18,2,25,58,5,8])]
noncomputable def s11_G4x3:=[([w7,w39,w0,w14,w3],[15,11,3,2,1,8,5,7,21,10]),([w30,w13,w1,w6,w0],[2,1,4,3,5,8,57,59]),([w10,w30,w1,w6,w2],[3,4,1,2,14,8,6,58]),([w181,w2,w0,w4,w3],[5,3,4,6,10,11,14,65,64,58]),([w148,w1,w2,w0,w3],[1,2,12,6,3,13,14,57,61]),([w48,w12,w2,w0,w3],[7,5,3,20,14,2,1,18,11,6,64]),([w79,w12,w2,w4,w3],[1,2,12,6,3,4,14,9,18])]
noncomputable def s11_G4x4:=[([w24,w9,w0,w4,w3],[2,1,12,8,4,3,11,58]),([w10,w1,w2,w32,w5],[2,5,1,3,10,6,12,7,26,13,59,0]),([w10,w1,w2,w103,w3],[2,1,3,4,9,6,8,28,58]),([w8,w10,w21,w2,w4],[14,10,4,1,27,16,13,5,58,57]),([w95,w12,w0,w4,w3],[1,2,5,4,3,6,14,9,18]),([w10,w1,w2,w134,w3],[2,1,5,7,9,12,6,61,59]),([w13,w12,w25,w4,w3],[1,2,5,4,3,6,14,9,18])]
noncomputable def s11_G4x5:=[([w1,w6,w71,w4,w22],[1,10,2,3,4,11,12,21,6,58]),([w183,w2,w0,w4,w3],[1,3,5,6,15,10,23,32,14,59]),([w21,w2,w32,w0,w4],[1,6,3,4,5,7,14,60,59,57]),([w10,w24,w2,w3,w5],[2,5,1,17,3,4,10,7,26,13,0]),([w50,w1,w2,w0,w14],[2,5,8,3,13,1,14,4,57,0]),([w113,w1,w2,w75,w3],[2,12,1,15,6,10,3,4,26,57]),([w13,w51,w0,w4,w22],[4,10,14,3,1,5,13,27,16,60]),([w13,w51,w0,w4,w3],[1,2,4,3,5,6,10,9]),([w1,w6,w0,w4,w88],[1,3,10,2,5,4,12,21,6,58,57]),([w13,w12,w0,w4,w22],[1,4,14,18,3,8,6,5,13,16,60]),([w10,w99,w2,w3,w5],[1,5,2,3,20,10,6,26,13,65,0])]
noncomputable def s11_G4x6:=[([w50,w1,w9,w0,w4],[2,1,3,4,14,5,13,7,57]),([w48,w13,w1,w0,w3],[18,1,14,5,2,10,12,13,4,3,59,57]),([w24,w2,w0,w14,w3],[2,12,7,1,8,4,11,3,58,64]),([w24,w2,w0,w44,w5],[1,12,4,2,7,10,3,8,17,13]),([w16,w9,w0,w3,w5],[1,3,2,20,7,12,6,11,58,0]),([w11,w10,w1,w9,w3],[3,4,1,2,5,6,14]),([w1,w2,w0,w106,w5],[1,3,8,11,10,2,14,4,15,7]),([w1,w2,w0,w14,w22],[1,18,11,3,14,2,16,4,10,23]),([w30,w39,w2,w0,w3],[7,5,3,4,11,1,17,8,59]),([w8,w164,w1,w2,w4],[1,14,2,13,27,6,12,21,58,57])]
noncomputable def s11_G4x7:=[([w13,w1,w6,w25,w4],[1,2,4,3,14,5,6,8,57,121]),([w122,w2,w0,w3,w5],[5,4,3,1,2,17,10,38,13,62,0]),([w16,w9,w0,w15,w3],[6,11,2,1,8,3,9,7,18,33,27,65]),([w10,w12,w9,w4,w3],[2,1,5,4,3,6,14,9,8]),([w12,w9,w0,w15,w3],[2,5,11,1,7,9,3,18,6,4,27,65]),([w39,w9,w0,w4,w3],[2,1,5,7,8,3,4,11,18])]
noncomputable def s11_G4x8:=[([w10,w16,w2,w3,w5],[1,5,2,3,20,10,6,26,13,65,0]),([w55,w16,w2,w0,w5],[2,6,20,11,10,1,3,5]),([w10,w13,w12,w4,w3],[5,1,2,4,3,6,14,9,8]),([w24,w2,w25,w3,w5],[1,12,2,8,7,38,5,17,4,3,11,58]),([w48,w1,w2,w25,w3],[1,9,5,2,18,3,6,12,59,61]),([w13,w1,w71,w4,w22],[1,14,2,10,3,4,27,25,58,57]),([w1,w45,w0,w14,w3],[1,7,6,2,5,3,4,57]),([w10,w12,w6,w2,w4],[1,2,3,4,14,26,6,8,117]),([w13,w1,w25,w4,w22],[2,3,14,18,1,8,58,25,57]),([w8,w13,w12,w0,w4],[1,14,4,18,3,8,5,13,16,60])]
noncomputable def s11_G4x9:=[([w38,w1,w33,w4,w3],[1,44,7,2,10,57,9,5,58]),([w114,w1,w2,w4,w3],[3,1,2,6,12,10,9,60,63]),([w163,w1,w2,w4,w3],[3,4,1,2,6,5,14,9,18]),([w62,w1,w6,w4,w22],[1,10,2,14,6,3,4,5,44,21,58,57]),([w13,w12,w6,w0,w4],[1,2,3,4,14,6,12,11,8,114]),([w1,w2,w70,w0,w235],[1,5,4,2,7,10,3,8,14,59]),([w10,w1,w9,w26,w3],[2,5,3,20,1,9,6,19,21,8]),([w12,w9,w0,w14,w3],[2,8,3,1,11,15,7,9,12,5,6]),([w1,w2,w32,w25,w5],[1,5,2,3,7,38,6,12,59,57,58]),([w35,w1,w6,w0,w5],[1,3,2,11,4,10,5,6,7,13]),([w10,w1,w9,w20,w3],[2,3,8,1,4,9,12,6,13,14,57,0])]
noncomputable def s11_G4x10:=[([w16,w6,w2,w0,w5],[1,3,2,7,10,20,6,13]),([w13,w21,w0,w4,w3],[1,2,5,4,3,6,10,9]),([w13,w100,w0,w4,w3],[1,2,5,4,3,6,14,9,18]),([w59,w10,w1,w9,w3],[1,17,2,3,20,9,14,58,57,0]),([w19,w21,w43,w4,w3],[9,1,5,7,4,6,65,58,57]),([w30,w1,w2,w70,w0],[2,1,12,7,13,5,14,58,57])]
noncomputable def s11_G4x11:=[([w38,w1,w0,w14,w3],[1,12,7,4,9,2,5,3,10,57]),([w188,w2,w0,w4,w88],[3,6,10,14,4,8,1,2,5,16,64]),([w18,w23,w1,w9,w3],[3,12,9,1,19,6,4,57,65]),([w18,w10,w1,w9,w3],[2,1,12,6,8,3,14,9,4,57]),([w80,w21,w0,w4,w3],[6,2,1,5,4,10,9,16,57]),([w1,w195,w0,w4,w3],[1,5,2,4,3,7,8,24,60,64,63]),([w10,w1,w2,w14,w3],[2,12,3,10,1,9,4,21,26]),([w51,w2,w71,w4,w22],[6,10,14,3,4,1,2,23,11,27,16]),([w10,w7,w1,w9,w3],[3,4,1,2,14,6,5,9,58,0])]
noncomputable def s11_G4x12:=[([w12,w2,w0,w4,w74],[2,19,12,7,11,3,4,18,6,15,14]),([w12,w2,w0,w4,w46],[2,1,12,6,7,3,4,14,11]),([w10,w21,w2,w4,w3],[1,2,4,3,6,5,10,9]),([w12,w2,w33,w4,w3],[2,1,3,4,7,5,6,14,11]),([w185,w2,w0,w4,w3],[12,7,3,13,10,11,44,25,57,62,61]),([w16,w9,w0,w4,w3],[2,1,5,7,3,6,33,8,11,65]),([w48,w1,w9,w0,w3],[7,1,3,20,2,9,5,59,60]),([w12,w2,w104,w4,w3],[2,1,12,6,7,3,4,14,11]),([w126,w9,w0,w4,w3],[2,1,5,4,3,6,7,14,11]),([w10,w100,w2,w4,w3],[1,2,12,6,3,4,14,9,8])]
noncomputable def s11_G4x13:=[([w189,w2,w0,w4,w3],[1,2,12,6,7,3,4,14,11]),([w13,w1,w0,w14,w3],[5,1,18,2,21,10,3,4,14,13,57]),([w149,w1,w2,w0,w3],[1,2,12,13,14,5,63,61,59,60]),([w51,w6,w0,w4,w22],[3,10,4,1,2,11,5,12,21,6,8]),([w10,w1,w9,w14,w3],[2,3,8,1,4,9,12,21,14,57,58,0]),([w118,w1,w2,w0,w5],[2,8,5,11,10,1,12,6,59]),([w38,w21,w0,w4,w3],[5,7,1,2,4,3,9,57,64]),([w12,w102,w0,w4,w3],[2,1,5,7,3,4,6,14,11])]
noncomputable def s11_G4x14:=[([w8,w10,w12,w2,w4],[3,1,14,26,4,16,27,13,5,58]),([w18,w12,w9,w0,w3],[2,1,5,11,12,16,3,7,14]),([w35,w1,w0,w14,w3],[5,1,18,2,21,10,8,4,3,11,57]),([w98,w2,w0,w14,w3],[2,12,7,1,8,4,11,3,58,64]),([w50,w12,w2,w0,w4],[1,2,11,5,3,4,8,14,28]),([w12,w9,w25,w4,w3],[2,1,5,7,3,4,6,14,11]),([w13,w98,w0,w3,w5],[1,3,2,4,12,17,18,10,7,13]),([w7,w12,w9,w0,w3],[2,1,4,3,11,5,7,14,6,18]),([w39,w9,w0,w3,w5],[4,3,1,2,12,17,18,7,11,0])]
noncomputable def s11_G4x15:=[([w12,w2,w0,w14,w3],[2,12,7,1,8,3,11,15,5,6,64]),([w125,w9,w0,w4,w3],[2,1,5,4,3,6,7,14,11]),([w24,w9,w0,w3,w5],[1,4,2,3,7,12,17,11,60,0]),([w187,w2,w0,w14,w3],[2,12,7,1,8,4,11,3,58,64]),([w16,w2,w0,w14,w3],[2,10,1,12,7,8,5,11,27,3])]
noncomputable def s11_G4x16:=[([w30,w38,w1,w0,w3],[5,2,1,9,4,3,12,60,57,59]),([w8,w16,w2,w0,w5],[1,7,10,3,2,25,16,20,5]),([w172,w1,w0,w4,w3],[5,1,2,4,3,6,14,9,8]),([w79,w1,w9,w4,w3],[2,1,12,6,3,4,14,9,8]),([w121,w2,w0,w3,w5],[5,3,20,6,1,2,10,38,13,62,0]),([w1,w9,w32,w0,w5],[1,3,2,4,7,5,59,182,60,57,0]),([w38,w1,w43,w4,w3],[12,7,2,1,3,4,9,58,65,57]),([w13,w16,w0,w3,w5],[1,3,2,20,5,6,18,10,7,13])]
noncomputable def s11_D4:=(BN (BN (BN (BN (BL s11_G4x0) (BL s11_G4x1)) (BL s11_G4x2)) (BN (BN (BN (BL s11_G4x3) (BL s11_G4x4)) (BL s11_G4x5)) (BN (BL s11_G4x6) (BL s11_G4x7)))) (BN (BN (BN (BL s11_G4x8) (BL s11_G4x9)) (BN (BL s11_G4x10) (BL s11_G4x11))) (BN (BN (BN (BL s11_G4x12) (BL s11_G4x13)) (BL s11_G4x14)) (BN (BL s11_G4x15) (BL s11_G4x16)))))
set_option maxHeartbeats 0 in theorem s11_C4x0 : K true s11_T s11_t 3 s11_D3 s11_G4x0 = true := rfl
set_option maxHeartbeats 0 in theorem s11_C4x1 : K true s11_T s11_t 3 s11_D3 s11_G4x1 = true := rfl
set_option maxHeartbeats 0 in theorem s11_C4x2 : K true s11_T s11_t 3 s11_D3 s11_G4x2 = true := rfl
set_option maxHeartbeats 0 in theorem s11_C4x3 : K true s11_T s11_t 3 s11_D3 s11_G4x3 = true := rfl
set_option maxHeartbeats 0 in theorem s11_C4x4 : K true s11_T s11_t 3 s11_D3 s11_G4x4 = true := rfl
set_option maxHeartbeats 0 in theorem s11_C4x5 : K true s11_T s11_t 3 s11_D3 s11_G4x5 = true := rfl
set_option maxHeartbeats 0 in theorem s11_C4x6 : K true s11_T s11_t 3 s11_D3 s11_G4x6 = true := rfl
set_option maxHeartbeats 0 in theorem s11_C4x7 : K true s11_T s11_t 3 s11_D3 s11_G4x7 = true := rfl
set_option maxHeartbeats 0 in theorem s11_C4x8 : K true s11_T s11_t 3 s11_D3 s11_G4x8 = true := rfl
set_option maxHeartbeats 0 in theorem s11_C4x9 : K true s11_T s11_t 3 s11_D3 s11_G4x9 = true := rfl
set_option maxHeartbeats 0 in theorem s11_C4x10 : K true s11_T s11_t 3 s11_D3 s11_G4x10 = true := rfl
set_option maxHeartbeats 0 in theorem s11_C4x11 : K true s11_T s11_t 3 s11_D3 s11_G4x11 = true := rfl
set_option maxHeartbeats 0 in theorem s11_C4x12 : K true s11_T s11_t 3 s11_D3 s11_G4x12 = true := rfl
set_option maxHeartbeats 0 in theorem s11_C4x13 : K true s11_T s11_t 3 s11_D3 s11_G4x13 = true := rfl
set_option maxHeartbeats 0 in theorem s11_C4x14 : K true s11_T s11_t 3 s11_D3 s11_G4x14 = true := rfl
set_option maxHeartbeats 0 in theorem s11_C4x15 : K true s11_T s11_t 3 s11_D3 s11_G4x15 = true := rfl
set_option maxHeartbeats 0 in theorem s11_C4x16 : K true s11_T s11_t 3 s11_D3 s11_G4x16 = true := rfl
theorem s11_I4 : LevelNT true s11_T 4 s11_D4 := (LN (LN (LN (LN (LL s11_B s11_W s11_I3 s11_C4x0) (LL s11_B s11_W s11_I3 s11_C4x1)) (LL s11_B s11_W s11_I3 s11_C4x2)) (LN (LN (LN (LL s11_B s11_W s11_I3 s11_C4x3) (LL s11_B s11_W s11_I3 s11_C4x4)) (LL s11_B s11_W s11_I3 s11_C4x5)) (LN (LL s11_B s11_W s11_I3 s11_C4x6) (LL s11_B s11_W s11_I3 s11_C4x7)))) (LN (LN (LN (LL s11_B s11_W s11_I3 s11_C4x8) (LL s11_B s11_W s11_I3 s11_C4x9)) (LN (LL s11_B s11_W s11_I3 s11_C4x10) (LL s11_B s11_W s11_I3 s11_C4x11))) (LN (LN (LN (LL s11_B s11_W s11_I3 s11_C4x12) (LL s11_B s11_W s11_I3 s11_C4x13)) (LL s11_B s11_W s11_I3 s11_C4x14)) (LN (LL s11_B s11_W s11_I3 s11_C4x15) (LL s11_B s11_W s11_I3 s11_C4x16)))))
noncomputable def s11_G5x0:=[([w28,w24,w2,w0,w4,w3],[3,4,11,13,7,59,57,17,58,8]),([w17,w24,w2,w0,w20,w3],[4,3,1,2,5,13,11,15,37,7,8,9,17,60]),([w54,w11,w1,w2,w0,w4],[2,1,6,4,3,5,10,13,7,9,59]),([w16,w2,w0,w4,w3,w5],[1,12,33,2,6,3,30,8,7,58,65,103,196,0]),([w16,w2,w0,w4,w53,w3],[1,2,12,6,7,3,11,58,30,65,80]),([w126,w2,w0,w4,w3,w5],[1,12,4,2,6,3,14,9,8,7,11,58,65,64,0]),([w17,w93,w1,w2,w0,w3],[2,1,5,11,12,9,6,15,8,3,24,13,57,61]),([w8,w1,w6,w0,w4,w5],[1,3,12,14,2,11,4,5,28,23,21,6,35,7,66,0]),([w39,w2,w0,w4,w14,w3],[12,8,4,3,11,2,1,15,21,17,7,64,0]),([w8,w11,w1,w2,w43,w4],[1,2,7,6,22,4,3,25,27,12,16,10,14,0]),([w8,w1,w9,w0,w4,w5],[1,25,3,14,2,11,4,16,6,5,30,23,21,7,66,60,0]),([w11,w16,w2,w0,w4,w3],[2,1,5,3,6,20,7,11,10,8,24,58,65,70])]
noncomputable def s11_G5x1:=[([w12,w2,w0,w36,w4,w3],[2,1,7,11,16,18,4,45,5,12,3,20]),([w12,w2,w0,w20,w3,w5],[3,1,9,12,2,8,18,15,10,5,6,21,37,26,14,11,70,0]),([w1,w63,w0,w4,w20,w3],[2,3,8,11,12,1,4,5,17,6,66,57]),([w60,w1,w6,w2,w0,w4],[1,2,13,8,12,7,58,5,57,6]),([w21,w2,w0,w4,w52,w3],[2,1,3,4,5,6,8,11,57]),([w18,w1,w9,w0,w3],[57,2,16,1,12,7,9,4,66,33,23,3,65,0]),([w150,w1,w2,w0,w4,w3],[8,1,2,12,13,17,5,7,58,63])]
noncomputable def s11_G5x2:=[([w40,w2,w0,w4,w73,w3],[2,1,3,11,8,58,57,32,61]),([w1,w2,w0,w4,w140],[57,2,10,8,1,12,58,9,7,64,61,59]),([w1,w2,w0,w137,w3],[57,2,8,1,58,23,7,12,64,61,59]),([w1,w9,w0,w4,w20,w3],[2,3,11,1,8,4,12,15,6,57,69,58,0]),([w51,w2,w0,w4,w3,w22],[3,6,10,9,4,1,60,29,5,11,64,65,0]),([w7,w1,w9,w0,w3],[57,2,1,3,4,7,9,11,10,23,66,5,18]),([w1,w6,w2,w0,w14,w5],[1,3,5,2,14,11,4,23,21,28,15,59,60,0]),([w1,w6,w2,w0,w4,w58],[1,2,3,4,13,8,14,58,22,57]),([w1,w6,w0,w4,w107,w3],[1,2,3,4,7,11,58,21,6,14,59]),([w11,w1,w63,w6,w0,w4],[1,6,8,4,2,3,12,5,14,7,10,60]),([w124,w2,w0,w4,w3,w65],[12,4,10,9,5,8,1,6,41,11,58,64,65,0]),([w12,w2,w0,w26,w3,w5],[12,20,3,1,19,6,7,26,2,9,10,21,8,11,0]),([w11,w12,w2,w0,w4,w3],[5,4,3,6,1,59,9,11,7,8,24])]
noncomputable def s11_G5x3:=[([w78,w11,w1,w2,w0,w4],[1,6,15,5,2,25,16,10,7,13,14,4,57,61]),([w1,w2,w201,w0,w4,w3],[2,3,6,7,20,9,1,57,58,62,64]),([w144,w1,w2,w0,w4,w3],[1,2,3,4,6,5,10,9,61]),([w8,w1,w2,w32,w0,w4],[1,3,10,7,2,60,5,57,14,58,131,125,0]),([w12,w2,w0,w4,w15,w3],[1,5,17,8,11,3,26,65,6,4,27,59,58,140]),([w55,w1,w2,w0,w4,w5],[2,6,4,8,1,3,11,5,59,23,10,58]),([w12,w2,w0,w4,w3,w29],[1,2,5,7,12,9,6,20,4,16,3,65]),([w12,w2,w25,w4,w3,w5],[12,1,2,6,4,3,14,9,8,7,11,122,75,0]),([w12,w2,w0,w4,w3,w89],[12,1,2,6,4,3,14,9,8,7,11,140,75,0])]
noncomputable def s11_G5x4:=[([w165,w1,w2,w0,w4,w3],[2,1,12,7,9,57,58,5]),([w8,w1,w2,w0,w84,w4],[1,3,7,2,4,25,58,8,5,57,14,59]),([w1,w2,w0,w4,w88],[58,1,14,8,17,18,3,4,2,183,22,57,78,0]),([w10,w12,w2,w4,w3],[1,2,4,3,5,26,9,16,6,25,12,117,0])]
noncomputable def s11_G5x5:=[([w7,w19,w1,w0,w3,w5],[1,3,15,9,5,19,18,10,7,28,13,66]),([w7,w13,w1,w0,w3,w5],[2,4,1,3,8,18,10,5,14,28,13,59,57,0]),([w8,w61,w1,w2,w0,w4],[1,3,2,13,8,4,7,58,5,57]),([w1,w2,w71,w4,w22],[1,17,18,2,11,3,4,14,27,6,23,22,58,78,146,0]),([w50,w1,w6,w2,w0,w4],[2,1,3,4,14,5,35,13,28,57,60,59,0]),([w18,w13,w1,w0,w3,w5],[2,1,12,8,5,16,10,3,18,26,4,13,59,57,73])]
noncomputable def s11_G5x6:=[([w17,w40,w2,w0,w4,w3],[1,2,3,5,6,15,7,8,32,11,9,24]),([w11,w1,w2,w0,w4,w44],[1,2,5,3,4,8,11,7,14,10,6,60,59]),([w38,w1,w0,w4,w3,w27],[1,3,15,10,19,7,9,57,60]),([w17,w21,w2,w0,w4,w3],[1,2,5,3,4,6,7,8,11,9,24]),([w8,w1,w2,w0,w52,w5],[1,10,11,3,2,4,25,16,6,5,21,14,59]),([w79,w1,w2,w4,w3,w5],[2,5,3,1,4,6,14,9,8,10,13,61,63,168,60,0]),([w1,w2,w0,w4,w225,w3],[2,1,12,6,4,3,8,11,57]),([w11,w1,w6,w2,w0,w14],[1,4,2,3,7,10,8,36,57,5,14,22,59,0]),([w30,w1,w6,w2,w32,w0],[2,1,3,4,5,7,14,6,13,36,60,57,0]),([w21,w2,w43,w4,w3],[65,6,9,3,10,4,27,11,2,1,22,57,0]),([w8,w1,w2,w33,w4,w5],[1,14,11,2,3,16,4,6,5,27,42,58,21,7,190]),([w16,w2,w0,w3,w5],[1,5,3,2,20,10,7,8,6,12,25,16,11,195,103,0])]
noncomputable def s11_G5x7:=[([w13,w1,w0,w20,w3,w5],[1,9,3,5,2,18,15,10,8,12,14,13,59,57,0]),([w11,w30,w1,w6,w2,w0],[1,2,4,3,5,13,14,36,8,7,10,6,57,59]),([w19,w38,w1,w0,w4,w3],[19,15,3,9,7,1,57,60]),([w8,w1,w2,w0,w4,w58],[1,3,2,13,8,14,60,5,57,58]),([w1,w2,w0,w53,w3,w5],[1,12,3,2,6,20,7,10,8,11,0]),([w48,w1,w2,w0,w3,w5],[19,5,3,20,1,6,9,59,21,155,0]),([w1,w2,w0,w85,w3,w5],[1,12,2,7,10,6,8,16,3,13])]
noncomputable def s11_G5x8:=[([w19,w1,w0,w4,w3,w66],[1,3,15,9,7,19,57]),([w19,w1,w0,w4,w3,w22],[19,15,9,10,3,1,5,12,2,66,60]),([w13,w1,w0,w4,w3,w22],[1,3,9,10,2,4,58,66,72,73,0]),([w1,w9,w0,w14,w3],[57,2,8,4,7,9,3,1,12,21,15,11,144,66,0]),([w13,w1,w0,w26,w3,w5],[1,20,3,5,19,18,10,2,9,21,7,8,13,59,0]),([w10,w1,w9,w4,w3,w5],[2,1,5,4,3,6,14,9,8,57,99,58,112,0]),([w13,w1,w0,w4,w22,w5],[2,4,1,3,14,8,21,5,25,16,30,10,13,66,143,58,0]),([w11,w48,w1,w2,w0,w3],[1,5,3,2,4,6,7,10,59]),([w11,w98,w2,w0,w4,w3],[1,2,5,17,4,3,11,7,8,24,70])]
noncomputable def s11_G5x9:=[([w1,w2,w0,w15,w3,w66],[2,6,1,7,9,3,20,57,17,8,58,59]),([w1,w2,w0,w14,w20,w3],[2,8,3,15,11,1,18,12,10,5,57,71,66,0]),([w1,w2,w0,w44,w20,w5],[1,3,11,10,2,4,14,12,21,28,15,9,13,0]),([w7,w1,w6,w2,w0,w5],[2,4,1,3,11,10,5,7,6,13,0]),([w8,w7,w1,w2,w0,w5],[1,4,11,10,2,3,25,16,28,21,7,0]),([w7,w12,w2,w0,w3,w5],[4,3,1,2,6,8,18,5,14,7,10,28,26,11,0]),([w30,w1,w6,w2,w0,w5],[2,3,1,4,5,11,8,14,28,23,6,13,60,0]),([w1,w6,w2,w0,w84,w4],[1,2,3,4,7,8,58,6,57,14,59]),([w1,w2,w0,w222,w4,w3],[1,3,7,11,10,6,8,2,4,57,64,62,59,61]),([w1,w2,w0,w84,w3,w5],[1,12,3,2,6,4,7,10,59]),([w1,w2,w0,w134,w3,w5],[1,12,4,2,6,7,9,38,8,16,3,59,0]),([w1,w2,w0,w139,w3,w5],[1,12,2,7,10,6,14,16,59]),([w11,w1,w2,w25,w3,w5],[1,5,2,3,6,7,38,59,14,12,10,24,63])]
noncomputable def s11_G5x10:=[([w1,w2,w0,w4,w224,w3],[2,1,12,11,8,58,57,61]),([w1,w2,w0,w4,w230,w3],[1,3,5,7,11,2,8,10,32,59,15,61,64,62,63]),([w1,w2,w0,w4,w106,w3],[2,3,10,11,1,57,60,58,62,64,0]),([w1,w2,w0,w4,w44,w5],[1,12,3,2,4,11,14,8,23,28,6,7,13,58,59]),([w1,w2,w0,w86,w3,w5],[1,5,9,3,2,18,17,10,16,8,59,70,57]),([w7,w1,w6,w0,w14,w3],[1,3,2,4,11,18,10,5,21,8,28,57,59,0]),([w1,w2,w0,w26,w14,w3],[1,12,20,3,7,22,19,10,9,8,59]),([w18,w1,w6,w2,w0,w5],[2,1,5,4,8,12,11,10,3,7,6,15,13,59]),([w1,w6,w9,w0,w4,w5],[1,3,2,4,14,11,23,8,66,5,7,60,0]),([w1,w2,w0,w4,w231,w3],[1,2,12,6,3,13,8,58,9,63]),([w1,w2,w43,w4,w52,w3],[2,1,3,4,12,6,27,11,57]),([w8,w18,w1,w2,w0,w5],[2,8,6,1,11,10,16,25,5,21,14,3,7,15,4]),([w17,w16,w2,w0,w15,w3],[6,1,2,12,3,13,11,17,7,8,9,33,58,65]),([w18,w12,w2,w0,w3,w5],[5,1,2,8,12,16,26,3,7,10,6,4,11,65,0]),([w61,w1,w2,w0,w3,w5],[1,5,4,9,2,3,7,6,38,59,13,61]),([w95,w1,w0,w4,w3,w5],[5,1,4,2,3,6,14,9,8,10,13,73,57,163,61,0])]
noncomputable def s11_G5x11:=[([w1,w2,w0,w26,w4,w76],[1,3,5,2,4,6,19,7,9,16,14,58,57,59]),([w24,w2,w0,w4,w44,w3],[1,2,12,7,3,4,11,60,17,80,0]),([w1,w2,w32,w0,w3,w5],[1,5,3,2,4,6,7,10,59]),([w1,w2,w103,w0,w3,w5],[1,6,3,2,4,7,9,8,5,28,59,185,0]),([w18,w21,w2,w0,w4,w3],[1,22,11,5,8,10,4,58,57,3,16,59]),([w23,w21,w2,w0,w4,w3],[19,17,5,7,9,1,3,4,10,16,57,58]),([w8,w11,w21,w2,w0,w4],[3,4,7,1,2,10,6,22,25,5,16,27,14,0]),([w125,w2,w0,w4,w3,w5],[1,12,4,2,6,3,14,9,8,7,11,65,58,64,0]),([w13,w1,w25,w4,w3,w5],[1,2,5,4,3,6,14,9,8,18,57,164,58,121,0])]
noncomputable def s11_G5x12:=[([w1,w6,w2,w32,w0,w4],[1,2,3,4,7,60,6,14,57,59,0]),([w7,w21,w2,w0,w4,w3],[1,3,4,11,8,10,6,60,5,57,59,0]),([w39,w6,w2,w0,w14,w3],[3,4,2,1,7,5,11,10,21,8,18,31,15,0]),([w1,w2,w33,w26,w4,w3],[1,3,5,2,4,6,19,7,9,16,14,11,58,57]),([w1,w2,w33,w72,w4,w3],[2,1,3,4,6,13,10,57,16,42,58]),([w1,w2,w0,w53,w15,w5],[1,12,11,10,2,6,30,14,3,20,50,9,13]),([w11,w13,w1,w0,w4,w3],[1,2,3,4,5,59,9,13,10,8,34]),([w10,w13,w1,w4,w3],[58,1,9,8,12,2,6,39,13,4,3,5])]
noncomputable def s11_G5x13:=[([w8,w60,w1,w2,w0,w4],[1,3,2,13,8,7,60,57,5,58]),([w8,w68,w1,w2,w0,w4],[1,3,10,7,2,4,13,36,57,60,59,0]),([w11,w1,w2,w0,w58,w3],[1,2,5,10,4,3,9,8,13,59,22,60]),([w17,w59,w1,w2,w0,w3],[2,17,5,1,3,20,8,9,4,11,80,0]),([w1,w102,w0,w4,w3],[58,7,1,11,2,9,57,23,8,63,61])]
noncomputable def s11_G5x14:=[([w1,w2,w0,w64,w26,w4],[1,12,3,2,6,8,15,14,19,58,7,9,57,59]),([w19,w1,w0,w4,w138,w3],[19,15,3,9,7,1,12,57,8]),([w8,w24,w2,w0,w4,w3],[3,7,1,10,2,11,58,5,60,62,88,127,0]),([w54,w24,w2,w0,w4,w3],[1,2,17,5,4,3,10,7,11,60,80,0]),([w1,w6,w0,w4,w22],[1,3,18,2,4,5,17,12,14,6,22,10,66,60,180,0]),([w39,w2,w0,w14,w3],[5,3,11,25,4,7,2,1,26,12,21,15,16,71,70,80,0]),([w1,w2,w198,w0,w4,w3],[1,12,9,8,3,2,11,4,66,57,62,64,61]),([w13,w1,w0,w4,w58,w3],[1,2,4,3,13,8,5,9,22,60,59]),([w1,w2,w70,w0,w4,w3],[1,2,12,7,3,4,17,9,24,60,57,0]),([w1,w9,w0,w15,w3,w5],[1,9,3,2,12,17,20,4,14,8,7,11,57,141,58,0])]
noncomputable def s11_G5x15:=[([w40,w2,w36,w4,w3],[2,1,7,11,27,10,5,3,15,6,23,9,32,138]),([w159,w1,w2,w0,w4,w3],[8,1,2,12,6,15,3,11,59,61]),([w54,w1,w2,w0,w4,w5],[2,6,4,8,1,3,11,5,59,23,10,58]),([w8,w1,w2,w0,w4,w22],[1,3,10,14,2,11,58,23,60,110,66,78,0]),([w62,w1,w2,w4,w3,w22],[1,6,9,10,2,3,58,5,60,63,145,0]),([w8,w11,w1,w6,w0,w4],[1,4,2,3,12,6,22,5,36,7,10,14,59]),([w8,w1,w2,w0,w72,w5],[1,3,11,10,2,4,55,42,6,28,8,21,14,7]),([w8,w1,w2,w0,w4,w65],[1,11,15,14,25,2,6,58,8,5,23,4,7,59]),([w8,w1,w129,w0,w4,w3],[1,15,10,9,3,19,12,5,6,2,60,66,57]),([w143,w1,w2,w0,w4,w3],[1,2,12,6,15,9,10,58,11,57]),([w23,w1,w2,w4,w3,w65],[19,9,5,10,6,1,4,15,8,2,3,61,101,90]),([w10,w1,w2,w4,w3,w65],[1,12,9,10,2,6,5,61,8,63,113,0]),([w18,w23,w1,w2,w3,w5],[12,1,9,3,19,6,10,5,7,4,15,8,26,13,101,0]),([w18,w10,w1,w2,w3,w5],[2,5,1,8,12,16,10,3,26,6,13,63,0]),([w10,w1,w2,w26,w3,w5],[2,5,20,3,1,9,10,6,7,19,26,21,8,13,0])]
noncomputable def s11_G5x16:=[([w145,w1,w2,w0,w4,w3],[1,2,12,6,4,3,9,18,8]),([w17,w24,w2,w0,w3],[1,2,17,4,3,5,10,7,11,13,12,8,70,102]),([w8,w1,w2,w0,w20,w5],[1,11,10,3,2,25,16,14,4,5,6,15,0]),([w10,w1,w2,w20,w3,w5],[2,5,9,1,15,3,10,21,26,6,8,14,13,57,0]),([w54,w1,w2,w0,w20,w5],[2,4,11,10,1,3,21,5,9,14,6,15,0]),([w10,w7,w1,w2,w3,w5],[1,2,3,4,6,8,10,5,14,26,28,13,57,0]),([w23,w30,w1,w2,w0,w3],[9,1,17,5,2,19,58,57,4,13]),([w21,w2,w33,w4,w3],[57,2,16,1,6,23,4,3,5,7,9]),([w8,w11,w1,w2,w33,w4],[1,2,7,10,3,4,13,16,5,27,14,57,58,191]),([w8,w1,w2,w43,w4,w5],[1,14,11,2,3,25,4,6,27,12,16,30,23,21,35,7,78,0])]
noncomputable def s11_G5x17:=[([w146,w1,w2,w0,w4,w3],[1,2,12,6,4,3,10,9,60]),([w78,w1,w2,w0,w4,w5],[1,25,6,15,5,11,2,20,16,59,23,7,60,61]),([w117,w1,w2,w0,w4,w3],[2,1,12,10,11,57,58,5,0]),([w61,w1,w6,w2,w0,w4],[1,2,13,8,12,7,58,5,57,6]),([w1,w2,w33,w4,w52,w3],[2,1,3,4,5,6,16,11,57]),([w1,w9,w25,w4,w3],[57,2,8,4,3,1,23,12,7,9,6,65]),([w1,w2,w0,w15,w3,w46],[2,12,1,7,9,17,5,13,57,4,61]),([w39,w6,w2,w0,w4,w3],[2,1,4,3,7,5,11,17,8,18,31,71,0]),([w161,w1,w2,w0,w4,w3],[2,1,12,4,10,8,11,57,58,15]),([w11,w10,w1,w2,w4,w3],[1,2,5,3,6,59,9,13,12,10,8,34])]
noncomputable def s11_G5x18:=[([w1,w2,w0,w4,w226,w3],[2,12,10,4,9,1,6,3,57,64,62,60,61]),([w1,w2,w0,w4,w227,w3],[1,2,12,6,4,3,13,8,60]),([w1,w2,w0,w4,w229,w3],[1,12,7,3,2,6,15,59,14,11,8,57,64,62,61]),([w1,w2,w0,w4,w137,w3],[2,1,12,11,8,58,57,61]),([w1,w2,w0,w234,w20,w3],[1,13,11,3,2,12,7,59,5,15,177,57,58]),([w1,w2,w0,w44,w14,w3],[1,12,4,2,3,7,21,10,8,14,11,59]),([w1,w2,w203,w0,w4,w3],[2,12,10,8,1,5,11,57,58,62,64]),([w8,w1,w2,w25,w4,w5],[1,25,6,14,2,16,11,3,4,5,30,23,21,7,78,58,0]),([w1,w2,w202,w0,w4,w3],[1,2,12,7,11,58,5,57,14,59]),([w1,w2,w0,w26,w57,w3],[1,12,3,2,6,9,7,13,14,19,10,8,58,0])]
noncomputable def s11_G5x19:=[([w174,w1,w2,w0,w3],[57,40,13,1,11,3,58,7,9,60]),([w1,w2,w43,w72,w4,w3],[2,1,3,4,6,11,10,57,12,29,27,30,78]),([w23,w1,w9,w0,w4,w3],[1,17,7,5,2,9,19,3,4,16,57,0]),([w13,w12,w0,w4,w3],[1,2,12,4,3,18,8,6,9,5,25,26,16,114,0]),([w10,w1,w9,w0,w4,w3],[2,1,12,6,9,8,16,3,7,14,57,0]),([w59,w10,w1,w2,w3,w5],[1,17,5,2,3,20,10,9,14,7,26,13,68,0])]
noncomputable def s11_G5x20:=[([w1,w127,w36,w4,w3],[57,2,10,16,1,23,4,5,61,7,9,12]),([w24,w6,w2,w0,w4,w3],[2,1,3,4,7,11,58,17,102,0]),([w47,w1,w2,w0,w3,w5],[1,15,5,3,2,7,10,21,9,6,14,13,70,57]),([w1,w2,w104,w4,w3],[57,2,10,8,1,23,12,58,7,9,61]),([w13,w1,w6,w0,w4],[58,1,8,18,2,12,13,3,4,10,66,5,0]),([w17,w1,w2,w33,w4,w3],[2,1,3,4,5,6,7,16,11,9,24]),([w35,w1,w2,w0,w3,w5],[2,4,1,3,18,8,9,10,17,5,7,11,57,0]),([w12,w9,w0,w4,w3,w5],[4,3,1,2,12,6,14,9,8,7,11,69,72,0]),([w60,w1,w2,w0,w3,w5],[1,6,3,9,2,4,7,5,59,13,58,87]),([w8,w21,w2,w0,w4,w5],[3,14,11,1,2,16,4,6,25,5,27,30,23,21,35,7,0]),([w55,w11,w1,w2,w0,w4],[2,1,6,4,3,5,10,13,7,9,59])]
noncomputable def s11_G5x21:=[([w40,w2,w0,w135,w4,w3],[1,2,3,11,16,57,58,32,61]),([w1,w6,w2,w0,w20,w5],[1,3,11,10,2,4,14,21,13,28,15,0]),([w21,w2,w0,w4,w20,w3],[1,3,8,4,11,5,10,15,6,57,60,59,62,74]),([w1,w6,w0,w4,w106,w3],[2,3,10,1,5,4,12,66,21,28,60]),([w1,w9,w0,w4,w14,w3],[2,3,8,1,15,12,66,5,57,69,0]),([w12,w2,w0,w4,w3,w27],[2,1,3,4,7,18,8,31,6,5,9,11]),([w17,w1,w2,w0,w52,w3],[2,1,5,4,3,6,13,7,8,11,59]),([w12,w2,w0,w4,w3,w77],[4,3,1,2,12,6,14,9,18,7,11,126,72,65,0]),([w11,w1,w9,w0,w3,w5],[1,3,2,4,5,7,59,14,10,24,148,0])]
noncomputable def s11_G5x22:=[([w40,w2,w0,w26,w4,w3],[1,3,5,2,6,15,19,32,7,9,8,14,11,58,57]),([w17,w1,w2,w0,w73,w3],[2,1,12,6,3,15,11,7,8,9,24]),([w1,w2,w0,w4,w141],[57,2,10,8,1,12,58,9,7,64,61,59]),([w17,w1,w2,w0,w4,w76],[2,1,3,4,5,6,8,9,7,24,57,59]),([w17,w1,w2,w0,w44,w3],[2,1,12,3,4,21,14,13,57]),([w1,w6,w2,w0,w4,w22],[1,3,10,2,4,11,14,58,23,6,59,0]),([w17,w1,w2,w0,w14,w3],[2,5,3,15,1,21,9,8,11,13,60,80,59]),([w47,w1,w6,w2,w0,w14],[1,15,4,2,7,10,23,11,36,14,21,13,0]),([w38,w1,w2,w0,w4],[57,10,2,8,19,3,7,58,64,60,59]),([w1,w6,w2,w0,w4,w65],[1,15,14,2,11,4,58,23,6,8,7,59]),([w10,w1,w6,w2,w4],[58,1,14,8,2,4,3,13,5,39,12,6,112,0]),([w21,w2,w0,w26,w4,w3],[1,3,5,2,4,22,19,7,20,10,9,8,14,11]),([w21,w2,w0,w72,w4,w3],[2,1,3,4,6,11,10,57,5,29,8,30,0]),([w8,w10,w1,w2,w4],[58,1,14,8,13,3,2,6,22,10,136,5,57,0])]
noncomputable def s11_G5x23:=[([w113,w1,w2,w0,w14,w3],[2,12,11,1,8,5,10,15,57,3,26,16]),([w23,w1,w2,w0,w14,w3],[1,21,9,5,2,58,19,57,4,16,65]),([w18,w1,w2,w0,w14,w3],[2,12,11,1,8,5,10,4,57,3,16,65]),([w1,w6,w131,w0,w4,w3],[2,1,3,4,7,9,57,6,21,17,60]),([w7,w1,w2,w0,w14,w3],[2,3,11,1,4,18,8,10,5,57,0]),([w30,w1,w2,w0,w14,w3],[2,5,3,15,1,66,8,12,31,13,57,120,0])]
noncomputable def s11_G5x24:=[([w1,w2,w0,w108,w3,w5],[1,18,8,2,12,9,10,6,17,15,3,4,14,11,57,70]),([w17,w1,w2,w0,w64,w4],[2,1,12,6,3,15,9,16,7,24,59]),([w7,w1,w0,w14,w3],[2,4,11,1,3,18,5,10,21,16,12,15,66,184,57,0]),([w1,w6,w2,w25,w4,w5],[1,2,3,4,14,11,5,23,6,8,28,7,101,58,0]),([w1,w2,w45,w0,w3,w5],[1,3,2,7,10,4,8,5,28,6,14,13,59]),([w19,w12,w2,w0,w4,w3],[19,15,7,3,9,1,5,12,6,11,18,8,29]),([w13,w12,w2,w0,w4,w3],[1,2,3,4,18,9,8,5,11,92,0])]
noncomputable def s11_G5x25:=[([w19,w1,w2,w0,w14,w3],[1,15,9,3,7,19,5,12,21,8,57,60]),([w11,w40,w2,w0,w4,w3],[2,1,3,5,6,15,9,11,32,7,8,24]),([w1,w2,w32,w0,w5],[1,5,3,2,4,7,10,8,14,12,6,16,59,181,0]),([w1,w6,w45,w0,w4,w3],[1,2,3,4,7,5,22,58,6,28,24,57,0]),([w11,w21,w2,w0,w4,w3],[2,1,6,4,3,5,9,11,7,8,24]),([w1,w9,w0,w4,w3,w29],[2,1,5,7,12,9,6,20,4,16,3,57]),([w1,w9,w25,w4,w3,w5],[1,2,12,6,4,3,14,9,8,7,11,165,73,99,0]),([w1,w9,w0,w4,w3,w89],[1,2,12,6,4,3,14,9,8,7,11,99,73,0]),([w13,w1,w25,w4,w3],[2,1,12,3,4,18,8,6,9,5,25,73,121,0])]
noncomputable def s11_G5x26:=[([w1,w2,w0,w4,w3,w240],[2,1,12,6,3,4,7,9,57]),([w28,w35,w1,w0,w4,w3],[2,1,3,4,13,8,22,6,5,57,60]),([w13,w12,w0,w4,w3,w5],[4,3,5,6,1,2,14,9,8,18,69,72,114,0]),([w1,w6,w2,w0,w4,w57],[1,2,3,13,8,14,58,20,6,57]),([w11,w68,w1,w2,w0,w4],[1,2,22,6,3,4,10,7,30,60]),([w1,w9,w0,w4,w15,w3],[2,5,17,1,8,11,3,66,27,57,69,0]),([w95,w1,w0,w4,w3],[5,1,2,3,4,18,8,6,13,9,10,60,61]),([w1,w2,w130,w0,w3,w5],[1,4,9,12,2,18,8,10,15,21,14,16,59,57,70]),([w17,w61,w1,w2,w0,w3],[2,1,5,4,3,6,13,10,8,11,59]),([w1,w2,w25,w4,w3,w77],[1,2,12,6,3,4,14,9,18,7,11,65,122,73,0])]
noncomputable def s11_G5x27:=[([w40,w2,w0,w64,w4,w3],[2,1,3,7,9,58,57,32,61]),([w7,w1,w2,w25,w3,w5],[2,1,3,4,6,8,18,5,14,7,38,28,11,57,58,0]),([w47,w1,w2,w0,w14,w3],[1,15,3,5,2,7,21,10,11,8,13,71,59,0]),([w30,w1,w2,w0,w3,w29],[1,2,9,12,6,7,57,13,3,58]),([w30,w1,w6,w0,w3,w27],[2,1,3,4,9,7,21,13,57,0]),([w16,w6,w2,w0,w4,w3],[2,1,7,12,11,58,5,6,65,103,0]),([w1,w128,w0,w4,w3,w27],[2,1,3,4,7,9,6,58,57,67]),([w17,w16,w2,w0,w3],[1,2,6,20,3,5,10,7,11,13,12,8,70,103])]
noncomputable def s11_G5x28:=[([w1,w2,w0,w4,w3,w243],[1,12,4,2,6,3,14,9,18,7,11,63,60,62,64]),([w1,w2,w0,w4,w3,w141],[2,1,12,7,9,58,57,61]),([w24,w2,w0,w3,w5],[1,5,3,2,4,10,7,8,17,12,25,16,11,102,70,0]),([w1,w2,w0,w20,w3,w46],[2,3,1,7,9,12,15,57,5,6,13,60]),([w1,w2,w0,w4,w3,w241],[1,12,4,9,10,2,6,58,8,63,62,64]),([w79,w1,w2,w4,w3],[3,4,1,2,5,18,8,6,13,9,12,10,60]),([w10,w1,w2,w15,w3,w5],[2,5,9,1,17,3,10,8,26,14,68,13,59,0])]
noncomputable def s11_G5x29:=[([w1,w6,w0,w4,w3,w66],[2,1,3,4,7,9,21,8,67,57]),([w1,w9,w0,w4,w3,w66],[2,1,3,4,7,9,57,21,8,59,60]),([w12,w2,w0,w4,w20,w3],[1,8,3,11,4,12,18,15,5,37,6,7,59,62,126]),([w13,w1,w0,w4,w22],[58,1,14,8,18,3,13,4,6,22,2,66,143,0]),([w1,w6,w0,w4,w3,w22],[1,3,10,2,4,9,5,12,21,60,59]),([w12,w6,w2,w0,w4,w5],[3,4,1,2,14,5,11,23,6,8,28,7,92,0]),([w12,w6,w2,w0,w4,w3],[2,1,4,3,7,5,11,6,8,18,31,14,92,0]),([w1,w9,w0,w26,w3,w5],[1,20,3,12,19,7,2,9,21,10,8,11,59,153,0]),([w12,w9,w2,w0,w4,w3],[2,1,4,3,7,11,8,5,18,37,0]),([w10,w1,w9,w4,w3],[2,1,3,4,12,9,16,6,8,5,99,112,14,0])]
noncomputable def s11_G5x30:=[([w1,w2,w0,w75,w3],[57,2,8,4,12,3,11,170,1,60,6,59,62,61,0]),([w1,w9,w0,w20,w3,w5],[1,3,9,2,8,37,12,15,5,6,14,11,176,59,60,57,0]),([w28,w13,w1,w0,w4,w3],[1,2,3,4,8,13,5,6,59,58]),([w110,w19,w1,w0,w4,w3],[2,10,15,9,19,3,12,1,6,58,57]),([w55,w1,w2,w0,w15,w5],[2,6,11,10,1,17,5,20,3,14,9,4,0]),([w59,w1,w2,w0,w3,w5],[1,17,5,2,7,10,3,20,9,4,14,13,70,63]),([w17,w1,w2,w0,w53,w3],[2,1,12,6,3,20,14,13,63]),([w48,w1,w2,w0,w3],[19,22,20,3,24,12,2,14,34,1,5,57,59,62,64,60,61]),([w11,w12,w2,w0,w3,w5],[5,3,4,6,1,7,26,59,14,10,24,62]),([w1,w102,w0,w4,w3,w5],[1,12,4,2,6,3,14,9,8,7,11,57,154,60,61,0]),([w17,w1,w2,w0,w85,w3],[2,1,12,6,7,24,13,58,8,3])]
noncomputable def s11_G5x31:=[([w151,w1,w2,w0,w4,w3],[1,2,12,6,3,15,7,9,11,8,24]),([w51,w2,w0,w4,w22],[17,3,10,14,4,11,16,1,6,22,58,110,59,0]),([w1,w6,w0,w14,w3,w27],[2,3,1,7,4,9,10,6,8,57,0]),([w11,w1,w2,w0,w4,w53],[1,2,5,3,6,8,11,7,14,12,10,59,58]),([w11,w1,w2,w0,w57,w3],[1,2,5,3,6,10,20,9,59,13,58]),([w11,w99,w2,w0,w4,w3],[1,2,5,3,6,20,7,11,10,8,24,58,65,70]),([w1,w2,w0,w215,w4,w3],[1,3,5,9,18,2,15,6,32,61,63,59,62,64,60]),([w177,w1,w2,w0,w4,w3],[2,1,12,4,7,9,57,58,15]),([w28,w12,w2,w0,w4,w3],[2,1,3,4,11,8,6,18,7,5,43,0]),([w1,w2,w0,w213,w4,w3],[1,2,12,7,11,58,63,14,61,59]),([w1,w2,w0,w14,w3,w29],[2,10,1,12,7,5,16,57,3,13]),([w11,w1,w6,w2,w0,w5],[1,4,2,3,14,7,10,8,28,5,6,34,59,60])]
noncomputable def s11_G5x32:=[([w78,w23,w1,w2,w4,w3],[10,19,9,6,5,1,3,4,2,81,57,90]),([w11,w24,w2,w0,w4,w3],[2,1,5,17,3,4,11,7,8,24,70]),([w1,w2,w0,w14,w239,w3],[2,12,8,11,1,10,4,3,57,26,15,71,0]),([w1,w2,w0,w14,w15,w3],[2,10,12,8,1,11,3,57,5,4,27,65,71,0]),([w21,w2,w0,w4,w3,w27],[2,1,3,4,10,9,7,57,8,5]),([w8,w1,w2,w0,w4,w57],[1,3,2,13,8,6,14,58,5,20,57]),([w47,w1,w63,w0,w4,w3],[1,4,12,2,3,7,6,17,5,8,9,11,24,60,0]),([w40,w2,w0,w4,w3,w76],[2,1,3,7,9,58,57,32,61]),([w28,w16,w2,w0,w4,w3],[2,3,11,13,7,5,12,57,58,6,8,142]),([w1,w2,w0,w4,w232,w3],[2,12,7,1,5,9,57,58,64,62]),([w35,w1,w6,w0,w4,w3],[1,2,3,4,10,5,11,6,17,60,57,0]),([w1,w2,w0,w4,w233,w3],[1,2,12,3,4,13,8,60,9,22,59])]
noncomputable def s11_G5x33:=[([w8,w38,w1,w0,w4,w3],[3,10,1,15,7,19,9,60,57,194,0]),([w19,w1,w63,w0,w4,w3],[1,9,3,7,12,19,4,5,6,22,57,60]),([w13,w1,w6,w0,w4,w5],[1,3,2,4,14,5,28,8,67,10,57,188,58,0]),([w13,w1,w6,w0,w4,w3],[1,2,3,4,10,9,60,66,67,0]),([w1,w2,w33,w4,w3,w5],[1,3,5,2,4,6,14,9,16,7,11,57,58,74,0]),([w19,w1,w9,w0,w4,w3],[1,15,7,3,9,19,12,2,8,57,58,59]),([w55,w16,w2,w0,w4,w3],[1,2,6,12,33,3,10,7,11,58,80,0]),([w13,w1,w9,w0,w4,w3],[2,1,3,4,9,8,66,7,13,14,60,0]),([w1,w2,w104,w4,w3,w5],[1,12,3,2,6,4,14,9,8,7,11,57,58,166,0]),([w11,w13,w1,w0,w3,w5],[1,3,2,4,5,18,10,59,14,7,34,60])]
noncomputable def s11_G5x34:=[([w1,w2,w0,w105,w4,w5],[1,12,3,2,6,4,11,8,23,13,7,59,60,61]),([w1,w2,w0,w73,w3,w5],[1,12,3,9,2,18,6,15,38,14,8,11,57,61]),([w1,w2,w0,w4,w138,w3],[2,3,7,1,9,57,58,60,64,62]),([w1,w2,w0,w44,w3,w5],[1,12,3,2,4,21,7,10,8,11,0]),([w1,w2,w0,w14,w3,w5],[1,12,3,15,2,9,8,5,21,14,11,57,70,71,59,60,0]),([w1,w2,w0,w4,w74,w5],[1,12,3,9,30,15,13,19,5,6,7,11,57,59,0]),([w38,w1,w2,w0,w4,w3],[10,1,3,7,2,57,60,9,58,62,64]),([w10,w1,w6,w2,w4,w5],[2,1,3,4,14,5,6,8,13,28,10,57,113,76,58,0]),([w10,w1,w6,w2,w4,w3],[1,2,4,3,10,9,58,6,76,0]),([w8,w10,w1,w2,w4,w5],[1,3,16,6,14,2,25,4,5,30,13,21,10,58,57,136,0]),([w8,w10,w1,w2,w4,w3],[1,9,10,4,2,58,57,113,0]),([w152,w1,w2,w0,w4,w3],[8,1,2,12,6,13,7,61,63]),([w1,w2,w0,w26,w58,w3],[1,12,4,2,3,9,10,13,14,19,8,58,59,0]),([w23,w12,w2,w0,w4,w3],[19,5,17,7,9,1,3,4,26,16,65,58]),([w10,w12,w2,w0,w4,w3],[1,2,5,9,26,8,12,16,3,6]),([w10,w1,w9,w2,w4,w3],[2,1,4,3,8,9,5,10,13,14,58,0]),([w67,w10,w1,w2,w4,w3],[1,2,12,6,3,4,14,10,13,9,8,99,0]),([w90,w1,w45,w0,w4,w3],[1,2,3,4,5,7,8,13,24,57,0])]
noncomputable def s11_G5x35:=[([w1,w2,w0,w209,w4,w3],[1,2,12,6,7,3,15,9,8,24,58,63]),([w1,w2,w0,w4,w46,w5],[1,12,4,8,2,13,6,3,57,14,7,59,0]),([w8,w19,w1,w33,w4,w3],[10,19,9,2,6,1,57,44,5,12,58,0]),([w1,w2,w0,w52,w3,w5],[1,12,4,9,2,18,6,3,10,59,11,57]),([w12,w2,w25,w4,w3],[65,6,9,5,4,3,18,2,1,11,8])]
noncomputable def s11_G5x36:=[([w154,w1,w2,w0,w4,w3],[1,2,12,6,3,4,8,9,7,24,57,59]),([w11,w1,w2,w0,w4,w74],[1,12,3,15,8,2,13,7,9,19,5,10,59,57]),([w13,w1,w2,w25,w4,w3],[1,2,3,4,9,18,8,5,11,78,0]),([w1,w2,w64,w36,w4,w3],[1,2,7,4,5,6,3,15,9,12,61]),([w160,w1,w2,w0,w4,w3],[7,1,2,3,4,5,6,8,9,24,59,61]),([w80,w1,w42,w0,w4,w3],[19,8,6,9,40,12,7,58,57,5,1]),([w11,w1,w2,w0,w4,w46],[1,2,6,4,3,5,10,9,11,7,59]),([w30,w19,w1,w2,w0,w3],[9,2,15,1,3,5,19,13,60,6,12,57]),([w118,w1,w2,w0,w4,w3],[2,1,12,10,11,57,58,5,0]),([w68,w1,w2,w0,w4,w3],[1,2,3,4,7,6,13,10,36,30,59,60]),([w11,w1,w2,w33,w4,w3],[1,2,3,4,5,6,9,11,7,16,24]),([w1,w9,w0,w14,w3,w5],[1,3,2,8,9,12,15,5,21,14,7,11,144,59,57,0])]
noncomputable def s11_G5x37:=[([w17,w47,w1,w2,w0,w3],[2,15,1,3,5,7,8,9,6,11,12,13,24,60,80,0]),([w8,w80,w1,w0,w4,w3],[10,19,9,6,2,12,57,1,58,5,0]),([w17,w35,w1,w2,w0,w3],[2,1,4,3,11,9,13,57,60,8,5,24]),([w12,w9,w0,w4,w3],[2,1,12,3,4,7,11,25,6,9,5,16,0]),([w11,w1,w9,w0,w4,w3],[1,2,4,3,5,59,9,11,7,8,24]),([w40,w2,w0,w4,w3,w5],[1,3,5,2,6,15,32,14,9,8,7,11,57,58,62,0]),([w17,w60,w1,w2,w0,w3],[2,1,6,3,4,5,13,10,8,11,59]),([w21,w2,w0,w4,w3,w5],[1,3,5,2,4,6,14,9,8,7,11,57,62,189,0]),([w100,w2,w0,w4,w3,w5],[1,12,4,2,6,3,14,9,8,7,11,57,62,64,0])]
noncomputable def s11_G5x38:=[([w17,w1,w2,w0,w108,w3],[2,1,12,6,3,4,9,7,8,17,15,11,13,80]),([w1,w6,w2,w0,w15,w5],[1,14,3,2,11,10,20,6,8,13,5,4,0]),([w21,w2,w0,w4,w15,w3],[1,5,17,8,11,3,10,65,58,4,27,59,0]),([w21,w2,w0,w4,w3,w29],[1,2,5,10,9,6,7,65,16,3,57,0]),([w12,w2,w0,w15,w3,w5],[12,1,9,3,2,17,26,20,10,4,14,8,11,65,70,0]),([w10,w13,w1,w4,w3,w5],[2,1,5,4,3,6,14,9,8,10,13,73,99,159,0]),([w17,w1,w2,w45,w0,w3],[2,1,3,4,7,24,13,60,8,5]),([w38,w1,w6,w0,w4,w3],[1,7,3,2,4,12,9,5,60,57,0])]
noncomputable def s11_G5x39:=[([w11,w1,w2,w0,w105,w4],[1,2,12,6,3,4,8,59,14]),([w155,w1,w2,w0,w4,w3],[1,2,12,6,3,4,8,13,60]),([w176,w1,w2,w0,w4,w3],[2,1,12,7,9,57,58,5]),([w11,w1,w6,w45,w0,w4],[1,2,3,4,8,6,7,10,28,22,57]),([w8,w13,w1,w0,w4,w5],[1,4,25,14,2,3,35,16,5,30,6,21,10,60,57,0]),([w8,w13,w1,w0,w4,w3],[1,3,9,10,2,4,6,5,58,72,73,57,0]),([w67,w13,w1,w0,w4,w3],[1,3,2,4,5,6,14,10,13,9,8,72,58,73,0])]
noncomputable def s11_G5x40:=[([w28,w1,w45,w0,w4,w3],[1,2,3,4,8,13,5,67,58,57]),([w1,w2,w0,w14,w3,w27],[2,7,1,10,3,4,8,57,5,13]),([w50,w1,w2,w0,w4,w5],[2,5,3,1,4,8,13,14,28,34,59,60,0]),([w50,w1,w2,w0,w4,w3],[1,2,12,9,13,3,4,67,35,34,60]),([w8,w19,w1,w43,w4,w3],[10,1,9,3,19,4,12,6,2,57,58,0]),([w16,w2,w0,w15,w3,w5],[12,1,10,8,2,17,3,20,65,9,33,30,11,0])]
noncomputable def s11_G5x41:=[([w8,w19,w21,w0,w4,w3],[3,10,9,19,1,4,12,5,8,6,57,0]),([w1,w2,w0,w4,w236,w3],[2,3,6,10,11,1,57,58,20,30,62,64]),([w8,w11,w1,w2,w0,w5],[1,4,6,7,10,2,3,25,16,30,5,14,21,60]),([w13,w1,w0,w15,w3,w5],[1,5,17,2,9,10,3,20,26,4,56,14,8,13,57,73,0]),([w10,w12,w2,w4,w3,w5],[5,2,1,4,3,6,14,9,8,26,65,113,117,0]),([w8,w16,w2,w0,w4,w3],[7,1,3,10,2,20,11,58,5,65,0]),([w10,w1,w2,w4,w57,w3],[1,2,12,6,13,8,61,9,63])]
noncomputable def s11_G5x42:=[([w7,w1,w2,w0,w3,w46],[2,1,3,4,7,9,6,5,57,13,60]),([w1,w2,w71,w4,w3,w22],[1,6,10,2,9,3,60,29,58,65,146,57,73,59,0]),([w11,w1,w2,w0,w14,w3],[1,5,4,7,2,3,10,8,59,11,22,57,0]),([w30,w1,w2,w0,w3,w27],[2,1,9,3,4,7,57,13,5,60]),([w1,w2,w25,w26,w3,w5],[1,12,20,3,19,7,38,6,2,9,21,10,8,11,0]),([w34,w12,w2,w0,w4,w3],[7,11,1,2,8,18,3,15,12,4,5,32,62,0]),([w1,w2,w25,w20,w3,w5],[1,9,12,2,8,18,3,15,38,5,6,21,14,11,57,58,0]),([w18,w1,w2,w0,w3,w46],[2,1,12,6,7,9,4,57,3,13,61]),([w8,w12,w2,w0,w4,w5],[3,25,6,14,1,11,2,16,4,5,30,23,21,7,92,0]),([w8,w12,w2,w0,w4,w3],[3,7,1,2,4,18,11,5,8,6,29,14,65,119,0]),([w1,w2,w0,w4,w3,w88],[1,3,6,9,10,2,4,58,57,62,64,0]),([w67,w12,w2,w0,w4,w3],[3,4,2,1,5,6,7,18,14,11,119,69,65,0])]
noncomputable def s11_G5x43:=[([w1,w2,w0,w20,w3,w66],[2,3,1,7,4,9,8,57,15,60,59]),([w62,w1,w2,w4,w22],[58,1,14,18,17,16,13,4,3,2,6,22,5,78,145,0]),([w62,w1,w2,w4,w3],[58,1,9,2,3,18,5,16,13,6,60,64,59]),([w19,w21,w2,w0,w4,w3],[19,15,7,3,9,1,5,6,4,10,8,57,60]),([w18,w1,w9,w0,w3,w5],[2,1,12,8,5,16,4,3,7,11,59,167,58,57,0]),([w1,w2,w0,w107,w3,w5],[1,3,2,7,10,4,14,8,59])]
noncomputable def s11_G5x44:=[([w1,w2,w0,w4,w238,w3],[1,2,12,7,11,61,57,60,14,59]),([w1,w2,w0,w4,w75,w3],[2,12,3,11,1,8,4,6,57,62,64,60,61]),([w1,w2,w0,w4,w140,w3],[2,1,12,9,7,58,57,61]),([w1,w2,w0,w4,w237,w3],[1,12,15,8,2,6,3,57,7,14,9,62,64,60,61,59]),([w28,w10,w1,w2,w4,w3],[4,3,1,2,8,13,5,6,9,22,58]),([w7,w1,w6,w0,w3,w5],[1,3,2,4,5,9,18,10,21,7,8,11,67]),([w7,w1,w9,w0,w3,w5],[2,4,1,3,8,5,14,7,28,11,187,59,60,57,0]),([w8,w1,w2,w0,w15,w5],[1,11,10,25,6,17,16,14,2,5,30,4,0]),([w1,w2,w0,w4,w53,w5],[1,12,3,2,6,11,14,8,23,50,7,13,58,59])]
noncomputable def s11_G5x45:=[([w24,w2,w0,w4,w3,w5],[1,12,4,2,3,17,30,8,7,58,102,62,175,127,0]),([w93,w1,w2,w0,w3,w5],[2,5,1,18,8,10,12,16,3,6,11,57]),([w38,w1,w0,w4,w3],[1,3,15,7,5,29,9,2,35,19,31,10,57,64,59,60]),([w1,w2,w70,w0,w4],[58,1,7,8,5,2,17,3,4,10,12,57,64,0]),([w1,w9,w0,w15,w3],[57,2,8,12,7,9,20,3,17,1,11,141,4,66,0]),([w24,w2,w0,w20,w3,w5],[15,1,18,8,2,12,3,10,9,5,17,21,37,7,11,0]),([w1,w9,w0,w4,w3,w27],[2,1,3,4,7,9,6,21,5,57,58]),([w1,w9,w0,w4,w3,w77],[1,4,2,3,12,6,14,9,8,7,11,69,57,0]),([w47,w13,w1,w0,w3,w5],[1,15,3,5,2,21,18,10,9,14,7,13,59,0]),([w11,w10,w1,w2,w3,w5],[1,5,2,3,6,10,59,14,12,7,26,34,61,0])]
noncomputable def s11_D5:=(BN (BN (BN (BN (BN (BL s11_G5x0) (BN (BL s11_G5x1) (BL s11_G5x2))) (BN (BN (BL s11_G5x3) (BL s11_G5x4)) (BL s11_G5x5))) (BN (BN (BL s11_G5x6) (BN (BL s11_G5x7) (BL s11_G5x8))) (BN (BN (BL s11_G5x9) (BL s11_G5x10)) (BN (BL s11_G5x11) (BL s11_G5x12))))) (BN (BN (BN (BN (BL s11_G5x13) (BL s11_G5x14)) (BN (BL s11_G5x15) (BL s11_G5x16))) (BN (BL s11_G5x17) (BN (BL s11_G5x18) (BL s11_G5x19)))) (BN (BN (BL s11_G5x20) (BN (BL s11_G5x21) (BL s11_G5x22))) (BN (BL s11_G5x23) (BL s11_G5x24))))) (BN (BN (BN (BN (BL s11_G5x25) (BL s11_G5x26)) (BN (BN (BL s11_G5x27) (BL s11_G5x28)) (BN (BL s11_G5x29) (BL s11_G5x30)))) (BN (BN (BL s11_G5x31) (BL s11_G5x32)) (BN (BL s11_G5x33) (BN (BL s11_G5x34) (BL s11_G5x35))))) (BN (BN (BN (BL s11_G5x36) (BL s11_G5x37)) (BN (BL s11_G5x38) (BN (BL s11_G5x39) (BL s11_G5x40)))) (BN (BN (BL s11_G5x41) (BL s11_G5x42)) (BN (BN (BL s11_G5x43) (BL s11_G5x44)) (BL s11_G5x45))))))
set_option maxHeartbeats 0 in theorem s11_C5x0 : K true s11_T s11_t 4 s11_D4 s11_G5x0 = true := rfl
set_option maxHeartbeats 0 in theorem s11_C5x1 : K true s11_T s11_t 4 s11_D4 s11_G5x1 = true := rfl
set_option maxHeartbeats 0 in theorem s11_C5x2 : K true s11_T s11_t 4 s11_D4 s11_G5x2 = true := rfl
set_option maxHeartbeats 0 in theorem s11_C5x3 : K true s11_T s11_t 4 s11_D4 s11_G5x3 = true := rfl
set_option maxHeartbeats 0 in theorem s11_C5x4 : K true s11_T s11_t 4 s11_D4 s11_G5x4 = true := rfl
set_option maxHeartbeats 0 in theorem s11_C5x5 : K true s11_T s11_t 4 s11_D4 s11_G5x5 = true := rfl
set_option maxHeartbeats 0 in theorem s11_C5x6 : K true s11_T s11_t 4 s11_D4 s11_G5x6 = true := rfl
set_option maxHeartbeats 0 in theorem s11_C5x7 : K true s11_T s11_t 4 s11_D4 s11_G5x7 = true := rfl
set_option maxHeartbeats 0 in theorem s11_C5x8 : K true s11_T s11_t 4 s11_D4 s11_G5x8 = true := rfl
set_option maxHeartbeats 0 in theorem s11_C5x9 : K true s11_T s11_t 4 s11_D4 s11_G5x9 = true := rfl
set_option maxHeartbeats 0 in theorem s11_C5x10 : K true s11_T s11_t 4 s11_D4 s11_G5x10 = true := rfl
set_option maxHeartbeats 0 in theorem s11_C5x11 : K true s11_T s11_t 4 s11_D4 s11_G5x11 = true := rfl
set_option maxHeartbeats 0 in theorem s11_C5x12 : K true s11_T s11_t 4 s11_D4 s11_G5x12 = true := rfl
set_option maxHeartbeats 0 in theorem s11_C5x13 : K true s11_T s11_t 4 s11_D4 s11_G5x13 = true := rfl
set_option maxHeartbeats 0 in theorem s11_C5x14 : K true s11_T s11_t 4 s11_D4 s11_G5x14 = true := rfl
set_option maxHeartbeats 0 in theorem s11_C5x15 : K true s11_T s11_t 4 s11_D4 s11_G5x15 = true := rfl
set_option maxHeartbeats 0 in theorem s11_C5x16 : K true s11_T s11_t 4 s11_D4 s11_G5x16 = true := rfl
set_option maxHeartbeats 0 in theorem s11_C5x17 : K true s11_T s11_t 4 s11_D4 s11_G5x17 = true := rfl
set_option maxHeartbeats 0 in theorem s11_C5x18 : K true s11_T s11_t 4 s11_D4 s11_G5x18 = true := rfl
set_option maxHeartbeats 0 in theorem s11_C5x19 : K true s11_T s11_t 4 s11_D4 s11_G5x19 = true := rfl
set_option maxHeartbeats 0 in theorem s11_C5x20 : K true s11_T s11_t 4 s11_D4 s11_G5x20 = true := rfl
set_option maxHeartbeats 0 in theorem s11_C5x21 : K true s11_T s11_t 4 s11_D4 s11_G5x21 = true := rfl
set_option maxHeartbeats 0 in theorem s11_C5x22 : K true s11_T s11_t 4 s11_D4 s11_G5x22 = true := rfl
set_option maxHeartbeats 0 in theorem s11_C5x23 : K true s11_T s11_t 4 s11_D4 s11_G5x23 = true := rfl
set_option maxHeartbeats 0 in theorem s11_C5x24 : K true s11_T s11_t 4 s11_D4 s11_G5x24 = true := rfl
set_option maxHeartbeats 0 in theorem s11_C5x25 : K true s11_T s11_t 4 s11_D4 s11_G5x25 = true := rfl
set_option maxHeartbeats 0 in theorem s11_C5x26 : K true s11_T s11_t 4 s11_D4 s11_G5x26 = true := rfl
set_option maxHeartbeats 0 in theorem s11_C5x27 : K true s11_T s11_t 4 s11_D4 s11_G5x27 = true := rfl
set_option maxHeartbeats 0 in theorem s11_C5x28 : K true s11_T s11_t 4 s11_D4 s11_G5x28 = true := rfl
set_option maxHeartbeats 0 in theorem s11_C5x29 : K true s11_T s11_t 4 s11_D4 s11_G5x29 = true := rfl
set_option maxHeartbeats 0 in theorem s11_C5x30 : K true s11_T s11_t 4 s11_D4 s11_G5x30 = true := rfl
set_option maxHeartbeats 0 in theorem s11_C5x31 : K true s11_T s11_t 4 s11_D4 s11_G5x31 = true := rfl
set_option maxHeartbeats 0 in theorem s11_C5x32 : K true s11_T s11_t 4 s11_D4 s11_G5x32 = true := rfl
set_option maxHeartbeats 0 in theorem s11_C5x33 : K true s11_T s11_t 4 s11_D4 s11_G5x33 = true := rfl
set_option maxHeartbeats 0 in theorem s11_C5x34 : K true s11_T s11_t 4 s11_D4 s11_G5x34 = true := rfl
set_option maxHeartbeats 0 in theorem s11_C5x35 : K true s11_T s11_t 4 s11_D4 s11_G5x35 = true := rfl
set_option maxHeartbeats 0 in theorem s11_C5x36 : K true s11_T s11_t 4 s11_D4 s11_G5x36 = true := rfl
set_option maxHeartbeats 0 in theorem s11_C5x37 : K true s11_T s11_t 4 s11_D4 s11_G5x37 = true := rfl
set_option maxHeartbeats 0 in theorem s11_C5x38 : K true s11_T s11_t 4 s11_D4 s11_G5x38 = true := rfl
set_option maxHeartbeats 0 in theorem s11_C5x39 : K true s11_T s11_t 4 s11_D4 s11_G5x39 = true := rfl
set_option maxHeartbeats 0 in theorem s11_C5x40 : K true s11_T s11_t 4 s11_D4 s11_G5x40 = true := rfl
set_option maxHeartbeats 0 in theorem s11_C5x41 : K true s11_T s11_t 4 s11_D4 s11_G5x41 = true := rfl
set_option maxHeartbeats 0 in theorem s11_C5x42 : K true s11_T s11_t 4 s11_D4 s11_G5x42 = true := rfl
set_option maxHeartbeats 0 in theorem s11_C5x43 : K true s11_T s11_t 4 s11_D4 s11_G5x43 = true := rfl
set_option maxHeartbeats 0 in theorem s11_C5x44 : K true s11_T s11_t 4 s11_D4 s11_G5x44 = true := rfl
set_option maxHeartbeats 0 in theorem s11_C5x45 : K true s11_T s11_t 4 s11_D4 s11_G5x45 = true := rfl
theorem s11_I5 : LevelNT true s11_T 5 s11_D5 := (LN (LN (LN (LN (LN (LL s11_B s11_W s11_I4 s11_C5x0) (LN (LL s11_B s11_W s11_I4 s11_C5x1) (LL s11_B s11_W s11_I4 s11_C5x2))) (LN (LN (LL s11_B s11_W s11_I4 s11_C5x3) (LL s11_B s11_W s11_I4 s11_C5x4)) (LL s11_B s11_W s11_I4 s11_C5x5))) (LN (LN (LL s11_B s11_W s11_I4 s11_C5x6) (LN (LL s11_B s11_W s11_I4 s11_C5x7) (LL s11_B s11_W s11_I4 s11_C5x8))) (LN (LN (LL s11_B s11_W s11_I4 s11_C5x9) (LL s11_B s11_W s11_I4 s11_C5x10)) (LN (LL s11_B s11_W s11_I4 s11_C5x11) (LL s11_B s11_W s11_I4 s11_C5x12))))) (LN (LN (LN (LN (LL s11_B s11_W s11_I4 s11_C5x13) (LL s11_B s11_W s11_I4 s11_C5x14)) (LN (LL s11_B s11_W s11_I4 s11_C5x15) (LL s11_B s11_W s11_I4 s11_C5x16))) (LN (LL s11_B s11_W s11_I4 s11_C5x17) (LN (LL s11_B s11_W s11_I4 s11_C5x18) (LL s11_B s11_W s11_I4 s11_C5x19)))) (LN (LN (LL s11_B s11_W s11_I4 s11_C5x20) (LN (LL s11_B s11_W s11_I4 s11_C5x21) (LL s11_B s11_W s11_I4 s11_C5x22))) (LN (LL s11_B s11_W s11_I4 s11_C5x23) (LL s11_B s11_W s11_I4 s11_C5x24))))) (LN (LN (LN (LN (LL s11_B s11_W s11_I4 s11_C5x25) (LL s11_B s11_W s11_I4 s11_C5x26)) (LN (LN (LL s11_B s11_W s11_I4 s11_C5x27) (LL s11_B s11_W s11_I4 s11_C5x28)) (LN (LL s11_B s11_W s11_I4 s11_C5x29) (LL s11_B s11_W s11_I4 s11_C5x30)))) (LN (LN (LL s11_B s11_W s11_I4 s11_C5x31) (LL s11_B s11_W s11_I4 s11_C5x32)) (LN (LL s11_B s11_W s11_I4 s11_C5x33) (LN (LL s11_B s11_W s11_I4 s11_C5x34) (LL s11_B s11_W s11_I4 s11_C5x35))))) (LN (LN (LN (LL s11_B s11_W s11_I4 s11_C5x36) (LL s11_B s11_W s11_I4 s11_C5x37)) (LN (LL s11_B s11_W s11_I4 s11_C5x38) (LN (LL s11_B s11_W s11_I4 s11_C5x39) (LL s11_B s11_W s11_I4 s11_C5x40)))) (LN (LN (LL s11_B s11_W s11_I4 s11_C5x41) (LL s11_B s11_W s11_I4 s11_C5x42)) (LN (LN (LL s11_B s11_W s11_I4 s11_C5x43) (LL s11_B s11_W s11_I4 s11_C5x44)) (LL s11_B s11_W s11_I4 s11_C5x45))))))
noncomputable def s11_G6x0:=[([w34,w1,w2,w0,w26,w4,w3],[1,18,11,2,3,5,7,19,15,58,12,4,32,6,9,8,14,57,129,59,0]),([w8,w1,w2,w0,w72,w4,w3],[3,2,1,4,10,22,11,6,57,13,29,193,66,98,83,0]),([w8,w1,w2,w0,w26,w4,w3],[1,3,10,20,7,2,22,19,6,11,5,13,35,9,14,129,85,83,0]),([w8,w11,w1,w2,w0,w4],[1,3,2,4,7,10,22,6,8,25,16,83,57,58,13,5,14,59,108,104,0]),([w34,w1,w2,w0,w135,w4,w3],[8,2,1,18,16,3,57,58,17,4,32,11,61,172,132,0]),([w24,w2,w0,w4,w3],[62,12,4,3,7,11,58,1,17,2,8,5,102,127,0]),([w8,w1,w2,w0,w4,w20,w3],[3,2,10,1,15,11,60,57,5,6,88,58,106,74,0]),([w54,w1,w2,w0,w4,w20,w3],[2,4,1,3,22,10,5,15,11,58,37,6,9,59,57,97,96,0]),([w8,w1,w6,w0,w4,w3],[57,10,2,4,1,3,11,12,5,6,22,9,7,23,31,29,109,66,107,0])]
noncomputable def s11_G6x1:=[([w11,w1,w2,w0,w36,w4,w3],[1,2,5,4,6,7,16,10,57,61,9,11,45,12,3,27,24,0]),([w158,w1,w2,w0,w4,w3],[58,7,1,11,2,12,9,57,23,16,130,17,4,62,61,59,0]),([w17,w1,w2,w0,w20,w3],[1,3,2,4,5,11,13,9,21,10,18,15,59,12,7,8,178,57,105,0]),([w1,w6,w2,w0,w4,w27],[57,2,10,3,7,1,60,13,8,11,23,6,5,58,0]),([w1,w192,w2,w0,w4,w3],[58,1,7,11,4,3,2,9,57,23,59]),([w61,w1,w2,w0,w4,w3,w29],[1,2,5,6,4,16,13,12,7,58,27,3,8,63,59]),([w1,w127,w2,w0,w4,w3],[58,7,1,11,3,2,57,9,23,16,17,61,63,74,0]),([w110,w1,w2,w0,w4,w3],[57,13,2,10,4,3,1,59,54,11,9,22,7,94,62,60,0])]
noncomputable def s11_G6x2:=[([w1,w42,w2,w0,w20,w3],[57,58,18,11,23,7,9,3,10,1,2,5,8,15,60,59,0]),([w28,w1,w2,w0,w20,w3],[57,2,13,15,11,60,10,7,9,18,1,59,58,0]),([w1,w2,w0,w4,w22],[110,3,17,59,13,1,10,14,58,4,6,57,5,78,62,63,0]),([w1,w6,w2,w0,w14,w3],[57,2,10,3,4,11,5,71,9,7,1,21,8,31,15,59,0]),([w60,w1,w2,w0,w4,w3,w27],[1,2,3,4,22,8,6,13,60,31,5,7,59,0]),([w59,w1,w2,w0,w4,w3],[58,1,7,17,8,12,2,13,3,20,10,4,9,11,62,64,68,85,76,0]),([w12,w2,w0,w4,w3,w5],[5,3,4,1,2,6,9,25,16,12,92,82,14,7,65,70,0]),([w11,w1,w2,w0,w4,w3,w5],[1,5,3,2,4,6,59,79,77,0]),([w1,w2,w129,w0,w4,w3],[58,11,9,1,3,18,4,2,5,59,23,15,12,96,62,57,0]),([w1,w128,w2,w0,w4,w3],[57,2,13,4,3,1,9,7,12,59,11,5,60,93,62,0])]
noncomputable def s11_G6x3:=[([w19,w1,w2,w0,w4,w58,w3],[19,15,2,13,5,8,4,9,58,22,29,67,0]),([w11,w1,w2,w0,w4,w15,w3],[1,5,17,2,3,8,59,68,27,7,58,79,0]),([w55,w1,w2,w0,w4,w3],[2,1,6,4,3,9,39,5,11,58,23,12,57,62,64,59,63,0]),([w11,w1,w2,w0,w4,w3,w29],[1,2,5,6,4,10,12,7,16,9,13,27,3,34,8,85,58]),([w17,w23,w1,w2,w0,w4,w3],[2,6,1,5,3,9,17,19,13,76,7,4,11,53,34,68,0]),([w10,w1,w2,w0,w4,w3],[58,9,1,8,12,6,2,39,13,68,3,5,62,64]),([w156,w1,w2,w0,w4,w3],[9,1,2,5,3,4,7,8,6,13,60,61,17,15,62,64,57,59,0]),([w28,w23,w1,w2,w0,w4,w3],[2,19,13,22,9,5,58,57,6,4,1,7,63,0]),([w1,w2,w130,w0,w4,w3],[58,11,1,33,18,2,22,4,59,12,23,10,8,62,64,57,106,0]),([w1,w2,w131,w0,w4,w3],[58,1,7,3,4,2,9,17,8,13,49,22,31,63,57,62,64,61,59,0])]
noncomputable def s11_G6x4:=[([w23,w1,w42,w2,w0,w4,w3],[19,17,9,40,16,6,7,58,57,4,1,5,63,0]),([w19,w1,w6,w2,w0,w4],[57,2,10,15,60,23,13,8,7,11,1,31,14,29,58,64,0]),([w16,w2,w0,w4,w15,w3],[58,11,1,12,2,17,3,10,20,8,13,142,33,111,0]),([w23,w1,w2,w207,w0,w4,w3],[19,17,5,2,13,3,16,9,1,61,4,11,41,68])]
noncomputable def s11_G6x5:=[([w34,w1,w2,w36,w4,w3],[1,18,9,11,8,2,20,5,6,15,3,61,13,63,4,134,0]),([w40,w2,w0,w4,w3],[138,10,2,11,5,62,17,9,3,8,1,15,57,58,0]),([w21,w2,w0,w4,w3],[62,4,6,9,3,10,8,57,2,5,1,16,11,65,0]),([w1,w2,w0,w4,w3,w5,w77],[1,4,2,12,6,3,14,9,8,10,13,72,58,119,68,57,0]),([w11,w1,w2,w0,w3,w5],[1,5,3,2,4,6,7,10,9,8,59,25,12,16,133,0]),([w1,w2,w0,w4,w3,w27,w5],[1,3,2,4,6,9,8,58,21,31,5,30,7,13,59,87,81,104,57,0]),([w8,w1,w2,w33,w4,w3],[57,10,2,1,3,4,11,22,9,74,5,6,29,58,63,0]),([w11,w19,w1,w2,w0,w4,w3],[1,3,2,4,5,7,19,15,8,60,9,13,6,10,29,34,59,57,108,0]),([w8,w1,w2,w0,w4,w27],[57,10,2,3,7,1,60,13,8,11,31,23,29,58,64,0]),([w13,w1,w0,w4,w3,w5],[2,4,1,3,5,9,8,12,72,67,16,59,14,10,69,73,58,0]),([w11,w1,w2,w45,w0,w4,w3],[1,2,3,4,6,10,8,7,13,5,24,60,57,59,83,0])]
noncomputable def s11_G6x6:=[([w1,w6,w2,w0,w4,w20,w3],[2,3,1,4,10,11,15,58,57,22,95,59,0]),([w30,w1,w6,w2,w0,w3],[57,2,10,3,4,1,5,9,120,66,6,13,31,71,0]),([w1,w2,w0,w4,w52,w3],[1,2,5,3,4,11,6,16,18,10,57,12,23,59,96,62,61,60,0]),([w1,w2,w0,w15,w3,w5],[1,5,3,9,8,2,17,20,68,147,58,59,26,14,57,0]),([w1,w2,w0,w4,w73,w3],[1,2,5,3,11,15,6,8,18,58,12,38,23,20,57,62,64,0]),([w1,w2,w0,w4,w44,w3],[1,2,5,3,4,7,11,22,10,58,12,23,57,66,71,14,62,59,0]),([w1,w2,w0,w4,w14,w3],[1,5,3,8,15,2,11,12,71,57,4,66,22,16,21,69,61,97,62,60,0]),([w1,w6,w2,w0,w26,w4,w3],[1,3,2,4,7,5,19,11,20,6,59,13,10,36,9,14,57,97,108,0]),([w47,w11,w1,w2,w0,w4,w3],[1,3,15,2,5,22,7,6,13,10,8,24,57,79,60,0])]
noncomputable def s11_G6x7:=[([w1,w42,w6,w0,w4,w3],[57,2,4,1,12,3,7,9,6,11,5,23,66,17,10,31,21,13,69,67,0]),([w11,w1,w6,w2,w0,w4],[1,2,3,4,11,7,8,5,10,12,23,59,25,16,58,36,14,6,66,84,83,0]),([w1,w9,w0,w4,w3],[69,3,5,7,11,4,16,57,2,66,1,9,63,59,0])]
noncomputable def s11_G6x8:=[([w17,w34,w1,w2,w0,w4,w3],[2,1,9,11,3,5,6,15,59,7,8,12,4,32,24,61,128,0]),([w54,w1,w2,w0,w4,w3],[2,1,6,4,3,9,5,10,11,58,18,23,12,57,98,62,59,0]),([w67,w1,w2,w0,w4,w3],[57,2,3,8,4,1,23,12,7,9,6,98,13,5,62,69,63,93,0]),([w19,w1,w0,w4,w3,w27],[58,19,9,7,3,4,1,8,13,6,22,2,5,107,31,109,67]),([w8,w1,w2,w0,w4,w5],[1,3,8,17,14,11,2,4,104,16,22,59,6,58,5,35,7,84,83,0]),([w23,w1,w2,w0,w4,w57,w3],[19,17,2,5,13,3,16,9,58,20,8,6,41,59,63]),([w23,w1,w2,w0,w26,w4,w3],[1,5,17,2,7,19,3,22,13,4,59,11,10,53,9,16,42,63,61,0]),([w10,w1,w2,w4,w3,w5],[2,5,1,3,4,6,9,16,75,12,8,76,68,14,10,58,0]),([w147,w1,w2,w0,w4,w3],[58,7,1,11,2,12,9,57,23,8,132,17,4,62,61,0]),([w142,w1,w2,w0,w4,w3],[58,18,1,11,9,2,3,4,57,23,16,12,74,8,62,59,81,0]),([w90,w1,w2,w0,w4,w3],[57,2,10,4,3,8,1,23,12,7,22,9,6,71,13,62,94,66]),([w8,w1,w2,w43,w4,w3],[57,10,2,1,3,4,11,22,9,192,12,27,6,29,74,81,0])]
noncomputable def s11_G6x9:=[([w78,w1,w2,w0,w4,w3],[57,10,2,6,4,1,5,11,9,33,7,23,74,3,20,41,62,61,59,0]),([w93,w1,w2,w0,w4,w3],[58,1,18,8,5,23,12,2,33,6,10,106,62,64,60,0]),([w162,w1,w2,w0,w4,w3],[58,9,8,1,17,44,2,7,13,81,62,64,60,59,0]),([w1,w2,w0,w4,w15,w3,w5],[1,12,2,17,3,8,59,20,58,63,9,10,82,111,0]),([w1,w2,w0,w4,w3,w5,w89],[1,12,2,6,4,3,14,9,8,10,13,58,68,75,156,0]),([w24,w2,w0,w4,w20,w3],[58,11,1,3,18,2,5,4,8,10,13,15,12,37,22,7,88,102,0]),([w8,w1,w2,w0,w4,w29],[57,10,2,58,7,1,13,16,15,11,4,5,23,6,29,3,63,0]),([w23,w1,w2,w4,w3,w29],[58,19,9,7,5,1,16,13,6,4,3,33,2,63,20,12,90,76])]
noncomputable def s11_G6x10:=[([w28,w1,w2,w0,w4,w20,w3],[2,3,13,4,1,11,15,8,59,91,0]),([w28,w18,w1,w2,w0,w3],[57,2,13,58,1,9,7,12,5,10,11,18,39,3,63,59,0]),([w7,w1,w6,w0,w4,w3],[1,2,3,4,10,11,66,5,17,6,12,18,23,58,22,28,57,0]),([w1,w6,w2,w0,w4,w14,w3],[2,3,1,4,5,11,57,22,8,31,15,95,59,84,60,0]),([w30,w1,w2,w0,w3],[120,3,7,4,59,5,13,57,2,6,9,12,1,60,61,0]),([w8,w19,w1,w2,w0,w4],[57,10,2,15,60,13,8,23,7,11,1,5,6,14,58,0]),([w1,w2,w0,w4,w57,w3],[1,2,5,3,8,6,13,9,20,58,12,150,76,57,51,75,63,0]),([w28,w7,w1,w2,w0,w3],[57,2,13,3,1,60,10,9,7,18,11,5,58,59,0]),([w1,w2,w0,w4,w53,w15,w3],[1,12,2,6,3,10,11,17,58,100,48,7,158,101,0]),([w1,w2,w0,w4,w3,w29,w5],[1,12,2,6,4,9,16,58,20,27,3,63,42,7,8,13,116,59,0]),([w1,w2,w0,w4,w107,w3],[58,1,7,11,3,4,2,22,59,23,54,10,14,97,62,57,0])]
noncomputable def s11_G6x11:=[([w34,w1,w2,w0,w4,w73,w3],[8,2,1,11,3,18,57,58,12,20,32,61,132,59,0]),([w1,w2,w33,w4,w3],[74,5,7,3,16,4,58,17,11,1,57,2,9,0]),([w8,w17,w1,w2,w0,w4,w3],[1,3,2,4,9,6,11,59,5,13,7,21,35,24,57,96,128,100,104,0]),([w11,w1,w2,w0,w85,w4,w3],[1,2,5,6,4,10,16,77,12,13,3,24,58,0]),([w34,w40,w2,w0,w4,w3],[58,18,8,1,23,9,57,2,17,3,32,134,61,0]),([w1,w2,w32,w0,w4],[131,5,3,7,4,59,58,1,6,2,12,57,14,125,0]),([w8,w21,w2,w0,w4,w3],[57,10,2,3,1,4,9,17,11,23,74,5,8,22,29,0]),([w8,w1,w2,w0,w4,w52,w3],[3,2,1,4,10,22,11,6,57,5,8,29,98,59,60,83,0])]
noncomputable def s11_G6x12:=[([w11,w1,w2,w0,w4,w3,w27],[1,2,3,4,22,6,7,8,10,9,13,31,5,34,83,0]),([w1,w196,w2,w0,w4,w3],[58,7,1,11,3,2,20,9,57,23,8,61]),([w1,w197,w2,w0,w4,w3],[58,7,1,11,4,3,2,9,57,23,16,61]),([w1,w63,w2,w0,w4,w3],[57,10,2,8,4,3,1,23,6,7,20,9,17,5,98,62,59,60,0]),([w1,w2,w0,w36,w4,w3,w5],[1,2,5,4,16,9,6,57,45,12,60,3,20,27,14,7,11,139,61,59,0]),([w1,w2,w0,w14,w3],[71,3,7,8,21,4,57,2,5,15,11,16,9,1,60,61,59,0]),([w1,w6,w2,w0,w4,w5],[1,3,2,4,5,14,11,8,12,84,16,66,58,6,13,28,7,104,59,108,0]),([w17,w1,w6,w2,w0,w4,w3],[2,1,3,4,5,9,11,66,7,6,13,36,24,84,0]),([w1,w9,w2,w0,w4,w3],[57,2,8,4,3,1,7,9,69,11,5,59,37,71,60,66,0])]
noncomputable def s11_G6x13:=[([w1,w6,w2,w0,w4,w29],[57,2,10,58,7,1,13,16,12,5,11,23,6,8,3,63,0]),([w19,w1,w2,w0,w4,w3,w5],[1,3,15,5,9,19,2,8,6,12,29,30,7,13,58,59,84,86,89,0]),([w13,w1,w2,w0,w4,w3,w5],[2,4,1,3,9,8,5,14,10,13,59,58,84,57,72,0]),([w1,w2,w0,w4,w44,w20,w3],[1,4,2,3,12,10,22,15,11,60,37,7,97,66,59,96,0]),([w7,w1,w6,w2,w0,w4,w3],[1,2,3,4,10,11,60,5,57,6,59,0]),([w8,w7,w1,w2,w0,w4,w3],[3,1,2,10,11,57,60,22,95,58,135,0]),([w30,w1,w6,w2,w0,w4,w3],[2,1,3,4,5,11,57,6,13,31,66,71,84,0]),([w23,w1,w2,w36,w4,w3],[19,9,61,5,6,13,4,16,3,2,10,1,57,90,20,41,63,74,76,0]),([w18,w1,w6,w2,w0,w4,w3],[1,2,12,11,10,5,58,57,3,6,63,59,0]),([w23,w1,w6,w2,w0,w4,w3],[19,9,2,5,58,57,1,12,7,63,4,6,0]),([w8,w18,w1,w2,w0,w4,w3],[1,2,10,22,11,6,58,57,5,3,63,137,0]),([w8,w23,w1,w2,w0,w4,w3],[10,19,9,2,17,6,1,58,57,81,5,4,90,0])]
noncomputable def s11_G6x14:=[([w8,w1,w2,w0,w4,w15,w3],[2,10,3,1,6,11,17,58,57,5,4,111,63,74,0]),([w7,w19,w1,w0,w4,w3],[58,19,3,67,8,5,1,6,17,4,10,13,12,7,29,46,11,18,72,95,0])]
noncomputable def s11_G6x15:=[([w1,w2,w0,w4,w3,w242],[1,2,7,10,8,5,33,13,6,20,60,9,61,12,3,57,62,64,81,59,0]),([w1,w2,w0,w4,w20,w3,w5],[1,3,2,12,15,8,59,58,5,22,9,10,82,88,106,71,57,0]),([w17,w1,w2,w0,w15,w3],[1,5,17,2,3,20,11,13,9,10,59,12,157,7,8,57,85,68,0]),([w18,w1,w2,w0,w3,w5],[1,12,2,8,4,6,10,9,16,33,162,59,68,3,7,26,57,0]),([w19,w1,w42,w2,w0,w4,w3],[19,15,20,40,8,9,7,57,58,6,1,5,0]),([w1,w42,w2,w0,w15,w3],[57,40,8,58,23,7,9,3,20,10,1,39,5,18,6,17,59,0]),([w28,w1,w2,w0,w15,w3],[57,2,13,58,11,7,9,12,10,1,5,39,63,43,59,0]),([w7,w1,w2,w0,w3,w5],[1,3,2,4,17,8,18,9,10,6,59,25,16,5,7,28,186,57,105,0]),([w8,w19,w1,w2,w0,w4,w3],[3,10,19,9,2,15,1,60,5,6,57,86,58,89,0]),([w8,w1,w2,w0,w4,w3,w29],[10,2,1,9,15,6,57,7,58,5,4,3,63,116,0]),([w19,w1,w194,w2,w0,w4,w3],[19,15,3,5,1,9,8,67,60,6,11,29,86])]
noncomputable def s11_G6x16:=[([w34,w1,w2,w0,w4,w3,w5],[1,9,16,2,3,5,8,6,57,12,4,32,15,14,7,11,58,82,59,134,0]),([w1,w2,w0,w4,w3,w77],[58,1,9,3,2,4,18,5,8,13,6,87,11,62,72,63,96,0]),([w1,w2,w0,w4,w3,w46],[1,2,5,3,4,7,6,9,13,57,12,93,60,61,59,87,0]),([w17,w1,w2,w0,w4,w3,w27],[2,1,4,3,6,9,13,60,7,8,21,36,5,34,11,59,93,0]),([w8,w1,w2,w0,w4,w3,w5],[1,3,9,2,4,6,57,5,8,21,29,14,7,11,59,82,68,60,74,0]),([w1,w2,w0,w26,w4,w3,w29],[1,12,2,22,7,10,4,19,13,5,52,3,9,16,42,11,77,58]),([w1,w2,w0,w223,w4,w3,w29],[1,12,2,6,7,4,13,16,58,19,5,27,11,77,76]),([w67,w1,w2,w0,w4,w3,w5],[1,3,2,5,4,6,14,9,8,7,11,69,57,68,60,126,0]),([w1,w2,w0,w4,w3,w76],[1,2,5,3,4,7,17,9,8,10,57,44,25,61,62,64,60,59,0]),([w1,w42,w2,w0,w4,w3,w27],[40,3,1,20,7,8,13,58,57,2,22,67,0]),([w28,w1,w2,w0,w4,w3,w46],[2,1,3,4,13,5,9,22,7,57,6,43,94,0]),([w28,w1,w2,w0,w4,w3,w27],[2,1,3,4,13,9,7,57,6,58,5,0])]
noncomputable def s11_G6x17:=[([w11,w34,w1,w2,w0,w4,w3],[1,2,18,16,3,5,6,15,7,8,9,11,12,4,32,24,61,79,0]),([w11,w1,w2,w0,w4,w20,w3],[1,3,2,4,5,8,59,15,60,22,7,105,57,98,79,0]),([w11,w1,w6,w2,w0,w4,w3],[1,2,4,3,5,7,57,9,11,6,8,10,31,24,59,60,0]),([w1,w9,w0,w4,w3,w5],[1,3,2,4,5,9,8,12,69,66,16,14,7,59,72,57,0]),([w13,w1,w0,w4,w3],[72,5,3,4,10,8,9,58,1,67,2,73,59,0]),([w17,w11,w1,w2,w0,w3],[1,2,5,3,4,6,10,7,9,24,34,12,59,8,80,133,0]),([w11,w1,w63,w2,w0,w4,w3],[1,4,2,3,6,10,8,7,40,20,9,11,5,24,60,57,59,83,0])]
noncomputable def s11_G6x18:=[([w12,w2,w0,w4,w3],[62,12,4,9,3,6,26,11,16,2,1,65,92,82,0]),([w1,w2,w0,w208,w4,w3],[58,11,9,1,5,39,17,2,100,23,12,59,62,64]),([w1,w2,w0,w85,w4,w3],[58,1,7,8,5,2,12,13,77,6,10,3,62,64,0]),([w59,w11,w1,w2,w0,w4,w3],[1,5,17,2,3,10,8,4,77,13,27,24,79,61,0]),([w1,w2,w0,w4,w108,w3],[1,11,2,5,3,4,8,18,6,61,10,23,57,17,15,62,64,60,0]),([w1,w6,w2,w0,w4,w15,w3],[2,1,12,11,10,58,57,5,6,4,63,95,59,0]),([w16,w2,w0,w4,w3],[62,12,20,10,6,11,58,1,3,7,2,8,103,65,0]),([w1,w2,w0,w64,w4,w3],[1,2,5,3,7,15,6,9,8,89,10,25,57,62,64,59,60,0]),([w1,w2,w0,w219,w4,w3],[57,10,2,58,1,11,17,9,7,23,61,59]),([w28,w11,w1,w2,w0,w4,w3],[1,2,3,4,8,5,59,57,10,9,22,87,60,0]),([w1,w2,w0,w220,w4,w3],[57,2,10,16,12,1,61,23,7,9,58,3]),([w1,w6,w2,w0,w4,w3,w29],[2,1,7,12,5,9,58,57,6,89,3,0])]
noncomputable def s11_G6x19:=[([w1,w2,w32,w0,w4,w3],[1,2,5,3,4,10,6,59,7,131,58,12,57,9,125,0]),([w1,w2,w0,w105,w4,w3],[57,2,10,12,4,3,1,11,6,9,7,23,5,59,61,64,62,0]),([w1,w2,w0,w4,w74,w3],[1,5,3,7,15,2,22,9,13,10,19,57,94,4,67,60,61,86,0]),([w1,w2,w0,w86,w4,w3],[58,11,1,5,2,17,10,3,59,179,47,8,62,63,0]),([w1,w6,w2,w0,w4,w3,w5],[1,3,2,4,9,5,6,8,31,14,7,11,57,95,59,0]),([w1,w2,w0,w214,w4,w3],[58,1,7,8,5,2,12,13,9,33,6,89,62,64,60,59,0]),([w1,w2,w0,w4,w58,w3],[1,2,5,3,4,13,8,9,22,58,86,67,57,46,72,94,0]),([w61,w1,w2,w0,w4,w3],[1,2,5,3,4,8,6,13,7,38,61,12,57,62,64,60,59,63,0]),([w1,w9,w2,w0,w4,w3,w5],[1,3,2,4,9,8,5,14,7,11,59,57,69,84,60,0]),([w175,w1,w2,w0,w4,w3],[1,2,5,3,4,9,6,10,8,59,57,25,12,16,7,62,64,60,61]),([w28,w1,w2,w0,w4,w74,w3],[2,3,4,1,13,5,9,22,7,19,15,57,10,43,67,93]),([w1,w2,w0,w84,w4,w3],[1,2,5,3,4,10,6,8,7,59,12,25,57,61,9,62,64,60,0])]
noncomputable def s11_G6x20:=[([w17,w1,w2,w0,w36,w4,w3],[2,1,5,4,6,11,9,13,57,61,7,8,45,12,3,20,24,59,0]),([w47,w1,w2,w0,w4,w3],[58,1,7,15,2,3,5,8,13,22,10,86,6,11,12,62,97,67,0]),([w35,w1,w2,w0,w4,w3],[58,1,11,3,4,2,18,17,8,10,23,49,43,59,63,62,64,61,0]),([w80,w1,w2,w0,w4,w3],[58,9,1,15,2,7,12,8,20,13,152,29,89,57,62,61,59,0]),([w1,w2,w0,w210,w4,w3],[57,2,10,58,1,11,12,9,7,23,8,61,3]),([w60,w1,w2,w0,w4,w3],[1,2,5,3,4,8,6,13,7,58,87,12,57,59,93,0]),([w1,w2,w0,w33,w4,w3],[57,2,10,16,17,1,61,23,7,9,58,3]),([w1,w2,w0,w36,w26,w4,w3],[1,2,5,4,7,11,10,13,19,57,45,12,60,3,9,8,14,61])]
noncomputable def s11_G6x21:=[([w19,w1,w2,w0,w26,w4,w3],[1,3,15,5,19,7,20,2,13,6,59,11,10,35,9,8,30,60,94,0]),([w153,w1,w2,w0,w4,w3],[57,13,2,4,3,1,12,8,6,7,9,5,61,62,64,0]),([w19,w1,w42,w0,w4,w3],[1,15,67,3,8,19,9,12,17,6,7,5,13,58,22,57,0]),([w28,w19,w1,w2,w0,w4,w3],[2,3,4,19,13,9,7,57,58,22,15,1,67,0]),([w8,w19,w1,w0,w4,w3],[1,3,7,15,9,5,19,12,6,22,35,29,10,2,60,57,67,107,0]),([w1,w2,w45,w0,w4,w3],[58,1,7,3,4,2,8,13,17,10,6,5,36,59,87,57,62,0]),([w23,w1,w6,w2,w0,w4],[58,57,2,23,1,5,13,16,11,7,10,12,63,31,4,14,6,0]),([w8,w23,w1,w2,w0,w4],[58,57,10,23,7,13,16,17,6,11,2,1,8,5,4,14,63,0]),([w1,w6,w2,w0,w4,w3,w27],[2,1,3,4,7,9,58,6,5,57,0]),([w17,w19,w1,w2,w0,w4,w3],[2,3,1,15,5,9,19,13,67,7,8,6,11,12,35,34,0]),([w13,w1,w2,w0,w4,w3],[58,9,1,3,4,2,8,10,72,67,5,35,59,57,86,0])]
noncomputable def s11_G6x22:=[([w28,w1,w2,w0,w4,w15,w3],[2,13,1,11,12,57,58,5,8,63,59,91,0]),([w18,w23,w1,w2,w4,w3],[58,19,12,76,16,3,1,4,33,10,13,6,63,41,51,5,39,75,90,0]),([w23,w1,w2,w0,w4,w3,w5],[1,5,17,2,9,3,19,16,4,8,100,41,42,7,58,59,90,0]),([w1,w2,w0,w4,w139,w3],[58,1,7,11,5,2,12,59,47,23,85,10,6,14,62,64,0]),([w10,w1,w2,w0,w4,w3,w5],[2,5,1,9,16,12,8,6,68,3,14,10,13,58,75,0])]
noncomputable def s11_G6x23:=[([w19,w1,w6,w2,w0,w4,w3],[19,15,9,2,4,7,1,58,57,109,107,0]),([w1,w2,w0,w26,w4,w3,w27],[1,3,2,4,6,22,7,19,13,20,10,36,5,9,8,30,11,0]),([w1,w2,w0,w221,w4,w3,w27],[1,3,2,20,7,6,13,22,8,19,58,31,11,67,87]),([w1,w2,w0,w4,w3,w89],[58,1,9,5,8,2,39,3,4,13,6,75,7,11,62,77,100,0]),([w17,w1,w2,w0,w4,w3,w29],[2,1,6,12,4,9,13,58,63,7,16,20,52,3,34,11,59,0]),([w11,w23,w1,w2,w0,w4,w3],[1,5,17,2,7,3,19,16,61,63,9,13,4,8,10,41,34,59,0]),([w1,w2,w25,w4,w3,w5],[1,5,2,3,4,6,9,8,122,68,101,14,7,57,75,77,0]),([w1,w42,w2,w0,w4,w3,w29],[40,1,7,6,16,15,13,58,57,2,5,4,3,63,0]),([w28,w1,w2,w0,w4,w3,w29],[2,1,13,12,9,5,7,57,58,6,3,63,0])]
noncomputable def s11_G6x24:=[([w34,w1,w2,w0,w4,w3,w76],[18,1,2,8,7,3,57,58,17,4,32,9,61,173,130,0]),([w1,w2,w0,w20,w3,w5],[1,3,5,9,18,8,2,4,21,105,15,59,16,37,57,58,14,71,0]),([w28,w1,w2,w0,w4,w3,w5],[1,3,2,4,8,5,59,57,22,7,105,60,86,91,0]),([w10,w1,w2,w4,w3],[75,5,3,8,10,9,76,1,58,12,6,2,60,59,68,0]),([w1,w2,w0,w4,w3,w66],[1,2,17,3,4,9,7,8,59,6,25,57,16,37,31,69,5,62,60,61,0]),([w1,w2,w0,w4,w3,w22],[1,17,3,10,9,2,4,59,110,58,6,57,29,5,78,62,72,63,0]),([w8,w1,w2,w0,w4,w3,w27],[3,10,2,1,9,7,60,57,109,58,81,107,0]),([w1,w2,w0,w4,w53,w3],[1,2,5,3,7,20,6,11,10,85,58,23,14,62,64,57,101,59,0]),([w55,w1,w2,w0,w4,w15,w3],[2,6,1,12,3,10,11,17,58,85,48,4,9,59,160,0]),([w1,w2,w0,w4,w3,w65],[1,5,33,10,9,2,6,8,68,161,59,4,41,57,60,62,75,0]),([w1,w2,w0,w26,w3,w5],[1,5,3,20,2,7,10,9,30,14,12,59,6,42,19,21,8,149,133,0])]
noncomputable def s11_G6x25:=[([w90,w11,w1,w2,w0,w4,w3],[1,2,3,4,5,7,8,6,9,11,10,22,24,60,57,0]),([w34,w1,w2,w0,w64,w4,w3],[18,1,2,9,3,8,57,58,12,32,61,130,81,0]),([w1,w6,w0,w4,w3,w27],[1,2,3,4,7,9,17,36,5,6,31,12,22,58,57,66,0]),([w8,w11,w1,w2,w0,w4,w3],[1,3,2,4,10,7,6,22,5,8,9,11,29,24,79,77,0])]
noncomputable def s11_D6:=(BN (BN (BN (BN (BN (BL s11_G6x0) (BN (BL s11_G6x1) (BL s11_G6x2))) (BN (BL s11_G6x3) (BL s11_G6x4))) (BN (BL s11_G6x5) (BL s11_G6x6))) (BN (BN (BN (BL s11_G6x7) (BL s11_G6x8)) (BN (BL s11_G6x9) (BL s11_G6x10))) (BN (BN (BL s11_G6x11) (BL s11_G6x12)) (BL s11_G6x13)))) (BN (BN (BN (BN (BL s11_G6x14) (BL s11_G6x15)) (BN (BL s11_G6x16) (BL s11_G6x17))) (BN (BL s11_G6x18) (BL s11_G6x19))) (BN (BN (BL s11_G6x20) (BL s11_G6x21)) (BN (BN (BL s11_G6x22) (BL s11_G6x23)) (BN (BL s11_G6x24) (BL s11_G6x25))))))
set_option maxHeartbeats 0 in theorem s11_C6x0 : K true s11_T s11_t 5 s11_D5 s11_G6x0 = true := rfl
set_option maxHeartbeats 0 in theorem s11_C6x1 : K true s11_T s11_t 5 s11_D5 s11_G6x1 = true := rfl
set_option maxHeartbeats 0 in theorem s11_C6x2 : K true s11_T s11_t 5 s11_D5 s11_G6x2 = true := rfl
set_option maxHeartbeats 0 in theorem s11_C6x3 : K true s11_T s11_t 5 s11_D5 s11_G6x3 = true := rfl
set_option maxHeartbeats 0 in theorem s11_C6x4 : K true s11_T s11_t 5 s11_D5 s11_G6x4 = true := rfl
set_option maxHeartbeats 0 in theorem s11_C6x5 : K true s11_T s11_t 5 s11_D5 s11_G6x5 = true := rfl
set_option maxHeartbeats 0 in theorem s11_C6x6 : K true s11_T s11_t 5 s11_D5 s11_G6x6 = true := rfl
set_option maxHeartbeats 0 in theorem s11_C6x7 : K true s11_T s11_t 5 s11_D5 s11_G6x7 = true := rfl
set_option maxHeartbeats 0 in theorem s11_C6x8 : K true s11_T s11_t 5 s11_D5 s11_G6x8 = true := rfl
set_option maxHeartbeats 0 in theorem s11_C6x9 : K true s11_T s11_t 5 s11_D5 s11_G6x9 = true := rfl
set_option maxHeartbeats 0 in theorem s11_C6x10 : K true s11_T s11_t 5 s11_D5 s11_G6x10 = true := rfl
set_option maxHeartbeats 0 in theorem s11_C6x11 : K true s11_T s11_t 5 s11_D5 s11_G6x11 = true := rfl
set_option maxHeartbeats 0 in theorem s11_C6x12 : K true s11_T s11_t 5 s11_D5 s11_G6x12 = true := rfl
set_option maxHeartbeats 0 in theorem s11_C6x13 : K true s11_T s11_t 5 s11_D5 s11_G6x13 = true := rfl
theorem s11_C6x14 : K true s11_T s11_t 5 s11_D5 s11_G6x14 = true := rfl
set_option maxHeartbeats 0 in theorem s11_C6x15 : K true s11_T s11_t 5 s11_D5 s11_G6x15 = true := rfl
set_option maxHeartbeats 0 in theorem s11_C6x16 : K true s11_T s11_t 5 s11_D5 s11_G6x16 = true := rfl
set_option maxHeartbeats 0 in theorem s11_C6x17 : K true s11_T s11_t 5 s11_D5 s11_G6x17 = true := rfl
set_option maxHeartbeats 0 in theorem s11_C6x18 : K true s11_T s11_t 5 s11_D5 s11_G6x18 = true := rfl
set_option maxHeartbeats 0 in theorem s11_C6x19 : K true s11_T s11_t 5 s11_D5 s11_G6x19 = true := rfl
set_option maxHeartbeats 0 in theorem s11_C6x20 : K true s11_T s11_t 5 s11_D5 s11_G6x20 = true := rfl
set_option maxHeartbeats 0 in theorem s11_C6x21 : K true s11_T s11_t 5 s11_D5 s11_G6x21 = true := rfl
set_option maxHeartbeats 0 in theorem s11_C6x22 : K true s11_T s11_t 5 s11_D5 s11_G6x22 = true := rfl
set_option maxHeartbeats 0 in theorem s11_C6x23 : K true s11_T s11_t 5 s11_D5 s11_G6x23 = true := rfl
set_option maxHeartbeats 0 in theorem s11_C6x24 : K true s11_T s11_t 5 s11_D5 s11_G6x24 = true := rfl
set_option maxHeartbeats 0 in theorem s11_C6x25 : K true s11_T s11_t 5 s11_D5 s11_G6x25 = true := rfl
theorem s11_I6 : LevelNT true s11_T 6 s11_D6 := (LN (LN (LN (LN (LN (LL s11_B s11_W s11_I5 s11_C6x0) (LN (LL s11_B s11_W s11_I5 s11_C6x1) (LL s11_B s11_W s11_I5 s11_C6x2))) (LN (LL s11_B s11_W s11_I5 s11_C6x3) (LL s11_B s11_W s11_I5 s11_C6x4))) (LN (LL s11_B s11_W s11_I5 s11_C6x5) (LL s11_B s11_W s11_I5 s11_C6x6))) (LN (LN (LN (LL s11_B s11_W s11_I5 s11_C6x7) (LL s11_B s11_W s11_I5 s11_C6x8)) (LN (LL s11_B s11_W s11_I5 s11_C6x9) (LL s11_B s11_W s11_I5 s11_C6x10))) (LN (LN (LL s11_B s11_W s11_I5 s11_C6x11) (LL s11_B s11_W s11_I5 s11_C6x12)) (LL s11_B s11_W s11_I5 s11_C6x13)))) (LN (LN (LN (LN (LL s11_B s11_W s11_I5 s11_C6x14) (LL s11_B s11_W s11_I5 s11_C6x15)) (LN (LL s11_B s11_W s11_I5 s11_C6x16) (LL s11_B s11_W s11_I5 s11_C6x17))) (LN (LL s11_B s11_W s11_I5 s11_C6x18) (LL s11_B s11_W s11_I5 s11_C6x19))) (LN (LN (LL s11_B s11_W s11_I5 s11_C6x20) (LL s11_B s11_W s11_I5 s11_C6x21)) (LN (LN (LL s11_B s11_W s11_I5 s11_C6x22) (LL s11_B s11_W s11_I5 s11_C6x23)) (LN (LL s11_B s11_W s11_I5 s11_C6x24) (LL s11_B s11_W s11_I5 s11_C6x25))))))
noncomputable def s11_G7x0:=[([w18,w1,w2,w0,w4,w3],[59,1,12,8,2,63,137,6,4,10,11,3,15,13,58,0]),([w23,w1,w2,w0,w4,w3],[1,5,7,151,17,63,9,16,58,3,19,13,4,2,10,59,0]),([w1,w42,w2,w0,w4,w3],[59,40,20,8,1,3,174,17,57,6,7,13,5,10,37,11,9,91,63,0]),([w28,w1,w2,w0,w4,w3],[1,2,3,4,11,13,91,57,12,7,59,9,5,22,8,10,43,63,88,0]),([w34,w1,w2,w0,w4,w3],[1,7,11,171,63,8,18,5,3,6,15,58,2,9,57,4,59,0]),([w8,w1,w2,w0,w4,w3],[1,3,7,123,10,4,11,17,57,2,9,6,22,5,63,13,29,59,124,115,0]),([w1,w2,w0,w26,w4,w3],[59,19,22,20,3,129,5,11,10,13,2,85,1,7,9,8,14,79,0]),([w7,w1,w2,w0,w4,w3],[59,1,3,8,169,17,4,58,11,18,6,5,7,2,43,135,88,0]),([w17,w1,w2,w0,w4,w3],[59,1,5,3,128,4,11,13,9,2,100,6,7,8,24,82,0]),([w1,w6,w2,w0,w4,w3],[1,2,3,4,7,124,57,12,10,11,9,5,6,13,31,63,59,123,118,0]),([w1,w2,w0,w4,w20,w3],[1,3,11,88,8,4,58,5,18,22,15,59,106,2,37,7,91,0])]
noncomputable def s11_G7x1:=[([w1,w2,w0,w36,w4,w3],[1,2,7,13,10,11,63,139,5,6,9,57,60,20,8,3,4,59,0]),([w11,w1,w2,w0,w4,w3],[1,2,5,3,4,6,79,7,8,77,10,59,16,9,24,82,0]),([w1,w2,w0,w4,w3,w27],[1,2,3,4,7,10,115,58,17,8,13,6,22,81,9,31,5,11,59,118,123,0]),([w1,w2,w0,w4,w3,w29],[1,2,5,7,63,10,116,13,6,12,58,9,4,16,15,20,3,59,0]),([w1,w2,w0,w4,w15,w3],[1,5,11,111,17,63,8,2,10,58,20,3,59,0]),([w1,w2,w0,w4,w3,w5],[1,5,3,82,4,6,8,9,2,68,59,16,14,7,63,79,0]),([w19,w1,w2,w0,w4,w3],[1,15,7,118,3,58,5,9,8,19,12,13,89,6,11,2,10,29,60,59,115,124,0])]
noncomputable def s11_D7:=(BN (BL s11_G7x0) (BL s11_G7x1))
set_option maxHeartbeats 0 in theorem s11_C7x0 : K true s11_T s11_t 6 s11_D6 s11_G7x0 = true := rfl
set_option maxHeartbeats 0 in theorem s11_C7x1 : K true s11_T s11_t 6 s11_D6 s11_G7x1 = true := rfl
theorem s11_I7 : LevelNT true s11_T 7 s11_D7 := (LN (LL s11_B s11_W s11_I6 s11_C7x0) (LL s11_B s11_W s11_I6 s11_C7x1))
noncomputable def s11_G8x0:=[([w1,w2,w0,w4,w3],[1,2,5,3,4,7,11,6,64,8,10,63,13,9,0])]
noncomputable def s11_D8:=(BL s11_G8x0)
theorem s11_C8x0 : K true s11_T s11_t 7 s11_D7 s11_G8x0 = true := rfl
theorem s11_I8 : LevelNT true s11_T 8 s11_D8 := (LL s11_B s11_W s11_I7 s11_C8x0)
theorem s11_L : LowN true s11_R s11_T 9 := lowSearchT s11_B s11_I8 48 (rfl)
def stop_T : Nat := 0xc800185008003afac800185008003afa
def stop_R : List Nat := [0,1,2,3,4,5]
def stop_E : List (Nat × Nat × Nat) := [(0,0,1),(1,12,14),(2,0,4),(3,6,14),(4,1,17),(5,1,33)]
theorem stop_B : baseOK stop_T stop_R stop_E = true := rfl
def stop_Z : List SliceD := [(0xcccccccccccccccccccccccccccccccc,9,[5,3,4,0,2])]
theorem stop_Y : ∀ s ∈ stop_Z, SliceN true stop_R stop_T s := by
  unfold stop_Z
  simp only [List.forall_mem_cons]
  exact ⟨mkSlice (w:=2) stop_B s11_B s11_L rfl,by simp⟩
def stop_C : RTree (Nat × List (Nat × Nat × Nat)) := (RL (0,[]))
def stop_t : Tabs := (1,0,stop_C.map (mkCut true stop_Z),RE,RE)
theorem stop_W : TabsP true stop_R stop_T stop_t := ⟨cutsGoodT stop_Y (rfl),RTree.allB_ok (rfl),RTree.allB_ok (rfl)⟩
noncomputable def stop_D8 : BTree StP := BL []
theorem stop_I8 : LevelNT true stop_T 8 stop_D8 := levelEmpty
noncomputable def stop_G9x0:=[([w1,w2,w0,w4,w3,w244],[1])]
noncomputable def stop_D9:=(BL stop_G9x0)
theorem stop_C9x0 : K true stop_T stop_t 8 stop_D8 stop_G9x0 = true := rfl
theorem stop_I9 : LevelNT true stop_T 9 stop_D9 := (LL stop_B stop_W stop_I8 stop_C9x0)
theorem stop_L : LowN true stop_R stop_T 10 := lowSearchT stop_B stop_I9 47 (rfl)

def target (x : Fin 6 → Bool) : Bool := (14411545539596270330 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)
def theInputs : List Sig := rootsW [0,1,2,3,4,5]
def graphF : Sig := W 265846092275542821963922925229820623610
def graph : Sig := W stop_T
theorem graphF_0 : bit ⟨0, by omega⟩ graphF = false := by decide +kernel
theorem nrm_graphF : nrm true graphF = graph := by
  have heq : graphF = graph := by decide +kernel
  change (if true && bit ⟨0, by omega⟩ graphF then neg graphF else graphF) = graph
  rw [graphF_0]
  simpa using heq
theorem graph_proper : proper graph := (baseOK_ok stop_B).prop
theorem graphF_proper : proper graphF := by unfold proper; decide +kernel
theorem hle01 : wiresLe ⟨1, by omega⟩ ⟨17, by omega⟩ theInputs := wiresLe_of_all (by decide +kernel)
theorem hle12 : wiresLe ⟨17, by omega⟩ ⟨27, by omega⟩ theInputs := wiresLe_of_all (by decide +kernel)
theorem hle23 : wiresLe ⟨27, by omega⟩ ⟨31, by omega⟩ theInputs := wiresLe_of_all (by decide +kernel)
theorem hT0 : bit ⟨1, by omega⟩ graphF = true := by decide +kernel
theorem hT1 : bit ⟨17, by omega⟩ graphF = false := by decide +kernel
theorem hT2 : bit ⟨27, by omega⟩ graphF = true := by decide +kernel
theorem hT3 : bit ⟨31, by omega⟩ graphF = false := by decide +kernel
def sample (r : Row) (i : Fin 6) : Bool := bit r (theInputs.getD i.val zero)
theorem theList : List.ofFn (fun i : Fin 6 => theInputs.getD i.val zero) = theInputs := rfl
theorem sampled (r : Row) : List.ofFn (sample r) = theInputs.map (bit r) := by
  rw [←theList, List.map_ofFn]
  rfl
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem theTable : ∀ r : Row, bit r graphF = target (sample r) := by unfold target; decide +kernel
theorem theEval (C : Circuit) (h : PEqualNP.MetaComplexity.FanInTwo C)
    (i : Nat) (r : Row) : bit r ((execute C.gates theInputs).getD i zero) =
      (C.wires (List.ofFn (sample r))).getD i false := by
  rw [←b_read, execute_bits _ _ _ (fun g hg => (h g hg).1), sampled]
  rfl
theorem countP_part {α : Type} (p : α → Bool) (l : List α) :
    l.countP p + l.countP (fun x => !p x) = l.length := by
  induction l with
  | nil => simp
  | cons x xs ih =>
    rw [List.countP_cons, List.countP_cons, List.length_cons]
    cases p x <;> simp <;> omega
theorem goal_eq (C : Circuit) (legal : PEqualNP.MetaComplexity.FanInTwo C)
    (computes : ∀ x : Fin 6 → Bool, C.eval (List.ofFn x) = target x) :
    (execute C.gates theInputs).getD C.output zero = graphF := by
  apply BitVec.eq_of_getLsbD_eq
  intro j hj
  let r : Row := ⟨j, hj⟩
  exact (theEval C legal C.output r).trans ((computes (sample r)).trans (theTable r).symm)
theorem physical_true (C : Circuit) (legal : PEqualNP.MetaComplexity.FanInTwo C)
    (computes : ∀ x : Fin 6 → Bool, C.eval (List.ofFn x) = target x) :
    ∃ k, k ≤ C.gates.countP (fun g => !isNot g) ∧ Live true graph k theInputs.toFinset := by
  have b := baseOK_ok stop_B
  have geq := goal_eq C legal computes
  have out := get_rep (u:=true) (execute C.gates theInputs) C.output
  rw [geq] at out
  unfold Repr at out
  rw [nrm_graphF] at out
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
theorem excludes (low : LowN true [0,1,2,3,4,5] stop_T 10) :
    ∀ k, k < 10 → ¬Live true graph k theInputs.toFinset := by
  intro k small run
  have steps := list_run run theInputs (by decide +kernel) rfl
  obtain ⟨q, bank, built, hit, limit⟩ := contraction (observe_proper graph_proper)
    steps (theInputs.map observe) Reach.start (fun _ h => Or.inl h)
  have bound := low q bank built hit
  omega
theorem lower (t : ℕ) (h : PEqualNP.MetaComplexity.HasCircuitSize 6 target t) : 12 ≤ t := by
  by_contra! small
  obtain ⟨C, legal, hs, correct⟩ := h
  change C.gates.length ≤ t at hs
  have hnot : 2 ≤ C.gates.countP isNot := two_drops_implies_two_nots
    (fun g hg => (legal g hg).1) hle01 hle12 hle23 hT0 hT1 hT2 hT3 (goal_eq C legal correct)
  have hpart := countP_part isNot C.gates
  obtain ⟨k, hk, run⟩ := physical_true C legal correct
  exact excludes stop_L k (by omega) run
end LB


namespace Main
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

def tableWitness : Circuit := ⟨[⟨.and, [1, 3]⟩, ⟨.and, [0, 5]⟩, ⟨.or, [4, 7]⟩, ⟨.and, [4, 5]⟩, ⟨.or, [6, 8]⟩, ⟨.not, [10]⟩, ⟨.not, [2]⟩, ⟨.or, [9, 12]⟩, ⟨.and, [6, 13]⟩, ⟨.or, [11, 14]⟩, ⟨.or, [0, 2]⟩, ⟨.and, [15, 16]⟩], 17⟩

set_option maxHeartbeats 0 in
theorem upper : HasCircuitSize 6 LB.target 12 := by
  refine ⟨tableWitness, by simp [FanInTwo, tableWitness], by decide, ?_⟩
  decide +kernel

end Main

end PEqualNP.Outside.V_meta_127186__k12

theorem PEqualNP.Outside.V_meta_127186__k12 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (14411545539596270330 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 12 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (14411545539596270330 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 12 ≤ t) :=
  ⟨PEqualNP.Outside.V_meta_127186__k12.Main.upper, PEqualNP.Outside.V_meta_127186__k12.LB.lower⟩
