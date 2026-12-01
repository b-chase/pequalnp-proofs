import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_123255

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
abbrev RE {α : Type} : RTree α := RTree.empty
abbrev RL {α : Type} := @RTree.leaf α
abbrev RN {α : Type} := @RTree.node α
abbrev BL {α : Type} := @BTree.leaf α
abbrev BN {α : Type} := @BTree.node α
abbrev LL {u R T E t k next xs} := @levelLeaf u R T E t k next xs
abbrev LN {u T k l r} := @levelNode u T k l r
abbrev K := levelOKP
def w0:=0xaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa
def w1:=0xf0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0
def w2:=0xff00ff00ff00ff00ff00ff00ff00ff00
def w3:=0xcccccccccccccccccccccccccccccccc
def w4:=0xffff0000ffff0000ffff0000ffff0000
def w5:=0xfff0fff0fff0fff0fff0fff0fff0fff0
def w6:=0xfffff0f0fffff0f0fffff0f0fffff0f0
def w7:=0xffffff00ffffff00ffffff00ffffff00
def w8:=0xcc00cc00cc00cc00cc00cc00cc00cc
def w9:=0xc0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c
def w10:=0xcccc0000cccc0000cccc0000cccc
def w11:=0xfafafafafafafafafafafafafafafafa
def w12:=0xffaaffaaffaaffaaffaaffaaffaaffaa
def w13:=0xffffaaaaffffaaaaffffaaaaffffaaaa
def w14:=0x44444444444444444444444444444444
def w15:=0xeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeee
def w16:=0xccc0ccc0ccc0ccc0ccc0ccc0ccc0ccc0
def w17:=0xccccc0c0ccccc0c0ccccc0c0ccccc0c0
def w18:=0xcccccc00cccccc00cccccc00cccccc00
def w19:=0xcc000000cc000000cc000000cc
def w20:=0xc0c00000c0c00000c0c00000c0c
def w21:=0xc000c000c000c000c000c000c000c
def w22:=0xccc8ccc8ccc8ccc8ccc8ccc8ccc8ccc8
def w23:=0xccccc8c8ccccc8c8ccccc8c8ccccc8c8
def w24:=0xcccccc88cccccc88cccccc88cccccc88
def w25:=0xf8f8f8f8f8f8f8f8f8f8f8f8f8f8f8f8
def w26:=0xff88ff88ff88ff88ff88ff88ff88ff88
def w27:=0xfffafffafffafffafffafffafffafffa
def w28:=0xfffffafafffffafafffffafafffffafa
def w29:=0xffffffaaffffffaaffffffaaffffffaa
def w30:=0xffff8888ffff8888ffff8888ffff8888
def w31:=0xfffffff0fffffff0fffffff0fffffff0
def w32:=0xfff00000fff00000fff00000fff0
def w33:=0xff00f000ff00f000ff00f000ff00f0
def w34:=0xf0f0f000f0f0f000f0f0f000f0f0f00
def w35:=0xee00ee00ee00ee00ee00ee00ee00ee
def w36:=0xe0e0e0e0e0e0e0e0e0e0e0e0e0e0e0e
def w37:=0xf0f0f0fcf0f0f0fcf0f0f0fcf0f0f0fc
def w38:=0xf0fcf0fcf0fcf0fcf0fcf0fcf0fcf0fc
def w39:=0xff00ff0cff00ff0cff00ff0cff00ff0c
def w40:=0xff0cff0cff0cff0cff0cff0cff0cff0c
def w41:=0xffff000cffff000cffff000cffff000c
def w42:=0xeeee0000eeee0000eeee0000eeee
def w43:=0xfa00fa00fa00fa00fa00fa00fa00fa
def w44:=0xf0a0f0a0f0a0f0a0f0a0f0a0f0a0f0a
def w45:=0x55505550555055505550555055505550
def w46:=0x55555050555550505555505055555050
def w47:=0x55555500555555005555550055555500
def w48:=0xf0f0fcfcf0f0fcfcf0f0fcfcf0f0fcfc
def w49:=0xff00ffccff00ffccff00ffccff00ffcc
def w50:=0xffff00ccffff00ccffff00ccffff00cc
def w51:=0xffff0c0cffff0c0cffff0c0cffff0c0c
def w52:=0xfafa0000fafa0000fafa0000fafa
def w53:=0xffaa0000ffaa0000ffaa0000ffaa
def w54:=0xfffa0000fffa0000fffa0000fffa
def w55:=0xff00aa00ff00aa00ff00aa00ff00aa
def w56:=0xff00fa00ff00fa00ff00fa00ff00fa
def w57:=0xf0f0a0a0f0f0a0a0f0f0a0a0f0f0a0a
def w58:=0xf0f0f0a0f0f0f0a0f0f0f0a0f0f0f0a
def w59:=0x22222222222222222222222222222222
def w60:=0x88888888888888888888888888888888
def w61:=0x4444000044440000444400004444
def w62:=0x440044004400440044004400440044
def w63:=0x4040404040404040404040404040404
def w64:=0xaaaaeeeeaaaaeeeeaaaaeeeeaaaaeeee
def w65:=0xaaeeaaeeaaeeaaeeaaeeaaeeaaeeaaee
def w66:=0xaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeae
def w67:=0xc8c8c8c8c8c8c8c8c8c8c8c8c8c8c8c8
def w68:=0xcc88cc88cc88cc88cc88cc88cc88cc88
def w69:=0xfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfc
def w70:=0xffccffccffccffccffccffccffccffcc
def w71:=0x33303330333033303330333033303330
def w72:=0x33333030333330303333303033333030
def w73:=0x33333300333333003333330033333300
def w74:=0xcccc8888cccc8888cccc8888cccc8888
def w75:=0xaa00aa00aa00aa00aa00aa00aa00aa
def w76:=0xa0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a
def w77:=0x33323332333233323332333233323332
def w78:=0x33333232333332323333323233333232
def w79:=0x33333322333333223333332233333322
def w80:=0xaaa0aaa0aaa0aaa0aaa0aaa0aaa0aaa0
def w81:=0xaaaaa0a0aaaaa0a0aaaaa0a0aaaaa0a0
def w82:=0xaaaaaa00aaaaaa00aaaaaa00aaaaaa00
def w83:=0xffffccccffffccccffffccccffffcccc
def w84:=0xee000000ee000000ee000000ee
def w85:=0xe0e00000e0e00000e0e00000e0e
def w86:=0xaaaa0000aaaa0000aaaa0000aaaa
def w87:=0xe000e000e000e000e000e000e000e
def w88:=0xeee0eee0eee0eee0eee0eee0eee0eee0
def w89:=0xeeeee0e0eeeee0e0eeeee0e0eeeee0e0
def w90:=0xeeeeee00eeeeee00eeeeee00eeeeee00
def w91:=0xf0f0f0a0f0f0f0a0f0f0f0a0f0f0f0a0
def w92:=0xf2f2f2f2f2f2f2f2f2f2f2f2f2f2f2f2
def w93:=0xf3f3f300f3f3f300f3f3f300f3f3f300
def w94:=0xfafafa00fafafa00fafafa00fafafa00
def w95:=0xff00fa00ff00fa00ff00fa00ff00fa00
def w96:=0xff22ff22ff22ff22ff22ff22ff22ff22
def w97:=0xff33f030ff33f030ff33f030ff33f030
def w98:=0xffaaf0a0ffaaf0a0ffaaf0a0ffaaf0a0
def w99:=0xfff03330fff03330fff03330fff03330
def w100:=0xfff0aaa0fff0aaa0fff0aaa0fff0aaa0
def w101:=0xfff8fff8fff8fff8fff8fff8fff8fff8
def w102:=0xfffa0000fffa0000fffa0000fffa0000
def w103:=0xffff2222ffff2222ffff2222ffff2222
def w104:=0xfffff8f8fffff8f8fffff8f8fffff8f8
def w105:=0xffffff88ffffff88ffffff88ffffff88
def w106:=0xaa000000aa000000aa000000aa
def w107:=0xa0a00000a0a00000a0a00000a0a
def w108:=0xf8f80000f8f80000f8f80000f8f8
def w109:=0xfcfc0000fcfc0000fcfc0000fcfc
def w110:=0xff880000ff880000ff880000ff88
def w111:=0xffcc0000ffcc0000ffcc0000ffcc
def w112:=0xa000a000a000a000a000a000a000a
def w113:=0xf800f800f800f800f800f800f800f8
def w114:=0xfc00fc00fc00fc00fc00fc00fc00fc
def w115:=0xff008800ff008800ff008800ff0088
def w116:=0xff00cc00ff00cc00ff00cc00ff00cc
def w117:=0xf080f080f080f080f080f080f080f08
def w118:=0xf0c0f0c0f0c0f0c0f0c0f0c0f0c0f0c
def w119:=0xf0f08080f0f08080f0f08080f0f0808
def w120:=0xf0f0c0c0f0f0c0c0f0f0c0c0f0f0c0c
def w121:=0xc0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0
def w122:=0xcc00cc00cc00cc00cc00cc00cc00cc00
def w123:=0xf000f000f000f000f000f000f000f000
def w124:=0xf0f0fafaf0f0fafaf0f0fafaf0f0fafa
def w125:=0xf0f0fefef0f0fefef0f0fefef0f0fefe
def w126:=0xf0faf0faf0faf0faf0faf0faf0faf0fa
def w127:=0xf0fef0fef0fef0fef0fef0fef0fef0fe
def w128:=0xf3a2f3a2f3a2f3a2f3a2f3a2f3a2f3a2
def w129:=0xf3f3a2a2f3f3a2a2f3f3a2a2f3f3a2a2
def w130:=0xfa32fa32fa32fa32fa32fa32fa32fa32
def w131:=0xfafa3232fafa3232fafa3232fafa3232
def w132:=0xff00ffaaff00ffaaff00ffaaff00ffaa
def w133:=0xff00ffeeff00ffeeff00ffeeff00ffee
def w134:=0xff0aff0aff0aff0aff0aff0aff0aff0a
def w135:=0xff0eff0eff0eff0eff0eff0eff0eff0e
def w136:=0xff33aa22ff33aa22ff33aa22ff33aa22
def w137:=0xffaa3322ffaa3322ffaa3322ffaa3322
def w138:=0xfffcfffcfffcfffcfffcfffcfffcfffc
def w139:=0xffff00aaffff00aaffff00aaffff00aa
def w140:=0xffff00eeffff00eeffff00eeffff00ee
def w141:=0xffff0a0affff0a0affff0a0affff0a0a
def w142:=0xffff0e0effff0e0effff0e0effff0e0e
def w143:=0xfffffcfcfffffcfcfffffcfcfffffcfc
def w144:=0xffffffccffffffccffffffccffffffcc
def w145:=0xc0000000c0000000c0000000c
def w146:=0x44000000440000004400000044
def w147:=0xfa000000fa000000fa000000fa
def w148:=0xfc000000fc000000fc000000fc
def w149:=0x404000004040000040400000404
def w150:=0xf0a00000f0a00000f0a00000f0a
def w151:=0xf0c00000f0c00000f0c00000f0c
def w152:=0x5550000055500000555000005550
def w153:=0xaaee0000aaee0000aaee0000aaee
def w154:=0xaeae0000aeae0000aeae0000aeae
def w155:=0xc8c80000c8c80000c8c80000c8c8
def w156:=0xcc880000cc880000cc880000cc88
def w157:=0xccc00000ccc00000ccc00000ccc0
def w158:=0xeeea0000eeea0000eeea0000eeea
def w159:=0xf0fa0000f0fa0000f0fa0000f0fa
def w160:=0xf0fc0000f0fc0000f0fc0000f0fc
def w161:=0xf2f20000f2f20000f2f20000f2f2
def w162:=0xff0a0000ff0a0000ff0a0000ff0a
def w163:=0xff0c0000ff0c0000ff0c0000ff0c
def w164:=0xff220000ff220000ff220000ff22
def w165:=0xfff20000fff20000fff20000fff2
def w166:=0x40004000400040004000400040004
def w167:=0xf000a000f000a000f000a000f000a
def w168:=0xf000c000f000c000f000c000f000c
def w169:=0x550050005500500055005000550050
def w170:=0xaa00ee00aa00ee00aa00ee00aa00ee
def w171:=0xae00ae00ae00ae00ae00ae00ae00ae
def w172:=0xc800c800c800c800c800c800c800c8
def w173:=0xcc008800cc008800cc008800cc0088
def w174:=0xcc00c000cc00c000cc00c000cc00c0
def w175:=0xee00ea00ee00ea00ee00ea00ee00ea
def w176:=0xf000f000f000f000f000f000f000f0
def w177:=0xf000fa00f000fa00f000fa00f000fa
def w178:=0xf000fc00f000fc00f000fc00f000fc
def w179:=0xf200f200f200f200f200f200f200f2
def w180:=0xff000a00ff000a00ff000a00ff000a
def w181:=0xff000c00ff000c00ff000c00ff000c
def w182:=0xff002200ff002200ff002200ff0022
def w183:=0xff00f200ff00f200ff00f200ff00f2
def w184:=0x5050500050505000505050005050500
def w185:=0xa0a0e0e0a0a0e0e0a0a0e0e0a0a0e0e
def w186:=0xa0e0a0e0a0e0a0e0a0e0a0e0a0e0a0e
def w187:=0xc080c080c080c080c080c080c080c08
def w188:=0xc0c08080c0c08080c0c08080c0c0808
def w189:=0xc0c0c000c0c0c000c0c0c000c0c0c00
def w190:=0xe0e0e0a0e0e0e0a0e0e0e0a0e0e0e0a
def w191:=0xf000f000f000f000f000f000f000f00
def w192:=0xf000f0a0f000f0a0f000f0a0f000f0a
def w193:=0xf000f0c0f000f0c0f000f0c0f000f0c
def w194:=0xf020f020f020f020f020f020f020f02
def w195:=0xf0f000a0f0f000a0f0f000a0f0f000a
def w196:=0xf0f000c0f0f000c0f0f000c0f0f000c
def w197:=0xf0f02020f0f02020f0f02020f0f0202
def w198:=0xf0f0f020f0f0f020f0f0f020f0f0f02
def w199:=0x30303030303030303030303030303030
def w200:=0x32323232323232323232323232323232
def w201:=0x33003300330033003300330033003300
def w202:=0x33223322332233223322332233223322
def w203:=0x333333cc333333cc333333cc333333cc
def w204:=0x33333c3c33333c3c33333c3c33333c3c
def w205:=0x333c333c333c333c333c333c333c333c
def w206:=0x44404440444044404440444044404440
def w207:=0x44444040444440404444404044444040
def w208:=0x44444400444444004444440044444400
def w209:=0x444444cc444444cc444444cc444444cc
def w210:=0x44444c4c44444c4c44444c4c44444c4c
def w211:=0x444c444c444c444c444c444c444c444c
def w212:=0x44cc44cc44cc44cc44cc44cc44cc44cc
def w213:=0x4c4c4c4c4c4c4c4c4c4c4c4c4c4c4c4c
def w214:=0x50505050505050505050505050505050
def w215:=0x50505454505054545050545450505454
def w216:=0x50545054505450545054505450545054
def w217:=0x50f050f050f050f050f050f050f050f0
def w218:=0x55005500550055005500550055005500
def w219:=0x55005544550055445500554455005544
def w220:=0x55045504550455045504550455045504
def w221:=0x55550044555500445555004455550044
def w222:=0x55550404555504045555040455550404
def w223:=0x55555550555555505555555055555550
def w224:=0x555555aa555555aa555555aa555555aa
def w225:=0x55555a5a55555a5a55555a5a55555a5a
def w226:=0x555a555a555a555a555a555a555a555a
def w227:=0x5f005f005f005f005f005f005f005f00
def w228:=0x70707070707070707070707070707070
def w229:=0x77007700770077007700770077007700
def w230:=0x77707770777077707770777077707770
def w231:=0x77777070777770707777707077777070
def w232:=0x77777700777777007777770077777700
def w233:=0x888888cc888888cc888888cc888888cc
def w234:=0x88888c8c88888c8c88888c8c88888c8c
def w235:=0x888c888c888c888c888c888c888c888c
def w236:=0xa0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0
def w237:=0xaa00aa00aa00aa00aa00aa00aa00aa00
def w238:=0xaaaaaaeeaaaaaaeeaaaaaaeeaaaaaaee
def w239:=0xaaaaaeaeaaaaaeaeaaaaaeaeaaaaaeae
def w240:=0xaaaafffaaaaafffaaaaafffaaaaafffa
def w241:=0xaaaeaaaeaaaeaaaeaaaeaaaeaaaeaaae
def w242:=0xaaffaafaaaffaafaaaffaafaaaffaafa
def w243:=0xafafafaaafafafaaafafafaaafafafaa
def w244:=0xc0c0c0ccc0c0c0ccc0c0c0ccc0c0c0cc
def w245:=0xc0c0c4c4c0c0c4c4c0c0c4c4c0c0c4c4
def w246:=0xc0c4c0c4c0c4c0c4c0c4c0c4c0c4c0c4
def w247:=0xc0ccc0ccc0ccc0ccc0ccc0ccc0ccc0cc
def w248:=0xc0f0c0f0c0f0c0f0c0f0c0f0c0f0c0f0
def w249:=0xcc00cc0ccc00cc0ccc00cc0ccc00cc0c
def w250:=0xcc00cc44cc00cc44cc00cc44cc00cc44
def w251:=0xcc04cc04cc04cc04cc04cc04cc04cc04
def w252:=0xcc0ccc0ccc0ccc0ccc0ccc0ccc0ccc0c
def w253:=0xccc0ccc8ccc0ccc8ccc0ccc8ccc0ccc8
def w254:=0xcccc000ccccc000ccccc000ccccc000c
def w255:=0xcccc0044cccc0044cccc0044cccc0044
def w256:=0xcccc0404cccc0404cccc0404cccc0404
def w257:=0xccccc0c8ccccc0c8ccccc0c8ccccc0c8
def w258:=0xcccccc08cccccc08cccccc08cccccc08
def w259:=0xccccccc0ccccccc0ccccccc0ccccccc0
def w260:=0xccccccc8ccccccc8ccccccc8ccccccc8
def w261:=0xccfcccfcccfcccfcccfcccfcccfcccfc
def w262:=0xcf00cf00cf00cf00cf00cf00cf00cf00
def w263:=0xcfcccfcccfcccfcccfcccfcccfcccfcc
def w264:=0xddd0ddd0ddd0ddd0ddd0ddd0ddd0ddd0
def w265:=0xddddd0d0ddddd0d0ddddd0d0ddddd0d0
def w266:=0xdddddd00dddddd00dddddd00dddddd00
def w267:=0xe0e0e0e0e0e0e0e0e0e0e0e0e0e0e0e0
def w268:=0xecececececececececececececececec
def w269:=0xee00ee00ee00ee00ee00ee00ee00ee00
def w270:=0xeecceecceecceecceecceecceecceecc
def w271:=0xeee2eee2eee2eee2eee2eee2eee2eee2
def w272:=0xeeeaeeeaeeeaeeeaeeeaeeeaeeeaeeea
def w273:=0xeeeceeeceeeceeeceeeceeeceeeceeec
def w274:=0xeeeee2e2eeeee2e2eeeee2e2eeeee2e2
def w275:=0xeeeeeaeaeeeeeaeaeeeeeaeaeeeeeaea
def w276:=0xeeeeececeeeeececeeeeececeeeeecec
def w277:=0xeeeeee22eeeeee22eeeeee22eeeeee22
def w278:=0xeeeeeeaaeeeeeeaaeeeeeeaaeeeeeeaa
def w279:=0xeeeeeecceeeeeecceeeeeecceeeeeecc
def w280:=0xf030f030f030f030f030f030f030f030
def w281:=0xf0a0f0a0f0a0f0a0f0a0f0a0f0a0f0a0
def w282:=0xf0f0f030f0f0f030f0f0f030f0f0f030
def w283:=0xf0f0f0f4f0f0f0f4f0f0f0f4f0f0f0f4
def w284:=0xf0f0f4f4f0f0f4f4f0f0f4f4f0f0f4f4
def w285:=0xf0f0fffaf0f0fffaf0f0fffaf0f0fffa
def w286:=0xf0f0fffcf0f0fffcf0f0fffcf0f0fffc
def w287:=0xf0f4f0f4f0f4f0f4f0f4f0f4f0f4f0f4
def w288:=0xf0fff0faf0fff0faf0fff0faf0fff0fa
def w289:=0xf0fff0fcf0fff0fcf0fff0fcf0fff0fc
def w290:=0xf300f300f300f300f300f300f300f300
def w291:=0xf3f0f3f0f3f0f3f0f3f0f3f0f3f0f3f0
def w292:=0xf3f3f3f0f3f3f3f0f3f3f3f0f3f3f3f0
def w293:=0xf5f5f500f5f5f500f5f5f500f5f5f500
def w294:=0xf5f5f5f0f5f5f5f0f5f5f5f0f5f5f5f0
def w295:=0xf8f8f8fcf8f8f8fcf8f8f8fcf8f8f8fc
def w296:=0xfa00fa00fa00fa00fa00fa00fa00fa00
def w297:=0xfaf0faf0faf0faf0faf0faf0faf0faf0
def w298:=0xfafafaf0fafafaf0fafafaf0fafafaf0
def w299:=0xfafafefefafafefefafafefefafafefe
def w300:=0xfafefafefafefafefafefafefafefafe
def w301:=0xfcf8fcf8fcf8fcf8fcf8fcf8fcf8fcf8
def w302:=0xfcfcf8f8fcfcf8f8fcfcf8f8fcfcf8f8
def w303:=0xfcfcfc00fcfcfc00fcfcfc00fcfcfc00
def w304:=0xfcfcfcf0fcfcfcf0fcfcfcf0fcfcfcf0
def w305:=0xff00f300ff00f300ff00f300ff00f300
def w306:=0xff00ff04ff00ff04ff00ff04ff00ff04
def w307:=0xff00ff44ff00ff44ff00ff44ff00ff44
def w308:=0xff00fffaff00fffaff00fffaff00fffa
def w309:=0xff00fffcff00fffcff00fffcff00fffc
def w310:=0xff04ff04ff04ff04ff04ff04ff04ff04
def w311:=0xff0fff0aff0fff0aff0fff0aff0fff0a
def w312:=0xff0fff0cff0fff0cff0fff0cff0fff0c
def w313:=0xff30ff30ff30ff30ff30ff30ff30ff30
def w314:=0xff33ff30ff33ff30ff33ff30ff33ff30
def w315:=0xff55f050ff55f050ff55f050ff55f050
def w316:=0xff55ff50ff55ff50ff55ff50ff55ff50
def w317:=0xff88ff8cff88ff8cff88ff8cff88ff8c
def w318:=0xffa0ffa0ffa0ffa0ffa0ffa0ffa0ffa0
def w319:=0xffaaffa0ffaaffa0ffaaffa0ffaaffa0
def w320:=0xffaaffeeffaaffeeffaaffeeffaaffee
def w321:=0xffaeffaeffaeffaeffaeffaeffaeffae
def w322:=0xffc8ffc8ffc8ffc8ffc8ffc8ffc8ffc8
def w323:=0xffccf0c0ffccf0c0ffccf0c0ffccf0c0
def w324:=0xffccff88ffccff88ffccff88ffccff88
def w325:=0xffccffc0ffccffc0ffccffc0ffccffc0
def w326:=0xfff05550fff05550fff05550fff05550
def w327:=0xfff0ccc0fff0ccc0fff0ccc0fff0ccc0
def w328:=0xfff0fffafff0fffafff0fffafff0fffa
def w329:=0xfff0fffcfff0fffcfff0fffcfff0fffc
def w330:=0xfff2fff2fff2fff2fff2fff2fff2fff2
def w331:=0xfff30000fff30000fff30000fff30000
def w332:=0xffff0004ffff0004ffff0004ffff0004
def w333:=0xffff0044ffff0044ffff0044ffff0044
def w334:=0xffff00faffff00faffff00faffff00fa
def w335:=0xffff00fcffff00fcffff00fcffff00fc
def w336:=0xffff0404ffff0404ffff0404ffff0404
def w337:=0xffff0f0affff0f0affff0f0affff0f0a
def w338:=0xffff0f0cffff0f0cffff0f0cffff0f0c
def w339:=0xffff3330ffff3330ffff3330ffff3330
def w340:=0xffff5550ffff5550ffff5550ffff5550
def w341:=0xffff888cffff888cffff888cffff888c
def w342:=0xffffaaa0ffffaaa0ffffaaa0ffffaaa0
def w343:=0xffffaaeeffffaaeeffffaaeeffffaaee
def w344:=0xffffaeaeffffaeaeffffaeaeffffaeae
def w345:=0xffffc8c8ffffc8c8ffffc8c8ffffc8c8
def w346:=0xffffcc88ffffcc88ffffcc88ffffcc88
def w347:=0xffffccc0ffffccc0ffffccc0ffffccc0
def w348:=0xfffff0fafffff0fafffff0fafffff0fa
def w349:=0xfffff0fcfffff0fcfffff0fcfffff0fc
def w350:=0xfffff2f2fffff2f2fffff2f2fffff2f2
def w351:=0xffffff0affffff0affffff0affffff0a
def w352:=0xffffff0cffffff0cffffff0cffffff0c
def w353:=0xffffff22ffffff22ffffff22ffffff22
def w354:=0xfffffffafffffffafffffffafffffffa
def w355:=0xffffffff00000000ffffffff00000000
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
noncomputable def s1_G3x0:=[([w0,w3,w1,w318],[2,1,7,8,9,15,5,3]),([w0,w268,w1,w2],[2,1,7,5,6,10]),([w0,w3,w1,w313],[4,7,1,2,5,6]),([w0,w261,w1,w2],[2,1,4,9,5,6])]
noncomputable def s1_G3x1:=[([w228,w0,w3,w2],[7,1,2,3,6,5,4]),([w0,w3,w25,w2],[4,2,9,3,5,6,10,1]),([w43,w0,w3,w1],[9,2,1,4,5,6]),([w213,w0,w1,w2],[4,1,2,9,3,6,5]),([w0,w121,w69,w2],[4,5,6,9,10,2,13])]
noncomputable def s1_G3x2:=[([w0,w3,w1,w26],[4,2,9,3,8,10,5,1]),([w212,w0,w1,w2],[4,1,2,9,3,6,5]),([w0,w122,w1,w70],[4,3,8,7,16,2,12]),([w0,w270,w1,w2],[4,16,1,2,3,8]),([w0,w68,w1,w2],[4,1,2,9,3,8]),([w0,w3,w1,w290],[4,1,2,9,3,6,5]),([w0,w247,w1,w2],[4,1,2,9,3,6,5]),([w36,w0,w3,w2],[4,2,1,3,5,6,7]),([w0,w3,w297,w2],[4,6,7,1,2,14,3,5])]
noncomputable def s1_G3x3:=[([w0,w3,w291,w2],[4,1,2,3,9,7,6,5]),([w0,w3,w267,w2],[7,1,3,8,9,6,5]),([w200,w0,w1,w2],[2,1,4,5,6,7]),([w217,w0,w3,w2],[7,1,2,3,6,5,4]),([w202,w0,w1,w2],[2,1,7,3,8,9]),([w0,w263,w1,w2],[4,9,1,2,3,8]),([w0,w3,w1,w296],[4,5,6,7,1,2])]
noncomputable def s1_G3x4:=[([w0,w3,w1,w40],[4,7,3,8,2,5,1]),([w0,w3,w38,w2],[4,3,2,9,5,6,7,1]),([w0,w67,w1,w2],[4,1,2,9,3,6,5]),([w0,w3,w280,w2],[4,1,2,9,3,8])]
noncomputable def s1_G3x5:=[([w0,w3,w281,w2],[2,1,7,3,8,9]),([w0,w3,w123,w5],[4,1,2,7,19,11]),([w0,w248,w3,w2],[7,1,8,3,9,6,5]),([w229,w0,w3,w1],[4,1,2,9,3,6,5]),([w227,w0,w3,w1],[4,1,2,9,3,6,5]),([w44,w0,w3,w2],[4,3,1,2,5,6,7]),([w0,w3,w262,w1],[4,1,9,6,8,3,7,2]),([w0,w252,w1,w2],[4,1,2,9,3,8]),([w0,w3,w269,w1],[4,5,6,7,1,8,3]),([w35,w0,w3,w1],[9,2,1,5,6,3,8])]
noncomputable def s1_D3:=(BN (BL s1_G3x0) (BN (BN (BL s1_G3x1) (BN (BL s1_G3x2) (BL s1_G3x3))) (BN (BL s1_G3x4) (BL s1_G3x5))))
set_option maxHeartbeats 0 in theorem s1_C3x0 : K true s1_T s1_t 2 s1_D2 s1_G3x0 = true := rfl
set_option maxHeartbeats 0 in theorem s1_C3x1 : K true s1_T s1_t 2 s1_D2 s1_G3x1 = true := rfl
set_option maxHeartbeats 0 in theorem s1_C3x2 : K true s1_T s1_t 2 s1_D2 s1_G3x2 = true := rfl
set_option maxHeartbeats 0 in theorem s1_C3x3 : K true s1_T s1_t 2 s1_D2 s1_G3x3 = true := rfl
set_option maxHeartbeats 0 in theorem s1_C3x4 : K true s1_T s1_t 2 s1_D2 s1_G3x4 = true := rfl
set_option maxHeartbeats 0 in theorem s1_C3x5 : K true s1_T s1_t 2 s1_D2 s1_G3x5 = true := rfl
theorem s1_I3 : LevelNT true s1_T 3 s1_D3 := (LN (LL s1_B s1_W s1_I2 s1_C3x0) (LN (LN (LL s1_B s1_W s1_I2 s1_C3x1) (LN (LL s1_B s1_W s1_I2 s1_C3x2) (LL s1_B s1_W s1_I2 s1_C3x3))) (LN (LL s1_B s1_W s1_I2 s1_C3x4) (LL s1_B s1_W s1_I2 s1_C3x5))))
noncomputable def s1_G4x0:=[([w0,w3,w1,w2,w5],[4,1,2,7,9,8,6,3,5,0]),([w0,w3,w1,w69,w2],[4,5,6,7,9,2,8,1,3,0]),([w236,w0,w3,w1,w2],[2,5,1,6,4,3,7,15,8,0]),([w76,w0,w3,w1,w2],[2,1,6,5,7,3,8,4,18]),([w199,w0,w3,w1,w2],[7,5,4,6,2,3,1,8,13,0]),([w176,w0,w3,w1,w2],[7,2,4,1,9,3,6,5,8,11,0])]
noncomputable def s1_G4x1:=[([w60,w0,w3,w1,w2],[3,5,8,6,7,1,10,2,4,0]),([w0,w3,w15,w1,w2],[3,5,8,6,10,7,1,4,2,0]),([w59,w0,w3,w1,w2],[8,3,6,5,4,1,2,7,20]),([w14,w0,w3,w1,w2],[3,8,5,6,7,2,4,1,20]),([w0,w3,w123,w1,w2],[4,1,2,19,7,8,6,5,3,0]),([w237,w0,w3,w1,w2],[2,3,1,8,9,5,7,14,6,0]),([w75,w0,w3,w1,w2],[2,1,8,3,4,5,6,9,17]),([w0,w122,w3,w1,w2],[4,22,3,8,2,6,5,1,0]),([w8,w0,w3,w1,w2],[4,3,7,8,9,1,6,2,5,12,0])]
noncomputable def s1_G4x2:=[([w201,w0,w3,w1,w2],[4,3,9,8,7,2,5,1,6,12,0]),([w218,w0,w3,w1,w2],[1,2,3,8,9,6,4,5,17]),([w0,w3,w1,w11,w2],[1,5,2,6,4,15,3,7,8,0]),([w191,w0,w3,w1,w2],[4,2,9,1,8,5,3,6,11,0])]
noncomputable def s1_G4x3:=[([w0,w121,w3,w1,w2],[4,5,6,21,7,2,8,3,1,0]),([w214,w0,w3,w1,w2],[1,2,5,6,4,8,7,3,18]),([w9,w0,w3,w1,w2],[4,5,7,6,1,8,3,2,13,0]),([w0,w3,w1,w2,w70],[4,3,8,7,9,2,6,1,5,0]),([w0,w3,w1,w2,w12],[2,3,1,8,9,14,5,4,6,0])]
noncomputable def s1_D4:=(BN (BL s1_G4x0) (BN (BN (BL []) (BN (BL s1_G4x1) (BL s1_G4x2))) (BL s1_G4x3)))
set_option maxHeartbeats 0 in theorem s1_C4x0 : K true s1_T s1_t 3 s1_D3 s1_G4x0 = true := rfl
set_option maxHeartbeats 0 in theorem s1_C4x1 : K true s1_T s1_t 3 s1_D3 s1_G4x1 = true := rfl
set_option maxHeartbeats 0 in theorem s1_C4x2 : K true s1_T s1_t 3 s1_D3 s1_G4x2 = true := rfl
set_option maxHeartbeats 0 in theorem s1_C4x3 : K true s1_T s1_t 3 s1_D3 s1_G4x3 = true := rfl
theorem s1_I4 : LevelNT true s1_T 4 s1_D4 := (LN (LL s1_B s1_W s1_I3 s1_C4x0) (LN (LN levelEmpty (LN (LL s1_B s1_W s1_I3 s1_C4x1) (LL s1_B s1_W s1_I3 s1_C4x2))) (LL s1_B s1_W s1_I3 s1_C4x3)))
noncomputable def s1_G5x0:=[([w0,w3,w1,w2],[4,2,1,8,3,6,5,7,9,0])]
noncomputable def s1_D5:=(BL s1_G5x0)
theorem s1_C5x0 : K true s1_T s1_t 4 s1_D4 s1_G5x0 = true := rfl
theorem s1_I5 : LevelNT true s1_T 5 s1_D5 := (LL s1_B s1_W s1_I4 s1_C5x0)
theorem s1_L : LowN true s1_R s1_T 6 := lowSearchT s1_B s1_I5 5 (rfl)
def s2_T : Nat := 0xe8e8e8e8e8e8e8e8e8e8e8e8e8e8e8e8
def s2_R : List Nat := [0,1,2]
def s2_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,1,5)]
theorem s2_B : baseOK s2_T s2_R s2_E = true := rfl
def s2_Z : List SliceD := []
theorem s2_Y : ∀ s ∈ s2_Z, SliceN true s2_R s2_T s := by
  intro s hs; cases hs
def s2_C : RTree (Nat × List (Nat × Nat × Nat)) := RE
def s2_t : Tabs := (0,6,s2_C.map (mkCut true s2_Z),(RN (RN (RN (RL (5,4)) (RL (6,2))) (RL (3,2))) (RN (RN (RL (6,4)) (RL (5,1))) (RL (3,1)))),RE)
theorem s2_W : TabsP true s2_R s2_T s2_t := ⟨cutsGoodT s2_Y (rfl),RTree.allB_ok (rfl),RTree.allB_ok (rfl)⟩
noncomputable def s2_D2 : BTree StP := BL []
theorem s2_I2 : LevelNT true s2_T 2 s2_D2 := levelEmpty
noncomputable def s2_G3x0:=[([w0,w3,w1],[1,3,2,4,5,6])]
noncomputable def s2_D3:=(BL s2_G3x0)
theorem s2_C3x0 : K true s2_T s2_t 2 s2_D2 s2_G3x0 = true := rfl
theorem s2_I3 : LevelNT true s2_T 3 s2_D3 := (LL s2_B s2_W s2_I2 s2_C3x0)
theorem s2_L : LowN true s2_R s2_T 4 := lowSearchT s2_B s2_I3 63 (rfl)
def s3_T : Nat := 0xa880a880a880a880a880a880a880a880
def s3_R : List Nat := [0,1,2,3]
def s3_E : List (Nat × Nat × Nat) := [(0,6,7),(1,5,7),(2,3,7),(3,3,11)]
theorem s3_B : baseOK s3_T s3_R s3_E = true := rfl
def s3_Z : List SliceD := [(0xaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa,4,[1,2,3])]
theorem s3_Y : ∀ s ∈ s3_Z, SliceN true s3_R s3_T s := by
  unfold s3_Z
  simp only [List.forall_mem_cons]
  exact ⟨mkSlice (w:=1) s3_B s2_B s2_L rfl,by simp⟩
def s3_C : RTree (Nat × List (Nat × Nat × Nat)) := (RL (0,[]))
def s3_t : Tabs := (1,0,s3_C.map (mkCut true s3_Z),RE,RE)
theorem s3_W : TabsP true s3_R s3_T s3_t := ⟨cutsGoodT s3_Y (rfl),RTree.allB_ok (rfl),RTree.allB_ok (rfl)⟩
noncomputable def s3_D3 : BTree StP := BL []
theorem s3_I3 : LevelNT true s3_T 3 s3_D3 := levelEmpty
noncomputable def s3_G4x0:=[([w0,w3,w1,w2],[1])]
noncomputable def s3_D4:=(BL s3_G4x0)
theorem s3_C4x0 : K true s3_T s3_t 3 s3_D3 s3_G4x0 = true := rfl
theorem s3_I4 : LevelNT true s3_T 4 s3_D4 := (LL s3_B s3_W s3_I3 s3_C4x0)
theorem s3_L : LowN true s3_R s3_T 5 := lowSearchT s3_B s3_I4 5 (rfl)
def s4_T : Nat := 0xeeeaeaa8eeeaeaa8eeeaeaa8eeeaeaa8
def s4_R : List Nat := [0,1,2,3,4]
def s4_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,1,5),(3,1,9),(4,1,17)]
theorem s4_B : baseOK s4_T s4_R s4_E = true := rfl
def s4_Z : List SliceD := [(0xff00ff00ff00ff00ff00ff00ff00ff,6,[0,1,2,4]),(0xf0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f,6,[0,1,3,4]),(0xffff0000ffff0000ffff0000ffff,6,[0,1,2,3]),(0x55555555555555555555555555555555,5,[1,2,3,4]),(0x44444444444444444444444444444444,4,[2,3,4])]
theorem s4_Y : ∀ s ∈ s4_Z, SliceN true s4_R s4_T s := by
  unfold s4_Z
  simp only [List.forall_mem_cons]
  exact ⟨mkSlice (w:=0) s4_B s1_B s1_L rfl,mkSlice (w:=0) s4_B s1_B s1_L rfl,mkSlice (w:=0) s4_B s1_B s1_L rfl,mkSlice (w:=0) s4_B s3_B s3_L rfl,mkSlice (w:=2) s4_B s2_B s2_L rfl,by simp⟩
def s4_C : RTree (Nat × List (Nat × Nat × Nat)) := (RN (RN (RN (RN (RN (RN (RN (RN (RL (4,[])) (RL (0,[(1,0,2),(2,4,1)]))) (RL (0,[(2,0,1)]))) (RN (RL (0,[(2,0,2)])) (RL (0,[(0,1,2),(1,1,2)])))) (RN (RN (RL (0,[(2,1,2),(1,4,3)])) (RL (1,[(3,2,3)]))) (RN (RL (0,[(0,1,2)])) (RL (0,[(0,0,3),(3,4,1)]))))) (RN (RN (RN (RL (1,[(2,1,3)])) (RL (2,[(0,0,1),(1,4,2)]))) (RN (RL (2,[(1,0,1)])) (RL (1,[(0,0,3)])))) (RN (RN (RL (1,[(1,0,2)])) (RL (0,[(2,2,3)]))) (RN (RL (1,[(1,0,2),(2,4,3)])) (RL (0,[(1,0,1),(0,4,3)])))))) (RN (RN (RN (RN (RL (3,[])) (RL (0,[(0,0,1),(1,4,3)]))) (RN (RL (0,[(1,0,3),(2,4,2)])) (RL (0,[(3,1,3)])))) (RN (RN (RL (1,[(1,0,3),(0,4,1)])) (RL (0,[(1,0,1),(2,4,3)]))) (RN (RL (1,[(3,0,1)])) (RL (0,[(2,1,2),(3,4,3)]))))) (RN (RN (RN (RL (0,[(2,1,2)])) (RL (0,[(1,1,3),(0,1,3)]))) (RN (RL (0,[(3,0,2)])) (RL (0,[(3,1,3),(1,4,2)])))) (RN (RN (RL (2,[(2,1,2)])) (RL (2,[(2,2,3)]))) (RN (RL (1,[(2,1,2),(1,4,3)])) (RL (0,[(0,0,2),(1,4,1)]))))))) (RN (RN (RN (RN (RN (RN (RL (0,[])) (RL (0,[(3,1,2)]))) (RL (1,[(1,0,1),(2,4,3)]))) (RN (RL (0,[(1,1,2)])) (RL (1,[(3,1,3),(1,4,2)])))) (RN (RN (RL (0,[(1,0,3),(0,4,1)])) (RL (2,[(2,0,1)]))) (RN (RL (1,[(1,1,2)])) (RL (0,[(0,0,1),(3,4,3)]))))) (RN (RN (RN (RL (1,[(1,2,3)])) (RL (1,[(1,0,2),(0,4,1)]))) (RN (RL (0,[(0,1,3)])) (RL (0,[(0,0,3),(1,4,1)])))) (RN (RN (RL (2,[(1,0,3)])) (RL (2,[(0,1,2)]))) (RN (RL (0,[(1,1,3)])) (RL (0,[(1,0,2),(0,4,3)])))))) (RN (RN (RN (RN (RL (0,[(1,2,3)])) (RL (2,[(1,0,3),(0,4,1)]))) (RN (RL (1,[(2,0,2)])) (RL (1,[(0,0,3),(3,4,1)])))) (RN (RN (RL (0,[(1,0,3)])) (RL (1,[(0,1,2)]))) (RN (RL (1,[(2,0,1)])) (RL (0,[(1,0,1),(0,4,2)]))))) (RN (RN (RN (RL (1,[(1,0,3)])) (RL (1,[(1,1,3),(0,1,3)]))) (RN (RL (0,[(0,0,1),(1,4,2)])) (RL (0,[(0,0,3)])))) (RN (RN (RL (1,[(2,0,3)])) (RL (2,[(3,0,2)]))) (RN (RL (2,[(1,0,1),(2,4,2)])) (RL (0,[(0,0,2),(1,4,3)])))))))) (RN (RN (RN (RN (RN (RN (RN (RL (2,[])) (RL (0,[(3,1,2),(1,4,3)]))) (RL (2,[(1,0,1),(2,4,3)]))) (RN (RL (0,[(1,0,1)])) (RL (2,[(0,1,2),(1,1,2)])))) (RN (RN (RL (0,[(2,1,3)])) (RL (1,[(2,2,3)]))) (RN (RL (2,[(1,1,3)])) (RL (1,[(2,1,2),(3,4,3)]))))) (RN (RN (RN (RL (0,[(2,1,3),(1,4,2)])) (RL (2,[(1,0,2),(0,4,1)]))) (RN (RL (0,[(1,0,1),(2,4,2)])) (RL (1,[(1,0,3),(2,4,1)])))) (RN (RN (RL (2,[(1,0,2)])) (RL (2,[(0,1,3)]))) (RN (RL (1,[(2,1,3),(1,4,2)])) (RL (0,[(1,0,3),(0,4,2)])))))) (RN (RN (RN (RN (RL (2,[(1,2,3)])) (RL (2,[(0,0,1),(1,4,3)]))) (RN (RL (1,[(3,0,3)])) (RL (1,[(0,0,3),(1,4,1)])))) (RN (RN (RL (0,[(1,0,2),(0,4,1)])) (RL (2,[(3,0,1)]))) (RN (RL (1,[(1,1,3)])) (RL (0,[(0,0,1),(3,4,2)]))))) (RN (RN (RN (RL (0,[(1,0,2),(2,4,3)])) (RL (1,[(0,0,1),(1,4,3)]))) (RN (RL (2,[(1,1,2)])) (RL (0,[(1,0,3),(2,4,1)])))) (RN (RN (RL (1,[(1,0,1)])) (RL (2,[(0,1,3),(1,1,3)]))) (RN (RL (0,[(3,0,1)])) (RL (0,[(0,0,2),(3,4,1)]))))))) (RN (RN (RN (RN (RN (RL (1,[])) (RL (2,[(0,0,1)]))) (RN (RL (0,[(0,0,1)])) (RL (1,[(1,0,2),(0,4,3)])))) (RN (RN (RL (2,[(1,0,2),(2,4,3)])) (RL (1,[(1,1,2),(0,1,2)]))) (RN (RL (1,[(0,1,3)])) (RL (1,[(0,0,1),(3,4,3)]))))) (RN (RN (RN (RL (2,[(1,0,3),(2,4,2)])) (RL (2,[(2,0,2)]))) (RN (RL (0,[(2,0,3)])) (RL (1,[(3,1,3)])))) (RN (RN (RL (2,[(2,1,3)])) (RL (2,[(3,2,3)]))) (RN (RL (2,[(2,0,3)])) (RL (0,[(2,1,3),(3,4,2)])))))) (RN (RN (RN (RN (RL (2,[(2,1,2),(1,4,3)])) (RL (1,[(0,0,1),(1,4,2)]))) (RN (RL (0,[(3,0,3)])) (RL (1,[(0,0,3),(1,4,2)])))) (RN (RN (RL (1,[(2,1,2)])) (RL (1,[(3,0,2)]))) (RN (RL (1,[(1,0,3),(2,4,2)])) (RL (1,[(1,0,1),(0,4,3)]))))) (RN (RN (RN (RL (0,[(1,0,2)])) (RL (0,[(3,2,3)]))) (RN (RL (2,[(2,1,3),(1,4,2)])) (RL (0,[(0,0,3),(1,4,2)])))) (RN (RN (RL (1,[(0,0,1)])) (RL (2,[(3,0,3)]))) (RN (RL (1,[(1,0,1),(2,4,2)])) (RL (0,[(0,0,2)])))))))))
def s4_t : Tabs := (131,47,s4_C.map (mkCut true s4_Z),(RN (RN (RN (RN (RN (RN (RL (14,12)) (RL (3,6))) (RL (22,20))) (RN (RN (RL (26,10)) (RL (17,0))) (RL (9,10)))) (RN (RN (RN (RL (22,6)) (RL (3,18))) (RL (13,12))) (RN (RN (RL (26,24)) (RL (13,8))) (RL (26,2))))) (RN (RN (RN (RN (RL (5,1)) (RL (11,1))) (RL (7,6))) (RN (RN (RL (3,2)) (RL (26,28))) (RL (21,1)))) (RN (RN (RN (RL (14,10)) (RL (19,1))) (RL (21,20))) (RN (RN (RL (26,18)) (RL (21,4))) (RL (14,2)))))) (RN (RN (RN (RN (RN (RL (5,4)) (RL (3,10))) (RL (5,6))) (RN (RN (RL (14,6)) (RL (14,28))) (RL (13,1)))) (RN (RN (RN (RL (3,1)) (RL (3,0))) (RL (19,18))) (RN (RN (RL (22,18)) (RL (13,4))) (RL (22,2))))) (RN (RN (RN (RN (RL (9,1)) (RL (5,0))) (RL (11,10))) (RN (RN (RL (9,8)) (RL (22,28))) (RL (25,1)))) (RN (RN (RN (RL (17,1)) (RL (9,0))) (RL (25,24))) (RN (RL (17,16)) (RL (7,1))))))),RE)
theorem s4_W : TabsP true s4_R s4_T s4_t := ⟨cutsGoodT s4_Y (rfl),RTree.allB_ok (rfl),RTree.allB_ok (rfl)⟩
noncomputable def s4_D2 : BTree StP := BL []
theorem s4_I2 : LevelNT true s4_T 2 s4_D2 := levelEmpty
noncomputable def s4_G3x0:=[([w0,w24,w5,w6],[2,6,1,4,12,16,7,3]),([w0,w23,w5,w7],[2,6,1,16,3,10,4]),([w0,w22,w6,w7],[2,6,1,12,3,7])]
noncomputable def s4_D3:=(BL s4_G3x0)
set_option maxHeartbeats 0 in theorem s4_C3x0 : K true s4_T s4_t 2 s4_D2 s4_G3x0 = true := rfl
theorem s4_I3 : LevelNT true s4_T 3 s4_D3 := (LL s4_B s4_W s4_I2 s4_C3x0)
noncomputable def s4_G4x0:=[([w0,w3,w1,w136,w7],[1,11,3,7,16,4,10,6,50]),([w158,w0,w3,w1,w2],[8,3,4,5,7,10,18,9,13,6]),([w79,w0,w91,w2,w4],[1,3,11,4,14,16,13,6,12,7,9,8]),([w21,w0,w3,w6,w7],[2,3,4,11,10,14,7,6,49]),([w20,w0,w3,w5,w7],[2,3,8,11,10,7,14,6,50]),([w183,w0,w3,w1,w4],[2,1,4,3,5,11,7,9,16,13,48]),([w8,w0,w17,w5,w4],[2,1,6,5,8,10,11,19,3,14]),([w0,w3,w94,w2,w6],[2,6,1,5,3,21,9,7,49]),([w77,w0,w1,w2,w102],[1,2,8,6,12,5,3,7,9]),([w78,w0,w1,w95,w4],[1,2,4,3,5,6,8,10,11,15])]
noncomputable def s4_G4x1:=[([w0,w23,w2,w5,w4],[2,6,13,5,16,12,8,4,10,0]),([w0,w22,w2,w4,w6],[2,6,13,4,12,16,5,7,3,8,0]),([w54,w77,w0,w1,w2],[1,2,8,3,4,5,6,12,9,7]),([w19,w0,w3,w5,w6],[2,11,4,8,14,10,7,6,51]),([w44,w0,w22,w2,w4],[2,1,3,4,8,6,5,12,7,9]),([w57,w0,w23,w2,w4],[2,1,3,4,8,6,5,10,16,15]),([w8,w0,w17,w1,w7],[2,1,6,14,3,4,5,19,50]),([w0,w3,w93,w2,w6],[2,1,6,12,5,3,9,7,49]),([w58,w0,w24,w2,w4],[2,1,3,4,8,6,9,12,7,14])]
noncomputable def s4_G4x2:=[([w0,w16,w1,w2,w41],[2,1,3,4,5,7,6,18,12,17,9]),([w0,w17,w1,w39,w4],[2,1,3,10,5,6,8,18,11,13,15]),([w175,w0,w3,w1,w4],[4,3,5,7,8,1,6,9,50]),([w0,w18,w37,w2,w4],[2,1,4,7,9,6,8,25,12,17,14]),([w0,w18,w3,w5,w6],[2,4,14,20,8,7,1])]
noncomputable def s4_G4x3:=[([w165,w0,w3,w1,w2],[2,1,3,5,4,11,9,13,12,17,7]),([w0,w3,w1,w137,w7],[12,3,7,11,17,4,10,1,49]),([w10,w0,w89,w1,w2],[6,11,10,4,5,19,8,49]),([w56,w78,w0,w1,w4],[6,2,4,3,5,1,7,9,13,16,48]),([w0,w3,w5,w6,w29],[1,4,7,6,10,16,12,2,3,51,0]),([w10,w0,w90,w1,w2],[2,20,6,7,3,9,8,49]),([w45,w0,w3,w6,w7],[6,1,3,7,4,10,2]),([w0,w16,w3,w6,w7],[2,3,7,4,10,19,1]),([w46,w0,w3,w5,w7],[6,1,3,14,8,10,2]),([w0,w17,w3,w5,w7],[2,3,14,8,10,19,1]),([w0,w3,w27,w6,w7],[6,3,1,14,7,2,12,11,49,0]),([w47,w0,w3,w5,w6],[6,1,4,14,8,7,12])]
noncomputable def s4_G4x4:=[([w0,w17,w1,w26,w4],[2,1,6,3,5,10,8,18,12,15,48]),([w0,w16,w1,w26,w4],[2,1,6,7,5,3,8,18,12,9,48]),([w0,w23,w1,w2,w30],[2,1,4,3,5,10,8,18,12,15,48]),([w0,w271,w1,w2,w4],[6,11,4,8,1,10,5,18,13,9]),([w0,w274,w1,w2,w4],[6,11,4,8,1,10,5,18,13,15]),([w55,w0,w24,w1,w4],[12,1,4,3,8,6,9,7,16,14]),([w0,w18,w1,w26,w4],[2,3,1,6,14,9,8,25,12,7,48]),([w0,w24,w1,w2,w30],[2,3,1,4,14,9,8,25,12,7,48]),([w0,w277,w1,w2,w4],[6,11,3,4,8,1,7,15,9,13,14]),([w0,w3,w130,w5,w4],[2,8,5,11,1,3,14,13])]
noncomputable def s4_G4x5:=[([w0,w22,w25,w2,w4],[2,1,3,5,7,8,12,9,18,48]),([w0,w23,w25,w2,w4],[2,1,4,3,5,10,8,18,12,15,48]),([w0,w3,w283,w2,w4],[2,6,7,13,5,12,9,1,16,51]),([w58,w79,w0,w2,w4],[6,12,3,4,8,1,5,7,16,9]),([w0,w3,w2,w100,w6],[1,11,24,10,8,5,6,13,7,3,51]),([w10,w0,w16,w1,w7],[2,6,7,3,10,4,19,1,49]),([w0,w3,w1,w2,w332],[2,6,3,13,7,5,9,12,11]),([w190,w0,w3,w2,w4],[3,4,8,7,5,10,2,6,1,9])]
noncomputable def s4_G4x6:=[([w43,w0,w22,w1,w4],[12,1,4,3,5,6,8,2,7,9]),([w56,w0,w23,w1,w4],[12,1,4,3,5,6,8,2,10,15]),([w0,w3,w1,w306,w4],[2,6,7,13,3,5,9,12,16]),([w0,w3,w2,w99,w6],[2,6,13,10,11,8,5,12,7,3,51]),([w0,w3,w1,w317,w4],[2,3,1,4,5,11,8,7,9,50]),([w0,w3,w5,w28,w7],[6,3,10,1,7,2,16,11,4,50,0]),([w9,w0,w18,w5,w4],[2,1,6,9,8,7,11,20,3,15])]
noncomputable def s4_G4x7:=[([w0,w22,w1,w26,w4],[2,1,3,5,7,8,12,9,18,48]),([w0,w16,w1,w2,w30],[2,6,1,3,7,9,12,18,5,48]),([w0,w17,w1,w2,w30],[2,6,1,4,10,5,12,18,15,48]),([w0,w15,w37,w2,w4],[6,4,8,11,13,10,5,1,2,17,9,52]),([w14,w0,w37,w2,w4],[6,4,5,7,8,11,1,17,2,12,9]),([w0,w22,w1,w2,w102],[2,6,8,1,12,5,3,7,9]),([w0,w260,w1,w2,w4],[6,12,3,13,16,7,5,9]),([w0,w23,w1,w2,w7],[2,6,1,12,3,15,5,8,4,0]),([w0,w23,w1,w95,w4],[2,6,4,3,13,16,15,1,10,5,8]),([w0,w257,w1,w2,w4],[6,12,3,13,16,10,15,2,1,5,8]),([w0,w253,w1,w2,w4],[6,12,3,13,16,7,5,9]),([w0,w3,w295,w2,w4],[2,3,4,1,5,7,8,11,12,17,9])]
noncomputable def s4_G4x8:=[([w0,w24,w1,w26,w4],[2,3,1,4,14,9,8,25,12,7,48]),([w0,w18,w1,w2,w30],[2,6,3,1,7,9,12,25,14,48]),([w54,w0,w22,w1,w2],[16,13,8,3,4,5,7,6,9,12]),([w52,w0,w23,w1,w2],[16,13,8,3,4,5,15,2,1,6,10]),([w0,w258,w1,w2,w4],[6,12,3,13,16,7,9,8,14])]
noncomputable def s4_G4x9:=[([w0,w18,w25,w2,w4],[2,6,1,4,14,9,8,25,12,7,48]),([w0,w3,w128,w5,w4],[1,11,8,5,12,3,14,17]),([w0,w16,w25,w2,w4],[2,1,6,5,7,8,12,9,18,48]),([w0,w17,w25,w2,w4],[2,1,4,6,5,10,8,18,12,15,48]),([w0,w15,w1,w2,w41],[4,6,11,13,18,10,1,5,2,17,9]),([w0,w15,w1,w39,w4],[8,6,7,11,13,18,5,1,2,17,3,9]),([w14,w0,w1,w2,w41],[3,4,6,7,5,11,1,17,12,2,9]),([w14,w0,w1,w39,w4],[3,6,5,7,8,48,11,9]),([w0,w3,w1,w2,w341],[2,3,1,4,11,13,5,9,12,17,7])]
noncomputable def s4_G4x10:=[([w198,w0,w3,w2,w4],[12,1,3,4,8,7,5,11,17,9]),([w9,w0,w88,w2,w4],[18,1,6,9,7,5,17,20,16]),([w9,w0,w89,w2,w4],[18,1,6,15,4,14,22,11,51]),([w0,w24,w1,w2,w6],[2,6,1,12,4,14,3,9,8,0]),([w53,w0,w24,w1,w2],[16,13,8,3,4,14,9,6,12,7]),([w0,w24,w91,w2,w4],[1,12,3,4,14,16,6,13,7,9,8])]
noncomputable def s4_G4x11:=[([w0,w3,w1,w100,w7],[1,11,23,7,8,13,10,9,4,50]),([w8,w0,w90,w1,w4],[2,22,1,6,14,3,15,50]),([w8,w0,w88,w1,w4],[6,11,1,5,8,10,4,19]),([w0,w3,w131,w2,w6],[2,4,10,11,13,3,7,1,49]),([w0,w3,w129,w2,w6],[1,11,4,10,16,3,7,6,51]),([w0,w3,w93,w5,w4],[2,1,16,6,9,3,7,17,4,15,50]),([w0,w3,w1,w99,w7],[2,6,17,7,8,11,10,9,4,50]),([w0,w3,w94,w5,w4],[2,6,3,7,13,23,15,1,4,9,50])]
noncomputable def s4_G4x12:=[([w0,w22,w1,w4,w7],[2,6,16,1,3,13,7,9,5,0]),([w0,w3,w97,w5,w4],[2,1,4,7,5,11,6,16,13,3,14,51]),([w0,w24,w1,w5,w4],[2,6,16,1,8,9,3,7,0]),([w0,w3,w1,w97,w7],[2,6,1,12,9,4,5,10,49]),([w72,w0,w1,w39,w4],[1,2,6,7,5,11,13,9,17,16,10])]
noncomputable def s4_G4x13:=[([w0,w3,w1,w98,w7],[1,6,11,21,9,4,5,10,49]),([w226,w3,w1,w2,w4],[2,6,36,5,7,13,9,12,16,48]),([w205,w0,w1,w2,w4],[2,6,32,13,5,12,9,7,1,16]),([w225,w3,w1,w2,w4],[2,6,4,36,5,14,13,12,16,10,15,48]),([w204,w0,w1,w2,w4],[2,6,4,32,13,16,15,14,1,10]),([w10,w0,w16,w2,w6],[2,6,10,4,7,3,19,1,49]),([w224,w3,w1,w2,w4],[2,6,3,40,9,15,16,7,13,14,48]),([w203,w0,w1,w2,w4],[11,1,3,35,9,2,13,15,16,7,14,50]),([w73,w0,w37,w2,w4],[2,1,6,5,12,17,9,7,13,16]),([w71,w0,w1,w2,w41],[1,2,14,6,11,17,7,12,9,13]),([w0,w3,w98,w5,w4],[1,11,24,4,7,5,6,13,3,14,51]),([w9,w0,w18,w2,w6],[2,20,1,6,15,4,3,9,51])]
noncomputable def s4_D4:=(BN (BN (BN (BN (BL s4_G4x0) (BL s4_G4x1)) (BN (BL s4_G4x2) (BL s4_G4x3))) (BN (BN (BN (BL s4_G4x4) (BL s4_G4x5)) (BL s4_G4x6)) (BN (BN (BN (BL s4_G4x7) (BL s4_G4x8)) (BL s4_G4x9)) (BL s4_G4x10)))) (BN (BL s4_G4x11) (BN (BL s4_G4x12) (BL s4_G4x13))))
set_option maxHeartbeats 0 in theorem s4_C4x0 : K true s4_T s4_t 3 s4_D3 s4_G4x0 = true := rfl
set_option maxHeartbeats 0 in theorem s4_C4x1 : K true s4_T s4_t 3 s4_D3 s4_G4x1 = true := rfl
set_option maxHeartbeats 0 in theorem s4_C4x2 : K true s4_T s4_t 3 s4_D3 s4_G4x2 = true := rfl
set_option maxHeartbeats 0 in theorem s4_C4x3 : K true s4_T s4_t 3 s4_D3 s4_G4x3 = true := rfl
set_option maxHeartbeats 0 in theorem s4_C4x4 : K true s4_T s4_t 3 s4_D3 s4_G4x4 = true := rfl
set_option maxHeartbeats 0 in theorem s4_C4x5 : K true s4_T s4_t 3 s4_D3 s4_G4x5 = true := rfl
set_option maxHeartbeats 0 in theorem s4_C4x6 : K true s4_T s4_t 3 s4_D3 s4_G4x6 = true := rfl
set_option maxHeartbeats 0 in theorem s4_C4x7 : K true s4_T s4_t 3 s4_D3 s4_G4x7 = true := rfl
set_option maxHeartbeats 0 in theorem s4_C4x8 : K true s4_T s4_t 3 s4_D3 s4_G4x8 = true := rfl
set_option maxHeartbeats 0 in theorem s4_C4x9 : K true s4_T s4_t 3 s4_D3 s4_G4x9 = true := rfl
set_option maxHeartbeats 0 in theorem s4_C4x10 : K true s4_T s4_t 3 s4_D3 s4_G4x10 = true := rfl
set_option maxHeartbeats 0 in theorem s4_C4x11 : K true s4_T s4_t 3 s4_D3 s4_G4x11 = true := rfl
set_option maxHeartbeats 0 in theorem s4_C4x12 : K true s4_T s4_t 3 s4_D3 s4_G4x12 = true := rfl
set_option maxHeartbeats 0 in theorem s4_C4x13 : K true s4_T s4_t 3 s4_D3 s4_G4x13 = true := rfl
theorem s4_I4 : LevelNT true s4_T 4 s4_D4 := (LN (LN (LN (LN (LL s4_B s4_W s4_I3 s4_C4x0) (LL s4_B s4_W s4_I3 s4_C4x1)) (LN (LL s4_B s4_W s4_I3 s4_C4x2) (LL s4_B s4_W s4_I3 s4_C4x3))) (LN (LN (LN (LL s4_B s4_W s4_I3 s4_C4x4) (LL s4_B s4_W s4_I3 s4_C4x5)) (LL s4_B s4_W s4_I3 s4_C4x6)) (LN (LN (LN (LL s4_B s4_W s4_I3 s4_C4x7) (LL s4_B s4_W s4_I3 s4_C4x8)) (LL s4_B s4_W s4_I3 s4_C4x9)) (LL s4_B s4_W s4_I3 s4_C4x10)))) (LN (LL s4_B s4_W s4_I3 s4_C4x11) (LN (LL s4_B s4_W s4_I3 s4_C4x12) (LL s4_B s4_W s4_I3 s4_C4x13))))
noncomputable def s4_G5x0:=[([w63,w0,w67,w1,w2,w4],[4,5,9,2,10,6,16,1,15,25,48]),([w61,w0,w74,w1,w2,w4],[3,4,6,7,17,15,10,16,2,14,18,48]),([w0,w3,w1,w2,w307,w4],[2,6,3,13,7,9,8,12,14,4]),([w0,w3,w1,w2,w322,w4],[2,1,3,5,7,8,12,10,25,44,4,9,69]),([w0,w3,w11,w2,w4,w31],[6,13,2,14,7,10,23,3,11,21,9,5,4,8,52]),([w0,w3,w11,w2,w6,w7],[6,13,9,3,2,21,14,11,15,5,4,0]),([w33,w0,w3,w11,w2,w4],[6,9,13,3,4,5,2,7,14,21,10,11,23,48]),([w0,w3,w1,w12,w13,w7],[1,7,4,6,3,9,17,14,52,16,12,50]),([w10,w0,w16,w1,w2,w4],[2,7,10,13,3,4,8,19,6,5,16,49,0])]
noncomputable def s4_G5x1:=[([w108,w0,w3,w25,w2,w4],[2,13,4,1,10,16,8,5,18,14,27,9,49]),([w35,w0,w3,w1,w127,w4],[12,1,5,9,11,13,6,3,26,10,14,8,7,51]),([w0,w3,w1,w2,w310,w4],[2,6,3,13,7,5,9,12,16,4]),([w43,w0,w3,w2,w4,w6],[12,1,23,6,5,7,3,4,14,13,15,8,67]),([w0,w3,w1,w2,w141,w7],[2,6,1,14,9,16,7,21,8,27,50,4]),([w82,w3,w1,w12,w4,w7],[1,3,14,2,15,12,6,13,25,21,16,4,9,5,50]),([w0,w3,w1,w2,w324,w4],[2,1,3,9,7,12,66,18,13,14,4,5,49]),([w21,w0,w16,w1,w2,w4],[2,5,1,3,4,11,8,7,6,18,12,17,9,144,131,0]),([w20,w0,w17,w1,w2,w4],[2,4,1,3,5,11,10,8,6,18,13,15,145,126,0]),([w9,w0,w18,w1,w2,w4],[2,1,15,9,20,8,4,3,51,7,0]),([w19,w0,w18,w1,w2,w4],[2,3,1,4,14,17,11,16,6,25,12,7,9,8,141,124,0]),([w10,w0,w18,w1,w2,w7],[2,20,6,7,3,9,17,4,49,48])]
noncomputable def s4_G5x2:=[([w119,w0,w3,w1,w2,w30],[16,1,4,2,13,15,7,14,18,3,5,27,51]),([w0,w23,w1,w2,w4,w28],[4,2,6,3,13,16,15,1,10,12,5,8,48,0]),([w0,w3,w1,w2,w321,w4],[1,3,8,5,6,7,11,12,9,2,10,51,48]),([w8,w9,w0,w3,w5,w4],[2,3,5,11,8,7,10,48,17,13,9,50]),([w189,w0,w3,w1,w2,w4],[20,10,5,2,8,4,9,6,1,13,7,50,49]),([w0,w17,w1,w2,w70,w4],[19,3,5,16,10,14,8,15,12,1,17,4,50]),([w157,w0,w3,w1,w2,w4],[19,3,4,16,7,15,6,17,14,1,5,51,50]),([w0,w254,w3,w1,w2,w4],[11,14,15,3,4,16,8,6,5,1,42,7,64]),([w0,w244,w3,w1,w2,w4],[11,3,10,5,4,8,2,1,43,13,9,51,57])]
noncomputable def s4_G5x3:=[([w62,w65,w3,w1,w2,w4],[14,5,7,6,9,1,48,18,8]),([w62,w0,w68,w1,w2,w4],[3,8,6,14,1,9,5,12,2,7,18,48]),([w8,w14,w65,w1,w2,w4],[1,14,5,11,7,9,48,8]),([w0,w3,w11,w12,w5,w4],[1,3,5,8,7,6,17,52,12,2,13,9,50]),([w76,w34,w0,w3,w2,w4],[6,13,10,5,7,3,2,9,11,26,27,45,21,23,59,51]),([w0,w3,w1,w2,w320,w4],[1,3,8,14,9,6,11,7,12,2,15,49,48]),([w54,w0,w3,w1,w2,w12],[8,3,6,5,1,7,4,17,14,12,9,34,2,10]),([w0,w3,w126,w2,w4,w6],[2,6,13,15,14,12,5,10,3,23,26,8,49]),([w0,w3,w124,w2,w5,w4],[2,6,13,7,5,16,9,21,3,50,4,27]),([w0,w3,w2,w40,w4,w6],[2,17,12,1,3,7,5,11,16,4,15,14,8,55]),([w8,w71,w0,w1,w5,w4],[2,5,11,8,6,10,13,1,17,4,14]),([w8,w73,w0,w1,w4,w7],[2,14,3,16,6,15,1,13,17,4,5]),([w32,w0,w3,w1,w2,w31],[11,6,1,2,9,5,7,12,14,27,28,50])]
noncomputable def s4_G5x4:=[([w54,w0,w3,w1,w2],[16,8,13,14,15,3,4,5,6,19,7,1,9,12,10]),([w0,w3,w1,w2,w51,w13],[1,3,4,8,10,14,13,22,9,16,2,30,15,52]),([w33,w0,w3,w1,w2,w13],[6,7,1,8,4,16,9,5,24,10,23,2,26,48,49]),([w0,w240,w3,w1,w2,w4],[6,8,3,13,14,4,15,11,2,47,7,49,61]),([w0,w243,w3,w1,w2,w4],[1,3,10,8,6,5,4,2,12,45,9,51,59]),([w0,w3,w1,w2,w4,w142],[2,4,6,14,10,16,1,8,9,27,5,51,48]),([w80,w3,w1,w12,w5,w4],[1,5,8,16,10,12,6,25,2,4,24,7,14,50]),([w0,w3,w1,w2,w139,w6],[1,6,12,10,5,21,15,16,8,14,3,28,51]),([w0,w3,w1,w2,w315,w4],[1,11,3,8,6,5,10,4,14,2,15,50]),([w0,w3,w1,w2,w50,w13],[1,3,4,8,7,15,13,22,5,16,2,14,29,52]),([w0,w3,w1,w2,w13,w31],[1,6,16,9,14,7,24,8,5,23,2,3,4,52]),([w0,w3,w1,w2,w316,w4],[1,11,3,8,6,9,7,12,5,4])]
noncomputable def s4_G5x5:=[([w36,w0,w3,w2,w4,w142],[2,1,10,6,4,11,8,9,27,14,5,49]),([w0,w3,w1,w2,w4,w140],[1,11,3,15,6,7,5,12,8,28,9,50,48]),([w63,w0,w3,w2,w5,w4],[9,8,2,6,1,7,12,16,50,11,13,4]),([w63,w0,w3,w2,w4,w6],[4,15,2,6,17,14,16,12,49,11,13,8]),([w77,w0,w1,w2,w27,w4],[8,1,2,6,12,5,3,7,9,11,14,15,69,0]),([w0,w3,w1,w2,w28,w7],[6,1,2,9,3,21,15,5,16,11,7,8,4,50,0]),([w0,w24,w1,w2,w4,w29],[3,1,12,4,14,16,6,13,7,2,9,8,48,0]),([w0,w3,w1,w2,w4,w343],[1,3,4,6,7,5,8,15,2,9,50,48]),([w0,w24,w1,w2,w4,w13],[6,3,4,7,15,13,8,16,37,2,14,9,48,66,0]),([w0,w3,w1,w2,w328,w4],[2,6,5,1,16,9,12,3,7,13,14,15,49,48,61,0]),([w221,w0,w3,w1,w2,w4],[1,14,5,15,3,4,8,13,6,11,7]),([w10,w33,w0,w3,w1,w2],[11,7,2,4,5,9,13,17,1,3,10,12,26,49])]
noncomputable def s4_G5x6:=[([w184,w0,w3,w1,w2,w4],[1,4,8,9,10,13,11,2,5,12,7,50,49]),([w9,w44,w0,w3,w2,w4],[3,2,4,5,20,9,8,14,1,48,6,31,17]),([w32,w0,w3,w1,w12,w4],[6,14,17,4,8,7,12,15,10,24,5,1,21,2]),([w34,w0,w3,w1,w12,w4],[6,5,17,4,3,9,12,10,15,21,7,2,24,48]),([w58,w0,w3,w2,w12,w4],[3,6,8,14,5,4,17,12,7,1,34,2,10,9]),([w0,w3,w1,w285,w2,w4],[2,6,5,4,16,13,15,3,7,14,27,49,61]),([w0,w3,w1,w2,w4,w344],[1,3,4,6,10,9,8,14,2,5,51,48]),([w9,w57,w0,w3,w2,w4],[3,2,4,22,15,5,7,1,48,6,30,10,17]),([w152,w0,w3,w1,w2,w4],[6,3,4,1,7,10,11,16,13,14,15,2,5]),([w0,w23,w1,w2,w4,w13],[6,3,4,10,14,13,8,16,37,2,15,5,48,68,0]),([w0,w3,w1,w288,w2,w4],[2,6,10,5,12,13,9,1,16,7,3,26,50,67]),([w222,w0,w3,w1,w2,w4],[1,15,9,14,4,3,8,13,6,11,10]),([w216,w0,w3,w1,w2,w4],[6,14,5,1,8,10,4,3,2,9]),([w215,w0,w3,w1,w2,w4],[6,7,10,5,1,8,3,4,2,15]),([w10,w0,w17,w1,w2,w6],[2,6,10,4,5,11,13,19,3,49,48]),([w45,w0,w3,w2,w4,w6],[6,13,4,10,5,3,7,2,14,16,11,8,49,0]),([w0,w16,w3,w2,w4,w6],[2,4,10,5,3,7,19,16,1,14,6,8,49,0]),([w46,w0,w3,w2,w5,w4],[6,8,1,5,10,3,14,2,7,11,12,4,50,0]),([w0,w17,w3,w2,w5,w4],[2,5,8,10,3,14,19,12,1,7,6,4,50,0])]
noncomputable def s4_G5x7:=[([w9,w0,w15,w2,w5,w4],[9,8,18,6,7,17,1,11,20,13,2,4,48,0]),([w63,w66,w3,w1,w2,w4],[15,9,5,6,10,1,48,25,17]),([w61,w64,w3,w1,w2,w4],[7,10,14,6,15,13,48,18,3]),([w9,w14,w0,w2,w5,w4],[6,9,8,7,1,2,17,3,12,11,16,4,48]),([w0,w3,w2,w27,w4,w6],[6,13,2,14,4,12,5,7,11,23,15,3,8,49,0]),([w46,w3,w1,w2,w4,w28],[1,10,2,3,5,6,8,4,12,11,16,36,15,41,50]),([w58,w0,w3,w2,w4,w29],[6,7,12,8,3,13,16,9,14,2,10,5,51,0]),([w0,w255,w3,w1,w2,w4],[2,14,5,15,3,4,8,11,6,1,13,7,49]),([w58,w0,w3,w2,w4,w13],[3,4,6,7,1,8,10,16,14,37,2,13,15,5]),([w21,w0,w3,w1,w40,w4],[2,5,11,3,1,4,8,7,31,15,17,9,131,55]),([w21,w0,w3,w38,w2,w4],[2,5,3,1,4,11,7,8,31,14,12,17,9,144,95]),([w20,w0,w3,w48,w2,w4],[2,4,3,1,5,11,10,8,7,30,12,13,15,145,57]),([w20,w0,w3,w1,w39,w4],[2,11,5,3,1,4,8,10,7,9,13,15,50,0]),([w9,w0,w3,w2,w6,w7],[2,3,9,14,17,12,11,15,5,6,1,4,0]),([w19,w0,w3,w1,w49,w4],[2,3,11,9,8,7,1,17,10,29,14,141,105]),([w10,w0,w3,w1,w49,w7],[2,3,7,8,10,11,13,17,1,50])]
noncomputable def s4_G5x8:=[([w0,w3,w1,w2,w330,w4],[2,8,1,11,4,5,3,7,12,17,6,14,15,9,48,49,0]),([w0,w3,w1,w2,w103,w6],[1,11,4,10,5,16,13,19,8,51,3,48]),([w0,w67,w3,w2,w4,w6],[2,4,10,5,3,13,14,25,12,16,1,7,15,8,121,51,48]),([w56,w0,w3,w1,w11,w4],[4,6,8,15,5,1,3,13,9,2,10,33,12,7]),([w0,w256,w3,w1,w2,w4],[2,15,9,14,4,3,8,11,6,1,13,10,49]),([w0,w246,w3,w1,w2,w4],[2,14,5,10,3,4,8,11,6,13,1,9,51]),([w47,w3,w1,w2,w4,w29],[6,7,12,13,3,16,9,2,11,8,14,40,41,50]),([w0,w245,w3,w1,w2,w4],[2,7,10,5,3,8,4,11,6,13,1,15,51]),([w0,w3,w1,w2,w309,w4],[2,13,14,9,8,17,7,12,16,11,4]),([w0,w66,w3,w2,w4,w6],[1,4,6,10,11,22,14,17,15,2,7,8,49,48]),([w9,w0,w3,w38,w2,w4],[2,3,4,5,11,9,1,14,12,17,13,31,48,16]),([w20,w0,w3,w2,w5,w4],[2,17,3,10,11,5,7,1,14,6,9,12,16,4,50,0]),([w9,w0,w3,w48,w2,w4],[2,3,4,15,5,11,7,16,1,13,30,48,17,10]),([w9,w0,w3,w1,w39,w4],[2,4,5,11,15,9,3,1,13,7,16,32,17,10]),([w19,w0,w3,w37,w2,w4],[2,3,1,4,14,11,17,16,10,5,12,7,9,8,51,0]),([w10,w0,w3,w1,w39,w4],[2,3,4,11,7,10,8,1,5,16,13,39,14,15]),([w10,w0,w3,w37,w2,w4],[2,3,4,7,10,11,8,1,5,16,13,39,14,15]),([w33,w0,w3,w1,w6,w7],[11,1,4,5,2,6,15,17,7,49,50])]
noncomputable def s4_G5x9:=[([w108,w0,w3,w1,w2,w4],[13,10,2,14,1,4,16,8,5,18,27,9,52,51]),([w117,w0,w3,w1,w26,w4],[12,1,5,2,9,13,17,7,18,16,3,10,26,51]),([w117,w0,w3,w1,w2,w4],[1,9,2,10,5,12,13,7,18,16,3,17,26,52,50]),([w119,w0,w3,w1,w2,w4],[1,15,2,5,4,16,13,3,14,18,7,27,52,49]),([w0,w3,w2,w5,w4,w28],[6,13,2,7,5,16,10,3,21,11,4,8,9,50,0]),([w9,w0,w3,w12,w5,w4],[9,3,8,10,12,20,7,17,48,6,5,2,1,0]),([w8,w55,w0,w3,w1,w4],[4,12,3,22,14,8,10,13,48,6,29,7,1]),([w21,w0,w3,w2,w4,w6],[2,4,11,5,3,1,14,17,7,6,15,12,16,8,49,0]),([w9,w0,w3,w1,w2,w41],[2,4,11,15,5,9,3,1,13,7,32,17,10]),([w10,w0,w3,w1,w2,w51],[2,3,4,11,10,8,9,17,1,30,13,48,15]),([w33,w0,w3,w1,w4,w31],[11,1,2,5,7,17,14,6,9,16,26,28,50])]
noncomputable def s4_G5x10:=[([w9,w0,w15,w2,w4,w6],[15,4,18,6,14,17,1,11,22,13,2,8,48,0]),([w9,w14,w0,w2,w4,w6],[6,15,4,14,1,2,17,3,16,11,8,48]),([w0,w67,w3,w2,w5,w4],[2,5,8,13,7,3,12,9,69,25,16,1,14,4,51,48]),([w8,w0,w3,w11,w5,w4],[5,3,8,7,2,19,10,13,48,6,11,1,9,0]),([w0,w66,w3,w2,w5,w4],[1,8,6,5,11,20,7,9,2,14,4,50,48]),([w21,w0,w3,w1,w2,w41],[2,11,4,3,1,13,5,9,14,15,12,17,7,49,0]),([w20,w0,w3,w1,w2,w51],[2,4,11,3,15,1,13,30,9,10,5,8,126,64]),([w9,w0,w3,w2,w4,w31],[2,10,11,9,7,17,14,3,1,6,12,16,5,4,8,48]),([w10,w0,w3,w1,w2,w50],[2,3,4,11,8,7,5,13,1,29,12,17,14,48]),([w19,w0,w3,w1,w2,w50],[2,3,11,4,1,13,14,5,29,12,17,7,9,8,124,108]),([w10,w8,w0,w3,w1,w7],[11,7,4,2,3,9,14,48,1,17,50]),([w0,w3,w1,w2,w49,w6],[2,13,12,17,8,9,14,11,10,5,3,4,105])]
noncomputable def s4_G5x11:=[([w0,w15,w1,w2,w49,w4],[3,8,11,13,7,9,17,25,2,6,1,14,4,52]),([w0,w3,w92,w2,w5,w4],[2,8,9,1,7,11,20,17,3,13,50,4,48]),([w9,w14,w66,w1,w2,w4],[1,15,9,11,5,10,48,17]),([w10,w14,w64,w1,w2,w4],[7,10,11,13,14,15,48,3]),([w14,w0,w1,w2,w49,w4],[3,9,7,8,1,17,12,2,11,14,4]),([w0,w22,w1,w2,w12,w4],[6,3,8,5,7,1,4,12,34,2,10,9,48,122,0]),([w0,w3,w1,w2,w323,w4],[2,6,3,13,10,5,4,8,19,11,1,15,49,51]),([w120,w0,w3,w2,w5,w4],[2,13,7,9,11,5,17,3,12,1,50,16,4,27,48]),([w33,w0,w3,w5,w4,w6],[11,1,4,14,16,17,10,6,5,9,51,50]),([w0,w3,w1,w2,w325,w4],[2,6,3,13,7,5,12,8,9,4])]
noncomputable def s4_G5x12:=[([w0,w15,w1,w2,w40,w4],[8,3,11,13,17,7,9,18,25,2,5,1,4]),([w14,w0,w1,w2,w40,w4],[3,5,7,1,17,12,16,9,11,4]),([w57,w0,w3,w2,w4,w28],[1,4,2,3,8,6,5,10,7,16,36,15,30,84,0]),([w0,w24,w1,w2,w12,w4],[6,3,8,14,9,1,7,12,34,4,2,15,48,118,0]),([w0,w3,w1,w2,w39,w4],[2,3,1,5,7,17,9,12,11,16,4]),([w0,w3,w1,w2,w312,w4],[2,3,1,5,7,17,9,12,11,16,4])]
noncomputable def s4_G5x13:=[([w0,w3,w1,w2,w103,w7],[1,11,3,7,9,16,17,20,8,50,4,48]),([w155,w0,w3,w1,w2,w4],[10,2,14,4,8,9,3,1,5,25,13,52,51]),([w0,w3,w1,w131,w2,w4],[2,4,8,10,11,9,3,17,13,51,52,0]),([w43,w0,w3,w1,w27,w4],[1,5,12,6,2,9,4,8,15,3,7,40,31,67,0]),([w56,w0,w3,w1,w4],[12,4,1,7,9,6,8,3,10,19,5,15,16,13,14]),([w0,w3,w1,w40,w12,w4],[1,3,4,8,5,7,17,12,15,25,2,31,9,52]),([w187,w0,w3,w1,w2,w4],[9,2,4,5,1,10,16,6,7,18,3,14,17,52,50]),([w188,w0,w3,w1,w2,w4],[15,2,5,4,3,7,8,6,14,18,1,52,49]),([w0,w3,w1,w129,w2,w4],[1,11,3,4,8,7,9,10,16,17,0]),([w55,w0,w3,w1,w13,w7],[1,6,3,7,10,8,15,12,16,49,50]),([w33,w9,w0,w3,w2,w4],[2,9,14,1,7,17,11,5,12,10,6,16]),([w10,w0,w3,w48,w2,w6],[2,4,10,8,7,11,12,17,13,1,51])]
noncomputable def s4_G5x14:=[([w110,w0,w3,w1,w26,w4],[12,13,3,7,16,1,17,5,9,18,8,15,28,49]),([w110,w0,w3,w1,w2,w4],[13,7,2,15,1,3,12,5,8,9,18,17,28,52,50]),([w0,w3,w92,w2,w4,w6],[2,4,15,1,14,11,13,22,3,49,8,48]),([w8,w43,w0,w3,w1,w4],[4,2,3,8,5,19,48,6,31,15,9,12,1,13]),([w156,w0,w3,w1,w2,w4],[7,2,4,3,8,5,15,1,9,18,13,52,50]),([w0,w3,w1,w49,w12,w4],[1,3,4,8,14,9,17,12,10,25,7,2,29,52]),([w118,w0,w3,w2,w4,w6],[2,13,15,14,11,1,3,10,16,49,12,17,26,8,48]),([w10,w0,w3,w2,w5,w6],[2,8,7,11,10,14,5,17,1,12,13,4,0])]
noncomputable def s4_G5x15:=[([w60,w0,w16,w1,w2,w4],[3,4,5,1,6,2,7,8,11,18,12,9,69,48,0]),([w60,w0,w17,w1,w2,w4],[3,4,5,1,6,2,10,8,11,18,12,15,68,48,0]),([w182,w0,w3,w1,w2,w4],[3,1,11,9,7,8,17,12,16,4,14]),([w0,w3,w264,w1,w2,w4],[1,11,3,4,5,6,8,7,10,2,9,52]),([w59,w0,w16,w1,w2,w4],[3,4,8,7,5,10,19,11,2,9,0]),([w0,w3,w265,w1,w2,w4],[1,11,3,8,6,5,10,4,14,2,15,52]),([w59,w0,w17,w1,w2,w4],[3,4,14,15,8,5,19,11,2,10,0]),([w45,w3,w1,w2,w27,w4],[1,5,2,6,12,8,16,11,3,7,9,36,40,50]),([w0,w22,w3,w1,w2,w4],[19,7,10,16,4,5,8,3,1,9]),([w0,w23,w3,w1,w2,w4],[19,14,10,16,3,4,5,8,1,15]),([w0,w3,w1,w134,w4,w7],[2,6,17,14,15,12,7,23,4,26,49,5]),([w46,w3,w1,w2,w13,w6],[6,1,10,4,11,5,16,3,49,52]),([w0,w250,w3,w1,w2,w4],[2,7,10,9,3,8,4,11,6,17,1,14,50]),([w0,w241,w3,w1,w2,w4],[1,3,4,8,6,5,7,10,2,9]),([w9,w0,w3,w2,w51,w6],[2,4,15,11,3,9,17,1,13,49]),([w0,w239,w3,w1,w2,w4],[1,3,4,14,15,8,5,6,2,10])]
noncomputable def s4_G5x16:=[([w60,w0,w18,w1,w2,w4],[3,4,8,1,6,2,7,9,11,25,12,14,66,48,0]),([w59,w0,w18,w1,w2,w4],[3,4,15,14,8,9,20,11,2,7,0]),([w52,w0,w3,w11,w2,w6],[13,6,4,15,9,3,5,16,2,51,49]),([w0,w251,w3,w1,w2,w4],[2,15,9,7,4,3,5,6,17,11,16,1,50]),([w10,w0,w3,w1,w12,w7],[3,4,7,15,12,20,9,17,48,1,2,13,14,0]),([w53,w0,w3,w1,w5,w4],[16,13,21,6,7,15,4,1,10,8,3,5,104]),([w0,w24,w3,w1,w2,w4],[20,7,16,3,9,8,15,4,1,14]),([w0,w74,w3,w1,w2,w7],[2,3,14,1,9,12,8,7,66,18,6,5,4,49,48]),([w9,w0,w16,w2,w5,w4],[2,6,9,8,7,1,11,12,17,18,4,48]),([w0,w238,w3,w1,w2,w4],[1,3,4,15,14,8,9,6,2,7]),([w8,w0,w17,w1,w2,w4],[2,1,14,5,3,8,4,19,50,10,12,0]),([w0,w64,w3,w1,w2,w7],[6,3,13,7,9,11,20,2,14,5,4,50,48]),([w32,w0,w3,w2,w5,w6],[11,6,1,8,7,12,5,15,51,49])]
noncomputable def s4_G5x17:=[([w19,w0,w15,w1,w2,w4],[3,11,4,8,13,6,7,15,1,10,5,2,9,17,14,52,0]),([w10,w0,w15,w1,w2,w7],[7,3,6,9,13,11,20,17,1,2,4,48,0]),([w19,w14,w0,w1,w2,w4],[3,1,12,4,14,6,17,16,10,5,11,7,9,8,52,0]),([w10,w14,w0,w1,w2,w7],[6,7,3,9,2,17,12,13,11,8,4,48]),([w0,w3,w1,w2,w102,w27],[6,2,8,1,12,5,3,7,9,11,59,67,61,0]),([w0,w3,w1,w2,w4,w354],[6,2,3,13,7,5,9,12,16,11,48,59,67,61,0]),([w0,w3,w1,w2,w4,w334],[2,6,3,15,1,12,5,7,8,28,9,67]),([w78,w0,w1,w2,w4,w28],[4,1,2,3,5,6,8,10,16,11,7,15,9,68,0]),([w0,w3,w1,w95,w4,w28],[6,2,4,3,13,16,15,1,10,11,5,8,84,67,61,0]),([w44,w0,w3,w1,w4,w7],[2,1,6,9,12,10,4,3,15,23,13,14,5,59]),([w79,w0,w1,w2,w4,w29],[3,1,12,4,14,16,6,13,7,11,9,8,10,5,66,0]),([w0,w3,w1,w2,w4,w348],[2,6,10,12,5,1,8,15,7,9,48,50,67,0]),([w47,w3,w1,w2,w13,w7],[6,1,7,3,2,9,16,4,49,52]),([w174,w0,w3,w1,w2,w4],[19,3,5,12,8,7,6,1,9,17,10,51,49])]
noncomputable def s4_G5x18:=[([w21,w0,w15,w1,w2,w4],[5,11,4,18,13,10,8,1,6,14,15,2,17,9,0]),([w20,w0,w15,w1,w2,w4],[4,11,8,18,13,10,5,1,6,7,9,2,17,15,0]),([w42,w0,w3,w1,w125,w2],[16,13,4,6,15,11,3,7,27,5,14,51]),([w21,w14,w0,w1,w2,w4],[5,1,12,3,4,6,7,8,14,15,11,17,2,9,52,0]),([w20,w14,w0,w1,w2,w4],[4,1,12,3,5,6,10,8,7,9,11,13,2,15,52,0]),([w52,w0,w3,w1,w2,w13],[8,4,1,6,3,10,14,9,48,15,2,30]),([w0,w3,w1,w2,w6,w29],[1,6,12,5,4,21,14,9,16,2,3,8,10,51,0]),([w0,w3,w91,w2,w4,w29],[1,12,3,4,14,16,6,13,7,11,9,8,59,103,104,0]),([w0,w3,w2,w5,w13,w6],[1,6,7,8,16,24,5,2,4,10,14,0]),([w163,w0,w3,w1,w2,w4],[11,13,7,15,1,16,3,5,55,9,12,17,8]),([w145,w0,w3,w1,w2,w4],[11,3,12,5,7,8,4,6,1,17,9,57,55,64]),([w21,w0,w3,w1,w2,w331],[2,3,1,4,11,5,8,7,6,12,17,9,95,55,64]),([w20,w0,w3,w1,w305,w4],[2,3,1,4,11,5,10,8,6,13,15,57,55,64]),([w20,w0,w3,w1,w2,w7],[2,3,1,9,12,8,15,11,5,6,7,13,17,4,50,0]),([w9,w0,w17,w2,w4,w6],[2,6,15,4,14,1,11,16,18,8,51,48]),([w151,w0,w3,w1,w2,w4],[11,1,10,2,5,8,15,13,6,7,4,9,12,17,50,55]),([w19,w0,w3,w282,w2,w4],[2,3,1,4,11,9,8,7,6,12,17,14,57,105,108]),([w168,w0,w3,w1,w2,w4],[11,1,5,2,4,3,13,9,6,14,15,12,16,17,7,49,64])]
noncomputable def s4_G5x19:=[([w179,w0,w3,w1,w2,w4],[5,2,3,1,7,9,17,12,4,11,8]),([w0,w3,w266,w1,w2,w4],[2,4,8,6,1,9,7,3,15,12,14,52]),([w0,w3,w1,w130,w2,w4],[2,4,8,5,11,15,3,1,13,51,52,0]),([w53,w0,w3,w1,w2,w13],[8,3,1,6,4,7,15,5,48,14,12,29]),([w53,w0,w3,w1,w2,w29],[13,3,16,8,4,14,9,6,5,12,41,7,29,104,0]),([w0,w3,w1,w2,w136,w4],[1,11,3,4,5,7,8,10,16,13,0]),([w57,w0,w3,w2,w13,w6],[1,6,4,10,7,8,14,2,16,49,51]),([w148,w0,w3,w1,w2,w4],[2,1,7,12,9,8,14,17,6,3,10,5,11,13,51,57]),([w109,w0,w3,w1,w2,w7],[12,1,2,7,9,17,8,14,50,11,13,27,4,48]),([w160,w0,w3,w1,w2,w4],[2,13,10,14,1,4,16,8,3,5,11,27,9,57]),([w196,w0,w3,w1,w2,w4],[11,1,15,5,2,4,13,3,14,16,7,27,49,64]),([w32,w8,w0,w3,w1,w4],[2,7,11,14,13,1,10,15,16,5,6]),([w193,w0,w3,w1,w2,w4],[11,1,9,10,2,5,13,7,4,12,16,3,17,26,55])]
noncomputable def s4_G5x20:=[([w10,w0,w15,w1,w2,w6],[10,4,6,5,13,11,19,17,1,2,3,48,0]),([w10,w14,w0,w1,w2,w6],[6,10,4,5,2,13,12,17,11,8,3,48]),([w0,w3,w1,w300,w2,w4],[4,8,6,9,10,1,2,11,5,12,7,50,48]),([w0,w3,w1,w299,w2,w4],[4,8,6,15,5,1,2,11,10,12,14,49,48]),([w46,w3,w11,w2,w4,w6],[1,10,12,14,6,4,5,2,13,15,8,51,52]),([w44,w0,w3,w2,w27,w4],[1,8,2,6,12,5,4,14,3,7,36,31,9,59,0]),([w0,w3,w1,w2,w4,w351],[2,6,7,12,13,14,9,8,1,10,5,48,51,59,0]),([w0,w3,w1,w2,w4,w337],[2,6,4,14,1,16,10,8,9,27,5,59]),([w111,w0,w3,w1,w2,w6],[2,1,5,10,11,13,8,15,51,12,17,3,28,48]),([w0,w3,w1,w5,w4,w50],[2,13,16,1,4,15,7,11,3,5,10,8,108]),([w19,w0,w3,w1,w2,w6],[2,11,4,13,5,17,8,9,14,6,10,12,3,51,0]),([w10,w0,w3,w1,w2,w31],[2,11,9,13,7,5,17,8,12,14,1,3,4,48]),([w34,w0,w3,w2,w4,w31],[2,1,10,7,6,9,12,13,14,11,16,5,26,27,50]),([w0,w3,w1,w319,w4,w6],[1,11,10,6,21,5,4,24,13,151,7,15])]
noncomputable def s4_G5x21:=[([w0,w3,w1,w127,w2,w4],[2,8,6,10,12,9,1,5,7,3,26,50,48]),([w0,w3,w1,w125,w2,w4],[2,4,6,5,16,13,15,3,10,1,14,27,49,48]),([w44,w0,w3,w11,w2,w4],[3,8,6,4,13,9,10,14,48,5,12,31]),([w57,w0,w3,w11,w2,w4],[3,4,6,8,13,15,5,7,48,10,16,30]),([w45,w3,w11,w2,w5,w4],[1,5,16,7,6,8,2,9,4,51,52]),([w54,w0,w3,w1,w2,w27],[6,5,2,4,8,1,12,9,16,7,3,14,15,49,0]),([w52,w0,w3,w1,w2,w28],[13,4,16,8,3,5,15,9,2,1,6,41,10,30,61,0]),([w8,w0,w3,w1,w13,w7],[3,4,14,9,16,22,15,1,48,6,2,13,7,0]),([w0,w74,w3,w1,w2,w6],[2,15,4,1,5,12,8,10,68,18,6,9,3,49,48]),([w0,w3,w1,w132,w5,w4],[1,12,10,5,6,16,7,17,9,4,21,3,28,51]),([w8,w34,w0,w3,w1,w4],[11,5,16,3,4,9,1,13,15,10,2,6,7]),([w0,w64,w3,w1,w2,w6],[6,4,17,10,5,11,19,2,15,9,3,51,48]),([w34,w0,w3,w2,w6,w7],[2,1,12,6,3,9,14,13,10,49,51]),([w0,w242,w3,w1,w2,w4],[6,4,3,5,1,7,9,2,11,16,46,13,50,67])]
noncomputable def s4_G5x22:=[([w58,w0,w3,w2,w4],[2,3,1,10,5,6,8,4,7,12,9,14,19,16,13,15])]
noncomputable def s4_G5x23:=[([w10,w52,w0,w3,w1,w2],[8,2,3,4,10,19,48,1,30,9,15,16,17,13]),([w0,w22,w1,w2,w4],[2,6,7,10,5,3,8,4,1,12,9,19,16,13,122,69,0]),([w0,w23,w1,w2,w4],[2,6,14,10,5,3,4,8,1,12,15,19,16,13,68,121,0]),([w0,w3,w37,w2,w4],[2,1,3,10,5,4,8,7,12,13,11,9,16,17,14,15,0]),([w170,w0,w3,w1,w2,w4],[11,1,3,9,6,8,7,12,4,14]),([w0,w3,w272,w1,w2,w4],[6,7,4,8,19,3,5,10,18,2,14,15,9,69,52,51,49,0]),([w0,w3,w275,w1,w2,w4],[6,14,4,8,19,3,10,5,18,2,7,9,15,68,52,50,49,0]),([w0,w3,w1,w314,w4,w6],[2,6,10,11,1,5,4,16,13,146,7,15])]
noncomputable def s4_G5x24:=[([w0,w24,w1,w2,w4],[2,6,7,15,9,20,8,3,4,1,14,16,13,66,118,0]),([w171,w0,w3,w1,w2,w4],[11,1,3,8,6,9,7,12,4,5]),([w9,w0,w3,w40,w5,w4],[2,3,15,9,11,5,1,17,13,16,50]),([w0,w3,w1,w38,w4,w7],[2,13,16,1,4,10,9,11,3,14,15,5,95]),([w8,w0,w3,w37,w2,w4],[2,3,8,14,5,11,4,17,10,12,1,35,7,9]),([w47,w0,w3,w1,w2,w6],[6,1,4,15,14,8,9,12,5,11,2,3,51,0]),([w0,w3,w278,w1,w2,w4],[6,3,15,8,20,7,4,9,25,2,10,5,14,66,52,51,49,0])]
noncomputable def s4_G5x25:=[([w0,w3,w1,w2,w4,w350],[2,4,1,11,5,10,8,13,6,7,15,9,48,50,0]),([w166,w0,w3,w1,w2,w4],[5,2,6,1,12,8,3,7,9,11,14,15,69,49,0]),([w149,w0,w3,w1,w2,w4],[4,2,6,3,13,16,15,11,7,9,1,10,5,8,68,50,0]),([w206,w0,w3,w1,w2,w4],[5,7,3,8,10,4,2,11,19,1,9]),([w207,w0,w3,w1,w2,w4],[10,14,3,4,5,8,2,11,19,1,15]),([w56,w0,w3,w1,w4,w28],[6,10,2,5,4,8,1,16,15,12,7,9,50,0]),([w180,w0,w3,w1,w2,w4],[1,7,2,9,6,8,14,12,16,4]),([w55,w0,w3,w1,w12,w4],[4,3,1,8,14,9,6,10,50,7,16,17,29]),([w0,w3,w1,w2,w137,w4],[12,3,8,7,11,5,4,13,17,50,52,0]),([w173,w0,w3,w1,w2,w4],[14,2,9,3,4,10,8,6,15,18,1,52,49]),([w8,w0,w3,w1,w40,w4],[2,3,4,8,11,5,15,1,17,31,13,48,9]),([w8,w0,w3,w1,w2,w41],[2,3,8,11,14,5,4,17,10,12,1,35,7,9]),([w0,w273,w1,w2,w5,w4],[1,11,5,6,8,18,25,9,172,7,15]),([w235,w0,w3,w1,w2,w4],[11,3,4,5,2,8,7,6,14,15,12,1,17,9,52,49,0]),([w223,w0,w3,w1,w2,w4],[6,7,10,5,1,8,3,4,2,9]),([w0,w259,w3,w1,w2,w4],[19,7,10,16,4,5,8,3,1,9]),([w0,w276,w1,w2,w4,w6],[1,11,4,6,10,18,5,22,13,149,7,15]),([w234,w0,w3,w1,w2,w4],[11,3,4,5,2,10,8,6,7,9,1,13,15,52,50,0]),([w46,w0,w3,w1,w2,w7],[6,1,3,14,15,8,5,2,9,11,12,4,50,0]),([w0,w17,w3,w1,w2,w7],[2,3,14,15,8,5,19,12,1,9,6,4,50,0])]
noncomputable def s4_G5x26:=[([w146,w0,w3,w1,w2,w4],[3,2,6,13,7,9,8,12,11,10,5,14,66,51,0]),([w61,w0,w3,w1,w2,w7],[3,7,2,6,13,9,12,50,11,1,4]),([w208,w0,w3,w1,w2,w4],[7,15,4,3,9,8,2,11,20,1,14]),([w172,w0,w3,w1,w2,w4],[5,2,3,8,4,15,7,6,10,25,1,52,51]),([w54,w0,w3,w1,w11,w2],[8,6,4,9,1,10,3,13,15,2,5,33,12,7]),([w55,w0,w3,w1,w4,w29],[1,3,12,4,8,6,9,7,10,16,40,14,29,103,0]),([w0,w3,w1,w2,w41],[2,1,7,10,8,11,4,5,3,13,9,12,17,14,15,0]),([w0,w3,w1,w39,w4],[2,1,7,4,5,11,8,3,15,13,16,17,10,14,9,0]),([w8,w0,w3,w1,w49,w4],[2,3,4,14,8,11,10,13,17,29,16,1,7,48]),([w0,w249,w3,w1,w2,w4],[11,7,4,9,3,8,12,1,5,44,17,50,55]),([w233,w0,w3,w1,w2,w4],[11,3,4,8,2,9,7,6,10,5,12,1,17,14,52,51,0])]
noncomputable def s4_G5x27:=[([w61,w0,w3,w1,w2,w6],[10,4,2,6,17,5,12,51,11,1,3]),([w0,w3,w38,w11,w2,w4],[1,3,4,8,9,10,13,2,14,18,11,5,31,52]),([w0,w3,w48,w11,w2,w4],[1,3,4,8,15,5,13,2,7,18,11,10,30,52]),([w0,w22,w1,w2,w27,w4],[8,2,6,1,12,5,3,7,9,16,48,0]),([w0,w22,w1,w11,w2,w4],[6,4,8,9,10,1,3,33,2,12,5,7,48,69,0]),([w0,w23,w1,w11,w2,w4],[6,4,8,15,5,1,3,33,2,12,10,14,48,121,0]),([w0,w18,w3,w1,w2,w6],[2,20,15,4,14,8,9,1,5,6,3,51,0]),([w43,w0,w3,w11,w5,w4],[1,5,15,3,10,6,9,8,13,12,2,51,50]),([w56,w0,w3,w1,w2,w4],[2,1,3,5,6,7,9,12,4,16,13]),([w177,w0,w3,w1,w2,w4],[1,5,6,12,9,2,3,7,4,16,13]),([w32,w0,w3,w1,w2,w83],[2,7,10,11,13,8,14,17,42,4,12,1,27,28,48,49,64])]
noncomputable def s4_G5x28:=[([w35,w0,w3,w1,w4,w140],[12,1,7,6,3,11,5,8,28,15,9,49]),([w43,w0,w3,w1,w12,w4],[4,5,1,3,8,6,7,15,50,9,2,17,31]),([w10,w53,w0,w3,w1,w2],[8,20,3,7,16,4,5,13,48,1,29,14,17]),([w169,w0,w3,w1,w2,w4],[1,3,8,5,6,7,17,11,12,9,2,10,51,49]),([w55,w0,w3,w1,w2,w6],[12,1,6,16,14,9,8,5,4,21,10,3,103]),([w114,w0,w3,w1,w4,w7],[12,17,14,15,2,1,4,7,16,49,11,13,26,5,48]),([w220,w0,w3,w1,w2,w4],[6,15,9,1,7,4,3,5,11,16,2,13]),([w116,w0,w3,w1,w5,w4],[2,17,10,5,11,13,4,9,1,51,16,3,28,48])]
noncomputable def s4_G5x29:=[([w0,w3,w1,w2,w4,w353],[1,11,3,12,9,7,8,17,6,14,10,5,48,51,0]),([w0,w3,w1,w128,w2,w4],[1,11,3,8,4,14,9,12,17,48,50,0]),([w56,w0,w3,w1,w4,w13],[4,3,6,7,15,1,8,10,16,37,2,13,14,5]),([w86,w32,w0,w3,w1,w2],[6,1,7,10,8,16,14,2,27,28,47,4,23,24,52,61,49]),([w34,w0,w3,w69,w2,w4],[12,7,9,11,10,1,3,5,17,43,16,6,26,27,57,51]),([w219,w0,w3,w1,w2,w4],[6,7,10,13,3,9,8,4,11,14]),([w0,w279,w1,w2,w4,w7],[2,6,3,13,7,25,9,22,14,154,10])]
noncomputable def s4_G5x30:=[([w113,w0,w3,w1,w2,w4],[1,5,2,7,8,12,17,4,10,18,13,26,9,52,51]),([w232,w0,w3,w1,w2,w4],[12,6,7,13,3,9,2,162,16,14,49]),([w0,w3,w12,w5,w4,w6],[1,14,4,12,10,24,6,17,2,5,7,8,0]),([w75,w33,w0,w3,w1,w4],[6,17,7,5,10,4,12,9,2,26,28,46,21,24,67,50]),([w35,w0,w3,w1,w5,w4],[11,6,10,5,1,8,19,51,2,9,3]),([w0,w3,w1,w2,w308,w4],[2,6,3,9,17,16,4,14,1,12,7,15,28,61]),([w0,w3,w1,w301,w2,w4],[2,1,4,5,10,8,12,18,43,7,3,9,69,51]),([w45,w3,w1,w12,w5,w4],[6,5,8,16,10,1,12,7,3,50,52]),([w47,w3,w1,w12,w4,w7],[6,7,2,15,13,3,9,12,14,8,50,52]),([w0,w3,w1,w302,w2,w4],[2,1,4,5,10,8,12,68,18,3,15]),([w8,w0,w3,w1,w4,w31],[2,11,5,7,10,13,14,4,1,6,9,16,3,8,48]),([w0,w3,w1,w2,w5,w41],[2,13,5,11,8,17,12,9,64,7,4,0])]
noncomputable def s4_G5x31:=[([w35,w0,w3,w1,w4,w6],[12,1,10,6,4,5,19,15,22,13,111,3]),([w0,w3,w1,w2,w4,w335],[2,13,4,7,15,1,14,12,16,11,8]),([w0,w3,w1,w2,w4,w349],[2,13,4,10,5,12,1,11,16,14,3,15,8,50,48,95]),([w58,w0,w3,w2,w4,w7],[2,1,7,6,12,9,3,14,16,13,15,5,59]),([w8,w0,w15,w1,w5,w4],[5,8,6,10,13,11,19,1,17,2,3,48,0]),([w62,w0,w3,w1,w5,w4],[5,8,2,6,1,10,16,51,11,17,3]),([w8,w14,w0,w1,w5,w4],[6,5,8,10,1,2,13,4,12,11,3,48]),([w0,w68,w3,w1,w5,w4],[2,9,8,7,4,17,10,16,18,1,15,5,3,122,50,48]),([w0,w65,w3,w1,w5,w4],[1,8,6,5,10,11,19,2,15,9,3,51,48]),([w8,w0,w3,w1,w6,w7],[2,4,5,11,15,13,14,9,6,1,3,0])]
noncomputable def s4_G5x32:=[([w0,w15,w1,w2,w4,w50],[3,4,11,13,15,1,14,22,2,7,6,17,8,52]),([w14,w0,w1,w2,w4,w50],[3,4,14,15,1,13,12,16,11,7,8]),([w44,w0,w3,w12,w5,w4],[1,8,5,14,4,6,7,17,2,12,50,51]),([w0,w3,w5,w6,w7],[2,1,6,14,7,10,11,12,50,49,51,0])]
noncomputable def s4_G5x33:=[([w115,w0,w3,w1,w2,w4],[1,14,2,9,3,17,16,4,15,18,12,7,28,52,49]),([w230,w0,w3,w1,w2,w4],[2,6,5,1,8,7,11,12,165,9,51]),([w231,w0,w3,w1,w2,w4],[2,6,10,5,1,4,11,163,16,13,15,49]),([w0,w15,w1,w2,w4,w51],[4,3,11,13,1,14,15,18,22,2,10,17,5]),([w35,w0,w3,w1,w4,w7],[11,6,7,15,13,3,22,14,49,2,5]),([w14,w0,w1,w2,w4,w51],[3,4,14,15,1,13,12,16,11,10,5]),([w0,w3,w1,w2,w311,w4],[2,6,7,5,12,17,9,1,16,4,26,10,50,59]),([w0,w3,w1,w2,w4,w352],[2,3,1,7,9,12,17,11,16,14,15,4,5,51,48,55]),([w0,w3,w1,w2,w4,w41],[2,3,1,4,14,15,16,13,11,7,5]),([w0,w3,w1,w2,w4,w338],[2,3,1,10,14,17,15,16,11,12,5]),([w34,w0,w3,w5,w4,w7],[2,1,16,3,15,13,6,7,9,5,50,51])]
noncomputable def s4_G5x34:=[([w8,w0,w15,w1,w4,w7],[14,3,6,15,13,11,22,1,17,2,5,48,0]),([w62,w0,w3,w1,w4,w7],[3,14,2,6,13,15,16,49,11,17,5]),([w8,w14,w0,w1,w4,w7],[6,14,3,15,1,2,16,13,11,4,5,48]),([w0,w68,w3,w1,w4,w7],[2,3,7,9,4,17,15,16,18,1,10,14,5,118,50,48]),([w0,w3,w1,w5,w4,w29],[1,12,7,8,6,10,9,16,21,2,3,51,5,0]),([w0,w3,w1,w2,w98,w4],[1,11,4,14,24,5,6,21,13,147,49,52,50,0]),([w0,w65,w3,w1,w4,w7],[1,3,6,7,11,22,15,13,14,2,10,5,49,48]),([w8,w0,w3,w5,w4,w6],[2,4,14,11,5,7,10,1,6,16,13,8,0])]
noncomputable def s4_G5x35:=[([w52,w0,w3,w2,w5,w4],[16,13,6,21,7,9,14,3,10,5,4,61]),([w0,w3,w1,w27,w4,w7],[6,2,3,15,13,23,7,9,11,14,49,5,0]),([w0,w18,w1,w69,w2,w4],[20,4,9,16,7,15,8,14,2,1,13,3,51]),([w32,w9,w0,w3,w2,w4],[2,10,7,17,14,1,11,15,16,5,6,12]),([w32,w0,w3,w1,w5,w7],[11,6,1,8,10,2,9,14,7,50,49])]
noncomputable def s4_G5x36:=[([w113,w0,w3,w25,w2,w4],[2,1,8,12,5,17,13,4,10,18,7,26,9,50]),([w87,w0,w3,w1,w2,w4],[11,1,8,6,5,2,12,7,9,3,4,89]),([w85,w0,w3,w1,w2,w4],[11,1,4,6,10,5,2,3,8,16,13,14,15,110]),([w42,w0,w3,w1,w2,w133],[16,13,3,14,11,6,4,10,17,9,28,15,50]),([w32,w0,w3,w11,w2,w4],[6,15,13,3,8,10,2,14,7,23,5,1,11,21]),([w0,w22,w1,w2,w5,w4],[2,6,5,1,8,12,16,9,69,7,4]),([w106,w47,w3,w1,w2,w4],[6,7,13,3,9,12,16,4,8,14,40,15,0]),([w9,w71,w0,w2,w5,w4],[2,9,8,11,6,7,17,1,12,13,3,15]),([w0,w3,w1,w93,w2,w4],[2,6,3,15,17,16,9,12,1,164,49,51,48,0]),([w0,w3,w1,w39,w4,w6],[2,13,4,11,10,1,16,15,55,14,8,0]),([w82,w3,w1,w2,w4,w29],[1,3,12,34,9,16,6,2,11,25,21,13,7,14,15,10,5,0]),([w0,w3,w1,w304,w2,w4],[2,6,4,17,16,10,5,8,3,9])]
noncomputable def s4_G5x37:=[([w0,w3,w1,w293,w2,w4],[2,4,8,6,1,9,7,3,15,12,14,51]),([w154,w0,w3,w1,w2,w4],[11,1,3,4,14,15,16,6,13,10,8]),([w186,w0,w3,w1,w2,w4],[11,1,4,8,6,5,10,2,3,9]),([w185,w0,w3,w1,w2,w4],[11,1,4,8,6,5,10,2,3,15]),([w0,w3,w1,w2,w329,w4],[2,13,5,8,12,17,16,7,9,11,3,4,57,49,48]),([w0,w23,w1,w2,w4,w6],[2,6,4,1,12,10,5,68,13,3,15])]
noncomputable def s4_G5x38:=[([w87,w36,w0,w3,w2,w4],[11,1,5,6,8,2,10,4,7,20,9,89]),([w85,w36,w0,w3,w2,w4],[11,1,10,6,4,2,5,8,14,22,17,15,110]),([w84,w0,w3,w1,w2,w4],[11,1,3,6,7,9,12,4,5,16,13,14,15,113]),([w42,w0,w3,w1,w2,w7],[11,6,9,3,13,7,20,50,2,14,4]),([w9,w72,w0,w2,w4,w6],[2,15,4,11,6,14,1,17,16,13,3,9]),([w153,w0,w3,w1,w2,w4],[11,1,3,4,15,14,16,6,13,7,5]),([w0,w3,w1,w2,w97,w4],[2,6,4,14,13,5,12,16,1,161,49,48,50,0])]
noncomputable def s4_G5x39:=[([w42,w0,w3,w1,w2,w5],[16,13,5,6,8,19,10,7,9,20,17,3,114]),([w42,w0,w3,w1,w2,w6],[11,6,5,4,17,10,19,51,2,15,3]),([w0,w3,w1,w2,w4,w333],[2,6,3,13,14,15,4,16,7,8]),([w112,w45,w3,w1,w2,w4],[1,5,6,8,2,12,36,7,9,3,4,0]),([w107,w46,w3,w1,w2,w4],[1,10,6,4,5,2,16,3,8,13,36,14,15,0]),([w0,w24,w1,w2,w4,w7],[2,6,3,13,7,12,9,66,14,4])]
noncomputable def s4_G5x40:=[([w115,w0,w3,w1,w2,w30],[16,1,3,17,14,12,7,15,18,4,9,28,50]),([w0,w3,w88,w1,w2,w4],[11,6,7,10,5,8,19,166,18,20,1,9,52,51,0]),([w0,w3,w89,w1,w2,w4],[11,6,14,10,5,4,19,167,18,22,1,15,52,49,0]),([w0,w3,w1,w2,w4,w336],[2,6,3,13,10,14,15,16,12,5]),([w0,w3,w1,w94,w2,w4],[2,6,3,15,9,1,21,11,23,13,170,49,51,52,0]),([w0,w3,w1,w294,w2,w4],[2,4,8,10,5,11,6,1,3,9]),([w0,w3,w37,w2,w4,w7],[2,3,1,7,12,17,9,11,16,14,57,4,0])]
noncomputable def s4_G5x41:=[([w0,w3,w90,w1,w2,w4],[2,6,7,15,22,9,3,168,20,1,14,52,49,0]),([w34,w0,w3,w1,w2,w13],[6,10,1,8,3,16,5,9,23,7,24,2,26,48,49]),([w0,w3,w1,w303,w2,w4],[2,6,7,4,17,9,20,8,3,1,14,50,49]),([w33,w0,w3,w1,w70,w4],[2,10,5,11,7,1,4,13,9,44,16,6,26,28,50,55]),([w81,w3,w1,w2,w4,w28],[1,4,2,33,5,16,6,12,11,18,21,13,10,14,7,15,9,0])]
noncomputable def s4_G5x42:=[([w85,w42,w0,w3,w1,w2],[11,13,10,6,4,16,14,5,3,15,19,17,114]),([w0,w3,w11,w5,w4,w7],[6,13,15,3,2,23,7,11,9,10,5,0]),([w181,w0,w3,w1,w2,w4],[11,1,14,9,3,12,64,7,6,15,16,13,49])]
noncomputable def s4_G5x43:=[([w0,w3,w1,w2,w5,w30],[2,1,5,8,12,16,13,17,9,18,116,7,4,48,0]),([w0,w3,w1,w2,w30,w7],[2,1,3,9,7,12,17,50,18,14,4,49,48,0]),([w0,w15,w1,w38,w2,w4],[4,8,11,13,10,5,1,18,2,6,17,3,9,52]),([w0,w15,w1,w48,w2,w4],[4,8,11,13,10,5,1,18,2,6,17,3,15,52]),([w14,w0,w1,w38,w2,w4],[4,8,10,5,13,1,12,2,11,3,9]),([w14,w0,w1,w48,w2,w4],[4,5,10,8,13,1,12,2,11,3,15]),([w0,w3,w1,w286,w2,w4],[2,13,15,5,8,17,10,16,11,12,3]),([w0,w3,w1,w37,w2,w4],[2,13,4,8,10,5,12,1,11,3,9]),([w0,w3,w1,w289,w2,w4],[2,13,4,9,10,1,5,12,11,16,3]),([w0,w3,w1,w48,w2,w7],[2,13,12,17,8,5,15,11,3,7,9,4,57]),([w47,w0,w3,w1,w5,w4],[6,8,1,9,7,4,15,12,10,2,11,3,51,0])]
noncomputable def s4_G5x44:=[([w0,w3,w25,w2,w4,w7],[2,1,3,7,12,17,9,18,16,14,94,4,48,0]),([w0,w3,w1,w2,w4,w104],[2,1,4,10,5,12,13,18,16,14,3,15,8,68,48,120]),([w164,w0,w3,w1,w2,w4],[3,1,11,4,14,15,17,12,16,8,7]),([w45,w0,w3,w1,w4,w7],[6,3,13,7,9,4,10,2,15,16,11,5,49,0]),([w0,w16,w3,w1,w4,w7],[2,3,7,9,4,10,19,16,1,15,6,5,49,0]),([w56,w0,w3,w1,w4,w6],[12,1,10,6,2,5,4,15,16,13,14,8,67]),([w84,w42,w0,w3,w1,w2],[11,13,7,6,3,16,9,15,4,14,20,132]),([w0,w3,w1,w5,w13,w7],[1,6,10,8,16,23,9,2,3,7,15,0]),([w8,w0,w3,w1,w50,w7],[2,3,14,4,5,11,13,1,17,49]),([w21,w71,w0,w1,w2,w4],[11,5,2,13,17,9,12,32,7,14,15,6,1,16,0]),([w20,w72,w0,w1,w2,w4],[11,4,2,5,13,1,10,7,6,9,17,16,32,14,15,0]),([w209,w0,w1,w2,w4,w7],[2,6,3,13,7,12,9,16,14,160,4])]
noncomputable def s4_G5x45:=[([w0,w3,w1,w2,w4,w345],[2,13,3,10,14,4,16,5,25,42,15,8,68,49]),([w9,w0,w3,w2,w13,w6],[4,3,15,5,16,22,14,1,48,6,2,17,10,0]),([w211,w0,w1,w2,w5,w4],[2,1,5,6,8,11,12,9,173,7,4]),([w0,w16,w1,w2,w138,w4],[2,5,8,10,16,1,13,18,12,131,3,4,9,0]),([w0,w18,w3,w1,w5,w4],[2,9,8,20,7,4,15,1,10,6,3,51,0]),([w210,w0,w1,w2,w4,w6],[2,1,4,6,12,10,5,13,16,150,3,15])]
noncomputable def s4_G5x46:=[([w0,w3,w25,w2,w5,w4],[2,1,7,5,8,12,16,17,9,50,18,13,4,48,0]),([w0,w3,w25,w2,w4,w6],[2,1,4,14,15,12,13,16,49,18,10,8,48,0]),([w0,w3,w1,w26,w4,w105],[2,1,3,7,12,17,16,14,18,117,15,5,48,0]),([w0,w3,w1,w2,w4,w105],[2,1,3,7,9,12,17,18,16,14,15,4,5,66,48,117]),([w0,w3,w1,w2,w4,w346],[2,13,3,4,14,15,16,18,42,9,7,5,66,49]),([w10,w9,w0,w3,w2,w6],[11,10,2,4,3,5,15,48,1,13,51]),([w10,w72,w0,w1,w2,w6],[2,10,11,4,6,5,13,17,1,8,7]),([w10,w34,w0,w3,w1,w2],[11,10,12,3,9,5,17,13,2,1,7,4,26,49])]
noncomputable def s4_G5x47:=[([w0,w3,w1,w2,w101,w4],[2,1,5,8,12,7,16,17,9,18,13,3,4,94,69,48]),([w0,w3,w1,w26,w101,w4],[2,1,5,8,12,10,16,13,18,17,119,3,9,48,0]),([w0,w3,w1,w2,w30,w6],[2,1,4,5,10,12,13,51,18,3,15,49,48,0]),([w161,w0,w3,w1,w2,w4],[4,2,3,15,14,1,16,13,5,11,10]),([w194,w0,w3,w1,w2,w4],[8,2,13,4,5,10,12,1,3,11,9]),([w197,w0,w3,w1,w2,w4],[4,2,13,5,10,8,16,1,3,11,15]),([w8,w0,w3,w38,w5,w4],[2,4,14,5,8,11,12,1,13,17,51]),([w178,w0,w3,w1,w2,w4],[2,1,5,7,12,8,57,9,6,10,11,13,51]),([w10,w73,w0,w1,w2,w7],[2,7,3,12,6,9,17,13,1,8,10]),([w19,w73,w0,w1,w2,w4],[11,3,12,9,1,17,7,6,10,5,13,16,14,35,15,0])]
noncomputable def s4_G5x48:=[([w10,w0,w3,w11,w2,w6],[10,3,4,14,2,19,5,13,48,1,11,17,15,0]),([w0,w3,w1,w12,w4,w31],[1,12,10,6,9,14,4,17,7,21,2,24,3,5,8,52]),([w81,w3,w1,w2,w13,w6],[1,4,6,10,22,11,5,24,2,8,7,49]),([w21,w0,w3,w1,w4,w7],[2,3,1,15,16,13,4,11,10,9,6,14,5,49,0]),([w0,w3,w1,w2,w99,w4],[2,6,7,13,8,10,16,12,17,171,51,48,49,0]),([w80,w3,w1,w2,w27,w4],[1,5,2,33,12,6,9,16,7,11,18,23,13,14,15,0]),([w0,w3,w1,w2,w4,w340],[1,11,3,4,6,7,16,10,5,9,13,8]),([w0,w17,w1,w2,w4,w143],[2,4,10,5,12,1,126,18,16,3,15,8,0]),([w79,w0,w1,w2,w4,w7],[1,11,3,6,7,12,9,157,13,14,4])]
noncomputable def s4_G5x49:=[([w0,w3,w1,w26,w5,w4],[2,1,10,5,8,16,13,51,18,12,17,3,9,48,0]),([w0,w3,w1,w2,w30,w105],[2,1,3,7,12,17,9,18,16,14,116,4,48,0]),([w36,w0,w3,w2,w4,w6],[11,6,10,14,17,4,22,15,49,2,8]),([w84,w35,w0,w3,w1,w4],[11,1,7,6,3,12,9,5,15,22,13,14,113]),([w54,w0,w3,w1,w2,w4],[2,13,3,4,14,15,6,16,5,7]),([w147,w0,w3,w1,w2,w4],[1,12,3,6,2,9,7,4,5,16,13,14,61]),([w58,w0,w3,w1,w2,w4],[12,1,4,8,6,5,2,10,3,9]),([w159,w0,w3,w1,w2,w4],[13,15,12,3,6,14,10,2,16,5]),([w195,w0,w3,w1,w2,w4],[1,10,12,5,6,8,15,2,16,3]),([w57,w0,w3,w1,w2,w7],[2,1,6,16,15,5,8,3,9,21,7,4,84]),([w192,w0,w3,w1,w2,w4],[1,5,6,12,2,9,4,10,3,16,13]),([w77,w0,w1,w2,w5,w4],[1,2,8,6,5,11,12,9,176,7,4])]
noncomputable def s4_G5x50:=[([w0,w3,w1,w26,w4,w6],[2,1,4,10,12,13,5,18,16,119,3,15,48,0]),([w0,w3,w1,w96,w5,w4],[1,11,8,5,10,12,7,4,19,13,17,3,48,51]),([w0,w3,w1,w287,w2,w4],[2,6,4,8,1,5,12,10,3,9]),([w0,w3,w1,w284,w2,w4],[2,6,4,5,1,8,12,10,3,15]),([w0,w3,w1,w12,w6,w7],[1,5,4,6,15,12,21,2,17,14,3,9,0]),([w8,w0,w18,w1,w4,w7],[2,6,14,3,15,16,1,25,8,50,48]),([w78,w0,w1,w2,w4,w6],[1,2,4,6,10,11,5,153,13,3,15])]
noncomputable def s4_G5x51:=[([w0,w3,w25,w2,w101,w4],[2,1,5,8,12,16,13,17,9,18,94,7,4,48,0]),([w36,w0,w3,w2,w5,w4],[11,6,7,8,1,9,20,50,2,5,4]),([w87,w35,w0,w3,w1,w4],[11,1,5,6,8,12,7,10,3,9,19,111]),([w0,w3,w1,w2,w326,w4],[1,11,3,4,5,6,8,7,10,2,9,49]),([w0,w3,w1,w2,w5,w342],[1,11,5,6,8,23,24,9,174,7,15]),([w0,w3,w292,w2,w4,w7],[2,6,7,1,3,12,9,16,17,14,156,10])]
noncomputable def s4_G5x52:=[([w162,w0,w3,w1,w2,w4],[13,14,6,2,7,12,4,15,16,1,8]),([w150,w0,w3,w1,w2,w4],[1,12,4,6,2,5,10,3,8,16,13,14,15,59]),([w167,w0,w3,w1,w2,w4],[1,12,5,6,8,2,16,7,9,3,4,84]),([w82,w3,w1,w2,w13,w7],[1,3,6,7,22,2,9,23,12,8,10,49]),([w0,w3,w1,w2,w327,w4],[2,6,3,13,7,5,8,12,19,9,50,51]),([w0,w3,w1,w2,w4,w347],[2,6,3,13,7,10,16,4,5,9,8])]
noncomputable def s4_G5x53:=[([w0,w3,w25,w2,w4,w104],[2,1,4,10,12,13,16,15,18,120,14,8,48,0]),([w0,w3,w1,w26,w4,w7],[2,1,3,15,14,16,17,49,18,12,7,5,48,0]),([w0,w3,w1,w2,w135,w4],[2,8,6,7,12,5,1,4,26,10,9,51,48]),([w0,w3,w11,w2,w13,w6],[1,10,3,6,4,14,52,16,2,13,15,49]),([w81,w3,w11,w2,w4,w6],[1,15,4,12,14,2,6,13,18,16,21,3,5,9,51]),([w53,w0,w3,w1,w12,w7],[13,3,14,5,4,6,9,17,16,12,50,49]),([w0,w3,w2,w5,w4,w51],[2,17,16,1,3,14,10,11,12,4,9,7,5,64]),([w9,w0,w3,w5,w4,w7],[2,3,15,7,1,16,11,9,10,6,17,5,0]),([w19,w0,w3,w1,w5,w4],[2,11,8,13,10,1,4,15,7,6,5,16,3,51,0]),([w10,w0,w3,w1,w5,w7],[2,8,10,11,9,13,7,15,1,17,3,0])]
noncomputable def s4_G5x54:=[([w0,w3,w1,w2,w30,w104],[2,1,4,10,12,13,5,18,16,125,3,15,48,0]),([w36,w0,w3,w2,w135,w4],[2,1,8,5,11,6,4,15,17,26,7,10,50]),([w36,w0,w3,w2,w4,w7],[2,1,7,6,3,9,20,14,22,17,89,4]),([w0,w3,w1,w2,w100,w4],[1,11,7,24,8,10,13,169,23,51,48,49,0]),([w8,w0,w16,w1,w5,w4],[2,6,5,8,10,11,1,13,25,3,48]),([w0,w16,w1,w2,w4,w83],[19,3,10,12,7,5,4,9,16,17,1,8,49]),([w54,w0,w3,w1,w2,w5],[16,13,5,8,6,2,10,1,7,9,12,4,61]),([w0,w3,w298,w2,w4,w7],[2,6,7,13,3,21,9,23,14,159,10])]
noncomputable def s4_G5x55:=[([w0,w3,w1,w2,w133,w4],[1,11,3,9,14,16,4,6,7,12,13,15,28,49,48]),([w0,w3,w1,w96,w4,w7],[1,11,3,14,15,12,17,22,4,49,5,48]),([w80,w3,w11,w2,w5,w4],[1,9,8,16,7,2,6,18,12,3,23,15,10,51]),([w0,w3,w1,w2,w5,w339],[2,6,5,11,17,9,12,13,8,177,7,15]),([w0,w18,w1,w2,w4,w144],[2,3,7,9,12,1,124,25,16,14,4,8,0])]
noncomputable def s4_D5:=(BN (BN (BN (BN (BN (BN (BL s4_G5x0) (BL s4_G5x1)) (BN (BL s4_G5x2) (BL s4_G5x3))) (BN (BL s4_G5x4) (BN (BL s4_G5x5) (BL s4_G5x6)))) (BN (BN (BN (BL s4_G5x7) (BL s4_G5x8)) (BN (BL s4_G5x9) (BL s4_G5x10))) (BN (BN (BL s4_G5x11) (BL s4_G5x12)) (BN (BL s4_G5x13) (BL s4_G5x14))))) (BN (BN (BN (BN (BL s4_G5x15) (BL s4_G5x16)) (BN (BL s4_G5x17) (BL s4_G5x18))) (BN (BN (BL s4_G5x19) (BL s4_G5x20)) (BN (BL s4_G5x21) (BL s4_G5x22)))) (BN (BN (BN (BL s4_G5x23) (BL s4_G5x24)) (BN (BL s4_G5x25) (BL s4_G5x26))) (BN (BL s4_G5x27) (BN (BL s4_G5x28) (BL s4_G5x29)))))) (BN (BN (BN (BN (BL s4_G5x30) (BL s4_G5x31)) (BN (BN (BL s4_G5x32) (BL s4_G5x33)) (BN (BL s4_G5x34) (BL s4_G5x35)))) (BN (BN (BL s4_G5x36) (BN (BL s4_G5x37) (BL s4_G5x38))) (BN (BN (BL s4_G5x39) (BL s4_G5x40)) (BL s4_G5x41)))) (BN (BN (BN (BN (BL s4_G5x42) (BL s4_G5x43)) (BL s4_G5x44)) (BN (BN (BL s4_G5x45) (BL s4_G5x46)) (BL s4_G5x47))) (BN (BN (BN (BL s4_G5x48) (BL s4_G5x49)) (BN (BL s4_G5x50) (BL s4_G5x51))) (BN (BN (BL s4_G5x52) (BL s4_G5x53)) (BN (BL s4_G5x54) (BL s4_G5x55)))))))
set_option maxHeartbeats 0 in theorem s4_C5x0 : K true s4_T s4_t 4 s4_D4 s4_G5x0 = true := rfl
set_option maxHeartbeats 0 in theorem s4_C5x1 : K true s4_T s4_t 4 s4_D4 s4_G5x1 = true := rfl
set_option maxHeartbeats 0 in theorem s4_C5x2 : K true s4_T s4_t 4 s4_D4 s4_G5x2 = true := rfl
set_option maxHeartbeats 0 in theorem s4_C5x3 : K true s4_T s4_t 4 s4_D4 s4_G5x3 = true := rfl
set_option maxHeartbeats 0 in theorem s4_C5x4 : K true s4_T s4_t 4 s4_D4 s4_G5x4 = true := rfl
set_option maxHeartbeats 0 in theorem s4_C5x5 : K true s4_T s4_t 4 s4_D4 s4_G5x5 = true := rfl
set_option maxHeartbeats 0 in theorem s4_C5x6 : K true s4_T s4_t 4 s4_D4 s4_G5x6 = true := rfl
set_option maxHeartbeats 0 in theorem s4_C5x7 : K true s4_T s4_t 4 s4_D4 s4_G5x7 = true := rfl
set_option maxHeartbeats 0 in theorem s4_C5x8 : K true s4_T s4_t 4 s4_D4 s4_G5x8 = true := rfl
set_option maxHeartbeats 0 in theorem s4_C5x9 : K true s4_T s4_t 4 s4_D4 s4_G5x9 = true := rfl
set_option maxHeartbeats 0 in theorem s4_C5x10 : K true s4_T s4_t 4 s4_D4 s4_G5x10 = true := rfl
set_option maxHeartbeats 0 in theorem s4_C5x11 : K true s4_T s4_t 4 s4_D4 s4_G5x11 = true := rfl
set_option maxHeartbeats 0 in theorem s4_C5x12 : K true s4_T s4_t 4 s4_D4 s4_G5x12 = true := rfl
set_option maxHeartbeats 0 in theorem s4_C5x13 : K true s4_T s4_t 4 s4_D4 s4_G5x13 = true := rfl
set_option maxHeartbeats 0 in theorem s4_C5x14 : K true s4_T s4_t 4 s4_D4 s4_G5x14 = true := rfl
set_option maxHeartbeats 0 in theorem s4_C5x15 : K true s4_T s4_t 4 s4_D4 s4_G5x15 = true := rfl
set_option maxHeartbeats 0 in theorem s4_C5x16 : K true s4_T s4_t 4 s4_D4 s4_G5x16 = true := rfl
set_option maxHeartbeats 0 in theorem s4_C5x17 : K true s4_T s4_t 4 s4_D4 s4_G5x17 = true := rfl
set_option maxHeartbeats 0 in theorem s4_C5x18 : K true s4_T s4_t 4 s4_D4 s4_G5x18 = true := rfl
set_option maxHeartbeats 0 in theorem s4_C5x19 : K true s4_T s4_t 4 s4_D4 s4_G5x19 = true := rfl
set_option maxHeartbeats 0 in theorem s4_C5x20 : K true s4_T s4_t 4 s4_D4 s4_G5x20 = true := rfl
set_option maxHeartbeats 0 in theorem s4_C5x21 : K true s4_T s4_t 4 s4_D4 s4_G5x21 = true := rfl
theorem s4_C5x22 : K true s4_T s4_t 4 s4_D4 s4_G5x22 = true := rfl
set_option maxHeartbeats 0 in theorem s4_C5x23 : K true s4_T s4_t 4 s4_D4 s4_G5x23 = true := rfl
set_option maxHeartbeats 0 in theorem s4_C5x24 : K true s4_T s4_t 4 s4_D4 s4_G5x24 = true := rfl
set_option maxHeartbeats 0 in theorem s4_C5x25 : K true s4_T s4_t 4 s4_D4 s4_G5x25 = true := rfl
set_option maxHeartbeats 0 in theorem s4_C5x26 : K true s4_T s4_t 4 s4_D4 s4_G5x26 = true := rfl
set_option maxHeartbeats 0 in theorem s4_C5x27 : K true s4_T s4_t 4 s4_D4 s4_G5x27 = true := rfl
set_option maxHeartbeats 0 in theorem s4_C5x28 : K true s4_T s4_t 4 s4_D4 s4_G5x28 = true := rfl
set_option maxHeartbeats 0 in theorem s4_C5x29 : K true s4_T s4_t 4 s4_D4 s4_G5x29 = true := rfl
set_option maxHeartbeats 0 in theorem s4_C5x30 : K true s4_T s4_t 4 s4_D4 s4_G5x30 = true := rfl
set_option maxHeartbeats 0 in theorem s4_C5x31 : K true s4_T s4_t 4 s4_D4 s4_G5x31 = true := rfl
set_option maxHeartbeats 0 in theorem s4_C5x32 : K true s4_T s4_t 4 s4_D4 s4_G5x32 = true := rfl
set_option maxHeartbeats 0 in theorem s4_C5x33 : K true s4_T s4_t 4 s4_D4 s4_G5x33 = true := rfl
set_option maxHeartbeats 0 in theorem s4_C5x34 : K true s4_T s4_t 4 s4_D4 s4_G5x34 = true := rfl
set_option maxHeartbeats 0 in theorem s4_C5x35 : K true s4_T s4_t 4 s4_D4 s4_G5x35 = true := rfl
set_option maxHeartbeats 0 in theorem s4_C5x36 : K true s4_T s4_t 4 s4_D4 s4_G5x36 = true := rfl
set_option maxHeartbeats 0 in theorem s4_C5x37 : K true s4_T s4_t 4 s4_D4 s4_G5x37 = true := rfl
set_option maxHeartbeats 0 in theorem s4_C5x38 : K true s4_T s4_t 4 s4_D4 s4_G5x38 = true := rfl
set_option maxHeartbeats 0 in theorem s4_C5x39 : K true s4_T s4_t 4 s4_D4 s4_G5x39 = true := rfl
set_option maxHeartbeats 0 in theorem s4_C5x40 : K true s4_T s4_t 4 s4_D4 s4_G5x40 = true := rfl
set_option maxHeartbeats 0 in theorem s4_C5x41 : K true s4_T s4_t 4 s4_D4 s4_G5x41 = true := rfl
set_option maxHeartbeats 0 in theorem s4_C5x42 : K true s4_T s4_t 4 s4_D4 s4_G5x42 = true := rfl
set_option maxHeartbeats 0 in theorem s4_C5x43 : K true s4_T s4_t 4 s4_D4 s4_G5x43 = true := rfl
set_option maxHeartbeats 0 in theorem s4_C5x44 : K true s4_T s4_t 4 s4_D4 s4_G5x44 = true := rfl
set_option maxHeartbeats 0 in theorem s4_C5x45 : K true s4_T s4_t 4 s4_D4 s4_G5x45 = true := rfl
set_option maxHeartbeats 0 in theorem s4_C5x46 : K true s4_T s4_t 4 s4_D4 s4_G5x46 = true := rfl
set_option maxHeartbeats 0 in theorem s4_C5x47 : K true s4_T s4_t 4 s4_D4 s4_G5x47 = true := rfl
set_option maxHeartbeats 0 in theorem s4_C5x48 : K true s4_T s4_t 4 s4_D4 s4_G5x48 = true := rfl
set_option maxHeartbeats 0 in theorem s4_C5x49 : K true s4_T s4_t 4 s4_D4 s4_G5x49 = true := rfl
set_option maxHeartbeats 0 in theorem s4_C5x50 : K true s4_T s4_t 4 s4_D4 s4_G5x50 = true := rfl
set_option maxHeartbeats 0 in theorem s4_C5x51 : K true s4_T s4_t 4 s4_D4 s4_G5x51 = true := rfl
set_option maxHeartbeats 0 in theorem s4_C5x52 : K true s4_T s4_t 4 s4_D4 s4_G5x52 = true := rfl
set_option maxHeartbeats 0 in theorem s4_C5x53 : K true s4_T s4_t 4 s4_D4 s4_G5x53 = true := rfl
set_option maxHeartbeats 0 in theorem s4_C5x54 : K true s4_T s4_t 4 s4_D4 s4_G5x54 = true := rfl
set_option maxHeartbeats 0 in theorem s4_C5x55 : K true s4_T s4_t 4 s4_D4 s4_G5x55 = true := rfl
theorem s4_I5 : LevelNT true s4_T 5 s4_D5 := (LN (LN (LN (LN (LN (LN (LL s4_B s4_W s4_I4 s4_C5x0) (LL s4_B s4_W s4_I4 s4_C5x1)) (LN (LL s4_B s4_W s4_I4 s4_C5x2) (LL s4_B s4_W s4_I4 s4_C5x3))) (LN (LL s4_B s4_W s4_I4 s4_C5x4) (LN (LL s4_B s4_W s4_I4 s4_C5x5) (LL s4_B s4_W s4_I4 s4_C5x6)))) (LN (LN (LN (LL s4_B s4_W s4_I4 s4_C5x7) (LL s4_B s4_W s4_I4 s4_C5x8)) (LN (LL s4_B s4_W s4_I4 s4_C5x9) (LL s4_B s4_W s4_I4 s4_C5x10))) (LN (LN (LL s4_B s4_W s4_I4 s4_C5x11) (LL s4_B s4_W s4_I4 s4_C5x12)) (LN (LL s4_B s4_W s4_I4 s4_C5x13) (LL s4_B s4_W s4_I4 s4_C5x14))))) (LN (LN (LN (LN (LL s4_B s4_W s4_I4 s4_C5x15) (LL s4_B s4_W s4_I4 s4_C5x16)) (LN (LL s4_B s4_W s4_I4 s4_C5x17) (LL s4_B s4_W s4_I4 s4_C5x18))) (LN (LN (LL s4_B s4_W s4_I4 s4_C5x19) (LL s4_B s4_W s4_I4 s4_C5x20)) (LN (LL s4_B s4_W s4_I4 s4_C5x21) (LL s4_B s4_W s4_I4 s4_C5x22)))) (LN (LN (LN (LL s4_B s4_W s4_I4 s4_C5x23) (LL s4_B s4_W s4_I4 s4_C5x24)) (LN (LL s4_B s4_W s4_I4 s4_C5x25) (LL s4_B s4_W s4_I4 s4_C5x26))) (LN (LL s4_B s4_W s4_I4 s4_C5x27) (LN (LL s4_B s4_W s4_I4 s4_C5x28) (LL s4_B s4_W s4_I4 s4_C5x29)))))) (LN (LN (LN (LN (LL s4_B s4_W s4_I4 s4_C5x30) (LL s4_B s4_W s4_I4 s4_C5x31)) (LN (LN (LL s4_B s4_W s4_I4 s4_C5x32) (LL s4_B s4_W s4_I4 s4_C5x33)) (LN (LL s4_B s4_W s4_I4 s4_C5x34) (LL s4_B s4_W s4_I4 s4_C5x35)))) (LN (LN (LL s4_B s4_W s4_I4 s4_C5x36) (LN (LL s4_B s4_W s4_I4 s4_C5x37) (LL s4_B s4_W s4_I4 s4_C5x38))) (LN (LN (LL s4_B s4_W s4_I4 s4_C5x39) (LL s4_B s4_W s4_I4 s4_C5x40)) (LL s4_B s4_W s4_I4 s4_C5x41)))) (LN (LN (LN (LN (LL s4_B s4_W s4_I4 s4_C5x42) (LL s4_B s4_W s4_I4 s4_C5x43)) (LL s4_B s4_W s4_I4 s4_C5x44)) (LN (LN (LL s4_B s4_W s4_I4 s4_C5x45) (LL s4_B s4_W s4_I4 s4_C5x46)) (LL s4_B s4_W s4_I4 s4_C5x47))) (LN (LN (LN (LL s4_B s4_W s4_I4 s4_C5x48) (LL s4_B s4_W s4_I4 s4_C5x49)) (LN (LL s4_B s4_W s4_I4 s4_C5x50) (LL s4_B s4_W s4_I4 s4_C5x51))) (LN (LN (LL s4_B s4_W s4_I4 s4_C5x52) (LL s4_B s4_W s4_I4 s4_C5x53)) (LN (LL s4_B s4_W s4_I4 s4_C5x54) (LL s4_B s4_W s4_I4 s4_C5x55)))))))
noncomputable def s4_G6x0:=[([w0,w3,w11,w2,w5,w4],[1,5,2,7,10,3,6,8,9,13,63,19,23,48,51,21,0]),([w0,w3,w11,w2,w4,w6],[1,10,2,14,5,3,6,4,73,13,15,19,21,48,51,23,0]),([w36,w0,w3,w2,w4],[48,4,8,11,7,14,1,6,9,2,10,5,15,89,110,20,22,17,0]),([w35,w0,w3,w1,w2,w4],[48,3,8,11,7,9,1,6,12,5,14,81,19,22,13,111,113,0]),([w0,w3,w1,w11,w2,w27,w4],[6,8,4,13,9,3,10,2,1,33,12,5,7,15,135,48,63,73,0])]
noncomputable def s4_G6x1:=[([w8,w0,w15,w1,w2,w4],[48,3,8,6,4,14,13,5,11,1,7,9,25,112,2,19,22,81,0]),([w62,w0,w3,w1,w2,w4],[48,3,8,4,14,5,2,6,1,7,9,12,11,17,16,13,51,49,109,0]),([w8,w14,w0,w1,w2,w4],[48,3,8,6,4,14,5,109,1,2,13,16,11,7,9,0]),([w0,w68,w3,w1,w2,w4],[48,3,8,4,20,7,9,2,5,17,14,16,1,122,83,118,0]),([w0,w3,w1,w2,w13,w7],[1,6,7,3,16,9,15,8,70,22,23,48,49,24,0]),([w0,w65,w3,w1,w2,w4],[48,3,8,4,1,7,9,6,11,5,14,2,19,81,22,13,51,49,0]),([w33,w0,w3,w1,w2,w4,w6],[11,1,2,4,5,6,14,17,128,10,12,16,7,54,49,0])]
noncomputable def s4_G6x2:=[([w0,w3,w1,w26,w4],[48,3,4,2,5,9,13,16,1,7,10,14,15,119,18,12,17,117,0]),([w9,w0,w3,w1,w2,w12,w4],[5,20,4,9,17,3,1,12,48,6,2,8,50,51,0]),([w10,w0,w3,w1,w2,w12,w4],[3,20,4,14,8,17,12,7,13,48,1,2,50,49,0]),([w63,w9,w0,w3,w1,w2,w4],[4,5,15,9,2,1,16,3,48,11,6,18,17,10,79,0]),([w8,w0,w65,w3,w1,w2,w4],[3,8,7,9,1,4,48,14,5,6,2,11,50,0]),([w62,w8,w0,w3,w1,w2,w4],[3,8,14,5,2,4,48,11,6,25,1,7,9,83,0]),([w61,w10,w0,w3,w1,w2,w4],[3,4,7,10,2,22,8,48,11,6,14,15,115,0])]
noncomputable def s4_G6x3:=[([w61,w0,w3,w1,w2,w4,w13],[3,4,7,10,6,13,8,48,1,2,14,15,88,0]),([w32,w0,w3,w1,w2,w4],[11,6,14,15,1,53,2,8,12,129,48,5,136,16,13,0]),([w34,w0,w3,w1,w2,w4],[2,1,10,5,58,12,13,6,3,16,127,11,48,7,139,0]),([w0,w3,w1,w2,w27,w4],[1,5,2,7,10,6,8,3,4,12,9,19,23,13,11,48,14,15,49,72,63,92,0]),([w55,w0,w3,w1,w2,w4,w13],[1,7,6,3,8,16,24,10,4,37,12,13,14,70,9,52,0]),([w8,w0,w3,w1,w11,w2,w4],[8,19,3,9,4,13,2,5,1,48,6,11,51,50,0]),([w0,w3,w1,w2,w13,w6],[1,6,10,4,16,5,14,8,62,22,24,48,49,23,0]),([w0,w3,w1,w126,w2,w4],[48,8,3,15,10,6,2,13,9,12,5,63,23,1,49,86,0]),([w0,w3,w1,w124,w2,w4],[48,4,3,5,9,6,2,13,15,16,10,78,21,73,50,0])]
noncomputable def s4_G6x4:=[([w0,w3,w1,w2,w4,w13,w29],[1,3,6,7,4,15,8,16,37,12,13,14,10,9,143,48,62,70,0]),([w9,w0,w3,w2,w5,w4],[2,5,7,1,10,3,11,8,60,9,48,16,17,51,12,0]),([w0,w3,w1,w2,w4,w6,w143],[2,4,10,11,13,1,12,16,15,6,93,14,9,76,48,56,0]),([w9,w0,w66,w3,w1,w2,w4],[4,5,8,10,1,3,48,15,9,6,2,11,51,0]),([w10,w0,w64,w3,w1,w2,w4],[3,4,14,15,13,8,48,7,10,6,2,11,49,0]),([w0,w3,w1,w2,w4,w7,w144],[2,3,7,12,1,17,16,14,11,6,97,15,5,75,48,65,0]),([w0,w3,w25,w2,w4],[48,3,4,8,2,13,7,5,9,12,1,10,14,15,94,18,16,120,0]),([w0,w3,w1,w2,w30],[48,3,4,2,5,9,13,16,1,7,10,14,15,116,18,12,125,0]),([w0,w3,w1,w2,w12,w4,w13],[6,3,4,17,14,8,1,7,52,70,12,49,0]),([w0,w3,w1,w2,w12,w4,w29],[1,3,8,14,9,6,7,17,12,34,4,16,15,5,87,48,72,74,0]),([w9,w0,w3,w2,w4,w6],[2,4,15,14,1,5,3,11,76,17,48,12,51,16,0]),([w0,w3,w1,w2,w5,w138,w4],[2,5,8,11,13,17,12,16,9,6,82,7,15,60,48,71,0])]
noncomputable def s4_G6x5:=[([w0,w74,w3,w1,w2,w4,w13],[3,4,14,15,1,22,8,16,7,48,10,2,6,0]),([w10,w9,w0,w3,w1,w2,w4],[11,4,2,10,8,3,15,48,56,1,49,0]),([w0,w3,w1,w2,w49,w4],[2,1,7,9,3,8,10,11,65,13,14,16,97,12,105,4,52,0]),([w19,w10,w0,w3,w1,w2,w4],[11,3,12,7,4,8,15,10,1,9,16,13,39,14,137,56,65,0]),([w0,w3,w1,w5,w4,w7],[2,1,16,6,9,10,7,15,53,58,11,50,13,0]),([w0,w3,w1,w2,w4,w13,w28],[1,4,6,3,10,14,8,16,37,2,13,7,15,5,142,48,62,70,0]),([w0,w3,w1,w2,w40,w4],[2,1,7,5,3,15,9,11,60,8,13,16,98,12,4,55,52,0]),([w21,w9,w0,w3,w1,w2,w4],[11,5,2,4,9,10,1,15,13,7,16,3,32,17,134,76,60,0]),([w20,w9,w0,w3,w1,w2,w4],[11,4,2,15,5,8,3,9,13,14,1,32,10,99,60,76,0]),([w0,w3,w1,w2,w5,w4,w83],[2,11,5,13,10,7,17,9,12,16,48,42,1,101,3,8,50,49,0]),([w20,w10,w0,w3,w1,w2,w4],[11,4,2,10,3,8,14,7,1,5,16,17,39,15,138,65,56,0])]
noncomputable def s4_G6x6:=[([w9,w0,w3,w1,w2,w4,w13],[4,22,8,10,3,1,16,15,17,48,6,2,49,51,0]),([w0,w3,w1,w92,w2,w4],[48,4,8,3,11,15,13,9,2,1,10,5,20,22,17,102,50,49,0])]
noncomputable def s4_G6x7:=[([w0,w3,w1,w2,w4,w6,w31],[2,6,1,11,10,15,16,13,12,14,53,4,9,139,54,129,0]),([w0,w3,w1,w11,w2,w12,w4],[6,8,3,13,9,4,17,5,52,63,12,51,0]),([w0,w67,w3,w1,w2,w4],[48,4,8,3,19,10,5,12,13,9,15,16,1,79,69,121,0]),([w0,w67,w3,w1,w11,w2,w4],[4,8,10,5,2,3,19,48,15,9,12,1,0]),([w76,w0,w3,w1,w2,w4,w7],[1,6,9,15,7,2,21,14,11,3,36,23,13,80,4,52,49,51,0]),([w0,w74,w3,w1,w2,w4],[48,3,4,8,22,14,15,2,1,7,10,12,6,68,66,115,0]),([w0,w66,w3,w1,w2,w4],[48,4,8,3,1,10,5,6,11,9,15,2,77,20,22,17,50,49,0]),([w0,w64,w3,w1,w2,w4],[48,3,4,8,6,14,15,17,11,7,10,2,19,20,88,13,51,50,0]),([w82,w0,w3,w1,w2,w4,w7],[1,3,11,15,9,6,7,87,12,13,14,10,158,58,49,52,0]),([w106,w0,w3,w1,w2,w4,w7],[1,7,6,3,16,12,9,2,13,14,91,10,74,70,52,0])]
noncomputable def s4_G6x8:=[([w9,w0,w15,w1,w2,w4],[48,4,8,6,3,15,1,9,11,17,5,10,18,102,2,20,22,77,0]),([w10,w0,w15,w1,w2,w4],[48,3,4,6,8,7,13,10,11,17,14,15,22,130,2,19,20,88,0]),([w9,w14,w0,w1,w2,w4],[48,4,6,3,5,9,1,2,15,17,16,10,100,11,12,0]),([w10,w14,w0,w1,w2,w4],[48,3,4,6,8,7,10,133,13,2,17,12,11,14,15,0]),([w0,w3,w1,w2,w4,w28],[1,10,2,14,5,6,8,4,3,16,15,19,21,13,11,48,7,50,9,62,73,85,0]),([w111,w0,w3,w1,w2,w4],[48,3,15,10,11,13,8,7,2,1,65,14,12,16,51,97,0]),([w19,w0,w3,w1,w2,w4],[2,3,1,15,8,11,4,7,9,13,14,12,16,17,6,51,10,5,52,75,65,90,0]),([w10,w0,w3,w1,w2,w7],[2,3,7,9,13,15,8,11,12,65,48,17,49,0])]
noncomputable def s4_G6x9:=[([w35,w0,w3,w1,w4],[48,3,8,11,10,15,1,6,5,12,7,9,14,111,113,19,22,13,0]),([w0,w3,w1,w11,w2,w4,w13],[6,4,3,13,15,8,1,10,52,62,2,49,0]),([w10,w0,w3,w1,w11,w2,w4],[4,19,3,15,8,13,2,10,17,48,1,11,51,49,0]),([w21,w0,w3,w1,w2,w4],[2,5,1,7,4,11,10,8,3,13,9,60,16,6,14,15,49,52,71,96,0]),([w20,w0,w3,w1,w2,w4],[2,4,1,3,8,11,10,5,14,17,15,12,16,56,6,7,50,9,52,76,99,0]),([w8,w9,w0,w3,w1,w2,w4],[11,8,2,5,4,3,9,48,60,13,51,0]),([w0,w3,w1,w2,w5,w4,w31],[2,6,1,9,11,12,54,7,16,13,15,8,127,128,53,0])]
noncomputable def s4_G6x10:=[([w0,w3,w1,w2,w96,w4],[48,3,8,4,11,14,13,5,12,17,7,9,19,22,1,112,51,49,0]),([w86,w0,w3,w1,w2,w5,w4],[1,6,5,23,7,10,16,9,2,8,24,41,13,78,3,52,50,49,0]),([w109,w0,w3,w1,w2,w4],[48,4,14,7,2,13,8,10,12,1,15,56,11,16,17,50,93,0]),([w118,w0,w3,w1,w2,w4],[48,10,15,11,5,9,1,13,2,3,60,16,12,49,98,0]),([w120,w0,w3,w1,w2,w4],[48,4,5,9,11,1,3,15,13,2,10,76,12,16,17,50,101,0]),([w0,w3,w1,w2,w4,w7,w31],[2,6,1,12,14,7,11,16,13,3,53,15,5,58,140,136,0]),([w0,w3,w1,w2,w4,w141],[48,4,14,7,6,2,8,1,10,16,15,62,21,13,50,123,0]),([w0,w68,w3,w1,w2,w12,w4],[3,8,7,9,12,4,20,48,14,5,2,1,0]),([w62,w0,w3,w1,w2,w12,w4],[3,8,14,5,1,6,4,48,17,2,7,9,81,0]),([w10,w0,w3,w1,w2,w6],[2,4,10,11,5,13,14,8,17,56,48,12,49,0]),([w81,w0,w3,w1,w2,w4,w6],[1,4,11,6,5,14,10,85,2,13,7,15,152,49,54,52,0]),([w107,w0,w3,w1,w2,w4,w6],[1,10,6,4,16,2,5,11,13,78,7,15,73,62,52,0])]
noncomputable def s4_G6x11:=[([w0,w3,w1,w2,w26,w4],[48,3,5,9,2,13,7,12,17,16,1,14,119,117,18,83,0]),([w0,w3,w1,w11,w2,w4,w28],[6,4,8,13,15,3,5,2,1,33,16,10,14,9,85,48,73,63,0]),([w0,w3,w1,w2,w12,w27,w4],[1,8,3,5,6,7,4,17,12,34,2,14,10,9,92,48,72,74,0]),([w8,w0,w3,w1,w2,w4,w13],[3,22,8,7,4,1,16,14,13,48,6,2,49,50,0]),([w80,w0,w3,w1,w2,w5,w4],[1,5,6,8,10,7,11,92,2,15,9,175,51,53,52,0]),([w112,w0,w3,w1,w2,w5,w4],[1,5,6,8,12,2,9,11,80,7,15,63,72,52,0]),([w0,w3,w1,w2,w4,w29],[1,7,12,15,9,6,8,3,4,16,14,20,21,13,2,48,51,10,5,70,74,87,0]),([w0,w3,w1,w2,w4,w139],[48,3,15,10,6,21,16,1,7,8,14,107,51,70,0])]
noncomputable def s4_G6x12:=[([w9,w0,w3,w1,w2,w40,w4],[2,5,11,9,1,3,17,15,13,7,60,12,16,32,4,48,0]),([w21,w8,w0,w3,w1,w2,w4],[11,5,2,8,3,4,7,14,17,10,12,1,35,9,96,75,71,0]),([w55,w0,w3,w1,w2,w4],[12,1,7,9,6,8,3,16,10,107,20,21,70,4,103,14,48,0]),([w19,w8,w0,w3,w1,w2,w4],[11,3,12,14,8,9,4,5,17,15,1,35,7,90,71,75,0]),([w10,w8,w0,w3,w1,w2,w4],[11,3,16,7,4,8,14,48,65,1,49,0]),([w10,w0,w3,w1,w2,w49,w4],[2,3,7,8,11,13,10,65,1,9,12,16,39,14,4,48,0])]
noncomputable def s4_G6x13:=[([w43,w0,w3,w1,w11,w2,w4],[1,9,8,6,3,2,21,13,15,4,5,33,12,7,63,52,0]),([w45,w0,w3,w1,w2,w4],[6,3,4,8,1,5,7,10,16,11,92,13,135,2,9,48,49,63,0]),([w0,w16,w3,w1,w2,w4],[2,7,10,5,3,8,4,6,19,96,16,134,1,9,52,49,60,0]),([w46,w0,w3,w1,w2,w4],[6,3,4,8,1,5,10,14,12,142,11,85,2,15,48,50,62,0]),([w0,w17,w3,w1,w2,w4],[2,14,10,5,3,4,8,6,19,138,12,99,1,15,52,50,56,0]),([w63,w0,w3,w1,w2,w4],[48,4,5,9,3,15,2,6,17,16,10,11,13,1,12,50,49,100,0]),([w61,w0,w3,w1,w2,w4],[48,3,4,8,7,10,2,6,13,14,15,12,11,1,16,17,51,50,133,0]),([w0,w3,w1,w69,w2,w4,w7],[2,12,1,7,9,15,17,14,11,16,43,6,48,3,82,4,51,49,0]),([w0,w18,w3,w1,w2,w4],[2,7,15,9,20,8,3,4,6,137,90,1,14,52,51,65,0])]
noncomputable def s4_G6x14:=[([w71,w0,w3,w1,w2,w5,w4],[11,5,2,10,8,7,6,96,1,12,15,9,178,51,53,48,0]),([w72,w0,w3,w1,w2,w4,w6],[11,4,2,10,5,14,6,99,1,16,7,15,155,49,54,48,0]),([w73,w0,w3,w1,w2,w4,w7],[2,3,12,6,9,7,15,90,1,11,16,14,10,148,58,49,48,0]),([w63,w0,w3,w1,w11,w2,w4],[4,5,15,9,6,1,8,48,3,13,12,10,77,0]),([w47,w0,w3,w1,w2,w4],[6,3,4,8,1,9,7,15,2,143,11,87,12,14,48,51,70,0]),([w42,w0,w3,w1,w2],[48,3,4,11,5,9,13,6,7,16,14,15,10,114,132,19,20,17,0]),([w43,w0,w3,w1,w2,w4],[12,1,7,9,6,8,3,19,15,86,23,13,63,4,5,67,48,0]),([w0,w3,w1,w2,w4,w103],[48,3,4,8,11,7,13,10,16,1,14,15,19,20,17,130,51,50,0])]
noncomputable def s4_G6x15:=[([w0,w3,w1,w25,w2,w4],[48,4,8,2,10,5,13,12,1,9,15,94,120,18,16,79,0]),([w10,w0,w3,w1,w2,w5,w4],[2,11,10,7,8,13,17,1,5,12,16,39,56,3,50,48,49,0]),([w0,w3,w2,w5,w4,w6],[2,1,6,5,7,10,14,11,53,54,51,12,16,13,0]),([w20,w0,w3,w1,w2,w4,w6],[2,4,11,10,13,1,5,6,16,56,3,15,93,54,101,0]),([w21,w0,w3,w1,w2,w5,w4],[2,5,11,8,13,17,12,9,6,60,7,4,82,98,53,0]),([w8,w0,w3,w1,w5,w4],[2,8,5,11,10,1,7,4,71,48,16,13,50,0]),([w0,w3,w1,w2,w5,w27,w4],[6,8,1,5,2,12,9,11,63,7,4,80,86,53,0])]
noncomputable def s4_G6x16:=[([w9,w0,w3,w1,w2,w4,w7],[2,15,9,11,3,1,12,17,6,7,16,32,60,4,49,48,51,0]),([w0,w3,w1,w2,w4,w50],[2,1,7,15,4,5,11,13,14,106,3,16,75,108,8,52,0]),([w10,w0,w3,w1,w48,w2,w4],[2,4,10,8,11,17,16,7,56,1,5,39,3,15,48,0]),([w19,w0,w3,w1,w2,w4,w7],[2,3,1,7,12,17,11,9,6,16,14,65,4,97,58,106,0]),([w0,w3,w1,w2,w12,w4,w6],[1,6,5,14,12,4,21,17,34,2,24,72,3,10,50,49,0]),([w0,w3,w1,w2,w132,w4],[48,3,4,9,5,6,21,16,17,14,7,91,51,74,0]),([w8,w0,w3,w1,w4,w7],[2,3,14,15,1,9,4,11,16,13,75,48,50,0]),([w0,w3,w1,w2,w134,w4],[48,8,4,14,7,6,2,17,5,12,9,72,23,1,49,80,0]),([w0,w3,w1,w2,w4,w51],[2,1,14,10,3,9,17,15,11,4,76,12,13,101,16,64,5,52,0]),([w0,w3,w1,w2,w70,w4,w6],[2,11,10,13,5,14,1,15,12,16,44,6,48,98,3,4,50,49,0]),([w8,w0,w3,w1,w2,w4,w50],[2,3,14,4,11,1,13,5,17,15,75,12,16,35,7,8,48,0])]
noncomputable def s4_G6x17:=[([w46,w0,w3,w1,w2,w4,w6],[6,4,1,10,5,14,11,85,2,13,3,15,49,52,0]),([w0,w17,w3,w1,w2,w4,w6],[2,4,10,5,11,14,6,19,99,16,1,3,15,49,48,0]),([w52,w0,w3,w1,w11,w2,w4],[13,15,4,1,2,3,23,9,5,6,33,16,14,10,73,52,0]),([w33,w0,w3,w1,w2,w4],[11,1,7,9,54,2,17,6,4,16,128,48,10,12,140,0]),([w0,w18,w3,w1,w2,w4,w7],[2,3,20,7,9,15,6,90,16,1,14,4,49,48,0]),([w47,w0,w3,w1,w2,w4,w7],[6,3,13,7,9,15,2,87,12,14,4,49,52,0]),([w36,w0,w3,w1,w2,w4],[48,4,8,11,10,5,1,6,2,9,15,77,20,22,17,89,110,0]),([w42,w0,w3,w1,w2,w4],[48,3,4,11,14,15,13,6,16,7,10,88,19,20,17,114,132,0]),([w45,w0,w3,w1,w2,w5,w4],[6,8,1,5,10,7,11,92,2,4,9,51,52,0]),([w0,w16,w3,w1,w2,w5,w4],[2,8,5,10,11,7,6,19,96,12,1,4,9,51,48,0])]
noncomputable def s4_G6x18:=[([w8,w0,w3,w1,w38,w2,w4],[2,8,5,4,11,1,12,14,71,17,10,35,3,9,48,0]),([w114,w0,w3,w1,w2,w4],[48,8,7,14,2,1,4,5,12,17,9,71,11,16,49,82,0]),([w0,w3,w1,w38,w2,w4],[2,1,10,5,4,8,14,12,71,17,11,9,16,82,3,95,52,0]),([w116,w0,w3,w1,w2,w4],[48,3,9,5,11,1,4,14,17,2,7,75,12,16,13,51,106,0]),([w0,w3,w1,w48,w2,w4],[2,1,10,5,56,4,16,7,11,8,17,15,12,93,3,57,52,0]),([w0,w3,w1,w2,w4,w30],[48,3,4,2,14,15,13,16,1,7,10,116,125,18,12,115,0])]
noncomputable def s4_G6x19:=[([w75,w0,w3,w1,w2,w4,w6],[1,6,5,14,21,10,12,15,2,4,40,24,13,86,3,52,49,50,0]),([w0,w3,w1,w2,w4,w6,w28],[6,4,2,1,10,16,5,11,13,62,3,15,123,54,78,0])]
noncomputable def s4_G6x20:=[([w60,w0,w3,w1,w2,w5,w4],[5,7,10,8,1,2,16,79,11,6,18,12,17,48,3,9,50,53,0]),([w0,w3,w15,w1,w2,w5,w4],[8,11,6,5,10,7,19,18,2,20,1,48,77,3,9,50,53,0]),([w59,w0,w3,w1,w2,w5,w4],[5,8,10,7,1,11,19,102,2,6,38,20,17,48,3,9,50,0]),([w14,w0,w3,w1,w2,w5,w4],[8,5,10,7,2,6,16,11,1,48,38,12,100,3,9,50,0]),([w52,w0,w3,w1,w2,w4],[16,13,14,15,3,4,6,19,9,78,21,73,5,10,61,48,0]),([w0,w3,w1,w11,w2,w4,w7],[6,13,3,2,15,9,21,1,33,11,23,7,63,4,51,49,0]),([w44,w0,w3,w1,w2,w4],[2,1,10,5,6,8,4,12,14,80,19,23,13,72,3,59,9,48,0]),([w53,w0,w3,w1,w2,w12,w4],[13,14,3,6,4,12,24,17,5,8,34,16,7,15,74,52,0]),([w57,w0,w3,w1,w2,w4],[2,1,10,5,6,8,4,16,7,123,19,21,62,3,84,15,48,0]),([w0,w3,w1,w2,w6,w7],[2,1,6,12,14,9,15,5,58,54,11,49,0]),([w0,w3,w1,w2,w4,w7,w29],[1,3,6,12,7,16,9,2,13,14,70,4,107,58,91,0]),([w34,w0,w3,w1,w2,w4,w7],[2,1,12,6,9,15,13,3,127,7,16,10,58,49,0])]
noncomputable def s4_G6x21:=[([w60,w0,w3,w1,w2,w4,w6],[4,14,5,10,1,2,12,13,11,6,18,16,48,79,3,15,54,49,0]),([w0,w3,w15,w1,w2,w4,w6],[4,11,6,10,5,14,19,18,2,22,1,48,77,3,15,54,49,0]),([w59,w0,w3,w1,w2,w4,w6],[10,4,5,14,1,11,19,13,2,6,38,22,48,102,3,15,49,0]),([w14,w0,w3,w1,w2,w4,w6],[4,10,5,14,2,6,12,11,1,48,38,16,100,3,15,49,0]),([w0,w3,w1,w12,w5,w4],[1,5,8,12,10,6,7,4,17,72,20,24,48,50,21,0]),([w0,w3,w1,w2,w4,w31],[2,1,6,5,7,10,11,58,53,12,54,48,16,13,3,4,8,0]),([w8,w0,w3,w1,w2,w4,w6],[2,11,5,14,4,13,1,6,10,12,16,35,71,3,49,48,50,0])]
noncomputable def s4_G6x22:=[([w9,w0,w3,w1,w2,w4,w51],[2,4,15,11,3,1,17,9,13,14,76,16,32,10,5,48,0]),([w53,w0,w3,w1,w2,w4],[16,13,14,15,3,4,6,20,5,91,1,21,74,8,7,104,48,0]),([w0,w3,w1,w2,w5,w4,w13],[1,6,8,16,10,7,23,24,37,2,13,62,3,5,50,49,0]),([w57,w0,w3,w1,w2,w4,w13],[1,10,6,4,8,16,23,7,3,37,2,13,62,15,5,52,0]),([w60,w0,w3,w1,w2,w4,w7],[3,15,9,7,1,2,12,17,11,6,18,16,48,14,83,4,58,49,0]),([w0,w3,w15,w1,w2,w4,w7],[3,11,6,7,9,15,20,18,2,22,1,48,14,81,4,58,49,0]),([w59,w0,w3,w1,w2,w4,w7],[7,3,9,15,1,11,20,17,2,6,38,22,48,14,112,4,49,0]),([w14,w0,w3,w1,w2,w4,w7],[3,7,9,15,2,6,12,11,1,48,38,16,14,109,4,49,0]),([w44,w0,w3,w1,w2,w12,w4],[1,5,8,6,4,12,21,17,14,3,34,2,72,10,9,52,0]),([w32,w0,w3,w1,w2,w5,w4],[11,6,1,8,2,10,7,129,5,12,16,13,14,53,50,0]),([w0,w3,w1,w12,w4,w7],[1,7,12,15,9,4,6,3,74,17,14,20,21,48,50,24,0])]
noncomputable def s4_D6:=(BN (BN (BN (BN (BN (BL s4_G6x0) (BN (BL s4_G6x1) (BL s4_G6x2))) (BL s4_G6x3)) (BN (BL s4_G6x4) (BN (BL s4_G6x5) (BL s4_G6x6)))) (BN (BN (BN (BL s4_G6x7) (BN (BL s4_G6x8) (BL s4_G6x9))) (BN (BL s4_G6x10) (BL s4_G6x11))) (BN (BN (BL s4_G6x12) (BL s4_G6x13)) (BL s4_G6x14)))) (BN (BN (BN (BL s4_G6x15) (BL s4_G6x16)) (BL s4_G6x17)) (BN (BL s4_G6x18) (BN (BN (BN (BL s4_G6x19) (BL s4_G6x20)) (BL s4_G6x21)) (BL s4_G6x22)))))
set_option maxHeartbeats 0 in theorem s4_C6x0 : K true s4_T s4_t 5 s4_D5 s4_G6x0 = true := rfl
set_option maxHeartbeats 0 in theorem s4_C6x1 : K true s4_T s4_t 5 s4_D5 s4_G6x1 = true := rfl
set_option maxHeartbeats 0 in theorem s4_C6x2 : K true s4_T s4_t 5 s4_D5 s4_G6x2 = true := rfl
set_option maxHeartbeats 0 in theorem s4_C6x3 : K true s4_T s4_t 5 s4_D5 s4_G6x3 = true := rfl
set_option maxHeartbeats 0 in theorem s4_C6x4 : K true s4_T s4_t 5 s4_D5 s4_G6x4 = true := rfl
set_option maxHeartbeats 0 in theorem s4_C6x5 : K true s4_T s4_t 5 s4_D5 s4_G6x5 = true := rfl
theorem s4_C6x6 : K true s4_T s4_t 5 s4_D5 s4_G6x6 = true := rfl
set_option maxHeartbeats 0 in theorem s4_C6x7 : K true s4_T s4_t 5 s4_D5 s4_G6x7 = true := rfl
set_option maxHeartbeats 0 in theorem s4_C6x8 : K true s4_T s4_t 5 s4_D5 s4_G6x8 = true := rfl
set_option maxHeartbeats 0 in theorem s4_C6x9 : K true s4_T s4_t 5 s4_D5 s4_G6x9 = true := rfl
set_option maxHeartbeats 0 in theorem s4_C6x10 : K true s4_T s4_t 5 s4_D5 s4_G6x10 = true := rfl
set_option maxHeartbeats 0 in theorem s4_C6x11 : K true s4_T s4_t 5 s4_D5 s4_G6x11 = true := rfl
set_option maxHeartbeats 0 in theorem s4_C6x12 : K true s4_T s4_t 5 s4_D5 s4_G6x12 = true := rfl
set_option maxHeartbeats 0 in theorem s4_C6x13 : K true s4_T s4_t 5 s4_D5 s4_G6x13 = true := rfl
set_option maxHeartbeats 0 in theorem s4_C6x14 : K true s4_T s4_t 5 s4_D5 s4_G6x14 = true := rfl
set_option maxHeartbeats 0 in theorem s4_C6x15 : K true s4_T s4_t 5 s4_D5 s4_G6x15 = true := rfl
set_option maxHeartbeats 0 in theorem s4_C6x16 : K true s4_T s4_t 5 s4_D5 s4_G6x16 = true := rfl
set_option maxHeartbeats 0 in theorem s4_C6x17 : K true s4_T s4_t 5 s4_D5 s4_G6x17 = true := rfl
set_option maxHeartbeats 0 in theorem s4_C6x18 : K true s4_T s4_t 5 s4_D5 s4_G6x18 = true := rfl
theorem s4_C6x19 : K true s4_T s4_t 5 s4_D5 s4_G6x19 = true := rfl
set_option maxHeartbeats 0 in theorem s4_C6x20 : K true s4_T s4_t 5 s4_D5 s4_G6x20 = true := rfl
set_option maxHeartbeats 0 in theorem s4_C6x21 : K true s4_T s4_t 5 s4_D5 s4_G6x21 = true := rfl
set_option maxHeartbeats 0 in theorem s4_C6x22 : K true s4_T s4_t 5 s4_D5 s4_G6x22 = true := rfl
theorem s4_I6 : LevelNT true s4_T 6 s4_D6 := (LN (LN (LN (LN (LN (LL s4_B s4_W s4_I5 s4_C6x0) (LN (LL s4_B s4_W s4_I5 s4_C6x1) (LL s4_B s4_W s4_I5 s4_C6x2))) (LL s4_B s4_W s4_I5 s4_C6x3)) (LN (LL s4_B s4_W s4_I5 s4_C6x4) (LN (LL s4_B s4_W s4_I5 s4_C6x5) (LL s4_B s4_W s4_I5 s4_C6x6)))) (LN (LN (LN (LL s4_B s4_W s4_I5 s4_C6x7) (LN (LL s4_B s4_W s4_I5 s4_C6x8) (LL s4_B s4_W s4_I5 s4_C6x9))) (LN (LL s4_B s4_W s4_I5 s4_C6x10) (LL s4_B s4_W s4_I5 s4_C6x11))) (LN (LN (LL s4_B s4_W s4_I5 s4_C6x12) (LL s4_B s4_W s4_I5 s4_C6x13)) (LL s4_B s4_W s4_I5 s4_C6x14)))) (LN (LN (LN (LL s4_B s4_W s4_I5 s4_C6x15) (LL s4_B s4_W s4_I5 s4_C6x16)) (LL s4_B s4_W s4_I5 s4_C6x17)) (LN (LL s4_B s4_W s4_I5 s4_C6x18) (LN (LN (LN (LL s4_B s4_W s4_I5 s4_C6x19) (LL s4_B s4_W s4_I5 s4_C6x20)) (LL s4_B s4_W s4_I5 s4_C6x21)) (LL s4_B s4_W s4_I5 s4_C6x22)))))
noncomputable def s4_G7x0:=[([w75,w0,w3,w1,w2,w4],[48,3,8,50,1,6,10,15,21,5,24,14,4,13,86,107,0]),([w0,w3,w1,w11,w2,w4],[6,4,8,13,51,15,9,2,48,3,63,73,19,21,23,1,10,5,0]),([w0,w3,w1,w2,w12,w4],[1,3,8,50,14,5,12,48,17,6,4,72,74,20,21,24,7,9,0]),([w8,w0,w3,w1,w2,w4],[2,3,8,14,50,5,11,1,48,4,13,71,75,16,12,7,9,0]),([w9,w0,w3,w1,w2,w4],[2,4,5,51,15,1,11,48,9,8,3,17,60,76,12,16,10,0]),([w10,w0,w3,w1,w2,w4],[2,3,4,7,49,10,11,13,48,8,17,56,65,12,16,14,15,0]),([w60,w0,w3,w1,w2,w4],[48,3,4,5,9,2,13,16,1,7,10,83,14,15,79,11,6,18,12,115,51,50,49,0]),([w0,w3,w15,w1,w2,w4],[48,3,4,8,11,6,7,5,9,10,14,15,77,81,18,2,19,20,22,88,52,51,50,49,0]),([w59,w0,w3,w1,w2,w4],[48,3,4,8,11,13,7,5,9,1,10,112,14,15,102,2,6,38,19,20,22,130,0]),([w14,w0,w3,w1,w2,w4],[48,3,4,8,2,6,7,5,9,12,10,14,15,100,109,11,38,16,133,52,0]),([w0,w3,w1,w2,w4,w13],[1,3,4,6,49,7,10,16,48,8,62,70,22,23,24,13,14,15,0]),([w0,w3,w1,w2,w70,w4],[48,3,8,2,50,11,10,15,13,5,1,14,12,16,98,4,97,0])]
noncomputable def s4_G7x1:=[([w0,w3,w1,w69,w2,w4],[48,4,8,2,51,1,7,14,12,9,17,15,11,16,3,82,93,0]),([w0,w3,w1,w2,w4,w83],[48,3,4,2,49,11,5,9,13,7,17,10,12,16,101,8,106,0]),([w0,w3,w1,w2,w4,w6],[2,1,10,51,6,5,4,49,11,14,54,12,48,16,13,15,0]),([w76,w0,w3,w1,w2,w4],[48,4,8,51,1,6,7,14,2,9,15,3,21,23,13,80,123,0]),([w86,w0,w3,w1,w2,w4],[48,3,4,49,13,6,5,9,23,7,24,10,8,1,78,91,0]),([w0,w3,w1,w2,w5,w4],[2,1,5,51,6,8,10,50,11,7,53,16,13,48,12,9,0]),([w0,w3,w1,w2,w4,w7],[2,1,7,50,16,6,9,3,49,15,58,11,48,12,13,14,0])]
noncomputable def s4_D7:=(BN (BL s4_G7x0) (BL s4_G7x1))
set_option maxHeartbeats 0 in theorem s4_C7x0 : K true s4_T s4_t 6 s4_D6 s4_G7x0 = true := rfl
set_option maxHeartbeats 0 in theorem s4_C7x1 : K true s4_T s4_t 6 s4_D6 s4_G7x1 = true := rfl
theorem s4_I7 : LevelNT true s4_T 7 s4_D7 := (LN (LL s4_B s4_W s4_I6 s4_C7x0) (LL s4_B s4_W s4_I6 s4_C7x1))
noncomputable def s4_G8x0:=[([w0,w3,w1,w2,w4],[2,1,7,10,5,6,8,3,4,11,9,51,50,12,49,16,13,14,15,0])]
noncomputable def s4_D8:=(BL s4_G8x0)
theorem s4_C8x0 : K true s4_T s4_t 7 s4_D7 s4_G8x0 = true := rfl
theorem s4_I8 : LevelNT true s4_T 8 s4_D8 := (LL s4_B s4_W s4_I7 s4_C8x0)
theorem s4_L : LowN true s4_R s4_T 9 := lowSearchT s4_B s4_I8 48 (rfl)
def stop_T : Nat := 0xeee0e8e0eae0e0a0eee0e8e0eae0e0a0
def stop_R : List Nat := [0,1,2,3,4,5]
def stop_E : List (Nat × Nat × Nat) := [(0,4,5),(1,12,14),(2,1,5),(3,6,14),(4,6,22),(5,6,38)]
theorem stop_B : baseOK stop_T stop_R stop_E = true := rfl
def stop_Z : List SliceD := [(0xcccccccccccccccccccccccccccccccc,9,[2,3,0,4,5])]
theorem stop_Y : ∀ s ∈ stop_Z, SliceN true stop_R stop_T s := by
  unfold stop_Z
  simp only [List.forall_mem_cons]
  exact ⟨mkSlice (w:=2) stop_B s4_B s4_L rfl,by simp⟩
def stop_C : RTree (Nat × List (Nat × Nat × Nat)) := (RL (0,[]))
def stop_t : Tabs := (1,0,stop_C.map (mkCut true stop_Z),RE,RE)
theorem stop_W : TabsP true stop_R stop_T stop_t := ⟨cutsGoodT stop_Y (rfl),RTree.allB_ok (rfl),RTree.allB_ok (rfl)⟩
noncomputable def stop_D8 : BTree StP := BL []
theorem stop_I8 : LevelNT true stop_T 8 stop_D8 := levelEmpty
noncomputable def stop_G9x0:=[([w0,w3,w1,w2,w4,w355],[1])]
noncomputable def stop_D9:=(BL stop_G9x0)
theorem stop_C9x0 : K true stop_T stop_t 8 stop_D8 stop_G9x0 = true := rfl
theorem stop_I9 : LevelNT true stop_T 9 stop_D9 := (LL stop_B stop_W stop_I8 stop_C9x0)
theorem stop_L : LowN true stop_R stop_T 10 := lowSearchT stop_B stop_I9 47 (rfl)


def target (x : Fin 6 → Bool) : Bool := Nat.testBit (4007717088 * 2 ^ 32 + 3940606112) (∑ i : Fin 6, if x i then 2 ^ (i : ℕ) else 0)
def theInputs : List Sig := rootsW [0,1,2,3,4,5]
def graph : Sig := W stop_T
theorem graph_0 : bit ⟨0, by omega⟩ graph = false := by decide +kernel
theorem graph_proper : proper graph := (baseOK_ok stop_B).prop
def sample (r : Row) (i : Fin 6) : Bool := bit r (theInputs.getD i.val zero)
theorem theList : List.ofFn (fun i : Fin 6 => theInputs.getD i.val zero) = theInputs := rfl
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
    (computes : ∀ x : Fin 6 → Bool, C.eval (List.ofFn x) = target x) :
    (execute C.gates theInputs).getD C.output zero = graph := by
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

theorem excludes {u : Bool} {L : Nat} (low : LowN u [0,1,2,3,4,5] stop_T L) :
    ∀ k, k < L → ¬Live u graph k theInputs.toFinset := by
  intro k small run
  have steps := list_run run theInputs (by decide +kernel) rfl
  obtain ⟨q, bank, built, hit, limit⟩ := contraction (observe_proper graph_proper)
    steps (theInputs.map observe) Reach.start (fun _ h => Or.inl h)
  have bound := low q bank built hit
  omega


open PEqualNP.MetaComplexity
def tableWitness : Circuit := ⟨[⟨.and, [1, 0]⟩, ⟨.or, [4, 3]⟩, ⟨.and, [6, 5]⟩, ⟨.and, [7, 2]⟩, ⟨.or, [8, 4]⟩, ⟨.or, [9, 5]⟩, ⟨.and, [10, 3]⟩, ⟨.and, [11, 1]⟩, ⟨.or, [12, 2]⟩, ⟨.or, [0, 13]⟩, ⟨.and, [15, 14]⟩], 16⟩

theorem witnessMono : Monotone2 tableWitness := by
  simp [Monotone2, tableWitness]

set_option maxHeartbeats 0 in
theorem witnessEval : ∀ x : Fin 6 → Bool, tableWitness.eval (List.ofFn x) = target x := by
  decide +kernel

theorem mainProof (s : ℕ) (h : HasCircuitSize 6 target s) :
    ∃ C : Circuit, Monotone2 C ∧ C.size ≤ s ∧ ∀ x : Fin 6 → Bool, C.eval (List.ofFn x) = target x := by
  classical
  obtain ⟨C, legal, hs, correct⟩ := h
  by_cases h0 : C.gates.countP isNot = 0
  · refine ⟨C, ?_, hs, correct⟩
    intro g hg
    obtain ⟨hop, hlen⟩ := legal g hg
    refine ⟨?_, hlen⟩
    have hng : isNot g = false := by
      cases h' : isNot g
      · rfl
      · have : 0 < C.gates.countP isNot := List.countP_pos_iff.mpr ⟨g, hg, h'⟩
        omega
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hop ⊢
    rcases hop with h1 | h2 | h3
    · exact Or.inl h1
    · exact Or.inr h2
    · simp [isNot, h3] at hng
  · have hpart := countP_part isNot C.gates
    obtain ⟨k, hk, run⟩ := physical_true C legal correct
    have hge : 10 ≤ k := by
      by_contra hlt
      exact excludes (u:=true) (L:=10) stop_L k (by omega) run
    have hsz : tableWitness.size ≤ s := by
      have hlen : tableWitness.size = 11 := rfl
      have hcsz : C.size = C.gates.length := rfl
      omega
    exact ⟨tableWitness, witnessMono, hsz, witnessEval⟩

end PEqualNP.Outside.L_meta_123255

theorem PEqualNP.Outside.L_meta_123255 : (∀ s : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => Nat.testBit (4007717088 * 2 ^ 32 + 3940606112) (∑ i : Fin 6, if x i then 2 ^ (i : ℕ) else 0)) s → ∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.Monotone2 C ∧ C.size ≤ s ∧ ∀ x : Fin 6 → Bool, C.eval (List.ofFn x) = Nat.testBit (4007717088 * 2 ^ 32 + 3940606112) (∑ i : Fin 6, if x i then 2 ^ (i : ℕ) else 0)) :=
  PEqualNP.Outside.L_meta_123255.mainProof
