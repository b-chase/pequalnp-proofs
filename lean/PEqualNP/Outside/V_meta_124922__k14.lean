import PEqualNP.Defs
import PEqualNP.Defs.MetaComplexityLgpMono
import PEqualNP.Defs.NestedCoverCircuit
import PEqualNP.Defs.Represents
import PEqualNP.Defs.NotBracket
namespace PEqualNP.Outside.V_meta_124922__k14

open Nat (lor land xor beq ble sub add succ shiftRight)
open Bool (false_eq_true or_eq_true and_eq_true and_eq_true_iff)
open List (mem_map mem_cons mem_append mem_reverse any_append any_nil all_cons all_append all_reverse length_append length_cons length_nil)
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity
section Live
variable {α:Type} [DecidableEq α] (bop:α->α->Finset α) (uop:α->Finset α) (goal:α)
def j4:ℕ->ℕ->Finset α->Prop
 | 0,_,av=>goal ∈ av
 | k+1,nu,av=>j4 k nu av \/
   (∃ a ∈ av,∃ b ∈ av,a≠b/\∃ z ∈ bop a b,j4 k nu (insert z av)) \/
   (0 < nu/\∃ a ∈ av,∃ z ∈ uop a,j4 k (nu - 1) (insert z av))
def l6:ℕ->ℕ->Finset α->Finset α->Prop
 | 0,_,av0,av=>av ⊆ av0
 | u+1,un,av0,av=>l6 u un av0 av \/
   (∃ a ∈ av0,∃ b ∈ av0,a≠b/\∃ z ∈ bop a b,l6 u un (insert z av0) av) \/
   (0 < un/\∃ a ∈ av0,∃ z ∈ uop a,l6 u (un - 1) (insert z av0) av)
def Dn (e:Bool) (A:Finset α) (z:α):Prop :=
 match e with
 | false=>∃ a b,a≠b/\A={a,b}/\z ∈ bop a b
 | true=>∃ a,A={a}/\z ∈ uop a
def o8 (e:Bool) (s:Finset α) (z:α) (s':Finset α):Prop:=∃ A rest:Finset α,Dn bop uop e A z/\z ∉ s/\s=A ∪ rest/\s'=insert z rest
def i3:ℕ->List α->Finset α->Prop
 | _,[],s=>s={goal}
 | nu,z::zs,s=>∃ s',
   (o8 bop uop false s z s'/\i3 nu zs s') \/
   (0 < nu/\o8 bop uop true s z s'/\i3 (nu - 1) zs s')
variable {bop uop goal}
theorem A7 {k e nu2:ℕ} {av:Finset α} (h:j4 bop uop goal k e av) (f:e<=nu2) :
  j4 bop uop goal k nu2 av:=by
 induction k generalizing e nu2 av with
 | zero=>exact h
 | succ k ih =>
  rcases h with skip | ⟨a,ha,b,hb,i,z,hz,tail⟩ | ⟨hpos,a,ha,z,hz,tail⟩
  . exact Or.inl (ih skip f)
  . exact Or.inr (Or.inl ⟨a,ha,b,hb,i,z,hz,ih tail f⟩)
  . exact Or.inr (Or.inr ⟨by omega,a,ha,z,hz,ih tail (by omega)⟩)
theorem M8 {k n e nu2:ℕ} {av:Finset α} (h:j4 bop uop goal k e av)
  (i:k<=n) (f:e<=nu2):j4 bop uop goal n nu2 av:=by
 have h1:j4 bop uop goal k nu2 av:=A7 h f
 induction i with
 | refl=>exact h1
 | step _ ih=>exact Or.inl ih
theorem C5 {k nu:ℕ} {f av2:Finset α} (h:j4 bop uop goal k nu f) (e:f ⊆ av2) :
  j4 bop uop goal k nu av2:=by
 induction k generalizing nu f av2 with
 | zero=>exact e h
 | succ k ih =>
  rcases h with skip | ⟨a,ha,b,hb,j,z,hz,tail⟩ | ⟨i,a,ha,z,hz,tail⟩
  . exact Or.inl (ih skip e)
  . exact Or.inr (Or.inl ⟨a,e ha,b,e hb,j,z,hz,ih tail (Finset.insert_subset_insert z e)⟩)
  . exact Or.inr (Or.inr ⟨i,a,e ha,z,hz,ih tail (Finset.insert_subset_insert z e)⟩)
theorem S9 {u un:ℕ} {e j av2:Finset α}
  (h:l6 bop uop u un e j) (f:av2 ⊆ j):l6 bop uop u un e av2:=by
 induction u generalizing un e with
 | zero=>exact f.trans h
 | succ u ih =>
  rcases h with skip | ⟨a,ha,b,hb,k,z,hz,tail⟩ | ⟨i,a,ha,z,hz,tail⟩
  . exact Or.inl (ih skip)
  . exact Or.inr (Or.inl ⟨a,ha,b,hb,k,z,hz,ih tail⟩)
  . exact Or.inr (Or.inr ⟨i,a,ha,z,hz,ih tail⟩)
theorem Cm {u un m mn:ℕ} {av0 av:Finset α}
  (hr:l6 bop uop u un av0 av) (hb:j4 bop uop goal m mn av) :
  j4 bop uop goal (u+m) (un+mn) av0:=by
 induction u generalizing un av0 with
 | zero=>simpa using A7 (C5 hb hr) (Nat.le_add_left mn un)
 | succ u ih =>
  rw [Nat.succ_add]
  rcases hr with skip | ⟨a,ha,b,hb',f,z,hz,tail⟩ | ⟨hpos,a,ha,z,hz,tail⟩
  . exact Or.inl (ih skip)
  . exact Or.inr (Or.inl ⟨a,ha,b,hb',f,z,hz,ih tail⟩)
  . have e:un - 1+mn=un+mn - 1:=by omega
    exact Or.inr (Or.inr ⟨by omega,a,ha,z,hz,e ▸ ih tail⟩)
theorem Bw {u un:ℕ} {e av:Finset α} (h:l6 bop uop u un e av) :
 l6 bop uop (u+1) un e av:=Or.inl h
theorem By {u un:ℕ} {e av:Finset α} (h:l6 bop uop u un e av)
  {a b z:α} (ha:a ∈ av) (hb:b ∈ av) (j:a≠b) (hz:z ∈ bop a b) :
  l6 bop uop (u+1) un e (insert z av):=by
 induction u generalizing un e with
 | zero =>
  exact Or.inr (Or.inl ⟨a,h ha,b,h hb,j,z,hz,Finset.insert_subset_insert z h⟩)
 | succ u ih =>
  rcases h with skip | ⟨x,hx,y,hy,i,w,hw,tail⟩ | ⟨f,x,hx,w,hw,tail⟩
  . exact Or.inl (ih skip)
  . exact Or.inr (Or.inl ⟨x,hx,y,hy,i,w,hw,ih tail⟩)
  . exact Or.inr (Or.inr ⟨f,x,hx,w,hw,ih tail⟩)
theorem Bz {u un:ℕ} {e av:Finset α} (h:l6 bop uop u un e av)
  {a z:α} (ha:a ∈ av) (hz:z ∈ uop a) :
  l6 bop uop (u+1) (un+1) e (insert z av):=by
 induction u generalizing un e with
 | zero =>
  exact Or.inr (Or.inr ⟨Nat.zero_lt_succ un,a,h ha,z,hz,Finset.insert_subset_insert z h⟩)
 | succ u ih =>
  rcases h with skip | ⟨x,hx,y,hy,f,w,hw,tail⟩ | ⟨hpos,x,hx,w,hw,tail⟩
  . exact Or.inl (ih skip)
  . exact Or.inr (Or.inl ⟨x,hx,y,hy,f,w,hw,ih tail⟩)
  . have i:(un - 1)+1=un:=by omega
    exact Or.inr (Or.inr ⟨Nat.zero_lt_succ un,x,hx,w,hw,by simpa [i] using ih tail⟩)
theorem Bt {u un:ℕ} {j s s':Finset α} {z:α} {h:Bool}
  (hr:l6 bop uop u un j s) (hs:o8 bop uop h s z s') :
  l6 bop uop (u+1) (un+h.toNat) j s':=by
 rcases hs with ⟨A,rest,i,_,e,rfl⟩
 have f:rest ⊆ s:=e ▸ Finset.subset_union_right
 cases h with
 | false =>
  rcases i with ⟨a,b,k,rfl,hz⟩
  have ha:a ∈ s:=e ▸ Finset.mem_union_left _ (by simp)
  have hb:b ∈ s:=e ▸ Finset.mem_union_left _ (by simp)
  simpa using S9 (By hr ha hb k hz) (Finset.insert_subset_insert z f)
 | true =>
  rcases i with ⟨a,rfl,hz⟩
  have ha:a ∈ s:=e ▸ Finset.mem_union_left _ (by simp)
  simpa using S9 (Bz hr ha hz) (Finset.insert_subset_insert z f)
theorem Bu {e nu2:ℕ} {zs:List α} {s:Finset α}
  (h:i3 bop uop goal e zs s) (j:e<=nu2) :
  i3 bop uop goal nu2 zs s:=by
 induction zs generalizing e nu2 s with
 | nil=>exact h
 | cons z zs ih =>
  rcases h with ⟨s',⟨i,f⟩ | ⟨hpos,i,f⟩⟩
  . exact ⟨s',Or.inl ⟨i,ih f j⟩⟩
  . exact ⟨s',Or.inr ⟨by omega,i,ih f (by omega)⟩⟩
theorem Ck {k nu:ℕ} {av:Finset α} (h:j4 bop uop goal k nu av) :
  ∃ zs:List α,zs.length<=k/\∃ s ⊆ av,i3 bop uop goal nu zs s:=by
 induction k generalizing nu av with
 | zero=>exact ⟨[],Nat.le_refl 0,{goal},Finset.singleton_subset_iff.mpr h,rfl⟩
 | succ k ih =>
  rcases h with skip | ⟨a,ha,b,hb,n,z,hz,tail⟩ | ⟨m,a,ha,z,hz,tail⟩
  . obtain ⟨zs,e,s,hs,l⟩:=ih skip
    exact ⟨zs,Nat.le_succ_of_le e,s,hs,l⟩
  . obtain ⟨zs,e,t,ht,l⟩:=ih tail
    by_cases sub:t ⊆ av
    . exact ⟨zs,Nat.le_succ_of_le e,t,sub,l⟩
    . have i:z ∈ t:=by
       by_contra hn;apply sub;intro u hu
       rcases Finset.mem_insert.mp (ht hu) with rfl | ok
       . exact False.elim (hn hu)
       . exact ok
      have f:z ∉ av:=fun hh=>sub ((Finset.insert_eq_of_mem hh) ▸ ht)
      let rest:=t.erase z
      have j:rest ⊆ av:=by
       intro u hu;have hu':=Finset.mem_erase.mp hu;exact (Finset.mem_insert.mp (ht hu'.2)).resolve_left hu'.1
      let s:Finset α:=({a,b}:Finset α) ∪ rest
      have hs:s ⊆ av:=Finset.union_subset (Finset.insert_subset ha (Finset.singleton_subset_iff.mpr hb)) j;refine ⟨z::zs,Nat.succ_le_succ e,s,hs,insert z rest,
       Or.inl ⟨⟨{a,b},rest,⟨a,b,n,rfl,hz⟩,fun hm=>f (hs hm),rfl,rfl⟩,?_⟩⟩
      simpa [rest,Finset.insert_erase i] using l
  . obtain ⟨zs,e,t,ht,l⟩:=ih tail
    by_cases sub:t ⊆ av
    . exact ⟨zs,Nat.le_succ_of_le e,t,sub,Bu l (by omega)⟩
    . have i:z ∈ t:=by
       by_contra hn;apply sub;intro u hu
       rcases Finset.mem_insert.mp (ht hu) with rfl | ok
       . exact False.elim (hn hu)
       . exact ok
      have f:z ∉ av:=fun hh=>sub ((Finset.insert_eq_of_mem hh) ▸ ht)
      let rest:=t.erase z
      have j:rest ⊆ av:=by
       intro u hu;have hu':=Finset.mem_erase.mp hu;exact (Finset.mem_insert.mp (ht hu'.2)).resolve_left hu'.1
      let s:Finset α:={a} ∪ rest
      have hs:s ⊆ av:=Finset.union_subset (Finset.singleton_subset_iff.mpr ha) j;refine ⟨z::zs,Nat.succ_le_succ e,s,hs,insert z rest,
       Or.inr ⟨m,⟨{a},rest,⟨a,rfl,hz⟩,fun hm=>f (hs hm),rfl,rfl⟩,?_⟩⟩
      simpa [rest,Finset.insert_erase i] using l
theorem Bo {nu:ℕ} {zs:List α} {s:Finset α} (h:i3 bop uop goal nu zs s) :
  j4 bop uop goal zs.length nu s:=by
 induction zs generalizing nu s with
 | nil=>change s={goal} at h;rw [h];exact Finset.mem_singleton_self goal
 | cons z zs ih =>
  rcases h with ⟨s',⟨⟨A,rest,j,_,e,rfl⟩,i⟩ | ⟨k,⟨A,rest,j,_,e,rfl⟩,i⟩⟩
  . have hb:=ih i
    have f:insert z rest ⊆ insert z s:=Finset.insert_subset_insert z (e ▸ Finset.subset_union_right)
    rcases j with ⟨a,b,l,rfl,hz⟩
    exact Or.inr (Or.inl ⟨a,e ▸ Finset.mem_union_left _ (by simp),
     b,e ▸ Finset.mem_union_left _ (by simp),l,z,hz,C5 hb f⟩)
  . have hb:=ih i
    have f:insert z rest ⊆ insert z s:=Finset.insert_subset_insert z (e ▸ Finset.subset_union_right)
    rcases j with ⟨a,rfl,hz⟩
    exact Or.inr (Or.inr ⟨k,a,e ▸ Finset.mem_union_left _ (by simp),z,hz,C5 hb f⟩)
theorem m7 {nu:ℕ} {zs:List α} {s:Finset α} (h:i3 bop uop goal nu zs s) :
  s.card<=zs.length+1:=by
 induction zs generalizing nu s with
 | nil=>change s={goal} at h;simp [h]
 | cons z zs ih =>
  rcases h with ⟨s',⟨⟨A,rest,⟨a,b,_,rfl,_⟩,e,rfl,rfl⟩,i⟩ |
            ⟨_,⟨A,rest,⟨a,rfl,_⟩,e,rfl,rfl⟩,i⟩⟩
  . have f:z ∉ rest:=fun hm=>e (Finset.mem_union_right _ hm)
    have ht:=ih i;rw [Finset.card_insert_of_notMem f] at ht;have hu:=Finset.card_union_le ({a,b}:Finset α) rest;have h1:=Finset.card_insert_le a {b};simp only [Finset.card_singleton] at h1;simp only [length_cons];omega
  . have f:z ∉ rest:=fun hm=>e (Finset.mem_union_right _ hm)
    have ht:=ih i;rw [Finset.card_insert_of_notMem f] at ht;have hu:=Finset.card_union_le ({a}:Finset α) rest;simp only [Finset.card_singleton,length_cons] at hu ⊢;omega
theorem Qh (D:α->Prop) (hd:D goal)
  (i:∀ a b,∀ z ∈ bop a b,D z->D a\/D b)
  (f:∀ a,∀ z ∈ uop a,D z->D a)
  {nu:ℕ} {zs:List α} {s:Finset α} (h:i3 bop uop goal nu zs s):∃ w ∈ s,D w:=by
 induction zs generalizing nu s with
 | nil=>change s={goal} at h;exact ⟨goal,by simp [h],hd⟩
 | cons z zs ih =>
  rcases h with ⟨s',⟨⟨A,rest,⟨a,b,_,rfl,hz⟩,_,rfl,rfl⟩,e⟩ |
            ⟨_,⟨A,rest,⟨a,rfl,hz⟩,_,rfl,rfl⟩,e⟩⟩
  . obtain ⟨w,hw,hD⟩:=ih e
    rcases Finset.mem_insert.mp hw with rfl | hw
    . rcases i a b w hz hD with ha | hb
      . exact ⟨a,Finset.mem_union_left _ (by simp),ha⟩
      . exact ⟨b,Finset.mem_union_left _ (by simp),hb⟩
    . exact ⟨w,Finset.mem_union_right _ hw,hD⟩
  . obtain ⟨w,hw,hD⟩:=ih e
    rcases Finset.mem_insert.mp hw with rfl | hw
    . exact ⟨a,Finset.mem_union_left _ (by simp),f a w hz hD⟩
    . exact ⟨w,Finset.mem_union_right _ hw,hD⟩
theorem Qi (D:α->Prop) (hd:D goal)
  (f:∀ a b,∀ z ∈ bop a b,D z->D a\/D b)
  {zs:List α} {s:Finset α} (h:i3 bop uop goal 0 zs s):∃ w ∈ s,D w:=by
 induction zs generalizing s with
 | nil=>change s={goal} at h;exact ⟨goal,by simp [h],hd⟩
 | cons z zs ih =>
  rcases h with ⟨s',⟨⟨A,rest,⟨a,b,_,rfl,hz⟩,_,rfl,rfl⟩,i⟩ | ⟨e,_,_⟩⟩
  . obtain ⟨w,hw,hD⟩:=ih i
    rcases Finset.mem_insert.mp hw with rfl | hw
    . rcases f a b w hz hD with ha | hb
      . exact ⟨a,Finset.mem_union_left _ (by simp),ha⟩
      . exact ⟨b,Finset.mem_union_left _ (by simp),hb⟩
    . exact ⟨w,Finset.mem_union_right _ hw,hD⟩
  . exact absurd e (Nat.not_lt_zero 0)
theorem T4 (D:α->Prop) (hd:D goal)
  (k:∀ a b,∀ z ∈ bop a b,D z->D a\/D b)
  {nu:ℕ} {zs:List α} {s:Finset α} (h:i3 bop uop goal nu zs s) (hc:s.card=zs.length+1) :
  ∃ w ∈ s,D w:=by
 induction zs generalizing nu s with
 | nil=>change s={goal} at h;exact ⟨goal,by simp [h],hd⟩
 | cons z zs ih =>
  rcases h with ⟨s',⟨⟨A,rest,⟨a,b,_,rfl,hz⟩,e,rfl,rfl⟩,j⟩ |
            ⟨_,⟨A,rest,⟨a,rfl,_⟩,e,rfl,rfl⟩,j⟩⟩
  . have i:z ∉ rest:=fun hm=>e (Finset.mem_union_right _ hm)
    have ht:=m7 j;rw [Finset.card_insert_of_notMem i] at ht;have hu:=Finset.card_union_le ({a,b}:Finset α) rest;have h1:=Finset.card_insert_le a {b};simp only [Finset.card_singleton] at h1;have hcard':(insert z rest).card=zs.length+1:=by
     rw [Finset.card_insert_of_notMem i];simp only [length_cons] at hc;omega
    obtain ⟨w,hw,hD⟩:=ih j hcard'
    rcases Finset.mem_insert.mp hw with rfl | hw
    . rcases k a b w hz hD with ha | hb
      . exact ⟨a,Finset.mem_union_left _ (by simp),ha⟩
      . exact ⟨b,Finset.mem_union_left _ (by simp),hb⟩
    . exact ⟨w,Finset.mem_union_right _ hw,hD⟩
  . have i:z ∉ rest:=fun hm=>e (Finset.mem_union_right _ hm)
    have ht:=m7 j;rw [Finset.card_insert_of_notMem i] at ht;have hu:=Finset.card_union_le ({a}:Finset α) rest;simp only [Finset.card_singleton,length_cons] at hu hc;omega
end Live
section Por
variable (bop:ℕ->ℕ->Finset ℕ) (uop:ℕ->Finset ℕ) (goal:ℕ)
def G5 (e:Bool) (ls:ℕ) (s:Finset ℕ) (z:ℕ) (s':Finset ℕ):Prop:=∃ A rest:Finset ℕ,Dn bop uop e A z/\(ls=0\/ls ∈ A\/ls < z)/\z ∉ s/\s=A ∪ rest/\s'=insert z rest
def l9:ℕ->ℕ->List ℕ->Finset ℕ->Prop
 | _,_,[],s=>s={goal}
 | nu,ls,z::zs,s=>∃ s',
   (G5 bop uop false ls s z s'/\l9 nu z zs s') \/
   (0 < nu/\G5 bop uop true ls s z s'/\l9 (nu - 1) z zs s')
variable {bop uop goal}
theorem m3 {nu ls:ℕ} {zs:List ℕ} {s:Finset ℕ} (h:l9 bop uop goal nu ls zs s) :
  i3 bop uop goal nu zs s:=by
 induction zs generalizing nu ls s with
 | nil=>exact h
 | cons z zs ih =>
  rcases h with ⟨s',⟨⟨A,rest,f,_,hz,hs,hs'⟩,e⟩ | ⟨i,⟨A,rest,f,_,hz,hs,hs'⟩,e⟩⟩
  . exact ⟨s',Or.inl ⟨⟨A,rest,f,hz,hs,hs'⟩,ih e⟩⟩
  . exact ⟨s',Or.inr ⟨i,⟨A,rest,f,hz,hs,hs'⟩,ih e⟩⟩
theorem Qn {nu ls:ℕ} {zs:List ℕ} {s:Finset ℕ}
  (h:l9 bop uop goal nu ls zs s) (hc:s.card=zs.length+1) :
  l9 bop uop goal 0 ls zs s:=by
 induction zs generalizing nu ls s with
 | nil=>exact h
 | cons z zs ih =>
  rcases h with ⟨s',⟨⟨A,rest,k,l,e,hs,rfl⟩,j⟩ | ⟨_,⟨A,rest,k,_,e,hs,rfl⟩,j⟩⟩
  . have i:z ∉ rest:=fun hm=>e (hs ▸ Finset.mem_union_right _ hm)
    have ht:=m7 (m3 j);rw [Finset.card_insert_of_notMem i] at ht
    rcases k with ⟨a,b,m,rfl,hz⟩
    have hu:=Finset.card_union_le ({a,b}:Finset ℕ) rest;have h1:=Finset.card_insert_le a {b};simp only [Finset.card_singleton] at h1;have hcard':(insert z rest).card=zs.length+1:=by
     rw [Finset.card_insert_of_notMem i];rw [hs] at hc;simp only [length_cons] at hc;omega
    exact ⟨insert z rest,Or.inl ⟨⟨{a,b},rest,⟨a,b,m,rfl,hz⟩,l,e,hs,rfl⟩,ih j hcard'⟩⟩
  . have i:z ∉ rest:=fun hm=>e (hs ▸ Finset.mem_union_right _ hm)
    have ht:=m7 (m3 j);rw [Finset.card_insert_of_notMem i] at ht
    rcases k with ⟨a,rfl,_⟩
    have hu:=Finset.card_union_le ({a}:Finset ℕ) rest;rw [hs] at hc;simp only [Finset.card_singleton,length_cons] at hu hc;omega
lemma Ro {q p:Bool} {s0 s1 g9:Finset ℕ} {z1 z2:ℕ}
  (h1:o8 bop uop q s0 z1 s1) (h2:o8 bop uop p s1 z2 g9)
  (a1:¬ G5 bop uop p z1 s1 z2 g9) :
  (∃ s' ⊆ s0,o8 bop uop q s' z1 g9) \/
  (z2 < z1/\∃ sm,o8 bop uop p s0 z2 sm/\o8 bop uop q sm z1 g9):=by
 rcases h1 with ⟨A1,r1,y,k,hs0,hs1⟩
 rcases h2 with ⟨A2,r2,v,j,hs1',z⟩
 have aa:z1≠z2:=fun he=>j (hs1 ▸ he ▸ Finset.mem_insert_self _ _);have o:¬ (z1=0\/z1 ∈ A2\/z1 < z2):=fun hc =>
  a1 ⟨A2,r2,v,hc,j,hs1',z⟩
 have i:z1 ∉ A2:=fun hm=>o (Or.inr (Or.inl hm));have ab:z2 < z1:=by
  have hle:z2<=z1:=Nat.le_of_not_lt (fun h=>o (Or.inr (Or.inr h)));omega
 have t:z1 ∈ r2:=by
  have hm:z1 ∈ A2 ∪ r2:=hs1' ▸ hs1 ▸ Finset.mem_insert_self _ _;exact (Finset.mem_union.mp hm).resolve_left i
 let Q:=r2.erase z1
 have u:z1 ∉ Q:=Finset.notMem_erase z1 r2;have f:r2=insert z1 Q:=(Finset.insert_erase t).symm;have m:z1 ∉ r1:=fun hm=>k (hs0 ▸ Finset.mem_union_right _ hm);have e:r1=A2 ∪ Q:=by
  ext x
  have a2:x ∈ insert z1 r1<->x ∈ insert z1 (A2 ∪ Q):=by
   have:insert z1 r1=A2 ∪ insert z1 Q:=by rw [<- hs1,hs1',<- f]
   rw [this,Finset.union_insert]
  by_cases hx:x=z1
  . subst hx;simp [m,i,u]
  . simpa [Finset.mem_insert,hx] using a2
 by_cases n:z2 ∈ s0
 . left
   have l:z2 ∉ r1:=fun hm=>j (hs1 ▸ Finset.mem_insert_of_mem hm);have r:z2 ∈ A1:=(Finset.mem_union.mp (hs0 ▸ n)).resolve_right l;refine ⟨A1 ∪ Q,?_,A1,insert z2 Q,y,?_,?_,?_⟩
   . rw [hs0,e];exact Finset.union_subset_union_right Finset.subset_union_right
   . intro hm;exact k (hs0 ▸ (Finset.union_subset_union_right (e ▸ Finset.subset_union_right)) hm)
   . ext x;simp only [Finset.mem_union,Finset.mem_insert]
     constructor
     . rintro (h | h)
       . exact Or.inl h
       . exact Or.inr (Or.inr h)
     . rintro (h | rfl | h)
       . exact Or.inl h
       . exact Or.inl r
       . exact Or.inr h
   . rw [z,f,Finset.insert_comm]
 . right
   refine ⟨ab,insert z2 (A1 ∪ Q),
    ⟨A2,A1 ∪ Q,v,n,?_,rfl⟩,
    ⟨A1,insert z2 Q,y,?_,?_,?_⟩⟩
   . rw [hs0,e];ext x;simp only [Finset.mem_union];tauto
   . intro hm;rcases Finset.mem_insert.mp hm with he | hm'
     . exact aa he
     . exact k (hs0 ▸ (Finset.union_subset_union_right (e ▸ Finset.subset_union_right)) hm')
   . rw [Finset.union_insert]
   . rw [z,f,Finset.insert_comm]
def D1:List ℕ->List ℕ->Prop
 | [],[]=>False
 | a::xs,b::ys=>a < b\/(a=b/\D1 xs ys)
 | _,_=>False
lemma Qm (e:List ℕ) {xs ys:List ℕ} (h:D1 xs ys) :
  D1 (e++xs) (e++ys):=by
 induction e with
 | nil=>exact h
 | cons a e ih=>exact Or.inr ⟨rfl,ih⟩
lemma Sa:∀ (t:ℕ) (P:List ℕ->Prop),
  (∃ xs,xs.length=t/\P xs) ->
  ∃ xs,xs.length=t/\P xs/\∀ ys,ys.length=t->P ys->¬ D1 ys xs:=by
 intro t;induction t with
 | zero =>
  intro P ⟨xs,f,hP⟩;have hx:xs=[]:=List.eq_nil_of_length_eq_zero f;subst hx;exact ⟨[],rfl,hP,fun ys k _=>by rw [List.eq_nil_of_length_eq_zero k];exact id⟩
 | succ t ih =>
  intro P hex
  classical
  have e:∃ a:ℕ,∃ tl:List ℕ,tl.length=t/\P (a::tl):=by
   rcases hex with ⟨xs,f,hP⟩
   cases xs with
   | nil=>simp at f
   | cons a tl=>exact ⟨a,tl,succ.inj f,hP⟩
  let a0:=Nat.find e
  have ha0:∃ tl:List ℕ,tl.length=t/\P (a0::tl):=Nat.find_spec e;obtain ⟨tl0,i,l,h⟩:=ih (fun tl=>P (a0::tl)) ha0;refine ⟨a0::tl0,by simp [i],l,fun ys k m j=>?_⟩
  cases ys with
  | nil=>simp at k
  | cons b yt =>
   rcases j with n | ⟨rfl,hlex'⟩
   . exact Nat.find_min e n ⟨yt,succ.inj k,m⟩
   . exact h yt (succ.inj k) m hlex'
def q1 (f:ℕ->ℕ->Finset ℕ) (e:ℕ->Finset ℕ):ℕ->List ℕ->Finset ℕ->Finset ℕ->Prop
 | un,[],s0,s=>un=0/\s=s0
 | un,z::zs,s0,s=>∃ sm,
   (o8 f e false s0 z sm/\q1 f e un zs sm s) \/
   (0 < un/\o8 f e true s0 z sm/\q1 f e (un - 1) zs sm s)
lemma Qz {u1 u2:ℕ} {p q:List ℕ} {s0 s1 g9:Finset ℕ}
  (h1:q1 bop uop u1 p s0 s1) (h2:q1 bop uop u2 q s1 g9) :
  q1 bop uop (u1+u2) (p++q) s0 g9:=by
 induction p generalizing u1 s0 with
 | nil=>rcases h1 with ⟨rfl,rfl⟩;simpa using h2
 | cons z p ih =>
  rcases h1 with ⟨sm,⟨hs,e⟩ | ⟨hpos,hs,e⟩⟩
  . exact ⟨sm,Or.inl ⟨hs,ih e⟩⟩
  . have f:(u1 - 1)+u2=(u1+u2) - 1:=by omega
    exact ⟨sm,Or.inr ⟨by omega,hs,f ▸ ih e⟩⟩
lemma Rp {un:ℕ} {e:Bool} {p:List ℕ} {s0 s1 g9:Finset ℕ} {z:ℕ}
  (h1:q1 bop uop un p s0 s1) (h2:o8 bop uop e s1 z g9) :
  q1 bop uop (un+e.toNat) (p++[z]) s0 g9:=by
 apply Qz h1
 cases e with
 | false=>exact ⟨g9,Or.inl ⟨h2,rfl,rfl⟩⟩
 | true=>exact ⟨g9,Or.inr ⟨Nat.zero_lt_one,h2,rfl,rfl⟩⟩
lemma Qb {u1 u2:ℕ} {p q:List ℕ} {s0 s1:Finset ℕ}
  (h1:q1 bop uop u1 p s0 s1) (h2:i3 bop uop goal u2 q s1) :
  i3 bop uop goal (u1+u2) (p++q) s0:=by
 induction p generalizing u1 s0 with
 | nil=>rcases h1 with ⟨rfl,rfl⟩;simpa using h2
 | cons z p ih =>
  rcases h1 with ⟨sm,⟨hs,e⟩ | ⟨hpos,hs,e⟩⟩
  . exact ⟨sm,Or.inl ⟨hs,ih e⟩⟩
  . have f:(u1 - 1)+u2=(u1+u2) - 1:=by omega
    exact ⟨sm,Or.inr ⟨by omega,hs,f ▸ ih e⟩⟩
lemma Qj {un:ℕ} {p:List ℕ} {f s0 s:Finset ℕ}
  (l:s0 ⊆ f) (h:q1 bop uop un p s0 s) :
  l6 bop uop p.length un f s:=by
 have go:∀ (p:List ℕ) (u e un1:ℕ) (s1 g9:Finset ℕ),
   l6 bop uop u e f s1->q1 bop uop un1 p s1 g9 ->
   l6 bop uop (u+p.length) (e+un1) f g9:=by
  intro p;induction p with
  | nil =>
   intro u e un1 s1 g9 hr i
   rcases i with ⟨rfl,rfl⟩;simpa using hr
  | cons z p ih =>
   intro u e un1 s1 g9 hr i
   rcases i with ⟨sm,⟨k,j⟩ | ⟨hpos,k,j⟩⟩
   . have hr':=Bt hr k
     have res:=ih (u+1) e un1 sm g9 (by simpa using hr') j
     simpa [length_cons,Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using res
   . have hr':=Bt hr k
     have res:=ih (u+1) (e+1) (un1 - 1) sm g9 (by simpa using hr') j
     have m:(e+1)+(un1 - 1)=e+un1:=by omega
     rw [m] at res;simpa [length_cons,Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using res
 simpa using go p 0 0 un s0 s l h
lemma Qd:∀ (L:List ℕ) (un:ℕ) (z1:ℕ) (h s:Finset ℕ),
  q1 bop uop un (L++[z1]) h s ->
  ∃ (i:Bool) (e:ℕ) (f:Finset ℕ),
   e+i.toNat=un/\q1 bop uop e L h f/\o8 bop uop i f z1 s:=by
 intro L;induction L with
 | nil =>
  intro un z1 h s hr;simp only [List.nil_append] at hr
  rcases hr with ⟨sm,⟨hs1,rfl,rfl⟩ | ⟨o,hs1,h0,rfl⟩⟩
  . exact ⟨false,0,h,rfl,⟨rfl,rfl⟩,hs1⟩
  . exact ⟨true,0,h,by simp only [Bool.toNat_true];omega,⟨rfl,rfl⟩,hs1⟩
 | cons u us ihp =>
  intro un z1 h s hr
  rcases hr with ⟨sm,⟨n,j⟩ | ⟨o,n,j⟩⟩
  . obtain ⟨i,e,f,l,k,m⟩:=ihp un z1 sm s j
    exact ⟨i,e,f,l,⟨sm,Or.inl ⟨n,k⟩⟩,m⟩
  . obtain ⟨i,e,f,l,k,m⟩:=ihp (un - 1) z1 sm s j
    exact ⟨i,e+1,f,by omega,⟨sm,Or.inr ⟨Nat.zero_lt_succ _,n,by simpa using k⟩⟩,m⟩
lemma Qx {k t:ℕ} {av0 s0:Finset ℕ} {full_zs:List ℕ} (hs0:s0 ⊆ av0)
  (a2:∀ zs,zs.length < t->∀ s ⊆ av0,¬ i3 bop uop goal k zs s)
  (a1:∀ ys,ys.length=t->(∃ s' ⊆ av0,i3 bop uop goal k ys s')->¬ D1 ys full_zs) :
  ∀ (o:List ℕ) (p:List ℕ) (h f:ℕ) (s:Finset ℕ),
   h+f<=k ->
   p++o=full_zs ->
   full_zs.length=t ->
   q1 bop uop h p s0 s ->
   i3 bop uop goal f o s ->
   l9 bop uop goal f (p.getLastD 0) o s:=by
 intro o;induction o with
 | nil=>intro p h f s _ _ _ _ al;exact al
 | cons z2 o ih =>
  intro p h f s hsum j x n al;have r:∀ (m:Bool) (i:ℕ) (s_next:Finset ℕ),
    m.toNat+i<=f ->
    o8 bop uop m s z2 s_next ->
    i3 bop uop goal i o s_next ->
    G5 bop uop m (p.getLastD 0) s z2 s_next /\
    l9 bop uop goal i z2 o s_next:=by
   intro m i s_next hnu2 q e;have ai:G5 bop uop m (p.getLastD 0) s z2 s_next:=by
    cases hpeq:p.reverse with
    | nil =>
     have hp:p=[]:=List.reverse_eq_nil_iff.mp hpeq;subst hp
     rcases q with ⟨A,rest,au,hz,hs,hs'⟩
     exact ⟨A,rest,au,Or.inl rfl,hz,hs,hs'⟩
    | cons z1 prev_rev =>
     have hp:p=prev_rev.reverse++[z1]:=by
      have:=congrArg List.reverse hpeq;simpa using this
     have y:p.getLastD 0=z1:=by rw [hp];simp
     rw [y]
     by_contra hnot
     obtain ⟨isU1,u_prev,s_prev,hu_eq,u,ao⟩ :=
      Qd prev_rev.reverse h z1 s0 s (hp ▸ n)
     rcases Ro ao q hnot with ⟨s',hs'sub,l⟩ | ⟨av,sm,ac,ab⟩
     . have ah:l6 bop uop prev_rev.reverse.length u_prev av0 s' :=
        S9 (Qj hs0 u) hs'sub
       have v:i3 bop uop goal (isU1.toNat+i) (z1::o) s':=by
        cases isU1 with
        | false=>exact ⟨s_next,Or.inl ⟨l,by simpa using e⟩⟩
        | true=>exact ⟨s_next,Or.inr ⟨by simp only [Bool.toNat_true];omega,l,by simpa using e⟩⟩
       have ak:j4 bop uop goal (1+o.length) (isU1.toNat+i) s':=by
        simpa [Nat.add_comm] using Bo v
       have af:j4 bop uop goal (prev_rev.reverse.length+(1+o.length)) k av0 :=
        A7 (Cm ah ak) (by omega)
       obtain ⟨zs',hzs'_le,s_w,ap,ag⟩:=Ck af;have aj:zs'.length < t:=by
        rw [<- j,hp] at x;simp only [length_append,length_cons,length_nil] at x;omega
       exact a2 zs' aj s_w ap ag
     . let ys:=prev_rev.reverse++(z2::z1::o)
       have z:i3 bop uop goal (m.toNat+(isU1.toNat+i)) (z2::z1::o) s_prev:=by
        have h1:i3 bop uop goal (isU1.toNat+i) (z1::o) sm:=by
         cases isU1 with
         | false=>exact ⟨s_next,Or.inl ⟨ab,by simpa using e⟩⟩
         | true=>exact ⟨s_next,Or.inr ⟨by simp only [Bool.toNat_true];omega,ab,by simpa using e⟩⟩
        cases m with
        | false=>exact ⟨sm,Or.inl ⟨ac,by simpa using h1⟩⟩
        | true=>exact ⟨sm,Or.inr ⟨by simp only [Bool.toNat_true];omega,ac,by simpa using h1⟩⟩
       have ae:i3 bop uop goal k ys s0 :=
        Bu (Qb u z) (by omega)
       have aa:ys.length=t:=by
        rw [<- j,hp] at x;simp only [ys,length_append,length_cons,length_nil] at x ⊢;omega
       have ar:D1 ys full_zs:=by
        have an:full_zs=prev_rev.reverse++(z1::z2::o):=by rw [<- j,hp];simp
        rw [an];exact Qm prev_rev.reverse (Or.inl av)
       exact a1 ys aa ⟨s0,hs0,ae⟩ ar
   have hreach':q1 bop uop (h+m.toNat) (p++[z2]) s0 s_next:=Rp n q;have heq':(p++[z2])++o=full_zs:=by simpa [List.append_assoc] using j
   have hlast':(p++[z2]).getLastD 0=z2:=by simp
   have htl_por:=ih (p++[z2]) (h+m.toNat) i s_next (by omega) heq' x hreach' e
   rw [hlast'] at htl_por;exact ⟨ai,htl_por⟩
  rcases al with ⟨s_next,⟨q,e⟩ | ⟨aq,q,e⟩⟩
  . obtain ⟨am,ad⟩:=r false f s_next (by simp) q e
    exact ⟨s_next,Or.inl ⟨am,ad⟩⟩
  . obtain ⟨am,ad⟩:=r true (f - 1) s_next (by simp;omega) q e
    exact ⟨s_next,Or.inr ⟨aq,am,ad⟩⟩
theorem Rs {k nu:ℕ} {j:Finset ℕ} (h:j4 bop uop goal k nu j) :
  ∃ zs:List ℕ,zs.length<=k/\∃ s ⊆ j,l9 bop uop goal nu 0 zs s:=by
 classical
 obtain ⟨zs0,p,s0,hs0,l⟩:=Ck h;have n:∃ t:ℕ,∃ zs:List ℕ,zs.length=t/\∃ s ⊆ j,i3 bop uop goal nu zs s :=
  ⟨zs0.length,zs0,rfl,s0,hs0,l⟩
 let t:=Nat.find n
 have m:t<=k:=le_trans (Nat.find_min' n ⟨zs0,rfl,s0,hs0,l⟩) p;have i:∃ zs:List ℕ,zs.length=t/\∃ s ⊆ j,i3 bop uop goal nu zs s:=Nat.find_spec n;have f:∀ zs,zs.length < t->∀ s ⊆ j,¬ i3 bop uop goal nu zs s:=by
  intro zs q s hs o;exact Nat.find_min n q ⟨zs,rfl,s,hs,o⟩
 obtain ⟨zs,e,⟨s,hs,o⟩,hlex_min⟩ :=
  Sa t (fun xs=>∃ s ⊆ j,i3 bop uop goal nu xs s) i
 refine ⟨zs,e ▸ m,s,hs,?_⟩;have hpor:=Qx hs f hlex_min zs [] 0 nu s (by omega) rfl e ⟨rfl,rfl⟩ o
 simpa using hpor
end Por
section Lists
theorem To {β:Type} (L:List β) (f:β->Bool) (c:ℕ)
  (h1:(L.take c).all f=true) (h2:(L.drop c).all f=true):L.all f=true:=by
 rw [<- List.take_append_drop c L,all_append,h1,h2];rfl
theorem Tz {β:Type} (L:List β) (f:β->Bool) (s c:ℕ)
  (h1:((L.drop s).take c).all f=true) (h2:(L.drop (s+c)).all f=true) :
  (L.drop s).all f=true:=by
 have h2':((L.drop s).drop c).all f=true:=by rwa [List.drop_drop]
 rw [<- List.take_append_drop c (L.drop s),all_append,h1,h2'];rfl
theorem Bh {β:Type} {L:List β} {f:β->Bool} {c:ℕ}
  (h1:(L.take c).all f=true) (h2:(L.drop c).all f=true):L.all f=true :=
 To L f c h1 h2
theorem m9 {β:Type} {L:List β} {f:β->Bool} {s c:ℕ}
  (h1:((L.drop s).take c).all f=true) (h2:(L.drop (s+c)).all f=true) :
  (L.drop s).all f=true :=
 Tz L f s c h1 h2
theorem a6 {α:Type} {P:α->Prop}:∀ x ∈ ([]:List α),P x:=fun _ h=>nomatch h
theorem Tq {α:Type} {P:α->Prop} {a:α} {l:List α} (ha:P a) (hl:∀ x ∈ l,P x) :
 ∀ x ∈ a::l,P x:=fun _ h=>(mem_cons.mp h).elim (fun e=>e ▸ ha) (hl _)
theorem L9 {α:Type} {f:α->ℕ} {goal:ℕ} {ws:List α}
  (hn:(ws.map f).Nodup) (hs:(ws.map f).toFinset={goal}) :
  ∃ a,ws=[a]/\f a=goal:=by
 have hc:=List.toFinset_card_of_nodup hn;rw [hs] at hc
 cases ws with
 | nil=>simp at hc
 | cons w ws =>
  cases ws with
  | nil=>exact ⟨w,rfl,by simpa using hs⟩
  | cons=>simp at hc
lemma Dh {α:Type} {a b:α} {ws:List α} (ha:a ∈ ws) (hb:b ∈ ws) (e:a≠b) :
  ∃ l0 l1 post,ws=l0++(a::(l1++(b::post)))\/ws=l0++(b::(l1++(a::post))):=by
 induction ws with
 | nil=>simp at ha
 | cons x xs ih =>
  simp only [mem_cons] at ha hb
  rcases ha with rfl | ha'
  . rcases hb with rfl | hb'
    . exact absurd rfl e
    . obtain ⟨l1,post,rfl⟩:=List.append_of_mem hb'
      exact ⟨[],l1,post,Or.inl rfl⟩
  . rcases hb with rfl | hb'
    . obtain ⟨l1,post,rfl⟩:=List.append_of_mem ha'
      exact ⟨[],l1,post,Or.inr rfl⟩
    . obtain ⟨l0,l1,post,h | h⟩:=ih ha' hb'
      . exact ⟨x::l0,l1,post,Or.inl (by simp [h])⟩
      . exact ⟨x::l0,l1,post,Or.inr (by simp [h])⟩
end Lists
section BitPacked
lemma h9 (a b:ℕ):land a b=a&&&b:=rfl
lemma i0 (a b:ℕ):lor a b=a|||b:=rfl
lemma q2 (a b:ℕ):xor a b=a^^^b:=rfl
theorem e0 {α:Type} (f t:α) (c:Bool) :
  (Bool.rec (motive:=fun _=>α) f t c)=if c=true then t else f:=by
 cases c <;> rfl
def b7 (x l:ℕ):ℕ:=(x>>>(6*l))&&&63
lemma N2 (x l:ℕ):b7 x l=(x/64^l) % 64:=by
 unfold b7;have f:(63:ℕ)=2^6 - 1:=by decide
 have e:(64:ℕ)^l=2^(6*l):=by
  have:(64:ℕ)=2^6:=by decide
  rw [this,<- Nat.pow_mul]
 rw [Nat.shiftRight_eq_div_pow,f,Nat.and_two_pow_sub_one_eq_mod,e]
lemma n2 (x:ℕ):b7 x 0=x % 64:=by rw [N2];simp
lemma n1 (x l:ℕ):b7 x (l+1)=b7 (x/64) l:=by
 rw [N2,N2,Nat.div_div_eq_div_mul,Nat.pow_succ,Nat.mul_comm]
lemma r7 (x y l:ℕ):b7 (x&&&y) l=b7 x l&&&b7 y l:=by
 unfold b7;apply Nat.eq_of_testBit_eq;intro r;simp only [Nat.testBit_land,Nat.testBit_shiftRight]
 cases x.testBit (6*l+r) <;> cases y.testBit (6*l+r) <;> cases (63:ℕ).testBit r <;> rfl
lemma n3 (x y l:ℕ):b7 (x|||y) l=b7 x l|||b7 y l:=by
 unfold b7;apply Nat.eq_of_testBit_eq;intro r;simp only [Nat.testBit_land,Nat.testBit_lor,Nat.testBit_shiftRight]
 cases x.testBit (6*l+r) <;> cases y.testBit (6*l+r) <;> cases (63:ℕ).testBit r <;> rfl
lemma T0:∀ (L x y:ℕ),x < 64^L->y < 64^L ->
  (∀ l < L,b7 x l+b7 y l < 64) ->
  x+y < 64^L/\∀ l < L,b7 (x+y) l=b7 x l+b7 y l:=by
 intro L;induction L with
 | zero =>
  intro x y hx hy _;have m:x=0:=by simp at hx;omega
  have k:y=0:=by simp at hy;omega
  subst m k;exact ⟨by decide,fun l hl=>by omega⟩
 | succ L ih =>
  intro x y hx hy e;have hx':x/64 < 64^L:=Nat.div_lt_of_lt_mul (by simpa [Nat.pow_succ,Nat.mul_comm] using hx)
  have hy':y/64 < 64^L:=Nat.div_lt_of_lt_mul (by simpa [Nat.pow_succ,Nat.mul_comm] using hy)
  have h0:x % 64+y % 64 < 64:=by simpa [n2] using e 0 (Nat.zero_lt_succ L)
  have f:∀ l < L,b7 (x/64) l+b7 (y/64) l < 64:=fun l hl=>by
   simpa [n1] using e (l+1) (Nat.succ_lt_succ hl)
  obtain ⟨hlt',h⟩:=ih (x/64) (y/64) hx' hy' f;have j:(x+y)/64=x/64+y/64:=by omega
  have i:(x+y) % 64=x % 64+y % 64:=by omega
  refine ⟨?_,fun l hl=>?_⟩
  . have:64^(L+1)=64*64^L:=by rw [Nat.pow_succ,Nat.mul_comm]
    omega
  . cases l with
    | zero=>rw [n2,n2,n2,i]
    | succ l=>rw [n1,n1,n1,j];exact h l (Nat.lt_of_succ_lt_succ hl)
lemma k4:∀ (L x y:ℕ),x < 64^L->y < 64^L ->
  (∀ l < L,b7 y l<=b7 x l) ->
  x - y < 64^L/\∀ l < L,b7 (x - y) l=b7 x l - b7 y l:=by
 intro L;induction L with
 | zero =>
  intro x y hx hy _;have p:x=0:=by simp at hx;omega
  have o:y=0:=by simp at hy;omega
  subst p o;exact ⟨by decide,fun l hl=>by omega⟩
 | succ L ih =>
  intro x y hx hy n;have hx':x/64 < 64^L:=Nat.div_lt_of_lt_mul (by simpa [Nat.pow_succ,Nat.mul_comm] using hx)
  have hy':y/64 < 64^L:=Nat.div_lt_of_lt_mul (by simpa [Nat.pow_succ,Nat.mul_comm] using hy)
  have h0:y % 64<=x % 64:=by simpa [n2] using n 0 (Nat.zero_lt_succ L)
  have e:∀ l < L,b7 (y/64) l<=b7 (x/64) l:=fun l hl=>by
   simpa [n1] using n (l+1) (Nat.succ_lt_succ hl)
  obtain ⟨hlt',f⟩:=ih (x/64) (y/64) hx' hy' e;have hge_div:y/64<=x/64:=by
   by_contra m
   have q:x/64 < y/64:=Nat.lt_of_not_le m
   have:∀ (k a b:ℕ),a < 64^k->b < 64^k->(∀ l < k,b7 b l<=b7 a l)->b<=a:=by
    intro k;induction k with
    | zero=>intro a b ha hb _;simp at ha hb;omega
    | succ k ihk =>
     intro a b ha hb h;have ha':a/64 < 64^k:=Nat.div_lt_of_lt_mul (by simpa [Nat.pow_succ,Nat.mul_comm] using ha)
     have hb':b/64 < 64^k:=Nat.div_lt_of_lt_mul (by simpa [Nat.pow_succ,Nat.mul_comm] using hb)
     have hhd:b % 64<=a % 64:=by simpa [n2] using h 0 (Nat.zero_lt_succ k)
     have htl:=ihk (a/64) (b/64) ha' hb' (fun l hl=>by simpa [n1] using h (l+1) (Nat.succ_lt_succ hl))
     omega
   exact absurd (this L (x/64) (y/64) hx' hy' e) (Nat.not_le_of_gt q)
  have j:(x - y)/64=x/64 - y/64:=by omega
  have i:(x - y) % 64=x % 64 - y % 64:=by omega
  refine ⟨lt_of_le_of_lt (Nat.sub_le x y) hx,fun l hl=>?_⟩
  cases l with
  | zero=>rw [n2,n2,n2,i]
  | succ l=>rw [n1,n1,n1,j];exact f l (Nat.lt_of_succ_lt_succ hl)
def f0:ℕ->ℕ
 | 0=>0
 | L+1=>32+64*f0 L
def j6 (K:ℕ):List (ℕ×ℕ)->ℕ
 | []=>0
 | (_,lb)::rest=>(32+K - lb)+64*j6 K rest
lemma r5:∀ (L x:ℕ),x < 64^L ->
  (x&&&f0 L=f0 L<->∀ l < L,32<=b7 x l):=by
 intro L;induction L with
 | zero =>
  intro x hx;have j:x=0:=by simp at hx;omega
  subst j;simp [f0]
 | succ L ih =>
  intro x hx;have hx':x/64 < 64^L:=Nat.div_lt_of_lt_mul (by simpa [Nat.pow_succ,Nat.mul_comm] using hx)
  have f:∀ a b:ℕ,(a&&&b=b)<->(a % 64&&&b % 64=b % 64/\(a/64)&&&(b/64)=b/64):=by
   intro a b;constructor
   . intro h;constructor
     . apply Nat.eq_of_testBit_eq;intro r
       have e:(64:ℕ)=2^6:=by decide
       rw [Nat.testBit_land,e,Nat.testBit_mod_two_pow,Nat.testBit_mod_two_pow]
       by_cases hr:r < 6
       . simp only [hr,decide_true,Bool.true_and];rw [<- Nat.testBit_land,h]
       . simp [hr]
     . apply Nat.eq_of_testBit_eq;intro r
       have e:(64:ℕ)=2^6:=by decide
       rw [Nat.testBit_land,e,Nat.testBit_div_two_pow,Nat.testBit_div_two_pow,<- Nat.testBit_land,h]
   . rintro ⟨hlo,hhi⟩
     apply Nat.eq_of_testBit_eq;intro r
     by_cases hr:r < 6
     . have e:(64:ℕ)=2^6:=by decide
       have h1:=congrArg (fun n=>n.testBit r) hlo;rw [Nat.testBit_land,e,Nat.testBit_mod_two_pow,Nat.testBit_mod_two_pow] at h1;simp only [hr,decide_true,Bool.true_and] at h1;rw [Nat.testBit_land];exact h1
     . have e:(64:ℕ)=2^6:=by decide
       have hr':r=(r - 6)+6:=by omega
       have h1:=congrArg (fun n=>n.testBit (r - 6)) hhi;rw [Nat.testBit_land,e,Nat.testBit_div_two_pow,Nat.testBit_div_two_pow] at h1;rw [hr',Nat.testBit_land];exact h1
  rw [f];unfold f0;have hm:(32+64*f0 L) % 64=32:=by omega
  have hd:(32+64*f0 L)/64=f0 L:=by omega
  rw [hm,hd,ih (x/64) hx'];have i:∀ v < 64,(v&&&32=32<->32<=v):=by decide
  rw [i (x % 64) (Nat.mod_lt x (by decide))]
  constructor
  . rintro ⟨h0,k⟩ l hl
    cases l with
    | zero=>rw [n2];exact h0
    | succ l=>rw [n1];exact k l (Nat.lt_of_succ_lt_succ hl)
  . intro h;exact ⟨by simpa [n2] using h 0 (Nat.zero_lt_succ L),
     fun l hl=>by simpa [n1] using h (l+1) (Nat.succ_lt_succ hl)⟩
lemma M2 (K:ℕ) (lanes:List (ℕ×ℕ))
  (hK:K<=30) (h:∀ p ∈ lanes,1<=p.2/\p.2<=19+K) :
  j6 K lanes < 64^lanes.length /\
  ∀ l < lanes.length,b7 (j6 K lanes) l=32+K - (lanes.getD l (0,0)).2:=by
 induction lanes with
 | nil=>exact ⟨by simp [j6],fun l hl=>by simp at hl⟩
 | cons p rest ih =>
  have hp:=h p (by simp)
  obtain ⟨hlt,e⟩:=ih (fun q hq=>h q (List.mem_cons_of_mem _ hq));have hval:32+K - p.2 < 64:=by omega
  unfold j6;refine ⟨?_,fun l hl=>?_⟩
  . simp only [length_cons,Nat.pow_succ,Nat.mul_comm];omega
  . cases l with
    | zero=>rw [n2];simp only [List.getD_cons_zero];omega
    | succ l =>
     rw [n1];have f:((32+K - p.2)+64*j6 K rest)/64=j6 K rest:=by omega
     rw [f];simpa [List.getD_cons_succ] using e l (Nat.lt_of_succ_lt_succ hl)
lemma r4 {x y L:ℕ} (hx:x < 64^L):x&&&y < 64^L :=
 lt_of_le_of_lt Nat.and_le_left hx
lemma W1 {u v:ℕ} (hu:u<=1) (hv:v<=1):(u|||v)<=1/\((u|||v)=1->u=1\/v=1):=by
 rcases (by omega:u=0\/u=1) with rfl | rfl <;> rcases (by omega:v=0\/v=1) with rfl | rfl <;> decide
lemma N5 {u v:ℕ} (hu:u<=1) (hv:v<=1):(u&&&v)<=1/\((u&&&v)=1->u=1/\v=1):=by
 rcases (by omega:u=0\/u=1) with rfl | rfl <;> rcases (by omega:v=0\/v=1) with rfl | rfl <;> decide
lemma Se {x y:ℕ} (hx:x<=1) (hy:y<=1) :
  (x=0/\y=0->(x&&&y)=0/\x+y=0) /\
  (x=1\/y=1->x+y=(x&&&y)+1):=by
 rcases (by omega:x=0\/x=1) with rfl | rfl <;> rcases (by omega:y=0\/y=1) with rfl | rfl <;> decide
lemma Rh {aa ab ba bb:ℕ} (h1:aa<=1) (h2:ab<=1) (h3:ba<=1) (h4:bb<=1) :
  ((aa|||ab)&&&(ba|||bb))<=((aa|||ba)|||(ab&&&bb)):=by
 rcases (by omega:aa=0\/aa=1) with rfl | rfl <;> rcases (by omega:ab=0\/ab=1) with rfl | rfl <;>
 rcases (by omega:ba=0\/ba=1) with rfl | rfl <;> rcases (by omega:bb=0\/bb=1) with rfl | rfl <;> decide
lemma Rr {aa ab ba bb:ℕ} (h1:aa<=1) (h2:ab<=1) (h3:ba<=1) (h4:bb<=1) :
  ((aa|||ab)&&&(ba|||bb))<=((aa&&&ba)|||(ab|||bb)):=by
 rcases (by omega:aa=0\/aa=1) with rfl | rfl <;> rcases (by omega:ab=0\/ab=1) with rfl | rfl <;>
 rcases (by omega:ba=0\/ba=1) with rfl | rfl <;> rcases (by omega:bb=0\/bb=1) with rfl | rfl <;> decide
lemma Sf {u v x y:ℕ} (h1:u<=1) (h2:v<=1) (h3:x<=1) (h4:y<=1) :
  ((u|||x)|||(v&&&y))<=1:=by
 rcases (by omega:u=0\/u=1) with rfl | rfl <;> rcases (by omega:v=0\/v=1) with rfl | rfl <;>
 rcases (by omega:x=0\/x=1) with rfl | rfl <;> rcases (by omega:y=0\/y=1) with rfl | rfl <;> decide
lemma Sm {u v x y:ℕ} (h1:u<=1) (h2:v<=1) (h3:x<=1) (h4:y<=1) :
  ((u&&&x)|||(v|||y))<=1:=by
 rcases (by omega:u=0\/u=1) with rfl | rfl <;> rcases (by omega:v=0\/v=1) with rfl | rfl <;>
 rcases (by omega:x=0\/x=1) with rfl | rfl <;> rcases (by omega:y=0\/y=1) with rfl | rfl <;> decide
lemma q4 {x y L:ℕ} (hx:x < 64^L) (hy:y < 64^L):x|||y < 64^L:=by
 have e:(64:ℕ)^L=2^(6*L):=by
  have:(64:ℕ)=2^6:=by decide
  rw [this,<- Nat.pow_mul]
 rw [e] at hx hy ⊢;exact Nat.or_lt_two_pow hx hy
def m1:ℕ->ℕ
 | 0=>0
 | n+1=>1+64*m1 n
lemma U0 (L:ℕ):m1 L < 64^L:=by
 induction L with
 | zero=>decide
 | succ L ih =>
  unfold m1;rw [Nat.pow_succ,Nat.mul_comm];omega
lemma F8 (L l:ℕ) (hl:l < L):b7 (m1 L) l=1:=by
 induction L generalizing l with
 | zero=>omega
 | succ L ih =>
  unfold m1
  cases l with
  | zero=>rw [n2];omega
  | succ l =>
   rw [n1];have e:(1+64*m1 L)/64=m1 L:=by omega
   rw [e];exact ih l (Nat.lt_of_succ_lt_succ hl)
lemma Qc (L:ℕ):f0 L=32*m1 L:=by
 induction L with
 | zero=>rfl
 | succ L ih =>
  unfold f0 m1;rw [ih];omega
lemma Rj (L:ℕ):shiftRight (f0 L) 5=m1 L:=by
 change (f0 L)>>>5=m1 L;rw [Nat.shiftRight_eq_div_pow,Qc];have e:(2:ℕ)^5=32:=by decide
 rw [e,Nat.mul_div_cancel_left _ (by decide)]
lemma G9 (x y l:ℕ):b7 (x^^^y) l=b7 x l^^^b7 y l:=by
 unfold b7;apply Nat.eq_of_testBit_eq;intro r;simp only [Nat.testBit_land,Nat.testBit_xor,Nat.testBit_shiftRight]
 cases x.testBit (6*l+r) <;> cases y.testBit (6*l+r) <;> cases (63:ℕ).testBit r <;> rfl
lemma Cr {x y L:ℕ} (hx:x < 64^L) (hy:y < 64^L):x^^^y < 64^L:=by
 have e:64^L=2^(6*L):=by
  have:(64:ℕ)=2^6:=by decide
  rw [this,<- Nat.pow_mul]
 rw [e] at hx hy ⊢;exact Nat.xor_lt_two_pow hx hy
lemma Cd:∀ (L x y:ℕ),x < 64^L->y < 64^L ->
  (∀ l < L,b7 x l=b7 y l)->x=y:=by
 intro L;induction L with
 | zero =>
  intro x y hx hy _;simp at hx hy;omega
 | succ L ih =>
  intro x y hx hy e;have hx':x/64 < 64^L:=Nat.div_lt_of_lt_mul (by simpa [Nat.pow_succ,Nat.mul_comm] using hx)
  have hy':y/64 < 64^L:=Nat.div_lt_of_lt_mul (by simpa [Nat.pow_succ,Nat.mul_comm] using hy)
  have h0:x % 64=y % 64:=by simpa [n2] using e 0 (Nat.zero_lt_succ L)
  have hdiv:x/64=y/64:=ih (x/64) (y/64) hx' hy' (fun l hl=>by
   simpa [n1] using e (l+1) (Nat.succ_lt_succ hl))
  omega
lemma Sn {aa ab ba bb:ℕ} (h1:aa<=1) (h2:ab<=1) (h3:ba<=1) (h4:bb<=1)
  (ha:¬(aa=1/\ab=1)) (hb:¬(ba=1/\bb=1)) :
  let d:=(aa&&&(1^^^(ba|||bb)))|||(ba&&&(1^^^(aa|||ab)))
  d<=1/\d+((aa|||ab)&&&(ba|||bb))=(aa|||ba)|||(ab&&&bb):=by
 rcases Nat.le_one_iff_eq_zero_or_eq_one.mp h1 with rfl | rfl <;>
 rcases Nat.le_one_iff_eq_zero_or_eq_one.mp h2 with rfl | rfl <;>
 rcases Nat.le_one_iff_eq_zero_or_eq_one.mp h3 with rfl | rfl <;>
 rcases Nat.le_one_iff_eq_zero_or_eq_one.mp h4 with rfl | rfl <;>
 first | exact False.elim (ha ⟨rfl,rfl⟩) | exact False.elim (hb ⟨rfl,rfl⟩) | decide
lemma Sv {aa ab ba bb:ℕ} (h1:aa<=1) (h2:ab<=1) (h3:ba<=1) (h4:bb<=1)
  (ha:¬(aa=1/\ab=1)) (hb:¬(ba=1/\bb=1)) :
  let d:=(ab&&&(1^^^(ba|||bb)))|||(bb&&&(1^^^(aa|||ab)))
  d<=1/\d+((aa|||ab)&&&(ba|||bb))=(aa&&&ba)|||(ab|||bb):=by
 rcases Nat.le_one_iff_eq_zero_or_eq_one.mp h1 with rfl | rfl <;>
 rcases Nat.le_one_iff_eq_zero_or_eq_one.mp h2 with rfl | rfl <;>
 rcases Nat.le_one_iff_eq_zero_or_eq_one.mp h3 with rfl | rfl <;>
 rcases Nat.le_one_iff_eq_zero_or_eq_one.mp h4 with rfl | rfl <;>
 first | exact False.elim (ha ⟨rfl,rfl⟩) | exact False.elim (hb ⟨rfl,rfl⟩) | decide
lemma U3 (a b:ℕ):a<=a|||b:=by
 have go:∀ k x y:ℕ,x < 2^k->y < 2^k->(x|||y)=x+(y&&&(x^^^(x|||y))):=by
  intro k;induction k with
  | zero=>intro x y hx hy;simp at hx hy;subst hx hy;rfl
  | succ k ih =>
   intro x y hx hy;have hx':x/2 < 2^k:=Nat.div_lt_of_lt_mul (by simpa [Nat.pow_succ,Nat.mul_comm] using hx)
   have hy':y/2 < 2^k:=Nat.div_lt_of_lt_mul (by simpa [Nat.pow_succ,Nat.mul_comm] using hy)
   have hih:=ih (x/2) (y/2) hx' hy';have hd1:(x|||y)/2=(x/2)|||(y/2):=by
    apply Nat.eq_of_testBit_eq;intro r;simp only [Nat.testBit_div_two,Nat.testBit_lor]
   have hd2:(y&&&(x^^^(x|||y)))/2=(y/2)&&&((x/2)^^^((x/2)|||(y/2))):=by
    apply Nat.eq_of_testBit_eq;intro r;simp only [Nat.testBit_div_two,Nat.testBit_land,Nat.testBit_xor,Nat.testBit_lor]
   have h1:∀ n:ℕ,n % 2=(n.testBit 0).toNat:=by
    intro n;rw [Nat.testBit_zero]
    rcases Nat.mod_two_eq_zero_or_one n with h | h <;> simp [h]
   have hm:(x|||y) % 2=x % 2+(y&&&(x^^^(x|||y))) % 2:=by
    rw [h1,h1,h1,Nat.testBit_lor,Nat.testBit_land,Nat.testBit_xor,Nat.testBit_lor]
    cases x.testBit 0 <;> cases y.testBit 0 <;> decide
   omega
 have e:max a b < 2^(max a b+1) :=
  Nat.lt_trans (Nat.lt_succ_self (max a b)) (Nat.lt_two_pow_self)
 have h:=go (max a b+1) a b
  (lt_of_le_of_lt (le_max_left a b) e)
  (lt_of_le_of_lt (le_max_right a b) e)
 omega
lemma T9 (a b:ℕ):a&&&b<=a:=by
 have h:a=(a&&&b)|||a:=by
  apply Nat.eq_of_testBit_eq;intro r;simp only [Nat.testBit_lor,Nat.testBit_land]
  cases a.testBit r <;> cases b.testBit r <;> rfl
 conv_rhs=>rw [h]
 exact U3 (a&&&b) a
lemma Ce (a b:ℕ):a&&&b<=b:=by
 rw [Nat.and_comm];exact T9 b a
end BitPacked
section MaskOps
def e5 (M a b:ℕ):Finset ℕ:=({a&&&b,a|||b}:Finset ℕ).filter (fun z=>z≠0/\z≠M)
def f4 (M a:ℕ):Finset ℕ:=({M^^^a}:Finset ℕ).filter (fun z=>z≠0/\z≠M)
def j0 (M:ℕ) (av:Finset ℕ) (x:ℕ):Prop:=x=0\/x=M\/x ∈ av
lemma Dd (M a b:ℕ):e5 M a b=e5 M b a:=by
 simp [e5,Nat.and_comm,Nat.or_comm,Finset.pair_comm]
lemma q0 (M a b:ℕ):(a&&&b)&&&M=(a&&&M)&&&(b&&&M):=by
 apply Nat.eq_of_testBit_eq;intro r;simp only [Nat.testBit_land]
 cases a.testBit r <;> cases b.testBit r <;> cases M.testBit r <;> rfl
lemma q7 (M a b:ℕ):(a|||b)&&&M=(a&&&M)|||(b&&&M):=by
 apply Nat.eq_of_testBit_eq;intro r;simp only [Nat.testBit_land,Nat.testBit_lor]
 cases a.testBit r <;> cases b.testBit r <;> cases M.testBit r <;> rfl
lemma G6 {M M':ℕ} (e:M'&&&M=M') (a:ℕ):(M^^^a)&&&M'=M'^^^(a&&&M'):=by
 apply Nat.eq_of_testBit_eq;intro r;have hm:=congrArg (fun n=>n.testBit r) e;simp only [Nat.testBit_land,Nat.testBit_xor] at hm ⊢;revert hm;cases M'.testBit r <;> cases M.testBit r <;> cases a.testBit r <;> simp
lemma x9 {M x:ℕ} (h:x&&&M=x):x|||M=M:=by
 apply Nat.eq_of_testBit_eq;intro r;have hm:=congrArg (fun n=>n.testBit r) h;simp only [Nat.testBit_land,Nat.testBit_lor] at hm ⊢;revert hm;cases x.testBit r <;> cases M.testBit r <;> simp
lemma Ca {M M':ℕ} (av:Finset ℕ) {a b z:ℕ}
  (ha:j0 M' av (a&&&M')) (hb:j0 M' av (b&&&M'))
  (hz:z ∈ e5 M a b) :
  j0 M' av (z&&&M') \/
  (∃ a' ∈ av,∃ b' ∈ av,a'≠b'/\(z&&&M') ∈ e5 M' a' b'):=by
 simp only [e5,Finset.mem_filter,Finset.mem_insert,Finset.mem_singleton] at hz
 by_cases h0:z&&&M'=0
 . exact Or.inl (Or.inl h0)
 . by_cases h1:z&&&M'=M'
   . exact Or.inl (Or.inr (Or.inl h1))
   . rcases hz.1 with rfl | rfl
     . rw [q0] at h0 h1 ⊢
       rcases ha with ha0 | j | f
       . simp [ha0] at h0
       . left;rw [j,Nat.and_comm,q0];simpa [Nat.and_self] using hb
       . rcases hb with i | h | e
         . simp [i] at h0
         . left;rw [h,Nat.and_assoc,Nat.and_self];exact Or.inr (Or.inr f)
         . by_cases he:a&&&M'=b&&&M'
           . left;rw [he,Nat.and_self];exact Or.inr (Or.inr e)
           . exact Or.inr ⟨a&&&M',f,b&&&M',e,he,
              Finset.mem_filter.mpr ⟨by simp,h0,h1⟩⟩
     . rw [q7] at h0 h1 ⊢
       rcases ha with ha0 | j | f
       . left;rw [ha0,Nat.zero_or];exact hb
       . rw [j,Nat.or_comm,x9 (by rw [Nat.and_assoc,Nat.and_self])] at h1
         exact absurd rfl h1
       . rcases hb with i | h | e
         . left;rw [i,Nat.or_zero];exact Or.inr (Or.inr f)
         . rw [h,x9 (by rw [Nat.and_assoc,Nat.and_self])] at h1
           exact absurd rfl h1
         . by_cases he:a&&&M'=b&&&M'
           . left;rw [he,Nat.or_self];exact Or.inr (Or.inr e)
           . exact Or.inr ⟨a&&&M',f,b&&&M',e,he,
              Finset.mem_filter.mpr ⟨by simp,h0,h1⟩⟩
lemma Cb {M M':ℕ} (e:M'&&&M=M') (av:Finset ℕ) {a z:ℕ}
  (ha:j0 M' av (a&&&M')) (hz:z ∈ f4 M a) :
  j0 M' av (z&&&M')\/(∃ a' ∈ av,(z&&&M') ∈ f4 M' a'):=by
 simp only [f4,Finset.mem_filter,Finset.mem_singleton] at hz
 rcases hz with ⟨rfl,_⟩
 rw [G6 e]
 rcases ha with ha0 | h | f
 . left;right;left;simp [ha0]
 . left;left;simp [h]
 . by_cases h0:M'^^^(a&&&M')=0
   . exact Or.inl (Or.inl h0)
   . by_cases h1:M'^^^(a&&&M')=M'
     . exact Or.inl (Or.inr (Or.inl h1))
     . exact Or.inr ⟨a&&&M',f,Finset.mem_filter.mpr ⟨Finset.mem_singleton_self _,h0,h1⟩⟩
def f2 (M' w:ℕ):Bool:=decide (w&&&M'=0\/w&&&M'=M')
lemma r6 (M' w:ℕ):f2 M' w=true<->(w&&&M'=0\/w&&&M'=M'):=by
 unfold f2;simp
theorem Bm {M M' target:ℕ} (v:M'&&&M=M')
  (ad:target&&&M'≠0) (ac:target&&&M'≠M') :
  ∀ (zs:List ℕ) (nu:ℕ) (s:Finset ℕ) (av:Finset ℕ),
   i3 (e5 M) (f4 M) target nu zs s ->
   (∀ w ∈ s,j0 M' av (w&&&M')) ->
   ∃ m,m+(s.filter (fun w=>f2 M' w=true)).card<=zs.length /\
    j4 (e5 M') (f4 M') (target&&&M') m nu av:=by
 intro zs;induction zs with
 | nil =>
  intro nu s av y i;change s={target} at y;subst y;have af:f2 M' target=false:=by
   cases h:f2 M' target
   . rfl
   . rcases (r6 M' target).mp h with h0 | h1
     . exact absurd h0 ad
     . exact absurd h1 ac
  have ag:({target}:Finset ℕ).filter (fun w=>f2 M' w=true)=∅:=by
   ext x;simp only [Finset.mem_filter,Finset.mem_singleton,Finset.notMem_empty,iff_false,not_and]
   rintro rfl;simp [af]
  refine ⟨0,by simp [ag],?_⟩
  rcases i target (Finset.mem_singleton_self _) with h0 | h1 | hm
  . exact absurd h0 ad
  . exact absurd h1 ac
  . exact hm
 | cons z zs ih =>
  intro nu s av y i
  rcases y with ⟨s',⟨⟨A,rest,⟨a,b,ae,rfl,hz⟩,t,hs,rfl⟩,r⟩ |
            ⟨ab,⟨A,rest,⟨a,rfl,hz⟩,t,hs,rfl⟩,r⟩⟩
  . have a1:z ∉ rest:=fun hm=>t (hs ▸ Finset.mem_union_right _ hm)
    have f:∀ w ∈ rest,j0 M' av (w&&&M'):=fun w hw =>
     i w (hs ▸ Finset.mem_union_right _ hw)
    have o:a ∈ s:=hs ▸ Finset.mem_union_left _ (by simp)
    have u:b ∈ s:=hs ▸ Finset.mem_union_left _ (by simp)
    have ha_inv:=i a o;have hb_inv:=i b u;have e:(s.filter (fun w=>f2 M' w=true)).card ≤
      (rest.filter (fun w=>f2 M' w=true)).card +
      (if f2 M' a=true then 1 else 0)+(if f2 M' b=true then 1 else 0):=by
     rw [hs,Finset.filter_union];have hu:=Finset.card_union_le (({a,b}:Finset ℕ).filter (fun w=>f2 M' w=true))
      (rest.filter (fun w=>f2 M' w=true))
     have hpair:(({a,b}:Finset ℕ).filter (fun w=>f2 M' w=true)).card ≤
       (if f2 M' a=true then 1 else 0)+(if f2 M' b=true then 1 else 0):=by
      rw [Finset.filter_insert,Finset.filter_singleton];split_ifs
      . exact le_trans (Finset.card_insert_le _ _) (by simp)
      . simp
      . simp
      . simp
     omega
    have hcard_s':((insert z rest).filter (fun w=>f2 M' w=true)).card =
      (rest.filter (fun w=>f2 M' w=true)).card+(if f2 M' z=true then 1 else 0):=by
     rw [Finset.filter_insert];split_ifs with hf
     . rw [Finset.card_insert_of_notMem (fun hm=>a1 (Finset.mem_filter.mp hm).1)]
     . simp
    have p:f2 M' a=true->f2 M' b=true->f2 M' z=true:=by
     intro k n;rw [r6] at k n ⊢;simp only [e5,Finset.mem_filter,Finset.mem_insert,Finset.mem_singleton] at hz
     rcases hz.1 with rfl | rfl
     . rw [q0]
       rcases k with h1 | h1 <;> rcases n with h2 | h2 <;> simp [h1,h2]
     . rw [q7]
       rcases k with h1 | h1 <;> rcases n with h2 | h2 <;> simp [h1,h2]
    by_cases q:f2 M' a=true\/f2 M' b=true\/f2 M' z=true
    . have j:j0 M' av (z&&&M'):=by
       rcases q with k | n | hfz
       . rcases (r6 M' a).mp k with h0 | h1
         . simp only [e5,Finset.mem_filter,Finset.mem_insert,Finset.mem_singleton] at hz
           rcases hz.1 with rfl | rfl
           . rw [q0,h0];left;simp
           . rw [q7,h0,Nat.zero_or];exact hb_inv
         . simp only [e5,Finset.mem_filter,Finset.mem_insert,Finset.mem_singleton] at hz
           rcases hz.1 with rfl | rfl
           . rw [q0,h1,Nat.and_comm,Nat.and_assoc,Nat.and_self];exact hb_inv
           . rw [q7,h1,Nat.or_comm,x9 (by rw [Nat.and_assoc,Nat.and_self])];right;left;rfl
       . rcases (r6 M' b).mp n with h0 | h1
         . simp only [e5,Finset.mem_filter,Finset.mem_insert,Finset.mem_singleton] at hz
           rcases hz.1 with rfl | rfl
           . rw [q0,h0];left;simp
           . rw [q7,h0,Nat.or_zero];exact ha_inv
         . simp only [e5,Finset.mem_filter,Finset.mem_insert,Finset.mem_singleton] at hz
           rcases hz.1 with rfl | rfl
           . rw [q0,h1,Nat.and_assoc,Nat.and_self];exact ha_inv
           . rw [q7,h1,x9 (by rw [Nat.and_assoc,Nat.and_self])];right;left;rfl
       . rcases (r6 M' z).mp hfz with h0 | h1
         . exact Or.inl h0
         . exact Or.inr (Or.inl h1)
      have hinv':∀ w ∈ insert z rest,j0 M' av (w&&&M'):=fun w hw =>
       (Finset.mem_insert.mp hw).elim (fun he=>he ▸ j) (f w)
      obtain ⟨m',hm',hb'⟩:=ih nu (insert z rest) av r hinv';refine ⟨m',?_,hb'⟩;simp only [length_cons]
      cases k:f2 M' a <;> cases n:f2 M' b
      . simp only [k,n,false_eq_true,↓reduceIte] at e hcard_s';omega
      . simp only [k,n,false_eq_true,↓reduceIte] at e hcard_s';omega
      . simp only [k,n,false_eq_true,↓reduceIte] at e hcard_s';omega
      . have hfz:=p k n
        simp only [k,n,hfz,↓reduceIte] at e hcard_s';omega
    . push Not at q
      obtain ⟨k,n,hfz⟩:=q;have hfa':f2 M' a=false:=Bool.eq_false_iff.mpr k;have hfb':f2 M' b=false:=Bool.eq_false_iff.mpr n;have hfz':f2 M' z=false:=Bool.eq_false_iff.mpr hfz;simp only [hfa',hfb',hfz',false_eq_true,↓reduceIte,Nat.add_zero] at e hcard_s'
      rcases Ca av ha_inv hb_inv hz with j | ⟨a',ha',b',hb',hab',hz'⟩
      . have hinv':∀ w ∈ insert z rest,j0 M' av (w&&&M'):=fun w hw =>
         (Finset.mem_insert.mp hw).elim (fun he=>he ▸ j) (f w)
        obtain ⟨m',hm',hbm'⟩:=ih nu (insert z rest) av r hinv';exact ⟨m',by simp only [length_cons];omega,hbm'⟩
      . have hinv':∀ w ∈ insert z rest,j0 M' (insert (z&&&M') av) (w&&&M'):=by
         intro w hw;rcases Finset.mem_insert.mp hw with rfl | hw'
         . exact Or.inr (Or.inr (Finset.mem_insert_self _ _))
         . rcases f w hw' with h0 | h1 | hm
           . exact Or.inl h0
           . exact Or.inr (Or.inl h1)
           . exact Or.inr (Or.inr (Finset.mem_insert_of_mem hm))
        obtain ⟨m',hm',hbm'⟩:=ih nu (insert z rest) (insert (z&&&M') av) r hinv';exact ⟨m'+1,by simp only [length_cons];omega,
         Or.inr (Or.inl ⟨a',ha',b',hb',hab',z&&&M',hz',hbm'⟩)⟩
  . have a1:z ∉ rest:=fun hm=>t (hs ▸ Finset.mem_union_right _ hm)
    have f:∀ w ∈ rest,j0 M' av (w&&&M'):=fun w hw =>
     i w (hs ▸ Finset.mem_union_right _ hw)
    have o:a ∈ s:=hs ▸ Finset.mem_union_left _ (by simp)
    have ha_inv:=i a o;have aa:z=M^^^a:=(Finset.mem_singleton.mp (Finset.mem_filter.mp hz).1);have l:f2 M' z=f2 M' a:=by
     rw [aa,Bool.eq_iff_iff,r6,r6,G6 v];constructor
     . rintro (h0 | h1)
       . right;have:=congrArg (M'^^^·) h0;simpa [<- Nat.xor_assoc] using this
       . left;have:=congrArg (M'^^^·) h1;simpa [<- Nat.xor_assoc] using this
     . rintro (h0 | h1)
       . right;simp [h0]
       . left;simp [h1]
    have e:(s.filter (fun w=>f2 M' w=true)).card ≤
      (rest.filter (fun w=>f2 M' w=true)).card+(if f2 M' a=true then 1 else 0):=by
     rw [hs,Finset.filter_union,Finset.filter_singleton];have hu:=Finset.card_union_le (if f2 M' a=true then {a} else ∅)
      (rest.filter (fun w=>f2 M' w=true))
     split_ifs at hu ⊢ <;> simp only [Finset.card_singleton,Finset.card_empty] at hu <;> omega
    have hcard_s':((insert z rest).filter (fun w=>f2 M' w=true)).card =
      (rest.filter (fun w=>f2 M' w=true)).card+(if f2 M' a=true then 1 else 0):=by
     rw [Finset.filter_insert,l];split_ifs with hf
     . rw [Finset.card_insert_of_notMem (fun hm=>a1 (Finset.mem_filter.mp hm).1)]
     . simp
    by_cases k:f2 M' a=true
    . have j:j0 M' av (z&&&M'):=by
       rcases (r6 M' z).mp (l ▸ k) with h0 | h1
       . exact Or.inl h0
       . exact Or.inr (Or.inl h1)
      have hinv':∀ w ∈ insert z rest,j0 M' av (w&&&M'):=fun w hw =>
       (Finset.mem_insert.mp hw).elim (fun he=>he ▸ j) (f w)
      obtain ⟨m',hm',hb'⟩:=ih (nu - 1) (insert z rest) av r hinv';exact ⟨m',by simp only [length_cons];omega,A7 hb' (by omega)⟩
    . rcases Cb v av ha_inv hz with j | ⟨a',ha',hz'⟩
      . have hinv':∀ w ∈ insert z rest,j0 M' av (w&&&M'):=fun w hw =>
         (Finset.mem_insert.mp hw).elim (fun he=>he ▸ j) (f w)
        obtain ⟨m',hm',hb'⟩:=ih (nu - 1) (insert z rest) av r hinv';exact ⟨m',by simp only [length_cons];omega,A7 hb' (by omega)⟩
      . have hinv':∀ w ∈ insert z rest,j0 M' (insert (z&&&M') av) (w&&&M'):=by
         intro w hw;rcases Finset.mem_insert.mp hw with rfl | hw'
         . exact Or.inr (Or.inr (Finset.mem_insert_self _ _))
         . rcases f w hw' with h0 | h1 | hm
           . exact Or.inl h0
           . exact Or.inr (Or.inl h1)
           . exact Or.inr (Or.inr (Finset.mem_insert_of_mem hm))
        obtain ⟨m',hm',hb'⟩:=ih (nu - 1) (insert z rest) (insert (z&&&M') av) r hinv';exact ⟨m'+1,by simp only [length_cons];omega,
         Or.inr (Or.inr ⟨ab,a',ha',z&&&M',hz',hb'⟩)⟩
end MaskOps
section Encoding
def u7:List Bool->ℕ
 | []=>0
 | b::l=>b.toNat+2*u7 l
theorem V7 (l:List Bool) (i:ℕ):(u7 l).testBit i=l.getD i false:=by
 induction l generalizing i with
 | nil=>simp [u7]
 | cons b l ih =>
  cases i with
  | zero=>simp only [u7,Nat.testBit_zero,List.getD_cons_zero];cases b <;> simp
  | succ i =>
   rw [Nat.testBit_add_one,List.getD_cons_succ,<- ih i]
   congr 1;simp only [u7];cases b
   . simp
   . simp;omega
lemma O0 (w p:ℕ):beq (land w (Nat.pow 2 p)) 0=!w.testBit p:=by
 change (w&&&2^p==0)=!w.testBit p;cases hb:w.testBit p
 . simp only [Bool.not_false,beq_iff_eq];apply Nat.eq_of_testBit_eq;intro k
   rw [Nat.testBit_and,Nat.testBit_two_pow];by_cases hk:p=k
   . subst hk;simp [hb]
   . simp [hk]
 . simp only [Bool.not_true,beq_eq_false_iff_ne];intro h0
   have:=congrArg (·.testBit p) h0;rw [Nat.testBit_and,Nat.testBit_two_pow] at this;simp [hb] at this
def p5 (pairs:List (ℕ×ℕ)) (w:ℕ):ℕ:=List.rec (motive:=fun _=>ℕ) 0 (fun pq _ ih=>Bool.rec (motive:=fun _=>ℕ) (add 1 (Nat.mul 2 ih)) (Nat.mul 2 ih) (beq (land w (Nat.pow 2 pq.1)) 0)) pairs
def p4 (pairs:List (ℕ×ℕ)) (w:ℕ):ℕ:=List.rec (motive:=fun _=>ℕ) 0 (fun pq _ ih=>Bool.rec (motive:=fun _=>ℕ) (add 1 (Nat.mul 2 ih)) (Nat.mul 2 ih) (beq (land w (Nat.pow 2 pq.2)) 0)) pairs
lemma Wa (pairs:List (ℕ×ℕ)) (w:ℕ):p5 pairs w=u7 (pairs.map fun pq=>w.testBit pq.1):=by
 induction pairs with
 | nil=>rfl
 | cons pq tl ih =>
  change Bool.rec (motive:=fun _=>ℕ) (add 1 (Nat.mul 2 (p5 tl w))) (Nat.mul 2 (p5 tl w)) (beq (land w (Nat.pow 2 pq.1)) 0)=_;rw [O0,ih,List.map_cons,u7];cases w.testBit pq.1 <;> simp
lemma Vz (pairs:List (ℕ×ℕ)) (w:ℕ):p4 pairs w=u7 (pairs.map fun pq=>w.testBit pq.2):=by
 induction pairs with
 | nil=>rfl
 | cons pq tl ih =>
  change Bool.rec (motive:=fun _=>ℕ) (add 1 (Nat.mul 2 (p4 tl w))) (Nat.mul 2 (p4 tl w)) (beq (land w (Nat.pow 2 pq.2)) 0)=_;rw [O0,ih,List.map_cons,u7];cases w.testBit pq.2 <;> simp
lemma Cp {α:Type} (l:List α) (f:α->Bool) (r:ℕ) :
  (l.map f).getD r false=if h:r < l.length then f l[r] else false:=by
 simp only [List.getD_eq_getElem?_getD,List.getElem?_map];by_cases h:r < l.length <;> simp [h]
lemma q6 (pairs:List (ℕ×ℕ)) (w r:ℕ) :
  (p5 pairs w).testBit r=if h:r < pairs.length then w.testBit pairs[r].1 else false:=by
 rw [Wa,V7,Cp]
lemma q5 (pairs:List (ℕ×ℕ)) (w r:ℕ) :
  (p4 pairs w).testBit r=if h:r < pairs.length then w.testBit pairs[r].2 else false:=by
 rw [Vz,V7,Cp]
lemma Uh (pairs:List (ℕ×ℕ)) (a b:ℕ):p5 pairs (a&&&b)=p5 pairs a&&&p5 pairs b:=by
 apply Nat.eq_of_testBit_eq;intro r;rw [Nat.testBit_land,q6,q6,q6];split_ifs <;> simp
lemma Uo (pairs:List (ℕ×ℕ)) (a b:ℕ):p5 pairs (a|||b)=p5 pairs a|||p5 pairs b:=by
 apply Nat.eq_of_testBit_eq;intro r;rw [Nat.testBit_lor,q6,q6,q6];split_ifs <;> simp
lemma Uf (pairs:List (ℕ×ℕ)) (a b:ℕ):p4 pairs (a&&&b)=p4 pairs a&&&p4 pairs b:=by
 apply Nat.eq_of_testBit_eq;intro r;rw [Nat.testBit_land,q5,q5,q5];split_ifs <;> simp
lemma Un (pairs:List (ℕ×ℕ)) (a b:ℕ):p4 pairs (a|||b)=p4 pairs a|||p4 pairs b:=by
 apply Nat.eq_of_testBit_eq;intro r;rw [Nat.testBit_lor,q5,q5,q5];split_ifs <;> simp
lemma Ui {M:ℕ} {pairs:List (ℕ×ℕ)} (hM:∀ pq ∈ pairs,M.testBit pq.1=true) (a:ℕ) :
  p5 pairs (M^^^a)=(2^pairs.length - 1)^^^p5 pairs a:=by
 apply Nat.eq_of_testBit_eq;intro r;rw [Nat.testBit_xor,Nat.testBit_two_pow_sub_one,q6,q6]
 by_cases hr:r < pairs.length
 . simp [hr,Nat.testBit_xor,hM _ (List.getElem_mem hr)]
 . simp [hr]
lemma Ug {M:ℕ} {pairs:List (ℕ×ℕ)} (hM:∀ pq ∈ pairs,M.testBit pq.2=true) (a:ℕ) :
  p4 pairs (M^^^a)=(2^pairs.length - 1)^^^p4 pairs a:=by
 apply Nat.eq_of_testBit_eq;intro r;rw [Nat.testBit_xor,Nat.testBit_two_pow_sub_one,q5,q5]
 by_cases hr:r < pairs.length
 . simp [hr,Nat.testBit_xor,hM _ (List.getElem_mem hr)]
 . simp [hr]
def H1 (M target:ℕ) (e:List ℕ):List (ℕ×ℕ):=(e.filter fun b=>M.testBit b&&target.testBit b).flatMap fun p=>(e.filter fun b=>M.testBit b&&!target.testBit b).map fun q=>(p,q)
def V8 (pq:ℕ×ℕ):Bool:=beq (pq.1/6) (pq.2/6)||beq (pq.1 % 6) (pq.2 % 6)
def r0 (M target:ℕ) (e:List ℕ):List (ℕ×ℕ) :=
 let pos:=e.filter fun b=>M.testBit b&&target.testBit b
 let neg:=e.filter fun b=>M.testBit b&&!target.testBit b
 (pos.flatMap fun p=>(neg.filter fun q=>V8 (p,q)).map fun q=>(p,q)) ++
 (pos.flatMap fun p=>(neg.filter fun q=>!V8 (p,q)).map fun q=>(p,q))
lemma T8 (M target:ℕ) (e:List ℕ) (pq:ℕ×ℕ) :
  pq ∈ r0 M target e<->pq ∈ H1 M target e:=by
 simp only [r0,H1,mem_append,List.mem_flatMap,mem_map,List.mem_filter];constructor
 . rintro (⟨p,hp,q,⟨hq,_⟩,rfl⟩ | ⟨p,hp,q,⟨hq,_⟩,rfl⟩)
   . exact ⟨p,hp,q,hq,rfl⟩
   . exact ⟨p,hp,q,hq,rfl⟩
 . rintro ⟨p,hp,q,hq,rfl⟩
   cases ha:V8 (p,q)
   . right;exact ⟨p,hp,q,⟨hq,by simp [ha]⟩,rfl⟩
   . left;exact ⟨p,hp,q,⟨hq,ha⟩,rfl⟩
lemma U9 (M target:ℕ) (e:List ℕ) :
  ∀ pq ∈ r0 M target e,
   M.testBit pq.1=true/\target.testBit pq.1=true /\
   M.testBit pq.2=true/\target.testBit pq.2=false:=by
 intro pq f;rw [T8] at f;simp only [H1,List.mem_flatMap,mem_map,List.mem_filter,and_eq_true,Bool.not_eq_true'] at f
 rcases f with ⟨p,⟨_,k,i⟩,q,⟨_,j,h⟩,rfl⟩
 exact ⟨k,i,j,h⟩
end Encoding
structure J where
 tt:ℕ
 lo:ℕ
 hi:ℕ
 s0:ℕ
 s1:ℕ
 a0:ℕ
 a:ℕ
 b:ℕ
 c:ℕ
 nc:ℕ
 deriving DecidableEq
structure h7 where
 ls:ℕ
 pz:ℕ
 ws:List J
 deriving DecidableEq
inductive m2 where
 | nil:m2
 | cons:J->ℕ->m2->m2
inductive e2 where
 | nil:e2
 | cons:J->ℕ->ℕ->e2->e2
inductive d7 where
 | nil:d7
 | cons:J->Bool->ℕ->d7->d7
section FastEval
def e9 (n:ℕ) (f:ℕ->Bool):Bool:=f n
def L5 {α:Type} (n:ℕ) (f:ℕ->α):α:=f n
theorem c0 (n:ℕ) (f:ℕ->Bool):e9 n f=f n:=rfl
theorem z4 {α:Type} (n:ℕ) (f:ℕ->α):L5 n f=f n:=rfl
theorem d8 (x y:Bool):Bool.rec y true x=(x||y):=by cases x <;> rfl
lemma n5 (x y:Bool):(if x=true then true else y)=(x||y):=by cases x <;> rfl
lemma f7 {c t:Bool} (h:Bool.rec false t c=true) :
 c=true/\t=true:=by cases c <;> simp_all
lemma g1 {c t:Bool} (hc:c=true) (ht:t=true) :
 Bool.rec false t c=true:=by rw [hc];exact ht
def h8 (ls a b s:ℕ):Bool:=Bool.rec (Bool.rec (Bool.rec (Bool.rec true false (ble s ls)) true (beq b ls)) true (beq a ls)) true (beq ls 0)
def z3 (ls a s:ℕ):Bool:=Bool.rec (Bool.rec (Bool.rec true false (ble s ls)) true (beq a ls)) true (beq ls 0)
theorem Uj (ls a b s:ℕ) (h:ls=0\/ls=a\/ls=b\/ls < s):h8 ls a b s=true:=by
 unfold h8;simp only [e0]
 rcases h with rfl | h | h | hlt
 . simp
 . subst h;simp [Nat.beq_eq]
 . subst h;simp [Nat.beq_eq]
 . have hble:ble s ls=false:=by
    cases hb:ble s ls
    . rfl
    . have:=Nat.ble_eq.mp hb;omega
   split_ifs <;> simp_all
theorem Tu (ls a s:ℕ) (h:ls=0\/ls=a\/ls < s):z3 ls a s=true:=by
 unfold z3;simp only [e0]
 rcases h with rfl | h | hlt
 . simp
 . subst h;simp [Nat.beq_eq]
 . have hble:ble s ls=false:=by
    cases hb:ble s ls
    . rfl
    . have:=Nat.ble_eq.mp hb;omega
   split_ifs <;> simp_all
theorem m8 (ls a b s:ℕ):h8 ls a b s=true<->ls=0\/a=ls\/b=ls\/ls < s:=by
 unfold h8;simp only [e0]
 by_cases h0:beq ls 0=true
 . simp [h0,Nat.beq_eq.mp h0]
 . simp only [h0,false_eq_true,↓reduceIte]
   have h0':ls≠0:=fun he=>h0 (Nat.beq_eq.mpr he)
   by_cases ha:beq a ls=true
   . simp [ha,Nat.beq_eq.mp ha]
   . simp only [ha,false_eq_true,↓reduceIte]
     have ha':a≠ls:=fun he=>ha (Nat.beq_eq.mpr he)
     by_cases hb:beq b ls=true
     . simp [hb,Nat.beq_eq.mp hb]
     . simp only [hb,false_eq_true,↓reduceIte]
       have hb':b≠ls:=fun he=>hb (Nat.beq_eq.mpr he)
       cases hble:ble s ls
       . have e:ls < s:=by
          by_contra hge
          have:ble s ls=true:=Nat.ble_eq.mpr (by omega)
          rw [this] at hble;cases hble
         simp [h0',ha',hb',e]
       . have hle:s<=ls:=Nat.ble_eq.mp hble
         simp [h0',ha',hb',show ¬ ls < s by omega]
def e3 (d:Bool) (w:J):ℕ:=Bool.rec (motive:=fun _=>ℕ) w.s0 w.s1 d
def c7 (d:Bool) (ws:List J):ℕ:=List.rec (motive:=fun _=>ℕ) 0 (fun w _ ih=>lor (e3 d w) ih) ws
theorem y6 (d:Bool):c7 d []=0:=rfl
theorem m4 (d:Bool) (w:J) (ws:List J):c7 d (w::ws)=(e3 d w)|||c7 d ws:=rfl
theorem y0 (d:Bool) (l1 l2:List J):c7 d (l1++l2)=c7 d l1|||c7 d l2:=by
 induction l1 with
 | nil=>simp [y6]
 | cons x xs ih=>simp [m4,ih,Nat.or_assoc]
theorem U5 (d:Bool) (l:List J):c7 d l.reverse=c7 d l:=by
 induction l with
 | nil=>rfl
 | cons x xs ih=>rw [List.reverse_cons,y0,ih,m4,m4,y6,Nat.or_zero,Nat.or_comm]
theorem k8 (d:Bool) (ws:List J) (r:ℕ) :
  (c7 d ws).testBit r=ws.any (fun w=>(e3 d w).testBit r):=by
 induction ws with
 | nil=>simp [y6]
 | cons w ws ih=>simp [m4,ih]
def b3 (ws:List J):ℕ:=List.rec (motive:=fun _=>ℕ) 0 (fun w _ ih=>lor w.s0 ih) ws
def b5 (ws:List J):ℕ:=List.rec (motive:=fun _=>ℕ) 0 (fun w _ ih=>lor w.s1 ih) ws
def D4 (d:Bool):List J->List ℕ
 | []=>[]
 | _::tl =>
  let rest:=D4 d tl
  match tl,rest with
  | [],_=>[0]
  | w2::_,g9::_=>lor (e3 d w2) g9::rest
  | _,[]=>[0]
theorem Sz (d:Bool):∀ ws:List J,
  D4 d ws=match ws with | []=>[] | _::tl=>c7 d tl::D4 d tl:=by
 intro ws;induction ws with
 | nil=>rfl
 | cons _ tl ih =>
  cases tl with
  | nil=>rfl
  | cons w2 tl2 =>
   conv_lhs=>unfold D4
   simp only [ih];rfl
theorem l5 (ws:List J):b3 ws=c7 false ws:=by
 induction ws with
 | nil=>rfl
 | cons w ws ih=>change lor w.s0 (b3 ws)=lor w.s0 (c7 false ws);rw [ih]
theorem k3 (ws:List J):b5 ws=c7 true ws:=by
 induction ws with
 | nil=>rfl
 | cons w ws ih=>change lor w.s1 (b5 ws)=lor w.s1 (c7 true ws);rw [ih]
def p3:List J->m2
 | []=>.nil
 | w::tl=>.cons w (b3 tl) (p3 tl)
def e4:List J->e2
 | []=>.nil
 | w::tl=>.cons w (b5 tl) (b3 tl) (e4 tl)
noncomputable def D0 (l:m2):List J:=m2.rec (motive:=fun _=>List J) [] (fun w _ _ ih=>w::ih) l
noncomputable def i7 (l:e2):List J:=e2.rec (motive:=fun _=>List J) [] (fun w _ _ _ ih=>w::ih) l
theorem T7 (ws:List J):D0 (p3 ws)=ws:=by
 induction ws with
 | nil=>rfl
 | cons w tl ih=>change w::D0 (p3 tl)=w::tl;rw [ih]
theorem j8 (ws:List J):i7 (e4 ws)=ws:=by
 induction ws with
 | nil=>rfl
 | cons w tl ih=>change w::i7 (e4 tl)=w::tl;rw [ih]
def W7 (ws:List J) (k:ℕ->e2->Bool):Bool:=List.rec (motive:=fun _=>(ℕ->ℕ->e2->Bool)->Bool) (fun k=>k 0 0 .nil) (fun w _ ih k=>ih fun suf0 suf1 tl=>let nsuf0:=lor w.s0 suf0;let nsuf1:=lor w.s1 suf1;k nsuf0 nsuf1 (.cons w suf1 suf0 tl)) ws (fun suf0 _ l2=>k suf0 l2)
theorem Dg (ws:List J) (k:ℕ->e2->Bool) :
  W7 ws k=k (b3 ws) (e4 ws):=by
 have go:∀ (l:List J) (k2:ℕ->ℕ->e2->Bool),
   List.rec (motive:=fun _=>(ℕ->ℕ->e2->Bool)->Bool)
    (fun k=>k 0 0 .nil)
    (fun w _ ih k =>
     ih fun suf0 suf1 tl =>
      let f:=lor w.s0 suf0;
      let e:=lor w.s1 suf1;
       k f e (.cons w suf1 suf0 tl))
    l k2=k2 (b3 l) (b5 l) (e4 l):=by
  intro l;induction l with
  | nil=>intro _;rfl
  | cons w tl ih =>
   intro k2;change _=_;rw [ih];simp only [c0];rfl
 exact go ws (fun suf0 _ l2=>k suf0 l2)
def f3 (pz e:ℕ):List J->d7
 | []=>.nil
 | w::tl=>.cons w (beq (land (sub pz w.c) e) e) (b5 tl) (f3 pz e tl)
noncomputable def m5 (l:d7):List J:=d7.rec (motive:=fun _=>List J) [] (fun w _ _ _ ih=>w::ih) l
theorem n0 (pz e:ℕ) (ws:List J):m5 (f3 pz e ws)=ws:=by
 induction ws with
 | nil=>rfl
 | cons w tl ih=>change w::m5 (f3 pz e tl)=w::tl;rw [ih]
def Dm (pz e:ℕ) (ws:List J) (k:ℕ->d7->Bool):Bool:=List.rec (motive:=fun _=>(ℕ->ℕ->d7->Bool)->Bool) (fun k=>k 0 0 .nil) (fun w _ ih k=>ih fun suf0 suf1 tl=>let nsuf0:=lor w.s0 suf0;let nsuf1:=lor w.s1 suf1;Bool.rec (k nsuf0 nsuf1 (.cons w false suf1 tl)) (k nsuf0 nsuf1 (.cons w true suf1 tl)) (beq (land (sub pz w.c) e) e)) ws (fun suf0 _ l1k=>k suf0 l1k)
theorem Dc (pz e:ℕ) (ws:List J) (k:ℕ->d7->Bool) :
  Dm pz e ws k=k (b3 ws) (f3 pz e ws):=by
 have go:∀ (l:List J) (k2:ℕ->ℕ->d7->Bool),
   List.rec (motive:=fun _=>(ℕ->ℕ->d7->Bool)->Bool)
    (fun k=>k 0 0 .nil)
    (fun w _ ih k =>
     ih fun suf0 suf1 tl =>
      let i:=lor w.s0 suf0;
      let f:=lor w.s1 suf1;
      Bool.rec
       (k i f (.cons w false suf1 tl))
       (k i f (.cons w true suf1 tl))
       (beq (land (sub pz w.c) e) e))
    l k2=k2 (b3 l) (b5 l) (f3 pz e l):=by
  intro l;induction l with
  | nil=>intro _;rfl
  | cons w tl ih =>
   intro k2;change _=_;rw [ih]
   cases h:beq (land (sub pz w.c) e) e <;> simp only [f3,b3,b5,h]
 exact go ws (fun suf0 _ l1k=>k suf0 l1k)
def N9 (ws:List J) (k:ℕ->m2->Bool):Bool :=
 List.rec (motive:=fun _=>(ℕ->m2->Bool)->Bool)
  (fun k=>k 0 .nil)
  (fun w _ ih k=>ih fun suf0 tl=>let ns:=lor w.s0 suf0;k ns (.cons w suf0 tl))
  ws k
theorem N6 (ws:List J):∀ k,N9 ws k=k (b3 ws) (p3 ws):=by
 induction ws with
 | nil=>intro _;rfl
 | cons w tl ih=>intro k;change N9 tl _=_;rw [ih];simp only [c0];rfl
def f6:List J->ℕ
 | []=>0
 | w::tl=>w.s1|||f6 tl
def g3:List J->ℕ
 | []=>0
 | w::tl=>(w.s1&&&f6 tl)|||g3 tl
lemma M9 (l1 l2:List J):f6 (l1++l2)=f6 l1|||f6 l2:=by
 induction l1 with
 | nil=>simp [f6]
 | cons w tl ih=>simp [f6,ih,Nat.or_assoc]
lemma V5 (l1 l2:List J):g3 (l1++l2)=(f6 l1&&&f6 l2)|||g3 l1|||g3 l2:=by
 induction l1 with
 | nil=>simp [f6,g3]
 | cons w tl ih =>
  simp only [List.cons_append,g3,f6,M9,ih];apply Nat.eq_of_testBit_eq;intro r;simp only [Nat.testBit_lor,Nat.testBit_land]
  cases w.s1.testBit r <;> cases (f6 tl).testBit r <;> cases (f6 l2).testBit r <;> cases (g3 tl).testBit r <;> cases (g3 l2).testBit r <;> rfl
lemma V1 (l:List J):f6 l.reverse=f6 l:=by
 induction l with
 | nil=>rfl
 | cons w tl ih=>rw [List.reverse_cons,M9,ih];simp [f6,Nat.or_comm]
lemma Cv (l:List J):g3 l.reverse=g3 l:=by
 induction l with
 | nil=>rfl
 | cons w tl ih =>
  rw [List.reverse_cons,V5,V1,ih];simp only [f6,g3,Nat.or_zero,Nat.and_zero];rw [Nat.and_comm,Nat.or_comm]
lemma Cw (ws:List J) (r:ℕ) :
  (f6 ws).testBit r=ws.any (fun w=>w.s1.testBit r):=by
 induction ws with
 | nil=>simp [f6]
 | cons w tl ih=>simp [f6,ih]
lemma M0 (ws:List J) (r:ℕ) :
  (g3 ws).testBit r=false ->
   ∀ w1 ∈ ws,∀ w2 ∈ ws,w1.s1.testBit r=true->w2.s1.testBit r=true->w1=w2:=by
 induction ws with
 | nil=>intro _ _ h;cases h
 | cons w tl ih =>
  intro h w1 f w2 e h1 h2;simp only [g3,Nat.testBit_lor,Nat.testBit_land,Bool.or_eq_false_iff,Bool.and_eq_false_iff] at h
  rcases mem_cons.mp f with rfl | hw1' <;> rcases mem_cons.mp e with rfl | hw2'
  . rfl
  . exfalso
    have hs:(f6 tl).testBit r=true:=by
     rw [Cw,List.any_eq_true];exact ⟨w2,hw2',h2⟩
    rcases h.1 with ha | hb
    . rw [h1] at ha;cases ha
    . rw [hs] at hb;cases hb
  . exfalso
    have hs:(f6 tl).testBit r=true:=by
     rw [Cw,List.any_eq_true];exact ⟨w1,hw1',h1⟩
    rcases h.1 with ha | hb
    . rw [h2] at ha;cases ha
    . rw [hs] at hb;cases hb
  . exact ih h.2 w1 hw1' w2 hw2' h1 h2
def u8 (ws:List J) (s d:ℕ) (k:ℕ->ℕ->Bool):Bool:=List.rec (motive:=fun _=>ℕ->ℕ->Bool) (fun s d=>k s d) (fun w _ ih s d=>ih (lor s w.s1) (lor d (land s w.s1))) ws s d
lemma A8 (ws:List J):∀ s d k,
  u8 ws s d k=k (s|||f6 ws) (d|||(s&&&f6 ws)|||g3 ws):=by
 induction ws with
 | nil=>intro s d k;simp [u8,f6,g3]
 | cons w tl ih =>
  intro s d k;change u8 tl (lor s w.s1) (lor d (land s w.s1)) k=_;rw [ih]
  congr 1
  . simp only [f6,i0,Nat.or_assoc]
  . simp only [f6,g3,i0,h9]
    apply Nat.eq_of_testBit_eq;intro r;simp only [Nat.testBit_lor,Nat.testBit_land]
    cases s.testBit r <;> cases w.s1.testBit r <;> cases d.testBit r <;> cases (f6 tl).testBit r <;> cases (g3 tl).testBit r <;> rfl
noncomputable def De (ws:e2) (s d:ℕ) (k:ℕ->ℕ->Bool):Bool:=e2.rec (motive:=fun _=>ℕ->ℕ->Bool) (fun s d=>k s d) (fun w _ _ _ ih s d=>ih (lor s w.s1) (lor d (land s w.s1))) ws s d
lemma Sp (ws:e2):∀ s d k,De ws s d k=u8 (i7 ws) s d k:=by
 induction ws with
 | nil=>intro _ _ _;rfl
 | cons w _ _ tl ih=>intro s d k;exact ih _ _ k
def D3 (e:ℕ) (w:J):Bool:=beq (land e w.s0) 0||beq (land e w.a0) 0
def w7 (e:ℕ) (w:J):ℕ:=if beq (land e w.s0) 0 then (if beq (land e w.a0) 0 then w.s1 else w.a0) else w.s0
def m6 (e:ℕ):List J->ℕ
 | []=>0
 | w::tl=>w7 e w|||m6 e tl
lemma U1 (e:ℕ) (l1 l2:List J) :
  m6 e (l1++l2)=m6 e l1|||m6 e l2:=by
 induction l1 with
 | nil=>simp [m6]
 | cons w tl ih=>simp [m6,ih,Nat.or_assoc]
lemma Cj (e:ℕ) (l:List J):m6 e l.reverse=m6 e l:=by
 induction l with
 | nil=>rfl
 | cons w tl ih=>rw [List.reverse_cons,U1,ih];simp [m6,Nat.or_comm]
lemma Rv (e:ℕ) (ws:List J) (r:ℕ) :
  (m6 e ws).testBit r=ws.any (fun w=>(w7 e w).testBit r):=by
 induction ws with
 | nil=>simp [m6]
 | cons w tl ih=>simp [m6,ih]
def n4 (e:ℕ) (ws:List J) (f:ℕ) (k:ℕ->Bool):Bool:=List.rec (motive:=fun _=>ℕ->Bool) k (fun w _ ih f=>Bool.rec (Bool.rec false (ih (lor f w.s0)) (beq (land e w.a0) 0)) (Bool.rec (ih (lor f w.a0)) (ih (lor f w.s1)) (beq (land e w.a0) 0)) (beq (land e w.s0) 0)) ws f
lemma V3 (e:ℕ) (ws:List J):∀ f k,
  n4 e ws f k=(ws.all (D3 e)&&k (f|||m6 e ws)):=by
 induction ws with
 | nil=>intro f k;simp [n4,m6]
 | cons w tl ih =>
  intro f k;change Bool.rec (motive:=fun _=>Bool)
   (Bool.rec false (n4 e tl (lor f w.s0) k) (beq (land e w.a0) 0))
   (Bool.rec (n4 e tl (lor f w.a0) k) (n4 e tl (lor f w.s1) k) (beq (land e w.a0) 0))
   (beq (land e w.s0) 0)=_
  simp only [e0,ih,all_cons,D3,w7,m6,i0,Nat.or_assoc]
  cases beq (land e w.s0) 0 <;> cases beq (land e w.a0) 0 <;> simp
noncomputable def H5 (e:ℕ) (ws:e2) (f:ℕ) (k:ℕ->Bool):Bool:=e2.rec (motive:=fun _=>ℕ->Bool) k (fun w _ _ _ ih f=>Bool.rec (Bool.rec false (ih (lor f w.s0)) (beq (land e w.a0) 0)) (Bool.rec (ih (lor f w.a0)) (ih (lor f w.s1)) (beq (land e w.a0) 0)) (beq (land e w.s0) 0)) ws f
lemma So (e:ℕ) (ws:e2):∀ f k,H5 e ws f k=n4 e (i7 ws) f k:=by
 induction ws with
 | nil=>intro _ _;rfl
 | cons w _ _ tl ih =>
  intro f k;change Bool.rec (motive:=fun _=>Bool)
   (Bool.rec false (H5 e tl (lor f w.s0) k) (beq (land e w.a0) 0))
   (Bool.rec (H5 e tl (lor f w.a0) k) (H5 e tl (lor f w.s1) k) (beq (land e w.a0) 0))
   (beq (land e w.s0) 0)=_
  simp only [ih];rfl
def p0 (e:ℕ) (ws:List J):Bool:=u8 ws 0 0 fun _ d=>let once:=xor e d;n4 once ws 0 fun cov=>beq cov e
lemma V4 (e:ℕ) (ws:List J) :
  p0 e ws=(ws.all (D3 (e^^^g3 ws))&&beq (m6 (e^^^g3 ws) ws) e):=by
 unfold p0;rw [A8,V3];simp [q2]
noncomputable def M5 (l i h f:ℕ) (j k:List J) (e:e2):Bool :=
 u8 j h 0 fun s1 d1 =>
 u8 k s1 d1 fun g9 d2 =>
 De e g9 d2 fun _ d3 =>
  let once:=xor l d3;
   let go (cov0:ℕ):Bool :=
    n4 once j cov0 fun c1 =>
    n4 once k c1 fun c2 =>
    H5 once e c2 fun c3=>beq c3 l
   Bool.rec
    (Bool.rec false (go i) (beq (land once f) 0))
    (Bool.rec (go f) (go h) (beq (land once f) 0))
    (beq (land once i) 0)
def z5 (f e j k h i:ℕ):Bool:=let o0:=lor e j;Bool.rec (Bool.rec (let o1:=lor e k;Bool.rec (beq (lor o1 i) f) true (beq (lor o1 h) f)) true (beq (lor o0 i) f)) true (beq (lor o0 h) f)
def g8 (f h e:List J):List J:=f.reverse++(h.reverse++e)
lemma M1 (i:ℕ) (nw:J) (f h:List J) (e:e2) :
  M5 i nw.s0 nw.s1 nw.a0 f h e =
   p0 i (nw::g8 f h (i7 e)):=by
 unfold M5;rw [A8,A8,Sp,A8,V4];have j :
   ((((0|||(nw.s1&&&f6 f)|||g3 f) |||
    ((nw.s1|||f6 f)&&&f6 h)|||g3 h) |||
    (((nw.s1|||f6 f)|||f6 h)&&&f6 (i7 e))|||g3 (i7 e))) =
   g3 (nw::g8 f h (i7 e)):=by
  simp only [g8,g3,f6,V5,M9,Cv,V1,h9,i0];apply Nat.eq_of_testBit_eq;intro r;simp only [Nat.testBit_lor,Nat.testBit_land,Nat.zero_testBit]
  cases nw.s1.testBit r <;> cases (f6 f).testBit r <;> cases (g3 f).testBit r <;>
  cases (f6 h).testBit r <;> cases (g3 h).testBit r <;>
  cases (f6 (i7 e)).testBit r <;> cases (g3 (i7 e)).testBit r <;> rfl
 rw [show xor i _=i^^^g3 (nw::g8 f h (i7 e)) from congrArg (i^^^·) j]
 set once:=i^^^g3 (nw::g8 f h (i7 e))
 simp only [e0,So,V3,g8,all_cons,all_append,all_reverse,
  D3,w7,m6,U1,Cj,i0,Nat.or_assoc,Bool.and_assoc]
 cases beq (land once nw.s0) 0 <;> cases beq (land once nw.a0) 0 <;>
 simp [Nat.or_assoc]
noncomputable def Cz (ws:d7) (s d:ℕ) (k:ℕ->ℕ->Bool):Bool:=d7.rec (motive:=fun _=>ℕ->ℕ->Bool) (fun s d=>k s d) (fun w _ _ _ ih s d=>ih (lor s w.s1) (lor d (land s w.s1))) ws s d
lemma Sh (ws:d7):∀ s d k,Cz ws s d k=u8 (m5 ws) s d k:=by
 induction ws with
 | nil=>intro _ _ _;rfl
 | cons w _ _ tl ih=>intro s d k;exact ih _ _ k
noncomputable def B0 (e:ℕ) (ws:d7) (f:ℕ) (k:ℕ->Bool):Bool:=d7.rec (motive:=fun _=>ℕ->Bool) k (fun w _ _ _ ih f=>Bool.rec (Bool.rec false (ih (lor f w.s0)) (beq (land e w.a0) 0)) (Bool.rec (ih (lor f w.a0)) (ih (lor f w.s1)) (beq (land e w.a0) 0)) (beq (land e w.s0) 0)) ws f
lemma Sg (e:ℕ) (ws:d7):∀ f k,B0 e ws f k=n4 e (m5 ws) f k:=by
 induction ws with
 | nil=>intro _ _;rfl
 | cons w _ _ tl ih =>
  intro f k;change Bool.rec (motive:=fun _=>Bool)
   (Bool.rec false (B0 e tl (lor f w.s0) k) (beq (land e w.a0) 0))
   (Bool.rec (B0 e tl (lor f w.a0) k) (B0 e tl (lor f w.s1) k) (beq (land e w.a0) 0))
   (beq (land e w.s0) 0)=_
  simp only [ih];rfl
noncomputable def L7 (j m k l:ℕ) (e:J) (h i:List J) (f:d7):Bool :=
 u8 h (lor k e.s1) (land k e.s1) fun s1 d1 =>
 u8 i s1 d1 fun g9 d2 =>
 Cz f g9 d2 fun _ d3 =>
 let once:=xor j d3;
  let go (cov0:ℕ):Bool :=
   Bool.rec
    (Bool.rec false
     (n4 once h (lor cov0 e.s0) fun c1 =>
      n4 once i c1 fun c2 =>
      B0 once f c2 fun c3=>beq c3 j)
     (beq (land once e.a0) 0))
    (Bool.rec
     (n4 once h (lor cov0 e.a0) fun c1 =>
      n4 once i c1 fun c2 =>
      B0 once f c2 fun c3=>beq c3 j)
     (n4 once h (lor cov0 e.s1) fun c1 =>
      n4 once i c1 fun c2 =>
      B0 once f c2 fun c3=>beq c3 j)
     (beq (land once e.a0) 0))
    (beq (land once e.s0) 0)
  Bool.rec
   (Bool.rec false (go m) (beq (land once l) 0))
   (Bool.rec (go l) (go k) (beq (land once l) 0))
   (beq (land once m) 0)
lemma x7 (j:ℕ) (nw e:J) (h i:List J) (f:d7) :
  L7 j nw.s0 nw.s1 nw.a0 e h i f =
   p0 j (nw::e::g8 h i (m5 f)):=by
 unfold L7;rw [A8,A8,Sh,A8,V4];have k :
   ((((land nw.s1 e.s1|||(lor nw.s1 e.s1&&&f6 h)|||g3 h) |||
    ((lor nw.s1 e.s1|||f6 h)&&&f6 i)|||g3 i) |||
    (((lor nw.s1 e.s1|||f6 h)|||f6 i)&&&f6 (m5 f))|||g3 (m5 f))) =
   g3 (nw::e::g8 h i (m5 f)):=by
  simp only [g8,g3,f6,V5,M9,Cv,V1,h9,i0];apply Nat.eq_of_testBit_eq;intro r;simp only [Nat.testBit_lor,Nat.testBit_land]
  cases nw.s1.testBit r <;> cases e.s1.testBit r <;> cases (f6 h).testBit r <;>
  cases (g3 h).testBit r <;> cases (f6 i).testBit r <;> cases (g3 i).testBit r <;>
  cases (f6 (m5 f)).testBit r <;> cases (g3 (m5 f)).testBit r <;> rfl
 rw [show xor j _=j^^^g3 (nw::e::g8 h i (m5 f)) from congrArg (j^^^·) k]
 set once:=j^^^g3 (nw::e::g8 h i (m5 f))
 simp only [e0,Sg,V3,g8,all_cons,all_append,all_reverse,
  D3,w7,m6,U1,Cj,i0,Nat.or_assoc,Bool.and_assoc]
 cases beq (land once nw.s0) 0 <;> cases beq (land once nw.a0) 0 <;>
 cases beq (land once e.s0) 0 <;> cases beq (land once e.a0) 0 <;>
 simp [Nat.or_assoc]
def B5 (z:ℕ) (ws:List J):Bool:=List.rec (motive:=fun _=>Bool) false (fun x _ ih=>Bool.rec ih true (beq z x.tt)) ws
theorem Up (z:ℕ) (ws:List J):B5 z ws=(ws.map J.tt).contains z:=by
 induction ws with
 | nil=>rfl
 | cons x xs ih =>
  change Bool.rec (motive:=fun _=>Bool) (B5 z xs) true (beq z x.tt)=_;rw [e0,ih,List.map_cons,List.contains_cons];have hq:beq z x.tt=(z==x.tt):=rfl;rw [hq];cases z==x.tt <;> simp
def q8 (e z:ℕ) (ws:List J):Bool:=Bool.rec (Bool.rec (Bool.rec true false (B5 z ws)) false (beq z e)) false (beq z 0)
def k9 (z:ℕ) (ws:List J):Bool:=Bool.rec (Bool.rec true false (B5 z ws)) false (beq z 0)
def l3 (e z:ℕ) (ws:List J):Bool:=Bool.rec (Bool.rec true false (B5 z ws)) false (beq z e)
theorem Cq {e z:ℕ} {ws:List J} (h0:z≠0) (h1:z≠e) (hm:z ∉ ws.map J.tt) :
  q8 e z ws=true:=by
 unfold q8;simp only [e0,Up];have b0:beq z 0=false:=by
  cases h:beq z 0
  . rfl
  . exact absurd (Nat.beq_eq.mp h) h0
 have b1:beq z e=false:=by
  cases h:beq z e
  . rfl
  . exact absurd (Nat.beq_eq.mp h) h1
 have bm:(ws.map J.tt).contains z=false:=by
  cases h:(ws.map J.tt).contains z
  . rfl
  . exact absurd (List.contains_iff_mem.mp h) hm
 simp only [b0,b1,bm,false_eq_true,↓reduceIte]
theorem Qk {e z:ℕ} {ws:List J} (h:q8 e z ws=true) :
  k9 z ws=true:=by
 unfold q8 at h;unfold k9;simp only [e0] at h ⊢
 cases h0:beq z 0 <;> cases h1:beq z e <;> cases hm:B5 z ws <;> simp_all
theorem Qt {e z:ℕ} {ws:List J} (h:q8 e z ws=true) :
  l3 e z ws=true:=by
 unfold q8 at h;unfold l3;simp only [e0] at h ⊢
 cases h0:beq z 0 <;> cases h1:beq z e <;> cases hm:B5 z ws <;> simp_all
def e8 (xs e:List J) (k:List J->Bool):Bool:=List.rec (motive:=fun _=>List J->Bool) (fun e=>k e) (fun x _ ih e=>ih (x::e)) xs e
theorem j5 (xs:List J):∀ e k,e8 xs e k=k (xs.reverse++e):=by
 induction xs with
 | nil=>intro _ _;rfl
 | cons x xs ih=>intro e k;change e8 xs (x::e) k=_;rw [ih];simp
def r9 (target:ℕ) (ws:List J):Bool:=List.rec (motive:=fun _=>Bool) false (fun a t _=>List.rec (motive:=fun _=>Bool) (beq a.tt target) (fun _ _ _=>false) t) ws
theorem Da (target:ℕ) (ws:List J):r9 target ws=(ws.map J.tt==[target]):=by
 cases ws with
 | nil=>rfl
 | cons a t =>
  cases t with
  | nil=>simp [r9];rfl
  | cons _ _=>simp [r9]
def s3 (nb:Bool) (target e:ℕ) (ws:List J):Bool:=List.rec (motive:=fun _=>Bool) false (fun a t _=>List.rec (motive:=fun _=>Bool) (Bool.rec (Bool.rec false (beq a.tt e) nb) true (beq a.tt target)) (fun b t2 _=>List.rec (motive:=fun _=>Bool) (Bool.rec (beq (lor a.tt b.tt) target) true (beq (land a.tt b.tt) target)) (fun _ _ _=>false) t2) t) ws
def w8 (nb:Bool) (f target e:ℕ) (ws:List J):Bool:=List.rec (motive:=fun _=>Bool) false (fun a t _=>List.rec (motive:=fun _=>Bool) (Bool.rec (Bool.rec false (beq a.tt e) nb) true (beq a.tt target)) (fun b t2 _=>List.rec (motive:=fun _=>Bool) (let ab:=land a.tt b.tt;let aob:=lor a.tt b.tt;Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec false (Bool.rec (Bool.rec (let na:=xor f a.tt;let nbw:=xor f b.tt;Bool.rec (Bool.rec (Bool.rec (beq (lor a.tt nbw) target) true (beq (land a.tt nbw) target)) true (beq (lor na b.tt) target)) true (beq (land na b.tt) target)) true (beq aob e)) true (beq ab e)) nb) true (beq aob target)) true (beq ab target)) true (beq b.tt target)) true (beq a.tt target)) (fun c t3 _=>List.rec (motive:=fun _=>Bool) (let ab:=land a.tt b.tt;let aob:=lor a.tt b.tt;Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (beq (land (lor b.tt c.tt) a.tt) target) true (beq (lor (land b.tt c.tt) a.tt) target)) true (beq (land (lor a.tt c.tt) b.tt) target)) true (beq (lor (land a.tt c.tt) b.tt) target)) true (beq (land aob c.tt) target)) true (beq (lor ab c.tt) target)) true (beq (lor aob c.tt) target)) true (beq (land ab c.tt) target)) true (beq c.tt target)) true (beq b.tt target)) true (beq a.tt target)) (fun _ _ _=>false) t3) t2) t) ws
def g4 (ws:List J):ℕ:=List.rec (motive:=fun _=>ℕ) 0 (fun _ _ ih=>succ ih) ws
theorem u3 (ws:List J):g4 ws=ws.length:=by
 induction ws with
 | nil=>rfl
 | cons _ _ ih=>change g4 _+1=_+1;rw [ih]
def i4 (e tt i j h f l:ℕ) (a b:J) (k:J->Bool):Bool:=Nat.rec (motive:=fun _=>Bool) false (fun tt _=>Nat.rec (motive:=fun _=>Bool) false (fun i _=>Nat.rec (motive:=fun _=>Bool) false (fun j _=>Nat.rec (motive:=fun _=>Bool) false (fun h _=>Nat.rec (motive:=fun _=>Bool) false (fun f _=>Nat.rec (motive:=fun _=>Bool) false (fun l _=>Nat.rec (motive:=fun _=>Bool) false (fun x _=>Nat.rec (motive:=fun _=>Bool) false (fun y _=>Nat.rec (motive:=fun _=>Bool) false (fun zc _=>Nat.rec (motive:=fun _=>Bool) false (fun znc _=>k ⟨tt,i,j,h,f,l,x,y,zc,znc⟩) (add (xor e zc) 1)) (add (lor x y) 1)) (add (land a.b b.b) 1)) (add (lor a.a b.a) 1)) (add l 1)) (add f 1)) (add h 1)) (add j 1)) (add i 1)) (add tt 1)
def i5 (e tt i j h f l:ℕ) (a b:J) (k:J->Bool):Bool:=Nat.rec (motive:=fun _=>Bool) false (fun tt _=>Nat.rec (motive:=fun _=>Bool) false (fun i _=>Nat.rec (motive:=fun _=>Bool) false (fun j _=>Nat.rec (motive:=fun _=>Bool) false (fun h _=>Nat.rec (motive:=fun _=>Bool) false (fun f _=>Nat.rec (motive:=fun _=>Bool) false (fun l _=>Nat.rec (motive:=fun _=>Bool) false (fun x _=>Nat.rec (motive:=fun _=>Bool) false (fun y _=>Nat.rec (motive:=fun _=>Bool) false (fun zc _=>Nat.rec (motive:=fun _=>Bool) false (fun znc _=>k ⟨tt,i,j,h,f,l,x,y,zc,znc⟩) (add (xor e zc) 1)) (add (lor x y) 1)) (add (lor a.b b.b) 1)) (add (land a.a b.a) 1)) (add l 1)) (add f 1)) (add h 1)) (add j 1)) (add i 1)) (add tt 1)
def W2 (j k e ls pz:ℕ) (f:Bool) (h:ℕ->ℕ->List J->Bool) (ws:List J)
  (a:J) (l i:List J):Bool :=
 let tt:=xor j a.tt;
 Bool.rec false
  (let pz0:=sub pz a.c;
   Bool.rec false
    (Bool.rec false
     (let baseZ0:=lor (lor (b3 l) (b3 i)) a.a0;
      Nat.rec (motive:=fun _=>Bool) false (fun tt _ =>
      Nat.rec (motive:=fun _=>Bool) false (fun zlo _ =>
      Nat.rec (motive:=fun _=>Bool) false (fun zhi _ =>
       e8 l i fun r =>
        let nw:J:=⟨tt,zlo,zhi,a.a0,a.s1,a.s0,a.b,a.a,a.c,a.nc⟩
        Bool.rec (Bool.rec false
          (let pza:=sub pz0 a.c;
           Bool.rec false
            (Bool.rec false
             (Nat.rec (motive:=fun _=>Bool) false (fun pza _=>h tt pza (nw::a::r)) (add pza 1))
             (beq (lor baseZ0 a.s0) k))
            (beq (land pza e) e))
          f) true
         (Bool.rec false
          (Nat.rec (motive:=fun _=>Bool) false (fun pz0 _=>h tt pz0 (nw::r)) (add pz0 1))
          (beq baseZ0 k)))
       (add (xor k a.hi) 1)) (add (xor k a.lo) 1)) (add tt 1))
     (q8 j tt ws))
    (beq (land pz0 e) e))
  (z3 ls a.tt tt)
def B2 (j k i f ls pz:ℕ) (e:Bool) (h:ℕ->ℕ->List J->Bool) (ws:List J):List J->List J->Bool:=fun rem pre=>List.rec (motive:=fun _=>List J->Bool) (fun _=>false) (fun a post ih pre=>Bool.rec (ih (a::pre)) true (Bool.rec false (W2 j k i ls pz e h ws a pre post) (beq (lor f a.s1) k))) rem pre
noncomputable def G4 (o f e pz:ℕ) (j:ℕ->ℕ->List J->Bool) (ws:List J) (a b:J) (l h:ℕ) (k n:List J) (i:m2) (tt:ℕ):Bool:=let pz0:=sub pz (lor (land a.a b.nc) (land b.a a.nc));Bool.rec false (let zlo:=land a.lo b.lo;let zhi:=land a.hi b.hi;let zs1:=xor zlo zhi;let zs0:=land zlo zs1;Bool.rec false (Bool.rec false (let za0:=xor zs1 zs0;i4 e tt zlo zhi zs0 zs1 za0 a b fun nw=>e8 n (D0 i) fun m=>e8 k m fun r=>Nat.rec (motive:=fun _=>Bool) false (fun pz0 _=>j nw.tt pz0 (nw::r)) (add pz0 1)) (k9 tt ws)) (beq (lor (lor l h) zs0) o)) (beq (land pz0 f) f)
noncomputable def G7 (k p f e pz:ℕ) (j:ℕ->ℕ->List J->Bool) (ws:List J) (a b:J) (n h:ℕ) (l o:List J) (i:m2) (tt:ℕ):Bool:=let pz0:=sub pz (lor (land a.b b.nc) (land b.b a.nc));Bool.rec false (let zlo:=lor a.lo b.lo;let zhi:=lor a.hi b.hi;let zs1:=xor zlo zhi;let zs0:=land zlo zs1;Bool.rec false (Bool.rec false (let za0:=xor zs1 zs0;i5 e tt zlo zhi zs0 zs1 za0 a b fun nw=>e8 o (D0 i) fun m=>e8 l m fun r=>Nat.rec (motive:=fun _=>Bool) false (fun pz0 _=>j nw.tt pz0 (nw::r)) (add pz0 1)) (l3 k tt ws)) (beq (lor (lor n h) zs0) p)) (beq (land pz0 f) f)
noncomputable def G8 (k l h e ls pz:ℕ) (j:ℕ->ℕ->List J->Bool) (ws:List J)
  (m:m2) (i:List J) (f:ℕ):Bool :=
 m2.rec (motive:=fun _=>List J->ℕ->Bool) (fun _ _=>false)
  (fun a _ rest ih i f =>
   Bool.rec (ih (a::i) (lor f a.s0)) true (m2.rec (motive:=fun _=>List J->ℕ->Bool) (fun _ _=>false)
     (fun b suf0 post ih2 mid pm0 =>
      Bool.rec (Bool.rec (ih2 (b::mid) (lor pm0 b.s0)) true (let tt:=lor a.tt b.tt;Bool.rec false (G7 k l h e pz j ws a b pm0 suf0 i mid post tt) (h8 ls a.tt b.tt tt))) true (let tt:=land a.tt b.tt;Bool.rec false (G4 l h e pz j ws a b pm0 suf0 i mid post tt) (h8 ls a.tt b.tt tt)))
     rest [] f))
  m i f
noncomputable def C8 (t q e f i sz pz:ℕ) (h:ℕ->ℕ->List J->Bool) (ws:List J)
  (n:Bool) (a b:J) (x s:ℕ) (u v:List J) (l:m2) (tt j o p:ℕ):Bool :=
 let zs1:=xor o p;
 let zs0:=land o zs1;
 let baseZ:=lor (lor x s) zs0;
  let mkC (k:J->List J->Bool):Bool :=
   Bool.rec false
    (let za0:=xor zs1 zs0;
     Bool.rec
      (i4 f tt o p zs0 zs1 za0 a b fun nw =>
       e8 v (D0 l) fun m=>e8 u m fun r=>k nw r)
      (i5 f tt o p zs0 zs1 za0 a b fun nw =>
       e8 v (D0 l) fun m=>e8 u m fun r=>k nw r)
      n)
    (Bool.rec (k9 tt ws) (l3 t tt ws) n)
  Bool.rec (Bool.rec (Bool.rec (Bool.rec false
    (let pzab:=sub (sub j a.c) b.c;
     Bool.rec false (mkC fun nw r=>Nat.rec (motive:=fun _=>Bool) false (fun pzab _=>h nw.tt pzab (nw::a::b::r)) (add pzab 1)) (beq (land pzab e) e))
    (ble (succ sz) i)) true (Bool.rec false
    (let pzb:=sub j b.c;
     Bool.rec false (mkC fun nw r=>Nat.rec (motive:=fun _=>Bool) false (fun pzb _=>h nw.tt pzb (nw::b::r)) (add pzb 1)) (beq (land pzb e) e))
    (beq (lor baseZ b.s0) q))) true (Bool.rec false
    (let pza:=sub j a.c;
     Bool.rec false (mkC fun nw r=>Nat.rec (motive:=fun _=>Bool) false (fun pza _=>h nw.tt pza (nw::a::r)) (add pza 1)) (beq (land pza e) e))
    (beq (lor baseZ a.s0) q))) true (Bool.rec false (mkC fun nw r=>Nat.rec (motive:=fun _=>Bool) false (fun j _=>h nw.tt j (nw::r)) (add j 1)) (beq baseZ q))
noncomputable def N0 (l m e f h sz ls pz:ℕ) (k:ℕ->ℕ->List J->Bool) (ws:List J) (n:m2) (j:List J) (i:ℕ):Bool:=m2.rec (motive:=fun _=>List J->ℕ->Bool) (fun _ _=>false) (fun a _ rest ih j i=>Bool.rec (ih (a::j) (lor i a.s0)) true (m2.rec (motive:=fun _=>List J->ℕ->Bool) (fun _ _=>false) (fun b suf0 post ih2 mid pm0=>Bool.rec (Bool.rec (ih2 (b::mid) (lor pm0 b.s0)) true (let tt:=lor a.tt b.tt;Bool.rec false (let pz0:=sub pz (lor (land a.b b.nc) (land b.b a.nc));Bool.rec false (let zlo:=lor a.lo b.lo;let zhi:=lor a.hi b.hi;C8 l m e f h sz pz k ws true a b pm0 suf0 j mid post tt pz0 zlo zhi) (beq (land pz0 e) e)) (h8 ls a.tt b.tt tt))) true (let tt:=land a.tt b.tt;Bool.rec false (let pz0:=sub pz (lor (land a.a b.nc) (land b.a a.nc));Bool.rec false (let zlo:=land a.lo b.lo;let zhi:=land a.hi b.hi;C8 l m e f h sz pz k ws false a b pm0 suf0 j mid post tt pz0 zlo zhi) (beq (land pz0 e) e)) (h8 ls a.tt b.tt tt))) rest [] i)) n j i
noncomputable def y7 (ls:ℕ)
  (e f:J->J->ℕ->ℕ->ℕ->ℕ->List J->List J->e2->ℕ->Bool)
  (l2:e2):Bool :=
 let inFree (a:J) (pre:List J) (rem:e2) (pre1 pre0:ℕ):Bool :=
  e2.rec (motive:=fun _=>List J->ℕ->ℕ->Bool) (fun _ _ _=>false)
   (fun b suf1 suf0 post ih mid pm1 pm0 =>
    Bool.rec (Bool.rec (ih (b::mid) (lor pm1 b.s1) (lor pm0 b.s0)) true (f a b pm1 suf1 pm0 suf0 pre mid post (lor a.tt b.tt))) true (e a b pm1 suf1 pm0 suf0 pre mid post (land a.tt b.tt)))
   rem [] pre1 pre0
 let inLt (a:J) (pre:List J) (rem:e2) (pre1 pre0:ℕ):Bool :=
  e2.rec (motive:=fun _=>List J->ℕ->ℕ->Bool) (fun _ _ _=>false)
   (fun b suf1 suf0 post ih mid pm1 pm0 =>
    Bool.rec (ih (b::mid) (lor pm1 b.s1) (lor pm0 b.s0)) true (Bool.rec
      (let tt:=lor a.tt b.tt;
       Bool.rec (f a b pm1 suf1 pm0 suf0 pre mid post tt) false (ble tt ls))
      (Bool.rec (f a b pm1 suf1 pm0 suf0 pre mid post (lor a.tt b.tt)) true (e a b pm1 suf1 pm0 suf0 pre mid post (land a.tt b.tt)))
      (beq b.tt ls)))
   rem [] pre1 pre0
 let inGt (a:J) (pre:List J) (rem:e2) (pre1 pre0:ℕ):Bool :=
  e2.rec (motive:=fun _=>List J->ℕ->ℕ->Bool) (fun _ _ _=>false)
   (fun b suf1 suf0 post ih mid pm1 pm0 =>
    Bool.rec (Bool.rec (ih (b::mid) (lor pm1 b.s1) (lor pm0 b.s0)) true (f a b pm1 suf1 pm0 suf0 pre mid post (lor a.tt b.tt))) true (Bool.rec
      (Bool.rec
       (let tt:=land a.tt b.tt;
        Bool.rec (e a b pm1 suf1 pm0 suf0 pre mid post tt) false (ble tt ls))
       false (ble b.tt ls))
      (e a b pm1 suf1 pm0 suf0 pre mid post (land a.tt b.tt))
      (beq b.tt ls)))
   rem [] pre1 pre0
 let inLtNE (a:J) (pre:List J) (rem:e2) (pre1 pre0:ℕ):Bool :=
  e2.rec (motive:=fun _=>List J->ℕ->ℕ->Bool) (fun _ _ _=>false)
   (fun b suf1 suf0 post ih mid pm1 pm0 =>
    Bool.rec (ih (b::mid) (lor pm1 b.s1) (lor pm0 b.s0)) true (let tt:=lor a.tt b.tt;
      Bool.rec (f a b pm1 suf1 pm0 suf0 pre mid post tt) false (ble tt ls)))
   rem [] pre1 pre0
 let inGtNE (a:J) (pre:List J) (rem:e2) (pre1 pre0:ℕ):Bool :=
  e2.rec (motive:=fun _=>List J->ℕ->ℕ->Bool) (fun _ _ _=>false)
   (fun b suf1 suf0 post ih mid pm1 pm0 =>
    Bool.rec (Bool.rec (ih (b::mid) (lor pm1 b.s1) (lor pm0 b.s0)) true (f a b pm1 suf1 pm0 suf0 pre mid post (lor a.tt b.tt))) true (Bool.rec
      (let tt:=land a.tt b.tt;
       Bool.rec (e a b pm1 suf1 pm0 suf0 pre mid post tt) false (ble tt ls))
      false (ble b.tt ls)))
   rem [] pre1 pre0
 Bool.rec
  (e2.rec (motive:=fun _=>Bool) false
   (fun a _ _ rest _ =>
    Bool.rec
     (e2.rec (motive:=fun _=>List J->ℕ->ℕ->Bool) (fun _ _ _=>false)
      (fun a _ _ rest ih pre pre1 pre0 =>
       Bool.rec (ih (a::pre) (lor pre1 a.s1) (lor pre0 a.s0)) true (Bool.rec
         (Bool.rec
          (inGt a pre rest pre1 pre0) (inLt a pre rest pre1 pre0) (ble a.tt ls))
         (inFree a pre rest pre1 pre0)
         (beq a.tt ls)))
      l2 [] 0 0)
     (Bool.rec (e2.rec (motive:=fun _=>List J->ℕ->ℕ->Bool) (fun _ _ _=>false)
       (fun a2 _ _ rest2 ih pre pre1 pre0 =>
        Bool.rec (ih (a2::pre) (lor pre1 a2.s1) (lor pre0 a2.s0)) true (Bool.rec
          (inGtNE a2 pre rest2 pre1 pre0) (inLtNE a2 pre rest2 pre1 pre0) (ble a2.tt ls)))
       rest [a] a.s1 a.s0) true (inFree a [] rest 0 0))
     (beq a.tt ls))
   l2)
  (e2.rec (motive:=fun _=>List J->ℕ->ℕ->Bool) (fun _ _ _=>false)
   (fun a _ _ rest ih pre pre1 pre0 =>
    Bool.rec (ih (a::pre) (lor pre1 a.s1) (lor pre0 a.s0)) true (inFree a pre rest pre1 pre0))
   l2 [] 0 0)
  (beq ls 0)
noncomputable def H2 (ls:ℕ)
  (e f:J->Bool->J->Bool->ℕ->ℕ->List J->List J->d7->ℕ->Bool)
  (l1:d7):Bool :=
 let inFree (a:J) (ka:Bool) (pre:List J) (rem:d7) (pre1:ℕ):Bool :=
  d7.rec (motive:=fun _=>List J->ℕ->Bool) (fun _ _=>false)
   (fun b kb suf1 post ih mid pm1 =>
    Bool.rec (Bool.rec (ih (b::mid) (lor pm1 b.s1)) true (f a ka b kb pm1 suf1 pre mid post (lor a.tt b.tt))) true (e a ka b kb pm1 suf1 pre mid post (land a.tt b.tt)))
   rem [] pre1
 let inLt (a:J) (ka:Bool) (pre:List J) (rem:d7) (pre1:ℕ):Bool :=
  d7.rec (motive:=fun _=>List J->ℕ->Bool) (fun _ _=>false)
   (fun b kb suf1 post ih mid pm1 =>
    Bool.rec (ih (b::mid) (lor pm1 b.s1)) true (Bool.rec
      (let tt:=lor a.tt b.tt;
       Bool.rec (f a ka b kb pm1 suf1 pre mid post tt) false (ble tt ls))
      (Bool.rec (f a ka b kb pm1 suf1 pre mid post (lor a.tt b.tt)) true (e a ka b kb pm1 suf1 pre mid post (land a.tt b.tt)))
      (beq b.tt ls)))
   rem [] pre1
 let inGt (a:J) (ka:Bool) (pre:List J) (rem:d7) (pre1:ℕ):Bool :=
  d7.rec (motive:=fun _=>List J->ℕ->Bool) (fun _ _=>false)
   (fun b kb suf1 post ih mid pm1 =>
    Bool.rec (Bool.rec (ih (b::mid) (lor pm1 b.s1)) true (f a ka b kb pm1 suf1 pre mid post (lor a.tt b.tt))) true (Bool.rec
      (Bool.rec
       (let tt:=land a.tt b.tt;
        Bool.rec (e a ka b kb pm1 suf1 pre mid post tt) false (ble tt ls))
       false (ble b.tt ls))
      (e a ka b kb pm1 suf1 pre mid post (land a.tt b.tt))
      (beq b.tt ls)))
   rem [] pre1
 let inLtNE (a:J) (ka:Bool) (pre:List J) (rem:d7) (pre1:ℕ):Bool :=
  d7.rec (motive:=fun _=>List J->ℕ->Bool) (fun _ _=>false)
   (fun b kb suf1 post ih mid pm1 =>
    Bool.rec (ih (b::mid) (lor pm1 b.s1)) true (let tt:=lor a.tt b.tt;
      Bool.rec (f a ka b kb pm1 suf1 pre mid post tt) false (ble tt ls)))
   rem [] pre1
 let inGtNE (a:J) (ka:Bool) (pre:List J) (rem:d7) (pre1:ℕ):Bool :=
  d7.rec (motive:=fun _=>List J->ℕ->Bool) (fun _ _=>false)
   (fun b kb suf1 post ih mid pm1 =>
    Bool.rec (Bool.rec (ih (b::mid) (lor pm1 b.s1)) true (f a ka b kb pm1 suf1 pre mid post (lor a.tt b.tt))) true (Bool.rec
      (let tt:=land a.tt b.tt;
       Bool.rec (e a ka b kb pm1 suf1 pre mid post tt) false (ble tt ls))
      false (ble b.tt ls)))
   rem [] pre1
 Bool.rec
  (d7.rec (motive:=fun _=>Bool) false
   (fun a ka _ rest _ =>
    Bool.rec
     (d7.rec (motive:=fun _=>List J->ℕ->Bool) (fun _ _=>false)
      (fun a ka _ rest ih pre pre1 =>
       Bool.rec (ih (a::pre) (lor pre1 a.s1)) true (Bool.rec
         (Bool.rec
          (inGt a ka pre rest pre1) (inLt a ka pre rest pre1) (ble a.tt ls))
         (inFree a ka pre rest pre1)
         (beq a.tt ls)))
      l1 [] 0)
     (Bool.rec (d7.rec (motive:=fun _=>List J->ℕ->Bool) (fun _ _=>false)
       (fun a2 ka2 _ rest2 ih pre pre1 =>
        Bool.rec (ih (a2::pre) (lor pre1 a2.s1)) true (Bool.rec
          (inGtNE a2 ka2 pre rest2 pre1) (inLtNE a2 ka2 pre rest2 pre1) (ble a2.tt ls)))
       rest [a] a.s1) true (inFree a ka [] rest 0))
     (beq a.tt ls))
   l1)
  (d7.rec (motive:=fun _=>List J->ℕ->Bool) (fun _ _=>false)
   (fun a ka _ rest ih pre pre1 =>
    Bool.rec (ih (a::pre) (lor pre1 a.s1)) true (inFree a ka pre rest pre1))
   l1 [] 0)
  (beq ls 0)
noncomputable def H0 (e:ℕ) (i:ℕ->ℕ->List J->Bool) (ws:List J) (a b:J) (j k:List J) (h:d7) (tt f:ℕ):Bool:=Bool.rec false (let zlo:=land a.lo b.lo;let zhi:=land a.hi b.hi;let zs1:=xor zlo zhi;let zs0:=land zlo zs1;let za0:=xor zs1 zs0;i4 e tt zlo zhi zs0 zs1 za0 a b fun nw=>e8 k (m5 h) fun m=>e8 j m fun r=>Nat.rec (motive:=fun _=>Bool) false (fun f _=>i nw.tt f (nw::r)) (add f 1)) (k9 tt ws)
noncomputable def H4 (j e:ℕ) (i:ℕ->ℕ->List J->Bool) (ws:List J) (a b:J) (k l:List J) (h:d7) (tt f:ℕ):Bool:=Bool.rec false (let zlo:=lor a.lo b.lo;let zhi:=lor a.hi b.hi;let zs1:=xor zlo zhi;let zs0:=land zlo zs1;let za0:=xor zs1 zs0;i5 e tt zlo zhi zs0 zs1 za0 a b fun nw=>e8 l (m5 h) fun m=>e8 k m fun r=>Nat.rec (motive:=fun _=>Bool) false (fun f _=>i nw.tt f (nw::r)) (add f 1)) (l3 j tt ws)
noncomputable def A9 (q h f:ℕ) (l:ℕ->ℕ->List J->Bool) (ws:List J) (a b e:J) (i:ℕ) (o p:List J) (j:d7) (tt t n s k:ℕ):Bool:=let pzk:=sub t e.c;Bool.rec false (let zs0:=land n k;let za0:=xor k zs0;Bool.rec false (Bool.rec false (Bool.rec false (i4 f tt n s zs0 k za0 a b fun nw=>e8 p (m5 j) fun m=>e8 o m fun r=>Nat.rec (motive:=fun _=>Bool) false (fun pzk _=>l nw.tt pzk (nw::e::r)) (add pzk 1)) (k9 tt ws)) (L7 q zs0 k za0 e o p j)) (z5 q i zs0 za0 e.s0 e.a0)) (beq (land pzk h) h)
noncomputable def B1 (n s h f:ℕ) (l:ℕ->ℕ->List J->Bool) (ws:List J) (a b e:J) (i:ℕ) (p q:List J) (j:d7) (tt u o t k:ℕ):Bool:=let pzk:=sub u e.c;Bool.rec false (let zs0:=land o k;let za0:=xor k zs0;Bool.rec false (Bool.rec false (Bool.rec false (i5 f tt o t zs0 k za0 a b fun nw=>e8 q (m5 j) fun m=>e8 p m fun r=>Nat.rec (motive:=fun _=>Bool) false (fun pzk _=>l nw.tt pzk (nw::e::r)) (add pzk 1)) (l3 n tt ws)) (L7 s zs0 k za0 e p q j)) (z5 s i zs0 za0 e.s0 e.a0)) (beq (land pzk h) h)
noncomputable def V0 (l f e:ℕ) (j:ℕ->ℕ->List J->Bool) (ws:List J) (a b:J) (p q:List J) (i:d7) (tt o k n h:ℕ):Bool:=let pzab:=sub (sub o a.c) b.c;Bool.rec false (let zs0:=land k h;Bool.rec false (Bool.rec false (let za0:=xor h zs0;i4 e tt k n zs0 h za0 a b fun nw=>e8 q (m5 i) fun m=>e8 p m fun r=>Nat.rec (motive:=fun _=>Bool) false (fun pzab _=>j nw.tt pzab (nw::a::b::r)) (add pzab 1)) (k9 tt ws)) (beq (lor l zs0) l)) (beq (land pzab f) f)
noncomputable def V2 (k n f e:ℕ) (j:ℕ->ℕ->List J->Bool) (ws:List J) (a b:J) (q s:List J) (i:d7) (tt p l o h:ℕ):Bool:=let pzab:=sub (sub p a.c) b.c;Bool.rec false (let zs0:=land l h;Bool.rec false (Bool.rec false (let za0:=xor h zs0;i5 e tt l o zs0 h za0 a b fun nw=>e8 s (m5 i) fun m=>e8 q m fun r=>Nat.rec (motive:=fun _=>Bool) false (fun pzab _=>j nw.tt pzab (nw::a::b::r)) (add pzab 1)) (l3 k tt ws)) (beq (lor n zs0) n)) (beq (land pzab f) f)
noncomputable def G1 (n f e pz:ℕ) (j:ℕ->ℕ->List J->Bool) (ws:List J) (a b:J) (l h:ℕ) (k m:List J) (i:d7) (tt:ℕ):Bool:=let pz0:=sub pz (lor (land a.a b.nc) (land b.a a.nc));Bool.rec false (Bool.rec false (H0 e j ws a b k m i tt pz0) (beq (lor (lor l h) (xor (land a.lo b.lo) (land a.hi b.hi))) n)) (beq (land pz0 f) f)
noncomputable def G3 (k o f e pz:ℕ) (j:ℕ->ℕ->List J->Bool) (ws:List J) (a b:J) (m h:ℕ) (l n:List J) (i:d7) (tt:ℕ):Bool:=let pz0:=sub pz (lor (land a.b b.nc) (land b.b a.nc));Bool.rec false (Bool.rec false (H4 k e j ws a b l n i tt pz0) (beq (lor (lor m h) (xor (lor a.lo b.lo) (lor a.hi b.hi))) o)) (beq (land pz0 f) f)
noncomputable def v7 (k f e pz:ℕ) (j:ℕ->ℕ->List J->Bool) (ws:List J) (a b h:J) (o l:ℕ) (m n:List J) (i:d7) (tt:ℕ):Bool:=let pz0:=sub pz (lor (land a.a b.nc) (land b.a a.nc));Bool.rec false (let zlo:=land a.lo b.lo;let zhi:=land a.hi b.hi;let zs1:=xor zlo zhi;let other1:=lor o l;let baseZ:=lor other1 zs1;Bool.rec (Bool.rec false (A9 k f e j ws a b h other1 m n i tt pz0 zlo zhi zs1) (beq (lor baseZ h.s1) k)) true (Bool.rec false (H0 e j ws a b m n i tt pz0) (beq baseZ k))) (beq (land pz0 f) f)
noncomputable def v8 (k l f e pz:ℕ) (j:ℕ->ℕ->List J->Bool) (ws:List J) (a b h:J) (p m:ℕ) (n o:List J) (i:d7) (tt:ℕ):Bool:=let pz0:=sub pz (lor (land a.b b.nc) (land b.b a.nc));Bool.rec false (let zlo:=lor a.lo b.lo;let zhi:=lor a.hi b.hi;let zs1:=xor zlo zhi;let other1:=lor p m;let baseZ:=lor other1 zs1;Bool.rec (Bool.rec false (B1 k l f e j ws a b h other1 n o i tt pz0 zlo zhi zs1) (beq (lor baseZ h.s1) l)) true (Bool.rec false (H4 k e j ws a b n o i tt pz0) (beq baseZ l))) (beq (land pz0 f) f)
noncomputable def o6 (k f e pz:ℕ) (j:Bool) (i:ℕ->ℕ->List J->Bool) (ws:List J) (a:J) (ka:Bool) (b:J) (kb:Bool) (o n:ℕ) (l m:List J) (h:d7) (tt:ℕ):Bool:=let pz0:=sub pz (lor (land a.a b.nc) (land b.a a.nc));Bool.rec false (let zlo:=land a.lo b.lo;let zhi:=land a.hi b.hi;let zs1:=xor zlo zhi;let other1:=lor o n;let baseZ:=lor other1 zs1;Bool.rec (Bool.rec (Bool.rec (Bool.rec false (V0 k f e i ws a b l m h tt pz0 zlo zhi zs1) j) true (Bool.rec false (Bool.rec false (A9 k f e i ws a b b other1 l m h tt pz0 zlo zhi zs1) (beq (lor baseZ b.s1) k)) kb)) true (Bool.rec false (Bool.rec false (A9 k f e i ws a b a other1 l m h tt pz0 zlo zhi zs1) (beq (lor baseZ a.s1) k)) ka)) true (Bool.rec false (H0 e i ws a b l m h tt pz0) (beq baseZ k))) (beq (land pz0 f) f)
noncomputable def o7 (j l f e pz:ℕ) (k:Bool) (i:ℕ->ℕ->List J->Bool) (ws:List J) (a:J) (ka:Bool) (b:J) (kb:Bool) (p o:ℕ) (m n:List J) (h:d7) (tt:ℕ):Bool:=let pz0:=sub pz (lor (land a.b b.nc) (land b.b a.nc));Bool.rec false (let zlo:=lor a.lo b.lo;let zhi:=lor a.hi b.hi;let zs1:=xor zlo zhi;let other1:=lor p o;let baseZ:=lor other1 zs1;Bool.rec (Bool.rec (Bool.rec (Bool.rec false (V2 j l f e i ws a b m n h tt pz0 zlo zhi zs1) k) true (Bool.rec false (Bool.rec false (B1 j l f e i ws a b b other1 m n h tt pz0 zlo zhi zs1) (beq (lor baseZ b.s1) l)) kb)) true (Bool.rec false (Bool.rec false (B1 j l f e i ws a b a other1 m n h tt pz0 zlo zhi zs1) (beq (lor baseZ a.s1) l)) ka)) true (Bool.rec false (H4 j e i ws a b m n h tt pz0) (beq baseZ l))) (beq (land pz0 f) f)
noncomputable def V6 (i j f e ls pz:ℕ) (h:ℕ->ℕ->List J->Bool) (ws:List J) (l1:d7):Bool :=
 let doA (a:J) (ka:Bool) (b:J) (kb:Bool) (pm1 suf1:ℕ) (pre mid:List J) (post:d7) (tt:ℕ):Bool :=
  Bool.rec
   (Bool.rec
    (G1 j f e pz h ws a b pm1 suf1 pre mid post tt)
    (v7 j f e pz h ws a b b pm1 suf1 pre mid post tt)
    kb)
   (Bool.rec
    (v7 j f e pz h ws a b a pm1 suf1 pre mid post tt)
    (o6 j f e pz false h ws a true b true pm1 suf1 pre mid post tt)
    kb)
   ka
 let doO (a:J) (ka:Bool) (b:J) (kb:Bool) (pm1 suf1:ℕ) (pre mid:List J) (post:d7) (tt:ℕ):Bool :=
  Bool.rec
   (Bool.rec
    (G3 i j f e pz h ws a b pm1 suf1 pre mid post tt)
    (v8 i j f e pz h ws a b b pm1 suf1 pre mid post tt)
    kb)
   (Bool.rec
    (v8 i j f e pz h ws a b a pm1 suf1 pre mid post tt)
    (o7 i j f e pz false h ws a true b true pm1 suf1 pre mid post tt)
    kb)
   ka
 let inFree (a:J) (ka:Bool) (pre:List J) (rem:d7) (pre1:ℕ):Bool :=
  d7.rec (motive:=fun _=>List J->ℕ->Bool) (fun _ _=>false)
   (fun b kb suf1 post ih mid pm1 =>
    Bool.rec
     (Bool.rec (ih (b::mid) (lor pm1 b.s1)) true
      (doO a ka b kb pm1 suf1 pre mid post (lor a.tt b.tt)))
     true
     (doA a ka b kb pm1 suf1 pre mid post (land a.tt b.tt)))
   rem [] pre1
 let inLt (a:J) (ka:Bool) (pre:List J) (rem:d7) (pre1:ℕ):Bool :=
  d7.rec (motive:=fun _=>List J->ℕ->Bool) (fun _ _=>false)
   (fun b kb suf1 post ih mid pm1 =>
    Bool.rec (ih (b::mid) (lor pm1 b.s1)) true (Bool.rec
      (let tt:=lor a.tt b.tt;
       Bool.rec (doO a ka b kb pm1 suf1 pre mid post tt) false (ble tt ls))
      (Bool.rec (doO a ka b kb pm1 suf1 pre mid post (lor a.tt b.tt)) true (doA a ka b kb pm1 suf1 pre mid post (land a.tt b.tt)))
      (beq b.tt ls)))
   rem [] pre1
 let inGt (a:J) (ka:Bool) (pre:List J) (rem:d7) (pre1:ℕ):Bool :=
  d7.rec (motive:=fun _=>List J->ℕ->Bool) (fun _ _=>false)
   (fun b kb suf1 post ih mid pm1 =>
    Bool.rec (Bool.rec (ih (b::mid) (lor pm1 b.s1)) true (doO a ka b kb pm1 suf1 pre mid post (lor a.tt b.tt))) true (Bool.rec
      (Bool.rec
       (let tt:=land a.tt b.tt;
        Bool.rec (doA a ka b kb pm1 suf1 pre mid post tt) false (ble tt ls))
       false (ble b.tt ls))
      (doA a ka b kb pm1 suf1 pre mid post (land a.tt b.tt))
      (beq b.tt ls)))
   rem [] pre1
 let inLtNE (a:J) (ka:Bool) (pre:List J) (rem:d7) (pre1:ℕ):Bool :=
  d7.rec (motive:=fun _=>List J->ℕ->Bool) (fun _ _=>false)
   (fun b kb suf1 post ih mid pm1 =>
    Bool.rec (ih (b::mid) (lor pm1 b.s1)) true (let tt:=lor a.tt b.tt;
      Bool.rec (doO a ka b kb pm1 suf1 pre mid post tt) false (ble tt ls)))
   rem [] pre1
 let inGtNE (a:J) (ka:Bool) (pre:List J) (rem:d7) (pre1:ℕ):Bool :=
  d7.rec (motive:=fun _=>List J->ℕ->Bool) (fun _ _=>false)
   (fun b kb suf1 post ih mid pm1 =>
    Bool.rec (Bool.rec (ih (b::mid) (lor pm1 b.s1)) true (doO a ka b kb pm1 suf1 pre mid post (lor a.tt b.tt))) true (Bool.rec
      (let tt:=land a.tt b.tt;
       Bool.rec (doA a ka b kb pm1 suf1 pre mid post tt) false (ble tt ls))
      false (ble b.tt ls)))
   rem [] pre1
 Bool.rec
  (d7.rec (motive:=fun _=>Bool) false
   (fun a ka _ rest _ =>
    Bool.rec
     (d7.rec (motive:=fun _=>List J->ℕ->Bool) (fun _ _=>false)
      (fun a ka _ rest ih pre pre1 =>
       Bool.rec (ih (a::pre) (lor pre1 a.s1)) true (Bool.rec
         (Bool.rec
          (inGt a ka pre rest pre1) (inLt a ka pre rest pre1) (ble a.tt ls))
         (inFree a ka pre rest pre1)
         (beq a.tt ls)))
      l1 [] 0)
     (Bool.rec (d7.rec (motive:=fun _=>List J->ℕ->Bool) (fun _ _=>false)
       (fun a2 ka2 _ rest2 ih pre pre1 =>
        Bool.rec (ih (a2::pre) (lor pre1 a2.s1)) true (Bool.rec
          (inGtNE a2 ka2 pre rest2 pre1) (inLtNE a2 ka2 pre rest2 pre1) (ble a2.tt ls)))
       rest [a] a.s1) true (inFree a ka [] rest 0))
     (beq a.tt ls))
   l1)
  (d7.rec (motive:=fun _=>List J->ℕ->Bool) (fun _ _=>false)
   (fun a ka _ rest ih pre pre1 =>
    Bool.rec (ih (a::pre) (lor pre1 a.s1)) true (inFree a ka pre rest pre1))
   l1 [] 0)
  (beq ls 0)
noncomputable def D5 (j k f e i ls pz:ℕ) (h:ℕ->ℕ->List J->Bool) (ws:List J) (l:d7):Bool:=Bool.rec (V6 j k f e ls pz h ws l) (H2 ls (o6 k f e pz true h ws) (o7 j k f e pz true h ws) l) (beq i k)
noncomputable def I1 (i j f e ls pz:ℕ) (h:ℕ->ℕ->List J->Bool) (ws:List J) (l2:e2):Bool :=
 let bOneG (isOr:Bool) (a b:J) (pm1 suf1 pm0 suf0:ℕ) (pre mid:List J) (post:e2) (tt pz0 zlo zhi:ℕ):Bool :=
  let zs1:=xor zlo zhi;
  let zs0:=land zlo zs1;
  let base0:=lor (lor pm0 suf0) zs0;
   Bool.rec (Bool.rec (Bool.rec false
     (let pzb:=sub pz0 b.c;
      Bool.rec false
       (Bool.rec false
        (let za0:=xor zs1 zs0;
         Bool.rec
          (i4 e tt zlo zhi zs0 zs1 za0 a b fun nw =>
           e8 mid (i7 post) fun m=>e8 pre m fun r=>h tt pzb (nw::b::r))
          (i5 e tt zlo zhi zs0 zs1 za0 a b fun nw =>
           e8 mid (i7 post) fun m=>e8 pre m fun r=>h tt pzb (nw::b::r))
          isOr)
        (Bool.rec (k9 tt ws) (l3 i tt ws) isOr))
       (beq (land pzb f) f))
     (beq (lor base0 b.s0) j)) true (Bool.rec false
     (let pza:=sub pz0 a.c;
      Bool.rec false
       (Bool.rec false
        (let za0:=xor zs1 zs0;
         Bool.rec
          (i4 e tt zlo zhi zs0 zs1 za0 a b fun nw =>
           e8 mid (i7 post) fun m=>e8 pre m fun r=>h tt pza (nw::a::r))
          (i5 e tt zlo zhi zs0 zs1 za0 a b fun nw =>
           e8 mid (i7 post) fun m=>e8 pre m fun r=>h tt pza (nw::a::r))
          isOr)
        (Bool.rec (k9 tt ws) (l3 i tt ws) isOr))
       (beq (land pza f) f))
     (beq (lor base0 a.s0) j))) true (let other1:=lor pm1 suf1;
     Bool.rec false
      (let za0:=xor zs1 zs0;
       Bool.rec false
        (Bool.rec false
         (Bool.rec false
          (Bool.rec
           (i4 e tt zlo zhi zs0 zs1 za0 a b fun nw =>
            e8 mid (i7 post) fun m=>e8 pre m fun r=>h tt pz0 (nw::r))
           (i5 e tt zlo zhi zs0 zs1 za0 a b fun nw =>
            e8 mid (i7 post) fun m=>e8 pre m fun r=>h tt pz0 (nw::r))
           isOr)
          (Bool.rec (k9 tt ws) (l3 i tt ws) isOr))
         (M5 j zs0 zs1 za0 pre mid post))
        (Bool.rec (beq (lor other1 za0) j) true (beq (lor other1 zs0) j)))
      (beq (lor other1 zs1) j))
 let doAnd (a b:J) (pm1 suf1 pm0 suf0:ℕ) (pre mid:List J) (post:e2) (tt:ℕ):Bool :=
  let pz0:=sub pz (lor (land a.a b.nc) (land b.a a.nc));
   Bool.rec false
    (let zlo:=land a.lo b.lo;let zhi:=land a.hi b.hi;
     bOneG false a b pm1 suf1 pm0 suf0 pre mid post tt pz0 zlo zhi)
    (beq (land pz0 f) f)
 let doOr (a b:J) (pm1 suf1 pm0 suf0:ℕ) (pre mid:List J) (post:e2) (tt:ℕ):Bool :=
  let pz0:=sub pz (lor (land a.b b.nc) (land b.b a.nc));
   Bool.rec false
    (let zlo:=lor a.lo b.lo;let zhi:=lor a.hi b.hi;
     bOneG true a b pm1 suf1 pm0 suf0 pre mid post tt pz0 zlo zhi)
    (beq (land pz0 f) f)
 y7 ls doAnd doOr l2
noncomputable def I2 (l j e f ls pz:ℕ) (i:Bool) (h:ℕ->ℕ->List J->Bool) (ws:List J) (l2:e2):Bool :=
 let bOneG (isOr:Bool) (a b:J) (pm1 suf1:ℕ) (pre mid:List J) (post:e2) (tt pz0 zlo zhi:ℕ):Bool :=
  let zs1:=xor zlo zhi;
  let baseZ:=lor (lor pm1 suf1) zs1;
   let mkC (k:J->List J->Bool):Bool :=
    Bool.rec false
     (let zs0:=land zlo zs1;
      let za0:=xor zs1 zs0;
       Bool.rec
        (i4 f tt zlo zhi zs0 zs1 za0 a b fun nw =>
         e8 mid (i7 post) fun m=>e8 pre m fun r=>k nw r)
        (i5 f tt zlo zhi zs0 zs1 za0 a b fun nw =>
         e8 mid (i7 post) fun m=>e8 pre m fun r=>k nw r)
        isOr)
     (Bool.rec (k9 tt ws) (l3 l tt ws) isOr)
   Bool.rec (Bool.rec (Bool.rec (let pzab:=sub (sub pz0 a.c) b.c;
     Bool.rec false
      (mkC fun nw r =>
       Bool.rec
        (h tt pzab (nw::a::b::r))
        (Bool.rec false (h tt pzab (nw::a::b::r)) (p0 j (nw::a::b::r)))
        i)
      (beq (land pzab e) e)) true (Bool.rec false
     (let pzb:=sub pz0 b.c;
      Bool.rec false (mkC fun nw r=>h tt pzb (nw::b::r)) (beq (land pzb e) e))
     (beq (lor baseZ b.s1) j))) true (Bool.rec false
     (let pza:=sub pz0 a.c;
      Bool.rec false (mkC fun nw r=>h tt pza (nw::a::r)) (beq (land pza e) e))
     (beq (lor baseZ a.s1) j))) true (Bool.rec false (mkC fun nw r=>h tt pz0 (nw::r)) (beq baseZ j))
 let doAnd (a b:J) (pm1 suf1 _ _:ℕ) (pre mid:List J) (post:e2) (tt:ℕ):Bool :=
  let pz0:=sub pz (lor (land a.a b.nc) (land b.a a.nc));
   Bool.rec false
    (let zlo:=land a.lo b.lo;let zhi:=land a.hi b.hi;
     bOneG false a b pm1 suf1 pre mid post tt pz0 zlo zhi)
    (beq (land pz0 e) e)
 let doOr (a b:J) (pm1 suf1 _ _:ℕ) (pre mid:List J) (post:e2) (tt:ℕ):Bool :=
  let pz0:=sub pz (lor (land a.b b.nc) (land b.b a.nc));
   Bool.rec false
    (let zlo:=lor a.lo b.lo;let zhi:=lor a.hi b.hi;
     bOneG true a b pm1 suf1 pre mid post tt pz0 zlo zhi)
    (beq (land pz0 e) e)
 y7 ls doAnd doOr l2
noncomputable def N3 (i target j h e nk:ℕ) (f:ℕ->ℕ->List J->Bool) (ls pz:ℕ) (ws:List J):Bool:=let sz:=g4 ws;let maxNext:=succ nk;Bool.rec (Bool.rec false (N9 ws fun wsCut0 l0=>Bool.rec false (Bool.rec (N0 i j h e maxNext sz ls pz f ws l0 [] 0) (G8 i j h e ls pz f ws l0 [] 0) (beq sz (succ maxNext))) (beq wsCut0 j)) (ble sz (succ maxNext))) true (r9 target ws)
noncomputable def N7 (h target k f e nk:ℕ) (i j:ℕ->ℕ->List J->Bool) (ls pz:ℕ) (ws:List J):Bool:=let sz:=g4 ws;let maxNext:=succ nk;Bool.rec (Bool.rec false (Bool.rec (Bool.rec (Bool.rec (W7 ws fun wsCut0 l2=>Bool.rec (B2 h k f wsCut0 ls pz true i ws ws []) true (I2 h k f e ls pz (beq (succ (succ sz)) maxNext) j ws l2)) (Dm pz f ws fun wsCut0 l1k=>Bool.rec (B2 h k f wsCut0 ls pz true i ws ws []) true (D5 h k f e wsCut0 ls pz j ws l1k)) (beq (succ sz) maxNext)) (W7 ws fun wsCut0 l2=>Bool.rec (B2 h k f wsCut0 ls pz false i ws ws []) true (I1 h k f e ls pz j ws l2)) (beq sz maxNext)) (N9 ws fun wsCut0 l0=>Bool.rec false (G8 h k f e ls pz i ws l0 [] 0) (beq wsCut0 k)) (beq sz (succ maxNext))) (ble sz (succ maxNext))) true (r9 target ws)
noncomputable def t8 (h target e i f:ℕ):ℕ->(ℕ->ℕ->List J->Bool)×(ℕ->ℕ->List J->Bool):=let laneOnes:=shiftRight f 5;Nat.rec (motive:=fun _=>(ℕ->ℕ->List J->Bool)×(ℕ->ℕ->List J->Bool)) (fun _ _ ws=>r9 target ws,fun _ _ ws=>r9 target ws) (fun k ih=>Nat.rec (motive:=fun _=>(ℕ->ℕ->List J->Bool)×(ℕ->ℕ->List J->Bool)) (fun _ _ ws=>s3 false target e ws,fun _ _ ws=>s3 true target e ws) (fun k1 _=>Nat.rec (motive:=fun _=>(ℕ->ℕ->List J->Bool)×(ℕ->ℕ->List J->Bool)) (fun _ _ ws=>w8 false h target e ws,fun _ _ ws=>w8 true h target e ws) (fun k2 _=>Prod.rec (motive:=fun _=>(ℕ->ℕ->List J->Bool)×(ℕ->ℕ->List J->Bool)) (fun ih0 ih1=>(N3 h target i f laneOnes (succ (succ k2)) ih0,N7 h target i f laneOnes (succ (succ k2)) ih0 ih1)) ih) k1) k)
noncomputable def j2 (h target e i f:ℕ) (k:ℕ) (nb:Bool) (ls pz:ℕ) (ws:List J):Bool:=if nb then (t8 h target e i f k).2 ls pz ws else (t8 h target e i f k).1 ls pz ws
theorem M3 (h target f i e k:ℕ) :
  t8 h target f i e (k+3) =
   (N3 h target i e (shiftRight e 5) (k+2)
    (t8 h target f i e (k+2)).1,
    N7 h target i e (shiftRight e 5) (k+2)
    (t8 h target f i e (k+2)).1
    (t8 h target f i e (k+2)).2):=by
 rfl
def y9 (h:ℕ) (e f:Bool) (ls pz:ℕ) (c:List J):List h7:=if e then (if beq (c7 false c) h then [⟨ls,pz,c⟩] else []) else if f then (if p0 h c then [⟨ls,pz,c⟩] else []) else [⟨ls,pz,c⟩]
def j1 (l i f:ℕ) (d:Bool) (e sz ls pz:ℕ) (ws:List J)
  (a b:J) (sa sb j:ℕ) (r k:List J) (h:Bool):List h7 :=
 let tt:=if h then lor a.tt b.tt else land a.tt b.tt
 if !h8 ls a.tt b.tt tt then [] else
 let pz0:=if h then sub pz (lor (land a.b b.nc) (land b.b a.nc))
       else sub pz (lor (land a.a b.nc) (land b.a a.nc))
 if !beq (land pz0 f) f then [] else
 if !(if h then l3 l tt ws else k9 tt ws) then [] else
 let x:=if h then land a.a b.a else lor a.a b.a
 let y:=if h then lor a.b b.b else land a.b b.b
 let zc:=lor x y
 let laneOnes:=shiftRight f 5
 let znc:=xor laneOnes zc
 let zlo:=if h then lor a.lo b.lo else land a.lo b.lo
 let zhi:=if h then lor a.hi b.hi else land a.hi b.hi
 let zs1:=xor zlo zhi
 let zs0:=land zlo zs1
 let za0:=xor zs1 zs0
 let nw:J:=⟨tt,zlo,zhi,zs0,zs1,za0,x,y,zc,znc⟩
 let other:=lor j (c7 d k)
 let baseZ:=lor other (if d then zs1 else zs0)
 (if ble (sub sz 1) e&&beq baseZ i &&
   (!(d&&beq sz e)||(beq (lor other zs0) i||beq (lor other za0) i))
  then y9 i false (d&&beq sz e) tt pz0 (nw::r) else []) ++
 (let pza:=sub pz0 a.c
  if ble sz e&&beq (land pza f) f &&
   ((d&&beq sz e)||beq (lor baseZ sa) i) &&
   (!(d&&beq (succ sz) e)||z5 i other zs0 za0 a.s0 a.a0)
  then y9 i (d&&beq sz e) (d&&beq (succ sz) e) tt pza (nw::a::r) else []) ++
 (let pzb:=sub pz0 b.c
  if ble sz e&&beq (land pzb f) f &&
   ((d&&beq sz e)||beq (lor baseZ sb) i) &&
   (!(d&&beq (succ sz) e)||z5 i other zs0 za0 b.s0 b.a0)
  then y9 i (d&&beq sz e) (d&&beq (succ sz) e) tt pzb (nw::b::r) else []) ++
 (let pzab:=sub (sub pz0 a.c) b.c
  if ble (succ sz) e&&beq (land pzab f) f
  then y9 i (d&&beq (succ sz) e) (d&&beq (succ (succ sz)) e) tt pzab (nw::a::b::r) else [])
def j3 (h i f:ℕ) (d:Bool) (e sz ls pz:ℕ) (ws:List J) (a:J) (sa:ℕ) (j:List J) :
  List J->List J->ℕ->List h7
 | [],_,_=>[]
 | b::post,mid,pmCut =>
  let sb:=e3 d b
  let r:=g8 j mid post
  j1 h i f d e sz ls pz ws a b sa sb pmCut r post false ++
  j1 h i f d e sz ls pz ws a b sa sb pmCut r post true ++
  j3 h i f d e sz ls pz ws a sa j post (b::mid) (lor pmCut sb)
def i2 (h i f:ℕ) (d:Bool) (e sz ls pz:ℕ) (ws:List J):List J->List J->ℕ->List h7
 | [],_,_=>[]
 | a::rest,pre,preCut =>
  let sa:=e3 d a
  j3 h i f d e sz ls pz ws a sa pre rest [] preCut ++
  i2 h i f d e sz ls pz ws rest (a::pre) (lor preCut sa)
def C7 (i j e:ℕ) (f sz ls pz:ℕ) (ws:List J) (a:J) (h:ℕ) (r k:List J):List h7 :=
 let tt:=xor i a.tt
 if !z3 ls a.tt tt then [] else
 let pz0:=sub pz a.c
 if !beq (land pz0 e) e then [] else
 if !q8 i tt ws then [] else
 let zlo:=xor j a.lo
 let zhi:=xor j a.hi
 let nw:J:=⟨tt,zlo,zhi,a.a0,a.s1,a.s0,a.b,a.a,a.c,a.nc⟩
 let baseZ0:=lor (lor h (c7 false k)) a.a0
 (if ble sz f&&beq baseZ0 j then [⟨tt,pz0,nw::r⟩] else []) ++
 (let pza:=sub pz0 a.c
  if ble (succ sz) f&&beq (land pza e) e&&beq (lor baseZ0 a.s0) j
  then [⟨tt,pza,nw::a::r⟩] else [])
def t0 (h i f:ℕ) (e sz ls pz:ℕ) (ws:List J):List J->List J->ℕ->List h7
 | [],_,_=>[]
 | a::post,pre,preCut0 =>
  C7 h i f e sz ls pz ws a preCut0 (pre.reverse++post) post ++
  t0 h i f e sz ls pz ws post (a::pre) (lor preCut0 a.s0)
def q9 (f h e nk:ℕ) (p:Bool×h7):List (Bool×h7) :=
 let sz:=g4 p.2.ws
 let maxNext:=succ nk
 if !p.1||beq sz (succ maxNext) then
  if beq (c7 false p.2.ws) h then
   (i2 f h e false maxNext sz p.2.ls p.2.pz p.2.ws p.2.ws [] 0).map (fun s=>(false,s))
  else []
 else
  (i2 f h e true maxNext sz p.2.ls p.2.pz p.2.ws p.2.ws [] 0).map (fun s=>(true,s)) ++
  (t0 f h e maxNext sz p.2.ls p.2.pz p.2.ws p.2.ws [] 0).map (fun s=>(false,s))
lemma j9 {α:Type} (c:Bool) (l:List α) (f:α->Bool) :
  (if c=true then l else []).any f=(c&&l.any f):=by
 cases c <;> simp
lemma k0 (i:ℕ) (e h:Bool) (ls pz:ℕ) (c:List J) (f:h7->Bool) :
  (y9 i e h ls pz c).any f =
   if e then (beq (c7 false c) i&&f ⟨ls,pz,c⟩)
   else if h then (p0 i c&&f ⟨ls,pz,c⟩)
   else f ⟨ls,pz,c⟩:=by
 unfold y9;cases e <;> cases h <;> cases beq (c7 false c) i <;> cases p0 i c <;> simp
lemma L8 (nw a b:J) (f h e:List J) :
  c7 false (nw::a::b::g8 f h e) =
   lor (b3 (f.reverse++a::(h.reverse++b::e))) nw.s0:=by
 simp only [g8,l5,m4,y0,U5,e3,e0,i0];apply Nat.eq_of_testBit_eq;intro r;simp only [Nat.testBit_lor]
 cases nw.s0.testBit r <;> cases a.s0.testBit r <;> cases b.s0.testBit r <;>
 cases (c7 false f).testBit r <;> cases (c7 false h).testBit r <;> cases (c7 false e).testBit r <;> rfl
lemma x8 (nw a:J) (f h e:List J) :
  c7 false (nw::a::g8 f h e) =
   lor (lor (lor (lor (b3 f) (b3 h)) (b3 e)) nw.s0) a.s0:=by
 simp only [g8,l5,m4,y0,U5,e3,e0,i0];apply Nat.eq_of_testBit_eq;intro r;simp only [Nat.testBit_lor]
 cases nw.s0.testBit r <;> cases a.s0.testBit r <;>
 cases (c7 false f).testBit r <;> cases (c7 false h).testBit r <;> cases (c7 false e).testBit r <;> rfl
theorem Rq (p o f e ls pz:ℕ) (m:ℕ->ℕ->List J->Bool)
  (ws:List J) (a b:J) (n:ℕ) (q r i:List J) :
  (Bool.rec false
   (G4 o f (shiftRight f 5) pz m ws a b n (b3 i) q r (p3 i) (land a.tt b.tt))
   (h8 ls a.tt b.tt (land a.tt b.tt))) =
  (j1 p o f false e (succ e) ls pz ws a b a.s0 b.s0 n (g8 q r i) i false).any
   (fun s=>m s.ls s.pz s.ws):=by
 unfold G4 i4 j1 g8;simp only [c0,e0,j5,T7,l5,k0,Bool.false_and,false_eq_true,↓reduceIte];have l:ble (sub (succ e) 1) e=true:=Nat.ble_eq.mpr (by change e.succ - 1<=e;omega)
 have k:ble (succ e) e=false:=by
  cases h:ble (succ e) e
  . rfl
  . have:=Nat.ble_eq.mp h;omega
 have j:ble (succ (succ e)) e=false:=by
  cases h:ble (succ (succ e)) e
  . rfl
  . have:=Nat.ble_eq.mp h;omega
 cases h8 ls a.tt b.tt (land a.tt b.tt)
 . simp
 . simp only [↓reduceIte,Bool.not_true,false_eq_true]
   cases beq (land (sub pz (lor (land a.a b.nc) (land b.a a.nc))) f) f
   . simp
   . simp only [↓reduceIte,Bool.not_true,false_eq_true]
     cases k9 (land a.tt b.tt) ws
     . simp [l,k,j]
     . simp only [↓reduceIte,Bool.not_true,false_eq_true,l,k,j,
        Bool.true_and,Bool.false_and,Bool.not_false,Bool.true_or,Bool.false_or,Bool.and_true,
        any_append,any_nil,Bool.or_false,j9,k0]
       cases beq (lor (lor n (c7 false i)) (land (land a.lo b.lo) (xor (land a.lo b.lo) (land a.hi b.hi)))) o <;> simp
theorem Rx (m p f e ls pz:ℕ) (n:ℕ->ℕ->List J->Bool)
  (ws:List J) (a b:J) (o:ℕ) (q r i:List J) :
  (Bool.rec false
   (G7 m p f (shiftRight f 5) pz n ws a b o (b3 i) q r (p3 i) (lor a.tt b.tt))
   (h8 ls a.tt b.tt (lor a.tt b.tt))) =
  (j1 m p f false e (succ e) ls pz ws a b a.s0 b.s0 o (g8 q r i) i true).any
   (fun s=>n s.ls s.pz s.ws):=by
 unfold G7 i5 j1 g8;simp only [c0,e0,j5,T7,l5,k0,Bool.false_and,false_eq_true,↓reduceIte];have l:ble (sub (succ e) 1) e=true:=Nat.ble_eq.mpr (by change e.succ - 1<=e;omega)
 have k:ble (succ e) e=false:=by
  cases h:ble (succ e) e
  . rfl
  . have:=Nat.ble_eq.mp h;omega
 have j:ble (succ (succ e)) e=false:=by
  cases h:ble (succ (succ e)) e
  . rfl
  . have:=Nat.ble_eq.mp h;omega
 cases h8 ls a.tt b.tt (lor a.tt b.tt)
 . simp
 . simp only [↓reduceIte,Bool.not_true,false_eq_true]
   cases beq (land (sub pz (lor (land a.b b.nc) (land b.b a.nc))) f) f
   . simp
   . simp only [↓reduceIte,Bool.not_true,false_eq_true]
     cases l3 m (lor a.tt b.tt) ws
     . simp [l,k,j]
     . simp only [↓reduceIte,Bool.not_true,false_eq_true,l,k,j,
        Bool.true_and,Bool.false_and,Bool.not_false,Bool.true_or,Bool.false_or,Bool.and_true,
        any_append,any_nil,Bool.or_false,j9,k0]
       cases beq (lor (lor o (c7 false i)) (land (lor a.lo b.lo) (xor (lor a.lo b.lo) (lor a.hi b.hi)))) p <;> simp
theorem M4 (i n e f ls pz:ℕ) (h:ℕ->ℕ->List J->Bool) (ws:List J) :
  ∀ o j m,
   G8 i n e (shiftRight e 5) ls pz h ws (p3 o) j m =
    (i2 i n e false f (succ f) ls pz ws o j m).any (fun s=>h s.ls s.pz s.ws):=by
 have p:∀ a j o l k,
   m2.rec (motive:=fun _=>List J->ℕ->Bool) (fun _ _=>false)
    (fun b suf0 post ih2 l k =>
     Bool.rec (Bool.rec (ih2 (b::l) (lor k b.s0)) true (e9 (lor a.tt b.tt) fun tt=>Bool.rec false (G7 i n e (shiftRight e 5) pz h ws a b k suf0 j l post tt) (h8 ls a.tt b.tt tt))) true (e9 (land a.tt b.tt) fun tt=>Bool.rec false (G4 n e (shiftRight e 5) pz h ws a b k suf0 j l post tt) (h8 ls a.tt b.tt tt)))
    (p3 o) l k =
   (j3 i n e false f (succ f) ls pz ws a a.s0 j o l k).any (fun s=>h s.ls s.pz s.ws):=by
  intro a j o;induction o with
  | nil=>intro _ _;rfl
  | cons b post ih =>
   intro l k;change Bool.rec (motive:=fun _=>Bool) (Bool.rec (motive:=fun _=>Bool) _ true (e9 (lor a.tt b.tt) fun tt=>Bool.rec false (G7 i n e (shiftRight e 5) pz h ws a b k (b3 post) j l (p3 post) tt) (h8 ls a.tt b.tt tt))) true (e9 (land a.tt b.tt) fun tt=>Bool.rec false (G4 n e (shiftRight e 5) pz h ws a b k (b3 post) j l (p3 post) tt) (h8 ls a.tt b.tt tt))=_;rw [d8,d8,ih];simp only [j3,e3,any_append];rw [Bool.or_assoc]
   congr 1
   . rw [c0];simpa only [g8,List.append_assoc] using Rq i n e f ls pz h ws a b k j l post
   . congr 1
     rw [c0];simpa only [g8,List.append_assoc] using Rx i n e f ls pz h ws a b k j l post
 intro o;induction o with
 | nil=>intro _ _;rfl
 | cons a rest ih =>
  intro j m
  conv_lhs=>unfold G8
  change Bool.rec (motive:=fun _=>Bool) (G8 i n e (shiftRight e 5) ls pz h ws (p3 rest) (a::j) (lor m a.s0)) true _=_;rw [d8,ih];simp only [i2,e3,any_append]
  congr 1
  exact p a j rest [] m
theorem Co (j q e f sz ls pz:ℕ) (k:ℕ->ℕ->List J->Bool) (ws:List J)
  (x:sz<=f) :
  ∀ v l o,
   N0 j q e (shiftRight e 5) f sz ls pz k ws (p3 v) l o =
    (i2 j q e false f sz ls pz ws v l o).any (fun s=>k s.ls s.pz s.ws):=by
 have u:ble (sub sz 1) f=true:=Nat.ble_eq.mpr (by change sz - 1<=f;omega)
 have t:ble sz f=true:=Nat.ble_eq.mpr x;have r:∀ (i:Bool) (a b:J) (m:ℕ) (l n h:List J),
   (Bool.rec false
    (e9 (sub pz (if i then lor (land a.b b.nc) (land b.b a.nc) else lor (land a.a b.nc) (land b.a a.nc))) fun pz0 =>
     Bool.rec false
      (e9 (if i then lor a.lo b.lo else land a.lo b.lo) fun zlo =>
       e9 (if i then lor a.hi b.hi else land a.hi b.hi) fun zhi =>
        C8 j q e (shiftRight e 5) f sz pz k ws i a b m (b3 h) l n (p3 h)
         (if i then lor a.tt b.tt else land a.tt b.tt) pz0 zlo zhi)
      (beq (land pz0 e) e))
    (h8 ls a.tt b.tt (if i then lor a.tt b.tt else land a.tt b.tt))) =
   (j1 j q e false f sz ls pz ws a b a.s0 b.s0 m (g8 l n h) h i).any (fun s=>k s.ls s.pz s.ws):=by
  intro i a b m l n h;unfold C8 i4 i5 j1 g8;simp only [c0,e0,n5,j5,d8,T7,l5,u,t,
   Bool.false_and,Bool.true_and,Bool.not_false,Bool.true_or,Bool.false_or,Bool.and_true]
  cases i <;> simp only [↓reduceIte,false_eq_true]
  . cases h8 ls a.tt b.tt (land a.tt b.tt)
    . simp
    . simp only [↓reduceIte,Bool.not_true,false_eq_true]
      cases beq (land (sub pz (lor (land a.a b.nc) (land b.a a.nc))) e) e
      . simp
      . simp only [↓reduceIte,Bool.not_true,false_eq_true]
        cases k9 (land a.tt b.tt) ws
        . simp
        . simp only [↓reduceIte,Bool.not_true,false_eq_true,any_append,j9,k0,Bool.or_assoc]
          have hd:∀ (b1 c:Bool),(if b1=true then c else false)=(b1&&c):=by intro b1 c;cases b1 <;> simp
          simp only [hd,Bool.and_assoc]
          congr 1;congr 1
          . rw [Bool.and_left_comm]
          . congr 1
            . rw [Bool.and_left_comm]
  . cases h8 ls a.tt b.tt (lor a.tt b.tt)
    . simp
    . simp only [↓reduceIte,Bool.not_true,false_eq_true]
      cases beq (land (sub pz (lor (land a.b b.nc) (land b.b a.nc))) e) e
      . simp
      . simp only [↓reduceIte,Bool.not_true,false_eq_true]
        cases l3 j (lor a.tt b.tt) ws
        . simp
        . simp only [↓reduceIte,Bool.not_true,false_eq_true,any_append,j9,k0,Bool.or_assoc]
          have hd:∀ (b1 c:Bool),(if b1=true then c else false)=(b1&&c):=by intro b1 c;cases b1 <;> simp
          simp only [hd,Bool.and_assoc]
          congr 1;congr 1
          . rw [Bool.and_left_comm]
          . congr 1
            . rw [Bool.and_left_comm]
 intro v;induction v with
 | nil=>intro _ _;rfl
 | cons a rest ih =>
  intro l o
  conv_lhs=>unfold N0
  change Bool.rec (motive:=fun _=>Bool) (N0 j q e (shiftRight e 5) f sz ls pz k ws (p3 rest) (a::l) (lor o a.s0)) true _=_;rw [d8,ih];simp only [i2,e3,any_append]
  congr 1
  clear ih;have y:∀ p n m,
    m2.rec (motive:=fun _=>List J->ℕ->Bool) (fun _ _=>false)
     (fun b suf0 h ih2 n m =>
      Bool.rec (Bool.rec (ih2 (b::n) (lor m b.s0)) true (e9 (lor a.tt b.tt) fun tt =>
        Bool.rec false
         (e9 (sub pz (lor (land a.b b.nc) (land b.b a.nc))) fun pz0 =>
          Bool.rec false
           (e9 (lor a.lo b.lo) fun zlo=>e9 (lor a.hi b.hi) fun zhi =>
            C8 j q e (shiftRight e 5) f sz pz k ws true a b m suf0 l n h tt pz0 zlo zhi)
           (beq (land pz0 e) e))
         (h8 ls a.tt b.tt tt))) true (e9 (land a.tt b.tt) fun tt =>
        Bool.rec false
         (e9 (sub pz (lor (land a.a b.nc) (land b.a a.nc))) fun pz0 =>
          Bool.rec false
           (e9 (land a.lo b.lo) fun zlo=>e9 (land a.hi b.hi) fun zhi =>
            C8 j q e (shiftRight e 5) f sz pz k ws false a b m suf0 l n h tt pz0 zlo zhi)
           (beq (land pz0 e) e))
         (h8 ls a.tt b.tt tt)))
     (p3 p) n m =
    (j3 j q e false f sz ls pz ws a a.s0 l p n m).any (fun s=>k s.ls s.pz s.ws):=by
   intro p;induction p with
   | nil=>intro _ _;rfl
   | cons b h ih2 =>
    intro n m;change Bool.rec (motive:=fun _=>Bool) (Bool.rec (motive:=fun _=>Bool) _ true (e9 (lor a.tt b.tt) _)) true (e9 (land a.tt b.tt) _)=_;rw [d8,d8,ih2];simp only [j3,e3,any_append,List.append_assoc]
    congr 1
    . rw [c0]
      have hF:=r false a b m l n h;simp only [false_eq_true,↓reduceIte,g8,List.append_assoc] at hF;exact hF
    . congr 1
      rw [c0];have hT:=r true a b m l n h;simp only [false_eq_true,↓reduceIte,g8,List.append_assoc] at hT;exact hT
  exact y rest [] o
theorem U8 (k o i j f sz ls pz:ℕ) (e:Bool)
  (m:ℕ->ℕ->List J->Bool) (ws:List J)
  (u:sz<=f) (v:e=ble (succ sz) f) :
  ∀ q l,
   B2 k o i j ls pz e m ws q l=true ->
    (t0 k o i f sz ls pz ws q l (b3 l)).any (fun s=>m s.ls s.pz s.ws)=true:=by
 have p:ble sz f=true:=Nat.ble_eq.mpr u;intro q;induction q with
 | nil=>intro _ h;cases h
 | cons a post ih =>
  intro l h;change Bool.rec (motive:=fun _=>Bool) (B2 k o i j ls pz e m ws post (a::l)) true _=true at h;rw [d8,or_eq_true] at h;simp only [t0,any_append,or_eq_true]
  rcases h with h1 | h2
  . left
    unfold C7;simp only [W2,c0,e0,j5,d8,l5] at h1
    by_cases hw:beq (lor j a.s1) o=true
    . simp only [hw,↓reduceIte,c0,e0] at h1
      by_cases hp:z3 ls a.tt (xor k a.tt)=true
      . simp only [hp,↓reduceIte,c0,e0] at h1
        by_cases hg:beq (land (sub pz a.c) i) i=true
        . simp only [hg,↓reduceIte,c0,e0] at h1
          by_cases hf:q8 k (xor k a.tt) ws=true
          . simp only [hf,↓reduceIte,c0,e0,n5,j5,d8,l5,or_eq_true] at h1
            simp only [hp,hg,hf,Bool.not_true,false_eq_true,↓reduceIte,any_append,
             j9,List.any_cons,any_nil,Bool.or_false,p,Bool.true_and,
             ← v,l5,or_eq_true]
            rcases h1 with hd | hk
            . left
              by_cases hb:beq (lor (lor (c7 false l) (c7 false post)) a.a0) o=true
              . simp only [hb,↓reduceIte] at hd;exact and_eq_true_iff.mpr ⟨hb,hd⟩
              . simp only [hb,↓reduceIte] at hd;cases hd
            . right
              by_cases ha:e=true
              . simp only [ha,↓reduceIte,c0,e0] at hk
                by_cases n:beq (land (sub (sub pz a.c) a.c) i) i=true
                . simp only [n,↓reduceIte,c0,e0] at hk
                  by_cases r:beq (lor (lor (lor (c7 false l) (c7 false post)) a.a0) a.s0) o=true
                  . simp only [r,↓reduceIte] at hk
                    exact and_eq_true_iff.mpr ⟨and_eq_true_iff.mpr ⟨and_eq_true_iff.mpr ⟨ha,n⟩,r⟩,hk⟩
                  . simp only [r,↓reduceIte] at hk;cases hk
                . simp only [n,↓reduceIte] at hk;cases hk
              . simp only [ha,↓reduceIte] at hk;cases hk
          . simp only [hf,↓reduceIte] at h1;cases h1
        . simp only [hg,↓reduceIte] at h1;cases h1
      . simp only [hp,↓reduceIte] at h1;cases h1
    . simp only [hw,↓reduceIte] at h1;cases h1
  . right
    have t:b3 (a::l)=lor (b3 l) a.s0:=by
     change a.s0|||b3 l=b3 l|||a.s0;exact Nat.or_comm _ _
    rw [<- t];exact ih (a::l) h2
noncomputable abbrev F1 (doAnd doOr:J->J->ℕ->ℕ->ℕ->ℕ->List J->List J->e2->ℕ->Bool) (a:J) (pre:List J) (l:e2) (mid:List J) (pm1 pm0:ℕ):Bool :=
 e2.rec (motive:=fun _=>List J->ℕ->ℕ->Bool) (fun _ _ _=>false)
  (fun b suf1 suf0 post ih mid pm1 pm0 =>
   Bool.rec (Bool.rec (ih (b::mid) (lor pm1 b.s1) (lor pm0 b.s0)) true (e9 (lor a.tt b.tt) fun tt=>doOr a b pm1 suf1 pm0 suf0 pre mid post tt)) true (e9 (land a.tt b.tt) fun tt=>doAnd a b pm1 suf1 pm0 suf0 pre mid post tt)) l mid pm1 pm0
noncomputable abbrev K4 (ls:ℕ) (doAnd doOr:J->J->ℕ->ℕ->ℕ->ℕ->List J->List J->e2->ℕ->Bool) (a:J) (pre:List J) (l:e2) (mid:List J) (pm1 pm0:ℕ):Bool :=
 e2.rec (motive:=fun _=>List J->ℕ->ℕ->Bool) (fun _ _ _=>false)
  (fun b suf1 suf0 post ih mid pm1 pm0 =>
   Bool.rec (ih (b::mid) (lor pm1 b.s1) (lor pm0 b.s0)) true (Bool.rec
    (e9 (lor a.tt b.tt) fun tt=>Bool.rec (doOr a b pm1 suf1 pm0 suf0 pre mid post tt) false (ble tt ls))
    (Bool.rec (e9 (lor a.tt b.tt) fun tt=>doOr a b pm1 suf1 pm0 suf0 pre mid post tt) true (e9 (land a.tt b.tt) fun tt=>doAnd a b pm1 suf1 pm0 suf0 pre mid post tt))
    (beq b.tt ls))) l mid pm1 pm0
noncomputable abbrev K3 (ls:ℕ) (doAnd doOr:J->J->ℕ->ℕ->ℕ->ℕ->List J->List J->e2->ℕ->Bool) (a:J) (pre:List J) (l:e2) (mid:List J) (pm1 pm0:ℕ):Bool :=
 e2.rec (motive:=fun _=>List J->ℕ->ℕ->Bool) (fun _ _ _=>false)
  (fun b suf1 suf0 post ih mid pm1 pm0 =>
   Bool.rec (Bool.rec (ih (b::mid) (lor pm1 b.s1) (lor pm0 b.s0)) true (e9 (lor a.tt b.tt) fun tt=>doOr a b pm1 suf1 pm0 suf0 pre mid post tt)) true (Bool.rec
    (Bool.rec (e9 (land a.tt b.tt) fun tt=>Bool.rec (doAnd a b pm1 suf1 pm0 suf0 pre mid post tt) false (ble tt ls)) false (ble b.tt ls))
    (e9 (land a.tt b.tt) fun tt=>doAnd a b pm1 suf1 pm0 suf0 pre mid post tt) (beq b.tt ls))) l mid pm1 pm0
noncomputable abbrev I4 (ls:ℕ) (doOr:J->J->ℕ->ℕ->ℕ->ℕ->List J->List J->e2->ℕ->Bool) (a:J) (pre:List J) (l:e2) (mid:List J) (pm1 pm0:ℕ):Bool :=
 e2.rec (motive:=fun _=>List J->ℕ->ℕ->Bool) (fun _ _ _=>false)
  (fun b suf1 suf0 post ih mid pm1 pm0 =>
   Bool.rec (ih (b::mid) (lor pm1 b.s1) (lor pm0 b.s0)) true (e9 (lor a.tt b.tt) fun tt=>Bool.rec (doOr a b pm1 suf1 pm0 suf0 pre mid post tt) false (ble tt ls))) l mid pm1 pm0
noncomputable abbrev I3 (ls:ℕ) (doAnd doOr:J->J->ℕ->ℕ->ℕ->ℕ->List J->List J->e2->ℕ->Bool) (a:J) (pre:List J) (l:e2) (mid:List J) (pm1 pm0:ℕ):Bool :=
 e2.rec (motive:=fun _=>List J->ℕ->ℕ->Bool) (fun _ _ _=>false)
  (fun b suf1 suf0 post ih mid pm1 pm0 =>
   Bool.rec (Bool.rec (ih (b::mid) (lor pm1 b.s1) (lor pm0 b.s0)) true (e9 (lor a.tt b.tt) fun tt=>doOr a b pm1 suf1 pm0 suf0 pre mid post tt)) true (Bool.rec (e9 (land a.tt b.tt) fun tt=>Bool.rec (doAnd a b pm1 suf1 pm0 suf0 pre mid post tt) false (ble tt ls)) false (ble b.tt ls))) l mid pm1 pm0
noncomputable abbrev O1 (doAnd doOr:J->J->ℕ->ℕ->ℕ->ℕ->List J->List J->e2->ℕ->Bool) (l:e2) (pre:List J) (pre1 pre0:ℕ):Bool :=
 e2.rec (motive:=fun _=>List J->ℕ->ℕ->Bool) (fun _ _ _=>false)
  (fun a _ _ rest ih pre pre1 pre0=>Bool.rec (ih (a::pre) (lor pre1 a.s1) (lor pre0 a.s0)) true (F1 doAnd doOr a pre rest [] pre1 pre0)) l pre pre1 pre0
noncomputable abbrev O2 (ls:ℕ) (doAnd doOr:J->J->ℕ->ℕ->ℕ->ℕ->List J->List J->e2->ℕ->Bool) (l:e2) (pre:List J) (pre1 pre0:ℕ):Bool :=
 e2.rec (motive:=fun _=>List J->ℕ->ℕ->Bool) (fun _ _ _=>false)
  (fun a _ _ rest ih pre pre1 pre0 =>
   Bool.rec (ih (a::pre) (lor pre1 a.s1) (lor pre0 a.s0)) true (Bool.rec
    (Bool.rec (K3 ls doAnd doOr a pre rest [] pre1 pre0) (K4 ls doAnd doOr a pre rest [] pre1 pre0) (ble a.tt ls))
    (F1 doAnd doOr a pre rest [] pre1 pre0) (beq a.tt ls))) l pre pre1 pre0
noncomputable abbrev O3 (ls:ℕ) (doAnd doOr:J->J->ℕ->ℕ->ℕ->ℕ->List J->List J->e2->ℕ->Bool) (l:e2) (pre:List J) (pre1 pre0:ℕ):Bool :=
 e2.rec (motive:=fun _=>List J->ℕ->ℕ->Bool) (fun _ _ _=>false)
  (fun a2 _ _ rest2 ih pre pre1 pre0 =>
   Bool.rec (ih (a2::pre) (lor pre1 a2.s1) (lor pre0 a2.s0)) true (Bool.rec (I3 ls doAnd doOr a2 pre rest2 [] pre1 pre0) (I4 ls doOr a2 pre rest2 [] pre1 pre0) (ble a2.tt ls))) l pre pre1 pre0
theorem U7 (v a1 n k sz ls pz:ℕ) (t:ℕ->ℕ->List J->Bool) (ws:List J)
  (q u:J->J->ℕ->ℕ->ℕ->ℕ->List J->List J->e2->ℕ->Bool)
  (aa:∀ a b e f post,
   ws=e.reverse++a::(f.reverse++b::post) ->
   h8 ls a.tt b.tt (land a.tt b.tt)=true ->
   q a b (lor (b5 e) (b5 f)) (b5 post) (lor (b3 e) (b3 f)) (b3 post) e f (e4 post) (land a.tt b.tt)=true ->
   (j1 v a1 n true k sz ls pz ws a b a.s1 b.s1 (lor (b5 e) (b5 f)) (g8 e f post) post false).any (fun s=>t s.ls s.pz s.ws)=true)
  (ai:∀ a b e f post,
   ws=e.reverse++a::(f.reverse++b::post) ->
   h8 ls a.tt b.tt (lor a.tt b.tt)=true ->
   u a b (lor (b5 e) (b5 f)) (b5 post) (lor (b3 e) (b3 f)) (b3 post) e f (e4 post) (lor a.tt b.tt)=true ->
   (j1 v a1 n true k sz ls pz ws a b a.s1 b.s1 (lor (b5 e) (b5 f)) (g8 e f post) post true).any (fun s=>t s.ls s.pz s.ws)=true) :
  y7 ls q u (e4 ws)=true ->
   (i2 v a1 n true k sz ls pz ws ws [] 0).any (fun s=>t s.ls s.pz s.ws)=true:=by
 have l:∀ (x:J) (xs:List J),lor (b5 xs) x.s1=b5 (x::xs):=fun x xs=>by
  change b5 xs|||x.s1=x.s1|||b5 xs;exact Nat.or_comm _ _
 have r:∀ (x:J) (xs:List J),lor (b3 xs) x.s0=b3 (x::xs):=fun x xs=>by
  change b3 xs|||x.s0=x.s0|||b3 xs;exact Nat.or_comm _ _
 have j:∀ (e f:List J) (b:J),lor (lor (b5 e) (b5 f)) b.s1=lor (b5 e) (b5 (b::f)):=fun e f b=>by
  change (b5 e|||b5 f)|||b.s1=b5 e|||(b.s1|||b5 f);rw [Nat.or_assoc,Nat.or_comm (b5 f) b.s1]
 have o:∀ (e f:List J) (b:J),lor (lor (b3 e) (b3 f)) b.s0=lor (b3 e) (b3 (b::f)):=fun e f b=>by
  change (b3 e|||b3 f)|||b.s0=b3 e|||(b.s0|||b3 f);rw [Nat.or_assoc,Nat.or_comm (b3 f) b.s0]
 have i:∀ x y:ℕ,ble x y=false->y < x:=by
  intro x y h;by_contra hle;have:=Nat.ble_eq.mpr (Nat.le_of_not_lt hle);rw [this] at h;cases h
 unfold y7;dsimp only;have ab:∀ a e m f,
   ws=e.reverse++a::(f.reverse++m) ->
   (ls=0\/a.tt=ls) ->
   F1 q u a e (e4 m) f (lor (b5 e) (b5 f)) (lor (b3 e) (b3 f))=true ->
   (j3 v a1 n true k sz ls pz ws a a.s1 e m f (lor (b5 e) (b5 f))).any (fun s=>t s.ls s.pz s.ws)=true:=by
  intro a e m;induction m with
  | nil=>intro _ _ _ h;cases h
  | cons b post ih =>
   intro f p an h;change Bool.rec (motive:=fun _=>Bool) (Bool.rec (motive:=fun _=>Bool) _ true (e9 (lor a.tt b.tt) fun tt=>u a b (lor (b5 e) (b5 f)) (b5 post) (lor (b3 e) (b3 f)) (b3 post) e f (e4 post) tt)) true (e9 (land a.tt b.tt) fun tt=>q a b (lor (b5 e) (b5 f)) (b5 post) (lor (b3 e) (b3 f)) (b3 post) e f (e4 post) tt)=true at h;rw [d8,d8,c0,c0,or_eq_true,or_eq_true] at h;simp only [j3,e3,e0,any_append,or_eq_true]
   rcases h with h1 | h2 | h3
   . left;left;exact aa a b e f post p (m8 _ _ _ _ |>.mpr (by tauto)) h1
   . left;right;exact ai a b e f post p (m8 _ _ _ _ |>.mpr (by tauto)) h2
   . right;rw [j,o] at h3;rw [j]
     exact ih (b::f) (by simpa [List.reverse_cons,List.append_assoc] using p) an h3
 have au:∀ a e m f,
   ws=e.reverse++a::(f.reverse++m) ->
   K4 ls q u a e (e4 m) f (lor (b5 e) (b5 f)) (lor (b3 e) (b3 f))=true ->
   (j3 v a1 n true k sz ls pz ws a a.s1 e m f (lor (b5 e) (b5 f))).any (fun s=>t s.ls s.pz s.ws)=true:=by
  intro a e m;induction m with
  | nil=>intro _ _ h;cases h
  | cons b post ih =>
   intro f p h;change Bool.rec (motive:=fun _=>Bool) _ true _=true at h;rw [d8,or_eq_true] at h;simp only [j3,e3,e0,any_append,or_eq_true]
   rcases h with h1 | h2
   . simp only [d8,c0,e0,n5] at h1
     by_cases af:beq b.tt ls=true
     . simp only [af,↓reduceIte,c0,or_eq_true] at h1
       have ap:b.tt=ls:=Nat.beq_eq.mp af
       rcases h1 with ar | aq
       . left;left;exact aa a b e f post p (m8 _ _ _ _ |>.mpr (Or.inr (Or.inr (Or.inl ap)))) ar
       . left;right;exact ai a b e f post p (m8 _ _ _ _ |>.mpr (Or.inr (Or.inr (Or.inl ap)))) aq
     . simp only [af,false_eq_true,↓reduceIte,c0,e0] at h1
       cases hble:ble (lor a.tt b.tt) ls
       . simp only [hble,false_eq_true,↓reduceIte,c0,e0] at h1
         left;right;exact ai a b e f post p (m8 _ _ _ _ |>.mpr (Or.inr (Or.inr (Or.inr (i _ _ hble))))) h1
       . simp only [hble,↓reduceIte] at h1;cases h1
   . right;rw [j,o] at h2;rw [j]
     exact ih (b::f) (by simpa [List.reverse_cons,List.append_assoc] using p) h2
 have av:∀ a e m f,
   ws=e.reverse++a::(f.reverse++m) ->
   ls < a.tt ->
   K3 ls q u a e (e4 m) f (lor (b5 e) (b5 f)) (lor (b3 e) (b3 f))=true ->
   (j3 v a1 n true k sz ls pz ws a a.s1 e m f (lor (b5 e) (b5 f))).any (fun s=>t s.ls s.pz s.ws)=true:=by
  intro a e m;induction m with
  | nil=>intro _ _ _ h;cases h
  | cons b post ih =>
   intro f p aj h;change Bool.rec (motive:=fun _=>Bool) (Bool.rec (motive:=fun _=>Bool) _ true _) true _=true at h;rw [d8,d8,or_eq_true,or_eq_true] at h;simp only [j3,e3,e0,any_append,or_eq_true]
   rcases h with h1 | h2 | h3
   . left;left
     simp only [d8,c0,e0,n5] at h1
     by_cases af:beq b.tt ls=true
     . simp only [af,↓reduceIte,c0] at h1
       exact aa a b e f post p (m8 _ _ _ _ |>.mpr (Or.inr (Or.inr (Or.inl (Nat.beq_eq.mp af))))) h1
     . simp only [af,false_eq_true,↓reduceIte,c0,e0] at h1
       cases hb1:ble b.tt ls
       . simp only [hb1,false_eq_true,↓reduceIte] at h1
         cases hb2:ble (land a.tt b.tt) ls
         . simp only [hb2,false_eq_true,↓reduceIte] at h1
           exact aa a b e f post p (m8 _ _ _ _ |>.mpr (Or.inr (Or.inr (Or.inr (i _ _ hb2))))) h1
         . simp only [hb2,↓reduceIte] at h1;cases h1
       . simp only [hb1,↓reduceIte] at h1;cases h1
   . left;right
     rw [c0] at h2;have z:ls < lor a.tt b.tt:=lt_of_lt_of_le aj (U3 a.tt b.tt);exact ai a b e f post p (m8 _ _ _ _ |>.mpr (Or.inr (Or.inr (Or.inr z)))) h2
   . right;rw [j,o] at h3;rw [j]
     exact ih (b::f) (by simpa [List.reverse_cons,List.append_assoc] using p) aj h3
 have al:∀ a e m f,
   ws=e.reverse++a::(f.reverse++m) ->
   I4 ls u a e (e4 m) f (lor (b5 e) (b5 f)) (lor (b3 e) (b3 f))=true ->
   (j3 v a1 n true k sz ls pz ws a a.s1 e m f (lor (b5 e) (b5 f))).any (fun s=>t s.ls s.pz s.ws)=true:=by
  intro a e m;induction m with
  | nil=>intro _ _ h;cases h
  | cons b post ih =>
   intro f p h;change Bool.rec (motive:=fun _=>Bool) _ true _=true at h;rw [d8,or_eq_true] at h;simp only [j3,e3,e0,any_append,or_eq_true]
   rcases h with h1 | h2
   . simp only [d8,c0,e0,n5] at h1
     cases hble:ble (lor a.tt b.tt) ls
     . simp only [hble,false_eq_true,↓reduceIte,c0,e0] at h1
       left;right;exact ai a b e f post p (m8 _ _ _ _ |>.mpr (Or.inr (Or.inr (Or.inr (i _ _ hble))))) h1
     . simp only [hble,↓reduceIte] at h1;cases h1
   . right;rw [j,o] at h2;rw [j]
     exact ih (b::f) (by simpa [List.reverse_cons,List.append_assoc] using p) h2
 have am:∀ a e m f,
   ws=e.reverse++a::(f.reverse++m) ->
   ls < a.tt ->
   I3 ls q u a e (e4 m) f (lor (b5 e) (b5 f)) (lor (b3 e) (b3 f))=true ->
   (j3 v a1 n true k sz ls pz ws a a.s1 e m f (lor (b5 e) (b5 f))).any (fun s=>t s.ls s.pz s.ws)=true:=by
  intro a e m;induction m with
  | nil=>intro _ _ _ h;cases h
  | cons b post ih =>
   intro f p aj h;change Bool.rec (motive:=fun _=>Bool) (Bool.rec (motive:=fun _=>Bool) _ true _) true _=true at h;rw [d8,d8,or_eq_true,or_eq_true] at h;simp only [j3,e3,e0,any_append,or_eq_true]
   rcases h with h1 | h2 | h3
   . left;left
     simp only [d8,c0,e0,n5] at h1
     cases hb1:ble b.tt ls
     . simp only [hb1,false_eq_true,↓reduceIte,c0,e0] at h1
       cases hb2:ble (land a.tt b.tt) ls
       . simp only [hb2,false_eq_true,↓reduceIte] at h1
         exact aa a b e f post p (m8 _ _ _ _ |>.mpr (Or.inr (Or.inr (Or.inr (i _ _ hb2))))) h1
       . simp only [hb2,↓reduceIte] at h1;cases h1
     . simp only [hb1,↓reduceIte] at h1;cases h1
   . left;right
     rw [c0] at h2;have z:ls < lor a.tt b.tt:=lt_of_lt_of_le aj (U3 a.tt b.tt);exact ai a b e f post p (m8 _ _ _ _ |>.mpr (Or.inr (Or.inr (Or.inr z)))) h2
   . right;rw [j,o] at h3;rw [j]
     exact ih (b::f) (by simpa [List.reverse_cons,List.append_assoc] using p) aj h3
 have ac:∀ m e,
   ws=e.reverse++m ->
   ls=0 ->
   O1 q u (e4 m) e (b5 e) (b3 e)=true ->
   (i2 v a1 n true k sz ls pz ws m e (b5 e)).any (fun s=>t s.ls s.pz s.ws)=true:=by
  intro m;induction m with
  | nil=>intro _ _ _ h;cases h
  | cons a rest ih =>
   intro e p an h;change Bool.rec (motive:=fun _=>Bool) _ true _=true at h;rw [d8,or_eq_true] at h;simp only [i2,e3,e0,any_append,or_eq_true]
   rcases h with h1 | h2
   . left
     have ae:b5 e=lor (b5 e) (b5 []):=by change b5 e=b5 e|||0;simp
     have ak:b3 e=lor (b3 e) (b3 []):=by change b3 e=b3 e|||0;simp
     rw [ae,ak] at h1;rw [ae];exact ab a e rest [] (by simpa using p) (Or.inl an) h1
   . right;rw [l,r] at h2;rw [l]
     exact ih (a::e) (by simpa [List.reverse_cons,List.append_assoc] using p) an h2
 have ad:∀ m e,
   ws=e.reverse++m ->
   O2 ls q u (e4 m) e (b5 e) (b3 e)=true ->
   (i2 v a1 n true k sz ls pz ws m e (b5 e)).any (fun s=>t s.ls s.pz s.ws)=true:=by
  intro m;induction m with
  | nil=>intro _ _ h;cases h
  | cons a rest ih =>
   intro e p h;change Bool.rec (motive:=fun _=>Bool) _ true _=true at h;rw [d8,or_eq_true] at h;simp only [i2,e3,e0,any_append,or_eq_true]
   rcases h with h1 | h2
   . left
     have ae:b5 e=lor (b5 e) (b5 []):=by change b5 e=b5 e|||0;simp
     have ak:b3 e=lor (b3 e) (b3 []):=by change b3 e=b3 e|||0;simp
     rw [ae,ak] at h1;rw [ae];rw [e0] at h1
     by_cases ag:beq a.tt ls=true
     . simp only [ag,↓reduceIte] at h1
       exact ab a e rest [] (by simpa using p) (Or.inr (Nat.beq_eq.mp ag)) h1
     . simp only [ag,false_eq_true,↓reduceIte] at h1
       rw [e0] at h1
       cases hble:ble a.tt ls
       . simp only [hble,false_eq_true,↓reduceIte] at h1
         exact av a e rest [] (by simpa using p) (i _ _ hble) h1
       . simp only [hble,↓reduceIte] at h1
         exact au a e rest [] (by simpa using p) h1
   . right;rw [l,r] at h2;rw [l]
     exact ih (a::e) (by simpa [List.reverse_cons,List.append_assoc] using p) h2
 have ah:∀ m e,
   ws=e.reverse++m ->
   O3 ls q u (e4 m) e (b5 e) (b3 e)=true ->
   (i2 v a1 n true k sz ls pz ws m e (b5 e)).any (fun s=>t s.ls s.pz s.ws)=true:=by
  intro m;induction m with
  | nil=>intro _ _ h;cases h
  | cons a2 rest2 ih =>
   intro e p h;change Bool.rec (motive:=fun _=>Bool) _ true _=true at h;rw [d8,or_eq_true] at h;simp only [i2,e3,e0,any_append,or_eq_true]
   rcases h with h1 | h2
   . left
     have ae:b5 e=lor (b5 e) (b5 []):=by change b5 e=b5 e|||0;simp
     have ak:b3 e=lor (b3 e) (b3 []):=by change b3 e=b3 e|||0;simp
     rw [ae,ak] at h1;rw [ae];rw [e0] at h1
     cases hble:ble a2.tt ls
     . simp only [hble,false_eq_true,↓reduceIte] at h1
       exact am a2 e rest2 [] (by simpa using p) (i _ _ hble) h1
     . simp only [hble,↓reduceIte] at h1
       exact al a2 e rest2 [] (by simpa using p) h1
   . right;rw [l,r] at h2;rw [l]
     exact ih (a2::e) (by simpa [List.reverse_cons,List.append_assoc] using p) h2
 intro h;rw [e0] at h
 by_cases h0:beq ls 0=true
 . simp only [h0,↓reduceIte] at h
   exact ac ws [] rfl (Nat.beq_eq.mp h0) h
 . simp only [h0,false_eq_true,↓reduceIte] at h
   cases ws with
   | nil=>cases h
   | cons a rest =>
    change Bool.rec (motive:=fun _=>Bool) _ _ (beq a.tt ls)=true at h;rw [e0] at h
    by_cases ag:beq a.tt ls=true
    . simp only [ag,↓reduceIte] at h;rw [d8,or_eq_true] at h
      simp only [i2,e3,e0,any_append,or_eq_true]
      rcases h with h1 | h2
      . left
        exact ab a [] rest [] rfl (Or.inr (Nat.beq_eq.mp ag)) h1
      . right
        have aw:b5 [a]=a.s1:=by change a.s1|||0=a.s1;simp
        have ax:b3 [a]=a.s0:=by change a.s0|||0=a.s0;simp
        have ao:lor 0 a.s1=b5 [a]:=by change 0|||a.s1=a.s1|||0;simp
        rw [<- aw,<- ax] at h2;rw [ao];exact ah rest [a] rfl h2
    . simp only [ag,false_eq_true,↓reduceIte] at h
      exact ad (a::rest) [] rfl h
theorem T2 (aa ac p k sz ls pz:ℕ) (z:ℕ->ℕ->List J->Bool) (ws:List J)
  (b1:(ws.map J.tt).Nodup)
  (t a1:J->J->ℕ->ℕ->ℕ->ℕ->List J->List J->e2->ℕ->Bool)
  (ag:∀ a b e f post,
   ws=e.reverse++a::(f.reverse++b::post) ->
   (j1 aa ac p true k sz ls pz ws a b a.s1 b.s1 (lor (b5 e) (b5 f)) (g8 e f post) post false).any (fun s=>z s.ls s.pz s.ws)=true ->
   h8 ls a.tt b.tt (land a.tt b.tt)=true /\
   t a b (lor (b5 e) (b5 f)) (b5 post) (lor (b3 e) (b3 f)) (b3 post) e f (e4 post) (land a.tt b.tt)=true)
  (av:∀ a b e f post,
   ws=e.reverse++a::(f.reverse++b::post) ->
   (j1 aa ac p true k sz ls pz ws a b a.s1 b.s1 (lor (b5 e) (b5 f)) (g8 e f post) post true).any (fun s=>z s.ls s.pz s.ws)=true ->
   h8 ls a.tt b.tt (lor a.tt b.tt)=true /\
   a1 a b (lor (b5 e) (b5 f)) (b5 post) (lor (b3 e) (b3 f)) (b3 post) e f (e4 post) (lor a.tt b.tt)=true) :
  (i2 aa ac p true k sz ls pz ws ws [] 0).any (fun s=>z s.ls s.pz s.ws)=true ->
   y7 ls t a1 (e4 ws)=true:=by
 have l:∀ (x:J) (xs:List J),lor (b5 xs) x.s1=b5 (x::xs):=fun x xs=>by
  change b5 xs|||x.s1=x.s1|||b5 xs;exact Nat.or_comm _ _
 have v:∀ (x:J) (xs:List J),lor (b3 xs) x.s0=b3 (x::xs):=fun x xs=>by
  change b3 xs|||x.s0=x.s0|||b3 xs;exact Nat.or_comm _ _
 have j:∀ (e f:List J) (b:J),lor (lor (b5 e) (b5 f)) b.s1=lor (b5 e) (b5 (b::f)):=fun e f b=>by
  change (b5 e|||b5 f)|||b.s1=b5 e|||(b.s1|||b5 f);rw [Nat.or_assoc,Nat.or_comm (b5 f) b.s1]
 have q:∀ (e f:List J) (b:J),lor (lor (b3 e) (b3 f)) b.s0=lor (b3 e) (b3 (b::f)):=fun e f b=>by
  change (b3 e|||b3 f)|||b.s0=b3 e|||(b.s0|||b3 f);rw [Nat.or_assoc,Nat.or_comm (b3 f) b.s0]
 have i:∀ x y:ℕ,y < x->ble x y=false:=by
  intro x y h;cases hb:ble x y
  . rfl
  . have:=Nat.ble_eq.mp hb;omega
 unfold y7;dsimp only;have ah:∀ a e m f,
   ws=e.reverse++a::(f.reverse++m) ->
   (j3 aa ac p true k sz ls pz ws a a.s1 e m f (lor (b5 e) (b5 f))).any (fun s=>z s.ls s.pz s.ws)=true ->
   F1 t a1 a e (e4 m) f (lor (b5 e) (b5 f)) (lor (b3 e) (b3 f))=true:=by
  intro a e m;induction m with
  | nil=>intro _ _ h;cases h
  | cons b post ih =>
   intro f u h;simp only [j3,e3,e0,any_append,or_eq_true] at h;change Bool.rec (motive:=fun _=>Bool) (Bool.rec (motive:=fun _=>Bool) _ true (e9 (lor a.tt b.tt) fun tt=>a1 a b (lor (b5 e) (b5 f)) (b5 post) (lor (b3 e) (b3 f)) (b3 post) e f (e4 post) tt)) true (e9 (land a.tt b.tt) fun tt=>t a b (lor (b5 e) (b5 f)) (b5 post) (lor (b3 e) (b3 f)) (b3 post) e f (e4 post) tt)=true;rw [d8,d8,c0,c0,or_eq_true,or_eq_true]
   rcases h with (h1 | h2) | h3
   . left;exact (ag a b e f post u h1).2
   . right;left;simpa only [c0] using (av a b e f post u h2).2
   . right;right;rw [j] at h3;rw [j,q]
     exact ih (b::f) (by simpa [List.reverse_cons,List.append_assoc] using u) h3
 have ba:∀ a e m f,
   ws=e.reverse++a::(f.reverse++m) ->
   ls≠0->a.tt≠ls->a.tt<=ls ->
   (j3 aa ac p true k sz ls pz ws a a.s1 e m f (lor (b5 e) (b5 f))).any (fun s=>z s.ls s.pz s.ws)=true ->
   K4 ls t a1 a e (e4 m) f (lor (b5 e) (b5 f)) (lor (b3 e) (b3 f))=true:=by
  intro a e m;induction m with
  | nil=>intro _ _ _ _ _ h;cases h
  | cons b post ih =>
   intro f u n r af h;simp only [j3,e3,e0,any_append,or_eq_true] at h;change Bool.rec (motive:=fun _=>Bool) _ true _=true;rw [d8,or_eq_true]
   rcases h with (h1 | h2) | h3
   . left
     simp only [d8,c0,e0,n5];have ⟨o,ad⟩:=ag a b e f post u h1;have hpor':=(m8 _ _ _ _).mp o;have ak:land a.tt b.tt<=ls:=le_trans (T9 a.tt b.tt) af;have b2:b.tt=ls:=by rcases hpor' with h | h | h | h <;> first | exact absurd h n | exact absurd h r | exact h | omega
     simp only [Nat.beq_eq.mpr b2,↓reduceIte,false_eq_true,or_eq_true,c0,ad,true_or,or_true]
   . left
     simp only [d8,c0,e0,n5];have ⟨o,ad⟩:=av a b e f post u h2
     by_cases ap:beq b.tt ls=true
     . simp only [ap,↓reduceIte,false_eq_true,or_eq_true,c0,ad,true_or,or_true]
     . have ab:b.tt≠ls:=fun he=>ap (Nat.beq_eq.mpr he)
       have hpor':=(m8 _ _ _ _).mp o;have aj:ls < lor a.tt b.tt:=by rcases hpor' with h | h | h | h <;> first | exact absurd h n | exact absurd h r | exact absurd h ab | exact h
       simp only [ap,i _ _ aj,↓reduceIte,false_eq_true,or_eq_true,c0,e0,ad,true_or,or_true]
   . right;rw [j] at h3;rw [j,q]
     exact ih (b::f) (by simpa [List.reverse_cons,List.append_assoc] using u) n r af h3
 have bb:∀ a e m f,
   ws=e.reverse++a::(f.reverse++m) ->
   ls≠0->a.tt≠ls ->
   (j3 aa ac p true k sz ls pz ws a a.s1 e m f (lor (b5 e) (b5 f))).any (fun s=>z s.ls s.pz s.ws)=true ->
   K3 ls t a1 a e (e4 m) f (lor (b5 e) (b5 f)) (lor (b3 e) (b3 f))=true:=by
  intro a e m;induction m with
  | nil=>intro _ _ _ _ h;cases h
  | cons b post ih =>
   intro f u n r h;simp only [j3,e3,e0,any_append,or_eq_true] at h;change Bool.rec (motive:=fun _=>Bool) (Bool.rec (motive:=fun _=>Bool) _ true _) true _=true;rw [d8,d8,or_eq_true,or_eq_true]
   rcases h with (h1 | h2) | h3
   . left
     simp only [d8,c0,e0,n5];have ⟨o,ad⟩:=ag a b e f post u h1
     by_cases ap:beq b.tt ls=true
     . simp only [ap,↓reduceIte,false_eq_true,or_eq_true,c0,ad,true_or,or_true]
     . have ab:b.tt≠ls:=fun he=>ap (Nat.beq_eq.mpr he)
       have hpor':=(m8 _ _ _ _).mp o;have aj:ls < land a.tt b.tt:=by rcases hpor' with h | h | h | h <;> first | exact absurd h n | exact absurd h r | exact absurd h ab | exact h
       have ar:ls < b.tt:=lt_of_lt_of_le aj (Ce a.tt b.tt);simp only [ap,i _ _ ar,i _ _ aj,↓reduceIte,false_eq_true,or_eq_true,c0,e0,ad,true_or,or_true]
   . right;left;simpa only [c0] using (av a b e f post u h2).2
   . right;right;rw [j] at h3;rw [j,q]
     exact ih (b::f) (by simpa [List.reverse_cons,List.append_assoc] using u) n r h3
 have ay:∀ a e m f,
   ws=e.reverse++a::(f.reverse++m) ->
   ls≠0->a.tt≠ls->a.tt<=ls->(∀ b ∈ m,b.tt≠ls) ->
   (j3 aa ac p true k sz ls pz ws a a.s1 e m f (lor (b5 e) (b5 f))).any (fun s=>z s.ls s.pz s.ws)=true ->
   I4 ls a1 a e (e4 m) f (lor (b5 e) (b5 f)) (lor (b3 e) (b3 f))=true:=by
  intro a e m;induction m with
  | nil=>intro _ _ _ _ _ _ h;cases h
  | cons b post ih =>
   intro f u n r af am h;have ab:b.tt≠ls:=am b (by simp)
   simp only [j3,e3,e0,any_append,or_eq_true] at h;change Bool.rec (motive:=fun _=>Bool) _ true _=true;rw [d8,or_eq_true]
   rcases h with (h1 | h2) | h3
   . exfalso
     have hpor':=(m8 _ _ _ _).mp (ag a b e f post u h1).1;have ak:land a.tt b.tt<=ls:=le_trans (T9 a.tt b.tt) af
     rcases hpor' with h | h | h | h <;> first | exact n h | exact r h | exact ab h | omega
   . left
     simp only [d8,c0,e0,n5];have ⟨o,ad⟩:=av a b e f post u h2;have hpor':=(m8 _ _ _ _).mp o;have aj:ls < lor a.tt b.tt:=by rcases hpor' with h | h | h | h <;> first | exact absurd h n | exact absurd h r | exact absurd h ab | exact h
     simp only [i _ _ aj,↓reduceIte,false_eq_true,or_eq_true,c0,e0,ad,true_or,or_true]
   . right;rw [j] at h3;rw [j,q]
     exact ih (b::f) (by simpa [List.reverse_cons,List.append_assoc] using u) n r af (fun x hx=>am x (by simp [hx])) h3
 have az:∀ a e m f,
   ws=e.reverse++a::(f.reverse++m) ->
   ls≠0->a.tt≠ls->(∀ b ∈ m,b.tt≠ls) ->
   (j3 aa ac p true k sz ls pz ws a a.s1 e m f (lor (b5 e) (b5 f))).any (fun s=>z s.ls s.pz s.ws)=true ->
   I3 ls t a1 a e (e4 m) f (lor (b5 e) (b5 f)) (lor (b3 e) (b3 f))=true:=by
  intro a e m;induction m with
  | nil=>intro _ _ _ _ _ h;cases h
  | cons b post ih =>
   intro f u n r am h;have ab:b.tt≠ls:=am b (by simp)
   simp only [j3,e3,e0,any_append,or_eq_true] at h;change Bool.rec (motive:=fun _=>Bool) (Bool.rec (motive:=fun _=>Bool) _ true _) true _=true;rw [d8,d8,or_eq_true,or_eq_true]
   rcases h with (h1 | h2) | h3
   . left
     simp only [d8,c0,e0,n5];have ⟨o,ad⟩:=ag a b e f post u h1;have hpor':=(m8 _ _ _ _).mp o;have aj:ls < land a.tt b.tt:=by rcases hpor' with h | h | h | h <;> first | exact absurd h n | exact absurd h r | exact absurd h ab | exact h
     have ar:ls < b.tt:=lt_of_lt_of_le aj (Ce a.tt b.tt);simp only [i _ _ ar,i _ _ aj,↓reduceIte,false_eq_true,or_eq_true,c0,e0,ad,true_or,or_true]
   . right;left;simpa only [c0] using (av a b e f post u h2).2
   . right;right;rw [j] at h3;rw [j,q]
     exact ih (b::f) (by simpa [List.reverse_cons,List.append_assoc] using u) n r (fun x hx=>am x (by simp [hx])) h3
 have ai:∀ m e,
   ws=e.reverse++m ->
   (i2 aa ac p true k sz ls pz ws m e (b5 e)).any (fun s=>z s.ls s.pz s.ws)=true ->
   O1 t a1 (e4 m) e (b5 e) (b3 e)=true:=by
  intro m;induction m with
  | nil=>intro _ _ h;cases h
  | cons a rest ih =>
   intro e u h;simp only [i2,e3,e0,any_append,or_eq_true] at h;change Bool.rec (motive:=fun _=>Bool) _ true _=true;rw [d8,or_eq_true]
   rcases h with h1 | h2
   . left
     have an:b5 e=lor (b5 e) (b5 []):=by change b5 e=b5 e|||0;simp
     have aw:b3 e=lor (b3 e) (b3 []):=by change b3 e=b3 e|||0;simp
     rw [an] at h1;rw [an,aw];exact ah a e rest [] (by simpa using u) h1
   . right;rw [l] at h2;rw [l,v]
     exact ih (a::e) (by simpa [List.reverse_cons,List.append_assoc] using u) h2
 have al:∀ m e,
   ws=e.reverse++m ->
   ls≠0 ->
   (i2 aa ac p true k sz ls pz ws m e (b5 e)).any (fun s=>z s.ls s.pz s.ws)=true ->
   O2 ls t a1 (e4 m) e (b5 e) (b3 e)=true:=by
  intro m;induction m with
  | nil=>intro _ _ _ h;cases h
  | cons a rest ih =>
   intro e u n h;simp only [i2,e3,e0,any_append,or_eq_true] at h;change Bool.rec (motive:=fun _=>Bool) _ true _=true;rw [d8,or_eq_true]
   rcases h with h1 | h2
   . left
     have an:b5 e=lor (b5 e) (b5 []):=by change b5 e=b5 e|||0;simp
     have aw:b3 e=lor (b3 e) (b3 []):=by change b3 e=b3 e|||0;simp
     rw [an] at h1;rw [an,aw];rw [e0]
     by_cases aq:beq a.tt ls=true
     . simp only [aq,↓reduceIte]
       exact ah a e rest [] (by simpa using u) h1
     . simp only [aq,false_eq_true,↓reduceIte]
       have r:a.tt≠ls:=fun he=>aq (Nat.beq_eq.mpr he)
       cases hble:ble a.tt ls
       . simp only [hble,false_eq_true,↓reduceIte]
         exact bb a e rest [] (by simpa using u) n r h1
       . simp only [hble,↓reduceIte]
         exact ba a e rest [] (by simpa using u) n r (Nat.ble_eq.mp hble) h1
   . right;rw [l] at h2;rw [l,v]
     exact ih (a::e) (by simpa [List.reverse_cons,List.append_assoc] using u) n h2
 have au:∀ m e,
   ws=e.reverse++m ->
   ls≠0->(∀ x ∈ m,x.tt≠ls) ->
   (i2 aa ac p true k sz ls pz ws m e (b5 e)).any (fun s=>z s.ls s.pz s.ws)=true ->
   O3 ls t a1 (e4 m) e (b5 e) (b3 e)=true:=by
  intro m;induction m with
  | nil=>intro _ _ _ _ h;cases h
  | cons a2 rest2 ih =>
   intro e u n am h;have ao:a2.tt≠ls:=am a2 (by simp)
   have ae:∀ x ∈ rest2,x.tt≠ls:=fun x hx=>am x (by simp [hx])
   simp only [i2,e3,e0,any_append,or_eq_true] at h;change Bool.rec (motive:=fun _=>Bool) _ true _=true;rw [d8,or_eq_true]
   rcases h with h1 | h2
   . left
     have an:b5 e=lor (b5 e) (b5 []):=by change b5 e=b5 e|||0;simp
     have aw:b3 e=lor (b3 e) (b3 []):=by change b3 e=b3 e|||0;simp
     rw [an] at h1;rw [an,aw]
     cases hble:ble a2.tt ls
     . simp only [hble,false_eq_true,↓reduceIte]
       exact az a2 e rest2 [] (by simpa using u) n ao ae h1
     . simp only [hble,↓reduceIte]
       exact ay a2 e rest2 [] (by simpa using u) n ao (Nat.ble_eq.mp hble) ae h1
   . right;rw [l] at h2;rw [l,v]
     exact ih (a2::e) (by simpa [List.reverse_cons,List.append_assoc] using u) n ae h2
 intro h;rw [e0]
 by_cases h0:beq ls 0=true
 . simp only [h0,↓reduceIte]
   exact ai ws [] rfl h
 . simp only [h0,false_eq_true,↓reduceIte]
   have n:ls≠0:=fun he=>h0 (Nat.beq_eq.mpr he)
   cases ws with
   | nil=>cases h
   | cons a rest =>
    change Bool.rec (motive:=fun _=>Bool) _ _ (beq a.tt ls)=true;rw [e0]
    by_cases aq:beq a.tt ls=true
    . simp only [aq,↓reduceIte];rw [d8,or_eq_true]
      simp only [i2,e3,e0,any_append,or_eq_true] at h
      rcases h with h1 | h2
      . left
        exact ah a [] rest [] rfl h1
      . right
        have bc:b5 [a]=a.s1:=by change a.s1|||0=a.s1;simp
        have bd:b3 [a]=a.s0:=by change a.s0|||0=a.s0;simp
        have b0:lor 0 a.s1=b5 [a]:=by change 0|||a.s1=a.s1|||0;simp
        have ax:a.tt ∉ rest.map J.tt:=(List.nodup_cons.mp b1).1;have ae:∀ x ∈ rest,x.tt≠ls:=fun x hx he =>
         ax (mem_map.mpr ⟨x,hx,he.trans (Nat.beq_eq.mp aq).symm⟩)
        rw [b0] at h2;rw [<- bc,<- bd];exact au rest [a] rfl n ae h2
    . simp only [aq,false_eq_true,↓reduceIte]
      exact al (a::rest) [] rfl n h
theorem Cf (pz h ls:ℕ)
  (n p:J->Bool->J->Bool->ℕ->ℕ->List J->List J->d7->ℕ->Bool)
  (o q:J->J->ℕ->ℕ->ℕ->ℕ->List J->List J->e2->ℕ->Bool)
  (hA:∀ a b j e f post tt,
   n a (beq (land (sub pz a.c) h) h) b (beq (land (sub pz b.c) h) h) j (b5 post) e f (f3 pz h post) tt =
   o a b j (b5 post) (lor (b3 e) (b3 f)) (b3 post) e f (e4 post) tt)
  (hO:∀ a b j e f post tt,
   p a (beq (land (sub pz a.c) h) h) b (beq (land (sub pz b.c) h) h) j (b5 post) e f (f3 pz h post) tt =
   q a b j (b5 post) (lor (b3 e) (b3 f)) (b3 post) e f (e4 post) tt)
  (ws:List J) :
  H2 ls n p (f3 pz h ws)=y7 ls o q (e4 ws):=by
 have m:∀ (x:J) (xs:List J),lor (b3 xs) x.s0=b3 (x::xs):=fun x xs=>by
  change b3 xs|||x.s0=x.s0|||b3 xs;exact Nat.or_comm _ _
 have l:∀ (e f:List J) (b:J),lor (lor (b3 e) (b3 f)) b.s0=lor (b3 e) (b3 (b::f)):=fun e f b=>by
  change (b3 e|||b3 f)|||b.s0=b3 e|||(b.s0|||b3 f);rw [Nat.or_assoc,Nat.or_comm (b3 f) b.s0]
 have aa:∀ e:List J,b3 e=lor (b3 e) (b3 []):=fun e=>by change b3 e=b3 e|||0;simp
 have ad:∀ a:J,a.s0=b3 [a]:=fun a=>by change a.s0=a.s0|||0;simp
 let ck (w:J):=beq (land (sub pz w.c) h) h
 let iF (a:J) (ka:Bool) (e:List J) (k:d7):=d7.rec (motive:=fun _=>List J->ℕ->Bool) (fun _ _=>false)
  (fun b kb suf1 post ih f j=>Bool.rec (Bool.rec (ih (b::f) (lor j b.s1)) true (p a ka b kb j suf1 e f post (lor a.tt b.tt))) true (n a ka b kb j suf1 e f post (land a.tt b.tt))) k
 let iL (a:J) (ka:Bool) (e:List J) (k:d7):=d7.rec (motive:=fun _=>List J->ℕ->Bool) (fun _ _=>false)
  (fun b kb suf1 post ih f j=>Bool.rec (ih (b::f) (lor j b.s1)) true (Bool.rec (let tt:=lor a.tt b.tt;Bool.rec (p a ka b kb j suf1 e f post tt) false (ble tt ls)) (Bool.rec (p a ka b kb j suf1 e f post (lor a.tt b.tt)) true (n a ka b kb j suf1 e f post (land a.tt b.tt))) (beq b.tt ls))) k
 let iG (a:J) (ka:Bool) (e:List J) (k:d7):=d7.rec (motive:=fun _=>List J->ℕ->Bool) (fun _ _=>false)
  (fun b kb suf1 post ih f j=>Bool.rec (Bool.rec (ih (b::f) (lor j b.s1)) true (p a ka b kb j suf1 e f post (lor a.tt b.tt))) true (Bool.rec (Bool.rec (let tt:=land a.tt b.tt;Bool.rec (n a ka b kb j suf1 e f post tt) false (ble tt ls)) false (ble b.tt ls)) (n a ka b kb j suf1 e f post (land a.tt b.tt)) (beq b.tt ls))) k
 let z (a:J) (ka:Bool) (e:List J) (k:d7):=d7.rec (motive:=fun _=>List J->ℕ->Bool) (fun _ _=>false)
  (fun b kb suf1 post ih f j=>Bool.rec (ih (b::f) (lor j b.s1)) true (let tt:=lor a.tt b.tt;Bool.rec (p a ka b kb j suf1 e f post tt) false (ble tt ls))) k
 let a1 (a:J) (ka:Bool) (e:List J) (k:d7):=d7.rec (motive:=fun _=>List J->ℕ->Bool) (fun _ _=>false)
  (fun b kb suf1 post ih f j=>Bool.rec (Bool.rec (ih (b::f) (lor j b.s1)) true (p a ka b kb j suf1 e f post (lor a.tt b.tt))) true (Bool.rec (let tt:=land a.tt b.tt;Bool.rec (n a ka b kb j suf1 e f post tt) false (ble tt ls)) false (ble b.tt ls))) k
 have r:∀ a e k f j,iF a (ck a) e (f3 pz h k) f j=F1 o q a e (e4 k) f j (lor (b3 e) (b3 f)):=by
  intro a e k;induction k with | nil=>intro _ _;rfl | cons b post ih=>intro f j;dsimp only [iF,ck,f3,e4,F1] at ih ⊢;rw [hA,hO,l,ih (b::f) (lor j b.s1)];rfl
 have ab:∀ a e k f j,iL a (ck a) e (f3 pz h k) f j=K4 ls o q a e (e4 k) f j (lor (b3 e) (b3 f)):=by
  intro a e k;induction k with | nil=>intro _ _;rfl | cons b post ih=>intro f j;dsimp only [iL,ck,f3,e4,K4] at ih ⊢;rw [hA,hO,l,ih (b::f) (lor j b.s1)];rfl
 have ac:∀ a e k f j,iG a (ck a) e (f3 pz h k) f j=K3 ls o q a e (e4 k) f j (lor (b3 e) (b3 f)):=by
  intro a e k;induction k with | nil=>intro _ _;rfl | cons b post ih=>intro f j;dsimp only [iG,ck,f3,e4,K3] at ih ⊢;rw [hA,hO,l,ih (b::f) (lor j b.s1)];rfl
 have v:∀ a e k f j,z a (ck a) e (f3 pz h k) f j=I4 ls q a e (e4 k) f j (lor (b3 e) (b3 f)):=by
  intro a e k;induction k with | nil=>intro _ _;rfl | cons b post ih=>intro f j;dsimp only [z,ck,f3,e4,I4] at ih ⊢;rw [hO,l,ih (b::f) (lor j b.s1)];rfl
 have y:∀ a e k f j,a1 a (ck a) e (f3 pz h k) f j=I3 ls o q a e (e4 k) f j (lor (b3 e) (b3 f)):=by
  intro a e k;induction k with | nil=>intro _ _;rfl | cons b post ih=>intro f j;dsimp only [a1,ck,f3,e4,I3] at ih ⊢;rw [hA,hO,l,ih (b::f) (lor j b.s1)];rfl
 have u:∀ k e i,d7.rec (motive:=fun _=>List J->ℕ->Bool) (fun _ _=>false) (fun a ka _ rest ih e i=>Bool.rec (ih (a::e) (lor i a.s1)) true (iF a ka e rest [] i)) (f3 pz h k) e i=O1 o q (e4 k) e i (b3 e):=by
  intro k;induction k with | nil=>intro _ _;rfl | cons a rest ih=>intro e i;dsimp only [f3,e4,O1];rw [r,m,<- aa e,ih (a::e) (lor i a.s1)]
 have t:∀ k e i,d7.rec (motive:=fun _=>List J->ℕ->Bool) (fun _ _=>false) (fun a ka _ rest ih e i=>Bool.rec (ih (a::e) (lor i a.s1)) true (Bool.rec (Bool.rec (iG a ka e rest [] i) (iL a ka e rest [] i) (ble a.tt ls)) (iF a ka e rest [] i) (beq a.tt ls))) (f3 pz h k) e i=O2 ls o q (e4 k) e i (b3 e):=by
  intro k;induction k with | nil=>intro _ _;rfl | cons a rest ih=>intro e i;dsimp only [f3,e4,O2];rw [ac,ab,r,m,<- aa e,ih (a::e) (lor i a.s1)]
 have s:∀ k e i,d7.rec (motive:=fun _=>List J->ℕ->Bool) (fun _ _=>false) (fun a2 ka2 _ rest2 ih e i=>Bool.rec (ih (a2::e) (lor i a2.s1)) true (Bool.rec (a1 a2 ka2 e rest2 [] i) (z a2 ka2 e rest2 [] i) (ble a2.tt ls))) (f3 pz h k) e i=O3 ls o q (e4 k) e i (b3 e):=by
  intro k;induction k with | nil=>intro _ _;rfl | cons a2 rest2 ih=>intro e i;dsimp only [f3,e4,O3];rw [y,v,m,<- aa e,ih (a2::e) (lor i a2.s1)]
 unfold H2 y7;dsimp only
 cases beq ls 0
 . cases ws with
   | nil=>rfl
   | cons a rest=>change Bool.rec (motive:=fun _=>Bool) _ _ (beq a.tt ls)=_;have hF:=r a [] rest [] 0;dsimp only [iF,ck] at hF;rw [t (a::rest) [] 0,s rest [a] a.s1,hF,<- ad a];rfl
 . exact u ws [] 0
lemma Qq (n f e pz:ℕ) (j:ℕ->ℕ->List J->Bool) (ws:List J)
  (a:J) (ka:Bool) (b:J) (kb:Bool) (l h:ℕ) (k m:List J) (i:d7) (tt:ℕ) :
  Bool.rec
   (Bool.rec
    (G1 n f e pz j ws a b l h k m i tt)
    (v7 n f e pz j ws a b b l h k m i tt)
    kb)
   (Bool.rec
    (v7 n f e pz j ws a b a l h k m i tt)
    (o6 n f e pz false j ws a true b true l h k m i tt)
    kb)
   ka =
  o6 n f e pz false j ws a ka b kb l h k m i tt:=by
 cases ka <;> cases kb <;> simp [G1,v7,o6,e0,n5]
lemma Ra (k o f e pz:ℕ) (j:ℕ->ℕ->List J->Bool) (ws:List J)
  (a:J) (ka:Bool) (b:J) (kb:Bool) (m h:ℕ) (l n:List J) (i:d7) (tt:ℕ) :
  Bool.rec
   (Bool.rec
    (G3 k o f e pz j ws a b m h l n i tt)
    (v8 k o f e pz j ws a b b m h l n i tt)
    kb)
   (Bool.rec
    (v8 k o f e pz j ws a b a m h l n i tt)
    (o7 k o f e pz false j ws a true b true m h l n i tt)
    kb)
   ka =
  o7 k o f e pz false j ws a ka b kb m h l n i tt:=by
 cases ka <;> cases kb <;> simp [G3,v8,o7,e0,n5]
lemma Ch (j k f e l ls pz:ℕ) (i:ℕ->ℕ->List J->Bool) (ws:List J) :
  D5 j k f e l ls pz i ws (f3 pz f ws) =
  H2 ls
   (o6 k f e pz (beq l k) i ws)
   (o7 j k f e pz (beq l k) i ws)
   (f3 pz f ws):=by
 unfold D5
 cases h:beq l k
 . change V6 j k f e ls pz i ws (f3 pz f ws)=_
   have h1:V6 j k f e ls pz i ws (f3 pz f ws) =
    H2 ls
     (fun a ka b kb pm1 suf1 pre mid post tt =>
      Bool.rec
       (Bool.rec
        (G1 k f e pz i ws a b pm1 suf1 pre mid post tt)
        (v7 k f e pz i ws a b b pm1 suf1 pre mid post tt) kb)
       (Bool.rec
        (v7 k f e pz i ws a b a pm1 suf1 pre mid post tt)
        (o6 k f e pz false i ws a true b true pm1 suf1 pre mid post tt) kb) ka)
     (fun a ka b kb pm1 suf1 pre mid post tt =>
      Bool.rec
       (Bool.rec
        (G3 j k f e pz i ws a b pm1 suf1 pre mid post tt)
        (v8 j k f e pz i ws a b b pm1 suf1 pre mid post tt) kb)
       (Bool.rec
        (v8 j k f e pz i ws a b a pm1 suf1 pre mid post tt)
        (o7 j k f e pz false i ws a true b true pm1 suf1 pre mid post tt) kb) ka)
     (f3 pz f ws):=rfl
   rw [h1];have hA:(fun a ka b kb pm1 suf1 pre mid post tt =>
     Bool.rec
      (Bool.rec
       (G1 k f e pz i ws a b pm1 suf1 pre mid post tt)
       (v7 k f e pz i ws a b b pm1 suf1 pre mid post tt) kb)
      (Bool.rec
       (v7 k f e pz i ws a b a pm1 suf1 pre mid post tt)
       (o6 k f e pz false i ws a true b true pm1 suf1 pre mid post tt) kb) ka) =
     o6 k f e pz false i ws:=by
    funext a ka b kb pm1 suf1 pre mid post tt;exact Qq ..
   have hO:(fun a ka b kb pm1 suf1 pre mid post tt =>
     Bool.rec
      (Bool.rec
       (G3 j k f e pz i ws a b pm1 suf1 pre mid post tt)
       (v8 j k f e pz i ws a b b pm1 suf1 pre mid post tt) kb)
      (Bool.rec
       (v8 j k f e pz i ws a b a pm1 suf1 pre mid post tt)
       (o7 j k f e pz false i ws a true b true pm1 suf1 pre mid post tt) kb) ka) =
     o7 j k f e pz false i ws:=by
    funext a ka b kb pm1 suf1 pre mid post tt;exact Ra ..
   rw [hA,hO]
 . rfl
abbrev f5 (guard:ℕ) (isOr:Bool) (a b:J):J :=
 let tt:=if isOr then lor a.tt b.tt else land a.tt b.tt
 let lo:=if isOr then lor a.lo b.lo else land a.lo b.lo
 let hi:=if isOr then lor a.hi b.hi else land a.hi b.hi
 let s1:=xor lo hi
 let s0:=land lo s1
 let a0:=xor s1 s0
 let xa:=if isOr then land a.a b.a else lor a.a b.a
 let yb:=if isOr then lor a.b b.b else land a.b b.b
 let zc:=lor xa yb
 ⟨tt,lo,hi,s0,s1,a0,xa,yb,zc,xor (shiftRight guard 5) zc⟩
noncomputable abbrev y4 (cell m60 guard pz:ℕ) (next:ℕ->ℕ->List J->Bool) (ws:List J) (isOr:Bool) (a b:J) (pre mid post:List J):Bool :=
 e9 (sub pz (if isOr then lor (land a.b b.nc) (land b.b a.nc) else lor (land a.a b.nc) (land b.a a.nc))) fun pz0 =>
  Bool.rec false
   (e9 (if isOr then lor a.lo b.lo else land a.lo b.lo) fun zlo =>
    e9 (if isOr then lor a.hi b.hi else land a.hi b.hi) fun zhi =>
    e9 (xor zlo zhi) fun zs1 =>
    e9 (land zlo zs1) fun zs0 =>
    e9 (lor (lor (lor (b3 pre) (b3 mid)) (b3 post)) zs0) fun base0 =>
     let tt:=if isOr then lor a.tt b.tt else land a.tt b.tt
     Bool.rec (Bool.rec (Bool.rec false (e9 (sub pz0 b.c) fun pzb=>Bool.rec false (Bool.rec false (e9 (xor zs1 zs0) fun za0=>Bool.rec (i4 (shiftRight guard 5) tt zlo zhi zs0 zs1 za0 a b fun nw=>e8 mid (i7 (e4 post)) fun m=>e8 pre m fun r=>next tt pzb (nw::b::r)) (i5 (shiftRight guard 5) tt zlo zhi zs0 zs1 za0 a b fun nw=>e8 mid (i7 (e4 post)) fun m=>e8 pre m fun r=>next tt pzb (nw::b::r)) isOr) (Bool.rec (k9 tt ws) (l3 cell tt ws) isOr)) (beq (land pzb guard) guard)) (beq (lor base0 b.s0) m60)) true (Bool.rec false (e9 (sub pz0 a.c) fun pza=>Bool.rec false (Bool.rec false (e9 (xor zs1 zs0) fun za0=>Bool.rec (i4 (shiftRight guard 5) tt zlo zhi zs0 zs1 za0 a b fun nw=>e8 mid (i7 (e4 post)) fun m=>e8 pre m fun r=>next tt pza (nw::a::r)) (i5 (shiftRight guard 5) tt zlo zhi zs0 zs1 za0 a b fun nw=>e8 mid (i7 (e4 post)) fun m=>e8 pre m fun r=>next tt pza (nw::a::r)) isOr) (Bool.rec (k9 tt ws) (l3 cell tt ws) isOr)) (beq (land pza guard) guard)) (beq (lor base0 a.s0) m60))) true (e9 (lor (lor (b5 pre) (b5 mid)) (b5 post)) fun other1=>Bool.rec false (e9 (xor zs1 zs0) fun za0=>Bool.rec false (Bool.rec false (Bool.rec false (Bool.rec (i4 (shiftRight guard 5) tt zlo zhi zs0 zs1 za0 a b fun nw=>e8 mid (i7 (e4 post)) fun m=>e8 pre m fun r=>next tt pz0 (nw::r)) (i5 (shiftRight guard 5) tt zlo zhi zs0 zs1 za0 a b fun nw=>e8 mid (i7 (e4 post)) fun m=>e8 pre m fun r=>next tt pz0 (nw::r)) isOr) (Bool.rec (k9 tt ws) (l3 cell tt ws) isOr)) (M5 m60 zs0 zs1 za0 pre mid (e4 post))) (Bool.rec (beq (lor other1 za0) m60) true (beq (lor other1 zs0) m60))) (beq (lor other1 zs1) m60)))
   (beq (land pz0 guard) guard)
noncomputable abbrev y5 (cell m60 guard maxNext sz pz:ℕ) (next:ℕ->ℕ->List J->Bool) (ws:List J) (isOr:Bool) (a b:J) (pre mid post:List J):Bool :=
 e9 (sub pz (if isOr then lor (land a.b b.nc) (land b.b a.nc) else lor (land a.a b.nc) (land b.a a.nc))) fun pz0 =>
  Bool.rec false
   (e9 (if isOr then lor a.lo b.lo else land a.lo b.lo) fun zlo =>
    e9 (if isOr then lor a.hi b.hi else land a.hi b.hi) fun zhi =>
    e9 (xor zlo zhi) fun zs1 =>
    e9 (lor (lor (lor (b5 pre) (b5 mid)) (b5 post)) zs1) fun baseZ =>
     let tt:=if isOr then lor a.tt b.tt else land a.tt b.tt
     let mkC (k:J->List J->Bool):Bool :=
      Bool.rec false (e9 (land zlo zs1) fun zs0=>e9 (xor zs1 zs0) fun za0=>Bool.rec (i4 (shiftRight guard 5) tt zlo zhi zs0 zs1 za0 a b fun nw=>e8 mid (i7 (e4 post)) fun m=>e8 pre m fun r=>k nw r) (i5 (shiftRight guard 5) tt zlo zhi zs0 zs1 za0 a b fun nw=>e8 mid (i7 (e4 post)) fun m=>e8 pre m fun r=>k nw r) isOr) (Bool.rec (k9 tt ws) (l3 cell tt ws) isOr)
     Bool.rec (Bool.rec (Bool.rec (e9 (sub (sub pz0 a.c) b.c) fun pzab=>Bool.rec false (mkC fun nw r=>Bool.rec (next tt pzab (nw::a::b::r)) (Bool.rec false (next tt pzab (nw::a::b::r)) (p0 m60 (nw::a::b::r))) (beq (succ (succ sz)) maxNext)) (beq (land pzab guard) guard)) true (Bool.rec false (e9 (sub pz0 b.c) fun pzb=>Bool.rec false (mkC fun nw r=>next tt pzb (nw::b::r)) (beq (land pzb guard) guard)) (beq (lor baseZ b.s1) m60))) true (Bool.rec false (e9 (sub pz0 a.c) fun pza=>Bool.rec false (mkC fun nw r=>next tt pza (nw::a::r)) (beq (land pza guard) guard)) (beq (lor baseZ a.s1) m60))) true (Bool.rec false (mkC fun nw r=>next tt pz0 (nw::r)) (beq baseZ m60)))
   (beq (land pz0 guard) guard)
theorem Tw (o l e f sz ls pz:ℕ) (m:ℕ->ℕ->List J->Bool) (ws:List J)
  (ag:succ sz=f) :
  D5 o l e (shiftRight e 5) (b3 ws) ls pz m ws (f3 pz e ws)=true ->
   (i2 o l e true f sz ls pz ws ws [] 0).any (fun s=>m s.ls s.pz s.ws)=true:=by
 have a1:ble (sub sz 1) f=true:=Nat.ble_eq.mpr (by change sz - 1<=f;omega)
 have z:ble sz f=true:=Nat.ble_eq.mpr (by omega)
 have y:ble (succ sz) f=true:=Nat.ble_eq.mpr (by omega)
 have ab:beq sz f=false:=by cases h:beq sz f with | false=>rfl | true=>have:=Nat.beq_eq.mp h;omega
 have aa:beq (succ sz) f=true:=Nat.beq_eq.mpr ag;have a2:beq (succ (succ sz)) f=false:=by cases h:beq (succ (succ sz)) f with | false=>rfl | true=>have:=Nat.beq_eq.mp h;omega
 have q:∀ (p:Bool) a b j k i,
   ws=j.reverse++a::(k.reverse++b::i) ->
   h8 ls a.tt b.tt (if p then lor a.tt b.tt else land a.tt b.tt)=true ->
   (if p then o7 o l e (shiftRight e 5) pz (beq (b3 ws) l) m ws
    a (beq (land (sub pz a.c) e) e) b (beq (land (sub pz b.c) e) e)
    (lor (b5 j) (b5 k)) (b5 i) j k (f3 pz e i) (lor a.tt b.tt)
    else o6 l e (shiftRight e 5) pz (beq (b3 ws) l) m ws
    a (beq (land (sub pz a.c) e) e) b (beq (land (sub pz b.c) e) e)
    (lor (b5 j) (b5 k)) (b5 i) j k (f3 pz e i) (land a.tt b.tt))=true ->
   (j1 o l e true f sz ls pz ws a b a.s1 b.s1 (lor (b5 j) (b5 k)) (g8 j k i) i p).any (fun s=>m s.ls s.pz s.ws)=true:=by
  intro p a b j k i t n h
  cases p <;> (
   simp only [o6,o7,false_eq_true,↓reduceIte] at n h;obtain ⟨ah,h⟩:=f7 h;rw [d8,d8,d8,or_eq_true,or_eq_true,or_eq_true] at h;unfold j1;simp only [false_eq_true,↓reduceIte,n,ah,Bool.not_true,a1,z,y,ab,aa,a2,
    Bool.not_false,Bool.true_and,Bool.false_and,Bool.true_or,Bool.false_or,Bool.and_true,
    k3,any_append,j9,k0,or_eq_true]
   rcases h with h1 | h2 | h3 | h4
   . obtain ⟨hb,h1⟩:=f7 h1
     first | unfold H0 at h1 | unfold H4 at h1
     obtain ⟨hf,h1⟩:=f7 h1;simp only [k3] at hb
     (first | unfold i4 at h1 | unfold i5 at h1)
     simp only [j5,n0] at h1;simp only [hf,Bool.not_true,false_eq_true,↓reduceIte,any_append,j9,k0,or_eq_true];left;left;left;exact and_eq_true_iff.mpr ⟨hb,h1⟩
   . obtain ⟨_,h2⟩:=f7 h2;obtain ⟨hb,h2⟩:=f7 h2
     simp only [k3] at hb
     first | unfold A9 at h2 | unfold B1 at h2
     obtain ⟨af,h2⟩:=f7 h2;obtain ⟨u,h2⟩:=f7 h2;simp only [k3] at u;obtain ⟨r,h2⟩:=f7 h2;obtain ⟨hf,h2⟩:=f7 h2
     (first | unfold i4 at h2 | unfold i5 at h2);simp only [j5,n0] at h2
     simp only [hf,Bool.not_true,false_eq_true,↓reduceIte,any_append,j9,k0,or_eq_true]
     first
     | (have hd:=x7 l (f5 e false a b) a j k (f3 pz e i);simp only [f5,false_eq_true,↓reduceIte,n0] at hd;rw [hd] at r)
     | (have hd:=x7 l (f5 e true a b) a j k (f3 pz e i);simp only [f5,false_eq_true,↓reduceIte,n0] at hd;rw [hd] at r)
     left;left;right;exact and_eq_true_iff.mpr ⟨and_eq_true_iff.mpr ⟨and_eq_true_iff.mpr ⟨af,hb⟩,u⟩,and_eq_true_iff.mpr ⟨r,h2⟩⟩
   . obtain ⟨_,h3⟩:=f7 h3;obtain ⟨hb,h3⟩:=f7 h3
     simp only [k3] at hb
     first | unfold A9 at h3 | unfold B1 at h3
     obtain ⟨ae,h3⟩:=f7 h3;obtain ⟨u,h3⟩:=f7 h3;simp only [k3] at u;obtain ⟨r,h3⟩:=f7 h3;obtain ⟨hf,h3⟩:=f7 h3
     (first | unfold i4 at h3 | unfold i5 at h3);simp only [j5,n0] at h3
     simp only [hf,Bool.not_true,false_eq_true,↓reduceIte,any_append,j9,k0,or_eq_true]
     first
     | (have hd:=x7 l (f5 e false a b) b j k (f3 pz e i);simp only [f5,false_eq_true,↓reduceIte,n0] at hd;rw [hd] at r)
     | (have hd:=x7 l (f5 e true a b) b j k (f3 pz e i);simp only [f5,false_eq_true,↓reduceIte,n0] at hd;rw [hd] at r)
     left;right;exact and_eq_true_iff.mpr ⟨and_eq_true_iff.mpr ⟨and_eq_true_iff.mpr ⟨ae,hb⟩,u⟩,and_eq_true_iff.mpr ⟨r,h3⟩⟩
   . obtain ⟨ad,h4⟩:=f7 h4
     have x:b3 ws=l:=Nat.beq_eq.mp ad
     first | unfold V0 at h4 | unfold V2 at h4
     obtain ⟨v,h4⟩:=f7 h4;obtain ⟨ac,h4⟩:=f7 h4;obtain ⟨hf,h4⟩:=f7 h4
     conv at ac=>arg 1;arg 1;rw [<- x]
     (first | unfold i4 at h4 | unfold i5 at h4);simp only [j5,n0] at h4
     simp only [hf,Bool.not_true,false_eq_true,↓reduceIte,any_append,j9,k0,or_eq_true]
     first
     | (have hc:=(L8 (f5 e false a b) a b j k i).symm;simp only [f5,false_eq_true,↓reduceIte] at hc;rw [<- t] at hc;rw [hc] at ac)
     | (have hc:=(L8 (f5 e true a b) a b j k i).symm;simp only [f5,false_eq_true,↓reduceIte] at hc;rw [<- t] at hc;rw [hc] at ac)
     right;exact and_eq_true_iff.mpr ⟨v,and_eq_true_iff.mpr ⟨ac,h4⟩⟩)
 rw [Ch];rw [Cf pz e ls _ _
  (fun a b pm1 suf1 _ _ j k i tt=>o6 l e (shiftRight e 5) pz (beq (b3 ws) l) m ws a (beq (land (sub pz a.c) e) e) b (beq (land (sub pz b.c) e) e) pm1 suf1 j k (f3 pz e (i7 i)) tt)
  (fun a b pm1 suf1 _ _ j k i tt=>o7 o l e (shiftRight e 5) pz (beq (b3 ws) l) m ws a (beq (land (sub pz a.c) e) e) b (beq (land (sub pz b.c) e) e) pm1 suf1 j k (f3 pz e (i7 i)) tt)
  (fun a b pm1 j k i tt=>by simp only [j8])
  (fun a b pm1 j k i tt=>by simp only [j8])
  ws]
 exact U7 o l e f sz ls pz m ws _ _
  (fun a b j k i t n h=>q false a b j k i t n (by simpa only [j8,false_eq_true,↓reduceIte] using h))
  (fun a b j k i t n h=>q true a b j k i t n (by simpa only [j8,↓reduceIte] using h))
theorem Tv (o q f e ls pz:ℕ) (m:ℕ->ℕ->List J->Bool) (ws:List J) :
  I1 o q f (shiftRight f 5) ls pz m ws (e4 ws)=true ->
   (i2 o q f true e e ls pz ws ws [] 0).any (fun s=>m s.ls s.pz s.ws)=true:=by
 have v:ble (sub e 1) e=true:=Nat.ble_eq.mpr (by change e - 1<=e;omega)
 have u:ble e e=true:=Nat.ble_eq.mpr (le_refl _);have t:ble (succ e) e=false:=by cases h:ble (succ e) e with | false=>rfl | true=>have:=Nat.ble_eq.mp h;omega
 have y:beq e e=true:=Nat.beq_eq.mpr rfl;have x:beq (succ e) e=false:=by cases h:beq (succ e) e with | false=>rfl | true=>have:=Nat.beq_eq.mp h;omega
 have p:∀ (n:Bool) a b j k i,
   ws=j.reverse++a::(k.reverse++b::i) ->
   h8 ls a.tt b.tt (if n then lor a.tt b.tt else land a.tt b.tt)=true ->
   y4 o q f pz m ws n a b j k i=true ->
   (j1 o q f true e e ls pz ws a b a.s1 b.s1 (lor (b5 j) (b5 k)) (g8 j k i) i n).any (fun s=>m s.ls s.pz s.ws)=true:=by
  intro n a b j k i _ l h
  cases n <;> (
   simp only [y4,false_eq_true,↓reduceIte] at l h;rw [c0] at h;obtain ⟨ab,h⟩:=f7 h;rw [c0,c0,c0,c0,c0,d8,d8,or_eq_true,or_eq_true] at h;unfold j1;simp only [false_eq_true,↓reduceIte,l,ab,Bool.not_true,v,u,t,y,x,
    Bool.not_false,Bool.true_and,Bool.false_and,Bool.true_or,Bool.false_or,Bool.and_true,
    k3,any_append,any_nil,j9,k0,or_eq_true]
   rcases h with h1 | h2 | h3
   . rw [c0] at h1;obtain ⟨hb,h1⟩:=f7 h1;simp only [k3] at hb;rw [c0] at h1
     obtain ⟨z,h1⟩:=f7 h1;simp only [k3] at z;obtain ⟨a1,h1⟩:=f7 h1;obtain ⟨hf,h1⟩:=f7 h1
     (first | unfold i4 at h1 | unfold i5 at h1);simp only [c0,j5,j8] at h1
     simp only [hf,Bool.not_true,false_eq_true,↓reduceIte,any_append,any_nil,j9,k0,or_eq_true,Bool.or_false]
     first
     | (have hd:=M1 q (f5 f false a b) j k (e4 i);simp only [f5,false_eq_true,↓reduceIte,j8] at hd;rw [hd] at a1)
     | (have hd:=M1 q (f5 f true a b) j k (e4 i);simp only [f5,false_eq_true,↓reduceIte,j8] at hd;rw [hd] at a1)
     rw [d8] at z;left;left;exact and_eq_true_iff.mpr ⟨and_eq_true_iff.mpr ⟨hb,z⟩,and_eq_true_iff.mpr ⟨a1,h1⟩⟩
   . obtain ⟨r,h2⟩:=f7 h2;rw [c0] at h2
     obtain ⟨aa,h2⟩:=f7 h2;obtain ⟨hf,h2⟩:=f7 h2;rw [c0] at h2;(first | unfold i4 at h2 | unfold i5 at h2);simp only [c0,j5,j8] at h2;simp only [hf,Bool.not_true,false_eq_true,↓reduceIte,any_append,any_nil,j9,k0,or_eq_true,Bool.or_false]
     first
     | (have hc:=(x8 (f5 f false a b) a j k i).symm;simp only [f5,false_eq_true,↓reduceIte] at hc;rw [hc] at r)
     | (have hc:=(x8 (f5 f true a b) a j k i).symm;simp only [f5,false_eq_true,↓reduceIte] at hc;rw [hc] at r)
     left;right;exact and_eq_true_iff.mpr ⟨aa,and_eq_true_iff.mpr ⟨r,h2⟩⟩
   . obtain ⟨r,h3⟩:=f7 h3;rw [c0] at h3
     obtain ⟨a2,h3⟩:=f7 h3;obtain ⟨hf,h3⟩:=f7 h3;rw [c0] at h3;(first | unfold i4 at h3 | unfold i5 at h3);simp only [c0,j5,j8] at h3;simp only [hf,Bool.not_true,false_eq_true,↓reduceIte,any_append,any_nil,j9,k0,or_eq_true,Bool.or_false]
     first
     | (have hc:=(x8 (f5 f false a b) b j k i).symm;simp only [f5,false_eq_true,↓reduceIte] at hc;rw [hc] at r)
     | (have hc:=(x8 (f5 f true a b) b j k i).symm;simp only [f5,false_eq_true,↓reduceIte] at hc;rw [hc] at r)
     right;exact and_eq_true_iff.mpr ⟨a2,and_eq_true_iff.mpr ⟨r,h3⟩⟩)
 unfold I1;exact U7 o q f e e ls pz m ws _ _
  (fun a b j k i hws l h=>p false a b j k i hws l (by simpa only [y4,c0,false_eq_true,↓reduceIte] using h))
  (fun a b j k i hws l h=>p true a b j k i hws l (by simpa only [y4,c0,↓reduceIte] using h))
theorem Tx (m q f e sz ls pz:ℕ) (k:ℕ->ℕ->List J->Bool) (ws:List J)
  (hsz:succ sz < e) :
  I2 m q f (shiftRight f 5) ls pz (beq (succ (succ sz)) e) k ws (e4 ws)=true ->
   (i2 m q f true e sz ls pz ws ws [] 0).any (fun s=>k s.ls s.pz s.ws)=true:=by
 have v:ble (sub sz 1) e=true:=Nat.ble_eq.mpr (by change sz - 1<=e;omega)
 have u:ble sz e=true:=Nat.ble_eq.mpr (by omega)
 have t:ble (succ sz) e=true:=Nat.ble_eq.mpr (by omega)
 have y:beq sz e=false:=by cases h:beq sz e with | false=>rfl | true=>have:=Nat.beq_eq.mp h;omega
 have x:beq (succ sz) e=false:=by cases h:beq (succ sz) e with | false=>rfl | true=>have:=Nat.beq_eq.mp h;omega
 have p:∀ (l:Bool) a b n o i,
   ws=n.reverse++a::(o.reverse++b::i) ->
   h8 ls a.tt b.tt (if l then lor a.tt b.tt else land a.tt b.tt)=true ->
   y5 m q f e sz pz k ws l a b n o i=true ->
   (j1 m q f true e sz ls pz ws a b a.s1 b.s1 (lor (b5 n) (b5 o)) (g8 n o i) i l).any (fun s=>k s.ls s.pz s.ws)=true:=by
  intro l a b n o i _ j h
  cases l <;> (
   simp only [y5,false_eq_true,↓reduceIte] at j h;rw [c0] at h;obtain ⟨a2,h⟩:=f7 h;rw [c0,c0,c0,c0,d8,d8,d8,or_eq_true,or_eq_true,or_eq_true] at h;unfold j1;simp only [false_eq_true,↓reduceIte,j,a2,Bool.not_true,v,u,t,y,x,
    Bool.not_false,Bool.true_and,Bool.false_and,Bool.true_or,Bool.false_or,Bool.and_true,
    k3,any_append,j9,k0,or_eq_true]
   rcases h with h1 | h2 | h3 | h4
   . obtain ⟨hb,h1⟩:=f7 h1;obtain ⟨hf,h1⟩:=f7 h1
     simp only [k3] at hb;rw [c0,c0] at h1;(first | unfold i4 at h1 | unfold i5 at h1);simp only [c0,j5,j8] at h1;simp only [hf,Bool.not_true,false_eq_true,↓reduceIte,any_append,j9,k0,or_eq_true];left;left;left;exact and_eq_true_iff.mpr ⟨hb,h1⟩
   . obtain ⟨hb,h2⟩:=f7 h2;simp only [k3] at hb;rw [c0] at h2;obtain ⟨a1,h2⟩:=f7 h2;obtain ⟨hf,h2⟩:=f7 h2
     rw [c0,c0] at h2;(first | unfold i4 at h2 | unfold i5 at h2);simp only [c0,j5,j8] at h2;simp only [hf,Bool.not_true,false_eq_true,↓reduceIte,any_append,j9,k0,or_eq_true];left;left;right;exact and_eq_true_iff.mpr ⟨and_eq_true_iff.mpr ⟨a1,hb⟩,h2⟩
   . obtain ⟨hb,h3⟩:=f7 h3;simp only [k3] at hb;rw [c0] at h3;obtain ⟨z,h3⟩:=f7 h3;obtain ⟨hf,h3⟩:=f7 h3
     rw [c0,c0] at h3;(first | unfold i4 at h3 | unfold i5 at h3);simp only [c0,j5,j8] at h3;simp only [hf,Bool.not_true,false_eq_true,↓reduceIte,any_append,j9,k0,or_eq_true];left;right;exact and_eq_true_iff.mpr ⟨and_eq_true_iff.mpr ⟨z,hb⟩,h3⟩
   . rw [c0] at h4;obtain ⟨r,h4⟩:=f7 h4;obtain ⟨hf,h4⟩:=f7 h4
     rw [c0,c0] at h4;(first | unfold i4 at h4 | unfold i5 at h4);simp only [c0,j5,j8] at h4;simp only [hf,Bool.not_true,false_eq_true,↓reduceIte,any_append,j9,k0,or_eq_true];right;rw [and_eq_true];refine ⟨r,?_⟩
     cases hc:beq (succ (succ sz)) e
     . simp only [hc,false_eq_true,↓reduceIte] at h4 ⊢;exact h4
     . simp only [hc,↓reduceIte] at h4 ⊢;obtain ⟨aa,h4⟩:=f7 h4;exact and_eq_true_iff.mpr ⟨aa,h4⟩)
 unfold I2;exact U7 m q f e sz ls pz k ws _ _
  (fun a b n o i hws j h=>p false a b n o i hws j (by simpa only [y5,c0,false_eq_true,↓reduceIte] using h))
  (fun a b n o i hws j h=>p true a b n o i hws j (by simpa only [y5,c0,↓reduceIte] using h))
theorem Tk (i target k j f k2:ℕ) (p:Bool×h7) :
  j2 i target k j f (succ (succ (succ k2))) p.1 p.2.ls p.2.pz p.2.ws=true ->
   (r9 target p.2.ws||(q9 i j f (succ (succ k2)) p).any
    (fun q=>j2 i target k j f (succ (succ k2)) q.1 q.2.ls q.2.pz q.2.ws))=true:=by
 cases hnb:p.1
 . unfold j2 q9
   simp only [hnb,false_eq_true,↓reduceIte,Bool.not_false,Bool.true_or,M3];unfold N3;simp only [c0,d8,N6,l5,or_eq_true];intro h
   rcases h with hg | e
   . exact Or.inl hg
   . right
     obtain ⟨m,e⟩:=f7 e;obtain ⟨l,e⟩:=f7 e;simp only [l,↓reduceIte,List.any_map,Function.comp_def]
     cases hsz:beq (g4 p.2.ws) (succ (succ (succ (succ k2))))
     . rw [hsz] at e
       have s:g4 p.2.ws<=succ (succ (succ k2)):=by
        have h1:=Nat.ble_eq.mp m;have hne:g4 p.2.ws≠succ (succ (succ (succ k2))):=fun he=>by
         rw [Nat.beq_eq.mpr he] at hsz;cases hsz
        omega
       rw [Co i j f (succ (succ (succ k2))) (g4 p.2.ws) p.2.ls p.2.pz _ p.2.ws s] at e;exact e
     . rw [hsz] at e
       rw [Nat.beq_eq.mp hsz];rw [M4 i j f (succ (succ (succ k2))) p.2.ls p.2.pz _ p.2.ws] at e;exact e
 . unfold j2 q9
   simp only [hnb,↓reduceIte,Bool.not_true,Bool.false_or,M3];unfold N7;simp only [c0,d8,N6,Dg,Dc,l5,or_eq_true];intro h
   rcases h with hg | e
   . exact Or.inl hg
   . right
     obtain ⟨m,e⟩:=f7 e;have hle_all:g4 p.2.ws<=succ (succ (succ (succ k2))):=Nat.ble_eq.mp m
     cases hszT:beq (g4 p.2.ws) (succ (succ (succ (succ k2))))
     . rw [hszT] at e
       simp only [hszT,↓reduceIte,false_eq_true,any_append,List.any_map,Function.comp_def,or_eq_true];have hneT:g4 p.2.ws≠succ (succ (succ (succ k2))):=fun he=>by
        rw [Nat.beq_eq.mpr he] at hszT;cases hszT
       cases hsz0:beq (g4 p.2.ws) (succ (succ (succ k2)))
       . rw [hsz0] at e
         have hne0:g4 p.2.ws≠succ (succ (succ k2)):=fun he=>by
          rw [Nat.beq_eq.mpr he] at hsz0;cases hsz0
         cases hsz1:beq (succ (g4 p.2.ws)) (succ (succ (succ k2)))
         . rw [hsz1] at e
           rw [or_eq_true] at e;have hne1:succ (g4 p.2.ws)≠succ (succ (succ k2)):=fun he=>by
            rw [Nat.beq_eq.mpr he] at hsz1;cases hsz1
           have r:succ (g4 p.2.ws) < succ (succ (succ k2)):=by omega
           rcases e with hb | hu
           . left;exact Tx i j f (succ (succ (succ k2))) (g4 p.2.ws) p.2.ls p.2.pz _ p.2.ws r hb
           . right;exact U8 i j f (c7 false p.2.ws) (succ (succ (succ k2))) (g4 p.2.ws) p.2.ls p.2.pz true _ p.2.ws (by omega) (Nat.ble_eq.mpr (by omega)).symm p.2.ws [] hu
         . rw [hsz1] at e
           rw [or_eq_true] at e;have n:succ (g4 p.2.ws)=succ (succ (succ k2)):=Nat.beq_eq.mp hsz1
           rcases e with hb | hu
           . left;exact Tw i j f (succ (succ (succ k2))) (g4 p.2.ws) p.2.ls p.2.pz _ p.2.ws n (by simpa [l5] using hb)
           . right;exact U8 i j f (c7 false p.2.ws) (succ (succ (succ k2))) (g4 p.2.ws) p.2.ls p.2.pz true _ p.2.ws (by omega) (Nat.ble_eq.mpr (by omega)).symm p.2.ws [] hu
       . rw [hsz0] at e
         rw [or_eq_true] at e;have o:g4 p.2.ws=succ (succ (succ k2)):=Nat.beq_eq.mp hsz0
         rcases e with hb | hu
         . left;rw [o];exact Tv i j f (succ (succ (succ k2))) p.2.ls p.2.pz _ p.2.ws hb
         . right
           have t:false=ble (succ (g4 p.2.ws)) (succ (succ (succ k2))):=by
            cases hb2:ble (succ (g4 p.2.ws)) (succ (succ (succ k2))) with
            | false=>rfl
            | true=>have:=Nat.ble_eq.mp hb2;omega
           exact U8 i j f (c7 false p.2.ws) (succ (succ (succ k2))) (g4 p.2.ws) p.2.ls p.2.pz false _ p.2.ws (by omega) t p.2.ws [] hu
     . rw [hszT] at e
       obtain ⟨l,e⟩:=f7 e;simp only [hszT,l,↓reduceIte,List.any_map,Function.comp_def];rw [Nat.beq_eq.mp hszT];rw [M4 i j f (succ (succ (succ k2))) p.2.ls p.2.pz _ p.2.ws] at e;exact e
theorem Bq (i target f l e k2:ℕ) (ps:List (Bool×h7))
  (k:ps.all (fun p=>!r9 target p.2.ws)=true)
  (j:(ps.flatMap (q9 i l e (succ (succ k2)))).all
   (fun q=>!j2 i target f l e (succ (succ k2)) q.1 q.2.ls q.2.pz q.2.ws)=true) :
  ps.all (fun p=>!j2 i target f l e (succ (succ (succ k2))) p.1 p.2.ls p.2.pz p.2.ws)=true:=by
 rw [List.all_eq_true] at k j ⊢;intro p hp;have hg:r9 target p.2.ws=false:=by simpa using k p hp
 rw [Bool.not_eq_true']
 cases h:j2 i target f l e (succ (succ (succ k2))) p.1 p.2.ls p.2.pz p.2.ws
 . rfl
 . exfalso
   have m:=Tk i target f l e k2 p h;rw [hg,Bool.false_or,List.any_eq_true] at m;obtain ⟨q,hq,n⟩:=m;have hm:q ∈ ps.flatMap (q9 i l e (succ (succ k2))):=List.mem_flatMap.mpr ⟨p,hp,hq⟩
   have:=j q hm
   simp [n] at this
theorem Bv (h target f k e k2:ℕ) (rs:List h7)
  (j:rs.all (fun s=>!r9 target s.ws)=true)
  (i:(rs.flatMap (fun s=>q9 h k e (succ (succ k2)) (true,s))).all
   (fun q=>!j2 h target f k e (succ (succ k2)) q.1 q.2.ls q.2.pz q.2.ws)=true) :
  rs.all (fun s=>!j2 h target f k e (succ (succ (succ k2))) true s.ls s.pz s.ws)=true:=by
 have h1:=Bq h target f k e k2 (rs.map (fun s=>(true,s)))
  (by simpa [List.all_map,Function.comp] using j)
  (by simpa [List.flatMap_map,Function.comp] using i)
 simpa [List.all_map,Function.comp] using h1
def f1 (ws:List J):ℕ:=List.rec (motive:=fun _=>ℕ) 0 (fun x _ ih=>add x.c ih) ws
def u9 (h e f k:ℕ) (l:List J):Bool:=!l.isEmpty&&ble l.length (k+1)&&beq (land (sub f (f1 l)) e) e&&beq (c7 (!beq l.length (k+1)) l) h&&(if beq l.length k then p0 h l else true)
end FastEval
section Soundness
def H7 (x L:ℕ) (P:ℕ->Prop):Prop:=x < 64^L/\∀ l < L,b7 x l<=1/\(b7 x l=1->P l)
structure d9 (M:ℕ) (pairs:List (ℕ×ℕ)) (lanes:List (ℕ×ℕ)) (w:J):Prop where
 sub:w.tt&&&M=w.tt
 hlo:w.lo=p5 pairs w.tt
 hhi:w.hi=p4 pairs w.tt
 hs1:w.s1=w.lo^^^w.hi
 hs0:w.s0=w.lo&&&w.s1
 ha0:w.a0=w.s1^^^w.s0
 ha:H7 w.a lanes.length (fun l=>w.tt&&&(lanes.getD l (0,0)).1=0)
 hb:H7 w.b lanes.length (fun l=>w.tt&&&(lanes.getD l (0,0)).1=(lanes.getD l (0,0)).1)
 hc:w.c=w.a|||w.b
 hnc:w.nc=m1 lanes.length^^^w.c
lemma l8 {M:ℕ} {pairs:List (ℕ×ℕ)} {lanes:List (ℕ×ℕ)} {w:J}
  (hw:d9 M pairs lanes w) :
  H7 w.c lanes.length (fun l=>f2 (lanes.getD l (0,0)).1 w.tt=true):=by
 refine ⟨hw.hc ▸ q4 hw.ha.1 hw.hb.1,fun l hl=>?_⟩;rw [hw.hc,n3];have ⟨i,h⟩:=hw.ha.2 l hl;have ⟨f,e⟩:=hw.hb.2 l hl;obtain ⟨h1,h2⟩:=W1 i f;refine ⟨h1,fun he=>(r6 _ _).mpr ?_⟩
 rcases h2 he with ha | hb
 . exact Or.inl (h ha)
 . exact Or.inr (e hb)
lemma m0 {M:ℕ} {pairs:List (ℕ×ℕ)} {lanes:List (ℕ×ℕ)} {w:J}
  (hw:d9 M pairs lanes w) (r:ℕ) :
  w.s0.testBit r=if h:r < pairs.length then (w.tt.testBit pairs[r].1&&!w.tt.testBit pairs[r].2) else false:=by
 rw [hw.hs0,hw.hs1,hw.hlo,hw.hhi,Nat.testBit_land,Nat.testBit_xor,q6,q5];split_ifs with hr
 . cases w.tt.testBit pairs[r].1 <;> cases w.tt.testBit pairs[r].2 <;> rfl
 . rfl
lemma l7 {M:ℕ} {pairs:List (ℕ×ℕ)} {lanes:List (ℕ×ℕ)} {w:J}
  (hw:d9 M pairs lanes w) (r:ℕ) :
  w.s1.testBit r=if h:r < pairs.length then (w.tt.testBit pairs[r].1 != w.tt.testBit pairs[r].2) else false:=by
 rw [hw.hs1,hw.hlo,hw.hhi,Nat.testBit_xor,q6,q5];split_ifs with hr
 . cases w.tt.testBit pairs[r].1 <;> cases w.tt.testBit pairs[r].2 <;> rfl
 . rfl
lemma t6 {M:ℕ} {pairs:List (ℕ×ℕ)} {lanes:List (ℕ×ℕ)} {w:J}
  (hw:d9 M pairs lanes w) (r:ℕ) :
  w.a0.testBit r=if h:r < pairs.length then (!w.tt.testBit pairs[r].1&&w.tt.testBit pairs[r].2) else false:=by
 rw [hw.ha0,hw.hs0,hw.hs1,hw.hlo,hw.hhi,Nat.testBit_xor,Nat.testBit_land,Nat.testBit_xor,q6,q5];split_ifs with hr
 . cases w.tt.testBit pairs[r].1 <;> cases w.tt.testBit pairs[r].2 <;> rfl
 . rfl
lemma Sl {M:ℕ} {pairs:List (ℕ×ℕ)} {lanes:List (ℕ×ℕ)} {w:J}
  (hw:d9 M pairs lanes w):w.s0|||w.a0=w.s1:=by
 rw [hw.ha0,hw.hs0];apply Nat.eq_of_testBit_eq;intro r;simp only [Nat.testBit_lor,Nat.testBit_xor,Nat.testBit_land]
 cases w.lo.testBit r <;> cases w.s1.testBit r <;> rfl
lemma Ul {M:ℕ} {pairs:List (ℕ×ℕ)} {lanes:List (ℕ×ℕ)} {a b:J}
  (ha:d9 M pairs lanes a) (hb:d9 M pairs lanes b) :
  let tt:=a.tt&&&b.tt
  let lo:=a.lo&&&b.lo
  let hi:=a.hi&&&b.hi
  let s1:=lo^^^hi
  let s0:=lo&&&s1
  let a0:=s1^^^s0
  let xa:=a.a|||b.a
  let xb:=a.b&&&b.b
  let xc:=xa|||xb
  d9 M pairs lanes ⟨tt,lo,hi,s0,s1,a0,xa,xb,xc,m1 lanes.length^^^xc⟩:=by
 refine ⟨?_,?_,?_,rfl,rfl,rfl,?_,?_,rfl,rfl⟩
 . rw [q0,ha.sub,hb.sub]
 . rw [ha.hlo,hb.hlo,Uh]
 . rw [ha.hhi,hb.hhi,Uf]
 . refine ⟨q4 ha.ha.1 hb.ha.1,fun l hl=>?_⟩
   rw [n3];have ⟨u1,uP⟩:=ha.ha.2 l hl;have ⟨v1,vP⟩:=hb.ha.2 l hl;obtain ⟨h1,h2⟩:=W1 u1 v1;refine ⟨h1,fun he=>?_⟩;dsimp only;rw [q0]
   rcases h2 he with h | h
   . rw [uP h,Nat.zero_and]
   . rw [vP h,Nat.and_zero]
 . refine ⟨r4 ha.hb.1,fun l hl=>?_⟩
   rw [r7];have ⟨u1,uP⟩:=ha.hb.2 l hl;have ⟨v1,vP⟩:=hb.hb.2 l hl;obtain ⟨h1,h2⟩:=N5 u1 v1;refine ⟨h1,fun he=>?_⟩;dsimp only;rw [q0,uP (h2 he).1,vP (h2 he).2,Nat.and_self]
lemma Uq {M:ℕ} {pairs:List (ℕ×ℕ)} {lanes:List (ℕ×ℕ)} {a b:J}
  (ha:d9 M pairs lanes a) (hb:d9 M pairs lanes b) :
  let tt:=a.tt|||b.tt
  let lo:=a.lo|||b.lo
  let hi:=a.hi|||b.hi
  let s1:=lo^^^hi
  let s0:=lo&&&s1
  let a0:=s1^^^s0
  let xa:=a.a&&&b.a
  let xb:=a.b|||b.b
  let xc:=xa|||xb
  d9 M pairs lanes ⟨tt,lo,hi,s0,s1,a0,xa,xb,xc,m1 lanes.length^^^xc⟩:=by
 refine ⟨?_,?_,?_,rfl,rfl,rfl,?_,?_,rfl,rfl⟩
 . rw [q7,ha.sub,hb.sub]
 . rw [ha.hlo,hb.hlo,Uo]
 . rw [ha.hhi,hb.hhi,Un]
 . refine ⟨r4 ha.ha.1,fun l hl=>?_⟩
   rw [r7];have ⟨u1,uP⟩:=ha.ha.2 l hl;have ⟨v1,vP⟩:=hb.ha.2 l hl;obtain ⟨h1,h2⟩:=N5 u1 v1;refine ⟨h1,fun he=>?_⟩;dsimp only;rw [q7,uP (h2 he).1,vP (h2 he).2];rfl
 . refine ⟨q4 ha.hb.1 hb.hb.1,fun l hl=>?_⟩
   rw [n3];have ⟨u1,uP⟩:=ha.hb.2 l hl;have ⟨v1,vP⟩:=hb.hb.2 l hl;obtain ⟨h1,h2⟩:=W1 u1 v1;refine ⟨h1,fun he=>?_⟩;dsimp only;rw [q7]
   rcases h2 he with h | h
   . rw [uP h,Nat.or_comm,x9 (by rw [Nat.and_assoc,Nat.and_self])]
   . rw [vP h,x9 (by rw [Nat.and_assoc,Nat.and_self])]
lemma Um {M:ℕ} {pairs:List (ℕ×ℕ)} {lanes:List (ℕ×ℕ)} {a:J}
  (i:∀ pq ∈ pairs,M.testBit pq.1=true/\M.testBit pq.2=true)
  (e:∀ p ∈ lanes,p.1&&&M=p.1)
  (ha:d9 M pairs lanes a) :
  let m60:=2^pairs.length - 1
  let lo:=m60^^^a.lo
  let hi:=m60^^^a.hi
  d9 M pairs lanes ⟨M^^^a.tt,lo,hi,a.a0,a.s1,a.s0,a.b,a.a,a.c,a.nc⟩:=by
 refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
 . apply Nat.eq_of_testBit_eq;intro r
   have hsub:=congrArg (fun n=>n.testBit r) ha.sub;simp only [Nat.testBit_land,Nat.testBit_xor] at hsub ⊢;revert hsub;cases M.testBit r <;> cases a.tt.testBit r <;> simp
 . rw [ha.hlo,Ui (fun pq h=>(i pq h).1)]
 . rw [ha.hhi,Ug (fun pq h=>(i pq h).2)]
 . rw [ha.hs1]
   apply Nat.eq_of_testBit_eq;intro r;simp only [Nat.testBit_xor]
   cases (2^pairs.length - 1).testBit r <;> cases a.lo.testBit r <;> cases a.hi.testBit r <;> rfl
 . rw [ha.ha0,ha.hs0,ha.hs1,ha.hlo,ha.hhi]
   apply Nat.eq_of_testBit_eq;intro r;simp only [Nat.testBit_land,Nat.testBit_xor,Nat.testBit_two_pow_sub_one,q6,q5]
   by_cases hr:r < pairs.length
   . simp only [hr,↓reduceDIte,decide_true]
     cases a.tt.testBit pairs[r].1 <;> cases a.tt.testBit pairs[r].2 <;> rfl
   . simp [hr]
 . rw [ha.ha0]
   apply Nat.eq_of_testBit_eq;intro r;simp only [Nat.testBit_xor]
   cases a.s1.testBit r <;> cases a.s0.testBit r <;> rfl
 . refine ⟨ha.hb.1,fun l hl=>?_⟩
   obtain ⟨h1,hP⟩:=ha.hb.2 l hl;refine ⟨h1,fun he=>?_⟩;have f:lanes.getD l (0,0) ∈ lanes:=by
    rw [List.getD_eq_getElem?_getD,List.getElem?_eq_getElem hl];exact List.getElem_mem hl
   dsimp only;rw [G6 (e _ f),hP he,Nat.xor_self]
 . refine ⟨ha.ha.1,fun l hl=>?_⟩
   obtain ⟨h1,hP⟩:=ha.ha.2 l hl;refine ⟨h1,fun he=>?_⟩;have f:lanes.getD l (0,0) ∈ lanes:=by
    rw [List.getD_eq_getElem?_getD,List.getElem?_eq_getElem hl];exact List.getElem_mem hl
   dsimp only;rw [G6 (e _ f),hP he,Nat.xor_zero]
 . rw [ha.hc,Nat.or_comm]
 . exact ha.hnc
lemma Sx {M:ℕ} {pairs:List (ℕ×ℕ)} {lanes:List (ℕ×ℕ)} {a b:J} {pz:ℕ}
  (s:∀ p ∈ lanes,p.1≠0)
  (ha:d9 M pairs lanes a) (hb:d9 M pairs lanes b)
  (i:pz < 64^lanes.length)
  (f:∀ l < lanes.length,32<=b7 pz l)
  (q:∀ l < lanes.length,b7 pz l<=62)
  (m:Bool) :
  (if m then sub pz (lor (land a.b b.nc) (land b.b a.nc))
   else sub pz (lor (land a.a b.nc) (land b.a a.nc))) =
  (pz+(a.c&&&b.c)) - ((if m then a.a&&&b.a else a.a|||b.a)|||(if m then a.b|||b.b else a.b&&&b.b)):=by
 have j:∀ (w:J),d9 M pairs lanes w->∀ l < lanes.length,¬(b7 w.a l=1/\b7 w.b l=1):=by
  intro w hw l hl ⟨h1,h2⟩;have v:lanes.getD l (0,0) ∈ lanes:=by
   rw [List.getD_eq_getElem?_getD,List.getElem?_eq_getElem hl];exact List.getElem_mem hl
  have h0:=(hw.ha.2 l hl).2 h1;have hM:=(hw.hb.2 l hl).2 h2;exact s _ v (hM.symm.trans h0)
 have hnc_lt_a:a.nc < 64^lanes.length:=ha.hnc ▸ Cr (U0 _) (l8 ha).1;have hnc_lt_b:b.nc < 64^lanes.length:=hb.hnc ▸ Cr (U0 _) (l8 hb).1;have r:a.c < 64^lanes.length:=(l8 ha).1;have hbc_lt:b.c < 64^lanes.length:=(l8 hb).1;have hadd:=T0 lanes.length pz (a.c&&&b.c) i (r4 r) (fun l hl=>by
  rw [r7];have:=q l hl;have:=((l8 ha).2 l hl).1;have:=((l8 hb).2 l hl).1
  have:=(N5 (by omega:b7 a.c l<=1) (by omega:b7 b.c l<=1)).1;omega)
 cases m <;> simp only [↓reduceIte,false_eq_true,h9,i0]
 . set d:=(a.a&&&b.nc)|||(b.a&&&a.nc)
   set zc:=(a.a|||b.a)|||(a.b&&&b.b)
   have k:d < 64^lanes.length:=q4 (r4 ha.ha.1) (r4 hb.ha.1);have h:zc < 64^lanes.length:=q4 (q4 ha.ha.1 hb.ha.1) (r4 ha.hb.1);have e:∀ l < lanes.length,b7 d l<=1/\b7 d l+b7 (a.c&&&b.c) l=b7 zc l:=by
    intro l hl;have h1:=(ha.ha.2 l hl).1;have h2:=(ha.hb.2 l hl).1;have h3:=(hb.ha.2 l hl).1;have h4:=(hb.hb.2 l hl).1;have h5:=j a ha l hl;have h6:=j b hb l hl;have hbit:=Sn h1 h2 h3 h4 h5 h6;have o:b7 a.nc l=1^^^(b7 a.a l|||b7 a.b l):=by
     rw [ha.hnc,ha.hc,G9,F8 _ _ hl,n3]
    have n:b7 b.nc l=1^^^(b7 b.a l|||b7 b.b l):=by
     rw [hb.hnc,hb.hc,G9,F8 _ _ hl,n3]
    have u:b7 a.c l=b7 a.a l|||b7 a.b l:=by rw [ha.hc,n3]
    have t:b7 b.c l=b7 b.a l|||b7 b.b l:=by rw [hb.hc,n3]
    simpa [d,zc,n3,r7,o,n,u,t] using hbit
   have hsub1:=k4 lanes.length pz d i k (fun l hl=>by
    have:=f l hl;have:=(e l hl).1;omega)
   have hsub2:=k4 lanes.length (pz+(a.c&&&b.c)) zc hadd.1 h (fun l hl=>by
    rw [hadd.2 l hl];have:=f l hl;have:=(e l hl).1;have:=(e l hl).2;omega)
   exact Cd lanes.length _ _ hsub1.1 hsub2.1 (fun l hl=>by
    change b7 (pz - d) l=b7 (pz+(a.c&&&b.c) - zc) l;rw [hsub1.2 l hl,hsub2.2 l hl,hadd.2 l hl]
    have:=f l hl;have:=(e l hl).1;have:=(e l hl).2;omega)
 . set d:=(a.b&&&b.nc)|||(b.b&&&a.nc)
   set zc:=(a.a&&&b.a)|||(a.b|||b.b)
   have k:d < 64^lanes.length:=q4 (r4 ha.hb.1) (r4 hb.hb.1);have h:zc < 64^lanes.length:=q4 (r4 ha.ha.1) (q4 ha.hb.1 hb.hb.1);have e:∀ l < lanes.length,b7 d l<=1/\b7 d l+b7 (a.c&&&b.c) l=b7 zc l:=by
    intro l hl;have h1:=(ha.ha.2 l hl).1;have h2:=(ha.hb.2 l hl).1;have h3:=(hb.ha.2 l hl).1;have h4:=(hb.hb.2 l hl).1;have h5:=j a ha l hl;have h6:=j b hb l hl;have hbit:=Sv h1 h2 h3 h4 h5 h6;have o:b7 a.nc l=1^^^(b7 a.a l|||b7 a.b l):=by
     rw [ha.hnc,ha.hc,G9,F8 _ _ hl,n3]
    have n:b7 b.nc l=1^^^(b7 b.a l|||b7 b.b l):=by
     rw [hb.hnc,hb.hc,G9,F8 _ _ hl,n3]
    have u:b7 a.c l=b7 a.a l|||b7 a.b l:=by rw [ha.hc,n3]
    have t:b7 b.c l=b7 b.a l|||b7 b.b l:=by rw [hb.hc,n3]
    simpa [d,zc,n3,r7,o,n,u,t] using hbit
   have hsub1:=k4 lanes.length pz d i k (fun l hl=>by
    have:=f l hl;have:=(e l hl).1;omega)
   have hsub2:=k4 lanes.length (pz+(a.c&&&b.c)) zc hadd.1 h (fun l hl=>by
    rw [hadd.2 l hl];have:=f l hl;have:=(e l hl).1;have:=(e l hl).2;omega)
   exact Cd lanes.length _ _ hsub1.1 hsub2.1 (fun l hl=>by
    change b7 (pz - d) l=b7 (pz+(a.c&&&b.c) - zc) l;rw [hsub1.2 l hl,hsub2.2 l hl,hadd.2 l hl]
    have:=f l hl;have:=(e l hl).1;have:=(e l hl).2;omega)
lemma Qr {M:ℕ} {pairs:List (ℕ×ℕ)} {lanes:List (ℕ×ℕ)} {a b:J}
  (ha:d9 M pairs lanes a) (hb:d9 M pairs lanes b) (e:Bool) :
  ∀ l < lanes.length,
   let za:=if e then a.a&&&b.a else a.a|||b.a
   let zb:=if e then a.b|||b.b else a.b&&&b.b
   let zc:=za|||zb
   b7 (a.c&&&b.c) l<=b7 zc l:=by
 intro l hl;have h1:=(ha.ha.2 l hl).1;have h2:=(ha.hb.2 l hl).1;have h3:=(hb.ha.2 l hl).1;have h4:=(hb.hb.2 l hl).1;rw [ha.hc,hb.hc]
 cases e <;> simp only [↓reduceIte,false_eq_true,r7,n3]
 . exact Rh h1 h2 h3 h4
 . exact Rr h1 h2 h3 h4
lemma Ub (M p q a b z:ℕ) (hz:z ∈ e5 M a b)
  (hd:z.testBit p≠z.testBit q) :
  a.testBit p≠a.testBit q\/b.testBit p≠b.testBit q:=by
 simp only [e5,Finset.mem_filter,Finset.mem_insert,Finset.mem_singleton] at hz
 rcases hz.1 with rfl | rfl <;> revert hd <;>
  simp only [Nat.testBit_land,Nat.testBit_lor] <;>
  cases a.testBit p <;> cases a.testBit q <;> cases b.testBit p <;> cases b.testBit q <;> simp
lemma Uk (M p q:ℕ) (hp:M.testBit p=true) (hq:M.testBit q=true)
  (a z:ℕ) (hz:z ∈ f4 M a) (hd:z.testBit p≠z.testBit q) :
  a.testBit p≠a.testBit q:=by
 simp only [f4,Finset.mem_filter,Finset.mem_singleton] at hz
 rcases hz with ⟨rfl,_⟩
 revert hd;simp only [Nat.testBit_xor,hp,hq]
 cases a.testBit p <;> cases a.testBit q <;> simp
lemma C9 (M p q a b z:ℕ) (hz:z ∈ e5 M a b)
  (hd:z.testBit p=true/\z.testBit q=false) :
  (a.testBit p=true/\a.testBit q=false)\/(b.testBit p=true/\b.testBit q=false):=by
 simp only [e5,Finset.mem_filter,Finset.mem_insert,Finset.mem_singleton] at hz
 rcases hz.1 with rfl | rfl <;> revert hd <;>
  simp only [Nat.testBit_land,Nat.testBit_lor] <;>
  cases a.testBit p <;> cases a.testBit q <;> cases b.testBit p <;> cases b.testBit q <;> simp
lemma Tr (M p q a b z:ℕ) (hz:z ∈ e5 M a b)
  (hd:z.testBit p=false/\z.testBit q=true) :
  (a.testBit p=false/\a.testBit q=true)\/(b.testBit p=false/\b.testBit q=true):=by
 simp only [e5,Finset.mem_filter,Finset.mem_insert,Finset.mem_singleton] at hz
 rcases hz.1 with rfl | rfl <;> revert hd <;>
  simp only [Nat.testBit_land,Nat.testBit_lor] <;>
  cases a.testBit p <;> cases a.testBit q <;> cases b.testBit p <;> cases b.testBit q <;> simp
lemma C3 {M target:ℕ} {pairs:List (ℕ×ℕ)} {lanes:List (ℕ×ℕ)}
  (hp:∀ pq ∈ pairs,M.testBit pq.1=true/\target.testBit pq.1=true /\
            M.testBit pq.2=true/\target.testBit pq.2=false)
  {nu:ℕ} {zs:List ℕ} {ws:List J} (f:∀ w ∈ ws,d9 M pairs lanes w)
  (h:i3 (e5 M) (f4 M) target nu zs (ws.map J.tt).toFinset) :
  c7 true ws=2^pairs.length - 1:=by
 apply Nat.eq_of_testBit_eq;intro r;rw [k8,Nat.testBit_two_pow_sub_one]
 by_cases hr:r < pairs.length
 . simp only [hr,decide_true,List.any_eq_true]
   have hpr:=hp _ (List.getElem_mem hr);have i:target.testBit pairs[r].1≠target.testBit pairs[r].2:=by simp [hpr.2.1,hpr.2.2.2]
   obtain ⟨t,ht,hd⟩:=Qh (fun w=>w.testBit pairs[r].1≠w.testBit pairs[r].2)
    i (Ub M pairs[r].1 pairs[r].2) (Uk M pairs[r].1 pairs[r].2 hpr.1 hpr.2.2.1) h
   obtain ⟨w,hw,rfl⟩:=mem_map.mp (List.mem_toFinset.mp ht);refine ⟨w,hw,?_⟩;change w.s1.testBit r=true;rw [l7 (f w hw)];simp [hr,hd]
 . simp only [hr,decide_false]
   cases h1:ws.any (fun w=>(e3 true w).testBit r)
   . rfl
   . exfalso;obtain ⟨w,hw,e⟩:=List.any_eq_true.mp h1
     change w.s1.testBit r=true at e;rw [l7 (f w hw)] at e;simp [hr] at e
lemma T5 {M target:ℕ} {pairs:List (ℕ×ℕ)} {lanes:List (ℕ×ℕ)}
  (hp:∀ pq ∈ pairs,M.testBit pq.1=true/\target.testBit pq.1=true /\
            M.testBit pq.2=true/\target.testBit pq.2=false)
  {zs:List ℕ} {ws:List J} (f:∀ w ∈ ws,d9 M pairs lanes w)
  (h:i3 (e5 M) (f4 M) target 0 zs (ws.map J.tt).toFinset) :
  c7 false ws=2^pairs.length - 1:=by
 apply Nat.eq_of_testBit_eq;intro r;rw [k8,Nat.testBit_two_pow_sub_one]
 by_cases hr:r < pairs.length
 . simp only [hr,decide_true,List.any_eq_true]
   have hpr:=hp _ (List.getElem_mem hr);have i:target.testBit pairs[r].1=true/\target.testBit pairs[r].2=false:=⟨hpr.2.1,hpr.2.2.2⟩;obtain ⟨t,ht,hd⟩:=Qi (fun w=>w.testBit pairs[r].1=true/\w.testBit pairs[r].2=false)
    i (C9 M pairs[r].1 pairs[r].2) h
   obtain ⟨w,hw,rfl⟩:=mem_map.mp (List.mem_toFinset.mp ht);refine ⟨w,hw,?_⟩;change w.s0.testBit r=true;rw [m0 (f w hw)];simp [hr,hd.1,hd.2]
 . simp only [hr,decide_false]
   cases h1:ws.any (fun w=>(e3 false w).testBit r)
   . rfl
   . exfalso;obtain ⟨w,hw,e⟩:=List.any_eq_true.mp h1
     change w.s0.testBit r=true at e;rw [m0 (f w hw)] at e;simp [hr] at e
lemma A6 {M target:ℕ} {pairs:List (ℕ×ℕ)} {lanes:List (ℕ×ℕ)}
  (hp:∀ pq ∈ pairs,M.testBit pq.1=true/\target.testBit pq.1=true /\
            M.testBit pq.2=true/\target.testBit pq.2=false)
  {k nu:ℕ} {zs:List ℕ} {ws:List J} (j:(ws.map J.tt).Nodup)
  (i:∀ w ∈ ws,d9 M pairs lanes w)
  (h:i3 (e5 M) (f4 M) target nu zs (ws.map J.tt).toFinset)
  (hle:zs.length<=k) (hc:ws.length=k+1) :
  c7 false ws=2^pairs.length - 1:=by
 have hcard_le:=m7 h;rw [List.toFinset_card_of_nodup j,List.length_map,hc] at hcard_le;have f:zs.length=k:=by omega
 apply Nat.eq_of_testBit_eq;intro r;rw [k8,Nat.testBit_two_pow_sub_one]
 by_cases hr:r < pairs.length
 . simp only [hr,decide_true,List.any_eq_true]
   have hpr:=hp _ (List.getElem_mem hr);have l:target.testBit pairs[r].1=true/\target.testBit pairs[r].2=false:=⟨hpr.2.1,hpr.2.2.2⟩;obtain ⟨t,ht,hd⟩:=T4 (fun w=>w.testBit pairs[r].1=true/\w.testBit pairs[r].2=false)
    l (C9 M pairs[r].1 pairs[r].2) h (by rw [List.toFinset_card_of_nodup j,List.length_map,hc,f])
   obtain ⟨w,hw,rfl⟩:=mem_map.mp (List.mem_toFinset.mp ht);refine ⟨w,hw,?_⟩;change w.s0.testBit r=true;rw [m0 (i w hw)];simp [hr,hd.1,hd.2]
 . simp only [hr,decide_false]
   cases h1:ws.any (fun w=>(e3 false w).testBit r)
   . rfl
   . exfalso;obtain ⟨w,hw,e⟩:=List.any_eq_true.mp h1
     change w.s0.testBit r=true at e;rw [m0 (i w hw)] at e;simp [hr] at e
theorem S7 {M target:ℕ} {pairs:List (ℕ×ℕ)}
  (hp:∀ pq ∈ pairs,M.testBit pq.1=true/\target.testBit pq.1=true /\
            M.testBit pq.2=true/\target.testBit pq.2=false) :
  ∀ (zs:List ℕ) (nu:ℕ) (s:Finset ℕ),i3 (e5 M) (f4 M) target nu zs s->s.card=zs.length ->
  ∃ R S:Finset ℕ,R ⊆ s/\S ⊆ s/\Disjoint R S /\
   ∀ r (hr:r < pairs.length),
    (∃ w ∈ R,w.testBit pairs[r].1=true/\w.testBit pairs[r].2=false) \/
    (∃ w ∈ S,w.testBit pairs[r].1=false/\w.testBit pairs[r].2=true):=by
 intro zs;induction zs with
 | nil=>intro nu s h hc;change s={target} at h;simp [h] at hc
 | cons z zs ih =>
  intro nu s ah hc
  rcases ah with ⟨s',⟨⟨A,rest,⟨a,b,aj,rfl,hz⟩,n,hs,rfl⟩,q⟩ |
            ⟨_,⟨A,rest,⟨a,rfl,hz⟩,n,hs,rfl⟩,q⟩⟩
  . have p:z ∉ rest:=fun hm=>n (hs ▸ Finset.mem_union_right _ hm)
    have htcard:=m7 q;rw [Finset.card_insert_of_notMem p] at htcard;have hs':s=insert a (insert b rest):=by rw [hs];ext x;simp
    by_cases k:a ∈ rest\/b ∈ rest
    . have hrc:rest.card ≥ zs.length:=by
       rw [hs'] at hc;simp only [length_cons] at hc
       rcases k with ha' | hb'
       . rw [Finset.insert_comm,Finset.insert_eq_of_mem ha'] at hc
         have:=Finset.card_insert_le b rest;omega
       . rw [Finset.insert_eq_of_mem hb'] at hc
         have:=Finset.card_insert_le a rest;omega
      have j:(insert z rest).card=zs.length+1:=by
       rw [Finset.card_insert_of_notMem p];omega
      refine ⟨s,∅,Finset.Subset.refl _,Finset.empty_subset _,Finset.disjoint_empty_right _,fun r hr=>?_⟩;have hpr:=hp _ (List.getElem_mem hr);obtain ⟨w,hw,hd⟩:=T4 (fun w=>w.testBit pairs[r].1=true/\w.testBit pairs[r].2=false)
       ⟨hpr.2.1,hpr.2.2.2⟩ (C9 M pairs[r].1 pairs[r].2) q j
      rcases Finset.mem_insert.mp hw with rfl | hw'
      . rcases C9 M pairs[r].1 pairs[r].2 a b w hz hd with h1 | h2
        . exact Or.inl ⟨a,hs' ▸ by simp,h1⟩
        . exact Or.inl ⟨b,hs' ▸ by simp,h2⟩
      . exact Or.inl ⟨w,hs' ▸ by simp [hw'],hd⟩
    . push Not at k;obtain ⟨i,m⟩:=k
      have ai:s.card=rest.card+2:=by
       rw [hs',Finset.card_insert_of_notMem (by simp [aj,i]),Finset.card_insert_of_notMem m]
      have j:(insert z rest).card=zs.length:=by
       rw [Finset.card_insert_of_notMem p];simp only [length_cons] at hc;omega
      obtain ⟨R',S',hR',hS',l,o⟩:=ih nu (insert z rest) q j;have y:R'.erase z ⊆ rest:=fun u hu =>
       (Finset.mem_insert.mp (hR' (Finset.mem_erase.mp hu).2)).resolve_left (Finset.mem_erase.mp hu).1
      have v:S'.erase z ⊆ rest:=fun u hu =>
       (Finset.mem_insert.mp (hS' (Finset.mem_erase.mp hu).2)).resolve_left (Finset.mem_erase.mp hu).1
      by_cases ab:z ∈ R'
      . have aa:z ∉ S':=Finset.disjoint_left.mp l ab
        have e:S' ⊆ rest:=fun u hu=>(Finset.mem_insert.mp (hS' hu)).resolve_left (fun he=>aa (he ▸ hu));refine ⟨insert a (insert b (R'.erase z)),S',
         hs' ▸ Finset.insert_subset_insert a (Finset.insert_subset_insert b y),
         e.trans (fun u hu=>hs' ▸ by simp [hu]),?_,fun r hr=>?_⟩
        . rw [Finset.disjoint_left];intro u hu ac
          rcases Finset.mem_insert.mp hu with rfl | af
          . exact i (e ac)
          . rcases Finset.mem_insert.mp af with rfl | ae
            . exact m (e ac)
            . exact Finset.disjoint_left.mp l (Finset.mem_erase.mp ae).2 ac
        . rcases o r hr with ⟨w,hw,a2⟩ | ⟨w,hw,a1⟩
          . by_cases t:w=z
            . subst t
              rcases C9 M pairs[r].1 pairs[r].2 a b w hz a2 with h1 | h2
              . exact Or.inl ⟨a,by simp,h1⟩
              . exact Or.inl ⟨b,by simp,h2⟩
            . exact Or.inl ⟨w,by simp [t,hw],a2⟩
          . exact Or.inr ⟨w,hw,a1⟩
      . by_cases aa:z ∈ S'
        . have f:R' ⊆ rest:=fun u hu=>(Finset.mem_insert.mp (hR' hu)).resolve_left (fun he=>ab (he ▸ hu))
          refine ⟨R',insert a (insert b (S'.erase z)),
           f.trans (fun u hu=>hs' ▸ by simp [hu]),
           hs' ▸ Finset.insert_subset_insert a (Finset.insert_subset_insert b v),?_,fun r hr=>?_⟩
          . rw [Finset.disjoint_right];intro u hu ad
            rcases Finset.mem_insert.mp hu with rfl | af
            . exact i (f ad)
            . rcases Finset.mem_insert.mp af with rfl | ae
              . exact m (f ad)
              . exact Finset.disjoint_right.mp l (Finset.mem_erase.mp ae).2 ad
          . rcases o r hr with ⟨w,hw,a2⟩ | ⟨w,hw,a1⟩
            . exact Or.inl ⟨w,hw,a2⟩
            . by_cases t:w=z
              . subst t
                rcases Tr M pairs[r].1 pairs[r].2 a b w hz a1 with h1 | h2
                . exact Or.inr ⟨a,by simp,h1⟩
                . exact Or.inr ⟨b,by simp,h2⟩
              . exact Or.inr ⟨w,by simp [t,hw],a1⟩
        . have f:R' ⊆ rest:=fun u hu=>(Finset.mem_insert.mp (hR' hu)).resolve_left (fun he=>ab (he ▸ hu))
          have e:S' ⊆ rest:=fun u hu=>(Finset.mem_insert.mp (hS' hu)).resolve_left (fun he=>aa (he ▸ hu));exact ⟨R',S',f.trans (fun u hu=>hs' ▸ by simp [hu]),e.trans (fun u hu=>hs' ▸ by simp [hu]),l,o⟩
  . have p:z ∉ rest:=fun hm=>n (hs ▸ Finset.mem_union_right _ hm)
    have htcard:=m7 q;rw [Finset.card_insert_of_notMem p] at htcard;have hs':s=insert a rest:=by rw [hs];ext x;simp
    have i:a ∉ rest:=by
     intro hm;rw [hs',Finset.insert_eq_of_mem hm] at hc;simp only [length_cons] at hc;omega
    have ai:s.card=rest.card+1:=by rw [hs',Finset.card_insert_of_notMem i]
    have j:(insert z rest).card=zs.length+1:=by
     rw [Finset.card_insert_of_notMem p];simp only [length_cons] at hc;omega
    have ag:z=M^^^a:=Finset.mem_singleton.mp (Finset.mem_filter.mp hz).1;refine ⟨rest,{a},fun u hu=>hs' ▸ by simp [hu],Finset.singleton_subset_iff.mpr (hs' ▸ by simp),
     Finset.disjoint_singleton_right.mpr i,fun r hr=>?_⟩
    have hpr:=hp _ (List.getElem_mem hr);obtain ⟨w,hw,hd⟩:=T4 (fun w=>w.testBit pairs[r].1=true/\w.testBit pairs[r].2=false)
     ⟨hpr.2.1,hpr.2.2.2⟩ (C9 M pairs[r].1 pairs[r].2) q j
    rcases Finset.mem_insert.mp hw with rfl | hw'
    . right;refine ⟨a,Finset.mem_singleton_self _,?_⟩
      rw [ag,Nat.testBit_xor,Nat.testBit_xor,hpr.1,hpr.2.2.1] at hd
      cases ha1:a.testBit pairs[r].1 <;> cases ha2:a.testBit pairs[r].2 <;> simp_all
    . exact Or.inl ⟨w,hw',hd⟩
lemma Bx {M:ℕ} {pairs:List (ℕ×ℕ)} {lanes:List (ℕ×ℕ)}
  (ws:List J) (j:∀ w ∈ ws,d9 M pairs lanes w)
  (R S:Finset ℕ)
  (hR:R ⊆ (ws.map J.tt).toFinset) (hS:S ⊆ (ws.map J.tt).toFinset) (l:Disjoint R S)
  (t:∀ r (hr:r < pairs.length),
   (∃ u ∈ R,u.testBit pairs[r].1=true/\u.testBit pairs[r].2=false) \/
   (∃ u ∈ S,u.testBit pairs[r].1=false/\u.testBit pairs[r].2=true)) :
  p0 (2^pairs.length - 1) ws=true:=by
 rw [V4,and_eq_true]
 set m60:=2^pairs.length - 1
 set once:=m60^^^g3 ws
 have q:∀ w ∈ ws,land once w.s0≠0->w.tt ∈ R:=by
  intro w hw s;have v:∃ r,(once&&&w.s0).testBit r=true:=by
   by_contra hno;push Not at hno
   apply s;apply Nat.eq_of_testBit_eq;intro r;have h0:(once&&&w.s0).testBit r=false:=by cases hb:(once&&&w.s0).testBit r with | false=>rfl | true=>exact absurd hb (hno r)
   rw [h9,Nat.zero_testBit,h0]
  obtain ⟨r,e⟩:=v;rw [Nat.testBit_land,and_eq_true] at e;have hws0:=e.2;rw [m0 (j w hw)] at hws0;split_ifs at hws0 with hr;rw [and_eq_true,Bool.not_eq_true'] at hws0;have h:w.s1.testBit r=true:=by rw [l7 (j w hw)];simp [hr,hws0.1,hws0.2]
  have i:(g3 ws).testBit r=false:=by
   have ho:=e.1;simp only [once,m60,Nat.testBit_xor,Nat.testBit_two_pow_sub_one,hr,decide_true] at ho
   cases hd:(g3 ws).testBit r <;> simp [hd] at ho ⊢
  rcases t r hr with ⟨u,hu,f,k⟩ | ⟨u,hu,f,k⟩
  . obtain ⟨w',hw',rfl⟩:=mem_map.mp (List.mem_toFinset.mp (hR hu))
    have hw'_s1:w'.s1.testBit r=true:=by rw [l7 (j w' hw')];simp [hr,f,k]
    have heq:=M0 ws r i w hw w' hw' h hw'_s1;exact heq ▸ hu
  . exfalso
    obtain ⟨w',hw',rfl⟩:=mem_map.mp (List.mem_toFinset.mp (hS hu));have hw'_s1:w'.s1.testBit r=true:=by rw [l7 (j w' hw')];simp [hr,f,k]
    have heq:=M0 ws r i w hw w' hw' h hw'_s1;rw [<- heq,hws0.1] at f;cases f
 have p:∀ w ∈ ws,land once w.a0≠0->w.tt ∈ S:=by
  intro w hw s;have v:∃ r,(once&&&w.a0).testBit r=true:=by
   by_contra hno;push Not at hno
   apply s;apply Nat.eq_of_testBit_eq;intro r;have h0:(once&&&w.a0).testBit r=false:=by cases hb:(once&&&w.a0).testBit r with | false=>rfl | true=>exact absurd hb (hno r)
   rw [h9,Nat.zero_testBit,h0]
  obtain ⟨r,e⟩:=v;rw [Nat.testBit_land,and_eq_true] at e;have hwa0:=e.2;rw [t6 (j w hw)] at hwa0;split_ifs at hwa0 with hr;rw [and_eq_true,Bool.not_eq_true'] at hwa0;have h:w.s1.testBit r=true:=by rw [l7 (j w hw)];simp [hr,hwa0.1,hwa0.2]
  have i:(g3 ws).testBit r=false:=by
   have ho:=e.1;simp only [once,m60,Nat.testBit_xor,Nat.testBit_two_pow_sub_one,hr,decide_true] at ho
   cases hd:(g3 ws).testBit r <;> simp [hd] at ho ⊢
  rcases t r hr with ⟨u,hu,f,k⟩ | ⟨u,hu,f,k⟩
  . exfalso
    obtain ⟨w',hw',rfl⟩:=mem_map.mp (List.mem_toFinset.mp (hR hu));have hw'_s1:w'.s1.testBit r=true:=by rw [l7 (j w' hw')];simp [hr,f,k]
    have heq:=M0 ws r i w hw w' hw' h hw'_s1;rw [<- heq,hwa0.1] at f;cases f
  . obtain ⟨w',hw',rfl⟩:=mem_map.mp (List.mem_toFinset.mp (hS hu))
    have hw'_s1:w'.s1.testBit r=true:=by rw [l7 (j w' hw')];simp [hr,f,k]
    have heq:=M0 ws r i w hw w' hw' h hw'_s1;exact heq ▸ hu
 constructor
 . rw [List.all_eq_true];intro w hw
   unfold D3;rw [or_eq_true]
   by_cases h1:land once w.s0=0
   . exact Or.inl (Nat.beq_eq.mpr h1)
   . right;apply Nat.beq_eq.mpr
     by_contra h2
     exact Finset.disjoint_left.mp l (q w hw h1) (p w hw h2)
 . rw [Nat.beq_eq];apply Nat.eq_of_testBit_eq;intro r
   rw [Rv,Nat.testBit_two_pow_sub_one]
   by_cases hr:r < pairs.length
   . simp only [hr,decide_true,List.any_eq_true]
     rcases t r hr with ⟨u,hu,f,k⟩ | ⟨u,hu,f,k⟩
     . obtain ⟨w,hw,rfl⟩:=mem_map.mp (List.mem_toFinset.mp (hR hu))
       refine ⟨w,hw,?_⟩;have m:beq (land once w.a0) 0=true:=Nat.beq_eq.mpr (by
        by_contra s;exact Finset.disjoint_left.mp l hu (p w hw s))
       unfold w7;simp only [m,↓reduceIte]
       by_cases n:beq (land once w.s0) 0=true
       . simp only [n,↓reduceIte];rw [l7 (j w hw)];simp [hr,f,k]
       . simp only [n,false_eq_true,↓reduceIte];rw [m0 (j w hw)];simp [hr,f,k]
     . obtain ⟨w,hw,rfl⟩:=mem_map.mp (List.mem_toFinset.mp (hS hu))
       refine ⟨w,hw,?_⟩;have n:beq (land once w.s0) 0=true:=Nat.beq_eq.mpr (by
        by_contra s;exact Finset.disjoint_right.mp l hu (q w hw s))
       unfold w7;simp only [n,↓reduceIte]
       by_cases m:beq (land once w.a0) 0=true
       . simp only [m,↓reduceIte];rw [l7 (j w hw)];simp [hr,f,k]
       . simp only [m,false_eq_true,↓reduceIte];rw [t6 (j w hw)];simp [hr,f,k]
   . simp only [hr,decide_false]
     cases ha:ws.any (fun w=>(w7 once w).testBit r)
     . rfl
     . exfalso;obtain ⟨w,hw,o⟩:=List.any_eq_true.mp ha
       unfold w7 at o;split_ifs at o
       . rw [l7 (j w hw)] at o;simp [hr] at o
       . rw [t6 (j w hw)] at o;simp [hr] at o
       . rw [m0 (j w hw)] at o;simp [hr] at o
lemma T1 {M target:ℕ} {pairs:List (ℕ×ℕ)} {lanes:List (ℕ×ℕ)}
  (hp:∀ pq ∈ pairs,M.testBit pq.1=true/\target.testBit pq.1=true /\
            M.testBit pq.2=true/\target.testBit pq.2=false)
  {k nu:ℕ} {zs:List ℕ} {ws:List J} (j:(ws.map J.tt).Nodup)
  (i:∀ w ∈ ws,d9 M pairs lanes w)
  (h:i3 (e5 M) (f4 M) target nu zs (ws.map J.tt).toFinset)
  (hle:zs.length<=k) (hc:ws.length=k) :
  p0 (2^pairs.length - 1) ws=true:=by
 have hcard_le:=m7 h;rw [List.toFinset_card_of_nodup j,List.length_map,hc] at hcard_le
 by_cases htight:zs.length+1=k
 . have hcut0:=A6 hp j i h (Nat.le_refl _) (by omega)
   refine Bx ws i (ws.map J.tt).toFinset ∅ (Finset.Subset.refl _) (Finset.empty_subset _) (Finset.disjoint_empty_right _) (fun r hr=>?_);left;have hbit:=congrArg (fun x=>x.testBit r) hcut0;rw [k8,Nat.testBit_two_pow_sub_one] at hbit;simp only [hr,decide_true,List.any_eq_true] at hbit;obtain ⟨w,hw,e⟩:=hbit;change w.s0.testBit r=true at e;rw [m0 (i w hw)] at e;simp only [hr,↓reduceDIte,and_eq_true,Bool.not_eq_true'] at e;exact ⟨w.tt,List.mem_toFinset.mpr (mem_map.mpr ⟨w,hw,rfl⟩),e.1,e.2⟩
 . have l:zs.length=k:=by omega
   obtain ⟨R,S,hR,hS,f,m⟩ :=
    S7 hp zs nu (ws.map J.tt).toFinset h (by rw [List.toFinset_card_of_nodup j,List.length_map,hc,l])
   exact Bx ws i R S hR hS f m
lemma Rw {M target:ℕ} {pairs:List (ℕ×ℕ)} {lanes:List (ℕ×ℕ)}
  (hp:∀ pq ∈ pairs,M.testBit pq.1=true/\target.testBit pq.1=true /\
            M.testBit pq.2=true/\target.testBit pq.2=false)
  {k nu:ℕ} {zs:List ℕ} {nw:J} {r:List J} (v:((nw::r).map J.tt).Nodup)
  (t:∀ w ∈ nw::r,d9 M pairs lanes w)
  (h:i3 (e5 M) (f4 M) target nu zs ((nw::r).map J.tt).toFinset)
  (hle:zs.length<=k) (hc:(nw::r).length=k) :
  (beq (lor (c7 true r) nw.s0) (2^pairs.length - 1) ||
   beq (lor (c7 true r) nw.a0) (2^pairs.length - 1))=true:=by
 have hcard_le:=m7 h;rw [List.toFinset_card_of_nodup v,List.length_map,hc] at hcard_le;have n:∃ R S:Finset ℕ,R ⊆ ((nw::r).map J.tt).toFinset/\S ⊆ ((nw::r).map J.tt).toFinset/\Disjoint R S /\
   ∀ i (hi:i < pairs.length),
    (∃ u ∈ R,u.testBit pairs[i].1=true/\u.testBit pairs[i].2=false) \/
    (∃ u ∈ S,u.testBit pairs[i].1=false/\u.testBit pairs[i].2=true):=by
  by_cases htight:zs.length+1=k
  . have hcut0:=A6 hp v t h (Nat.le_refl _) (by omega)
    refine ⟨((nw::r).map J.tt).toFinset,∅,Finset.Subset.refl _,Finset.empty_subset _,Finset.disjoint_empty_right _,fun i hi=>?_⟩;left;have hbit:=congrArg (fun x=>x.testBit i) hcut0;rw [k8,Nat.testBit_two_pow_sub_one] at hbit;simp only [hi,decide_true,List.any_eq_true] at hbit;obtain ⟨w,hw,j⟩:=hbit;change w.s0.testBit i=true at j;rw [m0 (t w hw)] at j;simp only [hi,↓reduceDIte,and_eq_true,Bool.not_eq_true'] at j;exact ⟨w.tt,List.mem_toFinset.mpr (mem_map.mpr ⟨w,hw,rfl⟩),j.1,j.2⟩
  . exact S7 hp zs nu _ h (by rw [List.toFinset_card_of_nodup v,List.length_map,hc];omega)
 obtain ⟨R,S,hR,hS,s,q⟩:=n;have hwf_nw:=t nw (by simp)
 have e:∀ w ∈ r,d9 M pairs lanes w:=fun w hw=>t w (by simp [hw])
 have p:∀ i,pairs.length<=i->(c7 true r).testBit i=false:=fun i hi=>by
  rw [k8];simp only [List.any_eq_false];intro w hw;change ¬ w.s1.testBit i=true;rw [l7 (e w hw)];simp [show ¬ i < pairs.length by omega]
 rw [or_eq_true,Nat.beq_eq,Nat.beq_eq]
 by_cases o:nw.tt ∈ R
 . left;apply Nat.eq_of_testBit_eq;intro i
   rw [i0,Nat.testBit_lor,Nat.testBit_two_pow_sub_one]
   by_cases hi:i < pairs.length
   . simp only [hi,decide_true,or_eq_true]
     rcases q i hi with ⟨u,hu,m,l⟩ | ⟨u,hu,m,l⟩
     . obtain ⟨w,hw,rfl⟩:=mem_map.mp (List.mem_toFinset.mp (hR hu))
       rcases mem_cons.mp hw with rfl | f
       . right;rw [m0 hwf_nw];simp [hi,m,l]
       . left;rw [k8,List.any_eq_true];refine ⟨w,f,?_⟩
         change w.s1.testBit i=true;rw [l7 (e w f)];simp [hi,m,l]
     . obtain ⟨w,hw,rfl⟩:=mem_map.mp (List.mem_toFinset.mp (hS hu))
       rcases mem_cons.mp hw with rfl | f
       . exact absurd hu (Finset.disjoint_left.mp s o)
       . left;rw [k8,List.any_eq_true];refine ⟨w,f,?_⟩
         change w.s1.testBit i=true;rw [l7 (e w f)];simp [hi,m,l]
   . simp only [hi,decide_false,p i (Nat.le_of_not_lt hi),Bool.false_or]
     rw [m0 hwf_nw];simp [hi]
 . right;apply Nat.eq_of_testBit_eq;intro i
   rw [i0,Nat.testBit_lor,Nat.testBit_two_pow_sub_one]
   by_cases hi:i < pairs.length
   . simp only [hi,decide_true,or_eq_true]
     rcases q i hi with ⟨u,hu,m,l⟩ | ⟨u,hu,m,l⟩
     . obtain ⟨w,hw,rfl⟩:=mem_map.mp (List.mem_toFinset.mp (hR hu))
       rcases mem_cons.mp hw with rfl | f
       . exact absurd hu o
       . left;rw [k8,List.any_eq_true];refine ⟨w,f,?_⟩
         change w.s1.testBit i=true;rw [l7 (e w f)];simp [hi,m,l]
     . obtain ⟨w,hw,rfl⟩:=mem_map.mp (List.mem_toFinset.mp (hS hu))
       rcases mem_cons.mp hw with rfl | f
       . right;rw [t6 hwf_nw];simp [hi,m,l]
       . left;rw [k8,List.any_eq_true];refine ⟨w,f,?_⟩
         change w.s1.testBit i=true;rw [l7 (e w f)];simp [hi,m,l]
   . simp only [hi,decide_false,p i (Nat.le_of_not_lt hi),Bool.false_or]
     rw [t6 hwf_nw];simp [hi]
lemma Cn {M target:ℕ} {pairs:List (ℕ×ℕ)} {lanes:List (ℕ×ℕ)}
  (hp:∀ pq ∈ pairs,M.testBit pq.1=true/\target.testBit pq.1=true /\
            M.testBit pq.2=true/\target.testBit pq.2=false)
  {k nu:ℕ} {zs:List ℕ} {nw kw:J} {r:List J} (v:((nw::kw::r).map J.tt).Nodup)
  (q:∀ w ∈ nw::kw::r,d9 M pairs lanes w)
  (h:i3 (e5 M) (f4 M) target nu zs ((nw::kw::r).map J.tt).toFinset)
  (hle:zs.length<=k) (hc:(nw::kw::r).length=k) :
  z5 (2^pairs.length - 1) (c7 true r) nw.s0 nw.a0 kw.s0 kw.a0=true:=by
 have hcard_le:=m7 h;rw [List.toFinset_card_of_nodup v,List.length_map,hc] at hcard_le;have o:∃ R S:Finset ℕ,R ⊆ ((nw::kw::r).map J.tt).toFinset/\S ⊆ ((nw::kw::r).map J.tt).toFinset/\Disjoint R S /\
   ∀ i (hi:i < pairs.length),
    (∃ u ∈ R,u.testBit pairs[i].1=true/\u.testBit pairs[i].2=false) \/
    (∃ u ∈ S,u.testBit pairs[i].1=false/\u.testBit pairs[i].2=true):=by
  by_cases htight:zs.length+1=k
  . have hcut0:=A6 hp v q h (Nat.le_refl _) (by omega)
    refine ⟨((nw::kw::r).map J.tt).toFinset,∅,Finset.Subset.refl _,Finset.empty_subset _,Finset.disjoint_empty_right _,fun i hi=>?_⟩;left;have hbit:=congrArg (fun x=>x.testBit i) hcut0;rw [k8,Nat.testBit_two_pow_sub_one] at hbit;simp only [hi,decide_true,List.any_eq_true] at hbit;obtain ⟨w,hw,j⟩:=hbit;change w.s0.testBit i=true at j;rw [m0 (q w hw)] at j;simp only [hi,↓reduceDIte,and_eq_true,Bool.not_eq_true'] at j;exact ⟨w.tt,List.mem_toFinset.mpr (mem_map.mpr ⟨w,hw,rfl⟩),j.1,j.2⟩
  . exact S7 hp zs nu _ h (by rw [List.toFinset_card_of_nodup v,List.length_map,hc];omega)
 obtain ⟨R,S,hR,hS,f,z⟩:=o;have hwf_nw:=q nw (by simp)
 have hwf_kw:=q kw (by simp)
 have l:∀ w ∈ r,d9 M pairs lanes w:=fun w hw=>q w (by simp [hw])
 have y:∀ i,pairs.length<=i->(c7 true r).testBit i=false:=fun i hi=>by
  rw [k8];simp only [List.any_eq_false];intro w hw;change ¬ w.s1.testBit i=true;rw [l7 (l w hw)];simp [show ¬ i < pairs.length by omega]
 have e:∀ (b1 b2:Bool),
   (b1=true->nw.tt ∉ S)->(b1=false->nw.tt ∉ R) ->
   (b2=true->kw.tt ∉ S)->(b2=false->kw.tt ∉ R) ->
   lor (lor (c7 true r) (if b1 then nw.s0 else nw.a0)) (if b2 then kw.s0 else kw.a0)=2^pairs.length - 1:=by
  intro b1 b2 a1 a2 aa ab;apply Nat.eq_of_testBit_eq;intro i;rw [i0,i0,Nat.testBit_lor,Nat.testBit_lor,Nat.testBit_two_pow_sub_one]
  by_cases hi:i < pairs.length
  . simp only [hi,decide_true,or_eq_true]
    rcases z i hi with ⟨u,hu,n,m⟩ | ⟨u,hu,n,m⟩
    . obtain ⟨w,hw,rfl⟩:=mem_map.mp (List.mem_toFinset.mp (hR hu))
      rcases mem_cons.mp hw with rfl | hw'
      . cases b1;· exact absurd hu (a2 rfl)
        . left;right;simp only [↓reduceIte,false_eq_true];rw [m0 hwf_nw];simp [hi,n,m]
      . rcases mem_cons.mp hw' with rfl | p
        . cases b2;· exact absurd hu (ab rfl)
          . right;simp only [↓reduceIte,false_eq_true];rw [m0 hwf_kw];simp [hi,n,m]
        . left;left;rw [k8,List.any_eq_true];refine ⟨w,p,?_⟩
          change w.s1.testBit i=true;rw [l7 (l w p)];simp [hi,n,m]
    . obtain ⟨w,hw,rfl⟩:=mem_map.mp (List.mem_toFinset.mp (hS hu))
      rcases mem_cons.mp hw with rfl | hw'
      . cases b1;· left;right;simp only [↓reduceIte,false_eq_true];rw [t6 hwf_nw];simp [hi,n,m]
        . exact absurd hu (a1 rfl)
      . rcases mem_cons.mp hw' with rfl | p
        . cases b2;· right;simp only [↓reduceIte,false_eq_true];rw [t6 hwf_kw];simp [hi,n,m]
          . exact absurd hu (aa rfl)
        . left;left;rw [k8,List.any_eq_true];refine ⟨w,p,?_⟩
          change w.s1.testBit i=true;rw [l7 (l w p)];simp [hi,n,m]
  . simp only [hi,decide_false,y i (Nat.le_of_not_lt hi),Bool.false_or]
    cases b1 <;> cases b2 <;> simp only [↓reduceIte,false_eq_true]
    . rw [t6 hwf_nw,t6 hwf_kw];simp [hi]
    . rw [t6 hwf_nw,m0 hwf_kw];simp [hi]
    . rw [m0 hwf_nw,t6 hwf_kw];simp [hi]
    . rw [m0 hwf_nw,m0 hwf_kw];simp [hi]
 unfold z5;simp only [c0,d8,or_eq_true,Nat.beq_eq]
 by_cases s:nw.tt ∈ R <;> by_cases t:kw.tt ∈ R
 . left;exact e true true (fun _=>Finset.disjoint_left.mp f s) (by simp) (fun _=>Finset.disjoint_left.mp f t) (by simp)
 . right;left;exact e true false (fun _=>Finset.disjoint_left.mp f s) (by simp) (by simp) (fun _=>t)
 . right;right;left;exact e false true (by simp) (fun _=>s) (fun _=>Finset.disjoint_left.mp f t) (by simp)
 . right;right;right;exact e false false (by simp) (fun _=>s) (by simp) (fun _=>t)
lemma T6 {M target:ℕ} {nb:Bool} {zs:List ℕ} {ws:List J}
  (j:(ws.map J.tt).Nodup)
  (h:i3 (e5 M) (f4 M) target nb.toNat zs (ws.map J.tt).toFinset) (t:zs.length<=1) :
  s3 nb target (M^^^target) ws=true:=by
 cases zs with
 | nil =>
  obtain ⟨a,rfl,ha⟩:=L9 j h;simp [s3,d8,ha]
 | cons z zs =>
  have p:zs=[]:=List.eq_nil_of_length_eq_zero (by simp only [length_cons] at t;omega)
  subst p
  rcases h with ⟨s',⟨⟨A,rest,⟨a,b,v,rfl,hz⟩,i,hs,rfl⟩,f⟩ |
            ⟨n,⟨A,rest,⟨a,rfl,hz⟩,i,hs,rfl⟩,f⟩⟩
  . change insert z rest={target} at f
    have k:z ∉ rest:=fun hm=>i (hs ▸ Finset.mem_union_right _ hm);have m:rest=∅:=by
     have hc:=congrArg Finset.card f;rw [Finset.card_insert_of_notMem k,Finset.card_singleton] at hc;exact Finset.card_eq_zero.mp (by omega)
    subst m;have l:z=target:=Finset.singleton_injective (by simpa using f)
    subst l;have hs':(ws.map J.tt).toFinset={a,b}:=by simpa using hs
    have o:ws.length=2:=by
     rw [<- List.length_map J.tt,<- List.toFinset_card_of_nodup j,hs',Finset.card_pair v]
    match ws,o,hs' with
    | [x,y],_,hs' =>
     have e:({x.tt,y.tt}:Finset ℕ)={a,b}:=by simpa using hs'
     have q:(x.tt=a/\y.tt=b)\/(x.tt=b/\y.tt=a):=by
      have hx:x.tt ∈ ({a,b}:Finset ℕ):=e ▸ by simp
      have hy:y.tt ∈ ({a,b}:Finset ℕ):=e ▸ by simp
      simp only [Finset.mem_insert,Finset.mem_singleton] at hx hy;have r:x.tt≠y.tt:=by simpa using (List.nodup_cons.mp j).1
      rcases hx with h1 | h1 <;> rcases hy with h2 | h2 <;>
       first | exact absurd (h1.trans h2.symm) r | exact Or.inl ⟨h1,h2⟩ | exact Or.inr ⟨h1,h2⟩
     simp only [e5,Finset.mem_filter,Finset.mem_insert,Finset.mem_singleton] at hz
     rcases q with ⟨h1,h2⟩ | ⟨h1,h2⟩
     . rcases hz.1 with he | he <;> simp [s3,d8,h1,h2,<- he]
     . rcases hz.1 with he | he
       . simp only [s3,d8,or_eq_true,Nat.beq_eq,h9];left;rw [h1,h2,Nat.and_comm,<- he]
       . simp only [s3,d8,or_eq_true,Nat.beq_eq,i0];right;rw [h1,h2,Nat.or_comm,<- he]
  . cases nb with
    | false=>simp at n
    | true =>
     change insert z rest={target} at f;have k:z ∉ rest:=fun hm=>i (hs ▸ Finset.mem_union_right _ hm);have m:rest=∅:=by
      have hc:=congrArg Finset.card f;rw [Finset.card_insert_of_notMem k,Finset.card_singleton] at hc;exact Finset.card_eq_zero.mp (by omega)
     subst m;have l:z=target:=Finset.singleton_injective (by simpa using f)
     subst l;have hs':(ws.map J.tt).toFinset={a}:=by simpa using hs
     obtain ⟨x,rfl,hx⟩:=L9 j hs';simp only [f4,Finset.mem_filter,Finset.mem_singleton] at hz;have u:a=M^^^z:=by
      have:=congrArg (M^^^·) hz.1;simpa [<- Nat.xor_assoc] using this.symm
     simp [s3,d8,hx,u]
lemma Cg {M target:ℕ} {nb:Bool} {zs:List ℕ} {ws:List J}
  (bg:(ws.map J.tt).Nodup) (ap:∀ w ∈ ws,w.tt&&&M=w.tt) (bf:target≠0) (be:target≠M)
  (h:i3 (e5 M) (f4 M) target nb.toNat zs (ws.map J.tt).toFinset) (hle:zs.length<=2) :
  w8 nb M target (M^^^target) ws=true:=by
 have j:∀ a:ℕ,a&&&M=a->(M^^^a)&&&a=0/\(M^^^a)|||a=M:=by
  intro a ha;constructor
  . apply Nat.eq_of_testBit_eq;intro r
    have hr:=congrArg (fun n=>n.testBit r) ha;simp only [Nat.testBit_land,Nat.testBit_xor,Nat.zero_testBit] at hr ⊢;revert hr;cases M.testBit r <;> cases a.testBit r <;> simp
  . apply Nat.eq_of_testBit_eq;intro r
    have hr:=congrArg (fun n=>n.testBit r) ha;simp only [Nat.testBit_land,Nat.testBit_lor,Nat.testBit_xor] at hr ⊢;revert hr;cases M.testBit r <;> cases a.testBit r <;> simp
 by_cases h1:zs.length<=1
 . have hr1:=T6 bg h h1
   cases ws with
   | nil=>simp [s3] at hr1
   | cons a t =>
    cases t with
    | nil=>simpa [w8,s3] using hr1
    | cons b t2 =>
     cases t2 with
     | nil =>
      simp only [s3,d8,or_eq_true,Nat.beq_eq] at hr1;simp only [w8,c0,d8,or_eq_true,Nat.beq_eq]
      rcases hr1 with h | h
      . right;right;left;exact h
      . right;right;right;left;exact h
     | cons _ _=>simp [s3] at hr1
 . have an:zs.length=2:=by omega
   have hcard_ws:=m7 h;rw [List.toFinset_card_of_nodup bg,List.length_map,an] at hcard_ws
   match zs,an with
   | [z1,z2],_ =>
    have bm:∃ isU1 isU2 s1 g9,
      isU1.toNat+isU2.toNat<=nb.toNat /\
      o8 (e5 M) (f4 M) isU1 (ws.map J.tt).toFinset z1 s1 /\
      o8 (e5 M) (f4 M) isU2 s1 z2 g9/\g9={target}:=by
     rcases h with ⟨s1,⟨hs1,⟨g9,⟨ao,ah⟩ | ⟨bo,ao,ah⟩⟩⟩ | ⟨bp,hs1,⟨g9,⟨ao,ah⟩ | ⟨bo,ao,ah⟩⟩⟩⟩
     . exact ⟨false,false,s1,g9,by simp,hs1,ao,ah⟩
     . exact ⟨false,true,s1,g9,by simp;omega,hs1,ao,ah⟩
     . exact ⟨true,false,s1,g9,by simp;omega,hs1,ao,ah⟩
     . exact ⟨true,true,s1,g9,by cases nb <;> simp at bp bo,hs1,ao,ah⟩
    obtain ⟨isU1,isU2,s1,g9,a2,⟨A1,rest1,s,b2,hs0,rfl⟩,⟨A2,rest2,o,b1,hs1,rfl⟩,ah⟩:=bm;have bk:z2 ∉ rest2:=fun hm=>b1 (hs1 ▸ Finset.mem_union_right _ hm);have bl:rest2=∅:=by
     have hc:=congrArg Finset.card ah;rw [Finset.card_insert_of_notMem bk,Finset.card_singleton] at hc;exact Finset.card_eq_zero.mp (by omega)
    subst bl;have hz2g:z2=target:=Finset.singleton_injective (by simpa using ah)
    subst z2;have hs1':insert z1 rest1=A2:=by simpa using hs1
    have ai:z1 ∉ rest1:=fun hm=>b2 (hs0 ▸ Finset.mem_union_right _ hm);have au:ws≠[]:=by
     intro he;subst he;simp only [List.map_nil,List.toFinset_nil] at hs0
     cases isU1
     . rcases s with ⟨a,_,_,rfl,_⟩
       exact absurd (hs0 ▸ Finset.mem_union_left _ (by simp):a ∈ (∅:Finset ℕ)) (Finset.notMem_empty a)
     . rcases s with ⟨a,rfl,_⟩
       exact absurd (hs0 ▸ Finset.mem_union_left _ (by simp):a ∈ (∅:Finset ℕ)) (Finset.notMem_empty a)
    match ws,hcard_ws,au with
    | [x],_,_ =>
     have aj:({x.tt}:Finset ℕ)=A1 ∪ rest1:=by simpa using hs0
     cases isU1 with
     | false =>
      exfalso;rcases s with ⟨a,b,ax,rfl,_⟩;have ha:a ∈ ({x.tt}:Finset ℕ):=aj ▸ Finset.mem_union_left _ (by simp)
      have hb:b ∈ ({x.tt}:Finset ℕ):=aj ▸ Finset.mem_union_left _ (by simp)
      simp only [Finset.mem_singleton] at ha hb;exact ax (ha.trans hb.symm)
     | true =>
      rcases s with ⟨a,rfl,ag⟩
      have bn:x.tt=a:=(Finset.mem_singleton.mp (aj ▸ Finset.mem_union_left _ (by simp))).symm
      have e:z1=M^^^a:=Finset.mem_singleton.mp (Finset.mem_filter.mp ag).1;have ak:rest1 ⊆ {a}:=fun u hu=>by
       have:u ∈ ({x.tt}:Finset ℕ):=aj ▸ Finset.mem_union_right _ hu
       simpa [bn] using this
      cases isU2 with
      | false =>
       exfalso;rcases o with ⟨u,v,aa,rfl,m⟩;have am:({u,v}:Finset ℕ) ⊆ {z1,a}:=hs1' ▸ Finset.insert_subset_insert z1 ak;have hu:u=z1\/u=a:=by simpa using am (by simp)
       have hv:v=z1\/v=a:=by simpa using am (by simp)
       have l:(u=z1/\v=a)\/(u=a/\v=z1):=by
        rcases hu with rfl | rfl <;> rcases hv with rfl | rfl <;>
         first | exact absurd rfl aa | exact Or.inl ⟨rfl,rfl⟩ | exact Or.inr ⟨rfl,rfl⟩
       have hza:=j a (bn ▸ ap x (by simp))
       simp only [e5,Finset.mem_filter,Finset.mem_insert,Finset.mem_singleton] at m
       rcases l with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
       . rcases m.1 with h | h
         . exact bf (h.trans (e ▸ hza.1))
         . exact be (h.trans (e ▸ hza.2))
       . rcases m.1 with h | h
         . exact bf (h.trans (Nat.and_comm _ _ ▸ e ▸ hza.1))
         . exact be (h.trans (Nat.or_comm _ _ ▸ e ▸ hza.2))
      | true =>
       cases nb <;> simp at a2
    | [x,y],_,_ =>
     have hndxy:x.tt≠y.tt:=by simpa using (List.nodup_cons.mp bg).1
     have az:({x.tt,y.tt}:Finset ℕ)=A1 ∪ rest1:=by simpa using hs0
     have i:∀ u,u ∈ A1 ∪ rest1->u=x.tt\/u=y.tt:=fun u hu=>by
      rw [<- az] at hu;simpa only [Finset.mem_insert,Finset.mem_singleton] using hu
     cases isU1 with
     | false =>
      rcases s with ⟨a,b,ax,rfl,ag⟩
      have aw:(a=x.tt/\b=y.tt)\/(a=y.tt/\b=x.tt):=by
       have ha:=i a (Finset.mem_union_left _ (by simp))
       have hb:=i b (Finset.mem_union_left _ (by simp))
       rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;>
        first | exact absurd rfl ax | exact Or.inl ⟨rfl,rfl⟩ | exact Or.inr ⟨rfl,rfl⟩
      have ad:z1=x.tt&&&y.tt\/z1=x.tt|||y.tt:=by
       simp only [e5,Finset.mem_filter,Finset.mem_insert,Finset.mem_singleton] at ag
       rcases aw with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
       . exact ag.1
       . rcases ag.1 with h | h
         . left;rw [h,Nat.and_comm]
         . right;rw [h,Nat.or_comm]
      cases isU2 with
      | false =>
       rcases o with ⟨u,v,aa,rfl,m⟩
       have z:z1=u\/z1=v:=by
        have:z1 ∈ ({u,v}:Finset ℕ):=hs1' ▸ Finset.mem_insert_self _ _
        simpa using this
       have a1:∃ w,(w=x.tt\/w=y.tt)/\((u=z1/\v=w)\/(u=w/\v=z1)):=by
        rcases z with rfl | rfl
        . have hv:v ∈ rest1:=(Finset.mem_insert.mp (hs1'.symm ▸ (by simp:v ∈ ({z1,v}:Finset ℕ)))).resolve_left aa.symm
          exact ⟨v,i v (Finset.mem_union_right _ hv),Or.inl ⟨rfl,rfl⟩⟩
        . have hu:u ∈ rest1:=(Finset.mem_insert.mp (hs1'.symm ▸ (by simp:u ∈ ({u,z1}:Finset ℕ)))).resolve_left aa
          exact ⟨u,i u (Finset.mem_union_right _ hu),Or.inr ⟨rfl,rfl⟩⟩
       obtain ⟨w,hw,ab⟩:=a1;simp only [e5,Finset.mem_filter,Finset.mem_insert,Finset.mem_singleton] at m;have al:target=z1&&&w\/target=z1|||w:=by
        rcases ab with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
        . exact m.1
        . rcases m.1 with h | h
          . left;rw [h,Nat.and_comm]
          . right;rw [h,Nat.or_comm]
       have f:∀ p q:ℕ,(p&&&q)&&&p=p&&&q/\(p&&&q)|||p=p /\
         (p|||q)&&&p=p/\(p|||q)|||p=p|||q:=fun p q=>by
        refine ⟨?_,?_,?_,?_⟩ <;> (apply Nat.eq_of_testBit_eq;intro r;simp only [Nat.testBit_land,Nat.testBit_lor];cases p.testBit r <;> cases q.testBit r <;> rfl)
       simp only [w8,c0,d8,or_eq_true,Nat.beq_eq,h9,i0]
       rcases ad with rfl | rfl <;> rcases hw with rfl | rfl <;> rcases al with h | h
       . right;right;left;rw [h,(f x.tt y.tt).1]
       . left;rw [h,(f x.tt y.tt).2.1]
       . right;right;left;rw [h,Nat.and_comm x.tt y.tt,(f y.tt x.tt).1,Nat.and_comm]
       . right;left;rw [h,Nat.and_comm x.tt y.tt,(f y.tt x.tt).2.1]
       . left;rw [h,(f x.tt y.tt).2.2.1]
       . right;right;right;left;rw [h,(f x.tt y.tt).2.2.2]
       . right;left;rw [h,Nat.or_comm x.tt y.tt,(f y.tt x.tt).2.2.1]
       . right;right;right;left;rw [h,Nat.or_comm x.tt y.tt,(f y.tt x.tt).2.2.2,Nat.or_comm]
      | true =>
       cases nb with
       | false=>simp at a2
       | true =>
        rcases o with ⟨u,rfl,m⟩
        have b0:z1=u:=Finset.mem_singleton.mp (hs1' ▸ Finset.mem_insert_self z1 rest1);have ac:z1=M^^^target:=by
         have h1:=Finset.mem_singleton.mp (Finset.mem_filter.mp m).1;rw [<- b0] at h1
         have:=congrArg (M^^^·) h1;simpa [<- Nat.xor_assoc] using this.symm
        simp only [w8,c0,d8,or_eq_true,Nat.beq_eq,h9,i0,q2]
        rcases ad with he | he
        . right;right;right;right;left;exact he.symm.trans ac
        . right;right;right;right;right;left;exact he.symm.trans ac
     | true =>
      cases nb with
      | false=>simp at a2
      | true =>
       cases isU2 with
       | true=>simp at a2
       | false =>
        rcases s with ⟨a,rfl,ag⟩
        rcases o with ⟨u,v,aa,rfl,m⟩
        have bc:a=x.tt\/a=y.tt:=i a (Finset.mem_union_left _ (by simp))
        have e:z1=M^^^a:=Finset.mem_singleton.mp (Finset.mem_filter.mp ag).1;have z:z1=u\/z1=v:=by
         have:z1 ∈ ({u,v}:Finset ℕ):=hs1' ▸ Finset.mem_insert_self _ _
         simpa using this
        have a1:∃ w,(w=x.tt\/w=y.tt)/\((u=z1/\v=w)\/(u=w/\v=z1)):=by
         rcases z with rfl | rfl
         . have hv:v ∈ rest1:=(Finset.mem_insert.mp (hs1'.symm ▸ (by simp:v ∈ ({z1,v}:Finset ℕ)))).resolve_left aa.symm
           exact ⟨v,i v (Finset.mem_union_right _ hv),Or.inl ⟨rfl,rfl⟩⟩
         . have hu:u ∈ rest1:=(Finset.mem_insert.mp (hs1'.symm ▸ (by simp:u ∈ ({u,z1}:Finset ℕ)))).resolve_left aa
           exact ⟨u,i u (Finset.mem_union_right _ hu),Or.inr ⟨rfl,rfl⟩⟩
        obtain ⟨w,hw,ab⟩:=a1;simp only [e5,Finset.mem_filter,Finset.mem_insert,Finset.mem_singleton] at m;have al:target=z1&&&w\/target=z1|||w:=by
         rcases ab with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
         . exact m.1
         . rcases m.1 with h | h
           . left;rw [h,Nat.and_comm]
           . right;rw [h,Nat.or_comm]
        simp only [w8,c0,d8,or_eq_true,Nat.beq_eq,h9,i0,q2]
        rcases bc with rfl | rfl <;> rcases hw with rfl | rfl
        . exfalso
          have hza:=j x.tt (ap x (by simp))
          rcases al with h | h
          . exact bf (h.trans (e ▸ hza.1))
          . exact be (h.trans (e ▸ hza.2))
        . rcases al with h | h
          . right;right;right;right;right;right;left;exact (e ▸ h).symm
          . right;right;right;right;right;right;right;left;exact (e ▸ h).symm
        . rcases al with h | h
          . right;right;right;right;right;right;right;right;left;rw [Nat.and_comm];exact (e ▸ h).symm
          . right;right;right;right;right;right;right;right;right;rw [Nat.or_comm];exact (e ▸ h).symm
        . exfalso
          have hza:=j y.tt (ap y (by simp))
          rcases al with h | h
          . exact bf (h.trans (e ▸ hza.1))
          . exact be (h.trans (e ▸ hza.2))
    | [x,y,w],_,_ =>
     have aq:x.tt≠y.tt/\x.tt≠w.tt/\y.tt≠w.tt:=by
      have h1:=List.nodup_cons.mp bg;have h2:=List.nodup_cons.mp h1.2;exact ⟨fun he=>h1.1 (by simp [he]),fun he=>h1.1 (by simp [he]),fun he=>h2.1 (by simp [he])⟩
     have ay:({x.tt,y.tt,w.tt}:Finset ℕ)=A1 ∪ rest1:=by simpa using hs0
     have af:(A1 ∪ rest1).card=3:=by
      rw [<- ay,Finset.card_insert_of_notMem (by simp [aq.1,aq.2.1]),
        Finset.card_insert_of_notMem (by simp [aq.2.2]),Finset.card_singleton]
     cases isU1 with
     | true =>
      exfalso;rcases s with ⟨a,rfl,_⟩;have ae:rest1.card<=1:=by
       cases isU2
       . rcases o with ⟨u,v,aa,rfl,_⟩
         have bi:(insert z1 rest1).card=2:=by rw [hs1',Finset.card_pair aa]
         rw [Finset.card_insert_of_notMem ai] at bi;omega
       . rcases o with ⟨u,rfl,_⟩
         have bj:(insert z1 rest1).card=1:=by rw [hs1',Finset.card_singleton]
         rw [Finset.card_insert_of_notMem ai] at bj;omega
      have hu:=Finset.card_union_le ({a}:Finset ℕ) rest1;rw [Finset.card_singleton] at hu;omega
     | false =>
      rcases s with ⟨a,b,ax,rfl,ag⟩
      cases isU2 with
      | true =>
       exfalso;rcases o with ⟨u,rfl,_⟩;have bj:(insert z1 rest1).card=1:=by rw [hs1',Finset.card_singleton]
       rw [Finset.card_insert_of_notMem ai] at bj;have hr0:rest1.card=0:=by omega
       have hu:=Finset.card_union_le ({a,b}:Finset ℕ) rest1;have h2:=Finset.card_insert_le a {b};simp at h2;omega
      | false =>
       rcases o with ⟨u,v,aa,rfl,m⟩
       have ae:rest1.card=1:=by
        have bi:(insert z1 rest1).card=2:=by rw [hs1',Finset.card_pair aa]
        rw [Finset.card_insert_of_notMem ai] at bi;omega
       obtain ⟨c,ba⟩:=Finset.card_eq_one.mp ae;subst ba;have l:(u=z1/\v=c)\/(u=c/\v=z1):=by
        have h1:u ∈ ({z1,c}:Finset ℕ):=hs1' ▸ by simp
        have h2:v ∈ ({z1,c}:Finset ℕ):=hs1' ▸ by simp
        simp only [Finset.mem_insert,Finset.mem_singleton] at h1 h2
        rcases h1 with rfl | rfl <;> rcases h2 with rfl | rfl <;>
         first | exact absurd rfl aa | exact Or.inl ⟨rfl,rfl⟩ | exact Or.inr ⟨rfl,rfl⟩
       have ar:({a,b,c}:Finset ℕ)={x.tt,y.tt,w.tt}:=by
        rw [ay];ext q;simp only [Finset.mem_union,Finset.mem_insert,Finset.mem_singleton];tauto
       have bd:a≠c:=by
        intro he;subst he
        have:({a,b}:Finset ℕ) ∪ {a}={a,b}:=by ext q;simp
        rw [this] at af;have:=Finset.card_insert_le a {b};simp at this;omega
       have bb:b≠c:=by
        intro he;subst he
        have:({a,b}:Finset ℕ) ∪ {b}={a,b}:=by ext q;simp
        rw [this] at af;have:=Finset.card_insert_le a {b};simp at this;omega
       have av:(c=w.tt/\((a=x.tt/\b=y.tt)\/(a=y.tt/\b=x.tt))) \/
              (c=y.tt/\((a=x.tt/\b=w.tt)\/(a=w.tt/\b=x.tt))) \/
              (c=x.tt/\((a=y.tt/\b=w.tt)\/(a=w.tt/\b=y.tt))):=by
        have ha:a ∈ ({x.tt,y.tt,w.tt}:Finset ℕ):=ar ▸ by simp
        have hb:b ∈ ({x.tt,y.tt,w.tt}:Finset ℕ):=ar ▸ by simp
        have hc':c ∈ ({x.tt,y.tt,w.tt}:Finset ℕ):=ar ▸ by simp
        simp only [Finset.mem_insert,Finset.mem_singleton] at ha hb hc'
        rcases hc' with rfl | rfl | rfl <;> rcases ha with rfl | rfl | rfl <;> rcases hb with rfl | rfl | rfl <;>
         first
         | exact absurd rfl ax
         | exact absurd rfl bd
         | exact absurd rfl bb
         | exact Or.inl ⟨rfl,Or.inl ⟨rfl,rfl⟩⟩
         | exact Or.inl ⟨rfl,Or.inr ⟨rfl,rfl⟩⟩
         | exact Or.inr (Or.inl ⟨rfl,Or.inl ⟨rfl,rfl⟩⟩)
         | exact Or.inr (Or.inl ⟨rfl,Or.inr ⟨rfl,rfl⟩⟩)
         | exact Or.inr (Or.inr ⟨rfl,Or.inl ⟨rfl,rfl⟩⟩)
         | exact Or.inr (Or.inr ⟨rfl,Or.inr ⟨rfl,rfl⟩⟩)
       simp only [e5,Finset.mem_filter,Finset.mem_insert,Finset.mem_singleton] at ag m;have al:target=z1&&&c\/target=z1|||c:=by
        rcases l with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
        . exact m.1
        . rcases m.1 with h | h
          . left;rw [h,Nat.and_comm]
          . right;rw [h,Nat.or_comm]
       simp only [w8,c0,d8,or_eq_true,Nat.beq_eq,h9,i0];have bh:∀ p q r:ℕ,(p&&&q)&&&r=(q&&&p)&&&r/\(p|||q)|||r=(q|||p)|||r /\
         (p&&&r)&&&q=(p&&&q)&&&r/\(q&&&r)&&&p=(p&&&q)&&&r /\
         (p|||r)|||q=(p|||q)|||r/\(q|||r)|||p=(p|||q)|||r:=fun p q r=>by
        refine ⟨?_,?_,?_,?_,?_,?_⟩ <;>
         (apply Nat.eq_of_testBit_eq;intro k;simp only [Nat.testBit_land,Nat.testBit_lor];
          cases p.testBit k <;> cases q.testBit k <;> cases r.testBit k <;> rfl)
       rcases av with ⟨rfl,⟨rfl,rfl⟩ | ⟨rfl,rfl⟩⟩ | ⟨rfl,⟨rfl,rfl⟩ | ⟨rfl,rfl⟩⟩ | ⟨rfl,⟨rfl,rfl⟩ | ⟨rfl,rfl⟩⟩ <;>
        rcases ag.1 with rfl | rfl <;> rcases al with h | h
       all_goals
        try (rw [Nat.and_comm y.tt x.tt] at h)
        try (rw [Nat.or_comm y.tt x.tt] at h)
        try (rw [Nat.and_comm w.tt x.tt] at h)
        try (rw [Nat.or_comm w.tt x.tt] at h)
        try (rw [Nat.and_comm w.tt y.tt] at h)
        try (rw [Nat.or_comm w.tt y.tt] at h)
        try (rw [(bh x.tt y.tt w.tt).2.2.1] at h)
        try (rw [(bh x.tt y.tt w.tt).2.2.2.1] at h)
        try (rw [(bh x.tt y.tt w.tt).2.2.2.2.1] at h)
        try (rw [(bh x.tt y.tt w.tt).2.2.2.2.2] at h)
        simp [<- h]
    | _::_::_::_::_,hc,_=>simp only [length_cons] at hc;omega
def g7 (ws:List J) (l:ℕ):ℕ:=(ws.map fun w=>b7 w.c l).sum
lemma Qy {M:ℕ} {pairs:List (ℕ×ℕ)} {lanes:List (ℕ×ℕ)}
  {ws:List J} (f:(ws.map J.tt).Nodup) (h:∀ w ∈ ws,d9 M pairs lanes w)
  {l:ℕ} (hl:l < lanes.length) :
  g7 ws l<=((ws.map J.tt).toFinset.filter (fun t=>f2 (lanes.getD l (0,0)).1 t=true)).card:=by
 induction ws with
 | nil=>simp [g7]
 | cons w rest ih =>
  have hnd':=List.nodup_cons.mp f;have hwf_w:=h w (by simp)
  have e:∀ x ∈ rest,d9 M pairs lanes x:=fun x hx=>h x (List.mem_cons_of_mem _ hx);have iht:=ih hnd'.2 e;have ⟨hc1,j⟩:=(l8 hwf_w).2 l hl;simp only [g7,List.map_cons,List.sum_cons,List.toFinset_cons,Finset.filter_insert];have i:w.tt ∉ (rest.map J.tt).toFinset.filter (fun t=>f2 (lanes.getD l (0,0)).1 t=true) :=
   fun hm=>hnd'.1 (List.mem_toFinset.mp (Finset.mem_filter.mp hm).1)
  by_cases hf:f2 (lanes.getD l (0,0)).1 w.tt=true
  . simp only [hf,↓reduceIte,Finset.card_insert_of_notMem i];unfold g7 at iht;omega
  . have k:b7 w.c l=0:=by
     by_contra hne;exact hf (j (by omega))
    simp only [hf,k,Nat.zero_add];exact iht
def o9 (avM_fn:ℕ->Finset ℕ) (lanes:List (ℕ×ℕ)) (k nu pz:ℕ) (ws:List J):Prop :=
 pz < 64^lanes.length /\
 ∀ l < lanes.length,
  let M_l:=(lanes.getD l (0,0)).1
  let lb_l:=(lanes.getD l (0,0)).2
  b7 pz l<=62 /\
  ∃ u un:ℕ,∃ av:Finset ℕ,
   un+nu<=1 /\
   l6 (e5 M_l) (f4 M_l) u un (avM_fn M_l) av /\
   (∀ w ∈ ws,j0 M_l av (w.tt&&&M_l)) /\
   b7 pz l+lb_l+g7 ws l=32+u+k
lemma Ri {avM_fn:ℕ->Finset ℕ} {lanes:List (ℕ×ℕ)} {k e nu2 pz:ℕ} {ws:List J}
  (h:o9 avM_fn lanes k nu2 pz ws) (hle:e<=nu2) :
  o9 avM_fn lanes k e pz ws:=by
 refine ⟨h.1,fun l hl=>?_⟩;obtain ⟨j,u,un,av,hun,hr,i,f⟩:=h.2 l hl;exact ⟨j,u,un,av,by omega,hr,i,f⟩
lemma C4 {M target:ℕ} {avM_fn:ℕ->Finset ℕ} {pairs:List (ℕ×ℕ)} {lanes:List (ℕ×ℕ)}
  (q:∀ p ∈ lanes,p.1&&&M=p.1/\target&&&p.1≠0/\target&&&p.1≠p.1 /\
   1<=p.2/\¬ j4 (e5 p.1) (f4 p.1) (target&&&p.1) (p.2 - 1) 1 (avM_fn p.1))
  {k nu pz:ℕ} {zs:List ℕ} {ws:List J}
  (a1:(ws.map J.tt).Nodup) (v:∀ w ∈ ws,d9 M pairs lanes w)
  (i:o9 avM_fn lanes k nu pz ws)
  (y:i3 (e5 M) (f4 M) target nu zs (ws.map J.tt).toFinset) (hle:zs.length<=k) :
  pz&&&f0 lanes.length=f0 lanes.length:=by
 rw [r5 lanes.length pz i.1];intro l hl;have r:lanes.getD l (0,0) ∈ lanes:=by
  rw [List.getD_eq_getElem?_getD,List.getElem?_eq_getElem hl];exact List.getElem_mem hl
 obtain ⟨e,n,j,hlb1,z⟩:=q _ r;obtain ⟨_,u,un,av,x,o,f,heq⟩:=i.2 l hl;have h:∀ t ∈ (ws.map J.tt).toFinset,j0 (lanes.getD l (0,0)).1 av (t&&&(lanes.getD l (0,0)).1):=by
  intro t ht;obtain ⟨w,hw,rfl⟩:=mem_map.mp (List.mem_toFinset.mp ht);exact f w hw
 obtain ⟨m,hm_le,s⟩:=Bm e n j zs nu (ws.map J.tt).toFinset av y h;have hb_all:=Cm o s;have hge_lb:(lanes.getD l (0,0)).2<=u+m:=by
  by_contra hlt
  exact z (M8 hb_all (by omega) x)
 have hfc:=Qy a1 v hl;omega
lemma Qu {j m i:ℕ} {d:Bool} {e sz ls pz:ℕ} {ws l:List J} {a b:J} :
  ∀ (l1 k:List J) (accCut:ℕ) (f:List J) (c:h7),
   (c ∈ j1 j m i d e sz ls pz ws a b (e3 d a) (e3 d b)
      (lor accCut (c7 d l1)) (g8 l (l1.reverse++k) f) f false \/
    c ∈ j1 j m i d e sz ls pz ws a b (e3 d a) (e3 d b)
      (lor accCut (c7 d l1)) (g8 l (l1.reverse++k) f) f true) ->
   c ∈ j3 j m i d e sz ls pz ws a (e3 d a) l (l1++(b::f)) k accCut:=by
 intro l1;induction l1 with
 | nil =>
  intro k accCut f c hc;simp only [List.nil_append,j3,mem_append,List.reverse_nil,y6,i0,Nat.or_zero] at hc ⊢
  rcases hc with h | h
  . exact Or.inl (Or.inl h)
  . exact Or.inl (Or.inr h)
 | cons y ys ih =>
  intro k accCut f c hc;simp only [List.cons_append,j3,mem_append];right;apply ih (y::k) (lor accCut (e3 d y)) f c;simpa [List.reverse_cons,List.append_assoc,m4,i0,Nat.or_assoc] using hc
lemma Qv {i k h:ℕ} {d:Bool} {f sz ls pz:ℕ} {ws:List J} {a b:J} :
  ∀ (l0 j:List J) (accCut:ℕ) (l1 e:List J) (c:h7),
   (c ∈ j1 i k h d f sz ls pz ws a b (e3 d a) (e3 d b)
      (lor (lor accCut (c7 d l0)) (c7 d l1)) (g8 (l0.reverse++j) l1.reverse e) e false \/
    c ∈ j1 i k h d f sz ls pz ws a b (e3 d a) (e3 d b)
      (lor (lor accCut (c7 d l0)) (c7 d l1)) (g8 (l0.reverse++j) l1.reverse e) e true) ->
   c ∈ i2 i k h d f sz ls pz ws (l0++(a::(l1++(b::e)))) j accCut:=by
 intro l0;induction l0 with
 | nil =>
  intro j accCut l1 e c hc;simp only [List.nil_append,i2,mem_append,List.reverse_nil,y6,i0,Nat.or_zero] at hc ⊢;left;exact Qu l1 [] accCut e c (by simpa using hc)
 | cons y ys ih =>
  intro j accCut l1 e c hc;simp only [List.cons_append,i2,mem_append];right;apply ih (y::j) (lor accCut (e3 d y)) l1 e c;simpa [List.reverse_cons,List.append_assoc,m4,i0,Nat.or_assoc] using hc
lemma Sb {j k h:ℕ} {e sz ls pz:ℕ} {ws:List J} {a:J} :
  ∀ (l0 i:List J) (accCut:ℕ) (f:List J) (c:h7),
   c ∈ C7 j k h e sz ls pz ws a (lor accCut (c7 false l0)) ((l0.reverse++i).reverse++f) f ->
   c ∈ t0 j k h e sz ls pz ws (l0++(a::f)) i accCut:=by
 intro l0;induction l0 with
 | nil =>
  intro i accCut f c hc;simp only [List.nil_append,t0,mem_append,List.reverse_nil,y6,i0,Nat.or_zero] at hc ⊢;left;exact hc
 | cons y ys ih =>
  intro i accCut f c hc;simp only [List.cons_append,t0,mem_append];right;apply ih (y::i) (lor accCut y.s0) f c;simpa [List.reverse_cons,List.append_assoc,m4,e3,i0,Nat.or_assoc] using hc
lemma Cs {l1 l2:List J} (hp:l1.Perm l2) (l:ℕ):g7 l1 l=g7 l2 l :=
 (hp.map _).sum_eq
lemma Qg {M:ℕ} {avM_fn:ℕ->Finset ℕ} {pairs:List (ℕ×ℕ)} {lanes:List (ℕ×ℕ)}
  {k nu pz:ℕ} {ws r:List J} {a b nw:J} (j:Bool)
  (i:d9 M pairs lanes a) (m:d9 M pairs lanes b)
  (p:nw.tt=if j then a.tt|||b.tt else a.tt&&&b.tt)
  (ab:nw.c=(if j then a.a&&&b.a else a.a|||b.a)|||(if j then a.b|||b.b else a.b&&&b.b))
  (ak:nw.tt ∈ e5 M a.tt b.tt)
  (s:ws.Perm (a::b::r))
  (ad:o9 avM_fn lanes (k+1) nu pz ws)
  (ah:∀ l < lanes.length,32<=b7 pz l)
  (z y:Bool) :
  let pz0:=(pz+(a.c&&&b.c)) - nw.c
  let pz':=match z,y with
   | false,false=>pz0
   | true,false=>pz0 - a.c
   | false,true=>pz0 - b.c
   | true,true=>(pz0 - a.c) - b.c
  let cws:=match z,y with
   | false,false=>nw::r
   | true,false=>nw::a::r
   | false,true=>nw::b::r
   | true,true=>nw::a::b::r
  o9 avM_fn lanes k nu pz' cws /\
  (pz0 < 64^lanes.length/\∀ l < lanes.length,b7 pz0 l<=62 /\
   b7 pz0 l+b7 nw.c l=b7 pz l+b7 (a.c&&&b.c) l):=by
 have hac_bl:=l8 i;have hbc_bl:=l8 m;have af:a.c&&&b.c < 64^lanes.length:=r4 hac_bl.1;have aj:nw.c < 64^lanes.length:=by
  rw [ab];cases j <;> simp only [↓reduceIte,false_eq_true]
  . exact q4 (q4 i.ha.1 m.ha.1) (r4 i.hb.1)
  . exact q4 (r4 i.ha.1) (q4 i.hb.1 m.hb.1)
 have t:∀ l < lanes.length,b7 nw.c l<=1:=by
  intro l hl;rw [ab];have h1:=(i.ha.2 l hl).1;have h2:=(i.hb.2 l hl).1;have h3:=(m.ha.2 l hl).1;have h4:=(m.hb.2 l hl).1
  cases j <;> simp only [↓reduceIte,false_eq_true,r7,n3]
  . exact Sf h1 h2 h3 h4
  . exact Sm h1 h2 h3 h4
 have ac:∀ l < lanes.length,b7 (a.c&&&b.c) l<=1:=by
  intro l hl;rw [r7];have h1:=(hac_bl.2 l hl).1;have h2:=(hbc_bl.2 l hl).1;exact (N5 h1 h2).1
 have hadd:=T0 lanes.length pz (a.c&&&b.c) ad.1 af (fun l hl=>by
  have:=(ad.2 l hl).1;have:=ac l hl;omega)
 have hsub0:=k4 lanes.length (pz+(a.c&&&b.c)) nw.c hadd.1 aj (fun l hl=>by
  rw [hadd.2 l hl];have:=ah l hl;have:=t l hl;omega)
 have hcl:=Qr i m j;have e:∀ l < lanes.length,b7 ((pz+(a.c&&&b.c)) - nw.c) l<=62 /\
   31<=b7 ((pz+(a.c&&&b.c)) - nw.c) l /\
   b7 ((pz+(a.c&&&b.c)) - nw.c) l+b7 nw.c l=b7 pz l+b7 (a.c&&&b.c) l:=by
  intro l hl;rw [hsub0.2 l hl,hadd.2 l hl];have h62:=(ad.2 l hl).1;have h32:=ah l hl;have hcz:=t l hl;have hle_cz:b7 (a.c&&&b.c) l<=b7 nw.c l:=by rw [ab];exact hcl l hl
  omega
 have h:∀ l (hl:l < lanes.length),
   let M_l:=(lanes.getD l (0,0)).1
   let lb_l:=(lanes.getD l (0,0)).2
   ∃ u' un':ℕ,∃ av':Finset ℕ,
    un'+nu<=1 /\
    l6 (e5 M_l) (f4 M_l) u' un' (avM_fn M_l) av' /\
    (∀ w ∈ (nw::a::b::r),j0 M_l av' (w.tt&&&M_l)) /\
    b7 ((pz+(a.c&&&b.c)) - nw.c) l+lb_l+g7 (nw::r) l=32+u'+k:=by
  intro l hl;obtain ⟨_,u,un,av,v,aa,f,ag⟩:=ad.2 l hl;have o:a ∈ ws:=s.mem_iff.mpr (by simp)
  have n:b ∈ ws:=s.mem_iff.mpr (by simp)
  have a2:∀ x ∈ r,x ∈ ws:=fun x hx=>s.mem_iff.mpr (by simp [hx])
  have hsum_ws:g7 ws l=b7 a.c l+b7 b.c l+g7 r l:=by
   rw [Cs s l];simp only [g7,List.map_cons,List.sum_cons];omega
  have hsum_nwr:g7 (nw::r) l=b7 nw.c l+g7 r l:=by
   simp only [g7,List.map_cons,List.sum_cons]
  have ⟨_,_,ae⟩:=e l hl;have hca1:=(hac_bl.2 l hl).1;have hcb1:=(hbc_bl.2 l hl).1
  by_cases q:b7 a.c l=0/\b7 b.c l=0
  . rcases Ca av (f a o) (f b n) ak with a1 | ⟨a',ha',b',hb',hab',hz'⟩
    . refine ⟨u+1,un,av,v,Bw aa,?_,?_⟩
      . intro w hw;simp only [mem_cons] at hw
        rcases hw with rfl | am | al | ao
        . exact a1
        . rw [am];exact f a o
        . rw [al];exact f b n
        . exact f w (a2 w ao)
      . have aq:b7 (a.c&&&b.c) l=0:=by rw [r7,q.1,q.2];rfl
        omega
    . refine ⟨u+1,un,insert (nw.tt&&&(lanes.getD l (0,0)).1) av,v,By aa ha' hb' hab' hz',?_,?_⟩
      . intro w hw;simp only [mem_cons] at hw
        rcases hw with rfl | am | al | ao
        . exact Or.inr (Or.inr (Finset.mem_insert_self _ _))
        . rw [am];rcases f a o with h0 | h1 | hm
          . exact Or.inl h0
          . exact Or.inr (Or.inl h1)
          . exact Or.inr (Or.inr (Finset.mem_insert_of_mem hm))
        . rw [al];rcases f b n with h0 | h1 | hm
          . exact Or.inl h0
          . exact Or.inr (Or.inl h1)
          . exact Or.inr (Or.inr (Finset.mem_insert_of_mem hm))
        . rcases f w (a2 w ao) with h0 | h1 | hm
          . exact Or.inl h0
          . exact Or.inr (Or.inl h1)
          . exact Or.inr (Or.inr (Finset.mem_insert_of_mem hm))
      . have aq:b7 (a.c&&&b.c) l=0:=by rw [r7,q.1,q.2];rfl
        omega
  . have ap:b7 a.c l=1\/b7 b.c l=1:=by omega
    have a1:j0 (lanes.getD l (0,0)).1 av (nw.tt&&&(lanes.getD l (0,0)).1):=by
     rcases ap with hca | hcb
     . rcases (r6 _ _).mp ((hac_bl.2 l hl).2 hca) with h0 | h1
       . rw [p];cases j <;> simp only [↓reduceIte,false_eq_true]
         . rw [q0,h0];left;simp
         . rw [q7,h0,Nat.zero_or];exact f b n
       . rw [p];cases j <;> simp only [↓reduceIte,false_eq_true]
         . rw [q0,h1,Nat.and_comm,Nat.and_assoc,Nat.and_self];exact f b n
         . rw [q7,h1,Nat.or_comm,x9 (by rw [Nat.and_assoc,Nat.and_self])];right;left;rfl
     . rcases (r6 _ _).mp ((hbc_bl.2 l hl).2 hcb) with h0 | h1
       . rw [p];cases j <;> simp only [↓reduceIte,false_eq_true]
         . rw [q0,h0];left;simp
         . rw [q7,h0,Nat.or_zero];exact f a o
       . rw [p];cases j <;> simp only [↓reduceIte,false_eq_true]
         . rw [q0,h1,Nat.and_assoc,Nat.and_self];exact f a o
         . rw [q7,h1,x9 (by rw [Nat.and_assoc,Nat.and_self])];right;left;rfl
    refine ⟨u,un,av,v,aa,?_,?_⟩
    . intro w hw;simp only [mem_cons] at hw
      rcases hw with rfl | am | al | ao
      . exact a1
      . rw [am];exact f a o
      . rw [al];exact f b n
      . exact f w (a2 w ao)
    . have hrel:=(Se hca1 hcb1).2 ap
      rw [r7] at ae;omega
 refine ⟨?_,hsub0.1,fun l hl=>⟨(e l hl).1,(e l hl).2.2⟩⟩
 cases z <;> cases y
 . refine ⟨hsub0.1,fun l hl=>?_⟩
   obtain ⟨u',un',av',hun',hr',hav',heq'⟩:=h l hl;exact ⟨(e l hl).1,u',un',av',hun',hr',fun w hw=>hav' w (by simp only [mem_cons] at hw ⊢;tauto),heq'⟩
 . have hsb:=k4 lanes.length ((pz+(a.c&&&b.c)) - nw.c) b.c hsub0.1 hbc_bl.1
    (fun l hl=>by have:=(e l hl).2.1;have:=(hbc_bl.2 l hl).1;omega)
   refine ⟨hsb.1,fun l hl=>?_⟩;obtain ⟨u',un',av',hun',hr',hav',heq'⟩:=h l hl;have h62:=(e l hl).1;have h31:=(e l hl).2.1;have hcb:=(hbc_bl.2 l hl).1;rw [hsb.2 l hl];refine ⟨by omega,u',un',av',hun',hr',fun w hw=>hav' w (by simp only [mem_cons] at hw ⊢;tauto),?_⟩
   have an:g7 (nw::b::r) l=b7 b.c l+g7 (nw::r) l:=by
    simp only [g7,List.map_cons,List.sum_cons];omega
   dsimp only at heq' ⊢;rw [an];omega
 . have hsa:=k4 lanes.length ((pz+(a.c&&&b.c)) - nw.c) a.c hsub0.1 hac_bl.1
    (fun l hl=>by have:=(e l hl).2.1;have:=(hac_bl.2 l hl).1;omega)
   refine ⟨hsa.1,fun l hl=>?_⟩;obtain ⟨u',un',av',hun',hr',hav',heq'⟩:=h l hl;have h62:=(e l hl).1;have h31:=(e l hl).2.1;have hca:=(hac_bl.2 l hl).1;rw [hsa.2 l hl];refine ⟨by omega,u',un',av',hun',hr',fun w hw=>hav' w (by simp only [mem_cons] at hw ⊢;tauto),?_⟩
   have an:g7 (nw::a::r) l=b7 a.c l+g7 (nw::r) l:=by
    simp only [g7,List.map_cons,List.sum_cons];omega
   dsimp only at heq' ⊢;rw [an];omega
 . have hsa:=k4 lanes.length ((pz+(a.c&&&b.c)) - nw.c) a.c hsub0.1 hac_bl.1
    (fun l hl=>by have:=(e l hl).2.1;have:=(hac_bl.2 l hl).1;omega)
   have hsab:=k4 lanes.length (((pz+(a.c&&&b.c)) - nw.c) - a.c) b.c hsa.1 hbc_bl.1
    (fun l hl=>by rw [hsa.2 l hl];have:=(e l hl).2.1;have:=(hac_bl.2 l hl).1;have:=(hbc_bl.2 l hl).1;omega)
   refine ⟨hsab.1,fun l hl=>?_⟩;obtain ⟨u',un',av',hun',hr',hav',heq'⟩:=h l hl;have h62:=(e l hl).1;have h31:=(e l hl).2.1;have hca:=(hac_bl.2 l hl).1;have hcb:=(hbc_bl.2 l hl).1;rw [hsab.2 l hl,hsa.2 l hl];refine ⟨by omega,u',un',av',hun',hr',hav',?_⟩
   have an:g7 (nw::a::b::r) l=b7 a.c l+b7 b.c l+g7 (nw::r) l:=by
    simp only [g7,List.map_cons,List.sum_cons];omega
   dsimp only at heq' ⊢;rw [an];omega
lemma Ql {M:ℕ} {avM_fn:ℕ->Finset ℕ} {pairs:List (ℕ×ℕ)} {lanes:List (ℕ×ℕ)}
  (t:∀ p ∈ lanes,p.1&&&M=p.1)
  {k pz:ℕ} {ws r:List J} {a nw:J}
  (aa:d9 M pairs lanes a)
  (y:nw.tt=M^^^a.tt) (ab:nw.c=a.c)
  (v:nw.tt ∈ f4 M a.tt)
  (s:ws.Perm (a::r))
  (j:o9 avM_fn lanes (k+1) 1 pz ws)
  (h:∀ l < lanes.length,32<=b7 pz l)
  (m:Bool) :
  let pz0:=pz - a.c
  let pz':=if m then pz0 - a.c else pz0
  let cws:=if m then nw::a::r else nw::r
  o9 avM_fn lanes k 0 pz' cws /\
  (pz0 < 64^lanes.length/\∀ l < lanes.length,b7 pz0 l<=62/\b7 pz0 l=b7 pz l - b7 a.c l):=by
 have hac_bl:=l8 aa;have hsub0:=k4 lanes.length pz a.c j.1 hac_bl.1 (fun l hl=>by
  have:=h l hl;have:=(hac_bl.2 l hl).1;omega)
 have f:∀ l (hl:l < lanes.length),
   let M_l:=(lanes.getD l (0,0)).1
   let lb_l:=(lanes.getD l (0,0)).2
   ∃ u' un':ℕ,∃ av':Finset ℕ,
    un'+0<=1 /\
    l6 (e5 M_l) (f4 M_l) u' un' (avM_fn M_l) av' /\
    (∀ w ∈ (nw::a::r),j0 M_l av' (w.tt&&&M_l)) /\
    b7 (pz - a.c) l+lb_l+g7 (nw::r) l=32+u'+k:=by
  intro l hl;have a2:lanes.getD l (0,0) ∈ lanes:=by
   rw [List.getD_eq_getElem?_getD,List.getElem?_eq_getElem hl];exact List.getElem_mem hl
  obtain ⟨_,u,un,av,ac,q,e,ad⟩:=j.2 l hl;have i:a ∈ ws:=s.mem_iff.mpr (by simp)
  have o:∀ x ∈ r,x ∈ ws:=fun x hx=>s.mem_iff.mpr (by simp [hx])
  have hsum_ws:g7 ws l=b7 a.c l+g7 r l:=by
   rw [Cs s l];simp only [g7,List.map_cons,List.sum_cons]
  have hsum_nwr:g7 (nw::r) l=b7 a.c l+g7 r l:=by
   simp only [g7,List.map_cons,List.sum_cons,ab]
  have hca1:=(hac_bl.2 l hl).1;have h32:=h l hl;rw [hsub0.2 l hl]
  by_cases hca0:b7 a.c l=0
  . rcases Cb (t _ a2) av (e a i) v with n | ⟨a',ha',hz'⟩
    . refine ⟨u+1,un,av,by omega,Bw q,?_,by omega⟩
      intro w hw;simp only [mem_cons] at hw
      rcases hw with rfl | z | a1
      . exact n
      . rw [z];exact e a i
      . exact e w (o w a1)
    . refine ⟨u+1,un+1,insert (nw.tt&&&(lanes.getD l (0,0)).1) av,by omega,Bz q ha' hz',?_,by omega⟩
      intro w hw;simp only [mem_cons] at hw
      rcases hw with rfl | z | a1
      . exact Or.inr (Or.inr (Finset.mem_insert_self _ _))
      . rw [z];rcases e a i with h0 | h1 | hm
        . exact Or.inl h0
        . exact Or.inr (Or.inl h1)
        . exact Or.inr (Or.inr (Finset.mem_insert_of_mem hm))
      . rcases e w (o w a1) with h0 | h1 | hm
        . exact Or.inl h0
        . exact Or.inr (Or.inl h1)
        . exact Or.inr (Or.inr (Finset.mem_insert_of_mem hm))
  . have hca1':b7 a.c l=1:=by omega
    have n:j0 (lanes.getD l (0,0)).1 av (nw.tt&&&(lanes.getD l (0,0)).1):=by
     rw [y,G6 (t _ a2)]
     rcases (r6 _ _).mp ((hac_bl.2 l hl).2 hca1') with h0 | h1
     . right;left;rw [h0,Nat.xor_zero]
     . left;rw [h1,Nat.xor_self]
    refine ⟨u,un,av,by omega,q,?_,by omega⟩
    intro w hw;simp only [mem_cons] at hw
    rcases hw with rfl | z | a1
    . exact n
    . rw [z];exact e a i
    . exact e w (o w a1)
 refine ⟨?_,hsub0.1,fun l hl=>⟨by rw [hsub0.2 l hl];have:=(j.2 l hl).1;omega,hsub0.2 l hl⟩⟩
 cases m <;> simp only [↓reduceIte,false_eq_true]
 . refine ⟨hsub0.1,fun l hl=>?_⟩
   obtain ⟨u',un',av',hun',hr',hav',heq'⟩:=f l hl;exact ⟨by rw [hsub0.2 l hl];have:=(j.2 l hl).1;omega,u',un',av',hun',hr',
    fun w hw=>hav' w (by simp only [mem_cons] at hw ⊢;tauto),heq'⟩
 . have hsa:=k4 lanes.length (pz - a.c) a.c hsub0.1 hac_bl.1
    (fun l hl=>by rw [hsub0.2 l hl];have:=h l hl;have:=(hac_bl.2 l hl).1;omega)
   refine ⟨hsa.1,fun l hl=>?_⟩;obtain ⟨u',un',av',hun',hr',hav',heq'⟩:=f l hl;have h62:=(j.2 l hl).1;have h32:=h l hl;have hca:=(hac_bl.2 l hl).1;rw [hsa.2 l hl,hsub0.2 l hl];refine ⟨by omega,u',un',av',hun',hr',hav',?_⟩
   have hsc:g7 (nw::a::r) l=b7 a.c l+g7 (nw::r) l:=by
    simp only [g7,List.map_cons,List.sum_cons];omega
   rw [hsub0.2 l hl] at heq';omega
theorem T3 {M:ℕ} {pairs lanes:List (ℕ×ℕ)}
  (i f sz ls pz:ℕ) (e:Bool) (m:ℕ->ℕ->List J->Bool) (ws:List J)
  (a2:∀ w ∈ ws,d9 M pairs lanes w)
  (aa:sz<=f) (ad:e=ble (succ sz) f) :
  ∀ p l,
   ws=l.reverse++p ->
   (t0 M (2^pairs.length - 1) i f sz ls pz ws p l (b3 l)).any (fun s=>m s.ls s.pz s.ws)=true ->
    B2 M (2^pairs.length - 1) i (b3 ws) ls pz e m ws p l=true:=by
 have t:ble sz f=true:=Nat.ble_eq.mpr aa;intro p;induction p with
 | nil=>intro _ _ h;cases h
 | cons a post ih =>
  intro l y h;simp only [t0,any_append,or_eq_true] at h;change Bool.rec (motive:=fun _=>Bool) (B2 M (2^pairs.length - 1) i (b3 ws) ls pz e m ws post (a::l)) true _=true;rw [d8,or_eq_true]
  rcases h with h1 | h2
  . left
    unfold C7 at h1
    cases hp':z3 ls a.tt (xor M a.tt)
    . simp only [hp',Bool.not_false,↓reduceIte,any_nil,false_eq_true] at h1
    cases hg':beq (land (sub pz a.c) i) i
    . simp only [hp',hg',Bool.not_true,Bool.not_false,false_eq_true,↓reduceIte,any_nil] at h1
    cases hf':q8 M (xor M a.tt) ws
    . simp only [hp',hg',hf',Bool.not_true,Bool.not_false,false_eq_true,↓reduceIte,any_nil] at h1
    simp only [hp',hg',hf',Bool.not_true,false_eq_true,↓reduceIte,any_append,j9,List.any_cons,any_nil,Bool.or_false,t,Bool.true_and,<- ad,l5,or_eq_true] at h1;simp only [W2,c0,e0,n5,j5,d8,l5];have n:beq (lor (c7 false ws) a.s1) (2^pairs.length - 1)=true:=by
     have u:a ∈ ws:=y ▸ by simp
     have hwf_a:=a2 a u;have ab:∀ r,pairs.length<=r->(c7 false ws|||a.s1).testBit r=false:=fun r hr=>by
      rw [Nat.testBit_lor,k8,l7 hwf_a];have h1:ws.any (fun w=>(e3 false w).testBit r)=false:=by
       simp only [List.any_eq_false];intro w hw;change ¬ w.s0.testBit r=true;rw [m0 (a2 w hw)];simp [show ¬ r < pairs.length by omega]
      simp [h1,show ¬ r < pairs.length by omega]
     have k:∀ (x:ℕ),lor (lor (c7 false l) (c7 false post)) a.a0=x ->
       (x=2^pairs.length - 1\/lor x a.s0=2^pairs.length - 1) ->
       lor (c7 false ws) a.s1=2^pairs.length - 1:=by
      intro x hx v;apply Nat.eq_of_testBit_eq;intro r;rw [i0,Nat.testBit_two_pow_sub_one]
      by_cases hr:r < pairs.length
      . simp only [hr,decide_true]
        have q:(x|||a.s0).testBit r=true:=by
         rcases v with rfl | v
         . rw [Nat.testBit_lor,Nat.testBit_two_pow_sub_one];simp [hr]
         . rw [<- i0,v,Nat.testBit_two_pow_sub_one];simp [hr]
        rw [<- hx] at q;have o:c7 false ws|||a.s1=((c7 false l|||c7 false post)|||a.a0)|||a.s0:=by
         rw [y,y0,U5,m4,<- Sl hwf_a];apply Nat.eq_of_testBit_eq;intro j;simp only [Nat.testBit_lor,e3,e0]
         cases (c7 false l).testBit j <;> cases (c7 false post).testBit j <;> cases a.s0.testBit j <;> cases a.a0.testBit j <;> rfl
        rw [o];exact q
      . simp only [hr,decide_false];exact ab r (Nat.le_of_not_lt hr)
     apply Nat.beq_eq.mpr
     rcases h1 with hd | hk
     . have hb:=(and_eq_true_iff.mp hd).1
       exact k _ rfl (Or.inl (Nat.beq_eq.mp hb))
     . have hb:=(and_eq_true_iff.mp (and_eq_true_iff.mp hk).1).2
       exact k _ rfl (Or.inr (Nat.beq_eq.mp hb))
    simp only [n,hp',hg',hf',↓reduceIte];rw [or_eq_true]
    rcases h1 with hd | hk
    . left;obtain ⟨hb,hn⟩:=and_eq_true_iff.mp hd;simp only [hb,hn,↓reduceIte]
    . right
      obtain ⟨h1',hn⟩:=and_eq_true_iff.mp hk;obtain ⟨h2',ac⟩:=and_eq_true_iff.mp h1';obtain ⟨ha,z⟩:=and_eq_true_iff.mp h2';simp only [ha,z,ac,hn,↓reduceIte]
  . right
    have a1:b3 (a::l)=lor (b3 l) a.s0:=by
     change a.s0|||b3 l=b3 l|||a.s0;exact Nat.or_comm _ _
    rw [<- a1] at h2;exact ih (a::l) (by simpa [List.reverse_cons,List.append_assoc] using y) h2
lemma L6 {L pz δ c:ℕ}
  (k:pz < 64^L) (h:∀ l < L,32<=b7 pz l)
  (hδ_lt:δ < 64^L) (hδ_le:∀ l < L,b7 δ l<=1)
  (i:c < 64^L) (j:∀ l < L,b7 c l<=1)
  (h1:beq (land (sub pz δ) (f0 L)) (f0 L)=true)
  (h2:beq (land (sub (sub pz δ) c) (f0 L)) (f0 L)=true) :
  beq (land (sub pz c) (f0 L)) (f0 L)=true:=by
 have hsub1:=k4 L pz δ k hδ_lt (fun l hl=>by have:=h l hl;have:=hδ_le l hl;omega)
 have f:∀ l < L,32<=b7 (pz - δ) l :=
  (r5 L (pz - δ) hsub1.1).mp (by simpa [h9,Nat.beq_eq] using h1)
 have hsub2:=k4 L (pz - δ) c hsub1.1 i (fun l hl=>by have:=f l hl;have:=j l hl;omega)
 have e:∀ l < L,32<=b7 (pz - δ - c) l :=
  (r5 L (pz - δ - c) hsub2.1).mp (by simpa [h9,Nat.beq_eq] using h2)
 have hsubc:=k4 L pz c k i (fun l hl=>by have:=h l hl;have:=j l hl;omega)
 exact Nat.beq_eq.mpr ((r5 L (pz - c) hsubc.1).mpr fun l hl=>by
  have hA:=hsub1.2 l hl;have hB:=hsub2.2 l hl;have hC:=hsubc.2 l hl;have hG:=e l hl;omega)
lemma Cc {L x1 y1 x2 y2:ℕ}
  (j:x1 < 64^L/\∀ l < L,b7 x1 l<=1)
  (h:y1 < 64^L/\∀ l < L,b7 y1 l<=1)
  (i:x2 < 64^L/\∀ l < L,b7 x2 l<=1)
  (f:y2 < 64^L/\∀ l < L,b7 y2 l<=1) :
  lor (land x1 y1) (land x2 y2) < 64^L /\
  ∀ l < L,b7 (lor (land x1 y1) (land x2 y2)) l<=1:=by
 have e:∀ a b:ℕ,a < 64^L->b < 64^L->(a&&&b) < 64^L/\(a|||b) < 64^L:=by
  intro a b ha hb;have k:(64:ℕ)^L=2^(6*L):=by rw [Nat.pow_mul]
  rw [k] at ha hb ⊢;constructor
  . exact Nat.and_lt_two_pow a hb
  . exact Nat.or_lt_two_pow ha hb
 have h1:=(e x1 y1 j.1 h.1).1;have h2:=(e x2 y2 i.1 f.1).1;refine ⟨(e _ _ h1 h2).2,fun l hl=>?_⟩;simp only [i0,h9,n3,r7];have a1:=j.2 l hl;have b1:=h.2 l hl;have a2:=i.2 l hl;have b2:=f.2 l hl
 have:∀ p q r s:ℕ,p<=1->q<=1->r<=1->s<=1->((p&&&q)|||(r&&&s))<=1:=by
  intro p q r s hp hq hr hs
  interval_cases p <;> interval_cases q <;> interval_cases r <;> interval_cases s <;> decide
 exact this _ _ _ _ a1 b1 a2 b2
lemma N4 {M:ℕ} {pairs lanes:List (ℕ×ℕ)} {w:J} (hw:d9 M pairs lanes w) :
  w.nc < 64^lanes.length/\∀ l < lanes.length,b7 w.nc l<=1:=by
 have hc:=l8 hw;have h1:m1 lanes.length < 64^lanes.length:=U0 lanes.length;have e:(64:ℕ)^lanes.length=2^(6*lanes.length):=by rw [Nat.pow_mul]
 rw [hw.hnc];refine ⟨by rw [e];exact Nat.xor_lt_two_pow (e ▸ h1) (e ▸ hc.1),fun l hl=>?_⟩
 rw [G9,F8 lanes.length l hl];have hcl:=(hc.2 l hl).1
 interval_cases b7 w.c l <;> decide
lemma Bs {M:ℕ} {pairs lanes:List (ℕ×ℕ)} {ws:List J} {a b:J} (e:Bool)
  (i:∀ w ∈ ws,d9 M pairs lanes w) (ha:a ∈ ws) (hb:b ∈ ws)
  (h:lor (b3 ws) (land (if e then lor a.lo b.lo else land a.lo b.lo)
   (xor (if e then lor a.lo b.lo else land a.lo b.lo)
        (if e then lor a.hi b.hi else land a.hi b.hi)))=2^pairs.length - 1) :
  b3 ws=2^pairs.length - 1:=by
 apply Nat.eq_of_testBit_eq;intro r;have ha':=i a ha;have hb':=i b hb;have hws_r:=congrArg (fun x=>x.testBit r) h;rw [i0,h9,q2,Nat.testBit_lor,Nat.testBit_land,Nat.testBit_xor] at hws_r;rw [<- hws_r]
 cases hb_ws:(b3 ws).testBit r
 . simp only [Bool.false_or]
   have k:a.s0.testBit r=false:=by
    by_contra h1;have ht:a.s0.testBit r=true:=by cases h2:a.s0.testBit r <;> simp_all
    have f:(b3 ws).testBit r=true:=by
     rw [l5,k8,List.any_eq_true];exact ⟨a,ha,ht⟩
    rw [f] at hb_ws;cases hb_ws
   have j:b.s0.testBit r=false:=by
    by_contra h1;have ht:b.s0.testBit r=true:=by cases h2:b.s0.testBit r <;> simp_all
    have f:(b3 ws).testBit r=true:=by
     rw [l5,k8,List.any_eq_true];exact ⟨b,hb,ht⟩
    rw [f] at hb_ws;cases hb_ws
   rw [ha'.hs0,ha'.hs1,Nat.testBit_land,Nat.testBit_xor] at k;rw [hb'.hs0,hb'.hs1,Nat.testBit_land,Nat.testBit_xor] at j
   cases e <;> simp only [false_eq_true,↓reduceIte,h9,i0,Nat.testBit_land,Nat.testBit_lor] <;>
   cases hal:a.lo.testBit r <;> cases hah:a.hi.testBit r <;> cases hbl:b.lo.testBit r <;> cases hbh:b.hi.testBit r <;> simp_all
 . simp
theorem Sj {M:ℕ} {pairs lanes:List (ℕ×ℕ)} (e sz ls pz:ℕ)
  (m:ℕ->ℕ->List J->Bool) (ws:List J)
  (al:(ws.map J.tt).Nodup) (aj:∀ w ∈ ws,d9 M pairs lanes w)
  (n:pz < 64^lanes.length) (q:∀ l < lanes.length,32<=b7 pz l)
  (ak:succ sz=e) :
  (i2 M (2^pairs.length - 1) (f0 lanes.length) true e sz ls pz ws ws [] 0).any (fun s=>m s.ls s.pz s.ws)=true ->
   D5 M (2^pairs.length - 1) (f0 lanes.length) (shiftRight (f0 lanes.length) 5) (b3 ws) ls pz m ws (f3 pz (f0 lanes.length) ws)=true:=by
 let guard:=f0 lanes.length
 let m60:=2^pairs.length - 1
 have af:ble (sub sz 1) e=true:=Nat.ble_eq.mpr (by change sz - 1<=e;omega)
 have ae:ble sz e=true:=Nat.ble_eq.mpr (by omega)
 have ad:ble (succ sz) e=true:=Nat.ble_eq.mpr (by omega)
 have ai:beq sz e=false:=by cases h:beq sz e with | false=>rfl | true=>have:=Nat.beq_eq.mp h;omega
 have ah:beq (succ sz) e=true:=Nat.beq_eq.mpr ak;have ag:beq (succ (succ sz)) e=false:=by cases h:beq (succ (succ sz)) e with | false=>rfl | true=>have:=Nat.beq_eq.mp h;omega
 have y:∀ (r:Bool) a b i j f,
   ws=i.reverse++a::(j.reverse++b::f) ->
   (j1 M m60 guard true e sz ls pz ws a b a.s1 b.s1 (lor (b5 i) (b5 j)) (g8 i j f) f r).any (fun s=>m s.ls s.pz s.ws)=true ->
   h8 ls a.tt b.tt (if r then lor a.tt b.tt else land a.tt b.tt)=true /\
   (if r then o7 M m60 guard (shiftRight guard 5) pz (beq (b3 ws) m60) m ws
    a (beq (land (sub pz a.c) guard) guard) b (beq (land (sub pz b.c) guard) guard)
    (lor (b5 i) (b5 j)) (b5 f) i j (f3 pz guard f) (lor a.tt b.tt)
    else o6 m60 guard (shiftRight guard 5) pz (beq (b3 ws) m60) m ws
    a (beq (land (sub pz a.c) guard) guard) b (beq (land (sub pz b.c) guard) guard)
    (lor (b5 i) (b5 j)) (b5 f) i j (f3 pz guard f) (land a.tt b.tt))=true:=by
  intro r a b i j f v h;have u:a ∈ ws:=v ▸ by simp
  have t:b ∈ ws:=v ▸ by simp
  have hwf_a:=aj a u;have hwf_b:=aj b t;have p:a.c < 64^lanes.length/\∀ l < lanes.length,b7 a.c l<=1 :=
   ⟨(l8 hwf_a).1,fun l hl=>((l8 hwf_a).2 l hl).1⟩
  have o:b.c < 64^lanes.length/\∀ l < lanes.length,b7 b.c l<=1 :=
   ⟨(l8 hwf_b).1,fun l hl=>((l8 hwf_b).2 l hl).1⟩
  have hδ_and:=Cc
   ⟨hwf_a.ha.1,fun l hl=>(hwf_a.ha.2 l hl).1⟩ (N4 hwf_b)
   ⟨hwf_b.ha.1,fun l hl=>(hwf_b.ha.2 l hl).1⟩ (N4 hwf_a)
  have hδ_or:=Cc
   ⟨hwf_a.hb.1,fun l hl=>(hwf_a.hb.2 l hl).1⟩ (N4 hwf_b)
   ⟨hwf_b.hb.1,fun l hl=>(hwf_b.hb.2 l hl).1⟩ (N4 hwf_a)
  cases r <;> (
   unfold j1 at h;simp only [false_eq_true,↓reduceIte,af,ae,ad,ai,ah,ag,
    Bool.not_false,Bool.true_and,Bool.false_and,Bool.true_or,Bool.false_or,Bool.and_true,k3] at h
   first
   | (
    cases k:h8 ls a.tt b.tt (land a.tt b.tt)
    . simp only [k,Bool.not_false,↓reduceIte,any_nil,false_eq_true] at h
    cases hgd:beq (land (sub pz (lor (land a.a b.nc) (land b.a a.nc))) guard) guard
    . simp only [k,hgd,Bool.not_true,Bool.not_false,false_eq_true,↓reduceIte,any_nil] at h
    cases hf:k9 (land a.tt b.tt) ws
    . simp only [k,hgd,hf,Bool.not_true,Bool.not_false,false_eq_true,↓reduceIte,any_nil] at h
    simp only [k,hgd,hf,Bool.not_true,false_eq_true,↓reduceIte,any_append,j9,k0,or_eq_true] at h)
   | (
    cases k:h8 ls a.tt b.tt (lor a.tt b.tt)
    . simp only [k,Bool.not_false,↓reduceIte,any_nil,false_eq_true] at h
    cases hgd:beq (land (sub pz (lor (land a.b b.nc) (land b.b a.nc))) guard) guard
    . simp only [k,hgd,Bool.not_true,Bool.not_false,false_eq_true,↓reduceIte,any_nil] at h
    cases hf:l3 M (lor a.tt b.tt) ws
    . simp only [k,hgd,hf,Bool.not_true,Bool.not_false,false_eq_true,↓reduceIte,any_nil] at h
    simp only [k,hgd,hf,Bool.not_true,false_eq_true,↓reduceIte,any_append,j9,k0,or_eq_true] at h)
   refine ⟨k,?_⟩;simp only [o6,o7,false_eq_true,↓reduceIte];apply g1 hgd;rw [d8,d8,d8,or_eq_true,or_eq_true,or_eq_true]
   rcases h with ((h1 | h2) | h3) | h4
   . left
     obtain ⟨hb,hn⟩:=and_eq_true_iff.mp h1;simp only [<- k3] at hb;apply g1 hb
     first | unfold H0 | unfold H4
     apply g1 hf
     (first | unfold i4 | unfold i5);simp only [j5,n0];exact hn
   . right;left
     obtain ⟨h1',h2'⟩:=and_eq_true_iff.mp h2;obtain ⟨h1'',ac⟩:=and_eq_true_iff.mp h1';obtain ⟨ab,hb⟩:=and_eq_true_iff.mp h1'';obtain ⟨a1,hn⟩:=and_eq_true_iff.mp h2';have an:beq (land (sub pz a.c) guard) guard=true:=by
      first
      | exact L6 n q hδ_and.1 hδ_and.2 p.1 p.2 hgd ab
      | exact L6 n q hδ_or.1 hδ_or.2 p.1 p.2 hgd ab
     apply g1 an;simp only [<- k3] at hb;apply g1 hb
     first | unfold A9 | unfold B1
     apply g1 ab;simp only [<- k3] at ac;apply g1 ac
     first
     | (have hd:=x7 m60 (f5 guard false a b) a i j (f3 pz guard f);simp only [f5,false_eq_true,↓reduceIte,n0] at hd;rw [<- hd] at a1)
     | (have hd:=x7 m60 (f5 guard true a b) a i j (f3 pz guard f);simp only [f5,false_eq_true,↓reduceIte,n0] at hd;rw [<- hd] at a1)
     apply g1 a1;apply g1 hf;(first | unfold i4 | unfold i5);simp only [j5,n0];exact hn
   . right;right;left
     obtain ⟨h1',h2'⟩:=and_eq_true_iff.mp h3;obtain ⟨h1'',ac⟩:=and_eq_true_iff.mp h1';obtain ⟨aa,hb⟩:=and_eq_true_iff.mp h1'';obtain ⟨a1,hn⟩:=and_eq_true_iff.mp h2';have am:beq (land (sub pz b.c) guard) guard=true:=by
      first
      | exact L6 n q hδ_and.1 hδ_and.2 o.1 o.2 hgd aa
      | exact L6 n q hδ_or.1 hδ_or.2 o.1 o.2 hgd aa
     apply g1 am;simp only [<- k3] at hb;apply g1 hb
     first | unfold A9 | unfold B1
     apply g1 aa;simp only [<- k3] at ac;apply g1 ac
     first
     | (have hd:=x7 m60 (f5 guard false a b) b i j (f3 pz guard f);simp only [f5,false_eq_true,↓reduceIte,n0] at hd;rw [<- hd] at a1)
     | (have hd:=x7 m60 (f5 guard true a b) b i j (f3 pz guard f);simp only [f5,false_eq_true,↓reduceIte,n0] at hd;rw [<- hd] at a1)
     apply g1 a1;apply g1 hf;(first | unfold i4 | unfold i5);simp only [j5,n0];exact hn
   . right;right;right
     obtain ⟨z,h2'⟩:=and_eq_true_iff.mp h4;obtain ⟨x,hn⟩:=and_eq_true_iff.mp h2'
     first
     | (have hc:=(L8 (f5 guard false a b) a b i j f).symm;simp only [f5,false_eq_true,↓reduceIte] at hc;rw [<- v] at hc;rw [<- hc] at x;have hws_eq:=Bs false aj u t (Nat.beq_eq.mp x);have a2:beq (b3 ws) m60=true:=Nat.beq_eq.mpr hws_eq;apply g1 a2;unfold V0;apply g1 z;rw [hws_eq] at x;apply g1 x)
     | (have hc:=(L8 (f5 guard true a b) a b i j f).symm;simp only [f5,false_eq_true,↓reduceIte] at hc;rw [<- v] at hc;rw [<- hc] at x;have hws_eq:=Bs true aj u t (Nat.beq_eq.mp x);have a2:beq (b3 ws) m60=true:=Nat.beq_eq.mpr hws_eq;apply g1 a2;unfold V2;apply g1 z;rw [hws_eq] at x;apply g1 x)
     apply g1 hf;(first | unfold i4 | unfold i5);simp only [j5,n0];exact hn)
 change _->D5 M m60 guard (shiftRight guard 5) (b3 ws) ls pz m ws (f3 pz guard ws)=true;rw [Ch];rw [Cf pz guard ls _ _
  (fun a b pm1 suf1 _ _ i j f tt=>o6 m60 guard (shiftRight guard 5) pz (beq (b3 ws) m60) m ws a (beq (land (sub pz a.c) guard) guard) b (beq (land (sub pz b.c) guard) guard) pm1 suf1 i j (f3 pz guard (i7 f)) tt)
  (fun a b pm1 suf1 _ _ i j f tt=>o7 M m60 guard (shiftRight guard 5) pz (beq (b3 ws) m60) m ws a (beq (land (sub pz a.c) guard) guard) b (beq (land (sub pz b.c) guard) guard) pm1 suf1 i j (f3 pz guard (i7 f)) tt)
  (fun a b pm1 i j f tt=>by simp only [j8])
  (fun a b pm1 i j f tt=>by simp only [j8])
  ws]
 exact T2 M m60 guard e sz ls pz m ws al _ _
  (fun a b i j f v h=>by have ⟨hp,hd⟩:=y false a b i j f v h;exact ⟨hp,by simpa only [j8,false_eq_true,↓reduceIte] using hd⟩)
  (fun a b i j f v h=>by have ⟨hp,hd⟩:=y true a b i j f v h;exact ⟨hp,by simpa only [j8,↓reduceIte] using hd⟩)
theorem Si (m q f e ls pz:ℕ) (n:ℕ->ℕ->List J->Bool) (ws:List J)
  (ab:(ws.map J.tt).Nodup) :
  (i2 m q f true e e ls pz ws ws [] 0).any (fun s=>n s.ls s.pz s.ws)=true ->
   I1 m q f (shiftRight f 5) ls pz n ws (e4 ws)=true:=by
 have v:ble (sub e 1) e=true:=Nat.ble_eq.mpr (by change e - 1<=e;omega)
 have u:ble e e=true:=Nat.ble_eq.mpr (le_refl _);have t:ble (succ e) e=false:=by cases h:ble (succ e) e with | false=>rfl | true=>have:=Nat.ble_eq.mp h;omega
 have y:beq e e=true:=Nat.beq_eq.mpr rfl;have x:beq (succ e) e=false:=by cases h:beq (succ e) e with | false=>rfl | true=>have:=Nat.beq_eq.mp h;omega
 have p:∀ (o:Bool) a b k l i,
   ws=k.reverse++a::(l.reverse++b::i) ->
   (j1 m q f true e e ls pz ws a b a.s1 b.s1 (lor (b5 k) (b5 l)) (g8 k l i) i o).any (fun s=>n s.ls s.pz s.ws)=true ->
   h8 ls a.tt b.tt (if o then lor a.tt b.tt else land a.tt b.tt)=true /\
   y4 m q f pz n ws o a b k l i=true:=by
  intro o a b k l i _ h
  cases o <;> (
   unfold j1 at h;simp only [false_eq_true,↓reduceIte,v,u,t,y,x,
    Bool.not_false,Bool.true_and,Bool.false_and,Bool.true_or,Bool.false_or,Bool.and_true,k3] at h
   first
   | (
    cases j:h8 ls a.tt b.tt (land a.tt b.tt)
    . simp only [j,Bool.not_false,↓reduceIte,any_nil,false_eq_true] at h
    cases hgd:beq (land (sub pz (lor (land a.a b.nc) (land b.a a.nc))) f) f
    . simp only [j,hgd,Bool.not_true,Bool.not_false,false_eq_true,↓reduceIte,any_nil] at h
    cases hf:k9 (land a.tt b.tt) ws
    . simp only [j,hgd,hf,Bool.not_true,Bool.not_false,false_eq_true,↓reduceIte,any_nil] at h
    simp only [j,hgd,hf,Bool.not_true,false_eq_true,↓reduceIte,any_append,any_nil,j9,k0,or_eq_true,Bool.or_false] at h)
   | (
    cases j:h8 ls a.tt b.tt (lor a.tt b.tt)
    . simp only [j,Bool.not_false,↓reduceIte,any_nil,false_eq_true] at h
    cases hgd:beq (land (sub pz (lor (land a.b b.nc) (land b.b a.nc))) f) f
    . simp only [j,hgd,Bool.not_true,Bool.not_false,false_eq_true,↓reduceIte,any_nil] at h
    cases hf:l3 m (lor a.tt b.tt) ws
    . simp only [j,hgd,hf,Bool.not_true,Bool.not_false,false_eq_true,↓reduceIte,any_nil] at h
    simp only [j,hgd,hf,Bool.not_true,false_eq_true,↓reduceIte,any_append,any_nil,j9,k0,or_eq_true,Bool.or_false] at h)
   refine ⟨j,?_⟩;simp only [y4,false_eq_true,↓reduceIte];rw [c0];apply g1 hgd;rw [c0,c0,c0,c0,c0,d8,d8,or_eq_true,or_eq_true]
   rcases h with (h1 | h2) | h3
   . left
     obtain ⟨h1',h2'⟩:=and_eq_true_iff.mp h1;obtain ⟨hb,z⟩:=and_eq_true_iff.mp h1';obtain ⟨a1,hn⟩:=and_eq_true_iff.mp h2';rw [c0];simp only [<- k3] at hb;apply g1 hb;rw [c0];simp only [<- k3] at z;rw [<- d8] at z;apply g1 z
     first
     | (have hd:=M1 q (f5 f false a b) k l (e4 i);simp only [f5,false_eq_true,↓reduceIte,j8] at hd;rw [<- hd] at a1)
     | (have hd:=M1 q (f5 f true a b) k l (e4 i);simp only [f5,false_eq_true,↓reduceIte,j8] at hd;rw [<- hd] at a1)
     apply g1 a1;apply g1 hf;(first | unfold i4 | unfold i5);simp only [c0,j5,j8];exact hn
   . right;left
     obtain ⟨aa,h2'⟩:=and_eq_true_iff.mp h2;obtain ⟨r,hn⟩:=and_eq_true_iff.mp h2'
     first
     | (have hc:=(x8 (f5 f false a b) a k l i).symm;simp only [f5,false_eq_true,↓reduceIte] at hc;rw [<- hc] at r)
     | (have hc:=(x8 (f5 f true a b) a k l i).symm;simp only [f5,false_eq_true,↓reduceIte] at hc;rw [<- hc] at r)
     apply g1 r;rw [c0];apply g1 aa;apply g1 hf;rw [c0]
     (first | unfold i4 | unfold i5);simp only [c0,j5,j8];exact hn
   . right;right
     obtain ⟨a2,h2'⟩:=and_eq_true_iff.mp h3;obtain ⟨r,hn⟩:=and_eq_true_iff.mp h2'
     first
     | (have hc:=(x8 (f5 f false a b) b k l i).symm;simp only [f5,false_eq_true,↓reduceIte] at hc;rw [<- hc] at r)
     | (have hc:=(x8 (f5 f true a b) b k l i).symm;simp only [f5,false_eq_true,↓reduceIte] at hc;rw [<- hc] at r)
     apply g1 r;rw [c0];apply g1 a2;apply g1 hf;rw [c0]
     (first | unfold i4 | unfold i5);simp only [c0,j5,j8];exact hn)
 unfold I1;exact T2 m q f e e ls pz n ws ab _ _
  (fun a b k l i hws h=>by
   have ⟨hp,hd⟩:=p false a b k l i hws h;exact ⟨hp,by simpa only [y4,c0,false_eq_true,↓reduceIte] using hd⟩)
  (fun a b k l i hws h=>by
   have ⟨hp,hd⟩:=p true a b k l i hws h;exact ⟨hp,by simpa only [y4,c0,↓reduceIte] using hd⟩)
theorem Sk (k q f e sz ls pz:ℕ) (l:ℕ->ℕ->List J->Bool) (ws:List J)
  (a2:(ws.map J.tt).Nodup) (hsz:succ sz < e) :
  (i2 k q f true e sz ls pz ws ws [] 0).any (fun s=>l s.ls s.pz s.ws)=true ->
   I2 k q f (shiftRight f 5) ls pz (beq (succ (succ sz)) e) l ws (e4 ws)=true:=by
 have v:ble (sub sz 1) e=true:=Nat.ble_eq.mpr (by change sz - 1<=e;omega)
 have u:ble sz e=true:=Nat.ble_eq.mpr (by omega)
 have t:ble (succ sz) e=true:=Nat.ble_eq.mpr (by omega)
 have y:beq sz e=false:=by cases h:beq sz e with | false=>rfl | true=>have:=Nat.beq_eq.mp h;omega
 have x:beq (succ sz) e=false:=by cases h:beq (succ sz) e with | false=>rfl | true=>have:=Nat.beq_eq.mp h;omega
 have p:∀ (m:Bool) a b n o j,
   ws=n.reverse++a::(o.reverse++b::j) ->
   (j1 k q f true e sz ls pz ws a b a.s1 b.s1 (lor (b5 n) (b5 o)) (g8 n o j) j m).any (fun s=>l s.ls s.pz s.ws)=true ->
   h8 ls a.tt b.tt (if m then lor a.tt b.tt else land a.tt b.tt)=true /\
   y5 k q f e sz pz l ws m a b n o j=true:=by
  intro m a b n o j _ h
  cases m <;> (
   unfold j1 at h;simp only [false_eq_true,↓reduceIte,v,u,t,y,x,
    Bool.not_false,Bool.true_and,Bool.false_and,Bool.true_or,Bool.false_or,Bool.and_true,k3] at h
   first
   | (
    cases i:h8 ls a.tt b.tt (land a.tt b.tt)
    . simp only [i,Bool.not_false,↓reduceIte,any_nil,false_eq_true] at h
    cases hgd:beq (land (sub pz (lor (land a.a b.nc) (land b.a a.nc))) f) f
    . simp only [i,hgd,Bool.not_true,Bool.not_false,false_eq_true,↓reduceIte,any_nil] at h
    cases hf:k9 (land a.tt b.tt) ws
    . simp only [i,hgd,hf,Bool.not_true,Bool.not_false,false_eq_true,↓reduceIte,any_nil] at h
    simp only [i,hgd,hf,Bool.not_true,false_eq_true,↓reduceIte,any_append,j9,k0,or_eq_true] at h)
   | (
    cases i:h8 ls a.tt b.tt (lor a.tt b.tt)
    . simp only [i,Bool.not_false,↓reduceIte,any_nil,false_eq_true] at h
    cases hgd:beq (land (sub pz (lor (land a.b b.nc) (land b.b a.nc))) f) f
    . simp only [i,hgd,Bool.not_true,Bool.not_false,false_eq_true,↓reduceIte,any_nil] at h
    cases hf:l3 k (lor a.tt b.tt) ws
    . simp only [i,hgd,hf,Bool.not_true,Bool.not_false,false_eq_true,↓reduceIte,any_nil] at h
    simp only [i,hgd,hf,Bool.not_true,false_eq_true,↓reduceIte,any_append,j9,k0,or_eq_true] at h)
   refine ⟨i,?_⟩;simp only [y5,false_eq_true,↓reduceIte];rw [c0];apply g1 hgd;rw [c0,c0,c0,c0,d8,d8,d8,or_eq_true,or_eq_true,or_eq_true]
   rcases h with ((h1 | h2) | h3) | h4
   . left;obtain ⟨hb,hn⟩:=and_eq_true_iff.mp h1
     simp only [<- k3] at hb;apply g1 hb;apply g1 hf;rw [c0,c0]
     (first | unfold i4 | unfold i5);simp only [c0,j5,j8];exact hn
   . right;left;obtain ⟨h1',hn⟩:=and_eq_true_iff.mp h2;obtain ⟨a1,hb⟩:=and_eq_true_iff.mp h1'
     simp only [<- k3] at hb;apply g1 hb;rw [c0];apply g1 a1;apply g1 hf;rw [c0,c0]
     (first | unfold i4 | unfold i5);simp only [c0,j5,j8];exact hn
   . right;right;left;obtain ⟨h1',hn⟩:=and_eq_true_iff.mp h3;obtain ⟨z,hb⟩:=and_eq_true_iff.mp h1'
     simp only [<- k3] at hb;apply g1 hb;rw [c0];apply g1 z;apply g1 hf;rw [c0,c0]
     (first | unfold i4 | unfold i5);simp only [c0,j5,j8];exact hn
   . right;right;right;obtain ⟨r,h2'⟩:=and_eq_true_iff.mp h4
     rw [c0];apply g1 r;apply g1 hf;rw [c0,c0]
     (first | unfold i4 | unfold i5);simp only [c0,j5,j8]
     cases hc:beq (succ (succ sz)) e
     . simp only [hc,false_eq_true,↓reduceIte] at h2' ⊢;exact h2'
     . simp only [hc,↓reduceIte] at h2' ⊢;obtain ⟨aa,hn⟩:=and_eq_true_iff.mp h2';exact g1 aa hn)
 unfold I2;exact T2 k q f e sz ls pz l ws a2 _ _
  (fun a b n o j hws h=>by
   have ⟨hp,hd⟩:=p false a b n o j hws h;exact ⟨hp,by simpa only [y5,c0,false_eq_true,↓reduceIte] using hd⟩)
  (fun a b n o j hws h=>by
   have ⟨hp,hd⟩:=p true a b n o j hws h;exact ⟨hp,by simpa only [y5,c0,↓reduceIte] using hd⟩)
theorem Sd {M target:ℕ} {pairs lanes:List (ℕ×ℕ)} (i k:ℕ) (nb:Bool) (e:h7)
  (p:(e.ws.map J.tt).Nodup) (o:∀ w ∈ e.ws,d9 M pairs lanes w)
  (j:e.pz < 64^lanes.length) (n:∀ l < lanes.length,32<=b7 e.pz l)
  (s:e.ws.length<=k+4) :
  (r9 target e.ws||(q9 M (2^pairs.length - 1) (f0 lanes.length) (k+2) (nb,e)).any
   (fun q=>j2 M target i (2^pairs.length - 1) (f0 lanes.length) (k+2) q.1 q.2.ls q.2.pz q.2.ws))=true ->
   j2 M target i (2^pairs.length - 1) (f0 lanes.length) (k+3) nb e.ls e.pz e.ws=true:=by
 have m:ble (g4 e.ws) (succ (succ (k+2)))=true:=by
  rw [u3];exact Nat.ble_eq.mpr s
 cases nb
 . unfold j2 q9
   simp only [false_eq_true,↓reduceIte,Bool.not_false,Bool.true_or,M3];unfold N3;simp only [c0,d8,e0,n5,N6,l5,m,↓reduceIte,or_eq_true];intro h
   rcases h with hg | f
   . exact Or.inl hg
   . right
     cases hc:beq (c7 false e.ws) (2^pairs.length - 1)
     . simp [hc] at f
     . simp only [hc,↓reduceIte,List.any_map,Function.comp_def,false_eq_true] at f ⊢
       cases hsz:beq (g4 e.ws) (succ (succ (k+2)))
       . simp only [hsz,↓reduceIte,false_eq_true]
         have x:g4 e.ws<=succ (k+2):=by
          rw [u3] at hsz ⊢;have hne:e.ws.length≠k+4:=fun he=>by rw [Nat.beq_eq.mpr he] at hsz;cases hsz
          omega
         rw [Co M (2^pairs.length - 1) (f0 lanes.length) (succ (k+2)) (g4 e.ws) e.ls e.pz _ e.ws x];exact f
       . simp only [hsz,↓reduceIte]
         rw [Nat.beq_eq.mp hsz] at f;rw [M4 M (2^pairs.length - 1) (f0 lanes.length) (succ (k+2)) e.ls e.pz _ e.ws];exact f
 . unfold j2 q9
   simp only [↓reduceIte,Bool.not_true,Bool.false_or,M3];unfold N7;simp only [c0,d8,e0,n5,N6,Dg,Dc,l5,m,↓reduceIte,or_eq_true];intro h
   rcases h with hg | f
   . exact Or.inl hg
   . right
     cases hszT:beq (g4 e.ws) (succ (succ (k+2)))
     . simp only [hszT,↓reduceIte,false_eq_true,any_append,List.any_map,Function.comp_def,or_eq_true] at f ⊢
       have r:g4 e.ws≠k+4:=fun he=>by rw [Nat.beq_eq.mpr he] at hszT;cases hszT
       rw [u3] at r
       cases hsz0:beq (g4 e.ws) (succ (k+2))
       . simp only [hsz0,↓reduceIte,false_eq_true]
         have hne0:e.ws.length≠k+3:=fun he=>by rw [u3,Nat.beq_eq.mpr he] at hsz0;cases hsz0
         cases hsz1:beq (succ (g4 e.ws)) (succ (k+2))
         . simp only [hsz1,↓reduceIte,false_eq_true,or_eq_true]
           have hne1:succ e.ws.length≠k+3:=fun he=>by rw [u3,Nat.beq_eq.mpr he] at hsz1;cases hsz1
           have v:succ (g4 e.ws) < succ (k+2):=by rw [u3];omega
           rcases f with hb | hu
           . left;exact Sk M (2^pairs.length - 1) (f0 lanes.length) (succ (k+2)) (g4 e.ws) e.ls e.pz _ e.ws p v hb
           . right;rw [<- l5];exact T3 (f0 lanes.length) (succ (k+2)) (g4 e.ws) e.ls e.pz true _ e.ws o (by rw [u3];omega) (Nat.ble_eq.mpr (by rw [u3];omega)).symm e.ws [] rfl hu
         . simp only [hsz1,↓reduceIte,or_eq_true]
           have t:succ (g4 e.ws)=succ (k+2):=Nat.beq_eq.mp hsz1
           rcases f with hb | hu
           . left;rw [<- l5];exact Sj (succ (k+2)) (g4 e.ws) e.ls e.pz _ e.ws p o j n t hb
           . right;rw [<- l5];exact T3 (f0 lanes.length) (succ (k+2)) (g4 e.ws) e.ls e.pz true _ e.ws o (by rw [u3];omega) (Nat.ble_eq.mpr (by rw [u3];omega)).symm e.ws [] rfl hu
       . simp only [hsz0,↓reduceIte,or_eq_true]
         have u:g4 e.ws=succ (k+2):=Nat.beq_eq.mp hsz0
         rcases f with hb | hu
         . left;rw [u] at hb;exact Si M (2^pairs.length - 1) (f0 lanes.length) (succ (k+2)) e.ls e.pz _ e.ws p hb
         . right
           have y:false=ble (succ (g4 e.ws)) (succ (k+2)):=by
            cases hb2:ble (succ (g4 e.ws)) (succ (k+2))
            . rfl
            . have:=Nat.ble_eq.mp hb2;omega
           rw [<- l5];exact T3 (f0 lanes.length) (succ (k+2)) (g4 e.ws) e.ls e.pz false _ e.ws o (by omega) y e.ws [] rfl hu
     . simp only [hszT,↓reduceIte] at f ⊢
       cases hc:beq (c7 false e.ws) (2^pairs.length - 1)
       . simp [hc] at f
       . simp only [hc,↓reduceIte,List.any_map,Function.comp_def,false_eq_true] at f ⊢
         rw [Nat.beq_eq.mp hszT] at f;rw [M4 M (2^pairs.length - 1) (f0 lanes.length) (succ (k+2)) e.ls e.pz _ e.ws];exact f
lemma Ta {M target:ℕ} {avM_fn:ℕ->Finset ℕ} {pairs:List (ℕ×ℕ)} {lanes:List (ℕ×ℕ)}
  (hp:∀ pq ∈ pairs,M.testBit pq.1=true/\target.testBit pq.1=true /\
            M.testBit pq.2=true/\target.testBit pq.2=false)
  (ax:∀ p ∈ lanes,p.1&&&M=p.1/\target&&&p.1≠0/\target&&&p.1≠p.1 /\
   1<=p.2/\¬ j4 (e5 p.1) (f4 p.1) (target&&&p.1) (p.2 - 1) 1 (avM_fn p.1))
  {k ls pz:ℕ} {nb:Bool} {zs:List ℕ} {ws:List J}
  (ci:(ws.map J.tt).Nodup) (cd:∀ w ∈ ws,d9 M pairs lanes w)
  (bl:o9 avM_fn lanes (k+3) nb.toNat pz ws)
  (ba:l9 (e5 M) (f4 M) target nb.toNat ls zs (ws.map J.tt).toFinset)
  (bj:zs.length<=k+3) (dl:ws.map J.tt≠[target]) :
  ∃ (c:h7) (nb':Bool),
   (if !nb||beq ws.length (k+4) then
     c7 false ws=2^pairs.length - 1/\nb'=false /\
     c ∈ i2 M (2^pairs.length - 1) (f0 lanes.length) false (k+3) ws.length ls pz ws ws [] 0
    else
     (nb'=true/\c ∈ i2 M (2^pairs.length - 1) (f0 lanes.length) true (k+3) ws.length ls pz ws ws [] 0) \/
     (nb'=false/\c ∈ t0 M (2^pairs.length - 1) (f0 lanes.length) (k+3) ws.length ls pz ws ws [] 0)) /\
   ∃ zs',zs'.length<=k+2 /\
    (c.ws.map J.tt).Nodup/\(∀ w ∈ c.ws,d9 M pairs lanes w) /\
    o9 avM_fn lanes (k+2) nb'.toNat c.pz c.ws /\
    l9 (e5 M) (f4 M) target nb'.toNat c.ls zs' (c.ws.map J.tt).toFinset:=by
 have htr:=m3 ba
 cases zs with
 | nil =>
  obtain ⟨x,rfl,hx⟩:=L9 ci ba;exact absurd (by simp [hx]) dl
 | cons z zs' =>
  let m60:=2^pairs.length - 1
  let gd:=f0 lanes.length
  have b2:∀ l < lanes.length,32<=b7 pz l :=
   (r5 lanes.length pz bl.1).mp (C4 ax ci cd bl htr bj)
  have hle':zs'.length<=k+2:=by simp only [length_cons] at bj;omega
  have ai:∀ (cw:ℕ) (rest:Finset ℕ) (htl_tr:i3 (e5 M) (f4 M) target cw zs' (insert z rest))
    (bx bz:Bool) (dd cpz:ℕ) (cws:List J),
    (cws.map J.tt).Nodup->(∀ w ∈ cws,d9 M pairs lanes w) ->
    (cws.map J.tt).toFinset=insert z rest ->
    (bx=true->cws.length=k+3)->(bz=true->cws.length=k+2) ->
    ⟨dd,cpz,cws⟩ ∈ y9 m60 bx bz dd cpz cws:=by
   intro cw rest htl_tr bx bz dd cpz cws hnc n ak hT hS;unfold y9;cases bx
   . simp only [false_eq_true,↓reduceIte]
     cases bz
     . simp
     . have hd:=T1 hp hnc n (ak ▸ htl_tr) hle' (hS rfl)
       simp [hd,m60]
   . have h0:=A6 hp hnc n (ak ▸ htl_tr) hle' (hT rfl)
     simp [h0,m60]
  rcases ba with ⟨s',⟨⟨A,rest,⟨a_tt,b_tt,cv,rfl,hz⟩,bc,b0,hs,rfl⟩,y⟩ |
            ⟨di,⟨A,rest,⟨a_tt,rfl,hz⟩,bc,b0,hs,rfl⟩,y⟩⟩
  . have htl_tr:=m3 y
    have bo:z ∉ rest:=fun hm=>b0 (hs ▸ Finset.mem_union_right _ hm);have htr_card:=m7 htl_tr;rw [Finset.card_insert_of_notMem bo] at htr_card;have be:a_tt ∈ ws.map J.tt:=List.mem_toFinset.mp (hs ▸ Finset.mem_union_left _ (by simp))
    have cu:b_tt ∈ ws.map J.tt:=List.mem_toFinset.mp (hs ▸ Finset.mem_union_left _ (by simp))
    obtain ⟨wa,bt,rfl⟩:=mem_map.mp be;obtain ⟨wb,bs,rfl⟩:=mem_map.mp cu;have cx:wa≠wb:=fun he=>cv (congrArg J.tt he);have go:∀ {d:Bool} {nu_out:ℕ} {a b:J} {l0 l1 post:List J},
      nu_out<=nb.toNat ->
      ws=l0++(a::(l1++(b::post))) ->
      (ws.map J.tt).toFinset=({a.tt,b.tt}:Finset ℕ) ∪ rest ->
      z ∈ e5 M a.tt b.tt ->
      (ls=0\/ls=a.tt\/ls=b.tt\/ls < z) ->
      l9 (e5 M) (f4 M) target nu_out z zs' (insert z rest) ->
      (∀ cws:List J,(cws.map J.tt).Nodup->(∀ w ∈ cws,d9 M pairs lanes w) ->
       (cws.map J.tt).toFinset=insert z rest->c7 d cws=m60) ->
      ∃ c ∈ i2 M m60 gd d (k+3) ws.length ls pz ws ws [] 0,
       ∃ zs',zs'.length<=k+2 /\
        (c.ws.map J.tt).Nodup/\(∀ w ∈ c.ws,d9 M pairs lanes w) /\
        o9 avM_fn lanes (k+2) nu_out c.pz c.ws /\
        l9 (e5 M) (f4 M) target nu_out c.ls zs' (c.ws.map J.tt).toFinset:=by
     intro d nu_out a b l0 l1 post cs bi cl hz' ca aj ct;have htl_tr_out:=m3 aj
     let r:=l0++l1++post
     have q:ws.Perm (a::b::r):=by
      rw [bi];have p1:(l0++(a::(l1++(b::post)))).Perm (a::(l0++(l1++(b::post)))):=List.perm_middle;have p2:(l0++(l1++(b::post))).Perm (b::(l0++l1++post)):=by
       simpa [List.append_assoc] using (List.perm_middle (l₁:=l0++l1) (a:=b) (l₂:=post))
      exact p1.trans (p2.cons a)
     have al:((a::b::r).map J.tt).Nodup:=(q.map J.tt).nodup_iff.mp ci;have aw:a.tt ∉ r.map J.tt:=fun hm=>(List.nodup_cons.mp al).1 (List.mem_cons_of_mem _ hm);have br:b.tt ∉ r.map J.tt:=(List.nodup_cons.mp (List.nodup_cons.mp al).2).1;have ap:(r.map J.tt).Nodup:=(List.nodup_cons.mp (List.nodup_cons.mp al).2).2;have hab':a.tt≠b.tt:=fun he=>(List.nodup_cons.mp al).1 (by simp [he])
     have cp:ws.length=r.length+2:=by simpa using q.length_eq
     have a2:d9 M pairs lanes a:=cd a (q.mem_iff.mpr (by simp))
     have ao:d9 M pairs lanes b:=cd b (q.mem_iff.mpr (by simp))
     have an:∀ w ∈ r,d9 M pairs lanes w:=fun w hw=>cd w (q.mem_iff.mpr (by simp [hw]))
     have hz_props:=Finset.mem_filter.mp hz';have ce:q8 M z ws=true :=
      Cq hz_props.2.1 hz_props.2.2 (fun hm=>b0 (List.mem_toFinset.mpr hm))
     have cr:h8 ls a.tt b.tt z=true:=Uj ls a.tt b.tt z ca;have cz:∃ isOr:Bool,z=if isOr then a.tt|||b.tt else a.tt&&&b.tt:=by
      simp only [Finset.mem_insert,Finset.mem_singleton] at hz_props
      rcases hz_props.1 with h | h
      . exact ⟨false,h⟩
      . exact ⟨true,h⟩
     obtain ⟨isOr,ag⟩:=cz
     let zlo:=if isOr then a.lo|||b.lo else a.lo&&&b.lo
     let zhi:=if isOr then a.hi|||b.hi else a.hi&&&b.hi
     let zs1:=zlo^^^zhi
     let zs0:=zlo&&&zs1
     let za:=if isOr then a.a&&&b.a else a.a|||b.a
     let zb:=if isOr then a.b|||b.b else a.b&&&b.b
     let zc:=za|||zb
     let za0:=zs1^^^zs0
     let znc:=m1 lanes.length^^^zc
     let nw:J:=⟨z,zlo,zhi,zs0,zs1,za0,za,zb,zc,znc⟩
     have ac:d9 M pairs lanes nw:=by
      cases isOr <;> simp only [↓reduceIte,false_eq_true] at ag zlo zhi zs1 zs0 za zb zc nw ⊢
      . subst ag;exact Ul a2 ao
      . subst ag;exact Uq a2 ao
     have ah:∀ v,v ∈ r.map J.tt<->v ∈ rest/\v≠a.tt/\v≠b.tt:=by
      intro v;have bq:(ws.map J.tt).toFinset=insert a.tt (insert b.tt (r.map J.tt).toFinset):=by
       ext x;simp [(q.map J.tt).mem_iff]
      have he:v ∈ insert a.tt (insert b.tt (r.map J.tt).toFinset)<->v ∈ ({a.tt,b.tt}:Finset ℕ) ∪ rest:=by
       rw [<- bq,<- cl]
      simp only [Finset.mem_insert,Finset.mem_union,Finset.mem_singleton,List.mem_toFinset] at he;constructor
      . intro hv
        have h1:v≠a.tt:=fun h=>aw (h ▸ hv);have h2:v≠b.tt:=fun h=>br (h ▸ hv)
        rcases he.mp (Or.inr (Or.inr hv)) with (h | h) | hr
        . exact absurd h h1
        . exact absurd h h2
        . exact ⟨hr,h1,h2⟩
      . rintro ⟨hv,h1,h2⟩
        rcases he.mpr (Or.inr hv) with h | h | hr
        . exact absurd h h1
        . exact absurd h h2
        . exact hr
     let e:Bool:=decide (a.tt ∈ rest)
     let af:Bool:=decide (b.tt ∈ rest)
     let pz0:=(pz+(a.c&&&b.c)) - nw.c
     have hli:=Qg (nw:=nw) isOr a2 ao ag rfl hz' q (Ri bl cs) b2 e af;have hstep_inv:=hli.1;have hpz0_lt:=hli.2.1;have bn:∃ cws cpz,
       cws=(match e,af with | false,false=>nw::r | true,false=>nw::a::r | false,true=>nw::b::r | true,true=>nw::a::b::r) /\
       cpz=(match e,af with | false,false=>pz0 | true,false=>pz0 - a.c | false,true=>pz0 - b.c | true,true=>(pz0 - a.c) - b.c) /\
       (cws.map J.tt).Nodup/\(∀ w ∈ cws,d9 M pairs lanes w) /\
       (cws.map J.tt).toFinset=insert z rest/\cws.length<=k+3:=by
      have am:z ∉ r.map J.tt:=fun hm=>bo (ah z |>.mp hm).1;have bf:z≠a.tt:=fun he=>b0 (cl ▸ by simp [he])
      have cf:z≠b.tt:=fun he=>b0 (cl ▸ by simp [he])
      cases hka:e <;> cases hkb:af
      . have ha':a.tt ∉ rest:=by simpa [e] using hka
        have hb':b.tt ∉ rest:=by simpa [af] using hkb
        have m:((nw::r).map J.tt).Nodup:=List.nodup_cons.mpr ⟨am,ap⟩;have ab:((nw::r).map J.tt).toFinset=insert z rest:=by
         ext v;simp only [List.map_cons,List.toFinset_cons,Finset.mem_insert,List.mem_toFinset,ah,nw]
         constructor
         . rintro (rfl | ⟨hv,_,_⟩);exact Or.inl rfl;exact Or.inr hv
         . rintro (rfl | hv);exact Or.inl rfl
           exact Or.inr ⟨hv,fun h=>ha' (h ▸ hv),fun h=>hb' (h ▸ hv)⟩
        have f:(nw::r).length<=k+3:=by
         rw [<- List.length_map J.tt,<- List.toFinset_card_of_nodup m,ab,Finset.card_insert_of_notMem bo];omega
        exact ⟨nw::r,pz0,rfl,rfl,m,fun w hw=>by rcases mem_cons.mp hw with rfl | hw;exact ac;exact an w hw,ab,f⟩
      . have ha':a.tt ∉ rest:=by simpa [e] using hka
        have hb':b.tt ∈ rest:=by simpa [af] using hkb
        have m:((nw::b::r).map J.tt).Nodup :=
         List.nodup_cons.mpr ⟨by simp [nw,cf,am],List.nodup_cons.mpr ⟨br,ap⟩⟩
        have ab:((nw::b::r).map J.tt).toFinset=insert z rest:=by
         ext v;simp only [List.map_cons,List.toFinset_cons,Finset.mem_insert,List.mem_toFinset,ah,nw]
         constructor
         . rintro (rfl | rfl | ⟨hv,_,_⟩);exact Or.inl rfl;exact Or.inr hb';exact Or.inr hv
         . rintro (rfl | hv);exact Or.inl rfl
           by_cases h2:v=b.tt
           . exact Or.inr (Or.inl h2)
           . exact Or.inr (Or.inr ⟨hv,fun h=>ha' (h ▸ hv),h2⟩)
        have f:(nw::b::r).length<=k+3:=by
         rw [<- List.length_map J.tt,<- List.toFinset_card_of_nodup m,ab,Finset.card_insert_of_notMem bo];omega
        exact ⟨nw::b::r,pz0 - b.c,rfl,rfl,m,fun w hw=>by rcases mem_cons.mp hw with rfl | hw;exact ac;rcases mem_cons.mp hw with rfl | hw;exact ao;exact an w hw,ab,f⟩
      . have ha':a.tt ∈ rest:=by simpa [e] using hka
        have hb':b.tt ∉ rest:=by simpa [af] using hkb
        have m:((nw::a::r).map J.tt).Nodup :=
         List.nodup_cons.mpr ⟨by simp [nw,bf,am],List.nodup_cons.mpr ⟨aw,ap⟩⟩
        have ab:((nw::a::r).map J.tt).toFinset=insert z rest:=by
         ext v;simp only [List.map_cons,List.toFinset_cons,Finset.mem_insert,List.mem_toFinset,ah,nw]
         constructor
         . rintro (rfl | rfl | ⟨hv,_,_⟩);exact Or.inl rfl;exact Or.inr ha';exact Or.inr hv
         . rintro (rfl | hv);exact Or.inl rfl
           by_cases h1:v=a.tt
           . exact Or.inr (Or.inl h1)
           . exact Or.inr (Or.inr ⟨hv,h1,fun h=>hb' (h ▸ hv)⟩)
        have f:(nw::a::r).length<=k+3:=by
         rw [<- List.length_map J.tt,<- List.toFinset_card_of_nodup m,ab,Finset.card_insert_of_notMem bo];omega
        exact ⟨nw::a::r,pz0 - a.c,rfl,rfl,m,fun w hw=>by rcases mem_cons.mp hw with rfl | hw;exact ac;rcases mem_cons.mp hw with rfl | hw;exact a2;exact an w hw,ab,f⟩
      . have ha':a.tt ∈ rest:=by simpa [e] using hka
        have hb':b.tt ∈ rest:=by simpa [af] using hkb
        have m:((nw::a::b::r).map J.tt).Nodup :=
         List.nodup_cons.mpr ⟨by simp [nw,bf,cf,am],List.nodup_cons.mpr ⟨by simp [hab',aw],List.nodup_cons.mpr ⟨br,ap⟩⟩⟩
        have ab:((nw::a::b::r).map J.tt).toFinset=insert z rest:=by
         ext v;simp only [List.map_cons,List.toFinset_cons,Finset.mem_insert,List.mem_toFinset,ah,nw]
         constructor
         . rintro (rfl | rfl | rfl | ⟨hv,_,_⟩);exact Or.inl rfl;exact Or.inr ha';exact Or.inr hb';exact Or.inr hv
         . rintro (rfl | hv);exact Or.inl rfl
           by_cases h1:v=a.tt
           . exact Or.inr (Or.inl h1)
           . by_cases h2:v=b.tt
             . exact Or.inr (Or.inr (Or.inl h2))
             . exact Or.inr (Or.inr (Or.inr ⟨hv,h1,h2⟩))
        have f:(nw::a::b::r).length<=k+3:=by
         rw [<- List.length_map J.tt,<- List.toFinset_card_of_nodup m,ab,Finset.card_insert_of_notMem bo];omega
        exact ⟨nw::a::b::r,(pz0 - a.c) - b.c,rfl,rfl,m,fun w hw=>by rcases mem_cons.mp hw with rfl | hw;exact ac;rcases mem_cons.mp hw with rfl | hw;exact a2;rcases mem_cons.mp hw with rfl | hw;exact ao;exact an w hw,ab,f⟩
     obtain ⟨cws,cpz,ad,a1,hnc,n,ak,f⟩:=bn;have hstep_inv':o9 avM_fn lanes (k+2) nu_out cpz cws:=by rw [ad,a1];exact hstep_inv
     have o:cpz&&&gd=gd:=C4 ax hnc n hstep_inv' (ak ▸ htl_tr_out) hle';have az:pz0&&&gd=gd:=by
      rw [r5 lanes.length pz0 hpz0_lt];intro l hl;have h32c:=(r5 lanes.length cpz hstep_inv'.1).mp o l hl;have hsub_le:b7 cpz l<=b7 pz0 l:=by
       rw [a1];have hac_bl:=l8 a2;have hbc_bl:=l8 ao;have db:∀ j < lanes.length,31<=b7 pz0 j:=by
        intro j hj;have hq:b7 pz0 j+b7 nw.c j=b7 pz j+b7 (a.c&&&b.c) j:=(hli.2.2 j hj).2
        have:=b2 j hj
        have:=(l8 ac).2 j hj |>.1
        omega
       cases e <;> cases af
       . exact le_refl _
       . rw [(k4 lanes.length pz0 b.c hpz0_lt hbc_bl.1 (fun j hj=>by
          have:=db j hj;have:=(hbc_bl.2 j hj).1;omega)).2 l hl];omega
       . rw [(k4 lanes.length pz0 a.c hpz0_lt hac_bl.1 (fun j hj=>by
          have:=db j hj;have:=(hac_bl.2 j hj).1;omega)).2 l hl];omega
       . have hsa:=k4 lanes.length pz0 a.c hpz0_lt hac_bl.1 (fun j hj=>by
          have:=db j hj;have:=(hac_bl.2 j hj).1;omega)
         have hsab:=k4 lanes.length (pz0 - a.c) b.c hsa.1 hbc_bl.1 (fun j hj=>by
          rw [hsa.2 j hj];have:=db j hj;have:=(hac_bl.2 j hj).1;have:=(hbc_bl.2 j hj).1;omega)
         rw [hsab.2 l hl,hsa.2 l hl];omega
      omega
     have cn:c7 d cws=m60:=ct cws hnc n ak;have ae:lor (lor (lor 0 (c7 d l0)) (c7 d l1)) (c7 d post)=c7 d r:=by
      simp [r,y0,Nat.or_assoc]
     have cy:⟨z,cpz,cws⟩ ∈ j1 M m60 gd d (k+3) ws.length ls pz ws a b (e3 d a) (e3 d b)
       (lor (lor 0 (c7 d l0)) (c7 d l1)) r post isOr:=by
      unfold j1;have hpor':h8 ls a.tt b.tt (if isOr then lor a.tt b.tt else land a.tt b.tt)=true:=by
       cases isOr <;> simp only [↓reduceIte,false_eq_true] at ag ⊢ <;> simpa [h9,i0,<- ag] using cr
      have hfr':(if isOr then l3 M z ws else k9 z ws)=true:=by
       cases isOr <;> simp only [↓reduceIte,false_eq_true]
       . exact Qk ce
       . exact Qt ce
      have d3:∀ p ∈ lanes,p.1≠0:=fun p hp h0=>(ax p hp).2.1 (by rw [h0,Nat.and_zero])
      have c3:(if isOr then sub pz (lor (land a.b b.nc) (land b.b a.nc))
        else sub pz (lor (land a.a b.nc) (land b.a a.nc)))=pz0:=by
       have h1:=Sx d3 a2 ao bl.1 b2 (fun l hl=>(bl.2 l hl).1) isOr;simpa [pz0,nw,zc,za,zb] using h1
      have bm:beq (land pz0 gd) gd=true:=Nat.beq_eq.mpr az;simp only [hpor',c3,bm,Bool.not_true,false_eq_true,↓reduceIte];have ar:lor (lor (lor (lor 0 (c7 d l0)) (c7 d l1)) (c7 d post)) (if d then zs1 else zs0) =
        e3 d nw|||c7 d r:=by
       rw [ae,i0,Nat.or_comm];cases d <;> rfl
      have bd:(⟨if isOr then lor a.tt b.tt else land a.tt b.tt,
        if isOr then lor a.lo b.lo else land a.lo b.lo,
        if isOr then lor a.hi b.hi else land a.hi b.hi,
        land (if isOr then lor a.lo b.lo else land a.lo b.lo) (xor (if isOr then lor a.lo b.lo else land a.lo b.lo) (if isOr then lor a.hi b.hi else land a.hi b.hi)),
        xor (if isOr then lor a.lo b.lo else land a.lo b.lo) (if isOr then lor a.hi b.hi else land a.hi b.hi),
        xor (xor (if isOr then lor a.lo b.lo else land a.lo b.lo) (if isOr then lor a.hi b.hi else land a.hi b.hi)) (land (if isOr then lor a.lo b.lo else land a.lo b.lo) (xor (if isOr then lor a.lo b.lo else land a.lo b.lo) (if isOr then lor a.hi b.hi else land a.hi b.hi))),
        if isOr then land a.a b.a else lor a.a b.a,
        if isOr then lor a.b b.b else land a.b b.b,
        lor (if isOr then land a.a b.a else lor a.a b.a) (if isOr then lor a.b b.b else land a.b b.b),
        xor (shiftRight gd 5) (lor (if isOr then land a.a b.a else lor a.a b.a) (if isOr then lor a.b b.b else land a.b b.b))⟩:J)=nw:=by
       have df:gd>>>5=m1 lanes.length:=Rj lanes.length
       cases isOr <;> simp only [↓reduceIte,false_eq_true] at ag ⊢ <;> simp [nw,ag,zlo,zhi,zs1,zs0,za0,za,zb,zc,znc,df,h9,i0,q2]
      have d1:(if isOr then lor a.tt b.tt else land a.tt b.tt)=z:=by
       cases isOr <;> simp [ag]
      have c1:land (if isOr then lor a.lo b.lo else land a.lo b.lo)
        (xor (if isOr then lor a.lo b.lo else land a.lo b.lo) (if isOr then lor a.hi b.hi else land a.hi b.hi))=nw.s0:=by
       cases isOr <;> rfl
      have c2:xor (xor (if isOr then lor a.lo b.lo else land a.lo b.lo) (if isOr then lor a.hi b.hi else land a.hi b.hi))
        (land (if isOr then lor a.lo b.lo else land a.lo b.lo) (xor (if isOr then lor a.lo b.lo else land a.lo b.lo) (if isOr then lor a.hi b.hi else land a.hi b.hi)))=nw.a0:=by
       cases isOr <;> rfl
      have bw:lor (lor (lor (lor 0 (c7 d l0)) (c7 d l1)) (c7 d post))
        (if d then xor (if isOr then lor a.lo b.lo else land a.lo b.lo) (if isOr then lor a.hi b.hi else land a.hi b.hi)
         else land (if isOr then lor a.lo b.lo else land a.lo b.lo) (xor (if isOr then lor a.lo b.lo else land a.lo b.lo) (if isOr then lor a.hi b.hi else land a.hi b.hi))) =
        e3 d nw|||c7 d r:=by
       cases isOr <;> simpa [zlo,zhi,zs1,zs0,h9,i0,q2] using ar
      rw [bd,d1,bw,ae,c2,c1];simp only [hfr',Bool.not_true,false_eq_true,↓reduceIte,mem_append]
      cases hka:e <;> cases hkb:af <;> simp only [hka,hkb] at ad a1
      . subst ad;subst a1
        left;left;left;have aa:ble (sub ws.length 1) (k+3)=true:=Nat.ble_eq.mpr (by change ws.length - 1<=k+3;simp at f;omega)
        have u:beq (e3 d nw|||c7 d r) m60=true:=by simpa [Nat.beq_eq,m4] using cn
        have de:(!(d&&beq ws.length (k+3))||(beq (lor (c7 d r) nw.s0) m60||beq (lor (c7 d r) nw.a0) m60))=true:=by
         cases hcd:d&&beq ws.length (k+3)
         . simp
         . simp only [Bool.not_true,Bool.false_or]
           obtain ⟨rfl,cg⟩:=and_eq_true_iff.mp hcd;have hlen0':=Nat.beq_eq.mp cg;exact Rw hp hnc n (ak ▸ htl_tr_out) hle' (by simp;omega)
        simp only [aa,u,de,Bool.and_self,↓reduceIte];exact ai nu_out rest htl_tr_out false (d&&beq ws.length (k+3)) z pz0 (nw::r) hnc n ak (by simp)
         (fun h=>by have heq:=Nat.beq_eq.mp (and_eq_true_iff.mp h).2;simp;omega)
      . subst ad;subst a1
        left;right;have aa:ble ws.length (k+3)=true:=Nat.ble_eq.mpr (by simp at f;omega)
        have aq:beq (land (sub pz0 b.c) gd) gd=true:=Nat.beq_eq.mpr o;have u:beq (lor (e3 d nw|||c7 d r) (e3 d b)) m60=true:=by
         rw [Nat.beq_eq,i0,<- cn,m4,m4];apply Nat.eq_of_testBit_eq;intro i;simp only [Nat.testBit_lor]
         cases (e3 d nw).testBit i <;> cases (c7 d r).testBit i <;> cases (e3 d b).testBit i <;> rfl
        have cj:(!(d&&beq (succ ws.length) (k+3))||z5 m60 (c7 d r) nw.s0 nw.a0 b.s0 b.a0)=true:=by
         cases hcd:d&&beq (succ ws.length) (k+3)
         . simp
         . simp only [Bool.not_true,Bool.false_or]
           obtain ⟨rfl,b1⟩:=and_eq_true_iff.mp hcd;have hlen1':=Nat.beq_eq.mp b1;exact Cn hp hnc n (ak ▸ htl_tr_out) hle' (by simp;omega)
        simp only [aa,aq,u,cj,Bool.or_true,Bool.and_self,↓reduceIte];exact ai nu_out rest htl_tr_out (d&&beq ws.length (k+3)) (d&&beq (succ ws.length) (k+3)) z (pz0 - b.c) (nw::b::r) hnc n ak
         (fun h=>by have heq:=Nat.beq_eq.mp (and_eq_true_iff.mp h).2;simp;omega)
         (fun h=>by have heq:=Nat.beq_eq.mp (and_eq_true_iff.mp h).2;simp;omega)
      . subst ad;subst a1
        left;left;right;have aa:ble ws.length (k+3)=true:=Nat.ble_eq.mpr (by simp at f;omega)
        have aq:beq (land (sub pz0 a.c) gd) gd=true:=Nat.beq_eq.mpr o;have u:beq (lor (e3 d nw|||c7 d r) (e3 d a)) m60=true:=by
         rw [Nat.beq_eq,i0,<- cn,m4,m4];apply Nat.eq_of_testBit_eq;intro i;simp only [Nat.testBit_lor]
         cases (e3 d nw).testBit i <;> cases (c7 d r).testBit i <;> cases (e3 d a).testBit i <;> rfl
        have cj:(!(d&&beq (succ ws.length) (k+3))||z5 m60 (c7 d r) nw.s0 nw.a0 a.s0 a.a0)=true:=by
         cases hcd:d&&beq (succ ws.length) (k+3)
         . simp
         . simp only [Bool.not_true,Bool.false_or]
           obtain ⟨rfl,b1⟩:=and_eq_true_iff.mp hcd;have hlen1':=Nat.beq_eq.mp b1;exact Cn hp hnc n (ak ▸ htl_tr_out) hle' (by simp;omega)
        simp only [aa,aq,u,cj,Bool.or_true,Bool.and_self,↓reduceIte];exact ai nu_out rest htl_tr_out (d&&beq ws.length (k+3)) (d&&beq (succ ws.length) (k+3)) z (pz0 - a.c) (nw::a::r) hnc n ak
         (fun h=>by have heq:=Nat.beq_eq.mp (and_eq_true_iff.mp h).2;simp;omega)
         (fun h=>by have heq:=Nat.beq_eq.mp (and_eq_true_iff.mp h).2;simp;omega)
      . subst ad;subst a1
        right;have aa:ble (succ ws.length) (k+3)=true:=Nat.ble_eq.mpr (by simp at f;omega)
        have aq:beq (land (sub (sub pz0 a.c) b.c) gd) gd=true:=Nat.beq_eq.mpr o;simp only [aa,aq,Bool.and_self,↓reduceIte];exact ai nu_out rest htl_tr_out (d&&beq (succ ws.length) (k+3)) (d&&beq (succ (succ ws.length)) (k+3)) z ((pz0 - a.c) - b.c) (nw::a::b::r) hnc n ak
         (fun h=>by have heq:=Nat.beq_eq.mp (and_eq_true_iff.mp h).2;simp;omega)
         (fun h=>by have heq:=Nat.beq_eq.mp (and_eq_true_iff.mp h).2;simp;omega)
     have bv:⟨z,cpz,cws⟩ ∈ i2 M m60 gd d (k+3) ws.length ls pz ws ws [] 0:=by
      have ck:⟨z,cpz,cws⟩ ∈ i2 M m60 gd d (k+3) ws.length ls pz ws (l0++(a::(l1++(b::post)))) [] 0:=by
       apply Qv l0 [] 0 l1 post ⟨z,cpz,cws⟩;have dg:g8 (l0.reverse++[]) l1.reverse post=r:=by simp [g8,r]
       rw [dg]
       cases isOr
       . exact Or.inl cy
       . exact Or.inr cy
      rwa [<- bi] at ck
     exact ⟨⟨z,cpz,cws⟩,bv,zs',hle',hnc,n,hstep_inv',ak ▸ aj⟩
    have ay:ls=0\/ls=wa.tt\/ls=wb.tt\/ls < z:=by
     rcases bc with h0 | hm | dc
     . exact Or.inl h0
     . simp only [Finset.mem_insert,Finset.mem_singleton] at hm
       rcases hm with h | h
       . exact Or.inr (Or.inl h)
       . exact Or.inr (Or.inr (Or.inl h))
     . exact Or.inr (Or.inr (Or.inr dc))
    by_cases av:(!nb||beq ws.length (k+4))=true
    . have bh:c7 false ws=m60:=by
       rcases Bool.or_eq_true_iff.mp av with cm | bb
       . cases nb with
         | false=>exact T5 hp cd htr
         | true=>simp at cm
       . exact A6 hp ci cd htr bj (Nat.beq_eq.mp bb)
      have t:l9 (e5 M) (f4 M) target 0 z zs' (insert z rest):=by
       rcases Bool.or_eq_true_iff.mp av with cm | bb
       . cases nb with
         | false=>simpa using y
         | true=>simp at cm
       . have hlen_t:ws.length=k+4:=Nat.beq_eq.mp bb
         have hwr:ws.length<=rest.card+2:=by
          rw [<- List.length_map J.tt,<- List.toFinset_card_of_nodup ci,hs];have h1:=Finset.card_union_le ({wa.tt,wb.tt}:Finset ℕ) rest;have h2:=Finset.card_insert_le wa.tt {wb.tt};simp at h2;omega
         have d2:(insert z rest).card=zs'.length+1:=by
          rw [Finset.card_insert_of_notMem bo];omega
         exact Qn y d2
      have au:∀ (cws:List J),(cws.map J.tt).Nodup->(∀ w ∈ cws,d9 M pairs lanes w) ->
        (cws.map J.tt).toFinset=insert z rest->c7 false cws=m60:=fun cws _ n ak =>
       T5 hp n (ak ▸ m3 t)
      obtain ⟨l0,l1,post,bi | bi⟩:=Dh bt bs cx
      . obtain ⟨c,hc,rest_ex⟩:=go (d:=false) (nu_out:=0) (Nat.zero_le _) bi hs hz ay t au
        exact ⟨c,false,by simp [av,bh,hc,m60,gd],rest_ex⟩
      . obtain ⟨c,hc,rest_ex⟩:=go (d:=false) (nu_out:=0) (Nat.zero_le _) bi (by rw [hs,Finset.pair_comm]) (Dd M wa.tt wb.tt ▸ hz) (by tauto) t au
        exact ⟨c,false,by simp [av,bh,hc,m60,gd],rest_ex⟩
    . have dj:nb=true:=by
       cases nb with
       | false=>simp at av
       | true=>rfl
      subst dj;have bg:beq ws.length (k+4)=false:=by
       cases hb:beq ws.length (k+4)
       . rfl
       . exfalso;exact av (by simp [hb])
      obtain ⟨l0,l1,post,bi | bi⟩:=Dh bt bs cx
      . obtain ⟨c,hc,rest_ex⟩:=go (d:=true) (nu_out:=1) (le_refl _) bi hs hz ay y (fun _ _ n ak=>C3 hp n (ak ▸ htl_tr))
        exact ⟨c,true,by simp [bg,hc,m60,gd],rest_ex⟩
      . obtain ⟨c,hc,rest_ex⟩:=go (d:=true) (nu_out:=1) (le_refl _) bi (by rw [hs,Finset.pair_comm]) (Dd M wa.tt wb.tt ▸ hz) (by tauto) y (fun _ _ n ak=>C3 hp n (ak ▸ htl_tr))
        exact ⟨c,true,by simp [bg,hc,m60,gd],rest_ex⟩
  . cases nb with
    | false=>simp at di
    | true =>
     have t:l9 (e5 M) (f4 M) target 0 z zs' (insert z rest):=by simpa using y
     have htl_tr0:=m3 t;have bo:z ∉ rest:=fun hm=>b0 (hs ▸ Finset.mem_union_right _ hm);have htr_card:=m7 htl_tr0;rw [Finset.card_insert_of_notMem bo] at htr_card;have be:a_tt ∈ ws.map J.tt:=List.mem_toFinset.mp (hs ▸ Finset.mem_union_left _ (by simp))
     obtain ⟨a,ch,rfl⟩:=mem_map.mp be;have hz_props:=Finset.mem_filter.mp hz;have bk:z=M^^^a.tt:=Finset.mem_singleton.mp hz_props.1;have co:ws.length<=k+3:=by
      rw [<- List.length_map J.tt,<- List.toFinset_card_of_nodup ci,hs]
      have:=Finset.card_union_le ({a.tt}:Finset ℕ) rest;rw [Finset.card_singleton] at this;omega
     have ce:q8 M z ws=true :=
      Cq hz_props.2.1 hz_props.2.2 (fun hm=>b0 (List.mem_toFinset.mpr hm))
     have cq:z3 ls a.tt z=true:=Tu ls a.tt z (by
      rcases bc with h0 | hm | dc
      . exact Or.inl h0
      . exact Or.inr (Or.inl (Finset.mem_singleton.mp hm))
      . exact Or.inr (Or.inr dc))
     obtain ⟨l0,post,bi⟩:=List.append_of_mem ch
     let r:=l0++post
     have q:ws.Perm (a::r):=by rw [bi];exact List.perm_middle
     have bu:((a::r).map J.tt).Nodup:=(q.map J.tt).nodup_iff.mp ci;have aw:a.tt ∉ r.map J.tt:=(List.nodup_cons.mp bu).1;have ap:(r.map J.tt).Nodup:=(List.nodup_cons.mp bu).2;have cp:ws.length=r.length+1:=by simpa using q.length_eq
     have a2:d9 M pairs lanes a:=cd a ch;have an:∀ w ∈ r,d9 M pairs lanes w:=fun w hw=>cd w (q.mem_iff.mpr (by simp [hw]))
     let nw:J:=⟨z,m60^^^a.lo,m60^^^a.hi,a.a0,a.s1,a.s0,a.b,a.a,a.c,a.nc⟩
     have ac:d9 M pairs lanes nw:=by
      subst bk;exact Um (fun pq h=>⟨(hp pq h).1,(hp pq h).2.2.1⟩) (fun p h=>(ax p h).1) a2
     have ah:∀ v,v ∈ r.map J.tt<->v ∈ rest/\v≠a.tt:=by
      intro v;have bq:(ws.map J.tt).toFinset=insert a.tt (r.map J.tt).toFinset:=by
       ext x;simp [(q.map J.tt).mem_iff]
      have he:v ∈ insert a.tt (r.map J.tt).toFinset<->v ∈ ({a.tt}:Finset ℕ) ∪ rest:=by rw [<- bq,<- hs]
      simp only [Finset.mem_insert,Finset.mem_union,Finset.mem_singleton,List.mem_toFinset] at he;constructor
      . intro hv;have da:v≠a.tt:=fun h=>aw (h ▸ hv)
        rcases he.mp (Or.inr hv) with h1 | hr
        . exact absurd h1 da
        . exact ⟨hr,da⟩
      . rintro ⟨hv,da⟩
        rcases he.mpr (Or.inr hv) with h1 | hr
        . exact absurd h1 da
        . exact hr
     let e:Bool:=decide (a.tt ∈ rest)
     have hli:=Ql (nw:=nw) (fun p h=>(ax p h).1) a2 bk rfl hz q bl b2 e;have hstep_inv:=hli.1;have hpz0_lt:=hli.2.1;have am:z ∉ r.map J.tt:=fun hm=>bo (ah z |>.mp hm).1;have bf:z≠a.tt:=fun he=>b0 (hs ▸ by simp [he])
     let cws:=if e then nw::a::r else nw::r
     let cpz:=if e then (pz - a.c) - a.c else pz - a.c
     have m:(cws.map J.tt).Nodup:=by
      cases hka:e <;> simp only [cws,hka,↓reduceIte,false_eq_true]
      . exact List.nodup_cons.mpr ⟨am,ap⟩
      . exact List.nodup_cons.mpr ⟨by simp [nw,bf,am],List.nodup_cons.mpr ⟨aw,ap⟩⟩
     have n:∀ w ∈ cws,d9 M pairs lanes w:=by
      cases hka:e <;> simp only [cws,hka,↓reduceIte,false_eq_true]
      . intro w hw;rcases mem_cons.mp hw with rfl | hw;exact ac;exact an w hw
      . intro w hw;rcases mem_cons.mp hw with rfl | hw;exact ac;rcases mem_cons.mp hw with rfl | hw;exact a2;exact an w hw
     have ak:(cws.map J.tt).toFinset=insert z rest:=by
      cases hka:e <;> simp only [cws,hka,↓reduceIte,false_eq_true]
      . have ha':a.tt ∉ rest:=by simpa [e] using hka
        ext v;simp only [List.map_cons,List.toFinset_cons,Finset.mem_insert,List.mem_toFinset,ah,nw]
        constructor
        . rintro (rfl | ⟨hv,_⟩);exact Or.inl rfl;exact Or.inr hv
        . rintro (rfl | hv);exact Or.inl rfl;exact Or.inr ⟨hv,fun h=>ha' (h ▸ hv)⟩
      . have ha':a.tt ∈ rest:=by simpa [e] using hka
        ext v;simp only [List.map_cons,List.toFinset_cons,Finset.mem_insert,List.mem_toFinset,ah,nw]
        constructor
        . rintro (rfl | rfl | ⟨hv,_⟩);exact Or.inl rfl;exact Or.inr ha';exact Or.inr hv
        . rintro (rfl | hv);exact Or.inl rfl
          by_cases h1:v=a.tt
          . exact Or.inr (Or.inl h1)
          . exact Or.inr (Or.inr ⟨hv,h1⟩)
     have f:cws.length<=k+3:=by
      rw [<- List.length_map J.tt,<- List.toFinset_card_of_nodup m,ak,Finset.card_insert_of_notMem bo];omega
     have o:cpz&&&gd=gd:=C4 ax m n hstep_inv (ak ▸ htl_tr0) hle';have az:(pz - a.c)&&&gd=gd:=by
      rw [r5 lanes.length (pz - a.c) hpz0_lt];intro l hl;have h32c:=(r5 lanes.length cpz hstep_inv.1).mp o l hl
      cases hka:e <;> simp only [cpz,hka,↓reduceIte,false_eq_true] at h32c
      . exact h32c
      . have hac_bl:=l8 a2
        have hsa:=k4 lanes.length (pz - a.c) a.c hpz0_lt hac_bl.1
         (fun j hj=>by rw [(hli.2.2 j hj).2];have:=b2 j hj;have:=(hac_bl.2 j hj).1;omega)
        rw [hsa.2 l hl] at h32c;omega
     have bp:c7 false cws=m60:=T5 hp n (ak ▸ htl_tr0);have ae:lor (lor 0 (c7 false l0)) (c7 false post)=c7 false r:=by
      simp [r,y0]
     have dk:⟨z,cpz,cws⟩ ∈ C7 M m60 gd (k+3) ws.length ls pz ws a (lor 0 (c7 false l0)) r post:=by
      unfold C7;have hpor':z3 ls a.tt (xor M a.tt)=true:=by simpa [q2,<- bk] using cq
      have hpz0':beq (land (sub pz a.c) gd) gd=true:=Nat.beq_eq.mpr az;have hfr':q8 M (xor M a.tt) ws=true:=by simpa [q2,<- bk] using ce
      simp only [hpor',Bool.not_true,false_eq_true,↓reduceIte,hpz0',hfr',mem_append];have bd:(⟨xor M a.tt,xor m60 a.lo,xor m60 a.hi,a.a0,a.s1,a.s0,a.b,a.a,a.c,a.nc⟩:J)=nw:=by
       simp [nw,bk,q2]
      have ar:lor (lor (lor 0 (c7 false l0)) (c7 false post)) a.a0 =
        e3 false nw|||c7 false r:=by
       rw [ae,i0,Nat.or_comm];rfl
      rw [bd,ar,show xor M a.tt=z from bk.symm]
      cases hka:e <;> simp only [cws,cpz,hka,↓reduceIte,false_eq_true] at m n ak f o bp ⊢
      . left
        have aa:ble ws.length (k+3)=true:=Nat.ble_eq.mpr co;have u:beq (e3 false nw|||c7 false r) m60=true:=by simpa [Nat.beq_eq,m4] using bp
        simp [aa,u]
      . right
        have aa:ble (succ ws.length) (k+3)=true:=Nat.ble_eq.mpr (by simp at f;omega)
        have aq:beq (land (sub (sub pz a.c) a.c) gd) gd=true:=Nat.beq_eq.mpr o;have u:beq (lor (e3 false nw|||c7 false r) a.s0) m60=true:=by
         rw [Nat.beq_eq,i0,<- bp,m4,m4];apply Nat.eq_of_testBit_eq;intro i;simp only [Nat.testBit_lor];change ((e3 false nw).testBit i||(c7 false r).testBit i||(e3 false a).testBit i) =
             ((e3 false nw).testBit i||((e3 false a).testBit i||(c7 false r).testBit i))
         cases (e3 false nw).testBit i <;> cases (c7 false r).testBit i <;> cases (e3 false a).testBit i <;> rfl
        simp only [aa,aq,u,Bool.and_self,↓reduceIte,List.mem_singleton];rfl
     have cc:⟨z,cpz,cws⟩ ∈ t0 M m60 gd (k+3) ws.length ls pz ws ws [] 0:=by
      have ck:⟨z,cpz,cws⟩ ∈ t0 M m60 gd (k+3) ws.length ls pz ws (l0++(a::post)) [] 0:=by
       apply Sb l0 [] 0 post ⟨z,cpz,cws⟩;simpa [r] using dk
      rwa [<- bi] at ck
     have cb:beq ws.length (k+4)=false:=by
      cases hb:beq ws.length (k+4)
      . rfl
      . have:=Nat.beq_eq.mp hb;omega
     exact ⟨⟨z,cpz,cws⟩,false,by simp [cb,cc,m60,gd],zs',hle',m,n,hstep_inv,ak ▸ t⟩
theorem Cl {M target:ℕ} {avM_fn:ℕ->Finset ℕ} {pairs:List (ℕ×ℕ)} {lanes:List (ℕ×ℕ)}
  (a2:target≠0) (a1:target≠M)
  (hp:∀ pq ∈ pairs,M.testBit pq.1=true/\target.testBit pq.1=true /\
            M.testBit pq.2=true/\target.testBit pq.2=false)
  (t:∀ p ∈ lanes,p.1&&&M=p.1/\target&&&p.1≠0/\target&&&p.1≠p.1 /\
   1<=p.2/\¬ j4 (e5 p.1) (f4 p.1) (target&&&p.1) (p.2 - 1) 1 (avM_fn p.1)) :
  ∀ (k:ℕ) (nb:Bool) (ls pz:ℕ) (zs:List ℕ) (ws:List J),
   (ws.map J.tt).Nodup->(∀ w ∈ ws,d9 M pairs lanes w) ->
   o9 avM_fn lanes k nb.toNat pz ws ->
   l9 (e5 M) (f4 M) target nb.toNat ls zs (ws.map J.tt).toFinset ->
   zs.length<=k ->
   j2 M target (M^^^target) (2^pairs.length - 1) (f0 lanes.length) k nb ls pz ws=true:=by
 intro k;induction k with
 | zero =>
  intro nb ls pz zs ws h _ _ e f;have aa:zs=[]:=List.eq_nil_of_length_eq_zero (by omega)
  subst aa;obtain ⟨x,rfl,hx⟩:=L9 h e
  cases nb <;> simp [j2,t8,z4,Da,hx]
 | succ k ih =>
  cases k with
  | zero =>
   intro nb ls pz zs ws h _ _ e f
   cases nb
   . unfold j2 t8;simp only [z4,false_eq_true,↓reduceIte];exact T6 h (m3 e) f
   . unfold j2 t8;simp only [z4,↓reduceIte];exact T6 h (m3 e) f
  | succ k =>
   cases k with
   | zero =>
    intro nb ls pz zs ws h y _ e f
    cases nb
    . unfold j2 t8;simp only [z4,false_eq_true,↓reduceIte];exact Cg h (fun w hw=>(y w hw).sub) a2 a1 (m3 e) f
    . unfold j2 t8;simp only [z4,↓reduceIte];exact Cg h (fun w hw=>(y w hw).sub) a2 a1 (m3 e) f
   | succ k =>
    intro nb ls pz zs ws h y o e f;have q:ws.length<=k+4:=by
     have hc:=m7 (m3 e);rw [List.toFinset_card_of_nodup h,List.length_map] at hc;omega
    have m:∀ l < lanes.length,32<=b7 pz l :=
     (r5 lanes.length pz o.1).mp (C4 t h y o (m3 e) f)
    apply Sd (M:=M) (target:=target) (pairs:=pairs) (lanes:=lanes) (M^^^target) k nb ⟨ls,pz,ws⟩
     h y o.1 m q
    rw [or_eq_true]
    by_cases hg:ws.map J.tt=[target]
    . left;simp [Da,hg]
    . right
      obtain ⟨c,nb',n,zs',hle',hnc,u,j,i⟩:=Ta hp t h y o e f hg;unfold q9;simp only [u3]
      by_cases s:(!nb||beq ws.length (k+4))=true
      . simp only [s,↓reduceIte] at n ⊢
        obtain ⟨r,rfl,z⟩:=n;have v:beq (c7 false ws) (2^pairs.length - 1)=true:=Nat.beq_eq.mpr r;simp only [v,↓reduceIte,List.any_map,Function.comp_def,List.any_eq_true];exact ⟨c,z,ih false c.ls c.pz zs' c.ws hnc u j i hle'⟩
      . simp only [s,false_eq_true,↓reduceIte,any_append,List.any_map,Function.comp_def,or_eq_true,List.any_eq_true] at n ⊢
        rcases n with ⟨rfl,z⟩ | ⟨rfl,ab⟩
        . left;exact ⟨c,z,ih true c.ls c.pz zs' c.ws hnc u j i hle'⟩
        . right;exact ⟨c,ab,ih false c.ls c.pz zs' c.ws hnc u j i hle'⟩
def w4 (tt:ℕ):List (ℕ×ℕ)->ℕ
 | []=>0
 | (m,_)::rest=>(if beq (land tt m) 0 then 1 else 0)+64*w4 tt rest
def w5 (tt:ℕ):List (ℕ×ℕ)->ℕ
 | []=>0
 | (m,_)::rest=>(if beq (land tt m) m then 1 else 0)+64*w5 tt rest
lemma Rc (tt:ℕ) (lanes:List (ℕ×ℕ)) :
  H7 (w4 tt lanes) lanes.length (fun l=>tt&&&(lanes.getD l (0,0)).1=0):=by
 induction lanes with
 | nil=>exact ⟨by simp [w4],fun l hl=>by simp at hl⟩
 | cons p rest ih =>
  unfold w4;have e:(if beq (land tt p.1) 0 then 1 else 0)<=1:=by split_ifs <;> decide
  refine ⟨?_,fun l hl=>?_⟩
  . simp only [length_cons,Nat.pow_succ,Nat.mul_comm];have:=ih.1;omega
  . cases l with
    | zero =>
     rw [n2];simp only [List.getD_cons_zero];have hm:((if beq (land tt p.1) 0 then 1 else 0)+64*w4 tt rest) % 64 =
       (if beq (land tt p.1) 0 then 1 else 0):=by omega
     rw [hm];refine ⟨e,fun he=>?_⟩;simpa [Nat.beq_eq,h9] using he
    | succ l =>
     rw [n1];have hd:((if beq (land tt p.1) 0 then 1 else 0)+64*w4 tt rest)/64 =
       w4 tt rest:=by omega
     rw [hd];simpa [List.getD_cons_succ] using ih.2 l (Nat.lt_of_succ_lt_succ hl)
lemma Rd (tt:ℕ) (lanes:List (ℕ×ℕ)) :
  H7 (w5 tt lanes) lanes.length (fun l=>tt&&&(lanes.getD l (0,0)).1=(lanes.getD l (0,0)).1):=by
 induction lanes with
 | nil=>exact ⟨by simp [w5],fun l hl=>by simp at hl⟩
 | cons p rest ih =>
  unfold w5;have e:(if beq (land tt p.1) p.1 then 1 else 0)<=1:=by split_ifs <;> decide
  refine ⟨?_,fun l hl=>?_⟩
  . simp only [length_cons,Nat.pow_succ,Nat.mul_comm];have:=ih.1;omega
  . cases l with
    | zero =>
     rw [n2];simp only [List.getD_cons_zero];have hm:((if beq (land tt p.1) p.1 then 1 else 0)+64*w5 tt rest) % 64 =
       (if beq (land tt p.1) p.1 then 1 else 0):=by omega
     rw [hm];refine ⟨e,fun he=>?_⟩;simpa [Nat.beq_eq,h9] using he
    | succ l =>
     rw [n1];have hd:((if beq (land tt p.1) p.1 then 1 else 0)+64*w5 tt rest)/64 =
       w5 tt rest:=by omega
     rw [hd];simpa [List.getD_cons_succ] using ih.2 l (Nat.lt_of_succ_lt_succ hl)
lemma H3 {M:ℕ} {pairs:List (ℕ×ℕ)} {lanes:List (ℕ×ℕ)}
  {ws:List J} (j:∀ w ∈ ws,d9 M pairs lanes w) (f:ws.length<=63) :
  f1 ws < 64^lanes.length /\
  ∀ l < lanes.length,b7 (f1 ws) l=g7 ws l/\g7 ws l<=ws.length:=by
 induction ws with
 | nil =>
  exact ⟨Nat.pos_of_ne_zero (by positivity),fun l _=>⟨by simp [f1,g7,N2],by simp [g7]⟩⟩
 | cons w rest ih =>
  have hwf_w:=j w (by simp)
  have h:∀ x ∈ rest,d9 M pairs lanes x:=fun x hx=>j x (List.mem_cons_of_mem _ hx);have ⟨i,e⟩:=ih h (by simp only [length_cons] at f;omega)
  have hc_bl:=l8 hwf_w;have hadd:=T0 lanes.length w.c (f1 rest) hc_bl.1 i (fun l hl=>by
   have:=(hc_bl.2 l hl).1;have:=(e l hl).1;have:=(e l hl).2
   simp only [length_cons] at f;omega)
  refine ⟨hadd.1,fun l hl=>?_⟩;change b7 (w.c+f1 rest) l=b7 w.c l+g7 rest l /\
   b7 w.c l+g7 rest l<=rest.length+1
  rw [hadd.2 l hl,(e l hl).1]
  have:=(hc_bl.2 l hl).1;have:=(e l hl).2
  exact ⟨rfl,by omega⟩
end Soundness
section CircP
def i1:ℕ:=36
def b8:ℕ:=68719476735
def f8:ℕ:=14662990051
lemma Ts:b8=2^i1 - 1:=by decide +kernel
lemma y3 (r:ℕ):b8.testBit r=decide (r < i1):=by
 rw [Ts,Nat.testBit_two_pow_sub_one]
def Di:List (Fin 6×Fin 6):=[(0,0),(0,1),(0,2),(0,3),(0,4),(0,5),(1,0),(1,1),(1,2),(1,3),(1,4),(1,5),(2,0),(2,1),(2,2),(2,3),(2,4),(2,5),(3,0),(3,1),(3,2),(3,3),(3,4),(3,5),(4,0),(4,1),(4,2),(4,3),(4,4),(4,5),(5,0),(5,1),(5,2),(5,3),(5,4),(5,5)]
def Vm (p:Fin 6×Fin 6):List Bool:=PEqualNP.Represents.oneEach p.1 p.2
def w9:List (List Bool):=Di.map Vm
def a3:List ℕ:=[63,4032,258048,16515072,1056964608,67645734912,1090785345,2181570690,4363141380,8726282760,17452565520,34905131040]
def Av (M:ℕ):Finset ℕ:=(a3.map (·&&&M)).toFinset.filter (fun w=>w≠0/\w≠M)
def c9 (M k:ℕ):Prop:=¬ j4 (e5 M) (f4 M) (f8&&&M) k 1 (Av M)
def D2 (M:ℕ) (pairs:List (ℕ×ℕ)) (lanes:List (ℕ×ℕ)) (w:J):Bool:=beq (land w.tt M) w.tt&&!beq w.tt 0&&!beq w.tt M&&beq w.lo (p5 pairs w.tt)&&beq w.hi (p4 pairs w.tt)&&beq w.s1 (xor w.lo w.hi)&&beq w.s0 (land w.lo w.s1)&&beq w.a0 (xor w.s1 w.s0)&&beq w.a (w4 w.tt lanes)&&beq w.b (w5 w.tt lanes)&&beq w.c (lor w.a w.b)&&beq w.nc (xor (m1 lanes.length) w.c)
def F0 (pairs:List (ℕ×ℕ)) (lanes:List (ℕ×ℕ)) (w:ℕ):J :=
 let lo:=p5 pairs w
 let hi:=p4 pairs w
 let s1:=xor lo hi
 let s0:=land lo s1
 let a0:=xor s1 s0
 let a:=w4 w lanes
 let b:=w5 w lanes
 let c:=lor a b
 let nc:=xor (m1 lanes.length) c
 ⟨w,lo,hi,s0,s1,a0,a,b,c,nc⟩
def r8:List ℕ->List ℕ->List ℕ
 | [],acc=>acc.reverse
 | x::xs,acc=>if acc.contains x then r8 xs acc else r8 xs (x::acc)
lemma N1 {M:ℕ} {pairs:List (ℕ×ℕ)} {lanes:List (ℕ×ℕ)} {w:J}
  (h:D2 M pairs lanes w=true):d9 M pairs lanes w:=by
 unfold D2 at h;simp only [and_eq_true,Bool.not_eq_true',Nat.beq_eq,h9,i0,q2] at h;obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨e,_⟩,_⟩,hlo⟩,hhi⟩,hs1⟩,hs0⟩,ha0⟩,ha⟩,hb⟩,hc⟩,hnc⟩:=h;refine ⟨e,hlo,hhi,hs1,hs0,ha0,?_,?_,hc,hnc⟩
 . rw [ha];exact Rc w.tt lanes
 . rw [hb];exact Rd w.tt lanes
def step (w:List Bool) (g:Gate):List Bool:=w++[g.op.eval (g.inputs.map fun i=>w.getD i false)]
def f9 (J:List (List Bool)) (i:ℕ):ℕ:=u7 (J.map fun w=>w.getD i false)
theorem Sq (J:List (List Bool)) (i r:ℕ) :
  (J.map fun w=>w.getD i false).getD r false=(J.getD r []).getD i false:=by
 simp only [List.getD_eq_getElem?_getD,List.getElem?_map];cases J[r]? <;> simp
theorem t7 (J:List (List Bool)) (i r:ℕ) :
  (f9 J i).testBit r=(J.getD r []).getD i false:=by
 rw [f9,V7,Sq]
theorem W0 {J:List (List Bool)} {r:ℕ} (h:r < J.length):J.getD r [] ∈ J:=by
 simp only [List.getD_eq_getElem?_getD,List.getElem?_eq_getElem h,Option.getD_some];exact List.getElem_mem h
theorem V9 {J:List (List Bool)} {r:ℕ} (h:J.length<=r):J.getD r []=[]:=by
 simp [List.getD_eq_getElem?_getD,List.getElem?_eq_none h]
theorem Ss {w:List Bool} {g:Gate} {i:ℕ} (hi:i≠w.length) :
  (step w g).getD i false=w.getD i false:=by
 simp only [step,List.getD_eq_getElem?_getD]
 rcases Nat.lt_or_gt_of_ne hi with h | h
 . rw [List.getElem?_append_left h]
 . rw [List.getElem?_eq_none (by simp;omega),List.getElem?_eq_none (by omega)]
theorem Sr {w:List Bool} {g:Gate} :
  (step w g).getD w.length false=g.op.eval (g.inputs.map fun i=>w.getD i false):=by
 simp [step,List.getD_eq_getElem?_getD]
theorem Cx (J:List (List Bool)) (g:Gate) (r:ℕ) :
  (J.map (fun w=>step w g)).getD r []=if r < J.length then step (J.getD r []) g else []:=by
 simp only [List.getD_eq_getElem?_getD,List.getElem?_map]
 by_cases h:r < J.length
 . simp [h]
 . simp [h]
theorem W3 {J:List (List Bool)} {L:ℕ} (hl:∀ w ∈ J,w.length=L) (g:Gate) {i:ℕ}
  (hi:i≠L):f9 (J.map (fun w=>step w g)) i=f9 J i:=by
 apply Nat.eq_of_testBit_eq;intro r;rw [t7,t7,Cx]
 by_cases h:r < J.length
 . simp only [h,↓reduceIte];rw [Ss (by rw [hl _ (W0 h)];exact hi)]
 . simp only [h,↓reduceIte];rw [V9 (Nat.le_of_not_lt h)]
theorem Tc {J:List (List Bool)} {L:ℕ} (hl:∀ w ∈ J,w.length=L) {i:ℕ}
  (hi:L<=i):f9 J i=0:=by
 apply Nat.eq_of_testBit_eq;intro r;rw [t7,Nat.zero_testBit]
 by_cases h:r < J.length
 . exact List.getD_eq_default _ _ (by rw [hl _ (W0 h)];exact hi)
 . rw [V9 (Nat.le_of_not_lt h)];rfl
theorem Ua {J:List (List Bool)} (hN:J.length=i1) (i r:ℕ) (hr:i1<=r) :
  (f9 J i).testBit r=false:=by
 rw [t7,V9 (by omega)];rfl
lemma Df {x:ℕ} (hx:∀ r,i1<=r->x.testBit r=false):x&&&b8=x:=by
 apply Nat.eq_of_testBit_eq;intro r;rw [Nat.testBit_land,y3]
 by_cases h:r < i1 <;> simp [h];exact hx r (Nat.le_of_not_lt h)
lemma Dj {x:ℕ} (hx:∀ r,i1<=r->x.testBit r=false):x|||b8=b8:=by
 apply Nat.eq_of_testBit_eq;intro r;rw [Nat.testBit_lor,y3]
 by_cases h:r < i1 <;> simp [h];exact hx r (Nat.le_of_not_lt h)
def W5 (g:Gate):Prop:=g.op ∈ ({GateOp.and,GateOp.or,GateOp.not}:Set GateOp)/\g.inputs.length<=2
theorem w6 {J:List (List Bool)} {L:ℕ} (hl:∀ w ∈ J,w.length=L)
  (hN:J.length=i1) (g:Gate) (z:ℕ)
  (hz:∀ r,(r < i1->z.testBit r =
    g.op.eval (g.inputs.map fun i=>(J.getD r []).getD i false)) /\
   (i1<=r->z.testBit r=false)) :
  f9 (J.map (fun w=>step w g)) L=z:=by
 apply Nat.eq_of_testBit_eq;intro r;rw [t7,Cx]
 by_cases h:r < J.length
 . simp only [h,↓reduceIte]
   have:=Sr (w:=J.getD r []) (g:=g)
   rw [hl _ (W0 h)] at this;rw [this,(hz r).1 (hN ▸ h)]
 . simp only [h,↓reduceIte];rw [(hz r).2 (by omega)];rfl
def Dl:GateOp->Bool
 | GateOp.not=>true
 | _=>false
def t9 (gs:List Gate):ℕ:=(gs.filter fun g=>Dl g.op).length
lemma Qe (C:Circuit):t9 C.gates=PEqualNP.NotBracket.notCount C:=by
 unfold t9 PEqualNP.NotBracket.notCount
 congr 1
 apply List.filter_congr;intro g _
 cases g.op <;> rfl
theorem Te {J:List (List Bool)} {L:ℕ} (hl:∀ w ∈ J,w.length=L)
  (hN:J.length=i1) (av:Finset ℕ) (e:∀ i,j0 b8 av (f9 J i))
  (g:Gate) (hg:W5 g) :
  ∃ z,(j0 b8 av z\/(∃ a ∈ av,∃ b ∈ av,a≠b/\z ∈ e5 b8 a b) \/
    (g.op=GateOp.not/\∃ a ∈ av,z ∈ f4 b8 a)) /\
   f9 (J.map (fun w=>step w g)) L=z:=by
 obtain ⟨op,inputs⟩:=g;obtain ⟨o,n⟩:=hg;simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at o;simp only at n;have hi:=Ua hN;have l:∀ r,i1<=r->b8.testBit r=false:=fun r hr=>by rw [y3];simp;omega
 have hmk':∀ r,r < i1->b8.testBit r=true:=fun r hr=>by rw [y3];simp;omega
 match inputs,n with
 | [],_ =>
  rcases o with rfl | rfl | rfl
  . refine ⟨b8,Or.inl (Or.inr (Or.inl rfl)),w6 hl hN _ _ ?_⟩
    intro r;exact ⟨fun hr=>by simp [hmk' r hr,GateOp.eval],l r⟩
  . refine ⟨0,Or.inl (Or.inl rfl),w6 hl hN _ _ ?_⟩
    intro r;exact ⟨fun _=>by simp [GateOp.eval],fun _=>by simp⟩
  . refine ⟨b8,Or.inl (Or.inr (Or.inl rfl)),w6 hl hN _ _ ?_⟩
    intro r;exact ⟨fun hr=>by simp [hmk' r hr,GateOp.eval],l r⟩
 | [i],_ =>
  rcases o with rfl | rfl | rfl
  . refine ⟨f9 J i,Or.inl (e i),w6 hl hN _ _ ?_⟩
    intro r;exact ⟨fun _=>by simp [t7,GateOp.eval],hi i r⟩
  . refine ⟨f9 J i,Or.inl (e i),w6 hl hN _ _ ?_⟩
    intro r;exact ⟨fun _=>by simp [t7,GateOp.eval],hi i r⟩
  . refine ⟨b8^^^f9 J i,?_,w6 hl hN _ _ ?_⟩
    . rcases e i with h0 | h1 | m
      . left;right;left;simp [h0]
      . left;left;simp [h1]
      . by_cases k:b8^^^f9 J i=0
        . exact Or.inl (Or.inl k)
        . by_cases f:b8^^^f9 J i=b8
          . exact Or.inl (Or.inr (Or.inl f))
          . exact Or.inr (Or.inr ⟨rfl,f9 J i,m,Finset.mem_filter.mpr ⟨Finset.mem_singleton_self _,k,f⟩⟩)
    . intro r;exact ⟨fun hr=>by simp [Nat.testBit_xor,hmk' r hr,t7,GateOp.eval],
       fun hr=>by simp [Nat.testBit_xor,l r hr,hi i r hr]⟩
 | [i,j],_ =>
  rcases o with rfl | rfl | rfl
  . refine ⟨f9 J i&&&f9 J j,?_,w6 hl hN _ _ ?_⟩
    . by_cases k:f9 J i&&&f9 J j=0
      . exact Or.inl (Or.inl k)
      . by_cases f:f9 J i&&&f9 J j=b8
        . exact Or.inl (Or.inr (Or.inl f))
        . rcases e i with v | u | t
          . simp [v] at k
          . left;rw [u,Nat.and_comm,Df (hi j)];exact e j
          . rcases e j with s | q | p
            . simp [s] at k
            . left;rw [q,Df (hi i)];exact e i
            . by_cases he:f9 J i=f9 J j
              . left;rw [he,Nat.and_self];exact e j
              . exact Or.inr (Or.inl ⟨_,t,_,p,he,Finset.mem_filter.mpr ⟨by simp,k,f⟩⟩)
    . intro r;exact ⟨fun _=>by simp [t7,GateOp.eval],fun hr=>by simp [hi i r hr]⟩
  . refine ⟨f9 J i|||f9 J j,?_,w6 hl hN _ _ ?_⟩
    . by_cases k:f9 J i|||f9 J j=0
      . exact Or.inl (Or.inl k)
      . by_cases f:f9 J i|||f9 J j=b8
        . exact Or.inl (Or.inr (Or.inl f))
        . rcases e i with v | u | t
          . left;rw [v,Nat.zero_or];exact e j
          . rw [u,Nat.or_comm,Dj (hi j)] at f;exact absurd rfl f
          . rcases e j with s | q | p
            . left;rw [s,Nat.or_zero];exact e i
            . rw [q,Dj (hi i)] at f;exact absurd rfl f
            . by_cases he:f9 J i=f9 J j
              . left;rw [he,Nat.or_self];exact e j
              . exact Or.inr (Or.inl ⟨_,t,_,p,he,Finset.mem_filter.mpr ⟨by simp,k,f⟩⟩)
    . intro r;exact ⟨fun _=>by simp [t7,GateOp.eval],fun hr=>by simp [hi i r hr,hi j r hr]⟩
  . refine ⟨b8^^^f9 J i,?_,w6 hl hN _ _ ?_⟩
    . rcases e i with h0 | h1 | m
      . left;right;left;simp [h0]
      . left;left;simp [h1]
      . by_cases k:b8^^^f9 J i=0
        . exact Or.inl (Or.inl k)
        . by_cases f:b8^^^f9 J i=b8
          . exact Or.inl (Or.inr (Or.inl f))
          . exact Or.inr (Or.inr ⟨rfl,f9 J i,m,Finset.mem_filter.mpr ⟨Finset.mem_singleton_self _,k,f⟩⟩)
    . intro r;exact ⟨fun hr=>by simp [Nat.testBit_xor,hmk' r hr,t7,GateOp.eval],
       fun hr=>by simp [Nat.testBit_xor,l r hr,hi i r hr]⟩
 | _::_::_::_,h=>simp at h
def H9 (gs:List Gate) (J:List (List Bool)):List (List Bool):=gs.foldl (fun J g=>J.map (fun w=>step w g)) J
theorem Tl (gs:List Gate) :
  ∀ J,H9 gs J=J.map (fun w=>gs.foldl step w):=by
 induction gs with
 | nil=>intro J;simp [H9]
 | cons g gs ih=>intro J;show H9 gs (J.map (fun w=>step w g))=_;rw [ih,List.map_map];rfl
theorem Tm (gs:List Gate) (hg:∀ g ∈ gs,W5 g)
  (p:f8≠0) (n:f8≠b8) :
  ∀ (L:ℕ) (J:List (List Bool)) (av:Finset ℕ),(∀ w ∈ J,w.length=L)->J.length=i1 ->
   (∀ i,j0 b8 av (f9 J i))->∀ o,f9 (H9 gs J) o=f8 ->
   j4 (e5 b8) (f4 b8) f8 gs.length (t9 gs) av:=by
 induction gs with
 | nil =>
  intro L J av _ _ e o ho
  rcases (ho ▸ e o) with h0 | h1 | l
  . exact absurd h0 p
  . exact absurd h1 n
  . exact l
 | cons g gs ih =>
  intro L J av hl hN e o ho;obtain ⟨z,hz,h⟩:=Te hl hN av e g (hg g (by simp))
  have hl':∀ w ∈ J.map (fun w=>step w g),w.length=L+1:=by
   intro w hw;obtain ⟨w0,m,rfl⟩:=mem_map.mp hw;simp [step,hl w0 m]
  have hN':(J.map (fun w=>step w g)).length=i1:=by simp [hN]
  have f:t9 gs<=t9 (g::gs):=by
   unfold t9;rw [List.filter_cons];split_ifs <;> simp
  rw [length_cons]
  rcases hz with q | ⟨a,ha,b,hb,r,hz⟩ | ⟨k,a,ha,hz⟩
  . have hinv':∀ i,j0 b8 av (f9 (J.map (fun w=>step w g)) i):=by
     intro i;by_cases hi:i=L
     . subst hi;rw [h];exact q
     . rw [W3 hl g hi];exact e i
    exact Or.inl (A7 (ih (fun g hg'=>hg g (List.mem_cons_of_mem _ hg')) (L+1) _ av hl' hN' hinv' o ho) f)
  . have hinv':∀ i,j0 b8 (insert z av) (f9 (J.map (fun w=>step w g)) i):=by
     intro i;by_cases hi:i=L
     . subst hi;rw [h];exact Or.inr (Or.inr (Finset.mem_insert_self _ _))
     . rw [W3 hl g hi]
       rcases e i with h0 | h1 | hm
       . exact Or.inl h0
       . exact Or.inr (Or.inl h1)
       . exact Or.inr (Or.inr (Finset.mem_insert_of_mem hm))
    exact Or.inr (Or.inl ⟨a,ha,b,hb,r,z,hz,
     A7 (ih (fun g hg'=>hg g (List.mem_cons_of_mem _ hg')) (L+1) _ (insert z av) hl' hN' hinv' o ho) f⟩)
  . have hinv':∀ i,j0 b8 (insert z av) (f9 (J.map (fun w=>step w g)) i):=by
     intro i;by_cases hi:i=L
     . subst hi;rw [h];exact Or.inr (Or.inr (Finset.mem_insert_self _ _))
     . rw [W3 hl g hi]
       rcases e i with h0 | h1 | hm
       . exact Or.inl h0
       . exact Or.inr (Or.inl h1)
       . exact Or.inr (Or.inr (Finset.mem_insert_of_mem hm))
    have hnc_succ:t9 (g::gs)=t9 gs+1:=by
     unfold t9;rw [List.filter_cons,if_pos (by simp [Dl,k])];simp
    have j:t9 (g::gs) - 1=t9 gs:=by omega
    exact Or.inr (Or.inr ⟨by omega,a,ha,z,hz,
     j.symm ▸ ih (fun g hg'=>hg g (List.mem_cons_of_mem _ hg')) (L+1) _ (insert z av) hl' hN' hinv' o ho⟩)
lemma Ur:w9.length=i1:=by decide +kernel
lemma Dk:∀ w ∈ w9,w.length=12:=by decide +kernel
lemma G2:f8≠0/\f8≠b8/\f8&&&b8=f8:=by decide +kernel
lemma Ue:(List.range 12).all (fun i =>
 let x:=f9 w9 i
 beq x 0||beq x b8||(a3.map (fun u=>land u b8)).contains x)=true:=by decide +kernel
lemma Ud:u7 (Di.map (fun p=>(14662990051:ℕ).testBit (6*p.1.val+p.2.val)))=f8:=by decide +kernel
def M7 (i j w:Nat):Nat:=L5 (Nat.pow 2 i) fun pi=>L5 (Nat.pow 2 j) fun pj=>Bool.rec (motive:=fun _=>Nat) (xor w (lor pi pj)) w (Bool.beq (beq (land w pi) 0) (beq (land w pj) 0))
lemma oV (i j w:Nat):M7 i j w=if w.testBit i=w.testBit j then w else w^^^((2^i)|||(2^j)):=by
 unfold M7;rw [z4,z4,O0,O0];cases w.testBit i <;> cases w.testBit j <;> rfl
theorem Rn (i j w k:Nat) :
  (M7 i j w).testBit k=w.testBit (Equiv.swap i j k):=by
 rw [oV]
 by_cases eqij:i=j
 . subst j;simp
 by_cases ki:k=i
 . subst k;simp only [Equiv.swap_apply_left]
   by_cases h:w.testBit i=w.testBit j
   . simpa only [if_pos h] using h
   . simp only [if_neg h,Nat.testBit_xor,Nat.testBit_lor,Nat.testBit_two_pow_self,Bool.true_or]
     cases a:w.testBit i <;> cases b:w.testBit j <;> simp_all
 by_cases kj:k=j
 . subst k
   simp only [Equiv.swap_apply_right]
   by_cases h:w.testBit i=w.testBit j
   . simpa only [if_pos h] using h.symm
   . simp only [if_neg h,Nat.testBit_xor,Nat.testBit_lor,
      Nat.testBit_two_pow_self,Bool.or_true]
     cases a:w.testBit i <;> cases b:w.testBit j <;> simp_all
 . rw [Equiv.swap_apply_of_ne_of_ne ki kj]
   split
   . rfl
   . simp [Nat.testBit_xor,Nat.testBit_lor,Nat.testBit_two_pow_of_ne (Ne.symm ki),
      Nat.testBit_two_pow_of_ne (Ne.symm kj)]
def l4:List (Nat×Nat)->Nat->Nat
 | [],w=>w
 | (i,j)::xs,w=>M7 i j (l4 xs w)
def U6:List (Nat×Nat)->Equiv.Perm Nat
 | []=>Equiv.refl _
 | (i,j)::xs=>(Equiv.swap i j).trans (U6 xs)
theorem G0 (xs:List (Nat×Nat)) (w k:Nat) :
  (l4 xs w).testBit k=w.testBit (U6 xs k):=by
 induction xs generalizing k with
 | nil=>rfl
 | cons p tail ih =>
  rcases p with ⟨i,j⟩
  exact (Rn i j _ k).trans (ih _)
theorem Rl (xs:List (Nat×Nat)):Function.Injective (l4 xs):=by
 intro x y eq;apply Nat.eq_of_testBit_eq;intro k;obtain ⟨j,rfl⟩:=(U6 xs).surjective k;simpa only [G0] using congrArg (fun z:Nat=>z.testBit j) eq
theorem Rk (xs:List (Nat×Nat)) (a b:Nat) :
  l4 xs (a&&&b)=l4 xs a&&&l4 xs b:=by
 apply Nat.eq_of_testBit_eq;intro j;simp only [G0,Nat.testBit_land]
theorem Rt (xs:List (Nat×Nat)) (a b:Nat) :
  l4 xs (a|||b)=l4 xs a|||l4 xs b:=by
 apply Nat.eq_of_testBit_eq;intro j;simp only [G0,Nat.testBit_lor]
theorem Rm (xs:List (Nat×Nat)) (a b:Nat) :
  l4 xs (a^^^b)=l4 xs a^^^l4 xs b:=by
 apply Nat.eq_of_testBit_eq;intro j;simp only [G0,Nat.testBit_xor]
theorem Re (xs:List (Nat×Nat)):l4 xs 0=0:=by
 apply Nat.eq_of_testBit_eq;intro j;simp [G0]
theorem Qo (xs:List (Nat×Nat)) (m g:Nat) (k nu:Nat) (s:Finset Nat) :
  j4 (e5 m) (f4 m) g k nu s ->
  j4 (e5 (l4 xs m)) (f4 (l4 xs m))
   (l4 xs g) k nu (s.image (l4 xs)):=by
 let f:=l4 xs
 have fi:Function.Injective f:=Rl xs;have z0:f 0=0:=Re xs;have i {x:Nat} (hn:x≠0/\x≠m):f x≠0/\f x≠f m :=
  ⟨fun eq=>hn.1 (fi (eq.trans z0.symm)),fun eq=>hn.2 (fi eq)⟩
 induction k generalizing nu s with
 | zero =>
  intro h;exact Finset.mem_image_of_mem f h
 | succ k ih =>
  rintro (skip | ⟨a,ha,b,hb,ne,z,hz,next⟩ | ⟨j,a,ha,z,hz,next⟩)
  . exact Or.inl (ih nu s skip)
  . obtain ⟨member,pr⟩:=Finset.mem_filter.mp hz
    refine Or.inr (Or.inl ⟨f a,Finset.mem_image_of_mem f ha,f b,Finset.mem_image_of_mem f hb,
     fun e=>ne (fi e),f z,Finset.mem_filter.mpr ⟨?_,i pr⟩,?_⟩)
    . rcases Finset.mem_insert.mp member with rfl | h
      . exact Finset.mem_insert.mpr (Or.inl (Rk xs a b))
      . rcases Finset.mem_singleton.mp h with rfl
        exact Finset.mem_insert.mpr (Or.inr (Finset.mem_singleton.mpr (Rt xs a b)))
    . simpa only [Finset.image_insert] using ih nu _ next
  . obtain ⟨member,pr⟩:=Finset.mem_filter.mp hz
    refine Or.inr (Or.inr ⟨j,f a,Finset.mem_image_of_mem f ha,f z,Finset.mem_filter.mpr
     ⟨?_,i pr⟩,?_⟩)
    . rcases Finset.mem_singleton.mp member with rfl
      exact Finset.mem_singleton.mpr (Rm xs m a)
    . simpa only [Finset.image_insert] using ih (nu - 1) _ next
def j7 (M:ℕ) (A:List ℕ):Finset ℕ:=(A.map (·&&&M)).toFinset.filter (fun w=>w≠0/\w≠M)
def U (M:ℕ) (A:List ℕ) (k:ℕ):Prop:=¬ j4 (e5 M) (f4 M) (f8&&&M) k 1 (j7 M A)
def y8:List ℕ->ℕ->List ℕ
 | [],_=>[]
 | x::xs,am=>if am % 2=1 then x::y8 xs (am/2) else y8 xs (am/2)
def B (am:ℕ):List ℕ:=y8 a3 am
theorem Rg {M k:ℕ} (h:c9 M k):U M a3 k:=h
theorem Ci {M k:ℕ} (h:U M a3 k):c9 M k:=h
theorem Tp {M:ℕ} {A A':List ℕ} (h:∀ a ∈ A,a ∈ A'):j7 M A ⊆ j7 M A':=by
 intro x hx;simp only [j7,Finset.mem_filter,List.mem_toFinset,mem_map] at hx ⊢;obtain ⟨⟨a,ha,rfl⟩,h0,h1⟩:=hx;exact ⟨⟨a,h a ha,rfl⟩,h0,h1⟩
theorem Br {M k:ℕ} {A A':List ℕ} (h:∀ a ∈ A,a ∈ A')
  (h':U M A' k):U M A k :=
 fun hb=>h' (C5 hb (Tp h))
theorem Qw {M k:ℕ} {A A':List ℕ} (h:A.all (fun a=>A'.contains a)=true)
  (h':U M A' k):U M A k :=
 Br (fun a ha=>List.contains_iff_mem.mp (List.all_eq_true.mp h a ha)) h'
theorem M6 (L:List ℕ):∀ (am a:ℕ),a ∈ y8 L am->a ∈ L:=by
 induction L with
 | nil=>intro am a ha;simp [y8] at ha
 | cons x xs ih =>
  intro am a ha;simp only [y8] at ha;split_ifs at ha
  . rcases mem_cons.mp ha with rfl | h'
    . exact mem_cons.mpr (Or.inl rfl)
    . exact mem_cons.mpr (Or.inr (ih _ _ h'))
  . exact mem_cons.mpr (Or.inr (ih _ _ ha))
theorem Qf (am:ℕ) {M k:ℕ} (h:c9 M k):U M (B am) k :=
 Br (fun a ha=>M6 a3 am a ha) h
def Z (M:ℕ) (A:List ℕ) (K:ℕ) (e:List ℕ):Prop:=∀ (zs:List ℕ) (S:Finset ℕ),zs.length<=K->S ⊆ j7 M A->(∀ r ∈ e,r&&&M ∈ S)->¬ l9 (e5 M) (f4 M) (f8&&&M) 1 0 zs S
theorem S6 {M K:ℕ} {A:List ℕ} (h:Z M A K []) :
  U M A K:=by
 intro hb;obtain ⟨zs,f,S,hS,e⟩:=Rs hb;exact h zs S f hS (fun _ hr=>nomatch hr) e
theorem Sc (w:ℕ) {M K:ℕ} {A A' req:List ℕ}
  (hA:A.all (fun a=>a==w||A'.contains a)=true)
  (h1:Z M A' K req) (h2:Z M A K (w::req)):Z M A K req:=by
 intro zs S i hS e f
 by_cases hw:w&&&M ∈ S
 . refine h2 zs S i hS ?_ f
   intro r hr
   rcases mem_cons.mp hr with rfl | hr'
   . exact hw
   . exact e r hr'
 . refine h1 zs S i ?_ e f
   intro x hx;have hxA:=hS hx;simp only [j7,Finset.mem_filter,List.mem_toFinset,mem_map] at hxA ⊢;obtain ⟨⟨a,ha,rfl⟩,h0,h1'⟩:=hxA;refine ⟨⟨a,?_,rfl⟩,h0,h1'⟩;have hb:=List.all_eq_true.mp hA a ha;simp only [or_eq_true,beq_iff_eq,List.contains_iff_mem] at hb
   rcases hb with rfl | h
   . exact absurd hx hw
   . exact h
def I0 (M:ℕ) (e:List ℕ) (l:List J):Bool:=e.all (fun r=>(l.map J.tt).contains (land r M))
def k5 (M target:ℕ) (lanes:List (ℕ×ℕ)) (A:List ℕ):List J :=
 let pairs:=r0 M target (List.range i1)
 let raw:=(A.map (fun x=>land x M)).filter (fun y=>!beq y 0&&!beq y M)
 (r8 raw []).map (F0 pairs lanes)
def w3 (M target ngoal m60 guard binit K:ℕ) (lanes:List (ℕ×ℕ)) (e:List J)
  (A:List ℕ):Bool :=
 let pairs:=r0 M target (List.range i1)
 beq (land M b8) M &&
 beq target (land f8 M)&&!beq target 0&&!beq target M &&
 beq ngoal (xor M target) &&
 beq m60 (2^pairs.length - 1) &&
 beq guard (f0 lanes.length) &&
 beq binit (j6 K lanes) &&
 ble K 15 &&
 lanes.all (fun p=>beq (land p.1 M) p.1 &&
  !beq (land f8 p.1) 0&&!beq (land f8 p.1) p.1 &&
  ble 1 p.2&&ble p.2 (16+K)) &&
 decide (e.map J.tt).Nodup &&
 e.all (D2 M pairs lanes) &&
 A.all (fun x=>let y:=land x M;beq y 0||beq y M||(e.map J.tt).contains y) &&
 e.all (fun w=>(A.map (fun x=>land x M)).contains w.tt)
def d6 (M target ngoal m60 guard binit K:ℕ) (lanes:List (ℕ×ℕ)):Bool :=
 let pairs:=r0 M target (List.range i1)
 beq (land M b8) M &&
 beq target (land f8 M)&&!beq target 0&&!beq target M &&
 beq ngoal (xor M target) &&
 beq m60 (2^pairs.length - 1) &&
 beq guard (f0 lanes.length) &&
 beq binit (j6 K lanes) &&
 ble K 15 &&
 lanes.all (fun p=>beq (land p.1 M) p.1 &&
  !beq (land f8 p.1) 0&&!beq (land f8 p.1) p.1 &&
  ble 1 p.2&&ble p.2 (16+K))
def k6 (M target ngoal m60:ℕ):Bool :=
 let pairs:=r0 M target (List.range i1)
 beq (land M b8) M &&
 beq target (land f8 M)&&!beq target 0&&!beq target M &&
 beq ngoal (xor M target) &&
 beq m60 (2^pairs.length - 1)
def c4 (M guard binit K:ℕ) (lanes:List (ℕ×ℕ)):Bool :=
 beq guard (f0 lanes.length) &&
 beq binit (j6 K lanes) &&
 ble K 15 &&
 lanes.all (fun p=>beq (land p.1 M) p.1 &&
  !beq (land f8 p.1) 0&&!beq (land f8 p.1) p.1 &&
  ble 1 p.2&&ble p.2 (16+K))
theorem c6 {M target ngoal m60 guard binit K:ℕ} {lanes:List (ℕ×ℕ)}
  (hb:k6 M target ngoal m60=true)
  (hl:c4 M guard binit K lanes=true) :
  d6 M target ngoal m60 guard binit K lanes=true:=by
 unfold d6;unfold k6 at hb;unfold c4 at hl;simp only [and_eq_true] at hb hl ⊢;exact ⟨⟨⟨⟨⟨⟨⟨⟨⟨hb.1.1.1.1.1,hb.1.1.1.1.2⟩,hb.1.1.1.2⟩,hb.1.1.2⟩,hb.1.2⟩,hb.2⟩,hl.1.1.1⟩,hl.1.1.2⟩,hl.1.2⟩,hl.2⟩
theorem Ry (M target ngoal m60 guard binit K:ℕ) (lanes:List (ℕ×ℕ)) (e:List J)
  (A:List ℕ) :
  w3 M target ngoal m60 guard binit K lanes e A =
   (d6 M target ngoal m60 guard binit K lanes &&
   decide (e.map J.tt).Nodup &&
   e.all (D2 M (r0 M target (List.range i1)) lanes) &&
   A.all (fun x=>let y:=land x M;beq y 0||beq y M||(e.map J.tt).contains y) &&
   e.all (fun w=>(A.map (fun x=>land x M)).contains w.tt)):=rfl
theorem Cu:∀ (xs e:List ℕ) (y:ℕ),y ∈ r8 xs e<->y ∈ xs\/y ∈ e:=by
 intro xs
 induction xs with
 | nil=>intro e y;simp [r8]
 | cons x xs ih =>
  intro e y
  by_cases hc:e.contains x=true
  . have hx:x ∈ e:=List.contains_iff_mem.mp hc
    rw [r8,if_pos hc,ih,mem_cons];constructor
    . rintro (h | h)
      . exact Or.inl (Or.inr h)
      . exact Or.inr h
    . rintro ((rfl | h) | h)
      . exact Or.inr hx
      . exact Or.inl h
      . exact Or.inr h
  . rw [r8,if_neg hc,ih,mem_cons,mem_cons]
    tauto
theorem Rz:∀ (xs e:List ℕ),e.Nodup->(r8 xs e).Nodup:=by
 intro xs
 induction xs with
 | nil=>intro e h;rw [r8];exact List.nodup_reverse.mpr h
 | cons x xs ih =>
  intro e h
  by_cases hc:e.contains x=true
  . rw [r8,if_pos hc];exact ih e h
  . rw [r8,if_neg hc]
    exact ih _ (List.nodup_cons.mpr ⟨fun hx=>hc (List.contains_iff_mem.mpr hx),h⟩)
theorem Vl (pairs lanes:List (ℕ×ℕ)) (w:ℕ):(F0 pairs lanes w).tt=w:=rfl
theorem Tj (pairs lanes:List (ℕ×ℕ)) :
  ∀ L:List ℕ,(L.map (F0 pairs lanes)).map J.tt=L:=by
 intro L
 induction L with
 | nil=>rfl
 | cons x L ih=>simp only [List.map_cons,ih,Vl]
theorem Db (M target:ℕ) (lanes:List (ℕ×ℕ)) (A:List ℕ) :
  (k5 M target lanes A).map J.tt =
   r8 ((A.map (fun x=>land x M)).filter (fun y=>!beq y 0&&!beq y M)) [] :=
 Tj _ _ _
theorem Td {M:ℕ} {pairs lanes:List (ℕ×ℕ)} {y:ℕ} (hy:land y M=y)
  (h0:beq y 0=false) (h1:beq y M=false) :
  D2 M pairs lanes (F0 pairs lanes y)=true:=by
 unfold D2 F0;simp only [hy,h0,h1,Bool.not_false,Nat.beq_refl,Bool.and_true]
theorem Cy {M target:ℕ} {lanes:List (ℕ×ℕ)} {A:List ℕ} {w:J}
  (hw:w ∈ k5 M target lanes A) :
  ∃ x ∈ A,w=F0 (r0 M target (List.range i1)) lanes (land x M) /\
   beq (land x M) 0=false/\beq (land x M) M=false:=by
 simp only [k5,mem_map] at hw;obtain ⟨y,hy,rfl⟩:=hw;have h:=(Cu _ [] y).mp hy;simp only [List.not_mem_nil,or_false,List.mem_filter,mem_map,and_eq_true,
  Bool.not_eq_true'] at h
 obtain ⟨⟨x,hx,rfl⟩,h0,h1⟩:=h;exact ⟨x,hx,rfl,h0,h1⟩
theorem U4 {M target ngoal m60 guard binit K:ℕ} {lanes:List (ℕ×ℕ)} {A:List ℕ}
  (h:d6 M target ngoal m60 guard binit K lanes=true) :
  w3 M target ngoal m60 guard binit K lanes (k5 M target lanes A) A=true:=by
 rw [Ry,h,Bool.true_and];simp only [and_eq_true,decide_eq_true_eq,List.all_eq_true];refine ⟨⟨⟨?_,?_⟩,?_⟩,?_⟩
 . rw [Db];exact Rz _ _ List.nodup_nil
 . intro w hw
   obtain ⟨x,_,rfl,h0,h1⟩:=Cy hw;exact Td (by rw [h9,h9,Nat.and_assoc,Nat.and_self]) h0 h1
 . intro x hx
   show (beq (land x M) 0||beq (land x M) M ||
    ((k5 M target lanes A).map J.tt).contains (land x M))=true
   rw [Db]
   cases h0:beq (land x M) 0
   . cases h1:beq (land x M) M
     . simp only [Bool.false_or]
       apply List.contains_iff_mem.mpr;apply (Cu _ _ _).mpr;left;simp only [List.mem_filter,mem_map,and_eq_true,Bool.not_eq_true'];exact ⟨⟨x,hx,rfl⟩,h0,h1⟩
     . simp
   . simp
 . intro w hw
   obtain ⟨x,hx,rfl,_,_⟩:=Cy hw;exact List.contains_iff_mem.mpr (mem_map.mpr ⟨x,hx,rfl⟩)
theorem F {α:Type} {P:α->Prop} {a:α} {l:List α} (ha:P a) (hl:∀ x ∈ l,P x) :
 ∀ x ∈ a::l,P x:=Tq ha hl
theorem Rf {M K:ℕ} {A req req':List ℕ}
  (e:req'.all (fun r=>req.contains r)=true) (h:Z M A K req'):Z M A K req :=
 fun zs S hle hS hreq hpor =>
  h zs S hle hS (fun r hr=>hreq r (List.contains_iff_mem.mp (List.all_eq_true.mp e r hr))) hpor
theorem Qa {M K:ℕ} {A:List ℕ} (req:List ℕ) (h:U M A K) :
  Z M A K req:=by
 intro zs S f hS _ e;exact h (C5 (M8 (Bo (m3 e)) f (le_refl 1)) hS)
theorem Ct {M target ngoal m60 guard binit K:ℕ} {lanes:List (ℕ×ℕ)} {inpw:List J}
  {A req:List ℕ}
  (ag:w3 M target ngoal m60 guard binit K lanes inpw A=true)
  (hL:∀ p ∈ lanes,U p.1 A (p.2 - 1))
  (am:∀ l ∈ inpw.sublists.filter (fun l=>I0 M req l&&u9 m60 guard binit K l),
   ∀ zs:List ℕ,zs.length<=K->¬ l9 (e5 M) (f4 M) target 1 0 zs (l.map J.tt).toFinset) :
  Z M A K req:=by
 unfold w3 at ag;simp only [and_eq_true,Bool.not_eq_true',Nat.beq_eq,Nat.ble_eq,h9,q2,
  decide_eq_true_eq,List.all_eq_true,or_eq_true,List.contains_iff_mem] at ag
 obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨a2,i⟩,ht0_b⟩,ht1_b⟩,hngoal⟩,hm60⟩,hguard⟩,hbinit⟩,hK15⟩,hL_chk⟩,
  hnd_inpw⟩,hwf_inpw⟩,hcov_inpw⟩,hsub_inpw⟩:=ag
 have be:target≠0:=fun he=>by simp [he] at ht0_b
 have bd:target≠M:=fun he=>by simp [he] at ht1_b
 let pairs:=r0 M target (List.range i1)
 have k:∀ pq ∈ pairs,M.testBit pq.1=true/\target.testBit pq.1=true /\
   M.testBit pq.2=true/\target.testBit pq.2=false:=U9 M target (List.range i1)
 have s:∀ p ∈ lanes,p.1&&&M=p.1/\target&&&p.1≠0/\target&&&p.1≠p.1 /\
   1<=p.2/\¬ j4 (e5 p.1) (f4 p.1) (target&&&p.1) (p.2 - 1) 1 (j7 p.1 A):=by
  intro p hp;obtain ⟨⟨⟨⟨a1,aw⟩,htp1⟩,au⟩,_⟩:=hL_chk p hp;have t:target&&&p.1=f8&&&p.1:=by
   rw [i,Nat.and_assoc,Nat.and_comm M p.1,a1]
  refine ⟨a1,?_,?_,au,?_⟩
  . rw [t];intro he;simp [he] at aw
  . rw [t];intro he;simp [he] at htp1
  . rw [t];exact hL p hp
 have m:∀ p ∈ lanes,1<=p.2/\p.2<=16+K:=by
  intro p hp;have hc:=hL_chk p hp;exact ⟨hc.1.2,hc.2⟩
 intro zs S j al ax y;rw [<- i] at y
 let l:=inpw.filter (fun w=>decide (w.tt ∈ S))
 have aj:l ∈ inpw.sublists:=List.mem_sublists.mpr List.filter_sublist;have v:(l.map J.tt).Nodup:=by
  have aq:(l.map J.tt).Sublist (inpw.map J.tt):=List.Sublist.map J.tt List.filter_sublist;exact hnd_inpw.sublist aq
 have f:∀ w ∈ l,d9 M pairs lanes w:=fun w hw =>
  N1 (hwf_inpw w (List.mem_filter.mp hw).1)
 have af:(l.map J.tt).toFinset=S:=by
  ext x;simp only [l,List.mem_toFinset,mem_map,List.mem_filter,decide_eq_true_eq]
  constructor
  . rintro ⟨w,⟨_,bb⟩,rfl⟩;exact bb
  . intro b0
    have hx_av:=al b0;simp only [j7,Finset.mem_filter,List.mem_toFinset,mem_map] at hx_av
    rcases hx_av with ⟨⟨u,z,rfl⟩,b2,b1⟩
    rcases hcov_inpw u z with (h0 | h1) | o
    . exact absurd h0 b2
    . exact absurd h1 b1
    . obtain ⟨w,ao,ae⟩:=mem_map.mp o
      exact ⟨w,⟨ao,ae.symm ▸ b0⟩,ae⟩
 have hpor':l9 (e5 M) (f4 M) target 1 0 zs (l.map J.tt).toFinset:=af ▸ y;have htr':=m3 hpor';have ad:l.length<=K+1:=by
  have:=m7 htr'
  rw [List.toFinset_card_of_nodup v,List.length_map] at this;omega
 have hbi:=M2 K lanes (by omega)
  (fun p hp=>⟨(m p hp).1,by have:=(m p hp).2;omega⟩)
 have hsc:=H3 f (by omega)
 have hsub_bi:=k4 lanes.length (j6 K lanes) (f1 l) hbi.1 hsc.1 (fun idx e=>by
  have o:lanes.getD idx (0,0) ∈ lanes:=by
   rw [List.getD_eq_getElem?_getD,List.getElem?_eq_getElem e];exact List.getElem_mem e
  have:=m _ o
  rw [hbi.2 idx e,(hsc.2 idx e).1];have:=(hsc.2 idx e).2;omega)
 have ak:o9 (fun M'=>j7 M' A) lanes K 1 (binit - f1 l) l:=by
  rw [hbinit];refine ⟨hsub_bi.1,fun idx e=>?_⟩;have o:lanes.getD idx (0,0) ∈ lanes:=by
   rw [List.getD_eq_getElem?_getD,List.getElem?_eq_getElem e];exact List.getElem_mem e
  have hlp:=s _ o;have hlb:=m _ o;rw [hsub_bi.2 idx e,hbi.2 idx e,(hsc.2 idx e).1];have hsl:=(hsc.2 idx e).2;refine ⟨by omega,0,0,j7 (lanes.getD idx (0,0)).1 A,by omega,Finset.Subset.refl _,?_,by omega⟩
  intro w hw;have ab:w ∈ inpw:=(List.mem_filter.mp hw).1;obtain ⟨u,z,ap⟩:=mem_map.mp (hsub_inpw w ab);have ba:w.tt&&&(lanes.getD idx (0,0)).1=u&&&(lanes.getD idx (0,0)).1:=by
   rw [<- ap,Nat.and_assoc,Nat.and_comm M _,hlp.1]
  rw [ba]
  by_cases h0:u&&&(lanes.getD idx (0,0)).1=0
  . exact Or.inl h0
  . by_cases h1:u&&&(lanes.getD idx (0,0)).1=(lanes.getD idx (0,0)).1
    . exact Or.inr (Or.inl h1)
    . exact Or.inr (Or.inr (Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr (mem_map.mpr ⟨u,z,rfl⟩),h0,h1⟩))
 have ar:(binit - f1 l)&&&guard=guard:=by
  rw [hguard];exact C4 (avM_fn:=fun M'=>j7 M' A) s v f ak htr' j
 have bl:l.isEmpty=false:=by
  cases hl:l
  . exfalso
    have h1:=C3 k f htr';rw [hl,y6] at h1;have ai:0 < pairs.length:=by
     have ay:∃ b < i1,M.testBit b=true/\target.testBit b=true:=by
      by_contra hall;push Not at hall
      apply be;apply Nat.eq_of_testBit_eq;intro b;rw [Nat.zero_testBit]
      by_cases hb':b < i1
      . by_cases aa:M.testBit b=true
        . exact Bool.eq_false_iff.mpr (hall b hb' aa)
        . have av:M.testBit b=false:=Bool.eq_false_iff.mpr aa
          rw [i,Nat.testBit_land,av,Bool.and_false]
      . have aa:M.testBit b=false:=by
         have:=congrArg (fun n=>n.testBit b) a2
         rw [Nat.testBit_land,y3] at this;simp [hb'] at this;exact this
        rw [i,Nat.testBit_land,aa,Bool.and_false]
     have az:∃ b < i1,M.testBit b=true/\target.testBit b=false:=by
      by_contra hall;push Not at hall
      apply bd;apply Nat.eq_of_testBit_eq;intro b
      by_cases hb':b < i1
      . by_cases aa:M.testBit b=true
        . have bc:target.testBit b=true:=by
           cases h:target.testBit b
           . exact absurd h (hall b hb' aa)
           . rfl
          rw [bc,aa]
        . have av:M.testBit b=false:=Bool.eq_false_iff.mpr aa
          rw [i,Nat.testBit_land,av,Bool.and_false]
      . have aa:M.testBit b=false:=by
         have:=congrArg (fun n=>n.testBit b) a2
         rw [Nat.testBit_land,y3] at this;simp [hb'] at this;exact this
        rw [i,Nat.testBit_land,aa,Bool.and_false]
     obtain ⟨p,au,bj,bi⟩:=ay;obtain ⟨q,bh,bg,bf⟩:=az;have o:(p,q) ∈ pairs:=by
      simp only [pairs,T8,H1,List.mem_flatMap,mem_map,List.mem_filter,List.mem_range,
       and_eq_true,Bool.not_eq_true']
      exact ⟨p,⟨au,bj,bi⟩,q,⟨bh,bg,bf⟩,rfl⟩
     exact List.length_pos_of_mem o
    have hpow:1 < 2^pairs.length:=Nat.one_lt_pow (Nat.ne_of_gt ai) (by decide)
    omega
  . rfl
 have bk:u9 m60 guard binit K l=true:=by
  unfold u9;simp only [bl,Bool.not_false,Bool.true_and,and_eq_true,Nat.ble_eq,Nat.beq_eq,h9];refine ⟨⟨⟨ad,ar⟩,?_⟩,?_⟩
  . rw [hm60]
    cases hlen:beq l.length (K+1)
    . simp only [Bool.not_false];exact C3 k f htr'
    . simp only [Bool.not_true];exact A6 k v f htr' j (Nat.beq_eq.mp hlen)
  . split_ifs with h
    . rw [hm60];exact T1 k v f htr' j h
    . rfl
 have ah:I0 M req l=true:=by
  simp only [I0,List.all_eq_true,h9,List.contains_iff_mem];intro r hr;have hrS:=ax r hr;rw [<- af] at hrS;exact List.mem_toFinset.mp hrS
 have ac:l ∈ inpw.sublists.filter (fun l=>I0 M req l&&u9 m60 guard binit K l) :=
  List.mem_filter.mpr ⟨aj,by simp [ah,bk]⟩
 exact am l ac zs j hpor'
theorem Qp {M target ngoal m60 guard binit K:ℕ} {lanes:List (ℕ×ℕ)} {inpw:List J}
  {A:List ℕ}
  (ae:w3 M target ngoal m60 guard binit K lanes inpw A=true)
  (hL:∀ p ∈ lanes,U p.1 A (p.2 - 1))
  (ac:u9 m60 guard binit K inpw=true ->
   !j2 M target ngoal m60 guard K true 0 (sub binit (f1 inpw)) inpw=true) :
  Z M A K A:=by
 unfold w3 at ae;simp only [and_eq_true,Bool.not_eq_true',Nat.beq_eq,Nat.ble_eq,h9,q2,
  decide_eq_true_eq,List.all_eq_true,or_eq_true,List.contains_iff_mem] at ae
 obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨a2,k⟩,ht0_b⟩,ht1_b⟩,hngoal⟩,hm60⟩,hguard⟩,hbinit⟩,hK15⟩,hL_chk⟩,
  hnd_inpw⟩,hwf_inpw⟩,hcov_inpw⟩,hsub_inpw⟩:=ae
 have aw:target≠0:=fun he=>by simp [he] at ht0_b
 have av:target≠M:=fun he=>by simp [he] at ht1_b
 let pairs:=r0 M target (List.range i1)
 have i:∀ pq ∈ pairs,M.testBit pq.1=true/\target.testBit pq.1=true /\
   M.testBit pq.2=true/\target.testBit pq.2=false:=U9 M target (List.range i1)
 have j:∀ p ∈ lanes,p.1&&&M=p.1/\target&&&p.1≠0/\target&&&p.1≠p.1 /\
   1<=p.2/\¬ j4 (e5 p.1) (f4 p.1) (target&&&p.1) (p.2 - 1) 1 (j7 p.1 A):=by
  intro p hp;obtain ⟨⟨⟨⟨z,ao⟩,htp1⟩,am⟩,_⟩:=hL_chk p hp;have t:target&&&p.1=f8&&&p.1:=by
   rw [k,Nat.and_assoc,Nat.and_comm M p.1,z]
  refine ⟨z,?_,?_,am,?_⟩
  . rw [t];intro he;simp [he] at ao
  . rw [t];intro he;simp [he] at htp1
  . rw [t];exact hL p hp
 have o:∀ p ∈ lanes,1<=p.2/\p.2<=16+K:=by
  intro p hp;have hc:=hL_chk p hp;exact ⟨hc.1.2,hc.2⟩
 intro zs S m ag ap v;rw [<- k] at v
 let l:=inpw.filter (fun w=>decide (w.tt ∈ S))
 have ak:l=inpw:=by
  apply List.filter_eq_self.mpr;intro w hw;obtain ⟨u,s,y⟩:=mem_map.mp (hsub_inpw w hw);have hru:=ap u s;rw [y] at hru;exact decide_eq_true hru
 have f:∀ w ∈ inpw,d9 M pairs lanes w:=fun w hw=>N1 (hwf_inpw w hw);have aj:(inpw.map J.tt).toFinset=S:=by
  rw [<- ak]
  ext x;simp only [l,List.mem_toFinset,mem_map,List.mem_filter,decide_eq_true_eq]
  constructor
  . rintro ⟨w,⟨_,b0⟩,rfl⟩;exact b0
  . intro au
    have hx_av:=ag au;simp only [j7,Finset.mem_filter,List.mem_toFinset,mem_map] at hx_av
    rcases hx_av with ⟨⟨u,s,rfl⟩,ay,ax⟩
    rcases hcov_inpw u s with (h0 | h1) | r
    . exact absurd h0 ay
    . exact absurd h1 ax
    . obtain ⟨w,ai,ad⟩:=mem_map.mp r
      exact ⟨w,⟨ai,ad.symm ▸ au⟩,ad⟩
 have hpor':l9 (e5 M) (f4 M) target 1 0 zs (inpw.map J.tt).toFinset:=aj ▸ v;have htr':=m3 hpor';have ab:inpw.length<=K+1:=by
  have:=m7 htr'
  rw [List.toFinset_card_of_nodup hnd_inpw,List.length_map] at this;omega
 have hbi:=M2 K lanes (by omega)
  (fun p hp=>⟨(o p hp).1,by have:=(o p hp).2;omega⟩)
 have hsc:=H3 f (by omega)
 have hsub_bi:=k4 lanes.length (j6 K lanes) (f1 inpw) hbi.1 hsc.1 (fun idx e=>by
  have r:lanes.getD idx (0,0) ∈ lanes:=by
   rw [List.getD_eq_getElem?_getD,List.getElem?_eq_getElem e];exact List.getElem_mem e
  have:=o _ r
  rw [hbi.2 idx e,(hsc.2 idx e).1];have:=(hsc.2 idx e).2;omega)
 have a1:o9 (fun M'=>j7 M' A) lanes K 1 (binit - f1 inpw) inpw:=by
  rw [hbinit];refine ⟨hsub_bi.1,fun idx e=>?_⟩;have r:lanes.getD idx (0,0) ∈ lanes:=by
   rw [List.getD_eq_getElem?_getD,List.getElem?_eq_getElem e];exact List.getElem_mem e
  have hlp:=j _ r;have hlb:=o _ r;rw [hsub_bi.2 idx e,hbi.2 idx e,(hsc.2 idx e).1];have hsl:=(hsc.2 idx e).2;refine ⟨by omega,0,0,j7 (lanes.getD idx (0,0)).1 A,by omega,Finset.Subset.refl _,?_,by omega⟩
  intro w hw;obtain ⟨u,s,y⟩:=mem_map.mp (hsub_inpw w hw);have az:w.tt&&&(lanes.getD idx (0,0)).1=u&&&(lanes.getD idx (0,0)).1:=by
   rw [<- y,Nat.and_assoc,Nat.and_comm M _,hlp.1]
  rw [az]
  by_cases h0:u&&&(lanes.getD idx (0,0)).1=0
  . exact Or.inl h0
  . by_cases h1:u&&&(lanes.getD idx (0,0)).1=(lanes.getD idx (0,0)).1
    . exact Or.inr (Or.inl h1)
    . exact Or.inr (Or.inr (Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr (mem_map.mpr ⟨u,s,rfl⟩),h0,h1⟩))
 have al:(binit - f1 inpw)&&&guard=guard:=by
  rw [hguard];exact C4 (avM_fn:=fun M'=>j7 M' A) j hnd_inpw f a1 htr' m
 have bf:inpw.isEmpty=false:=by
  cases hl:inpw
  . exfalso
    have h1:=C3 i f htr';rw [hl,y6] at h1;have af:0 < pairs.length:=by
     have aq:∃ b < i1,M.testBit b=true/\target.testBit b=true:=by
      by_contra hall;push Not at hall
      apply aw;apply Nat.eq_of_testBit_eq;intro b;rw [Nat.zero_testBit]
      by_cases hb':b < i1
      . by_cases aa:M.testBit b=true
        . exact Bool.eq_false_iff.mpr (hall b hb' aa)
        . have an:M.testBit b=false:=Bool.eq_false_iff.mpr aa
          rw [k,Nat.testBit_land,an,Bool.and_false]
      . have aa:M.testBit b=false:=by
         have:=congrArg (fun n=>n.testBit b) a2
         rw [Nat.testBit_land,y3] at this;simp [hb'] at this;exact this
        rw [k,Nat.testBit_land,aa,Bool.and_false]
     have ar:∃ b < i1,M.testBit b=true/\target.testBit b=false:=by
      by_contra hall;push Not at hall
      apply av;apply Nat.eq_of_testBit_eq;intro b
      by_cases hb':b < i1
      . by_cases aa:M.testBit b=true
        . have b1:target.testBit b=true:=by
           cases h:target.testBit b
           . exact absurd h (hall b hb' aa)
           . rfl
          rw [b1,aa]
        . have an:M.testBit b=false:=Bool.eq_false_iff.mpr aa
          rw [k,Nat.testBit_land,an,Bool.and_false]
      . have aa:M.testBit b=false:=by
         have:=congrArg (fun n=>n.testBit b) a2
         rw [Nat.testBit_land,y3] at this;simp [hb'] at this;exact this
        rw [k,Nat.testBit_land,aa,Bool.and_false]
     obtain ⟨p,am,bd,bc⟩:=aq;obtain ⟨q,bb,ba,b2⟩:=ar;have r:(p,q) ∈ pairs:=by
      simp only [pairs,T8,H1,List.mem_flatMap,mem_map,List.mem_filter,List.mem_range,
       and_eq_true,Bool.not_eq_true']
      exact ⟨p,⟨am,bd,bc⟩,q,⟨bb,ba,b2⟩,rfl⟩
     exact List.length_pos_of_mem r
    have hpow:1 < 2^pairs.length:=Nat.one_lt_pow (Nat.ne_of_gt af) (by decide)
    omega
  . rfl
 have be:u9 m60 guard binit K inpw=true:=by
  unfold u9;simp only [bf,Bool.not_false,Bool.true_and,and_eq_true,Nat.ble_eq,Nat.beq_eq,h9];refine ⟨⟨⟨ab,al⟩,?_⟩,?_⟩
  . rw [hm60]
    cases hlen:beq inpw.length (K+1)
    . simp only [Bool.not_false];exact C3 i f htr'
    . simp only [Bool.not_true];exact A6 i hnd_inpw f htr' m (Nat.beq_eq.mp hlen)
  . split_ifs with h
    . rw [hm60];exact T1 i hnd_inpw f htr' m h
    . rfl
 have h1:=Cl (avM_fn:=fun M'=>j7 M' A) aw av i j K true 0
  (binit - f1 inpw) zs inpw hnd_inpw f a1 hpor' m
 rw [<- hngoal,<- hm60,<- hguard] at h1;have h2:=ac be;change !j2 M target ngoal m60 guard K true 0 (binit - f1 inpw) inpw=true at h2;rw [h1] at h2;exact Bool.noConfusion h2
theorem F9 {M target ngoal m60 guard binit K:ℕ} {lanes:List (ℕ×ℕ)} {A:List ℕ}
  (f:d6 M target ngoal m60 guard binit K lanes=true)
  (hL:∀ p ∈ lanes,U p.1 A (p.2 - 1))
  (e:([⟨0,sub binit (f1 (k5 M target lanes A)),k5 M target lanes A⟩]:List h7).all
   (fun s=>!j2 M target ngoal m60 guard K true s.ls s.pz s.ws)=true) :
  Z M A K A :=
 Qp (U4 f) hL (fun _=>by simpa using e)
theorem Qs {K m:ℕ}
  (f:a3.all (fun x=>(land x b8==x)&&(x != 0)&&(x != b8))=true)
  (h:Z b8 (B m) K (B m)) (zs:List ℕ) (hk:zs.length<=K) :
  ¬ l9 (e5 b8) (f4 b8) f8 1 0 zs (B m).toFinset:=by
 have e {x:ℕ} (hx:x ∈ B m):x&&&b8=x/\x≠0/\x≠b8:=by
  have hp:=List.all_eq_true.mp f x (M6 a3 m x hx);simpa [and_eq_true,h9,and_assoc] using hp
 have ht:f8&&&b8=f8:=G2.2.2;rw [<- ht];apply h zs (B m).toFinset hk
 . intro x hx
   have hm:=List.mem_toFinset.mp hx;have hp:=e hm;exact Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr (mem_map.mpr ⟨x,hm,hp.1⟩),hp.2⟩
 . intro x hx
   rw [(e hx).1];exact List.mem_toFinset.mpr hx
theorem a4 {M k:ℕ} {A A':List ℕ} (h:A.all (fun a=>A'.contains a)=true) (h':U M A' k):U M A k:=Qw h h'
theorem a5 (am:ℕ) {M k:ℕ} (h:c9 M k):U M (B am) k:=Qf am h
theorem b9 {M k:ℕ} (h:c9 M k):U M a3 k:=h
theorem d5 {M k:ℕ} (h:U M a3 k):c9 M k:=h
theorem d4 (w:ℕ) {M K:ℕ} {A A' req:List ℕ}
 (hA:A.all (fun a=>a==w||A'.contains a)=true) (h1:Z M A' K req) (h2:Z M A K (w::req)):Z M A K req:=Sc w hA h1 h2
theorem d0 {M K:ℕ} {A req req':List ℕ} (e:req'.all (fun r=>req.contains r)=true) (h:Z M A K req'):Z M A K req:=Rf e h
theorem I5 {M K:ℕ} {A:List ℕ} (req:List ℕ) (h:U M A K):Z M A K req:=Qa req h
theorem k7 {M K:ℕ} {A:List ℕ} (h:Z M A K []):U M A K:=S6 h
theorem N {a b:Bool} (h:(a&&b)=true):a=true:=(and_eq_true a b ▸ h).1
theorem O {a b:Bool} (h:(a&&b)=true):b=true:=(and_eq_true a b ▸ h).2
theorem I {a b c d:Bool} (h:(((a&&b)&&c)&&d)=true):a=true:=N (N (N h))
theorem G {a b c d:Bool} (h:(((a&&b)&&c)&&d)=true):b=true:=O (N (N h))
theorem E {a b c d:Bool} (h:(((a&&b)&&c)&&d)=true):c=true:=O (N h)
theorem H {a b c d:Bool} (h:(((a&&b)&&c)&&d)=true):d=true:=O h
def N8 (M:ℕ) (A:List ℕ):List ℕ:=(A.map (fun a=>land a M)).filter (fun y=>!beq y 0&&!beq y M)
lemma Bl {M:ℕ} {A:List ℕ} {x:ℕ} :
  x ∈ N8 M A<->x ∈ j7 M A:=by
 simp only [N8,j7,List.mem_filter,mem_map,Finset.mem_filter,List.mem_toFinset,
  and_eq_true,Bool.not_eq_true',Nat.beq_eq,h9]
 constructor
 . rintro ⟨⟨a,ha,rfl⟩,h0,h1⟩
   exact ⟨⟨a,ha,rfl⟩,fun h=>by simp [h] at h0,fun h=>by simp [h] at h1⟩
 . rintro ⟨⟨a,ha,rfl⟩,h0,h1⟩
   exact ⟨⟨a,ha,rfl⟩,Bool.eq_false_iff.mpr (fun h=>h0 (Nat.beq_eq.mp h)),Bool.eq_false_iff.mpr (fun h=>h1 (Nat.beq_eq.mp h))⟩
def X (n:ℕ):List (ℕ×ℕ):=if h:n=0 then [] else (n % 64,(n/64) % 64)::X (n/4096)
def V (xs:List (ℕ×ℕ)) (M M':ℕ) (A A':List ℕ):Bool:=beq (l4 xs M) M'&&beq (l4 xs (land f8 M)) (land f8 M')&&(N8 M A).all (fun x=>(N8 M' A').contains (l4 xs x))
theorem Y {xs:List (ℕ×ℕ)} {M M' k:ℕ} {A A':List ℕ}
  (e:V xs M M' A A'=true)
  (h:U M' A' k):U M A k:=by
 unfold V at e;simp only [and_eq_true,Nat.beq_eq,h9,List.all_eq_true,List.contains_iff_mem] at e;obtain ⟨⟨hM,hT⟩,h12⟩:=e;intro hb;have hb':=Qo xs M (f8&&&M) k 1 (j7 M A) hb;rw [hM,hT] at hb';apply h;apply C5 hb';intro y hy;obtain ⟨x,hx,rfl⟩:=Finset.mem_image.mp hy;exact Bl.mp (h12 x (Bl.mpr hx))
lemma U2:∀ (xs:List ℕ) (m:ℕ),xs.Nodup->(y8 xs m).Nodup
 | [],_,_=>List.nodup_nil
 | x::xs,m,e=>by
  rw [List.nodup_cons] at e;unfold y8;split_ifs
  . rw [List.nodup_cons]
    exact ⟨fun f=>e.1 (M6 xs (m/2) x f),U2 xs (m/2) e.2⟩
  . exact U2 xs (m/2) e.2
def g0 (M_sub K_sub K:ℕ) (A:List ℕ):Bool:=beq (land M_sub b8) M_sub&&!beq (land f8 M_sub) 0&&!beq (land f8 M_sub) M_sub&&ble K ((A.filter (fun u=>f2 M_sub u)).length+K_sub)
theorem g5 {M_sub K_sub K m:ℕ}
  (r:a3.all (fun x=>(land x b8==x)&&(x != 0)&&(x != b8))=true)
  (a2:a3.Nodup)
  (e:g0 M_sub K_sub K (B m)=true)
  (hL:U M_sub (B m) K_sub) :
  Z b8 (B m) K (B m):=by
 unfold g0 at e;simp only [and_eq_true,Bool.not_eq_true',Nat.beq_eq,Nat.ble_eq,h9] at e;obtain ⟨⟨⟨n,q⟩,ht1_b⟩,hlen_ge⟩:=e;have a1:f8&&&M_sub≠0:=fun h=>by simp [h] at q
 have z:f8&&&M_sub≠M_sub:=fun h=>by simp [h] at ht1_b
 have ht:f8&&&b8=f8:=G2.2.2;have j {x:ℕ} (hx:x ∈ B m):x&&&b8=x/\x≠0/\x≠b8:=by
  have hp:=List.all_eq_true.mp r x (M6 a3 m x hx);simpa [and_eq_true,h9,and_assoc] using hp
 intro zs S hzs_le l y o;rw [ht] at o;have v:S=(B m).toFinset:=by
  ext x
  constructor
  . intro hx
    have hav:=l hx;simp only [j7,Finset.mem_filter,List.mem_toFinset,mem_map] at hav
    rcases hav with ⟨⟨u,hu,rfl⟩,_,_⟩
    rw [(j hu).1];exact List.mem_toFinset.mpr hu
  . intro hx
    have hu:=List.mem_toFinset.mp hx;have hr:=y x hu
    rwa [(j hu).1] at hr
 subst v;have htr:=m3 o;have k:∀ t ∈ (B m).toFinset,j0 M_sub (j7 M_sub (B m)) (t&&&M_sub):=by
  intro t p;have hu:=List.mem_toFinset.mp p
  by_cases h0:t&&&M_sub=0
  . exact Or.inl h0
  . by_cases h1:t&&&M_sub=M_sub
    . exact Or.inr (Or.inl h1)
    . exact Or.inr (Or.inr (Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr (mem_map.mpr ⟨t,hu,rfl⟩),h0,h1⟩))
 obtain ⟨mc,hmc_le,aa⟩:=Bm n a1 z zs 1 (B m).toFinset (j7 M_sub (B m)) htr k;have s:(B m).Nodup:=U2 a3 m a2;have i:((B m).toFinset.filter (fun w=>f2 M_sub w=true)) =
   ((B m).filter (fun w=>f2 M_sub w)).toFinset:=by
  ext x;simp
 have hflt_card:((B m).toFinset.filter (fun w=>f2 M_sub w=true)).card =
   ((B m).filter (fun w=>f2 M_sub w)).length:=by
  rw [i,List.toFinset_card_of_nodup (s.filter _)]
 have f:mc<=K_sub:=by omega
 exact hL (M8 aa f (le_refl 1))
def C6 (f e K:ℕ) (h:List ℕ) (M:ℕ) :
  List J->List ℕ->ℕ->ℕ->ℕ->List J->List h7
 | [],_,len,pz,cut1,acc =>
   Bool.rec (motive:=fun _=>List h7) []
    (let l:=acc.reverse
     Bool.rec (motive:=fun _=>List h7) [] [⟨0,pz,l⟩]
      (Bool.rec
       (Bool.rec true (p0 f l) (beq len K))
       (beq (c7 false l) f)
       (beq len (K+1))))
    (!acc.isEmpty&&beq cut1 f)
 | w::ws,sufs,len,pz,cut1,acc =>
   List.rec (motive:=fun _=>List h7) []
    (fun suf sufsTl _ =>
     let om :=
      Bool.rec (motive:=fun _=>List h7)
       (Bool.rec (motive:=fun _=>List h7) []
        (C6 f e K h M ws sufsTl len pz cut1 acc)
        (beq (lor cut1 suf) f))
       []
       (h.any (fun r=>beq (land r M) w.tt))
     let incl :=
      Bool.rec (motive:=fun _=>List h7) []
       (L5 (sub pz w.c) fun pz' =>
        Bool.rec (motive:=fun _=>List h7) []
         (L5 (lor cut1 w.s1) fun cut1' =>
          Bool.rec (motive:=fun _=>List h7) []
           (C6 f e K h M ws sufsTl (succ len) pz' cut1' (w::acc))
           (beq (lor cut1' suf) f))
         (beq (land pz' e) e))
       (ble (succ len) (K+1))
     om++incl)
    sufs
def u0 (j f h K:ℕ) (i:List ℕ) (M:ℕ) (e:List J):List h7:=C6 j f K i M e (D4 true e) 0 h 0 []
lemma Tb (l1 l2:List J):f1 (l1++l2)=f1 l1+f1 l2:=by
 induction l1 with
 | nil=>simp [f1]
 | cons w ws ih=>change w.c+f1 (ws++l2)=(w.c+f1 ws)+f1 l2;omega
lemma Tn {M:ℕ} {pairs:List (ℕ×ℕ)} {lanes:List (ℕ×ℕ)} {w:J}
  (hw:d9 M pairs lanes w) (r:ℕ) (hr:pairs.length<=r):w.s1.testBit r=false:=by
 rw [hw.hs1,hw.hlo,hw.hhi,Nat.testBit_xor,q6,q5];have hn:¬ r < pairs.length:=by omega
 simp [hn]
lemma S8 {M:ℕ} {pairs:List (ℕ×ℕ)} {lanes:List (ℕ×ℕ)} {d:Bool}
  {ws:List J} (e:∀ w ∈ ws,d9 M pairs lanes w) (r:ℕ) (hr:pairs.length<=r) :
  (c7 d ws).testBit r=false:=by
 rw [k8];simp only [List.any_eq_false];intro w hw;have h1:=Tn (e w hw) r hr
 cases d
 . change ¬ (w.s0.testBit r=true)
   rw [(e w hw).hs0,Nat.testBit_land,h1,Bool.and_false];decide
 . change ¬ (w.s1.testBit r=true)
   rw [h1];decide
lemma Bp {M:ℕ} {pairs:List (ℕ×ℕ)} {lanes:List (ℕ×ℕ)}
  {ws:List J} (f:∀ w ∈ ws,d9 M pairs lanes w) (h:c7 false ws=2^pairs.length - 1) :
  c7 true ws=2^pairs.length - 1:=by
 apply Nat.eq_of_testBit_eq;intro r
 by_cases hr:r < pairs.length
 . have hm:(2^pairs.length - 1).testBit r=true:=by rw [Nat.testBit_two_pow_sub_one];simpa using hr
   rw [hm];have hf:=congrArg (fun x=>x.testBit r) h;rw [hm,k8,List.any_eq_true] at hf;obtain ⟨w,hw,e⟩:=hf;rw [k8,List.any_eq_true];refine ⟨w,hw,?_⟩;change w.s0.testBit r=true at e;rw [(f w hw).hs0,Nat.testBit_land,and_eq_true] at e;exact e.2
 . have i:pairs.length<=r:=by omega
   rw [S8 f r i,Nat.testBit_two_pow_sub_one];simp [hr]
lemma Bj {M:ℕ} {pairs:List (ℕ×ℕ)} {lanes:List (ℕ×ℕ)}
  {l1 l2 ws:List J} (i:l2.Sublist ws)
  (h:∀ w ∈ l1,d9 M pairs lanes w) (f:∀ w ∈ ws,d9 M pairs lanes w)
  (e:c7 true (l1++l2)=2^pairs.length - 1) :
  lor (c7 true l1) (c7 true ws)=2^pairs.length - 1:=by
 apply Nat.eq_of_testBit_eq;intro r;change ((c7 true l1)|||(c7 true ws)).testBit r=_;rw [Nat.testBit_lor]
 by_cases hr:r < pairs.length
 . have hm:(2^pairs.length - 1).testBit r=true:=by rw [Nat.testBit_two_pow_sub_one];simpa using hr
   rw [hm];have hf:=congrArg (fun x=>x.testBit r) e;rw [hm,y0,Nat.testBit_lor,or_eq_true] at hf
   rcases hf with h1 | h2
   . rw [h1,Bool.true_or]
   . rw [k8,List.any_eq_true] at h2
     obtain ⟨w,hw,l⟩:=h2;have k:(c7 true ws).testBit r=true:=by
      rw [k8,List.any_eq_true];exact ⟨w,i.subset hw,l⟩
     rw [k,Bool.or_true]
 . have j:pairs.length<=r:=by omega
   rw [S8 h r j,S8 f r j,Nat.testBit_two_pow_sub_one];simp [hr]
lemma Rb {M K:ℕ} {pairs:List (ℕ×ℕ)} {lanes:List (ℕ×ℕ)}
  (hK15:K<=15) (f:∀ p ∈ lanes,1<=p.2/\p.2<=16+K)
  {p q:List J} (h:∀ w ∈ p,d9 M pairs lanes w) (j:∀ w ∈ q,d9 M pairs lanes w)
  (l:(p++q).length<=K+1)
  (hg:(j6 K lanes - f1 (p++q))&&&f0 lanes.length=f0 lanes.length) :
  (j6 K lanes - f1 p)&&&f0 lanes.length=f0 lanes.length:=by
 have hbi:=M2 K lanes (by omega)
  (fun r hr=>⟨(f r hr).1,by have:=(f r hr).2;omega⟩)
 have i:∀ w ∈ p++q,d9 M pairs lanes w:=fun w hw=>by
  rcases mem_append.mp hw with hp | hq
  . exact h w hp
  . exact j w hq
 have hsc_pq:=H3 i (by omega)
 have hsc_p:=H3 h (by simp at l;omega)
 have hsub_pq:=k4 lanes.length (j6 K lanes) (f1 (p++q)) hbi.1 hsc_pq.1 (fun idx e=>by
  have k:lanes.getD idx (0,0) ∈ lanes:=by
   rw [List.getD_eq_getElem?_getD,List.getElem?_eq_getElem e];exact List.getElem_mem e
  have:=f _ k
  rw [hbi.2 idx e,(hsc_pq.2 idx e).1];have:=(hsc_pq.2 idx e).2;omega)
 have hsub_p:=k4 lanes.length (j6 K lanes) (f1 p) hbi.1 hsc_p.1 (fun idx e=>by
  have k:lanes.getD idx (0,0) ∈ lanes:=by
   rw [List.getD_eq_getElem?_getD,List.getElem?_eq_getElem e];exact List.getElem_mem e
  have:=f _ k
  rw [hbi.2 idx e,(hsc_p.2 idx e).1];have:=(hsc_p.2 idx e).2;simp at l;omega)
 rw [r5 lanes.length _ hsub_pq.1] at hg;rw [r5 lanes.length _ hsub_p.1];intro idx e;have h1:=hg idx e;rw [hsub_pq.2 idx e,(hsc_pq.2 idx e).1] at h1;rw [hsub_p.2 idx e,(hsc_p.2 idx e).1];have hle_sl:g7 p idx<=g7 (p++q) idx:=by
  clear h1 hsub_pq hsub_p hsc_pq hsc_p hbi hg i h j l
  induction p with
  | nil=>simp [g7]
  | cons w ws ih=>simp only [List.cons_append,g7];exact Nat.add_le_add_left ih _
 omega
lemma Bk {M K:ℕ} {pairs:List (ℕ×ℕ)} {lanes:List (ℕ×ℕ)} {ao:List ℕ}
  (aq:K<=15) (ag:∀ p ∈ lanes,1<=p.2/\p.2<=16+K) :
  ∀ (ws acc l2:List J),
   l2.Sublist ws ->
   ((acc.reverse++ws).map J.tt).Nodup ->
   (∀ w ∈ acc.reverse++ws,d9 M pairs lanes w) ->
   I0 M ao (acc.reverse++l2)=true ->
   u9 (2^pairs.length - 1) (f0 lanes.length) (j6 K lanes) K (acc.reverse++l2)=true ->
   (⟨0,j6 K lanes - f1 (acc.reverse++l2),acc.reverse++l2⟩:h7) ∈
    C6 (2^pairs.length - 1) (f0 lanes.length) K ao M ws (D4 true ws)
     acc.length (j6 K lanes - f1 acc.reverse) (c7 true acc.reverse) acc:=by
 intro ws;induction ws with
 | nil =>
  intro acc l2 e _ n _ z
  cases e
  simp only [List.append_nil] at n z ⊢;unfold u9 at z;simp only [and_eq_true,Bool.not_eq_true',Nat.ble_eq,Nat.beq_eq,h9] at z;obtain ⟨⟨⟨⟨au,hlen⟩,hgd⟩,hnc⟩,hdj⟩:=z;have v:(!acc.isEmpty)=true:=by
   cases acc with
   | nil=>simp at au
   | cons _ _=>rfl
  have an:c7 true acc.reverse=2^pairs.length - 1:=by
   cases hlen_eq:acc.length.beq (K+1)
   . simp [hlen_eq] at hnc;exact hnc
   . simp [hlen_eq] at hnc;exact Bp n hnc
  unfold C6;have af:(!acc.isEmpty&&beq (c7 true acc.reverse) (2^pairs.length - 1))=true:=by
   simp [v,an]
  have ae:Bool.rec
    (Bool.rec true (p0 (2^pairs.length - 1) acc.reverse) (beq acc.length K))
    (beq (c7 false acc.reverse) (2^pairs.length - 1))
    (beq acc.length (K+1))=true:=by
   cases h1:acc.length.beq (K+1)
   . simp only [e0,false_eq_true,↓reduceIte]
     cases h2:acc.length.beq K
     . rfl
     . simp only [e0,↓reduceIte]
       have ap:acc.length=K:=Nat.beq_eq.mp h2;simp [ap] at hdj;exact hdj
   . simp only [e0,↓reduceIte];simp [h1] at hnc;exact Nat.beq_eq.mpr hnc
  rw [af];change (⟨0,j6 K lanes - f1 acc.reverse,acc.reverse⟩:h7) ∈
   Bool.rec (motive:=fun _=>List h7) [] [⟨0,j6 K lanes - f1 acc.reverse,acc.reverse⟩]
    (Bool.rec
     (Bool.rec true (p0 (2^pairs.length - 1) acc.reverse) (beq acc.length K))
     (beq (c7 false acc.reverse) (2^pairs.length - 1))
     (beq acc.length (K+1)))
  rw [ae];exact List.mem_singleton_self _
 | cons w ws ih =>
  intro acc l2 e a1 n a2 z;have f:∀ x ∈ acc.reverse,d9 M pairs lanes x:=fun x hx=>n x (List.mem_append_left _ hx);have ai:d9 M pairs lanes w:=n w (List.mem_append_right _ (List.mem_cons_self));have i:∀ x ∈ ws,d9 M pairs lanes x:=fun x hx=>n x (List.mem_append_right _ (List.mem_cons_of_mem _ hx));have aj:∀ x ∈ acc.reverse++l2,d9 M pairs lanes x:=fun x hx=>by
   rcases mem_append.mp hx with ha | hl
   . exact f x ha
   . exact n x (List.mem_append_right _ (e.subset hl))
  have hok_u:=z;unfold u9 at hok_u;simp only [and_eq_true,Bool.not_eq_true',Nat.ble_eq,Nat.beq_eq,h9] at hok_u;have h:c7 true (acc.reverse++l2)=2^pairs.length - 1:=by
   have hnc:=hok_u.1.2
   cases hlen_eq:(acc.length+l2.length).beq (K+1)
   . simp [hlen_eq] at hnc;exact hnc
   . simp [hlen_eq] at hnc;exact Bp aj hnc
  rw [Sz true (w::ws)];unfold C6;simp only [mem_append]
  cases e with
  | cons _ hsub' =>
   left;have q:ao.any (fun r=>beq (land r M) w.tt)=false:=by
    cases hr_any:ao.any (fun r=>beq (land r M) w.tt)
    . rfl
    . exfalso
      obtain ⟨r,ak,al⟩:=List.any_eq_true.mp hr_any;have hreq_all:=List.all_eq_true.mp a2 r ak;rw [List.contains_iff_mem] at hreq_all;have aa:land r M=w.tt:=Nat.beq_eq.mp al;rw [aa] at hreq_all;rw [List.map_append,List.nodup_append] at a1;obtain ⟨hnd1,ah,am⟩:=a1;rw [List.map_cons,List.nodup_cons] at ah;rw [List.map_append,mem_append] at hreq_all
      rcases hreq_all with u | y
      . exact am w.tt u w.tt (List.mem_cons_self) rfl
      . exact ah.1 ((List.Sublist.map J.tt hsub').subset y)
   have j:lor (c7 true acc.reverse) (c7 true ws)=2^pairs.length - 1 :=
    Bj hsub' f i h
   simp only [q,j,Nat.beq_refl,e0,false_eq_true,↓reduceIte];have hnd':((acc.reverse++ws).map J.tt).Nodup:=by
    have o:(acc.reverse++ws).Sublist (acc.reverse++(w::ws)) :=
     List.Sublist.append (List.Sublist.refl _) (List.sublist_cons_self w ws)
    exact a1.sublist (o.map J.tt)
   have hwf':∀ x ∈ acc.reverse++ws,d9 M pairs lanes x:=fun x hx=>by
    rcases mem_append.mp hx with ha | ar
    . exact f x ha
    . exact i x ar
   exact ih acc l2 hsub' hnd' hwf' a2 z
  | cons_cons _ hsub' =>
   rename_i l2';right;have m:ble (succ acc.length) (K+1)=true:=by
    apply Nat.ble_eq.mpr;have hl:=hok_u.1.1.1.2;simp only [length_append,List.length_reverse,length_cons] at hl;omega
   have l:(w::acc).reverse++l2'=acc.reverse++(w::l2'):=by simp
   have ac:f1 (w::acc).reverse=f1 acc.reverse+w.c:=by
    rw [List.reverse_cons,Tb];change f1 acc.reverse+(w.c+0)=_;omega
   have ad:sub (j6 K lanes - f1 acc.reverse) w.c =
     j6 K lanes - f1 (w::acc).reverse:=by
    rw [ac];exact Nat.sub_sub _ _ _
   have k:∀ x ∈ (w::acc).reverse,d9 M pairs lanes x:=fun x hx=>by
    rw [List.reverse_cons,mem_append,List.mem_singleton] at hx
    rcases hx with ha | rfl
    . exact f x ha
    . exact ai
   have hwf_l2':∀ x ∈ l2',d9 M pairs lanes x:=fun x hx=>i x (hsub'.subset hx);have s:(j6 K lanes - f1 (w::acc).reverse)&&&f0 lanes.length =
     f0 lanes.length:=by
    apply Rb aq ag k hwf_l2'
    . rw [l];exact hok_u.1.1.1.2
    . rw [l];exact hok_u.1.1.2
   have t:lor (c7 true acc.reverse) w.s1=c7 true (w::acc).reverse:=by
    rw [List.reverse_cons,y0];change (c7 true acc.reverse)|||w.s1=(c7 true acc.reverse)|||(w.s1|||0);simp
   have j:lor (c7 true (w::acc).reverse) (c7 true ws)=2^pairs.length - 1:=by
    apply Bj hsub' k i;rw [l];exact h
   simp only [m,e0,↓reduceIte,z4,ad,h9,s,Nat.beq_refl,t,j];have hnd':(((w::acc).reverse++ws).map J.tt).Nodup:=by
    simpa [List.reverse_cons,List.append_assoc] using a1
   have hwf':∀ x ∈ (w::acc).reverse++ws,d9 M pairs lanes x:=by
    simpa [List.reverse_cons,List.append_assoc] using n
   have hres:=ih (w::acc) l2' hsub' hnd' hwf' (by rw [l];exact a2) (by rw [l];exact z)
   simpa [l] using hres
theorem Ru {M target ngoal m60 guard binit K:ℕ} {lanes:List (ℕ×ℕ)} {inpw:List J}
  {A req:List ℕ}
  (t:w3 M target ngoal m60 guard binit K lanes inpw A=true)
  (hL:∀ p ∈ lanes,U p.1 A (p.2 - 1))
  (ab:(u0 m60 guard binit K req M inpw).all
   (fun s=>!j2 M target ngoal m60 guard K true s.ls s.pz s.ws)=true) :
  Z M A K req:=by
 have hchk0:=t;unfold w3 at t;simp only [and_eq_true,Bool.not_eq_true',Nat.beq_eq,Nat.ble_eq,h9,q2,
  decide_eq_true_eq,List.all_eq_true,or_eq_true,List.contains_iff_mem] at t
 obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hM_sub,ae⟩,ht0_b⟩,ht1_b⟩,hngoal⟩,hm60⟩,hguard⟩,hbinit⟩,hK15⟩,k⟩,
  hnd_inpw⟩,hwf_inpw⟩,hcov_inpw⟩,hsub_inpw⟩:=t
 have ak:target≠0:=fun he=>by simp [he] at ht0_b
 have aj:target≠M:=fun he=>by simp [he] at ht1_b
 let pairs:=r0 M target (List.range i1)
 have a2:∀ pq ∈ pairs,M.testBit pq.1=true/\target.testBit pq.1=true /\
   M.testBit pq.2=true/\target.testBit pq.2=false:=U9 M target (List.range i1)
 have i:∀ p ∈ lanes,p.1&&&M=p.1/\target&&&p.1≠0/\target&&&p.1≠p.1 /\
   1<=p.2/\¬ j4 (e5 p.1) (f4 p.1) (target&&&p.1) (p.2 - 1) 1 (j7 p.1 A):=by
  intro p hp;obtain ⟨⟨⟨⟨o,ag⟩,htp1⟩,al⟩,_⟩:=k p hp;have j:target&&&p.1=f8&&&p.1:=by
   rw [ae,Nat.and_assoc,Nat.and_comm M p.1,o]
  refine ⟨o,?_,?_,al,?_⟩
  . rw [j];intro he;simp [he] at ag
  . rw [j];intro he;simp [he] at htp1
  . rw [j];exact hL p hp
 have f:∀ p ∈ lanes,1<=p.2/\p.2<=16+K:=fun p hp=>⟨(k p hp).1.2,(k p hp).2⟩;have n:∀ w ∈ inpw,d9 M pairs lanes w:=fun w hw=>N1 (hwf_inpw w hw);apply Ct hchk0 hL;intro l hl zs z hpor';obtain ⟨m,v⟩:=List.mem_filter.mp hl;have h:l.Sublist inpw:=List.mem_sublists.mp m;obtain ⟨a1,af⟩:=and_eq_true _ _ ▸ v;have q:(⟨0,binit - f1 l,l⟩:h7) ∈ u0 m60 guard binit K req M inpw:=by
  unfold u0;rw [hm60,hguard,hbinit];have h1:=Bk hK15 f inpw [] l h
   (by simpa using hnd_inpw) (by simpa using n)
   (by simpa using a1) (by simpa [hm60,hguard,hbinit] using af)
  simpa [f1,c7] using h1
 have x:∀ w ∈ l,d9 M pairs lanes w:=fun w hw=>n w (h.subset hw);have y:(l.map J.tt).Nodup:=hnd_inpw.sublist (h.map J.tt);have htr':=m3 hpor';have hcard_l:l.length<=K+1:=by
  have:=m7 htr'
  rw [List.toFinset_card_of_nodup y,List.length_map] at this;omega
 have hbi:=M2 K lanes (by omega)
  (fun p hp=>⟨(f p hp).1,by have:=(f p hp).2;omega⟩)
 have hsc:=H3 x (by omega)
 have hsub_bi:=k4 lanes.length (j6 K lanes) (f1 l) hbi.1 hsc.1 (fun idx e=>by
  have r:lanes.getD idx (0,0) ∈ lanes:=by
   rw [List.getD_eq_getElem?_getD,List.getElem?_eq_getElem e];exact List.getElem_mem e
  have:=f _ r
  rw [hbi.2 idx e,(hsc.2 idx e).1];have:=(hsc.2 idx e).2;omega)
 have aa:o9 (fun M'=>j7 M' A) lanes K 1 (binit - f1 l) l:=by
  rw [hbinit];refine ⟨hsub_bi.1,fun idx e=>?_⟩;have r:lanes.getD idx (0,0) ∈ lanes:=by
   rw [List.getD_eq_getElem?_getD,List.getElem?_eq_getElem e];exact List.getElem_mem e
  have hlp:=i _ r;have hlb:=f _ r;rw [hsub_bi.2 idx e,hbi.2 idx e,(hsc.2 idx e).1];have hsl:=(hsc.2 idx e).2;refine ⟨by omega,0,0,j7 (lanes.getD idx (0,0)).1 A,by omega,Finset.Subset.refl _,?_,by omega⟩
  intro w hw;obtain ⟨u,ac,ad⟩:=mem_map.mp (hsub_inpw w (h.subset hw));have ah:w.tt&&&(lanes.getD idx (0,0)).1=u&&&(lanes.getD idx (0,0)).1:=by
   rw [<- ad,Nat.and_assoc,Nat.and_comm M _,hlp.1]
  rw [ah]
  by_cases h0:u&&&(lanes.getD idx (0,0)).1=0
  . exact Or.inl h0
  . by_cases h1:u&&&(lanes.getD idx (0,0)).1=(lanes.getD idx (0,0)).1
    . exact Or.inr (Or.inl h1)
    . exact Or.inr (Or.inr (Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr (mem_map.mpr ⟨u,ac,rfl⟩),h0,h1⟩))
 have h1:=Cl (avM_fn:=fun M'=>j7 M' A) ak aj a2 i K true 0
  (binit - f1 l) zs l y x aa hpor' z
 rw [<- hngoal,<- hm60,<- hguard] at h1;have h2:=List.all_eq_true.mp ab ⟨0,binit - f1 l,l⟩ q;change !j2 M target ngoal m60 guard K true 0 (binit - f1 l) l=true at h2;rw [h1] at h2;exact Bool.noConfusion h2
theorem c8 {M target ngoal m60 guard binit K:ℕ} {lanes:List (ℕ×ℕ)} {A req:List ℕ}
  (f:d6 M target ngoal m60 guard binit K lanes=true)
  (hL:∀ p ∈ lanes,U p.1 A (p.2 - 1))
  (e:(u0 m60 guard binit K req M (k5 M target lanes A)).all
   (fun s=>!j2 M target ngoal m60 guard K true s.ls s.pz s.ws)=true) :
  Z M A K req :=
 Ru (U4 f) hL e
theorem e1 {M target ngoal m60 guard binit K:ℕ} {lanes:List (ℕ×ℕ)} {A:List ℕ}
  (f:d6 M target ngoal m60 guard binit K lanes=true)
  (hL:∀ p ∈ lanes,U p.1 A (p.2 - 1))
  (e:(u0 m60 guard binit K [] M (k5 M target lanes A)).all
   (fun s=>!j2 M target ngoal m60 guard K true s.ls s.pz s.ws)=true) :
  U M A K :=
 S6 (c8 f hL e)
theorem v9 {M target ngoal m60 guard binit K:ℕ} {lanes:List (ℕ×ℕ)}
  (f:d6 M target ngoal m60 guard binit K lanes=true)
  (hL:∀ p ∈ lanes,c9 p.1 (p.2 - 1))
  (e:(u0 m60 guard binit K [] M (k5 M target lanes a3)).all
   (fun s=>!j2 M target ngoal m60 guard K true s.ls s.pz s.ws)=true) :
  c9 M K :=
 Ci (e1 f (fun p hp=>Rg (hL p hp)) e)
theorem Bn {M target ngoal m60 guard binit K:ℕ} {lanes:List (ℕ×ℕ)} {A:List ℕ} {e:List J}
  (hI:e=k5 M target lanes A)
  (h:d6 M target ngoal m60 guard binit K lanes=true)
  (hL:∀ p ∈ lanes,U p.1 A (p.2 - 1))
  (f:([⟨0,sub binit (f1 e),e⟩]:List h7).all
   (fun s=>!j2 M target ngoal m60 guard K true s.ls s.pz s.ws)=true) :
  Z M A K A:=by
 subst hI;exact F9 h hL f
noncomputable abbrev B3 (cell target ngoal m60 guard k:ℕ) (s:h7):Bool :=
 !j2 cell target ngoal m60 guard k true s.ls s.pz s.ws
noncomputable abbrev W4 (cell target ngoal m60 guard k:ℕ) (q:Bool×h7):Bool :=
 !j2 cell target ngoal m60 guard k q.1 q.2.ls q.2.pz q.2.ws
noncomputable abbrev a8 (M T NG M60 GD BI K:ℕ) (req:List ℕ) (L:List (ℕ×ℕ)) (A:List ℕ):Bool :=
 (u0 M60 GD BI K req M (k5 M T L A)).all (B3 M T NG M60 GD K)
theorem Sw {K m60 ngoal:ℕ} {n:List ℕ}
  (v:d6 b8 f8 ngoal m60 0 0 K []=true)
  (q:a3.all (fun x=>(land x b8==x)&&(x != 0)&&(x != b8))=true)
  (u:(u0 m60 0 0 K [] b8 (k5 b8 f8 [] a3)).all
   (fun s=>n.any (fun m=>s.ws.map J.tt==B m))=true)
  (t:∀ m ∈ n,Z b8 (B m) K (B m)) :
  c9 b8 K:=by
 have hchkA:=U4 (A:=a3) v;have hchk0:=hchkA;unfold w3 at hchkA;simp only [and_eq_true,Bool.not_eq_true',Nat.beq_eq,Nat.ble_eq,h9,q2,
  decide_eq_true_eq,List.all_eq_true,or_eq_true,List.contains_iff_mem] at hchkA
 obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨_,_⟩,_⟩,_⟩,_⟩,hm60⟩,hguard⟩,hbinit⟩,hK15⟩,_⟩,
  hnd_inpw⟩,hwf_inpw⟩,_⟩,_⟩:=hchkA
 let pairs:=r0 b8 f8 (List.range i1)
 have j:∀ w ∈ k5 b8 f8 [] a3,d9 b8 pairs [] w :=
  fun w hw=>N1 (hwf_inpw w hw)
 apply Ci;apply S6;apply Ct hchk0 a6;intro l hl zs hz hp;obtain ⟨f,k⟩:=List.mem_filter.mp hl;have p:l.Sublist (k5 b8 f8 [] a3):=List.mem_sublists.mp f;obtain ⟨o,r⟩:=and_eq_true _ _ ▸ k;have i:(⟨0,0 - f1 l,l⟩:h7) ∈
   u0 m60 0 0 K [] b8 (k5 b8 f8 [] a3):=by
  unfold u0;have h1:=Bk (lanes:=[]) hK15 (fun _ h=>by cases h)
   (k5 b8 f8 [] a3) [] l p
   (by simpa using hnd_inpw) (by simpa using j)
   (by simpa using o) (by simpa [hm60,f0,j6] using r)
  rw [hm60];simpa [f1,c7,f0,j6] using h1
 have h:=List.all_eq_true.mp u ⟨0,0 - f1 l,l⟩ i;obtain ⟨m,hm,he⟩:=List.any_eq_true.mp h;have e:=beq_iff_eq.mp he;rw [e] at hp;exact Qs q (t m hm) zs hz hp

abbrev jwc:Nat:=51266908207
abbrev jwd:Nat:=51266911168
abbrev jwe:Nat:=0x20820820
abbrev jwf:Nat:=49392315264
abbrev jwg:Nat:=32715696000
abbrev jwh:Nat:=68719472703
abbrev jwi:Nat:=65431392060
abbrev jwj:Nat:=67612438462
abbrev jwk:Nat:=0x7ffffffff
abbrev jwl:Nat:=31146235712
abbrev jwm:Nat:=50164067246
abbrev jwn:Nat:=50163878784
abbrev jwo:Nat:=50164067200
abbrev jwp:Nat:=16357848000
abbrev jwq:Nat:=0x820820820820
abbrev jwr:Nat:=60129775104
abbrev jws:Nat:=63250345600
abbrev jwt:Nat:=67612438400
abbrev jwu:Nat:=33806219200
abbrev jwv:Nat:=45097328640
abbrev jww:Nat:=45801971712
abbrev jwx:Nat:=47983017984
abbrev jwy:Nat:=44034330624
abbrev jwz:Nat:=15267324800
abbrev jwA:Nat:=47244823296
abbrev jwB:Nat:=771943296
abbrev jwC:Nat:=51254590400
abbrev jwD:Nat:=255652800
abbrev jwE:Nat:=50176125824
abbrev jwF:Nat:=49085340480
abbrev jwG:Nat:=7635468736
abbrev jwH:Nat:=33294251968
abbrev jwI:Nat:=52626197568
abbrev jwJ:Nat:=63250108032
abbrev jwK:Nat:=32723560320
abbrev jwL:Nat:=67628691328
abbrev jwM:Nat:=62174764608
abbrev jwN:Nat:=66537905984
abbrev jwO:Nat:=64340868800
abbrev jwP:Nat:=1005567680
abbrev jwQ:Nat:=59992968640
abbrev jwR:Nat:=33814218688
abbrev jwS:Nat:=47983020844
abbrev jwT:Nat:=67612184510
abbrev jwU:Nat:=49073544045
abbrev jwV:Nat:=62174764665
abbrev jwW:Nat:=704815104
abbrev jwX:Nat:=738377728
abbrev jwY:Nat:=41439725952
abbrev jwZ:Nat:=51254397888
abbrev jxa:Nat:=0x20820820820
abbrev jxb:Nat:=41439881600
abbrev jxc:Nat:=0x7fffffffffffffff
abbrev jxd:Nat:=0x7ffffffffffffffffffffff
abbrev jxe:Nat:=255591360
abbrev jxf:Nat:=11983680
abbrev jxg:Nat:=801045440
abbrev jxh:Nat:=48318569280
abbrev jxi:Nat:=47256357632
abbrev jxj:Nat:=42540468672
abbrev jxk:Nat:=42540628416
abbrev jxl:Nat:=50466061248
abbrev jxm:Nat:=49404373888
abbrev jxn:Nat:=48330365760
abbrev jxo:Nat:=30064887552
abbrev jxp:Nat:=27917395584
abbrev jxq:Nat:=28998219456
abbrev jxr:Nat:=60144455168
abbrev jxs:Nat:=64424759040
abbrev jxt:Nat:=66572251008
abbrev jxu:Nat:=56922213696
abbrev jxv:Nat:=67662512064
abbrev jxw:Nat:=28353603200
abbrev jxx:Nat:=63265549952
abbrev jxy:Nat:=0xffffffffffffffffffffffff
abbrev jxz:Nat:=0x7ffffffffffffffffffffffff
abbrev jxA:Nat:=53448278016
abbrev jxB:Nat:=65514495808
abbrev jxC:Nat:=64356335296
abbrev jxD:Nat:=59993193920
abbrev jxE:Nat:=68719476672
abbrev jxF:Nat:=67612434494
abbrev jxG:Nat:=68702961600
abbrev jxH:Nat:=63250108090
abbrev jxI:Nat:=51254590447
abbrev jxJ:Nat:=50176125870
abbrev jxK:Nat:=971480697
abbrev jxL:Nat:=47994555180
abbrev jxM:Nat:=65447120700
abbrev jxN:Nat:=66521915261
abbrev jxO:Nat:=55630052595
abbrev jxP:Nat:=46903769835
abbrev jxQ:Nat:=33814343711
abbrev jxR:Nat:=51266718656
abbrev jxS:Nat:=43620925440
abbrev jxT:Nat:=45108338688
abbrev jxU:Nat:=45812981760
abbrev jxV:Nat:=221564928
abbrev jxW:Nat:=47982840576
abbrev jxX:Nat:=45801802368
abbrev jxY:Nat:=42530245056
abbrev jxZ:Nat:=15032443776
abbrev jya:Nat:=50164064256
abbrev jyb:Nat:=45801974400
abbrev jyc:Nat:=251720640
abbrev jyd:Nat:=0xfffffffffffffff
abbrev jye:Nat:=788724672
abbrev jyf:Nat:=50175937408
abbrev jyg:Nat:=13962105664
abbrev jyh:Nat:=50478382016
abbrev jyi:Nat:=0x820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820
abbrev jyj:Nat:=22554084672
abbrev jyk:Nat:=26850201600
abbrev jyl:Nat:=26850100800
abbrev jym:Nat:=31138633536
abbrev jyn:Nat:=61203521088
abbrev jyo:Nat:=52626398272
abbrev jyp:Nat:=61218463296
abbrev jyq:Nat:=64440487680
abbrev jyr:Nat:=61069295616
abbrev jys:Nat:=30534649600
abbrev jyt:Nat:=61083975680
abbrev jyu:Nat:=55630052544
abbrev jyv:Nat:=25088062912
abbrev jyw:Nat:=50164064302
abbrev jyx:Nat:=51254587439
abbrev jyy:Nat:=50176122926
abbrev jyz:Nat:=33294250015
abbrev jyA:Nat:=32723558430
abbrev jyB:Nat:=67628687422
abbrev jyC:Nat:=62174761017
abbrev jyD:Nat:=66537902141
abbrev jyE:Nat:=64356331579
abbrev jyF:Nat:=33814216735
abbrev jyG:Nat:=33806217247
abbrev jyH:Nat:=68702957631
abbrev jyI:Nat:=65431388220
abbrev jyJ:Nat:=68702961663
abbrev jyK:Nat:=67628691390
abbrev jyL:Nat:=61069299200
abbrev jyM:Nat:=766958445
abbrev jyN:Nat:=66537906045
abbrev jyO:Nat:=55629843699
abbrev jyP:Nat:=46903593707
abbrev jyQ:Nat:=63265312442
abbrev jyR:Nat:=64356335355
abbrev jyS:Nat:=33814345695
abbrev jyT:Nat:=68719218624
abbrev jyU:Nat:=0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff
abbrev jyV:Nat:=42960322560
abbrev jyW:Nat:=50176122880
abbrev jyX:Nat:=0x7fffffffffffff
abbrev jyY:Nat:=42540625920
abbrev jyZ:Nat:=16357847040
abbrev jza:Nat:=47982837760
abbrev jzb:Nat:=47244820480
abbrev jzc:Nat:=11814088704
abbrev jzd:Nat:=51266908160
abbrev jze:Nat:=40802191744
abbrev jzf:Nat:=39258685440
abbrev jzg:Nat:=15267267456
abbrev jzh:Nat:=49073359680
abbrev jzi:Nat:=46892321472
abbrev jzj:Nat:=41875933632
abbrev jzk:Nat:=16357786560
abbrev jzl:Nat:=49392126848
abbrev jzm:Nat:=40802347392
abbrev jzn:Nat:=16106189760
abbrev jzo:Nat:=0x820820820
abbrev jzp:Nat:=15036113792
abbrev jzq:Nat:=15270994816
abbrev jzr:Nat:=45812812416
abbrev jzs:Nat:=13962052416
abbrev jzt:Nat:=38177343680
abbrev jzu:Nat:=16361718720
abbrev jzv:Nat:=46892497600
abbrev jzw:Nat:=22554170688
abbrev jzx:Nat:=26843648000
abbrev jzy:Nat:=25776193536
abbrev jzz:Nat:=30064885760
abbrev jzA:Nat:=20406076608
abbrev jzB:Nat:=61218229824
abbrev jzC:Nat:=56922430784
abbrev jzD:Nat:=61069069824
abbrev jzE:Nat:=26172555264
abbrev jzF:Nat:=30534647808
abbrev jzG:Nat:=61083749888
abbrev jzH:Nat:=63265312384
abbrev jzI:Nat:=53448478720
abbrev jzJ:Nat:=22906404864
abbrev jzK:Nat:=27263078400
abbrev jzL:Nat:=62159818752
abbrev jzM:Nat:=66537902080
abbrev jzN:Nat:=62174531136
abbrev jzO:Nat:=0xffffffffffffffffffffffffffffffffffff
abbrev jzP:Nat:=59992965120
abbrev jzQ:Nat:=25087968704
abbrev jzR:Nat:=52626194481
abbrev jzS:Nat:=67662508095
abbrev jzT:Nat:=0x1801c12022432842c5
abbrev jzU:Nat:=59993190455
abbrev jzV:Nat:=42949675560
abbrev jzW:Nat:=45801802410
abbrev jzX:Nat:=15267267470
abbrev jzY:Nat:=65431388160
abbrev jzZ:Nat:=65431142460
abbrev jAa:Nat:=65431146240
abbrev jAb:Nat:=54056224540
abbrev jAc:Nat:=26850203225
abbrev jAd:Nat:=47994555136
abbrev jAe:Nat:=61083979264
abbrev jAf:Nat:=65447120640
abbrev jAg:Nat:=65447116860
abbrev jAh:Nat:=68719214655
abbrev jAi:Nat:=33814345664
abbrev jAj:Nat:=54056486684
abbrev jAk:Nat:=0xfffffffffffffffffffff
abbrev jAl:Nat:=0x3472872073c930944b40b38b
abbrev jAm:Nat:=0x3ffffffffffff
abbrev jAn:Nat:=0xffffffffffffff
abbrev jAo:Nat:=0xffffffffffffffff
abbrev jAp:Nat:=0x1fffffffffffffffffffffffffffffffffffffffffffffffffffffff
abbrev jAq:Nat:=0xffffffffffffffffffffffffffffffff
abbrev jAr:Nat:=0x3fffffffffffffffffffffffffffffffffffff
abbrev jAs:Nat:=0x1ffffffffffffffffffffffffffffffffffffffffffffffffffff
abbrev jAt:Nat:=0x1800401c00802000c02401002c5285
abbrev jAu:Nat:=0x1800401c00802000c0240100280140
abbrev jAv:Nat:=0x1c10812010c12411012811412c1181
abbrev jAw:Nat:=0xfffffffffffffffffffffffffffffffffff
abbrev jAx:Nat:=0xfffffffffffffffffffffffffffffffffffffff
abbrev jAy:Nat:=0x7fffffffffffffffffffffffffffffffff
structure ZZ where
  m : Nat
  t : Nat
  n : Nat
  p : Nat
  g : Nat
  b : Nat
  k : Nat
abbrev zc (c:ZZ) (l:List (Nat×Nat)) := d6 c.m c.t c.n c.p c.g c.b c.k l
noncomputable abbrev zt (c:ZZ) (k:Nat) := W4 c.m c.t c.n c.p c.g k
abbrev zk (c:ZZ) (k:Nat) (x:List (Bool×h7)) := x.flatMap (q9 c.m c.p c.g k)
abbrev zr (c:ZZ) (l:List (Nat×Nat)) (a:List Nat) := u0 c.p c.g c.b c.k [] c.m (k5 c.m c.t l a)
abbrev zs (c:ZZ) (l:List (Nat×Nat)) (a:List Nat) : List h7 :=
  let w := k5 c.m c.t l a
  [⟨0,c.b - f1 w,w⟩]
abbrev zm (x:List h7) := x.map (fun s=>(true,s))
theorem zo (c:ZZ) {x:List h7} (h:(zm x).all (zt c c.k)=true) :
    x.all (B3 c.m c.t c.n c.p c.g c.k)=true := by
  simpa only [zm, List.all_map, Function.comp_def] using h
theorem ze (c:ZZ) (k:Nat) (x:List (Bool×h7))
    (h:x.all (fun s=>!r9 c.t s.2.ws)=true)
    (h':(zk c (k+2) x).all (zt c (k+2))=true) :
    x.all (zt c (k+3))=true := Bq c.m c.t c.n c.p c.g k x h h'
theorem zw {m u v:Nat} (h:u≤v) (p:U m a3 v) : U m a3 u :=
  fun q=>p (M8 q h (Nat.le_refl 1))
theorem zb : a3.all (fun x=>(Nat.land x b8==x)&&(x != 0)&&(x != b8))=true := by decide +kernel
theorem zd : a3.Nodup := by decide +kernel
def jcg:ZZ:=⟨jwv,8590073856,36507254784,0x1ff,0x0,0x0,3⟩
abbrev jfe:List (Nat×Nat):=[]
theorem joa:zc jcg jfe=true:=by decide +kernel
abbrev joc:=zm (zr jcg jfe a3)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem job:joc.all (zt jcg 3)=true:=by decide +kernel
theorem jas:U jwv a3 3:=e1 (A:=a3) (lanes:=jfe) joa a6 (zo jcg job)
def jcD:ZZ:=⟨jwW,671227904,33587200,0xff,0x0,0x0,3⟩
abbrev jfG:List (Nat×Nat):=[]
theorem joU:zc jcD jfG=true:=by decide +kernel
abbrev joW:=zm (zr jcD jfG a3)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem joV:joW.all (zt jcD 3)=true:=by decide +kernel
theorem jam:U jwW a3 3:=e1 (A:=a3) (lanes:=jfG) joU a6 (zo jcD joV)
theorem jcM:U jxS a3 3:=Y (xs:=X 0x38d40d48d4cd50d54d58d5cd60d68d78d80d88d8cd3cd64d70d7cd84d6cd74d44d) (by decide +kernel) jam
def jcU:ZZ:=⟨jww,9261162496,36540809216,0xfffff,0x20820,0x21861,5⟩
abbrev jga:List (Nat×Nat):=[(jwv,4),(jwW,4),(jxS,4)]
theorem jpC:zc jcU jga=true:=by decide +kernel
abbrev jpE:=zm (zr jcU jga a3)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem jpD:jpE.all (zt jcU 5)=true:=by decide +kernel
theorem jaj:U jww a3 5:=e1 (A:=a3) (lanes:=jga) jpC (F jas (F jam (F jcM a6))) (zo jcU jpD)
def jdd:ZZ:=⟨jxT,8601083904,36507254784,0x3ffff,0x20,0x20,4⟩
abbrev jgm:List (Nat×Nat):=[(jwv,4)]
theorem jpV:zc jdd jgm=true:=by decide +kernel
abbrev jpX:=zm (zr jdd jgm a3)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem jpW:jpX.all (zt jdd 4)=true:=by decide +kernel
theorem jal:U jxT a3 4:=e1 (A:=a3) (lanes:=jgm) jpV (F jas a6) (zo jdd jpW)
theorem jgt:U jyV a3 3:=Y (xs:=X 0x38d40d48d4cd50d54d74d7cd84d6cd70d78d80d88d8cd3cd64d60d5cd44d) (by decide +kernel) jam
theorem jiZ:U 10740080640 a3 3:=Y (xs:=X 0x64f60f5cf58f54f74f7cf4914d171b79b81b85b) (by decide +kernel) jam
def jdw:ZZ:=⟨jxU,9272172544,36540809216,0xffffffff,jwe,0x228a2860,6⟩
abbrev jgN:List (Nat×Nat):=[(jww,6),(jxT,5),(jwW,4),(jyV,4),(10740080640,4)]
theorem jqC:zc jdw jgN=true:=by decide +kernel
abbrev jqE:=zm (zr jdw jgN a3)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem jqD:jqE.all (zt jdw 6)=true:=by decide +kernel
theorem jah:U jxU a3 6:=e1 (A:=a3) (lanes:=jgN) jqC (F jaj (F jal (F jam (F jgt (F jiZ a6))))) (zo jdw jqD)
theorem jjd:U 15270993920 a3 6:=Y (xs:=X 0x44e40e5d45947d98da89a81a75a71a85b) (by decide +kernel) jah
def jdN:ZZ:=⟨jyW,13568204800,36607918080,jyX,0x820,0x820,7⟩
abbrev jhg:List (Nat×Nat):=[(jxU,7),(15270993920,7)]
theorem jrj:zc jdN jhg=true:=by decide +kernel
abbrev jrl:=zm (zr jdN jhg a3)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem jrk:jrl.all (zt jdN 7)=true:=by decide +kernel
theorem jbn:U jyW a3 7:=e1 (A:=a3) (lanes:=jhg) jrj (F jah (F jjd a6)) (zo jdN jrk)
theorem jjj:U 38177484800 a3 6:=Y (xs:=X 0x54c50c48c3cc38c4cd5d16d869885e81e) (by decide +kernel) jah
def jea:ZZ:=⟨3272355840,1091055616,2181300224,0x7fff,0x0,0x0,4⟩
abbrev jhB:List (Nat×Nat):=[]
theorem jrX:zc jea jhB=true:=by decide +kernel
abbrev jrZ:=zm (zr jea jhB a3)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem jrY:jrZ.all (zt jea 4)=true:=by decide +kernel
theorem jhA:U 3272355840 a3 4:=e1 (A:=a3) (lanes:=jhB) jrX a6 (zo jea jrY)
theorem jjn:U 7635496960 a3 6:=Y (xs:=X 0x54c48c3cc4cd5ce58e50e44e40e8587986d87d98da89a81a75a71a) (by decide +kernel) jah
theorem jhS:U jyY a3 7:=Y (xs:=X 0x54c48c3cc4cd50e5d16d885e) (by decide +kernel) jbn
theorem jjr:U 46903590912 a3 6:=Y (xs:=X 0x38d40d50d60d44d58d68d70d78d48f8536d78d9) (by decide +kernel) jah
theorem jtv:U 11995754496 a3 4:=Y (xs:=X 0x54c60c4cc50c58c64c7cc8cc88c80c78c5cc68c6cc34c84c44c40c38c) (by decide +kernel) jal
theorem jiF:U 46892494848 a3 6:=Y (xs:=X 0x54c58c60c5cc68c70c78c4cc48c40c38c84d6d18d9) (by decide +kernel) jah
theorem jiG:U 16361717760 a3 6:=Y (xs:=X 0x38d40d50d6cd4cd84d5cd68d64d7cd8cd88d80d74d78d44d58d60d48f) (by decide +kernel) jah
theorem jfB:U jyZ a3 6:=Y (xs:=X 0x54c58c60c4cc48c40c84d44d38d6cd6976577d78d7897817757797) (by decide +kernel) jah
theorem jfC:U jza a3 3:=Y (xs:=X 0x38d40d4cd58d68d3cd48d54d60d78d84d74d5115d17118116d17d98998d9) (by decide +kernel) jam
theorem jfD:U jzb a3 3:=Y (xs:=X 0x38d44d6997197d98998d979b85b81d) (by decide +kernel) jam
theorem jbC:U jwX a3 3:=Y (xs:=X 0x38d699) (by decide +kernel) jam
def jcB:ZZ:=⟨jwx,13556137984,34426880000,0x3ffff,0x820820,0x861861,5⟩
abbrev jfE:List (Nat×Nat):=[(jza,4),(jzb,4),(jwX,4),(jxS,4)]
theorem joR:zc jcB jfE=true:=by decide +kernel
abbrev joT:=zm (zr jcB jfE a3)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem joS:joT.all (zt jcB 5)=true:=by decide +kernel
theorem jat:U jwx a3 5:=e1 (A:=a3) (lanes:=jfE) joR (F jfC (F jfD (F jbC (F jcM a6)))) (zo jcB joS)
theorem jba:U jwy a3 5:=Y (xs:=X 0x38c34c6925d27527126525925124d26d561581e7de) (by decide +kernel) jat
theorem jcC:U jxV a3 5:=Y (xs:=X 0x38c44c40c34c6928d28927d26525526d28527926128127125924d27545d4) (by decide +kernel) jat
theorem jfF:U jzc a3 5:=Y (xs:=X 0x38c44d40d6925d25127537136535936d561581e8df89f) (by decide +kernel) jat
def jcF:ZZ:=⟨jzd,14658727936,36608180224,jAk,0x820820820820820,0x8e38e38a28a2861,9⟩
abbrev jfH:List (Nat×Nat):=[(jyW,8),(jyY,8),(46903590912,7),(46892494848,7),(16361717760,7),(jyZ,7),(jwx,6),(jwy,6),(jxV,6),(jzc,6)]
theorem joX:zc jcF jfH=true:=by decide +kernel
abbrev joZ:=zm (zr jcF jfH a3)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem joY:joZ.all (zt jcF 9)=true:=by decide +kernel
theorem jcE:U jzd a3 9:=e1 (A:=a3) (lanes:=jfH) joX (F jbn (F jhS (F jjr (F jiF (F jiG (F jfB (F jat (F jba (F jcC (F jfF a6)))))))))) (zo jcF joY)
theorem jcG:U jxW a3 5:=Y (xs:=X 0x7c88088486c87484484083882c83482886496898c93c9309) (by decide +kernel) jaj
theorem jiH:U 704645760 a3 3:=Y (xs:=X jAl) (by decide +kernel) jam
theorem jcH:U jxX a3 5:=Y (xs:=X jAl) (by decide +kernel) jaj
theorem jfI:U jze a3 3:=Y (xs:=X 0x3472872073c730724744b40b38b860) (by decide +kernel) jas
def jcI:ZZ:=⟨jzf,4831838208,34426847232,0xf,0x0,0x0,2⟩
abbrev jfJ:List (Nat×Nat):=[]
theorem jpa:zc jcI jfJ=true:=by decide +kernel
abbrev jpc:=zm (zr jcI jfJ a3)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem jpb:jpc.all (zt jcI 2)=true:=by decide +kernel
theorem jiI:U jzf a3 2:=e1 (A:=a3) (lanes:=jfJ) jpa a6 (zo jcI jpb)
def jcJ:ZZ:=⟨jwY,4831840384,36607885568,0xfffff,0x820,0x8a1,5⟩
abbrev jfK:List (Nat×Nat):=[(jze,4),(jzf,3)]
theorem jpd:zc jcJ jfK=true:=by decide +kernel
abbrev jpf:=zm (zr jcJ jfK a3)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem jpe:jpf.all (zt jcJ 5)=true:=by decide +kernel
theorem jaL:U jwY a3 5:=e1 (A:=a3) (lanes:=jfK) jpd (F jfI (F jiI a6)) (zo jcJ jpe)
theorem jfL:U jzg a3 5:=Y (xs:=X 0x8077477076c76886487c88c88888482c8288248) (by decide +kernel) jaL
def jcK:ZZ:=⟨jwn,13555992704,36607886080,0xfffffffff,jwe,0x23861861,7⟩
abbrev jfM:List (Nat×Nat):=[(jxW,6),(jxX,6),(jwY,6),(jzg,6),(jza,4)]
theorem jpg:zc jcK jfM=true:=by decide +kernel
abbrev jpi:=zm (zr jcK jfM a3)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem jph:jpi.all (zt jcK 7)=true:=by decide +kernel
theorem jaQ:U jwn a3 7:=e1 (A:=a3) (lanes:=jfM) jpg (F jcG (F jcH (F jaL (F jfL (F jfC a6))))) (zo jcK jph)
theorem jiJ:U 40349204480 a3 3:=Y (xs:=X 0x38d40d4cd58d68d3cd48d54d60d44d50d5cd70d80d6cd7cd84d88d8cd64d78d74d) (by decide +kernel) jam
theorem jpj:U 40349206848 a3 4:=Y (xs:=X 0x4c65065866466c67067464464063862c63462862067c67865466065c66868c63c63062461c6860) (by decide +kernel) jal
theorem jfN:U jzh a3 6:=Y (xs:=X 0x4c64864063062067c68068466c67464463862861c66497097895495896095c96898c93c92c9349) (by decide +kernel) jah
theorem jiK:U 11995710144 a3 4:=Y (xs:=X 0x5466064c65065866467c68c68868067865c66866c63462861c68464464063862c62063c9309) (by decide +kernel) jal
theorem jfO:U jzi a3 6:=Y (xs:=X 0x5465866065c66867067864c64864063062068473472473c72c76c74473872878d9) (by decide +kernel) jah
theorem jfP:U jzj a3 4:=Y (xs:=X 0x3062064864063862861c66066867068064c64463c62c67863462466d97598598998d97d9) (by decide +kernel) jhA
def jcL:ZZ:=⟨jxY,5922359488,36607885568,jwk,0x820820,0x8a1860,6⟩
abbrev jfQ:List (Nat×Nat):=[(jwY,6),(jzj,5),(40349206848,5),(40349204480,4)]
theorem jpk:zc jcL jfQ=true:=by decide +kernel
abbrev jpm:=zm (zr jcL jfQ a3)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem jpl:jpm.all (zt jcL 6)=true:=by decide +kernel
theorem jak:U jxY a3 6:=e1 (A:=a3) (lanes:=jfQ) jpk (F jaL (F jfP (F jpj (F jiJ a6)))) (zo jcL jpl)
theorem jfR:U jzk a3 6:=Y (xs:=X 0x7868077c88c98898492c928969975b71b) (by decide +kernel) jak
def jcN:ZZ:=⟨jwZ,14646511808,36607886080,0x3fffffffffffff,jxa,0x248e1861860,8⟩
abbrev jfS:List (Nat×Nat):=[(jwn,8),(jzh,7),(jzi,7),(jxY,7),(jzk,7),(jzj,5),(40349204480,4)]
theorem jpn:zc jcN jfS=true:=by decide +kernel
abbrev jpp:=zm (zr jcN jfS a3)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem jpo:jpp.all (zt jcN 8)=true:=by decide +kernel
theorem jbD:U jwZ a3 8:=e1 (A:=a3) (lanes:=jfS) jpn (F jaQ (F jfN (F jfO (F jak (F jfR (F jfP (F jiJ a6))))))) (zo jcN jpo)
theorem jcO:U jxZ a3 5:=Y (xs:=X 0x3474472c72076475874c73877477076875c75074072877c93c98c98898096c9609549489309) (by decide +kernel) jaj
theorem jiL:U 10905231360 a3 3:=Y (xs:=X 0x84d44d48d4cd50d54d58d5cd60d64d7cd8cd88d80d78d74d70d6cd) (by decide +kernel) jas
def jcP:ZZ:=⟨10905232000,8724160640,2181071360,0xffff,0x20,0x20,4⟩
abbrev jfT:List (Nat×Nat):=[(10905231360,4)]
theorem jpq:zc jcP jfT=true:=by decide +kernel
abbrev jps:=zm (zr jcP jfT a3)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem jpr:jps.all (zt jcP 4)=true:=by decide +kernel
theorem jiM:U 10905232000 a3 4:=e1 (A:=a3) (lanes:=jfT) jpq (F jiL a6) (zo jcP jpr)
theorem jbb:U jwz a3 7:=Y (xs:=X 0x6487c930b34b74e60e58e50e48e40e8cf88f78f70f5cf54f4cf44f81b) (by decide +kernel) jaQ
def jcQ:ZZ:=⟨jya,13556146176,36607918080,jwk,0x820,0x820,6⟩
abbrev jfU:List (Nat×Nat):=[(jwx,6),(jww,6)]
theorem jpt:zc jcQ jfU=true:=by decide +kernel
abbrev jpv:=zm (zr jcQ jfU a3)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem jpu:jpv.all (zt jcQ 6)=true:=by decide +kernel
theorem jaq:U jya a3 6:=e1 (A:=a3) (lanes:=jfU) jpt (F jat (F jaj a6)) (zo jcQ jpu)
theorem jbc:U jwA a3 5:=Y (xs:=X 0x6485884c83887487086885c85084082c83482887c98096c96095494893098cf) (by decide +kernel) jaj
theorem jfV:U jzl a3 4:=Y (xs:=X 0x6486887087888888c83c83883082887c934b75b81b) (by decide +kernel) jiM
theorem jfW:U jzm a3 4:=Y (xs:=X 0x3474c73875474873072473c828844b5cb58b50b40b860) (by decide +kernel) jal
def jcR:ZZ:=⟨jwf,12885059712,36507255552,jwk,jwe,0x22861820,6⟩
abbrev jfX:List (Nat×Nat):=[(jwA,6),(jxZ,6),(jzl,5),(jzm,5),(jwv,4)]
theorem jpw:zc jcR jfX=true:=by decide +kernel
abbrev jpy:=zm (zr jcR jfX a3)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem jpx:jpy.all (zt jcR 6)=true:=by decide +kernel
theorem jaz:U jwf a3 6:=e1 (A:=a3) (lanes:=jfX) jpw (F jbc (F jcO (F jfV (F jfW (F jas a6))))) (zo jcR jpx)
theorem jbd:U jwB a3 6:=Y (xs:=X 0x2466867c65c64c63c62066468c688684670654644674778758748738760b50b40b34b81b) (by decide +kernel) jak
theorem jfY:U 704817792 a3 4:=Y (xs:=X 0x3474475c75875074072c74c73872872077c97096896493c98c988980974954948930985b79b) (by decide +kernel) jal
theorem jcS:U jyb a3 6:=Y (xs:=X 0x2883084084c85485c86487c934b48e50e58e60e68e6ce80e78e74e8cf) (by decide +kernel) jaz
theorem jbE:U jxb a3 6:=Y (xs:=X 0x2462863063466065865064864063c63867867066c65c65464c64467478c87da) (by decide +kernel) jak
def jcT:ZZ:=⟨jwo,13556148352,36607918848,jxc,jxa,0x21861861820,8⟩
abbrev jfZ:List (Nat×Nat):=[(jwn,8),(jwz,8),(jya,7),(jwf,7),(jwB,7),(jyb,7),(jxb,7)]
theorem jpz:zc jcT jfZ=true:=by decide +kernel
abbrev jpB:=zm (zr jcT jfZ a3)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem jpA:jpB.all (zt jcT 8)=true:=by decide +kernel
theorem jaR:U jwo a3 8:=e1 (A:=a3) (lanes:=jfZ) jpz (F jaQ (F jbb (F jaq (F jaz (F jbd (F jcS (F jbE a6))))))) (zo jcT jpA)
theorem jiN:U 11811205824 a3 4:=Y (xs:=X 0x4c63862467c63c68c68868067865464863065c65865064062861c63464462c6206) (by decide +kernel) jal
theorem jgb:U jzn a3 6:=Y (xs:=X 0x4c62c61c63464462467c63c68c68868066c66866065063065c648628664858840874e78e54e) (by decide +kernel) jah
theorem jcV:U jyc a3 6:=Y (xs:=X 0x6067865864863861c67465464463462c62862466867c65c64c63c62066468c688684670650640630681b) (by decide +kernel) jak
def jcW:ZZ:=⟨jwp,14109667520,2248180480,jyd,jwq,0x8e38e1861860,8⟩
abbrev jgc:List (Nat×Nat):=[(jwz,8),(jyZ,7),(jzk,7),(jzn,7),(jyc,7),(11995754496,5),(11995710144,5),(11811205824,5)]
theorem jpF:zc jcW jgc=true:=by decide +kernel
abbrev jpH:=zm (zr jcW jgc a3)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem jpG:jpH.all (zt jcW 8)=true:=by decide +kernel
theorem jaS:U jwp a3 8:=e1 (A:=a3) (lanes:=jgc) jpF (F jbb (F jfB (F jfR (F jgb (F jcV (F jtv (F jiK (F jiN a6)))))))) (zo jcW jpG)
def jcX:ZZ:=⟨jwC,14646671552,36607918848,jxd,0x20820,0x20820,9⟩
abbrev jgd:List (Nat×Nat):=[(jwZ,9),(jwo,9),(jwp,9)]
theorem jpI:zc jcX jgd=true:=by decide +kernel
abbrev jpK:=zm (zr jcX jgd a3)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem jpJ:jpK.all (zt jcX 9)=true:=by decide +kernel
theorem jaM:U jwC a3 9:=e1 (A:=a3) (lanes:=jgd) jpI (F jbD (F jaR (F jaS a6))) (zo jcX jpJ)
theorem jge:U 187433664 a3 5:=Y (xs:=X 0x3862c62064474073472873c93096925526d28527926128127125924d27525d25128d98997d9) (by decide +kernel) jat
theorem jiO:U jxe a3 6:=Y (xs:=X 0x6c68066068467065063462466867c65c64c64464063062066468c68867865864863c62c61c6746546386286) (by decide +kernel) jaq
theorem jcY:U 3461952 a3 5:=Y (xs:=X 0x3462467c66865066c65468467866064863c68c68868067065863867465c64062861c66484c83084482c8) (by decide +kernel) jaj
theorem jgf:U 3994560 a3 6:=Y (xs:=X 0x3465c62c61c64c65468467866063064462467c66864062066463867465862868cf88f80f70f50f6cf48f) (by decide +kernel) jah
theorem jgg:U 238609280 a3 6:=Y (xs:=X 0x2467c65c64864063867465467865864463c68c68868467065066064c664830b34b81b) (by decide +kernel) jak
theorem jgh:U 221565760 a3 6:=Y (xs:=X 0x3462467c65c64863c68c68867865864062861c66484c83084482c874e54e84e70e50e6ce80e60e) (by decide +kernel) jaq
theorem jiP:U 119304640 a3 6:=Y (xs:=X 0x6c64863c62467475873874c74472c72076478c78878077075073475c740728754c8587987da) (by decide +kernel) jah
theorem jgi:U 187478016 a3 5:=Y (xs:=X 0x38c44d40d6925526d28527926128127125924d27525d25128d98997d9) (by decide +kernel) jat
def jcZ:ZZ:=⟨jwD,154693824,100958976,jyd,0x20820820820820,0x228a2861861861,8⟩
abbrev jgj:List (Nat×Nat):=[(jxe,7),(jyc,7),(3994560,7),(238609280,7),(221565760,7),(119304640,7),(jxV,6),(187478016,6),(187433664,6)]
theorem jpL:zc jcZ jgj=true:=by decide +kernel
abbrev jpN:=zm (zr jcZ jgj a3)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem jpM:jpN.all (zt jcZ 8)=true:=by decide +kernel
theorem jaA:U jwD a3 8:=e1 (A:=a3) (lanes:=jgj) jpL (F jiO (F jcV (F jgf (F jgg (F jgh (F jiP (F jcC (F jgi (F jge a6))))))))) (zo jcZ jpM)
def jda:ZZ:=⟨755161920,688019520,67142400,0xffffffff,0x20,0x20,4⟩
abbrev jgk:List (Nat×Nat):=[(jwX,4)]
theorem jpP:zc jda jgk=true:=by decide +kernel
abbrev jpR:=zm (zr jda jgk a3)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem jpQ:jpR.all (zt jda 4)=true:=by decide +kernel
theorem jpO:U 755161920 a3 4:=e1 (A:=a3) (lanes:=jgk) jpP (F jbC a6) (zo jda jpQ)
def jdc:ZZ:=⟨jye,688027840,100696832,jAm,jzo,0x8a38e2820,7⟩
abbrev jgl:List (Nat×Nat):=[(jwB,7),(jyc,7),(704817792,5),(jwX,4),(704645760,4),(755161920,5)]
theorem jpS:zc jdc jgl=true:=by decide +kernel
abbrev jpU:=zm (zr jdc jgl a3)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem jpT:jpU.all (zt jdc 7)=true:=by decide +kernel
theorem jdb:U jye a3 7:=e1 (A:=a3) (lanes:=jgl) jpS (F jbd (F jcV (F jfY (F jbC (F jiH (F jpO a6)))))) (zo jdc jpT)
def jdf:ZZ:=⟨784001920,683305088,100696832,jyX,0x820820,0x8e3820,7⟩
abbrev jgn:List (Nat×Nat):=[(jwB,7),(238609280,7),(jwX,4),(jwW,4)]
theorem jpY:zc jdf jgn=true:=by decide +kernel
abbrev jqa:=zm (zr jdf jgn a3)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem jpZ:jqa.all (zt jdf 7)=true:=by decide +kernel
theorem jde:U 784001920 a3 7:=e1 (A:=a3) (lanes:=jgn) jpY (F jbd (F jgg (F jbC (F jam a6)))) (zo jdf jpZ)
theorem jgo:U 766774080 a3 6:=Y (xs:=X 0x3462466465068467866064463862861c67c86888c88888087085884883c82c84c84083086d57555d5) (by decide +kernel) jah
theorem jbF:U jxf a3 6:=Y (xs:=X 0x3462066463867465862c64c62861c67c968940944c5cc54c84c78c60c8cf88f80f70f50f6cf48f) (by decide +kernel) jah
theorem jiQ:U 664537536 a3 6:=Y (xs:=X 0x4463862861c67464c66c65068467866063462468c88888087085884883c82c85c85484083087da) (by decide +kernel) jah
def jdg:ZZ:=⟨jxg,700086464,100958976,jAk,jxa,0x238a28a1860,9⟩
abbrev jgp:List (Nat×Nat):=[(jwD,9),(jye,8),(784001920,8),(766774080,7),(jxf,7),(664537536,7),(187478016,6)]
theorem jqb:zc jdg jgp=true:=by decide +kernel
abbrev jqd:=zm (zr jdg jgp a3)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem jqc:jqd.all (zt jdg 9)=true:=by decide +kernel
theorem jbe:U jxg a3 9:=e1 (A:=a3) (lanes:=jgp) jqb (F jaA (F jdb (F jde (F jgo (F jbF (F jiQ (F jgi a6))))))) (zo jdg jqc)
theorem jiR:U 15270937472 a3 6:=Y (xs:=X 0x2462066866467c68c68868462c63063463863c64064464864c67867065c65468077476c7614594) (by decide +kernel) jak
theorem jgq:U jzp a3 6:=Y (xs:=X 0x8473476c76074873072477c73c76475075c74072878c88888084482c874e70e68e58e553) (by decide +kernel) jah
theorem jgr:U jzq a3 8:=Y (xs:=X 0x2863063867465864864464063c68c68867065467865c64c66487c934b61481b) (by decide +kernel) jbD
theorem jiS:U 10740040320 a3 3:=Y (xs:=X 0x3472c72476476075c75875477477c73c73873072872074914d171b79b81b85b) (by decide +kernel) jam
theorem jgs:U jzr a3 6:=Y (xs:=X jAl) (by decide +kernel) jah
theorem jiT:U 41449687424 a3 6:=Y (xs:=X 0x2462863063463863c64064464864c66065865465067867066c65c67478c87da) (by decide +kernel) jak
theorem jiU:U 40812153216 a3 4:=Y (xs:=X 0x3472872073c730724744b40b38b554860) (by decide +kernel) jal
theorem jdh:U jyf a3 8:=Y (xs:=X 0x2862c63464465467868868c63c64c66487c940c50c60c70c74c38c48c58c5cc81b) (by decide +kernel) jaS
theorem jbf:U jwE a3 9:=Y (xs:=X 0x2864064c66487c934b48c50c60c58c54c78c70c5cc74e8cf81b) (by decide +kernel) jaM
theorem jbG:U jxh a3 6:=Y (xs:=X 0x4c62c63462066465864062467c68066c66866065063065c64862861c674e78e54e8cf) (by decide +kernel) jah
theorem jbH:U jxi a3 6:=Y (xs:=X 0x8c83c86485085c85484c83887487086885884082c88483482887c98094496c9609489309) (by decide +kernel) jah
theorem jgu:U jzs a3 4:=Y (xs:=X 0x8465c65865063462861c67c87885484484083882c88c98898094c94893c9309) (by decide +kernel) jal
theorem jdi:U jyg a3 6:=Y (xs:=X 0x8464c63066c66064863c66465064462c62068c68868065c64062861c67c978954934974e70e68e58e) (by decide +kernel) jah
theorem jbg:U jwF a3 9:=Y (xs:=X 0x3462066464062467c67065862c64c62861c644c5cc54c84c78c74e50e6ce80e60e8cf48f) (by decide +kernel) jcE
theorem jiV:U 42540466176 a3 6:=Y (xs:=X 0x40d50d38d48d3cd4cd5515915d16d885e) (by decide +kernel) jaq
theorem jiW:U 37590141120 a3 4:=Y (xs:=X 0x5465064863c63062461c64c63462862065cb44b40b38b85e81e) (by decide +kernel) jal
theorem jgv:U jzt a3 6:=Y (xs:=X 0x5465064863c63062461c64c63462862065cb44b40b38b6d869885e81e) (by decide +kernel) jah
theorem jgw:U jwG a3 6:=Y (xs:=X 0x4464863c63062467476073472878c88887883882c86d35935138537135d35537da) (by decide +kernel) jaq
theorem jbI:U jxj a3 8:=Y (xs:=X 0x4c66482892c93494497493895897c940c70c84c88c8cc3cc5cc61479581b) (by decide +kernel) jaA
theorem jiX:U 42530404800 a3 7:=Y (xs:=X 0x4c65867865467068468868c63c63065c67c624664834b74e61481b) (by decide +kernel) jde
theorem jbJ:U jxk a3 9:=Y (xs:=X 0x4c66482894097098498898c93c95897c934b5cc74e61479581b) (by decide +kernel) jbe
theorem jgx:U jzu a3 8:=Y (xs:=X 0x6066c768864940c70c80c38c58c78c44d74d84d5cf7cf553) (by decide +kernel) jaA
def jdj:ZZ:=⟨jxl,13958805696,36507255552,jAm,0x820,0x820,7⟩
abbrev jgy:List (Nat×Nat):=[(jwf,7),(jxh,7)]
theorem jqe:zc jdj jgy=true:=by decide +kernel
abbrev jqg:=zm (zr jdj jgy a3)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem jqf:jqg.all (zt jdj 7)=true:=by decide +kernel
theorem jbh:U jxl a3 7:=e1 (A:=a3) (lanes:=jgy) jqe (F jaz (F jbG a6)) (zo jdj jqf)
def jdk:ZZ:=⟨jxm,12897118336,36507255552,jyX,jwe,0x228a0820,7⟩
abbrev jgz:List (Nat×Nat):=[(jwf,7),(jxi,7),(jzp,7),(jxT,5),(40812153216,5)]
theorem jqh:zc jdk jgz=true:=by decide +kernel
abbrev jqj:=zm (zr jdk jgz a3)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem jqi:jqj.all (zt jdk 7)=true:=by decide +kernel
theorem jbi:U jxm a3 7:=e1 (A:=a3) (lanes:=jgz) jqh (F jaz (F jbH (F jgq (F jal (F jiU a6))))) (zo jdk jqi)
def jdm:ZZ:=⟨jxn,13970331712,34360034048,jyX,0x820,0x820,7⟩
abbrev jgA:List (Nat×Nat):=[(jxh,7),(jxf,7)]
theorem jqk:zc jdm jgA=true:=by decide +kernel
abbrev jqm:=zm (zr jdm jgA a3)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem jql:jqm.all (zt jdm 7)=true:=by decide +kernel
theorem jdl:U jxn a3 7:=e1 (A:=a3) (lanes:=jgA) jqk (F jbG (F jbF a6)) (zo jdm jql)
def jdn:ZZ:=⟨jyh,13970864320,36507517696,jAk,0x20820,0x20820,8⟩
abbrev jgB:List (Nat×Nat):=[(jxl,8),(jxm,8),(jxn,8)]
theorem jqn:zc jdn jgB=true:=by decide +kernel
abbrev jqp:=zm (zr jdn jgB a3)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem jqo:jqp.all (zt jdn 8)=true:=by decide +kernel
theorem jbj:U jyh a3 8:=e1 (A:=a3) (lanes:=jgB) jqn (F jbh (F jbi (F jdl a6))) (zo jdn jqo)
theorem jiY:U 45812984448 a3 7:=Y (xs:=X 0x2864865866066462064065467867066c68067463865065c63064c67c934b8cf) (by decide +kernel) jbh
theorem jgC:U jzv a3 7:=Y (xs:=X 0x4c65866867067463863065c66c68067865466462067c934b8cf614) (by decide +kernel) jbi
theorem jqq:U 46903769792 a3 8:=Y (xs:=X 0x4c62884086085086487c934b5cc58e68e6ce80e74e8cf795) (by decide +kernel) jbj
def jan:ZZ:=⟨jwd,14658730176,36608180992,0xffffffffffffffffffffffffffffffffff,jyi,0x9a59659659659659659659649249249249249249249249249249249249249249249249249249248e38e38e38e38e38a28e38a28a28a28a2861861861,11⟩
abbrev jgD:List (Nat×Nat):=[(jxg,10),(jxk,10),(jwF,10),(jwE,10),(jwC,10),(jzd,10),(jwD,9),(jwp,9),(jzu,9),(jxj,9),(jwo,9),(jyf,9),(jzq,9),(jwZ,9),(jwz,8),(jwn,8),(46903769792,9),(jyh,9),(784001920,8),(42530404800,8),(jyY,8),(jzv,8),(jxn,8),(jxm,8),(jyW,8),(jye,8),(45812984448,8),(jxl,8),(3994560,7),(jxf,7),(119304640,7),(221565760,7),(238609280,7),(jyc,7),(jxe,7),(664537536,7),(766774080,7),(jwB,7),(jwG,7),(7635496960,7),(jyg,7),(jzp,7),(15270937472,7),(15270993920,7),(jzn,7),(jzk,7),(jyZ,7),(16361717760,7),(jzt,7),(38177484800,7),(jxb,7),(41449687424,7),(jxY,7),(42540466176,7),(jyb,7),(jzr,7),(jxU,7),(jzi,7),(46892494848,7),(46903590912,7),(jxi,7),(jxh,7),(jzh,7),(jwf,7),(jya,7),(3461952,6),(187433664,6),(187478016,6),(jxV,6),(jzc,6),(jxZ,6),(jzg,6),(jwY,6),(jwy,6),(jxX,6),(jww,6),(jwA,6),(jxW,6),(jwx,6),(704817792,5)]
theorem jqr:zc jan jgD=true:=by decide +kernel
abbrev jav:=zm (zr jan jgD a3)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem jjI:(jav.take 5).all (zt jan 11)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem jka:((jav.drop 5).take 4).all (zt jan 11)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem jku:((jav.drop 9).take 2).all (zt jan 11)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem jkN:((jav.drop 11).take 1).all (zt jan 11)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem jlh:((jav.drop 12).take 5).all (zt jan 11)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem jlA:((jav.drop 17).take 8).all (zt jan 11)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem jlS:((jav.drop 25).take 4).all (zt jan 11)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem jmk:((jav.drop 29).take 3).all (zt jan 11)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem jmE:((jav.drop 32).take 3).all (zt jan 11)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem jmW:(jav.drop 35).all (zt jan 11)=true:=by decide +kernel
set_option maxRecDepth 100000 in
theorem jqs:jav.all (zt jan 11)=true:=Bh jjI (m9 jka (m9 jku (m9 jkN (m9 jlh (m9 jlA (m9 jlS (m9 jmk (m9 jmE jmW))))))))
theorem jau:U jwd a3 11:=e1 (A:=a3) (lanes:=jgD) jqr (F jbe (F jbJ (F jbg (F jbf (F jaM (F jcE (F jaA (F jaS (F jgx (F jbI (F jaR (F jdh (F jgr (F jbD (F jbb (F jaQ (F jqq (F jbj (F jde (F jiX (F jhS (F jgC (F jdl (F jbi (F jbn (F jdb (F jiY (F jbh (F jgf (F jbF (F jiP (F jgh (F jgg (F jcV (F jiO (F jiQ (F jgo (F jbd (F jgw (F jjn (F jdi (F jgq (F jiR (F jjd (F jgb (F jfR (F jfB (F jiG (F jgv (F jjj (F jbE (F jiT (F jak (F jiV (F jcS (F jgs (F jah (F jfO (F jiF (F jjr (F jbH (F jbG (F jfN (F jaz (F jaq (F jcY (F jge (F jgi (F jcC (F jfF (F jcO (F jfL (F jaL (F jba (F jcH (F jaj (F jbc (F jcG (F jat (F jfY a6)))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))) (zo jan jqs)
theorem jdo:U jyj a3 5:=Y (xs:=X 0x3462867c67864464063862c62066465868468067467066865c65066c66065464c64863c63062461c68e2) (by decide +kernel) jaj
theorem jgE:U 5592384 a3 4:=Y (xs:=X 0x8467866c66064863c62868c68868067466865864462c62067c67066465063462461c654c38c4cc5d0) (by decide +kernel) jal
theorem jgF:U jzw a3 6:=Y (xs:=X 0x8468067467066865863462461c68c88886485084482c87ca78a6ca60a48a3ca54c38c5cc40c4cc) (by decide +kernel) jah
theorem jgG:U jzx a3 3:=Y (xs:=X 0x44c40c34c6997197d98596d9799759819899) (by decide +kernel) jam
theorem jgH:U jzy a3 3:=Y (xs:=X 0x38d40d64f60f5cf58f44f48f4cf50f54f74f7cf84f6cf70f78f80f88f) (by decide +kernel) jam
theorem jdp:U jyk a3 5:=Y (xs:=X 0x38c34c4506925d25124d26d561575671665681e7de8e2) (by decide +kernel) jat
theorem jdq:U jyl a3 5:=Y (xs:=X 0x3462867c67864464063862c62061c66495898497497096895c95094c94893c93096d56158e2) (by decide +kernel) jaj
theorem jdr:U 6657600 a3 5:=Y (xs:=X 0x3462467c66865063862866464c63064462c62061c68cf88f80f70f58f6cf54f84f78f60f48f7505d0) (by decide +kernel) jaj
def jds:ZZ:=⟨jxo,12884983808,17179903744,0xfffff,0x0,0x0,4⟩
abbrev jgI:List (Nat×Nat):=[]
theorem jqt:zc jds jgI=true:=by decide +kernel
abbrev jqv:=zm (zr jds jgI a3)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem jqu:jqv.all (zt jds 4)=true:=by decide +kernel
theorem jbK:U jxo a3 4:=e1 (A:=a3) (lanes:=jgI) jqt a6 (zo jds jqu)
def jdu:ZZ:=⟨jym,13958729792,17179903744,jwk,0x20,0x20,5⟩
abbrev jgJ:List (Nat×Nat):=[(jxo,5)]
theorem jqw:zc jdu jgJ=true:=by decide +kernel
abbrev jqy:=zm (zr jdu jgJ a3)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem jqx:jqy.all (zt jdu 5)=true:=by decide +kernel
theorem jdt:U jym a3 5:=e1 (A:=a3) (lanes:=jgJ) jqw (F jbK a6) (zo jdu jqx)
theorem jgK:U jzz a3 3:=Y (xs:=X 0x38d44d40d6997197d989979b85b81d) (by decide +kernel) jam
def jdv:ZZ:=⟨jwl,13966069824,17180165888,jyd,0x820820820820820820820,0x9249238e38a28a28a2861,8⟩
abbrev jgL:List (Nat×Nat):=[(jzw,7),(jyg,7),(jyk,6),(jyl,6),(6657600,6),(jyj,6),(3461952,6),(jym,6),(jxo,5),(5592384,5),(jzs,5),(jzz,4),(jzx,4),(jzy,4)]
theorem jqz:zc jdv jgL=true:=by decide +kernel
abbrev jqB:=zm (zr jdv jgL a3)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem jqA:jqB.all (zt jdv 8)=true:=by decide +kernel
theorem jaN:U jwl a3 8:=e1 (A:=a3) (lanes:=jgL) jqz (F jgF (F jdi (F jdp (F jdq (F jdr (F jdo (F jcY (F jdt (F jbK (F jgE (F jgu (F jgK (F jgG (F jgH a6)))))))))))))) (zo jdv jqA)
theorem jgM:U jzA a3 5:=Y (xs:=X 0x6c66065464c64464063862c62067477076875c75074873c730724764a58a34a85e81e8df89f) (by decide +kernel) jaj
theorem jbL:U jxp a3 5:=Y (xs:=X 0x2487c864a58a4ca40a74a70a6ca60a54a48a3ca8ca88a68a5ca50a44a38a34a2ca860) (by decide +kernel) jaL
theorem jja:U 28991141568 a3 6:=Y (xs:=X 0x6065064061c67467066c65c64c63c620624668658648638630664a54a44a34a2ca8df89f860) (by decide +kernel) jak
theorem jjb:U 27924211328 a3 6:=Y (xs:=X 0x2467c62062866465064463c68c68866865467867065c64864067466c65866064c630b34b860) (by decide +kernel) jak
theorem jjc:U 20406153216 a3 4:=Y (xs:=X 0x54c50c48c3cc38c4cd5d059045085e81e8e2) (by decide +kernel) jal
theorem jbM:U jxq a3 8:=Y (xs:=X 0x28840e5947188188986987987598596d97d9) (by decide +kernel) jaA
def jdx:ZZ:=⟨jwH,13966602432,19327649536,jxd,0x820,0x820,9⟩
abbrev jgO:List (Nat×Nat):=[(jwl,9),(jxq,9)]
theorem jqF:zc jdx jgO=true:=by decide +kernel
abbrev jqH:=zm (zr jdx jgO a3)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem jqG:jqH.all (zt jdx 9)=true:=by decide +kernel
theorem jaE:U jwH a3 9:=e1 (A:=a3) (lanes:=jgO) jqF (F jaN (F jbM a6)) (zo jdx jqG)
theorem jbk:U jwI a3 5:=Y (xs:=X 0x6c66065465064c64863c63062462061c664a58a34a74b70b68b5cb44b40b38b85e89e7de) (by decide +kernel) jaj
theorem jgP:U jzB a3 6:=Y (xs:=X 0x6c65c64464063062061c668958934964a54a38a74b70b60b50b4cb48b3cb85e81e89e7de) (by decide +kernel) jaq
theorem jaT:U jwr a3 5:=Y (xs:=X 0x2477c78478078876875c75074472c72886485884c84087487086c86085484883c88c8) (by decide +kernel) jaL
theorem jdy:U jyn a3 6:=Y (xs:=X 0x6065064061c62466865864863863463062886485484482c87487086c85c84c83c885f81f89f) (by decide +kernel) jak
theorem jbN:U jxr a3 6:=Y (xs:=X 0x2467c68468068866865467867065c62876475074874077476c75876074c74472c73083483883c88c8) (by decide +kernel) jak
theorem jdz:U jyo a3 6:=Y (xs:=X 0x6c66064863c62c67467066865863462462061c664a50a38a54c40c4cc5d185e89e7de) (by decide +kernel) jah
theorem jdA:U jyp a3 8:=Y (xs:=X 0x2872072c740d38d44d5935135d37188188d86587588586d87d8898698798) (by decide +kernel) jaA
def jdB:ZZ:=⟨jxs,12885116928,51539642112,0xfffffffff,0x820,0x820,6⟩
abbrev jgQ:List (Nat×Nat):=[(jwr,6),(jwA,6)]
theorem jqI:zc jdB jgQ=true:=by decide +kernel
abbrev jqK:=zm (zr jdB jgQ a3)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem jqJ:jqK.all (zt jdB 6)=true:=by decide +kernel
theorem jbO:U jxs a3 6:=e1 (A:=a3) (lanes:=jgQ) jqI (F jaT (F jbc a6)) (zo jdB jqJ)
def jdD:ZZ:=⟨jxt,12885125248,53687125760,jAn,0x820,0x820,7⟩
abbrev jgR:List (Nat×Nat):=[(jxs,7),(jwf,7)]
theorem jqL:zc jdD jgR=true:=by decide +kernel
abbrev jqN:=zm (zr jdD jgR a3)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem jqM:jqN.all (zt jdD 7)=true:=by decide +kernel
theorem jdC:U jxt a3 7:=e1 (A:=a3) (lanes:=jgR) jqL (F jbO (F jaz a6)) (zo jdD jqM)
def jdF:ZZ:=⟨jyq,12900845568,51539642112,jyd,0x820,0x820,7⟩
abbrev jgS:List (Nat×Nat):=[(jxr,7),(jxi,7)]
theorem jqO:zc jdF jgS=true:=by decide +kernel
abbrev jqQ:=zm (zr jdF jgS a3)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem jqP:jqQ.all (zt jdF 7)=true:=by decide +kernel
theorem jdE:U jyq a3 7:=e1 (A:=a3) (lanes:=jgS) jqO (F jbN (F jbH a6)) (zo jdF jqP)
def jdG:ZZ:=⟨66588503936,12901378176,53687125760,jxd,0x20820,0x20820,8⟩
abbrev jgT:List (Nat×Nat):=[(jxt,8),(jyq,8),(jxm,8)]
theorem jqS:zc jdG jgT=true:=by decide +kernel
abbrev jqU:=zm (zr jdG jgT a3)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem jqT:jqU.all (zt jdG 8)=true:=by decide +kernel
theorem jqR:U 66588503936 a3 8:=e1 (A:=a3) (lanes:=jgT) jqS (F jdC (F jdE (F jbi a6))) (zo jdG jqT)
theorem jgU:U jzC a3 7:=Y (xs:=X 0x6c65863462066864863c62461c664a40a4ca74b70b60b30b54b50e5d185e89e7de) (by decide +kernel) jbn
theorem jje:U jxu a3 6:=Y (xs:=X 0x6c65c64464063062066865863462461c664a54a4ca48a3ca2ca74a70a60a50a38a85e89e7de) (by decide +kernel) jaq
def jbl:ZZ:=⟨jxv,13975124160,53687387904,jAq,0x20820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820,0x269a69a69a69a69659659659659659649249249249249249249238e38e38e38e38e38e38e38e38a28a28a2861861860,10⟩
abbrev jgV:List (Nat×Nat):=[(jwH,10),(jxq,9),(jwl,9),(jyp,9),(jyh,9),(66588503936,9),(jxn,8),(jxm,8),(jzC,8),(jyq,8),(jxl,8),(jxt,8),(3994560,7),(jxf,7),(jyg,7),(jzp,7),(jzn,7),(jzw,7),(27924211328,7),(28991141568,7),(jxi,7),(jxh,7),(jwf,7),(jyo,7),(jxu,7),(jxr,7),(jyn,7),(jzB,7),(jxs,7),(3461952,6),(6657600,6),(jzc,6),(jxZ,6),(jzA,6),(jyj,6),(jyl,6),(jyk,6),(jxp,6),(jwy,6),(jwA,6),(jwI,6),(jwr,6),(jym,6),(5592384,5),(11811205824,5),(jzs,5),(20406153216,5),(jxo,5),(37590141120,5),(jzm,5),(40812153216,5),(jxT,5),(jzj,5),(jzl,5),(10740040320,4),(10740080640,4),(jzy,4),(jzx,4),(jzz,4),(jze,4),(jyV,4),(jwv,4),(jzb,4)]
theorem jqV:zc jbl jgV=true:=by decide +kernel
abbrev jgW:=zm (zr jbl jgV a3)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem jnn:(jgW.take 4).all (zt jbl 10)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem jnG:(jgW.drop 4).all (zt jbl 10)=true:=by decide +kernel
set_option maxRecDepth 100000 in
theorem jqW:jgW.all (zt jbl 10)=true:=Bh jnn jnG
theorem jbP:U jxv a3 10:=e1 (A:=a3) (lanes:=jgV) jqV (F jaE (F jbM (F jaN (F jdA (F jbj (F jqR (F jdl (F jbi (F jgU (F jdE (F jbh (F jdC (F jgf (F jbF (F jdi (F jgq (F jgb (F jgF (F jjb (F jja (F jbH (F jbG (F jaz (F jdz (F jje (F jbN (F jdy (F jgP (F jbO (F jcY (F jdr (F jfF (F jcO (F jgM (F jdo (F jdq (F jdp (F jbL (F jba (F jbc (F jbk (F jaT (F jdt (F jgE (F jiN (F jgu (F jjc (F jbK (F jiW (F jfW (F jiU (F jal (F jfP (F jfV (F jiS (F jiZ (F jgH (F jgG (F jgK (F jfI (F jgt (F jas (F jfD a6))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))) (zo jbl jqW)
theorem jgX:U jzD a3 4:=Y (xs:=X 0x2c84084c858864870888944e50e5ce68e74e48f54f60f6cf80f8cf) (by decide +kernel) jbK
def jdH:ZZ:=⟨jwJ,9261025408,53989082624,jwk,0x820,0x860,6⟩
abbrev jgY:List (Nat×Nat):=[(jxX,6),(jzD,5)]
theorem jqX:zc jdH jgY=true:=by decide +kernel
abbrev jqZ:=zm (zr jdH jgY a3)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem jqY:jqZ.all (zt jdH 6)=true:=by decide +kernel
theorem jaF:U jwJ a3 6:=e1 (A:=a3) (lanes:=jgY) jqX (F jcH (F jgX a6)) (zo jdH jqY)
theorem jgZ:U 436315776 a3 5:=Y (xs:=X 0x2487c86c88087086885884c84087485c85084483883482c82886488cf88f84f78f60f54f48f) (by decide +kernel) jaL
theorem jha:U 973319808 a3 6:=Y (xs:=X 0x2466865464467477875874873873472c76075074072886488c88888487087c85c84c83c881b) (by decide +kernel) jak
theorem jhb:U jzE a3 3:=Y (xs:=X 0x38d40d84d44d48d4cd50d54d58d5cd60d64d68d6cd7dc79c75c8e2) (by decide +kernel) jas
theorem jjf:U 10905191040 a3 3:=Y (xs:=X 0x8474474874c75075475875c76076477c78c78878077877477076c73472c72473c7387307287207) (by decide +kernel) jas
def jdI:ZZ:=⟨jxw,8724226176,19629377024,jwk,0x820820,0x8a2820,6⟩
abbrev jhc:List (Nat×Nat):=[(jxp,6),(436315776,6),(jzE,4),(10905191040,4)]
theorem jra:zc jdI jhc=true:=by decide +kernel
abbrev jrc:=zm (zr jdI jhc a3)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem jrb:jrc.all (zt jdI 6)=true:=by decide +kernel
theorem jbQ:U jxw a3 6:=e1 (A:=a3) (lanes:=jhc) jra (F jbL (F jgZ (F jhb (F jjf a6)))) (zo jdI jrb)
theorem jdJ:U jyr a3 5:=Y (xs:=X 0x38d40d69971981f89f) (by decide +kernel) jaj
def jdK:ZZ:=⟨jws,9261230208,53989115392,jAo,jwq,0x8a28a2861861,8⟩
abbrev jhd:List (Nat×Nat):=[(jwJ,7),(973319808,7),(jyb,7),(jxw,7),(jyr,6),(jwr,6),(jww,6),(jxp,6)]
theorem jrd:zc jdK jhd=true:=by decide +kernel
abbrev jrf:=zm (zr jdK jhd a3)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem jre:jrf.all (zt jdK 8)=true:=by decide +kernel
theorem jbm:U jws a3 8:=e1 (A:=a3) (lanes:=jhd) jrd (F jaF (F jha (F jcS (F jbQ (F jdJ (F jaT (F jaj (F jbL a6)))))))) (zo jdK jre)
theorem jhe:U jzF a3 5:=Y (xs:=X 0x38d6cd8504506997dc81c75c8e2) (by decide +kernel) jaj
theorem jdL:U jys a3 6:=Y (xs:=X 0x2077077c77876876475c75474c74473c72472878878c78077476075875074874078472c73073473876c7) (by decide +kernel) jaF
def jdM:ZZ:=⟨jwg,13019209856,19696486144,jxc,jzo,0x8a28a1860,8⟩
abbrev jhf:List (Nat×Nat):=[(jwz,8),(jys,7),(jxw,7),(jzF,6),(jxp,6),(436315776,6)]
theorem jrg:zc jdM jhf=true:=by decide +kernel
abbrev jri:=zm (zr jdM jhf a3)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem jrh:jri.all (zt jdM 8)=true:=by decide +kernel
theorem jaO:U jwg a3 8:=e1 (A:=a3) (lanes:=jhf) jrg (F jbb (F jdL (F jbQ (F jhe (F jbL (F jgZ a6)))))) (zo jdM jrh)
def jdO:ZZ:=⟨jwt,13556213888,54056224512,0xfffffffffffffffffffffffff,0x20820,0x20820,9⟩
abbrev jhh:List (Nat×Nat):=[(jws,9),(jwo,9),(jwg,9)]
theorem jrm:zc jdO jhh=true:=by decide +kernel
abbrev jro:=zm (zr jdO jhh a3)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem jrn:jro.all (zt jdO 9)=true:=by decide +kernel
theorem jaU:U jwt a3 9:=e1 (A:=a3) (lanes:=jhh) jrm (F jbm (F jaR (F jaO a6))) (zo jdO jrn)
theorem jhi:U jzG a3 5:=Y (xs:=X 0x1c62c64065467867463864c66066867062063464865c630644658688950f64f6cf80f8cf) (by decide +kernel) jdt
def jdP:ZZ:=⟨jzH,9276229760,53989082624,jxc,0x820820,0x8e1820,7⟩
abbrev jhj:List (Nat×Nat):=[(jwJ,7),(jzr,7),(jzG,6),(10740040320,4)]
theorem jrp:zc jdP jhj=true:=by decide +kernel
abbrev jrr:=zm (zr jdP jhj a3)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem jrq:jrr.all (zt jdP 7)=true:=by decide +kernel
theorem jjg:U jzH a3 7:=e1 (A:=a3) (lanes:=jhj) jrp (F jaF (F jgs (F jhi (F jiS a6)))) (zo jdP jrq)
theorem jrs:U 443131520 a3 6:=Y (xs:=X 0x2467c65c64864067465467865866064c628864830b34b8cf88f84f70f68f50f44f81b) (by decide +kernel) jak
theorem jrt:U 988524160 a3 7:=Y (xs:=X 0x28840e59471a) (by decide +kernel) jde
theorem jdQ:U jyt a3 6:=Y (xs:=X 0x38d40d51359369971981f89f) (by decide +kernel) jah
def jdS:ZZ:=⟨jxx,9276434560,53989115392,jxy,jwq,0x8a28a28a1860,9⟩
abbrev jhk:List (Nat×Nat):=[(jws,9),(jzH,8),(988524160,8),(jyt,7),(jxr,7),(jxU,7),(jzr,7),(27924211328,7)]
theorem jru:zc jdS jhk=true:=by decide +kernel
abbrev jrw:=zm (zr jdS jhk a3)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem jrv:jrw.all (zt jdS 9)=true:=by decide +kernel
theorem jdR:U jxx a3 9:=e1 (A:=a3) (lanes:=jhk) jru (F jbm (F jjg (F jrt (F jdQ (F jbN (F jah (F jgs (F jjb a6)))))))) (zo jdS jrv)
theorem jrx:U 32220243840 a3 7:=Y (xs:=X 0x2c744d5d38df) (by decide +kernel) jdE
theorem jjh:U 30541987840 a3 6:=Y (xs:=X 0x38d44d40d5135d35936998d989985b7dc81c75c) (by decide +kernel) jah
def jdT:ZZ:=⟨jwK,13027074176,19696486144,jxz,jzo,0x8a28a1820,9⟩
abbrev jhl:List (Nat×Nat):=[(jzq,9),(jwg,9),(32220243840,8),(30541987840,7),(443131520,7),(15270937472,7)]
theorem jry:zc jdT jhl=true:=by decide +kernel
abbrev jrA:=zm (zr jdT jhl a3)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem jrz:jrA.all (zt jdT 9)=true:=by decide +kernel
theorem jbo:U jwK a3 9:=e1 (A:=a3) (lanes:=jhl) jry (F jgr (F jaO (F jrx (F jjh (F jrs (F jiR a6)))))) (zo jdT jrz)
def jdU:ZZ:=⟨jwL,13572466816,54056224512,jAr,0x820820,0x820820,10⟩
abbrev jhm:List (Nat×Nat):=[(jwt,10),(jxx,10),(jwE,10),(jwK,10)]
theorem jrB:zc jdU jhm=true:=by decide +kernel
abbrev jrD:=zm (zr jdU jhm a3)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem jrC:jrD.all (zt jdU 10)=true:=by decide +kernel
theorem jbp:U jwL a3 10:=e1 (A:=a3) (lanes:=jhm) jrB (F jaU (F jdR (F jbf (F jbo a6)))) (zo jdU jrC)
theorem jbR:U jxA a3 5:=Y (xs:=X 0x38d40d4cd54d5cd44d50d58d48f6d871865885e89e7de) (by decide +kernel) jaj
theorem jhn:U jzI a3 6:=Y (xs:=X 0x54c58c34c40f4cf48f5d16d871865885e89e7de) (by decide +kernel) jah
theorem jho:U jzJ a3 5:=Y (xs:=X 0x38d40d4cd54d58d84d80d74d70d7cd78d44d50d6cd68d64d60d48f8e2) (by decide +kernel) jaj
theorem jji:U 57811619840 a3 7:=Y (xs:=X 0x54c58c34c50e40f4cf48f5d16d871865885e89e7de) (by decide +kernel) jbn
theorem jhp:U jzK a3 4:=Y (xs:=X 0x54c60c4cc50c58c64c6cc34c8504506977177d77978e2) (by decide +kernel) jal
theorem jhq:U jzL a3 6:=Y (xs:=X 0x54c58c60c5cc68c78c4cc48c40c84c34c6d17198d981f89f) (by decide +kernel) jah
theorem jhr:U jzM a3 9:=Y (xs:=X 0x40d59371989f) (by decide +kernel) jcE
theorem jbS:U jxB a3 9:=Y (xs:=X 0x2c744d5d38df) (by decide +kernel) jaE
theorem jhs:U jzN a3 8:=Y (xs:=X 0x5862c84086085086c88088c83c85c83083484486487088894ce68e74e795) (by decide +kernel) jaN
theorem jbq:U jwM a3 9:=Y (xs:=X 0x5862c74074483485c83084c86486c88088c83c87c8748388608508688708889795) (by decide +kernel) jaE
def jdV:ZZ:=⟨jwN,14662457408,51875448576,jzO,0x820820,0x820820,10⟩
abbrev jht:List (Nat×Nat):=[(jzM,10),(jxB,10),(jwM,10),(jwF,10)]
theorem jrE:zc jdV jht=true:=by decide +kernel
abbrev jrG:=zm (zr jdV jht a3)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem jrF:jrG.all (zt jdV 10)=true:=by decide +kernel
theorem jbr:U jwN a3 10:=e1 (A:=a3) (lanes:=jht) jrE (F jhr (F jbS (F jbq (F jbg a6)))) (zo jdV jrF)
def jdW:ZZ:=⟨64340627136,10351544512,53989082624,jAn,0x820,0x820,7⟩
abbrev jhu:List (Nat×Nat):=[(jwJ,7),(jzi,7)]
theorem jrH:zc jdW jhu=true:=by decide +kernel
abbrev jrJ:=zm (zr jdW jhu a3)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem jrI:jrJ.all (zt jdW 7)=true:=by decide +kernel
theorem jjk:U 64340627136 a3 7:=e1 (A:=a3) (lanes:=jhu) jrH (F jaF (F jfO a6)) (zo jdW jrI)
theorem jrK:U 453097152 a3 6:=Y (xs:=X 0x6067865864863863067475474473472c72876478c78878477077c75c74c73c720724768750740781b) (by decide +kernel) jak
theorem jrL:U 990101184 a3 7:=Y (xs:=X 0x28840e71a) (by decide +kernel) jdb
def jdX:ZZ:=⟨29444126400,9814749376,19629377024,jxc,jwe,0x228a0820,7⟩
abbrev jhv:List (Nat×Nat):=[(28991141568,7),(453097152,7),(jxw,7),(jzK,5),(11995710144,5)]
theorem jrN:zc jdX jhv=true:=by decide +kernel
abbrev jrP:=zm (zr jdX jhv a3)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem jrO:jrP.all (zt jdX 7)=true:=by decide +kernel
theorem jrM:U 29444126400 a3 7:=e1 (A:=a3) (lanes:=jhv) jrN (F jja (F jrK (F jbQ (F jhp (F jiK a6))))) (zo jdX jrO)
def jdY:ZZ:=⟨jwO,10351753408,53989115392,jxy,jxa,0x228a1861860,9⟩
abbrev jhw:List (Nat×Nat):=[(jws,9),(64340627136,8),(990101184,8),(jzv,8),(29444126400,8),(jzL,7),(jyn,7)]
theorem jrQ:zc jdY jhw=true:=by decide +kernel
abbrev jrS:=zm (zr jdY jhw a3)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem jrR:jrS.all (zt jdY 9)=true:=by decide +kernel
theorem jbT:U jwO a3 9:=e1 (A:=a3) (lanes:=jhw) jrQ (F jbm (F jjk (F jrL (F jgC (F jrM (F jhq (F jdy a6))))))) (zo jdY jrR)
theorem jrT:U 323825664 a3 4:=Y (xs:=X 0x54c50c48c3cc38c4cd5d05904508587986d86587d87188d8898818758698) (by decide +kernel) jal
theorem jhx:U 460175040 a3 8:=Y (xs:=X 0x28840e59471a) (by decide +kernel) jaA
theorem jhy:U 869010624 a3 6:=Y (xs:=X 0x4463862868c68868067067c66865064063062067474c76c75878477876073472475cb54b48b3cb) (by decide +kernel) jah
theorem jbs:U jwP a3 9:=Y (xs:=X 0x28840e59471a) (by decide +kernel) jbe
def jdZ:ZZ:=⟨jxC,10366957760,53989377536,jzO,0x820820,0x820820,10⟩
abbrev jhz:List (Nat×Nat):=[(jwO,10),(jwP,10),(jxx,10),(jwM,10)]
theorem jrU:zc jdZ jhz=true:=by decide +kernel
abbrev jrW:=zm (zr jdZ jhz a3)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem jrV:jrW.all (zt jdZ 10)=true:=by decide +kernel
theorem jbU:U jxC a3 10:=e1 (A:=a3) (lanes:=jhz) jrU (F jbT (F jbs (F jdR (F jbq a6)))) (zo jdZ jrV)
theorem jjl:U 57811402752 a3 6:=Y (xs:=X 0x40d50d38d48d3cd4cd58d5515d16d871865885e89e7de) (by decide +kernel) jaq
theorem jsa:U 869007360 a3 4:=Y (xs:=X 0x38c40c50c58c78c70c7cc74c34c3cc44c54c5cc613) (by decide +kernel) jhA
theorem jsb:U 24702091264 a3 4:=Y (xs:=X 0x38c40c50c3cd44d54d58d78d4cd60d68d70d80d6d97598598997d9) (by decide +kernel) jhA
def jec:ZZ:=⟨jzP,5936513024,54056452096,jAn,jzo,0x8a2861820,7⟩
abbrev jhC:List (Nat×Nat):=[(57811402752,7),(42540466176,7),(jxA,6),(jzJ,6),(869007360,5),(24702091264,5)]
theorem jsc:zc jec jhC=true:=by decide +kernel
abbrev jse:=zm (zr jec jhC a3)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem jsd:jse.all (zt jec 7)=true:=by decide +kernel
theorem jeb:U jzP a3 7:=e1 (A:=a3) (lanes:=jhC) jsc (F jjl (F jiV (F jbR (F jho (F jsa (F jsb a6)))))) (zo jec jsd)
theorem jsf:U 24702092736 a3 6:=Y (xs:=X 0x6c65c64c64464063062066865863462467477076075073872876475474873c72c785e8df89f) (by decide +kernel) jaq
def jed:ZZ:=⟨jzQ,5391253696,19696715008,jAo,0x20820,0x21820,7⟩
abbrev jhD:List (Nat×Nat):=[(24702092736,7),(jwG,7),(jzJ,6)]
theorem jsg:zc jed jhD=true:=by decide +kernel
abbrev jsi:=zm (zr jed jhD a3)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem jsh:jsi.all (zt jed 7)=true:=by decide +kernel
theorem jjm:U jzQ a3 7:=e1 (A:=a3) (lanes:=jhD) jsg (F jsf (F jgw (F jho a6))) (zo jed jsh)
def jee:ZZ:=⟨jwQ,5936515264,54056453376,jxz,jwq,0x8e38a28a1860,9⟩
abbrev jhE:List (Nat×Nat):=[(jxj,9),(jzP,8),(jzQ,8),(869010624,7),(jxY,7),(41449687424,7),(jxA,6),(jwI,6)]
theorem jsj:zc jee jhE=true:=by decide +kernel
abbrev jsl:=zm (zr jee jhE a3)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem jsk:jsl.all (zt jee 9)=true:=by decide +kernel
theorem jaV:U jwQ a3 9:=e1 (A:=a3) (lanes:=jhE) jsj (F jbI (F jeb (F jjm (F jhy (F jak (F jiT (F jbR (F jbk a6)))))))) (zo jee jsk)
def jeg:ZZ:=⟨59993190400,5936738304,54056452096,jxd,jwe,0x238e0820,8⟩
abbrev jhF:List (Nat×Nat):=[(jzP,8),(57811619840,8),(jyY,8),(20406153216,5),(323825664,5)]
theorem jsm:zc jeg jhF=true:=by decide +kernel
abbrev jso:=zm (zr jeg jhF a3)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem jsn:jso.all (zt jeg 8)=true:=by decide +kernel
theorem jef:U 59993190400 a3 8:=e1 (A:=a3) (lanes:=jhF) jsm (F jeb (F jji (F jhS (F jjc (F jrT a6))))) (zo jeg jsn)
def jeh:ZZ:=⟨55629843648,1640499392,53989344256,jxc,0x20820,0x21820,7⟩
abbrev jhG:List (Nat×Nat):=[(869010624,7),(jzt,7),(jxA,6)]
theorem jsq:zc jeh jhG=true:=by decide +kernel
abbrev jss:=zm (zr jeh jhG a3)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem jsr:jss.all (zt jeh 7)=true:=by decide +kernel
theorem jsp:U 55629843648 a3 7:=e1 (A:=a3) (lanes:=jhG) jsq (F jhy (F jgv (F jbR a6))) (zo jeh jsr)
def jej:ZZ:=⟨jyu,1640708288,53989344256,jxd,0x820820,0x861860,8⟩
abbrev jhH:List (Nat×Nat):=[(55629843648,8),(jzI,7),(jyo,7),(38177484800,7)]
theorem jst:zc jej jhH=true:=by decide +kernel
abbrev jsv:=zm (zr jej jhH a3)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem jsu:jsv.all (zt jej 8)=true:=by decide +kernel
theorem jei:U jyu a3 8:=e1 (A:=a3) (lanes:=jhH) jst (F jsp (F jhn (F jdz (F jjj a6)))) (zo jej jsu)
def jek:ZZ:=⟨7635497408,5387088064,2248409344,jAm,0x820,0x820,7⟩
abbrev jhJ:List (Nat×Nat):=[(7635496960,7),(jwG,7)]
theorem jsw:zc jek jhJ=true:=by decide +kernel
abbrev jsy:=zm (zr jek jhJ a3)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem jsx:jsy.all (zt jek 7)=true:=by decide +kernel
theorem jhI:U 7635497408 a3 7:=e1 (A:=a3) (lanes:=jhJ) jsw (F jjn (F jgw a6)) (zo jek jsx)
theorem jsz:U 24702186944 a3 7:=Y (xs:=X 0x6c65863465c62c61c67467066063065462866464064c64462466884883c850e85e8df89f) (by decide +kernel) jbn
def jel:ZZ:=⟨jyv,5391347904,19696715008,jxy,0x20820,0x20820,8⟩
abbrev jhL:List (Nat×Nat):=[(7635497408,8),(jzQ,8),(24702186944,8)]
theorem jsA:zc jel jhL=true:=by decide +kernel
abbrev jsC:=zm (zr jel jhL a3)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem jsB:jsC.all (zt jel 8)=true:=by decide +kernel
theorem jhK:U jyv a3 8:=e1 (A:=a3) (lanes:=jhL) jsA (F jhI (F jjm (F jsz a6))) (zo jel jsB)
def jem:ZZ:=⟨jxD,5936740544,54056453376,jzO,jxa,0x238a1861820,10⟩
abbrev jhM:List (Nat×Nat):=[(jwQ,10),(jxk,10),(59993190400,9),(jyu,9),(jyv,9),(jzC,8),(jxb,7)]
theorem jsD:zc jem jhM=true:=by decide +kernel
abbrev jsF:=zm (zr jem jhM a3)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem jsE:jsF.all (zt jem 10)=true:=by decide +kernel
theorem jbV:U jxD a3 10:=e1 (A:=a3) (lanes:=jhM) jsD (F jaV (F jbJ (F jef (F jei (F jhK (F jgU (F jbE a6))))))) (zo jem jsE)
theorem jbt:U jwR a3 9:=Y (xs:=X 0x7868077c88c98492c988a5135d569975b) (by decide +kernel) jaV
def jen:ZZ:=⟨jwu,14109733056,19696486144,jxz,0x820,0x820,9⟩
abbrev jhN:List (Nat×Nat):=[(jwg,9),(jwp,9)]
theorem jsG:zc jen jhN=true:=by decide +kernel
abbrev jsI:=zm (zr jen jhN a3)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem jsH:jsI.all (zt jen 9)=true:=by decide +kernel
theorem jaW:U jwu a3 9:=e1 (A:=a3) (lanes:=jhN) jsG (F jaO (F jaS a6)) (zo jen jsH)
def jbu:ZZ:=⟨jxE,14662990016,54056486656,jAs,0x820820820820820,0x8a28a2861861860,12⟩
abbrev jhO:List (Nat×Nat):=[(jwd,12),(jxv,11),(jwL,11),(jwN,11),(jxC,11),(jxD,11),(jzM,10),(jwP,10),(jwR,10),(jwu,10)]
theorem jsJ:zc jbu jhO=true:=by decide +kernel
abbrev jhP:=zm (zr jbu jhO a3)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem jnX:(jhP.take 4).all (zt jbu 12)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem jnY:(jhP.drop 4).all (zt jbu 12)=true:=by decide +kernel
set_option maxRecDepth 100000 in
theorem jsK:jhP.all (zt jbu 12)=true:=Bh jnX jnY
theorem jbW:U jxE a3 12:=e1 (A:=a3) (lanes:=jhO) jsJ (F jau (F jbP (F jbp (F jbr (F jbU (F jbV (F jhr (F jbs (F jbt (F jaW a6)))))))))) (zo jbu jsK)
theorem jeo:U jyw a3 8:=Y (xs:=X 0x1c10c12411412c1281181081201101) (by decide +kernel) jaR
theorem jep:U jyx a3 9:=Y (xs:=X jAt) (by decide +kernel) jaM
theorem jeq:U jyy a3 9:=Y (xs:=X 0x1c10c17c12411413412c14014c118108164120110148c50c60c58c54c78c70c5cc74e8cf81b) (by decide +kernel) jaM
theorem jsL:U 46903767083 a3 8:=Y (xs:=X 0x4c01800801c10c17c12411413412c14016015016412011015cc58e68e6ce80e74e8cf795) (by decide +kernel) jbj
theorem jad:U jwc a3 11:=Y (xs:=X jAt) (by decide +kernel) jau
theorem jer:U jyz a3 9:=Y (xs:=X jAu) (by decide +kernel) jaE
theorem jhQ:U jzR a3 5:=Y (xs:=X 0x6c06005405004c04803c03002401800c00800406445843442841c47457056855c54454053852c520585e89e7de) (by decide +kernel) jaj
theorem jhR:U jzS a3 10:=Y (xs:=X jzT) (by decide +kernel) jbP
theorem jjo:U 63250104378 a3 6:=Y (xs:=X 0x1c10c12411412c1201101281181081) (by decide +kernel) jaF
theorem jbX:U jxF a3 9:=Y (xs:=X jAv) (by decide +kernel) jaU
theorem jes:U jyA a3 9:=Y (xs:=X 0x1c10c1241141202102282182) (by decide +kernel) jbo
theorem jet:U jyB a3 10:=Y (xs:=X jAv) (by decide +kernel) jbp
theorem jeu:U jyC a3 9:=Y (xs:=X 0x5801800800408832431434031c32842c44443445c43044c46446c48048c43c47c4744384604504684704204795) (by decide +kernel) jaE
theorem jev:U jyD a3 10:=Y (xs:=X 0x1800402020c22421022821422c21c2) (by decide +kernel) jbr
theorem jew:U jyE a3 10:=Y (xs:=X 0x1800401c00802431032831432c3203) (by decide +kernel) jbU
theorem jjp:U 55630049331 a3 8:=Y (xs:=X 0x1800801c10c12842042c5245) (by decide +kernel) jei
theorem jhT:U jzU a3 10:=Y (xs:=X 0x1800401c00802000c02841442c4244) (by decide +kernel) jbV
theorem jex:U jyF a3 9:=Y (xs:=X 0x7801800408001c00807c02000c08c08402c02401008802801405135d569975b) (by decide +kernel) jaV
theorem jey:U jyG a3 9:=Y (xs:=X jAu) (by decide +kernel) jaW
theorem jaG:U jwh a3 12:=Y (xs:=X jzT) (by decide +kernel) jbW
def jez:ZZ:=⟨jxG,14646737088,54056224512,jAw,0x820820,0x820820,10⟩
abbrev jhU:List (Nat×Nat):=[(jwt,10),(jwO,10),(jwC,10),(jwu,10)]
theorem jsM:zc jez jhU=true:=by decide +kernel
abbrev jsO:=zm (zr jez jhU a3)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem jsN:jsO.all (zt jez 10)=true:=by decide +kernel
theorem jbY:U jxG a3 10:=e1 (A:=a3) (lanes:=jhU) jsM (F jaU (F jbT (F jaM (F jaW a6)))) (zo jez jsN)
theorem jeA:U jyH a3 10:=Y (xs:=X jzT) (by decide +kernel) jbY
theorem jbv:U jwS a3 7:=Y (xs:=X 0x6424022027024425c23827425022c25823421c21027c36c38036033c38c34832438838437835433031834c5285) (by decide +kernel) jeb
theorem jhV:U jzV a3 3:=Y (xs:=X 0x7c37837437036c36836436035c35835435034c34834033032031831033452458c53c52c54453852851c5) (by decide +kernel) jas
theorem jhW:U jzW a3 6:=Y (xs:=X 0x1c12c14414c15415c16412011010817c32438c33c34034835035836036836c3803783743383303183345285) (by decide +kernel) jaz
theorem jhX:U jzX a3 6:=Y (xs:=X 0x6c11c18413412018818014013812c11410817016812811016432437c33c3303183) (by decide +kernel) jbQ
def jeB:ZZ:=⟨jwm,13556148386,36607918860,jxz,jxa,0x228a28a2860,9⟩
abbrev jhY:List (Nat×Nat):=[(jyw,9),(jwS,8),(jwf,7),(jwB,7),(jzW,7),(jxb,7),(jzX,7)]
theorem jsP:zc jeB jhY=true:=by decide +kernel
abbrev jsR:=zm (zr jeB jhY a3)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem jsQ:jsR.all (zt jeB 9)=true:=by decide +kernel
theorem jaX:U jwm a3 9:=e1 (A:=a3) (lanes:=jhY) jsP (F jeo (F jbv (F jaz (F jbd (F jhW (F jbE (F jhX a6))))))) (zo jeB jsQ)
theorem jjq:U 167772810 a3 3:=Y (xs:=X 0x3412418c18818017416816015c15815415014c14814013012011410c17c17016413c12c11c144138128118110108185b79b) (by decide +kernel) jas
def jeD:ZZ:=⟨jxH,9261025442,53989082648,jxc,jwe,0x238e0820,7⟩
abbrev jhZ:List (Nat×Nat):=[(jwJ,7),(63250104378,7),(jzW,7),(jzV,4),(167772810,4)]
theorem jsS:zc jeD jhZ=true:=by decide +kernel
abbrev jsU:=zm (zr jeD jhZ a3)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem jsT:jsU.all (zt jeD 7)=true:=by decide +kernel
theorem jeC:U jxH a3 7:=e1 (A:=a3) (lanes:=jhZ) jsS (F jaF (F jjo (F jhW (F jhV (F jjq a6))))) (zo jeD jsT)
def jeE:ZZ:=⟨jwT,13555992738,54056191772,jxy,0x820,0x820,8⟩
abbrev jia:List (Nat×Nat):=[(jwn,8),(jxH,8)]
theorem jsV:zc jeE jia=true:=by decide +kernel
abbrev jsX:=zm (zr jeE jia a3)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem jsW:jsX.all (zt jeE 8)=true:=by decide +kernel
theorem jbZ:U jwT a3 8:=e1 (A:=a3) (lanes:=jia) jsV (F jaQ (F jeC a6)) (zo jeE jsW)
theorem jib:U jzY a3 6:=Y (xs:=X 0x40d71989f) (by decide +kernel) jaq
theorem jic:U jzZ a3 6:=Y (xs:=X 0x7c28021c20c28c22421428422c220210288228218269975b) (by decide +kernel) jaF
def jeF:ZZ:=⟨jyI,13556203552,51875184668,jAo,0x820,0x820,7⟩
abbrev jie:List (Nat×Nat):=[(jzY,7),(jzZ,7)]
theorem jsY:zc jeF jie=true:=by decide +kernel
abbrev jta:=zm (zr jeF jie a3)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem jsZ:jta.all (zt jeF 7)=true:=by decide +kernel
theorem jid:U jyI a3 7:=e1 (A:=a3) (lanes:=jie) jsY (F jib (F jic a6)) (zo jeF jsZ)
theorem jif:U jAa a3 6:=Y (xs:=X 0x2077c78078c988a84b69975b) (by decide +kernel) jaF
def jeG:ZZ:=⟨jwi,13556205600,51875186460,jxz,jwe,0x22861820,8⟩
abbrev jig:List (Nat×Nat):=[(jwS,8),(jyI,8),(jAa,7),(jys,7),(jwr,6)]
theorem jtb:zc jeG jig=true:=by decide +kernel
abbrev jtd:=zm (zr jeG jig a3)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem jtc:jtd.all (zt jeG 8)=true:=by decide +kernel
theorem jaP:U jwi a3 8:=e1 (A:=a3) (lanes:=jig) jtb (F jbv (F jid (F jif (F jdL (F jaT a6))))) (zo jeG jtc)
def jeH:ZZ:=⟨jwj,13556213922,jAb,jAx,jwq,0x8e2861861820,10⟩
abbrev jih:List (Nat×Nat):=[(jxF,10),(jwm,10),(jws,9),(jwg,9),(jwT,9),(jwi,9),(jxt,8),(973319808,7)]
theorem jte:zc jeH jih=true:=by decide +kernel
abbrev jtg:=zm (zr jeH jih a3)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem jtf:jtg.all (zt jeH 10)=true:=by decide +kernel
theorem jca:U jwj a3 10:=e1 (A:=a3) (lanes:=jih) jte (F jbX (F jaX (F jbm (F jaO (F jbZ (F jaP (F jdC (F jha a6)))))))) (zo jeH jtf)
theorem jbw:U jwU a3 8:=Y (xs:=X 0x3401000406423c28c24821824021424c21c27c36c38036033837435032037035432438838437833034435c32c3583283) (by decide +kernel) jef
theorem jjs:U 46892321515 a3 7:=Y (xs:=X 0x4c05806807007403801805c06c08007805406402000801c12c14414013011017c32438c33c3283345614) (by decide +kernel) jbi
def jeJ:ZZ:=⟨jxI,14646671587,36607918860,jzO,jwq,0x8a28a2861820,10⟩
abbrev jii:List (Nat×Nat):=[(jyx,10),(jwm,10),(jwp,9),(jwU,9),(jxl,8),(jye,8),(46892321515,8),(42530404800,8)]
theorem jth:zc jeJ jii=true:=by decide +kernel
abbrev jtj:=zm (zr jeJ jii a3)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem jti:jtj.all (zt jeJ 10)=true:=by decide +kernel
theorem jeI:U jxI a3 10:=e1 (A:=a3) (lanes:=jii) jth (F jep (F jaX (F jaS (F jbw (F jbh (F jdb (F jjs (F jiX a6)))))))) (zo jeJ jti)
def jeK:ZZ:=⟨jyJ,14646737123,jAb,jAp,0x820820,0x820820,11⟩
abbrev jik:List (Nat×Nat):=[(jxG,11),(jyH,11),(jwj,11),(jxI,11)]
theorem jtk:zc jeK jik=true:=by decide +kernel
abbrev jtm:=zm (zr jeK jik a3)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem jtl:jtm.all (zt jeK 11)=true:=by decide +kernel
theorem jij:U jyJ a3 11:=e1 (A:=a3) (lanes:=jik) jtk (F jbY (F jeA (F jca (F jeI a6)))) (zo jeK jtl)
def jeM:ZZ:=⟨jxJ,13568207010,36607918860,jAy,0x20820,0x20820,10⟩
abbrev jil:List (Nat×Nat):=[(jwE,10),(jyy,10),(jwm,10)]
theorem jtn:zc jeM jil=true:=by decide +kernel
abbrev jtp:=zm (zr jeM jil a3)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem jto:jtp.all (zt jeM 10)=true:=by decide +kernel
theorem jeL:U jxJ a3 10:=e1 (A:=a3) (lanes:=jil) jtn (F jbf (F jeq (F jaX a6))) (zo jeM jto)
def jeN:ZZ:=⟨jyK,13572466850,jAb,jAp,0x820820,0x820820,11⟩
abbrev jin:List (Nat×Nat):=[(jxJ,11),(jwL,11),(jyB,11),(jwj,11)]
theorem jtq:zc jeN jin=true:=by decide +kernel
abbrev jts:=zm (zr jeN jin a3)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem jtr:jts.all (zt jeN 11)=true:=by decide +kernel
theorem jim:U jyK a3 11:=e1 (A:=a3) (lanes:=jin) jtq (F jeL (F jbp (F jet (F jca a6)))) (zo jeN jtr)
theorem jio:U 12848241 a3 4:=Y (xs:=X 0x3401c00c00800407c47046445043842044c53051854452c55c55454052858c58858057456855858457856c56054853c5245) (by decide +kernel) jal
theorem jcb:U jxK a3 8:=Y (xs:=X 0x4c01805807802808806c07404403801403401007c02c04008003c06802407008c08405406005c03005001c0080040643203) (by decide +kernel) jef
theorem jip:U jAc a3 7:=Y (xs:=X 0x4c02407004008006c03c06803801c00c06403401805807805c02c01400800407c45446043045042848848c4844744444204) (by decide +kernel) jeb
theorem jeO:U jyL a3 6:=Y (xs:=X 0x30834848850858860868870888940b4ce54e5ce64e6ce80e7ce78e74e8cf) (by decide +kernel) jbO
def jbx:ZZ:=⟨jwV,10366425185,51808339480,jAy,0x20820820820820820820820820820820820820820820820820,0x269a69a69a59659249249249249248e38e38e38e38a1861820,10⟩
abbrev jiq:List (Nat×Nat):=[(jyC,10),(jwM,10),(jyp,9),(jzN,9),(jxK,9),(jAc,8),(jyo,7),(jzI,7),(jxr,7),(jyL,7),(jyt,7),(jyn,7),(jzB,7),(jzL,7),(6657600,6),(jyl,6),(jyk,6),(jwy,6),(jzR,6),(jwI,6),(jxA,6),(jwr,6),(jyr,6),(jzG,6),(12848241,5),(jzK,5),(jzD,5),(jzy,4),(jzE,4),(jzx,4),(jzV,4),(jyV,4),(jxS,4)]
theorem jtt:zc jbx jiq=true:=by decide +kernel
abbrev jir:=zm (zr jbx jiq a3)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem jnZ:(jir.take 4).all (zt jbx 10)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem jjw:(jir.drop 4).all (zt jbx 10)=true:=by decide +kernel
set_option maxRecDepth 100000 in
theorem jtu:jir.all (zt jbx 10)=true:=Bh jnZ jjw
theorem jcc:U jwV a3 10:=e1 (A:=a3) (lanes:=jiq) jtt (F jeu (F jbq (F jdA (F jhs (F jcb (F jip (F jdz (F jhn (F jbN (F jeO (F jdQ (F jdy (F jgP (F jhq (F jdr (F jdq (F jdp (F jba (F jhQ (F jbk (F jbR (F jaT (F jdJ (F jhi (F jio (F jhp (F jgX (F jgH (F jhb (F jgG (F jhV (F jgt (F jcM a6))))))))))))))))))))))))))))))))) (zo jbx jtu)
theorem jis:U jAd a3 7:=Y (xs:=X 0x2466867c68868c64865463861c62862c66066c68064c65865c63063c6206646706746786846506346406446) (by decide +kernel) jhI
theorem jjt:U 47994552364 a3 7:=Y (xs:=X 0x6427027427828425023424024421820c26827c28828c24825423821c21026056c58054c55855c53053c5205) (by decide +kernel) jhI
def jeQ:ZZ:=⟨jxL,13567674400,34426880780,0x1fffffffffffffffffff,0x20820,0x20820,8⟩
abbrev jit:List (Nat×Nat):=[(jAd,8),(47994552364,8),(jwS,8)]
theorem jtw:zc jeQ jit=true:=by decide +kernel
abbrev jty:=zm (zr jeQ jit a3)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem jtx:jty.all (zt jeQ 8)=true:=by decide +kernel
theorem jeP:U jxL a3 8:=e1 (A:=a3) (lanes:=jit) jtw (F jis (F jjt (F jbv a6))) (zo jeQ jtx)
def jeR:ZZ:=⟨jAe,9275901952,51808077312,0x3fffffffffffff,0x820,0x820,7⟩
abbrev jiu:List (Nat×Nat):=[(jyt,7),(jyL,7)]
theorem jtz:zc jeR jiu=true:=by decide +kernel
abbrev jtB:=zm (zr jeR jiu a3)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem jtA:jtB.all (zt jeR 7)=true:=by decide +kernel
theorem jju:U jAe a3 7:=e1 (A:=a3) (lanes:=jiu) jtz (F jdQ (F jeO a6)) (zo jeR jtA)
theorem jjv:U 30541989632 a3 7:=Y (xs:=X 0x2067067c66866465463073876c72898898c98097495897895c94c94894494098492c93493c9614) (by decide +kernel) jjk
def jeS:ZZ:=⟨jAf,13571934208,51875186432,jxy,0x20820,0x20820,8⟩
abbrev jiv:List (Nat×Nat):=[(jAe,8),(jAd,8),(30541989632,8)]
theorem jtC:zc jeS jiv=true:=by decide +kernel
abbrev jtE:=zm (zr jeS jiv a3)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem jtD:jtE.all (zt jeS 8)=true:=by decide +kernel
theorem jcd:U jAf a3 8:=e1 (A:=a3) (lanes:=jiv) jtC (F jju (F jis (F jjv a6))) (zo jeS jtD)
theorem jff:U jAg a3 8:=Y (xs:=X 0x2021022821822431432c31c3) (by decide +kernel) jcd
def jci:ZZ:=⟨jxM,13571934240,51875186460,0x7fffffffffffffffffffffffffffffffffff,0x820820,0x820820,9⟩
abbrev jfg:List (Nat×Nat):=[(jxL,9),(jAf,9),(jAg,9),(jwi,9)]
theorem jod:zc jci jfg=true:=by decide +kernel
abbrev jof:=zm (zr jci jfg a3)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem joe:jof.all (zt jci 9)=true:=by decide +kernel
theorem jch:U jxM a3 9:=e1 (A:=a3) (lanes:=jfg) jod (F jeP (F jcd (F jff (F jaP a6)))) (zo jci joe)
theorem jiD:U 66521915200 a3 8:=Y (xs:=X 0x5866065064863065c66467865464c63461c670888940b74e8cf81b) (by decide +kernel) jcd
theorem jiE:U 66521911357 a3 8:=Y (xs:=X 0x5806005004803005c06407805404c03401c00807002000c08802401002801404002c018004074e8cf81b) (by decide +kernel) jcd
def jck:ZZ:=⟨jxN,14646728801,51875186460,0x3ffffffffffffffffffffffffffffffffffffff,0x820820,0x820820,9⟩
abbrev jfh:List (Nat×Nat):=[(66521915200,9),(66521911357,9),(jwi,9),(jwU,9)]
theorem jog:zc jck jfh=true:=by decide +kernel
abbrev joi:=zm (zr jck jfh a3)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem joh:joi.all (zt jck 9)=true:=by decide +kernel
theorem jcj:U jxN a3 9:=e1 (A:=a3) (lanes:=jfh) jog (F jiD (F jiE (F jaP (F jbw a6)))) (zo jck joh)
theorem jcl:U jyM a3 8:=Y (xs:=X 0x4c01805801c00806402007002408806c08003c08c08405407802800c07c02c04001403401000405cc74e614) (by decide +kernel) jef
def jcm:ZZ:=⟨jyN,14662457441,51875448604,0xffffffffffffffffffffffffffffffffffffffffffffffffffffff,jyi,0x9a69a69659659659659659659659659659649249249249249249249249249249249249238e38e38e38e38e38a28a28a28a28a18628a2861861860820,11⟩
abbrev jfj:List (Nat×Nat):=[(jyD,11),(jwN,11),(jwV,11),(jwF,10),(jyC,10),(jwM,10),(jxB,10),(jzM,10),(jwl,9),(jyp,9),(jzN,9),(jxN,10),(jxM,10),(jyM,9),(jxK,9),(jwU,9),(jwi,9),(jAg,9),(jAf,9),(66521911357,9),(66521915200,9),(jxL,9),(jxn,8),(jzC,8),(57811619840,8),(jyq,8),(jyI,8),(jAc,8),(30541989632,8),(jwS,8),(47994552364,8),(jAd,8),(jAe,8),(jxf,7),(221565760,7),(766774080,7),(jyg,7),(jzw,7),(jys,7),(30541987840,7),(jxi,7),(jxh,7),(jzh,7),(jyo,7),(jzI,7),(jxu,7),(57811402752,7),(jxr,7),(jyL,7),(jyt,7),(jyn,7),(jzB,7),(jzL,7),(jxs,7),(jzZ,7),(jAa,7),(jzY,7),(3461952,6),(6657600,6),(jxV,6),(jyj,6),(jzJ,6),(jyl,6),(jyk,6),(jzF,6),(jwy,6),(jwA,6),(jxW,6),(jwx,6),(jzR,6),(jwI,6),(jxA,6),(jwr,6),(jyr,6),(jym,6),(jzG,6),(5592384,5),(12848241,5),(jzs,5),(jzK,5)]
theorem joj:zc jcm jfj=true:=by decide +kernel
abbrev jol:=zm (zr jcm jfj a3)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem jok:jol.all (zt jcm 11)=true:=by decide +kernel
theorem jfi:U jyN a3 11:=e1 (A:=a3) (lanes:=jfj) joj (F jev (F jbr (F jcc (F jbg (F jeu (F jbq (F jbS (F jhr (F jaN (F jdA (F jhs (F jcj (F jch (F jcl (F jcb (F jbw (F jaP (F jff (F jcd (F jiE (F jiD (F jeP (F jdl (F jgU (F jji (F jdE (F jid (F jip (F jjv (F jbv (F jjt (F jis (F jju (F jbF (F jgh (F jgo (F jdi (F jgF (F jdL (F jjh (F jbH (F jbG (F jfN (F jdz (F jhn (F jje (F jjl (F jbN (F jeO (F jdQ (F jdy (F jgP (F jhq (F jbO (F jic (F jif (F jib (F jcY (F jdr (F jcC (F jdo (F jho (F jdq (F jdp (F jhe (F jba (F jbc (F jcG (F jat (F jhQ (F jbk (F jbR (F jaT (F jdJ (F jdt (F jhi (F jgE (F jio (F jgu (F jhp a6)))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))) (zo jcm jok)
def jcn:ZZ:=⟨54774205683,1086851299,53687354384,jyd,0x820820,0x861820,6⟩
abbrev jfk:List (Nat×Nat):=[(jzR,6),(jzA,6),(12848241,5),(37590141120,5)]
theorem jon:zc jcn jfk=true:=by decide +kernel
abbrev jop:=zm (zr jcn jfk a3)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem joo:jop.all (zt jcn 6)=true:=by decide +kernel
theorem jom:U 54774205683 a3 6:=e1 (A:=a3) (lanes:=jfk) jon (F jhQ (F jgM (F jio (F jiW a6)))) (zo jcn joo)
def jco:ZZ:=⟨jyO,1640499427,53989344272,jxy,jwe,0x218a2861,8⟩
abbrev jfm:List (Nat×Nat):=[(869010624,7),(jzt,7),(jwI,6),(jzA,6),(54774205683,7)]
theorem joq:zc jco jfm=true:=by decide +kernel
abbrev jos:=zm (zr jco jfm a3)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem jor:jos.all (zt jco 8)=true:=by decide +kernel
theorem jfl:U jyO a3 8:=e1 (A:=a3) (lanes:=jfm) joq (F jhy (F jgv (F jbk (F jgM (F jom a6))))) (zo jco jor)
def jcq:ZZ:=⟨jxO,1640708323,53989344272,jAq,0x20820,0x20820,9⟩
abbrev jfn:List (Nat×Nat):=[(jyu,9),(55630049331,9),(jyO,9)]
theorem jot:zc jcq jfn=true:=by decide +kernel
abbrev jov:=zm (zr jcq jfn a3)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem jou:jov.all (zt jcq 9)=true:=by decide +kernel
theorem jcp:U jxO a3 9:=e1 (A:=a3) (lanes:=jfn) jot (F jei (F jjp (F jfl a6))) (zo jcq jou)
theorem jow:U 45812812458 a3 7:=Y (xs:=X 0x1c12c14415417817016c18017413814815816016412011010817c32438c33c34c31833454055055c5305285) (by decide +kernel) jbh
theorem jcr:U jyP a3 8:=Y (xs:=X 0x4c01805c03001000401c02c04406005006402000807c32438c33c34035836836c3803743383283345795) (by decide +kernel) jbj
def jaZ:ZZ:=⟨jxP,10362697955,36541071880,0x7fffffffffffffffffffffffffffff,jwe,0x23861820,9⟩
abbrev jfo:List (Nat×Nat):=[(46903767083,9),(jyP,9),(45812984448,8),(jzv,8),(jwy,6)]
theorem jox:zc jaZ jfo=true:=by decide +kernel
abbrev jfp:=zm (zr jaZ jfo a3)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem jjx:(jfp.take 3).all (zt jaZ 9)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem jjy:(jfp.drop 3).all (zt jaZ 9)=true:=by decide +kernel
set_option maxRecDepth 100000 in
theorem joy:jfp.all (zt jaZ 9)=true:=Bh jjx jjy
theorem jcs:U jxP a3 9:=e1 (A:=a3) (lanes:=jfo) jox (F jsL (F jcr (F jiY (F jgC (F jba a6))))) (zo jaZ joy)
def jct:ZZ:=⟨jyQ,9276229794,53989082648,jxz,0x20820,0x20820,8⟩
abbrev jfr:List (Nat×Nat):=[(45812812458,8),(jzH,8),(jxH,8)]
theorem joz:zc jct jfr=true:=by decide +kernel
abbrev joB:=zm (zr jct jfr a3)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem joA:joB.all (zt jct 8)=true:=by decide +kernel
theorem jfq:U jyQ a3 8:=e1 (A:=a3) (lanes:=jfr) joz (F jow (F jjg (F jeC a6))) (zo jct joA)
def jcu:ZZ:=⟨jyR,10366957795,53989377560,jAs,jwq,0x8a1862861820,11⟩
abbrev jft:List (Nat×Nat):=[(jwV,11),(jyE,11),(jwO,10),(jwP,10),(jxq,9),(jxO,10),(jxP,10),(jyQ,9)]
theorem joC:zc jcu jft=true:=by decide +kernel
abbrev joE:=zm (zr jcu jft a3)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem joD:joE.all (zt jcu 11)=true:=by decide +kernel
theorem jfs:U jyR a3 11:=e1 (A:=a3) (lanes:=jft) joC (F jcc (F jew (F jbT (F jbs (F jbM (F jcp (F jcs (F jfq a6)))))))) (zo jcu joD)
def jcv:ZZ:=⟨jxQ,14117597187,19696746524,jAr,0x820820,0x820820,10⟩
abbrev jfu:List (Nat×Nat):=[(jyF,10),(jyG,10),(jyz,10),(jyA,10)]
theorem joF:zc jcv jfu=true:=by decide +kernel
abbrev joH:=zm (zr jcv jfu a3)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem joG:joH.all (zt jcv 10)=true:=by decide +kernel
theorem jbB:U jxQ a3 10:=e1 (A:=a3) (lanes:=jfu) joF (F jex (F jey (F jer (F jes a6)))) (zo jcv joG)
def jcw:ZZ:=⟨jyS,14117597379,19696748316,jAp,jwq,0x8a28a1861860,11⟩
abbrev jfw:List (Nat×Nat):=[(jxQ,11),(jwR,10),(jwu,10),(jwH,10),(jwK,10),(jwl,9),(460175040,9),(jwD,9)]
theorem joI:zc jcw jfw=true:=by decide +kernel
abbrev joK:=zm (zr jcw jfw a3)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem joJ:joK.all (zt jcw 11)=true:=by decide +kernel
theorem jfv:U jyS a3 11:=e1 (A:=a3) (lanes:=jfw) joI (F jbB (F jbt (F jaW (F jaE (F jbo (F jaN (F jhx (F jaA a6)))))))) (zo jcw joJ)
def jcy:ZZ:=⟨jxR,14658570432,36608148224,jxd,0x20820,0x20820,9⟩
abbrev jfx:List (Nat×Nat):=[(jwZ,9),(jyf,9),(jxj,9)]
theorem joL:zc jcy jfx=true:=by decide +kernel
abbrev joN:=zm (zr jcy jfx a3)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem joM:joN.all (zt jcy 9)=true:=by decide +kernel
theorem jcx:U jxR a3 9:=e1 (A:=a3) (lanes:=jfx) joL (F jbD (F jdh (F jbI a6))) (zo jcy joM)
def jcA:ZZ:=⟨jyT,14662764736,54056453888,jAw,0x20820,0x20820,10⟩
abbrev jfy:List (Nat×Nat):=[(jwQ,10),(jxR,10),(jwR,10)]
theorem joO:zc jcA jfy=true:=by decide +kernel
abbrev joQ:=zm (zr jcA jfy a3)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem joP:joQ.all (zt jcA 10)=true:=by decide +kernel
theorem jcz:U jyT a3 10:=e1 (A:=a3) (lanes:=jfy) joO (F jaV (F jcx (F jbt a6))) (zo jcA joP)
theorem jfz:U jAh a3 10:=Y (xs:=X jzT) (by decide +kernel) jcz
theorem jfA:U jAi a3 10:=Y (xs:=X 0x1402801002400c02000801c0040180) (by decide +kernel) jbB
theorem jwb:g0 jwc 11 13 (B 4095)=true:=by decide +kernel
theorem jwa:Z b8 (B 4095) 13 (B 4095):=g5 zb zd jwb (a5 4095 (Ci jad))
theorem jtX:g0 jwc 11 13 (B 2047)=true:=by decide +kernel
theorem jtW:Z b8 (B 2047) 13 (B 2047):=g5 zb zd jtX (a5 2047 (Ci jad))
theorem juo:g0 jwh 12 13 (B 3071)=true:=by decide +kernel
theorem jun:Z b8 (B 3071) 13 (B 3071):=g5 zb zd juo (a5 3071 (Ci jaG))
theorem juH:g0 jwc 11 13 (B 3583)=true:=by decide +kernel
theorem juG:Z b8 (B 3583) 13 (B 3583):=g5 zb zd juH (a5 3583 (Ci jad))
theorem juY:g0 jwc 11 13 (B 3839)=true:=by decide +kernel
theorem juX:Z b8 (B 3839) 13 (B 3839):=g5 zb zd juY (a5 3839 (Ci jad))
theorem jvr:g0 jwc 11 13 (B 3967)=true:=by decide +kernel
theorem jvq:Z b8 (B 3967) 13 (B 3967):=g5 zb zd jvr (a5 3967 (Ci jad))
theorem jvK:g0 jwc 11 13 (B 4031)=true:=by decide +kernel
theorem jvJ:Z b8 (B 4031) 13 (B 4031):=g5 zb zd jvK (a5 4031 (Ci jad))
theorem jvM:g0 jwc 11 13 (B 4063)=true:=by decide +kernel
theorem jvL:Z b8 (B 4063) 13 (B 4063):=g5 zb zd jvM (a5 4063 (Ci jad))
theorem jvO:g0 jwc 11 13 (B 4079)=true:=by decide +kernel
theorem jvN:Z b8 (B 4079) 13 (B 4079):=g5 zb zd jvO (a5 4079 (Ci jad))
theorem jvQ:g0 jwc 11 13 (B 4087)=true:=by decide +kernel
theorem jvP:Z b8 (B 4087) 13 (B 4087):=g5 zb zd jvQ (a5 4087 (Ci jad))
theorem jvS:g0 jwc 11 13 (B 4091)=true:=by decide +kernel
theorem jvR:Z b8 (B 4091) 13 (B 4091):=g5 zb zd jvS (a5 4091 (Ci jad))
theorem jvX:g0 jwd 11 13 (B 4093)=true:=by decide +kernel
theorem jvW:Z b8 (B 4093) 13 (B 4093):=g5 zb zd jvX (a5 4093 (Ci jau))
theorem jvZ:g0 jwc 11 13 (B 4094)=true:=by decide +kernel
theorem jvY:Z b8 (B 4094) 13 (B 4094):=g5 zb zd jvZ (a5 4094 (Ci jad))
theorem jtG:g0 jwc 11 13 (B 2015)=true:=by decide +kernel
theorem jtF:Z b8 (B 2015) 13 (B 2015):=g5 zb zd jtG (a5 2015 (Ci jad))
theorem jtI:g0 jwc 11 13 (B 2031)=true:=by decide +kernel
theorem jtH:Z b8 (B 2031) 13 (B 2031):=g5 zb zd jtI (a5 2031 (Ci jad))
theorem jtK:g0 jwc 11 13 (B 2039)=true:=by decide +kernel
theorem jtJ:Z b8 (B 2039) 13 (B 2039):=g5 zb zd jtK (a5 2039 (Ci jad))
theorem jtM:g0 jwc 11 13 (B 2043)=true:=by decide +kernel
theorem jtL:Z b8 (B 2043) 13 (B 2043):=g5 zb zd jtM (a5 2043 (Ci jad))
theorem jtT:g0 jwd 11 13 (B 2045)=true:=by decide +kernel
theorem jtS:Z b8 (B 2045) 13 (B 2045):=g5 zb zd jtT (a5 2045 (Ci jau))
theorem jtV:g0 jwc 11 13 (B 2046)=true:=by decide +kernel
theorem jtU:Z b8 (B 2046) 13 (B 2046):=g5 zb zd jtV (a5 2046 (Ci jad))
theorem jtZ:g0 jwh 12 13 (B 3039)=true:=by decide +kernel
theorem jtY:Z b8 (B 3039) 13 (B 3039):=g5 zb zd jtZ (a5 3039 (Ci jaG))
theorem jub:g0 jwh 12 13 (B 3055)=true:=by decide +kernel
theorem jua:Z b8 (B 3055) 13 (B 3055):=g5 zb zd jub (a5 3055 (Ci jaG))
theorem jud:g0 jwh 12 13 (B 3063)=true:=by decide +kernel
theorem juc:Z b8 (B 3063) 13 (B 3063):=g5 zb zd jud (a5 3063 (Ci jaG))
theorem juf:g0 jwh 12 13 (B 3067)=true:=by decide +kernel
theorem jue:Z b8 (B 3067) 13 (B 3067):=g5 zb zd juf (a5 3067 (Ci jaG))
theorem juk:g0 jxE 12 13 (B 3069)=true:=by decide +kernel
theorem juj:Z b8 (B 3069) 13 (B 3069):=g5 zb zd juk (a5 3069 (Ci jbW))
theorem jum:g0 jwh 12 13 (B 3070)=true:=by decide +kernel
theorem jul:Z b8 (B 3070) 13 (B 3070):=g5 zb zd jum (a5 3070 (Ci jaG))
theorem juq:g0 jwc 11 13 (B 3551)=true:=by decide +kernel
theorem jup:Z b8 (B 3551) 13 (B 3551):=g5 zb zd juq (a5 3551 (Ci jad))
theorem jus:g0 jwc 11 13 (B 3567)=true:=by decide +kernel
theorem jur:Z b8 (B 3567) 13 (B 3567):=g5 zb zd jus (a5 3567 (Ci jad))
theorem juu:g0 jwc 11 13 (B 3575)=true:=by decide +kernel
theorem jut:Z b8 (B 3575) 13 (B 3575):=g5 zb zd juu (a5 3575 (Ci jad))
theorem juw:g0 jwc 11 13 (B 3579)=true:=by decide +kernel
theorem juv:Z b8 (B 3579) 13 (B 3579):=g5 zb zd juw (a5 3579 (Ci jad))
theorem juD:g0 jwd 11 13 (B 3581)=true:=by decide +kernel
theorem juC:Z b8 (B 3581) 13 (B 3581):=g5 zb zd juD (a5 3581 (Ci jau))
theorem juF:g0 jwc 11 13 (B 3582)=true:=by decide +kernel
theorem juE:Z b8 (B 3582) 13 (B 3582):=g5 zb zd juF (a5 3582 (Ci jad))
theorem juJ:g0 jwc 11 13 (B 3807)=true:=by decide +kernel
theorem juI:Z b8 (B 3807) 13 (B 3807):=g5 zb zd juJ (a5 3807 (Ci jad))
theorem juL:g0 jwc 11 13 (B 3823)=true:=by decide +kernel
theorem juK:Z b8 (B 3823) 13 (B 3823):=g5 zb zd juL (a5 3823 (Ci jad))
theorem juN:g0 jwc 11 13 (B 3831)=true:=by decide +kernel
theorem juM:Z b8 (B 3831) 13 (B 3831):=g5 zb zd juN (a5 3831 (Ci jad))
theorem juP:g0 jwc 11 13 (B 3835)=true:=by decide +kernel
theorem juO:Z b8 (B 3835) 13 (B 3835):=g5 zb zd juP (a5 3835 (Ci jad))
theorem juU:g0 jwd 11 13 (B 3837)=true:=by decide +kernel
theorem juT:Z b8 (B 3837) 13 (B 3837):=g5 zb zd juU (a5 3837 (Ci jau))
theorem juW:g0 jwc 11 13 (B 3838)=true:=by decide +kernel
theorem juV:Z b8 (B 3838) 13 (B 3838):=g5 zb zd juW (a5 3838 (Ci jad))
theorem jva:g0 jwc 11 13 (B 3935)=true:=by decide +kernel
theorem juZ:Z b8 (B 3935) 13 (B 3935):=g5 zb zd jva (a5 3935 (Ci jad))
theorem jvc:g0 jwc 11 13 (B 3951)=true:=by decide +kernel
theorem jvb:Z b8 (B 3951) 13 (B 3951):=g5 zb zd jvc (a5 3951 (Ci jad))
theorem jve:g0 jwc 11 13 (B 3959)=true:=by decide +kernel
theorem jvd:Z b8 (B 3959) 13 (B 3959):=g5 zb zd jve (a5 3959 (Ci jad))
theorem jvg:g0 jwc 11 13 (B 3963)=true:=by decide +kernel
theorem jvf:Z b8 (B 3963) 13 (B 3963):=g5 zb zd jvg (a5 3963 (Ci jad))
theorem jvn:g0 jwd 11 13 (B 3965)=true:=by decide +kernel
theorem jvm:Z b8 (B 3965) 13 (B 3965):=g5 zb zd jvn (a5 3965 (Ci jau))
theorem jvp:g0 jwc 11 13 (B 3966)=true:=by decide +kernel
theorem jvo:Z b8 (B 3966) 13 (B 3966):=g5 zb zd jvp (a5 3966 (Ci jad))
theorem jvt:g0 jwc 11 13 (B 3999)=true:=by decide +kernel
theorem jvs:Z b8 (B 3999) 13 (B 3999):=g5 zb zd jvt (a5 3999 (Ci jad))
theorem jvv:g0 jwc 11 13 (B 4015)=true:=by decide +kernel
theorem jvu:Z b8 (B 4015) 13 (B 4015):=g5 zb zd jvv (a5 4015 (Ci jad))
theorem jvx:g0 jwc 11 13 (B 4023)=true:=by decide +kernel
theorem jvw:Z b8 (B 4023) 13 (B 4023):=g5 zb zd jvx (a5 4023 (Ci jad))
theorem jvz:g0 jwc 11 13 (B 4027)=true:=by decide +kernel
theorem jvy:Z b8 (B 4027) 13 (B 4027):=g5 zb zd jvz (a5 4027 (Ci jad))
theorem jvG:g0 jwd 11 13 (B 4029)=true:=by decide +kernel
theorem jvF:Z b8 (B 4029) 13 (B 4029):=g5 zb zd jvG (a5 4029 (Ci jau))
theorem jvI:g0 jwc 11 13 (B 4030)=true:=by decide +kernel
theorem jvH:Z b8 (B 4030) 13 (B 4030):=g5 zb zd jvI (a5 4030 (Ci jad))
def jaa:ZZ:=⟨68719476735,14662990051,jAj,jyU,jyi,0x9249259249249249249238e48e48e39238e39238e38e38e49238e38e38e38e38e48e48a28a28a28e38e28a28a38a28a28a28e28a28618a0821861861,13⟩
abbrev jiC:List (Nat×Nat):=[(jyS,12),(jyR,12),(jyN,12),(jyK,12),(jyJ,12),(jwh,13),(jxE,13),(jxI,11),(jwc,12),(jwd,12),(jwj,11),(jxJ,11),(jwV,11),(jwm,10),(jxQ,11),(jAi,11),(jzU,11),(jxD,11),(jyE,11),(jxC,11),(jxN,10),(jyD,11),(jwN,11),(jyB,11),(jwL,11),(jxP,10),(jxO,10),(jxM,10),(jzS,11),(jxv,11),(jyH,11),(jxG,11),(jAh,11),(jyT,11),(jyM,9),(jxg,10),(jxK,9),(jwP,10),(jyA,10),(jwK,10),(jyz,10),(jwH,10),(jyG,10),(jwu,10),(jyF,10),(jwR,10),(jxk,10),(jyP,9),(jwU,9),(jwF,10),(jyy,10),(jwE,10),(jyx,10),(jwC,10),(jxR,10),(jyO,9),(jwQ,10),(jyC,10),(jwM,10),(jyQ,9),(jxx,10),(jwO,10),(jwi,9),(jxB,10),(jwT,9),(jxF,10),(jwt,10),(jxL,9),(jwD,9),(460175040,9),(jwp,9),(jzu,9),(jxq,9),(jwl,9),(jwg,9),(jxj,9),(46892321515,8),(jyw,9),(jwo,9),(jyf,9)]
theorem jvU:zc jaa jiC=true:=by decide +kernel
abbrev jeZ:=zm (zs jaa jiC (B 4092))
abbrev jae:=zk jaa 12 jeZ
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem jjz:jeZ.all (fun s=>!r9 jaa.t s.2.ws)=true:=by decide +kernel
abbrev jby:=zk jaa 11 (jae.take 3)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem jjC:(jae.take 3).all (fun s=>!r9 jaa.t s.2.ws)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem jjE:(jby.take 17).all (zt jaa 11)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem jjF:((jby.drop 17).take 40).all (zt jaa 11)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem jjG:((jby.drop 57).take 36).all (zt jaa 11)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem jjH:(jby.drop 93).all (zt jaa 11)=true:=by decide +kernel
set_option maxRecDepth 100000 in
theorem jjD:jby.all (zt jaa 11)=true:=Bh jjE (m9 jjF (m9 jjG jjH))
set_option maxRecDepth 100000 in
theorem jjB:(jae.take 3).all (zt jaa 12)=true:=ze jaa 9 (jae.take 3) jjC jjD
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem jjJ:((jae.drop 3).take 4).all (zt jaa 12)=true:=by decide +kernel
abbrev jaC:=zk jaa 11 ((jae.drop 7).take 6)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem jjL:((jae.drop 7).take 6).all (fun s=>!r9 jaa.t s.2.ws)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem jjN:(jaC.take 12).all (zt jaa 11)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem jjO:((jaC.drop 12).take 20).all (zt jaa 11)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem jjP:((jaC.drop 32).take 12).all (zt jaa 11)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem jjQ:((jaC.drop 44).take 26).all (zt jaa 11)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem jjR:((jaC.drop 70).take 15).all (zt jaa 11)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem jjS:((jaC.drop 85).take 28).all (zt jaa 11)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem jjT:((jaC.drop 113).take 42).all (zt jaa 11)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem jjU:(jaC.drop 155).all (zt jaa 11)=true:=by decide +kernel
set_option maxRecDepth 100000 in
theorem jjM:jaC.all (zt jaa 11)=true:=Bh jjN (m9 jjO (m9 jjP (m9 jjQ (m9 jjR (m9 jjS (m9 jjT jjU))))))
set_option maxRecDepth 100000 in
theorem jjK:((jae.drop 7).take 6).all (zt jaa 12)=true:=ze jaa 9 ((jae.drop 7).take 6) jjL jjM
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem jjV:((jae.drop 13).take 3).all (zt jaa 12)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem jjW:((jae.drop 16).take 2).all (zt jaa 12)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem jjX:((jae.drop 18).take 1).all (zt jaa 12)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem jjY:((jae.drop 19).take 1).all (zt jaa 12)=true:=by decide +kernel
abbrev jaH:=zk jaa 11 ((jae.drop 20).take 2)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem jkb:((jae.drop 20).take 2).all (fun s=>!r9 jaa.t s.2.ws)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem jkd:(jaH.take 7).all (zt jaa 11)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem jke:((jaH.drop 7).take 4).all (zt jaa 11)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem jkf:((jaH.drop 11).take 10).all (zt jaa 11)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem jkg:((jaH.drop 21).take 18).all (zt jaa 11)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem jkh:((jaH.drop 39).take 10).all (zt jaa 11)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem jki:((jaH.drop 49).take 12).all (zt jaa 11)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem jkj:(jaH.drop 61).all (zt jaa 11)=true:=by decide +kernel
set_option maxRecDepth 100000 in
theorem jkc:jaH.all (zt jaa 11)=true:=Bh jkd (m9 jke (m9 jkf (m9 jkg (m9 jkh (m9 jki jkj)))))
set_option maxRecDepth 100000 in
theorem jjZ:((jae.drop 20).take 2).all (zt jaa 12)=true:=ze jaa 9 ((jae.drop 20).take 2) jkb jkc
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem jkk:((jae.drop 22).take 3).all (zt jaa 12)=true:=by decide +kernel
abbrev jap:=zk jaa 11 ((jae.drop 25).take 4)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem jkm:((jae.drop 25).take 4).all (fun s=>!r9 jaa.t s.2.ws)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem jko:(jap.take 21).all (zt jaa 11)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem jkp:((jap.drop 21).take 1).all (zt jaa 11)=true:=by decide +kernel
abbrev jfa:=zk jaa 10 ((jap.drop 22).take 1)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem jkr:((jap.drop 22).take 1).all (fun s=>!r9 jaa.t s.2.ws)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem jkt:(jfa.take 25).all (zt jaa 10)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem jkv:(jfa.drop 25).all (zt jaa 10)=true:=by decide +kernel
set_option maxRecDepth 100000 in
theorem jks:jfa.all (zt jaa 10)=true:=Bh jkt jkv
set_option maxRecDepth 100000 in
theorem jkq:((jap.drop 22).take 1).all (zt jaa 11)=true:=ze jaa 8 ((jap.drop 22).take 1) jkr jks
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem jkw:((jap.drop 23).take 37).all (zt jaa 11)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem jkx:((jap.drop 60).take 25).all (zt jaa 11)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem jky:((jap.drop 85).take 28).all (zt jaa 11)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem jkz:((jap.drop 113).take 8).all (zt jaa 11)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem jkA:(jap.drop 121).all (zt jaa 11)=true:=by decide +kernel
set_option maxRecDepth 100000 in
theorem jkn:jap.all (zt jaa 11)=true:=Bh jko (m9 jkp (m9 jkq (m9 jkw (m9 jkx (m9 jky (m9 jkz jkA))))))
set_option maxRecDepth 100000 in
theorem jkl:((jae.drop 25).take 4).all (zt jaa 12)=true:=ze jaa 9 ((jae.drop 25).take 4) jkm jkn
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem jkB:((jae.drop 29).take 3).all (zt jaa 12)=true:=by decide +kernel
abbrev jfb:=zk jaa 11 ((jae.drop 32).take 1)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem jkD:((jae.drop 32).take 1).all (fun s=>!r9 jaa.t s.2.ws)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem jkF:(jfb.take 15).all (zt jaa 11)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem jkG:(jfb.drop 15).all (zt jaa 11)=true:=by decide +kernel
set_option maxRecDepth 100000 in
theorem jkE:jfb.all (zt jaa 11)=true:=Bh jkF jkG
set_option maxRecDepth 100000 in
theorem jkC:((jae.drop 32).take 1).all (zt jaa 12)=true:=ze jaa 9 ((jae.drop 32).take 1) jkD jkE
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem jkH:((jae.drop 33).take 3).all (zt jaa 12)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem jkI:((jae.drop 36).take 9).all (zt jaa 12)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem jkJ:((jae.drop 45).take 1).all (zt jaa 12)=true:=by decide +kernel
abbrev jfc:=zk jaa 11 ((jae.drop 46).take 1)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem jkL:((jae.drop 46).take 1).all (fun s=>!r9 jaa.t s.2.ws)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem jkO:(jfc.take 21).all (zt jaa 11)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem jkP:(jfc.drop 21).all (zt jaa 11)=true:=by decide +kernel
set_option maxRecDepth 100000 in
theorem jkM:jfc.all (zt jaa 11)=true:=Bh jkO jkP
set_option maxRecDepth 100000 in
theorem jkK:((jae.drop 46).take 1).all (zt jaa 12)=true:=ze jaa 9 ((jae.drop 46).take 1) jkL jkM
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem jkQ:(jae.drop 47).all (zt jaa 12)=true:=by decide +kernel
set_option maxRecDepth 100000 in
theorem jjA:jae.all (zt jaa 12)=true:=Bh jjB (m9 jjJ (m9 jjK (m9 jjV (m9 jjW (m9 jjX (m9 jjY (m9 jjZ (m9 jkk (m9 jkl (m9 jkB (m9 jkC (m9 jkH (m9 jkI (m9 jkJ (m9 jkK jkQ)))))))))))))))
set_option maxRecDepth 100000 in
theorem jvV:jeZ.all (zt jaa 13)=true:=ze jaa 10 jeZ jjz jjA
set_option maxRecDepth 100000 in
theorem jvT:Z b8 (B 4092) 13 (B 4092):=F9 (A:=(B 4092)) (lanes:=jiC) jvU (F (a5 4092 (Ci jfv)) (F (a5 4092 (Ci jfs)) (F (a5 4092 (Ci jfi)) (F (a5 4092 (Ci jim)) (F (a5 4092 (Ci jij)) (F (a5 4092 (Ci jaG)) (F (a5 4092 (Ci jbW)) (F (a5 4092 (Ci jeI)) (F (a5 4092 (Ci jad)) (F (a5 4092 (Ci jau)) (F (a5 4092 (Ci jca)) (F (a5 4092 (Ci jeL)) (F (a5 4092 (Ci jcc)) (F (a5 4092 (Ci jaX)) (F (a5 4092 (Ci jbB)) (F (a5 4092 (Ci jfA)) (F (a5 4092 (Ci jhT)) (F (a5 4092 (Ci jbV)) (F (a5 4092 (Ci jew)) (F (a5 4092 (Ci jbU)) (F (a5 4092 (Ci jcj)) (F (a5 4092 (Ci jev)) (F (a5 4092 (Ci jbr)) (F (a5 4092 (Ci jet)) (F (a5 4092 (Ci jbp)) (F (a5 4092 (Ci jcs)) (F (a5 4092 (Ci jcp)) (F (a5 4092 (Ci jch)) (F (a5 4092 (Ci jhR)) (F (a5 4092 (Ci jbP)) (F (a5 4092 (Ci jeA)) (F (a5 4092 (Ci jbY)) (F (a5 4092 (Ci jfz)) (F (a5 4092 (Ci jcz)) (F (a5 4092 (Ci jcl)) (F (a5 4092 (Ci jbe)) (F (a5 4092 (Ci jcb)) (F (a5 4092 (Ci jbs)) (F (a5 4092 (Ci jes)) (F (a5 4092 (Ci jbo)) (F (a5 4092 (Ci jer)) (F (a5 4092 (Ci jaE)) (F (a5 4092 (Ci jey)) (F (a5 4092 (Ci jaW)) (F (a5 4092 (Ci jex)) (F (a5 4092 (Ci jbt)) (F (a5 4092 (Ci jbJ)) (F (a5 4092 (Ci jcr)) (F (a5 4092 (Ci jbw)) (F (a5 4092 (Ci jbg)) (F (a5 4092 (Ci jeq)) (F (a5 4092 (Ci jbf)) (F (a5 4092 (Ci jep)) (F (a5 4092 (Ci jaM)) (F (a5 4092 (Ci jcx)) (F (a5 4092 (Ci jfl)) (F (a5 4092 (Ci jaV)) (F (a5 4092 (Ci jeu)) (F (a5 4092 (Ci jbq)) (F (a5 4092 (Ci jfq)) (F (a5 4092 (Ci jdR)) (F (a5 4092 (Ci jbT)) (F (a5 4092 (Ci jaP)) (F (a5 4092 (Ci jbS)) (F (a5 4092 (Ci jbZ)) (F (a5 4092 (Ci jbX)) (F (a5 4092 (Ci jaU)) (F (a5 4092 (Ci jeP)) (F (a5 4092 (Ci jaA)) (F (a5 4092 (Ci jhx)) (F (a5 4092 (Ci jaS)) (F (a5 4092 (Ci jgx)) (F (a5 4092 (Ci jbM)) (F (a5 4092 (Ci jaN)) (F (a5 4092 (Ci jaO)) (F (a5 4092 (Ci jbI)) (F (a5 4092 (Ci jjs)) (F (a5 4092 (Ci jeo)) (F (a5 4092 (Ci jaR)) (F (a5 4092 (Ci jdh)) a6)))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))) (zo jaa jvV)
def jaw:ZZ:=⟨jxu,5382342720,51539870976,jwk,0x820,0x8e3,9⟩
abbrev jiw:List (Nat×Nat):=[(jwI,6),(jyj,6)]
theorem jtO:zc jaw jiw=true:=by decide +kernel
abbrev jeT:=zm (zr jaw jiw (B 2044))
abbrev jce:=zk jaw 8 jeT
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem jkR:jeT.all (fun s=>!r9 jaw.t s.2.ws)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem jkT:(jce.take 7).all (zt jaw 8)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem jkU:((jce.drop 7).take 14).all (zt jaw 8)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem jkV:(jce.drop 21).all (zt jaw 8)=true:=by decide +kernel
set_option maxRecDepth 100000 in
theorem jkS:jce.all (zt jaw 8)=true:=Bh jkT (m9 jkU jkV)
set_option maxRecDepth 100000 in
theorem jtQ:jeT.all (zt jaw 9)=true:=ze jaw 6 jeT jkR jkS
theorem jtR:U jxu (B 2044) 9:=e1 (A:=(B 2044)) (lanes:=jiw) jtO (F (a5 2044 (Ci jbk)) (F (a5 2044 (Ci jdo)) a6)) (zo jaw jtQ)
theorem jtP:g0 jxu 9 13 (B 2044)=true:=by decide +kernel
theorem jtN:Z b8 (B 2044) 13 (B 2044):=g5 zb zd jtP jtR
def jac:ZZ:=⟨68719476735,14662990051,jAj,jyU,jyi,0x9249238e38e38e49239239239649649249249238e48e48e39238e39238e38e38e38e38e48a28a28a28e38a28a28a38a28a28618a28a28a0821861861,13⟩
abbrev jix:List (Nat×Nat):=[(jyS,12),(jyR,12),(jyN,12),(jyK,12),(jyJ,12),(jwh,13),(jxE,13),(jwj,11),(jwV,11),(jxQ,11),(jAi,11),(jxI,11),(jwc,12),(jwd,12),(jzU,11),(jxD,11),(jyE,11),(jxC,11),(jxN,10),(jyD,11),(jwN,11),(jyB,11),(jwL,11),(jxJ,11),(jxO,10),(jxM,10),(jzS,11),(jxv,11),(jyH,11),(jxG,11),(jAh,11),(jyT,11),(jxK,9),(jwP,10),(jyA,10),(jwK,10),(jyz,10),(jwH,10),(jyG,10),(jwu,10),(jyF,10),(jwR,10),(jwm,10),(jyO,9),(jwQ,10),(jyC,10),(jwM,10),(jyQ,9),(jxx,10),(jwO,10),(jwi,9),(jxB,10),(jwT,9),(jxF,10),(jwt,10),(460175040,9),(jxq,9),(jwl,9),(jwg,9),(jyp,9),(jzN,9),(jxH,8),(jws,9),(jAc,8),(jxP,10),(jyM,9),(jxg,10),(jyv,9),(jxk,10),(jyP,9),(jwU,9),(jwF,10),(jyy,10),(jwE,10),(jyx,10),(jwC,10),(jxR,10),(55630049331,9),(jyu,9),(jAg,9)]
theorem juh:zc jac jix=true:=by decide +kernel
abbrev jeU:=zm (zs jac jix (B 3068))
abbrev jaf:=zk jac 12 jeU
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem jkW:jeU.all (fun s=>!r9 jac.t s.2.ws)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem jkY:(jaf.take 1).all (zt jac 12)=true:=by decide +kernel
abbrev jbz:=zk jac 11 ((jaf.drop 1).take 3)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem jla:((jaf.drop 1).take 3).all (fun s=>!r9 jac.t s.2.ws)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem jlc:(jbz.take 13).all (zt jac 11)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem jld:((jbz.drop 13).take 16).all (zt jac 11)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem jle:((jbz.drop 29).take 20).all (zt jac 11)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem jlf:(jbz.drop 49).all (zt jac 11)=true:=by decide +kernel
set_option maxRecDepth 100000 in
theorem jlb:jbz.all (zt jac 11)=true:=Bh jlc (m9 jld (m9 jle jlf))
set_option maxRecDepth 100000 in
theorem jkZ:((jaf.drop 1).take 3).all (zt jac 12)=true:=ze jac 9 ((jaf.drop 1).take 3) jla jlb
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem jlg:((jaf.drop 4).take 3).all (zt jac 12)=true:=by decide +kernel
abbrev jay:=zk jac 11 ((jaf.drop 7).take 3)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem jlj:((jaf.drop 7).take 3).all (fun s=>!r9 jac.t s.2.ws)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem jll:(jay.take 5).all (zt jac 11)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem jlm:((jay.drop 5).take 9).all (zt jac 11)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem jln:((jay.drop 14).take 6).all (zt jac 11)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem jlo:((jay.drop 20).take 9).all (zt jac 11)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem jlp:((jay.drop 29).take 10).all (zt jac 11)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem jlq:((jay.drop 39).take 6).all (zt jac 11)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem jlr:((jay.drop 45).take 8).all (zt jac 11)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem jls:((jay.drop 53).take 7).all (zt jac 11)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem jlt:(jay.drop 60).all (zt jac 11)=true:=by decide +kernel
set_option maxRecDepth 100000 in
theorem jlk:jay.all (zt jac 11)=true:=Bh jll (m9 jlm (m9 jln (m9 jlo (m9 jlp (m9 jlq (m9 jlr (m9 jls jlt)))))))
set_option maxRecDepth 100000 in
theorem jli:((jaf.drop 7).take 3).all (zt jac 12)=true:=ze jac 9 ((jaf.drop 7).take 3) jlj jlk
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem jlu:((jaf.drop 10).take 1).all (zt jac 12)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem jlv:((jaf.drop 11).take 1).all (zt jac 12)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem jlw:((jaf.drop 12).take 1).all (zt jac 12)=true:=by decide +kernel
abbrev jao:=zk jac 11 ((jaf.drop 13).take 6)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem jly:((jaf.drop 13).take 6).all (fun s=>!r9 jac.t s.2.ws)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem jlB:(jao.take 6).all (zt jac 11)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem jlC:((jao.drop 6).take 24).all (zt jac 11)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem jlD:((jao.drop 30).take 10).all (zt jac 11)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem jlE:((jao.drop 40).take 11).all (zt jac 11)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem jlF:((jao.drop 51).take 18).all (zt jac 11)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem jlG:((jao.drop 69).take 4).all (zt jac 11)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem jlH:((jao.drop 73).take 4).all (zt jac 11)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem jlI:((jao.drop 77).take 7).all (zt jac 11)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem jlJ:((jao.drop 84).take 7).all (zt jac 11)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem jlK:((jao.drop 91).take 6).all (zt jac 11)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem jlL:((jao.drop 97).take 7).all (zt jac 11)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem jlM:(jao.drop 104).all (zt jac 11)=true:=by decide +kernel
set_option maxRecDepth 100000 in
theorem jlz:jao.all (zt jac 11)=true:=Bh jlB (m9 jlC (m9 jlD (m9 jlE (m9 jlF (m9 jlG (m9 jlH (m9 jlI (m9 jlJ (m9 jlK (m9 jlL jlM))))))))))
set_option maxRecDepth 100000 in
theorem jlx:((jaf.drop 13).take 6).all (zt jac 12)=true:=ze jac 9 ((jaf.drop 13).take 6) jly jlz
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem jlN:((jaf.drop 19).take 3).all (zt jac 12)=true:=by decide +kernel
abbrev jaI:=zk jac 11 ((jaf.drop 22).take 3)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem jlP:((jaf.drop 22).take 3).all (fun s=>!r9 jac.t s.2.ws)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem jlR:(jaI.take 8).all (zt jac 11)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem jlT:((jaI.drop 8).take 14).all (zt jac 11)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem jlU:((jaI.drop 22).take 9).all (zt jac 11)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem jlV:((jaI.drop 31).take 7).all (zt jac 11)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem jlW:((jaI.drop 38).take 5).all (zt jac 11)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem jlX:((jaI.drop 43).take 14).all (zt jac 11)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem jlY:(jaI.drop 57).all (zt jac 11)=true:=by decide +kernel
set_option maxRecDepth 100000 in
theorem jlQ:jaI.all (zt jac 11)=true:=Bh jlR (m9 jlT (m9 jlU (m9 jlV (m9 jlW (m9 jlX jlY)))))
set_option maxRecDepth 100000 in
theorem jlO:((jaf.drop 22).take 3).all (zt jac 12)=true:=ze jac 9 ((jaf.drop 22).take 3) jlP jlQ
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem jlZ:((jaf.drop 25).take 3).all (zt jac 12)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem jma:((jaf.drop 28).take 1).all (zt jac 12)=true:=by decide +kernel
abbrev jaY:=zk jac 11 ((jaf.drop 29).take 2)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem jmc:((jaf.drop 29).take 2).all (fun s=>!r9 jac.t s.2.ws)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem jme:(jaY.take 7).all (zt jac 11)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem jmf:((jaY.drop 7).take 3).all (zt jac 11)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem jmg:((jaY.drop 10).take 11).all (zt jac 11)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem jmh:((jaY.drop 21).take 6).all (zt jac 11)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem jmi:(jaY.drop 27).all (zt jac 11)=true:=by decide +kernel
set_option maxRecDepth 100000 in
theorem jmd:jaY.all (zt jac 11)=true:=Bh jme (m9 jmf (m9 jmg (m9 jmh jmi)))
set_option maxRecDepth 100000 in
theorem jmb:((jaf.drop 29).take 2).all (zt jac 12)=true:=ze jac 9 ((jaf.drop 29).take 2) jmc jmd
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem jmj:((jaf.drop 31).take 1).all (zt jac 12)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem jml:(jaf.drop 32).all (zt jac 12)=true:=by decide +kernel
set_option maxRecDepth 100000 in
theorem jkX:jaf.all (zt jac 12)=true:=Bh jkY (m9 jkZ (m9 jlg (m9 jli (m9 jlu (m9 jlv (m9 jlw (m9 jlx (m9 jlN (m9 jlO (m9 jlZ (m9 jma (m9 jmb (m9 jmj jml)))))))))))))
set_option maxRecDepth 100000 in
theorem jui:jeU.all (zt jac 13)=true:=ze jac 10 jeU jkW jkX
set_option maxRecDepth 100000 in
theorem jug:Z b8 (B 3068) 13 (B 3068):=F9 (A:=(B 3068)) (lanes:=jix) juh (F (a5 3068 (Ci jfv)) (F (a5 3068 (Ci jfs)) (F (a5 3068 (Ci jfi)) (F (a5 3068 (Ci jim)) (F (a5 3068 (Ci jij)) (F (a5 3068 (Ci jaG)) (F (a5 3068 (Ci jbW)) (F (a5 3068 (Ci jca)) (F (a5 3068 (Ci jcc)) (F (a5 3068 (Ci jbB)) (F (a5 3068 (Ci jfA)) (F (a5 3068 (Ci jeI)) (F (a5 3068 (Ci jad)) (F (a5 3068 (Ci jau)) (F (a5 3068 (Ci jhT)) (F (a5 3068 (Ci jbV)) (F (a5 3068 (Ci jew)) (F (a5 3068 (Ci jbU)) (F (a5 3068 (Ci jcj)) (F (a5 3068 (Ci jev)) (F (a5 3068 (Ci jbr)) (F (a5 3068 (Ci jet)) (F (a5 3068 (Ci jbp)) (F (a5 3068 (Ci jeL)) (F (a5 3068 (Ci jcp)) (F (a5 3068 (Ci jch)) (F (a5 3068 (Ci jhR)) (F (a5 3068 (Ci jbP)) (F (a5 3068 (Ci jeA)) (F (a5 3068 (Ci jbY)) (F (a5 3068 (Ci jfz)) (F (a5 3068 (Ci jcz)) (F (a5 3068 (Ci jcb)) (F (a5 3068 (Ci jbs)) (F (a5 3068 (Ci jes)) (F (a5 3068 (Ci jbo)) (F (a5 3068 (Ci jer)) (F (a5 3068 (Ci jaE)) (F (a5 3068 (Ci jey)) (F (a5 3068 (Ci jaW)) (F (a5 3068 (Ci jex)) (F (a5 3068 (Ci jbt)) (F (a5 3068 (Ci jaX)) (F (a5 3068 (Ci jfl)) (F (a5 3068 (Ci jaV)) (F (a5 3068 (Ci jeu)) (F (a5 3068 (Ci jbq)) (F (a5 3068 (Ci jfq)) (F (a5 3068 (Ci jdR)) (F (a5 3068 (Ci jbT)) (F (a5 3068 (Ci jaP)) (F (a5 3068 (Ci jbS)) (F (a5 3068 (Ci jbZ)) (F (a5 3068 (Ci jbX)) (F (a5 3068 (Ci jaU)) (F (a5 3068 (Ci jhx)) (F (a5 3068 (Ci jbM)) (F (a5 3068 (Ci jaN)) (F (a5 3068 (Ci jaO)) (F (a5 3068 (Ci jdA)) (F (a5 3068 (Ci jhs)) (F (a5 3068 (Ci jeC)) (F (a5 3068 (Ci jbm)) (F (a5 3068 (Ci jip)) (F (a5 3068 (Ci jcs)) (F (a5 3068 (Ci jcl)) (F (a5 3068 (Ci jbe)) (F (a5 3068 (Ci jhK)) (F (a5 3068 (Ci jbJ)) (F (a5 3068 (Ci jcr)) (F (a5 3068 (Ci jbw)) (F (a5 3068 (Ci jbg)) (F (a5 3068 (Ci jeq)) (F (a5 3068 (Ci jbf)) (F (a5 3068 (Ci jep)) (F (a5 3068 (Ci jaM)) (F (a5 3068 (Ci jcx)) (F (a5 3068 (Ci jjp)) (F (a5 3068 (Ci jei)) (F (a5 3068 (Ci jff)) a6)))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))) (zo jac jui)
def jar:ZZ:=⟨jwj,13556213922,jAb,jAx,0x820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820,0xa279e79e79e79e79e69e79a69669659659a69249279e59659659659649249249249249249238e39239238a38a28a18628a1,11⟩
abbrev jiy:List (Nat×Nat):=[(jwm,10),(jwi,9),(jwT,9),(jxF,10),(jwt,10),(jwg,9),(jyw,9),(jwo,9),(jxH,8),(jws,9),(jwS,8),(jzX,7),(jwz,8),(jzW,7),(jwn,8),(jyI,8),(jxt,8),(jwB,7),(973319808,7),(jxw,7),(jys,7),(jyb,7),(jwf,7),(jyL,7),(63250104378,7),(jwJ,7),(jxs,7),(jzZ,7),(jAa,7),(436315776,6),(jxZ,6),(jzg,6),(jxp,6),(jxX,6),(jwA,6),(jxW,6),(jwr,6),(167772810,4),(jzV,4),(jxb,7),(jya,7),(jzY,7),(704817792,5),(jxo,5),(jzF,6),(jwY,6),(jww,6),(jwx,6),(jzD,5),(jyr,6),(10905232000,5),(jzl,5),(704645760,4),(10905191040,4),(jzm,5),(jwW,4),(jwX,4),(10905231360,4),(jzE,4),(jzz,4),(jze,4),(jxS,4),(jwv,4),(jzb,4),(jza,4),(jzf,3)]
theorem juy:zc jar jiy=true:=by decide +kernel
abbrev jeV:=zm (zr jar jiy (B 3580))
abbrev jbA:=zk jar 10 jeV
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem jmm:jeV.all (fun s=>!r9 jar.t s.2.ws)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem jmo:(jbA.take 12).all (zt jar 10)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem jmp:((jbA.drop 12).take 13).all (zt jar 10)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem jmq:((jbA.drop 25).take 9).all (zt jar 10)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem jmr:(jbA.drop 34).all (zt jar 10)=true:=by decide +kernel
set_option maxRecDepth 100000 in
theorem jmn:jbA.all (zt jar 10)=true:=Bh jmo (m9 jmp (m9 jmq jmr))
set_option maxRecDepth 100000 in
theorem juA:jeV.all (zt jar 11)=true:=ze jar 8 jeV jmm jmn
theorem juB:U jwj (B 3580) 11:=e1 (A:=(B 3580)) (lanes:=jiy) juy (F (a5 3580 (Ci jaX)) (F (a5 3580 (Ci jaP)) (F (a5 3580 (Ci jbZ)) (F (a5 3580 (Ci jbX)) (F (a5 3580 (Ci jaU)) (F (a5 3580 (Ci jaO)) (F (a5 3580 (Ci jeo)) (F (a5 3580 (Ci jaR)) (F (a5 3580 (Ci jeC)) (F (a5 3580 (Ci jbm)) (F (a5 3580 (Ci jbv)) (F (a5 3580 (Ci jhX)) (F (a5 3580 (Ci jbb)) (F (a5 3580 (Ci jhW)) (F (a5 3580 (Ci jaQ)) (F (a5 3580 (Ci jid)) (F (a5 3580 (Ci jdC)) (F (a5 3580 (Ci jbd)) (F (a5 3580 (Ci jha)) (F (a5 3580 (Ci jbQ)) (F (a5 3580 (Ci jdL)) (F (a5 3580 (Ci jcS)) (F (a5 3580 (Ci jaz)) (F (a5 3580 (Ci jeO)) (F (a5 3580 (Ci jjo)) (F (a5 3580 (Ci jaF)) (F (a5 3580 (Ci jbO)) (F (a5 3580 (Ci jic)) (F (a5 3580 (Ci jif)) (F (a5 3580 (Ci jgZ)) (F (a5 3580 (Ci jcO)) (F (a5 3580 (Ci jfL)) (F (a5 3580 (Ci jbL)) (F (a5 3580 (Ci jcH)) (F (a5 3580 (Ci jbc)) (F (a5 3580 (Ci jcG)) (F (a5 3580 (Ci jaT)) (F (a5 3580 (Ci jjq)) (F (a5 3580 (Ci jhV)) (F (a5 3580 (Ci jbE)) (F (a5 3580 (Ci jaq)) (F (a5 3580 (Ci jib)) (F (a5 3580 (Ci jfY)) (F (a5 3580 (Ci jbK)) (F (a5 3580 (Ci jhe)) (F (a5 3580 (Ci jaL)) (F (a5 3580 (Ci jaj)) (F (a5 3580 (Ci jat)) (F (a5 3580 (Ci jgX)) (F (a5 3580 (Ci jdJ)) (F (a5 3580 (Ci jiM)) (F (a5 3580 (Ci jfV)) (F (a5 3580 (Ci jiH)) (F (a5 3580 (Ci jjf)) (F (a5 3580 (Ci jfW)) (F (a5 3580 (Ci jam)) (F (a5 3580 (Ci jbC)) (F (a5 3580 (Ci jiL)) (F (a5 3580 (Ci jhb)) (F (a5 3580 (Ci jgK)) (F (a5 3580 (Ci jfI)) (F (a5 3580 (Ci jcM)) (F (a5 3580 (Ci jas)) (F (a5 3580 (Ci jfD)) (F (a5 3580 (Ci jfC)) (F (a5 3580 (Ci jiI)) a6)))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))) (zo jar juA)
theorem juz:g0 jwj 11 13 (B 3580)=true:=by decide +kernel
theorem jux:Z b8 (B 3580) 13 (B 3580):=g5 zb zd juz juB
def jab:ZZ:=⟨68719476735,14662990051,jAj,jyU,jyi,0x8e49248e48e38a29659a49649249249249249248e39239238e38e38e39238e38e38e38e38e48a28a28a28e28a28a28e28a28a18e28a1862820861861,13⟩
abbrev jiz:List (Nat×Nat):=[(jyS,12),(jyN,12),(jyK,12),(jyJ,12),(jwh,13),(jxE,13),(jxI,11),(jwc,12),(jwd,12),(jwj,11),(jxJ,11),(jwm,10),(jyR,12),(jxQ,11),(jAi,11),(jzU,11),(jxD,11),(jxN,10),(jyD,11),(jwN,11),(jyB,11),(jwL,11),(jwV,11),(jxM,10),(jzS,11),(jxv,11),(jyH,11),(jxG,11),(jAh,11),(jyT,11),(jyM,9),(jxg,10),(jyA,10),(jwK,10),(jyz,10),(jwH,10),(jyG,10),(jwu,10),(jyF,10),(jwR,10),(jxk,10),(jwU,9),(jwF,10),(jyy,10),(jwE,10),(jyx,10),(jwC,10),(jxR,10),(jwQ,10),(jwi,9),(jxB,10),(jwT,9),(jxF,10),(jwt,10),(jxL,9),(jwD,9),(jwp,9),(jzu,9),(jwl,9),(jwg,9),(jxj,9),(jyw,9),(jwo,9),(jyf,9),(jzq,9),(jwS,8),(jwZ,9),(jzX,7),(jwz,8),(jwn,8),(jyE,11),(jxC,11),(jxP,10),(jxO,10),(jxK,9),(jwP,10),(jyv,9),(jyP,9),(jyh,9),(jzd,10)]
theorem juR:zc jab jiz=true:=by decide +kernel
abbrev jeW:=zm (zs jab jiz (B 3836))
abbrev jai:=zk jab 12 jeW
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem jms:jeW.all (fun s=>!r9 jab.t s.2.ws)=true:=by decide +kernel
abbrev jaJ:=zk jab 11 (jai.take 4)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem jmv:(jai.take 4).all (fun s=>!r9 jab.t s.2.ws)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem jmx:(jaJ.take 14).all (zt jab 11)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem jmy:((jaJ.drop 14).take 15).all (zt jab 11)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem jmz:((jaJ.drop 29).take 12).all (zt jab 11)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem jmA:((jaJ.drop 41).take 10).all (zt jab 11)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem jmB:((jaJ.drop 51).take 15).all (zt jab 11)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem jmC:((jaJ.drop 66).take 14).all (zt jab 11)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem jmD:(jaJ.drop 80).all (zt jab 11)=true:=by decide +kernel
set_option maxRecDepth 100000 in
theorem jmw:jaJ.all (zt jab 11)=true:=Bh jmx (m9 jmy (m9 jmz (m9 jmA (m9 jmB (m9 jmC jmD)))))
set_option maxRecDepth 100000 in
theorem jmu:(jai.take 4).all (zt jab 12)=true:=ze jab 9 (jai.take 4) jmv jmw
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem jmF:((jai.drop 4).take 3).all (zt jab 12)=true:=by decide +kernel
abbrev jag:=zk jab 11 ((jai.drop 7).take 12)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem jmH:((jai.drop 7).take 12).all (fun s=>!r9 jab.t s.2.ws)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem jmJ:(jag.take 7).all (zt jab 11)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem jmK:((jag.drop 7).take 10).all (zt jab 11)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem jmL:((jag.drop 17).take 10).all (zt jab 11)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem jmM:((jag.drop 27).take 13).all (zt jab 11)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem jmN:((jag.drop 40).take 2).all (zt jab 11)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem jmO:((jag.drop 42).take 4).all (zt jab 11)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem jmP:((jag.drop 46).take 2).all (zt jab 11)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem jmQ:((jag.drop 48).take 6).all (zt jab 11)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem jmR:((jag.drop 54).take 5).all (zt jab 11)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem jmS:((jag.drop 59).take 5).all (zt jab 11)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem jmT:((jag.drop 64).take 14).all (zt jab 11)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem jmU:((jag.drop 78).take 13).all (zt jab 11)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem jmV:((jag.drop 91).take 20).all (zt jab 11)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem jmX:((jag.drop 111).take 5).all (zt jab 11)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem jmY:((jag.drop 116).take 26).all (zt jab 11)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem jmZ:((jag.drop 142).take 10).all (zt jab 11)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem jna:((jag.drop 152).take 12).all (zt jab 11)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem jnb:((jag.drop 164).take 16).all (zt jab 11)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem jnc:((jag.drop 180).take 2).all (zt jab 11)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem jnd:((jag.drop 182).take 4).all (zt jab 11)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem jne:((jag.drop 186).take 1).all (zt jab 11)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem jnf:((jag.drop 187).take 1).all (zt jab 11)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem jng:((jag.drop 188).take 1).all (zt jab 11)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem jnh:((jag.drop 189).take 6).all (zt jab 11)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem jni:((jag.drop 195).take 6).all (zt jab 11)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem jnj:((jag.drop 201).take 5).all (zt jab 11)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem jnk:((jag.drop 206).take 3).all (zt jab 11)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem jnl:((jag.drop 209).take 5).all (zt jab 11)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem jnm:((jag.drop 214).take 3).all (zt jab 11)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem jno:(jag.drop 217).all (zt jab 11)=true:=by decide +kernel
set_option maxRecDepth 100000 in
theorem jmI:jag.all (zt jab 11)=true:=Bh jmJ (m9 jmK (m9 jmL (m9 jmM (m9 jmN (m9 jmO (m9 jmP (m9 jmQ (m9 jmR (m9 jmS (m9 jmT (m9 jmU (m9 jmV (m9 jmX (m9 jmY (m9 jmZ (m9 jna (m9 jnb (m9 jnc (m9 jnd (m9 jne (m9 jnf (m9 jng (m9 jnh (m9 jni (m9 jnj (m9 jnk (m9 jnl (m9 jnm jno))))))))))))))))))))))))))))
set_option maxRecDepth 100000 in
theorem jmG:((jai.drop 7).take 12).all (zt jab 12)=true:=ze jab 9 ((jai.drop 7).take 12) jmH jmI
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem jnp:((jai.drop 19).take 3).all (zt jab 12)=true:=by decide +kernel
abbrev jaD:=zk jab 11 ((jai.drop 22).take 4)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem jnr:((jai.drop 22).take 4).all (fun s=>!r9 jab.t s.2.ws)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem jnt:(jaD.take 7).all (zt jab 11)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem jnu:((jaD.drop 7).take 14).all (zt jab 11)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem jnv:((jaD.drop 21).take 14).all (zt jab 11)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem jnw:((jaD.drop 35).take 12).all (zt jab 11)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem jnx:((jaD.drop 47).take 7).all (zt jab 11)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem jny:((jaD.drop 54).take 11).all (zt jab 11)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem jnz:((jaD.drop 65).take 10).all (zt jab 11)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem jnA:(jaD.drop 75).all (zt jab 11)=true:=by decide +kernel
set_option maxRecDepth 100000 in
theorem jns:jaD.all (zt jab 11)=true:=Bh jnt (m9 jnu (m9 jnv (m9 jnw (m9 jnx (m9 jny (m9 jnz jnA))))))
set_option maxRecDepth 100000 in
theorem jnq:((jai.drop 22).take 4).all (zt jab 12)=true:=ze jab 9 ((jai.drop 22).take 4) jnr jns
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem jnB:((jai.drop 26).take 4).all (zt jab 12)=true:=by decide +kernel
abbrev jaK:=zk jab 11 ((jai.drop 30).take 2)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem jnD:((jai.drop 30).take 2).all (fun s=>!r9 jab.t s.2.ws)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem jnF:(jaK.take 9).all (zt jab 11)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem jnH:((jaK.drop 9).take 6).all (zt jab 11)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem jnI:((jaK.drop 15).take 7).all (zt jab 11)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem jnJ:((jaK.drop 22).take 1).all (zt jab 11)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem jnK:((jaK.drop 23).take 4).all (zt jab 11)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem jnL:((jaK.drop 27).take 6).all (zt jab 11)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem jnM:(jaK.drop 33).all (zt jab 11)=true:=by decide +kernel
set_option maxRecDepth 100000 in
theorem jnE:jaK.all (zt jab 11)=true:=Bh jnF (m9 jnH (m9 jnI (m9 jnJ (m9 jnK (m9 jnL jnM)))))
set_option maxRecDepth 100000 in
theorem jnC:((jai.drop 30).take 2).all (zt jab 12)=true:=ze jab 9 ((jai.drop 30).take 2) jnD jnE
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem jnN:(jai.drop 32).all (zt jab 12)=true:=by decide +kernel
set_option maxRecDepth 100000 in
theorem jmt:jai.all (zt jab 12)=true:=Bh jmu (m9 jmF (m9 jmG (m9 jnp (m9 jnq (m9 jnB (m9 jnC jnN))))))
set_option maxRecDepth 100000 in
theorem juS:jeW.all (zt jab 13)=true:=ze jab 10 jeW jms jmt
set_option maxRecDepth 100000 in
theorem juQ:Z b8 (B 3836) 13 (B 3836):=F9 (A:=(B 3836)) (lanes:=jiz) juR (F (a5 3836 (Ci jfv)) (F (a5 3836 (Ci jfi)) (F (a5 3836 (Ci jim)) (F (a5 3836 (Ci jij)) (F (a5 3836 (Ci jaG)) (F (a5 3836 (Ci jbW)) (F (a5 3836 (Ci jeI)) (F (a5 3836 (Ci jad)) (F (a5 3836 (Ci jau)) (F (a5 3836 (Ci jca)) (F (a5 3836 (Ci jeL)) (F (a5 3836 (Ci jaX)) (F (a5 3836 (Ci jfs)) (F (a5 3836 (Ci jbB)) (F (a5 3836 (Ci jfA)) (F (a5 3836 (Ci jhT)) (F (a5 3836 (Ci jbV)) (F (a5 3836 (Ci jcj)) (F (a5 3836 (Ci jev)) (F (a5 3836 (Ci jbr)) (F (a5 3836 (Ci jet)) (F (a5 3836 (Ci jbp)) (F (a5 3836 (Ci jcc)) (F (a5 3836 (Ci jch)) (F (a5 3836 (Ci jhR)) (F (a5 3836 (Ci jbP)) (F (a5 3836 (Ci jeA)) (F (a5 3836 (Ci jbY)) (F (a5 3836 (Ci jfz)) (F (a5 3836 (Ci jcz)) (F (a5 3836 (Ci jcl)) (F (a5 3836 (Ci jbe)) (F (a5 3836 (Ci jes)) (F (a5 3836 (Ci jbo)) (F (a5 3836 (Ci jer)) (F (a5 3836 (Ci jaE)) (F (a5 3836 (Ci jey)) (F (a5 3836 (Ci jaW)) (F (a5 3836 (Ci jex)) (F (a5 3836 (Ci jbt)) (F (a5 3836 (Ci jbJ)) (F (a5 3836 (Ci jbw)) (F (a5 3836 (Ci jbg)) (F (a5 3836 (Ci jeq)) (F (a5 3836 (Ci jbf)) (F (a5 3836 (Ci jep)) (F (a5 3836 (Ci jaM)) (F (a5 3836 (Ci jcx)) (F (a5 3836 (Ci jaV)) (F (a5 3836 (Ci jaP)) (F (a5 3836 (Ci jbS)) (F (a5 3836 (Ci jbZ)) (F (a5 3836 (Ci jbX)) (F (a5 3836 (Ci jaU)) (F (a5 3836 (Ci jeP)) (F (a5 3836 (Ci jaA)) (F (a5 3836 (Ci jaS)) (F (a5 3836 (Ci jgx)) (F (a5 3836 (Ci jaN)) (F (a5 3836 (Ci jaO)) (F (a5 3836 (Ci jbI)) (F (a5 3836 (Ci jeo)) (F (a5 3836 (Ci jaR)) (F (a5 3836 (Ci jdh)) (F (a5 3836 (Ci jgr)) (F (a5 3836 (Ci jbv)) (F (a5 3836 (Ci jbD)) (F (a5 3836 (Ci jhX)) (F (a5 3836 (Ci jbb)) (F (a5 3836 (Ci jaQ)) (F (a5 3836 (Ci jew)) (F (a5 3836 (Ci jbU)) (F (a5 3836 (Ci jcs)) (F (a5 3836 (Ci jcp)) (F (a5 3836 (Ci jcb)) (F (a5 3836 (Ci jbs)) (F (a5 3836 (Ci jhK)) (F (a5 3836 (Ci jcr)) (F (a5 3836 (Ci jbj)) (F (a5 3836 (Ci jcE)) a6)))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))) (zo jab juS)
def jax:ZZ:=⟨jxe,154665152,100926208,jwk,0x20,0x23,9⟩
abbrev jiA:List (Nat×Nat):=[(187433664,6)]
theorem jvi:zc jax jiA=true:=by decide +kernel
abbrev jeX:=zm (zr jax jiA (B 3964))
abbrev jcf:=zk jax 8 jeX
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem jnO:jeX.all (fun s=>!r9 jax.t s.2.ws)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem jnQ:(jcf.take 9).all (zt jax 8)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem jnR:((jcf.drop 9).take 12).all (zt jax 8)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem jnS:(jcf.drop 21).all (zt jax 8)=true:=by decide +kernel
set_option maxRecDepth 100000 in
theorem jnP:jcf.all (zt jax 8)=true:=Bh jnQ (m9 jnR jnS)
set_option maxRecDepth 100000 in
theorem jvk:jeX.all (zt jax 9)=true:=ze jax 6 jeX jnO jnP
theorem jvl:U jxe (B 3964) 9:=e1 (A:=(B 3964)) (lanes:=jiA) jvi (F (a5 3964 (Ci jge)) a6) (zo jax jvk)
theorem jvj:g0 jxe 9 13 (B 3964)=true:=by decide +kernel
theorem jvh:Z b8 (B 3964) 13 (B 3964):=g5 zb zd jvj jvl
def jaB:ZZ:=⟨jwG,5387059392,2248409344,jwk,0x0,0x0,9⟩
abbrev jiB:List (Nat×Nat):=[]
theorem jvB:zc jaB jiB=true:=by decide +kernel
abbrev jeY:=zm (zr jaB jiB (B 4028))
abbrev jfd:=zk jaB 8 jeY
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem jnT:jeY.all (fun s=>!r9 jaB.t s.2.ws)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem jnV:(jfd.take 14).all (zt jaB 8)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem jnW:(jfd.drop 14).all (zt jaB 8)=true:=by decide +kernel
set_option maxRecDepth 100000 in
theorem jnU:jfd.all (zt jaB 8)=true:=Bh jnV jnW
set_option maxRecDepth 100000 in
theorem jvD:jeY.all (zt jaB 9)=true:=ze jaB 6 jeY jnT jnU
theorem jvE:U jwG (B 4028) 9:=e1 (A:=(B 4028)) (lanes:=jiB) jvB a6 (zo jaB jvD)
theorem jvC:g0 jwG 9 13 (B 4028)=true:=by decide +kernel
theorem jvA:Z b8 (B 4028) 13 (B 4028):=g5 zb zd jvC jvE
abbrev zy:List Nat:=[4095,2047,3071,3583,3839,3967,4031,4063,4079,4087,4091,4093,4094,2015,2031,2039,2043,2045,2046,3039,3055,3063,3067,3069,3070,3551,3567,3575,3579,3581,3582,3807,3823,3831,3835,3837,3838,3935,3951,3959,3963,3965,3966,3999,4015,4023,4027,4029,4030,4092,2044,3068,3580,3836,3964,4028]
theorem zf:d6 b8 f8 jAj jyU 0 0 13 []=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ztop:(u0 jyU 0 0 13 [] b8 (k5 b8 f8 [] a3)).all (fun s=>zy.any (fun m=>s.ws.map J.tt==B m))=true:=by decide +kernel
set_option maxRecDepth 100000 in
theorem Sy:c9 b8 13:=Sw zf zb ztop (F jwa (F jtW (F jun (F juG (F juX (F jvq (F jvJ (F jvL (F jvN (F jvP (F jvR (F jvW (F jvY (F jtF (F jtH (F jtJ (F jtL (F jtS (F jtU (F jtY (F jua (F juc (F jue (F juj (F jul (F jup (F jur (F jut (F juv (F juC (F juE (F juI (F juK (F juM (F juO (F juT (F juV (F juZ (F jvb (F jvd (F jvf (F jvm (F jvo (F jvs (F jvu (F jvw (F jvy (F jvF (F jvH (F jvT (F jtN (F jug (F jux (F juQ (F jvh (F jvA a6))))))))))))))))))))))))))))))))))))))))))))))))))))))))
theorem refute_core (C:Circuit) (hF:∀ g ∈ C.gates,W5 g)
  (hN:PEqualNP.NotBracket.notCount C ≤ 1) (hs:C.size ≤ 13)
  (hrep:PEqualNP.Represents.Represents (fun (u:Fin 6) (v:Fin 6)=>(14662990051:ℕ).testBit (6*u.val+v.val)) C):False:=by
 have hinv:∀ i,j0 b8 (Av b8) (f9 w9 i):=by
  intro i;by_cases h:i < 12
  . have hm:=List.all_eq_true.mp Ue i (List.mem_range.mpr h)
    simp only [Bool.or_eq_true,Nat.beq_eq,List.contains_iff_mem] at hm
    rcases hm with (h0 | h1) | hmem
    . exact Or.inl h0
    . exact Or.inr (Or.inl h1)
    . by_cases hx0:f9 w9 i=0
      . exact Or.inl hx0
      . by_cases hx1:f9 w9 i=b8
        . exact Or.inr (Or.inl hx1)
        . obtain ⟨u,hu,heq⟩:=List.mem_map.mp hmem
          exact Or.inr (Or.inr (Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr (List.mem_map.mpr ⟨u,hu,heq⟩),hx0,hx1⟩))
  . exact Or.inl (Tc Dk (Nat.le_of_not_lt h))
 have hfin:f9 (H9 C.gates w9) C.output=f8:=by
  rw [← Ud,f9,Tl,List.map_map]
  congr 1;unfold w9;rw [List.map_map]
  apply List.map_congr_left;intro p _;exact hrep p.1 p.2
 have hb:=M8 (nu2:=1) (Tm C.gates hF G2.1 G2.2.1 12 w9 (Av b8) Dk Ur hinv C.output hfin) hs (by rw [Qe];exact hN)
 rw [← G2.2.2] at hb
 exact Sy hb
end CircP
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity in
theorem Vq (C:Circuit) (hf:FanInTwo C)
  (_:NestedCover.ReadsBack 12 C)
  (hn:PEqualNP.NotBracket.notCount C ≤ 1)
  (hr:PEqualNP.Represents.Represents (fun (u v:Fin 6) =>
   (14662990051:ℕ).testBit (6*u.val+v.val)) C):14 ≤ C.size:=by
 by_contra h
 exact PEqualNP.Outside.V_meta_124922__k14.refute_core C
  (fun g hg=>⟨(hf g hg).1,(hf g hg).2⟩) hn (by omega) hr
def W6:PEqualNP.CircuitLowerBounds.Circuit:=⟨[⟨.or,[11,3]⟩,⟨.or,[7,12]⟩,⟨.or,[7,9]⟩,⟨.and,[4,14]⟩,⟨.or,[10,13]⟩,⟨.or,[5,6]⟩,⟨.or,[17,15]⟩,⟨.and,[16,18]⟩,⟨.not,[19]⟩,⟨.or,[2,13]⟩,⟨.or,[16,8]⟩,⟨.and,[22,21]⟩,⟨.or,[18,23]⟩,⟨.and,[20,24]⟩],25⟩
 theorem Vn:PEqualNP.MetaComplexity.FanInTwo W6:=by
  intro g hg
  simp only [W6,List.mem_cons,List.not_mem_nil,or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
end PEqualNP.Outside.V_meta_124922__k14
open PEqualNP.Outside.V_meta_124922__k14 in
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.V_meta_124922__k14 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  PEqualNP.NotBracket.notCount C ≤ 1 ∧
  C.size ≤ 14 ∧
  PEqualNP.Represents.Represents (fun (i j : Fin 6) => Nat.testBit 14662990051 (6 * i.val + j.val)) C) ∧
(∀ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C →
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C →
  PEqualNP.NotBracket.notCount C ≤ 1 →
  PEqualNP.Represents.Represents (fun (i j : Fin 6) => Nat.testBit 14662990051 (6 * i.val + j.val)) C →
  14 ≤ C.size) := by
  refine ⟨⟨W6, Vn, ?_, ?_, ?_, ?_⟩, fun C hb hrb hn hr => Vq C hb hrb hn hr⟩
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack
    decide +kernel
  · unfold PEqualNP.NotBracket.notCount
    decide +kernel
  · decide +kernel
  · unfold PEqualNP.Represents.Represents
    decide +kernel
