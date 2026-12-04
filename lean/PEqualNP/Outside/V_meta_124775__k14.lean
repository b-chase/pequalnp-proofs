import PEqualNP.Defs
import PEqualNP.Defs.MetaComplexityLgpMono
import PEqualNP.Defs.NestedCoverCircuit
import PEqualNP.Defs.Represents
import PEqualNP.Defs.NotBracket
namespace PEqualNP.Outside.V_meta_124775__k14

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
lemma U3 (a b:ℕ):a<=a|||b:=Nat.left_le_or
lemma T9 (a b:ℕ):a&&&b<=a:=Nat.and_le_left
lemma Ce (a b:ℕ):a&&&b<=b:=Nat.and_le_right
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
private theorem Wc (x:J) (xs:List J) : lor (b5 xs) x.s1=b5 (x::xs):=by
 change b5 xs|||x.s1=x.s1|||b5 xs;exact Nat.or_comm _ _
private theorem Wd (x:J) (xs:List J) : lor (b3 xs) x.s0=b3 (x::xs):=by
 change b3 xs|||x.s0=x.s0|||b3 xs;exact Nat.or_comm _ _
private theorem We (e f:List J) (b:J) : lor (lor (b5 e) (b5 f)) b.s1=lor (b5 e) (b5 (b::f)):=by
 change (b5 e|||b5 f)|||b.s1=b5 e|||(b.s1|||b5 f);rw [Nat.or_assoc,Nat.or_comm (b5 f) b.s1]
private theorem Wf (e f:List J) (b:J) : lor (lor (b3 e) (b3 f)) b.s0=lor (b3 e) (b3 (b::f)):=by
 change (b3 e|||b3 f)|||b.s0=b3 e|||(b.s0|||b3 f);rw [Nat.or_assoc,Nat.or_comm (b3 f) b.s0]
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
   . right;rw [We,Wf] at h3;rw [We]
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
   . right;rw [We,Wf] at h2;rw [We]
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
   . right;rw [We,Wf] at h3;rw [We]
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
   . right;rw [We,Wf] at h2;rw [We]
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
   . right;rw [We,Wf] at h3;rw [We]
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
   . right;rw [Wc,Wd] at h2;rw [Wc]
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
   . right;rw [Wc,Wd] at h2;rw [Wc]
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
   . right;rw [Wc,Wd] at h2;rw [Wc]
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
   . right;right;rw [We] at h3;rw [We,Wf]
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
   . right;rw [We] at h3;rw [We,Wf]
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
   . right;right;rw [We] at h3;rw [We,Wf]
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
   . right;rw [We] at h3;rw [We,Wf]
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
   . right;right;rw [We] at h3;rw [We,Wf]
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
   . right;rw [Wc] at h2;rw [Wc,Wd]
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
   . right;rw [Wc] at h2;rw [Wc,Wd]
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
   . right;rw [Wc] at h2;rw [Wc,Wd]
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
 have finish (d zc:ℕ) (k:d < 64^lanes.length) (h:zc < 64^lanes.length)
   (e:∀ l < lanes.length,b7 d l<=1/\b7 d l+b7 (a.c&&&b.c) l=b7 zc l) :
   pz-d=(pz+(a.c&&&b.c))-zc:=by
  have hsub1:=k4 lanes.length pz d i k (fun l hl=>by
   have:=f l hl;have:=(e l hl).1;omega)
  have hsub2:=k4 lanes.length (pz+(a.c&&&b.c)) zc hadd.1 h (fun l hl=>by
   rw [hadd.2 l hl];have:=f l hl;have:=(e l hl).1;have:=(e l hl).2;omega)
  exact Cd lanes.length _ _ hsub1.1 hsub2.1 (fun l hl=>by
   change b7 (pz - d) l=b7 (pz+(a.c&&&b.c) - zc) l;rw [hsub1.2 l hl,hsub2.2 l hl,hadd.2 l hl]
   have:=f l hl;have:=(e l hl).1;have:=(e l hl).2;omega)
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
   exact finish d zc k h e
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
   exact finish d zc k h e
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
     have pairWitness (u v:ℕ) (aa:u≠v) (hh:insert z1 rest1={u,v}) :
       ∃ w,(w=x.tt\/w=y.tt)/\((u=z1/\v=w)\/(u=w/\v=z1)):=by
      have z:z1=u\/z1=v:=by
       have:z1 ∈ ({u,v}:Finset ℕ):=hh ▸ Finset.mem_insert_self _ _
       simpa using this
      rcases z with rfl | rfl
      . have hv:v ∈ rest1:=(Finset.mem_insert.mp (hh.symm ▸ (by simp:v ∈ ({z1,v}:Finset ℕ)))).resolve_left aa.symm
        exact ⟨v,i v (Finset.mem_union_right _ hv),Or.inl ⟨rfl,rfl⟩⟩
      . have hu:u ∈ rest1:=(Finset.mem_insert.mp (hh.symm ▸ (by simp:u ∈ ({u,z1}:Finset ℕ)))).resolve_left aa
        exact ⟨u,i u (Finset.mem_union_right _ hu),Or.inr ⟨rfl,rfl⟩⟩
     have pairStep (u v w:ℕ)
       (order:(u=z1/\v=w)\/(u=w/\v=z1))
       (hm:target=u&&&v\/target=u|||v) :
       target=z1&&&w\/target=z1|||w:=by
      rcases order with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
      . exact hm
      . rcases hm with h | h
        . left;rw [h,Nat.and_comm]
        . right;rw [h,Nat.or_comm]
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
       obtain ⟨w,hw,ab⟩:=pairWitness u v aa hs1';simp only [e5,Finset.mem_filter,Finset.mem_insert,Finset.mem_singleton] at m;have al:target=z1&&&w\/target=z1|||w:=pairStep u v w ab m.1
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
        have e:z1=M^^^a:=Finset.mem_singleton.mp (Finset.mem_filter.mp ag).1;obtain ⟨w,hw,ab⟩:=pairWitness u v aa hs1';simp only [e5,Finset.mem_filter,Finset.mem_insert,Finset.mem_singleton] at m;have al:target=z1&&&w\/target=z1|||w:=pairStep u v w ab m.1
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
def f8:ℕ:=5321848578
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
lemma Ud:u7 (Di.map (fun p=>(5321848578:ℕ).testBit (6*p.1.val+p.2.val)))=f8:=by decide +kernel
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
private theorem CtCore {M target ngoal m60 guard binit K:ℕ} {lanes:List (ℕ×ℕ)} {inpw:List J}
  {A req:List ℕ}
  (ag:w3 M target ngoal m60 guard binit K lanes inpw A=true)
  (hL:∀ p ∈ lanes,U p.1 A (p.2 - 1)) :
  ∀ (zs:List ℕ) (S:Finset ℕ),zs.length<=K->S ⊆ j7 M A->
   (∀ r ∈ req,r&&&M ∈ S)->
   l9 (e5 M) (f4 M) (f8&&&M) 1 0 zs S->
   ∃ l:List J,l ∈ inpw.sublists.filter (fun l=>I0 M req l&&u9 m60 guard binit K l) /\
    (l.map J.tt).toFinset=S /\
    l9 (e5 M) (f4 M) target 1 0 zs (l.map J.tt).toFinset /\
    j2 M target ngoal m60 guard K true 0 (binit - f1 l) l=true:=by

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
 have hj:=Cl (avM_fn:=fun M'=>j7 M' A) be bd k s K true 0
  (binit - f1 l) zs l v f ak hpor' j
 rw [<- hngoal,<- hm60,<- hguard] at hj
 exact ⟨l,ac,af,hpor',hj⟩

theorem Ct {M target ngoal m60 guard binit K:ℕ} {lanes:List (ℕ×ℕ)} {inpw:List J}
  {A req:List ℕ}
  (ag:w3 M target ngoal m60 guard binit K lanes inpw A=true)
  (hL:∀ p ∈ lanes,U p.1 A (p.2 - 1))
  (am:∀ l ∈ inpw.sublists.filter (fun l=>I0 M req l&&u9 m60 guard binit K l),
   ∀ zs:List ℕ,zs.length<=K->¬ l9 (e5 M) (f4 M) target 1 0 zs (l.map J.tt).toFinset) :
  Z M A K req:=by
 intro zs S j al ax y
 obtain ⟨l,hl,_,hp,_⟩:=CtCore ag hL zs S j al ax y
 exact am l hl zs j hp
theorem Qp {M target ngoal m60 guard binit K:ℕ} {lanes:List (ℕ×ℕ)} {inpw:List J}
  {A:List ℕ}
  (ae:w3 M target ngoal m60 guard binit K lanes inpw A=true)
  (hL:∀ p ∈ lanes,U p.1 A (p.2 - 1))
  (ac:u9 m60 guard binit K inpw=true ->
   !j2 M target ngoal m60 guard K true 0 (sub binit (f1 inpw)) inpw=true) :
  Z M A K A:=by
 intro zs S hz hS hA hp
 obtain ⟨l,hl,hEq,_,hj⟩:=CtCore ae hL zs S hz hS hA hp
 have ha:=ae
 unfold w3 at ha
 simp only [and_eq_true,Bool.not_eq_true',Nat.beq_eq,Nat.ble_eq,h9,q2,
  decide_eq_true_eq,List.all_eq_true,or_eq_true,List.contains_iff_mem] at ha
 obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨a2,k⟩,ht0_b⟩,ht1_b⟩,hngoal⟩,hm60⟩,hguard⟩,hbinit⟩,hK15⟩,hL_chk⟩,
  hnd_inpw⟩,hwf_inpw⟩,hcov_inpw⟩,hsub_inpw⟩:=ha
 have hsub:l.Sublist inpw:=List.mem_sublists.mp (List.mem_filter.mp hl).1
 have hfull:(inpw.map J.tt).toFinset=S:=by
  apply Finset.Subset.antisymm
  . intro x hx
    obtain ⟨w,hw,rfl⟩:=mem_map.mp (List.mem_toFinset.mp hx)
    obtain ⟨r,hr,he⟩:=mem_map.mp (hsub_inpw w hw)
    exact he ▸ hA r hr
  . intro x hx
    rw [← hEq] at hx
    exact List.mem_toFinset.mpr ((hsub.map J.tt).subset (List.mem_toFinset.mp hx))
 have hc:=congrArg Finset.card (hEq.trans hfull.symm)
 rw [List.toFinset_card_of_nodup (hnd_inpw.sublist (hsub.map J.tt)),
  List.toFinset_card_of_nodup hnd_inpw,List.length_map,List.length_map] at hc
 have heq:l=inpw:=hsub.eq_of_length hc
 subst l
 have hu: I0 M A inpw && u9 m60 guard binit K inpw=true:=(List.mem_filter.mp hl).2
 simp only [and_eq_true] at hu
 have h2:=ac hu.2
 change !j2 M target ngoal m60 guard K true 0 (binit - f1 inpw) inpw=true at h2
 rw [hj] at h2
 exact Bool.noConfusion h2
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
theorem d4 (w:ℕ) {M K:ℕ} {A A' req:List ℕ}
 (hA:A.all (fun a=>a==w||A'.contains a)=true) (h1:Z M A' K req) (h2:Z M A K (w::req)):Z M A K req:=Sc w hA h1 h2
theorem N {a b:Bool} (h:(a&&b)=true):a=true:=(and_eq_true a b ▸ h).1
theorem O {a b:Bool} (h:(a&&b)=true):b=true:=(and_eq_true a b ▸ h).2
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
 intro zs S hz hS hreq hp
 obtain ⟨l,hl,_,_,hj⟩:=CtCore t hL zs S hz hS hreq hp
 have hchk:=t
 unfold w3 at hchk
 simp only [and_eq_true,Bool.not_eq_true',Nat.beq_eq,Nat.ble_eq,h9,q2,
  decide_eq_true_eq,List.all_eq_true,or_eq_true,List.contains_iff_mem] at hchk
 obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hM_sub,ae⟩,ht0_b⟩,ht1_b⟩,hngoal⟩,hm60⟩,hguard⟩,hbinit⟩,hK15⟩,k⟩,
  hnd_inpw⟩,hwf_inpw⟩,hcov_inpw⟩,hsub_inpw⟩:=hchk
 let pairs:=r0 M target (List.range i1)
 have bounds:∀ p ∈ lanes,1<=p.2/\p.2<=16+K:=fun p h=>⟨(k p h).1.2,(k p h).2⟩
 have wf:∀ w ∈ inpw,d9 M pairs lanes w:=fun w h=>N1 (hwf_inpw w h)
 obtain ⟨hs,hu⟩:=List.mem_filter.mp hl
 have h:l.Sublist inpw:=List.mem_sublists.mp hs
 obtain ⟨hi,hg⟩:=and_eq_true _ _ ▸ hu
 have hq:(⟨0,binit - f1 l,l⟩:h7) ∈ u0 m60 guard binit K req M inpw:=by
  unfold u0
  rw [hm60,hguard,hbinit]
  have hb:=Bk hK15 bounds inpw [] l h
   (by simpa using hnd_inpw) (by simpa using wf)
   (by simpa using hi) (by simpa [hm60,hguard,hbinit] using hg)
  simpa [f1,c7] using hb
 have h2:=List.all_eq_true.mp ab ⟨0,binit - f1 l,l⟩ hq
 change !j2 M target ngoal m60 guard K true 0 (binit - f1 l) l=true at h2
 rw [hj] at h2
 exact Bool.noConfusion h2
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
noncomputable abbrev B3 (cell target ngoal m60 guard k:ℕ) (s:h7):Bool :=
 !j2 cell target ngoal m60 guard k true s.ls s.pz s.ws
noncomputable abbrev W4 (cell target ngoal m60 guard k:ℕ) (q:Bool×h7):Bool :=
 !j2 cell target ngoal m60 guard k q.1 q.2.ls q.2.pz q.2.ws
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

abbrev jxl:Nat:=318846163
abbrev jxm:Nat:=385971671
abbrev jxn:Nat:=906194358
abbrev jxo:Nat:=318768339
abbrev jxp:Nat:=0x20820820
abbrev jxq:Nat:=838864050
abbrev jxr:Nat:=973319866
abbrev jxs:Nat:=318846144
abbrev jxt:Nat:=302064786
abbrev jxu:Nat:=453097179
abbrev jxv:Nat:=839068850
abbrev jxw:Nat:=318844947
abbrev jxx:Nat:=0xffffffffffffffff
abbrev jxy:Nat:=25082033623
abbrev jxz:Nat:=6030807
abbrev jxA:Nat:=369188886
abbrev jxB:Nat:=369190294
abbrev jxC:Nat:=855850227
abbrev jxD:Nat:=33294251999
abbrev jxE:Nat:=922975735
abbrev jxF:Nat:=32220120990
abbrev jxG:Nat:=990101243
abbrev jxH:Nat:=28998219456
abbrev jxI:Nat:=23622321558
abbrev jxJ:Nat:=0x7fffffffffffffff
abbrev jxK:Nat:=704645802
abbrev jxL:Nat:=24702092759
abbrev jxM:Nat:=436315802
abbrev jxN:Nat:=32212379550
abbrev jxO:Nat:=654473703
abbrev jxP:Nat:=6125015
abbrev jxQ:Nat:=6817434
abbrev jxR:Nat:=5768598
abbrev jxS:Nat:=301991058
abbrev jxT:Nat:=0x7ffffffffffffffffffffffff
abbrev jxU:Nat:=973319808
abbrev jxV:Nat:=436314138
abbrev jxW:Nat:=704815146
abbrev jxX:Nat:=906194304
abbrev jxY:Nat:=0xfffffffff
abbrev jxZ:Nat:=42530402343
abbrev jya:Nat:=24702185495
abbrev jyb:Nat:=24702186967
abbrev jyc:Nat:=15036055566
abbrev jyd:Nat:=66588250046
abbrev jye:Nat:=0x820820820
abbrev jyf:Nat:=67628437438
abbrev jyg:Nat:=184550091
abbrev jyh:Nat:=7079643
abbrev jyi:Nat:=1005326075
abbrev jyj:Nat:=68719218687
abbrev jyk:Nat:=839068800
abbrev jyl:Nat:=704815104
abbrev jym:Nat:=570564642
abbrev jyn:Nat:=184595147
abbrev jyo:Nat:=587345955
abbrev jyp:Nat:=587348195
abbrev jyq:Nat:=385971648
abbrev jyr:Nat:=0xfffffffffffffffffffffffff
abbrev jys:Nat:=33294251968
abbrev jyt:Nat:=16110121935
abbrev jyu:Nat:=32220241950
abbrev jyv:Nat:=937168375
abbrev jyw:Nat:=2622090
abbrev jyx:Nat:=15032386446
abbrev jyy:Nat:=51266718703
abbrev jyz:Nat:=0x7ffffffff
abbrev jyA:Nat:=869010675
abbrev jyB:Nat:=25081939415
abbrev jyC:Nat:=25087968727
abbrev jyD:Nat:=302064768
abbrev jyE:Nat:=302063634
abbrev jyF:Nat:=0x820820820820
abbrev jyG:Nat:=67612438462
abbrev jyH:Nat:=285225986
abbrev jyI:Nat:=33620177
abbrev jyJ:Nat:=453097152
abbrev jyK:Nat:=29444126400
abbrev jyL:Nat:=29444126427
abbrev jyM:Nat:=855850176
abbrev jyN:Nat:=64340868859
abbrev jyO:Nat:=25082033600
abbrev jyP:Nat:=59978776055
abbrev jyQ:Nat:=51254590447
abbrev jyR:Nat:=33806219231
abbrev jyS:Nat:=8128479
abbrev jyT:Nat:=7190235
abbrev jyU:Nat:=8255455
abbrev jyV:Nat:=25088062935
abbrev jyW:Nat:=988286650
abbrev jyX:Nat:=63265312442
abbrev jyY:Nat:=920128950
abbrev jyZ:Nat:=50163878830
abbrev jza:Nat:=2884299
abbrev jzb:Nat:=50478189551
abbrev jzc:Nat:=16357786575
abbrev jzd:Nat:=436315776
abbrev jze:Nat:=23991509014
abbrev jzf:Nat:=15032443790
abbrev jzg:Nat:=27917395610
abbrev jzh:Nat:=64340868800
abbrev jzi:Nat:=51254587439
abbrev jzj:Nat:=721599211
abbrev jzk:Nat:=46892497643
abbrev jzl:Nat:=16357848015
abbrev jzm:Nat:=7190208
abbrev jzn:Nat:=14646775
abbrev jzo:Nat:=41886314535
abbrev jzp:Nat:=59070447095
abbrev jzq:Nat:=1005567739
abbrev jzr:Nat:=0x238a28a2
abbrev jzs:Nat:=41439723558
abbrev jzt:Nat:=58888031670
abbrev jzu:Nat:=50175934510
abbrev jzv:Nat:=32723435550
abbrev jzw:Nat:=732695275
abbrev jzx:Nat:=323747859
abbrev jzy:Nat:=323749075
abbrev jzz:Nat:=460064475
abbrev jzA:Nat:=167813770
abbrev jzB:Nat:=27917395584
abbrev jzC:Nat:=63250345600
abbrev jzD:Nat:=49392315310
abbrev jzE:Nat:=66572251070
abbrev jzF:Nat:=32715696030
abbrev jzG:Nat:=0xfffffffffffffffffffffffffffffffffffffff
abbrev jzH:Nat:=20719940800
abbrev jzI:Nat:=26843649600
abbrev jzJ:Nat:=20719939603
abbrev jzK:Nat:=7633661959
abbrev jzL:Nat:=59978772535
abbrev jzM:Nat:=788724719
abbrev jzN:Nat:=68702961663
abbrev jzO:Nat:=6555200
abbrev jzP:Nat:=8255424
abbrev jzQ:Nat:=10385895
abbrev jzR:Nat:=49404370990
abbrev jzS:Nat:=67662512127
abbrev jzT:Nat:=67628691390
abbrev jzU:Nat:=64356335355
abbrev jzV:Nat:=937393655
abbrev jzW:Nat:=59993193975
abbrev jzX:Nat:=51266911215
abbrev jzY:Nat:=33814345695
abbrev jzZ:Nat:=0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff
abbrev jAa:Nat:=49404185518
abbrev jAb:Nat:=22554084693
abbrev jAc:Nat:=436314112
abbrev jAd:Nat:=32212379520
abbrev jAe:Nat:=67612438400
abbrev jAf:Nat:=28353601562
abbrev jAg:Nat:=32715694110
abbrev jAh:Nat:=45801971754
abbrev jAi:Nat:=32212377630
abbrev jAj:Nat:=67612434494
abbrev jAk:Nat:=990101184
abbrev jAl:Nat:=38168309795
abbrev jAm:Nat:=654473664
abbrev jAn:Nat:=15711995
abbrev jAo:Nat:=63397628157
abbrev jAp:Nat:=715653162
abbrev jAq:Nat:=443023386
abbrev jAr:Nat:=23991418902
abbrev jAs:Nat:=15267266574
abbrev jAt:Nat:=596377635
abbrev jAu:Nat:=869010624
abbrev jAv:Nat:=0xffffffffffffff
abbrev jAw:Nat:=771943296
abbrev jAx:Nat:=50164064256
abbrev jAy:Nat:=41439879206
abbrev jAz:Nat:=40802344998
abbrev jAA:Nat:=49392312366
abbrev jAB:Nat:=973316096
abbrev jAC:Nat:=28353603226
abbrev jAD:Nat:=23991510422
abbrev jAE:Nat:=922975680
abbrev jAF:Nat:=15267323918
abbrev jAG:Nat:=721599168
abbrev jAH:Nat:=771754880
abbrev jAI:Nat:=45801974442
abbrev jAJ:Nat:=68719476735
abbrev jAK:Nat:=5321848578
abbrev jAL:Nat:=0x820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820
abbrev jAM:Nat:=872441090
abbrev jAN:Nat:=0x8e38a28a2
abbrev jAO:Nat:=0xc22483ce6da
abbrev jAP:Nat:=45801971712
abbrev jAQ:Nat:=45801974400
abbrev jAR:Nat:=28353601536
abbrev jAS:Nat:=66572247102
abbrev jAT:Nat:=0x20820820820
abbrev jAU:Nat:=29444015835
abbrev jAV:Nat:=22900987221
abbrev jAW:Nat:=0x20820820820820820820820820820820820820820820820820820820820820820820820
abbrev jAX:Nat:=0x1fffffffffffffffffffffffffffffffffffffffffffffffffffffff
abbrev jAY:Nat:=0x3ffffffffffff
abbrev jAZ:Nat:=0xffffffffffffffffffffffff
abbrev jBa:Nat:=0xffffffffffffffffffffffffffffffffffffffffffffffffffffffff
abbrev jBb:Nat:=0x20820820820820820820820820820820820820820820820820
abbrev jBc:Nat:=0x3ffffffffffffffffffffffffffffffffffffff
abbrev jBd:Nat:=0xffffffffffffffffffffffffffffffffffff
abbrev jBe:Nat:=0xffffffffffffffffffffffffffffffffffffffffffffffffffffff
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
def jei:ZZ:=⟨jyw,2097666,524424,0x1ff,0x0,0x0,3⟩
abbrev jgM:List (Nat×Nat):=[]
theorem jnW:zc jei jgM=true:=by decide +kernel
abbrev jnY:=zm (zr jei jgM a3)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem jnX:jnY.all (zt jei 3)=true:=by decide +kernel
theorem jas:U jyw a3 3:=e1 (A:=a3) (lanes:=jgM) jnW a6 (zo jei jnX)
def jel:ZZ:=⟨1170,1026,144,0xf,0x0,0x0,2⟩
abbrev jgO:List (Nat×Nat):=[]
theorem job:zc jel jgO=true:=by decide +kernel
abbrev jod:=zm (zr jel jgO a3)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem joc:jod.all (zt jel 2)=true:=by decide +kernel
theorem jaF:U 1170 a3 2:=e1 (A:=a3) (lanes:=jgO) job a6 (zo jel joc)
def jes:ZZ:=⟨jxQ,2098690,4718744,0xfffff,0x820,0x8a1,5⟩
abbrev jgU:List (Nat×Nat):=[(jyw,4),(1170,3)]
theorem jot:zc jes jgU=true:=by decide +kernel
abbrev jov:=zm (zr jes jgU a3)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem jou:jov.all (zt jes 5)=true:=by decide +kernel
theorem jae:U jxQ a3 5:=e1 (A:=a3) (lanes:=jgU) jot (F jas (F jaF a6)) (zo jes jou)
theorem jaQ:U jxI a3 5:=Y (xs:=X 0xc22485135d36937538135536136d37938538935936537137d3) (by decide +kernel) jae
theorem jbr:U jyc a3 5:=Y (xs:=X 0xc21022072c73874475c76877478075472873474075072473073c74876076c77878475876477077c74c7) (by decide +kernel) jae
def jeM:ZZ:=⟨jxF,4298114818,27922006172,jxJ,0x20820,0x21861,7⟩
abbrev jhs:List (Nat×Nat):=[(jxQ,6),(jxI,6),(jyc,6)]
theorem jpB:zc jeM jhs=true:=by decide +kernel
abbrev jpD:=zm (zr jeM jhs a3)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem jpC:jpD.all (zt jeM 7)=true:=by decide +kernel
theorem jah:U jxF a3 7:=e1 (A:=a3) (lanes:=jhs) jpB (F jae (F jaQ (F jbr a6))) (zo jeM jpC)
theorem jbf:U jxR a3 5:=Y (xs:=X 0xc2248554) (by decide +kernel) jae
theorem jbR:U jyx a3 5:=Y (xs:=X 0xc21022482885135d36937538135536136d37938535936537137d3) (by decide +kernel) jae
def jfj:ZZ:=⟨jAa,4298113794,45106071724,0xfffffffffffffff,0x20820,0x22820,6⟩
abbrev jhO:List (Nat×Nat):=[(jyc,6),(jyx,6),(jyw,4)]
theorem jqG:zc jfj jhO=true:=by decide +kernel
abbrev jqI:=zm (zr jfj jhO a3)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem jqH:jqI.all (zt jfj 6)=true:=by decide +kernel
theorem jdL:U jAa a3 6:=e1 (A:=a3) (lanes:=jhO) jqG (F jbr (F jbR (F jas a6))) (zo jfj jqH)
def jft:ZZ:=⟨jyd,4298114818,62290135228,0x7ffffffffffffffffffffff,jye,0x8628a28a0,8⟩
abbrev jhX:List (Nat×Nat):=[(jxF,8),(jxQ,6),(jxI,6),(jxR,6),(jyc,6),(jAa,7)]
theorem jrb:zc jft jhX=true:=by decide +kernel
abbrev jrd:=zm (zr jft jhX a3)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem jrc:jrd.all (zt jft 8)=true:=by decide +kernel
theorem jbh:U jyd a3 8:=e1 (A:=a3) (lanes:=jhX) jrb (F jah (F jae (F jaQ (F jbf (F jbr (F jdL a6)))))) (zo jft jrc)
theorem jbi:U jxS a3 3:=Y (xs:=X 0x1032895135936136936d37135535d3653) (by decide +kernel) jas
theorem jak:U jxq a3 5:=Y (xs:=X 0x1434c35035c36837032432c35836431c46156d5755) (by decide +kernel) jae
theorem jfT:U jAp a3 5:=Y (xs:=X 0x1c32032c33834435c35836837037435432833434035036431444c43093c94896096c9) (by decide +kernel) jae
theorem jaW:U jxK a3 5:=Y (xs:=X 0x1c31031434c35035c36837037435436036c32432832c3583643) (by decide +kernel) jae
theorem jfU:U jAq a3 5:=Y (xs:=X 0x1c32032c33834435c36837035432833434035036434c43093c94896096c9) (by decide +kernel) jae
theorem jcM:U jyW a3 7:=Y (xs:=X 0x1427c26c22022c28427428027025025c28827826826421c34c454a) (by decide +kernel) jah
theorem jce:U jyX a3 8:=Y (xs:=X 0x1823023824024826421c34c47c53483c84486086c854a84b69471489781d79d) (by decide +kernel) jbh
theorem jcR:U jzs a3 5:=Y (xs:=X 0xc21442072c73874475c77472873474075076872473073c74876077878478878c75877078075476c77c74c7647) (by decide +kernel) jae
theorem jej:U jAr a3 5:=Y (xs:=X 0xc22072c73874475c77478075476c77c74c76473093c9489609789849889589709289349409509689) (by decide +kernel) jae
theorem jcS:U jzt a3 7:=Y (xs:=X 0x1431034c75c76c77472875476475086087082482c85886888e18a1) (by decide +kernel) jah
theorem jcf:U jyY a3 7:=Y (xs:=X 0x1c20c21427c26c26424c42482c88487488087085082885485c8888788688) (by decide +kernel) jah
theorem jek:U jAs a3 5:=Y (xs:=X 0xc21022072c73874475c77478075476c72873474075076872473073c74876077878475877077c74c7647) (by decide +kernel) jae
theorem jcT:U jzu a3 7:=Y (xs:=X 0x1442c73c75c75876c72473474476473084086087087482883884886888e2) (by decide +kernel) jah
theorem jcg:U jyZ a3 7:=Y (xs:=X 0x1444c75c76c72475476475086087087482882c85886888e2) (by decide +kernel) jah
theorem jcU:U jzv a3 7:=Y (xs:=X 0x2c73c75c76c7247347447647308408608708288388488688) (by decide +kernel) jah
def jbm:ZZ:=⟨jyf,5304747778,62323689660,jBc,0x20820820820820820820820820820820820820,0x279a68e49249249249249249228a28a28a2861,10⟩
abbrev jgN:List (Nat×Nat):=[(jyX,9),(jyd,9),(jyY,8),(jyW,8),(jxF,8),(jzv,8),(jyZ,8),(jzu,8),(jzt,8),(jxR,6),(jxQ,6),(jAq,6),(jxK,6),(jAp,6),(jxq,6),(jyx,6),(jyc,6),(jAs,6),(jxI,6),(jAr,6),(jzs,6),(jAa,7),(jyw,4),(jxS,4),(1170,3)]
theorem jnZ:zc jbm jgN=true:=by decide +kernel
abbrev jcV:=zm (zr jbm jgN a3)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem jjS:(jcV.take 10).all (zt jbm 10)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem jkk:((jcV.drop 10).take 6).all (zt jbm 10)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem jkE:((jcV.drop 16).take 8).all (zt jbm 10)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem jkX:((jcV.drop 24).take 10).all (zt jbm 10)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem jlq:(jcV.drop 34).all (zt jbm 10)=true:=by decide +kernel
set_option maxRecDepth 100000 in
theorem joa:jcV.all (zt jbm 10)=true:=Bh jjS (m9 jkk (m9 jkE (m9 jkX jlq)))
theorem jbl:U jyf a3 10:=e1 (A:=a3) (lanes:=jgN) jnZ (F jce (F jbh (F jcf (F jcM (F jah (F jcU (F jcg (F jcT (F jcS (F jbf (F jae (F jfU (F jaW (F jfT (F jak (F jbR (F jbr (F jek (F jaQ (F jej (F jcR (F jdL (F jas (F jbi (F jaF a6))))))))))))))))))))))))) (zo jbm joa)
theorem jch:U jza a3 5:=Y (xs:=X 0x4c00c01c0100080586506486546246286206) (by decide +kernel) jae
theorem jci:U jzb a3 8:=Y (xs:=X 0x1005864862864c75085495cb89e) (by decide +kernel) jbh
theorem jem:U jAt a3 5:=Y (xs:=X 0x1c02002c03804405c05806806c07007405406400c00801444c43093c9489289349409509609) (by decide +kernel) jae
theorem jbn:U jyg a3 5:=Y (xs:=X 0x4c05005c06806c02402802001805806400c01c0100080615) (by decide +kernel) jae
theorem jcW:U jzw a3 7:=Y (xs:=X 0x4c00c01c01001407c06c02001805805c08407408007006400802892c9889789689609509489549) (by decide +kernel) jah
theorem jcj:U jzc a3 7:=Y (xs:=X 0x1005866862065066062864c75c76c724754764789e) (by decide +kernel) jah
theorem jbE:U jyy a3 10:=Y (xs:=X 0x1005864862864c75085495cb71889e) (by decide +kernel) jbl
theorem jcX:U jzx a3 5:=Y (xs:=X 0x1c02002c03804405c06806c07005406400c00804c43093c9489289349409509609) (by decide +kernel) jae
theorem jaf:U jxo a3 5:=Y (xs:=X 0x4c05005c06806c07002402001805806400c00801c4615) (by decide +kernel) jae
def jen:ZZ:=⟨jzy,285475842,38273233,jyz,0x820,0x820,6⟩
abbrev jgP:List (Nat×Nat):=[(jzx,6),(jxo,6)]
theorem joe:zc jen jgP=true:=by decide +kernel
abbrev jog:=zm (zr jen jgP a3)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem jof:jog.all (zt jen 6)=true:=by decide +kernel
theorem jck:U jzy a3 6:=e1 (A:=a3) (lanes:=jgP) joe (F jcX (F jaf a6)) (zo jen jof)
def jeo:ZZ:=⟨jyA,822346754,46663921,0xfffffffffffffff,0x20820,0x21860,7⟩
abbrev jgQ:List (Nat×Nat):=[(jzy,7),(jxq,6),(jAt,6)]
theorem joh:zc jeo jgQ=true:=by decide +kernel
abbrev joj:=zm (zr jeo jgQ a3)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem joi:joj.all (zt jeo 7)=true:=by decide +kernel
theorem jbF:U jyA a3 7:=e1 (A:=a3) (lanes:=jgQ) joh (F jck (F jak (F jem a6))) (zo jeo joi)
theorem jbo:U jyh a3 6:=Y (xs:=X 0x4c06435436035034033833032437036c36835c34433c33432c32031431c4586) (by decide +kernel) jck
def jep:ZZ:=⟨jzz,421791234,38273241,jxx,0x20820,0x21820,7⟩
abbrev jgR:List (Nat×Nat):=[(jyh,7),(jzy,7),(jAq,6)]
theorem jok:zc jep jgR=true:=by decide +kernel
abbrev jom:=zm (zr jep jgR a3)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem jol:jom.all (zt jep 7)=true:=by decide +kernel
theorem jdx:U jzz a3 7:=e1 (A:=a3) (lanes:=jgR) jok (F jbo (F jck (F jfU a6))) (zo jep jol)
def jeq:ZZ:=⟨323749056,285475840,38273216,0xfffff,0x0,0x0,4⟩
abbrev jgS:List (Nat×Nat):=[]
theorem jon:zc jeq jgS=true:=by decide +kernel
abbrev jop:=zm (zr jeq jgS a3)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem joo:jop.all (zt jeq 4)=true:=by decide +kernel
theorem jaZ:U 323749056 a3 4:=e1 (A:=a3) (lanes:=jgS) jon a6 (zo jeq joo)
def jer:ZZ:=⟨jAu,822346752,46663872,jyz,0x20,0x20,5⟩
abbrev jgT:List (Nat×Nat):=[(323749056,5)]
theorem joq:zc jer jgT=true:=by decide +kernel
abbrev jos:=zm (zr jer jgT a3)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem jor:jos.all (zt jer 5)=true:=by decide +kernel
theorem jbG:U jAu a3 5:=e1 (A:=a3) (lanes:=jgT) joq (F jaZ a6) (zo jer jor)
theorem jdy:U 6555225 a3 4:=Y (xs:=X 0x4c03c03002001001c00c06405406005004003402407006c06805c04403802c0140080040586) (by decide +kernel) jaZ
def jet:ZZ:=⟨jyi,958662146,46663929,jxT,0x820820820820820820,0x9238e38e38e3861861,9⟩
abbrev jgV:List (Nat×Nat):=[(jyW,8),(jyA,8),(jzw,8),(jzz,8),(jAp,6),(jxK,6),(jxQ,6),(jzx,6),(jxo,6),(jza,6),(jAu,6),(6555225,5)]
theorem jow:zc jet jgV=true:=by decide +kernel
abbrev joy:=zm (zr jet jgV a3)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem jox:joy.all (zt jet 9)=true:=by decide +kernel
theorem jba:U jyi a3 9:=e1 (A:=a3) (lanes:=jgV) jow (F jcM (F jbF (F jcW (F jdx (F jfT (F jaW (F jae (F jcX (F jaf (F jch (F jbG (F jdy a6)))))))))))) (zo jet jox)
theorem jbH:U jyB a3 7:=Y (xs:=X 0x1000c05866862065066062865466461c64c65c66c670624689e85e) (by decide +kernel) jah
theorem jbI:U jxz a3 6:=Y (xs:=X 0x4c06425424023823022421420c21c45867086c86885c84483c83482c8614) (by decide +kernel) jck
theorem jaN:U jxL a3 7:=Y (xs:=X 0x1c06426c27c21420c24c46086887882c824848a7148147548548945d4554) (by decide +kernel) jbF
theorem jdz:U jAb a3 5:=Y (xs:=X 0x1c00c00406426826c27822c21424c44043843042046045444443c434424448a7147d48548945d481d) (by decide +kernel) jbG
def jeu:ZZ:=⟨22906406229,4648600832,18257805397,jAv,0x20,0x20,6⟩
abbrev jgW:List (Nat×Nat):=[(jAb,6)]
theorem joz:zc jeu jgW=true:=by decide +kernel
abbrev joB:=zm (zr jeu jgW a3)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem joA:joB.all (zt jeu 6)=true:=by decide +kernel
theorem jjA:U 22906406229 a3 6:=e1 (A:=a3) (lanes:=jgW) joz (F jdz a6) (zo jeu joA)
theorem jbJ:U jyC a3 9:=Y (xs:=X 0x1c06420c24c42056052453053854055057055457852c53453c54456856c58057458458855c57c548a) (by decide +kernel) jba
def jev:ZZ:=⟨jyj,5321787138,63397431549,jAX,0x820820,0x861820,11⟩
abbrev jgX:List (Nat×Nat):=[(jyf,11),(jyy,11),(jyi,10),(jyC,10)]
theorem joC:zc jev jgX=true:=by decide +kernel
abbrev joE:=zm (zr jev jgX a3)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem joD:joE.all (zt jev 11)=true:=by decide +kernel
theorem jdA:U jyj a3 11:=e1 (A:=a3) (lanes:=jgX) joC (F jbl (F jbE (F jba (F jbJ a6)))) (zo jev joD)
theorem jbK:U jyD a3 3:=Y (xs:=X 0x811011812812413013813c14010c11412012c13415135936136936d37135535d3653) (by decide +kernel) jas
theorem jbp:U jyk a3 5:=Y (xs:=X 0x811412c15816410c11813013c14414c15015c16817012413814011c11012013416156d5755) (by decide +kernel) jae
def jew:ZZ:=⟨jyl,671129600,33685504,0xff,0x0,0x0,3⟩
abbrev jgY:List (Nat×Nat):=[]
theorem joF:zc jew jgY=true:=by decide +kernel
abbrev joH:=zm (zr jew jgY a3)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem joG:joH.all (zt jew 3)=true:=by decide +kernel
theorem jaK:U jyl a3 3:=e1 (A:=a3) (lanes:=jgY) joF a6 (zo jew joG)
theorem jaO:U 108160 a3 3:=Y (xs:=X 0x4472c72073c96c960954948930934a74a70a68a5ca50a40a64a58a4ca38a) (by decide +kernel) jaK
def jex:ZZ:=⟨jxU,939566592,33753216,jyz,0x20820,0x228a0,6⟩
abbrev jgZ:List (Nat×Nat):=[(jyk,6),(jyl,4),(108160,4)]
theorem joI:zc jex jgZ=true:=by decide +kernel
abbrev joK:=zm (zr jex jgZ a3)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem joJ:joK.all (zt jex 6)=true:=by decide +kernel
theorem jat:U jxU a3 6:=e1 (A:=a3) (lanes:=jgZ) joI (F jbp (F jaK (F jaO a6))) (zo jex joJ)
theorem jbL:U 1690 a3 3:=Y (xs:=X 0x1c34c44443c43442c420418414454a50a48a40a38a30a) (by decide +kernel) jas
theorem jaP:U 74898 a3 3:=Y (xs:=X 0x2412811031c354d50d48d40d4cd44d3cd38d) (by decide +kernel) jas
def jey:ZZ:=⟨108186,42498,65688,0xfffff,0x20820,0x21861,5⟩
abbrev jha:List (Nat×Nat):=[(108160,4),(1690,4),(74898,4)]
theorem joL:zc jey jha=true:=by decide +kernel
abbrev joN:=zm (zr jey jha a3)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem joM:joN.all (zt jey 5)=true:=by decide +kernel
theorem jau:U 108186 a3 5:=e1 (A:=a3) (lanes:=jha) joL (F jaO (F jbL (F jaP a6))) (zo jey joM)
theorem jcY:U 174762 a3 4:=Y (xs:=X 0x2811411c15814012c14c13417016c16815c14416415413c1601501381241481301201101081183) (by decide +kernel) jaZ
def jez:ZZ:=⟨241338,42498,198840,jyz,0x820,0x860,6⟩
abbrev jhb:List (Nat×Nat):=[(108186,6),(174762,5)]
theorem joO:zc jez jhb=true:=by decide +kernel
abbrev joQ:=zm (zr jez jhb a3)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem joP:joQ.all (zt jez 6)=true:=by decide +kernel
theorem jav:U 241338 a3 6:=e1 (A:=a3) (lanes:=jhb) joO (F jau (F jcY a6)) (zo jez joP)
theorem jbq:U jym a3 3:=Y (xs:=X 0x2412c13415415c16410c11011411c12012813013813c14014414c15015816016816c1701741) (by decide +kernel) jas
theorem jbM:U jyE a3 3:=Y (xs:=X 0x2412c13415415c16410c11011c12012813013813c14014c15015816016816c1701) (by decide +kernel) jas
def jeA:ZZ:=⟨jxv,805315586,33753264,jyz,0x820820,0x8a2820,6⟩
abbrev jhc:List (Nat×Nat):=[(jyk,6),(jxq,6),(jym,4),(jyE,4)]
theorem joR:zc jeA jhc=true:=by decide +kernel
abbrev joT:=zm (zr jeA jhc a3)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem joS:joT.all (zt jeA 6)=true:=by decide +kernel
theorem jaw:U jxv a3 6:=e1 (A:=a3) (lanes:=jhc) joR (F jbp (F jak (F jbq (F jbM a6)))) (zo jeA joS)
theorem jdB:U jAc a3 3:=Y (xs:=X 0x45075c) (by decide +kernel) jaK
theorem jbb:U jxV a3 5:=Y (xs:=X 0x2072c74475075c76877072873874c75876473094895496096c9) (by decide +kernel) jau
def jeB:ZZ:=⟨jzA,134259202,33554568,0x7fff,0x0,0x0,4⟩
abbrev jhd:List (Nat×Nat):=[]
theorem joU:zc jeB jhd=true:=by decide +kernel
abbrev joW:=zm (zr jeB jhd a3)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem joV:joW.all (zt jeB 4)=true:=by decide +kernel
theorem jcl:U jzA a3 4:=e1 (A:=a3) (lanes:=jhd) joU a6 (zo jeB joV)
def jeC:ZZ:=⟨jzd,402695680,33620096,0x3ffff,0x20,0x20,4⟩
abbrev jhe:List (Nat×Nat):=[(jAc,4)]
theorem joX:zc jeC jhe=true:=by decide +kernel
abbrev joZ:=zm (zr jeC jhe a3)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem joY:joZ.all (zt jeC 4)=true:=by decide +kernel
theorem jcm:U jzd a3 4:=e1 (A:=a3) (lanes:=jhe) joX (F jdB a6) (zo jeC joY)
def jeD:ZZ:=⟨jxM,402695682,33620120,jyz,jxp,0x22861820,6⟩
abbrev jhf:List (Nat×Nat):=[(jxV,6),(108186,6),(jzA,5),(jzd,5),(jxS,4)]
theorem jpa:zc jeD jhf=true:=by decide +kernel
abbrev jpc:=zm (zr jeD jhf a3)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem jpb:jpc.all (zt jeD 6)=true:=by decide +kernel
theorem jaR:U jxM a3 6:=e1 (A:=a3) (lanes:=jhf) jpa (F jbb (F jau (F jcl (F jcm (F jbi a6))))) (zo jeD jpb)
theorem jbc:U jxW a3 5:=Y (xs:=X 0x1442072c74474075075c76877077472873874c75876473094895496096c9) (by decide +kernel) jau
def jeE:ZZ:=⟨jxr,939566594,33753272,jxx,jyF,0x8a28a2861861,8⟩
abbrev jhg:List (Nat×Nat):=[(jxU,7),(241338,7),(jxv,7),(jxM,7),(jxq,6),(jxW,6),(jxK,6),(jxV,6)]
theorem jpd:zc jeE jhg=true:=by decide +kernel
abbrev jpf:=zm (zr jeE jhg a3)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem jpe:jpf.all (zt jeE 8)=true:=by decide +kernel
theorem jaS:U jxr a3 8:=e1 (A:=a3) (lanes:=jhg) jpd (F jat (F jav (F jaw (F jaR (F jak (F jbc (F jaW (F jbb a6)))))))) (zo jeE jpe)
theorem jbN:U 91520 a3 3:=Y (xs:=X 0x4472c72073c72873477477076875c75074076475874c73876c7607547487307247) (by decide +kernel) jaK
theorem jbd:U jxX a3 6:=Y (xs:=X 0x2483ce6da) (by decide +kernel) jat
theorem jbe:U 224694 a3 6:=Y (xs:=X 0xc22483ce) (by decide +kernel) jav
theorem jaA:U jxA a3 5:=Y (xs:=X 0xc22072c74475075c76872473074875476076c77072873873c74c7587647) (by decide +kernel) jau
theorem jaB:U jxB a3 6:=Y (xs:=X jAO) (by decide +kernel) jaR
theorem jbs:U jxn a3 8:=Y (xs:=X jAO) (by decide +kernel) jaS
def jeF:ZZ:=⟨jAw,738255616,33687680,0xffffffff,0x20,0x20,4⟩
abbrev jhi:List (Nat×Nat):=[(jyl,4)]
theorem jpg:zc jeF jhi=true:=by decide +kernel
abbrev jpi:=zm (zr jeF jhi a3)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem jph:jpi.all (zt jeF 4)=true:=by decide +kernel
theorem jhh:U jAw a3 4:=e1 (A:=a3) (lanes:=jhi) jpg (F jaK a6) (zo jeF jph)
def jeG:ZZ:=⟨1040445312,1006692096,33753216,jAY,jye,0x8a38e2820,7⟩
abbrev jhj:List (Nat×Nat):=[(jxU,7),(jxX,7),(jzd,5),(jyl,4),(108160,4),(jAw,5)]
theorem jpj:zc jeG jhj=true:=by decide +kernel
abbrev jpl:=zm (zr jeG jhj a3)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem jpk:jpl.all (zt jeG 7)=true:=by decide +kernel
theorem jjB:U 1040445312 a3 7:=e1 (A:=a3) (lanes:=jhj) jpj (F jat (F jbd (F jcm (F jaK (F jaO (F jhh a6)))))) (zo jeG jpk)
theorem jhk:U jAP a3 4:=Y (xs:=X 0x2062c63864064465866c66067868466462473073c77078078878c74c75476877c734a5125d2752) (by decide +kernel) jaZ
theorem jhl:U jAQ a3 5:=Y (xs:=X 0x2062467464864063c67068068868c64c64465866867c61c62c65c66c660678684664630a34a) (by decide +kernel) jbG
theorem jhm:U jAR a3 4:=Y (xs:=X 0x2062c63864065866c66067868466462473073c77074875075c77478078874c75476877c734a) (by decide +kernel) jaZ
theorem jcZ:U jzB a3 4:=Y (xs:=X 0x2062467067c64c64065875475074473873474873c76076877478078876d9799859) (by decide +kernel) jaZ
def jeH:ZZ:=⟨jzC,939566592,62310779008,jxJ,jxp,0x228a1860,7⟩
abbrev jhn:List (Nat×Nat):=[(jxU,7),(jyk,6),(jAQ,6),(jAR,5),(jzB,5)]
theorem jpm:zc jeH jhn=true:=by decide +kernel
abbrev jpo:=zm (zr jeH jhn a3)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem jpn:jpo.all (zt jeH 7)=true:=by decide +kernel
theorem jaL:U jzC a3 7:=e1 (A:=a3) (lanes:=jhn) jpm (F jat (F jbp (F jhl (F jhm (F jcZ a6))))) (zo jeH jpn)
def jeI:ZZ:=⟨jAx,5033222144,45130842112,jyz,0x20,0x20,5⟩
abbrev jho:List (Nat×Nat):=[(jAP,5)]
theorem jpp:zc jeI jho=true:=by decide +kernel
abbrev jpr:=zm (zr jeI jho a3)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem jpq:jpr.all (zt jeI 5)=true:=by decide +kernel
theorem jcn:U jAx a3 5:=e1 (A:=a3) (lanes:=jho) jpp (F jhk a6) (zo jeI jpq)
theorem jdC:U jAd a3 5:=Y (xs:=X 0x4472473c76c75c74c72c73886885884882883487487086085083086505508df89f) (by decide +kernel) jcn
def jeJ:ZZ:=⟨jAe,5301659392,62310779008,jxT,jxp,0x228a1820,8⟩
abbrev jhp:List (Nat×Nat):=[(1040445312,8),(jzC,8),(jxX,7),(jAx,6),(jAd,6)]
theorem jps:zc jeJ jhp=true:=by decide +kernel
abbrev jpu:=zm (zr jeJ jhp a3)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem jpt:jpu.all (zt jeJ 8)=true:=by decide +kernel
theorem jdD:U jAe a3 8:=e1 (A:=a3) (lanes:=jhp) jps (F jjB (F jaL (F jbd (F jcn (F jdC a6))))) (zo jeJ jpt)
theorem jdE:U jAf a3 6:=Y (xs:=X 0x2814c16411c13015416c13412414816017818414415c174180188114118120138158170140350b68b7cb) (by decide +kernel) jav
def jeK:ZZ:=⟨jze,4630536194,19360972820,jxY,0x820,0x820,6⟩
abbrev jhq:List (Nat×Nat):=[(jAr,6),(jxA,6)]
theorem jpv:zc jeK jhq=true:=by decide +kernel
abbrev jpx:=zm (zr jeK jhq a3)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem jpw:jpx.all (zt jeK 6)=true:=by decide +kernel
theorem jaT:U jze a3 6:=e1 (A:=a3) (lanes:=jhq) jpv (F jej (F jaA a6)) (zo jeK jpw)
def jeL:ZZ:=⟨jAg,4764786690,27950907420,jxx,0x820,0x820,7⟩
abbrev jhr:List (Nat×Nat):=[(jAf,7),(jze,7)]
theorem jpy:zc jeL jhr=true:=by decide +kernel
abbrev jpA:=zm (zr jeL jhr a3)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem jpz:jpA.all (zt jeL 7)=true:=by decide +kernel
theorem jbO:U jAg a3 7:=e1 (A:=a3) (lanes:=jhr) jpy (F jdE (F jaT a6)) (zo jeL jpz)
theorem jdF:U jAh a3 6:=Y (xs:=X 0x2814c16411c13015416c13412414816017818414410c14015c17411842043845847048048848c414450b68b7cb) (by decide +kernel) jav
theorem jeN:U jAy a3 6:=Y (xs:=X 0x14445075c8e2) (by decide +kernel) jaT
theorem jeO:U jAz a3 4:=Y (xs:=X 0x2812412011411c11010811810c170d7cd58d54d50d44d64d6cd78d84d88d8cd4cd40d38d60d68d74d80d48d3cd) (by decide +kernel) jaZ
theorem jeP:U jAA a3 5:=Y (xs:=X 0x2812011011822c32431431c370d80d48d38d60d68d78d88d8cd4cd3cd74d84d5cd54d44d64d6cd7cd58d50d40d) (by decide +kernel) jbG
theorem jdG:U jAi a3 5:=Y (xs:=X 0x2812011011c10c12c124114118270d80d48d38d60d68d78d88d4cd3cd74d84d5cd54d44d6506d07d0590510) (by decide +kernel) jbG
def jeQ:ZZ:=⟨jAS,4295024642,62277222460,jAY,0x20820,0x21820,6⟩
abbrev jht:List (Nat×Nat):=[(jAA,6),(jAi,6),(jAz,5)]
theorem jpE:zc jeQ jht=true:=by decide +kernel
abbrev jpG:=zm (zr jeQ jht a3)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem jpF:jpG.all (zt jeQ 6)=true:=by decide +kernel
theorem jjC:U jAS a3 6:=e1 (A:=a3) (lanes:=jht) jpE (F jeP (F jdG (F jeO a6))) (zo jeQ jpF)
theorem jeR:U jAB a3 4:=Y (xs:=X 0x811011812814011c12c14416410c11412013014815015816017012413814c15415c16817416c13c1341) (by decide +kernel) jcl
def jeS:ZZ:=⟨jAj,5301657602,62310776892,jxT,jAT,0x238628a1860,8⟩
abbrev jhu:List (Nat×Nat):=[(jAg,8),(jAh,7),(jAy,7),(jxW,6),(jzs,6),(jAS,7),(jAB,5)]
theorem jpH:zc jeS jhu=true:=by decide +kernel
abbrev jpJ:=zm (zr jeS jhu a3)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem jpI:jpJ.all (zt jeS 8)=true:=by decide +kernel
theorem jdH:U jAj a3 8:=e1 (A:=a3) (lanes:=jhu) jpH (F jbO (F jdF (F jeN (F jbc (F jcR (F jjC (F jeR a6))))))) (zo jeS jpI)
theorem jda:U 910 a3 3:=Y (xs:=X 0x1c20c24c24423c23422c2202242542502482402382302282182142102) (by decide +kernel) jas
theorem jdb:U 58254 a3 4:=Y (xs:=X 0x3413c16c16015414813011810c16415814c13812417016815c15014412c11410811c1401201281101) (by decide +kernel) jcm
theorem jco:U jzf a3 6:=Y (xs:=X 0x3413c12412811016426025c25825425024c24823826c27828422c21421c34032037037c344330318381d) (by decide +kernel) jat
theorem jdc:U jzD a3 7:=Y (xs:=X 0x3413c12412810c11c14011417c14418412c18818017416815814811810816415413816c15c14c1201701601501301101) (by decide +kernel) jaL
theorem jcp:U jzg a3 6:=Y (xs:=X 0x2814031852053054855456056c57858454455055c568574580588534938b4cb58b64b70b7cb) (by decide +kernel) jav
theorem jbP:U jxN a3 7:=Y (xs:=X 0x6475474472476c75c74c72c7688588488288708608508308) (by decide +kernel) jbO
def jeT:ZZ:=⟨jzE,4295026434,62277224636,jAZ,0x820,0x820,8⟩
abbrev jhv:List (Nat×Nat):=[(jzD,8),(jxN,8)]
theorem jpK:zc jeT jhv=true:=by decide +kernel
abbrev jpM:=zm (zr jeT jhv a3)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem jpL:jpM.all (zt jeT 8)=true:=by decide +kernel
theorem jdI:U jzE a3 8:=e1 (A:=a3) (lanes:=jhv) jpK (F jdc (F jbP a6)) (zo jeT jpL)
def jeU:ZZ:=⟨jAC,402695682,27950907544,jAv,0x820,0x820,7⟩
abbrev jhx:List (Nat×Nat):=[(jAf,7),(jxM,7)]
theorem jpN:zc jeU jhx=true:=by decide +kernel
abbrev jpP:=zm (zr jeU jhx a3)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem jpO:jpP.all (zt jeU 7)=true:=by decide +kernel
theorem jhw:U jAC a3 7:=e1 (A:=a3) (lanes:=jhx) jpN (F jdE (F jaR a6)) (zo jeU jpO)
def jeV:ZZ:=⟨jAD,4630537474,19360972948,jAv,0x820,0x820,7⟩
abbrev jhz:List (Nat×Nat):=[(jze,7),(jxB,7)]
theorem jpQ:zc jeV jhz=true:=by decide +kernel
abbrev jpS:=zm (zr jeV jhz a3)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem jpR:jpS.all (zt jeV 7)=true:=by decide +kernel
theorem jhy:U jAD a3 7:=e1 (A:=a3) (lanes:=jhz) jpQ (F jaT (F jaB a6)) (zo jeV jpR)
def jeW:ZZ:=⟨jzF,4764788482,27950907548,jxT,0x20820,0x20820,8⟩
abbrev jhA:List (Nat×Nat):=[(jAC,8),(jAD,8),(jAg,8)]
theorem jpT:zc jeW jhA=true:=by decide +kernel
abbrev jpV:=zm (zr jeW jhA a3)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem jpU:jpV.all (zt jeW 8)=true:=by decide +kernel
theorem jdJ:U jzF a3 8:=e1 (A:=a3) (lanes:=jhA) jpT (F jhw (F jhy (F jbO a6))) (zo jeW jpU)
def jeX:ZZ:=⟨jyG,5301659394,62310779068,jzG,jyF,0x8a2861861861,10⟩
abbrev jhB:List (Nat×Nat):=[(jxr,9),(jxn,9),(jAe,9),(jAj,9),(jzE,9),(jzF,9),(jzt,8),(jyZ,8)]
theorem jpW:zc jeX jhB=true:=by decide +kernel
abbrev jpY:=zm (zr jeX jhB a3)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem jpX:jpY.all (zt jeX 10)=true:=by decide +kernel
theorem jcq:U jyG a3 10:=e1 (A:=a3) (lanes:=jhB) jpW (F jaS (F jbs (F jdD (F jdH (F jdI (F jdJ (F jcS (F jcg a6)))))))) (zo jeX jpX)
theorem jan:U jxs a3 5:=Y (xs:=X 0x811412c14415015c16816c17013412811832043042443844845446043c44c45846444041c4) (by decide +kernel) jau
theorem jap:U jxw a3 5:=Y (xs:=X 0xc00802072c74475075c76876c77072873874875476072473073c74c7587647) (by decide +kernel) jau
theorem jai:U 79059 a3 5:=Y (xs:=X 0x5805004403803005404803c03402402001804c04000c0080281) (by decide +kernel) jae
def jeY:ZZ:=⟨jxt,268444674,33620112,0xffff,0x20,0x20,4⟩
abbrev jhC:List (Nat×Nat):=[(jyD,4)]
theorem jpZ:zc jeY jhC=true:=by decide +kernel
abbrev jqb:=zm (zr jeY jhC a3)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem jqa:jqb.all (zt jeY 4)=true:=by decide +kernel
theorem jaq:U jxt a3 4:=e1 (A:=a3) (lanes:=jhC) jpZ (F jbK a6) (zo jeY jqa)
def jeZ:ZZ:=⟨jxl,jyH,jyI,jxY,jxp,0x22861861,7⟩
abbrev jhD:List (Nat×Nat):=[(jxs,6),(jxw,6),(jxo,6),(79059,6),(jxt,5)]
theorem jqc:zc jeZ jhD=true:=by decide +kernel
abbrev jqe:=zm (zr jeZ jhD a3)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem jqd:jqe.all (zt jeZ 7)=true:=by decide +kernel
theorem jaj:U jxl a3 7:=e1 (A:=a3) (lanes:=jhD) jqc (F jan (F jap (F jaf (F jai (F jaq a6))))) (zo jeZ jqd)
def jfa:ZZ:=⟨jyJ,419476992,33620160,0xffffffff,0x820820,0x8a2860,6⟩
abbrev jhE:List (Nat×Nat):=[(jxs,6),(jzd,5),(jAc,4),(108160,4)]
theorem jqf:zc jfa jhE=true:=by decide +kernel
abbrev jqh:=zm (zr jfa jhE a3)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem jqg:jqh.all (zt jfa 6)=true:=by decide +kernel
theorem jbQ:U jyJ a3 6:=e1 (A:=a3) (lanes:=jhE) jqf (F jan (F jcm (F jdB (F jaO a6)))) (zo jfa jqg)
theorem jbg:U 112347 a3 6:=Y (xs:=X 0x8808407806004802403406805002c01807c06c05403008007405c04402001400c04000807015813c13811c16414c1281) (by decide +kernel) jaT
theorem jbt:U jyn a3 6:=Y (xs:=X 0x1c04403002407406805c05805405004c04803801802c01400803413c16c1701601281101643403203) (by decide +kernel) jat
theorem jbu:U 104025 a3 4:=Y (xs:=X 0x4c03402001001c00c06405403c06005003802407006c06805c04402c014008004058640648c) (by decide +kernel) jaZ
def jfb:ZZ:=⟨jxu,419476994,33620185,jxJ,jyF,0x8e28a1861860,8⟩
abbrev jhF:List (Nat×Nat):=[(jxl,8),(jyJ,7),(112347,7),(jxM,7),(jyn,7),(jxV,6),(jyg,6),(104025,5)]
theorem jqi:zc jfb jhF=true:=by decide +kernel
abbrev jqk:=zm (zr jfb jhF a3)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem jqj:jqk.all (zt jfb 8)=true:=by decide +kernel
theorem jaU:U jxu a3 8:=e1 (A:=a3) (lanes:=jhF) jqi (F jaj (F jbQ (F jbg (F jaR (F jbt (F jbb (F jbn (F jbu a6)))))))) (zo jfb jqj)
theorem jdd:U jzH a3 6:=Y (xs:=X 0x811814011c11013013412034836033c35837032434c36433855456c57c550b68b78b44b5cb74b80b84b88b) (by decide +kernel) jav
theorem jde:U jzI a3 4:=Y (xs:=X 0x5865465064463863463064863c66066867468068861c62062467067c68466466c67864c6406) (by decide +kernel) jaZ
def jfc:ZZ:=⟨jyK,419476992,29024649408,jxx,0x820820,0x8a2820,7⟩
abbrev jhG:List (Nat×Nat):=[(jyJ,7),(jzH,7),(jAR,5),(jzI,5)]
theorem jql:zc jfc jhG=true:=by decide +kernel
abbrev jqn:=zm (zr jfc jhG a3)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem jqm:jqn.all (zt jfc 7)=true:=by decide +kernel
theorem jcr:U jyK a3 7:=e1 (A:=a3) (lanes:=jhG) jql (F jbQ (F jdd (F jhm (F jde a6)))) (zo jfc jqm)
theorem jdf:U jzJ a3 6:=Y (xs:=X 0x4000c00802814c16411c13013c15817011852053855456c57c52c55056857854455c5745805845885489609349) (by decide +kernel) jav
theorem jhH:U jAU a3 6:=Y (xs:=X 0x7c01401004c05806807005006008007808c08805c06c02001808402c02805406400801c3) (by decide +kernel) jdL
def jfd:ZZ:=⟨jyL,419476994,29024649433,jxT,0x820820820820820,0x8a38e38a28a2860,9⟩
abbrev jhI:List (Nat×Nat):=[(jxu,9),(jyK,8),(jAf,7),(jzg,7),(jzH,7),(jzJ,7),(jxo,6),(79059,6),(jyg,6),(jAU,7)]
theorem jqo:zc jfd jhI=true:=by decide +kernel
abbrev jqq:=zm (zr jfd jhI a3)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem jqp:jqq.all (zt jfd 9)=true:=by decide +kernel
theorem jcs:U jyL a3 9:=e1 (A:=a3) (lanes:=jhI) jqo (F jaU (F jcr (F jdE (F jcp (F jdd (F jdf (F jaf (F jai (F jbn (F jhH a6)))))))))) (zo jfd jqp)
theorem jbS:U jyM a3 6:=Y (xs:=X 0xc11814016410811412012412817016815815014813c13013411c488b84b78b60b38b7d16d15d15514d181d) (by decide +kernel) jaT
theorem jbv:U jyo a3 5:=Y (xs:=X 0xc00801442072c74474075075c76876c77077472873874875476072473073c74c7587647) (by decide +kernel) jau
theorem jbw:U jyp a3 6:=Y (xs:=X 0x4005005c06806c07007400402803804805406003402403003c04c05806401c02c01401001804400c0080) (by decide +kernel) jav
def jfe:ZZ:=⟨jxC,822096898,33753329,jxJ,jye,0x8a2861860,8⟩
abbrev jhJ:List (Nat×Nat):=[(jxl,8),(jyM,7),(jxv,7),(jyp,7),(jxq,6),(jyo,6)]
theorem jqr:zc jfe jhJ=true:=by decide +kernel
abbrev jqt:=zm (zr jfe jhJ a3)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem jqs:jqt.all (zt jfe 8)=true:=by decide +kernel
theorem jaG:U jxC a3 8:=e1 (A:=a3) (lanes:=jhJ) jqr (F jaj (F jbS (F jaw (F jbw (F jak (F jbv a6)))))) (zo jfe jqs)
def jff:ZZ:=⟨jAk,956347904,33753280,0x3fffffffffffff,0x820,0x820,7⟩
abbrev jhK:List (Nat×Nat):=[(jxU,7),(jyM,7)]
theorem jqu:zc jff jhK=true:=by decide +kernel
abbrev jqw:=zm (zr jff jhK a3)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem jqv:jqw.all (zt jff 7)=true:=by decide +kernel
theorem jdK:U jAk a3 7:=e1 (A:=a3) (lanes:=jhK) jqu (F jat (F jbS a6)) (zo jff jqv)
def jfg:ZZ:=⟨jzh,956347904,63384520896,jxT,0x20820,0x20820,8⟩
abbrev jhL:List (Nat×Nat):=[(jAk,8),(jzC,8),(jyK,8)]
theorem jqx:zc jfg jhL=true:=by decide +kernel
abbrev jqz:=zm (zr jfg jhL a3)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem jqy:jqz.all (zt jfg 8)=true:=by decide +kernel
theorem jdg:U jzh a3 8:=e1 (A:=a3) (lanes:=jhL) jqx (F jdK (F jaL (F jcr a6))) (zo jfg jqy)
def jfh:ZZ:=⟨jyN,956347906,63384520953,0x3fffffffffffffffffffffffffffffffffffff,0x820820820820820820820820820820820820820820820820820820820820820820820820820820820820820,0x9e69a69a69a69a69659659659659659239249249249249249248e38e38e38e38e38e38e38a28a2862861860,10⟩
abbrev jhM:List (Nat×Nat):=[(jyL,10),(jxu,9),(jxC,9),(jxr,9),(jxl,8),(jzh,9),(jyK,8),(jzC,8),(jAk,8),(jAC,8),(112347,7),(241338,7),(jyn,7),(jxM,7),(jyJ,7),(jyp,7),(jxv,7),(jyM,7),(jxU,7),(jzJ,7),(jzH,7),(jzg,7),(jAf,7),(jAh,7),(79059,6),(108186,6),(jyg,6),(jxo,6),(jxw,6),(jxs,6),(jxV,6),(jyo,6),(jxK,6),(jxW,6),(jxq,6),(jyk,6),(jAU,7),(jAQ,6),(104025,5),(174762,5),(jzd,5),(jzI,5),(jzB,5),(jAR,5),(jAP,5),(jzA,5),(jxt,5),(jAB,5),(1690,4),(74898,4),(108160,4),(jxS,4),(jyE,4),(jyD,4),(jAc,4),(jym,4),(jyl,4),(1170,3)]
theorem jqA:zc jfh jhM=true:=by decide +kernel
abbrev jqC:=zm (zr jfh jhM a3)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem jqB:jqC.all (zt jfh 10)=true:=by decide +kernel
theorem jct:U jyN a3 10:=e1 (A:=a3) (lanes:=jhM) jqA (F jcs (F jaU (F jaG (F jaS (F jaj (F jdg (F jcr (F jaL (F jdK (F jhw (F jbg (F jav (F jbt (F jaR (F jbQ (F jbw (F jaw (F jbS (F jat (F jdf (F jdd (F jcp (F jdE (F jdF (F jai (F jau (F jbn (F jaf (F jap (F jan (F jbb (F jbv (F jaW (F jbc (F jak (F jbp (F jhH (F jhl (F jbu (F jcY (F jcm (F jde (F jcZ (F jhm (F jhk (F jcl (F jaq (F jeR (F jbL (F jaP (F jaO (F jbi (F jbM (F jbK (F jdB (F jbq (F jaK (F jaF a6)))))))))))))))))))))))))))))))))))))))))))))))))))))))))) (zo jfh jqB)
theorem jbx:U jyq a3 6:=Y (xs:=X 0x2483ce6da) (by decide +kernel) jbQ
theorem jaM:U 95703 a3 6:=Y (xs:=X 0x8808407806004802401400c07015813c11c16414c12814027c66c65463068067465c64462063466865062c6) (by decide +kernel) jaT
theorem jaV:U jxm a3 8:=Y (xs:=X jAO) (by decide +kernel) jaU
theorem jjD:U 25082032128 a3 5:=Y (xs:=X 0x3cc4506d875c85e8e2) (by decide +kernel) jcn
theorem jbT:U 95680 a3 4:=Y (xs:=X 0x811011811c16415c15414c14413813c13012412811432033436c3683603583503483403) (by decide +kernel) jcl
def jfi:ZZ:=⟨jyO,4647318784,20434714816,jxJ,jxp,0x238a1820,7⟩
abbrev jhN:List (Nat×Nat):=[(jyq,7),(jzH,7),(25082032128,6),(95680,5),(91520,4)]
theorem jqD:zc jfi jhN=true:=by decide +kernel
abbrev jqF:=zm (zr jfi jhN a3)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem jqE:jqF.all (zt jfi 7)=true:=by decide +kernel
theorem jcu:U jyO a3 7:=e1 (A:=a3) (lanes:=jhN) jqD (F jbx (F jdd (F jjD (F jbT (F jbN a6))))) (zo jfi jqE)
theorem jdh:U jzK a3 6:=Y (xs:=X 0x1c01000403403c03806c07802c03002401800c06424024825025826022822021424d15515d16917117d181d) (by decide +kernel) jat
theorem jhP:U jAV a3 6:=Y (xs:=X 0x48c3cc34c50e44e5905504d0) (by decide +kernel) jjA
def jfk:ZZ:=⟨jxy,4647318786,20434714837,jyr,0x20820820820820,0x228e38a28a1860,9⟩
abbrev jhQ:List (Nat×Nat):=[(jxm,9),(jyO,8),(jyB,8),(jze,7),(jzJ,7),(jzK,7),(jxI,6),(jxo,6),(jAV,7)]
theorem jqJ:zc jfk jhQ=true:=by decide +kernel
abbrev jqL:=zm (zr jfk jhQ a3)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem jqK:jqL.all (zt jfk 9)=true:=by decide +kernel
theorem jbU:U jxy a3 9:=e1 (A:=a3) (lanes:=jhQ) jqJ (F jaV (F jcu (F jbH (F jaT (F jdf (F jdh (F jaQ (F jaf (F jhP a6))))))))) (zo jfk jqK)
theorem jdM:U jAl a3 6:=Y (xs:=X 0x4005c07400402804c06401c03003c05807008008408808c01401001802003805406c07c02c05006807804400c0080489609349) (by decide +kernel) jav
theorem jcv:U jxZ a3 7:=Y (xs:=X 0xc01443cc4506d875c85e8e2) (by decide +kernel) jbO
theorem jdi:U jzL a3 8:=Y (xs:=X 0xc03cc6d885e) (by decide +kernel) jdH
theorem jfl:U jAE a3 7:=Y (xs:=X 0x2483ce6da) (by decide +kernel) jdK
def jfm:ZZ:=⟨228855,29954,198901,0x3fffffffffffff,0x820,0x820,7⟩
abbrev jhR:List (Nat×Nat):=[(224694,7),(95703,7)]
theorem jqM:zc jfm jhR=true:=by decide +kernel
abbrev jqO:=zm (zr jfm jhR a3)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem jqN:jqO.all (zt jfm 7)=true:=by decide +kernel
theorem jbV:U 228855 a3 7:=e1 (A:=a3) (lanes:=jhR) jqM (F jbe (F jaM a6)) (zo jfm jqN)
def jfn:ZZ:=⟨jyP,5184189698,54794586357,jBc,jAT,0x228a28a1860,10⟩
abbrev jhS:List (Nat×Nat):=[(jxy,10),(jxC,9),(jzL,9),(jAE,8),(228855,8),(jzt,8),(jxZ,8)]
theorem jqP:zc jfn jhS=true:=by decide +kernel
abbrev jqR:=zm (zr jfn jhS a3)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem jqQ:jqR.all (zt jfn 10)=true:=by decide +kernel
theorem jcw:U jyP a3 10:=e1 (A:=a3) (lanes:=jhS) jqP (F jbU (F jaG (F jdi (F jfl (F jbV (F jcS (F jcv a6))))))) (zo jfn jqQ)
theorem jfo:U jAF a3 6:=Y (xs:=X 0x3413c12411810c11c11016424024825025826027828422c23023826c22822021424d15515d16917117d181d) (by decide +kernel) jat
def jfp:ZZ:=⟨jzi,5050003458,46204583981,jyr,jAT,0x228a28a1860,8⟩
abbrev jhT:List (Nat×Nat):=[(jxZ,8),(jAh,7),(jAF,7),(jxW,6),(jAs,6),(jAx,6),(jAA,6)]
theorem jqS:zc jfp jhT=true:=by decide +kernel
abbrev jqU:=zm (zr jfp jhT a3)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem jqT:jqU.all (zt jfp 8)=true:=by decide +kernel
theorem jdj:U jzi a3 8:=e1 (A:=a3) (lanes:=jhT) jqS (F jcv (F jdF (F jfo (F jbc (F jek (F jcn (F jeP a6))))))) (zo jfp jqT)
theorem jbW:U jxO a3 7:=Y (xs:=X 0xc01448467467065464464062467c75c74c72c78877875874872878086086c85083083c8) (by decide +kernel) jbO
theorem jfq:U jAG a3 5:=Y (xs:=X 0x8467065464062468066066c66865063063c63862067c75c74c72c78c7887787587487287) (by decide +kernel) jcn
theorem jdN:U jAm a3 5:=Y (xs:=X 0x8467065464062467c75c74c72c78c78877875874872878086086c85083083c8) (by decide +kernel) jcn
def jfr:ZZ:=⟨251720640,218166016,33554624,0x7ffffff,0x0,0x0,3⟩
abbrev jhU:List (Nat×Nat):=[]
theorem jqV:zc jfr jhU=true:=by decide +kernel
abbrev jqX:=zm (zr jfr jhU a3)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem jqW:jqX.all (zt jfr 3)=true:=by decide +kernel
theorem jjE:U 251720640 a3 3:=e1 (A:=a3) (lanes:=jhU) jqV a6 (zo jfr jqW)
def jfs:ZZ:=⟨jAH,738198272,33556608,0x7fff,0x0,0x0,2⟩
abbrev jhV:List (Nat×Nat):=[]
theorem jqY:zc jfs jhV=true:=by decide +kernel
abbrev jra:=zm (zr jfs jhV a3)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem jqZ:jra.all (zt jfs 2)=true:=by decide +kernel
theorem jdO:U jAH a3 2:=e1 (A:=a3) (lanes:=jhV) jqY a6 (zo jfs jqZ)
theorem jhW:U 191360 a3 2:=Y (xs:=X 0x2c774d70d60d50d40d68e58e48e6cf5cf4cf651551) (by decide +kernel) jdO
theorem jhY:U 187200 a3 2:=Y (xs:=X 0x2c61c674c70c60c50c40c34c68e58e48e6cf5cf4cf651551) (by decide +kernel) jdO
def jfu:ZZ:=⟨788724672,755036928,33687744,jAY,jyF,0x8e38e2862820,6⟩
abbrev jhZ:List (Nat×Nat):=[(jAG,6),(jAm,6),(jyl,4),(jAw,5),(251720640,4),(jAH,3),(191360,3),(187200,3)]
theorem jre:zc jfu jhZ=true:=by decide +kernel
abbrev jrg:=zm (zr jfu jhZ a3)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem jrf:jrg.all (zt jfu 6)=true:=by decide +kernel
theorem jjF:U 788724672 a3 6:=e1 (A:=a3) (lanes:=jhZ) jre (F jfq (F jdN (F jaK (F jhh (F jjE (F jdO (F jhW (F jhY a6)))))))) (zo jfu jrf)
def jfv:ZZ:=⟨191406,58114,133292,jxY,0x20,0x20,5⟩
abbrev jib:List (Nat×Nat):=[(58254,5)]
theorem jrh:zc jfv jib=true:=by decide +kernel
abbrev jrj:=zm (zr jfv jib a3)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem jri:jrj.all (zt jfv 5)=true:=by decide +kernel
theorem jia:U 191406 a3 5:=e1 (A:=a3) (lanes:=jib) jrh (F jdb a6) (zo jfv jri)
theorem jdP:U 178923 a3 5:=Y (xs:=X 0x2c04c02404802000802810c11815c13c16014011411c158138110174c6cc54c34c70c68c50c651) (by decide +kernel) jbG
def jfw:ZZ:=⟨195567,62210,133357,jAv,0x820,0x820,6⟩
abbrev jid:List (Nat×Nat):=[(191406,6),(178923,6)]
theorem jrk:zc jfw jid=true:=by decide +kernel
abbrev jrm:=zm (zr jfw jid a3)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem jrl:jrm.all (zt jfw 6)=true:=by decide +kernel
theorem jic:U 195567 a3 6:=e1 (A:=a3) (lanes:=jid) jrk (F jia (F jdP a6)) (zo jfw jrl)
def jfx:ZZ:=⟨jzM,755036930,33687789,jxT,jye,0x8618a2860,8⟩
abbrev jie:List (Nat×Nat):=[(jxO,8),(jyn,7),(jxW,6),(jxK,6),(788724672,7),(195567,7)]
theorem jrn:zc jfx jie=true:=by decide +kernel
abbrev jrp:=zm (zr jfx jie a3)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem jro:jrp.all (zt jfx 8)=true:=by decide +kernel
theorem jdQ:U jzM a3 8:=e1 (A:=a3) (lanes:=jie) jrn (F jbW (F jbt (F jbc (F jaW (F jjF (F jic a6)))))) (zo jfx jro)
theorem jif:U 704817834 a3 6:=Y (xs:=X 0xc21447c76c76875874c73c73872872078097497095c95094494092c9889849789609549489309) (by decide +kernel) jaT
theorem jfy:U jAI a3 7:=Y (xs:=X 0xc04005c07400402805006807c02c02423025426c23422024c26421c21824826027828424423c43845847048048848c4144) (by decide +kernel) jbV
theorem jcx:U jzj a3 7:=Y (xs:=X 0xc00801448467467065464464062468066066c66865063063c63862067c75c74c72c7887787587487287) (by decide +kernel) jbO
def jfz:ZZ:=⟨jzk,687911426,46204586217,jAZ,0x20820,0x21820,8⟩
abbrev jig:List (Nat×Nat):=[(jAI,8),(jzj,8),(jAl,7)]
theorem jrq:zc jfz jig=true:=by decide +kernel
abbrev jrs:=zm (zr jfz jig a3)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem jrr:jrs.all (zt jfz 8)=true:=by decide +kernel
theorem jdk:U jzk a3 8:=e1 (A:=a3) (lanes:=jig) jrq (F jfy (F jcx (F jdM a6))) (zo jfz jrr)
def jfA:ZZ:=⟨jzl,4513133314,11844714701,jxT,0x820820,0x861860,8⟩
abbrev jih:List (Nat×Nat):=[(jzc,8),(jAF,7),(jzf,7),(jyn,7)]
theorem jrt:zc jfA jih=true:=by decide +kernel
abbrev jrv:=zm (zr jfA jih a3)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem jru:jrv.all (zt jfA 8)=true:=by decide +kernel
theorem jcy:U jzl a3 8:=e1 (A:=a3) (lanes:=jih) jrt (F jcj (F jfo (F jco (F jbt a6)))) (zo jfA jru)
def jcA:ZZ:=⟨jyQ,5050004226,46204586221,jzG,0x20820820820820820820820820820820820820820820820820820820820820820820820820,0x279e79a59a69a59659659249249249238e49249249248e38e38e38e38e28a28a28a2861861,10⟩
abbrev jii:List (Nat×Nat):=[(jzM,9),(jzl,9),(jzk,9),(jzi,9),(jxO,8),(jzj,8),(jzc,8),(jxZ,8),(jzD,8),(jyZ,8),(jAI,8),(jyn,7),(jyp,7),(704817834,7),(jzK,7),(jzf,7),(jAF,7),(jAl,7),(jAy,7),(jAh,7),(jyg,6),(jyo,6),(jxK,6),(jxW,6),(jyx,6),(jAs,6),(jzs,6),(195567,7),(788724672,7),(178923,6),(191406,6),(jAm,6),(jAG,6),(jAQ,6),(jAA,6),(jAx,6),(58254,5),(174762,5),(jAz,5),(jAP,5),(jzA,5),(910,4),(jym,4),(jyl,4),(jAw,5),(251720640,4),(187200,3),(191360,3),(jAH,3)]
theorem jrw:zc jcA jii=true:=by decide +kernel
abbrev jfB:=zm (zr jcA jii a3)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem jlK:(jfB.take 12).all (zt jcA 10)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem jmc:((jfB.drop 12).take 15).all (zt jcA 10)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem jmw:(jfB.drop 27).all (zt jcA 10)=true:=by decide +kernel
set_option maxRecDepth 100000 in
theorem jrx:jfB.all (zt jcA 10)=true:=Bh jlK (m9 jmc jmw)
theorem jcz:U jyQ a3 10:=e1 (A:=a3) (lanes:=jii) jrw (F jdQ (F jcy (F jdk (F jdj (F jbW (F jcx (F jcj (F jcv (F jdc (F jcg (F jfy (F jbt (F jbw (F jif (F jdh (F jco (F jfo (F jdM (F jeN (F jdF (F jbn (F jbv (F jaW (F jbc (F jbR (F jek (F jcR (F jic (F jjF (F jdP (F jia (F jdN (F jfq (F jhl (F jeP (F jcn (F jdb (F jcY (F jeO (F jhk (F jcl (F jda (F jbq (F jaK (F jhh (F jjE (F jhY (F jhW (F jdO a6))))))))))))))))))))))))))))))))))))))))))))))))) (zo jcA jrx)
def jfC:ZZ:=⟨jyR,4781569794,29024649437,jzG,0x820,0x820,10⟩
abbrev jij:List (Nat×Nat):=[(jyL,10),(jxy,10)]
theorem jry:zc jfC jij=true:=by decide +kernel
abbrev jrA:=zm (zr jfC jij a3)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem jrz:jrA.all (zt jfC 10)=true:=by decide +kernel
theorem jcB:U jyR a3 10:=e1 (A:=a3) (lanes:=jij) jry (F jcs (F jbU a6)) (zo jfC jrz)
def jfD:ZZ:=⟨jzN,5318440706,63384520957,jBa,jxp,jxp,11⟩
abbrev jik:List (Nat×Nat):=[(jyG,11),(jyN,11),(jyP,11),(jyQ,11),(jyR,11)]
theorem jrB:zc jfD jik=true:=by decide +kernel
abbrev jrD:=zm (zr jfD jik a3)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem jrC:jrD.all (zt jfD 11)=true:=by decide +kernel
theorem jdR:U jzN a3 11:=e1 (A:=a3) (lanes:=jik) jrB (F jcq (F jct (F jcw (F jcz (F jcB a6))))) (zo jfD jrC)
theorem jdl:U jzO a3 3:=Y (xs:=X 0x4464063862c62061c63c930934a7527126925d25124d26d5615656) (by decide +kernel) jaK
theorem jcC:U jzm a3 6:=Y (xs:=X 0x4066465462463c66c65c64c62c6206447387307707607507487287347747687587) (by decide +kernel) jat
theorem jdm:U jzP a3 7:=Y (xs:=X 0x4066465062063866865462463c66c65861c64463067065c64862863467466064c62c6) (by decide +kernel) jjB
theorem jby:U jxH a3 7:=Y (xs:=X 0x4066465462463c66c65c64c62c620644738730770760750748728734774768758789e7de8de81e) (by decide +kernel) jaL
theorem jbz:U jys a3 8:=Y (xs:=X 0x4066465062063866865462463c66c65861c64463067065c64862863467466064c62c689e7de8de) (by decide +kernel) jdD
theorem jdS:U 3670030 a3 3:=Y (xs:=X 0x1c21821421024c32892c93093493893c9409449489509) (by decide +kernel) jas
def jfE:ZZ:=⟨jyS,3409666,4718813,jAv,jxp,0x238e3820,7⟩
abbrev jil:List (Nat×Nat):=[(jyh,7),(jxz,7),(jzO,4),(3670030,4),(910,4)]
theorem jrE:zc jfE jil=true:=by decide +kernel
abbrev jrG:=zm (zr jfE jil a3)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem jrF:jrG.all (zt jfE 7)=true:=by decide +kernel
theorem jcD:U jyS a3 7:=e1 (A:=a3) (lanes:=jil) jrE (F jbo (F jbI (F jdl (F jdS (F jda a6))))) (zo jfE jrF)
def jfF:ZZ:=⟨jyT,2405890,4784345,jxx,0x820,0x820,7⟩
abbrev jim:List (Nat×Nat):=[(jzm,7),(jyh,7)]
theorem jrH:zc jfF jim=true:=by decide +kernel
abbrev jrJ:=zm (zr jfF jim a3)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem jrI:jrJ.all (zt jfF 7)=true:=by decide +kernel
theorem jbX:U jyT a3 7:=e1 (A:=a3) (lanes:=jim) jrH (F jcC (F jbo a6)) (zo jfF jrI)
def jfG:ZZ:=⟨jyU,3471106,4784349,jxT,0x20820,0x20820,8⟩
abbrev jin:List (Nat×Nat):=[(jzP,8),(jyS,8),(jyT,8)]
theorem jrK:zc jfG jin=true:=by decide +kernel
abbrev jrM:=zm (zr jfG jin a3)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem jrL:jrM.all (zt jfG 8)=true:=by decide +kernel
theorem jcE:U jyU a3 8:=e1 (A:=a3) (lanes:=jin) jrK (F jdm (F jcD (F jbX a6))) (zo jfG jrL)
theorem jbA:U jyt a3 8:=Y (xs:=X 0x6125126925926535536d35d3) (by decide +kernel) jcy
theorem jbB:U jyu a3 7:=Y (xs:=X 0x3413c12411416425422821821c37c44443846c45c44c44048442c42047146148968d6816756696) (by decide +kernel) jaL
theorem jbj:U jya a3 7:=Y (xs:=X 0x1c00c03413c13012411416425424822821827c44443846c45c44c44048447842c42047146148968d6816756696) (by decide +kernel) jaL
def jdn:ZZ:=⟨jxD,4298438402,28995813597,jzG,0x820820820820820,0x8e28a28a28a1861,10⟩
abbrev jio:List (Nat×Nat):=[(jys,9),(jyU,9),(jyt,9),(jyu,8),(jxF,8),(jxN,8),(jxH,8),(jya,8),(jxL,8),(112347,7)]
theorem jrN:zc jdn jio=true:=by decide +kernel
abbrev jip:=zm (zr jdn jio a3)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem jmP:(jip.take 30).all (zt jdn 10)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem jni:(jip.drop 30).all (zt jdn 10)=true:=by decide +kernel
set_option maxRecDepth 100000 in
theorem jrO:jip.all (zt jdn 10)=true:=Bh jmP jni
theorem jcF:U jxD a3 10:=e1 (A:=a3) (lanes:=jio) jrN (F jbz (F jcE (F jbA (F jbB (F jah (F jbP (F jby (F jbj (F jaN (F jbg a6)))))))))) (zo jdn jrO)
theorem jdo:U jzQ a3 7:=Y (xs:=X 0x1c04408406804802800c03413c11016423826c24c24021427c25c28827825822027425421822c28c2802602302242714) (by decide +kernel) jaL
theorem jbY:U jxP a3 7:=Y (xs:=X 0xc22483ce554) (by decide +kernel) jbX
def jfH:ZZ:=⟨jzn,1340674,13306101,jAZ,0x20820,0x20820,8⟩
abbrev jiq:List (Nat×Nat):=[(228855,8),(jzQ,8),(jxP,8)]
theorem jrP:zc jfH jiq=true:=by decide +kernel
abbrev jrR:=zm (zr jfH jiq a3)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem jrQ:jrR.all (zt jfH 8)=true:=by decide +kernel
theorem jcG:U jzn a3 8:=e1 (A:=a3) (lanes:=jiq) jrP (F jbV (F jdo (F jbY a6))) (zo jfH jrQ)
def jfI:ZZ:=⟨jyb,4296307970,20405878997,jxT,0x20820,0x20820,8⟩
abbrev jir:List (Nat×Nat):=[(jya,8),(jxL,8),(jxP,8)]
theorem jrS:zc jfI jir=true:=by decide +kernel
abbrev jrU:=zm (zr jfI jir a3)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem jrT:jrU.all (zt jfI 8)=true:=by decide +kernel
theorem jbC:U jyb a3 8:=e1 (A:=a3) (lanes:=jir) jrS (F jbj (F jaN (F jbY a6))) (zo jfI jrT)
theorem jcH:U jzo a3 7:=Y (xs:=X 0x1c00c03413c13012411417c14418417812c12011016425424822821826ce5ce88e80e74e68e58e4ce40e714614) (by decide +kernel) jaL
def jfJ:ZZ:=⟨jzp,4296307970,54774139125,jBd,0x20820,0x21820,9⟩
abbrev jis:List (Nat×Nat):=[(jzn,9),(jyb,9),(jzo,8)]
theorem jrV:zc jfJ jis=true:=by decide +kernel
abbrev jrX:=zm (zr jfJ jis a3)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem jrW:jrX.all (zt jfJ 9)=true:=by decide +kernel
theorem jdp:U jzp a3 9:=e1 (A:=a3) (lanes:=jis) jrV (F jcG (F jbC (F jcH a6))) (zo jfJ jrW)
theorem jit:U 245499 a3 7:=Y (xs:=X 0xc22483ce) (by decide +kernel) jbV
theorem jdT:U jAn a3 8:=Y (xs:=X 0xc22483ce554) (by decide +kernel) jcG
theorem jdq:U jzR a3 7:=Y (xs:=X 0x3413c12411417c14418412c12011016425422821821c36ce5ce88e80e74e68e58e4ce40e714614) (by decide +kernel) jaL
def jcI:ZZ:=⟨jzS,4298438402,63364073725,jBe,0x820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820,0xa28a279e79e79e79e69a69a69a69a59659659649249659659659659249249249249238e38e38e38e38e38e38e38e28a28a28a28a2860,11⟩
abbrev jiu:List (Nat×Nat):=[(jxD,11),(jzp,10),(jyU,9),(jzn,9),(jAn,9),(jyt,9),(jyb,9),(jys,9),(jzb,9),(jzE,9),(jyd,9),(jxP,8),(jyT,8),(jzQ,8),(jxL,8),(jya,8),(jxH,8),(jxN,8),(jxF,8),(jyu,8),(jzo,8),(jzD,8),(jzR,8),(228855,8),(245499,8),(jyS,8),(jzP,8),(95703,7),(112347,7),(224694,7),(241338,7),(jxz,7),(jyh,7),(jzm,7),(jzf,7),(jzg,7),(79059,6),(108186,6),(jza,6),(jxR,6),(jxQ,6),(jyx,6),(jyc,6),(jxI,6),(jAa,7),(195567,7),(jAS,7),(178923,6),(191406,6),(jAb,6),(jAi,6),(jAd,6),(jAA,6),(58254,5),(104025,5),(174762,5),(6555225,5),(jzI,5),(jzB,5),(jAz,5),(95680,5),(910,4),(1690,4),(74898,4),(91520,4),(108160,4),(jyw,4),(3670030,4),(jzO,4),(1170,3),(187200,3),(191360,3)]
theorem jrY:zc jcI jiu=true:=by decide +kernel
abbrev jfK:=zm (zr jcI jiu a3)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem jnC:(jfK.take 4).all (zt jcI 11)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem jnR:((jfK.drop 4).take 1).all (zt jcI 11)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem jnS:(jfK.drop 5).all (zt jcI 11)=true:=by decide +kernel
set_option maxRecDepth 100000 in
theorem jrZ:jfK.all (zt jcI 11)=true:=Bh jnC (m9 jnR jnS)
theorem jdU:U jzS a3 11:=e1 (A:=a3) (lanes:=jiu) jrY (F jcF (F jdp (F jcE (F jcG (F jdT (F jbA (F jbC (F jbz (F jci (F jdI (F jbh (F jbY (F jbX (F jdo (F jaN (F jbj (F jby (F jbP (F jah (F jbB (F jcH (F jdc (F jdq (F jbV (F jit (F jcD (F jdm (F jaM (F jbg (F jbe (F jav (F jbI (F jbo (F jcC (F jco (F jcp (F jai (F jau (F jch (F jbf (F jae (F jbR (F jbr (F jaQ (F jdL (F jic (F jjC (F jdP (F jia (F jdz (F jdG (F jdC (F jeP (F jdb (F jbu (F jcY (F jdy (F jde (F jcZ (F jeO (F jbT (F jda (F jbL (F jaP (F jbN (F jaO (F jas (F jdS (F jdl (F jaF (F jhY (F jhW a6)))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))) (zo jcI jrZ)
def jfL:ZZ:=⟨jzT,5304805122,62323886268,jBa,0x820,0x820,11⟩
abbrev jiv:List (Nat×Nat):=[(jyf,11),(jyG,11)]
theorem jsa:zc jfL jiv=true:=by decide +kernel
abbrev jsc:=zm (zr jfL jiv a3)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem jsb:jsc.all (zt jfL 11)=true:=by decide +kernel
theorem jdV:U jzT a3 11:=e1 (A:=a3) (lanes:=jiv) jsa (F jbl (F jcq a6)) (zo jfL jsb)
def jfM:ZZ:=⟨jxG,956347906,33753337,jyr,0x20820,0x20820,9⟩
abbrev jiw:List (Nat×Nat):=[(jxr,9),(jxC,9),(jxu,9)]
theorem jsd:zc jfM jiw=true:=by decide +kernel
abbrev jsf:=zm (zr jfM jiw a3)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem jse:jsf.all (zt jfM 9)=true:=by decide +kernel
theorem jcJ:U jxG a3 9:=e1 (A:=a3) (lanes:=jiw) jsd (F jaS (F jaG (F jaU a6))) (zo jfM jse)
def jfN:ZZ:=⟨jzq,958707202,46860537,jzG,0x820,0x820,10⟩
abbrev jix:List (Nat×Nat):=[(jyi,10),(jxG,10)]
theorem jsg:zc jfN jix=true:=by decide +kernel
abbrev jsi:=zm (zr jfN jix a3)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem jsh:jsi.all (zt jfN 10)=true:=by decide +kernel
theorem jcK:U jzq a3 10:=e1 (A:=a3) (lanes:=jix) jsg (F jba (F jcJ a6)) (zo jfN jsh)
def jfO:ZZ:=⟨jzU,958707202,63397628153,jBe,0x820,0x820,11⟩
abbrev jiy:List (Nat×Nat):=[(jyN,11),(jzq,11)]
theorem jsj:zc jfO jiy=true:=by decide +kernel
abbrev jsl:=zm (zr jfO jiy a3)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem jsk:jsl.all (zt jfO 11)=true:=by decide +kernel
theorem jdW:U jzU a3 11:=e1 (A:=a3) (lanes:=jiy) jsj (F jct (F jcK a6)) (zo jfO jsk)
def jfP:ZZ:=⟨jyV,4648629506,20439433429,jBd,0x820,0x820,10⟩
abbrev jiz:List (Nat×Nat):=[(jyC,10),(jxy,10)]
theorem jsm:zc jfP jiz=true:=by decide +kernel
abbrev jso:=zm (zr jfP jiz a3)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem jsn:jso.all (zt jfP 10)=true:=by decide +kernel
theorem jcL:U jyV a3 10:=e1 (A:=a3) (lanes:=jiz) jsm (F jbJ (F jbU a6)) (zo jfP jsn)
theorem jdr:U jyv a3 9:=Y (xs:=X 0xc22485546da) (by decide +kernel) jba
theorem jdX:U jxE a3 9:=Y (xs:=X jAO) (by decide +kernel) jcJ
theorem jds:U jzV a3 10:=Y (xs:=X 0xc22483ce5546da) (by decide +kernel) jcK
def jfQ:ZZ:=⟨jzW,5185500418,54807693557,jAX,0x20820,0x20820,11⟩
abbrev jiA:List (Nat×Nat):=[(jyV,11),(jyP,11),(jzV,11)]
theorem jsp:zc jfQ jiA=true:=by decide +kernel
abbrev jsr:=zm (zr jfQ jiA a3)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem jsq:jsr.all (zt jfQ 11)=true:=by decide +kernel
theorem jdY:U jzW a3 11:=e1 (A:=a3) (lanes:=jiA) jsp (F jcL (F jcw (F jds a6))) (zo jfQ jsq)
def jfR:ZZ:=⟨jzX,5053412098,46213499117,0x1ffffffffffffffffffffffffffffffffffffffffffffffffffffffff,0x820,0x820,11⟩
abbrev jiB:List (Nat×Nat):=[(jyy,11),(jyQ,11)]
theorem jss:zc jfR jiB=true:=by decide +kernel
abbrev jsu:=zm (zr jfR jiB a3)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem jst:jsu.all (zt jfR 11)=true:=by decide +kernel
theorem jdZ:U jzX a3 11:=e1 (A:=a3) (lanes:=jiB) jss (F jbE (F jcz a6)) (zo jfR jst)
def jfS:ZZ:=⟨jzY,4784977666,29029368029,jBa,0x20820,0x20820,11⟩
abbrev jiC:List (Nat×Nat):=[(jyV,11),(jyR,11),(jxD,11)]
theorem jsv:zc jfS jiC=true:=by decide +kernel
abbrev jsx:=zm (zr jfS jiC a3)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem jsw:jsx.all (zt jfS 11)=true:=by decide +kernel
theorem jea:U jzY a3 11:=e1 (A:=a3) (lanes:=jiC) jsv (F jcL (F jcB (F jcF a6))) (zo jfS jsw)
def jag:ZZ:=⟨jAJ,jAK,jAo,jzZ,jAL,0x9659659659659659659659659659659659659659659249249249249249249249249249239649249248e38e38e38e28a28a28a28a28a2861861861861,13⟩
abbrev jjz:List (Nat×Nat):=[(jzY,12),(jzX,12),(jzW,12),(jzU,12),(jzT,12),(jzS,12),(jzN,12),(jyj,12),(jzV,11),(jzq,11),(jxD,11),(jyR,11),(jyQ,11),(jyy,11),(jyP,11),(jyN,11),(jyG,11),(jyf,11),(jyV,11),(jxE,10),(jyv,10),(jxG,10),(jyi,10),(jxy,10),(jyC,10),(jyL,10),(jxm,9),(jxu,9),(jxC,9),(jxn,9),(jxr,9),(jxl,8),(jzp,10),(jyU,9),(jzn,9),(jAn,9),(jzM,9),(jyt,9),(jzl,9),(jyb,9),(jzF,9),(jys,9),(jzk,9),(jzb,9),(jzi,9),(jzL,9),(jyX,9),(jzh,9),(jzE,9),(jyd,9),(jAj,9),(jAe,9),(jxP,8),(jyT,8),(jzQ,8),(jzz,8),(jxO,8),(jzj,8),(jzw,8),(jyA,8),(jyY,8),(jyW,8),(jzc,8),(jxL,8),(jya,8),(jyB,8),(jyO,8),(jxH,8),(jyK,8),(jxN,8),(jxF,8),(jyu,8),(jAg,8),(jzv,8),(jzo,8),(jxZ,8),(jzD,8),(jzR,8),(jyZ,8),(jzu,8)]
theorem jxj:zc jag jjz=true:=by decide +kernel
abbrev jgF:=zm (zs jag jjz (B 4095))
abbrev jaJ:=zk jag 12 jgF
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem jnT:jgF.all (fun s=>!r9 jag.t s.2.ws)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem jnV:(jaJ.take 5).all (zt jag 12)=true:=by decide +kernel
abbrev jgG:=zk jag 11 ((jaJ.drop 5).take 1)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem jjI:((jaJ.drop 5).take 1).all (fun s=>!r9 jag.t s.2.ws)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem jjK:(jgG.take 16).all (zt jag 11)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem jjL:(jgG.drop 16).all (zt jag 11)=true:=by decide +kernel
set_option maxRecDepth 100000 in
theorem jjJ:jgG.all (zt jag 11)=true:=Bh jjK jjL
set_option maxRecDepth 100000 in
theorem jjH:((jaJ.drop 5).take 1).all (zt jag 12)=true:=ze jag 9 ((jaJ.drop 5).take 1) jjI jjJ
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem jjM:((jaJ.drop 6).take 15).all (zt jag 12)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem jjN:((jaJ.drop 21).take 4).all (zt jag 12)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem jjO:((jaJ.drop 25).take 18).all (zt jag 12)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem jjP:((jaJ.drop 43).take 7).all (zt jag 12)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem jjQ:((jaJ.drop 50).take 2).all (zt jag 12)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem jjR:(jaJ.drop 52).all (zt jag 12)=true:=by decide +kernel
set_option maxRecDepth 100000 in
theorem jnU:jaJ.all (zt jag 12)=true:=Bh jnV (m9 jjH (m9 jjM (m9 jjN (m9 jjO (m9 jjP (m9 jjQ jjR))))))
set_option maxRecDepth 100000 in
theorem jxk:jgF.all (zt jag 13)=true:=ze jag 10 jgF jnT jnU
set_option maxRecDepth 100000 in
theorem jxi:Z b8 (B 4095) 13 (B 4095):=F9 (A:=(B 4095)) (lanes:=jjz) jxj (F (a5 4095 (Ci jea)) (F (a5 4095 (Ci jdZ)) (F (a5 4095 (Ci jdY)) (F (a5 4095 (Ci jdW)) (F (a5 4095 (Ci jdV)) (F (a5 4095 (Ci jdU)) (F (a5 4095 (Ci jdR)) (F (a5 4095 (Ci jdA)) (F (a5 4095 (Ci jds)) (F (a5 4095 (Ci jcK)) (F (a5 4095 (Ci jcF)) (F (a5 4095 (Ci jcB)) (F (a5 4095 (Ci jcz)) (F (a5 4095 (Ci jbE)) (F (a5 4095 (Ci jcw)) (F (a5 4095 (Ci jct)) (F (a5 4095 (Ci jcq)) (F (a5 4095 (Ci jbl)) (F (a5 4095 (Ci jcL)) (F (a5 4095 (Ci jdX)) (F (a5 4095 (Ci jdr)) (F (a5 4095 (Ci jcJ)) (F (a5 4095 (Ci jba)) (F (a5 4095 (Ci jbU)) (F (a5 4095 (Ci jbJ)) (F (a5 4095 (Ci jcs)) (F (a5 4095 (Ci jaV)) (F (a5 4095 (Ci jaU)) (F (a5 4095 (Ci jaG)) (F (a5 4095 (Ci jbs)) (F (a5 4095 (Ci jaS)) (F (a5 4095 (Ci jaj)) (F (a5 4095 (Ci jdp)) (F (a5 4095 (Ci jcE)) (F (a5 4095 (Ci jcG)) (F (a5 4095 (Ci jdT)) (F (a5 4095 (Ci jdQ)) (F (a5 4095 (Ci jbA)) (F (a5 4095 (Ci jcy)) (F (a5 4095 (Ci jbC)) (F (a5 4095 (Ci jdJ)) (F (a5 4095 (Ci jbz)) (F (a5 4095 (Ci jdk)) (F (a5 4095 (Ci jci)) (F (a5 4095 (Ci jdj)) (F (a5 4095 (Ci jdi)) (F (a5 4095 (Ci jce)) (F (a5 4095 (Ci jdg)) (F (a5 4095 (Ci jdI)) (F (a5 4095 (Ci jbh)) (F (a5 4095 (Ci jdH)) (F (a5 4095 (Ci jdD)) (F (a5 4095 (Ci jbY)) (F (a5 4095 (Ci jbX)) (F (a5 4095 (Ci jdo)) (F (a5 4095 (Ci jdx)) (F (a5 4095 (Ci jbW)) (F (a5 4095 (Ci jcx)) (F (a5 4095 (Ci jcW)) (F (a5 4095 (Ci jbF)) (F (a5 4095 (Ci jcf)) (F (a5 4095 (Ci jcM)) (F (a5 4095 (Ci jcj)) (F (a5 4095 (Ci jaN)) (F (a5 4095 (Ci jbj)) (F (a5 4095 (Ci jbH)) (F (a5 4095 (Ci jcu)) (F (a5 4095 (Ci jby)) (F (a5 4095 (Ci jcr)) (F (a5 4095 (Ci jbP)) (F (a5 4095 (Ci jah)) (F (a5 4095 (Ci jbB)) (F (a5 4095 (Ci jbO)) (F (a5 4095 (Ci jcU)) (F (a5 4095 (Ci jcH)) (F (a5 4095 (Ci jcv)) (F (a5 4095 (Ci jdc)) (F (a5 4095 (Ci jdq)) (F (a5 4095 (Ci jcg)) (F (a5 4095 (Ci jcT)) a6)))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))) (zo jag jxk)
def jar:ZZ:=⟨jxE,889222402,33753333,jyr,jBb,0x279a69a69a59669249249248e38e49248e38e38a38a28a1861,10⟩
abbrev jiJ:List (Nat×Nat):=[(jxC,9),(jxn,9),(jxm,9),(jxO,8),(228855,8),(jAE,8),(224694,7),(jxl,8),(jyp,7),(jxv,7),(jyM,7),(jxX,7),(jyo,6),(jxq,6),(jyk,6),(95703,7),(jxB,7),(jyq,7),(jAm,6),(79059,6),(jxo,6),(jxw,6),(jxs,6),(jxA,6),(jym,4),(95680,5),(jxt,5),(74898,4),(91520,4),(jxS,4),(jyE,4),(jyD,4),(1170,3)]
theorem jtf:zc jar jiJ=true:=by decide +kernel
abbrev jcN:=zm (zr jar jiJ (B 2047))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem jjT:(jcN.take 1).all (zt jar 10)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem jjU:((jcN.drop 1).take 1).all (zt jar 10)=true:=by decide +kernel
abbrev jcP:=zk jar 9 (jcN.drop 2)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem jjW:(jcN.drop 2).all (fun s=>!r9 jar.t s.2.ws)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem jjY:(jcP.take 34).all (zt jar 9)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem jjZ:((jcP.drop 34).take 43).all (zt jar 9)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem jka:((jcP.drop 77).take 12).all (zt jar 9)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem jkb:((jcP.drop 89).take 5).all (zt jar 9)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem jkc:(jcP.drop 94).all (zt jar 9)=true:=by decide +kernel
set_option maxRecDepth 100000 in
theorem jjX:jcP.all (zt jar 9)=true:=Bh jjY (m9 jjZ (m9 jka (m9 jkb jkc)))
set_option maxRecDepth 100000 in
theorem jjV:(jcN.drop 2).all (zt jar 10)=true:=ze jar 7 (jcN.drop 2) jjW jjX
set_option maxRecDepth 100000 in
theorem jth:jcN.all (zt jar 10)=true:=Bh jjT (m9 jjU jjV)
theorem jti:U jxE (B 2047) 10:=e1 (A:=(B 2047)) (lanes:=jiJ) jtf (F (a5 2047 (Ci jaG)) (F (a5 2047 (Ci jbs)) (F (a5 2047 (Ci jaV)) (F (a5 2047 (Ci jbW)) (F (a5 2047 (Ci jbV)) (F (a5 2047 (Ci jfl)) (F (a5 2047 (Ci jbe)) (F (a5 2047 (Ci jaj)) (F (a5 2047 (Ci jbw)) (F (a5 2047 (Ci jaw)) (F (a5 2047 (Ci jbS)) (F (a5 2047 (Ci jbd)) (F (a5 2047 (Ci jbv)) (F (a5 2047 (Ci jak)) (F (a5 2047 (Ci jbp)) (F (a5 2047 (Ci jaM)) (F (a5 2047 (Ci jaB)) (F (a5 2047 (Ci jbx)) (F (a5 2047 (Ci jdN)) (F (a5 2047 (Ci jai)) (F (a5 2047 (Ci jaf)) (F (a5 2047 (Ci jap)) (F (a5 2047 (Ci jan)) (F (a5 2047 (Ci jaA)) (F (a5 2047 (Ci jbq)) (F (a5 2047 (Ci jbT)) (F (a5 2047 (Ci jaq)) (F (a5 2047 (Ci jaP)) (F (a5 2047 (Ci jbN)) (F (a5 2047 (Ci jbi)) (F (a5 2047 (Ci jbM)) (F (a5 2047 (Ci jbK)) (F (a5 2047 (Ci jaF)) a6))))))))))))))))))))))))))))))))) (zo jar jth)
theorem jtg:g0 jxE 10 13 (B 2047)=true:=by decide +kernel
theorem jte:Z b8 (B 2047) 13 (B 2047):=g5 zb zd jtg jti
def jdt:ZZ:=⟨jxm,352351490,33620181,jxJ,jxp,0x238a28a1,9⟩
abbrev jiO:List (Nat×Nat):=[(jxl,8),(jyq,7),(95703,7),(jxB,7),(jxA,6)]
theorem jtN:zc jdt jiO=true:=by decide +kernel
abbrev jiQ:=zm (zr jdt jiO (B 3071))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem jkd:(jiQ.take 3).all (zt jdt 9)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem jke:(jiQ.drop 3).all (zt jdt 9)=true:=by decide +kernel
set_option maxRecDepth 100000 in
theorem jtP:jiQ.all (zt jdt 9)=true:=Bh jkd jke
theorem jiP:U jxm (B 3071) 9:=e1 (A:=(B 3071)) (lanes:=jiO) jtN (F (a5 3071 (Ci jaj)) (F (a5 3071 (Ci jbx)) (F (a5 3071 (Ci jaM)) (F (a5 3071 (Ci jaB)) (F (a5 3071 (Ci jaA)) a6))))) (zo jdt jtP)
theorem jtO:g0 jxm 9 13 (B 3071)=true:=by decide +kernel
theorem jtM:Z b8 (B 3071) 13 (B 3071):=g5 zb zd jtO jiP
def jax:ZZ:=⟨jxG,956347906,33753337,jyr,jAW,0x279a69a69a59a69a69659249259249259648e39239249249248e38e38a38e38a2862861,10⟩
abbrev jiX:List (Nat×Nat):=[(jxu,9),(jxr,9),(jzj,8),(jxC,9),(245499,8),(jAk,8),(112347,7),(241338,7),(jyn,7),(jxl,8),(jxM,7),(jyJ,7),(704817834,7),(jxU,7),(108186,6),(jyg,6),(jxV,6),(jxK,6),(jxW,6),(178923,6),(jyp,7),(jAG,6),(jxv,7),(jyM,7),(79059,6),(104025,5),(174762,5),(jxo,6),(jxw,6),(jxs,6),(jzd,5),(jyo,6),(jxq,6),(jyk,6),(jzA,5),(jAB,5),(1690,4),(108160,4),(jAc,4),(jyl,4),(jxt,5),(74898,4),(jxS,4),(jyE,4),(jyD,4),(jym,4),(1170,3)]
theorem juz:zc jax jiX=true:=by decide +kernel
abbrev jbD:=zm (zr jax jiX (B 3583))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem jkf:(jbD.take 1).all (zt jax 10)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem jkg:((jbD.drop 1).take 1).all (zt jax 10)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem jkh:((jbD.drop 2).take 1).all (zt jax 10)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem jki:((jbD.drop 3).take 1).all (zt jax 10)=true:=by decide +kernel
abbrev jgH:=zk jax 9 (jbD.drop 4)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem jkl:(jbD.drop 4).all (fun s=>!r9 jax.t s.2.ws)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem jkn:(jgH.take 40).all (zt jax 9)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem jko:(jgH.drop 40).all (zt jax 9)=true:=by decide +kernel
set_option maxRecDepth 100000 in
theorem jkm:jgH.all (zt jax 9)=true:=Bh jkn jko
set_option maxRecDepth 100000 in
theorem jkj:(jbD.drop 4).all (zt jax 10)=true:=ze jax 7 (jbD.drop 4) jkl jkm
set_option maxRecDepth 100000 in
theorem juB:jbD.all (zt jax 10)=true:=Bh jkf (m9 jkg (m9 jkh (m9 jki jkj)))
theorem juC:U jxG (B 3583) 10:=e1 (A:=(B 3583)) (lanes:=jiX) juz (F (a5 3583 (Ci jaU)) (F (a5 3583 (Ci jaS)) (F (a5 3583 (Ci jcx)) (F (a5 3583 (Ci jaG)) (F (a5 3583 (Ci jit)) (F (a5 3583 (Ci jdK)) (F (a5 3583 (Ci jbg)) (F (a5 3583 (Ci jav)) (F (a5 3583 (Ci jbt)) (F (a5 3583 (Ci jaj)) (F (a5 3583 (Ci jaR)) (F (a5 3583 (Ci jbQ)) (F (a5 3583 (Ci jif)) (F (a5 3583 (Ci jat)) (F (a5 3583 (Ci jau)) (F (a5 3583 (Ci jbn)) (F (a5 3583 (Ci jbb)) (F (a5 3583 (Ci jaW)) (F (a5 3583 (Ci jbc)) (F (a5 3583 (Ci jdP)) (F (a5 3583 (Ci jbw)) (F (a5 3583 (Ci jfq)) (F (a5 3583 (Ci jaw)) (F (a5 3583 (Ci jbS)) (F (a5 3583 (Ci jai)) (F (a5 3583 (Ci jbu)) (F (a5 3583 (Ci jcY)) (F (a5 3583 (Ci jaf)) (F (a5 3583 (Ci jap)) (F (a5 3583 (Ci jan)) (F (a5 3583 (Ci jcm)) (F (a5 3583 (Ci jbv)) (F (a5 3583 (Ci jak)) (F (a5 3583 (Ci jbp)) (F (a5 3583 (Ci jcl)) (F (a5 3583 (Ci jeR)) (F (a5 3583 (Ci jbL)) (F (a5 3583 (Ci jaO)) (F (a5 3583 (Ci jdB)) (F (a5 3583 (Ci jaK)) (F (a5 3583 (Ci jaq)) (F (a5 3583 (Ci jaP)) (F (a5 3583 (Ci jbi)) (F (a5 3583 (Ci jbM)) (F (a5 3583 (Ci jbK)) (F (a5 3583 (Ci jbq)) (F (a5 3583 (Ci jaF)) a6))))))))))))))))))))))))))))))))))))))))))))))) (zo jax juB)
theorem juA:g0 jxG 10 13 (B 3583)=true:=by decide +kernel
theorem juy:Z b8 (B 3583) 13 (B 3583):=g5 zb zd juA juC
def jay:ZZ:=⟨jxE,889222402,33753333,jyr,jBb,0x279a69a69a59a59249249249238e48e48e38e28e38a2862861,10⟩
abbrev jjd:List (Nat×Nat):=[(jxm,9),(jxn,9),(jxO,8),(jxC,9),(228855,8),(jAE,8),(95703,7),(224694,7),(jxl,8),(jxB,7),(jyq,7),(jxX,7),(jxA,6),(jyp,7),(jAm,6),(jxv,7),(jyM,7),(79059,6),(jxo,6),(jxw,6),(jxs,6),(jyo,6),(jxq,6),(jyk,6),(95680,5),(91520,4),(jxt,5),(74898,4),(jxS,4),(jyE,4),(jyD,4),(jym,4),(1170,3)]
theorem jvk:zc jay jjd=true:=by decide +kernel
abbrev jdu:=zm (zr jay jjd (B 3839))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem jkp:(jdu.take 1).all (zt jay 10)=true:=by decide +kernel
abbrev jcQ:=zk jay 9 (jdu.drop 1)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem jkr:(jdu.drop 1).all (fun s=>!r9 jay.t s.2.ws)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem jkt:(jcQ.take 25).all (zt jay 9)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem jku:((jcQ.drop 25).take 40).all (zt jay 9)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem jkv:((jcQ.drop 65).take 29).all (zt jay 9)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem jkw:((jcQ.drop 94).take 44).all (zt jay 9)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem jkx:(jcQ.drop 138).all (zt jay 9)=true:=by decide +kernel
set_option maxRecDepth 100000 in
theorem jks:jcQ.all (zt jay 9)=true:=Bh jkt (m9 jku (m9 jkv (m9 jkw jkx)))
set_option maxRecDepth 100000 in
theorem jkq:(jdu.drop 1).all (zt jay 10)=true:=ze jay 7 (jdu.drop 1) jkr jks
set_option maxRecDepth 100000 in
theorem jvm:jdu.all (zt jay 10)=true:=Bh jkp jkq
theorem jvn:U jxE (B 3839) 10:=e1 (A:=(B 3839)) (lanes:=jjd) jvk (F (a5 3839 (Ci jaV)) (F (a5 3839 (Ci jbs)) (F (a5 3839 (Ci jbW)) (F (a5 3839 (Ci jaG)) (F (a5 3839 (Ci jbV)) (F (a5 3839 (Ci jfl)) (F (a5 3839 (Ci jaM)) (F (a5 3839 (Ci jbe)) (F (a5 3839 (Ci jaj)) (F (a5 3839 (Ci jaB)) (F (a5 3839 (Ci jbx)) (F (a5 3839 (Ci jbd)) (F (a5 3839 (Ci jaA)) (F (a5 3839 (Ci jbw)) (F (a5 3839 (Ci jdN)) (F (a5 3839 (Ci jaw)) (F (a5 3839 (Ci jbS)) (F (a5 3839 (Ci jai)) (F (a5 3839 (Ci jaf)) (F (a5 3839 (Ci jap)) (F (a5 3839 (Ci jan)) (F (a5 3839 (Ci jbv)) (F (a5 3839 (Ci jak)) (F (a5 3839 (Ci jbp)) (F (a5 3839 (Ci jbT)) (F (a5 3839 (Ci jbN)) (F (a5 3839 (Ci jaq)) (F (a5 3839 (Ci jaP)) (F (a5 3839 (Ci jbi)) (F (a5 3839 (Ci jbM)) (F (a5 3839 (Ci jbK)) (F (a5 3839 (Ci jbq)) (F (a5 3839 (Ci jaF)) a6))))))))))))))))))))))))))))))))) (zo jay jvm)
theorem jvl:g0 jxE 10 13 (B 3839)=true:=by decide +kernel
theorem jvj:Z b8 (B 3839) 13 (B 3839):=g5 zb zd jvl jvn
def jgu:ZZ:=⟨jxm,352351490,33620181,jxJ,jxp,0x238a28a1,9⟩
abbrev jji:List (Nat×Nat):=[(jxl,8),(jyq,7),(95703,7),(jxB,7),(jxA,6)]
theorem jvT:zc jgu jji=true:=by decide +kernel
abbrev jvW:=zm (zr jgu jji (B 3967))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem jvV:jvW.all (zt jgu 9)=true:=by decide +kernel
theorem jjj:U jxm (B 3967) 9:=e1 (A:=(B 3967)) (lanes:=jji) jvT (F (a5 3967 (Ci jaj)) (F (a5 3967 (Ci jbx)) (F (a5 3967 (Ci jaM)) (F (a5 3967 (Ci jaB)) (F (a5 3967 (Ci jaA)) a6))))) (zo jgu jvV)
theorem jvU:g0 jxm 9 13 (B 3967)=true:=by decide +kernel
theorem jvS:Z b8 (B 3967) 13 (B 3967):=g5 zb zd jvU jjj
def jaz:ZZ:=⟨jxE,889222402,33753333,jyr,jBb,0x279a69a69a69659249238e48e39249249238e38e28a18a2861,10⟩
abbrev jjq:List (Nat×Nat):=[(jxm,9),(jxC,9),(jxl,8),(jxO,8),(jxn,9),(228855,8),(jAE,8),(95703,7),(jyq,7),(jyp,7),(jyM,7),(79059,6),(jxo,6),(jxw,6),(jxs,6),(jyo,6),(224694,7),(jxB,7),(jAm,6),(jxv,7),(jxX,7),(jxA,6),(jxq,6),(jyk,6),(95680,5),(jxt,5),(74898,4),(91520,4),(jxS,4),(jyE,4),(jyD,4),(jym,4),(1170,3)]
theorem jwE:zc jaz jjq=true:=by decide +kernel
abbrev jbZ:=zm (zr jaz jjq (B 4031))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem jky:(jbZ.take 1).all (zt jaz 10)=true:=by decide +kernel
abbrev jeb:=zk jaz 9 ((jbZ.drop 1).take 2)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem jkA:((jbZ.drop 1).take 2).all (fun s=>!r9 jaz.t s.2.ws)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem jkC:(jeb.take 30).all (zt jaz 9)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem jkD:((jeb.drop 30).take 32).all (zt jaz 9)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem jkF:(jeb.drop 62).all (zt jaz 9)=true:=by decide +kernel
set_option maxRecDepth 100000 in
theorem jkB:jeb.all (zt jaz 9)=true:=Bh jkC (m9 jkD jkF)
set_option maxRecDepth 100000 in
theorem jkz:((jbZ.drop 1).take 2).all (zt jaz 10)=true:=ze jaz 7 ((jbZ.drop 1).take 2) jkA jkB
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem jkG:((jbZ.drop 3).take 1).all (zt jaz 10)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem jkH:(jbZ.drop 4).all (zt jaz 10)=true:=by decide +kernel
set_option maxRecDepth 100000 in
theorem jwG:jbZ.all (zt jaz 10)=true:=Bh jky (m9 jkz (m9 jkG jkH))
theorem jwH:U jxE (B 4031) 10:=e1 (A:=(B 4031)) (lanes:=jjq) jwE (F (a5 4031 (Ci jaV)) (F (a5 4031 (Ci jaG)) (F (a5 4031 (Ci jaj)) (F (a5 4031 (Ci jbW)) (F (a5 4031 (Ci jbs)) (F (a5 4031 (Ci jbV)) (F (a5 4031 (Ci jfl)) (F (a5 4031 (Ci jaM)) (F (a5 4031 (Ci jbx)) (F (a5 4031 (Ci jbw)) (F (a5 4031 (Ci jbS)) (F (a5 4031 (Ci jai)) (F (a5 4031 (Ci jaf)) (F (a5 4031 (Ci jap)) (F (a5 4031 (Ci jan)) (F (a5 4031 (Ci jbv)) (F (a5 4031 (Ci jbe)) (F (a5 4031 (Ci jaB)) (F (a5 4031 (Ci jdN)) (F (a5 4031 (Ci jaw)) (F (a5 4031 (Ci jbd)) (F (a5 4031 (Ci jaA)) (F (a5 4031 (Ci jak)) (F (a5 4031 (Ci jbp)) (F (a5 4031 (Ci jbT)) (F (a5 4031 (Ci jaq)) (F (a5 4031 (Ci jaP)) (F (a5 4031 (Ci jbN)) (F (a5 4031 (Ci jbi)) (F (a5 4031 (Ci jbM)) (F (a5 4031 (Ci jbK)) (F (a5 4031 (Ci jbq)) (F (a5 4031 (Ci jaF)) a6))))))))))))))))))))))))))))))))) (zo jaz jwG)
theorem jwF:g0 jxE 10 13 (B 4031)=true:=by decide +kernel
theorem jwD:Z b8 (B 4031) 13 (B 4031):=g5 zb zd jwF jwH
def jaD:ZZ:=⟨jAJ,jAK,jAo,jzZ,jAL,0x9a69a69a69a69a59659659659659659659659659659659659649249249249249249249249249249238e38e38a28e38e28a28a28a28a2861861861861,13⟩
abbrev jjr:List (Nat×Nat):=[(jzY,12),(jzX,12),(jzW,12),(jzU,12),(jzT,12),(jzS,12),(jzN,12),(jyj,12),(jxD,11),(jyR,11),(jyQ,11),(jyy,11),(jyP,11),(jyN,11),(jyG,11),(jyf,11),(jyV,11),(jxy,10),(jyC,10),(jyL,10),(jzV,11),(jzq,11),(jzp,10),(jxE,10),(jyv,10),(jxG,10),(jyi,10),(jyt,9),(jzl,9),(jyb,9),(jzF,9),(jys,9),(jzk,9),(jzb,9),(jzi,9),(jzL,9),(jyX,9),(jzh,9),(jzE,9),(jyd,9),(jAj,9),(jAe,9),(jxm,9),(jxu,9),(jxC,9),(jxn,9),(jxr,9),(jzc,8),(jxL,8),(jya,8),(jyB,8),(jyO,8),(jxH,8),(jyK,8),(jxN,8),(jxF,8),(jyu,8),(jAg,8),(jzv,8),(jzo,8),(jxZ,8),(jzD,8),(jzR,8),(jyZ,8),(jzu,8),(jzt,8),(jzC,8),(jAD,8),(jAC,8),(jAI,8),(jxl,8),(jzK,7),(jzf,7),(jAF,7),(jzJ,7),(jzH,7),(jze,7),(jzg,7),(jAf,7),(jAl,7)]
theorem jwJ:zc jaD jjr=true:=by decide +kernel
abbrev jgB:=zm (zs jaD jjr (B 4063))
abbrev jca:=zk jaD 12 jgB
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem jkI:jgB.all (fun s=>!r9 jaD.t s.2.ws)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem jkK:(jca.take 7).all (zt jaD 12)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem jkL:((jca.drop 7).take 11).all (zt jaD 12)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem jkM:((jca.drop 18).take 4).all (zt jaD 12)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem jkN:((jca.drop 22).take 12).all (zt jaD 12)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem jkO:((jca.drop 34).take 8).all (zt jaD 12)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem jkP:(jca.drop 42).all (zt jaD 12)=true:=by decide +kernel
set_option maxRecDepth 100000 in
theorem jkJ:jca.all (zt jaD 12)=true:=Bh jkK (m9 jkL (m9 jkM (m9 jkN (m9 jkO jkP))))
set_option maxRecDepth 100000 in
theorem jwK:jgB.all (zt jaD 13)=true:=ze jaD 10 jgB jkI jkJ
set_option maxRecDepth 100000 in
theorem jwI:Z b8 (B 4063) 13 (B 4063):=F9 (A:=(B 4063)) (lanes:=jjr) jwJ (F (a5 4063 (Ci jea)) (F (a5 4063 (Ci jdZ)) (F (a5 4063 (Ci jdY)) (F (a5 4063 (Ci jdW)) (F (a5 4063 (Ci jdV)) (F (a5 4063 (Ci jdU)) (F (a5 4063 (Ci jdR)) (F (a5 4063 (Ci jdA)) (F (a5 4063 (Ci jcF)) (F (a5 4063 (Ci jcB)) (F (a5 4063 (Ci jcz)) (F (a5 4063 (Ci jbE)) (F (a5 4063 (Ci jcw)) (F (a5 4063 (Ci jct)) (F (a5 4063 (Ci jcq)) (F (a5 4063 (Ci jbl)) (F (a5 4063 (Ci jcL)) (F (a5 4063 (Ci jbU)) (F (a5 4063 (Ci jbJ)) (F (a5 4063 (Ci jcs)) (F (a5 4063 (Ci jds)) (F (a5 4063 (Ci jcK)) (F (a5 4063 (Ci jdp)) (F (a5 4063 (Ci jdX)) (F (a5 4063 (Ci jdr)) (F (a5 4063 (Ci jcJ)) (F (a5 4063 (Ci jba)) (F (a5 4063 (Ci jbA)) (F (a5 4063 (Ci jcy)) (F (a5 4063 (Ci jbC)) (F (a5 4063 (Ci jdJ)) (F (a5 4063 (Ci jbz)) (F (a5 4063 (Ci jdk)) (F (a5 4063 (Ci jci)) (F (a5 4063 (Ci jdj)) (F (a5 4063 (Ci jdi)) (F (a5 4063 (Ci jce)) (F (a5 4063 (Ci jdg)) (F (a5 4063 (Ci jdI)) (F (a5 4063 (Ci jbh)) (F (a5 4063 (Ci jdH)) (F (a5 4063 (Ci jdD)) (F (a5 4063 (Ci jaV)) (F (a5 4063 (Ci jaU)) (F (a5 4063 (Ci jaG)) (F (a5 4063 (Ci jbs)) (F (a5 4063 (Ci jaS)) (F (a5 4063 (Ci jcj)) (F (a5 4063 (Ci jaN)) (F (a5 4063 (Ci jbj)) (F (a5 4063 (Ci jbH)) (F (a5 4063 (Ci jcu)) (F (a5 4063 (Ci jby)) (F (a5 4063 (Ci jcr)) (F (a5 4063 (Ci jbP)) (F (a5 4063 (Ci jah)) (F (a5 4063 (Ci jbB)) (F (a5 4063 (Ci jbO)) (F (a5 4063 (Ci jcU)) (F (a5 4063 (Ci jcH)) (F (a5 4063 (Ci jcv)) (F (a5 4063 (Ci jdc)) (F (a5 4063 (Ci jdq)) (F (a5 4063 (Ci jcg)) (F (a5 4063 (Ci jcT)) (F (a5 4063 (Ci jcS)) (F (a5 4063 (Ci jaL)) (F (a5 4063 (Ci jhy)) (F (a5 4063 (Ci jhw)) (F (a5 4063 (Ci jfy)) (F (a5 4063 (Ci jaj)) (F (a5 4063 (Ci jdh)) (F (a5 4063 (Ci jco)) (F (a5 4063 (Ci jfo)) (F (a5 4063 (Ci jdf)) (F (a5 4063 (Ci jdd)) (F (a5 4063 (Ci jaT)) (F (a5 4063 (Ci jcp)) (F (a5 4063 (Ci jdE)) (F (a5 4063 (Ci jdM)) a6)))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))) (zo jaD jwK)
def jcO:ZZ:=⟨jxG,956347906,33753337,jyr,jAW,0x279a69a59649a69a69a69659659249238e29249249249249248e38e38e38e38a28a1861,10⟩
abbrev jjs:List (Nat×Nat):=[(jxu,9),(jxC,9),(jxr,9),(jxl,8),(jzj,8),(jAk,8),(jyn,7),(jxM,7),(jyJ,7),(jyp,7),(704817834,7),(jxv,7),(jyM,7),(jxU,7),(jyg,6),(jxo,6),(jxw,6),(jxs,6),(jxV,6),(jyo,6),(jxK,6),(jxW,6),(jxq,6),(jyk,6),(245499,8),(112347,7),(241338,7),(jAG,6),(79059,6),(108186,6),(jzd,5),(jzA,5),(jxt,5),(jAB,5),(jxS,4),(jyE,4),(jyD,4),(jAc,4),(jym,4),(jyl,4),(178923,6),(104025,5),(174762,5),(1690,4),(74898,4),(108160,4),(1170,3)]
theorem jwM:zc jcO jjs=true:=by decide +kernel
abbrev jgC:=zm (zr jcO jjs (B 4079))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem jkQ:(jgC.take 2).all (zt jcO 10)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem jkR:((jgC.drop 2).take 1).all (zt jcO 10)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem jkS:(jgC.drop 3).all (zt jcO 10)=true:=by decide +kernel
set_option maxRecDepth 100000 in
theorem jwO:jgC.all (zt jcO 10)=true:=Bh jkQ (m9 jkR jkS)
theorem jwP:U jxG (B 4079) 10:=e1 (A:=(B 4079)) (lanes:=jjs) jwM (F (a5 4079 (Ci jaU)) (F (a5 4079 (Ci jaG)) (F (a5 4079 (Ci jaS)) (F (a5 4079 (Ci jaj)) (F (a5 4079 (Ci jcx)) (F (a5 4079 (Ci jdK)) (F (a5 4079 (Ci jbt)) (F (a5 4079 (Ci jaR)) (F (a5 4079 (Ci jbQ)) (F (a5 4079 (Ci jbw)) (F (a5 4079 (Ci jif)) (F (a5 4079 (Ci jaw)) (F (a5 4079 (Ci jbS)) (F (a5 4079 (Ci jat)) (F (a5 4079 (Ci jbn)) (F (a5 4079 (Ci jaf)) (F (a5 4079 (Ci jap)) (F (a5 4079 (Ci jan)) (F (a5 4079 (Ci jbb)) (F (a5 4079 (Ci jbv)) (F (a5 4079 (Ci jaW)) (F (a5 4079 (Ci jbc)) (F (a5 4079 (Ci jak)) (F (a5 4079 (Ci jbp)) (F (a5 4079 (Ci jit)) (F (a5 4079 (Ci jbg)) (F (a5 4079 (Ci jav)) (F (a5 4079 (Ci jfq)) (F (a5 4079 (Ci jai)) (F (a5 4079 (Ci jau)) (F (a5 4079 (Ci jcm)) (F (a5 4079 (Ci jcl)) (F (a5 4079 (Ci jaq)) (F (a5 4079 (Ci jeR)) (F (a5 4079 (Ci jbi)) (F (a5 4079 (Ci jbM)) (F (a5 4079 (Ci jbK)) (F (a5 4079 (Ci jdB)) (F (a5 4079 (Ci jbq)) (F (a5 4079 (Ci jaK)) (F (a5 4079 (Ci jdP)) (F (a5 4079 (Ci jbu)) (F (a5 4079 (Ci jcY)) (F (a5 4079 (Ci jbL)) (F (a5 4079 (Ci jaP)) (F (a5 4079 (Ci jaO)) (F (a5 4079 (Ci jaF)) a6))))))))))))))))))))))))))))))))))))))))))))))) (zo jcO jwO)
theorem jwN:g0 jxG 10 13 (B 4079)=true:=by decide +kernel
theorem jwL:Z b8 (B 4079) 13 (B 4079):=g5 zb zd jwN jwP
def jaE:ZZ:=⟨jAJ,jAK,jAo,jzZ,jAL,0x9249249249279e79e79e79e69669a69659659659659659659259259259649259659249248e39248e39249228a28e28a18e38e28a28a28a1861861861,13⟩
abbrev jjt:List (Nat×Nat):=[(jzY,12),(jzX,12),(jzW,12),(jzU,12),(jzT,12),(jzS,12),(jyj,12),(jzV,11),(jzq,11),(jxD,11),(jyy,11),(jyf,11),(jyV,11),(jyv,10),(jyi,10),(jyC,10),(jzN,12),(jyR,11),(jyQ,11),(jzp,10),(jyP,11),(jyN,11),(jyG,11),(jyU,9),(jzn,9),(jAn,9),(jxE,10),(jxG,10),(jyt,9),(jyb,9),(jxy,10),(jyL,10),(jys,9),(jzb,9),(jyX,9),(jyd,9),(jxP,8),(jyT,8),(jzQ,8),(jxm,9),(jxu,9),(jzz,8),(jzw,8),(jxC,9),(jyA,8),(jxn,9),(jyY,8),(jxr,9),(jyW,8),(jxL,8),(jya,8),(jxH,8),(jxF,8),(jyu,8),(jzv,8),(jzo,8),(jzR,8),(jzu,8),(jyS,8),(jzP,8),(jxz,7),(jyh,7),(jzm,7),(jxl,8),(jzy,7),(jza,6),(jxR,6),(jxQ,6),(jzx,6),(jAq,6),(jAt,6),(jAp,6),(jyc,6),(jzM,9),(jzl,9),(jzF,9),(jzk,9),(jzi,9),(jzL,9),(jzh,9)]
theorem jwR:zc jaE jjt=true:=by decide +kernel
abbrev jgD:=zm (zs jaE jjt (B 4087))
abbrev jcb:=zk jaE 12 jgD
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem jkT:jgD.all (fun s=>!r9 jaE.t s.2.ws)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem jkV:(jcb.take 10).all (zt jaE 12)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem jkW:((jcb.drop 10).take 9).all (zt jaE 12)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem jkY:((jcb.drop 19).take 9).all (zt jaE 12)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem jkZ:((jcb.drop 28).take 6).all (zt jaE 12)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem jla:((jcb.drop 34).take 9).all (zt jaE 12)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem jlb:(jcb.drop 43).all (zt jaE 12)=true:=by decide +kernel
set_option maxRecDepth 100000 in
theorem jkU:jcb.all (zt jaE 12)=true:=Bh jkV (m9 jkW (m9 jkY (m9 jkZ (m9 jla jlb))))
set_option maxRecDepth 100000 in
theorem jwS:jgD.all (zt jaE 13)=true:=ze jaE 10 jgD jkT jkU
set_option maxRecDepth 100000 in
theorem jwQ:Z b8 (B 4087) 13 (B 4087):=F9 (A:=(B 4087)) (lanes:=jjt) jwR (F (a5 4087 (Ci jea)) (F (a5 4087 (Ci jdZ)) (F (a5 4087 (Ci jdY)) (F (a5 4087 (Ci jdW)) (F (a5 4087 (Ci jdV)) (F (a5 4087 (Ci jdU)) (F (a5 4087 (Ci jdA)) (F (a5 4087 (Ci jds)) (F (a5 4087 (Ci jcK)) (F (a5 4087 (Ci jcF)) (F (a5 4087 (Ci jbE)) (F (a5 4087 (Ci jbl)) (F (a5 4087 (Ci jcL)) (F (a5 4087 (Ci jdr)) (F (a5 4087 (Ci jba)) (F (a5 4087 (Ci jbJ)) (F (a5 4087 (Ci jdR)) (F (a5 4087 (Ci jcB)) (F (a5 4087 (Ci jcz)) (F (a5 4087 (Ci jdp)) (F (a5 4087 (Ci jcw)) (F (a5 4087 (Ci jct)) (F (a5 4087 (Ci jcq)) (F (a5 4087 (Ci jcE)) (F (a5 4087 (Ci jcG)) (F (a5 4087 (Ci jdT)) (F (a5 4087 (Ci jdX)) (F (a5 4087 (Ci jcJ)) (F (a5 4087 (Ci jbA)) (F (a5 4087 (Ci jbC)) (F (a5 4087 (Ci jbU)) (F (a5 4087 (Ci jcs)) (F (a5 4087 (Ci jbz)) (F (a5 4087 (Ci jci)) (F (a5 4087 (Ci jce)) (F (a5 4087 (Ci jbh)) (F (a5 4087 (Ci jbY)) (F (a5 4087 (Ci jbX)) (F (a5 4087 (Ci jdo)) (F (a5 4087 (Ci jaV)) (F (a5 4087 (Ci jaU)) (F (a5 4087 (Ci jdx)) (F (a5 4087 (Ci jcW)) (F (a5 4087 (Ci jaG)) (F (a5 4087 (Ci jbF)) (F (a5 4087 (Ci jbs)) (F (a5 4087 (Ci jcf)) (F (a5 4087 (Ci jaS)) (F (a5 4087 (Ci jcM)) (F (a5 4087 (Ci jaN)) (F (a5 4087 (Ci jbj)) (F (a5 4087 (Ci jby)) (F (a5 4087 (Ci jah)) (F (a5 4087 (Ci jbB)) (F (a5 4087 (Ci jcU)) (F (a5 4087 (Ci jcH)) (F (a5 4087 (Ci jdq)) (F (a5 4087 (Ci jcT)) (F (a5 4087 (Ci jcD)) (F (a5 4087 (Ci jdm)) (F (a5 4087 (Ci jbI)) (F (a5 4087 (Ci jbo)) (F (a5 4087 (Ci jcC)) (F (a5 4087 (Ci jaj)) (F (a5 4087 (Ci jck)) (F (a5 4087 (Ci jch)) (F (a5 4087 (Ci jbf)) (F (a5 4087 (Ci jae)) (F (a5 4087 (Ci jcX)) (F (a5 4087 (Ci jfU)) (F (a5 4087 (Ci jem)) (F (a5 4087 (Ci jfT)) (F (a5 4087 (Ci jbr)) (F (a5 4087 (Ci jdQ)) (F (a5 4087 (Ci jcy)) (F (a5 4087 (Ci jdJ)) (F (a5 4087 (Ci jdk)) (F (a5 4087 (Ci jdj)) (F (a5 4087 (Ci jdi)) (F (a5 4087 (Ci jdg)) a6)))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))) (zo jaE jwS)
def jdv:ZZ:=⟨jxm,352351490,33620181,jxJ,jxp,0x238a28a1,9⟩
abbrev jju:List (Nat×Nat):=[(jxl,8),(jyq,7),(95703,7),(jxB,7),(jxA,6)]
theorem jwU:zc jdv jju=true:=by decide +kernel
abbrev jjv:=zm (zr jdv jju (B 4091))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem jlc:(jjv.take 3).all (zt jdv 9)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem jld:(jjv.drop 3).all (zt jdv 9)=true:=by decide +kernel
set_option maxRecDepth 100000 in
theorem jwW:jjv.all (zt jdv 9)=true:=Bh jlc jld
theorem jjG:U jxm (B 4091) 9:=e1 (A:=(B 4091)) (lanes:=jju) jwU (F (a5 4091 (Ci jaj)) (F (a5 4091 (Ci jbx)) (F (a5 4091 (Ci jaM)) (F (a5 4091 (Ci jaB)) (F (a5 4091 (Ci jaA)) a6))))) (zo jdv jwW)
theorem jwV:g0 jxm 9 13 (B 4091)=true:=by decide +kernel
theorem jwT:Z b8 (B 4091) 13 (B 4091):=g5 zb zd jwV jjG
def jdw:ZZ:=⟨jxP,1340674,4784341,jxx,0x20,0x22,9⟩
abbrev jjw:List (Nat×Nat):=[(jxz,7)]
theorem jwY:zc jdw jjw=true:=by decide +kernel
abbrev jjx:=zm (zr jdw jjw (B 4093))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem jle:(jjx.take 2).all (zt jdw 9)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem jlf:(jjx.drop 2).all (zt jdw 9)=true:=by decide +kernel
set_option maxRecDepth 100000 in
theorem jxa:jjx.all (zt jdw 9)=true:=Bh jle jlf
theorem jxb:U jxP (B 4093) 9:=e1 (A:=(B 4093)) (lanes:=jjw) jwY (F (a5 4093 (Ci jbI)) a6) (zo jdw jxa)
theorem jwZ:g0 jxP 9 13 (B 4093)=true:=by decide +kernel
theorem jwX:Z b8 (B 4093) 13 (B 4093):=g5 zb zd jwZ jxb
def jgE:ZZ:=⟨jxz,1312002,4718805,jyz,0x20,0x22,8⟩
abbrev jjy:List (Nat×Nat):=[(jxR,6)]
theorem jxd:zc jgE jjy=true:=by decide +kernel
abbrev jxh:=zm (zr jgE jjy (B 4094))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem jxf:jxh.all (zt jgE 8)=true:=by decide +kernel
theorem jxg:U jxz (B 4094) 8:=e1 (A:=(B 4094)) (lanes:=jjy) jxd (F (a5 4094 (Ci jbf)) a6) (zo jgE jxf)
theorem jxe:g0 jxz 8 13 (B 4094)=true:=by decide +kernel
theorem jxc:Z b8 (B 4094) 13 (B 4094):=g5 zb zd jxe jxg
def jab:ZZ:=⟨jAJ,jAK,jAo,jzZ,jAL,0x9659659659659659659659659249649249249249279a69a59659659659659249249249249249249238e38e38e38a38a28a28628a28a28a1861861861,13⟩
abbrev jiD:List (Nat×Nat):=[(jzX,12),(jzW,12),(jzU,12),(jzT,12),(jzS,12),(jzN,12),(jyj,12),(jyQ,11),(jyy,11),(jyP,11),(jyN,11),(jyG,11),(jyf,11),(jzY,12),(jzV,11),(jzq,11),(jxD,11),(jyR,11),(jzp,10),(jyV,11),(jxE,10),(jyv,10),(jxG,10),(jyi,10),(jxy,10),(jyC,10),(jyL,10),(jzk,9),(jzb,9),(jzi,9),(jzL,9),(jyX,9),(jzh,9),(jzE,9),(jyd,9),(jAj,9),(jAe,9),(jxC,9),(jxn,9),(jxr,9),(jzo,8),(jxZ,8),(jzD,8),(jzR,8),(jyZ,8),(jzu,8),(jzt,8),(jzC,8),(jAI,8),(jAl,7),(jAy,7),(jAh,7),(jzs,6),(jzn,9),(jAn,9),(jzM,9),(jyt,9),(jzl,9),(jyb,9),(jzF,9),(jys,9),(jzQ,8),(jxm,9),(jxu,9),(jxO,8),(jzj,8),(jzw,8),(jyA,8),(jyY,8),(jyW,8),(jzc,8),(jxL,8),(jya,8),(jyB,8),(jyO,8),(jxH,8),(jyK,8),(jxN,8),(jxF,8),(jyu,8)]
theorem jsz:zc jab jiD=true:=by decide +kernel
abbrev jfV:=zm (zs jab jiD (B 2015))
abbrev jac:=zk jab 12 jfV
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem jlg:jfV.all (fun s=>!r9 jab.t s.2.ws)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem jli:(jac.take 3).all (zt jab 12)=true:=by decide +kernel
abbrev jec:=zk jab 11 ((jac.drop 3).take 1)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem jlk:((jac.drop 3).take 1).all (fun s=>!r9 jab.t s.2.ws)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem jlm:(jec.take 11).all (zt jab 11)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem jln:((jec.drop 11).take 13).all (zt jab 11)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem jlo:(jec.drop 24).all (zt jab 11)=true:=by decide +kernel
set_option maxRecDepth 100000 in
theorem jll:jec.all (zt jab 11)=true:=Bh jlm (m9 jln jlo)
set_option maxRecDepth 100000 in
theorem jlj:((jac.drop 3).take 1).all (zt jab 12)=true:=ze jab 9 ((jac.drop 3).take 1) jlk jll
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem jlp:((jac.drop 4).take 2).all (zt jab 12)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem jlr:((jac.drop 6).take 1).all (zt jab 12)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem jls:((jac.drop 7).take 1).all (zt jab 12)=true:=by decide +kernel
abbrev jed:=zk jab 11 ((jac.drop 8).take 1)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem jlu:((jac.drop 8).take 1).all (fun s=>!r9 jab.t s.2.ws)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem jlw:(jed.take 20).all (zt jab 11)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem jlx:((jed.drop 20).take 9).all (zt jab 11)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem jly:(jed.drop 29).all (zt jab 11)=true:=by decide +kernel
set_option maxRecDepth 100000 in
theorem jlv:jed.all (zt jab 11)=true:=Bh jlw (m9 jlx jly)
set_option maxRecDepth 100000 in
theorem jlt:((jac.drop 8).take 1).all (zt jab 12)=true:=ze jab 9 ((jac.drop 8).take 1) jlu jlv
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem jlz:((jac.drop 9).take 5).all (zt jab 12)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem jlA:((jac.drop 14).take 3).all (zt jab 12)=true:=by decide +kernel
abbrev jcc:=zk jab 11 ((jac.drop 17).take 1)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem jlC:((jac.drop 17).take 1).all (fun s=>!r9 jab.t s.2.ws)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem jlE:(jcc.take 6).all (zt jab 11)=true:=by decide +kernel
abbrev jgI:=zk jab 10 ((jcc.drop 6).take 1)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem jlG:((jcc.drop 6).take 1).all (fun s=>!r9 jab.t s.2.ws)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem jlI:(jgI.take 28).all (zt jab 10)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem jlJ:(jgI.drop 28).all (zt jab 10)=true:=by decide +kernel
set_option maxRecDepth 100000 in
theorem jlH:jgI.all (zt jab 10)=true:=Bh jlI jlJ
set_option maxRecDepth 100000 in
theorem jlF:((jcc.drop 6).take 1).all (zt jab 11)=true:=ze jab 8 ((jcc.drop 6).take 1) jlG jlH
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem jlL:(jcc.drop 7).all (zt jab 11)=true:=by decide +kernel
set_option maxRecDepth 100000 in
theorem jlD:jcc.all (zt jab 11)=true:=Bh jlE (m9 jlF jlL)
set_option maxRecDepth 100000 in
theorem jlB:((jac.drop 17).take 1).all (zt jab 12)=true:=ze jab 9 ((jac.drop 17).take 1) jlC jlD
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem jlM:((jac.drop 18).take 1).all (zt jab 12)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem jlN:((jac.drop 19).take 2).all (zt jab 12)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem jlO:((jac.drop 21).take 2).all (zt jab 12)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem jlP:((jac.drop 23).take 2).all (zt jab 12)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem jlQ:((jac.drop 25).take 2).all (zt jab 12)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem jlR:((jac.drop 27).take 1).all (zt jab 12)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem jlS:((jac.drop 28).take 1).all (zt jab 12)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem jlT:(jac.drop 29).all (zt jab 12)=true:=by decide +kernel
set_option maxRecDepth 100000 in
theorem jlh:jac.all (zt jab 12)=true:=Bh jli (m9 jlj (m9 jlp (m9 jlr (m9 jls (m9 jlt (m9 jlz (m9 jlA (m9 jlB (m9 jlM (m9 jlN (m9 jlO (m9 jlP (m9 jlQ (m9 jlR (m9 jlS jlT)))))))))))))))
set_option maxRecDepth 100000 in
theorem jsA:jfV.all (zt jab 13)=true:=ze jab 10 jfV jlg jlh
set_option maxRecDepth 100000 in
theorem jsy:Z b8 (B 2015) 13 (B 2015):=F9 (A:=(B 2015)) (lanes:=jiD) jsz (F (a5 2015 (Ci jdZ)) (F (a5 2015 (Ci jdY)) (F (a5 2015 (Ci jdW)) (F (a5 2015 (Ci jdV)) (F (a5 2015 (Ci jdU)) (F (a5 2015 (Ci jdR)) (F (a5 2015 (Ci jdA)) (F (a5 2015 (Ci jcz)) (F (a5 2015 (Ci jbE)) (F (a5 2015 (Ci jcw)) (F (a5 2015 (Ci jct)) (F (a5 2015 (Ci jcq)) (F (a5 2015 (Ci jbl)) (F (a5 2015 (Ci jea)) (F (a5 2015 (Ci jds)) (F (a5 2015 (Ci jcK)) (F (a5 2015 (Ci jcF)) (F (a5 2015 (Ci jcB)) (F (a5 2015 (Ci jdp)) (F (a5 2015 (Ci jcL)) (F (a5 2015 (Ci jdX)) (F (a5 2015 (Ci jdr)) (F (a5 2015 (Ci jcJ)) (F (a5 2015 (Ci jba)) (F (a5 2015 (Ci jbU)) (F (a5 2015 (Ci jbJ)) (F (a5 2015 (Ci jcs)) (F (a5 2015 (Ci jdk)) (F (a5 2015 (Ci jci)) (F (a5 2015 (Ci jdj)) (F (a5 2015 (Ci jdi)) (F (a5 2015 (Ci jce)) (F (a5 2015 (Ci jdg)) (F (a5 2015 (Ci jdI)) (F (a5 2015 (Ci jbh)) (F (a5 2015 (Ci jdH)) (F (a5 2015 (Ci jdD)) (F (a5 2015 (Ci jaG)) (F (a5 2015 (Ci jbs)) (F (a5 2015 (Ci jaS)) (F (a5 2015 (Ci jcH)) (F (a5 2015 (Ci jcv)) (F (a5 2015 (Ci jdc)) (F (a5 2015 (Ci jdq)) (F (a5 2015 (Ci jcg)) (F (a5 2015 (Ci jcT)) (F (a5 2015 (Ci jcS)) (F (a5 2015 (Ci jaL)) (F (a5 2015 (Ci jfy)) (F (a5 2015 (Ci jdM)) (F (a5 2015 (Ci jeN)) (F (a5 2015 (Ci jdF)) (F (a5 2015 (Ci jcR)) (F (a5 2015 (Ci jcG)) (F (a5 2015 (Ci jdT)) (F (a5 2015 (Ci jdQ)) (F (a5 2015 (Ci jbA)) (F (a5 2015 (Ci jcy)) (F (a5 2015 (Ci jbC)) (F (a5 2015 (Ci jdJ)) (F (a5 2015 (Ci jbz)) (F (a5 2015 (Ci jdo)) (F (a5 2015 (Ci jaV)) (F (a5 2015 (Ci jaU)) (F (a5 2015 (Ci jbW)) (F (a5 2015 (Ci jcx)) (F (a5 2015 (Ci jcW)) (F (a5 2015 (Ci jbF)) (F (a5 2015 (Ci jcf)) (F (a5 2015 (Ci jcM)) (F (a5 2015 (Ci jcj)) (F (a5 2015 (Ci jaN)) (F (a5 2015 (Ci jbj)) (F (a5 2015 (Ci jbH)) (F (a5 2015 (Ci jcu)) (F (a5 2015 (Ci jby)) (F (a5 2015 (Ci jcr)) (F (a5 2015 (Ci jbP)) (F (a5 2015 (Ci jah)) (F (a5 2015 (Ci jbB)) a6)))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))) (zo jab jsA)
def jfW:ZZ:=⟨jxn,jAM,33753268,jxx,jye,jAN,9⟩
abbrev jiE:List (Nat×Nat):=[(jxX,7),(224694,7),(jxv,7),(jxB,7),(jxq,6),(jxA,6)]
theorem jsC:zc jfW jiE=true:=by decide +kernel
abbrev jsG:=zm (zr jfW jiE (B 2031))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem jsE:jsG.all (zt jfW 9)=true:=by decide +kernel
theorem jsF:U jxn (B 2031) 9:=e1 (A:=(B 2031)) (lanes:=jiE) jsC (F (a5 2031 (Ci jbd)) (F (a5 2031 (Ci jbe)) (F (a5 2031 (Ci jaw)) (F (a5 2031 (Ci jaB)) (F (a5 2031 (Ci jak)) (F (a5 2031 (Ci jaA)) a6)))))) (zo jfW jsE)
theorem jsD:g0 jxn 9 13 (B 2031)=true:=by decide +kernel
theorem jsB:Z b8 (B 2031) 13 (B 2031):=g5 zb zd jsD jsF
def jal:ZZ:=⟨jyj,5321787138,63397431549,jAX,0x20820820820820820820820820820820820820820820820820820820820820820820820820820820820820,0x29a68a28968a289a69a69e69a79a59249a69a69a69a69a69659649249649249269a49249248e38e28a2861,12⟩
abbrev jiF:List (Nat×Nat):=[(jyy,11),(jyf,11),(jyv,10),(jyi,10),(jyC,10),(jzb,9),(jyX,9),(jyd,9),(jzw,8),(jyA,8),(jyY,8),(jyW,8),(jzu,8),(jAt,6),(jAp,6),(jzz,8),(jxL,8),(jxF,8),(jzv,8),(jAa,7),(jyZ,8),(jzt,8),(jyS,8),(jxz,7),(jyh,7),(jzy,7),(jAu,6),(jza,6),(jxR,6),(jxQ,6),(jzx,6),(jAq,6),(jxK,6),(jxq,6),(jyc,6),(jzs,6),(jzc,8),(jyB,8),(22906406229,7),(jAb,6),(6555225,5),(jyg,6),(jxo,6),(323749056,5),(jyx,6),(jAs,6),(jxI,6),(jAr,6),(jyw,4),(3670030,4),(jzO,4),(jAU,7),(910,4),(1690,4),(jxS,4),(1170,3),(jAH,3)]
theorem jsI:zc jal jiF=true:=by decide +kernel
abbrev jfX:=zm (zr jal jiF (B 2039))
abbrev jaH:=zk jal 11 jfX
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem jlU:jfX.all (fun s=>!r9 jal.t s.2.ws)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem jlW:(jaH.take 3).all (zt jal 11)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem jlX:((jaH.drop 3).take 4).all (zt jal 11)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem jlY:((jaH.drop 7).take 2).all (zt jal 11)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem jlZ:((jaH.drop 9).take 6).all (zt jal 11)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem jma:((jaH.drop 15).take 4).all (zt jal 11)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem jmb:((jaH.drop 19).take 1).all (zt jal 11)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem jmd:((jaH.drop 20).take 4).all (zt jal 11)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem jme:((jaH.drop 24).take 1).all (zt jal 11)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem jmf:((jaH.drop 25).take 4).all (zt jal 11)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem jmg:((jaH.drop 29).take 7).all (zt jal 11)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem jmh:(jaH.drop 36).all (zt jal 11)=true:=by decide +kernel
set_option maxRecDepth 100000 in
theorem jlV:jaH.all (zt jal 11)=true:=Bh jlW (m9 jlX (m9 jlY (m9 jlZ (m9 jma (m9 jmb (m9 jmd (m9 jme (m9 jmf (m9 jmg jmh)))))))))
set_option maxRecDepth 100000 in
theorem jsK:jfX.all (zt jal 12)=true:=ze jal 9 jfX jlU jlV
theorem jsL:U jyj (B 2039) 12:=e1 (A:=(B 2039)) (lanes:=jiF) jsI (F (a5 2039 (Ci jbE)) (F (a5 2039 (Ci jbl)) (F (a5 2039 (Ci jdr)) (F (a5 2039 (Ci jba)) (F (a5 2039 (Ci jbJ)) (F (a5 2039 (Ci jci)) (F (a5 2039 (Ci jce)) (F (a5 2039 (Ci jbh)) (F (a5 2039 (Ci jcW)) (F (a5 2039 (Ci jbF)) (F (a5 2039 (Ci jcf)) (F (a5 2039 (Ci jcM)) (F (a5 2039 (Ci jcT)) (F (a5 2039 (Ci jem)) (F (a5 2039 (Ci jfT)) (F (a5 2039 (Ci jdx)) (F (a5 2039 (Ci jaN)) (F (a5 2039 (Ci jah)) (F (a5 2039 (Ci jcU)) (F (a5 2039 (Ci jdL)) (F (a5 2039 (Ci jcg)) (F (a5 2039 (Ci jcS)) (F (a5 2039 (Ci jcD)) (F (a5 2039 (Ci jbI)) (F (a5 2039 (Ci jbo)) (F (a5 2039 (Ci jck)) (F (a5 2039 (Ci jbG)) (F (a5 2039 (Ci jch)) (F (a5 2039 (Ci jbf)) (F (a5 2039 (Ci jae)) (F (a5 2039 (Ci jcX)) (F (a5 2039 (Ci jfU)) (F (a5 2039 (Ci jaW)) (F (a5 2039 (Ci jak)) (F (a5 2039 (Ci jbr)) (F (a5 2039 (Ci jcR)) (F (a5 2039 (Ci jcj)) (F (a5 2039 (Ci jbH)) (F (a5 2039 (Ci jjA)) (F (a5 2039 (Ci jdz)) (F (a5 2039 (Ci jdy)) (F (a5 2039 (Ci jbn)) (F (a5 2039 (Ci jaf)) (F (a5 2039 (Ci jaZ)) (F (a5 2039 (Ci jbR)) (F (a5 2039 (Ci jek)) (F (a5 2039 (Ci jaQ)) (F (a5 2039 (Ci jej)) (F (a5 2039 (Ci jas)) (F (a5 2039 (Ci jdS)) (F (a5 2039 (Ci jdl)) (F (a5 2039 (Ci jhH)) (F (a5 2039 (Ci jda)) (F (a5 2039 (Ci jbL)) (F (a5 2039 (Ci jbi)) (F (a5 2039 (Ci jaF)) (F (a5 2039 (Ci jdO)) a6))))))))))))))))))))))))))))))))))))))))))))))))))))))))) (zo jal jsK)
theorem jsJ:g0 jyj 12 13 (B 2039)=true:=by decide +kernel
theorem jsH:Z b8 (B 2039) 13 (B 2039):=g5 zb zd jsJ jsL
def jfY:ZZ:=⟨jxO,620785922,33687781,jxx,0x20,0x22,9⟩
abbrev jiG:List (Nat×Nat):=[(jyp,7)]
theorem jsN:zc jfY jiG=true:=by decide +kernel
abbrev jsR:=zm (zr jfY jiG (B 2043))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem jsP:jsR.all (zt jfY 9)=true:=by decide +kernel
theorem jsQ:U jxO (B 2043) 9:=e1 (A:=(B 2043)) (lanes:=jiG) jsN (F (a5 2043 (Ci jbw)) a6) (zo jfY jsP)
theorem jsO:g0 jxO 9 13 (B 2043)=true:=by decide +kernel
theorem jsM:Z b8 (B 2043) 13 (B 2043):=g5 zb zd jsO jsQ
def jfZ:ZZ:=⟨jxn,jAM,33753268,jxx,jye,jAN,9⟩
abbrev jiH:List (Nat×Nat):=[(jxX,7),(224694,7),(jxv,7),(jxB,7),(jxq,6),(jxA,6)]
theorem jsT:zc jfZ jiH=true:=by decide +kernel
abbrev jsX:=zm (zr jfZ jiH (B 2045))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem jsV:jsX.all (zt jfZ 9)=true:=by decide +kernel
theorem jsW:U jxn (B 2045) 9:=e1 (A:=(B 2045)) (lanes:=jiH) jsT (F (a5 2045 (Ci jbd)) (F (a5 2045 (Ci jbe)) (F (a5 2045 (Ci jaw)) (F (a5 2045 (Ci jaB)) (F (a5 2045 (Ci jak)) (F (a5 2045 (Ci jaA)) a6)))))) (zo jfZ jsV)
theorem jsU:g0 jxn 9 13 (B 2045)=true:=by decide +kernel
theorem jsS:Z b8 (B 2045) 13 (B 2045):=g5 zb zd jsU jsW
def jga:ZZ:=⟨jxn,jAM,33753268,jxx,jye,jAN,9⟩
abbrev jiI:List (Nat×Nat):=[(jxX,7),(224694,7),(jxv,7),(jxB,7),(jxq,6),(jxA,6)]
theorem jsZ:zc jga jiI=true:=by decide +kernel
abbrev jtd:=zm (zr jga jiI (B 2046))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem jtb:jtd.all (zt jga 9)=true:=by decide +kernel
theorem jtc:U jxn (B 2046) 9:=e1 (A:=(B 2046)) (lanes:=jiI) jsZ (F (a5 2046 (Ci jbd)) (F (a5 2046 (Ci jbe)) (F (a5 2046 (Ci jaw)) (F (a5 2046 (Ci jaB)) (F (a5 2046 (Ci jak)) (F (a5 2046 (Ci jaA)) a6)))))) (zo jga jtb)
theorem jta:g0 jxn 9 13 (B 2046)=true:=by decide +kernel
theorem jsY:Z b8 (B 2046) 13 (B 2046):=g5 zb zd jta jtc
def jbk:ZZ:=⟨jxy,4647318786,20434714837,jyr,0x20820820820820820820820820820820820820820820,0x279a69a69a59649249249238e38e39248e38e28a28a1,10⟩
abbrev jiK:List (Nat×Nat):=[(jxm,9),(jyB,8),(jyO,8),(jAD,8),(jxl,8),(jzJ,7),(jzH,7),(jze,7),(jxI,6),(jAr,6),(jAV,7),(95703,7),(jxB,7),(jyq,7),(jzK,7),(25082032128,6),(79059,6),(jxo,6),(jxw,6),(jxs,6),(jxA,6),(95680,5),(jxt,5),(74898,4),(91520,4),(jxS,4),(jyE,4),(jyD,4),(1170,3)]
theorem jtk:zc jbk jiK=true:=by decide +kernel
abbrev jgb:=zm (zr jbk jiK (B 3039))
abbrev jgJ:=zk jbk 9 jgb
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem jmi:jgb.all (fun s=>!r9 jbk.t s.2.ws)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem jmk:(jgJ.take 13).all (zt jbk 9)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem jml:(jgJ.drop 13).all (zt jbk 9)=true:=by decide +kernel
set_option maxRecDepth 100000 in
theorem jmj:jgJ.all (zt jbk 9)=true:=Bh jmk jml
set_option maxRecDepth 100000 in
theorem jtm:jgb.all (zt jbk 10)=true:=ze jbk 7 jgb jmi jmj
theorem jtn:U jxy (B 3039) 10:=e1 (A:=(B 3039)) (lanes:=jiK) jtk (F (a5 3039 (Ci jaV)) (F (a5 3039 (Ci jbH)) (F (a5 3039 (Ci jcu)) (F (a5 3039 (Ci jhy)) (F (a5 3039 (Ci jaj)) (F (a5 3039 (Ci jdf)) (F (a5 3039 (Ci jdd)) (F (a5 3039 (Ci jaT)) (F (a5 3039 (Ci jaQ)) (F (a5 3039 (Ci jej)) (F (a5 3039 (Ci jhP)) (F (a5 3039 (Ci jaM)) (F (a5 3039 (Ci jaB)) (F (a5 3039 (Ci jbx)) (F (a5 3039 (Ci jdh)) (F (a5 3039 (Ci jjD)) (F (a5 3039 (Ci jai)) (F (a5 3039 (Ci jaf)) (F (a5 3039 (Ci jap)) (F (a5 3039 (Ci jan)) (F (a5 3039 (Ci jaA)) (F (a5 3039 (Ci jbT)) (F (a5 3039 (Ci jaq)) (F (a5 3039 (Ci jaP)) (F (a5 3039 (Ci jbN)) (F (a5 3039 (Ci jbi)) (F (a5 3039 (Ci jbM)) (F (a5 3039 (Ci jbK)) (F (a5 3039 (Ci jaF)) a6))))))))))))))))))))))))))))) (zo jbk jtm)
theorem jtl:g0 jxy 10 13 (B 3039)=true:=by decide +kernel
theorem jtj:Z b8 (B 3039) 13 (B 3039):=g5 zb zd jtl jtn
theorem jtq:U jxm (B 3055) 9:=a4 (by decide +kernel) jiP
theorem jtp:g0 jxm 9 13 (B 3055)=true:=by decide +kernel
theorem jto:Z b8 (B 3055) 13 (B 3055):=g5 zb zd jtp jtq
def jgc:ZZ:=⟨jxz,1312002,4718805,jyz,0x20,0x22,8⟩
abbrev jiL:List (Nat×Nat):=[(jxR,6)]
theorem jts:zc jgc jiL=true:=by decide +kernel
abbrev jtw:=zm (zr jgc jiL (B 3063))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem jtu:jtw.all (zt jgc 8)=true:=by decide +kernel
theorem jtv:U jxz (B 3063) 8:=e1 (A:=(B 3063)) (lanes:=jiL) jts (F (a5 3063 (Ci jbf)) a6) (zo jgc jtu)
theorem jtt:g0 jxz 8 13 (B 3063)=true:=by decide +kernel
theorem jtr:Z b8 (B 3063) 13 (B 3063):=g5 zb zd jtt jtv
def jgd:ZZ:=⟨jxl,jyH,jyI,jxY,jxp,jzr,8⟩
abbrev jiM:List (Nat×Nat):=[(jxs,6),(jxw,6),(jxo,6),(79059,6),(jxt,5)]
theorem jty:zc jgd jiM=true:=by decide +kernel
abbrev jtC:=zm (zr jgd jiM (B 3067))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem jtA:jtC.all (zt jgd 8)=true:=by decide +kernel
theorem jtB:U jxl (B 3067) 8:=e1 (A:=(B 3067)) (lanes:=jiM) jty (F (a5 3067 (Ci jan)) (F (a5 3067 (Ci jap)) (F (a5 3067 (Ci jaf)) (F (a5 3067 (Ci jai)) (F (a5 3067 (Ci jaq)) a6))))) (zo jgd jtA)
theorem jtz:g0 jxl 8 13 (B 3067)=true:=by decide +kernel
theorem jtx:Z b8 (B 3067) 13 (B 3067):=g5 zb zd jtz jtB
def jge:ZZ:=⟨jxl,jyH,jyI,jxY,jxp,jzr,8⟩
abbrev jiN:List (Nat×Nat):=[(jxs,6),(jxw,6),(jxo,6),(79059,6),(jxt,5)]
theorem jtE:zc jge jiN=true:=by decide +kernel
abbrev jtI:=zm (zr jge jiN (B 3069))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem jtG:jtI.all (zt jge 8)=true:=by decide +kernel
theorem jtH:U jxl (B 3069) 8:=e1 (A:=(B 3069)) (lanes:=jiN) jtE (F (a5 3069 (Ci jan)) (F (a5 3069 (Ci jap)) (F (a5 3069 (Ci jaf)) (F (a5 3069 (Ci jai)) (F (a5 3069 (Ci jaq)) a6))))) (zo jge jtG)
theorem jtF:g0 jxl 8 13 (B 3069)=true:=by decide +kernel
theorem jtD:Z b8 (B 3069) 13 (B 3069):=g5 zb zd jtF jtH
theorem jtL:U jxm (B 3070) 9:=a4 (by decide +kernel) jiP
theorem jtK:g0 jxm 9 13 (B 3070)=true:=by decide +kernel
theorem jtJ:Z b8 (B 3070) 13 (B 3070):=g5 zb zd jtK jtL
def jaX:ZZ:=⟨jxH,2405888,28995813568,jxJ,jxp,0x25964922,9⟩
abbrev jiR:List (Nat×Nat):=[(jzm,7),(jzI,5),(jzB,5),(108160,4),(jzO,4)]
theorem jtR:zc jaX jiR=true:=by decide +kernel
abbrev jgf:=zm (zr jaX jiR (B 3551))
abbrev jee:=zk jaX 8 jgf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem jmm:jgf.all (fun s=>!r9 jaX.t s.2.ws)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem jmo:(jee.take 11).all (zt jaX 8)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem jmp:((jee.drop 11).take 14).all (zt jaX 8)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem jmq:(jee.drop 25).all (zt jaX 8)=true:=by decide +kernel
set_option maxRecDepth 100000 in
theorem jmn:jee.all (zt jaX 8)=true:=Bh jmo (m9 jmp jmq)
set_option maxRecDepth 100000 in
theorem jtT:jgf.all (zt jaX 9)=true:=ze jaX 6 jgf jmm jmn
theorem jtU:U jxH (B 3551) 9:=e1 (A:=(B 3551)) (lanes:=jiR) jtR (F (a5 3551 (Ci jcC)) (F (a5 3551 (Ci jde)) (F (a5 3551 (Ci jcZ)) (F (a5 3551 (Ci jaO)) (F (a5 3551 (Ci jdl)) a6))))) (zo jaX jtT)
theorem jtS:g0 jxH 9 13 (B 3551)=true:=by decide +kernel
theorem jtQ:Z b8 (B 3551) 13 (B 3551):=g5 zb zd jtS jtU
def jgg:ZZ:=⟨jxr,939566594,33753272,jxx,jyF,0x8e38e38a28a2,9⟩
abbrev jiS:List (Nat×Nat):=[(jxU,7),(241338,7),(jxv,7),(jxM,7),(jxq,6),(jxW,6),(jxK,6),(jxV,6)]
theorem jtW:zc jgg jiS=true:=by decide +kernel
abbrev jua:=zm (zr jgg jiS (B 3567))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem jtY:jua.all (zt jgg 9)=true:=by decide +kernel
theorem jtZ:U jxr (B 3567) 9:=e1 (A:=(B 3567)) (lanes:=jiS) jtW (F (a5 3567 (Ci jat)) (F (a5 3567 (Ci jav)) (F (a5 3567 (Ci jaw)) (F (a5 3567 (Ci jaR)) (F (a5 3567 (Ci jak)) (F (a5 3567 (Ci jbc)) (F (a5 3567 (Ci jaW)) (F (a5 3567 (Ci jbb)) a6)))))))) (zo jgg jtY)
theorem jtX:g0 jxr 9 13 (B 3567)=true:=by decide +kernel
theorem jtV:Z b8 (B 3567) 13 (B 3567):=g5 zb zd jtX jtZ
def jam:ZZ:=⟨jxD,4298438402,28995813597,jzG,jAW,0x289e79a79e79a69669669659649e79e59a59649249238e38e29659649238e38e38e28a2,11⟩
abbrev jiT:List (Nat×Nat):=[(jyU,9),(jyt,9),(jys,9),(jyT,8),(jxH,8),(jxF,8),(jyu,8),(jyS,8),(jzP,8),(jyh,7),(jzm,7),(jza,6),(jxQ,6),(jyc,6),(jyb,9),(jxP,8),(jxL,8),(jya,8),(jxN,8),(112347,7),(jxz,7),(jzf,7),(jzg,7),(108186,6),(jxR,6),(6555225,5),(jyx,6),(jyw,4),(3670030,4),(jzO,4),(95703,7),(jAb,6),(jAi,6),(jAd,6),(58254,5),(79059,6),(104025,5),(jxI,6),(jzI,5),(jzB,5),(910,4),(1690,4),(108160,4),(95680,5),(74898,4),(91520,4),(1170,3)]
theorem juc:zc jam jiT=true:=by decide +kernel
abbrev jgh:=zm (zr jam jiT (B 3575))
abbrev jaI:=zk jam 10 jgh
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem jmr:jgh.all (fun s=>!r9 jam.t s.2.ws)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem jmt:(jaI.take 3).all (zt jam 10)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem jmu:((jaI.drop 3).take 5).all (zt jam 10)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem jmv:((jaI.drop 8).take 4).all (zt jam 10)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem jmx:((jaI.drop 12).take 9).all (zt jam 10)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem jmy:((jaI.drop 21).take 1).all (zt jam 10)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem jmz:((jaI.drop 22).take 2).all (zt jam 10)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem jmA:((jaI.drop 24).take 7).all (zt jam 10)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem jmB:((jaI.drop 31).take 3).all (zt jam 10)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem jmC:((jaI.drop 34).take 6).all (zt jam 10)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem jmD:((jaI.drop 40).take 17).all (zt jam 10)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem jmE:(jaI.drop 57).all (zt jam 10)=true:=by decide +kernel
set_option maxRecDepth 100000 in
theorem jms:jaI.all (zt jam 10)=true:=Bh jmt (m9 jmu (m9 jmv (m9 jmx (m9 jmy (m9 jmz (m9 jmA (m9 jmB (m9 jmC (m9 jmD jmE)))))))))
set_option maxRecDepth 100000 in
theorem jue:jgh.all (zt jam 11)=true:=ze jam 8 jgh jmr jms
theorem juf:U jxD (B 3575) 11:=e1 (A:=(B 3575)) (lanes:=jiT) juc (F (a5 3575 (Ci jcE)) (F (a5 3575 (Ci jbA)) (F (a5 3575 (Ci jbz)) (F (a5 3575 (Ci jbX)) (F (a5 3575 (Ci jby)) (F (a5 3575 (Ci jah)) (F (a5 3575 (Ci jbB)) (F (a5 3575 (Ci jcD)) (F (a5 3575 (Ci jdm)) (F (a5 3575 (Ci jbo)) (F (a5 3575 (Ci jcC)) (F (a5 3575 (Ci jch)) (F (a5 3575 (Ci jae)) (F (a5 3575 (Ci jbr)) (F (a5 3575 (Ci jbC)) (F (a5 3575 (Ci jbY)) (F (a5 3575 (Ci jaN)) (F (a5 3575 (Ci jbj)) (F (a5 3575 (Ci jbP)) (F (a5 3575 (Ci jbg)) (F (a5 3575 (Ci jbI)) (F (a5 3575 (Ci jco)) (F (a5 3575 (Ci jcp)) (F (a5 3575 (Ci jau)) (F (a5 3575 (Ci jbf)) (F (a5 3575 (Ci jdy)) (F (a5 3575 (Ci jbR)) (F (a5 3575 (Ci jas)) (F (a5 3575 (Ci jdS)) (F (a5 3575 (Ci jdl)) (F (a5 3575 (Ci jaM)) (F (a5 3575 (Ci jdz)) (F (a5 3575 (Ci jdG)) (F (a5 3575 (Ci jdC)) (F (a5 3575 (Ci jdb)) (F (a5 3575 (Ci jai)) (F (a5 3575 (Ci jbu)) (F (a5 3575 (Ci jaQ)) (F (a5 3575 (Ci jde)) (F (a5 3575 (Ci jcZ)) (F (a5 3575 (Ci jda)) (F (a5 3575 (Ci jbL)) (F (a5 3575 (Ci jaO)) (F (a5 3575 (Ci jbT)) (F (a5 3575 (Ci jaP)) (F (a5 3575 (Ci jbN)) (F (a5 3575 (Ci jaF)) a6))))))))))))))))))))))))))))))))))))))))))))))) (zo jam jue)
theorem jud:g0 jxD 11 13 (B 3575)=true:=by decide +kernel
theorem jub:Z b8 (B 3575) 13 (B 3575):=g5 zb zd jud juf
def jgi:ZZ:=⟨jxu,419476994,33620185,jxJ,jyF,0x9238e28a28a1,9⟩
abbrev jiU:List (Nat×Nat):=[(jxl,8),(jyJ,7),(112347,7),(jxM,7),(jyn,7),(jxV,6),(jyg,6),(104025,5)]
theorem juh:zc jgi jiU=true:=by decide +kernel
abbrev jul:=zm (zr jgi jiU (B 3579))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem juj:jul.all (zt jgi 9)=true:=by decide +kernel
theorem juk:U jxu (B 3579) 9:=e1 (A:=(B 3579)) (lanes:=jiU) juh (F (a5 3579 (Ci jaj)) (F (a5 3579 (Ci jbQ)) (F (a5 3579 (Ci jbg)) (F (a5 3579 (Ci jaR)) (F (a5 3579 (Ci jbt)) (F (a5 3579 (Ci jbb)) (F (a5 3579 (Ci jbn)) (F (a5 3579 (Ci jbu)) a6)))))))) (zo jgi juj)
theorem jui:g0 jxu 9 13 (B 3579)=true:=by decide +kernel
theorem jug:Z b8 (B 3579) 13 (B 3579):=g5 zb zd jui juk
def jgj:ZZ:=⟨jxu,419476994,33620185,jxJ,jyF,0x9238e28a28a1,9⟩
abbrev jiV:List (Nat×Nat):=[(jxl,8),(jyJ,7),(112347,7),(jxM,7),(jyn,7),(jxV,6),(jyg,6),(104025,5)]
theorem jun:zc jgj jiV=true:=by decide +kernel
abbrev jur:=zm (zr jgj jiV (B 3581))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem jup:jur.all (zt jgj 9)=true:=by decide +kernel
theorem juq:U jxu (B 3581) 9:=e1 (A:=(B 3581)) (lanes:=jiV) jun (F (a5 3581 (Ci jaj)) (F (a5 3581 (Ci jbQ)) (F (a5 3581 (Ci jbg)) (F (a5 3581 (Ci jaR)) (F (a5 3581 (Ci jbt)) (F (a5 3581 (Ci jbb)) (F (a5 3581 (Ci jbn)) (F (a5 3581 (Ci jbu)) a6)))))))) (zo jgj jup)
theorem juo:g0 jxu 9 13 (B 3581)=true:=by decide +kernel
theorem jum:Z b8 (B 3581) 13 (B 3581):=g5 zb zd juo juq
def jgk:ZZ:=⟨jxr,939566594,33753272,jxx,jyF,0x8e38e38a28a2,9⟩
abbrev jiW:List (Nat×Nat):=[(jxU,7),(241338,7),(jxv,7),(jxM,7),(jxq,6),(jxW,6),(jxK,6),(jxV,6)]
theorem jut:zc jgk jiW=true:=by decide +kernel
abbrev jux:=zm (zr jgk jiW (B 3582))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem juv:jux.all (zt jgk 9)=true:=by decide +kernel
theorem juw:U jxr (B 3582) 9:=e1 (A:=(B 3582)) (lanes:=jiW) jut (F (a5 3582 (Ci jat)) (F (a5 3582 (Ci jav)) (F (a5 3582 (Ci jaw)) (F (a5 3582 (Ci jaR)) (F (a5 3582 (Ci jak)) (F (a5 3582 (Ci jbc)) (F (a5 3582 (Ci jaW)) (F (a5 3582 (Ci jbb)) a6)))))))) (zo jgk juv)
theorem juu:g0 jxr 9 13 (B 3582)=true:=by decide +kernel
theorem jus:Z b8 (B 3582) 13 (B 3582):=g5 zb zd juu juw
def jgl:ZZ:=⟨jxN,4295026434,27917353116,jxx,jyF,0x8e48e38a38e2,9⟩
abbrev jiY:List (Nat×Nat):=[(jzf,7),(jyx,6),(jxI,6),(jzg,7),(jAi,6),(jAd,6),(58254,5),(108186,6)]
theorem juE:zc jgl jiY=true:=by decide +kernel
abbrev juI:=zm (zr jgl jiY (B 3807))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem juG:juI.all (zt jgl 9)=true:=by decide +kernel
theorem juH:U jxN (B 3807) 9:=e1 (A:=(B 3807)) (lanes:=jiY) juE (F (a5 3807 (Ci jco)) (F (a5 3807 (Ci jbR)) (F (a5 3807 (Ci jaQ)) (F (a5 3807 (Ci jcp)) (F (a5 3807 (Ci jdG)) (F (a5 3807 (Ci jdC)) (F (a5 3807 (Ci jdb)) (F (a5 3807 (Ci jau)) a6)))))))) (zo jgl juG)
theorem juF:g0 jxN 9 13 (B 3807)=true:=by decide +kernel
theorem juD:Z b8 (B 3807) 13 (B 3807):=g5 zb zd juF juH
def jgm:ZZ:=⟨jxn,jAM,33753268,jxx,jye,jAN,9⟩
abbrev jiZ:List (Nat×Nat):=[(jxX,7),(224694,7),(jxv,7),(jxB,7),(jxq,6),(jxA,6)]
theorem juK:zc jgm jiZ=true:=by decide +kernel
abbrev juO:=zm (zr jgm jiZ (B 3823))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem juM:juO.all (zt jgm 9)=true:=by decide +kernel
theorem juN:U jxn (B 3823) 9:=e1 (A:=(B 3823)) (lanes:=jiZ) juK (F (a5 3823 (Ci jbd)) (F (a5 3823 (Ci jbe)) (F (a5 3823 (Ci jaw)) (F (a5 3823 (Ci jaB)) (F (a5 3823 (Ci jak)) (F (a5 3823 (Ci jaA)) a6)))))) (zo jgm juM)
theorem juL:g0 jxn 9 13 (B 3823)=true:=by decide +kernel
theorem juJ:Z b8 (B 3823) 13 (B 3823):=g5 zb zd juL juN
def jaC:ZZ:=⟨jxD,4298438402,28995813597,jzG,jAW,0x289e79e69a69e79e79a69659a59649279659659649249238e39659238e38e38e38a28a2,11⟩
abbrev jja:List (Nat×Nat):=[(jyU,9),(jyt,9),(jyb,9),(jys,9),(jxP,8),(jxL,8),(jya,8),(jxF,8),(jyu,8),(jyS,8),(jzP,8),(jxz,7),(jxR,6),(jyc,6),(jyT,8),(jxH,8),(jxN,8),(95703,7),(jyh,7),(jzm,7),(jzf,7),(jAb,6),(jza,6),(jxQ,6),(jyx,6),(jxI,6),(3670030,4),(112347,7),(jzg,7),(jAi,6),(jAd,6),(58254,5),(79059,6),(108186,6),(6555225,5),(95680,5),(910,4),(91520,4),(jyw,4),(jzO,4),(104025,5),(jzI,5),(jzB,5),(1690,4),(74898,4),(108160,4),(1170,3)]
theorem juQ:zc jaC jja=true:=by decide +kernel
abbrev jgn:=zm (zr jaC jja (B 3831))
abbrev jcd:=zk jaC 10 jgn
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem jmF:jgn.all (fun s=>!r9 jaC.t s.2.ws)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem jmH:(jcd.take 8).all (zt jaC 10)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem jmI:((jcd.drop 8).take 14).all (zt jaC 10)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem jmJ:((jcd.drop 22).take 8).all (zt jaC 10)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem jmK:((jcd.drop 30).take 6).all (zt jaC 10)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem jmL:((jcd.drop 36).take 15).all (zt jaC 10)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem jmM:(jcd.drop 51).all (zt jaC 10)=true:=by decide +kernel
set_option maxRecDepth 100000 in
theorem jmG:jcd.all (zt jaC 10)=true:=Bh jmH (m9 jmI (m9 jmJ (m9 jmK (m9 jmL jmM))))
set_option maxRecDepth 100000 in
theorem juS:jgn.all (zt jaC 11)=true:=ze jaC 8 jgn jmF jmG
theorem juT:U jxD (B 3831) 11:=e1 (A:=(B 3831)) (lanes:=jja) juQ (F (a5 3831 (Ci jcE)) (F (a5 3831 (Ci jbA)) (F (a5 3831 (Ci jbC)) (F (a5 3831 (Ci jbz)) (F (a5 3831 (Ci jbY)) (F (a5 3831 (Ci jaN)) (F (a5 3831 (Ci jbj)) (F (a5 3831 (Ci jah)) (F (a5 3831 (Ci jbB)) (F (a5 3831 (Ci jcD)) (F (a5 3831 (Ci jdm)) (F (a5 3831 (Ci jbI)) (F (a5 3831 (Ci jbf)) (F (a5 3831 (Ci jbr)) (F (a5 3831 (Ci jbX)) (F (a5 3831 (Ci jby)) (F (a5 3831 (Ci jbP)) (F (a5 3831 (Ci jaM)) (F (a5 3831 (Ci jbo)) (F (a5 3831 (Ci jcC)) (F (a5 3831 (Ci jco)) (F (a5 3831 (Ci jdz)) (F (a5 3831 (Ci jch)) (F (a5 3831 (Ci jae)) (F (a5 3831 (Ci jbR)) (F (a5 3831 (Ci jaQ)) (F (a5 3831 (Ci jdS)) (F (a5 3831 (Ci jbg)) (F (a5 3831 (Ci jcp)) (F (a5 3831 (Ci jdG)) (F (a5 3831 (Ci jdC)) (F (a5 3831 (Ci jdb)) (F (a5 3831 (Ci jai)) (F (a5 3831 (Ci jau)) (F (a5 3831 (Ci jdy)) (F (a5 3831 (Ci jbT)) (F (a5 3831 (Ci jda)) (F (a5 3831 (Ci jbN)) (F (a5 3831 (Ci jas)) (F (a5 3831 (Ci jdl)) (F (a5 3831 (Ci jbu)) (F (a5 3831 (Ci jde)) (F (a5 3831 (Ci jcZ)) (F (a5 3831 (Ci jbL)) (F (a5 3831 (Ci jaP)) (F (a5 3831 (Ci jaO)) (F (a5 3831 (Ci jaF)) a6))))))))))))))))))))))))))))))))))))))))))))))) (zo jaC juS)
theorem juR:g0 jxD 11 13 (B 3831)=true:=by decide +kernel
theorem juP:Z b8 (B 3831) 13 (B 3831):=g5 zb zd juR juT
theorem juW:U jxm (B 3835) 9:=a4 (by decide +kernel) jjG
theorem juV:g0 jxm 9 13 (B 3835)=true:=by decide +kernel
theorem juU:Z b8 (B 3835) 13 (B 3835):=g5 zb zd juV juW
def jgo:ZZ:=⟨jxm,352351490,33620181,jxJ,jxp,0x238a28a1,9⟩
abbrev jjb:List (Nat×Nat):=[(jxl,8),(jyq,7),(95703,7),(jxB,7),(jxA,6)]
theorem juY:zc jgo jjb=true:=by decide +kernel
abbrev jvc:=zm (zr jgo jjb (B 3837))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem jva:jvc.all (zt jgo 9)=true:=by decide +kernel
theorem jvb:U jxm (B 3837) 9:=e1 (A:=(B 3837)) (lanes:=jjb) juY (F (a5 3837 (Ci jaj)) (F (a5 3837 (Ci jbx)) (F (a5 3837 (Ci jaM)) (F (a5 3837 (Ci jaB)) (F (a5 3837 (Ci jaA)) a6))))) (zo jgo jva)
theorem juZ:g0 jxm 9 13 (B 3837)=true:=by decide +kernel
theorem juX:Z b8 (B 3837) 13 (B 3837):=g5 zb zd juZ jvb
def jgp:ZZ:=⟨jxn,jAM,33753268,jxx,jye,jAN,9⟩
abbrev jjc:List (Nat×Nat):=[(jxX,7),(224694,7),(jxv,7),(jxB,7),(jxq,6),(jxA,6)]
theorem jve:zc jgp jjc=true:=by decide +kernel
abbrev jvi:=zm (zr jgp jjc (B 3838))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem jvg:jvi.all (zt jgp 9)=true:=by decide +kernel
theorem jvh:U jxn (B 3838) 9:=e1 (A:=(B 3838)) (lanes:=jjc) jve (F (a5 3838 (Ci jbd)) (F (a5 3838 (Ci jbe)) (F (a5 3838 (Ci jaw)) (F (a5 3838 (Ci jaB)) (F (a5 3838 (Ci jak)) (F (a5 3838 (Ci jaA)) a6)))))) (zo jgp jvg)
theorem jvf:g0 jxn 9 13 (B 3838)=true:=by decide +kernel
theorem jvd:Z b8 (B 3838) 13 (B 3838):=g5 zb zd jvf jvh
def jgq:ZZ:=⟨jxy,4647318786,20434714837,jyr,0x20820820820820,0x239248e38e28a1,10⟩
abbrev jje:List (Nat×Nat):=[(jxm,9),(jyO,8),(jyB,8),(jze,7),(jzJ,7),(jzK,7),(jxI,6),(jxo,6),(jAV,7)]
theorem jvp:zc jgq jje=true:=by decide +kernel
abbrev jvt:=zm (zr jgq jje (B 3935))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem jvr:jvt.all (zt jgq 10)=true:=by decide +kernel
theorem jvs:U jxy (B 3935) 10:=e1 (A:=(B 3935)) (lanes:=jje) jvp (F (a5 3935 (Ci jaV)) (F (a5 3935 (Ci jcu)) (F (a5 3935 (Ci jbH)) (F (a5 3935 (Ci jaT)) (F (a5 3935 (Ci jdf)) (F (a5 3935 (Ci jdh)) (F (a5 3935 (Ci jaQ)) (F (a5 3935 (Ci jaf)) (F (a5 3935 (Ci jhP)) a6))))))))) (zo jgq jvr)
theorem jvq:g0 jxy 10 13 (B 3935)=true:=by decide +kernel
theorem jvo:Z b8 (B 3935) 13 (B 3935):=g5 zb zd jvq jvs
def jgr:ZZ:=⟨jxl,jyH,jyI,jxY,jxp,jzr,8⟩
abbrev jjf:List (Nat×Nat):=[(jxs,6),(jxw,6),(jxo,6),(79059,6),(jxt,5)]
theorem jvv:zc jgr jjf=true:=by decide +kernel
abbrev jvz:=zm (zr jgr jjf (B 3951))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem jvx:jvz.all (zt jgr 8)=true:=by decide +kernel
theorem jvy:U jxl (B 3951) 8:=e1 (A:=(B 3951)) (lanes:=jjf) jvv (F (a5 3951 (Ci jan)) (F (a5 3951 (Ci jap)) (F (a5 3951 (Ci jaf)) (F (a5 3951 (Ci jai)) (F (a5 3951 (Ci jaq)) a6))))) (zo jgr jvx)
theorem jvw:g0 jxl 8 13 (B 3951)=true:=by decide +kernel
theorem jvu:Z b8 (B 3951) 13 (B 3951):=g5 zb zd jvw jvy
def jgs:ZZ:=⟨jyv,890504450,46663925,jxT,jye,0x9249248a2,10⟩
abbrev jjg:List (Nat×Nat):=[(jyY,8),(jyA,8),(jxR,6),(jzx,6),(jxo,6),(jAu,6)]
theorem jvB:zc jgs jjg=true:=by decide +kernel
abbrev jvF:=zm (zr jgs jjg (B 3959))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem jvD:jvF.all (zt jgs 10)=true:=by decide +kernel
theorem jvE:U jyv (B 3959) 10:=e1 (A:=(B 3959)) (lanes:=jjg) jvB (F (a5 3959 (Ci jcf)) (F (a5 3959 (Ci jbF)) (F (a5 3959 (Ci jbf)) (F (a5 3959 (Ci jcX)) (F (a5 3959 (Ci jaf)) (F (a5 3959 (Ci jbG)) a6)))))) (zo jgs jvD)
theorem jvC:g0 jyv 10 13 (B 3959)=true:=by decide +kernel
theorem jvA:Z b8 (B 3959) 13 (B 3959):=g5 zb zd jvC jvE
theorem jvI:U jxm (B 3963) 9:=a4 (by decide +kernel) jjj
theorem jvH:g0 jxm 9 13 (B 3963)=true:=by decide +kernel
theorem jvG:Z b8 (B 3963) 13 (B 3963):=g5 zb zd jvH jvI
theorem jvL:U jxm (B 3965) 9:=a4 (by decide +kernel) jjj
theorem jvK:g0 jxm 9 13 (B 3965)=true:=by decide +kernel
theorem jvJ:Z b8 (B 3965) 13 (B 3965):=g5 zb zd jvK jvL
def jgt:ZZ:=⟨jxl,jyH,jyI,jxY,jxp,jzr,8⟩
abbrev jjh:List (Nat×Nat):=[(jxs,6),(jxw,6),(jxo,6),(79059,6),(jxt,5)]
theorem jvN:zc jgt jjh=true:=by decide +kernel
abbrev jvR:=zm (zr jgt jjh (B 3966))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem jvP:jvR.all (zt jgt 8)=true:=by decide +kernel
theorem jvQ:U jxl (B 3966) 8:=e1 (A:=(B 3966)) (lanes:=jjh) jvN (F (a5 3966 (Ci jan)) (F (a5 3966 (Ci jap)) (F (a5 3966 (Ci jaf)) (F (a5 3966 (Ci jai)) (F (a5 3966 (Ci jaq)) a6))))) (zo jgt jvP)
theorem jvO:g0 jxl 8 13 (B 3966)=true:=by decide +kernel
theorem jvM:Z b8 (B 3966) 13 (B 3966):=g5 zb zd jvO jvQ
def jaY:ZZ:=⟨jxZ,4915752962,37614649381,jxx,jAT,0x259238e28a2,9⟩
abbrev jjk:List (Nat×Nat):=[(jzK,7),(jAl,7),(jAy,7),(jyo,6),(jzs,6),(jAz,5),(jym,4)]
theorem jvY:zc jaY jjk=true:=by decide +kernel
abbrev jgv:=zm (zr jaY jjk (B 3999))
abbrev jef:=zk jaY 8 jgv
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem jmN:jgv.all (fun s=>!r9 jaY.t s.2.ws)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem jmQ:(jef.take 10).all (zt jaY 8)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem jmR:((jef.drop 10).take 18).all (zt jaY 8)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem jmS:(jef.drop 28).all (zt jaY 8)=true:=by decide +kernel
set_option maxRecDepth 100000 in
theorem jmO:jef.all (zt jaY 8)=true:=Bh jmQ (m9 jmR jmS)
set_option maxRecDepth 100000 in
theorem jwa:jgv.all (zt jaY 9)=true:=ze jaY 6 jgv jmN jmO
theorem jwb:U jxZ (B 3999) 9:=e1 (A:=(B 3999)) (lanes:=jjk) jvY (F (a5 3999 (Ci jdh)) (F (a5 3999 (Ci jdM)) (F (a5 3999 (Ci jeN)) (F (a5 3999 (Ci jbv)) (F (a5 3999 (Ci jcR)) (F (a5 3999 (Ci jeO)) (F (a5 3999 (Ci jbq)) a6))))))) (zo jaY jwa)
theorem jvZ:g0 jxZ 9 13 (B 3999)=true:=by decide +kernel
theorem jvX:Z b8 (B 3999) 13 (B 3999):=g5 zb zd jvZ jwb
def jgw:ZZ:=⟨jxl,jyH,jyI,jxY,jxp,jzr,8⟩
abbrev jjl:List (Nat×Nat):=[(jxs,6),(jxw,6),(jxo,6),(79059,6),(jxt,5)]
theorem jwd:zc jgw jjl=true:=by decide +kernel
abbrev jwh:=zm (zr jgw jjl (B 4015))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem jwf:jwh.all (zt jgw 8)=true:=by decide +kernel
theorem jwg:U jxl (B 4015) 8:=e1 (A:=(B 4015)) (lanes:=jjl) jwd (F (a5 4015 (Ci jan)) (F (a5 4015 (Ci jap)) (F (a5 4015 (Ci jaf)) (F (a5 4015 (Ci jai)) (F (a5 4015 (Ci jaq)) a6))))) (zo jgw jwf)
theorem jwe:g0 jxl 8 13 (B 4015)=true:=by decide +kernel
theorem jwc:Z b8 (B 4015) 13 (B 4015):=g5 zb zd jwe jwg
def jaa:ZZ:=⟨jAJ,jAK,jAo,jzZ,jAL,0x9659659659659659259259649249249249229e79e69669a69659659659649659249659649238e49238e49248a28a38a28618e38e28a28a2861861861,13⟩
abbrev jjm:List (Nat×Nat):=[(jzY,12),(jzX,12),(jzW,12),(jzU,12),(jzS,12),(jyj,12),(jzV,11),(jzq,11),(jxD,11),(jyy,11),(jyV,11),(jyv,10),(jyi,10),(jyC,10),(jzT,12),(jzN,12),(jyR,11),(jyQ,11),(jzp,10),(jyP,11),(jyN,11),(jyf,11),(jyU,9),(jzn,9),(jAn,9),(jxE,10),(jxG,10),(jyt,9),(jyb,9),(jxy,10),(jyL,10),(jys,9),(jzb,9),(jxP,8),(jyT,8),(jzQ,8),(jxm,9),(jxu,9),(jzz,8),(jzw,8),(jxC,9),(jyA,8),(jxL,8),(jya,8),(jxH,8),(jzo,8),(jyS,8),(jzP,8),(jxz,7),(jyh,7),(jzm,7),(jxl,8),(jzy,7),(jza,6),(jzx,6),(jAt,6),(jyG,11),(jzM,9),(jzl,9),(jzk,9),(jzi,9),(jzL,9),(jyX,9),(jzh,9),(jyd,9),(jxO,8),(jzj,8),(jxn,9),(jyY,8),(jxr,9),(jyW,8),(jzc,8),(jyB,8),(jyO,8),(jyK,8),(jxF,8),(jyu,8),(jzv,8),(jxZ,8),(jzR,8)]
theorem jwj:zc jaa jjm=true:=by decide +kernel
abbrev jgx:=zm (zs jaa jjm (B 4023))
abbrev jad:=zk jaa 12 jgx
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem jmT:jgx.all (fun s=>!r9 jaa.t s.2.ws)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem jmV:(jad.take 1).all (zt jaa 12)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem jmW:((jad.drop 1).take 1).all (zt jaa 12)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem jmX:((jad.drop 2).take 1).all (zt jaa 12)=true:=by decide +kernel
abbrev jeg:=zk jaa 11 ((jad.drop 3).take 1)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem jmZ:((jad.drop 3).take 1).all (fun s=>!r9 jaa.t s.2.ws)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem jnb:(jeg.take 16).all (zt jaa 11)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem jnc:((jeg.drop 16).take 12).all (zt jaa 11)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem jnd:(jeg.drop 28).all (zt jaa 11)=true:=by decide +kernel
set_option maxRecDepth 100000 in
theorem jna:jeg.all (zt jaa 11)=true:=Bh jnb (m9 jnc jnd)
set_option maxRecDepth 100000 in
theorem jmY:((jad.drop 3).take 1).all (zt jaa 12)=true:=ze jaa 9 ((jad.drop 3).take 1) jmZ jna
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem jne:((jad.drop 4).take 3).all (zt jaa 12)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem jnf:((jad.drop 7).take 1).all (zt jaa 12)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem jng:((jad.drop 8).take 2).all (zt jaa 12)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem jnh:((jad.drop 10).take 4).all (zt jaa 12)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem jnj:((jad.drop 14).take 2).all (zt jaa 12)=true:=by decide +kernel
abbrev jao:=zk jaa 11 ((jad.drop 16).take 3)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem jnl:((jad.drop 16).take 3).all (fun s=>!r9 jaa.t s.2.ws)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem jnn:(jao.take 1).all (zt jaa 11)=true:=by decide +kernel
abbrev jgK:=zk jaa 10 ((jao.drop 1).take 1)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem jnp:((jao.drop 1).take 1).all (fun s=>!r9 jaa.t s.2.ws)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem jnr:(jgK.take 13).all (zt jaa 10)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem jns:(jgK.drop 13).all (zt jaa 10)=true:=by decide +kernel
set_option maxRecDepth 100000 in
theorem jnq:jgK.all (zt jaa 10)=true:=Bh jnr jns
set_option maxRecDepth 100000 in
theorem jno:((jao.drop 1).take 1).all (zt jaa 11)=true:=ze jaa 8 ((jao.drop 1).take 1) jnp jnq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem jnt:((jao.drop 2).take 5).all (zt jaa 11)=true:=by decide +kernel
abbrev jgL:=zk jaa 10 ((jao.drop 7).take 1)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem jnv:((jao.drop 7).take 1).all (fun s=>!r9 jaa.t s.2.ws)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem jnx:(jgL.take 6).all (zt jaa 10)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem jny:(jgL.drop 6).all (zt jaa 10)=true:=by decide +kernel
set_option maxRecDepth 100000 in
theorem jnw:jgL.all (zt jaa 10)=true:=Bh jnx jny
set_option maxRecDepth 100000 in
theorem jnu:((jao.drop 7).take 1).all (zt jaa 11)=true:=ze jaa 8 ((jao.drop 7).take 1) jnv jnw
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem jnz:((jao.drop 8).take 5).all (zt jaa 11)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem jnA:((jao.drop 13).take 18).all (zt jaa 11)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem jnB:((jao.drop 31).take 18).all (zt jaa 11)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem jnD:((jao.drop 49).take 7).all (zt jaa 11)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem jnE:(jao.drop 56).all (zt jaa 11)=true:=by decide +kernel
set_option maxRecDepth 100000 in
theorem jnm:jao.all (zt jaa 11)=true:=Bh jnn (m9 jno (m9 jnt (m9 jnu (m9 jnz (m9 jnA (m9 jnB (m9 jnD jnE)))))))
set_option maxRecDepth 100000 in
theorem jnk:((jad.drop 16).take 3).all (zt jaa 12)=true:=ze jaa 9 ((jad.drop 16).take 3) jnl jnm
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem jnF:((jad.drop 19).take 3).all (zt jaa 12)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem jnG:((jad.drop 22).take 1).all (zt jaa 12)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem jnH:((jad.drop 23).take 1).all (zt jaa 12)=true:=by decide +kernel
abbrev jeh:=zk jaa 11 ((jad.drop 24).take 2)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem jnJ:((jad.drop 24).take 2).all (fun s=>!r9 jaa.t s.2.ws)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem jnL:(jeh.take 29).all (zt jaa 11)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem jnM:((jeh.drop 29).take 13).all (zt jaa 11)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem jnN:(jeh.drop 42).all (zt jaa 11)=true:=by decide +kernel
set_option maxRecDepth 100000 in
theorem jnK:jeh.all (zt jaa 11)=true:=Bh jnL (m9 jnM jnN)
set_option maxRecDepth 100000 in
theorem jnI:((jad.drop 24).take 2).all (zt jaa 12)=true:=ze jaa 9 ((jad.drop 24).take 2) jnJ jnK
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem jnO:((jad.drop 26).take 5).all (zt jaa 12)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem jnP:((jad.drop 31).take 1).all (zt jaa 12)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem jnQ:(jad.drop 32).all (zt jaa 12)=true:=by decide +kernel
set_option maxRecDepth 100000 in
theorem jmU:jad.all (zt jaa 12)=true:=Bh jmV (m9 jmW (m9 jmX (m9 jmY (m9 jne (m9 jnf (m9 jng (m9 jnh (m9 jnj (m9 jnk (m9 jnF (m9 jnG (m9 jnH (m9 jnI (m9 jnO (m9 jnP jnQ)))))))))))))))
set_option maxRecDepth 100000 in
theorem jwk:jgx.all (zt jaa 13)=true:=ze jaa 10 jgx jmT jmU
set_option maxRecDepth 100000 in
theorem jwi:Z b8 (B 4023) 13 (B 4023):=F9 (A:=(B 4023)) (lanes:=jjm) jwj (F (a5 4023 (Ci jea)) (F (a5 4023 (Ci jdZ)) (F (a5 4023 (Ci jdY)) (F (a5 4023 (Ci jdW)) (F (a5 4023 (Ci jdU)) (F (a5 4023 (Ci jdA)) (F (a5 4023 (Ci jds)) (F (a5 4023 (Ci jcK)) (F (a5 4023 (Ci jcF)) (F (a5 4023 (Ci jbE)) (F (a5 4023 (Ci jcL)) (F (a5 4023 (Ci jdr)) (F (a5 4023 (Ci jba)) (F (a5 4023 (Ci jbJ)) (F (a5 4023 (Ci jdV)) (F (a5 4023 (Ci jdR)) (F (a5 4023 (Ci jcB)) (F (a5 4023 (Ci jcz)) (F (a5 4023 (Ci jdp)) (F (a5 4023 (Ci jcw)) (F (a5 4023 (Ci jct)) (F (a5 4023 (Ci jbl)) (F (a5 4023 (Ci jcE)) (F (a5 4023 (Ci jcG)) (F (a5 4023 (Ci jdT)) (F (a5 4023 (Ci jdX)) (F (a5 4023 (Ci jcJ)) (F (a5 4023 (Ci jbA)) (F (a5 4023 (Ci jbC)) (F (a5 4023 (Ci jbU)) (F (a5 4023 (Ci jcs)) (F (a5 4023 (Ci jbz)) (F (a5 4023 (Ci jci)) (F (a5 4023 (Ci jbY)) (F (a5 4023 (Ci jbX)) (F (a5 4023 (Ci jdo)) (F (a5 4023 (Ci jaV)) (F (a5 4023 (Ci jaU)) (F (a5 4023 (Ci jdx)) (F (a5 4023 (Ci jcW)) (F (a5 4023 (Ci jaG)) (F (a5 4023 (Ci jbF)) (F (a5 4023 (Ci jaN)) (F (a5 4023 (Ci jbj)) (F (a5 4023 (Ci jby)) (F (a5 4023 (Ci jcH)) (F (a5 4023 (Ci jcD)) (F (a5 4023 (Ci jdm)) (F (a5 4023 (Ci jbI)) (F (a5 4023 (Ci jbo)) (F (a5 4023 (Ci jcC)) (F (a5 4023 (Ci jaj)) (F (a5 4023 (Ci jck)) (F (a5 4023 (Ci jch)) (F (a5 4023 (Ci jcX)) (F (a5 4023 (Ci jem)) (F (a5 4023 (Ci jcq)) (F (a5 4023 (Ci jdQ)) (F (a5 4023 (Ci jcy)) (F (a5 4023 (Ci jdk)) (F (a5 4023 (Ci jdj)) (F (a5 4023 (Ci jdi)) (F (a5 4023 (Ci jce)) (F (a5 4023 (Ci jdg)) (F (a5 4023 (Ci jbh)) (F (a5 4023 (Ci jbW)) (F (a5 4023 (Ci jcx)) (F (a5 4023 (Ci jbs)) (F (a5 4023 (Ci jcf)) (F (a5 4023 (Ci jaS)) (F (a5 4023 (Ci jcM)) (F (a5 4023 (Ci jcj)) (F (a5 4023 (Ci jbH)) (F (a5 4023 (Ci jcu)) (F (a5 4023 (Ci jcr)) (F (a5 4023 (Ci jah)) (F (a5 4023 (Ci jbB)) (F (a5 4023 (Ci jcU)) (F (a5 4023 (Ci jcv)) (F (a5 4023 (Ci jdq)) a6)))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))) (zo jaa jwk)
def jgy:ZZ:=⟨jxl,jyH,jyI,jxY,jxp,jzr,8⟩
abbrev jjn:List (Nat×Nat):=[(jxs,6),(jxw,6),(jxo,6),(79059,6),(jxt,5)]
theorem jwm:zc jgy jjn=true:=by decide +kernel
abbrev jwq:=zm (zr jgy jjn (B 4027))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem jwo:jwq.all (zt jgy 8)=true:=by decide +kernel
theorem jwp:U jxl (B 4027) 8:=e1 (A:=(B 4027)) (lanes:=jjn) jwm (F (a5 4027 (Ci jan)) (F (a5 4027 (Ci jap)) (F (a5 4027 (Ci jaf)) (F (a5 4027 (Ci jai)) (F (a5 4027 (Ci jaq)) a6))))) (zo jgy jwo)
theorem jwn:g0 jxl 8 13 (B 4027)=true:=by decide +kernel
theorem jwl:Z b8 (B 4027) 13 (B 4027):=g5 zb zd jwn jwp
def jgz:ZZ:=⟨jxl,jyH,jyI,jxY,jxp,jzr,8⟩
abbrev jjo:List (Nat×Nat):=[(jxs,6),(jxw,6),(jxo,6),(79059,6),(jxt,5)]
theorem jws:zc jgz jjo=true:=by decide +kernel
abbrev jww:=zm (zr jgz jjo (B 4029))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem jwu:jww.all (zt jgz 8)=true:=by decide +kernel
theorem jwv:U jxl (B 4029) 8:=e1 (A:=(B 4029)) (lanes:=jjo) jws (F (a5 4029 (Ci jan)) (F (a5 4029 (Ci jap)) (F (a5 4029 (Ci jaf)) (F (a5 4029 (Ci jai)) (F (a5 4029 (Ci jaq)) a6))))) (zo jgz jwu)
theorem jwt:g0 jxl 8 13 (B 4029)=true:=by decide +kernel
theorem jwr:Z b8 (B 4029) 13 (B 4029):=g5 zb zd jwt jwv
def jgA:ZZ:=⟨jxl,jyH,jyI,jxY,jxp,jzr,8⟩
abbrev jjp:List (Nat×Nat):=[(jxs,6),(jxw,6),(jxo,6),(79059,6),(jxt,5)]
theorem jwy:zc jgA jjp=true:=by decide +kernel
abbrev jwC:=zm (zr jgA jjp (B 4030))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem jwA:jwC.all (zt jgA 8)=true:=by decide +kernel
theorem jwB:U jxl (B 4030) 8:=e1 (A:=(B 4030)) (lanes:=jjp) jwy (F (a5 4030 (Ci jan)) (F (a5 4030 (Ci jap)) (F (a5 4030 (Ci jaf)) (F (a5 4030 (Ci jai)) (F (a5 4030 (Ci jaq)) a6))))) (zo jgA jwA)
theorem jwz:g0 jxl 8 13 (B 4030)=true:=by decide +kernel
theorem jwx:Z b8 (B 4030) 13 (B 4030):=g5 zb zd jwz jwB
abbrev zy:List Nat:=[4095,2047,3071,3583,3839,3967,4031,4063,4079,4087,4091,4093,4094,2015,2031,2039,2043,2045,2046,3039,3055,3063,3067,3069,3070,3551,3567,3575,3579,3581,3582,3807,3823,3831,3835,3837,3838,3935,3951,3959,3963,3965,3966,3999,4015,4023,4027,4029,4030]
theorem zf:d6 b8 f8 jAo jzZ 0 0 13 []=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ztop:(u0 jzZ 0 0 13 [] b8 (k5 b8 f8 [] a3)).all (fun s=>zy.any (fun m=>s.ws.map J.tt==B m))=true:=by decide +kernel
set_option maxRecDepth 100000 in
theorem Sy:c9 b8 13:=Sw zf zb ztop (F jxi (F jte (F jtM (F juy (F jvj (F jvS (F jwD (F jwI (F jwL (F jwQ (F jwT (F jwX (F jxc (F jsy (F jsB (F jsH (F jsM (F jsS (F jsY (F jtj (F jto (F jtr (F jtx (F jtD (F jtJ (F jtQ (F jtV (F jub (F jug (F jum (F jus (F juD (F juJ (F juP (F juU (F juX (F jvd (F jvo (F jvu (F jvA (F jvG (F jvJ (F jvM (F jvX (F jwc (F jwi (F jwl (F jwr (F jwx a6)))))))))))))))))))))))))))))))))))))))))))))))))
theorem refute_core (C:Circuit) (hF:∀ g ∈ C.gates,W5 g)
  (hN:PEqualNP.NotBracket.notCount C ≤ 1) (hs:C.size ≤ 13)
  (hrep:PEqualNP.Represents.Represents (fun (u:Fin 6) (v:Fin 6)=>(5321848578:ℕ).testBit (6*u.val+v.val)) C):False:=by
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
   (5321848578:ℕ).testBit (6*u.val+v.val)) C):14 ≤ C.size:=by
 by_contra h
 exact PEqualNP.Outside.V_meta_124775__k14.refute_core C
  (fun g hg=>⟨(hf g hg).1,(hf g hg).2⟩) hn (by omega) hr
def W6:PEqualNP.CircuitLowerBounds.Circuit:=⟨[⟨.or,[6,9]⟩,⟨.or,[7,0]⟩,⟨.or,[0,2]⟩,⟨.and,[14,7]⟩,⟨.or,[9,10]⟩,⟨.or,[8,4]⟩,⟨.not,[13]⟩,⟨.and,[16,1]⟩,⟨.or,[19,15]⟩,⟨.or,[2,3]⟩,⟨.and,[12,21]⟩,⟨.or,[22,17]⟩,⟨.and,[18,23]⟩,⟨.or,[20,24]⟩],25⟩
 theorem Vn:PEqualNP.MetaComplexity.FanInTwo W6:=by
  intro g hg
  simp only [W6,List.mem_cons,List.not_mem_nil,or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
end PEqualNP.Outside.V_meta_124775__k14
open PEqualNP.Outside.V_meta_124775__k14 in
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.V_meta_124775__k14 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  PEqualNP.NotBracket.notCount C ≤ 1 ∧
  C.size ≤ 14 ∧
  PEqualNP.Represents.Represents (fun (i j : Fin 6) => Nat.testBit 5321848578 (6 * i.val + j.val)) C) ∧
(∀ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C →
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C →
  PEqualNP.NotBracket.notCount C ≤ 1 →
  PEqualNP.Represents.Represents (fun (i j : Fin 6) => Nat.testBit 5321848578 (6 * i.val + j.val)) C →
  14 ≤ C.size) := by
  refine ⟨⟨W6, Vn, ?_, ?_, ?_, ?_⟩, fun C hb hrb hn hr => Vq C hb hrb hn hr⟩
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack
    decide +kernel
  · unfold PEqualNP.NotBracket.notCount
    decide +kernel
  · decide +kernel
  · unfold PEqualNP.Represents.Represents
    decide +kernel
