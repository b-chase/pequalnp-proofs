import Mathlib

namespace PEqualNP.Outside.L_lib_29429

abbrev Graph := Nat → List Nat

def base : List (List Nat) :=
  [[11, 12], [13, 14], [3, 15], [4, 16], [5, 17], [6, 7], [7, 8], [18, 19], [9, 10], [0, 10], [0, 20], [1, 2, 12], [1, 2], [2, 3, 14], [2, 3], [3, 4], [4, 5], [5, 6], [8, 9, 19], [8, 9], [0, 1]]

def Apart (m : Graph) : Prop :=
  ∃ p q : Nat → Nat, p 0 = 5 ∧ q 0 = 8 ∧
    (∀ i, p (i+1) ∈ m (p i) ∧ q (i+1) ∈ m (q i)) ∧ ∀ i j, p i ≠ q j

def closed (g : Graph) (st : Nat) : Bool :=
  (List.range 21).all fun v => !st.testBit v ||
    (g v).any fun w => decide (w < 21) && st.testBit w

private theorem walk {g m : Graph} (sub : ∀ v < 21, ∀ w ∈ g v, w ∈ m v)
    {st x : Nat} (hc : closed g st = true) (hx : x < 21) (hs : st.testBit x = true) :
    ∃ p : Nat → Nat, p 0 = x ∧ (∀ i, p (i+1) ∈ m (p i)) ∧
      ∀ i, p i < 21 ∧ st.testBit (p i) = true := by
  let V := {v : Nat // v < 21 ∧ st.testBit v = true}
  have step (v : V) : ∃ w : V, w.val ∈ m v.val := by
    have h := List.all_eq_true.mp hc v.val (List.mem_range.mpr v.property.1)
    simp only [v.property.2, Bool.not_true, Bool.false_or, List.any_eq_true,
      Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨w, hw, hb, ht⟩ := h
    exact ⟨⟨w, hb, ht⟩, sub _ v.property.1 _ hw⟩
  let seq : Nat → V := Nat.rec ⟨x, hx, hs⟩ (fun _ v => (step v).choose)
  exact ⟨fun i => (seq i).val, rfl, fun i => (step (seq i)).choose_spec,
    fun i => (seq i).property⟩

def good (g : Graph) (a b : Nat) : Bool :=
  a.testBit 5 && b.testBit 8 && closed g a && closed g b &&
    (List.range 21).all fun i => !(a.testBit i && b.testBit i)

private theorem good_sound {g m : Graph} {a b : Nat}
    (sub : ∀ v < 21, ∀ w ∈ g v, w ∈ m v) (h : good g a b = true) : Apart m := by
  simp only [good, Bool.and_eq_true, List.all_eq_true] at h
  obtain ⟨⟨⟨⟨ha, hb⟩, ca⟩, cb⟩, hd⟩ := h
  obtain ⟨p, hp, ep, sp⟩ := walk sub ca (by decide : 5 < 21) ha
  obtain ⟨q, hq, eq, sq⟩ := walk sub cb (by decide : 8 < 21) hb
  refine ⟨p, q, hp, hq, fun i => ⟨ep i, eq i⟩, ?_⟩
  intro i j hij
  have d := hd (p i) (List.mem_range.mpr (sp i).1)
  rw [(sp i).2, hij, (sq j).2] at d
  contradiction

def branches : List (List (Nat × List Nat)) := [
    [(19, [116, 117, 118, 119, 120, 121, 122, 121, 0, 0, 123, 124, 125, 126, 127, 128, 129, 130, 121, 0, 131]), (6, [89, 90, 91, 92, 2, 103, 0, 0, 0, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115]), (16, [93, 93, 93, 93, 0, 0, 94, 40, 93, 93, 95, 93, 96, 93, 97, 98, 0, 99, 100, 101, 102]), (2, [78, 79, 0, 0, 80, 78, 81, 78, 82, 78, 82, 78, 82, 83, 84, 0, 85, 86, 78, 87, 88]), (19, [62, 63, 64, 65, 66, 67, 68, 67, 0, 0, 69, 70, 71, 72, 73, 74, 75, 76, 67, 0, 77]), (17, [35, 35, 35, 35, 35, 0, 0, 6, 35, 54, 35, 35, 55, 35, 56, 57, 58, 0, 59, 60, 61]), (6, [36, 37, 38, 39, 40, 41, 0, 0, 0, 42, 43, 44, 45, 46, 47, 48, 49, 50, 51, 52, 53]), (15, [23, 24, 23, 0, 0, 25, 26, 25, 23, 25, 23, 27, 23, 28, 29, 0, 30, 31, 32, 33, 34]), (12, [9, 0, 0, 10, 11, 12, 13, 12, 9, 12, 9, 14, 0, 15, 16, 17, 18, 19, 20, 21, 22])]]

def leaves : List (List (Nat × Nat)) := [
  [(262908, 5377), (334505, 1230166), (328364, 136529), (268961, 1230166), (262844, 5441), (262908, 7425), (342697, 1230166), (350889, 1221974), (328364, 169297), (334497, 1230166), (262844, 136513), (525052, 267521), (262908, 529665), (262908, 1053953), (262896, 38149), (262896, 52487), (297637, 1197402), (262832, 38213), (262896, 36101), (262896, 46341), (262896, 54533), (363173, 1197402), (262832, 169285), (525040, 300293), (262896, 562437), (262896, 1086725), (262880, 142623), (34933, 1394570), (73834, 428949), (32884, 338827), (65640, 437143), (112, 338831)],
  [(96, 404383), (608, 667039), (1123434, 693141), (34932, 611723), (36980, 609675), (41076, 609675), (49268, 601483), (32880, 601487), (65632, 667039), (131168, 601487), (262752, 667039), (524384, 404895), (1122410, 693653), (786656, 142111), (262880, 146719), (262880, 159007), (262880, 175391), (262880, 208159), (524512, 404767), (262880, 666911), (262880, 1191199), (796927, 768), (860330, 169301), (786684, 768), (852136, 169301), (786672, 768), (786592, 169301), (786656, 768), (797951, 768), (862378, 169301), (864426, 167253), (860328, 169301)],
  [(868520, 169301), (819448, 768), (852128, 169301), (917728, 768), (1908906, 169301), (264869, 1197402), (295672, 19719), (361128, 136533), (295608, 5445), (295672, 5381), (273061, 1197402), (295672, 21765), (330405, 1197402), (295608, 136517), (295672, 529669), (295672, 1053957), (165989, 1329050), (73834, 297877), (163940, 273307), (65640, 306071), (112, 76559), (297653, 1131850), (112, 77583), (112, 80655), (112, 92943), (112, 109327), (297653, 1262922), (112, 338703), (112, 600847), (112, 1125135), (96, 273311), (131680, 562581)],
  [(1123434, 299925), (75882, 562581), (77930, 560533), (73832, 562581), (82024, 562581), (163936, 1590682), (65632, 562581), (131168, 562581), (393824, 562581), (655968, 300437), (1122410, 562581), (796863, 131904), (794814, 131904), (786620, 131904), (786616, 131904), (786608, 131904), (786592, 131904), (786656, 37653), (797887, 131904), (796862, 131904), (798910, 131904), (794812, 131904), (803004, 131904), (819384, 131904), (852128, 131904), (917728, 37653), (1845439, 131904)]]

def extend (g : Graph) (v w : Nat) : Graph := fun u => if u = v then w :: g v else g u

def check : Nat → Nat → Graph → Bool
  | 0, _, _ => false
  | d+1, idx, g =>
    if idx < 9 then
      let (v, row) := (branches.getD (idx / 32) []).getD (idx % 32) (21, [])
      decide (v < 21 ∧ (g v).length < 3) && (List.range 21).all fun w =>
        decide (w = v ∨ w ∈ g v) || check d (row.getD w 0) (extend g v w)
    else
      let k := idx - 9
      let (a, b) := (leaves.getD (k / 32) []).getD (k % 32) (0, 0)
      good g a b

private theorem step_branch {m : Graph}
    (deg : ∀ v < 21, (∀ w ∈ m v, w < 21 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (v : Nat) (hv : v < 21) (g : Graph) (hl : (g v).length < 3)
    (sub : ∀ u < 21, ∀ w ∈ g u, w ∈ m u)
    (h_all : ∀ w < 21, w ≠ v → w ∉ g v →
      (∀ u < 21, ∀ z ∈ extend g v w u, z ∈ m u) → Apart m) : Apart m := by
  have ex : ∃ w ∈ m v, w ∉ g v := by
    by_contra! h
    have hs : (m v).toFinset ⊆ (g v).toFinset := fun z hz =>
      List.mem_toFinset.mpr (h z (List.mem_toFinset.mp hz))
    have := Finset.card_le_card hs
    have := List.toFinset_card_le (l := g v)
    have := (deg v hv).2
    omega
  obtain ⟨w, hw, hn⟩ := ex
  obtain ⟨hb, hne⟩ := (deg v hv).1 w hw
  refine h_all w hb hne hn ?_
  intro u hu z hz
  by_cases he : u = v
  · subst u
    rcases (show z = w ∨ z ∈ g v by simpa [extend] using hz) with rfl | hz
    · exact hw
    · exact sub _ hv _ hz
  · exact sub _ hu _ (by simpa [extend, he] using hz)

private theorem sound {m : Graph}
    (deg : ∀ v < 21, (∀ w ∈ m v, w < 21 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (d idx : Nat) (g : Graph) (sub : ∀ v < 21, ∀ w ∈ g v, w ∈ m v)
    (hc : check d idx g = true) : Apart m := by
  induction d generalizing idx g with
  | zero => contradiction
  | succ d ih =>
    unfold check at hc
    split at hc
    · generalize (branches.getD (idx / 32) []).getD (idx % 32) (21, []) = entry at hc
      obtain ⟨v, row⟩ := entry
      obtain ⟨hh, hall⟩ := Bool.and_eq_true_iff.mp hc
      obtain ⟨hv, hl⟩ := of_decide_eq_true hh
      refine step_branch deg v hv g hl sub ?_
      intro w hb hne hn sub'
      have h := List.all_eq_true.mp hall w (List.mem_range.mpr hb)
      simp only [hne, hn, or_self, decide_false, Bool.false_or] at h
      exact ih _ _ sub' h
    · exact good_sound sub hc

private def g_0 : Graph := fun v => base.getD v []

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_0 : check 2 8 (extend g_0 9 2) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_1 : check 2 7 (extend g_0 9 4) = true := by
  decide +kernel

private def g_s1 : Graph := extend g_0 9 6

private def g_s2 : Graph := extend g_s1 19 6

private def g_s3 : Graph := extend g_s2 16 7

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_2 : check 3 5 (extend g_s3 5 8) = true := by
  decide +kernel

private theorem node_3 {m : Graph}
    (deg : ∀ v < 21, (∀ w ∈ m v, w < 21 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 21, ∀ z ∈ g_s3 u, z ∈ m u) : Apart m := by
  refine step_branch deg 5 (by decide) g_s3 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 10303) (b := 832) sub' (by decide)
  · exact good_sound (a := 8254) (b := 832) sub' (by decide)
  · exact good_sound (a := 60) (b := 832) sub' (by decide)
  · exact good_sound (a := 56) (b := 832) sub' (by decide)
  · exact good_sound (a := 48) (b := 338831) sub' (by decide)
  · exact absurd rfl hne
  · exact absurd (by decide) hn
  · exact absurd (by decide) hn
  · exact sound deg 3 5 _ sub' cert_2
  · exact good_sound (a := 35381) (b := 1656202) sub' (by decide)
  · exact good_sound (a := 11327) (b := 832) sub' (by decide)
  · exact good_sound (a := 34868) (b := 611723) sub' (by decide)
  · exact good_sound (a := 36916) (b := 609675) sub' (by decide)
  · exact good_sound (a := 41012) (b := 609675) sub' (by decide)
  · exact good_sound (a := 49204) (b := 601483) sub' (by decide)
  · exact good_sound (a := 32816) (b := 601487) sub' (by decide)
  · exact good_sound (a := 65568) (b := 169301) sub' (by decide)
  · exact good_sound (a := 131104) (b := 601487) sub' (by decide)
  · exact good_sound (a := 297525) (b := 1656202) sub' (by decide)
  · exact good_sound (a := 559669) (b := 1394058) sub' (by decide)
  · exact good_sound (a := 1122346) (b := 169301) sub' (by decide)

private theorem node_2 {m : Graph}
    (deg : ∀ v < 21, (∀ w ∈ m v, w < 21 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 21, ∀ z ∈ g_s2 u, z ∈ m u) : Apart m := by
  refine step_branch deg 16 (by decide) g_s2 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 262880) (b := 77071) sub' (by decide)
  · exact good_sound (a := 262880) (b := 77071) sub' (by decide)
  · exact good_sound (a := 262880) (b := 77071) sub' (by decide)
  · exact good_sound (a := 262880) (b := 77071) sub' (by decide)
  · exact absurd (by decide) hn
  · exact absurd (by decide) hn
  · exact good_sound (a := 297653) (b := 1131850) sub' (by decide)
  · exact node_3 deg sub'
  · exact good_sound (a := 262880) (b := 77071) sub' (by decide)
  · exact good_sound (a := 786656) (b := 76559) sub' (by decide)
  · exact good_sound (a := 262880) (b := 77071) sub' (by decide)
  · exact good_sound (a := 262880) (b := 77071) sub' (by decide)
  · exact good_sound (a := 262880) (b := 81167) sub' (by decide)
  · exact good_sound (a := 262880) (b := 77071) sub' (by decide)
  · exact good_sound (a := 262880) (b := 93455) sub' (by decide)
  · exact good_sound (a := 262880) (b := 109839) sub' (by decide)
  · exact absurd rfl hne
  · exact good_sound (a := 297653) (b := 1262922) sub' (by decide)
  · exact good_sound (a := 524512) (b := 339215) sub' (by decide)
  · exact good_sound (a := 262880) (b := 601359) sub' (by decide)
  · exact good_sound (a := 262880) (b := 1125647) sub' (by decide)

private theorem node_1 {m : Graph}
    (deg : ∀ v < 21, (∀ w ∈ m v, w < 21 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 21, ∀ z ∈ g_s1 u, z ∈ m u) : Apart m := by
  refine step_branch deg 19 (by decide) g_s1 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 796863) (b := 832) sub' (by decide)
  · exact good_sound (a := 860330) (b := 169301) sub' (by decide)
  · exact good_sound (a := 786620) (b := 832) sub' (by decide)
  · exact good_sound (a := 852136) (b := 169301) sub' (by decide)
  · exact good_sound (a := 786608) (b := 832) sub' (by decide)
  · exact good_sound (a := 786592) (b := 169301) sub' (by decide)
  · exact node_2 deg sub'
  · exact good_sound (a := 786592) (b := 169301) sub' (by decide)
  · exact absurd (by decide) hn
  · exact absurd (by decide) hn
  · exact good_sound (a := 797887) (b := 832) sub' (by decide)
  · exact good_sound (a := 862378) (b := 169301) sub' (by decide)
  · exact good_sound (a := 864426) (b := 167253) sub' (by decide)
  · exact good_sound (a := 860328) (b := 169301) sub' (by decide)
  · exact good_sound (a := 868520) (b := 169301) sub' (by decide)
  · exact good_sound (a := 819384) (b := 832) sub' (by decide)
  · exact good_sound (a := 852128) (b := 169301) sub' (by decide)
  · exact good_sound (a := 917664) (b := 832) sub' (by decide)
  · exact good_sound (a := 786592) (b := 169301) sub' (by decide)
  · exact absurd rfl hne
  · exact good_sound (a := 1908906) (b := 169301) sub' (by decide)

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_3 : check 2 4 (extend g_0 9 8) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_4 : check 2 3 (extend g_0 9 15) = true := by
  decide +kernel

private def g_s4 : Graph := extend g_0 9 17

private def g_s5 : Graph := extend g_s4 15 17

private def g_s6 : Graph := extend g_s5 4 7

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_5 : check 3 1 (extend g_s6 5 8) = true := by
  decide +kernel

private theorem node_6 {m : Graph}
    (deg : ∀ v < 21, (∀ w ∈ m v, w < 21 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 21, ∀ z ∈ g_s6 u, z ∈ m u) : Apart m := by
  refine step_branch deg 5 (by decide) g_s6 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 10303) (b := 131904) sub' (by decide)
  · exact good_sound (a := 8254) (b := 131904) sub' (by decide)
  · exact good_sound (a := 60) (b := 131904) sub' (by decide)
  · exact good_sound (a := 56) (b := 174919) sub' (by decide)
  · exact good_sound (a := 48) (b := 174919) sub' (by decide)
  · exact absurd rfl hne
  · exact absurd (by decide) hn
  · exact absurd (by decide) hn
  · exact sound deg 3 1 _ sub' cert_5
  · exact good_sound (a := 131616) (b := 562581) sub' (by decide)
  · exact good_sound (a := 11327) (b := 131904) sub' (by decide)
  · exact good_sound (a := 10302) (b := 131904) sub' (by decide)
  · exact good_sound (a := 12350) (b := 131904) sub' (by decide)
  · exact good_sound (a := 8252) (b := 131904) sub' (by decide)
  · exact good_sound (a := 16444) (b := 131904) sub' (by decide)
  · exact good_sound (a := 32824) (b := 131904) sub' (by decide)
  · exact good_sound (a := 65568) (b := 131904) sub' (by decide)
  · exact good_sound (a := 131104) (b := 562581) sub' (by decide)
  · exact good_sound (a := 393760) (b := 562581) sub' (by decide)
  · exact good_sound (a := 655904) (b := 300437) sub' (by decide)
  · exact good_sound (a := 1058879) (b := 131904) sub' (by decide)

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_6 : check 2 0 (extend g_s5 4 9) = true := by
  decide +kernel

private theorem node_5 {m : Graph}
    (deg : ∀ v < 21, (∀ w ∈ m v, w < 21 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 21, ∀ z ∈ g_s5 u, z ∈ m u) : Apart m := by
  refine step_branch deg 4 (by decide) g_s5 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 393952) (b := 38165) sub' (by decide)
  · exact good_sound (a := 393952) (b := 52503) sub' (by decide)
  · exact good_sound (a := 393952) (b := 38165) sub' (by decide)
  · exact good_sound (a := 428773) (b := 1066266) sub' (by decide)
  · exact absurd rfl hne
  · exact absurd (by decide) hn
  · exact good_sound (a := 393888) (b := 38229) sub' (by decide)
  · exact node_6 deg sub'
  · exact good_sound (a := 393952) (b := 38165) sub' (by decide)
  · exact sound deg 2 0 _ sub' cert_6
  · exact good_sound (a := 393952) (b := 38165) sub' (by decide)
  · exact good_sound (a := 393952) (b := 36117) sub' (by decide)
  · exact good_sound (a := 393952) (b := 38165) sub' (by decide)
  · exact good_sound (a := 393952) (b := 46357) sub' (by decide)
  · exact good_sound (a := 393952) (b := 54549) sub' (by decide)
  · exact good_sound (a := 393952) (b := 38165) sub' (by decide)
  · exact good_sound (a := 428773) (b := 1131802) sub' (by decide)
  · exact absurd (by decide) hn
  · exact good_sound (a := 656096) (b := 300309) sub' (by decide)
  · exact good_sound (a := 393952) (b := 562453) sub' (by decide)
  · exact good_sound (a := 393952) (b := 1086741) sub' (by decide)

private theorem node_4 {m : Graph}
    (deg : ∀ v < 21, (∀ w ∈ m v, w < 21 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 21, ∀ z ∈ g_s4 u, z ∈ m u) : Apart m := by
  refine step_branch deg 15 (by decide) g_s4 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 393952) (b := 38149) sub' (by decide)
  · exact good_sound (a := 393952) (b := 52487) sub' (by decide)
  · exact good_sound (a := 393952) (b := 38149) sub' (by decide)
  · exact absurd (by decide) hn
  · exact absurd (by decide) hn
  · exact good_sound (a := 297637) (b := 1197402) sub' (by decide)
  · exact good_sound (a := 393888) (b := 38213) sub' (by decide)
  · exact good_sound (a := 297637) (b := 1197402) sub' (by decide)
  · exact good_sound (a := 393952) (b := 38149) sub' (by decide)
  · exact good_sound (a := 297637) (b := 1197402) sub' (by decide)
  · exact good_sound (a := 393952) (b := 38149) sub' (by decide)
  · exact good_sound (a := 393952) (b := 36101) sub' (by decide)
  · exact good_sound (a := 393952) (b := 38149) sub' (by decide)
  · exact good_sound (a := 393952) (b := 46341) sub' (by decide)
  · exact good_sound (a := 393952) (b := 54533) sub' (by decide)
  · exact absurd rfl hne
  · exact good_sound (a := 363173) (b := 1197402) sub' (by decide)
  · exact node_5 deg sub'
  · exact good_sound (a := 656096) (b := 300293) sub' (by decide)
  · exact good_sound (a := 393952) (b := 562437) sub' (by decide)
  · exact good_sound (a := 393952) (b := 1086725) sub' (by decide)

private theorem node_0 {m : Graph}
    (deg : ∀ v < 21, (∀ w ∈ m v, w < 21 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 21, ∀ z ∈ g_0 u, z ∈ m u) : Apart m := by
  refine step_branch deg 9 (by decide) g_0 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact absurd (by decide) hn
  · exact good_sound (a := 336554) (b := 169301) sub' (by decide)
  · exact sound deg 2 8 _ sub' cert_0
  · exact good_sound (a := 328360) (b := 169301) sub' (by decide)
  · exact sound deg 2 7 _ sub' cert_1
  · exact good_sound (a := 262816) (b := 142687) sub' (by decide)
  · exact node_1 deg sub'
  · exact good_sound (a := 262816) (b := 142687) sub' (by decide)
  · exact sound deg 2 4 _ sub' cert_3
  · exact absurd rfl hne
  · exact absurd (by decide) hn
  · exact good_sound (a := 338602) (b := 169301) sub' (by decide)
  · exact good_sound (a := 340650) (b := 167253) sub' (by decide)
  · exact good_sound (a := 336552) (b := 169301) sub' (by decide)
  · exact good_sound (a := 344744) (b := 169301) sub' (by decide)
  · exact sound deg 2 3 _ sub' cert_4
  · exact good_sound (a := 328352) (b := 169301) sub' (by decide)
  · exact node_4 deg sub'
  · exact good_sound (a := 262816) (b := 142687) sub' (by decide)
  · exact good_sound (a := 787104) (b := 169301) sub' (by decide)
  · exact good_sound (a := 1385130) (b := 169301) sub' (by decide)

private theorem root {m : Graph}
    (deg : ∀ v < 21, (∀ w ∈ m v, w < 21 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ v < 21, ∀ w ∈ g_0 v, w ∈ m v) : Apart m :=
  node_0 deg sub

end PEqualNP.Outside.L_lib_29429

theorem PEqualNP.Outside.L_lib_29429 :
  let N : List (List ℕ) := [[11, 12], [13, 14], [3, 15], [4, 16], [5, 17], [6, 7], [7, 8], [18, 19], [9, 10], [0, 10], [0, 20], [1, 2, 12], [1, 2], [2, 3, 14], [2, 3], [3, 4], [4, 5], [5, 6], [8, 9, 19], [8, 9], [0, 1]]
  ∀ M : List (List ℕ), M.length = 21 →
    (∀ v : ℕ, v < 21 → (∀ w ∈ N.getD v [], w ∈ M.getD v []) ∧ (∀ w ∈ M.getD v [], w < 21 ∧ w ≠ v) ∧ 3 ≤ (M.getD v []).toFinset.card) →
    ∃ p q : ℕ → ℕ, p 0 = 5 ∧ q 0 = 8 ∧
      (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
      (∀ i j : ℕ, p i ≠ q j) := by
  intro N M _ h
  exact PEqualNP.Outside.L_lib_29429.root (fun v hv => (h v hv).2) (fun v hv => (h v hv).1)
