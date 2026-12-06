import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_28064

open scoped BigOperators

private def iz (a : Fin 3) : ℤ := a.val
private def mark (a b : Fin 3) : ℤ := if (iz b - iz a) % 3 = 1 then 0 else 1
private def inc (a b : Fin 3) : ℤ := 1 - 2 * mark a b

private theorem iz_ne {a b : Fin 3} (h : a ≠ b) : iz a ≠ iz b := by
  intro e
  apply h
  apply Fin.ext
  unfold iz at e
  exact_mod_cast e

private theorem inc_mod {a b : Fin 3} (hne : a ≠ b) :
    inc a b % 3 = (iz b - iz a) % 3 := by
  have ha : 0 ≤ iz a ∧ iz a < 3 := by
    unfold iz
    exact ⟨by omega, by exact_mod_cast a.isLt⟩
  have hb : 0 ≤ iz b ∧ iz b < 3 := by
    unfold iz
    exact ⟨by omega, by exact_mod_cast b.isLt⟩
  have h := iz_ne hne
  unfold inc mark
  split <;> omega

private theorem twoPaths {a b c d : Fin 3}
    (hab : a ≠ b) (hbc : b ≠ c) (had : a ≠ d) (hdc : d ≠ c) :
    inc a b + inc b c = inc a d + inc d c := by
  have h1 := inc_mod hab
  have h2 := inc_mod hbc
  have h3 := inc_mod had
  have h4 := inc_mod hdc
  have hmod : (inc a b + inc b c - inc a d - inc d c) % 3 = 0 := by omega
  clear h1 h2 h3 h4
  unfold inc mark at *
  split at hmod <;> split at hmod <;> split at hmod <;> split at hmod <;> omega

variable {n : ℕ} [NeZero n]

private theorem shiftSum (f : Fin n → ℤ) : (∑ i, f (i + 1)) = ∑ i, f i :=
  Equiv.sum_comp (Equiv.addRight (1 : Fin n)) f

private def cross (a b : Fin n → Fin 3) : Prop :=
  ∀ i, a i ≠ b (i + 1) ∧ b i ≠ a (i + 1)

private theorem cross_swap {a b : Fin n → Fin 3} (h : cross a b) : cross b a :=
  fun i => (h i).symm

private def wsum (a b : Fin n → Fin 3) : ℤ :=
  ∑ i, (inc (a i) (b (i + 1)) + inc (b (i + 1)) (a (i + 1 + 1)))

private theorem wsum_swap (a b : Fin n → Fin 3) : wsum a b = wsum b a := by
  unfold wsum
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib]
  rw [shiftSum (fun i => inc (b i) (a (i + 1))), shiftSum (fun i => inc (a i) (b (i + 1)))]
  exact Int.add_comm _ _

private theorem wsum_move {a b c : Fin n → Fin 3} (hab : cross a b) (hac : cross a c) :
    wsum a b = wsum a c := by
  apply Finset.sum_congr rfl
  intro i _
  exact twoPaths (hab i).1 (hab (i+1)).2 (hac i).1 (hac (i+1)).2

private theorem wsum_apex {a b : Fin n → Fin 3} {p : Fin 3}
    (hab : cross a b) (hap : ∀ i, a i ≠ p) : wsum a b = 0 := by
  rw [wsum_move hab (c := fun _ => p) (fun i => ⟨hap i, (hap (i+1)).symm⟩)]
  unfold wsum
  have hc (u : Fin 3) (hu : u ≠ p) : inc u p + inc p u = 0 := by
    have h1 := inc_mod hu
    have h2 := inc_mod hu.symm
    have hm : (inc u p + inc p u) % 3 = 0 := by omega
    clear h1 h2
    unfold inc mark at *
    split at hm <;> split at hm <;> omega
  rw [Finset.sum_add_distrib]
  rw [shiftSum (fun i => inc p (a (i + 1))), shiftSum (fun i => inc p (a i))]
  rw [← Finset.sum_add_distrib]
  simp only [hc _ (hap _), Finset.sum_const_zero]

private theorem wsum_bottom (a : Fin n → Fin 3) (hn : n % 2 = 1) : wsum a a ≠ 0 := by
  unfold wsum
  rw [Finset.sum_add_distrib, shiftSum (fun i => inc (a i) (a (i + 1)))]
  have hm : (∑ i, inc (a i) (a (i + 1))) = (n : ℤ) - 2 * ∑ i, mark (a i) (a (i + 1)) := by
    simp only [inc, Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul, mul_one]
  rw [hm]
  omega

private theorem wsum_zero {rows : ℕ → Fin n → Fin 3} (h : ℕ) (p : Fin 3)
    (hcross : ∀ j < h, cross (rows j) (rows (j+1))) (hap : ∀ i, rows h i ≠ p)
    (hbase : cross (rows 0) (rows 0)) : wsum (rows 0) (rows 0) = 0 := by
  by_cases hh : h = 0
  · subst h
    exact wsum_apex hbase hap
  have path : ∀ j < h, wsum (rows j) (rows (j+1)) = wsum (rows 0) (rows 0) := by
    intro j
    induction j with
    | zero => exact fun hj => wsum_move (hcross 0 hj) hbase
    | succ j ih =>
      intro hj
      have hj' : j < h := by omega
      exact (wsum_move (hcross (j+1) hj) (cross_swap (hcross j hj'))).trans
        ((wsum_swap _ _).trans (ih hj'))
  have ht : h - 1 + 1 = h := by omega
  have hlast : h - 1 < h := by omega
  have hf := path (h - 1) hlast
  have hs := hcross (h - 1) hlast
  rw [ht] at hf hs
  rw [← hf, wsum_swap (rows (h - 1)) (rows h)]
  exact wsum_apex (cross_swap hs) hap

private theorem layered {rows : ℕ → Fin n → Fin 3} (h : ℕ) (p : Fin 3) (hn : n % 2 = 1)
    (hcross : ∀ j < h, cross (rows j) (rows (j+1))) (hap : ∀ i, rows h i ≠ p)
    (hbase : ∀ i, rows 0 i ≠ rows 0 (i+1)) : False :=
  wsum_bottom (rows 0) hn (wsum_zero h p hcross hap fun i => ⟨hbase i,hbase i⟩)

private def HasEdge (E : List (Nat × Nat)) (u v : Nat) : Prop :=
  (u, v) ∈ E ∨ (v, u) ∈ E

private instance (E : List (Nat × Nat)) (u v : Nat) : Decidable (HasEdge E u v) :=
  inferInstanceAs (Decidable ((u, v) ∈ E ∨ (v, u) ∈ E))

private theorem edge_ne {E : List (Nat × Nat)} {col : Nat → Fin 3}
    (proper : ∀ e ∈ E, col e.1 ≠ col e.2) {u v : Nat} (h : HasEdge E u v) :
    col u ≠ col v := by
  rcases h with h | h
  · exact proper (u,v) h
  · exact (proper (v,u) h).symm

private theorem obstruction (E : List (Nat × Nat)) (rows : Nat → Fin n → Nat)
    (h : Nat) (apex : Nat) (odd : n % 2 = 1)
    (base : ∀ i, HasEdge E (rows 0 i) (rows 0 (i + 1)))
    (between : ∀ j : Fin h, ∀ i, HasEdge E (rows j.val i) (rows (j.val + 1) (i + 1)) ∧
      HasEdge E (rows (j.val + 1) i) (rows j.val (i + 1)))
    (top : ∀ i, HasEdge E (rows h i) apex) :
    ¬ ∃ col : Nat → Fin 3, ∀ e ∈ E, col e.1 ≠ col e.2 := by
  rintro ⟨col, proper⟩
  apply layered (rows := fun j i => col (rows j i)) h (col apex) odd
  · intro j hj i
    exact ⟨edge_ne proper (between ⟨j,hj⟩ i).1, edge_ne proper (between ⟨j,hj⟩ i).2⟩
  · exact fun i => edge_ne proper (top i)
  · exact fun i => edge_ne proper (base i)

private theorem hajos (E : List (Nat × Nat)) (g u v : Nat)
    (left : ¬ ∃ col : Nat → Fin 3, ∀ e ∈ ((g,u) :: E), col e.1 ≠ col e.2)
    (right : ¬ ∃ col : Nat → Fin 3, ∀ e ∈ ((g,v) :: E), col e.1 ≠ col e.2)
    (join : HasEdge E u v) : ¬ ∃ col : Nat → Fin 3, ∀ e ∈ E, col e.1 ≠ col e.2 := by
  rintro ⟨col, proper⟩
  have eqLeft : col g = col u := by
    by_contra h
    apply left
    refine ⟨col, ?_⟩
    intro e he
    rcases List.mem_cons.mp he with rfl | he
    · exact h
    · exact proper e he
  have eqRight : col g = col v := by
    by_contra h
    apply right
    refine ⟨col, ?_⟩
    intro e he
    rcases List.mem_cons.mp he with rfl | he
    · exact h
    · exact proper e he
  exact edge_ne proper join (eqLeft.symm.trans eqRight)

private def part0 (j : Nat) (i : Fin 13) : Nat := (([[0, 33, 61, 12, 73, 81, 94, 75, 6, 24, 78, 28, 89], [2, 90, 72, 84, 55, 52, 42, 17, 87, 14, 83, 47, 46], [1, 58, 56, 85, 68, 67, 95, 7, 53, 62, 31, 15, 69], [18, 51, 23, 4, 97, 96, 20, 92, 26, 54, 82, 74, 10], [59, 5, 32, 93, 27, 80, 60, 79, 25, 98, 22, 57, 50], [86, 21, 30, 40, 71, 36, 64, 45, 16, 11, 70, 44, 29]] : List (List Nat)).getD j []).getD i.val 0

private theorem cert0 : ¬ ∃ col : Nat → Fin 3, ∀ e ∈ ((46, 1) :: [(0, 33), (0, 46), (0, 89), (0, 90), (1, 10), (1, 49), (1, 51), (1, 90), (2, 33), (2, 58), (2, 69), (2, 89), (3, 9), (3, 13), (3, 34), (3, 37), (4, 27), (4, 32), (4, 56), (4, 68), (5, 18), (5, 23), (5, 30), (5, 86), (6, 14), (6, 17), (6, 24), (6, 75), (7, 20), (7, 26), (7, 42), (7, 87), (8, 9), (8, 35), (8, 76), (9, 48), (9, 65), (10, 15), (10, 57), (10, 59), (11, 22), (11, 25), (11, 39), (12, 55), (12, 61), (12, 72), (12, 73), (13, 43), (13, 63), (13, 91), (14, 31), (14, 53), (14, 78), (15, 46), (15, 82), (15, 83), (16, 39), (16, 79), (16, 98), (17, 53), (17, 94), (17, 95), (18, 50), (18, 58), (18, 69), (19, 35), (19, 43), (19, 63), (20, 67), (20, 79), (20, 80), (21, 32), (21, 39), (21, 59), (22, 44), (22, 54), (22, 74), (23, 58), (23, 85), (23, 93), (24, 78), (24, 83), (24, 87), (25, 45), (25, 54), (25, 92), (26, 62), (26, 79), (26, 98), (27, 36), (27, 40), (27, 96), (28, 46), (28, 78), (28, 83), (28, 89), (29, 39), (29, 57), (29, 59), (30, 39), (30, 93), (31, 47), (31, 54), (31, 74), (32, 40), (32, 51), (33, 61), (33, 72), (34, 48), (34, 91), (34, 99), (35, 38), (35, 41), (35, 48), (35, 88), (35, 99), (36, 39), (36, 60), (37, 43), (37, 65), (37, 66), (38, 49), (38, 66), (39, 40), (39, 44), (39, 45), (39, 64), (39, 70), (39, 71), (39, 86), (41, 63), (41, 76), (42, 67), (42, 75), (42, 81), (43, 88), (44, 50), (45, 60), (46, 65), (46, 66), (46, 77), (47, 69), (47, 78), (47, 89), (49, 91), (49, 99), (50, 74), (50, 86), (51, 56), (51, 59), (52, 68), (52, 73), (52, 94), (52, 95), (53, 54), (53, 92), (55, 67), (55, 81), (55, 85), (56, 84), (56, 90), (57, 70), (57, 82), (58, 72), (60, 92), (60, 96), (61, 84), (61, 90), (62, 82), (62, 83), (62, 87), (63, 77), (64, 79), (64, 80), (65, 76), (66, 88), (67, 97), (68, 84), (68, 96), (69, 74), (70, 98), (71, 80), (71, 93), (72, 85), (73, 81), (73, 84), (75, 87), (75, 94), (76, 77), (77, 91), (80, 97), (81, 94), (82, 98), (85, 97), (92, 95), (93, 97), (95, 96)]), col e.1 ≠ col e.2 := by
  exact obstruction _ part0 5 39 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)

private def part1 (j : Nat) (i : Fin 7) : Nat := (([[3, 13, 91, 77, 46, 65, 37], [43, 34, 63, 49, 76, 66, 9], [48, 19, 99, 41, 38, 8, 88]] : List (List Nat)).getD j []).getD i.val 0

private theorem cert1 : ¬ ∃ col : Nat → Fin 3, ∀ e ∈ ((46, 49) :: [(0, 33), (0, 46), (0, 89), (0, 90), (1, 10), (1, 49), (1, 51), (1, 90), (2, 33), (2, 58), (2, 69), (2, 89), (3, 9), (3, 13), (3, 34), (3, 37), (4, 27), (4, 32), (4, 56), (4, 68), (5, 18), (5, 23), (5, 30), (5, 86), (6, 14), (6, 17), (6, 24), (6, 75), (7, 20), (7, 26), (7, 42), (7, 87), (8, 9), (8, 35), (8, 76), (9, 48), (9, 65), (10, 15), (10, 57), (10, 59), (11, 22), (11, 25), (11, 39), (12, 55), (12, 61), (12, 72), (12, 73), (13, 43), (13, 63), (13, 91), (14, 31), (14, 53), (14, 78), (15, 46), (15, 82), (15, 83), (16, 39), (16, 79), (16, 98), (17, 53), (17, 94), (17, 95), (18, 50), (18, 58), (18, 69), (19, 35), (19, 43), (19, 63), (20, 67), (20, 79), (20, 80), (21, 32), (21, 39), (21, 59), (22, 44), (22, 54), (22, 74), (23, 58), (23, 85), (23, 93), (24, 78), (24, 83), (24, 87), (25, 45), (25, 54), (25, 92), (26, 62), (26, 79), (26, 98), (27, 36), (27, 40), (27, 96), (28, 46), (28, 78), (28, 83), (28, 89), (29, 39), (29, 57), (29, 59), (30, 39), (30, 93), (31, 47), (31, 54), (31, 74), (32, 40), (32, 51), (33, 61), (33, 72), (34, 48), (34, 91), (34, 99), (35, 38), (35, 41), (35, 48), (35, 88), (35, 99), (36, 39), (36, 60), (37, 43), (37, 65), (37, 66), (38, 49), (38, 66), (39, 40), (39, 44), (39, 45), (39, 64), (39, 70), (39, 71), (39, 86), (41, 63), (41, 76), (42, 67), (42, 75), (42, 81), (43, 88), (44, 50), (45, 60), (46, 65), (46, 66), (46, 77), (47, 69), (47, 78), (47, 89), (49, 91), (49, 99), (50, 74), (50, 86), (51, 56), (51, 59), (52, 68), (52, 73), (52, 94), (52, 95), (53, 54), (53, 92), (55, 67), (55, 81), (55, 85), (56, 84), (56, 90), (57, 70), (57, 82), (58, 72), (60, 92), (60, 96), (61, 84), (61, 90), (62, 82), (62, 83), (62, 87), (63, 77), (64, 79), (64, 80), (65, 76), (66, 88), (67, 97), (68, 84), (68, 96), (69, 74), (70, 98), (71, 80), (71, 93), (72, 85), (73, 81), (73, 84), (75, 87), (75, 94), (76, 77), (77, 91), (80, 97), (81, 94), (82, 98), (85, 97), (92, 95), (93, 97), (95, 96)]), col e.1 ≠ col e.2 := by
  exact obstruction _ part1 2 35 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)

end PEqualNP.Outside.L_lib_28064

theorem PEqualNP.Outside.L_lib_28064 :
  ∀ (E : List (ℕ × ℕ)),
    E = [(0, 33), (0, 46), (0, 89), (0, 90), (1, 10), (1, 49), (1, 51), (1, 90), (2, 33), (2, 58), (2, 69), (2, 89), (3, 9), (3, 13), (3, 34), (3, 37), (4, 27), (4, 32), (4, 56), (4, 68), (5, 18), (5, 23), (5, 30), (5, 86), (6, 14), (6, 17), (6, 24), (6, 75), (7, 20), (7, 26), (7, 42), (7, 87), (8, 9), (8, 35), (8, 76), (9, 48), (9, 65), (10, 15), (10, 57), (10, 59), (11, 22), (11, 25), (11, 39), (12, 55), (12, 61), (12, 72), (12, 73), (13, 43), (13, 63), (13, 91), (14, 31), (14, 53), (14, 78), (15, 46), (15, 82), (15, 83), (16, 39), (16, 79), (16, 98), (17, 53), (17, 94), (17, 95), (18, 50), (18, 58), (18, 69), (19, 35), (19, 43), (19, 63), (20, 67), (20, 79), (20, 80), (21, 32), (21, 39), (21, 59), (22, 44), (22, 54), (22, 74), (23, 58), (23, 85), (23, 93), (24, 78), (24, 83), (24, 87), (25, 45), (25, 54), (25, 92), (26, 62), (26, 79), (26, 98), (27, 36), (27, 40), (27, 96), (28, 46), (28, 78), (28, 83), (28, 89), (29, 39), (29, 57), (29, 59), (30, 39), (30, 93), (31, 47), (31, 54), (31, 74), (32, 40), (32, 51), (33, 61), (33, 72), (34, 48), (34, 91), (34, 99), (35, 38), (35, 41), (35, 48), (35, 88), (35, 99), (36, 39), (36, 60), (37, 43), (37, 65), (37, 66), (38, 49), (38, 66), (39, 40), (39, 44), (39, 45), (39, 64), (39, 70), (39, 71), (39, 86), (41, 63), (41, 76), (42, 67), (42, 75), (42, 81), (43, 88), (44, 50), (45, 60), (46, 65), (46, 66), (46, 77), (47, 69), (47, 78), (47, 89), (49, 91), (49, 99), (50, 74), (50, 86), (51, 56), (51, 59), (52, 68), (52, 73), (52, 94), (52, 95), (53, 54), (53, 92), (55, 67), (55, 81), (55, 85), (56, 84), (56, 90), (57, 70), (57, 82), (58, 72), (60, 92), (60, 96), (61, 84), (61, 90), (62, 82), (62, 83), (62, 87), (63, 77), (64, 79), (64, 80), (65, 76), (66, 88), (67, 97), (68, 84), (68, 96), (69, 74), (70, 98), (71, 80), (71, 93), (72, 85), (73, 81), (73, 84), (75, 87), (75, 94), (76, 77), (77, 91), (80, 97), (81, 94), (82, 98), (85, 97), (92, 95), (93, 97), (95, 96)] →
    ¬ ∃ col : ℕ → Fin 3, ∀ e ∈ E, col e.1 ≠ col e.2 := by
  intro E he
  subst E
  exact PEqualNP.Outside.L_lib_28064.hajos _ 46 1 49 PEqualNP.Outside.L_lib_28064.cert0 PEqualNP.Outside.L_lib_28064.cert1 (by decide)
