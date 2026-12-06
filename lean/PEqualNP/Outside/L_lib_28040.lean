import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_28040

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

private def part0 (j : Nat) (i : Fin 7) : Nat := (([[1, 34, 63, 26, 44, 32, 87], [76, 92, 6, 12, 70, 5, 39], [30, 19, 36, 62, 56, 47, 3], [83, 75, 72, 55, 40, 51, 88], [38, 77, 2, 10, 45, 89, 86], [74, 29, 96, 64, 13, 0, 41]] : List (List Nat)).getD j []).getD i.val 0

private theorem cert0 : ¬ ∃ col : Nat → Fin 3, ∀ e ∈ ((51, 3) :: [(0, 23), (0, 45), (0, 86), (1, 34), (1, 39), (1, 87), (1, 92), (2, 29), (2, 55), (2, 64), (2, 75), (3, 5), (3, 14), (3, 76), (3, 83), (4, 7), (4, 50), (4, 66), (4, 69), (5, 44), (5, 56), (5, 87), (6, 19), (6, 26), (6, 34), (6, 62), (7, 28), (7, 31), (7, 93), (8, 33), (8, 50), (8, 60), (8, 67), (9, 42), (9, 48), (9, 81), (9, 90), (10, 13), (10, 40), (10, 72), (10, 96), (11, 43), (11, 58), (11, 67), (12, 36), (12, 44), (12, 56), (12, 63), (13, 23), (13, 89), (14, 27), (14, 49), (14, 54), (15, 17), (15, 22), (15, 35), (15, 53), (16, 17), (16, 21), (16, 35), (16, 57), (17, 18), (17, 68), (18, 21), (18, 58), (18, 66), (19, 72), (19, 76), (19, 83), (20, 43), (20, 57), (20, 71), (21, 46), (21, 61), (22, 65), (22, 73), (22, 90), (23, 29), (23, 41), (23, 64), (23, 74), (23, 96), (24, 27), (24, 43), (24, 49), (25, 43), (25, 59), (25, 60), (26, 44), (26, 63), (26, 70), (27, 48), (27, 82), (28, 33), (28, 50), (28, 65), (29, 38), (30, 39), (30, 75), (30, 88), (30, 92), (31, 42), (31, 65), (31, 90), (32, 39), (32, 44), (32, 70), (32, 87), (33, 84), (33, 95), (34, 63), (34, 76), (35, 81), (35, 90), (36, 55), (36, 75), (36, 92), (37, 51), (37, 73), (37, 85), (37, 91), (38, 41), (38, 75), (38, 88), (39, 47), (40, 47), (40, 62), (40, 89), (41, 89), (42, 54), (42, 93), (43, 46), (43, 52), (43, 61), (43, 78), (43, 82), (45, 51), (45, 55), (45, 64), (46, 58), (47, 70), (47, 88), (48, 54), (48, 71), (49, 52), (49, 94), (50, 80), (51, 56), (51, 79), (51, 86), (51, 94), (52, 59), (53, 68), (53, 73), (53, 85), (54, 79), (55, 56), (57, 61), (57, 81), (58, 80), (59, 94), (59, 95), (60, 78), (60, 95), (62, 70), (62, 72), (63, 92), (65, 84), (66, 68), (66, 80), (67, 78), (67, 80), (68, 69), (69, 85), (69, 93), (71, 81), (71, 82), (72, 77), (73, 84), (74, 77), (74, 86), (76, 87), (77, 83), (77, 96), (79, 85), (79, 93), (83, 86), (84, 91), (88, 89), (91, 94), (91, 95)]), col e.1 ≠ col e.2 := by
  exact obstruction _ part0 5 23 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)

private def part1 (j : Nat) (i : Fin 9) : Nat := (([[7, 31, 65, 22, 73, 53, 85, 69, 93], [42, 28, 90, 84, 15, 37, 68, 79, 4], [50, 9, 33, 35, 91, 17, 51, 66, 54], [48, 8, 81, 95, 16, 94, 18, 14, 80], [67, 71, 60, 57, 59, 21, 49, 58, 27], [82, 78, 20, 25, 61, 52, 46, 24, 11]] : List (List Nat)).getD j []).getD i.val 0

private theorem cert1 : ¬ ∃ col : Nat → Fin 3, ∀ e ∈ ((51, 14) :: [(0, 23), (0, 45), (0, 86), (1, 34), (1, 39), (1, 87), (1, 92), (2, 29), (2, 55), (2, 64), (2, 75), (3, 5), (3, 14), (3, 76), (3, 83), (4, 7), (4, 50), (4, 66), (4, 69), (5, 44), (5, 56), (5, 87), (6, 19), (6, 26), (6, 34), (6, 62), (7, 28), (7, 31), (7, 93), (8, 33), (8, 50), (8, 60), (8, 67), (9, 42), (9, 48), (9, 81), (9, 90), (10, 13), (10, 40), (10, 72), (10, 96), (11, 43), (11, 58), (11, 67), (12, 36), (12, 44), (12, 56), (12, 63), (13, 23), (13, 89), (14, 27), (14, 49), (14, 54), (15, 17), (15, 22), (15, 35), (15, 53), (16, 17), (16, 21), (16, 35), (16, 57), (17, 18), (17, 68), (18, 21), (18, 58), (18, 66), (19, 72), (19, 76), (19, 83), (20, 43), (20, 57), (20, 71), (21, 46), (21, 61), (22, 65), (22, 73), (22, 90), (23, 29), (23, 41), (23, 64), (23, 74), (23, 96), (24, 27), (24, 43), (24, 49), (25, 43), (25, 59), (25, 60), (26, 44), (26, 63), (26, 70), (27, 48), (27, 82), (28, 33), (28, 50), (28, 65), (29, 38), (30, 39), (30, 75), (30, 88), (30, 92), (31, 42), (31, 65), (31, 90), (32, 39), (32, 44), (32, 70), (32, 87), (33, 84), (33, 95), (34, 63), (34, 76), (35, 81), (35, 90), (36, 55), (36, 75), (36, 92), (37, 51), (37, 73), (37, 85), (37, 91), (38, 41), (38, 75), (38, 88), (39, 47), (40, 47), (40, 62), (40, 89), (41, 89), (42, 54), (42, 93), (43, 46), (43, 52), (43, 61), (43, 78), (43, 82), (45, 51), (45, 55), (45, 64), (46, 58), (47, 70), (47, 88), (48, 54), (48, 71), (49, 52), (49, 94), (50, 80), (51, 56), (51, 79), (51, 86), (51, 94), (52, 59), (53, 68), (53, 73), (53, 85), (54, 79), (55, 56), (57, 61), (57, 81), (58, 80), (59, 94), (59, 95), (60, 78), (60, 95), (62, 70), (62, 72), (63, 92), (65, 84), (66, 68), (66, 80), (67, 78), (67, 80), (68, 69), (69, 85), (69, 93), (71, 81), (71, 82), (72, 77), (73, 84), (74, 77), (74, 86), (76, 87), (77, 83), (77, 96), (79, 85), (79, 93), (83, 86), (84, 91), (88, 89), (91, 94), (91, 95)]), col e.1 ≠ col e.2 := by
  exact obstruction _ part1 5 43 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)

end PEqualNP.Outside.L_lib_28040

theorem PEqualNP.Outside.L_lib_28040 :
  ∀ (E : List (ℕ × ℕ)),
    E = [(0, 23), (0, 45), (0, 86), (1, 34), (1, 39), (1, 87), (1, 92), (2, 29), (2, 55), (2, 64), (2, 75), (3, 5), (3, 14), (3, 76), (3, 83), (4, 7), (4, 50), (4, 66), (4, 69), (5, 44), (5, 56), (5, 87), (6, 19), (6, 26), (6, 34), (6, 62), (7, 28), (7, 31), (7, 93), (8, 33), (8, 50), (8, 60), (8, 67), (9, 42), (9, 48), (9, 81), (9, 90), (10, 13), (10, 40), (10, 72), (10, 96), (11, 43), (11, 58), (11, 67), (12, 36), (12, 44), (12, 56), (12, 63), (13, 23), (13, 89), (14, 27), (14, 49), (14, 54), (15, 17), (15, 22), (15, 35), (15, 53), (16, 17), (16, 21), (16, 35), (16, 57), (17, 18), (17, 68), (18, 21), (18, 58), (18, 66), (19, 72), (19, 76), (19, 83), (20, 43), (20, 57), (20, 71), (21, 46), (21, 61), (22, 65), (22, 73), (22, 90), (23, 29), (23, 41), (23, 64), (23, 74), (23, 96), (24, 27), (24, 43), (24, 49), (25, 43), (25, 59), (25, 60), (26, 44), (26, 63), (26, 70), (27, 48), (27, 82), (28, 33), (28, 50), (28, 65), (29, 38), (30, 39), (30, 75), (30, 88), (30, 92), (31, 42), (31, 65), (31, 90), (32, 39), (32, 44), (32, 70), (32, 87), (33, 84), (33, 95), (34, 63), (34, 76), (35, 81), (35, 90), (36, 55), (36, 75), (36, 92), (37, 51), (37, 73), (37, 85), (37, 91), (38, 41), (38, 75), (38, 88), (39, 47), (40, 47), (40, 62), (40, 89), (41, 89), (42, 54), (42, 93), (43, 46), (43, 52), (43, 61), (43, 78), (43, 82), (45, 51), (45, 55), (45, 64), (46, 58), (47, 70), (47, 88), (48, 54), (48, 71), (49, 52), (49, 94), (50, 80), (51, 56), (51, 79), (51, 86), (51, 94), (52, 59), (53, 68), (53, 73), (53, 85), (54, 79), (55, 56), (57, 61), (57, 81), (58, 80), (59, 94), (59, 95), (60, 78), (60, 95), (62, 70), (62, 72), (63, 92), (65, 84), (66, 68), (66, 80), (67, 78), (67, 80), (68, 69), (69, 85), (69, 93), (71, 81), (71, 82), (72, 77), (73, 84), (74, 77), (74, 86), (76, 87), (77, 83), (77, 96), (79, 85), (79, 93), (83, 86), (84, 91), (88, 89), (91, 94), (91, 95)] →
    ¬ ∃ col : ℕ → Fin 3, ∀ e ∈ E, col e.1 ≠ col e.2 := by
  intro E he
  subst E
  exact PEqualNP.Outside.L_lib_28040.hajos _ 51 3 14 PEqualNP.Outside.L_lib_28040.cert0 PEqualNP.Outside.L_lib_28040.cert1 (by decide)
