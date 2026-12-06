import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_27930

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

private def part0 (j : Nat) (i : Fin 13) : Nat := (([[4, 32, 38, 48, 56, 54, 10, 61, 78, 63, 72, 21, 43], [42, 57, 50, 40, 20, 65, 39, 0, 41, 36, 58, 26, 77], [15, 59, 19, 70, 35, 13, 7, 75, 6, 25, 16, 24, 64], [1, 5, 30, 22, 62, 23, 55, 44, 69, 76, 12, 67, 17], [9, 52, 47, 11, 68, 74, 37, 34, 66, 49, 29, 8, 33], [71, 53, 14, 46, 51, 45, 31, 60, 2, 73, 27, 28, 18]] : List (List Nat)).getD j []).getD i.val 0

private theorem cert0 : ¬ ∃ col : Nat → Fin 3, ∀ e ∈ ([(0, 6), (0, 7), (0, 10), (0, 78), (1, 33), (1, 52), (1, 59), (1, 64), (2, 3), (2, 34), (2, 49), (3, 14), (3, 18), (3, 27), (3, 28), (3, 31), (3, 45), (3, 46), (3, 51), (3, 53), (3, 60), (3, 71), (3, 73), (4, 32), (4, 43), (4, 57), (4, 77), (5, 9), (5, 15), (5, 19), (5, 47), (6, 36), (6, 44), (6, 76), (7, 23), (7, 44), (7, 65), (8, 12), (8, 17), (8, 18), (8, 27), (9, 17), (9, 18), (9, 53), (10, 54), (10, 61), (10, 65), (11, 14), (11, 30), (11, 51), (11, 62), (12, 24), (12, 25), (12, 49), (13, 20), (13, 39), (13, 55), (13, 62), (14, 52), (15, 17), (15, 57), (15, 77), (16, 26), (16, 36), (16, 67), (16, 76), (17, 24), (19, 22), (19, 40), (19, 57), (20, 48), (20, 54), (20, 70), (21, 43), (21, 58), (21, 72), (21, 77), (22, 35), (22, 47), (22, 68), (23, 35), (23, 37), (23, 68), (24, 58), (24, 77), (25, 41), (25, 58), (25, 69), (26, 43), (26, 64), (26, 72), (27, 49), (28, 29), (28, 33), (29, 67), (29, 73), (29, 76), (30, 52), (30, 59), (30, 70), (31, 34), (31, 74), (32, 38), (32, 42), (32, 50), (33, 67), (33, 71), (34, 55), (34, 69), (35, 40), (35, 65), (36, 72), (36, 78), (37, 44), (37, 45), (37, 60), (38, 40), (38, 48), (38, 57), (39, 54), (39, 61), (39, 75), (40, 56), (41, 61), (41, 63), (41, 75), (42, 43), (42, 59), (42, 64), (44, 66), (45, 68), (46, 47), (46, 68), (47, 53), (48, 50), (48, 56), (49, 69), (50, 59), (50, 70), (51, 74), (52, 71), (54, 56), (55, 74), (55, 75), (56, 65), (58, 63), (60, 66), (61, 78), (62, 70), (62, 74), (63, 72), (63, 78), (64, 67), (66, 73), (66, 76), (69, 75)]), col e.1 ≠ col e.2 := by
  exact obstruction _ part0 5 3 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)

end PEqualNP.Outside.L_lib_27930

theorem PEqualNP.Outside.L_lib_27930 :
  ∀ (E : List (ℕ × ℕ)),
    E = [(0, 6), (0, 7), (0, 10), (0, 78), (1, 33), (1, 52), (1, 59), (1, 64), (2, 3), (2, 34), (2, 49), (3, 14), (3, 18), (3, 27), (3, 28), (3, 31), (3, 45), (3, 46), (3, 51), (3, 53), (3, 60), (3, 71), (3, 73), (4, 32), (4, 43), (4, 57), (4, 77), (5, 9), (5, 15), (5, 19), (5, 47), (6, 36), (6, 44), (6, 76), (7, 23), (7, 44), (7, 65), (8, 12), (8, 17), (8, 18), (8, 27), (9, 17), (9, 18), (9, 53), (10, 54), (10, 61), (10, 65), (11, 14), (11, 30), (11, 51), (11, 62), (12, 24), (12, 25), (12, 49), (13, 20), (13, 39), (13, 55), (13, 62), (14, 52), (15, 17), (15, 57), (15, 77), (16, 26), (16, 36), (16, 67), (16, 76), (17, 24), (19, 22), (19, 40), (19, 57), (20, 48), (20, 54), (20, 70), (21, 43), (21, 58), (21, 72), (21, 77), (22, 35), (22, 47), (22, 68), (23, 35), (23, 37), (23, 68), (24, 58), (24, 77), (25, 41), (25, 58), (25, 69), (26, 43), (26, 64), (26, 72), (27, 49), (28, 29), (28, 33), (29, 67), (29, 73), (29, 76), (30, 52), (30, 59), (30, 70), (31, 34), (31, 74), (32, 38), (32, 42), (32, 50), (33, 67), (33, 71), (34, 55), (34, 69), (35, 40), (35, 65), (36, 72), (36, 78), (37, 44), (37, 45), (37, 60), (38, 40), (38, 48), (38, 57), (39, 54), (39, 61), (39, 75), (40, 56), (41, 61), (41, 63), (41, 75), (42, 43), (42, 59), (42, 64), (44, 66), (45, 68), (46, 47), (46, 68), (47, 53), (48, 50), (48, 56), (49, 69), (50, 59), (50, 70), (51, 74), (52, 71), (54, 56), (55, 74), (55, 75), (56, 65), (58, 63), (60, 66), (61, 78), (62, 70), (62, 74), (63, 72), (63, 78), (64, 67), (66, 73), (66, 76), (69, 75)] →
    ¬ ∃ col : ℕ → Fin 3, ∀ e ∈ E, col e.1 ≠ col e.2 := by
  intro E he
  subst E
  exact PEqualNP.Outside.L_lib_27930.cert0
