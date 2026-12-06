import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_27157

abbrev Lit := ℕ × Bool
abbrev Clause := List Lit

def opposite (l : Lit) : Lit := (l.1, !l.2)
private def sat (A : ℕ → Bool) (cl : Clause) : Prop :=
  ∃ l ∈ cl, A l.1 = l.2

private def agrees (A : ℕ → Bool) (env : List Lit) : Prop :=
  ∀ v b, (v, b) ∈ env → A v = b

private def unit (env : List Lit) (cl : Clause) (forced : Lit) : Bool :=
  decide (forced ∈ cl ∧ ∀ l ∈ cl, l ≠ forced → opposite l ∈ env)

private def conflict (env : List Lit) (cl : Clause) : Bool :=
  decide (∀ l ∈ cl, opposite l ∈ env)

private theorem unit_sound {A : ℕ → Bool} {env : List Lit} {cl : Clause}
    {forced : Lit} (henv : agrees A env) (hsat : sat A cl)
    (hu : unit env cl forced = true) : A forced.1 = forced.2 := by
  have hunit := of_decide_eq_true hu
  obtain ⟨l, hl, hval⟩ := hsat
  by_cases he : l = forced
  · simpa [he] using hval
  · have hfalse := henv l.1 (!l.2) (hunit.2 l hl he)
    cases l with
    | mk v b => cases b <;> simp_all

private theorem conflict_sound {A : ℕ → Bool} {env : List Lit} {cl : Clause}
    (henv : agrees A env) (hsat : sat A cl)
    (hbad : conflict env cl = true) : False := by
  have hfalse := of_decide_eq_true hbad
  obtain ⟨l, hl, hval⟩ := hsat
  have hneg := henv l.1 (!l.2) (hfalse l hl)
  cases l with
  | mk v b => cases b <;> simp_all

def run (db : List Clause) (env : List Lit) : List (ℕ × Lit) → ℕ → Bool
  | [], last => decide (last < db.length) && conflict env (db.getD last [])
  | (i, forced) :: hints, last =>
      decide (i < db.length) && unit env (db.getD i []) forced &&
        run db (forced :: env) hints last

private theorem db_get_mem {db : List Clause} {i : ℕ} (hi : i < db.length) :
    db.getD i [] ∈ db := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi]
  exact List.getElem_mem hi

private theorem run_sound {db : List Clause} {A : ℕ → Bool}
    (hdb : ∀ cl ∈ db, sat A cl) :
    ∀ (env : List Lit) (hints : List (ℕ × Lit)) (last : ℕ),
      agrees A env → run db env hints last = true → False := by
  intro env hints
  induction hints generalizing env with
  | nil =>
      intro last henv hrun
      change decide (last < db.length) && conflict env (db.getD last []) = true at hrun
      have hi : last < db.length := of_decide_eq_true (Bool.and_eq_true_iff.mp hrun).1
      exact conflict_sound henv (hdb _ (db_get_mem hi)) (Bool.and_eq_true_iff.mp hrun).2
  | cons pair hints ih =>
      obtain ⟨i, forced⟩ := pair
      intro last henv hrun
      change decide (i < db.length) && unit env (db.getD i []) forced &&
        run db (forced :: env) hints last = true at hrun
      have hi : i < db.length :=
        of_decide_eq_true (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp hrun).1).1
      have hu : unit env (db.getD i []) forced = true :=
        (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp hrun).1).2
      have hnext : run db (forced :: env) hints last = true :=
        (Bool.and_eq_true_iff.mp hrun).2
      have hforced := unit_sound henv (hdb _ (db_get_mem hi)) hu
      apply ih (forced :: env) last
      · intro w b hmem
        simp only [List.mem_cons] at hmem
        rcases hmem with ⟨rfl, rfl⟩ | hmem
        · exact hforced
        · exact henv w b hmem
      · exact hnext

abbrev Step := Clause × List (ℕ × Lit) × ℕ

def check (db : List Clause) : List Step → Bool
  | [] => decide (([] : Clause) ∈ db)
  | (row, hints, last) :: steps =>
      run db (row.map opposite) hints last && check (db ++ [row]) steps

private theorem check_sound {A : ℕ → Bool} :
    ∀ (steps : List Step) (db : List Clause),
      (∀ cl ∈ db, sat A cl) → check db steps = true → False := by
  intro steps
  induction steps with
  | nil =>
      intro db hdb hcheck
      have he : ([] : Clause) ∈ db := of_decide_eq_true hcheck
      obtain ⟨l, hl, _⟩ := hdb [] he
      cases hl
  | cons step steps ih =>
      obtain ⟨row, hints, last⟩ := step
      intro db hdb hcheck
      change run db (row.map opposite) hints last &&
          check (db ++ [row]) steps = true at hcheck
      obtain ⟨hrun, htail⟩ := Bool.and_eq_true_iff.mp hcheck
      have hrow : sat A row := by
        by_contra hnot
        have henv : agrees A (row.map opposite) := by
          intro v b hmem
          obtain ⟨lit, hlit, hpair⟩ := List.mem_map.mp hmem
          have hneq : A lit.1 ≠ lit.2 := by
            intro heq
            exact hnot ⟨lit, hlit, heq⟩
          cases lit with
          | mk w t =>
              dsimp [opposite] at hpair
              cases t <;> cases hv : A w <;> simp_all
        exact run_sound hdb _ hints last henv hrun
      apply ih (db ++ [row])
      · intro cl hcl
        rcases List.mem_append.mp hcl with hcl | hcl
        · exact hdb cl hcl
        · have hEq : cl = row := by simpa using hcl
          subst cl
          exact hrow
      · exact htail

def extend (db : List Clause) (steps : List Step) : List Clause :=
  db ++ steps.map (fun s => s.1)

def prefixOK (db : List Clause) : List Step → Bool
  | [] => true
  | (row, hints, last) :: steps =>
      run db (row.map opposite) hints last && prefixOK (db ++ [row]) steps

theorem append_checked (db : List Clause) (first rest : List Step)
    (h : prefixOK db first = true) (ht : check (extend db first) rest = true) :
    check db (first ++ rest) = true := by
  induction first generalizing db with
  | nil => simpa [extend] using ht
  | cons step first ih =>
    rcases step with ⟨row, hints, last⟩
    simp only [prefixOK, Bool.and_eq_true] at h
    simp only [List.cons_append, check, Bool.and_eq_true]
    refine ⟨h.1, ih (db ++ [row]) h.2 ?_⟩
    simpa [extend, List.append_assoc] using ht

private def assign (col : ℕ → Fin 3) (v : ℕ) : Bool :=
  decide (col (v / 3) = (⟨v % 3, Nat.mod_lt _ (by decide)⟩ : Fin 3))

private theorem assign_var (col : ℕ → Fin 3) (v : ℕ) (c : Fin 3) :
    assign col (3 * v + c.val) = decide (col v = c) := by
  have hc := c.isLt
  have hdiv : (3 * v + c.val) / 3 = v := by omega
  have hmod : (3 * v + c.val) % 3 = c.val := by omega
  simp only [assign, hdiv, hmod]

private def positive (v : ℕ) : Clause :=
  (List.finRange 3).map (fun c => (3 * v + c.val, true))

private def edgeClauses (e : ℕ × ℕ) : List Clause :=
  (List.finRange 3).map (fun c => [(3 * e.1 + c.val, false), (3 * e.2 + c.val, false)])

private def encode (vertices : List ℕ) (edges : List (ℕ × ℕ)) : List Clause :=
  vertices.map positive ++ edges.flatMap edgeClauses

private theorem encode_sat (vertices : List ℕ) (edges : List (ℕ × ℕ))
    (col : ℕ → Fin 3) (proper : ∀ e ∈ edges, col e.1 ≠ col e.2) :
    ∀ cl ∈ encode vertices edges, sat (assign col) cl := by
  intro cl hc
  rcases List.mem_append.mp hc with hc | hc
  · obtain ⟨v, _, rfl⟩ := List.mem_map.mp hc
    let c := col v
    refine ⟨(3 * v + c.val, true), List.mem_map.mpr ⟨c, by simp, rfl⟩, ?_⟩
    change assign col (3 * v + c.val) = true
    rw [assign_var]
    simp [c]
  · obtain ⟨e, he, hc⟩ := List.mem_flatMap.mp hc
    obtain ⟨c, _, rfl⟩ := List.mem_map.mp hc
    by_cases h : col e.1 = c
    · have h' : col e.2 ≠ c := fun h' => proper e he (h.trans h'.symm)
      refine ⟨(3 * e.2 + c.val, false), by simp, ?_⟩
      change assign col (3 * e.2 + c.val) = false
      rw [assign_var]
      simp [h']
    · refine ⟨(3 * e.1 + c.val, false), by simp, ?_⟩
      change assign col (3 * e.1 + c.val) = false
      rw [assign_var]
      simp [h]

private theorem not_colorable (vertices : List ℕ) (edges : List (ℕ × ℕ))
    (db : List Clause) (steps : List Step) (hdb : db = encode vertices edges)
    (hcheck : check db steps = true) :
    ¬ ∃ col : ℕ → Fin 3, ∀ e ∈ edges, col e.1 ≠ col e.2 := by
  rintro ⟨col, proper⟩
  exact check_sound steps db (hdb ▸ encode_sat vertices edges col proper) hcheck

private def db0 : List Clause := [
  [(0, true), (1, true), (2, true)],
  [(3, true), (4, true), (5, true)],
  [(6, true), (7, true), (8, true)],
  [(9, true), (10, true), (11, true)],
  [(12, true), (13, true), (14, true)],
  [(15, true), (16, true), (17, true)],
  [(18, true), (19, true), (20, true)],
  [(21, true), (22, true), (23, true)],
  [(24, true), (25, true), (26, true)],
  [(27, true), (28, true), (29, true)],
  [(30, true), (31, true), (32, true)],
  [(33, true), (34, true), (35, true)],
  [(36, true), (37, true), (38, true)],
  [(39, true), (40, true), (41, true)],
  [(42, true), (43, true), (44, true)],
  [(45, true), (46, true), (47, true)],
  [(48, true), (49, true), (50, true)],
  [(0, false), (18, false)],
  [(1, false), (19, false)],
  [(2, false), (20, false)],
  [(0, false), (24, false)],
  [(1, false), (25, false)],
  [(2, false), (26, false)],
  [(0, false), (39, false)],
  [(1, false), (40, false)],
  [(2, false), (41, false)],
  [(0, false), (45, false)],
  [(1, false), (46, false)],
  [(2, false), (47, false)],
  [(3, false), (9, false)],
  [(4, false), (10, false)],
  [(5, false), (11, false)],
  [(3, false), (12, false)],
  [(4, false), (13, false)],
  [(5, false), (14, false)],
  [(3, false), (33, false)],
  [(4, false), (34, false)],
  [(5, false), (35, false)],
  [(6, false), (27, false)],
  [(7, false), (28, false)],
  [(8, false), (29, false)],
  [(6, false), (36, false)],
  [(7, false), (37, false)],
  [(8, false), (38, false)],
  [(6, false), (42, false)],
  [(7, false), (43, false)],
  [(8, false), (44, false)],
  [(6, false), (48, false)],
  [(7, false), (49, false)],
  [(8, false), (50, false)],
  [(9, false), (15, false)],
  [(10, false), (16, false)],
  [(11, false), (17, false)],
  [(9, false), (18, false)],
  [(10, false), (19, false)],
  [(11, false), (20, false)],
  [(9, false), (36, false)],
  [(10, false), (37, false)],
  [(11, false), (38, false)],
  [(9, false), (39, false)],
  [(10, false), (40, false)],
  [(11, false), (41, false)],
  [(9, false), (48, false)],
  [(10, false), (49, false)],
  [(11, false), (50, false)],
  [(12, false), (15, false)],
  [(13, false), (16, false)],
  [(14, false), (17, false)],
  [(12, false), (27, false)],
  [(13, false), (28, false)],
  [(14, false), (29, false)],
  [(12, false), (48, false)],
  [(13, false), (49, false)],
  [(14, false), (50, false)],
  [(15, false), (33, false)],
  [(16, false), (34, false)],
  [(17, false), (35, false)],
  [(15, false), (42, false)],
  [(16, false), (43, false)],
  [(17, false), (44, false)],
  [(15, false), (45, false)],
  [(16, false), (46, false)],
  [(17, false), (47, false)],
  [(18, false), (21, false)],
  [(19, false), (22, false)],
  [(20, false), (23, false)],
  [(18, false), (30, false)],
  [(19, false), (31, false)],
  [(20, false), (32, false)],
  [(21, false), (36, false)],
  [(22, false), (37, false)],
  [(23, false), (38, false)],
  [(21, false), (42, false)],
  [(22, false), (43, false)],
  [(23, false), (44, false)],
  [(21, false), (45, false)],
  [(22, false), (46, false)],
  [(23, false), (47, false)],
  [(24, false), (27, false)],
  [(25, false), (28, false)],
  [(26, false), (29, false)],
  [(24, false), (30, false)],
  [(25, false), (31, false)],
  [(26, false), (32, false)],
  [(24, false), (33, false)],
  [(25, false), (34, false)],
  [(26, false), (35, false)],
  [(24, false), (42, false)],
  [(25, false), (43, false)],
  [(26, false), (44, false)],
  [(27, false), (45, false)],
  [(28, false), (46, false)],
  [(29, false), (47, false)],
  [(33, false), (39, false)],
  [(34, false), (40, false)],
  [(35, false), (41, false)]
]

private def steps0 : List Step := [
  ([(34, false), (24, true), (12, true), (27, true), (15, true)], [(36, (4, false)), (75, (16, false)), (5, (17, true)), (52, (11, false)), (67, (14, false)), (4, (13, true)), (69, (28, false)), (9, (29, true)), (40, (8, false)), (72, (49, false)), (76, (35, false)), (79, (44, false)), (82, (47, false)), (100, (26, false)), (8, (25, true)), (21, (1, false)), (102, (31, false))], 105),
  ([(13, false), (24, true), (0, true), (34, true), (9, true), (27, true), (15, true)], [(33, (4, false)), (66, (16, false)), (5, (17, true)), (52, (11, false)), (3, (10, true)), (54, (19, false)), (57, (37, false)), (60, (40, false)), (63, (49, false)), (67, (14, false)), (69, (28, false)), (9, (29, true)), (40, (8, false)), (76, (35, false)), (11, (33, true)), (35, (3, false)), (1, (5, true)), (79, (44, false)), (82, (47, false)), (100, (26, false)), (8, (25, true)), (21, (1, false)), (0, (2, true)), (19, (20, false)), (6, (18, true)), (25, (41, false)), (13, (39, true)), (83, (21, false)), (86, (30, false)), (102, (31, false)), (10, (32, true)), (108, (43, false)), (14, (42, true)), (44, (6, false)), (2, (7, true))], 113),
  ([(24, true), (0, true), (9, true), (27, true), (15, true), (12, true)], [(116, (34, false)), (117, (13, false)), (4, (14, true)), (34, (5, false)), (67, (17, false)), (5, (16, true)), (51, (10, false)), (3, (11, true)), (55, (20, false)), (58, (38, false)), (61, (41, false)), (64, (50, false)), (70, (29, false)), (9, (28, true)), (39, (7, false)), (78, (43, false)), (81, (46, false)), (99, (25, false)), (8, (26, true)), (22, (2, false)), (0, (1, true)), (18, (19, false)), (6, (18, true)), (24, (40, false)), (13, (39, true)), (83, (21, false)), (86, (30, false)), (103, (32, false)), (10, (31, true)), (106, (35, false)), (11, (33, true)), (35, (3, false)), (1, (4, true)), (109, (44, false)), (14, (42, true)), (44, (6, false)), (2, (8, true))], 113),
  ([(16, false), (27, true), (6, true), (42, true), (12, true)], [(51, (10, false)), (66, (13, false)), (4, (14, true)), (34, (5, false)), (67, (17, false)), (70, (29, false)), (9, (28, true)), (39, (7, false)), (2, (8, true)), (43, (38, false)), (46, (44, false)), (14, (43, true)), (49, (50, false)), (75, (34, false))], 78)
]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem pass0 : prefixOK db0 steps0 = true := by decide +kernel

private def db1 : List Clause := extend db0 steps0

private def steps1 : List Step := [
  ([(45, false), (6, true), (12, true), (9, true)], [(26, (0, false)), (80, (15, false)), (95, (21, false)), (110, (27, false)), (118, (24, true)), (101, (30, false)), (104, (33, false)), (107, (42, false)), (119, (16, false)), (5, (17, true)), (52, (11, false)), (3, (10, true)), (30, (4, false)), (54, (19, false)), (57, (37, false)), (60, (40, false)), (63, (49, false)), (67, (14, false)), (4, (13, true)), (69, (28, false)), (9, (29, true)), (40, (8, false)), (2, (7, true)), (45, (43, false)), (14, (44, true)), (76, (35, false)), (11, (34, true))], 79),
  ([(15, true), (27, true), (9, true), (13, false), (12, true), (22, true), (43, true)], [(33, (4, false)), (66, (16, false)), (5, (17, true)), (52, (11, false)), (3, (10, true)), (54, (19, false)), (57, (37, false)), (60, (40, false)), (63, (49, false)), (67, (14, false)), (69, (28, false)), (9, (29, true)), (40, (8, false)), (76, (35, false)), (79, (44, false)), (14, (42, true)), (44, (6, false)), (2, (7, true)), (82, (47, false)), (92, (21, false)), (7, (23, true)), (85, (20, false)), (6, (18, true)), (17, (0, false)), (86, (30, false)), (91, (38, false)), (12, (36, true)), (100, (26, false)), (107, (24, false)), (8, (25, true)), (21, (1, false)), (0, (2, true)), (25, (41, false)), (13, (39, true)), (102, (31, false)), (10, (32, true)), (105, (34, false)), (11, (33, true)), (35, (3, false)), (1, (5, true))], 113),
  ([(15, false), (26, true), (1, true), (43, true), (37, true), (22, true)], [(50, (9, false)), (65, (12, false)), (74, (33, false)), (77, (42, false)), (14, (44, true)), (46, (8, false)), (79, (17, false)), (80, (45, false)), (94, (23, false)), (7, (21, true)), (83, (18, false)), (89, (36, false)), (12, (38, true)), (58, (11, false)), (3, (10, true)), (30, (4, false)), (51, (16, false)), (54, (19, false)), (6, (20, true)), (19, (2, false)), (0, (0, true)), (20, (24, false)), (8, (25, true)), (23, (39, false)), (60, (40, false)), (13, (41, true)), (63, (49, false)), (88, (32, false)), (99, (28, false)), (102, (31, false)), (10, (30, true)), (105, (34, false)), (11, (35, true)), (37, (5, false)), (1, (3, true))], 115),
  ([(29, false), (9, true), (12, true), (6, true)], [(40, (8, false)), (2, (7, true)), (39, (28, false)), (42, (37, false)), (45, (43, false)), (48, (49, false)), (70, (14, false)), (4, (13, true)), (33, (4, false)), (66, (16, false)), (100, (26, false)), (112, (47, false)), (120, (45, false)), (15, (46, true)), (27, (1, false)), (96, (22, false)), (122, (15, false)), (5, (17, true)), (52, (11, false)), (3, (10, true)), (54, (19, false)), (60, (40, false)), (76, (35, false)), (79, (44, false)), (14, (42, true)), (92, (21, false)), (7, (23, true)), (85, (20, false)), (6, (18, true)), (17, (0, false)), (0, (2, true)), (25, (41, false)), (13, (39, true)), (86, (30, false)), (91, (38, false)), (12, (36, true)), (107, (24, false)), (8, (25, true)), (102, (31, false)), (10, (32, true)), (105, (34, false)), (11, (33, true)), (35, (3, false)), (1, (5, true))], 113)
]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem pass1 : prefixOK db1 steps1 = true := by decide +kernel

private def db2 : List Clause := extend db1 steps1

private def steps2 : List Step := [
  ([(17, false), (0, true), (24, true), (45, true), (9, true)], [(52, (11, false)), (3, (10, true)), (30, (4, false)), (51, (16, false)), (54, (19, false)), (57, (37, false)), (60, (40, false)), (63, (49, false)), (67, (14, false)), (76, (35, false)), (79, (44, false)), (82, (47, false)), (15, (46, true)), (27, (1, false)), (0, (2, true)), (19, (20, false)), (6, (18, true)), (22, (26, false)), (8, (25, true)), (25, (41, false)), (13, (39, true)), (83, (21, false)), (86, (30, false)), (96, (22, false)), (7, (23, true)), (91, (38, false)), (12, (36, true)), (41, (6, false)), (99, (28, false)), (102, (31, false)), (10, (32, true)), (105, (34, false)), (11, (33, true)), (35, (3, false)), (1, (5, true)), (74, (15, false)), (108, (43, false)), (14, (42, true))], 113),
  ([(0, true), (15, true), (45, true), (9, true), (24, true)], [(124, (17, false)), (5, (16, true)), (51, (10, false)), (3, (11, true)), (31, (5, false)), (55, (20, false)), (58, (38, false)), (61, (41, false)), (64, (50, false)), (66, (13, false)), (75, (34, false)), (78, (43, false)), (81, (46, false)), (15, (47, true)), (28, (2, false)), (0, (1, true)), (18, (19, false)), (6, (18, true)), (21, (25, false)), (8, (26, true)), (24, (40, false)), (13, (39, true)), (83, (21, false)), (86, (30, false)), (97, (23, false)), (7, (22, true)), (90, (37, false)), (12, (36, true)), (41, (6, false)), (100, (29, false)), (103, (32, false)), (10, (31, true)), (106, (35, false)), (11, (33, true)), (35, (3, false)), (1, (4, true)), (109, (44, false)), (14, (42, true))], 113),
  ([(11, false), (18, true), (45, true), (6, true), (15, true)], [(31, (5, false)), (52, (17, false)), (5, (16, true)), (51, (10, false)), (55, (20, false)), (6, (19, true)), (18, (1, false)), (58, (38, false)), (61, (41, false)), (64, (50, false)), (66, (13, false)), (75, (34, false)), (78, (43, false)), (81, (46, false)), (15, (47, true)), (28, (2, false)), (0, (0, true)), (20, (24, false)), (23, (39, false)), (13, (40, true)), (84, (22, false)), (87, (31, false)), (97, (23, false)), (7, (21, true)), (89, (36, false)), (12, (37, true)), (42, (7, false)), (2, (8, true)), (40, (29, false)), (46, (44, false)), (14, (42, true))], 92),
  ([(15, true), (24, true), (45, true), (9, true), (6, true)], [(125, (0, true)), (17, (18, false)), (23, (39, false)), (126, (11, false)), (3, (10, true)), (30, (4, false)), (51, (16, false)), (5, (17, true)), (54, (19, false)), (6, (20, true)), (19, (2, false)), (57, (37, false)), (60, (40, false)), (13, (41, true)), (63, (49, false)), (67, (14, false)), (76, (35, false)), (79, (44, false)), (82, (47, false)), (15, (46, true)), (27, (1, false)), (85, (23, false)), (88, (32, false)), (96, (22, false)), (7, (21, true)), (89, (36, false)), (12, (38, true)), (43, (8, false)), (2, (7, true)), (39, (28, false)), (45, (43, false)), (14, (42, true))], 92)
]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem pass2 : prefixOK db2 steps2 = true := by decide +kernel

private def db3 : List Clause := extend db2 steps2

private def steps3 : List Step := [
  ([(17, false), (37, true), (6, true), (19, true), (24, true), (45, true), (9, true)], [(52, (11, false)), (3, (10, true)), (30, (4, false)), (51, (16, false)), (60, (40, false)), (63, (49, false)), (67, (14, false)), (76, (35, false)), (79, (44, false)), (82, (47, false)), (15, (46, true)), (27, (1, false)), (96, (22, false)), (111, (28, false)), (124, (0, true)), (17, (18, false)), (6, (20, true)), (19, (2, false)), (23, (39, false)), (13, (41, true)), (85, (23, false)), (7, (21, true)), (88, (32, false)), (89, (36, false)), (12, (38, true)), (43, (8, false)), (2, (7, true)), (45, (43, false)), (14, (42, true)), (77, (15, false))], 92),
  ([(0, false), (37, true), (6, true), (42, true), (19, true), (33, true), (40, true)], [(17, (18, false)), (6, (20, true)), (19, (2, false)), (20, (24, false)), (23, (39, false)), (13, (41, true)), (26, (45, false)), (55, (11, false)), (85, (23, false)), (88, (32, false)), (115, (35, false)), (11, (34, true)), (36, (4, false)), (75, (16, false)), (105, (25, false)), (8, (26, true)), (100, (29, false)), (109, (44, false)), (14, (43, true)), (45, (7, false)), (2, (8, true)), (43, (38, false)), (12, (36, true)), (49, (50, false)), (56, (9, false)), (3, (10, true)), (63, (49, false)), (16, (48, true)), (71, (12, false)), (89, (21, false)), (7, (22, true))], 93),
  ([(43, false), (0, true), (45, true), (37, true), (24, true), (6, true)], [(45, (7, false)), (2, (8, true)), (40, (29, false)), (43, (38, false)), (12, (36, true)), (46, (44, false)), (49, (50, false)), (56, (9, false)), (78, (16, false)), (89, (21, false)), (93, (22, false)), (7, (23, true)), (85, (20, false)), (97, (47, false)), (15, (46, true)), (27, (1, false)), (0, (2, true)), (22, (26, false)), (8, (25, true)), (25, (41, false)), (99, (28, false)), (9, (27, true)), (68, (12, false)), (102, (31, false)), (105, (34, false))], 108),
  ([(10, false), (15, false), (45, true), (24, true), (6, true)], [(30, (4, false)), (50, (9, false)), (51, (16, false)), (54, (19, false)), (57, (37, false)), (60, (40, false)), (63, (49, false)), (65, (12, false)), (74, (33, false)), (77, (42, false)), (123, (29, false)), (128, (17, false)), (129, (0, false)), (130, (43, false)), (14, (44, true)), (46, (8, false)), (2, (7, true)), (39, (28, false)), (9, (27, true)), (94, (23, false)), (109, (26, false)), (8, (25, true)), (21, (1, false)), (0, (2, true)), (19, (20, false)), (6, (18, true)), (25, (41, false)), (13, (39, true)), (28, (47, false)), (15, (46, true)), (83, (21, false)), (7, (22, true)), (86, (30, false))], 96)
]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem pass3 : prefixOK db3 steps3 = true := by decide +kernel

private def db4 : List Clause := extend db3 steps3

private def steps4 : List Step := [
  ([(22, false), (24, true), (45, true), (42, true), (20, true)], [(84, (19, false)), (6, (18, true)), (17, (0, false)), (53, (9, false)), (83, (21, false)), (86, (30, false)), (90, (37, false)), (93, (43, false)), (14, (44, true)), (46, (8, false)), (79, (17, false)), (94, (23, false)), (96, (46, false)), (15, (47, true)), (28, (2, false)), (0, (1, true)), (21, (25, false)), (8, (26, true)), (24, (40, false)), (100, (29, false)), (103, (32, false)), (10, (31, true)), (106, (35, false))], 109),
  ([(44, false), (38, true), (22, true), (6, true)], [(46, (8, false)), (2, (7, true)), (39, (28, false)), (42, (37, false)), (12, (36, true)), (45, (43, false)), (48, (49, false)), (56, (9, false)), (79, (17, false)), (89, (21, false)), (7, (23, true)), (85, (20, false))], 94),
  ([(24, true), (45, true), (6, true), (9, true)], [(127, (15, true)), (65, (12, false)), (74, (33, false)), (77, (42, false)), (123, (29, false)), (131, (10, false)), (3, (11, true)), (31, (5, false)), (52, (17, false)), (55, (20, false)), (58, (38, false)), (61, (41, false)), (64, (50, false)), (132, (22, false)), (133, (44, false)), (14, (43, true)), (45, (7, false)), (2, (8, true)), (78, (16, false)), (108, (25, false)), (8, (26, true)), (22, (2, false)), (103, (32, false)), (106, (35, false)), (11, (34, true)), (36, (4, false)), (1, (3, true)), (114, (40, false)), (13, (39, true)), (23, (0, false)), (0, (1, true)), (18, (19, false)), (6, (18, true)), (27, (46, false)), (15, (47, true)), (83, (21, false)), (7, (23, true)), (86, (30, false)), (10, (31, true))], 97),
  ([(48, false)], [(47, (6, false)), (62, (9, false)), (71, (12, false)), (120, (45, false)), (123, (29, false)), (134, (24, true)), (20, (0, false)), (98, (27, false)), (9, (28, true)), (39, (7, false)), (2, (8, true)), (43, (38, false)), (46, (44, false)), (49, (50, false)), (69, (13, false)), (4, (14, true)), (34, (5, false)), (67, (17, false)), (99, (25, false)), (101, (30, false)), (104, (33, false)), (107, (42, false)), (14, (43, true)), (78, (16, false)), (5, (15, true)), (93, (22, false)), (111, (46, false)), (15, (47, true)), (28, (2, false)), (0, (1, true)), (18, (19, false)), (24, (40, false)), (97, (23, false)), (7, (21, true)), (83, (18, false)), (6, (20, true)), (55, (11, false)), (3, (10, true)), (30, (4, false)), (1, (3, true)), (57, (37, false)), (12, (36, true)), (63, (49, false)), (88, (32, false)), (10, (31, true))], 89)
]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem pass4 : prefixOK db4 steps4 = true := by decide +kernel

private def db5 : List Clause := extend db4 steps4

private def steps5 : List Step := [
  ([(47, false), (10, true), (22, true), (16, true), (0, true)], [(28, (2, false)), (0, (1, true)), (18, (19, false)), (21, (25, false)), (24, (40, false)), (27, (46, false)), (82, (17, false)), (5, (15, true)), (50, (9, false)), (3, (11, true)), (31, (5, false)), (55, (20, false)), (6, (18, true)), (58, (38, false)), (61, (41, false)), (13, (39, true)), (64, (50, false)), (65, (12, false)), (74, (33, false)), (77, (42, false)), (80, (45, false)), (83, (21, false)), (7, (23, true)), (86, (30, false)), (94, (44, false)), (14, (43, true)), (45, (7, false))], 97),
  ([(8, false), (0, true), (33, true), (22, true), (16, true), (27, true)], [(40, (29, false)), (9, (28, true)), (39, (7, false)), (43, (38, false)), (46, (44, false)), (49, (50, false)), (69, (13, false)), (99, (25, false)), (111, (46, false)), (135, (48, false)), (16, (49, true)), (63, (10, false)), (136, (47, false)), (15, (45, true)), (80, (15, false)), (5, (17, true)), (52, (11, false)), (3, (9, true)), (29, (3, false)), (53, (18, false)), (56, (36, false)), (12, (37, true)), (59, (39, false)), (67, (14, false)), (4, (12, true)), (76, (35, false)), (11, (34, true)), (36, (4, false)), (1, (5, true)), (95, (21, false)), (7, (23, true)), (85, (20, false)), (6, (19, true)), (18, (1, false)), (0, (2, true)), (22, (26, false)), (8, (24, true)), (25, (41, false)), (13, (40, true)), (87, (31, false)), (101, (30, false)), (10, (32, true)), (107, (42, false)), (14, (43, true))], 114),
  ([(9, false), (41, true), (33, true), (16, true)], [(29, (3, false)), (50, (15, false)), (5, (17, true)), (52, (11, false)), (53, (18, false)), (56, (36, false)), (59, (39, false)), (13, (40, true)), (24, (1, false)), (60, (10, false)), (62, (48, false)), (67, (14, false)), (76, (35, false)), (11, (34, true)), (36, (4, false)), (1, (5, true)), (79, (44, false)), (82, (47, false)), (105, (25, false))], 114),
  ([(11, false), (47, true), (27, true), (16, true)], [(31, (5, false)), (52, (17, false)), (5, (15, true)), (50, (9, false)), (55, (20, false)), (58, (38, false)), (61, (41, false)), (64, (50, false)), (65, (12, false)), (74, (33, false)), (77, (42, false)), (80, (45, false)), (15, (46, true)), (27, (1, false)), (96, (22, false)), (111, (28, false)), (9, (29, true)), (40, (8, false)), (70, (14, false)), (4, (13, true)), (33, (4, false)), (1, (3, true)), (72, (49, false)), (16, (48, true)), (47, (6, false)), (2, (7, true)), (42, (37, false)), (12, (36, true)), (45, (43, false)), (14, (44, true)), (89, (21, false)), (7, (23, true))], 94)
]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem pass5 : prefixOK db5 steps5 = true := by decide +kernel

private def db6 : List Clause := extend db5 steps5

private def steps6 : List Step := [
  ([(23, false), (0, true), (33, true), (16, true), (27, true), (36, true)], [(85, (20, false)), (91, (38, false)), (12, (37, true)), (42, (7, false)), (57, (10, false)), (90, (22, false)), (94, (44, false)), (97, (47, false)), (135, (48, false)), (137, (8, false)), (2, (6, true)), (44, (42, false)), (14, (43, true)), (108, (25, false)), (139, (11, false)), (3, (9, true)), (29, (3, false)), (50, (15, false)), (5, (17, true)), (53, (18, false)), (6, (19, true)), (18, (1, false)), (0, (2, true)), (22, (26, false)), (8, (24, true)), (25, (41, false)), (59, (39, false)), (13, (40, true)), (67, (14, false)), (76, (35, false)), (11, (34, true)), (36, (4, false)), (1, (5, true)), (87, (31, false)), (101, (30, false)), (10, (32, true))], 114),
  ([(47, true), (33, true), (16, true), (18, true), (0, true), (45, true), (27, true)], [(15, (46, true)), (27, (1, false)), (0, (2, true)), (19, (20, false)), (6, (19, true)), (22, (26, false)), (25, (41, false)), (54, (10, false)), (84, (22, false)), (87, (31, false)), (111, (28, false)), (9, (29, true)), (40, (8, false)), (70, (14, false)), (135, (48, false)), (138, (9, false)), (3, (11, true)), (31, (5, false)), (52, (17, false)), (5, (15, true)), (58, (38, false)), (64, (50, false)), (16, (49, true)), (48, (7, false)), (2, (6, true)), (41, (36, false)), (12, (37, true)), (44, (42, false)), (65, (12, false)), (4, (13, true)), (33, (4, false)), (1, (3, true))], 72),
  ([(24, false), (44, true), (22, true)], [(20, (0, false)), (98, (27, false)), (101, (30, false)), (104, (33, false)), (107, (42, false)), (14, (43, true)), (45, (7, false)), (78, (16, false)), (108, (25, false)), (135, (48, false)), (137, (8, false)), (2, (6, true)), (41, (36, false)), (140, (23, false)), (7, (21, true)), (83, (18, false)), (95, (45, false)), (141, (47, true)), (28, (2, false)), (0, (1, true)), (18, (19, false)), (6, (20, true)), (24, (40, false)), (27, (46, false)), (55, (11, false)), (82, (17, false)), (5, (15, true)), (50, (9, false)), (3, (10, true)), (30, (4, false)), (57, (37, false)), (12, (38, true)), (63, (49, false)), (16, (50, true)), (65, (12, false)), (73, (14, false)), (4, (13, true)), (69, (28, false)), (9, (29, true)), (88, (32, false)), (10, (31, true)), (100, (26, false))], 112),
  ([(47, false), (44, true), (22, true)], [(28, (2, false)), (82, (17, false)), (97, (23, false)), (7, (21, true)), (83, (18, false)), (89, (36, false)), (92, (42, false)), (14, (43, true)), (45, (7, false)), (78, (16, false)), (5, (15, true)), (50, (9, false)), (65, (12, false)), (74, (33, false)), (80, (45, false)), (108, (25, false)), (112, (29, false)), (135, (48, false)), (142, (24, false)), (8, (26, true)), (103, (32, false)), (106, (35, false)), (11, (34, true)), (36, (4, false)), (114, (40, false)), (134, (6, true)), (38, (27, false)), (9, (28, true)), (69, (13, false)), (4, (14, true)), (34, (5, false)), (1, (3, true)), (73, (50, false)), (16, (49, true)), (63, (10, false)), (3, (11, true)), (55, (20, false)), (6, (19, true)), (18, (1, false)), (0, (0, true)), (23, (39, false)), (13, (41, true)), (58, (38, false)), (12, (37, true))], 61)
]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem pass6 : prefixOK db6 steps6 = true := by decide +kernel

private def db7 : List Clause := extend db6 steps6

private def steps7 : List Step := [
  ([(43, false), (28, true), (24, true), (45, true)], [(45, (7, false)), (78, (16, false)), (93, (22, false)), (108, (25, false)), (8, (26, true)), (22, (2, false)), (100, (29, false)), (9, (27, true)), (38, (6, false)), (2, (8, true)), (43, (38, false)), (46, (44, false)), (49, (50, false)), (68, (12, false)), (103, (32, false)), (106, (35, false)), (134, (9, true)), (29, (3, false)), (50, (15, false)), (5, (17, true)), (52, (11, false)), (53, (18, false)), (56, (36, false)), (12, (37, true)), (57, (10, false)), (59, (39, false)), (62, (48, false)), (16, (49, true)), (67, (14, false)), (4, (13, true)), (33, (4, false)), (1, (5, true))], 72),
  ([(45, true), (44, true), (22, true)], [(135, (48, false)), (142, (24, false)), (143, (47, false)), (15, (46, true)), (27, (1, false)), (81, (16, false)), (111, (28, false)), (144, (43, false)), (14, (42, true)), (44, (6, false)), (77, (15, false)), (5, (17, true)), (52, (11, false)), (67, (14, false)), (76, (35, false)), (92, (21, false)), (7, (23, true)), (85, (20, false)), (91, (38, false)), (127, (9, true)), (29, (3, false)), (53, (18, false)), (6, (19, true)), (54, (10, false)), (56, (36, false)), (12, (37, true)), (42, (7, false)), (2, (8, true)), (40, (29, false)), (9, (27, true)), (49, (50, false)), (16, (49, true)), (59, (39, false)), (68, (12, false)), (4, (13, true)), (33, (4, false)), (1, (5, true))], 72),
  ([(9, false), (44, true), (27, true), (24, true), (0, true), (38, true), (20, true)], [(29, (3, false)), (50, (15, false)), (53, (18, false)), (6, (19, true)), (18, (1, false)), (0, (2, true)), (22, (26, false)), (8, (25, true)), (25, (41, false)), (28, (47, false)), (54, (10, false)), (56, (36, false)), (12, (37, true)), (42, (7, false)), (59, (39, false)), (13, (40, true)), (62, (48, false)), (84, (22, false)), (87, (31, false)), (99, (28, false)), (9, (29, true)), (40, (8, false)), (2, (6, true)), (44, (42, false)), (14, (43, true)), (70, (14, false)), (78, (16, false)), (5, (17, true)), (52, (11, false)), (76, (35, false)), (105, (34, false)), (11, (33, true))], 108),
  ([(29, false), (6, true), (9, true), (0, true), (24, true), (3, true)], [(40, (8, false)), (2, (7, true)), (39, (28, false)), (42, (37, false)), (45, (43, false)), (48, (49, false)), (70, (14, false)), (100, (26, false)), (8, (25, true)), (21, (1, false)), (0, (2, true)), (19, (20, false)), (25, (41, false)), (28, (47, false)), (102, (31, false)), (105, (34, false)), (123, (12, true)), (65, (15, false)), (68, (27, false)), (71, (48, false)), (16, (50, true)), (64, (11, false)), (3, (10, true)), (30, (4, false)), (1, (5, true)), (37, (35, false)), (11, (33, true)), (51, (16, false)), (5, (17, true)), (54, (19, false)), (6, (18, true)), (60, (40, false)), (13, (39, true)), (79, (44, false)), (14, (42, true)), (83, (21, false)), (86, (30, false)), (10, (32, true))], 113)
]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem pass7 : prefixOK db7 steps7 = true := by decide +kernel

private def db8 : List Clause := extend db7 steps7

private def steps8 : List Step := [
  ([(6, true), (47, true), (27, true), (9, true), (0, true), (24, true), (3, true)], [(134, (45, true)), (80, (15, false)), (95, (21, false)), (118, (12, true)), (71, (48, false)), (147, (29, false)), (9, (28, true)), (39, (7, false)), (2, (8, true)), (43, (38, false)), (46, (44, false)), (49, (50, false)), (16, (49, true)), (63, (10, false)), (3, (11, true)), (31, (5, false)), (1, (4, true)), (33, (13, false)), (36, (34, false)), (52, (17, false)), (5, (16, true)), (55, (20, false)), (61, (41, false)), (78, (43, false)), (14, (42, true)), (81, (46, false)), (99, (25, false)), (8, (26, true)), (22, (2, false)), (0, (1, true)), (18, (19, false)), (6, (18, true)), (24, (40, false)), (13, (39, true)), (86, (30, false)), (103, (32, false)), (10, (31, true)), (106, (35, false)), (11, (33, true))], 113),
  ([(44, true), (22, true)], [(135, (48, false)), (142, (24, false)), (143, (47, false)), (145, (45, true)), (26, (0, false)), (80, (15, false)), (95, (21, false)), (7, (23, true)), (85, (20, false)), (91, (38, false)), (110, (27, false)), (146, (9, false)), (118, (12, true)), (32, (3, false)), (148, (6, true)), (41, (36, false)), (12, (37, true)), (42, (7, false)), (44, (42, false)), (14, (43, true)), (57, (10, false)), (3, (11, true)), (31, (5, false)), (1, (4, true)), (33, (13, false)), (36, (34, false)), (52, (17, false)), (5, (16, true)), (61, (41, false)), (64, (50, false)), (16, (49, true))], 78),
  ([(25, false), (27, true), (22, true), (9, true)], [(21, (1, false)), (99, (28, false)), (9, (29, true)), (40, (8, false)), (70, (14, false)), (100, (26, false)), (102, (31, false)), (105, (34, false)), (108, (43, false)), (112, (47, false)), (135, (48, false)), (149, (44, true)), (79, (17, false)), (94, (23, false)), (7, (21, true)), (83, (18, false)), (89, (36, false)), (92, (42, false)), (95, (45, false)), (15, (46, true)), (81, (16, false)), (5, (15, true)), (65, (12, false)), (4, (13, true)), (33, (4, false)), (72, (49, false)), (16, (50, true)), (64, (11, false)), (3, (10, true)), (54, (19, false)), (6, (20, true)), (19, (2, false)), (0, (0, true)), (20, (24, false)), (23, (39, false)), (57, (37, false)), (12, (38, true)), (60, (40, false)), (13, (41, true)), (74, (33, false)), (11, (35, true)), (37, (5, false)), (1, (3, true)), (88, (32, false)), (10, (30, true))], 115),
  ([(10, false), (27, true), (18, true), (0, true), (33, true), (45, true), (17, true)], [(30, (4, false)), (51, (16, false)), (5, (15, true)), (50, (9, false)), (54, (19, false)), (6, (20, true)), (19, (2, false)), (0, (1, true)), (21, (25, false)), (24, (40, false)), (27, (46, false)), (15, (47, true)), (55, (11, false)), (57, (37, false)), (63, (49, false)), (65, (12, false)), (77, (42, false)), (85, (23, false)), (88, (32, false)), (112, (29, false)), (9, (28, true)), (39, (7, false)), (69, (13, false)), (4, (14, true)), (34, (5, false)), (1, (3, true)), (73, (50, false)), (16, (48, true)), (47, (6, false)), (2, (8, true)), (43, (38, false)), (12, (36, true)), (46, (44, false)), (14, (43, true)), (89, (21, false)), (7, (22, true))], 93)
]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem pass8 : prefixOK db8 steps8 = true := by decide +kernel

private def db9 : List Clause := extend db8 steps8

private def steps9 : List Step := [
  ([(27, true), (9, true), (22, true)], [(135, (48, false)), (149, (44, true)), (46, (8, false)), (79, (17, false)), (94, (23, false)), (7, (21, true)), (83, (18, false)), (89, (36, false)), (92, (42, false)), (95, (45, false)), (109, (26, false)), (150, (25, false)), (8, (24, true)), (20, (0, false)), (101, (30, false)), (104, (33, false)), (151, (10, false)), (3, (11, true)), (31, (5, false)), (55, (20, false)), (6, (19, true)), (18, (1, false)), (0, (2, true)), (25, (41, false)), (28, (47, false)), (15, (46, true)), (58, (38, false)), (12, (37, true)), (42, (7, false)), (2, (6, true)), (64, (50, false)), (16, (49, true)), (72, (13, false)), (81, (16, false)), (5, (15, true)), (65, (12, false)), (4, (14, true)), (70, (29, false)), (9, (28, true)), (87, (31, false)), (10, (32, true))], 111),
  ([(9, true), (22, true)], [(135, (48, false)), (149, (44, true)), (46, (8, false)), (79, (17, false)), (94, (23, false)), (7, (21, true)), (83, (18, false)), (89, (36, false)), (92, (42, false)), (95, (45, false)), (109, (26, false)), (152, (27, true)), (38, (6, false)), (2, (7, true)), (39, (28, false)), (42, (37, false)), (12, (38, true)), (45, (43, false)), (48, (49, false)), (16, (50, true)), (58, (11, false)), (3, (10, true)), (30, (4, false)), (51, (16, false)), (5, (15, true)), (54, (19, false)), (6, (20, true)), (19, (2, false)), (60, (40, false)), (65, (12, false)), (73, (14, false)), (4, (13, true)), (74, (33, false)), (88, (32, false)), (98, (24, false)), (8, (25, true)), (21, (1, false)), (0, (0, true)), (23, (39, false)), (13, (41, true)), (102, (31, false)), (10, (30, true)), (105, (34, false)), (11, (35, true)), (37, (5, false)), (1, (3, true))], 115),
  ([(27, false), (13, true), (8, true)], [(38, (6, false)), (2, (7, true)), (39, (28, false)), (42, (37, false)), (45, (43, false)), (48, (49, false)), (68, (12, false)), (4, (14, true)), (34, (5, false)), (67, (17, false)), (70, (29, false)), (73, (50, false)), (16, (48, true)), (62, (9, false)), (98, (24, false)), (110, (45, false)), (127, (15, true)), (74, (33, false)), (77, (42, false)), (14, (44, true)), (94, (23, false)), (109, (26, false)), (8, (25, true)), (21, (1, false)), (102, (31, false)), (105, (34, false)), (11, (35, true)), (115, (41, false)), (122, (22, true)), (84, (19, false)), (96, (46, false)), (15, (47, true)), (28, (2, false)), (0, (0, true)), (17, (18, false)), (6, (20, true)), (23, (39, false)), (13, (40, true)), (55, (11, false)), (3, (10, true)), (30, (4, false)), (1, (3, true)), (51, (16, false))], 60),
  ([(22, true)], [(135, (48, false)), (149, (44, true)), (46, (8, false)), (79, (17, false)), (94, (23, false)), (7, (21, true)), (83, (18, false)), (89, (36, false)), (92, (42, false)), (95, (45, false)), (109, (26, false)), (153, (9, true)), (29, (3, false)), (50, (15, false)), (5, (16, true)), (51, (10, false)), (59, (39, false)), (66, (13, false)), (75, (34, false)), (78, (43, false)), (81, (46, false)), (15, (47, true)), (28, (2, false)), (112, (29, false)), (154, (27, false)), (9, (28, true)), (39, (7, false)), (2, (6, true)), (99, (25, false)), (8, (24, true)), (20, (0, false)), (0, (1, true)), (18, (19, false)), (6, (20, true)), (24, (40, false)), (13, (41, true)), (55, (11, false)), (88, (32, false)), (101, (30, false)), (10, (31, true)), (104, (33, false)), (11, (35, true)), (37, (5, false)), (1, (4, true))], 115)
]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem pass9 : prefixOK db9 steps9 = true := by decide +kernel

private def db10 : List Clause := extend db9 steps9

private def steps10 : List Step := [
  ([(24, false), (34, true), (39, true), (2, true)], [(20, (0, false)), (0, (1, true)), (18, (19, false)), (21, (25, false)), (24, (40, false)), (13, (41, true)), (27, (46, false)), (61, (11, false)), (98, (27, false)), (101, (30, false)), (104, (33, false)), (11, (35, true)), (37, (5, false)), (76, (17, false)), (106, (26, false)), (107, (42, false))], 115),
  ([(26, false), (8, true), (27, true)], [(22, (2, false)), (100, (29, false)), (9, (28, true)), (39, (7, false)), (2, (6, true)), (41, (36, false)), (44, (42, false)), (47, (48, false)), (69, (13, false)), (99, (25, false)), (103, (32, false)), (106, (35, false)), (109, (44, false)), (14, (43, true)), (78, (16, false)), (93, (22, false)), (111, (46, false)), (142, (24, false)), (143, (47, false)), (15, (45, true)), (26, (0, false)), (0, (1, true)), (18, (19, false)), (24, (40, false)), (80, (15, false)), (5, (17, true)), (52, (11, false)), (67, (14, false)), (4, (12, true)), (32, (3, false)), (95, (21, false)), (7, (23, true)), (85, (20, false)), (6, (18, true)), (53, (9, false)), (3, (10, true)), (30, (4, false)), (1, (5, true)), (57, (37, false)), (12, (38, true)), (63, (49, false)), (16, (50, true)), (86, (30, false)), (10, (31, true))], 91),
  ([(25, false), (2, true), (27, true)], [(21, (1, false)), (0, (0, true)), (17, (18, false)), (20, (24, false)), (23, (39, false)), (26, (45, false)), (99, (28, false)), (9, (29, true)), (40, (8, false)), (70, (14, false)), (100, (26, false)), (102, (31, false)), (105, (34, false)), (108, (43, false)), (112, (47, false)), (15, (46, true)), (81, (16, false)), (96, (22, false)), (135, (48, false)), (139, (11, false)), (145, (44, true)), (79, (17, false)), (5, (15, true)), (50, (9, false)), (3, (10, true)), (30, (4, false)), (54, (19, false)), (6, (20, true)), (57, (37, false)), (60, (40, false)), (13, (41, true)), (63, (49, false)), (16, (50, true)), (65, (12, false)), (4, (13, true)), (74, (33, false)), (11, (35, true)), (37, (5, false)), (1, (3, true)), (77, (42, false)), (85, (23, false)), (7, (21, true)), (88, (32, false)), (10, (30, true)), (89, (36, false)), (12, (38, true))], 115),
  ([(9, false), (27, true)], [(29, (3, false)), (50, (15, false)), (53, (18, false)), (56, (36, false)), (59, (39, false)), (62, (48, false)), (155, (22, true)), (84, (19, false)), (6, (20, true)), (19, (2, false)), (55, (11, false)), (85, (23, false)), (88, (32, false)), (90, (37, false)), (12, (38, true)), (43, (8, false)), (93, (43, false)), (96, (46, false)), (157, (26, false)), (158, (25, false)), (8, (24, true)), (20, (0, false)), (0, (1, true)), (24, (40, false)), (13, (41, true)), (101, (30, false)), (10, (31, true)), (104, (33, false)), (107, (42, false)), (14, (44, true)), (79, (17, false)), (5, (16, true)), (51, (10, false)), (66, (13, false)), (75, (34, false)), (11, (35, true)), (37, (5, false)), (1, (4, true))], 115)
]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem pass10 : prefixOK db10 steps10 = true := by decide +kernel

private def db11 : List Clause := extend db10 steps10

private def steps11 : List Step := [
  ([(44, false), (16, true), (27, true)], [(46, (8, false)), (79, (17, false)), (5, (15, true)), (50, (9, false)), (65, (12, false)), (74, (33, false)), (77, (42, false)), (80, (45, false)), (94, (23, false)), (109, (26, false)), (135, (48, false)), (152, (22, true)), (84, (19, false)), (90, (37, false)), (93, (43, false)), (96, (46, false)), (15, (47, true)), (28, (2, false)), (112, (29, false)), (9, (28, true)), (39, (7, false)), (2, (6, true)), (41, (36, false)), (12, (38, true)), (58, (11, false)), (3, (10, true)), (30, (4, false)), (60, (40, false)), (63, (49, false)), (16, (50, true)), (69, (13, false)), (4, (14, true)), (34, (5, false)), (1, (3, true))], 73),
  ([(34, false), (27, true)], [(36, (4, false)), (75, (16, false)), (105, (25, false)), (114, (40, false)), (135, (48, false)), (155, (22, true)), (84, (19, false)), (90, (37, false)), (93, (43, false)), (96, (46, false)), (159, (9, false)), (160, (44, false)), (14, (42, true)), (44, (6, false)), (77, (15, false)), (5, (17, true)), (52, (11, false)), (3, (10, true)), (63, (49, false)), (16, (50, true)), (49, (8, false)), (2, (7, true)), (39, (28, false)), (9, (29, true)), (67, (14, false)), (76, (35, false)), (82, (47, false)), (15, (45, true)), (26, (0, false)), (92, (21, false)), (100, (26, false)), (8, (24, true)), (101, (30, false)), (104, (33, false))], 107),
  ([(16, true), (27, true)], [(135, (48, false)), (155, (22, true)), (84, (19, false)), (90, (37, false)), (93, (43, false)), (96, (46, false)), (159, (9, false)), (160, (44, false)), (14, (42, true)), (44, (6, false)), (77, (15, false)), (5, (17, true)), (52, (11, false)), (3, (10, true)), (30, (4, false)), (60, (40, false)), (63, (49, false)), (16, (50, true)), (49, (8, false)), (2, (7, true)), (39, (28, false)), (9, (29, true)), (67, (14, false)), (76, (35, false)), (82, (47, false)), (15, (45, true)), (26, (0, false)), (92, (21, false)), (100, (26, false)), (107, (24, false)), (8, (25, true)), (21, (1, false)), (0, (2, true)), (19, (20, false)), (6, (18, true)), (25, (41, false)), (13, (39, true)), (86, (30, false)), (102, (31, false)), (10, (32, true)), (105, (34, false)), (11, (33, true)), (35, (3, false)), (1, (5, true))], 113),
  ([(27, true)], [(135, (48, false)), (155, (22, true)), (84, (19, false)), (90, (37, false)), (93, (43, false)), (96, (46, false)), (159, (9, false)), (161, (34, false)), (162, (16, true)), (51, (10, false)), (3, (11, true)), (31, (5, false)), (52, (17, false)), (55, (20, false)), (6, (18, true)), (17, (0, false)), (58, (38, false)), (12, (36, true)), (41, (6, false)), (61, (41, false)), (64, (50, false)), (16, (49, true)), (48, (7, false)), (2, (8, true)), (40, (29, false)), (9, (28, true)), (46, (44, false)), (14, (42, true)), (66, (13, false)), (77, (15, false)), (83, (21, false)), (86, (30, false)), (99, (25, false)), (107, (24, false)), (8, (26, true)), (22, (2, false)), (0, (1, true)), (24, (40, false)), (13, (39, true)), (103, (32, false)), (10, (31, true)), (106, (35, false)), (11, (33, true)), (35, (3, false)), (1, (4, true))], 113)
]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem pass11 : prefixOK db11 steps11 = true := by decide +kernel

private def db12 : List Clause := extend db11 steps11

private def steps12 : List Step := [
  ([], [(135, (48, false)), (155, (22, true)), (84, (19, false)), (90, (37, false)), (93, (43, false)), (96, (46, false)), (163, (27, true)), (38, (6, false)), (68, (12, false)), (98, (24, false)), (110, (45, false)), (15, (47, true)), (28, (2, false)), (82, (17, false)), (97, (23, false)), (112, (29, false)), (134, (9, true)), (29, (3, false)), (50, (15, false)), (5, (16, true)), (51, (10, false)), (53, (18, false)), (6, (20, true)), (55, (11, false)), (56, (36, false)), (12, (38, true)), (43, (8, false)), (2, (7, true)), (39, (28, false)), (48, (49, false)), (16, (50, true)), (59, (39, false)), (66, (13, false)), (4, (14, true)), (34, (5, false)), (1, (4, true)), (36, (34, false))], 73)
]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem pass12 : check db12 steps12 = true := by decide +kernel

end PEqualNP.Outside.L_lib_27157

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem PEqualNP.Outside.L_lib_27157 :
  ∀ (E : List (ℕ × ℕ)),
    E = [(0, 6), (0, 8), (0, 13), (0, 15), (1, 3), (1, 4), (1, 11), (2, 9), (2, 12), (2, 14), (2, 16), (3, 5), (3, 6), (3, 12), (3, 13), (3, 16), (4, 5), (4, 9), (4, 16), (5, 11), (5, 14), (5, 15), (6, 7), (6, 10), (7, 12), (7, 14), (7, 15), (8, 9), (8, 10), (8, 11), (8, 14), (9, 15), (11, 13)] →
    ¬ ∃ col : ℕ → Fin 3, ∀ e ∈ E, col e.1 ≠ col e.2 := by
  intro E he
  subst E
  refine PEqualNP.Outside.L_lib_27157.not_colorable [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16] _ PEqualNP.Outside.L_lib_27157.db0 (PEqualNP.Outside.L_lib_27157.steps0 ++ (PEqualNP.Outside.L_lib_27157.steps1 ++ (PEqualNP.Outside.L_lib_27157.steps2 ++ (PEqualNP.Outside.L_lib_27157.steps3 ++ (PEqualNP.Outside.L_lib_27157.steps4 ++ (PEqualNP.Outside.L_lib_27157.steps5 ++ (PEqualNP.Outside.L_lib_27157.steps6 ++ (PEqualNP.Outside.L_lib_27157.steps7 ++ (PEqualNP.Outside.L_lib_27157.steps8 ++ (PEqualNP.Outside.L_lib_27157.steps9 ++ (PEqualNP.Outside.L_lib_27157.steps10 ++ (PEqualNP.Outside.L_lib_27157.steps11 ++ PEqualNP.Outside.L_lib_27157.steps12)))))))))))) (by decide +kernel) ?_
  refine PEqualNP.Outside.L_lib_27157.append_checked _ _ _ PEqualNP.Outside.L_lib_27157.pass0 ?_
  refine PEqualNP.Outside.L_lib_27157.append_checked _ _ _ PEqualNP.Outside.L_lib_27157.pass1 ?_
  refine PEqualNP.Outside.L_lib_27157.append_checked _ _ _ PEqualNP.Outside.L_lib_27157.pass2 ?_
  refine PEqualNP.Outside.L_lib_27157.append_checked _ _ _ PEqualNP.Outside.L_lib_27157.pass3 ?_
  refine PEqualNP.Outside.L_lib_27157.append_checked _ _ _ PEqualNP.Outside.L_lib_27157.pass4 ?_
  refine PEqualNP.Outside.L_lib_27157.append_checked _ _ _ PEqualNP.Outside.L_lib_27157.pass5 ?_
  refine PEqualNP.Outside.L_lib_27157.append_checked _ _ _ PEqualNP.Outside.L_lib_27157.pass6 ?_
  refine PEqualNP.Outside.L_lib_27157.append_checked _ _ _ PEqualNP.Outside.L_lib_27157.pass7 ?_
  refine PEqualNP.Outside.L_lib_27157.append_checked _ _ _ PEqualNP.Outside.L_lib_27157.pass8 ?_
  refine PEqualNP.Outside.L_lib_27157.append_checked _ _ _ PEqualNP.Outside.L_lib_27157.pass9 ?_
  refine PEqualNP.Outside.L_lib_27157.append_checked _ _ _ PEqualNP.Outside.L_lib_27157.pass10 ?_
  refine PEqualNP.Outside.L_lib_27157.append_checked _ _ _ PEqualNP.Outside.L_lib_27157.pass11 ?_
  exact PEqualNP.Outside.L_lib_27157.pass12
