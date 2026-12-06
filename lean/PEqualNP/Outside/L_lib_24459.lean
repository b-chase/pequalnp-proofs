import Mathlib

theorem PEqualNP.Outside.L_lib_24459 :
    let edges : List (Fin 11 × Fin 11) :=
      [(0, 1), (0, 4), (0, 6), (0, 9), (1, 2), (1, 5), (1, 7), (2, 3), (2, 6), (2, 8), (3, 4), (3, 7), (3, 9), (4, 5), (4, 8), (5, 10), (6, 10), (7, 10), (8, 10), (9, 10)]
    ∃ f : Fin 11 → Finset (Fin 6), (∀ v, (f v).card = 2) ∧ ∀ a b, (a, b) ∈ edges → Disjoint (f a) (f b) := by
  refine ⟨fun v => match v with
    | 0 => {0, 4}
    | 1 => {1, 5}
    | 2 => {0, 2}
    | 3 => {3, 4}
    | 4 => {2, 5}
    | 5 => {0, 3}
    | 6 => {1, 3}
    | 7 => {0, 2}
    | 8 => {1, 3}
    | 9 => {1, 2}
    | 10 => {4, 5}, ?_⟩
  decide
