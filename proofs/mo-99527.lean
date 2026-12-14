import OMAStatements.S_mo_99527
open Finset

open OMA.S_mo_99527

open MvPolynomial in
theorem OMA.solution : type_of% @OMA.S_mo_99527.main := by
  intro n h2 h3
  interval_cases n
  · have p1 : (univ : Finset (Fin 2)).powersetCard 1 = {{0}, {1}} := by decide
    have p2 : (univ : Finset (Fin 2)).powersetCard 2 = {{0, 1}} := by decide
    rw [Matrix.det_fin_two]
    simp [esymm, p1, p2, Fin.prod_univ_succ, Derivation.leibniz]
  · have p1 : (univ : Finset (Fin 3)).powersetCard 1 = {{0}, {1}, {2}} := by decide
    have p2 : (univ : Finset (Fin 3)).powersetCard 2 = {{0, 1}, {0, 2}, {1, 2}} := by decide
    have p3 : (univ : Finset (Fin 3)).powersetCard 3 = {{0, 1, 2}} := by decide
    have s2 : ∀ f : Finset (Fin 3) → MvPolynomial (Fin 3) ℤ,
        ∑ x ∈ ({{0, 1}, {0, 2}, {1, 2}} : Finset (Finset (Fin 3))), f x = f {0, 1} + f {0, 2} + f {1, 2} := by
      intro f
      rw [sum_insert (by decide), sum_insert (by decide), sum_singleton]
      ring
    rw [Matrix.det_fin_three]
    simp [esymm, p1, p2, p3, s2, Fin.prod_univ_succ, Derivation.leibniz]
    ring
