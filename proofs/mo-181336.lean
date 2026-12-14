import OMAStatements.S_mo_181336

/-
Crux: for every type V with Fintype V and DecidableEq V, and every f : V → ℝ
with (∑ v, f v) = 0 and (∑ v, (f v)^2) = 1,
secondEigenvalue (fun u v : V => if u = v then (1 : ℝ) else 0) = 1.
-/

open OMA.S_mo_181336
open scoped BigOperators

private theorem secondEigenvalue_identity {V : Type} [Fintype V] [DecidableEq V]
    (f : V → ℝ) (hzero : ∑ v, f v = 0) (hunit : ∑ v, (f v) ^ 2 = 1) :
    secondEigenvalue (fun u v : V => if u = v then (1 : ℝ) else 0) = 1 := by
  have hform (g : V → ℝ) :
      (∑ u, ∑ v, g u * (if u = v then (1 : ℝ) else 0) * g v) =
        ∑ v, (g v) ^ 2 := by
    simp [mul_ite, ite_mul, pow_two]
  unfold secondEigenvalue
  simp only [hform]
  have hset :
      {r : ℝ | ∃ g : V → ℝ, (∑ v, g v) = 0 ∧ (∑ v, (g v) ^ 2) = 1 ∧
        r = |∑ v, (g v) ^ 2|} = {1} := by
    ext r
    simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff]
    constructor
    · rintro ⟨g, -, hg, hr⟩
      simpa [hg] using hr
    · rintro rfl
      exact ⟨f, hzero, hunit, by rw [hunit, abs_one]⟩
  rw [hset, csSup_singleton]

private def stationaryGraph (V L : Type) : RotationGraph V L :=
  ⟨id, fun _ => rfl⟩

private theorem stationaryAdjacency (V L : Type) [Fintype L] [Nonempty L]
    [DecidableEq V] :
    normalizedAdjacency (stationaryGraph V L) =
      (fun u v : V => if u = v then (1 : ℝ) else 0) := by
  have hL : (Fintype.card L : ℝ) ≠ 0 := by
    exact_mod_cast Fintype.card_ne_zero
  funext u v
  by_cases huv : u = v <;> simp [normalizedAdjacency, stationaryGraph, huv, hL]

private theorem stationaryZigZag (V L K : Type) [Fintype L] [Fintype K]
    [Nonempty K] [DecidableEq V] [DecidableEq L] :
    zigZagAdjacency (stationaryGraph V L) (stationaryGraph L K) =
      (fun x y : V × L => if x = y then (1 : ℝ) else 0) := by
  funext x y
  rcases x with ⟨u, i⟩
  rcases y with ⟨v, j⟩
  simp only [zigZagAdjacency, stationaryAdjacency]
  change (∑ k : L, if u = v then
      (if i = k then (1 : ℝ) else 0) * (if k = j then 1 else 0) else 0) =
    if (u, i) = (v, j) then 1 else 0
  by_cases huv : u = v <;> simp [Prod.mk.injEq, huv]

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_181336.main) := by
  intro h
  have hg := h (n := 4) (D := 2) (d := 1) (by decide) (by decide) (by decide)
    (stationaryGraph (Fin 4) (Fin 2)) (stationaryGraph (Fin 2) (Fin 1))
  rw [stationaryAdjacency, stationaryZigZag] at hg
  let f (u : Fin 4) : ℝ := if u.val < 2 then 1 / 2 else -(1 / 2)
  let g (x : Fin 4 × Fin 2) : ℝ :=
    if x.1.val < 2 then (if x.2.val = 0 then 1 / 2 else -(1 / 2)) else 0
  have hfzero : ∑ u, f u = 0 := by
    norm_num [f, Fin.sum_univ_succ]
  have hfunit : ∑ u, (f u) ^ 2 = 1 := by
    norm_num [f, Fin.sum_univ_succ]
  have hgzero : ∑ x, g x = 0 := by
    norm_num [g, Fintype.sum_prod_type, Fin.sum_univ_succ]
  have hgunit : ∑ x, (g x) ^ 2 = 1 := by
    norm_num [g, Fintype.sum_prod_type, Fin.sum_univ_succ]
  rw [secondEigenvalue_identity f hfzero hfunit, secondEigenvalue_identity g hgzero hgunit] at hg
  exact (lt_irrefl (1 : ℝ)) hg
