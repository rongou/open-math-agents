import OMAStatements.S_mo_118589

open OMA.S_mo_118589
open scoped BigOperators
open Finset.HasAntidiagonal

namespace OMA.P_mo_118589

lemma sum_flatMap_weights {A B : Type} (l : List A) (f : A → List B) (w : B → ℂ) :
    ((l.flatMap f).map w).sum = (l.map fun a => ((f a).map w).sum).sum := by
  induction l with
  | nil => rfl
  | cons a l ih => simp [List.flatMap_cons, ih]

lemma trace_zero (n : ℕ) (x : Fin n → ℂ) : symTrace n x 0 = 1 := by
  simp [symTrace, List.Nat.antidiagonalTuple_zero_right]

lemma trace_step (n : ℕ) (x : Fin (n + 1) → ℂ) (d : ℕ) :
    symTrace (n + 1) x (d + 1) =
      symTrace n (fun i => x i.succ) (d + 1) + x 0 * symTrace (n + 1) x d := by
  have form (k : ℕ) : symTrace (n + 1) x k =
      ((List.Nat.antidiagonal k).map fun p =>
        x 0 ^ p.1 * symTrace n (fun i => x i.succ) p.2).sum := by
    rw [symTrace, List.Nat.antidiagonalTuple, sum_flatMap_weights]
    simp only [List.map_map, Function.comp_def, Fin.prod_univ_succ, Fin.cons_zero,
      Fin.cons_succ, List.sum_map_mul_left]
    rfl
  rw [form (d + 1), form d, List.Nat.antidiagonal_succ]
  simp only [List.map_cons, List.sum_cons, List.map_map, Function.comp_def, pow_zero, one_mul]
  congr 1
  rw [← List.sum_map_mul_left]
  congr 1
  apply List.map_congr_left
  intro p _
  change x 0 ^ (p.1 + 1) * symTrace n (fun i => x i.succ) p.2 = _
  rw [pow_succ', mul_assoc]

lemma trace_star (n : ℕ) (x : Fin n → ℂ) (d : ℕ) :
    star (symTrace n x d) = symTrace n (fun i => star (x i)) d := by
  change starRingEnd ℂ (symTrace n x d) = _
  simp [symTrace, map_list_sum, List.map_map, Function.comp_def, map_prod]

lemma geometric_recurrence (f g : ℕ → ℂ) (r s : ℂ) (hr : ‖r‖ < 1)
    (hs : HasSum g s) (h0 : f 0 = g 0)
    (hstep : ∀ d, f (d + 1) = g (d + 1) + r * f d) :
    HasSum f (s / (1 - r)) := by
  have hgeom := hasSum_geometric_of_norm_lt_one hr
  let c (d : ℕ) := ∑ p ∈ antidiagonal d, r ^ p.1 * g p.2
  have hcd (d : ℕ) : f d = c d := by
    induction d with
    | zero => simpa [c] using h0
    | succ d ih =>
      rw [hstep, ih]
      dsimp only [c]
      rw [Finset.Nat.sum_antidiagonal_succ, Finset.mul_sum]
      simp only [pow_zero, one_mul, pow_succ', mul_assoc]
  rw [show f = c from funext hcd]
  have hc : Summable c :=
    (summable_norm_sum_mul_antidiagonal_of_summable_norm
      hgeom.summable.norm hs.summable.norm).of_norm
  convert hc.hasSum using 1
  rw [← tsum_mul_tsum_eq_tsum_sum_antidiagonal_of_summable_norm
    hgeom.summable.norm hs.summable.norm, hgeom.tsum_eq, hs.tsum_eq, div_eq_mul_inv, mul_comm]

noncomputable def term (n m : ℕ) (x : Fin n → ℂ) (y : Fin m → ℂ) (t : ℂ) (d : ℕ) :=
  symTrace n x d * symTrace m y d * t ^ d

lemma term_zero (n m : ℕ) (x : Fin n → ℂ) (y : Fin m → ℂ) (t : ℂ) :
    term n m x y t 0 = 1 := by
  simp [term, trace_zero]

lemma series (n m : ℕ) (x : Fin n → ℂ) (y : Fin m → ℂ) (t : ℂ)
    (h : ∀ i j, ‖t * x i * y j‖ < 1) :
    HasSum (term n m x y t) (evaluation n m x y t) := by
  cases n with
  | zero =>
    rw [evaluation]
    convert (hasSum_ite_eq (0 : ℕ) (1 : ℂ)) using 1
    funext d
    cases d
    · simp [term_zero]
    · simp [term, symTrace]
  | succ n =>
    cases m with
    | zero =>
      rw [evaluation]
      convert (hasSum_ite_eq (0 : ℕ) (1 : ℂ)) using 1
      funext d
      cases d
      · simp [term_zero]
      · simp [term, symTrace]
    | succ m =>
      let xs : Fin n → ℂ := fun i => x i.succ
      let ys : Fin m → ℂ := fun j => y j.succ
      have hx := series n (m + 1) xs y t (fun i j => h i.succ j)
      have hy := series (n + 1) m x ys t (fun i j => h i j.succ)
      have hxy := series n m xs ys t (fun i j => h i.succ j.succ)
      rw [evaluation]
      refine geometric_recurrence _ _ (t * x 0 * y 0) _ (h 0 0)
        ((hx.add hy).sub hxy) ?_ ?_
      · simp [term_zero]
      · intro d
        change term (n + 1) (m + 1) x y t (d + 1) =
          term n (m + 1) xs y t (d + 1) + term (n + 1) m x ys t (d + 1) -
            term n m xs ys t (d + 1) +
              t * x 0 * y 0 * term (n + 1) (m + 1) x y t d
        dsimp only [term, xs, ys]
        rw [trace_step n x d, trace_step m y d, pow_succ t d]
        ring
termination_by n + m
decreasing_by all_goals omega

end OMA.P_mo_118589

theorem OMA.solution : type_of% @OMA.S_mo_118589.main := by
  intro n _ α t h
  simp only [rectangularTrace, OMA.P_mo_118589.trace_star]
  exact
    OMA.P_mo_118589.series n n (wedgeEigenvalues n α)
      (fun j => star (wedgeEigenvalues n α j)) t h
