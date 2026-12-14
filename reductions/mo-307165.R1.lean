import OMAStatements.S_mo_307165
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Order.Interval.Set.Monotone
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

namespace OMA.R_mo_307165_R1

-- Credit: @bigdegenenergy.
open OMA.S_mo_307165 (IsFullDim IsVertexTransitive IsEdgeTransitive vertices)

/-- The weight-`k` zero-one vectors give the vertices of a `d`-dimensional
hypersimplex. Their affine span is the coordinate-sum hyperplane. Coordinate
permutations are transitive on these vectors and on their one-exchange pairs,
which are precisely the edges. -/
def H1 : Prop :=
  ∀ d k : ℕ, 1 ≤ k → k ≤ d →
    ∃ (V : Finset (EuclideanSpace ℝ (Fin d)))
      (a : EuclideanSpace ℝ (Fin d) →ᵃ[ℝ] EuclideanSpace ℝ (Fin (d + 1))),
      Isometry a ∧
      a '' vertices V =
        {x | (∀ i, x i = 0 ∨ x i = 1) ∧ ∑ i, (x i : ℝ) = (k : ℝ)} ∧
      IsFullDim V ∧ IsVertexTransitive V ∧ IsEdgeTransitive V ∧
      (vertices V).ncard = (d + 1).choose k

/-- The equally spaced points on the unit circle form a full-dimensional
polygon. Its edges join cyclic neighbors, so rotations suffice for both
transitivity properties. -/
def H2 : Prop :=
  ∀ n : ℕ, 3 ≤ n →
    ∃ V : Finset (EuclideanSpace ℝ (Fin 2)),
      vertices V = Set.range (fun j : Fin n =>
        let t : ℝ := 2 * Real.pi * (j.val : ℝ) / (n : ℝ)
        WithLp.toLp 2 (![Real.cos t, Real.sin t] : Fin 2 → ℝ)) ∧
      IsFullDim V ∧ IsVertexTransitive V ∧ IsEdgeTransitive V ∧
      (vertices V).ncard = n

/-- Cartesian powers in the Euclidean direct sum. A vertex is a tuple of
vertices. An exposed edge varies in exactly one factor, so factor symmetries
and permutations of the factors act transitively on the edges. -/
def H3 : Prop :=
  ∀ (d m : ℕ) (V : Finset (EuclideanSpace ℝ (Fin d))), 1 ≤ m →
    IsFullDim V → IsVertexTransitive V → IsEdgeTransitive V →
    ∃ (e : Fin m × Fin d ≃ Fin (d * m))
      (W : Finset (EuclideanSpace ℝ (Fin (d * m)))),
      (W : Set (EuclideanSpace ℝ (Fin (d * m)))) =
        {x | ∀ j : Fin m, WithLp.toLp 2 (fun i : Fin d => x (e (j, i))) ∈ V} ∧
      IsFullDim W ∧ IsVertexTransitive W ∧ IsEdgeTransitive W ∧
      (vertices W).ncard = (vertices V).ncard ^ m

private theorem choose_strictMonoOn_half (n : ℕ) :
    StrictMonoOn (fun k => n.choose k) (Set.Iic (n / 2)) := by
  apply strictMonoOn_Iic_of_lt_succ
  intro k hk
  change n.choose k < n.choose (k + 1)
  have hpos : 0 < n.choose k := Nat.choose_pos (by omega)
  have hfactor : k + 1 < n - k := by omega
  by_contra! h
  have hmul := Nat.mul_le_mul_right (k + 1) h
  rw [Nat.choose_succ_right_eq] at hmul
  exact (not_lt_of_ge hmul) (Nat.mul_lt_mul_of_pos_left hfactor hpos)

theorem main : H1 → H2 → H3 → type_of% @OMA.S_mo_307165.main := by
  intro h1 h2 h3
  constructor
  · intro d hd
    have hex (i : Fin ((d + 1) / 2)) :
        ∃ V : Finset (EuclideanSpace ℝ (Fin d)),
          (IsFullDim V ∧ IsVertexTransitive V ∧ IsEdgeTransitive V) ∧
            (vertices V).ncard = (d + 1).choose (i.val + 1) := by
      have hi := i.isLt
      obtain ⟨V, _, _, _, hfull, hv, he, hc⟩ := h1 d (i.val + 1) (by omega) (by omega)
      exact ⟨V, ⟨hfull, hv, he⟩, hc⟩
    choose F hprop hcard using hex
    refine ⟨F, hprop, ?_⟩
    intro i j hij
    change (vertices (F i)).ncard = (vertices (F j)).ncard at hij
    rw [hcard, hcard] at hij
    have hi : i.val + 1 ∈ Set.Iic ((d + 1) / 2) := by
      have := i.isLt
      change i.val + 1 ≤ (d + 1) / 2
      omega
    have hj : j.val + 1 ∈ Set.Iic ((d + 1) / 2) := by
      have := j.isLt
      change j.val + 1 ≤ (d + 1) / 2
      omega
    have h := (choose_strictMonoOn_half (d + 1)).injOn hi hj hij
    exact Fin.ext (by omega)
  · intro m hm N
    let n := max 3 N
    obtain ⟨V, _, hfull, hv, he, hc⟩ := h2 n (le_max_left 3 N)
    obtain ⟨_, W, _, hfull', hv', he', hc'⟩ := h3 2 m V hm hfull hv he
    refine ⟨W, hfull', hv', he', ?_⟩
    rw [hc', hc]
    calc
      N ≤ n := le_max_right 3 N
      _ = n ^ 1 := (pow_one n).symm
      _ ≤ n ^ m := pow_le_pow_right₀ (by dsimp [n]; omega) hm

end OMA.R_mo_307165_R1
