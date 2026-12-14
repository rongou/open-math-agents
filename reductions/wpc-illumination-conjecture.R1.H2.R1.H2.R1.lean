import OMAReductions.R_wpc_illumination_conjecture_R1_H2_R1

-- Reduction wpc-illumination-conjecture.R1.H2.R1.H2.R1 of step wpc-illumination-conjecture.R1.H2.R1.H2
-- Credit: @jonradoff

/-!
# Convex bodies with few singular boundary points, and the rest in illumination form

A vector `u ≠ 0` is an outer normal of a convex body `K` at a boundary point `x` when
`⟪u, y - x⟫ ≤ 0` for every `y ∈ K`. The point `x` is *singular* when it has two nonzero outer
normals that are not positive multiples of each other, that is, when the supporting hyperplane
at `x` is not unique. A direction `d` *illuminates* `x` when `x + ε • d` lies in the interior of
`K` for some `ε > 0`.

The step (a normalized convex body in dimension `n ≥ 3` that is not a parallelepiped is covered
by `2ⁿ - 1` smaller homothetic copies of itself) is split by the number of singular boundary
points, the singular points being written out in both hypotheses:
* H1: a convex body in dimension `n ≥ 3` with at most `2ⁿ - 2` singular boundary points is
  illuminated by `2ⁿ - 1` directions. Smooth bodies (no singular points) are the classical case
  (Hadwiger: `n + 1` directions), and so are bodies with at most `n` singular points
  (Boltyanski: `n + 1` directions).
* H2: the rest. A normalized body that is not a parallelepiped and has more than `2ⁿ - 2`
  singular boundary points is illuminated by `2ⁿ - 1` directions: the illumination conjecture
  for this class, open for every `n ≥ 3`.
`main` splits on the number of singular points and turns illumination into covering by the
easy half of Boltyanski's equivalence, proved below: if `m` directions illuminate every point of
a convex body, then `m` smaller homothetic copies of the body cover it.
-/

namespace OMA.R_wpc_illumination_conjecture_R1_H2_R1_H2_R1

open OMA.S_wpc_illumination_conjecture (CoveredBy IsParallelepiped)

/-- A convex body in dimension `n ≥ 3` with at most `2ⁿ - 2` singular boundary points (points with
two nonzero outer normals that are not positive multiples of each other) is illuminated by
`2ⁿ - 1` directions. -/
def H1 : Prop :=
  ∀ n : ℕ, 3 ≤ n → ∀ K : Set (EuclideanSpace ℝ (Fin n)), Convex ℝ K → IsCompact K →
    (interior K).Nonempty →
    Set.encard {x | x ∈ K ∧ x ∉ interior K ∧ ∃ u v : EuclideanSpace ℝ (Fin n), u ≠ 0 ∧ v ≠ 0 ∧
        (∀ y ∈ K, inner ℝ u (y - x) ≤ 0) ∧ (∀ y ∈ K, inner ℝ v (y - x) ≤ 0) ∧
        ∀ t : ℝ, 0 < t → v ≠ t • u} ≤ ((2 ^ n - 2 : ℕ) : ℕ∞) →
    ∃ d : Fin (2 ^ n - 1) → EuclideanSpace ℝ (Fin n),
      ∀ x ∈ K, ∃ i, ∃ ε : ℝ, 0 < ε ∧ x + ε • d i ∈ interior K

/-- The rest, in illumination form: a normalized convex body in dimension `n ≥ 3` that is not a
parallelepiped and has more than `2ⁿ - 2` singular boundary points is illuminated by `2ⁿ - 1`
directions. -/
def H2 : Prop :=
  ∀ n : ℕ, 3 ≤ n → ∀ K : Set (EuclideanSpace ℝ (Fin n)), Convex ℝ K → IsCompact K →
    (0 : EuclideanSpace ℝ (Fin n)) ∈ interior K → K ⊆ Metric.closedBall 0 1 →
    (∃ y ∈ K, ‖y‖ = 1) → ¬ IsParallelepiped K →
    ((2 ^ n - 2 : ℕ) : ℕ∞) <
      Set.encard {x | x ∈ K ∧ x ∉ interior K ∧ ∃ u v : EuclideanSpace ℝ (Fin n), u ≠ 0 ∧ v ≠ 0 ∧
        (∀ y ∈ K, inner ℝ u (y - x) ≤ 0) ∧ (∀ y ∈ K, inner ℝ v (y - x) ≤ 0) ∧
        ∀ t : ℝ, 0 < t → v ≠ t • u} →
    ∃ d : Fin (2 ^ n - 1) → EuclideanSpace ℝ (Fin n),
      ∀ x ∈ K, ∃ i, ∃ ε : ℝ, 0 < ε ∧ x + ε • d i ∈ interior K

open Set

theorem add_smul_mem_interior_of_le {n : ℕ} {K : Set (EuclideanSpace ℝ (Fin n))}
    (hK : Convex ℝ K) {x d : EuclideanSpace ℝ (Fin n)} (hx : x ∈ K) {ε ε' : ℝ}
    (h : x + ε • d ∈ interior K) (h0 : 0 < ε') (h1 : ε' ≤ ε) : x + ε' • d ∈ interior K := by
  have hε : 0 < ε := lt_of_lt_of_le h0 h1
  have ht : ε' / ε ∈ Ioc (0 : ℝ) 1 :=
    ⟨div_pos h0 hε, (div_le_one hε).2 h1⟩
  simpa only [smul_smul, div_mul_cancel₀ _ (ne_of_gt hε)] using
    hK.add_smul_mem_interior hx h ht

/-- Illumination by finitely many directions is uniform on a compact convex set. -/
theorem exists_uniform_of_illuminates {n m : ℕ} {K : Set (EuclideanSpace ℝ (Fin n))}
    (hKc : IsCompact K) (hK : Convex ℝ K) (d : Fin m → EuclideanSpace ℝ (Fin n))
    (h : ∀ x ∈ K, ∃ i, ∃ ε : ℝ, 0 < ε ∧ x + ε • d i ∈ interior K) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ x ∈ K, ∃ i, x + δ • d i ∈ interior K := by
  classical
  let U : Fin m × ℕ → Set (EuclideanSpace ℝ (Fin n)) :=
    fun p => {x | x + (1 / ((p.2 : ℝ) + 1)) • d p.1 ∈ interior K}
  have hU : ∀ p, IsOpen (U p) := by
    intro p
    exact isOpen_interior.preimage (continuous_id.add continuous_const)
  have hcov : K ⊆ ⋃ p, U p := by
    intro x hx
    obtain ⟨i, ε, hε, hi⟩ := h x hx
    obtain ⟨k, hk⟩ := exists_nat_one_div_lt hε
    refine mem_iUnion.2 ⟨(i, k), ?_⟩
    exact add_smul_mem_interior_of_le hK hx hi (by positivity) hk.le
  obtain ⟨t, ht⟩ := hKc.elim_finite_subcover U hU hcov
  let N : ℕ := t.sup Prod.snd
  have hpos : 0 < (1 / ((N : ℝ) + 1)) := by positivity
  refine ⟨1 / ((N : ℝ) + 1), hpos, ?_⟩
  intro x hx
  obtain ⟨p, hp⟩ := mem_iUnion.1 (ht hx)
  obtain ⟨hpt, hpx⟩ := mem_iUnion.1 hp
  refine ⟨p.1, add_smul_mem_interior_of_le hK hx hpx hpos ?_⟩
  have hpN : p.2 ≤ N := Finset.le_sup hpt
  apply one_div_le_one_div_of_le (by positivity)
  exact_mod_cast Nat.add_le_add_right hpN 1

/-- If fixed translates `x + t i` move every point of the compact set `K` into its interior, then
for a ratio slightly below one the homothets of `K` about any centre `c`, shifted by the
translates, cover `K`. -/
theorem coveredBy_of_translates {n m : ℕ} {K : Set (EuclideanSpace ℝ (Fin n))}
    (hKc : IsCompact K) (c : EuclideanSpace ℝ (Fin n))
    (t : Fin m → EuclideanSpace ℝ (Fin n)) (h : ∀ x ∈ K, ∃ i, x + t i ∈ interior K) :
    CoveredBy K m := by
  classical
  have hnear : Filter.Eventually
      (fun r : ℝ => ∀ x ∈ K, ∃ i, c + r • (x + t i - c) ∈ interior K)
      (nhds 1) := by
    apply hKc.eventually_forall_of_forall_eventually
    intro x hx
    obtain ⟨i, hi⟩ := h x hx
    have hf : Continuous (fun z : ℝ × EuclideanSpace ℝ (Fin n) =>
        c + z.1 • (z.2 + t i - c)) := by fun_prop
    have hi' : c + (1 : ℝ) • (x + t i - c) ∈ interior K := by
      have heq : c + (1 : ℝ) • (x + t i - c) = x + t i := by module
      rw [heq]
      exact hi
    exact (hf.continuousAt.eventually (isOpen_interior.mem_nhds hi')).mono
      (fun z hz => ⟨i, hz⟩)
  obtain ⟨ε, hε, he⟩ := Metric.eventually_nhds_iff.mp hnear
  let r : ℝ := 1 + ε / 2
  have hr : 1 < r := by dsimp [r]; linarith
  have hr0 : 0 < r := lt_trans zero_lt_one hr
  have hrne : r ≠ 0 := ne_of_gt hr0
  have hdist : dist r 1 < ε := by
    rw [Real.dist_eq, abs_of_nonneg (by dsimp [r]; linarith)]
    dsimp [r]
    linarith
  have hcov := he hdist
  refine ⟨(fun _ => r⁻¹), (fun i => (1 - r⁻¹) • c - t i), ?_, ?_⟩
  · intro i
    exact ⟨inv_pos.mpr hr0, inv_lt_one_of_one_lt₀ hr⟩
  · intro x hx
    obtain ⟨i, hi⟩ := hcov x hx
    apply Set.mem_iUnion.mpr
    refine ⟨i, c + r • (x + t i - c), interior_subset hi, ?_⟩
    simp only [smul_add, smul_smul, inv_mul_cancel₀ hrne, one_smul, sub_smul]
    module

/-- Boltyanski's easy direction: illumination of every point by `m` directions gives a cover by
`m` smaller homothets. -/
theorem coveredBy_of_illuminates {n m : ℕ} {K : Set (EuclideanSpace ℝ (Fin n))}
    (hKc : IsCompact K) (hK : Convex ℝ K) (d : Fin m → EuclideanSpace ℝ (Fin n))
    (h : ∀ x ∈ K, ∃ i, ∃ ε : ℝ, 0 < ε ∧ x + ε • d i ∈ interior K) :
    CoveredBy K m := by
  obtain ⟨δ, -, hcov⟩ := exists_uniform_of_illuminates hKc hK d h
  exact coveredBy_of_translates hKc 0 (fun i => δ • d i) hcov

theorem main : H1 → H2 → OMA.R_wpc_illumination_conjecture_R1_H2_R1.H2 := by
  intro h1 h2 n hn K hK hKc h0 hball hy hP
  have hKi : (interior K).Nonempty := ⟨0, h0⟩
  have hill : ∃ d : Fin (2 ^ n - 1) → EuclideanSpace ℝ (Fin n),
      ∀ x ∈ K, ∃ i, ∃ ε : ℝ, 0 < ε ∧ x + ε • d i ∈ interior K := by
    by_contra hno
    exact hno (h2 n hn K hK hKc h0 hball hy hP
      (not_le.1 fun hle => hno (h1 n hn K hK hKc hKi hle)))
  obtain ⟨d, hd⟩ := hill
  exact coveredBy_of_illuminates hKc hK d hd

end OMA.R_wpc_illumination_conjecture_R1_H2_R1_H2_R1
