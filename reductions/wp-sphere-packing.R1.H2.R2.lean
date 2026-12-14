import OMAReductions.R_wp_sphere_packing_R1

-- Reduction wp-sphere-packing.R1.H2.R2 of step wp-sphere-packing.R1.H2
-- Credit: @Eloitor

namespace OMA.R_wp_sphere_packing_R1_H2_R2

open MeasureTheory Filter Topology OMA.S_wp_sphere_packing

/-!
# Five-dimensional packing via rigid finite replacements in √2 D₅

Use complete saturation in the sense of Fejes Tóth, G. Kuperberg and W. Kuperberg,
Highly saturated packings and reduced coverings (arXiv:math/9511225). A finite
replacement removes a set S of lattice sites and inserts new centers separated
from one another and from the untouched lattice by at least two.

H1 asks for the covolume and a covering property of the reference lattice.
H2 is the open geometric step. It suffices to test the following candidates.

* Minimize the number m of removed sites among replacements gaining a ball.
  Keep exactly m + 1 new centers. Translate a removed site to zero.
  Each proper subset of the holes can serve at most its own size in new
  centers. Consequently every cut of S has a crossing edge shorter than four,
  so S lies in the closed ball of radius 4(m - 1). For each m this leaves
  finitely many sets S. Only lattice sites within distance four of S matter.
* Maximize the sum of squared norms of the new centers for these holes.
  The covering in H1 makes the feasible set bounded. A nonzero velocity that
  does not decrease contact distances or the objective to first order would
  strictly improve the objective along a short straight segment.
* Thus the linear contact forms contain a basis of the dual velocity space.
  Indeed, a common null vector could be tried in either sign. This selects
  5(m + 1) independent rows from the contact equations. All center coordinates
  are algebraic, since applying any rational derivation gives a null vector.
  The derivation extension lemma below comes from the credited LTS Wiki proof.
* Finally compare the centers in a ball of radius R + 1 to the lattice
  sites in radius R + 3. Count translates of a fundamental domain, then
  let R tend to infinity. The boundary error vanishes in the density ratio.

The number m is unbounded. No bound on the complexity of all patches is assumed.
-/


/-- The scaled even-sum lattice has covolume 8√2 and its open radius-two
balls cover space. For the covering, round the five coordinates after rescaling
and, if necessary, flip the rounding at a largest error to correct parity. -/
def H1 : Prop :=
  let L : Set (EuclideanSpace ℝ (Fin 5)) :=
    {x | ∃ z : Fin 5 → ℤ, Even (∑ i, z i) ∧ ∀ i, x i = Real.sqrt 2 * z i}
  ∃ b : Module.Basis (Fin 5) ℝ (EuclideanSpace ℝ (Fin 5)),
    (Submodule.span ℤ (Set.range b) : Set (EuclideanSpace ℝ (Fin 5))) = L ∧
    (volume (ZSpan.fundamentalDomain b)).toReal = 8 * Real.sqrt 2 ∧
    ∀ x, ∃ z ∈ L, dist x z < 2

/-- Finite contact test. For one extra center in the holes S, assume every
proper set U of holes can accommodate at most its own size from this family.
Restrict to algebraic centers with a basis of contact forms.
The test asks for a nonzero velocity with nondecreasing second moment to
first order, not closing any contacts. For fixed centers these are linear
inequalities. Frozen sites at distance at least four from S play no role. -/
def H2 : Prop :=
  let L : Set (EuclideanSpace ℝ (Fin 5)) :=
    {x | ∃ z : Fin 5 → ℤ, Even (∑ i, z i) ∧ ∀ i, x i = Real.sqrt 2 * z i}
  ∀ (S : Finset (EuclideanSpace ℝ (Fin 5))), ↑S ⊆ L →
    (0 : EuclideanSpace ℝ (Fin 5)) ∈ S →
    (∀ z ∈ S, ‖z‖ ≤ 4 * (S.card - 1 : ℕ)) →
    let A := {z ∈ L \ ↑S | ∃ w ∈ S, dist z w < 4}
    ∀ (ι : Type) [Fintype ι], Fintype.card ι = S.card + 1 →
    ∀ p : ι → EuclideanSpace ℝ (Fin 5),
    (∀ i j, i ≠ j → 2 ≤ dist (p i) (p j)) →
    (∀ i, ∃ z ∈ S, dist (p i) z < 2) →
    (∀ i, ∀ z ∈ A, 2 ≤ dist (p i) z) →
    (∀ U : Finset (EuclideanSpace ℝ (Fin 5)), U ⊂ S →
      ∀ I : Finset ι, (∀ i ∈ I, ∀ z ∈ S, dist (p i) z < 2 → z ∈ U) →
        I.card ≤ U.card) →
    (∀ i j, IsAlgebraic ℚ (p i j)) →
    (∃ (κ : Type) (B : Module.Basis κ ℝ (Module.Dual ℝ (ι → EuclideanSpace ℝ (Fin 5)))), ∀ k,
      (∃ i j, dist (p i) (p j) = 2 ∧ ∀ v, B k v = inner ℝ (p i - p j) (v i - v j)) ∨
      (∃ i, ∃ z ∈ A, dist (p i) z = 2 ∧ ∀ v, B k v = inner ℝ (p i - z) (v i))) →
    ∃ v : ι → EuclideanSpace ℝ (Fin 5), (∃ i, v i ≠ 0) ∧
      0 ≤ ∑ i, inner ℝ (p i) (v i) ∧
      (∀ i j, dist (p i) (p j) = 2 →
        0 ≤ inner ℝ (p i - p j) (v i - v j)) ∧
      (∀ i, ∀ z ∈ A, dist (p i) z = 2 →
        0 ≤ inner ℝ (p i - z) (v i))

section Motion

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {ι : Type} [Fintype ι]

/-- At a contact, the quadratic term in a squared distance is nonnegative.
Away from contact, continuity suffices. -/
lemma move_pair (x y u w : E) (hd : 2 ≤ dist x y)
    (hc : dist x y = 2 → 0 ≤ inner ℝ (x - y) (u - w)) :
    ∀ᶠ t : ℝ in 𝓝[>] 0, 2 ≤ dist (x + t • u) (y + t • w) := by
  rcases hd.eq_or_lt with he | hl
  · have hi := hc he.symm
    filter_upwards [self_mem_nhdsWithin] with t ht
    have ht' : 0 < t := ht
    rw [dist_eq_norm, add_sub_add_comm, ← smul_sub]
    rw [dist_eq_norm] at he
    have h := norm_add_sq_real (x - y) (t • (u - w))
    rw [real_inner_smul_right, ← he] at h
    nlinarith [mul_nonneg ht'.le hi, sq_nonneg ‖t • (u - w)‖,
      norm_nonneg (x - y + t • (u - w))]
  · have h : Continuous (fun t : ℝ => dist (x + t • u) (y + t • w)) := by fun_prop
    have he := h.continuousWithinAt (x := 0) (s := Set.Ioi 0)
    exact (he.eventually (lt_mem_nhds (by simpa using hl))).mono fun _ ht => le_of_lt ht

lemma increase_moment (p v : ι → E) (hv : ∃ i, v i ≠ 0)
    (hm : 0 ≤ ∑ i, inner ℝ (p i) (v i)) (t : ℝ) (ht : 0 < t) :
    (∑ i, ‖p i‖ ^ 2) < ∑ i, ‖p i + t • v i‖ ^ 2 := by
  have hp : 0 < ∑ i, ‖t • v i‖ ^ 2 := by
    obtain ⟨i, hi⟩ := hv
    exact Finset.sum_pos' (fun _ _ => sq_nonneg _)
      ⟨i, Finset.mem_univ _, pow_pos (norm_pos_iff.mpr (smul_ne_zero ht.ne' hi)) 2⟩
  simp only [norm_add_sq_real, real_inner_smul_right, Finset.sum_add_distrib,
    ← Finset.mul_sum]
  linarith [mul_nonneg ht.le hm]

/-- A frozen exterior is infinite, but only finitely many of its sites need
checking along a sufficiently short segment. -/
lemma move_exterior (x u : E) (A : Set E)
    (hfin : (Metric.ball x 3 ∩ A).Finite)
    (hd : ∀ z ∈ A, 2 ≤ dist x z)
    (hc : ∀ z ∈ A, dist x z = 2 → 0 ≤ inner ℝ (x - z) u) :
    ∀ᶠ t : ℝ in 𝓝[>] 0, ∀ z ∈ A, 2 ≤ dist (x + t • u) z := by
  have hn : ∀ᶠ t : ℝ in 𝓝[>] 0, ∀ z ∈ Metric.ball x 3 ∩ A,
      2 ≤ dist (x + t • u) z := by
    refine (eventually_all_finite hfin).mpr fun z hz => ?_
    simpa using move_pair x z u 0 (hd z hz.2) (by simpa using hc z hz.2)
  have h : Continuous (fun t : ℝ => x + t • u) := by fun_prop
  have hb : ∀ᶠ t : ℝ in 𝓝[>] 0, x + t • u ∈ Metric.ball x 1 :=
    (h.continuousWithinAt (x := 0) (s := Set.Ioi 0)).eventually
      (by simpa only [zero_smul, add_zero] using
        (show ∀ᶠ y in 𝓝 x, y ∈ Metric.ball x 1 from Metric.ball_mem_nhds x one_pos))
  filter_upwards [hn, hb] with t ht ht' z hz
  by_cases hzx : z ∈ Metric.ball x 3
  · exact ht z ⟨hzx, hz⟩
  rw [Metric.mem_ball] at ht' hzx
  linarith [dist_triangle z (x + t • u) x, dist_comm z (x + t • u)]

end Motion

/-- Optimize over all placements consistent with the frozen exterior. -/
lemma max_moment {E : Type} [NormedAddCommGroup E] [ProperSpace E]
    {ι : Type} [Fintype ι] (A : Set E) (hbound : ∃ R : ℝ, ∀ x : E,
      (∀ z ∈ A, 2 ≤ dist x z) → ‖x‖ ≤ R)
    (q : ι → E) (hq : ∀ i j, i ≠ j → 2 ≤ dist (q i) (q j))
    (ha : ∀ i, ∀ z ∈ A, 2 ≤ dist (q i) z) :
    ∃ p : ι → E, (∀ i j, i ≠ j → 2 ≤ dist (p i) (p j)) ∧
      (∀ i, ∀ z ∈ A, 2 ≤ dist (p i) z) ∧
      ∀ y : ι → E, (∀ i j, i ≠ j → 2 ≤ dist (y i) (y j)) →
        (∀ i, ∀ z ∈ A, 2 ≤ dist (y i) z) →
        (∑ i, ‖y i‖ ^ 2) ≤ ∑ i, ‖p i‖ ^ 2 := by
  obtain ⟨R, hR⟩ := hbound
  let K := {p : ι → E | (∀ i j, i ≠ j → 2 ≤ dist (p i) (p j)) ∧
    (∀ i, ∀ z ∈ A, 2 ≤ dist (p i) z)}
  have hclosed : IsClosed K := by
    change IsClosed ({p : ι → E | ∀ i j, i ≠ j → 2 ≤ dist (p i) (p j)} ∩
      {p : ι → E | ∀ i, ∀ z ∈ A, 2 ≤ dist (p i) z})
    apply IsClosed.inter
    · simp only [Set.ofPred_forall]
      exact isClosed_iInter fun i => isClosed_iInter fun j => isClosed_iInter fun _ =>
        isClosed_le continuous_const ((continuous_apply i).dist (continuous_apply j))
    · simp only [Set.ofPred_forall]
      exact isClosed_iInter fun i => isClosed_iInter fun z => isClosed_iInter fun _ =>
        isClosed_le continuous_const ((continuous_apply i).dist continuous_const)
  have hcompact : IsCompact K := by
    apply (isCompact_univ_pi (fun _ : ι => isCompact_closedBall (0 : E) R)).of_isClosed_subset
      hclosed
    intro p hp i _
    simpa using hR (p i) (hp.2 i)
  have hcont : Continuous (fun p : ι → E => ∑ i, ‖p i‖ ^ 2) := by fun_prop
  obtain ⟨p, hp, hm⟩ := hcompact.exists_isMaxOn ⟨q, hq, ha⟩ hcont.continuousOn
  exact ⟨p, hp.1, hp.2, fun _ hy hy' => hm ⟨hy, hy'⟩⟩

lemma motion_obstruction {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {ι : Type} [Fintype ι] (A : Set E) (p : ι → E)
    (hfin : ∀ x, (Metric.ball x 3 ∩ A).Finite)
    (hp : ∀ i j, i ≠ j → 2 ≤ dist (p i) (p j))
    (ha : ∀ i, ∀ z ∈ A, 2 ≤ dist (p i) z)
    (hm : ∀ y : ι → E, (∀ i j, i ≠ j → 2 ≤ dist (y i) (y j)) →
      (∀ i, ∀ z ∈ A, 2 ≤ dist (y i) z) →
      (∑ i, ‖y i‖ ^ 2) ≤ ∑ i, ‖p i‖ ^ 2)
    (v : ι → E) (hv : ∃ i, v i ≠ 0) (hd : 0 ≤ ∑ i, inner ℝ (p i) (v i))
    (hi : ∀ i j, dist (p i) (p j) = 2 →
      0 ≤ inner ℝ (p i - p j) (v i - v j))
    (he : ∀ i, ∀ z ∈ A, dist (p i) z = 2 → 0 ≤ inner ℝ (p i - z) (v i)) :
    False := by
  have h₁ : ∀ᶠ t : ℝ in 𝓝[>] 0, ∀ i j, i ≠ j →
      2 ≤ dist (p i + t • v i) (p j + t • v j) :=
    eventually_all.mpr fun i => eventually_all.mpr fun j => eventually_all.mpr fun hij =>
      move_pair _ _ _ _ (hp i j hij) (hi i j)
  have h₂ : ∀ᶠ t : ℝ in 𝓝[>] 0, ∀ i, ∀ z ∈ A, 2 ≤ dist (p i + t • v i) z :=
    eventually_all.mpr fun i => move_exterior _ _ _ (hfin _) (ha i) (he i)
  obtain ⟨t, ht, ht₁, ht₂⟩ :=
    ((show ∀ᶠ t : ℝ in 𝓝[>] 0, 0 < t from self_mem_nhdsWithin).and (h₁.and h₂)).exists
  exact (increase_moment p v hv hd t ht).not_ge (hm _ ht₁ ht₂)

/-- A set of linear tests separating velocities contains a basis of the dual. -/
lemma tests_basis {V : Type} [AddCommGroup V] [Module ℝ V] [FiniteDimensional ℝ V]
    (T : Set (Module.Dual ℝ V))
    (h : ∀ v : V, (∀ f ∈ T, f v = 0) → v = 0) :
    ∃ (κ : Type) (B : Module.Basis κ ℝ (Module.Dual ℝ V)), ∀ k, B k ∈ T := by
  have ha : (Submodule.span ℝ T).dualCoannihilator = ⊥ := by
    refine eq_bot_iff.mpr fun v hv => (show v = 0 from h v ?_)
    exact fun f hf => (Submodule.mem_dualCoannihilator v).mp hv f (Submodule.subset_span hf)
  have ht : Submodule.span ℝ T = ⊤ := by
    rw [← Subspace.dualCoannihilator_dualAnnihilator_eq (W := Submodule.span ℝ T),
      ha, Submodule.dualAnnihilator_bot]
  obtain ⟨S, hs, hspan, hli⟩ := exists_linearIndependent ℝ T
  have htop : ⊤ ≤ Submodule.span ℝ (Set.range ((↑) : S → Module.Dual ℝ V)) := by
    rw [Subtype.range_coe, hspan, ht]
  exact ⟨S, Module.Basis.mk hli htop, fun k => by simpa using hs k.property⟩

/-- A maximizing replacement has a square nonsingular subsystem of contact
equations. A vector killed by every contact could be tried in either sign. -/
lemma contact_basis {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] {ι : Type} [Fintype ι] (A : Set E) (p : ι → E)
    (hfin : ∀ x, (Metric.ball x 3 ∩ A).Finite)
    (hp : ∀ i j, i ≠ j → 2 ≤ dist (p i) (p j))
    (ha : ∀ i, ∀ z ∈ A, 2 ≤ dist (p i) z)
    (hm : ∀ y : ι → E, (∀ i j, i ≠ j → 2 ≤ dist (y i) (y j)) →
      (∀ i, ∀ z ∈ A, 2 ≤ dist (y i) z) →
      (∑ i, ‖y i‖ ^ 2) ≤ ∑ i, ‖p i‖ ^ 2) :
    ∃ (κ : Type) (B : Module.Basis κ ℝ (Module.Dual ℝ (ι → E))), ∀ k,
      (∃ i j, dist (p i) (p j) = 2 ∧ ∀ v, B k v = inner ℝ (p i - p j) (v i - v j)) ∨
      (∃ i, ∃ z ∈ A, dist (p i) z = 2 ∧ ∀ v, B k v = inner ℝ (p i - z) (v i)) := by
  let T : Set (Module.Dual ℝ (ι → E)) := {f |
    (∃ i j, dist (p i) (p j) = 2 ∧ ∀ v, f v = inner ℝ (p i - p j) (v i - v j)) ∨
    (∃ i, ∃ z ∈ A, dist (p i) z = 2 ∧ ∀ v, f v = inner ℝ (p i - z) (v i))}
  apply tests_basis T
  intro v hv
  have hi : ∀ i j, dist (p i) (p j) = 2 → inner ℝ (p i - p j) (v i - v j) = 0 := by
    intro i j h
    let f : Module.Dual ℝ (ι → E) := (innerₗ E (p i - p j)).comp
      ((LinearMap.proj i : (ι → E) →ₗ[ℝ] E) - (LinearMap.proj j : (ι → E) →ₗ[ℝ] E))
    exact hv f (Or.inl ⟨i, j, h, fun _ => rfl⟩)
  have he : ∀ i, ∀ z ∈ A, dist (p i) z = 2 → inner ℝ (p i - z) (v i) = 0 := by
    intro i z hz h
    let f : Module.Dual ℝ (ι → E) := (innerₗ E (p i - z)).comp (LinearMap.proj i : (ι → E) →ₗ[ℝ] E)
    exact hv f (Or.inr ⟨i, z, hz, h, fun _ => rfl⟩)
  by_contra hn
  obtain ⟨i, hi0⟩ : ∃ i, v i ≠ 0 := not_forall.mp (fun h => hn (funext h))
  rcases le_total 0 (∑ i, inner ℝ (p i) (v i)) with hd | hd
  · exact motion_obstruction A p hfin hp ha hm v ⟨i, hi0⟩ hd
      (fun j k h => (hi j k h).ge) (fun j z hz h => (he j z hz h).ge)
  · apply motion_obstruction A p hfin hp ha hm (-v) ⟨i, neg_ne_zero.mpr hi0⟩
    · simpa only [Pi.neg_apply, inner_neg_right, Finset.sum_neg_distrib, neg_nonneg] using hd
    · intro j k h
      rw [Pi.neg_apply, Pi.neg_apply, (show -v j - -v k = -(v j - v k) by abel), inner_neg_right, hi j k h, neg_zero]
    · intro j z hz h
      rw [Pi.neg_apply, inner_neg_right, he j z hz h, neg_zero]

section Algebraic

open Set KaehlerDifferential

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/4669dde67fc63e1c1ae76325e54f72e71f049b96/proofs/Erdos104.erdos_104.R3.H2.lean#L16-L46 (via LTS Wiki)
lemma prescribeBasis {ι K : Type} [Field K] [CharZero K] [Algebra ℚ K] {v : ι → K}
    (hv : IsTranscendenceBasis ℚ v) (w : ι → K) :
    ∃ δ : Derivation ℚ K K, ∀ i, δ (v i) = w i := by
  let P := MvPolynomial ι ℚ
  let F := IntermediateField.adjoin ℚ (range v)
  let : Algebra ℚ (FractionRing P) := OreLocalization.instAlgebra
  let : Algebra ℚ F := F.algebra'
  let : SMul ℚ F := (inferInstance : Algebra ℚ F).toSMul
  let e : FractionRing P ≃+* F := hv.1.aevalEquivField.toRingEquiv
  let : Algebra P F := (e.toRingHom.comp (algebraMap P (FractionRing P))).toAlgebra
  let : IsScalarTower ℚ P F := IsScalarTower.of_algebraMap_eq (R := ℚ) (S := P) (A := F)
    (fun r => (RingHom.map_rat_algebraMap (algebraMap P F) r).symm)
  let eP : FractionRing P ≃ₐ[P] F :=
    { e with commutes' := fun _ => rfl }
  let : IsFractionRing P F := IsLocalization.isLocalization_of_algEquiv _ eP
  let : Algebra.FormallyEtale P F := Algebra.FormallyEtale.of_isLocalization (nonZeroDivisors P)
  let : Algebra.IsAlgebraic F K := hv.isAlgebraic_field
  let : Algebra.FormallyEtale F K := Algebra.FormallyEtale.of_isSeparable F K
  let bF := (isBaseChange_of_formallyEtale ℚ P F).basis (mvPolynomialBasis ℚ ι)
  let bK := (isBaseChange_of_formallyEtale ℚ F K).basis bF
  have hb (i : ι) : bK i = D ℚ K (v i) := by
    change ((isBaseChange_of_formallyEtale ℚ F K).basis _) i = _
    rw [IsBaseChange.basis_apply]
    change map ℚ ℚ F K (((isBaseChange_of_formallyEtale ℚ P F).basis _) i) = _
    rw [IsBaseChange.basis_apply, mvPolynomialBasis_apply, map_D, map_D]
    congr 1
    change (e (algebraMap P (FractionRing P) (.X i)) : K) = v i
    exact hv.1.aevalEquivField_algebraMap_apply_coe (.X i) |>.trans (MvPolynomial.aeval_X _ _)
  refine ⟨linearMapEquivDerivation ℚ K (bK.constr K w), fun i => ?_⟩
  change bK.constr K w (D ℚ K (v i)) = w i
  rw [← hb, Module.Basis.constr_basis]

lemma algebraic_of_all_derivations (a : ℝ) (ha : ∀ δ : Derivation ℚ ℝ ℝ, δ a = 0) :
    IsAlgebraic ℚ a := by
  by_contra ht
  have hs : AlgebraicIndepOn ℚ id {a} :=
    (algebraicIndependent_singleton_iff (R := ℚ) (x := fun z : ({a} : Set ℝ) => z.val)
      ⟨a, rfl⟩).mpr ht
  obtain ⟨t, hst, hb⟩ := exists_isTranscendenceBasis_superset hs
  obtain ⟨δ, hd⟩ := prescribeBasis hb (fun _ => 1)
  exact zero_ne_one ((ha δ).symm.trans (hd ⟨a, hst (mem_singleton a)⟩))

lemma deriv_checkerboard (δ : Derivation ℚ ℝ ℝ)
    (x : EuclideanSpace ℝ (Fin 5))
    (hx : ∃ z : Fin 5 → ℤ, Even (∑ i, z i) ∧ ∀ i, x i = Real.sqrt 2 * z i)
    (i : Fin 5) : δ (x i) = 0 := by
  obtain ⟨z, _, hz⟩ := hx
  have hs := congrArg δ (Real.mul_self_sqrt (by norm_num : (0 : ℝ) ≤ 2))
  have h2 : δ 2 = 0 := by simpa using δ.map_natCast 2
  rw [Derivation.leibniz, smul_eq_mul, h2] at hs
  have h0 : δ (Real.sqrt 2) = 0 :=
    (mul_eq_zero.mp (show Real.sqrt 2 * δ (Real.sqrt 2) = 0 by linarith)).resolve_left
      (by positivity)
  rw [hz i, Derivation.leibniz, h0, δ.map_intCast, smul_zero, smul_zero, add_zero]

/-- Differentiating a contact equation over the rationals yields precisely
the homogeneous contact constraint, with no analytic regularity needed. -/
lemma deriv_contact (δ : Derivation ℚ ℝ ℝ)
    (x y v : EuclideanSpace ℝ (Fin 5)) (hd : dist x y = 2)
    (hv : ∀ i, v i = δ (x i - y i)) :
    inner ℝ (x - y) v = 0 := by
  have hs : ∑ i, (x i - y i) ^ 2 = 4 := by
    have h : dist x y ^ 2 = 4 := by rw [hd]; norm_num
    rw [EuclideanSpace.dist_eq, Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)] at h
    simpa only [Real.dist_eq, sq_abs] using h
  have h4 : δ 4 = 0 := by simpa using δ.map_natCast 4
  have he := congrArg δ hs
  rw [map_sum, h4] at he
  have h : 2 * inner ℝ (x - y) v = 0 := by
    refine Eq.trans ?_ he
    rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [Pi.star_apply, star_trivial, PiLp.sub_apply, hv, pow_two, Derivation.leibniz,
      smul_eq_mul]
    ring
  linarith

/-- The contact basis kills every field derivation of the new coordinates. -/
lemma algebraic_centers {ι κ : Type}
    (p : ι → EuclideanSpace ℝ (Fin 5)) (A : Set (EuclideanSpace ℝ (Fin 5)))
    (ha : ∀ z ∈ A, ∃ a : Fin 5 → ℤ, Even (∑ i, a i) ∧ ∀ i, z i = Real.sqrt 2 * a i)
    (B : Module.Basis κ ℝ (Module.Dual ℝ (ι → EuclideanSpace ℝ (Fin 5))))
    (hb : ∀ k,
      (∃ i j, dist (p i) (p j) = 2 ∧ ∀ v, B k v = inner ℝ (p i - p j) (v i - v j)) ∨
      (∃ i, ∃ z ∈ A, dist (p i) z = 2 ∧ ∀ v, B k v = inner ℝ (p i - z) (v i))) :
    ∀ i j, IsAlgebraic ℚ (p i j) := by
  intro i j
  apply algebraic_of_all_derivations
  intro δ
  let v : ι → EuclideanSpace ℝ (Fin 5) := fun a => WithLp.toLp 2 (fun r => δ (p a r))
  have he : Module.Dual.eval ℝ (ι → EuclideanSpace ℝ (Fin 5)) v = 0 := by
    apply B.ext
    intro k
    change B k v = 0
    rcases hb k with ⟨a, b, hd, h⟩ | ⟨a, z, hz, hd, h⟩
    · rw [h]
      exact deriv_contact δ _ _ _ hd (fun r => by rw [map_sub]; rfl)
    · rw [h]
      exact deriv_contact δ _ _ _ hd (fun r => by
        rw [map_sub, deriv_checkerboard δ z (ha z hz) r, sub_zero])
  have hv : v = 0 := (Module.forall_dual_apply_eq_zero_iff ℝ v).mp
    (fun f => LinearMap.congr_fun he f)
  exact congrArg (fun u : ι → EuclideanSpace ℝ (Fin 5) => u i j) hv

end Algebraic

/-- A minimal set S of holes can be filled with exactly one extra center.
Minimality continues to constrain all other fillings of the same holes. -/
lemma minimal_holes (L : Submodule ℤ (EuclideanSpace ℝ (Fin 5)))
    (hcover : ∀ x, ∃ z ∈ L, dist x z < 2)
    (T F : Finset (EuclideanSpace ℝ (Fin 5))) (ht : ↑T ⊆ (L : Set (EuclideanSpace ℝ (Fin 5))))
    (hF : IsSpherePacking 5 F)
    (hf : ∀ x ∈ F, ∀ z ∈ L, z ∉ T → 2 ≤ dist x z) (hg : T.card < F.card) :
    ∃ S : Finset (EuclideanSpace ℝ (Fin 5)), ↑S ⊆ (L : Set (EuclideanSpace ℝ (Fin 5))) ∧
      (0 : EuclideanSpace ℝ (Fin 5)) ∈ S ∧
      (∃ G : Finset (EuclideanSpace ℝ (Fin 5)), G.card = S.card + 1 ∧
        IsSpherePacking 5 G ∧ (∀ x ∈ G, ∀ z ∈ L, z ∉ S → 2 ≤ dist x z)) ∧
      ∀ U : Finset (EuclideanSpace ℝ (Fin 5)), U ⊂ S →
        ∀ B : Finset (EuclideanSpace ℝ (Fin 5)), IsSpherePacking 5 B →
          (∀ x ∈ B, ∀ z ∈ L, z ∉ U → 2 ≤ dist x z) → B.card ≤ U.card := by
  classical
  let gain := fun S : Finset (EuclideanSpace ℝ (Fin 5)) =>
    ↑S ⊆ (L : Set (EuclideanSpace ℝ (Fin 5))) ∧ ∃ B : Finset (EuclideanSpace ℝ (Fin 5)), S.card < B.card ∧
      IsSpherePacking 5 B ∧ ∀ x ∈ B, ∀ z ∈ L, z ∉ S → 2 ≤ dist x z
  let P := fun n : ℕ => ∃ S, gain S ∧ S.card = n
  have hex : ∃ n, P n := ⟨_, T, ⟨ht, F, hg, hF, hf⟩, rfl⟩
  obtain ⟨S, ⟨hs, B, hB, hBpack, hBext⟩, hm⟩ := Nat.find_spec hex
  obtain ⟨x, hx⟩ := Finset.card_pos.mp (lt_of_le_of_lt (Nat.zero_le _) hB)
  obtain ⟨a, ha, hxa⟩ := hcover x
  have has : a ∈ S := Classical.byContradiction fun hn => hxa.not_ge (hBext x hx a ha hn)
  let f := fun y : EuclideanSpace ℝ (Fin 5) => y - a
  have hinj : Function.Injective f := fun _ _ h => sub_left_inj.mp h
  have hs' : ↑(S.image f) ⊆ (L : Set (EuclideanSpace ℝ (Fin 5))) := by
    intro z hz
    obtain ⟨w, hw, rfl⟩ := Finset.mem_image.mp hz
    exact L.sub_mem (hs hw) ha
  have hcard := Finset.card_image_of_injective S hinj
  obtain ⟨G, hG, hsize⟩ := Finset.exists_subset_card_eq (show S.card + 1 ≤ B.card from hB)
  refine ⟨S.image f, hs', Finset.mem_image.mpr ⟨a, has, sub_self _⟩,
    ⟨G.image f, by rw [Finset.card_image_of_injective G hinj, hsize, hcard], ?_, ?_⟩, ?_⟩
  · intro y hy z hz hne
    obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hy
    obtain ⟨w, hw, rfl⟩ := Finset.mem_image.mp hz
    rw [dist_eq_norm, show f u - f w = u - w by dsimp [f]; abel, ← dist_eq_norm]
    exact hBpack _ (hG hu) _ (hG hw) (fun e => hne (congrArg f e))
  · intro y hy z hz hn
    obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hy
    have hz' : z + a ∉ S := fun h => hn (Finset.mem_image.mpr ⟨z + a, h, add_sub_cancel_right _ _⟩)
    rw [dist_eq_norm, show f u - z = u - (z + a) by dsimp [f]; abel, ← dist_eq_norm]
    exact hBext u (hG hu) _ (L.add_mem hz ha) hz'
  · intro U hU D hD hd
    by_contra! hlt
    have hu : gain U := ⟨fun _ h => hs' (hU.1 h), D, hlt, hD, hd⟩
    have hle : Nat.find hex ≤ U.card := Nat.find_min' hex ⟨U, hu, rfl⟩
    rw [← hm, ← hcard] at hle
    exact (Finset.card_lt_card hU).not_ge hle

/-- Each subfamily supported by fewer holes is itself a candidate replacement. -/
lemma subfamily_bound (L : Set (EuclideanSpace ℝ (Fin 5)))
    (S : Finset (EuclideanSpace ℝ (Fin 5)))
    (hmin : ∀ U : Finset (EuclideanSpace ℝ (Fin 5)), U ⊂ S →
        ∀ B : Finset (EuclideanSpace ℝ (Fin 5)), IsSpherePacking 5 B →
          (∀ x ∈ B, ∀ z ∈ L, z ∉ U → 2 ≤ dist x z) → B.card ≤ U.card)
    {ι : Type} (p : ι → EuclideanSpace ℝ (Fin 5))
    (hp : ∀ i j, i ≠ j → 2 ≤ dist (p i) (p j))
    (ha : ∀ i, ∀ z ∈ L, z ∉ S → 2 ≤ dist (p i) z)
    (U : Finset (EuclideanSpace ℝ (Fin 5))) (hu : U ⊂ S)
    (I : Finset ι) (hi : ∀ i ∈ I, ∀ z ∈ S, dist (p i) z < 2 → z ∈ U) :
    I.card ≤ U.card := by
  classical
  have hinj : Function.Injective p := by
    intro i j heq
    by_contra h
    have := hp i j h
    rw [heq, dist_self] at this
    norm_num at this
  rw [← Finset.card_image_of_injective I hinj]
  apply hmin U hu
  · intro x hx y hy hxy
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hy
    exact hp i j (fun h => hxy (congrArg p h))
  · intro x hx z hz hzu
    obtain ⟨i, hiI, rfl⟩ := Finset.mem_image.mp hx
    by_cases h : z ∈ S
    · exact le_of_not_gt fun hlt => hzu (hi i hiI z h hlt)
    · exact ha i z hz h

/-- If a cut of the holes has no edge of length less than four, each
replacement center sees only one side. Counting the two sides separately
contradicts the one-ball gain. -/
lemma cross_cut {E : Type} [MetricSpace E] {ι : Type} [Fintype ι]
    (S : Finset E) (p : ι → E) (hc : Fintype.card ι = S.card + 1)
    (hs : ∀ U : Finset E, U ⊂ S →
      ∀ I : Finset ι, (∀ i ∈ I, ∀ z ∈ S, dist (p i) z < 2 → z ∈ U) →
        I.card ≤ U.card)
    (U : Finset E) (hU : U ⊂ S) (hu : U.Nonempty) :
    ∃ a ∈ U, ∃ b ∈ S, b ∉ U ∧ dist a b < 4 := by
  classical
  by_contra! h
  let I := Finset.univ.filter fun i => ∃ a ∈ U, dist (p i) a < 2
  have hi : I.card ≤ U.card := by
    apply hs U hU
    intro i hi b hb hpb
    obtain ⟨a, ha, hpa⟩ := (Finset.mem_filter.mp hi).2
    by_contra hn
    linarith [h a ha b hb hn, dist_triangle a (p i) b, dist_comm (p i) a]
  have hsub : S \ U ⊂ S := by
    obtain ⟨a, ha⟩ := hu
    exact ⟨Finset.sdiff_subset, fun e => (Finset.mem_sdiff.mp (e (hU.1 ha))).2 ha⟩
  have hj : (Finset.univ \ I).card ≤ (S \ U).card := by
    apply hs _ hsub
    intro i hi b hb hpb
    refine Finset.mem_sdiff.mpr ⟨hb, fun hbu => (Finset.mem_sdiff.mp hi).2 ?_⟩
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, b, hbu, hpb⟩
  have h₁ := Finset.card_sdiff_add_card_eq_card hU.1
  have h₂ := Finset.card_sdiff_add_card_eq_card (Finset.subset_univ I)
  rw [Finset.card_univ] at h₂
  omega

/-- Starting at zero, increasing the radius by four reaches a new hole at each
step until all have been reached. -/
lemma patch_radius {E : Type} [NormedAddCommGroup E]
    (S : Finset E) (h0 : (0 : E) ∈ S)
    (hcut : ∀ U : Finset E, U ⊂ S → U.Nonempty →
      ∃ a ∈ U, ∃ b ∈ S, b ∉ U ∧ dist a b < 4) :
    ∀ z ∈ S, ‖z‖ ≤ 4 * (S.card - 1 : ℕ) := by
  classical
  let U := fun n : ℕ => S.filter fun z => ‖z‖ ≤ 4 * (n : ℝ)
  have h : ∀ n : ℕ, U n = S ∨ n + 1 ≤ (U n).card := by
    intro n
    induction n with
    | zero =>
      right
      exact Finset.card_pos.mpr ⟨0, Finset.mem_filter.mpr ⟨h0, by simp⟩⟩
    | succ n ih =>
      have hsub : U n ⊆ U (n + 1) := by
        intro z hz
        obtain ⟨ha, hb⟩ := Finset.mem_filter.mp hz
        exact Finset.mem_filter.mpr ⟨ha, by push_cast; linarith⟩
      rcases eq_or_ne (U n) S with he | hn
      · exact Or.inl (Finset.Subset.antisymm (Finset.filter_subset _ _) (he ▸ hsub))
      have hne : (U n).Nonempty := ⟨0, Finset.mem_filter.mpr ⟨h0, by simp⟩⟩
      obtain ⟨a, ha, b, hb, hbn, hab⟩ :=
        hcut _ (Finset.ssubset_iff_subset_ne.mpr ⟨Finset.filter_subset _ _, hn⟩) hne
      have hb' : b ∈ U (n + 1) := by
        refine Finset.mem_filter.mpr ⟨hb, ?_⟩
        have hna := (Finset.mem_filter.mp ha).2
        push_cast
        rw [← dist_zero_right] at hna ⊢
        linarith [dist_triangle b a 0, dist_comm a b]
      exact Or.inr (Nat.succ_le_of_lt (lt_of_le_of_lt (ih.resolve_left hn)
        (Finset.card_lt_card ⟨hsub, fun e => hbn (e hb')⟩)))
  have he : U (S.card - 1) = S := by
    rcases h (S.card - 1) with he | hc
    · exact he
    · exact Finset.eq_of_subset_of_card_le (Finset.filter_subset _ _) (by omega)
  intro z hz
  exact (Finset.mem_filter.mp (show z ∈ U (S.card - 1) by rwa [he])).2

/-- The contact test implies complete saturation, with no density assumptions. -/
lemma saturation (h₂ : H2)
    (b : Module.Basis (Fin 5) ℝ (EuclideanSpace ℝ (Fin 5)))
    (hb : (Submodule.span ℤ (Set.range b) : Set (EuclideanSpace ℝ (Fin 5))) =
      {x | ∃ z : Fin 5 → ℤ, Even (∑ i, z i) ∧ ∀ i, x i = Real.sqrt 2 * z i})
    (hcover : ∀ x, ∃ z ∈ Submodule.span ℤ (Set.range b), dist x z < 2)
    (T F : Finset (EuclideanSpace ℝ (Fin 5)))
    (ht : ↑T ⊆ (Submodule.span ℤ (Set.range b) : Set (EuclideanSpace ℝ (Fin 5)))) (hf : IsSpherePacking 5 F)
    (he : ∀ x ∈ F, ∀ z ∈ Submodule.span ℤ (Set.range b), z ∉ T → 2 ≤ dist x z) :
    F.card ≤ T.card := by
  classical
  by_contra! hgain
  let L : Set (EuclideanSpace ℝ (Fin 5)) := Submodule.span ℤ (Set.range b)
  obtain ⟨S, hsub, h0, ⟨G, hsize, hG, hge⟩, hmin⟩ :=
    minimal_holes _ hcover T F ht hf he hgain
  let A := L \ ↑S
  have hh : ∀ x, (∀ z ∈ A, 2 ≤ dist x z) → ∃ z ∈ S, dist x z < 2 := by
    intro x hx
    obtain ⟨z, hz, hd⟩ := hcover x
    exact ⟨z, Classical.byContradiction fun hn => hd.not_ge (hx z ⟨hz, hn⟩), hd⟩
  have hbounded : ∃ R : ℝ, ∀ x, (∀ z ∈ A, 2 ≤ dist x z) → ‖x‖ ≤ R := by
    obtain ⟨R, hR⟩ := S.finite_toSet.isBounded.subset_ball 0
    refine ⟨R + 2, fun x hx => ?_⟩
    obtain ⟨z, hz, hdist⟩ := hh x hx
    have hz' := Metric.mem_ball.mp (hR hz)
    rw [← dist_zero_right]
    linarith [dist_triangle x z 0]
  have hsep : ∀ i j : ↥G, i ≠ j → 2 ≤ dist i.val j.val :=
    fun i j hij => hG _ i.property _ j.property (fun e => hij (Subtype.ext e))
  obtain ⟨p, hp, ha, hm⟩ := max_moment A hbounded (fun i : ↥G => i.val) hsep
    (fun i z hz => hge i.val i.property z hz.1 hz.2)
  have hext : ∀ i, ∀ z ∈ L, z ∉ S → 2 ≤ dist (p i) z :=
    fun i z hz hn => ha i z ⟨hz, hn⟩
  have hsmall := subfamily_bound L S hmin p hp hext
  have hr := patch_radius S h0 (cross_cut S p (by simpa using hsize) hsmall)
  have hfin : ∀ x, (Metric.ball x 3 ∩ A).Finite := fun _ =>
    (ZSpan.setFinite_inter b Metric.isBounded_ball).subset (fun _ hz => ⟨hz.1, hz.2.1⟩)
  obtain ⟨κ, B, hB⟩ := contact_basis A p hfin hp ha hm
  have halg := algebraic_centers p A (fun z hz => by
    have h : z ∈ (Submodule.span ℤ (Set.range b) : Set (EuclideanSpace ℝ (Fin 5))) := hz.1
    rwa [hb] at h) B hB
  have hnear : ∀ i, ∀ z, dist (p i) z = 2 → ∃ w ∈ S, dist z w < 4 := by
    intro i z hz
    obtain ⟨w, hw, hd⟩ := hh _ (ha i)
    exact ⟨w, hw, by linarith [dist_triangle z (p i) w, dist_comm (p i) z]⟩
  unfold H2 at h₂
  rw [← hb] at h₂
  obtain ⟨v, hv, hd, hi, hout⟩ := h₂ S hsub h0 hr (↥G) (by simpa using hsize) p hp
    (fun i => hh _ (ha i)) (fun i z hz => ha i z hz.1) hsmall halg ⟨κ, B, fun k =>
      (hB k).imp_right fun ⟨i, z, hz, hd, heq⟩ => ⟨i, z, ⟨hz, hnear i z hd⟩, hd, heq⟩⟩
  exact motion_obstruction A p hfin hp ha hm v hv hd hi
    (fun i z hz h => hout i z ⟨hz, hnear i z h⟩ h)

/-- Count a finite part of a lattice by thickening a ball by the diameter
bound for a single fundamental parallelepiped. -/
lemma lattice_count (b : Module.Basis (Fin 5) ℝ (EuclideanSpace ℝ (Fin 5)))
    (T : Finset (EuclideanSpace ℝ (Fin 5))) (R : ℝ)
    (h : ∀ x ∈ T, x ∈ Submodule.span ℤ (Set.range b) ∧ ‖x‖ < R) :
    (T.card : ℝ) * (volume (ZSpan.fundamentalDomain b)).toReal ≤
      (volume (Metric.ball (0 : EuclideanSpace ℝ (Fin 5)) (R + ∑ i, ‖b i‖))).toReal := by
  let D := fun x => (fun y => x + y) ⁻¹' ZSpan.fundamentalDomain b
  have hd : (T : Set _).PairwiseDisjoint D := by
    intro x hx y hy hxy
    refine Set.disjoint_left.mpr fun w hwx hwy => hxy ?_
    have he := ((ZSpan.vadd_mem_fundamentalDomain b ⟨x, (h x hx).1⟩ w).mp hwx).trans
      ((ZSpan.vadd_mem_fundamentalDomain b ⟨y, (h y hy).1⟩ w).mp hwy).symm
    exact congrArg Subtype.val he
  have hs : (⋃ x ∈ T, D x) ⊆ Metric.ball 0 (R + ∑ i, ‖b i‖) := by
    intro y hy
    obtain ⟨x, hx, hw⟩ := Set.mem_iUnion₂.mp hy
    have hh := ZSpan.norm_fract_le b (x + y)
    rw [ZSpan.fract_eq_self.mpr (show x + y ∈ ZSpan.fundamentalDomain b from hw)] at hh
    rw [Metric.mem_ball, dist_zero_right]
    have hn := norm_sub_le (x + y) x
    rw [add_sub_cancel_left] at hn
    linarith [(h x hx).2]
  have hm : volume (⋃ x ∈ T, D x) =
      (T.card : ENNReal) * volume (ZSpan.fundamentalDomain b) := by
    rw [measure_biUnion_finset hd (fun x _ =>
      (ZSpan.fundamentalDomain_measurableSet b).preimage (measurable_const.add measurable_id))]
    simp [D, measure_preimage_add]
  have hle := ENNReal.toReal_mono measure_ball_lt_top.ne (measure_mono (μ := volume) hs)
  simpa only [hm, ENNReal.toReal_mul, ENNReal.toReal_natCast] using hle

lemma finite_centers (C : Set (EuclideanSpace ℝ (Fin 5))) (hC : IsSpherePacking 5 C)
    (R : ℝ) : (Metric.ball 0 R ∩ C).Finite := by
  obtain ⟨T, _, ht, hc⟩ := (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin 5)) R).finite_cover_balls
    (show (0 : ℝ) < 1 by norm_num)
  have hfin : ∀ z ∈ T, (Metric.ball z 1 ∩ C).Finite := by
    intro z _
    apply Set.Subsingleton.finite
    intro x hx y hy
    by_contra hne
    have h₁ := Metric.mem_ball.mp hx.1
    have h₂ := Metric.mem_ball.mp hy.1
    linarith [hC x hx.2 y hy.2 hne, dist_triangle x z y, dist_comm z y]
  refine (ht.biUnion hfin).subset ?_
  intro x hx
  obtain ⟨z, hz, hzx⟩ := Set.mem_iUnion₂.mp (hc (Metric.ball_subset_closedBall hx.1))
  exact Set.mem_iUnion₂.mpr ⟨z, hz, hzx, hx.2⟩

lemma covered_volume (C : Set (EuclideanSpace ℝ (Fin 5))) (R : ℝ)
    (F : Finset (EuclideanSpace ℝ (Fin 5)))
    (hf : ∀ x ∈ C, ‖x‖ < R + 1 → x ∈ F) :
    (volume ((⋃ x ∈ C, Metric.ball x 1) ∩ Metric.ball 0 R)).toReal ≤
      (F.card : ℝ) * (volume (Metric.ball (0 : EuclideanSpace ℝ (Fin 5)) 1)).toReal := by
  have hs : ((⋃ x ∈ C, Metric.ball x 1) ∩ Metric.ball 0 R) ⊆ ⋃ x ∈ F, Metric.ball x 1 := by
    intro y hy
    obtain ⟨x, hx, hxy⟩ := Set.mem_iUnion₂.mp hy.1
    refine Set.mem_iUnion₂.mpr ⟨x, hf x hx ?_, hxy⟩
    rw [← dist_zero_right]
    linarith [dist_triangle x y 0, dist_comm x y, Metric.mem_ball.mp hy.2, Metric.mem_ball.mp hxy]
  have h : volume ((⋃ x ∈ C, Metric.ball x 1) ∩ Metric.ball 0 R) ≤
      (F.card : ENNReal) * volume (Metric.ball (0 : EuclideanSpace ℝ (Fin 5)) 1) := by
    refine (measure_mono hs).trans ((measure_biUnion_finset_le _ _).trans ?_)
    simp [Measure.addHaar_ball_center]
  simpa only [ENNReal.toReal_mul, ENNReal.toReal_natCast] using
    ENNReal.toReal_mono (ENNReal.mul_ne_top (by simp) measure_ball_lt_top.ne) h

/-- Only sites within R + 3 can obstruct a ball meeting the observation window. -/
lemma ball_estimate (h₂ : H2)
    (b : Module.Basis (Fin 5) ℝ (EuclideanSpace ℝ (Fin 5)))
    (hb : (Submodule.span ℤ (Set.range b) : Set (EuclideanSpace ℝ (Fin 5))) =
      {x | ∃ z : Fin 5 → ℤ, Even (∑ i, z i) ∧ ∀ i, x i = Real.sqrt 2 * z i})
    (hcover : ∀ x, ∃ z ∈ Submodule.span ℤ (Set.range b), dist x z < 2)
    (hvol : (volume (ZSpan.fundamentalDomain b)).toReal = 8 * Real.sqrt 2)
    (C : Set (EuclideanSpace ℝ (Fin 5))) (hC : IsSpherePacking 5 C) (R : ℝ) :
    (volume ((⋃ x ∈ C, Metric.ball x 1) ∩ Metric.ball 0 R)).toReal ≤
      Real.pi ^ 2 * Real.sqrt 2 / 30 *
        (volume (Metric.ball (0 : EuclideanSpace ℝ (Fin 5)) (R + 3 + ∑ i, ‖b i‖))).toReal := by
  classical
  let F := (finite_centers C hC (R + 1)).toFinset
  let T := (ZSpan.setFinite_inter b (Metric.isBounded_ball (x := 0) (r := R + 3))).toFinset
  have hF : ∀ x, x ∈ F ↔ ‖x‖ < R + 1 ∧ x ∈ C := by simp [F]
  have hT : ∀ z, z ∈ T ↔ ‖z‖ < R + 3 ∧ z ∈ Submodule.span ℤ (Set.range b) := by simp [T]
  have hcount : F.card ≤ T.card := by
    apply saturation h₂ b hb hcover T F (fun z hz => ((hT z).mp hz).2)
    · exact fun x hx y hy => hC x ((hF x).mp hx).2 y ((hF y).mp hy).2
    · intro x hx z hz hn
      by_contra! h
      apply hn
      refine (hT z).mpr ⟨?_, hz⟩
      have hnorm := ((hF x).mp hx).1
      rw [← dist_zero_right] at hnorm ⊢
      linarith [dist_triangle z x 0, dist_comm x z]
  have hl := lattice_count b T (R + 3) fun z hz => ((hT z).mp hz).symm
  rw [hvol] at hl
  have hcard : (F.card : ℝ) * (8 * Real.sqrt 2) ≤
      (volume (Metric.ball (0 : EuclideanSpace ℝ (Fin 5)) (R + 3 + ∑ i, ‖b i‖))).toReal :=
    (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hcount) (by positivity)).trans hl
  refine (covered_volume C R F (fun x hx hr => (hF x).mpr ⟨hr, hx⟩)).trans ?_
  rw [OMA.R_wp_sphere_packing_R1.vol_ball5]
  refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left hcard
    (show 0 ≤ Real.pi ^ 2 * Real.sqrt 2 / 30 by positivity))
  linear_combination -(4 / 15 * (F.card : ℝ) * Real.pi ^ 2) * Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)

lemma volume_scale (R : ℝ) (hr : 0 < R) :
    (volume (Metric.ball (0 : EuclideanSpace ℝ (Fin 5)) R)).toReal =
      R ^ 5 * (8 * Real.pi ^ 2 / 15) := by
  rw [Measure.addHaar_ball_of_pos volume 0 hr, finrank_euclideanSpace_fin,
    ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity), OMA.R_wp_sphere_packing_R1.vol_ball5]

theorem main : H1 → H2 → OMA.R_wp_sphere_packing_R1.H2 := by
  intro h₁ h₂ C hC
  obtain ⟨b, hb, hv, hc⟩ := h₁
  have hc' : ∀ x, ∃ z ∈ Submodule.span ℤ (Set.range b), dist x z < 2 := by
    change ∀ x, ∃ z ∈ (Submodule.span ℤ (Set.range b) : Set (EuclideanSpace ℝ (Fin 5))), dist x z < 2
    rw [hb]
    exact hc
  let D := Real.pi ^ 2 * Real.sqrt 2 / 30
  let a := ∑ i, ‖b i‖
  have ha : 0 ≤ a := Finset.sum_nonneg fun _ _ => norm_nonneg _
  have hlim : Tendsto (fun R : ℝ => D * ((R + 3 + a) / R) ^ 5) atTop (𝓝 D) := by
    have h : Tendsto (fun R : ℝ => (R + 3 + a) / R) atTop (𝓝 1) := by
      have hh : Tendsto (fun R : ℝ => 1 + (3 + a) / R) atTop (𝓝 (1 + 0)) :=
        tendsto_const_nhds.add (tendsto_const_nhds.div_atTop tendsto_id)
      rw [add_zero] at hh
      refine hh.congr' ?_
      filter_upwards [eventually_gt_atTop 0] with R hR
      field_simp
      ring
    simpa using (h.pow 5).const_mul D
  unfold upperDensity
  change _ ≤ D
  rw [← hlim.limsup_eq]
  refine limsup_le_limsup ?_ ?_ hlim.isBoundedUnder_le
  · filter_upwards [eventually_gt_atTop 0] with R hR
    have h := ball_estimate h₂ b hb hc' hv C hC R
    rw [volume_scale (R + 3 + a) (by linarith)] at h
    change _ / (volume (Metric.ball (0 : EuclideanSpace ℝ (Fin 5)) R)).toReal ≤
      D * ((R + 3 + a) / R) ^ 5
    rw [volume_scale R hR, div_le_iff₀ (by positivity)]
    refine h.trans (le_of_eq ?_)
    dsimp [D]
    field_simp
  · apply IsBoundedUnder.isCoboundedUnder_le
    exact isBoundedUnder_of ⟨0, fun _ => div_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg⟩

end OMA.R_wp_sphere_packing_R1_H2_R2
