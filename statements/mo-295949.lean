import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.Complex.Norm

/-!
# Scaling the parameter of symplectic reduction (MathOverflow 295949)

Given a group $G$ acting on a topological space $M$ with a $G$-invariant moment map
$\mu : M \to E$, the Marsden–Weinstein quotient at a coadjoint-fixed level $\xi \in E$ is
the orbit space $M_\xi = \mu^{-1}(\xi) / G$. This formalization answers MathOverflow 295949
in three parts:

1. **Conic / positively homogeneous sufficient condition**: If $M$ admits a continuous
   $G$-equivariant $\mathbb{R}_{>0}$-scaling action for which $\mu$ is positively homogeneous
   of degree $d > 0$, then for every $\xi \in E$ and every $\lambda > 0$, the reduced spaces
   $M_\xi$ and $M_{\lambda \xi}$ are homeomorphic.
2. **Weighted $U(1)$-action on $\mathbb{C}^m \times \mathbb{C}^r$**: For the OP's example
   $z \cdot (u, v) = (z^{-1} u, (z^{k_j} v_j)_j)$ with moment map
   $\mu(u, v) = \sum_{i=1}^m \|u_i\|^2 - \sum_{j=1}^r k_j \|v_j\|^2$, positive scaling leaves
   $M_\xi$ invariant for all $\xi \in \mathbb{R}$, and for every $\xi > 0$, $M_\xi$ is
   homeomorphic to the vector bundle total space
   $(S^{2m-1} \times \mathbb{C}^r) / U(1) \cong \bigoplus_{j=1}^r \mathcal{O}_{\mathbb{CP}^{m-1}}(k_j)$,
   independently of $\xi > 0$.
3. **General failure (shifted moment map)**: Even for a free $U(1)$-action on
   $\mathbb{C}^2 \setminus \{0\}$, adding a constant to the moment map breaks scaling
   invariance: there exist $\xi \in \mathbb{R}$ and $\lambda > 0$ such that $M_\xi$ is
   nonempty whereas $M_{\lambda \xi}$ is empty, so $M_\xi$ and $M_{\lambda \xi}$ are not
   homeomorphic (nor even in bijection).
-/

namespace OMA.S_mo_295949

noncomputable section

/-- Orbit equivalence relation on the level set `μ⁻¹({ξ})` under a `G`-action. -/
def orbitSetoid (G : Type*) [Group G] {M E : Type*} [MulAction G M]
    (μ : M → E) (ξ : E) : Setoid {p : M // μ p = ξ} where
  r p q := ∃ g : G, g • p.1 = q.1
  iseqv :=
    { refl := fun p => ⟨1, one_smul G p.1⟩
      symm := fun {p q} ⟨g, hg⟩ => ⟨g⁻¹, by rw [← hg, inv_smul_smul]⟩
      trans := fun {p q r} ⟨g, hg⟩ ⟨h, hh⟩ => ⟨h * g, by rw [mul_smul, hg, hh]⟩ }

/-- The topological Marsden–Weinstein quotient `μ⁻¹({ξ}) / G` equipped with the quotient
topology inherited from the subspace topology on `{p : M // μ p = ξ}`. -/
abbrev SymplecticReduction (G : Type*) [Group G] {M E : Type*} [MulAction G M]
    (μ : M → E) (ξ : E) : Type _ :=
  Quotient (orbitSetoid G μ ξ)

/-- A Hamiltonian `G`-space equipped with a continuous `G`-equivariant `ℝ_{>0}`-scaling
action with respect to which the moment map `μ` is positively homogeneous of degree `deg > 0`. -/
structure ConicHamiltonianSpace (G M E : Type*) [Group G] [TopologicalSpace M]
    [MulAction G M] [AddCommGroup E] [Module ℝ E] where
  /-- The moment map `μ : M → E`. -/
  μ : M → E
  /-- `G`-invariance of the moment map. -/
  μ_inv : ∀ (g : G) (p : M), μ (g • p) = μ p
  /-- Positive real scaling action `ℝ_{>0} × M → M`. -/
  scale : {s : ℝ // 0 < s} → M → M
  /-- Each scaling map is continuous. -/
  scale_continuous : ∀ s, Continuous (scale s)
  /-- Scaling by `1` is the identity. -/
  scale_one : ∀ p, scale ⟨1, zero_lt_one⟩ p = p
  /-- Multiplicativity of scaling. -/
  scale_mul : ∀ s t p, scale ⟨s.1 * t.1, mul_pos s.2 t.2⟩ p = scale s (scale t p)
  /-- Scaling commutes with the `G`-action. -/
  scale_equivariant : ∀ s (g : G) p, scale s (g • p) = g • scale s p
  /-- Positive homogeneity degree of the moment map. -/
  deg : ℝ
  /-- The homogeneity degree is strictly positive. -/
  deg_pos : 0 < deg
  /-- Positive homogeneity: `μ (scale s p) = s ^ deg • μ p`. -/
  μ_homog : ∀ s p, μ (scale s p) = (s.1 ^ deg) • μ p

/-- The circle group `U(1) = {z : ℂ // ‖z‖ = 1}`. -/
abbrev UnitCircle : Type := {z : ℂ // ‖z‖ = 1}

instance : Group UnitCircle where
  mul z w := ⟨z.1 * w.1, by rw [norm_mul, z.2, w.2, mul_one]⟩
  one := ⟨1, norm_one⟩
  inv z := ⟨z.1⁻¹, by rw [norm_inv, z.2, inv_one]⟩
  mul_assoc a b c := Subtype.ext (mul_assoc a.1 b.1 c.1)
  one_mul a := Subtype.ext (one_mul a.1)
  mul_one a := Subtype.ext (mul_one a.1)
  inv_mul_cancel a := Subtype.ext (inv_mul_cancel₀ (by
    intro h
    have h0 := a.2
    rw [h, norm_zero] at h0
    exact zero_ne_one h0))

/-- Ambient space `ℂ^m × ℂ^r` tagged with the weight vector `k : Fin r → ℕ`. -/
def WeightedSpace (m r : ℕ) (_k : Fin r → ℕ) : Type :=
  (Fin m → ℂ) × (Fin r → ℂ)

instance (m r : ℕ) (k : Fin r → ℕ) : TopologicalSpace (WeightedSpace m r k) :=
  inferInstanceAs (TopologicalSpace ((Fin m → ℂ) × (Fin r → ℂ)))

instance (m r : ℕ) (k : Fin r → ℕ) : MulAction UnitCircle (WeightedSpace m r k) where
  smul z p := (fun i => z.1⁻¹ * p.1 i, fun j => z.1 ^ (k j) * p.2 j)
  one_smul p := by
    change (fun i => (1 : ℂ)⁻¹ * p.1 i, fun j => (1 : ℂ) ^ (k j) * p.2 j) = p
    ext i <;> simp
  mul_smul z w p := by
    change (fun i => (z.1 * w.1)⁻¹ * p.1 i, fun j => (z.1 * w.1) ^ (k j) * p.2 j) =
      (fun i => z.1⁻¹ * (w.1⁻¹ * p.1 i), fun j => z.1 ^ (k j) * (w.1 ^ (k j) * p.2 j))
    ext i
    · simp [mul_inv_rev, mul_comm, mul_assoc]
    · simp [mul_pow, mul_assoc]

/-- Moment map for the weighted `U(1)`-action on `ℂ^m × ℂ^r`:
`μ(u, v) = ∑ i, ‖u i‖² - ∑ j, k_j * ‖v j‖²`. -/
def weightedMomentMap (m r : ℕ) (k : Fin r → ℕ) (p : WeightedSpace m r k) : ℝ :=
  (∑ i : Fin m, ‖p.1 i‖ ^ 2) - (∑ j : Fin r, (k j : ℝ) * ‖p.2 j‖ ^ 2)

/-- The unit sphere product `S^{2m-1} × ℂ^r ⊆ ℂ^m × ℂ^r` carrying the same weighted
`U(1)`-action. -/
abbrev WeightedSphereBundle (m r : ℕ) (k : Fin r → ℕ) : Type :=
  {p : WeightedSpace m r k // ∑ i : Fin m, ‖p.1 i‖ ^ 2 = 1}

/-- Orbit equivalence relation on `S^{2m-1} × ℂ^r` whose quotient is the vector bundle
`O_{ℂP^{m-1}}(k₁) ⊕ ⋯ ⊕ O_{ℂP^{m-1}}(k_r)`. -/
def weightedBundleSetoid (m r : ℕ) (k : Fin r → ℕ) :
    Setoid (WeightedSphereBundle m r k) where
  r p q := ∃ z : UnitCircle, z • p.1 = q.1
  iseqv :=
    { refl := fun p => ⟨1, one_smul UnitCircle p.1⟩
      symm := fun {p q} ⟨z, hz⟩ => ⟨z⁻¹, by rw [← hz, inv_smul_smul]⟩
      trans := fun {p q s} ⟨z, hz⟩ ⟨w, hw⟩ => ⟨w * z, by rw [mul_smul, hz, hw]⟩ }

/-- The total space of `O_{ℂP^{m-1}}(k₁) ⊕ ⋯ ⊕ O_{ℂP^{m-1}}(k_r)` as the quotient
`(S^{2m-1} × ℂ^r) / U(1)`. -/
abbrev WeightedBundleQuotient (m r : ℕ) (k : Fin r → ℕ) : Type :=
  Quotient (weightedBundleSetoid m r k)

/-- Punctured complex plane `ℂ² \ {0}` for the free-action shifted-moment-map counterexample. -/
abbrev PuncturedC2 : Type := {p : ℂ × ℂ // p ≠ 0}

instance : MulAction UnitCircle PuncturedC2 where
  smul z p :=
    ⟨(z.1 * p.1.1, z.1 * p.1.2), by
      intro h
      apply p.2
      have hz : z.1 ≠ 0 := by
        intro h0
        have hn := z.2
        rw [h0, norm_zero] at hn
        exact zero_ne_one hn
      have h1 : z.1 * p.1.1 = 0 := congrArg Prod.fst h
      have h2 : z.1 * p.1.2 = 0 := congrArg Prod.snd h
      exact Prod.ext ((mul_eq_zero.mp h1).resolve_left hz)
        ((mul_eq_zero.mp h2).resolve_left hz)⟩
  one_smul p := by
    apply Subtype.ext
    exact Prod.ext (one_mul p.1.1) (one_mul p.1.2)
  mul_smul z w p := by
    apply Subtype.ext
    exact Prod.ext (mul_assoc z.1 w.1 p.1.1) (mul_assoc z.1 w.1 p.1.2)

/-- Shifted moment map `μ(x₁, x₂) = ‖x₁‖² + ‖x₂‖² - 2` for the free diagonal `U(1)`-action
on `ℂ² \ {0}`. -/
def shiftedMomentMap (p : PuncturedC2) : ℝ :=
  ‖p.1.1‖ ^ 2 + ‖p.1.2‖ ^ 2 - 2

/-- Main theorem for MathOverflow 295949:
1. For any conic Hamiltonian `G`-space with positively homogeneous moment map of degree `d > 0`,
   scaling the level `ξ ↦ λ • ξ` (`λ > 0`) preserves the homeomorphism type of the
   Marsden–Weinstein reduction `μ⁻¹({ξ}) / G`.
2. For the weighted `U(1)`-action on `ℂ^m × ℂ^r` with weights `(-1, …, -1, k₁, …, k_r)`,
   positive scaling preserves `M_ξ` for all `ξ ∈ ℝ`, and for every `ξ > 0`, `M_ξ` is
   homeomorphic to `(S^{2m-1} × ℂ^r) / U(1)`.
3. In general, even for a free `U(1)`-action on `ℂ² \ {0}` with a `U(1)`-invariant shifted
   moment map, positive scaling does not preserve the topological type (or even nonemptiness)
   of the symplectic reduction. -/
theorem main :
    (∀ {G M E : Type*} [Group G] [TopologicalSpace M] [MulAction G M]
        [AddCommGroup E] [Module ℝ E]
        (H : ConicHamiltonianSpace G M E) (ξ : E) {lam : ℝ}, 0 < lam →
        Nonempty (SymplecticReduction G H.μ ξ ≃ₜ SymplecticReduction G H.μ (lam • ξ))) ∧
    (∀ (m r : ℕ) (k : Fin r → ℕ),
        (∀ (ξ : ℝ) {lam : ℝ}, 0 < lam →
          Nonempty (SymplecticReduction UnitCircle (weightedMomentMap m r k) ξ ≃ₜ
            SymplecticReduction UnitCircle (weightedMomentMap m r k) (lam * ξ))) ∧
        (∀ {ξ : ℝ}, 0 < ξ →
          Nonempty (SymplecticReduction UnitCircle (weightedMomentMap m r k) ξ ≃ₜ
            WeightedBundleQuotient m r k))) ∧
    ((∀ (z : UnitCircle) (p : PuncturedC2), z • p = p → z = 1) ∧
      (∀ (z : UnitCircle) (p : PuncturedC2),
        shiftedMomentMap (z • p) = shiftedMomentMap p) ∧
      (∃ (ξ lam : ℝ), 0 < lam ∧
        Nonempty (SymplecticReduction UnitCircle shiftedMomentMap ξ) ∧
        IsEmpty (SymplecticReduction UnitCircle shiftedMomentMap (lam * ξ)) ∧
        IsEmpty (SymplecticReduction UnitCircle shiftedMomentMap ξ ≃ₜ
          SymplecticReduction UnitCircle shiftedMomentMap (lam * ξ)))) := by
  sorry

end

end OMA.S_mo_295949
