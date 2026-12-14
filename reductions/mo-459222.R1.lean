import OMAStatements.S_mo_459222
import Mathlib

-- Credit: @bigdegenenergy.
namespace OMA.R_mo_459222_R1

open scoped BigOperators ComplexOrder
open OMA.S_mo_459222 (PositiveDefinite HasCyclicRepresentation)

/-- Finite lists and finitely supported coefficient functions test the same quadratic form. -/
def H1 : Prop :=
  ∀ (X : Type) (K : X → X → ℂ),
    (∀ (n : ℕ) (x : Fin n → X) (c : Fin n → ℂ),
      0 ≤ ∑ i, ∑ j, star (c i) * K (x i) (x j) * c j) ↔
    (∀ b : X →₀ ℂ, 0 ≤ b.sum fun i bi => b.sum fun j bj => star bi * K i j * bj)

/-- A positive semidefinite scalar kernel has a total Hilbert-space Gram family. -/
def H2 : Prop :=
  ∀ (X : Type) (K : Matrix X X ℂ), K.PosSemidef →
    ∃ (V : Type) (N : NormedAddCommGroup V),
      letI := N
      ∃ (I : InnerProductSpace ℂ V),
        letI := I
        ∃ (_ : CompleteSpace V) (u : X → V),
          Dense (Submodule.span ℂ (Set.range u) : Set V) ∧
          ∀ i j, inner ℂ (u i) (u j) = K i j

/-- A Gram-preserving permutation of a total family extends uniquely to a unitary. -/
def H3 : Prop :=
  ∀ (X V : Type) [NormedAddCommGroup V] [InnerProductSpace ℂ V] [CompleteSpace V]
    (u : X → V) (e : X ≃ X),
    Dense (Submodule.span ℂ (Set.range u) : Set V) →
    (∀ i j, inner ℂ (u (e i)) (u (e j)) = inner ℂ (u i) (u j)) →
    ∃! U : V ≃ₗᵢ[ℂ] V, ∀ i, U (u i) = u (e i)

section

theorem finite_support_tests : H1 := by
  classical
  intro X K
  constructor
  · intro h b
    let e := (Fintype.equivFin ↥b.support).symm
    have q := h _ (fun i => (e i : X)) (fun i => b (e i))
    have eqsum :
        (∑ i, ∑ j, star (b (e i)) * K (e i) (e j) * b (e j)) =
          b.sum (fun i bi => b.sum fun j bj => star bi * K i j * bj) := by
      calc
        _ = ∑ i : ↥b.support, ∑ j : ↥b.support, star (b i) * K i j * b j := by
          refine Fintype.sum_equiv e _ _ fun i => ?_
          exact Fintype.sum_equiv e _ _ fun j => rfl
        _ = _ := by
          simp only [Finsupp.sum, ← Finset.attach_eq_univ]
          have hj (i : X) := Finset.sum_attach b.support (fun j => star (b i) * K i j * b j)
          simp_rw [hj]
          exact Finset.sum_attach b.support (fun i => ∑ j ∈ b.support, star (b i) * K i j * b j)
    rwa [eqsum] at q
  · intro h n x c
    let a : Fin n →₀ ℂ := Finsupp.equivFunOnFinite.symm c
    have q := h (a.mapDomain x)
    have hi (i : X) (z : ℂ) :
        (a.mapDomain x).sum (fun j v => star z * K i j * v) =
          ∑ j, star z * K i (x j) * c j := by
      rw [Finsupp.sum_mapDomain_index]
      · simp [Finsupp.sum_fintype, a]
      · intro j; simp
      · intro j v w; ring
    simp only [hi] at q
    rw [Finsupp.sum_mapDomain_index] at q
    · simpa [Finsupp.sum_fintype, a] using q
    · intro i; simp
    · intro i z w
      simp [add_mul, Finset.sum_add_distrib]

private lemma nonneg_complex (z : ℂ) : 0 ≤ z ↔ z.im = 0 ∧ 0 ≤ z.re := by
  rw [RCLike.nonneg_iff]
  exact and_comm

private lemma hermitian_of_real_tests {X : Type} (K : Matrix X X ℂ)
    (h : ∀ (n : ℕ) (x : Fin n → X) (c : Fin n → ℂ),
      0 ≤ ∑ i, ∑ j, star (c i) * K (x i) (x j) * c j) : K.IsHermitian := by
  have diag (i : X) : (K i i).im = 0 := by
    simpa [Fin.sum_univ_one] using (nonneg_complex _).1 (h 1 ![i] ![1]) |>.1
  apply Matrix.IsHermitian.ext_iff.mpr
  intro i j
  have ha := (nonneg_complex _).1 (h 2 ![i,j] ![1,1]) |>.1
  have hb := (nonneg_complex _).1 (h 2 ![i,j] ![1,Complex.I]) |>.1
  simp [Fin.sum_univ_two, Complex.add_im, diag] at ha
  simp [Fin.sum_univ_two, Complex.add_im, Complex.mul_im, Complex.mul_re, diag] at hb
  apply Complex.ext
  · simp only [Complex.star_def, Complex.conj_re]
    linarith
  · simp only [Complex.star_def, Complex.conj_im]
    linarith

private lemma inner_finset_sums {X V : Type} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
    (s t : Finset X) (u : X → V) (a b : X → ℂ) :
    inner ℂ (∑ i ∈ s, a i • u i) (∑ j ∈ t, b j • u j) =
      ∑ i ∈ s, ∑ j ∈ t, star (a i) * inner ℂ (u i) (u j) * b j := by
  simp only [sum_inner, inner_sum, inner_smul_left, inner_smul_right, Finset.mul_sum]
  rw [Finset.sum_comm (s := t) (t := s)]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  change b j * (star (a i) * inner ℂ (u i) (u j)) = _
  ring

theorem realize_gram_kernel : H2 := by
  classical
  intro X K hK
  let B (a b : X →₀ ℂ) := a.sum fun i ai => b.sum fun j bj => star ai * K i j * bj
  let core : PreInnerProductSpace.Core ℂ (X →₀ ℂ) := {
    inner := B
    conj_inner_symm := by
      intro a b
      change star (B b a) = B a b
      simp only [B, star_finsuppSum, Pi.star_apply, star_mul, star_star,
        Matrix.IsHermitian.ext_iff.mp hK.1]
      rw [Finsupp.sum_comm]
      apply Finsupp.sum_congr
      intro i _
      apply Finsupp.sum_congr
      intro j _
      ring
    re_inner_nonneg := fun a => (nonneg_complex (B a a)).1 (hK.2 a) |>.2
    add_left := by
      intro a b c
      simp only [B]
      rw [Finsupp.sum_add_index'] <;> simp [star_add, add_mul, Finsupp.sum_add]
    smul_left := by
      intro a b r
      change B (r • a) b = star r * B a b
      simp [B, Finsupp.sum_smul_index, Finsupp.mul_sum, mul_left_comm, mul_assoc] }
  let : PreInnerProductSpace.Core ℂ (X →₀ ℂ) := core
  let : SeminormedAddCommGroup (X →₀ ℂ) := InnerProductSpace.Core.toSeminormedAddCommGroup (𝕜 := ℂ)
  let : InnerProductSpace ℂ (X →₀ ℂ) := InnerProductSpace.ofCore core
  let V := UniformSpace.Completion (X →₀ ℂ)
  let u (i : X) : V := (Finsupp.single i (1 : ℂ) : X →₀ ℂ)
  refine ⟨V, inferInstance, inferInstance, inferInstance, u, ?_, ?_⟩
  · let J : (X →₀ ℂ) →ₗ[ℂ] V := UniformSpace.Completion.toComplL.toLinearMap
    have he : Finsupp.linearCombination ℂ u = J := by
      apply Finsupp.lhom_ext
      intro i c
      rw [Finsupp.linearCombination_single]
      change c • (↑(Finsupp.single i (1 : ℂ) : X →₀ ℂ) : V) = ↑(Finsupp.single i c : X →₀ ℂ)
      rw [← UniformSpace.Completion.coe_smul]
      simp [Finsupp.smul_single]
    rw [← Finsupp.range_linearCombination, he]
    exact UniformSpace.Completion.denseRange_coe
  · intro i j
    rw [show u i = ((Finsupp.single i 1 : X →₀ ℂ) : V) from rfl,
      show u j = ((Finsupp.single j 1 : X →₀ ℂ) : V) from rfl,
      UniformSpace.Completion.inner_coe]
    change B (Finsupp.single i 1) (Finsupp.single j 1) = K i j
    simp [B, Finsupp.sum_single_index]

theorem extend_gram_permutation : H3 := by
  classical
  intro X V _ _ _ u e hd hgram
  let f := Finsupp.linearCombination ℂ u
  let p : (X →₀ ℂ) ≃ₗ[ℂ] (X →₀ ℂ) := Finsupp.domLCongr e
  have hdf : DenseRange f := by
    change Dense (LinearMap.range f : Set V)
    simpa [f, Finsupp.range_linearCombination] using hd
  have hfp : f.comp p.toLinearMap = Finsupp.linearCombination ℂ (u ∘ e) := by
    apply Finsupp.lhom_ext
    intro i c
    simp [f, p, Finsupp.linearCombination_single]
  have hn (b : X →₀ ℂ) : ‖f (p b)‖ = ‖f b‖ := by
    have hb : f (p b) = Finsupp.linearCombination ℂ (u ∘ e) b := LinearMap.congr_fun hfp b
    have h : inner ℂ (f (p b)) (f (p b)) = inner ℂ (f b) (f b) := by
      rw [hb]
      dsimp only [f]
      simp only [Finsupp.linearCombination_apply, Finsupp.sum, inner_finset_sums,
        Function.comp_apply, hgram]
    have hs := congrArg (RCLike.re (K := ℂ)) h
    rw [inner_self_eq_norm_sq, inner_self_eq_norm_sq] at hs
    nlinarith [norm_nonneg (f (p b)), norm_nonneg (f b)]
  let U := p.extendOfIsometry f f hdf hdf hn
  have hU (i : X) : U (u i) = u (e i) := by
    have h := p.extendOfIsometry_eq f f hdf hdf hn (Finsupp.single i 1)
    simpa [U, f, p, Finsupp.domLCongr_single, Finsupp.linearCombination_single] using h
  refine ⟨U, hU, ?_⟩
  intro W hW
  have h : W.toContinuousLinearEquiv.toContinuousLinearMap =
      U.toContinuousLinearEquiv.toContinuousLinearMap := by
    apply ContinuousLinearMap.ext_on hd
    rintro _ ⟨i, rfl⟩
    exact (hW i).trans (hU i).symm
  ext x
  exact DFunLike.congr_fun h x

private lemma functional_quad {G : Type} [Group G] (φ : G → ℂ)
    (ω : MonoidAlgebra ℂ G →ₗ[ℂ] ℂ)
    (hω : ∀ g, ω (MonoidAlgebra.single g 1) = φ g) (b : G →₀ ℂ) :
    ω ((∑ g ∈ b.support, MonoidAlgebra.single g⁻¹ (star (b g))) *
        (∑ g ∈ b.support, MonoidAlgebra.single g (b g))) =
      b.sum fun i bi => b.sum fun j bj => star bi * φ (i⁻¹ * j) * bj := by
  have hl (g : G) (z : ℂ) : ω (MonoidAlgebra.single g z) = z * φ g := by
    rw [show MonoidAlgebra.single g z = z • MonoidAlgebra.single g (1 : ℂ) by
      simp [MonoidAlgebra.smul_single], map_smul, hω]
    rfl
  simp only [Finset.sum_mul, Finset.mul_sum, map_sum, MonoidAlgebra.single_mul_single,
    hl, Finsupp.sum]
  conv_lhs => rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  ring

private lemma functional_ext {G : Type} [Group G] (f g : MonoidAlgebra ℂ G →ₗ[ℂ] ℂ)
    (h : ∀ i, f (MonoidAlgebra.single i 1) = g (MonoidAlgebra.single i 1)) : f = g := by
  apply LinearMap.toAddMonoidHom_injective
  apply MonoidAlgebra.addMonoidHom_ext
  intro i z
  change f (MonoidAlgebra.single i z) = g (MonoidAlgebra.single i z)
  rw [show MonoidAlgebra.single i z = z • MonoidAlgebra.single i (1 : ℂ) by
    simp [MonoidAlgebra.smul_single], map_smul, map_smul, h]

private lemma coefficient_positive {G : Type} [Group G] {φ : G → ℂ}
    (h : HasCyclicRepresentation φ) : PositiveDefinite φ := by
  obtain ⟨V, N, I, _, ρ, v, hone, hmul, _, _, hφ⟩ := h
  have gram (g k : G) : φ (g⁻¹ * k) = inner ℂ (ρ g v) (ρ k v) := by
    rw [hφ, ← (ρ g).inner_map_map, hmul]
    simp only [LinearIsometryEquiv.trans_apply]
    rw [← LinearIsometryEquiv.trans_apply, ← hmul]
    simp [hone]
  intro n x c
  let w := ∑ i, c i • ρ (x i) v
  have hw : inner ℂ w w = ∑ i, ∑ j, star (c i) * c j * φ ((x i)⁻¹ * x j) := by
    dsimp only [w]
    rw [inner_finset_sums]
    simp only [gram]
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    ring
  dsimp only
  rw [← hw]
  exact ⟨inner_self_im (𝕜 := ℂ) w, inner_self_nonneg (𝕜 := ℂ)⟩

set_option maxHeartbeats 800000 in
theorem main : H1 → H2 → H3 → type_of% @OMA.S_mo_459222.main := by
  classical
  intro h₁ h₂ h₃ G _ φ hnorm
  let K : Matrix G G ℂ := Matrix.of fun g k => φ (g⁻¹ * k)
  have tests : PositiveDefinite φ ↔
      ∀ n (x : Fin n → G) (c : Fin n → ℂ),
        0 ≤ ∑ i, ∑ j, star (c i) * K (x i) (x j) * c j := by
    unfold PositiveDefinite
    simp only [nonneg_complex, K, Matrix.of_apply]
    simp only [mul_right_comm (star (_ : ℂ))]
  have supportTests := tests.trans (h₁ G K)
  constructor
  · constructor
    · intro hp
      let ω : MonoidAlgebra ℂ G →ₗ[ℂ] ℂ :=
        (Finsupp.linearCombination ℂ φ).comp
          (MonoidAlgebra.coeffLinearEquiv ℂ).toLinearMap
      have hω (g : G) : ω (MonoidAlgebra.single g 1) = φ g := by
        change Finsupp.linearCombination ℂ φ (Finsupp.single g 1) = φ g
        simp [Finsupp.linearCombination_single]
      refine ⟨ω, ⟨?_, ?_, hω⟩, ?_⟩
      · rwa [MonoidAlgebra.one_def, hω]
      · intro b
        dsimp only
        rw [functional_quad φ ω hω]
        exact (nonneg_complex _).1 (supportTests.mp hp b)
      · intro ξ hξ
        exact functional_ext ξ ω (fun i => (hξ.2.2 i).trans (hω i).symm)
    · rintro ⟨ω, ⟨_, hpos, hω⟩, _⟩
      apply supportTests.mpr
      intro b
      have hb := hpos b
      dsimp only at hb
      rw [functional_quad φ ω hω] at hb
      exact (nonneg_complex _).2 hb
  · refine ⟨?_, coefficient_positive⟩
    intro hp
    have hK : K.PosSemidef := ⟨hermitian_of_real_tests K (tests.mp hp), supportTests.mp hp⟩
    obtain ⟨V, N, I, C, u, hd, hu⟩ := h₂ G K hK
    let e (g : G) : G ≃ G := Equiv.mulLeft g
    have hgram (g i j : G) : inner ℂ (u (e g i)) (u (e g j)) = inner ℂ (u i) (u j) := by
      rw [hu, hu]
      simp [K, e, mul_assoc]
    have he (g : G) := h₃ G V u (e g) hd (hgram g)
    let ρ (g : G) := (he g).exists.choose
    have hr (g i : G) : ρ g (u i) = u (g * i) := (he g).exists.choose_spec i
    refine ⟨V, N, I, C, ρ, u 1, ?_, ?_, ?_, ?_, ?_⟩
    · exact (he 1).unique (hr 1) (by intro i; simp [e])
    · intro g k
      apply (he (g * k)).unique (hr (g * k))
      intro i
      simp [LinearIsometryEquiv.trans_apply, hr, e]
    · have hh := congrArg Complex.re (hu 1 1)
      change RCLike.re (inner ℂ (u 1) (u 1)) = (K 1 1).re at hh
      rw [inner_self_eq_norm_sq] at hh
      have hk : (K 1 1).re = 1 := by simp [K, hnorm]
      rw [hk] at hh
      nlinarith [norm_nonneg (u 1)]
    · simpa only [hr, mul_one] using hd
    · intro g
      rw [hr, mul_one, hu]
      simp [K]

end

end OMA.R_mo_459222_R1
