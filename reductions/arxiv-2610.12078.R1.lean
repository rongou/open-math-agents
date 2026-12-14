import OMAStatements.S_arxiv_2610_12078
import Mathlib

/-!
# Reduction `arxiv-2610.12078.R1`

Proves two algebraic-geometry reductions unconditionally:
1. `NoFormsOfDegree 3 P → NoFormsOfDegree 1 P` (multiplying a linear form in `P` by `X 0 ^ 2`).
2. If `lineIdeal P x₀ q` contains a nonzero homogeneous form of degree `d ≤ 3`, then multiplication
   by that form injects `ℂ[s, t]_{m - d}` into `(lineIdeal P x₀ q)_m`, forcing
   `finrank (lineIdeal P x₀ q)_m ≥ m - 2` for all `m ≥ 3` and hence `¬ IsSecantLine 4 P x₀ q`.

This splits the question into a classical codimension-`2` smoothness-implies-Krull-dimension
criterion (`H1`) and the existence of a smooth prime threefold ideal with `(I_X)_3 = 0` admitting a
projection center `x₀` whose lines are cut by nonzero forms of degree at most `3` (`H2`).
-/

namespace OMA.R_arxiv_2610_12078_R1

open MvPolynomial OMA.S_arxiv_2610_12078

/-- Any smooth homogeneous prime ideal `P ⊆ ℂ[x_0, …, x_5]` with expected codimension `2`
(`IsSmooth 3 P`) and at least one nonzero zero has homogeneous coordinate ring of Krull dimension
`3 + 1`. -/
def H1 : Prop :=
  ∀ P : Ideal (MvPolynomial (Fin (5 + 1)) ℂ),
    P.IsPrime →
    (∀ f ∈ P, ∀ m : ℕ, homogeneousComponent m f ∈ P) →
    IsSmooth 3 P →
    (∃ v : Fin (5 + 1) → ℂ, v ≠ 0 ∧ ∀ f ∈ P, eval v f = 0) →
    ringKrullDim (MvPolynomial (Fin (5 + 1)) ℂ ⧸ P) = 3 + 1

/-- Existence of a smooth homogeneous prime ideal `P ⊆ ℂ[x_0, …, x_5]` with `(I_X)_3 = 0`,
nonempty projective zero locus, and a projection center `x₀ ≠ 0` such that every line through `x₀`
carries a nonzero homogeneous form of degree at most `3` in its line ideal. -/
def H2 : Prop :=
  ∃ P : Ideal (MvPolynomial (Fin (5 + 1)) ℂ),
    P.IsPrime ∧
    (∀ f ∈ P, ∀ m : ℕ, homogeneousComponent m f ∈ P) ∧
    NoFormsOfDegree 3 P ∧
    IsSmooth 3 P ∧
    (∃ v : Fin (5 + 1) → ℂ, v ≠ 0 ∧ ∀ f ∈ P, eval v f = 0) ∧
    ∃ x₀ : Fin (5 + 1) → ℂ, x₀ ≠ 0 ∧
      ∀ q : Fin (5 + 1) → ℂ, LinearIndependent ℂ ![x₀, q] →
        ∃ d ≤ 3, ∃ g ∈ lineIdeal P x₀ q, g ≠ 0 ∧ g.IsHomogeneous d

lemma noFormsOfDegree_one_of_three {r : ℕ} {P : Ideal (MvPolynomial (Fin (r + 1)) ℂ)}
    (h3 : NoFormsOfDegree 3 P) : NoFormsOfDegree 1 P := by
  intro f hfP hf1
  have hx2 : (X (0 : Fin (r + 1)) ^ 2 : MvPolynomial (Fin (r + 1)) ℂ).IsHomogeneous 2 := by
    simpa using (isHomogeneous_X ℂ (0 : Fin (r + 1))).pow 2
  have hmul_hom : (f * X (0 : Fin (r + 1)) ^ 2).IsHomogeneous 3 := by
    simpa using hf1.mul hx2
  have hmul_mem : f * X (0 : Fin (r + 1)) ^ 2 ∈ P := P.mul_mem_right _ hfP
  have hzero : f * X (0 : Fin (r + 1)) ^ 2 = 0 := h3 _ hmul_mem hmul_hom
  have hxne : (X (0 : Fin (r + 1)) ^ 2 : MvPolynomial (Fin (r + 1)) ℂ) ≠ 0 :=
    pow_ne_zero 2 (X_ne_zero 0)
  exact (mul_eq_zero.mp hzero).resolve_right hxne

lemma weight_one_fin2 (u : Fin 2 →₀ ℕ) : Finsupp.weight 1 u = u 0 + u 1 := by
  rw [Finsupp.weight_apply, Finsupp.sum_fintype _ _ (fun _ => by simp), Fin.sum_univ_two]
  simp

lemma monomial_fin2_mem_hom (k : ℕ) (j : Fin (k + 1)) :
    monomial (Finsupp.single (0 : Fin 2) j.1 + Finsupp.single (1 : Fin 2) (k - j.1)) (1 : ℂ) ∈
      homogeneousSubmodule (Fin 2) ℂ k := by
  change (monomial _ (1 : ℂ)).IsHomogeneous k
  intro u hu
  rw [coeff_monomial] at hu
  split_ifs at hu with heq
  · rw [← heq, weight_one_fin2]
    have hle : j.1 ≤ k := Nat.lt_succ_iff.mp j.2
    simp only [Finsupp.add_apply, Finsupp.single_eq_same,
      Finsupp.single_eq_of_ne (by decide : (1 : Fin 2) ≠ 0),
      Finsupp.single_eq_of_ne (by decide : (0 : Fin 2) ≠ 1)]
    omega
  · exact absurd rfl hu

lemma finrank_and_finite_hom_fin2 (k : ℕ) :
    FiniteDimensional ℂ (homogeneousSubmodule (Fin 2) ℂ k) ∧
      Module.finrank ℂ (homogeneousSubmodule (Fin 2) ℂ k) = k + 1 := by
  let v : Fin (k + 1) → homogeneousSubmodule (Fin 2) ℂ k :=
    fun j => ⟨monomial (Finsupp.single (0 : Fin 2) j.1 +
      Finsupp.single (1 : Fin 2) (k - j.1)) (1 : ℂ), monomial_fin2_mem_hom k j⟩
  have hli : LinearIndependent ℂ v := by
    rw [Fintype.linearIndependent_iff]
    intro c hc i
    have hval : (∑ j : Fin (k + 1), c j • (v j).1) = 0 := by
      have h := congrArg Subtype.val hc
      simpa [Submodule.coe_sum, Submodule.coe_smul_of_tower] using h
    let ui : Fin 2 →₀ ℕ := Finsupp.single (0 : Fin 2) i.1 + Finsupp.single (1 : Fin 2) (k - i.1)
    have hcoeff := congrArg (fun p : MvPolynomial (Fin 2) ℂ => coeff ui p) hval
    simp only [coeff_zero, coeff_sum, coeff_smul, smul_eq_mul] at hcoeff
    rw [Finset.sum_eq_single i] at hcoeff
    · simp only [v, ui, coeff_monomial, ↓reduceIte, mul_one] at hcoeff
      exact hcoeff
    · intro j _ hji
      have hne : Finsupp.single (0 : Fin 2) j.1 + Finsupp.single (1 : Fin 2) (k - j.1) ≠ ui := by
        intro heq
        have h0 := congrArg (fun f : Fin 2 →₀ ℕ => f 0) heq
        simp only [ui, Finsupp.add_apply, Finsupp.single_eq_same] at h0
        have h10 : (Finsupp.single (1 : Fin 2) (k - j.1)) 0 = 0 :=
          Finsupp.single_eq_of_ne (by decide : (0 : Fin 2) ≠ 1)
        have h10' : (Finsupp.single (1 : Fin 2) (k - i.1)) 0 = 0 :=
          Finsupp.single_eq_of_ne (by decide : (0 : Fin 2) ≠ 1)
        rw [h10, h10', add_zero, add_zero] at h0
        exact hji (Fin.ext h0)
      change c j * coeff ui (monomial (Finsupp.single (0 : Fin 2) j.1 +
        Finsupp.single (1 : Fin 2) (k - j.1)) (1 : ℂ)) = 0
      rw [coeff_monomial, if_neg hne, mul_zero]
    · intro hi
      exact absurd (Finset.mem_univ i) hi
  have hsp : ⊤ ≤ Submodule.span ℂ (Set.range v) := by
    intro p _
    have hp_hom : p.1.IsHomogeneous k := p.2
    have hdecomp : p.1 = ∑ u ∈ p.1.support, (coeff u p.1) • monomial u (1 : ℂ) := by
      ext u
      simp [coeff_sum, coeff_smul, coeff_monomial]
    have hsum : p = ∑ u ∈ p.1.support.attach,
        (coeff u.1 p.1) • (⟨monomial u.1 (1 : ℂ), by
          change (monomial u.1 (1 : ℂ)).IsHomogeneous k
          intro w hw
          rw [coeff_monomial] at hw
          split_ifs at hw with heq
          · rw [← heq]
            exact hp_hom (mem_support_iff.mp u.2)
          · exact absurd rfl hw⟩ : homogeneousSubmodule (Fin 2) ℂ k) := by
      apply Subtype.ext
      simp only [Submodule.coe_sum, Submodule.coe_smul_of_tower]
      rw [Finset.sum_attach p.1.support (fun u => coeff u p.1 • monomial u (1 : ℂ))]
      exact hdecomp
    rw [hsum]
    refine Submodule.sum_mem _ fun u _ => Submodule.smul_mem _ _ ?_
    have hdeg : Finsupp.weight 1 u.1 = k := hp_hom (mem_support_iff.mp u.2)
    rw [weight_one_fin2] at hdeg
    have hu0_lt : u.1 0 < k + 1 := by omega
    have hu_eq : Finsupp.single (0 : Fin 2) (u.1 0) +
        Finsupp.single (1 : Fin 2) (k - u.1 0) = u.1 := by
      ext t
      fin_cases t
      · simp
      · simp; omega
    apply Submodule.subset_span
    refine ⟨⟨u.1 0, hu0_lt⟩, ?_⟩
    apply Subtype.ext
    change monomial _ (1 : ℂ) = monomial u.1 (1 : ℂ)
    rw [hu_eq]
  let b : Module.Basis (Fin (k + 1)) ℂ (homogeneousSubmodule (Fin 2) ℂ k) :=
    Module.Basis.mk hli hsp
  refine ⟨Module.Finite.of_basis b, ?_⟩
  simpa using Module.finrank_eq_card_basis b

lemma not_isSecantLine_of_low_degree_form {r : ℕ} {P : Ideal (MvPolynomial (Fin (r + 1)) ℂ)}
    {x₀ q : Fin (r + 1) → ℂ} {d : ℕ} (hd : d ≤ 3)
    {g : MvPolynomial (Fin 2) ℂ} (hgJ : g ∈ lineIdeal P x₀ q) (hg0 : g ≠ 0)
    (hghom : g.IsHomogeneous d) : ¬ IsSecantLine 4 P x₀ q := by
  intro ⟨M, hM⟩
  set m := max M 3
  have hmM : M ≤ m := le_max_left M 3
  have hmd : d ≤ m := le_trans hd (le_max_right M 3)
  have hineq := hM m hmM
  let T : Submodule ℂ (MvPolynomial (Fin 2) ℂ) :=
    (lineIdeal P x₀ q).restrictScalars ℂ ⊓ homogeneousSubmodule (Fin 2) ℂ m
  have hineqT : Module.finrank ℂ T + 4 ≤ m + 1 := hineq
  let φ : homogeneousSubmodule (Fin 2) ℂ (m - d) →ₗ[ℂ] T :=
    { toFun := fun h => ⟨g * h.1, by
        refine ⟨(lineIdeal P x₀ q).mul_mem_right h.1 hgJ, ?_⟩
        change (g * h.1).IsHomogeneous m
        have := hghom.mul h.2
        rwa [Nat.add_sub_of_le hmd] at this⟩
      map_add' := fun a b => by apply Subtype.ext; simp [mul_add]
      map_smul' := fun c a => by apply Subtype.ext; simp }
  have hφ_inj : Function.Injective φ := by
    intro a b hab
    have hval : g * a.1 = g * b.1 := congrArg Subtype.val hab
    exact Subtype.ext (mul_left_cancel₀ hg0 hval)
  have hfd_m : FiniteDimensional ℂ (homogeneousSubmodule (Fin 2) ℂ m) :=
    (finrank_and_finite_hom_fin2 m).1
  have hfd_T : FiniteDimensional ℂ T := by
    let incl : T →ₗ[ℂ] homogeneousSubmodule (Fin 2) ℂ m :=
      { toFun := fun x => ⟨x.1, x.2.2⟩
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl }
    have hinj : Function.Injective incl := fun a b h =>
      Subtype.ext (congrArg (fun z : homogeneousSubmodule (Fin 2) ℂ m => z.1) h)
    exact FiniteDimensional.of_injective incl hinj
  have hle : Module.finrank ℂ (homogeneousSubmodule (Fin 2) ℂ (m - d)) ≤ Module.finrank ℂ T :=
    LinearMap.finrank_le_finrank_of_injective hφ_inj
  rw [(finrank_and_finite_hom_fin2 (m - d)).2] at hle
  omega

theorem main : H1 → H2 → type_of% @OMA.S_arxiv_2610_12078.main := by
  intro h1 h2
  rcases h2 with ⟨P, hPrime, hHom, hNo3, hSmooth, hv, x₀, hx₀, hCut⟩
  refine ⟨P, ⟨hPrime, hHom, h1 P hPrime hHom hSmooth hv⟩,
    noFormsOfDegree_one_of_three hNo3, hSmooth, ?_, hNo3⟩
  intro hAll
  rcases hAll x₀ hx₀ with ⟨q, hli, hsec⟩
  rcases hCut q hli with ⟨d, hd, g, hgJ, hg0, hghom⟩
  exact not_isSecantLine_of_low_degree_form hd hgJ hg0 hghom hsec

end OMA.R_arxiv_2610_12078_R1
