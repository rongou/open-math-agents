import OMAStatements.S_mo_496157
import Mathlib

-- Disproof. Modulo 3 the form cubic a b is additive: cubic a b (v + w) - cubic a b v - cubic a b w
-- is divisible by 3 (lemma cubic_add), and this survives any linear change of variables T.
-- So if the norm form were cubic a b composed with T, the integer-valued map N on the ring of
-- integers would be additive mod 3, multiplicative, and N 1 = 1.  In the cyclic cubic field
-- E = Q[x]/(x^3 + x^2 - 2x - 1) the root t satisfies t^3 + t^2 = t + t + 1, which would force
-- n^3 + n^2 = 2n + 1 (mod 3) for n = N t, impossible for every integer n (lemma no_sol).
-- E is Galois because the cubic splits over E with roots t, t^2 - 2, -t^2 - t + 1.
-- A basis of the ring of integers starting with 1 is obtained from the Smith normal form of
-- the submodule spanned by 1 (lemma exists_basis); the field is moved to an arbitrary
-- universe through ULift (lemma aux).

namespace Mo496157

open Polynomial NumberField Module
open OMA.S_mo_496157

universe u

lemma cubic_add (a b : ℤ) (v w : Fin 3 → ℤ) :
    ∃ q : ℤ, cubic a b (v + w) = cubic a b v + cubic a b w + 3 * q := by
  refine ⟨-(v 0) * (w 0) * (v 0 + w 0)
    + (a ^ 2 - a * b + b ^ 2) * (((v 1 + w 1) ^ 2 - (v 1 + w 1) * (v 2 + w 2) + (v 2 + w 2) ^ 2)
        * (v 0 + w 0) - (v 1 ^ 2 - v 1 * v 2 + v 2 ^ 2) * v 0
        - (w 1 ^ 2 - w 1 * w 2 + w 2 ^ 2) * w 0)
    + (a ^ 2 - a * b + b ^ 2) * (2 * a - b) * (v 1 * w 1 * (v 1 + w 1) + v 2 * w 2 * (v 2 + w 2))
    + (a ^ 2 - a * b + b ^ 2) * ((-(a + b) * (v 1 + w 1) ^ 2 * (v 2 + w 2)
        + (2 * b - a) * (v 1 + w 1) * (v 2 + w 2) ^ 2)
        - (-(a + b) * v 1 ^ 2 * v 2 + (2 * b - a) * v 1 * v 2 ^ 2)
        - (-(a + b) * w 1 ^ 2 * w 2 + (2 * b - a) * w 1 * w 2 ^ 2)), ?_⟩
  simp only [cubic, Pi.add_apply]
  ring

lemma no_sol (n k : ℤ) (h : n ^ 3 + n ^ 2 = n + n + 1 + 3 * k) : False := by
  have h2 := congrArg (Int.cast : ℤ → ZMod 3) h
  push_cast at h2
  have h30 : (3 : ZMod 3) = 0 := by decide
  rw [h30, zero_mul, add_zero] at h2
  have key : ∀ m : ZMod 3, m ^ 3 + m ^ 2 ≠ m + m + 1 := by decide
  exact key _ h2

lemma key {K : Type u} [Field K] [NumberField K] (basis : Basis (Fin 3) ℤ (𝓞 K)) (a b : ℤ)
    (T : (Fin 3 → ℤ) ≃ₗ[ℤ] (Fin 3 → ℤ))
    (h : ∀ x, normForm basis x = (cubic a b (T x) : ℚ)) (θ : 𝓞 K)
    (hθ : θ ^ 3 + θ ^ 2 = θ + θ + 1) : False := by
  have hN : ∀ α : 𝓞 K, Algebra.norm ℚ (α : K) = ((cubic a b (T (basis.equivFun α)) : ℤ) : ℚ) := by
    intro α
    have := h (basis.equivFun α)
    simp only [normForm, LinearEquiv.symm_apply_apply] at this
    exact this
  generalize hL : (fun α : 𝓞 K => cubic a b (T (basis.equivFun α))) = L at hN
  have hN' : ∀ α : 𝓞 K, Algebra.norm ℚ (algebraMap (𝓞 K) K α) = ((L α : ℤ) : ℚ) := by
    intro α; rw [← hL]; exact hN α
  have hadd : ∀ α β : 𝓞 K, ∃ q : ℤ, L (α + β) = L α + L β + 3 * q := by
    intro α β
    rw [← hL]
    simp only [map_add]
    exact cubic_add _ _ _ _
  have h1 : L 1 = 1 := by
    have := hN' 1
    rw [map_one, map_one] at this
    exact_mod_cast this.symm
  have hmul : ∀ α β : 𝓞 K, L (α * β) = L α * L β := by
    intro α β
    have := hN' (α * β)
    rw [map_mul, map_mul, hN', hN'] at this
    exact_mod_cast this.symm
  obtain ⟨q1, e1⟩ := hadd (θ ^ 3) (θ ^ 2)
  obtain ⟨q2, e2⟩ := hadd (θ + θ) 1
  obtain ⟨q3, e3⟩ := hadd θ θ
  have p2 : L (θ ^ 2) = L θ ^ 2 := by rw [pow_two, hmul, pow_two]
  have p3 : L (θ ^ 3) = L θ ^ 3 := by rw [pow_succ, hmul, p2]; ring
  rw [hθ, e2, e3, h1, p2, p3] at e1
  exact no_sol (L θ) (q3 + q2 - q1) (by linarith)

lemma exists_basis (K : Type u) [Field K] [NumberField K] (h3 : finrank ℚ K = 3) :
    ∃ b : Basis (Fin 3) ℤ (𝓞 K), b 0 = 1 := by
  have hr : finrank ℤ (𝓞 K) = 3 := by rw [RingOfIntegers.rank, h3]
  let b₀ : Basis (Fin 3) ℤ (𝓞 K) := Module.finBasisOfFinrankEq ℤ (𝓞 K) hr
  obtain ⟨n, snf⟩ := (Submodule.span ℤ {(1 : 𝓞 K)}).smithNormalForm b₀
  have h1mem : (1 : 𝓞 K) ∈ Submodule.span ℤ {(1 : 𝓞 K)} := Submodule.mem_span_singleton_self 1
  have hn : n ≠ 0 := by
    rintro rfl
    have hs : Subsingleton (Submodule.span ℤ {(1 : 𝓞 K)}) := snf.bN.repr.toEquiv.subsingleton
    have : (⟨1, h1mem⟩ : Submodule.span ℤ {(1 : 𝓞 K)}) = 0 := Subsingleton.elim _ _
    have h10 : (1 : 𝓞 K) = 0 := congrArg Subtype.val this
    exact one_ne_zero h10
  let i : Fin n := ⟨0, Nat.pos_of_ne_zero hn⟩
  obtain ⟨k, hk⟩ := Submodule.mem_span_singleton.mp (snf.bN i).2
  have hsnf := snf.snf i
  have hne : (snf.bN i : 𝓞 K) ≠ 0 := by
    intro h0
    exact snf.bN.ne_zero i (Subtype.ext h0)
  have hk0 : k ≠ 0 := by
    rintro rfl
    rw [zero_smul] at hk
    exact hne hk.symm
  -- coordinates of 1
  have hc : ∀ j, j ≠ snf.f i → snf.bM.repr 1 j = 0 := by
    intro j hj
    have e : k • (1 : 𝓞 K) = snf.a i • snf.bM (snf.f i) := hk.trans hsnf
    have e2 := congrArg (fun x => snf.bM.repr x j) e
    simp only [map_smul, Finsupp.smul_apply, Basis.repr_self, smul_eq_mul] at e2
    rw [Finsupp.single_eq_of_ne hj, mul_zero] at e2
    exact (mul_eq_zero.mp e2).resolve_left hk0
  have h1 : (1 : 𝓞 K) = snf.bM.repr 1 (snf.f i) • snf.bM (snf.f i) := by
    conv_lhs => rw [← snf.bM.sum_repr 1]
    rw [Finset.sum_eq_single (snf.f i)]
    · intro j _ hj
      rw [hc j hj, zero_smul]
    · intro hni
      exact absurd (Finset.mem_univ _) hni
  set c := snf.bM.repr 1 (snf.f i) with hcdef
  have hcu : IsUnit c := by
    have e := congrArg (Algebra.norm ℤ) h1
    rw [map_one, Algebra.smul_def, map_mul, Algebra.norm_algebraMap, hr] at e
    exact isUnit_of_dvd_one ⟨c ^ 2 * Algebra.norm ℤ (snf.bM (snf.f i)), by rw [e]; ring⟩
  refine ⟨(snf.bM.isUnitSMul (w := fun _ => c) (fun _ => hcu)).reindex (Equiv.swap (snf.f i) 0), ?_⟩
  rw [Basis.reindex_apply, Equiv.symm_swap, Equiv.swap_apply_right, Basis.isUnitSMul_apply]
  exact h1.symm

noncomputable def f (R : Type*) [Ring R] : R[X] := X ^ 3 + X ^ 2 - C 2 * X - 1

lemma f_degree (R : Type*) [Ring R] [Nontrivial R] : (f R).natDegree = 3 := by
  apply natDegree_eq_of_le_of_coeff_ne_zero
  · unfold f
    compute_degree
  · simp [f, coeff_X_pow, coeff_one]

lemma f_monic (R : Type*) [Ring R] [Nontrivial R] : (f R).Monic := by
  rw [Monic, leadingCoeff, f_degree]
  simp [f, coeff_X_pow, coeff_one]

lemma f_irreducible : Irreducible (f ℚ) := by
  apply irreducible_of_degree_le_three_of_not_isRoot
  · simp [f_degree]
  intro r hr
  have hr' : aeval r (f ℤ) = 0 := by
    simpa [f, aeval_def, IsRoot] using hr
  obtain ⟨z, hz, hd⟩ := exists_integer_of_is_root_of_monic (f_monic ℤ) hr'
  have hd' : z ∣ (1 : ℤ) := by simpa [f, coeff_X_pow, coeff_C_mul_X] using hd
  have hz' : z = 1 ∨ z = -1 := Int.isUnit_iff.mp (isUnit_of_dvd_one hd')
  rcases hz' with rfl | rfl <;> norm_num [f, IsRoot, hz] at hr

instance factIrr : Fact (Irreducible (f ℚ)) := ⟨f_irreducible⟩

abbrev E := AdjoinRoot (f ℚ)

instance nfE : NumberField E where
  to_charZero := inferInstance
  to_finiteDimensional := (AdjoinRoot.powerBasis' (f_monic ℚ)).finite

noncomputable def α : E := AdjoinRoot.root (f ℚ)

lemma α_eq : α ^ 3 + α ^ 2 = α + α + 1 := by
  have h : aeval α (f ℚ) = 0 :=
    (AdjoinRoot.aeval_eq _).trans AdjoinRoot.mk_self
  have h' : α ^ 3 + α ^ 2 - 2 * α - 1 = 0 := by simpa [f] using h
  linear_combination h'

noncomputable def αO : 𝓞 E :=
  ⟨α, ⟨f ℤ, f_monic ℤ, by
    simp [f]
    linear_combination α_eq⟩⟩

lemma αO_eq : αO ^ 3 + αO ^ 2 = αO + αO + 1 := by
  apply RingOfIntegers.ext
  exact α_eq

lemma finrank_E : finrank ℚ E = 3 := by
  rw [(AdjoinRoot.powerBasis' (f_monic ℚ)).finrank, AdjoinRoot.powerBasis'_dim, f_degree]

lemma f_map : (f ℚ).map (algebraMap ℚ E)
    = (X - C α) * (X - C (α ^ 2 - 2)) * (X - C (-α ^ 2 - α + 1)) := by
  have e1 : α + (α ^ 2 - 2) + (-α ^ 2 - α + 1) = -1 := by ring
  have e2 : α * (α ^ 2 - 2) + α * (-α ^ 2 - α + 1) + (α ^ 2 - 2) * (-α ^ 2 - α + 1) = -2 := by
    linear_combination (-α) * α_eq
  have e3 : α * (α ^ 2 - 2) * (-α ^ 2 - α + 1) = 1 := by
    linear_combination (1 - α ^ 2) * α_eq
  have expand : ∀ a b c : E, (X - C a) * (X - C b) * (X - C c)
      = X ^ 3 - C (a + b + c) * X ^ 2 + C (a * b + a * c + b * c) * X - C (a * b * c) := by
    intro a b c
    simp only [C_add, C_mul]
    ring
  rw [expand, e1, e2, e3]
  simp [f]
  ring

instance splitE : (f ℚ).IsSplittingField ℚ E where
  splits' := by
    rw [f_map]
    exact ((Splits.X_sub_C _).mul (Splits.X_sub_C _)).mul (Splits.X_sub_C _)
  adjoin_rootSet' := by
    have hmem : AdjoinRoot.root (f ℚ) ∈ (f ℚ).rootSet E := by
      rw [mem_rootSet]
      exact ⟨f_irreducible.ne_zero, (AdjoinRoot.aeval_eq _).trans AdjoinRoot.mk_self⟩
    have hle : Algebra.adjoin ℚ ({AdjoinRoot.root (f ℚ)} : Set E)
        ≤ Algebra.adjoin ℚ ((f ℚ).rootSet E) :=
      Algebra.adjoin_mono (Set.singleton_subset_iff.mpr hmem)
    have htop : Algebra.adjoin ℚ ({AdjoinRoot.root (f ℚ)} : Set E) = ⊤ :=
      AdjoinRoot.adjoinRoot_eq_top
    rw [htop] at hle
    exact eq_top_iff.mpr hle

instance galE : IsGalois ℚ E :=
  IsGalois.of_separable_splitting_field (p := f ℚ) f_irreducible.separable

lemma aux (K₀ : Type) [Field K₀] [NumberField K₀] [IsGalois ℚ K₀] (h3 : finrank ℚ K₀ = 3)
    (θ₀ : 𝓞 K₀) (hθ₀ : θ₀ ^ 3 + θ₀ ^ 2 = θ₀ + θ₀ + 1) (K : Type u) [Field K] (e : K₀ ≃+* K)
    (h : ∀ [NumberField K] [IsGalois ℚ K], finrank ℚ K = 3 →
      ∀ basis : Basis (Fin 3) ℤ (𝓞 K), basis 0 = 1 →
        ∃ a b : ℤ, ∃ T : (Fin 3 → ℤ) ≃ₗ[ℤ] (Fin 3 → ℤ),
          ∀ x, normForm basis x = (cubic a b (T x) : ℚ)) : False := by
  have : CharZero K := charZero_of_injective_ringHom (f := e.toRingHom) e.injective
  have : NumberField K :=
    { to_charZero := inferInstance
      to_finiteDimensional := by
        let e' : K₀ ≃ₗ[ℚ] K := e.toRatAlgEquiv.toLinearEquiv
        exact Module.Finite.of_surjective e'.toLinearMap e'.surjective }
  have : IsGalois ℚ K := IsGalois.of_algEquiv e.toRatAlgEquiv
  have h3' : finrank ℚ K = 3 := by
    rw [← h3]
    exact (e.toRatAlgEquiv.toLinearEquiv.finrank_eq).symm
  obtain ⟨basis, hb⟩ := exists_basis K h3'
  obtain ⟨a, b, T, hT⟩ := h h3' basis hb
  refine key basis a b T hT (RingOfIntegers.mapRingEquiv e θ₀) ?_
  rw [← map_pow, ← map_pow, ← map_add, ← map_add, hθ₀, map_add, map_one]

end Mo496157

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_496157.main) := by
  intro h
  exact Mo496157.aux Mo496157.E Mo496157.finrank_E Mo496157.αO Mo496157.αO_eq
    (ULift Mo496157.E) ULift.ringEquiv.symm (@h (ULift Mo496157.E) _)
