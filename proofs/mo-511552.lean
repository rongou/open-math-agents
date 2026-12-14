import OMAStatements.S_mo_511552
import Mathlib

-- Problem: mo-511552
-- Upstream: https://mathoverflow.net/questions/511552
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



namespace OMA.Aux_mo_511552

open scoped NumberField BigOperators
open UniqueFactorizationMonoid

private theorem count_submultiset {A : Type*} (s : Multiset A) :
    Nat.card {t : Multiset A // t ≤ s} ≤ 2 ^ s.card := by
  classical
  let f : {t : Multiset A // t ≤ s} → ↥s.powerset.toFinset :=
    fun t => ⟨t.1, Multiset.mem_toFinset.mpr (Multiset.mem_powerset.mpr t.2)⟩
  have h := Nat.card_le_card_of_injective f (fun x y h => Subtype.ext (congrArg (fun z : ↥s.powerset.toFinset => z.1) h))
  have h' : Nat.card ↥s.powerset.toFinset ≤ 2 ^ s.card := by
    rw [Nat.card_eq_fintype_card, Fintype.card_coe, ← Multiset.card_powerset]
    exact s.powerset.toFinset_card_le
  exact h.trans h' 

private theorem product_factors {K : Type*} [Field K] [NumberField K]
    (I : Ideal (𝓞 K)) (hI : I ≠ 0) :
    (normalizedFactors I).prod = I := by
  rw [prod_normalizedFactors_eq hI, normalize_eq]

private theorem factor_norm_ge {K : Type*} [Field K] [NumberField K]
    (I : Ideal (𝓞 K)) (p : Ideal (𝓞 K)) (hp : p ∈ normalizedFactors I) :
    2 ≤ p.absNorm := by
  have hi := irreducible_of_normalized_factor p hp
  have h0 : p.absNorm ≠ 0 := fun h => hi.ne_zero (Ideal.absNorm_eq_zero_iff.mp h)
  have h1 : p.absNorm ≠ 1 := fun h => hi.not_isUnit (Ideal.isUnit_iff.mpr (Ideal.absNorm_eq_one_iff.mp h))
  omega

private theorem count_ideals {K : Type*} [Field K] [NumberField K] (m : ℕ) (hm : 0 < m) :
    ∃ D : ℕ, ∀ (I : Ideal (𝓞 K)) (t : ℕ), I ≠ 0 → I.absNorm ≤ 2 ^ t →
      Nat.card {J : Ideal (𝓞 K) // J ∣ I} ≤ (t+1)^D * 2^(t/m) := by
  classical
  let P := {J : Ideal (𝓞 K) // J.absNorm ≤ 2^m}
  let : Fintype P := (Ideal.finite_setOfPred_absNorm_le (S := 𝓞 K) (2^m)).fintype
  refine ⟨Fintype.card P, ?_⟩
  intro I t hI hNt
  let F := normalizedFactors I
  let L := F.filter (fun J => 2^m < Ideal.absNorm J)
  have hprod : (F.map Ideal.absNorm).prod = I.absNorm := by
    rw [← map_multiset_prod, product_factors I hI]
  have hF : F.card ≤ t := by
    apply (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp
    calc
      2 ^ F.card ≤ (F.map Ideal.absNorm).prod := by
        rw [← Multiset.card_map Ideal.absNorm]
        apply Multiset.pow_card_le_prod
        intro n hn
        obtain ⟨p, hp, rfl⟩ := Multiset.mem_map.mp hn
        exact factor_norm_ge I p hp
      _ = I.absNorm := hprod
      _ ≤ 2 ^ t := hNt
  have hL : L.card ≤ t / m := by
    apply (Nat.le_div_iff_mul_le hm).mpr
    apply (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp
    rw [Nat.mul_comm L.card m, pow_mul]
    calc
      (2^m)^L.card ≤ (L.map Ideal.absNorm).prod := by
        rw [← Multiset.card_map Ideal.absNorm]
        apply Multiset.pow_card_le_prod
        intro n hn
        obtain ⟨p, hp, rfl⟩ := Multiset.mem_map.mp hn
        exact (Multiset.mem_filter.mp hp).2.le
      _ ≤ (F.map Ideal.absNorm).prod := by
        have hL' : L ≤ F := Multiset.filter_le _ _
        obtain ⟨T, hT⟩ := le_iff_exists_add.mp hL'
        rw [hT, Multiset.map_add, Multiset.prod_add]
        apply Nat.le_mul_of_pos_right
        apply Nat.pos_of_ne_zero
        apply Multiset.prod_ne_zero
        intro hz
        obtain ⟨p, hp, hp0⟩ := Multiset.mem_map.mp hz
        have hpF : p ∈ F := by rw [hT]; exact Multiset.mem_add.mpr (Or.inr hp)
        have := factor_norm_ge I p hpF
        omega
      _ = I.absNorm := hprod
      _ ≤ 2^t := hNt
  have hd (J : {J : Ideal (𝓞 K) // J ∣ I}) : J.1 ≠ 0 := by
    rintro h
    exact hI (zero_dvd_iff.mp (h ▸ J.2))
  have hle (J : {J : Ideal (𝓞 K) // J ∣ I}) :
      normalizedFactors J.1 ≤ F :=
    (dvd_iff_normalizedFactors_le_normalizedFactors (hd J) hI).mp J.2
  let f : {J : Ideal (𝓞 K) // J ∣ I} →
      (P → Fin (t+1)) × {U : Multiset (Ideal (𝓞 K)) // U ≤ L} :=
    fun J => (fun p => ⟨(normalizedFactors J.1).count p.1, by
      have h := (Multiset.count_le_card p.1 _).trans ((Multiset.card_le_card (hle J)).trans hF)
      omega⟩,
      ⟨(normalizedFactors J.1).filter (fun J => 2^m < Ideal.absNorm J),
        Multiset.filter_le_filter _ (hle J)⟩)
  let : Finite {U : Multiset (Ideal (𝓞 K)) // U ≤ L} := by
    refine Finite.of_injective (fun U => (⟨U.1, Multiset.mem_toFinset.mpr (Multiset.mem_powerset.mpr U.2)⟩ :
      ↥L.powerset.toFinset)) ?_
    intro a b h
    exact Subtype.ext (congrArg (fun z : ↥L.powerset.toFinset => z.1) h)
  have hinj : Function.Injective f := by
    intro J J' h
    apply Subtype.ext
    rw [← product_factors J.1 (hd J), ← product_factors J'.1 (hd J')]
    congr 1
    apply Multiset.ext.mpr
    intro p
    by_cases hp : p.absNorm ≤ 2^m
    · exact congrArg Fin.val (congrFun (congrArg Prod.fst h) (⟨p, hp⟩ : P))
    · have hh := congrArg (fun x => x.1.count p) (congrArg Prod.snd h)
      simpa only [f, Multiset.count_filter, not_le.mp hp, if_true] using hh
  calc
    _ ≤ Nat.card ((P → Fin (t+1)) × {U : Multiset (Ideal (𝓞 K)) // U ≤ L}) :=
      Nat.card_le_card_of_injective f hinj
    _ = (t+1)^Fintype.card P * Nat.card {U : Multiset (Ideal (𝓞 K)) // U ≤ L} := by
      simp [Nat.card_prod]
    _ ≤ (t+1)^Fintype.card P * 2^(t/m) :=
      Nat.mul_le_mul_left _ ((count_submultiset L).trans (Nat.pow_le_pow_right (by decide) hL))

end OMA.Aux_mo_511552

namespace OMA.Aux_mo_511552

open scoped NumberField BigOperators
open NumberField

private def BoundedInteger (K : Type*) [Field K] (B : ℝ) :=
  {x : 𝓞 K // ∀ φ : K →+* ℂ, ‖φ (x : K)‖ ≤ B}

private theorem boundedInteger_finite (K : Type*) [Field K] [NumberField K] (B : ℝ) :
    Finite (BoundedInteger K B) := by
  let : Finite {x : K // IsIntegral ℤ x ∧ ∀ φ : K →+* ℂ, ‖φ x‖ ≤ B} :=
    (Embeddings.finite_of_norm_le K ℂ B).to_subtype
  refine Finite.of_injective (fun x : BoundedInteger K B =>
    (⟨(x.1 : K), RingOfIntegers.isIntegral_coe x.1, x.2⟩ :
      {x : K // IsIntegral ℤ x ∧ ∀ φ : K →+* ℂ, ‖φ x‖ ≤ B})) ?_
  intro x y h
  exact Subtype.ext (RingOfIntegers.coe_injective (congrArg (fun z : {x : K // IsIntegral ℤ x ∧ ∀ φ : K →+* ℂ, ‖φ x‖ ≤ B} => z.1) h))

private theorem prod_embedding_norm {K : Type*} [Field K] [NumberField K] (x : 𝓞 K) :
    (∏ φ : K →+* ℂ, ‖φ (x : K)‖) = (Ideal.absNorm (Ideal.span {x}) : ℝ) := by
  classical
  have h := congrArg (fun z : ℂ => ‖z‖) (Algebra.norm_eq_prod_embeddings ℚ ℂ (x : K))
  rw [norm_prod, ← Fintype.prod_equiv (RingHom.equivRatAlgHom K ℂ) (fun φ => ‖φ (x : K)‖)
    (fun φ => ‖φ (x : K)‖) (fun _ => rfl)] at h
  rw [← h, Ideal.absNorm_span_singleton, ← Algebra.coe_norm_int]
  simp [Complex.norm_intCast]

private theorem embedding_log_bounds {K : Type*} [Field K] [NumberField K]
    (x : 𝓞 K) (hx : x ≠ 0) (t : ℕ)
    (hb : ∀ φ : K →+* ℂ, ‖φ (x : K)‖ ≤ (2 : ℝ)^t) (φ : K →+* ℂ) :
    -(Fintype.card (K →+* ℂ) : ℝ)*t ≤ Real.logb 2 ‖φ (x : K)‖ ∧
      Real.logb 2 ‖φ (x : K)‖ ≤ t := by
  classical
  have hx' : (x : K) ≠ 0 := by exact_mod_cast hx
  have hp (φ : K →+* ℂ) : 0 < ‖φ (x : K)‖ :=
    norm_pos_iff.mpr ((map_ne_zero φ).mpr hx')
  have hu (φ : K →+* ℂ) : Real.logb 2 ‖φ (x : K)‖ ≤ t := by
    apply (Real.logb_le_iff_le_rpow (by norm_num) (hp φ)).mpr
    rw [Real.rpow_natCast]
    exact hb φ
  have hN : 1 ≤ Ideal.absNorm (Ideal.span {x}) := by
    have hne : Ideal.span {x} ≠ (⊥ : Ideal (𝓞 K)) := Ideal.span_singleton_eq_bot.not.mpr hx
    have := Ideal.absNorm_eq_zero_iff.not.mpr hne
    omega
  have hsum : 0 ≤ ∑ φ : K →+* ℂ, Real.logb 2 ‖φ (x : K)‖ := by
    rw [← Real.logb_prod _ _ (fun φ _ => (hp φ).ne'), prod_embedding_norm]
    exact Real.logb_nonneg (by norm_num) (by exact_mod_cast hN)
  have heq := Finset.sum_erase_add Finset.univ (fun ψ : K →+* ℂ => Real.logb 2 ‖ψ (x : K)‖)
    (Finset.mem_univ φ)
  have hle : ∑ ψ ∈ Finset.univ.erase φ, Real.logb 2 ‖ψ (x : K)‖ ≤
      (Fintype.card (K →+* ℂ) : ℝ)*t := by
    calc
      _ ≤ ∑ _ψ ∈ Finset.univ.erase φ, (t : ℝ) := Finset.sum_le_sum (fun ψ _ => hu ψ)
      _ ≤ _ := by
        rw [Finset.sum_const, nsmul_eq_mul]
        gcongr
        exact_mod_cast (Finset.card_le_card (Finset.erase_subset φ Finset.univ))
  exact ⟨by linarith, hu φ⟩

private theorem card_code {A B : Type*} [Finite A] [Finite B] (f : A → B) (C : ℕ)
    (hf : ∀ b : B, Nat.card {a : A // f a = b} ≤ C) : Nat.card A ≤ Nat.card B * C := by
  classical
  let : Fintype B := Fintype.ofFinite B
  calc
    Nat.card A = Nat.card (Σ b : B, {a : A // f a = b}) :=
      Nat.card_congr (Equiv.sigmaFiberEquiv f).symm
    _ = ∑ b : B, Nat.card {a : A // f a = b} := Nat.card_sigma
    _ ≤ ∑ _b : B, C := Finset.sum_le_sum (fun b _ => hf b)
    _ = Nat.card B * C := by simp [Nat.card_eq_fintype_card]

private def BoundedDivisor {K : Type*} [Field K] (a : 𝓞 K) (t : ℕ) :=
  {x : 𝓞 K // x ∣ a ∧ ∀ φ : K →+* ℂ, ‖φ (x : K)‖ ≤ (2 : ℝ)^t}

private theorem boundedDivisor_finite {K : Type*} [Field K] [NumberField K]
    (a : 𝓞 K) (t : ℕ) : Finite (BoundedDivisor a t) := by
  let : Finite (BoundedInteger K ((2:ℝ)^t)) := boundedInteger_finite _ _
  refine Finite.of_injective (β := BoundedInteger K ((2:ℝ)^t)) (fun x : BoundedDivisor a t => (⟨x.1, x.2.2⟩ :
    BoundedInteger K ((2:ℝ)^t))) ?_
  intro x y h
  exact Subtype.ext (congrArg (fun z : BoundedInteger K ((2:ℝ)^t) => z.1) h)

private theorem divisor_count {K : Type*} [Field K] [NumberField K]
    (m : ℕ) (hm : 0 < m) :
    ∃ C D : ℕ, 0 < C ∧ ∀ (a : 𝓞 K) (t : ℕ), a ≠ 0 →
      (∀ φ : K →+* ℂ, ‖φ (a : K)‖ ≤ (2 : ℝ)^(2*t)) →
      Nat.card (BoundedDivisor a t) ≤
        C * (2*(Fintype.card (K →+* ℂ)+1)*t+1)^D *
        2^((2*Fintype.card (K →+* ℂ)*t)/m) := by
  classical
  let C := Nat.card (BoundedInteger K 2)
  let : Finite (BoundedInteger K 2) := boundedInteger_finite _ _
  have hC : 0 < C := by
    let : Nonempty (BoundedInteger K 2) := ⟨⟨1, by simp⟩⟩
    exact Nat.card_pos
  let d := Fintype.card (K →+* ℂ)
  obtain ⟨D, hD⟩ := count_ideals (K := K) m hm
  refine ⟨C, D+d, hC, ?_⟩
  intro a t ha haB
  let I : Ideal (𝓞 K) := Ideal.span {a}
  have hI : I ≠ 0 := Ideal.span_singleton_eq_bot.not.mpr ha
  have hNorm : I.absNorm ≤ 2^(2*d*t) := by
    apply Nat.cast_le (α := ℝ).mp
    change (Ideal.absNorm (Ideal.span {a}) : ℝ) ≤ _
    rw [← prod_embedding_norm, Nat.cast_pow, Nat.cast_ofNat]
    calc
      _ ≤ ∏ _φ : K →+* ℂ, (2 : ℝ)^(2*t) :=
        Finset.prod_le_prod (fun _ _ => norm_nonneg _) (fun φ _ => haB φ)
      _ = _ := by simp [d, ← pow_mul]; ring_nf
  let P := {J : Ideal (𝓞 K) // J ∣ I}
  let : Finite P := by
    let U := {J : Ideal (𝓞 K) // J.absNorm ≤ I.absNorm}
    let : Finite U := (Ideal.finite_setOfPred_absNorm_le I.absNorm).to_subtype
    refine Finite.of_injective (β := U) (fun J : P => ⟨J.1, Nat.le_of_dvd
      (Nat.pos_of_ne_zero (Ideal.absNorm_eq_zero_iff.not.mpr hI))
      (map_dvd Ideal.absNorm J.2)⟩) ?_
    intro J J' h
    exact Subtype.ext (congrArg (fun x : U => x.1) h)
  let Q := ↥(Finset.Icc (-(d : ℤ)*t) (t : ℤ))
  let code : BoundedDivisor a t → P × ((K →+* ℂ) → Q) := fun x =>
    (⟨Ideal.span {x.1}, Ideal.dvd_iff_le.mpr ((Ideal.span_singleton_le_iff_mem _).mpr
      (Ideal.mem_span_singleton.mpr x.2.1))⟩,
    fun φ => ⟨⌊Real.logb 2 ‖φ (x.1 : K)‖⌋, by
      have hx : x.1 ≠ 0 := fun h => ha (zero_dvd_iff.mp (h ▸ x.2.1))
      obtain ⟨hl, hu⟩ := embedding_log_bounds x.1 hx t x.2.2 φ
      apply Finset.mem_Icc.mpr
      constructor
      · apply Int.le_floor.mpr
        push_cast
        exact hl
      · exact Int.floor_le_floor hu |>.trans_eq (by simp)⟩)
  let : Finite (BoundedDivisor a t) := boundedDivisor_finite _ _
  have hFiber (b : P × ((K →+* ℂ) → Q)) :
      Nat.card {x : BoundedDivisor a t // code x = b} ≤ C := by
    let T := {x : BoundedDivisor a t // code x = b}
    by_cases hT : Nonempty T
    · let y := Classical.choice hT
      have hassoc (x : T) : Associated y.1.1 x.1.1 := by
        apply Ideal.span_singleton_eq_span_singleton.mp
        exact congrArg (fun z : P × ((K →+* ℂ) → Q) => z.1.1) (y.2.trans x.2.symm)
      choose u hu using hassoc
      let f : T → BoundedInteger K 2 := fun x => ⟨(u x : 𝓞 K), by
        intro φ
        have hlog := congrArg (fun z : P × ((K →+* ℂ) → Q) => (z.2 φ).1)
          (x.2.trans y.2.symm)
        change ⌊Real.logb 2 ‖φ (x.1.1 : K)‖⌋ = ⌊Real.logb 2 ‖φ (y.1.1 : K)‖⌋ at hlog
        have hy0 : y.1.1 ≠ 0 := fun h => ha (zero_dvd_iff.mp (h ▸ y.1.2.1))
        have hy0' : (y.1.1 : K) ≠ 0 := by exact_mod_cast hy0
        have hφy : 0 < ‖φ (y.1.1 : K)‖ := norm_pos_iff.mpr ((map_ne_zero φ).mpr hy0')
        have hφu : 0 < ‖φ ((u x : 𝓞 K) : K)‖ := by
          apply norm_pos_iff.mpr
          exact (map_ne_zero φ).mpr (by exact_mod_cast Units.ne_zero (u x))
        have heq : φ (y.1.1 : K) * φ ((u x : 𝓞 K) : K) = φ (x.1.1 : K) := by
          rw [← map_mul]
          exact congrArg (fun z : 𝓞 K => φ (z : K)) (hu x)
        have hlogu : Real.logb 2 ‖φ ((u x : 𝓞 K) : K)‖ < 1 := by
          have hlt := Int.lt_floor_add_one (Real.logb 2 ‖φ (x.1.1 : K)‖)
          rw [hlog, ← heq, norm_mul, Real.logb_mul hφy.ne' hφu.ne'] at hlt
          have hle := Int.floor_le (Real.logb 2 ‖φ (y.1.1 : K)‖)
          linarith
        have := (Real.logb_le_iff_le_rpow (by norm_num) hφu).mp hlogu.le
        simpa using this⟩
      apply Nat.card_le_card_of_injective f
      intro x z h
      have hu_eq : (u x : 𝓞 K) = (u z : 𝓞 K) :=
        congrArg (fun b : BoundedInteger K 2 => b.1) h
      apply Subtype.ext
      apply Subtype.ext
      rw [← hu x, ← hu z, hu_eq]
    · rw [Nat.card_eq_zero.mpr (Or.inl (not_nonempty_iff.mp hT))]
      exact Nat.zero_le _
  have hP := hD I (2*d*t) hI hNorm
  have hQ : Nat.card Q ≤ 2*(d+1)*t+1 := by
    rw [Nat.card_eq_fintype_card, Fintype.card_coe, Int.card_Icc]
    have h0 : 0 ≤ (t : ℤ) + 1 - (-(d : ℤ)*t) := by
      have h : 0 ≤ (d : ℤ) * t := by positivity
      linarith
    apply Int.ofNat_le.mp
    rw [Int.toNat_of_nonneg h0]
    push_cast
    nlinarith
  have hPi : Nat.card ((K →+* ℂ) → Q) ≤ (2*(d+1)*t+1)^d := by
    rw [Nat.card_pi]
    simp only [Finset.prod_const, Finset.card_univ]
    exact Nat.pow_le_pow_left hQ _
  calc
    _ ≤ Nat.card (P × ((K →+* ℂ) → Q)) * C := card_code code C hFiber
    _ = Nat.card P * Nat.card ((K →+* ℂ) → Q) * C := by rw [Nat.card_prod]
    _ ≤ ((2*d*t+1)^D * 2^(2*d*t/m)) * ((2*(d+1)*t+1)^d) * C := by
      gcongr
    _ ≤ ((2*(d+1)*t+1)^D * 2^(2*d*t/m)) * ((2*(d+1)*t+1)^d) * C := by
      gcongr
      omega
    _ = _ := by rw [pow_add]; ring

end OMA.Aux_mo_511552

namespace OMA.Aux_mo_511552

open scoped NumberField BigOperators
open MvPolynomial

private theorem finite_evaluations {σ : Type} [Finite σ] (z : σ → ℂ) (d : ℕ) :
    ∃ s : Finset (σ → AlgebraicClosure ℚ),
      (∀ y ∈ s, ∀ p : MvPolynomial σ ℚ, aeval z p = 0 → aeval y p = 0) ∧
      (∀ p : MvPolynomial σ ℚ, p.totalDegree ≤ d →
        (∀ y ∈ s, aeval y p = 0) → aeval z p = 0) := by
  classical
  let I : Ideal (MvPolynomial σ ℚ) := RingHom.ker (aeval z)
  let : I.IsPrime := RingHom.ker_isPrime (aeval z)
  let V := restrictTotalDegree σ ℚ d
  let P := {y : σ → AlgebraicClosure ℚ // y ∈ zeroLocus (AlgebraicClosure ℚ) I}
  let W (y : P) : Submodule ℚ V := LinearMap.ker
    ((aeval y.1).toLinearMap.comp V.subtype)
  let F (s : Finset P) : Submodule ℚ V := ⨅ y ∈ s, W y
  obtain ⟨U, hU, hmin⟩ := IsArtinian.set_has_minimal (Set.range F) (Set.range_nonempty F)
  obtain ⟨s, rfl⟩ := hU
  have hle (y : P) : F s ≤ W y := by
    have hi : F (insert y s) ≤ F s := by
      apply le_iInf
      intro x
      apply le_iInf
      intro hx
      exact (iInf_le _ x).trans (iInf_le _ (Finset.mem_insert_of_mem hx))
    have heq : F (insert y s) = F s :=
      eq_of_le_of_not_lt hi (hmin _ ⟨insert y s, rfl⟩)
    rw [← heq]
    exact (iInf_le _ y).trans (iInf_le _ (Finset.mem_insert_self y s))
  refine ⟨s.image Subtype.val, ?_, ?_⟩
  · intro y hy p hp
    obtain ⟨y', _, rfl⟩ := Finset.mem_image.mp hy
    exact y'.2 p (RingHom.mem_ker.mpr hp)
  · intro p hp hs
    let q : V := ⟨p, (mem_restrictTotalDegree σ d p).mpr hp⟩
    have hq : q ∈ F s := by
      change q ∈ ⨅ y ∈ s, W y
      simp only [Submodule.mem_iInf]
      intro y hy
      change q ∈ LinearMap.ker _
      rw [LinearMap.mem_ker]
      change aeval y.1 p = 0
      exact hs y.1 (Finset.mem_image.mpr ⟨y, hy, rfl⟩)
    have hvan : p ∈ vanishingIdeal ℚ (zeroLocus (AlgebraicClosure ℚ) I) := by
      intro y hy
      have hh : q ∈ W ⟨y, hy⟩ := hle ⟨y, hy⟩ hq
      change q ∈ LinearMap.ker _ at hh
      rw [LinearMap.mem_ker] at hh
      exact hh
    rw [IsPrime.vanishingIdeal_zeroLocus I] at hvan
    exact RingHom.mem_ker.mp hvan

private noncomputable def linPoly {ι σ : Type} [Fintype ι]
    (j : ι → σ) (v : ι → ℤ) : MvPolynomial σ ℚ :=
  ∑ i, (v i : ℚ) • X (j i)

private theorem linPoly_degree {ι σ : Type} [Fintype ι]
    (j : ι → σ) (v : ι → ℤ) : (linPoly j v).totalDegree ≤ 1 := by
  classical
  unfold linPoly
  apply totalDegree_finsetSum_le
  intro i _
  exact (totalDegree_smul_le _ _).trans_eq (totalDegree_X _)

private theorem linPoly_eval {ι σ K : Type} [Fintype ι] [Field K] [Algebra ℚ K]
    (y : σ → K) (j : ι → σ) (v : ι → ℤ) :
    aeval y (linPoly j v) = ∑ i, (v i : K) * y (j i) := by
  simp [linPoly, Algebra.smul_def]

end OMA.Aux_mo_511552

namespace OMA.Aux_mo_511552

open scoped NumberField BigOperators
open MvPolynomial NumberField

private theorem integral_specializations {α σ : Type} [Fintype α] [Fintype σ]
    (y : α → σ → AlgebraicClosure ℚ) :
    ∃ (K : IntermediateField ℚ (AlgebraicClosure ℚ)), FiniteDimensional ℚ K ∧
      ∃ (D : ℤ), D ≠ 0 ∧ ∃ (A : α → σ → 𝓞 K),
        ∀ i j, K.val ((A i j : 𝓞 K) : K) = (D : AlgebraicClosure ℚ) * y i j := by
  classical
  let f : α × σ → AlgebraicClosure ℚ := fun i => y i.1 i.2
  let K := IntermediateField.adjoin ℚ (Set.range f)
  have : Algebra.IsAlgebraic ℚ (AlgebraicClosure ℚ) := AlgebraicClosure.isAlgebraic ℚ
  let : FiniteDimensional ℚ K := IntermediateField.finiteDimensional_adjoin
    (fun x _ => (Algebra.IsAlgebraic.isAlgebraic (R := ℚ) x).isIntegral)
  let c (i : α × σ) : K := ⟨f i, IntermediateField.subset_adjoin _ _ ⟨i, rfl⟩⟩
  let den (i : α × σ) : ℤ := Algebra.denominator ℤ (c i)
  have hden (i : α × σ) : den i ≠ 0 := by
    apply IsAlgebraic.denominator_ne_zero ℤ
    exact (IsFractionRing.isAlgebraic_iff ℤ ℚ K).mpr (IsAlgebraic.of_finite ℚ _)
  let D := ∏ i : α × σ, den i
  have hD : D ≠ 0 := Finset.prod_ne_zero_iff.mpr (fun i _ => hden i)
  have hInt (i : α × σ) : IsIntegral ℤ (D • c i) := by
    have heq := Finset.prod_erase_mul Finset.univ den (Finset.mem_univ i)
    change (∏ j ∈ Finset.univ.erase i, den j) * den i = D at heq
    rw [← heq, mul_smul]
    exact (Algebra.isIntegral_denominator_smul (R := ℤ) (c i)).smul _
  refine ⟨K, inferInstance, D, hD, fun i j => ⟨D • c (i,j), hInt (i,j)⟩, ?_⟩
  intro i j
  change K.val (D • c (i,j)) = _
  rw [map_zsmul, zsmul_eq_mul]
  rfl

private def linSum {ι R : Type*} [Fintype ι] [Ring R]
    (a : ι → R) (v : ι → ℤ) : R :=
  ∑ i, (v i : R) * a i

private theorem map_linSum {ι R T : Type*} [Fintype ι] [Ring R] [Ring T]
    (g : R →+* T) (a : ι → R) (v : ι → ℤ) :
    g (linSum a v) = linSum (g ∘ a) v := by
  simp [linSum]

private theorem linSum_scaled {ι σ : Type} [Fintype ι]
    {K : IntermediateField ℚ (AlgebraicClosure ℚ)}
    (A : σ → 𝓞 K) (y : σ → AlgebraicClosure ℚ) (D : ℤ)
    (hA : ∀ j, K.val (A j : K) = (D : AlgebraicClosure ℚ) * y j)
    (j : ι → σ) (v : ι → ℤ) :
    K.val ((linSum (A ∘ j) v : 𝓞 K) : K) =
      (D : AlgebraicClosure ℚ) * aeval y (linPoly j v) := by
  rw [linPoly_eval, Finset.mul_sum]
  simp only [linSum, map_sum, map_mul, map_intCast, Function.comp_apply, hA]
  apply Finset.sum_congr rfl
  intro i _
  ring

private theorem linSum_norm_le {ι : Type*} [Fintype ι] {K : Type*} [Field K]
    (a : ι → 𝓞 K) (v : ι → ℤ) (B : ℝ) (hv : ∀ i, |(v i : ℝ)| ≤ B)
    (φ : K →+* ℂ) :
    ‖φ ((linSum a v : 𝓞 K) : K)‖ ≤ B * ∑ i, ‖φ (a i : K)‖ := by
  simp only [linSum, map_sum, map_mul, map_intCast]
  rw [Finset.mul_sum]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum (fun i _ => ?_))
  rw [norm_mul, Complex.norm_intCast]
  exact mul_le_mul_of_nonneg_right (hv i) (norm_nonneg _)

end OMA.Aux_mo_511552

namespace OMA.Aux_mo_511552

open scoped NumberField BigOperators
open NumberField

private theorem count_specialized {K : Type*} [Field K] [NumberField K]
    {α F : Type*} [Fintype α] (a : α → 𝓞 K)
    (x y : α → F → 𝓞 K) (t B : ℕ) (hB : 0 < B)
    (hC : ∀ i, a i ≠ 0 → Nat.card (BoundedDivisor (a i) t) ≤ B)
    (hprod : ∀ i v, x i v * y i v = a i)
    (hx : ∀ i v (φ : K →+* ℂ), ‖φ (x i v : K)‖ ≤ (2:ℝ)^t)
    (hsep : ∀ v w : F, (∀ i, a i ≠ 0 → x i v = x i w) → v = w) :
    Nat.card F ≤ B ^ Fintype.card α := by
  classical
  let Q (i : α) := {u : 𝓞 K // if a i = 0 then u = 0 else
    u ∣ a i ∧ ∀ φ : K →+* ℂ, ‖φ (u : K)‖ ≤ (2:ℝ)^t}
  let : ∀ i, Finite (Q i) := fun i => by
    by_cases h : a i = 0
    · change Finite {u : 𝓞 K // if a i = 0 then u = 0 else _}
      simp only [if_pos h]
      infer_instance
    · change Finite {u : 𝓞 K // if a i = 0 then u = 0 else _}
      simp only [if_neg h]
      exact boundedDivisor_finite _ _
  let f (v : F) (i : α) : Q i :=
    ⟨if a i = 0 then 0 else x i v, by
      by_cases h : a i = 0
      · simp [h]
      · simp only [if_neg h]
        exact ⟨⟨y i v, (hprod i v).symm⟩, hx i v⟩⟩
  have hf : Function.Injective f := by
    intro v w h
    apply hsep
    intro i hi
    have hh := congrArg (fun q : (i : α) → Q i => (q i).1) h
    simpa only [f, if_neg hi] using hh
  have hQ (i : α) : Nat.card (Q i) ≤ B := by
    by_cases hi : a i = 0
    · change Nat.card {u : 𝓞 K // if a i = 0 then u = 0 else _} ≤ B
      simp only [if_pos hi]
      have hcard : Nat.card {u : 𝓞 K // u = 0} ≤ 1 := by
        have h := Nat.card_le_card_of_injective (fun (_ : {u : 𝓞 K // u = 0}) => ())
          (fun u v _ => Subtype.ext (u.2.trans v.2.symm))
        exact h.trans_eq (by simp)
      omega
    · change Nat.card {u : 𝓞 K // if a i = 0 then u = 0 else _} ≤ B
      simp only [if_neg hi]
      exact hC i hi
  calc
    _ ≤ Nat.card ((i : α) → Q i) := Nat.card_le_card_of_injective f hf
    _ = ∏ i, Nat.card (Q i) := Nat.card_pi
    _ ≤ ∏ _i : α, B := Finset.prod_le_prod (fun _ _ => Nat.zero_le _) (fun i _ => hQ i)
    _ = _ := by simp

end OMA.Aux_mo_511552

namespace OMA.Aux_mo_511552

open scoped NumberField BigOperators
open NumberField MvPolynomial

private theorem scaled_product {k : ℕ}
    {K : IntermediateField ℚ (AlgebraicClosure ℚ)}
    (A : (Fin k ⊕ Fin k) → 𝓞 K) (y : (Fin k ⊕ Fin k) → AlgebraicClosure ℚ)
    (D : ℤ) (hA : ∀ j, K.val (A j : K) = (D : AlgebraicClosure ℚ) * y j)
    (v : Fin k → ℤ) :
    K.val ((linSum (A ∘ Sum.inl) v * linSum (A ∘ Sum.inr) v : 𝓞 K) : K) =
      (D : AlgebraicClosure ℚ)^2 * aeval y (linPoly Sum.inl v * linPoly Sum.inr v) := by
  simp only [map_mul]
  rw [← RingOfIntegers.coe_eq_algebraMap, ← RingOfIntegers.coe_eq_algebraMap,
    linSum_scaled A y D hA Sum.inl v, linSum_scaled A y D hA Sum.inr v]
  ring

private theorem spec_product_eq {k : ℕ}
    {K : IntermediateField ℚ (AlgebraicClosure ℚ)}
    (z : (Fin k ⊕ Fin k) → ℂ)
    (A : (Fin k ⊕ Fin k) → 𝓞 K) (y : (Fin k ⊕ Fin k) → AlgebraicClosure ℚ)
    (D : ℤ) (hA : ∀ j, K.val (A j : K) = (D : AlgebraicClosure ℚ) * y j)
    (hzero : ∀ p : MvPolynomial (Fin k ⊕ Fin k) ℚ, aeval z p = 0 → aeval y p = 0)
    (v w : Fin k → ℤ)
    (heq : linSum (z ∘ Sum.inl) v * linSum (z ∘ Sum.inr) v =
      linSum (z ∘ Sum.inl) w * linSum (z ∘ Sum.inr) w) :
    linSum (A ∘ Sum.inl) v * linSum (A ∘ Sum.inr) v =
      linSum (A ∘ Sum.inl) w * linSum (A ∘ Sum.inr) w := by
  have hp : aeval z (linPoly Sum.inl v * linPoly Sum.inr v -
      linPoly Sum.inl w * linPoly Sum.inr w) = 0 := by
    simp only [map_sub, map_mul, linPoly_eval]
    exact sub_eq_zero.mpr heq
  have hq := hzero _ hp
  rw [map_sub, sub_eq_zero] at hq
  apply RingOfIntegers.coe_injective
  apply (K.val : K →ₐ[ℚ] AlgebraicClosure ℚ).toRingHom.injective
  change K.val ((linSum (A ∘ Sum.inl) v * linSum (A ∘ Sum.inr) v : 𝓞 K) : K) =
    K.val ((linSum (A ∘ Sum.inl) w * linSum (A ∘ Sum.inr) w : 𝓞 K) : K)
  rw [scaled_product A y D hA v, scaled_product A y D hA w, hq]

private theorem spec_separates {k : ℕ} {α : Type}
    {K : IntermediateField ℚ (AlgebraicClosure ℚ)}
    (z : (Fin k ⊕ Fin k) → ℂ)
    (A : α → (Fin k ⊕ Fin k) → 𝓞 K) (y : α → (Fin k ⊕ Fin k) → AlgebraicClosure ℚ)
    (D : ℤ) (hD : D ≠ 0)
    (hA : ∀ i j, K.val (A i j : K) = (D : AlgebraicClosure ℚ) * y i j)
    (hdet : ∀ p : MvPolynomial (Fin k ⊕ Fin k) ℚ, p.totalDegree ≤ 3 →
      (∀ i, aeval (y i) p = 0) → aeval z p = 0)
    (hinj : Function.Injective (linSum (z ∘ Sum.inl)))
    (v0 v w : Fin k → ℤ)
    (hnz : linSum (z ∘ Sum.inl) v0 * linSum (z ∘ Sum.inr) v0 ≠ 0)
    (heq : ∀ i, linSum (A i ∘ Sum.inl) v0 * linSum (A i ∘ Sum.inr) v0 ≠ 0 →
      linSum (A i ∘ Sum.inl) v = linSum (A i ∘ Sum.inl) w) :
    v = w := by
  let p := linPoly Sum.inl v0 * linPoly Sum.inr v0
  let q : MvPolynomial (Fin k ⊕ Fin k) ℚ := linPoly Sum.inl v - linPoly Sum.inl w
  have hp : p.totalDegree ≤ 2 := by
    exact (totalDegree_mul _ _).trans (Nat.add_le_add (linPoly_degree _ _) (linPoly_degree _ _))
  have hq : q.totalDegree ≤ 1 := by
    exact (totalDegree_sub _ _).trans (max_le (linPoly_degree _ _) (linPoly_degree _ _))
  have hd : (p*q).totalDegree ≤ 3 :=
    (totalDegree_mul _ _).trans (Nat.add_le_add hp hq)
  have hD' : (D : AlgebraicClosure ℚ) ≠ 0 := by exact_mod_cast hD
  have hz (i : α) : aeval (y i) (p*q) = 0 := by
    rw [map_mul]
    by_cases hi : linSum (A i ∘ Sum.inl) v0 * linSum (A i ∘ Sum.inr) v0 = 0
    · have hh := scaled_product (A i) (y i) D (hA i) v0
      rw [hi] at hh
      simp only [map_zero] at hh
      exact mul_eq_zero.mpr (Or.inl ((mul_eq_zero.mp hh.symm).resolve_left (pow_ne_zero _ hD')))
    · have hh := congrArg (fun x : 𝓞 K => K.val (x : K)) (heq i hi)
      rw [linSum_scaled (A i) (y i) D (hA i) Sum.inl v,
        linSum_scaled (A i) (y i) D (hA i) Sum.inl w] at hh
      have he := mul_left_cancel₀ hD' hh
      exact mul_eq_zero.mpr (Or.inr (by simp only [q, map_sub, he, sub_self]))
  have h := hdet _ hd hz
  rw [map_mul] at h
  have hp0 : aeval z p ≠ 0 := by
    simpa only [p, map_mul, linPoly_eval, linSum, Function.comp_apply] using hnz
  have hq0 := (mul_eq_zero.mp h).resolve_left hp0
  apply hinj
  simpa only [q, map_sub, linPoly_eval, sub_eq_zero, linSum, Function.comp_apply] using hq0

end OMA.Aux_mo_511552

namespace OMA.Aux_mo_511552

open scoped NumberField BigOperators
open NumberField MvPolynomial

private theorem uniform_lin_bound {α ι K : Type*} [Fintype α] [Fintype ι]
    [Field K] [NumberField K] (A : α → ι → 𝓞 K) :
    ∃ c : ℕ, ∀ i (v : ι → ℤ) (t : ℕ),
      (∀ j, |(v j : ℝ)| ≤ (2:ℝ)^t) →
      ∀ φ : K →+* ℂ, ‖φ ((linSum (A i) v : 𝓞 K) : K)‖ ≤ (2:ℝ)^(t+c) := by
  classical
  let b (i : α) (φ : K →+* ℂ) := ∑ j, ‖φ (A i j : K)‖
  let B := ∑ i : α, ∑ φ : K →+* ℂ, b i φ
  obtain ⟨c, hc⟩ := pow_unbounded_of_one_lt B (show (1:ℝ) < 2 by norm_num)
  refine ⟨c, ?_⟩
  intro i v t hv φ
  have hb0 (i' : α) (ψ : K →+* ℂ) : 0 ≤ b i' ψ := Finset.sum_nonneg (fun _ _ => norm_nonneg _)
  have hb : b i φ ≤ B := by
    calc
      _ ≤ ∑ ψ : K →+* ℂ, b i ψ :=
        Finset.single_le_sum (fun ψ _ => hb0 i ψ) (Finset.mem_univ φ)
      _ ≤ B :=
        Finset.single_le_sum (fun i' _ => Finset.sum_nonneg (fun ψ _ => hb0 i' ψ)) (Finset.mem_univ i)
  calc
    _ ≤ (2:ℝ)^t * b i φ := linSum_norm_le (A i) v _ hv φ
    _ ≤ (2:ℝ)^t * (2:ℝ)^c := mul_le_mul_of_nonneg_left (hb.trans hc.le) (by positivity)
    _ = _ := (pow_add _ _ _).symm

private def ProductFiber {k : ℕ} (z : (Fin k ⊕ Fin k) → ℂ) (t : ℕ) (r : ℂ) :=
  {v : Fin k → ℤ // (∀ j, |(v j : ℝ)| ≤ (2:ℝ)^t) ∧
    linSum (z ∘ Sum.inl) v * linSum (z ∘ Sum.inr) v = r}

private theorem uniform_product_count {k : ℕ} (z : (Fin k ⊕ Fin k) → ℂ)
    (hinj : Function.Injective (linSum (z ∘ Sum.inl))) :
    ∃ n c d : ℕ, ∀ m : ℕ, 0 < m → ∃ C D : ℕ, 0 < C ∧
      ∀ t r, r ≠ 0 →
        Nat.card (ProductFiber z t r) ≤
          (C * (2*(d+1)*(t+c)+1)^D * 2^((2*d*(t+c))/m))^n := by
  classical
  obtain ⟨s, hs, hdet⟩ := finite_evaluations z 3
  let α := ↥s
  let y : α → (Fin k ⊕ Fin k) → AlgebraicClosure ℚ := Subtype.val
  obtain ⟨K, hK, E, hE, A, hA⟩ := integral_specializations y
  let : NumberField K := NumberField.mk
  obtain ⟨c₁, hc₁⟩ := uniform_lin_bound (fun i => A i ∘ Sum.inl)
  obtain ⟨c₂, hc₂⟩ := uniform_lin_bound (fun i => A i ∘ Sum.inr)
  let c := c₁+c₂
  let d := Fintype.card (K →+* ℂ)
  refine ⟨Fintype.card α, c, d, ?_⟩
  intro m hm
  obtain ⟨C, D, hC, hcount⟩ := divisor_count (K := K) m hm
  refine ⟨C,D,hC,?_⟩
  intro t r hr
  let F := ProductFiber z t r
  by_cases hF : Nonempty F
  · let v₀ : F := Classical.choice hF
    let x (i : α) (v : F) := linSum (A i ∘ Sum.inl) v.1
    let b (i : α) (v : F) := linSum (A i ∘ Sum.inr) v.1
    let a (i : α) := x i v₀ * b i v₀
    have hprod (i : α) (v : F) : x i v * b i v = a i := by
      apply spec_product_eq z (A i) (y i) E (hA i)
      · exact hs i.1 i.2
      · exact v.2.2.trans v₀.2.2.symm
    have hx (i : α) (v : F) (φ : K →+* ℂ) :
        ‖φ (x i v : K)‖ ≤ (2:ℝ)^(t+c) := by
      apply (hc₁ i v.1 t v.2.1 φ).trans
      apply pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2)
      dsimp [c]
      omega
    have hb (i : α) (v : F) (φ : K →+* ℂ) :
        ‖φ (b i v : K)‖ ≤ (2:ℝ)^(t+c) := by
      apply (hc₂ i v.1 t v.2.1 φ).trans
      apply pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2)
      dsimp [c]
      omega
    have ha (i : α) (φ : K →+* ℂ) :
        ‖φ (a i : K)‖ ≤ (2:ℝ)^(2*(t+c)) := by
      change ‖φ (((x i v₀ * b i v₀ : 𝓞 K)) : K)‖ ≤ _
      simp only [map_mul, norm_mul]
      rw [show 2*(t+c) = (t+c)+(t+c) by omega, pow_add]
      exact mul_le_mul (hx i v₀ φ) (hb i v₀ φ) (norm_nonneg _) (by positivity)
    have hsep (v w : F) (hh : ∀ i, a i ≠ 0 → x i v = x i w) : v = w := by
      apply Subtype.ext
      have hdet' (p : MvPolynomial (Fin k ⊕ Fin k) ℚ) (hp : p.totalDegree ≤ 3)
          (he : ∀ i, aeval (y i) p = 0) : aeval z p = 0 := by
        apply hdet p hp
        intro z' hz'
        exact he ⟨z',hz'⟩
      exact spec_separates z A y E hE hA hdet' hinj v₀.1 v.1 w.1 (v₀.2.2.trans_ne hr) hh
    have hBound (i : α) (hi : a i ≠ 0) :
        Nat.card (BoundedDivisor (a i) (t+c)) ≤
          C*(2*(d+1)*(t+c)+1)^D * 2^(2*d*(t+c)/m) :=
      hcount (a i) (t+c) hi (ha i)
    exact count_specialized a x b (t+c) _ (by positivity) hBound hprod hx hsep
  · rw [Nat.card_eq_zero.mpr (Or.inl (not_nonempty_iff.mp hF))]
    exact Nat.zero_le _

end OMA.Aux_mo_511552

namespace OMA.Aux_mo_511552

open Filter

private theorem log_poly_le (C D n a c : ℕ) (hC : 0 < C) (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ t : ℕ in atTop,
      (n : ℝ) * (Real.logb 2 (C : ℝ) +
        (D : ℝ) * Real.logb 2 ((a : ℝ) * ((t : ℝ)+c)+1)) ≤ ε * t := by
  let q : ℝ := (n:ℝ)*(2*(D:ℝ)+1)
  have hq : 0 ≤ q := by positivity
  let δ := ε/(q+1)
  have hδ : 0 < δ := by positivity
  have hδq : q*δ ≤ ε := by
    calc
      _ ≤ (q+1)*δ := mul_le_mul_of_nonneg_right (by linarith) hδ.le
      _ = ε := by dsimp [δ]; field_simp
  have hlo : ∀ᶠ t : ℕ in atTop, ‖Real.logb 2 (t:ℝ)‖ ≤ δ * ‖(t:ℝ)‖ := by
    exact (tendsto_natCast_atTop_atTop (R := ℝ)).eventually
      ((Real.isLittleO_logb_id_atTop (b := 2)).bound hδ)
  filter_upwards [hlo, eventually_ge_atTop C, eventually_ge_atTop (a*(c+1)+1)]
    with t ht htC hta
  have ht1 : (1:ℝ) ≤ t := by exact_mod_cast (show 1 ≤ t by omega)
  have ht0 : 0 < (t:ℝ) := by linarith
  have ha' : (a:ℝ)*((c:ℝ)+1)+1 ≤ t := by exact_mod_cast hta
  have htpoly : (a:ℝ)*((t:ℝ)+c)+1 ≤ (t:ℝ)^2 := by
    calc
      _ ≤ ((a:ℝ)*((c:ℝ)+1)+1)*(t:ℝ) := by
        nlinarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) a)
          (mul_nonneg (Nat.cast_nonneg (α := ℝ) c) (sub_nonneg.mpr ht1))]
      _ ≤ (t:ℝ)*(t:ℝ) := mul_le_mul_of_nonneg_right ha' ht0.le
      _ = _ := by ring
  have hlogC : Real.logb 2 (C:ℝ) ≤ Real.logb 2 (t:ℝ) :=
    Real.logb_le_logb_of_le (by norm_num) (by exact_mod_cast hC) (by exact_mod_cast htC)
  have hlogA : Real.logb 2 ((a:ℝ)*((t:ℝ)+c)+1) ≤ 2*Real.logb 2 (t:ℝ) := by
    refine (Real.logb_le_logb_of_le (by norm_num) (by positivity) htpoly).trans_eq ?_
    rw [Real.logb_pow]
    norm_num
  have htlog : Real.logb 2 (t:ℝ) ≤ δ * (t:ℝ) := by
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg ht0.le] at ht
    exact (le_abs_self _).trans ht
  calc
    _ ≤ (n:ℝ) * (Real.logb 2 (t:ℝ) + (D:ℝ) * (2*Real.logb 2 (t:ℝ))) := by gcongr
    _ = q*Real.logb 2 (t:ℝ) := by dsimp [q]; ring
    _ ≤ q*(δ*(t:ℝ)) := mul_le_mul_of_nonneg_left htlog hq
    _ = (q*δ)*(t:ℝ) := by ring
    _ ≤ ε*t := mul_le_mul_of_nonneg_right hδq ht0.le

private theorem subexp_product_count {k : ℕ} (z : (Fin k ⊕ Fin k) → ℂ)
    (hinj : Function.Injective (linSum (z ∘ Sum.inl))) (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ t : ℕ in atTop, ∀ r : ℂ, r ≠ 0 →
      (Nat.card (ProductFiber z t r) : ℝ) ≤ (2:ℝ)^(ε*t) := by
  obtain ⟨n,c,d,h⟩ := uniform_product_count z hinj
  obtain ⟨m,hm⟩ := exists_nat_gt ((8*(n:ℝ)*d)/ε)
  have hm0 : 0 < m := by
    have h0 : 0 ≤ (8*(n:ℝ)*d)/ε := by positivity
    exact_mod_cast h0.trans_lt hm
  have hcoef : (n:ℝ)* (2*(d:ℝ))/m ≤ ε/4 := by
    have h1 := (div_lt_iff₀ hε).mp hm
    apply (div_le_iff₀ (by exact_mod_cast hm0 : 0 < (m:ℝ))).mpr
    linarith
  obtain ⟨C,D,hC,hcount⟩ := h m hm0
  have hp := log_poly_le C D n (2*(d+1)) c hC (ε/2) (by positivity)
  filter_upwards [hp, eventually_ge_atTop c] with t ht htc
  intro r hr
  have hcount' := hcount t r hr
  let A : ℝ := 2*((d:ℝ)+1)*((t:ℝ)+c)+1
  let B : ℝ := (C:ℝ) * A^D * (2:ℝ)^(2*d*(t+c)/m)
  have hA0 : 0 < A := by dsimp [A]; positivity
  have hB0 : 0 < B := by dsimp [B]; positivity
  have hreal : (Nat.card (ProductFiber z t r) : ℝ) ≤ B^n := by
    dsimp [B,A]
    exact_mod_cast hcount' 
  refine hreal.trans ?_
  apply (Real.logb_le_iff_le_rpow (by norm_num) (pow_pos hB0 _)).mp
  rw [Real.logb_pow, Real.logb_mul (mul_ne_zero (by positivity) (pow_ne_zero _ hA0.ne')) (by positivity),
    Real.logb_mul (by positivity) (pow_ne_zero _ hA0.ne'), Real.logb_pow, Real.logb_pow]
  rw [Real.logb_self_eq_one (by norm_num : (1:ℝ)<2), mul_one]
  have hpow : ((2*d*(t+c)/m : ℕ) : ℝ) ≤ 2*(d:ℝ)*((t:ℝ)+c)/m := by
    exact_mod_cast (Nat.cast_div_le (m := 2*d*(t+c)) (n := m) (α := ℝ))
  have htc' : (c:ℝ) ≤ t := by exact_mod_cast htc
  have hdiv : (n:ℝ) * ((2*d*(t+c)/m : ℕ) : ℝ) ≤ ε/2*t := by
    calc
      _ ≤ (n:ℝ)*(2*(d:ℝ)*((t:ℝ)+c)/m) := mul_le_mul_of_nonneg_left hpow (by positivity)
      _ = ((n:ℝ)* (2*(d:ℝ))/m)*((t:ℝ)+c) := by ring
      _ ≤ (ε/4)*((t:ℝ)+c) := mul_le_mul_of_nonneg_right hcoef (by positivity)
      _ ≤ ε/2*t := by nlinarith
  push_cast at ht
  change (n:ℝ)*(Real.logb 2 (C:ℝ)+(D:ℝ)*Real.logb 2 A) ≤ ε/2*t at ht
  linarith

end OMA.Aux_mo_511552

namespace OMA.Aux_mo_511552

open OMA.S_mo_511552
open scoped BigOperators NNReal

private theorem norm_equivalence {k : ℕ} (hk : 0 < k) (f : (Fin k → ℝ) → ℝ)
    (hf : IsNorm f) : ∃ C : ℝ, 0 < C ∧ ∀ x, ‖x‖ ≤ C*f x := by
  classical
  let : NeZero k := ⟨hk.ne'⟩
  have hf0 : f 0 = 0 := (hf.2.1 0).mpr rfl
  have hsum (s : Finset (Fin k)) (x : Fin k → ℝ) :
      f (∑ i ∈ s, x i • Pi.single i (1:ℝ)) ≤
        ∑ i ∈ s, f (x i • Pi.single i (1:ℝ)) := by
    induction s using Finset.induction_on with
    | empty => simp [hf0]
    | insert i s hi ih =>
      rw [Finset.sum_insert hi, Finset.sum_insert hi]
      exact (hf.2.2.1 _ _).trans (add_le_add (le_refl _) ih)
  let B : ℝ := ∑ i : Fin k, f (Pi.single i 1)
  have hB : 0 ≤ B := Finset.sum_nonneg (fun _ _ => hf.1 _)
  have hupper (x : Fin k → ℝ) : f x ≤ B*‖x‖ := by
    calc
      f x = f (∑ i, x i • Pi.single i (1:ℝ)) := congrArg f (pi_eq_sum_univ' x)
      _ ≤ ∑ i, f (x i • Pi.single i (1:ℝ)) := hsum _ _
      _ ≤ ∑ i, f (Pi.single i 1) * ‖x‖ := by
        apply Finset.sum_le_sum
        intro i _
        rw [hf.2.2.2, mul_comm]
        apply mul_le_mul_of_nonneg_left _ (hf.1 _)
        simpa only [Real.norm_eq_abs] using norm_le_pi_norm x i
      _ = _ := (Finset.sum_mul _ _ _).symm
  let p : Seminorm ℝ (Fin k → ℝ) := Seminorm.of f hf.2.2.1
    (fun a x => by rw [Real.norm_eq_abs]; exact hf.2.2.2 a x)
  have hcont : Continuous f := by
    apply Seminorm.continuous_of_forall (p := p)
    intro r hr
    have hpos : 0 < B+1 := by linarith
    apply Filter.mem_of_superset (Metric.ball_mem_nhds (0:Fin k → ℝ) (div_pos hr hpos))
    intro x hx
    have hx' : ‖x‖ < r/(B+1) := by simpa [Metric.mem_ball] using hx
    have hb' := (lt_div_iff₀ hpos).mp hx'
    rw [Seminorm.mem_ball_zero]
    change f x < r
    nlinarith [hupper x, norm_nonneg x]
  have hNE : (Metric.sphere (0 : Fin k → ℝ) 1).Nonempty :=
    NormedSpace.sphere_nonempty.mpr (by norm_num)
  obtain ⟨u, hu, hmin⟩ := (isCompact_sphere (0 : Fin k → ℝ) 1).exists_isMinOn hNE hcont.continuousOn
  have hu' : ‖u‖ = 1 := by simpa [Metric.mem_sphere] using hu
  have hu0 : u ≠ 0 := by
    intro he
    rw [he, norm_zero] at hu'
    norm_num at hu'
  have hpos : 0 < f u := lt_of_le_of_ne (hf.1 u) (Ne.symm ((hf.2.1 u).not.mpr hu0))
  refine ⟨(f u)⁻¹, inv_pos.mpr hpos, ?_⟩
  intro x
  by_cases hx : x = 0
  · simp [hx,hf0]
  · have hxpos : 0 < ‖x‖ := norm_pos_iff.mpr hx
    let y := ‖x‖⁻¹ • x
    have hy : y ∈ Metric.sphere (0 : Fin k → ℝ) 1 := by
      rw [Metric.mem_sphere, dist_zero_right]
      dsimp [y]
      rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr hxpos.le),
        inv_mul_cancel₀ hxpos.ne']
    have hle : f u ≤ f y := hmin hy
    change f u ≤ f (‖x‖⁻¹ • x) at hle
    rw [hf.2.2.2, abs_of_nonneg (inv_nonneg.mpr hxpos.le)] at hle
    have hle' : f u * ‖x‖ ≤ f x := (le_div_iff₀ hxpos).mp (by simpa [div_eq_mul_inv, mul_comm] using hle)
    calc
      ‖x‖ ≤ f x / f u := (le_div_iff₀ hpos).mpr (by rwa [mul_comm])
      _ = _ := by ring

end OMA.Aux_mo_511552

namespace OMA.Aux_mo_511552

open OMA.S_mo_511552
open scoped BigOperators ComplexConjugate

private theorem complex_rep {k : ℕ}
    (π : (Fin k → ℝ) →ₗ[ℝ] EuclideanSpace ℝ (Fin 2))
    (hinj : Function.Injective (fun v : Fin k → ℤ => π (fun i => (v i : ℝ)))) :
    ∃ z : (Fin k ⊕ Fin k) → ℂ,
      Function.Injective (linSum (z ∘ Sum.inl)) ∧
      ∀ v : Fin k → ℤ, linSum (z ∘ Sum.inl) v * linSum (z ∘ Sum.inr) v =
        ((‖π (fun i => (v i : ℝ))‖^2 : ℝ) : ℂ) := by
  let e := Complex.orthonormalBasisOneI.repr.symm
  let l : (Fin k → ℝ) →ₗ[ℝ] ℂ := e.toLinearEquiv.toLinearMap.comp π
  let a (i : Fin k) := l (Pi.single i 1)
  have hl (v : Fin k → ℤ) : linSum a v = e (π (fun i => (v i : ℝ))) := by
    calc
      _ = ∑ i, ((v i : ℝ) • l (Pi.single i 1)) := by
        simp [linSum, a, Complex.real_smul]
      _ = l (∑ i, ((v i : ℝ) • Pi.single i (1:ℝ))) := by simp
      _ = _ := congrArg l (pi_eq_sum_univ' (fun i => (v i : ℝ))).symm
  let z : (Fin k ⊕ Fin k) → ℂ := Sum.elim a ((starRingEnd ℂ) ∘ a)
  have hleft : z ∘ Sum.inl = a := rfl
  have hright : z ∘ Sum.inr = (starRingEnd ℂ) ∘ a := rfl
  refine ⟨z, ?_, ?_⟩
  · rw [hleft]
    intro v w h
    apply hinj
    apply e.injective
    rw [← hl v, ← hl w, h]
  · intro v
    rw [hleft, hright, ← map_linSum, Complex.mul_conj,
      Complex.normSq_eq_norm_sq, hl v, e.norm_map]

private theorem productFiber_finite {k : ℕ} (z : (Fin k ⊕ Fin k) → ℂ) (t : ℕ) (r : ℂ) :
    Finite (ProductFiber z t r) := by
  let I := ↥(Finset.Icc (-(2:ℤ)^t) ((2:ℤ)^t))
  let fn (v : ProductFiber z t r) (i : Fin k) : I :=
    ⟨v.1 i, by
      have h := abs_le.mp (v.2.1 i)
      exact Finset.mem_Icc.mpr ⟨by exact_mod_cast h.1, by exact_mod_cast h.2⟩⟩
  refine Finite.of_injective fn ?_
  intro v w h
  apply Subtype.ext
  funext i
  exact congrArg (fun f : Fin k → I => (f i).1) h

private def CircleFiber {k : ℕ} (f : (Fin k → ℝ) → ℝ)
    (π : (Fin k → ℝ) →ₗ[ℝ] EuclideanSpace ℝ (Fin 2)) (S : ℕ) (r : ℝ) :=
  {v : Fin k → ℤ //
    f (fun i => (v i : ℝ)) ≤ (S : ℝ) ∧ ‖π (fun i => (v i : ℝ))‖ = r}

private theorem zero_circle_card {k : ℕ} (f : (Fin k → ℝ) → ℝ) (hf : IsNorm f)
    (π : (Fin k → ℝ) →ₗ[ℝ] EuclideanSpace ℝ (Fin 2))
    (hinj : Function.Injective (fun v : Fin k → ℤ => π (fun i => (v i : ℝ))))
    (S : ℕ) :
    Nat.card (CircleFiber f π S 0) = 1 := by
  apply Nat.card_eq_one_iff_unique.mpr
  constructor
  · refine ⟨fun v w => ?_⟩
    apply Subtype.ext
    apply hinj
    exact (norm_eq_zero.mp v.2.2).trans (norm_eq_zero.mp w.2.2).symm
  · refine ⟨⟨0, ?_⟩⟩
    have hf0 := (hf.2.1 0).mpr rfl
    change f (fun i => ((0 : Fin k → ℤ) i : ℝ)) ≤ (S:ℝ) ∧
      ‖π (fun i => ((0 : Fin k → ℤ) i : ℝ))‖ = 0
    have he : (fun i => ((0 : Fin k → ℤ) i : ℝ)) = 0 := by ext; simp
    rw [he, hf0, map_zero, norm_zero]
    exact ⟨Nat.cast_nonneg _, rfl⟩

private theorem circle_product_card_le {k : ℕ} (f : (Fin k → ℝ) → ℝ)
    (π : (Fin k → ℝ) →ₗ[ℝ] EuclideanSpace ℝ (Fin 2))
    (z : (Fin k ⊕ Fin k) → ℂ)
    (hz : ∀ v : Fin k → ℤ, linSum (z ∘ Sum.inl) v * linSum (z ∘ Sum.inr) v =
        ((‖π (fun i => (v i : ℝ))‖^2 : ℝ) : ℂ))
    (S t : ℕ) (r : ℝ)
    (hb : ∀ v : CircleFiber f π S r, ∀ i, |(v.1 i : ℝ)| ≤ (2:ℝ)^t) :
    Nat.card (CircleFiber f π S r) ≤ Nat.card (ProductFiber z t ((r^2:ℝ):ℂ)) := by
  let : Finite (ProductFiber z t ((r^2:ℝ):ℂ)) := productFiber_finite _ _ _
  let g (v : CircleFiber f π S r) : ProductFiber z t ((r^2:ℝ):ℂ) :=
    ⟨v.1, hb v, by rw [hz, v.2.2]⟩
  apply Nat.card_le_card_of_injective g
  intro v w h
  exact Subtype.ext (congrArg (fun u : ProductFiber z t ((r^2:ℝ):ℂ) => u.1) h)

end OMA.Aux_mo_511552

namespace OMA.Aux_mo_511552

open OMA.S_mo_511552 Filter

private theorem eventually_M_bound {k : ℕ} (hk : 0 < k)
    (f : (Fin k → ℝ) → ℝ) (hf : IsNorm f)
    (π : (Fin k → ℝ) →ₗ[ℝ] EuclideanSpace ℝ (Fin 2))
    (hinj : Function.Injective (fun v : Fin k → ℤ => π (fun i => (v i : ℝ))))
    (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ S : ℕ in atTop, M f π S ≤ ENNReal.ofReal ((S:ℝ)^ε) := by
  obtain ⟨C,hC,hCe⟩ := norm_equivalence hk f hf
  obtain ⟨z,hz,hze⟩ := complex_rep π hinj
  obtain ⟨T,hT⟩ := eventually_atTop.mp (subexp_product_count z hz (ε/3) (by positivity))
  have hCevent : ∀ᶠ S : ℕ in atTop, C ≤ (S:ℝ) :=
    (tendsto_natCast_atTop_atTop (R := ℝ)).eventually (eventually_ge_atTop C)
  have hTev : ∀ᶠ S : ℕ in atTop, (T:ℝ) ≤ Real.logb 2 (S:ℝ) :=
    ((Real.tendsto_logb_atTop (by norm_num : (1:ℝ)<2)).comp
      (tendsto_natCast_atTop_atTop (R := ℝ))).eventually (eventually_ge_atTop (T:ℝ))
  filter_upwards [eventually_ge_atTop (2:ℕ), hCevent, hTev] with S hS hCS hTS
  have hS' : (2:ℝ) ≤ S := by exact_mod_cast hS
  have hS1 : (1:ℝ) ≤ S := by linarith
  have hS0 : 0 < (S:ℝ) := by linarith
  have hlog : 1 ≤ Real.logb 2 (S:ℝ) := by
    rw [← Real.logb_self_eq_one (by norm_num : (1:ℝ)<2)]
    exact Real.logb_le_logb_of_le (by norm_num) (by norm_num) hS'
  let t := ⌈2*Real.logb 2 (S:ℝ)⌉₊
  have ht : T ≤ t := by
    apply (Nat.cast_le (α := ℝ)).mp
    have ht' : 2*Real.logb 2 (S:ℝ) ≤ (t:ℝ) := Nat.le_ceil _
    linarith
  have htupper : (t:ℝ) ≤ 3 * Real.logb 2 (S:ℝ) := by
    have ht' : (t:ℝ) < 2*Real.logb 2 (S:ℝ)+1 :=
      Nat.ceil_lt_add_one (by linarith)
    linarith
  have hsquare : (S:ℝ)^2 ≤ (2:ℝ)^t := by
    rw [← Real.rpow_natCast (2:ℝ) t]
    apply (Real.logb_le_iff_le_rpow (by norm_num : (1:ℝ)<2) (pow_pos hS0 2)).mp
    simpa only [Real.logb_pow, Nat.cast_ofNat] using Nat.le_ceil (2*Real.logb 2 (S:ℝ))
  have hbound : C*(S:ℝ) ≤ (2:ℝ)^t := by
    calc
      _ ≤ (S:ℝ)*(S:ℝ) := mul_le_mul_of_nonneg_right hCS hS0.le
      _ = (S:ℝ)^2 := by ring
      _ ≤ _ := hsquare
  have hpow : (2:ℝ)^((ε/3)*(t:ℝ)) ≤ (S:ℝ)^ε := by
    calc
      _ ≤ (2:ℝ)^(Real.logb 2 (S:ℝ)*ε) := by
        apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
        have hh := mul_le_mul_of_nonneg_left htupper (show 0 ≤ ε/3 by positivity)
        nlinarith
      _ = _ := by
        rw [Real.rpow_mul (by norm_num), Real.rpow_logb (by norm_num) (by norm_num) hS0]
  unfold M
  apply iSup_le
  intro r
  change ((Nat.card (CircleFiber f π S r)):ENNReal) ≤ _
  rw [← ENNReal.ofReal_natCast]
  apply ENNReal.ofReal_le_ofReal
  by_cases hr : r = 0
  · rw [hr, zero_circle_card f hf π hinj S, Nat.cast_one]
    exact Real.one_le_rpow hS1 hε.le
  · have hb (v : CircleFiber f π S r) (i : Fin k) :
        |(v.1 i : ℝ)| ≤ (2:ℝ)^t := by
      calc
        _ ≤ ‖fun j => (v.1 j : ℝ)‖ := by
          simpa only [Real.norm_eq_abs] using norm_le_pi_norm (fun j => (v.1 j : ℝ)) i
        _ ≤ C*f (fun j => (v.1 j : ℝ)) := hCe _
        _ ≤ C*(S:ℝ) := mul_le_mul_of_nonneg_left v.2.1 hC.le
        _ ≤ _ := hbound
    have hcard := circle_product_card_le f π z hze S t r hb
    have hcard' : (Nat.card (CircleFiber f π S r):ℝ) ≤
        (Nat.card (ProductFiber z t ((r^2:ℝ):ℂ)) : ℝ) := by exact_mod_cast hcard
    exact hcard'.trans ((hT t ht _ (Complex.ofReal_ne_zero.mpr (pow_ne_zero _ hr))).trans hpow)

private theorem M_ge_one {k : ℕ} (f : (Fin k → ℝ) → ℝ) (hf : IsNorm f)
    (π : (Fin k → ℝ) →ₗ[ℝ] EuclideanSpace ℝ (Fin 2))
    (hinj : Function.Injective (fun v : Fin k → ℤ => π (fun i => (v i : ℝ))))
    (S : ℕ) : 1 ≤ M f π S := by
  unfold M
  have h := le_iSup (fun r : ℝ => (Nat.card (CircleFiber f π S r) : ENNReal)) 0
  rw [zero_circle_card f hf π hinj S, Nat.cast_one] at h
  exact h

private theorem eventually_ratio_bound {k : ℕ} (hk : 0 < k)
    (f : (Fin k → ℝ) → ℝ) (hf : IsNorm f)
    (π : (Fin k → ℝ) →ₗ[ℝ] EuclideanSpace ℝ (Fin 2))
    (hinj : Function.Injective (fun v : Fin k → ℤ => π (fun i => (v i : ℝ))))
    (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ S : ℕ in atTop,
      0 ≤ Real.log ((M f π S).toReal) / Real.log (S:ℝ) ∧
      Real.log ((M f π S).toReal) / Real.log (S:ℝ) ≤ ε := by
  filter_upwards [eventually_M_bound hk f hf π hinj ε hε, eventually_ge_atTop (2:ℕ)]
    with S hM hS
  have hS' : (2:ℝ) ≤ S := by exact_mod_cast hS
  have hS1 : (1:ℝ) < S := by linarith
  have hS0 : 0 < (S:ℝ) := by linarith
  have hlogS := Real.log_pos hS1
  have hMfin : M f π S ≠ ⊤ :=
    ne_of_lt (hM.trans_lt ENNReal.ofReal_lt_top)
  have hMreal : 1 ≤ (M f π S).toReal := by
    simpa using ENNReal.toReal_mono hMfin (M_ge_one f hf π hinj S)
  have hMu : (M f π S).toReal ≤ (S:ℝ)^ε := by
    have h := ENNReal.toReal_mono ENNReal.ofReal_ne_top hM
    rw [ENNReal.toReal_ofReal (Real.rpow_nonneg hS0.le _)] at h
    exact h
  constructor
  · exact div_nonneg (Real.log_nonneg hMreal) hlogS.le
  · apply (div_le_iff₀ hlogS).mpr
    have hh := Real.log_le_log (by linarith : 0 < (M f π S).toReal) hMu
    rw [Real.log_rpow hS0] at hh
    exact hh

theorem limsup_nonpos {k : ℕ} (hk : 0 < k)
    (f : (Fin k → ℝ) → ℝ) (hf : IsNorm f)
    (π : (Fin k → ℝ) →ₗ[ℝ] EuclideanSpace ℝ (Fin 2))
    (hinj : Function.Injective (fun v : Fin k → ℤ => π (fun i => (v i : ℝ)))) :
    Filter.limsup
        (fun S : ℕ => Real.log ((M f π S).toReal) / Real.log (S : ℝ))
        Filter.atTop ≤ 0 := by
  let u (S : ℕ) := Real.log ((M f π S).toReal) / Real.log (S:ℝ)
  have h0 : ∀ᶠ S in atTop, 0 ≤ u S :=
    (eventually_ratio_bound hk f hf π hinj 1 (by norm_num)).mono (fun _ h => h.1)
  have hu (ε : ℝ) (he : 0 < ε) : ∀ᶠ S in atTop, u S ≤ ε :=
    (eventually_ratio_bound hk f hf π hinj ε he).mono (fun _ h => h.2)
  have hc := isCoboundedUnder_le_of_eventually_le atTop h0
  have hb := isBoundedUnder_of_eventually_le (hu 1 (by norm_num))
  exact (limsup_le_iff' hc hb).mpr hu

end OMA.Aux_mo_511552

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_511552.main) := by
  rintro ⟨k, hk, pi, hinj, f, hf, hpos⟩
  exact (OMA.Aux_mo_511552.limsup_nonpos (by omega) f hf pi hinj).not_gt hpos
