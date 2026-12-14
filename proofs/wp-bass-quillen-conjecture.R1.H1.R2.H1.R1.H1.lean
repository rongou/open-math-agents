import OMAReductions.R_wp_bass_quillen_conjecture_R1_H1_R2_H1_R1
import Mathlib.RingTheory.Nakayama
import Mathlib.RingTheory.Ideal.MinimalPrime.Noetherian

-- Step wp-bass-quillen-conjecture.R1.H1.R2.H1.R1.H1: hypothesis H1 of reduction wp-bass-quillen-conjecture.R1.H1.R2.H1.R1
-- Credit: @MatEE404
-- H1 := a regular local ring of nonzero Krull dimension is a domain.
-- Proof: induction on the number of generators of the maximal ideal m. Prime avoidance gives
-- x in m, outside m^2 and outside every minimal prime; exchanging x into a generating set shows
-- R/(x) is regular local with one generator fewer, hence a domain, so (x) is prime; a minimal
-- prime p inside (x) satisfies p = m p, hence p = 0 by Nakayama.
open IsLocalRing

namespace OMA.RegLocDomain

lemma exchange {R : Type} [CommRing R] [IsLocalRing R] (t : Finset R)
    (ht : Ideal.span (t : Set R) = maximalIdeal R) (x : R) (hx : x ∈ maximalIdeal R)
    (hx2 : x ∉ maximalIdeal R ^ 2) :
    ∃ t' : Finset R, t'.card + 1 = t.card ∧ (t' : Set R) ⊆ maximalIdeal R ∧
      maximalIdeal R ≤ Ideal.span (insert x (t' : Set R)) := by
  classical
  have hxt : x ∈ Ideal.span (t : Set R) := ht ▸ hx
  obtain ⟨f, -, hf⟩ := Submodule.mem_span_finset.mp hxt
  have : ∃ j ∈ t, f j ∉ maximalIdeal R := by
    by_contra hcon
    push Not at hcon
    apply hx2
    rw [← hf, pow_two]
    refine Ideal.sum_mem _ fun i hi => ?_
    rw [smul_eq_mul]
    exact Ideal.mul_mem_mul (hcon i hi) (ht ▸ Ideal.subset_span hi)
  obtain ⟨j, hj, hfj⟩ := this
  have hu : IsUnit (f j) := by
    by_contra h; exact hfj ((mem_maximalIdeal _).mpr h)
  refine ⟨t.erase j, Finset.card_erase_add_one hj, ?_, ?_⟩
  · intro a ha
    exact ht ▸ Ideal.subset_span (Finset.mem_of_mem_erase ha)
  rw [← ht, Ideal.span_le]
  intro i hi
  by_cases hij : i = j
  · subst hij
    have hsum := Finset.add_sum_erase t (fun a => f a • a) hj
    rw [hf] at hsum
    have h1 : f i * i ∈ Ideal.span (insert x ((t.erase i : Finset R) : Set R)) := by
      have : f i * i = x - ∑ a ∈ t.erase i, f a • a := by
        rw [← hsum]; simp [smul_eq_mul]
      rw [this]
      refine Ideal.sub_mem _ (Ideal.subset_span (Set.mem_insert _ _)) ?_
      refine Ideal.sum_mem _ fun a ha => ?_
      exact Ideal.mul_mem_left _ _ (Ideal.subset_span (Set.mem_insert_of_mem _ ha))
    obtain ⟨u, hu'⟩ := hu
    have key : (↑u⁻¹ : R) * (f i * i) ∈ Ideal.span (insert x ((t.erase i : Finset R) : Set R)) :=
      Ideal.mul_mem_left _ _ h1
    have : (↑u⁻¹ : R) * (f i * i) = i := by
      rw [← hu', ← mul_assoc, Units.inv_mul, one_mul]
    rw [this] at key
    exact key
  · exact Ideal.subset_span (Set.mem_insert_of_mem _ (Finset.mem_erase.mpr ⟨hij, hi⟩))

lemma wb_aux (a : ℕ) (y : WithBot ℕ∞) (h : ((a + 1 : ℕ) : WithBot ℕ∞) ≤ y + 1) :
    ((a : ℕ) : WithBot ℕ∞) ≤ y := by
  induction y using WithBot.recBotCoe with
  | bot => simp at h
  | coe e =>
    induction e using ENat.recTopCoe with
    | top => exact WithBot.coe_le_coe.mpr le_top
    | coe k =>
      have h' : ((a + 1 : ℕ) : WithBot ℕ∞) ≤ ((k + 1 : ℕ) : WithBot ℕ∞) := by
        simpa using h
      have : a + 1 ≤ k + 1 := by exact_mod_cast h'
      exact_mod_cast (by omega : a ≤ k)

lemma domain_of_rank_zero (R : Type) [CommRing R] [IsRegularLocalRing R]
    (h : (maximalIdeal R).spanFinrank = 0) : IsDomain R := by
  have hfin : (maximalIdeal R).FG := IsNoetherian.noetherian _
  have hbot : maximalIdeal R = ⊥ := (Submodule.spanFinrank_eq_zero_iff_eq_bot hfin).mp h
  let _ := (isField_iff_maximalIdeal_eq.mpr hbot).toField
  infer_instance

lemma domain_of_le (n : ℕ) : ∀ (R : Type) [CommRing R] [IsRegularLocalRing R],
    (maximalIdeal R).spanFinrank ≤ n → IsDomain R := by
  induction n with
  | zero =>
    intro R _ _ h
    exact domain_of_rank_zero R (by omega)
  | succ n ih =>
    intro R _ _ hle
    by_cases h0 : (maximalIdeal R).spanFinrank = 0
    · exact domain_of_rank_zero R h0
    have hreg := IsRegularLocalRing.spanFinrank_maximalIdeal (R := R)
    have hfg : Submodule.FG (maximalIdeal R) := IsNoetherian.noetherian _
    have hjac : maximalIdeal R ≤ Ideal.jacobson ⊥ :=
      le_of_eq (jacobson_eq_maximalIdeal ⊥ bot_ne_top).symm
    -- prime avoidance
    have hfin : (insert (maximalIdeal R ^ 2) (minimalPrimes R)).Finite :=
      (minimalPrimes.finite_of_isNoetherianRing R).insert _
    have hnot : ¬ ((maximalIdeal R : Set R) ⊆
        ⋃ i ∈ insert (maximalIdeal R ^ 2) (minimalPrimes R), (i : Set R)) := by
      intro hsub
      have hav := (Ideal.subset_union_prime_finite (f := id) hfin (maximalIdeal R ^ 2)
        (maximalIdeal R ^ 2) ?_ (I := maximalIdeal R)).mp hsub
      · obtain ⟨i, hi, hmi⟩ := hav
        rcases Set.mem_insert_iff.mp hi with rfl | hi
        · apply h0
          have : maximalIdeal R = ⊥ := by
            refine Submodule.eq_bot_of_le_smul_of_le_jacobson_bot _ _ hfg ?_ hjac
            simpa [pow_two, Ideal.smul_eq_mul] using hmi
          rw [this]; simp
        · have hip : i.IsPrime := hi.1.1
          have heq : i = maximalIdeal R :=
            ((maximalIdeal.isMaximal R).eq_of_le hip.ne_top hmi).symm
          subst heq
          have h1 : (maximalIdeal R).height = 0 := Ideal.height_eq_zero_iff.mpr hi
          have h2 := maximalIdeal_height_eq_ringKrullDim (R := R)
          rw [h1, ← hreg] at h2
          apply h0
          exact_mod_cast h2.symm
      · intro i hi hne _
        rcases Set.mem_insert_iff.mp hi with h | hi
        · exact absurd h hne
        · exact hi.1.1
    obtain ⟨x, hxm, hxS⟩ := Set.not_subset.mp hnot
    simp only [Set.mem_iUnion, Set.mem_insert_iff, exists_prop, not_exists, not_and,
      SetLike.mem_coe] at hxS
    have hx2 : x ∉ maximalIdeal R ^ 2 := fun h => hxS _ (Or.inl rfl) h
    have hxp : ∀ p ∈ minimalPrimes R, x ∉ p := fun p hp h => hxS p (Or.inr hp) h
    -- generators
    classical
    let t : Finset R := (Submodule.FG.finite_generators hfg).toFinset
    have ht : Ideal.span (t : Set R) = maximalIdeal R := by
      simp only [t, Set.Finite.coe_toFinset]
      exact Submodule.span_generators _
    have htc : t.card = (maximalIdeal R).spanFinrank := by
      rw [← Submodule.FG.generators_ncard hfg, ← Set.ncard_coe_finset]
      simp [t]
    obtain ⟨t', ht'c, ht'm, ht'span⟩ := exchange t ht x hxm hx2
    -- the quotient
    let I : Ideal R := Ideal.span {x}
    have hIne : I ≠ ⊤ := by
      intro h
      have : I ≤ maximalIdeal R := (Ideal.span_singleton_le_iff_mem _).mpr hxm
      exact (maximalIdeal.isMaximal R).ne_top (top_le_iff.mp (h ▸ this))
    have : Nontrivial (R ⧸ I) := Ideal.Quotient.nontrivial_iff.mpr hIne
    have : IsLocalRing (R ⧸ I) := .of_surjective' (Ideal.Quotient.mk I) Ideal.Quotient.mk_surjective
    have hmS : maximalIdeal (R ⧸ I) = Ideal.span (Ideal.Quotient.mk I '' (t' : Set R)) := by
      rw [← map_maximalIdeal_of_surjective (Ideal.Quotient.mk I) Ideal.Quotient.mk_surjective]
      apply le_antisymm
      · refine (Ideal.map_mono ht'span).trans ?_
        rw [Ideal.map_span, Set.image_insert_eq,
          Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_span_singleton_self x)]
        rw [Ideal.span_insert_zero]
      · rw [Ideal.span_le]
        rintro _ ⟨a, ha, rfl⟩
        exact Ideal.mem_map_of_mem _ (ht'm ha)
    have hrk : (maximalIdeal (R ⧸ I)).spanFinrank ≤ t'.card := by
      rw [hmS]
      refine (Submodule.spanFinrank_span_le_ncard_of_finite (t'.finite_toSet.image _)).trans ?_
      exact (Set.ncard_image_le t'.finite_toSet).trans (Set.ncard_coe_finset t').le
    have hdim : ((t'.card + 1 : ℕ) : WithBot ℕ∞) ≤ ringKrullDim (R ⧸ I) + 1 := by
      have := Ideal.height_le_ringKrullDim_quotient_add_one (p := maximalIdeal R) hxm
      rw [maximalIdeal_height_eq_ringKrullDim, ← hreg, ← htc, ← ht'c] at this
      exact this
    have : IsRegularLocalRing (R ⧸ I) := by
      apply IsRegularLocalRing.of_spanFinrank_maximalIdeal_le
      exact (WithBot.coe_le_coe.mpr (by exact_mod_cast hrk)).trans (wb_aux _ _ hdim)
    have hdomS : IsDomain (R ⧸ I) := ih (R ⧸ I) (by omega)
    have hIp : I.IsPrime := (Ideal.Quotient.isDomain_iff_prime I).mp hdomS
    obtain ⟨p, hp, hpI⟩ := Ideal.exists_minimalPrimes_le (I := (⊥ : Ideal R)) (J := I) bot_le
    have hpP : p.IsPrime := hp.1.1
    have hpx : x ∉ p := hxp p hp
    have hpb : p = ⊥ := by
      refine Submodule.eq_bot_of_le_smul_of_le_jacobson_bot (maximalIdeal R) p
        (IsNoetherian.noetherian _) ?_ hjac
      intro y hy
      obtain ⟨z, rfl⟩ := Ideal.mem_span_singleton'.mp (hpI hy)
      have hz : z ∈ p := (hpP.mem_or_mem hy).resolve_right hpx
      rw [Ideal.smul_eq_mul, mul_comm z x]
      exact Ideal.mul_mem_mul hxm hz
    have : (⊥ : Ideal R).IsPrime := hpb ▸ hpP
    exact IsDomain.of_bot_isPrime R

end OMA.RegLocDomain

theorem OMA.solution : OMA.R_wp_bass_quillen_conjecture_R1_H1_R2_H1_R1.H1 := by
  intro R _ _ _
  exact OMA.RegLocDomain.domain_of_le _ R le_rfl
