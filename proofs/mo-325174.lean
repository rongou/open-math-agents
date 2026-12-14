import OMAStatements.S_mo_325174
import Mathlib.RingTheory.AlgebraicIndependent.TranscendenceBasis
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

namespace OMA.P_mo_325174

open OMA.S_mo_325174

/-! ### Section 1: Krull dimension, integral extensions, transcendence degree, and prime heights -/

section KrullTrdeg

lemma ringKrullDim_field (k : Type*) [Field k] : ringKrullDim k = 0 := by
  have h0 : Ring.KrullDimLE 0 k := by
    rw [Ring.krullDimLE_zero_iff]
    intro I hI
    have hbot : I = ⊥ := (Ideal.eq_bot_or_top I).resolve_right hI.ne_top
    rw [hbot]
    exact Ideal.bot_isMaximal
  exact le_antisymm (by simpa using Ring.krullDimLE_iff.mp h0) ringKrullDim_nonneg_of_nontrivial

lemma ringKrullDim_mvPolynomial_field (k : Type*) [Field k] (ι : Type*) [Finite ι] :
    ringKrullDim (MvPolynomial ι k) = (Nat.card ι : ℕ) := by
  rw [MvPolynomial.ringKrullDim_of_isNoetherianRing, ringKrullDim_field, zero_add]

lemma ringKrullDim_le_of_isIntegral {R S : Type*} [CommRing R] [CommRing S]
    [Algebra R S] [Algebra.IsIntegral R S] :
    ringKrullDim S ≤ ringKrullDim R := by
  unfold ringKrullDim Order.krullDim
  refine iSup_le fun p => ?_
  let q : LTSeries (PrimeSpectrum R) :=
    { length := p.length
      toFun := fun i => PrimeSpectrum.comap (algebraMap R S) (p i)
      step := fun i => by
        change (p i.castSucc).asIdeal.comap (algebraMap R S) <
          (p i.succ).asIdeal.comap (algebraMap R S)
        exact Ideal.IsIntegral.comap_lt_comap (p.step i) }
  exact le_iSup (fun s : LTSeries (PrimeSpectrum R) => (s.length : WithBot ℕ∞)) q

lemma ringKrullDim_ge_of_isIntegral_of_injective {R S : Type*} [CommRing R] [CommRing S]
    [Algebra R S] [Algebra.IsIntegral R S] (hinj : Function.Injective (algebraMap R S)) :
    ringKrullDim R ≤ ringKrullDim S := by
  unfold ringKrullDim Order.krullDim
  refine iSup_le fun p => ?_
  have hex : ∀ m (hm : m ≤ p.length),
      ∃ q : Fin (m + 1) → PrimeSpectrum S,
        (∀ i : Fin m, q i.castSucc < q i.succ) ∧
        (∀ i : Fin (m + 1),
          (q i).asIdeal.comap (algebraMap R S) =
            (p ⟨i.1, Nat.lt_succ_of_le (Nat.le_trans (Nat.le_of_lt_succ i.2) hm)⟩).asIdeal) := by
    intro m
    induction m with
    | zero =>
      intro _
      have hle : (⊥ : Ideal S).comap (algebraMap R S) ≤ (p ⟨0, Nat.zero_lt_succ _⟩).asIdeal := by
        intro x hx
        have h0 : algebraMap R S x = 0 := hx
        have hx0 : x = 0 := hinj (by simpa using h0)
        rw [hx0]
        exact (p ⟨0, Nat.zero_lt_succ _⟩).asIdeal.zero_mem
      obtain ⟨Q, _, hQprime, hQcomap⟩ :=
        Ideal.exists_ideal_over_prime_of_isIntegral (p ⟨0, Nat.zero_lt_succ _⟩).asIdeal
          (⊥ : Ideal S) hle
      refine ⟨fun _ => ⟨Q, hQprime⟩, fun i => Fin.elim0 i, fun i => ?_⟩
      have hi : i.1 = 0 := Nat.lt_one_iff.mp i.2
      have hidx : (⟨i.1, Nat.lt_succ_of_le (Nat.le_trans (Nat.le_of_lt_succ i.2) (Nat.zero_le _))⟩ :
          Fin (p.length + 1)) = ⟨0, Nat.zero_lt_succ _⟩ := Fin.ext hi
      rw [hidx]
      exact hQcomap
    | succ m ih =>
      intro hm
      obtain ⟨q, hq_step, hq_comap⟩ := ih (Nat.le_of_succ_le hm)
      have hlast_comap : (q (Fin.last m)).asIdeal.comap (algebraMap R S) =
          (p ⟨m, Nat.lt_succ_of_le (Nat.le_of_succ_le hm)⟩).asIdeal := by
        simpa [Fin.val_last] using hq_comap (Fin.last m)
      have hlast_le : (q (Fin.last m)).asIdeal.comap (algebraMap R S) ≤
          (p ⟨m + 1, Nat.lt_succ_of_le hm⟩).asIdeal := by
        rw [hlast_comap]
        have hlt : (⟨m, Nat.lt_succ_of_le (Nat.le_of_succ_le hm)⟩ : Fin (p.length + 1)) <
            ⟨m + 1, Nat.lt_succ_of_le hm⟩ := Nat.lt_succ_self m
        exact le_of_lt (p.strictMono hlt)
      obtain ⟨Q, hleQ, hQprime, hQcomap⟩ :=
        Ideal.exists_ideal_over_prime_of_isIntegral
          (p ⟨m + 1, Nat.lt_succ_of_le hm⟩).asIdeal (q (Fin.last m)).asIdeal hlast_le
      refine ⟨Fin.snoc q ⟨Q, hQprime⟩, ?_, ?_⟩
      · intro i
        refine Fin.lastCases ?_ ?_ i
        · have hc : (Fin.last m).castSucc = Fin.castSucc (Fin.last m) := rfl
          have hs : (Fin.last m).succ = Fin.last (m + 1) := Fin.succ_last m
          rw [hc, hs, Fin.snoc_castSucc, Fin.snoc_last]
          change (q (Fin.last m)).asIdeal < Q
          refine lt_of_le_of_ne hleQ fun heq => ?_
          have hcomap_eq : (p ⟨m, Nat.lt_succ_of_le (Nat.le_of_succ_le hm)⟩).asIdeal =
              (p ⟨m + 1, Nat.lt_succ_of_le hm⟩).asIdeal := by
            rw [← hlast_comap, heq, hQcomap]
          have hlt : (p ⟨m, Nat.lt_succ_of_le (Nat.le_of_succ_le hm)⟩).asIdeal <
              (p ⟨m + 1, Nat.lt_succ_of_le hm⟩).asIdeal :=
            p.strictMono (Nat.lt_succ_self m)
          exact (ne_of_lt hlt) hcomap_eq
        · intro j
          have hc : j.castSucc.castSucc = (j.castSucc).castSucc := rfl
          have hs : j.castSucc.succ = j.succ.castSucc := Fin.succ_castSucc j
          rw [hc, hs, Fin.snoc_castSucc, Fin.snoc_castSucc]
          exact hq_step j
      · intro i
        refine Fin.lastCases ?_ ?_ i
        · rw [Fin.snoc_last]
          simpa [Fin.val_last] using hQcomap
        · intro j
          rw [Fin.snoc_castSucc]
          simpa [Fin.val_castSucc] using hq_comap j
  obtain ⟨q, hq_step, _⟩ := hex p.length le_rfl
  let s : LTSeries (PrimeSpectrum S) :=
    { length := p.length
      toFun := q
      step := hq_step }
  exact le_iSup (fun t : LTSeries (PrimeSpectrum S) => (t.length : WithBot ℕ∞)) s

lemma ringKrullDim_eq_of_isIntegral_of_injective {R S : Type*} [CommRing R] [CommRing S]
    [Algebra R S] [Algebra.IsIntegral R S] (hinj : Function.Injective (algebraMap R S)) :
    ringKrullDim R = ringKrullDim S :=
  le_antisymm (ringKrullDim_ge_of_isIntegral_of_injective hinj) ringKrullDim_le_of_isIntegral

lemma ringKrullDim_eq_trdeg_of_finiteType {k A : Type*} [Field k] [CommRing A] [IsDomain A]
    [Algebra k A] [Algebra.FiniteType k A] :
    ∃ s : ℕ, ringKrullDim A = (s : ℕ) ∧ Algebra.trdeg k A = (s : Cardinal) := by
  obtain ⟨s, g, hginj, hgint⟩ := exists_integral_inj_algHom_of_fg k A
  let _ : Algebra (MvPolynomial (Fin s) k) A := g.toRingHom.toAlgebra
  have : Algebra.IsIntegral (MvPolynomial (Fin s) k) A := ⟨hgint⟩
  have hdim : ringKrullDim A = (s : ℕ) := by
    rw [← ringKrullDim_eq_of_isIntegral_of_injective (R := MvPolynomial (Fin s) k) (S := A) hginj]
    simpa using ringKrullDim_mvPolynomial_field k (Fin s)
  have hind : AlgebraicIndependent k (fun i : Fin s => g (MvPolynomial.X i)) := by
    rw [algebraicIndependent_iff_injective_aeval]
    have hcomp : MvPolynomial.aeval (fun i : Fin s => g (MvPolynomial.X i)) = g := by
      ext i
      simp
    rw [hcomp]
    exact hginj
  have hmem_range : Algebra.adjoin k (Set.range (fun i : Fin s => g (MvPolynomial.X i))) =
      g.range := by
    apply le_antisymm
    · rw [Algebra.adjoin_le_iff]
      rintro _ ⟨i, rfl⟩
      exact ⟨MvPolynomial.X i, rfl⟩
    · rintro _ ⟨p, rfl⟩
      induction p using MvPolynomial.induction_on with
      | C c =>
        change g (algebraMap k (MvPolynomial (Fin s) k) c) ∈ _
        rw [AlgHom.commutes]
        exact Subalgebra.algebraMap_mem _ c
      | add p q hp hq =>
        rw [map_add]
        exact add_mem hp hq
      | mul_X p i hp =>
        rw [map_mul]
        exact mul_mem hp (Algebra.subset_adjoin ⟨i, rfl⟩)
  have halg : Algebra.IsAlgebraic
      (Algebra.adjoin k (Set.range (fun i : Fin s => g (MvPolynomial.X i)))) A := by
    constructor
    intro x
    obtain ⟨P, hPmonic, hPx⟩ := hgint x
    let e : MvPolynomial (Fin s) k ≃ₐ[k]
        Algebra.adjoin k (Set.range (fun i : Fin s => g (MvPolynomial.X i))) :=
      (AlgEquiv.ofInjective g hginj).trans (Subalgebra.equivOfEq _ _ hmem_range.symm)
    refine ⟨P.map e.toRingHom, ?_, ?_⟩
    · intro h0
      have h0' : P.map e.toRingHom = (0 : Polynomial (MvPolynomial (Fin s) k)).map e.toRingHom := by
        simpa using h0
      exact hPmonic.ne_zero (Polynomial.map_injective e.toRingHom e.injective h0')
    · have h1 : Polynomial.aeval x (P.map e.toRingHom) = Polynomial.eval₂ g.toRingHom x P := by
        rw [Polynomial.aeval_def, Polynomial.eval₂_map]
        rfl
      rw [h1]
      exact hPx
  have hle1 : (s : Cardinal) ≤ Algebra.trdeg k A := by
    have h := AlgebraicIndependent.lift_cardinalMk_le_trdeg hind
    simpa using h
  have hle2 : Algebra.trdeg k A ≤ (s : Cardinal) := by
    have h := Algebra.IsAlgebraic.trdeg_le_cardinalMk
      (R := k) (A := A) (s := Set.range (fun i : Fin s => g (MvPolynomial.X i)))
    have hcard : Cardinal.mk (Set.range (fun i : Fin s => g (MvPolynomial.X i))) ≤ (s : Cardinal) := by
      have h1 := Cardinal.mk_range_le_lift (f := fun i : Fin s => g (MvPolynomial.X i))
      simpa using h1
    exact h.trans hcard
  exact ⟨s, hdim, le_antisymm hle2 hle1⟩

lemma trdeg_fractionRing_eq {k A : Type*} [Field k] [CommRing A] [IsDomain A] [Algebra k A] :
    Algebra.trdeg k (FractionRing A) = Algebra.trdeg k A := by
  have h0 : Algebra.trdeg A (FractionRing A) = 0 := by
    apply le_antisymm _ zero_le
    unfold Algebra.trdeg
    refine ciSup_le fun ⟨s, hs⟩ => ?_
    rw [nonpos_iff_eq_zero, Cardinal.mk_eq_zero_iff]
    refine ⟨fun ⟨x, hxs⟩ => ?_⟩
    obtain ⟨⟨a, b⟩, hx⟩ := IsLocalization.mk'_surjective (nonZeroDivisors A) x
    have hind_x : AlgebraicIndependent A (fun _ : Unit => x) :=
      hs.comp (fun _ => ⟨x, hxs⟩) (fun _ _ _ => rfl)
    have hpoly : MvPolynomial.aeval (fun _ : Unit => x)
        (MvPolynomial.C (b : A) * MvPolynomial.X () - MvPolynomial.C a) = 0 := by
      simp only [map_sub, map_mul, MvPolynomial.aeval_C, MvPolynomial.aeval_X]
      rw [← hx, IsLocalization.mk'_spec' (FractionRing A) a b, sub_self]
    have htriv := (algebraicIndependent_iff.mp hind_x)
      (MvPolynomial.C (b : A) * MvPolynomial.X () - MvPolynomial.C a) hpoly
    have hcoeff := congr_arg (fun p => MvPolynomial.coeff (Finsupp.single () 1) p) htriv
    rw [MvPolynomial.coeff_sub, MvPolynomial.coeff_C_mul, MvPolynomial.coeff_X, MvPolynomial.coeff_C,
      MvPolynomial.coeff_zero] at hcoeff
    have h0ne : (0 : Unit →₀ ℕ) ≠ Finsupp.single () 1 :=
      (Finsupp.single_ne_zero.mpr one_ne_zero).symm
    rw [if_pos rfl, if_neg h0ne, mul_one, sub_zero] at hcoeff
    exact nonZeroDivisors.ne_zero b.2 hcoeff
  have hadd := trdeg_add_eq k A (A := FractionRing A)
  rw [h0, add_zero] at hadd
  exact hadd.symm

lemma ringKrullDim_eq_of_subalgebra_fractionRing {k A : Type*} [Field k] [CommRing A] [IsDomain A]
    [Algebra k A] [Algebra.FiniteType k A] (B : Subalgebra A (FractionRing A))
    [Algebra.FiniteType k B] :
    ringKrullDim B = ringKrullDim A := by
  obtain ⟨sA, hdimA, htrA⟩ := ringKrullDim_eq_trdeg_of_finiteType (k := k) (A := A)
  obtain ⟨sB, hdimB, htrB⟩ := ringKrullDim_eq_trdeg_of_finiteType (k := k) (A := B)
  have hle1 : Algebra.trdeg k A ≤ Algebra.trdeg k B := by
    have hinj : Function.Injective (IsScalarTower.toAlgHom k A B) := by
      intro x y hxy
      have h1 : algebraMap A (FractionRing A) x = algebraMap A (FractionRing A) y :=
        congr_arg Subtype.val hxy
      exact IsFractionRing.injective A (FractionRing A) h1
    exact trdeg_le_of_injective (IsScalarTower.toAlgHom k A B) hinj
  have hle2 : Algebra.trdeg k B ≤ Algebra.trdeg k (FractionRing A) :=
    trdeg_le_of_injective (B.restrictScalars k).val Subtype.val_injective
  rw [trdeg_fractionRing_eq] at hle2
  have htrEq : Algebra.trdeg k B = Algebra.trdeg k A := le_antisymm hle2 hle1
  rw [htrB, htrA] at htrEq
  have hs : sB = sA := Nat.cast_injective htrEq
  rw [hdimB, hdimA, hs]

lemma height_add_ringKrullDim_quotient_le {A : Type*} [CommRing A] (P : Ideal A) [P.IsPrime] :
    (P.height : WithBot ℕ∞) + ringKrullDim (A ⧸ P) ≤ ringKrullDim A := by
  by_cases htop : P.height = ⊤
  · have hle : (P.height : WithBot ℕ∞) ≤ ringKrullDim A :=
      Ideal.height_le_ringKrullDim_of_isPrime
    rw [htop] at hle
    have hAtop : ringKrullDim A = ⊤ := top_unique hle
    rw [hAtop]
    exact le_top
  · have : P.FiniteHeight := ⟨Or.inr htop⟩
    obtain ⟨p, hp_last, hp_len⟩ := Ideal.exists_ltSeries_length_eq_height P
    unfold ringKrullDim Order.krullDim
    have hstep : ∀ q : LTSeries (PrimeSpectrum (A ⧸ P)),
        ((P.height : ℕ∞) : WithBot ℕ∞) + (q.length : WithBot ℕ∞) ≤
          ⨆ s : LTSeries (PrimeSpectrum A), (s.length : WithBot ℕ∞) := by
      intro q
      let q' : LTSeries (PrimeSpectrum A) :=
        { length := q.length
          toFun := fun i => PrimeSpectrum.comap (Ideal.Quotient.mk P) (q i)
          step := fun i => by
            have hlt := q.step i
            change (q i.castSucc).asIdeal.comap (Ideal.Quotient.mk P) <
              (q i.succ).asIdeal.comap (Ideal.Quotient.mk P)
            refine lt_of_le_of_ne (Ideal.comap_mono (le_of_lt hlt)) fun heq => ?_
            have hmap : (q i.castSucc).asIdeal = (q i.succ).asIdeal := by
              rw [← Ideal.map_comap_of_surjective _ Ideal.Quotient.mk_surjective (q i.castSucc).asIdeal,
                ← Ideal.map_comap_of_surjective _ Ideal.Quotient.mk_surjective (q i.succ).asIdeal, heq]
            exact (ne_of_lt hlt) hmap }
      have hP_le_q0 : p.last ≤ q'.head := by
        change p.last.asIdeal ≤ (q 0).asIdeal.comap (Ideal.Quotient.mk P)
        rw [hp_last]
        intro x hx
        show Ideal.Quotient.mk P x ∈ (q 0).asIdeal
        rw [Ideal.Quotient.eq_zero_iff_mem.mpr hx]
        exact (q 0).asIdeal.zero_mem
      have hp_len' : ((P.height : ℕ∞) : WithBot ℕ∞) = (p.length : WithBot ℕ∞) := by
        exact_mod_cast hp_len.symm
      by_cases heq : p.last = q'.head
      · let c := p.smash q' heq
        have hlen : c.length = p.length + q.length := rfl
        calc ((P.height : ℕ∞) : WithBot ℕ∞) + (q.length : WithBot ℕ∞)
            = (p.length : WithBot ℕ∞) + (q.length : WithBot ℕ∞) := by rw [hp_len']
          _ = (c.length : WithBot ℕ∞) := by rw [hlen]; norm_cast
          _ ≤ ⨆ s : LTSeries (PrimeSpectrum A), (s.length : WithBot ℕ∞) :=
              le_iSup (fun s : LTSeries (PrimeSpectrum A) => (s.length : WithBot ℕ∞)) c
      · have hlt : p.last < q'.head := lt_of_le_of_ne hP_le_q0 heq
        let c := p.append q' hlt
        have hlen : c.length = p.length + q.length + 1 := rfl
        calc ((P.height : ℕ∞) : WithBot ℕ∞) + (q.length : WithBot ℕ∞)
            = (p.length : WithBot ℕ∞) + (q.length : WithBot ℕ∞) := by rw [hp_len']
          _ ≤ (c.length : WithBot ℕ∞) := by
              rw [hlen]
              norm_cast
              omega
          _ ≤ ⨆ s : LTSeries (PrimeSpectrum A), (s.length : WithBot ℕ∞) :=
              le_iSup (fun s : LTSeries (PrimeSpectrum A) => (s.length : WithBot ℕ∞)) c
    cases hval : ⨆ q : LTSeries (PrimeSpectrum (A ⧸ P)), (q.length : WithBot ℕ∞) with
    | bot =>
      rw [WithBot.add_bot]
      exact bot_le
    | coe v =>
      cases hS : ⨆ s : LTSeries (PrimeSpectrum A), (s.length : WithBot ℕ∞) with
      | bot =>
        exfalso
        have hp0 : (p.length : WithBot ℕ∞) ≤ ⊥ :=
          hS ▸ le_iSup (fun s : LTSeries (PrimeSpectrum A) => (s.length : WithBot ℕ∞)) p
        exact absurd hp0 (by simp)
      | coe w =>
        cases w with
        | top => exact le_top
        | coe wn =>
          have hpn : p.length ≤ wn := by
            have hp' : (p.length : WithBot ℕ∞) ≤ ((wn : ℕ∞) : WithBot ℕ∞) := by
              rw [← hS]
              exact le_iSup (fun s : LTSeries (PrimeSpectrum A) => (s.length : WithBot ℕ∞)) p
            exact_mod_cast hp'
          have hv_le : v ≤ ((wn - p.length : ℕ) : ℕ∞) := by
            have hle' : (v : WithBot ℕ∞) ≤ (((wn - p.length : ℕ) : ℕ∞) : WithBot ℕ∞) := by
              rw [← hval]
              refine iSup_le fun q => ?_
              have hq := hstep q
              rw [hS, ← hp_len] at hq
              have hqn : p.length + q.length ≤ wn := by exact_mod_cast hq
              have : q.length ≤ wn - p.length := by omega
              exact_mod_cast this
            exact_mod_cast hle'
          have hadd_le : P.height + v ≤ (wn : ℕ∞) := by
            rw [← hp_len]
            calc (p.length : ℕ∞) + v
                ≤ (p.length : ℕ∞) + ((wn - p.length : ℕ) : ℕ∞) := add_le_add_right hv_le _
              _ = ((p.length + (wn - p.length) : ℕ) : ℕ∞) := by norm_cast
              _ = (wn : ℕ∞) := by congr 1; omega
          exact_mod_cast hadd_le

lemma height_ge_of_ltSeries {A : Type*} [CommRing A] (P : Ideal A) [P.IsPrime]
    (s : LTSeries (PrimeSpectrum A)) (hlast : s.last.asIdeal ≤ P) :
    (s.length : ℕ∞) ≤ P.height := by
  have h1 : (s.length : ℕ∞) ≤ Order.height s.last := by
    unfold Order.height
    exact le_iSup₂ (f := fun (t : LTSeries (PrimeSpectrum A)) (_ : t.last ≤ s.last) =>
      (t.length : ℕ∞)) s le_rfl
  have h2 : Order.height s.last = s.last.asIdeal.height :=
    (PrimeSpectrum.height_eq_orderHeight s.last).symm
  rw [h2] at h1
  exact h1.trans (Ideal.height_mono hlast)

end KrullTrdeg

/-! ### Section 2: Blow-up chart finiteness, Part (1a), Part (4), and Part (3a) -/

section GeneralBounds

lemma blowupChart_finiteType {k A : Type*} [Field k] [CommRing A] [IsDomain A]
    [Algebra k A] [Algebra.FiniteType k A] (I : Ideal A) (a : A) :
    Algebra.FiniteType k (blowupChart A I a) := by
  classical
  have : IsNoetherianRing A := Algebra.FiniteType.isNoetherianRing k A
  obtain ⟨s, hs⟩ := IsNoetherian.noetherian I
  have hgen : blowupChart A I a =
      Algebra.adjoin A
        (s.image (fun b : A => algebraMap A (FractionRing A) b /
          algebraMap A (FractionRing A) a) : Set (FractionRing A)) := by
    apply le_antisymm
    · rw [blowupChart, Algebra.adjoin_le_iff]
      rintro x ⟨b, hb, rfl⟩
      rw [← hs] at hb
      refine Submodule.span_induction ?_ ?_ ?_ ?_ hb
      · intro y hy
        exact Algebra.subset_adjoin (Finset.mem_coe.mpr (Finset.mem_image_of_mem _ hy))
      · simp [zero_div]
      · intro y z _ _ hy hz
        rw [map_add, add_div]
        exact add_mem hy hz
      · intro r y _ hy
        rw [smul_eq_mul, map_mul, mul_div_assoc]
        exact mul_mem (Subalgebra.algebraMap_mem _ r) hy
    · rw [Algebra.adjoin_le_iff]
      rintro x hx
      rw [Finset.mem_coe, Finset.mem_image] at hx
      obtain ⟨b, hb, rfl⟩ := hx
      exact Algebra.subset_adjoin ⟨b, hs ▸ Ideal.subset_span hb, rfl⟩
  have hftA : Algebra.FiniteType A (blowupChart A I a) := by
    rw [hgen]
    exact Algebra.FiniteType.adjoin_of_finite (Finset.finite_toSet _)
  exact Algebra.FiniteType.trans (R := k) (S := A) (A := blowupChart A I a) inferInstance hftA

lemma chartFiberDim_le_zero_of_not_le {A : Type*} [CommRing A] [IsDomain A]
    (I m : Ideal A) [m.IsMaximal] {a : A} (_haI : a ∈ I) (ha0 : a ≠ 0) (hnot : ¬ I ≤ m) :
    chartFiberDim A I m a ≤ (0 : WithBot ℕ∞) := by
  set B := blowupChart A I a
  set J := Ideal.map (algebraMap A B) m
  by_cases ham : a ∈ m
  · obtain ⟨b, hbI, hbm⟩ := SetLike.not_le_iff_exists.mp hnot
    have hba : algebraMap A (FractionRing A) b / algebraMap A (FractionRing A) a ∈ B :=
      Algebra.subset_adjoin ⟨b, hbI, rfl⟩
    have hmul : algebraMap A B a * ⟨_, hba⟩ = algebraMap A B b := by
      apply Subtype.ext
      change algebraMap A (FractionRing A) a *
        (algebraMap A (FractionRing A) b / algebraMap A (FractionRing A) a) =
        algebraMap A (FractionRing A) b
      have ha_ne : algebraMap A (FractionRing A) a ≠ 0 := by
        intro h
        exact ha0 (IsFractionRing.injective A (FractionRing A) (by simpa using h))
      exact mul_div_cancel₀ _ ha_ne
    have hbJ : algebraMap A B b ∈ J := by
      rw [← hmul]
      exact J.mul_mem_right _ (Ideal.mem_map_of_mem _ ham)
    have hsup : m ⊔ Ideal.span {b} = ⊤ := by
      by_contra hne
      have hle : m = m ⊔ Ideal.span {b} := Ideal.IsMaximal.eq_of_le ‹m.IsMaximal› hne le_sup_left
      exact hbm (hle ▸ (le_sup_right : Ideal.span {b} ≤ m ⊔ Ideal.span {b}) (Ideal.subset_span rfl))
    have h1 : (1 : B) ∈ J := by
      have hmem : (1 : A) ∈ m ⊔ Ideal.span {b} := hsup ▸ Submodule.mem_top
      rw [Submodule.mem_sup] at hmem
      obtain ⟨y, hy, z, hz, hyz⟩ := hmem
      rw [Ideal.mem_span_singleton] at hz
      obtain ⟨c, rfl⟩ := hz
      have h1' : algebraMap A B (y + b * c) = 1 := by rw [hyz, map_one]
      rw [← h1', map_add, map_mul]
      exact J.add_mem (Ideal.mem_map_of_mem _ hy) (J.mul_mem_right _ hbJ)
    have hJtop : J = ⊤ := Ideal.eq_top_of_isUnit_mem J h1 isUnit_one
    have : Subsingleton (B ⧸ J) := by
      rw [hJtop]
      exact Ideal.Quotient.subsingleton_iff.mpr rfl
    rw [chartFiberDim, ringKrullDim_eq_bot_of_subsingleton]
    exact bot_le
  · have hsup : Ideal.span {a} ⊔ m = ⊤ := by
      by_contra hne
      have hle : m = Ideal.span {a} ⊔ m := Ideal.IsMaximal.eq_of_le ‹m.IsMaximal› hne le_sup_right
      exact ham (hle ▸ (le_sup_left : Ideal.span {a} ≤ Ideal.span {a} ⊔ m) (Ideal.subset_span rfl))
    have h1 : (1 : A) ∈ Ideal.span {a} ⊔ m := hsup ▸ Submodule.mem_top
    rw [Submodule.mem_sup] at h1
    obtain ⟨z, hz, y, hy, hzy⟩ := h1
    rw [Ideal.mem_span_singleton] at hz
    obtain ⟨u, rfl⟩ := hz
    have hsurj : Function.Surjective ((Ideal.Quotient.mk J).comp (algebraMap A B)) := by
      intro q
      obtain ⟨⟨x, hx⟩, rfl⟩ := Ideal.Quotient.mk_surjective q
      have hmem : ∀ (z : FractionRing A) (hz : z ∈ B),
          ∃ r : A, Ideal.Quotient.mk J ⟨z, hz⟩ = Ideal.Quotient.mk J (algebraMap A B r) := by
        intro z hz
        induction hz using Algebra.adjoin_induction with
        | mem w hw =>
          obtain ⟨b, hbI, rfl⟩ := hw
          refine ⟨u * b, ?_⟩
          rw [Ideal.Quotient.eq]
          have ha_ne : algebraMap A (FractionRing A) a ≠ 0 := by
            intro h
            exact ha0 (IsFractionRing.injective A (FractionRing A) (by simpa using h))
          have hsub : (⟨algebraMap A (FractionRing A) b / algebraMap A (FractionRing A) a,
              Algebra.subset_adjoin ⟨b, hbI, rfl⟩⟩ : B) - algebraMap A B (u * b) =
              algebraMap A B y * ⟨algebraMap A (FractionRing A) b / algebraMap A (FractionRing A) a,
                Algebra.subset_adjoin ⟨b, hbI, rfl⟩⟩ := by
            apply Subtype.ext
            change algebraMap A (FractionRing A) b / algebraMap A (FractionRing A) a -
              algebraMap A (FractionRing A) (u * b) =
              algebraMap A (FractionRing A) y *
                (algebraMap A (FractionRing A) b / algebraMap A (FractionRing A) a)
            have hzy' : algebraMap A (FractionRing A) a * algebraMap A (FractionRing A) u +
                algebraMap A (FractionRing A) y = 1 := by
              rw [← map_mul, ← map_add, hzy, map_one]
            field_simp [ha_ne]
            have h1' : algebraMap A (FractionRing A) y =
                1 - algebraMap A (FractionRing A) a * algebraMap A (FractionRing A) u :=
              eq_sub_of_add_eq' hzy'
            rw [h1', map_mul]
            ring
          rw [hsub]
          exact J.mul_mem_right _ (Ideal.mem_map_of_mem _ hy)
        | algebraMap r =>
          exact ⟨r, rfl⟩
        | add x₁ x₂ hx₁ hx₂ ih₁ ih₂ =>
          obtain ⟨r₁, hr₁⟩ := ih₁
          obtain ⟨r₂, hr₂⟩ := ih₂
          refine ⟨r₁ + r₂, ?_⟩
          change Ideal.Quotient.mk J (⟨x₁, hx₁⟩ + ⟨x₂, hx₂⟩) = _
          rw [map_add, hr₁, hr₂, ← map_add, ← map_add]
        | mul x₁ x₂ hx₁ hx₂ ih₁ ih₂ =>
          obtain ⟨r₁, hr₁⟩ := ih₁
          obtain ⟨r₂, hr₂⟩ := ih₂
          refine ⟨r₁ * r₂, ?_⟩
          change Ideal.Quotient.mk J (⟨x₁, hx₁⟩ * ⟨x₂, hx₂⟩) = _
          rw [map_mul, hr₁, hr₂, ← map_mul, ← map_mul]
      obtain ⟨r, hr⟩ := hmem x hx
      exact ⟨r, hr.symm⟩
    let f : A ⧸ m →+* B ⧸ J :=
      Ideal.Quotient.lift m ((Ideal.Quotient.mk J).comp (algebraMap A B)) fun x hx => by
        simp only [RingHom.comp_apply, Ideal.Quotient.eq_zero_iff_mem]
        exact Ideal.mem_map_of_mem _ hx
    have hf_surj : Function.Surjective f := by
      intro q
      obtain ⟨r, hr⟩ := hsurj q
      exact ⟨Ideal.Quotient.mk m r, hr⟩
    let _ : Field (A ⧸ m) := Ideal.Quotient.field m
    calc chartFiberDim A I m a
        = ringKrullDim (B ⧸ J) := rfl
      _ ≤ ringKrullDim (A ⧸ m) := ringKrullDim_le_of_surjective f hf_surj
      _ = 0 := ringKrullDim_field (A ⧸ m)

lemma part1a_main {k A : Type*} [Field k] [CommRing A] [IsDomain A]
    [Algebra k A] [Algebra.FiniteType k A] (d : ℕ) (hdim : ringKrullDim A = (d : ℕ))
    (I : Ideal A) (hI : I.IsPrime) (hI0 : I ≠ ⊥) :
    maxBlowupFiberDim A I ≤ ((d - 1 : ℕ) : WithBot ℕ∞) := by
  have hd_pos : 1 ≤ d := by
    by_contra hd0
    push Not at hd0
    have hd_eq : d = 0 := Nat.lt_one_iff.mp hd0
    rw [hd_eq] at hdim
    have : Ring.KrullDimLE 0 A := Ring.krullDimLE_iff.mpr (by simpa using hdim.le)
    have hbot_max : (⊥ : Ideal A).IsMaximal :=
      Ideal.isMaximal_of_isPrime (⊥ : Ideal A)
    have hbot_eq : (⊥ : Ideal A) = I :=
      hbot_max.eq_of_le hI.ne_top bot_le
    exact hI0 hbot_eq.symm
  unfold maxBlowupFiberDim blowupFiberDim
  refine iSup₂_le fun m hm => ?_
  have : m.IsMaximal := hm
  refine iSup_le fun a => iSup_le fun haI => iSup_le fun ha0 => ?_
  by_cases hIm : I ≤ m
  · set B := blowupChart A I a
    have : Algebra.FiniteType k B := blowupChart_finiteType (k := k) I a
    have hdimB : ringKrullDim B = (d : ℕ) := by
      rw [ringKrullDim_eq_of_subalgebra_fractionRing (k := k) B, hdim]
    have haB_nz : algebraMap A B a ∈ nonZeroDivisors B := by
      rw [mem_nonZeroDivisors_iff_ne_zero]
      intro h
      have h' : algebraMap A (FractionRing A) a = 0 := congr_arg Subtype.val h
      exact ha0 (IsFractionRing.injective A (FractionRing A) (by simpa using h'))
    have haB_mem : algebraMap A B a ∈ Ideal.map (algebraMap A B) m :=
      Ideal.mem_map_of_mem _ (hIm haI)
    have hle_span : Ideal.span {algebraMap A B a} ≤ Ideal.map (algebraMap A B) m :=
      Ideal.span_le.mpr (Set.singleton_subset_iff.mpr haB_mem)
    have hquot_le : ringKrullDim (B ⧸ Ideal.map (algebraMap A B) m) ≤
        ringKrullDim (B ⧸ Ideal.span {algebraMap A B a}) :=
      ringKrullDim_le_of_surjective
        (Ideal.Quotient.factor hle_span) (Ideal.Quotient.factor_surjective hle_span)
    have hsucc : ringKrullDim (B ⧸ Ideal.span {algebraMap A B a}) + 1 ≤ ringKrullDim B :=
      ringKrullDim_quotient_succ_le_of_nonZeroDivisor haB_nz
    have h1 : chartFiberDim A I m a + 1 ≤ (d : WithBot ℕ∞) := by
      calc chartFiberDim A I m a + 1
          ≤ ringKrullDim (B ⧸ Ideal.span {algebraMap A B a}) + 1 := add_le_add_left hquot_le 1
        _ ≤ ringKrullDim B := hsucc
        _ = (d : WithBot ℕ∞) := by simpa using hdimB
    cases hval : chartFiberDim A I m a with
    | bot => exact bot_le
    | coe v =>
      rw [hval] at h1
      have hv : v + 1 ≤ (d : ℕ∞) := by exact_mod_cast h1
      have hv_le : v ≤ ((d - 1 : ℕ) : ℕ∞) := by
        cases v with
        | top => simp at hv
        | coe n =>
          have hn : n + 1 ≤ d := by exact_mod_cast hv
          have : n ≤ d - 1 := by omega
          exact_mod_cast this
      exact WithBot.coe_le_coe.mpr hv_le
  · calc chartFiberDim A I m a
        ≤ (0 : WithBot ℕ∞) := chartFiberDim_le_zero_of_not_le I m haI ha0 hIm
      _ ≤ ((d - 1 : ℕ) : WithBot ℕ∞) := by exact_mod_cast Nat.zero_le (d - 1)

lemma part4_bound {A : Type*} [CommRing A] [IsDomain A]
    (I m : Ideal A) (hm : m.IsMaximal) (r : ℕ) (hloc : IsLocallyGeneratedBy A I m r) :
    blowupFiberDim A I m ≤ ((r - 1 : ℕ) : WithBot ℕ∞) := by
  classical
  have : m.IsMaximal := hm
  obtain ⟨s, hscard, hsI, hgen⟩ := hloc
  unfold blowupFiberDim
  refine iSup_le fun a => iSup_le fun haI => iSup_le fun ha0 => ?_
  set B := blowupChart A I a
  set J := Ideal.map (algebraMap A B) m
  let _ : Field (A ⧸ m) := Ideal.Quotient.field m
  let φ : A ⧸ m →+* B ⧸ J :=
    Ideal.Quotient.lift m ((Ideal.Quotient.mk J).comp (algebraMap A B)) fun x hx => by
      simp only [RingHom.comp_apply, Ideal.Quotient.eq_zero_iff_mem]
      exact Ideal.mem_map_of_mem _ hx
  let _ : Algebra (A ⧸ m) (B ⧸ J) :=
    { smul := fun c x => φ c * x
      algebraMap := φ
      commutes' := fun c x => mul_comm (φ c) x
      smul_def' := fun _ _ => rfl }
  by_cases hsub : Subsingleton (B ⧸ J)
  · rw [chartFiberDim, ringKrullDim_eq_bot_of_subsingleton]
    exact bot_le
  · have hnt : Nontrivial (B ⧸ J) := not_subsingleton_iff_nontrivial.mp hsub
    have ha_ne : algebraMap A (FractionRing A) a ≠ 0 := by
      intro h
      exact ha0 (IsFractionRing.injective A (FractionRing A) (by simpa using h))
    let genElem (g : s) : B ⧸ J :=
      Ideal.Quotient.mk J
        ⟨algebraMap A (FractionRing A) g.1 / algebraMap A (FractionRing A) a,
          Algebra.subset_adjoin ⟨g.1, hsI g.2, rfl⟩⟩
    have hexpr' : ∀ b (hb : b ∈ I), ∃ c : s → A ⧸ m,
        Ideal.Quotient.mk J ⟨algebraMap A (FractionRing A) b / algebraMap A (FractionRing A) a,
          Algebra.subset_adjoin ⟨b, hb, rfl⟩⟩ =
        ∑ g : s, algebraMap (A ⧸ m) (B ⧸ J) (c g) * genElem g := by
      intro b hb
      obtain ⟨u, hum, hub⟩ := hgen b hb
      rw [Submodule.mem_span_finset] at hub
      obtain ⟨d, _, hd_sum⟩ := hub
      have hu_ne : Ideal.Quotient.mk m u ≠ 0 := by
        rw [Ne, Ideal.Quotient.eq_zero_iff_mem]
        exact hum
      refine ⟨fun g => (Ideal.Quotient.mk m u)⁻¹ * Ideal.Quotient.mk m (d g.1), ?_⟩
      have hmul_eq : algebraMap (A ⧸ m) (B ⧸ J) (Ideal.Quotient.mk m u) *
          Ideal.Quotient.mk J ⟨algebraMap A (FractionRing A) b / algebraMap A (FractionRing A) a,
            Algebra.subset_adjoin ⟨b, hb, rfl⟩⟩ =
          ∑ g : s, algebraMap (A ⧸ m) (B ⧸ J) (Ideal.Quotient.mk m (d g.1)) * genElem g := by
        have hLHS : algebraMap (A ⧸ m) (B ⧸ J) (Ideal.Quotient.mk m u) =
            Ideal.Quotient.mk J (algebraMap A B u) := rfl
        rw [hLHS, ← map_mul]
        have hRHS : ∑ g : s, algebraMap (A ⧸ m) (B ⧸ J) (Ideal.Quotient.mk m (d g.1)) *
            genElem g =
            Ideal.Quotient.mk J (∑ g : s, algebraMap A B (d g.1) *
              ⟨algebraMap A (FractionRing A) g.1 / algebraMap A (FractionRing A) a,
                Algebra.subset_adjoin ⟨g.1, hsI g.2, rfl⟩⟩) := by
          rw [map_sum]
          refine Finset.sum_congr rfl fun g _ => ?_
          rw [map_mul]
          rfl
        rw [hRHS]
        congr 1
        apply Subtype.ext
        have hval : (∑ g : s, algebraMap A B (d g.1) *
            ⟨algebraMap A (FractionRing A) g.1 / algebraMap A (FractionRing A) a,
              Algebra.subset_adjoin ⟨g.1, hsI g.2, rfl⟩⟩ : B).1 =
            ∑ g ∈ s, algebraMap A (FractionRing A) (d g) *
              (algebraMap A (FractionRing A) g / algebraMap A (FractionRing A) a) := by
          rw [AddSubmonoidClass.coe_finsetSum]
          simpa using (Finset.sum_attach s (fun g => algebraMap A (FractionRing A) (d g) *
            (algebraMap A (FractionRing A) g / algebraMap A (FractionRing A) a)))
        change algebraMap A (FractionRing A) u *
            (algebraMap A (FractionRing A) b / algebraMap A (FractionRing A) a) = _
        rw [hval, ← mul_div_assoc, ← map_mul, ← hd_sum]
        have hsum_eq : ∑ i ∈ s, d i • i = ∑ i ∈ s, d i * i := rfl
        rw [hsum_eq, map_sum, div_eq_mul_inv, Finset.sum_mul]
        refine Finset.sum_congr rfl fun g _ => ?_
        rw [map_mul, mul_assoc, ← div_eq_mul_inv]
      have hinv : algebraMap (A ⧸ m) (B ⧸ J) (Ideal.Quotient.mk m u)⁻¹ *
          algebraMap (A ⧸ m) (B ⧸ J) (Ideal.Quotient.mk m u) = 1 := by
        rw [← map_mul, inv_mul_cancel₀ hu_ne, map_one]
      calc Ideal.Quotient.mk J ⟨algebraMap A (FractionRing A) b / algebraMap A (FractionRing A) a,
              Algebra.subset_adjoin ⟨b, hb, rfl⟩⟩
          = 1 * _ := (one_mul _).symm
        _ = algebraMap (A ⧸ m) (B ⧸ J) (Ideal.Quotient.mk m u)⁻¹ *
              (algebraMap (A ⧸ m) (B ⧸ J) (Ideal.Quotient.mk m u) * _) := by
            rw [← mul_assoc, hinv]
        _ = algebraMap (A ⧸ m) (B ⧸ J) (Ideal.Quotient.mk m u)⁻¹ *
              ∑ g : s, algebraMap (A ⧸ m) (B ⧸ J) (Ideal.Quotient.mk m (d g.1)) * genElem g := by
            rw [hmul_eq]
        _ = ∑ g : s, algebraMap (A ⧸ m) (B ⧸ J)
              ((Ideal.Quotient.mk m u)⁻¹ * Ideal.Quotient.mk m (d g.1)) * genElem g := by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun g _ => ?_
            rw [map_mul, mul_assoc]
    obtain ⟨c0, hc0⟩ := hexpr' a haI
    have ha_div_a : (⟨algebraMap A (FractionRing A) a / algebraMap A (FractionRing A) a,
        Algebra.subset_adjoin ⟨a, haI, rfl⟩⟩ : B) = 1 := by
      apply Subtype.ext
      exact div_self ha_ne
    rw [ha_div_a, map_one] at hc0
    have hex_g0 : ∃ g0 : s, c0 g0 ≠ 0 := by
      by_contra hall
      push Not at hall
      have hzero : (1 : B ⧸ J) = 0 := by
        rw [hc0]
        exact Finset.sum_eq_zero fun g _ => by rw [hall g, map_zero, zero_mul]
      exact one_ne_zero hzero
    obtain ⟨g0, hg0⟩ := hex_g0
    let ι := { g : s // g ≠ g0 }
    let evalMap : MvPolynomial ι (A ⧸ m) →ₐ[A ⧸ m] (B ⧸ J) :=
      MvPolynomial.aeval (fun g : ι => genElem g.1)
    have hg0_in_range : genElem g0 ∈ evalMap.range := by
      have hsum_split : (1 : B ⧸ J) = algebraMap (A ⧸ m) (B ⧸ J) (c0 g0) * genElem g0 +
          ∑ g ∈ Finset.univ.erase g0, algebraMap (A ⧸ m) (B ⧸ J) (c0 g) * genElem g := by
        rw [hc0, ← Finset.add_sum_erase _ _ (Finset.mem_univ g0)]
      have hsolve : genElem g0 = algebraMap (A ⧸ m) (B ⧸ J) (c0 g0)⁻¹ *
          (1 - ∑ g ∈ Finset.univ.erase g0, algebraMap (A ⧸ m) (B ⧸ J) (c0 g) * genElem g) := by
        have h1 : algebraMap (A ⧸ m) (B ⧸ J) (c0 g0) * genElem g0 =
            1 - ∑ g ∈ Finset.univ.erase g0, algebraMap (A ⧸ m) (B ⧸ J) (c0 g) * genElem g :=
          eq_sub_of_add_eq hsum_split.symm
        rw [← h1, ← mul_assoc, ← map_mul, inv_mul_cancel₀ hg0, map_one, one_mul]
      rw [hsolve]
      refine mul_mem (Subalgebra.algebraMap_mem _ _) (sub_mem (one_mem _) ?_)
      refine sum_mem fun g hg => mul_mem (Subalgebra.algebraMap_mem _ _) ?_
      have hgne : g ≠ g0 := (Finset.mem_erase.mp hg).1
      exact ⟨MvPolynomial.X ⟨g, hgne⟩, by simp [evalMap]⟩
    have hgen_in_range : ∀ g : s, genElem g ∈ evalMap.range := by
      intro g
      by_cases h : g = g0
      · exact h ▸ hg0_in_range
      · exact ⟨MvPolynomial.X ⟨g, h⟩, by simp [evalMap]⟩
    have heval_surj : Function.Surjective evalMap := by
      intro q
      obtain ⟨⟨x, hx⟩, rfl⟩ := Ideal.Quotient.mk_surjective q
      suffices Ideal.Quotient.mk J ⟨x, hx⟩ ∈ evalMap.range by
        obtain ⟨P, hP⟩ := this
        exact ⟨P, hP⟩
      induction hx using Algebra.adjoin_induction with
      | mem w hw =>
        obtain ⟨b, hbI, rfl⟩ := hw
        obtain ⟨c, hc⟩ := hexpr' b hbI
        rw [hc]
        exact sum_mem fun g _ => mul_mem (Subalgebra.algebraMap_mem _ _) (hgen_in_range g)
      | algebraMap r0 =>
        change Ideal.Quotient.mk J (algebraMap A B r0) ∈ evalMap.range
        have hmem : Ideal.Quotient.mk J (algebraMap A B r0) =
            algebraMap (A ⧸ m) (B ⧸ J) (Ideal.Quotient.mk m r0) := rfl
        rw [hmem]
        exact Subalgebra.algebraMap_mem _ _
      | add x₁ x₂ hx₁ hx₂ ih₁ ih₂ =>
        exact add_mem ih₁ ih₂
      | mul x₁ x₂ hx₁ hx₂ ih₁ ih₂ =>
        exact mul_mem ih₁ ih₂
    have hcard_ι : Nat.card ι ≤ r - 1 := by
      have h1 : Fintype.card ι = s.card - 1 := by
        have h1' : Fintype.card {g : s // g = g0} = 1 := Fintype.card_unique
        rw [Fintype.card_subtype_compl, h1', Fintype.card_coe]
      rw [Nat.card_eq_fintype_card, h1]
      omega
    calc chartFiberDim A I m a
        = ringKrullDim (B ⧸ J) := rfl
      _ ≤ ringKrullDim (MvPolynomial ι (A ⧸ m)) :=
          ringKrullDim_le_of_surjective evalMap.toRingHom heval_surj
      _ = (Nat.card ι : ℕ) := ringKrullDim_mvPolynomial_field (A ⧸ m) ι
      _ ≤ ((r - 1 : ℕ) : WithBot ℕ∞) := by exact_mod_cast hcard_ι

lemma part4_main {A : Type*} [CommRing A] [IsDomain A]
    (I m : Ideal A) (hm : m.IsMaximal) (r : ℕ) :
    (IsLocallyGeneratedBy A I m r →
      blowupFiberDim A I m ≤ ((r - 1 : ℕ) : WithBot ℕ∞)) ∧
    (((r : ℕ) : WithBot ℕ∞) ≤ blowupFiberDim A I m →
      ¬ IsLocallyGeneratedBy A I m r) := by
  refine ⟨part4_bound I m hm r, fun hge hloc => ?_⟩
  cases r with
  | zero =>
    obtain ⟨s, hscard, _, hgen⟩ := hloc
    have hs0 : s = ∅ := Finset.card_eq_zero.mp (Nat.le_zero.mp hscard)
    have hIbot : I = ⊥ := by
      ext b
      simp only [Ideal.mem_bot]
      refine ⟨fun hb => ?_, fun hb => hb.symm ▸ I.zero_mem⟩
      obtain ⟨u, hum, hub⟩ := hgen b hb
      rw [hs0, Finset.coe_empty, Ideal.span_empty, Ideal.mem_bot] at hub
      have hu0 : u ≠ 0 := fun h => hum (h.symm ▸ m.zero_mem)
      exact (mul_eq_zero.mp hub).resolve_left hu0
    have hbot : blowupFiberDim A I m = ⊥ := by
      unfold blowupFiberDim
      rw [iSup_eq_bot]
      intro a
      rw [iSup_eq_bot]
      intro haI
      rw [iSup_eq_bot]
      intro ha0
      exfalso
      rw [hIbot, Ideal.mem_bot] at haI
      exact ha0 haI
    rw [hbot] at hge
    exact absurd hge (by simp)
  | succ r' =>
    have hle := part4_bound I m hm (r' + 1) hloc
    have hcontra : (((r' + 1 : ℕ) : WithBot ℕ∞)) ≤ ((r' : ℕ) : WithBot ℕ∞) :=
      le_trans hge (by simpa using hle)
    have hnat : r' + 1 ≤ r' := by exact_mod_cast hcontra
    omega

lemma part3a_main {A : Type*} [CommRing A] [IsDomain A] [UniqueFactorizationMonoid A]
    (I : Ideal A) (hI : I.IsPrime) (hht : I.height = 1) :
    maxBlowupFiberDim A I ≤ (0 : WithBot ℕ∞) := by
  have hI0 : I ≠ ⊥ := Ideal.ne_bot_of_height_eq_one hht
  obtain ⟨x, hxI, hx0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hI0
  obtain ⟨p, hp_prime, hpI⟩ : ∃ p : A, Prime p ∧ p ∈ I := by
    obtain ⟨f, hf_prime, hf_prod⟩ := UniqueFactorizationMonoid.exists_prime_factors x hx0
    have hprodI : f.prod ∈ I := by
      obtain ⟨u, hu⟩ := hf_prod
      have : f.prod = x * (u⁻¹ : Aˣ) := by
        rw [← hu, mul_assoc, Units.mul_inv, mul_one]
      rw [this]
      exact I.mul_mem_right _ hxI
    have hex : ∃ p ∈ f, p ∈ I := by
      clear hf_prod hx0 hxI
      induction f using Multiset.induction_on with
      | empty =>
        exfalso
        exact hI.ne_top (Ideal.eq_top_of_isUnit_mem I hprodI isUnit_one)
      | cons a s ih =>
        rw [Multiset.prod_cons] at hprodI
        rcases hI.mem_or_mem hprodI with ha | hs
        · exact ⟨a, Multiset.mem_cons_self a s, ha⟩
        · obtain ⟨p, hp, hpI⟩ := ih (fun q hq => hf_prime q (Multiset.mem_cons_of_mem hq)) hs
          exact ⟨p, Multiset.mem_cons_of_mem hp, hpI⟩
    obtain ⟨p, hpf, hpI⟩ := hex
    exact ⟨p, hf_prime p hpf, hpI⟩
  have hspan_prime : (Ideal.span {p}).IsPrime :=
    (Ideal.span_singleton_prime hp_prime.ne_zero).mpr hp_prime
  have hspan_le : Ideal.span {p} ≤ I := Ideal.span_le.mpr (Set.singleton_subset_iff.mpr hpI)
  have hspan_eq : Ideal.span {p} = I := by
    by_contra hne
    have hlt : Ideal.span {p} < I := lt_of_le_of_ne hspan_le hne
    have hbot_lt : (⊥ : Ideal A) < Ideal.span {p} := by
      rw [bot_lt_iff_ne_bot, Ne, Ideal.span_singleton_eq_bot]
      exact hp_prime.ne_zero
    let s : LTSeries (PrimeSpectrum A) :=
      { length := 2
        toFun := ![⟨⊥, Ideal.isPrime_bot⟩, ⟨Ideal.span {p}, hspan_prime⟩, ⟨I, hI⟩]
        step := fun i => by fin_cases i <;> assumption }
    have h2 : (2 : ℕ∞) ≤ I.height := height_ge_of_ltSeries I s le_rfl
    rw [hht] at h2
    exact absurd h2 (by decide)
  unfold maxBlowupFiberDim
  refine iSup₂_le fun m hm => ?_
  have hloc : IsLocallyGeneratedBy A I m 1 := by
    refine ⟨{p}, by simp, ?_, fun b hb => ⟨1, fun h1 => hm.ne_top (Ideal.eq_top_of_isUnit_mem m h1 isUnit_one), ?_⟩⟩
    · simp [hpI]
    · rw [one_mul, Finset.coe_singleton, hspan_eq]
      exact hb
  simpa using part4_bound I m hm 1 hloc

end GeneralBounds

/-! ### Section 3: Lifting homomorphisms to blow-up charts and Part (1b) sharpness -/

section ChartLift

lemma exists_blowupChart_hom {A R : Type*} [CommRing A] [IsDomain A] [CommRing R] [IsDomain R]
    (I : Ideal A) (a : A) (ha0 : a ≠ 0) (σ : A →+* R) (hσa : σ a ≠ 0)
    (hdiv : ∀ b ∈ I, σ a ∣ σ b) :
    ∃ ψ : blowupChart A I a →+* R,
      (∀ r : A, ψ (algebraMap A (blowupChart A I a) r) = σ r) ∧
      (∀ (b : A) (hb : b ∈ I),
        σ a * ψ ⟨algebraMap A (FractionRing A) b / algebraMap A (FractionRing A) a,
          Algebra.subset_adjoin ⟨b, hb, rfl⟩⟩ = σ b) := by
  have haF : algebraMap A (FractionRing A) a ≠ 0 := by
    intro h
    exact ha0 (IsFractionRing.injective A (FractionRing A) (by simpa using h))
  let HasVal (x : FractionRing A) (r : R) : Prop :=
    ∃ (n : ℕ) (c : A),
      x = algebraMap A (FractionRing A) c / (algebraMap A (FractionRing A) a) ^ n ∧
      σ c = (σ a) ^ n * r
  have huniq : ∀ x r₁ r₂, HasVal x r₁ → HasVal x r₂ → r₁ = r₂ := by
    rintro x r₁ r₂ ⟨n₁, c₁, hx₁, hσ₁⟩ ⟨n₂, c₂, hx₂, hσ₂⟩
    have heqF : algebraMap A (FractionRing A) c₁ / (algebraMap A (FractionRing A) a) ^ n₁ =
        algebraMap A (FractionRing A) c₂ / (algebraMap A (FractionRing A) a) ^ n₂ :=
      hx₁.symm.trans hx₂
    have hmulF : algebraMap A (FractionRing A) (c₁ * a ^ n₂) =
        algebraMap A (FractionRing A) (c₂ * a ^ n₁) := by
      simp only [map_mul, map_pow]
      have h1 : (algebraMap A (FractionRing A) a) ^ n₁ ≠ 0 := pow_ne_zero n₁ haF
      have h2 : (algebraMap A (FractionRing A) a) ^ n₂ ≠ 0 := pow_ne_zero n₂ haF
      exact (div_eq_div_iff h1 h2).mp heqF
    have hmulA : c₁ * a ^ n₂ = c₂ * a ^ n₁ :=
      IsFractionRing.injective A (FractionRing A) hmulF
    have hmulR : σ (c₁ * a ^ n₂) = σ (c₂ * a ^ n₁) := congr_arg σ hmulA
    simp only [map_mul, map_pow, hσ₁, hσ₂] at hmulR
    have hpow : (σ a) ^ (n₁ + n₂) * r₁ = (σ a) ^ (n₁ + n₂) * r₂ := by
      calc (σ a) ^ (n₁ + n₂) * r₁
          = (σ a) ^ n₁ * r₁ * (σ a) ^ n₂ := by rw [pow_add]; ring
        _ = (σ a) ^ n₂ * r₂ * (σ a) ^ n₁ := hmulR
        _ = (σ a) ^ (n₁ + n₂) * r₂ := by rw [pow_add]; ring
    exact mul_left_cancel₀ (pow_ne_zero (n₁ + n₂) hσa) hpow
  have hex : ∀ x ∈ blowupChart A I a, ∃ r : R, HasVal x r := by
    intro x hx
    induction hx using Algebra.adjoin_induction with
    | mem w hw =>
      obtain ⟨b, hbI, rfl⟩ := hw
      obtain ⟨r, hr⟩ := hdiv b hbI
      exact ⟨r, 1, b, by simp, by simpa using hr⟩
    | algebraMap c =>
      exact ⟨σ c, 0, c, by simp, by simp⟩
    | add x₁ x₂ _ _ ih₁ ih₂ =>
      obtain ⟨r₁, n₁, c₁, hx₁, hσ₁⟩ := ih₁
      obtain ⟨r₂, n₂, c₂, hx₂, hσ₂⟩ := ih₂
      refine ⟨r₁ + r₂, n₁ + n₂, c₁ * a ^ n₂ + c₂ * a ^ n₁, ?_, ?_⟩
      · rw [hx₁, hx₂, map_add, map_mul, map_mul, map_pow, map_pow, pow_add]
        have h1 : (algebraMap A (FractionRing A) a) ^ n₁ ≠ 0 := pow_ne_zero n₁ haF
        have h2 : (algebraMap A (FractionRing A) a) ^ n₂ ≠ 0 := pow_ne_zero n₂ haF
        field_simp [h1, h2]
      · simp only [map_add, map_mul, map_pow, hσ₁, hσ₂, pow_add]
        ring
    | mul x₁ x₂ _ _ ih₁ ih₂ =>
      obtain ⟨r₁, n₁, c₁, hx₁, hσ₁⟩ := ih₁
      obtain ⟨r₂, n₂, c₂, hx₂, hσ₂⟩ := ih₂
      refine ⟨r₁ * r₂, n₁ + n₂, c₁ * c₂, ?_, ?_⟩
      · rw [hx₁, hx₂, map_mul, pow_add, div_mul_div_comm]
      · simp only [map_mul, hσ₁, hσ₂, pow_add]
        ring
  choose f hf using fun x : blowupChart A I a => hex x.1 x.2
  let ψ : blowupChart A I a →+* R :=
    { toFun := f
      map_one' := huniq 1 (f 1) 1 (hf 1) ⟨0, 1, by simp, by simp⟩
      map_mul' := fun x y => by
        obtain ⟨n₁, c₁, hx₁, hσ₁⟩ := hf x
        obtain ⟨n₂, c₂, hx₂, hσ₂⟩ := hf y
        refine huniq (x.1 * y.1) (f (x * y)) (f x * f y) (hf (x * y)) ⟨n₁ + n₂, c₁ * c₂, ?_, ?_⟩
        · rw [hx₁, hx₂, map_mul, pow_add, div_mul_div_comm]
        · simp only [map_mul, hσ₁, hσ₂, pow_add]; ring
      map_zero' := huniq 0 (f 0) 0 (hf 0) ⟨0, 0, by simp, by simp⟩
      map_add' := fun x y => by
        obtain ⟨n₁, c₁, hx₁, hσ₁⟩ := hf x
        obtain ⟨n₂, c₂, hx₂, hσ₂⟩ := hf y
        refine huniq (x.1 + y.1) (f (x + y)) (f x + f y) (hf (x + y))
          ⟨n₁ + n₂, c₁ * a ^ n₂ + c₂ * a ^ n₁, ?_, ?_⟩
        · rw [hx₁, hx₂, map_add, map_mul, map_mul, map_pow, map_pow, pow_add]
          have h1 : (algebraMap A (FractionRing A) a) ^ n₁ ≠ 0 := pow_ne_zero n₁ haF
          have h2 : (algebraMap A (FractionRing A) a) ^ n₂ ≠ 0 := pow_ne_zero n₂ haF
          field_simp [h1, h2]
        · simp only [map_add, map_mul, map_pow, hσ₁, hσ₂, pow_add]; ring }
  refine ⟨ψ, ?_, ?_⟩
  · intro r
    exact huniq (algebraMap A (FractionRing A) r) (f (algebraMap A _ r)) (σ r)
      (hf (algebraMap A _ r)) ⟨0, r, by simp, by simp⟩
  · intro b hb
    obtain ⟨r, hr⟩ := hdiv b hb
    have hval : f ⟨algebraMap A (FractionRing A) b / algebraMap A (FractionRing A) a,
        Algebra.subset_adjoin ⟨b, hb, rfl⟩⟩ = r :=
      huniq _ _ r (hf _) ⟨1, b, by simp, by simpa using hr⟩
    change σ a * f _ = σ b
    rw [hval]
    exact hr.symm

lemma chartFiberDim_ge_of_surjective_hom {A R : Type*} [CommRing A] [IsDomain A] [CommRing R]
    (I m : Ideal A) (a : A) (ψ : blowupChart A I a →+* R) (hsurj : Function.Surjective ψ)
    (hkill : ∀ x ∈ m, ψ (algebraMap A (blowupChart A I a) x) = 0) :
    ringKrullDim R ≤ chartFiberDim A I m a := by
  let B := blowupChart A I a
  let J := Ideal.map (algebraMap A B) m
  have hle : J ≤ RingHom.ker ψ := by
    rw [Ideal.map_le_iff_le_comap]
    intro x hx
    exact RingHom.mem_ker.mpr (hkill x hx)
  let ψ' : B ⧸ J →+* R := Ideal.Quotient.lift J ψ fun x hx => hle hx
  have hsurj' : Function.Surjective ψ' := fun r => by
    obtain ⟨b, rfl⟩ := hsurj r
    exact ⟨Ideal.Quotient.mk J b, Ideal.Quotient.lift_mk J ψ _⟩
  exact ringKrullDim_le_of_surjective ψ' hsurj'

lemma ker_aeval_zero_eq_span_X (k : Type*) [Field k] (ι : Type*) :
    RingHom.ker (MvPolynomial.aeval (fun _ : ι => (0 : k))).toRingHom =
      Ideal.span (Set.range (MvPolynomial.X : ι → MvPolynomial ι k)) := by
  set ev0 : MvPolynomial ι k →ₐ[k] k := MvPolynomial.aeval (fun _ : ι => (0 : k))
  set I : Ideal (MvPolynomial ι k) := Ideal.span (Set.range (MvPolynomial.X : ι → MvPolynomial ι k))
  have hsub : ∀ p : MvPolynomial ι k, p - MvPolynomial.C (ev0 p) ∈ I := by
    intro p
    induction p using MvPolynomial.induction_on with
    | C c =>
      have : ev0 (MvPolynomial.C c) = c := MvPolynomial.aeval_C _ c
      rw [this, sub_self]
      exact I.zero_mem
    | add p q hp hq =>
      rw [map_add, map_add]
      have h : (p + q) - (MvPolynomial.C (ev0 p) + MvPolynomial.C (ev0 q)) =
          (p - MvPolynomial.C (ev0 p)) + (q - MvPolynomial.C (ev0 q)) := by ring
      rw [h]
      exact I.add_mem hp hq
    | mul_X p i _ =>
      have : ev0 (p * MvPolynomial.X i) = 0 := by simp [ev0]
      rw [this, map_zero, sub_zero]
      exact I.mul_mem_left p (Ideal.subset_span ⟨i, rfl⟩)
  apply le_antisymm
  · intro p hp
    have h0 : ev0 p = 0 := hp
    have hmem := hsub p
    rw [h0, map_zero, sub_zero] at hmem
    exact hmem
  · rw [Ideal.span_le]
    rintro _ ⟨i, rfl⟩
    change ev0 (MvPolynomial.X i) = 0
    simp [ev0]

lemma mvPoly_X_ne_zero {k σ : Type*} [Field k] (i : σ) :
    (MvPolynomial.X i : MvPolynomial σ k) ≠ 0 := by
  classical
  intro h
  have hc := congr_arg (MvPolynomial.coeff (Finsupp.single i 1)) h
  rw [MvPolynomial.coeff_X, if_pos rfl, MvPolynomial.coeff_zero] at hc
  exact one_ne_zero hc

lemma part1b_main (k : Type*) [Field k] (d : ℕ) (hd : 1 ≤ d) :
    ringKrullDim (MvPolynomial (Fin d) k) = (d : ℕ) ∧
      (Ideal.span (Set.range (MvPolynomial.X : Fin d → MvPolynomial (Fin d) k))).IsPrime ∧
      (Ideal.span (Set.range (MvPolynomial.X : Fin d → MvPolynomial (Fin d) k))).height = (d : ℕ) ∧
      maxBlowupFiberDim (MvPolynomial (Fin d) k)
        (Ideal.span (Set.range (MvPolynomial.X : Fin d → MvPolynomial (Fin d) k))) =
        ((d - 1 : ℕ) : WithBot ℕ∞) := by
  let I : Ideal (MvPolynomial (Fin d) k) :=
    Ideal.span (Set.range (MvPolynomial.X : Fin d → MvPolynomial (Fin d) k))
  change ringKrullDim (MvPolynomial (Fin d) k) = (d : ℕ) ∧ I.IsPrime ∧ I.height = (d : ℕ) ∧
    maxBlowupFiberDim (MvPolynomial (Fin d) k) I = ((d - 1 : ℕ) : WithBot ℕ∞)
  have hdimA : ringKrullDim (MvPolynomial (Fin d) k) = (d : ℕ) := by
    rw [ringKrullDim_mvPolynomial_field k (Fin d), Nat.card_fin]
  let ev0 : MvPolynomial (Fin d) k →ₐ[k] k := MvPolynomial.aeval (fun _ : Fin d => (0 : k))
  have hI_eq_ker : I = RingHom.ker ev0.toRingHom := (ker_aeval_zero_eq_span_X k (Fin d)).symm
  have hev0_surj : Function.Surjective ev0.toRingHom := fun c =>
    ⟨MvPolynomial.C c, MvPolynomial.aeval_C _ c⟩
  have hI_max : I.IsMaximal := by
    rw [hI_eq_ker]
    exact RingHom.ker_isMaximal_of_surjective ev0.toRingHom hev0_surj
  have hI_prime : I.IsPrime := hI_max.isPrime
  have hI_ne_bot : I ≠ ⊥ := by
    intro hbot
    let i0 : Fin d := ⟨0, hd⟩
    have hX0 : (MvPolynomial.X i0 : MvPolynomial (Fin d) k) ∈ I := Ideal.subset_span ⟨i0, rfl⟩
    rw [hbot, Ideal.mem_bot] at hX0
    exact mvPoly_X_ne_zero i0 hX0
  have hht_le : I.height ≤ (d : ℕ∞) := by
    have h := @Ideal.height_le_ringKrullDim_of_isPrime (MvPolynomial (Fin d) k) _ I hI_prime
    rw [hdimA] at h
    exact_mod_cast h
  have hht_ge : (d : ℕ∞) ≤ I.height := by
    let ρ (j : Fin (d + 1)) : MvPolynomial (Fin d) k →ₐ[k] MvPolynomial (Fin d) k :=
      MvPolynomial.aeval (fun i : Fin d => if i.1 < j.1 then (0 : MvPolynomial (Fin d) k) else MvPolynomial.X i)
    let P (j : Fin (d + 1)) : Ideal (MvPolynomial (Fin d) k) := RingHom.ker (ρ j).toRingHom
    have hP_prime : ∀ j, (P j).IsPrime := fun j =>
      RingHom.ker_isPrime (ρ j).toRingHom
    have hρ_comp : ∀ (j : Fin d), (ρ j.succ).comp (ρ j.castSucc) = ρ j.succ := by
      intro j
      apply MvPolynomial.algHom_ext
      intro i
      simp only [AlgHom.comp_apply, ρ, MvPolynomial.aeval_X, Fin.val_castSucc, Fin.val_succ]
      by_cases hi : i.1 < j.1
      · have hi' : i.1 < j.1 + 1 := Nat.lt_succ_of_lt hi
        rw [if_pos hi, map_zero, if_pos hi']
      · rw [if_neg hi, MvPolynomial.aeval_X]
    have hstep : ∀ j : Fin d, P j.castSucc < P j.succ := by
      intro j
      refine lt_of_le_of_ne ?_ ?_
      · intro p hp
        change ρ j.succ p = 0
        rw [← hρ_comp j, AlgHom.comp_apply]
        have hp' : ρ j.castSucc p = 0 := hp
        rw [hp', map_zero]
      · intro heq
        have hmem : (MvPolynomial.X j : MvPolynomial (Fin d) k) ∈ P j.succ := by
          change ρ j.succ (MvPolynomial.X j) = 0
          simp only [ρ, MvPolynomial.aeval_X, Fin.val_succ, Nat.lt_succ_self, ↓reduceIte]
        rw [← heq] at hmem
        have hval : ρ j.castSucc (MvPolynomial.X j) = MvPolynomial.X j := by
          simp only [ρ, MvPolynomial.aeval_X, Fin.val_castSucc, lt_irrefl, ↓reduceIte]
        have h0 : (MvPolynomial.X j : MvPolynomial (Fin d) k) = 0 := hval.symm.trans hmem
        exact mvPoly_X_ne_zero j h0
    have hlast : P (Fin.last d) ≤ I := by
      intro p hp
      rw [hI_eq_ker]
      have hcomp : ρ (Fin.last d) = (Algebra.ofId k (MvPolynomial (Fin d) k)).comp ev0 := by
        apply MvPolynomial.algHom_ext
        intro i
        simp only [AlgHom.comp_apply, ρ, ev0, MvPolynomial.aeval_X, Fin.val_last, i.2, ↓reduceIte,
          map_zero]
      have hp' : (MvPolynomial.C (ev0 p) : MvPolynomial (Fin d) k) = 0 := by
        change ρ (Fin.last d) p = 0 at hp
        rw [hcomp, AlgHom.comp_apply] at hp
        exact hp
      exact MvPolynomial.C_injective (Fin d) k (by simpa using hp')
    let s : LTSeries (PrimeSpectrum (MvPolynomial (Fin d) k)) :=
      { length := d
        toFun := fun j => ⟨P j, hP_prime j⟩
        step := hstep }
    exact height_ge_of_ltSeries I s hlast
  have hht : I.height = (d : ℕ) := le_antisymm hht_le hht_ge
  have hle_dim : maxBlowupFiberDim (MvPolynomial (Fin d) k) I ≤ ((d - 1 : ℕ) : WithBot ℕ∞) :=
    part1a_main (k := k) d hdimA I hI_prime hI_ne_bot
  have hge_dim : ((d - 1 : ℕ) : WithBot ℕ∞) ≤ maxBlowupFiberDim (MvPolynomial (Fin d) k) I := by
    let i0 : Fin d := ⟨0, hd⟩
    let a : MvPolynomial (Fin d) k := MvPolynomial.X i0
    have haI : a ∈ I := Ideal.subset_span ⟨i0, rfl⟩
    have ha0 : a ≠ 0 := mvPoly_X_ne_zero i0
    let σ : MvPolynomial (Fin d) k →ₐ[k] MvPolynomial (Fin d) k :=
      MvPolynomial.aeval (fun i : Fin d => if i = i0 then a else a * MvPolynomial.X i)
    have hσa : σ a = a := by
      simp only [σ, a, MvPolynomial.aeval_X, ↓reduceIte]
    have hdiv : ∀ b ∈ I, σ.toRingHom a ∣ σ.toRingHom b := by
      intro b hb
      change σ a ∣ σ b
      rw [hσa]
      refine Submodule.span_induction ?_ ?_ ?_ ?_ hb
      · rintro _ ⟨i, rfl⟩
        by_cases hi : i = i0
        · subst hi
          simp only [σ, MvPolynomial.aeval_X, ↓reduceIte]
          exact dvd_refl _
        · simp only [σ, MvPolynomial.aeval_X, hi, ↓reduceIte]
          exact dvd_mul_right a _
      · rw [map_zero]; exact dvd_zero _
      · intro x y _ _ hx hy
        rw [map_add]
        exact dvd_add hx hy
      · intro r x _ hx
        rw [smul_eq_mul, map_mul]
        exact dvd_mul_of_dvd_right hx _
    obtain ⟨ψ, hψA, hψfrac⟩ :=
      exists_blowupChart_hom I a ha0 σ.toRingHom (by change σ a ≠ 0; rw [hσa]; exact ha0) hdiv
    let ι := { i : Fin d // i ≠ i0 }
    let π : MvPolynomial (Fin d) k →ₐ[k] MvPolynomial ι k :=
      MvPolynomial.aeval (fun i : Fin d => if h : i = i0 then 0 else MvPolynomial.X ⟨i, h⟩)
    let χ : blowupChart (MvPolynomial (Fin d) k) I a →+* MvPolynomial ι k := π.toRingHom.comp ψ
    have hkill : ∀ x ∈ I, χ (algebraMap (MvPolynomial (Fin d) k) (blowupChart (MvPolynomial (Fin d) k) I a) x) = 0 := by
      intro x hx
      change π (ψ (algebraMap (MvPolynomial (Fin d) k) _ x)) = 0
      rw [hψA]
      obtain ⟨q, hq⟩ := hdiv x hx
      change π (σ x) = 0
      change σ x = σ a * q at hq
      rw [hq, hσa, map_mul]
      have hπa : π a = 0 := by simp only [π, a, MvPolynomial.aeval_X, ↓reduceDIte]
      rw [hπa, zero_mul]
    have hsurj : Function.Surjective χ := by
      intro p
      induction p using MvPolynomial.induction_on with
      | C c =>
        refine ⟨algebraMap (MvPolynomial (Fin d) k) _ (MvPolynomial.C c), ?_⟩
        change π (ψ (algebraMap (MvPolynomial (Fin d) k) _ (MvPolynomial.C c))) = MvPolynomial.C c
        rw [hψA]
        change π (σ (MvPolynomial.C c)) = MvPolynomial.C c
        simp only [σ, π, MvPolynomial.aeval_C, MvPolynomial.algebraMap_eq]
      | add p₁ p₂ ih₁ ih₂ =>
        obtain ⟨b₁, hb₁⟩ := ih₁
        obtain ⟨b₂, hb₂⟩ := ih₂
        exact ⟨b₁ + b₂, by rw [map_add, hb₁, hb₂]⟩
      | mul_X p₁ j ih =>
        obtain ⟨b₁, hb₁⟩ := ih
        have hjI : (MvPolynomial.X j.1 : MvPolynomial (Fin d) k) ∈ I := Ideal.subset_span ⟨j.1, rfl⟩
        let xj : blowupChart (MvPolynomial (Fin d) k) I a :=
          ⟨algebraMap (MvPolynomial (Fin d) k) (FractionRing (MvPolynomial (Fin d) k)) (MvPolynomial.X j.1) /
            algebraMap (MvPolynomial (Fin d) k) (FractionRing (MvPolynomial (Fin d) k)) a,
            Algebra.subset_adjoin ⟨MvPolynomial.X j.1, hjI, rfl⟩⟩
        have hψxj : ψ xj = MvPolynomial.X j.1 := by
          have h1 := hψfrac (MvPolynomial.X j.1) hjI
          change σ a * ψ xj = σ (MvPolynomial.X j.1) at h1
          rw [hσa] at h1
          have hσj : σ (MvPolynomial.X j.1) = a * MvPolynomial.X j.1 := by
            simp only [σ, MvPolynomial.aeval_X, j.2, ↓reduceIte]
          rw [hσj] at h1
          exact mul_left_cancel₀ ha0 h1
        refine ⟨b₁ * xj, ?_⟩
        rw [map_mul, hb₁]
        congr 1
        change π (ψ xj) = MvPolynomial.X j
        rw [hψxj]
        simp only [π, MvPolynomial.aeval_X, j.2, ↓reduceDIte, Subtype.coe_eta]
    have hdim_ι : ringKrullDim (MvPolynomial ι k) = ((d - 1 : ℕ) : WithBot ℕ∞) := by
      rw [ringKrullDim_mvPolynomial_field]
      have hcard : Nat.card ι = d - 1 := by
        have h1' : Fintype.card {i : Fin d // i = i0} = 1 := Fintype.card_unique
        rw [Nat.card_eq_fintype_card, Fintype.card_subtype_compl, h1', Fintype.card_fin]
      rw [hcard]
    calc ((d - 1 : ℕ) : WithBot ℕ∞)
        = ringKrullDim (MvPolynomial ι k) := hdim_ι.symm
      _ ≤ chartFiberDim (MvPolynomial (Fin d) k) I I a :=
          chartFiberDim_ge_of_surjective_hom I I a χ hsurj hkill
      _ ≤ blowupFiberDim (MvPolynomial (Fin d) k) I I :=
          le_iSup_of_le a (le_iSup_of_le haI (le_iSup_of_le ha0 le_rfl))
      _ ≤ maxBlowupFiberDim (MvPolynomial (Fin d) k) I :=
          le_iSup_of_le I (le_iSup_of_le hI_max le_rfl)
  exact ⟨hdimA, hI_prime, hht, le_antisymm hle_dim hge_dim⟩

end ChartLift

/-! ### Section 4: Part (2) — Fixed codimension n ≥ 1, smooth Y, unbounded fiber dimension -/

section Part2

lemma mvPoly_X_dvd_of_aeval_zero {k σ : Type*} [Field k] [DecidableEq σ] (i0 : σ)
    (p : MvPolynomial σ k)
    (h0 : MvPolynomial.aeval (fun i : σ => if i = i0 then (0 : MvPolynomial σ k) else MvPolynomial.X i) p = 0) :
    MvPolynomial.X i0 ∣ p := by
  let ev : MvPolynomial σ k →ₐ[k] MvPolynomial σ k :=
    MvPolynomial.aeval (fun i : σ => if i = i0 then (0 : MvPolynomial σ k) else MvPolynomial.X i)
  have hsub : ∀ q : MvPolynomial σ k, MvPolynomial.X i0 ∣ q - ev q := by
    intro q
    induction q using MvPolynomial.induction_on with
    | C c =>
      have : ev (MvPolynomial.C c) = MvPolynomial.C c := MvPolynomial.aeval_C _ c
      rw [this, sub_self]
      exact dvd_zero _
    | add q₁ q₂ h₁ h₂ =>
      rw [map_add]
      have heq : (q₁ + q₂) - (ev q₁ + ev q₂) = (q₁ - ev q₁) + (q₂ - ev q₂) := by ring
      rw [heq]
      exact dvd_add h₁ h₂
    | mul_X q₁ i h₁ =>
      rw [map_mul]
      by_cases hi : i = i0
      · subst hi
        have hev : ev (MvPolynomial.X i) = 0 := by simp only [ev, MvPolynomial.aeval_X, ↓reduceIte]
        rw [hev, mul_zero, sub_zero]
        exact dvd_mul_left _ _
      · have hev : ev (MvPolynomial.X i) = MvPolynomial.X i := by
          simp only [ev, MvPolynomial.aeval_X, hi, ↓reduceIte]
        rw [hev]
        have heq : q₁ * MvPolynomial.X i - ev q₁ * MvPolynomial.X i =
            (q₁ - ev q₁) * MvPolynomial.X i := by ring
        rw [heq]
        exact dvd_mul_of_dvd_left h₁ _
  have h := hsub p
  have h0' : ev p = 0 := h0
  rw [h0', sub_zero] at h
  exact h

lemma finiteType_adjoin_finset {k R : Type*} [CommRing k] [CommRing R] [Algebra k R]
    (S : Finset R) : Algebra.FiniteType k (Algebra.adjoin k (S : Set R)) := by
  classical
  let A := Algebra.adjoin k (S : Set R)
  let T : Finset A := S.attach.image (fun x => (⟨x.1, Algebra.subset_adjoin x.2⟩ : A))
  refine ⟨⟨T, ?_⟩⟩
  have hmap : Subalgebra.map A.val (Algebra.adjoin k (T : Set A)) = A := by
    rw [AlgHom.map_adjoin]
    have himg : A.val '' (T : Set A) = (S : Set R) := by
      ext r
      constructor
      · rintro ⟨a, ha, rfl⟩
        rw [Finset.mem_coe] at ha
        rcases Finset.mem_image.mp ha with ⟨⟨y, hy⟩, _, hya⟩
        have hyr : y = a.1 := congr_arg Subtype.val hya
        change a.1 ∈ (S : Set R)
        rw [← hyr]
        exact Finset.mem_coe.mpr hy
      · intro hr
        have hr' : r ∈ S := Finset.mem_coe.mp hr
        refine ⟨⟨r, Algebra.subset_adjoin hr⟩, ?_, rfl⟩
        rw [Finset.mem_coe]
        exact Finset.mem_image.mpr ⟨⟨r, hr'⟩, Finset.mem_attach _ _, rfl⟩
    rw [himg]
  rw [eq_top_iff]
  intro a _
  have ha : a.1 ∈ Subalgebra.map A.val (Algebra.adjoin k (T : Set A)) := by
    rw [hmap]; exact a.2
  obtain ⟨b, hb, hba⟩ := ha
  have hab : b = a := Subtype.ext hba
  rwa [← hab]

lemma part2_dim_eq (k : Type*) [Field k] (n : ℕ) (hn : 1 ≤ n) (K : ℕ)
    (A : Subalgebra k (MvPolynomial (Fin (K + n + 1)) k)) [Algebra.FiniteType k A]
    (hu : MvPolynomial.X (⟨0, by omega⟩ : Fin (K + n + 1)) ∈ A)
    (hv : MvPolynomial.X (⟨1, by omega⟩ : Fin (K + n + 1)) ∈ A)
    (hut : ∀ i : Fin K, MvPolynomial.X (⟨0, by omega⟩ : Fin (K + n + 1)) *
      MvPolynomial.X (⟨2 + i.1, by omega⟩ : Fin (K + n + 1)) ∈ A)
    (hw : ∀ j : Fin (n - 1), MvPolynomial.X (⟨K + 2 + j.1, by omega⟩ : Fin (K + n + 1)) ∈ A) :
    ringKrullDim A = ((K + n + 1 : ℕ) : WithBot ℕ∞) := by
  classical
  let idxU : Fin (K + n + 1) := ⟨0, by omega⟩
  let idxV : Fin (K + n + 1) := ⟨1, by omega⟩
  let idxT (i : Fin K) : Fin (K + n + 1) := ⟨2 + i.1, by omega⟩
  let idxW (j : Fin (n - 1)) : Fin (K + n + 1) := ⟨K + 2 + j.1, by omega⟩
  let uA : A := ⟨MvPolynomial.X idxU, hu⟩
  let vA : A := ⟨MvPolynomial.X idxV, hv⟩
  let utA (i : Fin K) : A := ⟨MvPolynomial.X idxU * MvPolynomial.X (idxT i), hut i⟩
  let wA (j : Fin (n - 1)) : A := ⟨MvPolynomial.X (idxW j), hw j⟩
  let ι : MvPolynomial (Fin (K + n + 1)) k →ₐ[k] FractionRing A :=
    MvPolynomial.aeval fun m : Fin (K + n + 1) =>
      if h0 : m.1 = 0 then algebraMap A (FractionRing A) uA
      else if h1 : m.1 = 1 then algebraMap A (FractionRing A) vA
      else if h2 : m.1 < K + 2 then
        algebraMap A (FractionRing A) (utA ⟨m.1 - 2, by omega⟩) /
          algebraMap A (FractionRing A) uA
      else
        algebraMap A (FractionRing A) (wA ⟨m.1 - (K + 2), by have := m.2; omega⟩)
  have hι_inj : Function.Injective ι := by
    let incl : A →ₐ[k] FractionRing (MvPolynomial (Fin (K + n + 1)) k) :=
      (IsScalarTower.toAlgHom k (MvPolynomial (Fin (K + n + 1)) k)
        (FractionRing (MvPolynomial (Fin (K + n + 1)) k))).comp A.val
    have hincl_inj : Function.Injective incl :=
      (IsFractionRing.injective (MvPolynomial (Fin (K + n + 1)) k)
        (FractionRing (MvPolynomial (Fin (K + n + 1)) k))).comp Subtype.val_injective
    let liftA : FractionRing A →ₐ[k] FractionRing (MvPolynomial (Fin (K + n + 1)) k) :=
      IsLocalization.liftAlgHom (M := nonZeroDivisors A) (S := FractionRing A) (f := incl)
        (fun y => isUnit_iff_ne_zero.mpr fun h =>
          nonZeroDivisors.ne_zero y.2 (hincl_inj (by simpa using h)))
    have hliftA_eq : ∀ a : A, liftA (algebraMap A (FractionRing A) a) =
        algebraMap (MvPolynomial (Fin (K + n + 1)) k)
          (FractionRing (MvPolynomial (Fin (K + n + 1)) k)) a.1 := fun a => by
      change IsLocalization.lift (M := nonZeroDivisors A) (g := incl.toRingHom) _
        (algebraMap A (FractionRing A) a) = _
      exact IsLocalization.lift_eq _ a
    have hcomp : liftA.comp ι =
        IsScalarTower.toAlgHom k (MvPolynomial (Fin (K + n + 1)) k)
          (FractionRing (MvPolynomial (Fin (K + n + 1)) k)) := by
      apply MvPolynomial.algHom_ext
      intro m
      simp only [AlgHom.comp_apply, ι, MvPolynomial.aeval_X]
      change _ = algebraMap (MvPolynomial (Fin (K + n + 1)) k) _ (MvPolynomial.X m)
      by_cases hm0 : m.1 = 0
      · have hm_eq : m = idxU := Fin.ext hm0
        rw [dif_pos hm0, hliftA_eq uA, hm_eq]
      · by_cases hm1 : m.1 = 1
        · have hm_eq : m = idxV := Fin.ext hm1
          rw [dif_neg hm0, dif_pos hm1, hliftA_eq vA, hm_eq]
        · by_cases hm2 : m.1 < K + 2
          · rw [dif_neg hm0, dif_neg hm1, dif_pos hm2, map_div₀, hliftA_eq, hliftA_eq]
            change algebraMap (MvPolynomial (Fin (K + n + 1)) k) _
                (MvPolynomial.X idxU * MvPolynomial.X (idxT ⟨m.1 - 2, by omega⟩)) /
              algebraMap (MvPolynomial (Fin (K + n + 1)) k) _ (MvPolynomial.X idxU) =
              algebraMap (MvPolynomial (Fin (K + n + 1)) k) _ (MvPolynomial.X m)
            rw [map_mul]
            have huR_ne : algebraMap (MvPolynomial (Fin (K + n + 1)) k)
                (FractionRing (MvPolynomial (Fin (K + n + 1)) k)) (MvPolynomial.X idxU) ≠ 0 := by
              intro h
              have h0 : (MvPolynomial.X idxU : MvPolynomial (Fin (K + n + 1)) k) = 0 :=
                IsFractionRing.injective (MvPolynomial (Fin (K + n + 1)) k)
                  (FractionRing (MvPolynomial (Fin (K + n + 1)) k)) (by rw [h, map_zero])
              exact mvPoly_X_ne_zero idxU h0
            rw [mul_div_cancel_left₀ _ huR_ne]
            have hidx : idxT ⟨m.1 - 2, by omega⟩ = m := Fin.ext (by dsimp [idxT]; omega)
            rw [hidx]
          · rw [dif_neg hm0, dif_neg hm1, dif_neg hm2, hliftA_eq]
            have hidx : idxW ⟨m.1 - (K + 2), by have := m.2; omega⟩ = m :=
              Fin.ext (by dsimp [idxW]; have := m.2; omega)
            change algebraMap _ _ (MvPolynomial.X (idxW ⟨m.1 - (K + 2), by have := m.2; omega⟩)) =
              algebraMap _ _ (MvPolynomial.X m)
            rw [hidx]
    intro x y hxy
    have h1 := congr_arg liftA hxy
    change (liftA.comp ι) x = (liftA.comp ι) y at h1
    rw [hcomp] at h1
    exact IsFractionRing.injective (MvPolynomial (Fin (K + n + 1)) k)
      (FractionRing (MvPolynomial (Fin (K + n + 1)) k)) h1
  have htrdeg_eq : Algebra.trdeg k A = Algebra.trdeg k (MvPolynomial (Fin (K + n + 1)) k) := by
    apply le_antisymm
    · exact trdeg_le_of_injective A.val Subtype.val_injective
    · calc Algebra.trdeg k (MvPolynomial (Fin (K + n + 1)) k)
          ≤ Algebra.trdeg k (FractionRing A) := trdeg_le_of_injective ι hι_inj
        _ = Algebra.trdeg k A := trdeg_fractionRing_eq
  have hdimR : ringKrullDim (MvPolynomial (Fin (K + n + 1)) k) =
      ((K + n + 1 : ℕ) : WithBot ℕ∞) := by
    rw [ringKrullDim_mvPolynomial_field k (Fin (K + n + 1)), Nat.card_fin]
  obtain ⟨sA, hdA, htA⟩ := ringKrullDim_eq_trdeg_of_finiteType (k := k) (A := A)
  obtain ⟨sR, hdR, htR⟩ :=
    ringKrullDim_eq_trdeg_of_finiteType (k := k) (A := MvPolynomial (Fin (K + n + 1)) k)
  have hcard : (sA : Cardinal) = (sR : Cardinal) := by
    rw [← htA, htrdeg_eq, htR]
  have hs_eq : sA = sR := Nat.cast_injective hcard
  rw [hdA, hs_eq, ← hdR, hdimR]

lemma part2_main (k : Type*) [Field k] (n : ℕ) (hn : 1 ≤ n) (K : ℕ) :
    ∃ (A : Subalgebra k (MvPolynomial (Fin (K + n + 1)) k)) (I : Ideal A),
      Algebra.FiniteType k A ∧
      I.IsPrime ∧
      I.height = (n : ℕ) ∧
      Nonempty ((A ⧸ I) ≃ₐ[k] MvPolynomial (Fin (K + 1)) k) ∧
      ((K : ℕ) : WithBot ℕ∞) ≤ maxBlowupFiberDim A I := by
  classical
  let idxU : Fin (K + n + 1) := ⟨0, by omega⟩
  let idxV : Fin (K + n + 1) := ⟨1, by omega⟩
  let idxT (i : Fin K) : Fin (K + n + 1) := ⟨2 + i.1, by omega⟩
  let idxW (j : Fin (n - 1)) : Fin (K + n + 1) := ⟨K + 2 + j.1, by omega⟩
  let u : MvPolynomial (Fin (K + n + 1)) k := MvPolynomial.X idxU
  let v : MvPolynomial (Fin (K + n + 1)) k := MvPolynomial.X idxV
  let t (i : Fin K) : MvPolynomial (Fin (K + n + 1)) k := MvPolynomial.X (idxT i)
  let w (j : Fin (n - 1)) : MvPolynomial (Fin (K + n + 1)) k := MvPolynomial.X (idxW j)
  let S : Finset (MvPolynomial (Fin (K + n + 1)) k) :=
    ({u, v} : Finset (MvPolynomial (Fin (K + n + 1)) k)) ∪
    Finset.univ.image (fun i : Fin K => u * t i) ∪
    Finset.univ.image (fun i : Fin K => v * t i) ∪
    Finset.univ.image (fun j : Fin (n - 1) => w j)
  let A : Subalgebra k (MvPolynomial (Fin (K + n + 1)) k) := Algebra.adjoin k (S : Set _)
  have huA_mem : u ∈ A := Algebra.subset_adjoin (by
    exact Finset.mem_coe.mpr (Finset.mem_union_left _ (Finset.mem_union_left _
      (Finset.mem_union_left _ (Finset.mem_insert_self u {v})))))
  have hvA_mem : v ∈ A := Algebra.subset_adjoin (by
    exact Finset.mem_coe.mpr (Finset.mem_union_left _ (Finset.mem_union_left _
      (Finset.mem_union_left _ (Finset.mem_insert_of_mem (Finset.mem_singleton_self v))))))
  have hutA_mem (i : Fin K) : u * t i ∈ A := Algebra.subset_adjoin (by
    exact Finset.mem_coe.mpr (Finset.mem_union_left _ (Finset.mem_union_left _
      (Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ i))))))
  have hvtA_mem (i : Fin K) : v * t i ∈ A := Algebra.subset_adjoin (by
    exact Finset.mem_coe.mpr (Finset.mem_union_left _
      (Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ i)))))
  have hwA_mem (j : Fin (n - 1)) : w j ∈ A := Algebra.subset_adjoin (by
    exact Finset.mem_coe.mpr (Finset.mem_union_right _
      (Finset.mem_image_of_mem _ (Finset.mem_univ j))))
  let uA : A := ⟨u, huA_mem⟩
  let vA : A := ⟨v, hvA_mem⟩
  let utA (i : Fin K) : A := ⟨u * t i, hutA_mem i⟩
  let vtA (i : Fin K) : A := ⟨v * t i, hvtA_mem i⟩
  let wA (j : Fin (n - 1)) : A := ⟨w j, hwA_mem j⟩
  -- 1. FiniteType k A
  have hA_ft : Algebra.FiniteType k A := finiteType_adjoin_finset S
  -- 2. ringKrullDim A = K + n + 1
  have huA_ne : uA ≠ 0 := by
    intro h
    exact mvPoly_X_ne_zero idxU (congr_arg Subtype.val h)
  have hdimA : ringKrullDim A = ((K + n + 1 : ℕ) : WithBot ℕ∞) :=
    part2_dim_eq k n hn K A huA_mem hvA_mem hutA_mem hwA_mem
  -- 3. Define ψ_Y : A →ₐ[k] MvPolynomial (Fin (K + 1)) k and I = ker ψ_Y
  let y0 : MvPolynomial (Fin (K + 1)) k := MvPolynomial.X (0 : Fin (K + 1))
  have hy0F_ne : algebraMap (MvPolynomial (Fin (K + 1)) k)
      (FractionRing (MvPolynomial (Fin (K + 1)) k)) y0 ≠ 0 := by
    intro h
    have h0 : y0 = 0 := IsFractionRing.injective (MvPolynomial (Fin (K + 1)) k)
      (FractionRing (MvPolynomial (Fin (K + 1)) k)) (by rw [h, map_zero])
    exact mvPoly_X_ne_zero (0 : Fin (K + 1)) h0
  let FY : MvPolynomial (Fin (K + n + 1)) k →ₐ[k]
      FractionRing (MvPolynomial (Fin (K + 1)) k) :=
    MvPolynomial.aeval fun m : Fin (K + n + 1) =>
      if h0 : m.1 = 0 then (0 : FractionRing (MvPolynomial (Fin (K + 1)) k))
      else if h1 : m.1 = 1 then algebraMap (MvPolynomial (Fin (K + 1)) k) _ y0
      else if h2 : m.1 < K + 2 then
        algebraMap (MvPolynomial (Fin (K + 1)) k) _ (MvPolynomial.X ⟨m.1 - 1, by omega⟩) /
          algebraMap (MvPolynomial (Fin (K + 1)) k) _ y0
      else 0
  have hFY_u : FY u = 0 := by
    simp only [FY, u, idxU, MvPolynomial.aeval_X, ↓reduceDIte]
  have hFY_v : FY v = algebraMap (MvPolynomial (Fin (K + 1)) k) _ y0 := by
    simp only [FY, v, idxV, MvPolynomial.aeval_X, one_ne_zero, ↓reduceDIte]
  have hFY_ut (i : Fin K) : FY (u * t i) = 0 := by
    rw [map_mul, hFY_u, zero_mul]
  have hFY_vt (i : Fin K) : FY (v * t i) =
      algebraMap (MvPolynomial (Fin (K + 1)) k) _ (MvPolynomial.X i.succ) := by
    rw [map_mul, hFY_v]
    have ht_val : FY (t i) =
        algebraMap (MvPolynomial (Fin (K + 1)) k) _ (MvPolynomial.X i.succ) /
          algebraMap (MvPolynomial (Fin (K + 1)) k) _ y0 := by
      have h0 : (idxT i).1 ≠ 0 := by dsimp [idxT]; omega
      have h1 : (idxT i).1 ≠ 1 := by dsimp [idxT]; omega
      have h2 : (idxT i).1 < K + 2 := by dsimp [idxT]; omega
      simp only [FY, t, MvPolynomial.aeval_X, h0, h1, h2, ↓reduceDIte]
      have hidx : (⟨(idxT i).1 - 1, by omega⟩ : Fin (K + 1)) = i.succ :=
        Fin.ext (by dsimp [idxT]; omega)
      rw [hidx]
    rw [ht_val, mul_div_cancel₀ _ hy0F_ne]
  have hFY_w (j : Fin (n - 1)) : FY (w j) = 0 := by
    have h0 : (idxW j).1 ≠ 0 := by dsimp [idxW]; omega
    have h1 : (idxW j).1 ≠ 1 := by dsimp [idxW]; omega
    have h2 : ¬ ((idxW j).1 < K + 2) := by dsimp [idxW]; omega
    simp only [FY, w, MvPolynomial.aeval_X, h0, h1, h2, ↓reduceDIte]
  have hFY_mem : ∀ x ∈ A, ∃ q : MvPolynomial (Fin (K + 1)) k,
      algebraMap (MvPolynomial (Fin (K + 1)) k) _ q = FY x := by
    intro x hx
    induction hx using Algebra.adjoin_induction with
    | mem y hy =>
      simp only [Finset.mem_coe, S, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton,
        Finset.mem_image, Finset.mem_univ, true_and] at hy
      rcases hy with (((rfl | rfl) | ⟨i, rfl⟩) | ⟨i, rfl⟩) | ⟨j, rfl⟩
      · exact ⟨0, by rw [map_zero, hFY_u]⟩
      · exact ⟨y0, hFY_v.symm⟩
      · exact ⟨0, by rw [map_zero, hFY_ut]⟩
      · exact ⟨MvPolynomial.X i.succ, (hFY_vt i).symm⟩
      · exact ⟨0, by rw [map_zero, hFY_w]⟩
    | algebraMap c =>
      exact ⟨algebraMap k (MvPolynomial (Fin (K + 1)) k) c, by
        simp [IsScalarTower.algebraMap_apply k (MvPolynomial (Fin (K + 1)) k)
          (FractionRing (MvPolynomial (Fin (K + 1)) k))]⟩
    | add x₁ x₂ _ _ ih₁ ih₂ =>
      obtain ⟨q₁, hq₁⟩ := ih₁
      obtain ⟨q₂, hq₂⟩ := ih₂
      exact ⟨q₁ + q₂, by rw [map_add, map_add, hq₁, hq₂]⟩
    | mul x₁ x₂ _ _ ih₁ ih₂ =>
      obtain ⟨q₁, hq₁⟩ := ih₁
      obtain ⟨q₂, hq₂⟩ := ih₂
      exact ⟨q₁ * q₂, by rw [map_mul, map_mul, hq₁, hq₂]⟩
  choose ψY_fun hψY_spec using fun a : A => hFY_mem a.1 a.2
  have hQ_inj : Function.Injective (algebraMap (MvPolynomial (Fin (K + 1)) k)
      (FractionRing (MvPolynomial (Fin (K + 1)) k))) :=
    IsFractionRing.injective (MvPolynomial (Fin (K + 1)) k) (FractionRing (MvPolynomial (Fin (K + 1)) k))
  let ψY : A →ₐ[k] MvPolynomial (Fin (K + 1)) k :=
    { toFun := ψY_fun
      map_one' := hQ_inj (by rw [hψY_spec 1, map_one]; exact map_one FY)
      map_mul' := fun a b => hQ_inj (by
        rw [hψY_spec (a * b), map_mul, hψY_spec a, hψY_spec b]; exact map_mul FY a.1 b.1)
      map_zero' := hQ_inj (by rw [hψY_spec 0, map_zero]; exact map_zero FY)
      map_add' := fun a b => hQ_inj (by
        rw [hψY_spec (a + b), map_add, hψY_spec a, hψY_spec b]; exact map_add FY a.1 b.1)
      commutes' := fun c => hQ_inj (by
        rw [hψY_spec (algebraMap k A c)]
        change FY (algebraMap k (MvPolynomial (Fin (K + n + 1)) k) c) =
          algebraMap (MvPolynomial (Fin (K + 1)) k) _
            (algebraMap k (MvPolynomial (Fin (K + 1)) k) c)
        rw [AlgHom.commutes, IsScalarTower.algebraMap_apply k (MvPolynomial (Fin (K + 1)) k)
          (FractionRing (MvPolynomial (Fin (K + 1)) k))]) }
  have hψY_apply : ∀ a : A, algebraMap (MvPolynomial (Fin (K + 1)) k) _ (ψY a) = FY a.1 := hψY_spec
  have hψY_u : ψY uA = 0 := hQ_inj (by rw [hψY_apply uA, map_zero, hFY_u])
  have hψY_v : ψY vA = y0 := hQ_inj (by rw [hψY_apply vA, hFY_v])
  have hψY_ut (i : Fin K) : ψY (utA i) = 0 := hQ_inj (by rw [hψY_apply (utA i), map_zero, hFY_ut])
  have hψY_vt (i : Fin K) : ψY (vtA i) = MvPolynomial.X i.succ :=
    hQ_inj (by rw [hψY_apply (vtA i), hFY_vt])
  have hψY_w (j : Fin (n - 1)) : ψY (wA j) = 0 :=
    hQ_inj (by rw [hψY_apply (wA j), map_zero, hFY_w])
  have hψY_surj : Function.Surjective ψY := by
    intro q
    induction q using MvPolynomial.induction_on with
    | C c => exact ⟨algebraMap k A c, ψY.commutes c⟩
    | add q₁ q₂ ih₁ ih₂ =>
      obtain ⟨a₁, ha₁⟩ := ih₁
      obtain ⟨a₂, ha₂⟩ := ih₂
      exact ⟨a₁ + a₂, by rw [map_add, ha₁, ha₂]⟩
    | mul_X q₁ i ih =>
      obtain ⟨a₁, ha₁⟩ := ih
      refine Fin.cases ?_ ?_ i
      · exact ⟨a₁ * vA, by rw [map_mul, ha₁, hψY_v]⟩
      · intro i'
        exact ⟨a₁ * vtA i', by rw [map_mul, ha₁, hψY_vt]⟩
  let I : Ideal A := RingHom.ker ψY.toRingHom
  have hI_prime : I.IsPrime := RingHom.ker_isPrime ψY.toRingHom
  let eY : (A ⧸ I) ≃ₐ[k] MvPolynomial (Fin (K + 1)) k :=
    Ideal.quotientKerAlgEquivOfSurjective hψY_surj
  -- 4. I.height = n
  have hdimQ : ringKrullDim (MvPolynomial (Fin (K + 1)) k) = ((K + 1 : ℕ) : WithBot ℕ∞) := by
    rw [ringKrullDim_mvPolynomial_field k (Fin (K + 1)), Nat.card_fin]
  have hdimAI : ringKrullDim (A ⧸ I) = ((K + 1 : ℕ) : WithBot ℕ∞) := by
    rw [ringKrullDim_eq_of_ringEquiv eY.toRingEquiv, hdimQ]
  have hht_le : I.height ≤ (n : ℕ∞) := by
    have hsum := height_add_ringKrullDim_quotient_le I
    rw [hdimA, hdimAI] at hsum
    cases hht : I.height with
    | top =>
      rw [hht] at hsum
      have : (⊤ : ℕ∞) + ((K + 1 : ℕ) : ℕ∞) ≤ ((K + n + 1 : ℕ) : ℕ∞) := by exact_mod_cast hsum
      simp at this
    | coe h =>
      rw [hht] at hsum
      have hnat : h + (K + 1) ≤ K + n + 1 := by exact_mod_cast hsum
      have : h ≤ n := by omega
      exact_mod_cast this
  let ρ (r : Fin (n + 1)) :
      MvPolynomial (Fin (K + n + 1)) k →ₐ[k] MvPolynomial (Fin (K + n + 1)) k :=
    MvPolynomial.aeval fun m : Fin (K + n + 1) =>
      if m.1 = 0 then (if r.1 = 0 then u else 0)
      else if m.1 < K + 2 then MvPolynomial.X m
      else if m.1 - (K + 2) + 1 < r.1 then 0 else MvPolynomial.X m
  let P (r : Fin (n + 1)) : Ideal A := RingHom.ker ((ρ r).comp A.val).toRingHom
  have hP_prime : ∀ r, (P r).IsPrime := fun r => RingHom.ker_isPrime _
  have hρ_comp : ∀ r : Fin n, (ρ r.succ).comp (ρ r.castSucc) = ρ r.succ := by
    intro r
    apply MvPolynomial.algHom_ext
    intro m
    simp only [AlgHom.comp_apply, ρ, MvPolynomial.aeval_X]
    by_cases hm0 : m.1 = 0
    · have hsucc_ne : r.succ.1 ≠ 0 := Nat.succ_ne_zero r.1
      rw [if_pos hm0, if_pos hm0, if_neg hsucc_ne]
      by_cases hr0 : r.1 = 0
      · have hr0' : r.castSucc.1 = 0 := hr0
        rw [if_pos hr0']
        simp only [u, idxU, MvPolynomial.aeval_X, ↓reduceIte]
      · have hr0' : r.castSucc.1 ≠ 0 := hr0
        rw [if_neg hr0', map_zero]
    · rw [if_neg hm0, if_neg hm0]
      by_cases hm2 : m.1 < K + 2
      · rw [if_pos hm2, if_pos hm2, MvPolynomial.aeval_X, if_neg hm0, if_pos hm2]
      · rw [if_neg hm2, if_neg hm2]
        by_cases hlt : m.1 - (K + 2) + 1 < r.castSucc.1
        · have hlt' : m.1 - (K + 2) + 1 < r.succ.1 := by dsimp [Fin.castSucc, Fin.succ] at *; omega
          rw [if_pos hlt, map_zero, if_pos hlt']
        · rw [if_neg hlt, MvPolynomial.aeval_X, if_neg hm0, if_neg hm2]
  have hstep : ∀ r : Fin n, P r.castSucc < P r.succ := by
    intro r
    refine lt_of_le_of_ne ?_ ?_
    · intro a ha
      change ρ r.succ a.1 = 0
      rw [← hρ_comp r, AlgHom.comp_apply]
      have ha' : ρ r.castSucc a.1 = 0 := ha
      rw [ha', map_zero]
    · intro heq
      by_cases hr0 : r.1 = 0
      · have hmem : uA ∈ P r.succ := by
          change ρ r.succ u = 0
          have hsucc_ne : r.succ.1 ≠ 0 := Nat.succ_ne_zero r.1
          simp only [ρ, u, idxU, MvPolynomial.aeval_X, ↓reduceIte, hsucc_ne]
        rw [← heq] at hmem
        have hval : ρ r.castSucc u = u := by
          have hr0' : r.castSucc.1 = 0 := hr0
          simp only [ρ, u, idxU, MvPolynomial.aeval_X, ↓reduceIte, hr0']
        exact mvPoly_X_ne_zero idxU (hval.symm.trans hmem)
      · let j : Fin (n - 1) := ⟨r.1 - 1, by omega⟩
        have hmem : wA j ∈ P r.succ := by
          change ρ r.succ (w j) = 0
          have h0 : (idxW j).1 ≠ 0 := by dsimp [idxW]; omega
          have h2 : ¬ ((idxW j).1 < K + 2) := by dsimp [idxW]; omega
          have hlt : (idxW j).1 - (K + 2) + 1 < r.succ.1 := by dsimp [idxW, j, Fin.succ]; omega
          simp only [ρ, w, MvPolynomial.aeval_X, h0, ↓reduceIte, h2, hlt]
        rw [← heq] at hmem
        have hval : ρ r.castSucc (w j) = w j := by
          have h0 : (idxW j).1 ≠ 0 := by dsimp [idxW]; omega
          have h2 : ¬ ((idxW j).1 < K + 2) := by dsimp [idxW]; omega
          have hlt : ¬ ((idxW j).1 - (K + 2) + 1 < r.castSucc.1) := by
            dsimp [idxW, j, Fin.castSucc]; omega
          simp only [ρ, w, MvPolynomial.aeval_X, h0, ↓reduceIte, h2, hlt]
        exact mvPoly_X_ne_zero (idxW j) (hval.symm.trans hmem)
  let G : MvPolynomial (Fin (K + 1)) k →ₐ[k] MvPolynomial (Fin (K + n + 1)) k :=
    MvPolynomial.aeval fun i : Fin (K + 1) =>
      Fin.cases v (fun i' : Fin K => v * t i') i
  have hG_inj : Function.Injective G := by
    have hcomp : FY.comp G =
        IsScalarTower.toAlgHom k (MvPolynomial (Fin (K + 1)) k)
          (FractionRing (MvPolynomial (Fin (K + 1)) k)) := by
      apply MvPolynomial.algHom_ext
      intro i
      simp only [AlgHom.comp_apply, G, MvPolynomial.aeval_X]
      change FY (Fin.cases v (fun i' => v * t i') i) =
        algebraMap (MvPolynomial (Fin (K + 1)) k) _ (MvPolynomial.X i)
      refine Fin.cases ?_ ?_ i
      · exact hFY_v
      · intro i'
        exact hFY_vt i'
    intro q₁ q₂ hq
    have h1 := congr_arg FY hq
    change (FY.comp G) q₁ = (FY.comp G) q₂ at h1
    rw [hcomp] at h1
    exact hQ_inj h1
  have hG_ψY : ∀ a : A, G (ψY a) = ρ (Fin.last n) a.1 := by
    rintro ⟨x, hx⟩
    induction hx using Algebra.adjoin_induction with
    | mem y hy =>
      simp only [Finset.mem_coe, S, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton,
        Finset.mem_image, Finset.mem_univ, true_and] at hy
      rcases hy with (((rfl | rfl) | ⟨i, rfl⟩) | ⟨i, rfl⟩) | ⟨j, rfl⟩
      · change G (ψY uA) = ρ (Fin.last n) u
        rw [hψY_u, map_zero]
        have hn0 : (Fin.last n).1 ≠ 0 := by rw [Fin.val_last]; omega
        simp only [ρ, u, idxU, MvPolynomial.aeval_X, ↓reduceIte, hn0]
      · change G (ψY vA) = ρ (Fin.last n) v
        rw [hψY_v]
        have hv1 : G y0 = v := by simp only [G, y0, MvPolynomial.aeval_X, Fin.cases_zero]
        rw [hv1]
        have h0 : idxV.1 ≠ 0 := by dsimp [idxV]; omega
        have h2 : idxV.1 < K + 2 := by dsimp [idxV]; omega
        simp only [ρ, v, MvPolynomial.aeval_X, h0, ↓reduceIte, h2]
      · change G (ψY (utA i)) = ρ (Fin.last n) (u * t i)
        rw [hψY_ut, map_zero, map_mul]
        have hn0 : (Fin.last n).1 ≠ 0 := by rw [Fin.val_last]; omega
        have hu0 : ρ (Fin.last n) u = 0 := by
          simp only [ρ, u, idxU, MvPolynomial.aeval_X, ↓reduceIte, hn0]
        rw [hu0, zero_mul]
      · change G (ψY (vtA i)) = ρ (Fin.last n) (v * t i)
        rw [hψY_vt, map_mul]
        have hvt1 : G (MvPolynomial.X i.succ) = v * t i := by
          simp only [G, MvPolynomial.aeval_X, Fin.cases_succ]
        rw [hvt1]
        have hv_fix : ρ (Fin.last n) v = v := by
          have h0 : idxV.1 ≠ 0 := by dsimp [idxV]; omega
          have h2 : idxV.1 < K + 2 := by dsimp [idxV]; omega
          simp only [ρ, v, MvPolynomial.aeval_X, h0, ↓reduceIte, h2]
        have ht_fix : ρ (Fin.last n) (t i) = t i := by
          have h0 : (idxT i).1 ≠ 0 := by dsimp [idxT]; omega
          have h2 : (idxT i).1 < K + 2 := by dsimp [idxT]; omega
          simp only [ρ, t, MvPolynomial.aeval_X, h0, ↓reduceIte, h2]
        rw [hv_fix, ht_fix]
      · change G (ψY (wA j)) = ρ (Fin.last n) (w j)
        rw [hψY_w, map_zero]
        have h0 : (idxW j).1 ≠ 0 := by dsimp [idxW]; omega
        have h2 : ¬ ((idxW j).1 < K + 2) := by dsimp [idxW]; omega
        have hlt : (idxW j).1 - (K + 2) + 1 < (Fin.last n).1 := by
          rw [Fin.val_last]; dsimp [idxW]; omega
        simp only [ρ, w, MvPolynomial.aeval_X, h0, ↓reduceIte, h2, hlt]
    | algebraMap c =>
      change G (ψY (algebraMap k A c)) = ρ (Fin.last n) (algebraMap k _ c)
      rw [ψY.commutes, G.commutes, (ρ (Fin.last n)).commutes]
    | add x₁ x₂ hx₁ hx₂ ih₁ ih₂ =>
      change G (ψY (⟨x₁, hx₁⟩ + ⟨x₂, hx₂⟩)) = ρ (Fin.last n) (x₁ + x₂)
      rw [map_add, map_add, map_add, ih₁, ih₂]
    | mul x₁ x₂ hx₁ hx₂ ih₁ ih₂ =>
      change G (ψY (⟨x₁, hx₁⟩ * ⟨x₂, hx₂⟩)) = ρ (Fin.last n) (x₁ * x₂)
      rw [map_mul, map_mul, map_mul, ih₁, ih₂]
  have hlast : P (Fin.last n) ≤ I := by
    intro a ha
    have ha' : ρ (Fin.last n) a.1 = 0 := ha
    change ψY a = 0
    apply hG_inj
    rw [hG_ψY a, ha', map_zero]
  have hht_ge : (n : ℕ∞) ≤ I.height := by
    let chain : LTSeries (PrimeSpectrum A) :=
      { length := n
        toFun := fun r => ⟨P r, hP_prime r⟩
        step := hstep }
    exact height_ge_of_ltSeries I chain hlast
  have hht : I.height = (n : ℕ) := le_antisymm hht_le hht_ge
  -- 5. K ≤ maxBlowupFiberDim A I
  let ev0 : MvPolynomial (Fin (K + n + 1)) k →ₐ[k] k :=
    MvPolynomial.aeval (fun _ : Fin (K + n + 1) => (0 : k))
  let m : Ideal A := RingHom.ker (ev0.comp A.val).toRingHom
  have hm_surj : Function.Surjective (ev0.comp A.val).toRingHom := fun c =>
    ⟨algebraMap k A c, by simp [ev0]⟩
  have hm_max : m.IsMaximal := RingHom.ker_isMaximal_of_surjective _ hm_surj
  have huA_memI : uA ∈ I := hψY_u
  let σR : MvPolynomial (Fin (K + n + 1)) k →ₐ[k] MvPolynomial (Fin (K + n + 1)) k :=
    MvPolynomial.aeval fun m : Fin (K + n + 1) =>
      if m.1 < K + 2 then MvPolynomial.X m else u * MvPolynomial.X m
  let σ : A →+* MvPolynomial (Fin (K + n + 1)) k := (σR.comp A.val).toRingHom
  have hσ_uA : σ uA = u := by
    change σR u = u
    have hlt : idxU.1 < K + 2 := by dsimp [idxU]; omega
    simp only [σR, u, MvPolynomial.aeval_X, hlt, ↓reduceIte]
  have hdiv : ∀ b ∈ I, σ uA ∣ σ b := by
    intro b hb
    rw [hσ_uA]
    apply mvPoly_X_dvd_of_aeval_zero idxU (σR b.1)
    let evU0 : MvPolynomial (Fin (K + n + 1)) k →ₐ[k] MvPolynomial (Fin (K + n + 1)) k :=
      MvPolynomial.aeval (fun i : Fin (K + n + 1) =>
        if i = idxU then (0 : MvPolynomial (Fin (K + n + 1)) k) else MvPolynomial.X i)
    have hcomp : evU0.comp σR = ρ (Fin.last n) := by
      apply MvPolynomial.algHom_ext
      intro i
      simp only [AlgHom.comp_apply, σR, evU0, ρ, MvPolynomial.aeval_X]
      by_cases hi0 : i.1 = 0
      · have hi_eq : i = idxU := Fin.ext hi0
        subst hi_eq
        have hlt : idxU.1 < K + 2 := by dsimp [idxU]; omega
        have hn0 : (Fin.last n).1 ≠ 0 := by rw [Fin.val_last]; omega
        simp only [hlt, ↓reduceIte, MvPolynomial.aeval_X, idxU, hn0]
      · have hi_ne : i ≠ idxU := fun h => hi0 (congr_arg Fin.val h)
        by_cases hi2 : i.1 < K + 2
        · simp only [hi2, ↓reduceIte, MvPolynomial.aeval_X, hi_ne, hi0]
        · have hlt : i.1 - (K + 2) + 1 < (Fin.last n).1 := by
            rw [Fin.val_last]; have := i.2; omega
          simp only [hi2, ↓reduceIte, map_mul, u, MvPolynomial.aeval_X, zero_mul, hi0, hlt]
    change (evU0.comp σR) b.1 = 0
    rw [hcomp, ← hG_ψY b]
    have hb' : ψY b = 0 := hb
    rw [hb', map_zero]
  obtain ⟨ψ, hψA, hψfrac⟩ :=
    exists_blowupChart_hom I uA huA_ne σ (by rw [hσ_uA]; exact mvPoly_X_ne_zero idxU) hdiv
  let π : MvPolynomial (Fin (K + n + 1)) k →ₐ[k] MvPolynomial (Fin K) k :=
    MvPolynomial.aeval fun i : Fin (K + n + 1) =>
      if h1 : 2 ≤ i.1 then
        if h2 : i.1 < K + 2 then MvPolynomial.X ⟨i.1 - 2, by omega⟩ else 0
      else 0
  let χ : blowupChart A I uA →+* MvPolynomial (Fin K) k := π.toRingHom.comp ψ
  have hπσ_eq : ∀ a : A, π (σR a.1) = MvPolynomial.C (ev0 a.1) := by
    rintro ⟨x, hx⟩
    induction hx using Algebra.adjoin_induction with
    | mem y hy =>
      simp only [Finset.mem_coe, S, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton,
        Finset.mem_image, Finset.mem_univ, true_and] at hy
      have hπu : π u = 0 := by
        have h1 : ¬ (2 ≤ idxU.1) := by dsimp [idxU]; omega
        simp only [π, u, MvPolynomial.aeval_X, h1, ↓reduceDIte]
      have hπv : π v = 0 := by
        have h1 : ¬ (2 ≤ idxV.1) := by dsimp [idxV]; omega
        simp only [π, v, MvPolynomial.aeval_X, h1, ↓reduceDIte]
      have hσu : σR u = u := by
        have hlt : idxU.1 < K + 2 := by dsimp [idxU]; omega
        simp only [σR, u, MvPolynomial.aeval_X, hlt, ↓reduceIte]
      have hσv : σR v = v := by
        have hlt : idxV.1 < K + 2 := by dsimp [idxV]; omega
        simp only [σR, v, MvPolynomial.aeval_X, hlt, ↓reduceIte]
      have hev0_X : ∀ m : Fin (K + n + 1), ev0 (MvPolynomial.X m) = 0 := fun m =>
        MvPolynomial.aeval_X _ m
      rcases hy with (((rfl | rfl) | ⟨i, rfl⟩) | ⟨i, rfl⟩) | ⟨j, rfl⟩
      · rw [hσu, hπu, hev0_X, map_zero]
      · rw [hσv, hπv, hev0_X, map_zero]
      · rw [map_mul, map_mul, hσu, hπu, zero_mul, map_mul, hev0_X, zero_mul, map_zero]
      · rw [map_mul, map_mul, hσv, hπv, zero_mul, map_mul, hev0_X, zero_mul, map_zero]
      · have h2 : ¬ ((idxW j).1 < K + 2) := by dsimp [idxW]; omega
        have hσw : σR (w j) = u * w j := by
          simp only [σR, w, MvPolynomial.aeval_X, h2, ↓reduceIte]
        rw [hσw, map_mul, hπu, zero_mul, hev0_X, map_zero]
    | algebraMap c =>
      simp only [σR, π, ev0, MvPolynomial.algebraMap_eq, MvPolynomial.aeval_C,
        Algebra.algebraMap_self, RingHom.id_apply]
    | add x₁ x₂ _ _ ih₁ ih₂ =>
      rw [map_add, map_add, map_add, map_add, ih₁, ih₂]
    | mul x₁ x₂ _ _ ih₁ ih₂ =>
      rw [map_mul, map_mul, map_mul, map_mul, ih₁, ih₂]
  have hkill : ∀ x ∈ m, χ (algebraMap A (blowupChart A I uA) x) = 0 := by
    intro x hx
    change π (ψ (algebraMap A _ x)) = 0
    rw [hψA]
    change π (σR x.1) = 0
    rw [hπσ_eq x]
    have hx' : ev0 x.1 = 0 := hx
    rw [hx', map_zero]
  have hsurj : Function.Surjective χ := by
    intro p
    induction p using MvPolynomial.induction_on with
    | C c =>
      refine ⟨algebraMap A _ (algebraMap k A c), ?_⟩
      change π (ψ (algebraMap A _ (algebraMap k A c))) = MvPolynomial.C c
      rw [hψA]
      change π (σR (algebraMap k _ c)) = MvPolynomial.C c
      simp only [σR, π, MvPolynomial.algebraMap_eq, MvPolynomial.aeval_C]
    | add p₁ p₂ ih₁ ih₂ =>
      obtain ⟨b₁, hb₁⟩ := ih₁
      obtain ⟨b₂, hb₂⟩ := ih₂
      exact ⟨b₁ + b₂, by rw [map_add, hb₁, hb₂]⟩
    | mul_X p₁ i ih =>
      obtain ⟨b₁, hb₁⟩ := ih
      have hutI : utA i ∈ I := hψY_ut i
      let xi : blowupChart A I uA :=
        ⟨algebraMap A (FractionRing A) (utA i) / algebraMap A (FractionRing A) uA,
          Algebra.subset_adjoin ⟨utA i, hutI, rfl⟩⟩
      have hψxi : ψ xi = t i := by
        have h1 := hψfrac (utA i) hutI
        rw [hσ_uA] at h1
        have hσut : σ (utA i) = u * t i := by
          change σR (u * t i) = u * t i
          rw [map_mul]
          have h1u : idxU.1 < K + 2 := by dsimp [idxU]; omega
          have h1t : (idxT i).1 < K + 2 := by dsimp [idxT]; omega
          simp only [σR, u, t, MvPolynomial.aeval_X, h1u, h1t, ↓reduceIte]
        rw [hσut] at h1
        exact mul_left_cancel₀ (mvPoly_X_ne_zero idxU) h1
      refine ⟨b₁ * xi, ?_⟩
      rw [map_mul, hb₁]
      congr 1
      change π (ψ xi) = MvPolynomial.X i
      rw [hψxi]
      have hge2 : 2 ≤ (idxT i).1 := by dsimp [idxT]; omega
      have hlt2 : (idxT i).1 < K + 2 := by dsimp [idxT]; omega
      simp only [π, t, MvPolynomial.aeval_X, hge2, ↓reduceDIte, hlt2]
      have hidx : (⟨(idxT i).1 - 2, by omega⟩ : Fin K) = i :=
        Fin.ext (by dsimp [idxT]; omega)
      rw [hidx]
  have hdim_K : ringKrullDim (MvPolynomial (Fin K) k) = ((K : ℕ) : WithBot ℕ∞) := by
    rw [ringKrullDim_mvPolynomial_field k (Fin K), Nat.card_fin]
  have hge_dim : ((K : ℕ) : WithBot ℕ∞) ≤ maxBlowupFiberDim A I := by
    calc ((K : ℕ) : WithBot ℕ∞)
        = ringKrullDim (MvPolynomial (Fin K) k) := hdim_K.symm
      _ ≤ chartFiberDim A I m uA := chartFiberDim_ge_of_surjective_hom I m uA χ hsurj hkill
      _ ≤ blowupFiberDim A I m :=
          le_iSup_of_le uA (le_iSup_of_le huA_memI (le_iSup_of_le huA_ne le_rfl))
      _ ≤ maxBlowupFiberDim A I := le_iSup_of_le m (le_iSup_of_le hm_max le_rfl)
  exact ⟨A, I, hA_ft, hI_prime, hht, ⟨eY⟩, hge_dim⟩

end Part2


/-! ### Section 5: Part (3b) — Smooth `X = 𝔸^N`, fixed codimension `n ≥ 2`, unbounded fiber dimension -/

section Part3b

private abbrev σ3b (K n : ℕ) := (Fin K × Fin (K + 1)) ⊕ Fin (n - 2)
private abbrev τ3b (K : ℕ) := (Fin K × Fin (K - 1)) ⊕ (Fin (K - 1) × Fin (K + 1))

private noncomputable def phi3b (k : Type) [Field k] (K n : ℕ) :
    MvPolynomial (σ3b K n) k →ₐ[k] MvPolynomial (τ3b K) k :=
  MvPolynomial.aeval fun v =>
    match v with
    | Sum.inl (i, j) =>
      ∑ ℓ : Fin (K - 1), MvPolynomial.X (Sum.inl (i, ℓ)) * MvPolynomial.X (Sum.inr (ℓ, j))
    | Sum.inr _ => 0

private noncomputable def minor3b (k : Type) [Field k] (K n : ℕ) (c : Fin (K + 1)) :
    MvPolynomial (σ3b K n) k :=
  (Matrix.of fun (i j : Fin K) => MvPolynomial.X (Sum.inl (i, c.succAbove j))).det

private lemma minor3b_mem_ker (k : Type) [Field k] (K n : ℕ) (hK : 2 ≤ K) (c : Fin (K + 1)) :
    minor3b k K n c ∈ RingHom.ker (phi3b k K n).toRingHom := by
  change (phi3b k K n) (minor3b k K n c) = 0
  unfold minor3b
  change (phi3b k K n).toRingHom
    ((Matrix.of fun (i j : Fin K) => MvPolynomial.X (Sum.inl (i, c.succAbove j))).det) = 0
  rw [RingHom.map_det]
  let U : Matrix (Fin K) (Fin K) (MvPolynomial (τ3b K) k) :=
    Matrix.of fun i t => if h : t.1 < K - 1 then MvPolynomial.X (Sum.inl (i, ⟨t.1, h⟩)) else 0
  let V : Matrix (Fin K) (Fin K) (MvPolynomial (τ3b K) k) :=
    Matrix.of fun t j =>
      if h : t.1 < K - 1 then MvPolynomial.X (Sum.inr (⟨t.1, h⟩, c.succAbove j)) else 0
  have hmat :
      (phi3b k K n).toRingHom.mapMatrix
        (Matrix.of fun (i j : Fin K) => MvPolynomial.X (Sum.inl (i, c.succAbove j))) = U * V := by
    apply Matrix.ext
    intro i j
    simp only [RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.of_apply, AlgHom.toRingHom_eq_coe,
      RingHom.coe_coe, phi3b, MvPolynomial.aeval_X, Matrix.mul_apply, U, V]
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun t : Fin K => t.1 < K - 1)]
    have hzero :
        ∑ t ∈ Finset.univ.filter (fun t : Fin K => ¬ t.1 < K - 1),
          (if h : t.1 < K - 1 then MvPolynomial.X (Sum.inl (i, ⟨t.1, h⟩)) else (0 : MvPolynomial (τ3b K) k)) *
          (if h : t.1 < K - 1 then MvPolynomial.X (Sum.inr (⟨t.1, h⟩, c.succAbove j)) else 0) = 0 := by
      refine Finset.sum_eq_zero fun t ht => ?_
      have hnt : ¬ t.1 < K - 1 := (Finset.mem_filter.mp ht).2
      simp [hnt]
    rw [hzero, add_zero]
    symm
    exact Finset.sum_bij (fun (t : Fin K) ht => (⟨t.1, (Finset.mem_filter.mp ht).2⟩ : Fin (K - 1)))
      (fun _ _ => Finset.mem_univ _)
      (fun _ _ _ _ h => Fin.ext (congr_arg (Fin.val : Fin (K - 1) → ℕ) h))
      (fun ℓ _ => ⟨⟨ℓ.1, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ℓ.2⟩, rfl⟩)
      (fun t ht => by have hlt : t.1 < K - 1 := (Finset.mem_filter.mp ht).2; simp [hlt])
  rw [hmat, Matrix.det_mul]
  have hU0 : U.det = 0 :=
    Matrix.det_eq_zero_of_column_eq_zero ⟨K - 1, by omega⟩ (fun i => by simp [U])
  rw [hU0, zero_mul]

private noncomputable def sigma3b (k : Type) [Field k] (K n : ℕ) :
    MvPolynomial (σ3b K n) k →ₐ[k] MvPolynomial (Fin (K + 1)) k :=
  MvPolynomial.aeval fun v =>
    match v with
    | Sum.inl (i, j) =>
      if j.1 < K then (if i.1 = j.1 then MvPolynomial.X 0 else 0)
      else MvPolynomial.X 0 * MvPolynomial.X i.succ
    | Sum.inr _ => 0

private lemma sigma3b_minor_last (k : Type) [Field k] (K n : ℕ) :
    sigma3b k K n (minor3b k K n (Fin.last K)) = (MvPolynomial.X 0) ^ K := by
  unfold minor3b
  change (sigma3b k K n).toRingHom
    ((Matrix.of fun (i j : Fin K) => MvPolynomial.X (Sum.inl (i, (Fin.last K).succAbove j))).det) = _
  rw [RingHom.map_det]
  have hmat :
      (sigma3b k K n).toRingHom.mapMatrix
        (Matrix.of fun (i j : Fin K) => MvPolynomial.X (Sum.inl (i, (Fin.last K).succAbove j))) =
      Matrix.diagonal (fun _ : Fin K => MvPolynomial.X (0 : Fin (K + 1))) := by
    ext i j
    simp only [RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.of_apply, AlgHom.toRingHom_eq_coe,
      RingHom.coe_coe, sigma3b, MvPolynomial.aeval_X, Fin.succAbove_last, Fin.val_castSucc, j.2,
      ↓reduceIte, Matrix.diagonal_apply]
    by_cases hij : i = j
    · subst hij; simp
    · have hne : i.1 ≠ j.1 := fun h => hij (Fin.ext h)
      simp [hij, hne]
  rw [hmat, Matrix.det_diagonal, Finset.prod_const, Finset.card_univ, Fintype.card_fin]

private lemma minor3b_last_ne_zero (k : Type) [Field k] (K n : ℕ) :
    minor3b k K n (Fin.last K) ≠ 0 := by
  intro h
  have h1 := congr_arg (sigma3b k K n) h
  rw [map_zero, sigma3b_minor_last] at h1
  exact pow_ne_zero K (mvPoly_X_ne_zero (0 : Fin (K + 1))) h1

private lemma sigma3b_minor_castSucc (k : Type) [Field k] (K n : ℕ) (hK : 2 ≤ K) (i₀ : Fin K) :
    ∃ s : ℤˣ,
      sigma3b k K n (minor3b k K n i₀.castSucc) =
        s • ((MvPolynomial.X 0) ^ K * MvPolynomial.X i₀.succ) := by
  unfold minor3b
  change ∃ s : ℤˣ, (sigma3b k K n).toRingHom
    ((Matrix.of fun (i j : Fin K) => MvPolynomial.X (Sum.inl (i, i₀.castSucc.succAbove j))).det) = _
  let A : Matrix (Fin K) (Fin K) (MvPolynomial (Fin (K + 1)) k) :=
    (sigma3b k K n).toRingHom.mapMatrix
      (Matrix.of fun (i j : Fin K) => MvPolynomial.X (Sum.inl (i, i₀.castSucc.succAbove j)))
  have hA : ∀ i j : Fin K, A i j =
      if (i₀.castSucc.succAbove j).1 < K then
        (if i.1 = (i₀.castSucc.succAbove j).1 then MvPolynomial.X 0 else 0)
      else MvPolynomial.X 0 * MvPolynomial.X i.succ := by
    intro i j
    simp only [A, RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.of_apply,
      AlgHom.toRingHom_eq_coe, RingHom.coe_coe, sigma3b, MvPolynomial.aeval_X]
  let f0 : Fin K → Fin K := fun j =>
    if h1 : j.1 < i₀.1 then j
    else if h2 : j.1 < K - 1 then ⟨j.1 + 1, by omega⟩
    else i₀
  let g0 : Fin K → Fin K := fun i =>
    if h1 : i.1 < i₀.1 then i
    else if h2 : i.1 = i₀.1 then ⟨K - 1, by omega⟩
    else ⟨i.1 - 1, by omega⟩
  have hfg : Function.LeftInverse g0 f0 := by
    intro j
    dsimp only [f0, g0]
    by_cases h1 : j.1 < i₀.1
    · rw [dif_pos h1, dif_pos h1]
    · by_cases h2 : j.1 < K - 1
      · rw [dif_neg h1, dif_pos h2]
        have hlt : ¬ ((⟨j.1 + 1, by omega⟩ : Fin K).1 < i₀.1) := by dsimp; omega
        have hne : ¬ ((⟨j.1 + 1, by omega⟩ : Fin K).1 = i₀.1) := by dsimp; omega
        rw [dif_neg hlt, dif_neg hne]
        exact Fin.ext rfl
      · rw [dif_neg h1, dif_neg h2, dif_neg (lt_irrefl _), dif_pos rfl]
        exact Fin.ext (by dsimp; omega)
  have hgf : Function.RightInverse g0 f0 := by
    intro i
    dsimp only [f0, g0]
    by_cases h1 : i.1 < i₀.1
    · rw [dif_pos h1, dif_pos h1]
    · by_cases h2 : i.1 = i₀.1
      · rw [dif_neg h1, dif_pos h2]
        have hlt1 : ¬ ((⟨K - 1, by omega⟩ : Fin K).1 < i₀.1) := by dsimp; omega
        have hlt2 : ¬ ((⟨K - 1, by omega⟩ : Fin K).1 < K - 1) := by dsimp; omega
        rw [dif_neg hlt1, dif_neg hlt2]
        exact Fin.ext h2.symm
      · rw [dif_neg h1, dif_neg h2]
        have hlt1 : ¬ ((⟨i.1 - 1, by omega⟩ : Fin K).1 < i₀.1) := by dsimp; omega
        have hlt2 : (⟨i.1 - 1, by omega⟩ : Fin K).1 < K - 1 := by dsimp; omega
        rw [dif_neg hlt1, dif_pos hlt2]
        exact Fin.ext (by dsimp; omega)
  let π₀ : Equiv.Perm (Fin K) := ⟨f0, g0, hfg, hgf⟩
  have hsucc_lt : ∀ j : Fin K, j.1 < K - 1 →
      (i₀.castSucc.succAbove j).1 = (π₀ j).1 ∧ (i₀.castSucc.succAbove j).1 < K := by
    intro j hj
    by_cases h1 : j.1 < i₀.1
    · have hlt : j.castSucc < i₀.castSucc := by
        rw [Fin.lt_def]; exact h1
      rw [Fin.succAbove_of_castSucc_lt _ _ hlt]
      refine ⟨?_, by simp⟩
      simp only [Fin.val_castSucc, π₀, Equiv.coe_fn_mk, f0, h1, ↓reduceDIte]
    · have hle : i₀.castSucc ≤ j.castSucc := by
        rw [Fin.le_def]; exact Nat.le_of_not_lt h1
      rw [Fin.succAbove_of_le_castSucc _ _ hle]
      refine ⟨?_, by simp; omega⟩
      simp only [Fin.val_succ, π₀, Equiv.coe_fn_mk, f0, h1, hj, ↓reduceDIte]
  have hsucc_last : (i₀.castSucc.succAbove ⟨K - 1, by omega⟩).1 = K := by
    have hle : i₀.castSucc ≤ (⟨K - 1, by omega⟩ : Fin K).castSucc := by
      simp [Fin.le_def]; omega
    rw [Fin.succAbove_of_le_castSucc _ _ hle]
    simp; omega
  refine ⟨Equiv.Perm.sign π₀, ?_⟩
  rw [RingHom.map_det]
  change A.det = _
  rw [Matrix.det_apply]
  have hsum :
      ∑ π : Equiv.Perm (Fin K), Equiv.Perm.sign π • ∏ j : Fin K, A (π j) j =
        Equiv.Perm.sign π₀ • ∏ j : Fin K, A (π₀ j) j := by
    refine Finset.sum_eq_single π₀ ?_ (fun h => absurd (Finset.mem_univ _) h)
    intro π _ hne
    suffices h0 : ∏ j : Fin K, A (π j) j = 0 by simp [h0]
    by_contra hprod
    have hne_each : ∀ j : Fin K, A (π j) j ≠ 0 := by
      intro j hj
      exact hprod (Finset.prod_eq_zero (Finset.mem_univ j) hj)
    have hagree : ∀ j : Fin K, j.1 < K - 1 → π j = π₀ j := by
      intro j hj
      obtain ⟨heq, hlt⟩ := hsucc_lt j hj
      have hAj := hne_each j
      rw [hA, if_pos hlt] at hAj
      by_contra hneq
      have hv : (π j).1 ≠ (i₀.castSucc.succAbove j).1 := by
        rw [heq]; intro h; exact hneq (Fin.ext h)
      exact hAj (if_neg hv)
    apply hne
    ext j
    by_cases hj : j.1 < K - 1
    · exact congr_arg Fin.val (hagree j hj)
    · have hj_eq : j = ⟨K - 1, by omega⟩ := Fin.ext (by dsimp; omega)
      rw [hj_eq]
      by_contra hlast_ne
      have hne_fin : π ⟨K - 1, by omega⟩ ≠ π₀ ⟨K - 1, by omega⟩ := fun h => hlast_ne (congr_arg Fin.val h)
      let j' : Fin K := π₀.symm (π ⟨K - 1, by omega⟩)
      have hj'_ne : j' ≠ ⟨K - 1, by omega⟩ := by
        intro heq
        apply hne_fin
        have := congr_arg π₀ heq
        simpa [j'] using this
      have hj'_lt : j'.1 < K - 1 := by
        have := j'.2
        have hne_val : j'.1 ≠ K - 1 := fun h => hj'_ne (Fin.ext h)
        omega
      have h1 := hagree j' hj'_lt
      have h2 : π₀ j' = π ⟨K - 1, by omega⟩ := π₀.apply_symm_apply _
      rw [h2] at h1
      exact hj'_ne (π.injective h1)
  rw [hsum]
  congr 1
  have hprod_eq : ∏ j : Fin K, A (π₀ j) j = (MvPolynomial.X 0) ^ K * MvPolynomial.X i₀.succ := by
    let jLast : Fin K := ⟨K - 1, by omega⟩
    rw [← Finset.mul_prod_erase Finset.univ (fun j => A (π₀ j) j) (Finset.mem_univ jLast)]
    have hlast_val : A (π₀ jLast) jLast = MvPolynomial.X 0 * MvPolynomial.X i₀.succ := by
      rw [hA, hsucc_last, if_neg (lt_irrefl K)]
      have hπlast : π₀ jLast = i₀ := by
        simp only [π₀, Equiv.coe_fn_mk, f0, jLast]
        have h1 : ¬ (K - 1 < i₀.1) := by omega
        rw [dif_neg h1, dif_neg (lt_irrefl _)]
      rw [hπlast]
    have hrest_val : ∀ j ∈ Finset.univ.erase jLast, A (π₀ j) j = MvPolynomial.X 0 := by
      intro j hj
      have hj_ne : j ≠ jLast := (Finset.mem_erase.mp hj).1
      have hj_lt : j.1 < K - 1 := by
        have hne_val : j.1 ≠ K - 1 := fun h => hj_ne (Fin.ext h)
        omega
      obtain ⟨heq, hlt⟩ := hsucc_lt j hj_lt
      rw [hA, if_pos hlt, if_pos heq.symm]
    rw [hlast_val, Finset.prod_congr rfl hrest_val, Finset.prod_const,
      Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin]
    have hpow : (MvPolynomial.X (0 : Fin (K + 1)) : MvPolynomial (Fin (K + 1)) k) *
        (MvPolynomial.X 0) ^ (K - 1) = (MvPolynomial.X 0) ^ K := by
      rw [← pow_succ']
      congr 1; omega
    calc (MvPolynomial.X 0 * MvPolynomial.X i₀.succ) * (MvPolynomial.X 0) ^ (K - 1)
        = (MvPolynomial.X 0 * (MvPolynomial.X 0) ^ (K - 1)) * MvPolynomial.X i₀.succ := by ring
      _ = (MvPolynomial.X 0) ^ K * MvPolynomial.X i₀.succ := by rw [hpow]
  exact hprod_eq

private lemma sigma3b_dvd_of_mem_ker (k : Type) [Field k] (K n : ℕ) (hK : 2 ≤ K)
    {f : MvPolynomial (σ3b K n) k} (hf : f ∈ RingHom.ker (phi3b k K n).toRingHom) :
    (MvPolynomial.X 0) ^ K ∣ sigma3b k K n f := by
  let τMap : MvPolynomial (σ3b K n) k →ₐ[k] MvPolynomial (Fin K) (MvPolynomial (Fin (K + 1)) k) :=
    MvPolynomial.aeval fun v =>
      match v with
      | Sum.inl (i, j) =>
        if j.1 < K then (if i.1 = j.1 then MvPolynomial.X i else 0)
        else MvPolynomial.X i * MvPolynomial.C (MvPolynomial.X i.succ)
      | Sum.inr _ => 0
  let evalDiag :
      MvPolynomial (Fin K) (MvPolynomial (Fin (K + 1)) k) →ₐ[MvPolynomial (Fin (K + 1)) k]
        MvPolynomial (Fin (K + 1)) k :=
    MvPolynomial.aeval (fun _ : Fin K => MvPolynomial.X (0 : Fin (K + 1)))
  have heval_comp : (evalDiag.restrictScalars k).comp τMap = sigma3b k K n := by
    apply MvPolynomial.algHom_ext
    intro v
    cases v with
    | inl p =>
      rcases p with ⟨i, j⟩
      simp only [AlgHom.comp_apply, AlgHom.coe_restrictScalars', τMap, evalDiag, sigma3b,
        MvPolynomial.aeval_X]
      by_cases hj : j.1 < K
      · rw [if_pos hj, if_pos hj]
        by_cases hij : i.1 = j.1
        · simp [hij]
        · simp [hij]
      · rw [if_neg hj, if_neg hj, map_mul, MvPolynomial.aeval_X, MvPolynomial.aeval_C]
        rfl
    | inr t =>
      simp [τMap, evalDiag, sigma3b]
  have hkill_zero : ∀ i₀ : Fin K,
      MvPolynomial.aeval (R := MvPolynomial (Fin (K + 1)) k)
        (fun i : Fin K =>
          if i = i₀ then (0 : MvPolynomial (Fin K) (MvPolynomial (Fin (K + 1)) k))
          else MvPolynomial.X i) (τMap f) = 0 := by
    intro i₀
    let rowOf : Fin (K - 1) → Fin K := fun ℓ =>
      if ℓ.1 < i₀.1 then ⟨ℓ.1, by omega⟩ else ⟨ℓ.1 + 1, by omega⟩
    let ψKill : MvPolynomial (τ3b K) k →ₐ[k] MvPolynomial (Fin K) (MvPolynomial (Fin (K + 1)) k) :=
      MvPolynomial.aeval fun v =>
        match v with
        | Sum.inl (i, ℓ) => if i = rowOf ℓ then MvPolynomial.X i else 0
        | Sum.inr (ℓ, j) =>
          if j.1 < K then (if (rowOf ℓ).1 = j.1 then 1 else 0)
          else MvPolynomial.C (MvPolynomial.X (rowOf ℓ).succ)
    let killMap :
        MvPolynomial (Fin K) (MvPolynomial (Fin (K + 1)) k) →ₐ[MvPolynomial (Fin (K + 1)) k]
          MvPolynomial (Fin K) (MvPolynomial (Fin (K + 1)) k) :=
      MvPolynomial.aeval (fun i : Fin K => if i = i₀ then 0 else MvPolynomial.X i)
    have hfac : (killMap.restrictScalars k).comp τMap = ψKill.comp (phi3b k K n) := by
      apply MvPolynomial.algHom_ext
      intro v
      cases v with
      | inl p =>
        rcases p with ⟨i, j⟩
        simp only [AlgHom.comp_apply, AlgHom.coe_restrictScalars', τMap, killMap, phi3b, ψKill,
          MvPolynomial.aeval_X, map_sum, map_mul]
        by_cases hi : i = i₀
        · subst hi
          have hL :
              (MvPolynomial.aeval (R := MvPolynomial (Fin (K + 1)) k) fun x : Fin K => if x = i then (0 : MvPolynomial (Fin K) (MvPolynomial (Fin (K + 1)) k)) else MvPolynomial.X x)
                (if j.1 < K then (if i.1 = j.1 then MvPolynomial.X i else 0)
                 else MvPolynomial.X i * MvPolynomial.C (MvPolynomial.X i.succ)) = 0 := by
            by_cases hj : j.1 < K
            · rw [if_pos hj]
              by_cases hij : i.1 = j.1
              · simp [hij]
              · simp [hij]
            · rw [if_neg hj, map_mul, MvPolynomial.aeval_X, if_pos rfl, zero_mul]
          rw [hL]
          symm
          refine Finset.sum_eq_zero fun ℓ _ => ?_
          have hne : i ≠ rowOf ℓ := by
            dsimp only [rowOf]
            by_cases hlt : ℓ.1 < i.1
            · rw [if_pos hlt]; intro h; have := congr_arg Fin.val h; dsimp at this; omega
            · rw [if_neg hlt]; intro h; have := congr_arg Fin.val h; dsimp at this; omega
          simp [hne]
        · let ℓ₀ : Fin (K - 1) :=
            if hlt : i.1 < i₀.1 then ⟨i.1, by omega⟩ else ⟨i.1 - 1, by omega⟩
          have hrow_eq : rowOf ℓ₀ = i := by
            dsimp only [rowOf, ℓ₀]
            by_cases hlt : i.1 < i₀.1
            · simp [hlt]
            · have hne : i.1 ≠ i₀.1 := fun h => hi (Fin.ext h)
              have hnot : ¬ ((⟨i.1 - 1, by omega⟩ : Fin (K - 1)).1 < i₀.1) := by dsimp; omega
              rw [dif_neg hlt, if_neg hnot]
              exact Fin.ext (by dsimp; omega)
          have hrow_inj : Function.Injective rowOf := by
            intro a b hab
            dsimp only [rowOf] at hab
            by_cases ha : a.1 < i₀.1 <;> by_cases hb : b.1 < i₀.1 <;>
              simp only [ha, hb, ↓reduceIte] at hab <;>
              have hval := congr_arg Fin.val hab <;>
              dsimp at hval <;>
              exact Fin.ext (by omega)
          have hR :
              ∑ ℓ : Fin (K - 1),
                (if i = rowOf ℓ then MvPolynomial.X i else 0) *
                (if j.1 < K then (if (rowOf ℓ).1 = j.1 then 1 else 0)
                 else MvPolynomial.C (MvPolynomial.X (rowOf ℓ).succ)) =
              (MvPolynomial.X i : MvPolynomial (Fin K) (MvPolynomial (Fin (K + 1)) k)) *
                (if j.1 < K then (if i.1 = j.1 then 1 else 0)
                 else MvPolynomial.C (MvPolynomial.X i.succ)) := by
            rw [Finset.sum_eq_single ℓ₀]
            · rw [hrow_eq, if_pos rfl]
            · intro ℓ _ hℓ
              have hne : i ≠ rowOf ℓ := fun h => hℓ (hrow_inj (hrow_eq.trans h)).symm
              simp [hne]
            · intro h; exact absurd (Finset.mem_univ _) h
          rw [hR]
          by_cases hj : j.1 < K
          · rw [if_pos hj, if_pos hj]
            by_cases hij : i.1 = j.1
            · simp [hij, hi]
            · simp [hij]
          · rw [if_neg hj, if_neg hj, map_mul, MvPolynomial.aeval_X, if_neg hi,
              MvPolynomial.aeval_C]
            rfl
      | inr t =>
        simp [τMap, killMap, phi3b, ψKill]
    have h1 := AlgHom.congr_fun hfac f
    simp only [AlgHom.comp_apply, AlgHom.coe_restrictScalars'] at h1
    have hf0 : phi3b k K n f = 0 := hf
    rw [hf0, map_zero] at h1
    exact h1
  have hsupp_pos : ∀ d ∈ (τMap f).support, ∀ i₀ : Fin K, 1 ≤ d i₀ := by
    intro d hd i₀
    by_contra hlt
    have hd0 : d i₀ = 0 := by omega
    have hk := congr_arg (MvPolynomial.coeff d) (hkill_zero i₀)
    rw [MvPolynomial.coeff_zero] at hk
    have hcoeff_eq :
        MvPolynomial.coeff d
          (MvPolynomial.aeval (R := MvPolynomial (Fin (K + 1)) k)
            (fun i : Fin K => if i = i₀ then 0 else MvPolynomial.X i) (τMap f)) =
        MvPolynomial.coeff d (τMap f) := by
      conv_lhs => rw [(τMap f).as_sum]
      rw [map_sum, MvPolynomial.coeff_sum]
      rw [Finset.sum_eq_single d]
      · rw [MvPolynomial.aeval_monomial]
        have hprod :
            (d.prod fun i e => (if i = i₀ then (0 : MvPolynomial (Fin K) (MvPolynomial (Fin (K + 1)) k)) else MvPolynomial.X i) ^ e) =
            MvPolynomial.monomial d 1 := by
          rw [MvPolynomial.monomial_eq, map_one, one_mul]
          refine Finsupp.prod_congr fun i hi => ?_
          have hne : i ≠ i₀ := fun h => by subst h; exact Finsupp.mem_support_iff.mp hi hd0
          rw [if_neg hne]
        rw [hprod, MvPolynomial.algebraMap_eq, MvPolynomial.C_mul_monomial, mul_one, MvPolynomial.coeff_monomial, if_pos rfl]
      · intro b _ hbd
        rw [MvPolynomial.aeval_monomial]
        by_cases hb0 : b i₀ = 0
        · have hprod :
              (b.prod fun i e => (if i = i₀ then (0 : MvPolynomial (Fin K) (MvPolynomial (Fin (K + 1)) k)) else MvPolynomial.X i) ^ e) =
              MvPolynomial.monomial b 1 := by
            rw [MvPolynomial.monomial_eq, map_one, one_mul]
            refine Finsupp.prod_congr fun i hi => ?_
            have hne : i ≠ i₀ := fun h => by subst h; exact Finsupp.mem_support_iff.mp hi hb0
            rw [if_neg hne]
          rw [hprod, MvPolynomial.algebraMap_eq, MvPolynomial.C_mul_monomial, mul_one, MvPolynomial.coeff_monomial, if_neg hbd]
        · have hmem : i₀ ∈ b.support := Finsupp.mem_support_iff.mpr hb0
          have hprod0 :
              (b.prod fun i e => (if i = i₀ then (0 : MvPolynomial (Fin K) (MvPolynomial (Fin (K + 1)) k)) else MvPolynomial.X i) ^ e) = 0 := by
            unfold Finsupp.prod
            refine Finset.prod_eq_zero hmem ?_
            dsimp only
            rw [if_pos rfl, zero_pow hb0]
          rw [hprod0, mul_zero, MvPolynomial.coeff_zero]
      · intro hnot; exact absurd hd hnot
    rw [hcoeff_eq] at hk
    exact MvPolynomial.mem_support_iff.mp hd hk
  have hev : sigma3b k K n f = evalDiag (τMap f) := by
    have := AlgHom.congr_fun heval_comp f
    simpa [AlgHom.comp_apply] using this.symm
  rw [hev, (τMap f).as_sum, map_sum]
  refine Finset.dvd_sum fun d hd => ?_
  rw [MvPolynomial.aeval_monomial]
  have hprod_eq :
      (d.prod fun (_ : Fin K) e => (MvPolynomial.X (0 : Fin (K + 1)) : MvPolynomial (Fin (K + 1)) k) ^ e) =
      (MvPolynomial.X 0) ^ (∑ i : Fin K, d i) := by
    unfold Finsupp.prod
    rw [Finset.prod_pow_eq_pow_sum]
    congr 1
    rw [← Finset.sum_subset (Finset.subset_univ d.support)]
    intro i _ hi
    exact Finsupp.notMem_support_iff.mp hi
  rw [hprod_eq]
  have hle : K ≤ ∑ i : Fin K, d i := by
    calc K = ∑ _ : Fin K, 1 := by simp
      _ ≤ ∑ i : Fin K, d i := Finset.sum_le_sum fun i _ => hsupp_pos d hd i
  exact dvd_mul_of_dvd_right (pow_dvd_pow _ hle) _

private lemma height_le_map_ringEquiv {A B : Type*} [CommRing A] [CommRing B]
    (f : A ≃+* B) (P : Ideal A) [P.IsPrime] :
    P.height ≤ (P.map f.toRingHom).height := by
  have hPmap : (P.map f.toRingHom).IsPrime := Ideal.map_isPrime_of_equiv f
  change (⟨P, ‹P.IsPrime›⟩ : PrimeSpectrum A).asIdeal.height ≤ _
  rw [PrimeSpectrum.height_eq_orderHeight ⟨P, ‹P.IsPrime›⟩]
  unfold Order.height
  refine iSup₂_le fun s hs => ?_
  let s' : LTSeries (PrimeSpectrum B) :=
    { length := s.length
      toFun := fun i => ⟨(s i).asIdeal.map f.toRingHom, Ideal.map_isPrime_of_equiv f⟩
      step := fun i => by
        have hlt : (s i.castSucc).asIdeal < (s i.succ).asIdeal := s.step i
        change (s i.castSucc).asIdeal.map f.toRingHom < (s i.succ).asIdeal.map f.toRingHom
        refine lt_of_le_of_ne (Ideal.map_mono (le_of_lt hlt)) fun heq => ?_
        apply ne_of_lt hlt
        have h1 : ((s i.castSucc).asIdeal.map f.toRingHom).map f.symm.toRingHom =
            ((s i.succ).asIdeal.map f.toRingHom).map f.symm.toRingHom := by rw [heq]
        have hcomp : f.symm.toRingHom.comp f.toRingHom = RingHom.id A := by ext x; simp
        simpa [Ideal.map_map, hcomp] using h1 }
  have hlast : s'.last.asIdeal ≤ P.map f.toRingHom := Ideal.map_mono hs
  exact height_ge_of_ltSeries (P.map f.toRingHom) s' hlast

private lemma height_map_ringEquiv {R S : Type*} [CommRing R] [CommRing S]
    (e : R ≃+* S) (I : Ideal R) [I.IsPrime] :
    (I.map e.toRingHom).height = I.height := by
  have hImap : (I.map e.toRingHom).IsPrime := Ideal.map_isPrime_of_equiv e
  refine le_antisymm ?_ (height_le_map_ringEquiv e I)
  have hback := height_le_map_ringEquiv e.symm (I.map e.toRingHom)
  have hcomp : (I.map e.toRingHom).map e.symm.toRingHom = I := by
    rw [Ideal.map_map]
    have hcoe : e.symm.toRingHom.comp e.toRingHom = RingHom.id R := by ext x; simp
    rw [hcoe, Ideal.map_id]
  simpa [hcomp] using hback

private lemma ringKrullDim_le_of_surjective {A B : Type*} [CommRing A] [CommRing B]
    (f : A →+* B) (hf : Function.Surjective f) :
    ringKrullDim B ≤ ringKrullDim A := by
  unfold ringKrullDim Order.krullDim
  refine iSup_le fun s => ?_
  let s' : LTSeries (PrimeSpectrum A) :=
    { length := s.length
      toFun := fun i => PrimeSpectrum.comap f (s i)
      step := fun i => by
        have hlt : (s i.castSucc).asIdeal < (s i.succ).asIdeal := s.step i
        change (s i.castSucc).asIdeal.comap f < (s i.succ).asIdeal.comap f
        refine lt_of_le_of_ne (Ideal.comap_mono (le_of_lt hlt)) fun heq => ?_
        apply ne_of_lt hlt
        ext y
        obtain ⟨x, rfl⟩ := hf y
        exact SetLike.ext_iff.mp heq x }
  exact le_iSup (fun t : LTSeries (PrimeSpectrum A) => (t.length : WithBot ℕ∞)) s'

private abbrev γ3b (K : ℕ) := Fin (K - 1) ⊕ (Fin (K - 1) × Fin (K + 1))

private noncomputable def ψSpec3b (k : Type) [Field k] (K : ℕ) :
    MvPolynomial (τ3b K) k →ₐ[k] MvPolynomial (γ3b K) k :=
  MvPolynomial.aeval fun v =>
    match v with
    | Sum.inl (i, ℓ) =>
      if i.1 < K - 1 then (if i.1 = ℓ.1 then 1 else 0) else MvPolynomial.X (Sum.inl ℓ)
    | Sum.inr (ℓ, j) => MvPolynomial.X (Sum.inr (ℓ, j))

private lemma part3b_subalgebra_dim (k : Type) [Field k] (K n : ℕ) (hK : 2 ≤ K) :
    ringKrullDim ((ψSpec3b k K).comp (phi3b k K n)).range =
      ((K * (K + 1) - 2 : ℕ) : WithBot ℕ∞) := by
  set Φ : MvPolynomial (σ3b K n) k →ₐ[k] MvPolynomial (γ3b K) k := (ψSpec3b k K).comp (phi3b k K n)
  set T : Subalgebra k (MvPolynomial (γ3b K) k) := Φ.range
  have hT_ft : Algebra.FiniteType k T :=
    Algebra.FiniteType.of_surjective Φ.rangeRestrict Φ.rangeRestrict_surjective
  have hV_mem : ∀ (ℓ : Fin (K - 1)) (j : Fin (K + 1)),
      MvPolynomial.X (Sum.inr (ℓ, j)) ∈ T := by
    intro ℓ j
    refine ⟨MvPolynomial.X (Sum.inl (⟨ℓ.1, by omega⟩, j)), ?_⟩
    change ψSpec3b k K (phi3b k K n (MvPolynomial.X (Sum.inl (⟨ℓ.1, by omega⟩, j)))) = _
    simp only [phi3b, ψSpec3b, MvPolynomial.aeval_X, map_sum, map_mul, ℓ.2, ↓reduceIte]
    rw [Finset.sum_eq_single ℓ]
    · simp
    · intro ℓ' _ hne
      have hnv : ℓ.1 ≠ ℓ'.1 := fun h => hne (Fin.ext h).symm
      simp [hnv]
    · intro h; exact absurd (Finset.mem_univ _) h
  let B : Matrix (Fin (K - 1)) (Fin (K - 1)) T :=
    Matrix.of fun ℓ m => ⟨MvPolynomial.X (Sum.inr (ℓ, ⟨m.1, by omega⟩)), hV_mem ℓ ⟨m.1, by omega⟩⟩
  let detB : T := B.det
  have hdetB_ne : detB ≠ 0 := by
    intro h0
    have hval : (detB : MvPolynomial (γ3b K) k) = 0 := congr_arg Subtype.val h0
    let evId : MvPolynomial (γ3b K) k →ₐ[k] k :=
      MvPolynomial.aeval fun v =>
        match v with
        | Sum.inl _ => 0
        | Sum.inr (ℓ, j) => if ℓ.1 = j.1 then 1 else 0
    have hev0 : evId (detB : MvPolynomial (γ3b K) k) = 0 := by rw [hval, map_zero]
    have hdet_val : (detB : MvPolynomial (γ3b K) k) =
        (Matrix.of fun (ℓ m : Fin (K - 1)) =>
          (MvPolynomial.X (Sum.inr (ℓ, ⟨m.1, by omega⟩)) : MvPolynomial (γ3b K) k)).det := by
      change T.val.toRingHom B.det = _
      rw [RingHom.map_det]
      congr 1
    rw [hdet_val] at hev0
    change evId.toRingHom _ = 0 at hev0
    rw [RingHom.map_det] at hev0
    have hmat1 :
        evId.toRingHom.mapMatrix
          (Matrix.of fun (ℓ m : Fin (K - 1)) =>
            (MvPolynomial.X (Sum.inr (ℓ, ⟨m.1, by omega⟩)) : MvPolynomial (γ3b K) k)) = 1 := by
      ext ℓ m
      simp only [RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.of_apply,
        AlgHom.toRingHom_eq_coe, RingHom.coe_coe, evId, MvPolynomial.aeval_X, Matrix.one_apply]
      by_cases hlm : ℓ = m
      · subst hlm; simp
      · have hnv : ℓ.1 ≠ m.1 := fun h => hlm (Fin.ext h)
        simp [hlm, hnv]
    rw [hmat1, Matrix.det_one] at hev0
    exact one_ne_zero hev0
  have ha_mul_mem : ∀ ℓ : Fin (K - 1),
      MvPolynomial.X (Sum.inl ℓ) * (detB : MvPolynomial (γ3b K) k) ∈ T := by
    intro ℓ
    have hbot : ∀ m : Fin (K - 1),
        (∑ ℓ' : Fin (K - 1),
          MvPolynomial.X (Sum.inl ℓ') * MvPolynomial.X (Sum.inr (ℓ', ⟨m.1, by omega⟩))) ∈ T := by
      intro m
      refine ⟨MvPolynomial.X (Sum.inl (⟨K - 1, by omega⟩, ⟨m.1, by omega⟩)), ?_⟩
      change ψSpec3b k K (phi3b k K n (MvPolynomial.X (Sum.inl (⟨K - 1, by omega⟩, ⟨m.1, by omega⟩)))) = _
      simp only [phi3b, ψSpec3b, MvPolynomial.aeval_X, map_sum, map_mul, lt_irrefl, ↓reduceIte]
    have hsum_mem :
        (∑ m : Fin (K - 1),
          (∑ ℓ' : Fin (K - 1),
            MvPolynomial.X (Sum.inl ℓ') * MvPolynomial.X (Sum.inr (ℓ', ⟨m.1, by omega⟩))) *
          ((B.adjugate m ℓ : T) : MvPolynomial (γ3b K) k)) ∈ T :=
      Subalgebra.sum_mem T fun m _ => Subalgebra.mul_mem T (hbot m) (B.adjugate m ℓ).2
    have hmul_adj := Matrix.mul_adjugate B
    have hentry : ∀ ℓ' : Fin (K - 1),
        (∑ m : Fin (K - 1),
          MvPolynomial.X (Sum.inr (ℓ', ⟨m.1, by omega⟩)) *
          ((B.adjugate m ℓ : T) : MvPolynomial (γ3b K) k)) =
        if ℓ' = ℓ then (detB : MvPolynomial (γ3b K) k) else 0 := by
      intro ℓ'
      have h0 : (∑ m : Fin (K - 1), B ℓ' m * B.adjugate m ℓ : T) =
          if ℓ' = ℓ then detB else 0 := by
        have h := congr_fun (congr_fun hmul_adj ℓ') ℓ
        simpa [Matrix.mul_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul, detB] using h
      have h1 := congr_arg Subtype.val h0
      rw [AddSubmonoidClass.coe_finsetSum] at h1
      have h2 : (∑ m : Fin (K - 1), ((B ℓ' m * B.adjugate m ℓ : T) : MvPolynomial (γ3b K) k)) =
          ∑ m : Fin (K - 1),
            MvPolynomial.X (Sum.inr (ℓ', ⟨m.1, by omega⟩)) *
              ((B.adjugate m ℓ : T) : MvPolynomial (γ3b K) k) :=
        Finset.sum_congr rfl fun m _ => Subalgebra.coe_mul T (B ℓ' m) (B.adjugate m ℓ)
      rw [h2] at h1
      by_cases hll : ℓ' = ℓ
      · rw [if_pos hll] at h1 ⊢; exact h1
      · rw [if_neg hll] at h1 ⊢; exact h1
    have hsum_eq :
        (∑ m : Fin (K - 1),
          (∑ ℓ' : Fin (K - 1),
            MvPolynomial.X (Sum.inl ℓ') * MvPolynomial.X (Sum.inr (ℓ', ⟨m.1, by omega⟩))) *
          ((B.adjugate m ℓ : T) : MvPolynomial (γ3b K) k)) =
        MvPolynomial.X (Sum.inl ℓ) * (detB : MvPolynomial (γ3b K) k) := by
      have hstep1 :
          (∑ m : Fin (K - 1),
            (∑ ℓ' : Fin (K - 1),
              MvPolynomial.X (Sum.inl ℓ') * MvPolynomial.X (Sum.inr (ℓ', ⟨m.1, by omega⟩))) *
            ((B.adjugate m ℓ : T) : MvPolynomial (γ3b K) k)) =
          ∑ m : Fin (K - 1), ∑ ℓ' : Fin (K - 1),
            MvPolynomial.X (Sum.inl ℓ') *
              (MvPolynomial.X (Sum.inr (ℓ', ⟨m.1, by omega⟩)) *
                ((B.adjugate m ℓ : T) : MvPolynomial (γ3b K) k)) :=
        Finset.sum_congr rfl fun m _ => by
          rw [Finset.sum_mul]
          exact Finset.sum_congr rfl fun ℓ' _ => mul_assoc _ _ _
      rw [hstep1, Finset.sum_comm]
      have hstep2 :
          (∑ ℓ' : Fin (K - 1), ∑ m : Fin (K - 1),
            MvPolynomial.X (Sum.inl ℓ') *
              (MvPolynomial.X (Sum.inr (ℓ', ⟨m.1, by omega⟩)) *
                ((B.adjugate m ℓ : T) : MvPolynomial (γ3b K) k))) =
          ∑ ℓ' : Fin (K - 1),
            MvPolynomial.X (Sum.inl ℓ') * (if ℓ' = ℓ then (detB : MvPolynomial (γ3b K) k) else 0) :=
        Finset.sum_congr rfl fun ℓ' _ => by rw [← Finset.mul_sum, hentry ℓ']
      rw [hstep2, Finset.sum_eq_single ℓ]
      · simp
      · intro ℓ' _ hne; simp [hne]
      · intro h; exact absurd (Finset.mem_univ _) h
    rw [← hsum_eq]
    exact hsum_mem
  let emb : MvPolynomial (γ3b K) k →ₐ[k] FractionRing T :=
    MvPolynomial.aeval fun v =>
      match v with
      | Sum.inl ℓ =>
        algebraMap T (FractionRing T) ⟨MvPolynomial.X (Sum.inl ℓ) * detB.1, ha_mul_mem ℓ⟩ /
          algebraMap T (FractionRing T) detB
      | Sum.inr (ℓ, j) =>
        algebraMap T (FractionRing T) ⟨MvPolynomial.X (Sum.inr (ℓ, j)), hV_mem ℓ j⟩
  have hemb_inj : Function.Injective emb := by
    let liftT : FractionRing T →+* FractionRing (MvPolynomial (γ3b K) k) :=
      IsLocalization.lift (M := nonZeroDivisors T)
        (g := (algebraMap (MvPolynomial (γ3b K) k) (FractionRing (MvPolynomial (γ3b K) k))).comp
          T.val.toRingHom)
        (fun y => by
          have hy0 : (y : T) ≠ 0 := nonZeroDivisors.ne_zero y.2
          have hyval : ((y : T) : MvPolynomial (γ3b K) k) ≠ 0 := fun h => hy0 (Subtype.ext h)
          exact IsUnit.mk0 _ (fun h => hyval (IsFractionRing.injective (MvPolynomial (γ3b K) k)
            (FractionRing (MvPolynomial (γ3b K) k)) (by rw [map_zero]; exact h))))
    have hcomp_eq : ∀ x : MvPolynomial (γ3b K) k,
        liftT (emb x) = algebraMap (MvPolynomial (γ3b K) k) (FractionRing (MvPolynomial (γ3b K) k)) x := by
      intro x
      induction x using MvPolynomial.induction_on with
      | C c =>
        rw [← MvPolynomial.algebraMap_eq, AlgHom.commutes,
          IsScalarTower.algebraMap_apply k T (FractionRing T) c, IsLocalization.lift_eq]
        rfl
      | add p q ihp ihq =>
        rw [map_add, map_add, map_add, ihp, ihq]
      | mul_X p v ih =>
        rw [map_mul, map_mul, map_mul, ih]
        congr 1
        cases v with
        | inl ℓ =>
          simp only [emb, MvPolynomial.aeval_X, map_div₀]
          rw [IsLocalization.lift_eq, IsLocalization.lift_eq]
          simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
            Subalgebra.coe_val, map_mul]
          have hdet_ne_fr :
              algebraMap (MvPolynomial (γ3b K) k) (FractionRing (MvPolynomial (γ3b K) k)) detB.1 ≠ 0 := by
            intro h
            exact hdetB_ne (Subtype.ext (IsFractionRing.injective (MvPolynomial (γ3b K) k)
              (FractionRing (MvPolynomial (γ3b K) k)) (by rw [Subalgebra.coe_zero, map_zero]; exact h)))
          exact mul_div_cancel_right₀ _ hdet_ne_fr
        | inr q =>
          rcases q with ⟨ℓ, j⟩
          simp only [emb, MvPolynomial.aeval_X]
          rw [IsLocalization.lift_eq]
          rfl
    intro x y hxy
    have h1 : algebraMap (MvPolynomial (γ3b K) k) (FractionRing (MvPolynomial (γ3b K) k)) x =
        algebraMap (MvPolynomial (γ3b K) k) (FractionRing (MvPolynomial (γ3b K) k)) y := by
      rw [← hcomp_eq x, ← hcomp_eq y, hxy]
    exact IsFractionRing.injective (MvPolynomial (γ3b K) k) (FractionRing (MvPolynomial (γ3b K) k)) h1
  obtain ⟨sP, hdimP, htrP⟩ := ringKrullDim_eq_trdeg_of_finiteType (k := k) (A := MvPolynomial (γ3b K) k)
  obtain ⟨sT, hdimT', htrT⟩ := ringKrullDim_eq_trdeg_of_finiteType (k := k) (A := T)
  have hle1 : Algebra.trdeg k (MvPolynomial (γ3b K) k) ≤ Algebra.trdeg k T := by
    calc Algebra.trdeg k (MvPolynomial (γ3b K) k)
        ≤ Algebra.trdeg k (FractionRing T) := trdeg_le_of_injective emb hemb_inj
      _ = Algebra.trdeg k T := trdeg_fractionRing_eq
  have hle2 : Algebra.trdeg k T ≤ Algebra.trdeg k (MvPolynomial (γ3b K) k) :=
    trdeg_le_of_injective T.val Subtype.val_injective
  have htrEq : Algebra.trdeg k T = Algebra.trdeg k (MvPolynomial (γ3b K) k) := le_antisymm hle2 hle1
  rw [htrT, htrP] at htrEq
  have hs : sT = sP := Nat.cast_injective htrEq
  rw [hdimT', hs, ← hdimP, ringKrullDim_mvPolynomial_field k (γ3b K)]
  have hcard : Nat.card (γ3b K) = K * (K + 1) - 2 := by
    rw [Nat.card_eq_fintype_card]
    simp only [γ3b, Fintype.card_sum, Fintype.card_prod, Fintype.card_fin]
    have hK1 : 1 ≤ K := by omega
    have hge2 : 2 ≤ K * (K + 1) := by nlinarith
    zify [hK1, hge2]
    ring
  rw [hcard]

private lemma part3b_height_le (k : Type) [Field k] (K n : ℕ) (hK : 2 ≤ K) (hn : 2 ≤ n) :
    (RingHom.ker (phi3b k K n).toRingHom).height ≤ (n : ℕ∞) := by
  let I' : Ideal (MvPolynomial (σ3b K n) k) := RingHom.ker (phi3b k K n).toRingHom
  have hI'_prime : I'.IsPrime := RingHom.ker_isPrime _
  let Φ : MvPolynomial (σ3b K n) k →ₐ[k] MvPolynomial (γ3b K) k := (ψSpec3b k K).comp (phi3b k K n)
  have hsurj_quot : Function.Surjective
      (Ideal.Quotient.lift I' Φ.rangeRestrict.toRingHom fun a ha => by
        have ha0 : phi3b k K n a = 0 := ha
        apply Subtype.ext
        change ψSpec3b k K (phi3b k K n a) = 0
        rw [ha0, map_zero]) := by
    rintro ⟨y, a, rfl⟩
    exact ⟨Ideal.Quotient.mk I' a, rfl⟩
  have hdim_quot : ((K * (K + 1) - 2 : ℕ) : WithBot ℕ∞) ≤
      ringKrullDim (MvPolynomial (σ3b K n) k ⧸ I') := by
    rw [← part3b_subalgebra_dim k K n hK]
    exact ringKrullDim_le_of_surjective _ hsurj_quot
  have hadd := height_add_ringKrullDim_quotient_le I'
  have hdim_amb : ringKrullDim (MvPolynomial (σ3b K n) k) =
      ((K * (K + 1) + (n - 2) : ℕ) : WithBot ℕ∞) := by
    rw [ringKrullDim_mvPolynomial_field k (σ3b K n)]
    have hcard : Nat.card (σ3b K n) = K * (K + 1) + (n - 2) := by
      rw [Nat.card_eq_fintype_card]
      simp [σ3b]
    rw [hcard]
  rw [hdim_amb] at hadd
  set M : ℕ := K * (K + 1) - 2
  set N : ℕ := K * (K + 1) + (n - 2)
  have hle_sum :
      ((I'.height : ℕ∞) : WithBot ℕ∞) + ((M : ℕ∞) : WithBot ℕ∞) ≤ ((N : ℕ∞) : WithBot ℕ∞) :=
    (add_le_add_right hdim_quot _).trans hadd
  rw [← WithBot.coe_add, WithBot.coe_le_coe] at hle_sum
  cases hht : I'.height with
  | top =>
    rw [hht, top_add] at hle_sum
    exact absurd hle_sum (by simp)
  | coe m =>
    rw [hht] at hle_sum
    have hnat : m + M ≤ N := by exact_mod_cast hle_sum
    have hmn : m ≤ n := by
      have hge2 : 2 ≤ K * (K + 1) := by nlinarith
      omega
    exact_mod_cast hmn

private lemma notMem_vars_of_dvd {k : Type} [Field k] {α : Type} [DecidableEq α]
    {p q : MvPolynomial α k} (hdvd : p ∣ q) (hq : q ≠ 0) {v : α} (hv : v ∉ q.vars) :
    v ∉ p.vars := by
  classical
  let eOpt : α ≃ Option {x : α // x ≠ v} :=
    { toFun := fun x => if h : x = v then none else some ⟨x, h⟩
      invFun := fun o => Option.elim o v Subtype.val
      left_inv := fun x => by by_cases h : x = v <;> simp [h]
      right_inv := fun o => by cases o with | none => simp | some x => simp [x.2] }
  let ePoly : MvPolynomial α k ≃ₐ[k] Polynomial (MvPolynomial {x : α // x ≠ v} k) :=
    (MvPolynomial.renameEquiv k eOpt).trans (MvPolynomial.optionEquivLeft k {x : α // x ≠ v})
  have hmem_iff : ∀ r : MvPolynomial α k,
      v ∉ r.vars ↔ (ePoly r).natDegree = 0 := by
    intro r
    have hdeg : ∀ (a : MvPolynomial α k),
        v ∉ a.vars → ∃ c : MvPolynomial {x : α // x ≠ v} k, ePoly a = Polynomial.C c := by
      intro a ha
      refine ⟨MvPolynomial.aeval (fun x : α =>
        if h : x = v then (0 : MvPolynomial {x : α // x ≠ v} k) else MvPolynomial.X ⟨x, h⟩) a, ?_⟩
      rw [a.as_sum, map_sum, map_sum, map_sum]
      refine Finset.sum_congr rfl fun d hd => ?_
      have hdv : d v = 0 := by
        by_contra hne
        exact ha (by rw [MvPolynomial.vars_def, Multiset.mem_toFinset, MvPolynomial.mem_degrees]; exact ⟨d, MvPolynomial.mem_support_iff.mp hd, Finsupp.mem_support_iff.mpr hne⟩)
      rw [MvPolynomial.aeval_monomial, map_mul, MvPolynomial.monomial_eq]
      simp only [map_mul, MvPolynomial.algebraMap_eq, map_pow, Finsupp.prod, map_prod]
      refine congrArg₂ (· * ·) ?_ ?_
      · rw [← MvPolynomial.algebraMap_eq, AlgEquiv.commutes]; rfl
      refine Finset.prod_congr rfl fun x hx => ?_
      have hxv : x ≠ v := fun h => by subst h; exact Finsupp.mem_support_iff.mp hx hdv
      congr 1
      simp [ePoly, eOpt, hxv, MvPolynomial.optionEquivLeft_X_some]
    constructor
    · intro hv_not
      obtain ⟨c, hc⟩ := hdeg r hv_not
      rw [hc, Polynomial.natDegree_C]
    · intro hdeg0 hv_in
      rw [MvPolynomial.vars_def, Multiset.mem_toFinset, MvPolynomial.mem_degrees] at hv_in
      obtain ⟨d, hd_ne, hdv⟩ := hv_in
      have hd : d ∈ r.support := MvPolynomial.mem_support_iff.mpr hd_ne
      have hdv_pos : 0 < d v := Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hdv)
      have hcoeff_ne : Polynomial.coeff (ePoly r) (d v) ≠ 0 := by
        intro hc0
        have h1 : MvPolynomial.coeff (d.comapDomain Subtype.val Subtype.val_injective.injOn)
            (Polynomial.coeff (ePoly r) (d v)) = MvPolynomial.coeff d r := by
          have : ∀ m : MvPolynomial α k,
              MvPolynomial.coeff (d.comapDomain Subtype.val Subtype.val_injective.injOn)
                (Polynomial.coeff (ePoly m) (d v)) = MvPolynomial.coeff d m := by
            intro m
            conv_lhs => rw [m.as_sum]
            rw [map_sum, Polynomial.finsetSum_coeff, MvPolynomial.coeff_sum]
            rw [Finset.sum_eq_single d]
            · rw [MvPolynomial.monomial_eq]
              simp only [map_mul, map_pow, Finsupp.prod, map_prod]
              have hprod :
                  (∏ x ∈ d.support, (ePoly (MvPolynomial.X x)) ^ d x) =
                  Polynomial.C (MvPolynomial.monomial
                    (d.comapDomain Subtype.val Subtype.val_injective.injOn) 1) *
                    Polynomial.X ^ d v := by
                rw [← Finset.mul_prod_erase d.support _ hdv]
                have hX : ePoly (MvPolynomial.X v) = Polynomial.X := by
                  simp [ePoly, eOpt, MvPolynomial.optionEquivLeft_X_none]
                rw [hX, mul_comm]
                congr 1
                rw [MvPolynomial.monomial_eq, map_one, one_mul, Finsupp.prod, map_prod]
                refine Finset.prod_bij (fun x hx => (⟨x, fun h => by
                  subst h; exact (Finset.mem_erase.mp hx).1 rfl⟩ : {x : α // x ≠ v}))
                  (fun x hx => by
                    rw [Finsupp.mem_support_iff, Finsupp.comapDomain_apply]
                    exact Finsupp.mem_support_iff.mp (Finset.mem_erase.mp hx).2)
                  (fun a _ b _ h => congr_arg Subtype.val h)
                  (fun y hy => ⟨y.1, Finset.mem_erase.mpr ⟨y.2,
                    Finsupp.mem_support_iff.mpr (by simpa [Finsupp.comapDomain_apply] using Finsupp.mem_support_iff.mp hy)⟩, rfl⟩)
                  (fun x hx => by
                    have hxv : x ≠ v := (Finset.mem_erase.mp hx).1
                    simp [ePoly, eOpt, hxv, MvPolynomial.optionEquivLeft_X_some,
                      Finsupp.comapDomain_apply])
              rw [hprod]
              have hC : ePoly (MvPolynomial.C (MvPolynomial.coeff d m)) =
                  Polynomial.C (MvPolynomial.C (MvPolynomial.coeff d m)) := by
                rw [← MvPolynomial.algebraMap_eq, AlgEquiv.commutes]
                rfl
              rw [hC, ← mul_assoc, ← map_mul, Polynomial.coeff_C_mul_X_pow, if_pos rfl,
                MvPolynomial.C_mul_monomial, mul_one, MvPolynomial.coeff_monomial, if_pos rfl]
            · intro b _ hbd
              rw [MvPolynomial.monomial_eq]
              simp only [map_mul, map_pow, Finsupp.prod, map_prod]
              have hC : ePoly (MvPolynomial.C (MvPolynomial.coeff b m)) =
                  Polynomial.C (MvPolynomial.C (MvPolynomial.coeff b m)) := by
                rw [← MvPolynomial.algebraMap_eq, AlgEquiv.commutes]
                rfl
              have hprod :
                  (∏ x ∈ b.support, (ePoly (MvPolynomial.X x)) ^ b x) =
                  Polynomial.C (MvPolynomial.monomial
                    (b.comapDomain Subtype.val Subtype.val_injective.injOn) 1) *
                    Polynomial.X ^ b v := by
                by_cases hbv : v ∈ b.support
                · rw [← Finset.mul_prod_erase b.support _ hbv]
                  have hX : ePoly (MvPolynomial.X v) = Polynomial.X := by
                    simp [ePoly, eOpt, MvPolynomial.optionEquivLeft_X_none]
                  rw [hX, mul_comm]
                  congr 1
                  rw [MvPolynomial.monomial_eq, map_one, one_mul, Finsupp.prod, map_prod]
                  refine Finset.prod_bij (fun x hx => (⟨x, fun h => by
                    subst h; exact (Finset.mem_erase.mp hx).1 rfl⟩ : {x : α // x ≠ v}))
                    (fun x hx => by
                      rw [Finsupp.mem_support_iff, Finsupp.comapDomain_apply]
                      exact Finsupp.mem_support_iff.mp (Finset.mem_erase.mp hx).2)
                    (fun a _ b' _ h => congr_arg Subtype.val h)
                    (fun y hy => ⟨y.1, Finset.mem_erase.mpr ⟨y.2,
                      Finsupp.mem_support_iff.mpr (by simpa [Finsupp.comapDomain_apply] using Finsupp.mem_support_iff.mp hy)⟩, rfl⟩)
                    (fun x hx => by
                      have hxv : x ≠ v := (Finset.mem_erase.mp hx).1
                      simp [ePoly, eOpt, hxv, MvPolynomial.optionEquivLeft_X_some,
                        Finsupp.comapDomain_apply])
                · have hbv0 : b v = 0 := Finsupp.notMem_support_iff.mp hbv
                  rw [hbv0, pow_zero, mul_one, MvPolynomial.monomial_eq, map_one, one_mul,
                    Finsupp.prod, map_prod]
                  refine Finset.prod_bij (fun x hx => (⟨x, fun h => by
                    subst h; exact hbv hx⟩ : {x : α // x ≠ v}))
                    (fun x hx => by
                      rw [Finsupp.mem_support_iff, Finsupp.comapDomain_apply]
                      exact Finsupp.mem_support_iff.mp hx)
                    (fun a _ b' _ h => congr_arg Subtype.val h)
                    (fun y hy => ⟨y.1, Finsupp.mem_support_iff.mpr
                      (by simpa [Finsupp.comapDomain_apply] using Finsupp.mem_support_iff.mp hy), rfl⟩)
                    (fun x hx => by
                      have hxv : x ≠ v := fun h => by subst h; exact hbv hx
                      simp [ePoly, eOpt, hxv, MvPolynomial.optionEquivLeft_X_some,
                        Finsupp.comapDomain_apply])
              rw [hC, hprod, ← mul_assoc, ← map_mul, Polynomial.coeff_C_mul_X_pow]
              by_cases hbv_eq : d v = b v
              · rw [if_pos hbv_eq, MvPolynomial.C_mul_monomial, mul_one,
                  MvPolynomial.coeff_monomial]
                have hne_sub : b.comapDomain (Subtype.val : {x : α // x ≠ v} → α) Subtype.val_injective.injOn ≠
                    d.comapDomain (Subtype.val : {x : α // x ≠ v} → α) Subtype.val_injective.injOn := by
                  intro hsub
                  apply hbd
                  ext x
                  by_cases hxv : x = v
                  · subst hxv; exact hbv_eq.symm
                  · have := Finsupp.ext_iff.mp hsub ⟨x, hxv⟩
                    simpa [Finsupp.comapDomain_apply] using this
                rw [if_neg hne_sub]
              · rw [if_neg hbv_eq, MvPolynomial.coeff_zero]
            · intro hd_not
              rw [MvPolynomial.notMem_support_iff.mp hd_not]; simp
          exact this r
        rw [hc0, MvPolynomial.coeff_zero] at h1
        exact MvPolynomial.mem_support_iff.mp hd h1.symm
      have hle := Polynomial.le_natDegree_of_ne_zero hcoeff_ne
      omega
  have hq0 : (ePoly q).natDegree = 0 := (hmem_iff q).mp hv
  have hdvd' : ePoly p ∣ ePoly q := map_dvd ePoly hdvd
  have hq_ne : ePoly q ≠ 0 := fun h => hq (ePoly.injective (by simpa using h))
  have hp0 : (ePoly p).natDegree = 0 :=
    Nat.eq_zero_of_le_zero ((Polynomial.natDegree_le_of_dvd hdvd' hq_ne).trans_eq hq0)
  exact (hmem_iff p).mpr hp0

private lemma part3b_height_ge (k : Type) [Field k] (K n : ℕ) (hK : 2 ≤ K) (hn : 2 ≤ n) :
    (n : ℕ∞) ≤ (RingHom.ker (phi3b k K n).toRingHom).height := by
  let I' : Ideal (MvPolynomial (σ3b K n) k) := RingHom.ker (phi3b k K n).toRingHom
  have hI'_prime : I'.IsPrime := RingHom.ker_isPrime _
  let φr : Fin (n - 1) → MvPolynomial (σ3b K n) k →ₐ[k]
      MvPolynomial (τ3b K ⊕ Fin (n - 2)) k := fun r =>
    MvPolynomial.aeval fun v =>
      match v with
      | Sum.inl (i, j) =>
        ∑ ℓ : Fin (K - 1),
          MvPolynomial.X (Sum.inl (Sum.inl (i, ℓ))) *
          MvPolynomial.X (Sum.inl (Sum.inr (ℓ, j)))
      | Sum.inr t => if t.1 < r.1 then 0 else MvPolynomial.X (Sum.inr t)
  let Q : Fin (n - 1) → Ideal (MvPolynomial (σ3b K n) k) := fun r =>
    RingHom.ker (φr r).toRingHom
  have hQ_prime : ∀ r, (Q r).IsPrime := fun r => RingHom.ker_isPrime _
  have hQ_last : Q ⟨n - 2, by omega⟩ = I' := by
    have hcomp : φr ⟨n - 2, by omega⟩ =
        (MvPolynomial.rename (Sum.inl : τ3b K → τ3b K ⊕ Fin (n - 2))).comp (phi3b k K n) := by
      apply MvPolynomial.algHom_ext
      intro v
      cases v with
      | inl p =>
        rcases p with ⟨i, j⟩
        simp [φr, phi3b, map_sum, map_mul, MvPolynomial.rename_X]
      | inr t =>
        simp [φr, phi3b]
    ext f
    change φr ⟨n - 2, by omega⟩ f = 0 ↔ phi3b k K n f = 0
    rw [hcomp, AlgHom.comp_apply]
    constructor
    · intro h
      exact MvPolynomial.rename_injective Sum.inl Sum.inl_injective (by simpa using h)
    · intro h; rw [h, map_zero]
  have hQ_step : ∀ r : Fin (n - 2), Q ⟨r.1, by omega⟩ < Q ⟨r.1 + 1, by omega⟩ := by
    intro r
    refine lt_of_le_of_ne ?_ ?_
    · intro f hf
      let killT : MvPolynomial (τ3b K ⊕ Fin (n - 2)) k →ₐ[k]
          MvPolynomial (τ3b K ⊕ Fin (n - 2)) k :=
        MvPolynomial.aeval fun v =>
          match v with
          | Sum.inl x => MvPolynomial.X (Sum.inl x)
          | Sum.inr t => if t.1 < r.1 + 1 then 0 else MvPolynomial.X (Sum.inr t)
      have hcomp : killT.comp (φr ⟨r.1, by omega⟩) = φr ⟨r.1 + 1, by omega⟩ := by
        apply MvPolynomial.algHom_ext
        intro v
        cases v with
        | inl p =>
          rcases p with ⟨i, j⟩
          simp [killT, φr, map_sum, map_mul]
        | inr t =>
          simp only [AlgHom.comp_apply, φr, killT, MvPolynomial.aeval_X]
          by_cases h1 : t.1 < r.1
          · have h2 : t.1 < r.1 + 1 := by omega
            simp [h1, h2]
          · simp [h1]
      change φr ⟨r.1 + 1, by omega⟩ f = 0
      rw [← hcomp, AlgHom.comp_apply]
      have hf0 : φr ⟨r.1, by omega⟩ f = 0 := hf
      rw [hf0, map_zero]
    · intro heq
      have hmem : MvPolynomial.X (Sum.inr r) ∈ Q ⟨r.1 + 1, by omega⟩ := by
        change φr ⟨r.1 + 1, by omega⟩ (MvPolynomial.X (Sum.inr r)) = 0
        simp [φr]
      rw [← heq] at hmem
      have h0 : φr ⟨r.1, by omega⟩ (MvPolynomial.X (Sum.inr r)) = 0 := hmem
      simp only [φr, MvPolynomial.aeval_X, lt_irrefl, ↓reduceIte] at h0
      exact mvPoly_X_ne_zero (Sum.inr r) h0
  have hminor_Q0 : ∀ c : Fin (K + 1), minor3b k K n c ∈ Q ⟨0, by omega⟩ := by
    intro c
    have hcomp : ∀ f : MvPolynomial (σ3b K n) k,
        (∀ t : Fin (n - 2), Sum.inr t ∉ f.vars) →
        φr ⟨0, by omega⟩ f =
          MvPolynomial.rename (Sum.inl : τ3b K → τ3b K ⊕ Fin (n - 2)) (phi3b k K n f) := by
      intro f hf
      rw [f.as_sum, map_sum, map_sum, map_sum]
      refine Finset.sum_congr rfl fun d hd => ?_
      rw [MvPolynomial.monomial_eq]
      simp only [map_mul, map_pow, Finsupp.prod, map_prod]
      refine congrArg₂ (· * ·) ?_ ?_
      · rw [← MvPolynomial.algebraMap_eq, AlgHom.commutes, AlgHom.commutes, AlgHom.commutes]
      refine Finset.prod_congr rfl fun v hv => ?_
      cases v with
      | inl p =>
        rcases p with ⟨i, j⟩
        simp [φr, phi3b, map_sum, map_mul, MvPolynomial.rename_X]
      | inr t =>
        exact absurd (by rw [MvPolynomial.vars_def, Multiset.mem_toFinset, MvPolynomial.mem_degrees]; exact ⟨d, MvPolynomial.mem_support_iff.mp hd, hv⟩) (hf t)
    have hno_inr : ∀ t : Fin (n - 2), Sum.inr t ∉ (minor3b k K n c).vars := by
      intro t
      have hmem_sub : minor3b k K n c ∈
          AlgHom.range (MvPolynomial.rename (Sum.inl : Fin K × Fin (K + 1) → σ3b K n)) := by
        refine ⟨(Matrix.of fun (i j : Fin K) => MvPolynomial.X (i, c.succAbove j)).det, ?_⟩
        rw [RingHom.map_det]
        unfold minor3b
        congr 1
        ext i j
        simp [MvPolynomial.rename_X]
      obtain ⟨g, hg⟩ := hmem_sub
      rw [← hg]
      intro hmem
      have := MvPolynomial.vars_rename Sum.inl g hmem
      simp at this
    change φr ⟨0, by omega⟩ (minor3b k K n c) = 0
    rw [hcomp _ hno_inr]
    have hker : phi3b k K n (minor3b k K n c) = 0 := minor3b_mem_ker k K n hK c
    rw [hker, map_zero]
  have hQ0_prime : (Q ⟨0, by omega⟩).IsPrime := hQ_prime ⟨0, by omega⟩
  obtain ⟨factors, hfac_prime, hfac_assoc⟩ :=
    UniqueFactorizationMonoid.exists_prime_factors
      (minor3b k K n (Fin.last K)) (minor3b_last_ne_zero k K n)
  have hprod_mem : factors.prod ∈ Q ⟨0, by omega⟩ := by
    obtain ⟨u, hu⟩ := hfac_assoc
    have h1 : factors.prod = minor3b k K n (Fin.last K) * (u⁻¹ : (MvPolynomial (σ3b K n) k)ˣ) := by
      rw [← hu, mul_assoc, Units.mul_inv, mul_one]
    rw [h1]
    exact (Q ⟨0, by omega⟩).mul_mem_right _ (hminor_Q0 (Fin.last K))
  have hexists_p : ∃ p ∈ factors, p ∈ Q ⟨0, by omega⟩ := by
    have haux : ∀ fs : Multiset (MvPolynomial (σ3b K n) k),
        fs.prod ∈ Q ⟨0, by omega⟩ → ∃ p ∈ fs, p ∈ Q ⟨0, by omega⟩ := by
      intro fs
      induction fs using Multiset.induction with
      | empty =>
        intro hmem
        exfalso
        simp only [Multiset.prod_zero] at hmem
        exact hQ0_prime.ne_top ((Ideal.eq_top_iff_one _).mpr hmem)
      | cons a s ih =>
        intro hmem
        rw [Multiset.prod_cons] at hmem
        rcases hQ0_prime.mem_or_mem hmem with ha | hs
        · exact ⟨a, Multiset.mem_cons_self a s, ha⟩
        · obtain ⟨p, hp_mem, hp_Q⟩ := ih hs
          exact ⟨p, Multiset.mem_cons_of_mem hp_mem, hp_Q⟩
    exact haux factors hprod_mem
  obtain ⟨p, hp_in, hp_Q0⟩ := hexists_p
  have hp_prime : Prime p := hfac_prime p hp_in
  have hp_dvd_last : p ∣ minor3b k K n (Fin.last K) := by
    obtain ⟨u, hu⟩ := hfac_assoc
    exact dvd_trans (Multiset.dvd_prod hp_in) ⟨u, hu.symm⟩
  let P1 : Ideal (MvPolynomial (σ3b K n) k) := Ideal.span {p}
  have hP1_prime : P1.IsPrime := (Ideal.span_singleton_prime hp_prime.ne_zero).mpr hp_prime
  have hbot_lt_P1 : (⊥ : Ideal (MvPolynomial (σ3b K n) k)) < P1 := by
    refine lt_of_le_of_ne bot_le fun heq => hp_prime.ne_zero ?_
    have hp_mem : p ∈ P1 := Ideal.subset_span rfl
    rw [← heq] at hp_mem
    exact hp_mem
  have hP1_lt_Q0 : P1 < Q ⟨0, by omega⟩ := by
    refine lt_of_le_of_ne (Ideal.span_le.mpr (Set.singleton_subset_iff.mpr hp_Q0)) fun heq => ?_
    have h0_mem : minor3b k K n 0 ∈ P1 := by rw [heq]; exact hminor_Q0 0
    have hp_dvd_0 : p ∣ minor3b k K n 0 := Ideal.mem_span_singleton.mp h0_mem
    let v0 : σ3b K n := Sum.inl (⟨0, by omega⟩, Fin.last K)
    have hv0_not_last : v0 ∉ (minor3b k K n (Fin.last K)).vars := by
      have hmem_sub : minor3b k K n (Fin.last K) ∈
          AlgHom.range (MvPolynomial.rename (fun x : {x : σ3b K n // x ≠ v0} => x.1)) := by
        refine ⟨(Matrix.of fun (i j : Fin K) =>
          MvPolynomial.X (⟨Sum.inl (i, (Fin.last K).succAbove j), by
            intro h
            have h2 := congr_arg (fun z : σ3b K n => match z with | Sum.inl q => q.2.1 | Sum.inr _ => 0) h
            simp only [v0, Fin.succAbove_last, Fin.val_castSucc, Fin.val_last] at h2
            omega⟩ : {x : σ3b K n // x ≠ v0})).det, ?_⟩
        rw [RingHom.map_det]
        unfold minor3b
        congr 1
        ext i j
        simp [MvPolynomial.rename_X]
      obtain ⟨g, hg⟩ := hmem_sub
      rw [← hg]
      intro hmem
      have := MvPolynomial.vars_rename _ g hmem
      simp only [Finset.mem_image, Subtype.exists, exists_and_right, exists_eq_right] at this
      obtain ⟨hne, _⟩ := this
      exact hne rfl
    have hv0_not_p : v0 ∉ p.vars :=
      notMem_vars_of_dvd hp_dvd_last (minor3b_last_ne_zero k K n) hv0_not_last
    let ev0 : MvPolynomial (σ3b K n) k →ₐ[k] k :=
      MvPolynomial.aeval fun v =>
        match v with
        | Sum.inl (i, j) => if 1 ≤ i.1 ∧ i.1 = j.1 then 1 else 0
        | Sum.inr _ => 0
    let ev1 : MvPolynomial (σ3b K n) k →ₐ[k] k :=
      MvPolynomial.aeval fun v =>
        match v with
        | Sum.inl (i, j) =>
          if (i.1 = 0 ∧ j = Fin.last K) ∨ (1 ≤ i.1 ∧ i.1 = j.1) then 1 else 0
        | Sum.inr _ => 0
    have hev_eq_p : ev1 p = ev0 p := by
      rw [p.as_sum, map_sum, map_sum]
      refine Finset.sum_congr rfl fun d hd => ?_
      rw [MvPolynomial.aeval_monomial, MvPolynomial.aeval_monomial]
      congr 1
      refine Finsupp.prod_congr fun x hx => ?_
      have hxv0 : x ≠ v0 := fun h => by
        subst h; exact hv0_not_p (by rw [MvPolynomial.vars_def, Multiset.mem_toFinset, MvPolynomial.mem_degrees]; exact ⟨d, MvPolynomial.mem_support_iff.mp hd, hx⟩)
      congr 1
      cases x with
      | inr t => rfl
      | inl q =>
        rcases q with ⟨i, j⟩
        have hnot : ¬ (i.1 = 0 ∧ j = Fin.last K) := by
          rintro ⟨hi0, hjlast⟩
          apply hxv0
          subst hjlast
          congr 1; ext; exact hi0; rfl
        simp [hnot]
    have hev0_p : ev0 p = 0 := by
      let ψEv0 : MvPolynomial (τ3b K ⊕ Fin (n - 2)) k →ₐ[k] k :=
        MvPolynomial.aeval fun v =>
          match v with
          | Sum.inl (Sum.inl (i, ℓ)) => if i.1 = ℓ.1 + 1 then 1 else 0
          | Sum.inl (Sum.inr (ℓ, j)) => if ℓ.1 + 1 = j.1 then 1 else 0
          | Sum.inr _ => 0
      have hfac : ev0 = ψEv0.comp (φr ⟨0, by omega⟩) := by
        apply MvPolynomial.algHom_ext
        intro v
        cases v with
        | inl q =>
          rcases q with ⟨i, j⟩
          simp only [AlgHom.comp_apply, ev0, φr, ψEv0, MvPolynomial.aeval_X, map_sum, map_mul]
          by_cases h1 : 1 ≤ i.1 ∧ i.1 = j.1
          · rw [if_pos h1]
            let ℓ₀ : Fin (K - 1) := ⟨i.1 - 1, by omega⟩
            rw [Finset.sum_eq_single ℓ₀]
            · have ha : i.1 = ℓ₀.1 + 1 := by dsimp [ℓ₀]; omega
              have hb : ℓ₀.1 + 1 = j.1 := by dsimp [ℓ₀]; omega
              simp [ha, hb]
            · intro ℓ _ hne
              have hna : i.1 ≠ ℓ.1 + 1 := by
                intro h; apply hne; exact Fin.ext (by dsimp [ℓ₀]; omega)
              simp [hna]
            · intro h; exact absurd (Finset.mem_univ _) h
          · rw [if_neg h1]
            symm
            refine Finset.sum_eq_zero fun ℓ _ => ?_
            by_cases ha : i.1 = ℓ.1 + 1
            · have hb : ℓ.1 + 1 ≠ j.1 := by omega
              simp [ha, hb]
            · simp [ha]
        | inr t =>
          simp [ev0, φr, ψEv0]
      rw [hfac, AlgHom.comp_apply]
      have hp0 : φr ⟨0, by omega⟩ p = 0 := hp_Q0
      rw [hp0, map_zero]
    have hev1_0 : ev1 (minor3b k K n 0) = 0 := by
      obtain ⟨r, hr⟩ := hp_dvd_0
      rw [hr, map_mul, hev_eq_p, hev0_p, zero_mul]
    have hev1_ne : ev1 (minor3b k K n 0) ≠ 0 := by
      unfold minor3b
      change ev1.toRingHom
        ((Matrix.of fun (i j : Fin K) => MvPolynomial.X (Sum.inl (i, (0 : Fin (K + 1)).succAbove j))).det) ≠ 0
      rw [RingHom.map_det]
      let fPerm : Fin K → Fin K := fun j =>
        if h : j.1 < K - 1 then ⟨j.1 + 1, by omega⟩ else ⟨0, by omega⟩
      let gPerm : Fin K → Fin K := fun i =>
        if h : i.1 = 0 then ⟨K - 1, by omega⟩ else ⟨i.1 - 1, by omega⟩
      have hfg : Function.LeftInverse gPerm fPerm := by
        intro j
        dsimp only [fPerm, gPerm]
        by_cases h : j.1 < K - 1
        · rw [dif_pos h]
          have hne0 : ¬ ((⟨j.1 + 1, by omega⟩ : Fin K).1 = 0) := by dsimp; omega
          rw [dif_neg hne0]
          exact Fin.ext rfl
        · rw [dif_neg h]
          have h0 : (⟨0, by omega⟩ : Fin K).1 = 0 := rfl
          rw [dif_pos h0]
          exact Fin.ext (by show K - 1 = j.1; omega)
      have hgf : Function.RightInverse gPerm fPerm := by
        intro i
        dsimp only [fPerm, gPerm]
        by_cases h : i.1 = 0
        · rw [dif_pos h]
          have hlt : ¬ ((⟨K - 1, by omega⟩ : Fin K).1 < K - 1) := by dsimp; omega
          rw [dif_neg hlt]
          exact Fin.ext h.symm
        · rw [dif_neg h]
          have hlt : (⟨i.1 - 1, by omega⟩ : Fin K).1 < K - 1 := by dsimp; omega
          rw [dif_pos hlt]
          exact Fin.ext (by simp; omega)
      let πP : Equiv.Perm (Fin K) := ⟨fPerm, gPerm, hfg, hgf⟩
      have hmat :
          ev1.toRingHom.mapMatrix
            (Matrix.of fun (i j : Fin K) =>
              MvPolynomial.X (Sum.inl (i, (0 : Fin (K + 1)).succAbove j))) =
          Matrix.of fun i j => if i = πP j then (1 : k) else 0 := by
        ext i j
        simp only [RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.of_apply,
          AlgHom.toRingHom_eq_coe, RingHom.coe_coe, ev1, MvPolynomial.aeval_X,
          Fin.succAbove_zero]
        by_cases hj : j.1 < K - 1
        · have hne_last : j.succ ≠ Fin.last K := by
            intro h; have := congr_arg Fin.val h; simp at this; omega
          have hπ : πP j = ⟨j.1 + 1, by omega⟩ := by simp [πP, fPerm, hj]
          by_cases hij : i = πP j
          · rw [if_pos hij, hπ] at *
            rw [if_pos (Or.inr ⟨by rw [hij]; simp, by rw [hij]; simp⟩)]
          · rw [if_neg hij]
            have hnot : ¬ ((i.1 = 0 ∧ j.succ = Fin.last K) ∨ (1 ≤ i.1 ∧ i.1 = j.succ.1)) := by
              rintro (⟨_, h2⟩ | ⟨_, h2⟩)
              · exact hne_last h2
              · apply hij; rw [hπ]; exact Fin.ext (by simpa using h2)
            rw [if_neg hnot]
        · have hj_last : j.succ = Fin.last K := Fin.ext (by simp; omega)
          have hπ : πP j = ⟨0, by omega⟩ := by simp [πP, fPerm, hj]
          by_cases hij : i = πP j
          · rw [if_pos hij]
            rw [if_pos (Or.inl ⟨by rw [hij, hπ], hj_last⟩)]
          · rw [if_neg hij]
            have hnot : ¬ ((i.1 = 0 ∧ j.succ = Fin.last K) ∨ (1 ≤ i.1 ∧ i.1 = j.succ.1)) := by
              rintro (⟨h1, _⟩ | ⟨_, h2⟩)
              · apply hij; rw [hπ]; exact Fin.ext h1
              · simp at h2; omega
            rw [if_neg hnot]
      rw [hmat, Matrix.det_apply]
      rw [Finset.sum_eq_single πP]
      · simp only [Matrix.of_apply, ↓reduceIte, Finset.prod_const_one]
        rcases Int.units_eq_one_or (Equiv.Perm.sign πP) with h | h <;> simp [h]
      · intro π _ hne
        suffices h0 : (∏ j : Fin K, if π j = πP j then (1 : k) else 0) = 0 by simp [h0]
        have hex : ∃ j : Fin K, π j ≠ πP j := by
          by_contra hall; push Not at hall; exact hne (Equiv.ext hall)
        obtain ⟨j, hj⟩ := hex
        exact Finset.prod_eq_zero (Finset.mem_univ j) (if_neg hj)
      · intro h; exact absurd (Finset.mem_univ _) h
    exact hev1_ne hev1_0
  let s : LTSeries (PrimeSpectrum (MvPolynomial (σ3b K n) k)) :=
    { length := n
      toFun := fun i =>
        if h0 : i.1 = 0 then ⟨⊥, Ideal.isPrime_bot⟩
        else if h1 : i.1 = 1 then ⟨P1, hP1_prime⟩
        else ⟨Q ⟨i.1 - 2, by omega⟩, hQ_prime _⟩
      step := fun i => by
        by_cases h0 : i.1 = 0
        · have h0' : (i.castSucc).1 = 0 := by simp [h0]
          have h1 : (i.succ).1 ≠ 0 := by simp
          have h2 : (i.succ).1 = 1 := by simp [h0]
          rw [dif_pos h0', dif_neg h1, dif_pos h2]
          exact hbot_lt_P1
        · by_cases h1 : i.1 = 1
          · have h0' : (i.castSucc).1 ≠ 0 := by simp [h0]
            have h1' : (i.castSucc).1 = 1 := by simp [h1]
            have h2 : (i.succ).1 ≠ 0 := by simp
            have h3 : (i.succ).1 ≠ 1 := by simp; omega
            rw [dif_neg h0', dif_pos h1', dif_neg h2, dif_neg h3]
            have hidx : (⟨(i.succ).1 - 2, by omega⟩ : Fin (n - 1)) = ⟨0, by omega⟩ :=
              Fin.ext (by simp [h1])
            change P1 < Q ⟨(i.succ).1 - 2, by omega⟩
            rw [hidx]
            exact hP1_lt_Q0
          · have h0' : (i.castSucc).1 ≠ 0 := by simp [h0]
            have h1' : (i.castSucc).1 ≠ 1 := by simp [h1]
            have h2 : (i.succ).1 ≠ 0 := by simp
            have h3 : (i.succ).1 ≠ 1 := by simp; omega
            rw [dif_neg h0', dif_neg h1', dif_neg h2, dif_neg h3]
            have hidx1 : (⟨(i.castSucc).1 - 2, by omega⟩ : Fin (n - 1)) = ⟨i.1 - 2, by omega⟩ :=
              Fin.ext (by simp)
            have hidx2 : (⟨(i.succ).1 - 2, by omega⟩ : Fin (n - 1)) = ⟨(i.1 - 2) + 1, by omega⟩ :=
              Fin.ext (by simp; omega)
            change Q ⟨(i.castSucc).1 - 2, by omega⟩ < Q ⟨(i.succ).1 - 2, by omega⟩
            rw [hidx1, hidx2]
            exact hQ_step ⟨i.1 - 2, by omega⟩ }
  have hlast : s.last.asIdeal ≤ I' := by
    have h0 : ¬ ((Fin.last n).1 = 0) := by simp; omega
    have h1 : ¬ ((Fin.last n).1 = 1) := by simp; omega
    dsimp only [RelSeries.last, s]
    rw [dif_neg h0, dif_neg h1]
    have hidx : (⟨(Fin.last n).1 - 2, by omega⟩ : Fin (n - 1)) = ⟨n - 2, by omega⟩ :=
      Fin.ext (by simp)
    change Q ⟨(Fin.last n).1 - 2, by omega⟩ ≤ I'
    rw [hidx, hQ_last]
  exact height_ge_of_ltSeries I' s hlast

private lemma part3b_fiber_lower (k : Type) [Field k] (K n : ℕ) (hK : 2 ≤ K) :
    let equivIdx : σ3b K n ≃ Fin (K * (K + 1) + (n - 2)) :=
      (Fintype.equivFin (σ3b K n)).trans (finCongr (by simp [σ3b]))
    let e := MvPolynomial.renameEquiv k equivIdx
    let I := (RingHom.ker (phi3b k K n).toRingHom).map e.toRingHom
    ((K : ℕ) : WithBot ℕ∞) ≤
      maxBlowupFiberDim (MvPolynomial (Fin (K * (K + 1) + (n - 2))) k) I := by
  intro equivIdx e I
  let a' : MvPolynomial (σ3b K n) k := minor3b k K n (Fin.last K)
  let a : MvPolynomial (Fin (K * (K + 1) + (n - 2))) k := e a'
  have haI : a ∈ I := Ideal.mem_map_of_mem e.toRingHom (minor3b_mem_ker k K n hK (Fin.last K))
  have ha0 : a ≠ 0 := fun h => minor3b_last_ne_zero k K n (e.injective (by simpa [a] using h))
  let σHom : MvPolynomial (Fin (K * (K + 1) + (n - 2))) k →+* MvPolynomial (Fin (K + 1)) k :=
    (sigma3b k K n).toRingHom.comp e.symm.toRingHom
  have hσa : σHom a = (MvPolynomial.X 0) ^ K := by
    change sigma3b k K n (e.symm (e a')) = (MvPolynomial.X 0) ^ K
    rw [e.symm_apply_apply]
    exact sigma3b_minor_last k K n
  have hσa_ne : σHom a ≠ 0 := by
    rw [hσa]
    exact pow_ne_zero K (mvPoly_X_ne_zero (0 : Fin (K + 1)))
  have hdvd : ∀ b ∈ I, σHom a ∣ σHom b := by
    intro b hb
    have hb' : e.symm b ∈ RingHom.ker (phi3b k K n).toRingHom := by
      have h1 : b ∈ (RingHom.ker (phi3b k K n).toRingHom).map e.toRingHom := hb
      have h2 := Ideal.mem_map_of_mem e.symm.toRingHom h1
      rw [Ideal.map_map] at h2
      have hcomp : e.symm.toRingHom.comp e.toRingHom = RingHom.id _ := RingHom.ext fun x => e.symm_apply_apply x
      rw [hcomp, Ideal.map_id] at h2
      exact h2
    rw [hσa]
    exact sigma3b_dvd_of_mem_ker k K n hK hb'
  obtain ⟨ψ, hψA, hψfrac⟩ := exists_blowupChart_hom I a ha0 σHom hσa_ne hdvd
  let ev0 : MvPolynomial (Fin (K + 1)) k →ₐ[k] MvPolynomial (Fin K) k :=
    MvPolynomial.aeval fun i => Fin.cases 0 MvPolynomial.X i
  let χ : blowupChart (MvPolynomial (Fin (K * (K + 1) + (n - 2))) k) I a →+*
      MvPolynomial (Fin K) k :=
    ev0.toRingHom.comp ψ
  let m : Ideal (MvPolynomial (Fin (K * (K + 1) + (n - 2))) k) :=
    RingHom.ker (MvPolynomial.aeval (0 : Fin (K * (K + 1) + (n - 2)) → k)).toRingHom
  have hm_max : m.IsMaximal := by
    have hsurj : Function.Surjective
        (MvPolynomial.aeval (0 : Fin (K * (K + 1) + (n - 2)) → k) :
          MvPolynomial (Fin (K * (K + 1) + (n - 2))) k →ₐ[k] k) :=
      fun c => ⟨MvPolynomial.C c, MvPolynomial.aeval_C _ c⟩
    exact RingHom.ker_isMaximal_of_surjective _ hsurj
  have hkill : ∀ x ∈ m, χ (algebraMap _ (blowupChart _ I a) x) = 0 := by
    intro x hx
    change ev0 (ψ (algebraMap _ _ x)) = 0
    rw [hψA]
    change ev0 (sigma3b k K n (e.symm x)) = 0
    have hcomp : ev0.comp (sigma3b k K n) =
        (Algebra.ofId k (MvPolynomial (Fin K) k)).comp
          (MvPolynomial.aeval (0 : σ3b K n → k)) := by
      apply MvPolynomial.algHom_ext
      intro v
      cases v with
      | inl q =>
        rcases q with ⟨i, j⟩
        simp only [AlgHom.comp_apply, sigma3b, ev0, MvPolynomial.aeval_X, Pi.zero_apply, map_zero]
        by_cases hj : j.1 < K
        · rw [if_pos hj]
          by_cases hij : i.1 = j.1
          · simp [hij]
          · simp [hij]
        · rw [if_neg hj, map_mul, MvPolynomial.aeval_X, Fin.cases_zero, zero_mul]
      | inr t =>
        simp [sigma3b, ev0]
    have h1 := AlgHom.congr_fun hcomp (e.symm x)
    simp only [AlgHom.comp_apply] at h1
    rw [h1]
    have h0_eq :
        MvPolynomial.aeval (0 : σ3b K n → k) (e.symm x) =
        MvPolynomial.aeval (0 : Fin (K * (K + 1) + (n - 2)) → k) x := by
      have hce : (MvPolynomial.aeval (0 : σ3b K n → k)).comp e.symm.toAlgHom =
          MvPolynomial.aeval (0 : Fin (K * (K + 1) + (n - 2)) → k) := by
        apply MvPolynomial.algHom_ext
        intro i
        simp [e]
      exact AlgHom.congr_fun hce x
    rw [h0_eq]
    have hx0 : MvPolynomial.aeval (0 : Fin (K * (K + 1) + (n - 2)) → k) x = 0 := hx
    rw [hx0, map_zero]
  have hsurj : Function.Surjective χ := by
    intro p
    induction p using MvPolynomial.induction_on with
    | C c =>
      refine ⟨algebraMap (MvPolynomial (Fin (K * (K + 1) + (n - 2))) k)
        (blowupChart (MvPolynomial (Fin (K * (K + 1) + (n - 2))) k) I a) (MvPolynomial.C c), ?_⟩
      change ev0 (ψ (algebraMap (MvPolynomial (Fin (K * (K + 1) + (n - 2))) k)
        (blowupChart (MvPolynomial (Fin (K * (K + 1) + (n - 2))) k) I a) (MvPolynomial.C c))) =
        MvPolynomial.C c
      rw [hψA]
      change ev0 (sigma3b k K n (e.symm (MvPolynomial.C c))) = MvPolynomial.C c
      have hC : e.symm (MvPolynomial.C c) = MvPolynomial.C c := by
        rw [← MvPolynomial.algebraMap_eq, AlgEquiv.commutes]
        rfl
      rw [hC]
      simp [sigma3b, ev0]
    | add p₁ p₂ ih₁ ih₂ =>
      obtain ⟨b₁, hb₁⟩ := ih₁
      obtain ⟨b₂, hb₂⟩ := ih₂
      exact ⟨b₁ + b₂, by rw [map_add, hb₁, hb₂]⟩
    | mul_X p₁ i₀ ih =>
      obtain ⟨b₁, hb₁⟩ := ih
      obtain ⟨s, hs⟩ := sigma3b_minor_castSucc k K n hK i₀
      let mi : MvPolynomial (Fin (K * (K + 1) + (n - 2))) k := e (minor3b k K n i₀.castSucc)
      have hmiI : mi ∈ I := Ideal.mem_map_of_mem e.toRingHom (minor3b_mem_ker k K n hK i₀.castSucc)
      let xi : blowupChart (MvPolynomial (Fin (K * (K + 1) + (n - 2))) k) I a :=
        ⟨algebraMap _ (FractionRing _) mi / algebraMap _ (FractionRing _) a,
          Algebra.subset_adjoin ⟨mi, hmiI, rfl⟩⟩
      have hψxi : ψ xi = s • MvPolynomial.X i₀.succ := by
        have h1 := hψfrac mi hmiI
        rw [hσa] at h1
        have hσmi : σHom mi = s • ((MvPolynomial.X 0) ^ K * MvPolynomial.X i₀.succ) := by
          change sigma3b k K n (e.symm (e (minor3b k K n i₀.castSucc))) = _
          rw [e.symm_apply_apply]
          exact hs
        rw [hσmi, ← mul_smul_comm] at h1
        exact mul_left_cancel₀ (pow_ne_zero K (mvPoly_X_ne_zero (0 : Fin (K + 1)))) h1
      refine ⟨b₁ * (s⁻¹ • xi), ?_⟩
      rw [map_mul, hb₁]
      congr 1
      change ev0 (ψ (s⁻¹ • xi)) = MvPolynomial.X i₀
      have hsmul : ψ (s⁻¹ • xi) = s⁻¹ • ψ xi := by
        rcases Int.units_eq_one_or s⁻¹ with hs1 | hs1 <;> simp [hs1]
      rw [hsmul, hψxi, inv_smul_smul, MvPolynomial.aeval_X, Fin.cases_succ]
  have hdim_K : ringKrullDim (MvPolynomial (Fin K) k) = ((K : ℕ) : WithBot ℕ∞) := by
    rw [ringKrullDim_mvPolynomial_field k (Fin K), Nat.card_fin]
  calc ((K : ℕ) : WithBot ℕ∞)
      = ringKrullDim (MvPolynomial (Fin K) k) := hdim_K.symm
    _ ≤ chartFiberDim _ I m a := chartFiberDim_ge_of_surjective_hom I m a χ hsurj hkill
    _ ≤ blowupFiberDim _ I m :=
        le_iSup_of_le a (le_iSup_of_le haI (le_iSup_of_le ha0 le_rfl))
    _ ≤ maxBlowupFiberDim _ I := le_iSup_of_le m (le_iSup_of_le hm_max le_rfl)

theorem part3b_main (k : Type) [Field k] (n : ℕ) (hn : 2 ≤ n) (K : ℕ) (hK : 1 ≤ K) :
    ∃ (I : Ideal (MvPolynomial (Fin (K * (K + 1) + (n - 2))) k)),
      I.IsPrime ∧
      I.height = (n : ℕ) ∧
      ((K : ℕ) : WithBot ℕ∞) ≤
        maxBlowupFiberDim (MvPolynomial (Fin (K * (K + 1) + (n - 2))) k) I := by
  rcases eq_or_lt_of_le hK with rfl | hK_gt
  · have hN : 1 * (1 + 1) + (n - 2) = n := by omega
    rw [hN]
    obtain ⟨_, hI_prime, hI_ht, hdim⟩ := part1b_main k n (by omega)
    refine ⟨Ideal.span (Set.range (MvPolynomial.X : Fin n → MvPolynomial (Fin n) k)),
      hI_prime, hI_ht, ?_⟩
    rw [hdim]
    exact WithBot.coe_le_coe.mpr (Nat.cast_le.mpr (by omega))
  · have hK2 : 2 ≤ K := hK_gt
    let equivIdx : σ3b K n ≃ Fin (K * (K + 1) + (n - 2)) :=
      (Fintype.equivFin (σ3b K n)).trans (finCongr (by simp [σ3b]))
    let e := MvPolynomial.renameEquiv k equivIdx
    let I' : Ideal (MvPolynomial (σ3b K n) k) := RingHom.ker (phi3b k K n).toRingHom
    have hI'_prime : I'.IsPrime := RingHom.ker_isPrime _
    let I : Ideal (MvPolynomial (Fin (K * (K + 1) + (n - 2))) k) := I'.map e.toRingHom
    have hI_prime : I.IsPrime := Ideal.map_isPrime_of_equiv e.toRingEquiv
    have hI_ht : I.height = (n : ℕ) := by
      have h1 : I.height = I'.height := height_map_ringEquiv e.toRingEquiv I'
      rw [h1]
      exact le_antisymm (part3b_height_le k K n hK2 hn) (part3b_height_ge k K n hK2 hn)
    exact ⟨I, hI_prime, hI_ht, part3b_fiber_lower k K n hK2⟩

end Part3b

end OMA.P_mo_325174

theorem OMA.solution : type_of% @OMA.S_mo_325174.main := fun k _ =>
  ⟨fun _ _ _ _ _ d hdim I hI hI0 =>
      OMA.P_mo_325174.part1a_main (k := k) d hdim I hI hI0,
   fun d hd => OMA.P_mo_325174.part1b_main k d hd,
   fun n hn K => OMA.P_mo_325174.part2_main k n hn K,
   fun _ _ _ _ I hI hht => OMA.P_mo_325174.part3a_main I hI hht,
   fun n hn K hK => OMA.P_mo_325174.part3b_main k n hn K hK,
   fun _ _ _ I m hm r => OMA.P_mo_325174.part4_main I m hm r⟩
