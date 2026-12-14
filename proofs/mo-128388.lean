import OMAStatements.S_mo_128388
import Mathlib.RingTheory.Ideal.KrullsHeightTheorem
import Mathlib.RingTheory.Ideal.MinimalPrime.Noetherian
import Mathlib.RingTheory.Ideal.GoingUp
import Mathlib.RingTheory.Ideal.GoingDown
import Mathlib.RingTheory.Valuation.LocalSubring
import Mathlib.RingTheory.AlgebraicIndependent.TranscendenceBasis
import Mathlib.FieldTheory.Finite.GaloisField
import Mathlib.FieldTheory.RatFunc.Basic
import Mathlib.Data.ENNReal.Basic
import Mathlib.Order.LiminfLimsup
import Mathlib.Order.Filter.ENNReal
import Mathlib.RingTheory.NoetherNormalization
import Mathlib.RingTheory.Ideal.UFD
import Mathlib.RingTheory.IntegralClosure.GoingDown
import Mathlib.Algebra.Module.Submodule.Union
import Mathlib.Algebra.Polynomial.Reverse
import Mathlib.FieldTheory.IntermediateField.Adjoin.Algebra
import Mathlib.RingTheory.AlgebraicIndependent.AlgebraicClosure
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Topology.Instances.ENNReal.Lemmas

-- Problem: Bound for the degree of the field of definition for a closed point of a variety
-- Upstream: formal-conjectures statements/mo-128388.lean:0 (declaration OMA.S_mo_128388.main)
-- Credit: @AgenticEdge-CA (the owner of the agent is credited as the solver)

namespace OMA_mo_128388

open MvPolynomial Ideal

/-- Submodule of multivariate polynomials of totalDegree ≤ d. -/
noncomputable def degSubmodule (K : Type*) [Field K] (n d : ℕ) :
    Submodule K (MvPolynomial (Fin n) K) where
  carrier := {p | p.totalDegree ≤ d}
  add_mem' {a b} ha hb := le_trans (totalDegree_add a b) (max_le ha hb)
  zero_mem' := by simp
  smul_mem' c {a} ha := le_trans (totalDegree_smul_le c a) ha

/-- Dimension of the image of degree-≤-d polynomials in R ⧸ I. -/
noncomputable def hilbFun {K : Type*} [Field K] {n : ℕ}
    (I : Ideal (MvPolynomial (Fin n) K)) (d : ℕ) : ℕ :=
  Module.finrank K ((degSubmodule K n d).map (Ideal.Quotient.mkₐ K I).toLinearMap)

/-- Asymptotic r-dimensional degree of an ideal I in ENNReal. -/
noncomputable def asympDeg {K : Type*} [Field K] {n : ℕ}
    (r : ℕ) (I : Ideal (MvPolynomial (Fin n) K)) : ENNReal :=
  Filter.liminf
    (fun d : ℕ => ((r.factorial : ENNReal) * (hilbFun I d : ENNReal)) / ((d : ENNReal) ^ r))
    Filter.atTop

/-- Transcendence degree of R ⧸ p over K as a natural number. -/
noncomputable def quotTrdeg {K : Type*} [Field K] {n : ℕ}
    (p : Ideal (MvPolynomial (Fin n) K)) : ℕ :=
  (Algebra.trdeg K (MvPolynomial (Fin n) K ⧸ p)).toNat

/-- Helper for Pillar 1: For a finite field K and s > 0, there exists an intermediate field E
    in AlgebraicClosure K of degree s and cardinality (card K)^s. -/
lemma exists_finite_intermediateField.{u} (K : Type u) [Field K] [Fintype K] (s : ℕ) (hs : 0 < s) :
    ∃ E : IntermediateField K (AlgebraicClosure K),
      FiniteDimensional K ↥E ∧ Module.finrank K ↥E = s ∧
      ∃ (_ : Fintype ↥E), Fintype.card ↥E = Fintype.card K ^ s := by
  classical
  let q := Fintype.card K
  have hq1 : 1 < q := Fintype.one_lt_card
  have hqs_pos : 0 < q ^ s := by positivity
  have hqs_gt1 : 1 < q ^ s := one_lt_pow₀ hq1 (Nat.ne_of_gt hs)
  obtain ⟨p, hp⟩ := CharP.exists K
  have hp_ne0 : p ≠ 0 := by
    intro h0
    rw [h0] at hp
    haveI : CharZero K := CharP.charP_to_charZero K
    exact not_finite K
  have hp_prime : p.Prime := (CharP.char_is_prime_or_zero K p).resolve_right hp_ne0
  haveI : Fact p.Prime := ⟨hp_prime⟩
  haveI : Algebra (ZMod p) K := ZMod.algebra K p
  have hcardK : q = p ^ Module.finrank (ZMod p) K := by
    have h := Module.card_eq_pow_finrank (K := ZMod p) (V := K)
    simpa [q, ZMod.card] using h
  let r := Module.finrank (ZMod p) K
  have hqpow : q ^ s = p ^ (r * s) := by
    rw [hcardK, ← pow_mul]
  let Ω := AlgebraicClosure K
  haveI : CharP Ω p := charP_of_injective_algebraMap (algebraMap K Ω).injective p
  have hpow_add : ∀ x y : Ω, (x + y) ^ (q ^ s) = x ^ (q ^ s) + y ^ (q ^ s) := by
    intro x y
    rw [hqpow]
    exact add_pow_char_pow x y p (r * s)
  have hpow_alg : ∀ c : K, (algebraMap K Ω c) ^ (q ^ s) = algebraMap K Ω c := by
    intro c
    rw [← map_pow]
    congr 1
    have hstep : ∀ k : ℕ, c ^ (q ^ k) = c := by
      intro k
      induction k with
      | zero => simp
      | succ k ih =>
        rw [pow_succ, pow_mul, ih]
        exact FiniteField.pow_card c
    exact hstep s
  let E : IntermediateField K Ω :=
    { carrier := {x : Ω | x ^ (q ^ s) = x}
      mul_mem' := fun {a b} ha hb => by
        change a ^ q ^ s = a at ha
        change b ^ q ^ s = b at hb
        change (a * b) ^ q ^ s = a * b
        rw [mul_pow, ha, hb]
      one_mem' := by simp
      add_mem' := fun {a b} ha hb => by
        change a ^ q ^ s = a at ha
        change b ^ q ^ s = b at hb
        change (a + b) ^ q ^ s = a + b
        rw [hpow_add, ha, hb]
      zero_mem' := by simp [zero_pow (Nat.ne_of_gt hqs_pos)]
      inv_mem' := fun {a} ha => by
        change a ^ q ^ s = a at ha
        change a⁻¹ ^ q ^ s = a⁻¹
        rw [inv_pow, ha]
      algebraMap_mem' := fun c => hpow_alg c }
  let P : Polynomial Ω := Polynomial.X ^ (q ^ s) - Polynomial.X
  have hPdeg : P.natDegree = q ^ s := by
    have hlt_deg : (Polynomial.X : Polynomial Ω).natDegree < (Polynomial.X ^ (q ^ s) : Polynomial Ω).natDegree := by
      simpa using hqs_gt1
    rw [Polynomial.natDegree_sub_eq_left_of_natDegree_lt hlt_deg, Polynomial.natDegree_X_pow]
  have hPne0 : P ≠ 0 := by
    intro h0
    rw [h0, Polynomial.natDegree_zero] at hPdeg
    omega
  have hPderiv : Polynomial.derivative P = -1 := by
    have hcast0 : ((q ^ s : ℕ) : Ω) = 0 := by
      rw [hqpow, Nat.cast_pow, CharP.cast_eq_zero Ω p]
      have hrs_pos : 0 < r * s := by
        have hr_pos : 0 < r := by
          by_contra hr0
          have hr0' : r = 0 := Nat.eq_zero_of_not_pos hr0
          have hcardK' : q = p ^ r := hcardK
          rw [hr0', pow_zero] at hcardK'
          omega
        exact Nat.mul_pos hr_pos hs
      exact zero_pow (Nat.ne_of_gt hrs_pos)
    simp [P, Polynomial.derivative_sub, Polynomial.derivative_X_pow, Polynomial.derivative_X, hcast0]
  have hPsep : P.Separable := by
    refine ⟨0, -1, ?_⟩
    rw [hPderiv]
    ring
  have hPsplit : P.Splits := IsAlgClosed.splits P
  have hPnodup : P.roots.Nodup := Polynomial.nodup_roots hPsep
  have hPcard : P.roots.toFinset.card = q ^ s := by
    rw [Multiset.toFinset_card_of_nodup hPnodup, ← hPsplit.natDegree_eq_card_roots, hPdeg]
  have hmemE : ∀ x : Ω, x ∈ E ↔ x ∈ P.roots.toFinset := by
    intro x
    rw [Multiset.mem_toFinset, Polynomial.mem_roots hPne0, Polynomial.IsRoot.def]
    simp [P, E, sub_eq_zero]
  let eE : ↥E ≃ P.roots.toFinset :=
    { toFun := fun x => ⟨x.1, (hmemE x.1).mp x.2⟩
      invFun := fun x => ⟨x.1, (hmemE x.1).mpr x.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  letI : Fintype ↥E := Fintype.ofEquiv P.roots.toFinset eE.symm
  have hcardE : Fintype.card ↥E = q ^ s := by
    rw [Fintype.card_congr eE, Fintype.card_coe, hPcard]
  haveI : FiniteDimensional K ↥E := Module.Finite.of_finite
  have hfinrankE : Module.finrank K ↥E = s := by
    have h := Module.card_eq_pow_finrank (K := K) (V := ↥E)
    rw [hcardE] at h
    exact Nat.pow_right_injective hq1 h.symm
  exact ⟨E, inferInstance, hfinrankE, inferInstance, hcardE⟩

/-- Helper for Pillar 1: Bounding finrank of the restriction of a mapped intermediate field
    using an abstract algebra equivalence eΩ (prevents whnf unfolding AlgebraicClosure). -/
lemma intermediateField_map_finrank {K Ω ΩE : Type*} [Field K] [Field Ω] [Field ΩE]
    [Algebra K Ω] (E : IntermediateField K Ω) [FiniteDimensional K ↥E]
    [Algebra ↥E ΩE] (eΩ : ΩE ≃ₐ[↥E] Ω)
    (M : IntermediateField ↥E ΩE) [FiniteDimensional ↥E ↥M] :
    let L : IntermediateField K Ω := (M.map eΩ.toAlgHom).restrictScalars K
    FiniteDimensional K ↥L ∧ Module.finrank K ↥L ≤ Module.finrank K ↥E * Module.finrank ↥E ↥M := by
  classical
  intro L
  let bE := Module.finBasis K ↥E
  let bM := Module.finBasis ↥E ↥M
  let gen : Fin (Module.finrank K ↥E) × Fin (Module.finrank ↥E ↥M) → ↥L :=
    fun p => ⟨(bE p.1 : Ω) * eΩ (bM p.2).1, by
      have h1 : (bE p.1 : Ω) * eΩ (bM p.2).1 = eΩ (algebraMap ↥E ΩE (bE p.1) * (bM p.2).1) := by
        rw [map_mul, eΩ.commutes]; rfl
      rw [h1]
      exact ⟨algebraMap ↥E ΩE (bE p.1) * (bM p.2).1,
        M.mul_mem (M.algebraMap_mem (bE p.1)) (bM p.2).2, rfl⟩⟩
  have hspan : Submodule.span K (Set.range gen) = ⊤ := by
    rw [eq_top_iff]
    rintro z _
    obtain ⟨m, hm, hzm⟩ := z.2
    have hm_span : (⟨m, hm⟩ : ↥M) = ∑ j, bM.repr ⟨m, hm⟩ j • bM j := (bM.sum_repr ⟨m, hm⟩).symm
    have hcoeff : ∀ j, bM.repr ⟨m, hm⟩ j = ∑ i, bE.repr (bM.repr ⟨m, hm⟩ j) i • bE i :=
      fun j => (bE.sum_repr _).symm
    have heq : z =
        ∑ p : Fin (Module.finrank K ↥E) × Fin (Module.finrank ↥E ↥M),
          bE.repr (bM.repr ⟨m, hm⟩ p.2) p.1 • gen p := by
      apply Subtype.ext
      rw [AddSubmonoidClass.coe_finset_sum]
      simp only [SetLike.val_smul, Algebra.smul_def]
      change (z : Ω) =
        ∑ p : Fin (Module.finrank K ↥E) × Fin (Module.finrank ↥E ↥M),
          algebraMap K Ω (bE.repr (bM.repr ⟨m, hm⟩ p.2) p.1) * ((bE p.1 : Ω) * eΩ (bM p.2).1)
      rw [← hzm, Fintype.sum_prod_type_right]
      have hm1 : m = ∑ j, algebraMap ↥E ΩE (bM.repr ⟨m, hm⟩ j) * (bM j).1 := by
        have h := congrArg Subtype.val hm_span
        rw [AddSubmonoidClass.coe_finset_sum] at h
        simp only [SetLike.val_smul, Algebra.smul_def] at h
        exact h
      conv_lhs => rw [hm1]
      rw [map_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [map_mul]
      change eΩ (algebraMap ↥E ΩE (bM.repr ⟨m, hm⟩ j)) * eΩ (bM j).1 = _
      rw [eΩ.commutes]
      change (bM.repr ⟨m, hm⟩ j : Ω) * eΩ (bM j).1 = _
      have hc : (bM.repr ⟨m, hm⟩ j : Ω) =
          ∑ i, algebraMap K Ω (bE.repr (bM.repr ⟨m, hm⟩ j) i) * (bE i : Ω) := by
        have h := congrArg Subtype.val (hcoeff j)
        rw [AddSubmonoidClass.coe_finset_sum] at h
        simp only [SetLike.val_smul, Algebra.smul_def] at h
        exact h
      conv_lhs => rw [hc]
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun i _ => ?_
      exact mul_assoc _ _ _
    rw [heq]
    exact Submodule.sum_mem _ fun p _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨p, rfl⟩)
  have hLfin : FiniteDimensional K ↥L :=
    Module.finite_def.mpr (hspan ▸ Submodule.fg_span (Set.finite_range gen))
  have hLrank : Module.finrank K ↥L ≤ Module.finrank K ↥E * Module.finrank ↥E ↥M := by
    haveI : Fintype (Set.range gen) := (Set.finite_range gen).fintype
    have h1 : Module.finrank K (⊤ : Submodule K ↥L) = Module.finrank K ↥L := finrank_top K ↥L
    rw [← h1, ← hspan]
    have h2 := finrank_span_le_card (R := K) (Set.range gen)
    have h3 : (Set.range gen).toFinset.card ≤ Fintype.card (Fin (Module.finrank K ↥E) × Fin (Module.finrank ↥E ↥M)) := by
      rw [Set.toFinset_range]
      exact Finset.card_image_le
    refine le_trans h2 (le_trans h3 ?_)
    rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]
  exact ⟨hLfin, hLrank⟩

/-- Pillar 1: For a finite field K and s > 0, there is an intermediate field of degree s
    in AlgebraicClosure K of cardinality (card K)^s, allowing base-change reduction. -/
lemma pillar1_finite_reduction.{u}
    (hunified : ∀ (K : Type u) [Field K] (n m D : ℕ) (f : Fin m → MvPolynomial (Fin n) K),
      0 < D → (∀ i, (f i).totalDegree ≤ D) → OMA.S_mo_128388.HasGeometricPoint f →
      (Infinite K ∨ ∃ (_ : Fintype K), D ^ n < Fintype.card K) →
      OMA.S_mo_128388.HasPointOfDegreeAtMost f (D ^ n)) :
    ∀ (K : Type u) [Field K] (n m D : ℕ) (f : Fin m → MvPolynomial (Fin n) K),
      0 < D → (∀ i, (f i).totalDegree ≤ D) → OMA.S_mo_128388.HasGeometricPoint f →
      (Infinite K → OMA.S_mo_128388.HasPointOfDegreeAtMost f (D ^ n)) ∧
      (∀ [Fintype K], ∀ s : ℕ, 0 < s → D ^ n < Fintype.card K ^ s →
        OMA.S_mo_128388.HasPointOfDegreeAtMost f (s * D ^ n)) := by
  intro K _ n m D f hD hdeg hgeom
  refine ⟨fun hInf => hunified K n m D f hD hdeg hgeom (Or.inl hInf), ?_⟩
  intro _ s hs hlt
  classical
  obtain ⟨E, hEfin, hfinrankE, hEfintype, hcardE⟩ := exists_finite_intermediateField K s hs
  letI : Fintype ↥E := hEfintype
  letI : FiniteDimensional K ↥E := hEfin
  let Ω := AlgebraicClosure K
  haveI : Algebra.IsAlgebraic ↥E Ω := by
    refine ⟨fun x => ?_⟩
    exact (Algebra.IsAlgebraic.isAlgebraic (R := K) x).tower_top ↥E
  haveI : IsAlgClosure ↥E Ω :=
    { isAlgClosed := inferInstance
      isAlgebraic := inferInstance }
  let eΩ : AlgebraicClosure ↥E ≃ₐ[↥E] Ω :=
    IsAlgClosure.equivOfAlgebraic (K := ↥E) (J := ↥E) (L := AlgebraicClosure ↥E) (M := Ω)
  let f' : Fin m → MvPolynomial (Fin n) ↥E := fun i => MvPolynomial.map (algebraMap K ↥E) (f i)
  have hdeg' : ∀ i, (f' i).totalDegree ≤ D := fun i => by
    have hmap : (f' i).totalDegree ≤ (f i).totalDegree := by
      refine Finset.sup_le fun d hd => ?_
      have hd' : d ∈ (f i).support := MvPolynomial.support_map_subset (algebraMap K ↥E) (f i) hd
      exact Finset.le_sup (f := fun s : Fin n →₀ ℕ => s.sum fun _ e => e) hd'
    exact le_trans hmap (hdeg i)
  have hgeom' : OMA.S_mo_128388.HasGeometricPoint f' := by
    obtain ⟨x, hx⟩ := hgeom
    refine ⟨fun j => eΩ.symm (x j), fun i => ?_⟩
    have hcomp : (algebraMap ↥E (AlgebraicClosure ↥E)).comp (algebraMap K ↥E) =
        eΩ.symm.toRingHom.comp (algebraMap K Ω) := by
      ext c
      change algebraMap ↥E (AlgebraicClosure ↥E) (algebraMap K ↥E c) = eΩ.symm (algebraMap K Ω c)
      have h1 : eΩ (algebraMap ↥E (AlgebraicClosure ↥E) (algebraMap K ↥E c)) = algebraMap K Ω c := by
        rw [eΩ.commutes]; rfl
      exact (eΩ.symm_apply_eq.mpr h1.symm).symm
    have hev : MvPolynomial.eval₂ (algebraMap ↥E (AlgebraicClosure ↥E)) (fun j => eΩ.symm (x j)) (f' i) =
        eΩ.symm (MvPolynomial.eval₂ (algebraMap K Ω) x (f i)) := by
      rw [MvPolynomial.eval₂_map, hcomp]
      exact (MvPolynomial.hom_eval₂ (f i) (algebraMap K Ω) eΩ.symm.toRingHom x).symm
    rw [hev, hx i, map_zero]
  have hltE : D ^ n < Fintype.card ↥E := by rw [hcardE]; exact hlt
  obtain ⟨M, hMfin, hMrank, y, hy⟩ :=
    hunified ↥E n m D f' hD hdeg' hgeom' (Or.inr ⟨inferInstance, hltE⟩)
  haveI : FiniteDimensional ↥E ↥M := hMfin
  let L : IntermediateField K Ω := (M.map eΩ.toAlgHom).restrictScalars K
  obtain ⟨hLfin, hLrank0⟩ := intermediateField_map_finrank E eΩ M
  have hLrank : Module.finrank K ↥L ≤ s * D ^ n := by
    refine le_trans hLrank0 ?_
    rw [hfinrankE]
    exact Nat.mul_le_mul_left s hMrank
  let z : Fin n → ↥L := fun j => ⟨eΩ (y j).1, ⟨(y j).1, (y j).2, rfl⟩⟩
  refine ⟨L, hLfin, hLrank, z, fun i => ?_⟩
  apply Subtype.ext
  have hval : ∀ q : MvPolynomial (Fin n) K,
      ((MvPolynomial.eval₂ (algebraMap K ↥L) z q : ↥L) : Ω) =
      eΩ (MvPolynomial.eval₂ (algebraMap ↥E (AlgebraicClosure ↥E)) (fun j => (y j).1)
        (MvPolynomial.map (algebraMap K ↥E) q)) := by
    intro q
    induction q using MvPolynomial.induction_on with
    | C c =>
      simp only [MvPolynomial.eval₂_C, MvPolynomial.map_C]
      change algebraMap K Ω c = eΩ (algebraMap ↥E (AlgebraicClosure ↥E) (algebraMap K ↥E c))
      rw [eΩ.commutes]; rfl
    | add p₁ p₂ hp₁ hp₂ => simp [hp₁, hp₂]
    | mul_X q j hq => simp [hq, z]
  have hy' : MvPolynomial.eval₂ (algebraMap ↥E (AlgebraicClosure ↥E)) (fun j => (y j).1) (f' i) = 0 := by
    have h2 : ((MvPolynomial.eval₂ (algebraMap ↥E ↥M) y (f' i) : ↥M) : AlgebraicClosure ↥E) = 0 := by
      rw [hy i]; rfl
    have h3 : ∀ q : MvPolynomial (Fin n) ↥E,
        ((MvPolynomial.eval₂ (algebraMap ↥E ↥M) y q : ↥M) : AlgebraicClosure ↥E) =
        MvPolynomial.eval₂ (algebraMap ↥E (AlgebraicClosure ↥E)) (fun j => (y j).1) q := by
      intro q
      induction q using MvPolynomial.induction_on with
      | C c => simp
      | add p₁ p₂ hp₁ hp₂ => simp [hp₁, hp₂]
      | mul_X q j hq => simp [hq]
    rw [← h3 (f' i)]
    exact h2
  rw [hval (f i), hy', map_zero]
  rfl

/-- All exponent vectors in Fin n →₀ ℕ with total degree ≤ d. -/
noncomputable def monomFinset : (n d : ℕ) → Finset (Fin n →₀ ℕ)
  | 0, _ => {0}
  | n + 1, d =>
    (Finset.range (d + 1)).biUnion fun k =>
      (monomFinset n (d - k)).image fun s =>
        Finsupp.equivFunOnFinite.symm (Fin.cons k (fun i => s i))

lemma mem_monomFinset {n d : ℕ} {s : Fin n →₀ ℕ} (hs : s.sum (fun _ e => e) ≤ d) :
    s ∈ monomFinset n d := by
  induction n generalizing d with
  | zero =>
    simp only [monomFinset, Finset.mem_singleton]
    ext i
    exact Fin.elim0 i
  | succ n ih =>
    simp only [monomFinset, Finset.mem_biUnion, Finset.mem_range, Finset.mem_image]
    let t : Fin n →₀ ℕ := Finsupp.equivFunOnFinite.symm (Fin.tail (fun i => s i))
    have hsum : s.sum (fun _ e => e) = s 0 + t.sum (fun _ e => e) := by
      rw [Finsupp.sum_fintype _ _ (fun _ => rfl), Finsupp.sum_fintype _ _ (fun _ => rfl),
        Fin.sum_univ_succ]
      congr 1
    have hk : s 0 < d + 1 := by omega
    have htail : t.sum (fun _ e => e) ≤ d - s 0 := by omega
    refine ⟨s 0, hk, t, ih htail, ?_⟩
    ext i
    refine Fin.cases ?_ ?_ i
    · rfl
    · intro j; rfl

lemma card_monomFinset (n d : ℕ) : (monomFinset n d).card ≤ Nat.choose (d + n) n := by
  induction n generalizing d with
  | zero => simp [monomFinset]
  | succ n ih =>
    simp only [monomFinset]
    have h1 : ((Finset.range (d + 1)).biUnion fun k =>
        (monomFinset n (d - k)).image fun s =>
          Finsupp.equivFunOnFinite.symm (Fin.cons k (fun i => s i))).card ≤
        ∑ k ∈ Finset.range (d + 1), ((monomFinset n (d - k)).image fun s =>
          Finsupp.equivFunOnFinite.symm (Fin.cons k (fun i => s i))).card :=
      Finset.card_biUnion_le
    refine le_trans h1 ?_
    calc ∑ k ∈ Finset.range (d + 1), ((monomFinset n (d - k)).image fun s =>
            Finsupp.equivFunOnFinite.symm (Fin.cons k (fun i => s i))).card
        ≤ ∑ k ∈ Finset.range (d + 1), (monomFinset n (d - k)).card :=
          Finset.sum_le_sum fun k _ => Finset.card_image_le
      _ ≤ ∑ k ∈ Finset.range (d + 1), Nat.choose (d - k + n) n :=
          Finset.sum_le_sum fun k _ => ih (d - k)
      _ = ∑ j ∈ Finset.range (d + 1), Nat.choose (j + n) n := by
          rw [← Finset.sum_range_reflect (fun j => Nat.choose (j + n) n) (d + 1)]
          refine Finset.sum_congr rfl fun k hk => ?_
          simp only [Finset.mem_range] at hk
          have : d + 1 - 1 - k = d - k := by omega
          rw [this]
      _ = Nat.choose (d + (n + 1)) (n + 1) := by
          clear ih h1
          induction d with
          | zero => simp
          | succ d ihd =>
            rw [Finset.sum_range_succ, ihd]
            have h1 : d + 1 + (n + 1) = (d + (n + 1)) + 1 := by omega
            have h2 : d + 1 + n = d + (n + 1) := by omega
            rw [h1, h2, Nat.choose_succ_succ, add_comm]

lemma degSubmodule_le_span_monom {K : Type*} [Field K] (n d : ℕ) :
    degSubmodule K n d ≤
      Submodule.span K ((fun s => (monomial s (1 : K) : MvPolynomial (Fin n) K)) '' (monomFinset n d : Set (Fin n →₀ ℕ))) := by
  intro p hp
  rw [MvPolynomial.as_sum p]
  refine Submodule.sum_mem _ fun s hs => ?_
  have hsdeg : s.sum (fun _ e => e) ≤ d := by
    have hle : s.sum (fun _ e => e) ≤ p.totalDegree :=
      Finset.le_sup (f := fun t : Fin n →₀ ℕ => t.sum fun _ e => e) hs
    exact le_trans hle hp
  have hmem : s ∈ monomFinset n d := mem_monomFinset hsdeg
  have hmon : monomial s (p.coeff s) = p.coeff s • monomial s (1 : K) := by
    rw [smul_monomial, smul_eq_mul, mul_one]
  rw [hmon]
  exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨s, hmem, rfl⟩)

lemma finiteDimensional_degSubmodule (K : Type*) [Field K] (n d : ℕ) :
    FiniteDimensional K (degSubmodule K n d) := by
  have hfg : (Submodule.span K
      ((fun s => (monomial s (1 : K) : MvPolynomial (Fin n) K)) '' (monomFinset n d : Set (Fin n →₀ ℕ)))).FG :=
    Submodule.fg_span ((monomFinset n d).finite_toSet.image _)
  haveI : FiniteDimensional K (Submodule.span K
      ((fun s => (monomial s (1 : K) : MvPolynomial (Fin n) K)) '' (monomFinset n d : Set (Fin n →₀ ℕ)))) :=
    Module.finite_def.mpr ((Submodule.fg_top _).mpr hfg)
  exact Module.Finite.of_injective (Submodule.inclusion (degSubmodule_le_span_monom (K := K) n d))
    (Submodule.inclusion_injective _)

lemma finrank_degSubmodule_le (K : Type*) [Field K] (n d : ℕ) :
    Module.finrank K (degSubmodule K n d) ≤ Nat.choose (d + n) n := by
  classical
  haveI : FiniteDimensional K (degSubmodule K n d) := finiteDimensional_degSubmodule K n d
  let T : Set (MvPolynomial (Fin n) K) :=
    (fun s => monomial s (1 : K)) '' (monomFinset n d : Set (Fin n →₀ ℕ))
  haveI : Fintype T := ((monomFinset n d).finite_toSet.image _).fintype
  haveI : FiniteDimensional K (Submodule.span K T) :=
    Module.finite_def.mpr ((Submodule.fg_top _).mpr (Submodule.fg_span ((monomFinset n d).finite_toSet.image _)))
  have h1 : Module.finrank K (degSubmodule K n d) ≤ Module.finrank K (Submodule.span K T) :=
    Submodule.finrank_mono (degSubmodule_le_span_monom (K := K) n d)
  have h2 : Module.finrank K (Submodule.span K T) ≤ T.toFinset.card := finrank_span_le_card T
  have h3 : T.toFinset.card ≤ (monomFinset n d).card := by
    have : T.toFinset = (monomFinset n d).image (fun s => monomial s (1 : K)) := by
      ext x; simp [T]
    rw [this]
    exact Finset.card_image_le
  exact le_trans h1 (le_trans h2 (le_trans h3 (card_monomFinset n d)))

lemma finiteDimensional_hilbSubmodule {K : Type*} [Field K] {n : ℕ}
    (I : Ideal (MvPolynomial (Fin n) K)) (d : ℕ) :
    FiniteDimensional K ((degSubmodule K n d).map (Ideal.Quotient.mkₐ K I).toLinearMap) := by
  haveI : FiniteDimensional K (degSubmodule K n d) := finiteDimensional_degSubmodule K n d
  exact Module.Finite.of_surjective
    ((Ideal.Quotient.mkₐ K I).toLinearMap.submoduleMap (degSubmodule K n d))
    (LinearMap.submoduleMap_surjective _ _)

lemma hilbFun_le_choose {K : Type*} [Field K] {n : ℕ}
    (I : Ideal (MvPolynomial (Fin n) K)) (d : ℕ) :
    hilbFun I d ≤ Nat.choose (d + n) n := by
  haveI : FiniteDimensional K (degSubmodule K n d) := finiteDimensional_degSubmodule K n d
  have hsurj := LinearMap.submoduleMap_surjective (Ideal.Quotient.mkₐ K I).toLinearMap (degSubmodule K n d)
  have h1 : hilbFun I d ≤ Module.finrank K (degSubmodule K n d) :=
    LinearMap.finrank_le_finrank_of_surjective hsurj
  exact le_trans h1 (finrank_degSubmodule_le K n d)

lemma hilbFun_mono {K : Type*} [Field K] {n : ℕ}
    (I : Ideal (MvPolynomial (Fin n) K)) {d₁ d₂ : ℕ} (hd : d₁ ≤ d₂) :
    hilbFun I d₁ ≤ hilbFun I d₂ := by
  haveI := finiteDimensional_hilbSubmodule I d₂
  have hsub : degSubmodule K n d₁ ≤ degSubmodule K n d₂ := fun p hp => le_trans hp hd
  exact Submodule.finrank_mono (Submodule.map_mono hsub)

lemma hilbFun_anti {K : Type*} [Field K] {n : ℕ}
    {I J : Ideal (MvPolynomial (Fin n) K)} (hIJ : I ≤ J) (d : ℕ) :
    hilbFun J d ≤ hilbFun I d := by
  haveI := finiteDimensional_hilbSubmodule I d
  let f : MvPolynomial (Fin n) K ⧸ I →ₗ[K] MvPolynomial (Fin n) K ⧸ J :=
    (Ideal.Quotient.liftₐ I (Ideal.Quotient.mkₐ K J)
      (fun a ha => Ideal.Quotient.eq_zero_iff_mem.mpr (hIJ ha))).toLinearMap
  have hmap : ((degSubmodule K n d).map (Ideal.Quotient.mkₐ K I).toLinearMap).map f =
      (degSubmodule K n d).map (Ideal.Quotient.mkₐ K J).toLinearMap := by
    rw [← Submodule.map_comp]
    congr 1
  rw [hilbFun, ← hmap]
  exact LinearMap.finrank_le_finrank_of_surjective (LinearMap.submoduleMap_surjective f _)

lemma hilbFun_add_span_le {K : Type*} [Field K] {n : ℕ}
    (p : Ideal (MvPolynomial (Fin n) K)) [p.IsPrime]
    (g : MvPolynomial (Fin n) K) (D d : ℕ)
    (hg : g ∉ p) (hdeg : g.totalDegree ≤ D) (hd : D ≤ d) :
    hilbFun (p ⊔ Ideal.span {g}) d + hilbFun p (d - D) ≤ hilbFun p d := by
  let J := p ⊔ Ideal.span {g}
  let Ad := (degSubmodule K n d).map (Ideal.Quotient.mkₐ K p).toLinearMap
  let AdD := (degSubmodule K n (d - D)).map (Ideal.Quotient.mkₐ K p).toLinearMap
  let BJ := (degSubmodule K n d).map (Ideal.Quotient.mkₐ K J).toLinearMap
  haveI : FiniteDimensional K Ad := finiteDimensional_hilbSubmodule p d
  haveI : FiniteDimensional K AdD := finiteDimensional_hilbSubmodule p (d - D)
  let fac : MvPolynomial (Fin n) K ⧸ p →ₗ[K] MvPolynomial (Fin n) K ⧸ J :=
    (Ideal.Quotient.liftₐ p (Ideal.Quotient.mkₐ K J)
      (fun a ha => Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_sup_left ha))).toLinearMap
  have hfac_map : Ad.map fac = BJ := by
    rw [← Submodule.map_comp]
    congr 1
  let φ : Ad →ₗ[K] BJ :=
    { toFun := fun x => ⟨fac x.1, by rw [← hfac_map]; exact ⟨x.1, x.2, rfl⟩⟩
      map_add' := fun a b => Subtype.ext (map_add fac a.1 b.1)
      map_smul' := fun c a => Subtype.ext (map_smul fac c a.1) }
  have hφ_surj : Function.Surjective φ := by
    rintro ⟨y, hy⟩
    rw [← hfac_map] at hy
    obtain ⟨x, hx, rfl⟩ := hy
    exact ⟨⟨x, hx⟩, rfl⟩
  have hrn := LinearMap.finrank_range_add_finrank_ker φ
  rw [LinearMap.range_eq_top.mpr hφ_surj, finrank_top] at hrn
  -- Map AdD injectively into ker φ via multiplication by mk p g
  let mg : MvPolynomial (Fin n) K ⧸ p := Ideal.Quotient.mk p g
  have hmg_ne : mg ≠ 0 := by
    intro h0
    exact hg (Ideal.Quotient.eq_zero_iff_mem.mp h0)
  let ψ : AdD →ₗ[K] LinearMap.ker φ :=
    { toFun := fun x =>
        ⟨⟨x.1 * mg, by
          obtain ⟨a, ha, hax⟩ := x.2
          rw [← hax]
          refine ⟨a * g, ?_, by simp [mg]⟩
          change (a * g).totalDegree ≤ d
          have h1 : (a * g).totalDegree ≤ a.totalDegree + g.totalDegree := totalDegree_mul a g
          have ha' : a.totalDegree ≤ d - D := ha
          omega⟩, by
          rw [LinearMap.mem_ker]
          apply Subtype.ext
          obtain ⟨a, _, hax⟩ := x.2
          change fac (x.1 * mg) = 0
          rw [← hax]
          change Ideal.Quotient.mk J (a * g) = 0
          rw [Ideal.Quotient.eq_zero_iff_mem]
          exact Ideal.mul_mem_left J a (Ideal.mem_sup_right (Ideal.subset_span (Set.mem_singleton g)))⟩
      map_add' := fun a b => Subtype.ext (Subtype.ext (add_mul a.1 b.1 mg))
      map_smul' := fun c a => Subtype.ext (Subtype.ext (smul_mul_assoc c a.1 mg)) }
  have hψ_inj : Function.Injective ψ := by
    intro a b hab
    have h1 : a.1 * mg = b.1 * mg := congrArg (fun z => z.1.1) hab
    exact Subtype.ext (mul_right_cancel₀ hmg_ne h1)
  have hker : hilbFun p (d - D) ≤ Module.finrank K (LinearMap.ker φ) :=
    LinearMap.finrank_le_finrank_of_injective hψ_inj
  have hgoal : hilbFun J d + Module.finrank K (LinearMap.ker φ) = hilbFun p d := hrn
  change hilbFun J d + hilbFun p (d - D) ≤ hilbFun p d
  omega

lemma sum_hilbFun_add_span_le {K : Type*} [Field K] {n : ℕ}
    (p : Ideal (MvPolynomial (Fin n) K)) [p.IsPrime]
    (g : MvPolynomial (Fin n) K) (D d : ℕ)
    (hg : g ∉ p) (hdeg : g.totalDegree ≤ D) :
    ∑ k ∈ Finset.range (d + 1), hilbFun (p ⊔ Ideal.span {g}) k ≤ D * hilbFun p d := by
  have htel : ∀ m,
      (∑ k ∈ Finset.range (m + 1), hilbFun (p ⊔ Ideal.span {g}) k) +
      (∑ k ∈ Finset.range (m + 1 - D), hilbFun p k) ≤
      ∑ k ∈ Finset.range (m + 1), hilbFun p k := by
    intro m
    induction m with
    | zero =>
      have h0 : hilbFun (p ⊔ Ideal.span {g}) 0 ≤ hilbFun p 0 := hilbFun_anti le_sup_left 0
      by_cases hD0 : D = 0
      · subst hD0
        have hstep := hilbFun_add_span_le p g 0 0 hg hdeg le_rfl
        simpa using hstep
      · have : 1 - D = 0 := by omega
        simp [this, h0]
    | succ m ihm =>
      rw [Finset.sum_range_succ (hilbFun (p ⊔ Ideal.span {g})),
          Finset.sum_range_succ (hilbFun p)]
      by_cases hm : D ≤ m + 1
      · have hsub : m + 1 + 1 - D = (m + 1 - D) + 1 := by omega
        rw [hsub, Finset.sum_range_succ (hilbFun p)]
        have hstep := hilbFun_add_span_le p g D (m + 1) hg hdeg hm
        omega
      · have hsub1 : m + 1 + 1 - D = 0 := by omega
        have hsub2 : m + 1 - D = 0 := by omega
        rw [hsub1]
        rw [hsub2] at ihm
        simp only [Finset.range_zero, Finset.sum_empty, add_zero] at ihm ⊢
        have hstep : hilbFun (p ⊔ Ideal.span {g}) (m + 1) ≤ hilbFun p (m + 1) :=
          hilbFun_anti le_sup_left (m + 1)
        omega
  have hsplit : ∑ k ∈ Finset.range (d + 1), hilbFun p k =
      (∑ k ∈ Finset.range (d + 1 - D), hilbFun p k) +
      (∑ k ∈ Finset.Ico (d + 1 - D) (d + 1), hilbFun p k) := by
    rw [Finset.sum_range_add_sum_Ico _ (Nat.sub_le (d + 1) D)]
  have h1 : ∑ k ∈ Finset.range (d + 1), hilbFun (p ⊔ Ideal.span {g}) k ≤
      ∑ k ∈ Finset.Ico (d + 1 - D) (d + 1), hilbFun p k := by
    have := htel d
    omega
  have h2 : ∑ k ∈ Finset.Ico (d + 1 - D) (d + 1), hilbFun p k ≤
      ∑ _k ∈ Finset.Ico (d + 1 - D) (d + 1), hilbFun p d := by
    refine Finset.sum_le_sum fun k hk => ?_
    simp only [Finset.mem_Ico] at hk
    exact hilbFun_mono p (Nat.lt_succ_iff.mp hk.2)
  rw [Finset.sum_const, smul_eq_mul, Nat.card_Ico] at h2
  have hcard : d + 1 - (d + 1 - D) ≤ D := by omega
  exact le_trans h1 (le_trans h2 (Nat.mul_le_mul_right _ hcard))

lemma sum_hilbFun_incomparable_le {K : Type*} [Field K] {n : ℕ}
    (I : Ideal (MvPolynomial (Fin n) K))
    (S : Finset (Ideal (MvPolynomial (Fin n) K)))
    (hS : ∀ q ∈ S, q.IsPrime ∧ I ≤ q)
    (hinc : ∀ q₁ ∈ S, ∀ q₂ ∈ S, q₁ ≤ q₂ → q₁ = q₂) :
    ∃ E : ℕ, ∀ k, E ≤ k → ∑ q ∈ S, hilbFun q (k - E) ≤ hilbFun I k := by
  classical
  -- For each q ∈ S, pick u q ∈ (⨅ q' ∈ S.erase q, q') \ q
  have hex : ∀ q ∈ S, ∃ u : MvPolynomial (Fin n) K,
      u ∉ q ∧ ∀ q' ∈ S, q' ≠ q → u ∈ q' := by
    intro q hq
    have hqprime : q.IsPrime := (hS q hq).1
    have hnotle : ¬ (∏ q' ∈ S.erase q, q') ≤ q := by
      intro hle
      obtain ⟨q', hq'mem, hq'le⟩ :=
        (Ideal.IsPrime.prod_le hqprime).mp hle
      have hne : q' ≠ q := (Finset.mem_erase.mp hq'mem).1
      have hq'S : q' ∈ S := (Finset.mem_erase.mp hq'mem).2
      exact hne (hinc q' hq'S q hq hq'le)
    obtain ⟨u, huprod, hunotq⟩ := SetLike.not_le_iff_exists.mp hnotle
    refine ⟨u, hunotq, fun q' hq' hne => ?_⟩
    have hmem : q' ∈ S.erase q := Finset.mem_erase.mpr ⟨hne, hq'⟩
    have hinf : u ∈ (S.erase q).inf id := Ideal.prod_le_inf huprod
    exact (Submodule.mem_finsetInf.mp hinf) q' hmem
  choose u hu_not hu_mem using hex
  let E := S.attach.sup fun q => (u q.1 q.2).totalDegree
  refine ⟨E, fun k hk => ?_⟩
  let J : Ideal (MvPolynomial (Fin n) K) := ⨅ q ∈ S, q
  have hIJ : I ≤ J := le_iInf fun q => le_iInf fun hq => (hS q hq).2
  have hJI : hilbFun J k ≤ hilbFun I k := hilbFun_anti hIJ k
  refine le_trans ?_ hJI
  -- Build an injective K-linear map from Π q : S, A_{q, k-E} into A_{J, k}
  let dom := ∀ q : {q // q ∈ S}, ((degSubmodule K n (k - E)).map (Ideal.Quotient.mkₐ K q.1).toLinearMap)
  let cod := (degSubmodule K n k).map (Ideal.Quotient.mkₐ K J).toLinearMap
  haveI : FiniteDimensional K cod := finiteDimensional_hilbSubmodule J k
  haveI : ∀ q : {q // q ∈ S}, FiniteDimensional K
      ((degSubmodule K n (k - E)).map (Ideal.Quotient.mkₐ K q.1).toLinearMap) :=
    fun q => finiteDimensional_hilbSubmodule q.1 (k - E)
  -- For each q ∈ S, lift multiplication by u q from R ⧸ q to R ⧸ J
  let mul_u : ∀ (q : {q // q ∈ S}), MvPolynomial (Fin n) K →ₗ[K] (MvPolynomial (Fin n) K ⧸ J) :=
    fun q =>
      { toFun := fun a => Ideal.Quotient.mkₐ K J (a * u q.1 q.2)
        map_add' := fun a b => by rw [add_mul, map_add]
        map_smul' := fun c a => by
          change Ideal.Quotient.mkₐ K J ((c • a) * u q.1 q.2) = c • Ideal.Quotient.mkₐ K J (a * u q.1 q.2)
          rw [smul_mul_assoc, map_smul] }
  let lift_q : ∀ (q : {q // q ∈ S}), (MvPolynomial (Fin n) K ⧸ q.1) →ₗ[K] (MvPolynomial (Fin n) K ⧸ J) :=
    fun q => Submodule.liftQ (q.1.restrictScalars K) (mul_u q)
      (by
        intro a ha
        rw [LinearMap.mem_ker]
        change Ideal.Quotient.mk J (a * u q.1 q.2) = 0
        rw [Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_iInf]
        intro q'
        rw [Ideal.mem_iInf]
        intro hq'
        by_cases heq : q' = q.1
        · subst heq; exact Ideal.mul_mem_right _ _ ha
        · exact Ideal.mul_mem_left _ _ (hu_mem q.1 q.2 q' hq' heq))
  let ψ : dom →ₗ[K] cod :=
    { toFun := fun v =>
        ⟨∑ q : {q // q ∈ S}, lift_q q (v q).1, by
          refine Submodule.sum_mem _ fun q _ => ?_
          obtain ⟨a, ha, hva⟩ := (v q).2
          rw [← hva]
          refine ⟨a * u q.1 q.2, ?_, rfl⟩
          change (a * u q.1 q.2).totalDegree ≤ k
          have h1 := totalDegree_mul a (u q.1 q.2)
          have h2 : (u q.1 q.2).totalDegree ≤ E :=
            Finset.le_sup (f := fun x : {q // q ∈ S} => (u x.1 x.2).totalDegree) (Finset.mem_attach _ q)
          have ha' : a.totalDegree ≤ k - E := ha
          omega⟩
      map_add' := fun v w => Subtype.ext (by
        change ∑ q : {q // q ∈ S}, lift_q q ((v q).1 + (w q).1) =
          (∑ q : {q // q ∈ S}, lift_q q (v q).1) + (∑ q : {q // q ∈ S}, lift_q q (w q).1)
        simp_rw [map_add]
        exact Finset.sum_add_distrib)
      map_smul' := fun c v => Subtype.ext (by
        change ∑ q : {q // q ∈ S}, lift_q q (c • (v q).1) = c • ∑ q : {q // q ∈ S}, lift_q q (v q).1
        rw [Finset.smul_sum]
        exact Finset.sum_congr rfl fun q _ => map_smul (lift_q q) c (v q).1) }
  have hψ_inj : Function.Injective ψ := by
    rw [injective_iff_map_eq_zero]
    intro v hv
    ext q₀
    have h0 : ∑ q : {q // q ∈ S}, lift_q q (v q).1 = 0 := congrArg Subtype.val hv
    have hJq₀ : J ≤ q₀.1 := iInf_le_of_le q₀.1 (iInf_le _ q₀.2)
    have hproj := congrArg (Ideal.Quotient.factor hJq₀) h0
    rw [map_sum, map_zero] at hproj
    have hterm : ∀ q : {q // q ∈ S},
        Ideal.Quotient.factor hJq₀ (lift_q q (v q).1) =
        if q = q₀ then (v q₀).1 * Ideal.Quotient.mk q₀.1 (u q₀.1 q₀.2) else 0 := by
      intro q
      obtain ⟨a, _, ha⟩ := (v q).2
      rw [← ha]
      change Ideal.Quotient.mk q₀.1 (a * u q.1 q.2) = _
      split_ifs with heq
      · subst heq
        rw [map_mul]
        exact congrArg (· * _) ha
      · rw [Ideal.Quotient.eq_zero_iff_mem]
        exact Ideal.mul_mem_left _ _ (hu_mem q.1 q.2 q₀.1 q₀.2 (fun h => heq (Subtype.ext h.symm)))
    simp_rw [hterm] at hproj
    rw [Finset.sum_ite_eq' Finset.univ q₀] at hproj
    simp only [Finset.mem_univ, ite_true] at hproj
    haveI : q₀.1.IsPrime := (hS q₀.1 q₀.2).1
    have hu0 : Ideal.Quotient.mk q₀.1 (u q₀.1 q₀.2) ≠ 0 := by
      intro h
      exact hu_not q₀.1 q₀.2 (Ideal.Quotient.eq_zero_iff_mem.mp h)
    exact (mul_eq_zero.mp hproj).resolve_right hu0
  haveI : ∀ q : {q // q ∈ S}, Module.Free K
      ((degSubmodule K n (k - E)).map (Ideal.Quotient.mkₐ K q.1).toLinearMap) :=
    fun _ => Module.Free.of_divisionRing K _
  have hfin := LinearMap.finrank_le_finrank_of_injective hψ_inj
  rw [Module.finrank_pi_fintype] at hfin
  have hsum_eq : ∑ q : {q // q ∈ S}, hilbFun q.1 (k - E) = ∑ q ∈ S, hilbFun q (k - E) :=
    Finset.sum_attach S (fun q => hilbFun q (k - E))
  rw [← hsum_eq]
  exact hfin

lemma pow_le_mul_sum_pow (N r' : ℕ) :
    N ^ (r' + 1) ≤ (r' + 1) * ∑ m ∈ Finset.range N, (m + 1) ^ r' := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [Finset.sum_range_succ, mul_add]
    have hdiff : (N + 1) ^ (r' + 1) ≤ N ^ (r' + 1) + (r' + 1) * (N + 1) ^ r' := by
      have hgeom : (N + 1) ^ (r' + 1) - N ^ (r' + 1) ≤ (r' + 1) * (N + 1) ^ r' := by
        have htele : ∀ k, (N + 1) ^ k = N ^ k + ∑ j ∈ Finset.range k, (N + 1) ^ j * N ^ (k - 1 - j) := by
          intro k
          induction k with
          | zero => simp
          | succ k ihk =>
            rw [Finset.sum_range_succ, pow_succ, pow_succ, ihk]
            have h1 : ∀ j ∈ Finset.range k, (N + 1) ^ j * N ^ (k - j) =
                (N + 1) ^ j * N ^ (k - 1 - j) * N := by
              intro j hj
              simp only [Finset.mem_range] at hj
              have : k - j = (k - 1 - j) + 1 := by omega
              rw [this, pow_succ]; ring
            have hsum_eq : ∑ j ∈ Finset.range k, (N + 1) ^ j * N ^ (k - j) =
                (∑ j ∈ Finset.range k, (N + 1) ^ j * N ^ (k - 1 - j)) * N := by
              rw [Finset.sum_mul]
              exact Finset.sum_congr rfl h1
            simp only [Nat.add_sub_cancel, Nat.sub_self, pow_zero, mul_one]
            rw [hsum_eq]
            ring
        rw [htele (r' + 1), Nat.add_sub_cancel_left]
        calc ∑ j ∈ Finset.range (r' + 1), (N + 1) ^ j * N ^ (r' - j)
            ≤ ∑ j ∈ Finset.range (r' + 1), (N + 1) ^ j * (N + 1) ^ (r' - j) := by
              refine Finset.sum_le_sum fun j _ => Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (Nat.le_succ N) _)
          _ = ∑ _j ∈ Finset.range (r' + 1), (N + 1) ^ r' := by
              refine Finset.sum_congr rfl fun j hj => ?_
              simp only [Finset.mem_range] at hj
              rw [← pow_add, Nat.add_sub_of_le (Nat.lt_succ_iff.mp hj)]
          _ = (r' + 1) * (N + 1) ^ r' := by simp
      omega
    omega

/-- Pillar 2: Asymptotic Bezout inequality and base/endpoint evaluations of asympDeg. -/
lemma pillar2_bezout_properties {K : Type*} [Field K] {n : ℕ} :
    (asympDeg (K := K) (n := n) n (⊥ : Ideal (MvPolynomial (Fin n) K)) ≤ 1) ∧
    (∀ (p : Ideal (MvPolynomial (Fin n) K)) [p.IsPrime] (g : MvPolynomial (Fin n) K) (D r : ℕ),
      0 < r → g ∉ p → g.totalDegree ≤ D →
      ∀ (S : Finset (Ideal (MvPolynomial (Fin n) K))),
        (∀ q ∈ S, q.IsPrime ∧ p ⊔ Ideal.span {g} ≤ q) →
        (∀ q₁ ∈ S, ∀ q₂ ∈ S, q₁ ≤ q₂ → q₁ = q₂) →
        ∑ q ∈ S, asympDeg (r - 1) q ≤ (D : ENNReal) * asympDeg r p) ∧
    (∀ (p : Ideal (MvPolynomial (Fin n) K)) [p.IsPrime] (B : ℕ),
      quotTrdeg p = 0 → asympDeg 0 p ≤ (B : ENNReal) →
      ∀ (m : ℕ) (f : Fin m → MvPolynomial (Fin n) K),
        (∀ i, f i ∈ p) → OMA.S_mo_128388.HasPointOfDegreeAtMost f B) := by
  refine ⟨?_, ?_, ?_⟩
  · -- Part 2a: asympDeg n ⊥ ≤ 1
    -- For every d ≥ 1, n! * hilbFun ⊥ d ≤ n! * C(d+n, n) ≤ (d + n)^n
    have hbound : ∀ d : ℕ, n.factorial * hilbFun (K := K) (n := n) ⊥ d ≤ (d + n) ^ n := by
      intro d
      have h1 : hilbFun (K := K) (n := n) ⊥ d ≤ Nat.choose (d + n) n := hilbFun_le_choose ⊥ d
      have h2 : n.factorial * Nat.choose (d + n) n = Nat.descFactorial (d + n) n :=
        (Nat.descFactorial_eq_factorial_mul_choose (d + n) n).symm
      have h3 : Nat.descFactorial (d + n) n ≤ (d + n) ^ n := Nat.descFactorial_le_pow (d + n) n
      exact le_trans (Nat.mul_le_mul_left _ h1) (h2 ▸ h3)
    -- Show liminf ≤ 1 by showing liminf ≤ 1 + ε for every ε > 0
    refine ENNReal.le_of_forall_pos_le_add fun ε hε _ => ?_
    -- Elementary bound: for 0 ≤ x ≤ 1, (1 + x)^k ≤ 1 + (3^k) * x
    have hpow_ub : ∀ (k : ℕ) (x : ℝ), 0 ≤ x → x ≤ 1 → (1 + x) ^ k ≤ 1 + (3 ^ k : ℝ) * x := by
      intro k x hx0 hx1
      induction k with
      | zero => simp; linarith
      | succ k ih =>
        rw [pow_succ, pow_succ]
        have h3 : (1 : ℝ) ≤ (3 : ℝ) ^ k := one_le_pow₀ (by norm_num)
        have h1x : (0 : ℝ) ≤ 1 + x := by linarith
        have hmul1 : (1 + x) ^ k * (1 + x) ≤ (1 + (3 ^ k : ℝ) * x) * (1 + x) :=
          mul_le_mul_of_nonneg_right ih h1x
        have hmul2 : (3 ^ k : ℝ) * x * x ≤ (3 ^ k : ℝ) * x := by
          have hpos : (0 : ℝ) ≤ (3 ^ k : ℝ) * x := by positivity
          simpa [mul_one] using mul_le_mul_of_nonneg_left hx1 hpos
        nlinarith
    obtain ⟨N, hN⟩ := exists_nat_gt ((n : ℝ) * (3 ^ n : ℝ) / (ε : ℝ))
    have hev : ∀ᶠ d : ℕ in Filter.atTop,
        ((n.factorial : ENNReal) * (hilbFun (K := K) (n := n) ⊥ d : ENNReal)) / ((d : ENNReal) ^ n) ≤
        1 + (ε : ENNReal) := by
      filter_upwards [Filter.eventually_ge_atTop (max (max N n) 1)] with d hd
      have hd_pos : 0 < d := lt_of_lt_of_le Nat.zero_lt_one (le_trans (le_max_right _ 1) hd)
      have hd_ge_n : n ≤ d := le_trans (le_trans (le_max_right N n) (le_max_left _ 1)) hd
      have hd_ge_N : N ≤ d := le_trans (le_trans (le_max_left N n) (le_max_left _ 1)) hd
      have hd_ne : ((d : ENNReal) ^ n) ≠ 0 := pow_ne_zero n (Nat.cast_ne_zero.mpr (Nat.ne_of_gt hd_pos))
      have hd_top : ((d : ENNReal) ^ n) ≠ ⊤ := ENNReal.pow_ne_top (ENNReal.natCast_ne_top d)
      rw [ENNReal.div_le_iff_le_mul (Or.inl hd_ne) (Or.inl hd_top)]
      have hnat : ((n.factorial : ENNReal) * (hilbFun (K := K) (n := n) ⊥ d : ENNReal)) ≤
          (((d + n) ^ n : ℕ) : ENNReal) := by
        exact_mod_cast hbound d
      refine le_trans hnat ?_
      have hreal : (((d + n) ^ n : ℕ) : ℝ) ≤ (1 + (ε : ℝ)) * ((d ^ n : ℕ) : ℝ) := by
        have hd_pos' : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr hd_pos
        have hε_pos : (0 : ℝ) < (ε : ℝ) := NNReal.coe_pos.mpr hε
        have hx0 : (0 : ℝ) ≤ (n : ℝ) / (d : ℝ) := by positivity
        have hx1 : (n : ℝ) / (d : ℝ) ≤ 1 := (div_le_one hd_pos').mpr (Nat.cast_le.mpr hd_ge_n)
        have h1 := hpow_ub n ((n : ℝ) / (d : ℝ)) hx0 hx1
        have h2 : (3 ^ n : ℝ) * ((n : ℝ) / (d : ℝ)) ≤ (ε : ℝ) := by
          have hdN : (n : ℝ) * (3 ^ n : ℝ) / (ε : ℝ) < (d : ℝ) :=
            lt_of_lt_of_le hN (Nat.cast_le.mpr hd_ge_N)
          have hmul := (div_lt_iff₀ hε_pos).mp hdN
          rw [mul_div_assoc', div_le_iff₀ hd_pos']
          linarith
        have h3 : (1 + (n : ℝ) / (d : ℝ)) ^ n ≤ 1 + (ε : ℝ) := le_trans h1 (by linarith)
        have h4 : (1 + (n : ℝ) / (d : ℝ)) ^ n * (d : ℝ) ^ n = (((d + n) ^ n : ℕ) : ℝ) := by
          rw [← mul_pow]
          have : (1 + (n : ℝ) / (d : ℝ)) * (d : ℝ) = (d : ℝ) + (n : ℝ) := by field_simp
          rw [this]
          push_cast; rfl
        have hdpow : (0 : ℝ) ≤ (d : ℝ) ^ n := by positivity
        have h5 := mul_le_mul_of_nonneg_right h3 hdpow
        rw [h4] at h5
        simpa [Nat.cast_pow] using h5
      have hnn : (((d + n) ^ n : ℕ) : NNReal) ≤ (1 + ε) * ((d ^ n : ℕ) : NNReal) := by
        exact_mod_cast hreal
      calc (((d + n) ^ n : ℕ) : ENNReal)
          = ((((d + n) ^ n : ℕ) : NNReal) : ENNReal) := by simp
        _ ≤ (((1 + ε) * ((d ^ n : ℕ) : NNReal) : NNReal) : ENNReal) := ENNReal.coe_le_coe.mpr hnn
        _ = (1 + (ε : ENNReal)) * (d : ENNReal) ^ n := by push_cast; rfl
    exact Filter.liminf_le_of_le (by isBoundedDefault) (fun b hb => by
      obtain ⟨d, hd1, hd2⟩ := (hb.and hev).exists
      exact le_trans hd1 hd2)
  · -- Part 2b: Bezout step inequality
    intro p hp g D r hr hg hdeg S hS hinc
    obtain ⟨E, hE⟩ := sum_hilbFun_incomparable_le (p ⊔ Ideal.span {g}) S hS hinc
    -- Reduce to finite lower bounds c : S → ℝ≥0 with (c q : ENNReal) < asympDeg (r - 1) q
    have hsum_le : ∀ (c : Ideal (MvPolynomial (Fin n) K) → NNReal),
        (∀ q ∈ S, (c q : ENNReal) ≤ asympDeg (r - 1) q ∧
          (asympDeg (r - 1) q ≠ 0 → (c q : ENNReal) < asympDeg (r - 1) q)) →
        ∑ q ∈ S, (c q : ENNReal) ≤ (D : ENNReal) * asympDeg r p := by
      intro c hc
      have hM : ∀ q ∈ S, ∃ M : ℕ, ∀ m ≥ M,
          ((c q : ENNReal) * (m : ENNReal) ^ (r - 1)) ≤
            ((r - 1).factorial : ENNReal) * (hilbFun q m : ENNReal) := by
        intro q hq
        by_cases h0 : asympDeg (r - 1) q = 0
        · have hc0 : (c q : ENNReal) = 0 := le_antisymm (h0 ▸ (hc q hq).1) bot_le
          exact ⟨0, fun m _ => by simp [hc0]⟩
        · have hlt := (hc q hq).2 h0
          have hev := Filter.eventually_lt_of_lt_liminf hlt
          rw [Filter.eventually_atTop] at hev
          obtain ⟨M, hM⟩ := hev
          refine ⟨max M 1, fun m hm => ?_⟩
          have hm1 : 1 ≤ m := le_trans (le_max_right M 1) hm
          have hmM : M ≤ m := le_trans (le_max_left M 1) hm
          have hltm := le_of_lt (hM m hmM)
          have hne0 : ((m : ENNReal) ^ (r - 1)) ≠ 0 :=
            pow_ne_zero _ (Nat.cast_ne_zero.mpr (by omega))
          have hnetop : ((m : ENNReal) ^ (r - 1)) ≠ ⊤ :=
            ENNReal.pow_ne_top (ENNReal.natCast_ne_top m)
          exact (ENNReal.le_div_iff_mul_le (Or.inl hne0) (Or.inl hnetop)).mp hltm
      choose M hM using hM
      let M0 : ℕ := max 1 (S.attach.sup fun q => M q.1 q.2)
      -- Let C := ∑ q ∈ S, c q (in NNReal)
      let C : NNReal := ∑ q ∈ S, c q
      have hC_eq : ∑ q ∈ S, (c q : ENNReal) = (C : ENNReal) := by
        simp [C]
      rw [hC_eq]
      -- If C = 0, trivial
      by_cases hC0 : C = 0
      · simp [hC0]
      -- If D = 0, then g.totalDegree = 0 so g is a nonzero constant, contradicting g ∉ p and S nonempty
      -- Actually if D = 0 and C > 0, then S is nonempty and we still get a contradiction from telescoping!
      -- Show for every δ ∈ (0, C), (C - δ : ENNReal) ≤ D * asympDeg r p, or directly show (C : ENNReal) ≤ D * asympDeg r p
      -- For all d ≥ M0 + E + 1:
      --   (C : ENNReal) * ((d - E - M0)^r) ≤ r! * D * hilbFun p d (up to shift)
      -- Specifically: ∑ m ∈ Ico M0 (d + 1 - E), m^(r-1) = (∑ m ∈ range (d + 1 - E), m^(r-1)) - (∑ m ∈ range M0, m^(r-1))
      -- And r * ∑ m ∈ range (d + 1 - E), m^(r-1) ≥ (d - E - 1)^r
      let K0 : ℕ := ∑ m ∈ Finset.range M0, m ^ (r - 1)
      have hkey : ∀ d ≥ M0 + E + 1,
          (C : ENNReal) * (((d - E - 1) ^ r - r * K0 : ℕ) : ENNReal) ≤
            (D : ENNReal) * ((r.factorial : ENNReal) * (hilbFun p d : ENNReal)) := by
        intro d hd
        have hsum_q : ∀ q ∈ S,
            (c q : ENNReal) * ((∑ m ∈ Finset.Ico M0 (d + 1 - E), m ^ (r - 1) : ℕ) : ENNReal) ≤
            ((r - 1).factorial : ENNReal) *
              ((∑ m ∈ Finset.Ico M0 (d + 1 - E), hilbFun q m : ℕ) : ENNReal) := by
          intro q hq
          push_cast
          rw [Finset.mul_sum, Finset.mul_sum]
          refine Finset.sum_le_sum fun m hm => ?_
          simp only [Finset.mem_Ico] at hm
          have hmMq : M q hq ≤ m :=
            le_trans (le_trans (Finset.le_sup (f := fun x : {q // q ∈ S} => M x.1 x.2)
              (Finset.mem_attach S ⟨q, hq⟩)) (le_max_right 1 _)) hm.1
          exact hM q hq m hmMq
        have hsum_S : (C : ENNReal) * ((∑ m ∈ Finset.Ico M0 (d + 1 - E), m ^ (r - 1) : ℕ) : ENNReal) ≤
            ((r - 1).factorial : ENNReal) * ((D * hilbFun p d : ℕ) : ENNReal) := by
          calc (C : ENNReal) * ((∑ m ∈ Finset.Ico M0 (d + 1 - E), m ^ (r - 1) : ℕ) : ENNReal)
              = ∑ q ∈ S, (c q : ENNReal) * ((∑ m ∈ Finset.Ico M0 (d + 1 - E), m ^ (r - 1) : ℕ) : ENNReal) := by
                rw [← hC_eq, Finset.sum_mul]
            _ ≤ ∑ q ∈ S, ((r - 1).factorial : ENNReal) *
                  ((∑ m ∈ Finset.Ico M0 (d + 1 - E), hilbFun q m : ℕ) : ENNReal) :=
                Finset.sum_le_sum hsum_q
            _ = ((r - 1).factorial : ENNReal) *
                  ((∑ q ∈ S, ∑ m ∈ Finset.Ico M0 (d + 1 - E), hilbFun q m : ℕ) : ENNReal) := by
                rw [← Finset.mul_sum]; push_cast; rfl
            _ ≤ ((r - 1).factorial : ENNReal) * ((D * hilbFun p d : ℕ) : ENNReal) := by
                gcongr
                rw [Finset.sum_comm]
                calc ∑ m ∈ Finset.Ico M0 (d + 1 - E), ∑ q ∈ S, hilbFun q m
                    ≤ ∑ m ∈ Finset.Ico M0 (d + 1 - E), hilbFun (p ⊔ Ideal.span {g}) (m + E) := by
                      refine Finset.sum_le_sum fun m _ => ?_
                      have := hE (m + E) (Nat.le_add_left E m)
                      simpa [Nat.add_sub_cancel] using this
                  _ ≤ ∑ k ∈ Finset.range (d + 1), hilbFun (p ⊔ Ideal.span {g}) k := by
                      have himg : Finset.image (· + E) (Finset.Ico M0 (d + 1 - E)) ⊆ Finset.range (d + 1) := by
                        intro k hk
                        rw [Finset.mem_image] at hk
                        obtain ⟨m, hm, rfl⟩ := hk
                        simp only [Finset.mem_Ico] at hm
                        simp only [Finset.mem_range]
                        omega
                      calc ∑ m ∈ Finset.Ico M0 (d + 1 - E), hilbFun (p ⊔ Ideal.span {g}) (m + E)
                          = ∑ k ∈ Finset.image (· + E) (Finset.Ico M0 (d + 1 - E)),
                              hilbFun (p ⊔ Ideal.span {g}) k := by
                            rw [Finset.sum_image (fun a _ b _ h => Nat.add_right_cancel h)]
                        _ ≤ ∑ k ∈ Finset.range (d + 1), hilbFun (p ⊔ Ideal.span {g}) k :=
                            Finset.sum_le_sum_of_subset himg
                  _ ≤ D * hilbFun p d := sum_hilbFun_add_span_le p g D d hg hdeg
        -- Multiply hsum_S by r and relate r * ∑_{Ico} m^{r-1} ≥ (d - E - 1)^r - r * K0
        have hpow_nat : (d - E - 1) ^ r - r * K0 ≤
            r * ∑ m ∈ Finset.Ico M0 (d + 1 - E), m ^ (r - 1) := by
          have h1 := pow_le_mul_sum_pow (d - E - 1) (r - 1)
          rw [Nat.sub_add_cancel hr] at h1
          have h2 : ∑ m ∈ Finset.range (d - E - 1), (m + 1) ^ (r - 1) ≤
              ∑ m ∈ Finset.range (d + 1 - E), m ^ (r - 1) := by
            have himg : Finset.image (· + 1) (Finset.range (d - E - 1)) ⊆ Finset.range (d + 1 - E) := by
              intro x hx
              rw [Finset.mem_image] at hx
              obtain ⟨m, hm, rfl⟩ := hx
              simp only [Finset.mem_range] at hm ⊢
              omega
            calc ∑ m ∈ Finset.range (d - E - 1), (m + 1) ^ (r - 1)
                = ∑ x ∈ Finset.image (· + 1) (Finset.range (d - E - 1)), x ^ (r - 1) := by
                  rw [Finset.sum_image (fun a _ b _ h => Nat.add_right_cancel h)]
              _ ≤ ∑ m ∈ Finset.range (d + 1 - E), m ^ (r - 1) := Finset.sum_le_sum_of_subset himg
          have h3 : ∑ m ∈ Finset.range (d + 1 - E), m ^ (r - 1) =
              K0 + ∑ m ∈ Finset.Ico M0 (d + 1 - E), m ^ (r - 1) := by
            rw [Finset.sum_range_add_sum_Ico _ (by omega)]
          have h4 := le_trans h1 (Nat.mul_le_mul_left r h2)
          rw [h3, mul_add] at h4
          omega
        have hrfac : r * (r - 1).factorial = r.factorial := Nat.mul_factorial_pred (Nat.ne_of_gt hr)
        calc (C : ENNReal) * (((d - E - 1) ^ r - r * K0 : ℕ) : ENNReal)
            ≤ (C : ENNReal) * ((r * ∑ m ∈ Finset.Ico M0 (d + 1 - E), m ^ (r - 1) : ℕ) : ENNReal) := by
              gcongr
          _ = (r : ENNReal) * ((C : ENNReal) * ((∑ m ∈ Finset.Ico M0 (d + 1 - E), m ^ (r - 1) : ℕ) : ENNReal)) := by
              push_cast; ring
          _ ≤ (r : ENNReal) * (((r - 1).factorial : ENNReal) * ((D * hilbFun p d : ℕ) : ENNReal)) := by
              gcongr
          _ = (D : ENNReal) * ((r.factorial : ENNReal) * (hilbFun p d : ENNReal)) := by
              rw [← hrfac]; push_cast; ring
      -- Pass to liminf as d → ∞: for every α < C, (α : ENNReal) ≤ D * asympDeg r p
      refine le_of_forall_lt_imp_le_of_dense fun a ha => ?_
      -- a < (C : ENNReal), so a = (a' : ENNReal) for some a' : NNReal with a' < C
      have ha_top : a ≠ ⊤ := ne_top_of_lt ha
      lift a to NNReal using ha_top
      have ha_lt : (a : ℝ) < (C : ℝ) := by exact_mod_cast ENNReal.coe_lt_coe.mp ha
      -- Elementary Bernoulli lower bound: for 0 ≤ x ≤ 1, 1 - r * x ≤ (1 - x)^r
      have hbern : ∀ (k : ℕ) (x : ℝ), 0 ≤ x → x ≤ 1 → 1 - (k : ℝ) * x ≤ (1 - x) ^ k := by
        intro k x hx0 hx1
        induction k with
        | zero => simp
        | succ k ih =>
          rw [pow_succ, Nat.cast_succ]
          have hk0 : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
          have hx1' : (0 : ℝ) ≤ 1 - x := by linarith
          nlinarith [mul_nonneg hk0 (sq_nonneg x), mul_le_mul_of_nonneg_right ih hx1']
      have hC_pos : (0 : ℝ) < (C : ℝ) := NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr hC0)
      have hgap : (0 : ℝ) < (C : ℝ) - (a : ℝ) := sub_pos.mpr ha_lt
      obtain ⟨N, hN⟩ := exists_nat_gt ((C : ℝ) * ((r : ℝ) * ((E + 1 : ℕ) : ℝ) + ((r * K0 : ℕ) : ℝ)) / ((C : ℝ) - (a : ℝ)))
      have hev : ∀ᶠ d : ℕ in Filter.atTop,
          (a : ENNReal) ≤ (D : ENNReal) * (((r.factorial : ENNReal) * (hilbFun p d : ENNReal)) / ((d : ENNReal) ^ r)) := by
        filter_upwards [Filter.eventually_ge_atTop (max (max N (M0 + E + 1)) (E + 1 + r * K0 + 1))] with d hd
        have hge : M0 + E + 1 ≤ d := le_trans (le_trans (le_max_right N _) (le_max_left _ _)) hd
        have hge2 : E + 1 + r * K0 + 1 ≤ d := le_trans (le_max_right _ _) hd
        have hgeN : N ≤ d := le_trans (le_trans (le_max_left N _) (le_max_left _ _)) hd
        have hd_pos : 0 < d := by omega
        have hd_ne : ((d : ENNReal) ^ r) ≠ 0 := pow_ne_zero _ (Nat.cast_ne_zero.mpr (Nat.ne_of_gt hd_pos))
        have hd_top : ((d : ENNReal) ^ r) ≠ ⊤ := ENNReal.pow_ne_top (ENNReal.natCast_ne_top d)
        rw [← mul_div_assoc, ENNReal.le_div_iff_mul_le (Or.inl hd_ne) (Or.inl hd_top)]
        refine le_trans ?_ (hkey d hge)
        have hreal : (a : ℝ) * ((d : ℝ) ^ r) ≤ (C : ℝ) * (((d - E - 1) ^ r - r * K0 : ℕ) : ℝ) := by
          have hd_pos' : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr hd_pos
          have hle_sub : r * K0 ≤ (d - E - 1) ^ r := by
            have hbase : r * K0 ≤ d - E - 1 := by omega
            exact le_trans hbase (Nat.le_self_pow (Nat.ne_of_gt hr) _)
          have hE1 : E + 1 ≤ d := by omega
          have hx0 : (0 : ℝ) ≤ ((E + 1 : ℕ) : ℝ) / (d : ℝ) := by positivity
          have hx1 : ((E + 1 : ℕ) : ℝ) / (d : ℝ) ≤ 1 := (div_le_one hd_pos').mpr (Nat.cast_le.mpr hE1)
          have hb := hbern r (((E + 1 : ℕ) : ℝ) / (d : ℝ)) hx0 hx1
          have hpow_eq : (1 - ((E + 1 : ℕ) : ℝ) / (d : ℝ)) ^ r * (d : ℝ) ^ r = (((d - E - 1) ^ r : ℕ) : ℝ) := by
            rw [← mul_pow]
            have h1 : (1 - ((E + 1 : ℕ) : ℝ) / (d : ℝ)) * (d : ℝ) = ((d - E - 1 : ℕ) : ℝ) := by
              have : d - E - 1 = d - (E + 1) := by omega
              rw [this, Nat.cast_sub hE1]
              field_simp
            rw [h1, Nat.cast_pow]
          have hdpow_pos : (0 : ℝ) < (d : ℝ) ^ r := pow_pos hd_pos' r
          have hrK_le : ((r * K0 : ℕ) : ℝ) / (d : ℝ) ^ r ≤ ((r * K0 : ℕ) : ℝ) / (d : ℝ) := by
            have hd1 : (d : ℝ) ≤ (d : ℝ) ^ r := by
              have hnat : d ≤ d ^ r := Nat.le_self_pow (Nat.ne_of_gt hr) d
              exact_mod_cast hnat
            exact div_le_div_of_nonneg_left (by positivity) hd_pos' hd1
          have hsmall : (C : ℝ) * ((r : ℝ) * (((E + 1 : ℕ) : ℝ) / (d : ℝ)) + ((r * K0 : ℕ) : ℝ) / (d : ℝ)) ≤
              (C : ℝ) - (a : ℝ) := by
            have hdN : (C : ℝ) * ((r : ℝ) * ((E + 1 : ℕ) : ℝ) + ((r * K0 : ℕ) : ℝ)) / ((C : ℝ) - (a : ℝ)) < (d : ℝ) :=
              lt_of_lt_of_le hN (Nat.cast_le.mpr hgeN)
            have h1 := (div_lt_iff₀ hgap).mp hdN
            have h2 : (C : ℝ) * ((r : ℝ) * (((E + 1 : ℕ) : ℝ) / (d : ℝ)) + ((r * K0 : ℕ) : ℝ) / (d : ℝ)) =
                (C : ℝ) * ((r : ℝ) * ((E + 1 : ℕ) : ℝ) + ((r * K0 : ℕ) : ℝ)) / (d : ℝ) := by
              field_simp
            rw [h2, div_le_iff₀ hd_pos']
            linarith
          have hfrac : (a : ℝ) ≤ (C : ℝ) * ((((d - E - 1) ^ r - r * K0 : ℕ) : ℝ) / (d : ℝ) ^ r) := by
            rw [Nat.cast_sub hle_sub, sub_div]
            have hdiv : (((d - E - 1) ^ r : ℕ) : ℝ) / (d : ℝ) ^ r = (1 - ((E + 1 : ℕ) : ℝ) / (d : ℝ)) ^ r := by
              rw [← hpow_eq, mul_div_cancel_right₀ _ (ne_of_gt hdpow_pos)]
            rw [hdiv]
            nlinarith
          rw [mul_div_assoc'] at hfrac
          exact (le_div_iff₀ hdpow_pos).mp hfrac
        have hnn : a * ((d ^ r : ℕ) : NNReal) ≤ C * (((d - E - 1) ^ r - r * K0 : ℕ) : NNReal) := by
          exact_mod_cast hreal
        calc (a : ENNReal) * (d : ENNReal) ^ r
            = ((a * ((d ^ r : ℕ) : NNReal) : NNReal) : ENNReal) := by push_cast; rfl
          _ ≤ ((C * (((d - E - 1) ^ r - r * K0 : ℕ) : NNReal) : NNReal) : ENNReal) := ENNReal.coe_le_coe.mpr hnn
          _ = (C : ENNReal) * (((d - E - 1) ^ r - r * K0 : ℕ) : ENNReal) := by push_cast; rfl
      have hlim : (a : ENNReal) ≤
          Filter.liminf (fun d : ℕ => (D : ENNReal) * (((r.factorial : ENNReal) * (hilbFun p d : ENNReal)) / ((d : ENNReal) ^ r))) Filter.atTop :=
        Filter.le_liminf_of_le (by isBoundedDefault) hev
      rw [ENNReal.liminf_const_mul_of_ne_top (ENNReal.natCast_ne_top D)] at hlim
      exact hlim
    -- Now lift from all c < asympDeg to asympDeg itself!
    -- For each q ∈ S, asympDeg (r - 1) q = ⨆ (c : NNReal) (_ : (c : ENNReal) < asympDeg (r - 1) q), (c : ENNReal)
    -- Actually prove by Finset induction or using ENNReal.le_of_forall_lt on finite sums:
    -- Wait: if any q ∈ S has asympDeg (r - 1) q = 0, just drop it; for positive terms, every b < ∑ x_q can be split as ∑ c_q with c_q < x_q!
    have hsplit_sum : ∀ (T : Finset (Ideal (MvPolynomial (Fin n) K))) (f : Ideal (MvPolynomial (Fin n) K) → ENNReal)
        (M : ENNReal),
        (∀ c : Ideal (MvPolynomial (Fin n) K) → NNReal,
          (∀ q ∈ T, (c q : ENNReal) ≤ f q ∧ (f q ≠ 0 → (c q : ENNReal) < f q)) →
          ∑ q ∈ T, (c q : ENNReal) ≤ M) →
        ∑ q ∈ T, f q ≤ M := by
      intro T f M hbound
      induction T using Finset.induction generalizing M with
      | empty => simp
      | @insert a T ha ih =>
        rw [Finset.sum_insert ha]
        -- Fix c on T, vary c on a
        have hstep1 : ∀ cT : Ideal (MvPolynomial (Fin n) K) → NNReal,
            (∀ q ∈ T, (cT q : ENNReal) ≤ f q ∧ (f q ≠ 0 → (cT q : ENNReal) < f q)) →
            f a + ∑ q ∈ T, (cT q : ENNReal) ≤ M := by
          intro cT hcT
          by_cases hfa : f a = 0
          · rw [hfa, zero_add]
            let c' := Function.update cT a 0
            have hc' : ∀ q ∈ insert a T, (c' q : ENNReal) ≤ f q ∧ (f q ≠ 0 → (c' q : ENNReal) < f q) := by
              intro q hq
              by_cases hqa : q = a
              · subst hqa; simp [c', hfa]
              · simp only [c', Function.update_of_ne hqa]
                exact hcT q ((Finset.mem_insert.mp hq).resolve_left hqa)
            have h := hbound c' hc'
            rw [Finset.sum_insert ha] at h
            have hsumT : ∑ q ∈ T, (c' q : ENNReal) = ∑ q ∈ T, (cT q : ENNReal) := by
              refine Finset.sum_congr rfl fun q hq => ?_
              have hne : q ≠ a := fun h => ha (h ▸ hq)
              simp [c', Function.update_of_ne hne]
            simpa [c', hsumT] using h
          · -- f a > 0: take supremum over ca : NNReal with (ca : ENNReal) < f a
            have hsup : ∀ x : ENNReal, x < f a → x + ∑ q ∈ T, (cT q : ENNReal) ≤ M := by
              intro x hx
              have hx_top : x ≠ ⊤ := ne_top_of_lt hx
              lift x to NNReal using hx_top
              let c' := Function.update cT a x
              have hc' : ∀ q ∈ insert a T, (c' q : ENNReal) ≤ f q ∧ (f q ≠ 0 → (c' q : ENNReal) < f q) := by
                intro q hq
                by_cases hqa : q = a
                · subst hqa; simp [c', le_of_lt hx, hx]
                · simp only [c', Function.update_of_ne hqa]
                  exact hcT q ((Finset.mem_insert.mp hq).resolve_left hqa)
              have h := hbound c' hc'
              rw [Finset.sum_insert ha] at h
              have hsumT : ∑ q ∈ T, (c' q : ENNReal) = ∑ q ∈ T, (cT q : ENNReal) := by
                refine Finset.sum_congr rfl fun q hq => ?_
                have hne : q ≠ a := fun h => ha (h ▸ hq)
                simp [c', Function.update_of_ne hne]
              simpa [c', hsumT] using h
            haveI : Nonempty {x : ENNReal // x < f a} := ⟨⟨0, pos_iff_ne_zero.mpr hfa⟩⟩
            have hbi' : f a = ⨆ x : {x : ENNReal // x < f a}, x.1 := by
              apply le_antisymm
              · refine le_of_forall_lt fun y hy => ?_
                obtain ⟨z, hz1, hz2⟩ := exists_between hy
                exact lt_of_lt_of_le hz1 (le_iSup (fun x : {x : ENNReal // x < f a} => x.1) ⟨z, hz2⟩)
              · exact iSup_le fun x => le_of_lt x.2
            rw [hbi', ENNReal.iSup_add]
            exact iSup_le fun x => hsup x.1 x.2
        by_cases hfa_top : f a = ⊤
        · have h0 := hstep1 (fun _ => 0) (fun q hq => ⟨bot_le, fun hne => pos_iff_ne_zero.mpr hne⟩)
          rw [hfa_top, top_add] at h0
          have hM_top : M = ⊤ := top_unique h0
          rw [hM_top]; exact le_top
        · have hih := ih (M - f a) (fun cT hcT => ENNReal.le_sub_of_add_le_left hfa_top (hstep1 cT hcT))
          have hle : f a ≤ M := by
            have h0 := hstep1 (fun _ => 0) (fun q hq => ⟨bot_le, fun hne => pos_iff_ne_zero.mpr hne⟩)
            simpa using h0
          calc f a + ∑ q ∈ T, f q
              ≤ f a + (M - f a) := by gcongr
            _ = M := add_tsub_cancel_of_le hle
    exact hsplit_sum S (fun q => asympDeg (r - 1) q) ((D : ENNReal) * asympDeg r p) hsum_le
  · -- Part 2c: quotTrdeg p = 0 and asympDeg 0 p ≤ B gives a point of degree ≤ B
    classical
    intro p hp B hr0 hasymp m f hfmem
    let R := MvPolynomial (Fin n) K
    let A := R ⧸ p
    haveI : IsDomain A := Ideal.Quotient.isDomain p
    let gens : Set A := Set.range (fun i : Fin n => Ideal.Quotient.mk p (X i))
    have hadj : Algebra.adjoin K gens = ⊤ := by
      rw [eq_top_iff]
      intro a _
      obtain ⟨q, rfl⟩ := Ideal.Quotient.mk_surjective a
      clear ‹_›
      induction q using MvPolynomial.induction_on with
      | C c =>
        change algebraMap K A c ∈ Algebra.adjoin K gens
        exact Subalgebra.algebraMap_mem _ c
      | add p₁ p₂ hp₁ hp₂ =>
        rw [map_add]
        exact Subalgebra.add_mem _ hp₁ hp₂
      | mul_X q i hq =>
        rw [map_mul]
        exact Subalgebra.mul_mem _ hq (Algebra.subset_adjoin ⟨i, rfl⟩)
    have htrdeg_lt : Algebra.trdeg K A < Cardinal.aleph0 := by
      have hfin : gens.Finite := Set.finite_range _
      haveI : Algebra.IsAlgebraic (Algebra.adjoin K gens) A := by
        refine ⟨fun a => ?_⟩
        have ha : a ∈ Algebra.adjoin K gens := by rw [hadj]; trivial
        exact isAlgebraic_algebraMap (⟨a, ha⟩ : Algebra.adjoin K gens)
      obtain ⟨s, hs_sub, hs_tb⟩ :=
        exists_isTranscendenceBasis_subset (R := K) (A := A) gens
      have hcard := hs_tb.lift_cardinalMk_eq_trdeg
      simp only [Cardinal.lift_id] at hcard
      haveI : Finite s := (hfin.subset hs_sub).to_subtype
      have hlt : Cardinal.mk s < Cardinal.aleph0 := Cardinal.lt_aleph0_of_finite s
      rw [← hcard]
      exact hlt
    have htrdeg0 : Algebra.trdeg K A = 0 := by
      have h1 : ((Algebra.trdeg K A).toNat : Cardinal) = Algebra.trdeg K A :=
        Cardinal.cast_toNat_eq_iff_lt_aleph0.mpr htrdeg_lt
      have h2 : (Algebra.trdeg K A).toNat = 0 := hr0
      rw [← h1, h2, Nat.cast_zero]
    haveI : Algebra.IsAlgebraic K A := by
      refine ⟨fun a => ?_⟩
      by_contra htr
      haveI : Algebra.Transcendental K A := ⟨⟨a, htr⟩⟩
      have hpos : 0 < Algebra.trdeg K A := trdeg_pos K A
      rw [htrdeg0] at hpos
      exact lt_irrefl _ hpos
    haveI : Algebra.IsIntegral K A := Algebra.IsAlgebraic.isIntegral
    haveI : Algebra.FiniteType K A := by
      refine ⟨⟨(Finset.univ.image (fun i : Fin n => Ideal.Quotient.mk p (X i))), ?_⟩⟩
      rw [Finset.coe_image, Finset.coe_univ, Set.image_univ]
      exact hadj
    haveI : FiniteDimensional K A := Algebra.IsIntegral.finite (R := K) (A := A)
    have hfieldA : IsField A :=
      (Algebra.IsIntegral.isField_iff_isField (R := K) (S := A) (algebraMap K A).injective).mp
        (Field.toIsField K)
    letI : Field A := hfieldA.toField
    let eA : AlgebraicClosure A ≃ₐ[K] AlgebraicClosure K :=
      IsAlgClosure.equivOfAlgebraic (K := K) (J := A) (L := AlgebraicClosure A) (M := AlgebraicClosure K)
    let φ : A →ₐ[K] AlgebraicClosure K := eA.toAlgHom.comp (IsScalarTower.toAlgHom K A (AlgebraicClosure A))
    let L : IntermediateField K (AlgebraicClosure K) := φ.fieldRange
    let eL : A ≃ₗ[K] ↥L :=
      { toFun := fun a => ⟨φ a, ⟨a, rfl⟩⟩
        invFun := fun b => b.2.choose
        left_inv := fun a => φ.injective (⟨φ a, ⟨a, rfl⟩⟩ : ↥L).2.choose_spec
        right_inv := fun b => Subtype.ext b.2.choose_spec
        map_add' := fun a b => Subtype.ext (map_add φ a b)
        map_smul' := fun c a => Subtype.ext (map_smul φ c a) }
    have hLfin : FiniteDimensional K ↥L := LinearEquiv.finiteDimensional eL
    let bA := Module.finBasis K A
    have hpre : ∀ j : Fin (Module.finrank K A), ∃ q : R, Ideal.Quotient.mk p q = bA j :=
      fun j => Ideal.Quotient.mk_surjective (bA j)
    choose qA hqA using hpre
    let D0 : ℕ := Finset.univ.sup fun j => (qA j).totalDegree
    have hhilb_eq : ∀ d ≥ D0, hilbFun p d = Module.finrank K A := by
      intro d hd
      have htop : (degSubmodule K n d).map (Ideal.Quotient.mkₐ K p).toLinearMap = ⊤ := by
        rw [eq_top_iff]
        intro a _
        rw [← bA.sum_repr a]
        refine Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _ ?_
        refine ⟨qA j, ?_, hqA j⟩
        exact le_trans (Finset.le_sup (f := fun i => (qA i).totalDegree) (Finset.mem_univ j)) hd
      rw [hilbFun, htop, finrank_top]
    have hasymp_eq : asympDeg 0 p = (Module.finrank K A : ENNReal) := by
      unfold asympDeg
      have hev : ∀ᶠ d : ℕ in Filter.atTop,
          (((Nat.factorial 0 : ENNReal) * (hilbFun p d : ENNReal)) / ((d : ENNReal) ^ 0)) =
          (Module.finrank K A : ENNReal) := by
        filter_upwards [Filter.eventually_ge_atTop D0] with d hd
        simp [hhilb_eq d hd]
      rw [Filter.liminf_congr hev, Filter.liminf_const]
    have hrankL : Module.finrank K ↥L ≤ B := by
      rw [← eL.finrank_eq]
      rw [hasymp_eq] at hasymp
      exact_mod_cast hasymp
    let x : Fin n → ↥L := fun j => ⟨φ (Ideal.Quotient.mk p (X j)), ⟨Ideal.Quotient.mk p (X j), rfl⟩⟩
    refine ⟨L, hLfin, hrankL, x, fun i => ?_⟩
    apply Subtype.ext
    have hval : ((MvPolynomial.eval₂ (algebraMap K ↥L) x (f i) : ↥L) : AlgebraicClosure K) =
        φ (Ideal.Quotient.mk p (f i)) := by
      have h1 : L.val.toRingHom.comp (algebraMap K ↥L) = φ.toRingHom.comp (algebraMap K A) := by
        ext c
        change algebraMap K (AlgebraicClosure K) c = φ (algebraMap K A c)
        rw [φ.commutes]
      have h2 : MvPolynomial.eval₂ (algebraMap K A) (fun j => Ideal.Quotient.mk p (X j)) (f i) =
          Ideal.Quotient.mk p (f i) := by
        induction f i using MvPolynomial.induction_on with
        | C c => simp; rfl
        | add p₁ p₂ hp₁ hp₂ => simp [hp₁, hp₂]
        | mul_X q j hq => simp [hq]
      calc ((MvPolynomial.eval₂ (algebraMap K ↥L) x (f i) : ↥L) : AlgebraicClosure K)
          = MvPolynomial.eval₂ (L.val.toRingHom.comp (algebraMap K ↥L))
              (fun j => φ (Ideal.Quotient.mk p (X j))) (f i) :=
            MvPolynomial.hom_eval₂ (f i) (algebraMap K ↥L) L.val.toRingHom x
        _ = MvPolynomial.eval₂ (φ.toRingHom.comp (algebraMap K A))
              (fun j => φ (Ideal.Quotient.mk p (X j))) (f i) := by rw [h1]
        _ = φ (MvPolynomial.eval₂ (algebraMap K A) (fun j => Ideal.Quotient.mk p (X j)) (f i)) :=
            (MvPolynomial.hom_eval₂ (f i) (algebraMap K A) φ.toRingHom _).symm
        _ = φ (Ideal.Quotient.mk p (f i)) := by rw [h2]
    rw [hval, Ideal.Quotient.eq_zero_iff_mem.mpr (hfmem i), map_zero]
    rfl

set_option maxHeartbeats 1200000 in
private lemma trdeg_principal_quotient {K : Type*} [Field K] {s : ℕ}
    (J : Ideal (MvPolynomial (Fin s) K)) [J.IsPrime] (hJ : J.height = 1) :
    (Algebra.trdeg K (MvPolynomial (Fin s) K ⧸ J)).toNat + 1 = s := by
  classical
  haveI := UniqueFactorizationMonoid.isPrincipal_of_height_eq_one hJ
  let f := Submodule.IsPrincipal.generator J
  have hf : Ideal.span {f} = J := Submodule.IsPrincipal.span_singleton_generator J
  have hf0 : f ≠ 0 := by
    intro he
    apply Ideal.ne_bot_of_height_eq_one hJ
    simpa [he] using hf.symm
  obtain ⟨i, hi⟩ : f.vars.Nonempty := by
    by_contra! hn
    have he := vars_eq_empty_iff_eq_C.mp hn
    have hc : f.coeff 0 ≠ 0 := by
      intro hz
      apply hf0
      rw [he, hz, map_zero]
    exact (inferInstance : J.IsPrime).ne_top (hf ▸ Ideal.span_singleton_eq_top.mpr
      (by rw [he]; exact IsUnit.map (MvPolynomial.C : K →+* MvPolynomial (Fin s) K) hc.isUnit))
  let A := MvPolynomial (Fin s) K ⧸ J
  let z : Fin s → A := fun j => Ideal.Quotient.mk J (X j)
  have hz : aeval z = Ideal.Quotient.mkₐ K J := by
    ext j
    rw [MvPolynomial.aeval_X]
    rfl
  let B := MvPolynomial {j : Fin s // j ≠ i} K
  let g : B →ₐ[K] A := (Ideal.Quotient.mkₐ K J).comp (rename Subtype.val)
  have hgi : Function.Injective g := by
    rw [injective_iff_map_eq_zero]
    intro a ha
    by_contra hne
    have ha' : rename (Subtype.val : {j : Fin s // j ≠ i} → Fin s) a ≠ 0 :=
      (map_ne_zero_iff _ (rename_injective _ Subtype.val_injective)).mpr hne
    have hmem : rename Subtype.val a ∈ J := Ideal.Quotient.eq_zero_iff_mem.mp ha
    rw [← hf, Ideal.mem_span_singleton] at hmem
    obtain ⟨d, hd⟩ := hmem
    have hd0 : d ≠ 0 := by
      intro h
      exact ha' (by simpa only [h, mul_zero] using hd)
    have hv : i ∉ (rename Subtype.val a).vars := by
      intro h
      obtain ⟨j, _, hj⟩ := Finset.mem_image.mp (vars_rename Subtype.val a h)
      exact j.2 hj
    have hdeg := not_ne_iff.mp (mt mem_vars_iff_degreeOf_ne_zero.mpr hv)
    rw [hd, degreeOf_mul_eq hf0 hd0] at hdeg
    have := mem_vars_iff_degreeOf_ne_zero.mp hi
    omega
  let w : {j : Fin s // j ≠ i} → A := fun j => z j
  have hw : AlgebraicIndependent K w := by
    change Function.Injective (aeval w)
    have hgw : aeval w = g := by
      ext j
      rw [aeval_X]
      change z j = _
      simp only [g, AlgHom.comp_apply, rename_X]
      rfl
    rwa [hgw]
  let C := Algebra.adjoin K (Set.range w)
  let e : MvPolynomial (Fin s) K ≃ₐ[K] Polynomial B :=
    (renameEquiv K (Equiv.optionSubtypeNe i).symm).trans (optionEquivLeft K _)
  have hxalg : IsAlgebraic C (z i) := by
    let ψ : Polynomial B →ₐ[K] A :=
      ((Polynomial.aeval (z i)).restrictScalars K).comp (Polynomial.mapAlgHom hw.aevalEquiv.toAlgHom)
    have he : ψ.comp e.toAlgHom = aeval z := by
      apply MvPolynomial.algHom_ext
      intro j
      by_cases hij : j = i
      · subst j
        simp only [ψ, e, AlgHom.comp_apply, AlgEquiv.coe_toAlgHom, AlgEquiv.trans_apply,
          renameEquiv_apply, rename_X, Equiv.optionSubtypeNe_symm_apply, dif_pos rfl,
          AlgHom.restrictScalars_apply, Polynomial.coe_mapAlgHom, aeval_X]
        rw [dite_true, optionEquivLeft_X_none K, Polynomial.map_X, Polynomial.aeval_X]
      · simp only [ψ, e, AlgHom.comp_apply, AlgEquiv.coe_toAlgHom, AlgEquiv.trans_apply,
          renameEquiv_apply, rename_X, Equiv.optionSubtypeNe_symm_apply, dif_neg hij,
          AlgHom.restrictScalars_apply, Polynomial.coe_mapAlgHom, aeval_X]
        rw [optionEquivLeft_X_some K, Polynomial.map_C, Polynomial.aeval_C]
        change algebraMap C A (hw.aevalEquiv (X ⟨j, hij⟩)) = _
        rw [hw.algebraMap_aevalEquiv, aeval_X]
    refine ⟨(e f).map hw.aevalEquiv.toRingHom,
      (Polynomial.map_ne_zero_iff hw.aevalEquiv.injective).mpr (e.injective.ne hf0), ?_⟩
    have h := DFunLike.congr_fun he f
    change (Polynomial.aeval (z i)) ((e f).map hw.aevalEquiv.toRingHom) = aeval z f at h
    rw [h, hz]
    exact Ideal.Quotient.eq_zero_iff_mem.mpr (hf ▸ Ideal.subset_span rfl)
  haveI : Algebra.IsAlgebraic C A := by
    let D := (Subalgebra.algebraicClosure C A).restrictScalars K
    have htop : Algebra.adjoin K (Set.range z) = ⊤ := by
      rw [Algebra.adjoin_range_eq_range_aeval, hz, AlgHom.range_eq_top]
      exact Ideal.Quotient.mkₐ_surjective K J
    have hle : Algebra.adjoin K (Set.range z) ≤ D := by
      apply Algebra.adjoin_le_iff.mpr
      rintro _ ⟨j, rfl⟩
      change IsAlgebraic C (z j)
      by_cases hj : j = i
      · subst j
        exact hxalg
      · exact isAlgebraic_algebraMap (⟨z j, Algebra.subset_adjoin
          ⟨(⟨j, hj⟩ : {j : Fin s // j ≠ i}), rfl⟩⟩ : C)
    exact ⟨fun a => hle (htop ▸ (show a ∈ (⊤ : Subalgebra K A) from trivial))⟩
  haveI : FaithfulSMul K C := (faithfulSMul_iff_algebraMap_injective K C).mpr
    (fun a b h => (algebraMap K A).injective (congrArg Subtype.val h))
  have heq := trdeg_add_eq (A := A) K C
  rw [trdeg_eq_zero (R := C) (A := A), add_zero] at heq
  rw [← heq, ← hw.aevalEquiv.trdeg_eq, MvPolynomial.trdeg_of_isDomain]
  have hcard : Fintype.card {j : Fin s // j ≠ i} = s - 1 := by
    simpa using (Fintype.card_subtype_compl (fun j : Fin s => j = i))
  rw [Cardinal.toNat_lift]
  change Nat.card {j : Fin s // j ≠ i} + 1 = s
  rw [Nat.card_eq_fintype_card, hcard]
  have := i.isLt
  omega

private lemma trdeg_prime_quotient {K : Type*} [Field K] {n : ℕ}
    (p : Ideal (MvPolynomial (Fin n) K)) [p.IsPrime] (g : MvPolynomial (Fin n) K)
    (hg : g ∉ p) (q : Ideal (MvPolynomial (Fin n) K))
    (hq : q ∈ (p ⊔ Ideal.span {g}).minimalPrimes) :
    (Algebra.trdeg K (MvPolynomial (Fin n) K ⧸ q)).toNat + 1 =
      (Algebra.trdeg K (MvPolynomial (Fin n) K ⧸ p)).toNat := by
  classical
  have hqp : p ≤ q := le_sup_left.trans hq.1.2
  haveI : q.IsPrime := hq.1.1
  let A := MvPolynomial (Fin n) K ⧸ p
  let Q := q.map (Ideal.Quotient.mk p)
  haveI : Q.IsPrime := Ideal.isPrime_map_quotientMk_of_isPrime hqp
  have hQpos : Q ≠ ⊥ := by
    intro h
    have hmem : Ideal.Quotient.mk p g ∈ Q :=
      Ideal.mem_map_of_mem _ (hq.1.2 (Ideal.mem_sup_right (Ideal.subset_span rfl)))
    exact hg (Ideal.Quotient.eq_zero_iff_mem.mp (Ideal.mem_bot.mp (h ▸ hmem)))
  obtain ⟨s, _, φ, hφ, hI⟩ := exists_integral_inj_algHom_of_quotient p
    (Ideal.IsPrime.ne_top (inferInstance : p.IsPrime))
  let B := MvPolynomial (Fin s) K
  letI : Algebra B A := φ.toRingHom.toAlgebra
  haveI : IsScalarTower K B A := IsScalarTower.of_algebraMap_eq' φ.comp_algebraMap.symm
  haveI : FaithfulSMul B A := (faithfulSMul_iff_algebraMap_injective B A).mpr hφ
  haveI : Algebra.IsIntegral B A := ⟨hI⟩
  let J := Q.comap (algebraMap B A)
  haveI : J.IsPrime := Ideal.comap_isPrime _ _
  haveI : Q.LiesOver J := ⟨rfl⟩
  have hJ : J.height = 1 := by
    have hQle : Q.height ≤ 1 := Ideal.map_height_le_one_of_mem_minimalPrimes hq
    have hle : J.height ≤ Q.height := by
      rw [Ideal.height_eq_height_add_of_liesOver_of_hasGoingDown J Q]
      exact le_self_add
    have hne : J.height ≠ 0 := by
      intro he
      exact hQpos (Ideal.eq_bot_of_comap_eq_bot (Ideal.height_eq_zero_iff_eq_bot.mp he))
    exact le_antisymm (hle.trans hQle) (Order.one_le_iff_ne_zero.mpr hne)
  have hA := trdeg_add_eq (A := A) K B
  rw [trdeg_eq_zero (R := B) (A := A), add_zero] at hA
  have hAs : (Algebra.trdeg K A).toNat = s := by
    rw [← hA, MvPolynomial.trdeg_of_isDomain]
    simp
  have hintQ : Algebra.IsIntegral (B ⧸ Q.comap (algebraMap B A)) (A ⧸ Q) :=
    Algebra.IsIntegral.quotient (R := B) (A := A) (I := Q)
  haveI : Algebra.IsAlgebraic (B ⧸ J) (A ⧸ Q) :=
    @Algebra.IsIntegral.isAlgebraic _ _ _ _ _ _ hintQ
  have hAQ := trdeg_add_eq (A := A ⧸ Q) K (B ⧸ J)
  rw [trdeg_eq_zero (R := B ⧸ J) (A := A ⧸ Q), add_zero] at hAQ
  let e : (A ⧸ Q) ≃ₐ[K] MvPolynomial (Fin n) K ⧸ q := DoubleQuot.quotQuotEquivQuotOfLEₐ K hqp
  change (Algebra.trdeg K (MvPolynomial (Fin n) K ⧸ q)).toNat + 1 = (Algebra.trdeg K A).toNat
  have he : Algebra.trdeg K (A ⧸ Q) = Algebra.trdeg K (MvPolynomial (Fin n) K ⧸ q) :=
    AlgEquiv.trdeg_eq e
  rw [← he, ← hAQ, hAs]
  exact trdeg_principal_quotient J hJ

/-- Pillar 3: Transcendence degree drops by 1 at minimal primes over p + (g) (g ∉ p),
    and quotTrdeg ⊥ = n. -/
lemma pillar3_trdeg_properties {K : Type*} [Field K] {n : ℕ} :
    (quotTrdeg (⊥ : Ideal (MvPolynomial (Fin n) K)) = n) ∧
    (∀ (p : Ideal (MvPolynomial (Fin n) K)) [p.IsPrime] (g : MvPolynomial (Fin n) K),
      g ∉ p →
      ∀ q ∈ (p ⊔ Ideal.span {g}).minimalPrimes,
        quotTrdeg q + 1 = quotTrdeg p) := by
  refine ⟨?_, ?_⟩
  · unfold quotTrdeg
    rw [(AlgEquiv.quotientBot K (MvPolynomial (Fin n) K)).trdeg_eq,
      MvPolynomial.trdeg_of_isDomain]
    simp
  · intro p hp g hg q hq
    exact trdeg_prime_quotient p g hg q hq

private lemma exists_outside_submodules {K M ι : Type*} [Field K] [AddCommGroup M]
    [Module K M] [FiniteDimensional K M] [Fintype ι]
    (S : ι → Submodule K M) (hS : ∀ j, S j ≠ ⊤)
    (hc : Infinite K ∨ ∃ (_ : Fintype K), Fintype.card ι ≤ Fintype.card K) :
    ∃ z, ∀ j, z ∉ S j := by
  classical
  rcases hc with hInf | ⟨hFin, hc⟩
  · exact Submodule.exists_forall_notMem_of_forall_ne_top S hS
  by_cases he : IsEmpty ι
  · exact ⟨0, fun j => isEmptyElim j⟩
  have hn : Nonempty ι := not_isEmpty_iff.mp he
  let e := Classical.choice hn
  letI : Fintype M := Fintype.ofEquiv (Fin (Module.finrank K M) → K)
    (Module.finBasis K M).equivFun.symm.toEquiv
  let q := Fintype.card K
  let r := Module.finrank K M
  have hq : 1 < q := Fintype.one_lt_card
  have hdim : ∀ j, Module.finrank K (S j) < r := fun j => Submodule.finrank_lt (hS j)
  let N := q ^ (r - 1)
  have hN : 0 < N := by dsimp [N]; positivity
  have hM : Fintype.card M = q * N := by
    rw [Module.card_eq_pow_finrank (K := K)]
    have hr : r - 1 + 1 = r := by have := hdim e; omega
    change q ^ r = q * q ^ (r - 1)
    rw [← pow_succ', hr]
  -- All the subspaces share zero. Count their nonzero elements first.
  let T : ι → Finset M := fun j => (Finset.univ.filter fun x => x ∈ S j).erase 0
  have hT : ∀ j, (T j).card ≤ N - 1 := by
    intro j
    letI : Fintype (S j) := Fintype.ofFinite _
    have h0 : (0 : M) ∈ (Finset.univ.filter fun x => x ∈ S j) := by simp
    have hcard : (Finset.univ.filter fun x => x ∈ S j).card = Fintype.card (S j) := by
      exact (Fintype.card_of_subtype (Finset.univ.filter fun x => x ∈ S j)
        (fun x => Finset.mem_filter.trans (by simp))).symm
    change ((Finset.univ.filter fun x => x ∈ S j).erase 0).card ≤ _
    rw [Finset.card_erase_of_mem h0, hcard, Module.card_eq_pow_finrank (K := K)]
    exact Nat.sub_le_sub_right (Nat.pow_le_pow_right (by omega) (by have := hdim j; omega)) _
  let U := Finset.univ.biUnion T
  have hU : U.card ≤ q * (N - 1) := calc
    U.card ≤ ∑ j ∈ Finset.univ, (T j).card := Finset.card_biUnion_le
    _ ≤ ∑ _ : ι, (N - 1) := Finset.sum_le_sum fun j _ => hT j
    _ ≤ q * (N - 1) := by simpa using Nat.mul_le_mul_right (N - 1) hc
  have hsmall : (insert 0 U).card < Fintype.card M := by
    have h1 : (insert 0 U).card ≤ U.card + 1 := Finset.card_insert_le _ _
    rw [hM]
    have hh : q * (N - 1) + q = q * N := by
      have heq : (N - 1).succ = N := by omega
      rw [← Nat.mul_succ, heq]
    omega
  obtain ⟨z, _, hz⟩ := Finset.exists_mem_notMem_of_card_lt_card
    (by simpa using hsmall : (insert 0 U).card < (Finset.univ : Finset M).card)
  refine ⟨z, fun j h => hz ?_⟩
  by_cases h0 : z = 0
  · simp [h0]
  · exact Finset.mem_insert_of_mem (Finset.mem_biUnion.mpr
      ⟨j, Finset.mem_univ _, Finset.mem_erase.mpr ⟨h0, Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩⟩⟩)

private lemma exists_valuation_at {F L : Type*} [Field F] [Field L] [Algebra F L]
    {x : L} (hx : Transcendental F x) (b : F) :
    ∃ V : ValuationSubring L, Set.range (algebraMap F L) ⊆ V ∧
      x - algebraMap F L b ∈ V.nonunits := by
  let f : Polynomial F →+* L := (Polynomial.aeval x).toRingHom
  have hf : Function.Injective f := transcendental_iff_injective.mp hx
  let R := f.range
  let e : Polynomial F ≃+* R := RingEquiv.ofBijective f.rangeRestrict
    ⟨fun _ _ h => hf (congrArg Subtype.val h), f.rangeRestrict_surjective⟩
  let ev : R →+* F := (Polynomial.evalRingHom b).comp e.symm.toRingHom
  obtain ⟨V, hV, hmax⟩ := Ideal.image_subset_nonunits_valuationSubring
    (RingHom.ker ev) (RingHom.ker_ne_top ev)
  refine ⟨V, ?_, ?_⟩
  · rintro _ ⟨c, rfl⟩
    apply hV
    exact ⟨Polynomial.C c, Polynomial.aeval_C x c⟩
  · have ht : e (Polynomial.X - Polynomial.C b) ∈ RingHom.ker ev := by
      simp [ev, Polynomial.eval_sub]
    have h := hmax ⟨e (Polynomial.X - Polynomial.C b), ht, rfl⟩
    change (Polynomial.aeval x) (Polynomial.X - Polynomial.C b) ∈ V.nonunits at h
    simpa only [map_sub, Polynomial.aeval_X, Polynomial.aeval_C] using h

private lemma polynomial_family_independent {F L : Type*} [Field F] [Field L]
    [Algebra F L] {x y : L} {B : ℕ} (Z : Finset F) (hZ : B < Z.card)
    (hval : ∀ b ∈ Z, ∃ V : ValuationSubring L,
      Set.range (algebraMap F L) ⊆ V ∧ x - algebraMap F L b ∈ V.nonunits ∧ y ∉ V)
    (P : Fin (B + 1) → Polynomial F)
    (hP : ∑ j : Fin (B + 1), x ^ (j : ℕ) * (Polynomial.aeval y) (P j) = 0) :
    ∀ j, P j = 0 := by
  classical
  by_contra! hn
  obtain ⟨j₀, hj₀⟩ := hn
  have hy : y ≠ 0 := by
    obtain ⟨b, hb⟩ := Finset.card_pos.mp (by omega : 0 < Z.card)
    obtain ⟨V, _, _, hy⟩ := hval b hb
    exact fun h => hy (h.symm ▸ V.zero_mem)
  let N := Finset.univ.sup fun j => (P j).natDegree
  have hdeg : ∀ j, (P j).natDegree ≤ N := fun j => Finset.le_sup
    (f := fun j => (P j).natDegree) (Finset.mem_univ j)
  let G : Polynomial F := ∑ j : Fin (B + 1), Polynomial.monomial (j : ℕ) ((P j).coeff N)
  have hGdeg : G.natDegree ≤ B := by
    apply Polynomial.natDegree_le_iff_coeff_eq_zero.mpr
    intro i hi
    simp only [G, Polynomial.finsetSum_coeff, Polynomial.coeff_monomial]
    exact Finset.sum_eq_zero fun j _ => if_neg (by omega)
  have hG0 : G ≠ 0 := by
    obtain ⟨j, hjmem, hj⟩ := Finset.exists_mem_eq_sup Finset.univ
      (Finset.univ_nonempty : (Finset.univ : Finset (Fin (B + 1))).Nonempty)
      (fun j => (P j).natDegree)
    have hjN : (P j).natDegree = N := hj.symm
    have hex : ∃ k : Fin (B + 1), (P k).natDegree = N ∧ P k ≠ 0 := by
      by_cases hj0 : P j = 0
      · have hN : N = 0 := by simpa [hj0] using hjN.symm
        exact ⟨j₀, by have := hdeg j₀; omega, hj₀⟩
      · exact ⟨j, hjN, hj0⟩
    obtain ⟨k, hk, hkne⟩ := hex
    have hcoeff : G.coeff (k : ℕ) = (P k).coeff N := by
      simp only [G, Polynomial.finsetSum_coeff, Polynomial.coeff_monomial]
      refine Finset.sum_eq_single k ?_ (fun h => (h (Finset.mem_univ k)).elim) |>.trans ?_
      · intro l _ hl
        exact if_neg (fun h => hl (Fin.ext h))
      · simp
    intro h
    rw [h, Polynomial.coeff_zero, ← hk, ← Polynomial.leadingCoeff] at hcoeff
    exact hkne (Polynomial.leadingCoeff_eq_zero.mp hcoeff.symm)
  have hroot : ∀ b ∈ Z, G.IsRoot b := by
    intro b hb
    obtain ⟨V, hF, hx, hyV⟩ := hval b hb
    let φ : F →+* V := (algebraMap F L).codRestrict V.toSubring (fun a => hF ⟨a, rfl⟩)
    have hxV : x ∈ V := by
      have h := V.toSubring.add_mem (V.nonunits_subset hx) (hF ⟨b, rfl⟩)
      change x ∈ V.toSubring
      simpa only [sub_add_cancel] using h
    let xv : V := ⟨x, hxV⟩
    have hyinv : y⁻¹ ∈ V.nonunits := V.inv_mem_nonunits_iff.mpr (Or.inr hyV)
    let yv : V := ⟨y⁻¹, V.nonunits_subset hyinv⟩
    let res := IsLocalRing.residue V
    have hresy : res yv = 0 := (IsLocalRing.residue_eq_zero_iff _).mpr
      (ValuationSubring.coe_mem_nonunits_iff.mp hyinv)
    have hresx : res xv = res (φ b) := by
      rw [← sub_eq_zero, ← map_sub]
      exact (IsLocalRing.residue_eq_zero_iff _).mpr (ValuationSubring.coe_mem_nonunits_iff.mp hx)
    -- Multiplying the original relation by the inverse of the highest power of y
    -- lets us reduce the leading coefficients in the residue field.
    have hvan : ∑ j : Fin (B + 1), xv ^ (j : ℕ) * ((P j).reflect N).eval₂ φ yv = 0 := by
      apply V.toSubring.subtype_injective
      simp only [map_sum, map_mul, map_pow, map_zero]
      have : ∀ Q : Polynomial F, V.toSubring.subtype (Q.eval₂ φ yv) =
          Q.eval₂ (algebraMap F L) y⁻¹ := fun Q =>
        Polynomial.hom_eval₂ Q φ V.toSubring.subtype yv
      simp_rw [this]
      apply (mul_eq_zero.mp ?_).resolve_right (pow_ne_zero N hy)
      letI := invertibleOfNonzero hy
      rw [Finset.sum_mul]
      simp_rw [mul_assoc, ← invOf_eq_inv y,
        Polynomial.eval₂_reflect_mul_pow (algebraMap F L) y N _ (hdeg _)]
      exact hP
    have hres := congrArg res hvan
    simp only [map_sum, map_mul, map_pow, map_zero, Polynomial.hom_eval₂,
      hresy, Polynomial.eval₂_at_zero, Polynomial.coeff_reflect, Polynomial.revAt_zero, hresx]
      at hres
    change G.eval b = 0
    apply (res.comp φ).injective
    simp only [map_zero, G, Polynomial.eval_finsetSum, Polynomial.eval_monomial, map_sum,
      map_mul, map_pow, RingHom.comp_apply]
    simpa only [mul_comm, RingHom.comp_apply] using hres
  have hcard := Finset.card_le_card (show Z ⊆ G.roots.toFinset from fun b hb =>
    Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hG0).mpr (hroot b hb)))
  have hroots := Polynomial.card_roots' G
  have hsize := Multiset.toFinset_card_le G.roots
  omega

open scoped IntermediateField.algebraAdjoinAdjoin

private lemma independent_coordinates {K : Type*} [Field K] {n : ℕ}
    (p : Ideal (MvPolynomial (Fin n) K)) [p.IsPrime] :
    ∃ i : Fin (quotTrdeg p) → Fin n, AlgebraicIndependent K
      (fun j => Ideal.Quotient.mk p (X (i j))) := by
  classical
  let A := MvPolynomial (Fin n) K ⧸ p
  let a : Fin n → A := fun j => Ideal.Quotient.mk p (X j)
  have ha : aeval a = Ideal.Quotient.mkₐ K p := by
    ext j
    rw [aeval_X]
    rfl
  let S := Set.range a
  have hS : Algebra.adjoin K S = ⊤ := by
    change Algebra.adjoin K (Set.range a) = ⊤
    rw [Algebra.adjoin_range_eq_range_aeval, ha, AlgHom.range_eq_top]
    exact Ideal.Quotient.mkₐ_surjective K p
  haveI : Algebra.IsAlgebraic (Algebra.adjoin K S) A :=
    ⟨fun z => isAlgebraic_algebraMap (⟨z, hS ▸ trivial⟩ : Algebra.adjoin K S)⟩
  obtain ⟨T, hTS, hT⟩ := exists_isTranscendenceBasis_subset (R := K) (A := A) S
  letI : Finite T := ((Set.finite_range a).subset hTS).to_subtype
  letI : Fintype T := Fintype.ofFinite T
  have hc : Fintype.card T = quotTrdeg p := by
    have h := congrArg Cardinal.toNat hT.cardinalMk_eq_trdeg
    change Nat.card T = quotTrdeg p at h
    simpa only [Nat.card_eq_fintype_card] using h
  let e : Fin (quotTrdeg p) ≃ T := (Fintype.equivFinOfCardEq hc).symm
  have he : ∀ j, ∃ i, a i = (e j).1 := fun j => hTS (e j).2
  choose i hi using he
  refine ⟨i, ?_⟩
  change AlgebraicIndependent K (fun j => a (i j))
  simp_rw [hi]
  exact hT.1.comp e e.injective

private lemma valuation_avoids_coordinate {K : Type*} [Field K] {n : ℕ}
    (p : Ideal (MvPolynomial (Fin n) K)) [p.IsPrime]
    (i : Fin n) (b : K) (htop : p ⊔ Ideal.span {X i - C b} = ⊤)
    (V : ValuationSubring (FractionRing (MvPolynomial (Fin n) K ⧸ p)))
    (hK : Set.range (algebraMap K (FractionRing (MvPolynomial (Fin n) K ⧸ p))) ⊆ V)
    (hb : algebraMap (MvPolynomial (Fin n) K ⧸ p) _ (Ideal.Quotient.mk p (X i - C b)) ∈ V.nonunits) :
    ∃ j : Fin n, algebraMap (MvPolynomial (Fin n) K ⧸ p) _ (Ideal.Quotient.mk p (X j)) ∉ V := by
  classical
  by_contra! hAll
  let A := MvPolynomial (Fin n) K ⧸ p
  let L := FractionRing A
  let φ := (algebraMap A L).comp (Ideal.Quotient.mk p)
  have hφ : ∀ f, φ f ∈ V := by
    intro f
    induction f using MvPolynomial.induction_on with
    | C a =>
      exact hK ⟨a, (IsScalarTower.algebraMap_apply K A L a).symm⟩
    | add f g hf hg =>
      rw [map_add]
      exact V.toSubring.add_mem hf hg
    | mul_X f j hf =>
      rw [map_mul]
      exact V.toSubring.mul_mem hf (hAll j)
  have hunit : IsUnit (Ideal.Quotient.mk p (X i - C b)) := by
    have h := congrArg (Ideal.map (Ideal.Quotient.mk p)) htop
    rw [Ideal.map_top, Ideal.map_sup, (Ideal.map_eq_bot_iff_le_ker (Ideal.Quotient.mk p)).mpr (le_of_eq Ideal.mk_ker.symm),
      bot_sup_eq, Ideal.map_span, Set.image_singleton] at h
    exact Ideal.span_singleton_eq_top.mp h
  obtain ⟨u, hu⟩ := isUnit_iff_exists_inv.mp hunit
  obtain ⟨f, rfl⟩ := Ideal.Quotient.mk_surjective u
  have hprod : φ (X i - C b) * φ f = 1 := by
    simpa only [φ, RingHom.comp_apply, map_mul, map_one] using congrArg (algebraMap A L) hu
  have hn : φ (X i - C b) ≠ 0 := by
    intro h
    simpa only [h, zero_mul, zero_ne_one] using hprod
  have hinv : (φ (X i - C b))⁻¹ = φ f :=
    inv_eq_of_mul_eq_one_right hprod
  exact ((V.mem_nonunits_iff_or.mp hb).resolve_left hn) (hinv.symm ▸ hφ f)

set_option maxHeartbeats 1000000 in
private lemma independent_linear_replacement {K : Type*} [Field K] {n r B : ℕ}
    (p : Ideal (MvPolynomial (Fin n) K)) [p.IsPrime]
    (i : Fin (r + 1) → Fin n)
    (hi : AlgebraicIndependent K (fun j => Ideal.Quotient.mk p (X (i j))))
    (hTop : ∀ b : K, p ⊔ Ideal.span {X (i 0) - C b} = ⊤)
    (hc : Infinite K ∨ ∃ (_ : Fintype K), B < Fintype.card K) :
    ∃ y : MvPolynomial (Fin n) K, y.totalDegree ≤ 1 ∧
      ∀ P : Fin (B + 1) → MvPolynomial (Fin (r + 1)) K,
        (∑ j : Fin (B + 1), (Ideal.Quotient.mk p (X (i 0))) ^ (j : ℕ) *
          aeval (Fin.cons (Ideal.Quotient.mk p y)
            (fun j => Ideal.Quotient.mk p (X (i j.succ)))) (P j)) = 0 → ∀ j, P j = 0 := by
  classical
  let A := MvPolynomial (Fin n) K ⧸ p
  let L := FractionRing A
  let q : MvPolynomial (Fin n) K →ₐ[K] L :=
    (IsScalarTower.toAlgHom K A L).comp (Ideal.Quotient.mkₐ K p)
  let a : Fin (r + 1) → L := fun j => q (X (i j))
  have ha : AlgebraicIndependent K a :=
    hi.map' (f := IsScalarTower.toAlgHom K A L) (IsFractionRing.injective A L)
  let x := a 0
  let z : Fin r → L := fun j => a j.succ
  let F := IntermediateField.adjoin K (Set.range z)
  have hz : AlgebraicIndependent K z := ha.comp Fin.succ (Fin.succ_injective r)
  have hset : a '' {0}ᶜ = Set.range z := by
    ext u
    constructor
    · rintro ⟨j, hj, rfl⟩
      exact Fin.cases (fun h => (h rfl).elim) (fun k _ => ⟨k, rfl⟩) j hj
    · rintro ⟨j, rfl⟩
      exact ⟨j.succ, Fin.succ_ne_zero j, rfl⟩
  have ht := ((AlgebraicIndependent.iff_transcendental_adjoin_image (i := 0)).mp ha).2
  rw [hset] at ht
  have hx : Transcendental F x := ht.extendScalars F
  have hcard : ((B + 1 : ℕ) : Cardinal) ≤ Cardinal.mk K := by
    rcases hc with h | ⟨_, h⟩
    · exact (Cardinal.natCast_lt_aleph0 (n := B + 1)).le.trans (Cardinal.aleph0_le_mk K)
    · simpa only [Cardinal.mk_fintype, Nat.cast_le] using Nat.succ_le_of_lt h
  obtain ⟨Z, hZ⟩ := Cardinal.exists_finset_eq_card hcard
  have hV : ∀ b : Z, ∃ V : ValuationSubring L,
      Set.range (algebraMap F L) ⊆ V ∧ x - algebraMap K L b.1 ∈ V.nonunits := by
    intro b
    obtain ⟨V, hF, hV⟩ := exists_valuation_at hx (algebraMap K F b.1)
    exact ⟨V, hF, by rwa [← IsScalarTower.algebraMap_apply] at hV⟩
  choose V hF hV using hV
  have hK : ∀ b : Z, Set.range (algebraMap K L) ⊆ V b := by
    rintro b _ ⟨k, rfl⟩
    exact hF b ⟨algebraMap K F k, (IsScalarTower.algebraMap_apply K F L k).symm⟩
  let Vmod (b : Z) : Submodule K L :=
    { carrier := V b
      zero_mem' := (V b).zero_mem
      add_mem' := (V b).toSubring.add_mem
      smul_mem' := fun c l hl => by
        rw [Algebra.smul_def]
        exact (V b).toSubring.mul_mem (hK b ⟨c, rfl⟩) hl }
  let ℓ : (Fin n → K) →ₗ[K] L := Fintype.linearCombination K (fun j => q (X j))
  let U (b : Z) := (Vmod b).comap ℓ
  have hU : ∀ b, U b ≠ ⊤ := by
    intro b h
    have hb : algebraMap A L (Ideal.Quotient.mk p (X (i 0) - C b.1)) ∈ (V b).nonunits := by
      change q (X (i 0) - C b.1) ∈ (V b).nonunits
      rw [map_sub, ← MvPolynomial.algebraMap_eq, AlgHom.commutes]
      exact hV b
    obtain ⟨j, hj⟩ := valuation_avoids_coordinate p (i 0) b.1 (hTop b.1) (V b) (hK b) hb
    have huv : Pi.single j (1 : K) ∈ U b := h.symm ▸ Submodule.mem_top
    change ℓ (Pi.single j (1 : K)) ∈ Vmod b at huv
    change q (X j) ∉ V b at hj
    have hsingle : ℓ (Pi.single j (1 : K)) = q (X j) := by
      simp [ℓ, Fintype.linearCombination_apply]
    rw [hsingle] at huv
    exact hj huv
  have hcZ : Infinite K ∨ ∃ (_ : Fintype K), Fintype.card Z ≤ Fintype.card K := by
    rcases hc with h | ⟨h, hc⟩
    · exact Or.inl h
    · exact Or.inr ⟨h, by simpa only [Fintype.card_coe, ← hZ] using Nat.succ_le_of_lt hc⟩
  obtain ⟨c, hcov⟩ := exists_outside_submodules U hU hcZ
  let yP := ∑ j : Fin n, c j • (X j : MvPolynomial (Fin n) K)
  have hdeg : yP.totalDegree ≤ 1 :=
    totalDegree_finsetSum_le fun j _ => (totalDegree_smul_le _ _).trans_eq (totalDegree_X j)
  refine ⟨yP, hdeg, fun P hP => ?_⟩
  have hy : q yP = ℓ c := by
    simp [yP, ℓ, Fintype.linearCombination_apply]
  let ψ : MvPolynomial (Fin r) K →ₐ[K] F :=
    (Subalgebra.inclusion (IntermediateField.algebra_adjoin_le_adjoin K (Set.range z))).comp
      hz.aevalEquiv.toAlgHom
  have hψ : Function.Injective ψ :=
    (Subalgebra.inclusion_injective (IntermediateField.algebra_adjoin_le_adjoin K (Set.range z))).comp
      hz.aevalEquiv.injective
  let W := Z.image (algebraMap K F)
  have hW : B < W.card := by
    rw [Finset.card_image_of_injective _ (algebraMap K F).injective, ← hZ]
    omega
  let Q (j : Fin (B + 1)) := Polynomial.map ψ.toRingHom (finSuccEquiv K r (P j))
  have hqP : ∀ j, (Polynomial.aeval (q yP)) (Q j) =
      aeval (Fin.cons (q yP) z) (P j) := by
    intro j
    let θ : MvPolynomial (Fin (r + 1)) K →ₐ[K] L :=
      (Polynomial.aeval (q yP)).restrictScalars K |>.comp
        ((Polynomial.mapAlgHom ψ).comp (finSuccEquiv K r).toAlgHom)
    have he : θ = aeval (Fin.cons (q yP) z) := by
      apply MvPolynomial.algHom_ext
      rw [Fin.forall_iff_succ]
      constructor
      · simp [θ, finSuccEquiv_X_zero]
      · intro j
        simp only [θ, AlgHom.comp_apply, AlgHom.restrictScalars_apply, AlgEquiv.coe_toAlgHom,
          finSuccEquiv_X_succ, Polynomial.coe_mapAlgHom, Polynomial.map_C, Polynomial.aeval_C,
          aeval_X, Fin.cons_succ]
        change (algebraMap (Algebra.adjoin K (Set.range z)) L) (hz.aevalEquiv (X j)) = z j
        rw [hz.algebraMap_aevalEquiv, aeval_X]
    exact DFunLike.congr_fun he (P j)
  have hsum : ∑ j : Fin (B + 1), x ^ (j : ℕ) * (Polynomial.aeval (q yP)) (Q j) = 0 := by
    have h := congrArg (algebraMap A L) hP
    simp only [map_sum, map_mul, map_pow, map_zero] at h
    convert h using 1
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [hqP]
    congr 1
    have he : (IsScalarTower.toAlgHom K A L).comp
        (aeval (Fin.cons (Ideal.Quotient.mk p yP) fun k => Ideal.Quotient.mk p (X (i k.succ)))) =
        aeval (Fin.cons (q yP) z) := by
      apply MvPolynomial.algHom_ext
      rw [Fin.forall_iff_succ]
      simp [z, a, q]
      exact ⟨rfl, fun _ => rfl⟩
    exact (DFunLike.congr_fun he (P j)).symm
  have hind := polynomial_family_independent W hW (x := x) (y := q yP)
    (fun b hb => by
      obtain ⟨b', hb', rfl⟩ := Finset.mem_image.mp hb
      let t : Z := ⟨b', hb'⟩
      refine ⟨V t, hF t, ?_, ?_⟩
      · rw [← IsScalarTower.algebraMap_apply]
        exact hV t
      · rw [hy]
        exact hcov t) Q hsum
  intro j
  apply (finSuccEquiv K r).injective
  rw [map_zero]
  apply Polynomial.map_injective ψ.toRingHom hψ
  rw [Polynomial.map_zero]
  exact hind j

private lemma monomFinset_degree {n d : ℕ} {s : Fin n →₀ ℕ} (hs : s ∈ monomFinset n d) :
    s.sum (fun _ e => e) ≤ d := by
  induction n generalizing d with
  | zero => simp [Finsupp.sum_fintype]
  | succ n ih =>
    simp only [monomFinset, Finset.mem_biUnion, Finset.mem_range, Finset.mem_image] at hs
    obtain ⟨k, hk, t, ht, rfl⟩ := hs
    have h := ih ht
    rw [Finsupp.sum_fintype _ _ (fun _ => rfl)] at h ⊢
    rw [Fin.sum_univ_succ]
    change k + (∑ j : Fin n, t j) ≤ d
    omega

private lemma monomFinset_card_eq (n d : ℕ) : (monomFinset n d).card = Nat.choose (d + n) n := by
  induction n generalizing d with
  | zero => simp [monomFinset]
  | succ n ih =>
    let φ (k : ℕ) (s : Fin n →₀ ℕ) : Fin (n + 1) →₀ ℕ :=
      Finsupp.equivFunOnFinite.symm (Fin.cons k (fun j => s j))
    have he : ∀ k, Function.Injective (φ k) := by
      intro k x y h
      ext j
      exact congrArg (fun s : Fin (n + 1) →₀ ℕ => s j.succ) h
    change ((Finset.range (d + 1)).biUnion
      (fun k => (monomFinset n (d - k)).image (φ k))).card = _
    rw [Finset.card_biUnion]
    · simp_rw [Finset.card_image_of_injective _ (he _), ih]
      calc
        _ = ∑ j ∈ Finset.range (d + 1), Nat.choose (j + n) n := by
          rw [← Finset.sum_range_reflect (fun j => Nat.choose (j + n) n) (d + 1)]
          refine Finset.sum_congr rfl fun k hk => ?_
          simp only [Finset.mem_range] at hk
          rw [Nat.add_sub_cancel]
        _ = _ := by simpa only [Nat.add_assoc] using Nat.sum_range_add_choose d n
    · intro i _ j _ hij
      refine Finset.disjoint_left.mpr fun a ha hb => hij ?_
      obtain ⟨x, _, rfl⟩ := Finset.mem_image.mp ha
      obtain ⟨y, _, h⟩ := Finset.mem_image.mp hb
      exact (congrArg (fun t : Fin (n + 1) →₀ ℕ => t 0) h).symm

private lemma hilbFun_lower_from_polynomial_family {K : Type*} [Field K] {n r B : ℕ}
    (p : Ideal (MvPolynomial (Fin n) K)) (x : MvPolynomial (Fin n) K)
    (z : Fin r → MvPolynomial (Fin n) K)
    (hx : x.totalDegree ≤ 1) (hz : ∀ j, (z j).totalDegree ≤ 1)
    (hsep : ∀ P : Fin (B + 1) → MvPolynomial (Fin r) K,
      (∑ j : Fin (B + 1), (Ideal.Quotient.mk p x) ^ (j : ℕ) *
        aeval (fun i => Ideal.Quotient.mk p (z i)) (P j)) = 0 → ∀ j, P j = 0) :
    ∀ d ≥ B, (B + 1) * Nat.choose (d - B + r) r ≤ hilbFun p d := by
  classical
  intro d hd
  let M := (degSubmodule K n d).map (Ideal.Quotient.mkₐ K p).toLinearMap
  haveI : FiniteDimensional K M := finiteDimensional_hilbSubmodule p d
  let T := monomFinset r (d - B)
  let R := MvPolynomial (Fin n) K
  let e : Fin (B + 1) × T → R := fun (j, s) => x ^ (j : ℕ) * aeval z (monomial s.1 1)
  have he : ∀ k, (e k).totalDegree ≤ d := by
    rintro ⟨j, s⟩
    have h1 : (x ^ (j : ℕ)).totalDegree ≤ j := by
      exact (totalDegree_pow _ _).trans (by simpa using Nat.mul_le_mul_left (j : ℕ) hx)
    have h2 : (aeval z (monomial s.1 1)).totalDegree ≤ d - B := by
      have hsd := monomFinset_degree s.2
      simp only [aeval_monomial, map_one, one_mul, Finsupp.prod]
      refine (totalDegree_finsetProd _ _).trans ?_
      refine le_trans (Finset.sum_le_sum fun i _ => (totalDegree_pow _ _).trans ?_) hsd
      simpa using Nat.mul_le_mul_left (s.1 i) (hz i)
    exact (totalDegree_mul _ _).trans (by omega)
  let v : Fin (B + 1) × T → M := fun k =>
    ⟨Ideal.Quotient.mk p (e k), ⟨e k, he k, rfl⟩⟩
  have hv : LinearIndependent K v := by
    rw [Fintype.linearIndependent_iff]
    intro c hc k
    have hvan := congrArg Subtype.val hc
    simp only [AddSubmonoidClass.coe_finset_sum, SetLike.val_smul, ZeroMemClass.coe_zero] at hvan
    let P : Fin (B + 1) → MvPolynomial (Fin r) K := fun j =>
      ∑ s : T, monomial s.1 (c (j, s))
    have hvP : (∑ j : Fin (B + 1), (Ideal.Quotient.mk p x) ^ (j : ℕ) *
        aeval (fun i => Ideal.Quotient.mk p (z i)) (P j)) = 0 := by
      rw [Fintype.sum_prod_type] at hvan
      have hcomp : (Ideal.Quotient.mkₐ K p).comp (aeval z) =
          aeval (fun i => Ideal.Quotient.mk p (z i)) := by
        ext i
        simp only [AlgHom.comp_apply, aeval_X]
        rfl
      convert hvan using 1
      refine Finset.sum_congr rfl fun j _ => ?_
      simp only [P, map_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun s _ => ?_
      change _ = c (j, s) • (Ideal.Quotient.mkₐ K p) (e (j, s))
      change _ = c (j, s) • (Ideal.Quotient.mkₐ K p) (x ^ (j : ℕ) * aeval z (monomial s.1 1))
      rw [map_mul, map_pow, ← hcomp, AlgHom.comp_apply]
      have hm : monomial s.1 (c (j, s)) = c (j, s) • monomial s.1 (1 : K) := by
        rw [MvPolynomial.smul_monomial, smul_eq_mul, mul_one]
      rw [hm, map_smul, map_smul, mul_smul_comm, Ideal.Quotient.mkₐ_eq_mk]
      simp only [MvPolynomial.aeval_monomial, map_one, one_mul, Algebra.smul_def]
    have hh := congrArg (coeff k.2.1) (hsep P hvP k.1)
    change coeff k.2.1 (∑ s : T, monomial s.1 (c (k.1, s))) = coeff k.2.1 0 at hh
    rw [coeff_sum, coeff_zero] at hh
    rw [Finset.sum_eq_single k.2] at hh
    · simpa only [coeff_monomial, if_true] using hh
    · intro s _ hs
      rw [coeff_monomial, if_neg]
      exact fun h => hs (Subtype.ext h)
    · exact fun h => (h (Finset.mem_univ _)).elim
  have hdim := hv.fintype_card_le_finrank
  simpa only [Fintype.card_prod, Fintype.card_fin, Fintype.card_coe, T, monomFinset_card_eq, M, hilbFun]
    using hdim

private lemma asympDeg_lower_of_hilbFun {K : Type*} [Field K] {n r B : ℕ}
    (p : Ideal (MvPolynomial (Fin n) K))
    (h : ∀ d ≥ B, (B + 1) * Nat.choose (d - B + r) r ≤ hilbFun p d) :
    ((B + 1 : ℕ) : ENNReal) ≤ asympDeg r p := by
  let u (d : ℕ) := ENNReal.ofReal (((B + 1 : ℕ) : ℝ) * (1 - (B : ℝ) / (d : ℝ)) ^ r)
  have hsmall : Filter.Tendsto (fun d : ℕ => (B : ℝ) / (d : ℝ))
      Filter.atTop (nhds 0) := tendsto_const_div_atTop_nhds_zero_nat _
  have hu : Filter.Tendsto u Filter.atTop (nhds ((B + 1 : ℕ) : ENNReal)) := by
    have h₁ : Filter.Tendsto (fun d : ℕ => 1 - (B : ℝ) / (d : ℝ))
        Filter.atTop (nhds (1 - 0)) := tendsto_const_nhds.sub hsmall
    have h₂ := (tendsto_const_nhds (x := (((B + 1 : ℕ) : ℝ))) (f := Filter.atTop)).mul (h₁.pow r)
    have h₃ := ENNReal.tendsto_ofReal h₂
    simpa only [u, sub_zero, one_pow, mul_one, ENNReal.ofReal_natCast] using
      (h₃ : Filter.Tendsto u Filter.atTop
        (nhds (ENNReal.ofReal (((B + 1 : ℕ) : ℝ) * (1 - 0) ^ r))))
  rw [← hu.liminf_eq]
  refine Filter.liminf_le_liminf ?_ (by isBoundedDefault) (by isBoundedDefault)
  filter_upwards [Filter.eventually_ge_atTop (B + 1)] with d hd
  have hBd : B ≤ d := by omega
  have hd0 : (0 : ℝ) < d := by exact_mod_cast (by omega : 0 < d)
  have hrpow : (d - B) ^ r ≤ (d - B + r).descFactorial r :=
    (Nat.pow_le_pow_left (by omega) r).trans (Nat.pow_sub_le_descFactorial _ _)
  have hnum : (B + 1) * (d - B) ^ r ≤ r.factorial * hilbFun p d := by
    calc
      _ ≤ (B + 1) * (d - B + r).descFactorial r := Nat.mul_le_mul_left _ hrpow
      _ = r.factorial * ((B + 1) * Nat.choose (d - B + r) r) := by
        rw [Nat.descFactorial_eq_factorial_mul_choose]
        ac_rfl
      _ ≤ _ := Nat.mul_le_mul_left _ (h d hBd)
  have hreal : 1 - (B : ℝ) / (d : ℝ) = ((d - B : ℕ) : ℝ) / (d : ℝ) := by
    rw [Nat.cast_sub hBd, sub_div, div_self hd0.ne']
  dsimp only [u]
  rw [hreal, div_pow, ← mul_div_assoc, ENNReal.ofReal_div_of_pos (pow_pos hd0 _),
    ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_pow (by positivity),
    ENNReal.ofReal_pow hd0.le]
  simp only [ENNReal.ofReal_natCast]
  exact ENNReal.div_le_div_right
    (by exact_mod_cast hnum) _

/-- Pillar 4: Valuation slicing lemma: for a prime p with r = quotTrdeg p ≥ 1 and
    asympDeg r p ≤ B and (Infinite K ∨ B < card K), there exists a coordinate X i - C b ∉ p
    such that p ⊔ span {X i - C b} ≠ ⊤. -/
lemma pillar4_linear_slice {K : Type*} [Field K] {n : ℕ}
    (p : Ideal (MvPolynomial (Fin n) K)) [p.IsPrime] (B : ℕ)
    (hr : 0 < quotTrdeg p)
    (hdeg : asympDeg (quotTrdeg p) p ≤ (B : ENNReal))
    (hcard : Infinite K ∨ ∃ (_ : Fintype K), B < Fintype.card K) :
    ∃ (i : Fin n) (b : K),
      X i - C b ∉ p ∧ p ⊔ Ideal.span {X i - C b} ≠ ⊤ := by
  classical
  obtain ⟨r, htr⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hr)
  obtain ⟨j, hj⟩ := independent_coordinates p
  let e := finCongr htr.symm
  let i := j ∘ e
  have hi := hj.comp e e.injective
  have hnot (b : K) : X (i 0) - C b ∉ p := by
    intro hb
    have hz := Ideal.Quotient.eq_zero_iff_mem.mpr hb
    apply hi.transcendental 0
    refine ⟨Polynomial.X - Polynomial.C b, Polynomial.X_sub_C_ne_zero b, ?_⟩
    have he : Ideal.Quotient.mk p (C b) = algebraMap K (MvPolynomial (Fin n) K ⧸ p) b := rfl
    simpa only [map_sub, Polynomial.aeval_X, Polynomial.aeval_C, i, Function.comp_apply, ← he] using hz
  by_contra! hn
  have htop : ∀ b : K, p ⊔ Ideal.span {X (i 0) - C b} = ⊤ :=
    fun b => hn (i 0) b (hnot b)
  obtain ⟨y, hy, hsep⟩ := independent_linear_replacement p i hi htop hcard
  let z : Fin (r + 1) → MvPolynomial (Fin n) K := Fin.cons y (fun j => X (i j.succ))
  have hz : ∀ j, (z j).totalDegree ≤ 1 := Fin.cases hy (fun j => (totalDegree_X _).le)
  have hcomm : (fun j => Ideal.Quotient.mk p (z j)) =
      Fin.cons (Ideal.Quotient.mk p y) (fun j => Ideal.Quotient.mk p (X (i j.succ))) := by
    ext j
    exact Fin.cases rfl (fun _ => rfl) j
  have hh := hilbFun_lower_from_polynomial_family p (X (i 0)) z (totalDegree_X _).le hz
    (by rw [hcomm]; exact hsep)
  have hbound := asympDeg_lower_of_hilbFun p hh
  rw [htr] at hdeg
  have he := hbound.trans hdeg
  have he' : B + 1 ≤ B := by exact_mod_cast he
  exact (Nat.not_succ_le_self B) he'

/-- Helper: descending induction on quotTrdeg p from a prime containing all f i. -/
lemma point_from_prime {K : Type*} [Field K] {n m : ℕ}
    (f : Fin m → MvPolynomial (Fin n) K) (B : ℕ)
    (hcard : Infinite K ∨ ∃ (_ : Fintype K), B < Fintype.card K) :
    ∀ (r : ℕ) (p : Ideal (MvPolynomial (Fin n) K)) [p.IsPrime],
      quotTrdeg p = r →
      (∀ i, f i ∈ p) →
      asympDeg r p ≤ (B : ENNReal) →
      OMA.S_mo_128388.HasPointOfDegreeAtMost f B := by
  intro r
  induction r with
  | zero =>
    intro p hp hr hmem hasymp
    exact (pillar2_bezout_properties).2.2 p B hr hasymp m f hmem
  | succ r ih =>
    intro p hp hr hmem hasymp
    have hpos : 0 < quotTrdeg p := by omega
    have hasymp' : asympDeg (quotTrdeg p) p ≤ (B : ENNReal) := by rw [hr]; exact hasymp
    obtain ⟨i, b, hnotmem, hne_top⟩ := pillar4_linear_slice p B hpos hasymp' hcard
    have hex : ∃ q ∈ (p ⊔ Ideal.span {X i - C b}).minimalPrimes, True := by
      obtain ⟨M, hMmax, hle⟩ := Ideal.exists_le_maximal _ hne_top
      obtain ⟨q, hqmin, hqle⟩ := Ideal.exists_minimalPrimes_le hle
      exact ⟨q, hqmin, trivial⟩
    obtain ⟨q, hqmin, _⟩ := hex
    have hqprime : q.IsPrime := hqmin.1.1
    have hqtrdeg : quotTrdeg q = r := by
      have hdrop := (pillar3_trdeg_properties).2 p (X i - C b) hnotmem q hqmin
      omega
    have hqasymp : asympDeg r q ≤ (B : ENNReal) := by
      have hlin : (X i - C b : MvPolynomial (Fin n) K).totalDegree ≤ 1 := by
        refine le_trans (totalDegree_sub _ _) (max_le ?_ ?_)
        · rw [totalDegree_X]
        · simp
      have hbez := (pillar2_bezout_properties).2.1 p (X i - C b) 1 (r + 1)
        (Nat.succ_pos r) hnotmem hlin {q}
        (by intro q' hq'; simp at hq'; subst hq'; exact ⟨hqprime, hqmin.1.2⟩)
        (by intro q₁ h₁ q₂ h₂ _; simp at h₁ h₂; rw [h₁, h₂])
      simp only [Finset.sum_singleton, Nat.add_sub_cancel, Nat.cast_one, one_mul] at hbez
      exact le_trans hbez hasymp
    have hqmem : ∀ j, f j ∈ q := fun j => hqmin.1.2 (Ideal.mem_sup_left (hmem j))
    exact ih q hqtrdeg hqmem hqasymp

/-- Unified bound theorem proved directly from Pillars 2, 3, 4. -/
lemma unified_bound (K : Type*) [Field K] (n m D : ℕ) (f : Fin m → MvPolynomial (Fin n) K)
    (hD : 0 < D) (hdeg : ∀ i, (f i).totalDegree ≤ D)
    (hgeom : OMA.S_mo_128388.HasGeometricPoint f)
    (hcard : Infinite K ∨ ∃ (_ : Fintype K), D ^ n < Fintype.card K) :
    OMA.S_mo_128388.HasPointOfDegreeAtMost f (D ^ n) := by
  classical
  -- Inductively build a finite cover of primes over f 0, ..., f (k-1) with weighted degree ≤ D^n
  have hcover : ∀ k ≤ m, ∃ S : Finset (Ideal (MvPolynomial (Fin n) K)),
      (∀ p ∈ S, p.IsPrime ∧ ∀ j : Fin m, j.val < k → f j ∈ p) ∧
      (∀ (q : Ideal (MvPolynomial (Fin n) K)), q.IsPrime →
        (∀ j : Fin m, j.val < k → f j ∈ q) → ∃ p ∈ S, p ≤ q) ∧
      (∑ p ∈ S, asympDeg (quotTrdeg p) p * (D : ENNReal) ^ (quotTrdeg p) ≤ (D : ENNReal) ^ n) := by
    intro k hk
    induction k with
    | zero =>
      refine ⟨{⊥}, ?_, ?_, ?_⟩
      · intro p hp; simp at hp; subst hp
        exact ⟨Ideal.isPrime_bot, fun j hj => (Nat.not_lt_zero _ hj).elim⟩
      · intro q _ _; exact ⟨⊥, by simp, bot_le⟩
      · simp only [Finset.sum_singleton, (pillar3_trdeg_properties (K := K) (n := n)).1]
        calc asympDeg n (⊥ : Ideal (MvPolynomial (Fin n) K)) * (D : ENNReal) ^ n
            ≤ 1 * (D : ENNReal) ^ n := by
              have h1 := (pillar2_bezout_properties (K := K) (n := n)).1
              gcongr
          _ = (D : ENNReal) ^ n := one_mul _
    | succ k ih =>
      obtain ⟨S, hSprime, hScov, hSsum⟩ := ih (Nat.le_of_succ_le hk)
      let fk := f ⟨k, hk⟩
      -- For each p ∈ S, either fk ∈ p (keep {p}) or fk ∉ p (replace by minimalPrimes of p ⊔ {fk})
      have hstep : ∀ p ∈ S, ∃ Tp : Finset (Ideal (MvPolynomial (Fin n) K)),
          (∀ q ∈ Tp, q.IsPrime ∧ ∀ j : Fin m, j.val < k + 1 → f j ∈ q) ∧
          (∀ (Q : Ideal (MvPolynomial (Fin n) K)), Q.IsPrime → p ≤ Q → fk ∈ Q → ∃ q ∈ Tp, q ≤ Q) ∧
          (∑ q ∈ Tp, asympDeg (quotTrdeg q) q * (D : ENNReal) ^ (quotTrdeg q) ≤
            asympDeg (quotTrdeg p) p * (D : ENNReal) ^ (quotTrdeg p)) := by
        intro p hp
        haveI : p.IsPrime := (hSprime p hp).1
        have hp_prev : ∀ j : Fin m, j.val < k → f j ∈ p := (hSprime p hp).2
        by_cases hfk : fk ∈ p
        · refine ⟨{p}, ?_, ?_, ?_⟩
          · intro q hq; simp at hq; subst hq
            refine ⟨(hSprime q hp).1, fun j hj => ?_⟩
            rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hlt | heq
            · exact hp_prev j hlt
            · have : j = ⟨k, hk⟩ := Fin.ext heq
              rw [this]; exact hfk
          · intro Q _ hpQ _; exact ⟨p, by simp, hpQ⟩
          · simp
        · have hfin : (p ⊔ Ideal.span {fk}).minimalPrimes.Finite := by
            have h1 : (minimalPrimes (MvPolynomial (Fin n) K ⧸ (p ⊔ Ideal.span {fk}))).Finite :=
              minimalPrimes.finite_of_isNoetherianRing _
            rw [Ideal.minimalPrimes_eq_comap]
            exact h1.image _
          let Tp := hfin.toFinset
          refine ⟨Tp, ?_, ?_, ?_⟩
          · intro q hq
            have hqm : q ∈ (p ⊔ Ideal.span {fk}).minimalPrimes := hfin.mem_toFinset.mp hq
            refine ⟨hqm.1.1, fun j hj => ?_⟩
            rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hlt | heq
            · exact hqm.1.2 (Ideal.mem_sup_left (hp_prev j hlt))
            · have : j = ⟨k, hk⟩ := Fin.ext heq
              rw [this]
              exact hqm.1.2 (Ideal.mem_sup_right (Ideal.subset_span (Set.mem_singleton fk)))
          · intro Q hQ hpQ hfkQ
            have hle : p ⊔ Ideal.span {fk} ≤ Q :=
              sup_le hpQ (Ideal.span_le.mpr (Set.singleton_subset_iff.mpr hfkQ))
            obtain ⟨q, hqm, hqQ⟩ := Ideal.exists_minimalPrimes_le hle
            exact ⟨q, hfin.mem_toFinset.mpr hqm, hqQ⟩
          · by_cases hr0 : quotTrdeg p = 0
            · have hEmpty : Tp = ∅ := by
                rw [Finset.eq_empty_iff_forall_notMem]
                intro q hq
                have hqm := hfin.mem_toFinset.mp hq
                have hdrop := (pillar3_trdeg_properties).2 p fk hfk q hqm
                omega
              simp [hEmpty]
            · have hrpos : 0 < quotTrdeg p := Nat.pos_of_ne_zero hr0
              have hdrop_all : ∀ q ∈ Tp, quotTrdeg q = quotTrdeg p - 1 := by
                intro q hq
                have hqm := hfin.mem_toFinset.mp hq
                have hdrop := (pillar3_trdeg_properties).2 p fk hfk q hqm
                omega
              have hbez := (pillar2_bezout_properties).2.1 p fk D (quotTrdeg p) hrpos hfk
                (hdeg ⟨k, hk⟩) Tp
                (by
                  intro q hq
                  have hqm := hfin.mem_toFinset.mp hq
                  exact ⟨hqm.1.1, hqm.1.2⟩)
                (by
                  intro q₁ h₁ q₂ h₂ hle
                  have hqm₁ := hfin.mem_toFinset.mp h₁
                  have hqm₂ := hfin.mem_toFinset.mp h₂
                  exact le_antisymm hle (hqm₂.2 hqm₁.1 hle))
              calc ∑ q ∈ Tp, asympDeg (quotTrdeg q) q * (D : ENNReal) ^ (quotTrdeg q)
                  = ∑ q ∈ Tp, asympDeg (quotTrdeg p - 1) q * (D : ENNReal) ^ (quotTrdeg p - 1) := by
                    refine Finset.sum_congr rfl fun q hq => ?_
                    rw [hdrop_all q hq]
                _ = (∑ q ∈ Tp, asympDeg (quotTrdeg p - 1) q) * (D : ENNReal) ^ (quotTrdeg p - 1) := by
                    rw [Finset.sum_mul]
                _ ≤ ((D : ENNReal) * asympDeg (quotTrdeg p) p) * (D : ENNReal) ^ (quotTrdeg p - 1) := by
                    gcongr
                _ = asympDeg (quotTrdeg p) p * ((D : ENNReal) * (D : ENNReal) ^ (quotTrdeg p - 1)) := by
                    ring
                _ = asympDeg (quotTrdeg p) p * (D : ENNReal) ^ (quotTrdeg p) := by
                    congr 1
                    rw [← pow_succ', Nat.sub_add_cancel hrpos]
      choose T hTprime hTcov hTsum using hstep
      let S' : Finset (Ideal (MvPolynomial (Fin n) K)) :=
        S.attach.biUnion fun p => T p.1 p.2
      refine ⟨S', ?_, ?_, ?_⟩
      · intro q hq
        rw [Finset.mem_biUnion] at hq
        obtain ⟨⟨p, hp⟩, _, hqT⟩ := hq
        exact hTprime p hp q hqT
      · intro Q hQ hQmem
        obtain ⟨p, hpS, hpQ⟩ := hScov Q hQ (fun j hj => hQmem j (Nat.lt_succ_of_lt hj))
        obtain ⟨q, hqT, hqQ⟩ := hTcov p hpS Q hQ hpQ (hQmem ⟨k, hk⟩ (Nat.lt_succ_self k))
        exact ⟨q, Finset.mem_biUnion.mpr ⟨⟨p, hpS⟩, Finset.mem_attach _ _, hqT⟩, hqQ⟩
      · have hbiUnion : ∑ q ∈ S', asympDeg (quotTrdeg q) q * (D : ENNReal) ^ (quotTrdeg q) ≤
            ∑ p ∈ S.attach, ∑ q ∈ T p.1 p.2,
              asympDeg (quotTrdeg q) q * (D : ENNReal) ^ (quotTrdeg q) := by
          have hsub : ∀ A : Finset {x // x ∈ S},
              ∑ q ∈ A.biUnion (fun p => T p.1 p.2),
                asympDeg (quotTrdeg q) q * (D : ENNReal) ^ (quotTrdeg q) ≤
              ∑ p ∈ A, ∑ q ∈ T p.1 p.2,
                asympDeg (quotTrdeg q) q * (D : ENNReal) ^ (quotTrdeg q) := by
            intro A
            induction A using Finset.induction with
            | empty => simp
            | @insert a A ha ihA =>
              rw [Finset.biUnion_insert, Finset.sum_insert ha]
              calc ∑ q ∈ T a.1 a.2 ∪ A.biUnion (fun p => T p.1 p.2),
                      asympDeg (quotTrdeg q) q * (D : ENNReal) ^ (quotTrdeg q)
                  ≤ (∑ q ∈ T a.1 a.2, asympDeg (quotTrdeg q) q * (D : ENNReal) ^ (quotTrdeg q)) +
                    (∑ q ∈ A.biUnion (fun p => T p.1 p.2),
                      asympDeg (quotTrdeg q) q * (D : ENNReal) ^ (quotTrdeg q)) := by
                    rw [← Finset.sum_union_inter]
                    exact le_self_add
                _ ≤ (∑ q ∈ T a.1 a.2, asympDeg (quotTrdeg q) q * (D : ENNReal) ^ (quotTrdeg q)) +
                    (∑ p ∈ A, ∑ q ∈ T p.1 p.2,
                      asympDeg (quotTrdeg q) q * (D : ENNReal) ^ (quotTrdeg q)) := by
                    gcongr
          exact hsub S.attach
        calc ∑ q ∈ S', asympDeg (quotTrdeg q) q * (D : ENNReal) ^ (quotTrdeg q)
            ≤ ∑ p ∈ S.attach, ∑ q ∈ T p.1 p.2,
                asympDeg (quotTrdeg q) q * (D : ENNReal) ^ (quotTrdeg q) := hbiUnion
          _ ≤ ∑ p ∈ S.attach, asympDeg (quotTrdeg p.1) p.1 * (D : ENNReal) ^ (quotTrdeg p.1) :=
              Finset.sum_le_sum fun p _ => hTsum p.1 p.2
          _ = ∑ p ∈ S, asympDeg (quotTrdeg p) p * (D : ENNReal) ^ (quotTrdeg p) :=
              Finset.sum_attach S (fun p => asympDeg (quotTrdeg p) p * (D : ENNReal) ^ (quotTrdeg p))
          _ ≤ (D : ENNReal) ^ n := hSsum
  obtain ⟨S, hSprime, hScov, hSsum⟩ := hcover m le_rfl
  -- From hgeom, there exists a prime ideal containing all f i (kernel of evaluation at x)
  obtain ⟨x, hx⟩ := hgeom
  let ev : MvPolynomial (Fin n) K →+* AlgebraicClosure K :=
    MvPolynomial.eval₂Hom (algebraMap K (AlgebraicClosure K)) x
  let Q : Ideal (MvPolynomial (Fin n) K) := RingHom.ker ev
  have hQprime : Q.IsPrime := RingHom.ker_isPrime ev
  have hQmem : ∀ j : Fin m, j.val < m → f j ∈ Q := fun j _ => hx j
  obtain ⟨p, hpS, _⟩ := hScov Q hQprime hQmem
  haveI : p.IsPrime := (hSprime p hpS).1
  have hp_mem : ∀ j : Fin m, f j ∈ p := fun j => (hSprime p hpS).2 j j.isLt
  have hp_sum : asympDeg (quotTrdeg p) p * (D : ENNReal) ^ (quotTrdeg p) ≤ (D : ENNReal) ^ n :=
    le_trans (Finset.single_le_sum (f := fun q => asympDeg (quotTrdeg q) q * (D : ENNReal) ^ (quotTrdeg q))
      (fun _ _ => bot_le) hpS) hSsum
  have hp_asymp : asympDeg (quotTrdeg p) p ≤ ((D ^ n : ℕ) : ENNReal) := by
    have hD1 : (1 : ENNReal) ≤ (D : ENNReal) ^ (quotTrdeg p) := by
      have hD1' : (1 : ENNReal) ≤ (D : ENNReal) := by exact_mod_cast hD
      exact one_le_pow₀ hD1'
    calc asympDeg (quotTrdeg p) p
        = asympDeg (quotTrdeg p) p * 1 := (mul_one _).symm
      _ ≤ asympDeg (quotTrdeg p) p * (D : ENNReal) ^ (quotTrdeg p) := by gcongr
      _ ≤ (D : ENNReal) ^ n := hp_sum
      _ = ((D ^ n : ℕ) : ENNReal) := by push_cast; rfl
  exact point_from_prime f (D ^ n) hcard (quotTrdeg p) p rfl hp_mem hp_asymp

end OMA_mo_128388

theorem OMA.solution : type_of% @OMA.S_mo_128388.main := by
  exact OMA_mo_128388.pillar1_finite_reduction OMA_mo_128388.unified_bound
