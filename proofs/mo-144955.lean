import OMAStatements.S_mo_144955
import Mathlib
-- Credit: @pankajarm

open AlgebraicGeometry CategoryTheory MvPolynomial OMA.S_mo_144955

namespace X14

theorem geom {K : Type} [Field K] {n : ℕ} (F : Flag K n) : Geometry F := by
  refine ⟨fun i => ⟨?_, ?_⟩, fun i j h => ?_, fun i x => ⟨fun hx => ?_, fun ⟨e, he⟩ p hp => ?_⟩⟩
  · haveI := F.prime i
    exact Ideal.Quotient.isDomain _
  · infer_instance
  · exact IsClosedImmersion.spec_of_surjective _ (Ideal.Quotient.factor_surjective (F.strict h).le)
  · refine ⟨Ideal.Quotient.liftₐ (F.ideal i) (aeval x) (fun p hp => hx p hp), fun p => ?_⟩
    rfl
  · rw [← he, Ideal.Quotient.eq_zero_iff_mem.2 hp, map_zero]

end X14

open MvPolynomial

namespace X14

variable {n : ℕ}

def good (d : Option (Fin (n + 1)) →₀ ℕ) : Prop := ∀ j : Fin (n + 1), j.val ≠ 0 → d (some j) = 0

def ex (N : ℕ) (d : Option (Fin (n + 1)) →₀ ℕ) : ℕ := d none + N * d (some 0)

noncomputable def psi (R : Type) [CommRing R] (N : ℕ) : Option (Fin (n + 1)) → Polynomial R
  | none => Polynomial.X
  | some j => if j.val = 0 then Polynomial.X ^ N else 0

def cpt {R : Type} [CommRing R] (N : ℕ) (a : R) : Option (Fin (n + 1)) → R
  | none => a
  | some j => if j.val = 0 then a ^ N else 0

def spur (R : Type) [CommRing R] : Option (Fin (n + 1)) → R
  | none => 0
  | some j => if j.val = 0 then 1 else 0

theorem not_good {d : Option (Fin (n + 1)) →₀ ℕ} (h : ¬ good d) :
    ∃ k : Fin n, d (some k.succ) ≠ 0 := by
  unfold good at h
  push Not at h
  obtain ⟨j, hj, hd⟩ := h
  obtain ⟨k, hk⟩ := (Fin.exists_succ_eq (x := j)).2 (fun e => hj (by rw [e]; rfl))
  rw [← hk] at hd
  exact ⟨k, hd⟩

open Classical in
theorem prod_psi (R : Type) [CommRing R] (N : ℕ) (d : Option (Fin (n + 1)) →₀ ℕ) :
    ∏ i, psi R N i ^ d i = if good d then Polynomial.X ^ ex N d else 0 := by
  rw [Fintype.prod_option, Fin.prod_univ_succ]
  split_ifs with hg
  · have : ∀ k : Fin n, psi (n := n) R N (some k.succ) ^ d (some k.succ) = 1 := by
      intro k; rw [hg k.succ (Fin.succ_ne_zero k |> fun h e => h (Fin.ext e)), pow_zero]
    rw [Finset.prod_eq_one (fun k _ => this k), mul_one]
    simp only [psi, Fin.val_zero, if_true, ex]
    rw [pow_add, pow_mul]
  · obtain ⟨k, hk⟩ := not_good hg
    rw [Finset.prod_eq_zero (Finset.mem_univ k), mul_zero, mul_zero]
    simp only [psi, Fin.val_succ, Nat.succ_ne_zero, if_false]
    exact zero_pow hk

open Classical in
theorem prod_spur (R : Type) [CommRing R] (d : Option (Fin (n + 1)) →₀ ℕ) (hg : ¬ good d) :
    ∏ i, spur R i ^ d i = 0 := by
  rw [Fintype.prod_option, Fin.prod_univ_succ]
  obtain ⟨k, hk⟩ := not_good hg
  rw [Finset.prod_eq_zero (Finset.mem_univ k), mul_zero, mul_zero]
  simp only [spur, Fin.val_succ, Nat.succ_ne_zero, if_false]
  exact zero_pow hk

theorem ex_inj (N : ℕ) (d d' : Option (Fin (n + 1)) →₀ ℕ) (hd : good d) (hd' : good d')
    (h1 : d none < N) (h2 : d' none < N) (he : ex N d = ex N d') : d = d' := by
  unfold ex at he
  have hN : 0 < N := by omega
  have e1 : d none = d' none := by
    have := congrArg (· % N) he
    simp only [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt h1, Nat.mod_eq_of_lt h2] at this
    exact this
  have e2 : d (some 0) = d' (some 0) := by
    rw [e1] at he
    exact Nat.eq_of_mul_eq_mul_left hN (by omega)
  ext i
  rcases i with _ | j
  · exact e1
  · by_cases hj : j.val = 0
    · have : j = 0 := Fin.ext hj
      subst this; exact e2
    · rw [hd j hj, hd' j hj]

theorem coord_lt {R : Type} [CommRing R] (g : MvPolynomial (Option (Fin (n + 1))) R) (N : ℕ)
    (hdeg : g.totalDegree < N) (d : Option (Fin (n + 1)) →₀ ℕ) (hd : d ∈ g.support)
    (i : Option (Fin (n + 1))) : d i < N := by
  by_cases h0 : d i = 0
  · omega
  · exact lt_of_le_of_lt ((Finset.single_le_sum (f := fun j => d j) (fun _ _ => Nat.zero_le _)
      (Finsupp.mem_support_iff.2 h0)).trans (le_totalDegree hd)) hdeg

theorem key (K R : Type) [Field K] [Infinite K] [CommRing R] [IsDomain R] [Algebra K R] (N : ℕ)
    (g : MvPolynomial (Option (Fin (n + 1))) R) (hdeg : g.totalDegree < N)
    (hv : ∀ a : K, eval (cpt N (algebraMap K R a)) g = 0) : eval (spur R) g = 0 := by
  classical
  set h : Polynomial R := eval₂ Polynomial.C (psi R N) g with hh
  have hroot : ∀ a : K, h.IsRoot (algebraMap K R a) := by
    intro a
    show Polynomial.eval _ h = 0
    rw [hh, ← Polynomial.coe_evalRingHom, MvPolynomial.eval₂_comp_left]
    rw [← hv a]
    have e1 : (Polynomial.evalRingHom (algebraMap K R a)).comp Polynomial.C = RingHom.id R := by
      ext r; simp
    have e2 : (Polynomial.evalRingHom (algebraMap K R a)) ∘ psi (n := n) R N = cpt (n := n) N (algebraMap K R a) := by
      funext i
      rcases i with _ | j
      · simp [psi, cpt]
      · by_cases hj : j.val = 0 <;> simp [psi, cpt, hj]
    rw [e1, e2]
    rfl
  have h0 : h = 0 := by
    apply Polynomial.eq_zero_of_infinite_isRoot
    apply Set.infinite_of_injective_forall_mem (algebraMap K R).injective
    exact hroot
  have hcoef : ∀ d ∈ g.support, good d → coeff d g = 0 := by
    intro d hd hgd
    have hc := congrArg (fun p => Polynomial.coeff p (ex N d)) h0
    simp only [Polynomial.coeff_zero] at hc
    rw [← hc, hh, eval₂_eq', Polynomial.finsetSum_coeff]
    rw [Finset.sum_eq_single d]
    · rw [prod_psi, if_pos hgd, Polynomial.coeff_C_mul_X_pow, if_pos rfl]
    · intro d' hd' hne
      rw [prod_psi]
      split_ifs with hg'
      · rw [Polynomial.coeff_C_mul_X_pow, if_neg]
        intro he
        apply hne
        exact ex_inj N d' d hg' hgd (coord_lt g N hdeg d' hd' none) (coord_lt g N hdeg d hd none)
          he.symm
      · rw [mul_zero, Polynomial.coeff_zero]
    · intro hn; exact absurd hd hn
  rw [eval_eq']
  apply Finset.sum_eq_zero
  intro d hd
  by_cases hgd : good d
  · rw [hcoef d hd hgd, zero_mul]
  · rw [prod_spur R d hgd, mul_zero]

end X14

open MvPolynomial OMA.S_mo_144955

namespace X14

variable {K : Type} [Field K] {n : ℕ}

noncomputable def phi (K : Type) [Field K] (n N : ℕ) (k : Fin (n + 2)) : Pol K n →ₐ[K] Pol K n :=
  aeval (fun i => match i with
    | none => X none
    | some j => if k.val = 0 ∧ j.val = 0 then X none ^ N else if j.val < k.val then X (some j) else 0)

theorem phi_le (N : ℕ) {i j : Fin (n + 2)} (h : i < j) :
    (phi K n N i).comp (phi K n N j) = phi K n N i := by
  apply MvPolynomial.algHom_ext
  intro l
  have h' : i.val < j.val := h
  rcases l with _ | l
  · simp [phi]
  · simp only [phi, AlgHom.comp_apply, aeval_X]
    by_cases h1 : j.val = 0
    · omega
    by_cases h2 : l.val < j.val
    · simp [h1, h2]
    · simp only [h1, h2, false_and, if_false, map_zero]
      by_cases h3 : i.val = 0
      · have : l.val ≠ 0 := by omega
        simp [h3, this]
      · have : ¬ l.val < i.val := by omega
        simp [h3, this]

theorem phi_last (N : ℕ) : phi K n N (Fin.last (n + 1)) = AlgHom.id K _ := by
  apply MvPolynomial.algHom_ext
  intro l
  rcases l with _ | l
  · simp [phi]
  · have : ¬ ((n + 1 = 0) ∧ l.val = 0) := by omega
    have h2 : ¬ n < l.val := by have := l.isLt; omega
    simp [phi, h2]

theorem ne_curve (N : ℕ) (hN : 0 < N) : (X (some 0) - X none ^ N : Pol K n) ≠ 0 := by
  intro h
  have := congrArg (aeval (spur K : Option (Fin (n + 1)) → K)) h
  simp [spur, zero_pow hN.ne'] at this

noncomputable def fl (K : Type) [Field K] (n N : ℕ) (hN : 0 < N) : Flag K n where
  ideal k := RingHom.ker (phi K n N k)
  prime k := RingHom.ker_isPrime _
  strict := by
    intro i j h
    rw [SetLike.lt_iff_le_and_exists]
    have h' : i.val < j.val := h
    refine ⟨fun p hp => ?_, ?_⟩
    · rw [RingHom.mem_ker] at hp ⊢
      rw [← phi_le N h]
      simp only [AlgHom.comp_apply] at hp ⊢
      rw [hp, map_zero]
    · by_cases hi : i.val = 0
      · refine ⟨X (some 0) - X none ^ N, ?_, ?_⟩
        · rw [RingHom.mem_ker]; simp [phi, hi]
        · rw [RingHom.mem_ker]
          have hj : j.val ≠ 0 := by omega
          have hj' : 0 < j.val := by omega
          simp [phi, hj, hj']
          try exact ne_curve N hN
      · refine ⟨X (some ⟨i.val, by omega⟩), ?_, ?_⟩
        · rw [RingHom.mem_ker]; simp [phi, hi]
        · rw [RingHom.mem_ker]
          have : ¬ (j.val = 0) := by omega
          simp [phi, hi, h', this, X_ne_zero]
  ambient := by
    show RingHom.ker (phi K n N (Fin.last (n + 1))) = ⊥
    rw [phi_last]
    ext p
    simp [RingHom.mem_ker]

theorem on_cpt (N : ℕ) (hN : 0 < N) (a : K) : On ((fl K n N hN).ideal 0) (cpt N a) := by
  intro p hp
  have hc : (aeval (cpt (n := n) N a)).comp (phi K n N 0) = aeval (cpt N a) := by
    apply MvPolynomial.algHom_ext
    intro l
    rcases l with _ | l
    · simp [phi, cpt]
    · by_cases hl : l.val = 0
      · have : l = 0 := Fin.ext hl
        subst this; simp [phi, cpt]
      · have : l ≠ 0 := fun e => hl (by rw [e]; rfl)
        simp [phi, cpt, hl, this]
  have hp' : phi K n N 0 p = 0 := hp
  rw [← hc, AlgHom.comp_apply, hp', map_zero]

theorem not_on_spur (N : ℕ) (hN : 0 < N) : ¬ On ((fl K n N hN).ideal 0) (spur K) := by
  intro h
  have := h (X (some 0) - X none ^ N) (by
    show phi K n N 0 _ = 0
    simp [phi])
  simp [spur, zero_pow hN.ne'] at this

end X14

open scoped TensorProduct
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits MvPolynomial OMA.S_mo_144955

namespace X14

variable {K : Type} [Field K] {n : ℕ}

theorem cpt_map {R S : Type} [CommRing R] [CommRing S] (φ : R →+* S) (N : ℕ) (a : R) :
    (fun i => φ (cpt (n := n) N a i)) = cpt N (φ a) := by
  funext i; rcases i with _ | j
  · rfl
  · by_cases h : j.val = 0 <;> simp [cpt, h]

theorem spur_map {R S : Type} [CommRing R] [CommRing S] (φ : R →+* S) :
    (fun i => φ (spur (n := n) R i)) = spur S := by
  funext i; rcases i with _ | j
  · simp [spur]
  · by_cases h : j.val = 0 <;> simp [spur, h]

theorem eval_mk {R S : Type} [CommRing R] [CommRing S] (φ : R →+* S) (y : Coord n → R)
    (g : MvPolynomial (Coord n) R) : φ (MvPolynomial.eval y g) = MvPolynomial.eval (fun i => φ (y i)) (MvPolynomial.map φ g) := by
  rw [MvPolynomial.eval_map]
  have := MvPolynomial.eval₂_comp_left φ (RingHom.id R) y g
  rw [RingHom.comp_id] at this
  exact this

theorem tdeg_map_le {R S : Type} [CommRing R] [CommRing S] (φ : R →+* S)
    (g : MvPolynomial (Coord n) R) : (MvPolynomial.map φ g).totalDegree ≤ g.totalDegree :=
  Finset.sup_mono (support_map_subset φ g)

abbrev aI {R : CommRingCat} (s : Spec R) : Ideal R := PrimeSpectrum.asIdeal s

theorem chart [Infinite K] {P : Scheme.{0}} (π : P ⟶ Spec (CommRingCat.of K))
    (Z : Set (pullback π (base K n) : Scheme.{0})) (hZ : IsClosed Z)
    (R : CommRingCat.{0}) (f : Spec R ⟶ P) [LocallyOfFiniteType (f ≫ π)] :
    ∃ D : ℕ, ∀ N (hN : 0 < N), D < N → ∀ s : Spec R,
      ¬ ∀ x : Coord n → K, (atPoint π x (f s) ∈ Z ↔ On ((fl K n N hN).ideal 0) x) := by
  classical
  let φ : CommRingCat.of K ⟶ R := Spec.preimage (f ≫ π)
  have hφ' : Spec.map φ = f ≫ π := Spec.map_preimage _
  letI : Algebra K R := φ.hom.toAlgebra
  have hft : Algebra.FiniteType K R := by
    have : LocallyOfFiniteType (Spec.map φ) := by rw [hφ']; infer_instance
    exact (HasRingHomProperty.Spec_iff (P := @LocallyOfFiniteType)).1 this
  haveI : IsNoetherianRing R := Algebra.FiniteType.isNoetherianRing K R
  let e : R ⊗[K] Pol K n ≃ₐ[R] MvPolynomial (Coord n) R := MvPolynomial.algebraTensorAlgEquiv K R
  let iL : R ⟶ CommRingCat.of (R ⊗[K] Pol K n) :=
    CommRingCat.ofHom Algebra.TensorProduct.includeLeftRingHom
  let iR : CommRingCat.of (Pol K n) ⟶ CommRingCat.of (R ⊗[K] Pol K n) :=
    CommRingCat.ofHom (Algebra.TensorProduct.includeRight : Pol K n →ₐ[K] R ⊗[K] Pol K n).toRingHom
  have hw : (Spec.map iL ≫ f) ≫ π = Spec.map iR ≫ base K n := by
    rw [Category.assoc, ← hφ', ← Spec.map_comp, base, ← Spec.map_comp]
    congr 1
    ext a
    show (algebraMap K R a) ⊗ₜ[K] (1 : Pol K n) = (1 : R) ⊗ₜ[K] (algebraMap K (Pol K n) a)
    rw [Algebra.algebraMap_eq_smul_one, Algebra.algebraMap_eq_smul_one, TensorProduct.smul_tmul]
  let T : Spec (CommRingCat.of (R ⊗[K] Pol K n)) ⟶ pullback π (base K n) :=
    pullback.lift (Spec.map iL ≫ f) (Spec.map iR) hw
  let ψ : (x : Coord n → K) → R ⊗[K] Pol K n →+* R := fun x =>
    (MvPolynomial.eval (fun i => algebraMap K R (x i))).comp (e : R ⊗[K] Pol K n →+* MvPolynomial (Coord n) R)
  have hfac : ∀ x, f ≫ atPoint π x = Spec.map (CommRingCat.ofHom (ψ x)) ≫ T := by
    intro x
    apply pullback.hom_ext
    · rw [Category.assoc, Category.assoc, atPoint, pullback.lift_fst, pullback.lift_fst,
        Category.comp_id, ← Category.assoc, ← Spec.map_comp]
      conv_lhs => rw [← Category.id_comp f]
      congr 1
      rw [← Spec.map_id]
      congr 1
      ext r
      show r = ψ x (r ⊗ₜ[K] 1)
      simp [ψ, e]
    · rw [Category.assoc, Category.assoc, atPoint, pullback.lift_snd, pullback.lift_snd,
        ← Category.assoc, ← hφ', ← Spec.map_comp, ← Spec.map_comp]
      congr 1
      apply CommRingCat.hom_ext
      refine RingHom.ext fun p => ?_
      show algebraMap K R (aeval x p) = ψ x (1 ⊗ₜ[K] p)
      simp only [ψ, RingHom.comp_apply]
      rw [show ((e : R ⊗[K] Pol K n →+* MvPolynomial (Coord n) R) (1 ⊗ₜ[K] p)) =
          MvPolynomial.map (algebraMap K R) p by simp [e], ← eval_mk]
      rfl
  have hpt : ∀ x (s : Spec R), atPoint π x (f s) = T ((Spec.map (CommRingCat.ofHom (ψ x))) s) := by
    intro x s
    rw [← Scheme.Hom.comp_apply, hfac, Scheme.Hom.comp_apply]
  obtain ⟨J, hJ⟩ := (PrimeSpectrum.isClosed_iff_zeroLocus_ideal (R := R ⊗[K] Pol K n) (T ⁻¹' Z)).1
    (hZ.preimage T.continuous)
  let J' : Ideal (MvPolynomial (Coord n) R) := J.map (e : R ⊗[K] Pol K n →+* MvPolynomial (Coord n) R)
  obtain ⟨G, hG⟩ : J'.FG := IsNoetherian.noetherian J'
  have hmem : ∀ x (s : Spec R), atPoint π x (f s) ∈ Z ↔
      ∀ g ∈ G, MvPolynomial.eval (fun i => algebraMap K R (x i)) g ∈ aI s := by
    intro x s
    rw [hpt]
    refine (Set.ext_iff.1 hJ (PrimeSpectrum.comap (ψ x) s)).trans ?_
    rw [PrimeSpectrum.mem_zeroLocus]
    show (J : Set (R ⊗[K] Pol K n)) ⊆ Ideal.comap (ψ x) (aI s) ↔ _
    constructor
    · intro h g hg
      have hgJ : g ∈ J' := by rw [← hG]; exact Ideal.subset_span hg
      obtain ⟨g0, hg0, rfl⟩ := (Ideal.mem_map_of_equiv e.toRingEquiv g).1 hgJ
      exact h hg0
    · intro h g hg
      have : (e : R ⊗[K] Pol K n →+* MvPolynomial (Coord n) R) g ∈ J' := Ideal.mem_map_of_mem _ hg
      rw [← hG] at this
      have hle : Ideal.span (G : Set (MvPolynomial (Coord n) R)) ≤
          (aI s).comap (MvPolynomial.eval (fun i => algebraMap K R (x i))) :=
        Ideal.span_le.2 (fun g' hg' => h g' hg')
      exact hle this
  refine ⟨G.sup totalDegree, fun N hN hDN s H => ?_⟩
  haveI : (aI s).IsPrime := PrimeSpectrum.isPrime s
  have hall : ∀ g ∈ G, MvPolynomial.eval (fun i => algebraMap K R (spur K i)) g ∈ aI s := by
    intro g hg
    let mk := Ideal.Quotient.mk (aI s)
    have hq : ∀ a : K, MvPolynomial.eval (cpt N (algebraMap K (R ⧸ aI s) a))
        (MvPolynomial.map mk g) = 0 := by
      intro a
      have h1 := (hmem (cpt N a) s).1 ((H (cpt N a)).2 (on_cpt N hN a)) g hg
      rw [← Ideal.Quotient.eq_zero_iff_mem, eval_mk] at h1
      rw [← h1, ← Ideal.Quotient.mk_algebraMap]
      exact congrArg (fun y => MvPolynomial.eval y (MvPolynomial.map mk g))
        (cpt_map (mk.comp (algebraMap K R)) N a).symm
    have hdeg : (MvPolynomial.map mk g).totalDegree < N :=
      lt_of_le_of_lt ((tdeg_map_le mk g).trans (Finset.le_sup (f := totalDegree) hg)) hDN
    have hk := key K (R ⧸ aI s) N _ hdeg hq
    rw [← Ideal.Quotient.eq_zero_iff_mem, eval_mk, ← hk]
    congr 1
    exact congrArg MvPolynomial.eval (spur_map (mk.comp (algebraMap K R)))
  exact not_on_spur N hN ((H (spur K)).1 ((hmem (spur K) s).2 hall))

end X14

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits OMA.S_mo_144955

namespace X14

theorem fullThm : type_of% @OMA.S_mo_144955.main := by
  intro K _ _ n
  refine ⟨fun F => geom F, ?_⟩
  intro P π _ _ Z hZ
  haveI : CompactSpace P := QuasiCompact.compactSpace_of_compactSpace π
  let 𝒰 := P.affineOpenCover
  have hD : ∀ j : 𝒰.I₀, ∃ D : ℕ, ∀ N (hN : 0 < N), D < N → ∀ s : Spec (𝒰.X j),
      ¬ ∀ x : Coord n → K, (atPoint π x ((𝒰.f j) s) ∈ Z ↔ On ((fl K n N hN).ideal 0) x) :=
    fun j => chart π Z hZ (𝒰.X j) (𝒰.f j)
  choose D hD using hD
  obtain ⟨t, ht⟩ := isCompact_univ.elim_finite_subcover (fun j => Set.range (𝒰.f j))
    (fun j => IsOpenImmersion.isOpen_range (𝒰.f j))
    (fun x _ => Set.mem_iUnion.2 ⟨𝒰.idx x, 𝒰.covers x⟩)
  refine ⟨fl K n (t.sup D + 1) (Nat.succ_pos _), ?_⟩
  rintro ⟨t0, H⟩
  have := ht (Set.mem_univ t0)
  simp only [Set.mem_iUnion] at this
  obtain ⟨j, hj, s, hs⟩ := this
  apply hD j (t.sup D + 1) (Nat.succ_pos _) (Nat.lt_succ_of_le (Finset.le_sup hj)) s
  rw [hs]
  exact H

end X14

theorem OMA.solution : type_of% @OMA.S_mo_144955.main := X14.fullThm
