import OMAReductions.R_mo_452348_R1
import Mathlib

/- Crux. For every finite type ι, every additive commutative cancellative
monoid G, and all additive maps L R : ((ι → ℕ) × ℕ) →+ G, the additive
monoid of pairs (e,m) satisfying L (e,m) = R (e,m) is finitely generated.
Its coordinatewise minimal nonzero pairs generate it by repeated subtraction. -/

open scoped BigOperators

namespace OMA

private theorem fg_equalizer {P G : Type*} [AddCancelCommMonoid P] [PartialOrder P]
    [CanonicallyOrderedAdd P] [WellQuasiOrderedLE P]
    [AddCancelCommMonoid G] (L R : P →+ G) : (L.eqLocusM R).FG := by
  classical
  let H := L.eqLocusM R
  let S : Set P := {x | x ∈ H ∧ x ≠ 0}
  let T : Set P := {x | Minimal (· ∈ S) x}
  have hT : T.Finite := by
    apply WellQuasiOrderedLE.finite_of_isAntichain
    intro x hx y hy hne hxy
    exact hne (le_antisymm hxy (hy.2 hx.1 hxy))
  refine (AddSubmonoid.fg_iff H).2 ⟨T, le_antisymm ?_ ?_, hT⟩
  · exact AddSubmonoid.closure_le.mpr fun x hx => hx.1.1
  intro x hx
  induction x using WellFoundedLT.induction with
  | ind x ih =>
    by_cases hx0 : x = 0
    · subst x
      exact zero_mem _
    obtain ⟨y, hyx, hy⟩ := (Set.isPWO_of_wellQuasiOrderedLE S).exists_le_minimal
      (show x ∈ S from ⟨hx, hx0⟩)
    obtain ⟨z, rfl⟩ := exists_add_of_le hyx
    have hz : z ∈ H := by
      have heq : L (y + z) = R (y + z) := hx
      change L z = R z
      rw [map_add, map_add, (show L y = R y from hy.1.1)] at heq
      exact add_left_cancel heq
    have hzy : z < y + z := by
      apply lt_of_le_of_ne (le_add_self)
      intro he
      exact hy.1.2 (add_right_cancel (show y + z = 0 + z by simpa using he.symm))
    exact add_mem (AddSubmonoid.subset_closure (show y ∈ T from hy)) (ih z hzy hz)

private theorem fg_adjoin_subset {K A : Type*} [CommSemiring K] [Semiring A] [Algebra K A]
    (S : Set A) (h : (Algebra.adjoin K S).FG) :
    ∃ t : Finset A, (t : Set A) ⊆ S ∧ Algebra.adjoin K (t : Set A) = Algebra.adjoin K S := by
  classical
  have small : ∀ x ∈ Algebra.adjoin K S,
      ∃ t : Finset A, (t : Set A) ⊆ S ∧ x ∈ Algebra.adjoin K (t : Set A) := by
    intro x hx
    induction hx using Algebra.adjoin_induction with
    | mem x hx =>
      exact ⟨{x}, by simpa using hx, Algebra.subset_adjoin (by simp)⟩
    | algebraMap r =>
      exact ⟨∅, by simp, Subalgebra.algebraMap_mem _ _⟩
    | add x y _ _ hx hy =>
      obtain ⟨t, ht, hxt⟩ := hx
      obtain ⟨u, hu, hyu⟩ := hy
      refine ⟨t ∪ u, by simpa using Set.union_subset ht hu, add_mem ?_ ?_⟩
      · exact Algebra.adjoin_mono (Finset.coe_subset.mpr Finset.subset_union_left) hxt
      · exact Algebra.adjoin_mono (Finset.coe_subset.mpr Finset.subset_union_right) hyu
    | mul x y _ _ hx hy =>
      obtain ⟨t, ht, hxt⟩ := hx
      obtain ⟨u, hu, hyu⟩ := hy
      refine ⟨t ∪ u, by simpa using Set.union_subset ht hu, mul_mem ?_ ?_⟩
      · exact Algebra.adjoin_mono (Finset.coe_subset.mpr Finset.subset_union_left) hxt
      · exact Algebra.adjoin_mono (Finset.coe_subset.mpr Finset.subset_union_right) hyu
  obtain ⟨u, hu⟩ := h
  have hu' (x : u) : (x : A) ∈ Algebra.adjoin K S :=
    hu ▸ Algebra.subset_adjoin x.property
  choose t hts htm using fun x : u => small x (hu' x)
  refine ⟨u.attach.biUnion t, ?_, le_antisymm (Algebra.adjoin_mono ?_) ?_⟩
  · intro x hx
    obtain ⟨y, _, hy⟩ := Finset.mem_biUnion.mp hx
    exact hts y hy
  · intro x hx
    obtain ⟨y, _, hy⟩ := Finset.mem_biUnion.mp hx
    exact hts y hy
  · rw [← hu]
    apply Algebra.adjoin_le
    intro x hx
    exact Algebra.adjoin_mono
      (fun y hy => Finset.mem_biUnion.mpr ⟨⟨x, hx⟩, Finset.mem_attach _ _, hy⟩)
      (htm ⟨x, hx⟩)

private theorem fg_adjoin_shifted {K A ι : Type*} [CommRing K] [IsNoetherianRing K]
    [CommRing A] [IsDomain A] [Algebra K A] [Finite ι]
    (S : ι → Set A) (V : Subalgebra K A) (hV : V.FG)
    (hVS : V ≤ Algebra.adjoin K (⋃ i, S i))
    (shift : ∀ i, (S i).Nonempty → ∃ g : A, g ≠ 0 ∧ ∀ x ∈ S i, g * x ∈ V) :
    (Algebra.adjoin K (⋃ i, S i)).FG := by
  classical
  letI := isNoetherianRing_of_fg hV
  have small (i : ι) : ∃ T : Set A, T.Finite ∧ T ⊆ S i ∧
      S i ⊆ (V ⊔ Algebra.adjoin K T : Subalgebra K A) := by
    by_cases hne : (S i).Nonempty
    swap
    · rw [Set.not_nonempty_iff_eq_empty] at hne
      exact ⟨∅, Set.finite_empty, by simp [hne], by simp [hne]⟩
    obtain ⟨g, hg, hshift⟩ := shift i hne
    let E : Set V := {y | ∃ x ∈ S i, (y : A) = g * x}
    obtain ⟨t, ht, hspan⟩ :=
      (Submodule.fg_span_iff_fg_span_finset_subset E).mp
        (IsNoetherian.noetherian (Submodule.span V E))
    have pre (y : t) : ∃ x ∈ S i, ((y : V) : A) = g * x := ht y.property
    choose preimage hmem heq using pre
    let T := Set.range preimage
    let B := V ⊔ Algebra.adjoin K T
    have hVB : V ≤ B := le_sup_left
    have hadjoinB : Algebra.adjoin K T ≤ B := le_sup_right
    have hTB : T ⊆ B := fun _ hx => hadjoinB (Algebra.subset_adjoin hx)
    refine ⟨T, Set.finite_range _, ?_, ?_⟩
    · rintro _ ⟨y, rfl⟩
      exact hmem y
    have lift (y : V) (hy : y ∈ Submodule.span V (t : Set V)) :
        ∃ x ∈ B, (y : A) = g * x := by
      induction hy using Submodule.span_induction with
      | mem y hy =>
        exact ⟨preimage ⟨y, hy⟩, hTB (Set.mem_range_self _), heq ⟨y, hy⟩⟩
      | zero => exact ⟨0, zero_mem B, by simp⟩
      | add y z _ _ hy hz =>
        obtain ⟨x, hx, hxy⟩ := hy
        obtain ⟨w, hw, hwz⟩ := hz
        exact ⟨x + w, add_mem hx hw, by
          change (y : A) + (z : A) = g * (x + w)
          rw [hxy, hwz, mul_add]⟩
      | smul r y _ hy =>
        obtain ⟨x, hx, hxy⟩ := hy
        exact ⟨(r : A) * x, mul_mem (hVB r.property) hx, by
          change (r : A) * (y : A) = g * ((r : A) * x)
          rw [hxy, mul_left_comm]⟩
    intro x hx
    let y : V := ⟨g * x, hshift x hx⟩
    have hy : y ∈ Submodule.span V (t : Set V) :=
      hspan ▸ Submodule.subset_span (show y ∈ E from ⟨x, hx, rfl⟩)
    obtain ⟨w, hw, h⟩ := lift y hy
    have : x = w := mul_left_cancel₀ hg h
    exact this.symm ▸ hw
  choose T hTf hTS hST using small
  let U := ⋃ i, T i
  have hU : U ⊆ ⋃ i, S i := by
    rintro x hx
    obtain ⟨i, hi⟩ := Set.mem_iUnion.mp hx
    exact Set.mem_iUnion.mpr ⟨i, hTS i hi⟩
  have heq : Algebra.adjoin K (⋃ i, S i) = V ⊔ Algebra.adjoin K U := by
    apply le_antisymm ?_ (sup_le hVS (Algebra.adjoin_mono hU))
    apply Algebra.adjoin_le
    intro x hx
    obtain ⟨i, hi⟩ := Set.mem_iUnion.mp hx
    exact (sup_le_sup_left (Algebra.adjoin_mono (Set.subset_iUnion T i)) V) (hST i hi)
  rw [heq]
  exact hV.sup (Subalgebra.fg_def.mpr ⟨U, Set.finite_iUnion hTf, rfl⟩)

open AlgebraicGeometry CategoryTheory
open S_mo_452348

section Sections

variable {X : Scheme} [IsIntegral X] [IsLocallyNoetherian X]
variable {M : Type} [AddCommMonoid M]

private theorem ord_unit_one (z : X) : X.ord (1 : X.functionField) z = 0 := by
  have h := X.ord_mul (x := z) (one_ne_zero : (1 : X.functionField) ≠ 0) one_ne_zero
  simp only [mul_one] at h
  omega

private theorem ord_unit_mul (u v : X.functionFieldˣ) (z : X) :
    X.ord (↑(u * v) : X.functionField) z = X.ord (u : X.functionField) z +
      X.ord (v : X.functionField) z :=
  X.ord_mul u.ne_zero v.ne_zero

private theorem ord_unit_pow (u : X.functionFieldˣ) (m : ℕ) (z : X) :
    X.ord (↑(u ^ m) : X.functionField) z = (m : ℤ) * X.ord (u : X.functionField) z := by
  induction m with
  | zero => simp [ord_unit_one]
  | succ m hm =>
    rw [pow_succ, ord_unit_mul, hm, Nat.cast_succ, add_mul, one_mul]

private def IsSection (E : M →+ WeilDivisor X) (m : M) (u : X.functionFieldˣ) : Prop :=
  ∀ z : PrimeDivisor X, 0 ≤ X.ord (u : X.functionField) z + E m z

private def sectionMonomials (E : M →+ WeilDivisor X) : Set (AddMonoidAlgebra X.functionField M) :=
  {p | ∃ m u, IsSection E m u ∧ p = AddMonoidAlgebra.single m (u : X.functionField)}

private def multipleMonomials (D : WeilDivisor X) (N : ℕ) :
    Set (AddMonoidAlgebra X.functionField ℕ) :=
  {p | ∃ m u, IsSection (sectionDegrees D) (N * m) u ∧
    p = AddMonoidAlgebra.single (N * m) (u : X.functionField)}

private theorem section_one (E : M →+ WeilDivisor X) : IsSection E 0 1 := by
  intro z
  simp [ord_unit_one]

private theorem section_mul (E : M →+ WeilDivisor X) {a b : M}
    {u v : X.functionFieldˣ} (hu : IsSection E a u) (hv : IsSection E b v) :
    IsSection E (a + b) (u * v) := by
  intro z
  rw [ord_unit_mul, map_add, Finsupp.add_apply]
  linarith [hu z, hv z]

private theorem section_pow (E : M →+ WeilDivisor X) {a : M}
    {u : X.functionFieldˣ} (hu : IsSection E a u) (m : ℕ) : IsSection E (m • a) (u ^ m) := by
  induction m with
  | zero => simpa using section_one E
  | succ m ih => simpa only [pow_succ, succ_nsmul] using section_mul E ih hu

private theorem section_prod (E : M →+ WeilDivisor X) {ι : Type*}
    (t : Finset ι) (w : ι → M) (c : ι → X.functionFieldˣ)
    (h : ∀ i ∈ t, IsSection E (w i) (c i)) :
    IsSection E (∑ i ∈ t, w i) (∏ i ∈ t, c i) := by
  classical
  induction t using Finset.induction_on with
  | empty => simpa using section_one E
  | insert i t hi ih =>
    rw [Finset.sum_insert hi, Finset.prod_insert hi]
    exact section_mul E (h i (Finset.mem_insert_self _ _))
      (ih fun j hj => h j (Finset.mem_insert_of_mem hj))

private theorem cartier_nsmul {D : WeilDivisor X} (hD : IsCartier D) (m : ℕ) :
    IsCartier (m • D) := by
  intro x
  obtain ⟨U, u, hx, hu⟩ := hD x
  refine ⟨U, u ^ m, hx, ?_⟩
  intro z hz
  rw [ord_unit_pow, Finsupp.smul_apply, nsmul_eq_mul, hu z hz]

private theorem sectionDegrees_apply_at (D : WeilDivisor X) (n : ℕ) (z : PrimeDivisor X) :
    sectionDegrees D n z = (n : ℤ) * D z := by
  change (n • D) z = _
  rw [Finsupp.smul_apply, nsmul_eq_mul]

private theorem coxDegrees_apply_at {k : ℕ} (basis : Fin k → WeilDivisor X)
    (b : Fin k → ℕ) (z : PrimeDivisor X) :
    coxDegrees basis b z = ∑ i, (b i : ℤ) * basis i z := by
  change (∑ i, b i • basis i) z = _
  simp [Finsupp.finset_sum_apply, Finsupp.smul_apply, nsmul_eq_mul]

private theorem multiple_coordinate_eq {k : ℕ} (basis : Fin k → WeilDivisor X)
    (D : WeilDivisor X) (N m : ℕ) (a : Fin k → ℤ) (u : X.functionFieldˣ)
    (hu : ∀ z : PrimeDivisor X,
      (N : ℤ) * D z = (∑ i, a i * basis i z) + X.ord (u : X.functionField) z)
    (z : PrimeDivisor X) :
    sectionDegrees D (N * m) z = (∑ i, ((m : ℤ) * a i) * basis i z) +
      X.ord (↑(u ^ m) : X.functionField) z := by
  rw [sectionDegrees_apply_at, Nat.cast_mul, ord_unit_pow]
  simp_rw [mul_assoc (m : ℤ), ← Finset.mul_sum]
  linear_combination (m : ℤ) * hu z

private theorem recover_multiples (s : X ⟶ Spec (CommRingCat.of ℂ))
    (D : WeilDivisor X) (N : ℕ) (hN : 0 < N) :
    letI := functionFieldAlgebra s
    (Algebra.adjoin ℂ (multipleMonomials D N)).FG →
      (sectionAlgebra s (sectionDegrees D)).FG := by
  letI := functionFieldAlgebra s
  intro hV
  let E := sectionDegrees D
  let S (i : Fin N) : Set (AddMonoidAlgebra X.functionField ℕ) :=
    {p | ∃ d u, d % N = i.val ∧ IsSection E d u ∧
      p = AddMonoidAlgebra.single d (u : X.functionField)}
  have hUnion : (⋃ i, S i) = sectionMonomials E := by
    ext p
    constructor
    · intro hp
      obtain ⟨i, d, u, _, hu, rfl⟩ := Set.mem_iUnion.mp hp
      exact ⟨d, u, hu, rfl⟩
    · rintro ⟨d, u, hu, rfl⟩
      exact Set.mem_iUnion.mpr ⟨⟨d % N, Nat.mod_lt _ hN⟩, d, u, rfl, hu, rfl⟩
  change (Algebra.adjoin ℂ (sectionMonomials E)).FG
  rw [← hUnion]
  apply fg_adjoin_shifted S _ hV
  · apply Algebra.adjoin_mono
    rw [hUnion]
    rintro p ⟨m, u, hu, rfl⟩
    exact ⟨N * m, u, hu, rfl⟩
  · rintro i ⟨p, d, u, hd, hu, rfl⟩
    refine ⟨AddMonoidAlgebra.single ((N - 1) * d) (↑(u ^ (N - 1)) : X.functionField),
      by simpa using (u ^ (N - 1)).ne_zero, ?_⟩
    rintro q ⟨e, v, he, hv, rfl⟩
    rw [AddMonoidAlgebra.single_mul_single]
    have hdiv : N ∣ (N - 1) * d + e := by
      apply Nat.dvd_of_mod_eq_zero
      rw [Nat.add_mod, he, ← hd, ← Nat.add_mod, mul_comm (N - 1) d, ← Nat.mul_succ,
        Nat.succ_eq_add_one, Nat.sub_add_cancel (by omega : 1 ≤ N), Nat.mul_mod_left]
    obtain ⟨m, hm⟩ := hdiv
    apply Algebra.subset_adjoin
    have hsec : IsSection E ((N - 1) * d + e) (u ^ (N - 1) * v) :=
      section_mul E (by simpa [nsmul_eq_mul] using section_pow E hu (N - 1)) hv
    exact ⟨m, u ^ (N - 1) * v, hm ▸ hsec, by rw [← hm, Units.val_mul]⟩

private theorem fg_multiples (s : X ⟶ Spec (CommRingCat.of ℂ))
    {k : ℕ} (basis : Fin k → WeilDivisor X) (D : WeilDivisor X)
    (N : ℕ) (a : Fin k → ℤ) (u : X.functionFieldˣ)
    (hu : ∀ z : PrimeDivisor X,
      (N : ℤ) * D z = (∑ i, a i * basis i z) + X.ord (u : X.functionField) z)
    (nonneg : ∀ m, HasNonzeroSection ((N * m) • D) → ∀ i, 0 ≤ (m : ℤ) * a i)
    (hC : Algebra.FiniteType ℂ (sectionAlgebra s (coxDegrees basis))) :
    letI := functionFieldAlgebra s
    (Algebra.adjoin ℂ (multipleMonomials D N)).FG := by
  classical
  letI := functionFieldAlgebra s
  let E := coxDegrees basis
  let C := sectionAlgebra s E
  have hCF : (Algebra.adjoin ℂ (sectionMonomials E)).FG :=
    (Subalgebra.fg_iff_finiteType C).mpr hC
  obtain ⟨t, htS, htC⟩ := fg_adjoin_subset (sectionMonomials E) hCF
  have gen (i : t) : ∃ (w : Fin k → ℕ) (c : X.functionFieldˣ), IsSection E w c ∧
      (i : AddMonoidAlgebra X.functionField (Fin k → ℕ)) =
        AddMonoidAlgebra.single w (c : X.functionField) := htS i.property
  choose w c hgen hsingle using gen
  let g (i : t) := AddMonoidAlgebra.single (w i) (c i : X.functionField)
  have hRange : Set.range g = (t : Set (AddMonoidAlgebra X.functionField (Fin k → ℕ))) := by
    ext x
    constructor
    · rintro ⟨i, rfl⟩
      change AddMonoidAlgebra.single (w i) (c i : X.functionField) ∈ (t : Set _)
      rw [← hsingle i]
      exact i.property
    · intro hx
      exact ⟨⟨x, hx⟩, (hsingle ⟨x, hx⟩).symm⟩
  let W : (t → ℕ) →+ (Fin k → ℕ) := {
    toFun e := ∑ j, e j • w j
    map_zero' := by simp
    map_add' e f := by simp only [Pi.add_apply, add_nsmul, Finset.sum_add_distrib] }
  let U (e : t → ℕ) : X.functionFieldˣ := ∏ j, c j ^ e j
  let monomial (e : t → ℕ) := AddMonoidAlgebra.single (W e) (U e : X.functionField)
  have hspan : C.toSubmodule = Submodule.span ℂ (Set.range monomial) := by
    change (Algebra.adjoin ℂ (sectionMonomials E)).toSubmodule = _
    rw [← htC, ← hRange, Algebra.adjoin_eq_span]
    congr 1
    ext p
    change (p ∈ Submonoid.closure (Set.range g)) ↔ p ∈ Set.range monomial
    rw [Submonoid.mem_closure_range_iff_of_fintype, Set.mem_range]
    apply exists_congr
    intro e
    rw [eq_comm]
    simp [g, monomial, W, U, Units.coe_prod]
  let P := (t → ℕ) × ℕ
  let L : P →+ (Fin k → ℤ) := {
    toFun p i := (W p.1 i : ℤ)
    map_zero' := by ext i; simp
    map_add' p q := by
      funext i
      change (W (p.1 + q.1) i : ℤ) = (W p.1 i : ℤ) + (W q.1 i : ℤ)
      rw [map_add]
      simp }
  let R : P →+ (Fin k → ℤ) := {
    toFun p i := (p.2 : ℤ) * a i
    map_zero' := by ext i; simp
    map_add' p q := by
      funext i
      change ((p.2 + q.2 : ℕ) : ℤ) * a i = (p.2 : ℤ) * a i + (q.2 : ℤ) * a i
      rw [Nat.cast_add, add_mul] }
  let H := L.eqLocusM R
  have translate {b : Fin k → ℕ} {m : ℕ} (hb : ∀ i, (b i : ℤ) = (m : ℤ) * a i)
      (v : X.functionFieldˣ) :
      IsSection (sectionDegrees D) (N * m) v ↔ IsSection E b (v * u ^ m) := by
    have heq (z : PrimeDivisor X) :
        sectionDegrees D (N * m) z = E b z + X.ord (↑(u ^ m) : X.functionField) z := by
      change _ = coxDegrees basis b z + _
      rw [coxDegrees_apply_at]
      simpa only [hb] using multiple_coordinate_eq basis D N m a u hu z
    constructor <;> intro h z
    · rw [ord_unit_mul]
      have hz := h z
      rw [heq z] at hz
      linarith
    · rw [heq z]
      have hz := h z
      rw [ord_unit_mul] at hz
      linarith
  let image (p : P) := AddMonoidAlgebra.single (N * p.2)
    (↑(U p.1 * (u⁻¹) ^ p.2) : X.functionField)
  obtain ⟨q, hq⟩ : H.FG := fg_equalizer L R
  let B := Algebra.adjoin ℂ (image '' (q : Set P))
  have hB (p : P) (hp : p ∈ H) : image p ∈ B := by
    rw [← hq] at hp
    induction hp using AddSubmonoid.closure_induction with
    | mem p hp => exact Algebra.subset_adjoin ⟨p, hp, rfl⟩
    | zero => simpa [image, U, AddMonoidAlgebra.one_def] using B.one_mem
    | add p r _ _ hp hr =>
      have hU : U (p.1 + r.1) = U p.1 * U r.1 := by
        simp [U, Pi.add_apply, pow_add, Finset.prod_mul_distrib]
      have hadd : image (p + r) = image p * image r := by
        change AddMonoidAlgebra.single (N * (p.2 + r.2))
            (↑(U (p.1 + r.1) * (u⁻¹) ^ (p.2 + r.2)) : X.functionField) =
          AddMonoidAlgebra.single (N * p.2) (↑(U p.1 * (u⁻¹) ^ p.2) : X.functionField) *
            AddMonoidAlgebra.single (N * r.2) (↑(U r.1 * (u⁻¹) ^ r.2) : X.functionField)
        rw [AddMonoidAlgebra.single_mul_single, Nat.mul_add, hU, pow_add]
        rw [mul_mul_mul_comm (U p.1) (U r.1), Units.val_mul]
      rw [hadd]
      exact mul_mem hp hr
  have hV : Algebra.adjoin ℂ (multipleMonomials D N) = B := by
    apply le_antisymm
    · apply Algebra.adjoin_le
      rintro _ ⟨m, v, hv, rfl⟩
      let b (i : Fin k) := ((m : ℤ) * a i).toNat
      have hb (i : Fin k) : (b i : ℤ) = (m : ℤ) * a i :=
        Int.toNat_of_nonneg (nonneg m ⟨v, hv⟩ i)
      have hvC : AddMonoidAlgebra.single b (↑(v * u ^ m) : X.functionField) ∈ C.toSubmodule :=
        Algebra.subset_adjoin ⟨b, v * u ^ m, (translate hb v).mp hv, rfl⟩
      rw [hspan] at hvC
      let proj : AddMonoidAlgebra X.functionField (Fin k → ℕ) →ₗ[ℂ]
          AddMonoidAlgebra X.functionField ℕ := {
        toFun p := AddMonoidAlgebra.single (N * m) (p.coeff b * ↑((u⁻¹) ^ m))
        map_add' p r := by
          simp only [AddMonoidAlgebra.coeff_add, Finsupp.add_apply, add_mul,
            AddMonoidAlgebra.single_add]
        map_smul' r p := by
          simp only [AddMonoidAlgebra.coeff_smul_apply, smul_mul_assoc,
            AddMonoidAlgebra.smul_single, RingHom.id_apply] }
      have hproj : Submodule.span ℂ (Set.range monomial) ≤ B.toSubmodule.comap proj := by
        apply Submodule.span_le.mpr
        rintro _ ⟨e, rfl⟩
        change proj (monomial e) ∈ B
        by_cases he : W e = b
        · have hk : (e, m) ∈ H := by
            change L (e, m) = R (e, m)
            funext i
            change (W e i : ℤ) = (m : ℤ) * a i
            rw [he, hb]
          simpa [proj, monomial, he, image, Units.val_mul] using hB (e, m) hk
        · simpa [proj, monomial, Finsupp.single_apply, he, Ne.symm he] using B.zero_mem
      have hmem : proj (AddMonoidAlgebra.single b (↑(v * u ^ m) : X.functionField)) ∈ B :=
        hproj hvC
      have hcancel : (v * u ^ m) * (u⁻¹) ^ m = v := by simp [inv_pow, mul_assoc]
      change AddMonoidAlgebra.single (N * m)
        ((AddMonoidAlgebra.single b (↑(v * u ^ m) : X.functionField)).coeff b *
          (↑((u⁻¹) ^ m) : X.functionField)) ∈ B at hmem
      rw [AddMonoidAlgebra.coeff_single, Finsupp.single_eq_same, ← Units.val_mul, hcancel] at hmem
      exact hmem
    · apply Algebra.adjoin_le
      rintro _ ⟨p, hp, rfl⟩
      have hpH : p ∈ H := hq ▸ AddSubmonoid.subset_closure hp
      have hpdeg (i : Fin k) : (W p.1 i : ℤ) = (p.2 : ℤ) * a i :=
        congrFun (show L p = R p from hpH) i
      have hc : IsSection E (W p.1) (U p.1) :=
        section_prod E Finset.univ _ _ fun j _ => section_pow E (hgen j) (p.1 j)
      have hcancel : (U p.1 * (u⁻¹) ^ p.2) * u ^ p.2 = U p.1 := by
        simp [inv_pow, mul_assoc]
      apply Algebra.subset_adjoin
      refine ⟨p.2, U p.1 * (u⁻¹) ^ p.2, (translate hpdeg _).mpr ?_, rfl⟩
      rwa [hcancel]
  rw [hV]
  exact Subalgebra.fg_def.mpr ⟨_, (Finset.finite_toSet q).image image, rfl⟩

end Sections

end OMA

/-- Step H3: changing a divisor by a principal divisor `div u` preserves the graded section algebra.
The twist `single m c ↦ single m (c * u ^ m)` is a `ℂ`-algebra automorphism of the monoid algebra
`K[ℕ]`; it maps the generators of the `A`-section algebra bijectively onto those of the `B`-section
algebra because `ord (f * u ^ m) + m * B = ord f + m * A`. -/
theorem OMA.solution : OMA.R_mo_452348_R1.H3 := by
  intro X _ _ s A B u hAB
  letI := OMA.S_mo_452348.functionFieldAlgebra s
  obtain ⟨tw, htw⟩ : ∃ tw : X.functionFieldˣ →
      (AddMonoidAlgebra X.functionField ℕ →ₐ[ℂ] AddMonoidAlgebra X.functionField ℕ),
      ∀ (v : X.functionFieldˣ) (m : ℕ) (c : X.functionField),
        tw v (AddMonoidAlgebra.single m c) =
          AddMonoidAlgebra.single m (c * ((v ^ m : X.functionFieldˣ) : X.functionField)) := by
    refine ⟨fun v => AddMonoidAlgebra.liftNCAlgHom
      (AddMonoidAlgebra.singleZeroAlgHom (R := ℂ) (A := X.functionField) (M := ℕ))
      (powersHom (AddMonoidAlgebra X.functionField ℕ)
        (AddMonoidAlgebra.single 1 (v : X.functionField)))
      (fun _ _ => Commute.all _ _), ?_⟩
    intro v m c
    first
    | simp [AddMonoidAlgebra.single_pow, AddMonoidAlgebra.single_mul_single]
    | (simp only [AddMonoidAlgebra.coe_liftNCAlgHom, AddMonoidAlgebra.liftNC_single,
        AddMonoidAlgebra.singleZeroAlgHom_apply, powersHom_apply, Multiplicative.toAdd_ofAdd,
        AddMonoidAlgebra.single_pow, AddMonoidAlgebra.single_mul_single, zero_add, smul_eq_mul,
        mul_one, Units.val_pow_eq_pow_val]; rfl)
  have hcancel : ∀ (v : X.functionFieldˣ) (m : ℕ),
      ((v ^ m : X.functionFieldˣ) : X.functionField) *
        ((v⁻¹ ^ m : X.functionFieldˣ) : X.functionField) = 1 := by
    intro v m
    have h : v ^ m * v⁻¹ ^ m = 1 := by
      rw [← mul_pow]
      simp
    rw [← Units.val_mul, h, Units.val_one]
  have hinv : ∀ z : X, X.ord ((u⁻¹ : X.functionFieldˣ) : X.functionField) z =
      - X.ord (u : X.functionField) z := by
    intro z
    have h := OMA.ord_unit_mul u u⁻¹ z
    have h1 : u * u⁻¹ = 1 := by simp
    rw [h1, Units.val_one, OMA.ord_unit_one] at h
    linarith
  have hdeg : ∀ (m : ℕ) (z : OMA.S_mo_452348.PrimeDivisor X),
      OMA.S_mo_452348.sectionDegrees A m z = OMA.S_mo_452348.sectionDegrees B m z +
        (m : ℤ) * X.ord (u : X.functionField) z := by
    intro m z
    rw [OMA.sectionDegrees_apply_at, OMA.sectionDegrees_apply_at, hAB z]
    ring
  have hinj : ∀ (v : X.functionFieldˣ) (x : AddMonoidAlgebra X.functionField ℕ),
      tw v⁻¹ (tw v x) = x := by
    intro v x
    induction x using AddMonoidAlgebra.induction_linear with
    | zero => simp
    | add f g hf hg => rw [map_add, map_add, hf, hg]
    | single m c =>
      rw [htw, htw, mul_assoc, hcancel, mul_one]
  let Φe : AddMonoidAlgebra X.functionField ℕ ≃ₐ[ℂ] AddMonoidAlgebra X.functionField ℕ :=
    AlgEquiv.ofAlgHom (tw u) (tw u⁻¹)
      (AlgHom.ext fun x => by
        have h := hinj u⁻¹ x
        rw [inv_inv] at h
        exact h)
      (AlgHom.ext fun x => hinj u x)
  have hΦ : ∀ (m : ℕ) (c : X.functionField),
      (Φe : AddMonoidAlgebra X.functionField ℕ →ₐ[ℂ] AddMonoidAlgebra X.functionField ℕ)
          (AddMonoidAlgebra.single m c) =
        AddMonoidAlgebra.single m (c * ((u ^ m : X.functionFieldˣ) : X.functionField)) := by
    intro m c
    exact htw u m c
  have hmapeq : (OMA.S_mo_452348.sectionAlgebra s (OMA.S_mo_452348.sectionDegrees A)).map
        (Φe : AddMonoidAlgebra X.functionField ℕ →ₐ[ℂ] AddMonoidAlgebra X.functionField ℕ) =
      OMA.S_mo_452348.sectionAlgebra s (OMA.S_mo_452348.sectionDegrees B) := by
    unfold OMA.S_mo_452348.sectionAlgebra
    rw [AlgHom.map_adjoin]
    congr 1
    ext p
    constructor
    · rintro ⟨q, ⟨m, f, hf, rfl⟩, rfl⟩
      refine ⟨m, f * u ^ m, ?_, ?_⟩
      · intro z
        have h1 := hf z
        have h2 := hdeg m z
        have h3 : X.ord ((↑(f * u ^ m) : X.functionField)) z =
            X.ord (f : X.functionField) z + (m : ℤ) * X.ord (u : X.functionField) z := by
          rw [OMA.ord_unit_mul, OMA.ord_unit_pow]
        linarith
      · rw [hΦ, Units.val_mul]
    · rintro ⟨m, g, hg, rfl⟩
      refine ⟨AddMonoidAlgebra.single m ((g * u⁻¹ ^ m : X.functionFieldˣ) : X.functionField),
        ⟨m, g * u⁻¹ ^ m, ?_, rfl⟩, ?_⟩
      · intro z
        have h1 := hg z
        have h2 := hdeg m z
        have h3 : X.ord ((↑(g * u⁻¹ ^ m) : X.functionField)) z =
            X.ord (g : X.functionField) z - (m : ℤ) * X.ord (u : X.functionField) z := by
          rw [OMA.ord_unit_mul, OMA.ord_unit_pow, hinv]
          ring
        linarith
      · rw [hΦ, ← Units.val_mul, mul_assoc, ← mul_pow, inv_mul_cancel, one_pow, mul_one]
  exact ⟨(AlgEquiv.subalgebraMap Φe
    (OMA.S_mo_452348.sectionAlgebra s (OMA.S_mo_452348.sectionDegrees A))).trans
    (Subalgebra.equivOfEq _ _ hmapeq)⟩
