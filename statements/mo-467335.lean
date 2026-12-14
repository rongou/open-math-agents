import Mathlib.AlgebraicGeometry.AffineScheme
import Mathlib.AlgebraicGeometry.Morphisms.QuasiCompact
import Mathlib.Algebra.Homology.DerivedCategory.Basic
import Mathlib.Algebra.Homology.DerivedCategory.Linear
import Mathlib.Algebra.Homology.DerivedCategory.ShortExact
import Mathlib.Algebra.Homology.HomotopyCategory.Acyclic
import Mathlib.Algebra.Category.ModuleCat.Abelian
import Mathlib.Algebra.MvPolynomial.Basic
import Mathlib.Data.Complex.Basic
import Mathlib.RingTheory.Localization.Away.Basic
import Mathlib.RingTheory.Localization.AtPrime.Basic

/-!
# Quasicompact quasiaffine classical schemes are nonconnectively-affine

Source: https://mathoverflow.net/questions/467335
Credit: @TeranUpchurch

State the problem EXACTLY as the source states it: same quantifiers, same ranges, no simplification.
Do not prove it here: the theorem body stays `sorry`. A person reviews the translation before merging.

The MathOverflow question examines why a quasicompact open subscheme `U ⊆ X = Spec A` of an
affine scheme has a nonconnective `E_∞`-algebra of derived global sections `B` (modeled via
the Čech complex on a finite cover `U = D(a₁) ∪ … ∪ D(aₘ)` or localization away from the Koszul
complex `K(a₁, …, aₘ)`) whose derived category and connective functor of points match `U`, yet
in the concrete example `U = 𝔸²_ℂ \ {(0, 0)} ⊆ Spec ℂ[x, y]` we have `π₀(B) ≅ ℂ[x, y]`, raising
the question of whether `Spec B` and `U` can still be isomorphic in the `(∞, 1)`-category of
nonconnective spectral schemes.

Reading choices:
* Part 1: Every quasicompact open `U` of `Spec A` admits a finite cover `U = ⋃ i, D(aᵢ)` by
  distinguished opens (`PrimeSpectrum.basicOpen (a i)`).
* Part 2: The cochain Koszul complex `K^•(a)` over `A` has support `X \ U` (`(K^•(a))_p` is
  acyclic iff `p ∈ U`), and for any commutative `A`-algebra `φ : A →+* R`, `Spec φ` factors
  through `U` iff `K^•(φ ∘ a)` is acyclic over `R`.
* Part 3: The alternating Čech cochain complex `Č^•(a; A)` lies in the right orthogonal
  complement `K^•(a)^⊥` in `D(A)` (`Hom_{D(A)}(K^•(a), Č^•(a; A)[n]) = 0` for all `n : ℤ`),
  the canonical augmentation `A[0] ⟶ Č^•(a; A)` becomes a quasi-isomorphism at every `p ∈ U`,
  and `H^0(Č^•(a; A))` (both as the subalgebra of compatible families and as the degree-0
  homology module) agrees with `Γ(Spec A, U)`.
* Part 4: In the punctured affine plane `U = D(x₀) ∪ D(x₁) ⊆ Spec ℂ[x₀, x₁]`, the Čech model
  `B = Č^•(x₀, x₁; ℂ[x₀, x₁])` satisfies `π₀(B) ≅ ℂ[x₀, x₁]` and `π₋₁(B) = H^1(B) ≠ 0`, while
  `U` is not affine (`¬ IsAffine U.toScheme`) and not isomorphic as a scheme to `Spec(π₀ B)`.
  Consequently, in any category of nonconnective spectral schemes equipped with an underlying
  classical scheme truncation `t₀` sending `Spec_nc(B)` to `Spec(π₀ B)` and preserving `U`,
  `Spec_nc(B)` and `U` cannot be isomorphic (answering the final question in the negative).
-/

namespace OMA.S_mo_467335

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry TopologicalSpace Opposite

/-- Index set for the degree-`p` term of the cochain Koszul complex on `m` generators:
subsets `s ⊆ Fin m` of cardinality `-p`. -/
abbrev KoszulIndex (m : ℕ) (p : ℤ) : Type :=
  { s : Finset (Fin m) // (s.card : ℤ) = -p }

/-- The `p`-th term of the cochain Koszul complex `K^•(a)` on `m` elements of `A`. -/
abbrev koszulTerm (A : Type) [CommRing A] (m : ℕ) (p : ℤ) : ModuleCat.{0} A :=
  ModuleCat.of A (KoszulIndex m p → A)

/-- The Koszul differential `K^p(a) ⟶ K^q(a)` when `p + 1 = q`. -/
noncomputable def koszulDiffPos {A : Type} [CommRing A] {m : ℕ} (a : Fin m → A)
    {p q : ℤ} (_hpq : p + 1 = q) : koszulTerm A m p ⟶ koszulTerm A m q :=
  ModuleCat.ofHom
    { toFun := fun α u => ∑ j : Fin m,
        if hj : j ∉ u.1 then
          ((-1 : A) ^ (u.1.filter (· < j)).card) * a j *
            α ⟨insert j u.1, by rw [Finset.card_insert_of_notMem hj]; have := u.2; omega⟩
        else 0
      map_add' := fun α β => by
        funext u
        simp only [Pi.add_apply]
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun j _ => ?_
        by_cases hj : j ∉ u.1
        · simp only [dif_pos hj]; ring
        · simp only [dif_neg hj, add_zero]
      map_smul' := fun r α => by
        funext u
        simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ => ?_
        by_cases hj : j ∉ u.1
        · simp only [dif_pos hj]; ring
        · simp only [dif_neg hj, mul_zero] }

/-- The differential `d^{p, q}` of the cochain Koszul complex `K^•(a)`. -/
noncomputable def koszulDiff {A : Type} [CommRing A] {m : ℕ} (a : Fin m → A)
    (p q : ℤ) : koszulTerm A m p ⟶ koszulTerm A m q :=
  if hpq : p + 1 = q then koszulDiffPos a hpq else 0

/-- The cochain Koszul complex `K^•(a₁, …, aₘ)` over `A`, concentrated in degrees `-m, …, 0`. -/
noncomputable def koszulComplex {A : Type} [CommRing A] {m : ℕ} (a : Fin m → A) :
    CochainComplex (ModuleCat.{0} A) ℤ where
  X := koszulTerm A m
  d := koszulDiff a
  shape := fun p q hpq => dif_neg hpq
  d_comp_d' := fun p q r hpq hqr => by
    have hpq' : p + 1 = q := hpq
    have hqr' : q + 1 = r := hqr
    dsimp only [koszulDiff]
    rw [dif_pos hpq', dif_pos hqr']
    apply ModuleCat.hom_ext
    apply LinearMap.ext; intro α
    funext u
    change koszulDiffPos a hqr' (koszulDiffPos a hpq' α) u = 0
    dsimp only [koszulDiffPos, ModuleCat.hom_ofHom, LinearMap.coe_mk, AddHom.coe_mk]
    let term : Fin m × Fin m → A := fun b =>
      if h : b.1 ∉ u.1 ∧ b.2 ∉ u.1 ∧ b.1 ≠ b.2 then
        ((-1 : A) ^ ((u.1.filter (· < b.1)).card + ((insert b.1 u.1).filter (· < b.2)).card)) *
          (a b.1 * a b.2) *
          α ⟨insert b.2 (insert b.1 u.1), by
            rw [Finset.card_insert_of_notMem (by simp [h.2.1, h.2.2.symm]),
                Finset.card_insert_of_notMem h.1]; have := u.2; omega⟩
      else 0
    trans (∑ j : Fin m, ∑ l : Fin m, term (j, l))
    · refine Finset.sum_congr rfl fun j _ => ?_
      by_cases hj : j ∉ u.1
      · rw [dif_pos hj, Finset.mul_sum]
        refine Finset.sum_congr rfl fun l _ => ?_
        by_cases hlj : l ∉ insert j u.1
        · have hl : l ∉ u.1 := fun hlu => hlj (Finset.mem_insert_of_mem hlu)
          have hne : j ≠ l := fun h => hlj (h ▸ Finset.mem_insert_self j u.1)
          have hcond : j ∉ u.1 ∧ l ∉ u.1 ∧ j ≠ l := ⟨hj, hl, hne⟩
          simp only [term, dif_pos hlj, dif_pos hcond, pow_add]
          ring
        · have hnot : ¬ (j ∉ u.1 ∧ l ∉ u.1 ∧ j ≠ l) := by
            rintro ⟨_, hl, hne⟩
            exact hlj (by simp [hl, hne.symm])
          simp only [term, dif_neg hlj, dif_neg hnot, mul_zero]
      · rw [dif_neg hj]
        symm
        apply Finset.sum_eq_zero
        intro l _
        have hnot : ¬ (j ∉ u.1 ∧ l ∉ u.1 ∧ j ≠ l) := fun h => hj h.1
        simp only [term, dif_neg hnot]
    rw [← Fintype.sum_prod_type']
    have hneg : ∀ b : Fin m × Fin m, term b.swap = - term b := by
      rintro ⟨j, l⟩
      simp only [Prod.swap_prod_mk, term]
      by_cases h : j ∉ u.1 ∧ l ∉ u.1 ∧ j ≠ l
      · have h' : l ∉ u.1 ∧ j ∉ u.1 ∧ l ≠ j := ⟨h.2.1, h.1, h.2.2.symm⟩
        rw [dif_pos h', dif_pos h]
        have hset : insert j (insert l u.1) = insert l (insert j u.1) := Finset.insert_comm j l u.1
        have hexp :
            ((u.1.filter (· < l)).card + ((insert l u.1).filter (· < j)).card) % 2 ≠
            ((u.1.filter (· < j)).card + ((insert j u.1).filter (· < l)).card) % 2 := by
          rcases lt_or_gt_of_ne h.2.2 with hlt | hgt
          · have h1 : (insert l u.1).filter (· < j) = u.1.filter (· < j) := by
              rw [Finset.filter_insert, if_neg (not_lt.mpr (le_of_lt hlt))]
            have h2 : (insert j u.1).filter (· < l) = insert j (u.1.filter (· < l)) := by
              rw [Finset.filter_insert, if_pos hlt]
            have hjn : j ∉ u.1.filter (· < l) := fun hm => h.1 (Finset.mem_filter.mp hm).1
            rw [h1, h2, Finset.card_insert_of_notMem hjn]
            omega
          · have h1 : (insert l u.1).filter (· < j) = insert l (u.1.filter (· < j)) := by
              rw [Finset.filter_insert, if_pos hgt]
            have h2 : (insert j u.1).filter (· < l) = u.1.filter (· < l) := by
              rw [Finset.filter_insert, if_neg (not_lt.mpr (le_of_lt hgt))]
            have hln : l ∉ u.1.filter (· < j) := fun hm => h.2.1 (Finset.mem_filter.mp hm).1
            rw [h1, h2, Finset.card_insert_of_notMem hln]
            omega
        have hsign : ((-1 : A) ^ ((u.1.filter (· < l)).card + ((insert l u.1).filter (· < j)).card)) =
            - ((-1 : A) ^ ((u.1.filter (· < j)).card + ((insert j u.1).filter (· < l)).card)) := by
          rcases Nat.even_or_odd ((u.1.filter (· < j)).card + ((insert j u.1).filter (· < l)).card) with ⟨c, hc⟩ | ⟨c, hc⟩
          · have hodd : Odd ((u.1.filter (· < l)).card + ((insert l u.1).filter (· < j)).card) :=
              Nat.odd_iff.mpr (by omega)
            rw [hodd.neg_one_pow, (Even.neg_one_pow ⟨c, hc⟩)]
          · have heven : Even ((u.1.filter (· < l)).card + ((insert l u.1).filter (· < j)).card) :=
              Nat.even_iff.mpr (by omega)
            rw [heven.neg_one_pow, (Odd.neg_one_pow ⟨c, hc⟩), neg_neg]
        have hsub : (⟨insert j (insert l u.1), by
            rw [Finset.card_insert_of_notMem (by simp [h'.2.1, h'.2.2.symm]),
                Finset.card_insert_of_notMem h'.1]; have := u.2; omega⟩ : KoszulIndex m p) =
            ⟨insert l (insert j u.1), by
            rw [Finset.card_insert_of_notMem (by simp [h.2.1, h.2.2.symm]),
                Finset.card_insert_of_notMem h.1]; have := u.2; omega⟩ := Subtype.ext hset
        rw [hsign, mul_comm (a l) (a j), congr_arg α hsub]
        ring
      · have h' : ¬ (l ∉ u.1 ∧ j ∉ u.1 ∧ l ≠ j) := fun hm => h ⟨hm.2.1, hm.1, hm.2.2.symm⟩
        rw [dif_neg h', dif_neg h, neg_zero]
    have hsplit : ∑ b : Fin m × Fin m, term b =
        (∑ b ∈ Finset.univ.filter (fun p : Fin m × Fin m => p.1 < p.2), term b) +
        (∑ b ∈ Finset.univ.filter (fun p : Fin m × Fin m => p.2 < p.1), term b) +
        (∑ b ∈ Finset.univ.filter (fun p : Fin m × Fin m => p.1 = p.2), term b) := by
      rw [← Finset.sum_union, ← Finset.sum_union]
      · congr 1
        ext ⟨j, l⟩
        simp only [Finset.mem_univ, Finset.mem_union, Finset.mem_filter, true_and, true_iff]
        rcases lt_trichotomy j l with h | h | h
        · exact Or.inl (Or.inl h)
        · exact Or.inr h
        · exact Or.inl (Or.inr h)
      · rw [Finset.disjoint_left]
        rintro ⟨j, l⟩ h1 h2
        simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
        omega
      · rw [Finset.disjoint_left]
        rintro ⟨j, l⟩ h1 h2
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
        omega
    rw [hsplit]
    have hdiag : ∑ b ∈ Finset.univ.filter (fun p : Fin m × Fin m => p.1 = p.2), term b = 0 := by
      apply Finset.sum_eq_zero
      rintro ⟨j, l⟩ h
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at h
      simp [term, h]
    have hlower :
        ∑ b ∈ Finset.univ.filter (fun p : Fin m × Fin m => p.2 < p.1), term b =
        - ∑ b ∈ Finset.univ.filter (fun p : Fin m × Fin m => p.1 < p.2), term b := by
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_bij (fun b _ => b.swap) ?_ ?_ ?_ ?_
      · rintro ⟨j, l⟩ h; simpa using h
      · rintro ⟨j₁, l₁⟩ _ ⟨j₂, l₂⟩ _ h
        exact Prod.swap_injective h
      · rintro ⟨j, l⟩ h
        exact ⟨⟨l, j⟩, by simpa using h, rfl⟩
      · rintro ⟨j, l⟩ _
        exact (hneg (l, j)).symm ▸ by simp [Prod.swap]
    rw [hdiag, add_zero, hlower, add_neg_cancel]

/-- Index set for the degree-`p` term of the alternating Čech complex on `m` opens:
subsets `s ⊆ Fin m` of cardinality `p + 1` with `0 ≤ p`. -/
abbrev CechIndex (m : ℕ) (p : ℤ) : Type :=
  { s : Finset (Fin m) // 0 ≤ p ∧ (s.card : ℤ) = p + 1 }

/-- The product `∏ i ∈ s, a i` defining the intersection `⋂ i ∈ s, D(a i)`. -/
def cechProd {A : Type} [CommRing A] {m : ℕ} (a : Fin m → A) (s : Finset (Fin m)) : A :=
  ∏ i ∈ s, a i

/-- The localization `A_{∏ i ∈ s, a i}` corresponding to `⋂ i ∈ s, D(a i)`. -/
abbrev CechLoc {A : Type} [CommRing A] {m : ℕ} (a : Fin m → A) (s : Finset (Fin m)) : Type :=
  Localization.Away (cechProd a s)

/-- Canonical `A`-algebra restriction map `A_{a_s'} →ₐ[A] A_{a_s}` for `s' ⊆ s`. -/
noncomputable def cechRes {A : Type} [CommRing A] {m : ℕ} (a : Fin m → A)
    {s' s : Finset (Fin m)} (hs : s' ⊆ s) :
    CechLoc a s' →ₐ[A] CechLoc a s :=
  let hunit : IsUnit (algebraMap A (CechLoc a s) (cechProd a s')) := by
    have hu : IsUnit (algebraMap A (CechLoc a s) (cechProd a s)) :=
      IsLocalization.Away.algebraMap_isUnit (cechProd a s)
    have hdvd : cechProd a s' ∣ cechProd a s := by
      unfold cechProd
      rw [← Finset.prod_sdiff hs]
      exact dvd_mul_left _ _
    exact isUnit_of_dvd_unit (map_dvd (algebraMap A (CechLoc a s)) hdvd) hu
  { toRingHom := IsLocalization.Away.lift (cechProd a s') hunit
    commutes' := fun r => by simp }

/-- The `A`-linear differential `Č^p(a; A) →ₗ[A] Č^q(a; A)` when `p + 1 = q`. -/
noncomputable def cechDiffPosLin {A : Type} [CommRing A] {m : ℕ} (a : Fin m → A)
    {p q : ℤ} (_hpq : p + 1 = q) :
    (∀ s : CechIndex m p, CechLoc a s.1) →ₗ[A] (∀ s : CechIndex m q, CechLoc a s.1) where
  toFun := fun α s =>
    if hp : 0 ≤ p then
      ∑ j : Fin m,
        if hj : j ∈ s.1 then
          let s' : CechIndex m p :=
            ⟨s.1.erase j, hp, by rw [Finset.card_erase_of_mem hj]; have := s.2.2; omega⟩
          ((-1 : A) ^ (s.1.filter (· < j)).card) •
            (cechRes a (Finset.erase_subset j s.1) (α s'))
        else 0
    else 0
  map_add' := fun α β => by
    funext s
    by_cases hp : 0 ≤ p
    · simp only [dif_pos hp, Pi.add_apply, map_add, smul_add]
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j _ => ?_
      by_cases hj : j ∈ s.1
      · simp [dif_pos hj]
      · simp [dif_neg hj]
    · simp [dif_neg hp]
  map_smul' := fun r α => by
    funext s
    by_cases hp : 0 ≤ p
    · simp only [dif_pos hp, Pi.smul_apply, map_smul, RingHom.id_apply, Finset.smul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      by_cases hj : j ∈ s.1
      · simp only [dif_pos hj]
        exact smul_comm ((-1 : A) ^ (s.1.filter (· < j)).card) r _
      · simp [dif_neg hj]
    · simp [dif_neg hp]

/-- The `p`-th term of the alternating Čech cochain complex `Č^•(a; A)`. -/
noncomputable abbrev cechTerm (A : Type) [CommRing A] {m : ℕ} (a : Fin m → A) (p : ℤ) :
    ModuleCat.{0} A :=
  ModuleCat.of A (∀ s : CechIndex m p, CechLoc a s.1)

/-- The differential `Č^p(a; A) ⟶ Č^q(a; A)` when `p + 1 = q`. -/
noncomputable def cechDiffPos {A : Type} [CommRing A] {m : ℕ} (a : Fin m → A)
    {p q : ℤ} (hpq : p + 1 = q) : cechTerm A a p ⟶ cechTerm A a q :=
  ModuleCat.ofHom (cechDiffPosLin a hpq)

/-- The differential `d^{p, q}` of the alternating Čech complex `Č^•(a; A)`. -/
noncomputable def cechDiff {A : Type} [CommRing A] {m : ℕ} (a : Fin m → A)
    (p q : ℤ) : cechTerm A a p ⟶ cechTerm A a q :=
  if hpq : p + 1 = q then cechDiffPos a hpq else 0

/-- The alternating Čech cochain complex `Č^•(a₁, …, aₘ; A)`, concentrated in degrees `0, …, m - 1`. -/
noncomputable def cechComplex {A : Type} [CommRing A] {m : ℕ} (a : Fin m → A) :
    CochainComplex (ModuleCat.{0} A) ℤ where
  X := cechTerm A a
  d := cechDiff a
  shape := fun p q hpq => dif_neg hpq
  d_comp_d' := fun p q r hpq hqr => by
    have hpq' : p + 1 = q := hpq
    have hqr' : q + 1 = r := hqr
    dsimp only [cechDiff]
    rw [dif_pos hpq', dif_pos hqr']
    apply ModuleCat.hom_ext
    apply LinearMap.ext; intro α
    funext u
    change cechDiffPosLin a hqr' (cechDiffPosLin a hpq' α) u = 0
    dsimp only [cechDiffPosLin, LinearMap.coe_mk, AddHom.coe_mk]
    by_cases hq : 0 ≤ q
    · rw [dif_pos hq]
      by_cases hp : 0 ≤ p
      · have hcomp : ∀ (s₂ : Finset (Fin m)) (hs₂ : s₂ ⊆ u.1)
            (s₁ : Finset (Fin m)) (hs₁ : s₁ ⊆ s₂) (x : CechLoc a s₁),
            cechRes a hs₂ (cechRes a hs₁ x) = cechRes a (hs₁.trans hs₂) x := by
          intro s₂ hs₂ s₁ hs₁ x
          have hhom : ((cechRes a hs₂).comp (cechRes a hs₁)) = cechRes a (hs₁.trans hs₂) := by
            apply IsLocalization.algHom_ext (Submonoid.powers (cechProd a s₁))
            ext
          exact AlgHom.congr_fun hhom x
        let term : Fin m × Fin m → CechLoc a u.1 := fun b =>
          if h : b.1 ∈ u.1 ∧ b.2 ∈ u.1 ∧ b.1 ≠ b.2 then
            ((-1 : A) ^ ((u.1.filter (· < b.1)).card + ((u.1.erase b.1).filter (· < b.2)).card)) •
              (cechRes a ((Finset.erase_subset b.2 _).trans (Finset.erase_subset b.1 u.1))
                (α ⟨(u.1.erase b.1).erase b.2, hp, by
                  rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨h.2.2.symm, h.2.1⟩),
                      Finset.card_erase_of_mem h.1]; have := u.2.2; omega⟩))
          else 0
        trans (∑ j : Fin m, ∑ l : Fin m, term (j, l))
        · refine Finset.sum_congr rfl fun j _ => ?_
          by_cases hj : j ∈ u.1
          · rw [dif_pos hj, dif_pos hp, map_sum, Finset.smul_sum]
            refine Finset.sum_congr rfl fun l _ => ?_
            by_cases hl : l ∈ u.1.erase j
            · have hl' : l ∈ u.1 := (Finset.mem_erase.mp hl).2
              have hne : j ≠ l := (Finset.mem_erase.mp hl).1.symm
              have hcond : j ∈ u.1 ∧ l ∈ u.1 ∧ j ≠ l := ⟨hj, hl', hne⟩
              simp only [term, dif_pos hl, dif_pos hcond, map_smul, smul_smul, ← pow_add]
              rw [hcomp]
            · have hnot : ¬ (j ∈ u.1 ∧ l ∈ u.1 ∧ j ≠ l) := by
                rintro ⟨_, hlu, hne⟩
                exact hl (Finset.mem_erase.mpr ⟨hne.symm, hlu⟩)
              simp only [term, dif_neg hl, dif_neg hnot, map_zero, smul_zero]
          · rw [dif_neg hj]
            symm
            apply Finset.sum_eq_zero
            intro l _
            have hnot : ¬ (j ∈ u.1 ∧ l ∈ u.1 ∧ j ≠ l) := fun h => hj h.1
            simp only [term, dif_neg hnot]
        rw [← Fintype.sum_prod_type']
        have hneg : ∀ b : Fin m × Fin m, term b.swap = - term b := by
          rintro ⟨j, l⟩
          simp only [Prod.swap_prod_mk, term]
          by_cases h : j ∈ u.1 ∧ l ∈ u.1 ∧ j ≠ l
          · have h' : l ∈ u.1 ∧ j ∈ u.1 ∧ l ≠ j := ⟨h.2.1, h.1, h.2.2.symm⟩
            rw [dif_pos h', dif_pos h]
            have hset : (u.1.erase l).erase j = (u.1.erase j).erase l := by
              ext x; simp only [Finset.mem_erase]; tauto
            have hexp :
                ((u.1.filter (· < l)).card + ((u.1.erase l).filter (· < j)).card) % 2 ≠
                ((u.1.filter (· < j)).card + ((u.1.erase j).filter (· < l)).card) % 2 := by
              rcases lt_or_gt_of_ne h.2.2 with hlt | hgt
              · have h1 : (u.1.erase l).filter (· < j) = u.1.filter (· < j) := by
                  rw [Finset.filter_erase, Finset.erase_eq_of_notMem (by simp [not_lt.mpr (le_of_lt hlt)])]
                have h2 : (u.1.erase j).filter (· < l) = (u.1.filter (· < l)).erase j :=
                  Finset.filter_erase _ _ _
                have hjmem : j ∈ u.1.filter (· < l) := Finset.mem_filter.mpr ⟨h.1, hlt⟩
                rw [h1, h2, Finset.card_erase_of_mem hjmem]
                have hpos : 0 < (u.1.filter (· < l)).card := Finset.card_pos.mpr ⟨j, hjmem⟩
                omega
              · have h1 : (u.1.erase l).filter (· < j) = (u.1.filter (· < j)).erase l :=
                  Finset.filter_erase _ _ _
                have h2 : (u.1.erase j).filter (· < l) = u.1.filter (· < l) := by
                  rw [Finset.filter_erase, Finset.erase_eq_of_notMem (by simp [not_lt.mpr (le_of_lt hgt)])]
                have hlmem : l ∈ u.1.filter (· < j) := Finset.mem_filter.mpr ⟨h.2.1, hgt⟩
                rw [h1, h2, Finset.card_erase_of_mem hlmem]
                have hpos : 0 < (u.1.filter (· < j)).card := Finset.card_pos.mpr ⟨l, hlmem⟩
                omega
            have hsign : ((-1 : A) ^ ((u.1.filter (· < l)).card + ((u.1.erase l).filter (· < j)).card)) =
                - ((-1 : A) ^ ((u.1.filter (· < j)).card + ((u.1.erase j).filter (· < l)).card)) := by
              rcases Nat.even_or_odd ((u.1.filter (· < j)).card + ((u.1.erase j).filter (· < l)).card) with ⟨c, hc⟩ | ⟨c, hc⟩
              · have hodd' : Odd ((u.1.filter (· < l)).card + ((u.1.erase l).filter (· < j)).card) :=
                  Nat.odd_iff.mpr (by omega)
                rw [hodd'.neg_one_pow, (Even.neg_one_pow ⟨c, hc⟩)]
              · have heven : Even ((u.1.filter (· < l)).card + ((u.1.erase l).filter (· < j)).card) :=
                  Nat.even_iff.mpr (by omega)
                rw [heven.neg_one_pow, (Odd.neg_one_pow ⟨c, hc⟩), neg_neg]
            have hres_eq : ∀ {s₁ s₂ : CechIndex m p} (_h : s₁ = s₂)
                (h₁ : s₁.1 ⊆ u.1) (h₂ : s₂.1 ⊆ u.1),
                cechRes a h₁ (α s₁) = cechRes a h₂ (α s₂) := by
              rintro s₁ _ rfl h₁ h₂; rfl
            have hsub : (⟨(u.1.erase l).erase j, hp, by
                rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨h'.2.2.symm, h'.2.1⟩),
                    Finset.card_erase_of_mem h'.1]; have := u.2.2; omega⟩ : CechIndex m p) =
                ⟨(u.1.erase j).erase l, hp, by
                rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨h.2.2.symm, h.2.1⟩),
                    Finset.card_erase_of_mem h.1]; have := u.2.2; omega⟩ := Subtype.ext hset
            rw [hsign, hres_eq hsub _ _, neg_smul]
          · have h' : ¬ (l ∈ u.1 ∧ j ∈ u.1 ∧ l ≠ j) := fun hm => h ⟨hm.2.1, hm.1, hm.2.2.symm⟩
            rw [dif_neg h', dif_neg h, neg_zero]
        have hsplit : ∑ b : Fin m × Fin m, term b =
            (∑ b ∈ Finset.univ.filter (fun p : Fin m × Fin m => p.1 < p.2), term b) +
            (∑ b ∈ Finset.univ.filter (fun p : Fin m × Fin m => p.2 < p.1), term b) +
            (∑ b ∈ Finset.univ.filter (fun p : Fin m × Fin m => p.1 = p.2), term b) := by
          rw [← Finset.sum_union, ← Finset.sum_union]
          · congr 1
            ext ⟨j, l⟩
            simp only [Finset.mem_univ, Finset.mem_union, Finset.mem_filter, true_and, true_iff]
            rcases lt_trichotomy j l with h | h | h
            · exact Or.inl (Or.inl h)
            · exact Or.inr h
            · exact Or.inl (Or.inr h)
          · rw [Finset.disjoint_left]
            rintro ⟨j, l⟩ h1 h2
            simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
            omega
          · rw [Finset.disjoint_left]
            rintro ⟨j, l⟩ h1 h2
            simp only [Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
            omega
        rw [hsplit]
        have hdiag : ∑ b ∈ Finset.univ.filter (fun p : Fin m × Fin m => p.1 = p.2), term b = 0 := by
          apply Finset.sum_eq_zero
          rintro ⟨j, l⟩ h
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at h
          simp [term, h]
        have hlower :
            ∑ b ∈ Finset.univ.filter (fun p : Fin m × Fin m => p.2 < p.1), term b =
            - ∑ b ∈ Finset.univ.filter (fun p : Fin m × Fin m => p.1 < p.2), term b := by
          rw [← Finset.sum_neg_distrib]
          refine Finset.sum_bij (fun b _ => b.swap) ?_ ?_ ?_ ?_
          · rintro ⟨j, l⟩ h; simpa using h
          · rintro ⟨j₁, l₁⟩ _ ⟨j₂, l₂⟩ _ h
            exact Prod.swap_injective h
          · rintro ⟨j, l⟩ h
            exact ⟨⟨l, j⟩, by simpa using h, rfl⟩
          · rintro ⟨j, l⟩ _
            exact (hneg (l, j)).symm ▸ by simp [Prod.swap]
        rw [hdiag, add_zero, hlower, add_neg_cancel]
      · refine Finset.sum_eq_zero fun j _ => ?_
        by_cases hj : j ∈ u.1
        · simp [dif_pos hj, dif_neg hp]
        · simp [dif_neg hj]
    · rw [dif_neg hq]

/-- The canonical augmentation map `A[0] ⟶ Č^•(a; A)`. -/
noncomputable def cechUnit {A : Type} [CommRing A] {m : ℕ} (a : Fin m → A) :
    (CochainComplex.singleFunctor (ModuleCat.{0} A) 0).obj (ModuleCat.of A A) ⟶ cechComplex a where
  f p :=
    if hp : p = 0 then
      (HomologicalComplex.singleObjXIsoOfEq (ComplexShape.up ℤ) 0 (ModuleCat.of A A) p hp).hom ≫
        ModuleCat.ofHom
          { toFun := fun x s => algebraMap A (CechLoc a s.1) x
            map_add' := fun x y => by funext s; simp [map_add]
            map_smul' := fun r x => by funext s; simp [Algebra.smul_def] }
    else 0
  comm' := fun p q hpq => by
    have _ : p + 1 = q := hpq
    by_cases hp : p = 0
    · subst hp
      have hq : q = 1 := by omega
      subst hq
      rw [dif_pos rfl, dif_neg (by omega), comp_zero]
      apply ModuleCat.hom_ext
      apply LinearMap.ext; intro x
      funext s
      change cechDiffPosLin a (by omega : (0 : ℤ) + 1 = 1)
        (fun s' => algebraMap A (CechLoc a s'.1)
          ((HomologicalComplex.singleObjXIsoOfEq (ComplexShape.up ℤ) 0 (ModuleCat.of A A) 0 rfl).hom x)) s = 0
      dsimp only [cechDiffPosLin, LinearMap.coe_mk, AddHom.coe_mk]
      rw [dif_pos le_rfl]
      have hcard : s.1.card = 2 := by have := s.2.2; omega
      obtain ⟨j, l, hjl, hs⟩ := Finset.card_eq_two.mp hcard
      have hres_alg : ∀ (s' : Finset (Fin m)) (hs' : s' ⊆ s.1) (y : A),
          cechRes a hs' (algebraMap A (CechLoc a s') y) = algebraMap A (CechLoc a s.1) y :=
        fun s' hs' y => (cechRes a hs').commutes y
      let y := (HomologicalComplex.singleObjXIsoOfEq (ComplexShape.up ℤ) 0 (ModuleCat.of A A) 0 rfl).hom x
      rw [← Finset.sum_subset (Finset.subset_univ ({j, l} : Finset (Fin m)))
        (fun i _ hi => dif_neg (by rw [hs]; exact hi))]
      rw [Finset.sum_pair hjl, dif_pos (hs ▸ by simp), dif_pos (hs ▸ by simp),
        hres_alg, hres_alg]
      rcases lt_or_gt_of_ne hjl with hlt | hgt
      · have h1 : s.1.filter (· < j) = ∅ := by ext i; simp [hs]; rintro (rfl | rfl) <;> omega
        have h2 : s.1.filter (· < l) = {j} := by
          ext i; simp [hs]; constructor
          · rintro ⟨rfl | rfl, hi⟩ <;> [rfl; omega]
          · rintro rfl; exact ⟨Or.inl rfl, hlt⟩
        rw [h1, h2, Finset.card_empty, Finset.card_singleton, pow_zero, pow_one,
          one_smul, neg_smul, one_smul, add_neg_cancel]
      · have h1 : s.1.filter (· < l) = ∅ := by ext i; simp [hs]; rintro (rfl | rfl) <;> omega
        have h2 : s.1.filter (· < j) = {l} := by
          ext i; simp [hs]; constructor
          · rintro ⟨rfl | rfl, hi⟩ <;> [omega; rfl]
          · rintro rfl; exact ⟨Or.inr rfl, hgt⟩
        rw [h1, h2, Finset.card_empty, Finset.card_singleton, pow_zero, pow_one,
          one_smul, neg_smul, one_smul, neg_add_cancel]
    · rw [dif_neg hp, zero_comp]
      by_cases hq : q = 0
      · subst hq
        have hzero : IsZero (((CochainComplex.singleFunctor (ModuleCat.{0} A) 0).obj
            (ModuleCat.of A A)).X p) :=
          HomologicalComplex.isZero_single_obj_X (ComplexShape.up ℤ) 0 (ModuleCat.of A A) p hp
        rw [hzero.eq_of_src (((CochainComplex.singleFunctor (ModuleCat.{0} A) 0).obj
          (ModuleCat.of A A)).d p 0) 0, zero_comp]
      · rw [dif_neg hq, comp_zero]

/-- The subalgebra `H^0(Č^•(a; A)) = ker(d^{0,1})` of compatible families on `{D(aᵢ)}`. -/
noncomputable def cechH0Subalgebra {A : Type} [CommRing A] {m : ℕ} (a : Fin m → A) :
    Subalgebra A (∀ s : CechIndex m 0, CechLoc a s.1) where
  carrier := { α | cechDiffPosLin a (by omega : (0 : ℤ) + 1 = 1) α = 0 }
  mul_mem' := by
    intro α β hα hβ
    funext s
    have hαs := congr_fun hα s
    have hβs := congr_fun hβ s
    dsimp only [cechDiffPosLin, LinearMap.coe_mk, AddHom.coe_mk, Pi.zero_apply] at hαs hβs ⊢
    rw [dif_pos le_rfl] at hαs hβs ⊢
    have hcard : s.1.card = 2 := by have := s.2.2; omega
    obtain ⟨j, l, hjl, hs⟩ := Finset.card_eq_two.mp hcard
    have hpair : ∀ (γ : ∀ s' : CechIndex m 0, CechLoc a s'.1),
        (∑ i : Fin m, if hi : i ∈ s.1 then
          ((-1 : A) ^ (s.1.filter (· < i)).card) •
            cechRes a (Finset.erase_subset i s.1)
              (γ ⟨s.1.erase i, le_rfl, by rw [Finset.card_erase_of_mem hi]; have := s.2.2; omega⟩)
          else 0) = 0 ↔
        cechRes a (Finset.erase_subset j s.1)
          (γ ⟨s.1.erase j, le_rfl, by rw [Finset.card_erase_of_mem (hs ▸ by simp)]; have := s.2.2; omega⟩) =
        cechRes a (Finset.erase_subset l s.1)
          (γ ⟨s.1.erase l, le_rfl, by rw [Finset.card_erase_of_mem (hs ▸ by simp)]; have := s.2.2; omega⟩) := by
      intro γ
      rw [← Finset.sum_subset (Finset.subset_univ ({j, l} : Finset (Fin m)))
        (fun i _ hi => dif_neg (by rw [hs]; exact hi))]
      rw [Finset.sum_pair hjl, dif_pos (hs ▸ by simp), dif_pos (hs ▸ by simp)]
      rcases lt_or_gt_of_ne hjl with hlt | hgt
      · have h1 : s.1.filter (· < j) = ∅ := by ext i; simp [hs]; rintro (rfl | rfl) <;> omega
        have h2 : s.1.filter (· < l) = {j} := by
          ext i; simp [hs]; constructor
          · rintro ⟨rfl | rfl, hi⟩ <;> [rfl; omega]
          · rintro rfl; exact ⟨Or.inl rfl, hlt⟩
        rw [h1, h2, Finset.card_empty, Finset.card_singleton, pow_zero, pow_one,
          one_smul, neg_smul, one_smul, add_neg_eq_zero]
      · have h1 : s.1.filter (· < l) = ∅ := by ext i; simp [hs]; rintro (rfl | rfl) <;> omega
        have h2 : s.1.filter (· < j) = {l} := by
          ext i; simp [hs]; constructor
          · rintro ⟨rfl | rfl, hi⟩ <;> [omega; rfl]
          · rintro rfl; exact ⟨Or.inr rfl, hgt⟩
        rw [h1, h2, Finset.card_empty, Finset.card_singleton, pow_zero, pow_one,
          one_smul, neg_smul, one_smul, neg_add_eq_zero, eq_comm]
    rw [hpair] at hαs hβs ⊢
    simp only [Pi.mul_apply, map_mul, hαs, hβs]
  zero_mem' := map_zero (cechDiffPosLin a (by omega : (0 : ℤ) + 1 = 1))
  add_mem' := fun {α β} hα hβ => by
    change cechDiffPosLin a (by omega : (0 : ℤ) + 1 = 1) (α + β) = 0
    rw [map_add, hα, hβ, add_zero]
  algebraMap_mem' := fun r => by
    funext s
    dsimp only [cechDiffPosLin, LinearMap.coe_mk, AddHom.coe_mk, Pi.zero_apply]
    rw [dif_pos le_rfl]
    have hcard : s.1.card = 2 := by have := s.2.2; omega
    obtain ⟨j, l, hjl, hs⟩ := Finset.card_eq_two.mp hcard
    have hres_alg : ∀ (s' : Finset (Fin m)) (hs' : s' ⊆ s.1),
        cechRes a hs' (algebraMap A (CechLoc a s') r) = algebraMap A (CechLoc a s.1) r :=
      fun s' hs' => (cechRes a hs').commutes r
    rw [← Finset.sum_subset (Finset.subset_univ ({j, l} : Finset (Fin m)))
      (fun i _ hi => dif_neg (by rw [hs]; exact hi))]
    rw [Finset.sum_pair hjl, dif_pos (hs ▸ by simp), dif_pos (hs ▸ by simp)]
    change ((-1 : A) ^ (s.1.filter (· < j)).card) •
      cechRes a (Finset.erase_subset j s.1) (algebraMap A _ r) +
      ((-1 : A) ^ (s.1.filter (· < l)).card) •
      cechRes a (Finset.erase_subset l s.1) (algebraMap A _ r) = 0
    rw [hres_alg, hres_alg]
    rcases lt_or_gt_of_ne hjl with hlt | hgt
    · have h1 : s.1.filter (· < j) = ∅ := by ext i; simp [hs]; rintro (rfl | rfl) <;> omega
      have h2 : s.1.filter (· < l) = {j} := by
        ext i; simp [hs]; constructor
        · rintro ⟨rfl | rfl, hi⟩ <;> [rfl; omega]
        · rintro rfl; exact ⟨Or.inl rfl, hlt⟩
      rw [h1, h2, Finset.card_empty, Finset.card_singleton, pow_zero, pow_one,
        one_smul, neg_smul, one_smul, add_neg_cancel]
    · have h1 : s.1.filter (· < l) = ∅ := by ext i; simp [hs]; rintro (rfl | rfl) <;> omega
      have h2 : s.1.filter (· < j) = {l} := by
        ext i; simp [hs]; constructor
        · rintro ⟨rfl | rfl, hi⟩ <;> [omega; rfl]
        · rintro rfl; exact ⟨Or.inr rfl, hgt⟩
      rw [h1, h2, Finset.card_empty, Finset.card_singleton, pow_zero, pow_one,
        one_smul, neg_smul, one_smul, neg_add_cancel]

/-- Main theorem (MathOverflow 467335):
1. Any quasicompact open `U` of an affine scheme `Spec A` is a finite union of distinguished
   opens `D(a₁) ∪ … ∪ D(aₘ)`.
2. The Koszul complex `K(a₁, …, aₘ)` has support `X \ U`, and for any classical `A`-algebra
   `φ : A →+* R`, `Spec φ` factors through `U` iff `K(φ ∘ a)` is acyclic.
3. The Čech complex `B = Č^•(a; A)` lies in the right orthogonal complement `K(a)^⊥` in `D(A)`,
   `A[0] ⟶ B` localizes to a quasi-isomorphism on `U`, and `H^0(B) ≅ Γ(Spec A, U)`.
4. In the punctured affine plane `U = 𝔸²_ℂ \ {(0, 0)} ⊆ Spec ℂ[x, y]`, `π₀(B) ≅ ℂ[x, y]`
   and `π₋₁(B) ≠ 0`, yet `U` is not affine and not isomorphic to `Spec(π₀ B)`, so `Spec_nc(B)`
   cannot be isomorphic to `U` in any nonconnective spectral scheme category compatible with
   classical scheme truncation. -/
theorem main :
    (∀ (A : Type) [CommRing A] (U : (Scheme.Spec.obj (.op (CommRingCat.of A))).Opens),
      IsCompact (U : Set (Scheme.Spec.obj (.op (CommRingCat.of A)))) →
      ∃ (m : ℕ) (a : Fin m → A),
        U = ⨆ i : Fin m, PrimeSpectrum.basicOpen (a i)) ∧
    (∀ (A : Type) [CommRing A] (m : ℕ) (a : Fin m → A),
      (∀ p : PrimeSpectrum A,
        (koszulComplex (fun i => algebraMap A (Localization.AtPrime p.asIdeal) (a i))).Acyclic ↔
        p ∈ ⨆ i : Fin m, PrimeSpectrum.basicOpen (a i)) ∧
      (∀ (R : Type) [CommRing R] (φ : A →+* R),
        (∀ q : PrimeSpectrum R, PrimeSpectrum.comap φ q ∈ ⨆ i : Fin m, PrimeSpectrum.basicOpen (a i)) ↔
        (koszulComplex (φ ∘ a)).Acyclic)) ∧
    (∀ (A : Type) [CommRing A] (m : ℕ) (a : Fin m → A),
      letI := HasDerivedCategory.standard (ModuleCat.{0} A)
      let X := Scheme.Spec.obj (.op (CommRingCat.of A))
      let U : X.Opens := ⨆ i : Fin m, PrimeSpectrum.basicOpen (a i)
      (∀ n : ℤ, Subsingleton
        (DerivedCategory.Q.obj (koszulComplex a) ⟶ (DerivedCategory.Q.obj (cechComplex a))⟦n⟧)) ∧
      (∀ p : PrimeSpectrum A,
        p ∈ (⨆ i : Fin m, PrimeSpectrum.basicOpen (a i)) →
        QuasiIso (cechUnit (fun i => algebraMap A (Localization.AtPrime p.asIdeal) (a i)))) ∧
      (∃ e : cechH0Subalgebra a ≃+* Γ(X, U),
        ∀ r : A, e (algebraMap A _ r) =
          X.presheaf.map (homOfLE le_top).op ((Scheme.ΓSpecIso (CommRingCat.of A)).inv r)) ∧
      Nonempty (ModuleCat.of A (cechH0Subalgebra a) ≅ (cechComplex a).homology 0)) ∧
    (let A := MvPolynomial (Fin 2) ℂ
     let X := Scheme.Spec.obj (.op (CommRingCat.of A))
     let a : Fin 2 → A := ![MvPolynomial.X 0, MvPolynomial.X 1]
     let U : X.Opens := ⨆ i : Fin 2, PrimeSpectrum.basicOpen (a i)
     IsCompact (U : Set X) ∧
     Function.Bijective (algebraMap A (cechH0Subalgebra a)) ∧
     Nontrivial ((cechComplex a).homology 1) ∧
     ¬ IsAffine U.toScheme ∧
     IsEmpty (U.toScheme ≅ Scheme.Spec.obj (.op (CommRingCat.of (cechH0Subalgebra a)))) ∧
     ∀ (NCSch : Type 1) [Category.{0} NCSch] (t₀ : NCSch ⥤ Scheme.{0})
       (specB clU : NCSch),
       Nonempty (t₀.obj specB ≅ Scheme.Spec.obj (.op (CommRingCat.of (cechH0Subalgebra a)))) →
       Nonempty (t₀.obj clU ≅ U.toScheme) →
       IsEmpty (specB ≅ clU)) := by
  sorry

end OMA.S_mo_467335
