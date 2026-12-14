import OMAStatements.S_mo_467335
import Mathlib.Algebra.Homology.ShortComplex.ModuleCat
import Mathlib.Algebra.Homology.Homotopy
import Mathlib.Algebra.Homology.DerivedCategory.FullyFaithful
import Mathlib.Topology.Sheaves.SheafCondition.UniqueGluing
import Mathlib.RingTheory.LocalRing.Basic
import Mathlib.Algebra.Homology.HomologicalComplexAbelian
import Mathlib.Algebra.Homology.QuasiIso
import Mathlib.Algebra.MvPolynomial.CommRing

/-!
# Proof of `mo-467335`: Quasicompact quasiaffine classical schemes are nonconnectively-affine

* Part 1: Every quasicompact open of `Spec A` is a finite union of basic opens via
  `PrimeSpectrum.isCompact_isOpen_iff`.
* Part 2: An explicit Koszul homotopy `d ∘ h_c + h_c ∘ d = (∑ j, c j * a j) • id` shows that
  `K^•(a)` is contractible (hence acyclic) whenever `(a₁, …, aₘ) = ⊤`, and `ExactAt 0` gives
  the converse; this proves both the support characterization at `A_p` and the functor-of-points
  characterization over any `A`-algebra `R`.
* Part 3: Using the same Koszul homotopy with `c = eᵢ`, `aᵢ • id = 0` on `K^•(a)` in `D(A)`.
  By downward induction on the stupid truncation of `Č^•(a; A)` (concentrated in `[0, m - 1]`)
  and finite decomposition of each term into localizations `A_{a_s}` (`s ≠ ∅`), `Č^•(a; A)` lies
  in `K^•(a)^⊥`. On `U` (`aᵢ` invertible), an explicit contracting homotopy of the augmented Čech
  complex proves `cechUnit` is a homotopy equivalence (hence quasi-isomorphism). Unique gluing
  on `Spec.structureSheaf` identifies `cechH0Subalgebra a` with `Γ(Spec A, U)` and `H^0`.
* Part 4: For `A = ℂ[X₀, X₁]`, monomial coefficient comparison proves `A ≃+* cechH0Subalgebra a`
  and `1 / (X₀ X₁) ∉ range d^{0,1}`, giving `H^1(B) ≠ 0`. Naturality of `toSpecΓ` for
  `U.ι : U.toScheme ⟶ Spec A` forces `U.ι` to be an isomorphism if `U.toScheme` were affine,
  contradicting `(X₀, X₁) ∉ U`. Hence `U` is not affine and `Spec_nc(B) ≇ U`.
-/

namespace MO467335

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated AlgebraicGeometry
  TopologicalSpace Opposite
open OMA.S_mo_467335

/-! ### Part 1: Quasicompact open subsets of `Spec A` -/

lemma part1 :
    ∀ (A : Type) [CommRing A] (U : (Scheme.Spec.obj (.op (CommRingCat.of A))).Opens),
      IsCompact (U : Set (Scheme.Spec.obj (.op (CommRingCat.of A)))) →
      ∃ (m : ℕ) (a : Fin m → A),
        U = ⨆ i : Fin m, PrimeSpectrum.basicOpen (a i) := by
  intro A _ U hU
  obtain ⟨t, ht⟩ := (PrimeSpectrum.isCompact_isOpen_iff (R := A)).mp ⟨hU, U.isOpen⟩
  refine ⟨t.card, fun i => (t.equivFin.symm i).1, ?_⟩
  apply TopologicalSpace.Opens.ext
  have hset : (U : Set (Scheme.Spec.obj (.op (CommRingCat.of A)))) =
      ((⨆ i : Fin t.card, PrimeSpectrum.basicOpen (t.equivFin.symm i).1 :
        TopologicalSpace.Opens (PrimeSpectrum A)) : Set (PrimeSpectrum A)) := by
    rw [← ht]
    ext p
    simp only [TopologicalSpace.Opens.coe_iSup, Set.mem_iUnion, SetLike.mem_coe,
      PrimeSpectrum.mem_basicOpen, Set.mem_compl_iff, PrimeSpectrum.mem_zeroLocus,
      Set.subset_def, not_forall]
    constructor
    · rintro ⟨x, hxt, hxp⟩
      exact ⟨t.equivFin ⟨x, hxt⟩, by simpa using hxp⟩
    · rintro ⟨i, hi⟩
      exact ⟨(t.equivFin.symm i).1, (t.equivFin.symm i).2, hi⟩
  exact hset

/-! ### Part 2: Koszul homotopy, support `X \ U`, and functor of points -/

noncomputable def koszulHomotopyMap {A : Type} [CommRing A] {m : ℕ}
    (_a c : Fin m → A) (p q : ℤ) : koszulTerm A m p ⟶ koszulTerm A m q :=
  if hpq : q + 1 = p then
    ModuleCat.ofHom
      { toFun := fun β v => ∑ j : Fin m,
          if hj : j ∈ v.1 then
            ((-1 : A) ^ (v.1.filter (· < j)).card) * c j *
              β ⟨v.1.erase j, by
                have hv : (v.1.card : ℤ) = -q := v.2
                have hpos : 1 ≤ v.1.card := Finset.card_pos.mpr ⟨j, hj⟩
                rw [Finset.card_erase_of_mem hj, Nat.cast_sub hpos]; omega⟩
          else 0
        map_add' := fun α β => by
          funext v
          simp only [Pi.add_apply]
          rw [← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun j _ => ?_
          by_cases hj : j ∈ v.1
          · simp only [dif_pos hj]; ring
          · simp only [dif_neg hj, add_zero]
        map_smul' := fun r β => by
          funext v
          simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
          refine Finset.sum_congr rfl fun j _ => ?_
          by_cases hj : j ∈ v.1
          · simp only [dif_pos hj]; ring
          · simp only [dif_neg hj, mul_zero] }
  else 0

noncomputable def koszulHomotopy {A : Type} [CommRing A] {m : ℕ}
    (a c : Fin m → A) :
    Homotopy ((∑ j : Fin m, c j * a j) • 𝟙 (koszulComplex a)) 0 where
  hom := koszulHomotopyMap a c
  zero i j hij := by
    dsimp only [koszulHomotopyMap]
    exact dif_neg hij
  comm p := by
    have hd1 := dNext_eq (C := koszulComplex a) (D := koszulComplex a)
      (koszulHomotopyMap a c) (by rfl : (ComplexShape.up ℤ).Rel p (p + 1))
    have hp1 := prevD_eq (C := koszulComplex a) (D := koszulComplex a)
      (koszulHomotopyMap a c) (by simp : (ComplexShape.up ℤ).Rel (p - 1) p)
    rw [hd1, hp1]
    apply ModuleCat.hom_ext
    apply LinearMap.ext; intro α
    funext u
    have hu2 : (u.1.card : ℤ) = -p := u.2
    dsimp only [HomologicalComplex.zero_f]
    rw [add_zero]
    change (∑ j : Fin m, c j * a j) * α u =
      koszulHomotopyMap a c (p + 1) p ((koszulComplex a).d p (p + 1) α) u +
      (koszulComplex a).d (p - 1) p (koszulHomotopyMap a c p (p - 1) α) u
    have hmap1 : koszulHomotopyMap a c (p + 1) p ((koszulComplex a).d p (p + 1) α) u =
        ∑ k : Fin m,
          if hk : k ∈ u.1 then
            ((-1 : A) ^ (u.1.filter (· < k)).card) * c k *
              ∑ j : Fin m,
                if hj : j ∉ u.1.erase k then
                  ((-1 : A) ^ ((u.1.erase k).filter (· < j)).card) * a j *
                    α ⟨insert j (u.1.erase k), by
                      have hpos : 1 ≤ u.1.card := Finset.card_pos.mpr ⟨k, hk⟩
                      rw [Finset.card_insert_of_notMem hj, Finset.card_erase_of_mem hk, Nat.cast_add,
                        Nat.cast_one, Nat.cast_sub hpos]; omega⟩
                else 0
          else 0 := by
      dsimp only [koszulComplex, koszulDiff, koszulHomotopyMap]
      rw [dif_pos (by omega : p + 1 = p + 1), dif_pos (by omega : p + 1 = p + 1)]
      rfl
    have hmap2 : (koszulComplex a).d (p - 1) p (koszulHomotopyMap a c p (p - 1) α) u =
        ∑ j : Fin m,
          if hj : j ∉ u.1 then
            ((-1 : A) ^ (u.1.filter (· < j)).card) * a j *
              ∑ k : Fin m,
                if hk : k ∈ insert j u.1 then
                  ((-1 : A) ^ ((insert j u.1).filter (· < k)).card) * c k *
                    α ⟨(insert j u.1).erase k, by
                      have hpos : 1 ≤ (insert j u.1).card := Finset.card_pos.mpr ⟨k, hk⟩
                      rw [Finset.card_erase_of_mem hk, Nat.cast_sub hpos, Finset.card_insert_of_notMem hj]; omega⟩
                else 0
          else 0 := by
      dsimp only [koszulComplex, koszulDiff, koszulHomotopyMap]
      rw [dif_pos (by omega : (p - 1) + 1 = p), dif_pos (by omega : (p - 1) + 1 = p)]
      rfl
    rw [hmap1, hmap2]
    let term1 : Fin m × Fin m → A := fun b =>
      if h : b.1 ∈ u.1 ∧ b.2 ∉ u.1.erase b.1 then
        ((-1 : A) ^ ((u.1.filter (· < b.1)).card + ((u.1.erase b.1).filter (· < b.2)).card)) *
          (c b.1 * a b.2) *
          α ⟨insert b.2 (u.1.erase b.1), by
            have hpos : 1 ≤ u.1.card := Finset.card_pos.mpr ⟨b.1, h.1⟩
            rw [Finset.card_insert_of_notMem h.2, Finset.card_erase_of_mem h.1, Nat.cast_add,
              Nat.cast_one, Nat.cast_sub hpos]; omega⟩
      else 0
    let term2 : Fin m × Fin m → A := fun b =>
      if h : b.2 ∉ u.1 ∧ b.1 ∈ insert b.2 u.1 then
        ((-1 : A) ^ ((u.1.filter (· < b.2)).card + ((insert b.2 u.1).filter (· < b.1)).card)) *
          (a b.2 * c b.1) *
          α ⟨(insert b.2 u.1).erase b.1, by
            have hpos : 1 ≤ (insert b.2 u.1).card := Finset.card_pos.mpr ⟨b.1, h.2⟩
            rw [Finset.card_erase_of_mem h.2, Nat.cast_sub hpos, Finset.card_insert_of_notMem h.1]; omega⟩
      else 0
    have hs1 : (∑ k : Fin m,
        if hk : k ∈ u.1 then
          ((-1 : A) ^ (u.1.filter (· < k)).card) * c k *
            ∑ j : Fin m,
              if hj : j ∉ u.1.erase k then
                ((-1 : A) ^ ((u.1.erase k).filter (· < j)).card) * a j *
                  α ⟨insert j (u.1.erase k), by
                    have hpos : 1 ≤ u.1.card := Finset.card_pos.mpr ⟨k, hk⟩
                    rw [Finset.card_insert_of_notMem hj, Finset.card_erase_of_mem hk, Nat.cast_add,
                      Nat.cast_one, Nat.cast_sub hpos]; omega⟩
              else 0
        else 0) = ∑ k : Fin m, ∑ j : Fin m, term1 (k, j) := by
      refine Finset.sum_congr rfl fun k _ => ?_
      by_cases hk : k ∈ u.1
      · rw [dif_pos hk, Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ => ?_
        by_cases hj : j ∉ u.1.erase k
        · simp only [term1, dif_pos hj, dif_pos (And.intro hk hj), pow_add]; ring
        · rw [dif_neg hj, mul_zero]; simp only [term1]; rw [dif_neg (fun h => hj h.2)]
      · rw [dif_neg hk]
        symm
        exact Finset.sum_eq_zero fun j _ => dif_neg (fun h => hk h.1)
    have hs2 : (∑ j : Fin m,
        if hj : j ∉ u.1 then
          ((-1 : A) ^ (u.1.filter (· < j)).card) * a j *
            ∑ k : Fin m,
              if hk : k ∈ insert j u.1 then
                ((-1 : A) ^ ((insert j u.1).filter (· < k)).card) * c k *
                  α ⟨(insert j u.1).erase k, by
                    have hpos : 1 ≤ (insert j u.1).card := Finset.card_pos.mpr ⟨k, hk⟩
                    rw [Finset.card_erase_of_mem hk, Nat.cast_sub hpos, Finset.card_insert_of_notMem hj]; omega⟩
              else 0
        else 0) = ∑ j : Fin m, ∑ k : Fin m, term2 (k, j) := by
      refine Finset.sum_congr rfl fun j _ => ?_
      by_cases hj : j ∉ u.1
      · rw [dif_pos hj, Finset.mul_sum]
        refine Finset.sum_congr rfl fun k _ => ?_
        by_cases hk : k ∈ insert j u.1
        · simp only [term2, dif_pos hk, dif_pos (And.intro hj hk), pow_add]; ring
        · rw [dif_neg hk, mul_zero]; simp only [term2]; rw [dif_neg (fun h => hk h.2)]
      · rw [dif_neg hj]
        symm
        exact Finset.sum_eq_zero fun k _ => dif_neg (fun h => hj h.1)
    rw [hs1, hs2, Finset.sum_comm (s := Finset.univ) (t := Finset.univ) (f := fun j k => term2 (k, j))]
    rw [← Finset.sum_add_distrib, Finset.sum_mul]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [← Finset.sum_add_distrib]
    by_cases hk : k ∈ u.1
    · rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ k)]
      have hdiag : term1 (k, k) + term2 (k, k) = c k * a k * α u := by
        have hkk1 : k ∈ u.1 ∧ k ∉ u.1.erase k := ⟨hk, Finset.notMem_erase k u.1⟩
        have hkk2 : ¬ (k ∉ u.1 ∧ k ∈ insert k u.1) := fun h => h.1 hk
        rw [show term2 (k, k) = 0 from dif_neg hkk2, add_zero]
        dsimp only [term1]
        rw [dif_pos hkk1]
        have heq1 : (u.1.erase k).filter (· < k) = u.1.filter (· < k) := by
          rw [Finset.filter_erase, Finset.erase_eq_of_notMem (by simp)]
        have hset : insert k (u.1.erase k) = u.1 := Finset.insert_erase hk
        have hsub : (⟨insert k (u.1.erase k), by
            have hpos : 1 ≤ u.1.card := Finset.card_pos.mpr ⟨k, hkk1.1⟩
            rw [Finset.card_insert_of_notMem hkk1.2, Finset.card_erase_of_mem hkk1.1, Nat.cast_add,
              Nat.cast_one, Nat.cast_sub hpos]; omega⟩ :
            KoszulIndex m p) = u := Subtype.ext hset
        rw [heq1, congr_arg α hsub, ← two_mul, pow_mul, neg_one_sq, one_pow, one_mul]
      have hoff : ∑ j ∈ Finset.univ.erase k, (term1 (k, j) + term2 (k, j)) = 0 := by
        refine Finset.sum_eq_zero fun j hj => ?_
        have hjk : j ≠ k := (Finset.mem_erase.mp hj).1
        by_cases hju : j ∈ u.1
        · have h1 : ¬ (k ∈ u.1 ∧ j ∉ u.1.erase k) := by
            rintro ⟨_, hnot⟩; exact hnot (Finset.mem_erase.mpr ⟨hjk, hju⟩)
          have h2 : ¬ (j ∉ u.1 ∧ k ∈ insert j u.1) := fun h => h.1 hju
          rw [show term1 (k, j) = 0 from dif_neg h1, show term2 (k, j) = 0 from dif_neg h2, add_zero]
        · have h1 : k ∈ u.1 ∧ j ∉ u.1.erase k := ⟨hk, fun hm => hju (Finset.mem_erase.mp hm).2⟩
          have h2 : j ∉ u.1 ∧ k ∈ insert j u.1 := ⟨hju, Finset.mem_insert_of_mem hk⟩
          dsimp only [term1, term2]
          rw [dif_pos h1, dif_pos h2]
          have hset : insert j (u.1.erase k) = (insert j u.1).erase k := by
            ext x
            by_cases hxj : x = j
            · simp [Finset.mem_insert, Finset.mem_erase, hxj, hjk]
            · simp [Finset.mem_insert, Finset.mem_erase, hxj]
          have hsub : (⟨insert j (u.1.erase k), by
              have hpos : 1 ≤ u.1.card := Finset.card_pos.mpr ⟨k, h1.1⟩
              rw [Finset.card_insert_of_notMem h1.2, Finset.card_erase_of_mem h1.1, Nat.cast_add,
                Nat.cast_one, Nat.cast_sub hpos]; omega⟩ :
              KoszulIndex m p) =
              ⟨(insert j u.1).erase k, by
              have hpos : 1 ≤ (insert j u.1).card := Finset.card_pos.mpr ⟨k, h2.2⟩
              rw [Finset.card_erase_of_mem h2.2, Nat.cast_sub hpos, Finset.card_insert_of_notMem h2.1]; omega⟩ :=
            Subtype.ext hset
          have hexp :
              ((u.1.filter (· < k)).card + ((u.1.erase k).filter (· < j)).card) % 2 ≠
              ((u.1.filter (· < j)).card + ((insert j u.1).filter (· < k)).card) % 2 := by
            rcases lt_or_gt_of_ne hjk with hlt | hgt
            · have ha : (u.1.erase k).filter (· < j) = u.1.filter (· < j) := by
                rw [Finset.filter_erase, Finset.erase_eq_of_notMem (by simp [not_lt.mpr (le_of_lt hlt)])]
              have hb : (insert j u.1).filter (· < k) = insert j (u.1.filter (· < k)) := by
                rw [Finset.filter_insert, if_pos hlt]
              have hjn : j ∉ u.1.filter (· < k) := fun hm => hju (Finset.mem_filter.mp hm).1
              rw [ha, hb, Finset.card_insert_of_notMem hjn]
              omega
            · have ha : (u.1.erase k).filter (· < j) = (u.1.filter (· < j)).erase k :=
                Finset.filter_erase _ _ _
              have hb : (insert j u.1).filter (· < k) = u.1.filter (· < k) := by
                rw [Finset.filter_insert, if_neg (not_lt.mpr (le_of_lt hgt))]
              have hkmem : k ∈ u.1.filter (· < j) := Finset.mem_filter.mpr ⟨hk, hgt⟩
              rw [ha, hb, Finset.card_erase_of_mem hkmem]
              have hpos : 0 < (u.1.filter (· < j)).card := Finset.card_pos.mpr ⟨k, hkmem⟩
              omega
          have hsign : ((-1 : A) ^ ((u.1.filter (· < k)).card + ((u.1.erase k).filter (· < j)).card)) =
              - ((-1 : A) ^ ((u.1.filter (· < j)).card + ((insert j u.1).filter (· < k)).card)) := by
            rcases Nat.even_or_odd ((u.1.filter (· < j)).card + ((insert j u.1).filter (· < k)).card) with ⟨d, hd⟩ | ⟨d, hd⟩
            · have hodd : Odd ((u.1.filter (· < k)).card + ((u.1.erase k).filter (· < j)).card) :=
                Nat.odd_iff.mpr (by omega)
              rw [hodd.neg_one_pow, Even.neg_one_pow ⟨d, hd⟩]
            · have heven : Even ((u.1.filter (· < k)).card + ((u.1.erase k).filter (· < j)).card) :=
                Nat.even_iff.mpr (by omega)
              rw [heven.neg_one_pow, Odd.neg_one_pow ⟨d, hd⟩, neg_neg]
          rw [hsign, congr_arg α hsub]
          ring
      rw [hdiag, hoff, add_zero]
    · rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ k)]
      have hdiag : term1 (k, k) + term2 (k, k) = c k * a k * α u := by
        have hkk1 : ¬ (k ∈ u.1 ∧ k ∉ u.1.erase k) := fun h => hk h.1
        have hkk2 : k ∉ u.1 ∧ k ∈ insert k u.1 := ⟨hk, Finset.mem_insert_self k u.1⟩
        rw [show term1 (k, k) = 0 from dif_neg hkk1, zero_add]
        dsimp only [term2]
        rw [dif_pos hkk2]
        have heq1 : (insert k u.1).filter (· < k) = u.1.filter (· < k) := by
          rw [Finset.filter_insert, if_neg (lt_irrefl k)]
        have hset : (insert k u.1).erase k = u.1 := Finset.erase_insert hk
        have hsub : (⟨(insert k u.1).erase k, by
            have hpos : 1 ≤ (insert k u.1).card := Finset.card_pos.mpr ⟨k, hkk2.2⟩
            rw [Finset.card_erase_of_mem hkk2.2, Nat.cast_sub hpos, Finset.card_insert_of_notMem hkk2.1]; omega⟩ :
            KoszulIndex m p) = u := Subtype.ext hset
        rw [heq1, congr_arg α hsub, ← two_mul, pow_mul, neg_one_sq, one_pow, one_mul]
        ring
      have hoff : ∑ j ∈ Finset.univ.erase k, (term1 (k, j) + term2 (k, j)) = 0 := by
        refine Finset.sum_eq_zero fun j hj => ?_
        have h1 : ¬ (k ∈ u.1 ∧ j ∉ u.1.erase k) := fun h => hk h.1
        have h2 : ¬ (j ∉ u.1 ∧ k ∈ insert j u.1) := by
          rintro ⟨_, hkin⟩
          rcases Finset.mem_insert.mp hkin with hjk | hku
          · exact (Finset.mem_erase.mp hj).1 hjk.symm
          · exact hk hku
        rw [show term1 (k, j) = 0 from dif_neg h1, show term2 (k, j) = 0 from dif_neg h2, add_zero]
      rw [hdiag, hoff, add_zero]

lemma koszulComplex_acyclic_iff_span_eq_top {A : Type} [CommRing A] {m : ℕ} (a : Fin m → A) :
    (koszulComplex a).Acyclic ↔ Ideal.span (Set.range a) = ⊤ := by
  constructor
  · intro hacyc
    have hex : (koszulComplex a).ExactAt 0 := hacyc 0
    rw [HomologicalComplex.exactAt_iff] at hex
    rw [ShortComplex.moduleCat_exact_iff] at hex
    let α₀ : ((koszulComplex a).sc 0).X₂ := fun _ => (1 : A)
    have hker : ((koszulComplex a).sc 0).g α₀ = 0 := by
      funext u
      exfalso
      have h2 : (u.1.card : ℤ) = -((ComplexShape.up ℤ).next 0) := u.2
      have hnext : (ComplexShape.up ℤ).next 0 = 1 := by simp
      omega
    obtain ⟨β, hβ⟩ := hex α₀ hker
    have hprev : (ComplexShape.up ℤ).prev 0 = -1 := by simp
    have hval := congr_fun hβ ⟨∅, rfl⟩
    change (koszulComplex a).d ((ComplexShape.up ℤ).prev 0) 0 β ⟨∅, rfl⟩ = 1 at hval
    have hsum : (koszulComplex a).d ((ComplexShape.up ℤ).prev 0) 0 β ⟨∅, rfl⟩ =
        ∑ j : Fin m, if hj : j ∉ (∅ : Finset (Fin m)) then
          ((-1 : A) ^ ((∅ : Finset (Fin m)).filter (· < j)).card) * a j *
            β ⟨insert j ∅, by simp [hprev]⟩
        else 0 := by
      dsimp only [koszulComplex, koszulDiff]
      rw [dif_pos (by simp : (ComplexShape.up ℤ).prev 0 + 1 = 0)]
      rfl
    rw [hsum] at hval
    rw [Ideal.eq_top_iff_one, ← hval]
    refine Submodule.sum_mem _ fun j _ => ?_
    rw [dif_pos (Finset.notMem_empty j), Finset.filter_empty, Finset.card_empty, pow_zero, one_mul]
    rw [mul_comm]
    exact Ideal.mul_mem_left _ _ (Ideal.subset_span ⟨j, rfl⟩)
  · intro htop
    rw [Ideal.eq_top_iff_one, Ideal.mem_span_range_iff_exists_fun] at htop
    obtain ⟨c, hc⟩ := htop
    have hc' : ∑ j : Fin m, c j * a j = 1 := by
      simpa [smul_eq_mul] using hc
    have hhom : Homotopy (𝟙 (koszulComplex a)) 0 := by
      have h := koszulHomotopy a c
      rwa [hc', one_smul] at h
    intro n
    rw [HomologicalComplex.exactAt_iff_isZero_homology]
    rw [CategoryTheory.Limits.IsZero.iff_id_eq_zero]
    have hmap := hhom.homologyMap_eq n
    simpa using hmap

lemma part2 :
    ∀ (A : Type) [CommRing A] (m : ℕ) (a : Fin m → A),
      (∀ p : PrimeSpectrum A,
        (koszulComplex (fun i => algebraMap A (Localization.AtPrime p.asIdeal) (a i))).Acyclic ↔
        p ∈ ⨆ i : Fin m, PrimeSpectrum.basicOpen (a i)) ∧
      (∀ (R : Type) [CommRing R] (φ : A →+* R),
        (∀ q : PrimeSpectrum R, PrimeSpectrum.comap φ q ∈ ⨆ i : Fin m, PrimeSpectrum.basicOpen (a i)) ↔
        (koszulComplex (φ ∘ a)).Acyclic) := by
  intro A _ m a
  constructor
  · intro p
    rw [koszulComplex_acyclic_iff_span_eq_top]
    simp only [TopologicalSpace.Opens.mem_iSup, PrimeSpectrum.mem_basicOpen]
    constructor
    · intro htop
      rw [Ideal.eq_top_iff_one, Ideal.mem_span_range_iff_exists_fun] at htop
      obtain ⟨c, hc⟩ := htop
      by_contra hnone
      push Not at hnone
      have hsum : (∑ i : Fin m, c i * algebraMap A (Localization.AtPrime p.asIdeal) (a i)) ∈
          IsLocalRing.maximalIdeal (Localization.AtPrime p.asIdeal) := by
        refine Submodule.sum_mem _ fun i _ => ?_
        refine Ideal.mul_mem_left _ (c i) ?_
        rw [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff,
          IsLocalization.AtPrime.isUnit_to_map_iff (Localization.AtPrime p.asIdeal) p.asIdeal]
        exact not_not.mpr (hnone i)
      have hc' : ∑ i : Fin m, c i * algebraMap A (Localization.AtPrime p.asIdeal) (a i) = 1 := by
        simpa [smul_eq_mul] using hc
      rw [hc'] at hsum
      exact (IsLocalRing.maximalIdeal.isMaximal _).ne_top ((Ideal.eq_top_iff_one _).mpr hsum)
    · rintro ⟨i, hi⟩
      rw [Ideal.eq_top_iff_one]
      have hu : IsUnit (algebraMap A (Localization.AtPrime p.asIdeal) (a i)) :=
        IsLocalization.map_units (Localization.AtPrime p.asIdeal) (⟨a i, hi⟩ : p.asIdeal.primeCompl)
      obtain ⟨u, hu_eq⟩ := hu
      have h1 : (1 : Localization.AtPrime p.asIdeal) = u.inv * algebraMap A _ (a i) := by
        rw [← hu_eq]; simp
      rw [h1]
      exact Ideal.mul_mem_left _ _ (Ideal.subset_span ⟨i, rfl⟩)
  · intro R _ φ
    rw [koszulComplex_acyclic_iff_span_eq_top]
    simp only [TopologicalSpace.Opens.mem_iSup, PrimeSpectrum.mem_basicOpen,
      PrimeSpectrum.comap_asIdeal, Ideal.mem_comap]
    constructor
    · intro hq
      by_contra hne
      obtain ⟨M, hMmax, hle⟩ := Ideal.exists_le_maximal _ hne
      have := hq ⟨M, hMmax.isPrime⟩
      obtain ⟨i, hi⟩ := this
      exact hi (hle (Ideal.subset_span ⟨i, rfl⟩))
    · intro htop q
      rw [Ideal.eq_top_iff_one] at htop
      by_contra hnone
      push Not at hnone
      have hle : Ideal.span (Set.range (φ ∘ a)) ≤ q.asIdeal := by
        rw [Ideal.span_le]
        rintro _ ⟨i, rfl⟩
        exact hnone i
      exact q.isPrime.ne_top ((Ideal.eq_top_iff_one _).mpr (hle htop))

/-! ### Part 3: Derived orthogonality, Čech localization, and global sections -/

lemma koszul_smul_id_eq_zero {A : Type} [CommRing A] {m : ℕ} (a : Fin m → A) (i : Fin m) :
    letI := HasDerivedCategory.standard (ModuleCat.{0} A)
    a i • 𝟙 (DerivedCategory.Q.obj (koszulComplex a)) = 0 := by
  classical
  letI := HasDerivedCategory.standard (ModuleCat.{0} A)
  let c : Fin m → A := Pi.single i 1
  have hsum : ∑ j : Fin m, c j * a j = a i := by
    rw [Finset.sum_eq_single i]
    · simp [c]
    · intro j _ hj; simp [c, hj]
    · intro h; exact absurd (Finset.mem_univ i) h
  have hhom : Homotopy (a i • 𝟙 (koszulComplex a)) 0 := by
    have h := koszulHomotopy a c
    rwa [hsum] at h
  have hq : (HomotopyCategory.quotient (ModuleCat.{0} A) (ComplexShape.up ℤ)).map
      (a i • 𝟙 (koszulComplex a)) = 0 := by
    simpa using HomotopyCategory.eq_of_homotopy _ _ hhom
  have hnat := (DerivedCategory.quotientCompQhIso (ModuleCat.{0} A)).hom.naturality
    (a i • 𝟙 (koszulComplex a))
  dsimp only [Functor.comp_obj, Functor.comp_map] at hnat
  rw [hq, Functor.map_zero, zero_comp] at hnat
  have hQ : DerivedCategory.Q.map (a i • 𝟙 (koszulComplex a)) = 0 :=
    (cancel_epi ((DerivedCategory.quotientCompQhIso (ModuleCat.{0} A)).hom.app _)).mp
      (by simpa using hnat.symm)
  simpa [Functor.map_smul, Functor.map_id] using hQ

lemma hom_subsingleton_of_isIso_smul {A : Type} [CommRing A]
    [HasDerivedCategory (ModuleCat.{0} A)]
    (K Y : DerivedCategory (ModuleCat.{0} A)) (r : A)
    (hK : r • 𝟙 K = 0) [IsIso (r • 𝟙 Y)] (n : ℤ) :
    Subsingleton (K ⟶ Y⟦n⟧) := by
  refine ⟨fun f g => ?_⟩
  suffices h0 : ∀ α : K ⟶ Y⟦n⟧, α = 0 by rw [h0 f, h0 g]
  intro α
  have h1 : r • α = 0 := by
    rw [← Category.id_comp α, ← Linear.smul_comp, hK, zero_comp]
  have h2 : r • α = α ≫ ((r • 𝟙 Y)⟦n⟧') := by
    rw [(shiftFunctor (DerivedCategory (ModuleCat.{0} A)) n).map_smul,
      (shiftFunctor (DerivedCategory (ModuleCat.{0} A)) n).map_id,
      Linear.comp_smul, Category.comp_id]
  rw [← cancel_mono ((r • 𝟙 Y)⟦n⟧'), zero_comp, ← h2, h1]

lemma derived_orthogonal_extension {A : Type} [CommRing A]
    [HasDerivedCategory (ModuleCat.{0} A)]
    (K : DerivedCategory (ModuleCat.{0} A))
    {T : Triangle (DerivedCategory (ModuleCat.{0} A))}
    (hT : T ∈ distTriang (DerivedCategory (ModuleCat.{0} A)))
    (h1 : ∀ n : ℤ, Subsingleton (K ⟶ T.obj₁⟦n⟧))
    (h3 : ∀ n : ℤ, Subsingleton (K ⟶ T.obj₃⟦n⟧)) :
    ∀ n : ℤ, Subsingleton (K ⟶ T.obj₂⟦n⟧) := by
  intro n
  refine ⟨fun f g => ?_⟩
  suffices h0 : ∀ α : K ⟶ T.obj₂⟦n⟧, α = 0 from (h0 f).trans (h0 g).symm
  intro α
  have hTn := Triangle.shift_distinguished T hT n
  have hzero : α ≫ ((CategoryTheory.shiftFunctor (Triangle (DerivedCategory (ModuleCat.{0} A))) n).obj T).mor₂ = 0 := by
    have : Subsingleton (K ⟶ ((CategoryTheory.shiftFunctor (Triangle (DerivedCategory (ModuleCat.{0} A))) n).obj T).obj₃) := h3 n
    exact Subsingleton.elim _ _
  obtain ⟨β, hβ⟩ := Triangle.coyoneda_exact₂ _ hTn α hzero
  have : Subsingleton (K ⟶ ((CategoryTheory.shiftFunctor (Triangle (DerivedCategory (ModuleCat.{0} A))) n).obj T).obj₁) := h1 n
  have hβ0 : β = 0 := Subsingleton.elim _ _
  rw [hβ, hβ0, zero_comp]
  rfl

noncomputable def cechProj {A : Type} [CommRing A] {m : ℕ} (a : Fin m → A) (k : ℤ)
    (s : CechIndex m k) : cechTerm A a k ⟶ ModuleCat.of A (CechLoc a s.1) :=
  ModuleCat.ofHom
    { toFun := fun α => α s
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }

noncomputable def cechIncl {A : Type} [CommRing A] {m : ℕ} (a : Fin m → A) (k : ℤ)
    [DecidableEq (CechIndex m k)] (s : CechIndex m k) :
    ModuleCat.of A (CechLoc a s.1) ⟶ cechTerm A a k :=
  ModuleCat.ofHom
    { toFun := fun x s' => if h : s' = s then h ▸ x else 0
      map_add' := fun x y => by
        funext s'
        by_cases h : s' = s
        · subst h; simp
        · simp [dif_neg h]
      map_smul' := fun r x => by
        funext s'
        by_cases h : s' = s
        · subst h; simp
        · simp [dif_neg h] }

lemma cechSingle_orthogonal {A : Type} [CommRing A] {m : ℕ} (a : Fin m → A) (k : ℤ) :
    letI := HasDerivedCategory.standard (ModuleCat.{0} A)
    ∀ n : ℤ, Subsingleton
      (DerivedCategory.Q.obj (koszulComplex a) ⟶
        (DerivedCategory.Q.obj ((CochainComplex.singleFunctor (ModuleCat.{0} A) k).obj
          (cechTerm A a k)))⟦n⟧) := by
  classical
  letI := HasDerivedCategory.standard (ModuleCat.{0} A)
  intro n
  refine ⟨fun f g => ?_⟩
  suffices h0 : ∀ α : DerivedCategory.Q.obj (koszulComplex a) ⟶
      (DerivedCategory.Q.obj ((CochainComplex.singleFunctor (ModuleCat.{0} A) k).obj
        (cechTerm A a k)))⟦n⟧, α = 0 by rw [h0 f, h0 g]
  intro α
  have hid : ∑ s : CechIndex m k, cechProj a k s ≫ cechIncl a k s = 𝟙 (cechTerm A a k) := by
    apply ModuleCat.hom_ext
    apply LinearMap.ext; intro x
    funext s'
    simp only [ModuleCat.hom_sum, ModuleCat.hom_comp, ModuleCat.hom_id, LinearMap.sum_apply,
      LinearMap.coe_comp, Function.comp_apply, LinearMap.id_apply, Finset.sum_apply,
      cechProj, cechIncl, ModuleCat.hom_ofHom, LinearMap.coe_mk, AddHom.coe_mk]
    rw [Finset.sum_eq_single s']
    · simp
    · intro b _ hb; simp [dif_neg (Ne.symm hb)]
    · intro h; exact absurd (Finset.mem_univ s') h
  have hdecomp : α = ∑ s : CechIndex m k,
      (α ≫ (DerivedCategory.Q.map ((CochainComplex.singleFunctor (ModuleCat.{0} A) k).map
        (cechProj a k s)))⟦n⟧') ≫
      (DerivedCategory.Q.map ((CochainComplex.singleFunctor (ModuleCat.{0} A) k).map
        (cechIncl a k s)))⟦n⟧' := by
    conv_lhs => rw [← Category.comp_id α]
    have hmap_id : ∑ s : CechIndex m k,
        (DerivedCategory.Q.map ((CochainComplex.singleFunctor (ModuleCat.{0} A) k).map
          (cechProj a k s)))⟦n⟧' ≫
        (DerivedCategory.Q.map ((CochainComplex.singleFunctor (ModuleCat.{0} A) k).map
          (cechIncl a k s)))⟦n⟧' =
        𝟙 ((DerivedCategory.Q.obj ((CochainComplex.singleFunctor (ModuleCat.{0} A) k).obj
          (cechTerm A a k)))⟦n⟧) := by
      have h1 : ∑ s : CechIndex m k,
          ((CochainComplex.singleFunctor (ModuleCat.{0} A) k).map (cechProj a k s) ≫
            (CochainComplex.singleFunctor (ModuleCat.{0} A) k).map (cechIncl a k s)) =
          𝟙 ((CochainComplex.singleFunctor (ModuleCat.{0} A) k).obj (cechTerm A a k)) := by
        simp only [← Functor.map_comp, ← Functor.map_sum, hid]
        exact (CochainComplex.singleFunctor (ModuleCat.{0} A) k).map_id _
      have h2 := congr_arg (fun φ => (DerivedCategory.Q.map φ)⟦n⟧') h1
      simp only [Functor.map_sum, Functor.map_comp] at h2
      rw [DerivedCategory.Q.map_id, (shiftFunctor (DerivedCategory (ModuleCat.{0} A)) n).map_id] at h2
      exact h2
    rw [← hmap_id, Preadditive.comp_sum]
    refine Finset.sum_congr rfl fun s _ => (Category.assoc _ _ _).symm
  rw [hdecomp]
  refine Finset.sum_eq_zero fun s _ => ?_
  have hne : s.1.Nonempty := by
    rw [← Finset.card_pos]
    have h1 : 0 ≤ k := s.2.1
    have h2 : (s.1.card : ℤ) = k + 1 := s.2.2
    omega
  obtain ⟨i₀, hi₀⟩ := hne
  have hiso0 : IsIso (a i₀ • 𝟙 (ModuleCat.of A (CechLoc a s.1))) := by
    have hprod_u : IsUnit (algebraMap A (CechLoc a s.1) (cechProd a s.1)) :=
      IsLocalization.Away.algebraMap_isUnit (cechProd a s.1)
    have hdvd : a i₀ ∣ cechProd a s.1 := Finset.dvd_prod_of_mem a hi₀
    have ha_u : IsUnit (algebraMap A (CechLoc a s.1) (a i₀)) :=
      isUnit_of_dvd_unit (map_dvd (algebraMap A _) hdvd) hprod_u
    obtain ⟨u, hu_eq⟩ := ha_u
    refine ⟨⟨ModuleCat.ofHom
      { toFun := fun x => u.inv * x
        map_add' := fun x y => mul_add _ _ _
        map_smul' := fun r x => by simp [Algebra.smul_def]; ring }, ?_, ?_⟩⟩
    · apply ModuleCat.hom_ext; apply LinearMap.ext; intro x
      simp [Algebra.smul_def, ← hu_eq]
    · apply ModuleCat.hom_ext; apply LinearMap.ext; intro x
      simp [Algebra.smul_def, ← hu_eq]
  have hiso1 : IsIso (a i₀ • 𝟙 ((CochainComplex.singleFunctor (ModuleCat.{0} A) k).obj
      (ModuleCat.of A (CechLoc a s.1)))) := by
    rw [← (CochainComplex.singleFunctor (ModuleCat.{0} A) k).map_id,
      ← (CochainComplex.singleFunctor (ModuleCat.{0} A) k).map_smul]
    infer_instance
  have hiso2 : IsIso (a i₀ • 𝟙 (DerivedCategory.Q.obj
      ((CochainComplex.singleFunctor (ModuleCat.{0} A) k).obj
        (ModuleCat.of A (CechLoc a s.1))))) := by
    rw [← DerivedCategory.Q.map_id, ← DerivedCategory.Q.map_smul]
    infer_instance
  have hsub := hom_subsingleton_of_isIso_smul (DerivedCategory.Q.obj (koszulComplex a))
    (DerivedCategory.Q.obj ((CochainComplex.singleFunctor (ModuleCat.{0} A) k).obj
      (ModuleCat.of A (CechLoc a s.1)))) (a i₀) (koszul_smul_id_eq_zero a i₀) n
  have hzero : α ≫ (DerivedCategory.Q.map ((CochainComplex.singleFunctor (ModuleCat.{0} A) k).map
      (cechProj a k s)))⟦n⟧' = 0 := Subsingleton.elim _ _
  rw [hzero, zero_comp]

abbrev cechTruncTerm (A : Type) [CommRing A] {m : ℕ} (_a : Fin m → A) (k : ℕ) (p : ℤ) :
    ModuleCat.{0} A :=
  ModuleCat.of A (∀ s : { _s : CechIndex m p // (k : ℤ) ≤ p }, CechLoc _a s.1.1)

noncomputable def cechTruncDiff {A : Type} [CommRing A] {m : ℕ} (a : Fin m → A) (k : ℕ)
    (p q : ℤ) : cechTruncTerm A a k p ⟶ cechTruncTerm A a k q :=
  if hpq : p + 1 = q then
    ModuleCat.ofHom
      { toFun := fun α u =>
          cechDiffPosLin a hpq (fun s' => if hk : (k : ℤ) ≤ p then α ⟨s', hk⟩ else 0) u.1
        map_add' := fun α β => by
          funext u
          have hext : (fun s' : CechIndex m p => if hk : (k : ℤ) ≤ p then (α + β) ⟨s', hk⟩ else (0 : CechLoc a s'.1)) =
              ((fun s' : CechIndex m p => if hk : (k : ℤ) ≤ p then α ⟨s', hk⟩ else 0) : cechTerm A a p) +
              (fun s' : CechIndex m p => if hk : (k : ℤ) ≤ p then β ⟨s', hk⟩ else 0) := by
            funext s'; by_cases hk : (k : ℤ) ≤ p <;> simp [hk]
          rw [hext, map_add]; rfl
        map_smul' := fun r α => by
          funext u
          have hext : (fun s' : CechIndex m p => if hk : (k : ℤ) ≤ p then (r • α) ⟨s', hk⟩ else (0 : CechLoc a s'.1)) =
              r • ((fun s' : CechIndex m p => if hk : (k : ℤ) ≤ p then α ⟨s', hk⟩ else 0) : cechTerm A a p) := by
            funext s'; by_cases hk : (k : ℤ) ≤ p <;> simp [hk]
          rw [hext, map_smul]; rfl }
  else 0

noncomputable def cechTrunc {A : Type} [CommRing A] {m : ℕ} (a : Fin m → A) (k : ℕ) :
    CochainComplex (ModuleCat.{0} A) ℤ where
  X := cechTruncTerm A a k
  d := cechTruncDiff a k
  shape p q hpq := dif_neg hpq
  d_comp_d' p q r hpq hqr := by
    have hpq' : p + 1 = q := hpq
    have hqr' : q + 1 = r := hqr
    dsimp only [cechTruncDiff]
    rw [dif_pos hpq', dif_pos hqr']
    apply ModuleCat.hom_ext
    apply LinearMap.ext; intro α
    funext u
    dsimp only [ModuleCat.hom_comp, LinearMap.coe_comp, Function.comp_apply,
      ModuleCat.hom_ofHom, LinearMap.coe_mk, AddHom.coe_mk]
    by_cases hq : (k : ℤ) ≤ q
    · have hext : (fun s' : CechIndex m q =>
          if hk : (k : ℤ) ≤ q then
            cechDiffPosLin a hpq' (fun s'' => if hk' : (k : ℤ) ≤ p then α ⟨s'', hk'⟩ else 0) s'
          else 0) =
          cechDiffPosLin a hpq' (fun s'' => if hk' : (k : ℤ) ≤ p then α ⟨s'', hk'⟩ else 0) := by
        funext s'; exact dif_pos hq
      rw [hext]
      have h0 := (cechComplex a).d_comp_d p q r
      have h1 := LinearMap.congr_fun (ModuleCat.hom_ext_iff.mp h0)
        (fun s'' => if hk' : (k : ℤ) ≤ p then α ⟨s'', hk'⟩ else 0)
      have h2 := congr_fun h1 u.1
      dsimp only [cechComplex, cechDiff] at h2
      rw [dif_pos hpq', dif_pos hqr'] at h2
      exact h2
    · have hext : (fun s' : CechIndex m q =>
          if hk : (k : ℤ) ≤ q then
            cechDiffPosLin a hpq' (fun s'' => if hk' : (k : ℤ) ≤ p then α ⟨s'', hk'⟩ else 0) s'
          else 0) = 0 := by
        funext s'; exact dif_neg hq
      rw [hext, map_zero]; rfl

noncomputable def cechTruncZeroIso {A : Type} [CommRing A] {m : ℕ} (a : Fin m → A) :
    cechTrunc a 0 ≅ cechComplex a :=
  HomologicalComplex.Hom.isoOfComponents
    (fun p => LinearEquiv.toModuleIso
      { toFun := fun α s => α ⟨s, s.2.1⟩
        invFun := fun α s => α s.1
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl })
    (fun p q hpq => by
      have hpq' : p + 1 = q := hpq
      dsimp only [cechTrunc, cechComplex, cechTruncDiff, cechDiff]
      rw [dif_pos hpq', dif_pos hpq']
      apply ModuleCat.hom_ext; apply LinearMap.ext; intro α; funext u
      change cechDiffPos a hpq' (fun s' => α ⟨s', s'.2.1⟩) u =
        cechDiffPosLin a hpq' (fun s' => if hk : ((0 : ℕ) : ℤ) ≤ p then α ⟨s', hk⟩ else 0) u
      by_cases hp : ((0 : ℕ) : ℤ) ≤ p
      · have hext : (fun s' : CechIndex m p => if hk : ((0 : ℕ) : ℤ) ≤ p then α ⟨s', hk⟩ else 0) =
            fun s' => α ⟨s', s'.2.1⟩ := by
          funext s'; exact dif_pos s'.2.1
        rw [hext]; rfl
      · have hext : (fun s' : CechIndex m p => if hk : ((0 : ℕ) : ℤ) ≤ p then α ⟨s', hk⟩ else 0) =
            fun s' => α ⟨s', s'.2.1⟩ := by
          funext s'; exact absurd s'.2.1 hp
        rw [hext]; rfl)

noncomputable def cechTruncToSingle {A : Type} [CommRing A] {m : ℕ} (a : Fin m → A)
    (k : ℕ) (p : ℤ) (hp : p = (k : ℤ)) :
    cechTruncTerm A a k p ⟶
      ((CochainComplex.singleFunctor (ModuleCat.{0} A) (k : ℤ)).obj (cechTerm A a k)).X p :=
  eqToHom (by subst hp; rfl) ≫
  ModuleCat.ofHom
    { toFun := fun (α : cechTruncTerm A a k (k : ℤ)) (s : CechIndex m (k : ℤ)) => α ⟨s, le_rfl⟩
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl } ≫
  (HomologicalComplex.singleObjXIsoOfEq (ComplexShape.up ℤ) (k : ℤ) (cechTerm A a k) p hp).inv

noncomputable def cechTruncSES {A : Type} [CommRing A] {m : ℕ} (a : Fin m → A) (k : ℕ) :
    ShortComplex (CochainComplex (ModuleCat.{0} A) ℤ) where
  X₁ := cechTrunc a (k + 1)
  X₂ := cechTrunc a k
  X₃ := (CochainComplex.singleFunctor (ModuleCat.{0} A) (k : ℤ)).obj (cechTerm A a k)
  f :=
    { f := fun p => ModuleCat.ofHom
        { toFun := fun α u => if hk1 : ((k + 1 : ℕ) : ℤ) ≤ p then α ⟨u.1, hk1⟩ else 0
          map_add' := fun α β => by
            funext u
            by_cases hk1 : ((k + 1 : ℕ) : ℤ) ≤ p
            · simp only [Pi.add_apply, dif_pos hk1]
            · simp only [Pi.add_apply, dif_neg hk1, add_zero]
          map_smul' := fun r α => by
            funext u
            by_cases hk1 : ((k + 1 : ℕ) : ℤ) ≤ p
            · simp only [Pi.smul_apply, RingHom.id_apply, dif_pos hk1]
            · simp only [Pi.smul_apply, RingHom.id_apply, dif_neg hk1, smul_zero] }
      comm' := fun p q hpq => by
        have hpq' : p + 1 = q := hpq
        dsimp only [cechTrunc, cechTruncDiff]
        rw [dif_pos hpq', dif_pos hpq']
        apply ModuleCat.hom_ext; apply LinearMap.ext; intro α; funext u
        change cechDiffPosLin a hpq' (fun s' =>
            if hk : (k : ℤ) ≤ p then
              (if hk1 : ((k + 1 : ℕ) : ℤ) ≤ p then α ⟨s', hk1⟩ else 0)
            else 0) u.1 =
          if hq1 : ((k + 1 : ℕ) : ℤ) ≤ q then
            cechDiffPosLin a hpq' (fun s' => if hk1 : ((k + 1 : ℕ) : ℤ) ≤ p then α ⟨s', hk1⟩ else 0) u.1
          else 0
        have h1 : (fun s' : CechIndex m p =>
            if hk1 : ((k + 1 : ℕ) : ℤ) ≤ p then α ⟨s', hk1⟩ else (0 : CechLoc a s'.1)) =
            (fun s' : CechIndex m p =>
            if hk : (k : ℤ) ≤ p then
              (if hk1 : ((k + 1 : ℕ) : ℤ) ≤ p then α ⟨s', hk1⟩ else 0)
            else 0) := by
          funext s'
          by_cases hk1 : ((k + 1 : ℕ) : ℤ) ≤ p
          · have hk : (k : ℤ) ≤ p := by omega
            simp only [dif_pos hk, dif_pos hk1]
          · by_cases hk : (k : ℤ) ≤ p
            · simp only [dif_pos hk, dif_neg hk1]
            · simp only [dif_neg hk, dif_neg hk1]
        by_cases hq1 : ((k + 1 : ℕ) : ℤ) ≤ q
        · rw [dif_pos hq1, ← h1]
        · rw [dif_neg hq1]
          have hpnot : ¬ (k : ℤ) ≤ p := by omega
          have hext : (fun s' : CechIndex m p =>
              if hk : (k : ℤ) ≤ p then
                (if hk1 : ((k + 1 : ℕ) : ℤ) ≤ p then α ⟨s', hk1⟩ else 0)
              else (0 : CechLoc a s'.1)) = 0 := by
            funext s'; exact dif_neg hpnot
          rw [hext, map_zero]; rfl }
  g :=
    { f := fun p =>
        if hp : p = (k : ℤ) then cechTruncToSingle a k p hp else 0
      comm' := fun p q hpq => by
        have hpq' : p + 1 = q := hpq
        dsimp only [cechTrunc]
        by_cases hq : q = (k : ℤ)
        · subst hq
          have h1 : (if hp : p = (k : ℤ) then cechTruncToSingle a k p hp else 0) = 0 := dif_neg (by omega)
          have h2 : (if hp : (k : ℤ) = (k : ℤ) then cechTruncToSingle a k (k : ℤ) hp else 0) =
              cechTruncToSingle a k (k : ℤ) rfl := dif_pos rfl
          erw [h1, h2, zero_comp]
          have hpnot : ¬ (k : ℤ) ≤ p := by omega
          apply ModuleCat.hom_ext; apply LinearMap.ext; intro α
          dsimp only [cechTruncDiff, cechTruncToSingle, ModuleCat.hom_zero, LinearMap.zero_apply]
          rw [dif_pos hpq', eqToHom_refl, Category.id_comp]
          have hext : (fun s' : CechIndex m p => if hk : (k : ℤ) ≤ p then α ⟨s', hk⟩ else (0 : CechLoc a s'.1)) = 0 := by
            funext s'; exact dif_neg hpnot
          have hzero : (cechDiffPosLin a hpq') 0 = 0 := map_zero _
          symm
          change (HomologicalComplex.singleObjXIsoOfEq (ComplexShape.up ℤ) (k : ℤ)
            (cechTerm A a k) (k : ℤ) rfl).inv
            (fun s => cechDiffPosLin a hpq' (fun s' => if hk : (k : ℤ) ≤ p then α ⟨s', hk⟩ else 0) s) = 0
          rw [hext, hzero]
          exact map_zero _
        · have h2 : (if hp : q = (k : ℤ) then cechTruncToSingle a k q hp else 0) = 0 := dif_neg hq
          have hzero : ((CochainComplex.singleFunctor (ModuleCat.{0} A) (k : ℤ)).obj
              (cechTerm A a k)).d p q = 0 := by
            dsimp [CochainComplex.singleFunctor, HomologicalComplex.single]
          rw [hzero, comp_zero]
          erw [h2, comp_zero] }
  zero := by
    refine HomologicalComplex.Hom.ext (funext fun p => ?_)
    dsimp only [HomologicalComplex.comp_f, HomologicalComplex.zero_f, cechTrunc]
    by_cases hp : p = (k : ℤ)
    · subst hp
      have h1 : (if hp' : (k : ℤ) = (k : ℤ) then cechTruncToSingle a k (k : ℤ) hp' else 0) =
          cechTruncToSingle a k (k : ℤ) rfl := dif_pos rfl
      erw [h1]
      apply ModuleCat.hom_ext; apply LinearMap.ext; intro α
      have hk1 : ¬ ((k + 1 : ℕ) : ℤ) ≤ (k : ℤ) := by omega
      dsimp only [cechTruncToSingle]
      rw [eqToHom_refl, Category.id_comp]
      dsimp only [ModuleCat.hom_comp, LinearMap.coe_comp, Function.comp_apply,
        ModuleCat.hom_ofHom, LinearMap.coe_mk, AddHom.coe_mk, ModuleCat.hom_zero,
        LinearMap.zero_apply]
      have harg : (fun s : CechIndex m (k : ℤ) =>
          (if hk : ((k + 1 : ℕ) : ℤ) ≤ (k : ℤ) then α ⟨s, hk⟩ else (0 : CechLoc a s.1))) = 0 := by
        funext s; exact dif_neg hk1
      change (HomologicalComplex.singleObjXIsoOfEq (ComplexShape.up ℤ) (k : ℤ)
        (cechTerm A a k) (k : ℤ) rfl).inv
        (fun s => if hk : ((k + 1 : ℕ) : ℤ) ≤ (k : ℤ) then α ⟨s, hk⟩ else 0) = 0
      rw [harg, map_zero]
    · have h1 : (if hp' : p = (k : ℤ) then cechTruncToSingle a k p hp' else 0) = 0 := dif_neg hp
      erw [h1, comp_zero]; rfl

set_option maxHeartbeats 800000 in
lemma cechTruncSES_shortExact {A : Type} [CommRing A] {m : ℕ} (a : Fin m → A) (k : ℕ) :
    (cechTruncSES a k).ShortExact := by
  rw [HomologicalComplex.shortExact_iff_degreewise_shortExact]
  intro p
  refine ModuleCat.shortComplex_shortExact _ ?_ ?_ ?_
  · intro β
    constructor
    · intro hβ
      rcases lt_trichotomy p (k : ℤ) with hlt | rfl | hgt
      · refine ⟨0, ?_⟩
        rw [map_zero]
        dsimp only [ShortComplex.map_X₂, HomologicalComplex.eval_obj, cechTruncSES,
          cechTrunc, cechTruncTerm] at β ⊢
        funext u
        exfalso
        have := u.2
        omega
      · refine ⟨0, ?_⟩
        rw [map_zero]
        change (if hp : (k : ℤ) = (k : ℤ) then cechTruncToSingle a k k hp else 0) β = 0 at hβ
        rw [dif_pos rfl] at hβ
        dsimp only [cechTruncToSingle] at hβ
        rw [eqToHom_refl, Category.id_comp] at hβ
        change (HomologicalComplex.singleObjXIsoOfEq (ComplexShape.up ℤ) (k : ℤ)
          (cechTerm A a (k : ℤ)) (k : ℤ) rfl).inv (fun s => β ⟨s, le_rfl⟩) = 0 at hβ
        have hinj : Function.Injective (HomologicalComplex.singleObjXIsoOfEq (ComplexShape.up ℤ) (k : ℤ)
            (cechTerm A a k) (k : ℤ) rfl).inv :=
          (ModuleCat.mono_iff_injective _).mp inferInstance
        have h0 : (ModuleCat.ofHom
            { toFun := fun (α : cechTruncTerm A a k (k : ℤ)) (s : CechIndex m (k : ℤ)) => α ⟨s, le_rfl⟩
              map_add' := fun _ _ => rfl
              map_smul' := fun _ _ => rfl } :
            cechTruncTerm A a k (k : ℤ) ⟶ cechTerm A a (k : ℤ)) β = 0 := by
          apply hinj
          rw [map_zero]
          exact hβ
        funext u
        have hu := congr_fun h0 u.1
        simp only [ModuleCat.hom_ofHom, LinearMap.coe_mk, AddHom.coe_mk] at hu
        exact hu.symm
      · have hk1 : ((k + 1 : ℕ) : ℤ) ≤ p := by omega
        refine ⟨fun u => β ⟨u.1, by omega⟩, ?_⟩
        funext u
        change (if hk : ((k + 1 : ℕ) : ℤ) ≤ p then β ⟨u.1, by omega⟩ else 0) = β u
        rw [dif_pos hk1]
    · rintro ⟨α, rfl⟩
      have hcomp := ((cechTruncSES a k).map (HomologicalComplex.eval (ModuleCat.{0} A)
        (ComplexShape.up ℤ) p)).zero
      exact congr_fun (congr_arg (fun φ : _ ⟶ _ => (φ : _ → _)) hcomp) α
  · intro α₁ α₂ hα
    funext u
    have h1 := congr_fun hα ⟨u.1, by have := u.2; omega⟩
    change (if hk1 : ((k + 1 : ℕ) : ℤ) ≤ p then α₁ ⟨u.1, hk1⟩ else (0 : CechLoc a u.1.1)) =
      (if hk1 : ((k + 1 : ℕ) : ℤ) ≤ p then α₂ ⟨u.1, hk1⟩ else (0 : CechLoc a u.1.1)) at h1
    rw [dif_pos u.2, dif_pos u.2] at h1
    exact h1
  · intro γ
    by_cases hp : p = (k : ℤ)
    · subst hp
      let e := HomologicalComplex.singleObjXIsoOfEq (ComplexShape.up ℤ) (k : ℤ)
        (cechTerm A a k) (k : ℤ) rfl
      refine ⟨fun (u : { _s : CechIndex m (k : ℤ) // (k : ℤ) ≤ (k : ℤ) }) => (e.hom γ) u.1, ?_⟩
      change (if hp : (k : ℤ) = (k : ℤ) then cechTruncToSingle a k k hp else 0)
        (fun u => (e.hom γ) u.1) = γ
      rw [dif_pos rfl]
      dsimp only [cechTruncToSingle]
      rw [eqToHom_refl, Category.id_comp]
      change e.inv (e.hom γ) = γ
      exact congr_fun (congr_arg (fun φ : _ ⟶ _ => (φ : _ → _)) e.hom_inv_id) γ
    · have hzero : IsZero (((CochainComplex.singleFunctor (ModuleCat.{0} A) (k : ℤ)).obj
          (cechTerm A a k)).X p) :=
        HomologicalComplex.isZero_single_obj_X (ComplexShape.up ℤ) (k : ℤ) (cechTerm A a k) p hp
      refine ⟨0, ?_⟩
      have h0 : ∀ x : ((CochainComplex.singleFunctor (ModuleCat.{0} A) (k : ℤ)).obj
          (cechTerm A a k)).X p, x = 0 := fun x =>
        congr_fun (congr_arg (fun φ : _ ⟶ _ => (φ : _ → _)) (hzero.eq_of_tgt (𝟙 _) 0)) x
      rw [map_zero]; exact (h0 γ).symm

lemma part3a :
    ∀ (A : Type) [CommRing A] (m : ℕ) (a : Fin m → A),
      letI := HasDerivedCategory.standard (ModuleCat.{0} A)
      ∀ n : ℤ, Subsingleton
        (DerivedCategory.Q.obj (koszulComplex a) ⟶ (DerivedCategory.Q.obj (cechComplex a))⟦n⟧) := by
  intro A _ m a
  letI := HasDerivedCategory.standard (ModuleCat.{0} A)
  have htrunc : ∀ (k : ℕ) (_hk : k ≤ m), ∀ n : ℤ, Subsingleton
      (DerivedCategory.Q.obj (koszulComplex a) ⟶ (DerivedCategory.Q.obj (cechTrunc a k))⟦n⟧) := by
    intro k hk
    obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le hk
    induction d generalizing k with
    | zero =>
      have hkm : k = m := by omega
      subst hkm
      intro n
      have hzero : IsZero (cechTrunc a k) :=
        (CategoryTheory.Limits.IsZero.iff_id_eq_zero (cechTrunc a k)).mpr (by
          ext p; funext u
          exfalso
          have h1 : (u.1.1.card : ℤ) = p + 1 := u.1.2.2
          have h2 : (k : ℤ) ≤ p := u.2
          have hcard : u.1.1.card ≤ k := by
            simpa using Finset.card_le_univ u.1.1
          omega)
      have hQD : IsZero (DerivedCategory.Q.obj (cechTrunc a k)) :=
        DerivedCategory.Q.map_isZero hzero
      have hQDs : IsZero ((DerivedCategory.Q.obj (cechTrunc a k))⟦n⟧) :=
        (shiftFunctor (DerivedCategory (ModuleCat.{0} A)) n).map_isZero hQD
      refine ⟨fun f g => ?_⟩
      rw [hQDs.eq_of_tgt f 0, hQDs.eq_of_tgt g 0]
    | succ d ih =>
      have hk1 : k + 1 ≤ m := by omega
      have h1 : ∀ n : ℤ, Subsingleton (DerivedCategory.Q.obj (koszulComplex a) ⟶
          ((DerivedCategory.triangleOfSES (cechTruncSES_shortExact a k)).obj₁)⟦n⟧) := by
        dsimp only [DerivedCategory.triangleOfSES, CategoryTheory.Pretriangulated.Triangle.mk,
          cechTruncSES]
        exact ih (k + 1) hk1 (by omega)
      have h3 : ∀ n : ℤ, Subsingleton (DerivedCategory.Q.obj (koszulComplex a) ⟶
          ((DerivedCategory.triangleOfSES (cechTruncSES_shortExact a k)).obj₃)⟦n⟧) := by
        dsimp only [DerivedCategory.triangleOfSES, CategoryTheory.Pretriangulated.Triangle.mk,
          cechTruncSES]
        exact cechSingle_orthogonal a k
      dsimp only [cechTruncSES] at *
      have h2 := derived_orthogonal_extension (DerivedCategory.Q.obj (koszulComplex a))
        (DerivedCategory.triangleOfSES_distinguished (cechTruncSES_shortExact a k)) h1 h3
      simpa only [DerivedCategory.triangleOfSES, CategoryTheory.Pretriangulated.Triangle.mk,
        cechTruncSES] using h2
  have h0 := htrunc 0 (Nat.zero_le m)
  intro n
  let iso := (DerivedCategory.Q.mapIso (cechTruncZeroIso a))
  refine ⟨fun f g => ?_⟩
  have hf : f = (f ≫ iso.inv⟦n⟧') ≫ iso.hom⟦n⟧' := by
    rw [Category.assoc, ← (shiftFunctor (DerivedCategory (ModuleCat.{0} A)) n).map_comp,
      iso.inv_hom_id, (shiftFunctor (DerivedCategory (ModuleCat.{0} A)) n).map_id, Category.comp_id]
  have hg : g = (g ≫ iso.inv⟦n⟧') ≫ iso.hom⟦n⟧' := by
    rw [Category.assoc, ← (shiftFunctor (DerivedCategory (ModuleCat.{0} A)) n).map_comp,
      iso.inv_hom_id, (shiftFunctor (DerivedCategory (ModuleCat.{0} A)) n).map_id, Category.comp_id]
  have := h0 n
  rw [hf, hg, Subsingleton.elim (f ≫ iso.inv⟦n⟧') (g ≫ iso.inv⟦n⟧')]

/-! ### Part 3b: Localization of `cechUnit` on `U` -/

noncomputable def cechUnloc₀ {A : Type} [CommRing A] {m : ℕ} (a : Fin m → A)
    (i₀ : Fin m) (hu : IsUnit (a i₀)) : CechLoc a {i₀} →ₐ[A] A :=
  let hu' : IsUnit (algebraMap A A (cechProd a {i₀})) := by
    simpa [cechProd] using hu
  { toRingHom := IsLocalization.Away.lift (cechProd a {i₀}) hu'
    commutes' := fun r => by simp }

noncomputable def cechUnloc {A : Type} [CommRing A] {m : ℕ} (a : Fin m → A)
    (i₀ : Fin m) (hu : IsUnit (a i₀)) (s : Finset (Fin m)) (hi₀ : i₀ ∉ s) :
    CechLoc a (insert i₀ s) →ₐ[A] CechLoc a s :=
  let hu' : IsUnit (algebraMap A (CechLoc a s) (cechProd a (insert i₀ s))) := by
    have hprod : cechProd a (insert i₀ s) = a i₀ * cechProd a s := by
      unfold cechProd; exact Finset.prod_insert hi₀
    rw [hprod, map_mul]
    exact (hu.map (algebraMap A (CechLoc a s))).mul (IsLocalization.Away.algebraMap_isUnit _)
  { toRingHom := IsLocalization.Away.lift (cechProd a (insert i₀ s)) hu'
    commutes' := fun r => by simp }

noncomputable def cechRetract {A : Type} [CommRing A] {m : ℕ} (a : Fin m → A)
    (i₀ : Fin m) (hu : IsUnit (a i₀)) :
    cechComplex a ⟶ (CochainComplex.singleFunctor (ModuleCat.{0} A) 0).obj (ModuleCat.of A A) where
  f p :=
    if hp : p = 0 then
      ModuleCat.ofHom
        { toFun := fun α => cechUnloc₀ a i₀ hu (α ⟨{i₀}, hp ▸ le_rfl, by subst hp; simp⟩)
          map_add' := fun α β => map_add (cechUnloc₀ a i₀ hu) _ _
          map_smul' := fun r α => by
            change cechUnloc₀ a i₀ hu (r • α ⟨{i₀}, hp ▸ le_rfl, by subst hp; simp⟩) = _
            exact map_smul (cechUnloc₀ a i₀ hu) r _ } ≫
        (HomologicalComplex.singleObjXIsoOfEq (ComplexShape.up ℤ) 0 (ModuleCat.of A A) p hp).inv
    else 0
  comm' p q hpq := by
    have _ : p + 1 = q := hpq
    by_cases hp : p = 0
    · subst hp
      rw [dif_pos rfl, dif_neg (by omega), comp_zero]
      have hzero : ((CochainComplex.singleFunctor (ModuleCat.{0} A) 0).obj (ModuleCat.of A A)).d 0 q = 0 := rfl
      rw [hzero, comp_zero]
    · rw [dif_neg hp, zero_comp]
      by_cases hq : q = 0
      · subst hq
        rw [dif_pos rfl]
        have hsub : Subsingleton ((cechComplex a).X p) := by
          refine ⟨fun α β => ?_⟩
          funext s
          exfalso
          have := s.2.1; omega
        apply ModuleCat.hom_ext; apply LinearMap.ext; intro α
        rw [Subsingleton.elim α 0, map_zero, map_zero]
      · rw [dif_neg hq, comp_zero]

noncomputable def cechContractHomotopyMap {A : Type} [CommRing A] {m : ℕ} (a : Fin m → A)
    (i₀ : Fin m) (hu : IsUnit (a i₀)) (p q : ℤ) :
    (cechComplex a).X p ⟶ (cechComplex a).X q :=
  if hpq : q + 1 = p then
    ModuleCat.ofHom
      { toFun := fun α s =>
          if hi₀ : i₀ ∈ s.1 then 0
          else
            let s' : CechIndex m p :=
              ⟨insert i₀ s.1, by have h1 : 0 ≤ q := s.2.1; omega,
                by rw [Finset.card_insert_of_notMem hi₀]; have h2 : (s.1.card : ℤ) = q + 1 := s.2.2; omega⟩
            ((-1 : A) ^ ((insert i₀ s.1).filter (· < i₀)).card) •
              cechUnloc a i₀ hu s.1 hi₀ (α s')
        map_add' := fun α β => by
          funext s
          by_cases hi₀ : i₀ ∈ s.1
          · simp [dif_pos hi₀]
          · simp only [dif_neg hi₀, Pi.add_apply, map_add, smul_add]
        map_smul' := fun r α => by
          funext s
          by_cases hi₀ : i₀ ∈ s.1
          · simp [dif_pos hi₀]
          · simp only [dif_neg hi₀, Pi.smul_apply, map_smul, RingHom.id_apply]
            exact smul_comm ((-1 : A) ^ ((insert i₀ s.1).filter (· < i₀)).card) r _ }
  else 0

lemma cechContractHomotopyMap_succ {A : Type} [CommRing A] {m : ℕ} (a : Fin m → A)
    (i₀ : Fin m) (hu : IsUnit (a i₀)) (k : ℤ) (α : (cechComplex a).X (k + 1)) (s : CechIndex m k) :
    cechContractHomotopyMap a i₀ hu (k + 1) k α s =
      if hi₀ : i₀ ∈ s.1 then 0 else
        ((-1 : A) ^ ((insert i₀ s.1).filter (· < i₀)).card) •
          cechUnloc a i₀ hu s.1 hi₀ (α ⟨insert i₀ s.1, by have := s.2.1; omega, by
            have := s.2.2; rw [Finset.card_insert_of_notMem hi₀]; omega⟩) := by
  dsimp only [cechContractHomotopyMap]
  erw [dif_pos rfl]
  rfl

lemma cechDiff_succ {A : Type} [CommRing A] {m : ℕ} (a : Fin m → A) (k k₁ : ℤ)
    (hk : 0 ≤ k) (hk₁ : k + 1 = k₁)
    (α : (cechComplex a).X k) (s : CechIndex m k₁) :
    (cechComplex a).d k k₁ α s =
      ∑ j : Fin m, if hj : j ∈ s.1 then
        ((-1 : A) ^ (s.1.filter (· < j)).card) •
          cechRes a (Finset.erase_subset j s.1)
            (α ⟨s.1.erase j, hk, by
              have hpos : 1 ≤ s.1.card := Finset.card_pos.mpr ⟨j, hj⟩
              have h2 : (s.1.card : ℤ) = k₁ + 1 := s.2.2
              rw [Finset.card_erase_of_mem hj, Nat.cast_sub hpos]; omega⟩)
      else 0 := by
  dsimp only [cechComplex, cechDiff]
  rw [dif_pos hk₁]
  exact dif_pos hk

noncomputable def cechContractHomotopy {A : Type} [CommRing A] {m : ℕ} (a : Fin m → A)
    (i₀ : Fin m) (hu : IsUnit (a i₀)) :
    Homotopy (𝟙 (cechComplex a)) (cechRetract a i₀ hu ≫ cechUnit a) where
  hom := cechContractHomotopyMap a i₀ hu
  zero i j hij := by
    dsimp only [cechContractHomotopyMap]
    exact dif_neg hij
  comm p := by
    have hd1 := dNext_eq (C := cechComplex a) (D := cechComplex a)
      (cechContractHomotopyMap a i₀ hu) (by rfl : (ComplexShape.up ℤ).Rel p (p + 1))
    have hp1 := prevD_eq (C := cechComplex a) (D := cechComplex a)
      (cechContractHomotopyMap a i₀ hu) (by simp : (ComplexShape.up ℤ).Rel (p - 1) p)
    rw [hd1, hp1]
    apply ModuleCat.hom_ext; apply LinearMap.ext; intro α; funext s
    have h_alg_unloc₀ : ∀ (β : (cechComplex a).X 0) (s₁ : CechIndex m 0) (hs₁ : s₁.1 = {i₀}),
        algebraMap A (CechLoc a s₁.1) (cechUnloc₀ a i₀ hu (β ⟨{i₀}, le_rfl, by simp⟩)) = β s₁ := by
      rintro β ⟨s₁, h1, h2⟩ hs₁
      dsimp only at hs₁ ⊢
      subst hs₁
      have hhom : ((Algebra.ofId A (CechLoc a {i₀})).comp (cechUnloc₀ a i₀ hu)) =
          AlgHom.id A (CechLoc a {i₀}) := by
        apply IsLocalization.algHom_ext (Submonoid.powers (cechProd a {i₀}))
        ext
      exact AlgHom.congr_fun hhom (β ⟨{i₀}, h1, h2⟩)
    have h_unloc_res : ∀ (s₁ : Finset (Fin m)) (hi₀ : i₀ ∉ s₁) (x : CechLoc a s₁),
        cechUnloc a i₀ hu s₁ hi₀ (cechRes a (Finset.subset_insert i₀ s₁) x) = x := by
      intro s₁ hi₀ x
      have hhom : ((cechUnloc a i₀ hu s₁ hi₀).comp (cechRes a (Finset.subset_insert i₀ s₁))) =
          AlgHom.id A (CechLoc a s₁) := by
        apply IsLocalization.algHom_ext (Submonoid.powers (cechProd a s₁))
        ext
      exact AlgHom.congr_fun hhom x
    have h_res_unloc : ∀ (s₁ : Finset (Fin m)) (hi₀ : i₀ ∉ s₁) (x : CechLoc a (insert i₀ s₁)),
        cechRes a (Finset.subset_insert i₀ s₁) (cechUnloc a i₀ hu s₁ hi₀ x) = x := by
      intro s₁ hi₀ x
      have hhom : ((cechRes a (Finset.subset_insert i₀ s₁)).comp (cechUnloc a i₀ hu s₁ hi₀)) =
          AlgHom.id A (CechLoc a (insert i₀ s₁)) := by
        apply IsLocalization.algHom_ext (Submonoid.powers (cechProd a (insert i₀ s₁)))
        ext
      exact AlgHom.congr_fun hhom x
    have h_unloc_res_comm : ∀ (s₁ s₂ : Finset (Fin m)) (hs : s₁ ⊆ s₂) (hi₀₁ : i₀ ∉ s₁)
        (hi₀₂ : i₀ ∉ s₂) (x : CechLoc a (insert i₀ s₁)),
        cechRes a hs (cechUnloc a i₀ hu s₁ hi₀₁ x) =
          cechUnloc a i₀ hu s₂ hi₀₂ (cechRes a (Finset.insert_subset_insert i₀ hs) x) := by
      intro s₁ s₂ hs hi₀₁ hi₀₂ x
      have hhom : ((cechRes a hs).comp (cechUnloc a i₀ hu s₁ hi₀₁)) =
          ((cechUnloc a i₀ hu s₂ hi₀₂).comp (cechRes a (Finset.insert_subset_insert i₀ hs))) := by
        apply IsLocalization.algHom_ext (Submonoid.powers (cechProd a (insert i₀ s₁)))
        ext
      exact AlgHom.congr_fun hhom x
    have h_unloc_res_zero : ∀ (s₁ : Finset (Fin m)) (hi₀ : i₀ ∉ s₁) (x : CechLoc a {i₀}),
        cechUnloc a i₀ hu s₁ hi₀
          (cechRes a (Finset.singleton_subset_iff.mpr (Finset.mem_insert_self i₀ s₁)) x) =
        algebraMap A (CechLoc a s₁) (cechUnloc₀ a i₀ hu x) := by
      intro s₁ hi₀ x
      have hhom : ((cechUnloc a i₀ hu s₁ hi₀).comp
            (cechRes a (Finset.singleton_subset_iff.mpr (Finset.mem_insert_self i₀ s₁)))) =
          ((Algebra.ofId A (CechLoc a s₁)).comp (cechUnloc₀ a i₀ hu)) := by
        apply IsLocalization.algHom_ext (Submonoid.powers (cechProd a {i₀}))
        ext
      exact AlgHom.congr_fun hhom x
    have h0le : 0 ≤ p := s.2.1
    rcases eq_or_lt_of_le h0le with rfl | hpos
    · -- p = 0
      change α s =
        cechContractHomotopyMap a i₀ hu 1 0 ((cechComplex a).d 0 1 α) s +
        (cechComplex a).d (-1) 0 (cechContractHomotopyMap a i₀ hu 0 (-1) α) s +
        ((cechRetract a i₀ hu).f 0 ≫ (cechUnit a).f 0) α s
      have hprev0 : (cechComplex a).d (-1) 0 (cechContractHomotopyMap a i₀ hu 0 (-1) α) s = 0 := by
        have h_arg0 : cechContractHomotopyMap a i₀ hu 0 (-1) α = 0 := by
          funext t; exfalso; have := t.2.1; omega
        rw [h_arg0, map_zero]
        rfl
      rw [hprev0, add_zero]
      have hcard1 : s.1.card = 1 := by have h2 : (s.1.card : ℤ) = 0 + 1 := s.2.2; omega
      obtain ⟨j, hj_eq⟩ := Finset.card_eq_one.mp hcard1
      have hret : ((cechRetract a i₀ hu).f 0 ≫ (cechUnit a).f 0) α s =
          algebraMap A (CechLoc a s.1) (cechUnloc₀ a i₀ hu (α ⟨{i₀}, le_rfl, by simp⟩)) := by
        dsimp only [cechRetract, cechUnit]
        rw [dif_pos rfl, dif_pos rfl]
        rfl
      rw [hret]
      by_cases hji : j = i₀
      · have hs_eq_i₀ : s.1 = {i₀} := hj_eq.trans (by rw [hji])
        have hi₀_mem : i₀ ∈ s.1 := by rw [hs_eq_i₀]; exact Finset.mem_singleton_self i₀
        have hhom0 : cechContractHomotopyMap a i₀ hu 1 0 ((cechComplex a).d 0 1 α) s = 0 := by
          change cechContractHomotopyMap a i₀ hu ((0 : ℤ) + 1) 0 ((cechComplex a).d 0 1 α) s = 0
          rw [cechContractHomotopyMap_succ a i₀ hu 0, dif_pos hi₀_mem]
        have hz0 : (0 : CechLoc a s.1) +
            algebraMap A (CechLoc a s.1) (cechUnloc₀ a i₀ hu (α ⟨{i₀}, le_rfl, by simp⟩)) =
            algebraMap A (CechLoc a s.1) (cechUnloc₀ a i₀ hu (α ⟨{i₀}, le_rfl, by simp⟩)) :=
          zero_add _
        rw [hhom0, hz0]
        exact (h_alg_unloc₀ α s hs_eq_i₀).symm
      · have hi₀_not : i₀ ∉ s.1 := by rw [hj_eq, Finset.mem_singleton]; exact Ne.symm hji
        have hhom_eq : cechContractHomotopyMap a i₀ hu 1 0 ((cechComplex a).d 0 1 α) s =
            ((-1 : A) ^ ((insert i₀ s.1).filter (· < i₀)).card) •
              cechUnloc a i₀ hu s.1 hi₀_not ((cechComplex a).d 0 1 α
                ⟨insert i₀ s.1, zero_le_one, by rw [Finset.card_insert_of_notMem hi₀_not, hcard1]; rfl⟩) := by
          change cechContractHomotopyMap a i₀ hu ((0 : ℤ) + 1) 0 ((cechComplex a).d 0 1 α) s = _
          rw [cechContractHomotopyMap_succ a i₀ hu 0, dif_neg hi₀_not]
        rw [hhom_eq]
        let s' : Finset (Fin m) := insert i₀ s.1
        have hs'_eq : s' = {i₀, j} := by simp [s', hj_eq]
        have hi₀_s' : i₀ ∈ s' := Finset.mem_insert_self i₀ s.1
        have hj_s' : j ∈ s' := hs'_eq ▸ by simp
        have hs'_card : s'.card = 2 := by
          dsimp only [s']; rw [Finset.card_insert_of_notMem hi₀_not, hcard1]
        have hd_expand :
            (cechComplex a).d 0 1 α ⟨s', zero_le_one, by rw [hs'_card]; rfl⟩ =
            ((-1 : A) ^ (s'.filter (· < i₀)).card) •
              cechRes a (Finset.erase_subset i₀ s')
                (α ⟨s'.erase i₀, le_rfl, by rw [Finset.card_erase_of_mem hi₀_s', hs'_card]; rfl⟩) +
            ((-1 : A) ^ (s'.filter (· < j)).card) •
              cechRes a (Finset.erase_subset j s')
                (α ⟨s'.erase j, le_rfl, by rw [Finset.card_erase_of_mem hj_s', hs'_card]; rfl⟩) := by
          rw [cechDiff_succ a 0 1 le_rfl (by omega)]
          have hsum0 : ∀ (f : Fin m → CechLoc a s'),
              (∀ k ∈ (Finset.univ.erase i₀).erase j, f k = 0) →
              ∑ k : Fin m, f k = f i₀ + f j := by
            intro f hf
            rw [← Finset.add_sum_erase Finset.univ f (Finset.mem_univ i₀)]
            rw [← Finset.add_sum_erase (Finset.univ.erase i₀) f (Finset.mem_erase.mpr ⟨hji, Finset.mem_univ j⟩)]
            rw [Finset.sum_eq_zero hf, add_zero]
          rw [hsum0]
          · rw [dif_pos hi₀_s', dif_pos hj_s']
          · intro k hk
            have hk1 := Finset.mem_erase.mp hk
            have hk2 := Finset.mem_erase.mp hk1.2
            refine dif_neg fun hmem => ?_
            have hmem' : k ∈ s' := hmem
            rw [hs'_eq] at hmem'
            simp [hk1.1, hk2.1] at hmem'
        rw [hd_expand, map_add, map_smul, map_smul, smul_add, smul_smul, smul_smul, ← pow_add, ← pow_add]
        have hs_erase_i : s'.erase i₀ = s.1 := Finset.erase_insert hi₀_not
        have hs_erase_j : s'.erase j = {i₀} := by
          ext x
          by_cases hxi : x = i₀ <;> by_cases hxj : x = j <;>
            simp [hs'_eq, Finset.mem_erase, Finset.mem_insert, hxi, hxj, hji, Ne.symm hji]
        have hres_cast : ∀ (u₁ u₂ : CechIndex m 0) (hu_eq : u₁ = u₂)
            (hle₁ : u₁.1 ⊆ s') (hle₂ : u₂.1 ⊆ s'),
            cechRes a hle₁ (α u₁) = cechRes a hle₂ (α u₂) := by
          rintro u₁ _ rfl hle₁ hle₂; rfl
        have hterm1 : cechUnloc a i₀ hu s.1 hi₀_not (cechRes a (Finset.erase_subset i₀ s')
            (α ⟨s'.erase i₀, le_rfl, by rw [Finset.card_erase_of_mem hi₀_s', hs'_card]; rfl⟩)) = α s := by
          have hsub : (⟨s'.erase i₀, le_rfl, by rw [Finset.card_erase_of_mem hi₀_s', hs'_card]; rfl⟩ : CechIndex m 0) = s :=
            Subtype.ext hs_erase_i
          rw [hres_cast _ s hsub (Finset.erase_subset i₀ s') (Finset.subset_insert i₀ s.1), h_unloc_res]
        have hterm2 : cechUnloc a i₀ hu s.1 hi₀_not (cechRes a (Finset.erase_subset j s')
            (α ⟨s'.erase j, le_rfl, by rw [Finset.card_erase_of_mem hj_s', hs'_card]; rfl⟩)) =
            algebraMap A (CechLoc a s.1) (cechUnloc₀ a i₀ hu (α ⟨{i₀}, le_rfl, by simp⟩)) := by
          have hsub : (⟨s'.erase j, le_rfl, by rw [Finset.card_erase_of_mem hj_s', hs'_card]; rfl⟩ : CechIndex m 0) =
              ⟨{i₀}, le_rfl, by simp⟩ := Subtype.ext hs_erase_j
          rw [hres_cast _ ⟨{i₀}, le_rfl, by simp⟩ hsub (Finset.erase_subset j s')
            (Finset.singleton_subset_iff.mpr (Finset.mem_insert_self i₀ s.1)), h_unloc_res_zero]
        rw [hterm1, hterm2]
        have hp1_even : ((-1 : A) ^ ((s'.filter (· < i₀)).card + (s'.filter (· < i₀)).card)) = 1 := by
          rw [← two_mul, pow_mul, neg_one_sq, one_pow]
        have hp2_odd : ((-1 : A) ^ ((s'.filter (· < i₀)).card + (s'.filter (· < j)).card)) = -1 := by
          rcases lt_or_gt_of_ne hji with hlt | hgt
          · have hf1 : s'.filter (· < j) = ∅ := by
              ext x; simp [hs'_eq]; rintro (rfl | rfl) <;> omega
            have hf2 : s'.filter (· < i₀) = {j} := by
              ext x; simp [hs'_eq]; constructor
              · rintro ⟨rfl | rfl, hx⟩ <;> [omega; rfl]
              · rintro rfl; exact ⟨Or.inr rfl, hlt⟩
            rw [hf1, hf2, Finset.card_empty, Finset.card_singleton]; norm_num
          · have hf1 : s'.filter (· < i₀) = ∅ := by
              ext x; simp [hs'_eq]; rintro (rfl | rfl) <;> omega
            have hf2 : s'.filter (· < j) = {i₀} := by
              ext x; simp [hs'_eq]; constructor
              · rintro ⟨rfl | rfl, hx⟩ <;> [rfl; omega]
              · rintro rfl; exact ⟨Or.inl rfl, hgt⟩
            rw [hf1, hf2, Finset.card_empty, Finset.card_singleton]; norm_num
        rw [hp1_even, one_smul, hp2_odd, neg_smul, one_smul]
        abel
    · -- p > 0
      change α s =
        cechContractHomotopyMap a i₀ hu (p + 1) p ((cechComplex a).d p (p + 1) α) s +
        (cechComplex a).d (p - 1) p (cechContractHomotopyMap a i₀ hu p (p - 1) α) s +
        ((cechRetract a i₀ hu).f p ≫ (cechUnit a).f p) α s
      have hret0 : ((cechRetract a i₀ hu).f p ≫ (cechUnit a).f p) α s = 0 := by
        dsimp only [cechRetract, cechUnit]
        rw [dif_neg (by omega : p ≠ 0), dif_neg (by omega : p ≠ 0)]
        simp; rfl
      rw [hret0, add_zero]
      have hp1_nonneg : 0 ≤ p - 1 := by omega
      by_cases hi₀ : i₀ ∈ s.1
      · have hdnext0 : cechContractHomotopyMap a i₀ hu (p + 1) p ((cechComplex a).d p (p + 1) α) s = 0 := by
          rw [cechContractHomotopyMap_succ a i₀ hu p, dif_pos hi₀]
        rw [hdnext0, zero_add]
        have hp_eq : p = (p - 1) + 1 := (sub_add_cancel p 1).symm
        have hd_prev : (cechComplex a).d (p - 1) p (cechContractHomotopyMap a i₀ hu p (p - 1) α) s =
            ∑ j : Fin m, if hj : j ∈ s.1 then
              ((-1 : A) ^ (s.1.filter (· < j)).card) •
                cechRes a (Finset.erase_subset j s.1)
                  (cechContractHomotopyMap a i₀ hu ((p - 1) + 1) (p - 1) (hp_eq ▸ α)
                    ⟨s.1.erase j, hp1_nonneg, by
                      have hpos_s : 1 ≤ s.1.card := Finset.card_pos.mpr ⟨j, hj⟩
                      have h2 : (s.1.card : ℤ) = p + 1 := s.2.2
                      rw [Finset.card_erase_of_mem hj, Nat.cast_sub hpos_s]; omega⟩)
            else 0 := by
          dsimp only [cechComplex, cechDiff]
          rw [dif_pos (by omega : (p - 1) + 1 = p)]
          change (if hp : 0 ≤ p - 1 then _ else 0) = _
          rw [dif_pos hp1_nonneg]
          refine Finset.sum_congr rfl fun j _ => ?_
          by_cases hjs : j ∈ s.1
          · simp only [dif_pos hjs]
            have hgen : ∀ {q : ℤ} (hq : q = (p - 1) + 1) (β : (cechComplex a).X q) t,
                cechContractHomotopyMap a i₀ hu q (p - 1) β t =
                  cechContractHomotopyMap a i₀ hu ((p - 1) + 1) (p - 1) (hq ▸ β) t := by
              rintro q rfl β t; rfl
            refine congr_arg _ (congr_arg _ (hgen hp_eq α _))
          · simp only [dif_neg hjs]
        rw [hd_prev, Finset.sum_eq_single i₀]
        · rw [dif_pos hi₀]
          have hcard_er : ((s.1.erase i₀).card : ℤ) = p - 1 + 1 := by
            have hpos_s : 1 ≤ s.1.card := Finset.card_pos.mpr ⟨i₀, hi₀⟩
            have h2 : (s.1.card : ℤ) = p + 1 := s.2.2
            rw [Finset.card_erase_of_mem hi₀, Nat.cast_sub hpos_s]; omega
          have hhom_val : cechContractHomotopyMap a i₀ hu ((p - 1) + 1) (p - 1) (hp_eq ▸ α)
              ⟨s.1.erase i₀, hp1_nonneg, hcard_er⟩ =
              ((-1 : A) ^ ((insert i₀ (s.1.erase i₀)).filter (· < i₀)).card) •
                cechUnloc a i₀ hu (s.1.erase i₀) (Finset.notMem_erase i₀ s.1)
                  (α ⟨insert i₀ (s.1.erase i₀), h0le, by
                    have hpos_s : 1 ≤ s.1.card := Finset.card_pos.mpr ⟨i₀, hi₀⟩
                    rw [Finset.card_insert_of_notMem (Finset.notMem_erase i₀ s.1),
                        Finset.card_erase_of_mem hi₀, Nat.cast_add, Nat.cast_one, Nat.cast_sub hpos_s]; omega⟩) := by
            rw [cechContractHomotopyMap_succ, dif_neg (Finset.notMem_erase i₀ s.1)]
            dsimp only
            have hgen : ∀ {q : ℤ} (hq : q = (p - 1) + 1) (β : (cechComplex a).X q)
                (u : Finset (Fin m)) (hu1 : 0 ≤ (p - 1) + 1) (hu2 : (u.card : ℤ) = ((p - 1) + 1) + 1)
                (hq1 : 0 ≤ q) (hq2 : (u.card : ℤ) = q + 1),
                (hq ▸ β) ⟨u, hu1, hu2⟩ = β ⟨u, hq1, hq2⟩ := by
              rintro q rfl β u hu1 hu2 hq1 hq2; rfl
            refine congr_arg _ (congr_arg _ (hgen hp_eq α (insert i₀ (s.1.erase i₀))
              (by omega)
              (by
                have hpos_s : 1 ≤ s.1.card := Finset.card_pos.mpr ⟨i₀, hi₀⟩
                rw [Finset.card_insert_of_notMem (Finset.notMem_erase i₀ s.1),
                  Finset.card_erase_of_mem hi₀, Nat.cast_add, Nat.cast_one, Nat.cast_sub hpos_s]
                omega)
              h0le
              (by
                have hpos_s : 1 ≤ s.1.card := Finset.card_pos.mpr ⟨i₀, hi₀⟩
                rw [Finset.card_insert_of_notMem (Finset.notMem_erase i₀ s.1),
                  Finset.card_erase_of_mem hi₀, Nat.cast_add, Nat.cast_one, Nat.cast_sub hpos_s]
                omega)))
          rw [hhom_val, map_smul, smul_smul, ← pow_add]
          have hset : insert i₀ (s.1.erase i₀) = s.1 := Finset.insert_erase hi₀
          have hres : cechRes a (Finset.erase_subset i₀ s.1)
              (cechUnloc a i₀ hu (s.1.erase i₀) (Finset.notMem_erase i₀ s.1)
                (α ⟨insert i₀ (s.1.erase i₀), h0le, by
                  have hpos_s : 1 ≤ s.1.card := Finset.card_pos.mpr ⟨i₀, hi₀⟩
                  rw [Finset.card_insert_of_notMem (Finset.notMem_erase i₀ s.1),
                      Finset.card_erase_of_mem hi₀, Nat.cast_add, Nat.cast_one, Nat.cast_sub hpos_s]; omega⟩)) = α s := by
            have h_res_alpha : ∀ (t₁ t₂ : Finset (Fin m)) (hi : i₀ ∉ t₁) (hs_eq : insert i₀ t₁ = t₂)
                (hle : t₁ ⊆ t₂) (x : CechLoc a t₂),
                cechRes a hle (cechUnloc a i₀ hu t₁ hi (hs_eq.symm ▸ x)) = x := by
              rintro t₁ _ hi rfl hle x
              exact h_res_unloc t₁ hi x
            have ha_eq : ∀ (t₁ t₂ : CechIndex m p) (ht : t₁.1 = t₂.1),
                α t₁ = ht.symm ▸ α t₂ := by
              intro t₁ t₂ ht
              have : t₁ = t₂ := Subtype.ext ht
              subst this; rfl
            rw [ha_eq _ s hset]
            exact h_res_alpha (s.1.erase i₀) s.1 (Finset.notMem_erase i₀ s.1) hset
              (Finset.erase_subset i₀ s.1) (α s)
          rw [hres, hset, ← two_mul, pow_mul, neg_one_sq, one_pow, one_smul]
        · intro j _ hj
          by_cases hjs : j ∈ s.1
          · rw [dif_pos hjs]
            have hcard_er : ((s.1.erase j).card : ℤ) = p - 1 + 1 := by
              have hpos_s : 1 ≤ s.1.card := Finset.card_pos.mpr ⟨j, hjs⟩
              have h2 : (s.1.card : ℤ) = p + 1 := s.2.2
              rw [Finset.card_erase_of_mem hjs, Nat.cast_sub hpos_s]; omega
            have hhom0 : cechContractHomotopyMap a i₀ hu ((p - 1) + 1) (p - 1) (hp_eq ▸ α)
                ⟨s.1.erase j, hp1_nonneg, hcard_er⟩ = 0 := by
              rw [cechContractHomotopyMap_succ, dif_pos (Finset.mem_erase.mpr ⟨Ne.symm hj, hi₀⟩)]
            rw [hhom0, map_zero, smul_zero]
          · rw [dif_neg hjs]
        · intro h; exact absurd (Finset.mem_univ i₀) h
      · -- i₀ ∉ s.1, p > 0
        let s' : Finset (Fin m) := insert i₀ s.1
        have hp1_le : 0 ≤ p + 1 := by omega
        have hs'p : (s'.card : ℤ) = p + 1 + 1 := by
          rw [Finset.card_insert_of_notMem hi₀]
          have h2 : (s.1.card : ℤ) = p + 1 := s.2.2; omega
        let S' : CechIndex m (p + 1) := ⟨s', hp1_le, hs'p⟩
        have hhom_eq : cechContractHomotopyMap a i₀ hu (p + 1) p ((cechComplex a).d p (p + 1) α) s =
            ((-1 : A) ^ (s'.filter (· < i₀)).card) •
              cechUnloc a i₀ hu s.1 hi₀ ((cechComplex a).d p (p + 1) α S') := by
          rw [cechContractHomotopyMap_succ a i₀ hu p, dif_neg hi₀]
        rw [hhom_eq]
        have hd_expand : (cechComplex a).d p (p + 1) α S' =
            ∑ j : Fin m, if hj : j ∈ s' then
              ((-1 : A) ^ (s'.filter (· < j)).card) •
                cechRes a (Finset.erase_subset j s')
                  (α ⟨s'.erase j, h0le, by
                    have hpos_s : 1 ≤ s'.card := Finset.card_pos.mpr ⟨j, hj⟩
                    rw [Finset.card_erase_of_mem hj, Nat.cast_sub hpos_s]; omega⟩)
            else 0 := cechDiff_succ a p (p + 1) h0le rfl α S'
        rw [hd_expand, map_sum, Finset.smul_sum]
        rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i₀)]
        have hi₀_s' : i₀ ∈ s' := Finset.mem_insert_self i₀ s.1
        have hdiag_t1 :
            ((-1 : A) ^ (s'.filter (· < i₀)).card) •
              cechUnloc a i₀ hu s.1 hi₀
                (if hj : i₀ ∈ s' then
                  ((-1 : A) ^ (s'.filter (· < i₀)).card) •
                    cechRes a (Finset.erase_subset i₀ s')
                      (α ⟨s'.erase i₀, h0le, by
                        have hpos_s : 1 ≤ s'.card := Finset.card_pos.mpr ⟨i₀, hj⟩
                        rw [Finset.card_erase_of_mem hj, Nat.cast_sub hpos_s]; omega⟩)
                else 0) = α s := by
          rw [dif_pos hi₀_s', map_smul, smul_smul, ← pow_add, ← two_mul, pow_mul, neg_one_sq,
            one_pow, one_smul]
          have hr_gen : ∀ (u₁ u₂ : CechIndex m p), u₁ = u₂ →
              ∀ (hle₁ : u₁.1 ⊆ s') (hle₂ : u₂.1 ⊆ s'),
                cechRes a hle₁ (α u₁) = cechRes a hle₂ (α u₂) := by
            rintro u₁ _ rfl hle₁ hle₂; rfl
          have hr := hr_gen ⟨s'.erase i₀, h0le, by
              have hpos_s : 1 ≤ s'.card := Finset.card_pos.mpr ⟨i₀, hi₀_s'⟩
              rw [Finset.card_erase_of_mem hi₀_s', Nat.cast_sub hpos_s]; omega⟩
            s (Subtype.ext (Finset.erase_insert hi₀))
            (Finset.erase_subset i₀ s') (Finset.subset_insert i₀ s.1)
          rw [hr, h_unloc_res]
        rw [hdiag_t1]
        have hp_eq : p = (p - 1) + 1 := (sub_add_cancel p 1).symm
        have hd2_expand : (cechComplex a).d (p - 1) p (cechContractHomotopyMap a i₀ hu p (p - 1) α) s =
            ∑ j : Fin m, if hj : j ∈ s.1 then
              ((-1 : A) ^ ((s.1.filter (· < j)).card + ((insert i₀ (s.1.erase j)).filter (· < i₀)).card)) •
                cechRes a (Finset.erase_subset j s.1)
                  (cechUnloc a i₀ hu (s.1.erase j) (fun hm => hi₀ (Finset.mem_erase.mp hm).2)
                    (α ⟨insert i₀ (s.1.erase j), h0le, by
                      have hpos_s : 1 ≤ s.1.card := Finset.card_pos.mpr ⟨j, hj⟩
                      rw [Finset.card_insert_of_notMem (fun hm => hi₀ (Finset.mem_erase.mp hm).2),
                          Finset.card_erase_of_mem hj, Nat.cast_add, Nat.cast_one, Nat.cast_sub hpos_s]; omega⟩))
            else 0 := by
          dsimp only [cechComplex, cechDiff]
          rw [dif_pos (by omega : (p - 1) + 1 = p)]
          change (if hp : 0 ≤ p - 1 then _ else 0) = _
          rw [dif_pos hp1_nonneg]
          refine Finset.sum_congr rfl fun j _ => ?_
          by_cases hjs : j ∈ s.1
          · simp only [dif_pos hjs]
            have hi₀j : i₀ ∉ s.1.erase j := fun hm => hi₀ (Finset.mem_erase.mp hm).2
            have hcard_er : ((s.1.erase j).card : ℤ) = p - 1 + 1 := by
              have hpos_s : 1 ≤ s.1.card := Finset.card_pos.mpr ⟨j, hjs⟩
              have h2 : (s.1.card : ℤ) = p + 1 := s.2.2
              rw [Finset.card_erase_of_mem hjs, Nat.cast_sub hpos_s]; omega
            have hhom_j : cechContractHomotopyMap a i₀ hu p (p - 1) α ⟨s.1.erase j, hp1_nonneg, hcard_er⟩ =
                ((-1 : A) ^ ((insert i₀ (s.1.erase j)).filter (· < i₀)).card) •
                  cechUnloc a i₀ hu (s.1.erase j) hi₀j
                    (α ⟨insert i₀ (s.1.erase j), h0le, by
                      have hpos_s : 1 ≤ s.1.card := Finset.card_pos.mpr ⟨j, hjs⟩
                      rw [Finset.card_insert_of_notMem hi₀j, Finset.card_erase_of_mem hjs,
                        Nat.cast_add, Nat.cast_one, Nat.cast_sub hpos_s]; omega⟩) := by
              have hgen : ∀ {q : ℤ} (hq : q = (p - 1) + 1) (β : (cechComplex a).X q) t,
                  cechContractHomotopyMap a i₀ hu q (p - 1) β t =
                    cechContractHomotopyMap a i₀ hu ((p - 1) + 1) (p - 1) (hq ▸ β) t := by
                rintro q rfl β t; rfl
              rw [hgen hp_eq α, cechContractHomotopyMap_succ, dif_neg hi₀j]
              dsimp only
              have hgen2 : ∀ {q : ℤ} (hq : q = (p - 1) + 1) (β : (cechComplex a).X q)
                  (u : Finset (Fin m)) (hu1 : 0 ≤ (p - 1) + 1) (hu2 : (u.card : ℤ) = ((p - 1) + 1) + 1)
                  (hq1 : 0 ≤ q) (hq2 : (u.card : ℤ) = q + 1),
                  (hq ▸ β) ⟨u, hu1, hu2⟩ = β ⟨u, hq1, hq2⟩ := by
                rintro q rfl β u hu1 hu2 hq1 hq2; rfl
              refine congr_arg _ (congr_arg _ (hgen2 hp_eq α (insert i₀ (s.1.erase j))
                (by omega)
                (by
                  have hpos_s : 1 ≤ s.1.card := Finset.card_pos.mpr ⟨j, hjs⟩
                  rw [Finset.card_insert_of_notMem hi₀j, Finset.card_erase_of_mem hjs,
                    Nat.cast_add, Nat.cast_one, Nat.cast_sub hpos_s]
                  omega)
                h0le
                (by
                  have hpos_s : 1 ≤ s.1.card := Finset.card_pos.mpr ⟨j, hjs⟩
                  rw [Finset.card_insert_of_notMem hi₀j, Finset.card_erase_of_mem hjs,
                    Nat.cast_add, Nat.cast_one, Nat.cast_sub hpos_s]
                  omega)))
            erw [hhom_j]
            rw [map_smul, smul_smul, ← pow_add]
          · simp only [dif_neg hjs]
        rw [hd2_expand]
        have hd2_i0 :
            (∑ j : Fin m, if hj : j ∈ s.1 then
              ((-1 : A) ^ ((s.1.filter (· < j)).card + ((insert i₀ (s.1.erase j)).filter (· < i₀)).card)) •
                cechRes a (Finset.erase_subset j s.1)
                  (cechUnloc a i₀ hu (s.1.erase j) (fun hm => hi₀ (Finset.mem_erase.mp hm).2)
                    (α ⟨insert i₀ (s.1.erase j), h0le, by
                      have hpos_s : 1 ≤ s.1.card := Finset.card_pos.mpr ⟨j, hj⟩
                      rw [Finset.card_insert_of_notMem (fun hm => hi₀ (Finset.mem_erase.mp hm).2),
                          Finset.card_erase_of_mem hj, Nat.cast_add, Nat.cast_one, Nat.cast_sub hpos_s]; omega⟩))
            else 0) =
            ∑ j ∈ Finset.univ.erase i₀, if hj : j ∈ s.1 then
              ((-1 : A) ^ ((s.1.filter (· < j)).card + ((insert i₀ (s.1.erase j)).filter (· < i₀)).card)) •
                cechRes a (Finset.erase_subset j s.1)
                  (cechUnloc a i₀ hu (s.1.erase j) (fun hm => hi₀ (Finset.mem_erase.mp hm).2)
                    (α ⟨insert i₀ (s.1.erase j), h0le, by
                      have hpos_s : 1 ≤ s.1.card := Finset.card_pos.mpr ⟨j, hj⟩
                      rw [Finset.card_insert_of_notMem (fun hm => hi₀ (Finset.mem_erase.mp hm).2),
                          Finset.card_erase_of_mem hj, Nat.cast_add, Nat.cast_one, Nat.cast_sub hpos_s]; omega⟩))
            else 0 := by
          rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i₀), dif_neg hi₀, zero_add]
        rw [hd2_i0, add_assoc]
        suffices hcancel :
            (∑ j ∈ Finset.univ.erase i₀,
              ((-1 : A) ^ (s'.filter (· < i₀)).card) •
                cechUnloc a i₀ hu s.1 hi₀
                  (if hj : j ∈ s' then
                    ((-1 : A) ^ (s'.filter (· < j)).card) •
                      cechRes a (Finset.erase_subset j s')
                        (α ⟨s'.erase j, h0le, by
                          have hpos_s : 1 ≤ s'.card := Finset.card_pos.mpr ⟨j, hj⟩
                          rw [Finset.card_erase_of_mem hj, Nat.cast_sub hpos_s]; omega⟩)
                  else 0)) +
            (∑ j ∈ Finset.univ.erase i₀, if hj : j ∈ s.1 then
              ((-1 : A) ^ ((s.1.filter (· < j)).card + ((insert i₀ (s.1.erase j)).filter (· < i₀)).card)) •
                cechRes a (Finset.erase_subset j s.1)
                  (cechUnloc a i₀ hu (s.1.erase j) (fun hm => hi₀ (Finset.mem_erase.mp hm).2)
                    (α ⟨insert i₀ (s.1.erase j), h0le, by
                      have hpos_s : 1 ≤ s.1.card := Finset.card_pos.mpr ⟨j, hj⟩
                      rw [Finset.card_insert_of_notMem (fun hm => hi₀ (Finset.mem_erase.mp hm).2),
                          Finset.card_erase_of_mem hj, Nat.cast_add, Nat.cast_one, Nat.cast_sub hpos_s]; omega⟩))
            else 0) = 0 by
          rw [hcancel, add_zero]
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_eq_zero fun j hj_er => ?_
        have hji₀ : j ≠ i₀ := (Finset.mem_erase.mp hj_er).1
        by_cases hjs : j ∈ s.1
        · have hjs' : j ∈ s' := Finset.mem_insert_of_mem hjs
          have hi₀j : i₀ ∉ s.1.erase j := fun hm => hi₀ (Finset.mem_erase.mp hm).2
          rw [dif_pos hjs', dif_pos hjs, map_smul, smul_smul, ← pow_add]
          have hset : s'.erase j = insert i₀ (s.1.erase j) := by
            ext x
            by_cases hxi : x = i₀
            · simp [s', Finset.mem_erase, Finset.mem_insert, hxi, hji₀.symm]
            · simp [s', Finset.mem_erase, Finset.mem_insert, hxi]
          let s1_j : CechIndex m p := ⟨s'.erase j, h0le, by
            have hpos_s : 1 ≤ s'.card := Finset.card_pos.mpr ⟨j, hjs'⟩
            rw [Finset.card_erase_of_mem hjs', Nat.cast_sub hpos_s]; omega⟩
          let s2_j : CechIndex m p := ⟨insert i₀ (s.1.erase j), h0le, by
            have hpos_s : 1 ≤ s.1.card := Finset.card_pos.mpr ⟨j, hjs⟩
            rw [Finset.card_insert_of_notMem hi₀j, Finset.card_erase_of_mem hjs, Nat.cast_add,
              Nat.cast_one, Nat.cast_sub hpos_s]; omega⟩
          have hcomm_res : cechUnloc a i₀ hu s.1 hi₀
              (cechRes a (Finset.erase_subset j s') (α s1_j)) =
              cechRes a (Finset.erase_subset j s.1)
                (cechUnloc a i₀ hu (s.1.erase j) hi₀j (α s2_j)) := by
            have hr_gen : ∀ (u₁ u₂ : CechIndex m p), u₁ = u₂ →
                ∀ (h₁ : u₁.1 ⊆ s') (h₂ : u₂.1 ⊆ s'),
                  cechRes a h₁ (α u₁) = cechRes a h₂ (α u₂) := by
              rintro u₁ _ rfl h₁ h₂; rfl
            have h1 := hr_gen s1_j s2_j (Subtype.ext hset)
              (Finset.erase_subset j s') (Finset.insert_subset_insert i₀ (Finset.erase_subset j s.1))
            rw [h1, h_unloc_res_comm (s.1.erase j) s.1 (Finset.erase_subset j s.1) hi₀j hi₀]
          rw [hcomm_res, ← add_smul]
          have hsign : ((-1 : A) ^ ((s'.filter (· < i₀)).card + (s'.filter (· < j)).card)) +
              ((-1 : A) ^ ((s.1.filter (· < j)).card + ((insert i₀ (s.1.erase j)).filter (· < i₀)).card)) = 0 := by
            have hf1 : s'.filter (· < i₀) = s.1.filter (· < i₀) := by
              rw [Finset.filter_insert, if_neg (lt_irrefl i₀)]
            have hf2 : (insert i₀ (s.1.erase j)).filter (· < i₀) = (s.1.erase j).filter (· < i₀) := by
              rw [Finset.filter_insert, if_neg (lt_irrefl i₀)]
            have hexp :
                ((s'.filter (· < i₀)).card + (s'.filter (· < j)).card) % 2 ≠
                ((s.1.filter (· < j)).card + ((insert i₀ (s.1.erase j)).filter (· < i₀)).card) % 2 := by
              rw [hf1, hf2]
              rcases lt_or_gt_of_ne hji₀ with hlt | hgt
              · have ha : s'.filter (· < j) = s.1.filter (· < j) := by
                  rw [Finset.filter_insert, if_neg (not_lt.mpr (le_of_lt hlt))]
                have hb : (s.1.erase j).filter (· < i₀) = (s.1.filter (· < i₀)).erase j :=
                  Finset.filter_erase _ _ _
                have hjmem : j ∈ s.1.filter (· < i₀) := Finset.mem_filter.mpr ⟨hjs, hlt⟩
                have hpos_f : 0 < (s.1.filter (· < i₀)).card := Finset.card_pos.mpr ⟨j, hjmem⟩
                rw [ha, hb, Finset.card_erase_of_mem hjmem]; omega
              · have ha : s'.filter (· < j) = insert i₀ (s.1.filter (· < j)) := by
                  rw [Finset.filter_insert, if_pos hgt]
                have hb : (s.1.erase j).filter (· < i₀) = s.1.filter (· < i₀) := by
                  rw [Finset.filter_erase, Finset.erase_eq_of_notMem (by simp [not_lt.mpr (le_of_lt hgt)])]
                have hi₀_f : i₀ ∉ s.1.filter (· < j) := fun hm => hi₀ (Finset.mem_filter.mp hm).1
                rw [ha, hb, Finset.card_insert_of_notMem hi₀_f]; omega
            rcases Nat.even_or_odd ((s.1.filter (· < j)).card + ((insert i₀ (s.1.erase j)).filter (· < i₀)).card) with ⟨d, hd⟩ | ⟨d, hd⟩
            · have hodd : Odd ((s'.filter (· < i₀)).card + (s'.filter (· < j)).card) := Nat.odd_iff.mpr (by omega)
              rw [hodd.neg_one_pow, Even.neg_one_pow ⟨d, hd⟩, neg_add_cancel]
            · have heven : Even ((s'.filter (· < i₀)).card + (s'.filter (· < j)).card) := Nat.even_iff.mpr (by omega)
              rw [heven.neg_one_pow, Odd.neg_one_pow ⟨d, hd⟩, add_neg_cancel]
          rw [hsign, zero_smul]
        · have hjs' : j ∉ s' := by
            simp [s', Finset.mem_insert, hji₀, hjs]
          rw [dif_neg hjs', dif_neg hjs, map_zero, smul_zero, add_zero]

lemma part3b :
    ∀ (A : Type) [CommRing A] (m : ℕ) (a : Fin m → A) (p : PrimeSpectrum A),
      p ∈ (⨆ i : Fin m, PrimeSpectrum.basicOpen (a i)) →
      QuasiIso (cechUnit (fun i => algebraMap A (Localization.AtPrime p.asIdeal) (a i))) := by
  intro A _ m a p hp
  simp only [TopologicalSpace.Opens.mem_iSup, PrimeSpectrum.mem_basicOpen] at hp
  obtain ⟨i₀, hi₀⟩ := hp
  let a' : Fin m → Localization.AtPrime p.asIdeal :=
    fun i => algebraMap A (Localization.AtPrime p.asIdeal) (a i)
  have hu : IsUnit (a' i₀) :=
    IsLocalization.map_units (Localization.AtPrime p.asIdeal) (⟨a i₀, hi₀⟩ : p.asIdeal.primeCompl)
  let heq : HomotopyEquiv
      ((CochainComplex.singleFunctor (ModuleCat.{0} (Localization.AtPrime p.asIdeal)) 0).obj
        (ModuleCat.of (Localization.AtPrime p.asIdeal) (Localization.AtPrime p.asIdeal)))
      (cechComplex a') :=
    { hom := cechUnit a'
      inv := cechRetract a' i₀ hu
      homotopyHomInvId := Homotopy.ofEq (by
        ext q x
        by_cases hq : q = 0
        · subst hq
          let Rₚ := Localization.AtPrime p.asIdeal
          let iso := HomologicalComplex.singleObjXIsoOfEq (ComplexShape.up ℤ) 0
            (ModuleCat.of Rₚ Rₚ) 0 rfl
          have hmid : (cechUnit a').f 0 ≫ (cechRetract a' i₀ hu).f 0 = 𝟙 _ := by
            apply ModuleCat.hom_ext
            apply LinearMap.ext
            intro y
            have heval : ((cechUnit a').f 0 ≫ (cechRetract a' i₀ hu).f 0) y =
                iso.inv (cechUnloc₀ a' i₀ hu (algebraMap Rₚ (CechLoc a' {i₀}) (iso.hom y))) := by
              dsimp only [cechUnit, cechRetract]
              rw [dif_pos rfl, dif_pos rfl]
              rfl
            rw [heval, (cechUnloc₀ a' i₀ hu).commutes (iso.hom y)]
            change (iso.hom ≫ iso.inv) y = y
            rw [iso.hom_inv_id]
            rfl
          simp only [HomologicalComplex.comp_f, HomologicalComplex.id_f, hmid]
        · have hzero : IsZero (((CochainComplex.singleFunctor (ModuleCat.{0} (Localization.AtPrime p.asIdeal)) 0).obj
              (ModuleCat.of (Localization.AtPrime p.asIdeal) (Localization.AtPrime p.asIdeal))).X q) :=
            HomologicalComplex.isZero_single_obj_X _ 0 _ q hq
          have hm : (cechUnit a' ≫ cechRetract a' i₀ hu).f q = 𝟙 _ := hzero.eq_of_src _ _
          simp only [HomologicalComplex.id_f, hm])
      homotopyInvHomId := (cechContractHomotopy a' i₀ hu).symm }
  exact heq.quasiIso_hom

/-! ### Part 3c: `cechH0Subalgebra a ≃+* Γ(Spec A, U)` and `H^0` -/

noncomputable abbrev specOpenRing (A : Type) [CommRing A]
    (W : TopologicalSpace.Opens (PrimeSpectrum A)) : CommRingCat :=
  (Spec.structureSheaf A).obj.obj (.op W)

lemma part3c :
    ∀ (A : Type) [CommRing A] (m : ℕ) (a : Fin m → A),
      let X := Scheme.Spec.obj (.op (CommRingCat.of A))
      let U : X.Opens := ⨆ i : Fin m, PrimeSpectrum.basicOpen (a i)
      (∃ e : cechH0Subalgebra a ≃+* Γ(X, U),
        ∀ r : A, e (algebraMap A _ r) =
          X.presheaf.map (homOfLE le_top).op ((Scheme.ΓSpecIso (CommRingCat.of A)).inv r)) ∧
      Nonempty (ModuleCat.of A (cechH0Subalgebra a) ≅ (cechComplex a).homology 0) := by
  intro A _ m a
  dsimp only
  let X := Scheme.Spec.obj (.op (CommRingCat.of A))
  let V : Fin m → X.Opens := fun i => PrimeSpectrum.basicOpen (a i)
  let U : X.Opens := ⨆ i : Fin m, V i
  constructor
  · classical
    have hsheaf : TopCat.Presheaf.IsSheafUniqueGluing X.presheaf :=
      (TopCat.Presheaf.isSheaf_iff_isSheafUniqueGluing X.presheaf).mp X.sheaf.property
    let V' : Fin m → TopologicalSpace.Opens (PrimeSpectrum A) := fun i => PrimeSpectrum.basicOpen (a i)
    let U' : TopologicalSpace.Opens (PrimeSpectrum A) := ⨆ i : Fin m, V' i
    letI openAlg : ∀ W : TopologicalSpace.Opens (PrimeSpectrum A),
        Algebra A ↑(specOpenRing A W) := fun W => StructureSheaf.openAlgebra A (.op W)
    have res_commutes : ∀ {W₁ W₂ : TopologicalSpace.Opens (PrimeSpectrum A)} (h : W₁ ≤ W₂) (r : A),
        (Spec.structureSheaf A).presheaf.map (homOfLE h).op (algebraMap A (specOpenRing A W₂) r) =
          algebraMap A (specOpenRing A W₁) r := by
      intro W₁ W₂ h r
      exact ConcreteCategory.congr_hom
        (StructureSheaf.algebraMap_self_map A (.op W₁) (.op W₂) (homOfLE h).op) r
    let e_loc : ∀ (s : Finset (Fin m)),
        CechLoc a s ≃ₐ[A] specOpenRing A (PrimeSpectrum.basicOpen (cechProd a s)) := fun s =>
      letI : IsLocalization.Away (cechProd a s)
          ↑(specOpenRing A (PrimeSpectrum.basicOpen (cechProd a s))) :=
        StructureSheaf.IsLocalization.to_basicOpen A (cechProd a s)
      IsLocalization.algEquiv (Submonoid.powers (cechProd a s))
        (CechLoc a s) (specOpenRing A (PrimeSpectrum.basicOpen (cechProd a s)))
    let e0 : ∀ i : Fin m, CechLoc a {i} ≃ₐ[A] specOpenRing A (V' i) := fun i =>
      letI : IsLocalization.Away (cechProd a {i}) ↑(specOpenRing A (V' i)) := by
        have hcech : cechProd a {i} = a i := by simp [cechProd]
        rw [hcech]
        exact StructureSheaf.IsLocalization.to_basicOpen A (a i)
      IsLocalization.algEquiv (Submonoid.powers (cechProd a {i})) (CechLoc a {i}) (specOpenRing A (V' i))
    have hcomp_compat : ∀ α : cechH0Subalgebra a,
        TopCat.Presheaf.IsCompatible X.presheaf V
          (fun i => e0 i (α.1 ⟨{i}, le_rfl, by simp⟩)) := by
      intro α i j
      by_cases hij : i = j
      · subst hij; rfl
      · have hinter : V' i ⊓ V' j = PrimeSpectrum.basicOpen (cechProd a {i, j}) := by
          rw [cechProd, Finset.prod_pair hij]
          exact (PrimeSpectrum.basicOpen_mul (a i) (a j)).symm
        let W : TopologicalSpace.Opens (PrimeSpectrum A) := PrimeSpectrum.basicOpen (cechProd a {i, j})
        have hWi : W ≤ V' i := le_of_eq_of_le hinter.symm inf_le_left
        have hWj : W ≤ V' j := le_of_eq_of_le hinter.symm inf_le_right
        let res_i : specOpenRing A (V' i) →ₐ[A] specOpenRing A W :=
          { toRingHom := ((Spec.structureSheaf A).presheaf.map (homOfLE hWi).op).hom
            commutes' := fun r => res_commutes hWi r }
        let res_j : specOpenRing A (V' j) →ₐ[A] specOpenRing A W :=
          { toRingHom := ((Spec.structureSheaf A).presheaf.map (homOfLE hWj).op).hom
            commutes' := fun r => res_commutes hWj r }
        have hres_eq_i : ∀ x : CechLoc a {i},
            res_i (e0 i x) = e_loc {i, j} (cechRes a (by simp) x) := by
          intro x
          have hhom : res_i.comp (e0 i).toAlgHom =
              (e_loc {i, j}).toAlgHom.comp (cechRes a (by simp)) := by
            apply IsLocalization.algHom_ext (Submonoid.powers (cechProd a {i}))
            ext
          exact AlgHom.congr_fun hhom x
        have hres_eq_j : ∀ x : CechLoc a {j},
            res_j (e0 j x) = e_loc {i, j} (cechRes a (by simp) x) := by
          intro x
          have hhom : res_j.comp (e0 j).toAlgHom =
              (e_loc {i, j}).toAlgHom.comp (cechRes a (by simp)) := by
            apply IsLocalization.algHom_ext (Submonoid.powers (cechProd a {j}))
            ext
          exact AlgHom.congr_fun hhom x
        have hd0 : (cechComplex a).d 0 1 α.1
            ⟨{i, j}, zero_le_one, by simp [Finset.card_pair hij]⟩ = 0 := by
          have h2 := α.2
          change (cechDiffPosLin a (by omega : (0 : ℤ) + 1 = 1)) α.1 = 0 at h2
          have h_eq : (cechComplex a).d 0 1 (α.1 : (cechComplex a).X 0) =
              (cechDiffPosLin a (by omega : (0 : ℤ) + 1 = 1)) α.1 := by
            dsimp only [cechComplex, cechDiff]; rw [dif_pos (by omega)]; rfl
          change (cechComplex a).d 0 1 (α.1 : (cechComplex a).X 0)
            ⟨{i, j}, zero_le_one, by simp [Finset.card_pair hij]⟩ = 0
          rw [h_eq]
          exact congr_fun h2 ⟨{i, j}, zero_le_one, by simp [Finset.card_pair hij]⟩
        erw [cechDiff_succ a 0 1 le_rfl (by omega)] at hd0
        rw [← Finset.sum_subset (Finset.subset_univ ({i, j} : Finset (Fin m)))
          (fun k _ hk => dif_neg hk)] at hd0
        rw [Finset.sum_pair hij, dif_pos (by simp), dif_pos (by simp)] at hd0
        have hser_i : ({i, j} : Finset (Fin m)).erase i = {j} := Finset.erase_insert (by simp [hij])
        have hser_j : ({i, j} : Finset (Fin m)).erase j = {i} := by
          rw [Finset.pair_comm]; exact Finset.erase_insert (by simp [Ne.symm hij])
        have hsub_i : (⟨({i, j} : Finset (Fin m)).erase i, le_rfl, by
            rw [hser_i, Finset.card_singleton]; rfl⟩ : CechIndex m 0) = ⟨{j}, le_rfl, by simp⟩ :=
          Subtype.ext hser_i
        have hsub_j : (⟨({i, j} : Finset (Fin m)).erase j, le_rfl, by
            rw [hser_j, Finset.card_singleton]; rfl⟩ : CechIndex m 0) = ⟨{i}, le_rfl, by simp⟩ :=
          Subtype.ext hser_j
        have hres_cast : ∀ (u₁ u₂ : CechIndex m 0) (hu_eq : u₁ = u₂)
            (hle₁ : u₁.1 ⊆ {i, j}) (hle₂ : u₂.1 ⊆ {i, j}),
            cechRes a hle₁ (α.1 u₁) = cechRes a hle₂ (α.1 u₂) := by
          rintro u₁ _ rfl hle₁ hle₂; rfl
        have hci : cechRes a (Finset.erase_subset i {i, j})
            (α.1 ⟨({i, j} : Finset (Fin m)).erase i, le_rfl, by
              rw [hser_i, Finset.card_singleton]; rfl⟩) =
            cechRes a (by simp : {j} ⊆ ({i, j} : Finset (Fin m))) (α.1 ⟨{j}, le_rfl, by simp⟩) :=
          hres_cast _ ⟨{j}, le_rfl, by simp⟩ hsub_i _ _
        have hcj : cechRes a (Finset.erase_subset j {i, j})
            (α.1 ⟨({i, j} : Finset (Fin m)).erase j, le_rfl, by
              rw [hser_j, Finset.card_singleton]; rfl⟩) =
            cechRes a (by simp : {i} ⊆ ({i, j} : Finset (Fin m))) (α.1 ⟨{i}, le_rfl, by simp⟩) :=
          hres_cast _ ⟨{i}, le_rfl, by simp⟩ hsub_j _ _
        rw [hci, hcj] at hd0
        have hcech_eq : cechRes a (by simp : {i} ⊆ ({i, j} : Finset (Fin m))) (α.1 ⟨{i}, le_rfl, by simp⟩) =
            cechRes a (by simp : {j} ⊆ ({i, j} : Finset (Fin m))) (α.1 ⟨{j}, le_rfl, by simp⟩) := by
          rcases lt_or_gt_of_ne hij with hlt | hgt
          · have hf1 : ({i, j} : Finset (Fin m)).filter (· < i) = ∅ := by
              ext x; simp; rintro (rfl | rfl) <;> omega
            have hf2 : ({i, j} : Finset (Fin m)).filter (· < j) = {i} := by
              ext x; simp; constructor
              · rintro ⟨rfl | rfl, hx⟩ <;> [rfl; omega]
              · rintro rfl; exact ⟨Or.inl rfl, hlt⟩
            have hpow0 : ((-1 : A) ^ (∅ : Finset (Fin m)).card) = 1 := by simp
            have hpowi : ((-1 : A) ^ ({i} : Finset (Fin m)).card) = -1 := by simp
            rw [hf1, hf2, hpow0, hpowi, one_smul, neg_smul, one_smul] at hd0
            exact (add_neg_eq_zero.mp hd0).symm
          · have hf1 : ({i, j} : Finset (Fin m)).filter (· < i) = {j} := by
              ext x; simp; constructor
              · rintro ⟨rfl | rfl, hx⟩ <;> [omega; rfl]
              · rintro rfl; exact ⟨Or.inr rfl, hgt⟩
            have hf2 : ({i, j} : Finset (Fin m)).filter (· < j) = ∅ := by
              ext x; simp; rintro (rfl | rfl) <;> omega
            have hpow0 : ((-1 : A) ^ (∅ : Finset (Fin m)).card) = 1 := by simp
            have hpowj : ((-1 : A) ^ ({j} : Finset (Fin m)).card) = -1 := by simp
            rw [hf1, hf2, hpowj, hpow0, neg_smul, one_smul, one_smul, neg_add_eq_zero] at hd0
            exact hd0.symm
        have hloc_eq : (Spec.structureSheaf A).presheaf.map (homOfLE hWi).op
              (e0 i (α.1 ⟨{i}, le_rfl, by simp⟩)) =
            (Spec.structureSheaf A).presheaf.map (homOfLE hWj).op
              (e0 j (α.1 ⟨{j}, le_rfl, by simp⟩)) := by
          change res_i (e0 i (α.1 ⟨{i}, le_rfl, by simp⟩)) =
            res_j (e0 j (α.1 ⟨{j}, le_rfl, by simp⟩))
          rw [hres_eq_i, hres_eq_j, hcech_eq]
        have heq_l : (Spec.structureSheaf A).presheaf.map (homOfLE (inf_le_left : V' i ⊓ V' j ≤ V' i)).op =
            (Spec.structureSheaf A).presheaf.map (homOfLE hWi).op ≫
              (Spec.structureSheaf A).presheaf.map (eqToHom hinter).op :=
          ((Spec.structureSheaf A).presheaf.map_comp
            (homOfLE hWi : (W : TopologicalSpace.Opens (PrimeSpectrum.Top A)) ⟶ V' i).op
            (eqToHom hinter : (V' i ⊓ V' j : TopologicalSpace.Opens (PrimeSpectrum.Top A)) ⟶ W).op).symm
        have heq_r : (Spec.structureSheaf A).presheaf.map (homOfLE (inf_le_right : V' i ⊓ V' j ≤ V' j)).op =
            (Spec.structureSheaf A).presheaf.map (homOfLE hWj).op ≫
              (Spec.structureSheaf A).presheaf.map (eqToHom hinter).op :=
          ((Spec.structureSheaf A).presheaf.map_comp
            (homOfLE hWj : (W : TopologicalSpace.Opens (PrimeSpectrum.Top A)) ⟶ V' j).op
            (eqToHom hinter : (V' i ⊓ V' j : TopologicalSpace.Opens (PrimeSpectrum.Top A)) ⟶ W).op).symm
        change ((Spec.structureSheaf A).presheaf.map (homOfLE (inf_le_left : V' i ⊓ V' j ≤ V' i)).op)
            (e0 i (α.1 ⟨{i}, le_rfl, by simp⟩)) =
          ((Spec.structureSheaf A).presheaf.map (homOfLE (inf_le_right : V' i ⊓ V' j ≤ V' j)).op)
            (e0 j (α.1 ⟨{j}, le_rfl, by simp⟩))
        rw [heq_l, heq_r]
        dsimp only [CommRingCat.hom_comp, RingHom.comp_apply]
        exact congr_arg ((Spec.structureSheaf A).presheaf.map (eqToHom hinter).op) hloc_eq
    let glue_toFun : cechH0Subalgebra a → Γ(X, U) := fun α =>
      (hsheaf V _ (hcomp_compat α)).choose
    have hglue_spec : ∀ (α : cechH0Subalgebra a) (i : Fin m),
        X.presheaf.map (homOfLE (le_iSup V i)).op (glue_toFun α) =
          e0 i (α.1 ⟨{i}, le_rfl, by simp⟩) := fun α i =>
      (hsheaf V _ (hcomp_compat α)).choose_spec.1 i
    have hglue_uniq : ∀ (α : cechH0Subalgebra a) (g : Γ(X, U)),
        (∀ i : Fin m, X.presheaf.map (homOfLE (le_iSup V i)).op g =
          e0 i (α.1 ⟨{i}, le_rfl, by simp⟩)) → g = glue_toFun α := fun α g hg =>
      (hsheaf V _ (hcomp_compat α)).choose_spec.2 g hg
    let i_of : ∀ s : CechIndex m 0, Fin m := fun s =>
      (Finset.card_eq_one.mp (by have h2 : (s.1.card : ℤ) = 0 + 1 := s.2.2; omega : s.1.card = 1)).choose
    have hi_of : ∀ s : CechIndex m 0, s.1 = {i_of s} := fun s =>
      (Finset.card_eq_one.mp (by have h2 : (s.1.card : ℤ) = 0 + 1 := s.2.2; omega : s.1.card = 1)).choose_spec
    let loc_iso : ∀ s : CechIndex m 0, CechLoc a {i_of s} ≃ₐ[A] CechLoc a s.1 := fun s =>
      letI : IsLocalization.Away (cechProd a {i_of s}) (CechLoc a s.1) := by
        rw [← hi_of s]; infer_instance
      IsLocalization.algEquiv (Submonoid.powers (cechProd a {i_of s}))
        (CechLoc a {i_of s}) (CechLoc a s.1)
    let proj_s : ∀ s : CechIndex m 0, Γ(X, U) →+* CechLoc a s.1 := fun s =>
      (loc_iso s).toRingEquiv.toRingHom.comp
        ((e0 (i_of s)).symm.toRingEquiv.toRingHom.comp
          (X.presheaf.map (homOfLE (le_iSup V (i_of s))).op).hom)
    have hproj_alg : ∀ (s : CechIndex m 0) (r : A),
        proj_s s (algebraMap A (specOpenRing A U') r) = algebraMap A (CechLoc a s.1) r := by
      intro s r
      dsimp only [proj_s, RingHom.comp_apply, RingEquiv.toRingHom_eq_coe,
        AlgEquiv.coe_ringEquiv, CommRingCat.hom_ofHom]
      change (loc_iso s) ((e0 (i_of s)).symm ((Spec.structureSheaf A).presheaf.map (homOfLE (le_iSup V' (i_of s))).op
        (algebraMap A (specOpenRing A U') r))) = algebraMap A (CechLoc a s.1) r
      rw [res_commutes (le_iSup V' (i_of s)) r]
      change (loc_iso s) ((e0 (i_of s)).symm (algebraMap A (specOpenRing A (V' (i_of s))) r)) = _
      rw [(e0 (i_of s)).symm.commutes, (loc_iso s).commutes]
    have hinv_mem : ∀ g : Γ(X, U), (fun s => proj_s s g) ∈ cechH0Subalgebra a := by
      intro g
      have h_eq : (cechComplex a).d 0 1 ((fun s => proj_s s g) : (cechComplex a).X 0) =
          (cechDiffPosLin a (by omega : (0 : ℤ) + 1 = 1)) (fun s => proj_s s g) := by
        dsimp only [cechComplex, cechDiff]; rw [dif_pos (by omega)]; rfl
      change (cechDiffPosLin a (by omega : (0 : ℤ) + 1 = 1)) (fun s => proj_s s g) = 0
      rw [← h_eq]
      funext t
      have hcard2 : t.1.card = 2 := by have h2 : (t.1.card : ℤ) = 1 + 1 := t.2.2; omega
      obtain ⟨i, j, hij, ht_eq⟩ := Finset.card_eq_two.mp hcard2
      erw [cechDiff_succ a 0 1 le_rfl (by omega)]
      rw [← Finset.sum_subset (Finset.subset_univ t.1) (fun k _ hk => dif_neg hk)]
      have hi_mem : i ∈ t.1 := ht_eq ▸ by simp
      have hj_mem : j ∈ t.1 := ht_eq ▸ by simp
      have hpair : ∀ (f : Fin m → CechLoc a t.1), ∑ x ∈ t.1, f x = f i + f j := by
        intro f
        rw [← Finset.add_sum_erase t.1 f hi_mem]
        have her : t.1.erase i = {j} := by
          rw [ht_eq]; exact Finset.erase_insert (by simp [hij])
        rw [her, Finset.sum_singleton]
      rw [hpair, dif_pos hi_mem, dif_pos hj_mem]
      have ht_er_i : t.1.erase i = {j} := by
        rw [ht_eq]; exact Finset.erase_insert (by simp [hij])
      have ht_er_j : t.1.erase j = {i} := by
        rw [ht_eq, Finset.pair_comm]; exact Finset.erase_insert (by simp [hij.symm])
      have ht_sub_i : t.1.erase i ⊆ t.1 := Finset.erase_subset i t.1
      have ht_sub_j : t.1.erase j ⊆ t.1 := Finset.erase_subset j t.1
      let s_j : CechIndex m 0 := ⟨t.1.erase i, le_rfl, by rw [ht_er_i, Finset.card_singleton]; rfl⟩
      let s_i : CechIndex m 0 := ⟨t.1.erase j, le_rfl, by rw [ht_er_j, Finset.card_singleton]; rfl⟩
      have hj_eq : i_of s_j = j := Finset.singleton_injective (by rw [← hi_of s_j]; exact ht_er_i)
      have hi_eq : i_of s_i = i := Finset.singleton_injective (by rw [← hi_of s_i]; exact ht_er_j)
      let Wt : TopologicalSpace.Opens (PrimeSpectrum A) := PrimeSpectrum.basicOpen (cechProd a t.1)
      have hWt_eq : Wt = V' i ⊓ V' j := by
        dsimp only [Wt]
        rw [ht_eq, cechProd, Finset.prod_pair hij, PrimeSpectrum.basicOpen_mul]
      have hWt_i : Wt ≤ V' i := le_of_eq_of_le hWt_eq inf_le_left
      have hWt_j : Wt ≤ V' j := le_of_eq_of_le hWt_eq inf_le_right
      have hloc_comm : ∀ (s : CechIndex m 0) (k : Fin m) (hk : s.1 ⊆ t.1) (hks : i_of s = k)
          (hWk : Wt ≤ V' k) (x : CechLoc a {k}),
          e_loc t.1 (cechRes a hk (loc_iso s (hks ▸ x))) =
            X.presheaf.map (homOfLE hWk).op (e0 k x) := by
        rintro s k hk rfl hWk x
        let res_k : specOpenRing A (V' (i_of s)) →ₐ[A] specOpenRing A Wt :=
          { toRingHom := ((Spec.structureSheaf A).presheaf.map (homOfLE hWk).op).hom
            commutes' := fun r => res_commutes hWk r }
        have hhom : ((e_loc t.1).toAlgHom.comp ((cechRes a hk).comp (loc_iso s).toAlgHom)) =
            res_k.comp (e0 (i_of s)).toAlgHom := by
          apply IsLocalization.algHom_ext (Submonoid.powers (cechProd a {i_of s}))
          ext
        exact AlgHom.congr_fun hhom x
      have heval_s : ∀ (s : CechIndex m 0) (k : Fin m) (hk : s.1 ⊆ t.1) (hks : i_of s = k)
          (hWk : Wt ≤ V' k),
          e_loc t.1 (cechRes a hk (proj_s s g)) =
            X.presheaf.map (homOfLE (hWk.trans (le_iSup V k))).op g := by
        rintro s k hk rfl hWk
        dsimp only [proj_s, RingHom.comp_apply, RingEquiv.toRingHom_eq_coe,
          AlgEquiv.coe_ringEquiv, CommRingCat.hom_ofHom]
        have heq := hloc_comm s (i_of s) hk rfl hWk ((e0 (i_of s)).symm (X.presheaf.map (homOfLE (le_iSup V (i_of s))).op g))
        erw [heq, (e0 (i_of s)).apply_symm_apply]
        change (X.presheaf.map (homOfLE (le_iSup V (i_of s))).op ≫ X.presheaf.map (homOfLE hWk).op) g = _
        erw [← Functor.map_comp, ← op_comp]
        rfl
      have hcech_eq : cechRes a ht_sub_j (proj_s s_i g) = cechRes a ht_sub_i (proj_s s_j g) := by
        apply (e_loc t.1).injective
        rw [heval_s s_i i ht_sub_j hi_eq hWt_i, heval_s s_j j ht_sub_i hj_eq hWt_j]
      have h_sub_er_j : (⟨t.1.erase j, le_rfl, by rw [ht_er_j, Finset.card_singleton]; rfl⟩ : CechIndex m 0) = s_i :=
        rfl
      have h_sub_er_i : (⟨t.1.erase i, le_rfl, by rw [ht_er_i, Finset.card_singleton]; rfl⟩ : CechIndex m 0) = s_j :=
        rfl
      have hres_proj_gen : ∀ (u₁ u₂ : CechIndex m 0), u₁ = u₂ →
          ∀ (h₁ : u₁.1 ⊆ t.1) (h₂ : u₂.1 ⊆ t.1),
            cechRes a h₁ (proj_s u₁ g) = cechRes a h₂ (proj_s u₂ g) := by
        rintro u₁ _ rfl h₁ h₂; rfl
      have hres_er_j := hres_proj_gen
        ⟨t.1.erase j, le_rfl, by rw [ht_er_j, Finset.card_singleton]; rfl⟩
        s_i h_sub_er_j (Finset.erase_subset j t.1) ht_sub_j
      have hres_er_i := hres_proj_gen
        ⟨t.1.erase i, le_rfl, by rw [ht_er_i, Finset.card_singleton]; rfl⟩
        s_j h_sub_er_i (Finset.erase_subset i t.1) ht_sub_i
      rw [hres_er_i, hres_er_j, hcech_eq]
      rcases lt_or_gt_of_ne hij with hlt | hgt
      · have hf1 : t.1.filter (· < i) = ∅ := by
          ext x; simp [ht_eq]; rintro (rfl | rfl) <;> omega
        have hf2 : t.1.filter (· < j) = {i} := by
          ext x; simp [ht_eq]; constructor
          · rintro ⟨rfl | rfl, hx⟩ <;> [rfl; omega]
          · rintro rfl; exact ⟨Or.inl rfl, hlt⟩
        rw [hf1, hf2, Finset.card_empty, Finset.card_singleton, pow_zero, one_smul, pow_one,
          neg_smul, one_smul, add_neg_cancel, Pi.zero_apply]
      · have hf1 : t.1.filter (· < i) = {j} := by
          ext x; simp [ht_eq]; constructor
          · rintro ⟨rfl | rfl, hx⟩ <;> [omega; rfl]
          · rintro rfl; exact ⟨Or.inr rfl, hgt⟩
        have hf2 : t.1.filter (· < j) = ∅ := by
          ext x; simp [ht_eq]; rintro (rfl | rfl) <;> omega
        rw [hf1, hf2, Finset.card_singleton, Finset.card_empty, pow_one, neg_smul, one_smul,
          pow_zero, one_smul, neg_add_cancel, Pi.zero_apply]
    let invFun : Γ(X, U) →+* cechH0Subalgebra a :=
      { toFun := fun g => ⟨fun s => proj_s s g, hinv_mem g⟩
        map_one' := Subtype.ext (funext fun s => (proj_s s).map_one)
        map_mul' := fun g₁ g₂ => Subtype.ext (funext fun s => (proj_s s).map_mul g₁ g₂)
        map_zero' := Subtype.ext (funext fun s => (proj_s s).map_zero)
        map_add' := fun g₁ g₂ => Subtype.ext (funext fun s => (proj_s s).map_add g₁ g₂) }
    have h_alg_eq_id : ∀ {t₁ : Finset (Fin m)}
        (f : CechLoc a t₁ →ₐ[A] CechLoc a t₁) (x : CechLoc a t₁),
        f x = x := by
      intro t₁ f x
      have hhom : f = AlgHom.id A (CechLoc a t₁) := by
        apply IsLocalization.algHom_ext (Submonoid.powers (cechProd a t₁))
        ext
      exact AlgHom.congr_fun hhom x
    have hleft : Function.LeftInverse glue_toFun invFun := by
      intro g
      symm
      refine hglue_uniq (invFun g) g fun i => ?_
      dsimp only [invFun, RingHom.coe_mk, MonoidHom.coe_mk, OneHom.coe_mk]
      let s₀ : CechIndex m 0 := ⟨{i}, le_rfl, by simp⟩
      have hi₀ : i_of s₀ = i := Finset.singleton_injective (hi_of s₀).symm
      have h_proj_cast : ∀ (k₁ k₂ : Fin m) (hk : k₁ = k₂)
          (f : CechLoc a {k₁} →ₐ[A] CechLoc a {k₂}),
          e0 k₂ (f ((e0 k₁).symm (X.presheaf.map (homOfLE (le_iSup V' k₁)).op g))) =
            X.presheaf.map (homOfLE (le_iSup V' k₂)).op g := by
        rintro k₁ _ rfl f
        erw [h_alg_eq_id f _, (e0 k₁).apply_symm_apply]
      exact (h_proj_cast (i_of s₀) i hi₀ (loc_iso s₀).toAlgHom).symm
    have hright : Function.RightInverse glue_toFun invFun := by
      intro α
      ext s
      have hs0 : s = ⟨{i_of s}, le_rfl, by simp⟩ := Subtype.ext (hi_of s)
      change (loc_iso s) ((e0 (i_of s)).symm ((X.presheaf.map (homOfLE (le_iSup V (i_of s))).op) (glue_toFun α))) = α.1 s
      rw [hglue_spec α (i_of s), (e0 (i_of s)).symm_apply_apply]
      have hloc_alpha : ∀ {t₁ t₂ : CechIndex m 0} (ht : t₁ = t₂)
          (f : CechLoc a t₁.1 →ₐ[A] CechLoc a t₂.1),
          f (α.1 t₁) = α.1 t₂ := by
        rintro t₁ _ rfl f
        have hhom : f = AlgHom.id A (CechLoc a t₁.1) := by
          apply IsLocalization.algHom_ext (Submonoid.powers (cechProd a t₁.1))
          ext
        exact AlgHom.congr_fun hhom (α.1 t₁)
      exact hloc_alpha hs0.symm (loc_iso s).toAlgHom
    let equiv_inv : Γ(X, U) ≃+* cechH0Subalgebra a :=
      { toFun := invFun
        invFun := glue_toFun
        left_inv := hleft
        right_inv := hright
        map_mul' := invFun.map_mul'
        map_add' := invFun.map_add' }
    refine ⟨equiv_inv.symm, fun r => ?_⟩
    rw [RingEquiv.symm_apply_eq]
    have hto : X.presheaf.map (homOfLE le_top).op ((Scheme.ΓSpecIso (CommRingCat.of A)).inv r) =
        algebraMap A (specOpenRing A U') r := by
      have h1 := congr_arg (fun φ : CommRingCat.of A ⟶ specOpenRing A U' => φ r)
        (Scheme.toOpen_eq (R := CommRingCat.of A) U')
      exact h1.symm
    erw [hto]
    ext s
    change algebraMap A (CechLoc a s.1) r = proj_s s (algebraMap A (specOpenRing A U') r)
    exact (hproj_alg s r).symm
  · -- ModuleCat.of A (cechH0Subalgebra a) ≅ (cechComplex a).homology 0
    let S := (cechComplex a).sc 0
    have hX1 : Subsingleton S.X₁ := by
      refine ⟨fun x y => ?_⟩
      funext s
      exfalso
      have h1 : 0 ≤ (ComplexShape.up ℤ).prev 0 := s.2.1
      have hprev : (ComplexShape.up ℤ).prev 0 = -1 := by simp
      omega
    have hrange : LinearMap.range S.moduleCatToCycles = ⊥ := by
      rw [eq_bot_iff]
      rintro y ⟨x, rfl⟩
      rw [Subsingleton.elim x 0, map_zero]
      rfl
    have hker : LinearMap.ker S.g.hom = (cechH0Subalgebra a).toSubmodule := by
      ext (α : (s : CechIndex m 0) → CechLoc a s.1)
      have hnext : (ComplexShape.up ℤ).next 0 = 1 := by simp
      change (ConcreteCategory.hom S.g) α = 0 ↔
        (cechComplex a).d 0 1 α = 0
      dsimp only [S]
      have hd_eq : ∀ q (hq : q = 1),
          ((ConcreteCategory.hom ((cechComplex a).d 0 q)) α = 0) ↔
          ((ConcreteCategory.hom ((cechComplex a).d 0 1)) α = 0) := by
        rintro q rfl; rfl
      exact hd_eq _ hnext
    let eH : ModuleCat.of A (cechH0Subalgebra a) ≅ S.moduleCatLeftHomologyData.H :=
      LinearEquiv.toModuleIso
        { toFun := fun α => Submodule.Quotient.mk ⟨α.1, hker.symm ▸ α.2⟩
          invFun := Quotient.lift (fun x => ⟨x.1, by
            show x.1 ∈ (cechH0Subalgebra a).toSubmodule
            erw [← hker]
            exact x.2⟩) (by
            rintro ⟨x, hx⟩ ⟨y, hy⟩ hxy
            change (Submodule.quotientRel (LinearMap.range S.moduleCatToCycles)) ⟨x, hx⟩ ⟨y, hy⟩ at hxy
            rw [Submodule.quotientRel_def, hrange, Submodule.mem_bot, sub_eq_zero] at hxy
            exact Subtype.ext (show x = y from congr_arg Subtype.val hxy))
          left_inv := fun ⟨_, _⟩ => rfl
          right_inv := fun q => Quotient.inductionOn' q fun ⟨_, _⟩ => rfl
          map_add' := fun _ _ => rfl
          map_smul' := fun _ _ => rfl }
    exact ⟨eH ≪≫ S.moduleCatHomologyIso.symm⟩

/-! ### Part 4: Punctured affine plane `𝔸²_ℂ \ {(0, 0)}` -/

lemma part4 :
    let A := MvPolynomial (Fin 2) ℂ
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
      IsEmpty (specB ≅ clU) := by
  dsimp only
  let A := MvPolynomial (Fin 2) ℂ
  let X := Scheme.Spec.obj (.op (CommRingCat.of A))
  let a : Fin 2 → A := ![MvPolynomial.X 0, MvPolynomial.X 1]
  let U : X.Opens := ⨆ i : Fin 2, PrimeSpectrum.basicOpen (a i)
  have ha0 : a 0 = MvPolynomial.X 0 := rfl
  have ha1 : a 1 = MvPolynomial.X 1 := rfl
  have hcomp : IsCompact (U : Set X) := by
    have hU : (U : Set X) =
        (PrimeSpectrum.basicOpen (a 0) : Set (PrimeSpectrum A)) ∪
        (PrimeSpectrum.basicOpen (a 1) : Set (PrimeSpectrum A)) := by
      have hU_op : U = PrimeSpectrum.basicOpen (a 0) ⊔ PrimeSpectrum.basicOpen (a 1) :=
        le_antisymm
          (iSup_le fun i => by fin_cases i <;> [exact le_sup_left; exact le_sup_right])
          (sup_le (le_iSup (fun i : Fin 2 => (PrimeSpectrum.basicOpen (a i) : X.Opens)) 0)
            (le_iSup (fun i : Fin 2 => (PrimeSpectrum.basicOpen (a i) : X.Opens)) 1))
      rw [hU_op]
      rfl
    rw [hU]
    exact (PrimeSpectrum.isCompact_basicOpen (a 0)).union
      (PrimeSpectrum.isCompact_basicOpen (a 1))
  have hcoeff_lt : ∀ (i : Fin 2) (k : ℕ) (p : A) (e : Fin 2 →₀ ℕ),
      e i < k → MvPolynomial.coeff e (MvPolynomial.X i ^ k * p) = 0 := by
    intro i k p e hei
    rw [MvPolynomial.coeff_mul]
    refine Finset.sum_eq_zero fun x hx => ?_
    rw [MvPolynomial.X_pow_eq_monomial, MvPolynomial.coeff_monomial]
    split_ifs with h
    · exfalso
      have hadd : x.1 + x.2 = e := (Finset.mem_antidiagonal.mp hx)
      have hle : x.1 i ≤ e i := by rw [← hadd]; simp
      rw [← h, Finsupp.single_eq_same] at hle
      omega
    · ring
  have hcoeff_shift : ∀ (i : Fin 2) (k : ℕ) (p : A) (e : Fin 2 →₀ ℕ),
      MvPolynomial.coeff (Finsupp.single i k + e) (MvPolynomial.X i ^ k * p) =
        MvPolynomial.coeff e p := by
    intro i k p e
    rw [MvPolynomial.coeff_mul, Finset.sum_eq_single (Finsupp.single i k, e)]
    · rw [MvPolynomial.X_pow_eq_monomial, MvPolynomial.coeff_monomial, if_pos rfl, one_mul]
    · rintro ⟨u, v⟩ huv hne
      rw [MvPolynomial.X_pow_eq_monomial, MvPolynomial.coeff_monomial]
      split_ifs with h
      · subst h
        have hsum : Finsupp.single i k + v = Finsupp.single i k + e := Finset.mem_antidiagonal.mp huv
        have hv : v = e := add_left_cancel hsum
        subst hv
        exact absurd rfl hne
      · ring
    · intro hnot
      exfalso
      exact hnot (Finset.mem_antidiagonal.mpr rfl)
  have hbij : Function.Bijective (algebraMap A (cechH0Subalgebra a)) := by
    constructor
    · intro r₁ r₂ hr
      have h0 := congr_arg (fun x : cechH0Subalgebra a =>
        x.1 ⟨{0}, le_rfl, by simp⟩) hr
      have hinj : Function.Injective (algebraMap A (CechLoc a {0})) :=
        IsLocalization.injective (CechLoc a {0})
          (Submonoid.powers_le.mpr (mem_nonZeroDivisors_of_ne_zero (x := cechProd a {0}) (by
            simp only [cechProd, Finset.prod_singleton, ha0]
            exact MvPolynomial.X_ne_zero 0)))
      exact hinj h0
    · intro α
      let s₀ : CechIndex 2 0 := ⟨{0}, le_rfl, by simp⟩
      let s₁ : CechIndex 2 0 := ⟨{1}, le_rfl, by simp⟩
      let s₀₁ : CechIndex 2 1 := ⟨{0, 1}, zero_le_one, by decide⟩
      have ha0_eq : cechProd a {0} = MvPolynomial.X 0 := by simp [cechProd, ha0]
      have ha1_eq : cechProd a {1} = MvPolynomial.X 1 := by simp [cechProd, ha1]
      obtain ⟨⟨p₀, m₀, hm₀⟩, hp₀⟩ :=
        IsLocalization.mk'_surjective (Submonoid.powers (cechProd a {0})) (α.1 s₀)
      obtain ⟨n₀, rfl⟩ := hm₀
      obtain ⟨⟨p₁, m₁, hm₁⟩, hp₁⟩ :=
        IsLocalization.mk'_surjective (Submonoid.powers (cechProd a {1})) (α.1 s₁)
      obtain ⟨n₁, rfl⟩ := hm₁
      have hd0 : (cechComplex a).d 0 1 α.1 s₀₁ = 0 := by
        have h2 := α.2
        change (cechDiffPosLin a (by omega : (0 : ℤ) + 1 = 1)) α.1 = 0 at h2
        have h_eq : (cechComplex a).d 0 1 (α.1 : (cechComplex a).X 0) =
            (cechDiffPosLin a (by omega : (0 : ℤ) + 1 = 1)) α.1 := by
          dsimp only [cechComplex, cechDiff]; rw [dif_pos (by omega)]; rfl
        change (cechComplex a).d 0 1 (α.1 : (cechComplex a).X 0) s₀₁ = 0
        rw [h_eq]
        exact congr_fun h2 s₀₁
      erw [cechDiff_succ a 0 1 le_rfl (by omega)] at hd0
      have h01 : (0 : Fin 2) ≠ 1 := by decide
      rw [Fin.sum_univ_two, dif_pos (by simp [s₀₁]), dif_pos (by simp [s₀₁])] at hd0
      have hf0 : s₀₁.1.filter (· < (0 : Fin 2)) = ∅ := by decide
      have hf1 : s₀₁.1.filter (· < (1 : Fin 2)) = {0} := by decide
      have her0 : (⟨s₀₁.1.erase 0, le_rfl, by decide⟩ : CechIndex 2 0) = s₁ :=
        Subtype.ext (by decide)
      have her1 : (⟨s₀₁.1.erase 1, le_rfl, by decide⟩ : CechIndex 2 0) = s₀ :=
        Subtype.ext (by decide)
      have hr0 : cechRes a (Finset.erase_subset 0 s₀₁.1) (α.1 ⟨s₀₁.1.erase 0, le_rfl, by decide⟩) =
          cechRes a (by simp [s₀₁] : {1} ⊆ s₀₁.1) (α.1 s₁) := by
        cases her0; rfl
      have hr1 : cechRes a (Finset.erase_subset 1 s₀₁.1) (α.1 ⟨s₀₁.1.erase 1, le_rfl, by decide⟩) =
          cechRes a (by simp [s₀₁] : {0} ⊆ s₀₁.1) (α.1 s₀) := by
        cases her1; rfl
      rw [hf0, hf1, hr0, hr1, Finset.card_empty, Finset.card_singleton, pow_zero, one_smul,
        pow_one, neg_smul, one_smul, add_neg_eq_zero] at hd0
      have hmul_eq : MvPolynomial.X 1 ^ n₁ * p₀ = MvPolynomial.X 0 ^ n₀ * p₁ := by
        have hloc_inj : Function.Injective (algebraMap A (CechLoc a s₀₁.1)) := by
          apply IsLocalization.injective (M := Submonoid.powers (cechProd a s₀₁.1)) (CechLoc a s₀₁.1)
          rintro x ⟨k, hk⟩
          dsimp only at hk
          rw [← hk]
          apply mem_nonZeroDivisors_of_ne_zero
          apply pow_ne_zero
          simp only [cechProd, s₀₁, Finset.prod_pair h01, ha0, ha1]
          exact mul_ne_zero (MvPolynomial.X_ne_zero 0) (MvPolynomial.X_ne_zero 1)
        apply hloc_inj
        rw [map_mul, map_mul]
        have hsp0 : algebraMap A (CechLoc a {0}) (cechProd a {0} ^ n₀) * α.1 s₀ =
            algebraMap A (CechLoc a {0}) p₀ := by
          rw [← hp₀]
          exact IsLocalization.mk'_spec' (M := Submonoid.powers (cechProd a {0}))
            (CechLoc a {0}) p₀ (⟨cechProd a {0} ^ n₀, n₀, rfl⟩ : Submonoid.powers (cechProd a {0}))
        have hsp1 : algebraMap A (CechLoc a {1}) (cechProd a {1} ^ n₁) * α.1 s₁ =
            algebraMap A (CechLoc a {1}) p₁ := by
          rw [← hp₁]
          exact IsLocalization.mk'_spec' (M := Submonoid.powers (cechProd a {1}))
            (CechLoc a {1}) p₁ (⟨cechProd a {1} ^ n₁, n₁, rfl⟩ : Submonoid.powers (cechProd a {1}))
        have hc0 := congr_arg (cechRes a (by simp [s₀₁] : {0} ⊆ s₀₁.1)) hsp0
        have hc1 := congr_arg (cechRes a (by simp [s₀₁] : {1} ⊆ s₀₁.1)) hsp1
        simp only [map_mul, AlgHom.commutes] at hc0 hc1
        have hx0 : algebraMap A (CechLoc a s₀₁.1) (MvPolynomial.X 0) ^ n₀ =
            algebraMap A (CechLoc a s₀₁.1) (cechProd a {0} ^ n₀) := by rw [ha0_eq, map_pow]
        have hx1 : algebraMap A (CechLoc a s₀₁.1) (MvPolynomial.X 1) ^ n₁ =
            algebraMap A (CechLoc a s₀₁.1) (cechProd a {1} ^ n₁) := by rw [ha1_eq, map_pow]
        calc algebraMap A (CechLoc a s₀₁.1) (MvPolynomial.X 1 ^ n₁) *
              algebraMap A (CechLoc a s₀₁.1) p₀
            = algebraMap A (CechLoc a s₀₁.1) (MvPolynomial.X 1 ^ n₁) *
                (algebraMap A (CechLoc a s₀₁.1) (MvPolynomial.X 0) ^ n₀ *
                  cechRes a (by simp [s₀₁] : {0} ⊆ s₀₁.1) (α.1 s₀)) := by rw [hx0, hc0]
          _ = algebraMap A (CechLoc a s₀₁.1) (MvPolynomial.X 0 ^ n₀) *
                (algebraMap A (CechLoc a s₀₁.1) (MvPolynomial.X 1) ^ n₁ *
                  cechRes a (by simp [s₀₁] : {1} ⊆ s₀₁.1) (α.1 s₁)) := by
              rw [hd0, map_pow, map_pow]; ring
          _ = algebraMap A (CechLoc a s₀₁.1) (MvPolynomial.X 0 ^ n₀) *
                algebraMap A (CechLoc a s₀₁.1) p₁ := by rw [hx1, hc1]
      have hp0_zero : ∀ e : Fin 2 →₀ ℕ, e 0 < n₀ → MvPolynomial.coeff e p₀ = 0 := by
        intro e he
        rw [← hcoeff_shift 1 n₁ p₀ e, hmul_eq]
        apply hcoeff_lt 0 n₀ p₁
        simpa using he
      let q : A := ∑ e ∈ p₀.support,
        MvPolynomial.monomial (e - Finsupp.single 0 n₀) (MvPolynomial.coeff e p₀)
      have hq_mul : q * MvPolynomial.X 0 ^ n₀ = p₀ := by
        rw [Finset.sum_mul]
        calc ∑ e ∈ p₀.support, MvPolynomial.monomial (e - Finsupp.single 0 n₀)
                (MvPolynomial.coeff e p₀) * MvPolynomial.X 0 ^ n₀
            = ∑ e ∈ p₀.support, MvPolynomial.monomial e (MvPolynomial.coeff e p₀) := by
              refine Finset.sum_congr rfl fun e he => ?_
              have hle : n₀ ≤ e 0 := by
                by_contra hlt
                exact (MvPolynomial.mem_support_iff.mp he) (hp0_zero e (by omega))
              have hf_le : Finsupp.single (0 : Fin 2) n₀ ≤ e := by
                intro i
                fin_cases i
                · simpa using hle
                · simp
              rw [MvPolynomial.X_pow_eq_monomial, MvPolynomial.monomial_mul,
                tsub_add_cancel_of_le hf_le, mul_one]
          _ = p₀ := (MvPolynomial.as_sum p₀).symm
      have hq_mul1 : MvPolynomial.X 1 ^ n₁ * q = p₁ := by
        have hcancel : MvPolynomial.X 0 ^ n₀ * (MvPolynomial.X 1 ^ n₁ * q) =
            MvPolynomial.X 0 ^ n₀ * p₁ := by
          calc MvPolynomial.X 0 ^ n₀ * (MvPolynomial.X 1 ^ n₁ * q)
              = MvPolynomial.X 1 ^ n₁ * (q * MvPolynomial.X 0 ^ n₀) := by ring
            _ = MvPolynomial.X 1 ^ n₁ * p₀ := by rw [hq_mul]
            _ = MvPolynomial.X 0 ^ n₀ * p₁ := hmul_eq
        exact mul_left_cancel₀ (pow_ne_zero _ (MvPolynomial.X_ne_zero 0)) hcancel
      refine ⟨q, Subtype.ext (funext fun s => ?_)⟩
      have hs_card : s.1.card = 1 := by have h2 : (s.1.card : ℤ) = 0 + 1 := s.2.2; omega
      obtain ⟨i, hi⟩ := Finset.card_eq_one.mp hs_card
      fin_cases i
      · have hs : s = s₀ := Subtype.ext hi
        subst hs
        have hsp0 : algebraMap A (CechLoc a s₀.1) (cechProd a {0} ^ n₀) * α.1 s₀ =
            algebraMap A (CechLoc a s₀.1) p₀ := by
          rw [← hp₀]
          exact IsLocalization.mk'_spec' (M := Submonoid.powers (cechProd a s₀.1))
            (CechLoc a s₀.1) p₀ (⟨cechProd a {0} ^ n₀, n₀, rfl⟩ : Submonoid.powers (cechProd a s₀.1))
        have hunit : IsUnit (algebraMap A (CechLoc a s₀.1) (cechProd a {0} ^ n₀)) :=
          IsLocalization.map_units (CechLoc a s₀.1)
            (⟨cechProd a {0} ^ n₀, n₀, rfl⟩ : Submonoid.powers (cechProd a s₀.1))
        apply hunit.mul_left_cancel
        change algebraMap A (CechLoc a s₀.1) (cechProd a {0} ^ n₀) * algebraMap A (CechLoc a s₀.1) q =
          algebraMap A (CechLoc a s₀.1) (cechProd a {0} ^ n₀) * α.1 s₀
        have hm : cechProd a {0} ^ n₀ * q = p₀ := by rw [ha0_eq, mul_comm, hq_mul]
        rw [hsp0, ← map_mul, hm]
      · have hs : s = s₁ := Subtype.ext hi
        subst hs
        have hsp1 : algebraMap A (CechLoc a s₁.1) (cechProd a {1} ^ n₁) * α.1 s₁ =
            algebraMap A (CechLoc a s₁.1) p₁ := by
          rw [← hp₁]
          exact IsLocalization.mk'_spec' (M := Submonoid.powers (cechProd a s₁.1))
            (CechLoc a s₁.1) p₁ (⟨cechProd a {1} ^ n₁, n₁, rfl⟩ : Submonoid.powers (cechProd a s₁.1))
        have hunit : IsUnit (algebraMap A (CechLoc a s₁.1) (cechProd a {1} ^ n₁)) :=
          IsLocalization.map_units (CechLoc a s₁.1)
            (⟨cechProd a {1} ^ n₁, n₁, rfl⟩ : Submonoid.powers (cechProd a s₁.1))
        apply hunit.mul_left_cancel
        change algebraMap A (CechLoc a s₁.1) (cechProd a {1} ^ n₁) * algebraMap A (CechLoc a s₁.1) q =
          algebraMap A (CechLoc a s₁.1) (cechProd a {1} ^ n₁) * α.1 s₁
        have hm : cechProd a {1} ^ n₁ * q = p₁ := by rw [ha1_eq, hq_mul1]
        rw [hsp1, ← map_mul, hm]
  have hnt : Nontrivial ((cechComplex a).homology 1) := by
    by_contra htriv
    rw [not_nontrivial_iff_subsingleton] at htriv
    let S := (cechComplex a).sc 1
    have hX3 : Subsingleton S.X₃ := by
      refine ⟨fun x y => ?_⟩
      funext u
      exfalso
      have hnext : (ComplexShape.up ℤ).next 1 = 2 := by simp
      have hcard : (u.1.card : ℤ) = (ComplexShape.up ℤ).next 1 + 1 := u.2.2
      have hle : u.1.card ≤ 2 := by simpa using Finset.card_le_univ u.1
      omega
    let s₀ : CechIndex 2 0 := ⟨{0}, le_rfl, by simp⟩
    let s₁ : CechIndex 2 0 := ⟨{1}, le_rfl, by simp⟩
    let s₀₁ : CechIndex 2 1 := ⟨{0, 1}, zero_le_one, by decide⟩
    let z : S.X₂ := fun s =>
      IsLocalization.mk' (CechLoc a s.1) (1 : A)
        (⟨cechProd a s.1, 1, pow_one _⟩ : Submonoid.powers (cechProd a s.1))
    have hz : z ∈ LinearMap.ker S.g.hom := by
      rw [LinearMap.mem_ker]
      exact Subsingleton.elim _ _
    haveI : Subsingleton S.homology := htriv
    have hq0 : S.moduleCatHomologyIso.inv (Submodule.Quotient.mk ⟨z, hz⟩) = 0 :=
      Subsingleton.elim _ _
    have hmk0 : (Submodule.Quotient.mk ⟨z, hz⟩ : S.moduleCatLeftHomologyData.H) = 0 := by
      have h1 := congr_arg S.moduleCatHomologyIso.hom hq0
      rw [map_zero] at h1
      have h2 := congr_fun (congr_arg (fun φ : _ ⟶ _ => (φ : _ → _)) S.moduleCatHomologyIso.inv_hom_id)
        (Submodule.Quotient.mk ⟨z, hz⟩)
      exact h2.symm.trans h1
    rw [Submodule.Quotient.mk_eq_zero] at hmk0
    obtain ⟨β, hβ⟩ := hmk0
    have hprev : (ComplexShape.up ℤ).prev 1 = 0 := by simp
    have hd_gen : ∀ (p : ℤ) (hp : p = 0) (β' : (cechComplex a).X p),
        (cechComplex a).d p 1 β' = z →
        ∃ γ : (cechComplex a).X 0, (cechComplex a).d 0 1 γ = z := by
      rintro p rfl β' hβ'
      exact ⟨β', hβ'⟩
    obtain ⟨γ, hγ⟩ := hd_gen ((ComplexShape.up ℤ).prev 1) hprev β (congr_arg Subtype.val hβ)
    have hz_val := congr_fun hγ s₀₁
    rw [cechDiff_succ a 0 1 le_rfl (by omega)] at hz_val
    have h01 : (0 : Fin 2) ≠ 1 := by decide
    rw [Fin.sum_univ_two, dif_pos (by simp [s₀₁]), dif_pos (by simp [s₀₁])] at hz_val
    have hf0 : s₀₁.1.filter (· < (0 : Fin 2)) = ∅ := by decide
    have hf1 : s₀₁.1.filter (· < (1 : Fin 2)) = {0} := by decide
    have her0 : (⟨s₀₁.1.erase 0, le_rfl, by decide⟩ : CechIndex 2 0) = s₁ :=
      Subtype.ext (by decide)
    have her1 : (⟨s₀₁.1.erase 1, le_rfl, by decide⟩ : CechIndex 2 0) = s₀ :=
      Subtype.ext (by decide)
    have hr0 : cechRes a (Finset.erase_subset 0 s₀₁.1) (γ ⟨s₀₁.1.erase 0, le_rfl, by decide⟩) =
        cechRes a (by simp [s₀₁] : {1} ⊆ s₀₁.1) (γ s₁) := by
      cases her0; rfl
    have hr1 : cechRes a (Finset.erase_subset 1 s₀₁.1) (γ ⟨s₀₁.1.erase 1, le_rfl, by decide⟩) =
        cechRes a (by simp [s₀₁] : {0} ⊆ s₀₁.1) (γ s₀) := by
      cases her1; rfl
    rw [hf0, hf1, hr0, hr1, Finset.card_empty, Finset.card_singleton, pow_zero, one_smul,
      pow_one, neg_smul, one_smul] at hz_val
    have ha0_eq : cechProd a {0} = MvPolynomial.X 0 := by simp [cechProd, ha0]
    have ha1_eq : cechProd a {1} = MvPolynomial.X 1 := by simp [cechProd, ha1]
    have ha01_eq : cechProd a {0, 1} = MvPolynomial.X 0 * MvPolynomial.X 1 := by
      simp [cechProd, Finset.prod_pair h01, ha0, ha1]
    obtain ⟨⟨p₀, m₀, hm₀⟩, hp₀⟩ :=
      IsLocalization.mk'_surjective (Submonoid.powers (cechProd a {0})) (γ s₀)
    obtain ⟨n₀, rfl⟩ := hm₀
    obtain ⟨⟨p₁, m₁, hm₁⟩, hp₁⟩ :=
      IsLocalization.mk'_surjective (Submonoid.powers (cechProd a {1})) (γ s₁)
    obtain ⟨n₁, rfl⟩ := hm₁
    have hsp0 : algebraMap A (CechLoc a s₀₁.1) (MvPolynomial.X 0 ^ n₀) *
        cechRes a (by simp [s₀₁] : {0} ⊆ s₀₁.1) (γ s₀) =
        algebraMap A (CechLoc a s₀₁.1) p₀ := by
      have h0 := congr_arg (cechRes a (by simp [s₀₁] : {0} ⊆ s₀₁.1))
        (show algebraMap A (CechLoc a {0}) (cechProd a {0} ^ n₀) * γ s₀ =
          algebraMap A (CechLoc a {0}) p₀ from by
          rw [← hp₀]
          exact IsLocalization.mk'_spec' (M := Submonoid.powers (cechProd a {0}))
            (CechLoc a {0}) p₀ (⟨cechProd a {0} ^ n₀, n₀, rfl⟩ : Submonoid.powers (cechProd a {0})))
      simp only [map_mul, AlgHom.commutes] at h0
      rw [← ha0_eq]
      exact h0
    have hsp1 : algebraMap A (CechLoc a s₀₁.1) (MvPolynomial.X 1 ^ n₁) *
        cechRes a (by simp [s₀₁] : {1} ⊆ s₀₁.1) (γ s₁) =
        algebraMap A (CechLoc a s₀₁.1) p₁ := by
      have h1 := congr_arg (cechRes a (by simp [s₀₁] : {1} ⊆ s₀₁.1))
        (show algebraMap A (CechLoc a {1}) (cechProd a {1} ^ n₁) * γ s₁ =
          algebraMap A (CechLoc a {1}) p₁ from by
          rw [← hp₁]
          exact IsLocalization.mk'_spec' (M := Submonoid.powers (cechProd a {1}))
            (CechLoc a {1}) p₁ (⟨cechProd a {1} ^ n₁, n₁, rfl⟩ : Submonoid.powers (cechProd a {1})))
      simp only [map_mul, AlgHom.commutes] at h1
      rw [← ha1_eq]
      exact h1
    have hz_spec : algebraMap A (CechLoc a {0, 1}) (MvPolynomial.X 0 * MvPolynomial.X 1) * z s₀₁ = 1 := by
      dsimp only [z]
      have hsp := IsLocalization.mk'_spec' (M := Submonoid.powers (cechProd a {0, 1}))
        (CechLoc a {0, 1}) (1 : A)
        (⟨cechProd a {0, 1}, 1, pow_one _⟩ : Submonoid.powers (cechProd a {0, 1}))
      simpa only [← ha01_eq, map_one] using hsp
    have heq_alg : MvPolynomial.X 0 ^ n₀ * MvPolynomial.X 1 ^ n₁ =
        MvPolynomial.X 0 ^ (n₀ + 1) * MvPolynomial.X 1 * p₁ -
          MvPolynomial.X 1 ^ (n₁ + 1) * MvPolynomial.X 0 * p₀ := by
      have hloc_inj : Function.Injective (algebraMap A (CechLoc a s₀₁.1)) := by
        apply IsLocalization.injective (M := Submonoid.powers (cechProd a s₀₁.1)) (CechLoc a s₀₁.1)
        rintro x ⟨k, hk⟩
        dsimp only at hk
        rw [← hk]
        apply mem_nonZeroDivisors_of_ne_zero
        apply pow_ne_zero
        simp only [cechProd, s₀₁, Finset.prod_pair h01, ha0, ha1]
        exact mul_ne_zero (MvPolynomial.X_ne_zero 0) (MvPolynomial.X_ne_zero 1)
      apply hloc_inj
      have hmult := congr_arg
        (fun w : CechLoc a {0, 1} =>
          algebraMap A (CechLoc a {0, 1}) ((MvPolynomial.X 0 * MvPolynomial.X 1) *
            (MvPolynomial.X 0 ^ n₀ * MvPolynomial.X 1 ^ n₁)) * w) hz_val
      have hrhs : algebraMap A (CechLoc a {0, 1}) ((MvPolynomial.X 0 * MvPolynomial.X 1) *
            (MvPolynomial.X 0 ^ n₀ * MvPolynomial.X 1 ^ n₁)) * z s₀₁ =
          algebraMap A (CechLoc a {0, 1}) (MvPolynomial.X 0 ^ n₀ * MvPolynomial.X 1 ^ n₁) := by
        calc algebraMap A (CechLoc a {0, 1}) ((MvPolynomial.X 0 * MvPolynomial.X 1) *
              (MvPolynomial.X 0 ^ n₀ * MvPolynomial.X 1 ^ n₁)) * z s₀₁
            = algebraMap A (CechLoc a {0, 1}) (MvPolynomial.X 0 ^ n₀ * MvPolynomial.X 1 ^ n₁) *
                (algebraMap A (CechLoc a {0, 1}) (MvPolynomial.X 0 * MvPolynomial.X 1) * z s₀₁) := by
              rw [map_mul]; ring
          _ = algebraMap A (CechLoc a {0, 1}) (MvPolynomial.X 0 ^ n₀ * MvPolynomial.X 1 ^ n₁) := by
              rw [hz_spec, mul_one]
      have hlhs : algebraMap A (CechLoc a {0, 1}) ((MvPolynomial.X 0 * MvPolynomial.X 1) *
            (MvPolynomial.X 0 ^ n₀ * MvPolynomial.X 1 ^ n₁)) *
          (cechRes a (by simp [s₀₁] : {1} ⊆ s₀₁.1) (γ s₁) +
           -cechRes a (by simp [s₀₁] : {0} ⊆ s₀₁.1) (γ s₀)) =
          algebraMap A (CechLoc a {0, 1})
            (MvPolynomial.X 0 ^ (n₀ + 1) * MvPolynomial.X 1 * p₁ -
              MvPolynomial.X 1 ^ (n₁ + 1) * MvPolynomial.X 0 * p₀) := by
        have ht1 : algebraMap A (CechLoc a {0, 1}) ((MvPolynomial.X 0 * MvPolynomial.X 1) *
              (MvPolynomial.X 0 ^ n₀ * MvPolynomial.X 1 ^ n₁)) *
            cechRes a (by simp [s₀₁] : {1} ⊆ s₀₁.1) (γ s₁) =
            algebraMap A (CechLoc a {0, 1}) (MvPolynomial.X 0 ^ (n₀ + 1) * MvPolynomial.X 1 * p₁) := by
          calc algebraMap A (CechLoc a {0, 1}) ((MvPolynomial.X 0 * MvPolynomial.X 1) *
                (MvPolynomial.X 0 ^ n₀ * MvPolynomial.X 1 ^ n₁)) *
              cechRes a (by simp [s₀₁] : {1} ⊆ s₀₁.1) (γ s₁)
              = algebraMap A (CechLoc a {0, 1}) (MvPolynomial.X 0 ^ (n₀ + 1) * MvPolynomial.X 1) *
                  (algebraMap A (CechLoc a {0, 1}) (MvPolynomial.X 1 ^ n₁) *
                    cechRes a (by simp [s₀₁] : {1} ⊆ s₀₁.1) (γ s₁)) := by
                  simp only [map_mul, map_pow, pow_succ]; ring
            _ = algebraMap A (CechLoc a {0, 1}) (MvPolynomial.X 0 ^ (n₀ + 1) * MvPolynomial.X 1 * p₁) := by
                  rw [hsp1, ← map_mul]
        have ht0 : algebraMap A (CechLoc a {0, 1}) ((MvPolynomial.X 0 * MvPolynomial.X 1) *
              (MvPolynomial.X 0 ^ n₀ * MvPolynomial.X 1 ^ n₁)) *
            cechRes a (by simp [s₀₁] : {0} ⊆ s₀₁.1) (γ s₀) =
            algebraMap A (CechLoc a {0, 1}) (MvPolynomial.X 1 ^ (n₁ + 1) * MvPolynomial.X 0 * p₀) := by
          calc algebraMap A (CechLoc a {0, 1}) ((MvPolynomial.X 0 * MvPolynomial.X 1) *
                (MvPolynomial.X 0 ^ n₀ * MvPolynomial.X 1 ^ n₁)) *
              cechRes a (by simp [s₀₁] : {0} ⊆ s₀₁.1) (γ s₀)
              = algebraMap A (CechLoc a {0, 1}) (MvPolynomial.X 1 ^ (n₁ + 1) * MvPolynomial.X 0) *
                  (algebraMap A (CechLoc a {0, 1}) (MvPolynomial.X 0 ^ n₀) *
                    cechRes a (by simp [s₀₁] : {0} ⊆ s₀₁.1) (γ s₀)) := by
                  simp only [map_mul, map_pow, pow_succ]; ring
            _ = algebraMap A (CechLoc a {0, 1}) (MvPolynomial.X 1 ^ (n₁ + 1) * MvPolynomial.X 0 * p₀) := by
                  rw [hsp0, ← map_mul]
        rw [mul_add, mul_neg, ht1, ht0, ← sub_eq_add_neg, ← map_sub]
      rw [← hrhs, ← hmult, hlhs]
    have hc_eq := congr_arg (MvPolynomial.coeff (Finsupp.single 0 n₀ + Finsupp.single 1 n₁)) heq_alg
    have hlhs_c : MvPolynomial.coeff (Finsupp.single 0 n₀ + Finsupp.single 1 n₁)
        (MvPolynomial.X 0 ^ n₀ * MvPolynomial.X 1 ^ n₁ : A) = 1 := by
      rw [hcoeff_shift 0 n₀, MvPolynomial.X_pow_eq_monomial, MvPolynomial.coeff_monomial, if_pos rfl]
    have hrhs_c1 : MvPolynomial.coeff (Finsupp.single 0 n₀ + Finsupp.single 1 n₁)
        (MvPolynomial.X 0 ^ (n₀ + 1) * MvPolynomial.X 1 * p₁ : A) = 0 := by
      rw [mul_assoc]
      exact hcoeff_lt 0 (n₀ + 1) _ _ (by simp)
    have hrhs_c2 : MvPolynomial.coeff (Finsupp.single 0 n₀ + Finsupp.single 1 n₁)
        (MvPolynomial.X 1 ^ (n₁ + 1) * MvPolynomial.X 0 * p₀ : A) = 0 := by
      rw [mul_assoc]
      exact hcoeff_lt 1 (n₁ + 1) _ _ (by simp)
    rw [MvPolynomial.coeff_sub, hlhs_c, hrhs_c1, hrhs_c2, sub_zero] at hc_eq
    exact one_ne_zero hc_eq
  have hnot_aff : ¬ IsAffine U.toScheme := by
    intro haff
    obtain ⟨⟨e, he⟩, _⟩ := part3c A 2 a
    have hbij_comp : Function.Bijective
        (((Scheme.ΓSpecIso (CommRingCat.of A)).inv ≫
          X.presheaf.map (homOfLE le_top).op) : A → Γ(X, U)) := by
      have hfun : ((Scheme.ΓSpecIso (CommRingCat.of A)).inv ≫
            X.presheaf.map (homOfLE le_top).op : A → Γ(X, U)) =
          e ∘ algebraMap A (cechH0Subalgebra a) := by
        funext r
        exact (he r).symm
      rw [hfun]
      exact e.bijective.comp hbij
    have hiso_inv : IsIso (Scheme.ΓSpecIso (CommRingCat.of A)).inv := inferInstance
    have hbij_presheaf : Function.Bijective (X.presheaf.map (homOfLE (le_top : U ≤ ⊤)).op) := by
      have hbij_iso : Function.Bijective (Scheme.ΓSpecIso (CommRingCat.of A)).inv :=
        (ConcreteCategory.isIso_iff_bijective _).mp hiso_inv
      change Function.Bijective ((X.presheaf.map (homOfLE (le_top : U ≤ ⊤)).op) ∘
        (Scheme.ΓSpecIso (CommRingCat.of A)).inv) at hbij_comp
      exact (Function.Bijective.of_comp_iff _ hbij_iso).mp hbij_comp
    have hiso_res : IsIso (X.presheaf.map (homOfLE (le_top : U ≤ ⊤)).op) := by
      let iso := (RingEquiv.ofBijective (X.presheaf.map (homOfLE le_top).op).hom
        hbij_presheaf).toCommRingCatIso
      have h_eq : iso.hom = X.presheaf.map (homOfLE le_top).op := CommRingCat.hom_ext rfl
      rw [← h_eq]
      infer_instance
    have hiso_appTop : IsIso U.ι.appTop := by
      rw [U.ι_appTop]
      have hcomp_hom : (homOfLE (x := U.ι ''ᵁ ⊤) le_top : U.ι ''ᵁ ⊤ ⟶ ⊤) =
          (eqToIso U.ι_image_top).hom ≫ homOfLE (le_top : U ≤ ⊤) := rfl
      rw [hcomp_hom, op_comp, Functor.map_comp]
      have hiso_eq : IsIso (X.presheaf.map (eqToIso U.ι_image_top).hom.op) :=
        (X.presheaf.mapIso (eqToIso U.ι_image_top).op).isIso_hom
      exact @IsIso.comp_isIso _ _ _ _ _ _ _ hiso_res hiso_eq
    have hnat := Scheme.toSpecΓ_naturality U.ι
    have hiso_spec_map : IsIso (Spec.map U.ι.appTop) := by
      letI : IsIso U.ι.appTop := hiso_appTop
      exact inferInstance
    have hiso_U_spec : IsIso U.toScheme.toSpecΓ := IsAffine.affine
    have hiso_X_spec : IsIso X.toSpecΓ := inferInstance
    letI : IsIso U.ι := by
      have h_eq : U.ι = (U.toScheme.toSpecΓ ≫ Spec.map U.ι.appTop) ≫ inv X.toSpecΓ := by
        rw [← hnat, Category.assoc, IsIso.hom_inv_id, Category.comp_id]
      rw [h_eq]
      letI : IsIso U.toScheme.toSpecΓ := hiso_U_spec
      letI : IsIso (Spec.map U.ι.appTop) := hiso_spec_map
      infer_instance
    let m₀ : PrimeSpectrum A :=
      ⟨RingHom.ker (MvPolynomial.eval (0 : Fin 2 → ℂ)), RingHom.ker_isPrime _⟩
    have hm₀_range : (m₀ : X) ∈ Set.range U.ι := by
      refine ⟨inv U.ι (m₀ : X), ?_⟩
      change (inv U.ι ≫ U.ι) (m₀ : X) = (m₀ : X)
      rw [IsIso.inv_hom_id]
      rfl
    rw [U.range_ι] at hm₀_range
    have hm₀_in : m₀ ∈ (⨆ i : Fin 2, PrimeSpectrum.basicOpen (a i) :
        TopologicalSpace.Opens (PrimeSpectrum A)) := hm₀_range
    rw [TopologicalSpace.Opens.mem_iSup] at hm₀_in
    rcases hm₀_in with ⟨i, hi⟩
    fin_cases i
    · exact hi (by change MvPolynomial.eval (0 : Fin 2 → ℂ) (a 0) = 0; rw [ha0, MvPolynomial.eval_X]; rfl)
    · exact hi (by change MvPolynomial.eval (0 : Fin 2 → ℂ) (a 1) = 0; rw [ha1, MvPolynomial.eval_X]; rfl)
  have his_empty : IsEmpty (U.toScheme ≅ Scheme.Spec.obj (.op (CommRingCat.of (cechH0Subalgebra a)))) :=
    ⟨fun e => hnot_aff (IsAffine.of_isIso e.hom)⟩
  refine ⟨hcomp, hbij, hnt, hnot_aff, his_empty, fun NCSch _ t₀ specB clU hB hU => ?_⟩
  exact ⟨fun e => his_empty.false ((hU.some).symm ≪≫ t₀.mapIso e.symm ≪≫ hB.some)⟩

end MO467335

theorem OMA.solution : type_of% @OMA.S_mo_467335.main :=
  ⟨MO467335.part1, MO467335.part2,
    fun A _ m a => ⟨MO467335.part3a A m a, MO467335.part3b A m a, MO467335.part3c A m a⟩,
    MO467335.part4⟩
