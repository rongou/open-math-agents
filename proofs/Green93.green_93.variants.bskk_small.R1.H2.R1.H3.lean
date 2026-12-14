import OMAReductions.R_Green93_green_93_variants_bskk_small_R1_H2_R1
import Mathlib.FieldTheory.Finite.Extension

/-!
Proof of `OMA.R_Green93_green_93_variants_bskk_small_R1_H2_R1.H3`:
BSKK23 Proposition 2.2 restricted to divisors of degree in `(√n, θn]`
for monic integer polynomials with uniform coefficients in `{0, …, M}` and `a₀ ≠ 0`,
using the four-prime finite-field reduction modulo `{2, 3, 5, 7}`.
-/

open scoped BigOperators Classical
open Polynomial

namespace BSKK


/-
# Section 1: Polynomial Basics over `ZMod p`, Proposition 8.1, Smooth/Rough Decomposition, and `Δ_𝒫`
-/



/- Section 1.1: Monic Polynomials over `ZMod p` -/

noncomputable def polyOf (p d : ℕ) (c : Fin d → Fin p) : (ZMod p)[X] :=
  X ^ d + ∑ j : Fin d, C ((c j : ℕ) : ZMod p) * X ^ (j : ℕ)

lemma polyOf_coeff_lt {p d : ℕ} (c : Fin d → Fin p) {k : ℕ} (hk : k < d) :
    (polyOf p d c).coeff k = ((c ⟨k, hk⟩ : ℕ) : ZMod p) := by
  unfold polyOf
  rw [coeff_add, coeff_X_pow, if_neg (ne_of_lt hk), zero_add, finsetSum_coeff]
  simp only [coeff_C_mul, coeff_X_pow]
  rw [Finset.sum_eq_single ⟨k, hk⟩]
  · simp
  · intro b _ hb
    have : k ≠ (b : ℕ) := fun h => hb (Fin.ext h.symm)
    simp [this]
  · intro h; exact absurd (Finset.mem_univ _) h

lemma polyOf_coeff_eq {p d : ℕ} (c : Fin d → Fin p) :
    (polyOf p d c).coeff d = 1 := by
  unfold polyOf
  rw [coeff_add, coeff_X_pow, if_pos rfl, finsetSum_coeff]
  have h0 : ∑ x : Fin d, (C ((c x : ℕ) : ZMod p) * X ^ (x : ℕ)).coeff d = 0 := by
    apply Finset.sum_eq_zero
    intro x _
    rw [coeff_C_mul, coeff_X_pow, if_neg (ne_of_gt x.isLt), mul_zero]
  rw [h0, add_zero]

lemma polyOf_coeff_gt {p d : ℕ} (c : Fin d → Fin p) {k : ℕ} (hk : d < k) :
    (polyOf p d c).coeff k = 0 := by
  unfold polyOf
  rw [coeff_add, coeff_X_pow, if_neg (ne_of_gt hk), zero_add, finsetSum_coeff]
  apply Finset.sum_eq_zero
  intro x _
  rw [coeff_C_mul, coeff_X_pow, if_neg (ne_of_gt (lt_trans x.isLt hk)), mul_zero]

lemma polyOf_natDegree {p d : ℕ} [NeZero p] [Nontrivial (ZMod p)] (c : Fin d → Fin p) :
    (polyOf p d c).natDegree = d := by
  apply le_antisymm
  · rw [natDegree_le_iff_coeff_eq_zero]
    intro k hk; exact polyOf_coeff_gt c hk
  · apply le_natDegree_of_ne_zero
    rw [polyOf_coeff_eq]; exact one_ne_zero

lemma polyOf_monic {p d : ℕ} [NeZero p] [Nontrivial (ZMod p)] (c : Fin d → Fin p) :
    (polyOf p d c).Monic := by
  rw [Monic, leadingCoeff, polyOf_natDegree, polyOf_coeff_eq]

lemma polyOf_injective {p d : ℕ} [NeZero p] : Function.Injective (polyOf p d) := by
  intro c₁ c₂ h
  funext k
  have hk := congr_arg (fun f => f.coeff (k : ℕ)) h
  rw [polyOf_coeff_lt c₁ k.isLt, polyOf_coeff_lt c₂ k.isLt] at hk
  have hv : ((c₁ k : ℕ) : ZMod p).val = ((c₂ k : ℕ) : ZMod p).val := congr_arg ZMod.val hk
  rw [ZMod.val_natCast_of_lt (c₁ k).isLt, ZMod.val_natCast_of_lt (c₂ k).isLt] at hv
  exact Fin.ext hv

lemma exists_polyOf {p d : ℕ} [NeZero p] (f : (ZMod p)[X]) (hf : f.Monic) (hd : f.natDegree = d) :
    ∃ c : Fin d → Fin p, polyOf p d c = f := by
  refine ⟨fun j => ⟨(f.coeff (j : ℕ)).val, ZMod.val_lt _⟩, ?_⟩
  ext k
  by_cases hlt : k < d
  · rw [polyOf_coeff_lt _ hlt]; simp
  · by_cases heq : k = d
    · subst heq
      rw [polyOf_coeff_eq, ← hd, ← leadingCoeff, hf.leadingCoeff]
    · have hgt : d < k := lt_of_le_of_ne (not_lt.mp hlt) (Ne.symm heq)
      rw [polyOf_coeff_gt _ hgt]
      exact (coeff_eq_zero_of_natDegree_lt (hd ▸ hgt)).symm

noncomputable def MonicPoly (p d : ℕ) : Finset (ZMod p)[X] :=
  Finset.univ.image (polyOf p d)

lemma mem_MonicPoly {p d : ℕ} [Fact p.Prime] {f : (ZMod p)[X]} :
    f ∈ MonicPoly p d ↔ f.Monic ∧ f.natDegree = d := by
  constructor
  · rintro hf
    rcases Finset.mem_image.mp hf with ⟨c, _, rfl⟩
    exact ⟨polyOf_monic c, polyOf_natDegree c⟩
  · rintro ⟨hm, hd⟩
    rcases exists_polyOf f hm hd with ⟨c, rfl⟩
    exact Finset.mem_image_of_mem _ (Finset.mem_univ c)

lemma card_MonicPoly (p d : ℕ) [NeZero p] : (MonicPoly p d).card = p ^ d := by
  rw [MonicPoly, Finset.card_image_of_injective _ polyOf_injective]
  simp [Fintype.card_pi]

noncomputable def MonicPolyLe (p m : ℕ) : Finset (ZMod p)[X] :=
  (Finset.range (m + 1)).biUnion (MonicPoly p)

lemma mem_MonicPolyLe {p m : ℕ} [Fact p.Prime] {f : (ZMod p)[X]} :
    f ∈ MonicPolyLe p m ↔ f.Monic ∧ f.natDegree ≤ m := by
  simp only [MonicPolyLe, Finset.mem_biUnion, Finset.mem_range, mem_MonicPoly]
  constructor
  · rintro ⟨d, hd, hm, rfl⟩; exact ⟨hm, Nat.lt_succ_iff.mp hd⟩
  · rintro ⟨hm, hle⟩; exact ⟨f.natDegree, Nat.lt_succ_iff.mpr hle, hm, rfl⟩

/- Section 1.2: Norm `‖f‖_p = p^(deg f)` -/

noncomputable def normP (p : ℕ) (f : (ZMod p)[X]) : ℝ := (p : ℝ) ^ f.natDegree

lemma normP_pos {p : ℕ} [Fact p.Prime] (f : (ZMod p)[X]) : 0 < normP p f :=
  pow_pos (Nat.cast_pos.mpr (Fact.out : p.Prime).pos) _

lemma normP_nonneg {p : ℕ} (f : (ZMod p)[X]) : 0 ≤ normP p f := by
  unfold normP; positivity

lemma normP_one {p : ℕ} : normP p 1 = 1 := by
  simp [normP]

lemma normP_mul {p : ℕ} [Fact p.Prime] {f g : (ZMod p)[X]} (hf : f ≠ 0) (hg : g ≠ 0) :
    normP p (f * g) = normP p f * normP p g := by
  simp only [normP, natDegree_mul hf hg, pow_add]

lemma normP_prod {p : ℕ} [Fact p.Prime] {ι : Type*} (s : Finset ι) (f : ι → (ZMod p)[X])
    (hf : ∀ i ∈ s, f i ≠ 0) :
    normP p (∏ i ∈ s, f i) = ∏ i ∈ s, normP p (f i) := by
  induction s using Finset.cons_induction with
  | empty => simp [normP_one]
  | cons a s ha ih =>
    rw [Finset.prod_cons, Finset.prod_cons, normP_mul (hf a (Finset.mem_cons_self a s))]
    · rw [ih (fun i hi => hf i (Finset.mem_cons_of_mem hi))]
    · exact Finset.prod_ne_zero_iff.mpr (fun i hi => hf i (Finset.mem_cons_of_mem hi))

lemma two_le_normP_of_pos_deg {p : ℕ} [Fact p.Prime] {f : (ZMod p)[X]} (hd : 1 ≤ f.natDegree) :
    (2 : ℝ) ≤ normP p f := by
  have hp : (2 : ℝ) ≤ p := by exact_mod_cast (Fact.out : p.Prime).two_le
  calc (2 : ℝ) = 2 ^ 1 := (pow_one 2).symm
    _ ≤ (p : ℝ) ^ 1 := by gcongr
    _ ≤ (p : ℝ) ^ f.natDegree := pow_le_pow_right₀ (by linarith) hd

/- Section 1.3: Irreducible Monic Polynomials & Proposition 8.1 -/

noncomputable def IrredPoly (p d : ℕ) : Finset (ZMod p)[X] :=
  (MonicPoly p d).filter Irreducible

noncomputable def IrredLeAll (p m : ℕ) : Finset (ZMod p)[X] :=
  (Finset.Icc 1 m).biUnion (IrredPoly p)

noncomputable def IrredLe (p m : ℕ) : Finset (ZMod p)[X] :=
  (IrredLeAll p m).filter (fun f => f.coeff 0 ≠ 0)

lemma mem_IrredPoly {p d : ℕ} [Fact p.Prime] {f : (ZMod p)[X]} :
    f ∈ IrredPoly p d ↔ f.Monic ∧ f.natDegree = d ∧ Irreducible f := by
  simp [IrredPoly, mem_MonicPoly, and_assoc]

lemma mem_IrredLeAll {p m : ℕ} [Fact p.Prime] {f : (ZMod p)[X]} :
    f ∈ IrredLeAll p m ↔ f.Monic ∧ 1 ≤ f.natDegree ∧ f.natDegree ≤ m ∧ Irreducible f := by
  simp only [IrredLeAll, Finset.mem_biUnion, Finset.mem_Icc, mem_IrredPoly]
  constructor
  · rintro ⟨d, ⟨h1, h2⟩, hm, rfl, hi⟩; exact ⟨hm, h1, h2, hi⟩
  · rintro ⟨hm, h1, h2, hi⟩; exact ⟨f.natDegree, ⟨h1, h2⟩, hm, rfl, hi⟩

lemma mem_IrredLe {p m : ℕ} [Fact p.Prime] {f : (ZMod p)[X]} :
    f ∈ IrredLe p m ↔ f.Monic ∧ 1 ≤ f.natDegree ∧ f.natDegree ≤ m ∧ Irreducible f ∧ f.coeff 0 ≠ 0 := by
  simp [IrredLe, mem_IrredLeAll, and_assoc]

lemma irred_ne_X_iff_coeff_zero_ne {p : ℕ} [Fact p.Prime] {f : (ZMod p)[X]}
    (hm : f.Monic) (hi : Irreducible f) : f ≠ X ↔ f.coeff 0 ≠ 0 := by
  constructor
  · intro hne h0
    have hdvd : X ∣ f := Polynomial.X_dvd_iff.mpr h0
    have hassoc : Associated f X := (hi.dvd_iff.mp hdvd).resolve_left Polynomial.not_isUnit_X
    exact hne (Polynomial.eq_of_monic_of_associated hm monic_X hassoc)
  · intro h0 hEq
    subst hEq; simp at h0

/-- Proposition 8.1 (upper bound): `π_p(d) ≤ p^d / d` for `d ≥ 1`. -/
lemma card_IrredPoly_mul_le (p d : ℕ) [Fact p.Prime] (hd : 1 ≤ d) :
    d * (IrredPoly p d).card ≤ p ^ d := by
  have hp : 1 < p := (Fact.out : p.Prime).one_lt
  have hne : (X ^ p ^ d - X : (ZMod p)[X]) ≠ 0 :=
    FiniteField.X_pow_card_pow_sub_X_ne_zero (ZMod p) (Nat.pos_iff_ne_zero.mp hd) hp
  have hdvd_each : ∀ f ∈ IrredPoly p d, f ∣ (X ^ p ^ d - X : (ZMod p)[X]) := by
    intro f hf
    rcases mem_IrredPoly.mp hf with ⟨_, hdeg, hi⟩
    have h1 := hi.natDegree_dvd_iff_dvd_X_pow_card_pow_sub_X (n := d)
    have hcard : Nat.card (ZMod p) = p := by simp [ZMod.card]
    rw [hcard] at h1
    exact h1.mp (hdeg ▸ dvd_refl d)
  have hcop : Set.Pairwise (IrredPoly p d : Set (ZMod p)[X]) IsCoprime := by
    intro f hf g hg hne'
    rcases mem_IrredPoly.mp hf with ⟨hmf, _, hif⟩
    rcases mem_IrredPoly.mp hg with ⟨hmg, _, hig⟩
    exact (UniqueFactorizationMonoid.irreducible_iff_prime.mp hif).coprime_iff_not_dvd.mpr fun hdvd =>
      hne' (Polynomial.eq_of_monic_of_associated hmf hmg
        ((hig.dvd_iff.mp hdvd).resolve_left hif.not_isUnit).symm)
  have hprod_dvd : (∏ f ∈ IrredPoly p d, f) ∣ (X ^ p ^ d - X : (ZMod p)[X]) :=
    Finset.prod_dvd_of_coprime hcop hdvd_each
  have hdeg_le := Polynomial.natDegree_le_of_dvd hprod_dvd hne
  have hdeg_rhs : (X ^ p ^ d - X : (ZMod p)[X]).natDegree = p ^ d :=
    FiniteField.X_pow_card_pow_sub_X_natDegree_eq (ZMod p) (Nat.pos_iff_ne_zero.mp hd) hp
  have hdeg_lhs : (∏ f ∈ IrredPoly p d, f).natDegree = d * (IrredPoly p d).card := by
    rw [Polynomial.natDegree_prod _ _ (fun f hf => (mem_IrredPoly.mp hf).1.ne_zero)]
    calc ∑ f ∈ IrredPoly p d, f.natDegree
        = ∑ _f ∈ IrredPoly p d, d := Finset.sum_congr rfl (fun f hf => (mem_IrredPoly.mp hf).2.1)
      _ = (IrredPoly p d).card * d := by simp
      _ = d * (IrredPoly p d).card := mul_comm _ _
  omega

lemma card_IrredPoly_le (p d : ℕ) [Fact p.Prime] (hd : 1 ≤ d) :
    ((IrredPoly p d).card : ℝ) ≤ (p : ℝ) ^ d / (d : ℝ) := by
  have hdpos : (0 : ℝ) < d := Nat.cast_pos.mpr hd
  rw [le_div_iff₀ hdpos, mul_comm]
  exact_mod_cast card_IrredPoly_mul_le p d hd

lemma sum_inv_normP_IrredPoly_le (p d : ℕ) [Fact p.Prime] (hd : 1 ≤ d) :
    ∑ I ∈ IrredPoly p d, 1 / normP p I ≤ 1 / (d : ℝ) := by
  have h1 : ∑ I ∈ IrredPoly p d, 1 / normP p I = ((IrredPoly p d).card : ℝ) / (p : ℝ) ^ d := by
    rw [div_eq_mul_inv, ← nsmul_eq_mul, ← Finset.sum_const]
    apply Finset.sum_congr rfl
    intro I hI
    rw [one_div, normP, (mem_IrredPoly.mp hI).2.1]
  rw [h1]
  have hpd : (0 : ℝ) < (p : ℝ) ^ d := pow_pos (Nat.cast_pos.mpr (Fact.out : p.Prime).pos) d
  rw [div_le_iff₀ hpd, one_div_mul_eq_div]
  exact card_IrredPoly_le p d hd

lemma harmonic_le_one_add_log (m : ℕ) (hm : 1 ≤ m) :
    ∑ d ∈ Finset.Icc 1 m, (1 : ℝ) / d ≤ 1 + Real.log m := by
  induction m with
  | zero => omega
  | succ k ih =>
    by_cases hk : k = 0
    · subst hk; simp
    · have hk1 : 1 ≤ k := Nat.one_le_iff_ne_zero.mpr hk
      have hsplit : Finset.Icc 1 (k + 1) = insert (k + 1) (Finset.Icc 1 k) := by
        ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      rw [hsplit, Finset.sum_insert (by simp)]
      have hih := ih hk1
      have hkpos : (0 : ℝ) < k := Nat.cast_pos.mpr hk1
      have hk1pos : (0 : ℝ) < (k + 1 : ℕ) := Nat.cast_pos.mpr (Nat.succ_pos k)
      have hlog : (1 : ℝ) / (k + 1 : ℕ) ≤ Real.log (k + 1 : ℕ) - Real.log k := by
        rw [← Real.log_div hk1pos.ne' hkpos.ne']
        have hstep : (1 : ℝ) - (k : ℝ) / (k + 1 : ℕ) = 1 / (k + 1 : ℕ) := by
          push_cast; field_simp; ring
        have hle := Real.log_le_sub_one_of_pos (div_pos hkpos hk1pos)
        have hneg : -Real.log ((k : ℝ) / (k + 1 : ℕ)) = Real.log ((k + 1 : ℕ) / (k : ℝ)) := by
          rw [← Real.log_inv, inv_div]
        linarith
      linarith

lemma sum_inv_normP_IrredLe_le (p m : ℕ) [Fact p.Prime] (hm : 1 ≤ m) :
    ∑ I ∈ IrredLe p m, 1 / normP p I ≤ 1 + Real.log m := by
  have hsub : IrredLe p m ⊆ IrredLeAll p m := Finset.filter_subset _ _
  calc ∑ I ∈ IrredLe p m, 1 / normP p I
      ≤ ∑ I ∈ IrredLeAll p m, 1 / normP p I :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub (fun I _ _ => div_nonneg zero_le_one (normP_nonneg I))
    _ = ∑ d ∈ Finset.Icc 1 m, ∑ I ∈ IrredPoly p d, 1 / normP p I := by
        rw [IrredLeAll, Finset.sum_biUnion]
        intro d₁ _ d₂ _ hne
        change Disjoint (IrredPoly p d₁) (IrredPoly p d₂)
        rw [Finset.disjoint_left]
        intro f hf₁ hf₂
        exact hne ((mem_IrredPoly.mp hf₁).2.1.symm.trans (mem_IrredPoly.mp hf₂).2.1)
    _ ≤ ∑ d ∈ Finset.Icc 1 m, (1 : ℝ) / d :=
        Finset.sum_le_sum (fun d hd => sum_inv_normP_IrredPoly_le p d (Finset.mem_Icc.mp hd).1)
    _ ≤ 1 + Real.log m := harmonic_le_one_add_log m hm

lemma sum_inv_normP_sq_IrredLe_le (p m : ℕ) [Fact p.Prime] :
    ∑ I ∈ IrredLe p m, 1 / (normP p I) ^ 2 ≤ 1 := by
  have hsub : IrredLe p m ⊆ IrredLeAll p m := Finset.filter_subset _ _
  have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast (Fact.out : p.Prime).two_le
  calc ∑ I ∈ IrredLe p m, 1 / (normP p I) ^ 2
      ≤ ∑ I ∈ IrredLeAll p m, 1 / (normP p I) ^ 2 :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub (fun I _ _ => by positivity)
    _ = ∑ d ∈ Finset.Icc 1 m, ∑ I ∈ IrredPoly p d, 1 / (normP p I) ^ 2 := by
        rw [IrredLeAll, Finset.sum_biUnion]
        intro d₁ _ d₂ _ hne
        change Disjoint (IrredPoly p d₁) (IrredPoly p d₂)
        rw [Finset.disjoint_left]
        intro f hf₁ hf₂
        exact hne ((mem_IrredPoly.mp hf₁).2.1.symm.trans (mem_IrredPoly.mp hf₂).2.1)
    _ ≤ ∑ d ∈ Finset.Icc 1 m, (1 / 2 : ℝ) ^ d := by
        apply Finset.sum_le_sum
        intro d hd
        have hd1 : 1 ≤ d := (Finset.mem_Icc.mp hd).1
        have hpd : (0 : ℝ) < (p : ℝ) ^ d := pow_pos (by linarith) d
        have h1 : ∑ I ∈ IrredPoly p d, 1 / (normP p I) ^ 2 =
            ((IrredPoly p d).card : ℝ) / ((p : ℝ) ^ d) ^ 2 := by
          rw [div_eq_mul_inv, ← nsmul_eq_mul, ← Finset.sum_const]
          apply Finset.sum_congr rfl
          intro I hI
          rw [one_div, normP, (mem_IrredPoly.mp hI).2.1]
        rw [h1]
        have hc := card_IrredPoly_le p d hd1
        have hd_ge1 : (1 : ℝ) ≤ d := by exact_mod_cast hd1
        calc ((IrredPoly p d).card : ℝ) / ((p : ℝ) ^ d) ^ 2
            ≤ ((p : ℝ) ^ d / (d : ℝ)) / ((p : ℝ) ^ d) ^ 2 := by gcongr
          _ = 1 / ((d : ℝ) * (p : ℝ) ^ d) := by field_simp
          _ ≤ 1 / (1 * (2 : ℝ) ^ d) := by gcongr
          _ = (1 / 2 : ℝ) ^ d := by rw [one_mul, one_div_pow]
    _ ≤ 1 := by
        have hgeom : ∀ k : ℕ, ∑ d ∈ Finset.Icc 1 k, (1 / 2 : ℝ) ^ d = 1 - (1 / 2 : ℝ) ^ k := by
          intro k
          induction k with
          | zero => simp
          | succ k ih =>
            have hsp : Finset.Icc 1 (k + 1) = insert (k + 1) (Finset.Icc 1 k) := by
              ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
            rw [hsp, Finset.sum_insert (by simp), ih]
            ring
        rw [hgeom m]
        linarith [pow_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2) m]

/- Section 1.4: Unique Factorization, `ω`, `τ`, Smooth and Rough Parts -/

lemma monic_of_mem_normalizedFactors {p : ℕ} [Fact p.Prime] {f I : (ZMod p)[X]}
    (hI : I ∈ UniqueFactorizationMonoid.normalizedFactors f) : I.Monic := by
  have hnorm := UniqueFactorizationMonoid.normalize_normalized_factor I hI
  have hne := (UniqueFactorizationMonoid.irreducible_of_normalized_factor I hI).ne_zero
  exact (Polynomial.normalize_eq_self_iff_monic hne).mp hnorm

lemma normalizedFactors_prod_of_monic {p : ℕ} [Fact p.Prime] {f : (ZMod p)[X]} (hf : f.Monic) :
    (UniqueFactorizationMonoid.normalizedFactors f).prod = f := by
  rw [UniqueFactorizationMonoid.prod_normalizedFactors_eq hf.ne_zero, hf.normalize_eq_self]

noncomputable def omegaP {p : ℕ} [Fact p.Prime] (f : (ZMod p)[X]) : ℕ :=
  (UniqueFactorizationMonoid.normalizedFactors f).toFinset.card

noncomputable def tauP {p : ℕ} [Fact p.Prime] (f : (ZMod p)[X]) : ℕ :=
  ∏ I ∈ (UniqueFactorizationMonoid.normalizedFactors f).toFinset,
    ((UniqueFactorizationMonoid.normalizedFactors f).count I + 1)

noncomputable def smoothPart {p : ℕ} [Fact p.Prime] (m : ℕ) (f : (ZMod p)[X]) : (ZMod p)[X] :=
  ((UniqueFactorizationMonoid.normalizedFactors f).filter
    (fun I => I.coeff 0 ≠ 0 ∧ I.natDegree ≤ m)).prod

noncomputable def roughPart {p : ℕ} [Fact p.Prime] (m : ℕ) (f : (ZMod p)[X]) : (ZMod p)[X] :=
  ((UniqueFactorizationMonoid.normalizedFactors f).filter
    (fun I => ¬(I.coeff 0 ≠ 0 ∧ I.natDegree ≤ m))).prod

def IsSmooth {p : ℕ} [Fact p.Prime] (m : ℕ) (f : (ZMod p)[X]) : Prop :=
  f.Monic ∧ ∀ I ∈ UniqueFactorizationMonoid.normalizedFactors f, I.coeff 0 ≠ 0 ∧ I.natDegree ≤ m

def IsRough {p : ℕ} [Fact p.Prime] (m : ℕ) (f : (ZMod p)[X]) : Prop :=
  f.Monic ∧ ∀ I ∈ UniqueFactorizationMonoid.normalizedFactors f, ¬(I.coeff 0 ≠ 0 ∧ I.natDegree ≤ m)

lemma smoothPart_monic {p : ℕ} [Fact p.Prime] (m : ℕ) (f : (ZMod p)[X]) :
    (smoothPart m f).Monic := by
  unfold smoothPart
  have h := monic_multiset_prod_of_monic
    ((UniqueFactorizationMonoid.normalizedFactors f).filter (fun I => I.coeff 0 ≠ 0 ∧ I.natDegree ≤ m))
    id (fun I hI => monic_of_mem_normalizedFactors (Multiset.mem_of_mem_filter hI))
  simpa using h

lemma roughPart_monic {p : ℕ} [Fact p.Prime] (m : ℕ) (f : (ZMod p)[X]) :
    (roughPart m f).Monic := by
  unfold roughPart
  have h := monic_multiset_prod_of_monic
    ((UniqueFactorizationMonoid.normalizedFactors f).filter (fun I => ¬(I.coeff 0 ≠ 0 ∧ I.natDegree ≤ m)))
    id (fun I hI => monic_of_mem_normalizedFactors (Multiset.mem_of_mem_filter hI))
  simpa using h

lemma smoothPart_mul_roughPart {p : ℕ} [Fact p.Prime] (m : ℕ) {f : (ZMod p)[X]} (hf : f.Monic) :
    smoothPart m f * roughPart m f = f := by
  unfold smoothPart roughPart
  rw [← Multiset.prod_add, Multiset.filter_add_not, normalizedFactors_prod_of_monic hf]

lemma normalizedFactors_of_monic_prod {p : ℕ} [Fact p.Prime] (s : Multiset (ZMod p)[X])
    (hs : ∀ I ∈ s, I.Monic ∧ Irreducible I) :
    UniqueFactorizationMonoid.normalizedFactors s.prod = s := by
  rw [UniqueFactorizationMonoid.normalizedFactors_prod_eq s (fun I hI => (hs I hI).2)]
  conv_rhs => rw [← Multiset.map_id s]
  exact Multiset.map_congr rfl (fun I hI => (hs I hI).1.normalize_eq_self)

lemma normalizedFactors_smoothPart {p : ℕ} [Fact p.Prime] (m : ℕ) (f : (ZMod p)[X]) :
    UniqueFactorizationMonoid.normalizedFactors (smoothPart m f) =
      (UniqueFactorizationMonoid.normalizedFactors f).filter
        (fun I => I.coeff 0 ≠ 0 ∧ I.natDegree ≤ m) := by
  apply normalizedFactors_of_monic_prod
  intro I hI
  have hI' := Multiset.mem_of_mem_filter hI
  exact ⟨monic_of_mem_normalizedFactors hI',
    UniqueFactorizationMonoid.irreducible_of_normalized_factor I hI'⟩

lemma normalizedFactors_roughPart {p : ℕ} [Fact p.Prime] (m : ℕ) (f : (ZMod p)[X]) :
    UniqueFactorizationMonoid.normalizedFactors (roughPart m f) =
      (UniqueFactorizationMonoid.normalizedFactors f).filter
        (fun I => ¬(I.coeff 0 ≠ 0 ∧ I.natDegree ≤ m)) := by
  apply normalizedFactors_of_monic_prod
  intro I hI
  have hI' := Multiset.mem_of_mem_filter hI
  exact ⟨monic_of_mem_normalizedFactors hI',
    UniqueFactorizationMonoid.irreducible_of_normalized_factor I hI'⟩

lemma isSmooth_smoothPart {p : ℕ} [Fact p.Prime] (m : ℕ) (f : (ZMod p)[X]) :
    IsSmooth m (smoothPart m f) := by
  refine ⟨smoothPart_monic m f, fun I hI => ?_⟩
  rw [normalizedFactors_smoothPart] at hI
  exact (Multiset.mem_filter.mp hI).2

lemma isRough_roughPart {p : ℕ} [Fact p.Prime] (m : ℕ) (f : (ZMod p)[X]) :
    IsRough m (roughPart m f) := by
  refine ⟨roughPart_monic m f, fun I hI => ?_⟩
  rw [normalizedFactors_roughPart] at hI
  exact (Multiset.mem_filter.mp hI).2

lemma coeff_zero_ne_of_isSmooth {p : ℕ} [Fact p.Prime] {m : ℕ} {f : (ZMod p)[X]}
    (hf : IsSmooth m f) : f.coeff 0 ≠ 0 := by
  rw [← normalizedFactors_prod_of_monic hf.1]
  have hprod : ((UniqueFactorizationMonoid.normalizedFactors f).prod).coeff 0 =
      ((UniqueFactorizationMonoid.normalizedFactors f).map (fun I => I.coeff 0)).prod := by
    induction (UniqueFactorizationMonoid.normalizedFactors f) using Multiset.induction_on with
    | empty => simp
    | cons a s ih => simp [Polynomial.mul_coeff_zero, ih]
  rw [hprod]
  exact Multiset.prod_ne_zero (fun h0 => by
    rcases Multiset.mem_map.mp h0 with ⟨I, hI, hI0⟩
    exact (hf.2 I hI).1 hI0)

lemma isRough_iff_not_dvd_IrredLe {p : ℕ} [Fact p.Prime] {m : ℕ} {f : (ZMod p)[X]} (hf : f.Monic) :
    IsRough m f ↔ ∀ I ∈ IrredLe p m, ¬ (I ∣ f) := by
  constructor
  · intro hr I hI hdvd
    rcases mem_IrredLe.mp hI with ⟨hmI, _, hle, hiI, hc0⟩
    have hmem : I ∈ UniqueFactorizationMonoid.normalizedFactors f := by
      have hnorm : normalize I = I := hmI.normalize_eq_self
      rw [← hnorm]
      have hle' := (UniqueFactorizationMonoid.dvd_iff_normalizedFactors_le_normalizedFactors
        hiI.ne_zero hf.ne_zero).mp hdvd
      have hself : normalize I ∈ UniqueFactorizationMonoid.normalizedFactors I := by
        rw [UniqueFactorizationMonoid.normalizedFactors_irreducible hiI]; simp
      exact Multiset.mem_of_le hle' hself
    exact hr.2 I hmem ⟨hc0, hle⟩
  · intro hnot
    refine ⟨hf, fun I hI ⟨hc0, hle⟩ => ?_⟩
    have hmI := monic_of_mem_normalizedFactors hI
    have hiI := UniqueFactorizationMonoid.irreducible_of_normalized_factor I hI
    have hd1 : 1 ≤ I.natDegree := Nat.one_le_iff_ne_zero.mpr fun h0 => by
      have hunit : IsUnit I := by
        rw [Polynomial.isUnit_iff_degree_eq_zero]
        exact (Polynomial.degree_eq_natDegree hiI.ne_zero).trans (by simp [h0])
      exact hiI.not_isUnit hunit
    exact hnot I (mem_IrredLe.mpr ⟨hmI, hd1, hle, hiI, hc0⟩)
      (UniqueFactorizationMonoid.dvd_of_mem_normalizedFactors hI)

lemma normalizedFactors_mul_of_monic {p : ℕ} [Fact p.Prime] {f g : (ZMod p)[X]}
    (hf : f.Monic) (hg : g.Monic) :
    UniqueFactorizationMonoid.normalizedFactors (f * g) =
      UniqueFactorizationMonoid.normalizedFactors f +
      UniqueFactorizationMonoid.normalizedFactors g :=
  UniqueFactorizationMonoid.normalizedFactors_mul hf.ne_zero hg.ne_zero

lemma smoothPart_eq_self_of_isSmooth {p : ℕ} [Fact p.Prime] {m : ℕ} {f : (ZMod p)[X]}
    (hf : IsSmooth m f) : smoothPart m f = f := by
  unfold smoothPart
  rw [Multiset.filter_eq_self.mpr hf.2, normalizedFactors_prod_of_monic hf.1]

lemma roughPart_eq_self_of_isRough {p : ℕ} [Fact p.Prime] {m : ℕ} {f : (ZMod p)[X]}
    (hf : IsRough m f) : roughPart m f = f := by
  unfold roughPart
  rw [Multiset.filter_eq_self.mpr hf.2, normalizedFactors_prod_of_monic hf.1]

lemma smoothPart_mul {p : ℕ} [Fact p.Prime] (m : ℕ) {f g : (ZMod p)[X]}
    (hf : f.Monic) (hg : g.Monic) :
    smoothPart m (f * g) = smoothPart m f * smoothPart m g := by
  unfold smoothPart
  rw [normalizedFactors_mul_of_monic hf hg, Multiset.filter_add, Multiset.prod_add]

lemma roughPart_mul {p : ℕ} [Fact p.Prime] (m : ℕ) {f g : (ZMod p)[X]}
    (hf : f.Monic) (hg : g.Monic) :
    roughPart m (f * g) = roughPart m f * roughPart m g := by
  unfold roughPart
  rw [normalizedFactors_mul_of_monic hf hg, Multiset.filter_add, Multiset.prod_add]

lemma smoothPart_dvd_smoothPart {p : ℕ} [Fact p.Prime] {m₁ m₂ : ℕ} (hm : m₁ ≤ m₂)
    (f : (ZMod p)[X]) : smoothPart m₁ f ∣ smoothPart m₂ f := by
  unfold smoothPart
  apply Multiset.prod_dvd_prod_of_le
  rw [Multiset.le_iff_count]
  intro I
  by_cases h1 : I.coeff 0 ≠ 0 ∧ I.natDegree ≤ m₁
  · have h2 : I.coeff 0 ≠ 0 ∧ I.natDegree ≤ m₂ := ⟨h1.1, le_trans h1.2 hm⟩
    simp [h1, h2]
  · simp [h1]

lemma omegaP_mul_le {p : ℕ} [Fact p.Prime] {f g : (ZMod p)[X]} (hf : f.Monic) (hg : g.Monic) :
    omegaP (f * g) ≤ omegaP f + omegaP g := by
  unfold omegaP
  rw [normalizedFactors_mul_of_monic hf hg, Multiset.toFinset_add]
  exact Finset.card_union_le _ _

lemma tauP_pos {p : ℕ} [Fact p.Prime] (f : (ZMod p)[X]) : 1 ≤ tauP f := by
  unfold tauP
  exact Finset.one_le_prod' (fun _ _ => Nat.succ_pos _)

lemma tauP_mul_le {p : ℕ} [Fact p.Prime] {f g : (ZMod p)[X]} (hf : f.Monic) (hg : g.Monic) :
    tauP (f * g) ≤ tauP f * tauP g := by
  unfold tauP
  rw [normalizedFactors_mul_of_monic hf hg, Multiset.toFinset_add]
  set sf := UniqueFactorizationMonoid.normalizedFactors f
  set sg := UniqueFactorizationMonoid.normalizedFactors g
  have h1 : ∀ I ∈ sf.toFinset ∪ sg.toFinset,
      (sf + sg).count I + 1 ≤ (sf.count I + 1) * (sg.count I + 1) := by
    intro I _
    rw [Multiset.count_add]
    nlinarith
  calc ∏ I ∈ sf.toFinset ∪ sg.toFinset, ((sf + sg).count I + 1)
      ≤ ∏ I ∈ sf.toFinset ∪ sg.toFinset, ((sf.count I + 1) * (sg.count I + 1)) :=
        Finset.prod_le_prod' h1
    _ = (∏ I ∈ sf.toFinset ∪ sg.toFinset, (sf.count I + 1)) *
        (∏ I ∈ sf.toFinset ∪ sg.toFinset, (sg.count I + 1)) := Finset.prod_mul_distrib
    _ = (∏ I ∈ sf.toFinset, (sf.count I + 1)) * (∏ I ∈ sg.toFinset, (sg.count I + 1)) := by
        congr 1
        · symm
          apply Finset.prod_subset Finset.subset_union_left
          intro I _ hI
          simp [Multiset.count_eq_zero.mpr (by simpa using hI)]
        · symm
          apply Finset.prod_subset Finset.subset_union_right
          intro I _ hI
          simp [Multiset.count_eq_zero.mpr (by simpa using hI)]

lemma tauP_le_of_dvd {p : ℕ} [Fact p.Prime] {f g : (ZMod p)[X]}
    (hf : f.Monic) (hg : g.Monic) (hdvd : f ∣ g) : tauP f ≤ tauP g := by
  have hle := (UniqueFactorizationMonoid.dvd_iff_normalizedFactors_le_normalizedFactors
    hf.ne_zero hg.ne_zero).mp hdvd
  unfold tauP
  have hsub : (UniqueFactorizationMonoid.normalizedFactors f).toFinset ⊆
      (UniqueFactorizationMonoid.normalizedFactors g).toFinset := by
    intro I hI
    exact Multiset.mem_toFinset.mpr (Multiset.mem_of_le hle (Multiset.mem_toFinset.mp hI))
  calc ∏ I ∈ (UniqueFactorizationMonoid.normalizedFactors f).toFinset,
        ((UniqueFactorizationMonoid.normalizedFactors f).count I + 1)
      ≤ ∏ I ∈ (UniqueFactorizationMonoid.normalizedFactors f).toFinset,
        ((UniqueFactorizationMonoid.normalizedFactors g).count I + 1) :=
        Finset.prod_le_prod' (fun I _ => Nat.add_le_add_right (Multiset.le_iff_count.mp hle I) 1)
    _ ≤ ∏ I ∈ (UniqueFactorizationMonoid.normalizedFactors g).toFinset,
        ((UniqueFactorizationMonoid.normalizedFactors g).count I + 1) :=
        Finset.prod_le_prod_of_subset_of_one_le' hsub (fun _ _ _ => Nat.succ_pos _)

noncomputable def monicDivisors {p : ℕ} [Fact p.Prime] (f : (ZMod p)[X]) : Finset (ZMod p)[X] :=
  (MonicPolyLe p f.natDegree).filter (fun d => d ∣ f)

lemma mem_monicDivisors {p : ℕ} [Fact p.Prime] {f d : (ZMod p)[X]} (hf : f.Monic) :
    d ∈ monicDivisors f ↔ d.Monic ∧ d ∣ f := by
  simp only [monicDivisors, Finset.mem_filter, mem_MonicPolyLe]
  constructor
  · rintro ⟨⟨hm, _⟩, hdvd⟩; exact ⟨hm, hdvd⟩
  · rintro ⟨hm, hdvd⟩; exact ⟨⟨hm, Polynomial.natDegree_le_of_dvd hdvd hf.ne_zero⟩, hdvd⟩

lemma card_monicDivisors_eq_tauP {p : ℕ} [Fact p.Prime] {f : (ZMod p)[X]} (hf : f.Monic) :
    (monicDivisors f).card = tauP f := by
  set sf := UniqueFactorizationMonoid.normalizedFactors f
  set S := sf.toFinset
  let box : Finset ((I : S) → ℕ) := Fintype.piFinset (fun I : S => Finset.range (sf.count I.1 + 1))
  have hcard_box : box.card = tauP f := by
    rw [Fintype.card_piFinset]
    simp only [Finset.card_range, tauP]
    exact Finset.prod_coe_sort S (fun I => sf.count I + 1)
  have hnf_exp : ∀ e : (I : S) → ℕ,
      UniqueFactorizationMonoid.normalizedFactors (∏ I : S, I.1 ^ (e I)) =
        ∑ I : S, Multiset.replicate (e I) I.1 := by
    intro e
    have h1 : ∏ I : S, I.1 ^ (e I) = (∑ I : S, Multiset.replicate (e I) I.1).prod := by
      rw [Multiset.prod_sum]; exact Finset.prod_congr rfl (fun I _ => by simp)
    rw [h1]
    apply normalizedFactors_of_monic_prod
    intro J hJ
    rcases Multiset.mem_sum.mp hJ with ⟨I, _, hJI⟩
    rw [Multiset.eq_of_mem_replicate hJI]
    have hI := Multiset.mem_toFinset.mp I.2
    exact ⟨monic_of_mem_normalizedFactors hI,
      UniqueFactorizationMonoid.irreducible_of_normalized_factor _ hI⟩
  rw [← hcard_box]
  symm
  refine Finset.card_bij (fun (e : (I : S) → ℕ) _ => ∏ I : S, I.1 ^ (e I)) ?_ ?_ ?_
  · intro e he
    rw [mem_monicDivisors hf]
    have hmon : (∏ I : S, I.1 ^ (e I)).Monic :=
      monic_prod_of_monic _ _ (fun I _ => (monic_of_mem_normalizedFactors (Multiset.mem_toFinset.mp I.2)).pow _)
    refine ⟨hmon, ?_⟩
    rw [UniqueFactorizationMonoid.dvd_iff_normalizedFactors_le_normalizedFactors hmon.ne_zero hf.ne_zero]
    rw [hnf_exp e, Multiset.le_iff_count]
    intro J
    rw [Multiset.count_sum']
    by_cases hJ : J ∈ S
    · rw [Finset.sum_eq_single ⟨J, hJ⟩]
      · simp only [Multiset.count_replicate_self]
        have := (Fintype.mem_piFinset.mp he) ⟨J, hJ⟩
        exact Nat.lt_succ_iff.mp (Finset.mem_range.mp this)
      · intro I _ hne
        rw [Multiset.count_replicate, if_neg (fun h => hne (Subtype.ext h))]
      · intro h; exact absurd (Finset.mem_univ _) h
    · have h0 : ∑ I : S, Multiset.count J (Multiset.replicate (e I) I.1) = 0 := by
        apply Finset.sum_eq_zero
        intro I _
        rw [Multiset.count_replicate, if_neg (fun (h : I.1 = J) => hJ (h ▸ I.2))]
      rw [h0]; exact Nat.zero_le _
  · intro e₁ _ e₂ _ hEq
    have hms := congr_arg UniqueFactorizationMonoid.normalizedFactors hEq
    rw [hnf_exp e₁, hnf_exp e₂] at hms
    funext I
    have hc := congr_arg (Multiset.count I.1) hms
    simp only [Multiset.count_sum'] at hc
    rw [Finset.sum_eq_single I (fun J _ hne => by rw [Multiset.count_replicate, if_neg (fun h => hne (Subtype.ext h))]) (fun h => absurd (Finset.mem_univ _) h),
        Finset.sum_eq_single I (fun J _ hne => by rw [Multiset.count_replicate, if_neg (fun h => hne (Subtype.ext h))]) (fun h => absurd (Finset.mem_univ _) h)] at hc
    simpa using hc
  · intro d hd
    rcases (mem_monicDivisors hf).mp hd with ⟨hmd, hdvd⟩
    have hle := (UniqueFactorizationMonoid.dvd_iff_normalizedFactors_le_normalizedFactors
      hmd.ne_zero hf.ne_zero).mp hdvd
    refine ⟨fun I => (UniqueFactorizationMonoid.normalizedFactors d).count I.1, ?_, ?_⟩
    · rw [Fintype.mem_piFinset]
      intro I
      exact Finset.mem_range.mpr (Nat.lt_succ_iff.mpr (Multiset.le_iff_count.mp hle I.1))
    · have h1 : ∏ I : S, I.1 ^ ((UniqueFactorizationMonoid.normalizedFactors d).count I.1) =
          (∑ I : S, Multiset.replicate ((UniqueFactorizationMonoid.normalizedFactors d).count I.1) I.1).prod := by
        rw [Multiset.prod_sum]; exact Finset.prod_congr rfl (fun I _ => by simp)
      rw [h1]
      have hms : ∑ I : S, Multiset.replicate ((UniqueFactorizationMonoid.normalizedFactors d).count I.1) I.1 =
          UniqueFactorizationMonoid.normalizedFactors d := by
        ext J
        rw [Multiset.count_sum']
        by_cases hJ : J ∈ S
        · rw [Finset.sum_eq_single ⟨J, hJ⟩]
          · simp
          · intro I _ hne
            rw [Multiset.count_replicate, if_neg (fun h => hne (Subtype.ext h))]
          · intro h; exact absurd (Finset.mem_univ _) h
        · have h0 : (UniqueFactorizationMonoid.normalizedFactors d).count J = 0 :=
            Nat.eq_zero_of_le_zero ((Multiset.le_iff_count.mp hle J).trans
              (le_of_eq (Multiset.count_eq_zero.mpr (by simpa [S] using hJ))))
          rw [h0]
          apply Finset.sum_eq_zero
          intro I _
          rw [Multiset.count_replicate, if_neg (fun (h : I.1 = J) => hJ (h ▸ I.2))]
      rw [hms, normalizedFactors_prod_of_monic hmd]

/- Section 1.5: Sample Space, `Δ_𝒫` Projections, and `X^ν ∣ A_p` Bound -/

def p4 : Fin 4 → ℕ := ![2, 3, 5, 7]

instance p4_prime (i : Fin 4) : Fact (p4 i).Prime := by
  fin_cases i <;> exact ⟨by decide⟩

noncomputable def sampleSpace (M n : ℕ) : Finset (Fin n → Fin (M + 1)) :=
  Finset.univ.filter fun a => (Green93.monicPoly fun j => (a j : ℕ)).coeff 0 ≠ 0

lemma monicPoly_coeff_zero {M n : ℕ} (hn : 1 ≤ n) (a : Fin n → Fin (M + 1)) :
    (Green93.monicPoly fun j => (a j : ℕ)).coeff 0 = ((a ⟨0, hn⟩ : ℕ) : ℤ) := by
  unfold Green93.monicPoly
  rw [coeff_add, coeff_X_pow, if_neg (Nat.ne_of_lt hn), zero_add, finsetSum_coeff]
  simp only [coeff_C_mul, coeff_X_pow]
  rw [Finset.sum_eq_single ⟨0, hn⟩]
  · simp
  · intro b _ hb
    have : (0 : ℕ) ≠ (b : ℕ) := fun h => hb (Fin.ext h.symm)
    simp [this]
  · intro h; exact absurd (Finset.mem_univ _) h

lemma card_sampleSpace {M n : ℕ} (hn : 1 ≤ n) :
    (sampleSpace M n).card = M * (M + 1) ^ (n - 1) := by
  have h1 : sampleSpace M n =
      Finset.univ.filter (fun a : Fin n → Fin (M + 1) => (a ⟨0, hn⟩ : ℕ) ≠ 0) := by
    ext a
    simp [sampleSpace, monicPoly_coeff_zero hn]
  rw [h1]
  have hpi : (Finset.univ.filter (fun a : Fin n → Fin (M + 1) => (a ⟨0, hn⟩ : ℕ) ≠ 0)) =
      Fintype.piFinset (fun j : Fin n =>
        if j = ⟨0, hn⟩ then Finset.univ.filter (fun x : Fin (M + 1) => (x : ℕ) ≠ 0)
        else Finset.univ) := by
    ext a
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fintype.mem_piFinset]
    constructor
    · intro ha j
      split_ifs with hj
      · subst hj; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, ha⟩
      · exact Finset.mem_univ _
    · intro h
      have h0 := h ⟨0, hn⟩
      rw [if_pos rfl] at h0
      exact (Finset.mem_filter.mp h0).2
  rw [hpi, Fintype.card_piFinset]
  have hrewrite : (∏ j : Fin n,
      (if j = ⟨0, hn⟩ then Finset.univ.filter (fun x : Fin (M + 1) => (x : ℕ) ≠ 0) else Finset.univ).card) =
      ∏ j : Fin n,
        if j = ⟨0, hn⟩ then (Finset.univ.filter (fun x : Fin (M + 1) => (x : ℕ) ≠ 0)).card
        else (Finset.univ : Finset (Fin (M + 1))).card := by
    apply Finset.prod_congr rfl; intro j _; split_ifs <;> rfl
  rw [hrewrite, Finset.prod_ite, Finset.prod_const, Finset.prod_const]
  have hcard_eq : (Finset.univ.filter (fun x : Fin n => x = ⟨0, hn⟩)).card = 1 := by
    have : Finset.univ.filter (fun x : Fin n => x = ⟨0, hn⟩) = {⟨0, hn⟩} := by ext x; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
    rw [this]; simp
  rw [hcard_eq, pow_one, Finset.card_univ, Fintype.card_fin]
  have hcard0 : (Finset.univ.filter (fun x : Fin (M + 1) => (x : ℕ) ≠ 0)).card = M := by
    have : (Finset.univ.filter (fun x : Fin (M + 1) => (x : ℕ) ≠ 0)) =
        Finset.univ.erase (0 : Fin (M + 1)) := by
      ext x; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase, and_true, ne_eq, Fin.ext_iff, Fin.val_zero]
    rw [this, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin]
    omega
  have hcard1 : (Finset.univ.filter (fun x : Fin n => x ≠ ⟨0, hn⟩)).card = n - 1 := by
    have : (Finset.univ.filter (fun x : Fin n => x ≠ ⟨0, hn⟩)) =
        Finset.univ.erase ⟨0, hn⟩ := by
      ext x; simp
    rw [this, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin]
  rw [hcard0, hcard1]

noncomputable def prob (M n : ℕ) (P : (Fin n → Fin (M + 1)) → Prop) : ℝ :=
  (((sampleSpace M n).filter P).card : ℝ) / ((M * (M + 1) ^ (n - 1) : ℕ) : ℝ)

lemma prob_nonneg (M n : ℕ) (P : (Fin n → Fin (M + 1)) → Prop) : 0 ≤ prob M n P := by
  unfold prob; positivity

lemma prob_le_one {M n : ℕ} (hM : 1 ≤ M) (hn : 1 ≤ n) (P : (Fin n → Fin (M + 1)) → Prop) :
    prob M n P ≤ 1 := by
  unfold prob
  have hpos : (0 : ℝ) < (M * (M + 1) ^ (n - 1) : ℕ) := by positivity
  rw [div_le_one hpos]
  rw [← card_sampleSpace hn]
  exact_mod_cast Finset.card_filter_le _ _

lemma prob_mono (M n : ℕ) {P Q : (Fin n → Fin (M + 1)) → Prop}
    (h : ∀ a ∈ sampleSpace M n, P a → Q a) : prob M n P ≤ prob M n Q := by
  unfold prob
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
  exact_mod_cast Finset.card_le_card (fun a ha =>
    Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp ha).1, h a (Finset.mem_filter.mp ha).1 (Finset.mem_filter.mp ha).2⟩)

lemma prob_union_le (M n : ℕ) (P Q : (Fin n → Fin (M + 1)) → Prop) :
    prob M n (fun a => P a ∨ Q a) ≤ prob M n P + prob M n Q := by
  unfold prob
  rw [← add_div]
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
  rw [← Nat.cast_add]
  apply (Nat.cast_le (α := ℝ)).mpr
  refine (Finset.card_le_card ?_).trans (Finset.card_union_le _ _)
  intro a ha
  simp only [Finset.mem_filter, Finset.mem_union] at ha ⊢
  rcases ha.2 with hp | hq
  · left; exact ⟨ha.1, hp⟩
  · right; exact ⟨ha.1, hq⟩

lemma prob_bUnion_le {ι : Type*} (M n : ℕ) (s : Finset ι)
    (P : ι → (Fin n → Fin (M + 1)) → Prop) :
    prob M n (fun a => ∃ i ∈ s, P i a) ≤ ∑ i ∈ s, prob M n (P i) := by
  unfold prob
  rw [← Finset.sum_div]
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
  rw [← Nat.cast_sum]
  apply (Nat.cast_le (α := ℝ)).mpr
  refine (Finset.card_le_card ?_).trans Finset.card_biUnion_le
  intro a ha
  simp only [Finset.mem_filter, Finset.mem_biUnion] at ha ⊢
  rcases ha.2 with ⟨i, hi, hP⟩
  exact ⟨i, hi, ha.1, hP⟩

noncomputable def A_mod (p : ℕ) {M n : ℕ} (a : Fin n → Fin (M + 1)) : (ZMod p)[X] :=
  (Green93.monicPoly fun j => (a j : ℕ)).map (Int.castRingHom (ZMod p))

lemma monicPoly_monic {M n : ℕ} (a : Fin n → Fin (M + 1)) :
    (Green93.monicPoly fun j => (a j : ℕ)).Monic := by
  unfold Green93.monicPoly
  have hdeg : (∑ j : Fin n, C ((a j : ℕ) : ℤ) * X ^ (j : ℕ)).degree < (X ^ n : ℤ[X]).degree := by
    rw [Polynomial.degree_X_pow]
    apply lt_of_le_of_lt (Polynomial.degree_sum_le _ _)
    exact (Finset.sup_lt_iff (WithBot.bot_lt_coe n)).mpr fun j _ =>
      calc (C ((a j : ℕ) : ℤ) * X ^ (j : ℕ)).degree
          ≤ (C ((a j : ℕ) : ℤ)).degree + (X ^ (j : ℕ)).degree := Polynomial.degree_mul_le _ _
        _ ≤ 0 + (j : ℕ) := by
            gcongr
            · exact Polynomial.degree_C_le
            · rw [Polynomial.degree_X_pow]
        _ = (j : ℕ) := zero_add _
        _ < n := WithBot.coe_lt_coe.mpr j.isLt
  exact (monic_X_pow n).add_of_left hdeg

lemma A_mod_monic (p : ℕ) [Fact p.Prime] {M n : ℕ} (a : Fin n → Fin (M + 1)) :
    (A_mod p a).Monic :=
  (monicPoly_monic a).map (Int.castRingHom (ZMod p))

lemma A_mod_coeff_lt (p : ℕ) {M n : ℕ} (a : Fin n → Fin (M + 1)) {k : ℕ} (hk : k < n) :
    (A_mod p a).coeff k = ((a ⟨k, hk⟩ : ℕ) : ZMod p) := by
  unfold A_mod Green93.monicPoly
  rw [Polynomial.coeff_map, coeff_add, coeff_X_pow, if_neg (ne_of_lt hk), zero_add, finsetSum_coeff]
  simp only [coeff_C_mul, coeff_X_pow]
  rw [Finset.sum_eq_single ⟨k, hk⟩]
  · simp
  · intro b _ hb
    have : k ≠ (b : ℕ) := fun h => hb (Fin.ext h.symm)
    simp [this]
  · intro h; exact absurd (Finset.mem_univ _) h

lemma A_mod_natDegree (p : ℕ) [Fact p.Prime] {M n : ℕ} (a : Fin n → Fin (M + 1)) :
    (A_mod p a).natDegree = n := by
  rw [A_mod, (monicPoly_monic a).natDegree_map]
  unfold Green93.monicPoly
  have hdeg : (∑ j : Fin n, C ((a j : ℕ) : ℤ) * X ^ (j : ℕ)).degree < (X ^ n : ℤ[X]).degree := by
    rw [Polynomial.degree_X_pow]
    apply lt_of_le_of_lt (Polynomial.degree_sum_le _ _)
    exact (Finset.sup_lt_iff (WithBot.bot_lt_coe n)).mpr fun j _ =>
      calc (C ((a j : ℕ) : ℤ) * X ^ (j : ℕ)).degree
          ≤ (C ((a j : ℕ) : ℤ)).degree + (X ^ (j : ℕ)).degree := Polynomial.degree_mul_le _ _
        _ ≤ 0 + (j : ℕ) := by
            gcongr
            · exact Polynomial.degree_C_le
            · rw [Polynomial.degree_X_pow]
        _ = (j : ℕ) := zero_add _
        _ < n := WithBot.coe_lt_coe.mpr j.isLt
  rw [Polynomial.natDegree_add_eq_left_of_degree_lt hdeg, Polynomial.natDegree_X_pow]

/-- `P(X^ν ∣ A_p) ≤ (2/3)^(ν - 1)` for `p ≥ 2`, `M ≥ 1`, `ν ≥ 1`. -/
lemma prob_X_pow_dvd_le {M n p ν : ℕ} [Fact p.Prime] (hM : 1 ≤ M) (hn : 1 ≤ n) (hν : 1 ≤ ν) :
    prob M n (fun a => (X : (ZMod p)[X]) ^ ν ∣ A_mod p a) ≤ (2 / 3 : ℝ) ^ (ν - 1) := by
  by_cases hνn : n < ν
  · have hemp : (sampleSpace M n).filter (fun a => (X : (ZMod p)[X]) ^ ν ∣ A_mod p a) = ∅ := by
      rw [Finset.filter_eq_empty_iff]
      intro a _ hdvd
      have hle := Polynomial.natDegree_le_of_dvd hdvd (A_mod_monic p a).ne_zero
      rw [Polynomial.natDegree_X_pow, A_mod_natDegree] at hle
      omega
    unfold prob
    rw [hemp, Finset.card_empty, Nat.cast_zero, zero_div]
    positivity
  · have hνn' : ν ≤ n := not_lt.mp hνn
    have hdiv_iff : ∀ a : Fin n → Fin (M + 1),
        ((X : (ZMod p)[X]) ^ ν ∣ A_mod p a) ↔ ∀ j : Fin n, (j : ℕ) < ν → p ∣ (a j : ℕ) := by
      intro a
      rw [Polynomial.X_pow_dvd_iff]
      constructor
      · intro h j hj
        have h0 := h (j : ℕ) hj
        rw [A_mod_coeff_lt p a j.isLt] at h0
        exact (ZMod.natCast_eq_zero_iff (a j : ℕ) p).mp h0
      · intro h k hk
        have hkn : k < n := lt_of_lt_of_le hk hνn'
        rw [A_mod_coeff_lt p a hkn]
        exact (ZMod.natCast_eq_zero_iff _ p).mpr (h ⟨k, hkn⟩ hk)
    have hfilt : (sampleSpace M n).filter (fun a => (X : (ZMod p)[X]) ^ ν ∣ A_mod p a) =
        Fintype.piFinset (fun j : Fin n =>
          if (j : ℕ) = 0 then Finset.univ.filter (fun x : Fin (M + 1) => (x : ℕ) ≠ 0 ∧ p ∣ (x : ℕ))
          else if (j : ℕ) < ν then Finset.univ.filter (fun x : Fin (M + 1) => p ∣ (x : ℕ))
          else Finset.univ) := by
      ext a
      simp only [Finset.mem_filter, sampleSpace, Finset.mem_univ, true_and,
        monicPoly_coeff_zero hn, hdiv_iff, Fintype.mem_piFinset]
      constructor
      · rintro ⟨ha0, hdiv⟩ j
        have ha0' : (a ⟨0, hn⟩ : ℕ) ≠ 0 := by exact_mod_cast ha0
        split_ifs with hj0 hjν
        · have hj' : j = ⟨0, hn⟩ := Fin.ext hj0
          subst hj'
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, ha0', hdiv ⟨0, hn⟩ (by omega)⟩
        · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hdiv j hjν⟩
        · exact Finset.mem_univ _
      · intro h
        refine ⟨?_, ?_⟩
        · have h0 := h ⟨0, hn⟩
          rw [if_pos rfl] at h0
          exact_mod_cast (Finset.mem_filter.mp h0).2.1
        · intro j hj
          have hj_mem := h j
          by_cases hj0 : (j : ℕ) = 0
          · rw [if_pos hj0] at hj_mem
            exact (Finset.mem_filter.mp hj_mem).2.2
          · rw [if_neg hj0, if_pos hj] at hj_mem
            exact (Finset.mem_filter.mp hj_mem).2
    have hcard_mult : (Finset.univ.filter (fun x : Fin (M + 1) => p ∣ (x : ℕ))).card ≤
        M / p + 1 := by
      have hmap : (Finset.univ.filter (fun x : Fin (M + 1) => p ∣ (x : ℕ))).card ≤
          ((Finset.range (M / p + 1)).image (fun k => k * p)).card := by
        have hsub : (Finset.univ.filter (fun x : Fin (M + 1) => p ∣ (x : ℕ))).image (fun x : Fin (M + 1) => (x : ℕ)) ⊆
            (Finset.range (M / p + 1)).image (fun k => k * p) := by
          intro y hy
          rcases Finset.mem_image.mp hy with ⟨x, hx, rfl⟩
          rcases (Finset.mem_filter.mp hx).2 with ⟨k, hk⟩
          refine Finset.mem_image.mpr ⟨k, Finset.mem_range.mpr ?_, by rw [mul_comm]; exact hk.symm⟩
          have hp0 : 0 < p := (Fact.out : p.Prime).pos
          have hxle : (x : ℕ) ≤ M := Nat.lt_succ_iff.mp x.isLt
          have hkp : k * p ≤ M := by rw [mul_comm]; linarith
          exact Nat.lt_succ_iff.mpr ((Nat.le_div_iff_mul_le hp0).mpr hkp)
        calc (Finset.univ.filter (fun x : Fin (M + 1) => p ∣ (x : ℕ))).card
            = ((Finset.univ.filter (fun x : Fin (M + 1) => p ∣ (x : ℕ))).image (fun x : Fin (M + 1) => (x : ℕ))).card :=
              (Finset.card_image_of_injective _ Fin.val_injective).symm
          _ ≤ ((Finset.range (M / p + 1)).image (fun k => k * p)).card := Finset.card_le_card hsub
      exact hmap.trans (Finset.card_image_le.trans (by simp))
    have hratio : ((M / p + 1 : ℕ) : ℝ) / ((M + 1 : ℕ) : ℝ) ≤ 2 / 3 := by
      have hp2 : 2 ≤ p := (Fact.out : p.Prime).two_le
      have hdiv2 : M / p ≤ M / 2 := Nat.div_le_div_left hp2 (by norm_num)
      have h3 : (M / p + 1) * 3 ≤ 2 * (M + 1) := by omega
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]
      exact_mod_cast h3
    have hcard0_le : (Finset.univ.filter (fun x : Fin (M + 1) => (x : ℕ) ≠ 0 ∧ p ∣ (x : ℕ))).card ≤ M := by
      have hsub : Finset.univ.filter (fun x : Fin (M + 1) => (x : ℕ) ≠ 0 ∧ p ∣ (x : ℕ)) ⊆
          Finset.univ.erase (0 : Fin (M + 1)) := by
        intro x hx
        simp only [Finset.mem_filter, Finset.mem_erase, Finset.mem_univ, and_true] at hx ⊢
        intro h0; exact hx.2.1 (by simp [h0])
      calc _ ≤ (Finset.univ.erase (0 : Fin (M + 1))).card := Finset.card_le_card hsub
        _ = M := by rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin]; omega
    unfold prob
    rw [hfilt, Fintype.card_piFinset]
    have hden : ((M * (M + 1) ^ (n - 1) : ℕ) : ℝ) =
        ∏ j : Fin n, if (j : ℕ) = 0 then (M : ℝ) else ((M + 1 : ℕ) : ℝ) := by
      rw [Finset.prod_ite]
      have hc0 : (Finset.univ.filter (fun j : Fin n => (j : ℕ) = 0)).card = 1 := by
        have : Finset.univ.filter (fun j : Fin n => (j : ℕ) = 0) = {⟨0, hn⟩} := by
          ext j; simp [Fin.ext_iff]
        rw [this]; simp
      have hc1 : (Finset.univ.filter (fun j : Fin n => ¬(j : ℕ) = 0)).card = n - 1 := by
        have : Finset.univ.filter (fun j : Fin n => ¬(j : ℕ) = 0) = Finset.univ.erase ⟨0, hn⟩ := by
          ext j; simp [Fin.ext_iff]
        rw [this, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin]
      simp [Finset.prod_const, hc0, hc1]
    rw [Nat.cast_prod, hden, ← Finset.prod_div_distrib]
    have hbound : ∏ j : Fin n,
        (((if (j : ℕ) = 0 then Finset.univ.filter (fun x : Fin (M + 1) => (x : ℕ) ≠ 0 ∧ p ∣ (x : ℕ))
          else if (j : ℕ) < ν then Finset.univ.filter (fun x : Fin (M + 1) => p ∣ (x : ℕ))
          else Finset.univ).card : ℝ) /
          (if (j : ℕ) = 0 then (M : ℝ) else ((M + 1 : ℕ) : ℝ))) ≤
        ∏ j : Fin n, if (j : ℕ) = 0 then (1 : ℝ) else if (j : ℕ) < ν then (2 / 3 : ℝ) else 1 := by
      apply Finset.prod_le_prod
      · intro j _; positivity
      · intro j _
        split_ifs with hj0 hjν
        · rw [div_le_one (by positivity)]; exact_mod_cast hcard0_le
        · calc ((Finset.univ.filter (fun x : Fin (M + 1) => p ∣ (x : ℕ))).card : ℝ) / ((M + 1 : ℕ) : ℝ)
              ≤ ((M / p + 1 : ℕ) : ℝ) / ((M + 1 : ℕ) : ℝ) := by gcongr
            _ ≤ 2 / 3 := hratio
        · rw [Finset.card_univ, Fintype.card_fin, div_self (by positivity)]
    refine hbound.trans (le_of_eq ?_)
    have hcount : (Finset.univ.filter (fun j : Fin n => (j : ℕ) ≠ 0 ∧ (j : ℕ) < ν)).card = ν - 1 := by
      have himg : Finset.univ.filter (fun j : Fin n => (j : ℕ) ≠ 0 ∧ (j : ℕ) < ν) =
          (Finset.Ico 1 ν).attach.image (fun k => ⟨k.1, lt_of_lt_of_le (Finset.mem_Ico.mp k.2).2 hνn'⟩) := by
        ext j
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image, Finset.mem_attach]
        constructor
        · rintro ⟨h0, hlt⟩
          exact ⟨⟨j.1, Finset.mem_Ico.mpr ⟨Nat.one_le_iff_ne_zero.mpr h0, hlt⟩⟩, rfl⟩
        · rintro ⟨⟨k, hk⟩, hEq⟩
          have hjk : (j : ℕ) = k := congr_arg Fin.val hEq.symm
          rw [hjk]
          rcases Finset.mem_Ico.mp hk with ⟨h1, h2⟩
          exact ⟨by omega, h2⟩
      rw [himg, Finset.card_image_of_injective]
      · simp
      · intro a b hab
        exact Subtype.ext (congr_arg Fin.val hab)
    calc ∏ j : Fin n, (if (j : ℕ) = 0 then (1 : ℝ) else if (j : ℕ) < ν then (2 / 3 : ℝ) else 1)
        = ∏ j : Fin n, (if (j : ℕ) ≠ 0 ∧ (j : ℕ) < ν then (2 / 3 : ℝ) else 1) := by
          apply Finset.prod_congr rfl
          intro j _; split_ifs <;> simp_all
      _ = (2 / 3 : ℝ) ^ (ν - 1) := by
          rw [Finset.prod_ite, Finset.prod_const_one, mul_one, Finset.prod_const, hcount]

/- Section 1.6: Equidistribution Error `Δ_𝒫` and Projections -/

noncomputable def deltaP4Term (M n m : ℕ) (d : Fin 4 → Fin (m + 1))
    (c : (i : Fin 4) → Fin (d i : ℕ) → Fin (p4 i)) : ℝ :=
  let D : (i : Fin 4) → (ZMod (p4 i))[X] := fun i => polyOf (p4 i) (d i : ℕ) (c i)
  if ∀ i, (D i).coeff 0 ≠ 0 then
    ⨆ e : (i : Fin 4) → Fin (d i : ℕ) → Fin (p4 i),
      |(((Finset.univ : Finset (Fin n → Fin (M + 1))).filter fun a =>
          (Green93.monicPoly fun j => (a j : ℕ)).coeff 0 ≠ 0 ∧
          ∀ i, D i ∣ (Green93.monicPoly fun j => (a j : ℕ)).map (Int.castRingHom (ZMod (p4 i))) -
            ∑ j : Fin (d i : ℕ), C ((e i j : ℕ) : ZMod (p4 i)) * X ^ (j : ℕ)).card : ℝ) /
          ((M * (M + 1) ^ (n - 1) : ℕ) : ℝ) -
        1 / ∏ i, ((p4 i : ℝ) ^ (d i : ℕ))|
  else 0

noncomputable def deltaP4 (M n m : ℕ) : ℝ :=
  ∑ d : Fin 4 → Fin (m + 1), ∑ c : (i : Fin 4) → Fin (d i : ℕ) → Fin (p4 i), deltaP4Term M n m d c

lemma deltaP4Term_nonneg (M n m : ℕ) (d : Fin 4 → Fin (m + 1))
    (c : (i : Fin 4) → Fin (d i : ℕ) → Fin (p4 i)) : 0 ≤ deltaP4Term M n m d c := by
  unfold deltaP4Term
  dsimp only
  split_ifs
  · let f : ((i : Fin 4) → Fin (d i : ℕ) → Fin (p4 i)) → ℝ := fun e =>
      |(((Finset.univ : Finset (Fin n → Fin (M + 1))).filter fun a =>
          (Green93.monicPoly fun j => (a j : ℕ)).coeff 0 ≠ 0 ∧
          ∀ i, polyOf (p4 i) (d i : ℕ) (c i) ∣
            (Green93.monicPoly fun j => (a j : ℕ)).map (Int.castRingHom (ZMod (p4 i))) -
            ∑ j : Fin (d i : ℕ), C ((e i j : ℕ) : ZMod (p4 i)) * X ^ (j : ℕ)).card : ℝ) /
          ((M * (M + 1) ^ (n - 1) : ℕ) : ℝ) -
        1 / ∏ i, ((p4 i : ℝ) ^ (d i : ℕ))|
    let e0 : (i : Fin 4) → Fin (d i : ℕ) → Fin (p4 i) := fun i _ => ⟨0, (p4_prime i).out.pos⟩
    exact le_trans (abs_nonneg _) (le_ciSup (f := f) (Set.finite_range f).bddAbove e0)
  · exact le_rfl

/-- For any finite set `S` of 4-tuples of monic polynomials of degree `≤ m` with nonzero constant
term, the sum of `|P(∀ i, D i ∣ A_i) - 1/∏ ‖D i‖|` over `D ∈ S` is bounded by `deltaP4 M n m`. -/
lemma sum_abs_prob_sub_inv_norm_le_deltaP4 (M n m : ℕ)
    (S : Finset ((i : Fin 4) → (ZMod (p4 i))[X]))
    (hS : ∀ D ∈ S, ∀ i, (D i).Monic ∧ (D i).natDegree ≤ m ∧ (D i).coeff 0 ≠ 0) :
    ∑ D ∈ S, |prob M n (fun a => ∀ i, D i ∣ A_mod (p4 i) a) - 1 / ∏ i, normP (p4 i) (D i)| ≤
      deltaP4 M n m := by
  let toTuple : ((d : Fin 4 → Fin (m + 1)) × ((i : Fin 4) → Fin (d i : ℕ) → Fin (p4 i))) →
      ((i : Fin 4) → (ZMod (p4 i))[X]) :=
    fun ⟨d, c⟩ i => polyOf (p4 i) (d i : ℕ) (c i)
  have hinj : Function.Injective toTuple := by
    rintro ⟨d₁, c₁⟩ ⟨d₂, c₂⟩ h
    have hd : d₁ = d₂ := by
      funext i
      have hi := congr_fun h i
      have hdeg := congr_arg Polynomial.natDegree hi
      dsimp only [toTuple] at hdeg
      rw [polyOf_natDegree, polyOf_natDegree] at hdeg
      exact Fin.ext hdeg
    subst hd
    congr 1
    funext i
    exact polyOf_injective (congr_fun h i)
  have hsurj : ∀ D ∈ S, ∃ x, toTuple x = D := by
    intro D hD
    let d : Fin 4 → Fin (m + 1) := fun i => ⟨(D i).natDegree, Nat.lt_succ_iff.mpr (hS D hD i).2.1⟩
    have hc : ∀ i, ∃ ci : Fin (d i : ℕ) → Fin (p4 i), polyOf (p4 i) (d i : ℕ) ci = D i :=
      fun i => exists_polyOf (D i) (hS D hD i).1 rfl
    choose c hc using hc
    exact ⟨⟨d, c⟩, funext hc⟩
  let T : Finset ((d : Fin 4 → Fin (m + 1)) × ((i : Fin 4) → Fin (d i : ℕ) → Fin (p4 i))) :=
    Finset.univ.filter (fun x => toTuple x ∈ S)
  have hbij : ∑ D ∈ S, |prob M n (fun a => ∀ i, D i ∣ A_mod (p4 i) a) - 1 / ∏ i, normP (p4 i) (D i)| =
      ∑ x ∈ T, |prob M n (fun a => ∀ i, toTuple x i ∣ A_mod (p4 i) a) - 1 / ∏ i, normP (p4 i) (toTuple x i)| := by
    symm
    apply Finset.sum_bij (fun x _ => toTuple x)
    · intro x hx; exact (Finset.mem_filter.mp hx).2
    · intro x₁ _ x₂ _ h; exact hinj h
    · intro D hD
      rcases hsurj D hD with ⟨x, rfl⟩
      exact ⟨x, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hD⟩, rfl⟩
    · intro _ _; rfl
  rw [hbij]
  have hle_each : ∀ x ∈ T,
      |prob M n (fun a => ∀ i, toTuple x i ∣ A_mod (p4 i) a) - 1 / ∏ i, normP (p4 i) (toTuple x i)| ≤
        deltaP4Term M n m x.1 x.2 := by
    rintro ⟨d, c⟩ hx
    have hD := hS _ (Finset.mem_filter.mp hx).2
    unfold deltaP4Term
    dsimp only
    rw [if_pos (fun i => (hD i).2.2)]
    let e0 : (i : Fin 4) → Fin (d i : ℕ) → Fin (p4 i) := fun i _ => ⟨0, (p4_prime i).out.pos⟩
    have hprob_eq : prob M n (fun a => ∀ i, toTuple ⟨d, c⟩ i ∣ A_mod (p4 i) a) =
        (((Finset.univ : Finset (Fin n → Fin (M + 1))).filter fun a =>
            (Green93.monicPoly fun j => (a j : ℕ)).coeff 0 ≠ 0 ∧
            ∀ i, polyOf (p4 i) (d i : ℕ) (c i) ∣
              (Green93.monicPoly fun j => (a j : ℕ)).map (Int.castRingHom (ZMod (p4 i))) -
              ∑ j : Fin (d i : ℕ), C ((e0 i j : ℕ) : ZMod (p4 i)) * X ^ (j : ℕ)).card : ℝ) /
          ((M * (M + 1) ^ (n - 1) : ℕ) : ℝ) := by
      unfold prob sampleSpace A_mod
      congr 3
      ext a
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, toTuple, e0]
      simp
    have hnorm_eq : ∏ i, normP (p4 i) (toTuple ⟨d, c⟩ i) = ∏ i, ((p4 i : ℝ) ^ (d i : ℕ)) := by
      apply Finset.prod_congr rfl
      intro i _
      dsimp only [toTuple]
      rw [normP, polyOf_natDegree]
    rw [hprob_eq, hnorm_eq]
    let f : ((i : Fin 4) → Fin (d i : ℕ) → Fin (p4 i)) → ℝ := fun e =>
      |(((Finset.univ : Finset (Fin n → Fin (M + 1))).filter fun a =>
          (Green93.monicPoly fun j => (a j : ℕ)).coeff 0 ≠ 0 ∧
          ∀ i, polyOf (p4 i) (d i : ℕ) (c i) ∣
            (Green93.monicPoly fun j => (a j : ℕ)).map (Int.castRingHom (ZMod (p4 i))) -
            ∑ j : Fin (d i : ℕ), C ((e i j : ℕ) : ZMod (p4 i)) * X ^ (j : ℕ)).card : ℝ) /
          ((M * (M + 1) ^ (n - 1) : ℕ) : ℝ) -
        1 / ∏ i, ((p4 i : ℝ) ^ (d i : ℕ))|
    exact le_ciSup (f := f) (Set.finite_range f).bddAbove e0
  calc ∑ x ∈ T, |prob M n (fun a => ∀ i, toTuple x i ∣ A_mod (p4 i) a) - 1 / ∏ i, normP (p4 i) (toTuple x i)|
      ≤ ∑ x ∈ T, deltaP4Term M n m x.1 x.2 := Finset.sum_le_sum hle_each
    _ ≤ ∑ x : (d : Fin 4 → Fin (m + 1)) × ((i : Fin 4) → Fin (d i : ℕ) → Fin (p4 i)),
          deltaP4Term M n m x.1 x.2 :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun x _ _ => deltaP4Term_nonneg M n m x.1 x.2)
    _ = deltaP4 M n m := by
        rw [Fintype.sum_sigma, deltaP4]

/-- Single-prime projection of `Δ_𝒫`: summing over monic `D ∈ (ZMod (p4 i))[X]` of degree `≤ m`
with `coeff 0 ≠ 0`. -/
lemma sum_abs_prob_sub_inv_norm_single_le_deltaP4 (M n m : ℕ) (i₀ : Fin 4)
    (S : Finset (ZMod (p4 i₀))[X])
    (hS : ∀ D ∈ S, D.Monic ∧ D.natDegree ≤ m ∧ D.coeff 0 ≠ 0) :
    ∑ D ∈ S, |prob M n (fun a => D ∣ A_mod (p4 i₀) a) - 1 / normP (p4 i₀) D| ≤ deltaP4 M n m := by
  let embed : (ZMod (p4 i₀))[X] → ((i : Fin 4) → (ZMod (p4 i))[X]) :=
    fun D i => if h : i = i₀ then h ▸ D else 1
  have hinj : Function.Injective embed := by
    intro D₁ D₂ h
    have hi := congr_fun h i₀
    simpa [embed] using hi
  have hS' : ∀ E ∈ S.image embed, ∀ i, (E i).Monic ∧ (E i).natDegree ≤ m ∧ (E i).coeff 0 ≠ 0 := by
    intro E hE i
    rcases Finset.mem_image.mp hE with ⟨D, hD, rfl⟩
    dsimp only [embed]
    split_ifs with h
    · subst h; exact hS D hD
    · exact ⟨monic_one, by simp, by simp⟩
  have hbound := sum_abs_prob_sub_inv_norm_le_deltaP4 M n m (S.image embed) hS'
  rw [Finset.sum_image (fun x _ y _ h => hinj h)] at hbound
  refine le_trans (le_of_eq ?_) hbound
  apply Finset.sum_congr rfl
  intro D _
  have h1 : prob M n (fun a => D ∣ A_mod (p4 i₀) a) =
      prob M n (fun a => ∀ i, embed D i ∣ A_mod (p4 i) a) := by
    unfold prob
    congr 3
    ext a
    simp only [Finset.mem_filter]
    constructor
    · rintro ⟨ha, hd⟩
      refine ⟨ha, fun i => ?_⟩
      dsimp only [embed]
      split_ifs with h
      · subst h; exact hd
      · exact one_dvd _
    · rintro ⟨ha, hall⟩
      refine ⟨ha, ?_⟩
      have := hall i₀
      simpa [embed] using this
  have h2 : normP (p4 i₀) D = ∏ i, normP (p4 i) (embed D i) := by
    symm
    rw [Finset.prod_eq_single i₀]
    · simp [embed]
    · intro i _ hne
      simp [embed, hne, normP_one]
    · intro h; exact absurd (Finset.mem_univ _) h
  rw [h1, h2]

lemma deltaP4_mono (M n : ℕ) {m₁ m₂ : ℕ} (hm : m₁ ≤ m₂) :
    deltaP4 M n m₁ ≤ deltaP4 M n m₂ := by
  unfold deltaP4
  let emb : (Fin 4 → Fin (m₁ + 1)) → (Fin 4 → Fin (m₂ + 1)) :=
    fun d i => ⟨(d i : ℕ), lt_of_lt_of_le (d i).isLt (Nat.add_le_add_right hm 1)⟩
  have hinj : Function.Injective emb := by
    intro d₁ d₂ h
    funext i
    have hi : (emb d₁ i : ℕ) = (emb d₂ i : ℕ) := congr_arg Fin.val (congr_fun h i)
    exact Fin.ext hi
  have hterm_eq : ∀ d : Fin 4 → Fin (m₁ + 1),
      ∑ c : (i : Fin 4) → Fin (d i : ℕ) → Fin (p4 i), deltaP4Term M n m₁ d c =
      ∑ c : (i : Fin 4) → Fin (emb d i : ℕ) → Fin (p4 i), deltaP4Term M n m₂ (emb d) c := by
    intro d; rfl
  have h1 : ∑ d : Fin 4 → Fin (m₁ + 1),
      ∑ c : (i : Fin 4) → Fin (d i : ℕ) → Fin (p4 i), deltaP4Term M n m₁ d c =
      ∑ d ∈ Finset.univ.image emb,
        ∑ c : (i : Fin 4) → Fin (d i : ℕ) → Fin (p4 i), deltaP4Term M n m₂ d c := by
    rw [Finset.sum_image (fun x _ y _ h => hinj h)]
    exact Finset.sum_congr rfl (fun d _ => hterm_eq d)
  rw [h1]
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
    (fun d _ _ => Finset.sum_nonneg (fun c _ => deltaP4Term_nonneg M n m₂ d c))



/-
# Section 2: Finite Bonferroni Inequality, Brun's Pure Sieve (Lemma 8.2), and Lemma 8.3
-/



/- Section 2.1: Combinatorial Bonferroni & Abstract Brun's Pure Sieve -/

lemma alt_sum_choose {m : ℕ} (hm : 1 ≤ m) (k : ℕ) :
    ∑ j ∈ Finset.range (k + 1), (-1 : ℝ) ^ j * (m.choose j : ℝ) =
      (-1 : ℝ) ^ k * ((m - 1).choose k : ℝ) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ, ih]
    have hpascal : (m.choose (k + 1) : ℝ) = ((m - 1).choose k : ℝ) + ((m - 1).choose (k + 1) : ℝ) := by
      have hm' : m = (m - 1) + 1 := (Nat.sub_add_cancel hm).symm
      conv_lhs => rw [hm']
      exact_mod_cast Nat.choose_succ_succ (m - 1) k
    rw [hpascal]
    ring

lemma sum_powerset_filter_le {α : Type*} (T : Finset α) (k : ℕ) :
    ∑ S ∈ T.powerset.filter (fun S => S.card ≤ k), (-1 : ℝ) ^ S.card =
      ∑ j ∈ Finset.range (k + 1), (-1 : ℝ) ^ j * (T.card.choose j : ℝ) := by
  have hpart : T.powerset.filter (fun S => S.card ≤ k) =
      (Finset.range (k + 1)).biUnion (fun j => T.powersetCard j) := by
    ext S
    simp only [Finset.mem_filter, Finset.mem_powerset, Finset.mem_biUnion, Finset.mem_range,
      Finset.mem_powersetCard]
    constructor
    · rintro ⟨hsub, hle⟩; exact ⟨S.card, Nat.lt_succ_iff.mpr hle, hsub, rfl⟩
    · rintro ⟨j, hj, hsub, rfl⟩; exact ⟨hsub, Nat.lt_succ_iff.mp hj⟩
  rw [hpart, Finset.sum_biUnion]
  · apply Finset.sum_congr rfl
    intro j _
    calc ∑ S ∈ T.powersetCard j, (-1 : ℝ) ^ S.card
        = ∑ _S ∈ T.powersetCard j, (-1 : ℝ) ^ j :=
          Finset.sum_congr rfl (fun S hS => by rw [(Finset.mem_powersetCard.mp hS).2])
      _ = ((T.powersetCard j).card : ℝ) * (-1 : ℝ) ^ j := by simp
      _ = (-1 : ℝ) ^ j * (T.card.choose j : ℝ) := by rw [Finset.card_powersetCard, mul_comm]
  · intro j₁ _ j₂ _ hne
    change Disjoint (T.powersetCard j₁) (T.powersetCard j₂)
    rw [Finset.disjoint_left]
    intro S h1 h2
    exact hne ((Finset.mem_powersetCard.mp h1).2.symm.trans (Finset.mem_powersetCard.mp h2).2)

lemma bonferroni_upper {α : Type*} [DecidableEq α] (T : Finset α) (v : ℕ) :
    (if T = ∅ then (1 : ℝ) else 0) ≤
      ∑ S ∈ T.powerset.filter (fun S => S.card ≤ 2 * v), (-1 : ℝ) ^ S.card := by
  by_cases hT : T = ∅
  · subst hT; simp [Finset.filter_singleton]
  · rw [if_neg hT, sum_powerset_filter_le, alt_sum_choose (Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr hT))]
    have h1 : (-1 : ℝ) ^ (2 * v) = 1 := by rw [pow_mul]; norm_num
    rw [h1, one_mul]
    exact Nat.cast_nonneg _

lemma bonferroni_lower {α : Type*} [DecidableEq α] (T : Finset α) (v : ℕ) :
    ∑ S ∈ T.powerset.filter (fun S => S.card ≤ 2 * v + 1), (-1 : ℝ) ^ S.card ≤
      (if T = ∅ then (1 : ℝ) else 0) := by
  by_cases hT : T = ∅
  · subst hT; simp [Finset.filter_singleton]
  · rw [if_neg hT, sum_powerset_filter_le, alt_sum_choose (Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr hT))]
    have h1 : (-1 : ℝ) ^ (2 * v + 1) = -1 := by rw [pow_succ, pow_mul]; norm_num
    rw [h1, neg_one_mul]
    linarith [Nat.cast_nonneg (α := ℝ) ((T.card - 1).choose (2 * v + 1))]

lemma sum_powersetCard_prod_le {α : Type*} (I : Finset α) (x : α → ℝ) (hx : ∀ i ∈ I, 0 ≤ x i) (k : ℕ) :
    ∑ S ∈ I.powersetCard k, ∏ i ∈ S, x i ≤ (∑ i ∈ I, x i) ^ k / (k.factorial : ℝ) := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hstep : ((k + 1 : ℕ) : ℝ) * ∑ S ∈ I.powersetCard (k + 1), ∏ i ∈ S, x i ≤
        (∑ S ∈ I.powersetCard k, ∏ i ∈ S, x i) * (∑ i ∈ I, x i) := by
      have hlhs : ((k + 1 : ℕ) : ℝ) * ∑ S ∈ I.powersetCard (k + 1), ∏ i ∈ S, x i =
          ∑ S ∈ I.powersetCard (k + 1), ∑ a ∈ S, ∏ i ∈ S, x i := by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro S hS
        rw [Finset.sum_const, nsmul_eq_mul, (Finset.mem_powersetCard.mp hS).2]
      rw [hlhs]
      have hrewrite : ∑ S ∈ I.powersetCard (k + 1), ∑ a ∈ S, ∏ i ∈ S, x i =
          ∑ S ∈ I.powersetCard (k + 1), ∑ a ∈ S, (∏ i ∈ S.erase a, x i) * x a := by
        apply Finset.sum_congr rfl; intro S _
        apply Finset.sum_congr rfl; intro a ha
        rw [Finset.prod_erase_mul S x ha]
      rw [hrewrite, Finset.sum_mul]
      have hrhs : ∑ S' ∈ I.powersetCard k, (∏ i ∈ S', x i) * ∑ a ∈ I, x a =
          ∑ S' ∈ I.powersetCard k, ∑ a ∈ I, (∏ i ∈ S', x i) * x a := by
        apply Finset.sum_congr rfl; intro S' _; rw [Finset.mul_sum]
      rw [hrhs]
      have hlhs_sig : ∑ S ∈ I.powersetCard (k + 1), ∑ a ∈ S, (∏ i ∈ S.erase a, x i) * x a =
          ∑ p ∈ (I.powersetCard (k + 1)).sigma (fun S => S), (∏ i ∈ p.1.erase p.2, x i) * x p.2 :=
        Finset.sum_sigma' (I.powersetCard (k + 1)) (fun S => S) (fun S a => (∏ i ∈ S.erase a, x i) * x a)
      have hrhs_sig : ∑ S' ∈ I.powersetCard k, ∑ a ∈ I, (∏ i ∈ S', x i) * x a =
          ∑ q ∈ (I.powersetCard k).sigma (fun _ => I), (∏ i ∈ q.1, x i) * x q.2 :=
        Finset.sum_sigma' (I.powersetCard k) (fun _ => I) (fun S' a => (∏ i ∈ S', x i) * x a)
      rw [hlhs_sig, hrhs_sig]
      let f : ((S : Finset α) × α) → ((S' : Finset α) × α) := fun p => ⟨p.1.erase p.2, p.2⟩
      have hinj : ∀ p₁ ∈ (I.powersetCard (k + 1)).sigma (fun S => S),
          ∀ p₂ ∈ (I.powersetCard (k + 1)).sigma (fun S => S), f p₁ = f p₂ → p₁ = p₂ := by
        rintro ⟨S₁, a₁⟩ h1 ⟨S₂, a₂⟩ h2 hEq
        simp only [Finset.mem_sigma] at h1 h2
        have ha : a₁ = a₂ := congr_arg Sigma.snd hEq
        subst ha
        have hS : S₁.erase a₁ = S₂.erase a₁ := congr_arg Sigma.fst hEq
        have hS' : S₁ = S₂ := by
          rw [← Finset.insert_erase h1.2, ← Finset.insert_erase h2.2, hS]
        subst hS'; rfl
      have hmaps : ∀ p ∈ (I.powersetCard (k + 1)).sigma (fun S => S),
          f p ∈ (I.powersetCard k).sigma (fun _ => I) := by
        rintro ⟨S, a⟩ hp
        simp only [Finset.mem_sigma, Finset.mem_powersetCard] at hp ⊢
        refine ⟨⟨Finset.Subset.trans (Finset.erase_subset a S) hp.1.1, ?_⟩, hp.1.1 hp.2⟩
        rw [Finset.card_erase_of_mem hp.2, hp.1.2]; omega
      calc ∑ p ∈ (I.powersetCard (k + 1)).sigma (fun S => S), (∏ i ∈ p.1.erase p.2, x i) * x p.2
          = ∑ q ∈ ((I.powersetCard (k + 1)).sigma (fun S => S)).image f,
              (∏ i ∈ q.1, x i) * x q.2 := by
            rw [Finset.sum_image hinj]
        _ ≤ ∑ q ∈ (I.powersetCard k).sigma (fun _ => I), (∏ i ∈ q.1, x i) * x q.2 := by
            apply Finset.sum_le_sum_of_subset_of_nonneg
            · intro q hq
              rcases Finset.mem_image.mp hq with ⟨p, hp, rfl⟩
              exact hmaps p hp
            · rintro ⟨S', a⟩ hq _
              simp only [Finset.mem_sigma, Finset.mem_powersetCard] at hq
              exact mul_nonneg (Finset.prod_nonneg (fun i hi => hx i (hq.1.1 hi))) (hx a hq.2)
    have hfac : ((k + 1).factorial : ℝ) = ((k + 1 : ℕ) : ℝ) * (k.factorial : ℝ) := by
      rw [Nat.factorial_succ]; push_cast; ring
    have hk1_pos : (0 : ℝ) < (k + 1 : ℕ) := by positivity
    rw [hfac, le_div_iff₀ (by positivity)]
    calc (∑ S ∈ I.powersetCard (k + 1), ∏ i ∈ S, x i) * (((k + 1 : ℕ) : ℝ) * (k.factorial : ℝ))
        = (((k + 1 : ℕ) : ℝ) * ∑ S ∈ I.powersetCard (k + 1), ∏ i ∈ S, x i) * (k.factorial : ℝ) := by ring
      _ ≤ ((∑ S ∈ I.powersetCard k, ∏ i ∈ S, x i) * (∑ i ∈ I, x i)) * (k.factorial : ℝ) :=
          mul_le_mul_of_nonneg_right hstep (by positivity)
      _ ≤ (((∑ i ∈ I, x i) ^ k / (k.factorial : ℝ)) * (∑ i ∈ I, x i)) * (k.factorial : ℝ) := by
          have hsum_nn : 0 ≤ ∑ i ∈ I, x i := Finset.sum_nonneg hx
          have := mul_le_mul_of_nonneg_right ih hsum_nn
          exact mul_le_mul_of_nonneg_right this (by positivity)
      _ = (∑ i ∈ I, x i) ^ (k + 1) := by
          have hkf : (k.factorial : ℝ) ≠ 0 := by positivity
          rw [pow_succ]; field_simp

lemma pow_div_factorial_le_exp_div (k : ℕ) :
    ((k : ℝ) / Real.exp 1) ^ k ≤ (k.factorial : ℝ) := by
  have hexp : (k : ℝ) ^ k / (k.factorial : ℝ) ≤ Real.exp (k : ℝ) := by
    have hsum := Real.sum_le_exp_of_nonneg (Nat.cast_nonneg k) (k + 1)
    have hterm : (k : ℝ) ^ k / (k.factorial : ℝ) ≤
        ∑ i ∈ Finset.range (k + 1), (k : ℝ) ^ i / (i.factorial : ℝ) :=
      Finset.single_le_sum (f := fun i => (k : ℝ) ^ i / (i.factorial : ℝ))
        (fun i _ => by positivity) (Finset.mem_range.mpr (Nat.lt_succ_self k))
    exact hterm.trans hsum
  rw [div_pow, div_le_iff₀ (by positivity)]
  rw [div_le_iff₀ (by positivity)] at hexp
  have he : Real.exp 1 ^ k = Real.exp (k : ℝ) := by
    rw [← Real.exp_nat_mul, mul_one]
  rw [he, mul_comm]
  exact hexp

lemma rpow_exp_div_four_le_one_sub {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1 / 2) :
    (Real.exp 1 / 4) ^ (4 * x) ≤ 1 - x := by
  have he_lt : Real.exp 1 < 2.72 := lt_trans Real.exp_one_lt_d9 (by norm_num)
  have hbase_pos : 0 < Real.exp 1 / 4 := by positivity
  have hsq : (Real.exp 1 / 4) ^ 2 ≤ 1 / 2 := by nlinarith [Real.exp_pos 1]
  have hrew : (Real.exp 1 / 4) ^ (4 * x) = ((Real.exp 1 / 4) ^ 2) ^ (2 * x) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hbase_pos.le]; congr 1; push_cast; ring
  rw [hrew]
  have h1 : ((Real.exp 1 / 4) ^ 2) ^ (2 * x) ≤ (1 / 2 : ℝ) ^ (2 * x) :=
    Real.rpow_le_rpow (by positivity) hsq (by linarith)
  have h2 : (1 / 2 : ℝ) ^ (2 * x) ≤ 1 - x := by
    have hconv_exp := convexOn_exp.2 (Set.mem_univ (0 : ℝ)) (Set.mem_univ (Real.log (1 / 2)))
      (show 0 ≤ 1 - 2 * x by linarith) (show 0 ≤ 2 * x by linarith) (by ring)
    simp only [smul_eq_mul, mul_zero, zero_add, Real.exp_zero, mul_one,
      Real.exp_log (by norm_num : (0 : ℝ) < 1 / 2)] at hconv_exp
    have hr : (1 / 2 : ℝ) ^ (2 * x) = Real.exp (2 * x * Real.log (1 / 2)) := by
      rw [Real.rpow_def_of_pos (by norm_num), mul_comm]
    rw [hr]
    linarith
  exact h1.trans h2

/-- Abstract Brun's pure sieve main-term bounds:
if `0 ≤ x i ≤ 1/2` and `4 * ∑ i ∈ I, x i ≤ 2*v + 1`, then
`0 ≤ ∑_{|S| ≤ 2v} (-1)^|S| ∏_{i ∈ S} x_i ≤ 2 ∏_{i ∈ I} (1 - x_i)`. -/
lemma brun_main_term_bounds {α : Type*} (I : Finset α) (x : α → ℝ)
    (hx0 : ∀ i ∈ I, 0 ≤ x i) (hx1 : ∀ i ∈ I, x i ≤ 1 / 2)
    (v : ℕ) (hv : 4 * ∑ i ∈ I, x i ≤ (2 * v + 1 : ℝ)) :
    0 ≤ ∑ S ∈ I.powerset.filter (fun S => S.card ≤ 2 * v), (-1 : ℝ) ^ S.card * ∏ i ∈ S, x i ∧
    ∑ S ∈ I.powerset.filter (fun S => S.card ≤ 2 * v), (-1 : ℝ) ^ S.card * ∏ i ∈ S, x i ≤
      2 * ∏ i ∈ I, (1 - x i) := by
  let w : Finset α → ℝ := fun T => (∏ i ∈ T, x i) * (∏ i ∈ I \ T, (1 - x i))
  have hw_nn : ∀ T ∈ I.powerset, 0 ≤ w T := by
    intro T hT
    apply mul_nonneg
    · exact Finset.prod_nonneg (fun i hi => hx0 i (Finset.mem_powerset.mp hT hi))
    · exact Finset.prod_nonneg (fun i hi => by linarith [hx1 i (Finset.mem_sdiff.mp hi).1])
  -- Key expectation identity: for any S ⊆ I, ∑_{T ⊆ I, S ⊆ T} w(T) = ∏_{i ∈ S} x_i
  have hexp_subset : ∀ S ∈ I.powerset,
      ∑ T ∈ I.powerset.filter (fun T => S ⊆ T), w T = ∏ i ∈ S, x i := by
    intro S hS
    have hSI : S ⊆ I := Finset.mem_powerset.mp hS
    have hbij : ∑ T ∈ I.powerset.filter (fun T => S ⊆ T), w T =
        ∑ U ∈ (I \ S).powerset, (∏ i ∈ S, x i) * ((∏ i ∈ U, x i) * (∏ i ∈ (I \ S) \ U, (1 - x i))) := by
      symm
      apply Finset.sum_bij (fun U _ => S ∪ U)
      · intro U hU
        rw [Finset.mem_filter, Finset.mem_powerset]
        exact ⟨Finset.union_subset hSI ((Finset.mem_powerset.mp hU).trans Finset.sdiff_subset),
          Finset.subset_union_left⟩
      · intro U₁ hU₁ U₂ hU₂ hEq
        have hd1 : Disjoint S U₁ := Finset.disjoint_sdiff.mono_right (Finset.mem_powerset.mp hU₁)
        have hd2 : Disjoint S U₂ := Finset.disjoint_sdiff.mono_right (Finset.mem_powerset.mp hU₂)
        ext a
        have hmem := Finset.ext_iff.mp hEq a
        simp only [Finset.mem_union] at hmem
        constructor
        · intro ha
          have haS : a ∉ S := fun h => Finset.disjoint_left.mp hd1 h ha
          exact (hmem.mp (Or.inr ha)).resolve_left haS
        · intro ha
          have haS : a ∉ S := fun h => Finset.disjoint_left.mp hd2 h ha
          exact (hmem.mpr (Or.inr ha)).resolve_left haS
      · intro T hT
        rw [Finset.mem_filter, Finset.mem_powerset] at hT
        refine ⟨T \ S, Finset.mem_powerset.mpr (Finset.sdiff_subset_sdiff hT.1 le_rfl), ?_⟩
        exact Finset.union_sdiff_of_subset hT.2
      · intro U hU
        have hUI : U ⊆ I \ S := Finset.mem_powerset.mp hU
        have hdisj : Disjoint S U := Finset.disjoint_sdiff.mono_right hUI
        have hsdiff : I \ (S ∪ U) = (I \ S) \ U := by
          ext a; simp only [Finset.mem_sdiff, Finset.mem_union]; tauto
        dsimp only [w]
        rw [Finset.prod_union hdisj, hsdiff, mul_assoc]
    rw [hbij, ← Finset.mul_sum]
    have hprod_one : ∑ U ∈ (I \ S).powerset, (∏ i ∈ U, x i) * (∏ i ∈ (I \ S) \ U, (1 - x i)) = 1 := by
      have := Finset.prod_add (fun i => x i) (fun i => 1 - x i) (I \ S)
      simp only [add_sub_cancel, Finset.prod_const_one] at this
      exact this.symm
    rw [hprod_one, mul_one]
  -- Swap sum identity: for any k, ∑_{|S| ≤ k} (-1)^|S| ∏_{i ∈ S} x_i = ∑_{T ⊆ I} w(T) * ∑_{S ⊆ T, |S| ≤ k} (-1)^|S|
  have hswap : ∀ k : ℕ,
      ∑ S ∈ I.powerset.filter (fun S => S.card ≤ k), (-1 : ℝ) ^ S.card * ∏ i ∈ S, x i =
      ∑ T ∈ I.powerset, w T * ∑ S ∈ T.powerset.filter (fun S => S.card ≤ k), (-1 : ℝ) ^ S.card := by
    intro k
    calc ∑ S ∈ I.powerset.filter (fun S => S.card ≤ k), (-1 : ℝ) ^ S.card * ∏ i ∈ S, x i
        = ∑ S ∈ I.powerset.filter (fun S => S.card ≤ k),
            ∑ T ∈ I.powerset.filter (fun T => S ⊆ T), w T * (-1 : ℝ) ^ S.card := by
          apply Finset.sum_congr rfl
          intro S hS
          rw [← Finset.sum_mul, hexp_subset S (Finset.mem_filter.mp hS).1, mul_comm]
      _ = ∑ S ∈ I.powerset.filter (fun S => S.card ≤ k),
            ∑ T ∈ I.powerset, if S ⊆ T then w T * (-1 : ℝ) ^ S.card else 0 := by
          apply Finset.sum_congr rfl
          intro S _; rw [Finset.sum_filter]
      _ = ∑ T ∈ I.powerset, ∑ S ∈ I.powerset.filter (fun S => S.card ≤ k),
            if S ⊆ T then w T * (-1 : ℝ) ^ S.card else 0 := Finset.sum_comm
      _ = ∑ T ∈ I.powerset, w T * ∑ S ∈ T.powerset.filter (fun S => S.card ≤ k), (-1 : ℝ) ^ S.card := by
          apply Finset.sum_congr rfl
          intro T hT
          rw [Finset.mul_sum, ← Finset.sum_filter]
          apply Finset.sum_congr _ (fun _ _ => rfl)
          ext S
          simp only [Finset.mem_filter, Finset.mem_powerset]
          constructor
          · rintro ⟨⟨_, hcard⟩, hST⟩; exact ⟨hST, hcard⟩
          · rintro ⟨hST, hcard⟩; exact ⟨⟨hST.trans (Finset.mem_powerset.mp hT), hcard⟩, hST⟩
  have hprod_eq : ∑ T ∈ I.powerset, w T * (if T = ∅ then (1 : ℝ) else 0) = ∏ i ∈ I, (1 - x i) := by
    rw [Finset.sum_eq_single ∅]
    · simp [w]
    · intro T _ hne; simp [hne]
    · intro h; exact absurd (Finset.empty_mem_powerset I) h
  -- Lower bound: ≥ ∏ (1 - x_i) ≥ 0
  have hge_prod : ∏ i ∈ I, (1 - x i) ≤
      ∑ S ∈ I.powerset.filter (fun S => S.card ≤ 2 * v), (-1 : ℝ) ^ S.card * ∏ i ∈ S, x i := by
    rw [← hprod_eq, hswap (2 * v)]
    exact Finset.sum_le_sum (fun T hT => mul_le_mul_of_nonneg_left (bonferroni_upper T v) (hw_nn T hT))
  have hle_prod_odd :
      ∑ S ∈ I.powerset.filter (fun S => S.card ≤ 2 * v + 1), (-1 : ℝ) ^ S.card * ∏ i ∈ S, x i ≤
      ∏ i ∈ I, (1 - x i) := by
    rw [← hprod_eq, hswap (2 * v + 1)]
    exact Finset.sum_le_sum (fun T hT => mul_le_mul_of_nonneg_left (bonferroni_lower T v) (hw_nn T hT))
  -- Difference between 2v and 2v+1 is ∑_{|S| = 2v+1} ∏ x_i
  have hdiff :
      ∑ S ∈ I.powerset.filter (fun S => S.card ≤ 2 * v), (-1 : ℝ) ^ S.card * ∏ i ∈ S, x i -
      ∑ S ∈ I.powerset.filter (fun S => S.card ≤ 2 * v + 1), (-1 : ℝ) ^ S.card * ∏ i ∈ S, x i =
      ∑ S ∈ I.powersetCard (2 * v + 1), ∏ i ∈ S, x i := by
    have hsplit : I.powerset.filter (fun S => S.card ≤ 2 * v + 1) =
        I.powerset.filter (fun S => S.card ≤ 2 * v) ∪ I.powersetCard (2 * v + 1) := by
      ext S
      simp only [Finset.mem_filter, Finset.mem_powerset, Finset.mem_union, Finset.mem_powersetCard]
      constructor
      · rintro ⟨hSI, hle⟩
        by_cases h2v : S.card ≤ 2 * v
        · exact Or.inl ⟨hSI, h2v⟩
        · exact Or.inr ⟨hSI, by omega⟩
      · rintro (⟨hSI, hle⟩ | ⟨hSI, heq⟩)
        · exact ⟨hSI, by omega⟩
        · exact ⟨hSI, by omega⟩
    have hdisj : Disjoint (I.powerset.filter (fun S => S.card ≤ 2 * v)) (I.powersetCard (2 * v + 1)) := by
      rw [Finset.disjoint_left]
      intro S h1 h2
      have := (Finset.mem_filter.mp h1).2
      have := (Finset.mem_powersetCard.mp h2).2
      omega
    rw [hsplit, Finset.sum_union hdisj]
    have hodd : ∑ S ∈ I.powersetCard (2 * v + 1), (-1 : ℝ) ^ S.card * ∏ i ∈ S, x i =
        -(∑ S ∈ I.powersetCard (2 * v + 1), ∏ i ∈ S, x i) := by
      rw [← Finset.sum_neg_distrib]
      apply Finset.sum_congr rfl
      intro S hS
      rw [(Finset.mem_powersetCard.mp hS).2, pow_succ, pow_mul]
      norm_num
    rw [hodd]; ring
  -- Bound the (2v+1) term by ∏ (1 - x_i)
  have hrem : ∑ S ∈ I.powersetCard (2 * v + 1), ∏ i ∈ S, x i ≤ ∏ i ∈ I, (1 - x i) := by
    set k := 2 * v + 1
    have hk_pos : (0 : ℝ) < k := by positivity
    have hS_nn : 0 ≤ ∑ i ∈ I, x i := Finset.sum_nonneg hx0
    have h1 := sum_powersetCard_prod_le I x hx0 k
    have h2 : (∑ i ∈ I, x i) ^ k / (k.factorial : ℝ) ≤ (Real.exp 1 / 4) ^ k := by
      have hfac := pow_div_factorial_le_exp_div k
      calc (∑ i ∈ I, x i) ^ k / (k.factorial : ℝ)
          ≤ (∑ i ∈ I, x i) ^ k / ((k : ℝ) / Real.exp 1) ^ k := by
            apply div_le_div_of_nonneg_left (pow_nonneg hS_nn k) (by positivity) hfac
        _ = (Real.exp 1 * (∑ i ∈ I, x i) / (k : ℝ)) ^ k := by
            rw [← div_pow]; congr 1; field_simp
        _ ≤ (Real.exp 1 / 4) ^ k := by
            apply pow_le_pow_left₀ (by positivity)
            rw [div_le_div_iff₀ hk_pos (by norm_num)]
            have : 4 * ∑ i ∈ I, x i ≤ (k : ℝ) := by exact_mod_cast hv
            nlinarith [Real.exp_pos 1]
    have h3 : (Real.exp 1 / 4) ^ k ≤ ∏ i ∈ I, (1 - x i) := by
      have hbase_le : Real.exp 1 / 4 ≤ 1 := by
        linarith [Real.exp_one_lt_d9]
      have hbase_pos : 0 < Real.exp 1 / 4 := by positivity
      calc (Real.exp 1 / 4) ^ k
          = (Real.exp 1 / 4) ^ (k : ℝ) := (Real.rpow_natCast _ k).symm
        _ ≤ (Real.exp 1 / 4) ^ (4 * ∑ i ∈ I, x i) :=
            Real.rpow_le_rpow_of_exponent_ge hbase_pos hbase_le (by exact_mod_cast hv)
        _ = (Real.exp 1 / 4) ^ (∑ i ∈ I, 4 * x i) := by rw [Finset.mul_sum]
        _ = ∏ i ∈ I, (Real.exp 1 / 4) ^ (4 * x i) := Real.rpow_sum_of_pos hbase_pos _ _
        _ ≤ ∏ i ∈ I, (1 - x i) :=
            Finset.prod_le_prod (fun i _ => Real.rpow_nonneg hbase_pos.le _)
              (fun i hi => rpow_exp_div_four_le_one_sub (hx0 i hi) (hx1 i hi))
    exact h1.trans (h2.trans h3)
  refine ⟨le_trans (Finset.prod_nonneg (fun i hi => by linarith [hx1 i hi])) hge_prod, ?_⟩
  linarith

/- Section 2.2: Polynomial Brun's Pure Sieve (Lemma 8.2) -/

/-- Helper: for a set `S` of distinct monic irreducibles, `∏ f ∈ S, f` divides `Q` iff every `f ∈ S`
divides `Q`. -/
lemma prod_irred_dvd_iff {p : ℕ} [Fact p.Prime] {S : Finset (ZMod p)[X]}
    (hS : ∀ f ∈ S, f.Monic ∧ Irreducible f) {Q : (ZMod p)[X]} :
    (∏ f ∈ S, f) ∣ Q ↔ ∀ f ∈ S, f ∣ Q := by
  constructor
  · intro h f hf
    exact (Finset.dvd_prod_of_mem _ hf).trans h
  · intro h
    apply Finset.prod_dvd_of_coprime _ h
    intro f hf g hg hne
    exact (UniqueFactorizationMonoid.irreducible_iff_prime.mp (hS f hf).2).coprime_iff_not_dvd.mpr fun hdvd =>
      hne (Polynomial.eq_of_monic_of_associated (hS f hf).1 (hS g hg).1
        (((hS g hg).2.dvd_iff.mp hdvd).resolve_left (hS f hf).2.not_isUnit).symm)

/-- Lemma 8.2 (single-prime version) for `prob M n`. -/
lemma brun_sieve_single {M n p m v : ℕ} [Fact p.Prime] (hM : 1 ≤ M) (_hn : 1 ≤ n)
    {B : (ZMod p)[X]} (hB : B.Monic) (I : Finset (ZMod p)[X]) (hI : I ⊆ IrredLe p m)
    (hv : 4 * ∑ f ∈ I, 1 / normP p f ≤ (2 * v + 1 : ℝ)) :
    prob M n (fun a => B ∣ A_mod p a ∧ ∀ f ∈ I, ¬ (B * f ∣ A_mod p a)) ≤
      (2 / normP p B) * (∏ f ∈ I, (1 - 1 / normP p f)) +
      ∑ S ∈ I.powerset.filter (fun S => S.card ≤ 2 * v),
        |prob M n (fun a => B * (∏ f ∈ S, f) ∣ A_mod p a) - 1 / normP p (B * ∏ f ∈ S, f)| := by
  have hI_irred : ∀ f ∈ I, f.Monic ∧ Irreducible f := fun f hf =>
    ⟨(mem_IrredLe.mp (hI hf)).1, (mem_IrredLe.mp (hI hf)).2.2.2.1⟩
  have hI_x0 : ∀ f ∈ I, 0 ≤ 1 / normP p f := fun f _ => div_nonneg zero_le_one (normP_nonneg f)
  have hI_x1 : ∀ f ∈ I, 1 / normP p f ≤ 1 / 2 := fun f hf => by
    have h2 := two_le_normP_of_pos_deg (mem_IrredLe.mp (hI hf)).2.1
    rw [div_le_div_iff₀ (normP_pos f) (by norm_num)]; linarith
  have hden_pos : (0 : ℝ) < ((M * (M + 1) ^ (n - 1) : ℕ) : ℝ) := by positivity
  -- Pointwise Bonferroni for each a ∈ sampleSpace M n
  have hpt : ∀ a ∈ sampleSpace M n,
      (if B ∣ A_mod p a ∧ ∀ f ∈ I, ¬ (B * f ∣ A_mod p a) then (1 : ℝ) else 0) ≤
      ∑ S ∈ I.powerset.filter (fun S => S.card ≤ 2 * v),
        (-1 : ℝ) ^ S.card * (if B * (∏ f ∈ S, f) ∣ A_mod p a then (1 : ℝ) else 0) := by
    intro a _
    by_cases hBA : B ∣ A_mod p a
    · rcases hBA with ⟨Q, hQ⟩
      let T := I.filter (fun f => f ∣ Q)
      have hiff_empty : (B ∣ A_mod p a ∧ ∀ f ∈ I, ¬ (B * f ∣ A_mod p a)) ↔ T = ∅ := by
        simp only [T, Finset.filter_eq_empty_iff, hQ, mul_dvd_mul_iff_left hB.ne_zero, dvd_mul_right, true_and]
      have hiff_S : ∀ S ∈ I.powerset, (B * (∏ f ∈ S, f) ∣ A_mod p a) ↔ S ⊆ T := by
        intro S hS
        rw [hQ, mul_dvd_mul_iff_left hB.ne_zero,
          prod_irred_dvd_iff (fun f hf => hI_irred f (Finset.mem_powerset.mp hS hf))]
        simp only [T, Finset.subset_iff, Finset.mem_filter]
        exact ⟨fun h f hf => ⟨Finset.mem_powerset.mp hS hf, h f hf⟩, fun h f hf => (h hf).2⟩
      have hlhs : (if B ∣ A_mod p a ∧ ∀ f ∈ I, ¬ (B * f ∣ A_mod p a) then (1 : ℝ) else 0) =
          (if T = ∅ then (1 : ℝ) else 0) := if_congr hiff_empty rfl rfl
      rw [hlhs]
      have hrhs : ∑ S ∈ I.powerset.filter (fun S => S.card ≤ 2 * v),
            (-1 : ℝ) ^ S.card * (if B * (∏ f ∈ S, f) ∣ A_mod p a then (1 : ℝ) else 0) =
          ∑ S ∈ T.powerset.filter (fun S => S.card ≤ 2 * v), (-1 : ℝ) ^ S.card := by
        have h1 : ∑ S ∈ I.powerset.filter (fun S => S.card ≤ 2 * v),
              (-1 : ℝ) ^ S.card * (if B * (∏ f ∈ S, f) ∣ A_mod p a then (1 : ℝ) else 0) =
            ∑ S ∈ I.powerset.filter (fun S => S.card ≤ 2 * v),
              if S ⊆ T then (-1 : ℝ) ^ S.card else 0 := by
          apply Finset.sum_congr rfl
          intro S hS
          rw [if_congr (hiff_S S (Finset.mem_filter.mp hS).1) rfl rfl]
          split_ifs <;> ring
        rw [h1, ← Finset.sum_filter]
        apply Finset.sum_congr _ (fun _ _ => rfl)
        ext S
        simp only [Finset.mem_filter, Finset.mem_powerset]
        constructor
        · rintro ⟨⟨_, hcard⟩, hST⟩; exact ⟨hST, hcard⟩
        · rintro ⟨hST, hcard⟩; exact ⟨⟨hST.trans (Finset.filter_subset _ _), hcard⟩, hST⟩
      rw [hrhs]
      exact bonferroni_upper T v
    · have hnot : ∀ S, ¬ (B * (∏ f ∈ S, f) ∣ A_mod p a) := fun S h => hBA ((dvd_mul_right B _).trans h)
      simp [hBA, hnot]
  -- Sum over sampleSpace M n and divide by denominator
  have hprob_sum : ∀ Q : (Fin n → Fin (M + 1)) → Prop,
      prob M n Q = (∑ a ∈ sampleSpace M n, if Q a then (1 : ℝ) else 0) / ((M * (M + 1) ^ (n - 1) : ℕ) : ℝ) := by
    intro Q
    unfold prob
    rw [Finset.sum_boole]
  have havg : prob M n (fun a => B ∣ A_mod p a ∧ ∀ f ∈ I, ¬ (B * f ∣ A_mod p a)) ≤
      ∑ S ∈ I.powerset.filter (fun S => S.card ≤ 2 * v),
        (-1 : ℝ) ^ S.card * prob M n (fun a => B * (∏ f ∈ S, f) ∣ A_mod p a) := by
    rw [hprob_sum]
    have hsum_le := Finset.sum_le_sum hpt
    have hswap_sum : ∑ a ∈ sampleSpace M n, ∑ S ∈ I.powerset.filter (fun S => S.card ≤ 2 * v),
          (-1 : ℝ) ^ S.card * (if B * (∏ f ∈ S, f) ∣ A_mod p a then (1 : ℝ) else 0) =
        ∑ S ∈ I.powerset.filter (fun S => S.card ≤ 2 * v),
          (-1 : ℝ) ^ S.card * ∑ a ∈ sampleSpace M n, (if B * (∏ f ∈ S, f) ∣ A_mod p a then (1 : ℝ) else 0) := by
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro S _; rw [Finset.mul_sum]
    calc _ ≤ (∑ S ∈ I.powerset.filter (fun S => S.card ≤ 2 * v),
              (-1 : ℝ) ^ S.card * ∑ a ∈ sampleSpace M n, (if B * (∏ f ∈ S, f) ∣ A_mod p a then (1 : ℝ) else 0)) /
              ((M * (M + 1) ^ (n - 1) : ℕ) : ℝ) := by
            rw [← hswap_sum]
            apply div_le_div_of_nonneg_right _ hden_pos.le
            convert hsum_le
      _ = _ := by
            rw [Finset.sum_div]
            apply Finset.sum_congr rfl
            intro S _; rw [mul_div_assoc, ← hprob_sum]
  -- Split into main term + error term
  have hsplit : ∑ S ∈ I.powerset.filter (fun S => S.card ≤ 2 * v),
        (-1 : ℝ) ^ S.card * prob M n (fun a => B * (∏ f ∈ S, f) ∣ A_mod p a) ≤
      (1 / normP p B) * (∑ S ∈ I.powerset.filter (fun S => S.card ≤ 2 * v),
        (-1 : ℝ) ^ S.card * ∏ f ∈ S, (1 / normP p f)) +
      ∑ S ∈ I.powerset.filter (fun S => S.card ≤ 2 * v),
        |prob M n (fun a => B * (∏ f ∈ S, f) ∣ A_mod p a) - 1 / normP p (B * ∏ f ∈ S, f)| := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    apply Finset.sum_le_sum
    intro S hS
    have hnorm : 1 / normP p (B * ∏ f ∈ S, f) = (1 / normP p B) * ∏ f ∈ S, (1 / normP p f) := by
      have hprod_ne : (∏ f ∈ S, f) ≠ 0 := Finset.prod_ne_zero_iff.mpr (fun f hf =>
        (hI_irred f (Finset.mem_powerset.mp (Finset.mem_filter.mp hS).1 hf)).1.ne_zero)
      rw [normP_mul hB.ne_zero hprod_ne,
        normP_prod S (fun f => f) (fun f hf => (hI_irred f (Finset.mem_powerset.mp (Finset.mem_filter.mp hS).1 hf)).1.ne_zero)]
      simp only [one_div, mul_inv, Finset.prod_inv_distrib]
    have htri : (-1 : ℝ) ^ S.card * prob M n (fun a => B * (∏ f ∈ S, f) ∣ A_mod p a) -
        (-1 : ℝ) ^ S.card * (1 / normP p (B * ∏ f ∈ S, f)) ≤
        |prob M n (fun a => B * (∏ f ∈ S, f) ∣ A_mod p a) - 1 / normP p (B * ∏ f ∈ S, f)| := by
      calc _ = (-1 : ℝ) ^ S.card * (prob M n (fun a => B * (∏ f ∈ S, f) ∣ A_mod p a) - 1 / normP p (B * ∏ f ∈ S, f)) := by ring
        _ ≤ |(-1 : ℝ) ^ S.card * (prob M n (fun a => B * (∏ f ∈ S, f) ∣ A_mod p a) - 1 / normP p (B * ∏ f ∈ S, f))| := le_abs_self _
        _ = _ := by rw [abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul]
    have hrew_prod : (1 / normP p B) * ((-1 : ℝ) ^ S.card * ∏ f ∈ S, (1 / normP p f)) =
        (-1 : ℝ) ^ S.card * (1 / normP p B * ∏ f ∈ S, (1 / normP p f)) := by ring
    rw [hrew_prod, hnorm]
    rw [hnorm] at htri
    linarith
  have hmain := (brun_main_term_bounds I (fun f => 1 / normP p f) hI_x0 hI_x1 v hv).2
  have hmain_mul : (1 / normP p B) * (∑ S ∈ I.powerset.filter (fun S => S.card ≤ 2 * v),
        (-1 : ℝ) ^ S.card * ∏ f ∈ S, (1 / normP p f)) ≤
      (2 / normP p B) * ∏ f ∈ I, (1 - 1 / normP p f) := by
    have h1 := mul_le_mul_of_nonneg_left hmain (div_nonneg zero_le_one (normP_nonneg B))
    have h2 : (1 / normP p B) * (2 * ∏ f ∈ I, (1 - 1 / normP p f)) =
        (2 / normP p B) * ∏ f ∈ I, (1 - 1 / normP p f) := by ring
    linarith
  linarith

/-- Lemma 8.2 (4-prime version) for `prob M n`. -/
lemma brun_sieve_p4 {M n m v : ℕ} (hM : 1 ≤ M) (_hn : 1 ≤ n)
    {B : (i : Fin 4) → (ZMod (p4 i))[X]} (hB : ∀ i, (B i).Monic)
    (I : (i : Fin 4) → Finset (ZMod (p4 i))[X]) (hI : ∀ i, I i ⊆ IrredLe (p4 i) m)
    (hv : ∀ i, 4 * ∑ f ∈ I i, 1 / normP (p4 i) f ≤ (2 * v + 1 : ℝ)) :
    prob M n (fun a => ∀ i, B i ∣ A_mod (p4 i) a ∧ ∀ f ∈ I i, ¬ (B i * f ∣ A_mod (p4 i) a)) ≤
      (16 / ∏ i, normP (p4 i) (B i)) * (∏ i, ∏ f ∈ I i, (1 - 1 / normP (p4 i) f)) +
      ∑ S ∈ Fintype.piFinset (fun i : Fin 4 => (I i).powerset.filter (fun s => s.card ≤ 2 * v)),
        |prob M n (fun a => ∀ i, B i * (∏ f ∈ S i, f) ∣ A_mod (p4 i) a) -
          1 / ∏ i, normP (p4 i) (B i * ∏ f ∈ S i, f)| := by
  let Pset : Finset ((i : Fin 4) → Finset (ZMod (p4 i))[X]) :=
    Fintype.piFinset (fun i : Fin 4 => (I i).powerset.filter (fun s => s.card ≤ 2 * v))
  have hden_pos : (0 : ℝ) < ((M * (M + 1) ^ (n - 1) : ℕ) : ℝ) := by positivity
  -- Pointwise Bonferroni across all 4 primes
  have hpt : ∀ a ∈ sampleSpace M n,
      (if ∀ i, B i ∣ A_mod (p4 i) a ∧ ∀ f ∈ I i, ¬ (B i * f ∣ A_mod (p4 i) a) then (1 : ℝ) else 0) ≤
      ∑ S ∈ Pset, (∏ i : Fin 4, (-1 : ℝ) ^ (S i).card) *
        (if ∀ i, B i * (∏ f ∈ S i, f) ∣ A_mod (p4 i) a then (1 : ℝ) else 0) := by
    intro a _
    have hprod_ind :
        (if ∀ i, B i ∣ A_mod (p4 i) a ∧ ∀ f ∈ I i, ¬ (B i * f ∣ A_mod (p4 i) a) then (1 : ℝ) else 0) =
        ∏ i : Fin 4, (if B i ∣ A_mod (p4 i) a ∧ ∀ f ∈ I i, ¬ (B i * f ∣ A_mod (p4 i) a) then (1 : ℝ) else 0) := by
      by_cases h : ∀ i, B i ∣ A_mod (p4 i) a ∧ ∀ f ∈ I i, ¬ (B i * f ∣ A_mod (p4 i) a)
      · rw [if_pos h]; symm; exact Finset.prod_eq_one (fun i _ => if_pos (h i))
      · rw [if_neg h]
        have ⟨i, hi⟩ : ∃ i, ¬ (B i ∣ A_mod (p4 i) a ∧ ∀ f ∈ I i, ¬ (B i * f ∣ A_mod (p4 i) a)) :=
          not_forall.mp h
        symm; exact Finset.prod_eq_zero (Finset.mem_univ i) (if_neg hi)
    have hprod_each : ∀ i : Fin 4,
        (if B i ∣ A_mod (p4 i) a ∧ ∀ f ∈ I i, ¬ (B i * f ∣ A_mod (p4 i) a) then (1 : ℝ) else 0) ≤
        ∑ s ∈ (I i).powerset.filter (fun s => s.card ≤ 2 * v),
          (-1 : ℝ) ^ s.card * (if B i * (∏ f ∈ s, f) ∣ A_mod (p4 i) a then (1 : ℝ) else 0) := by
      intro i
      by_cases hBA : B i ∣ A_mod (p4 i) a
      · rcases hBA with ⟨Q, hQ⟩
        let T := (I i).filter (fun f => f ∣ Q)
        have hiff_empty : (B i ∣ A_mod (p4 i) a ∧ ∀ f ∈ I i, ¬ (B i * f ∣ A_mod (p4 i) a)) ↔ T = ∅ := by
          simp only [T, Finset.filter_eq_empty_iff, hQ, mul_dvd_mul_iff_left (hB i).ne_zero, dvd_mul_right, true_and]
        have hI_irred : ∀ f ∈ I i, f.Monic ∧ Irreducible f := fun f hf =>
          ⟨(mem_IrredLe.mp (hI i hf)).1, (mem_IrredLe.mp (hI i hf)).2.2.2.1⟩
        have hiff_S : ∀ s ∈ (I i).powerset, (B i * (∏ f ∈ s, f) ∣ A_mod (p4 i) a) ↔ s ⊆ T := by
          intro s hs
          rw [hQ, mul_dvd_mul_iff_left (hB i).ne_zero,
            prod_irred_dvd_iff (fun f hf => hI_irred f (Finset.mem_powerset.mp hs hf))]
          simp only [T, Finset.subset_iff, Finset.mem_filter]
          exact ⟨fun h f hf => ⟨Finset.mem_powerset.mp hs hf, h f hf⟩, fun h f hf => (h hf).2⟩
        rw [if_congr hiff_empty rfl rfl]
        have hrhs : ∑ s ∈ (I i).powerset.filter (fun s => s.card ≤ 2 * v),
              (-1 : ℝ) ^ s.card * (if B i * (∏ f ∈ s, f) ∣ A_mod (p4 i) a then (1 : ℝ) else 0) =
            ∑ s ∈ T.powerset.filter (fun s => s.card ≤ 2 * v), (-1 : ℝ) ^ s.card := by
          have h1 : ∑ s ∈ (I i).powerset.filter (fun s => s.card ≤ 2 * v),
                (-1 : ℝ) ^ s.card * (if B i * (∏ f ∈ s, f) ∣ A_mod (p4 i) a then (1 : ℝ) else 0) =
              ∑ s ∈ (I i).powerset.filter (fun s => s.card ≤ 2 * v),
                if s ⊆ T then (-1 : ℝ) ^ s.card else 0 := by
            apply Finset.sum_congr rfl
            intro s hs
            rw [if_congr (hiff_S s (Finset.mem_filter.mp hs).1) rfl rfl]
            split_ifs <;> ring
          rw [h1, ← Finset.sum_filter]
          apply Finset.sum_congr _ (fun _ _ => rfl)
          ext s; simp only [Finset.mem_filter, Finset.mem_powerset]
          constructor
          · rintro ⟨⟨_, hcard⟩, hST⟩; exact ⟨hST, hcard⟩
          · rintro ⟨hST, hcard⟩; exact ⟨⟨hST.trans (Finset.filter_subset _ _), hcard⟩, hST⟩
        rw [hrhs]
        exact bonferroni_upper T v
      · have hnot : ∀ s, ¬ (B i * (∏ f ∈ s, f) ∣ A_mod (p4 i) a) := fun s h => hBA ((dvd_mul_right (B i) _).trans h)
        simp [hBA, hnot]
    rw [hprod_ind]
    calc ∏ i : Fin 4, (if B i ∣ A_mod (p4 i) a ∧ ∀ f ∈ I i, ¬ (B i * f ∣ A_mod (p4 i) a) then (1 : ℝ) else 0)
        ≤ ∏ i : Fin 4, ∑ s ∈ (I i).powerset.filter (fun s => s.card ≤ 2 * v),
            (-1 : ℝ) ^ s.card * (if B i * (∏ f ∈ s, f) ∣ A_mod (p4 i) a then (1 : ℝ) else 0) :=
          Finset.prod_le_prod (fun i _ => by split_ifs <;> norm_num) (fun i _ => hprod_each i)
      _ = ∑ S ∈ Pset, ∏ i : Fin 4,
            ((-1 : ℝ) ^ (S i).card * (if B i * (∏ f ∈ S i, f) ∣ A_mod (p4 i) a then (1 : ℝ) else 0)) :=
          Finset.prod_univ_sum (fun i => (I i).powerset.filter (fun s => s.card ≤ 2 * v))
            (fun i s => (-1 : ℝ) ^ s.card * (if B i * (∏ f ∈ s, f) ∣ A_mod (p4 i) a then (1 : ℝ) else 0))
      _ = ∑ S ∈ Pset, (∏ i : Fin 4, (-1 : ℝ) ^ (S i).card) *
            (if ∀ i, B i * (∏ f ∈ S i, f) ∣ A_mod (p4 i) a then (1 : ℝ) else 0) := by
          apply Finset.sum_congr rfl
          intro S _
          rw [Finset.prod_mul_distrib]
          congr 1
          by_cases h : ∀ i, B i * (∏ f ∈ S i, f) ∣ A_mod (p4 i) a
          · rw [if_pos h]; exact Finset.prod_eq_one (fun i _ => if_pos (h i))
          · rw [if_neg h]
            rcases not_forall.mp h with ⟨i, hi⟩
            exact Finset.prod_eq_zero (Finset.mem_univ i) (if_neg hi)
  have hprob_sum : ∀ Q : (Fin n → Fin (M + 1)) → Prop,
      prob M n Q = (∑ a ∈ sampleSpace M n, if Q a then (1 : ℝ) else 0) / ((M * (M + 1) ^ (n - 1) : ℕ) : ℝ) := by
    intro Q; unfold prob; rw [Finset.sum_boole]
  have havg : prob M n (fun a => ∀ i, B i ∣ A_mod (p4 i) a ∧ ∀ f ∈ I i, ¬ (B i * f ∣ A_mod (p4 i) a)) ≤
      ∑ S ∈ Pset, (∏ i : Fin 4, (-1 : ℝ) ^ (S i).card) *
        prob M n (fun a => ∀ i, B i * (∏ f ∈ S i, f) ∣ A_mod (p4 i) a) := by
    rw [hprob_sum]
    have hsum_le := Finset.sum_le_sum hpt
    have hswap : ∑ a ∈ sampleSpace M n, ∑ S ∈ Pset,
          (∏ i : Fin 4, (-1 : ℝ) ^ (S i).card) * (if ∀ i, B i * (∏ f ∈ S i, f) ∣ A_mod (p4 i) a then (1 : ℝ) else 0) =
        ∑ S ∈ Pset, (∏ i : Fin 4, (-1 : ℝ) ^ (S i).card) *
          ∑ a ∈ sampleSpace M n, (if ∀ i, B i * (∏ f ∈ S i, f) ∣ A_mod (p4 i) a then (1 : ℝ) else 0) := by
      rw [Finset.sum_comm]; exact Finset.sum_congr rfl (fun S _ => (Finset.mul_sum _ _ _).symm)
    calc _ ≤ (∑ S ∈ Pset, (∏ i : Fin 4, (-1 : ℝ) ^ (S i).card) *
              ∑ a ∈ sampleSpace M n, (if ∀ i, B i * (∏ f ∈ S i, f) ∣ A_mod (p4 i) a then (1 : ℝ) else 0)) /
              ((M * (M + 1) ^ (n - 1) : ℕ) : ℝ) := by
            rw [← hswap]; apply div_le_div_of_nonneg_right _ hden_pos.le; convert hsum_le
      _ = _ := by
            rw [Finset.sum_div]
            exact Finset.sum_congr rfl (fun S _ => by
              rw [mul_div_assoc, hprob_sum]
              congr 2
              apply Finset.sum_congr rfl; intro a _; split_ifs <;> rfl)
  -- Split into main term + error term
  have hsplit : ∑ S ∈ Pset, (∏ i : Fin 4, (-1 : ℝ) ^ (S i).card) *
        prob M n (fun a => ∀ i, B i * (∏ f ∈ S i, f) ∣ A_mod (p4 i) a) ≤
      (1 / ∏ i, normP (p4 i) (B i)) *
        (∏ i : Fin 4, ∑ s ∈ (I i).powerset.filter (fun s => s.card ≤ 2 * v),
          (-1 : ℝ) ^ s.card * ∏ f ∈ s, (1 / normP (p4 i) f)) +
      ∑ S ∈ Pset, |prob M n (fun a => ∀ i, B i * (∏ f ∈ S i, f) ∣ A_mod (p4 i) a) -
        1 / ∏ i, normP (p4 i) (B i * ∏ f ∈ S i, f)| := by
    rw [Finset.prod_univ_sum (fun i => (I i).powerset.filter (fun s => s.card ≤ 2 * v))
        (fun i s => (-1 : ℝ) ^ s.card * ∏ f ∈ s, (1 / normP (p4 i) f)),
      Finset.mul_sum, ← Finset.sum_add_distrib]
    apply Finset.sum_le_sum
    intro S hS
    have hnorm : 1 / ∏ i, normP (p4 i) (B i * ∏ f ∈ S i, f) =
        (1 / ∏ i, normP (p4 i) (B i)) * ∏ i, ∏ f ∈ S i, (1 / normP (p4 i) f) := by
      have hfactor : ∀ i : Fin 4,
          normP (p4 i) (B i * ∏ f ∈ S i, f) = normP (p4 i) (B i) * ∏ f ∈ S i, normP (p4 i) f := by
        intro i
        have hSi : S i ⊆ I i := Finset.mem_powerset.mp (Finset.mem_filter.mp ((Fintype.mem_piFinset.mp hS) i)).1
        have hne : ∀ f ∈ S i, f ≠ 0 := fun f hf => (mem_IrredLe.mp (hI i (hSi hf))).1.ne_zero
        rw [normP_mul (hB i).ne_zero (Finset.prod_ne_zero_iff.mpr hne), normP_prod (S i) (fun f => f) hne]
      simp only [hfactor, Finset.prod_mul_distrib, one_div, mul_inv, Finset.prod_inv_distrib]
    have hsign : |∏ i : Fin 4, (-1 : ℝ) ^ (S i).card| = 1 := by
      rw [Finset.abs_prod]
      exact Finset.prod_eq_one (fun i _ => by rw [abs_pow, abs_neg, abs_one, one_pow])
    have htri : (∏ i : Fin 4, (-1 : ℝ) ^ (S i).card) *
          (prob M n (fun a => ∀ i, B i * (∏ f ∈ S i, f) ∣ A_mod (p4 i) a) -
            1 / ∏ i, normP (p4 i) (B i * ∏ f ∈ S i, f)) ≤
        |prob M n (fun a => ∀ i, B i * (∏ f ∈ S i, f) ∣ A_mod (p4 i) a) -
          1 / ∏ i, normP (p4 i) (B i * ∏ f ∈ S i, f)| := by
      calc _ ≤ |(∏ i : Fin 4, (-1 : ℝ) ^ (S i).card) *
              (prob M n (fun a => ∀ i, B i * (∏ f ∈ S i, f) ∣ A_mod (p4 i) a) -
                1 / ∏ i, normP (p4 i) (B i * ∏ f ∈ S i, f))| := le_abs_self _
        _ = _ := by rw [abs_mul, hsign, one_mul]
    rw [Finset.prod_mul_distrib]
    have hrew : (1 / ∏ i, normP (p4 i) (B i)) * ((∏ i : Fin 4, (-1 : ℝ) ^ (S i).card) *
          ∏ i : Fin 4, ∏ f ∈ S i, (1 / normP (p4 i) f)) =
        (∏ i : Fin 4, (-1 : ℝ) ^ (S i).card) *
          ((1 / ∏ i, normP (p4 i) (B i)) * ∏ i : Fin 4, ∏ f ∈ S i, (1 / normP (p4 i) f)) := by ring
    rw [hrew, ← hnorm]
    linarith
  have hmain_prod : ∏ i : Fin 4, ∑ s ∈ (I i).powerset.filter (fun s => s.card ≤ 2 * v),
        (-1 : ℝ) ^ s.card * ∏ f ∈ s, (1 / normP (p4 i) f) ≤
      16 * ∏ i : Fin 4, ∏ f ∈ I i, (1 - 1 / normP (p4 i) f) := by
    have h16 : (16 : ℝ) = ∏ _i : Fin 4, (2 : ℝ) := by norm_num
    rw [h16, ← Finset.prod_mul_distrib]
    apply Finset.prod_le_prod
    · intro i _
      exact (brun_main_term_bounds (I i) (fun f => 1 / normP (p4 i) f)
        (fun f _ => div_nonneg zero_le_one (normP_nonneg f))
        (fun f hf => by
          have h2 := two_le_normP_of_pos_deg (mem_IrredLe.mp (hI i hf)).2.1
          rw [div_le_div_iff₀ (normP_pos f) (by norm_num)]; linarith)
        v (hv i)).1
    · intro i _
      exact (brun_main_term_bounds (I i) (fun f => 1 / normP (p4 i) f)
        (fun f _ => div_nonneg zero_le_one (normP_nonneg f))
        (fun f hf => by
          have h2 := two_le_normP_of_pos_deg (mem_IrredLe.mp (hI i hf)).2.1
          rw [div_le_div_iff₀ (normP_pos f) (by norm_num)]; linarith)
        v (hv i)).2
  have hmain_mul : (1 / ∏ i, normP (p4 i) (B i)) *
        (∏ i : Fin 4, ∑ s ∈ (I i).powerset.filter (fun s => s.card ≤ 2 * v),
          (-1 : ℝ) ^ s.card * ∏ f ∈ s, (1 / normP (p4 i) f)) ≤
      (16 / ∏ i, normP (p4 i) (B i)) * ∏ i, ∏ f ∈ I i, (1 - 1 / normP (p4 i) f) := by
    have hnn : 0 ≤ 1 / ∏ i, normP (p4 i) (B i) :=
      div_nonneg zero_le_one (Finset.prod_nonneg (fun i _ => normP_nonneg _))
    have h1 := mul_le_mul_of_nonneg_left hmain_prod hnn
    have h2 : (1 / ∏ i, normP (p4 i) (B i)) * (16 * ∏ i : Fin 4, ∏ f ∈ I i, (1 - 1 / normP (p4 i) f)) =
        (16 / ∏ i, normP (p4 i) (B i)) * ∏ i, ∏ f ∈ I i, (1 - 1 / normP (p4 i) f) := by ring
    linarith
  linarith

/-- Uniform-over-`MonicPoly p j` count of multiples of a monic polynomial `G` of degree `≤ j`:
exactly `p ^ (j - G.natDegree)`. -/
lemma card_MonicPoly_dvd {p j : ℕ} [Fact p.Prime] {G : (ZMod p)[X]} (hG : G.Monic) (hdeg : G.natDegree ≤ j) :
    ((MonicPoly p j).filter (fun F => G ∣ F)).card = p ^ (j - G.natDegree) := by
  rw [← card_MonicPoly p (j - G.natDegree)]
  symm
  refine Finset.card_bij (fun Q _ => G * Q) ?_ ?_ ?_
  · intro Q hQ
    rcases mem_MonicPoly.mp hQ with ⟨hQm, hQd⟩
    rw [Finset.mem_filter, mem_MonicPoly]
    refine ⟨⟨hG.mul hQm, ?_⟩, dvd_mul_right G Q⟩
    rw [Polynomial.natDegree_mul hG.ne_zero hQm.ne_zero, hQd]
    omega
  · intro Q₁ _ Q₂ _ hEq
    exact mul_left_cancel₀ hG.ne_zero hEq
  · intro F hF
    rw [Finset.mem_filter, mem_MonicPoly] at hF
    rcases hF with ⟨⟨hFm, hFd⟩, ⟨Q, rfl⟩⟩
    have hQne : Q ≠ 0 := right_ne_zero_of_mul hFm.ne_zero
    have hQm : Q.Monic := by
      have hlc := hFm.leadingCoeff
      rw [Polynomial.leadingCoeff_mul, hG.leadingCoeff, one_mul] at hlc
      exact hlc
    have hQd : Q.natDegree = j - G.natDegree := by
      rw [Polynomial.natDegree_mul hG.ne_zero hQne] at hFd
      omega
    exact ⟨Q, mem_MonicPoly.mpr ⟨hQm, hQd⟩, rfl⟩

/-- Lemma 8.2 applied to uniform `MonicPoly p j`: when `2 * v * m ≤ j`, the error term vanishes! -/
lemma card_rough_MonicPoly_le {p j m v : ℕ} [Fact p.Prime]
    (hv : 4 * ∑ f ∈ IrredLe p m, 1 / normP p f ≤ (2 * v + 1 : ℝ))
    (hj : 2 * v * m ≤ j) :
    (((MonicPoly p j).filter (IsRough m)).card : ℝ) / (p : ℝ) ^ j ≤
      2 * ∏ f ∈ IrredLe p m, (1 - 1 / normP p f) := by
  set I := IrredLe p m
  have hI_irred : ∀ f ∈ I, f.Monic ∧ Irreducible f := fun f hf =>
    ⟨(mem_IrredLe.mp hf).1, (mem_IrredLe.mp hf).2.2.2.1⟩
  have hI_x0 : ∀ f ∈ I, 0 ≤ 1 / normP p f := fun f _ => div_nonneg zero_le_one (normP_nonneg f)
  have hI_x1 : ∀ f ∈ I, 1 / normP p f ≤ 1 / 2 := fun f hf => by
    have h2 := two_le_normP_of_pos_deg (mem_IrredLe.mp hf).2.1
    rw [div_le_div_iff₀ (normP_pos f) (by norm_num)]; linarith
  have hpj_pos : (0 : ℝ) < (p : ℝ) ^ j := pow_pos (Nat.cast_pos.mpr (Fact.out : p.Prime).pos) j
  have hpt : ∀ F ∈ MonicPoly p j,
      (if IsRough m F then (1 : ℝ) else 0) ≤
      ∑ S ∈ I.powerset.filter (fun S => S.card ≤ 2 * v),
        (-1 : ℝ) ^ S.card * (if (∏ f ∈ S, f) ∣ F then (1 : ℝ) else 0) := by
    intro F hF
    have hFm : F.Monic := (mem_MonicPoly.mp hF).1
    let T := I.filter (fun f => f ∣ F)
    have hiff_empty : IsRough m F ↔ T = ∅ := by
      rw [isRough_iff_not_dvd_IrredLe hFm]
      simp only [T, Finset.filter_eq_empty_iff]; rfl
    have hiff_S : ∀ S ∈ I.powerset, ((∏ f ∈ S, f) ∣ F) ↔ S ⊆ T := by
      intro S hS
      rw [prod_irred_dvd_iff (fun f hf => hI_irred f (Finset.mem_powerset.mp hS hf))]
      simp only [T, Finset.subset_iff, Finset.mem_filter]
      exact ⟨fun h f hf => ⟨Finset.mem_powerset.mp hS hf, h f hf⟩, fun h f hf => (h hf).2⟩
    rw [if_congr hiff_empty rfl rfl]
    have hrhs : ∑ S ∈ I.powerset.filter (fun S => S.card ≤ 2 * v),
          (-1 : ℝ) ^ S.card * (if (∏ f ∈ S, f) ∣ F then (1 : ℝ) else 0) =
        ∑ S ∈ T.powerset.filter (fun S => S.card ≤ 2 * v), (-1 : ℝ) ^ S.card := by
      have h1 : ∑ S ∈ I.powerset.filter (fun S => S.card ≤ 2 * v),
            (-1 : ℝ) ^ S.card * (if (∏ f ∈ S, f) ∣ F then (1 : ℝ) else 0) =
          ∑ S ∈ I.powerset.filter (fun S => S.card ≤ 2 * v),
            if S ⊆ T then (-1 : ℝ) ^ S.card else 0 := by
        apply Finset.sum_congr rfl
        intro S hS
        rw [if_congr (hiff_S S (Finset.mem_filter.mp hS).1) rfl rfl]
        split_ifs <;> ring
      rw [h1, ← Finset.sum_filter]
      apply Finset.sum_congr _ (fun _ _ => rfl)
      ext S; simp only [Finset.mem_filter, Finset.mem_powerset]
      constructor
      · rintro ⟨⟨_, hcard⟩, hST⟩; exact ⟨hST, hcard⟩
      · rintro ⟨hST, hcard⟩; exact ⟨⟨hST.trans (Finset.filter_subset _ _), hcard⟩, hST⟩
    rw [hrhs]
    exact bonferroni_upper T v
  have hsum_le := Finset.sum_le_sum hpt
  rw [Finset.sum_boole] at hsum_le
  have hswap : ∑ F ∈ MonicPoly p j, ∑ S ∈ I.powerset.filter (fun S => S.card ≤ 2 * v),
        (-1 : ℝ) ^ S.card * (if (∏ f ∈ S, f) ∣ F then (1 : ℝ) else 0) =
      ∑ S ∈ I.powerset.filter (fun S => S.card ≤ 2 * v),
        (-1 : ℝ) ^ S.card * (((MonicPoly p j).filter (fun F => (∏ f ∈ S, f) ∣ F)).card : ℝ) := by
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro S _; rw [← Finset.mul_sum, Finset.sum_boole]
  rw [hswap] at hsum_le
  have hdiv := div_le_div_of_nonneg_right hsum_le hpj_pos.le
  rw [Finset.sum_div] at hdiv
  have heq_main : ∑ S ∈ I.powerset.filter (fun S => S.card ≤ 2 * v),
        (-1 : ℝ) ^ S.card * (((MonicPoly p j).filter (fun F => (∏ f ∈ S, f) ∣ F)).card : ℝ) / (p : ℝ) ^ j =
      ∑ S ∈ I.powerset.filter (fun S => S.card ≤ 2 * v), (-1 : ℝ) ^ S.card * ∏ f ∈ S, (1 / normP p f) := by
    apply Finset.sum_congr rfl
    intro S hS
    rcases Finset.mem_filter.mp hS with ⟨hSI, hScard⟩
    have hSI' : S ⊆ I := Finset.mem_powerset.mp hSI
    have hmon : (∏ f ∈ S, f).Monic := monic_prod_of_monic _ _ (fun f hf => (hI_irred f (hSI' hf)).1)
    have hdeg_le : (∏ f ∈ S, f).natDegree ≤ j := by
      rw [Polynomial.natDegree_prod _ _ (fun f hf => (hI_irred f (hSI' hf)).1.ne_zero)]
      calc ∑ f ∈ S, f.natDegree
          ≤ ∑ _f ∈ S, m := Finset.sum_le_sum (fun f hf => (mem_IrredLe.mp (hSI' hf)).2.2.1)
        _ = S.card * m := by simp
        _ ≤ 2 * v * m := Nat.mul_le_mul_right m hScard
        _ ≤ j := hj
    rw [card_MonicPoly_dvd hmon hdeg_le, mul_div_assoc]
    congr 1
    have hp_pos : (0 : ℝ) < p := Nat.cast_pos.mpr (Fact.out : p.Prime).pos
    have hpow : ((p ^ (j - (∏ f ∈ S, f).natDegree) : ℕ) : ℝ) / (p : ℝ) ^ j =
        1 / normP p (∏ f ∈ S, f) := by
      rw [Nat.cast_pow, normP, div_eq_div_iff hpj_pos.ne' (pow_pos hp_pos _).ne', one_mul, ← pow_add,
        Nat.sub_add_cancel hdeg_le]
    rw [hpow, normP_prod S (fun f => f) (fun f hf => (hI_irred f (hSI' hf)).1.ne_zero)]
    simp only [one_div, Finset.prod_inv_distrib]
  rw [heq_main] at hdiv
  exact hdiv.trans (brun_main_term_bounds I (fun f => 1 / normP p f) hI_x0 hI_x1 v hv).2

/- Section 2.3: Finite Euler Products & Lemma 8.3 -/

/-- For any finite set `I` of distinct monic irreducibles and any `N`, the finite Euler product
`∏ f ∈ I, (1 - 1 / normP p f)⁻¹` dominates `∑ B ∈ S, 1 / normP p B` for any finite set `S` of
monic polynomials whose irreducible factors all lie in `I`. -/
lemma sum_inv_normP_le_euler_prod {p : ℕ} [Fact p.Prime] (I : Finset (ZMod p)[X])
    (hI : ∀ f ∈ I, f.Monic ∧ Irreducible f ∧ 1 ≤ f.natDegree)
    (S : Finset (ZMod p)[X])
    (hS : ∀ B ∈ S, B.Monic ∧ ∀ f ∈ UniqueFactorizationMonoid.normalizedFactors B, f ∈ I) :
    ∑ B ∈ S, 1 / normP p B ≤ (∏ f ∈ I, (1 - 1 / normP p f))⁻¹ := by
  let N := S.sup Polynomial.natDegree
  have hgeom : ∀ f ∈ I,
      ∑ k ∈ Finset.range (N + 1), (1 / normP p f) ^ k ≤ (1 - 1 / normP p f)⁻¹ := by
    intro f hf
    have hx0 : 0 ≤ 1 / normP p f := div_nonneg zero_le_one (normP_nonneg f)
    have hx1 : 1 / normP p f < 1 := by
      have h2 := two_le_normP_of_pos_deg (hI f hf).2.2
      rw [div_lt_one (normP_pos f)]; linarith
    rw [geom_sum_eq hx1.ne, inv_eq_one_div]
    have hsub_pos : 0 < 1 - 1 / normP p f := by linarith
    have hpow_nn : 0 ≤ (1 / normP p f) ^ (N + 1) := pow_nonneg hx0 _
    have hrew : ((1 / normP p f) ^ (N + 1) - 1) / (1 / normP p f - 1) =
        (1 - (1 / normP p f) ^ (N + 1)) / (1 - 1 / normP p f) := by
      rw [← neg_div_neg_eq]; congr 1 <;> ring
    rw [hrew]
    exact div_le_div_of_nonneg_right (by linarith) hsub_pos.le
  have hprod_le : ∏ f ∈ I, ∑ k ∈ Finset.range (N + 1), (1 / normP p f) ^ k ≤
      (∏ f ∈ I, (1 - 1 / normP p f))⁻¹ := by
    rw [← Finset.prod_inv_distrib]
    exact Finset.prod_le_prod (fun f _ => Finset.sum_nonneg (fun k _ => pow_nonneg (div_nonneg zero_le_one (normP_nonneg f)) k)) hgeom
  refine le_trans ?_ hprod_le
  -- Expand the product as a sum over exponent tuples `e : I → range (N + 1)`
  rw [← Finset.prod_coe_sort I, Finset.prod_univ_sum (fun _ : I => Finset.range (N + 1)) (fun f k => (1 / normP p f.1) ^ k)]
  let box : Finset ((f : I) → ℕ) := Fintype.piFinset (fun _ : I => Finset.range (N + 1))
  let toPoly : ((f : I) → ℕ) → (ZMod p)[X] := fun e => ∏ f : I, f.1 ^ (e f)
  have hnf_exp : ∀ e : (f : I) → ℕ,
      UniqueFactorizationMonoid.normalizedFactors (toPoly e) =
        ∑ f : I, Multiset.replicate (e f) f.1 := by
    intro e
    have h1 : toPoly e = (∑ f : I, Multiset.replicate (e f) f.1).prod := by
      rw [Multiset.prod_sum]; exact Finset.prod_congr rfl (fun f _ => by simp)
    rw [h1]
    apply normalizedFactors_of_monic_prod
    intro J hJ
    rcases Multiset.mem_sum.mp hJ with ⟨f, _, hJf⟩
    rw [Multiset.eq_of_mem_replicate hJf]
    exact ⟨(hI f.1 f.2).1, (hI f.1 f.2).2.1⟩
  have hinj : Function.Injective toPoly := by
    intro e₁ e₂ hEq
    have hms := congr_arg UniqueFactorizationMonoid.normalizedFactors hEq
    rw [hnf_exp e₁, hnf_exp e₂] at hms
    funext f
    have hc := congr_arg (Multiset.count f.1) hms
    simp only [Multiset.count_sum'] at hc
    rw [Finset.sum_eq_single f (fun g _ hne => by rw [Multiset.count_replicate, if_neg (fun h => hne (Subtype.ext h))]) (fun h => absurd (Finset.mem_univ _) h),
        Finset.sum_eq_single f (fun g _ hne => by rw [Multiset.count_replicate, if_neg (fun h => hne (Subtype.ext h))]) (fun h => absurd (Finset.mem_univ _) h)] at hc
    simpa using hc
  have hterm : ∀ e : (f : I) → ℕ, ∏ f : I, (1 / normP p f.1) ^ (e f) = 1 / normP p (toPoly e) := by
    intro e
    dsimp only [toPoly]
    rw [normP_prod Finset.univ (fun f : I => f.1 ^ (e f)) (fun f _ => pow_ne_zero _ (hI f.1 f.2).1.ne_zero)]
    simp only [one_div, Finset.prod_inv_distrib, normP, Polynomial.natDegree_pow, inv_pow]
    congr 1
    apply Finset.prod_congr rfl
    intro f _
    rw [← pow_mul, mul_comm]
  have hsub : S ⊆ box.image toPoly := by
    intro B hB
    rcases hS B hB with ⟨hBm, hBfac⟩
    let e : (f : I) → ℕ := fun f => (UniqueFactorizationMonoid.normalizedFactors B).count f.1
    refine Finset.mem_image.mpr ⟨e, ?_, ?_⟩
    · rw [Fintype.mem_piFinset]
      intro f
      rw [Finset.mem_range, Nat.lt_succ_iff]
      -- count f.1 ≤ deg B ≤ N
      have hcnt_le : e f ≤ B.natDegree := by
        have hpow_dvd : f.1 ^ (e f) ∣ B := by
          rw [← normalizedFactors_prod_of_monic hBm]
          have hrep : Multiset.replicate (e f) f.1 ≤ UniqueFactorizationMonoid.normalizedFactors B :=
            Multiset.le_iff_count.mpr (fun J => by
              by_cases hJ : J = f.1
              · subst hJ; simp [e]
              · rw [Multiset.count_replicate, if_neg (Ne.symm hJ)]; exact Nat.zero_le _)
          simpa using Multiset.prod_dvd_prod_of_le hrep
        have hdeg := Polynomial.natDegree_le_of_dvd hpow_dvd hBm.ne_zero
        rw [Polynomial.natDegree_pow] at hdeg
        have hfd1 := (hI f.1 f.2).2.2
        nlinarith
      exact hcnt_le.trans (Finset.le_sup (f := Polynomial.natDegree) hB)
    · have h1 : toPoly e = (∑ f : I, Multiset.replicate (e f) f.1).prod := by
        rw [Multiset.prod_sum]; exact Finset.prod_congr rfl (fun f _ => by simp)
      rw [h1]
      have hms : ∑ f : I, Multiset.replicate (e f) f.1 = UniqueFactorizationMonoid.normalizedFactors B := by
        ext J
        rw [Multiset.count_sum']
        by_cases hJ : J ∈ I
        · rw [Finset.sum_eq_single ⟨J, hJ⟩]
          · simp [e]
          · intro f _ hne
            rw [Multiset.count_replicate, if_neg (fun h => hne (Subtype.ext h))]
          · intro h; exact absurd (Finset.mem_univ _) h
        · have h0 : (UniqueFactorizationMonoid.normalizedFactors B).count J = 0 :=
            Multiset.count_eq_zero.mpr (fun hmem => hJ (hBfac J hmem))
          rw [h0]
          apply Finset.sum_eq_zero
          intro f _
          rw [Multiset.count_replicate, if_neg (fun (h : f.1 = J) => hJ (h ▸ f.2))]
      rw [hms, normalizedFactors_prod_of_monic hBm]
  calc ∑ B ∈ S, 1 / normP p B
      ≤ ∑ B ∈ box.image toPoly, 1 / normP p B :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub (fun B _ _ => div_nonneg zero_le_one (normP_nonneg B))
    _ = ∑ e ∈ box, 1 / normP p (toPoly e) :=
        Finset.sum_image (fun e₁ _ e₂ _ h => hinj h)
    _ = ∑ e ∈ box, ∏ f : I, (1 / normP p f.1) ^ (e f) :=
        Finset.sum_congr rfl (fun e _ => (hterm e).symm)

/-- Lemma 8.3: `∏_{I ∈ IrredLe p m} (1 - 1 / ‖I‖_p) ≤ 2 / (m + 1)`. -/
lemma prod_one_sub_inv_normP_le (p m : ℕ) [Fact p.Prime] :
    ∏ I ∈ IrredLe p m, (1 - 1 / normP p I) ≤ 2 / (m + 1 : ℝ) := by
  have hI_all : ∀ f ∈ IrredLeAll p m, f.Monic ∧ Irreducible f ∧ 1 ≤ f.natDegree := fun f hf =>
    ⟨(mem_IrredLeAll.mp hf).1, (mem_IrredLeAll.mp hf).2.2.2, (mem_IrredLeAll.mp hf).2.1⟩
  have hS_monic : ∀ B ∈ MonicPolyLe p m, B.Monic ∧
      ∀ f ∈ UniqueFactorizationMonoid.normalizedFactors B, f ∈ IrredLeAll p m := by
    intro B hB
    rcases mem_MonicPolyLe.mp hB with ⟨hBm, hBdeg⟩
    refine ⟨hBm, fun f hf => mem_IrredLeAll.mpr ?_⟩
    have hfm := monic_of_mem_normalizedFactors hf
    have hfi := UniqueFactorizationMonoid.irreducible_of_normalized_factor f hf
    have hfd1 : 1 ≤ f.natDegree := Nat.one_le_iff_ne_zero.mpr fun h0 => by
      have hunit : IsUnit f := by
        rw [Polynomial.isUnit_iff_degree_eq_zero]
        exact (Polynomial.degree_eq_natDegree hfi.ne_zero).trans (by simp [h0])
      exact hfi.not_isUnit hunit
    have hfd_le : f.natDegree ≤ m :=
      (Polynomial.natDegree_le_of_dvd (UniqueFactorizationMonoid.dvd_of_mem_normalizedFactors hf) hBm.ne_zero).trans hBdeg
    exact ⟨hfm, hfd1, hfd_le, hfi⟩
  have heuler := sum_inv_normP_le_euler_prod (IrredLeAll p m) hI_all (MonicPolyLe p m) hS_monic
  have hsum_monic : ∑ B ∈ MonicPolyLe p m, 1 / normP p B = (m + 1 : ℝ) := by
    rw [MonicPolyLe, Finset.sum_biUnion]
    · calc ∑ d ∈ Finset.range (m + 1), ∑ B ∈ MonicPoly p d, 1 / normP p B
          = ∑ d ∈ Finset.range (m + 1), (1 : ℝ) := by
            apply Finset.sum_congr rfl
            intro d _
            have h1 : ∑ B ∈ MonicPoly p d, 1 / normP p B = ((MonicPoly p d).card : ℝ) / (p : ℝ) ^ d := by
              rw [div_eq_mul_inv, ← nsmul_eq_mul, ← Finset.sum_const]
              exact Finset.sum_congr rfl (fun B hB => by rw [one_div, normP, (mem_MonicPoly.mp hB).2])
            rw [h1, card_MonicPoly, Nat.cast_pow, div_self (pow_ne_zero d (Nat.cast_pos.mpr (Fact.out : p.Prime).pos).ne')]
        _ = (m + 1 : ℝ) := by simp
    · intro d₁ _ d₂ _ hne
      change Disjoint (MonicPoly p d₁) (MonicPoly p d₂)
      rw [Finset.disjoint_left]
      intro f h1 h2
      exact hne ((mem_MonicPoly.mp h1).2.symm.trans (mem_MonicPoly.mp h2).2)
  rw [hsum_monic] at heuler
  have hprod_all_pos : 0 < ∏ I ∈ IrredLeAll p m, (1 - 1 / normP p I) := by
    apply Finset.prod_pos
    intro I hI
    have h2 := two_le_normP_of_pos_deg (mem_IrredLeAll.mp hI).2.1
    have : 1 / normP p I ≤ 1 / 2 := by rw [div_le_div_iff₀ (normP_pos I) (by norm_num)]; linarith
    linarith
  have hinv_all : ∏ I ∈ IrredLeAll p m, (1 - 1 / normP p I) ≤ 1 / (m + 1 : ℝ) := by
    rw [one_div, ← inv_inv (∏ I ∈ IrredLeAll p m, (1 - 1 / normP p I))]
    exact inv_anti₀ (show (0 : ℝ) < (m : ℝ) + 1 by positivity) heuler
  -- Relate IrredLeAll p m and IrredLe p m (they differ only by X when m ≥ 1)
  by_cases hm : m = 0
  · subst hm
    have : IrredLe p 0 = ∅ := by
      ext f; simp only [mem_IrredLe, Finset.notMem_empty, iff_false]; omega
    rw [this]; norm_num
  · have hX_mem : (X : (ZMod p)[X]) ∈ IrredLeAll p m := by
      rw [mem_IrredLeAll]
      exact ⟨monic_X, by simp, by rw [Polynomial.natDegree_X]; exact Nat.one_le_iff_ne_zero.mpr hm, irreducible_X⟩
    have hX_not : (X : (ZMod p)[X]) ∉ IrredLe p m := by
      rw [mem_IrredLe]; simp
    have hins : IrredLeAll p m = insert (X : (ZMod p)[X]) (IrredLe p m) := by
      ext f
      simp only [Finset.mem_insert, mem_IrredLe]
      constructor
      · intro hf
        by_cases hc0 : f.coeff 0 = 0
        · left
          rcases mem_IrredLeAll.mp hf with ⟨hfm, _, _, hfi⟩
          by_contra hne
          exact (irred_ne_X_iff_coeff_zero_ne hfm hfi).mp hne hc0
        · right
          rcases mem_IrredLeAll.mp hf with ⟨hfm, h1, h2, hfi⟩
          exact ⟨hfm, h1, h2, hfi, hc0⟩
      · rintro (rfl | ⟨hfm, h1, h2, hfi, _⟩)
        · exact hX_mem
        · exact mem_IrredLeAll.mpr ⟨hfm, h1, h2, hfi⟩
    rw [hins, Finset.prod_insert hX_not] at hinv_all
    have hX_factor : (1 / 2 : ℝ) ≤ 1 - 1 / normP p (X : (ZMod p)[X]) := by
      have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast (Fact.out : p.Prime).two_le
      have hnormX : normP p (X : (ZMod p)[X]) = p := by simp [normP]
      rw [hnormX]
      have : 1 / (p : ℝ) ≤ 1 / 2 := one_div_le_one_div_of_le (by norm_num) hp2
      linarith
    have hprod_nn : 0 ≤ ∏ I ∈ IrredLe p m, (1 - 1 / normP p I) := by
      apply Finset.prod_nonneg
      intro I hI
      have h2 := two_le_normP_of_pos_deg (mem_IrredLe.mp hI).2.1
      have : 1 / normP p I ≤ 1 / 2 := by rw [div_le_div_iff₀ (normP_pos I) (by norm_num)]; linarith
      linarith
    have hmul : (1 / 2 : ℝ) * ∏ I ∈ IrredLe p m, (1 - 1 / normP p I) ≤ 1 / (m + 1 : ℝ) :=
      (mul_le_mul_of_nonneg_right hX_factor hprod_nn).trans hinv_all
    have h2 : 2 / (m + 1 : ℝ) = 2 * (1 / (m + 1 : ℝ)) := by ring
    linarith

/-- Lower bound on `L(m) = ∑_{I ∈ IrredLe p m} 1 / ‖I‖_p` derived directly from Lemma 8.3! -/
lemma log_sub_le_sum_inv_normP_IrredLe (p m : ℕ) [Fact p.Prime] :
    Real.log (m + 1 : ℝ) - Real.log 2 - 2 ≤ ∑ I ∈ IrredLe p m, 1 / normP p I := by
  have hprod := prod_one_sub_inv_normP_le p m
  have hprod_pos : 0 < ∏ I ∈ IrredLe p m, (1 - 1 / normP p I) := by
    apply Finset.prod_pos
    intro I hI
    have h2 := two_le_normP_of_pos_deg (mem_IrredLe.mp hI).2.1
    have : 1 / normP p I ≤ 1 / 2 := by rw [div_le_div_iff₀ (normP_pos I) (by norm_num)]; linarith
    linarith
  have hlog_le := Real.log_le_log hprod_pos hprod
  rw [Real.log_prod (fun I hI => by
        have h2 := two_le_normP_of_pos_deg (mem_IrredLe.mp hI).2.1
        have : 1 / normP p I ≤ 1 / 2 := by rw [div_le_div_iff₀ (normP_pos I) (by norm_num)]; linarith
        linarith),
      Real.log_div (by norm_num) (by positivity)] at hlog_le
  -- For each x ∈ [0, 1/2], -log(1 - x) ≤ x + 2 x^2 (in fact x / (1 - x) ≤ x + 2 x^2)
  have hneg_log : ∀ I ∈ IrredLe p m,
      -Real.log (1 - 1 / normP p I) ≤ 1 / normP p I + 2 * (1 / (normP p I) ^ 2) := by
    intro I hI
    set x := 1 / normP p I
    have hx0 : 0 ≤ x := div_nonneg zero_le_one (normP_nonneg I)
    have hx1 : x ≤ 1 / 2 := by
      have h2 := two_le_normP_of_pos_deg (mem_IrredLe.mp hI).2.1
      rw [div_le_div_iff₀ (normP_pos I) (by norm_num)]; linarith
    have h1x : 0 < 1 - x := by linarith
    have hlog1 : -Real.log (1 - x) = Real.log (1 / (1 - x)) := by
      rw [Real.log_div one_ne_zero h1x.ne', Real.log_one, zero_sub]
    have hlog2 : Real.log (1 / (1 - x)) ≤ 1 / (1 - x) - 1 :=
      Real.log_le_sub_one_of_pos (div_pos one_pos h1x)
    have halg : 1 / (1 - x) - 1 ≤ x + 2 * x ^ 2 := by
      have h1 : 1 / (1 - x) - 1 = x / (1 - x) := by field_simp; ring
      rw [h1, div_le_iff₀ h1x]
      nlinarith
    have hxsq : x ^ 2 = 1 / (normP p I) ^ 2 := by simp [x]
    linarith
  have hsum_neg : -(∑ I ∈ IrredLe p m, Real.log (1 - 1 / normP p I)) ≤
      (∑ I ∈ IrredLe p m, 1 / normP p I) + 2 * (∑ I ∈ IrredLe p m, 1 / (normP p I) ^ 2) := by
    rw [← Finset.sum_neg_distrib, Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_le_sum hneg_log
  have hsq := sum_inv_normP_sq_IrredLe_le p m
  linarith



/-
# Section 3: Weighted Euler Products, Lemma 9.1, Lemma 9.2(b) (`ω` and `τ`), and Lemma 9.3
-/



/- Section 3.1: General Weighted Finite Euler Product Engine -/

lemma sum_weighted_smooth_le_euler_prod {p : ℕ} [Fact p.Prime] (I : Finset (ZMod p)[X])
    (hI : ∀ f ∈ I, f.Monic ∧ Irreducible f ∧ 1 ≤ f.natDegree)
    (S : Finset (ZMod p)[X])
    (hS : ∀ B ∈ S, B.Monic ∧ ∀ f ∈ UniqueFactorizationMonoid.normalizedFactors B, f ∈ I)
    (w_pp : (ZMod p)[X] → ℕ → ℝ)
    (_hw0 : ∀ f ∈ I, w_pp f 0 = 1)
    (hw_nn : ∀ f ∈ I, ∀ k : ℕ, 0 ≤ w_pp f k)
    (U : (ZMod p)[X] → ℝ)
    (hU : ∀ f ∈ I, ∀ N : ℕ, ∑ k ∈ Finset.range (N + 1), w_pp f k ≤ U f) :
    ∑ B ∈ S, ∏ f ∈ I, w_pp f ((UniqueFactorizationMonoid.normalizedFactors B).count f) ≤
      ∏ f ∈ I, U f := by
  let N := S.sup Polynomial.natDegree
  have hprod_le : ∏ f ∈ I, ∑ k ∈ Finset.range (N + 1), w_pp f k ≤ ∏ f ∈ I, U f :=
    Finset.prod_le_prod
      (fun f hf => Finset.sum_nonneg (fun k _ => hw_nn f hf k))
      (fun f hf => hU f hf N)
  refine le_trans ?_ hprod_le
  rw [← Finset.prod_coe_sort I,
    Finset.prod_univ_sum (fun _ : I => Finset.range (N + 1)) (fun f k => w_pp f.1 k)]
  let box : Finset ((f : I) → ℕ) := Fintype.piFinset (fun _ : I => Finset.range (N + 1))
  let toPoly : ((f : I) → ℕ) → (ZMod p)[X] := fun e => ∏ f : I, f.1 ^ (e f)
  have hnf_exp : ∀ e : (f : I) → ℕ,
      UniqueFactorizationMonoid.normalizedFactors (toPoly e) =
        ∑ f : I, Multiset.replicate (e f) f.1 := by
    intro e
    have h1 : toPoly e = (∑ f : I, Multiset.replicate (e f) f.1).prod := by
      rw [Multiset.prod_sum]; exact Finset.prod_congr rfl (fun f _ => by simp)
    rw [h1]
    apply normalizedFactors_of_monic_prod
    intro J hJ
    rcases Multiset.mem_sum.mp hJ with ⟨f, _, hJf⟩
    rw [Multiset.eq_of_mem_replicate hJf]
    exact ⟨(hI f.1 f.2).1, (hI f.1 f.2).2.1⟩
  have hcnt_exp : ∀ (e : (f : I) → ℕ) (f : I),
      (UniqueFactorizationMonoid.normalizedFactors (toPoly e)).count f.1 = e f := by
    intro e f
    rw [hnf_exp e, Multiset.count_sum']
    rw [Finset.sum_eq_single f]
    · simp
    · intro g _ hne
      rw [Multiset.count_replicate, if_neg (fun h => hne (Subtype.ext h))]
    · intro h; exact absurd (Finset.mem_univ _) h
  have hinj : Function.Injective toPoly := by
    intro e₁ e₂ hEq
    funext f
    have := congr_arg (fun g => (UniqueFactorizationMonoid.normalizedFactors g).count f.1) hEq
    rwa [hcnt_exp e₁ f, hcnt_exp e₂ f] at this
  have hsub : S ⊆ box.image toPoly := by
    intro B hB
    rcases hS B hB with ⟨hBm, hBfac⟩
    let e : (f : I) → ℕ := fun f => (UniqueFactorizationMonoid.normalizedFactors B).count f.1
    refine Finset.mem_image.mpr ⟨e, ?_, ?_⟩
    · rw [Fintype.mem_piFinset]
      intro f
      rw [Finset.mem_range, Nat.lt_succ_iff]
      have hcnt_le : e f ≤ B.natDegree := by
        have hpow_dvd : f.1 ^ (e f) ∣ B := by
          rw [← normalizedFactors_prod_of_monic hBm]
          have hrep : Multiset.replicate (e f) f.1 ≤ UniqueFactorizationMonoid.normalizedFactors B :=
            Multiset.le_iff_count.mpr (fun J => by
              by_cases hJ : J = f.1
              · subst hJ; simp [e]
              · rw [Multiset.count_replicate, if_neg (Ne.symm hJ)]; exact Nat.zero_le _)
          simpa using Multiset.prod_dvd_prod_of_le hrep
        have hdeg := Polynomial.natDegree_le_of_dvd hpow_dvd hBm.ne_zero
        rw [Polynomial.natDegree_pow] at hdeg
        have hfd1 := (hI f.1 f.2).2.2
        nlinarith
      exact hcnt_le.trans (Finset.le_sup (f := Polynomial.natDegree) hB)
    · have h1 : toPoly e = (∑ f : I, Multiset.replicate (e f) f.1).prod := by
        rw [Multiset.prod_sum]; exact Finset.prod_congr rfl (fun f _ => by simp)
      rw [h1]
      have hms : ∑ f : I, Multiset.replicate (e f) f.1 = UniqueFactorizationMonoid.normalizedFactors B := by
        ext J
        rw [Multiset.count_sum']
        by_cases hJ : J ∈ I
        · rw [Finset.sum_eq_single ⟨J, hJ⟩]
          · simp [e]
          · intro f _ hne
            rw [Multiset.count_replicate, if_neg (fun h => hne (Subtype.ext h))]
          · intro h; exact absurd (Finset.mem_univ _) h
        · have h0 : (UniqueFactorizationMonoid.normalizedFactors B).count J = 0 :=
            Multiset.count_eq_zero.mpr (fun hmem => hJ (hBfac J hmem))
          rw [h0]
          apply Finset.sum_eq_zero
          intro f _
          rw [Multiset.count_replicate, if_neg (fun (h : f.1 = J) => hJ (h ▸ f.2))]
      rw [hms, normalizedFactors_prod_of_monic hBm]
  have hwt_nn : ∀ B : (ZMod p)[X],
      0 ≤ ∏ f ∈ I, w_pp f ((UniqueFactorizationMonoid.normalizedFactors B).count f) := fun B =>
    Finset.prod_nonneg (fun f hf => hw_nn f hf _)
  calc ∑ B ∈ S, ∏ f ∈ I, w_pp f ((UniqueFactorizationMonoid.normalizedFactors B).count f)
      ≤ ∑ B ∈ box.image toPoly, ∏ f ∈ I, w_pp f ((UniqueFactorizationMonoid.normalizedFactors B).count f) :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub (fun B _ _ => hwt_nn B)
    _ = ∑ e ∈ box, ∏ f ∈ I, w_pp f ((UniqueFactorizationMonoid.normalizedFactors (toPoly e)).count f) :=
        Finset.sum_image (fun e₁ _ e₂ _ h => hinj h)
    _ = ∑ e ∈ box, ∏ f : I, w_pp f.1 (e f) := by
        apply Finset.sum_congr rfl
        intro e _
        rw [← Finset.prod_coe_sort I]
        exact Finset.prod_congr rfl (fun f _ => by rw [hcnt_exp e f])

lemma mem_IrredLe_of_isSmooth {p m : ℕ} [Fact p.Prime] {B f : (ZMod p)[X]}
    (hB : IsSmooth m B) (hf : f ∈ UniqueFactorizationMonoid.normalizedFactors B) :
    f ∈ IrredLe p m := by
  have hfm := monic_of_mem_normalizedFactors hf
  have hfi := UniqueFactorizationMonoid.irreducible_of_normalized_factor f hf
  have hfd1 : 1 ≤ f.natDegree := Nat.one_le_iff_ne_zero.mpr fun h0 => by
    have hunit : IsUnit f := by
      rw [Polynomial.isUnit_iff_degree_eq_zero]
      exact (Polynomial.degree_eq_natDegree hfi.ne_zero).trans (by simp [h0])
    exact hfi.not_isUnit hunit
  exact mem_IrredLe.mpr ⟨hfm, hfd1, (hB.2 f hf).2, hfi, (hB.2 f hf).1⟩

lemma natDegree_eq_sum_count_of_isSmooth {p m : ℕ} [Fact p.Prime] {B : (ZMod p)[X]}
    (hB : IsSmooth m B) :
    B.natDegree = ∑ f ∈ IrredLe p m,
      (UniqueFactorizationMonoid.normalizedFactors B).count f * f.natDegree := by
  have hprod : B = ∏ f ∈ IrredLe p m, f ^ ((UniqueFactorizationMonoid.normalizedFactors B).count f) := by
    conv_lhs => rw [← normalizedFactors_prod_of_monic hB.1]
    have h1 : ∏ f ∈ IrredLe p m, f ^ ((UniqueFactorizationMonoid.normalizedFactors B).count f) =
        (∑ f ∈ IrredLe p m, Multiset.replicate ((UniqueFactorizationMonoid.normalizedFactors B).count f) f).prod := by
      rw [Multiset.prod_sum]; exact Finset.prod_congr rfl (fun f _ => by simp)
    rw [h1]
    congr 1
    ext J
    rw [Multiset.count_sum']
    by_cases hJ : J ∈ IrredLe p m
    · rw [Finset.sum_eq_single J]
      · simp
      · intro f _ hne; rw [Multiset.count_replicate, if_neg hne]
      · intro h; exact absurd hJ h
    · have h0 : (UniqueFactorizationMonoid.normalizedFactors B).count J = 0 :=
        Multiset.count_eq_zero.mpr (fun hmem => hJ (mem_IrredLe_of_isSmooth hB hmem))
      rw [h0]
      symm
      apply Finset.sum_eq_zero
      intro f hf
      rw [Multiset.count_replicate, if_neg (fun (h : f = J) => hJ (h ▸ hf))]
  conv_lhs => rw [hprod]
  rw [Polynomial.natDegree_prod _ _ (fun f hf => pow_ne_zero _ (mem_IrredLe.mp hf).1.ne_zero)]
  apply Finset.sum_congr rfl
  intro f _
  rw [Polynomial.natDegree_pow]

/- Section 3.2: Lemma 9.1 (Smooth-Part Degree Tail) -/

/-- If `deg(S) > K` for an `m`-smooth monic `S`, there exists an `m`-smooth monic divisor `D ∣ S`
with `K < D.natDegree + m` and `D.natDegree ≤ K`. -/
lemma exists_smooth_divisor_near {p m K : ℕ} [Fact p.Prime] {S : (ZMod p)[X]}
    (hS : IsSmooth m S) (hdeg : K < S.natDegree) :
    ∃ D : (ZMod p)[X], IsSmooth m D ∧ D ∣ S ∧ K < D.natDegree + m ∧ D.natDegree ≤ K := by
  let cands := (monicDivisors S).filter (fun D => D.natDegree ≤ K)
  have h1_mem : (1 : (ZMod p)[X]) ∈ cands := by
    rw [Finset.mem_filter, mem_monicDivisors hS.1]
    exact ⟨⟨monic_one, one_dvd S⟩, by simp⟩
  have hne : cands.Nonempty := ⟨1, h1_mem⟩
  obtain ⟨D, hDmem, hDmax⟩ := Finset.exists_max_image cands Polynomial.natDegree hne
  rcases Finset.mem_filter.mp hDmem with ⟨hDdiv, hDle⟩
  rcases (mem_monicDivisors hS.1).mp hDdiv with ⟨hDm, ⟨Q, hQ⟩⟩
  have hQne : Q ≠ 0 := right_ne_zero_of_mul (hQ ▸ hS.1.ne_zero)
  have hQm : Q.Monic := by
    have hlc := hS.1.leadingCoeff
    rw [hQ, Polynomial.leadingCoeff_mul, hDm.leadingCoeff, one_mul] at hlc
    exact hlc
  have hQdeg_pos : 0 < Q.natDegree := by
    have hSdeg : S.natDegree = D.natDegree + Q.natDegree := by
      rw [hQ, Polynomial.natDegree_mul hDm.ne_zero hQne]
    omega
  have hQ_nf_ne : UniqueFactorizationMonoid.normalizedFactors Q ≠ 0 := by
    intro h0
    have hQ1 : Q = 1 := by
      have := normalizedFactors_prod_of_monic hQm
      rw [h0, Multiset.prod_zero] at this
      exact this.symm
    rw [hQ1] at hQdeg_pos; simp at hQdeg_pos
  obtain ⟨I, hI⟩ := Multiset.exists_mem_of_ne_zero hQ_nf_ne
  have hI_S : I ∈ UniqueFactorizationMonoid.normalizedFactors S := by
    rw [hQ, normalizedFactors_mul_of_monic hDm hQm]
    exact Multiset.mem_add.mpr (Or.inr hI)
  have hIm := monic_of_mem_normalizedFactors hI
  have hIdeg_le : I.natDegree ≤ m := (hS.2 I hI_S).2
  have hID_dvd : D * I ∣ S := by
    rw [hQ]
    exact mul_dvd_mul_left D (UniqueFactorizationMonoid.dvd_of_mem_normalizedFactors hI)
  have hID_gt : K < (D * I).natDegree := by
    by_contra hle
    push Not at hle
    have hID_mem : D * I ∈ cands := by
      rw [Finset.mem_filter, mem_monicDivisors hS.1]
      exact ⟨⟨hDm.mul hIm, hID_dvd⟩, hle⟩
    have hmax := hDmax (D * I) hID_mem
    rw [Polynomial.natDegree_mul hDm.ne_zero hIm.ne_zero] at hmax
    have hIdeg_pos : 1 ≤ I.natDegree := (mem_IrredLe.mp (mem_IrredLe_of_isSmooth hS hI_S)).2.1
    omega
  have hD_smooth : IsSmooth m D := by
    refine ⟨hDm, fun f hf => hS.2 f ?_⟩
    rw [hQ, normalizedFactors_mul_of_monic hDm hQm]
    exact Multiset.mem_add.mpr (Or.inl hf)
  rw [Polynomial.natDegree_mul hDm.ne_zero hIm.ne_zero] at hID_gt
  exact ⟨D, hD_smooth, ⟨Q, hQ⟩, by omega, hDle⟩

/-- Lemma 9.1: For `C ≥ 1`, `4 C ≤ m`, `u ≥ 2`,
`P(deg(smoothPart m A_p) > u * m) ≤ exp(e^C + C + 23) * m * exp(-C * u) + deltaP4 M n ⌊u * m⌋₊`. -/
lemma prob_deg_smoothPart_gt_le {M n m : ℕ} (i₀ : Fin 4) {C u : ℝ}
    (hC : 1 ≤ C) (hmC : 4 * C ≤ (m : ℝ)) (hu : 2 ≤ u) :
    prob M n (fun a => u * (m : ℝ) < ((smoothPart m (A_mod (p4 i₀) a)).natDegree : ℝ)) ≤
      Real.exp (Real.exp C + C + 23) * (m : ℝ) * Real.exp (-C * u) +
        deltaP4 M n ⌊u * (m : ℝ)⌋₊ := by
  set p := p4 i₀
  set K := ⌊u * (m : ℝ)⌋₊
  have hm_pos : 1 ≤ m := by
    have : (4 : ℝ) ≤ m := by linarith
    exact_mod_cast (show (1 : ℝ) ≤ m by linarith)
  have hm_rpos : (0 : ℝ) < m := Nat.cast_pos.mpr hm_pos
  set S := (MonicPolyLe p K).filter (fun D => IsSmooth m D ∧ (u - 1) * (m : ℝ) < (D.natDegree : ℝ))
  -- Step 1: Union bound over D ∈ S
  have hsub_ev : ∀ a ∈ sampleSpace M n,
      u * (m : ℝ) < ((smoothPart m (A_mod p a)).natDegree : ℝ) →
      ∃ D ∈ S, D ∣ A_mod p a := by
    intro a _ hgt
    have hKlt : K < (smoothPart m (A_mod p a)).natDegree := by
      have hKle : (K : ℝ) ≤ u * (m : ℝ) := Nat.floor_le (by positivity)
      exact_mod_cast lt_of_le_of_lt hKle hgt
    obtain ⟨D, hDs, hDdvd, hDnear, hDle⟩ :=
      exists_smooth_divisor_near (isSmooth_smoothPart m (A_mod p a)) hKlt
    have hD_dvd_A : D ∣ A_mod p a := by
      calc D ∣ smoothPart m (A_mod p a) := hDdvd
        _ ∣ A_mod p a := by
            have hmul := smoothPart_mul_roughPart m (A_mod_monic p a)
            exact ⟨roughPart m (A_mod p a), hmul.symm⟩
    have hDgt : (u - 1) * (m : ℝ) < (D.natDegree : ℝ) := by
      have h1 : u * (m : ℝ) < (K : ℝ) + 1 := Nat.lt_floor_add_one _
      have h2 : (K : ℝ) + 1 ≤ (D.natDegree : ℝ) + (m : ℝ) := by exact_mod_cast hDnear
      linarith
    exact ⟨D, Finset.mem_filter.mpr ⟨mem_MonicPolyLe.mpr ⟨hDs.1, hDle⟩, hDs, hDgt⟩, hD_dvd_A⟩
  have hunion : prob M n (fun a => u * (m : ℝ) < ((smoothPart m (A_mod p a)).natDegree : ℝ)) ≤
      ∑ D ∈ S, prob M n (fun a => D ∣ A_mod p a) :=
    (prob_mono M n hsub_ev).trans (prob_bUnion_le M n S (fun D a => D ∣ A_mod p a))
  -- Step 2: Replace prob(D ∣ A) by 1/normP p D + error ≤ deltaP4
  have herr_split : ∑ D ∈ S, prob M n (fun a => D ∣ A_mod p a) ≤
      (∑ D ∈ S, 1 / normP p D) + deltaP4 M n K := by
    have htri : ∑ D ∈ S, prob M n (fun a => D ∣ A_mod p a) ≤
        (∑ D ∈ S, 1 / normP p D) +
        ∑ D ∈ S, |prob M n (fun a => D ∣ A_mod p a) - 1 / normP p D| := by
      rw [← Finset.sum_add_distrib]
      apply Finset.sum_le_sum
      intro D _
      linarith [le_abs_self (prob M n (fun a => D ∣ A_mod p a) - 1 / normP p D)]
    have hS_ok : ∀ D ∈ S, D.Monic ∧ D.natDegree ≤ K ∧ D.coeff 0 ≠ 0 := by
      intro D hD
      rcases Finset.mem_filter.mp hD with ⟨hDM, hDs, _⟩
      exact ⟨hDs.1, (mem_MonicPolyLe.mp hDM).2, coeff_zero_ne_of_isSmooth hDs⟩
    linarith [sum_abs_prob_sub_inv_norm_single_le_deltaP4 M n K i₀ S hS_ok]
  -- Step 3: Rankin's trick on ∑ D ∈ S, 1 / normP p D
  have hrankin : ∑ D ∈ S, 1 / normP p D ≤
      Real.exp (-C * (u - 1)) * ∑ D ∈ S, Real.exp (C * (D.natDegree : ℝ) / (m : ℝ)) / normP p D := by
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro D hD
    have hDgt : (u - 1) * (m : ℝ) < (D.natDegree : ℝ) := (Finset.mem_filter.mp hD).2.2
    have hexp_ge : 1 ≤ Real.exp (-C * (u - 1)) * Real.exp (C * (D.natDegree : ℝ) / (m : ℝ)) := by
      rw [← Real.exp_add, Real.one_le_exp_iff]
      have hdiv : u - 1 < (D.natDegree : ℝ) / (m : ℝ) := (lt_div_iff₀ hm_rpos).mpr hDgt
      have hmul_div : C * (D.natDegree : ℝ) / (m : ℝ) = C * ((D.natDegree : ℝ) / (m : ℝ)) := mul_div_assoc _ _ _
      nlinarith
    have hmul := mul_le_mul_of_nonneg_right hexp_ge (div_nonneg zero_le_one (normP_nonneg D))
    have hrew : Real.exp (-C * (u - 1)) * Real.exp (C * (D.natDegree : ℝ) / (m : ℝ)) * (1 / normP p D) =
        Real.exp (-C * (u - 1)) * (Real.exp (C * (D.natDegree : ℝ) / (m : ℝ)) / normP p D) := by ring
    linarith
  -- Step 4: Euler product via sum_weighted_smooth_le_euler_prod
  let w_pp : (ZMod p)[X] → ℕ → ℝ := fun f k =>
    (Real.exp (C * (f.natDegree : ℝ) / (m : ℝ)) / normP p f) ^ k
  have hratio_lt : ∀ f ∈ IrredLe p m,
      Real.exp (C * (f.natDegree : ℝ) / (m : ℝ)) / normP p f ≤ (3 / 4 : ℝ) := by
    intro f hf
    have hd1 : 1 ≤ f.natDegree := (mem_IrredLe.mp hf).2.1
    have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast (Fact.out : p.Prime).two_le
    have hbase : Real.exp (C / (m : ℝ)) / (p : ℝ) ≤ 3 / 4 := by
      have hcm : C / (m : ℝ) ≤ 1 / 4 := by rw [div_le_iff₀ hm_rpos]; linarith
      have hexp14 : Real.exp (C / (m : ℝ)) ≤ Real.exp (1 / 4 : ℝ) := Real.exp_le_exp.mpr hcm
      -- e^(1/4) < 3/2 since e < 3 < (3/2)^4 = 81/16 = 5.0625
      have hexp_lt : Real.exp (1 / 4 : ℝ) ≤ 3 / 2 := by
        have h4 : (Real.exp (1 / 4 : ℝ)) ^ 4 = Real.exp 1 := by
          rw [← Real.exp_nat_mul]; norm_num
        have he3 : Real.exp 1 < 3 := lt_trans Real.exp_one_lt_d9 (by norm_num)
        nlinarith [Real.exp_pos (1 / 4 : ℝ), sq_nonneg ((Real.exp (1 / 4 : ℝ)) ^ 2 - 9 / 4)]
      calc Real.exp (C / (m : ℝ)) / (p : ℝ)
          ≤ (3 / 2) / 2 := div_le_div₀ (by norm_num) (hexp14.trans hexp_lt) (by norm_num) hp2
        _ = 3 / 4 := by norm_num
    have hpow_eq : Real.exp (C * (f.natDegree : ℝ) / (m : ℝ)) / normP p f =
        (Real.exp (C / (m : ℝ)) / (p : ℝ)) ^ f.natDegree := by
      rw [div_pow, ← Real.exp_nat_mul, normP]; congr 2; ring
    rw [hpow_eq]
    calc (Real.exp (C / (m : ℝ)) / (p : ℝ)) ^ f.natDegree
        ≤ (3 / 4 : ℝ) ^ f.natDegree := pow_le_pow_left₀ (by positivity) hbase _
      _ ≤ (3 / 4 : ℝ) ^ 1 := pow_le_pow_of_le_one (by norm_num) (by norm_num) hd1
      _ = 3 / 4 := pow_one _
  let U : (ZMod p)[X] → ℝ := fun f => (1 - Real.exp (C * (f.natDegree : ℝ) / (m : ℝ)) / normP p f)⁻¹
  have heuler := sum_weighted_smooth_le_euler_prod (IrredLe p m)
    (fun f hf => ⟨(mem_IrredLe.mp hf).1, (mem_IrredLe.mp hf).2.2.2.1, (mem_IrredLe.mp hf).2.1⟩)
    S (fun D hD => ⟨(Finset.mem_filter.mp hD).2.1.1, fun f hf => mem_IrredLe_of_isSmooth (Finset.mem_filter.mp hD).2.1 hf⟩)
    w_pp (fun _ _ => pow_zero _) (fun f _ k => pow_nonneg (div_nonneg (Real.exp_pos _).le (normP_nonneg f)) k)
    U (fun f hf N => by
      have hx1 : Real.exp (C * (f.natDegree : ℝ) / (m : ℝ)) / normP p f < 1 :=
        lt_of_le_of_lt (hratio_lt f hf) (by norm_num)
      dsimp only [w_pp, U]
      rw [geom_sum_eq hx1.ne, inv_eq_one_div]
      have hsub_pos : 0 < 1 - Real.exp (C * (f.natDegree : ℝ) / (m : ℝ)) / normP p f := by linarith
      have hrew : ((Real.exp (C * (f.natDegree : ℝ) / (m : ℝ)) / normP p f) ^ (N + 1) - 1) /
          (Real.exp (C * (f.natDegree : ℝ) / (m : ℝ)) / normP p f - 1) =
          (1 - (Real.exp (C * (f.natDegree : ℝ) / (m : ℝ)) / normP p f) ^ (N + 1)) /
          (1 - Real.exp (C * (f.natDegree : ℝ) / (m : ℝ)) / normP p f) := by
        rw [← neg_div_neg_eq]; congr 1 <;> ring
      rw [hrew]
      have hpow_nn : 0 ≤ (Real.exp (C * (f.natDegree : ℝ) / (m : ℝ)) / normP p f) ^ (N + 1) :=
        pow_nonneg (div_nonneg (Real.exp_pos _).le (normP_nonneg f)) (N + 1)
      exact div_le_div_of_nonneg_right (by linarith) hsub_pos.le)
  have hwt_eq : ∑ D ∈ S, Real.exp (C * (D.natDegree : ℝ) / (m : ℝ)) / normP p D =
      ∑ D ∈ S, ∏ f ∈ IrredLe p m, w_pp f ((UniqueFactorizationMonoid.normalizedFactors D).count f) := by
    apply Finset.sum_congr rfl
    intro D hD
    have hDs : IsSmooth m D := (Finset.mem_filter.mp hD).2.1
    have hdeg_eq := natDegree_eq_sum_count_of_isSmooth hDs
    have hnum : Real.exp (C * (D.natDegree : ℝ) / (m : ℝ)) =
        ∏ f ∈ IrredLe p m, (Real.exp (C * (f.natDegree : ℝ) / (m : ℝ))) ^
          ((UniqueFactorizationMonoid.normalizedFactors D).count f) := by
      rw [hdeg_eq, Nat.cast_sum, Finset.mul_sum, Finset.sum_div, Real.exp_sum]
      apply Finset.prod_congr rfl
      intro f _
      rw [← Real.exp_nat_mul]; congr 1; push_cast; ring
    have hden : normP p D =
        ∏ f ∈ IrredLe p m, (normP p f) ^ ((UniqueFactorizationMonoid.normalizedFactors D).count f) := by
      rw [normP, hdeg_eq, ← Finset.prod_pow_eq_pow_sum]
      apply Finset.prod_congr rfl
      intro f _
      rw [normP, ← pow_mul, mul_comm]
    rw [hnum, hden, ← Finset.prod_div_distrib]
    exact Finset.prod_congr rfl (fun f _ => (div_pow _ _ _).symm)
  -- Step 5: Bound ∏ f ∈ IrredLe p m, U f ≤ exp(log m + e^C + 23) = m * exp(e^C + 23)
  have hU_bound : ∏ f ∈ IrredLe p m, U f ≤ Real.exp (Real.exp C + 23) * (m : ℝ) := by
    have hU_exp : ∀ f ∈ IrredLe p m,
        U f ≤ Real.exp (Real.exp (C * (f.natDegree : ℝ) / (m : ℝ)) / normP p f +
          4 * (Real.exp (C * (f.natDegree : ℝ) / (m : ℝ)) / normP p f) ^ 2) := by
      intro f hf
      set x := Real.exp (C * (f.natDegree : ℝ) / (m : ℝ)) / normP p f
      have hx0 : 0 ≤ x := div_nonneg (Real.exp_pos _).le (normP_nonneg f)
      have hx34 : x ≤ 3 / 4 := hratio_lt f hf
      have h1x : 0 < 1 - x := by linarith
      have hinv : U f = 1 / (1 - x) := by simp [U, x, one_div]
      rw [hinv, ← Real.exp_log (div_pos one_pos h1x)]
      apply Real.exp_le_exp.mpr
      have hlog : Real.log (1 / (1 - x)) ≤ 1 / (1 - x) - 1 := Real.log_le_sub_one_of_pos (div_pos one_pos h1x)
      have halg : 1 / (1 - x) - 1 ≤ x + 4 * x ^ 2 := by
        have h1 : 1 / (1 - x) - 1 = x / (1 - x) := by field_simp; ring
        rw [h1, div_le_iff₀ h1x]
        nlinarith
      linarith
    have hprod_exp : ∏ f ∈ IrredLe p m, U f ≤
        Real.exp (∑ f ∈ IrredLe p m, Real.exp (C * (f.natDegree : ℝ) / (m : ℝ)) / normP p f +
          4 * ∑ f ∈ IrredLe p m, (Real.exp (C * (f.natDegree : ℝ) / (m : ℝ)) / normP p f) ^ 2) := by
      calc ∏ f ∈ IrredLe p m, U f
          ≤ ∏ f ∈ IrredLe p m, Real.exp (Real.exp (C * (f.natDegree : ℝ) / (m : ℝ)) / normP p f +
              4 * (Real.exp (C * (f.natDegree : ℝ) / (m : ℝ)) / normP p f) ^ 2) :=
            Finset.prod_le_prod (fun f hf => inv_nonneg.mpr (by linarith [hratio_lt f hf])) hU_exp
        _ = Real.exp (∑ f ∈ IrredLe p m, (Real.exp (C * (f.natDegree : ℝ) / (m : ℝ)) / normP p f +
              4 * (Real.exp (C * (f.natDegree : ℝ) / (m : ℝ)) / normP p f) ^ 2)) := (Real.exp_sum _ _).symm
        _ = _ := by rw [Finset.sum_add_distrib, Finset.mul_sum]
    -- First sum: ≤ log m + e^C
    have hsum1 : ∑ f ∈ IrredLe p m, Real.exp (C * (f.natDegree : ℝ) / (m : ℝ)) / normP p f ≤
        Real.log m + Real.exp C := by
      have hsub : IrredLe p m ⊆ IrredLeAll p m := Finset.filter_subset _ _
      calc ∑ f ∈ IrredLe p m, Real.exp (C * (f.natDegree : ℝ) / (m : ℝ)) / normP p f
          ≤ ∑ f ∈ IrredLeAll p m, Real.exp (C * (f.natDegree : ℝ) / (m : ℝ)) / normP p f :=
            Finset.sum_le_sum_of_subset_of_nonneg hsub (fun f _ _ => div_nonneg (Real.exp_pos _).le (normP_nonneg f))
        _ = ∑ d ∈ Finset.Icc 1 m, ∑ f ∈ IrredPoly p d, Real.exp (C * (d : ℝ) / (m : ℝ)) / normP p f := by
            rw [IrredLeAll, Finset.sum_biUnion]
            · apply Finset.sum_congr rfl; intro d _
              exact Finset.sum_congr rfl (fun f hf => by rw [(mem_IrredPoly.mp hf).2.1])
            · intro d₁ _ d₂ _ hne
              change Disjoint (IrredPoly p d₁) (IrredPoly p d₂)
              rw [Finset.disjoint_left]
              intro f h1 h2; exact hne ((mem_IrredPoly.mp h1).2.1.symm.trans (mem_IrredPoly.mp h2).2.1)
        _ ≤ ∑ d ∈ Finset.Icc 1 m, Real.exp (C * (d : ℝ) / (m : ℝ)) / (d : ℝ) := by
            apply Finset.sum_le_sum; intro d hd
            have h1 : ∑ f ∈ IrredPoly p d, Real.exp (C * (d : ℝ) / (m : ℝ)) / normP p f =
                Real.exp (C * (d : ℝ) / (m : ℝ)) * ∑ f ∈ IrredPoly p d, 1 / normP p f := by
              rw [Finset.mul_sum]; exact Finset.sum_congr rfl (fun f _ => by ring)
            rw [h1]
            have hmul := mul_le_mul_of_nonneg_left (sum_inv_normP_IrredPoly_le p d (Finset.mem_Icc.mp hd).1)
              (Real.exp_pos (C * (d : ℝ) / (m : ℝ))).le
            rwa [mul_one_div] at hmul
        _ ≤ ∑ d ∈ Finset.Icc 1 m, ((1 : ℝ) / (d : ℝ) + (Real.exp C - 1) / (m : ℝ)) := by
            apply Finset.sum_le_sum; intro d hd
            have hd1 : 1 ≤ d := (Finset.mem_Icc.mp hd).1
            have hdm : d ≤ m := (Finset.mem_Icc.mp hd).2
            have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr hd1
            have ht0 : 0 ≤ (d : ℝ) / (m : ℝ) := by positivity
            have ht1 : (d : ℝ) / (m : ℝ) ≤ 1 := (div_le_one hm_rpos).mpr (by exact_mod_cast hdm)
            -- By convexity of exp on [0, C]: exp(C * t) ≤ (1 - t) * 1 + t * exp(C) = 1 + (exp C - 1) * t
            have hconv := convexOn_exp.2 (Set.mem_univ (0 : ℝ)) (Set.mem_univ C)
              (show 0 ≤ 1 - (d : ℝ) / (m : ℝ) by linarith) ht0 (by ring)
            simp only [smul_eq_mul, mul_zero, zero_add, Real.exp_zero, mul_one] at hconv
            have harg : (d : ℝ) / (m : ℝ) * C = C * (d : ℝ) / (m : ℝ) := by ring
            rw [harg] at hconv
            have hdiv := div_le_div_of_nonneg_right hconv hd_pos.le
            have hrhs_eq : (1 - (d : ℝ) / (m : ℝ) + (d : ℝ) / (m : ℝ) * Real.exp C) / (d : ℝ) =
                1 / (d : ℝ) + (Real.exp C - 1) / (m : ℝ) := by field_simp; ring
            linarith
        _ = (∑ d ∈ Finset.Icc 1 m, (1 : ℝ) / (d : ℝ)) + (Real.exp C - 1) := by
            rw [Finset.sum_add_distrib, Finset.sum_const, Nat.card_Icc, Nat.add_sub_cancel, nsmul_eq_mul]
            field_simp
        _ ≤ (1 + Real.log m) + (Real.exp C - 1) := by linarith [harmonic_le_one_add_log m hm_pos]
        _ = Real.log m + Real.exp C := by ring
    -- Second sum: 4 * ∑ (exp(Cd/m) / normP)^2 ≤ 23
    have hsum2 : 4 * ∑ f ∈ IrredLe p m, (Real.exp (C * (f.natDegree : ℝ) / (m : ℝ)) / normP p f) ^ 2 ≤ 23 := by
      have hsub : IrredLe p m ⊆ IrredLeAll p m := Finset.filter_subset _ _
      have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast (Fact.out : p.Prime).two_le
      have hbase2 : Real.exp (2 * C / (m : ℝ)) / (p : ℝ) ≤ 17 / 20 := by
        have hcm : 2 * C / (m : ℝ) ≤ 1 / 2 := by rw [div_le_iff₀ hm_rpos]; linarith
        have hexp12 : Real.exp (2 * C / (m : ℝ)) ≤ Real.exp (1 / 2 : ℝ) := Real.exp_le_exp.mpr hcm
        -- e^(1/2) ≤ 17/10 since (17/10)^2 = 2.89 > 2.72 > e
        have hexp_lt : Real.exp (1 / 2 : ℝ) ≤ 17 / 10 := by
          have h2 : (Real.exp (1 / 2 : ℝ)) ^ 2 = Real.exp 1 := by rw [← Real.exp_nat_mul]; norm_num
          have he : Real.exp 1 < 2.72 := lt_trans Real.exp_one_lt_d9 (by norm_num)
          nlinarith [Real.exp_pos (1 / 2 : ℝ)]
        calc Real.exp (2 * C / (m : ℝ)) / (p : ℝ)
            ≤ (17 / 10) / 2 := div_le_div₀ (by norm_num) (hexp12.trans hexp_lt) (by norm_num) hp2
          _ = 17 / 20 := by norm_num
      have hsum_le : ∑ f ∈ IrredLe p m, (Real.exp (C * (f.natDegree : ℝ) / (m : ℝ)) / normP p f) ^ 2 ≤
          ∑ d ∈ Finset.Icc 1 m, (17 / 20 : ℝ) ^ d := by
        calc ∑ f ∈ IrredLe p m, (Real.exp (C * (f.natDegree : ℝ) / (m : ℝ)) / normP p f) ^ 2
            ≤ ∑ f ∈ IrredLeAll p m, (Real.exp (C * (f.natDegree : ℝ) / (m : ℝ)) / normP p f) ^ 2 :=
              Finset.sum_le_sum_of_subset_of_nonneg hsub (fun f _ _ => sq_nonneg _)
          _ = ∑ d ∈ Finset.Icc 1 m, ∑ f ∈ IrredPoly p d, (Real.exp (C * (d : ℝ) / (m : ℝ)) / normP p f) ^ 2 := by
              rw [IrredLeAll, Finset.sum_biUnion]
              · apply Finset.sum_congr rfl; intro d _
                exact Finset.sum_congr rfl (fun f hf => by rw [(mem_IrredPoly.mp hf).2.1])
              · intro d₁ _ d₂ _ hne
                change Disjoint (IrredPoly p d₁) (IrredPoly p d₂)
                rw [Finset.disjoint_left]
                intro f h1 h2; exact hne ((mem_IrredPoly.mp h1).2.1.symm.trans (mem_IrredPoly.mp h2).2.1)
          _ ≤ ∑ d ∈ Finset.Icc 1 m, (17 / 20 : ℝ) ^ d := by
              apply Finset.sum_le_sum; intro d hd
              have hd1 : 1 ≤ d := (Finset.mem_Icc.mp hd).1
              have hpd : (0 : ℝ) < (p : ℝ) ^ d := pow_pos (by linarith) d
              have h1 : ∑ f ∈ IrredPoly p d, (Real.exp (C * (d : ℝ) / (m : ℝ)) / normP p f) ^ 2 =
                  ((IrredPoly p d).card : ℝ) * ((Real.exp (C * (d : ℝ) / (m : ℝ))) ^ 2 / ((p : ℝ) ^ d) ^ 2) := by
                rw [← nsmul_eq_mul, ← Finset.sum_const]
                apply Finset.sum_congr rfl; intro f hf
                rw [div_pow, normP, (mem_IrredPoly.mp hf).2.1]
              rw [h1]
              have hc := card_IrredPoly_le p d hd1
              have hd_ge1 : (1 : ℝ) ≤ d := by exact_mod_cast hd1
              have hpow2 : (Real.exp (C * (d : ℝ) / (m : ℝ))) ^ 2 / (p : ℝ) ^ d =
                  (Real.exp (2 * C / (m : ℝ)) / (p : ℝ)) ^ d := by
                rw [div_pow, ← Real.exp_nat_mul, ← Real.exp_nat_mul]; congr 2; push_cast; ring
              calc ((IrredPoly p d).card : ℝ) * ((Real.exp (C * (d : ℝ) / (m : ℝ))) ^ 2 / ((p : ℝ) ^ d) ^ 2)
                  ≤ ((p : ℝ) ^ d / (d : ℝ)) * ((Real.exp (C * (d : ℝ) / (m : ℝ))) ^ 2 / ((p : ℝ) ^ d) ^ 2) := by gcongr
                _ = ((Real.exp (C * (d : ℝ) / (m : ℝ))) ^ 2 / (p : ℝ) ^ d) / (d : ℝ) := by field_simp
                _ ≤ ((Real.exp (C * (d : ℝ) / (m : ℝ))) ^ 2 / (p : ℝ) ^ d) / 1 := by gcongr
                _ = (Real.exp (2 * C / (m : ℝ)) / (p : ℝ)) ^ d := by rw [div_one, hpow2]
                _ ≤ (17 / 20 : ℝ) ^ d := pow_le_pow_left₀ (by positivity) hbase2 d
      have hgeom : ∑ d ∈ Finset.Icc 1 m, (17 / 20 : ℝ) ^ d ≤ 17 / 3 := by
        have hstep : ∀ k : ℕ, ∑ d ∈ Finset.Icc 1 k, (17 / 20 : ℝ) ^ d =
            (17 / 3 : ℝ) * (1 - (17 / 20 : ℝ) ^ k) := by
          intro k
          induction k with
          | zero => simp
          | succ k ih =>
            have hsp : Finset.Icc 1 (k + 1) = insert (k + 1) (Finset.Icc 1 k) := by
              ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
            rw [hsp, Finset.sum_insert (by simp), ih]; ring
        rw [hstep m]
        nlinarith [pow_nonneg (by norm_num : (0 : ℝ) ≤ 17 / 20) m]
      linarith
    calc ∏ f ∈ IrredLe p m, U f
        ≤ Real.exp (Real.log m + Real.exp C + 23) :=
          hprod_exp.trans (Real.exp_le_exp.mpr (by linarith))
      _ = Real.exp (Real.exp C + 23) * Real.exp (Real.log m) := by rw [← Real.exp_add]; congr 1; ring
      _ = Real.exp (Real.exp C + 23) * (m : ℝ) := by rw [Real.exp_log hm_rpos]
  -- Combine all steps
  have hmain : ∑ D ∈ S, 1 / normP p D ≤ Real.exp (Real.exp C + C + 23) * (m : ℝ) * Real.exp (-C * u) := by
    calc ∑ D ∈ S, 1 / normP p D
        ≤ Real.exp (-C * (u - 1)) * (Real.exp (Real.exp C + 23) * (m : ℝ)) := by
          rw [hwt_eq] at hrankin
          exact hrankin.trans (mul_le_mul_of_nonneg_left (heuler.trans hU_bound) (Real.exp_pos _).le)
      _ = Real.exp (Real.exp C + C + 23) * (m : ℝ) * Real.exp (-C * u) := by
          calc Real.exp (-C * (u - 1)) * (Real.exp (Real.exp C + 23) * (m : ℝ))
              = (Real.exp (-C * (u - 1)) * Real.exp (Real.exp C + 23)) * (m : ℝ) := by ring
            _ = (Real.exp (Real.exp C + C + 23) * Real.exp (-C * u)) * (m : ℝ) := by
                congr 1; rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring
            _ = Real.exp (Real.exp C + C + 23) * (m : ℝ) * Real.exp (-C * u) := by ring
  linarith

/- Section 3.3: Lemma 9.2(b) for `ω` (`t = 3`) -/

lemma mem_normalizedFactors_of_monic_dvd {p : ℕ} [Fact p.Prime] {f D : (ZMod p)[X]}
    (hfm : f.Monic) (hfi : Irreducible f) (hDm : D.Monic) (hdvd : f ∣ D) :
    f ∈ UniqueFactorizationMonoid.normalizedFactors D := by
  rcases hdvd with ⟨Q, hQ⟩
  have hQm : Q.Monic := by
    have hlc := hDm.leadingCoeff
    rw [hQ, Polynomial.leadingCoeff_mul, hfm.leadingCoeff, one_mul] at hlc
    exact hlc
  rw [hQ, normalizedFactors_mul_of_monic hfm hQm,
    UniqueFactorizationMonoid.normalizedFactors_irreducible hfi, hfm.normalize_eq_self]
  exact Multiset.mem_add.mpr (Or.inl (Multiset.mem_singleton_self f))

/-- Helper: counting representations `D = B * G` where `G` is a squarefree product of `≤ 2v`
irreducibles and `B` is monic: for a fixed `D`, at most `2 ^ (omegaP D)` pairs `(B, G)`. -/
lemma card_factorizations_squarefree_le {p : ℕ} [Fact p.Prime] (D : (ZMod p)[X]) (hD : D.Monic)
    (T : Finset ((ZMod p)[X] × Finset (ZMod p)[X]))
    (hT : ∀ x ∈ T, x.1.Monic ∧ (∀ f ∈ x.2, f.Monic ∧ Irreducible f) ∧ x.1 * (∏ f ∈ x.2, f) = D) :
    T.card ≤ 2 ^ omegaP D := by
  let S := (UniqueFactorizationMonoid.normalizedFactors D).toFinset
  have hmaps : ∀ x ∈ T, x.2 ∈ S.powerset := by
    intro x hx
    rcases hT x hx with ⟨hBm, hIr, hEq⟩
    rw [Finset.mem_powerset]
    intro f hf
    rw [Multiset.mem_toFinset]
    have hdvd : f ∣ D := by
      rw [← hEq]
      exact (Finset.dvd_prod_of_mem (fun g => g) hf).trans (dvd_mul_left _ _)
    exact mem_normalizedFactors_of_monic_dvd (hIr f hf).1 (hIr f hf).2 hD hdvd
  have hinj : ∀ x₁ ∈ T, ∀ x₂ ∈ T, x₁.2 = x₂.2 → x₁ = x₂ := by
    intro x₁ hx₁ x₂ hx₂ hEq2
    rcases hT x₁ hx₁ with ⟨_, hIr1, hEq1⟩
    rcases hT x₂ hx₂ with ⟨_, _, hEq2'⟩
    have hne : (∏ f ∈ x₁.2, f) ≠ 0 := Finset.prod_ne_zero_iff.mpr (fun f hf => (hIr1 f hf).1.ne_zero)
    have hB : x₁.1 = x₂.1 := mul_right_cancel₀ hne (hEq1.trans (hEq2 ▸ hEq2').symm)
    exact Prod.ext hB hEq2
  calc T.card ≤ S.powerset.card := Finset.card_le_card_of_injOn Prod.snd hmaps (fun x₁ hx₁ x₂ hx₂ h => hinj x₁ hx₁ x₂ hx₂ h)
    _ = 2 ^ omegaP D := by rw [Finset.card_powerset, omegaP]

/-- Helper for Lemma 9.2(b) (`ω`): remainder term bound. -/
lemma omega_rem_le {M n m K_deg K_tot : ℕ} (i₀ : Fin 4)
    (hm : 200 ≤ m)
    (hK : K_deg + 2 * ⌈(3 : ℝ) / 2 + 2 * Real.log ((max 11 (m / 24) : ℕ) : ℝ)⌉₊ * (m / 24) ≤ K_tot) :
    let p := p4 i₀
    let K := ⌈3 * (1 + Real.log m)⌉₊
    let cands (j : ℕ) : Finset ((ZMod p)[X] × (ZMod p)[X]) :=
      ((MonicPolyLe p K_deg).filter (fun B => IsSmooth j B ∧ omegaP B = K - 1)).product
        ((IrredPoly p j).filter (fun J => J.coeff 0 ≠ 0))
      |>.filter (fun BJ => (BJ.1 * BJ.2).natDegree ≤ K_deg)
    let v (j : ℕ) : ℕ := ⌈(3 : ℝ) / 2 + 2 * Real.log ((max 11 ((j - 1) / 24) : ℕ) : ℝ)⌉₊
    ∑ j ∈ Finset.Icc 1 m, ∑ BJ ∈ cands j,
        ∑ S ∈ (IrredLe p ((j - 1) / 24)).powerset.filter (fun S => S.card ≤ 2 * v j),
          |prob M n (fun a => BJ.1 * BJ.2 * (∏ f ∈ S, f) ∣ A_mod p a) - 1 / normP p (BJ.1 * BJ.2 * ∏ f ∈ S, f)| ≤
      ((2 * m : ℝ) ^ 8) * deltaP4 M n K_tot := by
  intro p K cands v
  have hm_pos : 1 ≤ m := by omega
  have hm_rpos : (0 : ℝ) < m := Nat.cast_pos.mpr hm_pos
  have hlogm_ge : (5 : ℝ) ≤ Real.log m := by
    have h200 : Real.exp 5 ≤ (m : ℝ) := by
      have he : Real.exp 1 < 2.72 := lt_trans Real.exp_one_lt_d9 (by norm_num)
      have h5 : Real.exp 5 = (Real.exp 1) ^ 5 := by rw [← Real.exp_nat_mul]; norm_num
      have hlt : (2.72 : ℝ) ^ 5 < 200 := by norm_num
      have hpow : (Real.exp 1) ^ 5 < (2.72 : ℝ) ^ 5 := pow_lt_pow_left₀ he (Real.exp_pos 1).le (by norm_num)
      have hm200 : (200 : ℝ) ≤ m := by exact_mod_cast hm
      linarith
    calc (5 : ℝ) = Real.log (Real.exp 5) := (Real.log_exp 5).symm
      _ ≤ Real.log m := Real.log_le_log (Real.exp_pos 5) h200
  have hK_ge1 : 1 ≤ K := Nat.one_le_iff_ne_zero.mpr fun h => by
    have hle : 3 * (1 + Real.log m) ≤ (K : ℝ) := Nat.le_ceil _
    rw [h, Nat.cast_zero] at hle; linarith
  -- For each fixed j ∈ Icc 1 m, group by D = BJ.1 * BJ.2 * ∏ f ∈ S, f
  have hRem_j : ∀ j ∈ Finset.Icc 1 m,
      ∑ BJ ∈ cands j, ∑ S ∈ (IrredLe p ((j - 1) / 24)).powerset.filter (fun S => S.card ≤ 2 * v j),
        |prob M n (fun a => BJ.1 * BJ.2 * (∏ f ∈ S, f) ∣ A_mod p a) - 1 / normP p (BJ.1 * BJ.2 * ∏ f ∈ S, f)| ≤
      ((2 * m : ℝ) ^ 7) * deltaP4 M n K_tot := by
    intro j hj
    have hjm : j ≤ m := (Finset.mem_Icc.mp hj).2
    let Pj := (cands j).product ((IrredLe p ((j - 1) / 24)).powerset.filter (fun S => S.card ≤ 2 * v j))
    let toD : ((ZMod p)[X] × (ZMod p)[X]) × Finset (ZMod p)[X] → (ZMod p)[X] :=
      fun x => x.1.1 * x.1.2 * ∏ f ∈ x.2, f
    rw [← Finset.sum_product']
    -- Group Pj by fibers of toD
    have hfiber' : ∑ x ∈ Pj, |prob M n (fun a => toD x ∣ A_mod p a) - 1 / normP p (toD x)| =
        ∑ D ∈ Pj.image toD, ((Pj.filter (fun x => toD x = D)).card : ℝ) *
          |prob M n (fun a => D ∣ A_mod p a) - 1 / normP p D| := by
      rw [← Finset.sum_fiberwise_of_maps_to (g := toD) (fun x hx => Finset.mem_image_of_mem toD hx)]
      apply Finset.sum_congr rfl; intro D _
      calc ∑ x ∈ Pj.filter (fun x => toD x = D), |prob M n (fun a => toD x ∣ A_mod p a) - 1 / normP p (toD x)|
          = ∑ _x ∈ Pj.filter (fun x => toD x = D), |prob M n (fun a => D ∣ A_mod p a) - 1 / normP p D| :=
            Finset.sum_congr rfl (fun x hx => by rw [(Finset.mem_filter.mp hx).2])
        _ = _ := by rw [Finset.sum_const, nsmul_eq_mul]
    change ∑ x ∈ Pj, |prob M n (fun a => toD x ∣ A_mod p a) - 1 / normP p (toD x)| ≤ _
    rw [hfiber']
    -- Bound fiber size: for any D ∈ Pj.image toD, fiber.card ≤ omegaP D * 2^(omegaP D) ≤ (2 * m)^7
    have hcard_fiber : ∀ D ∈ Pj.image toD, ((Pj.filter (fun x => toD x = D)).card : ℝ) ≤ (2 * m : ℝ) ^ 7 := by
      intro D hD
      rcases Finset.mem_image.mp hD with ⟨x0, hx0, rfl⟩
      -- Bound omegaP (toD x0) ≤ K + 2 * v j
      have hx0_p := Finset.mem_product.mp hx0
      have hx0_BJ := Finset.mem_product.mp (Finset.mem_filter.mp hx0_p.1).1
      have hB0_m : x0.1.1.Monic := (Finset.mem_filter.mp hx0_BJ.1).2.1.1
      have hB0_om : omegaP x0.1.1 = K - 1 := (Finset.mem_filter.mp hx0_BJ.1).2.2
      have hJ0_m : x0.1.2.Monic := (mem_IrredPoly.mp (Finset.mem_filter.mp hx0_BJ.2).1).1
      have hJ0_i : Irreducible x0.1.2 := (mem_IrredPoly.mp (Finset.mem_filter.mp hx0_BJ.2).1).2.2
      have hS0_p := Finset.mem_filter.mp hx0_p.2
      have hS0_ir : ∀ f ∈ x0.2, f.Monic ∧ Irreducible f := fun f hf =>
        ⟨(mem_IrredLe.mp (Finset.mem_powerset.mp hS0_p.1 hf)).1,
         (mem_IrredLe.mp (Finset.mem_powerset.mp hS0_p.1 hf)).2.2.2.1⟩
      have hG0_m : (∏ f ∈ x0.2, f).Monic := monic_prod_of_monic _ _ (fun f hf => (hS0_ir f hf).1)
      have hD_m : (toD x0).Monic := (hB0_m.mul hJ0_m).mul hG0_m
      have hom_J0 : omegaP x0.1.2 = 1 := by
        unfold omegaP
        rw [UniqueFactorizationMonoid.normalizedFactors_irreducible hJ0_i, hJ0_m.normalize_eq_self]
        simp
      have hom_G0 : omegaP (∏ f ∈ x0.2, f) ≤ x0.2.card := by
        unfold omegaP
        have hnf : UniqueFactorizationMonoid.normalizedFactors (∏ f ∈ x0.2, f) = x0.2.val := by
          rw [Finset.prod_eq_multiset_prod, Multiset.map_id']
          exact normalizedFactors_of_monic_prod x0.2.val (fun f hf => hS0_ir f hf)
        rw [hnf]
        exact Multiset.toFinset_card_le x0.2.val
      have hom_D_le : omegaP (toD x0) ≤ K + 2 * v j := by
        change omegaP (x0.1.1 * x0.1.2 * ∏ f ∈ x0.2, f) ≤ K + 2 * v j
        have h1 := omegaP_mul_le (hB0_m.mul hJ0_m) hG0_m
        have h2 := omegaP_mul_le hB0_m hJ0_m
        omega
      -- Count fiber elements by choosing J ∈ nf(D).toFinset and S ⊆ nf(D).toFinset
      have hfib_le : (Pj.filter (fun x => toD x = toD x0)).card ≤ omegaP (toD x0) * 2 ^ omegaP (toD x0) := by
        let nfD := (UniqueFactorizationMonoid.normalizedFactors (toD x0)).toFinset
        let mapJS : (((ZMod p)[X] × (ZMod p)[X]) × Finset (ZMod p)[X]) → (ZMod p)[X] × Finset (ZMod p)[X] :=
          fun x => (x.1.2, x.2)
        have hinj : Set.InjOn mapJS (Pj.filter (fun x => toD x = toD x0)) := by
          intro x₁ hx₁ x₂ hx₂ hEq
          have h1 := (Finset.mem_filter.mp hx₁).1
          have h2 := (Finset.mem_filter.mp hx₂).1
          have heq1 := (Finset.mem_filter.mp hx₁).2
          have heq2 := (Finset.mem_filter.mp hx₂).2
          change (x₁.1.2, x₁.2) = (x₂.1.2, x₂.2) at hEq
          rcases Prod.mk.inj hEq with ⟨hJeq, hSeq⟩
          have hJ1m : x₁.1.2.Monic := (mem_IrredPoly.mp (Finset.mem_filter.mp (Finset.mem_product.mp (Finset.mem_filter.mp (Finset.mem_product.mp h1).1).1).2).1).1
          have hG1m : (∏ f ∈ x₁.2, f).Monic := monic_prod_of_monic _ _ (fun f hf =>
            (mem_IrredLe.mp (Finset.mem_powerset.mp (Finset.mem_filter.mp (Finset.mem_product.mp h1).2).1 hf)).1)
          have hne : (x₁.1.2 * ∏ f ∈ x₁.2, f) ≠ 0 := (hJ1m.mul hG1m).ne_zero
          have hBeq : x₁.1.1 = x₂.1.1 := mul_right_cancel₀ hne (by
            calc x₁.1.1 * (x₁.1.2 * ∏ f ∈ x₁.2, f) = toD x₁ := (mul_assoc _ _ _).symm
              _ = toD x₂ := heq1.trans heq2.symm
              _ = x₂.1.1 * (x₁.1.2 * ∏ f ∈ x₁.2, f) := by change x₂.1.1 * x₂.1.2 * ∏ f ∈ x₂.2, f = _; rw [← hJeq, ← hSeq]; exact mul_assoc _ _ _)
          exact Prod.ext (Prod.ext hBeq hJeq) hSeq
        have hmaps : ∀ x ∈ Pj.filter (fun x => toD x = toD x0), mapJS x ∈ nfD.product nfD.powerset := by
          intro x hx
          rcases Finset.mem_filter.mp hx with ⟨hxP, hxEq⟩
          have hxp := Finset.mem_product.mp hxP
          have hxBJ := Finset.mem_product.mp (Finset.mem_filter.mp hxp.1).1
          have hJm : x.1.2.Monic := (mem_IrredPoly.mp (Finset.mem_filter.mp hxBJ.2).1).1
          have hJi : Irreducible x.1.2 := (mem_IrredPoly.mp (Finset.mem_filter.mp hxBJ.2).1).2.2
          refine Finset.mem_product.mpr ⟨?_, ?_⟩
          · rw [Multiset.mem_toFinset]
            have hdvd : x.1.2 ∣ toD x0 := by rw [← hxEq]; exact (dvd_mul_left _ _).trans (dvd_mul_right _ _)
            exact mem_normalizedFactors_of_monic_dvd hJm hJi hD_m hdvd
          · rw [Finset.mem_powerset]
            intro f hf
            rw [Multiset.mem_toFinset]
            have hfm := (mem_IrredLe.mp (Finset.mem_powerset.mp (Finset.mem_filter.mp hxp.2).1 hf)).1
            have hfi := (mem_IrredLe.mp (Finset.mem_powerset.mp (Finset.mem_filter.mp hxp.2).1 hf)).2.2.2.1
            have hdvd : f ∣ toD x0 := by rw [← hxEq]; exact (Finset.dvd_prod_of_mem (fun g => g) hf).trans (dvd_mul_left _ _)
            exact mem_normalizedFactors_of_monic_dvd hfm hfi hD_m hdvd
        calc (Pj.filter (fun x => toD x = toD x0)).card
            ≤ (nfD.product nfD.powerset).card := Finset.card_le_card_of_injOn mapJS hmaps hinj
          _ = omegaP (toD x0) * 2 ^ omegaP (toD x0) := by change (nfD ×ˢ nfD.powerset).card = _; rw [Finset.card_product, Finset.card_powerset, omegaP]
      -- Bound omegaP(D) * 2^(omegaP D) ≤ (2 * m)^7 using omegaP D ≤ K + 2*v j ≤ 7 * log m + 10
      have hom_real : (omegaP (toD x0) : ℝ) ≤ 7 * Real.log m + 9 := by
        have hK_lt : (K : ℝ) < 3 * (1 + Real.log m) + 1 := Nat.ceil_lt_add_one (by linarith)
        have hlog_max_nn : 0 ≤ Real.log ((max 11 ((j - 1) / 24) : ℕ) : ℝ) :=
          Real.log_nonneg (by exact_mod_cast (le_max_left 11 ((j - 1) / 24) |> le_trans (by omega : 1 ≤ 11)))
        have hv_lt : (v j : ℝ) < 3 / 2 + 2 * Real.log ((max 11 ((j - 1) / 24) : ℕ) : ℝ) + 1 :=
          Nat.ceil_lt_add_one (by linarith)
        have hlog_max : Real.log ((max 11 ((j - 1) / 24) : ℕ) : ℝ) ≤ Real.log m :=
          Real.log_le_log (by exact_mod_cast (lt_of_lt_of_le (by omega : 0 < 11) (le_max_left 11 _))) (by exact_mod_cast (max_le (by omega) (by omega) : max 11 ((j - 1) / 24) ≤ m))
        have hom_le' : (omegaP (toD x0) : ℝ) ≤ (K : ℝ) + 2 * (v j : ℝ) := by exact_mod_cast hom_D_le
        linarith
      -- Now (omegaP D) * 2^(omegaP D) ≤ (2 * omegaP D) * 2^(omegaP D)? Even simpler: x * 2^x ≤ 3^x ≤ (2 * m)^7?
      -- Actually x ≤ 2^x for all x ≥ 0! So x * 2^x ≤ 4^x? No, 4^(7 log m) = m^(14 log 2) > m^9!
      -- Use x ≤ e^(x/10) * 10! No: omegaP D ≤ 7 log m + 9 ≤ 9 log m (since log m ≥ 5)!
      -- And 9 log m ≤ m (since log m < m/9 for m ≥ 200)!
      -- And 2^(7 log m + 9) = 512 * m^(7 log 2) ≤ 512 * m^5 ≤ 2^7 * m^6 (since 512 / 128 = 4 ≤ m)!
      have h2pow : (2 : ℝ) ^ omegaP (toD x0) ≤ 2 ^ 9 * (m : ℝ) ^ 5 := by
        have hlog2 : Real.log 2 < 0.7 := lt_trans Real.log_two_lt_d9 (by norm_num)
        have hrew : (2 : ℝ) ^ omegaP (toD x0) = Real.exp ((omegaP (toD x0) : ℝ) * Real.log 2) := by
          rw [Real.exp_nat_mul, Real.exp_log (by norm_num)]
        have hrhs : (2 : ℝ) ^ 9 * (m : ℝ) ^ 5 = Real.exp (9 * Real.log 2 + 5 * Real.log m) := by
          rw [Real.exp_add, show (9 : ℝ) * Real.log 2 = ((9 : ℕ) : ℝ) * Real.log 2 by norm_num,
            show (5 : ℝ) * Real.log m = ((5 : ℕ) : ℝ) * Real.log m by norm_num,
            Real.exp_nat_mul, Real.exp_nat_mul, Real.exp_log (by norm_num), Real.exp_log hm_rpos]
        rw [hrew, hrhs]
        apply Real.exp_le_exp.mpr
        nlinarith [Real.log_pos (by norm_num : (1 : ℝ) < 2)]
      have hom_le_m : (omegaP (toD x0) : ℝ) ≤ (m : ℝ) / 2 := by
        -- 7 log m + 9 ≤ m / 4 for m ≥ 200: since log m ≤ m / 32? Wait: log(m/200) ≤ m/200 - 1, log 200 < 6, so log m < 6 + m/200!
        have hlog_ub : Real.log m ≤ 6 + (m : ℝ) / 200 := by
          have h1 : Real.log ((m : ℝ) / 200) ≤ (m : ℝ) / 200 - 1 := Real.log_le_sub_one_of_pos (by positivity)
          rw [Real.log_div hm_rpos.ne' (by norm_num)] at h1
          have h200 : Real.log 200 ≤ 6 := by
            have hlt : (200 : ℝ) ≤ Real.exp 6 := by
              have hgt : (2.71 : ℝ) < Real.exp 1 := lt_trans (by norm_num) Real.exp_one_gt_d9
              have h6 : Real.exp 6 = (Real.exp 1) ^ 6 := by rw [← Real.exp_nat_mul]; norm_num
              have hpow : (2.71 : ℝ) ^ 6 < (Real.exp 1) ^ 6 := pow_lt_pow_left₀ hgt (by norm_num) (by norm_num)
              have hnum : (200 : ℝ) < (2.71 : ℝ) ^ 6 := by norm_num
              linarith
            calc Real.log 200 ≤ Real.log (Real.exp 6) := Real.log_le_log (by norm_num) hlt
              _ = 6 := Real.log_exp 6
          linarith
        have hm200 : (200 : ℝ) ≤ m := by exact_mod_cast hm
        linarith
      have hfib_r : ((Pj.filter (fun x => toD x = toD x0)).card : ℝ) ≤
          (omegaP (toD x0) : ℝ) * (2 : ℝ) ^ omegaP (toD x0) := by exact_mod_cast hfib_le
      have hm200 : (200 : ℝ) ≤ m := by exact_mod_cast hm
      calc ((Pj.filter (fun x => toD x = toD x0)).card : ℝ)
          ≤ (omegaP (toD x0) : ℝ) * (2 : ℝ) ^ omegaP (toD x0) := hfib_r
        _ ≤ ((m : ℝ) / 2) * (2 ^ 9 * (m : ℝ) ^ 5) :=
            mul_le_mul hom_le_m h2pow (by positivity) (by positivity)
        _ = 256 * (m : ℝ) ^ 6 := by ring
        _ ≤ (128 * (m : ℝ)) * (m : ℝ) ^ 6 :=
            mul_le_mul_of_nonneg_right (by linarith) (pow_nonneg hm_rpos.le 6)
        _ = (2 * m : ℝ) ^ 7 := by ring
    -- Verify all D ∈ Pj.image toD are monic of degree ≤ K_tot with coeff 0 ≠ 0
    have hImg_ok : ∀ D ∈ Pj.image toD, D.Monic ∧ D.natDegree ≤ K_tot ∧ D.coeff 0 ≠ 0 := by
      intro D hD
      rcases Finset.mem_image.mp hD with ⟨x, hx, rfl⟩
      have hxp := Finset.mem_product.mp hx
      have hxBJ := Finset.mem_product.mp (Finset.mem_filter.mp hxp.1).1
      have hB_s : IsSmooth j x.1.1 := (Finset.mem_filter.mp hxBJ.1).2.1
      have hJ_m : x.1.2.Monic := (mem_IrredPoly.mp (Finset.mem_filter.mp hxBJ.2).1).1
      have hJ_c0 : x.1.2.coeff 0 ≠ 0 := (Finset.mem_filter.mp hxBJ.2).2
      have hBJ_deg : (x.1.1 * x.1.2).natDegree ≤ K_deg := (Finset.mem_filter.mp hxp.1).2
      have hS_p := Finset.mem_filter.mp hxp.2
      have hS_sub : x.2 ⊆ IrredLe p ((j - 1) / 24) := Finset.mem_powerset.mp hS_p.1
      have hG_m : (∏ f ∈ x.2, f).Monic := monic_prod_of_monic _ _ (fun f hf => (mem_IrredLe.mp (hS_sub hf)).1)
      have hG_c0 : (∏ f ∈ x.2, f).coeff 0 ≠ 0 := by
        have hprod_c0 : (∏ f ∈ x.2, f).coeff 0 = ∏ f ∈ x.2, f.coeff 0 := by
          induction x.2 using Finset.cons_induction with
          | empty => simp
          | cons a s ha ih => rw [Finset.prod_cons, Finset.prod_cons, Polynomial.mul_coeff_zero, ih]
        rw [hprod_c0]
        exact Finset.prod_ne_zero_iff.mpr (fun f hf => (mem_IrredLe.mp (hS_sub hf)).2.2.2.2)
      have hG_deg : (∏ f ∈ x.2, f).natDegree ≤ 2 * v j * ((j - 1) / 24) := by
        rw [Polynomial.natDegree_prod _ _ (fun f hf => (mem_IrredLe.mp (hS_sub hf)).1.ne_zero)]
        calc ∑ f ∈ x.2, f.natDegree
            ≤ ∑ _f ∈ x.2, ((j - 1) / 24) := Finset.sum_le_sum (fun f hf => (mem_IrredLe.mp (hS_sub hf)).2.2.1)
          _ = x.2.card * ((j - 1) / 24) := by simp
          _ ≤ 2 * v j * ((j - 1) / 24) := Nat.mul_le_mul_right _ hS_p.2
      have hv_le : v j ≤ ⌈(3 : ℝ) / 2 + 2 * Real.log ((max 11 (m / 24) : ℕ) : ℝ)⌉₊ := by
        apply Nat.ceil_mono
        have h1 : max 11 ((j - 1) / 24) ≤ max 11 (m / 24) := max_le_max le_rfl (Nat.div_le_div_right (by omega))
        have hlog : Real.log ((max 11 ((j - 1) / 24) : ℕ) : ℝ) ≤ Real.log ((max 11 (m / 24) : ℕ) : ℝ) :=
          Real.log_le_log (by exact_mod_cast (lt_of_lt_of_le (by omega : 0 < 11) (le_max_left 11 _))) (by exact_mod_cast h1)
        linarith
      refine ⟨(hB_s.1.mul hJ_m).mul hG_m, ?_, ?_⟩
      · rw [Polynomial.natDegree_mul (hB_s.1.mul hJ_m).ne_zero hG_m.ne_zero]
        have hdiv_le : (j - 1) / 24 ≤ m / 24 := Nat.div_le_div_right (by omega)
        have hmul_le : 2 * v j * ((j - 1) / 24) ≤ 2 * ⌈(3 : ℝ) / 2 + 2 * Real.log ((max 11 (m / 24) : ℕ) : ℝ)⌉₊ * (m / 24) :=
          Nat.mul_le_mul (Nat.mul_le_mul_left 2 hv_le) hdiv_le
        omega
      · rw [Polynomial.mul_coeff_zero, Polynomial.mul_coeff_zero]
        exact mul_ne_zero (mul_ne_zero (coeff_zero_ne_of_isSmooth hB_s) hJ_c0) hG_c0
    calc ∑ D ∈ Pj.image toD, ((Pj.filter (fun x => toD x = D)).card : ℝ) *
            |prob M n (fun a => D ∣ A_mod p a) - 1 / normP p D|
        ≤ ∑ D ∈ Pj.image toD, ((2 * m : ℝ) ^ 7) * |prob M n (fun a => D ∣ A_mod p a) - 1 / normP p D| :=
          Finset.sum_le_sum (fun D hD => mul_le_mul_of_nonneg_right (hcard_fiber D hD) (abs_nonneg _))
      _ = ((2 * m : ℝ) ^ 7) * ∑ D ∈ Pj.image toD, |prob M n (fun a => D ∣ A_mod p a) - 1 / normP p D| :=
          (Finset.mul_sum _ _ _).symm
      _ ≤ ((2 * m : ℝ) ^ 7) * deltaP4 M n K_tot :=
          mul_le_mul_of_nonneg_left (sum_abs_prob_sub_inv_norm_single_le_deltaP4 M n K_tot i₀ (Pj.image toD) hImg_ok) (by positivity)
  calc ∑ j ∈ Finset.Icc 1 m, ∑ BJ ∈ cands j,
          ∑ S ∈ (IrredLe p ((j - 1) / 24)).powerset.filter (fun S => S.card ≤ 2 * v j),
            |prob M n (fun a => BJ.1 * BJ.2 * (∏ f ∈ S, f) ∣ A_mod p a) - 1 / normP p (BJ.1 * BJ.2 * ∏ f ∈ S, f)|
      ≤ ∑ _j ∈ Finset.Icc 1 m, ((2 * m : ℝ) ^ 7) * deltaP4 M n K_tot := Finset.sum_le_sum hRem_j
    _ = (m : ℝ) * (((2 * m : ℝ) ^ 7) * deltaP4 M n K_tot) := by
        rw [Finset.sum_const, Nat.card_Icc, Nat.add_sub_cancel, nsmul_eq_mul]
    _ ≤ ((2 * m : ℝ) ^ 8) * deltaP4 M n K_tot := by
        have hnn : 0 ≤ deltaP4 M n K_tot := Finset.sum_nonneg (fun d _ => Finset.sum_nonneg (fun c _ => deltaP4Term_nonneg M n K_tot d c))
        have hpow : (m : ℝ) * (2 * m : ℝ) ^ 7 ≤ (2 * m : ℝ) ^ 8 := by
          have : (2 * m : ℝ) ^ 8 = (2 * m : ℝ) * (2 * m : ℝ) ^ 7 := by ring
          rw [this]; exact mul_le_mul_of_nonneg_right (by linarith) (by positivity)
        calc (m : ℝ) * (((2 * m : ℝ) ^ 7) * deltaP4 M n K_tot)
            = ((m : ℝ) * (2 * m : ℝ) ^ 7) * deltaP4 M n K_tot := by ring
          _ ≤ ((2 * m : ℝ) ^ 8) * deltaP4 M n K_tot := mul_le_mul_of_nonneg_right hpow hnn

/-- Lemma 9.2(b) for `f = ω` with `t = 3`:
for `m ≥ 200` and `m * log m ≤ θ * n / 40`,
`P(deg(smoothPart m A) ≤ ⌊θ n / 2⌋₊ ∧ ω(smoothPart m A) ≥ ⌈3 (1 + log m)⌉₊) ≤ C * m^(-1) + (2 * m)^8 * deltaP4 M n ⌊θ n⌋₊`. -/
lemma prob_omega_smoothPart_ge_three_le {M n m K_deg K_tot : ℕ} (i₀ : Fin 4)
    (hM : 1 ≤ M) (hn : 1 ≤ n) (hm : 200 ≤ m)
    (hK : K_deg + 2 * ⌈(3 : ℝ) / 2 + 2 * Real.log ((max 11 (m / 24) : ℕ) : ℝ)⌉₊ * (m / 24) ≤ K_tot) :
    prob M n (fun a => (smoothPart m (A_mod (p4 i₀) a)).natDegree ≤ K_deg ∧
        ⌈3 * (1 + Real.log m)⌉₊ ≤ omegaP (smoothPart m (A_mod (p4 i₀) a))) ≤
      Real.exp 20 / (m : ℝ) + ((2 * m : ℝ) ^ 8) * deltaP4 M n K_tot := by
  set p := p4 i₀
  set K := ⌈3 * (1 + Real.log m)⌉₊
  have hm_pos : 1 ≤ m := by omega
  have hm_rpos : (0 : ℝ) < m := Nat.cast_pos.mpr hm_pos
  have hlogm_ge : (5 : ℝ) ≤ Real.log m := by
    have h200 : Real.exp 5 ≤ (m : ℝ) := by
      have he : Real.exp 1 < 2.72 := lt_trans Real.exp_one_lt_d9 (by norm_num)
      have h5 : Real.exp 5 = (Real.exp 1) ^ 5 := by rw [← Real.exp_nat_mul]; norm_num
      have hlt : (2.72 : ℝ) ^ 5 < 200 := by norm_num
      have hpow : (Real.exp 1) ^ 5 < (2.72 : ℝ) ^ 5 := pow_lt_pow_left₀ he (Real.exp_pos 1).le (by norm_num)
      have hm200 : (200 : ℝ) ≤ m := by exact_mod_cast hm
      linarith
    calc (5 : ℝ) = Real.log (Real.exp 5) := (Real.log_exp 5).symm
      _ ≤ Real.log m := Real.log_le_log (Real.exp_pos 5) h200
  have hK_ge1 : 1 ≤ K := Nat.one_le_iff_ne_zero.mpr fun h => by
    have hle : 3 * (1 + Real.log m) ≤ (K : ℝ) := Nat.le_ceil _
    rw [h, Nat.cast_zero] at hle; linarith
  -- For each j ∈ Icc 1 m, define candidate pairs (B, J)
  let cands (j : ℕ) : Finset ((ZMod p)[X] × (ZMod p)[X]) :=
    ((MonicPolyLe p K_deg).filter (fun B => IsSmooth j B ∧ omegaP B = K - 1)).product
      ((IrredPoly p j).filter (fun J => J.coeff 0 ≠ 0))
    |>.filter (fun BJ => (BJ.1 * BJ.2).natDegree ≤ K_deg)
  -- Step 1: Any good `a` hits some j ∈ Icc 1 m and (B, J) ∈ cands j with B*J ∣ A and A/(B*J) ((j-1)/24)-rough
  have hcover : ∀ a ∈ sampleSpace M n,
      ((smoothPart m (A_mod p a)).natDegree ≤ K_deg ∧ K ≤ omegaP (smoothPart m (A_mod p a))) →
      ∃ j ∈ Finset.Icc 1 m, ∃ BJ ∈ cands j,
        BJ.1 * BJ.2 ∣ A_mod p a ∧ ∀ f ∈ IrredLe p ((j - 1) / 24), ¬ (BJ.1 * BJ.2 * f ∣ A_mod p a) := by
    intro a _ ⟨hdeg_le, hom_ge⟩
    let A := A_mod p a
    have hAm : A.Monic := A_mod_monic p a
    -- Pick smallest j ∈ Icc 1 m with K ≤ omegaP (smoothPart j A)
    let js := (Finset.Icc 1 m).filter (fun j => K ≤ omegaP (smoothPart j A))
    have hjs_ne : js.Nonempty := ⟨m, Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hm_pos, le_rfl⟩, hom_ge⟩⟩
    let j := js.min' hjs_ne
    have hj_mem : j ∈ js := Finset.min'_mem js hjs_ne
    have hj_Icc : j ∈ Finset.Icc 1 m := (Finset.mem_filter.mp hj_mem).1
    have hj1 : 1 ≤ j := (Finset.mem_Icc.mp hj_Icc).1
    have hjm : j ≤ m := (Finset.mem_Icc.mp hj_Icc).2
    have hj_om : K ≤ omegaP (smoothPart j A) := (Finset.mem_filter.mp hj_mem).2
    have hprev_lt : omegaP (smoothPart (j - 1) A) < K := by
      by_cases hj1' : j = 1
      · rw [hj1', Nat.sub_self]
        have h0 : smoothPart 0 A = 1 := by
          unfold smoothPart
          have hemp : (UniqueFactorizationMonoid.normalizedFactors A).filter
              (fun I => I.coeff 0 ≠ 0 ∧ I.natDegree ≤ 0) = 0 := by
            rw [Multiset.filter_eq_nil]
            intro I hI ⟨_, hle0⟩
            have hIi := UniqueFactorizationMonoid.irreducible_of_normalized_factor I hI
            have hunit : IsUnit I := by
              rw [Polynomial.isUnit_iff_degree_eq_zero]
              exact (Polynomial.degree_eq_natDegree hIi.ne_zero).trans (by simp [Nat.eq_zero_of_le_zero hle0])
            exact hIi.not_isUnit hunit
          rw [hemp, Multiset.prod_zero]
        have : omegaP (smoothPart 0 A) = 0 := by rw [h0, omegaP, UniqueFactorizationMonoid.normalizedFactors_one]; simp
        omega
      · have hj1_mem : j - 1 ∈ Finset.Icc 1 m := Finset.mem_Icc.mpr ⟨by omega, by omega⟩
        by_contra hge
        push Not at hge
        have hmin := Finset.min'_le js (j - 1) (Finset.mem_filter.mpr ⟨hj1_mem, hge⟩)
        omega
    -- Partition factors of smoothPart j A into degree ≤ j - 1 and degree = j
    set S_prev := (UniqueFactorizationMonoid.normalizedFactors (smoothPart (j - 1) A)).toFinset
    set S_cur := (UniqueFactorizationMonoid.normalizedFactors (smoothPart j A)).toFinset
    set F_j := S_cur \ S_prev
    have hsub_S : S_prev ⊆ S_cur := by
      intro f hf
      rw [Multiset.mem_toFinset, normalizedFactors_smoothPart, Multiset.mem_filter] at hf ⊢
      exact ⟨hf.1, hf.2.1, by omega⟩
    have hprev_card : S_prev.card < K := hprev_lt
    have hcur_card : K ≤ S_cur.card := hj_om
    have hcard_Fj : K - S_prev.card ≤ F_j.card := by
      have hsd : F_j.card = S_cur.card - S_prev.card := Finset.card_sdiff_of_subset hsub_S
      omega
    obtain ⟨T, hTsub, hTcard⟩ := Finset.exists_subset_card_eq hcard_Fj
    have hTne : T.Nonempty := Finset.card_pos.mp (by omega)
    obtain ⟨J, hJT⟩ := hTne
    let T' := T.erase J
    let nfA := UniqueFactorizationMonoid.normalizedFactors A
    let B := smoothPart (j - 1) A * ∏ f ∈ T', f ^ (nfA.count f)
    -- Verify properties of B and J
    have hJ_in_Fj : J ∈ F_j := hTsub hJT
    have hJ_cur : J ∈ S_cur := (Finset.mem_sdiff.mp hJ_in_Fj).1
    have hJ_not_prev : J ∉ S_prev := (Finset.mem_sdiff.mp hJ_in_Fj).2
    have hJ_nf : J ∈ nfA ∧ J.coeff 0 ≠ 0 ∧ J.natDegree ≤ j := by
      rw [Multiset.mem_toFinset, normalizedFactors_smoothPart, Multiset.mem_filter] at hJ_cur
      exact ⟨hJ_cur.1, hJ_cur.2.1, hJ_cur.2.2⟩
    have hJ_deg : J.natDegree = j := by
      by_contra hne
      have hle : J.natDegree ≤ j - 1 := by omega
      apply hJ_not_prev
      rw [Multiset.mem_toFinset, normalizedFactors_smoothPart, Multiset.mem_filter]
      exact ⟨hJ_nf.1, hJ_nf.2.1, hle⟩
    have hJ_mem_irred : J ∈ (IrredPoly p j).filter (fun J => J.coeff 0 ≠ 0) := by
      rw [Finset.mem_filter, mem_IrredPoly]
      exact ⟨⟨monic_of_mem_normalizedFactors hJ_nf.1, hJ_deg,
        UniqueFactorizationMonoid.irreducible_of_normalized_factor J hJ_nf.1⟩, hJ_nf.2.1⟩
    have hT'_sub_Fj : T' ⊆ F_j := (Finset.erase_subset J T).trans hTsub
    have hB_monic : B.Monic :=
      (smoothPart_monic (j - 1) A).mul (monic_prod_of_monic _ _ (fun f hf => by
        have hfc := (Finset.mem_sdiff.mp (hT'_sub_Fj hf)).1
        rw [Multiset.mem_toFinset, normalizedFactors_smoothPart, Multiset.mem_filter] at hfc
        exact (monic_of_mem_normalizedFactors hfc.1).pow _))
    have hnf_prod_T' : UniqueFactorizationMonoid.normalizedFactors (∏ f ∈ T', f ^ (nfA.count f)) =
        ∑ f ∈ T', Multiset.replicate (nfA.count f) f := by
      have h1 : ∏ f ∈ T', f ^ (nfA.count f) = (∑ f ∈ T', Multiset.replicate (nfA.count f) f).prod := by
        rw [Multiset.prod_sum]; exact Finset.prod_congr rfl (fun f _ => by simp)
      rw [h1]
      apply normalizedFactors_of_monic_prod
      intro I hI
      rcases Multiset.mem_sum.mp hI with ⟨f, hf, hIf⟩
      rw [Multiset.eq_of_mem_replicate hIf]
      have hfc := (Finset.mem_sdiff.mp (hT'_sub_Fj hf)).1
      rw [Multiset.mem_toFinset, normalizedFactors_smoothPart, Multiset.mem_filter] at hfc
      exact ⟨monic_of_mem_normalizedFactors hfc.1, UniqueFactorizationMonoid.irreducible_of_normalized_factor f hfc.1⟩
    have hB_nf : UniqueFactorizationMonoid.normalizedFactors B =
        UniqueFactorizationMonoid.normalizedFactors (smoothPart (j - 1) A) +
        ∑ f ∈ T', Multiset.replicate (nfA.count f) f := by
      rw [normalizedFactors_mul_of_monic (smoothPart_monic (j - 1) A)
        (monic_prod_of_monic _ _ (fun f hf => by
          have hfc := (Finset.mem_sdiff.mp (hT'_sub_Fj hf)).1
          rw [Multiset.mem_toFinset, normalizedFactors_smoothPart, Multiset.mem_filter] at hfc
          exact (monic_of_mem_normalizedFactors hfc.1).pow _)), hnf_prod_T']
    have hB_smooth : IsSmooth j B := by
      refine ⟨hB_monic, fun I hI => ?_⟩
      rw [hB_nf, Multiset.mem_add] at hI
      rcases hI with hI1 | hI2
      · rw [normalizedFactors_smoothPart, Multiset.mem_filter] at hI1
        exact ⟨hI1.2.1, by omega⟩
      · rcases Multiset.mem_sum.mp hI2 with ⟨f, hf, hIf⟩
        rw [Multiset.eq_of_mem_replicate hIf]
        have hfc := (Finset.mem_sdiff.mp (hT'_sub_Fj hf)).1
        rw [Multiset.mem_toFinset, normalizedFactors_smoothPart, Multiset.mem_filter] at hfc
        exact hfc.2
    have hB_om : omegaP B = K - 1 := by
      unfold omegaP
      rw [hB_nf, Multiset.toFinset_add]
      have htoF : (∑ f ∈ T', Multiset.replicate (nfA.count f) f).toFinset = T' := by
        ext f
        simp only [Multiset.mem_toFinset, Multiset.mem_sum, Multiset.mem_replicate]
        constructor
        · rintro ⟨g, hg, _, rfl⟩; exact hg
        · intro hf
          have hfc := (Finset.mem_sdiff.mp (hT'_sub_Fj hf)).1
          rw [Multiset.mem_toFinset, normalizedFactors_smoothPart, Multiset.mem_filter] at hfc
          exact ⟨f, hf, Multiset.count_ne_zero.mpr hfc.1, rfl⟩
      rw [htoF, Finset.card_union_of_disjoint]
      · rw [Finset.card_erase_of_mem hJT, hTcard]
        have : S_prev.card = (UniqueFactorizationMonoid.normalizedFactors (smoothPart (j - 1) A)).toFinset.card := rfl
        omega
      · rw [Finset.disjoint_right]
        intro f hf; exact (Finset.mem_sdiff.mp (hT'_sub_Fj hf)).2
    have hBJ_dvd_smoothj : B * J ∣ smoothPart j A := by
      rw [UniqueFactorizationMonoid.dvd_iff_normalizedFactors_le_normalizedFactors
        (hB_monic.mul (mem_IrredPoly.mp (Finset.mem_filter.mp hJ_mem_irred).1).1).ne_zero
        (smoothPart_monic j A).ne_zero]
      rw [normalizedFactors_mul_of_monic hB_monic (mem_IrredPoly.mp (Finset.mem_filter.mp hJ_mem_irred).1).1,
        hB_nf, UniqueFactorizationMonoid.normalizedFactors_irreducible
          (mem_IrredPoly.mp (Finset.mem_filter.mp hJ_mem_irred).1).2.2,
        (mem_IrredPoly.mp (Finset.mem_filter.mp hJ_mem_irred).1).1.normalize_eq_self,
        Multiset.le_iff_count]
      intro f
      simp only [Multiset.count_add, Multiset.count_sum', Multiset.count_singleton, normalizedFactors_smoothPart]
      by_cases hf_prev : f ∈ S_prev
      · have hf_notT' : f ∉ T' := fun h => (Finset.mem_sdiff.mp (hT'_sub_Fj h)).2 hf_prev
        have hf_neJ : f ≠ J := fun h => hJ_not_prev (h ▸ hf_prev)
        have hsum0 : ∑ g ∈ T', Multiset.count f (Multiset.replicate (nfA.count g) g) = 0 :=
          Finset.sum_eq_zero (fun g hg => by rw [Multiset.count_replicate, if_neg (fun (h : g = f) => hf_notT' (h ▸ hg))])
        rw [hsum0, if_neg hf_neJ, add_zero, add_zero]
        rw [Multiset.mem_toFinset, normalizedFactors_smoothPart, Multiset.mem_filter] at hf_prev
        rw [Multiset.count_filter_of_pos ⟨hf_prev.2.1, hf_prev.2.2⟩,
          Multiset.count_filter_of_pos ⟨hf_prev.2.1, by omega⟩]
      · have hprev0 : (Multiset.filter (fun I => I.coeff 0 ≠ 0 ∧ I.natDegree ≤ j - 1)
            (UniqueFactorizationMonoid.normalizedFactors A)).count f = 0 :=
          Multiset.count_eq_zero.mpr (fun hmem => hf_prev (Multiset.mem_toFinset.mpr (by rw [normalizedFactors_smoothPart]; exact hmem)))
        rw [hprev0, zero_add]
        by_cases hfT' : f ∈ T'
        · have hf_neJ : f ≠ J := (Finset.mem_erase.mp hfT').1
          rw [Finset.sum_eq_single f (fun g _ hne => by rw [Multiset.count_replicate, if_neg hne])
            (fun h => absurd hfT' h), Multiset.count_replicate_self, if_neg hf_neJ, add_zero]
          have hfc := (Finset.mem_sdiff.mp (hT'_sub_Fj hfT')).1
          rw [Multiset.mem_toFinset, normalizedFactors_smoothPart, Multiset.mem_filter] at hfc
          rw [Multiset.count_filter_of_pos ⟨hfc.2.1, hfc.2.2⟩]
        · have hsum0 : ∑ g ∈ T', Multiset.count f (Multiset.replicate (nfA.count g) g) = 0 :=
            Finset.sum_eq_zero (fun g hg => by rw [Multiset.count_replicate, if_neg (fun (h : g = f) => hfT' (h ▸ hg))])
          rw [hsum0, zero_add]
          by_cases hfJ : f = J
          · subst hfJ
            rw [if_pos rfl, Multiset.count_filter_of_pos ⟨hJ_nf.2.1, hJ_nf.2.2⟩]
            exact Nat.one_le_iff_ne_zero.mpr (Multiset.count_ne_zero.mpr hJ_nf.1)
          · rw [if_neg hfJ]; exact Nat.zero_le _
    have hBJ_dvd_smoothm : B * J ∣ smoothPart m A :=
      hBJ_dvd_smoothj.trans (smoothPart_dvd_smoothPart hjm A)
    have hBJ_deg : (B * J).natDegree ≤ K_deg :=
      (Polynomial.natDegree_le_of_dvd hBJ_dvd_smoothm (smoothPart_monic m A).ne_zero).trans hdeg_le
    have hB_deg : B.natDegree ≤ K_deg :=
      (Polynomial.natDegree_le_of_dvd (dvd_mul_right B J) (hB_monic.mul (mem_IrredPoly.mp (Finset.mem_filter.mp hJ_mem_irred).1).1).ne_zero).trans hBJ_deg
    have hBJ_dvd_A : B * J ∣ A := by
      calc B * J ∣ smoothPart m A := hBJ_dvd_smoothm
        _ ∣ A := ⟨roughPart m A, (smoothPart_mul_roughPart m hAm).symm⟩
    have hnot_dvd : ∀ f ∈ IrredLe p ((j - 1) / 24), ¬ (B * J * f ∣ A) := by
      intro f hf hdvd
      have hf_deg_lt : f.natDegree ≤ j - 1 := (mem_IrredLe.mp hf).2.2.1.trans (Nat.div_le_self _ _)
      have hfc0 : f.coeff 0 ≠ 0 := (mem_IrredLe.mp hf).2.2.2.2
      have hfm : f.Monic := (mem_IrredLe.mp hf).1
      have hfi : Irreducible f := (mem_IrredLe.mp hf).2.2.2.1
      -- Count of f in B * J * f is (count of f in smoothPart (j-1) A) + 1 = nfA.count f + 1 > nfA.count f!
      have hle := (UniqueFactorizationMonoid.dvd_iff_normalizedFactors_le_normalizedFactors
        ((hB_monic.mul (mem_IrredPoly.mp (Finset.mem_filter.mp hJ_mem_irred).1).1).mul hfm).ne_zero hAm.ne_zero).mp hdvd
      have hcnt := Multiset.le_iff_count.mp hle f
      rw [normalizedFactors_mul_of_monic (hB_monic.mul (mem_IrredPoly.mp (Finset.mem_filter.mp hJ_mem_irred).1).1) hfm,
        normalizedFactors_mul_of_monic hB_monic (mem_IrredPoly.mp (Finset.mem_filter.mp hJ_mem_irred).1).1,
        hB_nf, UniqueFactorizationMonoid.normalizedFactors_irreducible hfi, hfm.normalize_eq_self] at hcnt
      simp only [Multiset.count_add, Multiset.count_singleton_self, normalizedFactors_smoothPart] at hcnt
      rw [Multiset.count_filter_of_pos ⟨hfc0, hf_deg_lt⟩] at hcnt
      omega
    exact ⟨j, hj_Icc, (B, J),
      Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨Finset.mem_filter.mpr ⟨mem_MonicPolyLe.mpr ⟨hB_monic, hB_deg⟩, hB_smooth, hB_om⟩, hJ_mem_irred⟩, hBJ_deg⟩,
      hBJ_dvd_A, hnot_dvd⟩
  -- Step 2: Union bound over j ∈ Icc 1 m and (B, J) ∈ cands j, then apply brun_sieve_single!
  let v (j : ℕ) : ℕ := ⌈(3 : ℝ) / 2 + 2 * Real.log ((max 11 ((j - 1) / 24) : ℕ) : ℝ)⌉₊
  have hv_ok : ∀ j : ℕ, 4 * ∑ f ∈ IrredLe p ((j - 1) / 24), 1 / normP p f ≤ (2 * v j + 1 : ℝ) := by
    intro j
    by_cases hj : (j - 1) / 24 = 0
    · have hemp : IrredLe p ((j - 1) / 24) = ∅ := by
        rw [hj]; ext f; simp only [mem_IrredLe, Finset.notMem_empty, iff_false]; omega
      rw [hemp, Finset.sum_empty, mul_zero]; positivity
    · have hsum := sum_inv_normP_IrredLe_le p ((j - 1) / 24) (Nat.one_le_iff_ne_zero.mpr hj)
      have hlog_le : Real.log (((j - 1) / 24 : ℕ) : ℝ) ≤ Real.log (max (11 : ℝ) (((j - 1) / 24 : ℕ) : ℝ)) :=
        Real.log_le_log (Nat.cast_pos.mpr (Nat.one_le_iff_ne_zero.mpr hj)) (le_max_right _ _)
      have hv_ge : (3 : ℝ) / 2 + 2 * Real.log ((max 11 ((j - 1) / 24) : ℕ) : ℝ) ≤ (v j : ℝ) := Nat.le_ceil _
      have hcast : max (11 : ℝ) (((j - 1) / 24 : ℕ) : ℝ) = ((max 11 ((j - 1) / 24) : ℕ) : ℝ) := by
        push_cast; rfl
      rw [hcast] at hlog_le
      linarith
  have hstep1 : prob M n (fun a => (smoothPart m (A_mod p a)).natDegree ≤ K_deg ∧ K ≤ omegaP (smoothPart m (A_mod p a))) ≤
      ∑ j ∈ Finset.Icc 1 m, ∑ BJ ∈ cands j,
        prob M n (fun a => BJ.1 * BJ.2 ∣ A_mod p a ∧ ∀ f ∈ IrredLe p ((j - 1) / 24), ¬ (BJ.1 * BJ.2 * f ∣ A_mod p a)) := by
    calc _ ≤ prob M n (fun a => ∃ j ∈ Finset.Icc 1 m, ∃ BJ ∈ cands j,
              BJ.1 * BJ.2 ∣ A_mod p a ∧ ∀ f ∈ IrredLe p ((j - 1) / 24), ¬ (BJ.1 * BJ.2 * f ∣ A_mod p a)) :=
            prob_mono M n hcover
      _ ≤ ∑ j ∈ Finset.Icc 1 m, prob M n (fun a => ∃ BJ ∈ cands j,
              BJ.1 * BJ.2 ∣ A_mod p a ∧ ∀ f ∈ IrredLe p ((j - 1) / 24), ¬ (BJ.1 * BJ.2 * f ∣ A_mod p a)) :=
            prob_bUnion_le M n _ _
      _ ≤ _ := Finset.sum_le_sum (fun j _ => prob_bUnion_le M n (cands j) _)
  -- Apply brun_sieve_single to each term
  have hsieve_all : ∑ j ∈ Finset.Icc 1 m, ∑ BJ ∈ cands j,
        prob M n (fun a => BJ.1 * BJ.2 ∣ A_mod p a ∧ ∀ f ∈ IrredLe p ((j - 1) / 24), ¬ (BJ.1 * BJ.2 * f ∣ A_mod p a)) ≤
      (∑ j ∈ Finset.Icc 1 m, ∑ BJ ∈ cands j,
        (2 / normP p (BJ.1 * BJ.2)) * ∏ f ∈ IrredLe p ((j - 1) / 24), (1 - 1 / normP p f)) +
      (∑ j ∈ Finset.Icc 1 m, ∑ BJ ∈ cands j,
        ∑ S ∈ (IrredLe p ((j - 1) / 24)).powerset.filter (fun S => S.card ≤ 2 * v j),
          |prob M n (fun a => BJ.1 * BJ.2 * (∏ f ∈ S, f) ∣ A_mod p a) - 1 / normP p (BJ.1 * BJ.2 * ∏ f ∈ S, f)|) := by
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_le_sum; intro j _
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_le_sum; intro BJ hBJ
    have hBJm : (BJ.1 * BJ.2).Monic := by
      have hp := Finset.mem_product.mp (Finset.mem_filter.mp hBJ).1
      exact (Finset.mem_filter.mp hp.1).2.1.1.mul (mem_IrredPoly.mp (Finset.mem_filter.mp hp.2).1).1
    exact brun_sieve_single hM hn hBJm (IrredLe p ((j - 1) / 24)) Finset.Subset.rfl (hv_ok j)
  -- Step 3: Bound Main Term ≤ exp 20 / m
  have hMain : ∑ j ∈ Finset.Icc 1 m, ∑ BJ ∈ cands j,
        (2 / normP p (BJ.1 * BJ.2)) * ∏ f ∈ IrredLe p ((j - 1) / 24), (1 - 1 / normP p f) ≤
      Real.exp 20 / (m : ℝ) := by
    -- For each j, ∏_{IrredLe p ((j-1)/24)} (1 - 1/normP) ≤ 2 / ((j-1)/24 + 1) ≤ 48 / j
    have hprod_j : ∀ j ∈ Finset.Icc 1 m,
        ∏ f ∈ IrredLe p ((j - 1) / 24), (1 - 1 / normP p f) ≤ 48 / (j : ℝ) := by
      intro j hj
      have hj1 : 1 ≤ j := (Finset.mem_Icc.mp hj).1
      have h1 := prod_one_sub_inv_normP_le p ((j - 1) / 24)
      have h2 : (j : ℝ) ≤ 24 * (((j - 1) / 24 : ℕ) + 1 : ℝ) := by
        have : j ≤ 24 * ((j - 1) / 24 + 1) := by omega
        exact_mod_cast this
      have hjpos : (0 : ℝ) < j := Nat.cast_pos.mpr hj1
      have hdpos : (0 : ℝ) < (((j - 1) / 24 : ℕ) + 1 : ℝ) := by positivity
      calc _ ≤ 2 / (((j - 1) / 24 : ℕ) + 1 : ℝ) := h1
        _ ≤ 48 / (j : ℝ) := by rw [div_le_div_iff₀ hdpos hjpos]; linarith
    -- For each j, ∑_{B j-smooth, ω(B) = K-1} 1/normP B ≤ 3^{-(K-1)} * exp(3 (1 + log j) + 6)
    have hsumB_j : ∀ j ∈ Finset.Icc 1 m,
        ∑ B ∈ (MonicPolyLe p K_deg).filter (fun B => IsSmooth j B ∧ omegaP B = K - 1), 1 / normP p B ≤
          Real.exp (-(3 * Real.log 3) * (1 + Real.log m) + 3 * Real.log j + 11) := by
      intro j hj
      have hj1 : 1 ≤ j := (Finset.mem_Icc.mp hj).1
      set SB := (MonicPolyLe p K_deg).filter (fun B => IsSmooth j B ∧ omegaP B = K - 1)
      have hrank : ∑ B ∈ SB, 1 / normP p B ≤
          (3 : ℝ) ^ (-((K - 1 : ℕ) : ℤ)) * ∑ B ∈ SB, (3 : ℝ) ^ omegaP B / normP p B := by
        rw [Finset.mul_sum]
        apply Finset.sum_le_sum; intro B hB
        have hom : omegaP B = K - 1 := (Finset.mem_filter.mp hB).2.2
        rw [hom, zpow_neg, zpow_natCast]
        have h3ne : ((3 : ℝ) ^ (K - 1)) ≠ 0 := by positivity
        field_simp; rfl
      -- Weighted Euler product with w_pp f 0 = 1, w_pp f k = 3 / (normP p f)^k for k ≥ 1
      let w_pp : (ZMod p)[X] → ℕ → ℝ := fun f k => if k = 0 then 1 else 3 / (normP p f) ^ k
      let U : (ZMod p)[X] → ℝ := fun f => 1 + 3 / normP p f + 6 / (normP p f) ^ 2
      have heul := sum_weighted_smooth_le_euler_prod (IrredLe p j)
        (fun f hf => ⟨(mem_IrredLe.mp hf).1, (mem_IrredLe.mp hf).2.2.2.1, (mem_IrredLe.mp hf).2.1⟩)
        SB (fun B hB => ⟨(Finset.mem_filter.mp hB).2.1.1, fun f hf => mem_IrredLe_of_isSmooth (Finset.mem_filter.mp hB).2.1 hf⟩)
        w_pp (fun _ _ => by simp [w_pp])
        (fun f _ k => by dsimp only [w_pp]; split_ifs <;> [norm_num; exact div_nonneg (by norm_num) (pow_nonneg (normP_nonneg f) k)])
        U (fun f hf N => by
          have h2 : (2 : ℝ) ≤ normP p f := two_le_normP_of_pos_deg (mem_IrredLe.mp hf).2.1
          have hx0 : 0 ≤ 1 / normP p f := div_nonneg zero_le_one (normP_nonneg f)
          have hx1 : 1 / normP p f ≤ 1 / 2 := by rw [div_le_div_iff₀ (normP_pos f) (by norm_num)]; linarith
          have hsplit : ∑ k ∈ Finset.range (N + 1), w_pp f k =
              1 + 3 * ∑ k ∈ Finset.Ico 1 (N + 1), (1 / normP p f) ^ k := by
            rw [Finset.sum_range_succ']
            simp only [w_pp, ↓reduceIte, add_comm (1 : ℝ)]
            congr 1
            rw [Finset.mul_sum]
            refine Finset.sum_bij (fun k _ => k + 1) ?_ ?_ ?_ ?_
            · intro k hk; rw [Finset.mem_Ico]; rw [Finset.mem_range] at hk; omega
            · intro a _ b _ h; omega
            · intro b hb; rw [Finset.mem_Ico] at hb; exact ⟨b - 1, Finset.mem_range.mpr (by omega), by omega⟩
            · intro k _; simp [div_eq_mul_inv]
          rw [hsplit]
          -- ∑_{k=1}^N x^k ≤ x / (1 - x) ≤ x + 2 x^2 (since x ≤ 1/2)
          have hgeom : ∑ k ∈ Finset.Ico 1 (N + 1), (1 / normP p f) ^ k ≤
              1 / normP p f + 2 * (1 / normP p f) ^ 2 := by
            have h1 : ∑ k ∈ Finset.Ico 1 (N + 1), (1 / normP p f) ^ k =
                (∑ k ∈ Finset.range (N + 1), (1 / normP p f) ^ k) - 1 := by
              rw [Finset.sum_range_eq_add_Ico _ (Nat.succ_pos N)]; simp
            rw [h1, geom_sum_eq (by linarith)]
            have hsub : 0 < 1 - 1 / normP p f := by linarith
            have hrew : ((1 / normP p f) ^ (N + 1) - 1) / (1 / normP p f - 1) - 1 =
                ((1 / normP p f) - (1 / normP p f) ^ (N + 1)) / (1 - 1 / normP p f) := by
              set x := 1 / normP p f
              have hne1 : x - 1 ≠ 0 := by linarith
              have hne2 : 1 - x ≠ 0 := by linarith
              field_simp; ring
            rw [hrew, div_le_iff₀ hsub]
            have hpow_nn : 0 ≤ (1 / normP p f) ^ (N + 1) := pow_nonneg hx0 _
            nlinarith
          have hsq : (1 / normP p f) ^ 2 = 1 / (normP p f) ^ 2 := by simp
          dsimp only [U]
          have hmul3 : 3 * (1 / normP p f + 2 * (1 / normP p f) ^ 2) = 3 / normP p f + 6 / (normP p f) ^ 2 := by rw [hsq]; ring
          linarith)
      have hwt_eq : ∑ B ∈ SB, (3 : ℝ) ^ omegaP B / normP p B =
          ∑ B ∈ SB, ∏ f ∈ IrredLe p j, w_pp f ((UniqueFactorizationMonoid.normalizedFactors B).count f) := by
        apply Finset.sum_congr rfl; intro B hB
        have hBs : IsSmooth j B := (Finset.mem_filter.mp hB).2.1
        have hnum : (3 : ℝ) ^ omegaP B =
            ∏ f ∈ IrredLe p j, if (UniqueFactorizationMonoid.normalizedFactors B).count f = 0 then (1 : ℝ) else 3 := by
          rw [Finset.prod_ite, Finset.prod_const_one, one_mul, Finset.prod_const]
          congr 1
          unfold omegaP
          congr 1
          ext f
          simp only [Finset.mem_filter, Multiset.mem_toFinset]
          constructor
          · intro hf; exact ⟨mem_IrredLe_of_isSmooth hBs hf, Multiset.count_ne_zero.mpr hf⟩
          · rintro ⟨_, hne⟩; exact Multiset.count_ne_zero.mp hne
        have hden : normP p B =
            ∏ f ∈ IrredLe p j, (normP p f) ^ ((UniqueFactorizationMonoid.normalizedFactors B).count f) := by
          rw [normP, natDegree_eq_sum_count_of_isSmooth hBs, ← Finset.prod_pow_eq_pow_sum]
          exact Finset.prod_congr rfl (fun f _ => by rw [normP, ← pow_mul, mul_comm])
        rw [hnum, hden, ← Finset.prod_div_distrib]
        apply Finset.prod_congr rfl; intro f _
        dsimp only [w_pp]
        split_ifs with h0
        · simp [h0]
        · rfl
      have hU_le : ∏ f ∈ IrredLe p j, U f ≤ Real.exp (3 * (1 + Real.log j) + 6) := by
        calc ∏ f ∈ IrredLe p j, U f
            ≤ ∏ f ∈ IrredLe p j, Real.exp (3 / normP p f + 6 / (normP p f) ^ 2) :=
              Finset.prod_le_prod (fun f _ => by
                dsimp only [U]
                have h1 : 0 ≤ 3 / normP p f := div_nonneg (by norm_num) (normP_nonneg f)
                have h2 : 0 ≤ 6 / (normP p f) ^ 2 := div_nonneg (by norm_num) (sq_nonneg _)
                linarith)
                (fun f _ => by dsimp only [U]; linarith [Real.add_one_le_exp (3 / normP p f + 6 / (normP p f) ^ 2)])
          _ = Real.exp (3 * ∑ f ∈ IrredLe p j, 1 / normP p f + 6 * ∑ f ∈ IrredLe p j, 1 / (normP p f) ^ 2) := by
              rw [← Real.exp_sum, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
              congr 1; apply Finset.sum_congr rfl; intro f _; ring
          _ ≤ Real.exp (3 * (1 + Real.log j) + 6) := by
              apply Real.exp_le_exp.mpr
              linarith [sum_inv_normP_IrredLe_le p j hj1, sum_inv_normP_sq_IrredLe_le p j]
      have h3pow : (3 : ℝ) ^ (-((K - 1 : ℕ) : ℤ)) ≤ Real.exp (-(3 * Real.log 3) * (1 + Real.log m) + 2) := by
        have hKge : 3 * (1 + Real.log m) - 1 ≤ ((K - 1 : ℕ) : ℝ) := by
          have h1 : 3 * (1 + Real.log m) ≤ (K : ℝ) := Nat.le_ceil _
          rw [Nat.cast_sub hK_ge1, Nat.cast_one]; linarith
        have hrew : (3 : ℝ) ^ (-((K - 1 : ℕ) : ℤ)) = Real.exp (-((K - 1 : ℕ) : ℝ) * Real.log 3) := by
          rw [zpow_neg, zpow_natCast, neg_mul, Real.exp_neg, Real.exp_nat_mul, Real.exp_log (by norm_num)]
        rw [hrew]
        apply Real.exp_le_exp.mpr
        have hlog3 : Real.log 3 ≤ 2 := by
          have : (3 : ℝ) ≤ Real.exp 2 := by
            have h1 := Real.add_one_le_exp (2 : ℝ); linarith
          calc Real.log 3 ≤ Real.log (Real.exp 2) := Real.log_le_log (by norm_num) this
            _ = 2 := Real.log_exp 2
        have hlog3_pos : 0 < Real.log 3 := Real.log_pos (by norm_num)
        nlinarith
      calc ∑ B ∈ SB, 1 / normP p B
          ≤ (3 : ℝ) ^ (-((K - 1 : ℕ) : ℤ)) * Real.exp (3 * (1 + Real.log j) + 6) := by
            rw [hwt_eq] at hrank
            exact hrank.trans (mul_le_mul_of_nonneg_left (heul.trans hU_le) (by positivity))
        _ ≤ Real.exp (-(3 * Real.log 3) * (1 + Real.log m) + 2) * Real.exp (3 * (1 + Real.log j) + 6) :=
            mul_le_mul_of_nonneg_right h3pow (Real.exp_pos _).le
        _ = Real.exp (-(3 * Real.log 3) * (1 + Real.log m) + 3 * Real.log j + 11) := by
            rw [← Real.exp_add]; congr 1; ring
    -- Sum over j ∈ Icc 1 m
    have hlog3_gt : (1.09 : ℝ) < Real.log 3 := by
      -- e^(1.09) < 3? Use 3 > (1 + 1.09 + 1.09^2/2 + ...)? Simpler: e < 2.72 → e^(11/10) = e * e^(1/10) < 2.72 * 1.11?
      -- Even simpler: 3^10 = 59049 > 2.72^10? Actually (2.72)^10 = 22079 < 59049! Wait: e^10 < 2.72^10 = 22079.8 < 59049 = 3^10, so log 3 > 1!
      -- Even better: 3^11 = 177147 > 2.72^12 = 163355!! So 12 * log e < 11 * log 3 → log 3 > 12/11 = 1.0909!
      have he : Real.exp 1 < 2.72 := lt_trans Real.exp_one_lt_d9 (by norm_num)
      have h12 : Real.exp 12 < (3 : ℝ) ^ 11 := by
        have hpow : Real.exp 12 = (Real.exp 1) ^ 12 := by rw [← Real.exp_nat_mul]; norm_num
        have hlt : (Real.exp 1) ^ 12 < (2.72 : ℝ) ^ 12 := pow_lt_pow_left₀ he (Real.exp_pos 1).le (by norm_num)
        have hnum : (2.72 : ℝ) ^ 12 < (3 : ℝ) ^ 11 := by norm_num
        linarith
      have hlog := Real.log_lt_log (Real.exp_pos 12) h12
      rw [Real.log_exp, Real.log_pow] at hlog
      push_cast at hlog; linarith
    calc ∑ j ∈ Finset.Icc 1 m, ∑ BJ ∈ cands j,
            (2 / normP p (BJ.1 * BJ.2)) * ∏ f ∈ IrredLe p ((j - 1) / 24), (1 - 1 / normP p f)
        ≤ ∑ j ∈ Finset.Icc 1 m, (96 / (j : ℝ)) *
            ((∑ B ∈ (MonicPolyLe p K_deg).filter (fun B => IsSmooth j B ∧ omegaP B = K - 1), 1 / normP p B) *
             (∑ J ∈ IrredPoly p j, 1 / normP p J)) := by
          apply Finset.sum_le_sum; intro j hj
          have hsub_cands : cands j ⊆
              ((MonicPolyLe p K_deg).filter (fun B => IsSmooth j B ∧ omegaP B = K - 1)).product (IrredPoly p j) := by
            intro BJ hBJ
            have hp := Finset.mem_product.mp (Finset.mem_filter.mp hBJ).1
            exact Finset.mem_product.mpr ⟨hp.1, (Finset.mem_filter.mp hp.2).1⟩
          have h1 : ∑ BJ ∈ cands j, (2 / normP p (BJ.1 * BJ.2)) * ∏ f ∈ IrredLe p ((j - 1) / 24), (1 - 1 / normP p f) ≤
              (96 / (j : ℝ)) * ∑ BJ ∈ cands j, (1 / normP p BJ.1) * (1 / normP p BJ.2) := by
            rw [Finset.mul_sum]
            apply Finset.sum_le_sum; intro BJ hBJ
            have hp := Finset.mem_product.mp (Finset.mem_filter.mp hBJ).1
            have hBne : BJ.1 ≠ 0 := (Finset.mem_filter.mp hp.1).2.1.1.ne_zero
            have hJne : BJ.2 ≠ 0 := (mem_IrredPoly.mp (Finset.mem_filter.mp hp.2).1).1.ne_zero
            rw [normP_mul hBne hJne]
            have hprod_le := hprod_j j hj
            have hrew : (2 / (normP p BJ.1 * normP p BJ.2)) * ∏ f ∈ IrredLe p ((j - 1) / 24), (1 - 1 / normP p f) =
                (2 * ∏ f ∈ IrredLe p ((j - 1) / 24), (1 - 1 / normP p f)) * ((1 / normP p BJ.1) * (1 / normP p BJ.2)) := by ring
            rw [hrew]
            have h248 : 2 * (48 / (j : ℝ)) = 96 / (j : ℝ) := by ring
            exact mul_le_mul_of_nonneg_right (by linarith) (mul_nonneg (div_nonneg zero_le_one (normP_nonneg _)) (div_nonneg zero_le_one (normP_nonneg _)))
          have h2 : ∑ BJ ∈ cands j, (1 / normP p BJ.1) * (1 / normP p BJ.2) ≤
              (∑ B ∈ (MonicPolyLe p K_deg).filter (fun B => IsSmooth j B ∧ omegaP B = K - 1), 1 / normP p B) *
              (∑ J ∈ IrredPoly p j, 1 / normP p J) := by
            rw [Finset.sum_mul_sum, ← Finset.sum_product']
            exact Finset.sum_le_sum_of_subset_of_nonneg hsub_cands
              (fun BJ _ _ => mul_nonneg (div_nonneg zero_le_one (normP_nonneg _)) (div_nonneg zero_le_one (normP_nonneg _)))
          exact h1.trans (mul_le_mul_of_nonneg_left h2 (by positivity))
      _ ≤ ∑ j ∈ Finset.Icc 1 m, (96 / ((j : ℝ) ^ 2)) *
            Real.exp (-(3 * Real.log 3) * (1 + Real.log m) + 3 * Real.log j + 11) := by
          apply Finset.sum_le_sum; intro j hj
          have hJ_le := sum_inv_normP_IrredPoly_le p j (Finset.mem_Icc.mp hj).1
          have hB_le := hsumB_j j hj
          have hB_nn : 0 ≤ ∑ B ∈ (MonicPolyLe p K_deg).filter (fun B => IsSmooth j B ∧ omegaP B = K - 1), 1 / normP p B :=
            Finset.sum_nonneg (fun B _ => div_nonneg zero_le_one (normP_nonneg B))
          have hJ_nn : 0 ≤ ∑ J ∈ IrredPoly p j, 1 / normP p J :=
            Finset.sum_nonneg (fun J _ => div_nonneg zero_le_one (normP_nonneg J))
          have hmul : (∑ B ∈ (MonicPolyLe p K_deg).filter (fun B => IsSmooth j B ∧ omegaP B = K - 1), 1 / normP p B) *
              (∑ J ∈ IrredPoly p j, 1 / normP p J) ≤
              Real.exp (-(3 * Real.log 3) * (1 + Real.log m) + 3 * Real.log j + 11) * (1 / (j : ℝ)) :=
            mul_le_mul hB_le hJ_le hJ_nn (Real.exp_pos _).le
          have hrew : (96 / (j : ℝ)) * (Real.exp (-(3 * Real.log 3) * (1 + Real.log m) + 3 * Real.log j + 11) * (1 / (j : ℝ))) =
              (96 / ((j : ℝ) ^ 2)) * Real.exp (-(3 * Real.log 3) * (1 + Real.log m) + 3 * Real.log j + 11) := by ring
          linarith [mul_le_mul_of_nonneg_left hmul (show 0 ≤ 96 / (j : ℝ) by positivity)]
      _ ≤ ∑ j ∈ Finset.Icc 1 m, (96 * (m : ℝ)) * Real.exp (-(3 * Real.log 3) * (1 + Real.log m) + 11) := by
          apply Finset.sum_le_sum; intro j hj
          have hj1 : 1 ≤ j := (Finset.mem_Icc.mp hj).1
          have hjm : j ≤ m := (Finset.mem_Icc.mp hj).2
          have hjpos : (0 : ℝ) < j := Nat.cast_pos.mpr hj1
          have hexp_j : Real.exp (-(3 * Real.log 3) * (1 + Real.log m) + 3 * Real.log j + 11) =
              ((j : ℝ) ^ 3) * Real.exp (-(3 * Real.log 3) * (1 + Real.log m) + 11) := by
            have h1 : Real.exp (3 * Real.log j) = (j : ℝ) ^ 3 := by
              rw [show (3 : ℝ) * Real.log j = ((3 : ℕ) : ℝ) * Real.log j by norm_num,
                Real.exp_nat_mul, Real.exp_log hjpos]
            rw [← h1, ← Real.exp_add]; congr 1; ring
          rw [hexp_j]
          have hsimp : (96 / (j : ℝ) ^ 2) * ((j : ℝ) ^ 3 * Real.exp (-(3 * Real.log 3) * (1 + Real.log m) + 11)) =
              (96 * (j : ℝ)) * Real.exp (-(3 * Real.log 3) * (1 + Real.log m) + 11) := by field_simp
          rw [hsimp]
          have hjm_r : (j : ℝ) ≤ m := by exact_mod_cast hjm
          exact mul_le_mul_of_nonneg_right (by linarith) (Real.exp_pos _).le
      _ = (96 * (m : ℝ) ^ 2) * Real.exp (-(3 * Real.log 3) * (1 + Real.log m) + 11) := by
          rw [Finset.sum_const, Nat.card_Icc, Nat.add_sub_cancel, nsmul_eq_mul]; ring
      _ ≤ Real.exp 20 / (m : ℝ) := by
          -- 96 * m^3 * exp(-(3 log 3)(1 + log m) + 11) ≤ exp 20 since 3 log 3 > 3.27 > 3 and 96 < exp 5!
          rw [le_div_iff₀ hm_rpos]
          have hm3 : (m : ℝ) ^ 3 = Real.exp (3 * Real.log m) := by
            rw [show (3 : ℝ) * Real.log m = ((3 : ℕ) : ℝ) * Real.log m by norm_num,
              Real.exp_nat_mul, Real.exp_log hm_rpos]
          have h96 : (96 : ℝ) ≤ Real.exp 5 := by
            have h2 := Real.add_one_le_exp (1 : ℝ)
            have h5 : Real.exp 5 = (Real.exp 1) ^ 5 := by rw [← Real.exp_nat_mul]; norm_num
            -- e > 2.71 → 2.71^5 > 146 > 96
            have hgt : (2.71 : ℝ) < Real.exp 1 := lt_trans (by norm_num) Real.exp_one_gt_d9
            have hpow : (2.71 : ℝ) ^ 5 < (Real.exp 1) ^ 5 := pow_lt_pow_left₀ hgt (by norm_num) (by norm_num)
            have hnum : (96 : ℝ) < (2.71 : ℝ) ^ 5 := by norm_num
            linarith
          calc 96 * (m : ℝ) ^ 2 * Real.exp (-(3 * Real.log 3) * (1 + Real.log m) + 11) * (m : ℝ)
              = 96 * ((m : ℝ) ^ 3 * Real.exp (-(3 * Real.log 3) * (1 + Real.log m) + 11)) := by ring
            _ ≤ Real.exp 5 * (Real.exp (3 * Real.log m) * Real.exp (-(3 * Real.log 3) * (1 + Real.log m) + 11)) := by
                rw [← hm3]; exact mul_le_mul_of_nonneg_right h96 (by positivity)
            _ = Real.exp (5 + 3 * Real.log m - 3 * Real.log 3 * (1 + Real.log m) + 11) := by
                rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring
            _ ≤ Real.exp 20 := Real.exp_le_exp.mpr (by nlinarith)
  -- Step 4: Bound Remainder Term ≤ (2 * m)^8 * deltaP4 M n K_tot
  have hRem := omega_rem_le (M := M) (n := n) (m := m) (K_deg := K_deg) (K_tot := K_tot) i₀ hm hK
  linarith

/- Section 3.4: Lemma 9.2(b) for `τ` (`tauP > m^((201/200) * log 2)`) -/

/-- Exact telescoping identity for `N ≥ 2`:
`(1 - x) * ∑_{k=2}^N (k + 1) x^k + (N + 1) x^(N + 1) = 3 x^2 + ∑_{k=3}^N x^k`. -/
lemma sum_succ_mul_pow_telescope (x : ℝ) {N : ℕ} (hN : 2 ≤ N) :
    (1 - x) * (∑ k ∈ Finset.Ico 2 (N + 1), ((k + 1 : ℕ) : ℝ) * x ^ k) + ((N + 1 : ℕ) : ℝ) * x ^ (N + 1) =
      3 * x ^ 2 + ∑ k ∈ Finset.Ico 3 (N + 1), x ^ k := by
  induction N, hN using Nat.le_induction with
  | base =>
    have h2 : Finset.Ico 2 3 = {2} := by ext k; simp
    have h3 : Finset.Ico 3 3 = ∅ := by simp
    rw [h2, h3]; simp only [Finset.sum_singleton, Finset.sum_empty, add_zero]; ring
  | succ k hk ih =>
    have hsp2 : Finset.Ico 2 (k + 1 + 1) = insert (k + 1) (Finset.Ico 2 (k + 1)) := by
      ext j; simp only [Finset.mem_Ico, Finset.mem_insert]; omega
    have hsp3 : Finset.Ico 3 (k + 1 + 1) = insert (k + 1) (Finset.Ico 3 (k + 1)) := by
      ext j; simp only [Finset.mem_Ico, Finset.mem_insert]; omega
    rw [hsp2, Finset.sum_insert (by simp), hsp3, Finset.sum_insert (by simp)]
    have hpow : x ^ (k + 1 + 1) = x * x ^ (k + 1) := by rw [pow_succ']
    rw [hpow]; push_cast at ih ⊢; linarith

lemma sum_succ_mul_pow_tail_le' {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1 / 2) (N : ℕ) :
    ∑ k ∈ Finset.Ico 2 (N + 1), ((k + 1 : ℕ) : ℝ) * x ^ k ≤ 8 * x ^ 2 := by
  by_cases hN : N < 2
  · have hemp : Finset.Ico 2 (N + 1) = ∅ := by ext k; simp; omega
    rw [hemp, Finset.sum_empty]; positivity
  · have hN2 : 2 ≤ N := not_lt.mp hN
    have htel := sum_succ_mul_pow_telescope x hN2
    have htail_geom : ∑ k ∈ Finset.Ico 3 (N + 1), x ^ k ≤ x ^ 2 := by
      have hsub : ∑ k ∈ Finset.Ico 3 (N + 1), x ^ k =
          x ^ 3 * ∑ j ∈ Finset.range (N - 2), x ^ j := by
        rw [Finset.mul_sum]
        refine Finset.sum_bij (fun k _ => k - 3) ?_ ?_ ?_ ?_
        · intro k hk; rw [Finset.mem_Ico] at hk; exact Finset.mem_range.mpr (by omega)
        · intro a ha b hb h; rw [Finset.mem_Ico] at ha hb; omega
        · intro j hj; rw [Finset.mem_range] at hj; exact ⟨j + 3, Finset.mem_Ico.mpr (by omega), by omega⟩
        · intro k hk; rw [Finset.mem_Ico] at hk; rw [← pow_add, show 3 + (k - 3) = k by omega]
      rw [hsub]
      have hgeom : ∑ j ∈ Finset.range (N - 2), x ^ j ≤ 2 := by
        rw [geom_sum_eq (by linarith)]
        have hrew : (x ^ (N - 2) - 1) / (x - 1) = (1 - x ^ (N - 2)) / (1 - x) := by
          rw [← neg_div_neg_eq]; congr 1 <;> ring
        rw [hrew, div_le_iff₀ (by linarith)]
        have hpow_nn : 0 ≤ x ^ (N - 2) := pow_nonneg hx0 _
        nlinarith
      calc x ^ 3 * ∑ j ∈ Finset.range (N - 2), x ^ j
          ≤ x ^ 3 * 2 := mul_le_mul_of_nonneg_left hgeom (pow_nonneg hx0 3)
        _ = (2 * x) * x ^ 2 := by ring
        _ ≤ 1 * x ^ 2 := mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg x)
        _ = x ^ 2 := one_mul _
    have h1x : (1 / 2 : ℝ) ≤ 1 - x := by linarith
    have hrem_nn : 0 ≤ ((N + 1 : ℕ) : ℝ) * x ^ (N + 1) := by positivity
    nlinarith

/-- Lemma 9.2(b) for `τ`:
for `m ≥ 200` and `K_deg + 2 * ⌈3/2 + 2 log(max 11 (m/24))⌉₊ * (m/24) ≤ K_tot`,
`P(deg(smoothPart m A) ≤ K_deg ∧ ω(smoothPart m A) < ⌈3(1+log m)⌉₊ ∧ tauP(smoothPart m A) > m^((201/200)*log 2))`
`≤ Real.exp 15 * m^(-1/160400) + (2 * m)^7 * deltaP4 M n K_tot`. -/
lemma prob_tau_smoothPart_gt_le {M n m K_deg K_tot : ℕ} (i₀ : Fin 4)
    (hM : 1 ≤ M) (hn : 1 ≤ n) (hm : 200 ≤ m)
    (hK : K_deg + 2 * ⌈(3 : ℝ) / 2 + 2 * Real.log ((max 11 (m / 24) : ℕ) : ℝ)⌉₊ * (m / 24) ≤ K_tot) :
    prob M n (fun a =>
        (smoothPart m (A_mod (p4 i₀) a)).natDegree ≤ K_deg ∧
        omegaP (smoothPart m (A_mod (p4 i₀) a)) < ⌈3 * (1 + Real.log m)⌉₊ ∧
        (m : ℝ) ^ ((201 / 200 : ℝ) * Real.log 2) < (tauP (smoothPart m (A_mod (p4 i₀) a)) : ℝ)) ≤
      Real.exp 15 * (m : ℝ) ^ (-(1 / 160400 : ℝ)) + ((2 * m : ℝ) ^ 7) * deltaP4 M n K_tot := by
  set p := p4 i₀
  set K := ⌈3 * (1 + Real.log m)⌉₊
  have hm_pos : 1 ≤ m := by omega
  have hm_rpos : (0 : ℝ) < m := Nat.cast_pos.mpr hm_pos
  have hlogm_ge : (5 : ℝ) ≤ Real.log m := by
    have h200 : Real.exp 5 ≤ (m : ℝ) := by
      have he : Real.exp 1 < 2.72 := lt_trans Real.exp_one_lt_d9 (by norm_num)
      have h5 : Real.exp 5 = (Real.exp 1) ^ 5 := by rw [← Real.exp_nat_mul]; norm_num
      have hlt : (2.72 : ℝ) ^ 5 < 200 := by norm_num
      have hpow : (Real.exp 1) ^ 5 < (2.72 : ℝ) ^ 5 := pow_lt_pow_left₀ he (Real.exp_pos 1).le (by norm_num)
      have hm200 : (200 : ℝ) ≤ m := by exact_mod_cast hm
      linarith
    calc (5 : ℝ) = Real.log (Real.exp 5) := (Real.log_exp 5).symm
      _ ≤ Real.log m := Real.log_le_log (Real.exp_pos 5) h200
  let SB := (MonicPolyLe p K_deg).filter (fun B =>
    IsSmooth m B ∧ omegaP B < K ∧ (m : ℝ) ^ ((201 / 200 : ℝ) * Real.log 2) < (tauP B : ℝ))
  let v : ℕ := ⌈(3 : ℝ) / 2 + 2 * Real.log ((max 11 (m / 24) : ℕ) : ℝ)⌉₊
  have hv_ok : 4 * ∑ f ∈ IrredLe p (m / 24), 1 / normP p f ≤ (2 * v + 1 : ℝ) := by
    have hm24 : 1 ≤ m / 24 := by omega
    have hsum := sum_inv_normP_IrredLe_le p (m / 24) hm24
    have hlog_le : Real.log ((m / 24 : ℕ) : ℝ) ≤ Real.log (max (11 : ℝ) ((m / 24 : ℕ) : ℝ)) :=
      Real.log_le_log (Nat.cast_pos.mpr hm24) (le_max_right _ _)
    have hv_ge : (3 : ℝ) / 2 + 2 * Real.log ((max 11 (m / 24) : ℕ) : ℝ) ≤ (v : ℝ) := Nat.le_ceil _
    have hcast : max (11 : ℝ) ((m / 24 : ℕ) : ℝ) = ((max 11 (m / 24) : ℕ) : ℝ) := by push_cast; rfl
    rw [hcast] at hlog_le
    linarith
  have hcover : ∀ a ∈ sampleSpace M n,
      ((smoothPart m (A_mod p a)).natDegree ≤ K_deg ∧ omegaP (smoothPart m (A_mod p a)) < K ∧
        (m : ℝ) ^ ((201 / 200 : ℝ) * Real.log 2) < (tauP (smoothPart m (A_mod p a)) : ℝ)) →
      ∃ B ∈ SB, B ∣ A_mod p a ∧ ∀ f ∈ IrredLe p (m / 24), ¬ (B * f ∣ A_mod p a) := by
    intro a _ ⟨hdeg, hom, htau⟩
    let A := A_mod p a
    have hAm := A_mod_monic p a
    refine ⟨smoothPart m A, Finset.mem_filter.mpr ⟨mem_MonicPolyLe.mpr ⟨smoothPart_monic m A, hdeg⟩,
      isSmooth_smoothPart m A, hom, htau⟩, ?_, ?_⟩
    · exact ⟨roughPart m A, (smoothPart_mul_roughPart m hAm).symm⟩
    · intro f hf hdvd
      rw [← smoothPart_mul_roughPart m hAm, mul_dvd_mul_iff_left (smoothPart_monic m A).ne_zero] at hdvd
      have hf_m : f ∈ IrredLe p m := by
        rcases mem_IrredLe.mp hf with ⟨h1, h2, h3, h4, h5⟩
        exact mem_IrredLe.mpr ⟨h1, h2, h3.trans (Nat.div_le_self m 24), h4, h5⟩
      exact (isRough_iff_not_dvd_IrredLe (roughPart_monic m A)).mp (isRough_roughPart m A) f hf_m hdvd
  have hstep1 : prob M n (fun a =>
        (smoothPart m (A_mod p a)).natDegree ≤ K_deg ∧ omegaP (smoothPart m (A_mod p a)) < K ∧
        (m : ℝ) ^ ((201 / 200 : ℝ) * Real.log 2) < (tauP (smoothPart m (A_mod p a)) : ℝ)) ≤
      (∑ B ∈ SB, (2 / normP p B) * ∏ f ∈ IrredLe p (m / 24), (1 - 1 / normP p f)) +
      (∑ B ∈ SB, ∑ S ∈ (IrredLe p (m / 24)).powerset.filter (fun S => S.card ≤ 2 * v),
          |prob M n (fun a => B * (∏ f ∈ S, f) ∣ A_mod p a) - 1 / normP p (B * ∏ f ∈ S, f)|) := by
    rw [← Finset.sum_add_distrib]
    calc _ ≤ ∑ B ∈ SB, prob M n (fun a => B ∣ A_mod p a ∧ ∀ f ∈ IrredLe p (m / 24), ¬ (B * f ∣ A_mod p a)) :=
            (prob_mono M n hcover).trans (prob_bUnion_le M n SB _)
      _ ≤ _ := Finset.sum_le_sum (fun B hB =>
            brun_sieve_single hM hn (Finset.mem_filter.mp hB).2.1.1 (IrredLe p (m / 24)) Finset.Subset.rfl hv_ok)
  -- Step 2: Main term bound via Rankin's trick with t = 401/400
  have hMain : ∑ B ∈ SB, (2 / normP p B) * ∏ f ∈ IrredLe p (m / 24), (1 - 1 / normP p f) ≤
      Real.exp 15 * (m : ℝ) ^ (-(1 / 160400 : ℝ)) := by
    set t : ℝ := 401 / 400
    set s : ℝ := Real.log t
    set α : ℝ := s / Real.log 2
    have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
    have hs_pos : 0 < s := Real.log_pos (by norm_num)
    have hs_ge : (1 / 401 : ℝ) ≤ s := by
      have h1 := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 400 / 401 by norm_num)
      have hneg : -Real.log (400 / 401 : ℝ) = Real.log (401 / 400 : ℝ) := by rw [← Real.log_inv, inv_div]
      linarith
    have hα_pos : 0 < α := div_pos hs_pos hlog2_pos
    have hα_le1 : α ≤ 1 := by
      rw [div_le_one hlog2_pos]
      exact Real.log_le_log (by norm_num) (by norm_num)
    have hprod_le : ∏ f ∈ IrredLe p (m / 24), (1 - 1 / normP p f) ≤ 48 / (m : ℝ) := by
      have h1 := prod_one_sub_inv_normP_le p (m / 24)
      have h2 : (m : ℝ) ≤ 24 * ((m / 24 : ℕ) + 1 : ℝ) := by
        have : m ≤ 24 * (m / 24 + 1) := by omega
        exact_mod_cast this
      calc _ ≤ 2 / ((m / 24 : ℕ) + 1 : ℝ) := h1
        _ ≤ 48 / (m : ℝ) := by rw [div_le_div_iff₀ (by positivity) hm_rpos]; linarith
    have hrank : ∑ B ∈ SB, 1 / normP p B ≤
        (m : ℝ) ^ (-((201 / 200 : ℝ) * s)) * ∑ B ∈ SB, ((tauP B : ℝ) ^ α) / normP p B := by
      rw [Finset.mul_sum]
      apply Finset.sum_le_sum; intro B hB
      have htau := (Finset.mem_filter.mp hB).2.2.2
      have hpow : (m : ℝ) ^ ((201 / 200 : ℝ) * s) ≤ (tauP B : ℝ) ^ α := by
        have h1 : (m : ℝ) ^ ((201 / 200 : ℝ) * s) = ((m : ℝ) ^ ((201 / 200 : ℝ) * Real.log 2)) ^ α := by
          rw [← Real.rpow_mul hm_rpos.le]; congr 1; simp only [α]; field_simp
        rw [h1]
        exact Real.rpow_le_rpow (Real.rpow_nonneg hm_rpos.le _) htau.le hα_pos.le
      have hge1 : 1 ≤ (m : ℝ) ^ (-((201 / 200 : ℝ) * s)) * (tauP B : ℝ) ^ α := by
        rw [Real.rpow_neg hm_rpos.le, ← div_eq_inv_mul, one_le_div (Real.rpow_pos_of_pos hm_rpos _)]
        exact hpow
      have hmul := mul_le_mul_of_nonneg_right hge1 (div_nonneg zero_le_one (normP_nonneg B))
      have hrew : (m : ℝ) ^ (-((201 / 200 : ℝ) * s)) * (tauP B : ℝ) ^ α * (1 / normP p B) =
          (m : ℝ) ^ (-((201 / 200 : ℝ) * s)) * ((tauP B : ℝ) ^ α / normP p B) := by ring
      linarith
    let w_pp : (ZMod p)[X] → ℕ → ℝ := fun f k => ((k + 1 : ℕ) : ℝ) ^ α / (normP p f) ^ k
    let U : (ZMod p)[X] → ℝ := fun f => 1 + t / normP p f + 8 / (normP p f) ^ 2
    have heul := sum_weighted_smooth_le_euler_prod (IrredLe p m)
      (fun f hf => ⟨(mem_IrredLe.mp hf).1, (mem_IrredLe.mp hf).2.2.2.1, (mem_IrredLe.mp hf).2.1⟩)
      SB (fun B hB => ⟨(Finset.mem_filter.mp hB).2.1.1, fun f hf => mem_IrredLe_of_isSmooth (Finset.mem_filter.mp hB).2.1 hf⟩)
      w_pp (fun _ _ => by simp [w_pp])
      (fun f _ k => div_nonneg (Real.rpow_nonneg (by positivity) α) (pow_nonneg (normP_nonneg f) k))
      U (fun f hf N => by
        have h2 : (2 : ℝ) ≤ normP p f := two_le_normP_of_pos_deg (mem_IrredLe.mp hf).2.1
        have hx0 : 0 ≤ 1 / normP p f := div_nonneg zero_le_one (normP_nonneg f)
        have hx1 : 1 / normP p f ≤ 1 / 2 := by rw [div_le_div_iff₀ (normP_pos f) (by norm_num)]; linarith
        have h2pow : ((2 : ℕ) : ℝ) ^ α = t := by
          rw [Nat.cast_ofNat, Real.rpow_def_of_pos (by norm_num)]
          have : Real.log 2 * α = s := by simp only [α]; field_simp
          rw [this, Real.exp_log (by norm_num)]
        -- Split range (N + 1) into {0}, {1}, and Ico 2 (N + 1)
        by_cases hN0 : N = 0
        · subst hN0
          simp only [Finset.sum_range_one, w_pp, U, zero_add, Nat.cast_one, Real.one_rpow, pow_zero, div_one]
          have h1 : 0 ≤ t / normP p f := div_nonneg (by positivity) (normP_nonneg f)
          have h2' : 0 ≤ 8 / (normP p f) ^ 2 := div_nonneg (by norm_num) (sq_nonneg _)
          linarith
        · have hN1 : 1 ≤ N := Nat.one_le_iff_ne_zero.mpr hN0
          have hsp : ∑ k ∈ Finset.range (N + 1), w_pp f k =
              w_pp f 0 + w_pp f 1 + ∑ k ∈ Finset.Ico 2 (N + 1), w_pp f k := by
            rw [← Finset.sum_range_add_sum_Ico (w_pp f) (by omega : 2 ≤ N + 1)]
            rw [Finset.sum_range_succ, Finset.sum_range_one]
          rw [hsp]
          have hw0 : w_pp f 0 = 1 := by simp [w_pp]
          have hw1 : w_pp f 1 = t / normP p f := by
            dsimp only [w_pp]; rw [pow_one]; norm_num; rw [show (2 : ℝ) ^ α = t by exact_mod_cast h2pow]
          have htail_le : ∑ k ∈ Finset.Ico 2 (N + 1), w_pp f k ≤ 8 / (normP p f) ^ 2 := by
            calc ∑ k ∈ Finset.Ico 2 (N + 1), w_pp f k
                ≤ ∑ k ∈ Finset.Ico 2 (N + 1), ((k + 1 : ℕ) : ℝ) * (1 / normP p f) ^ k := by
                  apply Finset.sum_le_sum; intro k _
                  dsimp only [w_pp]
                  rw [one_div_pow, div_eq_mul_inv, div_eq_mul_inv, one_mul]
                  apply mul_le_mul_of_nonneg_right _ (inv_nonneg.mpr (pow_nonneg (normP_nonneg f) k))
                  have hge1 : (1 : ℝ) ≤ ((k + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos k
                  calc ((k + 1 : ℕ) : ℝ) ^ α ≤ ((k + 1 : ℕ) : ℝ) ^ (1 : ℝ) :=
                        Real.rpow_le_rpow_of_exponent_le hge1 hα_le1
                    _ = ((k + 1 : ℕ) : ℝ) := Real.rpow_one _
              _ ≤ 8 * (1 / normP p f) ^ 2 := sum_succ_mul_pow_tail_le' hx0 hx1 N
              _ = 8 / (normP p f) ^ 2 := by ring
          dsimp only [U]
          linarith)
    have hwt_eq : ∑ B ∈ SB, ((tauP B : ℝ) ^ α) / normP p B =
        ∑ B ∈ SB, ∏ f ∈ IrredLe p m, w_pp f ((UniqueFactorizationMonoid.normalizedFactors B).count f) := by
      apply Finset.sum_congr rfl; intro B hB
      have hBs : IsSmooth m B := (Finset.mem_filter.mp hB).2.1
      have htau_prod : (tauP B : ℝ) = ∏ f ∈ IrredLe p m, (((UniqueFactorizationMonoid.normalizedFactors B).count f + 1 : ℕ) : ℝ) := by
        unfold tauP
        rw [Nat.cast_prod]
        apply Finset.prod_subset
        · intro f hf; exact mem_IrredLe_of_isSmooth hBs (Multiset.mem_toFinset.mp hf)
        · intro f _ hf
          simp [Multiset.count_eq_zero.mpr (mt Multiset.mem_toFinset.mpr hf)]
      have hnum : (tauP B : ℝ) ^ α =
          ∏ f ∈ IrredLe p m, (((UniqueFactorizationMonoid.normalizedFactors B).count f + 1 : ℕ) : ℝ) ^ α := by
        rw [htau_prod, Real.finsetProd_rpow _ _ (fun f _ => by positivity)]
      have hden : normP p B =
          ∏ f ∈ IrredLe p m, (normP p f) ^ ((UniqueFactorizationMonoid.normalizedFactors B).count f) := by
        rw [normP, natDegree_eq_sum_count_of_isSmooth hBs, ← Finset.prod_pow_eq_pow_sum]
        exact Finset.prod_congr rfl (fun f _ => by rw [normP, ← pow_mul, mul_comm])
      rw [hnum, hden, ← Finset.prod_div_distrib]
    have hU_le : ∏ f ∈ IrredLe p m, U f ≤ Real.exp (t + 8) * (m : ℝ) ^ t := by
      calc ∏ f ∈ IrredLe p m, U f
          ≤ ∏ f ∈ IrredLe p m, Real.exp (t / normP p f + 8 / (normP p f) ^ 2) :=
            Finset.prod_le_prod (fun f _ => by
              dsimp only [U]
              have h1 : 0 ≤ t / normP p f := div_nonneg (by positivity) (normP_nonneg f)
              have h2 : 0 ≤ 8 / (normP p f) ^ 2 := div_nonneg (by norm_num) (sq_nonneg _)
              linarith)
              (fun f _ => by dsimp only [U]; linarith [Real.add_one_le_exp (t / normP p f + 8 / (normP p f) ^ 2)])
        _ = Real.exp (t * ∑ f ∈ IrredLe p m, 1 / normP p f + 8 * ∑ f ∈ IrredLe p m, 1 / (normP p f) ^ 2) := by
            rw [← Real.exp_sum, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
            congr 1; apply Finset.sum_congr rfl; intro f _; ring
        _ ≤ Real.exp (t * (1 + Real.log m) + 8) := by
            apply Real.exp_le_exp.mpr
            have h1 := sum_inv_normP_IrredLe_le p m hm_pos
            have h2 := sum_inv_normP_sq_IrredLe_le p m
            have htpos : (0 : ℝ) < t := by positivity
            nlinarith
        _ = Real.exp (t + 8) * (m : ℝ) ^ t := by
            rw [Real.rpow_def_of_pos hm_rpos, ← Real.exp_add]; congr 1; ring
    have h96 : (96 : ℝ) ≤ Real.exp 5 := by
      have h5 : Real.exp 5 = (Real.exp 1) ^ 5 := by rw [← Real.exp_nat_mul]; norm_num
      have hgt : (2.71 : ℝ) < Real.exp 1 := lt_trans (by norm_num) Real.exp_one_gt_d9
      have hpow : (2.71 : ℝ) ^ 5 < (Real.exp 1) ^ 5 := pow_lt_pow_left₀ hgt (by norm_num) (by norm_num)
      have hnum : (96 : ℝ) < (2.71 : ℝ) ^ 5 := by norm_num
      linarith
    calc ∑ B ∈ SB, (2 / normP p B) * ∏ f ∈ IrredLe p (m / 24), (1 - 1 / normP p f)
        ≤ (96 / (m : ℝ)) * ∑ B ∈ SB, 1 / normP p B := by
          rw [Finset.mul_sum]
          apply Finset.sum_le_sum; intro B _
          have hrew : (2 / normP p B) * ∏ f ∈ IrredLe p (m / 24), (1 - 1 / normP p f) =
              (2 * ∏ f ∈ IrredLe p (m / 24), (1 - 1 / normP p f)) * (1 / normP p B) := by ring
          rw [hrew]
          have h248 : 2 * (48 / (m : ℝ)) = 96 / (m : ℝ) := by ring
          exact mul_le_mul_of_nonneg_right (by linarith) (div_nonneg zero_le_one (normP_nonneg B))
      _ ≤ (96 / (m : ℝ)) * ((m : ℝ) ^ (-((201 / 200 : ℝ) * s)) * (Real.exp (t + 8) * (m : ℝ) ^ t)) := by
          apply mul_le_mul_of_nonneg_left _ (by positivity)
          rw [hwt_eq] at hrank
          exact hrank.trans (mul_le_mul_of_nonneg_left (heul.trans hU_le) (Real.rpow_nonneg hm_rpos.le _))
      _ = (96 * Real.exp (t + 8)) * (m : ℝ) ^ (t - 1 - (201 / 200 : ℝ) * s) := by
          have hm1 : (m : ℝ) ^ (-1 : ℝ) = 1 / (m : ℝ) := by rw [Real.rpow_neg_one, one_div]
          have hrpow : (m : ℝ) ^ (t - 1 - (201 / 200 : ℝ) * s) =
              (1 / (m : ℝ)) * (m : ℝ) ^ (-((201 / 200 : ℝ) * s)) * (m : ℝ) ^ t := by
            rw [← hm1, ← Real.rpow_add hm_rpos, ← Real.rpow_add hm_rpos]; congr 1; ring
          rw [hrpow]; ring
      _ ≤ Real.exp 15 * (m : ℝ) ^ (-(1 / 160400 : ℝ)) := by
          have hconst : 96 * Real.exp (t + 8) ≤ Real.exp 15 := by
            calc 96 * Real.exp (t + 8) ≤ Real.exp 5 * Real.exp (t + 8) :=
                  mul_le_mul_of_nonneg_right h96 (Real.exp_pos _).le
              _ = Real.exp (5 + t + 8) := by rw [← Real.exp_add]; congr 1; ring
              _ ≤ Real.exp 15 := Real.exp_le_exp.mpr (by norm_num [t])
          have hexp : t - 1 - (201 / 200 : ℝ) * s ≤ -(1 / 160400 : ℝ) := by
            norm_num [t]; linarith
          have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast hm_pos
          exact mul_le_mul hconst (Real.rpow_le_rpow_of_exponent_le hm1 hexp)
            (Real.rpow_nonneg hm_rpos.le _) (Real.exp_pos _).le
  -- Step 3: Remainder term ≤ (2 * m)^7 * deltaP4 M n K_tot
  have hRem : ∑ B ∈ SB, ∑ S ∈ (IrredLe p (m / 24)).powerset.filter (fun S => S.card ≤ 2 * v),
        |prob M n (fun a => B * (∏ f ∈ S, f) ∣ A_mod p a) - 1 / normP p (B * ∏ f ∈ S, f)| ≤
      ((2 * m : ℝ) ^ 7) * deltaP4 M n K_tot := by
    let P := SB.product ((IrredLe p (m / 24)).powerset.filter (fun S => S.card ≤ 2 * v))
    let toD : (ZMod p)[X] × Finset (ZMod p)[X] → (ZMod p)[X] := fun x => x.1 * ∏ f ∈ x.2, f
    rw [← Finset.sum_product']
    have hfiber : ∑ x ∈ P, |prob M n (fun a => toD x ∣ A_mod p a) - 1 / normP p (toD x)| =
        ∑ D ∈ P.image toD, ((P.filter (fun x => toD x = D)).card : ℝ) *
          |prob M n (fun a => D ∣ A_mod p a) - 1 / normP p D| := by
      rw [← Finset.sum_fiberwise_of_maps_to (g := toD) (fun x hx => Finset.mem_image_of_mem toD hx)]
      apply Finset.sum_congr rfl; intro D _
      calc ∑ x ∈ P.filter (fun x => toD x = D), |prob M n (fun a => toD x ∣ A_mod p a) - 1 / normP p (toD x)|
          = ∑ _x ∈ P.filter (fun x => toD x = D), |prob M n (fun a => D ∣ A_mod p a) - 1 / normP p D| :=
            Finset.sum_congr rfl (fun x hx => by rw [(Finset.mem_filter.mp hx).2])
        _ = _ := by rw [Finset.sum_const, nsmul_eq_mul]
    change ∑ x ∈ P, |prob M n (fun a => toD x ∣ A_mod p a) - 1 / normP p (toD x)| ≤ _
    rw [hfiber]
    have hcard_fiber : ∀ D ∈ P.image toD, ((P.filter (fun x => toD x = D)).card : ℝ) ≤ (2 * m : ℝ) ^ 7 := by
      intro D hD
      rcases Finset.mem_image.mp hD with ⟨x0, hx0, rfl⟩
      have hx0p := Finset.mem_product.mp hx0
      have hB0m : x0.1.Monic := (Finset.mem_filter.mp hx0p.1).2.1.1
      have hB0om : omegaP x0.1 < K := (Finset.mem_filter.mp hx0p.1).2.2.1
      have hS0p := Finset.mem_filter.mp hx0p.2
      have hS0ir : ∀ f ∈ x0.2, f.Monic ∧ Irreducible f := fun f hf =>
        ⟨(mem_IrredLe.mp (Finset.mem_powerset.mp hS0p.1 hf)).1,
         (mem_IrredLe.mp (Finset.mem_powerset.mp hS0p.1 hf)).2.2.2.1⟩
      have hG0m : (∏ f ∈ x0.2, f).Monic := monic_prod_of_monic _ _ (fun f hf => (hS0ir f hf).1)
      have hDm : (toD x0).Monic := hB0m.mul hG0m
      have hfib_le : (P.filter (fun x => toD x = toD x0)).card ≤ 2 ^ omegaP (toD x0) := by
        apply card_factorizations_squarefree_le (toD x0) hDm
        intro x hx
        rcases Finset.mem_filter.mp hx with ⟨hxP, hxEq⟩
        have hxp := Finset.mem_product.mp hxP
        exact ⟨(Finset.mem_filter.mp hxp.1).2.1.1,
          fun f hf => ⟨(mem_IrredLe.mp (Finset.mem_powerset.mp (Finset.mem_filter.mp hxp.2).1 hf)).1,
                       (mem_IrredLe.mp (Finset.mem_powerset.mp (Finset.mem_filter.mp hxp.2).1 hf)).2.2.2.1⟩,
          hxEq⟩
      have hom_G0 : omegaP (∏ f ∈ x0.2, f) ≤ x0.2.card := by
        unfold omegaP
        have hnf : UniqueFactorizationMonoid.normalizedFactors (∏ f ∈ x0.2, f) = x0.2.val := by
          rw [Finset.prod_eq_multiset_prod, Multiset.map_id']
          exact normalizedFactors_of_monic_prod x0.2.val (fun f hf => hS0ir f hf)
        rw [hnf]
        exact Multiset.toFinset_card_le x0.2.val
      have hom_D_le : omegaP (toD x0) ≤ K + 2 * v := by
        change omegaP (x0.1 * ∏ f ∈ x0.2, f) ≤ K + 2 * v
        have h1 := omegaP_mul_le hB0m hG0m
        omega
      have hom_real : (omegaP (toD x0) : ℝ) ≤ 7 * Real.log m + 9 := by
        have hK_lt : (K : ℝ) < 3 * (1 + Real.log m) + 1 := Nat.ceil_lt_add_one (by linarith)
        have hlog_max_nn : 0 ≤ Real.log ((max 11 (m / 24) : ℕ) : ℝ) :=
          Real.log_nonneg (by exact_mod_cast (le_max_left 11 (m / 24) |> le_trans (by omega : 1 ≤ 11)))
        have hv_lt : (v : ℝ) < 3 / 2 + 2 * Real.log ((max 11 (m / 24) : ℕ) : ℝ) + 1 := Nat.ceil_lt_add_one (by linarith)
        have hlog_max : Real.log ((max 11 (m / 24) : ℕ) : ℝ) ≤ Real.log m :=
          Real.log_le_log (by exact_mod_cast (lt_of_lt_of_le (by omega : 0 < 11) (le_max_left 11 _))) (by exact_mod_cast (max_le (by omega) (by omega) : max 11 (m / 24) ≤ m))
        have hom_le' : (omegaP (toD x0) : ℝ) ≤ (K : ℝ) + 2 * (v : ℝ) := by exact_mod_cast hom_D_le
        linarith
      have h2pow : (2 : ℝ) ^ omegaP (toD x0) ≤ 2 ^ 9 * (m : ℝ) ^ 5 := by
        have hlog2 : Real.log 2 < 0.7 := lt_trans Real.log_two_lt_d9 (by norm_num)
        have hrew : (2 : ℝ) ^ omegaP (toD x0) = Real.exp ((omegaP (toD x0) : ℝ) * Real.log 2) := by
          rw [Real.exp_nat_mul, Real.exp_log (by norm_num)]
        have hrhs : (2 : ℝ) ^ 9 * (m : ℝ) ^ 5 = Real.exp (9 * Real.log 2 + 5 * Real.log m) := by
          rw [Real.exp_add, show (9 : ℝ) * Real.log 2 = ((9 : ℕ) : ℝ) * Real.log 2 by norm_num,
            show (5 : ℝ) * Real.log m = ((5 : ℕ) : ℝ) * Real.log m by norm_num,
            Real.exp_nat_mul, Real.exp_nat_mul, Real.exp_log (by norm_num), Real.exp_log hm_rpos]
        rw [hrew, hrhs]
        apply Real.exp_le_exp.mpr
        nlinarith [Real.log_pos (by norm_num : (1 : ℝ) < 2)]
      have hfib_r : ((P.filter (fun x => toD x = toD x0)).card : ℝ) ≤ (2 : ℝ) ^ omegaP (toD x0) := by
        exact_mod_cast hfib_le
      have hm200 : (200 : ℝ) ≤ m := by exact_mod_cast hm
      calc ((P.filter (fun x => toD x = toD x0)).card : ℝ)
          ≤ 2 ^ 9 * (m : ℝ) ^ 5 := hfib_r.trans h2pow
        _ ≤ 128 * (m : ℝ) ^ 7 := by
            have hcoef : (2 : ℝ) ^ 9 ≤ 128 * (m : ℝ) ^ 2 := by nlinarith
            nlinarith [pow_pos hm_rpos 5]
        _ = (2 * m : ℝ) ^ 7 := by ring
    have hImg_ok : ∀ D ∈ P.image toD, D.Monic ∧ D.natDegree ≤ K_tot ∧ D.coeff 0 ≠ 0 := by
      intro D hD
      rcases Finset.mem_image.mp hD with ⟨x, hx, rfl⟩
      have hxp := Finset.mem_product.mp hx
      have hB_m : x.1 ∈ MonicPolyLe p K_deg := (Finset.mem_filter.mp hxp.1).1
      have hB_s : IsSmooth m x.1 := (Finset.mem_filter.mp hxp.1).2.1
      have hS_p := Finset.mem_filter.mp hxp.2
      have hS_sub : x.2 ⊆ IrredLe p (m / 24) := Finset.mem_powerset.mp hS_p.1
      have hG_m : (∏ f ∈ x.2, f).Monic := monic_prod_of_monic _ _ (fun f hf => (mem_IrredLe.mp (hS_sub hf)).1)
      have hG_c0 : (∏ f ∈ x.2, f).coeff 0 ≠ 0 := by
        have hprod_c0 : (∏ f ∈ x.2, f).coeff 0 = ∏ f ∈ x.2, f.coeff 0 := by
          induction x.2 using Finset.cons_induction with
          | empty => simp
          | cons a s ha ih => rw [Finset.prod_cons, Finset.prod_cons, Polynomial.mul_coeff_zero, ih]
        rw [hprod_c0]
        exact Finset.prod_ne_zero_iff.mpr (fun f hf => (mem_IrredLe.mp (hS_sub hf)).2.2.2.2)
      have hG_deg : (∏ f ∈ x.2, f).natDegree ≤ 2 * v * (m / 24) := by
        rw [Polynomial.natDegree_prod _ _ (fun f hf => (mem_IrredLe.mp (hS_sub hf)).1.ne_zero)]
        calc ∑ f ∈ x.2, f.natDegree
            ≤ ∑ _f ∈ x.2, (m / 24) := Finset.sum_le_sum (fun f hf => (mem_IrredLe.mp (hS_sub hf)).2.2.1)
          _ = x.2.card * (m / 24) := by simp
          _ ≤ 2 * v * (m / 24) := Nat.mul_le_mul_right _ hS_p.2
      refine ⟨hB_s.1.mul hG_m, ?_, ?_⟩
      · rw [Polynomial.natDegree_mul hB_s.1.ne_zero hG_m.ne_zero]
        have hBdeg := (mem_MonicPolyLe.mp hB_m).2
        dsimp only [v] at hG_deg
        omega
      · rw [Polynomial.mul_coeff_zero]
        exact mul_ne_zero (coeff_zero_ne_of_isSmooth hB_s) hG_c0
    calc ∑ D ∈ P.image toD, ((P.filter (fun x => toD x = D)).card : ℝ) *
            |prob M n (fun a => D ∣ A_mod p a) - 1 / normP p D|
        ≤ ∑ D ∈ P.image toD, ((2 * m : ℝ) ^ 7) * |prob M n (fun a => D ∣ A_mod p a) - 1 / normP p D| :=
          Finset.sum_le_sum (fun D hD => mul_le_mul_of_nonneg_right (hcard_fiber D hD) (abs_nonneg _))
      _ = ((2 * m : ℝ) ^ 7) * ∑ D ∈ P.image toD, |prob M n (fun a => D ∣ A_mod p a) - 1 / normP p D| :=
          (Finset.mul_sum _ _ _).symm
      _ ≤ ((2 * m : ℝ) ^ 7) * deltaP4 M n K_tot :=
          mul_le_mul_of_nonneg_left (sum_abs_prob_sub_inv_norm_single_le_deltaP4 M n K_tot i₀ (P.image toD) hImg_ok) (by positivity)
  linarith



/-
# Section 3b: Dyadic Checkpoint Lemma (BSKK23 Lemma 9.3)
-/



lemma omegaP_le_of_monic_dvd {p : ℕ} [Fact p.Prime] {B C : (ZMod p)[X]}
    (hBm : B.Monic) (hCm : C.Monic) (hdvd : B ∣ C) : omegaP B ≤ omegaP C := by
  rcases hdvd with ⟨Q, hQ⟩
  have hQm : Q.Monic := by
    have hlc := hCm.leadingCoeff
    rw [hQ, Polynomial.leadingCoeff_mul, hBm.leadingCoeff, one_mul] at hlc
    exact hlc
  unfold omegaP
  rw [hQ, normalizedFactors_mul_of_monic hBm hQm, Multiset.toFinset_add]
  exact Finset.card_le_card Finset.subset_union_left

lemma tauP_le_of_monic_dvd {p : ℕ} [Fact p.Prime] {B C : (ZMod p)[X]}
    (hBm : B.Monic) (hCm : C.Monic) (hdvd : B ∣ C) : tauP B ≤ tauP C := by
  rw [← card_monicDivisors_eq_tauP hBm, ← card_monicDivisors_eq_tauP hCm]
  apply Finset.card_le_card
  intro D hD
  rw [mem_monicDivisors hBm] at hD
  rw [mem_monicDivisors hCm]
  exact ⟨hD.1, hD.2.trans hdvd⟩

/-- Simultaneous anatomy goodness event across all 4 primes `p ∈ {2, 3, 5, 7}` and all
smoothness cutoffs `m ∈ [m_min, m_max]`. -/
def GoodAnatomy {M n : ℕ} (m_min m_max : ℕ) (a : Fin n → Fin (M + 1)) : Prop :=
  ∀ i : Fin 4, ∀ m : ℕ, m_min ≤ m → m ≤ m_max →
    (((smoothPart m (A_mod (p4 i) a)).natDegree : ℝ) ≤ 8 * (m : ℝ) * Real.log (2 * (m : ℝ))) ∧
    (omegaP (smoothPart m (A_mod (p4 i) a)) < ⌈3 * (1 + Real.log (2 * (m : ℝ)))⌉₊) ∧
    ((tauP (smoothPart m (A_mod (p4 i) a)) : ℝ) ≤ 2 * (m : ℝ) ^ ((201 / 200 : ℝ) * Real.log 2))

/-- Single-checkpoint anatomy failure bound combining Lemma 9.1 and Lemma 9.2(b) (`ω` and `τ`). -/
lemma prob_bad_checkpoint_le {M n m K_deg K_tot : ℕ} (i₀ : Fin 4)
    (hM : 1 ≤ M) (hn : 1 ≤ n) (hm : 200 ≤ m)
    (hdeg_le : 4 * Real.log m * (m : ℝ) ≤ (K_deg : ℝ))
    (hK : K_deg + 2 * ⌈(3 : ℝ) / 2 + 2 * Real.log ((max 11 (m / 24) : ℕ) : ℝ)⌉₊ * (m / 24) ≤ K_tot) :
    prob M n (fun a => ¬ (
        (((smoothPart m (A_mod (p4 i₀) a)).natDegree : ℝ) ≤ 4 * Real.log m * (m : ℝ)) ∧
        (omegaP (smoothPart m (A_mod (p4 i₀) a)) < ⌈3 * (1 + Real.log m)⌉₊) ∧
        ((tauP (smoothPart m (A_mod (p4 i₀) a)) : ℝ) ≤ (m : ℝ) ^ ((201 / 200 : ℝ) * Real.log 2)))) ≤
      Real.exp 28 * (m : ℝ) ^ (-(1 / 160400 : ℝ)) + 3 * ((2 * m : ℝ) ^ 8) * deltaP4 M n K_tot := by
  set p := p4 i₀
  have hm_pos : 1 ≤ m := by omega
  have hm_rpos : (0 : ℝ) < m := Nat.cast_pos.mpr hm_pos
  have hm_ge1 : (1 : ℝ) ≤ m := by exact_mod_cast hm_pos
  have hlogm_ge : (5 : ℝ) ≤ Real.log m := by
    have h200 : Real.exp 5 ≤ (m : ℝ) := by
      have he : Real.exp 1 < 2.72 := lt_trans Real.exp_one_lt_d9 (by norm_num)
      have h5 : Real.exp 5 = (Real.exp 1) ^ 5 := by rw [← Real.exp_nat_mul]; norm_num
      have hlt : (2.72 : ℝ) ^ 5 < 200 := by norm_num
      have hpow : (Real.exp 1) ^ 5 < (2.72 : ℝ) ^ 5 := pow_lt_pow_left₀ he (Real.exp_pos 1).le (by norm_num)
      have hm200 : (200 : ℝ) ≤ m := by exact_mod_cast hm
      linarith
    calc (5 : ℝ) = Real.log (Real.exp 5) := (Real.log_exp 5).symm
      _ ≤ Real.log m := Real.log_le_log (Real.exp_pos 5) h200
  -- Split failure into 3 disjoint-cascading events
  let E1 (a : Fin n → Fin (M + 1)) : Prop :=
    4 * Real.log m * (m : ℝ) < ((smoothPart m (A_mod p a)).natDegree : ℝ)
  let E2 (a : Fin n → Fin (M + 1)) : Prop :=
    (smoothPart m (A_mod p a)).natDegree ≤ K_deg ∧
      ⌈3 * (1 + Real.log m)⌉₊ ≤ omegaP (smoothPart m (A_mod p a))
  let E3 (a : Fin n → Fin (M + 1)) : Prop :=
    (smoothPart m (A_mod p a)).natDegree ≤ K_deg ∧
      omegaP (smoothPart m (A_mod p a)) < ⌈3 * (1 + Real.log m)⌉₊ ∧
      (m : ℝ) ^ ((201 / 200 : ℝ) * Real.log 2) < (tauP (smoothPart m (A_mod p a)) : ℝ)
  have hcov : ∀ a ∈ sampleSpace M n,
      ¬ ((((smoothPart m (A_mod p a)).natDegree : ℝ) ≤ 4 * Real.log m * (m : ℝ)) ∧
         (omegaP (smoothPart m (A_mod p a)) < ⌈3 * (1 + Real.log m)⌉₊) ∧
         ((tauP (smoothPart m (A_mod p a)) : ℝ) ≤ (m : ℝ) ^ ((201 / 200 : ℝ) * Real.log 2))) →
      E1 a ∨ E2 a ∨ E3 a := by
    intro a _ hnot
    by_cases h1 : 4 * Real.log m * (m : ℝ) < ((smoothPart m (A_mod p a)).natDegree : ℝ)
    · exact Or.inl h1
    · push Not at h1
      have hdegK : (smoothPart m (A_mod p a)).natDegree ≤ K_deg := by
        exact_mod_cast h1.trans hdeg_le
      by_cases h2 : ⌈3 * (1 + Real.log m)⌉₊ ≤ omegaP (smoothPart m (A_mod p a))
      · exact Or.inr (Or.inl ⟨hdegK, h2⟩)
      · push Not at h2
        have h3 : (m : ℝ) ^ ((201 / 200 : ℝ) * Real.log 2) < (tauP (smoothPart m (A_mod p a)) : ℝ) := by
          by_contra hle; push Not at hle; exact hnot ⟨h1, h2, hle⟩
        exact Or.inr (Or.inr ⟨hdegK, h2, h3⟩)
  have hsplit : prob M n (fun a => ¬ (
        (((smoothPart m (A_mod p a)).natDegree : ℝ) ≤ 4 * Real.log m * (m : ℝ)) ∧
        (omegaP (smoothPart m (A_mod p a)) < ⌈3 * (1 + Real.log m)⌉₊) ∧
        ((tauP (smoothPart m (A_mod p a)) : ℝ) ≤ (m : ℝ) ^ ((201 / 200 : ℝ) * Real.log 2)))) ≤
      prob M n E1 + prob M n E2 + prob M n E3 := by
    calc _ ≤ prob M n (fun a => E1 a ∨ (E2 a ∨ E3 a)) := prob_mono M n hcov
      _ ≤ prob M n E1 + prob M n (fun a => E2 a ∨ E3 a) := prob_union_le M n E1 (fun a => E2 a ∨ E3 a)
      _ ≤ prob M n E1 + (prob M n E2 + prob M n E3) := add_le_add le_rfl (prob_union_le M n E2 E3)
      _ = prob M n E1 + prob M n E2 + prob M n E3 := by ring
  -- Bound E1 via Lemma 9.1 with C = 1, u = 4 * log m
  have hE1 : prob M n E1 ≤ Real.exp 27 * (m : ℝ) ^ (-(1 / 160400 : ℝ)) + deltaP4 M n K_tot := by
    have h91 := prob_deg_smoothPart_gt_le (M := M) (n := n) (m := m) i₀
      (C := 1) (u := 4 * Real.log m) le_rfl (by have h200 : (200 : ℝ) ≤ m := Nat.cast_le.mpr hm; linarith) (by linarith)
    have hKfloor : ⌊4 * Real.log m * (m : ℝ)⌋₊ ≤ K_tot := by
      have h1 : ⌊4 * Real.log m * (m : ℝ)⌋₊ ≤ K_deg := Nat.floor_le_of_le hdeg_le
      omega
    have hdel : deltaP4 M n ⌊4 * Real.log m * (m : ℝ)⌋₊ ≤ deltaP4 M n K_tot := deltaP4_mono M n hKfloor
    have hmain1 : Real.exp (Real.exp 1 + 1 + 23) * (m : ℝ) * Real.exp (-1 * (4 * Real.log m)) ≤
        Real.exp 27 * (m : ℝ) ^ (-(1 / 160400 : ℝ)) := by
      have hexp_c : Real.exp (Real.exp 1 + 1 + 23) ≤ Real.exp 27 := by
        apply Real.exp_le_exp.mpr
        have he : Real.exp 1 < 3 := lt_trans Real.exp_one_lt_d9 (by norm_num)
        linarith
      have hmpow : (m : ℝ) * Real.exp (-1 * (4 * Real.log m)) = (m : ℝ) ^ (-3 : ℝ) := by
        calc (m : ℝ) * Real.exp (-1 * (4 * Real.log m))
            = Real.exp (Real.log m) * Real.exp (-1 * (4 * Real.log m)) := by rw [Real.exp_log hm_rpos]
          _ = Real.exp (Real.log m * -3) := by rw [← Real.exp_add]; congr 1; ring
          _ = (m : ℝ) ^ (-3 : ℝ) := (Real.rpow_def_of_pos hm_rpos _).symm
      have hrpow_le : (m : ℝ) ^ (-3 : ℝ) ≤ (m : ℝ) ^ (-(1 / 160400 : ℝ)) :=
        Real.rpow_le_rpow_of_exponent_le hm_ge1 (by norm_num)
      calc Real.exp (Real.exp 1 + 1 + 23) * (m : ℝ) * Real.exp (-1 * (4 * Real.log m))
          = Real.exp (Real.exp 1 + 1 + 23) * ((m : ℝ) * Real.exp (-1 * (4 * Real.log m))) := by ring
        _ = Real.exp (Real.exp 1 + 1 + 23) * (m : ℝ) ^ (-3 : ℝ) := by rw [hmpow]
        _ ≤ Real.exp 27 * (m : ℝ) ^ (-(1 / 160400 : ℝ)) :=
            mul_le_mul hexp_c hrpow_le (Real.rpow_nonneg hm_rpos.le _) (Real.exp_pos _).le
    linarith
  -- Bound E2 via Lemma 9.2(b) for ω
  have hE2 : prob M n E2 ≤ Real.exp 20 * (m : ℝ) ^ (-(1 / 160400 : ℝ)) + ((2 * m : ℝ) ^ 8) * deltaP4 M n K_tot := by
    have h92 := prob_omega_smoothPart_ge_three_le (M := M) (n := n) (m := m) (K_deg := K_deg) (K_tot := K_tot)
      i₀ hM hn hm hK
    have hm_inv : 1 / (m : ℝ) ≤ (m : ℝ) ^ (-(1 / 160400 : ℝ)) := by
      rw [one_div, ← Real.rpow_neg_one]
      exact Real.rpow_le_rpow_of_exponent_le hm_ge1 (by norm_num)
    have hmain2 : Real.exp 20 / (m : ℝ) ≤ Real.exp 20 * (m : ℝ) ^ (-(1 / 160400 : ℝ)) := by
      rw [div_eq_mul_one_div]
      exact mul_le_mul_of_nonneg_left hm_inv (Real.exp_pos _).le
    linarith
  -- Bound E3 via Lemma 9.2(b) for τ
  have hE3 : prob M n E3 ≤ Real.exp 15 * (m : ℝ) ^ (-(1 / 160400 : ℝ)) + ((2 * m : ℝ) ^ 7) * deltaP4 M n K_tot :=
    prob_tau_smoothPart_gt_le i₀ hM hn hm hK
  -- Clean bound for exp 27 + exp 20 + exp 15 ≤ exp 28:
  have hconst_sum' : Real.exp 27 + Real.exp 20 + Real.exp 15 ≤ Real.exp 28 := by
    have h2 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
    have h20 : Real.exp 20 ≤ (1 / 2 : ℝ) * Real.exp 27 := by
      have h7 : (2 : ℝ) ≤ Real.exp 7 := by linarith [Real.add_one_le_exp (7 : ℝ)]
      have hmul : Real.exp 20 * Real.exp 7 = Real.exp 27 := by rw [← Real.exp_add]; norm_num
      nlinarith [Real.exp_pos 20]
    have h15 : Real.exp 15 ≤ (1 / 2 : ℝ) * Real.exp 27 := by
      have h12 : (2 : ℝ) ≤ Real.exp 12 := by linarith [Real.add_one_le_exp (12 : ℝ)]
      have hmul : Real.exp 15 * Real.exp 12 = Real.exp 27 := by rw [← Real.exp_add]; norm_num
      nlinarith [Real.exp_pos 15]
    have h28 : 2 * Real.exp 27 ≤ Real.exp 28 := by
      have hmul : Real.exp 1 * Real.exp 27 = Real.exp 28 := by rw [← Real.exp_add]; norm_num
      nlinarith [Real.exp_pos 27]
    linarith
  have hdel_nn : 0 ≤ deltaP4 M n K_tot :=
    Finset.sum_nonneg (fun d _ => Finset.sum_nonneg (fun c _ => deltaP4Term_nonneg M n K_tot d c))
  have h2m_ge1 : (1 : ℝ) ≤ 2 * m := by linarith
  have hpow1 : (1 : ℝ) ≤ (2 * m : ℝ) ^ 8 := one_le_pow₀ h2m_ge1
  have hpow7 : ((2 * m : ℝ) ^ 7) ≤ (2 * m : ℝ) ^ 8 := by
    calc (2 * m : ℝ) ^ 7 = (2 * m : ℝ) ^ 7 * 1 := (mul_one _).symm
      _ ≤ (2 * m : ℝ) ^ 7 * (2 * m : ℝ) := mul_le_mul_of_nonneg_left h2m_ge1 (by positivity)
      _ = (2 * m : ℝ) ^ 8 := by ring
  have hdel_comb : deltaP4 M n K_tot + ((2 * m : ℝ) ^ 8) * deltaP4 M n K_tot + ((2 * m : ℝ) ^ 7) * deltaP4 M n K_tot ≤
      3 * ((2 * m : ℝ) ^ 8) * deltaP4 M n K_tot := by
    nlinarith
  have hmain_comb : Real.exp 27 * (m : ℝ) ^ (-(1 / 160400 : ℝ)) +
        Real.exp 20 * (m : ℝ) ^ (-(1 / 160400 : ℝ)) +
        Real.exp 15 * (m : ℝ) ^ (-(1 / 160400 : ℝ)) ≤
      Real.exp 28 * (m : ℝ) ^ (-(1 / 160400 : ℝ)) := by
    have h1 := mul_le_mul_of_nonneg_right hconst_sum' (Real.rpow_nonneg hm_rpos.le (-(1 / 160400 : ℝ)))
    linarith
  linarith

/-- Lemma 9.3: Dyadic checkpoint bound for `GoodAnatomy m_min m_max`. -/
lemma prob_bad_anatomy_le {M n m_min m_max K_deg K_tot : ℕ}
    (hM : 1 ≤ M) (hn : 1 ≤ n) (hm_min : 200 ≤ m_min) (hm_le : m_min ≤ m_max)
    (hdeg_le : 4 * Real.log (2 * (m_max : ℝ)) * (2 * (m_max : ℝ)) ≤ (K_deg : ℝ))
    (hK : K_deg + 2 * ⌈(3 : ℝ) / 2 + 2 * Real.log ((max 11 (2 * m_max / 24) : ℕ) : ℝ)⌉₊ * (2 * m_max / 24) ≤ K_tot) :
    prob M n (fun a => ¬ GoodAnatomy (M := M) (n := n) m_min m_max a) ≤
      4 * ((Nat.log 2 (m_max / m_min) + 2 : ℕ) : ℝ) *
        (Real.exp 28 * (m_min : ℝ) ^ (-(1 / 160400 : ℝ)) +
         3 * ((4 * m_max : ℝ) ^ 8) * deltaP4 M n K_tot) := by
  set J := Nat.log 2 (m_max / m_min) + 2
  let cp (j : ℕ) : ℕ := m_min * 2 ^ j
  have hm_min_pos : 0 < m_min := by omega
  have hcp_bounds : ∀ j ∈ Finset.range J, m_min ≤ cp j ∧ cp j ≤ 2 * m_max := by
    intro j hj
    rw [Finset.mem_range] at hj
    constructor
    · exact Nat.le_mul_of_pos_right m_min (by positivity)
    · by_cases hj0 : j = 0
      · subst hj0; simp [cp]; omega
      · have hle : j - 1 ≤ Nat.log 2 (m_max / m_min) := by omega
        have hpow : 2 ^ (j - 1) ≤ m_max / m_min :=
          (Nat.pow_le_pow_right (by omega : 1 ≤ 2) hle).trans
            (Nat.pow_log_le_self 2 (Nat.div_pos hm_le hm_min_pos).ne')
        have hmul : m_min * 2 ^ (j - 1) ≤ m_max := by
          calc m_min * 2 ^ (j - 1) ≤ m_min * (m_max / m_min) := Nat.mul_le_mul_left _ hpow
            _ ≤ m_max := Nat.mul_div_le m_max m_min
        have h2j : 2 ^ j = 2 * 2 ^ (j - 1) := by
          conv_lhs => rw [show j = (j - 1) + 1 by omega, pow_succ, mul_comm]
        dsimp only [cp]; rw [h2j, ← mul_assoc, mul_comm m_min 2, mul_assoc]; omega
  -- If `¬ GoodAnatomy`, then some `(i, j)` fails its checkpoint
  have hcover : ∀ a ∈ sampleSpace M n, ¬ GoodAnatomy (M := M) (n := n) m_min m_max a →
      ∃ i : Fin 4, ∃ j ∈ Finset.range J, ¬ (
        (((smoothPart (cp j) (A_mod (p4 i) a)).natDegree : ℝ) ≤ 4 * Real.log (cp j) * (cp j : ℝ)) ∧
        (omegaP (smoothPart (cp j) (A_mod (p4 i) a)) < ⌈3 * (1 + Real.log (cp j))⌉₊) ∧
        ((tauP (smoothPart (cp j) (A_mod (p4 i) a)) : ℝ) ≤ (cp j : ℝ) ^ ((201 / 200 : ℝ) * Real.log 2))) := by
    intro a _ hnot
    by_contra hall
    push Not at hall
    apply hnot
    intro i m hm1 hm2
    let j := Nat.log 2 (m / m_min) + 1
    have hj_mem : j ∈ Finset.range J := by
      rw [Finset.mem_range]
      have hdiv : m / m_min ≤ m_max / m_min := Nat.div_le_div_right hm2
      have hlog : Nat.log 2 (m / m_min) ≤ Nat.log 2 (m_max / m_min) := Nat.log_mono_right hdiv
      omega
    have hm_le_cp : m ≤ cp j := by
      have hlt : m / m_min < 2 ^ j := Nat.lt_pow_succ_log_self (by omega : 1 < 2) (m / m_min)
      have h1 : m < m_min * (m / m_min + 1) := by
        have := Nat.lt_div_mul_add (a := m) hm_min_pos
        linarith [Nat.mul_comm (m / m_min) m_min]
      have h2 : m_min * (m / m_min + 1) ≤ m_min * 2 ^ j := Nat.mul_le_mul_left _ hlt
      dsimp only [cp]; omega
    have hcp_le_2m : cp j ≤ 2 * m := by
      have hpow : 2 ^ (Nat.log 2 (m / m_min)) ≤ m / m_min :=
        Nat.pow_log_le_self 2 (Nat.div_pos hm1 hm_min_pos).ne'
      have hmul : m_min * 2 ^ (Nat.log 2 (m / m_min)) ≤ m :=
        (Nat.mul_le_mul_left _ hpow).trans (Nat.mul_div_le m m_min)
      dsimp only [cp, j]; rw [pow_succ, mul_comm _ 2, ← mul_assoc, mul_comm m_min 2, mul_assoc]; omega
    obtain ⟨hdeg_j, hom_j, htau_j⟩ := hall i j hj_mem
    have hdvd : smoothPart m (A_mod (p4 i) a) ∣ smoothPart (cp j) (A_mod (p4 i) a) :=
      smoothPart_dvd_smoothPart hm_le_cp _
    have hsm_m := smoothPart_monic m (A_mod (p4 i) a)
    have hsm_j := smoothPart_monic (cp j) (A_mod (p4 i) a)
    have hcp_pos : (0 : ℝ) < (cp j : ℝ) := by exact_mod_cast (lt_of_lt_of_le hm_min_pos (hcp_bounds j hj_mem).1)
    have hm_rpos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (lt_of_lt_of_le hm_min_pos hm1)
    have hcp_le_2m_r : (cp j : ℝ) ≤ 2 * (m : ℝ) := by exact_mod_cast hcp_le_2m
    have hlog_le : Real.log (cp j : ℝ) ≤ Real.log (2 * (m : ℝ)) := Real.log_le_log hcp_pos hcp_le_2m_r
    have hlog_nn : 0 ≤ Real.log (cp j : ℝ) := Real.log_nonneg (by exact_mod_cast (le_trans (by omega : 1 ≤ 200) (le_trans hm_min (hcp_bounds j hj_mem).1)))
    refine ⟨?_, ?_, ?_⟩
    · have h1 : ((smoothPart m (A_mod (p4 i) a)).natDegree : ℝ) ≤ ((smoothPart (cp j) (A_mod (p4 i) a)).natDegree : ℝ) := by
        exact_mod_cast Polynomial.natDegree_le_of_dvd hdvd hsm_j.ne_zero
      calc ((smoothPart m (A_mod (p4 i) a)).natDegree : ℝ)
          ≤ 4 * Real.log (cp j : ℝ) * (cp j : ℝ) := h1.trans hdeg_j
        _ ≤ 4 * Real.log (2 * (m : ℝ)) * (2 * (m : ℝ)) := by
            have hmul := mul_le_mul hlog_le hcp_le_2m_r hcp_pos.le (hlog_nn.trans hlog_le)
            linarith
        _ = 8 * (m : ℝ) * Real.log (2 * (m : ℝ)) := by ring
    · have h1 : omegaP (smoothPart m (A_mod (p4 i) a)) ≤ omegaP (smoothPart (cp j) (A_mod (p4 i) a)) :=
        omegaP_le_of_monic_dvd hsm_m hsm_j hdvd
      have hceil : ⌈3 * (1 + Real.log (cp j : ℝ))⌉₊ ≤ ⌈3 * (1 + Real.log (2 * (m : ℝ)))⌉₊ :=
        Nat.ceil_mono (by linarith)
      omega
    · have h1 : (tauP (smoothPart m (A_mod (p4 i) a)) : ℝ) ≤ (tauP (smoothPart (cp j) (A_mod (p4 i) a)) : ℝ) := by
        exact_mod_cast tauP_le_of_monic_dvd hsm_m hsm_j hdvd
      have hexp_pos : (0 : ℝ) ≤ (201 / 200 : ℝ) * Real.log 2 := by
        have := Real.log_pos (by norm_num : (1 : ℝ) < 2); positivity
      have hexp_le1 : (201 / 200 : ℝ) * Real.log 2 ≤ 1 := by
        have hlog2 := Real.log_two_lt_d9
        linarith
      have h2pow : (2 : ℝ) ^ ((201 / 200 : ℝ) * Real.log 2) ≤ 2 := by
        calc (2 : ℝ) ^ ((201 / 200 : ℝ) * Real.log 2) ≤ (2 : ℝ) ^ (1 : ℝ) :=
              Real.rpow_le_rpow_of_exponent_le (by norm_num) hexp_le1
          _ = 2 := Real.rpow_one 2
      calc (tauP (smoothPart m (A_mod (p4 i) a)) : ℝ)
          ≤ (cp j : ℝ) ^ ((201 / 200 : ℝ) * Real.log 2) := h1.trans htau_j
        _ ≤ (2 * (m : ℝ)) ^ ((201 / 200 : ℝ) * Real.log 2) :=
            Real.rpow_le_rpow hcp_pos.le hcp_le_2m_r hexp_pos
        _ = (2 : ℝ) ^ ((201 / 200 : ℝ) * Real.log 2) * (m : ℝ) ^ ((201 / 200 : ℝ) * Real.log 2) :=
            Real.mul_rpow (by norm_num) hm_rpos.le
        _ ≤ 2 * (m : ℝ) ^ ((201 / 200 : ℝ) * Real.log 2) :=
            mul_le_mul_of_nonneg_right h2pow (Real.rpow_nonneg hm_rpos.le _)
  -- Union bound over i : Fin 4 and j ∈ Finset.range J
  have hunion : prob M n (fun a => ¬ GoodAnatomy (M := M) (n := n) m_min m_max a) ≤
      ∑ i : Fin 4, ∑ j ∈ Finset.range J, prob M n (fun a => ¬ (
        (((smoothPart (cp j) (A_mod (p4 i) a)).natDegree : ℝ) ≤ 4 * Real.log (cp j) * (cp j : ℝ)) ∧
        (omegaP (smoothPart (cp j) (A_mod (p4 i) a)) < ⌈3 * (1 + Real.log (cp j))⌉₊) ∧
        ((tauP (smoothPart (cp j) (A_mod (p4 i) a)) : ℝ) ≤ (cp j : ℝ) ^ ((201 / 200 : ℝ) * Real.log 2)))) := by
    calc _ ≤ prob M n (fun a => ∃ i ∈ (Finset.univ : Finset (Fin 4)), ∃ j ∈ Finset.range J, ¬ (
              (((smoothPart (cp j) (A_mod (p4 i) a)).natDegree : ℝ) ≤ 4 * Real.log (cp j) * (cp j : ℝ)) ∧
              (omegaP (smoothPart (cp j) (A_mod (p4 i) a)) < ⌈3 * (1 + Real.log (cp j))⌉₊) ∧
              ((tauP (smoothPart (cp j) (A_mod (p4 i) a)) : ℝ) ≤ (cp j : ℝ) ^ ((201 / 200 : ℝ) * Real.log 2)))) :=
            prob_mono M n (fun a ha h => by obtain ⟨i, j, hj, hbad⟩ := hcover a ha h; exact ⟨i, Finset.mem_univ i, j, hj, hbad⟩)
      _ ≤ ∑ i : Fin 4, prob M n (fun a => ∃ j ∈ Finset.range J, ¬ (
              (((smoothPart (cp j) (A_mod (p4 i) a)).natDegree : ℝ) ≤ 4 * Real.log (cp j) * (cp j : ℝ)) ∧
              (omegaP (smoothPart (cp j) (A_mod (p4 i) a)) < ⌈3 * (1 + Real.log (cp j))⌉₊) ∧
              ((tauP (smoothPart (cp j) (A_mod (p4 i) a)) : ℝ) ≤ (cp j : ℝ) ^ ((201 / 200 : ℝ) * Real.log 2)))) :=
            prob_bUnion_le M n Finset.univ _
      _ ≤ _ := Finset.sum_le_sum (fun i _ => prob_bUnion_le M n (Finset.range J) _)
  -- Bound each (i, j) term using prob_bad_checkpoint_le
  have hterm : ∀ i : Fin 4, ∀ j ∈ Finset.range J,
      prob M n (fun a => ¬ (
        (((smoothPart (cp j) (A_mod (p4 i) a)).natDegree : ℝ) ≤ 4 * Real.log (cp j) * (cp j : ℝ)) ∧
        (omegaP (smoothPart (cp j) (A_mod (p4 i) a)) < ⌈3 * (1 + Real.log (cp j))⌉₊) ∧
        ((tauP (smoothPart (cp j) (A_mod (p4 i) a)) : ℝ) ≤ (cp j : ℝ) ^ ((201 / 200 : ℝ) * Real.log 2)))) ≤
      Real.exp 28 * (m_min : ℝ) ^ (-(1 / 160400 : ℝ)) + 3 * ((4 * m_max : ℝ) ^ 8) * deltaP4 M n K_tot := by
    intro i j hj
    obtain ⟨hcp_ge, hcp_le⟩ := hcp_bounds j hj
    have hcp_200 : 200 ≤ cp j := le_trans hm_min hcp_ge
    have hcp_pos : (0 : ℝ) < (cp j : ℝ) := by exact_mod_cast (lt_of_lt_of_le (by omega : 0 < 200) hcp_200)
    have hcp_le_r : (cp j : ℝ) ≤ 2 * (m_max : ℝ) := by exact_mod_cast hcp_le
    have hdeg_j : 4 * Real.log (cp j : ℝ) * (cp j : ℝ) ≤ (K_deg : ℝ) := by
      have hlog_le : Real.log (cp j : ℝ) ≤ Real.log (2 * (m_max : ℝ)) := Real.log_le_log hcp_pos hcp_le_r
      have hlog_nn : 0 ≤ Real.log (cp j : ℝ) := Real.log_nonneg (by exact_mod_cast (le_trans (by omega : 1 ≤ 200) hcp_200))
      have hmul := mul_le_mul hlog_le hcp_le_r hcp_pos.le (hlog_nn.trans hlog_le)
      linarith
    have hK_j : K_deg + 2 * ⌈(3 : ℝ) / 2 + 2 * Real.log ((max 11 (cp j / 24) : ℕ) : ℝ)⌉₊ * (cp j / 24) ≤ K_tot := by
      have hdiv : cp j / 24 ≤ 2 * m_max / 24 := Nat.div_le_div_right hcp_le
      have hmax : max 11 (cp j / 24) ≤ max 11 (2 * m_max / 24) := max_le_max le_rfl hdiv
      have hceil : ⌈(3 : ℝ) / 2 + 2 * Real.log ((max 11 (cp j / 24) : ℕ) : ℝ)⌉₊ ≤
          ⌈(3 : ℝ) / 2 + 2 * Real.log ((max 11 (2 * m_max / 24) : ℕ) : ℝ)⌉₊ := by
        apply Nat.ceil_mono
        have hlog : Real.log ((max 11 (cp j / 24) : ℕ) : ℝ) ≤ Real.log ((max 11 (2 * m_max / 24) : ℕ) : ℝ) :=
          Real.log_le_log (by exact_mod_cast (lt_of_lt_of_le (by omega : 0 < 11) (le_max_left 11 _)))
            (by exact_mod_cast hmax)
        linarith
      have hmul : 2 * ⌈(3 : ℝ) / 2 + 2 * Real.log ((max 11 (cp j / 24) : ℕ) : ℝ)⌉₊ * (cp j / 24) ≤
          2 * ⌈(3 : ℝ) / 2 + 2 * Real.log ((max 11 (2 * m_max / 24) : ℕ) : ℝ)⌉₊ * (2 * m_max / 24) :=
        Nat.mul_le_mul (Nat.mul_le_mul_left 2 hceil) hdiv
      omega
    have hcp := prob_bad_checkpoint_le (M := M) (n := n) (m := cp j) (K_deg := K_deg) (K_tot := K_tot)
      i hM hn hcp_200 hdeg_j hK_j
    have hrpow_le : (cp j : ℝ) ^ (-(1 / 160400 : ℝ)) ≤ (m_min : ℝ) ^ (-(1 / 160400 : ℝ)) := by
      rw [Real.rpow_neg hcp_pos.le, Real.rpow_neg (by exact_mod_cast hm_min_pos.le)]
      apply inv_anti₀ (Real.rpow_pos_of_pos (by exact_mod_cast hm_min_pos) _)
      exact Real.rpow_le_rpow (by exact_mod_cast hm_min_pos.le) (by exact_mod_cast hcp_ge) (by norm_num)
    have hpow8 : ((2 * (cp j : ℝ)) ^ 8) ≤ (4 * (m_max : ℝ)) ^ 8 :=
      pow_le_pow_left₀ (by positivity) (by linarith) 8
    have hdel_nn : 0 ≤ deltaP4 M n K_tot :=
      Finset.sum_nonneg (fun d _ => Finset.sum_nonneg (fun c _ => deltaP4Term_nonneg M n K_tot d c))
    calc _ ≤ Real.exp 28 * (cp j : ℝ) ^ (-(1 / 160400 : ℝ)) + 3 * ((2 * (cp j : ℝ)) ^ 8) * deltaP4 M n K_tot := hcp
      _ ≤ Real.exp 28 * (m_min : ℝ) ^ (-(1 / 160400 : ℝ)) + 3 * ((4 * (m_max : ℝ)) ^ 8) * deltaP4 M n K_tot := by
          apply add_le_add
          · exact mul_le_mul_of_nonneg_left hrpow_le (Real.exp_pos _).le
          · exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hpow8 (by norm_num)) hdel_nn
  calc prob M n (fun a => ¬ GoodAnatomy (M := M) (n := n) m_min m_max a)
      ≤ ∑ i : Fin 4, ∑ j ∈ Finset.range J,
          (Real.exp 28 * (m_min : ℝ) ^ (-(1 / 160400 : ℝ)) + 3 * ((4 * m_max : ℝ) ^ 8) * deltaP4 M n K_tot) :=
        hunion.trans (Finset.sum_le_sum (fun i _ => Finset.sum_le_sum (hterm i)))
    _ = 4 * (J : ℝ) * (Real.exp 28 * (m_min : ℝ) ^ (-(1 / 160400 : ℝ)) + 3 * ((4 * m_max : ℝ) ^ 8) * deltaP4 M n K_tot) := by
        simp [Finset.sum_const, nsmul_eq_mul]; ring



/-
# Section 4a: Fixed-Degree Divisor Bound (BSKK23 Lemma 9.4)
-/



/- ### Helper lemmas for `smoothPart` / `roughPart` factorization -/

lemma smoothPart_dvd_of_monic_dvd {p m : ℕ} [Fact p.Prime] {E A : (ZMod p)[X]}
    (hEm : E.Monic) (hAm : A.Monic) (hdvd : E ∣ A) :
    smoothPart m E ∣ smoothPart m A := by
  rcases hdvd with ⟨Q, hQ⟩
  have hQm : Q.Monic := by
    have hlc := hAm.leadingCoeff
    rw [hQ, Polynomial.leadingCoeff_mul, hEm.leadingCoeff, one_mul] at hlc
    exact hlc
  unfold smoothPart
  rw [hQ, normalizedFactors_mul_of_monic hEm hQm, Multiset.filter_add, Multiset.prod_add]
  exact dvd_mul_right _ _

lemma roughPart_dvd_of_monic_dvd {p m : ℕ} [Fact p.Prime] {E A : (ZMod p)[X]}
    (hEm : E.Monic) (hAm : A.Monic) (hdvd : E ∣ A) :
    roughPart m E ∣ roughPart m A := by
  rcases hdvd with ⟨Q, hQ⟩
  have hQm : Q.Monic := by
    have hlc := hAm.leadingCoeff
    rw [hQ, Polynomial.leadingCoeff_mul, hEm.leadingCoeff, one_mul] at hlc
    exact hlc
  unfold roughPart
  rw [hQ, normalizedFactors_mul_of_monic hEm hQm, Multiset.filter_add, Multiset.prod_add]
  exact dvd_mul_right _ _

lemma smoothPart_mul_of_isSmooth_isRough {p m : ℕ} [Fact p.Prime] {B E : (ZMod p)[X]}
    (hB : IsSmooth m B) (hE : IsRough m E) :
    smoothPart m (B * E) = B ∧ roughPart m (B * E) = E := by
  have hsm : smoothPart m (B * E) = smoothPart m B * smoothPart m E := by
    unfold smoothPart
    rw [normalizedFactors_mul_of_monic hB.1 hE.1, Multiset.filter_add, Multiset.prod_add]
  have hr : roughPart m (B * E) = roughPart m B * roughPart m E := by
    unfold roughPart
    rw [normalizedFactors_mul_of_monic hB.1 hE.1, Multiset.filter_add, Multiset.prod_add]
  have hsmE : smoothPart m E = 1 := by
    unfold smoothPart
    have h0 : (UniqueFactorizationMonoid.normalizedFactors E).filter
        (fun I => I.coeff 0 ≠ 0 ∧ I.natDegree ≤ m) = 0 :=
      Multiset.filter_eq_nil.mpr (fun I hI h => hE.2 I hI h)
    rw [h0, Multiset.prod_zero]
  have hrB : roughPart m B = 1 := by
    unfold roughPart
    have h0 : (UniqueFactorizationMonoid.normalizedFactors B).filter
        (fun I => ¬ (I.coeff 0 ≠ 0 ∧ I.natDegree ≤ m)) = 0 :=
      Multiset.filter_eq_nil.mpr (fun I hI hnot => hnot (hB.2 I hI))
    rw [h0, Multiset.prod_zero]
  rw [hsm, smoothPart_eq_self_of_isSmooth hB, hsmE, mul_one,
      hr, hrB, one_mul, roughPart_eq_self_of_isRough hE]
  exact ⟨rfl, rfl⟩

lemma isRough_mono {p m₁ m₂ : ℕ} [Fact p.Prime] {E : (ZMod p)[X]}
    (hm : m₁ ≤ m₂) (hE : IsRough m₂ E) : IsRough m₁ E :=
  ⟨hE.1, fun I hI ⟨hc0, hdeg⟩ => hE.2 I hI ⟨hc0, hdeg.trans hm⟩⟩

lemma coeff_zero_ne_of_monic_dvd {p : ℕ} [Fact p.Prime] {E D : (ZMod p)[X]}
    (hD0 : D.coeff 0 ≠ 0) (hdvd : E ∣ D) : E.coeff 0 ≠ 0 := by
  rcases hdvd with ⟨Q, hQ⟩
  intro hE0
  apply hD0
  rw [hQ, Polynomial.mul_coeff_zero, hE0, zero_mul]

/-- Bound `∑ B ∈ S, 1 / normP p B ≤ exp 3 * m` for any finset `S` of `m`-smooth monic polynomials. -/
lemma sum_inv_normP_smooth_le {p m : ℕ} [Fact p.Prime] (hm : 1 ≤ m)
    (S : Finset (ZMod p)[X]) (hS : ∀ B ∈ S, IsSmooth m B) :
    ∑ B ∈ S, 1 / normP p B ≤ Real.exp 3 * (m : ℝ) := by
  have heul := sum_inv_normP_le_euler_prod (IrredLe p m)
    (fun f hf => ⟨(mem_IrredLe.mp hf).1, (mem_IrredLe.mp hf).2.2.2.1, (mem_IrredLe.mp hf).2.1⟩)
    S (fun B hB => ⟨(hS B hB).1, fun f hf => mem_IrredLe_of_isSmooth (hS B hB) hf⟩)
  have hm_rpos : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  have hprod_inv : (∏ f ∈ IrredLe p m, (1 - 1 / normP p f))⁻¹ ≤ Real.exp 3 * (m : ℝ) := by
    rw [← Finset.prod_inv_distrib]
    have hpt : ∀ f ∈ IrredLe p m, (1 - 1 / normP p f)⁻¹ ≤
        Real.exp (1 / normP p f + 2 / (normP p f) ^ 2) := by
      intro f hf
      set x := 1 / normP p f
      have h2 : (2 : ℝ) ≤ normP p f := two_le_normP_of_pos_deg (mem_IrredLe.mp hf).2.1
      have hx0 : 0 ≤ x := div_nonneg zero_le_one (normP_nonneg f)
      have hx1 : x ≤ 1 / 2 := by rw [div_le_div_iff₀ (normP_pos f) (by norm_num)]; linarith
      have h1x : 0 < 1 - x := by linarith
      rw [← Real.exp_log (inv_pos.mpr h1x)]
      apply Real.exp_le_exp.mpr
      have hlog : Real.log (1 - x)⁻¹ ≤ (1 - x)⁻¹ - 1 := Real.log_le_sub_one_of_pos (inv_pos.mpr h1x)
      have halg : (1 - x)⁻¹ - 1 ≤ x + 2 * x ^ 2 := by
        rw [inv_eq_one_div]
        have h1 : 1 / (1 - x) - 1 = x / (1 - x) := by field_simp; ring
        rw [h1, div_le_iff₀ h1x]
        nlinarith
      have hsq : 2 * x ^ 2 = 2 / (normP p f) ^ 2 := by simp [x]; ring
      linarith
    calc ∏ f ∈ IrredLe p m, (1 - 1 / normP p f)⁻¹
        ≤ ∏ f ∈ IrredLe p m, Real.exp (1 / normP p f + 2 / (normP p f) ^ 2) :=
          Finset.prod_le_prod (fun f hf => inv_nonneg.mpr (by
            have h2 := two_le_normP_of_pos_deg (mem_IrredLe.mp hf).2.1
            have : 1 / normP p f ≤ 1 / 2 := by rw [div_le_div_iff₀ (normP_pos f) (by norm_num)]; linarith
            linarith)) hpt
      _ = Real.exp (∑ f ∈ IrredLe p m, 1 / normP p f + 2 * ∑ f ∈ IrredLe p m, 1 / (normP p f) ^ 2) := by
          rw [← Real.exp_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
          congr 1; apply Finset.sum_congr rfl; intro f _; ring
      _ ≤ Real.exp ((1 + Real.log m) + 2) := by
          apply Real.exp_le_exp.mpr
          linarith [sum_inv_normP_IrredLe_le p m hm, sum_inv_normP_sq_IrredLe_le p m]
      _ = Real.exp 3 * Real.exp (Real.log m) := by rw [← Real.exp_add]; congr 1; ring
      _ = Real.exp 3 * (m : ℝ) := by rw [Real.exp_log hm_rpos]
  exact heul.trans hprod_inv

/- ### Single-prime main term bound for Lemma 9.4 -/

lemma single_prime_divisor_main_le {p m K_deg k_i v : ℕ} [Fact p.Prime]
    (hm : 200 ≤ m)
    (hv : 4 * ∑ f ∈ IrredLe p (m / 24), 1 / normP p f ≤ (2 * v + 1 : ℝ))
    (hdeg_room : K_deg + 2 * v * (m / 24) ≤ k_i)
    (SB : Finset (ZMod p)[X])
    (hSB : ∀ B ∈ SB, IsSmooth m B ∧ B.natDegree ≤ K_deg ∧
      (tauP B : ℝ) ≤ 2 * (m : ℝ) ^ ((201 / 200 : ℝ) * Real.log 2))
    (SE : (ZMod p)[X] → Finset (ZMod p)[X])
    (hSE : ∀ B ∈ SB, ∀ E ∈ SE B, IsRough m E ∧
      ∃ E' ∈ monicDivisors B, E'.natDegree + E.natDegree = k_i) :
    (2 * ∏ f ∈ IrredLe p (m / 24), (1 - 1 / normP p f)) *
      (∑ x ∈ SB.sigma SE, 1 / normP p (x.1 * x.2)) ≤
      Real.exp 13 * (m : ℝ) ^ ((201 / 200 : ℝ) * Real.log 2 - 1) := by
  have hm_pos : 1 ≤ m := by omega
  have hm_rpos : (0 : ℝ) < m := Nat.cast_pos.mpr hm_pos
  have hprod_le : ∏ f ∈ IrredLe p (m / 24), (1 - 1 / normP p f) ≤ 48 / (m : ℝ) := by
    have h1 := prod_one_sub_inv_normP_le p (m / 24)
    have h2 : (m : ℝ) ≤ 24 * ((m / 24 : ℕ) + 1 : ℝ) := by
      have : m ≤ 24 * (m / 24 + 1) := by omega
      exact_mod_cast this
    calc _ ≤ 2 / ((m / 24 : ℕ) + 1 : ℝ) := h1
      _ ≤ 48 / (m : ℝ) := by rw [div_le_div_iff₀ (by positivity) hm_rpos]; linarith
  have hprod_nn : 0 ≤ ∏ f ∈ IrredLe p (m / 24), (1 - 1 / normP p f) :=
    Finset.prod_nonneg (fun f hf => by
      have h2 := two_le_normP_of_pos_deg (mem_IrredLe.mp hf).2.1
      have : 1 / normP p f ≤ 1 / 2 := by rw [div_le_div_iff₀ (normP_pos f) (by norm_num)]; linarith
      linarith)
  -- For each B ∈ SB, bound ∑ E ∈ SE B, 1 / normP p E ≤ 192 * m^((201/200)*log 2 - 1)
  have hsumE : ∀ B ∈ SB, ∑ E ∈ SE B, 1 / normP p E ≤
      192 * (m : ℝ) ^ ((201 / 200 : ℝ) * Real.log 2 - 1) := by
    intro B hB
    have hB_s := (hSB B hB).1
    have hB_deg := (hSB B hB).2.1
    have hB_tau := (hSB B hB).2.2
    let U := (monicDivisors B).biUnion (fun E' => (MonicPoly p (k_i - E'.natDegree)).filter (IsRough (m / 24)))
    have hsub : SE B ⊆ U := by
      intro E hE
      obtain ⟨hEr, E', hE'div, hdeg_eq⟩ := hSE B hB E hE
      refine Finset.mem_biUnion.mpr ⟨E', hE'div, Finset.mem_filter.mpr ⟨?_, isRough_mono (Nat.div_le_self m 24) hEr⟩⟩
      exact mem_MonicPoly.mpr ⟨hEr.1, by omega⟩
    have hsumU : ∑ E ∈ SE B, 1 / normP p E ≤
        ∑ E' ∈ monicDivisors B, ∑ E ∈ (MonicPoly p (k_i - E'.natDegree)).filter (IsRough (m / 24)), 1 / normP p E := by
      refine (Finset.sum_le_sum_of_subset_of_nonneg hsub (fun E _ _ => div_nonneg zero_le_one (normP_nonneg E))).trans ?_
      have hbi : ∀ s : Finset (ZMod p)[X], ∑ E ∈ s.biUnion (fun E' => (MonicPoly p (k_i - E'.natDegree)).filter (IsRough (m / 24))), 1 / normP p E ≤
          ∑ E' ∈ s, ∑ E ∈ (MonicPoly p (k_i - E'.natDegree)).filter (IsRough (m / 24)), 1 / normP p E := by
        intro s; induction s using Finset.induction_on with
        | empty => simp
        | insert a s ha ih =>
          rw [Finset.biUnion_insert, Finset.sum_insert ha]
          set A1 := (MonicPoly p (k_i - a.natDegree)).filter (IsRough (m / 24))
          set A2 := s.biUnion (fun E' => (MonicPoly p (k_i - E'.natDegree)).filter (IsRough (m / 24)))
          have hui := Finset.sum_union_inter (s₁ := A1) (s₂ := A2) (f := fun E => 1 / normP p E)
          have hnn : 0 ≤ ∑ E ∈ A1 ∩ A2, 1 / normP p E :=
            Finset.sum_nonneg (fun E _ => div_nonneg zero_le_one (normP_nonneg E))
          linarith
      exact hbi (monicDivisors B)
    have hinner : ∀ E' ∈ monicDivisors B,
        ∑ E ∈ (MonicPoly p (k_i - E'.natDegree)).filter (IsRough (m / 24)), 1 / normP p E ≤ 96 / (m : ℝ) := by
      intro E' hE'
      have hE'deg : E'.natDegree ≤ K_deg :=
        (Polynomial.natDegree_le_of_dvd ((mem_monicDivisors hB_s.1).mp hE').2 hB_s.1.ne_zero).trans hB_deg
      set j := k_i - E'.natDegree
      have hj_ge : 2 * v * (m / 24) ≤ j := by omega
      have hsum_eq : ∑ E ∈ (MonicPoly p j).filter (IsRough (m / 24)), 1 / normP p E =
          (((MonicPoly p j).filter (IsRough (m / 24))).card : ℝ) / (p : ℝ) ^ j := by
        have hconst : ∑ E ∈ (MonicPoly p j).filter (IsRough (m / 24)), 1 / normP p E =
            ∑ _E ∈ (MonicPoly p j).filter (IsRough (m / 24)), (1 / (p : ℝ) ^ j) :=
          Finset.sum_congr rfl (fun E hE => by
            rw [normP, (mem_MonicPoly.mp (Finset.mem_filter.mp hE).1).2])
        rw [hconst, Finset.sum_const, nsmul_eq_mul, mul_one_div]
      rw [hsum_eq]
      have hcr := card_rough_MonicPoly_le hv hj_ge
      have h248 : 2 * (48 / (m : ℝ)) = 96 / (m : ℝ) := by ring
      linarith
    calc ∑ E ∈ SE B, 1 / normP p E
        ≤ ∑ _E' ∈ monicDivisors B, (96 / (m : ℝ)) := hsumU.trans (Finset.sum_le_sum hinner)
      _ = ((monicDivisors B).card : ℝ) * (96 / (m : ℝ)) := by rw [Finset.sum_const, nsmul_eq_mul]
      _ = (tauP B : ℝ) * (96 / (m : ℝ)) := by rw [card_monicDivisors_eq_tauP hB_s.1]
      _ ≤ (2 * (m : ℝ) ^ ((201 / 200 : ℝ) * Real.log 2)) * (96 / (m : ℝ)) :=
          mul_le_mul_of_nonneg_right hB_tau (by positivity)
      _ = 192 * (m : ℝ) ^ ((201 / 200 : ℝ) * Real.log 2 - 1) := by
          rw [Real.rpow_sub hm_rpos, Real.rpow_one]; ring
  -- Combine over B ∈ SB
  have hsig : ∑ x ∈ SB.sigma SE, 1 / normP p (x.1 * x.2) ≤
      (Real.exp 3 * (m : ℝ)) * (192 * (m : ℝ) ^ ((201 / 200 : ℝ) * Real.log 2 - 1)) := by
    rw [Finset.sum_sigma]
    have hsplit : ∑ B ∈ SB, ∑ E ∈ SE B, 1 / normP p (B * E) =
        ∑ B ∈ SB, (1 / normP p B) * ∑ E ∈ SE B, 1 / normP p E := by
      apply Finset.sum_congr rfl; intro B hB
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl; intro E hE
      rw [normP_mul (hSB B hB).1.1.ne_zero (hSE B hB E hE).1.1.ne_zero, one_div_mul_one_div]
    rw [hsplit]
    calc ∑ B ∈ SB, (1 / normP p B) * ∑ E ∈ SE B, 1 / normP p E
        ≤ ∑ B ∈ SB, (1 / normP p B) * (192 * (m : ℝ) ^ ((201 / 200 : ℝ) * Real.log 2 - 1)) :=
          Finset.sum_le_sum (fun B hB => mul_le_mul_of_nonneg_left (hsumE B hB) (div_nonneg zero_le_one (normP_nonneg B)))
      _ = (∑ B ∈ SB, 1 / normP p B) * (192 * (m : ℝ) ^ ((201 / 200 : ℝ) * Real.log 2 - 1)) :=
          (Finset.sum_mul _ _ _).symm
      _ ≤ (Real.exp 3 * (m : ℝ)) * (192 * (m : ℝ) ^ ((201 / 200 : ℝ) * Real.log 2 - 1)) :=
          mul_le_mul_of_nonneg_right (sum_inv_normP_smooth_le hm_pos SB (fun B hB => (hSB B hB).1)) (by positivity)
  have hconst : (96 : ℝ) * 192 * Real.exp 3 ≤ Real.exp 13 := by
    have hgt : (2.71 : ℝ) < Real.exp 1 := lt_trans (by norm_num) Real.exp_one_gt_d9
    have h10 : Real.exp 10 = (Real.exp 1) ^ 10 := by rw [← Real.exp_nat_mul]; norm_num
    have hpow : (2.71 : ℝ) ^ 10 < (Real.exp 1) ^ 10 := pow_lt_pow_left₀ hgt (by norm_num) (by norm_num)
    have hnum : (96 : ℝ) * 192 < (2.71 : ℝ) ^ 10 := by norm_num
    have h13 : Real.exp 10 * Real.exp 3 = Real.exp 13 := by rw [← Real.exp_add]; norm_num
    nlinarith [Real.exp_pos 3]
  have h248 : 2 * (48 / (m : ℝ)) = 96 / (m : ℝ) := by ring
  calc (2 * ∏ f ∈ IrredLe p (m / 24), (1 - 1 / normP p f)) * (∑ x ∈ SB.sigma SE, 1 / normP p (x.1 * x.2))
      ≤ (96 / (m : ℝ)) * ((Real.exp 3 * (m : ℝ)) * (192 * (m : ℝ) ^ ((201 / 200 : ℝ) * Real.log 2 - 1))) :=
        mul_le_mul (by linarith) hsig (Finset.sum_nonneg (fun _ _ => div_nonneg zero_le_one (normP_nonneg _))) (by positivity)
    _ = ((96 : ℝ) * 192 * Real.exp 3) * (m : ℝ) ^ ((201 / 200 : ℝ) * Real.log 2 - 1) := by
        field_simp
    _ ≤ Real.exp 13 * (m : ℝ) ^ ((201 / 200 : ℝ) * Real.log 2 - 1) :=
        mul_le_mul_of_nonneg_right hconst (Real.rpow_nonneg hm_rpos.le _)

/- ### Lemma 9.4: Fixed-degree-tuple divisor probability bound under `GoodAnatomy` -/

lemma prob_good_divisor_deg_tuple_le {M n m_min m_max m k K_tot : ℕ}
    (hM : 1 ≤ M) (hn : 1 ≤ n) (hm200 : 200 ≤ m) (hm_lo : m_min ≤ m) (hm_hi : m ≤ m_max)
    (k_tup : Fin 4 → ℕ)
    (hk_lo : ∀ i, ⌊8 * (m : ℝ) * Real.log (2 * (m : ℝ))⌋₊ +
      2 * ⌈(3 : ℝ) / 2 + 2 * Real.log ((max 11 (m / 24) : ℕ) : ℝ)⌉₊ * (m / 24) ≤ k_tup i)
    (hk_hi : ∀ i, k_tup i ≤ k)
    (hK_tot : k + ⌊8 * (m : ℝ) * Real.log (2 * (m : ℝ))⌋₊ +
      2 * ⌈(3 : ℝ) / 2 + 2 * Real.log ((max 11 (m / 24) : ℕ) : ℝ)⌉₊ * (m / 24) ≤ K_tot) :
    prob M n (fun a => GoodAnatomy (M := M) (n := n) m_min m_max a ∧
        ∀ i : Fin 4, ∃ E : (ZMod (p4 i))[X], E.Monic ∧ E.coeff 0 ≠ 0 ∧ E.natDegree = k_tup i ∧ E ∣ A_mod (p4 i) a) ≤
      (Real.exp 13 * (m : ℝ) ^ ((201 / 200 : ℝ) * Real.log 2 - 1)) ^ 4 +
      ((2 ^ 12 : ℝ) * (m : ℝ) ^ 5) ^ 4 * deltaP4 M n K_tot := by
  set K_deg := ⌊8 * (m : ℝ) * Real.log (2 * (m : ℝ))⌋₊
  set v := ⌈(3 : ℝ) / 2 + 2 * Real.log ((max 11 (m / 24) : ℕ) : ℝ)⌉₊
  have hm_pos : 1 ≤ m := by omega
  have hm_rpos : (0 : ℝ) < m := Nat.cast_pos.mpr hm_pos
  have hv_ok : ∀ i : Fin 4, 4 * ∑ f ∈ IrredLe (p4 i) (m / 24), 1 / normP (p4 i) f ≤ (2 * v + 1 : ℝ) := by
    intro i
    have hm24 : 1 ≤ m / 24 := by omega
    have hsum := sum_inv_normP_IrredLe_le (p4 i) (m / 24) hm24
    have hlog_le : Real.log ((m / 24 : ℕ) : ℝ) ≤ Real.log ((max 11 (m / 24) : ℕ) : ℝ) :=
      Real.log_le_log (Nat.cast_pos.mpr hm24) (by exact_mod_cast le_max_right 11 (m / 24))
    have hv_ge : (3 : ℝ) / 2 + 2 * Real.log ((max 11 (m / 24) : ℕ) : ℝ) ≤ (v : ℝ) := Nat.le_ceil _
    linarith
  -- Candidate sets per prime
  let SB (i : Fin 4) : Finset (ZMod (p4 i))[X] :=
    (MonicPolyLe (p4 i) K_deg).filter (fun B =>
      IsSmooth m B ∧
      omegaP B < ⌈3 * (1 + Real.log (2 * (m : ℝ)))⌉₊ ∧
      (tauP B : ℝ) ≤ 2 * (m : ℝ) ^ ((201 / 200 : ℝ) * Real.log 2))
  let SE (i : Fin 4) (B : (ZMod (p4 i))[X]) : Finset (ZMod (p4 i))[X] :=
    (MonicPolyLe (p4 i) (k_tup i)).filter (fun E =>
      IsRough m E ∧ E.coeff 0 ≠ 0 ∧ ∃ E' ∈ monicDivisors B, E'.natDegree + E.natDegree = k_tup i)
  let C_i (i : Fin 4) : Finset (Σ _ : (ZMod (p4 i))[X], (ZMod (p4 i))[X]) := (SB i).sigma (SE i)
  let C : Finset ((i : Fin 4) → Σ _ : (ZMod (p4 i))[X], (ZMod (p4 i))[X]) := Fintype.piFinset C_i
  -- Step 1: Any good `a` with divisors E_i of degrees k_tup i hits some x ∈ C
  have hcover : ∀ a ∈ sampleSpace M n,
      (GoodAnatomy (M := M) (n := n) m_min m_max a ∧
        ∀ i : Fin 4, ∃ E : (ZMod (p4 i))[X], E.Monic ∧ E.coeff 0 ≠ 0 ∧ E.natDegree = k_tup i ∧ E ∣ A_mod (p4 i) a) →
      ∃ x ∈ C, ∀ i : Fin 4, (x i).1 * (x i).2 ∣ A_mod (p4 i) a ∧
        ∀ f ∈ IrredLe (p4 i) (m / 24), ¬ ((x i).1 * (x i).2 * f ∣ A_mod (p4 i) a) := by
    intro a _ ⟨hgood, hex⟩
    choose E hEm hEc0 hEdeg hEdvd using hex
    let x : (i : Fin 4) → Σ _ : (ZMod (p4 i))[X], (ZMod (p4 i))[X] :=
      fun i => ⟨smoothPart m (A_mod (p4 i) a), roughPart m (E i)⟩
    refine ⟨x, Fintype.mem_piFinset.mpr (fun i => ?_), fun i => ?_⟩
    · obtain ⟨hdeg_a, hom_a, htau_a⟩ := hgood i m hm_lo hm_hi
      have hB_deg : (smoothPart m (A_mod (p4 i) a)).natDegree ≤ K_deg := Nat.le_floor hdeg_a
      have hB_mem : smoothPart m (A_mod (p4 i) a) ∈ SB i :=
        Finset.mem_filter.mpr ⟨mem_MonicPolyLe.mpr ⟨smoothPart_monic m _, hB_deg⟩,
          isSmooth_smoothPart m _, hom_a, htau_a⟩
      have hE_split := smoothPart_mul_roughPart m (hEm i)
      have hE'_dvd : smoothPart m (E i) ∣ smoothPart m (A_mod (p4 i) a) :=
        smoothPart_dvd_of_monic_dvd (hEm i) (A_mod_monic (p4 i) a) (hEdvd i)
      have hE'_mem : smoothPart m (E i) ∈ monicDivisors (smoothPart m (A_mod (p4 i) a)) :=
        (mem_monicDivisors (smoothPart_monic m _)).mpr ⟨smoothPart_monic m _, hE'_dvd⟩
      have hdeg_add : (smoothPart m (E i)).natDegree + (roughPart m (E i)).natDegree = k_tup i := by
        rw [← Polynomial.natDegree_mul (smoothPart_monic m _).ne_zero (roughPart_monic m _).ne_zero,
          hE_split, hEdeg i]
      have hE''_c0 : (roughPart m (E i)).coeff 0 ≠ 0 :=
        coeff_zero_ne_of_monic_dvd (hEc0 i) ⟨smoothPart m (E i), by rw [mul_comm, hE_split]⟩
      have hE''_mem : roughPart m (E i) ∈ SE i (smoothPart m (A_mod (p4 i) a)) :=
        Finset.mem_filter.mpr ⟨mem_MonicPolyLe.mpr ⟨roughPart_monic m _, by omega⟩,
          isRough_roughPart m _, hE''_c0, smoothPart m (E i), hE'_mem, hdeg_add⟩
      exact Finset.mem_sigma.mpr ⟨hB_mem, hE''_mem⟩
    · have hAm := A_mod_monic (p4 i) a
      have hA_split := smoothPart_mul_roughPart m hAm
      have hE''_dvd_r : roughPart m (E i) ∣ roughPart m (A_mod (p4 i) a) :=
        roughPart_dvd_of_monic_dvd (hEm i) hAm (hEdvd i)
      constructor
      · rw [← hA_split]
        exact mul_dvd_mul_left _ hE''_dvd_r
      · intro f hf hdvd
        rw [← hA_split, mul_assoc, mul_dvd_mul_iff_left (smoothPart_monic m _).ne_zero] at hdvd
        have hf_dvd : f ∣ roughPart m (A_mod (p4 i) a) := (dvd_mul_left _ _).trans hdvd
        have hf_m : f ∈ IrredLe (p4 i) m := by
          rcases mem_IrredLe.mp hf with ⟨h1, h2, h3, h4, h5⟩
          exact mem_IrredLe.mpr ⟨h1, h2, h3.trans (Nat.div_le_self m 24), h4, h5⟩
        exact (isRough_iff_not_dvd_IrredLe (roughPart_monic m _)).mp (isRough_roughPart m _) f hf_m hf_dvd
  -- Step 2: Union bound over x ∈ C and apply brun_sieve_p4
  let Pset : Finset ((i : Fin 4) → Finset (ZMod (p4 i))[X]) :=
    Fintype.piFinset (fun i : Fin 4 => (IrredLe (p4 i) (m / 24)).powerset.filter (fun s => s.card ≤ 2 * v))
  have hsieve : prob M n (fun a => GoodAnatomy (M := M) (n := n) m_min m_max a ∧
        ∀ i : Fin 4, ∃ E : (ZMod (p4 i))[X], E.Monic ∧ E.coeff 0 ≠ 0 ∧ E.natDegree = k_tup i ∧ E ∣ A_mod (p4 i) a) ≤
      (∑ x ∈ C, (16 / ∏ i, normP (p4 i) ((x i).1 * (x i).2)) *
        (∏ i, ∏ f ∈ IrredLe (p4 i) (m / 24), (1 - 1 / normP (p4 i) f))) +
      (∑ x ∈ C, ∑ S ∈ Pset,
        |prob M n (fun a => ∀ i, (x i).1 * (x i).2 * (∏ f ∈ S i, f) ∣ A_mod (p4 i) a) -
          1 / ∏ i, normP (p4 i) ((x i).1 * (x i).2 * ∏ f ∈ S i, f)|) := by
    rw [← Finset.sum_add_distrib]
    calc _ ≤ ∑ x ∈ C, prob M n (fun a => ∀ i : Fin 4, (x i).1 * (x i).2 ∣ A_mod (p4 i) a ∧
              ∀ f ∈ IrredLe (p4 i) (m / 24), ¬ ((x i).1 * (x i).2 * f ∣ A_mod (p4 i) a)) :=
            (prob_mono M n hcover).trans (prob_bUnion_le M n C _)
      _ ≤ _ := Finset.sum_le_sum (fun x hx => by
            have hBm : ∀ i : Fin 4, ((x i).1 * (x i).2).Monic := fun i => by
              have hxi := Finset.mem_sigma.mp (Fintype.mem_piFinset.mp hx i)
              exact (Finset.mem_filter.mp hxi.1).2.1.1.mul (Finset.mem_filter.mp hxi.2).2.1.1
            exact brun_sieve_p4 hM hn hBm (fun i => IrredLe (p4 i) (m / 24)) (fun _ => Finset.Subset.rfl) hv_ok)
  -- Step 3: Main term bound via factorization across Fin 4 and single_prime_divisor_main_le
  have hMain : ∑ x ∈ C, (16 / ∏ i, normP (p4 i) ((x i).1 * (x i).2)) *
        (∏ i, ∏ f ∈ IrredLe (p4 i) (m / 24), (1 - 1 / normP (p4 i) f)) ≤
      (Real.exp 13 * (m : ℝ) ^ ((201 / 200 : ℝ) * Real.log 2 - 1)) ^ 4 := by
    have hfactor : ∑ x ∈ C, (16 / ∏ i, normP (p4 i) ((x i).1 * (x i).2)) *
          (∏ i, ∏ f ∈ IrredLe (p4 i) (m / 24), (1 - 1 / normP (p4 i) f)) =
        ∏ i : Fin 4, ((2 * ∏ f ∈ IrredLe (p4 i) (m / 24), (1 - 1 / normP (p4 i) f)) *
          ∑ y ∈ C_i i, 1 / normP (p4 i) (y.1 * y.2)) := by
      rw [Finset.prod_mul_distrib, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
      rw [Finset.prod_univ_sum C_i (fun i y => 1 / normP (p4 i) (y.1 * y.2))]
      have h16 : (2 : ℝ) ^ 4 = 16 := by norm_num
      rw [h16, Finset.mul_sum]
      apply Finset.sum_congr rfl; intro x _
      rw [Finset.prod_div_distrib, Finset.prod_const_one]
      ring
    rw [hfactor]
    have hsingle : ∀ i : Fin 4,
        (2 * ∏ f ∈ IrredLe (p4 i) (m / 24), (1 - 1 / normP (p4 i) f)) *
          (∑ y ∈ C_i i, 1 / normP (p4 i) (y.1 * y.2)) ≤
        Real.exp 13 * (m : ℝ) ^ ((201 / 200 : ℝ) * Real.log 2 - 1) := by
      intro i
      exact single_prime_divisor_main_le hm200 (hv_ok i) (hk_lo i) (SB i)
        (fun B hB => ⟨(Finset.mem_filter.mp hB).2.1, (mem_MonicPolyLe.mp (Finset.mem_filter.mp hB).1).2,
          (Finset.mem_filter.mp hB).2.2.2⟩)
        (SE i) (fun B _ E hE => ⟨(Finset.mem_filter.mp hE).2.1, (Finset.mem_filter.mp hE).2.2.2⟩)
    calc ∏ i : Fin 4, ((2 * ∏ f ∈ IrredLe (p4 i) (m / 24), (1 - 1 / normP (p4 i) f)) *
            ∑ y ∈ C_i i, 1 / normP (p4 i) (y.1 * y.2))
        ≤ ∏ _i : Fin 4, (Real.exp 13 * (m : ℝ) ^ ((201 / 200 : ℝ) * Real.log 2 - 1)) :=
          Finset.prod_le_prod (fun i _ => mul_nonneg
            (mul_nonneg (by norm_num) (Finset.prod_nonneg (fun f hf => by
              have h2 := two_le_normP_of_pos_deg (mem_IrredLe.mp hf).2.1
              have : 1 / normP (p4 i) f ≤ 1 / 2 := by rw [div_le_div_iff₀ (normP_pos f) (by norm_num)]; linarith
              linarith)))
            (Finset.sum_nonneg (fun _ _ => div_nonneg zero_le_one (normP_nonneg _))))
            (fun i _ => hsingle i)
      _ = (Real.exp 13 * (m : ℝ) ^ ((201 / 200 : ℝ) * Real.log 2 - 1)) ^ 4 := by
          rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  -- Step 4: Remainder term bound via fiberwise grouping and card_factorizations_squarefree_le
  have hRem : ∑ x ∈ C, ∑ S ∈ Pset,
        |prob M n (fun a => ∀ i, (x i).1 * (x i).2 * (∏ f ∈ S i, f) ∣ A_mod (p4 i) a) -
          1 / ∏ i, normP (p4 i) ((x i).1 * (x i).2 * ∏ f ∈ S i, f)| ≤
      ((2 ^ 12 : ℝ) * (m : ℝ) ^ 5) ^ 4 * deltaP4 M n K_tot := by
    let P := C ×ˢ Pset
    let toD : (((i : Fin 4) → Σ _ : (ZMod (p4 i))[X], (ZMod (p4 i))[X]) ×
        ((i : Fin 4) → Finset (ZMod (p4 i))[X])) → ((i : Fin 4) → (ZMod (p4 i))[X]) :=
      fun z i => (z.1 i).1 * (z.1 i).2 * ∏ f ∈ z.2 i, f
    rw [← Finset.sum_product']
    have hfiber : ∑ z ∈ P, |prob M n (fun a => ∀ i, toD z i ∣ A_mod (p4 i) a) - 1 / ∏ i, normP (p4 i) (toD z i)| =
        ∑ D ∈ P.image toD, ((P.filter (fun z => toD z = D)).card : ℝ) *
          |prob M n (fun a => ∀ i, D i ∣ A_mod (p4 i) a) - 1 / ∏ i, normP (p4 i) (D i)| := by
      rw [← Finset.sum_fiberwise_of_maps_to (g := toD) (fun z hz => Finset.mem_image_of_mem toD hz)]
      apply Finset.sum_congr rfl; intro D _
      calc ∑ z ∈ P.filter (fun z => toD z = D),
              |prob M n (fun a => ∀ i, toD z i ∣ A_mod (p4 i) a) - 1 / ∏ i, normP (p4 i) (toD z i)|
          = ∑ _z ∈ P.filter (fun z => toD z = D),
              |prob M n (fun a => ∀ i, D i ∣ A_mod (p4 i) a) - 1 / ∏ i, normP (p4 i) (D i)| :=
            Finset.sum_congr rfl (fun z hz => by rw [(Finset.mem_filter.mp hz).2])
        _ = _ := by rw [Finset.sum_const, nsmul_eq_mul]
    change ∑ z ∈ P, |prob M n (fun a => ∀ i, toD z i ∣ A_mod (p4 i) a) - 1 / ∏ i, normP (p4 i) (toD z i)| ≤ _
    rw [hfiber]
    -- Bound fiber size for each D ∈ P.image toD
    have hcard_fiber : ∀ D ∈ P.image toD,
        ((P.filter (fun z => toD z = D)).card : ℝ) ≤ ((2 ^ 12 : ℝ) * (m : ℝ) ^ 5) ^ 4 := by
      intro D hD
      rcases Finset.mem_image.mp hD with ⟨z0, hz0, rfl⟩
      -- Project fiber to product of 4 single-prime fibers
      let fib_i (i : Fin 4) : Finset ((ZMod (p4 i))[X] × Finset (ZMod (p4 i))[X]) :=
        ((SB i) ×ˢ ((IrredLe (p4 i) (m / 24)).powerset.filter (fun s => s.card ≤ 2 * v))).filter
          (fun bs => bs.1 * (∏ f ∈ bs.2, f) = smoothPart m (toD z0 i))
      let proj : (((i : Fin 4) → Σ _ : (ZMod (p4 i))[X], (ZMod (p4 i))[X]) ×
          ((i : Fin 4) → Finset (ZMod (p4 i))[X])) →
          ((i : Fin 4) → (ZMod (p4 i))[X] × Finset (ZMod (p4 i))[X]) :=
        fun z i => ((z.1 i).1, z.2 i)
      have hsmooth_eq : ∀ z ∈ P, ∀ i : Fin 4,
          smoothPart m (toD z i) = (z.1 i).1 * ∏ f ∈ z.2 i, f ∧
          roughPart m (toD z i) = (z.1 i).2 := by
        intro z hz i
        have hzp := Finset.mem_product.mp hz
        have hxi := Finset.mem_sigma.mp (Fintype.mem_piFinset.mp hzp.1 i)
        have hBs : IsSmooth m (z.1 i).1 := (Finset.mem_filter.mp hxi.1).2.1
        have hEr : IsRough m (z.1 i).2 := (Finset.mem_filter.mp hxi.2).2.1
        have hSsub : z.2 i ⊆ IrredLe (p4 i) (m / 24) :=
          Finset.mem_powerset.mp (Finset.mem_filter.mp (Fintype.mem_piFinset.mp hzp.2 i)).1
        have hGs : IsSmooth m (∏ f ∈ z.2 i, f) := by
          have hGm : (∏ f ∈ z.2 i, f).Monic :=
            monic_prod_of_monic _ _ (fun f hf => (mem_IrredLe.mp (hSsub hf)).1)
          refine ⟨hGm, fun f hf => ?_⟩
          have hnf : UniqueFactorizationMonoid.normalizedFactors (∏ g ∈ z.2 i, g) = (z.2 i).val := by
            rw [Finset.prod_eq_multiset_prod, Multiset.map_id']
            exact normalizedFactors_of_monic_prod _ (fun g hg =>
              ⟨(mem_IrredLe.mp (hSsub hg)).1, (mem_IrredLe.mp (hSsub hg)).2.2.2.1⟩)
          rw [hnf] at hf
          exact ⟨(mem_IrredLe.mp (hSsub hf)).2.2.2.2, (mem_IrredLe.mp (hSsub hf)).2.2.1.trans (Nat.div_le_self m 24)⟩
        have hBGs : IsSmooth m ((z.1 i).1 * ∏ f ∈ z.2 i, f) := by
          refine ⟨hBs.1.mul hGs.1, fun f hf => ?_⟩
          rw [normalizedFactors_mul_of_monic hBs.1 hGs.1, Multiset.mem_add] at hf
          rcases hf with h1 | h2
          · exact hBs.2 f h1
          · exact hGs.2 f h2
        have hrew : toD z i = ((z.1 i).1 * ∏ f ∈ z.2 i, f) * (z.1 i).2 := by
          dsimp only [toD]; ring
        rw [hrew]
        exact smoothPart_mul_of_isSmooth_isRough hBGs hEr
      have hmaps : ∀ z ∈ P.filter (fun z => toD z = toD z0), proj z ∈ Fintype.piFinset fib_i := by
        intro z hz
        rcases Finset.mem_filter.mp hz with ⟨hzP, hzEq⟩
        rw [Fintype.mem_piFinset]
        intro i
        have hzp := Finset.mem_product.mp hzP
        have hxi := Finset.mem_sigma.mp (Fintype.mem_piFinset.mp hzp.1 i)
        refine Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hxi.1, Fintype.mem_piFinset.mp hzp.2 i⟩, ?_⟩
        have h1 := (hsmooth_eq z hzP i).1
        rw [hzEq] at h1
        exact h1.symm
      have hinj : Set.InjOn proj (P.filter (fun z => toD z = toD z0)) := by
        intro z₁ hz₁ z₂ hz₂ hEq
        rcases Finset.mem_filter.mp hz₁ with ⟨hz₁P, hz₁Eq⟩
        rcases Finset.mem_filter.mp hz₂ with ⟨hz₂P, hz₂Eq⟩
        have h1 : ∀ i, (z₁.1 i).1 = (z₂.1 i).1 := fun i => congr_arg Prod.fst (congr_fun hEq i)
        have hS : z₁.2 = z₂.2 := funext (fun i => congr_arg Prod.snd (congr_fun hEq i))
        have h2 : ∀ i, (z₁.1 i).2 = (z₂.1 i).2 := fun i => by
          have hr1 := (hsmooth_eq z₁ hz₁P i).2
          have hr2 := (hsmooth_eq z₂ hz₂P i).2
          rw [hz₁Eq] at hr1; rw [hz₂Eq] at hr2
          exact hr1.symm.trans hr2
        refine Prod.ext (funext (fun i => ?_)) hS
        exact Sigma.ext (h1 i) (heq_of_eq (h2 i))
      have hcard_le : (P.filter (fun z => toD z = toD z0)).card ≤ ∏ i : Fin 4, (fib_i i).card := by
        calc (P.filter (fun z => toD z = toD z0)).card
            ≤ (Fintype.piFinset fib_i).card := Finset.card_le_card_of_injOn proj hmaps hinj
          _ = ∏ i : Fin 4, (fib_i i).card := Fintype.card_piFinset fib_i
      -- Bound each (fib_i i).card ≤ 2^12 * m^5
      have hfib_i_le : ∀ i : Fin 4, ((fib_i i).card : ℝ) ≤ (2 ^ 12 : ℝ) * (m : ℝ) ^ 5 := by
        intro i
        have hcard2 : (fib_i i).card ≤ 2 ^ omegaP (smoothPart m (toD z0 i)) := by
          apply card_factorizations_squarefree_le _ (smoothPart_monic m _)
          intro bs hbs
          rcases Finset.mem_filter.mp hbs with ⟨hbsp, hbeq⟩
          have hbp := Finset.mem_product.mp hbsp
          have hSsub := Finset.mem_powerset.mp (Finset.mem_filter.mp hbp.2).1
          exact ⟨(Finset.mem_filter.mp hbp.1).2.1.1,
            fun f hf => ⟨(mem_IrredLe.mp (hSsub hf)).1, (mem_IrredLe.mp (hSsub hf)).2.2.2.1⟩,
            hbeq⟩
        -- Bound omegaP (smoothPart m (toD z0 i)) ≤ 7 * log m + 12
        have hz0p := Finset.mem_product.mp hz0
        have hx0i := Finset.mem_sigma.mp (Fintype.mem_piFinset.mp hz0p.1 i)
        have hB0m : (z0.1 i).1.Monic := (Finset.mem_filter.mp hx0i.1).2.1.1
        have hB0om : omegaP (z0.1 i).1 < ⌈3 * (1 + Real.log (2 * (m : ℝ)))⌉₊ := (Finset.mem_filter.mp hx0i.1).2.2.1
        have hS0p := Finset.mem_filter.mp (Fintype.mem_piFinset.mp hz0p.2 i)
        have hS0sub := Finset.mem_powerset.mp hS0p.1
        have hG0m : (∏ f ∈ z0.2 i, f).Monic :=
          monic_prod_of_monic _ _ (fun f hf => (mem_IrredLe.mp (hS0sub hf)).1)
        have hom_G0 : omegaP (∏ f ∈ z0.2 i, f) ≤ (z0.2 i).card := by
          unfold omegaP
          have hnf : UniqueFactorizationMonoid.normalizedFactors (∏ f ∈ z0.2 i, f) = (z0.2 i).val := by
            rw [Finset.prod_eq_multiset_prod, Multiset.map_id']
            exact normalizedFactors_of_monic_prod _ (fun f hf =>
              ⟨(mem_IrredLe.mp (hS0sub hf)).1, (mem_IrredLe.mp (hS0sub hf)).2.2.2.1⟩)
          rw [hnf]; exact Multiset.toFinset_card_le _
        have hom_le : omegaP (smoothPart m (toD z0 i)) ≤
            ⌈3 * (1 + Real.log (2 * (m : ℝ)))⌉₊ + 2 * v := by
          rw [(hsmooth_eq z0 hz0 i).1]
          have h1 := omegaP_mul_le hB0m hG0m
          omega
        have hlogm_nn : 0 ≤ Real.log m := Real.log_nonneg (by exact_mod_cast hm_pos)
        have hlog2 : Real.log 2 < 0.7 := lt_trans Real.log_two_lt_d9 (by norm_num)
        have hlog2m : Real.log (2 * (m : ℝ)) = Real.log 2 + Real.log m :=
          Real.log_mul (by norm_num) hm_rpos.ne'
        have hlog_max_nn : 0 ≤ Real.log ((max 11 (m / 24) : ℕ) : ℝ) :=
          Real.log_nonneg (by exact_mod_cast (le_trans (by omega : 1 ≤ 11) (le_max_left 11 (m / 24))))
        have hlog_max : Real.log ((max 11 (m / 24) : ℕ) : ℝ) ≤ Real.log m :=
          Real.log_le_log (by exact_mod_cast (lt_of_lt_of_le (by omega : 0 < 11) (le_max_left 11 _)))
            (by exact_mod_cast (max_le (by omega) (by omega) : max 11 (m / 24) ≤ m))
        have hK_lt : (⌈3 * (1 + Real.log (2 * (m : ℝ)))⌉₊ : ℝ) < 3 * (1 + Real.log (2 * (m : ℝ))) + 1 :=
          Nat.ceil_lt_add_one (by linarith [Real.log_pos (by norm_num : (1 : ℝ) < 2)])
        have hv_lt : (v : ℝ) < 3 / 2 + 2 * Real.log ((max 11 (m / 24) : ℕ) : ℝ) + 1 :=
          Nat.ceil_lt_add_one (by linarith)
        have hom_real : (omegaP (smoothPart m (toD z0 i)) : ℝ) ≤ 7 * Real.log m + 12 := by
          have h1 : (omegaP (smoothPart m (toD z0 i)) : ℝ) ≤
              (⌈3 * (1 + Real.log (2 * (m : ℝ)))⌉₊ : ℝ) + 2 * (v : ℝ) := by exact_mod_cast hom_le
          linarith
        have h2pow : (2 : ℝ) ^ omegaP (smoothPart m (toD z0 i)) ≤ (2 ^ 12 : ℝ) * (m : ℝ) ^ 5 := by
          have hrew : (2 : ℝ) ^ omegaP (smoothPart m (toD z0 i)) =
              Real.exp ((omegaP (smoothPart m (toD z0 i)) : ℝ) * Real.log 2) := by
            rw [Real.exp_nat_mul, Real.exp_log (by norm_num)]
          have hrhs : (2 ^ 12 : ℝ) * (m : ℝ) ^ 5 = Real.exp (12 * Real.log 2 + 5 * Real.log m) := by
            rw [Real.exp_add, show (12 : ℝ) * Real.log 2 = ((12 : ℕ) : ℝ) * Real.log 2 by norm_num,
              show (5 : ℝ) * Real.log m = ((5 : ℕ) : ℝ) * Real.log m by norm_num,
              Real.exp_nat_mul, Real.exp_nat_mul, Real.exp_log (by norm_num), Real.exp_log hm_rpos]
          rw [hrew, hrhs]
          apply Real.exp_le_exp.mpr
          nlinarith [Real.log_pos (by norm_num : (1 : ℝ) < 2)]
        have hcr : ((fib_i i).card : ℝ) ≤ (2 : ℝ) ^ omegaP (smoothPart m (toD z0 i)) := by exact_mod_cast hcard2
        exact hcr.trans h2pow
      calc ((P.filter (fun z => toD z = toD z0)).card : ℝ)
          ≤ ∏ i : Fin 4, ((fib_i i).card : ℝ) := by
            have h1 : ((P.filter (fun z => toD z = toD z0)).card : ℝ) ≤ ((∏ i : Fin 4, (fib_i i).card : ℕ) : ℝ) := by
              exact_mod_cast hcard_le
            rwa [Nat.cast_prod] at h1
        _ ≤ ∏ _i : Fin 4, ((2 ^ 12 : ℝ) * (m : ℝ) ^ 5) :=
            Finset.prod_le_prod (fun i _ => Nat.cast_nonneg _) (fun i _ => hfib_i_le i)
        _ = ((2 ^ 12 : ℝ) * (m : ℝ) ^ 5) ^ 4 := by
            rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    -- Verify all D ∈ P.image toD are valid for deltaP4 M n K_tot
    have hImg_ok : ∀ D ∈ P.image toD, ∀ i : Fin 4, (D i).Monic ∧ (D i).natDegree ≤ K_tot ∧ (D i).coeff 0 ≠ 0 := by
      intro D hD i
      rcases Finset.mem_image.mp hD with ⟨z, hz, rfl⟩
      have hzp := Finset.mem_product.mp hz
      have hxi := Finset.mem_sigma.mp (Fintype.mem_piFinset.mp hzp.1 i)
      have hB_s : IsSmooth m (z.1 i).1 := (Finset.mem_filter.mp hxi.1).2.1
      have hB_deg : (z.1 i).1.natDegree ≤ K_deg := (mem_MonicPolyLe.mp (Finset.mem_filter.mp hxi.1).1).2
      have hE_r : IsRough m (z.1 i).2 := (Finset.mem_filter.mp hxi.2).2.1
      have hE_c0 : (z.1 i).2.coeff 0 ≠ 0 := (Finset.mem_filter.mp hxi.2).2.2.1
      have hE_deg : (z.1 i).2.natDegree ≤ k_tup i := (mem_MonicPolyLe.mp (Finset.mem_filter.mp hxi.2).1).2
      have hSp := Finset.mem_filter.mp (Fintype.mem_piFinset.mp hzp.2 i)
      have hSsub := Finset.mem_powerset.mp hSp.1
      have hGm : (∏ f ∈ z.2 i, f).Monic := monic_prod_of_monic _ _ (fun f hf => (mem_IrredLe.mp (hSsub hf)).1)
      have hGc0 : (∏ f ∈ z.2 i, f).coeff 0 ≠ 0 := by
        have hprod_c0 : (∏ f ∈ z.2 i, f).coeff 0 = ∏ f ∈ z.2 i, f.coeff 0 := by
          induction (z.2 i) using Finset.cons_induction with
          | empty => simp
          | cons a s ha ih => rw [Finset.prod_cons, Finset.prod_cons, Polynomial.mul_coeff_zero, ih]
        rw [hprod_c0]
        exact Finset.prod_ne_zero_iff.mpr (fun f hf => (mem_IrredLe.mp (hSsub hf)).2.2.2.2)
      have hGdeg : (∏ f ∈ z.2 i, f).natDegree ≤ 2 * v * (m / 24) := by
        rw [Polynomial.natDegree_prod _ _ (fun f hf => (mem_IrredLe.mp (hSsub hf)).1.ne_zero)]
        calc ∑ f ∈ z.2 i, f.natDegree
            ≤ ∑ _f ∈ z.2 i, (m / 24) := Finset.sum_le_sum (fun f hf => (mem_IrredLe.mp (hSsub hf)).2.2.1)
          _ = (z.2 i).card * (m / 24) := by simp
          _ ≤ 2 * v * (m / 24) := Nat.mul_le_mul_right _ hSp.2
      refine ⟨(hB_s.1.mul hE_r.1).mul hGm, ?_, ?_⟩
      · dsimp only [toD]
        rw [Polynomial.natDegree_mul (hB_s.1.mul hE_r.1).ne_zero hGm.ne_zero,
          Polynomial.natDegree_mul hB_s.1.ne_zero hE_r.1.ne_zero]
        have := hk_hi i
        omega
      · dsimp only [toD]
        rw [Polynomial.mul_coeff_zero, Polynomial.mul_coeff_zero]
        exact mul_ne_zero (mul_ne_zero (coeff_zero_ne_of_isSmooth hB_s) hE_c0) hGc0
    calc ∑ D ∈ P.image toD, ((P.filter (fun z => toD z = D)).card : ℝ) *
            |prob M n (fun a => ∀ i, D i ∣ A_mod (p4 i) a) - 1 / ∏ i, normP (p4 i) (D i)|
        ≤ ∑ D ∈ P.image toD, (((2 ^ 12 : ℝ) * (m : ℝ) ^ 5) ^ 4) *
            |prob M n (fun a => ∀ i, D i ∣ A_mod (p4 i) a) - 1 / ∏ i, normP (p4 i) (D i)| :=
          Finset.sum_le_sum (fun D hD => mul_le_mul_of_nonneg_right (hcard_fiber D hD) (abs_nonneg _))
      _ = (((2 ^ 12 : ℝ) * (m : ℝ) ^ 5) ^ 4) *
            ∑ D ∈ P.image toD, |prob M n (fun a => ∀ i, D i ∣ A_mod (p4 i) a) - 1 / ∏ i, normP (p4 i) (D i)| :=
          (Finset.mul_sum _ _ _).symm
      _ ≤ (((2 ^ 12 : ℝ) * (m : ℝ) ^ 5) ^ 4) * deltaP4 M n K_tot :=
          mul_le_mul_of_nonneg_left (sum_abs_prob_sub_inv_norm_le_deltaP4 M n K_tot (P.image toD) hImg_ok) (by positivity)
  linarith



/-
# Section 4b: Asymptotic Assembly and Proof of `H3`
-/



/- ### Polynomial `X`-stripping and asymptotic helpers -/

lemma exists_X_pow_mul_coeff_zero_ne {p : ℕ} [Fact p.Prime] (g : (ZMod p)[X]) (hg : g.Monic) :
    ∃ (r : ℕ) (E : (ZMod p)[X]), E.Monic ∧ E.coeff 0 ≠ 0 ∧ g = X ^ r * E := by
  induction hd : g.natDegree using Nat.strong_induction_on generalizing g with
  | h d ih =>
    by_cases h0 : g.coeff 0 = 0
    · have hXdvd : (X : (ZMod p)[X]) ∣ g := Polynomial.X_dvd_iff.mpr h0
      rcases hXdvd with ⟨q, hq⟩
      have hqm : q.Monic := by
        have hlc := hg.leadingCoeff
        rw [hq, Polynomial.leadingCoeff_mul, Polynomial.monic_X.leadingCoeff, one_mul] at hlc
        exact hlc
      have hqdeg : q.natDegree < d := by
        have h1 : g.natDegree = 1 + q.natDegree := by
          rw [hq, Polynomial.natDegree_mul Polynomial.monic_X.ne_zero hqm.ne_zero, Polynomial.natDegree_X]
        omega
      obtain ⟨r, E, hEm, hEc0, hqeq⟩ := ih q.natDegree hqdeg q hqm rfl
      refine ⟨r + 1, E, hEm, hEc0, ?_⟩
      rw [hq, hqeq, pow_succ', mul_assoc]
    · exact ⟨0, g, hg, h0, by simp⟩

lemma eventually_log_le_rpow {ε : ℝ} (hε : 0 < ε) (A : ℝ) :
    ∀ᶠ n : ℕ in Filter.atTop, A * Real.log (n : ℝ) ≤ (n : ℝ) ^ ε := by
  have h0 : Filter.Tendsto (fun x : ℝ => Real.log x / x ^ ε) Filter.atTop (nhds 0) :=
    (isLittleO_log_rpow_atTop hε).tendsto_div_nhds_zero
  have hnat : Filter.Tendsto (fun n : ℕ => Real.log (n : ℝ) / (n : ℝ) ^ ε) Filter.atTop (nhds 0) :=
    h0.comp tendsto_natCast_atTop_atTop
  have hmul : Filter.Tendsto (fun n : ℕ => A * (Real.log (n : ℝ) / (n : ℝ) ^ ε)) Filter.atTop (nhds 0) := by
    simpa using hnat.const_mul A
  filter_upwards [hmul.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1)),
    Filter.eventually_ge_atTop (1 : ℕ)] with n hn hn1
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn1
  have hpow_pos : (0 : ℝ) < (n : ℝ) ^ ε := Real.rpow_pos_of_pos hn_pos ε
  have h1 : A * Real.log (n : ℝ) / (n : ℝ) ^ ε < 1 := by
    rwa [← mul_div_assoc] at hn
  exact ((div_lt_one hpow_pos).mp h1).le

lemma eventually_rpow_le_rpow {a b : ℝ} (hab : a < b) (A : ℝ) :
    ∀ᶠ n : ℕ in Filter.atTop, A * (n : ℝ) ^ a ≤ (n : ℝ) ^ b := by
  have hpos : 0 < b - a := by linarith
  have h0 : Filter.Tendsto (fun n : ℕ => A * (n : ℝ) ^ (-(b - a))) Filter.atTop (nhds 0) := by
    have h := (tendsto_rpow_neg_atTop hpos).comp tendsto_natCast_atTop_atTop
    simpa using h.const_mul A
  filter_upwards [h0.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1)),
    Filter.eventually_ge_atTop (1 : ℕ)] with n hn hn1
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn1
  have hb_pos : (0 : ℝ) < (n : ℝ) ^ b := Real.rpow_pos_of_pos hn_pos b
  have hrew : A * (n : ℝ) ^ a = (A * (n : ℝ) ^ (-(b - a))) * (n : ℝ) ^ b := by
    rw [mul_assoc, ← Real.rpow_add hn_pos]; congr 2; ring
  rw [hrew]
  calc (A * (n : ℝ) ^ (-(b - a))) * (n : ℝ) ^ b ≤ 1 * (n : ℝ) ^ b :=
        mul_le_mul_of_nonneg_right hn.le hb_pos.le
    _ = (n : ℝ) ^ b := one_mul _

lemma eventually_const_le_rpow {ε : ℝ} (hε : 0 < ε) (A : ℝ) :
    ∀ᶠ n : ℕ in Filter.atTop, A ≤ (n : ℝ) ^ ε := by
  filter_upwards [eventually_rpow_le_rpow (a := 0) (b := ε) hε A,
    Filter.eventually_ge_atTop (1 : ℕ)] with n hn _
  simpa using hn

/- ### Asymptotic thresholds for `bskk_H3` -/

lemma eventually_log_ge_five : ∀ᶠ n : ℕ in Filter.atTop, (5 : ℝ) ≤ Real.log n := by
  filter_upwards [Filter.eventually_ge_atTop (200 : ℕ)] with n hn
  have he : Real.exp 1 < 2.72 := lt_trans Real.exp_one_lt_d9 (by norm_num)
  have h5 : Real.exp 5 = (Real.exp 1) ^ 5 := by rw [← Real.exp_nat_mul]; norm_num
  have hpow : (Real.exp 1) ^ 5 < (2.72 : ℝ) ^ 5 := pow_lt_pow_left₀ he (Real.exp_pos 1).le (by norm_num)
  have hnum : (2.72 : ℝ) ^ 5 < 200 := by norm_num
  have h200 : Real.exp 5 ≤ (n : ℝ) := by
    have : (200 : ℝ) ≤ n := by exact_mod_cast hn
    linarith
  calc (5 : ℝ) = Real.log (Real.exp 5) := (Real.log_exp 5).symm
    _ ≤ Real.log n := Real.log_le_log (Real.exp_pos 5) h200

lemma eventually_bskk_params {θ : ℝ} (hθ_pos : 0 < θ) (hθ_le : θ ≤ 1 / 2) (n₀ : ℕ) :
    ∀ᶠ n : ℕ in Filter.atTop,
      let K_tot := ⌊θ * (n : ℝ) + (n : ℝ) ^ (88 / 100 : ℝ)⌋₊
      let m_min := ⌊(n : ℝ) ^ (1 / 5 : ℝ)⌋₊
      let m_max := ⌊θ * (n : ℝ) / (20 * Real.log n)⌋₊
      let K_deg_cp := ⌊θ * (n : ℝ) / 2⌋₊
      let ν := ⌈10 * Real.log n⌉₊
      n₀ ≤ n ∧ 100 ≤ n ∧ (5 : ℝ) ≤ Real.log n ∧
      200 ≤ m_min ∧ m_min ≤ m_max ∧ (m_max : ℝ) ≤ (n : ℝ) / 2 ∧
      4 * Real.log (2 * (m_max : ℝ)) * (2 * (m_max : ℝ)) ≤ (K_deg_cp : ℝ) ∧
      K_deg_cp + 2 * ⌈(3 : ℝ) / 2 + 2 * Real.log ((max 11 (2 * m_max / 24) : ℕ) : ℝ)⌉₊ * (2 * m_max / 24) ≤ K_tot ∧
      (n : ℝ) ^ (1 / 5 : ℝ) + 1 ≤ (n : ℝ) ^ (44 / 100 : ℝ) / (20 * Real.log n) ∧
      (n : ℝ) ^ (88 / 100 : ℝ) ≤ θ * (n : ℝ) ∧
      (ν : ℝ) ≤ (1 / 2 : ℝ) * (n : ℝ) ^ (1 / 2 : ℝ) := by
  have h1 := Filter.eventually_ge_atTop (max n₀ 200)
  have h2 := eventually_const_le_rpow (ε := 1 / 5) (by norm_num) 201
  have h3 := eventually_log_le_rpow (ε := 1 / 100) (by norm_num) 1
  have h4 := eventually_rpow_le_rpow (a := 1 / 5) (b := 99 / 100) (by norm_num) (40 / θ)
  have h5 := eventually_const_le_rpow (ε := 1) (by norm_num) (10 / θ)
  have h6 := eventually_rpow_le_rpow (a := 1 / 5) (b := 43 / 100) (by norm_num) 40
  have h7 := eventually_rpow_le_rpow (a := 88 / 100) (b := 1) (by norm_num) (1 / θ)
  have h9 := eventually_rpow_le_rpow (a := 1 / 100) (b := 1 / 2) (by norm_num) 22
  filter_upwards [h1, eventually_log_ge_five, h2, h3, h4, h5, h6, h7, h9]
    with n hn hlog5 h201 hlog_100 hm_comp h10θ h40 h88θ h22
  set K_tot := ⌊θ * (n : ℝ) + (n : ℝ) ^ (88 / 100 : ℝ)⌋₊
  set m_min := ⌊(n : ℝ) ^ (1 / 5 : ℝ)⌋₊
  set m_max := ⌊θ * (n : ℝ) / (20 * Real.log n)⌋₊
  set K_deg_cp := ⌊θ * (n : ℝ) / 2⌋₊
  set ν := ⌈10 * Real.log n⌉₊
  have hn0 : n₀ ≤ n := le_trans (le_max_left _ _) hn
  have hn200 : 200 ≤ n := le_trans (le_max_right _ _) hn
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have hlog_pos : (0 : ℝ) < Real.log n := by linarith
  have hlog_le_100 : Real.log n ≤ (n : ℝ) ^ (1 / 100 : ℝ) := by linarith
  have hm_min_200 : 200 ≤ m_min := Nat.le_floor (by linarith)
  have hm_max_le_real : (m_max : ℝ) ≤ θ * (n : ℝ) / (20 * Real.log n) := Nat.floor_le (by positivity)
  have hm_max_le_half : (m_max : ℝ) ≤ (n : ℝ) / 2 := by
    calc (m_max : ℝ) ≤ θ * (n : ℝ) / (20 * Real.log n) := hm_max_le_real
      _ ≤ (1 / 2) * (n : ℝ) / 1 := div_le_div₀ (by positivity) (by nlinarith) one_pos (by linarith)
      _ = (n : ℝ) / 2 := by ring
  have hm_min_le_max : m_min ≤ m_max := by
    apply Nat.floor_mono
    have h1 : 20 * Real.log n ≤ 20 * (n : ℝ) ^ (1 / 100 : ℝ) := by linarith
    have h2 : (n : ℝ) ^ (1 / 5 : ℝ) * (20 * Real.log n) ≤ θ * (n : ℝ) := by
      calc (n : ℝ) ^ (1 / 5 : ℝ) * (20 * Real.log n)
          ≤ (n : ℝ) ^ (1 / 5 : ℝ) * (20 * (n : ℝ) ^ (1 / 100 : ℝ)) :=
            mul_le_mul_of_nonneg_left h1 (Real.rpow_nonneg hn_pos.le _)
        _ = 20 * ((n : ℝ) ^ (1 / 5 : ℝ) * (n : ℝ) ^ (1 / 100 : ℝ)) := by ring
        _ ≤ (θ / 2) * ((n : ℝ) ^ (99 / 100 : ℝ) * (n : ℝ) ^ (1 / 100 : ℝ)) := by
            have hmul : (n : ℝ) ^ (1 / 5 : ℝ) ≤ (θ / 40) * (n : ℝ) ^ (99 / 100 : ℝ) := by
              have := mul_le_mul_of_nonneg_left hm_comp (show 0 ≤ θ / 40 by positivity)
              have hrew : (θ / 40) * ((40 / θ) * (n : ℝ) ^ (1 / 5 : ℝ)) = (n : ℝ) ^ (1 / 5 : ℝ) := by field_simp
              linarith
            have hnn : 0 ≤ (n : ℝ) ^ (1 / 100 : ℝ) := Real.rpow_nonneg hn_pos.le _
            nlinarith
        _ = (θ / 2) * (n : ℝ) := by
            rw [← Real.rpow_add hn_pos]; norm_num
        _ ≤ θ * (n : ℝ) := by nlinarith
    exact (le_div_iff₀ (by positivity)).mpr h2
  have hdeg_cp : 4 * Real.log (2 * (m_max : ℝ)) * (2 * (m_max : ℝ)) ≤ (K_deg_cp : ℝ) := by
    have hm_max_pos : (0 : ℝ) < m_max := by exact_mod_cast (lt_of_lt_of_le (by omega : 0 < 200) (hm_min_200.trans hm_min_le_max))
    have hlog_le : Real.log (2 * (m_max : ℝ)) ≤ Real.log n := Real.log_le_log (by positivity) (by linarith)
    have h2m_le : 2 * (m_max : ℝ) ≤ θ * (n : ℝ) / (10 * Real.log n) := by
      calc 2 * (m_max : ℝ) ≤ 2 * (θ * (n : ℝ) / (20 * Real.log n)) := by linarith
        _ = θ * (n : ℝ) / (10 * Real.log n) := by ring
    have hprod : 4 * Real.log (2 * (m_max : ℝ)) * (2 * (m_max : ℝ)) ≤ (4 / 10 : ℝ) * θ * (n : ℝ) := by
      calc 4 * Real.log (2 * (m_max : ℝ)) * (2 * (m_max : ℝ))
          ≤ 4 * Real.log n * (θ * (n : ℝ) / (10 * Real.log n)) := by
            have hnn : 0 ≤ Real.log (2 * (m_max : ℝ)) := Real.log_nonneg (by
              have : (200 : ℝ) ≤ m_max := by exact_mod_cast (hm_min_200.trans hm_min_le_max)
              linarith)
            have hmul := mul_le_mul hlog_le h2m_le (by positivity) hlog_pos.le
            linarith
        _ = (4 / 10 : ℝ) * θ * (n : ℝ) := by field_simp
    have hK_gt : θ * (n : ℝ) / 2 - 1 < (K_deg_cp : ℝ) := by linarith [Nat.lt_floor_add_one (θ * (n : ℝ) / 2)]
    have hθn10 : (10 : ℝ) ≤ θ * (n : ℝ) := by
      have := mul_le_mul_of_nonneg_left h10θ hθ_pos.le
      have hrew : θ * (10 / θ) = 10 := by field_simp
      rw [Real.rpow_one] at this; linarith
    linarith
  have hK_cp : K_deg_cp + 2 * ⌈(3 : ℝ) / 2 + 2 * Real.log ((max 11 (2 * m_max / 24) : ℕ) : ℝ)⌉₊ * (2 * m_max / 24) ≤ K_tot := by
    have hceil_le : (⌈(3 : ℝ) / 2 + 2 * Real.log ((max 11 (2 * m_max / 24) : ℕ) : ℝ)⌉₊ : ℝ) ≤ 4 * Real.log n := by
      have hmax_le_n : ((max 11 (2 * m_max / 24) : ℕ) : ℝ) ≤ n := by
        have : max 11 (2 * m_max / 24) ≤ n := max_le (by omega) (by
          have h2m : 2 * m_max ≤ n := by exact_mod_cast (show (2 * m_max : ℝ) ≤ n by linarith)
          omega)
        exact_mod_cast this
      have hlog_max : Real.log ((max 11 (2 * m_max / 24) : ℕ) : ℝ) ≤ Real.log n :=
        Real.log_le_log (by exact_mod_cast (lt_of_lt_of_le (by omega : 0 < 11) (le_max_left 11 _))) hmax_le_n
      have hlog_max_nn : 0 ≤ Real.log ((max 11 (2 * m_max / 24) : ℕ) : ℝ) :=
        Real.log_nonneg (by exact_mod_cast (le_trans (by omega : 1 ≤ 11) (le_max_left 11 _)))
      have hlt := Nat.ceil_lt_add_one (show 0 ≤ (3 : ℝ) / 2 + 2 * Real.log ((max 11 (2 * m_max / 24) : ℕ) : ℝ) by linarith)
      linarith
    have hdiv_le : ((2 * m_max / 24 : ℕ) : ℝ) ≤ θ * (n : ℝ) / (240 * Real.log n) := by
      have h1 : ((2 * m_max / 24 : ℕ) : ℝ) ≤ (2 * (m_max : ℝ)) / 24 := by
        rw [le_div_iff₀ (by norm_num)]
        exact_mod_cast Nat.div_mul_le_self (2 * m_max) 24
      calc ((2 * m_max / 24 : ℕ) : ℝ) ≤ (2 * (m_max : ℝ)) / 24 := h1
        _ ≤ (2 * (θ * (n : ℝ) / (20 * Real.log n))) / 24 := by linarith
        _ = θ * (n : ℝ) / (240 * Real.log n) := by ring
    have hterm2 : ((2 * ⌈(3 : ℝ) / 2 + 2 * Real.log ((max 11 (2 * m_max / 24) : ℕ) : ℝ)⌉₊ * (2 * m_max / 24) : ℕ) : ℝ) ≤
        (1 / 30 : ℝ) * θ * (n : ℝ) := by
      have hmul := mul_le_mul hceil_le hdiv_le (Nat.cast_nonneg _) (by positivity)
      have hrew : 4 * Real.log n * (θ * (n : ℝ) / (240 * Real.log n)) = (1 / 60 : ℝ) * θ * (n : ℝ) := by
        field_simp; norm_num
      rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_ofNat]
      linarith
    have hK_deg_le : (K_deg_cp : ℝ) ≤ θ * (n : ℝ) / 2 := Nat.floor_le (by positivity)
    apply Nat.le_floor
    rw [Nat.cast_add]
    have hnn : (0 : ℝ) ≤ (n : ℝ) ^ (88 / 100 : ℝ) := Real.rpow_nonneg hn_pos.le _
    linarith
  have hm_min_vs_k : (n : ℝ) ^ (1 / 5 : ℝ) + 1 ≤ (n : ℝ) ^ (44 / 100 : ℝ) / (20 * Real.log n) := by
    rw [le_div_iff₀ (by positivity)]
    have h1 : (n : ℝ) ^ (1 / 5 : ℝ) + 1 ≤ 2 * (n : ℝ) ^ (1 / 5 : ℝ) := by linarith
    calc ((n : ℝ) ^ (1 / 5 : ℝ) + 1) * (20 * Real.log n)
        ≤ (2 * (n : ℝ) ^ (1 / 5 : ℝ)) * (20 * (n : ℝ) ^ (1 / 100 : ℝ)) :=
          mul_le_mul h1 (by linarith) (by positivity) (by positivity)
      _ = (40 * (n : ℝ) ^ (1 / 5 : ℝ)) * (n : ℝ) ^ (1 / 100 : ℝ) := by ring
      _ ≤ (n : ℝ) ^ (43 / 100 : ℝ) * (n : ℝ) ^ (1 / 100 : ℝ) :=
          mul_le_mul_of_nonneg_right h40 (Real.rpow_nonneg hn_pos.le _)
      _ = (n : ℝ) ^ (44 / 100 : ℝ) := by rw [← Real.rpow_add hn_pos]; norm_num
  have h88_le_θn : (n : ℝ) ^ (88 / 100 : ℝ) ≤ θ * (n : ℝ) := by
    have := mul_le_mul_of_nonneg_left h88θ hθ_pos.le
    have hrew : θ * ((1 / θ) * (n : ℝ) ^ (88 / 100 : ℝ)) = (n : ℝ) ^ (88 / 100 : ℝ) := by field_simp
    rw [Real.rpow_one] at this; linarith
  have hnu_lt_11 : (ν : ℝ) ≤ 11 * Real.log n := by
    have hlt := Nat.ceil_lt_add_one (show 0 ≤ 10 * Real.log n by positivity)
    linarith
  have hnu_room : (ν : ℝ) ≤ (1 / 2 : ℝ) * (n : ℝ) ^ (1 / 2 : ℝ) := by linarith
  exact ⟨hn0, by omega, hlog5, hm_min_200, hm_min_le_max, hm_max_le_half, hdeg_cp, hK_cp,
    hm_min_vs_k, h88_le_θn, hnu_room⟩

lemma eventually_bskk_err1 :
    ∀ᶠ n : ℕ in Filter.atTop,
      4 * (2 / 3 : ℝ) ^ (⌈10 * Real.log n⌉₊ - 1) ≤ (1 / 4 : ℝ) * (n : ℝ) ^ (-(1 / 1000000 : ℝ)) := by
  have h1 := Filter.eventually_ge_atTop (200 : ℕ)
  have h11 := eventually_rpow_le_rpow (a := -(3 : ℝ)) (b := -(1 / 1000000 : ℝ)) (by norm_num) 24
  filter_upwards [h1, eventually_log_ge_five, h11] with n hn hlog5 hnu_ev
  set ν := ⌈10 * Real.log n⌉₊
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have hnu_ge : 10 * Real.log n - 1 ≤ ((ν - 1 : ℕ) : ℝ) := by
    have h1' : 10 * Real.log n ≤ (ν : ℝ) := Nat.le_ceil _
    have hν1 : 1 ≤ ν := Nat.one_le_iff_ne_zero.mpr (fun h => by rw [h, Nat.cast_zero] at h1'; linarith)
    rw [Nat.cast_sub hν1, Nat.cast_one]; linarith
  have hlog32 : (1 / 3 : ℝ) ≤ Real.log (3 / 2 : ℝ) := by
    have h1' := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 2 / 3 by norm_num)
    have hneg : -Real.log (2 / 3 : ℝ) = Real.log (3 / 2 : ℝ) := by rw [← Real.log_inv, inv_div]
    linarith
  have hpow_le : (2 / 3 : ℝ) ^ (ν - 1) ≤ (3 / 2 : ℝ) * (n : ℝ) ^ (-3 : ℝ) := by
    have hrew : (2 / 3 : ℝ) ^ (ν - 1) = Real.exp (-((ν - 1 : ℕ) : ℝ) * Real.log (3 / 2 : ℝ)) := by
      rw [neg_mul, Real.exp_neg, Real.exp_nat_mul, Real.exp_log (by norm_num), ← inv_pow, inv_div]
    have hrhs : (3 / 2 : ℝ) * (n : ℝ) ^ (-3 : ℝ) = Real.exp (Real.log (3 / 2 : ℝ) - 3 * Real.log n) := by
      rw [Real.rpow_def_of_pos hn_pos]
      conv_lhs => rw [← Real.exp_log (by norm_num : (0 : ℝ) < 3 / 2)]
      rw [← Real.exp_add]; congr 1; ring
    rw [hrew, hrhs]
    apply Real.exp_le_exp.mpr
    nlinarith
  linarith

lemma eventually_bskk_err2 {θ : ℝ} (hθ_pos : 0 < θ) (hθ_le : θ ≤ 1 / 2) :
    ∀ᶠ n : ℕ in Filter.atTop,
      let m_min := ⌊(n : ℝ) ^ (1 / 5 : ℝ)⌋₊
      let m_max := ⌊θ * (n : ℝ) / (20 * Real.log n)⌋₊
      4 * ((Nat.log 2 (m_max / m_min) + 2 : ℕ) : ℝ) *
        (Real.exp 28 * (m_min : ℝ) ^ (-(1 / 160400 : ℝ)) +
         3 * ((4 * (m_max : ℝ)) ^ 8) * (n : ℝ) ^ (-30 : ℝ)) ≤ (1 / 4 : ℝ) * (n : ℝ) ^ (-(1 / 1000000 : ℝ)) := by
  have hp := eventually_bskk_params hθ_pos hθ_le 0
  have h2 := eventually_const_le_rpow (ε := 1 / 5) (by norm_num) 201
  have h12 := eventually_rpow_le_rpow (a := -(1 / 802000 : ℝ) + 1 / 10000000) (b := -(1 / 1000000 : ℝ)) (by norm_num) (300 * Real.exp 28)
  have h13 := eventually_rpow_le_rpow (a := -(21 : ℝ)) (b := -(1 / 1000000 : ℝ)) (by norm_num) (400 * (4 : ℝ) ^ 8)
  have h14 := eventually_log_le_rpow (ε := 1 / 10000000) (by norm_num) 1
  filter_upwards [hp, h2, h12, h13, h14] with n hpn h201 hcp1_ev hcp2_ev hlog_tiny
  obtain ⟨_, hn100, hlog5, hm_min_200, hm_min_le_max, hm_max_le_half, _, _, _, _, _⟩ := hpn
  set m_min := ⌊(n : ℝ) ^ (1 / 5 : ℝ)⌋₊
  set m_max := ⌊θ * (n : ℝ) / (20 * Real.log n)⌋₊
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have hm_min_ge_half : (1 / 2 : ℝ) * (n : ℝ) ^ (1 / 5 : ℝ) ≤ (m_min : ℝ) := by
    have h1 : (n : ℝ) ^ (1 / 5 : ℝ) - 1 < (m_min : ℝ) := by linarith [Nat.lt_floor_add_one ((n : ℝ) ^ (1 / 5 : ℝ))]
    linarith
  have hJ_le : ((Nat.log 2 (m_max / m_min) + 2 : ℕ) : ℝ) ≤ 4 * Real.log n := by
    have h2pow : (2 : ℝ) ^ Nat.log 2 (m_max / m_min) ≤ (n : ℝ) := by
      have h1 : 2 ^ Nat.log 2 (m_max / m_min) ≤ m_max / m_min :=
        Nat.pow_log_le_self 2 (Nat.div_pos hm_min_le_max (by omega)).ne'
      have h2 : m_max / m_min ≤ m_max := Nat.div_le_self _ _
      have h3 : (m_max : ℝ) ≤ n := by linarith
      have h4 : ((2 ^ Nat.log 2 (m_max / m_min) : ℕ) : ℝ) ≤ (m_max : ℝ) := by exact_mod_cast h1.trans h2
      push_cast at h4; linarith
    have hlog_nat : (Nat.log 2 (m_max / m_min) : ℝ) * Real.log 2 ≤ Real.log n := by
      have := Real.log_le_log (by positivity) h2pow
      rwa [Real.log_pow] at this
    have hlog2_ge : (1 / 2 : ℝ) ≤ Real.log 2 := by linarith [Real.log_two_gt_d9]
    push_cast; nlinarith
  have h4J_le : 4 * ((Nat.log 2 (m_max / m_min) + 2 : ℕ) : ℝ) ≤ 16 * Real.log n := by linarith
  have hm_min_rpow : (m_min : ℝ) ^ (-(1 / 160400 : ℝ)) ≤ 2 * (n : ℝ) ^ (-(1 / 802000 : ℝ)) := by
    have h1 : (m_min : ℝ) ^ (-(1 / 160400 : ℝ)) ≤ ((1 / 2 : ℝ) * (n : ℝ) ^ (1 / 5 : ℝ)) ^ (-(1 / 160400 : ℝ)) := by
      rw [Real.rpow_neg (Nat.cast_nonneg _), Real.rpow_neg (by positivity)]
      apply inv_anti₀ (Real.rpow_pos_of_pos (by positivity) _)
      exact Real.rpow_le_rpow (by positivity) hm_min_ge_half (by norm_num)
    have h2 : ((1 / 2 : ℝ) * (n : ℝ) ^ (1 / 5 : ℝ)) ^ (-(1 / 160400 : ℝ)) =
        (2 : ℝ) ^ (1 / 160400 : ℝ) * (n : ℝ) ^ (-(1 / 802000 : ℝ)) := by
      rw [Real.mul_rpow (by norm_num) (Real.rpow_nonneg hn_pos.le _),
        ← Real.rpow_mul hn_pos.le, one_div, Real.inv_rpow (by norm_num),
        Real.rpow_neg (by norm_num), inv_inv]
      norm_num
    have h2le : (2 : ℝ) ^ (1 / 160400 : ℝ) ≤ 2 := by
      calc (2 : ℝ) ^ (1 / 160400 : ℝ) ≤ (2 : ℝ) ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
        _ = 2 := Real.rpow_one 2
    calc (m_min : ℝ) ^ (-(1 / 160400 : ℝ))
        ≤ (2 : ℝ) ^ (1 / 160400 : ℝ) * (n : ℝ) ^ (-(1 / 802000 : ℝ)) := h2 ▸ h1
      _ ≤ 2 * (n : ℝ) ^ (-(1 / 802000 : ℝ)) := mul_le_mul_of_nonneg_right h2le (Real.rpow_nonneg hn_pos.le _)
  have hterm_a : 16 * Real.log n * (Real.exp 28 * (m_min : ℝ) ^ (-(1 / 160400 : ℝ))) ≤ (1 / 8 : ℝ) * (n : ℝ) ^ (-(1 / 1000000 : ℝ)) := by
    have hlog_t : Real.log n ≤ (n : ℝ) ^ (1 / 10000000 : ℝ) := by linarith
    calc 16 * Real.log n * (Real.exp 28 * (m_min : ℝ) ^ (-(1 / 160400 : ℝ)))
        ≤ 16 * (n : ℝ) ^ (1 / 10000000 : ℝ) * (Real.exp 28 * (2 * (n : ℝ) ^ (-(1 / 802000 : ℝ)))) :=
          mul_le_mul (by linarith) (mul_le_mul_of_nonneg_left hm_min_rpow (Real.exp_pos _).le) (by positivity) (by positivity)
      _ = 32 * Real.exp 28 * (n : ℝ) ^ (-(1 / 802000 : ℝ) + 1 / 10000000) := by
          rw [Real.rpow_add hn_pos]; ring
      _ ≤ (1 / 8 : ℝ) * (n : ℝ) ^ (-(1 / 1000000 : ℝ)) := by
          have hnn : 0 ≤ Real.exp 28 * (n : ℝ) ^ (-(1 / 802000 : ℝ) + 1 / 10000000) := by positivity
          linarith
  have hterm_b : 16 * Real.log n * (3 * ((4 * (m_max : ℝ)) ^ 8) * (n : ℝ) ^ (-30 : ℝ)) ≤ (1 / 8 : ℝ) * (n : ℝ) ^ (-(1 / 1000000 : ℝ)) := by
    have h4m_le : (4 * (m_max : ℝ)) ^ 8 ≤ (4 : ℝ) ^ 8 * (n : ℝ) ^ 8 := by
      rw [← mul_pow]
      exact pow_le_pow_left₀ (by positivity) (by linarith) 8
    have hlog_le_n : Real.log n ≤ (n : ℝ) := by linarith [Real.log_le_sub_one_of_pos hn_pos]
    calc 16 * Real.log n * (3 * ((4 * (m_max : ℝ)) ^ 8) * (n : ℝ) ^ (-30 : ℝ))
        ≤ 16 * (n : ℝ) * (3 * ((4 : ℝ) ^ 8 * (n : ℝ) ^ 8) * (n : ℝ) ^ (-30 : ℝ)) :=
          mul_le_mul (by linarith) (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h4m_le (by norm_num)) (Real.rpow_nonneg hn_pos.le _)) (by positivity) (by positivity)
      _ = 48 * (4 : ℝ) ^ 8 * (n : ℝ) ^ (-21 : ℝ) := by
          have h9 : (n : ℝ) * (n : ℝ) ^ 8 * (n : ℝ) ^ (-30 : ℝ) = (n : ℝ) ^ (-21 : ℝ) := by
            rw [show (n : ℝ) * (n : ℝ) ^ 8 = (n : ℝ) ^ (9 : ℝ) by rw [← pow_succ', ← Real.rpow_natCast]; norm_num,
              ← Real.rpow_add hn_pos]; norm_num
          linarith [show 16 * (n : ℝ) * (3 * ((4 : ℝ) ^ 8 * (n : ℝ) ^ 8) * (n : ℝ) ^ (-30 : ℝ)) =
            48 * (4 : ℝ) ^ 8 * ((n : ℝ) * (n : ℝ) ^ 8 * (n : ℝ) ^ (-30 : ℝ)) by ring]
      _ ≤ (1 / 8 : ℝ) * (n : ℝ) ^ (-(1 / 1000000 : ℝ)) := by
          have hnn : 0 ≤ (4 : ℝ) ^ 8 * (n : ℝ) ^ (-21 : ℝ) := by positivity
          linarith
  have hcomb := mul_le_mul_of_nonneg_right h4J_le (show 0 ≤ Real.exp 28 * (m_min : ℝ) ^ (-(1 / 160400 : ℝ)) +
    3 * ((4 * (m_max : ℝ)) ^ 8) * (n : ℝ) ^ (-30 : ℝ) by positivity)
  linarith

lemma eventually_bskk_err3 :
    ∀ᶠ n : ℕ in Filter.atTop,
      Real.exp 52 * ((11 * Real.log n) ^ 4) * (40 * Real.log n) ^ 2 * (2 * Real.log n) * (n : ℝ) ^ (-(3 / 100 : ℝ)) ≤
        (1 / 4 : ℝ) * (n : ℝ) ^ (-(1 / 1000000 : ℝ)) := by
  have h1 := Filter.eventually_ge_atTop (200 : ℕ)
  have h16 := eventually_log_le_rpow (ε := 1 / 1000) (by norm_num) 1
  have h17 := eventually_rpow_le_rpow (a := -(3 / 100 : ℝ) + 7 / 1000) (b := -(1 / 1000000 : ℝ)) (by norm_num)
    (4 * Real.exp 52 * (11 : ℝ) ^ 4 * 40 ^ 2 * 2)
  filter_upwards [h1, eventually_log_ge_five, h16, h17] with n hn hlog5 hlog_1000 hmain_ev
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have hlog_pos : (0 : ℝ) < Real.log n := by linarith
  have hlog7 : (Real.log n) ^ 7 ≤ (n : ℝ) ^ (7 / 1000 : ℝ) := by
    calc (Real.log n) ^ 7 ≤ ((n : ℝ) ^ (1 / 1000 : ℝ)) ^ 7 := pow_le_pow_left₀ hlog_pos.le (by linarith) 7
      _ = (n : ℝ) ^ (7 / 1000 : ℝ) := by rw [← Real.rpow_natCast, ← Real.rpow_mul hn_pos.le]; norm_num
  have hrew : Real.exp 52 * ((11 * Real.log n) ^ 4) * (40 * Real.log n) ^ 2 * (2 * Real.log n) * (n : ℝ) ^ (-(3 / 100 : ℝ)) =
      (Real.exp 52 * (11 : ℝ) ^ 4 * 40 ^ 2 * 2) * ((Real.log n) ^ 7 * (n : ℝ) ^ (-(3 / 100 : ℝ))) := by ring
  rw [hrew]
  calc (Real.exp 52 * (11 : ℝ) ^ 4 * 40 ^ 2 * 2) * ((Real.log n) ^ 7 * (n : ℝ) ^ (-(3 / 100 : ℝ)))
      ≤ (Real.exp 52 * (11 : ℝ) ^ 4 * 40 ^ 2 * 2) * ((n : ℝ) ^ (7 / 1000 : ℝ) * (n : ℝ) ^ (-(3 / 100 : ℝ))) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hlog7 (Real.rpow_nonneg hn_pos.le _)) (by positivity)
    _ = (Real.exp 52 * (11 : ℝ) ^ 4 * 40 ^ 2 * 2) * (n : ℝ) ^ (-(3 / 100 : ℝ) + 7 / 1000) := by
        rw [← Real.rpow_add hn_pos]; congr 2; ring
    _ ≤ (1 / 4 : ℝ) * (n : ℝ) ^ (-(1 / 1000000 : ℝ)) := by linarith

lemma eventually_bskk_err4 :
    ∀ᶠ n : ℕ in Filter.atTop,
      (n : ℝ) * ((11 * Real.log n) ^ 4) * (((2 ^ 12 : ℝ) * ((n : ℝ) ^ (88 / 100 : ℝ)) ^ 5) ^ 4) * (n : ℝ) ^ (-30 : ℝ) ≤
        (1 / 4 : ℝ) * (n : ℝ) ^ (-(1 / 1000000 : ℝ)) := by
  have h1 := Filter.eventually_ge_atTop (200 : ℕ)
  have h3 := eventually_log_le_rpow (ε := 1 / 100) (by norm_num) 1
  have h18 := eventually_rpow_le_rpow (a := -(11 : ℝ)) (b := -(1 / 1000000 : ℝ)) (by norm_num)
    (4 * (11 : ℝ) ^ 4 * ((2 ^ 12 : ℝ) ^ 4))
  filter_upwards [h1, eventually_log_ge_five, h3, h18] with n hn hlog5 hlog_100 hrem_ev
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have hn_ge1 : (1 : ℝ) ≤ n := by exact_mod_cast (show 1 ≤ n by omega)
  have hlog_pos : (0 : ℝ) < Real.log n := by linarith
  have hlog_le_100 : Real.log n ≤ (n : ℝ) ^ (1 / 100 : ℝ) := by linarith
  have hlog4 : (Real.log n) ^ 4 ≤ (n : ℝ) ^ (4 / 100 : ℝ) := by
    calc (Real.log n) ^ 4 ≤ ((n : ℝ) ^ (1 / 100 : ℝ)) ^ 4 := pow_le_pow_left₀ hlog_pos.le hlog_le_100 4
      _ = (n : ℝ) ^ (4 / 100 : ℝ) := by rw [← Real.rpow_natCast, ← Real.rpow_mul hn_pos.le]; norm_num
  have hpow20 : (((n : ℝ) ^ (88 / 100 : ℝ)) ^ 5) ^ 4 = (n : ℝ) ^ (88 / 5 : ℝ) := by
    rw [← pow_mul, ← Real.rpow_natCast, ← Real.rpow_mul hn_pos.le]; norm_num
  have hrew : (n : ℝ) * ((11 * Real.log n) ^ 4) * (((2 ^ 12 : ℝ) * ((n : ℝ) ^ (88 / 100 : ℝ)) ^ 5) ^ 4) * (n : ℝ) ^ (-30 : ℝ) =
      ((11 : ℝ) ^ 4 * (2 ^ 12 : ℝ) ^ 4) * ((Real.log n) ^ 4 * ((n : ℝ) * (((n : ℝ) ^ (88 / 100 : ℝ)) ^ 5) ^ 4 * (n : ℝ) ^ (-30 : ℝ))) := by ring
  rw [hrew, hpow20]
  have hprod : (n : ℝ) ^ (4 / 100 : ℝ) * ((n : ℝ) * (n : ℝ) ^ (88 / 5 : ℝ) * (n : ℝ) ^ (-30 : ℝ)) ≤ (n : ℝ) ^ (-11 : ℝ) := by
    have h1' : (n : ℝ) ^ (4 / 100 : ℝ) * ((n : ℝ) * (n : ℝ) ^ (88 / 5 : ℝ) * (n : ℝ) ^ (-30 : ℝ)) =
        (n : ℝ) ^ (4 / 100 + 1 + 88 / 5 - 30 : ℝ) := by
      calc (n : ℝ) ^ (4 / 100 : ℝ) * ((n : ℝ) * (n : ℝ) ^ (88 / 5 : ℝ) * (n : ℝ) ^ (-30 : ℝ))
          = (n : ℝ) ^ (4 / 100 : ℝ) * ((n : ℝ) ^ (1 : ℝ) * (n : ℝ) ^ (88 / 5 : ℝ) * (n : ℝ) ^ (-30 : ℝ)) := by
            rw [Real.rpow_one]
        _ = (n : ℝ) ^ (4 / 100 + 1 + 88 / 5 - 30 : ℝ) := by
            rw [← Real.rpow_add hn_pos, ← Real.rpow_add hn_pos, ← Real.rpow_add hn_pos]; congr 1; ring
    rw [h1']
    exact Real.rpow_le_rpow_of_exponent_le hn_ge1 (by norm_num)
  calc ((11 : ℝ) ^ 4 * (2 ^ 12 : ℝ) ^ 4) * ((Real.log n) ^ 4 * ((n : ℝ) * (n : ℝ) ^ (88 / 5 : ℝ) * (n : ℝ) ^ (-30 : ℝ)))
      ≤ ((11 : ℝ) ^ 4 * (2 ^ 12 : ℝ) ^ 4) * ((n : ℝ) ^ (4 / 100 : ℝ) * ((n : ℝ) * (n : ℝ) ^ (88 / 5 : ℝ) * (n : ℝ) ^ (-30 : ℝ))) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hlog4 (by positivity)) (by positivity)
    _ ≤ ((11 : ℝ) ^ 4 * (2 ^ 12 : ℝ) ^ 4) * (n : ℝ) ^ (-11 : ℝ) :=
        mul_le_mul_of_nonneg_left hprod (by positivity)
    _ ≤ (1 / 4 : ℝ) * (n : ℝ) ^ (-(1 / 1000000 : ℝ)) := by linarith

/- ### Main Term C helpers -/

lemma prob_div_termC_per_kt {M n m_min m_max m_k k K_tot : ℕ}
    (hM : 1 ≤ M) (hn1 : 1 ≤ n) (hlog5 : (5 : ℝ) ≤ Real.log n)
    (hk_gt_sqrt : (n : ℝ) ^ (1 / 2 : ℝ) < (k : ℝ))
    (hmk_200 : 200 ≤ m_k) (hmk_lo : m_min ≤ m_k) (hmk_hi : m_k ≤ m_max)
    (hmk_le_real : (m_k : ℝ) ≤ (k : ℝ) ^ (88 / 100 : ℝ) / (20 * Real.log n))
    (hmk_ge_half : (k : ℝ) ^ (88 / 100 : ℝ) / (40 * Real.log n) ≤ (m_k : ℝ))
    (hk88_le : (k : ℝ) ^ (88 / 100 : ℝ) ≤ (n : ℝ) ^ (88 / 100 : ℝ))
    (hK_tot_k : k + ⌊8 * (m_k : ℝ) * Real.log (2 * (m_k : ℝ))⌋₊ +
        2 * ⌈(3 : ℝ) / 2 + 2 * Real.log ((max 11 (m_k / 24) : ℕ) : ℝ)⌉₊ * (m_k / 24) ≤ K_tot)
    (hΔ_n : deltaP4 M n K_tot ≤ (n : ℝ) ^ (-30 : ℝ))
    (kt : Fin 4 → ℕ)
    (hk_lo_kt : ∀ i : Fin 4, ⌊8 * (m_k : ℝ) * Real.log (2 * (m_k : ℝ))⌋₊ +
        2 * ⌈(3 : ℝ) / 2 + 2 * Real.log ((max 11 (m_k / 24) : ℕ) : ℝ)⌉₊ * (m_k / 24) ≤ kt i)
    (hk_hi_kt : ∀ i : Fin 4, kt i ≤ k) :
    prob M n (fun a => GoodAnatomy (M := M) (n := n) m_min m_max a ∧
        ∀ i : Fin 4, ∃ E : (ZMod (p4 i))[X], E.Monic ∧ E.coeff 0 ≠ 0 ∧ E.natDegree = kt i ∧ E ∣ A_mod (p4 i) a) ≤
      Real.exp 52 * (40 * Real.log n) ^ 2 * (n : ℝ) ^ (-(3 / 100 : ℝ)) * (1 / (k : ℝ)) +
      (((2 ^ 12 : ℝ) * ((n : ℝ) ^ (88 / 100 : ℝ)) ^ 5) ^ 4) * (n : ℝ) ^ (-30 : ℝ) := by
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast hn1
  have hlog_pos : (0 : ℝ) < Real.log n := by linarith
  have hk_pos : (0 : ℝ) < k := lt_trans (Real.rpow_pos_of_pos hn_pos _) hk_gt_sqrt
  have hk_ge1 : (1 : ℝ) ≤ k := by
    have : 1 ≤ k := by exact_mod_cast (Nat.pos_of_ne_zero (fun h => by rw [h, Nat.cast_zero] at hk_pos; exact lt_irrefl 0 hk_pos))
    exact_mod_cast this
  have hmk_rpos : (0 : ℝ) < m_k := by exact_mod_cast (show 0 < m_k by omega)
  have hmk_ge1 : (1 : ℝ) ≤ m_k := by exact_mod_cast (show 1 ≤ m_k by omega)
  have h94 := prob_good_divisor_deg_tuple_le (M := M) (n := n) (m_min := m_min) (m_max := m_max)
    (m := m_k) (k := k) (K_tot := K_tot) hM hn1 hmk_200 hmk_lo hmk_hi kt hk_lo_kt hk_hi_kt hK_tot_k
  have hm_term : (Real.exp 13 * (m_k : ℝ) ^ ((201 / 200 : ℝ) * Real.log 2 - 1)) ^ 4 ≤
      Real.exp 52 * (40 * Real.log n) ^ 2 * (n : ℝ) ^ (-(3 / 100 : ℝ)) * (1 / (k : ℝ)) := by
    have hexp_le : 4 * ((201 / 200 : ℝ) * Real.log 2 - 1) ≤ -(121 / 100 : ℝ) := by
      have hlog2 := Real.log_two_lt_d9; linarith
    have hpow4 : (Real.exp 13 * (m_k : ℝ) ^ ((201 / 200 : ℝ) * Real.log 2 - 1)) ^ 4 =
        Real.exp 52 * (m_k : ℝ) ^ (4 * ((201 / 200 : ℝ) * Real.log 2 - 1)) := by
      rw [mul_pow, ← Real.exp_nat_mul, ← Real.rpow_natCast, ← Real.rpow_mul hmk_rpos.le]
      congr 1 <;> [congr 1; congr 1] <;> ring
    rw [hpow4]
    have hm121 : (m_k : ℝ) ^ (4 * ((201 / 200 : ℝ) * Real.log 2 - 1)) ≤ (m_k : ℝ) ^ (-(121 / 100 : ℝ)) :=
      Real.rpow_le_rpow_of_exponent_le hmk_ge1 hexp_le
    have hm_lb : (m_k : ℝ) ^ (-(121 / 100 : ℝ)) ≤
        (40 * Real.log n) ^ (121 / 100 : ℝ) * (k : ℝ) ^ (-(88 / 100 : ℝ) * (121 / 100 : ℝ)) := by
      have h1 : (m_k : ℝ) ^ (-(121 / 100 : ℝ)) ≤
          ((k : ℝ) ^ (88 / 100 : ℝ) / (40 * Real.log n)) ^ (-(121 / 100 : ℝ)) := by
        rw [Real.rpow_neg hmk_rpos.le, Real.rpow_neg (by positivity)]
        apply inv_anti₀ (Real.rpow_pos_of_pos (by positivity) _)
        exact Real.rpow_le_rpow (by positivity) hmk_ge_half (by norm_num)
      have h2 : ((k : ℝ) ^ (88 / 100 : ℝ) / (40 * Real.log n)) ^ (-(121 / 100 : ℝ)) =
          (40 * Real.log n) ^ (121 / 100 : ℝ) * (k : ℝ) ^ (-(88 / 100 : ℝ) * (121 / 100 : ℝ)) := by
        rw [Real.div_rpow (Real.rpow_nonneg hk_pos.le _) (by positivity),
          ← Real.rpow_mul hk_pos.le, Real.rpow_neg (by positivity), div_inv_eq_mul, mul_comm]
        congr 2; ring
      exact h2 ▸ h1
    have h40_le : (40 * Real.log n) ^ (121 / 100 : ℝ) ≤ (40 * Real.log n) ^ 2 := by
      rw [← Real.rpow_natCast]
      exact Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)
    have hk_pow_le : (k : ℝ) ^ (-(88 / 100 : ℝ) * (121 / 100 : ℝ)) ≤ (n : ℝ) ^ (-(3 / 100 : ℝ)) * (1 / (k : ℝ)) := by
      have h1 : (k : ℝ) ^ (-(88 / 100 : ℝ) * (121 / 100 : ℝ)) ≤ (k : ℝ) ^ (-(106 / 100 : ℝ)) :=
        Real.rpow_le_rpow_of_exponent_le hk_ge1 (by norm_num)
      have h2 : (k : ℝ) ^ (-(106 / 100 : ℝ)) = (k : ℝ) ^ (-(6 / 100 : ℝ)) * (1 / (k : ℝ)) := by
        rw [one_div, ← Real.rpow_neg_one, ← Real.rpow_add hk_pos]; norm_num
      have h3 : (k : ℝ) ^ (-(6 / 100 : ℝ)) ≤ (n : ℝ) ^ (-(3 / 100 : ℝ)) := by
        have h4 : ((n : ℝ) ^ (1 / 2 : ℝ)) ^ (-(6 / 100 : ℝ)) = (n : ℝ) ^ (-(3 / 100 : ℝ)) := by
          rw [← Real.rpow_mul hn_pos.le]; norm_num
        rw [← h4, Real.rpow_neg hk_pos.le, Real.rpow_neg (Real.rpow_nonneg hn_pos.le _)]
        apply inv_anti₀ (Real.rpow_pos_of_pos (Real.rpow_pos_of_pos hn_pos _) _)
        exact Real.rpow_le_rpow (Real.rpow_nonneg hn_pos.le _) hk_gt_sqrt.le (by norm_num)
      calc _ ≤ (k : ℝ) ^ (-(6 / 100 : ℝ)) * (1 / (k : ℝ)) := h2 ▸ h1
        _ ≤ (n : ℝ) ^ (-(3 / 100 : ℝ)) * (1 / (k : ℝ)) := mul_le_mul_of_nonneg_right h3 (by positivity)
    calc Real.exp 52 * (m_k : ℝ) ^ (4 * ((201 / 200 : ℝ) * Real.log 2 - 1))
        ≤ Real.exp 52 * ((40 * Real.log n) ^ (121 / 100 : ℝ) * (k : ℝ) ^ (-(88 / 100 : ℝ) * (121 / 100 : ℝ))) :=
          mul_le_mul_of_nonneg_left (hm121.trans hm_lb) (Real.exp_pos _).le
      _ ≤ Real.exp 52 * ((40 * Real.log n) ^ 2 * ((n : ℝ) ^ (-(3 / 100 : ℝ)) * (1 / (k : ℝ)))) :=
          mul_le_mul_of_nonneg_left (mul_le_mul h40_le hk_pow_le (Real.rpow_nonneg hk_pos.le _) (by positivity)) (Real.exp_pos _).le
      _ = Real.exp 52 * (40 * Real.log n) ^ 2 * (n : ℝ) ^ (-(3 / 100 : ℝ)) * (1 / (k : ℝ)) := by ring
  have hrem_term : (((2 ^ 12 : ℝ) * (m_k : ℝ) ^ 5) ^ 4) * deltaP4 M n K_tot ≤
      (((2 ^ 12 : ℝ) * ((n : ℝ) ^ (88 / 100 : ℝ)) ^ 5) ^ 4) * (n : ℝ) ^ (-30 : ℝ) := by
    have hmk_le_n88 : (m_k : ℝ) ≤ (n : ℝ) ^ (88 / 100 : ℝ) := by
      calc (m_k : ℝ) ≤ (k : ℝ) ^ (88 / 100 : ℝ) / (20 * Real.log n) := hmk_le_real
        _ ≤ (k : ℝ) ^ (88 / 100 : ℝ) / 1 := div_le_div_of_nonneg_left (Real.rpow_nonneg hk_pos.le _) one_pos (by linarith)
        _ = (k : ℝ) ^ (88 / 100 : ℝ) := div_one _
        _ ≤ (n : ℝ) ^ (88 / 100 : ℝ) := hk88_le
    have hpow_le : (((2 ^ 12 : ℝ) * (m_k : ℝ) ^ 5) ^ 4) ≤ (((2 ^ 12 : ℝ) * ((n : ℝ) ^ (88 / 100 : ℝ)) ^ 5) ^ 4) :=
      pow_le_pow_left₀ (by positivity)
        (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hmk_rpos.le hmk_le_n88 5) (by positivity)) 4
    have hdel_nn : 0 ≤ deltaP4 M n K_tot :=
      Finset.sum_nonneg (fun d _ => Finset.sum_nonneg (fun c _ => deltaP4Term_nonneg M n K_tot d c))
    exact mul_le_mul hpow_le hΔ_n hdel_nn (by positivity)
  linarith

lemma prob_div_termC_per_k {M n : ℕ} {θ : ℝ} (hM : 1 ≤ M) (hn100 : 100 ≤ n)
    (hθ_pos : 0 < θ) (hθ_le : θ ≤ 1 / 2)
    (hlog5 : (5 : ℝ) ≤ Real.log n)
    (hm_min_200 : 200 ≤ ⌊(n : ℝ) ^ (1 / 5 : ℝ)⌋₊)
    (hm_max_le_half : (⌊θ * (n : ℝ) / (20 * Real.log n)⌋₊ : ℝ) ≤ (n : ℝ) / 2)
    (hm_min_vs_k : (n : ℝ) ^ (1 / 5 : ℝ) + 1 ≤ (n : ℝ) ^ (44 / 100 : ℝ) / (20 * Real.log n))
    (h88_le_θn : (n : ℝ) ^ (88 / 100 : ℝ) ≤ θ * (n : ℝ))
    (hnu_room : (⌈10 * Real.log n⌉₊ : ℝ) ≤ (1 / 2 : ℝ) * (n : ℝ) ^ (1 / 2 : ℝ))
    (hΔ_n : deltaP4 M n ⌊θ * (n : ℝ) + (n : ℝ) ^ (88 / 100 : ℝ)⌋₊ ≤ (n : ℝ) ^ (-30 : ℝ))
    {k : ℕ} (hk : k ∈ Finset.Icc (Nat.sqrt n + 1) ⌊θ * (n : ℝ)⌋₊) :
    let m_min := ⌊(n : ℝ) ^ (1 / 5 : ℝ)⌋₊
    let m_max := ⌊θ * (n : ℝ) / (20 * Real.log n)⌋₊
    let ν := ⌈10 * Real.log n⌉₊
    let ktups : Finset (Fin 4 → ℕ) := Fintype.piFinset (fun _ : Fin 4 => Finset.Ioc (k - ν) k)
    let E_C_term (kt : Fin 4 → ℕ) (a : Fin n → Fin (M + 1)) : Prop :=
      GoodAnatomy (M := M) (n := n) m_min m_max a ∧
        ∀ i : Fin 4, ∃ E : (ZMod (p4 i))[X], E.Monic ∧ E.coeff 0 ≠ 0 ∧ E.natDegree = kt i ∧ E ∣ A_mod (p4 i) a
    ∑ kt ∈ ktups, prob M n (E_C_term kt) ≤
      (11 * Real.log n) ^ 4 * (Real.exp 52 * (40 * Real.log n) ^ 2 * (n : ℝ) ^ (-(3 / 100 : ℝ)) * (1 / (k : ℝ))) +
      (11 * Real.log n) ^ 4 * (((2 ^ 12 : ℝ) * ((n : ℝ) ^ (88 / 100 : ℝ)) ^ 5) ^ 4) * (n : ℝ) ^ (-30 : ℝ) := by
  dsimp only
  set K_tot := ⌊θ * (n : ℝ) + (n : ℝ) ^ (88 / 100 : ℝ)⌋₊
  set m_min := ⌊(n : ℝ) ^ (1 / 5 : ℝ)⌋₊
  set m_max := ⌊θ * (n : ℝ) / (20 * Real.log n)⌋₊
  set ν := ⌈10 * Real.log n⌉₊
  let ktups : Finset (Fin 4 → ℕ) := Fintype.piFinset (fun _ : Fin 4 => Finset.Ioc (k - ν) k)
  let E_C_term (kt : Fin 4 → ℕ) (a : Fin n → Fin (M + 1)) : Prop :=
    GoodAnatomy (M := M) (n := n) m_min m_max a ∧
      ∀ i : Fin 4, ∃ E : (ZMod (p4 i))[X], E.Monic ∧ E.coeff 0 ≠ 0 ∧ E.natDegree = kt i ∧ E ∣ A_mod (p4 i) a
  have hn1 : 1 ≤ n := by omega
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast hn1
  have hlog_pos : (0 : ℝ) < Real.log n := by linarith
  rw [Finset.mem_Icc] at hk
  have hk_gt_sqrt : (n : ℝ) ^ (1 / 2 : ℝ) < (k : ℝ) := by
    have hsq : n < k ^ 2 := by
      have := Nat.lt_succ_sqrt n
      have hle : Nat.sqrt n + 1 ≤ k := hk.1
      nlinarith
    have hsq_r : (n : ℝ) < (k : ℝ) ^ 2 := by exact_mod_cast hsq
    have hk_pos : (0 : ℝ) < k := by exact_mod_cast (show 0 < k by omega)
    calc (n : ℝ) ^ (1 / 2 : ℝ) < ((k : ℝ) ^ 2) ^ (1 / 2 : ℝ) :=
          Real.rpow_lt_rpow hn_pos.le hsq_r (by norm_num)
      _ = (k : ℝ) := by rw [← Real.rpow_natCast, ← Real.rpow_mul hk_pos.le]; norm_num
  have hk_pos : (0 : ℝ) < k := lt_trans (Real.rpow_pos_of_pos hn_pos _) hk_gt_sqrt
  have hk_le_θn : (k : ℝ) ≤ θ * (n : ℝ) := by
    have h1 : (k : ℝ) ≤ (⌊θ * (n : ℝ)⌋₊ : ℝ) := by exact_mod_cast hk.2
    exact h1.trans (Nat.floor_le (by positivity))
  have hk_le_n : (k : ℝ) ≤ (n : ℝ) := by nlinarith
  set m_k := ⌊(k : ℝ) ^ (88 / 100 : ℝ) / (20 * Real.log n)⌋₊
  have hk88_ge : (n : ℝ) ^ (44 / 100 : ℝ) ≤ (k : ℝ) ^ (88 / 100 : ℝ) := by
    calc (n : ℝ) ^ (44 / 100 : ℝ) = ((n : ℝ) ^ (1 / 2 : ℝ)) ^ (88 / 100 : ℝ) := by
          rw [← Real.rpow_mul hn_pos.le]; norm_num
      _ ≤ (k : ℝ) ^ (88 / 100 : ℝ) := Real.rpow_le_rpow (Real.rpow_nonneg hn_pos.le _) hk_gt_sqrt.le (by norm_num)
  have hk88_le : (k : ℝ) ^ (88 / 100 : ℝ) ≤ (n : ℝ) ^ (88 / 100 : ℝ) :=
    Real.rpow_le_rpow hk_pos.le hk_le_n (by norm_num)
  have hmk_lo : m_min ≤ m_k := by
    apply Nat.floor_mono
    have h1 : (n : ℝ) ^ (44 / 100 : ℝ) / (20 * Real.log n) ≤ (k : ℝ) ^ (88 / 100 : ℝ) / (20 * Real.log n) :=
      div_le_div_of_nonneg_right hk88_ge (by positivity)
    linarith
  have hmk_hi : m_k ≤ m_max := by
    apply Nat.floor_mono
    exact div_le_div_of_nonneg_right (hk88_le.trans h88_le_θn) (by positivity)
  have hmk_200 : 200 ≤ m_k := le_trans hm_min_200 hmk_lo
  have hmk_le_real : (m_k : ℝ) ≤ (k : ℝ) ^ (88 / 100 : ℝ) / (20 * Real.log n) := Nat.floor_le (by positivity)
  have hmk_ge_half : (k : ℝ) ^ (88 / 100 : ℝ) / (40 * Real.log n) ≤ (m_k : ℝ) := by
    have hlt : (k : ℝ) ^ (88 / 100 : ℝ) / (20 * Real.log n) < (m_k : ℝ) + 1 :=
      Nat.lt_floor_add_one ((k : ℝ) ^ (88 / 100 : ℝ) / (20 * Real.log n))
    have hhalf : (k : ℝ) ^ (88 / 100 : ℝ) / (40 * Real.log n) =
        (1 / 2 : ℝ) * ((k : ℝ) ^ (88 / 100 : ℝ) / (20 * Real.log n)) := by ring
    have h200 : (200 : ℝ) ≤ m_k := by exact_mod_cast hmk_200
    linarith
  have hdeg_sieve_le : (⌊8 * (m_k : ℝ) * Real.log (2 * (m_k : ℝ))⌋₊ : ℝ) +
      ((2 * ⌈(3 : ℝ) / 2 + 2 * Real.log ((max 11 (m_k / 24) : ℕ) : ℝ)⌉₊ * (m_k / 24) : ℕ) : ℝ) ≤
      (1 / 2 : ℝ) * (k : ℝ) ^ (88 / 100 : ℝ) := by
    have h2mk_le_n : 2 * (m_k : ℝ) ≤ n := by
      have : (m_k : ℝ) ≤ m_max := by exact_mod_cast hmk_hi
      linarith
    have hlog_2mk : Real.log (2 * (m_k : ℝ)) ≤ Real.log n := Real.log_le_log (by positivity) h2mk_le_n
    have h1 : (⌊8 * (m_k : ℝ) * Real.log (2 * (m_k : ℝ))⌋₊ : ℝ) ≤ (2 / 5 : ℝ) * (k : ℝ) ^ (88 / 100 : ℝ) := by
      have h200' : (200 : ℝ) ≤ m_k := by exact_mod_cast hmk_200
      have hlog_nn : 0 ≤ Real.log (2 * (m_k : ℝ)) := Real.log_nonneg (by linarith)
      calc (⌊8 * (m_k : ℝ) * Real.log (2 * (m_k : ℝ))⌋₊ : ℝ)
          ≤ 8 * (m_k : ℝ) * Real.log (2 * (m_k : ℝ)) := Nat.floor_le (by positivity)
        _ ≤ 8 * ((k : ℝ) ^ (88 / 100 : ℝ) / (20 * Real.log n)) * Real.log n := by
            have hmul := mul_le_mul hmk_le_real hlog_2mk hlog_nn (by positivity)
            linarith
        _ = (2 / 5 : ℝ) * (k : ℝ) ^ (88 / 100 : ℝ) := by field_simp; norm_num
    have h2 : ((2 * ⌈(3 : ℝ) / 2 + 2 * Real.log ((max 11 (m_k / 24) : ℕ) : ℝ)⌉₊ * (m_k / 24) : ℕ) : ℝ) ≤
        (1 / 10 : ℝ) * (k : ℝ) ^ (88 / 100 : ℝ) := by
      have hceil_le : (⌈(3 : ℝ) / 2 + 2 * Real.log ((max 11 (m_k / 24) : ℕ) : ℝ)⌉₊ : ℝ) ≤ 4 * Real.log n := by
        have hmax_le_n : ((max 11 (m_k / 24) : ℕ) : ℝ) ≤ n := by
          have : max 11 (m_k / 24) ≤ n := max_le (by omega) (by
            have : m_k ≤ n := by exact_mod_cast (show (m_k : ℝ) ≤ n by linarith)
            omega)
          exact_mod_cast this
        have hlog_max : Real.log ((max 11 (m_k / 24) : ℕ) : ℝ) ≤ Real.log n :=
          Real.log_le_log (by exact_mod_cast (lt_of_lt_of_le (by omega : 0 < 11) (le_max_left 11 _))) hmax_le_n
        have hlog_max_nn : 0 ≤ Real.log ((max 11 (m_k / 24) : ℕ) : ℝ) :=
          Real.log_nonneg (by exact_mod_cast (le_trans (by omega : 1 ≤ 11) (le_max_left 11 _)))
        have hlt := Nat.ceil_lt_add_one (show 0 ≤ (3 : ℝ) / 2 + 2 * Real.log ((max 11 (m_k / 24) : ℕ) : ℝ) by linarith)
        linarith
      have hdiv_le : ((m_k / 24 : ℕ) : ℝ) ≤ (k : ℝ) ^ (88 / 100 : ℝ) / (480 * Real.log n) := by
        have h1' : ((m_k / 24 : ℕ) : ℝ) ≤ (m_k : ℝ) / 24 := by
          rw [le_div_iff₀ (by norm_num)]; exact_mod_cast Nat.div_mul_le_self m_k 24
        calc ((m_k / 24 : ℕ) : ℝ) ≤ (m_k : ℝ) / 24 := h1'
          _ ≤ ((k : ℝ) ^ (88 / 100 : ℝ) / (20 * Real.log n)) / 24 := by linarith
          _ = (k : ℝ) ^ (88 / 100 : ℝ) / (480 * Real.log n) := by ring
      have hmul := mul_le_mul hceil_le hdiv_le (Nat.cast_nonneg _) (by positivity)
      have hrew : 4 * Real.log n * ((k : ℝ) ^ (88 / 100 : ℝ) / (480 * Real.log n)) = (1 / 120 : ℝ) * (k : ℝ) ^ (88 / 100 : ℝ) := by
        field_simp; norm_num
      have hk88_nn : 0 ≤ (k : ℝ) ^ (88 / 100 : ℝ) := Real.rpow_nonneg hk_pos.le _
      rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_ofNat]
      linarith
    linarith
  have hK_tot_k : k + ⌊8 * (m_k : ℝ) * Real.log (2 * (m_k : ℝ))⌋₊ +
      2 * ⌈(3 : ℝ) / 2 + 2 * Real.log ((max 11 (m_k / 24) : ℕ) : ℝ)⌉₊ * (m_k / 24) ≤ K_tot := by
    apply Nat.le_floor
    rw [Nat.cast_add, Nat.cast_add]
    linarith
  have hper_kt : ∀ kt ∈ ktups, prob M n (E_C_term kt) ≤
      Real.exp 52 * (40 * Real.log n) ^ 2 * (n : ℝ) ^ (-(3 / 100 : ℝ)) * (1 / (k : ℝ)) +
      (((2 ^ 12 : ℝ) * ((n : ℝ) ^ (88 / 100 : ℝ)) ^ 5) ^ 4) * (n : ℝ) ^ (-30 : ℝ) := by
    intro kt hkt
    have hkt_mem : ∀ i : Fin 4, k - ν < kt i ∧ kt i ≤ k := fun i =>
      Finset.mem_Ioc.mp (Fintype.mem_piFinset.mp hkt i)
    have hk_lo_kt : ∀ i : Fin 4, ⌊8 * (m_k : ℝ) * Real.log (2 * (m_k : ℝ))⌋₊ +
        2 * ⌈(3 : ℝ) / 2 + 2 * Real.log ((max 11 (m_k / 24) : ℕ) : ℝ)⌉₊ * (m_k / 24) ≤ kt i := by
      intro i
      have h1 : (k : ℝ) - (ν : ℝ) ≤ (kt i : ℝ) := by
        have := (hkt_mem i).1
        by_cases hknu : ν ≤ k
        · have : k - ν ≤ kt i := by omega
          have hcast : ((k - ν : ℕ) : ℝ) ≤ (kt i : ℝ) := by exact_mod_cast this
          rwa [Nat.cast_sub hknu] at hcast
        · have : (k : ℝ) - (ν : ℝ) ≤ 0 := by
            have : (k : ℝ) < (ν : ℝ) := by exact_mod_cast (not_le.mp hknu)
            linarith
          linarith [Nat.cast_nonneg (α := ℝ) (kt i)]
      have hk88_le_k : (k : ℝ) ^ (88 / 100 : ℝ) ≤ (k : ℝ) := by
        have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast (show 1 ≤ k by omega)
        calc (k : ℝ) ^ (88 / 100 : ℝ) ≤ (k : ℝ) ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hk1 (by norm_num)
          _ = k := Real.rpow_one _
      exact_mod_cast (show ((⌊8 * (m_k : ℝ) * Real.log (2 * (m_k : ℝ))⌋₊ +
          2 * ⌈(3 : ℝ) / 2 + 2 * Real.log ((max 11 (m_k / 24) : ℕ) : ℝ)⌉₊ * (m_k / 24) : ℕ) : ℝ) ≤ (kt i : ℝ) by
        rw [Nat.cast_add]; linarith)
    exact prob_div_termC_per_kt hM hn1 hlog5 hk_gt_sqrt hmk_200 hmk_lo hmk_hi hmk_le_real
      hmk_ge_half hk88_le hK_tot_k hΔ_n kt hk_lo_kt (fun i => (hkt_mem i).2)
  have hcard_kt : (ktups.card : ℝ) ≤ (11 * Real.log n) ^ 4 := by
    have h1 : ktups.card ≤ ν ^ 4 := by
      rw [Fintype.card_piFinset]
      calc ∏ _i : Fin 4, (Finset.Ioc (k - ν) k).card
          ≤ ∏ _i : Fin 4, ν := Finset.prod_le_prod' (fun _ _ => by simp [Nat.card_Ioc]; omega)
        _ = ν ^ 4 := by simp
    have h2 : (ktups.card : ℝ) ≤ (ν : ℝ) ^ 4 := by exact_mod_cast h1
    have hnu_le : (ν : ℝ) ≤ 11 * Real.log n := by
      have := Nat.ceil_lt_add_one (show 0 ≤ 10 * Real.log n by positivity)
      linarith
    exact h2.trans (pow_le_pow_left₀ (Nat.cast_nonneg _) hnu_le 4)
  calc ∑ kt ∈ ktups, prob M n (E_C_term kt)
      ≤ ∑ _kt ∈ ktups,
          (Real.exp 52 * (40 * Real.log n) ^ 2 * (n : ℝ) ^ (-(3 / 100 : ℝ)) * (1 / (k : ℝ)) +
           (((2 ^ 12 : ℝ) * ((n : ℝ) ^ (88 / 100 : ℝ)) ^ 5) ^ 4) * (n : ℝ) ^ (-30 : ℝ)) :=
        Finset.sum_le_sum hper_kt
    _ = (ktups.card : ℝ) *
          (Real.exp 52 * (40 * Real.log n) ^ 2 * (n : ℝ) ^ (-(3 / 100 : ℝ)) * (1 / (k : ℝ)) +
           (((2 ^ 12 : ℝ) * ((n : ℝ) ^ (88 / 100 : ℝ)) ^ 5) ^ 4) * (n : ℝ) ^ (-30 : ℝ)) := by
        rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ (11 * Real.log n) ^ 4 *
          (Real.exp 52 * (40 * Real.log n) ^ 2 * (n : ℝ) ^ (-(3 / 100 : ℝ)) * (1 / (k : ℝ)) +
           (((2 ^ 12 : ℝ) * ((n : ℝ) ^ (88 / 100 : ℝ)) ^ 5) ^ 4) * (n : ℝ) ^ (-30 : ℝ)) :=
        mul_le_mul_of_nonneg_right hcard_kt (by positivity)
    _ = _ := by ring

lemma prob_div_termC_le {M n : ℕ} {θ : ℝ} (hM : 1 ≤ M) (hn100 : 100 ≤ n)
    (hθ_pos : 0 < θ) (hθ_le : θ ≤ 1 / 2)
    (hlog5 : (5 : ℝ) ≤ Real.log n)
    (hm_min_200 : 200 ≤ ⌊(n : ℝ) ^ (1 / 5 : ℝ)⌋₊)
    (hm_max_le_half : (⌊θ * (n : ℝ) / (20 * Real.log n)⌋₊ : ℝ) ≤ (n : ℝ) / 2)
    (hm_min_vs_k : (n : ℝ) ^ (1 / 5 : ℝ) + 1 ≤ (n : ℝ) ^ (44 / 100 : ℝ) / (20 * Real.log n))
    (h88_le_θn : (n : ℝ) ^ (88 / 100 : ℝ) ≤ θ * (n : ℝ))
    (hnu_room : (⌈10 * Real.log n⌉₊ : ℝ) ≤ (1 / 2 : ℝ) * (n : ℝ) ^ (1 / 2 : ℝ))
    (hΔ_n : deltaP4 M n ⌊θ * (n : ℝ) + (n : ℝ) ^ (88 / 100 : ℝ)⌋₊ ≤ (n : ℝ) ^ (-30 : ℝ))
    (herr3 : Real.exp 52 * ((11 * Real.log n) ^ 4) * (40 * Real.log n) ^ 2 * (2 * Real.log n) * (n : ℝ) ^ (-(3 / 100 : ℝ)) ≤
      (1 / 4 : ℝ) * (n : ℝ) ^ (-(1 / 1000000 : ℝ)))
    (herr4 : (n : ℝ) * ((11 * Real.log n) ^ 4) * (((2 ^ 12 : ℝ) * ((n : ℝ) ^ (88 / 100 : ℝ)) ^ 5) ^ 4) * (n : ℝ) ^ (-30 : ℝ) ≤
      (1 / 4 : ℝ) * (n : ℝ) ^ (-(1 / 1000000 : ℝ))) :
    let m_min := ⌊(n : ℝ) ^ (1 / 5 : ℝ)⌋₊
    let m_max := ⌊θ * (n : ℝ) / (20 * Real.log n)⌋₊
    let ν := ⌈10 * Real.log n⌉₊
    let ks := Finset.Icc (Nat.sqrt n + 1) ⌊θ * (n : ℝ)⌋₊
    let ktups (k : ℕ) : Finset (Fin 4 → ℕ) := Fintype.piFinset (fun _ : Fin 4 => Finset.Ioc (k - ν) k)
    let E_C_term (_k : ℕ) (kt : Fin 4 → ℕ) (a : Fin n → Fin (M + 1)) : Prop :=
      GoodAnatomy (M := M) (n := n) m_min m_max a ∧
        ∀ i : Fin 4, ∃ E : (ZMod (p4 i))[X], E.Monic ∧ E.coeff 0 ≠ 0 ∧ E.natDegree = kt i ∧ E ∣ A_mod (p4 i) a
    ∑ k ∈ ks, ∑ kt ∈ ktups k, prob M n (E_C_term k kt) ≤ (1 / 2 : ℝ) * (n : ℝ) ^ (-(1 / 1000000 : ℝ)) := by
  dsimp only
  set m_min := ⌊(n : ℝ) ^ (1 / 5 : ℝ)⌋₊
  set m_max := ⌊θ * (n : ℝ) / (20 * Real.log n)⌋₊
  set ν := ⌈10 * Real.log n⌉₊
  set c : ℝ := 1 / 1000000
  let ks := Finset.Icc (Nat.sqrt n + 1) ⌊θ * (n : ℝ)⌋₊
  let ktups (k : ℕ) : Finset (Fin 4 → ℕ) := Fintype.piFinset (fun _ : Fin 4 => Finset.Ioc (k - ν) k)
  let E_C_term (_k : ℕ) (kt : Fin 4 → ℕ) (a : Fin n → Fin (M + 1)) : Prop :=
    GoodAnatomy (M := M) (n := n) m_min m_max a ∧
      ∀ i : Fin 4, ∃ E : (ZMod (p4 i))[X], E.Monic ∧ E.coeff 0 ≠ 0 ∧ E.natDegree = kt i ∧ E ∣ A_mod (p4 i) a
  have hn1 : 1 ≤ n := by omega
  have hlog_pos : (0 : ℝ) < Real.log n := by linarith
  have hper_k : ∀ k ∈ ks, ∑ kt ∈ ktups k, prob M n (E_C_term k kt) ≤
      (11 * Real.log n) ^ 4 * (Real.exp 52 * (40 * Real.log n) ^ 2 * (n : ℝ) ^ (-(3 / 100 : ℝ)) * (1 / (k : ℝ))) +
      (11 * Real.log n) ^ 4 * (((2 ^ 12 : ℝ) * ((n : ℝ) ^ (88 / 100 : ℝ)) ^ 5) ^ 4) * (n : ℝ) ^ (-30 : ℝ) :=
    fun k hk => prob_div_termC_per_k hM hn100 hθ_pos hθ_le hlog5 hm_min_200 hm_max_le_half
      hm_min_vs_k h88_le_θn hnu_room hΔ_n hk
  have hks_sub : ks ⊆ Finset.Icc 1 n := by
    intro k hk
    rw [Finset.mem_Icc] at hk ⊢
    refine ⟨by omega, ?_⟩
    have h1 : (⌊θ * (n : ℝ)⌋₊ : ℝ) ≤ (n : ℝ) := (Nat.floor_le (by positivity)).trans (by nlinarith)
    exact le_trans hk.2 (by exact_mod_cast h1)
  have hharm : ∑ k ∈ ks, (1 / (k : ℝ)) ≤ 2 * Real.log n := by
    calc ∑ k ∈ ks, (1 / (k : ℝ))
        ≤ ∑ k ∈ Finset.Icc 1 n, (1 / (k : ℝ)) :=
          Finset.sum_le_sum_of_subset_of_nonneg hks_sub (fun k _ _ => by positivity)
      _ ≤ 1 + Real.log n := harmonic_le_one_add_log n hn1
      _ ≤ 2 * Real.log n := by linarith
  have hks_card : (ks.card : ℝ) ≤ n := by
    have h1 : ks.card ≤ (Finset.Icc 1 n).card := Finset.card_le_card hks_sub
    have h2 : (Finset.Icc 1 n).card = n := by rw [Nat.card_Icc]; omega
    exact_mod_cast (h2 ▸ h1)
  calc ∑ k ∈ ks, ∑ kt ∈ ktups k, prob M n (E_C_term k kt)
      ≤ ∑ k ∈ ks, ((11 * Real.log n) ^ 4 * (Real.exp 52 * (40 * Real.log n) ^ 2 * (n : ℝ) ^ (-(3 / 100 : ℝ)) * (1 / (k : ℝ))) +
          (11 * Real.log n) ^ 4 * (((2 ^ 12 : ℝ) * ((n : ℝ) ^ (88 / 100 : ℝ)) ^ 5) ^ 4) * (n : ℝ) ^ (-30 : ℝ)) :=
        Finset.sum_le_sum hper_k
    _ = ((11 * Real.log n) ^ 4 * (Real.exp 52 * (40 * Real.log n) ^ 2 * (n : ℝ) ^ (-(3 / 100 : ℝ)))) * (∑ k ∈ ks, 1 / (k : ℝ)) +
        (ks.card : ℝ) * ((11 * Real.log n) ^ 4 * (((2 ^ 12 : ℝ) * ((n : ℝ) ^ (88 / 100 : ℝ)) ^ 5) ^ 4) * (n : ℝ) ^ (-30 : ℝ)) := by
        rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, Finset.mul_sum]
        congr 1; apply Finset.sum_congr rfl; intro _ _; ring
    _ ≤ ((11 * Real.log n) ^ 4 * (Real.exp 52 * (40 * Real.log n) ^ 2 * (n : ℝ) ^ (-(3 / 100 : ℝ)))) * (2 * Real.log n) +
        (n : ℝ) * ((11 * Real.log n) ^ 4 * (((2 ^ 12 : ℝ) * ((n : ℝ) ^ (88 / 100 : ℝ)) ^ 5) ^ 4) * (n : ℝ) ^ (-30 : ℝ)) := by
        apply add_le_add
        · exact mul_le_mul_of_nonneg_left hharm (by positivity)
        · exact mul_le_mul_of_nonneg_right hks_card (by positivity)
    _ ≤ (1 / 4 : ℝ) * (n : ℝ) ^ (-c) + (1 / 4 : ℝ) * (n : ℝ) ^ (-c) := by
        apply add_le_add
        · linarith [show ((11 * Real.log n) ^ 4 * (Real.exp 52 * (40 * Real.log n) ^ 2 * (n : ℝ) ^ (-(3 / 100 : ℝ)))) * (2 * Real.log n) =
            Real.exp 52 * ((11 * Real.log n) ^ 4) * (40 * Real.log n) ^ 2 * (2 * Real.log n) * (n : ℝ) ^ (-(3 / 100 : ℝ)) by ring]
        · linarith [herr4, show (n : ℝ) * ((11 * Real.log n) ^ 4 * (((2 ^ 12 : ℝ) * ((n : ℝ) ^ (88 / 100 : ℝ)) ^ 5) ^ 4) * (n : ℝ) ^ (-30 : ℝ)) =
            (n : ℝ) * ((11 * Real.log n) ^ 4) * (((2 ^ 12 : ℝ) * ((n : ℝ) ^ (88 / 100 : ℝ)) ^ 5) ^ 4) * (n : ℝ) ^ (-30 : ℝ) by ring]
    _ = (1 / 2 : ℝ) * (n : ℝ) ^ (-c) := by ring

/- ### Main Theorem: `OMA.R_Green93_green_93_variants_bskk_small_R1_H2_R1.H3` -/

theorem bskk_H3 : OMA.R_Green93_green_93_variants_bskk_small_R1_H2_R1.H3 := by
  unfold OMA.R_Green93_green_93_variants_bskk_small_R1_H2_R1.H3
  intro M hM θ hθ_pos hθ_le hΔ_exists
  obtain ⟨n₀, hΔ⟩ := hΔ_exists
  set c : ℝ := 1 / 1000000
  refine ⟨1, c, one_pos, by positivity, ?_⟩
  have hev_all := ((eventually_bskk_params hθ_pos hθ_le n₀).and eventually_bskk_err1).and
    (((eventually_bskk_err2 hθ_pos hθ_le).and eventually_bskk_err3).and eventually_bskk_err4)
  obtain ⟨n₁, hn₁⟩ := Filter.eventually_atTop.mp hev_all
  refine ⟨n₁, fun n hn => ?_⟩
  obtain ⟨⟨⟨hn0, hn100, hlog5, hm_min_200, hm_min_le_max, hm_max_le_half, hdeg_cp, hK_cp,
    hm_min_vs_k, h88_le_θn, hnu_room⟩, herr1⟩, ⟨⟨herr2, herr3⟩, herr4⟩⟩ := hn₁ n hn
  set K_tot := ⌊θ * (n : ℝ) + (n : ℝ) ^ (88 / 100 : ℝ)⌋₊
  set m_min := ⌊(n : ℝ) ^ (1 / 5 : ℝ)⌋₊
  set m_max := ⌊θ * (n : ℝ) / (20 * Real.log n)⌋₊
  set K_deg_cp := ⌊θ * (n : ℝ) / 2⌋₊
  set ν := ⌈10 * Real.log n⌉₊
  have hn1 : 1 ≤ n := by omega
  have hΔ_n : deltaP4 M n K_tot ≤ (n : ℝ) ^ (-30 : ℝ) := hΔ n hn0
  let E_div (a : Fin n → Fin (M + 1)) : Prop :=
    ∃ g : ℤ[X], g.Monic ∧ n < g.natDegree ^ 2 ∧ (g.natDegree : ℝ) ≤ θ * (n : ℝ) ∧
      g ∣ Green93.monicPoly fun j => (a j : ℕ)
  let E_A (a : Fin n → Fin (M + 1)) : Prop := ∃ i : Fin 4, (X : (ZMod (p4 i))[X]) ^ ν ∣ A_mod (p4 i) a
  let E_B (a : Fin n → Fin (M + 1)) : Prop := ¬ GoodAnatomy (M := M) (n := n) m_min m_max a
  let ks := Finset.Icc (Nat.sqrt n + 1) ⌊θ * (n : ℝ)⌋₊
  let ktups (k : ℕ) : Finset (Fin 4 → ℕ) := Fintype.piFinset (fun _ : Fin 4 => Finset.Ioc (k - ν) k)
  let E_C_term (_k : ℕ) (kt : Fin 4 → ℕ) (a : Fin n → Fin (M + 1)) : Prop :=
    GoodAnatomy (M := M) (n := n) m_min m_max a ∧
      ∀ i : Fin 4, ∃ E : (ZMod (p4 i))[X], E.Monic ∧ E.coeff 0 ≠ 0 ∧ E.natDegree = kt i ∧ E ∣ A_mod (p4 i) a
  have hsplit : prob M n E_div ≤
      prob M n E_A + prob M n E_B + ∑ k ∈ ks, ∑ kt ∈ ktups k, prob M n (E_C_term k kt) := by
    have hcov : ∀ a ∈ sampleSpace M n, E_div a →
        E_A a ∨ E_B a ∨ ∃ k ∈ ks, ∃ kt ∈ ktups k, E_C_term k kt a := by
      intro a _ ⟨g, hgm, hlo, hhi, hdvd⟩
      by_cases hA : E_A a
      · exact Or.inl hA
      · by_cases hB : E_B a
        · exact Or.inr (Or.inl hB)
        · right; right
          have hgood : GoodAnatomy (M := M) (n := n) m_min m_max a := not_not.mp hB
          set k := g.natDegree
          have hk_mem : k ∈ ks := by
            rw [Finset.mem_Icc]
            refine ⟨?_, Nat.le_floor hhi⟩
            by_contra hle; push Not at hle
            have hsq : k ^ 2 ≤ (Nat.sqrt n) ^ 2 := Nat.pow_le_pow_left (by omega) 2
            have := Nat.sqrt_le n
            nlinarith
          have hnu_le_k : ν ≤ k := by
            have hn_pos : (0 : ℝ) < n := by exact_mod_cast hn1
            have hk_pos : (0 : ℝ) < k := by
              have : 0 < k := by have := (Finset.mem_Icc.mp hk_mem).1; omega
              exact_mod_cast this
            have hsq_r : (n : ℝ) < (k : ℝ) ^ 2 := by exact_mod_cast hlo
            have hsqrt_lt : (n : ℝ) ^ (1 / 2 : ℝ) < (k : ℝ) := by
              calc (n : ℝ) ^ (1 / 2 : ℝ) < ((k : ℝ) ^ 2) ^ (1 / 2 : ℝ) :=
                    Real.rpow_lt_rpow hn_pos.le hsq_r (by norm_num)
                _ = (k : ℝ) := by rw [← Real.rpow_natCast, ← Real.rpow_mul hk_pos.le]; norm_num
            have hle_r : (ν : ℝ) ≤ (k : ℝ) := by linarith
            exact_mod_cast hle_r
          have hexE : ∀ i : Fin 4, ∃ E : (ZMod (p4 i))[X],
              E.Monic ∧ E.coeff 0 ≠ 0 ∧ k - ν < E.natDegree ∧ E.natDegree ≤ k ∧ E ∣ A_mod (p4 i) a := by
            intro i
            let gp := g.map (Int.castRingHom (ZMod (p4 i)))
            have hgpm : gp.Monic := hgm.map _
            have hgp_deg : gp.natDegree = k := hgm.natDegree_map _
            have hgp_dvd : gp ∣ A_mod (p4 i) a := Polynomial.map_dvd _ hdvd
            obtain ⟨r, E, hEm, hEc0, hgeq⟩ := exists_X_pow_mul_coeff_zero_ne gp hgpm
            have hr_lt : r < ν := by
              by_contra hge; push Not at hge
              apply hA
              refine ⟨i, ?_⟩
              calc (X : (ZMod (p4 i))[X]) ^ ν ∣ X ^ r := pow_dvd_pow X hge
                _ ∣ gp := ⟨E, hgeq⟩
                _ ∣ A_mod (p4 i) a := hgp_dvd
            have hdeg_add : r + E.natDegree = k := by
              rw [← hgp_deg, hgeq, Polynomial.natDegree_mul (pow_ne_zero r Polynomial.monic_X.ne_zero) hEm.ne_zero,
                Polynomial.natDegree_X_pow]
            have hE_dvd : E ∣ A_mod (p4 i) a := dvd_trans ⟨X ^ r, by rw [mul_comm, hgeq]⟩ hgp_dvd
            exact ⟨E, hEm, hEc0, by omega, by omega, hE_dvd⟩
          choose E hEm hEc0 hElo hEhi hEdvd using hexE
          refine ⟨k, hk_mem, fun i => (E i).natDegree, ?_, hgood, fun i => ⟨E i, hEm i, hEc0 i, rfl, hEdvd i⟩⟩
          rw [Fintype.mem_piFinset]
          intro i
          exact Finset.mem_Ioc.mpr ⟨hElo i, hEhi i⟩
    calc prob M n E_div
        ≤ prob M n (fun a => E_A a ∨ (E_B a ∨ ∃ k ∈ ks, ∃ kt ∈ ktups k, E_C_term k kt a)) := prob_mono M n hcov
      _ ≤ prob M n E_A + prob M n (fun a => E_B a ∨ ∃ k ∈ ks, ∃ kt ∈ ktups k, E_C_term k kt a) :=
          prob_union_le M n E_A _
      _ ≤ prob M n E_A + (prob M n E_B + prob M n (fun a => ∃ k ∈ ks, ∃ kt ∈ ktups k, E_C_term k kt a)) :=
          add_le_add le_rfl (prob_union_le M n E_B _)
      _ ≤ prob M n E_A + (prob M n E_B + ∑ k ∈ ks, prob M n (fun a => ∃ kt ∈ ktups k, E_C_term k kt a)) :=
          add_le_add le_rfl (add_le_add le_rfl (prob_bUnion_le M n ks _))
      _ ≤ prob M n E_A + (prob M n E_B + ∑ k ∈ ks, ∑ kt ∈ ktups k, prob M n (E_C_term k kt)) :=
          add_le_add le_rfl (add_le_add le_rfl (Finset.sum_le_sum (fun k _ => prob_bUnion_le M n (ktups k) _)))
      _ = _ := by ring
  have hprobA : prob M n E_A ≤ (1 / 4 : ℝ) * (n : ℝ) ^ (-c) := by
    have h1 : prob M n E_A ≤ ∑ i : Fin 4, prob M n (fun a => (X : (ZMod (p4 i))[X]) ^ ν ∣ A_mod (p4 i) a) := by
      have hsub : ∀ a ∈ sampleSpace M n, E_A a → ∃ i ∈ (Finset.univ : Finset (Fin 4)), (X : (ZMod (p4 i))[X]) ^ ν ∣ A_mod (p4 i) a :=
        fun a _ ⟨i, hi⟩ => ⟨i, Finset.mem_univ i, hi⟩
      exact (prob_mono M n hsub).trans (prob_bUnion_le M n Finset.univ _)
    have hnu1 : 1 ≤ ν := Nat.one_le_iff_ne_zero.mpr (fun h => by
      have h1 : 10 * Real.log n ≤ (ν : ℝ) := Nat.le_ceil _
      rw [h, Nat.cast_zero] at h1; linarith)
    have h2 : ∑ i : Fin 4, prob M n (fun a => (X : (ZMod (p4 i))[X]) ^ ν ∣ A_mod (p4 i) a) ≤
        4 * (2 / 3 : ℝ) ^ (ν - 1) := by
      calc _ ≤ ∑ _i : Fin 4, (2 / 3 : ℝ) ^ (ν - 1) :=
            Finset.sum_le_sum (fun i _ => prob_X_pow_dvd_le (p := p4 i) hM hn1 hnu1)
        _ = 4 * (2 / 3 : ℝ) ^ (ν - 1) := by simp
    linarith
  have hprobB : prob M n E_B ≤ (1 / 4 : ℝ) * (n : ℝ) ^ (-c) := by
    have h1 := prob_bad_anatomy_le (M := M) (n := n) (m_min := m_min) (m_max := m_max)
      (K_deg := K_deg_cp) (K_tot := K_tot) hM hn1 hm_min_200 hm_min_le_max hdeg_cp hK_cp
    have h2 : 4 * ((Nat.log 2 (m_max / m_min) + 2 : ℕ) : ℝ) *
        (Real.exp 28 * (m_min : ℝ) ^ (-(1 / 160400 : ℝ)) + 3 * ((4 * (m_max : ℝ)) ^ 8) * deltaP4 M n K_tot) ≤
        4 * ((Nat.log 2 (m_max / m_min) + 2 : ℕ) : ℝ) *
        (Real.exp 28 * (m_min : ℝ) ^ (-(1 / 160400 : ℝ)) + 3 * ((4 * (m_max : ℝ)) ^ 8) * (n : ℝ) ^ (-30 : ℝ)) := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      apply add_le_add le_rfl
      exact mul_le_mul_of_nonneg_left hΔ_n (by positivity)
    exact (h1.trans h2).trans herr2
  have hprobC : ∑ k ∈ ks, ∑ kt ∈ ktups k, prob M n (E_C_term k kt) ≤ (1 / 2 : ℝ) * (n : ℝ) ^ (-c) :=
    prob_div_termC_le hM hn100 hθ_pos hθ_le hlog5 hm_min_200 hm_max_le_half hm_min_vs_k h88_le_θn
      hnu_room hΔ_n herr3 herr4
  have hprob_total : prob M n E_div ≤ 1 * (n : ℝ) ^ (-c) := by linarith
  have hset_eq : {a : Fin n → Fin (M + 1) |
      (Green93.monicPoly fun j => (a j : ℕ)).coeff 0 ≠ 0 ∧
      ∃ g : ℤ[X], g.Monic ∧ n < g.natDegree ^ 2 ∧ (g.natDegree : ℝ) ≤ θ * (n : ℝ) ∧
        g ∣ Green93.monicPoly fun j => (a j : ℕ)} =
      ↑((sampleSpace M n).filter E_div) := by
    ext a
    simp only [Finset.mem_coe, Finset.mem_filter, sampleSpace, Finset.mem_univ, true_and, Set.mem_ofPred_eq, E_div]
  rw [hset_eq, Set.ncard_coe_finset]
  unfold prob at hprob_total
  have hden_pos : (0 : ℝ) < ((M * (M + 1) ^ (n - 1) : ℕ) : ℝ) := by positivity
  exact (div_le_iff₀ hden_pos).mp hprob_total


end BSKK

theorem OMA.solution : OMA.R_Green93_green_93_variants_bskk_small_R1_H2_R1.H3 :=
  BSKK.bskk_H3
