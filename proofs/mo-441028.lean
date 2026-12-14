import OMAStatements.S_mo_441028
import Mathlib

namespace W441028
open MvPolynomial OMA.S_mo_441028

lemma mono_of_eq {S : Type*} [CommRing S] (f : Polynomial S)
    (h : f.natTrailingDegree = f.natDegree) :
    f = Polynomial.C (f.coeff f.natDegree) * Polynomial.X ^ f.natDegree := by
  ext n
  rw [Polynomial.coeff_C_mul_X_pow]
  split_ifs with hn
  · rw [hn]
  · rcases Nat.lt_or_gt_of_ne hn with h1 | h1
    · exact Polynomial.coeff_eq_zero_of_lt_natTrailingDegree (by omega)
    · exact Polynomial.coeff_eq_zero_of_natDegree_lt h1

lemma factor_mono {S : Type*} [CommRing S] [IsDomain S] (f g : Polynomial S) (u : S)
    (hu : u ≠ 0) (h : f * g = Polynomial.C u * Polynomial.X ^ 2) :
    ∃ i j, i + j = 2 ∧ f = Polynomial.C (f.coeff i) * Polynomial.X ^ i ∧
      g = Polynomial.C (g.coeff j) * Polynomial.X ^ j := by
  have hne : f * g ≠ 0 := by
    rw [h]; intro h0
    have := congrArg (fun r => Polynomial.coeff r 2) h0
    simp at this; exact hu this
  have hf : f ≠ 0 := by rintro rfl; simp at hne
  have hg : g ≠ 0 := by rintro rfl; simp at hne
  have h1 := Polynomial.natDegree_mul hf hg
  have h2 := Polynomial.natTrailingDegree_mul hf hg
  rw [h, Polynomial.natDegree_C_mul_X_pow 2 u hu] at h1
  rw [h, Polynomial.C_mul_X_pow_eq_monomial, Polynomial.natTrailingDegree_monomial hu] at h2
  have h3 := Polynomial.natTrailingDegree_le_natDegree f
  have h4 := Polynomial.natTrailingDegree_le_natDegree g
  refine ⟨f.natDegree, g.natDegree, by omega, mono_of_eq f (by omega), mono_of_eq g (by omega)⟩

noncomputable def Psi {m : ℕ} (p : Poly m) :
    Poly m →ₐ[ℂ] Polynomial (Poly m ⧸ Ideal.span {p}) :=
  MvPolynomial.aeval (R := ℂ) (S₁ := Polynomial (Poly m ⧸ Ideal.span {p}))
    (fun v => Polynomial.C (Ideal.Quotient.mk (Ideal.span {p}) (X v)) * Polynomial.X)

lemma Psi_monomial {m : ℕ} (p : Poly m) (d : (Fin m ⊕ Fin m) →₀ ℕ) (c : ℂ) :
    Psi p (monomial d c) =
      Polynomial.C (Ideal.Quotient.mk (Ideal.span {p}) (monomial d c)) * Polynomial.X ^ d.degree := by
  rw [Psi, aeval_monomial, monomial_eq, map_mul, Finsupp.prod, Finsupp.prod, map_prod]
  have hc : (algebraMap ℂ (Poly m ⧸ Ideal.span {p})) c = Ideal.Quotient.mk (Ideal.span {p}) (C c) := rfl
  have hd : d.degree = ∑ i ∈ d.support, d i := rfl
  rw [Polynomial.algebraMap_apply, hc]
  have hp : ∀ a ∈ d.support, (Polynomial.C (Ideal.Quotient.mk (Ideal.span {p}) (X a)) * Polynomial.X) ^ d a =
      Polynomial.C (Ideal.Quotient.mk (Ideal.span {p}) (X a)) ^ d a * Polynomial.X ^ d a :=
    fun a _ => mul_pow (M := Polynomial (Poly m ⧸ Ideal.span {p})) _ _ _
  erw [Finset.prod_congr rfl hp]
  simp_rw [Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, map_pow]
  rw [hd, Polynomial.C_mul, map_prod]
  simp only [map_pow]
  ring

lemma Psi_coeff {m : ℕ} (p : Poly m) (f : Poly m) (i : ℕ) :
    (Psi p f).coeff i = Ideal.Quotient.mk (Ideal.span {p}) (homogeneousComponent i f) := by
  induction f using MvPolynomial.induction_on' with
  | monomial d c =>
    rw [Psi_monomial, Polynomial.coeff_C_mul_X_pow,
      homogeneousComponent_of_mem (isHomogeneous_monomial c rfl)]
    split_ifs <;> simp
  | add f g hf hg => simp [map_add, hf, hg]

lemma Psi_eval {m : ℕ} (p : Poly m) (f : Poly m) :
    (Psi p f).eval 1 = Ideal.Quotient.mk (Ideal.span {p}) f := by
  have : ((Polynomial.aeval (1 : Poly m ⧸ Ideal.span {p})).restrictScalars ℂ).comp (Psi p) =
      Ideal.Quotient.mkₐ ℂ (Ideal.span {p}) := by
    apply MvPolynomial.algHom_ext
    intro v
    simp [Psi]
  have h2 := congrArg (fun F => F f) this
  simpa [Polynomial.coe_aeval_eq_eval] using h2


lemma q_hom (m : ℕ) : (q m).IsHomogeneous 2 := by
  unfold q
  exact IsHomogeneous.sum _ _ _ (fun i _ => (isHomogeneous_X ℂ _).mul (isHomogeneous_X ℂ _))

lemma q_irr (m : ℕ) (hm : 2 ≤ m) : Irreducible (q m) := by
  have hq : q m = sumSMulXSMulY (Finsupp.equivFunOnFinite.symm (fun _ => (1 : ℂ))) := by
    simp [q, sumSMulXSMulY, Finsupp.linearCombination_apply, Finsupp.sum_fintype]
  rw [hq]
  apply irreducible_sumSMulXSMulY
  · refine ⟨⟨0, by omega⟩, by simp, ⟨1, by omega⟩, by simp, by simp⟩
  · intro r hr
    have := hr ⟨0, by omega⟩
    simp at this
    exact isUnit_iff_ne_zero.2 this

lemma mk_eq_iff {m : ℕ} {p x y : Poly m} :
    Ideal.Quotient.mk (Ideal.span {p}) x = Ideal.Quotient.mk (Ideal.span {p}) y ↔
      ∃ t, x - y = p * t := by
  rw [Ideal.Quotient.eq, Ideal.mem_span_singleton']
  constructor
  · rintro ⟨t, ht⟩; exact ⟨t, by rw [← ht, mul_comm]⟩
  · rintro ⟨t, ht⟩; exact ⟨t, by rw [ht, mul_comm]⟩

lemma core {m : ℕ} {p : Poly m} {D : ℕ} (hp : p.IsHomogeneous D) (hirr : Irreducible p)
    {a b : Poly m}
    (h : Ideal.Quotient.mk (Ideal.span {p}) (q m) =
      Ideal.Quotient.mk (Ideal.span {p}) a * Ideal.Quotient.mk (Ideal.span {p}) b)
    (hq : Ideal.Quotient.mk (Ideal.span {p}) (q m) ≠ 0)
    (ha : ¬ scalarMod p a) (hb : ¬ scalarMod p b) :
    ∃ a1 b1 t : Poly m, a1.IsHomogeneous 1 ∧ b1.IsHomogeneous 1 ∧ q m - a1 * b1 = p * t := by
  have : (Ideal.span {p}).IsPrime :=
    (Ideal.span_singleton_prime hirr.ne_zero).2 (UniqueFactorizationMonoid.irreducible_iff_prime.1 hirr)
  have hPq : Psi p (q m) = Polynomial.C (Ideal.Quotient.mk (Ideal.span {p}) (q m)) * Polynomial.X ^ 2 := by
    ext i
    rw [Psi_coeff, Polynomial.coeff_C_mul_X_pow, homogeneousComponent_of_mem (q_hom m)]
    split_ifs <;> simp
  have hPp : Psi p p = 0 := by
    ext i
    rw [Psi_coeff, homogeneousComponent_of_mem hp]
    split_ifs <;> simp
  obtain ⟨t, ht⟩ := mk_eq_iff.1 (h.trans (map_mul _ a b).symm)
  have hab : Psi p a * Psi p b = Polynomial.C (Ideal.Quotient.mk (Ideal.span {p}) (q m)) * Polynomial.X ^ 2 := by
    rw [← hPq, ← map_mul, show q m = a * b + p * t by rw [← ht]; ring]
    simp only [map_add, map_mul, hPp]
    ring
  obtain ⟨i, j, hij, hi, hj⟩ := factor_mono _ _ _ hq hab
  have ea : Ideal.Quotient.mk (Ideal.span {p}) a =
      Ideal.Quotient.mk (Ideal.span {p}) (homogeneousComponent i a) := by
    rw [← Psi_eval, hi, Psi_coeff]; simp
  have eb : Ideal.Quotient.mk (Ideal.span {p}) b =
      Ideal.Quotient.mk (Ideal.span {p}) (homogeneousComponent j b) := by
    rw [← Psi_eval, hj, Psi_coeff]; simp
  have hi1 : i = 1 := by
    rcases (show i = 0 ∨ i = 1 ∨ i = 2 by omega) with h0 | h0 | h0
    · exact absurd ⟨coeff 0 a, by rw [ea, h0, homogeneousComponent_zero]⟩ ha
    · exact h0
    · have : j = 0 := by omega
      exact absurd ⟨coeff 0 b, by rw [eb, this, homogeneousComponent_zero]⟩ hb
  have hj1 : j = 1 := by omega
  subst hi1 hj1
  obtain ⟨t', ht'⟩ := mk_eq_iff.1 (show Ideal.Quotient.mk (Ideal.span {p}) (q m) =
      Ideal.Quotient.mk (Ideal.span {p}) (homogeneousComponent 1 a * homogeneousComponent 1 b) by
    rw [h, ea, eb, map_mul])
  exact ⟨_, _, t', homogeneousComponent_isHomogeneous 1 a, homogeneousComponent_isHomogeneous 1 b, ht'⟩

lemma scalarMod_of_scalarAt {m : ℕ} {p a : Poly m} {D : ℕ} (h : scalarAt D p a) : scalarMod p a := by
  obtain ⟨c, t, -, ht⟩ := h
  exact ⟨c, mk_eq_iff.2 ⟨t, ht⟩⟩

lemma scalarAt_of_scalarMod {m : ℕ} {p a : Poly m} {D : ℕ} (hD : a.totalDegree ≤ D)
    (h : scalarMod p a) : scalarAt D p a := by
  obtain ⟨c, hc⟩ := h
  obtain ⟨t, ht⟩ := mk_eq_iff.1 hc
  by_cases hp : p = 0
  · refine ⟨c, 0, by simp, ?_⟩
    rw [ht, hp]; ring
  by_cases ht0 : t = 0
  · exact ⟨c, t, by simp [ht0], ht⟩
  refine ⟨c, t, ?_, ht⟩
  have h1 := totalDegree_mul_of_isDomain hp ht0
  have h2 := totalDegree_sub_C_le a c
  rw [ht] at h2
  omega

lemma part1 {m : ℕ} (p : Poly m) : passes p ↔ ∀ D, ¬ failsAt D p := by
  constructor
  · rintro hp D ⟨a, b, t, ha, hb, -, he, hna, hnb⟩
    have hq : Ideal.Quotient.mk (Ideal.span {p}) (q m) =
        Ideal.Quotient.mk (Ideal.span {p}) a * Ideal.Quotient.mk (Ideal.span {p}) b := by
      rw [← map_mul]; exact mk_eq_iff.2 ⟨t, he⟩
    rcases hp a b hq with h | h
    · exact hna (scalarAt_of_scalarMod ha h)
    · exact hnb (scalarAt_of_scalarMod hb h)
  · intro h
    by_contra hp
    simp only [passes, not_forall, not_or] at hp
    obtain ⟨a, b, hq, hna, hnb⟩ := hp
    obtain ⟨t, ht⟩ := mk_eq_iff.1 (hq.trans (map_mul _ a b).symm)
    exact h (max a.totalDegree (max b.totalDegree t.totalDegree))
      ⟨a, b, t, by omega, by omega, by omega, ht,
        fun h' => hna (scalarMod_of_scalarAt h'), fun h' => hnb (scalarMod_of_scalarAt h')⟩

lemma deg_le2 {m : ℕ} (a1 b1 : Poly m) (ha : a1.IsHomogeneous 1) (hb : b1.IsHomogeneous 1) :
    (q m - a1 * b1).totalDegree ≤ 2 :=
  ((q_hom m).sub (ha.mul hb)).totalDegree_le

lemma notScalar {m : ℕ} {p a : Poly m} (hp : p.IsHomogeneous 2) (hp0 : p ≠ 0)
    (ha : a.totalDegree = 1) : ¬ scalarMod p a := by
  rintro ⟨c, hc⟩
  obtain ⟨t, ht⟩ := mk_eq_iff.1 hc
  by_cases ht0 : t = 0
  · rw [ht0, mul_zero, sub_eq_zero] at ht
    rw [ht, totalDegree_C] at ha; exact absurd ha (by norm_num)
  have h1 := totalDegree_mul_of_isDomain hp0 ht0
  have h2 := totalDegree_sub_C_le a c
  rw [ht] at h2
  rw [hp.totalDegree hp0] at h1
  omega

lemma unit_deg {m : ℕ} {u : Poly m} (hu : IsUnit u) : u.totalDegree = 0 := by
  obtain ⟨v, hv⟩ := isUnit_iff_exists.1 hu
  have hu0 : u ≠ 0 := hu.ne_zero
  have hv0 : v ≠ 0 := by rintro rfl; simp at hv
  have := totalDegree_mul_of_isDomain hu0 hv0
  rw [hv.1, totalDegree_one] at this
  omega

end W441028

open MvPolynomial OMA.S_mo_441028 W441028 in
theorem OMA.solution : type_of% @OMA.S_mo_441028.main := by
  intro m p
  refine ⟨part1 p, ?_, ?_⟩
  · intro hm D hD hp hirr a b hab
    by_contra hn
    rw [not_or] at hn
    have hp0 : p ≠ 0 := hirr.ne_zero
    have hpd := hp.totalDegree hp0
    have hq0 : Ideal.Quotient.mk (Ideal.span {p}) (q m) ≠ 0 := by
      intro h0
      obtain ⟨t, ht⟩ := mk_eq_iff.1 (h0.trans (map_zero _).symm)
      rw [sub_zero] at ht
      have hqne : q m ≠ 0 := (q_irr m hm).ne_zero
      have ht0 : t ≠ 0 := by rintro rfl; rw [mul_zero] at ht; exact hqne ht
      have h1 := totalDegree_mul_of_isDomain hp0 ht0
      have h2 := (q_hom m).totalDegree_le
      rw [ht] at h2
      omega
    obtain ⟨a1, b1, t, ha1, hb1, ht⟩ := core hp hirr hab hq0 hn.1 hn.2
    have ht0 : t = 0 := by
      by_contra ht0
      have h1 := totalDegree_mul_of_isDomain hp0 ht0
      have h2 := deg_le2 a1 b1 ha1 hb1
      rw [ht] at h2
      omega
    rw [ht0, mul_zero, sub_eq_zero] at ht
    rcases (q_irr m hm).isUnit_or_isUnit ht with hu | hu
    · have h1 := unit_deg hu
      rw [ha1.totalDegree hu.ne_zero] at h1; omega
    · have h1 := unit_deg hu
      rw [hb1.totalDegree hu.ne_zero] at h1; omega
  · intro hp hirr hq0
    have hp0 : p ≠ 0 := hirr.ne_zero
    have hpd := hp.totalDegree hp0
    constructor
    · intro hn
      simp only [passes, not_forall, not_or] at hn
      obtain ⟨a, b, hab, hna, hnb⟩ := hn
      obtain ⟨a1, b1, t, ha1, hb1, ht⟩ := core hp hirr hab hq0 hna hnb
      have htd : t.totalDegree = 0 := by
        by_cases ht0 : t = 0
        · rw [ht0]; simp
        have h1 := totalDegree_mul_of_isDomain hp0 ht0
        have h2 := deg_le2 a1 b1 ha1 hb1
        rw [ht] at h2
        omega
      obtain ⟨c, rfl⟩ : ∃ c, t = C c := ⟨_, totalDegree_eq_zero_iff_eq_C.1 htd⟩
      have hne : a1 * b1 = 0 → False := by
        intro h0
        apply hq0
        rw [h0, sub_zero] at ht
        rw [Ideal.Quotient.eq_zero_iff_mem, ht]
        exact Ideal.mul_mem_right _ _ (Ideal.mem_span_singleton_self p)
      have ha0 : a1 ≠ 0 := fun h0 => hne (by rw [h0, zero_mul])
      have hb0 : b1 ≠ 0 := fun h0 => hne (by rw [h0, mul_zero])
      exact ⟨a1, b1, c, ha1.totalDegree ha0, hb1.totalDegree hb0, by linear_combination ht⟩
    · rintro ⟨a, b, c, ha, hb, he⟩ hpass
      have hq : Ideal.Quotient.mk (Ideal.span {p}) (q m) =
          Ideal.Quotient.mk (Ideal.span {p}) a * Ideal.Quotient.mk (Ideal.span {p}) b := by
        rw [← map_mul]; exact mk_eq_iff.2 ⟨C c, by linear_combination he⟩
      rcases hpass a b hq with h | h
      · exact notScalar hp hp0 ha h
      · exact notScalar hp hp0 hb h
