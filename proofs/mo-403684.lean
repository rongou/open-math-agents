import OMAStatements.S_mo_403684
import Mathlib
-- Credit: @pankajarm

namespace OMA.S_mo_403684

open MvPolynomial

section Nagata
variable {R : Type*} [CommRing R] [IsDomain R]

lemma cancel_pow {x p : R} (hx : Prime x) (hp : ¬ x ∣ p) :
    ∀ (n : ℕ) (a c : R), x ^ n * a = p * c → p ∣ a
  | 0, a, c, h => ⟨c, by simpa using h⟩
  | n + 1, a, c, h => by
    have hd : x ∣ p * c := ⟨x ^ n * a, by rw [← h]; ring⟩
    obtain ⟨c', rfl⟩ := (hx.dvd_or_dvd hd).resolve_left hp
    have h2 : x ^ n * a = p * c' := mul_left_cancel₀ hx.ne_zero (by rw [pow_succ] at h; linear_combination h)
    exact cancel_pow hx hp n a c' h2

lemma split_pow {x p : R} (hx : Prime x) :
    ∀ (N : ℕ) (a b : R), x ^ N * p = a * b →
      ∃ (u v : ℕ) (a' b' : R), a = x ^ u * a' ∧ b = x ^ v * b' ∧ p = a' * b'
  | 0, a, b, h => ⟨0, 0, a, b, by simp, by simp, by simpa using h⟩
  | N + 1, a, b, h => by
    have hd : x ∣ a * b := ⟨x ^ N * p, by rw [← h]; ring⟩
    rcases hx.dvd_or_dvd hd with ⟨a1, rfl⟩ | ⟨b1, rfl⟩
    · have h2 : x ^ N * p = a1 * b := mul_left_cancel₀ hx.ne_zero (by rw [pow_succ] at h; linear_combination h)
      obtain ⟨u, v, a', b', h1, h2, h3⟩ := split_pow hx N a1 b h2
      exact ⟨u + 1, v, a', b', by rw [h1]; ring, h2, h3⟩
    · have h2 : x ^ N * p = a * b1 := mul_left_cancel₀ hx.ne_zero (by rw [pow_succ] at h; linear_combination h)
      obtain ⟨u, v, a', b', h1, h2, h3⟩ := split_pow hx N a b1 h2
      exact ⟨u, v + 1, a', b', h1, by rw [h2]; ring, h3⟩

lemma loc_inj (x : R) (hx : x ≠ 0) :
    Function.Injective (algebraMap R (Localization.Away x)) :=
  IsLocalization.injective (Localization.Away x)
    (powers_le_nonZeroDivisors_of_noZeroDivisors hx)

lemma loc_surj (x : R) (z : Localization.Away x) :
    ∃ (a : R) (n : ℕ), z * algebraMap R _ (x ^ n) = algebraMap R _ a := by
  obtain ⟨⟨a, s⟩, h⟩ := IsLocalization.surj (Submonoid.powers x) z
  obtain ⟨n, hn⟩ := s.2
  refine ⟨a, n, ?_⟩
  have hn' : x ^ n = (s : R) := hn
  rw [hn']; exact h

lemma loc_unit (x : R) (n : ℕ) : IsUnit (algebraMap R (Localization.Away x) (x ^ n)) :=
  IsLocalization.map_units (Localization.Away x) (⟨x ^ n, n, rfl⟩ : Submonoid.powers x)

lemma nagata_prime (x : R) (hx : Prime x) [UniqueFactorizationMonoid (Localization.Away x)]
    (p : R) (hp : Irreducible p) : Prime p := by
  by_cases hxp : x ∣ p
  · obtain ⟨c, rfl⟩ := hxp
    rcases hp.isUnit_or_isUnit rfl with h | h
    · exact absurd h hx.not_isUnit
    · exact (associated_mul_unit_right x c h).prime hx
  set ι := algebraMap R (Localization.Away x)
  have hinj := loc_inj x hx.ne_zero
  have hirr : Irreducible (ι p) := by
    constructor
    · intro hu
      obtain ⟨z, hz⟩ := hu.exists_right_inv
      obtain ⟨a, n, ha⟩ := loc_surj x z
      have : ι (p * a) = ι (x ^ n) := by
        rw [map_mul, ← ha, ← mul_assoc, hz, one_mul]
      have h2 : x ^ n * 1 = p * a := by rw [mul_one]; exact (hinj this).symm
      exact hp.not_isUnit (isUnit_of_dvd_one (cancel_pow hx hxp n 1 a h2))
    · intro z1 z2 hz
      obtain ⟨a, i, ha⟩ := loc_surj x z1
      obtain ⟨b, j, hb⟩ := loc_surj x z2
      have : ι (x ^ (i + j) * p) = ι (a * b) := by
        rw [map_mul, map_mul, ← ha, ← hb, hz, pow_add, map_mul]; ring
      obtain ⟨u, v, a', b', h1, h2, h3⟩ := split_pow hx (i + j) a b (hinj this)
      rcases hp.isUnit_or_isUnit h3 with h | h
      · left
        have hu : IsUnit (z1 * ι (x ^ i)) := by
          rw [ha, h1, map_mul]; exact (loc_unit x u).mul (h.map ι)
        exact isUnit_of_mul_isUnit_left hu
      · right
        have hu : IsUnit (z2 * ι (x ^ j)) := by
          rw [hb, h2, map_mul]; exact (loc_unit x v).mul (h.map ι)
        exact isUnit_of_mul_isUnit_left hu
  have hpr : Prime (ι p) := UniqueFactorizationMonoid.irreducible_iff_prime.mp hirr
  refine ⟨hp.ne_zero, hp.not_isUnit, fun a b hab => ?_⟩
  have key : ∀ c : R, ι p ∣ ι c → p ∣ c := by
    intro c ⟨z, hz⟩
    obtain ⟨d, n, hd⟩ := loc_surj x z
    have : ι (x ^ n * c) = ι (p * d) := by
      rw [map_mul, map_mul, hz, ← hd]; ring
    exact cancel_pow hx hxp n c d (hinj this)
  have : ι p ∣ ι a * ι b := by rw [← map_mul]; exact map_dvd ι hab
  rcases hpr.dvd_or_dvd this with h | h
  · exact Or.inl (key a h)
  · exact Or.inr (key b h)

theorem nagata [IsNoetherianRing R] (x : R) (hx : Prime x)
    [UniqueFactorizationMonoid (Localization.Away x)] : UniqueFactorizationMonoid R where
  irreducible_iff_prime := ⟨fun hp => nagata_prime x hx _ hp, Prime.irreducible⟩

end Nagata

section QF
variable {k : Type} [Field k]

noncomputable def qf (n : ℕ) (a : Fin n → k) : MvPolynomial (Fin n) k :=
  ∑ j : Fin n, C (a j) * X j ^ 2

lemma fsC (n : ℕ) (t : k) : finSuccEquiv k n (C t) = Polynomial.C (C t) := by
  have := (finSuccEquiv k n).commutes t
  simpa [MvPolynomial.algebraMap_eq, Polynomial.algebraMap_apply] using this

omit [Field k] in
lemma coeff_quad (D : Type) [CommRing D] (p q r : D) :
    (Polynomial.C p * Polynomial.X ^ 2 + Polynomial.C q * Polynomial.X + Polynomial.C r).coeff 2 = p ∧
    (Polynomial.C p * Polynomial.X ^ 2 + Polynomial.C q * Polynomial.X + Polynomial.C r).coeff 1 = q ∧
    (Polynomial.C p * Polynomial.X ^ 2 + Polynomial.C q * Polynomial.X + Polynomial.C r).coeff 0 = r := by
  simp only [Polynomial.coeff_add, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow,
    Polynomial.coeff_X, Polynomial.coeff_C]
  norm_num

omit [Field k] in
lemma quad2 (D : Type) [CommRing D] (p r : D) :
    Polynomial.C p * Polynomial.X ^ 2 + Polynomial.C r =
      Polynomial.C p * Polynomial.X ^ 2 + Polynomial.C 0 * Polynomial.X + Polynomial.C r := by
  simp

lemma finSucc_qf (n : ℕ) (a : Fin (n + 1) → k) :
    finSuccEquiv k n (qf (n + 1) a) =
      Polynomial.C (C (a 0)) * Polynomial.X ^ 2 + Polynomial.C (qf n (fun j => a j.succ)) := by
  unfold qf
  rw [Fin.sum_univ_succ, map_add, map_sum, map_sum]
  simp [finSuccEquiv_X_zero, finSuccEquiv_X_succ, Polynomial.C_mul, Polynomial.C_pow, fsC]

lemma C_mul_qf (n : ℕ) (t : k) (a : Fin n → k) : C t * qf n a = qf n (fun j => t * a j) := by
  unfold qf
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [C_mul]; ring

lemma qf_ne_zero (n : ℕ) (a : Fin (n + 1) → k) (ha : ∀ j, a j ≠ 0) : qf (n + 1) a ≠ 0 := by
  intro h
  have h2 := congrArg (fun p => Polynomial.coeff (finSuccEquiv k n p) 2) h
  simp only [finSucc_qf, map_zero, Polynomial.coeff_zero] at h2
  rw [quad2, (coeff_quad _ _ _ _).1] at h2
  exact ha 0 (by simpa using h2)

lemma quad_eq (D : Type) [CommRing D] (α β : D) :
    (Polynomial.C α * Polynomial.X + Polynomial.C β) ^ 2 =
      Polynomial.C (α ^ 2) * Polynomial.X ^ 2 + Polynomial.C (2 * α * β) * Polynomial.X +
        Polynomial.C (β ^ 2) := by
  simp only [Polynomial.C_mul, Polynomial.C_pow, Polynomial.C_ofNat]; ring

lemma not_sq (h2 : (2 : k) ≠ 0) (n : ℕ) (b : Fin (n + 2) → k) (hb : ∀ j, b j ≠ 0)
    (r : MvPolynomial (Fin (n + 2)) k) : r ^ 2 ≠ qf (n + 2) b := by
  intro hr
  set D := MvPolynomial (Fin (n + 1)) k
  have hc0 : (C (b 0) : D) ≠ 0 := by simpa using hb 0
  have hq' : qf (n + 1) (fun j => b j.succ) ≠ 0 := qf_ne_zero n _ (fun j => hb _)
  have he := congrArg (finSuccEquiv k (n + 1)) hr
  rw [finSucc_qf, map_pow] at he
  set f := finSuccEquiv k (n + 1) r
  rw [quad2] at he
  have hf0 : f ≠ 0 := by
    intro h0; rw [h0] at he
    have := congrArg (fun p => Polynomial.coeff p 2) he
    simp only [(coeff_quad _ _ _ _).1] at this
    simp at this
    exact hc0 this.symm
  have hdeg : f.natDegree ≤ 1 := by
    have h1 : (f ^ 2).natDegree = 2 := by
      rw [he]
      exact Polynomial.natDegree_quadratic hc0
    rw [pow_two, Polynomial.natDegree_mul hf0 hf0] at h1
    omega
  obtain ⟨α, β, hab⟩ := Polynomial.exists_eq_X_add_C_of_natDegree_le_one hdeg
  rw [hab, quad_eq] at he
  have e2 := congrArg (fun p => Polynomial.coeff p 2) he
  have e1 := congrArg (fun p => Polynomial.coeff p 1) he
  have e0 := congrArg (fun p => Polynomial.coeff p 0) he
  simp only [(coeff_quad _ _ _ _).1, (coeff_quad _ _ _ _).2.1, (coeff_quad _ _ _ _).2.2] at e2 e1 e0
  have h2D : (2 : D) ≠ 0 := by
    intro h; apply h2
    rw [show (2 : D) = C 2 from (map_ofNat C 2).symm, C_eq_zero] at h
    exact h
  have hα : α ≠ 0 := by
    rintro rfl; rw [zero_pow two_ne_zero] at e2; exact hc0 e2.symm
  have hβ : β = 0 := by
    rcases mul_eq_zero.mp e1 with h | h
    · rcases mul_eq_zero.mp h with h' | h'
      · exact absurd h' h2D
      · exact absurd h' hα
    · exact h
  rw [hβ, zero_pow two_ne_zero] at e0
  exact hq' e0.symm

lemma qf_irred (h2 : (2 : k) ≠ 0) (n : ℕ) (a : Fin (n + 3) → k) (ha : ∀ j, a j ≠ 0) :
    Irreducible (qf (n + 3) a) := by
  set D := MvPolynomial (Fin (n + 2)) k
  set e := (finSuccEquiv k (n + 2)).toRingEquiv.toMulEquiv
  rw [← MulEquiv.irreducible_iff e]
  change Irreducible (finSuccEquiv k (n + 2) (qf (n + 3) a))
  rw [finSucc_qf]
  set c := qf (n + 2) (fun j => a j.succ)
  have hu : IsUnit (C (a 0) : D) := (Ne.isUnit (ha 0)).map C
  have hc0 : (C (a 0) : D) ≠ 0 := hu.ne_zero
  rw [quad2]
  have hdeg2 : (Polynomial.C (C (a 0) : D) * Polynomial.X ^ 2 + Polynomial.C 0 * Polynomial.X +
      Polynomial.C c).natDegree = 2 := Polynomial.natDegree_quadratic hc0
  -- degree-zero factor is a unit
  have deg0 : ∀ f g : Polynomial D,
      Polynomial.C (C (a 0) : D) * Polynomial.X ^ 2 + Polynomial.C 0 * Polynomial.X +
        Polynomial.C c = f * g →
      f.natDegree = 0 → IsUnit f := by
    intro f g hfg hf
    rw [Polynomial.natDegree_eq_zero] at hf
    obtain ⟨f0, rfl⟩ := hf
    have e2 := congrArg (fun p => Polynomial.coeff p 2) hfg
    simp only [(coeff_quad _ _ _ _).1, Polynomial.coeff_C_mul] at e2
    have : IsUnit f0 := isUnit_of_dvd_unit ⟨_, e2⟩ hu
    exact this.map Polynomial.C
  constructor
  · intro hU
    have := Polynomial.natDegree_eq_zero_of_isUnit hU
    omega
  · intro f g hfg
    have hf0 : f ≠ 0 := by rintro rfl; rw [zero_mul] at hfg; rw [hfg] at hdeg2; simp at hdeg2
    have hg0 : g ≠ 0 := by rintro rfl; rw [mul_zero] at hfg; rw [hfg] at hdeg2; simp at hdeg2
    have hsum : f.natDegree + g.natDegree = 2 := by
      rw [← Polynomial.natDegree_mul hf0 hg0, ← hfg, hdeg2]
    by_cases hf : f.natDegree = 0
    · exact Or.inl (deg0 f g hfg hf)
    by_cases hg : g.natDegree = 0
    · exact Or.inr (deg0 g f (by rw [hfg, mul_comm]) hg)
    exfalso
    obtain ⟨α, β, rfl⟩ := Polynomial.exists_eq_X_add_C_of_natDegree_le_one (show f.natDegree ≤ 1 by omega)
    obtain ⟨γ, δ, rfl⟩ := Polynomial.exists_eq_X_add_C_of_natDegree_le_one (show g.natDegree ≤ 1 by omega)
    have e2 := congrArg (fun p => Polynomial.coeff p 2) hfg
    have e1 := congrArg (fun p => Polynomial.coeff p 1) hfg
    have e0 := congrArg (fun p => Polynomial.coeff p 0) hfg
    have expand : (Polynomial.C α * Polynomial.X + Polynomial.C β) *
        (Polynomial.C γ * Polynomial.X + Polynomial.C δ) =
        Polynomial.C (α * γ) * Polynomial.X ^ 2 + Polynomial.C (α * δ + β * γ) * Polynomial.X +
          Polynomial.C (β * δ) := by
      simp only [Polynomial.C_mul, Polynomial.C_add]; ring
    rw [expand] at e2 e1 e0
    simp only [(coeff_quad _ _ _ _).1, (coeff_quad _ _ _ _).2.1, (coeff_quad _ _ _ _).2.2] at e2 e1 e0
    -- e2 : C (a 0) = α * γ, e1 : 0 = α * δ + β * γ, e0 : c = β * δ
    have hαu : IsUnit α := isUnit_of_dvd_unit ⟨γ, e2⟩ hu
    obtain ⟨u, hu'⟩ := hαu
    -- α^2 * c = - C(a 0) * β^2
    have key : (u⁻¹ : Dˣ) * (u⁻¹ : Dˣ) * (-(C (a 0) : D) * β ^ 2) = c := by
      have h3 : (α * α) * c = -(C (a 0) : D) * β ^ 2 := by
        rw [e0, e2]; linear_combination (-(α * β)) * e1
      rw [← h3, ← hu']
      have : ((u⁻¹ : Dˣ) : D) * (u : D) = 1 := u.inv_mul
      linear_combination (c * ((u⁻¹ : Dˣ) : D) * (u : D) + c) * this
    set r := ((u⁻¹ : Dˣ) : D) * β
    have hr : r ^ 2 = qf (n + 2) (fun j => -(a 0)⁻¹ * a j.succ) := by
      rw [← C_mul_qf]
      change r ^ 2 = C (-(a 0)⁻¹) * c
      rw [← key]
      have : (C (-(a 0)⁻¹) : D) * (-(C (a 0) : D)) = 1 := by
        rw [← C_neg, ← C_mul]; rw [show -(a 0)⁻¹ * -a 0 = 1 by field_simp [ha 0]]; rfl
      linear_combination (r ^ 2) * this.symm
    exact not_sq h2 n _ (fun j => by simp [ha 0, ha j.succ]) r hr

end QF


section Assemble
variable {k : Type} [Field k] (m : ℕ) (a : Fin m → k)

noncomputable def qq : MvPolynomial (Fin (m + 2)) k := ∑ j : Fin m, C (a j) * X j.succ.succ ^ 2
noncomputable def QQ : MvPolynomial (Fin (m + 2)) k := X 0 * X 1 + qq m a
noncomputable def qB : MvPolynomial (Fin (m + 1)) k := ∑ j : Fin m, C (a j) * X j.succ ^ 2

lemma e_qq : finSuccEquiv k (m + 1) (qq m a) = Polynomial.C (qB m a) := by
  unfold qq qB
  simp [map_sum, finSuccEquiv_X_succ, fsC, Polynomial.C_mul, Polynomial.C_pow]

lemma e_QQ : finSuccEquiv k (m + 1) (QQ m a) =
    Polynomial.X * Polynomial.C (X 0) + Polynomial.C (qB m a) := by
  unfold QQ
  rw [map_add, map_mul, e_qq, finSuccEquiv_X_zero, ← Fin.succ_zero_eq_one, finSuccEquiv_X_succ]

lemma e_qB : finSuccEquiv k m (qB m a) = Polynomial.C (qf m a) := by
  unfold qB qf
  simp [map_sum, finSuccEquiv_X_succ, fsC, Polynomial.C_mul, Polynomial.C_pow]

lemma qB_prime (h2 : (2 : k) ≠ 0) (hm : 3 ≤ m) (ha : ∀ j, a j ≠ 0) : Prime (qB m a) := by
  obtain ⟨n, rfl⟩ : ∃ n, m = n + 3 := ⟨m - 3, by omega⟩
  rw [← MulEquiv.prime_iff (finSuccEquiv k (n + 3)), e_qB, Polynomial.prime_C_iff]
  exact UniqueFactorizationMonoid.irreducible_iff_prime.mp (qf_irred h2 n a ha)

noncomputable def phi : MvPolynomial (Fin (m + 2)) k →+* MvPolynomial (Fin (m + 1)) k :=
  (Polynomial.evalRingHom 0).comp (finSuccEquiv k (m + 1)).toAlgHom.toRingHom

lemma phi_apply (p : MvPolynomial (Fin (m + 2)) k) :
    phi m p = Polynomial.eval 0 (finSuccEquiv k (m + 1) p) := rfl

lemma phi_QQ : phi m (QQ m a) = qB m a := by
  rw [phi_apply, e_QQ]; simp

lemma phi_X0 : phi (k := k) m (X 0) = 0 := by
  rw [phi_apply, finSuccEquiv_X_zero]; simp

noncomputable def Lf (b : MvPolynomial (Fin (m + 1)) k) : MvPolynomial (Fin (m + 2)) k :=
  (finSuccEquiv k (m + 1)).symm (Polynomial.C b)

lemma phi_L (b : MvPolynomial (Fin (m + 1)) k) : phi m (Lf m b) = b := by
  rw [phi_apply, Lf, AlgEquiv.apply_symm_apply]; simp

lemma phi_ker (p : MvPolynomial (Fin (m + 2)) k) (h : phi m p = 0) :
    (X 0 : MvPolynomial (Fin (m + 2)) k) ∣ p := by
  rw [phi_apply, ← Polynomial.coeff_zero_eq_eval_zero] at h
  obtain ⟨r, hr⟩ := Polynomial.X_dvd_iff.mpr h
  refine ⟨(finSuccEquiv k (m + 1)).symm r, ?_⟩
  apply (finSuccEquiv k (m + 1)).injective
  rw [map_mul, AlgEquiv.apply_symm_apply, finSuccEquiv_X_zero, hr]

abbrev Rq := MvPolynomial (Fin (m + 2)) k ⧸ Ideal.span {QQ m a}

noncomputable abbrev mkq : MvPolynomial (Fin (m + 2)) k →+* Rq m a := Ideal.Quotient.mk _

lemma mkq_eq_zero (p : MvPolynomial (Fin (m + 2)) k) (h : mkq m a p = 0) :
    ∃ g, p = QQ m a * g := by
  rw [Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton] at h
  exact h

lemma mkq_QQ : mkq m a (QQ m a) = 0 := Ideal.Quotient.mk_singleton_self _

lemma x0_prime (hq : Prime (qB m a)) : Prime (mkq m a (X 0)) := by
  refine ⟨?_, ?_, ?_⟩
  · intro h0
    obtain ⟨g, hg⟩ := mkq_eq_zero m a _ h0
    have h1 := congrArg (phi m) hg
    rw [map_mul, phi_QQ, phi_X0] at h1
    have hg0 : phi m g = 0 := (mul_eq_zero.mp h1.symm).resolve_left hq.ne_zero
    obtain ⟨g', rfl⟩ := phi_ker m g hg0
    have h3 : (X 0 : MvPolynomial (Fin (m + 2)) k) * 1 = X 0 * (QQ m a * g') := by
      rw [mul_one]; linear_combination hg
    have h4 := mul_left_cancel₀ (X_ne_zero _) h3
    have hu : IsUnit (QQ m a) := isUnit_iff_exists_inv.mpr ⟨_, h4.symm⟩
    exact hq.not_isUnit (by rw [← phi_QQ]; exact hu.map _)
  · intro hu
    obtain ⟨r, hr⟩ := hu.exists_right_inv
    obtain ⟨g, rfl⟩ := Ideal.Quotient.mk_surjective r
    have h0 : mkq m a (X 0 * g - 1) = 0 := by rw [map_sub, map_mul, hr, map_one, sub_self]
    obtain ⟨h, hh⟩ := mkq_eq_zero m a _ h0
    have h1 := congrArg (phi m) hh
    rw [map_sub, map_mul, map_one, phi_X0, zero_mul, zero_sub, map_mul, phi_QQ] at h1
    exact hq.not_isUnit (isUnit_iff_exists_inv.mpr ⟨-(phi m h), by linear_combination h1⟩)
  · intro x y hxy
    obtain ⟨p1, rfl⟩ := Ideal.Quotient.mk_surjective x
    obtain ⟨p2, rfl⟩ := Ideal.Quotient.mk_surjective y
    obtain ⟨z, hz⟩ := hxy
    obtain ⟨c, rfl⟩ := Ideal.Quotient.mk_surjective z
    have h0 : mkq m a (p1 * p2 - X 0 * c) = 0 := by
      rw [map_sub, map_mul, map_mul]; exact sub_eq_zero.mpr hz
    obtain ⟨h, hh⟩ := mkq_eq_zero m a _ h0
    have h1 := congrArg (phi m) hh
    rw [map_sub, map_mul, map_mul, phi_X0, zero_mul, sub_zero, map_mul, phi_QQ] at h1
    have hd : qB m a ∣ phi m p1 * phi m p2 := ⟨_, h1⟩
    have aux : ∀ p : MvPolynomial (Fin (m + 2)) k, qB m a ∣ phi m p →
        mkq m a (X 0) ∣ mkq m a p := by
      rintro p ⟨t, ht⟩
      have h5 : phi m (p - QQ m a * Lf m t) = 0 := by
        rw [map_sub, map_mul, phi_QQ, phi_L, ht, sub_self]
      obtain ⟨s, hs⟩ := phi_ker m _ h5
      refine ⟨mkq m a s, ?_⟩
      have h6 : p = X 0 * s + QQ m a * Lf m t := by linear_combination hs
      rw [h6, map_add, map_mul, map_mul, mkq_QQ, zero_mul, add_zero]
    rcases hq.dvd_or_dvd hd with h | h
    · exact Or.inl (aux _ h)
    · exact Or.inr (aux _ h)

lemma x0_nzd (hq : Prime (qB m a)) : mkq m a (X 0) ∈ nonZeroDivisors (Rq m a) := by
  rw [mem_nonZeroDivisors_iff_right]
  intro r hr
  obtain ⟨g, rfl⟩ := Ideal.Quotient.mk_surjective r
  have h0 : mkq m a (g * X 0) = 0 := by rw [map_mul]; exact hr
  obtain ⟨h, hh⟩ := mkq_eq_zero m a _ h0
  have h1 := congrArg (phi m) hh
  rw [map_mul, map_mul, phi_X0, mul_zero, phi_QQ] at h1
  have hh0 : phi m h = 0 := (mul_eq_zero.mp h1.symm).resolve_left hq.ne_zero
  obtain ⟨h', rfl⟩ := phi_ker m h hh0
  have h3 : (X 0 : MvPolynomial (Fin (m + 2)) k) * g = X 0 * (QQ m a * h') := by
    linear_combination hh
  have h4 := mul_left_cancel₀ (X_ne_zero _) h3
  change mkq m a g = 0
  rw [h4, map_mul, mkq_QQ, zero_mul]

/-! Localization at `x0`. -/

abbrev Lt := Localization.Away (X 0 : MvPolynomial (Fin (m + 1)) k)

noncomputable abbrev iota : MvPolynomial (Fin (m + 1)) k →+* Lt (k := k) m :=
  algebraMap _ _

noncomputable def invX : Lt (k := k) m :=
  IsLocalization.Away.invSelf (X 0 : MvPolynomial (Fin (m + 1)) k)

lemma X_invX : iota (k := k) m (X 0) * invX m = 1 :=
  IsLocalization.Away.mul_invSelf (X 0 : MvPolynomial (Fin (m + 1)) k)

noncomputable def vv : Fin (m + 2) → Lt (k := k) m :=
  Fin.cases (iota m (X 0)) (Fin.cases (-(iota m (qB m a)) * invX m) (fun j => iota m (X j.succ)))

noncomputable def alphaP : MvPolynomial (Fin (m + 2)) k →+* Lt (k := k) m :=
  eval₂Hom ((iota m).comp C) (vv m a)

lemma alphaP_qq : alphaP m a (qq m a) = iota m (qB m a) := by
  unfold qq qB
  simp [alphaP, vv, map_sum]

lemma alphaP_QQ : alphaP m a (QQ m a) = 0 := by
  unfold QQ
  rw [map_add, alphaP_qq, map_mul, ← Fin.succ_zero_eq_one]
  simp only [alphaP, eval₂Hom_X', vv, Fin.cases_zero, Fin.cases_succ]
  linear_combination (-(iota m (qB m a))) * X_invX (k := k) m

noncomputable def alphaBar : Rq m a →+* Lt (k := k) m :=
  Ideal.Quotient.lift _ (alphaP m a) (fun p hp => by
    obtain ⟨c, rfl⟩ := Ideal.mem_span_singleton'.mp hp
    rw [map_mul, alphaP_QQ, mul_zero])

lemma alphaBar_mk (p : MvPolynomial (Fin (m + 2)) k) : alphaBar m a (mkq m a p) = alphaP m a p :=
  Ideal.Quotient.lift_mk _ _ _

abbrev La := Localization.Away (mkq m a (X 0))

noncomputable abbrev iotaR : Rq m a →+* La m a := algebraMap _ _

lemma alpha_unit : IsUnit (alphaBar m a (mkq m a (X 0))) := by
  rw [alphaBar_mk]
  simp only [alphaP, eval₂Hom_X', vv, Fin.cases_zero]
  exact IsLocalization.Away.algebraMap_isUnit _

noncomputable def alpha' : La m a →+* Lt (k := k) m :=
  IsLocalization.Away.lift (mkq m a (X 0)) (alpha_unit m a)

noncomputable def ww : Fin (m + 1) → La m a :=
  Fin.cases (iotaR m a (mkq m a (X 0))) (fun j => iotaR m a (mkq m a (X j.succ.succ)))

noncomputable def betaP : MvPolynomial (Fin (m + 1)) k →+* La m a :=
  eval₂Hom ((iotaR m a).comp ((mkq m a).comp C)) (ww m a)

lemma beta_unit : IsUnit (betaP m a (X 0)) := by
  simp only [betaP, eval₂Hom_X', ww, Fin.cases_zero]
  exact IsLocalization.Away.algebraMap_isUnit _

noncomputable def beta' : Lt (k := k) m →+* La m a :=
  IsLocalization.Away.lift (X 0 : MvPolynomial (Fin (m + 1)) k) (beta_unit m a)

lemma betaP_qB : betaP m a (qB m a) = iotaR m a (mkq m a (qq m a)) := by
  unfold qq qB
  simp [betaP, ww, map_sum]

lemma comp1 : (beta' m a).comp (alpha' m a) = RingHom.id _ := by
  apply IsLocalization.ringHom_ext (Submonoid.powers (mkq m a (X 0)))
  apply Ideal.Quotient.ringHom_ext
  apply MvPolynomial.ringHom_ext
  · intro t
    simp [alpha', beta', IsLocalization.Away.lift_eq, alphaBar_mk, alphaP, betaP]
  · intro i
    refine Fin.cases ?_ (Fin.cases ?_ ?_) i
    · simp [alpha', beta', IsLocalization.Away.lift_eq, alphaBar_mk, alphaP, betaP, vv, ww]
    · simp only [RingHom.comp_apply, RingHom.id_apply, alpha', IsLocalization.Away.lift_eq,
        alphaBar_mk, alphaP, eval₂Hom_X', vv, Fin.cases_succ, Fin.cases_zero, map_mul, map_neg]
      rw [beta', IsLocalization.Away.lift_eq, betaP_qB]
      have hinv : iotaR m a (mkq m a (X 0)) * beta' m a (invX m) = 1 := by
        have h := congrArg (beta' m a) (X_invX (k := k) m)
        have e : beta' m a (iota m (X 0)) = betaP m a (X 0) := IsLocalization.Away.lift_eq _ _ _
        rw [map_mul, map_one, e] at h
        simpa [betaP, ww] using h
      have hrel : iotaR m a (mkq m a (X 0)) * iotaR m a (mkq m a (X (Fin.succ 0))) +
          iotaR m a (mkq m a (qq m a)) = 0 := by
        rw [← map_mul, ← map_mul, ← map_add, ← map_add, Fin.succ_zero_eq_one]
        rw [show (X 0 * X 1 + qq m a : MvPolynomial (Fin (m + 2)) k) = QQ m a from rfl, mkq_QQ,
          map_zero]
      change -(iotaR m a) ((mkq m a) (qq m a)) * beta' m a (invX m) =
        iotaR m a (mkq m a (X (Fin.succ 0)))
      linear_combination (-(beta' m a (invX m))) * hrel +
        iotaR m a (mkq m a (X (Fin.succ 0))) * hinv
    · intro j
      simp [alpha', beta', IsLocalization.Away.lift_eq, alphaBar_mk, alphaP, betaP, vv, ww]

lemma comp2 : (alpha' m a).comp (beta' m a) = RingHom.id _ := by
  apply IsLocalization.ringHom_ext (Submonoid.powers (X 0 : MvPolynomial (Fin (m + 1)) k))
  apply MvPolynomial.ringHom_ext
  · intro t
    simp [alpha', beta', IsLocalization.Away.lift_eq, alphaBar_mk, alphaP, betaP]
  · intro i
    refine Fin.cases ?_ ?_ i
    · simp [alpha', beta', IsLocalization.Away.lift_eq, alphaBar_mk, alphaP, betaP, vv, ww]
    · intro j
      simp [alpha', beta', IsLocalization.Away.lift_eq, alphaBar_mk, alphaP, betaP, vv, ww]

noncomputable def locEquiv : La m a ≃+* Lt (k := k) m :=
  RingEquiv.ofRingHom (alpha' m a) (beta' m a) (comp2 m a) (comp1 m a)

theorem solve (h2 : (2 : k) ≠ 0) (hm : 3 ≤ m) (ha : ∀ j, a j ≠ 0) :
    IsDomain (Rq m a) ∧ UniqueFactorizationMonoid (Rq m a) := by
  have hq := qB_prime m a h2 hm ha
  have hx := x0_prime m a hq
  have hle : Submonoid.powers (mkq m a (X 0)) ≤ nonZeroDivisors (Rq m a) :=
    Submonoid.powers_le.mpr (x0_nzd m a hq)
  have hinj : Function.Injective (iotaR m a) := IsLocalization.injective (La m a) hle
  have : IsDomain (Lt (k := k) m) :=
    IsLocalization.Away.isDomain (S := Lt (k := k) m) (X_ne_zero (R := k) (0 : Fin (m + 1)))
  have : IsDomain (La m a) := Function.Injective.isDomain (locEquiv m a) (locEquiv m a).injective
  have : IsDomain (Rq m a) := Function.Injective.isDomain (iotaR m a) hinj
  have : UniqueFactorizationMonoid (La m a) :=
    MulEquiv.uniqueFactorizationMonoid (locEquiv m a).symm.toMulEquiv inferInstance
  exact ⟨inferInstance, nagata _ hx⟩

end Assemble

theorem solution' : type_of% @OMA.S_mo_403684.main := by
  intro k _ h2 m hm a ha
  exact solve m a h2 hm ha

end OMA.S_mo_403684

theorem OMA.solution : type_of% @OMA.S_mo_403684.main := OMA.S_mo_403684.solution'
