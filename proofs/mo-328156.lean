import OMAStatements.S_mo_328156

namespace OMA

open OMA.S_mo_328156

private lemma monic_div_unique {A : Type*} [CommRing A] [Nontrivial A] (f : Polynomial A)
    (hf : f.Monic) (g : Polynomial A) :
    ∃! rq : Polynomial A × Polynomial A,
      g = rq.1 + f * rq.2 ∧ rq.1.degree < f.degree := by
  refine ⟨(g %ₘ f, g /ₘ f), ⟨(Polynomial.modByMonic_add_div g f).symm,
    Polynomial.degree_modByMonic_lt g hf⟩, ?_⟩
  rintro ⟨r, q⟩ ⟨heq, hdeg⟩
  have hsub : r - g %ₘ f = f * (g /ₘ f - q) := by
    have h1 : r + f * q = g %ₘ f + f * (g /ₘ f) := by
      rw [← heq, Polynomial.modByMonic_add_div]
    calc r - g %ₘ f = (r + f * q) - (g %ₘ f + f * q) := by ring
      _ = (g %ₘ f + f * (g /ₘ f)) - (g %ₘ f + f * q) := by rw [h1]
      _ = f * (g /ₘ f - q) := by ring
  have hq : g /ₘ f - q = 0 := by
    by_contra hne
    have hlt : (r - g %ₘ f).degree < f.degree := by
      have hle : (r - g %ₘ f).degree ≤ max r.degree (g %ₘ f).degree :=
        Polynomial.degree_sub_le r (g %ₘ f)
      exact lt_of_le_of_lt hle (max_lt hdeg (Polynomial.degree_modByMonic_lt g hf))
    have hge : f.degree ≤ (f * (g /ₘ f - q)).degree := by
      rw [mul_comm f, hf.degree_mul, Polynomial.degree_eq_natDegree hne,
        Polynomial.degree_eq_natDegree hf.ne_zero]
      exact_mod_cast Nat.le_add_left f.natDegree (g /ₘ f - q).natDegree
    rw [hsub] at hlt
    exact not_lt_of_ge hge hlt
  have hq_eq : q = g /ₘ f := (sub_eq_zero.mp hq).symm
  have hr_eq : r = g %ₘ f := by
    rw [hq, mul_zero] at hsub
    exact sub_eq_zero.mp hsub
  exact Prod.ext hr_eq hq_eq

private lemma eisenstein_bezout {R : Type*} [CommRing R] (n : ℕ) (hn : 1 ≤ n)
    (p nInv pInv : R) (hnInv : nInv * (n : R) = 1) (hpInv : pInv * p = 1) :
    ∃ U V : Polynomial R,
      U * eisensteinDerivPoly n + V * eisensteinPoly n p = 1 := by
  refine ⟨Polynomial.C (nInv * pInv) * Polynomial.X, Polynomial.C (-pInv), ?_⟩
  unfold eisensteinDerivPoly eisensteinPoly
  have hpow : Polynomial.X * (Polynomial.X : Polynomial R) ^ (n - 1) = Polynomial.X ^ n := by
    have hsub : n = (n - 1) + 1 := by omega
    conv_rhs => rw [hsub, pow_succ']
  calc Polynomial.C (nInv * pInv) * Polynomial.X *
          (Polynomial.C (n : R) * Polynomial.X ^ (n - 1)) +
        Polynomial.C (-pInv) * (Polynomial.X ^ n - Polynomial.C p)
      = Polynomial.C (nInv * (n : R) * pInv) * (Polynomial.X * Polynomial.X ^ (n - 1)) -
          Polynomial.C pInv * Polynomial.X ^ n + Polynomial.C (pInv * p) := by
        simp only [Polynomial.C_mul, Polynomial.C_neg]
        ring
    _ = Polynomial.C (1 * pInv) * Polynomial.X ^ n -
          Polynomial.C pInv * Polynomial.X ^ n + Polynomial.C 1 := by
        rw [hnInv, hpInv, hpow]
    _ = 1 := by
        rw [one_mul, map_one]
        ring

end OMA

open OMA OMA.S_mo_328156 in
theorem OMA.solution : type_of% @OMA.S_mo_328156.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · refine ⟨?_, ?_⟩
    · intro K _ f ⟨h0, hx⟩
      exact ⟨h0, Or.inr (Or.inr hx)⟩
    · intro K _ _
      have hneg1 : (-1 : K) ≠ 0 := neg_ne_zero.mpr one_ne_zero
      refine ⟨⟨rfl, Or.inl hneg1⟩, ?_, ⟨rfl, Or.inr (Or.inl hneg1)⟩, ?_⟩
      · rintro ⟨_, h0⟩; exact h0 rfl
      · rintro ⟨_, h0⟩; exact h0 rfl
  · intro A _ _ f hf _ g
    exact monic_div_unique f hf g
  · intro R _ n hn p nInv pInv hnInv hpInv
    exact eisenstein_bezout n hn p nInv pInv hnInv hpInv
  · intro K _ n hn
    refine ⟨?_, ?_, ?_⟩
    · intro x
      left
      exact neg_ne_zero.mpr one_ne_zero
    · unfold branchJacobian
      dsimp only
      have hne : n - 1 ≠ 0 := by omega
      rw [zero_pow hne, mul_zero]
    · intro hn0 x
      unfold branchJacobian
      dsimp only
      rw [hn0, zero_mul]
