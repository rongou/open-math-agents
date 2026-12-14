import OMAReductions.R_arxiv_1804_06328_R1

-- Credit: @dynamicwebpaige

/-!
# Non-existence of primitive formally dual pairs in `ℤ_{p * q}` for distinct primes `p ≠ q`

Proof of `OMA.R_arxiv_1804_06328_R1.H1`.

Given a primitive formally dual pair `(S, T)` in `ℤ_{p * q}` with distinct primes `p ≠ q`:
1. The order identity `S.card * T.card = p * q` and primitivity bounds `2 ≤ S.card`, `2 ≤ T.card`
   force `(S.card = p ∧ T.card = q) ∨ (S.card = q ∧ T.card = p)`.
2. By discrete Fourier duality symmetry (`isFormallyDual_symm`), we reduce to `S.card = p` and
   `T.card = q`.
3. For every `1 ≤ k < q`, the character values `chi (p * q) (k * p) s` are `q`-th roots of unity,
   so `‖∑ s ∈ S, chi (p * q) (k * p) s‖ ^ 2` is an algebraic integer in `ℂ` and simultaneously equals
   the rational number `p ^ 2 * nu T (k * p) / q`. Hence `q ∣ p ^ 2 * nu T (k * p)`, and since
   `p ≠ q` are prime, `q ∣ nu T (k * p)`.
4. Since `nu T (k * p) ≤ T.card = q`, either `nu T (k * p) = q` (which forces `T` to be invariant
   under translation by the nonzero element `k * p`, contradicting `IsPrimitive T`) or
   `nu T (k * p) = 0` for all `1 ≤ k < q`.
5. If `nu T (k * p) = 0` for all `1 ≤ k < q`, then `∑ s ∈ S, chi q k (s.val : ZMod q) = 0` for
   all `k ≠ 0` in `ZMod q`. Summing `‖∑ s ∈ S, chi q k (s.val : ZMod q)‖ ^ 2` over all `k : ZMod q`
   gives `p ^ 2` directly and `q * M` by character orthogonality on `ZMod q`, contradicting
   `p.Prime`, `q.Prime`, `p ≠ q`.
-/

open OMA.S_arxiv_1804_06328 OMA.R_arxiv_1804_06328_R1

private lemma isIntegral_of_pow_eq_one {z : ℂ} {q : ℕ} (hq : q ≠ 0) (hz : z ^ q = 1) :
    IsIntegral ℤ z := by
  refine ⟨Polynomial.X ^ q - Polynomial.C 1, Polynomial.monic_X_pow_sub_C (1 : ℤ) hq, ?_⟩
  simp [Polynomial.eval₂_sub, Polynomial.eval₂_X_pow, hz]

private lemma isIntegral_finset_sum {ι : Type*} [DecidableEq ι] (s : Finset ι) (f : ι → ℂ)
    (hf : ∀ i ∈ s, IsIntegral ℤ (f i)) : IsIntegral ℤ (∑ i ∈ s, f i) := by
  induction s using Finset.induction_on with
  | empty => simpa using (isIntegral_zero : IsIntegral ℤ (0 : ℂ))
  | @insert a t ha ih =>
    rw [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a t)).add
      (ih (fun i hi => hf i (Finset.mem_insert_of_mem hi)))

private lemma exists_int_of_isIntegral_ratCast {r : ℚ} (hr : IsIntegral ℤ (r : ℂ)) :
    ∃ m : ℤ, (m : ℚ) = r := by
  have hrQ : IsIntegral ℤ r := by
    obtain ⟨P, hP, heval⟩ := hr
    refine ⟨P, hP, ?_⟩
    apply (algebraMap ℚ ℂ).injective
    have hcomp : (algebraMap ℚ ℂ).comp (algebraMap ℤ ℚ) = algebraMap ℤ ℂ :=
      RingHom.ext_int _ _
    have hmap : algebraMap ℚ ℂ (Polynomial.eval₂ (algebraMap ℤ ℚ) r P) =
        Polynomial.eval₂ (algebraMap ℤ ℂ) (r : ℂ) P := by
      rw [Polynomial.hom_eval₂, hcomp]
      rfl
    rw [hmap, heval, map_zero]
  obtain ⟨m, hm⟩ := (IsIntegrallyClosed.isIntegral_iff (K := ℚ)).mp hrQ
  exact ⟨m, hm⟩

private lemma mul_p_q_nsmul_zero {p q : ℕ} (k : ℕ) :
    q • ((k * p : ℕ) : ZMod (p * q)) = 0 := by
  rw [nsmul_eq_mul, ← Nat.cast_mul, show q * (k * p) = k * (p * q) by ring,
    Nat.cast_mul, ZMod.natCast_self, mul_zero]

private lemma dvd_nu_of_mul_p {p q : ℕ} [NeZero (p * q)]
    (hp : p.Prime) (hq : q.Prime) (hpq : p ≠ q)
    {S T : Finset (ZMod (p * q))}
    (hdual : IsFormallyDual S T) (hSc : S.card = p) (hTc : T.card = q) (k : ℕ) :
    q ∣ nu T ((k * p : ℕ) : ZMod (p * q)) := by
  set y : ZMod (p * q) := ((k * p : ℕ) : ZMod (p * q))
  have hqy : q • y = 0 := mul_p_q_nsmul_zero k
  have hint_chi : ∀ x : ZMod (p * q), IsIntegral ℤ (chi (p * q) y x) := by
    intro x
    refine isIntegral_of_pow_eq_one hq.ne_zero ?_
    rw [← chi_nsmul_left, hqy, chi_zero_left]
  have hint_sum : IsIntegral ℤ (∑ s ∈ S, chi (p * q) y s) :=
    isIntegral_finset_sum S (fun s => chi (p * q) y s) (fun s _ => hint_chi s)
  have hint_star : IsIntegral ℤ (star (∑ s ∈ S, chi (p * q) y s)) := by
    rw [star_sum]
    refine isIntegral_finset_sum S (fun s => star (chi (p * q) y s)) (fun s _ => ?_)
    rw [star_chi]
    exact hint_chi (-s)
  have hint_norm : IsIntegral ℤ ((‖∑ s ∈ S, chi (p * q) y s‖ ^ 2 : ℝ) : ℂ) := by
    have hmul :
        ((‖∑ s ∈ S, chi (p * q) y s‖ ^ 2 : ℝ) : ℂ) =
          (∑ s ∈ S, chi (p * q) y s) * star (∑ s ∈ S, chi (p * q) y s) := by
      rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]
    rw [hmul]
    exact hint_sum.mul hint_star
  set r : ℚ := ((p ^ 2 * nu T y : ℕ) : ℚ) / (q : ℚ)
  have hfd := hdual.2.2 y
  rw [hSc, hTc] at hfd
  have hqR : (q : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hq.ne_zero
  have hnorm_eq : ‖∑ s ∈ S, chi (p * q) y s‖ ^ 2 = (r : ℝ) := by
    apply mul_left_cancel₀ hqR
    rw [hfd]
    have hrR : (r : ℝ) = ((p : ℝ) ^ 2 * (nu T y : ℝ)) / (q : ℝ) := by
      simp only [r, Rat.cast_div, Rat.cast_natCast]
      push_cast
      rfl
    rw [hrR, mul_comm (q : ℝ), div_mul_cancel₀ _ hqR]
  have hrC : IsIntegral ℤ (r : ℂ) := by
    have hcast : ((‖∑ s ∈ S, chi (p * q) y s‖ ^ 2 : ℝ) : ℂ) = (r : ℂ) := by
      rw [hnorm_eq, Complex.ofReal_ratCast]
    rwa [hcast] at hint_norm
  obtain ⟨m, hm⟩ := exists_int_of_isIntegral_ratCast hrC
  have hqQ : (q : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hq.ne_zero
  have hmulQ : (m : ℚ) * (q : ℚ) = ((p ^ 2 * nu T y : ℕ) : ℚ) := by
    rw [hm]
    simp only [r]
    exact div_mul_cancel₀ _ hqQ
  have hmulZ : m * (q : ℤ) = ((p ^ 2 * nu T y : ℕ) : ℤ) := by
    exact_mod_cast hmulQ
  have hdvdZ : (q : ℤ) ∣ ((p ^ 2 * nu T y : ℕ) : ℤ) := ⟨m, by linarith⟩
  have hdvdN : q ∣ p ^ 2 * nu T y := Int.ofNat_dvd.mp hdvdZ
  have hcop : Nat.Coprime q (p ^ 2) := ((Nat.coprime_primes hq hp).mpr hpq.symm).pow_right 2
  exact hcop.dvd_of_dvd_mul_left hdvdN

private lemma not_nu_eq_card {p q : ℕ} [NeZero (p * q)]
    (hp : p.Prime) (hq : q.Prime)
    {T : Finset (ZMod (p * q))} (hT : IsPrimitive T) (hTc : T.card = q)
    {k : ℕ} (hk1 : 1 ≤ k) (hkq : k < q) :
    nu T ((k * p : ℕ) : ZMod (p * q)) ≠ q := by
  intro hnu
  set y : ZMod (p * q) := ((k * p : ℕ) : ZMod (p * q))
  have hy0 : y ≠ 0 := by
    intro hy
    have hdvd : p * q ∣ k * p := (ZMod.natCast_eq_zero_iff (k * p) (p * q)).mp hy
    obtain ⟨c, hc⟩ := hdvd
    have hk_eq : k = q * c := by
      have hp0 : 0 < p := hp.pos
      nlinarith
    have hcpos : 1 ≤ c := by nlinarith
    nlinarith
  have hstep : ∀ t ∈ T, t + y ∈ T := by
    set A : Finset (ZMod (p * q)) := T.filter (fun t => t + y ∈ T)
    have hcard : A.card = nu T y := by
      unfold nu
      refine Finset.card_bij (fun t _ => (t + y, t)) ?_ ?_ ?_
      · intro t ht
        have hmem := Finset.mem_filter.mp ht
        simp only [Finset.mem_filter, Finset.mem_product]
        exact ⟨⟨hmem.2, hmem.1⟩, (add_sub_cancel_left t y).symm⟩
      · intro _ _ _ _ h
        exact (Prod.mk.inj h).2
      · intro pair hpair
        simp only [Finset.mem_filter, Finset.mem_product] at hpair
        have hsum : pair.2 + y = pair.1 := by
          rw [hpair.2, add_sub_cancel]
        refine ⟨pair.2, ?_, Prod.ext hsum rfl⟩
        exact Finset.mem_filter.mpr ⟨hpair.1.2, hsum.symm ▸ hpair.1.1⟩
    have hAT : A = T :=
      Finset.eq_of_subset_of_card_le (Finset.filter_subset _ T) (by omega)
    intro t ht
    have htA : t ∈ A := hAT.symm ▸ ht
    exact (Finset.mem_filter.mp htA).2
  have hnsmul : ∀ (n : ℕ), ∀ t ∈ T, t + n • y ∈ T := by
    intro n
    induction n with
    | zero => intro t ht; simpa using ht
    | succ n ih =>
      intro t ht
      rw [succ_nsmul, ← add_assoc]
      exact hstep _ (ih t ht)
  have hqy : q • y = 0 := mul_p_q_nsmul_zero k
  have hzsmul : ∀ (m : ℤ), ∀ t ∈ T, t + m • y ∈ T := by
    intro m t ht
    set r : ℕ := (m % (q : ℤ)).toNat
    have hr_nonneg : 0 ≤ m % (q : ℤ) := Int.emod_nonneg m (by exact_mod_cast hq.ne_zero)
    have hr_cast : (r : ℤ) = m % (q : ℤ) := Int.toNat_of_nonneg hr_nonneg
    have hm_eq : (m / (q : ℤ)) * (q : ℤ) + (r : ℤ) = m := by
      rw [hr_cast, mul_comm]
      exact Int.mul_ediv_add_emod m (q : ℤ)
    have hmy : m • y = r • y := by
      calc
        m • y = ((m / (q : ℤ)) * (q : ℤ) + (r : ℤ)) • y := by rw [hm_eq]
        _ = ((m / (q : ℤ)) * (q : ℤ)) • y + (r : ℤ) • y := add_zsmul y _ _
        _ = (m / (q : ℤ)) • ((q : ℤ) • y) + (r : ℤ) • y := by rw [mul_zsmul]
        _ = (m / (q : ℤ)) • (q • y) + r • y := by rw [natCast_zsmul, natCast_zsmul]
        _ = r • y := by rw [hqy, smul_zero, zero_add]
    rw [hmy]
    exact hnsmul r t ht
  have hne_bot : AddSubgroup.zmultiples y ≠ ⊥ := by
    intro hbot
    have hmem : y ∈ (⊥ : AddSubgroup (ZMod (p * q))) := by
      rw [← hbot]
      exact AddSubgroup.mem_zmultiples y
    exact hy0 (AddSubgroup.mem_bot.mp hmem)
  refine hT.2 (AddSubgroup.zmultiples y) hne_bot ?_
  intro t ht h hh
  obtain ⟨m, rfl⟩ := AddSubgroup.mem_zmultiples_iff.mp hh
  exact hzsmul m t ht

private lemma chi_mul_p_eq_chi_q {p q : ℕ} [NeZero (p * q)] [NeZero q]
    (hp : p.Prime) (hq : q.Prime) (k : ZMod q) (s : ZMod (p * q)) :
    chi (p * q) ((k.val * p : ℕ) : ZMod (p * q)) s = chi q k (s.val : ZMod q) := by
  have hklt : k.val * p < p * q := by
    calc
      k.val * p < q * p := Nat.mul_lt_mul_of_pos_right (ZMod.val_lt k) hp.pos
      _ = p * q := mul_comm q p
  have hval : (((k.val * p : ℕ) : ZMod (p * q)).val) = k.val * p :=
    ZMod.val_natCast_of_lt hklt
  have hcast : (((s.val * k.val : ℕ) : ℤ) : ZMod q) = (s.val : ZMod q) * k := by
    rw [Int.cast_natCast, Nat.cast_mul, ZMod.natCast_zmod_val]
  rw [chi_eq_exp_of_intCast k (s.val : ZMod q) ((s.val * k.val : ℕ) : ℤ) hcast]
  unfold chi
  rw [hval]
  congr 1
  have hp0 : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne_zero
  have hq0 : (q : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hq.ne_zero
  push_cast
  field_simp [hp0, hq0]

private lemma no_semiprime_case {p q : ℕ} [NeZero (p * q)]
    (hp : p.Prime) (hq : q.Prime) (hpq : p ≠ q)
    {S T : Finset (ZMod (p * q))}
    (hdual : IsFormallyDual S T) (hT : IsPrimitive T)
    (hSc : S.card = p) (hTc : T.card = q) : False := by
  have : NeZero q := ⟨hq.ne_zero⟩
  have hnu_zero : ∀ k : ℕ, 1 ≤ k → k < q → nu T ((k * p : ℕ) : ZMod (p * q)) = 0 := by
    intro k hk1 hkq
    have hdvd : q ∣ nu T ((k * p : ℕ) : ZMod (p * q)) :=
      dvd_nu_of_mul_p hp hq hpq hdual hSc hTc k
    have hle : nu T ((k * p : ℕ) : ZMod (p * q)) ≤ q := (nu_le_card T _).trans_eq hTc
    have hne : nu T ((k * p : ℕ) : ZMod (p * q)) ≠ q :=
      not_nu_eq_card hp hq hT hTc hk1 hkq
    obtain ⟨m, hm⟩ := hdvd
    have hm_lt : m < 2 := by
      have hq0 : 0 < q := hq.pos
      nlinarith
    have hm0 : m = 0 := by
      by_contra h0
      have hm1 : m = 1 := by omega
      rw [hm1, mul_one] at hm
      exact hne hm
    rw [hm, hm0, mul_zero]
  have hsum_zero_ne : ∀ k : ZMod q, k ≠ 0 →
      ‖∑ s ∈ S, chi q k (s.val : ZMod q)‖ ^ 2 = 0 := by
    intro k hk0
    have hk1 : 1 ≤ k.val := Nat.pos_of_ne_zero (fun h => hk0 ((ZMod.val_eq_zero k).mp h))
    have hkq : k.val < q := ZMod.val_lt k
    have hchi_eq :
        ∑ s ∈ S, chi q k (s.val : ZMod q) =
          ∑ s ∈ S, chi (p * q) ((k.val * p : ℕ) : ZMod (p * q)) s :=
      Finset.sum_congr rfl (fun s _ => (chi_mul_p_eq_chi_q hp hq k s).symm)
    rw [hchi_eq]
    have hfd := hdual.2.2 ((k.val * p : ℕ) : ZMod (p * q))
    rw [hSc, hTc, hnu_zero k.val hk1 hkq] at hfd
    have hqR : (q : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hq.ne_zero
    have hzero : (q : ℝ) * ‖∑ s ∈ S, chi (p * q) ((k.val * p : ℕ) : ZMod (p * q)) s‖ ^ 2 = 0 := by
      simpa using hfd
    exact (mul_eq_zero.mp hzero).resolve_left hqR
  have hway1 :
      ∑ k : ZMod q, ((‖∑ s ∈ S, chi q k (s.val : ZMod q)‖ ^ 2 : ℝ) : ℂ) = ((p ^ 2 : ℕ) : ℂ) := by
    rw [Finset.sum_eq_single (0 : ZMod q)]
    · have h0 : ∑ s ∈ S, chi q 0 (s.val : ZMod q) = (p : ℂ) := by
        simp [chi_zero_left, hSc]
      rw [h0, Complex.norm_natCast]
      push_cast
      rfl
    · intro k _ hk0
      rw [hsum_zero_ne k hk0, Complex.ofReal_zero]
    · intro h0; exact (h0 (Finset.mem_univ 0)).elim
  set M : ℕ := ((S ×ˢ S).filter (fun pair =>
    (pair.1.val : ZMod q) - (pair.2.val : ZMod q) = 0)).card
  have hway2 :
      ∑ k : ZMod q, ((‖∑ s ∈ S, chi q k (s.val : ZMod q)‖ ^ 2 : ℝ) : ℂ) = ((q * M : ℕ) : ℂ) := by
    have hterm : ∀ k : ZMod q,
        ((‖∑ s ∈ S, chi q k (s.val : ZMod q)‖ ^ 2 : ℝ) : ℂ) =
          ∑ pair ∈ S ×ˢ S, chi q k ((pair.1.val : ZMod q) - (pair.2.val : ZMod q)) := by
      intro k
      have hmul :
          ((‖∑ s ∈ S, chi q k (s.val : ZMod q)‖ ^ 2 : ℝ) : ℂ) =
            (∑ s ∈ S, chi q k (s.val : ZMod q)) * star (∑ s ∈ S, chi q k (s.val : ZMod q)) := by
        rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]
      rw [hmul, star_sum, Finset.sum_mul_sum, ← Finset.sum_product']
      refine Finset.sum_congr rfl (fun pair _ => ?_)
      rw [chi_sub_right]
    simp_rw [hterm]
    rw [Finset.sum_comm]
    simp_rw [sum_chi_eq]
    rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul]
    push_cast [M]
    ring
  have heqC : ((p ^ 2 : ℕ) : ℂ) = ((q * M : ℕ) : ℂ) := hway1.symm.trans hway2
  have heqN : p ^ 2 = q * M := Nat.cast_injective heqC
  have hdvd : q ∣ p ^ 2 := ⟨M, heqN⟩
  have hqp : q ∣ p := hq.dvd_of_dvd_pow hdvd
  rcases hp.eq_one_or_self_of_dvd q hqp with hq1 | hqeq
  · exact hq.ne_one hq1
  · exact hpq hqeq.symm

theorem OMA.solution : OMA.R_arxiv_1804_06328_R1.H1 := by
  intro p q _ hp hq hpq S T hdual hS hT
  have hN2 : 2 ≤ p * q := by
    have hp2 := hp.two_le
    have hq2 := hq.two_le
    nlinarith
  have hSc : 2 ≤ S.card := two_le_card_of_isPrimitive hN2 hS
  have hTc : 2 ≤ T.card := two_le_card_of_isPrimitive hN2 hT
  have hmul : S.card * T.card = p * q := card_mul_card_eq hdual
  have hpdvd : p ∣ S.card * T.card := ⟨q, hmul⟩
  rcases hp.dvd_mul.mp hpdvd with ⟨k, hk⟩ | ⟨k, hk⟩
  · have hqeq : k * T.card = q := by
      have hp0 : 0 < p := hp.pos
      nlinarith
    rcases hq.eq_one_or_self_of_dvd T.card ⟨k, by linarith⟩ with hT1 | hTq
    · omega
    · have hk1 : k = 1 := by
        have hq0 : 0 < q := hq.pos
        nlinarith
      have hSp : S.card = p := by rw [hk, hk1, mul_one]
      exact no_semiprime_case hp hq hpq hdual hT hSp hTq
  · have hqeq : S.card * k = q := by
      have hp0 : 0 < p := hp.pos
      nlinarith
    rcases hq.eq_one_or_self_of_dvd S.card ⟨k, hqeq.symm⟩ with hS1 | hSq
    · omega
    · have hk1 : k = 1 := by
        have hq0 : 0 < q := hq.pos
        nlinarith
      have hTp : T.card = p := by rw [hk, hk1, mul_one]
      exact no_semiprime_case hp hq hpq (isFormallyDual_symm hdual) hS hTp hSq
