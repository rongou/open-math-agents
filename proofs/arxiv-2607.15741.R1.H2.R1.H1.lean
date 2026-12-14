import OMAReductions.R_arxiv_2607_15741_R1_H2_R1

/-!
# Wild prime valuation bounds at p = 2 and p = 3 for RingAt N

We prove `OMA.R_arxiv_2607_15741_R1_H2_R1.H1`: for every positive integer `N` divisible by `6`
and prime `p < 5` dividing `N` (so `p = 2` or `p = 3`),
`(Nat.card (RingAt N)).factorization p <= (N.factorization p + 2) * N`.

1. **Case `p = 2`**: Write `N = 2^k * M` with `M` odd and `k >= 1`. In `S = RingAt N / 2^E`
   (with `E = v_2(|RingAt N|) + 1`), the elements `x, x + 1, x - 1` are units, `u = (x + 1)^(2M)`
   and `v = (x - 1)^(2M)` satisfy `u^(2^(k-1)) = v^(2^(k-1)) = 1`, and `(x + 1)^2 = (x - 1)^2 + 4 x`
   yields `u = v + 4 w` for a unit `w`. Expanding `(v + 4 w)^(2^(k-1)) - v^(2^(k-1)) = 0` gives
   `2^(k + 1) = 0` in `S`, so `|S| <= (2^(k + 1))^N` while `2^(v_2(|RingAt N|))` divides `|S|`.

2. **Case `p = 3`**: Write `N = 3^k * M` with `3 ∤ M` and `k >= 1`, and let
   `Q(X) = ∑_{j < M} (X^(3^k))^j` and
   `F(X) = Q(X) * ((X - 1)^N - 1) + (X^(3^k) - 1) * ((X + 1)^N - 1) ∈ powerRelations N`.
   Using `AdjoinRoot (X^N - 1)` and the Vandermonde determinant over `K = CyclotomicField N ℚ`,
   `Nat.card (RingAt N)` divides `|det(lmul F)| = |∏_{j < N} F(ζ^j)|`. Picking a maximal ideal
   `P` of `𝓞 K` above `3`, we show `v_P(3)` is unramified in `K₀ = CyclotomicField M ℚ` via the
   discriminant conductor and separability of `X^M - 1` mod `3`, prove the Frobenius bound
   `v_P((η + 1)^M - 1) <= v_P(3)` for `M`-th roots of unity `η`, and deduce
   `v_P(F(ζ^j)) <= (k + 1) * v_P(3)` for every `j < N` via the mod-9 expansion of `(1 + X)^(3^r)`
   and lifting-the-exponent. Summing over `j < N` yields `v_3(|RingAt N|) <= (k + 1) * N`.
-/

namespace OMA.P_arxiv_2607_15741_R1_H2_R1_H1

open Polynomial BigOperators NumberField
open OMA.S_arxiv_2607_15741
open OMA.R_arxiv_2607_15741_R1

-- ### Part 1: Case p = 2

private lemma card_factorization_le_of_quotient_kill {R : Type*} [CommRing R] [Finite R]
    {p e N : ℕ} (hp : p.Prime) (hN : 0 < N)
    (hgen : ∃ g : Fin N → R, ∀ r : R, ∃ c : Fin N → ℤ, r = ∑ i, (c i : R) * g i)
    (hkill : let E := (Nat.card R).factorization p + 1
      ((p : R ⧸ Ideal.span {(p : R) ^ E}) ^ e = 0)) :
    (Nat.card R).factorization p ≤ e * N := by
  classical
  haveI : Fintype R := Fintype.ofFinite R
  haveI : Fact p.Prime := ⟨hp⟩
  set v := (Nat.card R).factorization p
  set E := v + 1
  set I : Ideal R := Ideal.span {(p : R) ^ E}
  set S := R ⧸ I
  have hS_kill : (p : S) ^ e = 0 := hkill
  have hcard_mul : Nat.card I * Nat.card S = Nat.card R := by
    have h := AddSubgroup.card_eq_card_quotient_mul_card_addSubgroup I.toAddSubgroup
    rw [mul_comm] at h
    exact h.symm
  have hndvd : ¬ p ∣ Nat.card I := by
    intro hdvd
    haveI : Fintype I.toAddSubgroup := Fintype.ofFinite I.toAddSubgroup
    have hdvd' : p ∣ Fintype.card I.toAddSubgroup := by
      simpa [Nat.card_eq_fintype_card] using hdvd
    obtain ⟨⟨x, hxI⟩, hxord⟩ := exists_prime_addOrderOf_dvd_card p hdvd'
    have hxordR : addOrderOf x = p := by
      have h1 : addOrderOf x = addOrderOf (⟨x, hxI⟩ : I.toAddSubgroup) :=
        AddSubgroup.addOrderOf_coe ⟨x, hxI⟩
      omega
    obtain ⟨y, hy⟩ := Ideal.mem_span_singleton.mp hxI
    have hxy : x = (p ^ E : ℕ) • y := by
      rw [hy, nsmul_eq_mul]
      push_cast
      ring
    have hne0 : (p ^ E : ℕ) • y ≠ 0 := by
      rw [← hxy]
      intro h0
      rw [h0, addOrderOf_zero] at hxordR
      exact hp.ne_one hxordR.symm
    have heq0 : (p ^ (E + 1) : ℕ) • y = 0 := by
      have : p • x = 0 := by
        rw [← hxordR]
        exact addOrderOf_nsmul_eq_zero x
      rw [hxy, ← mul_nsmul', ← pow_succ'] at this
      exact this
    have hd1 : addOrderOf y ∣ p ^ (E + 1) := addOrderOf_dvd_of_nsmul_eq_zero heq0
    have hnd2 : ¬ addOrderOf y ∣ p ^ E := fun h => hne0 (addOrderOf_dvd_iff_nsmul_eq_zero.mp h)
    obtain ⟨m, hmle, hm⟩ := (Nat.dvd_prime_pow hp).mp hd1
    have hmeq : m = E + 1 := by
      by_contra hne
      have : m ≤ E := by omega
      exact hnd2 (by rw [hm]; exact Nat.pow_dvd_pow p this)
    have hord_dvd : addOrderOf y ∣ Nat.card R := by
      rw [Nat.card_eq_fintype_card]
      exact addOrderOf_dvd_card (x := y)
    have hpE1 : p ^ (E + 1) ∣ Nat.card R := by
      rwa [hm, hmeq] at hord_dvd
    have hRpos : Nat.card R ≠ 0 := Nat.card_pos.ne'
    have hle := (hp.pow_dvd_iff_le_factorization hRpos).mp hpE1
    omega
  have hpv_dvd_R : p ^ v ∣ Nat.card R := Nat.ordProj_dvd (Nat.card R) p
  have hcop : Nat.Coprime (p ^ v) (Nat.card I) :=
    (hp.coprime_iff_not_dvd.mpr hndvd).pow_left v
  have hpv_dvd_S : p ^ v ∣ Nat.card S := by
    rw [← hcard_mul] at hpv_dvd_R
    exact hcop.dvd_of_dvd_mul_left hpv_dvd_R
  have hS_pos : 0 < Nat.card S := Nat.card_pos
  have hpv_le_S : p ^ v ≤ Nat.card S := Nat.le_of_dvd hS_pos hpv_dvd_S
  -- Surjection from (Fin N -> ZMod (p ^ e)) to S
  obtain ⟨g, hg⟩ := hgen
  haveI : NeZero (p ^ e) := ⟨(pow_pos hp.pos e).ne'⟩
  let φ : (Fin N → ZMod (p ^ e)) → S := fun f =>
    ∑ i, ((f i).val : S) * Ideal.Quotient.mk I (g i)
  have hsurj : Function.Surjective φ := by
    intro s
    obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective s
    obtain ⟨c, rfl⟩ := hg r
    refine ⟨fun i => (c i : ZMod (p ^ e)), ?_⟩
    dsimp [φ]
    rw [map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_mul]
    congr 1
    have hpe_int : ((p ^ e : ℕ) : S) = 0 := by simpa using hS_kill
    have hmod : ((c i : ZMod (p ^ e)).val : ℤ) ≡ c i [ZMOD (p ^ e : ℕ)] := by
      rw [← ZMod.intCast_eq_intCast_iff]
      simp
    obtain ⟨q, hq⟩ := Int.ModEq.dvd hmod.symm
    have hcast : ((c i : S)) = (((c i : ZMod (p ^ e)).val : ℕ) : S) := by
      have h1 : (c i : ℤ) = (((c i : ZMod (p ^ e)).val : ℕ) : ℤ) - ((p ^ e : ℕ) : ℤ) * q := by
        linarith
      have h2 := congrArg (Int.cast (R := S)) h1
      rw [Int.cast_sub, Int.cast_mul, Int.cast_natCast, Int.cast_natCast, hpe_int, zero_mul, sub_zero] at h2
      exact h2
    simpa using hcast.symm
  have hS_le : Nat.card S ≤ Nat.card (Fin N → ZMod (p ^ e)) :=
    Nat.card_le_card_of_surjective φ hsurj
  have hdom : Nat.card (Fin N → ZMod (p ^ e)) = p ^ (e * N) := by
    rw [Nat.card_pi]
    simp [pow_mul]
  have hpow_le : p ^ v ≤ p ^ (e * N) := hpv_le_S.trans (hdom ▸ hS_le)
  exact (Nat.pow_le_pow_iff_right hp.one_lt).mp hpow_le

private lemma ringAt_generators {N : ℕ} (hN : 0 < N) :
    ∃ g : Fin N → RingAt N, ∀ r : RingAt N, ∃ c : Fin N → ℤ, r = ∑ i, (c i : RingAt N) * g i := by
  let x : RingAt N := Ideal.Quotient.mk (powerRelations N) X
  refine ⟨fun i => x ^ i.val, fun r => ?_⟩
  obtain ⟨f, rfl⟩ := Ideal.Quotient.mk_surjective r
  have hmonic : (X ^ N - 1 : ℤ[X]).Monic := by
    simpa using Polynomial.monic_X_pow_sub_C (1 : ℤ) hN.ne'
  have hdeg : (f %ₘ (X ^ N - 1)).natDegree < N := by
    by_cases h0 : f %ₘ (X ^ N - 1) = 0
    · rw [h0, natDegree_zero]; exact hN
    · have hlt := Polynomial.degree_modByMonic_lt f hmonic
      have hdegXN : (X ^ N - 1 : ℤ[X]).degree = N := by
        simpa using Polynomial.degree_X_pow_sub_C hN (1 : ℤ)
      rw [hdegXN, Polynomial.degree_eq_natDegree h0] at hlt
      exact_mod_cast hlt
  have hmod_eq : Ideal.Quotient.mk (powerRelations N) f =
      Ideal.Quotient.mk (powerRelations N) (f %ₘ (X ^ N - 1)) := by
    rw [Ideal.Quotient.eq]
    have hdiv := Polynomial.modByMonic_add_div f (X ^ N - 1)
    have hsub : f - f %ₘ (X ^ N - 1) = (X ^ N - 1) * (f /ₘ (X ^ N - 1)) := by
      linear_combination hdiv.symm
    rw [hsub]
    exact Ideal.mul_mem_right _ _ (Ideal.subset_span (Set.mem_insert _ _))
  refine ⟨fun i => (f %ₘ (X ^ N - 1)).coeff i.val, ?_⟩
  rw [hmod_eq]
  have hsum := Polynomial.as_sum_range_C_mul_X_pow' (f %ₘ (X ^ N - 1)) hdeg
  conv_lhs => rw [hsum]
  rw [map_sum, ← Fin.sum_univ_eq_sum_range]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_mul, map_pow]
  rfl

private lemma two_pow_dvd_choose_mul_four_pow {m j : ℕ} (hj2 : 2 ≤ j) (hjm : j ≤ 2 ^ m) :
    2 ^ (m + 3) ∣ (2 ^ m).choose j * 4 ^ j := by
  have hrec : j * (2 ^ m).choose j = 2 ^ m * (2 ^ m - 1).choose (j - 1) := by
    have h := Nat.add_one_mul_choose_eq (2 ^ m - 1) (j - 1)
    have h1 : 2 ^ m - 1 + 1 = 2 ^ m := Nat.sub_add_cancel (Nat.one_le_pow m 2 (by omega))
    have h2 : j - 1 + 1 = j := Nat.sub_add_cancel (by omega)
    rw [h1, h2] at h
    linarith
  have hjne : j ≠ 0 := by omega
  have h2m_dvd : 2 ^ m ∣ j * (2 ^ m).choose j := ⟨(2 ^ m - 1).choose (j - 1), hrec⟩
  have hv_le : j.factorization 2 + 3 ≤ 2 * j := by
    have hpow : 2 ^ (j.factorization 2) ≤ j :=
      Nat.le_of_dvd (by omega) (Nat.ordProj_dvd j 2)
    have hlt : ∀ m : ℕ, 2 ≤ m → m < 2 ^ (2 * m - 2) := by
      intro m hm
      induction m with
      | zero => omega
      | succ n ih =>
        by_cases hn : n < 2
        · interval_cases n <;> omega
        · have hih : n < 2 ^ (2 * n - 2) := ih (by omega)
          have h1 : 2 * (n + 1) - 2 = (2 * n - 2) + 2 := by omega
          calc n + 1 ≤ n + n := by omega
            _ < 2 ^ (2 * n - 2) + 2 ^ (2 * n - 2) := add_lt_add hih hih
            _ ≤ 4 * 2 ^ (2 * n - 2) := by linarith
            _ = 2 ^ (2 * (n + 1) - 2) := by rw [h1, pow_add]; ring
    have hfl : j.factorization 2 < 2 * j - 2 :=
      (Nat.pow_lt_pow_iff_right (by omega : 1 < 2)).mp (lt_of_le_of_lt hpow (hlt j hj2))
    omega
  have h4j : 4 ^ j = 2 ^ (2 * j) := by
    rw [show (4 : ℕ) = 2 ^ 2 by decide, ← pow_mul]
  rw [h4j]
  have hch_ne : (2 ^ m).choose j ≠ 0 := (Nat.choose_pos hjm).ne'
  rw [Nat.Prime.pow_dvd_iff_le_factorization Nat.prime_two
    (mul_ne_zero hch_ne (pow_ne_zero _ (by omega)))]
  rw [Nat.factorization_mul hch_ne (pow_ne_zero _ (by omega)), Finsupp.add_apply,
    Nat.Prime.factorization_pow Nat.prime_two, Finsupp.single_eq_same]
  have h2m_le : m ≤ (j * (2 ^ m).choose j).factorization 2 :=
    (Nat.Prime.pow_dvd_iff_le_factorization Nat.prime_two (mul_ne_zero hjne hch_ne)).mp h2m_dvd
  rw [Nat.factorization_mul hjne hch_ne, Finsupp.add_apply] at h2m_le
  omega

private lemma isUnit_of_add_nilpotent {S : Type*} [CommRing S] {u z : S}
    (hu : IsUnit u) (hz : IsNilpotent z) : IsUnit (u + z) := by
  obtain ⟨u', rfl⟩ := hu
  obtain ⟨n, hn⟩ := hz
  set w : S := (↑u'⁻¹ : S) * z
  have hwn : w ^ n = 0 := by dsimp [w]; rw [mul_pow, hn, mul_zero]
  have h1w : (1 + w) * ∑ i ∈ Finset.range n, (-w) ^ i = 1 := by
    have hgeom := mul_geom_sum (-w) n
    have hneg : (-w) ^ n = 0 := by rw [neg_pow, hwn, mul_zero]
    rw [hneg, zero_sub] at hgeom
    have heq : (1 + w) * ∑ i ∈ Finset.range n, (-w) ^ i = -((-w - 1) * ∑ i ∈ Finset.range n, (-w) ^ i) := by
      ring
    rw [heq, hgeom]; ring
  have h1w_unit : IsUnit (1 + w) :=
    isUnit_iff_exists_inv.mpr ⟨∑ i ∈ Finset.range n, (-w) ^ i, h1w⟩
  have hfac : (u' : S) + z = (u' : S) * (1 + w) := by
    dsimp [w]; rw [mul_add, mul_one, ← mul_assoc, Units.mul_inv, one_mul]
  rw [hfac]
  exact u'.isUnit.mul h1w_unit

private lemma isUnit_natCast_of_coprime_pow {S : Type*} [CommRing S] {p E M : ℕ}
    (hchar : (p : S) ^ E = 0) (hcop : Nat.Coprime M p) : IsUnit (M : S) := by
  have hcopE : Nat.Coprime M (p ^ E) := hcop.pow_right E
  have hbez := Nat.gcd_eq_gcd_ab M (p ^ E)
  rw [hcopE.gcd_eq_one] at hbez
  have hcast := congrArg (Int.cast (R := S)) hbez
  push_cast at hcast
  rw [hchar, zero_mul, add_zero] at hcast
  exact isUnit_iff_exists_inv.mpr ⟨(Nat.gcdA M (p ^ E) : S), hcast.symm⟩

private lemma isUnit_of_pow_one {S : Type*} [Monoid S] {x : S} {n : ℕ}
    (hn : 0 < n) (hx : x ^ n = 1) : IsUnit x :=
  ⟨⟨x, x ^ (n - 1), by rw [← pow_succ', Nat.sub_add_cancel hn, hx],
    by rw [← pow_succ, Nat.sub_add_cancel hn, hx]⟩, rfl⟩

private lemma two_pow_kill_of_units_relations {S : Type*} [CommRing S] {k M E : ℕ}
    (hk : 1 ≤ k) (hM_pos : 0 < M) (hM_odd : Nat.Coprime M 2) (h2E : (2 : S) ^ E = 0)
    {x : S} (hxN : x ^ (2 ^ k * M) = 1)
    (hxpN : (x + 1) ^ (2 ^ k * M) = 1) (hxmN : (x - 1) ^ (2 ^ k * M) = 1) :
    (2 : S) ^ (k + 1) = 0 := by
  have h2_nilp : IsNilpotent (2 : S) := ⟨E, h2E⟩
  have hN_pos : 0 < 2 ^ k * M := Nat.mul_pos (pow_pos (by omega) k) hM_pos
  have hx_unit : IsUnit x := isUnit_of_pow_one hN_pos hxN
  have hxm_unit : IsUnit (x - 1) := isUnit_of_pow_one hN_pos hxmN
  let u : S := (x + 1) ^ (2 * M)
  let v : S := (x - 1) ^ (2 * M)
  have h2k_eq : 2 * M * 2 ^ (k - 1) = 2 ^ k * M := by
    have : 2 * 2 ^ (k - 1) = 2 ^ k := by rw [← pow_succ', Nat.sub_add_cancel hk]
    calc 2 * M * 2 ^ (k - 1) = (2 * 2 ^ (k - 1)) * M := by ring
      _ = 2 ^ k * M := by rw [this]
  have hu_pow : u ^ (2 ^ (k - 1)) = 1 := by dsimp [u]; rw [← pow_mul, h2k_eq, hxpN]
  have hv_pow : v ^ (2 ^ (k - 1)) = 1 := by dsimp [v]; rw [← pow_mul, h2k_eq, hxmN]
  have hv_unit : IsUnit v := hxm_unit.pow (2 * M)
  have hsq : (x + 1) ^ 2 = (x - 1) ^ 2 + 4 * x := by ring
  have hu_bin : u = ∑ j ∈ Finset.range (M + 1),
      (4 * x) ^ j * ((x - 1) ^ 2) ^ (M - j) * (M.choose j : S) := by
    dsimp [u]; rw [pow_mul, hsq, add_comm, add_pow]
  have hu_vw : ∃ w : S, IsUnit w ∧ u = v + 4 * w := by
    have hsplit : ∑ j ∈ Finset.range (M + 1),
          (4 * x) ^ j * ((x - 1) ^ 2) ^ (M - j) * (M.choose j : S) =
        v + 4 * ((M : S) * x * ((x - 1) ^ 2) ^ (M - 1) +
          4 * ∑ j ∈ (Finset.range (M + 1)).filter (2 ≤ ·),
            4 ^ (j - 2) * x ^ j * ((x - 1) ^ 2) ^ (M - j) * (M.choose j : S)) := by
      have h0mem : (0 : ℕ) ∈ Finset.range (M + 1) := Finset.mem_range.mpr (by omega)
      have h1mem : (1 : ℕ) ∈ (Finset.range (M + 1)).erase 0 :=
        Finset.mem_erase.mpr ⟨by omega, Finset.mem_range.mpr (by omega)⟩
      rw [← Finset.add_sum_erase _ _ h0mem, ← Finset.add_sum_erase _ _ h1mem]
      have hrest : ((Finset.range (M + 1)).erase 0).erase 1 =
          (Finset.range (M + 1)).filter (2 ≤ ·) := by
        ext j; simp only [Finset.mem_erase, Finset.mem_range, Finset.mem_filter]; omega
      rw [hrest]
      have ht0 : (4 * x) ^ 0 * ((x - 1) ^ 2) ^ (M - 0) * (M.choose 0 : S) = v := by
        simp [v, pow_mul]
      have ht1 : (4 * x) ^ 1 * ((x - 1) ^ 2) ^ (M - 1) * (M.choose 1 : S) =
          4 * ((M : S) * x * ((x - 1) ^ 2) ^ (M - 1)) := by
        simp [Nat.choose_one_right]; ring
      rw [ht0, ht1, mul_add, Finset.mul_sum, Finset.mul_sum]
      congr 1
      congr 1
      refine Finset.sum_congr rfl fun j hj => ?_
      have hj2 : 2 ≤ j := (Finset.mem_filter.mp hj).2
      have h4eq : (4 : S) ^ j = 4 * (4 * 4 ^ (j - 2)) := by
        have : j = (j - 2) + 2 := by omega
        conv_lhs => rw [this, pow_add]
        ring
      rw [mul_pow, h4eq]
      ring
    set rest := ∑ j ∈ (Finset.range (M + 1)).filter (2 ≤ ·),
      4 ^ (j - 2) * x ^ j * ((x - 1) ^ 2) ^ (M - j) * (M.choose j : S)
    set w0 : S := (M : S) * x * ((x - 1) ^ 2) ^ (M - 1)
    have hw0_unit : IsUnit w0 :=
      ((isUnit_natCast_of_coprime_pow h2E hM_odd).mul hx_unit).mul
        ((hxm_unit.pow 2).pow (M - 1))
    have h4rest_nilp : IsNilpotent (4 * rest) := by
      have h4 : (4 : S) = 2 * 2 := by norm_num
      rw [h4, mul_assoc]
      exact Commute.isNilpotent_mul_right (Commute.all 2 (2 * rest)) h2_nilp
    refine ⟨w0 + 4 * rest, isUnit_of_add_nilpotent hw0_unit h4rest_nilp, ?_⟩
    rw [hu_bin, hsplit]
  obtain ⟨w, hw_unit, huv⟩ := hu_vw
  set m := k - 1
  have h0_eq : (4 * w + v) ^ (2 ^ m) - v ^ (2 ^ m) = 0 := by
    rw [add_comm, ← huv, hu_pow, hv_pow, sub_self]
  rw [add_pow] at h0_eq
  have h0mem : (0 : ℕ) ∈ Finset.range (2 ^ m + 1) := Finset.mem_range.mpr (by positivity)
  have h1mem : (1 : ℕ) ∈ (Finset.range (2 ^ m + 1)).erase 0 := by
    have : 1 ≤ 2 ^ m := Nat.one_le_pow m 2 (by omega)
    exact Finset.mem_erase.mpr ⟨by omega, Finset.mem_range.mpr (by omega)⟩
  rw [← Finset.add_sum_erase _ _ h0mem, ← Finset.add_sum_erase _ _ h1mem] at h0_eq
  have ht0 : (4 * w) ^ 0 * v ^ (2 ^ m - 0) * ((2 ^ m).choose 0 : S) = v ^ (2 ^ m) := by simp
  rw [ht0, add_sub_cancel_left] at h0_eq
  have hrest_set : ((Finset.range (2 ^ m + 1)).erase 0).erase 1 =
      (Finset.range (2 ^ m + 1)).filter (2 ≤ ·) := by
    ext j; simp only [Finset.mem_erase, Finset.mem_range, Finset.mem_filter]; omega
  rw [hrest_set] at h0_eq
  have hmk : m + 2 = k + 1 := by omega
  have ht1 : (4 * w) ^ 1 * v ^ (2 ^ m - 1) * ((2 ^ m).choose 1 : S) =
      (2 : S) ^ (k + 1) * (w * v ^ (2 ^ m - 1)) := by
    simp only [pow_one, Nat.choose_one_right, Nat.cast_pow, Nat.cast_ofNat]
    rw [← hmk, pow_add]
    ring
  have htail : ∃ T : S,
      ∑ j ∈ (Finset.range (2 ^ m + 1)).filter (2 ≤ ·),
        (4 * w) ^ j * v ^ (2 ^ m - j) * ((2 ^ m).choose j : S) =
      (2 : S) ^ (k + 1) * (2 * T) := by
    have hterm : ∀ j ∈ (Finset.range (2 ^ m + 1)).filter (2 ≤ ·),
        ∃ q : ℕ, (2 ^ m).choose j * 4 ^ j = 2 ^ (m + 3) * q := fun j hj => by
      have hj' := Finset.mem_filter.mp hj
      exact two_pow_dvd_choose_mul_four_pow hj'.2 (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj'.1))
    choose q hq using hterm
    refine ⟨∑ j ∈ ((Finset.range (2 ^ m + 1)).filter (2 ≤ ·)).attach,
      (q j.1 j.2 : S) * w ^ j.1 * v ^ (2 ^ m - j.1), ?_⟩
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_attach]
    refine Finset.sum_congr rfl fun j _ => ?_
    have hqj := congrArg (Nat.cast (R := S)) (hq j.1 j.2)
    simp only [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat] at hqj
    calc (4 * w) ^ j.1 * v ^ (2 ^ m - j.1) * ((2 ^ m).choose j.1 : S)
        = (((2 ^ m).choose j.1 : S) * 4 ^ j.1) * w ^ j.1 * v ^ (2 ^ m - j.1) := by
          rw [mul_pow]; ring
      _ = (2 : S) ^ (m + 3) * (q j.1 j.2 : S) * w ^ j.1 * v ^ (2 ^ m - j.1) := by rw [hqj]
      _ = (2 : S) ^ (k + 1) * (2 * ((q j.1 j.2 : S) * w ^ j.1 * v ^ (2 ^ m - j.1))) := by
          rw [← hmk, pow_succ]; ring
  obtain ⟨T, hT⟩ := htail
  rw [ht1, hT, ← mul_add] at h0_eq
  have hfac_unit : IsUnit (w * v ^ (2 ^ m - 1) + 2 * T) :=
    isUnit_of_add_nilpotent (hw_unit.mul (hv_unit.pow _))
      (Commute.isNilpotent_mul_right (Commute.all 2 T) h2_nilp)
  exact hfac_unit.mul_left_eq_zero.mp h0_eq

private lemma case_p_eq_two {N : ℕ} (hN : 0 < N) (h2 : 2 ∣ N) :
    (Nat.card (RingAt N)).factorization 2 ≤ (N.factorization 2 + 2) * N := by
  haveI : Finite (RingAt N) := finite_ringAt hN
  set k := N.factorization 2
  have hk : 1 ≤ k := Nat.Prime.factorization_pos_of_dvd Nat.prime_two hN.ne' h2
  set M := N / 2 ^ k
  have hN_eq : N = 2 ^ k * M := (Nat.mul_div_cancel' (Nat.ordProj_dvd N 2)).symm
  have hM_odd : Nat.Coprime M 2 := by
    rw [Nat.coprime_comm]
    exact Nat.Prime.coprime_iff_not_dvd Nat.prime_two |>.mpr (by
      intro hd
      have hdv : 2 ^ (k + 1) ∣ N := by
        rw [hN_eq, pow_succ]
        exact mul_dvd_mul_left (2 ^ k) hd
      have := (Nat.Prime.pow_dvd_iff_le_factorization Nat.prime_two hN.ne').mp hdv
      omega)
  have hM_pos : 0 < M := by
    by_contra h0
    have hM0 : M = 0 := Nat.eq_zero_of_not_pos h0
    rw [hM0, mul_zero] at hN_eq
    exact hN.ne' hN_eq
  have hle_k1 : (Nat.card (RingAt N)).factorization 2 ≤ (k + 1) * N := by
    apply card_factorization_le_of_quotient_kill Nat.prime_two hN (ringAt_generators hN)
    dsimp only
    set E := (Nat.card (RingAt N)).factorization 2 + 1
    set S := RingAt N ⧸ Ideal.span {(2 : RingAt N) ^ E}
    have h2E : (2 : S) ^ E = 0 := by
      have h0 : Ideal.Quotient.mk (Ideal.span {(2 : RingAt N) ^ E}) ((2 : RingAt N) ^ E) = 0 :=
        Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span rfl)
      simpa only [map_pow, map_ofNat] using h0
    let mkS : ℤ[X] →+* S := (Ideal.Quotient.mk (Ideal.span {(2 : RingAt N) ^ E})).comp
      (Ideal.Quotient.mk (powerRelations N))
    let x : S := mkS X
    have hxN : x ^ (2 ^ k * M) = 1 := by
      rw [← hN_eq]
      have h0 : mkS (X ^ N - 1) = 0 := by
        simp only [mkS, RingHom.comp_apply]
        have : Ideal.Quotient.mk (powerRelations N) (X ^ N - 1) = 0 :=
          Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (Set.mem_insert _ _))
        rw [this, map_zero]
      simpa [x, sub_eq_zero] using h0
    have hxpN : (x + 1) ^ (2 ^ k * M) = 1 := by
      rw [← hN_eq]
      have h0 : mkS ((X + 1) ^ N - 1) = 0 := by
        simp only [mkS, RingHom.comp_apply]
        have : Ideal.Quotient.mk (powerRelations N) ((X + 1) ^ N - 1) = 0 :=
          Ideal.Quotient.eq_zero_iff_mem.mpr
            (Ideal.subset_span (Set.mem_insert_of_mem _ (Set.mem_insert _ _)))
        rw [this, map_zero]
      simpa [x, sub_eq_zero] using h0
    have hxmN : (x - 1) ^ (2 ^ k * M) = 1 := by
      rw [← hN_eq]
      have h0 : mkS ((X - 1) ^ N - 1) = 0 := by
        simp only [mkS, RingHom.comp_apply]
        have : Ideal.Quotient.mk (powerRelations N) ((X - 1) ^ N - 1) = 0 :=
          Ideal.Quotient.eq_zero_iff_mem.mpr
            (Ideal.subset_span (Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ (Set.mem_singleton _))))
        rw [this, map_zero]
      simpa [x, sub_eq_zero] using h0
    exact two_pow_kill_of_units_relations hk hM_pos hM_odd h2E hxN hxpN hxmN
  calc (Nat.card (RingAt N)).factorization 2 ≤ (k + 1) * N := hle_k1
    _ ≤ (k + 2) * N := Nat.mul_le_mul_right N (by omega)

-- ### Part 2: Case p = 3

/-- Determinant of multiplication by `F` in `AdjoinRoot (X^N - 1)` bounds `Nat.card (RingAt N)`. -/
private lemma card_ringAt_dvd_natAbs_det {N : ℕ} (hN : 0 < N) (F : ℤ[X])
    (hF : F ∈ powerRelations N)
    (hdet : LinearMap.det (Algebra.lmul ℤ (AdjoinRoot (X ^ N - 1 : ℤ[X])) (AdjoinRoot.mk _ F)) ≠ 0) :
    Nat.card (RingAt N) ∣
      (LinearMap.det (Algebra.lmul ℤ (AdjoinRoot (X ^ N - 1 : ℤ[X])) (AdjoinRoot.mk _ F))).natAbs := by
  classical
  have hmonic : (X ^ N - 1 : ℤ[X]).Monic := by
    simpa using Polynomial.monic_X_pow_sub_C (1 : ℤ) hN.ne'
  set A := AdjoinRoot (X ^ N - 1 : ℤ[X])
  let pb : PowerBasis ℤ A := AdjoinRoot.powerBasis' hmonic
  haveI : Module.Free ℤ A := Module.Free.of_basis pb.basis
  haveI : Module.Finite ℤ A := Module.Finite.of_basis pb.basis
  let L : A →ₗ[ℤ] A := Algebra.lmul ℤ A (AdjoinRoot.mk _ F)
  have hL_inj : Function.Injective L := by
    let M := LinearMap.toMatrix pb.basis pb.basis L
    have hMdet : M.det ≠ 0 := by
      have hdetL : LinearMap.det L ≠ 0 := hdet
      rwa [LinearMap.det_toMatrix]
    intro a b hab
    have h0 : L (a - b) = 0 := by rw [map_sub, hab, sub_self]
    have hv : M.mulVec (pb.basis.repr (a - b)) = 0 := by
      dsimp [M]
      rw [LinearMap.toMatrix_mulVec_repr, h0, map_zero]
      rfl
    have hmul := congrArg M.adjugate.mulVec hv
    rw [Matrix.mulVec_mulVec, Matrix.adjugate_mul, Matrix.mulVec_zero] at hmul
    have hzero : pb.basis.repr (a - b) = 0 := by
      ext i
      have hi := congrFun hmul i
      simp only [Matrix.smul_mulVec, Matrix.one_mulVec, Pi.smul_apply, smul_eq_mul,
        Pi.zero_apply] at hi
      exact (mul_eq_zero.mp hi).resolve_left hMdet
    exact sub_eq_zero.mp (pb.basis.repr.injective (by simpa using hzero))
  let e : A ≃ₗ[ℤ] LinearMap.range L := LinearEquiv.ofInjective L hL_inj
  have hcard_range : (LinearMap.det L).natAbs = Nat.card (A ⧸ LinearMap.range L) := by
    have hcomp : (LinearMap.range L).subtype ∘ₗ
        AddMonoidHom.toIntLinearMap (e.toAddEquiv : A →+ LinearMap.range L) = L := by
      ext a; rfl
    have h := Submodule.natAbs_det_equiv (LinearMap.range L) e.toAddEquiv
    rwa [hcomp] at h
  -- Surjective additive hom A ⧸ LinearMap.range L →+ RingAt N
  let π₁ : A →+* RingAt N := AdjoinRoot.lift (Int.castRingHom (RingAt N))
    (Ideal.Quotient.mk (powerRelations N) X) (by
      have h0 : Ideal.Quotient.mk (powerRelations N) (X ^ N - 1) = 0 :=
        Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (Set.mem_insert _ _))
      simpa [Polynomial.eval₂_sub, Polynomial.eval₂_X_pow, Polynomial.eval₂_one] using h0)
  have hπ₁_mk : ∀ g : ℤ[X], π₁ (AdjoinRoot.mk _ g) = Ideal.Quotient.mk (powerRelations N) g := by
    intro g
    rw [AdjoinRoot.lift_mk]
    induction g using Polynomial.induction_on' with
    | add p q hp hq => simp [Polynomial.eval₂_add, hp, hq]
    | monomial n a =>
      rw [← Polynomial.C_mul_X_pow_eq_monomial, Polynomial.eval₂_mul, Polynomial.eval₂_C,
        Polynomial.eval₂_X_pow, map_mul, map_pow]
      rfl
  have hπ₁_surj : Function.Surjective π₁ := by
    intro r
    obtain ⟨g, rfl⟩ := Ideal.Quotient.mk_surjective r
    exact ⟨AdjoinRoot.mk _ g, hπ₁_mk g⟩
  have hle_ker : (LinearMap.range L).toAddSubgroup ≤ π₁.toAddMonoidHom.ker := by
    rintro _ ⟨a, rfl⟩
    obtain ⟨g, rfl⟩ := AdjoinRoot.mk_surjective a
    change π₁ (AdjoinRoot.mk _ F * AdjoinRoot.mk _ g) = 0
    rw [map_mul, hπ₁_mk F, Ideal.Quotient.eq_zero_iff_mem.mpr hF, zero_mul]
  let π₂ : (A ⧸ LinearMap.range L) →+ RingAt N :=
    QuotientAddGroup.lift (LinearMap.range L).toAddSubgroup π₁.toAddMonoidHom hle_ker
  have hπ₂_surj : Function.Surjective π₂ := by
    intro r
    obtain ⟨a, rfl⟩ := hπ₁_surj r
    exact ⟨QuotientAddGroup.mk a, rfl⟩
  have hfin_dom : Finite (A ⧸ LinearMap.range L) := by
    have hpos : 0 < (LinearMap.det L).natAbs := Int.natAbs_pos.mpr hdet
    rw [hcard_range] at hpos
    exact Nat.finite_of_card_ne_zero hpos.ne'
  have hdvd : Nat.card (RingAt N) ∣ Nat.card (A ⧸ LinearMap.range L) := by
    have heq := Nat.card_congr (QuotientAddGroup.quotientKerEquivOfSurjective π₂ hπ₂_surj).toEquiv
    rw [← heq]
    have hmul := AddSubgroup.card_eq_card_quotient_mul_card_addSubgroup π₂.ker
    exact ⟨Nat.card π₂.ker, hmul⟩
  rwa [hcard_range]

/-- Determinant of left multiplication by `F` on `AdjoinRoot (X^N - 1)` equals `∏_{j < N} F(ζ^j)`. -/
private lemma det_lmul_eq_prod_eval {N : ℕ} (hN : 0 < N) {K : Type*} [Field K] [CharZero K]
    {ζ : K} (hζ : IsPrimitiveRoot ζ N) (F : ℤ[X]) :
    ((LinearMap.det (Algebra.lmul ℤ (AdjoinRoot (X ^ N - 1 : ℤ[X])) (AdjoinRoot.mk _ F)) : ℤ) : K) =
      ∏ j : Fin N, Polynomial.aeval (ζ ^ j.val) F := by
  have hmonic : (X ^ N - 1 : ℤ[X]).Monic := by
    simpa using Polynomial.monic_X_pow_sub_C (1 : ℤ) hN.ne'
  set A := AdjoinRoot (X ^ N - 1 : ℤ[X])
  let pb : PowerBasis ℤ A := AdjoinRoot.powerBasis' hmonic
  have hdim : pb.dim = N := by
    dsimp [pb]
    rw [AdjoinRoot.powerBasis'_dim]
    exact Polynomial.natDegree_X_pow_sub_C
  let L : A →ₗ[ℤ] A := Algebra.lmul ℤ A (AdjoinRoot.mk _ F)
  let M : Matrix (Fin pb.dim) (Fin pb.dim) ℤ := LinearMap.toMatrix pb.basis pb.basis L
  have hdetM : LinearMap.det L = M.det := (LinearMap.det_toMatrix pb.basis L).symm
  let eFin : Fin pb.dim ≃ Fin N := finCongr hdim
  let M' : Matrix (Fin N) (Fin N) ℤ := M.reindex eFin eFin
  have hdetM' : M'.det = M.det := Matrix.det_reindex_self eFin M
  rw [hdetM, ← hdetM']
  let MK : Matrix (Fin N) (Fin N) K := M'.map (Int.castRingHom K)
  have hmap_det : ((M'.det : ℤ) : K) = MK.det := by
    simpa [MK] using RingHom.map_det (Int.castRingHom K) M'
  rw [hmap_det]
  -- Vandermonde matrix V i j = (ζ^i)^j
  let v : Fin N → K := fun i => ζ ^ i.val
  let V : Matrix (Fin N) (Fin N) K := Matrix.vandermonde v
  have hV_mul : V * MK = Matrix.diagonal (fun i : Fin N => Polynomial.aeval (v i) F) * V := by
    ext i j
    rw [Matrix.mul_apply, Matrix.diagonal_mul]
    -- Show ∑ k, v i ^ k * MK k j = aeval (v i) F * v i ^ j
    let ev : A →+* K := AdjoinRoot.lift (Int.castRingHom K) (v i) (by
      have hpow : v i ^ N = 1 := by
        dsimp [v]; rw [← pow_mul, mul_comm, pow_mul, hζ.pow_eq_one, one_pow]
      simp [Polynomial.eval₂_sub, Polynomial.eval₂_X_pow, Polynomial.eval₂_one, hpow])
    have hev_mk : ∀ g : ℤ[X], ev (AdjoinRoot.mk _ g) = Polynomial.aeval (v i) g := by
      intro g
      rw [AdjoinRoot.lift_mk, Polynomial.aeval_def]
      rfl
    have hbasis_ev : ∀ r : Fin pb.dim, ev (pb.basis r) = v i ^ r.val := by
      intro r
      rw [pb.basis_eq_pow, map_pow]
      have hgen : pb.gen = AdjoinRoot.root (X ^ N - 1 : ℤ[X]) := AdjoinRoot.powerBasis'_gen hmonic
      rw [hgen, AdjoinRoot.lift_root]
    have hL_eq : L (pb.basis (eFin.symm j)) =
        ∑ k : Fin pb.dim, (M k (eFin.symm j)) • pb.basis k := by
      have h := (pb.basis.sum_repr (L (pb.basis (eFin.symm j)))).symm
      simpa [M, LinearMap.toMatrix_apply] using h
    have hev_L := congrArg ev hL_eq
    rw [map_sum] at hev_L
    have hlhs : ev (L (pb.basis (eFin.symm j))) = Polynomial.aeval (v i) F * v i ^ j.val := by
      change ev (AdjoinRoot.mk _ F * pb.basis (eFin.symm j)) = _
      rw [map_mul, hev_mk F, hbasis_ev (eFin.symm j)]
      simp [eFin]
    rw [hlhs] at hev_L
    change ∑ k : Fin N, V i k * MK k j = Polynomial.aeval (v i) F * V i j
    have hVij : V i j = v i ^ j.val := Matrix.vandermonde_apply v i j
    rw [hVij, hev_L]
    rw [← eFin.sum_comp (fun k : Fin N => V i k * MK k j)]
    refine Finset.sum_congr rfl fun k _ => ?_
    simp only [V, Matrix.vandermonde_apply, MK, M', Matrix.map_apply, Matrix.reindex_apply,
      Matrix.submatrix_apply, Equiv.symm_apply_apply,
      zsmul_eq_mul, map_mul, map_intCast, Int.coe_castRingHom, hbasis_ev k]
    simp only [eFin, finCongr_apply, Fin.val_cast]
    ring
  have hV_det_ne : V.det ≠ 0 := by
    rw [Matrix.det_vandermonde]
    refine Finset.prod_ne_zero_iff.mpr fun i _ => Finset.prod_ne_zero_iff.mpr fun j hj => ?_
    have hlt : i < j := Finset.mem_Ioi.mp hj
    exact sub_ne_zero.mpr (hζ.injOn_pow.ne (Finset.mem_coe.mpr (Finset.mem_range.mpr j.isLt))
      (Finset.mem_coe.mpr (Finset.mem_range.mpr i.isLt)) (by omega))
  have hdet_eq := congrArg Matrix.det hV_mul
  rw [Matrix.det_mul, Matrix.det_mul, Matrix.det_diagonal] at hdet_eq
  rw [mul_comm V.det MK.det] at hdet_eq
  exact mul_right_cancel₀ hV_det_ne hdet_eq

/-- Prime ideal valuation `v_P(x)` in a Dedekind domain `R`, as an `ℕ`. -/
private noncomputable def pval {R : Type*} [CommRing R] [IsDedekindDomain R]
    (P : Ideal R) (x : R) : ℕ :=
  Multiset.count P (UniqueFactorizationMonoid.normalizedFactors (Ideal.span {x}))

private lemma pval_ge_iff {R : Type*} [CommRing R] [IsDedekindDomain R]
    {P : Ideal R} (hP : P.IsPrime) (hPne : P ≠ 0) {x : R} (hx : x ≠ 0) (n : ℕ) :
    n ≤ pval P x ↔ x ∈ P ^ n := by
  have hI_ne : Ideal.span {x} ≠ 0 := by
    rwa [ne_eq, Ideal.zero_eq_bot, Ideal.span_singleton_eq_bot]
  have hP_irred : Irreducible P := (Ideal.prime_of_isPrime hPne hP).irreducible
  have hdvd_iff : P ^ n ∣ Ideal.span {x} ↔ n ≤ pval P x := by
    have hnorm : normalize P = P := by simp
    have hpow := UniqueFactorizationMonoid.dvd_iff_normalizedFactors_le_normalizedFactors
      (pow_ne_zero n hPne) hI_ne
    rw [hpow]
    have hnf_pow : UniqueFactorizationMonoid.normalizedFactors (P ^ n) =
        Multiset.replicate n P := by
      rw [UniqueFactorizationMonoid.normalizedFactors_pow,
        UniqueFactorizationMonoid.normalizedFactors_irreducible hP_irred, hnorm,
        Multiset.nsmul_singleton]
    rw [hnf_pow]
    constructor
    · intro h
      have hP := Multiset.le_iff_count.mp h P
      simpa [pval] using hP
    · intro h
      rw [Multiset.le_iff_count]
      intro q
      by_cases hq : q = P
      · subst hq; simpa [pval] using h
      · simp [Multiset.count_replicate, Ne.symm hq]
  rw [← hdvd_iff, Ideal.dvd_iff_le, Ideal.span_singleton_le_iff_mem]

private lemma pval_mul {R : Type*} [CommRing R] [IsDedekindDomain R]
    {P : Ideal R} {x y : R} (hx : x ≠ 0) (hy : y ≠ 0) :
    pval P (x * y) = pval P x + pval P y := by
  have hxI : Ideal.span {x} ≠ 0 := by rwa [ne_eq, Ideal.zero_eq_bot, Ideal.span_singleton_eq_bot]
  have hyI : Ideal.span {y} ≠ 0 := by rwa [ne_eq, Ideal.zero_eq_bot, Ideal.span_singleton_eq_bot]
  unfold pval
  rw [← Ideal.span_singleton_mul_span_singleton,
    UniqueFactorizationMonoid.normalizedFactors_mul hxI hyI, Multiset.count_add]

private lemma pval_pow {R : Type*} [CommRing R] [IsDedekindDomain R]
    {P : Ideal R} {x : R} (hx : x ≠ 0) (n : ℕ) :
    pval P (x ^ n) = n * pval P x := by
  induction n with
  | zero =>
    unfold pval
    simp [Ideal.span_singleton_one, ← Ideal.one_eq_top]
  | succ n ih =>
    rw [pow_succ, pval_mul (pow_ne_zero n hx) hx, ih]
    ring

private lemma pval_prod {R : Type*} [CommRing R] [IsDedekindDomain R]
    {P : Ideal R} {ι : Type*} (s : Finset ι) (f : ι → R) (hf : ∀ i ∈ s, f i ≠ 0) :
    pval P (∏ i ∈ s, f i) = ∑ i ∈ s, pval P (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    unfold pval
    simp [Ideal.span_singleton_one, ← Ideal.one_eq_top]
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.sum_insert ha]
    have ha0 : f a ≠ 0 := hf a (Finset.mem_insert_self a s)
    have hs0 : ∀ i ∈ s, f i ≠ 0 := fun i hi => hf i (Finset.mem_insert_of_mem hi)
    rw [pval_mul ha0 (Finset.prod_ne_zero_iff.mpr hs0), ih hs0]

private lemma pval_eq_zero_of_not_mem {R : Type*} [CommRing R] [IsDedekindDomain R]
    {P : Ideal R} (hP : P.IsPrime) (hPne : P ≠ 0) {x : R} (hx : x ∉ P) :
    pval P x = 0 := by
  have hx0 : x ≠ 0 := fun h0 => hx (h0 ▸ P.zero_mem)
  by_contra hne
  have h1 : 1 ≤ pval P x := Nat.pos_of_ne_zero hne
  have hmem := (pval_ge_iff hP hPne hx0 1).mp h1
  rw [pow_one] at hmem
  exact hx hmem

private lemma pval_pos_of_mem {R : Type*} [CommRing R] [IsDedekindDomain R]
    {P : Ideal R} (hP : P.IsPrime) (hPne : P ≠ 0) {x : R} (hx0 : x ≠ 0) (hx : x ∈ P) :
    1 ≤ pval P x :=
  (pval_ge_iff hP hPne hx0 1).mpr (by rwa [pow_one])

private lemma pval_neg {R : Type*} [CommRing R] [IsDedekindDomain R]
    {P : Ideal R} (x : R) : pval P (-x) = pval P x := by
  unfold pval
  rw [Ideal.span_singleton_neg]

private lemma pval_add_ge_min {R : Type*} [CommRing R] [IsDedekindDomain R]
    {P : Ideal R} (hP : P.IsPrime) (hPne : P ≠ 0) {x y : R}
    (hx : x ≠ 0) (hy : y ≠ 0) (hxy : x + y ≠ 0) :
    min (pval P x) (pval P y) ≤ pval P (x + y) := by
  rw [pval_ge_iff hP hPne hxy]
  exact Ideal.add_mem _
    ((pval_ge_iff hP hPne hx _).mp (min_le_left _ _))
    ((pval_ge_iff hP hPne hy _).mp (min_le_right _ _))

private lemma pval_add_eq_of_lt {R : Type*} [CommRing R] [IsDedekindDomain R]
    {P : Ideal R} (hP : P.IsPrime) (hPne : P ≠ 0) {x y : R}
    (hx : x ≠ 0) (hy : y ≠ 0) (hlt : pval P x < pval P y) :
    x + y ≠ 0 ∧ pval P (x + y) = pval P x := by
  have hxy : x + y ≠ 0 := by
    intro h0
    have hyx : y = -x := eq_neg_of_add_eq_zero_right h0
    rw [hyx, pval_neg] at hlt
    omega
  refine ⟨hxy, le_antisymm ?_ ?_⟩
  · by_contra hgt
    push_neg at hgt
    have hmem_xy : x + y ∈ P ^ (pval P x + 1) := (pval_ge_iff hP hPne hxy _).mp hgt
    have hmem_y : y ∈ P ^ (pval P x + 1) := (pval_ge_iff hP hPne hy _).mp hlt
    have hmem_x : x ∈ P ^ (pval P x + 1) := by
      have hx_eq : x = (x + y) - y := by ring
      have hsub := Ideal.sub_mem (P ^ (pval P x + 1)) hmem_xy hmem_y
      rwa [← hx_eq] at hsub
    have hle := (pval_ge_iff hP hPne hx _).mpr hmem_x
    omega
  · have h := pval_add_ge_min hP hPne hx hy hxy
    omega

private lemma pval_add_eq_left_of_mem_pow {R : Type*} [CommRing R] [IsDedekindDomain R]
    {P : Ideal R} (hP : P.IsPrime) (hPne : P ≠ 0) {x y : R}
    (hx : x ≠ 0) (hy : y ∈ P ^ (pval P x + 1)) :
    x + y ≠ 0 ∧ pval P (x + y) = pval P x := by
  by_cases hy0 : y = 0
  · subst hy0; simp [hx]
  · exact pval_add_eq_of_lt hP hPne hx hy0 ((pval_ge_iff hP hPne hy0 _).mpr hy)

private lemma one_add_pow_three_pow_mod_nine {R : Type*} [CommRing R] (x : R) :
    ∀ r : ℕ, 1 ≤ r →
      ∃ g : R, (1 + x) ^ (3 ^ r) =
        1 + 3 * x ^ (3 ^ (r - 1)) + 3 * x ^ (2 * 3 ^ (r - 1)) + x ^ (3 ^ r) + 9 * g := by
  intro r hr
  induction r with
  | zero => omega
  | succ r ih =>
    by_cases hr0 : r = 0
    · subst hr0
      refine ⟨0, ?_⟩
      ring
    · obtain ⟨g, hg⟩ := ih (by omega)
      set y := x ^ (3 ^ r)
      set h := x ^ (3 ^ (r - 1)) + x ^ (2 * 3 ^ (r - 1)) + 3 * g
      have hprev : (1 + x) ^ (3 ^ r) = (1 + y) + 3 * h := by
        rw [hg]; dsimp [y, h]; ring
      have hpow : (1 + x) ^ (3 ^ (r + 1)) = ((1 + y) + 3 * h) ^ 3 := by
        rw [pow_succ, pow_mul, hprev]
      refine ⟨(1 + y) ^ 2 * h + 3 * (1 + y) * h ^ 2 + 3 * h ^ 3, ?_⟩
      rw [hpow]
      have hy2 : y ^ 2 = x ^ (2 * 3 ^ r) := by
        dsimp [y]; rw [← pow_mul, mul_comm]
      have hy3 : y ^ 3 = x ^ (3 ^ (r + 1)) := by
        dsimp [y]; rw [← pow_mul, ← pow_succ]
      simp only [Nat.add_sub_cancel]
      rw [← hy2, ← hy3]
      ring

private lemma pval_pow_three_sub_one {R : Type*} [CommRing R] [IsDedekindDomain R]
    {P : Ideal R} (hP : P.IsPrime) (hPne : P ≠ 0) (h3ne : (3 : R) ≠ 0) (h3mem : (3 : R) ∈ P)
    {u : R} (hu_ne : u - 1 ≠ 0) (hge : pval P 3 ≤ pval P (u - 1)) :
    u ^ 3 - 1 ≠ 0 ∧ pval P (u ^ 3 - 1) = pval P (u - 1) + pval P 3 := by
  set y := u - 1
  have hu : u = 1 + y := by dsimp [y]; ring
  have hexp : u ^ 3 - 1 = 3 * y + (3 * y ^ 2 + y ^ 3) := by rw [hu]; ring
  have h3y_ne : 3 * y ≠ 0 := mul_ne_zero h3ne hu_ne
  have h3y_val : pval P (3 * y) = pval P 3 + pval P y := pval_mul h3ne hu_ne
  have he_pos : 1 ≤ pval P 3 := pval_pos_of_mem hP hPne h3ne h3mem
  have htail_mem : 3 * y ^ 2 + y ^ 3 ∈ P ^ (pval P (3 * y) + 1) := by
    have h1 : 3 * y ^ 2 ∈ P ^ (pval P (3 * y) + 1) := by
      rw [← pval_ge_iff hP hPne (mul_ne_zero h3ne (pow_ne_zero 2 hu_ne)),
        pval_mul h3ne (pow_ne_zero 2 hu_ne), pval_pow hu_ne 2, h3y_val]
      omega
    have h2 : y ^ 3 ∈ P ^ (pval P (3 * y) + 1) := by
      rw [← pval_ge_iff hP hPne (pow_ne_zero 3 hu_ne), pval_pow hu_ne 3, h3y_val]
      omega
    exact Ideal.add_mem _ h1 h2
  have hres := pval_add_eq_left_of_mem_pow hP hPne h3y_ne htail_mem
  rw [← hexp, h3y_val] at hres
  exact ⟨hres.1, by rw [hres.2]; ring⟩

private lemma pval_pow_three_pow_sub_one {R : Type*} [CommRing R] [IsDedekindDomain R]
    {P : Ideal R} (hP : P.IsPrime) (hPne : P ≠ 0) (h3ne : (3 : R) ≠ 0) (h3mem : (3 : R) ∈ P)
    {u : R} (hu_ne : u - 1 ≠ 0) (hge : pval P 3 ≤ pval P (u - 1)) :
    ∀ s : ℕ, u ^ (3 ^ s) - 1 ≠ 0 ∧ pval P (u ^ (3 ^ s) - 1) = pval P (u - 1) + s * pval P 3 := by
  intro s
  induction s with
  | zero => simp [hu_ne]
  | succ s ih =>
    obtain ⟨hne, hval⟩ := ih
    have hstep := pval_pow_three_sub_one hP hPne h3ne h3mem hne (by omega)
    rw [← pow_mul, ← pow_succ] at hstep
    refine ⟨hstep.1, ?_⟩
    rw [hstep.2, hval]
    ring

private lemma isIntegral_of_pow_one {K : Type*} [Field K] {x : K} {n : ℕ}
    (hn : n ≠ 0) (hx : x ^ n = 1) : IsIntegral ℤ x :=
  ⟨X ^ n - 1, by simpa using Polynomial.monic_X_pow_sub_C (1 : ℤ) hn, by simp [hx]⟩

private lemma ok_ext {K : Type*} [Field K] [NumberField K] {x y : 𝓞 K}
    (h : algebraMap (𝓞 K) K x = algebraMap (𝓞 K) K y) : x = y :=
  Subtype.ext h

/-- Discriminant of a cyclotomic power basis divides `M ^ finrank` in `ℤ`. -/
private lemma cyclotomic_discr_dvd_pow {M : ℕ} [NeZero M] (hM : 0 < M)
    {K₀ : Type*} [Field K₀] [NumberField K₀]
    {z₀ : 𝓞 K₀} (hζ₀ : IsPrimitiveRoot (z₀ : K₀) M)
    [IsCyclotomicExtension {M} ℚ K₀]
    (D : ℤ)
    (hD_rat : (D : ℚ) = Algebra.discr ℚ (hζ₀.powerBasis ℚ).basis) :
    D ∣ (M : ℤ) ^ Module.finrank ℚ K₀ := by
  classical
  haveI : NeZero (M : ℚ) := ⟨Nat.cast_ne_zero.mpr hM.ne'⟩
  let pb₀ : PowerBasis ℚ K₀ := hζ₀.powerBasis ℚ
  have hpb_gen : pb₀.gen = (z₀ : K₀) := IsPrimitiveRoot.powerBasis_gen ℚ hζ₀
  have hfin : Module.finrank ℚ K₀ = pb₀.dim := pb₀.finrank
  rw [hfin]
  have hz₀M : (z₀ : K₀) ^ M = 1 := hζ₀.pow_eq_one
  have hmin_int : IsIntegral ℤ (z₀ : K₀) := z₀.2
  have hdvd_poly : minpoly ℤ (z₀ : K₀) ∣ (X ^ M - 1 : ℤ[X]) := by
    apply minpoly.isIntegrallyClosed_dvd hmin_int
    rw [map_sub, map_pow, Polynomial.aeval_X, map_one]
    exact sub_eq_zero.mpr hz₀M
  obtain ⟨Q, hQ⟩ := hdvd_poly
  have hderiv := congrArg Polynomial.derivative hQ
  rw [Polynomial.derivative_sub, Polynomial.derivative_X_pow, Polynomial.derivative_one,
    sub_zero, Polynomial.derivative_mul] at hderiv
  have heval := congrArg (Polynomial.aeval (z₀ : K₀)) hderiv
  simp only [map_mul, map_add, map_natCast, map_pow, Polynomial.aeval_X,
    minpoly.aeval, zero_mul, add_zero] at heval
  have hmin_eq : (minpoly ℤ (z₀ : K₀)).map (Int.castRingHom ℚ) = minpoly ℚ pb₀.gen := by
    rw [hpb_gen]
    exact (minpoly.isIntegrallyClosed_eq_field_fractions' ℚ hmin_int).symm
  have hderiv_map : Polynomial.aeval pb₀.gen (Polynomial.derivative (minpoly ℚ pb₀.gen)) =
      Polynomial.aeval (z₀ : K₀) (Polynomial.derivative (minpoly ℤ (z₀ : K₀))) := by
    rw [← hmin_eq, hpb_gen, Polynomial.derivative_map]
    exact Polynomial.aeval_map_algebraMap ℚ (z₀ : K₀) (Polynomial.derivative (minpoly ℤ (z₀ : K₀)))
  have hnorm_eq := congrArg (Algebra.norm ℚ) heval
  simp only [map_mul] at hnorm_eq
  have hnorm_M : Algebra.norm ℚ ((M : K₀)) = (M : ℚ) ^ pb₀.dim := by
    rw [← hfin]
    simpa using Algebra.norm_algebraMap (R := ℚ) (S := K₀) (M : ℚ)
  have hnorm_Q_int : IsIntegral ℤ (Algebra.norm ℚ (Polynomial.aeval (z₀ : K₀) Q)) := by
    apply Algebra.isIntegral_norm ℚ
    have : Polynomial.aeval (z₀ : K₀) Q = ((Polynomial.aeval z₀ Q : 𝓞 K₀) : K₀) :=
      Polynomial.aeval_algebraMap_apply K₀ z₀ Q
    rw [this]
    exact (Polynomial.aeval z₀ Q).2
  obtain ⟨q_int, hq_int⟩ := IsIntegrallyClosed.isIntegral_iff.mp hnorm_Q_int
  have hdiscr := Algebra.discr_powerBasis_eq_norm ℚ pb₀
  rw [← hD_rat, hderiv_map] at hdiscr
  have hnorm_z_pm : Algebra.norm ℚ ((z₀ : K₀) ^ (M - 1)) = 1 ∨
      Algebra.norm ℚ ((z₀ : K₀) ^ (M - 1)) = -1 := by
    have hsq : (Algebra.norm ℚ ((z₀ : K₀) ^ (M - 1))) ^ M = 1 := by
      rw [← map_pow, ← pow_mul, mul_comm, pow_mul, hz₀M, one_pow, map_one]
    have hq_int' : IsIntegral ℤ (Algebra.norm ℚ ((z₀ : K₀) ^ (M - 1))) :=
      Algebra.isIntegral_norm ℚ (hmin_int.pow _)
    obtain ⟨r, hr⟩ := IsIntegrallyClosed.isIntegral_iff.mp hq_int'
    have hrM : r ^ M = 1 := by
      have : algebraMap ℤ ℚ (r ^ M) = 1 := by rw [map_pow, hr, hsq]
      exact Int.cast_injective (α := ℚ) (this.trans (Int.cast_one (R := ℚ)).symm)
    have hr_unit : IsUnit r := isUnit_of_pow_one hM hrM
    rcases Int.isUnit_iff.mp hr_unit with rfl | rfl
    · left; simpa using hr.symm
    · right; simpa using hr.symm
  set sgn : ℤ := (-1) ^ (Module.finrank ℚ K₀ * (Module.finrank ℚ K₀ - 1) / 2)
  have hsgn_sq : (sgn : ℚ) * (sgn : ℚ) = 1 := by
    dsimp [sgn]; push_cast; rw [← mul_pow]; norm_num
  rcases hnorm_z_pm with hz1 | hzm1
  · refine ⟨sgn * q_int, ?_⟩
    have hq : ((D * (sgn * q_int) : ℤ) : ℚ) = (((M : ℤ) ^ pb₀.dim : ℤ) : ℚ) := by
      push_cast
      calc (D : ℚ) * ((sgn : ℚ) * (q_int : ℚ))
          = ((sgn : ℚ) * (sgn : ℚ)) *
            (Algebra.norm ℚ (Polynomial.aeval (z₀ : K₀) (Polynomial.derivative (minpoly ℤ (z₀ : K₀)))) *
              Algebra.norm ℚ (Polynomial.aeval (z₀ : K₀) Q)) := by
              rw [hdiscr, ← hq_int]; dsimp [sgn]; push_cast; ring
        _ = Algebra.norm ℚ (M : K₀) * Algebra.norm ℚ ((z₀ : K₀) ^ (M - 1)) := by
              rw [hsgn_sq, one_mul, ← hnorm_eq]
        _ = (M : ℚ) ^ pb₀.dim := by rw [hnorm_M, hz1, mul_one]
    exact (by exact_mod_cast hq : D * (sgn * q_int) = (M : ℤ) ^ pb₀.dim).symm
  · refine ⟨-(sgn * q_int), ?_⟩
    have hq : ((D * -(sgn * q_int) : ℤ) : ℚ) = (((M : ℤ) ^ pb₀.dim : ℤ) : ℚ) := by
      push_cast
      calc (D : ℚ) * -((sgn : ℚ) * (q_int : ℚ))
          = -(((sgn : ℚ) * (sgn : ℚ)) *
            (Algebra.norm ℚ (Polynomial.aeval (z₀ : K₀) (Polynomial.derivative (minpoly ℤ (z₀ : K₀)))) *
              Algebra.norm ℚ (Polynomial.aeval (z₀ : K₀) Q))) := by
              rw [hdiscr, ← hq_int]; dsimp [sgn]; push_cast; ring
        _ = -(Algebra.norm ℚ (M : K₀) * Algebra.norm ℚ ((z₀ : K₀) ^ (M - 1))) := by
              rw [hsgn_sq, one_mul, ← hnorm_eq]
        _ = (M : ℚ) ^ pb₀.dim := by rw [hnorm_M, hzm1]; ring
    exact (by exact_mod_cast hq : D * -(sgn * q_int) = (M : ℤ) ^ pb₀.dim).symm

private lemma trace_matrix_conductor {K₀ : Type*} [Field K₀] [NumberField K₀]
    {z₀ : 𝓞 K₀} (pb₀ : PowerBasis ℚ K₀) (hpb_gen : pb₀.gen = (z₀ : K₀))
    (T_int : Matrix (Fin pb₀.dim) (Fin pb₀.dim) ℤ)
    (hT_map : T_int.map (Int.castRingHom ℚ) = Algebra.traceMatrix ℚ pb₀.basis)
    (x : 𝓞 K₀) :
    (T_int.det : 𝓞 K₀) * x ∈ Algebra.adjoin ℤ ({z₀} : Set (𝓞 K₀)) := by
  let D : ℤ := T_int.det
  let v : Fin pb₀.dim → ℚ := fun i => pb₀.basis.repr (x : K₀) i
  have hv_sum : (x : K₀) = ∑ i : Fin pb₀.dim, v i • pb₀.basis i :=
    (pb₀.basis.sum_repr (x : K₀)).symm
  let w_int : Fin pb₀.dim → ℤ := fun j => Algebra.intTrace ℤ (𝓞 K₀) (z₀ ^ j.val * x)
  have hTw : (Algebra.traceMatrix ℚ pb₀.basis).mulVec v = fun j => (w_int j : ℚ) := by
    ext j
    rw [Matrix.mulVec, dotProduct]
    have h1 : Algebra.trace ℚ K₀ ((algebraMap (𝓞 K₀) K₀ (z₀ ^ j.val)) * (x : K₀)) =
        ∑ i : Fin pb₀.dim, Algebra.trace ℚ K₀ (pb₀.basis j * pb₀.basis i) * v i := by
      conv_lhs => rw [hv_sum, Finset.mul_sum, map_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [pb₀.basis_eq_pow, pb₀.basis_eq_pow, hpb_gen, map_pow]
      have hcomm : (z₀ : K₀) ^ j.val * (v i • (z₀ : K₀) ^ i.val) =
          v i • ((z₀ : K₀) ^ j.val * (z₀ : K₀) ^ i.val) := by
        rw [Rat.smul_def, Rat.smul_def]; ring
      change Algebra.trace ℚ K₀ ((z₀ : K₀) ^ j.val * (v i • (z₀ : K₀) ^ i.val)) = _
      rw [hcomm, map_smul, smul_eq_mul, mul_comm (v i)]
    have h2 : ((w_int j : ℤ) : ℚ) = Algebra.trace ℚ K₀ ((algebraMap (𝓞 K₀) K₀ (z₀ ^ j.val)) * (x : K₀)) := by
      dsimp [w_int]
      have hcast := Algebra.algebraMap_intTrace (A := ℤ) (B := 𝓞 K₀) (K := ℚ) (L := K₀)
        (z₀ ^ j.val * x)
      simpa [map_mul] using hcast
    rw [h2, h1]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp [Algebra.traceMatrix_apply, Algebra.traceForm_apply]
  let c_int : Fin pb₀.dim → ℤ := T_int.adjugate.mulVec w_int
  have hDv : ∀ i : Fin pb₀.dim, (D : ℚ) * v i = (c_int i : ℚ) := by
    intro i
    have hmul := congrArg (T_int.adjugate.map (Int.castRingHom ℚ)).mulVec hTw
    have hprod : (T_int.adjugate.map (Int.castRingHom ℚ)) * (T_int.map (Int.castRingHom ℚ)) =
        Matrix.diagonal (fun _ => (D : ℚ)) := by
      rw [← Matrix.map_mul (f := Int.castRingHom ℚ), Matrix.adjugate_mul]
      ext a b
      simp only [Matrix.map_apply, Matrix.diagonal_apply, Int.coe_castRingHom]
      have hsmul : (T_int.det • (1 : Matrix (Fin pb₀.dim) (Fin pb₀.dim) ℤ)) a b =
          if a = b then D else 0 := by
        simp [D, Matrix.one_apply]
      rw [hsmul]
      split_ifs <;> simp
    rw [Matrix.mulVec_mulVec, ← hT_map, hprod] at hmul
    have hi := congrFun hmul i
    rw [Matrix.mulVec_diagonal] at hi
    have hrhs : ((T_int.adjugate.map (Int.castRingHom ℚ)).mulVec fun j => (w_int j : ℚ)) i =
        (c_int i : ℚ) := by
      dsimp [c_int]
      simp [Matrix.mulVec, dotProduct]
    rw [hrhs] at hi
    exact hi
  have hx_eq : (D : 𝓞 K₀) * x = ∑ i : Fin pb₀.dim, (c_int i : 𝓞 K₀) * z₀ ^ i.val := by
    apply ok_ext
    simp only [map_mul, map_sum, map_pow, map_intCast]
    change (D : K₀) * (x : K₀) = ∑ i : Fin pb₀.dim, (c_int i : K₀) * (z₀ : K₀) ^ i.val
    rw [hv_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [pb₀.basis_eq_pow, hpb_gen]
    have hsmul : (v i • ((z₀ : K₀) ^ i.val)) = ((v i : ℚ) : K₀) * (z₀ : K₀) ^ i.val :=
      Rat.smul_def (v i) _
    rw [hsmul, ← mul_assoc]
    have hdi' : (D : K₀) * ((v i : ℚ) : K₀) = (c_int i : K₀) := by
      have h := congrArg (Rat.cast (K := K₀)) (hDv i)
      simpa using h
    rw [hdi']
  rw [hx_eq]
  refine Subalgebra.sum_mem _ fun i _ => Subalgebra.mul_mem _ (Subalgebra.intCast_mem _ _) ?_
  exact Subalgebra.pow_mem (Algebra.adjoin ℤ ({z₀} : Set (𝓞 K₀)))
    (Algebra.subset_adjoin (Set.mem_singleton z₀)) i.val

/-- In a cyclotomic field `K₀` of order `M` with `3 ∤ M`, there exists `D : ℤ` with `3 ∤ D`
such that `D * x ∈ Algebra.adjoin ℤ {z₀}` for every `x : 𝓞 K₀`. -/
private lemma cyclotomic_conductor_coprime_three {M : ℕ} [NeZero M] (hM : 0 < M) (h3M : ¬ 3 ∣ M)
    {K₀ : Type*} [Field K₀] [NumberField K₀]
    {z₀ : 𝓞 K₀} (hζ₀ : IsPrimitiveRoot (z₀ : K₀) M)
    [IsCyclotomicExtension {M} ℚ K₀] :
    ∃ D : ℤ, ¬ (3 : ℤ) ∣ D ∧ ∀ x : 𝓞 K₀, (D : 𝓞 K₀) * x ∈ Algebra.adjoin ℤ ({z₀} : Set (𝓞 K₀)) := by
  classical
  haveI : NeZero (M : ℚ) := ⟨Nat.cast_ne_zero.mpr hM.ne'⟩
  let pb₀ : PowerBasis ℚ K₀ := hζ₀.powerBasis ℚ
  have hpb_gen : pb₀.gen = (z₀ : K₀) := IsPrimitiveRoot.powerBasis_gen ℚ hζ₀
  let T_int : Matrix (Fin pb₀.dim) (Fin pb₀.dim) ℤ := fun i j =>
    Algebra.intTrace ℤ (𝓞 K₀) (z₀ ^ i.val * z₀ ^ j.val)
  have hT_map : T_int.map (Int.castRingHom ℚ) = Algebra.traceMatrix ℚ pb₀.basis := by
    ext i j
    change ((Algebra.intTrace ℤ (𝓞 K₀) (z₀ ^ i.val * z₀ ^ j.val) : ℤ) : ℚ) =
      Algebra.trace ℚ K₀ (pb₀.basis i * pb₀.basis j)
    rw [pb₀.basis_eq_pow, pb₀.basis_eq_pow, hpb_gen]
    have hcast := Algebra.algebraMap_intTrace (A := ℤ) (B := 𝓞 K₀) (K := ℚ) (L := K₀)
      (z₀ ^ i.val * z₀ ^ j.val)
    simpa [map_mul, map_pow] using hcast
  let D : ℤ := T_int.det
  have hD_rat : (D : ℚ) = Algebra.discr ℚ pb₀.basis := by
    rw [Algebra.discr_def, ← hT_map]
    simpa [D] using RingHom.map_det (Int.castRingHom ℚ) T_int
  have hD_dvd : D ∣ (M : ℤ) ^ Module.finrank ℚ K₀ := cyclotomic_discr_dvd_pow hM hζ₀ D hD_rat
  have h3D : ¬ (3 : ℤ) ∣ D := by
    intro h3
    have h3pow : (3 : ℤ) ∣ (M : ℤ) ^ Module.finrank ℚ K₀ := h3.trans hD_dvd
    have h3nat : 3 ∣ M ^ Module.finrank ℚ K₀ := by exact_mod_cast h3pow
    exact h3M (Nat.prime_three.dvd_of_dvd_pow h3nat)
  exact ⟨D, h3D, fun x => trace_matrix_conductor pb₀ hpb_gen T_int hT_map x⟩

/-- `3` is unramified in `CyclotomicField M ℚ` when `3 ∤ M`: `pval P₀ 3 = 1` for every prime `P₀ ∣ 3`. -/
private lemma cyclotomic_pval_three_eq_one {M : ℕ} [NeZero M] (hM : 0 < M) (h3M : ¬ 3 ∣ M)
    {P₀ : Ideal (𝓞 (CyclotomicField M ℚ))} (hP₀ : P₀.IsPrime) (h3mem : (3 : 𝓞 (CyclotomicField M ℚ)) ∈ P₀) :
    pval P₀ (3 : 𝓞 (CyclotomicField M ℚ)) = 1 := by
  classical
  haveI : NeZero (M : ℚ) := ⟨Nat.cast_ne_zero.mpr hM.ne'⟩
  haveI : IsCyclotomicExtension {M} ℚ (CyclotomicField M ℚ) :=
    CyclotomicField.isCyclotomicExtension M ℚ
  let K₀ := CyclotomicField M ℚ
  have h3ne : (3 : 𝓞 K₀) ≠ 0 := by norm_num
  have hP₀ne : P₀ ≠ 0 := fun h0 => h3ne (by simpa [h0] using h3mem)
  have hge1 : 1 ≤ pval P₀ (3 : 𝓞 K₀) := pval_pos_of_mem hP₀ hP₀ne h3ne h3mem
  by_contra hne1
  have hge2 : 2 ≤ pval P₀ (3 : 𝓞 K₀) := by omega
  -- Construct z ∈ 𝓞 K₀ with z ∉ (3) and z ^ 2 ∈ (3)
  have hP₀_irred : Irreducible P₀ := (Ideal.prime_of_isPrime hP₀ne hP₀).irreducible
  have h3_dvd : P₀ ^ 2 ∣ Ideal.span {(3 : 𝓞 K₀)} := by
    rw [Ideal.dvd_iff_le, Ideal.span_singleton_le_iff_mem]
    exact (pval_ge_iff hP₀ hP₀ne h3ne 2).mp hge2
  obtain ⟨J, hJ⟩ := h3_dvd
  -- Take z ∈ (P₀ * J) \ Ideal.span {3}
  have hlt : Ideal.span {(3 : 𝓞 K₀)} < P₀ * J := by
    rw [hJ, pow_two, mul_assoc]
    have hne : P₀ * (P₀ * J) ≠ P₀ * J := by
      intro heq
      have hJne : P₀ * J ≠ 0 := by
        intro h0
        have : Ideal.span {(3 : 𝓞 K₀)} = 0 := by rw [hJ, pow_two, mul_assoc, h0, mul_zero]
        exact h3ne (Ideal.span_singleton_eq_bot.mp this)
      have hP1 : P₀ = 1 := mul_right_cancel₀ hJne (by simpa using heq)
      rw [Ideal.one_eq_top] at hP1
      exact hP₀.ne_top hP1
    exact lt_of_le_of_ne Ideal.mul_le_right hne
  obtain ⟨z, hzPJ, hz_not3⟩ := SetLike.exists_of_lt hlt
  have hz2_mem3 : z ^ 2 ∈ Ideal.span {(3 : 𝓞 K₀)} := by
    rw [hJ, pow_two]
    have h1 : z * z ∈ (P₀ * J) * (P₀ * J) := Ideal.mul_mem_mul hzPJ hzPJ
    have hle : (P₀ * J) * (P₀ * J) ≤ P₀ * P₀ * J := by
      calc (P₀ * J) * (P₀ * J) = (P₀ * P₀ * J) * J := by ring
        _ ≤ P₀ * P₀ * J := Ideal.mul_le_left
    simpa [pow_two] using hle h1
  -- Use conductor D with 3 ∤ D
  let hζ₀ := IsCyclotomicExtension.zeta_spec M ℚ K₀
  let z₀ : 𝓞 K₀ := ⟨IsCyclotomicExtension.zeta M ℚ K₀,
    isIntegral_of_pow_one hM.ne' hζ₀.pow_eq_one⟩
  obtain ⟨D, h3D, hcond⟩ := cyclotomic_conductor_coprime_three hM h3M (z₀ := z₀) hζ₀
  set R₀ := Algebra.adjoin ℤ ({z₀} : Set (𝓞 K₀))
  have hw_mem : (D : 𝓞 K₀) * z ∈ R₀ := hcond z
  obtain ⟨q, hq⟩ := Ideal.mem_span_singleton.mp hz2_mem3
  have hDq_mem : (D : 𝓞 K₀) * q ∈ R₀ := hcond q
  -- Write D * z = aeval z₀ f and D * q = aeval z₀ g for f, g : ℤ[X]
  have hR₀_range : ∀ y ∈ R₀, ∃ f : ℤ[X], Polynomial.aeval z₀ f = y := by
    intro y hy
    dsimp only [R₀] at hy
    rw [Algebra.adjoin_singleton_eq_range_aeval] at hy
    exact hy
  obtain ⟨f, hf⟩ := hR₀_range _ hw_mem
  obtain ⟨g, hg⟩ := hR₀_range _ hDq_mem
  -- In 𝓞 K₀: (aeval z₀ f)^2 = D^2 * z^2 = 3 * D * (D * q) = aeval z₀ (3 * C D * g)
  have hsq_eq : Polynomial.aeval (z₀ : K₀) (f ^ 2 - 3 * C D * g) = 0 := by
    have h1 : Polynomial.aeval z₀ (f ^ 2 - 3 * C D * g) = 0 := by
      simp only [map_sub, map_pow, map_mul, map_ofNat, Polynomial.aeval_C, hf, hg]
      have hz2 : z ^ 2 = 3 * q := hq
      calc ((D : 𝓞 K₀) * z) ^ 2 - 3 * (D : 𝓞 K₀) * ((D : 𝓞 K₀) * q)
          = (D : 𝓞 K₀) ^ 2 * z ^ 2 - 3 * (D : 𝓞 K₀) ^ 2 * q := by ring
        _ = (D : 𝓞 K₀) ^ 2 * (3 * q) - 3 * (D : 𝓞 K₀) ^ 2 * q := by rw [hz2]
        _ = 0 := by ring
    have h2 : Polynomial.aeval (z₀ : K₀) (f ^ 2 - 3 * C D * g) =
        ((Polynomial.aeval z₀ (f ^ 2 - 3 * C D * g) : 𝓞 K₀) : K₀) :=
      Polynomial.aeval_algebraMap_apply (A := 𝓞 K₀) (B := K₀) z₀ (f ^ 2 - 3 * C D * g)
    rw [h2, h1]
    rfl
  -- So minpoly ℤ (z₀ : K₀) divides f^2 - 3 * C D * g in ℤ[X]
  have hdvd_sq : minpoly ℤ (z₀ : K₀) ∣ f ^ 2 - 3 * C D * g :=
    minpoly.isIntegrallyClosed_dvd z₀.2 hsq_eq
  -- Reduce modulo 3: μ_3 divides f_3^2 and μ_3 divides X^M - 1, which is separable over ZMod 3!
  have hdvd_XM : minpoly ℤ (z₀ : K₀) ∣ (X ^ M - 1 : ℤ[X]) :=
    minpoly.isIntegrallyClosed_dvd z₀.2 (by simp [z₀, hζ₀.pow_eq_one])
  set μ := minpoly ℤ (z₀ : K₀)
  let red : ℤ[X] →+* (ZMod 3)[X] := Polynomial.mapRingHom (Int.castRingHom (ZMod 3))
  have hsep_XM : (red (X ^ M - 1)).Separable := by
    have hM3 : ((M : ℕ) : ZMod 3) ≠ 0 := by
      rw [Ne, ZMod.natCast_eq_zero_iff]
      exact h3M
    have h := Polynomial.separable_X_pow_sub_C (1 : ZMod 3) hM3 one_ne_zero
    simpa [red] using h
  have hμ_dvd_XM : red μ ∣ red (X ^ M - 1) := map_dvd red hdvd_XM
  have hμ_sep : (red μ).Separable := Polynomial.Separable.of_dvd hsep_XM hμ_dvd_XM
  have hμ_sqfree : Squarefree (red μ) := hμ_sep.squarefree
  have hμ_dvd_f2 : red μ ∣ (red f) ^ 2 := by
    have h1 := map_dvd red hdvd_sq
    have h3zero : red (3 * C D * g) = 0 := by
      rw [map_mul, map_mul]
      have h3z : red (3 : ℤ[X]) = 0 := by
        rw [map_ofNat]
        change ((3 : ℕ) : (ZMod 3)[X]) = 0
        rw [← Polynomial.C_eq_natCast]
        have h3c : ((3 : ℕ) : ZMod 3) = 0 := by decide
        rw [h3c, map_zero]
      rw [h3z, zero_mul, zero_mul]
    rw [map_sub, map_pow, h3zero, sub_zero] at h1
    exact h1
  -- Since red μ is squarefree in the PID (ZMod 3)[X] and divides (red f)^2, red μ divides red f
  have hμ_dvd_f : red μ ∣ red f := hμ_sqfree.isRadical 2 (red f) hμ_dvd_f2
  obtain ⟨h_mod, hh_mod⟩ := hμ_dvd_f
  -- Lift h_mod to ℤ[X]
  let liftPoly : (ZMod 3)[X] → ℤ[X] := fun p =>
    ∑ i ∈ p.support, Polynomial.monomial i ((p.coeff i).val : ℤ)
  have hred_lift : ∀ p : (ZMod 3)[X], red (liftPoly p) = p := by
    intro p
    ext n
    dsimp [red, liftPoly]
    rw [Polynomial.coeff_map, Polynomial.finset_sum_coeff]
    by_cases hn : n ∈ p.support
    · rw [Finset.sum_eq_single n]
      · simp
      · intro b _ hbn; simp [Polynomial.coeff_monomial, hbn]
      · intro h; exact absurd hn h
    · rw [Polynomial.notMem_support_iff.mp hn, Finset.sum_eq_zero]
      · simp
      · intro b hb; simp [Polynomial.coeff_monomial, show b ≠ n from fun h => hn (h ▸ hb)]
  have hker_red : ∀ p : ℤ[X], red p = 0 → ∃ r : ℤ[X], p = 3 * r := by
    intro p hp
    refine ⟨∑ i ∈ p.support, Polynomial.monomial i (p.coeff i / 3), ?_⟩
    ext n
    rw [Polynomial.coeff_ofNat_mul, Polynomial.finset_sum_coeff]
    have hcoeff : ((p.coeff n : ℤ) : ZMod 3) = 0 := by
      have := congrArg (fun q => q.coeff n) hp
      simpa [red] using this
    have hd3 : (3 : ℤ) ∣ p.coeff n := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp hcoeff
    by_cases hn : n ∈ p.support
    · rw [Finset.sum_eq_single n]
      · simp [Int.mul_ediv_cancel' hd3]
      · intro b _ hbn; simp [Polynomial.coeff_monomial, hbn]
      · intro h; exact absurd hn h
    · have hp0 : p.coeff n = 0 := Polynomial.notMem_support_iff.mp hn
      rw [hp0, Finset.sum_eq_zero]
      · simp
      · intro b hb
        have hbn : b ≠ n := fun h => hn (h ▸ hb)
        simp [Polynomial.coeff_monomial, hbn]
  have hdiff_zero : red (f - μ * liftPoly h_mod) = 0 := by
    rw [map_sub, map_mul, hred_lift, ← hh_mod, sub_self]
  obtain ⟨r, hr⟩ := hker_red _ hdiff_zero
  -- Evaluate at z₀: D * z = aeval z₀ f = 3 * aeval z₀ r ∈ Ideal.span {3}
  have hDz_mem3 : (D : 𝓞 K₀) * z ∈ Ideal.span {(3 : 𝓞 K₀)} := by
    have hμ0 : Polynomial.aeval z₀ μ = 0 := by
      apply Subtype.ext
      show algebraMap (𝓞 K₀) K₀ (Polynomial.aeval z₀ μ) = 0
      rw [← Polynomial.aeval_algebraMap_apply K₀ z₀ μ]
      exact minpoly.aeval ℤ (z₀ : K₀)
    have hev : (D : 𝓞 K₀) * z = 3 * Polynomial.aeval z₀ r := by
      rw [← hf]
      have hf_eq : f = μ * liftPoly h_mod + 3 * r := eq_add_of_sub_eq' hr
      rw [hf_eq, map_add, map_mul, map_mul, hμ0, zero_mul, zero_add, map_ofNat]
    exact Ideal.mem_span_singleton.mpr ⟨Polynomial.aeval z₀ r, hev⟩
  -- Since 3 ∤ D, Bezout gives z ∈ Ideal.span {3}, contradicting hz_not3
  have hcop : IsCoprime (3 : ℤ) D := by
    have hprime3 : Prime (3 : ℤ) := Int.prime_three
    exact hprime3.coprime_iff_not_dvd.mpr h3D
  obtain ⟨a, b, hab⟩ := hcop
  have hz_mem3 : z ∈ Ideal.span {(3 : 𝓞 K₀)} := by
    have h1 : z = 3 * ((a : 𝓞 K₀) * z) + (b : 𝓞 K₀) * ((D : 𝓞 K₀) * z) := by
      have hcast := congrArg (Int.cast (R := 𝓞 K₀)) hab
      push_cast at hcast
      linear_combination z * hcast.symm
    rw [h1]
    exact Ideal.add_mem _ (Ideal.mem_span_singleton.mpr ⟨(a : 𝓞 K₀) * z, rfl⟩)
      (Ideal.mul_mem_left _ _ hDz_mem3)
  exact hz_not3 hz_mem3

/-- In `K₀ = CyclotomicField M ℚ` with `3 ∤ M`, every `M`-th root of unity `η` in `𝓞 K₀`
satisfies `pval P₀ ((η + 1)^M - 1) ≤ 1` for every prime `P₀ ∣ 3`. -/
private lemma cyclotomic_frob_pval_le_one {M : ℕ} [NeZero M] (hM : 0 < M) (h3M : ¬ 3 ∣ M)
    {P₀ : Ideal (𝓞 (CyclotomicField M ℚ))} (hP₀ : P₀.IsPrime)
    (h3mem : (3 : 𝓞 (CyclotomicField M ℚ)) ∈ P₀)
    {η : 𝓞 (CyclotomicField M ℚ)} (hη : η ^ M = 1) :
    pval P₀ ((η + 1) ^ M - 1) ≤ 1 := by
  classical
  haveI : NeZero (M : ℚ) := ⟨Nat.cast_ne_zero.mpr hM.ne'⟩
  haveI : IsCyclotomicExtension {M} ℚ (CyclotomicField M ℚ) :=
    CyclotomicField.isCyclotomicExtension M ℚ
  let K₀ := CyclotomicField M ℚ
  have h3ne : (3 : 𝓞 K₀) ≠ 0 := by norm_num
  have hP₀ne : P₀ ≠ 0 := fun h0 => h3ne (by simpa [h0] using h3mem)
  have he3 : pval P₀ (3 : 𝓞 K₀) = 1 := cyclotomic_pval_three_eq_one hM h3M hP₀ h3mem
  -- If (η + 1)^M - 1 ∉ P₀, pval is 0 ≤ 1
  by_cases hmem : (η + 1) ^ M - 1 ∈ P₀
  swap
  · rw [pval_eq_zero_of_not_mem hP₀ hP₀ne hmem]; omega
  -- If (η + 1)^M - 1 = 0, note pval 0 = 0 ≤ 1 (we handle = 0 separately, and wait: pval P₀ 0 = 0!)
  by_cases hzero : (η + 1) ^ M - 1 = 0
  · unfold pval
    rw [hzero, Ideal.span_singleton_zero, ← Ideal.zero_eq_bot,
      UniqueFactorizationMonoid.normalizedFactors_zero]
    simp
  -- Construct the Frobenius automorphism σ : K₀ ≃ₐ[ℚ] K₀ with σ(ζ₀) = ζ₀ ^ 3
  have h3cop : Nat.Coprime 3 M := Nat.prime_three.coprime_iff_not_dvd.mpr h3M
  let hζ₀ := IsCyclotomicExtension.zeta_spec M ℚ K₀
  let z₀ : 𝓞 K₀ := ⟨IsCyclotomicExtension.zeta M ℚ K₀,
    isIntegral_of_pow_one hM.ne' hζ₀.pow_eq_one⟩
  let hζ₀3 : IsPrimitiveRoot ((z₀ : K₀) ^ 3) M := hζ₀.pow_of_coprime 3 h3cop
  let pb₀ : PowerBasis ℚ K₀ := hζ₀.powerBasis ℚ
  let pb₀3 : PowerBasis ℚ K₀ := hζ₀3.powerBasis ℚ
  have hmin_eq : minpoly ℚ pb₀.gen = minpoly ℚ pb₀3.gen := by
    have h1 : minpoly ℚ pb₀.gen = Polynomial.cyclotomic M ℚ := by
      rw [IsPrimitiveRoot.powerBasis_gen ℚ hζ₀]
      refine (minpoly.eq_of_irreducible_of_monic (Polynomial.cyclotomic.irreducible_rat hM) ?_
        (Polynomial.cyclotomic.monic M ℚ)).symm
      rw [Polynomial.aeval_def, Polynomial.eval₂_eq_eval_map, Polynomial.map_cyclotomic]
      exact hζ₀.isRoot_cyclotomic hM
    have h2 : minpoly ℚ pb₀3.gen = Polynomial.cyclotomic M ℚ := by
      rw [IsPrimitiveRoot.powerBasis_gen ℚ hζ₀3]
      refine (minpoly.eq_of_irreducible_of_monic (Polynomial.cyclotomic.irreducible_rat hM) ?_
        (Polynomial.cyclotomic.monic M ℚ)).symm
      rw [Polynomial.aeval_def, Polynomial.eval₂_eq_eval_map, Polynomial.map_cyclotomic]
      exact hζ₀3.isRoot_cyclotomic hM
    rw [h1, h2]
  let σK : K₀ ≃ₐ[ℚ] K₀ := pb₀.equivOfMinpoly pb₀3 hmin_eq
  have hσ_z₀ : σK (z₀ : K₀) = (z₀ : K₀) ^ 3 := by
    have h1 : pb₀.gen = (z₀ : K₀) := IsPrimitiveRoot.powerBasis_gen ℚ hζ₀
    have h2 : pb₀3.gen = (z₀ : K₀) ^ 3 := IsPrimitiveRoot.powerBasis_gen ℚ hζ₀3
    calc σK (z₀ : K₀) = σK pb₀.gen := by rw [h1]
      _ = pb₀3.gen := pb₀.equivOfMinpoly_gen pb₀3 hmin_eq
      _ = (z₀ : K₀) ^ 3 := h2
  -- Restrict σK to a ring equiv σ : 𝓞 K₀ ≃+* 𝓞 K₀
  let σ : 𝓞 K₀ ≃+* 𝓞 K₀ :=
    { toFun := fun x => ⟨σK (x : K₀), x.2.map σK.toAlgHom⟩
      invFun := fun x => ⟨σK.symm (x : K₀), x.2.map σK.symm.toAlgHom⟩
      left_inv := fun x => Subtype.ext (σK.symm_apply_apply _)
      right_inv := fun x => Subtype.ext (σK.apply_symm_apply _)
      map_mul' := fun x y => Subtype.ext (map_mul σK _ _)
      map_add' := fun x y => Subtype.ext (map_add σK _ _) }
  have hσz : σ z₀ = z₀ ^ 3 := Subtype.ext hσ_z₀
  -- Show σ(x) - x^3 ∈ P₀ for all x : 𝓞 K₀ using conductor D (with 3 ∤ D)
  obtain ⟨D, h3D, hcond⟩ := cyclotomic_conductor_coprime_three hM h3M (z₀ := z₀) hζ₀
  have hD_not_mem : (D : 𝓞 K₀) ∉ P₀ := by
    intro hDmem
    obtain ⟨a, b, hab⟩ := Int.prime_three.coprime_iff_not_dvd.mpr h3D
    have h1 : (1 : 𝓞 K₀) ∈ P₀ := by
      have hcast := congrArg (Int.cast (R := 𝓞 K₀)) hab
      push_cast at hcast
      rw [← hcast]
      exact Ideal.add_mem _ (Ideal.mul_mem_left _ _ h3mem) (Ideal.mul_mem_left _ _ hDmem)
    exact hP₀.ne_top (Ideal.eq_top_of_isUnit_mem P₀ h1 isUnit_one)
  have hσ_adjoin : ∀ y ∈ Algebra.adjoin ℤ ({z₀} : Set (𝓞 K₀)), σ y - y ^ 3 ∈ P₀ := by
    intro y hy
    rw [Algebra.adjoin_singleton_eq_range_aeval] at hy
    obtain ⟨f, hf⟩ := hy
    change Polynomial.aeval z₀ f = y at hf
    rw [← hf]
    clear hf y
    induction f using Polynomial.induction_on' with
    | add p q hp hq =>
      simp only [map_add]
      have hexp : (Polynomial.aeval z₀ p + Polynomial.aeval z₀ q) ^ 3 =
          (Polynomial.aeval z₀ p) ^ 3 + (Polynomial.aeval z₀ q) ^ 3 +
            3 * (Polynomial.aeval z₀ p * Polynomial.aeval z₀ q *
              (Polynomial.aeval z₀ p + Polynomial.aeval z₀ q)) := by ring
      rw [hexp]
      have hsub : σ (Polynomial.aeval z₀ p) + σ (Polynomial.aeval z₀ q) -
          ((Polynomial.aeval z₀ p) ^ 3 + (Polynomial.aeval z₀ q) ^ 3 +
            3 * (Polynomial.aeval z₀ p * Polynomial.aeval z₀ q *
              (Polynomial.aeval z₀ p + Polynomial.aeval z₀ q))) =
          (σ (Polynomial.aeval z₀ p) - (Polynomial.aeval z₀ p) ^ 3) +
          (σ (Polynomial.aeval z₀ q) - (Polynomial.aeval z₀ q) ^ 3) -
          3 * (Polynomial.aeval z₀ p * Polynomial.aeval z₀ q *
            (Polynomial.aeval z₀ p + Polynomial.aeval z₀ q)) := by ring
      rw [hsub]
      exact Ideal.sub_mem _ (Ideal.add_mem _ hp hq) (Ideal.mul_mem_right _ _ h3mem)
    | monomial n a =>
      simp only [Polynomial.aeval_monomial, eq_intCast, map_mul, map_intCast, map_pow, hσz]
      have hpow : (z₀ ^ 3) ^ n = (z₀ ^ n) ^ 3 := by rw [← pow_mul, ← pow_mul, mul_comm]
      rw [hpow, mul_pow, ← sub_mul]
      have ha3 : (3 : ℤ) ∣ a - a ^ 3 := by
        have h := ZMod.pow_card (a : ZMod 3)
        have h0 : ((a - a ^ 3 : ℤ) : ZMod 3) = 0 := by
          push_cast; rw [h, sub_self]
        exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp h0
      obtain ⟨t, ht⟩ := ha3
      have hcast : ((a : 𝓞 K₀) - (a : 𝓞 K₀) ^ 3) = 3 * (t : 𝓞 K₀) := by
        have := congrArg (Int.cast (R := 𝓞 K₀)) ht
        simpa using this
      rw [hcast]
      exact Ideal.mul_mem_right _ _ (Ideal.mul_mem_right _ _ h3mem)
  have hσ_frob : ∀ x : 𝓞 K₀, σ x - x ^ 3 ∈ P₀ := by
    intro x
    have hDx := hσ_adjoin ((D : 𝓞 K₀) * x) (hcond x)
    rw [map_mul, map_intCast, mul_pow] at hDx
    have hD3 : (3 : ℤ) ∣ D ^ 3 - D := by
      have h0 : ((D ^ 3 - D : ℤ) : ZMod 3) = 0 := by
        push_cast; rw [ZMod.pow_card (D : ZMod 3), sub_self]
      exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp h0
    obtain ⟨t, ht⟩ := hD3
    have hD3_cast : ((D : 𝓞 K₀) ^ 3 - (D : 𝓞 K₀)) = 3 * (t : 𝓞 K₀) := by
      have := congrArg (Int.cast (R := 𝓞 K₀)) ht
      simpa using this
    have hmul_mem : (D : 𝓞 K₀) * (σ x - x ^ 3) ∈ P₀ := by
      have heq : (D : 𝓞 K₀) * (σ x - x ^ 3) =
          ((D : 𝓞 K₀) * σ x - (D : 𝓞 K₀) ^ 3 * x ^ 3) + ((D : 𝓞 K₀) ^ 3 - (D : 𝓞 K₀)) * x ^ 3 := by
        ring
      rw [heq, hD3_cast]
      exact Ideal.add_mem _ hDx (Ideal.mul_mem_right _ _ (Ideal.mul_mem_right _ _ h3mem))
    exact (hP₀.mem_or_mem hmul_mem).resolve_left hD_not_mem
  have hσ_P₀ : Ideal.map σ.toRingHom P₀ = P₀ := by
    ext y
    constructor
    · intro hy
      rw [Ideal.mem_map_iff_of_surjective σ.toRingHom σ.surjective] at hy
      obtain ⟨x, hx, rfl⟩ := hy
      have h1 := hσ_frob x
      have hx3 : x ^ 3 ∈ P₀ := Ideal.pow_mem_of_mem _ hx 3 (by omega)
      have : σ x = (σ x - x ^ 3) + x ^ 3 := by ring
      rw [show σ.toRingHom x = σ x from rfl, this]
      exact Ideal.add_mem _ h1 hx3
    · intro hy
      rw [Ideal.mem_map_iff_of_surjective σ.toRingHom σ.surjective]
      refine ⟨σ.symm y, ?_, σ.apply_symm_apply y⟩
      have h1 := hσ_frob (σ.symm y)
      rw [σ.apply_symm_apply] at h1
      have hpow : (σ.symm y) ^ 3 ∈ P₀ := by
        have : (σ.symm y) ^ 3 = y - (y - (σ.symm y) ^ 3) := by ring
        rw [this]
        exact Ideal.sub_mem _ hy h1
      exact hP₀.mem_of_pow_mem 3 hpow
  -- Hence pval P₀ (σ x) = pval P₀ x for all x ≠ 0
  have hpval_σ : ∀ x : 𝓞 K₀, x ≠ 0 → pval P₀ (σ x) = pval P₀ x := by
    intro x hx
    have hσx : σ x ≠ 0 := by simpa using σ.injective.ne hx
    have hpow_eq : ∀ n : ℕ, σ x ∈ P₀ ^ n ↔ x ∈ P₀ ^ n := fun n => by
      have hmap_pow : Ideal.map σ.toRingHom (P₀ ^ n) = P₀ ^ n := by
        rw [Ideal.map_pow, hσ_P₀]
      conv_lhs => rw [← hmap_pow]
      rw [Ideal.mem_map_iff_of_surjective σ.toRingHom σ.surjective]
      constructor
      · rintro ⟨a, ha, hax⟩; exact (σ.injective hax) ▸ ha
      · intro hx'; exact ⟨x, hx', rfl⟩
    apply le_antisymm
    · exact (pval_ge_iff hP₀ hP₀ne hx _).mpr ((hpow_eq _).mp ((pval_ge_iff hP₀ hP₀ne hσx _).mp le_rfl))
    · exact (pval_ge_iff hP₀ hP₀ne hσx _).mpr ((hpow_eq _).mpr ((pval_ge_iff hP₀ hP₀ne hx _).mp le_rfl))
  -- Also σ η = η ^ 3 (since η is a power of z₀!)
  have hση : σ η = η ^ 3 := by
    have hηK : (η : K₀) ^ M = 1 := by exact_mod_cast hη
    obtain ⟨j, _, hj⟩ := hζ₀.eq_pow_of_pow_eq_one hηK
    have hη_eq : η = z₀ ^ j := by
      apply ok_ext
      rw [map_pow]
      exact hj.symm
    rw [hη_eq, map_pow, hσz, ← pow_mul, ← pow_mul, mul_comm]
  -- Suppose for contradiction that 2 ≤ pval P₀ ((η + 1)^M - 1)
  by_contra hgt
  have hge2 : 2 ≤ pval P₀ ((η + 1) ^ M - 1) := by omega
  have hmem2 : (η + 1) ^ M - 1 ∈ P₀ ^ 2 := (pval_ge_iff hP₀ hP₀ne hzero 2).mp hge2
  -- Also (η^3 + 1)^M - 1 = σ((η + 1)^M - 1) ∈ P₀^2
  have hσ_val : pval P₀ ((η ^ 3 + 1) ^ M - 1) = pval P₀ ((η + 1) ^ M - 1) := by
    have h1 : σ ((η + 1) ^ M - 1) = (η ^ 3 + 1) ^ M - 1 := by
      simp [map_sub, map_pow, map_add, hση]
    rw [← h1]
    exact hpval_σ _ hzero
  have hσ_ne : (η ^ 3 + 1) ^ M - 1 ≠ 0 := by
    have h1 : σ ((η + 1) ^ M - 1) = (η ^ 3 + 1) ^ M - 1 := by
      simp [map_sub, map_pow, map_add, hση]
    rw [← h1]
    exact by simpa using σ.injective.ne hzero
  have hmem2_σ : (η ^ 3 + 1) ^ M - 1 ∈ P₀ ^ 2 :=
    (pval_ge_iff hP₀ hP₀ne hσ_ne 2).mp (by omega)
  -- Expand ((η + 1)^M)^3 - 1 = ((η^3 + 1) + 3 * η * (η + 1))^M - 1
  have hcube : (η + 1) ^ 3 = (η ^ 3 + 1) + 3 * (η * (η + 1)) := by ring
  have hlhs_mem2 : ((η + 1) ^ M) ^ 3 - 1 ∈ P₀ ^ 2 := by
    have hfac : ((η + 1) ^ M) ^ 3 - 1 = ((η + 1) ^ M - 1) * (((η + 1) ^ M) ^ 2 + (η + 1) ^ M + 1) := by
      ring
    rw [hfac]
    exact Ideal.mul_mem_right _ _ hmem2
  -- Binomial expansion modulo P₀^2 (since 9 ∈ P₀^2):
  have h9_mem2 : (9 : 𝓞 K₀) ∈ P₀ ^ 2 := by
    have : (9 : 𝓞 K₀) = 3 * 3 := by norm_num
    rw [this, pow_two]
    exact Ideal.mul_mem_mul h3mem h3mem
  have hbin : ∃ q : 𝓞 K₀,
      ((η ^ 3 + 1) + 3 * (η * (η + 1))) ^ M =
        (η ^ 3 + 1) ^ M + 3 * (M : 𝓞 K₀) * (η ^ 3 + 1) ^ (M - 1) * (η * (η + 1)) + 9 * q := by
    rw [add_comm, add_pow]
    have h0mem : (0 : ℕ) ∈ Finset.range (M + 1) := Finset.mem_range.mpr (by omega)
    have h1mem : (1 : ℕ) ∈ (Finset.range (M + 1)).erase 0 :=
      Finset.mem_erase.mpr ⟨by omega, Finset.mem_range.mpr (by omega)⟩
    rw [← Finset.add_sum_erase _ _ h0mem, ← Finset.add_sum_erase _ _ h1mem]
    have hrest : ((Finset.range (M + 1)).erase 0).erase 1 =
        (Finset.range (M + 1)).filter (2 ≤ ·) := by
      ext j; simp only [Finset.mem_erase, Finset.mem_range, Finset.mem_filter]; omega
    rw [hrest]
    refine ⟨∑ j ∈ (Finset.range (M + 1)).filter (2 ≤ ·),
      3 ^ (j - 2) * (η * (η + 1)) ^ j * (η ^ 3 + 1) ^ (M - j) * (M.choose j : 𝓞 K₀), ?_⟩
    rw [Finset.mul_sum]
    have ht0 : (3 * (η * (η + 1))) ^ 0 * (η ^ 3 + 1) ^ (M - 0) * (M.choose 0 : 𝓞 K₀) =
        (η ^ 3 + 1) ^ M := by simp
    have ht1 : (3 * (η * (η + 1))) ^ 1 * (η ^ 3 + 1) ^ (M - 1) * (M.choose 1 : 𝓞 K₀) =
        3 * (M : 𝓞 K₀) * (η ^ 3 + 1) ^ (M - 1) * (η * (η + 1)) := by
      simp [Nat.choose_one_right]; ring
    rw [ht0, ht1, add_assoc]
    congr 2
    refine Finset.sum_congr rfl fun j hj => ?_
    have hj2 : 2 ≤ j := (Finset.mem_filter.mp hj).2
    have h3j : (3 : 𝓞 K₀) ^ j = 9 * 3 ^ (j - 2) := by
      have : j = (j - 2) + 2 := by omega
      conv_lhs => rw [this, pow_add]
      ring
    rw [mul_pow, h3j]; ring
  obtain ⟨q, hq⟩ := hbin
  have hterm_mem2 : 3 * ((M : 𝓞 K₀) * (η ^ 3 + 1) ^ (M - 1) * (η * (η + 1))) ∈ P₀ ^ 2 := by
    have heq : 3 * ((M : 𝓞 K₀) * (η ^ 3 + 1) ^ (M - 1) * (η * (η + 1))) =
        (((η + 1) ^ M) ^ 3 - 1) - ((η ^ 3 + 1) ^ M - 1) - 9 * q := by
      have hpow_comm : ((η + 1) ^ M) ^ 3 = ((η + 1) ^ 3) ^ M := by
        rw [← pow_mul, ← pow_mul, mul_comm]
      rw [hpow_comm, hcube, hq]; ring
    rw [heq]
    exact Ideal.sub_mem _ (Ideal.sub_mem _ hlhs_mem2 hmem2_σ) (Ideal.mul_mem_right _ _ h9_mem2)
  -- Each factor M, η^3 + 1, η, η + 1 is NOT in P₀, so product has pval 0, giving pval = 1 < 2!
  have hM_not : (M : 𝓞 K₀) ∉ P₀ := by
    intro hMm
    have h3M' : ¬ (3 : ℤ) ∣ (M : ℤ) := by exact_mod_cast h3M
    obtain ⟨a, b, hab⟩ := Int.prime_three.coprime_iff_not_dvd.mpr h3M'
    have h1 : (1 : 𝓞 K₀) ∈ P₀ := by
      have hcast := congrArg (Int.cast (R := 𝓞 K₀)) hab
      push_cast at hcast
      rw [← hcast]
      exact Ideal.add_mem _ (Ideal.mul_mem_left _ _ h3mem) (Ideal.mul_mem_left _ _ hMm)
    exact hP₀.ne_top (Ideal.eq_top_of_isUnit_mem P₀ h1 isUnit_one)
  have hη_not : η ∉ P₀ := fun h => by
    have h1 : (1 : 𝓞 K₀) ∈ P₀ := by rw [← hη]; exact Ideal.pow_mem_of_mem _ h M hM
    exact hP₀.ne_top (Ideal.eq_top_of_isUnit_mem P₀ h1 isUnit_one)
  have hηp1_not : η + 1 ∉ P₀ := fun h => by
    have hp : (η + 1) ^ M ∈ P₀ := Ideal.pow_mem_of_mem _ h M hM
    have h1 : (1 : 𝓞 K₀) ∈ P₀ := by
      have : (1 : 𝓞 K₀) = (η + 1) ^ M - ((η + 1) ^ M - 1) := by ring
      rw [this]; exact Ideal.sub_mem _ hp hmem
    exact hP₀.ne_top (Ideal.eq_top_of_isUnit_mem P₀ h1 isUnit_one)
  have hη3p1_not : η ^ 3 + 1 ∉ P₀ := fun h => by
    have hp : (η ^ 3 + 1) ^ M ∈ P₀ := Ideal.pow_mem_of_mem _ h M hM
    have hmem_σ : (η ^ 3 + 1) ^ M - 1 ∈ P₀ := Ideal.pow_le_self (by omega) hmem2_σ
    have h1 : (1 : 𝓞 K₀) ∈ P₀ := by
      have : (1 : 𝓞 K₀) = (η ^ 3 + 1) ^ M - ((η ^ 3 + 1) ^ M - 1) := by ring
      rw [this]; exact Ideal.sub_mem _ hp hmem_σ
    exact hP₀.ne_top (Ideal.eq_top_of_isUnit_mem P₀ h1 isUnit_one)
  set prod := (M : 𝓞 K₀) * (η ^ 3 + 1) ^ (M - 1) * (η * (η + 1))
  have hprod_not : prod ∉ P₀ := by
    dsimp [prod]
    intro h
    rcases hP₀.mem_or_mem h with h1 | h2
    · rcases hP₀.mem_or_mem h1 with hM' | hpow
      · exact hM_not hM'
      · exact hη3p1_not (hP₀.mem_of_pow_mem _ hpow)
    · rcases hP₀.mem_or_mem h2 with hη' | hηp1'
      · exact hη_not hη'
      · exact hηp1_not hηp1'
  have hprod_ne : prod ≠ 0 := fun h0 => hprod_not (h0 ▸ P₀.zero_mem)
  have hval_term := (pval_ge_iff hP₀ hP₀ne (mul_ne_zero h3ne hprod_ne) 2).mpr hterm_mem2
  rw [pval_mul h3ne hprod_ne, he3, pval_eq_zero_of_not_mem hP₀ hP₀ne hprod_not] at hval_term
  omega

/-- Pullback of `pval` along an embedding `ι₀ : 𝓞 K₀ →+* 𝓞 K` when `pval P₀ 3 = 1`. -/
private lemma pval_map_eq_mul {R₀ R : Type*} [CommRing R₀] [IsDedekindDomain R₀]
    [CommRing R] [IsDedekindDomain R]
    (ι₀ : R₀ →+* R) (hι_inj : Function.Injective ι₀)
    {P : Ideal R} (hP : P.IsPrime) (hPne : P ≠ 0) (h3ne : (3 : R) ≠ 0)
    (hP₀_three : pval (Ideal.comap ι₀ P) (3 : R₀) = 1)
    {x : R₀} (hx : x ≠ 0) :
    pval P (ι₀ x) = pval (Ideal.comap ι₀ P) x * pval P (3 : R) := by
  set P₀ := Ideal.comap ι₀ P
  have hP₀ : P₀.IsPrime := Ideal.comap_isPrime ι₀ P
  have h3ne0 : (3 : R₀) ≠ 0 := fun h0 => h3ne (by rw [← map_ofNat ι₀ 3, h0, map_zero])
  have hP₀ne : P₀ ≠ 0 := by
    intro h0
    have : pval P₀ (3 : R₀) = 0 := by
      -- impossible if hP₀_three = 1; prove P₀ ≠ 0 via 1 ≤ pval
      unfold pval at hP₀_three
      have h0mem : (0 : Ideal R₀) ∉ UniqueFactorizationMonoid.normalizedFactors (Ideal.span {(3 : R₀)}) := by
        intro hm
        exact UniqueFactorizationMonoid.zero_notMem_normalizedFactors _ hm
      rw [h0] at hP₀_three
      rw [Multiset.count_eq_zero.mpr h0mem] at hP₀_three
      omega
    omega
  set a := pval P₀ x
  have hP₀_irred : Irreducible P₀ := (Ideal.prime_of_isPrime hP₀ne hP₀).irreducible
  -- Factor Ideal.span {3} = P₀ * J with J ⊈ P₀
  have h3_mem_P₀ : (3 : R₀) ∈ P₀ := by
    have := (pval_ge_iff hP₀ hP₀ne h3ne0 1).mp (by omega)
    rwa [pow_one] at this
  have h3_dvd : P₀ ∣ Ideal.span {(3 : R₀)} := by
    rw [Ideal.dvd_iff_le, Ideal.span_singleton_le_iff_mem]; exact h3_mem_P₀
  obtain ⟨J, hJ⟩ := h3_dvd
  have hJ_not_le : ¬ J ≤ P₀ := by
    intro hle
    have h2 : Ideal.span {(3 : R₀)} ≤ P₀ ^ 2 := by
      rw [hJ, pow_two]; exact Ideal.mul_mono_right hle
    have := (pval_ge_iff hP₀ hP₀ne h3ne0 2).mpr ((Ideal.span_singleton_le_iff_mem (P₀ ^ 2)).mp h2)
    omega
  obtain ⟨t, htJ, ht_not⟩ := SetLike.not_le_iff_exists.mp hJ_not_le
  -- t^a * x ∈ J^a * P₀^a = (P₀ * J)^a = Ideal.span {3^a}
  have htax_mem : t ^ a * x ∈ Ideal.span {(3 : R₀) ^ a} := by
    have hta : t ^ a ∈ J ^ a := Ideal.pow_mem_pow htJ a
    have hxa : x ∈ P₀ ^ a := (pval_ge_iff hP₀ hP₀ne hx a).mp le_rfl
    have hmul : t ^ a * x ∈ J ^ a * P₀ ^ a := Ideal.mul_mem_mul hta hxa
    have heq : J ^ a * P₀ ^ a = Ideal.span {(3 : R₀) ^ a} := by
      rw [mul_comm, ← mul_pow, ← hJ, Ideal.span_singleton_pow]
    rwa [heq] at hmul
  obtain ⟨q, hq⟩ := Ideal.mem_span_singleton.mp htax_mem
  have ht_ne : t ≠ 0 := fun h0 => ht_not (h0 ▸ P₀.zero_mem)
  have hq_ne : q ≠ 0 := by
    intro h0
    rw [h0, mul_zero] at hq
    exact mul_ne_zero (pow_ne_zero a ht_ne) hx hq
  -- Compute pval P₀ q = 0, so q ∉ P₀
  have hq_val : pval P₀ q = 0 := by
    have h1 := congrArg (pval P₀) hq
    rw [pval_mul (pow_ne_zero a ht_ne) hx, pval_pow ht_ne a,
      pval_eq_zero_of_not_mem hP₀ hP₀ne ht_not, mul_zero, zero_add,
      pval_mul (pow_ne_zero a h3ne0) hq_ne, pval_pow h3ne0 a, hP₀_three, mul_one] at h1
    omega
  have hq_not : q ∉ P₀ := fun h => by
    have := pval_pos_of_mem hP₀ hP₀ne hq_ne h
    omega
  -- Apply ι₀ to t^a * x = 3^a * q and take pval P
  have hmap := congrArg ι₀ hq
  simp only [map_mul, map_pow, map_ofNat] at hmap
  have hιt_not : ι₀ t ∉ P := ht_not
  have hιq_not : ι₀ q ∉ P := hq_not
  have hιt_ne : ι₀ t ≠ 0 := fun h0 => hιt_not (h0 ▸ P.zero_mem)
  have hιq_ne : ι₀ q ≠ 0 := fun h0 => hιq_not (h0 ▸ P.zero_mem)
  have hιx_ne : ι₀ x ≠ 0 := fun h0 => hx (hι_inj (by rw [h0, map_zero]))
  have hval := congrArg (pval P) hmap
  rw [pval_mul (pow_ne_zero a hιt_ne) hιx_ne, pval_pow hιt_ne a,
    pval_eq_zero_of_not_mem hP hPne hιt_not, mul_zero, zero_add,
    pval_mul (pow_ne_zero a h3ne) hιq_ne, pval_pow h3ne a,
    pval_eq_zero_of_not_mem hP hPne hιq_not, add_zero] at hval
  exact hval

private lemma eq_one_of_pow_eq_one_of_coprime {G : Type*} [Monoid G] {x : G} {a M : ℕ}
    (ha : x ^ a = 1) (hM : x ^ M = 1) (hcop : Nat.Coprime a M) : x = 1 := by
  have h1 : orderOf x ∣ a := orderOf_dvd_of_pow_eq_one ha
  have h2 : orderOf x ∣ M := orderOf_dvd_of_pow_eq_one hM
  have h3 : orderOf x ∣ 1 := hcop.gcd_eq_one ▸ Nat.dvd_gcd h1 h2
  exact orderOf_eq_one_iff.mp (Nat.dvd_one.mp h3)

private lemma root_bound_three_r_pos {N M k r : ℕ} [NeZero M]
    (hM_pos : 0 < M) (h3M : ¬ 3 ∣ M) (hN_split : N = 3 ^ r * M * 3 ^ (k - r))
    (hr_ge1 : 1 ≤ r) (hr_le : r ≤ k)
    {K : Type*} [Field K] [NumberField K]
    (ι₀ : 𝓞 (CyclotomicField M ℚ) →+* 𝓞 K) (hι₀_inj : Function.Injective ι₀)
    {P : Ideal (𝓞 K)} (hP : P.IsPrime) (hPne : P ≠ 0) (h3memP : (3 : 𝓞 K) ∈ P)
    (hP₀_three : pval (Ideal.comap ι₀ P) (3 : 𝓞 (CyclotomicField M ℚ)) = 1)
    {η : 𝓞 (CyclotomicField M ℚ)} (hηM : η ^ M = 1) (hη1 : η ≠ 1)
    {ξ : 𝓞 K} (hr_pow : ξ ^ (3 ^ r) = 1) (hζ₃_ne1 : ξ ^ (3 ^ (r - 1)) ≠ 1)
    (hnotP : (ι₀ η * ξ + 1) ^ N - 1 ∈ P) :
    ((ι₀ η * ξ + 1) ^ N - 1) ≠ 0 ∧
      pval P ((ι₀ η * ξ + 1) ^ N - 1) ≤ (k + 1) * pval P (3 : 𝓞 K) := by
  let K₀ := CyclotomicField M ℚ
  set P₀ := Ideal.comap ι₀ P
  have hP₀ : P₀.IsPrime := Ideal.comap_isPrime ι₀ P
  have h3ne : (3 : 𝓞 K) ≠ 0 := by norm_num
  have h3memP₀ : (3 : 𝓞 K₀) ∈ P₀ := by show ι₀ 3 ∈ P; rw [map_ofNat]; exact h3memP
  set e := pval P (3 : 𝓞 K)
  have he_pos : 1 ≤ e := pval_pos_of_mem hP hPne h3ne h3memP
  have hpow_notP : ∀ (u : 𝓞 K) (s : ℕ), u - 1 ∉ P → u ^ (3 ^ s) - 1 ∉ P := by
    intro u s hu
    induction s with
    | zero => simpa using hu
    | succ s ih =>
      intro hmem
      have hcube : (u ^ (3 ^ s) - 1) ^ 3 - ((u ^ (3 ^ s)) ^ 3 - 1) ∈ P := by
        have : (u ^ (3 ^ s) - 1) ^ 3 - ((u ^ (3 ^ s)) ^ 3 - 1) =
            3 * (-u ^ (3 ^ s) * (u ^ (3 ^ s) - 1)) := by ring
        rw [this]; exact Ideal.mul_mem_right _ _ h3memP
      rw [pow_succ, pow_mul] at hmem
      have hpow3 : (u ^ (3 ^ s) - 1) ^ 3 ∈ P := by
        have : (u ^ (3 ^ s) - 1) ^ 3 =
            ((u ^ (3 ^ s) - 1) ^ 3 - ((u ^ (3 ^ s)) ^ 3 - 1)) + ((u ^ (3 ^ s)) ^ 3 - 1) := by ring
        rw [this]; exact Ideal.add_mem _ hcube hmem
      exact ih (hP.mem_of_pow_mem 3 hpow3)
  set ζ₃ : 𝓞 K := ξ ^ (3 ^ (r - 1))
  have hζ₃_cube : ζ₃ ^ 3 = 1 := by
    dsimp [ζ₃]; rw [← pow_mul, ← pow_succ, Nat.sub_add_cancel hr_ge1, hr_pow]
  have hζ₃_cyc : ζ₃ ^ 2 + ζ₃ + 1 = 0 := by
    have hfac : (ζ₃ - 1) * (ζ₃ ^ 2 + ζ₃ + 1) = 0 := by
      have : (ζ₃ - 1) * (ζ₃ ^ 2 + ζ₃ + 1) = ζ₃ ^ 3 - 1 := by ring
      rw [this, hζ₃_cube, sub_self]
    exact (mul_eq_zero.mp hfac).resolve_left (sub_ne_zero.mpr hζ₃_ne1)
  have hζ₃_val : 2 * pval P (ζ₃ - 1) = e := by
    have hsq : (ζ₃ - 1) ^ 2 = -(3 : 𝓞 K) * ζ₃ := by linear_combination hζ₃_cyc
    have hζ₃_notP : ζ₃ ∉ P := fun h => by
      have h1 : (1 : 𝓞 K) ∈ P := by rw [← hζ₃_cube]; exact Ideal.pow_mem_of_mem _ h 3 (by omega)
      exact hP.ne_top (Ideal.eq_top_of_isUnit_mem P h1 isUnit_one)
    have hζ₃_ne0 : ζ₃ ≠ 0 := fun h0 => hζ₃_notP (h0 ▸ P.zero_mem)
    have h1 := congrArg (pval P) hsq
    rw [pval_pow (sub_ne_zero.mpr hζ₃_ne1) 2, pval_mul (neg_ne_zero.mpr h3ne) hζ₃_ne0,
      pval_neg, pval_eq_zero_of_not_mem hP hPne hζ₃_notP, add_zero] at h1
    exact h1
  set α : 𝓞 K₀ := η ^ (3 ^ (r - 1))
  have hαM : α ^ M = 1 := by
    dsimp [α]; rw [← pow_mul, mul_comm, pow_mul, hηM, one_pow]
  have hα_ne1 : α ≠ 1 := fun h1 =>
    hη1 (eq_one_of_pow_eq_one_of_coprime h1 hηM
      ((Nat.prime_three.coprime_iff_not_dvd.mpr h3M).pow_left (r - 1)))
  obtain ⟨g₀, hg₀⟩ := one_add_pow_three_pow_mod_nine (ι₀ η * ξ) r hr_ge1
  have hpow_r1 : (ι₀ η * ξ) ^ (3 ^ (r - 1)) = ι₀ α * ζ₃ := by
    rw [mul_pow, ← map_pow]
  have hpow_2r1 : (ι₀ η * ξ) ^ (2 * 3 ^ (r - 1)) = ι₀ (α ^ 2) * ζ₃ ^ 2 := by
    rw [mul_comm 2, pow_mul, hpow_r1, mul_pow, ← map_pow]
  have hpow_r : (ι₀ η * ξ) ^ (3 ^ r) = ι₀ (α ^ 3) := by
    rw [mul_pow, hr_pow, mul_one, ← map_pow]
    congr 1
    change η ^ (3 ^ r) = (η ^ (3 ^ (r - 1))) ^ 3
    rw [← pow_mul, ← pow_succ, Nat.sub_add_cancel hr_ge1]
  rw [hpow_r1, hpow_2r1, hpow_r] at hg₀
  set u : 𝓞 K := (ι₀ η * ξ + 1) ^ (3 ^ r * M)
  have hu_memP : u - 1 ∈ P := by
    by_contra hnot
    have hnotN := hpow_notP u (k - r) hnot
    have heqN : u ^ (3 ^ (k - r)) - 1 = (ι₀ η * ξ + 1) ^ N - 1 := by
      dsimp [u]; rw [← pow_mul, ← hN_split]
    exact hnotN (heqN ▸ hnotP)
  set A₀ : 𝓞 K₀ := 1 + α ^ 3
  set S_term : 𝓞 K := ι₀ α * ζ₃ + ι₀ (α ^ 2) * ζ₃ ^ 2
  have hstep1 : (ι₀ η * ξ + 1) ^ (3 ^ r) = ι₀ A₀ + 3 * (S_term + 3 * g₀) := by
    rw [add_comm (ι₀ η * ξ) 1, hg₀]
    dsimp [A₀, S_term]; simp only [map_add, map_one]; ring
  have hu_mod9 : ∃ q₉ : 𝓞 K,
      u - 1 = (ι₀ (A₀ ^ M - 1) + 3 * ι₀ ((M : 𝓞 K₀) * A₀ ^ (M - 1)) * S_term) + 9 * q₉ := by
    have hbin : ∃ q' : 𝓞 K,
        (ι₀ A₀ + 3 * (S_term + 3 * g₀)) ^ M =
          (ι₀ A₀) ^ M + 3 * (M : 𝓞 K) * (ι₀ A₀) ^ (M - 1) * (S_term + 3 * g₀) + 9 * q' := by
      rw [add_comm, add_pow]
      have h0mem : (0 : ℕ) ∈ Finset.range (M + 1) := Finset.mem_range.mpr (by omega)
      have h1mem : (1 : ℕ) ∈ (Finset.range (M + 1)).erase 0 :=
        Finset.mem_erase.mpr ⟨by omega, Finset.mem_range.mpr (by omega)⟩
      rw [← Finset.add_sum_erase _ _ h0mem, ← Finset.add_sum_erase _ _ h1mem]
      have hrest : ((Finset.range (M + 1)).erase 0).erase 1 =
          (Finset.range (M + 1)).filter (2 ≤ ·) := by
        ext i; simp only [Finset.mem_erase, Finset.mem_range, Finset.mem_filter]; omega
      rw [hrest]
      refine ⟨∑ i ∈ (Finset.range (M + 1)).filter (2 ≤ ·),
        3 ^ (i - 2) * (S_term + 3 * g₀) ^ i * (ι₀ A₀) ^ (M - i) * (M.choose i : 𝓞 K), ?_⟩
      rw [Finset.mul_sum]
      have ht0 : (3 * (S_term + 3 * g₀)) ^ 0 * (ι₀ A₀) ^ (M - 0) * (M.choose 0 : 𝓞 K) =
          (ι₀ A₀) ^ M := by simp
      have ht1 : (3 * (S_term + 3 * g₀)) ^ 1 * (ι₀ A₀) ^ (M - 1) * (M.choose 1 : 𝓞 K) =
          3 * (M : 𝓞 K) * (ι₀ A₀) ^ (M - 1) * (S_term + 3 * g₀) := by
        simp [Nat.choose_one_right]; ring
      rw [ht0, ht1, ← add_assoc]
      congr 1
      refine Finset.sum_congr rfl fun i hi => ?_
      have hi2 : 2 ≤ i := (Finset.mem_filter.mp hi).2
      have h3i : (3 : 𝓞 K) ^ i = 9 * 3 ^ (i - 2) := by
        have : i = (i - 2) + 2 := by omega
        conv_lhs => rw [this, pow_add]
        ring
      rw [mul_pow, h3i]; ring
    obtain ⟨q', hq'⟩ := hbin
    refine ⟨(M : 𝓞 K) * (ι₀ A₀) ^ (M - 1) * g₀ + q', ?_⟩
    have hu_eq : u = (ι₀ A₀ + 3 * (S_term + 3 * g₀)) ^ M := by
      dsimp [u]; rw [pow_mul, hstep1]
    rw [hu_eq, hq']
    simp only [map_sub, map_pow, map_one, map_mul, map_natCast]
    ring
  obtain ⟨q₉, hq₉⟩ := hu_mod9
  have hS_rewrite : S_term = ι₀ (α - 2 * α ^ 2) + ι₀ (α - α ^ 2) * (ζ₃ - 1) := by
    dsimp [S_term]
    simp only [map_sub, map_mul, map_ofNat, map_pow]
    have hζ₂ : ζ₃ ^ 2 = -1 - ζ₃ := by linear_combination hζ₃_cyc
    rw [hζ₂]; ring
  set w₀ : 𝓞 K₀ := (M : 𝓞 K₀) * A₀ ^ (M - 1)
  set B₀ : 𝓞 K₀ := (A₀ ^ M - 1) + 3 * w₀ * (α - 2 * α ^ 2)
  set B₁ : 𝓞 K₀ := 3 * w₀ * (α - α ^ 2)
  have hu_decomp : u - 1 = (ι₀ B₀ + ι₀ B₁ * (ζ₃ - 1)) + 9 * q₉ := by
    rw [hq₉, hS_rewrite]
    dsimp [B₀, B₁, w₀]
    simp only [map_add, map_mul, map_ofNat]
    ring
  have hA₀M_mem : A₀ ^ M - 1 ∈ P₀ := by
    have h1 : ι₀ (A₀ ^ M - 1) ∈ P := by
      have heq : ι₀ (A₀ ^ M - 1) = (u - 1) - 3 * (ι₀ w₀ * S_term + 3 * q₉) := by
        rw [hq₉]; dsimp [w₀]; ring
      rw [heq]
      exact Ideal.sub_mem _ hu_memP (Ideal.mul_mem_right _ _ h3memP)
    exact h1
  have hA₀_not : A₀ ∉ P₀ := fun h => by
    have hp : A₀ ^ M ∈ P₀ := Ideal.pow_mem_of_mem _ h M hM_pos
    have h1 : (1 : 𝓞 K₀) ∈ P₀ := by
      have : (1 : 𝓞 K₀) = A₀ ^ M - (A₀ ^ M - 1) := by ring
      rw [this]; exact Ideal.sub_mem _ hp hA₀M_mem
    exact hP₀.ne_top (Ideal.eq_top_of_isUnit_mem P₀ h1 isUnit_one)
  have hM_not : (M : 𝓞 K₀) ∉ P₀ := fun hMm => by
    have h3M' : ¬ (3 : ℤ) ∣ (M : ℤ) := by exact_mod_cast h3M
    obtain ⟨a₁, b₁, hab₁⟩ := Int.prime_three.coprime_iff_not_dvd.mpr h3M'
    have h1 : (1 : 𝓞 K₀) ∈ P₀ := by
      have hcast := congrArg (Int.cast (R := 𝓞 K₀)) hab₁
      push_cast at hcast; rw [← hcast]
      exact Ideal.add_mem _ (Ideal.mul_mem_left _ _ h3memP₀) (Ideal.mul_mem_left _ _ hMm)
    exact hP₀.ne_top (Ideal.eq_top_of_isUnit_mem P₀ h1 isUnit_one)
  have hα_not : α ∉ P₀ := fun h => by
    have h1 : (1 : 𝓞 K₀) ∈ P₀ := by rw [← hαM]; exact Ideal.pow_mem_of_mem _ h M hM_pos
    exact hP₀.ne_top (Ideal.eq_top_of_isUnit_mem P₀ h1 isUnit_one)
  have h1mα_not : 1 - α ∉ P₀ := fun h => by
    have hsum0 : ∑ i ∈ Finset.range M, α ^ i = 0 := by
      have hmul : (α - 1) * ∑ i ∈ Finset.range M, α ^ i = 0 := by
        rw [mul_comm, geom_sum_mul, hαM, sub_self]
      exact (mul_eq_zero.mp hmul).resolve_left (sub_ne_zero.mpr hα_ne1)
    have hMm : (M : 𝓞 K₀) ∈ P₀ := by
      have hdiff : (M : 𝓞 K₀) - ∑ i ∈ Finset.range M, α ^ i ∈ P₀ := by
        have h1 : (M : 𝓞 K₀) = ∑ _i ∈ Finset.range M, (1 : 𝓞 K₀) := by simp
        rw [h1, ← Finset.sum_sub_distrib]
        refine Ideal.sum_mem P₀ fun i _ => ?_
        have hfac : (1 : 𝓞 K₀) - α ^ i = (1 - α) * ∑ m ∈ Finset.range i, α ^ m := by
          rw [mul_comm, show 1 - α = -(α - 1) by ring, mul_neg, geom_sum_mul]; ring
        rw [hfac]; exact Ideal.mul_mem_right _ _ h
      rwa [hsum0, sub_zero] at hdiff
    exact hM_not hMm
  have hw₀_not : w₀ ∉ P₀ := fun h => by
    rcases hP₀.mem_or_mem h with h1 | h2
    · exact hM_not h1
    · exact hA₀_not (hP₀.mem_of_pow_mem _ h2)
  have hα_diff_not : w₀ * (α - α ^ 2) ∉ P₀ := fun h => by
    have hfac : w₀ * (α - α ^ 2) = w₀ * (α * (1 - α)) := by ring
    rw [hfac] at h
    rcases hP₀.mem_or_mem h with h1 | h2
    · exact hw₀_not h1
    · rcases hP₀.mem_or_mem h2 with h3' | h4'
      · exact hα_not h3'
      · exact h1mα_not h4'
  have hB₁_ne : ι₀ B₁ * (ζ₃ - 1) ≠ 0 := by
    have h1 : ι₀ (w₀ * (α - α ^ 2)) ≠ 0 := fun h0 =>
      hα_diff_not (by show ι₀ (w₀ * (α - α ^ 2)) ∈ P; rw [h0]; exact P.zero_mem)
    have hB₁_eq : ι₀ B₁ = 3 * ι₀ (w₀ * (α - α ^ 2)) := by
      dsimp [B₁]; simp only [map_mul, map_ofNat]; ring
    rw [hB₁_eq]
    exact mul_ne_zero (mul_ne_zero h3ne h1) (sub_ne_zero.mpr hζ₃_ne1)
  have hB₁_val : pval P (ι₀ B₁ * (ζ₃ - 1)) = e + pval P (ζ₃ - 1) := by
    have hB₁_eq : ι₀ B₁ = 3 * ι₀ (w₀ * (α - α ^ 2)) := by
      dsimp [B₁]; simp only [map_mul, map_ofNat]; ring
    have h1_not : ι₀ (w₀ * (α - α ^ 2)) ∉ P := hα_diff_not
    have h1_ne : ι₀ (w₀ * (α - α ^ 2)) ≠ 0 := fun h0 => h1_not (h0 ▸ P.zero_mem)
    rw [hB₁_eq, pval_mul (mul_ne_zero h3ne h1_ne) (sub_ne_zero.mpr hζ₃_ne1),
      pval_mul h3ne h1_ne, pval_eq_zero_of_not_mem hP hPne h1_not, add_zero]
  have hmain_bound : (ι₀ B₀ + ι₀ B₁ * (ζ₃ - 1)) ≠ 0 ∧
      e ≤ pval P (ι₀ B₀ + ι₀ B₁ * (ζ₃ - 1)) ∧
      pval P (ι₀ B₀ + ι₀ B₁ * (ζ₃ - 1)) ≤ e + pval P (ζ₃ - 1) := by
    by_cases hB₀0 : B₀ = 0
    · rw [hB₀0, map_zero, zero_add]
      refine ⟨hB₁_ne, by omega, by omega⟩
    · have hB₀_memP₀ : B₀ ∈ P₀ := Ideal.add_mem _ hA₀M_mem
        (Ideal.mul_mem_right _ _ (Ideal.mul_mem_right _ _ h3memP₀))
      have hP₀ne : P₀ ≠ 0 := fun h0 => by
        have : (3 : 𝓞 K₀) ≠ 0 := by norm_num
        exact this (by simpa [h0] using h3memP₀)
      have hB₀_val0 : 1 ≤ pval P₀ B₀ := pval_pos_of_mem hP₀ hP₀ne hB₀0 hB₀_memP₀
      have hB₀_valP : pval P (ι₀ B₀) = pval P₀ B₀ * e :=
        pval_map_eq_mul ι₀ hι₀_inj hP hPne h3ne hP₀_three hB₀0
      have hιB₀_ne : ι₀ B₀ ≠ 0 := fun h0 => hB₀0 (hι₀_inj (by rw [h0, map_zero]))
      have hval_ne : pval P (ι₀ B₀) ≠ pval P (ι₀ B₁ * (ζ₃ - 1)) := by
        intro heq
        have h2eq : 2 * pval P (ι₀ B₀) = 2 * pval P (ι₀ B₁ * (ζ₃ - 1)) := by omega
        rw [hB₀_valP, hB₁_val] at h2eq
        have h3e : 2 * (e + pval P (ζ₃ - 1)) = 3 * e := by omega
        rw [h3e] at h2eq
        have hdiv : (2 * pval P₀ B₀) * e = 3 * e := by linarith
        have h23 : 2 * pval P₀ B₀ = 3 := Nat.eq_of_mul_eq_mul_right (by omega) hdiv
        omega
      rcases lt_or_gt_of_ne hval_ne with hlt | hgt
      · have hres := pval_add_eq_of_lt hP hPne hιB₀_ne hB₁_ne hlt
        refine ⟨hres.1, ?_, by omega⟩
        rw [hres.2, hB₀_valP]
        exact Nat.le_mul_of_pos_left e hB₀_val0
      · have hres := pval_add_eq_of_lt hP hPne hB₁_ne hιB₀_ne hgt
        rw [add_comm] at hres
        refine ⟨hres.1, by omega, by omega⟩
  have h9_mem : 9 * q₉ ∈ P ^ (pval P (ι₀ B₀ + ι₀ B₁ * (ζ₃ - 1)) + 1) := by
    have h9_in_2e : (9 : 𝓞 K) ∈ P ^ (2 * e) := by
      have h9eq : (9 : 𝓞 K) = 3 ^ 2 := by norm_num
      have h9ne : (9 : 𝓞 K) ≠ 0 := by norm_num
      rw [← pval_ge_iff hP hPne h9ne (2 * e), h9eq, pval_pow h3ne 2]
    have hlt2e : pval P (ι₀ B₀ + ι₀ B₁ * (ζ₃ - 1)) + 1 ≤ 2 * e := by omega
    exact Ideal.mul_mem_right q₉ _ (Ideal.pow_le_pow_right hlt2e h9_in_2e)
  have hu_res := pval_add_eq_left_of_mem_pow hP hPne hmain_bound.1 h9_mem
  rw [← hu_decomp] at hu_res
  have hlte := pval_pow_three_pow_sub_one hP hPne h3ne h3memP hu_res.1 (by omega) (k - r)
  have heqN : u ^ (3 ^ (k - r)) - 1 = (ι₀ η * ξ + 1) ^ N - 1 := by
    dsimp [u]; rw [← pow_mul, ← hN_split]
  rw [heqN] at hlte
  refine ⟨hlte.1, ?_⟩
  rw [hlte.2, hu_res.2]
  have hkr : k - r + 1 ≤ k := by omega
  have hle1 : (k - r + 1) * e ≤ k * e := Nat.mul_le_mul_right e hkr
  have hle2 : pval P (ζ₃ - 1) ≤ e := by omega
  nlinarith

private lemma eta_add_one_pow_M_ne_one {M : ℕ} (hM_pos : 0 < M) (h3M : ¬ 3 ∣ M)
    {K₀ : Type*} [Field K₀] [NumberField K₀]
    {η : 𝓞 K₀} (hηM : η ^ M = 1) (hη1 : η ≠ 1) : (η + 1) ^ M - 1 ≠ 0 := by
  intro h0
  have h1 : (η + 1) ^ M = 1 := sub_eq_zero.mp h0
  obtain ⟨φ⟩ := (inferInstance : Nonempty (K₀ →+* ℂ))
  have h1c : (φ (η : K₀)) ^ M = 1 := by
    rw [← map_pow]
    have hηK : algebraMap (𝓞 K₀) K₀ η ^ M = 1 := by
      rw [← map_pow, hηM, map_one]
    exact (congrArg φ hηK).trans (map_one φ)
  have h2c : (φ (η : K₀) + 1) ^ M = 1 := by
    have h1K : ((η : K₀) + 1) ^ M = 1 := by
      have := congrArg (algebraMap (𝓞 K₀) K₀) h1
      simpa using this
    rw [← map_one φ, ← map_add, ← map_pow, h1K, map_one]
  have n1 := Complex.norm_eq_one_of_pow_eq_one h1c hM_pos.ne'
  have n2 := Complex.norm_eq_one_of_pow_eq_one h2c hM_pos.ne'
  have s1 : Complex.normSq (φ (η : K₀)) = 1 := by rw [← Complex.sq_norm, n1]; norm_num
  have s2 : Complex.normSq (φ (η : K₀) + 1) = 1 := by rw [← Complex.sq_norm, n2]; norm_num
  rw [Complex.normSq_apply] at s1 s2
  simp only [Complex.add_re, Complex.add_im, Complex.one_re, Complex.one_im, add_zero] at s2
  set a : ℝ := (φ (η : K₀)).re
  set b : ℝ := (φ (η : K₀)).im
  have ha : a = -1 / 2 := by linarith
  have hb2 : b * b = 3 / 4 := by
    have : a * a = 1 / 4 := by rw [ha]; norm_num
    linarith
  have hsq : φ (η : K₀) ^ 2 + φ (η : K₀) + 1 = 0 := by
    apply Complex.ext
    · simp only [sq, Complex.add_re, Complex.mul_re, Complex.one_re, Complex.zero_re]
      change a * a - b * b + a + 1 = 0
      rw [ha, hb2]; norm_num
    · simp only [sq, Complex.add_im, Complex.mul_im, Complex.one_im, Complex.zero_im, add_zero]
      change a * b + b * a + b = 0
      rw [ha]; ring
  have h3c : (φ (η : K₀)) ^ 3 = 1 := by
    have : (φ (η : K₀)) ^ 3 - 1 = (φ (η : K₀) - 1) * (φ (η : K₀) ^ 2 + φ (η : K₀) + 1) := by ring
    rw [hsq, mul_zero] at this
    exact sub_eq_zero.mp this
  have hη3 : η ^ 3 = 1 := by
    apply ok_ext
    apply φ.injective
    rw [map_pow, map_one, map_pow, map_one]
    exact h3c
  exact hη1 (eq_one_of_pow_eq_one_of_coprime hη3 hηM
    (Nat.prime_three.coprime_iff_not_dvd.mpr h3M))

private lemma case_p_eq_three {N : ℕ} (hN : 0 < N) (h3 : 3 ∣ N) :
    (Nat.card (RingAt N)).factorization 3 ≤ (N.factorization 3 + 2) * N := by
  classical
  haveI : NeZero N := ⟨hN.ne'⟩
  set k := N.factorization 3
  have hk : 1 ≤ k := Nat.Prime.factorization_pos_of_dvd Nat.prime_three hN.ne' h3
  set M := N / 3 ^ k
  have hN_eq : N = 3 ^ k * M := (Nat.mul_div_cancel' (Nat.ordProj_dvd N 3)).symm
  have h3M : ¬ 3 ∣ M := by
    intro hd
    have hdv : 3 ^ (k + 1) ∣ N := by
      rw [hN_eq, pow_succ]; exact mul_dvd_mul_left (3 ^ k) hd
    have := (Nat.Prime.pow_dvd_iff_le_factorization Nat.prime_three hN.ne').mp hdv
    omega
  have hM_pos : 0 < M := by
    by_contra h0
    have hM0 : M = 0 := Nat.eq_zero_of_not_pos h0
    rw [hM0, mul_zero] at hN_eq; exact hN.ne' hN_eq
  haveI : NeZero M := ⟨hM_pos.ne'⟩
  -- Define Q(X) = ∑_{j < M} (X^(3^k))^j and F(X) = Q(X) * ((X - 1)^N - 1) + (X^(3^k) - 1) * ((X + 1)^N - 1)
  let Q : ℤ[X] := ∑ j ∈ Finset.range M, (X ^ (3 ^ k) : ℤ[X]) ^ j
  let F : ℤ[X] := Q * ((X - 1) ^ N - 1) + (X ^ (3 ^ k) - 1) * ((X + 1) ^ N - 1)
  have hF_mem : F ∈ powerRelations N := by
    refine Ideal.add_mem _ ?_ ?_
    · exact Ideal.mul_mem_left _ Q
        (Ideal.subset_span (Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ (Set.mem_singleton _))))
    · exact Ideal.mul_mem_left _ (X ^ (3 ^ k) - 1)
        (Ideal.subset_span (Set.mem_insert_of_mem _ (Set.mem_insert _ _)))
  -- Work in K = CyclotomicField N ℚ and K₀ = CyclotomicField M ℚ
  haveI : NeZero (N : ℚ) := ⟨Nat.cast_ne_zero.mpr hN.ne'⟩
  haveI : NeZero (M : ℚ) := ⟨Nat.cast_ne_zero.mpr hM_pos.ne'⟩
  haveI : IsCyclotomicExtension {N} ℚ (CyclotomicField N ℚ) :=
    CyclotomicField.isCyclotomicExtension N ℚ
  haveI : IsCyclotomicExtension {M} ℚ (CyclotomicField M ℚ) :=
    CyclotomicField.isCyclotomicExtension M ℚ
  let K := CyclotomicField N ℚ
  let K₀ := CyclotomicField M ℚ
  let hζ : IsPrimitiveRoot (IsCyclotomicExtension.zeta N ℚ K) N :=
    IsCyclotomicExtension.zeta_spec N ℚ K
  let ζ : 𝓞 K := ⟨IsCyclotomicExtension.zeta N ℚ K,
    isIntegral_of_pow_one hN.ne' hζ.pow_eq_one⟩
  -- Embed K₀ →ₐ[ℚ] K via ζ^(3^k)
  let hζ₀ : IsPrimitiveRoot (IsCyclotomicExtension.zeta M ℚ K₀) M :=
    IsCyclotomicExtension.zeta_spec M ℚ K₀
  let z₀ : 𝓞 K₀ := ⟨IsCyclotomicExtension.zeta M ℚ K₀,
    isIntegral_of_pow_one hM_pos.ne' hζ₀.pow_eq_one⟩
  have hζM_prim : IsPrimitiveRoot ((ζ : K) ^ (3 ^ k)) M := hζ.pow hN hN_eq
  have hζN : ζ ^ N = 1 := ok_ext (by rw [map_pow, map_one]; exact hζ.pow_eq_one)
  have hz₀M : z₀ ^ M = 1 := ok_ext (by rw [map_pow, map_one]; exact hζ₀.pow_eq_one)
  let pb₀ : PowerBasis ℚ K₀ := hζ₀.powerBasis ℚ
  have hpb₀_gen : pb₀.gen = (z₀ : K₀) := IsPrimitiveRoot.powerBasis_gen ℚ hζ₀
  have hmin₀_eval : Polynomial.aeval ((ζ : K) ^ (3 ^ k)) (minpoly ℚ pb₀.gen) = 0 := by
    have hcyc : minpoly ℚ pb₀.gen = Polynomial.cyclotomic M ℚ := by
      rw [hpb₀_gen]
      refine (minpoly.eq_of_irreducible_of_monic (Polynomial.cyclotomic.irreducible_rat hM_pos) ?_
        (Polynomial.cyclotomic.monic M ℚ)).symm
      rw [Polynomial.aeval_def, Polynomial.eval₂_eq_eval_map, Polynomial.map_cyclotomic]
      exact hζ₀.isRoot_cyclotomic hM_pos
    rw [hcyc, Polynomial.aeval_def, Polynomial.eval₂_eq_eval_map, Polynomial.map_cyclotomic]
    exact hζM_prim.isRoot_cyclotomic hM_pos
  let ιK : K₀ →ₐ[ℚ] K := pb₀.lift ((ζ : K) ^ (3 ^ k)) hmin₀_eval
  have hιK_z₀ : ιK (z₀ : K₀) = (ζ : K) ^ (3 ^ k) := by
    rw [← hpb₀_gen]; exact pb₀.lift_gen _ _
  let ι₀ : 𝓞 K₀ →+* 𝓞 K :=
    { toFun := fun x => ⟨ιK (x : K₀), x.2.map ιK⟩
      map_one' := Subtype.ext (map_one ιK)
      map_mul' := fun x y => Subtype.ext (map_mul ιK _ _)
      map_zero' := Subtype.ext (map_zero ιK)
      map_add' := fun x y => Subtype.ext (map_add ιK _ _) }
  have hι₀_inj : Function.Injective ι₀ := fun x y h =>
    Subtype.ext (ιK.injective (congrArg Subtype.val h))
  have hι₀_z₀ : ι₀ z₀ = ζ ^ (3 ^ k) := Subtype.ext hιK_z₀
  -- Pick a maximal ideal P of 𝓞 K containing 3
  have h3_ne_top : Ideal.span {(3 : 𝓞 K)} ≠ ⊤ := by
    intro htop
    have h1 : (1 : 𝓞 K) ∈ Ideal.span {(3 : 𝓞 K)} := htop ▸ Submodule.mem_top
    obtain ⟨u, hu⟩ := Ideal.mem_span_singleton.mp h1
    have h1K : (3 : K) * (u : K) = 1 := by
      have h := congrArg (algebraMap (𝓞 K) K) hu.symm
      rw [map_mul, map_ofNat, map_one] at h
      exact h
    have hn := congrArg (Algebra.norm ℚ) h1K
    rw [map_mul, map_one] at hn
    have h3n : Algebra.norm ℚ (3 : K) = (3 : ℚ) ^ Module.finrank ℚ K := by
      simpa using Algebra.norm_algebraMap (R := ℚ) (S := K) (3 : ℚ)
    rw [h3n] at hn
    obtain ⟨q, hq⟩ := IsIntegrallyClosed.isIntegral_iff.mp (Algebra.isIntegral_norm ℚ u.2)
    have hZ : (3 : ℤ) ^ Module.finrank ℚ K * q = 1 := by
      have h1 : algebraMap ℤ ℚ ((3 : ℤ) ^ Module.finrank ℚ K * q) = 1 := by
        rw [map_mul, map_pow, map_ofNat, hq]
        exact hn
      exact Int.cast_injective (α := ℚ) (h1.trans (Int.cast_one (R := ℚ)).symm)
    have hfin_pos : 0 < Module.finrank ℚ K := Module.finrank_pos
    have h3dvd : (3 : ℤ) ∣ 1 := by
      have h3p : (3 : ℤ) ∣ (3 : ℤ) ^ Module.finrank ℚ K := dvd_pow_self 3 hfin_pos.ne'
      exact h3p.trans ⟨q, hZ.symm⟩
    norm_num at h3dvd
  obtain ⟨P, hPmax, h3leP⟩ := Ideal.exists_le_maximal (Ideal.span {(3 : 𝓞 K)}) h3_ne_top
  have hP : P.IsPrime := hPmax.isPrime
  have h3memP : (3 : 𝓞 K) ∈ P := h3leP (Ideal.subset_span rfl)
  have h3ne : (3 : 𝓞 K) ≠ 0 := by norm_num
  have hPne : P ≠ 0 := fun h0 => h3ne (by simpa [h0] using h3memP)
  set e := pval P (3 : 𝓞 K)
  have he_pos : 1 ≤ e := pval_pos_of_mem hP hPne h3ne h3memP
  set P₀ := Ideal.comap ι₀ P
  have hP₀ : P₀.IsPrime := Ideal.comap_isPrime ι₀ P
  have h3memP₀ : (3 : 𝓞 K₀) ∈ P₀ := by show ι₀ 3 ∈ P; rw [map_ofNat]; exact h3memP
  have hP₀_three : pval P₀ (3 : 𝓞 K₀) = 1 := cyclotomic_pval_three_eq_one hM_pos h3M hP₀ h3memP₀
  -- Key rootwise bound: for every j : Fin N, aeval (ζ^j) F ≠ 0 and pval P (aeval (ζ^j) F) ≤ (k + 1) * e
  have hroot_bound : ∀ j : Fin N,
      Polynomial.aeval (ζ ^ j.val) F ≠ 0 ∧ pval P (Polynomial.aeval (ζ ^ j.val) F) ≤ (k + 1) * e := by
    intro j
    -- Split ζ^j = ι₀(η) * ξ with η : 𝓞 K₀ (η^M = 1) and ξ : 𝓞 K (ξ^(3^k) = 1)
    have hcop_kM : Nat.Coprime (3 ^ k) M :=
      (Nat.prime_three.coprime_iff_not_dvd.mpr h3M).pow_left k
    -- Find a, b : ℕ with a * M ≡ j [MOD 3^k] and b * 3^k ≡ j [MOD M] via Bezout on 3^k and M
    have hbez : ∃ a b : ℕ, (a * M + b * 3 ^ k) % N = j.val % N := by
      have h1 : IsCoprime (M : ℤ) (3 ^ k : ℤ) := by
        exact_mod_cast hcop_kM.symm.isCoprime
      obtain ⟨u, v, huv⟩ := h1
      let a := Int.toNat ((u * j.val) % N + N)
      let b := Int.toNat ((v * j.val) % N + N)
      refine ⟨a, b, ?_⟩
      have ha : (a : ℤ) ≡ u * j.val [ZMOD N] := by
        dsimp [a]
        have hpos : 0 ≤ (u * j.val) % N + N := by
          have := Int.emod_nonneg (u * j.val) (by omega : (N : ℤ) ≠ 0)
          omega
        rw [Int.toNat_of_nonneg hpos]
        exact (Int.ModEq.add_right N (Int.mod_modEq _ _)).trans (by simp [Int.ModEq])
      have hb : (b : ℤ) ≡ v * j.val [ZMOD N] := by
        dsimp [b]
        have hpos : 0 ≤ (v * j.val) % N + N := by
          have := Int.emod_nonneg (v * j.val) (by omega : (N : ℤ) ≠ 0)
          omega
        rw [Int.toNat_of_nonneg hpos]
        exact (Int.ModEq.add_right N (Int.mod_modEq _ _)).trans (by simp [Int.ModEq])
      have hsum : ((a * M + b * 3 ^ k : ℕ) : ℤ) ≡ (j.val : ℤ) [ZMOD N] := by
        push_cast
        calc (a : ℤ) * M + (b : ℤ) * 3 ^ k
            ≡ (u * j.val) * M + (v * j.val) * 3 ^ k [ZMOD N] :=
              (ha.mul_right _).add (hb.mul_right _)
          _ = (u * M + v * 3 ^ k) * j.val := by ring
          _ = j.val := by rw [huv, one_mul]
      exact Int.ofNat.inj (by simpa [Int.ModEq] using hsum)
    obtain ⟨a, b, hab⟩ := hbez
    let η : 𝓞 K₀ := z₀ ^ b
    let ξ : 𝓞 K := ζ ^ (a * M)
    have hηM : η ^ M = 1 := by
      dsimp [η]; rw [← pow_mul, mul_comm, pow_mul, hz₀M, one_pow]
    have hξ3k : ξ ^ (3 ^ k) = 1 := by
      dsimp [ξ]
      rw [← pow_mul, show a * M * 3 ^ k = N * a by rw [hN_eq]; ring, pow_mul, hζN, one_pow]
    have hζj_eq : ζ ^ j.val = ι₀ η * ξ := by
      dsimp [η, ξ]
      rw [map_pow, hι₀_z₀, ← pow_mul, ← pow_add]
      have hpow_mod : ∀ m : ℕ, ζ ^ m = ζ ^ (m % N) := fun m => by
        conv_lhs => rw [← Nat.div_add_mod m N, pow_add, pow_mul, hζN, one_pow, one_mul]
      rw [hpow_mod j.val, hpow_mod (3 ^ k * b + a * M)]
      congr 1
      rw [show 3 ^ k * b + a * M = a * M + b * 3 ^ k by ring, hab]
    have hζj_3k : (ζ ^ j.val) ^ (3 ^ k) = ι₀ (η ^ (3 ^ k)) := by
      rw [hζj_eq, mul_pow, hξ3k, mul_one, ← map_pow]
    -- Case 1: η = 1 (so (ζ^j)^(3^k) = 1)
    by_cases hη1 : η = 1
    · have hpow1 : (ζ ^ j.val) ^ (3 ^ k) = 1 := by rw [hζj_3k, hη1, one_pow, map_one]
      have hQ_eval : Polynomial.aeval (ζ ^ j.val) Q = (M : 𝓞 K) := by
        dsimp [Q]
        simp [map_sum, map_pow, hpow1]
      have hF_eval : Polynomial.aeval (ζ ^ j.val) F = (M : 𝓞 K) * ((ξ - 1) ^ N - 1) := by
        dsimp [F]
        simp only [map_add, map_mul, map_sub, map_pow, Polynomial.aeval_X, map_one,
          hQ_eval, hpow1, sub_self, zero_mul, add_zero]
        rw [hζj_eq, hη1, map_one, one_mul]
      rw [hF_eval]
      -- ξ - 1 ∈ P because (ξ - 1)^(3^k) ≡ ξ^(3^k) - 1 = 0 (mod 3)
      have hξm1_mem : ξ - 1 ∈ P := by
        -- Show (ξ - 1)^3 ∈ P by induction: (a - b)^3 = a^3 - b^3 - 3ab(a-b)
        have hstep : ∀ s : ℕ, (ξ - 1) ^ (3 ^ s) - (ξ ^ (3 ^ s) - 1) ∈ P := by
          intro s
          induction s with
          | zero => simp
          | succ s ih =>
            have hcube : ∀ x y : 𝓞 K, (x - y) ^ 3 - (x ^ 3 - y ^ 3) ∈ P := fun x y => by
              have : (x - y) ^ 3 - (x ^ 3 - y ^ 3) = 3 * (-x * y * (x - y)) := by ring
              rw [this]; exact Ideal.mul_mem_right _ _ h3memP
            have h1 : ((ξ - 1) ^ (3 ^ s)) ^ 3 - (ξ ^ (3 ^ s) - 1) ^ 3 ∈ P := by
              have hfac : ∀ u v : 𝓞 K, u - v ∈ P → u ^ 3 - v ^ 3 ∈ P := fun u v huv => by
                have : u ^ 3 - v ^ 3 = (u - v) * (u ^ 2 + u * v + v ^ 2) := by ring
                rw [this]; exact Ideal.mul_mem_right _ _ huv
              exact hfac _ _ ih
            have h2 := hcube (ξ ^ (3 ^ s)) 1
            simp only [one_pow] at h2
            rw [pow_succ, pow_mul, pow_mul]
            have : ((ξ - 1) ^ 3 ^ s) ^ 3 - ((ξ ^ 3 ^ s) ^ 3 - 1) =
                (((ξ - 1) ^ 3 ^ s) ^ 3 - (ξ ^ 3 ^ s - 1) ^ 3) +
                ((ξ ^ 3 ^ s - 1) ^ 3 - ((ξ ^ 3 ^ s) ^ 3 - 1)) := by ring
            rw [this]
            exact Ideal.add_mem _ h1 h2
        have hk_mem := hstep k
        rw [hξ3k, sub_self, sub_zero] at hk_mem
        exact hP.mem_of_pow_mem (3 ^ k) hk_mem
      have hval_not : (M : 𝓞 K) * ((ξ - 1) ^ N - 1) ∉ P := by
        intro hmem
        rcases hP.mem_or_mem hmem with hMm | hξm
        · have h3M' : ¬ (3 : ℤ) ∣ (M : ℤ) := by exact_mod_cast h3M
          obtain ⟨u, v, huv⟩ := Int.prime_three.coprime_iff_not_dvd.mpr h3M'
          have h1 : (1 : 𝓞 K) ∈ P := by
            have hcast := congrArg (Int.cast (R := 𝓞 K)) huv
            push_cast at hcast
            rw [← hcast]
            exact Ideal.add_mem _ (Ideal.mul_mem_left _ _ h3memP) (Ideal.mul_mem_left _ _ hMm)
          exact hP.ne_top (Ideal.eq_top_of_isUnit_mem P h1 isUnit_one)
        · have hp : (ξ - 1) ^ N ∈ P := Ideal.pow_mem_of_mem _ hξm1_mem N hN
          have h1 : (1 : 𝓞 K) ∈ P := by
            have : (1 : 𝓞 K) = (ξ - 1) ^ N - ((ξ - 1) ^ N - 1) := by ring
            rw [this]; exact Ideal.sub_mem _ hp hξm
          exact hP.ne_top (Ideal.eq_top_of_isUnit_mem P h1 isUnit_one)
      refine ⟨fun h0 => hval_not (h0 ▸ P.zero_mem), ?_⟩
      rw [pval_eq_zero_of_not_mem hP hPne hval_not]
      exact Nat.zero_le _
    -- Case 2: η ≠ 1 (so (ζ^j)^(3^k) = ι₀(η^(3^k)) ≠ 1, hence Q(ζ^j) = 0!)
    · have hη3k_ne1 : η ^ (3 ^ k) ≠ 1 := fun heq =>
        hη1 (eq_one_of_pow_eq_one_of_coprime heq hηM
          ((Nat.prime_three.coprime_iff_not_dvd.mpr h3M).pow_left k))
      have hQ_zero : Polynomial.aeval (ζ ^ j.val) Q = 0 := by
        have hmul : ((ζ ^ j.val) ^ (3 ^ k) - 1) * Polynomial.aeval (ζ ^ j.val) Q = 0 := by
          have hgeom : ∀ t : 𝓞 K, (t - 1) * ∑ i ∈ Finset.range M, t ^ i = t ^ M - 1 := fun t => by
            simpa [mul_comm] using geom_sum_mul t M
          dsimp [Q]
          rw [map_sum]
          simp only [map_pow, Polynomial.aeval_X]
          rw [hgeom ((ζ ^ j.val) ^ (3 ^ k)), ← pow_mul, ← hN_eq]
          have hpowN : (ζ ^ j.val) ^ N = 1 := by
            rw [← pow_mul, mul_comm, pow_mul, hζN, one_pow]
          rw [hpowN, sub_self]
        have hne0 : (ζ ^ j.val) ^ (3 ^ k) - 1 ≠ 0 := by
          rw [hζj_3k, sub_ne_zero]
          intro heq
          exact hη3k_ne1 (hι₀_inj (by simpa using heq))
        exact (mul_eq_zero.mp hmul).resolve_left hne0
      have hF_eval : Polynomial.aeval (ζ ^ j.val) F =
          (ι₀ (η ^ (3 ^ k)) - 1) * ((ι₀ η * ξ + 1) ^ N - 1) := by
        dsimp [F]
        simp only [map_add, map_mul, map_sub, map_pow, Polynomial.aeval_X, map_one]
        rw [hQ_zero, zero_mul, zero_add, hζj_3k, hζj_eq, map_pow]
      rw [hF_eval]
      -- First factor: ι₀(η^(3^k)) - 1 ∉ P (since η^(3^k) - 1 divides M!)
      have hfac1_not : ι₀ (η ^ (3 ^ k)) - 1 ∉ P := by
        intro hmem
        have hmem0 : η ^ (3 ^ k) - 1 ∈ P₀ := by simpa [P₀] using hmem
        have hsum0 : ∑ i ∈ Finset.range M, (η ^ (3 ^ k)) ^ i = 0 := by
          have hmul : (η ^ (3 ^ k) - 1) * ∑ i ∈ Finset.range M, (η ^ (3 ^ k)) ^ i = 0 := by
            rw [mul_comm, geom_sum_mul, ← pow_mul, mul_comm (3 ^ k), pow_mul, hηM, one_pow, sub_self]
          exact (mul_eq_zero.mp hmul).resolve_left (sub_ne_zero.mpr hη3k_ne1)
        have hM_mem : (M : 𝓞 K₀) ∈ P₀ := by
          have hdiff : (M : 𝓞 K₀) - ∑ i ∈ Finset.range M, (η ^ (3 ^ k)) ^ i ∈ P₀ := by
            have h1 : (M : 𝓞 K₀) = ∑ _i ∈ Finset.range M, (1 : 𝓞 K₀) := by simp
            rw [h1, ← Finset.sum_sub_distrib]
            refine Ideal.sum_mem P₀ fun i _ => ?_
            have hfac : (1 : 𝓞 K₀) - (η ^ (3 ^ k)) ^ i =
                -(η ^ (3 ^ k) - 1) * ∑ m ∈ Finset.range i, (η ^ (3 ^ k)) ^ m := by
              rw [neg_mul, mul_comm, geom_sum_mul]; ring
            rw [hfac]
            exact Ideal.mul_mem_right _ _ (P₀.neg_mem hmem0)
          rwa [hsum0, sub_zero] at hdiff
        have h3M' : ¬ (3 : ℤ) ∣ (M : ℤ) := by exact_mod_cast h3M
        obtain ⟨u, v, huv⟩ := Int.prime_three.coprime_iff_not_dvd.mpr h3M'
        have h1 : (1 : 𝓞 K₀) ∈ P₀ := by
          have hcast := congrArg (Int.cast (R := 𝓞 K₀)) huv
          push_cast at hcast
          rw [← hcast]
          exact Ideal.add_mem _ (Ideal.mul_mem_left _ _ h3memP₀) (Ideal.mul_mem_left _ _ hM_mem)
        exact hP₀.ne_top (Ideal.eq_top_of_isUnit_mem P₀ h1 isUnit_one)
      have hfac1_ne : ι₀ (η ^ (3 ^ k)) - 1 ≠ 0 := fun h0 => hfac1_not (h0 ▸ P.zero_mem)
      have hfac1_val : pval P (ι₀ (η ^ (3 ^ k)) - 1) = 0 :=
        pval_eq_zero_of_not_mem hP hPne hfac1_not
      -- Second factor: (ι₀ η * ξ + 1)^N - 1
      -- Pick smallest r ≤ k such that ξ^(3^r) = 1
      have hex_r : ∃ r : ℕ, ξ ^ (3 ^ r) = 1 := ⟨k, hξ3k⟩
      set r := Nat.find hex_r
      have hr_pow : ξ ^ (3 ^ r) = 1 := Nat.find_spec hex_r
      have hr_le : r ≤ k := Nat.find_min' hex_r hξ3k
      -- Factor N = 3^r * M * 3^(k - r)
      have hN_split : N = 3 ^ r * M * 3 ^ (k - r) := by
        rw [hN_eq]
        have : 3 ^ r * 3 ^ (k - r) = 3 ^ k := by rw [← pow_add, Nat.add_sub_cancel' hr_le]
        calc 3 ^ k * M = (3 ^ r * 3 ^ (k - r)) * M := by rw [this]
          _ = 3 ^ r * M * 3 ^ (k - r) := by ring
      -- Bound second factor: either it's not in P (pval = 0) or we use u := (ι₀ η * ξ + 1)^(3^r * M)
      suffices h2 : ((ι₀ η * ξ + 1) ^ N - 1) ≠ 0 ∧
          pval P ((ι₀ η * ξ + 1) ^ N - 1) ≤ (k + 1) * e by
        refine ⟨mul_ne_zero hfac1_ne h2.1, ?_⟩
        rw [pval_mul hfac1_ne h2.1, hfac1_val, zero_add]
        exact h2.2
      by_cases hnotP : (ι₀ η * ξ + 1) ^ N - 1 ∉ P
      · exact ⟨fun h0 => hnotP (h0 ▸ P.zero_mem), by
          rw [pval_eq_zero_of_not_mem hP hPne hnotP]; exact Nat.zero_le _⟩
      push_neg at hnotP
      -- Helper: if u - 1 ∉ P, then u^(3^s) - 1 ∉ P
      have hpow_notP : ∀ (u : 𝓞 K) (s : ℕ), u - 1 ∉ P → u ^ (3 ^ s) - 1 ∉ P := by
        intro u s hu
        induction s with
        | zero => simpa using hu
        | succ s ih =>
          intro hmem
          have hcube : (u ^ (3 ^ s) - 1) ^ 3 - ((u ^ (3 ^ s)) ^ 3 - 1) ∈ P := by
            have : (u ^ (3 ^ s) - 1) ^ 3 - ((u ^ (3 ^ s)) ^ 3 - 1) =
                3 * (-u ^ (3 ^ s) * (u ^ (3 ^ s) - 1)) := by ring
            rw [this]; exact Ideal.mul_mem_right _ _ h3memP
          rw [pow_succ, pow_mul] at hmem
          have hpow3 : (u ^ (3 ^ s) - 1) ^ 3 ∈ P := by
            have : (u ^ (3 ^ s) - 1) ^ 3 =
                ((u ^ (3 ^ s) - 1) ^ 3 - ((u ^ (3 ^ s)) ^ 3 - 1)) + ((u ^ (3 ^ s)) ^ 3 - 1) := by ring
            rw [this]; exact Ideal.add_mem _ hcube hmem
          exact ih (hP.mem_of_pow_mem 3 hpow3)
      -- Split r = 0 vs 1 ≤ r
      by_cases hr0 : r = 0
      · have hξ1 : ξ = 1 := by simpa [hr0] using hr_pow
        set u₀ : 𝓞 K₀ := (η + 1) ^ M
        have hu_memP : ι₀ (u₀ - 1) ∈ P := by
          by_contra hnot
          have hnotN := hpow_notP (ι₀ u₀) k (by simpa [map_sub, map_one] using hnot)
          have heqN : (ι₀ u₀) ^ (3 ^ k) - 1 = (ι₀ η * ξ + 1) ^ N - 1 := by
            dsimp [u₀]; rw [hξ1, mul_one, ← map_one ι₀, ← map_add, ← map_pow, ← map_pow,
              ← pow_mul, mul_comm M, ← hN_eq]
          exact hnotN (heqN ▸ hnotP)
        have hu₀_memP₀ : u₀ - 1 ∈ P₀ := hu_memP
        have hu₀_ne : u₀ - 1 ≠ 0 := eta_add_one_pow_M_ne_one hM_pos h3M hηM hη1
        have hval0_ge : 1 ≤ pval P₀ (u₀ - 1) := pval_pos_of_mem hP₀ (fun h0 => by
          have : (3 : 𝓞 K₀) ≠ 0 := by norm_num
          exact this (by simpa [h0] using h3memP₀)) hu₀_ne hu₀_memP₀
        have hval0_le : pval P₀ (u₀ - 1) ≤ 1 := cyclotomic_frob_pval_le_one hM_pos h3M hP₀ h3memP₀ hηM
        have hval0_eq : pval P₀ (u₀ - 1) = 1 := by omega
        have hvalP : pval P (ι₀ u₀ - 1) = e := by
          have h1 := pval_map_eq_mul ι₀ hι₀_inj hP hPne h3ne hP₀_three hu₀_ne
          rw [map_sub, map_one] at h1
          rw [h1, show pval (Ideal.comap ι₀ P) (u₀ - 1) = 1 from hval0_eq, one_mul]
        have hιu_ne : ι₀ u₀ - 1 ≠ 0 := fun h0 => hu₀_ne (hι₀_inj (by simpa [map_sub, map_one] using h0))
        have hlte := pval_pow_three_pow_sub_one hP hPne h3ne h3memP hιu_ne (by omega) k
        have heqN : (ι₀ u₀) ^ (3 ^ k) - 1 = (ι₀ η * ξ + 1) ^ N - 1 := by
          dsimp [u₀]; rw [hξ1, mul_one, ← map_one ι₀, ← map_add, ← map_pow, ← map_pow,
            ← pow_mul, mul_comm M, ← hN_eq]
        rw [heqN, hvalP] at hlte
        refine ⟨hlte.1, ?_⟩
        rw [hlte.2]
        change e + k * e ≤ (k + 1) * e
        linarith
      -- Subcase 1 ≤ r ≤ k: delegate to root_bound_three_r_pos
      · have hr_ge1 : 1 ≤ r := by omega
        have hζ₃_ne1 : ξ ^ (3 ^ (r - 1)) ≠ 1 := fun h1 =>
          Nat.find_min hex_r (by omega : r - 1 < r) h1
        exact root_bound_three_r_pos hM_pos h3M hN_split hr_ge1 hr_le ι₀ hι₀_inj
          hP hPne h3memP hP₀_three hηM hη1 hr_pow hζ₃_ne1 hnotP
  -- Now relate det(lmul F) to ∏ j : Fin N, aeval (ζ^j) F in 𝓞 K!
  set D_det : ℤ := LinearMap.det (Algebra.lmul ℤ (AdjoinRoot (X ^ N - 1 : ℤ[X])) (AdjoinRoot.mk _ F))
  have hdet_eq : (D_det : 𝓞 K) = ∏ j : Fin N, Polynomial.aeval (ζ ^ j.val) F := by
    apply ok_ext
    rw [map_intCast, map_prod]
    have h := det_lmul_eq_prod_eval hN hζ F
    rw [h]
    refine Finset.prod_congr rfl fun j _ => ?_
    rw [← Polynomial.aeval_algebraMap_apply (R := ℤ) (A := 𝓞 K) (B := K), map_pow]
    rfl
  have hdet_ne : D_det ≠ 0 := by
    intro h0
    have hprod0 : (∏ j : Fin N, Polynomial.aeval (ζ ^ j.val) F) = 0 := by
      rw [← hdet_eq, h0, Int.cast_zero]
    obtain ⟨j, _, hj0⟩ := Finset.prod_eq_zero_iff.mp hprod0
    exact (hroot_bound j).1 hj0
  -- Nat.card (RingAt N) ∣ D_det.natAbs
  have hcard_dvd : Nat.card (RingAt N) ∣ D_det.natAbs :=
    card_ringAt_dvd_natAbs_det hN F hF_mem hdet_ne
  -- Compute pval P (D_det : 𝓞 K) = (D_det.natAbs).factorization 3 * e
  have hD_pval : pval P (D_det : 𝓞 K) = D_det.natAbs.factorization 3 * e := by
    have hDabs_ne : D_det.natAbs ≠ 0 := Int.natAbs_ne_zero.mpr hdet_ne
    set v3 := D_det.natAbs.factorization 3
    set m := D_det.natAbs / 3 ^ v3
    have hm_eq : D_det.natAbs = 3 ^ v3 * m := (Nat.mul_div_cancel' (Nat.ordProj_dvd _ 3)).symm
    have h3m : ¬ 3 ∣ m := by
      intro hd
      have hdv : 3 ^ (v3 + 1) ∣ D_det.natAbs := by
        rw [hm_eq, pow_succ]; exact mul_dvd_mul_left (3 ^ v3) hd
      have := (Nat.Prime.pow_dvd_iff_le_factorization Nat.prime_three hDabs_ne).mp hdv
      omega
    have hm_not : (m : 𝓞 K) ∉ P := fun hmP => by
      have h3m' : ¬ (3 : ℤ) ∣ (m : ℤ) := by exact_mod_cast h3m
      obtain ⟨a, b, hab⟩ := Int.prime_three.coprime_iff_not_dvd.mpr h3m'
      have h1 : (1 : 𝓞 K) ∈ P := by
        have hcast := congrArg (Int.cast (R := 𝓞 K)) hab
        push_cast at hcast; rw [← hcast]
        exact Ideal.add_mem _ (Ideal.mul_mem_left _ _ h3memP) (Ideal.mul_mem_left _ _ hmP)
      exact hP.ne_top (Ideal.eq_top_of_isUnit_mem P h1 isUnit_one)
    have hm_ne : (m : 𝓞 K) ≠ 0 := fun h0 => hm_not (h0 ▸ P.zero_mem)
    have hD_abs : pval P (D_det : 𝓞 K) = pval P (D_det.natAbs : 𝓞 K) := by
      rcases Int.natAbs_eq D_det with h | h
      · conv_lhs => rw [h]
        rw [Int.cast_natCast]
      · conv_lhs => rw [h]
        rw [Int.cast_neg, pval_neg, Int.cast_natCast]
    rw [hD_abs, hm_eq, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat,
      pval_mul (pow_ne_zero v3 h3ne) hm_ne, pval_pow h3ne v3,
      pval_eq_zero_of_not_mem hP hPne hm_not, add_zero]
  have hsum_bound : D_det.natAbs.factorization 3 * e ≤ (k + 1) * N * e := by
    rw [← hD_pval, hdet_eq, pval_prod Finset.univ _ (fun j _ => (hroot_bound j).1)]
    calc ∑ j : Fin N, pval P (Polynomial.aeval (ζ ^ j.val) F)
        ≤ ∑ _j : Fin N, (k + 1) * e := Finset.sum_le_sum fun j _ => (hroot_bound j).2
      _ = N * ((k + 1) * e) := by simp
      _ = (k + 1) * N * e := by ring
  have hD_le : D_det.natAbs.factorization 3 ≤ (k + 1) * N :=
    Nat.le_of_mul_le_mul_right hsum_bound he_pos
  haveI : Finite (RingAt N) := finite_ringAt hN
  have hcard_le_D : (Nat.card (RingAt N)).factorization 3 ≤ D_det.natAbs.factorization 3 :=
    (Nat.factorization_le_iff_dvd Nat.card_pos.ne' (Int.natAbs_ne_zero.mpr hdet_ne)).mpr hcard_dvd 3
  calc (Nat.card (RingAt N)).factorization 3 ≤ D_det.natAbs.factorization 3 := hcard_le_D
    _ ≤ (k + 1) * N := hD_le
    _ ≤ (k + 2) * N := Nat.mul_le_mul_right N (by omega)

theorem main : OMA.R_arxiv_2607_15741_R1_H2_R1.H1 := by
  intro N hN h6 p hp hp5 hpN
  have hp_cases : p = 2 ∨ p = 3 := by
    have hp2 := hp.two_le
    interval_cases p
    · exact Or.inl rfl
    · exact Or.inr rfl
    · exfalso; exact absurd hp (by decide)
  rcases hp_cases with rfl | rfl
  · exact case_p_eq_two hN hpN
  · exact case_p_eq_three hN hpN

end OMA.P_arxiv_2607_15741_R1_H2_R1_H1

theorem OMA.solution : OMA.R_arxiv_2607_15741_R1_H2_R1.H1 :=
  OMA.P_arxiv_2607_15741_R1_H2_R1_H1.main
