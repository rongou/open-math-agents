import OMAReductions.R_arxiv_2607_15741_R1_H2_R1
import Mathlib

/-!
# Proof of `arxiv-2607.15741.R1.H2.R1.H2`

For `N > 0` with `6 ∣ N` and any prime `p ≥ 5` dividing `N`, we prove
`(Nat.card (RingAt N)).factorization p ≤ (N.factorization p + 2) * N`.

Write `N = p^k * m` with `k ≥ 1`, `p ∤ m`, and let `M = v_p(|RingAt N|) + 3`.
Base-changing `RingAt N / p^M` to the unramified local extension `S = AdjoinRoot h`
over `ZMod (p^M)` with residue field `F = SplittingField (X^m - 1)` of degree `f`,
Frobenius `σ`, and `m` Teichmüller roots of unity `ω` (all powers of a primitive
`m`-th root `ζ`), we split `X^N - 1 = ∏_{ω} (X^{p^k} - C ((ω^b)^{p^k}))` and
factor each `X^{p^k} - 1 = (X - 1) ∏_{r=1}^k Φ_r(X)`:

1. For every `1 ≤ r ≤ k` and every `ω`, expanding `(ω X + 1)^{p^r m} - 1 = p * q_R`
   in `S[X] / (Φ_r)` yields a mod-`p` polynomial whose degree-`(p - 2)` and
   degree-`(p - 3)` coefficients cannot both vanish for `p ≥ 5`. Multiplying by
   a suitable power of `X^{p^{r-1}} - 1` produces `p` times a unit, bounding each
   layer by `p^{f * ((k - r + 1) * (p - 1) * p^{r - 1} + (p - 2) * p^{r - 1})}`,
   whose sum over `r = 1 .. k` is `2 * p^k - 2 - k`.
2. For `r = 0` (`X - 1`), every `ω` with `H(π ω) ≠ 0` satisfies `p^2 ∤ (ω + 1)^m - 1`
   and contributes `≤ k + 1`. At most `p - 1` roots satisfy `H(π ω) = 0`, and for
   each such exception the Vandermonde determinant bound `|det(μ_{ζ^a ± 1 - ζ^b})| ≤ 3^m < p^m`
   on `ℤ[X] / (Φ_m)` bounds its contribution by `k + m`.
3. Summing over all `m` roots gives `m * (2 * p^k - 2 - k) + (m - e) * (k + 1) + e * (k + m)
   ≤ (2 * p^k + p - 2) * m ≤ (k + 2) * N`.
-/

namespace OMA.P_arxiv_2607_15741_R1_H2_R1_H2

open Polynomial OMA.S_arxiv_2607_15741 OMA.R_arxiv_2607_15741_R1

/- ### Part 1: Elementary quotient cardinality and ring-splitting lemmas -/

/-- If `P * Q ∈ I` in a commutative ring `A`, and the two strengthened quotients are finite,
then `A ⧸ I` is finite and its cardinality divides the product of their cardinalities. -/
private lemma card_quotient_dvd_mul {A : Type*} [CommRing A] (I : Ideal A) (P Q : A)
    (hPQ : P * Q ∈ I)
    [Finite (A ⧸ (I ⊔ Ideal.span {P}))] [Finite (A ⧸ (I ⊔ Ideal.span {Q}))] :
    Finite (A ⧸ I) ∧
      Nat.card (A ⧸ I) ∣
        Nat.card (A ⧸ (I ⊔ Ideal.span {P})) * Nat.card (A ⧸ (I ⊔ Ideal.span {Q})) := by
  let R := A ⧸ I
  let mk : A →+* R := Ideal.Quotient.mk I
  let J : Ideal R := Ideal.span {mk P}
  -- First quotient: R ⧸ J ≃+* A ⧸ (I ⊔ span {P})
  have hkerP : ∀ a ∈ I ⊔ Ideal.span {P}, Ideal.Quotient.mk J (mk a) = 0 := by
    intro a ha
    rw [Submodule.mem_sup] at ha
    rcases ha with ⟨x, hx, y, hy, rfl⟩
    rw [map_add, map_add, Ideal.Quotient.eq_zero_iff_mem.mpr hx, map_zero, zero_add]
    rw [Ideal.mem_span_singleton] at hy
    rcases hy with ⟨c, rfl⟩
    rw [map_mul, Ideal.Quotient.eq_zero_iff_mem]
    exact Ideal.mul_mem_right _ _ (Ideal.subset_span rfl)
  let eP_to : A ⧸ (I ⊔ Ideal.span {P}) →+* R ⧸ J :=
    Ideal.Quotient.lift (I ⊔ Ideal.span {P}) ((Ideal.Quotient.mk J).comp mk) hkerP
  have hsurjP : Function.Surjective eP_to := by
    intro z
    obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective z
    obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective r
    exact ⟨Ideal.Quotient.mk _ a, rfl⟩
  have hfin_quot : Finite (R ⧸ J) := Finite.of_surjective eP_to hsurjP
  have hdvd_quot : Nat.card (R ⧸ J) ∣ Nat.card (A ⧸ (I ⊔ Ideal.span {P})) :=
    AddSubgroup.card_dvd_of_surjective eP_to.toAddMonoidHom hsurjP
  -- Second quotient: A ⧸ (I ⊔ span {Q}) surjects onto J via a ↦ mk (P * a)
  let φ : A →+ J :=
    { toFun := fun a =>
        ⟨mk (P * a), by
          rw [map_mul, mul_comm]
          exact Ideal.mul_mem_left J (mk a) (Ideal.subset_span rfl)⟩
      map_zero' := by ext; simp
      map_add' := fun a b => by ext; simp [mul_add] }
  have hφ_ker : ∀ a ∈ I ⊔ Ideal.span {Q}, φ a = 0 := by
    intro a ha
    ext
    change mk (P * a) = 0
    rw [Ideal.Quotient.eq_zero_iff_mem]
    rw [Submodule.mem_sup] at ha
    rcases ha with ⟨x, hx, y, hy, rfl⟩
    rw [mul_add]
    refine Ideal.add_mem I (Ideal.mul_mem_left I P hx) ?_
    rw [Ideal.mem_span_singleton] at hy
    rcases hy with ⟨c, rfl⟩
    have heq : P * (Q * c) = (P * Q) * c := by ring
    rw [heq]
    exact Ideal.mul_mem_right c I hPQ
  let ψ : A ⧸ (I ⊔ Ideal.span {Q}) →+ J :=
    QuotientAddGroup.lift (I ⊔ Ideal.span {Q}).toAddSubgroup φ hφ_ker
  have hsurjJ : Function.Surjective ψ := by
    rintro ⟨r, hr⟩
    rw [Ideal.mem_span_singleton] at hr
    rcases hr with ⟨c, rfl⟩
    obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective c
    refine ⟨Ideal.Quotient.mk _ a, ?_⟩
    ext
    change mk (P * a) = mk P * mk a
    rw [map_mul]
  have hfin_J : Finite J := Finite.of_surjective ψ hsurjJ
  have hdvd_J : Nat.card J ∣ Nat.card (A ⧸ (I ⊔ Ideal.span {Q})) :=
    AddSubgroup.card_dvd_of_surjective ψ hsurjJ
  have hfin_R : Finite R := by
    have : Finite (R ⧸ J) := hfin_quot
    have : Finite J := hfin_J
    have hsurj_prod : Function.Surjective (fun p : (R ⧸ J) × J => Quotient.out p.1 + p.2.1) := by
      intro r
      have hmem : r - Quotient.out (Ideal.Quotient.mk J r) ∈ J := by
        rw [← Ideal.Quotient.eq_zero_iff_mem, map_sub, sub_eq_zero]
        exact (Quotient.out_eq (Ideal.Quotient.mk J r)).symm
      exact ⟨(Ideal.Quotient.mk J r, ⟨r - Quotient.out (Ideal.Quotient.mk J r), hmem⟩),
        add_sub_cancel _ _⟩
    exact Finite.of_surjective _ hsurj_prod
  refine ⟨hfin_R, ?_⟩
  have hcard : Nat.card J * Nat.card (R ⧸ J) = Nat.card R := by
    have h := AddSubgroup.card_mul_index J.toAddSubgroup
    have hidx : J.toAddSubgroup.index = Nat.card (R ⧸ J) := by
      rw [AddSubgroup.index_eq_card]
      rfl
    simpa [hidx] using h
  rw [← hcard, mul_comm]
  exact mul_dvd_mul hdvd_quot hdvd_J

/-- List version of `card_quotient_dvd_mul`: if `L.prod ∈ I` and each factor quotient is finite,
then `Nat.card (A ⧸ I)` divides the product of the factor quotient cardinalities. -/
private lemma card_quotient_dvd_list_prod {A : Type*} [CommRing A] (I : Ideal A) :
    ∀ (L : List A), L.prod ∈ I →
      (∀ P ∈ L, Finite (A ⧸ (I ⊔ Ideal.span {P}))) →
      Finite (A ⧸ I) ∧
        Nat.card (A ⧸ I) ∣ (L.map (fun P => Nat.card (A ⧸ (I ⊔ Ideal.span {P})))).prod
  | [], hmem, _ => by
    simp only [List.prod_nil] at hmem ⊢
    have htop : I = ⊤ := (Ideal.eq_top_iff_one I).mpr hmem
    have : Subsingleton (A ⧸ I) := Ideal.Quotient.subsingleton_iff.mpr htop
    exact ⟨Finite.of_subsingleton, by simp⟩
  | P :: rest, hmem, hfin => by
    simp only [List.prod_cons] at hmem
    have hfinP : Finite (A ⧸ (I ⊔ Ideal.span {P})) := hfin P (List.mem_cons_self ..)
    have hrest_mem : rest.prod ∈ I ⊔ Ideal.span {rest.prod} :=
      Ideal.mem_sup_right (Ideal.subset_span rfl)
    have hrest_fin : ∀ Q ∈ rest, Finite (A ⧸ ((I ⊔ Ideal.span {rest.prod}) ⊔ Ideal.span {Q})) := by
      intro Q hQ
      have := hfin Q (List.mem_cons_of_mem P hQ)
      have hle : I ⊔ Ideal.span {Q} ≤ (I ⊔ Ideal.span {rest.prod}) ⊔ Ideal.span {Q} :=
        sup_le_sup_right le_sup_left _
      exact Finite.of_surjective (Ideal.Quotient.factor hle) (Ideal.Quotient.factor_surjective hle)
    have ⟨hfin_rest, hdvd_rest⟩ :=
      card_quotient_dvd_list_prod (I ⊔ Ideal.span {rest.prod}) rest hrest_mem hrest_fin
    have : Finite (A ⧸ (I ⊔ Ideal.span {rest.prod})) := hfin_rest
    have ⟨hfin_I, hdvd_I⟩ := card_quotient_dvd_mul I P rest.prod hmem
    refine ⟨hfin_I, ?_⟩
    simp only [List.map_cons, List.prod_cons]
    refine hdvd_I.trans (mul_dvd_mul_left _ (hdvd_rest.trans ?_))
    have hlist_dvd : ∀ (K : Ideal A) (M : List A), I ≤ K →
        (M.map (fun Q => Nat.card (A ⧸ (K ⊔ Ideal.span {Q})))).prod ∣
        (M.map (fun Q => Nat.card (A ⧸ (I ⊔ Ideal.span {Q})))).prod := by
      intro K M hIK
      induction M with
      | nil => simp
      | cons x xs ihM =>
        simp only [List.map_cons, List.prod_cons]
        have hx : I ⊔ Ideal.span {x} ≤ K ⊔ Ideal.span {x} := sup_le_sup_right hIK _
        exact mul_dvd_mul
          (AddSubgroup.card_dvd_of_surjective (Ideal.Quotient.factor hx).toAddMonoidHom
            (Ideal.Quotient.factor_surjective hx))
          ihM
    exact hlist_dvd (I ⊔ Ideal.span {rest.prod}) rest le_sup_left

/-- For a monic polynomial `P ∈ S[X]` over a finite commutative ring `S`, `S[X] ⧸ span {P}` is
finite of cardinality `(Nat.card S) ^ P.natDegree`. -/
private lemma card_adjoinRoot_monic {S : Type*} [CommRing S] [Finite S]
    {P : S[X]} (hP : P.Monic) :
    Finite (S[X] ⧸ Ideal.span {P}) ∧
      Nat.card (S[X] ⧸ Ideal.span {P}) = (Nat.card S) ^ P.natDegree := by
  let pb := AdjoinRoot.powerBasis' hP
  have heq : (S[X] ⧸ Ideal.span {P}) ≃ₗ[S] (Fin pb.dim → S) := pb.basis.equivFun
  have : Finite (Fin pb.dim → S) := Pi.finite
  have hfin : Finite (S[X] ⧸ Ideal.span {P}) := Finite.of_equiv _ heq.toEquiv.symm
  refine ⟨hfin, ?_⟩
  rw [Nat.card_congr heq.toEquiv, Nat.card_fun, Nat.card_fin]
  simp [pb, AdjoinRoot.powerBasis'_dim]

/-- If `I` is an ideal of `S[X]` containing a monic polynomial `P`, then `S[X] ⧸ I` is finite
and its cardinality divides `(Nat.card S) ^ P.natDegree`. -/
private lemma card_quotient_dvd_of_monic_mem {S : Type*} [CommRing S] [Finite S]
    {I : Ideal S[X]} {P : S[X]} (hP : P.Monic) (hmem : P ∈ I) :
    Finite (S[X] ⧸ I) ∧ Nat.card (S[X] ⧸ I) ∣ (Nat.card S) ^ P.natDegree := by
  have hle : Ideal.span {P} ≤ I := (Ideal.span_singleton_le_iff_mem I).mpr hmem
  have ⟨hfinP, hcardP⟩ := card_adjoinRoot_monic hP
  have : Finite (S[X] ⧸ Ideal.span {P}) := hfinP
  have hsurj := Ideal.Quotient.factor_surjective hle
  refine ⟨Finite.of_surjective _ hsurj, ?_⟩
  rw [← hcardP]
  exact AddSubgroup.card_dvd_of_surjective (Ideal.Quotient.factor hle).toAddMonoidHom hsurj

/-- In a ring `A` where `p ^ M = 0`, if `1 - a` is divisible by `p`, then `a` is a unit. -/
private lemma isUnit_of_one_sub_dvd {A : Type*} [CommRing A] {p M : ℕ}
    (hpM : (p : A) ^ M = 0) {a : A} (h : (p : A) ∣ 1 - a) : IsUnit a := by
  rcases h with ⟨z, hz⟩
  have ha : a = 1 - (p : A) * z := by linear_combination -hz
  have hnil : ((p : A) * z) ^ M = 0 := by rw [mul_pow, hpM, zero_mul]
  have hgeom : (1 - (p : A) * z) * (∑ i ∈ Finset.range M, ((p : A) * z) ^ i) = 1 := by
    have h1 := geom_sum_mul ((p : A) * z) M
    rw [hnil] at h1
    linear_combination -h1
  rw [← ha] at hgeom
  exact isUnit_iff_exists_inv.mpr ⟨_, hgeom⟩

/-- In any commutative ring, `p ∣ a` implies `p ^ (n + 1) ∣ (1 + a) ^ (p ^ n) - 1`. -/
private lemma pow_prime_pow_sub_one_dvd {A : Type*} [CommRing A] {p : ℕ} (hp : p.Prime) :
    ∀ (n : ℕ) {a : A}, (p : A) ∣ a → (p : A) ^ (n + 1) ∣ (1 + a) ^ (p ^ n) - 1
  | 0, a, ha => by simpa using ha
  | n + 1, a, ha => by
    have ih := pow_prime_pow_sub_one_dvd hp n ha
    rcases ih with ⟨b, hb⟩
    have h1 : (1 + a) ^ (p ^ n) = 1 + (p : A) ^ (n + 1) * b := by linear_combination hb
    rw [pow_succ p n, pow_mul, h1, add_comm 1, add_pow, Finset.sum_range_succ']
    simp only [pow_zero, one_pow, mul_one, Nat.choose_zero_right, Nat.cast_one]
    rw [add_sub_cancel_right]
    refine Finset.dvd_sum fun j hj => ?_
    rw [Finset.mem_range] at hj
    by_cases hjp : j + 1 = p
    · rw [hjp, mul_pow, ← pow_mul]
      have hexp : n + 2 ≤ (n + 1) * p := by
        have hp2 : 2 ≤ p := hp.two_le
        nlinarith
      exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (pow_dvd_pow (p : A) hexp) _) _
    · have hlt : j + 1 < p := lt_of_le_of_ne (Nat.succ_le_of_lt hj) hjp
      have hch : p ∣ Nat.choose p (j + 1) := hp.dvd_choose_self (by omega) hlt
      rcases hch with ⟨c, hc⟩
      have hchA : (Nat.choose p (j + 1) : A) = (p : A) * (c : A) := by rw [hc, Nat.cast_mul]
      rw [mul_pow, ← pow_mul, hchA]
      have hexp : n + 1 ≤ (n + 1) * (j + 1) := Nat.le_mul_of_pos_right _ (by omega)
      have hpow : (p : A) ^ (n + 1) ∣ (p : A) ^ ((n + 1) * (j + 1)) := pow_dvd_pow _ hexp
      rcases hpow with ⟨d, hd⟩
      rw [hd]
      refine ⟨d * b ^ (j + 1) * 1 ^ (p - (j + 1)) * (c : A), ?_⟩
      ring

/-- For `p` prime, `p ^ (n + 1)` divides `a ^ (p ^ n) - b ^ (p ^ n)` when `p ∣ a - b`. -/
private lemma pow_prime_pow_sub_pow_dvd {A : Type*} [CommRing A] {p : ℕ} (hp : p.Prime)
    (n : ℕ) {a b : A} (hab : (p : A) ∣ a - b) :
    (p : A) ^ (n + 1) ∣ a ^ (p ^ n) - b ^ (p ^ n) := by
  induction n generalizing a b with
  | zero => simpa using hab
  | succ n ih =>
    have h1 := ih hab
    rcases h1 with ⟨c, hc⟩
    have ha : a ^ (p ^ n) = b ^ (p ^ n) + (p : A) ^ (n + 1) * c := by linear_combination hc
    rw [pow_succ p n, pow_mul, pow_mul, ha, add_comm (b ^ p ^ n), add_pow, Finset.sum_range_succ']
    simp only [pow_zero, mul_one, one_mul, Nat.choose_zero_right, Nat.cast_one, Nat.sub_zero]
    rw [add_sub_cancel_right]
    refine Finset.dvd_sum fun j hj => ?_
    rw [Finset.mem_range] at hj
    by_cases hjp : j + 1 = p
    · rw [hjp, mul_pow, ← pow_mul]
      have hexp : n + 2 ≤ (n + 1) * p := by
        have hp2 : 2 ≤ p := hp.two_le
        nlinarith
      exact dvd_mul_of_dvd_left
        (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (pow_dvd_pow (p : A) hexp) _) _) _
    · have hlt : j + 1 < p := lt_of_le_of_ne (Nat.succ_le_of_lt hj) hjp
      rcases hp.dvd_choose_self (by omega) hlt with ⟨d, hd⟩
      have hdA : (Nat.choose p (j + 1) : A) = (p : A) * (d : A) := by rw [hd, Nat.cast_mul]
      rw [mul_pow, ← pow_mul, hdA]
      have hexp : n + 1 ≤ (n + 1) * (j + 1) := Nat.le_mul_of_pos_right _ (by omega)
      rcases pow_dvd_pow (p : A) hexp with ⟨e, he⟩
      rw [he]
      refine ⟨e * c ^ (j + 1) * (b ^ p ^ n) ^ (p - (j + 1)) * (d : A), ?_⟩
      ring

/-- `(a + b) ^ (p ^ n) ≡ a ^ (p ^ n) + b ^ (p ^ n) (mod p)` in any commutative ring. -/
private lemma add_pow_prime_pow_mod_p {A : Type*} [CommRing A] {p : ℕ} (hp : p.Prime) :
    ∀ (n : ℕ) (a b : A), (p : A) ∣ (a + b) ^ (p ^ n) - (a ^ (p ^ n) + b ^ (p ^ n))
  | 0, a, b => by simp
  | n + 1, a, b => by
    rcases add_pow_prime_pow_mod_p hp n a b with ⟨c, hc⟩
    have h1 : (a + b) ^ (p ^ n) = (a ^ (p ^ n) + b ^ (p ^ n)) + (p : A) * c := by
      linear_combination hc
    rw [pow_succ, pow_mul, pow_mul, pow_mul, h1]
    have hstep1 : (p : A) ∣
        ((a ^ p ^ n + b ^ p ^ n) + (p : A) * c) ^ p - (a ^ p ^ n + b ^ p ^ n) ^ p := by
      have h := pow_prime_pow_sub_pow_dvd hp 1 (a := (a ^ p ^ n + b ^ p ^ n) + (p : A) * c)
        (b := a ^ p ^ n + b ^ p ^ n) (by simp)
      rw [pow_one] at h
      exact (dvd_pow_self (p : A) (by norm_num : 1 + 1 ≠ 0)).trans h
    have hstep2 : (p : A) ∣ (a ^ p ^ n + b ^ p ^ n) ^ p - ((a ^ p ^ n) ^ p + (b ^ p ^ n) ^ p) := by
      have hrange : ∀ (x y : A),
          (∑ k ∈ Finset.range p, x ^ k * y ^ (p - k) * (Nat.choose p k : A)) =
          y ^ p + ∑ k ∈ Finset.range (p - 1),
            x ^ (k + 1) * y ^ (p - (k + 1)) * (Nat.choose p (k + 1) : A) := by
        intro x y
        have hp1 : p = (p - 1) + 1 := (Nat.sub_add_cancel hp.one_le).symm
        conv_lhs => rw [hp1, Finset.sum_range_succ']
        simp only [pow_zero, one_mul, Nat.choose_zero_right, Nat.cast_one, mul_one, Nat.sub_zero]
        rw [add_comm, ← hp1]
      have hsum : (a ^ p ^ n + b ^ p ^ n) ^ p =
          (a ^ p ^ n) ^ p + (b ^ p ^ n) ^ p +
          ∑ k ∈ Finset.range (p - 1), (a ^ p ^ n) ^ (k + 1) * (b ^ p ^ n) ^ (p - (k + 1)) *
            (Nat.choose p (k + 1) : A) := by
        rw [add_pow, Finset.sum_range_succ]
        simp only [Nat.sub_self, pow_zero, mul_one, Nat.choose_self, Nat.cast_one]
        rw [hrange (a ^ p ^ n) (b ^ p ^ n)]
        ring
      rw [hsum, add_sub_cancel_left]
      refine Finset.dvd_sum fun k hk => ?_
      rw [Finset.mem_range] at hk
      have hp1 := hp.one_lt
      rcases hp.dvd_choose_self (Nat.succ_ne_zero k) (by omega) with ⟨d, hd⟩
      have hdA : (Nat.choose p (k + 1) : A) = (p : A) * (d : A) := by rw [hd, Nat.cast_mul]
      rw [hdA]
      exact dvd_mul_of_dvd_right (dvd_mul_right _ _) _
    have htot := dvd_add hstep1 hstep2
    simpa only [sub_add_sub_cancel] using htot

/- ### Part 2: Reduction from `RingAt N` to `ZMod (p ^ M)` and unramified base extension `S` -/

/-- For a finite additive group `G`, a prime `p`, and `M ≥ (Nat.card G).factorization p`,
the `p`-adic valuation of `Nat.card G` equals the `p`-adic valuation of `Nat.card (G ⧸ p^M • G)`. -/
private lemma factorization_eq_of_quotient_p_pow {G : Type*} [AddCommGroup G] [Finite G]
    {p M : ℕ} (hp : p.Prime) (hM : (Nat.card G).factorization p ≤ M) :
    (Nat.card G).factorization p ≤
      (Nat.card (G ⧸ (AddMonoidHom.range (nsmulAddMonoidHom (p ^ M) : G →+ G)))).factorization p := by
  let v := (Nat.card G).factorization p
  have hGpos : 0 < Nat.card G := Nat.card_pos
  have hpv_dvd : p ^ v ∣ Nat.card G := Nat.ordProj_dvd (Nat.card G) p
  let H := AddMonoidHom.range (nsmulAddMonoidHom (p ^ M) : G →+ G)
  have hcard_mul : Nat.card H * Nat.card (G ⧸ H) = Nat.card G := by
    have h := AddSubgroup.card_mul_index H
    rwa [AddSubgroup.index_eq_card] at h
  -- Every element of H has order coprime to p!
  have hH_cop : Nat.Coprime (Nat.card H) p := by
    rw [Nat.coprime_comm]
    refine hp.coprime_iff_not_dvd.mpr fun hpdvd => ?_
    have : Fact p.Prime := ⟨hp⟩
    let _ : Fintype H := Fintype.ofFinite H
    have hpdvd' : p ∣ Fintype.card H := by rwa [← Nat.card_eq_fintype_card]
    obtain ⟨x, hx⟩ := exists_prime_addOrderOf_dvd_card p hpdvd'
    -- x ∈ H, so x = p^M • g for some g ∈ G
    rcases x.2 with ⟨g, hg⟩
    -- Order of g divides Nat.card G = p^v * q with p ∤ q
    have hq_cop : Nat.Coprime (Nat.card G / p ^ v) p :=
      (Nat.coprime_ordCompl hp hGpos.ne').symm
    have hGeq : Nat.card G = p ^ v * (Nat.card G / p ^ v) := (Nat.mul_div_cancel' hpv_dvd).symm
    have hkill : (Nat.card G / p ^ v) • x.1 = 0 := by
      have hg' : (p ^ M) • g = x.1 := hg
      rw [← hg', ← mul_nsmul]
      have hdiv : p ^ v ∣ p ^ M := pow_dvd_pow p hM
      rcases hdiv with ⟨t, ht⟩
      let _ : Fintype G := Fintype.ofFinite G
      rw [ht, mul_comm (p ^ v) t, mul_assoc, ← hGeq, mul_nsmul, Nat.card_eq_fintype_card,
        card_nsmul_eq_zero]
    have hkillH : (Nat.card G / p ^ v) • x = 0 := Subtype.ext hkill
    have hordx_dvd : addOrderOf x ∣ Nat.card G / p ^ v := addOrderOf_dvd_of_nsmul_eq_zero hkillH
    rw [hx] at hordx_dvd
    have hgcd := Nat.dvd_gcd hordx_dvd dvd_rfl
    rw [hq_cop.gcd_eq_one] at hgcd
    exact hp.ne_one (Nat.dvd_one.mp hgcd)
  have hH_fac : (Nat.card H).factorization p = 0 :=
    Nat.factorization_eq_zero_of_not_dvd (hp.coprime_iff_not_dvd.mp hH_cop.symm)
  have hQpos : 0 < Nat.card (G ⧸ H) := Nat.card_pos
  have hHpos : 0 < Nat.card H := Nat.card_pos
  have hfac := congrArg (fun n => n.factorization p) hcard_mul
  rw [Nat.factorization_mul hHpos.ne' hQpos.ne', Finsupp.add_apply, hH_fac, zero_add] at hfac
  exact le_of_eq hfac.symm

/-- `RingAt N ⧸ p^M • RingAt N` is isomorphic as an additive group to
`(ZMod (p^M))[X] ⧸ (X^N - 1, (X+1)^N - 1, (X-1)^N - 1)`. -/
private lemma card_ringAt_quot_p_pow_eq (N p M : ℕ) :
    Nat.card (RingAt N ⧸ (AddMonoidHom.range (nsmulAddMonoidHom (p ^ M) : RingAt N →+ RingAt N))) =
      Nat.card ((ZMod (p ^ M))[X] ⧸
        Ideal.span ({X ^ N - 1, (X + 1) ^ N - 1, (X - 1) ^ N - 1} : Set (ZMod (p ^ M))[X])) := by
  let I_Z := powerRelations N
  let I_M : Ideal (ZMod (p ^ M))[X] :=
    Ideal.span ({X ^ N - 1, (X + 1) ^ N - 1, (X - 1) ^ N - 1} : Set (ZMod (p ^ M))[X])
  let H := AddMonoidHom.range (nsmulAddMonoidHom (p ^ M) : RingAt N →+ RingAt N)
  let castPoly : ℤ[X] →+* (ZMod (p ^ M))[X] := Polynomial.mapRingHom (Int.castRingHom (ZMod (p ^ M)))
  have hcast_surj : Function.Surjective castPoly :=
    Polynomial.map_surjective _ ZMod.intCast_surjective
  let f1 : ℤ[X] →+* (ZMod (p ^ M))[X] ⧸ I_M := (Ideal.Quotient.mk I_M).comp castPoly
  have hker1 : ∀ g ∈ I_Z, f1 g = 0 := by
    intro g hg
    change Ideal.Quotient.mk I_M (castPoly g) = 0
    rw [Ideal.Quotient.eq_zero_iff_mem]
    have hmap : I_Z.map castPoly ≤ I_M := by
      dsimp [I_Z, powerRelations]
      rw [Ideal.map_span]
      refine Ideal.span_le.mpr ?_
      rintro _ ⟨q, hq, rfl⟩
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hq
      rcases hq with rfl | rfl | rfl <;>
        exact Ideal.subset_span (by simp [castPoly])
    exact hmap (Ideal.mem_map_of_mem castPoly hg)
  let f2 : RingAt N →+* (ZMod (p ^ M))[X] ⧸ I_M := Ideal.Quotient.lift I_Z f1 hker1
  have hker2 : ∀ x ∈ H, f2.toAddMonoidHom x = 0 := by
    rintro _ ⟨y, rfl⟩
    change f2 ((p ^ M) • y) = 0
    rw [map_nsmul]
    have hchar : ∀ z : (ZMod (p ^ M))[X] ⧸ I_M, (p ^ M) • z = 0 := by
      intro z
      have h1 : ((p ^ M : ℕ) : (ZMod (p ^ M))[X] ⧸ I_M) = 0 := by
        rw [← map_natCast (Ideal.Quotient.mk I_M), ← Polynomial.C_eq_natCast,
          ZMod.natCast_self, map_zero, map_zero]
      rw [nsmul_eq_mul, h1, zero_mul]
    exact hchar (f2 y)
  let toFun : RingAt N ⧸ H →+ (ZMod (p ^ M))[X] ⧸ I_M :=
    QuotientAddGroup.lift H f2.toAddMonoidHom hker2
  have hsurj : Function.Surjective toFun := by
    intro z
    obtain ⟨q, rfl⟩ := Ideal.Quotient.mk_surjective z
    obtain ⟨g, rfl⟩ := hcast_surj q
    exact ⟨QuotientAddGroup.mk (Ideal.Quotient.mk I_Z g), rfl⟩
  have hinj : Function.Injective toFun := by
    rw [injective_iff_map_eq_zero]
    intro x hx
    obtain ⟨y, rfl⟩ := QuotientAddGroup.mk_surjective x
    obtain ⟨g, rfl⟩ := Ideal.Quotient.mk_surjective y
    change Ideal.Quotient.mk I_M (castPoly g) = 0 at hx
    rw [Ideal.Quotient.eq_zero_iff_mem] at hx
    unfold I_M at hx
    obtain ⟨a, b, c, habc⟩ := Submodule.mem_span_triple.mp hx
    simp only [smul_eq_mul] at habc
    obtain ⟨a', ha'⟩ := hcast_surj a
    obtain ⟨b', hb'⟩ := hcast_surj b
    obtain ⟨c', hc'⟩ := hcast_surj c
    let r : ℤ[X] := g - (a' * (X ^ N - 1) + b' * ((X + 1) ^ N - 1) + c' * ((X - 1) ^ N - 1))
    have hrcast : castPoly r = 0 := by
      have hg_eq : castPoly g = a * (X ^ N - 1) + b * ((X + 1) ^ N - 1) + c * ((X - 1) ^ N - 1) :=
        habc.symm
      dsimp [r]
      rw [map_sub, map_add, map_add, map_mul, map_mul, map_mul, ha', hb', hc', hg_eq]
      have h1 : castPoly (X ^ N - 1) = X ^ N - 1 := by simp [castPoly]
      have h2 : castPoly ((X + 1) ^ N - 1) = (X + 1) ^ N - 1 := by simp [castPoly]
      have h3 : castPoly ((X - 1) ^ N - 1) = (X - 1) ^ N - 1 := by simp [castPoly]
      rw [h1, h2, h3]
      ring
    have hr_div : ∃ q : ℤ[X], r = (p ^ M : ℤ) • q := by
      have hcoeff : ∀ i : ℕ, ((p ^ M : ℕ) : ℤ) ∣ r.coeff i := by
        intro i
        have hi : (castPoly r).coeff i = 0 := by rw [hrcast]; simp
        simp only [castPoly, Polynomial.coe_mapRingHom, Polynomial.coeff_map,
          eq_intCast] at hi
        exact (ZMod.intCast_zmod_eq_zero_iff_dvd (r.coeff i) (p ^ M)).mp hi
      choose d hd using hcoeff
      refine ⟨∑ i ∈ r.support, Polynomial.monomial i (d i), ?_⟩
      ext i
      rw [Polynomial.coeff_smul, smul_eq_mul, Polynomial.finsetSum_coeff]
      simp only [Polynomial.coeff_monomial, Finset.sum_ite_eq', Polynomial.mem_support_iff]
      by_cases hi : r.coeff i = 0
      · rw [if_neg (not_not.mpr hi), hi, mul_zero]
      · rw [if_pos hi]
        have := hd i
        push_cast at this ⊢
        exact this
    rcases hr_div with ⟨q, hq⟩
    rw [QuotientAddGroup.eq_zero_iff]
    refine ⟨Ideal.Quotient.mk I_Z q, ?_⟩
    change (p ^ M) • Ideal.Quotient.mk I_Z q = Ideal.Quotient.mk I_Z g
    rw [← map_nsmul, Ideal.Quotient.eq]
    have hdiff : (p ^ M) • q - g =
        -(a' * (X ^ N - 1) + b' * ((X + 1) ^ N - 1) + c' * ((X - 1) ^ N - 1)) := by
      have hq' : (p ^ M) • q = r := by
        rw [hq]
        ext i
        simp [nsmul_eq_mul, zsmul_eq_mul]
      rw [hq']
      dsimp [r]
      ring
    rw [hdiff]
    exact neg_mem (Ideal.add_mem _ (Ideal.add_mem _
      (Ideal.mul_mem_left _ _ (mem_one N))
      (Ideal.mul_mem_left _ _ (mem_two N)))
      (Ideal.mul_mem_left _ _ (mem_three N)))
  exact Nat.card_congr (Equiv.ofBijective toFun ⟨hinj, hsurj⟩)

/-- Base change from `R₀ = ZMod (p^M)` to `S = AdjoinRoot h` (where `h ∈ R₀[Y]` is monic of degree `f`)
raises the cardinality of `R₀[X] ⧸ (f₁, f₂, f₃)` to the `f`-th power. -/
private lemma card_base_change_adjoinRoot {R₀ : Type*} [CommRing R₀]
    {h : R₀[X]} (hh : h.Monic) (N : ℕ) :
    let S := AdjoinRoot h
    let I₀ : Ideal R₀[X] := Ideal.span ({X ^ N - 1, (X + 1) ^ N - 1, (X - 1) ^ N - 1} : Set R₀[X])
    let I_S : Ideal S[X] := Ideal.span ({X ^ N - 1, (X + 1) ^ N - 1, (X - 1) ^ N - 1} : Set S[X])
    Nat.card (S[X] ⧸ I_S) = (Nat.card (R₀[X] ⧸ I₀)) ^ h.natDegree := by
  intro S I₀ I_S
  let pb := AdjoinRoot.powerBasis' hh
  have hdim : pb.dim = h.natDegree := AdjoinRoot.powerBasis'_dim hh
  -- Coordinatewise additive equivalence S[X] ≃+ (Fin pb.dim → R₀[X])
  let coordS : S →ₗ[R₀] (Fin pb.dim → R₀) := pb.basis.equivFun.toLinearMap
  let toCoord : S[X] →+ (Fin pb.dim → R₀[X]) :=
    { toFun := fun P i =>
        ∑ k ∈ P.support, Polynomial.monomial k (coordS (P.coeff k) i)
      map_zero' := by ext i k; simp
      map_add' := fun P Q => by
        ext i k
        simp only [Pi.add_apply, Polynomial.coeff_add, Polynomial.finsetSum_coeff,
          Polynomial.coeff_monomial, Finset.sum_ite_eq', Polynomial.mem_support_iff]
        have hite : ∀ x : S, (if x ≠ 0 then coordS x i else 0) = coordS x i := fun x => by
          by_cases hx : x = 0 <;> simp [hx]
        rw [hite, hite, hite, map_add, Pi.add_apply] }
  have htoCoord_coeff : ∀ (P : S[X]) (i : Fin pb.dim) (k : ℕ),
      (toCoord P i).coeff k = coordS (P.coeff k) i := by
    intro P i k
    simp only [toCoord, AddMonoidHom.coe_mk, ZeroHom.coe_mk, Polynomial.finsetSum_coeff,
      Polynomial.coeff_monomial, Finset.sum_ite_eq', Polynomial.mem_support_iff]
    by_cases hk : P.coeff k = 0
    · simp [hk]
    · simp [hk]
  -- Multiplication by a polynomial from R₀[X] commutes with toCoord!
  have htoCoord_mul : ∀ (P : S[X]) (Q : R₀[X]) (i : Fin pb.dim),
      toCoord (P * Q.map (AdjoinRoot.of h)) i = toCoord P i * Q := by
    intro P Q i
    ext k
    rw [htoCoord_coeff, Polynomial.coeff_mul, Polynomial.coeff_mul, map_sum, Finset.sum_apply]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [Polynomial.coeff_map, htoCoord_coeff]
    have hsmul : P.coeff x.1 * AdjoinRoot.of h (Q.coeff x.2) =
        Q.coeff x.2 • P.coeff x.1 := by
      rw [Algebra.smul_def, mul_comm]
      rfl
    rw [hsmul, map_smul, Pi.smul_apply, smul_eq_mul, mul_comm]
  -- Inverse map from (Fin pb.dim → R₀[X]) to S[X]
  let fromCoord : (Fin pb.dim → R₀[X]) →+ S[X] :=
    { toFun := fun v => ∑ i : Fin pb.dim, Polynomial.C (pb.basis i) * (v i).map (AdjoinRoot.of h)
      map_zero' := by simp
      map_add' := fun u v => by
        simp only [Pi.add_apply, Polynomial.map_add, mul_add, Finset.sum_add_distrib] }
  have hleft : ∀ P : S[X], fromCoord (toCoord P) = P := by
    intro P
    ext k
    simp only [fromCoord, AddMonoidHom.coe_mk, ZeroHom.coe_mk, Polynomial.finsetSum_coeff,
      Polynomial.coeff_C_mul, Polynomial.coeff_map, htoCoord_coeff]
    have h1 : ∀ i : Fin pb.dim, pb.basis i * AdjoinRoot.of h (coordS (P.coeff k) i) =
        coordS (P.coeff k) i • pb.basis i := fun i => by
      rw [Algebra.smul_def, mul_comm]
      rfl
    simp_rw [h1]
    exact pb.basis.sum_equivFun (P.coeff k)
  have hright : ∀ v : Fin pb.dim → R₀[X], toCoord (fromCoord v) = v := by
    intro v
    ext i k
    rw [htoCoord_coeff]
    simp only [fromCoord, AddMonoidHom.coe_mk, ZeroHom.coe_mk, Polynomial.finsetSum_coeff,
      Polynomial.coeff_C_mul, Polynomial.coeff_map]
    have h1 : ∀ j : Fin pb.dim, pb.basis j * AdjoinRoot.of h ((v j).coeff k) =
        (v j).coeff k • pb.basis j := fun j => by
      rw [Algebra.smul_def, mul_comm]
      rfl
    simp_rw [h1, map_sum, map_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    have hbasis : ∀ j : Fin pb.dim, coordS (pb.basis j) i = if j = i then 1 else 0 := fun j => by
      change (pb.basis.equivFun (pb.basis j)) i = if j = i then 1 else 0
      rw [pb.basis.equivFun_self]
    simp_rw [hbasis]
    simp only [mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  -- Check that P ∈ I_S ↔ ∀ i, toCoord P i ∈ I₀
  have hmem_iff : ∀ P : S[X], P ∈ I_S ↔ ∀ i : Fin pb.dim, toCoord P i ∈ I₀ := by
    intro P
    constructor
    · intro hP
      unfold I_S at hP
      obtain ⟨a, b, c, habc⟩ := Submodule.mem_span_triple.mp hP
      simp only [smul_eq_mul] at habc
      intro i
      rw [← habc, map_add, map_add]
      have h1 : (X ^ N - 1 : S[X]) = (X ^ N - 1 : R₀[X]).map (AdjoinRoot.of h) := by simp
      have h2 : ((X + 1) ^ N - 1 : S[X]) = ((X + 1) ^ N - 1 : R₀[X]).map (AdjoinRoot.of h) := by simp
      have h3 : ((X - 1) ^ N - 1 : S[X]) = ((X - 1) ^ N - 1 : R₀[X]).map (AdjoinRoot.of h) := by simp
      rw [h1, h2, h3, Pi.add_apply, Pi.add_apply, htoCoord_mul, htoCoord_mul, htoCoord_mul]
      exact Ideal.add_mem _ (Ideal.add_mem _
        (Ideal.mul_mem_left _ _ (Ideal.subset_span (by simp)))
        (Ideal.mul_mem_left _ _ (Ideal.subset_span (by simp))))
        (Ideal.mul_mem_left _ _ (Ideal.subset_span (by simp)))
    · intro hv
      rw [← hleft P]
      dsimp [fromCoord]
      refine Ideal.sum_mem I_S fun i _ => ?_
      refine Ideal.mul_mem_left I_S _ ?_
      have hi := hv i
      unfold I₀ at hi
      obtain ⟨a, b, c, habc⟩ := Submodule.mem_span_triple.mp hi
      simp only [smul_eq_mul] at habc
      rw [← habc, Polynomial.map_add, Polynomial.map_add, Polynomial.map_mul, Polynomial.map_mul,
        Polynomial.map_mul]
      simp only [Polynomial.map_sub, Polynomial.map_pow, Polynomial.map_add, Polynomial.map_X,
        Polynomial.map_one]
      exact Ideal.add_mem _ (Ideal.add_mem _
        (Ideal.mul_mem_left _ _ (Ideal.subset_span (by simp)))
        (Ideal.mul_mem_left _ _ (Ideal.subset_span (by simp))))
        (Ideal.mul_mem_left _ _ (Ideal.subset_span (by simp)))
  -- Induce additive equivalence S[X] ⧸ I_S ≃+ (Fin pb.dim → R₀[X] ⧸ I₀)
  let qTo : S[X] ⧸ I_S →+ (Fin pb.dim → R₀[X] ⧸ I₀) :=
    QuotientAddGroup.lift I_S.toAddSubgroup
      (AddMonoidHom.comp (AddMonoidHom.pi fun i =>
        (Ideal.Quotient.mk I₀).toAddMonoidHom.comp (Pi.evalAddMonoidHom _ i)) toCoord)
      (fun P hP => by
        funext i
        change Ideal.Quotient.mk I₀ (toCoord P i) = 0
        exact Ideal.Quotient.eq_zero_iff_mem.mpr ((hmem_iff P).mp hP i))
  have hqTo_surj : Function.Surjective qTo := by
    intro w
    choose v hv using fun i => Ideal.Quotient.mk_surjective (w i)
    refine ⟨Ideal.Quotient.mk I_S (fromCoord v), ?_⟩
    funext i
    change Ideal.Quotient.mk I₀ (toCoord (fromCoord v) i) = w i
    rw [hright v, hv i]
  have hqTo_inj : Function.Injective qTo := by
    rw [injective_iff_map_eq_zero]
    intro x hx
    obtain ⟨P, rfl⟩ := Ideal.Quotient.mk_surjective x
    rw [Ideal.Quotient.eq_zero_iff_mem, hmem_iff]
    intro i
    have hi : qTo (Ideal.Quotient.mk I_S P) i = 0 := congrFun hx i
    exact Ideal.Quotient.eq_zero_iff_mem.mp hi
  rw [Nat.card_congr (Equiv.ofBijective qTo ⟨hqTo_inj, hqTo_surj⟩), Nat.card_fun, Nat.card_fin, hdim]

/- ### Part 3: Unramified local ring `S`, Teichmüller lifts, and Frobenius `σ` -/

/-- Lift a polynomial from `ZMod p` to `ZMod (p ^ M)` preserving monicity and degree. -/
private noncomputable def liftMonicPoly (p M : ℕ) (h₀ : (ZMod p)[X]) : (ZMod (p ^ M))[X] :=
  ∑ i ∈ Finset.range h₀.natDegree, Polynomial.monomial i ((h₀.coeff i).val : ZMod (p ^ M)) +
    Polynomial.X ^ h₀.natDegree

private lemma liftMonicPoly_monic {p M : ℕ} (hp : p.Prime) (hM : 1 ≤ M) {h₀ : (ZMod p)[X]} :
    (liftMonicPoly p M h₀).Monic := by
  have : NeZero (p ^ M) := ⟨pow_ne_zero M hp.ne_zero⟩
  have : Nontrivial (ZMod (p ^ M)) := ZMod.nontrivial_iff.mpr (by
    have h1 : 1 < p := hp.one_lt
    have h2 : p ≤ p ^ M := Nat.le_self_pow (by omega) p
    omega)
  have hlt : (∑ i ∈ Finset.range h₀.natDegree,
      Polynomial.monomial i ((h₀.coeff i).val : ZMod (p ^ M))).degree <
      (Polynomial.X ^ h₀.natDegree : (ZMod (p ^ M))[X]).degree := by
    rw [degree_X_pow]
    refine (degree_sum_le _ _).trans_lt ?_
    rw [Finset.sup_lt_iff (WithBot.bot_lt_coe _)]
    intro i hi
    rw [Finset.mem_range] at hi
    exact (degree_monomial_le _ _).trans_lt (WithBot.coe_lt_coe.mpr hi)
  exact (monic_X_pow h₀.natDegree).add_of_right hlt

private lemma liftMonicPoly_natDegree {p M : ℕ} (hp : p.Prime) (hM : 1 ≤ M)
    {h₀ : (ZMod p)[X]} :
    (liftMonicPoly p M h₀).natDegree = h₀.natDegree := by
  have : NeZero (p ^ M) := ⟨pow_ne_zero M hp.ne_zero⟩
  have : Nontrivial (ZMod (p ^ M)) := ZMod.nontrivial_iff.mpr (by
    have h1 : 1 < p := hp.one_lt
    have h2 : p ≤ p ^ M := Nat.le_self_pow (by omega) p
    omega)
  have hlt : (∑ i ∈ Finset.range h₀.natDegree,
      Polynomial.monomial i ((h₀.coeff i).val : ZMod (p ^ M))).degree <
      (Polynomial.X ^ h₀.natDegree : (ZMod (p ^ M))[X]).degree := by
    rw [degree_X_pow]
    refine (degree_sum_le _ _).trans_lt ?_
    rw [Finset.sup_lt_iff (WithBot.bot_lt_coe _)]
    intro i hi
    rw [Finset.mem_range] at hi
    exact (degree_monomial_le _ _).trans_lt (WithBot.coe_lt_coe.mpr hi)
  rw [liftMonicPoly, natDegree_add_eq_right_of_degree_lt hlt, natDegree_X_pow]

private lemma liftMonicPoly_map {p M : ℕ} (hp : p.Prime) (hM : 1 ≤ M)
    {h₀ : (ZMod p)[X]} (hh₀ : h₀.Monic) :
    (liftMonicPoly p M h₀).map (ZMod.castHom (dvd_pow_self p (by omega : M ≠ 0)) (ZMod p)) = h₀ := by
  have : Fact p.Prime := ⟨hp⟩
  ext i
  rw [Polynomial.coeff_map, liftMonicPoly, Polynomial.coeff_add, Polynomial.finsetSum_coeff,
    Polynomial.coeff_X_pow]
  simp only [Polynomial.coeff_monomial, Finset.sum_ite_eq', Finset.mem_range]
  by_cases hi : i < h₀.natDegree
  · have hne : i ≠ h₀.natDegree := ne_of_lt hi
    simp only [hi, ↓reduceIte, hne, add_zero, map_natCast, ZMod.natCast_zmod_val]
  · by_cases heq : i = h₀.natDegree
    · subst heq
      simp [hh₀.leadingCoeff, map_one]
    · have hgt : h₀.natDegree < i := lt_of_le_of_ne (not_lt.mp hi) (Ne.symm heq)
      simp [hi, heq, Polynomial.coeff_eq_zero_of_natDegree_lt hgt]

/-- Polynomial Taylor expansion of order 1: `h(x + δ) = h(x) + h'(x) * δ + δ ^ 2 * q`. -/
private lemma aeval_add_taylor {A : Type*} [CommRing A] (h : A[X]) (x δ : A) :
    ∃ q : A, h.eval (x + δ) = h.eval x + h.derivative.eval x * δ + δ ^ 2 * q := by
  induction h using Polynomial.induction_on' with
  | add f g ihf ihg =>
    rcases ihf with ⟨qf, hqf⟩
    rcases ihg with ⟨qg, hqg⟩
    refine ⟨qf + qg, ?_⟩
    simp only [Polynomial.eval_add, Polynomial.derivative_add]
    linear_combination hqf + hqg
  | monomial n a =>
    cases n with
    | zero =>
      refine ⟨0, ?_⟩
      simp only [Polynomial.eval_monomial, pow_zero, mul_one, Polynomial.derivative_monomial,
        Nat.cast_zero]
      ring
    | succ n =>
      have hbin : ∃ r : A,
          (x + δ) ^ (n + 1) = x ^ (n + 1) + ((n + 1 : ℕ) : A) * x ^ n * δ + δ ^ 2 * r := by
        rw [add_comm x δ, add_pow, Finset.sum_range_succ']
        simp only [pow_zero, one_mul, Nat.choose_zero_right, Nat.cast_one, mul_one, Nat.sub_zero]
        rw [Finset.sum_range_succ']
        simp only [Nat.add_sub_cancel]
        have hch1 : Nat.choose (n + 1) 1 = n + 1 := Nat.choose_one_right (n + 1)
        rw [show Nat.choose (n + 1) (0 + 1) = n + 1 from hch1]
        refine ⟨∑ k ∈ Finset.range n,
            δ ^ k * x ^ (n + 1 - (k + 2)) * (Nat.choose (n + 1) (k + 2) : A), ?_⟩
        rw [Finset.mul_sum]
        have hrew : ∑ k ∈ Finset.range n,
            δ ^ (k + 1 + 1) * x ^ (n + 1 - (k + 1 + 1)) * (Nat.choose (n + 1) (k + 1 + 1) : A) =
            ∑ k ∈ Finset.range n,
              δ ^ 2 * (δ ^ k * x ^ (n + 1 - (k + 2)) * (Nat.choose (n + 1) (k + 2) : A)) := by
          refine Finset.sum_congr rfl fun k _ => ?_
          have hpow : δ ^ (k + 1 + 1) = δ ^ 2 * δ ^ k := by ring
          rw [hpow]; ring
        rw [hrew]; ring
      rcases hbin with ⟨r, hr⟩
      refine ⟨a * r, ?_⟩
      simp only [Polynomial.eval_monomial, Polynomial.derivative_monomial, Nat.add_sub_cancel]
      rw [hr]
      push_cast
      ring

/- ### Part 3: Unramified local extension `S`, Teichmüller lifts, and Frobenius `σ` -/

/-- Package of the finite unramified local extension `S = AdjoinRoot h` over `ZMod (p ^ M)`
with residue field `F`, Frobenius `σ`, and `m` distinct `m`-th roots of unity. -/
private structure UnramifiedData (p M m : ℕ) (F : Type) [Field F] [Finite F] [CharP F p] where
  f : ℕ
  hf_pos : 0 < f
  hcardF : Nat.card F = p ^ f
  h : (ZMod (p ^ M))[X]
  hh_monic : h.Monic
  hh_deg : h.natDegree = f
  π : AdjoinRoot h →+* F
  hπ_surj : Function.Surjective π
  hπ_ker : ∀ x : AdjoinRoot h, π x = 0 ↔ (p : AdjoinRoot h) ∣ x
  hpM_zero : (p : AdjoinRoot h) ^ M = 0
  σ : AdjoinRoot h →+* AdjoinRoot h
  hσ_mod : ∀ x : AdjoinRoot h, π (σ x) = (π x) ^ p
  roots : List (AdjoinRoot h)
  hroots_len : roots.length = m
  hroots_mem : ∀ ω ∈ roots, ω ^ m = 1 ∧ σ ω = ω ^ p
  hroots_prod : (roots.map (fun ω => X - C ω)).prod = X ^ m - 1
  hroots_nodup : (roots.map π).Nodup
  ζ : AdjoinRoot h
  hζ_cycl : Polynomial.eval₂ (Int.castRingHom (AdjoinRoot h)) ζ (Polynomial.cyclotomic m ℤ) = 0
  hζ_gen : ∀ ω ∈ roots, ∃ a : ℕ, ω = ζ ^ a

private lemma isUnit_of_map_ne_zero {S F : Type*} [CommRing S] [Field F]
    {p M : ℕ} (hpM : (p : S) ^ M = 0) {π : S →+* F}
    (hker : ∀ x : S, π x = 0 ↔ (p : S) ∣ x) (hsurj : Function.Surjective π)
    {x : S} (hx : π x ≠ 0) : IsUnit x := by
  obtain ⟨y, hy⟩ := hsurj (π x)⁻¹
  have h1 : π (1 - x * y) = 0 := by
    rw [map_sub, map_one, map_mul, hy, mul_inv_cancel₀ hx, sub_self]
  have hdvd : (p : S) ∣ 1 - x * y := (hker _).mp h1
  have hu : IsUnit (x * y) := isUnit_of_one_sub_dvd hpM hdvd
  exact isUnit_of_mul_isUnit_left hu

/-- Newton/Hensel lifting of a simple root modulo `p` to an exact root in `S`. -/
private lemma exists_hensel_root {S F : Type*} [CommRing S] [Field F]
    {p M : ℕ} (hpM : (p : S) ^ M = 0) {π : S →+* F}
    (hker : ∀ x : S, π x = 0 ↔ (p : S) ∣ x) (hsurj : Function.Surjective π)
    (P : S[X]) (x₀ : S) (h0 : π (P.eval x₀) = 0) (h0' : π (P.derivative.eval x₀) ≠ 0) :
    ∃ x : S, P.eval x = 0 ∧ π x = π x₀ := by
  have hstep : ∀ n : ℕ, ∃ x : S, (p : S) ^ (n + 1) ∣ P.eval x ∧ π x = π x₀ := by
    intro n
    induction n with
    | zero =>
      exact ⟨x₀, by rw [pow_one]; exact (hker _).mp h0, rfl⟩
    | succ n ih =>
      rcases ih with ⟨x, hpx, hπx⟩
      have hderiv_ne : π (P.derivative.eval x) ≠ 0 := by
        have heq : π (P.derivative.eval x) = π (P.derivative.eval x₀) := by
          rw [← Polynomial.eval₂_id, ← Polynomial.eval₂_id, Polynomial.hom_eval₂,
            Polynomial.hom_eval₂, hπx]
        rw [heq]
        exact h0'
      have hu : IsUnit (P.derivative.eval x) := isUnit_of_map_ne_zero hpM hker hsurj hderiv_ne
      rcases hu.exists_right_inv with ⟨u, hu_inv⟩
      let δ : S := -(u * P.eval x)
      rcases aeval_add_taylor P x δ with ⟨q, hq⟩
      refine ⟨x + δ, ?_, ?_⟩
      · rw [hq]
        have hlin : P.eval x + P.derivative.eval x * δ = 0 := by
          dsimp [δ]
          have h1 : P.derivative.eval x * -(u * P.eval x) =
              -(P.derivative.eval x * u) * P.eval x := by ring
          rw [h1, hu_inv]
          ring
        rw [hlin, zero_add]
        rcases hpx with ⟨c, hc⟩
        have hδ : δ = (p : S) ^ (n + 1) * (-(u * c)) := by
          dsimp [δ]; rw [hc]; ring
        rw [hδ, mul_pow, ← pow_mul]
        have hexp : n + 2 ≤ (n + 1) * 2 := by omega
        exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (pow_dvd_pow (p : S) hexp) _) _
      · rw [map_add, hπx]
        have hπev : π (P.eval x) = 0 := by
          rw [hker]
          exact (dvd_pow_self (p : S) (Nat.succ_ne_zero n)).trans hpx
        simp [δ, hπev]
  rcases hstep M with ⟨x, hpx, hπx⟩
  refine ⟨x, ?_, hπx⟩
  rcases hpx with ⟨c, hc⟩
  rw [hc, pow_succ, hpM, zero_mul, zero_mul]

/-- If `L : List S` consists of roots of `P : S[X]` whose pairwise differences are units,
then `∏_{ω ∈ L} (X - C ω)` divides `P`. -/
private lemma list_prod_X_sub_C_dvd {S : Type*} [CommRing S] (P : S[X]) :
    ∀ (L : List S), (∀ ω ∈ L, P.eval ω = 0) →
      L.Pairwise (fun a b => IsUnit (a - b)) →
      (L.map (fun ω => X - C ω)).prod ∣ P
  | [], _, _ => by simp
  | a :: rest, hroots, hpair => by
    rw [List.pairwise_cons] at hpair
    have hrest_dvd : (rest.map (fun ω => X - C ω)).prod ∣ P :=
      list_prod_X_sub_C_dvd P rest (fun ω hω => hroots ω (List.mem_cons_of_mem a hω)) hpair.2
    rcases hrest_dvd with ⟨Q, hQ⟩
    have hPa : P.eval a = 0 := hroots a (List.mem_cons_self ..)
    rw [hQ, Polynomial.eval_mul] at hPa
    have hprod_unit : IsUnit ((rest.map (fun ω => X - C ω)).prod.eval a) := by
      rw [Polynomial.eval_list_prod]
      have hmap : (rest.map (fun ω => X - C ω)).map (Polynomial.eval a) =
          rest.map (fun ω => a - ω) := by
        rw [List.map_map]
        refine List.map_congr_left fun ω _ => ?_
        simp
      rw [hmap]
      have hprod_aux : ∀ L : List S, (∀ ω ∈ L, IsUnit (a - ω)) →
          IsUnit (L.map (fun ω => a - ω)).prod := by
        intro L hL
        induction L with
        | nil => simp
        | cons c cs ih =>
          simp only [List.map_cons, List.prod_cons]
          exact (hL c (List.mem_cons_self ..)).mul
            (ih (fun ω hω => hL ω (List.mem_cons_of_mem c hω)))
      exact hprod_aux rest hpair.1
    have hQa : Q.eval a = 0 := by
      rcases hprod_unit.exists_left_inv with ⟨u, hu⟩
      have h1 := congrArg (fun z => u * z) hPa
      rw [mul_zero, ← mul_assoc, hu, one_mul] at h1
      exact h1
    have hdvdQ : X - C a ∣ Q := Polynomial.dvd_iff_isRoot.mpr hQa
    rcases hdvdQ with ⟨R, hR⟩
    refine ⟨R, ?_⟩
    simp only [List.map_cons, List.prod_cons]
    rw [hQ, hR]
    ring

/-- Construction of `UnramifiedData p M m` for any prime `p`, `1 ≤ M`, `0 < m`, `p ∤ m`. -/
private lemma exists_unramifiedData {p M m : ℕ} (hp : p.Prime) (hM : 1 ≤ M)
    (hm : 0 < m) (hpm : ¬ p ∣ m) :
    ∃ (F : Type) (_ : Field F) (_ : Finite F) (_ : CharP F p), Nonempty (UnramifiedData p M m F) := by
  have : Fact p.Prime := ⟨hp⟩
  let F := (X ^ m - 1 : (ZMod p)[X]).SplittingField
  have : Finite F := Module.finite_of_finite (ZMod p)
  have hf_pos : 0 < Module.finrank (ZMod p) F := Module.finrank_pos
  let f := Module.finrank (ZMod p) F
  have hcardF : Nat.card F = p ^ f := by
    let b := Module.finBasis (ZMod p) F
    rw [Nat.card_congr b.equivFun.toEquiv, Nat.card_fun, Nat.card_zmod, Nat.card_fin]
  obtain ⟨α, hα⟩ := Field.exists_primitive_element (ZMod p) F
  let h₀ : (ZMod p)[X] := minpoly (ZMod p) α
  have hh₀_monic : h₀.Monic := minpoly.monic (Algebra.IsIntegral.isIntegral α)
  have hh₀_irred : Irreducible h₀ := minpoly.irreducible (Algebra.IsIntegral.isIntegral α)
  have hh₀_deg : h₀.natDegree = f := by
    have h1 := IntermediateField.adjoin.finrank (Algebra.IsIntegral.isIntegral (R := ZMod p) α)
    rw [hα, IntermediateField.finrank_top'] at h1
    exact h1.symm
  let h : (ZMod (p ^ M))[X] := liftMonicPoly p M h₀
  have hh_monic : h.Monic := liftMonicPoly_monic hp hM
  have hh_deg : h.natDegree = f := (liftMonicPoly_natDegree hp hM).trans hh₀_deg
  let castMod : ZMod (p ^ M) →+* ZMod p :=
    ZMod.castHom (dvd_pow_self p (by omega : M ≠ 0)) (ZMod p)
  have hh_map : h.map castMod = h₀ := liftMonicPoly_map hp hM hh₀_monic
  let baseToF : ZMod (p ^ M) →+* F := (algebraMap (ZMod p) F).comp castMod
  have hα_root : Polynomial.eval₂ baseToF α h = 0 := by
    change Polynomial.eval₂ ((algebraMap (ZMod p) F).comp castMod) α h = 0
    rw [← Polynomial.eval₂_map, hh_map, ← Polynomial.aeval_def]
    exact minpoly.aeval (ZMod p) α
  let S := AdjoinRoot h
  let π : S →+* F := AdjoinRoot.lift baseToF α hα_root
  have hπ_of : ∀ c : ZMod (p ^ M), π (AdjoinRoot.of h c) = baseToF c := fun c =>
    AdjoinRoot.lift_of hα_root
  have hπ_root : π (AdjoinRoot.root h) = α := AdjoinRoot.lift_root hα_root
  -- PowerBasis of F over ZMod p given by α
  let pbF : PowerBasis (ZMod p) F :=
    (IntermediateField.adjoin.powerBasis (Algebra.IsIntegral.isIntegral (R := ZMod p) α)).map
      (IntermediateField.topEquiv.symm.trans (IntermediateField.equivOfEq hα.symm)).symm
  have hpbF_gen : pbF.gen = α := rfl
  have hpbF_dim : pbF.dim = f := by
    rw [← hh₀_deg]
    exact IntermediateField.adjoin.powerBasis_dim (Algebra.IsIntegral.isIntegral (R := ZMod p) α)
  -- PowerBasis of S over ZMod (p ^ M)
  let pbS := AdjoinRoot.powerBasis' hh_monic
  have hpbS_dim : pbS.dim = f := (AdjoinRoot.powerBasis'_dim hh_monic).trans hh_deg
  have hπ_surj : Function.Surjective π := by
    intro z
    let v := pbF.basis.equivFun z
    let s : S := ∑ i : Fin pbF.dim, AdjoinRoot.of h ((v i).val : ZMod (p ^ M)) *
      (AdjoinRoot.root h) ^ (i : ℕ)
    refine ⟨s, ?_⟩
    dsimp [s]
    rw [map_sum]
    have hterm : ∀ i : Fin pbF.dim,
        π (AdjoinRoot.of h ((v i).val : ZMod (p ^ M)) * (AdjoinRoot.root h) ^ (i : ℕ)) =
        v i • pbF.basis i := by
      intro i
      rw [map_mul, map_pow, hπ_of, hπ_root]
      have hcast : castMod ((v i).val : ZMod (p ^ M)) = v i := by
        rw [map_natCast, ZMod.natCast_zmod_val]
      change algebraMap (ZMod p) F (castMod ((v i).val : ZMod (p ^ M))) * α ^ (i : ℕ) =
        v i • pbF.basis i
      rw [hcast, Algebra.smul_def, pbF.basis_eq_pow, hpbF_gen]
    simp_rw [hterm]
    exact pbF.basis.sum_equivFun z
  have hπ_ker : ∀ x : S, π x = 0 ↔ (p : S) ∣ x := by
    intro x
    constructor
    · intro hx
      let w := pbS.basis.equivFun x
      have hx_sum : ∑ i : Fin pbS.dim, w i • pbS.basis i = x := pbS.basis.sum_equivFun x
      have hπ_sum : ∑ i : Fin pbS.dim, castMod (w i) • α ^ (i : ℕ) = 0 := by
        rw [← hx, ← hx_sum, map_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [pbS.basis_eq_pow]
        have hsmul : w i • pbS.gen ^ (i : ℕ) = AdjoinRoot.of h (w i) * (AdjoinRoot.root h) ^ (i : ℕ) := by
          rw [Algebra.smul_def]; rfl
        rw [hsmul, map_mul, map_pow, hπ_of, hπ_root, Algebra.smul_def]
        rfl
      -- Transfer via Fin.cast from pbS.dim to pbF.dim
      let eDim : Fin pbS.dim ≃ Fin pbF.dim := finCongr (hpbS_dim.trans hpbF_dim.symm)
      have hlin : ∑ j : Fin pbF.dim, castMod (w (eDim.symm j)) • pbF.basis j = 0 := by
        rw [← eDim.sum_comp]
        convert hπ_sum using 1
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [eDim.symm_apply_apply, pbF.basis_eq_pow, hpbF_gen]
        rfl
      have hall0 : ∀ i : Fin pbS.dim, castMod (w i) = 0 := by
        intro i
        have hli := linearIndependent_iff'.mp pbF.basis.linearIndependent Finset.univ
          (fun j => castMod (w (eDim.symm j))) hlin (eDim i) (Finset.mem_univ _)
        rwa [eDim.symm_apply_apply] at hli
      rw [← hx_sum]
      refine Finset.dvd_sum fun i _ => ?_
      have hdvd_val : p ∣ (w i).val := by
        have h0 := hall0 i
        have h1 : ((w i).val : ZMod p) = 0 := by
          have : castMod ((w i).val : ZMod (p ^ M)) = castMod (w i) := by
            rw [ZMod.natCast_zmod_val]
          rw [← this, map_natCast] at h0
          exact h0
        exact (ZMod.natCast_eq_zero_iff (w i).val p).mp h1
      rcases hdvd_val with ⟨c, hc⟩
      have hwi : w i = (p : ZMod (p ^ M)) * (c : ZMod (p ^ M)) := by
        have h1 : ((w i).val : ZMod (p ^ M)) = w i := ZMod.natCast_zmod_val (w i)
        rw [← h1, hc, Nat.cast_mul]
      rw [hwi, mul_smul]
      have hps : ((p : ZMod (p ^ M)) • ((c : ZMod (p ^ M)) • pbS.basis i)) =
          (p : S) * ((c : ZMod (p ^ M)) • pbS.basis i) := by
        rw [Algebra.smul_def, map_natCast]
      rw [hps]
      exact dvd_mul_right _ _
    · rintro ⟨c, rfl⟩
      rw [map_mul, map_natCast, CharP.cast_eq_zero, zero_mul]
  have hpM_zero : (p : S) ^ M = 0 := by
    have h1 : ((p ^ M : ℕ) : ZMod (p ^ M)) = 0 := ZMod.natCast_self (p ^ M)
    have h2 := congrArg (AdjoinRoot.of h) h1
    rw [map_natCast, map_zero, Nat.cast_pow] at h2
    exact h2
  -- Frobenius lift σ : S →+* S
  let hS : S[X] := h.map (AdjoinRoot.of h)
  have hS_eval_π : ∀ x : S, π (hS.eval x) = h₀.aeval (π x) := by
    intro x
    change π (Polynomial.eval x (h.map (AdjoinRoot.of h))) = Polynomial.aeval (π x) h₀
    rw [Polynomial.eval_map, Polynomial.hom_eval₂, Polynomial.aeval_def]
    have hcomp : π.comp (AdjoinRoot.of h) = baseToF := by
      ext c; exact hπ_of c
    rw [hcomp, ← hh_map, Polynomial.eval₂_map]
  have hS_deriv_π : ∀ x : S, π (hS.derivative.eval x) = h₀.derivative.aeval (π x) := by
    intro x
    have hd : hS.derivative = h.derivative.map (AdjoinRoot.of h) := Polynomial.derivative_map h _
    rw [hd, Polynomial.eval_map, Polynomial.hom_eval₂, Polynomial.aeval_def]
    have hcomp : π.comp (AdjoinRoot.of h) = baseToF := by
      ext c; exact hπ_of c
    rw [hcomp, ← hh_map, Polynomial.derivative_map, Polynomial.eval₂_map]
  have hαp_root : π (hS.eval ((AdjoinRoot.root h) ^ p)) = 0 := by
    rw [hS_eval_π, map_pow, hπ_root]
    have h1 : h₀.aeval (α ^ p) = (h₀.aeval α) ^ p := by
      have hcomp : (frobenius F p).comp (algebraMap (ZMod p) F) = algebraMap (ZMod p) F := by
        ext c
        rw [RingHom.comp_apply, frobenius_def, ← map_pow, ZMod.pow_card c]
      rw [Polynomial.aeval_def, Polynomial.aeval_def]
      symm
      rw [← frobenius_def (R := F) (p := p), Polynomial.hom_eval₂, hcomp, frobenius_def]
    rw [h1, minpoly.aeval, zero_pow hp.ne_zero]
  have hαp_deriv : π (hS.derivative.eval ((AdjoinRoot.root h) ^ p)) ≠ 0 := by
    rw [hS_deriv_π, map_pow, hπ_root]
    have h1 : h₀.derivative.aeval (α ^ p) = (h₀.derivative.aeval α) ^ p := by
      have hcomp : (frobenius F p).comp (algebraMap (ZMod p) F) = algebraMap (ZMod p) F := by
        ext c
        rw [RingHom.comp_apply, frobenius_def, ← map_pow, ZMod.pow_card c]
      rw [Polynomial.aeval_def, Polynomial.aeval_def]
      symm
      rw [← frobenius_def (R := F) (p := p), Polynomial.hom_eval₂, hcomp, frobenius_def]
    rw [h1]
    have hsep : h₀.Separable := PerfectField.separable_of_irreducible hh₀_irred
    have hne : h₀.derivative.aeval α ≠ 0 := by
      intro h0
      have hcop : IsCoprime h₀ h₀.derivative := hsep
      rcases hcop with ⟨a, b, hab⟩
      have hev := congrArg (Polynomial.aeval α) hab
      rw [map_add, map_mul, map_mul, minpoly.aeval, h0, mul_zero, mul_zero, add_zero, map_one] at hev
      exact zero_ne_one hev
    exact pow_ne_zero p hne
  obtain ⟨γ₁, hγ₁_root, hγ₁_π⟩ :=
    exists_hensel_root hpM_zero hπ_ker hπ_surj hS ((AdjoinRoot.root h) ^ p) hαp_root hαp_deriv
  have hγ₁_eval2 : Polynomial.eval₂ (AdjoinRoot.of h) γ₁ h = 0 := by
    rwa [← Polynomial.eval_map]
  let σ : S →+* S := AdjoinRoot.lift (AdjoinRoot.of h) γ₁ hγ₁_eval2
  have hσ_mod : ∀ x : S, π (σ x) = (π x) ^ p := by
    intro x
    induction x using AdjoinRoot.induction_on with
    | ih q =>
      have h1 : σ (AdjoinRoot.mk h q) = Polynomial.eval₂ (AdjoinRoot.of h) γ₁ q :=
        AdjoinRoot.lift_mk hγ₁_eval2 q
      have h2 : π (AdjoinRoot.mk h q) = Polynomial.eval₂ baseToF α q :=
        AdjoinRoot.lift_mk hα_root q
      rw [h1, h2, Polynomial.hom_eval₂, hγ₁_π, map_pow, hπ_root]
      have hcomp1 : π.comp (AdjoinRoot.of h) = baseToF := by ext c; exact hπ_of c
      have hcomp2 : (frobenius F p).comp baseToF = baseToF := by
        ext c
        change (algebraMap (ZMod p) F (castMod c)) ^ p = algebraMap (ZMod p) F (castMod c)
        rw [← map_pow, ZMod.pow_card]
      rw [hcomp1]
      symm
      rw [← frobenius_def (R := F) (p := p), Polynomial.hom_eval₂, hcomp2, frobenius_def]
  -- Teichmüller roots of X ^ m - 1 in S
  let P_F : F[X] := X ^ m - 1
  have hPF_eq : P_F = (X ^ m - 1 : (ZMod p)[X]).map (algebraMap (ZMod p) F) := by
    simp [P_F]
  have hPF_splits : P_F.Splits := by
    rw [hPF_eq]
    exact Polynomial.SplittingField.splits (X ^ m - 1 : (ZMod p)[X])
  have hPF_sep : P_F.Separable := by
    have hmF : (m : F) ≠ 0 := by
      intro h0
      exact hpm ((CharP.cast_eq_zero_iff F p m).mp h0)
    have hd : P_F.derivative = C (m : F) * X ^ (m - 1) := by
      dsimp [P_F]
      rw [Polynomial.derivative_sub, Polynomial.derivative_X_pow, Polynomial.derivative_one,
        sub_zero]
    rw [Polynomial.Separable]
    refine ⟨-1, C (m : F)⁻¹ * X, ?_⟩
    rw [hd]
    have hXm : X * X ^ (m - 1) = (X ^ m : F[X]) := by
      rw [← pow_succ', Nat.sub_add_cancel hm]
    calc
      -1 * (X ^ m - 1) + C (m : F)⁻¹ * X * (C (m : F) * X ^ (m - 1))
          = -X ^ m + 1 + C ((m : F)⁻¹ * (m : F)) * (X * X ^ (m - 1)) := by
            rw [map_mul]; ring
      _ = 1 := by rw [inv_mul_cancel₀ hmF, map_one, hXm]; ring
  have hPF_nodup : P_F.roots.Nodup := Polynomial.nodup_roots hPF_sep
  have hPF_card : P_F.roots.card = m := by
    rw [← Polynomial.Splits.natDegree_eq_card_roots hPF_splits]
    simpa [P_F] using Polynomial.natDegree_X_pow_sub_C (n := m) (r := (1 : F))
  obtain ⟨L₀, hL₀⟩ := Quotient.exists_rep P_F.roots
  have hL₀_coe : (L₀ : Multiset F) = P_F.roots := hL₀
  have hL₀_nodup : L₀.Nodup := by
    rw [← Multiset.coe_nodup, hL₀_coe]
    exact hPF_nodup
  have hL₀_len : L₀.length = m := by
    rw [← Multiset.coe_card, hL₀_coe]
    exact hPF_card
  have hL₀_root : ∀ a ∈ L₀, a ^ m = 1 := by
    intro a ha
    have ha' : a ∈ P_F.roots := by rw [← hL₀_coe]; exact ha
    have his : P_F.IsRoot a := Polynomial.isRoot_of_mem_roots ha'
    simpa [P_F, sub_eq_zero] using his
  -- Teichmüller lift τ : F → S
  have hpowF : ∀ a : F, a ^ (p ^ f) = a := by
    intro a
    by_cases ha : a = 0
    · rw [ha, zero_pow (pow_ne_zero f hp.ne_zero)]
    · have h1 : a ^ (Nat.card F - 1) = 1 := by
        let _ : Fintype F := Fintype.ofFinite F
        rw [Nat.card_eq_fintype_card]
        exact FiniteField.pow_card_sub_one_eq_one a ha
      have hpos : 1 ≤ p ^ f := Nat.one_le_pow f p hp.pos
      have h2 : a ^ (p ^ f) = a ^ (p ^ f - 1) * a := by
        rw [← pow_succ, Nat.sub_add_cancel hpos]
      rw [h2, ← hcardF, h1, one_mul]
  have hpowF_mul : ∀ (n : ℕ) (a : F), a ^ (p ^ (f * n)) = a := by
    intro n a
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Nat.mul_succ, pow_add, pow_mul, ih, hpowF]
  have hπ_surj' := hπ_surj
  choose lift hlift using hπ_surj'
  let τ : F → S := fun a => (lift a) ^ (p ^ (f * M))
  have hτ_π : ∀ a : F, π (τ a) = a := by
    intro a
    dsimp [τ]
    rw [map_pow, hlift, hpowF_mul M a]
  have hτ_pow_m : ∀ a : F, a ^ m = 1 → (τ a) ^ m = 1 := by
    intro a ha
    dsimp [τ]
    rw [← pow_mul, mul_comm (p ^ (f * M)) m, pow_mul]
    have h1 : π ((lift a) ^ m - 1) = 0 := by
      rw [map_sub, map_pow, hlift, map_one, ha, sub_self]
    have hdvd : (p : S) ∣ (lift a) ^ m - 1 := (hπ_ker _).mp h1
    have h2 : (p : S) ^ (f * M + 1) ∣ (1 + ((lift a) ^ m - 1)) ^ (p ^ (f * M)) - 1 :=
      pow_prime_pow_sub_one_dvd hp (f * M) hdvd
    rw [add_sub_cancel] at h2
    have hle : M ≤ f * M + 1 := by
      have : M ≤ f * M := Nat.le_mul_of_pos_left M hf_pos
      omega
    have hzero : (p : S) ^ (f * M + 1) = 0 := by
      rcases pow_dvd_pow (p : S) hle with ⟨t, ht⟩
      rw [ht, hpM_zero, zero_mul]
    rw [hzero, zero_dvd_iff, sub_eq_zero] at h2
    exact h2
  have hτ_σ : ∀ a : F, σ (τ a) = (τ a) ^ p := by
    intro a
    dsimp [τ]
    rw [map_pow, ← pow_mul, mul_comm (p ^ (f * M)) p]
    have h1 : π (σ (lift a) - (lift a) ^ p) = 0 := by
      rw [map_sub, hσ_mod, map_pow, sub_self]
    have hdvd : (p : S) ∣ σ (lift a) - (lift a) ^ p := (hπ_ker _).mp h1
    have h2 := pow_prime_pow_sub_pow_dvd hp (f * M) hdvd
    have hle : M ≤ f * M + 1 := by
      have : M ≤ f * M := Nat.le_mul_of_pos_left M hf_pos
      omega
    have hzero : (p : S) ^ (f * M + 1) = 0 := by
      rcases pow_dvd_pow (p : S) hle with ⟨t, ht⟩
      rw [ht, hpM_zero, zero_mul]
    rw [hzero, zero_dvd_iff, sub_eq_zero, ← pow_mul] at h2
    exact h2
  let roots : List S := L₀.map τ
  have hroots_pair : roots.Pairwise (fun x y => IsUnit (x - y)) := by
    dsimp [roots]
    rw [List.pairwise_map]
    refine hL₀_nodup.imp fun {a b} hab => ?_
    apply isUnit_of_map_ne_zero hpM_zero hπ_ker hπ_surj
    rw [map_sub, hτ_π, hτ_π]
    exact sub_ne_zero.mpr hab
  have hroots_dvd : (roots.map (fun ω => X - C ω)).prod ∣ (X ^ m - 1 : S[X]) := by
    refine list_prod_X_sub_C_dvd (X ^ m - 1) roots (fun ω hω => ?_) hroots_pair
    rcases List.mem_map.mp hω with ⟨a, ha, rfl⟩
    simp [hτ_pow_m a (hL₀_root a ha)]
  have hNontrivS : Nontrivial S := by
    refine ⟨⟨0, 1, fun h01 => ?_⟩⟩
    have h := congrArg π h01
    rw [map_zero, map_one] at h
    exact zero_ne_one h
  have hprod_monic_deg : ∀ L : List S,
      (L.map (fun ω => X - C ω)).prod.Monic ∧ (L.map (fun ω => X - C ω)).prod.natDegree = L.length := by
    intro L
    induction L with
    | nil => simp [Polynomial.monic_one]
    | cons ω rest ih =>
      simp only [List.map_cons, List.prod_cons, List.length_cons]
      have h1 : (X - C ω).Monic := Polynomial.monic_X_sub_C ω
      refine ⟨h1.mul ih.1, ?_⟩
      rw [h1.natDegree_mul' ih.1.ne_zero, Polynomial.natDegree_X_sub_C, ih.2, add_comm]
  have hprod_monic : (roots.map (fun ω => X - C ω)).prod.Monic := (hprod_monic_deg roots).1
  have hprod_deg : (roots.map (fun ω => X - C ω)).prod.natDegree = m := by
    rw [(hprod_monic_deg roots).2]
    simp [roots, hL₀_len]
  have hroots_prod : (roots.map (fun ω => X - C ω)).prod = X ^ m - 1 := by
    rcases hroots_dvd with ⟨Q, hQ⟩
    have hXm_monic : (X ^ m - 1 : S[X]).Monic := by
      simpa using Polynomial.monic_X_pow_sub_C (1 : S) hm.ne'
    have hQne : Q ≠ 0 := by
      rintro rfl
      rw [mul_zero] at hQ
      exact hXm_monic.ne_zero hQ
    have hQ_monic : Q.Monic := by
      have hlc := congrArg Polynomial.leadingCoeff hQ
      have hmul_lc : ((roots.map (fun ω => X - C ω)).prod * Q).leadingCoeff = Q.leadingCoeff := by
        rw [Polynomial.leadingCoeff_mul', hprod_monic.leadingCoeff, one_mul]
        rw [hprod_monic.leadingCoeff, one_mul]
        exact Polynomial.leadingCoeff_ne_zero.mpr hQne
      rw [hXm_monic.leadingCoeff, hmul_lc] at hlc
      exact hlc.symm
    have hdeg_eq : (X ^ m - 1 : S[X]).natDegree = m := by
      simpa using Polynomial.natDegree_X_pow_sub_C (n := m) (r := (1 : S))
    have hQ_deg : Q.natDegree = 0 := by
      have hd := congrArg Polynomial.natDegree hQ
      rw [hdeg_eq, hprod_monic.natDegree_mul' hQ_monic.ne_zero, hprod_deg] at hd
      omega
    have hQ_one : Q = 1 := Polynomial.eq_one_of_monic_natDegree_zero hQ_monic hQ_deg
    rw [hQ, hQ_one, mul_one]
  -- Multiplicativity of τ and primitive m-th root ζ
  have hτ_mul : ∀ a b : F, τ (a * b) = τ a * τ b := by
    intro a b
    dsimp [τ]
    rw [← mul_pow]
    have hdvd : (p : S) ∣ lift (a * b) - lift a * lift b := by
      rw [← hπ_ker, map_sub, map_mul, hlift, hlift, hlift, sub_self]
    have h2 := pow_prime_pow_sub_pow_dvd hp (f * M) hdvd
    have hle : M ≤ f * M + 1 := by
      have : M ≤ f * M := Nat.le_mul_of_pos_left M hf_pos
      omega
    have hzero : (p : S) ^ (f * M + 1) = 0 := by
      rcases pow_dvd_pow (p : S) hle with ⟨t, ht⟩
      rw [ht, hpM_zero, zero_mul]
    rw [hzero, zero_dvd_iff, sub_eq_zero] at h2
    exact h2
  have hτ_one : τ 1 = 1 := by
    dsimp [τ]
    have hdvd : (p : S) ∣ lift 1 - 1 := by
      rw [← hπ_ker, map_sub, hlift, map_one, sub_self]
    have h2 := pow_prime_pow_sub_one_dvd hp (f * M) hdvd
    rw [add_sub_cancel] at h2
    have hle : M ≤ f * M + 1 := by
      have : M ≤ f * M := Nat.le_mul_of_pos_left M hf_pos
      omega
    have hzero : (p : S) ^ (f * M + 1) = 0 := by
      rcases pow_dvd_pow (p : S) hle with ⟨t, ht⟩
      rw [ht, hpM_zero, zero_mul]
    rw [hzero, zero_dvd_iff, sub_eq_zero] at h2
    exact h2
  have hτ_pow : ∀ (a : F) (n : ℕ), τ (a ^ n) = (τ a) ^ n := by
    intro a n
    induction n with
    | zero => rw [pow_zero, pow_zero, hτ_one]
    | succ n ih => rw [pow_succ, pow_succ, hτ_mul, ih]
  -- Pick a cyclic generator u of Fˣ and extract ḡ of exact order m
  obtain ⟨u, hu_gen⟩ := IsCyclic.exists_generator (α := Fˣ)
  let N_F := orderOf u
  have hNF_pos : 0 < N_F := orderOf_pos u
  have hu_pow_all : ∀ x : Fˣ, ∃ k : ℕ, u ^ k = x := fun x => by
    have hmem : x ∈ Subgroup.zpowers u := hu_gen x
    rcases (mem_powers_iff_mem_zpowers (x := u)).mpr hmem with ⟨k, hk⟩
    exact ⟨k, hk⟩
  have hm_dvd_NF : m ∣ N_F := by
    let d := Nat.gcd m N_F
    have hd_pos : 0 < d := Nat.gcd_pos_of_pos_left N_F hm
    have hroot_d : ∀ a ∈ L₀, a ∈ (X ^ d - 1 : F[X]).roots := by
      intro a ha
      have ha_m : a ^ m = 1 := hL₀_root a ha
      have ha_ne : a ≠ 0 := fun hz => by
        rw [hz, zero_pow hm.ne'] at ha_m; exact zero_ne_one ha_m
      obtain ⟨k, hk⟩ := hu_pow_all (Units.mk0 a ha_ne)
      have hukm : u ^ (k * m) = 1 := by
        rw [pow_mul, hk]
        ext; exact ha_m
      have hNF_dvd : N_F ∣ k * m := orderOf_dvd_of_pow_eq_one hukm
      have hNF_div_dvd : N_F / d ∣ k := by
        have hcop : Nat.Coprime (N_F / d) (m / d) := Nat.coprime_div_gcd_div_gcd hd_pos |>.symm
        have hdvd1 : N_F / d ∣ k * (m / d) := by
          have h1 : d * (N_F / d) ∣ d * (k * (m / d)) := by
            rw [Nat.mul_div_cancel' (Nat.gcd_dvd_right m N_F), ← mul_assoc, mul_comm d k,
              mul_assoc, Nat.mul_div_cancel' (Nat.gcd_dvd_left m N_F)]
            exact hNF_dvd
          exact (Nat.mul_dvd_mul_iff_left hd_pos).mp h1
        exact hcop.dvd_of_dvd_mul_right hdvd1
      rcases hNF_div_dvd with ⟨q, hq⟩
      have had : a ^ d = 1 := by
        have h1 : (Units.mk0 a ha_ne) ^ d = 1 := by
          rw [← hk, ← pow_mul, hq, show N_F / d * q * d = N_F * q by
            rw [mul_assoc, mul_comm q d, ← mul_assoc, Nat.div_mul_cancel (Nat.gcd_dvd_right m N_F)],
            pow_mul, pow_orderOf_eq_one, one_pow]
        exact congrArg Units.val h1
      rw [Polynomial.mem_roots]
      · simp [Polynomial.IsRoot.def, had]
      · exact (show (X ^ d - 1 : F[X]).Monic by
          simpa using Polynomial.monic_X_pow_sub_C (1 : F) hd_pos.ne').ne_zero
    have hsub : (L₀ : Multiset F) ≤ (X ^ d - 1 : F[X]).roots := by
      rw [Multiset.le_iff_subset (Multiset.coe_nodup.mpr hL₀_nodup)]
      intro a ha
      exact hroot_d a ha
    have hle : m ≤ d := by
      calc m = L₀.length := hL₀_len.symm
        _ = (L₀ : Multiset F).card := (Multiset.coe_card L₀).symm
        _ ≤ (X ^ d - 1 : F[X]).roots.card := Multiset.card_le_card hsub
        _ ≤ (X ^ d - 1 : F[X]).natDegree := Polynomial.card_roots' _
        _ = d := by simpa using Polynomial.natDegree_X_pow_sub_C (n := d) (r := (1 : F))
    have hd_dvd_m : d ∣ m := Nat.gcd_dvd_left m N_F
    have hd_eq : d = m := le_antisymm (Nat.le_of_dvd hm hd_dvd_m) hle
    rw [← hd_eq]
    exact Nat.gcd_dvd_right m N_F
  let g_u : Fˣ := u ^ (N_F / m)
  let g_F : F := (g_u : F)
  have hgF_pow_m : g_F ^ m = 1 := by
    change ((u ^ (N_F / m) : Fˣ) : F) ^ m = 1
    rw [← Units.val_pow_eq_pow_val, ← pow_mul, Nat.div_mul_cancel hm_dvd_NF, pow_orderOf_eq_one,
      Units.val_one]
  have hgF_prim : ∀ d : ℕ, 0 < d → d < m → g_F ^ d ≠ 1 := by
    intro d hd_pos hd_lt h1
    have h1u : g_u ^ d = 1 := Units.ext h1
    dsimp [g_u] at h1u
    rw [← pow_mul] at h1u
    have hdvd := orderOf_dvd_of_pow_eq_one h1u
    have hpos_q : 0 < N_F / m := Nat.div_pos (Nat.le_of_dvd hNF_pos hm_dvd_NF) hm
    have hlt : N_F / m * d < N_F := by
      calc N_F / m * d < N_F / m * m := Nat.mul_lt_mul_of_pos_left hd_lt hpos_q
        _ = N_F := Nat.div_mul_cancel hm_dvd_NF
    have hle := Nat.le_of_dvd (Nat.mul_pos hpos_q hd_pos) hdvd
    omega
  have hgF_gen : ∀ a ∈ L₀, ∃ j : ℕ, a = g_F ^ j := by
    intro a ha
    have ha_m : a ^ m = 1 := hL₀_root a ha
    have ha_ne : a ≠ 0 := fun hz => by
      rw [hz, zero_pow hm.ne'] at ha_m; exact zero_ne_one ha_m
    obtain ⟨k, hk⟩ := hu_pow_all (Units.mk0 a ha_ne)
    have hukm : u ^ (k * m) = 1 := by
      rw [pow_mul, hk]; ext; exact ha_m
    have hNF_dvd : N_F ∣ k * m := orderOf_dvd_of_pow_eq_one hukm
    have hdiv : N_F / m ∣ k := by
      have h1 : N_F / m * m ∣ k * m := by rwa [Nat.div_mul_cancel hm_dvd_NF]
      exact (Nat.mul_dvd_mul_iff_right hm).mp h1
    rcases hdiv with ⟨j, rfl⟩
    refine ⟨j, ?_⟩
    have h2 : Units.mk0 a ha_ne = g_u ^ j := by
      dsimp [g_u]; rw [← pow_mul, hk]
    exact congrArg Units.val h2
  let ζ : S := τ g_F
  have hζ_pow_m : ζ ^ m = 1 := hτ_pow_m g_F hgF_pow_m
  have hζ_cycl : Polynomial.eval₂ (Int.castRingHom S) ζ (Polynomial.cyclotomic m ℤ) = 0 := by
    have hprod_int := Polynomial.prod_cyclotomic_eq_X_pow_sub_one hm (R := ℤ)
    have hev := congrArg (Polynomial.eval₂RingHom (Int.castRingHom S) ζ) hprod_int
    rw [map_prod, map_sub, map_pow, map_one, Polynomial.coe_eval₂RingHom, Polynomial.eval₂_X,
      hζ_pow_m, sub_self] at hev
    rw [← Finset.mul_prod_erase m.divisors _ (Nat.mem_divisors.mpr ⟨dvd_refl m, hm.ne'⟩)] at hev
    have hunit_rest : IsUnit (∏ d ∈ m.divisors.erase m,
        Polynomial.eval₂RingHom (Int.castRingHom S) ζ (Polynomial.cyclotomic d ℤ)) := by
      refine Finset.prod_induction _ IsUnit (fun _ _ ha hb => ha.mul hb) isUnit_one fun d hd => ?_
      apply isUnit_of_map_ne_zero hpM_zero hπ_ker hπ_surj
      have hd_mem := Finset.mem_of_mem_erase hd
      have hd_ne : d ≠ m := Finset.ne_of_mem_erase hd
      have hd_dvd : d ∣ m := (Nat.mem_divisors.mp hd_mem).1
      have hd_pos : 0 < d := Nat.pos_of_dvd_of_pos hd_dvd hm
      have hd_lt : d < m := lt_of_le_of_ne (Nat.le_of_dvd hm hd_dvd) hd_ne
      change π (Polynomial.eval₂ (Int.castRingHom S) ζ (Polynomial.cyclotomic d ℤ)) ≠ 0
      rw [Polynomial.hom_eval₂]
      have hcomp_int : π.comp (Int.castRingHom S) = Int.castRingHom F := RingHom.ext_int _ _
      rw [hcomp_int, hτ_π]
      intro h0
      have hdvd_p : Polynomial.cyclotomic d ℤ ∣ X ^ d - 1 :=
        Polynomial.cyclotomic.dvd_X_pow_sub_one d ℤ
      rcases hdvd_p with ⟨q, hq⟩
      have hev2 := congrArg (Polynomial.eval₂RingHom (Int.castRingHom F) g_F) hq
      rw [map_sub, map_pow, map_one, map_mul, Polynomial.coe_eval₂RingHom, Polynomial.eval₂_X,
        h0, zero_mul, sub_eq_zero] at hev2
      exact hgF_prim d hd_pos hd_lt hev2
    rcases hunit_rest.exists_right_inv with ⟨uinv, huinv⟩
    simp only [Polynomial.coe_eval₂RingHom] at huinv
    have h1 := congrArg (· * uinv) hev
    rw [mul_assoc, huinv, mul_one, zero_mul] at h1
    exact h1
  have hζ_gen : ∀ ω ∈ roots, ∃ a : ℕ, ω = ζ ^ a := by
    intro ω hω
    rcases List.mem_map.mp hω with ⟨a, ha, rfl⟩
    rcases hgF_gen a ha with ⟨j, rfl⟩
    exact ⟨j, hτ_pow g_F j⟩
  have hroots_nodup : (roots.map π).Nodup := by
    dsimp [roots]
    rw [List.map_map]
    have hcomp_eq : (π ∘ τ) = id := funext hτ_π
    rw [hcomp_eq, List.map_id]
    exact hL₀_nodup
  exact ⟨F, inferInstance, inferInstance, inferInstance, ⟨{
    f := f
    hf_pos := hf_pos
    hcardF := hcardF
    h := h
    hh_monic := hh_monic
    hh_deg := hh_deg
    π := π
    hπ_surj := hπ_surj
    hπ_ker := hπ_ker
    hpM_zero := hpM_zero
    σ := σ
    hσ_mod := hσ_mod
    roots := roots
    hroots_len := by simp [roots, hL₀_len]
    hroots_mem := fun ω hω => by
      rcases List.mem_map.mp hω with ⟨a, ha, rfl⟩
      exact ⟨hτ_pow_m a (hL₀_root a ha), hτ_σ a⟩
    hroots_prod := hroots_prod
    hroots_nodup := hroots_nodup
    ζ := ζ
    hζ_cycl := hζ_cycl
    hζ_gen := hζ_gen
  }⟩⟩

/- ### Part 4: Local quotient cardinality bounds at `p = 2` and `p = 3` -/

private lemma card_S_quot_p_pow {p M m : ℕ} {F : Type} [Field F] [Finite F] [CharP F p]
    (D : UnramifiedData p M m F) (e : ℕ) :
    let S := AdjoinRoot D.h
    Finite (S ⧸ Ideal.span {(p : S) ^ e}) ∧
      Nat.card (S ⧸ Ideal.span {(p : S) ^ e}) ∣ p ^ (D.f * e) := by
  intro S
  induction e with
  | zero =>
    have htop : Ideal.span ({(p : S) ^ 0} : Set S) = ⊤ := by
      rw [pow_zero]; exact Ideal.span_singleton_one
    have : Subsingleton (S ⧸ Ideal.span ({(p : S) ^ 0} : Set S)) :=
      Ideal.Quotient.subsingleton_iff.mpr htop
    exact ⟨Finite.of_subsingleton, by simp⟩
  | succ e ih =>
    have hfin1 : Finite (S ⧸ Ideal.span {(p : S)}) := by
      let eF : S ⧸ Ideal.span {(p : S)} →+* F :=
        Ideal.Quotient.lift _ D.π (fun x hx => by
          rw [Ideal.mem_span_singleton] at hx
          exact (D.hπ_ker x).mpr hx)
      have hinj : Function.Injective eF := by
        rw [injective_iff_map_eq_zero]
        intro z hz
        obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective z
        change D.π x = 0 at hz
        rw [Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton]
        exact (D.hπ_ker x).mp hz
      exact Finite.of_injective eF hinj
    have hcard1 : Nat.card (S ⧸ Ideal.span {(p : S)}) = p ^ D.f := by
      let eF : S ⧸ Ideal.span {(p : S)} →+* F :=
        Ideal.Quotient.lift _ D.π (fun x hx => by
          rw [Ideal.mem_span_singleton] at hx
          exact (D.hπ_ker x).mpr hx)
      have hsurj : Function.Surjective eF := fun y => by
        obtain ⟨x, rfl⟩ := D.hπ_surj y
        exact ⟨Ideal.Quotient.mk _ x, rfl⟩
      have hinj : Function.Injective eF := by
        rw [injective_iff_map_eq_zero]
        intro z hz
        obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective z
        change D.π x = 0 at hz
        rw [Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton]
        exact (D.hπ_ker x).mp hz
      rw [Nat.card_congr (Equiv.ofBijective eF ⟨hinj, hsurj⟩), D.hcardF]
    have hsup1 : Ideal.span {(p : S) ^ (e + 1)} ⊔ Ideal.span {(p : S) ^ e} =
        Ideal.span {(p : S) ^ e} := by
      refine sup_eq_right.mpr ?_
      rw [Ideal.span_singleton_le_iff_mem, Ideal.mem_span_singleton]
      exact pow_dvd_pow (p : S) (Nat.le_succ e)
    have hsup2 : Ideal.span {(p : S) ^ (e + 1)} ⊔ Ideal.span {(p : S)} =
        Ideal.span {(p : S)} := by
      refine sup_eq_right.mpr ?_
      rw [Ideal.span_singleton_le_iff_mem, Ideal.mem_span_singleton]
      exact dvd_pow_self (p : S) (Nat.succ_ne_zero e)
    have : Finite (S ⧸ (Ideal.span {(p : S) ^ (e + 1)} ⊔ Ideal.span {(p : S) ^ e})) := by
      rw [hsup1]; exact ih.1
    have : Finite (S ⧸ (Ideal.span {(p : S) ^ (e + 1)} ⊔ Ideal.span {(p : S)})) := by
      rw [hsup2]; exact hfin1
    have hmem : (p : S) ^ e * (p : S) ∈ Ideal.span {(p : S) ^ (e + 1)} := by
      rw [← pow_succ]; exact Ideal.subset_span rfl
    have ⟨hfin, hdvd⟩ := card_quotient_dvd_mul (Ideal.span {(p : S) ^ (e + 1)})
      ((p : S) ^ e) (p : S) hmem
    rw [hsup1, hsup2, hcard1] at hdvd
    refine ⟨hfin, hdvd.trans ?_⟩
    rw [Nat.mul_succ, pow_add]
    exact mul_dvd_mul_right ih.2 (p ^ D.f)

/-- `Nat.card (S[X] ⧸ (I ⊔ span {C (p ^ e)}))` divides `p ^ (f * e * Φ.natDegree)` when monic `Φ ∈ I`. -/
private lemma card_poly_quot_monic_p_pow {p M m : ℕ} {F : Type} [Field F] [Finite F] [CharP F p]
    (D : UnramifiedData p M m F)
    {I : Ideal (AdjoinRoot D.h)[X]} {Φ : (AdjoinRoot D.h)[X]} (hΦ : Φ.Monic) (hΦI : Φ ∈ I)
    (e : ℕ) (hpe : C ((p : AdjoinRoot D.h) ^ e) ∈ I) :
    Finite ((AdjoinRoot D.h)[X] ⧸ I) ∧
      Nat.card ((AdjoinRoot D.h)[X] ⧸ I) ∣ p ^ (D.f * e * Φ.natDegree) := by
  let S := AdjoinRoot D.h
  have ⟨hfinSe, hdvdSe⟩ := card_S_quot_p_pow D e
  let S_e := S ⧸ Ideal.span {(p : S) ^ e}
  have : Finite S_e := hfinSe
  let mkSe : S →+* S_e := Ideal.Quotient.mk _
  let Φe : S_e[X] := Φ.map mkSe
  have hΦe_monic : Φe.Monic := hΦ.map mkSe
  have hΦe_deg : Φe.natDegree ≤ Φ.natDegree := Polynomial.natDegree_map_le
  -- Build surjective ring hom S_e[X] ⧸ span {Φe} →+* S[X] ⧸ I
  let baseToQ : S_e →+* S[X] ⧸ I :=
    Ideal.Quotient.lift _ ((Ideal.Quotient.mk I).comp Polynomial.C) (fun x hx => by
      rw [Ideal.mem_span_singleton] at hx
      rcases hx with ⟨c, rfl⟩
      change Ideal.Quotient.mk I (C ((p : S) ^ e * c)) = 0
      rw [map_mul, Ideal.Quotient.eq_zero_iff_mem]
      exact Ideal.mul_mem_right _ I hpe)
  let polyToQ : S_e[X] →+* S[X] ⧸ I :=
    Polynomial.eval₂RingHom baseToQ (Ideal.Quotient.mk I X)
  have hpolyToQ_map : ∀ g : S[X], polyToQ (g.map mkSe) = Ideal.Quotient.mk I g := by
    intro g
    dsimp [polyToQ]
    rw [Polynomial.eval₂_map]
    have hcomp : baseToQ.comp mkSe = (Ideal.Quotient.mk I).comp Polynomial.C :=
      RingHom.ext fun _ => rfl
    rw [hcomp]
    induction g using Polynomial.induction_on' with
    | add a b iha ihb => rw [Polynomial.eval₂_add, map_add, iha, ihb]
    | monomial n a =>
      rw [Polynomial.eval₂_monomial, RingHom.comp_apply, ← map_pow, ← map_mul,
        ← Polynomial.C_mul_X_pow_eq_monomial]
  have hkerΦ : ∀ g ∈ Ideal.span ({Φe} : Set S_e[X]), polyToQ g = 0 := by
    intro g hg
    rw [Ideal.mem_span_singleton] at hg
    rcases hg with ⟨q, rfl⟩
    rw [map_mul, hpolyToQ_map Φ, Ideal.Quotient.eq_zero_iff_mem.mpr hΦI, zero_mul]
  let surjMap : S_e[X] ⧸ Ideal.span {Φe} →+* S[X] ⧸ I :=
    Ideal.Quotient.lift _ polyToQ hkerΦ
  have hsurj : Function.Surjective surjMap := by
    intro z
    obtain ⟨g, rfl⟩ := Ideal.Quotient.mk_surjective z
    refine ⟨Ideal.Quotient.mk _ (g.map mkSe), ?_⟩
    exact hpolyToQ_map g
  have ⟨hfinDom, hcardDom⟩ := card_adjoinRoot_monic hΦe_monic
  have : Finite (S_e[X] ⧸ Ideal.span {Φe}) := hfinDom
  refine ⟨Finite.of_surjective surjMap hsurj, ?_⟩
  have hdvd1 := AddSubgroup.card_dvd_of_surjective surjMap.toAddMonoidHom hsurj
  rw [hcardDom] at hdvd1
  refine hdvd1.trans ?_
  have hdvd2 : (Nat.card S_e) ^ Φe.natDegree ∣ (p ^ (D.f * e)) ^ Φe.natDegree :=
    pow_dvd_pow_of_dvd hdvdSe _
  rw [← pow_mul] at hdvd2
  exact hdvd2.trans (pow_dvd_pow p (Nat.mul_le_mul_left (D.f * e) hΦe_deg))

/-- If `C p ∈ I` and `Q ∈ I` satisfies `Q.map D.π = C u * ψ` with `u ≠ 0` and `ψ` monic in `F[X]`,
then `Nat.card (S[X] ⧸ I) ∣ p ^ (D.f * ψ.natDegree)`. -/
private lemma card_poly_quot_mod_p_of_monic {p M m : ℕ} {F : Type} [Field F] [Finite F] [CharP F p]
    (D : UnramifiedData p M m F)
    {I : Ideal (AdjoinRoot D.h)[X]} (hpI : C (p : AdjoinRoot D.h) ∈ I)
    {Q : (AdjoinRoot D.h)[X]} (hQI : Q ∈ I) {u : F} (hu : u ≠ 0)
    {ψ : F[X]} (hψ : ψ.Monic) (hmap : Q.map D.π = C u * ψ) :
    Finite ((AdjoinRoot D.h)[X] ⧸ I) ∧
      Nat.card ((AdjoinRoot D.h)[X] ⧸ I) ∣ p ^ (D.f * ψ.natDegree) := by
  let S := AdjoinRoot D.h
  let eF : S ⧸ Ideal.span {(p : S)} →+* F :=
    Ideal.Quotient.lift _ D.π (fun x hx => by
      rw [Ideal.mem_span_singleton] at hx
      exact (D.hπ_ker x).mpr hx)
  have heF_bij : Function.Bijective eF := by
    refine ⟨?_, fun y => by obtain ⟨x, rfl⟩ := D.hπ_surj y; exact ⟨Ideal.Quotient.mk _ x, rfl⟩⟩
    rw [injective_iff_map_eq_zero]
    intro z hz
    obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective z
    change D.π x = 0 at hz
    rw [Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton]
    exact (D.hπ_ker x).mp hz
  let invF : F →+* S ⧸ Ideal.span {(p : S)} := (RingEquiv.ofBijective eF heF_bij).symm.toRingHom
  let toQ_base : S ⧸ Ideal.span {(p : S)} →+* S[X] ⧸ I :=
    Ideal.Quotient.lift _ ((Ideal.Quotient.mk I).comp Polynomial.C) (fun x hx => by
      rw [Ideal.mem_span_singleton] at hx
      rcases hx with ⟨c, rfl⟩
      change Ideal.Quotient.mk I (C ((p : S) * c)) = 0
      rw [map_mul, Ideal.Quotient.eq_zero_iff_mem]
      exact Ideal.mul_mem_right _ I hpI)
  let baseF : F →+* S[X] ⧸ I := toQ_base.comp invF
  have hbaseF_π : ∀ x : S, baseF (D.π x) = Ideal.Quotient.mk I (C x) := by
    intro x
    change toQ_base (invF (eF (Ideal.Quotient.mk _ x))) = Ideal.Quotient.mk I (C x)
    have hinv : invF (eF (Ideal.Quotient.mk _ x)) = Ideal.Quotient.mk _ x := by
      let eqF := RingEquiv.ofBijective eF heF_bij
      change eqF.symm (eqF (Ideal.Quotient.mk _ x)) = Ideal.Quotient.mk _ x
      exact eqF.symm_apply_apply _
    rw [hinv]
    rfl
  let polyF : F[X] →+* S[X] ⧸ I := Polynomial.eval₂RingHom baseF (Ideal.Quotient.mk I X)
  have hpolyF_map : ∀ g : S[X], polyF (g.map D.π) = Ideal.Quotient.mk I g := by
    intro g
    dsimp [polyF]
    rw [Polynomial.eval₂_map]
    have hcomp : baseF.comp D.π = (Ideal.Quotient.mk I).comp Polynomial.C :=
      RingHom.ext fun c => hbaseF_π c
    rw [hcomp]
    induction g using Polynomial.induction_on' with
    | add a b iha ihb => rw [Polynomial.eval₂_add, map_add, iha, ihb]
    | monomial n a =>
      rw [Polynomial.eval₂_monomial, RingHom.comp_apply, ← map_pow, ← map_mul,
        ← Polynomial.C_mul_X_pow_eq_monomial]
  have hpolyF_ψ : polyF ψ = 0 := by
    have h1 : polyF (C u * ψ) = 0 := by
      rw [← hmap, hpolyF_map Q, Ideal.Quotient.eq_zero_iff_mem.mpr hQI]
    have h2 : polyF (C u⁻¹ * (C u * ψ)) = 0 := by rw [map_mul, h1, mul_zero]
    rw [← mul_assoc, ← map_mul, inv_mul_cancel₀ hu, map_one, one_mul] at h2
    exact h2
  let surjMap : F[X] ⧸ Ideal.span {ψ} →+* S[X] ⧸ I :=
    Ideal.Quotient.lift _ polyF (fun g hg => by
      rw [Ideal.mem_span_singleton] at hg
      rcases hg with ⟨q, rfl⟩
      rw [map_mul, hpolyF_ψ, zero_mul])
  have hsurj : Function.Surjective surjMap := by
    intro z
    obtain ⟨g, rfl⟩ := Ideal.Quotient.mk_surjective z
    exact ⟨Ideal.Quotient.mk _ (g.map D.π), hpolyF_map g⟩
  have ⟨hfinDom, hcardDom⟩ := card_adjoinRoot_monic hψ
  have : Finite (F[X] ⧸ Ideal.span {ψ}) := hfinDom
  refine ⟨Finite.of_surjective surjMap hsurj, ?_⟩
  have hdvd1 := AddSubgroup.card_dvd_of_surjective surjMap.toAddMonoidHom hsurj
  rw [hcardDom, D.hcardF, ← pow_mul] at hdvd1
  exact hdvd1

/-- If `z ∈ I` is a unit in `A`, then `A ⧸ I` has cardinality `1`. -/
private lemma card_quot_eq_one_of_isUnit_mem {A : Type*} [CommRing A] {I : Ideal A}
    {z : A} (hz : z ∈ I) (hu : IsUnit z) :
    Finite (A ⧸ I) ∧ Nat.card (A ⧸ I) = 1 := by
  have htop : I = ⊤ := Ideal.eq_top_of_isUnit_mem I hz hu
  have : Subsingleton (A ⧸ I) := Ideal.Quotient.subsingleton_iff.mpr htop
  exact ⟨Finite.of_subsingleton, Nat.card_unique⟩

/-- General binomial linear expansion `(a + d * b) ^ m = a ^ m + m * a ^ (m - 1) * d * b + d ^ 2 * q`. -/
private lemma add_mul_pow_expand {A : Type*} [CommRing A] (a d b : A) :
    ∀ m : ℕ, 1 ≤ m →
      ∃ q : A, (a + d * b) ^ m = a ^ m + (m : A) * a ^ (m - 1) * d * b + d ^ 2 * q := by
  intro m hm
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le' hm
  rcases aeval_add_taylor (X ^ (n + 1) : A[X]) a (d * b) with ⟨q, hq⟩
  simp only [Polynomial.eval_pow, Polynomial.eval_X, Polynomial.derivative_X_pow,
    Polynomial.eval_mul, Polynomial.eval_C, Nat.add_sub_cancel] at hq
  refine ⟨b ^ 2 * q, ?_⟩
  rw [hq]
  push_cast
  ring

/-- Helper: in `AdjoinRoot D.h` with `M ≥ 3`, `p ^ (a + 1) ∣ p ^ a * c` (for `a + 1 < M`) implies `p ∣ c`. -/
private lemma dvd_of_pow_mul_dvd {p M m : ℕ} {F : Type} [Field F] [Finite F] [CharP F p]
    (hp : p.Prime) (D : UnramifiedData p M m F)
    {a : ℕ} (ha : a + 1 < M) {c : AdjoinRoot D.h}
    (h : (p : AdjoinRoot D.h) ^ (a + 1) ∣ (p : AdjoinRoot D.h) ^ a * c) :
    (p : AdjoinRoot D.h) ∣ c := by
  let S := AdjoinRoot D.h
  have : NeZero (p ^ M) := ⟨pow_ne_zero M hp.ne_zero⟩
  rcases h with ⟨d, hd⟩
  have hzero : (p : S) ^ a * (c - (p : S) * d) = 0 := by
    linear_combination hd
  -- Use pbS basis of S over ZMod (p ^ M)
  let pb := AdjoinRoot.powerBasis' D.hh_monic
  have hcoord : ∀ i : Fin pb.dim, (p : ZMod (p ^ M)) ^ a * pb.basis.equivFun (c - (p : S) * d) i = 0 := by
    intro i
    have hsmul : ((p : ZMod (p ^ M)) ^ a) • (c - (p : S) * d) = 0 := by
      rw [Algebra.smul_def, map_pow, map_natCast]
      exact hzero
    have hmap := congrArg (fun x => pb.basis.equivFun x i) hsmul
    rw [map_smul, map_zero, Pi.smul_apply, Pi.zero_apply, smul_eq_mul] at hmap
    exact hmap
  -- In ZMod (p ^ M), p ^ a * z = 0 implies p ^ (M - a) ∣ z.val, hence p ∣ z.val since M - a ≥ 2!
  have hp_dvd_diff : (p : S) ∣ c - (p : S) * d := by
    rw [← pb.basis.sum_equivFun (c - (p : S) * d)]
    refine Finset.dvd_sum fun i _ => ?_
    let z : ZMod (p ^ M) := pb.basis.equivFun (c - (p : S) * d) i
    have hz : (p : ZMod (p ^ M)) ^ a * z = 0 := hcoord i
    have hz_val : p ^ M ∣ p ^ a * z.val := by
      have h1 : ((p ^ a * z.val : ℕ) : ZMod (p ^ M)) = 0 := by
        rw [Nat.cast_mul, Nat.cast_pow, ZMod.natCast_zmod_val]
        exact hz
      exact (ZMod.natCast_eq_zero_iff _ _).mp h1
    have hpowM : p ^ M = p ^ a * p ^ (M - a) := by
      rw [← pow_add, Nat.add_sub_of_le (by omega)]
    have hppos : 0 < p ^ a := pow_pos hp.pos a
    have hz_val' : p ^ a * p ^ (M - a) ∣ p ^ a * z.val :=
      (dvd_of_eq hpowM.symm).trans hz_val
    have hdiv : p ^ (M - a) ∣ z.val := (Nat.mul_dvd_mul_iff_left hppos).mp hz_val'
    have hp_dvd_z : p ∣ z.val := (dvd_pow_self p (by omega : M - a ≠ 0)).trans hdiv
    rcases hp_dvd_z with ⟨t, ht⟩
    have hz_eq : z = (p : ZMod (p ^ M)) * (t : ZMod (p ^ M)) := by
      have h1 : (z.val : ZMod (p ^ M)) = z := ZMod.natCast_zmod_val z
      rw [← h1, ht, Nat.cast_mul]
    rw [show z • pb.basis i = (p : S) * ((t : ZMod (p ^ M)) • pb.basis i) by
      rw [hz_eq, mul_smul, Algebra.smul_def, map_natCast]]
    exact dvd_mul_right _ _
  rcases hp_dvd_diff with ⟨e, he⟩
  refine ⟨d + e, ?_⟩
  linear_combination he

/-- Variable change `X ↦ C ω * X` turns `X ^ (p ^ k) - C (ω ^ (p ^ k))` into `X ^ (p ^ k) - 1`. -/
private lemma card_change_var_omega {S : Type*} [CommRing S] {ω : S} (hω : IsUnit ω)
    (pk N : ℕ) :
    let I₁ : Ideal S[X] :=
      Ideal.span {X ^ pk - C (ω ^ pk), (X + 1) ^ N - 1, (X - 1) ^ N - 1}
    let I₂ : Ideal S[X] :=
      Ideal.span {X ^ pk - 1, (C ω * X + 1) ^ N - 1, (C ω * X - 1) ^ N - 1}
    (Finite (S[X] ⧸ I₂) → Finite (S[X] ⧸ I₁)) ∧
      Nat.card (S[X] ⧸ I₁) = Nat.card (S[X] ⧸ I₂) := by
  intro I₁ I₂
  rcases hω.exists_right_inv with ⟨ω', hω'⟩
  have hω'_left : ω' * ω = 1 := by rw [mul_comm]; exact hω'
  let fwd : S[X] →+* S[X] := Polynomial.eval₂RingHom C (C ω * X)
  let bwd : S[X] →+* S[X] := Polynomial.eval₂RingHom C (C ω' * X)
  have hfb : ∀ g : S[X], fwd (bwd g) = g := by
    intro g
    induction g using Polynomial.induction_on' with
    | add a b iha ihb => rw [map_add, map_add, iha, ihb]
    | monomial n a =>
      dsimp [fwd, bwd]
      rw [Polynomial.eval₂_monomial, Polynomial.eval₂_mul, Polynomial.eval₂_pow,
        Polynomial.eval₂_C, Polynomial.eval₂_mul, Polynomial.eval₂_C, Polynomial.eval₂_X]
      rw [← mul_assoc, ← map_mul, hω'_left, map_one, one_mul, Polynomial.C_mul_X_pow_eq_monomial]
  have hbf : ∀ g : S[X], bwd (fwd g) = g := by
    intro g
    induction g using Polynomial.induction_on' with
    | add a b iha ihb => rw [map_add, map_add, iha, ihb]
    | monomial n a =>
      dsimp [fwd, bwd]
      rw [Polynomial.eval₂_monomial, Polynomial.eval₂_mul, Polynomial.eval₂_pow,
        Polynomial.eval₂_C, Polynomial.eval₂_mul, Polynomial.eval₂_C, Polynomial.eval₂_X]
      rw [← mul_assoc, ← map_mul, hω', map_one, one_mul, Polynomial.C_mul_X_pow_eq_monomial]
  have hfwd_mem : ∀ g ∈ I₁, fwd g ∈ I₂ := by
    have hle : I₁.map fwd ≤ I₂ := by
      dsimp [I₁]
      rw [Ideal.map_span]
      refine Ideal.span_le.mpr ?_
      rintro _ ⟨q, hq, rfl⟩
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hq
      rcases hq with rfl | rfl | rfl
      · have h1 : fwd (X ^ pk - C (ω ^ pk)) = C (ω ^ pk) * (X ^ pk - 1) := by
          dsimp [fwd]
          rw [Polynomial.eval₂_sub, Polynomial.eval₂_pow, Polynomial.eval₂_X, Polynomial.eval₂_C,
            mul_pow, ← map_pow]
          ring
        rw [h1]
        exact Ideal.mul_mem_left I₂ _ (Ideal.subset_span (Set.mem_insert _ _))
      · have h1 : fwd ((X + 1) ^ N - 1) = (C ω * X + 1) ^ N - 1 := by
          dsimp [fwd]
          simp only [Polynomial.eval₂_sub, Polynomial.eval₂_pow, Polynomial.eval₂_add,
            Polynomial.eval₂_one, Polynomial.eval₂_X]
        rw [h1]
        exact Ideal.subset_span (Set.mem_insert_of_mem _ (Set.mem_insert _ _))
      · have h1 : fwd ((X - 1) ^ N - 1) = (C ω * X - 1) ^ N - 1 := by
          dsimp [fwd]
          simp only [Polynomial.eval₂_sub, Polynomial.eval₂_pow, Polynomial.eval₂_one,
            Polynomial.eval₂_X]
        rw [h1]
        exact Ideal.subset_span (Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ (Set.mem_singleton _)))
    exact fun g hg => hle (Ideal.mem_map_of_mem fwd hg)
  have hbwd_mem : ∀ g ∈ I₂, bwd g ∈ I₁ := by
    have hle : I₂.map bwd ≤ I₁ := by
      dsimp [I₂]
      rw [Ideal.map_span]
      refine Ideal.span_le.mpr ?_
      rintro _ ⟨q, hq, rfl⟩
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hq
      rcases hq with rfl | rfl | rfl
      · have h1 : bwd (X ^ pk - 1) = C (ω' ^ pk) * (X ^ pk - C (ω ^ pk)) := by
          dsimp [bwd]
          rw [Polynomial.eval₂_sub, Polynomial.eval₂_pow, Polynomial.eval₂_X, Polynomial.eval₂_one,
            mul_pow, ← map_pow]
          have hinv : C (ω' ^ pk) * C (ω ^ pk) = (1 : S[X]) := by
            rw [← map_mul, ← mul_pow, hω'_left, one_pow, map_one]
          linear_combination hinv
        rw [h1]
        exact Ideal.mul_mem_left I₁ _ (Ideal.subset_span (Set.mem_insert _ _))
      · have h1 : bwd ((C ω * X + 1) ^ N - 1) = (X + 1) ^ N - 1 := by
          dsimp [bwd]
          simp only [Polynomial.eval₂_sub, Polynomial.eval₂_pow, Polynomial.eval₂_add,
            Polynomial.eval₂_mul, Polynomial.eval₂_one, Polynomial.eval₂_C, Polynomial.eval₂_X]
          rw [← mul_assoc, ← map_mul, hω', map_one, one_mul]
        rw [h1]
        exact Ideal.subset_span (Set.mem_insert_of_mem _ (Set.mem_insert _ _))
      · have h1 : bwd ((C ω * X - 1) ^ N - 1) = (X - 1) ^ N - 1 := by
          dsimp [bwd]
          simp only [Polynomial.eval₂_sub, Polynomial.eval₂_pow, Polynomial.eval₂_mul,
            Polynomial.eval₂_one, Polynomial.eval₂_C, Polynomial.eval₂_X]
          rw [← mul_assoc, ← map_mul, hω', map_one, one_mul]
        rw [h1]
        exact Ideal.subset_span (Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ (Set.mem_singleton _)))
    exact fun g hg => hle (Ideal.mem_map_of_mem bwd hg)
  let qFwd : S[X] ⧸ I₁ →+* S[X] ⧸ I₂ :=
    Ideal.Quotient.lift I₁ ((Ideal.Quotient.mk I₂).comp fwd) (fun g hg =>
      Ideal.Quotient.eq_zero_iff_mem.mpr (hfwd_mem g hg))
  let qBwd : S[X] ⧸ I₂ →+* S[X] ⧸ I₁ :=
    Ideal.Quotient.lift I₂ ((Ideal.Quotient.mk I₁).comp bwd) (fun g hg =>
      Ideal.Quotient.eq_zero_iff_mem.mpr (hbwd_mem g hg))
  let eqv : (S[X] ⧸ I₁) ≃ (S[X] ⧸ I₂) :=
    { toFun := qFwd
      invFun := qBwd
      left_inv := fun z => by
        obtain ⟨g, rfl⟩ := Ideal.Quotient.mk_surjective z
        change Ideal.Quotient.mk I₁ (bwd (fwd g)) = Ideal.Quotient.mk I₁ g
        rw [hbf g]
      right_inv := fun z => by
        obtain ⟨g, rfl⟩ := Ideal.Quotient.mk_surjective z
        change Ideal.Quotient.mk I₂ (fwd (bwd g)) = Ideal.Quotient.mk I₂ g
        rw [hfb g] }
  exact ⟨fun _ => Finite.of_equiv _ eqv.symm, Nat.card_congr eqv⟩

/- ### Part 4: Odd-prime lifting, cyclotomic Vandermonde norm bound, and `r = 0` layer -/

/-- In a ring where `p ^ M = 0` for an odd prime `p ≥ 3`, if `p ∣ z`, then
`(1 + z) ^ (p ^ j) - 1 = p ^ j * u * z` for a unit `u`. -/
private lemma lift_odd_prime_pow {A : Type*} [CommRing A] {p M : ℕ}
    (hp : p.Prime) (hp3 : 3 ≤ p) (hpM : (p : A) ^ M = 0) :
    ∀ (j : ℕ) {z : A}, (p : A) ∣ z → ∃ u : A, IsUnit u ∧ (1 + z) ^ (p ^ j) - 1 = p ^ j * u * z
  | 0, z, _ => ⟨1, isUnit_one, by ring⟩
  | j + 1, z, hz => by
    obtain ⟨u, hu, heq⟩ := lift_odd_prime_pow hp hp3 hpM j hz
    let w : A := (1 + z) ^ (p ^ j) - 1
    have hw : (1 + z) ^ (p ^ j) = 1 + w := by dsimp [w]; ring
    have hwp : (p : A) ∣ w := by
      rw [show w = p ^ j * u * z from heq]
      exact dvd_mul_of_dvd_right hz _
    rcases hwp with ⟨c, hc⟩
    -- Expand (1 + w)^p - 1 = w * (p + p^2 * rest)
    have hstep : ∃ r : A, (1 + w) ^ p - 1 = (p : A) * (1 + (p : A) * r) * w := by
      have hbin : (1 + w) ^ p - 1 = ∑ i ∈ Finset.Ico 1 (p + 1), (Nat.choose p i : A) * w ^ i := by
        rw [add_comm 1 w, add_pow, Finset.sum_range_succ']
        simp only [one_pow, mul_one, pow_zero, Nat.choose_zero_right, Nat.cast_one, add_sub_cancel_right]
        rw [Finset.sum_Ico_eq_sum_range]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [add_comm 1 i, mul_comm]
      have hsplit : ∑ i ∈ Finset.Ico 1 (p + 1), (Nat.choose p i : A) * w ^ i =
          (p : A) * w + (∑ i ∈ Finset.Ico 2 p, (Nat.choose p i : A) * w ^ i) + w ^ p := by
        have h1 : Finset.Ico 1 (p + 1) = insert p (Finset.Ico 1 p) := by
          ext x; simp only [Finset.mem_Ico, Finset.mem_insert]; omega
        have h2 : Finset.Ico 1 p = insert 1 (Finset.Ico 2 p) := by
          ext x; simp only [Finset.mem_Ico, Finset.mem_insert]; omega
        rw [h1, Finset.sum_insert (by simp), h2, Finset.sum_insert (by simp)]
        simp only [Nat.choose_self, Nat.cast_one, one_mul, Nat.choose_one_right, pow_one]
        ring
      have hmid_dvd : (p : A) ^ 2 * w ∣ ∑ i ∈ Finset.Ico 2 p, (Nat.choose p i : A) * w ^ i := by
        refine Finset.dvd_sum fun i hi => ?_
        rw [Finset.mem_Ico] at hi
        have hch : p ∣ Nat.choose p i := hp.dvd_choose_self (by omega) hi.2
        rcases hch with ⟨q, hq⟩
        have hwi : w ^ i = w * w ^ (i - 1) := by
          rw [← pow_succ', Nat.sub_add_cancel (by omega : 1 ≤ i)]
        have hwi1 : w ^ (i - 1) = (p : A) * (c * w ^ (i - 2)) := by
          rw [show i - 1 = (i - 2) + 1 by omega, pow_succ', hc]
          ring
        refine ⟨(q : A) * (c * w ^ (i - 2)), ?_⟩
        rw [hq, Nat.cast_mul, hwi, hwi1]
        ring
      have htop_dvd : (p : A) ^ 2 * w ∣ w ^ p := by
        have hwp1 : w ^ p = w * w ^ (p - 1) := by
          rw [← pow_succ', Nat.sub_add_cancel (by omega : 1 ≤ p)]
        have hwp2 : w ^ (p - 1) = (p : A) ^ 2 * (c ^ 2 * w ^ (p - 3)) := by
          have hexp : p - 1 = 2 + (p - 3) := by omega
          rw [hexp, pow_add, hc, mul_pow]
          ring
        refine ⟨c ^ 2 * w ^ (p - 3), ?_⟩
        rw [hwp1, hwp2]
        ring
      rcases dvd_add hmid_dvd htop_dvd with ⟨r, hr⟩
      refine ⟨r, ?_⟩
      rw [hbin, hsplit]
      linear_combination hr
    rcases hstep with ⟨r, hr⟩
    have hunit : IsUnit (1 + (p : A) * r) :=
      isUnit_of_one_sub_dvd hpM ⟨-r, by ring⟩
    refine ⟨(1 + (p : A) * r) * u, hunit.mul hu, ?_⟩
    rw [pow_succ p j, pow_mul, hw, hr, show w = p ^ j * u * z from heq]
    ring

/-- Every `m`-th root of unity in `S` belongs to `D.roots`. -/
private lemma mem_roots_of_pow_eq_one {p M m : ℕ} {F : Type} [Field F] [Finite F] [CharP F p]
    (hm : 0 < m) (hpm : ¬ p ∣ m) (D : UnramifiedData p M m F) {x : AdjoinRoot D.h}
    (hx : x ^ m = 1) : x ∈ D.roots := by
  let S := AdjoinRoot D.h
  have hev : (D.roots.map (fun ω => x - ω)).prod = 0 := by
    have h1 := congrArg (Polynomial.eval x) D.hroots_prod
    rw [Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_one, hx,
      sub_self, Polynomial.eval_list_prod, List.map_map] at h1
    have hmap : D.roots.map (Polynomial.eval x ∘ fun ω => X - C ω) =
        D.roots.map (fun ω => x - ω) := by
      refine List.map_congr_left fun ω _ => ?_
      simp
    rwa [hmap] at h1
  have hπ_prod : (D.roots.map (fun ω => D.π x - D.π ω)).prod = 0 := by
    have h1 := congrArg D.π hev
    rw [map_list_prod, List.map_map, map_zero] at h1
    have hmap : D.roots.map (D.π ∘ fun ω => x - ω) =
        D.roots.map (fun ω => D.π x - D.π ω) := by
      refine List.map_congr_left fun ω _ => ?_
      simp
    rwa [hmap] at h1
  rw [List.prod_eq_zero_iff, List.mem_map] at hπ_prod
  rcases hπ_prod with ⟨ω, hω, hπeq⟩
  have hπx : D.π x = D.π ω := sub_eq_zero.mp hπeq
  have hωm : ω ^ m = 1 := (D.hroots_mem ω hω).1
  have hdiff_mul : (x - ω) * (∑ j ∈ Finset.range m, x ^ j * ω ^ (m - 1 - j)) = 0 := by
    have hgeom : (x - ω) * (∑ j ∈ Finset.range m, x ^ j * ω ^ (m - 1 - j)) = x ^ m - ω ^ m := by
      simpa [mul_comm] using geom_sum₂_mul x ω m
    rw [hgeom, hx, hωm, sub_self]
  have hsum_unit : IsUnit (∑ j ∈ Finset.range m, x ^ j * ω ^ (m - 1 - j)) := by
    apply isUnit_of_map_ne_zero D.hpM_zero D.hπ_ker D.hπ_surj
    rw [map_sum]
    have hterm : ∀ j ∈ Finset.range m,
        D.π (x ^ j * ω ^ (m - 1 - j)) = (D.π ω) ^ (m - 1) := by
      intro j hj
      rw [Finset.mem_range] at hj
      rw [map_mul, map_pow, map_pow, hπx, ← pow_add, show j + (m - 1 - j) = m - 1 by omega]
    rw [Finset.sum_congr rfl hterm, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    have hmF : (m : F) ≠ 0 := fun h0 => hpm ((CharP.cast_eq_zero_iff F p m).mp h0)
    have hω0 : D.π ω ≠ 0 := by
      intro hz
      have := congrArg D.π hωm
      rw [map_pow, hz, zero_pow hm.ne', map_one] at this
      exact zero_ne_one this
    exact mul_ne_zero hmF (pow_ne_zero _ hω0)
  rcases hsum_unit.exists_right_inv with ⟨u, hu⟩
  have hzero : x - ω = 0 := by
    have h1 := congrArg (· * u) hdiff_mul
    rw [mul_assoc, hu, mul_one, zero_mul] at h1
    exact h1
  rwa [sub_eq_zero.mp hzero]

/-- Vandermonde determinant norm bound on `ℤ[X] / (Φ_m)`:
for `s ∈ {1, -1}` and `a, b : ℕ` such that `z^a + s - z^b ≠ 0` for every primitive `m`-th root
`z ∈ ℂ`, there exist a nonzero integer `R₀` with `R₀.natAbs ≤ 3 ^ m` and `H ∈ AdjoinRoot (Φ_m)`
satisfying `(X^a + C s - X^b) * H = R₀` in `AdjoinRoot (Φ_m)`. -/
private lemma cyclotomic_norm_bound {m : ℕ} (hm : 0 < m) (a b : ℕ) (s : ℤ)
    (hs : s = 1 ∨ s = -1)
    (hne : ∀ z : ℂ, IsPrimitiveRoot z m → z ^ a + (s : ℂ) - z ^ b ≠ 0) :
    ∃ (R₀ : ℤ) (H : ℤ[X]), R₀ ≠ 0 ∧ R₀.natAbs ≤ 3 ^ m ∧
      AdjoinRoot.mk (Polynomial.cyclotomic m ℤ) ((X ^ a + C s - X ^ b) * H) =
        AdjoinRoot.of (Polynomial.cyclotomic m ℤ) R₀ := by
  let Φ : ℤ[X] := Polynomial.cyclotomic m ℤ
  have hΦ_monic : Φ.Monic := Polynomial.cyclotomic.monic m ℤ
  let A := AdjoinRoot Φ
  let pb := AdjoinRoot.powerBasis' hΦ_monic
  let n : ℕ := pb.dim
  have hn_eq : n = Nat.totient m := by
    dsimp [n, pb]
    rw [AdjoinRoot.powerBasis'_dim hΦ_monic]
    exact Polynomial.natDegree_cyclotomic m ℤ
  have hn_le : n ≤ m := hn_eq.le.trans (Nat.totient_le m)
  let G : ℤ[X] := X ^ a + C s - X ^ b
  let g : A := AdjoinRoot.mk Φ G
  let L : A →ₗ[ℤ] A := LinearMap.mulLeft ℤ g
  let M_L : Matrix (Fin n) (Fin n) ℤ := LinearMap.toMatrix pb.basis pb.basis L
  let R₀ : ℤ := M_L.det
  -- Step 1: Adjugate gives h : A with g * h = (R₀ : A)
  let hA : A := pb.basis.equivFun.symm (M_L.adjugate.mulVec (pb.basis.equivFun 1))
  have hgh : g * hA = AdjoinRoot.of Φ R₀ := by
    have hLh : L hA = R₀ • (1 : A) := by
      apply pb.basis.equivFun.injective
      have h1 : pb.basis.equivFun (L hA) = M_L.mulVec (pb.basis.equivFun hA) := by
        simpa [M_L] using (LinearMap.toMatrix_mulVec_repr pb.basis pb.basis L hA).symm
      rw [h1]
      have h2 : pb.basis.equivFun hA = M_L.adjugate.mulVec (pb.basis.equivFun 1) := by
        dsimp [hA]; exact LinearEquiv.apply_symm_apply _ _
      rw [h2, Matrix.mulVec_mulVec, Matrix.mul_adjugate, Matrix.smul_mulVec, Matrix.one_mulVec,
        map_smul]
    change L hA = AdjoinRoot.of Φ R₀
    rw [hLh, Algebra.smul_def, mul_one]
    rfl
  obtain ⟨H, hH⟩ := AdjoinRoot.mk_surjective hA
  -- Step 2: Complex Vandermonde diagonalization shows (R₀ : ℂ) = ∏ i, (z_i^a + s - z_i^b)
  let Φ_C : ℂ[X] := Φ.map (Int.castRingHom ℂ)
  have hΦC_eq : Φ_C = Polynomial.cyclotomic m ℂ := Polynomial.map_cyclotomic m (Int.castRingHom ℂ)
  have hΦC_splits : Φ_C.Splits := IsAlgClosed.splits Φ_C
  have hΦC_sep : Φ_C.Separable := by
    have hdvd : Φ_C ∣ (X ^ m - 1 : ℂ[X]) := by
      rw [hΦC_eq]; exact Polynomial.cyclotomic.dvd_X_pow_sub_one m ℂ
    have hXm_sep : (X ^ m - 1 : ℂ[X]).Separable := by
      rw [Polynomial.Separable]
      have hmC : (m : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hm.ne'
      refine ⟨-1, C (m : ℂ)⁻¹ * X, ?_⟩
      rw [Polynomial.derivative_sub, Polynomial.derivative_X_pow, Polynomial.derivative_one, sub_zero]
      have hXm : X * X ^ (m - 1) = (X ^ m : ℂ[X]) := by
        rw [← pow_succ', Nat.sub_add_cancel hm]
      calc -1 * (X ^ m - 1) + C (m : ℂ)⁻¹ * X * (C (m : ℂ) * X ^ (m - 1))
          = -X ^ m + 1 + C ((m : ℂ)⁻¹ * (m : ℂ)) * (X * X ^ (m - 1)) := by rw [map_mul]; ring
        _ = 1 := by rw [inv_mul_cancel₀ hmC, map_one, hXm]; ring
    exact hXm_sep.of_dvd hdvd
  have hΦC_nodup : Φ_C.roots.Nodup := Polynomial.nodup_roots hΦC_sep
  have hΦC_card : Φ_C.roots.card = n := by
    rw [← Polynomial.Splits.natDegree_eq_card_roots hΦC_splits, hΦC_eq,
      Polynomial.natDegree_cyclotomic, hn_eq]
  obtain ⟨L_C, hL_C⟩ := Quotient.exists_rep Φ_C.roots
  have hLC_coe : (L_C : Multiset ℂ) = Φ_C.roots := hL_C
  have hLC_nodup : L_C.Nodup := by rw [← Multiset.coe_nodup, hLC_coe]; exact hΦC_nodup
  have hLC_len : L_C.length = n := by rw [← Multiset.coe_card, hLC_coe]; exact hΦC_card
  let z : Fin n → ℂ := fun i => L_C.get (i.cast hLC_len.symm)
  have hz_inj : Function.Injective z := by
    intro i j hij
    have h1 := (List.nodup_iff_injective_get.mp hLC_nodup) hij
    exact Fin.ext (by simpa using congrArg Fin.val h1)
  have hz_prim : ∀ i : Fin n, IsPrimitiveRoot (z i) m := by
    intro i
    have : NeZero (m : ℂ) := ⟨Nat.cast_ne_zero.mpr hm.ne'⟩
    have hmem : z i ∈ Φ_C.roots := by
      rw [← hLC_coe]; exact List.get_mem L_C _
    have hroot : Φ_C.IsRoot (z i) := Polynomial.isRoot_of_mem_roots hmem
    rw [hΦC_eq] at hroot
    exact (Polynomial.isRoot_cyclotomic_iff (n := m) (μ := z i)).mp hroot
  have hz_eval : ∀ i : Fin n, Polynomial.eval₂ (Int.castRingHom ℂ) (z i) Φ = 0 := by
    intro i
    have hmem : z i ∈ Φ_C.roots := by rw [← hLC_coe]; exact List.get_mem L_C _
    have hroot : Φ_C.IsRoot (z i) := Polynomial.isRoot_of_mem_roots hmem
    rwa [Polynomial.IsRoot.def, Polynomial.eval_map] at hroot
  let ev : Fin n → (A →+* ℂ) := fun i => AdjoinRoot.lift (Int.castRingHom ℂ) (z i) (hz_eval i)
  have hev_root : ∀ i : Fin n, ev i (AdjoinRoot.root Φ) = z i := fun i =>
    AdjoinRoot.lift_root (hz_eval i)
  have hev_g : ∀ i : Fin n, ev i g = (z i) ^ a + (s : ℂ) - (z i) ^ b := by
    intro i
    dsimp [ev, g, G]
    rw [AdjoinRoot.lift_mk, Polynomial.eval₂_sub, Polynomial.eval₂_add, Polynomial.eval₂_pow,
      Polynomial.eval₂_pow, Polynomial.eval₂_X, Polynomial.eval₂_C]
    rfl
  let V : Matrix (Fin n) (Fin n) ℂ := Matrix.vandermonde z
  let M_C : Matrix (Fin n) (Fin n) ℂ := M_L.map (Int.castRingHom ℂ)
  have hVM : V * M_C = Matrix.diagonal (fun i => ev i g) * V := by
    ext i j
    rw [Matrix.diagonal_mul, Matrix.mul_apply]
    have hV : ∀ a b : Fin n, V a b = (z a) ^ (b : ℕ) := fun a b => Matrix.vandermonde_apply z a b
    have hMC : ∀ a b : Fin n, M_C a b = (M_L a b : ℂ) := fun _ _ => Matrix.map_apply
    simp only [hV, hMC]
    have hcol : g * pb.basis j = ∑ k : Fin n, (M_L k j) • pb.basis k := by
      have h1 := pb.basis.sum_equivFun (L (pb.basis j))
      change L (pb.basis j) = _
      rw [← h1]
      refine Finset.sum_congr rfl fun k _ => ?_
      have hmk : M_L k j = pb.basis.equivFun (L (pb.basis j)) k :=
        LinearMap.toMatrix_apply pb.basis pb.basis L k j
      rw [hmk]
    have hmap := congrArg (ev i) hcol
    rw [map_mul, map_sum] at hmap
    have hbas : ∀ k : Fin n, ev i (pb.basis k) = (z i) ^ (k : ℕ) := by
      intro k
      rw [pb.basis_eq_pow, map_pow]
      change (ev i (AdjoinRoot.root Φ)) ^ (k : ℕ) = _
      rw [hev_root]
    rw [hbas j] at hmap
    rw [hmap]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [zsmul_eq_mul, map_mul, map_intCast, hbas k, mul_comm]
  have hVdet_ne : V.det ≠ 0 := by
    rw [Matrix.det_vandermonde]
    refine Finset.prod_ne_zero_iff.mpr fun i _ => Finset.prod_ne_zero_iff.mpr fun j hj => ?_
    rw [Finset.mem_Ioi] at hj
    exact sub_ne_zero.mpr (fun h => ne_of_gt hj (hz_inj h))
  have hdet_eq : (R₀ : ℂ) = ∏ i : Fin n, ((z i) ^ a + (s : ℂ) - (z i) ^ b) := by
    have h1 := congrArg Matrix.det hVM
    rw [Matrix.det_mul, Matrix.det_mul, Matrix.det_diagonal] at h1
    have hMC_det : M_C.det = (R₀ : ℂ) := by
      change ((Int.castRingHom ℂ).mapMatrix M_L).det = (Int.castRingHom ℂ) M_L.det
      exact (RingHom.map_det (Int.castRingHom ℂ) M_L).symm
    rw [hMC_det] at h1
    have h2 : (R₀ : ℂ) = ∏ i : Fin n, ev i g := by
      apply mul_right_cancel₀ hVdet_ne
      rw [mul_comm, h1]
    rw [h2]
    exact Finset.prod_congr rfl fun i _ => hev_g i
  have hR₀_ne : R₀ ≠ 0 := by
    intro h0
    rw [h0, Int.cast_zero] at hdet_eq
    have hne_prod : (∏ i : Fin n, ((z i) ^ a + (s : ℂ) - (z i) ^ b)) ≠ 0 :=
      Finset.prod_ne_zero_iff.mpr fun i _ => hne (z i) (hz_prim i)
    exact hne_prod hdet_eq.symm
  have hR₀_le : R₀.natAbs ≤ 3 ^ m := by
    have hnorm : ‖(R₀ : ℂ)‖ ≤ (3 : ℝ) ^ m := by
      rw [hdet_eq, norm_prod]
      have hterm : ∀ i : Fin n, ‖(z i) ^ a + (s : ℂ) - (z i) ^ b‖ ≤ 3 := by
        intro i
        have hzi1 : ‖z i‖ = 1 :=
          Complex.norm_eq_one_of_pow_eq_one (hz_prim i).pow_eq_one hm.ne'
        have hs1 : ‖(s : ℂ)‖ = 1 := by
          rcases hs with rfl | rfl <;> simp
        calc ‖(z i) ^ a + (s : ℂ) - (z i) ^ b‖
            ≤ ‖(z i) ^ a + (s : ℂ)‖ + ‖(z i) ^ b‖ := norm_sub_le _ _
          _ ≤ (‖(z i) ^ a‖ + ‖(s : ℂ)‖) + ‖(z i) ^ b‖ := by gcongr; exact norm_add_le _ _
          _ = 3 := by rw [norm_pow, norm_pow, hzi1, hs1]; norm_num
      calc ∏ i : Fin n, ‖(z i) ^ a + (s : ℂ) - (z i) ^ b‖
          ≤ ∏ _i : Fin n, (3 : ℝ) := Finset.prod_le_prod (fun _ _ => norm_nonneg _) (fun i _ => hterm i)
        _ = (3 : ℝ) ^ n := by simp
        _ ≤ (3 : ℝ) ^ m := pow_le_pow_right₀ (by norm_num) hn_le
    have hnat : (R₀.natAbs : ℝ) ≤ ((3 ^ m : ℕ) : ℝ) := by
      simpa [Complex.norm_intCast, Int.cast_abs] using hnorm
    exact_mod_cast hnat
  refine ⟨R₀, H, hR₀_ne, hR₀_le, ?_⟩
  rw [map_mul, hH]
  exact hgh

/-- Complex root dichotomy for `z^a ± 1 - z^b ≠ 0` on primitive `m`-th roots of unity. -/
private lemma primitive_root_dichotomy {m : ℕ} (hm : 0 < m) (a : ℕ) :
    (∀ (b : ℕ) (z : ℂ), IsPrimitiveRoot z m → z ^ a + 1 - z ^ b ≠ 0) ∨
    (∀ (b : ℕ) (z : ℂ), IsPrimitiveRoot z m → z ^ a - 1 - z ^ b ≠ 0) := by
  by_cases h3 : m ∣ 3 * a ∧ ¬ m ∣ a
  · right
    intro b z hz h0
    have hw3 : (z ^ a) ^ 3 = 1 := by
      rw [← pow_mul, mul_comm]; exact (hz.pow_eq_one_iff_dvd (3 * a)).mpr h3.1
    have hw1 : z ^ a ≠ 1 := fun h1 => h3.2 ((hz.pow_eq_one_iff_dvd a).mp h1)
    have hquad : (z ^ a) ^ 2 + z ^ a + 1 = 0 := by
      have hfac : (z ^ a - 1) * ((z ^ a) ^ 2 + z ^ a + 1) = 0 := by
        linear_combination hw3
      exact (mul_eq_zero.mp hfac).resolve_left (sub_ne_zero.mpr hw1)
    have hnorm_a : Complex.normSq (z ^ a) = 1 := by
      have h1 : ‖z ^ a‖ = 1 := by
        rw [norm_pow, Complex.norm_eq_one_of_pow_eq_one hz.pow_eq_one hm.ne', one_pow]
      rw [← Complex.sq_norm, h1]; norm_num
    have hre : (z ^ a).re = -1 / 2 := by
      have him := congrArg Complex.im hquad
      have hre_q := congrArg Complex.re hquad
      simp only [Complex.add_im, Complex.mul_im, sq, Complex.one_im, Complex.zero_im,
        Complex.add_re, Complex.mul_re, Complex.one_re, Complex.zero_re] at him hre_q
      have hns : (z ^ a).re * (z ^ a).re + (z ^ a).im * (z ^ a).im = 1 := by
        simpa [Complex.normSq_apply] using hnorm_a
      by_cases hi0 : (z ^ a).im = 0
      · rw [hi0] at hns hre_q
        nlinarith
      · have hfac : (2 * (z ^ a).re + 1) * (z ^ a).im = 0 := by linarith
        have h2re : 2 * (z ^ a).re + 1 = 0 := (mul_eq_zero.mp hfac).resolve_right hi0
        linarith
    have hnorm_b : Complex.normSq (z ^ b) = 1 := by
      have h1 : ‖z ^ b‖ = 1 := by
        rw [norm_pow, Complex.norm_eq_one_of_pow_eq_one hz.pow_eq_one hm.ne', one_pow]
      rw [← Complex.sq_norm, h1]; norm_num
    have heq : z ^ a - 1 = z ^ b := sub_eq_zero.mp h0
    have hns_sub : Complex.normSq (z ^ a - 1) = 3 := by
      rw [Complex.normSq_apply]
      simp only [Complex.sub_re, Complex.sub_im, Complex.one_re, Complex.one_im]
      have hns : (z ^ a).re * (z ^ a).re + (z ^ a).im * (z ^ a).im = 1 := by
        simpa [Complex.normSq_apply] using hnorm_a
      linarith
    rw [heq, hnorm_b] at hns_sub
    norm_num at hns_sub
  · left
    intro b z hz h0
    have heq : z ^ a + 1 = z ^ b := sub_eq_zero.mp h0
    have hnorm_a : Complex.normSq (z ^ a) = 1 := by
      have h1 : ‖z ^ a‖ = 1 := by
        rw [norm_pow, Complex.norm_eq_one_of_pow_eq_one hz.pow_eq_one hm.ne', one_pow]
      rw [← Complex.sq_norm, h1]; norm_num
    have hnorm_b : Complex.normSq (z ^ b) = 1 := by
      have h1 : ‖z ^ b‖ = 1 := by
        rw [norm_pow, Complex.norm_eq_one_of_pow_eq_one hz.pow_eq_one hm.ne', one_pow]
      rw [← Complex.sq_norm, h1]; norm_num
    have hns_add : Complex.normSq (z ^ a + 1) = 1 := by rw [heq, hnorm_b]
    rw [Complex.normSq_apply] at hns_add hnorm_a
    simp only [Complex.add_re, Complex.add_im, Complex.one_re, Complex.one_im] at hns_add
    have hre : (z ^ a).re = -1 / 2 := by linarith
    have him2 : (z ^ a).im * (z ^ a).im = 3 / 4 := by nlinarith
    have hquad : (z ^ a) ^ 2 + z ^ a + 1 = 0 := by
      apply Complex.ext
      · simp only [Complex.add_re, sq, Complex.mul_re, Complex.one_re, Complex.zero_re]
        linarith
      · simp only [Complex.add_im, sq, Complex.mul_im, Complex.one_im, Complex.zero_im]
        nlinarith
    have hw3 : (z ^ a) ^ 3 = 1 := by linear_combination (z ^ a - 1) * hquad
    have hdvd3 : m ∣ 3 * a := by
      rw [← hz.pow_eq_one_iff_dvd, mul_comm, pow_mul]; exact hw3
    have hndvd : ¬ m ∣ a := by
      intro hd
      have h1 : z ^ a = 1 := (hz.pow_eq_one_iff_dvd a).mpr hd
      rw [h1, Complex.one_re] at hre
      norm_num at hre
    exact h3 ⟨hdvd3, hndvd⟩

/-- The mod-`p` Fermat quotient polynomial `H_p(T) = ∑_{j=1}^{p-1} (C(p, j) / p) * T ^ j` in `F[X]`. -/
private noncomputable def fermatQuotPoly (p : ℕ) (F : Type) [Field F] : F[X] :=
  ∑ j ∈ Finset.Ico 1 p, C ((Nat.choose p j / p : ℕ) : F) * X ^ j

/-- `fermatQuotPoly p F` is nonzero and has degree at most `p - 1`. -/
private lemma fermatQuotPoly_ne_zero_and_deg {p : ℕ} {F : Type} [Field F] [CharP F p]
    (hp : p.Prime) :
    fermatQuotPoly p F ≠ 0 ∧ (fermatQuotPoly p F).natDegree ≤ p - 1 := by
  have hp2 : 2 ≤ p := hp.two_le
  refine ⟨?_, ?_⟩
  · intro h0
    have hc1 := congrArg (fun P : F[X] => P.coeff 1) h0
    dsimp [fermatQuotPoly] at hc1
    rw [Polynomial.finsetSum_coeff] at hc1
    have hsum : ∑ j ∈ Finset.Ico 1 p, (C ((Nat.choose p j / p : ℕ) : F) * X ^ j).coeff 1 = 1 := by
      rw [Finset.sum_eq_single 1]
      · simp [Nat.choose_one_right, Nat.div_self hp.pos]
      · intro j hj hne
        rw [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, if_neg hne.symm, mul_zero]
      · intro hnot
        exact absurd (Finset.mem_Ico.mpr ⟨le_refl 1, by omega⟩) hnot
    rw [hsum] at hc1
    exact one_ne_zero hc1
  · dsimp [fermatQuotPoly]
    refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun j hj => ?_
    rw [Finset.mem_Ico] at hj
    calc (C ((Nat.choose p j / p : ℕ) : F) * X ^ j).natDegree
        ≤ (C ((Nat.choose p j / p : ℕ) : F)).natDegree + (X ^ j).natDegree :=
          Polynomial.natDegree_mul_le
      _ ≤ 0 + j := by rw [Polynomial.natDegree_C, Polynomial.natDegree_X_pow]
      _ ≤ p - 1 := by omega

/-- Regular `r = 0` bound: if `(fermatQuotPoly p F).eval (D.π ω) ≠ 0`, then
`Nat.card (S[X] ⧸ (I_ω ⊔ span {X - 1})) ∣ p ^ (D.f * (k + 1))`. -/
private lemma bound_p_zero_regular {p M m k : ℕ} {F : Type} [Field F] [Finite F] [CharP F p]
    (hp : p.Prime) (hp3 : 3 ≤ p) (hM : 3 ≤ M) (hm : 0 < m) (hpm : ¬ p ∣ m)
    (D : UnramifiedData p M m F) {ω : AdjoinRoot D.h}
    (hωσ : D.σ ω = ω ^ p)
    (hH : (fermatQuotPoly p F).eval (D.π ω) ≠ 0) :
    let S := AdjoinRoot D.h
    let N := p ^ k * m
    let I_ω : Ideal S[X] :=
      Ideal.span {X ^ (p ^ k) - 1, (C ω * X + 1) ^ N - 1, (C ω * X - 1) ^ N - 1}
    Finite (S[X] ⧸ (I_ω ⊔ Ideal.span {X - 1})) ∧
      Nat.card (S[X] ⧸ (I_ω ⊔ Ideal.span {X - 1})) ∣ p ^ (D.f * (k + 1)) := by
  intro S N I_ω
  have : Nontrivial S := ⟨⟨(0 : S), (1 : S), fun h => zero_ne_one (by
    have h' := congrArg D.π h; rwa [map_zero, map_one] at h')⟩⟩
  have hpF : (p : F) = 0 := CharP.cast_eq_zero F p
  have hpowF : ∀ x : F, x ^ (p ^ D.f) = x := by
    intro x
    by_cases hx : x = 0
    · rw [hx, zero_pow (pow_ne_zero D.f hp.ne_zero)]
    · have h1 : x ^ (Nat.card F - 1) = 1 := by
        let _ : Fintype F := Fintype.ofFinite F
        rw [Nat.card_eq_fintype_card]
        exact FiniteField.pow_card_sub_one_eq_one x hx
      have hpos : 1 ≤ p ^ D.f := Nat.one_le_pow D.f p hp.pos
      rw [show x ^ (p ^ D.f) = x ^ (p ^ D.f - 1) * x by rw [← pow_succ, Nat.sub_add_cancel hpos],
        ← D.hcardF, h1, one_mul]
  have hpowF_mul : ∀ (n : ℕ) (x : F), x ^ (p ^ (D.f * n)) = x := by
    intro n x
    induction n with
    | zero => simp
    | succ n ih => rw [Nat.mul_succ, pow_add, pow_mul, ih, hpowF]
  let J := I_ω ⊔ Ideal.span {X - 1}
  have hX1 : (X - 1 : S[X]) ∈ J := Ideal.mem_sup_right (Ideal.subset_span rfl)
  have hmon : (X - 1 : S[X]).Monic := by simpa using Polynomial.monic_X_sub_C (1 : S)
  have hdeg : (X - 1 : S[X]).natDegree = 1 := by simpa using Polynomial.natDegree_X_sub_C (1 : S)
  have hp_mem : C ((ω + 1) ^ N - 1) ∈ J := by
    have hdvd : (X - 1 : S[X]) ∣ ((C ω * X + 1) ^ N - 1) - C ((ω + 1) ^ N - 1) := by
      rw [show (X - 1 : S[X]) = X - C 1 by simp, Polynomial.dvd_iff_isRoot, Polynomial.IsRoot.def]
      simp
    rcases hdvd with ⟨q, hq⟩
    have h1 : C ((ω + 1) ^ N - 1) = ((C ω * X + 1) ^ N - 1) - (X - 1) * q := by
      linear_combination -hq
    rw [h1]
    exact Ideal.sub_mem J
      (Ideal.mem_sup_left (Ideal.subset_span (Set.mem_insert_of_mem _ (Set.mem_insert _ _))))
      (Ideal.mul_mem_right q J hX1)
  by_cases hunit_case : (D.π ω + 1) ^ m ≠ 1
  · have hne : D.π ((ω + 1) ^ N - 1) ≠ 0 := by
      simp only [map_sub, map_pow, map_add, map_one, sub_ne_zero]
      dsimp [N]
      rw [mul_comm, pow_mul]
      intro h1
      have h2 : ((D.π ω + 1) ^ m - 1) ^ (p ^ k) = 0 := by
        have hadd := add_pow_prime_pow_mod_p hp k ((D.π ω + 1) ^ m) (-1)
        rw [hpF, zero_dvd_iff, sub_eq_zero] at hadd
        have hodd : Odd (p ^ k) := (hp.odd_of_ne_two (by omega)).pow
        have hneg : (-1 : F) ^ (p ^ k) = -1 := hodd.neg_one_pow
        rw [show (D.π ω + 1) ^ m - 1 = (D.π ω + 1) ^ m + (-1) by ring, hadd, h1, hneg]
        ring
      exact hunit_case (sub_eq_zero.mp (eq_zero_of_pow_eq_zero h2))
    have hu : IsUnit (C ((ω + 1) ^ N - 1) : S[X]) :=
      (isUnit_of_map_ne_zero D.hpM_zero D.hπ_ker D.hπ_surj hne).map C
    have ⟨hfin, hcard⟩ := card_quot_eq_one_of_isUnit_mem hp_mem hu
    exact ⟨hfin, by rw [hcard]; exact one_dvd _⟩
  · push Not at hunit_case
    have hpdvd : (p : S) ∣ (ω + 1) ^ m - 1 := by
      rw [← D.hπ_ker]
      simp only [map_sub, map_pow, map_add, map_one, hunit_case, sub_self]
    rcases hpdvd with ⟨t, ht⟩
    have ht_ne : D.π t ≠ 0 := by
      intro ht0
      have hpt : (p : S) ∣ t := (D.hπ_ker t).mp ht0
      rcases hpt with ⟨t', ht'⟩
      have hp2_pow : (p : S) ^ 2 ∣ (ω + 1) ^ m - 1 := ⟨t', by rw [ht, ht']; ring⟩
      let η : S := (ω + 1) ^ (p ^ (D.f * M))
      have hη_π : D.π η = D.π ω + 1 := by
        dsimp [η]; rw [map_pow, map_add, map_one, hpowF_mul M]
      have hη_m : η ^ m = 1 := by
        dsimp [η]
        rw [← pow_mul, mul_comm (p ^ (D.f * M)) m, pow_mul]
        have h2 := pow_prime_pow_sub_one_dvd hp (D.f * M) ⟨t, ht⟩
        rw [add_sub_cancel] at h2
        have hle : M ≤ D.f * M + 1 := by
          have : M ≤ D.f * M := Nat.le_mul_of_pos_left M D.hf_pos
          omega
        have hzero : (p : S) ^ (D.f * M + 1) = 0 := by
          rcases pow_dvd_pow (p : S) hle with ⟨w, hw⟩
          rw [hw, D.hpM_zero, zero_mul]
        rw [hzero, zero_dvd_iff, sub_eq_zero] at h2
        exact h2
      have hη_σ : D.σ η = η ^ p := by
        dsimp [η]
        rw [map_pow, ← pow_mul, mul_comm (p ^ (D.f * M)) p]
        have hd : (p : S) ∣ D.σ (ω + 1) - (ω + 1) ^ p := by
          rw [← D.hπ_ker, map_sub, D.hσ_mod, map_pow, sub_self]
        have h2 := pow_prime_pow_sub_pow_dvd hp (D.f * M) hd
        have hle : M ≤ D.f * M + 1 := by
          have : M ≤ D.f * M := Nat.le_mul_of_pos_left M D.hf_pos
          omega
        have hzero : (p : S) ^ (D.f * M + 1) = 0 := by
          rcases pow_dvd_pow (p : S) hle with ⟨w, hw⟩
          rw [hw, D.hpM_zero, zero_mul]
        rw [hzero, zero_dvd_iff, sub_eq_zero, ← pow_mul] at h2
        exact h2
      have hpc : (p : S) ∣ (ω + 1) - η := by
        rw [← D.hπ_ker, map_sub, map_add, map_one, hη_π, sub_self]
      rcases hpc with ⟨c, hc⟩
      rcases add_mul_pow_expand η (p : S) c m hm with ⟨q, hq⟩
      have hp2c : (p : S) ^ 2 ∣ (p : S) ^ 1 * ((m : S) * η ^ (m - 1) * c) := by
        have h1 : (ω + 1) ^ m - 1 = (p : S) * ((m : S) * η ^ (m - 1) * c) + (p : S) ^ 2 * q := by
          rw [show ω + 1 = η + (p : S) * c by linear_combination hc, hq, hη_m]; ring
        rcases hp2_pow with ⟨r2, hr2⟩
        refine ⟨r2 - q, ?_⟩
        linear_combination hr2 - h1
      have hpmc : (p : S) ∣ (m : S) * η ^ (m - 1) * c :=
        dvd_of_pow_mul_dvd hp D (a := 1) (by omega) hp2c
      have hpc' : (p : S) ∣ c := by
        rw [← D.hπ_ker]
        have h0 := (D.hπ_ker _).mpr hpmc
        rw [map_mul, map_mul, map_natCast, map_pow] at h0
        have hmF : (m : F) ≠ 0 := fun hz => hpm ((CharP.cast_eq_zero_iff F p m).mp hz)
        have hη0 : D.π η ≠ 0 := by
          intro hz
          have := congrArg D.π hη_m
          rw [map_pow, hz, zero_pow hm.ne', map_one] at this
          exact zero_ne_one this
        rcases mul_eq_zero.mp h0 with h1 | h2
        · rcases mul_eq_zero.mp h1 with h3 | h4
          · exact absurd h3 hmF
          · exact absurd h4 (pow_ne_zero _ hη0)
        · exact h2
      rcases hpc' with ⟨c', hc'⟩
      have hωp2 : ω + 1 = η + (p : S) ^ 2 * c' := by rw [hc'] at hc; linear_combination hc
      have hσ_eq : ω ^ p + 1 = η ^ p + (p : S) ^ 2 * D.σ c' := by
        have h1 : D.σ (ω + 1) = D.σ (η + (p : S) ^ 2 * c') := congrArg D.σ hωp2
        rw [map_add, map_add, map_one, map_mul, map_pow D.σ (p : S) 2, map_natCast, hωσ, hη_σ] at h1
        exact h1
      have hpow_p : (p : S) ^ 2 ∣ (ω + 1) ^ p - η ^ p := by
        rw [hωp2]
        rcases add_mul_pow_expand η ((p : S) ^ 2) c' p hp.pos with ⟨q', hq'⟩
        rw [hq']
        refine ⟨(p : S) * η ^ (p - 1) * c' + (p : S) ^ 2 * q', ?_⟩
        ring
      have hdiff_p2 : (p : S) ^ 2 ∣ (ω + 1) ^ p - (ω ^ p + 1) := by
        rcases hpow_p with ⟨d1, hd1⟩
        refine ⟨d1 - D.σ c', ?_⟩
        linear_combination hd1 - hσ_eq
      have hexp_H : (ω + 1) ^ p - (ω ^ p + 1) =
          (p : S) ^ 1 * (∑ j ∈ Finset.Ico 1 p, ((Nat.choose p j / p : ℕ) : S) * ω ^ j) := by
        rw [pow_one, Finset.mul_sum, Finset.sum_Ico_eq_sum_range]
        have hbin_gen : ∀ n : ℕ, 1 ≤ n →
            (ω + 1) ^ n - (ω ^ n + 1) =
              ∑ x ∈ Finset.range (n - 1), (Nat.choose n (x + 1) : S) * ω ^ (x + 1) := by
          intro n hn
          obtain ⟨q, rfl⟩ := Nat.exists_eq_add_of_le' hn
          rw [add_pow, Finset.sum_range_succ, Finset.sum_range_succ']
          simp only [one_pow, mul_one, pow_zero, Nat.choose_zero_right, Nat.choose_self,
            Nat.cast_one, Nat.add_sub_cancel]
          have hcomm : (∑ x ∈ Finset.range q, ω ^ (x + 1) * (Nat.choose (q + 1) (x + 1) : S)) =
              ∑ x ∈ Finset.range q, (Nat.choose (q + 1) (x + 1) : S) * ω ^ (x + 1) :=
            Finset.sum_congr rfl fun _ _ => mul_comm _ _
          rw [hcomm]; ring
        rw [hbin_gen p hp.one_le]
        refine Finset.sum_congr rfl fun x hx => ?_
        rw [Finset.mem_range] at hx
        rw [add_comm 1 x]
        have hdvd_ch : p ∣ Nat.choose p (x + 1) :=
          hp.dvd_choose_self (Nat.succ_ne_zero x) (by omega)
        have hmul_ch : ((p * (Nat.choose p (x + 1) / p) : ℕ) : S) = (Nat.choose p (x + 1) : S) := by
          rw [Nat.mul_div_cancel' hdvd_ch]
        rw [← hmul_ch, Nat.cast_mul, mul_assoc]
      rw [hexp_H] at hdiff_p2
      have hp_dvd_H := dvd_of_pow_mul_dvd hp D (a := 1) (by omega) hdiff_p2
      have h0 := (D.hπ_ker _).mpr hp_dvd_H
      rw [map_sum] at h0
      have heval_eq : (fermatQuotPoly p F).eval (D.π ω) =
          ∑ j ∈ Finset.Ico 1 p, D.π (((Nat.choose p j / p : ℕ) : S) * ω ^ j) := by
        dsimp [fermatQuotPoly]
        rw [Polynomial.eval_finsetSum]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X,
          map_mul, map_natCast, map_pow]
      rw [← heval_eq] at h0
      exact hH h0
    have ht_unit : IsUnit t := isUnit_of_map_ne_zero D.hpM_zero D.hπ_ker D.hπ_surj ht_ne
    obtain ⟨u, hu, hlift⟩ := lift_odd_prime_pow hp hp3 D.hpM_zero k ⟨t, ht⟩
    have hN_eq : N = m * p ^ k := mul_comm _ _
    have hωN : (ω + 1) ^ N - 1 = (p : S) ^ (k + 1) * (u * t) := by
      rw [hN_eq, pow_mul, show (ω + 1) ^ m = 1 + ((ω + 1) ^ m - 1) by ring, hlift, ht, pow_succ]
      ring
    have hu_tot : IsUnit (u * t) := hu.mul ht_unit
    rcases hu_tot.exists_right_inv with ⟨v, hv⟩
    have hpk1_mem : C ((p : S) ^ (k + 1)) ∈ J := by
      have hmul : C ((ω + 1) ^ N - 1) * C v = C ((p : S) ^ (k + 1)) := by
        rw [← map_mul, hωN, mul_assoc, hv, mul_one]
      rw [← hmul]
      exact Ideal.mul_mem_right _ J hp_mem
    have ⟨hfin, hdvd⟩ := card_poly_quot_monic_p_pow D hmon hX1 (k + 1) hpk1_mem
    rw [hdeg, mul_one] at hdvd
    exact ⟨hfin, hdvd⟩

/-- Universal `r = 0` bound (including tame exceptions) for `p ≥ 5`:
`Nat.card (S[X] ⧸ (I_ω ⊔ span {X - 1})) ∣ p ^ (D.f * (k + m))`. -/
private lemma bound_p_zero_exceptional {p M m k : ℕ} {F : Type} [Field F] [Finite F] [CharP F p]
    (hp : p.Prime) (hp5 : 5 ≤ p) (hm : 0 < m) (hpm : ¬ p ∣ m)
    (D : UnramifiedData p M m F) {ω : AdjoinRoot D.h} (hω_mem : ω ∈ D.roots) :
    let S := AdjoinRoot D.h
    let N := p ^ k * m
    let I_ω : Ideal S[X] :=
      Ideal.span {X ^ (p ^ k) - 1, (C ω * X + 1) ^ N - 1, (C ω * X - 1) ^ N - 1}
    Finite (S[X] ⧸ (I_ω ⊔ Ideal.span {X - 1})) ∧
      Nat.card (S[X] ⧸ (I_ω ⊔ Ideal.span {X - 1})) ∣ p ^ (D.f * (k + m)) := by
  intro S N I_ω
  have : Nontrivial S := ⟨⟨(0 : S), (1 : S), fun h => zero_ne_one (by
    have h' := congrArg D.π h; rwa [map_zero, map_one] at h')⟩⟩
  have hpF : (p : F) = 0 := CharP.cast_eq_zero F p
  have hpowF : ∀ x : F, x ^ (p ^ D.f) = x := by
    intro x
    by_cases hx : x = 0
    · rw [hx, zero_pow (pow_ne_zero D.f hp.ne_zero)]
    · have h1 : x ^ (Nat.card F - 1) = 1 := by
        let _ : Fintype F := Fintype.ofFinite F
        rw [Nat.card_eq_fintype_card]
        exact FiniteField.pow_card_sub_one_eq_one x hx
      have hpos : 1 ≤ p ^ D.f := Nat.one_le_pow D.f p hp.pos
      rw [show x ^ (p ^ D.f) = x ^ (p ^ D.f - 1) * x by rw [← pow_succ, Nat.sub_add_cancel hpos],
        ← D.hcardF, h1, one_mul]
  have hpowF_mul : ∀ (n : ℕ) (x : F), x ^ (p ^ (D.f * n)) = x := by
    intro n x
    induction n with
    | zero => simp
    | succ n ih => rw [Nat.mul_succ, pow_add, pow_mul, ih, hpowF]
  let J := I_ω ⊔ Ideal.span {X - 1}
  have hX1 : (X - 1 : S[X]) ∈ J := Ideal.mem_sup_right (Ideal.subset_span rfl)
  have hmon : (X - 1 : S[X]).Monic := by simpa using Polynomial.monic_X_sub_C (1 : S)
  have hdeg : (X - 1 : S[X]).natDegree = 1 := by simpa using Polynomial.natDegree_X_sub_C (1 : S)
  obtain ⟨a, ha_eq⟩ := D.hζ_gen ω hω_mem
  have hbound_sign : ∀ (s : ℤ), (s = 1 ∨ s = -1) →
      C ((ω + (s : S)) ^ N - 1) ∈ J →
      (∀ (b : ℕ) (z : ℂ), IsPrimitiveRoot z m → z ^ a + (s : ℂ) - z ^ b ≠ 0) →
      Finite (S[X] ⧸ J) ∧ Nat.card (S[X] ⧸ J) ∣ p ^ (D.f * (k + m)) := by
    intro s hs hmem_s hne_s
    by_cases hunit_case : (D.π (ω + (s : S))) ^ m ≠ 1
    · have hne : D.π ((ω + (s : S)) ^ N - 1) ≠ 0 := by
        rw [map_sub, map_pow, map_one, sub_ne_zero]
        dsimp [N]
        rw [mul_comm, pow_mul]
        intro h1
        have h2 : ((D.π (ω + (s : S))) ^ m - 1) ^ (p ^ k) = 0 := by
          have hadd := add_pow_prime_pow_mod_p hp k ((D.π (ω + (s : S))) ^ m) (-1)
          rw [hpF, zero_dvd_iff, sub_eq_zero] at hadd
          have hodd : Odd (p ^ k) := (hp.odd_of_ne_two (by omega)).pow
          have hneg : (-1 : F) ^ (p ^ k) = -1 := hodd.neg_one_pow
          rw [show (D.π (ω + (s : S))) ^ m - 1 = (D.π (ω + (s : S))) ^ m + (-1) by ring, hadd, h1, hneg]
          ring
        exact hunit_case (sub_eq_zero.mp (eq_zero_of_pow_eq_zero h2))
      have hu : IsUnit (C ((ω + (s : S)) ^ N - 1) : S[X]) :=
        (isUnit_of_map_ne_zero D.hpM_zero D.hπ_ker D.hπ_surj hne).map C
      have ⟨hfin, hcard⟩ := card_quot_eq_one_of_isUnit_mem hmem_s hu
      exact ⟨hfin, by rw [hcard]; exact one_dvd _⟩
    · push Not at hunit_case
      let η : S := (ω + (s : S)) ^ (p ^ (D.f * M))
      have hη_π : D.π η = D.π (ω + (s : S)) := by dsimp [η]; rw [map_pow, hpowF_mul M]
      have hpdvd_m : (p : S) ∣ (ω + (s : S)) ^ m - 1 := by
        rw [← D.hπ_ker, map_sub, map_pow, map_one, hunit_case, sub_self]
      have hη_m : η ^ m = 1 := by
        dsimp [η]
        rw [← pow_mul, mul_comm (p ^ (D.f * M)) m, pow_mul]
        have h2 := pow_prime_pow_sub_one_dvd hp (D.f * M) hpdvd_m
        rw [add_sub_cancel] at h2
        have hle : M ≤ D.f * M + 1 := by
          have : M ≤ D.f * M := Nat.le_mul_of_pos_left M D.hf_pos
          omega
        have hzero : (p : S) ^ (D.f * M + 1) = 0 := by
          rcases pow_dvd_pow (p : S) hle with ⟨w, hw⟩
          rw [hw, D.hpM_zero, zero_mul]
        rw [hzero, zero_dvd_iff, sub_eq_zero] at h2
        exact h2
      have hη_mem : η ∈ D.roots := mem_roots_of_pow_eq_one hm hpm D hη_m
      obtain ⟨b, hb_eq⟩ := D.hζ_gen η hη_mem
      obtain ⟨R₀, H, hR₀_ne, hR₀_le, hHR⟩ := cyclotomic_norm_bound hm a b s hs (hne_s b)
      let toS : AdjoinRoot (Polynomial.cyclotomic m ℤ) →+* S :=
        AdjoinRoot.lift (Int.castRingHom S) D.ζ D.hζ_cycl
      have hmul_S : (ω + (s : S) - η) * toS (AdjoinRoot.mk _ H) = (R₀ : S) := by
        have h1 := congrArg toS hHR
        rw [map_mul, map_mul, AdjoinRoot.lift_of] at h1
        have h2 : toS (AdjoinRoot.mk (Polynomial.cyclotomic m ℤ) (X ^ a + C s - X ^ b)) =
            ω + (s : S) - η := by
          dsimp [toS]
          rw [AdjoinRoot.lift_mk, Polynomial.eval₂_sub, Polynomial.eval₂_add, Polynomial.eval₂_pow,
            Polynomial.eval₂_pow, Polynomial.eval₂_X, Polynomial.eval₂_C, ha_eq, hb_eq]
          rfl
        rw [h2] at h1
        exact h1
      let d : S := ω + (s : S) - η
      have hpd : (p : S) ∣ d := by
        rw [← D.hπ_ker, map_sub, hη_π, sub_self]
      rcases add_mul_pow_expand η d 1 m hm with ⟨q, hq⟩
      have hm_eq : (ω + (s : S)) ^ m - 1 = d * ((m : S) * η ^ (m - 1) + d * q) := by
        have hrew : ω + (s : S) = η + d * 1 := by dsimp [d]; ring
        rw [hrew, hq, hη_m]
        ring
      have hu_m : IsUnit ((m : S) * η ^ (m - 1) + d * q) := by
        apply isUnit_of_map_ne_zero D.hpM_zero D.hπ_ker D.hπ_surj
        have hπd : D.π d = 0 := (D.hπ_ker d).mpr hpd
        simp only [map_add, map_mul, map_natCast, map_pow, hπd, zero_mul, add_zero]
        have hmF : (m : F) ≠ 0 := fun h0 => hpm ((CharP.cast_eq_zero_iff F p m).mp h0)
        have hη0 : D.π η ≠ 0 := by
          intro hz
          have := congrArg D.π hη_m
          rw [map_pow, hz, zero_pow hm.ne', map_one] at this
          exact zero_ne_one this
        exact mul_ne_zero hmF (pow_ne_zero _ hη0)
      obtain ⟨u_lift, hu_lift, hlift⟩ := lift_odd_prime_pow hp (by omega) D.hpM_zero k hpdvd_m
      have hN_eq : N = m * p ^ k := mul_comm _ _
      have hωN : (ω + (s : S)) ^ N - 1 = (p : S) ^ k * (u_lift * ((m : S) * η ^ (m - 1) + d * q)) * d := by
        rw [hN_eq, pow_mul, show (ω + (s : S)) ^ m = 1 + ((ω + (s : S)) ^ m - 1) by ring, hlift, hm_eq]
        ring
      have hu_tot : IsUnit (u_lift * ((m : S) * η ^ (m - 1) + d * q)) := hu_lift.mul hu_m
      rcases hu_tot.exists_right_inv with ⟨u_inv, hu_inv⟩
      let e₀ : ℕ := R₀.natAbs.factorization p
      have he₀_le : e₀ ≤ m := by
        have hpow_le : p ^ e₀ ≤ R₀.natAbs :=
          Nat.le_of_dvd (Int.natAbs_pos.mpr hR₀_ne) (Nat.ordProj_dvd R₀.natAbs p)
        have hlt : p ^ e₀ < p ^ m := calc
          p ^ e₀ ≤ R₀.natAbs := hpow_le
          _ ≤ 3 ^ m := hR₀_le
          _ < p ^ m := Nat.pow_lt_pow_left (by omega) hm.ne'
        exact le_of_lt ((Nat.pow_lt_pow_iff_right hp.one_lt).mp hlt)
      let r₀ : ℕ := R₀.natAbs / p ^ e₀
      have hr₀_cop : ¬ p ∣ r₀ := by
        have hcop := Nat.coprime_ordCompl hp (Int.natAbs_ne_zero.mpr hR₀_ne)
        exact hp.coprime_iff_not_dvd.mp hcop
      have hr₀_unit : IsUnit (r₀ : S) := by
        apply isUnit_of_map_ne_zero D.hpM_zero D.hπ_ker D.hπ_surj
        rw [map_natCast]
        exact fun h0 => hr₀_cop ((CharP.cast_eq_zero_iff F p r₀).mp h0)
      have hR₀_eq_S : ∃ ε : S, IsUnit ε ∧ (R₀ : S) = ε * (p : S) ^ e₀ := by
        have hnat_eq : R₀.natAbs = p ^ e₀ * r₀ := (Nat.mul_div_cancel' (Nat.ordProj_dvd R₀.natAbs p)).symm
        rcases Int.natAbs_eq R₀ with hpos | hneg
        · refine ⟨(r₀ : S), hr₀_unit, ?_⟩
          have h1 : (R₀ : S) = ((R₀.natAbs : ℕ) : S) := by
            rw [← Int.cast_natCast, ← hpos]
          rw [h1, hnat_eq, Nat.cast_mul, Nat.cast_pow, mul_comm]
        · refine ⟨-(r₀ : S), hr₀_unit.neg, ?_⟩
          have h1 : (R₀ : S) = -((R₀.natAbs : ℕ) : S) := by
            rw [← Int.cast_natCast, ← Int.cast_neg, ← hneg]
          rw [h1, hnat_eq, Nat.cast_mul, Nat.cast_pow]; ring
      rcases hR₀_eq_S with ⟨ε, hε_unit, hR₀_S⟩
      rcases hε_unit.exists_right_inv with ⟨ε_inv, hε_inv⟩
      have hpke_mem : C ((p : S) ^ (k + e₀)) ∈ J := by
        have hprod_S : ((ω + (s : S)) ^ N - 1) * (u_inv * toS (AdjoinRoot.mk _ H) * ε_inv) =
            (p : S) ^ (k + e₀) := by
          rw [hωN]
          have h1 : (p : S) ^ k * (u_lift * ((m : S) * η ^ (m - 1) + d * q)) * d *
              (u_inv * toS (AdjoinRoot.mk _ H) * ε_inv) =
              (p : S) ^ k * ((u_lift * ((m : S) * η ^ (m - 1) + d * q)) * u_inv) *
              (d * toS (AdjoinRoot.mk _ H)) * ε_inv := by ring
          rw [h1, hu_inv, mul_one, hmul_S, hR₀_S]
          have h2 : (p : S) ^ k * (ε * (p : S) ^ e₀) * ε_inv =
              (p : S) ^ k * (p : S) ^ e₀ * (ε * ε_inv) := by ring
          rw [h2, hε_inv, mul_one, ← pow_add]
        have hmulC : C ((ω + (s : S)) ^ N - 1) * C (u_inv * toS (AdjoinRoot.mk _ H) * ε_inv) =
            C ((p : S) ^ (k + e₀)) := by
          rw [← map_mul, hprod_S]
        rw [← hmulC]
        exact Ideal.mul_mem_right _ J hmem_s
      have ⟨hfin, hdvd⟩ := card_poly_quot_monic_p_pow D hmon hX1 (k + e₀) hpke_mem
      rw [hdeg, mul_one] at hdvd
      exact ⟨hfin, hdvd.trans (pow_dvd_pow p (Nat.mul_le_mul_left D.f (by omega)))⟩
  have hp_mem : C ((ω + (1 : ℤ)) ^ N - 1) ∈ J := by
    have hdvd : (X - 1 : S[X]) ∣ ((C ω * X + 1) ^ N - 1) - C ((ω + 1) ^ N - 1) := by
      rw [show (X - 1 : S[X]) = X - C 1 by simp, Polynomial.dvd_iff_isRoot, Polynomial.IsRoot.def]
      simp
    rcases hdvd with ⟨q, hq⟩
    have h1 : C ((ω + 1) ^ N - 1) = ((C ω * X + 1) ^ N - 1) - (X - 1) * q := by linear_combination -hq
    simp only [Int.cast_one]
    rw [h1]
    exact Ideal.sub_mem J
      (Ideal.mem_sup_left (Ideal.subset_span (Set.mem_insert_of_mem _ (Set.mem_insert _ _))))
      (Ideal.mul_mem_right q J hX1)
  have hm_mem : C ((ω + ((-1 : ℤ) : S)) ^ N - 1) ∈ J := by
    have hdvd : (X - 1 : S[X]) ∣ ((C ω * X - 1) ^ N - 1) - C ((ω - 1) ^ N - 1) := by
      rw [show (X - 1 : S[X]) = X - C 1 by simp, Polynomial.dvd_iff_isRoot, Polynomial.IsRoot.def]
      simp
    rcases hdvd with ⟨q, hq⟩
    have h1 : C ((ω - 1) ^ N - 1) = ((C ω * X - 1) ^ N - 1) - (X - 1) * q := by linear_combination -hq
    have hrew : ω + ((-1 : ℤ) : S) = ω - 1 := by simp [sub_eq_add_neg]
    rw [hrew, h1]
    exact Ideal.sub_mem J
      (Ideal.mem_sup_left (Ideal.subset_span (Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ (Set.mem_singleton _)))))
      (Ideal.mul_mem_right q J hX1)
  rcases primitive_root_dichotomy hm a with hplus | hminus
  · exact hbound_sign 1 (Or.inl rfl) hp_mem (fun b z hz => by simpa using hplus b z hz)
  · exact hbound_sign (-1) (Or.inr rfl) hm_mem (fun b z hz => by
      simpa [sub_eq_add_neg] using hminus b z hz)

/- ### Part 5: Higher layers `r ≥ 1` at `p ≥ 5` and assembly of `H2` -/

/-- If `π ^ M = 0` and `π ∣ 1 - x` in a commutative ring `A`, then `x` is a unit. -/
private lemma isUnit_of_one_sub_nilpotent {A : Type*} [CommRing A] {π : A} {M : ℕ}
    (hπM : π ^ M = 0) {x : A} (hdvd : π ∣ 1 - x) : IsUnit x := by
  rcases hdvd with ⟨y, hy⟩
  have h1 : x = 1 - π * y := by linear_combination -hy
  have hnil : (π * y) ^ M = 0 := by rw [mul_pow, hπM, zero_mul]
  refine isUnit_iff_exists_inv.mpr ⟨∑ i ∈ Finset.range M, (π * y) ^ i, ?_⟩
  rw [h1]
  have hgeom := mul_geom_sum (π * y) M
  linear_combination -hgeom - hnil

/-- Hockey-stick identity in any commutative ring:
`∑_{k < n} x ^ k = ∑_{j < n} C(n, j + 1) * (x - 1) ^ j`. -/
private lemma geom_sum_eq_choose_sub_one {B : Type*} [CommRing B] (x : B) :
    ∀ n : ℕ, ∑ k ∈ Finset.range n, x ^ k =
      ∑ j ∈ Finset.range n, (Nat.choose n (j + 1) : B) * (x - 1) ^ j
  | 0 => by simp
  | n + 1 => by
    rw [Finset.sum_range_succ, geom_sum_eq_choose_sub_one x n, Finset.sum_range_succ]
    have hxn : x ^ n = ∑ j ∈ Finset.range (n + 1), (Nat.choose n j : B) * (x - 1) ^ j := by
      have h1 : x = (x - 1) + 1 := by ring
      conv_lhs => rw [h1, add_pow]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [one_pow, mul_one, mul_comm]
    rw [hxn, Finset.sum_range_succ, ← add_assoc, ← Finset.sum_add_distrib]
    simp only [Nat.choose_self, Nat.cast_one, one_mul]
    congr 1
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Nat.choose_succ_succ n j, Nat.cast_add]
    ring

/-- Lift any polynomial over `F` to a polynomial over `S = AdjoinRoot D.h`. -/
private lemma exists_lift_poly {p M m : ℕ} {F : Type} [Field F] [Finite F] [CharP F p]
    (D : UnramifiedData p M m F) (P : F[X]) :
    ∃ Q : (AdjoinRoot D.h)[X], Q.map D.π = P := by
  induction P using Polynomial.induction_on' with
  | add a b iha ihb =>
    rcases iha with ⟨Qa, hQa⟩
    rcases ihb with ⟨Qb, hQb⟩
    exact ⟨Qa + Qb, by rw [Polynomial.map_add, hQa, hQb]⟩
  | monomial n c =>
    obtain ⟨s, hs⟩ := D.hπ_surj c
    exact ⟨Polynomial.monomial n s, by rw [Polynomial.map_monomial, hs]⟩

/-- If `Q : S[X]` satisfies `Q.map D.π = 0`, then `Q = C p * E` for some `E : S[X]`. -/
private lemma dvd_C_p_of_map_eq_zero {p M m : ℕ} {F : Type} [Field F] [Finite F] [CharP F p]
    (D : UnramifiedData p M m F) {Q : (AdjoinRoot D.h)[X]} (hQ : Q.map D.π = 0) :
    ∃ E : (AdjoinRoot D.h)[X], Q = C (p : AdjoinRoot D.h) * E := by
  induction Q using Polynomial.induction_on' with
  | add a b iha ihb =>
    -- Wait: a + b mapping to 0 does not imply a and b separately map to 0!
    -- Instead build E directly from Q.support!
    have hcoeff : ∀ n : ℕ, (p : AdjoinRoot D.h) ∣ (a + b).coeff n := fun n => by
      rw [← D.hπ_ker, ← Polynomial.coeff_map, hQ, Polynomial.coeff_zero]
    choose c hc using hcoeff
    refine ⟨∑ n ∈ (a + b).support, Polynomial.monomial n (c n), ?_⟩
    ext n
    rw [Polynomial.coeff_C_mul, Polynomial.finsetSum_coeff]
    by_cases hn : n ∈ (a + b).support
    · rw [Finset.sum_eq_single n]
      · rw [Polynomial.coeff_monomial_same, hc n]
      · intro k _ hne; rw [Polynomial.coeff_monomial, if_neg hne]
      · intro hnot; exact absurd hn hnot
    · rw [Finset.sum_eq_zero]
      · rw [mul_zero]; exact Polynomial.notMem_support_iff.mp hn
      · intro k hk; rw [Polynomial.coeff_monomial, if_neg (fun h : k = n => hn (h ▸ hk))]
  | monomial n s =>
    have h0 : D.π s = 0 := by
      have hc := congrArg (fun P : F[X] => P.coeff n) hQ
      rw [Polynomial.coeff_map, Polynomial.coeff_monomial_same, Polynomial.coeff_zero] at hc
      exact hc
    rcases (D.hπ_ker s).mp h0 with ⟨t, ht⟩
    refine ⟨Polynomial.monomial n t, ?_⟩
    rw [ht, ← Polynomial.C_mul_X_pow_eq_monomial, ← Polynomial.C_mul_X_pow_eq_monomial, map_mul,
      mul_assoc]

/-- Factor out the exact power of `(X - 1)` from any nonzero polynomial over a field `F`. -/
private lemma exists_X_sub_one_pow_mul {F : Type*} [Field F] :
    ∀ (n : ℕ) (P : F[X]), P ≠ 0 → P.natDegree ≤ n →
      ∃ (d : ℕ) (w : F[X]), d ≤ P.natDegree ∧ w.eval 1 ≠ 0 ∧ P = (X - 1) ^ d * w
  | 0, P, hP, hdeg => by
    refine ⟨0, P, Nat.zero_le _, ?_, by simp⟩
    have hP0 : P.natDegree = 0 := Nat.eq_zero_of_le_zero hdeg
    rw [Polynomial.eq_C_of_natDegree_eq_zero hP0] at hP ⊢
    simpa using hP
  | n + 1, P, hP, hdeg => by
    by_cases h1 : P.eval 1 ≠ 0
    · exact ⟨0, P, Nat.zero_le _, h1, by simp⟩
    · push Not at h1
      have hdvd : (X - 1 : F[X]) ∣ P := by
        rw [show (X - 1 : F[X]) = X - C 1 by simp, Polynomial.dvd_iff_isRoot, Polynomial.IsRoot.def]
        exact h1
      rcases hdvd with ⟨Q, hQ⟩
      have hQ_ne : Q ≠ 0 := fun h0 => hP (by rw [hQ, h0, mul_zero])
      have hX1_monic : (X - 1 : F[X]).Monic := by simpa using Polynomial.monic_X_sub_C (1 : F)
      have hX1_deg : (X - 1 : F[X]).natDegree = 1 := by simpa using Polynomial.natDegree_X_sub_C (1 : F)
      have hdeg_eq : P.natDegree = 1 + Q.natDegree := by
        rw [hQ, hX1_monic.natDegree_mul' hQ_ne, hX1_deg]
      obtain ⟨d, w, hd, hw1, hQw⟩ := exists_X_sub_one_pow_mul n Q hQ_ne (by omega)
      refine ⟨d + 1, w, by omega, hw1, ?_⟩
      rw [hQ, hQw, pow_succ']
      ring

/-- Degree and monicity of `Φ_r(X) = ∑_{j < p} X ^ (j * p ^ (r - 1))`. -/
private lemma phi_r_monic_deg {S : Type*} [CommRing S] [Nontrivial S] {p r : ℕ}
    (hp : 2 ≤ p) :
    let Φ : S[X] := ∑ j ∈ Finset.range p, X ^ (j * p ^ (r - 1))
    Φ.Monic ∧ Φ.natDegree = (p - 1) * p ^ (r - 1) := by
  intro Φ
  have hpr_pos : 0 < p ^ (r - 1) := pow_pos (by omega) _
  have hsplit : Φ = X ^ ((p - 1) * p ^ (r - 1)) +
      ∑ j ∈ Finset.range (p - 1), X ^ (j * p ^ (r - 1)) := by
    dsimp [Φ]
    have hp_eq : p = (p - 1) + 1 := by omega
    rw [show Finset.range p = Finset.range ((p - 1) + 1) by rw [← hp_eq],
      Finset.sum_range_succ, add_comm]
  have hdeg_lt : (∑ j ∈ Finset.range (p - 1), (X ^ (j * p ^ (r - 1)) : S[X])).degree <
      (X ^ ((p - 1) * p ^ (r - 1)) : S[X]).degree := by
    rw [Polynomial.degree_X_pow]
    refine (Polynomial.degree_sum_le _ _).trans_lt ?_
    rw [Finset.sup_lt_iff (WithBot.bot_lt_coe _)]
    intro j hj
    rw [Finset.mem_range] at hj
    rw [Polynomial.degree_X_pow]
    exact WithBot.coe_lt_coe.mpr (Nat.mul_lt_mul_of_pos_right hj hpr_pos)
  refine ⟨?_, ?_⟩
  · rw [hsplit]; exact (Polynomial.monic_X_pow _).add_of_left hdeg_lt
  · rw [hsplit, Polynomial.natDegree_add_eq_left_of_degree_lt hdeg_lt, Polynomial.natDegree_X_pow]

/-- Unit-case helper for `bound_p_high`: if `(D.π ω + D.π sgn) ^ m ≠ 1`, then `J = ⊤`. -/
private lemma bound_p_high_unit {p M m k r : ℕ} {F : Type} [Field F] [Finite F] [CharP F p]
    (hp : p.Prime) (hp3 : 3 ≤ p) (hm : 0 < m) (hr1 : 1 ≤ r) (hrk : r ≤ k)
    (D : UnramifiedData p M m F) {ω sgn : AdjoinRoot D.h}
    (hne_m : (D.π ω + D.π sgn) ^ m ≠ 1)
    (hmem_set : C ω * X + C sgn ∈ ({C ω * X + 1, C ω * X - 1} : Set (AdjoinRoot D.h)[X])) :
    let S := AdjoinRoot D.h
    let N := p ^ k * m
    let I_ω : Ideal S[X] :=
      Ideal.span {X ^ (p ^ k) - 1, (C ω * X + 1) ^ N - 1, (C ω * X - 1) ^ N - 1}
    let Φ : S[X] := ∑ j ∈ Finset.range p, X ^ (j * p ^ (r - 1))
    Finite (S[X] ⧸ (I_ω ⊔ Ideal.span {Φ})) ∧ Nat.card (S[X] ⧸ (I_ω ⊔ Ideal.span {Φ})) = 1 := by
  intro S N I_ω Φ
  have hpF : (p : F) = 0 := CharP.cast_eq_zero F p
  let J := I_ω ⊔ Ideal.span {Φ}
  let R := S[X] ⧸ Ideal.span {Φ}
  let mkR : S[X] →+* R := Ideal.Quotient.mk _
  let fR : S →+* R := mkR.comp C
  have hpM_R : (p : R) ^ M = 0 := by
    have h1 : (p : R) = fR (p : S) := by rw [map_natCast]
    rw [h1, ← map_pow, D.hpM_zero, map_zero]
  let t : R := mkR X
  let U : R := t ^ (p ^ (r - 1))
  have hU_rel : ∑ j ∈ Finset.range p, U ^ j = 0 := by
    have h0 : mkR Φ = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span rfl)
    dsimp [Φ] at h0
    rw [map_sum] at h0
    rw [← h0]
    refine Finset.sum_congr rfl fun j _ => ?_
    dsimp [U, t]
    rw [map_pow, ← pow_mul, mul_comm]
  have hUp : U ^ p = 1 := by
    have h1 := geom_sum_mul U p
    rw [hU_rel, zero_mul] at h1
    exact sub_eq_zero.mp h1.symm
  have ht_pk : t ^ (p ^ k) = 1 := by
    have heq : p ^ k = p ^ r * p ^ (k - r) := by rw [← pow_add, Nat.add_sub_cancel' hrk]
    have ht_r : t ^ (p ^ r) = 1 := by
      rw [show r = (r - 1) + 1 by omega, pow_succ, pow_mul]
      exact hUp
    rw [heq, pow_mul, ht_r, one_pow]
  have hpow_modp : (p : R) ∣ (fR ω * t + fR sgn) ^ (p ^ k) - fR (ω ^ (p ^ k) + sgn ^ (p ^ k)) := by
    have h1 := add_pow_prime_pow_mod_p hp k (fR ω * t) (fR sgn)
    rw [mul_pow, ht_pk, mul_one, ← map_pow, ← map_pow, ← map_add] at h1
    exact h1
  rcases hpow_modp with ⟨b, hb⟩
  have hstep1 : (fR ω * t + fR sgn) ^ (p ^ k) = fR (ω ^ (p ^ k) + sgn ^ (p ^ k)) + (p : R) * b := by
    linear_combination hb
  have hpow_m : (p : R) ∣ (fR ω * t + fR sgn) ^ N - fR ((ω ^ (p ^ k) + sgn ^ (p ^ k)) ^ m) := by
    dsimp [N]
    rw [pow_mul, hstep1]
    rcases add_mul_pow_expand (fR (ω ^ (p ^ k) + sgn ^ (p ^ k))) (p : R) b m hm with ⟨q, hq⟩
    rw [hq, map_pow]
    refine ⟨(m : R) * (fR (ω ^ (p ^ k) + sgn ^ (p ^ k))) ^ (m - 1) * b + (p : R) * q, ?_⟩
    ring
  have hu_const : IsUnit ((ω ^ (p ^ k) + sgn ^ (p ^ k)) ^ m - 1) := by
    apply isUnit_of_map_ne_zero D.hpM_zero D.hπ_ker D.hπ_surj
    simp only [map_sub, map_pow, map_add, map_one, sub_ne_zero]
    have hadd := add_pow_prime_pow_mod_p hp k (D.π ω) (D.π sgn)
    rw [hpF, zero_dvd_iff, sub_eq_zero] at hadd
    rw [← hadd, ← pow_mul, mul_comm, pow_mul]
    intro h1
    have h2 : ((D.π ω + D.π sgn) ^ m - 1) ^ (p ^ k) = 0 := by
      have hadd2 := add_pow_prime_pow_mod_p hp k ((D.π ω + D.π sgn) ^ m) (-1)
      rw [hpF, zero_dvd_iff, sub_eq_zero] at hadd2
      have hodd : Odd (p ^ k) := (hp.odd_of_ne_two (by omega)).pow
      have hneg : (-1 : F) ^ (p ^ k) = -1 := hodd.neg_one_pow
      rw [show (D.π ω + D.π sgn) ^ m - 1 = (D.π ω + D.π sgn) ^ m + (-1) by ring, hadd2, h1, hneg]
      ring
    exact hne_m (sub_eq_zero.mp (eq_zero_of_pow_eq_zero h2))
  rcases hu_const.exists_right_inv with ⟨uinv, huinv⟩
  have hu_R : IsUnit ((fR ω * t + fR sgn) ^ N - 1) := by
    have h1 : (p : R) ∣ 1 - ((fR ω * t + fR sgn) ^ N - 1) * fR uinv := by
      rcases hpow_m with ⟨d, hd⟩
      refine ⟨-d * fR uinv, ?_⟩
      have h2 : fR ((ω ^ (p ^ k) + sgn ^ (p ^ k)) ^ m - 1) * fR uinv = 1 := by
        rw [← map_mul, huinv, map_one]
      rw [map_sub, map_one] at h2
      linear_combination -h2 - fR uinv * hd
    exact isUnit_of_mul_isUnit_left (isUnit_of_one_sub_dvd hpM_R h1)
  rcases hu_R.exists_right_inv with ⟨v_R, hv_R⟩
  obtain ⟨v_P, rfl⟩ := Ideal.Quotient.mk_surjective v_R
  have hgen_J : (C ω * X + C sgn) ^ N - 1 ∈ J := by
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hmem_set
    rcases hmem_set with h1 | h2
    · rw [h1]; exact Ideal.mem_sup_left (Ideal.subset_span (Set.mem_insert_of_mem _ (Set.mem_insert _ _)))
    · rw [h2]; exact Ideal.mem_sup_left (Ideal.subset_span (Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ (Set.mem_singleton _))))
  have h1_mem : (1 : S[X]) ∈ J := by
    have hdiff : ((C ω * X + C sgn) ^ N - 1) * v_P - 1 ∈ Ideal.span {Φ} := by
      rw [← Ideal.Quotient.eq_zero_iff_mem]
      simp only [map_sub, map_mul, map_pow, map_add, map_one]
      change ((fR ω * t + fR sgn) ^ N - 1) * mkR v_P - 1 = 0
      rw [hv_R, sub_self]
    have h1 : (1 : S[X]) = ((C ω * X + C sgn) ^ N - 1) * v_P -
        (((C ω * X + C sgn) ^ N - 1) * v_P - 1) := by ring
    rw [h1]
    exact Ideal.sub_mem J (Ideal.mul_mem_right _ J hgen_J) (Ideal.mem_sup_right hdiff)
  exact card_quot_eq_one_of_isUnit_mem h1_mem isUnit_one

/-- Algebraic key for `p ≥ 5`: the mod-`p` polynomial
`h_F(Y) = ∑_{j=1}^{p-1} (C(p,j)/p) aF^j (Y^j - 1) - aF^{p-1} ∑_{j=0}^{p-1} Y^j`
is nonzero and has degree at most `p - 2`. -/
private lemma mod_p_poly_ne_zero_and_deg {p : ℕ} {F : Type} [Field F] [CharP F p]
    (hp : p.Prime) (hp5 : 5 ≤ p) {aF : F} (hα : aF ≠ 0) :
    let g_F : F[X] := ∑ j ∈ Finset.Ico 1 p,
      C (((Nat.choose p j / p : ℕ) : F) * aF ^ j) * (X ^ j - 1)
    let Φ_F : F[X] := ∑ j ∈ Finset.range p, X ^ j
    let h_F : F[X] := g_F - C (aF ^ (p - 1)) * Φ_F
    h_F ≠ 0 ∧ h_F.natDegree ≤ p - 2 := by
  intro g_F Φ_F h_F
  have hpF : (p : F) = 0 := CharP.cast_eq_zero F p
  have hcoeff_g : ∀ k : ℕ, 1 ≤ k → k < p →
      g_F.coeff k = ((Nat.choose p k / p : ℕ) : F) * aF ^ k := by
    intro k hk1 hkp
    dsimp [g_F]
    rw [Polynomial.finsetSum_coeff, Finset.sum_eq_single k]
    · rw [Polynomial.coeff_C_mul, Polynomial.coeff_sub, Polynomial.coeff_X_pow_self,
        Polynomial.coeff_one, if_neg (by omega : k ≠ 0), sub_zero, mul_one]
    · intro j _ hne
      rw [Polynomial.coeff_C_mul, Polynomial.coeff_sub, Polynomial.coeff_X_pow,
        if_neg hne.symm, Polynomial.coeff_one, if_neg (by omega : k ≠ 0), sub_self, mul_zero]
    · intro hnot; exact absurd (Finset.mem_Ico.mpr ⟨hk1, hkp⟩) hnot
  have hcoeff_Φ : ∀ k : ℕ, k < p → Φ_F.coeff k = 1 := by
    intro k hkp
    dsimp [Φ_F]
    rw [Polynomial.finsetSum_coeff, Finset.sum_eq_single k]
    · exact Polynomial.coeff_X_pow_self k
    · intro j _ hne; rw [Polynomial.coeff_X_pow, if_neg hne.symm]
    · intro hnot; exact absurd (Finset.mem_range.mpr hkp) hnot
  refine ⟨?_, ?_⟩
  · -- Show h_F ≠ 0 using coeff (p - 2) and coeff (p - 3)
    intro h0
    have hc2 : h_F.coeff (p - 2) = 0 := by rw [h0, Polynomial.coeff_zero]
    have hc3 : h_F.coeff (p - 3) = 0 := by rw [h0, Polynomial.coeff_zero]
    dsimp [h_F] at hc2 hc3
    rw [Polynomial.coeff_sub, Polynomial.coeff_C_mul, hcoeff_g (p - 2) (by omega) (by omega),
      hcoeff_Φ (p - 2) (by omega), mul_one] at hc2
    rw [Polynomial.coeff_sub, Polynomial.coeff_C_mul, hcoeff_g (p - 3) (by omega) (by omega),
      hcoeff_Φ (p - 3) (by omega), mul_one] at hc3
    -- Compute 2 * (C(p, p-2) / p) = p - 1 in ℕ
    have hch2_nat : 2 * (Nat.choose p (p - 2) / p) = p - 1 := by
      have hdvd : p ∣ Nat.choose p (p - 2) := hp.dvd_choose_self (by omega) (by omega)
      have hsym : Nat.choose p (p - 2) = Nat.choose p 2 :=
        Nat.choose_symm (by omega : 2 ≤ p)
      have hmul : p * (2 * (Nat.choose p (p - 2) / p)) = p * (p - 1) := by
        calc p * (2 * (Nat.choose p (p - 2) / p))
            = 2 * (p * (Nat.choose p (p - 2) / p)) := by ring
          _ = 2 * Nat.choose p (p - 2) := by rw [Nat.mul_div_cancel' hdvd]
          _ = 2 * Nat.choose p 2 := by rw [hsym]
          _ = p * (p - 1) := by
            rw [Nat.choose_two_right, Nat.mul_div_cancel' (Nat.even_mul_pred_self p).two_dvd]
      exact Nat.eq_of_mul_eq_mul_left hp.pos hmul
    have hch2_F : (2 : F) * ((Nat.choose p (p - 2) / p : ℕ) : F) = -1 := by
      have h1 : ((2 * (Nat.choose p (p - 2) / p) + 1 : ℕ) : F) = (p : F) := by
        rw [hch2_nat, Nat.sub_add_cancel (by omega : 1 ≤ p)]
      push_cast at h1
      linear_combination h1 + hpF
    -- Compute 6 * (C(p, p-3) / p) = (p - 1) * (p - 2) in ℕ
    have hch3_nat : 6 * (Nat.choose p (p - 3) / p) = (p - 1) * (p - 2) := by
      have hdvd : p ∣ Nat.choose p (p - 3) := hp.dvd_choose_self (by omega) (by omega)
      have hsym : Nat.choose p (p - 3) = Nat.choose p 3 := Nat.choose_symm (by omega : 3 ≤ p)
      have hfac := Nat.descFactorial_eq_factorial_mul_choose p 3
      have hdesc : p.descFactorial 3 = p * (p - 1) * (p - 2) := by
        simp [Nat.descFactorial_succ, Nat.descFactorial_zero]; ring
      have hmul : p * (6 * (Nat.choose p (p - 3) / p)) = p * ((p - 1) * (p - 2)) := by
        calc p * (6 * (Nat.choose p (p - 3) / p))
            = 6 * (p * (Nat.choose p (p - 3) / p)) := by ring
          _ = 6 * Nat.choose p (p - 3) := by rw [Nat.mul_div_cancel' hdvd]
          _ = Nat.factorial 3 * Nat.choose p 3 := by rw [hsym]; rfl
          _ = p.descFactorial 3 := hfac.symm
          _ = p * ((p - 1) * (p - 2)) := by rw [hdesc]; ring
      exact Nat.eq_of_mul_eq_mul_left hp.pos hmul
    have hch3_F : (6 : F) * ((Nat.choose p (p - 3) / p : ℕ) : F) = 2 := by
      have h1 : ((6 * (Nat.choose p (p - 3) / p) : ℕ) : F) = (((p - 1) * (p - 2) : ℕ) : F) := by
        rw [hch3_nat]
      rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_sub (by omega : 1 ≤ p),
        Nat.cast_sub (by omega : 2 ≤ p), hpF] at h1
      push_cast at h1
      linear_combination h1
    have h2_ne : (2 : F) ≠ 0 := by
      intro h20
      have hdvd : p ∣ 2 := (CharP.cast_eq_zero_iff F p 2).mp (by simpa using h20)
      have hle := Nat.le_of_dvd (by norm_num) hdvd
      omega
    have heq2 : 1 + 2 * aF = 0 := by
      have h1 : aF ^ (p - 2) * (1 + 2 * aF) = 0 := by
        have hpow : aF ^ (p - 1) = aF ^ (p - 2) * aF := by
          rw [← pow_succ, show p - 2 + 1 = p - 1 by omega]
        rw [hpow] at hc2
        linear_combination -2 * hc2 + aF ^ (p - 2) * hch2_F
      exact (mul_eq_zero.mp h1).resolve_left (pow_ne_zero _ hα)
    have heq3 : 1 - 3 * aF ^ 2 = 0 := by
      have h1 : (2 : F) * aF ^ (p - 3) * (1 - 3 * aF ^ 2) = 0 := by
        have hpow : aF ^ (p - 1) = aF ^ (p - 3) * aF ^ 2 := by
          rw [← pow_add, show p - 3 + 2 = p - 1 by omega]
        rw [hpow] at hc3
        linear_combination 6 * hc3 - aF ^ (p - 3) * hch3_F
      exact (mul_eq_zero.mp h1).resolve_left (mul_ne_zero h2_ne (pow_ne_zero _ hα))
    have hcontr : (1 : F) = 0 := by
      linear_combination 4 * heq3 + 3 * (2 * aF - 1) * heq2
    exact one_ne_zero hcontr
  · -- Show h_F.natDegree ≤ p - 2 by checking coeff k = 0 for all k ≥ p - 1
    rw [Polynomial.natDegree_le_iff_coeff_eq_zero]
    intro k hk
    by_cases hkp : k = p - 1
    · subst hkp
      dsimp [h_F]
      rw [Polynomial.coeff_sub, Polynomial.coeff_C_mul,
        hcoeff_g (p - 1) (by omega) (by omega), hcoeff_Φ (p - 1) (by omega), mul_one]
      have hch1 : Nat.choose p (p - 1) / p = 1 := by
        rw [Nat.choose_symm (by omega : 1 ≤ p), Nat.choose_one_right, Nat.div_self hp.pos]
      rw [hch1, Nat.cast_one, one_mul, sub_self]
    · have hkge : p ≤ k := by omega
      dsimp [h_F, g_F, Φ_F]
      rw [Polynomial.coeff_sub, Polynomial.coeff_C_mul, Polynomial.finsetSum_coeff,
        Polynomial.finsetSum_coeff]
      have hg0 : ∑ j ∈ Finset.Ico 1 p,
          (C (((Nat.choose p j / p : ℕ) : F) * aF ^ j) * (X ^ j - 1)).coeff k = 0 := by
        refine Finset.sum_eq_zero fun j hj => ?_
        rw [Finset.mem_Ico] at hj
        rw [Polynomial.coeff_C_mul, Polynomial.coeff_sub, Polynomial.coeff_X_pow,
          if_neg (by omega : k ≠ j), Polynomial.coeff_one, if_neg (by omega : k ≠ 0),
          sub_self, mul_zero]
      have hΦ0 : ∑ j ∈ Finset.range p, (X ^ j : F[X]).coeff k = 0 := by
        refine Finset.sum_eq_zero fun j hj => ?_
        rw [Finset.mem_range] at hj
        rw [Polynomial.coeff_X_pow, if_neg (by omega : k ≠ j)]
      rw [hg0, hΦ0, mul_zero, sub_self]

/-- Lift the mod-`p` factorization `h_F = (X - 1)^d * w_F` and Bezout identity
`a_F * w_F + b_F * Φ_F = 1` from `F[X]` to `S[X]`. -/
private lemma lift_mod_p_factorization {p M m : ℕ} {F : Type} [Field F] [Finite F] [CharP F p]
    (hp : p.Prime) (hp5 : 5 ≤ p) (D : UnramifiedData p M m F)
    {α : AdjoinRoot D.h} (hα_ne : D.π α ≠ 0) :
    let S := AdjoinRoot D.h
    let g_S : S[X] := ∑ j ∈ Finset.Ico 1 p, C (((Nat.choose p j / p : ℕ) : S) * α ^ j) * (X ^ j - 1)
    let Φ_S : S[X] := ∑ j ∈ Finset.range p, X ^ j
    ∃ (d : ℕ) (W_S A_S B_S E1 E2 : S[X]),
      d ≤ p - 2 ∧
      g_S - C (α ^ (p - 1)) * Φ_S - (X - 1) ^ d * W_S = C (p : S) * E1 ∧
      A_S * W_S + B_S * Φ_S - 1 = C (p : S) * E2 := by
  intro S g_S Φ_S
  have hpF : (p : F) = 0 := CharP.cast_eq_zero F p
  let g_F : F[X] := ∑ j ∈ Finset.Ico 1 p, C (((Nat.choose p j / p : ℕ) : F) * (D.π α) ^ j) * (X ^ j - 1)
  let Φ_F : F[X] := ∑ j ∈ Finset.range p, X ^ j
  let h_F : F[X] := g_F - C ((D.π α) ^ (p - 1)) * Φ_F
  have ⟨hh_ne, hh_deg⟩ := mod_p_poly_ne_zero_and_deg hp hp5 hα_ne
  obtain ⟨d, w_F, hd_le, hw_eval1, hh_fac⟩ := exists_X_sub_one_pow_mul (p - 2) h_F hh_ne hh_deg
  have hd_le_p2 : d ≤ p - 2 := hd_le.trans hh_deg
  have hΦF_eq : Φ_F = (X - 1 : F[X]) ^ (p - 1) := by
    dsimp [Φ_F]
    rw [geom_sum_eq_choose_sub_one (X : F[X]) p]
    have hp_eq : p = (p - 1) + 1 := by omega
    rw [show Finset.range p = Finset.range ((p - 1) + 1) by rw [← hp_eq], Finset.sum_range_succ]
    have hzero_sum : ∑ j ∈ Finset.range (p - 1), (Nat.choose p (j + 1) : F[X]) * (X - 1) ^ j = 0 := by
      refine Finset.sum_eq_zero fun j hj => ?_
      rw [Finset.mem_range] at hj
      have hdvd : p ∣ Nat.choose p (j + 1) := hp.dvd_choose_self (by omega) (by omega)
      rcases hdvd with ⟨q, hq⟩
      have hcz : (Nat.choose p (j + 1) : F[X]) = 0 := by
        rw [hq, Nat.cast_mul, show (p : F[X]) = C (p : F) by simp, hpF, map_zero, zero_mul]
      rw [hcz, zero_mul]
    rw [hzero_sum, zero_add, show p - 1 + 1 = p by omega, Nat.choose_self, Nat.cast_one, one_mul]
  have hcop_w_Φ : IsCoprime w_F Φ_F := by
    rw [hΦF_eq]
    have hcop1 : IsCoprime w_F (X - 1) := by
      have hdvd : (X - 1 : F[X]) ∣ w_F - C (w_F.eval 1) := by
        rw [show (X - 1 : F[X]) = X - C 1 by simp, Polynomial.dvd_iff_isRoot, Polynomial.IsRoot.def,
          Polynomial.eval_sub, Polynomial.eval_C, sub_self]
      rcases hdvd with ⟨q, hq⟩
      refine ⟨C (w_F.eval 1)⁻¹, -C (w_F.eval 1)⁻¹ * q, ?_⟩
      have h1 : w_F = C (w_F.eval 1) + (X - 1) * q := by linear_combination hq
      have hinv : C (w_F.eval 1)⁻¹ * C (w_F.eval 1) = (1 : F[X]) := by
        rw [← map_mul, inv_mul_cancel₀ hw_eval1, map_one]
      linear_combination C (w_F.eval 1)⁻¹ * h1 + hinv
    exact hcop1.pow_right
  rcases hcop_w_Φ with ⟨a_F, b_F, hab_F⟩
  obtain ⟨W_S, hW_S⟩ := exists_lift_poly D w_F
  obtain ⟨A_S, hA_S⟩ := exists_lift_poly D a_F
  obtain ⟨B_S, hB_S⟩ := exists_lift_poly D b_F
  have hmap_gS : g_S.map D.π = g_F := by
    dsimp [g_S, g_F]
    rw [Polynomial.map_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp only [Polynomial.map_mul, Polynomial.map_C, Polynomial.map_sub, Polynomial.map_pow,
      Polynomial.map_X, Polynomial.map_one, map_mul, map_natCast, map_pow]
  have hmap_ΦS : Φ_S.map D.π = Φ_F := by
    dsimp [Φ_S, Φ_F]
    rw [Polynomial.map_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp only [Polynomial.map_pow, Polynomial.map_X]
  have hmap1 : (g_S - C (α ^ (p - 1)) * Φ_S - (X - 1) ^ d * W_S).map D.π = 0 := by
    rw [Polynomial.map_sub, Polynomial.map_sub, Polynomial.map_mul, Polynomial.map_mul,
      Polynomial.map_C, Polynomial.map_pow, Polynomial.map_sub, Polynomial.map_X,
      Polynomial.map_one, hmap_gS, hmap_ΦS, hW_S, map_pow]
    exact sub_eq_zero.mpr hh_fac
  have hmap2 : (A_S * W_S + B_S * Φ_S - 1).map D.π = 0 := by
    rw [Polynomial.map_sub, Polynomial.map_add, Polynomial.map_mul, Polynomial.map_mul,
      Polynomial.map_one, hA_S, hW_S, hB_S, hmap_ΦS, hab_F, sub_self]
  obtain ⟨E1, hE1⟩ := dvd_C_p_of_map_eq_zero D hmap1
  obtain ⟨E2, hE2⟩ := dvd_C_p_of_map_eq_zero D hmap2
  exact ⟨d, W_S, A_S, B_S, E1, E2, hd_le_p2, hE1, hE2⟩

/-- `Q_P`-factor bound in `bound_p_high` for `p ≥ 5`. -/
private lemma bound_p_high_qfac {p M m r : ℕ} {F : Type} [Field F] [Finite F] [CharP F p]
    (hp : p.Prime) (hp5 : 5 ≤ p) (D : UnramifiedData p M m F)
    {J : Ideal (AdjoinRoot D.h)[X]}
    (hΦJ : (∑ j ∈ Finset.range p, (X ^ (j * p ^ (r - 1)) : (AdjoinRoot D.h)[X])) ∈ J)
    {u_coeff α : AdjoinRoot D.h} (hu_ne : D.π u_coeff ≠ 0) (hα_ne : D.π α ≠ 0)
    {C3 : (AdjoinRoot D.h)[X] ⧸
      Ideal.span {∑ j ∈ Finset.range p, (X ^ (j * p ^ (r - 1)) : (AdjoinRoot D.h)[X])}}
    {Q_P : (AdjoinRoot D.h)[X]}
    (hQ_P : Ideal.Quotient.mk
        (Ideal.span {∑ j ∈ Finset.range p, (X ^ (j * p ^ (r - 1)) : (AdjoinRoot D.h)[X])}) Q_P =
      Ideal.Quotient.mk _ (C u_coeff) *
        (∑ j ∈ Finset.Ico 1 p,
          Ideal.Quotient.mk _ (C (((Nat.choose p j / p : ℕ) : AdjoinRoot D.h) * α ^ j)) *
            (((Ideal.Quotient.mk _ X) ^ (p ^ (r - 1))) ^ j - 1)) +
      ((p : ℕ) : (AdjoinRoot D.h)[X] ⧸
        Ideal.span {∑ j ∈ Finset.range p, (X ^ (j * p ^ (r - 1)) : (AdjoinRoot D.h)[X])}) * C3) :
    let S := AdjoinRoot D.h
    Finite (S[X] ⧸ (J ⊔ Ideal.span {Q_P})) ∧
      Nat.card (S[X] ⧸ (J ⊔ Ideal.span {Q_P})) ∣ p ^ (D.f * ((p - 2) * p ^ (r - 1))) := by
  intro S
  have : Nontrivial S := ⟨⟨(0 : S), (1 : S), fun h => zero_ne_one (by
    have h' := congrArg D.π h; rwa [map_zero, map_one] at h')⟩⟩
  let Φ : S[X] := ∑ j ∈ Finset.range p, X ^ (j * p ^ (r - 1))
  let R := S[X] ⧸ Ideal.span {Φ}
  let mkR : S[X] →+* R := Ideal.Quotient.mk _
  let fR : S →+* R := mkR.comp C
  have hpM_R : (p : R) ^ M = 0 := by
    have h1 : (p : R) = fR (p : S) := by rw [map_natCast]
    rw [h1, ← map_pow, D.hpM_zero, map_zero]
  let t : R := mkR X
  let U : R := t ^ (p ^ (r - 1))
  have hU_rel : ∑ j ∈ Finset.range p, U ^ j = 0 := by
    have h0 : mkR Φ = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span rfl)
    dsimp [Φ] at h0
    rw [map_sum] at h0
    rw [← h0]
    refine Finset.sum_congr rfl fun j _ => ?_
    dsimp [U, t]
    rw [map_pow, ← pow_mul, mul_comm]
  -- Hockey-stick in R: (U - 1) ^ (p - 1) = p * u_0 with u_0 a unit in R, and (U - 1) ^ ((p - 1) * M) = 0
  have hU_pow : ∃ u0 : R, IsUnit u0 ∧ (U - 1) ^ (p - 1) = (p : R) * u0 ∧
      (U - 1) ^ ((p - 1) * M) = 0 := by
    have hhs := geom_sum_eq_choose_sub_one U p
    rw [hU_rel] at hhs
    have hsplit : ∑ j ∈ Finset.range p, (Nat.choose p (j + 1) : R) * (U - 1) ^ j =
        (p : R) + (p : R) * ((U - 1) * ∑ j ∈ Finset.range (p - 2),
          ((Nat.choose p (j + 2) / p : ℕ) : R) * (U - 1) ^ j) + (U - 1) ^ (p - 1) := by
      have hp_eq : p = (p - 1) + 1 := by omega
      have hp1_eq : p - 1 = (p - 2) + 1 := by omega
      rw [show Finset.range p = Finset.range ((p - 1) + 1) by rw [← hp_eq], Finset.sum_range_succ,
        show Finset.range (p - 1) = Finset.range ((p - 2) + 1) by rw [← hp1_eq],
        Finset.sum_range_succ']
      simp only [Nat.zero_add, Nat.choose_one_right, pow_zero, mul_one,
        show p - 1 + 1 = p by omega, Nat.choose_self, Nat.cast_one, one_mul]
      rw [Finset.mul_sum, Finset.mul_sum]
      have hmid : ∑ k ∈ Finset.range (p - 2), (Nat.choose p (k + 1 + 1) : R) * (U - 1) ^ (k + 1) =
          ∑ k ∈ Finset.range (p - 2),
            (p : R) * ((U - 1) * (((Nat.choose p (k + 2) / p : ℕ) : R) * (U - 1) ^ k)) := by
        refine Finset.sum_congr rfl fun k hk => ?_
        rw [Finset.mem_range] at hk
        have hdvd : p ∣ Nat.choose p (k + 2) := hp.dvd_choose_self (by omega) (by omega)
        have hch : (Nat.choose p (k + 2) : R) = (p : R) * ((Nat.choose p (k + 2) / p : ℕ) : R) := by
          rw [← Nat.cast_mul, Nat.mul_div_cancel' hdvd]
        rw [show k + 1 + 1 = k + 2 by omega, hch, pow_succ']
        ring
      rw [hmid]; ring
    rw [hsplit] at hhs
    let inner : R := ∑ j ∈ Finset.range (p - 2), ((Nat.choose p (j + 2) / p : ℕ) : R) * (U - 1) ^ j
    have hpow_eq : (U - 1) ^ (p - 1) = (p : R) * (-(1 + (U - 1) * inner)) := by
      dsimp [inner]; linear_combination -hhs
    have hnil : (U - 1) ^ ((p - 1) * M) = 0 := by
      rw [pow_mul, hpow_eq, mul_pow, hpM_R, zero_mul]
    have hu0 : IsUnit (-(1 + (U - 1) * inner)) :=
      (isUnit_of_one_sub_nilpotent hnil ⟨-inner, by ring⟩).neg
    exact ⟨-(1 + (U - 1) * inner), hu0, hpow_eq, hnil⟩
  rcases hU_pow with ⟨u0, hu0, hU_pow_eq, hU_nil⟩
  -- Lifted mod-p polynomial factorization and Bezout identity in S[Y]
  let g_S : S[X] := ∑ j ∈ Finset.Ico 1 p, C (((Nat.choose p j / p : ℕ) : S) * α ^ j) * (X ^ j - 1)
  let Φ_S : S[X] := ∑ j ∈ Finset.range p, X ^ j
  obtain ⟨d, W_S, A_S, B_S, E1, E2, hd_le_p2, hE1, hE2⟩ :=
    lift_mod_p_factorization hp hp5 D hα_ne
  -- Substitute Y := X ^ (p ^ (r - 1)) in S[X] and pass to R
  let subU : S[X] →+* S[X] := Polynomial.eval₂RingHom C (X ^ (p ^ (r - 1)))
  have hsubU_C : ∀ s : S, subU (C s) = C s := fun s => Polynomial.eval₂_C C (X ^ (p ^ (r - 1)))
  have hsubU_X : subU X = X ^ (p ^ (r - 1)) := Polynomial.eval₂_X C (X ^ (p ^ (r - 1)))
  have hsubU_Φ : subU Φ_S = Φ := by
    dsimp [Φ_S, Φ]
    rw [map_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [map_pow, hsubU_X, ← pow_mul, mul_comm]
  have hsubU_gS_R : mkR (subU g_S) =
      ∑ j ∈ Finset.Ico 1 p, fR (((Nat.choose p j / p : ℕ) : S) * α ^ j) * (U ^ j - 1) := by
    dsimp [g_S]
    rw [map_sum, map_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [map_mul, map_mul, map_sub, map_sub, map_pow, map_pow, map_one, map_one,
      hsubU_C, hsubU_X]
    rfl
  have hsubU_XR : mkR (subU X) = U := by
    rw [hsubU_X, map_pow]
  have hΦ0 : mkR (subU Φ_S) = 0 := by
    rw [hsubU_Φ]; exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span rfl)
  have hCp : mkR (subU (C (p : S))) = (p : R) := by
    rw [hsubU_C]; exact map_natCast fR p
  have hE1' : g_S - C (α ^ (p - 1)) * Φ_S - (X - 1) ^ d * W_S = C (p : S) * E1 := hE1
  have hE2' : A_S * W_S + B_S * Φ_S - 1 = C (p : S) * E2 := hE2
  have hE1_R : mkR (subU g_S) = (U - 1) ^ d * mkR (subU W_S) + (p : R) * mkR (subU E1) := by
    have h1 := congrArg (fun P => mkR (subU P)) hE1'
    simp only [map_sub, map_mul, map_pow, map_one, hΦ0, mul_zero, sub_zero, hsubU_XR, hCp] at h1
    linear_combination h1
  have hE2_R : mkR (subU A_S) * mkR (subU W_S) = 1 + (p : R) * mkR (subU E2) := by
    have h1 := congrArg (fun P => mkR (subU P)) hE2'
    simp only [map_sub, map_add, map_mul, map_one, hΦ0, mul_zero, add_zero, hCp] at h1
    linear_combination h1
  -- Express mkR Q_P = fR u_coeff * (U - 1)^d * mkR (subU W_S) + p * C4
  let C4 : R := fR u_coeff * mkR (subU E1) + C3
  have hQ_P_eq : mkR Q_P = fR u_coeff * (U - 1) ^ d * mkR (subU W_S) + (p : R) * C4 := by
    have h0 : mkR Q_P = fR u_coeff * mkR (subU g_S) + (p : R) * C3 := by
      rw [hsubU_gS_R]; exact hQ_P
    rw [h0, hE1_R]
    dsimp [C4]; ring
  let K := J ⊔ Ideal.span {Q_P}
  have hΦK : Ideal.span {Φ} ≤ K :=
    (Ideal.span_singleton_le_iff_mem K).mpr (Ideal.mem_sup_left hΦJ)
  -- Step 1: Multiply Q_P by u_coeff⁻¹ * subU A_S * (U - 1)^(p - 1 - d) to get C p ∈ K!
  have hu_unit : IsUnit u_coeff := isUnit_of_map_ne_zero D.hpM_zero D.hπ_ker D.hπ_surj hu_ne
  rcases hu_unit.exists_right_inv with ⟨u_inv, hu_inv⟩
  let e : ℕ := p - 1 - d
  have he_pos : 1 ≤ e := by omega
  have hde : d + e = p - 1 := by omega
  let mult_R : R := fR u_inv * mkR (subU A_S) * (U - 1) ^ e
  let unit_R : R := u0 * (1 + (p : R) * mkR (subU E2)) +
      (U - 1) ^ e * (fR u_inv * mkR (subU A_S) * C4)
  have hmul_p : mkR Q_P * mult_R = (p : R) * unit_R := by
    rw [hQ_P_eq]
    dsimp [mult_R, unit_R]
    have huu : fR u_coeff * fR u_inv = 1 := by rw [← map_mul, hu_inv, map_one]
    have hpow_de : (U - 1) ^ d * (U - 1) ^ e = (p : R) * u0 := by rw [← pow_add, hde, hU_pow_eq]
    have hstep : fR u_coeff * (U - 1) ^ d * mkR (subU W_S) * (fR u_inv * mkR (subU A_S) * (U - 1) ^ e) =
        (fR u_coeff * fR u_inv) * ((U - 1) ^ d * (U - 1) ^ e) * (mkR (subU A_S) * mkR (subU W_S)) := by
      ring
    rw [add_mul, hstep, huu, one_mul, hpow_de, hE2_R]
    ring
  have hunit_R : IsUnit unit_R := by
    have h1 : IsUnit (u0 * (1 + (p : R) * mkR (subU E2))) :=
      hu0.mul (isUnit_of_one_sub_dvd hpM_R ⟨-mkR (subU E2), by ring⟩)
    rcases h1.exists_right_inv with ⟨v1, hv1⟩
    have hdvd_nil : (U - 1) ∣ 1 - unit_R * v1 := by
      have he_split : (U - 1) ^ e = (U - 1) * (U - 1) ^ (e - 1) := by
        rw [← pow_succ', Nat.sub_add_cancel he_pos]
      refine ⟨-((U - 1) ^ (e - 1) * (fR u_inv * mkR (subU A_S) * C4) * v1), ?_⟩
      dsimp [unit_R]
      rw [he_split]
      linear_combination -hv1
    exact isUnit_of_mul_isUnit_left (isUnit_of_one_sub_nilpotent hU_nil hdvd_nil)
  rcases hunit_R.exists_right_inv with ⟨uR_inv, huR_inv⟩
  obtain ⟨M_P, hM_P⟩ := Ideal.Quotient.mk_surjective (mult_R * uR_inv)
  have hpK : C (p : S) ∈ K := by
    have hdiff : Q_P * M_P - C (p : S) ∈ Ideal.span {Φ} := by
      rw [← Ideal.Quotient.eq_zero_iff_mem, map_sub, map_mul, hM_P]
      have hCp : mkR (C (p : S)) = (p : R) := map_natCast fR p
      rw [hCp, ← mul_assoc, hmul_p, mul_assoc, huR_inv, mul_one, sub_self]
    have h1 : C (p : S) = Q_P * M_P - (Q_P * M_P - C (p : S)) := by ring
    rw [h1]
    exact Ideal.sub_mem K (Ideal.mul_mem_right _ K (Ideal.mem_sup_right (Ideal.subset_span rfl)))
      (hΦK hdiff)
  -- Step 2: Construct Q' = C u_coeff * (X^(p^(r-1)) - 1)^d ∈ K and apply card_poly_quot_mod_p_of_monic!
  let Q' : S[X] := C u_coeff * (X ^ (p ^ (r - 1)) - 1) ^ d
  have hQ'K : Q' ∈ K := by
    let rem_R : R := fR u_coeff * (U - 1) ^ d * mkR (subU E2) + mkR (subU A_S) * C4
    obtain ⟨Rem_P, hRem_P⟩ := Ideal.Quotient.mk_surjective rem_R
    have hdiff : subU A_S * Q_P - C (p : S) * Rem_P - Q' ∈ Ideal.span {Φ} := by
      rw [← Ideal.Quotient.eq_zero_iff_mem, map_sub, map_sub, map_mul, map_mul, hRem_P]
      have hCp : mkR (C (p : S)) = (p : R) := map_natCast fR p
      have hQ'R : mkR Q' = fR u_coeff * (U - 1) ^ d := by
        dsimp [Q', U, t]; simp only [map_mul, map_pow, map_sub, map_one]; rfl
      rw [hCp, hQ'R, hQ_P_eq]
      dsimp [rem_R]
      have h1 : mkR (subU A_S) * (fR u_coeff * (U - 1) ^ d * mkR (subU W_S)) =
          fR u_coeff * (U - 1) ^ d * (mkR (subU A_S) * mkR (subU W_S)) := by ring
      rw [mul_add, h1, hE2_R]
      ring
    have h1 : Q' = subU A_S * Q_P - C (p : S) * Rem_P - (subU A_S * Q_P - C (p : S) * Rem_P - Q') := by
      ring
    rw [h1]
    exact Ideal.sub_mem K
      (Ideal.sub_mem K (Ideal.mul_mem_left K _ (Ideal.mem_sup_right (Ideal.subset_span rfl)))
        (Ideal.mul_mem_right _ K hpK))
      (hΦK hdiff)
  let ψ : F[X] := (X ^ (p ^ (r - 1)) - 1) ^ d
  have hψ_monic : ψ.Monic := by
    have hpos : 0 < p ^ (r - 1) := pow_pos hp.pos _
    have h1 : (X ^ (p ^ (r - 1)) - 1 : F[X]).Monic := by
      simpa using Polynomial.monic_X_pow_sub_C (1 : F) hpos.ne'
    exact h1.pow d
  have hψ_deg : ψ.natDegree = d * p ^ (r - 1) := by
    have hpos : 0 < p ^ (r - 1) := pow_pos hp.pos _
    have h1 : (X ^ (p ^ (r - 1)) - 1 : F[X]).Monic := by
      simpa using Polynomial.monic_X_pow_sub_C (1 : F) hpos.ne'
    rw [h1.natDegree_pow, show (X ^ (p ^ (r - 1)) - 1 : F[X]).natDegree = p ^ (r - 1) by
      simpa using Polynomial.natDegree_X_pow_sub_C (n := p ^ (r - 1)) (r := (1 : F))]
  have hQ'_map : Q'.map D.π = C (D.π u_coeff) * ψ := by
    dsimp [Q', ψ]
    simp only [Polynomial.map_mul, Polynomial.map_C, Polynomial.map_pow, Polynomial.map_sub,
      Polynomial.map_X, Polynomial.map_one]
  have ⟨hfinK, hdvdK⟩ := card_poly_quot_mod_p_of_monic D hpK hQ'K hu_ne hψ_monic hQ'_map
  rw [hψ_deg] at hdvdK
  exact ⟨hfinK, hdvdK.trans (pow_dvd_pow p (Nat.mul_le_mul_left D.f (Nat.mul_le_mul_right _ hd_le_p2)))⟩

/-- Higher layer (`1 ≤ r ≤ k`, `Φ_r = ∑_{j < p} X ^ (j * p ^ (r - 1))`) bound at `p ≥ 5`. -/
private lemma bound_p_high {p M m k r : ℕ} {F : Type} [Field F] [Finite F] [CharP F p]
    (hp : p.Prime) (hp5 : 5 ≤ p) (hm : 0 < m) (hpm : ¬ p ∣ m) (hr1 : 1 ≤ r) (hrk : r ≤ k)
    (D : UnramifiedData p M m F) {ω : AdjoinRoot D.h} (hωm : ω ^ m = 1) :
    let S := AdjoinRoot D.h
    let N := p ^ k * m
    let I_ω : Ideal S[X] :=
      Ideal.span {X ^ (p ^ k) - 1, (C ω * X + 1) ^ N - 1, (C ω * X - 1) ^ N - 1}
    let Φ : S[X] := ∑ j ∈ Finset.range p, X ^ (j * p ^ (r - 1))
    Finite (S[X] ⧸ (I_ω ⊔ Ideal.span {Φ})) ∧
      Nat.card (S[X] ⧸ (I_ω ⊔ Ideal.span {Φ})) ∣
        p ^ (D.f * ((k - r + 1) * ((p - 1) * p ^ (r - 1)) + (p - 2) * p ^ (r - 1))) := by
  intro S N I_ω Φ
  by_cases hplus_ne : (D.π ω + 1) ^ m ≠ 1
  · have ⟨hfin, hcard⟩ := bound_p_high_unit hp (by omega) hm hr1 hrk D (ω := ω) (sgn := 1)
      (by simpa using hplus_ne) (by simp)
    exact ⟨hfin, by rw [hcard]; exact one_dvd _⟩
  by_cases hminus_ne : (D.π ω + D.π (-1)) ^ m ≠ 1
  · have ⟨hfin, hcard⟩ := bound_p_high_unit hp (by omega) hm hr1 hrk D (ω := ω) (sgn := -1)
      hminus_ne (by simp [sub_eq_add_neg])
    exact ⟨hfin, by rw [hcard]; exact one_dvd _⟩
  push Not at hplus_ne hminus_ne
  have : Nontrivial S := ⟨⟨(0 : S), (1 : S), fun h => zero_ne_one (by
    have h' := congrArg D.π h; rwa [map_zero, map_one] at h')⟩⟩
  have hpF : (p : F) = 0 := CharP.cast_eq_zero F p
  let J := I_ω ⊔ Ideal.span {Φ}
  have hΦJ : Φ ∈ J := Ideal.mem_sup_right (Ideal.subset_span rfl)
  have ⟨hΦ_monic, hΦ_deg⟩ := phi_r_monic_deg (S := S) (p := p) (r := r) (by omega)
  let R := S[X] ⧸ Ideal.span {Φ}
  let mkR : S[X] →+* R := Ideal.Quotient.mk _
  let fR : S →+* R := mkR.comp C
  have hpM_R : (p : R) ^ M = 0 := by
    have h1 : (p : R) = fR (p : S) := by rw [map_natCast]
    rw [h1, ← map_pow, D.hpM_zero, map_zero]
  let t : R := mkR X
  let U : R := t ^ (p ^ (r - 1))
  have hU_rel : ∑ j ∈ Finset.range p, U ^ j = 0 := by
    have h0 : mkR Φ = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span rfl)
    dsimp [Φ] at h0
    rw [map_sum] at h0
    rw [← h0]
    refine Finset.sum_congr rfl fun j _ => ?_
    dsimp [U, t]
    rw [map_pow, ← pow_mul, mul_comm]
  have hUp : U ^ p = 1 := by
    have h1 := geom_sum_mul U p
    rw [hU_rel, zero_mul] at h1
    exact sub_eq_zero.mp h1.symm
  have hω0 : D.π ω ≠ 0 := by
    intro hz
    have := congrArg D.π hωm
    rw [map_pow, hz, zero_pow hm.ne', map_one] at this
    exact zero_ne_one this
  have hωp1 : D.π ω + 1 ≠ 0 := by
    intro hz
    rw [hz, zero_pow hm.ne'] at hplus_ne
    exact zero_ne_one hplus_ne
  -- Compute (fR ω * t + 1) ^ (p ^ r * m) - 1 mod p^2 in R
  let α : S := ω ^ (p ^ (r - 1))
  have hα_step : (p : R) ∣ (fR ω * t + 1) ^ (p ^ (r - 1)) - (fR α * U + 1) := by
    have h1 := add_pow_prime_pow_mod_p hp (r - 1) (fR ω * t) 1
    rw [one_pow, mul_pow, ← map_pow] at h1
    exact h1
  rcases hα_step with ⟨B, hB⟩
  have hpow_r1 : (fR ω * t + 1) ^ (p ^ (r - 1)) = fR α * U + 1 + (p : R) * B := by
    linear_combination hB
  -- Helper: for any A, B in a ring, (A + p * B)^p = A^p + p^2 * C1
  have hpow_p_shift : ∀ (A B : R), ∃ C1 : R, (A + (p : R) * B) ^ p = A ^ p + (p : R) ^ 2 * C1 := by
    intro A B
    rcases add_mul_pow_expand A (p : R) B p hp.pos with ⟨q, hq⟩
    refine ⟨A ^ (p - 1) * B + q, ?_⟩
    rw [hq]; ring
  -- Helper: for any X_e in a ring, (X_e + 1)^p = X_e^p + 1 + p * ∑_{j=1}^{p-1} (C(p,j)/p) * X_e^j
  have hbin_p : ∀ {A : Type} [CommRing A] (x : A),
      (x + 1) ^ p = x ^ p + 1 + (p : A) * ∑ j ∈ Finset.Ico 1 p, ((Nat.choose p j / p : ℕ) : A) * x ^ j := by
    intro A _ x
    rw [Finset.mul_sum, Finset.sum_Ico_eq_sum_range]
    have hbin_gen : ∀ n : ℕ, 1 ≤ n →
        (x + 1) ^ n = x ^ n + 1 + ∑ k ∈ Finset.range (n - 1), (Nat.choose n (k + 1) : A) * x ^ (k + 1) := by
      intro n hn
      obtain ⟨q, rfl⟩ := Nat.exists_eq_add_of_le' hn
      rw [add_pow, Finset.sum_range_succ, Finset.sum_range_succ']
      simp only [one_pow, mul_one, pow_zero, Nat.choose_zero_right, Nat.choose_self,
        Nat.cast_one, Nat.add_sub_cancel]
      have hcomm : (∑ k ∈ Finset.range q, x ^ (k + 1) * (Nat.choose (q + 1) (k + 1) : A)) =
          ∑ k ∈ Finset.range q, (Nat.choose (q + 1) (k + 1) : A) * x ^ (k + 1) :=
        Finset.sum_congr rfl fun _ _ => mul_comm _ _
      rw [hcomm]; ring
    rw [hbin_gen p hp.one_le]
    congr 1
    refine Finset.sum_congr rfl fun k hk => ?_
    rw [Finset.mem_range] at hk
    rw [add_comm 1 k]
    have hdvd : p ∣ Nat.choose p (k + 1) := hp.dvd_choose_self (Nat.succ_ne_zero k) (by omega)
    rw [← mul_assoc, ← Nat.cast_mul, Nat.mul_div_cancel' hdvd]
  let c : S := α ^ p + 1
  let W : R := ∑ j ∈ Finset.Ico 1 p, fR (((Nat.choose p j / p : ℕ) : S) * α ^ j) * U ^ j
  have hpow_r : ∃ C1 : R, (fR ω * t + 1) ^ (p ^ r) = fR c + (p : R) * W + (p : R) ^ 2 * C1 := by
    rw [show r = (r - 1) + 1 by omega, pow_succ, pow_mul, hpow_r1]
    rcases hpow_p_shift (fR α * U + 1) B with ⟨C1, hC1⟩
    refine ⟨C1, ?_⟩
    rw [hC1, hbin_p (fR α * U)]
    have htop : (fR α * U) ^ p + 1 = fR c := by
      rw [mul_pow, hUp, mul_one, ← map_pow]; dsimp [c]; rw [map_add, map_one]
    have hW_eq : ∑ j ∈ Finset.Ico 1 p, ((Nat.choose p j / p : ℕ) : R) * (fR α * U) ^ j = W := by
      dsimp [W]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [mul_pow, map_mul, map_natCast, map_pow fR α j, mul_assoc]
    rw [htop, hW_eq]
  rcases hpow_r with ⟨C1, hC1⟩
  have hpow_rm : ∃ C2 : R, (fR ω * t + 1) ^ (p ^ r * m) =
      fR (c ^ m) + (p : R) * fR ((m : S) * c ^ (m - 1)) * W + (p : R) ^ 2 * C2 := by
    rw [pow_mul, hC1]
    have hrew : fR c + (p : R) * W + (p : R) ^ 2 * C1 = fR c + (p : R) * (W + (p : R) * C1) := by ring
    rw [hrew]
    rcases add_mul_pow_expand (fR c) (p : R) (W + (p : R) * C1) m hm with ⟨q, hq⟩
    refine ⟨(m : R) * (fR c) ^ (m - 1) * C1 + q, ?_⟩
    rw [hq]
    have hmR : fR (m : S) = (m : R) := map_natCast fR m
    simp only [map_mul, map_pow, hmR]
    ring
  rcases hpow_rm with ⟨C2, hC2⟩
  -- Use (α + 1)^(p * m) ≡ 1 (mod p^2) to eliminate c^m - 1!
  let W0 : S := ∑ j ∈ Finset.Ico 1 p, ((Nat.choose p j / p : ℕ) : S) * α ^ j
  have hp_αp1m : (p : S) ∣ (α + 1) ^ m - 1 := by
    rw [← D.hπ_ker]
    simp only [map_sub, map_pow, map_add, map_one]
    have hadd := add_pow_prime_pow_mod_p hp (r - 1) (D.π ω) 1
    rw [hpF, zero_dvd_iff, sub_eq_zero, one_pow] at hadd
    dsimp [α]
    rw [map_pow, ← hadd, ← pow_mul, mul_comm, pow_mul, hplus_ne, one_pow, sub_self]
  have hp2_αp1pm : (p : S) ^ 2 ∣ (α + 1) ^ (p * m) - 1 := by
    rw [mul_comm p m, pow_mul]
    have h := pow_prime_pow_sub_one_dvd hp 1 hp_αp1m
    rw [pow_one, add_sub_cancel] at h
    exact h
  have hp2_cm : (p : S) ^ 2 ∣ (c ^ m - 1) + (p : S) * ((m : S) * c ^ (m - 1) * W0) := by
    have hpow_α : (α + 1) ^ p = c + (p : S) * W0 := by dsimp [c, W0]; exact hbin_p α
    rcases add_mul_pow_expand c (p : S) W0 m hm with ⟨q, hq⟩
    have heq : (α + 1) ^ (p * m) - 1 =
        (c ^ m - 1) + (p : S) * ((m : S) * c ^ (m - 1) * W0) + (p : S) ^ 2 * q := by
      rw [pow_mul, hpow_α, hq]; ring
    rcases hp2_αp1pm with ⟨d, hd⟩
    refine ⟨d - q, ?_⟩
    linear_combination hd - heq
  rcases hp2_cm with ⟨d2, hd2⟩
  let u_coeff : S := (m : S) * c ^ (m - 1)
  let C3 : R := fR d2 + C2
  let q_R : R := fR u_coeff *
      (∑ j ∈ Finset.Ico 1 p, fR (((Nat.choose p j / p : ℕ) : S) * α ^ j) * (U ^ j - 1)) +
      (p : R) * C3
  have hz0_eq : (fR ω * t + 1) ^ (p ^ r * m) - 1 = (p : R) * q_R := by
    rw [hC2]
    have hcm_R : fR (c ^ m) - 1 = -(p : R) * fR (u_coeff * W0) + (p : R) ^ 2 * fR d2 := by
      have h1 := congrArg fR hd2
      simp only [map_add, map_sub, map_one, map_mul, map_pow, map_natCast] at h1
      dsimp [u_coeff]
      have hmR : fR (m : S) = (m : R) := map_natCast fR m
      rw [map_mul, map_mul, map_pow, map_pow, hmR]
      linear_combination h1
    have hdiff_W : W - fR W0 =
        ∑ j ∈ Finset.Ico 1 p, fR (((Nat.choose p j / p : ℕ) : S) * α ^ j) * (U ^ j - 1) := by
      dsimp [W, W0]
      rw [map_sum, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun j _ => ?_
      ring
    dsimp [q_R, C3]
    rw [map_mul fR u_coeff W0] at hcm_R
    rw [← hdiff_W]
    linear_combination hcm_R
  -- Lift from p^r * m to N = p^k * m
  obtain ⟨u_lift, hu_lift, hlift⟩ := lift_odd_prime_pow hp (by omega) hpM_R (k - r) ⟨q_R, hz0_eq⟩
  have hN_eq : N = p ^ r * m * p ^ (k - r) := by
    dsimp [N]
    have : p ^ k = p ^ r * p ^ (k - r) := by rw [← pow_add, Nat.add_sub_cancel' hrk]
    rw [this]; ring
  have hgN_R : (fR ω * t + 1) ^ N - 1 = (p : R) ^ (k - r + 1) * (u_lift * q_R) := by
    rw [hN_eq, pow_mul, show (fR ω * t + 1) ^ (p ^ r * m) =
        1 + ((fR ω * t + 1) ^ (p ^ r * m) - 1) by ring, hlift, hz0_eq, pow_succ]
    ring
  obtain ⟨Q_P, hQ_P⟩ := Ideal.Quotient.mk_surjective q_R
  have hprod_mem : C ((p : S) ^ (k - r + 1)) * Q_P ∈ J := by
    rcases hu_lift.exists_right_inv with ⟨u_inv, hu_inv⟩
    obtain ⟨U_P, hU_P⟩ := Ideal.Quotient.mk_surjective u_inv
    have hdiff : ((C ω * X + 1) ^ N - 1) * U_P - C ((p : S) ^ (k - r + 1)) * Q_P ∈ Ideal.span {Φ} := by
      rw [← Ideal.Quotient.eq_zero_iff_mem]
      change ((fR ω * t + 1) ^ N - 1) * mkR U_P - fR ((p : S) ^ (k - r + 1)) * mkR Q_P = 0
      rw [hgN_R, hU_P, hQ_P, map_pow, map_natCast]
      have h1 : (p : R) ^ (k - r + 1) * (u_lift * q_R) * u_inv =
          (p : R) ^ (k - r + 1) * ((u_lift * u_inv) * q_R) := by ring
      rw [h1, hu_inv, one_mul, sub_self]
    have hgp : (C ω * X + 1) ^ N - 1 ∈ J :=
      Ideal.mem_sup_left (Ideal.subset_span (Set.mem_insert_of_mem _ (Set.mem_insert _ _)))
    have h1 : C ((p : S) ^ (k - r + 1)) * Q_P =
        ((C ω * X + 1) ^ N - 1) * U_P -
          (((C ω * X + 1) ^ N - 1) * U_P - C ((p : S) ^ (k - r + 1)) * Q_P) := by ring
    rw [h1]
    exact Ideal.sub_mem J (Ideal.mul_mem_right _ J hgp) (Ideal.mem_sup_right hdiff)
  have hfac1 := card_poly_quot_monic_p_pow D
    (I := J ⊔ Ideal.span ({C ((p : S) ^ (k - r + 1))} : Set S[X])) hΦ_monic
    (Ideal.mem_sup_left hΦJ) (k - r + 1) (Ideal.mem_sup_right (Ideal.subset_span rfl))
  rw [hΦ_deg] at hfac1
  have hα_ne : D.π α ≠ 0 := by dsimp [α]; rw [map_pow]; exact pow_ne_zero _ hω0
  have hu_ne : D.π u_coeff ≠ 0 := by
    dsimp [u_coeff, c]
    have hmF : D.π (m : S) ≠ 0 := by
      rw [map_natCast]; intro h0; exact hpm ((CharP.cast_eq_zero_iff F p m).mp h0)
    have hαp1 : D.π (α ^ p + 1) ≠ 0 := by
      rw [map_add, map_pow, map_one]
      intro h0
      have hadd := add_pow_prime_pow_mod_p hp 1 (D.π α) 1
      rw [pow_one, one_pow, hpF, zero_dvd_iff, sub_eq_zero] at hadd
      have hαm1 : D.π α + 1 = 0 := eq_zero_of_pow_eq_zero (by rw [hadd]; exact h0)
      have hadd2 := add_pow_prime_pow_mod_p hp (r - 1) (D.π ω) 1
      rw [hpF, zero_dvd_iff, sub_eq_zero, one_pow] at hadd2
      have hωp1_0 : (D.π ω + 1) ^ (p ^ (r - 1)) = 0 := by
        rw [hadd2, ← map_pow]; exact hαm1
      exact hωp1 (eq_zero_of_pow_eq_zero hωp1_0)
    rw [map_mul, map_pow]
    exact mul_ne_zero hmF (pow_ne_zero _ hαp1)
  have hfac2 := bound_p_high_qfac hp hp5 D hΦJ hu_ne hα_ne hQ_P
  have : Finite (S[X] ⧸ (J ⊔ Ideal.span {C ((p : S) ^ (k - r + 1))})) := hfac1.1
  have : Finite (S[X] ⧸ (J ⊔ Ideal.span {Q_P})) := hfac2.1
  have ⟨hfinJ, hdvdJ⟩ := card_quotient_dvd_mul J (C ((p : S) ^ (k - r + 1))) Q_P hprod_mem
  refine ⟨hfinJ, hdvdJ.trans ?_⟩
  have hmul := mul_dvd_mul hfac1.2 hfac2.2
  rw [← pow_add, mul_assoc D.f, ← mul_add] at hmul
  exact hmul

/-- Combined `r = 0..k` bound on a single `ω`-factor `X ^ (p ^ k) - 1`, parameterized by
the `r = 0` exponent `e₀` (`k + 1` for regular `ω`, `k + m` for exceptional `ω`). -/
private lemma bound_p_root_with_r0 {p M m k e0 : ℕ} {F : Type} [Field F] [Finite F] [CharP F p]
    (hp : p.Prime) (hp5 : 5 ≤ p) (hm : 0 < m) (hpm : ¬ p ∣ m)
    (D : UnramifiedData p M m F) {ω : AdjoinRoot D.h} (hωm : ω ^ m = 1)
    (hr0 : Finite ((AdjoinRoot D.h)[X] ⧸
        (Ideal.span {X ^ (p ^ k) - 1, (C ω * X + 1) ^ (p ^ k * m) - 1, (C ω * X - 1) ^ (p ^ k * m) - 1} ⊔
          Ideal.span {X - 1})) ∧
      Nat.card ((AdjoinRoot D.h)[X] ⧸
        (Ideal.span {X ^ (p ^ k) - 1, (C ω * X + 1) ^ (p ^ k * m) - 1, (C ω * X - 1) ^ (p ^ k * m) - 1} ⊔
          Ideal.span {X - 1})) ∣ p ^ (D.f * e0)) :
    let S := AdjoinRoot D.h
    let N := p ^ k * m
    let I_ω : Ideal S[X] :=
      Ideal.span {X ^ (p ^ k) - 1, (C ω * X + 1) ^ N - 1, (C ω * X - 1) ^ N - 1}
    Finite (S[X] ⧸ I_ω) ∧ Nat.card (S[X] ⧸ I_ω) ∣ p ^ (D.f * (e0 + (2 * p ^ k - 2 - k))) := by
  intro S N I_ω
  let factors : List S[X] :=
    (X - 1) :: (List.range k).map (fun i => ∑ j ∈ Finset.range p, X ^ (j * p ^ i))
  have hprod_eq : factors.prod = X ^ (p ^ k) - 1 := by
    have hstep : ∀ n : ℕ,
        ((X - 1 : S[X]) :: (List.range n).map (fun i => ∑ j ∈ Finset.range p, X ^ (j * p ^ i))).prod =
        X ^ (p ^ n) - 1 := by
      intro n
      induction n with
      | zero => simp
      | succ n ih =>
        rw [List.range_succ, List.map_append, List.map_singleton, List.prod_cons,
          List.prod_append, List.prod_singleton]
        simp only [List.prod_cons] at ih
        rw [← mul_assoc, ih]
        have hsum : ∑ j ∈ Finset.range p, (X ^ (j * p ^ n) : S[X]) =
            ∑ j ∈ Finset.range p, (X ^ (p ^ n) : S[X]) ^ j := by
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [← pow_mul, mul_comm]
        rw [hsum, mul_comm (X ^ (p ^ n) - 1), geom_sum_mul, ← pow_mul, ← pow_succ]
    exact hstep k
  have hprod_mem : factors.prod ∈ I_ω := by
    rw [hprod_eq]; exact Ideal.subset_span (Set.mem_insert _ _)
  have hfin_all : ∀ P ∈ factors, Finite (S[X] ⧸ (I_ω ⊔ Ideal.span {P})) := by
    intro P hP
    dsimp [factors] at hP
    rcases List.mem_cons.mp hP with rfl | hP
    · exact hr0.1
    · rcases List.mem_map.mp hP with ⟨i, hi, rfl⟩
      rw [List.mem_range] at hi
      have := (bound_p_high (k := k) (r := i + 1) hp hp5 hm hpm (by omega) (by omega) D hωm).1
      simpa using this
  have ⟨hfin_tot, hdvd_tot⟩ := card_quotient_dvd_list_prod I_ω factors hprod_mem hfin_all
  refine ⟨hfin_tot, hdvd_tot.trans ?_⟩
  have hbound_list :
      (factors.map (fun P => Nat.card (S[X] ⧸ (I_ω ⊔ Ideal.span {P})))).prod ∣
      p ^ (D.f * (e0 +
        ((List.range k).map (fun i => (k - (i + 1) + 1) * ((p - 1) * p ^ i) + (p - 2) * p ^ i)).sum)) := by
    dsimp [factors]
    simp only [List.map_cons, List.prod_cons, List.map_map]
    have hd2 : ∀ L : List ℕ, (∀ i ∈ L, i < k) →
        (L.map ((fun P => Nat.card (S[X] ⧸ (I_ω ⊔ Ideal.span {P}))) ∘
          fun i => ∑ j ∈ Finset.range p, X ^ (j * p ^ i))).prod ∣
        p ^ (D.f * (L.map (fun i => (k - (i + 1) + 1) * ((p - 1) * p ^ i) + (p - 2) * p ^ i)).sum) := by
      intro L hL
      induction L with
      | nil => simp
      | cons i rest ih =>
        simp only [List.map_cons, List.prod_cons, List.sum_cons, Function.comp_apply,
          mul_add, pow_add]
        have hi : i < k := hL i (List.mem_cons_self ..)
        have hstep := (bound_p_high (k := k) (r := i + 1) hp hp5 hm hpm (by omega) (by omega) D hωm).2
        exact mul_dvd_mul (by simpa [mul_add, pow_add] using hstep)
          (ih (fun j hj => hL j (List.mem_cons_of_mem i hj)))
    have hd2' := hd2 (List.range k) (fun i hi => List.mem_range.mp hi)
    rw [mul_add, pow_add]
    exact mul_dvd_mul hr0.2 hd2'
  refine hbound_list.trans (pow_dvd_pow p (Nat.mul_le_mul_left D.f ?_))
  -- Exact identity: ∑_{i < n} ((n - i) * (p - 1) * p^i + (p - 2) * p^i) + n + 2 = 2 * p^n
  have hgeom : ∀ n : ℕ, ((List.range n).map (fun i => (p - 1) * p ^ i)).sum + 1 = p ^ n := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      rw [List.range_succ, List.map_append, List.map_singleton, List.sum_append, List.sum_singleton]
      have h1 : p ^ (n + 1) = p ^ n + (p - 1) * p ^ n := by
        calc p ^ (n + 1) = p ^ n * p := pow_succ p n
          _ = p ^ n * ((p - 1) + 1) := by rw [Nat.sub_add_cancel hp.one_le]
          _ = p ^ n + (p - 1) * p ^ n := by ring
      omega
  have hexact : ∀ n : ℕ,
      ((List.range n).map (fun i => (n - (i + 1) + 1) * ((p - 1) * p ^ i) + (p - 2) * p ^ i)).sum +
        n + 2 = 2 * p ^ n := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      rw [List.range_succ, List.map_append, List.map_singleton, List.sum_append, List.sum_singleton]
      have hshift :
          ((List.range n).map (fun i => (n + 1 - (i + 1) + 1) * ((p - 1) * p ^ i) + (p - 2) * p ^ i)).sum =
          ((List.range n).map (fun i => (n - (i + 1) + 1) * ((p - 1) * p ^ i) + (p - 2) * p ^ i)).sum +
          ((List.range n).map (fun i => (p - 1) * p ^ i)).sum := by
        have haux : ∀ L : List ℕ, (∀ i ∈ L, i < n) →
            (L.map (fun i => (n + 1 - (i + 1) + 1) * ((p - 1) * p ^ i) + (p - 2) * p ^ i)).sum =
            (L.map (fun i => (n - (i + 1) + 1) * ((p - 1) * p ^ i) + (p - 2) * p ^ i)).sum +
            (L.map (fun i => (p - 1) * p ^ i)).sum := by
          intro L hL
          induction L with
          | nil => simp
          | cons a as iha =>
            have ha := hL a (List.mem_cons_self ..)
            simp only [List.map_cons, List.sum_cons]
            have hsub : n + 1 - (a + 1) + 1 = (n - (a + 1) + 1) + 1 := by omega
            rw [hsub, add_mul, one_mul, iha (fun b hb => hL b (List.mem_cons_of_mem a hb))]
            ring
        exact haux (List.range n) (fun i hi => List.mem_range.mp hi)
      have hg := hgeom n
      have htail : (n + 1 - (n + 1) + 1) * ((p - 1) * p ^ n) + (p - 2) * p ^ n =
          (2 * p - 3) * p ^ n := by
        have hsub : n + 1 - (n + 1) + 1 = 1 := by omega
        rw [hsub, one_mul, ← add_mul]
        congr 1; omega
      have hpow : 2 * p ^ (n + 1) = 2 * p ^ n + (2 * p - 2) * p ^ n := by
        rw [pow_succ]
        have h2p : 2 * p = 2 + (2 * p - 2) := by omega
        calc 2 * (p ^ n * p) = p ^ n * (2 * p) := by ring
          _ = p ^ n * (2 + (2 * p - 2)) := by rw [← h2p]
          _ = 2 * p ^ n + (2 * p - 2) * p ^ n := by ring
      have hstep_p : (2 * p - 3) * p ^ n + p ^ n = (2 * p - 2) * p ^ n := by
        have : (2 * p - 3) + 1 = 2 * p - 2 := by omega
        calc (2 * p - 3) * p ^ n + p ^ n = ((2 * p - 3) + 1) * p ^ n := by ring
          _ = (2 * p - 2) * p ^ n := by rw [this]
      rw [hshift, htail]
      omega
  have h1 := hexact k
  omega

end OMA.P_arxiv_2607_15741_R1_H2_R1_H2

open Polynomial OMA.S_arxiv_2607_15741 OMA.R_arxiv_2607_15741_R1
  OMA.P_arxiv_2607_15741_R1_H2_R1_H2

theorem OMA.solution : OMA.R_arxiv_2607_15741_R1_H2_R1.H2 := by
  intro N hN _h6 p hp hp5 hpN
  let k : ℕ := N.factorization p
  have hk : 1 ≤ k := hp.factorization_pos_of_dvd hN.ne' hpN
  let m : ℕ := N / p ^ k
  have hpk_dvd : p ^ k ∣ N := Nat.ordProj_dvd N p
  have hN_eq : N = p ^ k * m := (Nat.mul_div_cancel' hpk_dvd).symm
  have hm_pos : 0 < m := by
    by_contra h0
    have hm0 : m = 0 := Nat.eq_zero_of_not_pos h0
    rw [hm0, mul_zero] at hN_eq
    omega
  have hpm : ¬ p ∣ m := by
    have hcop : Nat.Coprime p m := Nat.coprime_ordCompl hp hN.ne'
    exact hp.coprime_iff_not_dvd.mp hcop
  have : Finite (RingAt N) := finite_ringAt hN
  let v : ℕ := (Nat.card (RingAt N)).factorization p
  let M : ℕ := v + 3
  have hM3 : 3 ≤ M := by omega
  have hv_le_Q0 : v ≤
      (Nat.card ((ZMod (p ^ M))[X] ⧸
        Ideal.span ({X ^ N - 1, (X + 1) ^ N - 1, (X - 1) ^ N - 1} : Set (ZMod (p ^ M))[X]))).factorization p := by
    rw [← card_ringAt_quot_p_pow_eq N p M]
    exact factorization_eq_of_quotient_p_pow hp (by omega : v ≤ M)
  obtain ⟨F, _, _, _, ⟨D⟩⟩ := exists_unramifiedData hp (by omega : 1 ≤ M) hm_pos hpm
  let S := AdjoinRoot D.h
  let I_S : Ideal S[X] := Ideal.span {X ^ N - 1, (X + 1) ^ N - 1, (X - 1) ^ N - 1}
  let Q0 := (ZMod (p ^ M))[X] ⧸
    Ideal.span ({X ^ N - 1, (X + 1) ^ N - 1, (X - 1) ^ N - 1} : Set (ZMod (p ^ M))[X])
  have hcard_base : Nat.card (S[X] ⧸ I_S) = (Nat.card Q0) ^ D.f := by
    simpa [S, I_S, Q0, D.hh_deg] using card_base_change_adjoinRoot D.hh_monic N
  -- Find b with p^k * b ≡ 1 [MOD m]
  have hcop_pk_m : Nat.Coprime (p ^ k) m :=
    (hp.coprime_iff_not_dvd.mpr hpm).pow_left k
  obtain ⟨b, hb⟩ : ∃ b : ℕ, (p ^ k * b) % m = 1 % m := by
    by_cases hm1 : m = 1
    · exact ⟨1, by rw [hm1]; simp [Nat.mod_one]⟩
    · have : NeZero m := ⟨hm_pos.ne'⟩
      have : Fact (1 < m) := ⟨by omega⟩
      let u : (ZMod m)ˣ := ZMod.unitOfCoprime (p ^ k) hcop_pk_m
      refine ⟨(u⁻¹ : (ZMod m)ˣ).val.val, ?_⟩
      have h1 : ((p ^ k * (u⁻¹ : (ZMod m)ˣ).val.val : ℕ) : ZMod m) = (1 : ZMod m) := by
        rw [Nat.cast_mul, ZMod.natCast_zmod_val]
        exact u.mul_inv
      have h2 := congrArg ZMod.val h1
      rw [ZMod.val_natCast, ZMod.val_one] at h2
      rw [h2, Nat.mod_eq_of_lt (by omega)]
  have hpow_b : ∀ ω ∈ D.roots, (ω ^ b) ^ (p ^ k) = ω ∧ (ω ^ b) ^ m = 1 ∧ D.σ (ω ^ b) = (ω ^ b) ^ p := by
    intro ω hω
    have ⟨hωm, hωσ⟩ := D.hroots_mem ω hω
    refine ⟨?_, ?_, ?_⟩
    · rw [← pow_mul, mul_comm b (p ^ k)]
      by_cases hm1 : m = 1
      · have hω1 : ω = 1 := by
          calc ω = ω ^ 1 := (pow_one ω).symm
            _ = ω ^ m := congrArg (ω ^ ·) hm1.symm
            _ = 1 := hωm
        rw [hω1, one_pow]
      · have hmod1 : 1 % m = 1 := Nat.mod_eq_of_lt (by omega)
        rw [hmod1] at hb
        have heq : p ^ k * b = m * ((p ^ k * b) / m) + 1 := by
          rw [← hb]; exact (Nat.div_add_mod (p ^ k * b) m).symm
        calc ω ^ (p ^ k * b) = ω ^ (m * ((p ^ k * b) / m) + 1) := congrArg (ω ^ ·) heq
          _ = ω ^ (m * ((p ^ k * b) / m)) * ω := pow_succ ω _
          _ = (ω ^ m) ^ ((p ^ k * b) / m) * ω := by rw [pow_mul]
          _ = ω := by rw [hωm, one_pow, one_mul]
    · rw [← pow_mul, mul_comm b m, pow_mul, hωm, one_pow]
    · rw [map_pow, hωσ, ← pow_mul, mul_comm p b, pow_mul]
  -- Split X^N - 1 = ∏_{ω ∈ D.roots} (X^(p^k) - C ((ω^b)^(p^k)))
  let polyList : List S[X] := D.roots.map (fun ω => X ^ (p ^ k) - C ((ω ^ b) ^ (p ^ k)))
  have hpolyList_prod : polyList.prod = X ^ N - 1 := by
    have hcomp := congrArg (Polynomial.eval₂RingHom C (X ^ (p ^ k))) D.hroots_prod
    have hL : Polynomial.eval₂RingHom C (X ^ (p ^ k)) ((D.roots.map (fun ω => X - C ω)).prod) =
        polyList.prod := by
      rw [map_list_prod, List.map_map]
      dsimp [polyList]
      congr 1
      refine List.map_congr_left fun ω hω => ?_
      change Polynomial.eval₂ C (X ^ (p ^ k)) (X - C ω) = X ^ (p ^ k) - C ((ω ^ b) ^ (p ^ k))
      rw [Polynomial.eval₂_sub, Polynomial.eval₂_X, Polynomial.eval₂_C, (hpow_b ω hω).1]
    have hR : Polynomial.eval₂RingHom C (X ^ (p ^ k)) (X ^ m - 1 : S[X]) = X ^ N - 1 := by
      rw [map_sub, map_pow, map_one, Polynomial.coe_eval₂RingHom, Polynomial.eval₂_X,
        ← pow_mul, ← hN_eq]
    rw [hL, hR] at hcomp
    exact hcomp
  have hpolyList_mem : polyList.prod ∈ I_S := by
    rw [hpolyList_prod]; exact Ideal.subset_span (Set.mem_insert _ _)
  -- Per-root exponent function: e0(ω) = k + m if H_F(π(ω^b)) = 0, else k + 1
  let H_F : F[X] := fermatQuotPoly p F
  classical
  let expAt : S → ℕ := fun ω =>
    (if H_F.eval (D.π (ω ^ b)) = 0 then k + m else k + 1) + (2 * p ^ k - 2 - k)
  have hfactor_bound : ∀ ω ∈ D.roots,
      Finite (S[X] ⧸ (I_S ⊔ Ideal.span {X ^ (p ^ k) - C ((ω ^ b) ^ (p ^ k))})) ∧
      Nat.card (S[X] ⧸ (I_S ⊔ Ideal.span {X ^ (p ^ k) - C ((ω ^ b) ^ (p ^ k))})) ∣
        p ^ (D.f * expAt ω) := by
    intro ω hω
    let ω' := ω ^ b
    have ⟨_, hω'm, hω'σ⟩ := hpow_b ω hω
    have hω'_mem : ω' ∈ D.roots := mem_roots_of_pow_eq_one hm_pos hpm D hω'm
    have hω'_unit : IsUnit ω' :=
      isUnit_iff_exists_inv.mpr ⟨ω' ^ (m - 1), by rw [← pow_succ', Nat.sub_add_cancel hm_pos, hω'm]⟩
    have hsup_eq : I_S ⊔ Ideal.span {X ^ (p ^ k) - C (ω' ^ (p ^ k))} =
        Ideal.span {X ^ (p ^ k) - C (ω' ^ (p ^ k)), (X + 1) ^ N - 1, (X - 1) ^ N - 1} := by
      apply le_antisymm
      · refine sup_le ?_ (Ideal.span_mono (by intro x hx; simp at hx; subst hx; simp))
        refine Ideal.span_le.mpr ?_
        rintro f (rfl | rfl | rfl)
        · have h1 : (X ^ (p ^ k) - C (ω' ^ (p ^ k)) : S[X]) ∣
              (X ^ (p ^ k)) ^ m - (C (ω' ^ (p ^ k))) ^ m := sub_dvd_pow_sub_pow _ _ m
          have hpow1 : (X ^ (p ^ k) : S[X]) ^ m = X ^ N := by rw [← pow_mul, ← hN_eq]
          have hpow2 : (C (ω' ^ (p ^ k)) : S[X]) ^ m = 1 := by
            rw [← map_pow, ← pow_mul, mul_comm (p ^ k) m, pow_mul, hω'm, one_pow, map_one]
          rw [hpow1, hpow2] at h1
          rcases h1 with ⟨q, hq⟩
          rw [hq]
          exact Ideal.mul_mem_right q _ (Ideal.subset_span (Set.mem_insert _ _))
        · exact Ideal.subset_span (Set.mem_insert_of_mem _ (Set.mem_insert _ _))
        · exact Ideal.subset_span (Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ (Set.mem_singleton _)))
      · refine Ideal.span_le.mpr ?_
        rintro f (rfl | rfl | rfl)
        · exact Ideal.mem_sup_right (Ideal.subset_span rfl)
        · exact Ideal.mem_sup_left (Ideal.subset_span (Set.mem_insert_of_mem _ (Set.mem_insert _ _)))
        · exact Ideal.mem_sup_left (Ideal.subset_span (Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ (Set.mem_singleton _))))
    rw [hsup_eq]
    have ⟨hfin_tr, hcard_tr⟩ := card_change_var_omega hω'_unit (p ^ k) N
    rw [hcard_tr]
    dsimp [expAt]
    by_cases hH0 : H_F.eval (D.π ω') = 0
    · rw [if_pos hH0]
      have hr0 := bound_p_zero_exceptional (k := k) hp hp5 hm_pos hpm D hω'_mem
      have hb := bound_p_root_with_r0 (k := k) hp hp5 hm_pos hpm D hω'm hr0
      rw [← hN_eq] at hb
      exact ⟨hfin_tr hb.1, hb.2⟩
    · rw [if_neg hH0]
      have hr0 := bound_p_zero_regular (k := k) hp (by omega) hM3 hm_pos hpm D hω'σ hH0
      have hb := bound_p_root_with_r0 (k := k) hp hp5 hm_pos hpm D hω'm hr0
      rw [← hN_eq] at hb
      exact ⟨hfin_tr hb.1, hb.2⟩
  have hfin_all : ∀ P ∈ polyList, Finite (S[X] ⧸ (I_S ⊔ Ideal.span {P})) := by
    intro P hP
    rcases List.mem_map.mp hP with ⟨ω, hω, rfl⟩
    exact (hfactor_bound ω hω).1
  have ⟨hfin_IS, hdvd_IS⟩ := card_quotient_dvd_list_prod I_S polyList hpolyList_mem hfin_all
  -- Count exceptions: at most p - 1 elements ω ∈ D.roots satisfy H_F(π(ω^b)) = 0
  let excList : List S := D.roots.filter (fun ω => H_F.eval (D.π (ω ^ b)) = 0)
  have hexc_le : excList.length ≤ p - 1 := by
    have ⟨hHF_ne, hHF_deg⟩ := fermatQuotPoly_ne_zero_and_deg (F := F) hp
    -- Map ω ↦ D.π (ω ^ b) is injective on D.roots (since (π (ω^b))^(p^k) = π ω!)
    have hmap_nodup : (excList.map (fun ω => D.π (ω ^ b))).Nodup := by
      have hsub_nd : (D.roots.map (fun ω => D.π (ω ^ b))).Nodup := by
        have hcomp : (D.roots.map (fun ω => D.π (ω ^ b))).map (· ^ (p ^ k)) = D.roots.map D.π := by
          rw [List.map_map]
          refine List.map_congr_left fun ω hω => ?_
          change (D.π (ω ^ b)) ^ (p ^ k) = D.π ω
          rw [← map_pow, (hpow_b ω hω).1]
        exact List.Nodup.of_map (· ^ (p ^ k)) (hcomp.symm ▸ D.hroots_nodup)
      have hsub_list : excList.Sublist D.roots := List.filter_sublist
      exact hsub_nd.sublist (hsub_list.map _)
    have hsub_roots : ((excList.map (fun ω => D.π (ω ^ b))) : Multiset F) ≤ H_F.roots := by
      rw [Multiset.le_iff_subset (Multiset.coe_nodup.mpr hmap_nodup)]
      intro y hy
      rw [Multiset.mem_coe, List.mem_map] at hy
      rcases hy with ⟨ω, hω, rfl⟩
      have hfilt := List.mem_filter.mp hω
      rw [Polynomial.mem_roots hHF_ne, Polynomial.IsRoot.def]
      exact of_decide_eq_true hfilt.2
    calc excList.length
        = (excList.map (fun ω => D.π (ω ^ b))).length := (List.length_map _).symm
      _ = ((excList.map (fun ω => D.π (ω ^ b))) : Multiset F).card := (Multiset.coe_card _).symm
      _ ≤ H_F.roots.card := Multiset.card_le_card hsub_roots
      _ ≤ H_F.natDegree := Polynomial.card_roots' H_F
      _ ≤ p - 1 := hHF_deg
  -- Sum expAt over D.roots
  have hsum_bound : (D.roots.map expAt).sum ≤ (k + 2) * N := by
    have hsplit_sum : ∀ L : List S,
        (L.map expAt).sum ≤
          L.length * (k + 1 + (2 * p ^ k - 2 - k)) +
            (L.filter (fun ω => H_F.eval (D.π (ω ^ b)) = 0)).length * m := by
      intro L
      induction L with
      | nil => simp
      | cons ω rest ih =>
        simp only [List.map_cons, List.sum_cons, List.length_cons, List.filter_cons]
        dsimp [expAt]
        by_cases hH0 : H_F.eval (D.π (ω ^ b)) = 0
        · rw [if_pos hH0, if_pos (decide_eq_true hH0), List.length_cons]
          have h1 : (rest.length + 1) * (k + 1 + (2 * p ^ k - 2 - k)) +
              ((rest.filter (fun ω => decide (H_F.eval (D.π (ω ^ b)) = 0))).length + 1) * m =
              (rest.length * (k + 1 + (2 * p ^ k - 2 - k)) +
                (rest.filter (fun ω => decide (H_F.eval (D.π (ω ^ b)) = 0))).length * m) +
              (k + 1 + (2 * p ^ k - 2 - k) + m) := by ring
          change k + m + (2 * p ^ k - 2 - k) + (rest.map expAt).sum ≤ _
          rw [h1]
          omega
        · rw [if_neg hH0, if_neg (by simpa using hH0)]
          have h1 : (rest.length + 1) * (k + 1 + (2 * p ^ k - 2 - k)) =
              rest.length * (k + 1 + (2 * p ^ k - 2 - k)) + (k + 1 + (2 * p ^ k - 2 - k)) := by ring
          change k + 1 + (2 * p ^ k - 2 - k) + (rest.map expAt).sum ≤ _
          rw [h1]
          omega
    have h1 := hsplit_sum D.roots
    rw [D.hroots_len] at h1
    have hpk_ge : p ≤ p ^ k := by
      calc p = p ^ 1 := (pow_one p).symm
        _ ≤ p ^ k := Nat.pow_le_pow_right hp.pos hk
    have h2pk_ge : k + 2 ≤ 2 * p ^ k := by
      have hk_le : k ≤ p ^ k := le_of_lt (Nat.lt_pow_self hp.one_lt)
      omega
    have h3pk_le : (2 * p ^ k - 1 + (p - 1)) ≤ (k + 2) * p ^ k := by
      have h3 : 3 * p ^ k ≤ (k + 2) * p ^ k := Nat.mul_le_mul_right _ (by omega)
      omega
    have hstep1 : k + 1 + (2 * p ^ k - 2 - k) = 2 * p ^ k - 1 := by omega
    rw [hstep1] at h1
    have hstep2 : m * (2 * p ^ k - 1) + excList.length * m ≤ m * (2 * p ^ k - 1) + (p - 1) * m :=
      Nat.add_le_add_left (Nat.mul_le_mul_right m hexc_le) _
    have hstep3 : m * (2 * p ^ k - 1) + (p - 1) * m = (2 * p ^ k - 1 + (p - 1)) * m := by ring
    have hstep4 : (2 * p ^ k - 1 + (p - 1)) * m ≤ (k + 2) * p ^ k * m :=
      Nat.mul_le_mul_right m h3pk_le
    rw [hN_eq]
    calc (D.roots.map expAt).sum
        ≤ m * (2 * p ^ k - 1) + excList.length * m := h1
      _ ≤ m * (2 * p ^ k - 1) + (p - 1) * m := hstep2
      _ = (2 * p ^ k - 1 + (p - 1)) * m := hstep3
      _ ≤ (k + 2) * p ^ k * m := hstep4
      _ = (k + 2) * (p ^ k * m) := by ring
  -- Product bound over D.roots
  have hprod_bound :
      (polyList.map (fun P => Nat.card (S[X] ⧸ (I_S ⊔ Ideal.span {P})))).prod ∣
      p ^ (D.f * (D.roots.map expAt).sum) := by
    have haux : ∀ L : List S, (∀ ω ∈ L, ω ∈ D.roots) →
        (L.map (fun ω => Nat.card (S[X] ⧸ (I_S ⊔ Ideal.span {X ^ (p ^ k) - C ((ω ^ b) ^ (p ^ k))})))).prod ∣
        p ^ (D.f * (L.map expAt).sum) := by
      intro L hL
      induction L with
      | nil => simp
      | cons ω rest ih =>
        simp only [List.map_cons, List.prod_cons, List.sum_cons, mul_add, pow_add]
        exact mul_dvd_mul (hfactor_bound ω (hL ω (List.mem_cons_self ..))).2
          (ih (fun x hx => hL x (List.mem_cons_of_mem ω hx)))
    dsimp [polyList]
    rw [List.map_map]
    exact haux D.roots (fun _ h => h)
  have hdvd_final : (Nat.card Q0) ^ D.f ∣ p ^ (D.f * ((k + 2) * N)) := by
    rw [← hcard_base]
    exact (hdvd_IS.trans hprod_bound).trans (pow_dvd_pow p (Nat.mul_le_mul_left D.f hsum_bound))
  have hQ0_pos : 0 < Nat.card Q0 := by
    have : 0 < Nat.card (S[X] ⧸ I_S) := Nat.card_pos
    rw [hcard_base] at this
    exact Nat.pos_of_ne_zero fun h0 => by rw [h0, zero_pow D.hf_pos.ne'] at this; omega
  have hfac_le : ((Nat.card Q0) ^ D.f).factorization p ≤ (p ^ (D.f * ((k + 2) * N))).factorization p :=
    (Nat.factorization_le_iff_dvd (pow_ne_zero _ hQ0_pos.ne')
      (pow_ne_zero _ hp.ne_zero)).mpr hdvd_final p
  rw [Nat.factorization_pow, Finsupp.smul_apply, smul_eq_mul,
    hp.factorization_pow, Finsupp.single_eq_same] at hfac_le
  have hQ0_fac : (Nat.card Q0).factorization p ≤ (k + 2) * N :=
    Nat.le_of_mul_le_mul_left hfac_le D.hf_pos
  exact hv_le_Q0.trans hQ0_fac
