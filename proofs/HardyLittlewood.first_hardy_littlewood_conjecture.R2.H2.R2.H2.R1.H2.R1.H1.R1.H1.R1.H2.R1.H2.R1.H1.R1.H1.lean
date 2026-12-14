import OMAReductions.R_HardyLittlewood_first_hardy_littlewood_conjecture_R2_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/73068c3e5a1b4e7dc377614d2ad1e857f5e828a0/proofs/HardyLittlewood.first_hardy_littlewood_conjecture.R2.H2.R2.H2.R1.H2.R1.H1.R1.H1.R1.H2.R1.H2.R1.H1.lean (author @vailKAKO)
-- The parent proof is copied below without its final theorem; lemmas the step does not use are left out.
-- `stepWeights` at the end reruns its `uniformWeights` argument for the kernel 2^omega(d)/d.

/-!
# Bounded Selberg sieve weights for a pair of distinct shifts

Registered hypothesis H1 of the reduction by @hoodbroskillson (PR #101954).
The weights and diagonalization follow Heath-Brown, *Lectures on sieves*, §2,
formula (2.3) and Lemma 2.2; §3 gives the twin-prime application.
The lower bound here groups pairs of integers by the radical of their product.
-/

open Filter Finset
open scoped ArithmeticFunction.Moebius ArithmeticFunction.zeta

namespace SelbergWeights

noncomputable def kernel (W a b d : ℕ) (r : ZMod W) : ℝ :=
  (((range (W * d)).filter (fun x : ℕ => (x : ZMod W) = r ∧ d ∣ (x + a) * (x + b))).card : ℝ) /
    (d : ℝ)

private def rootSet {d : ℕ} [NeZero d] (a b : ℕ) : Finset (ZMod d) :=
  univ.filter fun x => (x + a) * (x + b) = 0

private def rootCount (d a b : ℕ) : ℕ :=
  if h : d = 0 then 0 else
    letI : NeZero d := ⟨h⟩
    (rootSet (d := d) a b).card

private def sievePrimes (M z : ℕ) : Finset ℕ := (Nat.primesLE z).filter fun p => ¬p ∣ M

private theorem mem_sievePrimes {M z p : ℕ} :
    p ∈ sievePrimes M z ↔ p ≤ z ∧ p.Prime ∧ ¬p ∣ M := by
  simp only [sievePrimes, mem_filter, Nat.mem_primesLE, and_assoc]

private theorem sievePrimes_three {M z p : ℕ} (hM : 2 ∣ M) (hp : p ∈ sievePrimes M z) : 3 ≤ p := by
  obtain ⟨_, hp', hndvd⟩ := mem_sievePrimes.mp hp
  have hne : p ≠ 2 := fun e => hndvd (e.symm ▸ hM)
  have := hp'.two_le
  omega

private def sieveProduct (M z : ℕ) : ℕ := ∏ p ∈ sievePrimes M z, p

private theorem primeFactors_sieveProduct (M z : ℕ) :
    (sieveProduct M z).primeFactors = sievePrimes M z :=
  Nat.primeFactors_prod fun _ hp => (mem_sievePrimes.mp hp).2.1

private theorem squarefree_sieveProduct (M z : ℕ) : Squarefree (sieveProduct M z) := by
  refine Finset.squarefree_prod_of_pairwise_isCoprime (fun p hp q hq hne => ?_)
    (fun p hp => (mem_sievePrimes.mp hp).2.1.squarefree)
  exact Nat.coprime_iff_isRelPrime.mp ((Nat.coprime_primes (mem_sievePrimes.mp hp).2.1
    (mem_sievePrimes.mp hq).2.1).mpr hne)

private theorem mem_sievePrimes_of_prime_dvd {M z p : ℕ} (hp : p.Prime) (hd : p ∣ sieveProduct M z) :
    p ∈ sievePrimes M z := by
  rw [← primeFactors_sieveProduct]
  exact Nat.mem_primeFactors.mpr ⟨hp, hd, (squarefree_sieveProduct M z).ne_zero⟩

private noncomputable def density :=
  ArithmeticFunction.prodPrimeFactors (fun p : ℕ => (2 : ℝ) / p)

private theorem density_prime {p : ℕ} (hp : p.Prime) : density p = 2 / (p : ℝ) := by
  simp [density, hp.ne_zero, hp.primeFactors]

private noncomputable def sieve (M z : ℕ) (hM : 2 ∣ M) : BoundingSieve where
  support := ∅
  prodPrimes := sieveProduct M z
  prodPrimes_squarefree := squarefree_sieveProduct M z
  weights := fun _ => 0
  weights_nonneg := fun _ => le_rfl
  totalMass := 0
  nu := density
  nu_mult := ArithmeticFunction.IsMultiplicative.prodPrimeFactors _
  nu_pos_of_prime := by
    intro p hp _
    rw [density_prime hp]
    exact div_pos (by norm_num) (by exact_mod_cast hp.pos)
  nu_lt_one_of_prime := by
    intro p hp hd
    rw [density_prime hp]
    have hl : (3 : ℝ) ≤ p := by exact_mod_cast sievePrimes_three hM (mem_sievePrimes_of_prime_dvd hp hd)
    exact (div_lt_one (by positivity)).mpr (by linarith)

private def cutoff (s : BoundingSieve) (z : ℕ) : Finset ℕ := s.prodPrimes.divisors.filter (· ≤ z)

private theorem mem_cutoff {s : BoundingSieve} {z d : ℕ} :
    d ∈ cutoff s z ↔ d ∣ s.prodPrimes ∧ d ≤ z := by
  simp [cutoff, Nat.mem_divisors, s.prodPrimes_ne_zero]

private noncomputable def sieveMass (s : BoundingSieve) (z : ℕ) : ℝ :=
  ∑ d ∈ cutoff s z, s.selbergTerms d

private theorem sieveMass_pos {s : BoundingSieve} {z : ℕ} (hz : 1 ≤ z) : 0 < sieveMass s z := by
  have hm : 1 ∈ cutoff s z := mem_cutoff.mpr ⟨one_dvd _, hz⟩
  exact (s.selbergTerms_pos (one_dvd _)).trans_le
    (single_le_sum (fun _ hd => (s.selbergTerms_pos (mem_cutoff.mp hd).1).le) hm)

private theorem selbergTerms_sieve {M z d : ℕ} (hM : 2 ∣ M) (hd : d ∣ sieveProduct M z) :
    (sieve M z hM).selbergTerms d = ∏ p ∈ d.primeFactors, 2 / ((p : ℝ) - 2) := by
  let s := sieve M z hM
  change s.selbergTerms d = _
  rw [s.selbergTerms_apply, ← s.prod_primeFactors_nu hd, ← prod_mul_distrib]
  apply prod_congr rfl
  intro p hp
  have hp' := Nat.prime_of_mem_primeFactors hp
  have h3 := sievePrimes_three hM (mem_sievePrimes_of_prime_dvd hp' ((Nat.dvd_of_mem_primeFactors hp).trans hd))
  have h3' : (3 : ℝ) ≤ p := by exact_mod_cast h3
  change density p * (1 - density p)⁻¹ = _
  rw [density_prime hp']
  have hp0 : (p : ℝ) ≠ 0 := by linarith
  have hp2 : (p : ℝ) - 2 ≠ 0 := by linarith
  have h1 : 1 - 2 / (p : ℝ) ≠ 0 := by
    intro he
    have := (div_eq_iff hp0).mp (show (2 : ℝ) / p = 1 by linarith)
    linarith
  field_simp

end SelbergWeights

/- The two exponent coordinates at one sieve prime. -/


namespace SelbergWeights

def exponentPairs (B : ℕ) : Finset (ℕ × ℕ) :=
  (range (B + 1) ×ˢ range (B + 1)).erase (0, 0)

theorem exponentPairs_bound (B : ℕ) {p : ℕ} (hp : 3 ≤ p) :
    ∑ e ∈ exponentPairs B, (p : ℝ)⁻¹ ^ (e.1 + e.2) ≤ 2 / ((p : ℝ) - 2) := by
  let t := (p : ℝ)⁻¹
  let E := range (B + 1)
  let f : ℕ × ℕ → ℝ := fun e => t ^ (e.1 + e.2)
  have h00 : (0, 0) ∈ E ×ˢ E := by simp [E]
  have hsplit :
      (∑ e ∈ (E ×ˢ E).erase (0, 0), f e) = (∑ e ∈ E, t ^ e) ^ 2 - 1 := by
    apply (eq_sub_iff_add_eq).2
    rw [← show f (0, 0) = 1 by simp [f], sum_erase_add _ _ h00, sum_product]
    simp_rw [f, pow_add, ← mul_sum, ← sum_mul, sq]
  have hpR : (3 : ℝ) ≤ p := by exact_mod_cast hp
  have hpos : 0 < (p : ℝ) := by linarith
  have ht : 0 ≤ t := inv_nonneg.mpr hpos.le
  have ht1 : t < 1 := (inv_lt_one₀ hpos).mpr (by linarith)
  have hs : (∑ e ∈ E, t ^ e) ≤ (1 - t)⁻¹ :=
    by simpa only [E, Nat.Ico_zero_eq_range, pow_zero, one_div] using
      (geom_sum_Ico_le_of_lt_one (m := 0) (n := B + 1) ht ht1)
  have hp1 : 0 < (p : ℝ) - 1 := by linarith
  have hp2 : 0 < (p : ℝ) - 2 := by linarith
  change (∑ e ∈ (E ×ˢ E).erase (0, 0), f e) ≤ _
  rw [hsplit]
  calc
    _ ≤ (1 - t)⁻¹ ^ 2 - 1 := sub_le_sub_right (pow_le_pow_left₀ (by positivity) hs _) _
    _ = (2 * p - 1) / ((p : ℝ) - 1) ^ 2 := by
      dsimp only [t]
      field_simp
      ring
    _ ≤ 2 / ((p : ℝ) - 2) :=
      (div_le_div_iff₀ (sq_pos_of_pos hp1) hp2).mpr (by nlinarith)


private theorem inv_prod_of_primeFactors_subset {n : ℕ} (hn : n ≠ 0) {P : Finset ℕ}
    (hP : n.primeFactors ⊆ P) :
    (n : ℝ)⁻¹ = ∏ p ∈ P, (p : ℝ)⁻¹ ^ n.factorization p := by
  rw [← Finset.prod_subset hP (fun p _ hp => by
    simp [show n.factorization p = 0 from Finsupp.notMem_support_iff.mp hp])]
  simp_rw [inv_pow]
  rw [Finset.prod_inv_distrib]
  apply congrArg Inv.inv
  exact_mod_cast Nat.prod_primeFactors_pow_factorization hn

private theorem factorization_injOn_support {n m : ℕ} {P : Finset ℕ} (hn : n ≠ 0) (hm : m ≠ 0)
    (hsn : n.primeFactors ⊆ P) (hsm : m.primeFactors ⊆ P)
    (h : ∀ p ∈ P, n.factorization p = m.factorization p) : n = m := by
  have he : n.factorization = m.factorization := by
    ext p
    by_cases hp : p ∈ P
    · exact h p hp
    · exact (Finsupp.notMem_support_iff.mp (fun hnp => hp (hsn hnp))).trans
        (Finsupp.notMem_support_iff.mp (fun hmp => hp (hsm hmp))).symm
  rw [← Nat.prod_factorization_pow_eq_self hn, ← Nat.prod_factorization_pow_eq_self hm, he]

/-- The weight of all pairs with one prescribed set of prime factors. -/
theorem factorization_fibre_bound (B : ℕ) (P : Finset ℕ) (F : Finset (ℕ × ℕ))
    (hP : ∀ p ∈ P, 3 ≤ p)
    (hF : ∀ x ∈ F, 0 < x.1 ∧ x.1 ≤ B ∧ 0 < x.2 ∧ x.2 ≤ B ∧
      (x.1 * x.2).primeFactors = P) :
    ∑ x ∈ F, ((x.1 : ℝ) * (x.2 : ℝ))⁻¹ ≤ ∏ p ∈ P, 2 / ((p : ℝ) - 2) := by
  classical
  let enc (x : ℕ × ℕ) (p : P) := (x.1.factorization p, x.2.factorization p)
  let A := Fintype.piFinset (fun _ : P => exponentPairs B)
  let weight (e : P → ℕ × ℕ) := ∏ p : P, ((p : ℕ) : ℝ)⁻¹ ^ ((e p).1 + (e p).2)
  have hsub (x : ℕ × ℕ) (hx : x ∈ F) :
      x.1.primeFactors ⊆ P ∧ x.2.primeFactors ⊆ P := by
    obtain ⟨h1, _, h2, _, he⟩ := hF x hx
    rw [← he]
    exact ⟨Nat.primeFactors_mono (Nat.dvd_mul_right _ _) (Nat.mul_pos h1 h2).ne',
           Nat.primeFactors_mono (Nat.dvd_mul_left _ _) (Nat.mul_pos h1 h2).ne'⟩
  have hMaps : Set.MapsTo enc (↑F) (↑A) := by
    intro x hx
    obtain ⟨h1p, h1B, h2p, h2B, hmul⟩ := hF x hx
    apply Fintype.mem_piFinset.mpr
    intro p
    simp only [exponentPairs, mem_erase, mem_product, mem_range, enc]
    refine ⟨?_, (Nat.factorization_lt p h1p.ne').trans_le (Nat.le_succ_of_le h1B),
      (Nat.factorization_lt p h2p.ne').trans_le (Nat.le_succ_of_le h2B)⟩
    intro he
    have h₁ := congrArg Prod.fst he
    have h₂ := congrArg Prod.snd he
    change x.1.factorization p = 0 at h₁
    change x.2.factorization p = 0 at h₂
    have hnz : (x.1 * x.2).factorization p ≠ 0 :=
      Finsupp.mem_support_iff.mp (hmul.symm ▸ p.property)
    simp [Nat.factorization_mul h1p.ne' h2p.ne', Finsupp.add_apply, h₁, h₂] at hnz
  have hInj : Set.InjOn enc (↑F) := by
    intro x hx y hy he
    have hx' := hF x hx
    have hy' := hF y hy
    refine Prod.ext (factorization_injOn_support hx'.1.ne' hy'.1.ne' (hsub x hx).1 (hsub y hy).1
      (fun p hp => congrArg Prod.fst (congrFun he ⟨p, hp⟩))) ?_
    exact factorization_injOn_support hx'.2.2.1.ne' hy'.2.2.1.ne'
      (hsub x hx).2 (hsub y hy).2
      (fun p hp => congrArg Prod.snd (congrFun he ⟨p, hp⟩))
  have hw (x : ℕ × ℕ) (hx : x ∈ F) :
      weight (enc x) = ((x.1 : ℝ) * (x.2 : ℝ))⁻¹ := by
    obtain ⟨h1, _, h2, _, _⟩ := hF x hx
    dsimp only [weight, enc]
    rw [Finset.prod_coe_sort P (fun p : ℕ => (p : ℝ)⁻¹ ^ (x.1.factorization p + x.2.factorization p))]
    simp_rw [pow_add, Finset.prod_mul_distrib]
    rw [← inv_prod_of_primeFactors_subset h1.ne' (hsub x hx).1,
        ← inv_prod_of_primeFactors_subset h2.ne' (hsub x hx).2, mul_inv]
  calc
    _ = ∑ e ∈ F.image enc, weight e := by
      rw [Finset.sum_image hInj]
      exact Finset.sum_congr rfl fun x hx => (hw x hx).symm
    _ ≤ ∑ e ∈ A, weight e := by
      apply Finset.sum_le_sum_of_subset_of_nonneg (Finset.image_subset_iff.mpr fun x hx => hMaps hx)
      intro e _ _
      dsimp only [weight]
      positivity
    _ = ∏ p : P, ∑ e ∈ exponentPairs B, ((p : ℕ) : ℝ)⁻¹ ^ (e.1 + e.2) := by
      exact (Finset.prod_univ_sum (fun _ : P => exponentPairs B)
        (fun p e => ((p : ℕ) : ℝ)⁻¹ ^ (e.1 + e.2))).symm
    _ ≤ ∏ p : P, 2 / (((p : ℕ) : ℝ) - 2) := by
      apply Finset.prod_le_prod
      · intro p _
        positivity
      · intro p _
        exact exponentPairs_bound B (hP p p.property)
    _ = _ := Finset.prod_coe_sort P (fun p : ℕ => (2 : ℝ) / ((p : ℝ) - 2))

/-- Group pairs by the radical of their product, and bound each fibre separately. -/
private theorem sum_pair_weights_le_mass {M z x : ℕ} (hM : 2 ∣ M) (hx : x * x ≤ z)
    (A : Finset ℕ) (hA : ∀ n ∈ A, 0 < n ∧ n ≤ x ∧ n.Coprime M) :
    (∑ n ∈ A, (n : ℝ)⁻¹) ^ 2 ≤ sieveMass (sieve M z hM) z := by
  let rad (a : ℕ × ℕ) := ∏ p ∈ (a.1 * a.2).primeFactors, p
  let w (a : ℕ × ℕ) := ((a.1 : ℝ) * (a.2 : ℝ))⁻¹
  have hmaps : ∀ a ∈ A ×ˢ A, rad a ∈ cutoff (sieve M z hM) z := by
    intro a ha
    obtain ⟨h1, h1x, h1M⟩ := hA a.1 (mem_product.mp ha).1
    obtain ⟨h2, h2x, h2M⟩ := hA a.2 (mem_product.mp ha).2
    have hab0 := (Nat.mul_pos h1 h2).ne'
    have habz := (Nat.mul_le_mul h1x h2x).trans hx
    apply mem_cutoff.mpr
    constructor
    · change rad a ∣ sieveProduct M z
      apply (Nat.prod_primeFactors_dvd_iff (squarefree_sieveProduct M z).ne_zero).2
      rw [primeFactors_sieveProduct]
      intro p hp
      have hpd := Nat.dvd_of_mem_primeFactors hp
      have hprime := Nat.prime_of_mem_primeFactors hp
      have hc : (a.1 * a.2).Coprime M := Nat.coprime_mul_iff_left.mpr ⟨h1M, h2M⟩
      refine mem_sievePrimes.mpr ⟨(Nat.le_of_dvd (Nat.pos_of_ne_zero hab0) hpd).trans habz, hprime, ?_⟩
      intro hpm
      have hone := Nat.dvd_gcd hpd hpm
      rw [hc.gcd_eq_one] at hone
      exact hprime.ne_one (Nat.dvd_one.mp hone)
    · exact (Nat.le_of_dvd (Nat.pos_of_ne_zero hab0) (Nat.prod_primeFactors_dvd (a.1 * a.2))).trans habz
  calc
    _ = ∑ a ∈ A ×ˢ A, w a := by
      simp only [w, mul_inv, sum_product, ← mul_sum, ← sum_mul, sq]
    _ = ∑ d ∈ cutoff (sieve M z hM) z, ∑ a ∈ (A ×ˢ A).filter (fun a => rad a = d), w a :=
      (Finset.sum_fiberwise_of_maps_to hmaps w).symm
    _ ≤ sieveMass (sieve M z hM) z := by
      apply sum_le_sum
      intro d hd
      rw [selbergTerms_sieve hM (mem_cutoff.mp hd).1]
      apply factorization_fibre_bound x d.primeFactors
      · intro p hp
        exact sievePrimes_three hM (mem_sievePrimes_of_prime_dvd (Nat.prime_of_mem_primeFactors hp)
          ((Nat.dvd_of_mem_primeFactors hp).trans (mem_cutoff.mp hd).1))
      · intro uv huv
        obtain ⟨hin, he⟩ := mem_filter.mp huv
        obtain ⟨hu, hu'⟩ := hA uv.1 (mem_product.mp hin).1
        obtain ⟨hv, hv'⟩ := hA uv.2 (mem_product.mp hin).2
        refine ⟨hu, hu'.1, hv, hv'.1, ?_⟩
        rw [← he]
        exact (Nat.primeFactors_prod_primeFactors (uv.1 * uv.2)).symm

private theorem progression_weight_lower {M q : ℕ} (hM : 0 < M) :
    Real.log (↑(q + 1) : ℝ) / M ≤ ∑ i ∈ range q, ((M * i + 1 : ℕ) : ℝ)⁻¹ := by
  have hM' : 0 < (M : ℝ) := by exact_mod_cast hM
  calc
    _ ≤ (harmonic q : ℝ) / M := div_le_div_of_nonneg_right (log_add_one_le_harmonic q) hM'.le
    _ = ∑ i ∈ range q, (↑(i + 1) : ℝ)⁻¹ / M := by
      simp [harmonic, sum_div, Rat.cast_sum]
    _ ≤ _ := by
      apply sum_le_sum
      intro i hi
      rw [div_eq_mul_inv, ← mul_inv]
      apply inv_anti₀ (by positivity)
      exact_mod_cast (show M * i + 1 ≤ (i + 1) * M by
        rw [Nat.add_mul, one_mul, mul_comm i M]
        exact Nat.add_le_add_left (Nat.succ_le_of_lt hM) (M * i))

private theorem mass_lower {M z x : ℕ} (hM0 : 0 < M) (hM2 : 2 ∣ M) (hx : x * x ≤ z) :
    (Real.log (↑(x / M + 1) : ℝ) / M) ^ 2 ≤ sieveMass (sieve M z hM2) z := by
  let q := x / M
  let f (i : ℕ) := M * i + 1
  let A := (range q).image f
  have hf : Function.Injective f := by
    intro i j hij
    exact Nat.eq_of_mul_eq_mul_left hM0 (Nat.add_right_cancel hij)
  have hA : ∀ n ∈ A, 0 < n ∧ n ≤ x ∧ n.Coprime M := by
    intro n hn
    obtain ⟨i, hi, rfl⟩ := mem_image.mp hn
    have hi' := mem_range.mp hi
    have hq : q * M ≤ x := Nat.div_mul_le_self x M
    have hmul : M * (i + 1) ≤ q * M := by
      rw [mul_comm M]
      exact Nat.mul_le_mul_right _ (Nat.succ_le_of_lt hi')
    change 0 < M * i + 1 ∧ M * i + 1 ≤ x ∧ (M * i + 1).Coprime M
    refine ⟨by omega, ?_, ?_⟩
    · rw [Nat.mul_add, mul_one] at hmul
      omega
    · rw [Nat.coprime_comm, add_comm, Nat.coprime_add_mul_left_right]
      exact Nat.coprime_one_right _
  have hlog : 0 ≤ Real.log (↑(q + 1) : ℝ) / M := by
    apply div_nonneg (Real.log_nonneg ?_) (by positivity)
    exact_mod_cast Nat.le_add_left 1 q
  calc
    _ ≤ (∑ i ∈ range q, (f i : ℝ)⁻¹) ^ 2 :=
      pow_le_pow_left₀ hlog (progression_weight_lower hM0) 2
    _ = (∑ n ∈ A, (n : ℝ)⁻¹) ^ 2 := by rw [show A = (range q).image f from rfl, sum_image hf.injOn]
    _ ≤ _ := sum_pair_weights_le_mass hM2 hx A hA

end SelbergWeights

/- A bound on the mass of the multiples of a divisor in the truncated Selberg sum. -/


namespace SelbergWeights

/-- The mass of multiples of `d` in the truncated Selberg sum is at most `ν(d)` times
the full mass. -/
theorem sum_selbergTerms_multiples_le (s : BoundingSieve) {z d : ℕ}
    (hd : d ∈ s.prodPrimes.divisors.filter (· ≤ z)) :
    (∑ r ∈ (s.prodPrimes.divisors.filter (· ≤ z)).filter (d ∣ ·), s.selbergTerms r) ≤
      s.nu d * ∑ r ∈ s.prodPrimes.divisors.filter (· ≤ z), s.selbergTerms r := by
  classical
  let T := s.prodPrimes.divisors.filter (· ≤ z)
  let U := T.filter (d ∣ ·)
  let productMap (x : ℕ × ℕ) := (x.1 / d) * x.2
  change (∑ r ∈ U, s.selbergTerms r) ≤ s.nu d * ∑ r ∈ T, s.selbergTerms r
  have hP0 := BoundingSieve.prodPrimes_ne_zero (s := s)
  have hTdvd {r : ℕ} (hr : r ∈ T) : r ∣ s.prodPrimes :=
    Nat.dvd_of_mem_divisors (Finset.mem_filter.mp hr).1
  have hdP := hTdvd hd
  have hCoprime {r : ℕ} (hr : r ∈ U) : (r / d).Coprime d := by
    obtain ⟨hrT, hrd⟩ := Finset.mem_filter.mp hr
    apply Nat.coprime_of_squarefree_mul
    rw [Nat.div_mul_cancel hrd]
    exact BoundingSieve.squarefree_of_dvd_prodPrimes (hTdvd hrT)
  have hGcd {r f : ℕ} (hr : r ∈ U) (hf : f ∈ d.divisors) : ((r / d) * f).gcd d = f :=
    Nat.gcd_mul_of_coprime_of_dvd (hCoprime hr) (Nat.dvd_of_mem_divisors hf)
  have hInj : Set.InjOn productMap ↑(U ×ˢ d.divisors) := by
    rintro ⟨r, f⟩ hx ⟨r', f'⟩ hy he
    obtain ⟨hr, hf⟩ := Finset.mem_product.mp hx
    obtain ⟨hr', hf'⟩ := Finset.mem_product.mp hy
    change (r / d) * f = (r' / d) * f' at he
    have hff : f = f' := by
      simpa only [hGcd hr hf, hGcd hr' hf'] using congrArg (fun n => Nat.gcd n d) he
    subst f'
    have hfpos := Nat.pos_of_ne_zero
      (ne_zero_of_dvd_ne_zero (Nat.mem_divisors.mp hf).2 (Nat.dvd_of_mem_divisors hf))
    have hqq : r / d = r' / d := Nat.mul_right_cancel hfpos he
    have hrr : r = r' := by
      simpa only [Nat.div_mul_cancel (Finset.mem_filter.mp hr).2,
        Nat.div_mul_cancel (Finset.mem_filter.mp hr').2] using congrArg (fun n => n * d) hqq
    exact Prod.ext hrr rfl
  have hImage : (U ×ˢ d.divisors).image productMap ⊆ T := by
    intro n hn
    obtain ⟨⟨r, f⟩, hx, rfl⟩ := Finset.mem_image.mp hn
    obtain ⟨hr, hf⟩ := Finset.mem_product.mp hx
    obtain ⟨hrT, hrd⟩ := Finset.mem_filter.mp hr
    have hrP := hTdvd hrT
    have hrpos := Nat.pos_of_ne_zero (ne_zero_of_dvd_ne_zero hP0 hrP)
    have hprod : (r / d) * f ∣ r := calc
      _ ∣ (r / d) * d := Nat.mul_dvd_mul_left _ (Nat.dvd_of_mem_divisors hf)
      _ = r := Nat.div_mul_cancel hrd
    exact Finset.mem_filter.mpr ⟨Nat.mem_divisors.mpr ⟨hprod.trans hrP, hP0⟩,
      (Nat.le_of_dvd hrpos hprod).trans (Finset.mem_filter.mp hrT).2⟩
  have hSumDivisors : (∑ f ∈ d.divisors, s.selbergTerms f) = s.selbergTerms d * (s.nu d)⁻¹ := by
    rw [← Nat.divisors_filter_dvd_of_dvd hP0 hdP, Finset.sum_filter]
    exact BoundingSieve.sum_divisors_selbergTerms_eq_selbergTerms_mul_nu_inv hdP
  have hMult := BoundingSieve.selbergTerms_isMultiplicative (s := s)
  have hInner {r : ℕ} (hr : r ∈ U) :
      (∑ f ∈ d.divisors, s.selbergTerms ((r / d) * f)) = s.selbergTerms r * (s.nu d)⁻¹ := calc
    _ = s.selbergTerms (r / d) * ∑ f ∈ d.divisors, s.selbergTerms f := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun f hf =>
        hMult.map_mul_of_coprime ((hCoprime hr).of_dvd_right (Nat.dvd_of_mem_divisors hf))
    _ = _ := by
      rw [hSumDivisors, ← mul_assoc, ← hMult.map_mul_of_coprime (hCoprime hr),
        Nat.div_mul_cancel (Finset.mem_filter.mp hr).2]
  have hBound : (∑ r ∈ U, s.selbergTerms r) / s.nu d ≤ ∑ r ∈ T, s.selbergTerms r := calc
    _ = ∑ r ∈ U, ∑ f ∈ d.divisors, s.selbergTerms ((r / d) * f) := by
      rw [div_eq_mul_inv, Finset.sum_mul]
      exact Finset.sum_congr rfl fun r hr => (hInner hr).symm
    _ = ∑ n ∈ (U ×ˢ d.divisors).image productMap, s.selbergTerms n := by
      rw [Finset.sum_image hInj, Finset.sum_product]
    _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg hImage fun r hr _ =>
      (BoundingSieve.selbergTerms_pos (hTdvd hr)).le
  rw [mul_comm (s.nu d)]
  exact (div_le_iff₀ (BoundingSieve.nu_pos_of_dvd_prodPrimes hdP)).mp hBound

private noncomputable def multipleMass (s : BoundingSieve) (z d : ℕ) : ℝ :=
  ∑ r ∈ cutoff s z, if d ∣ r then s.selbergTerms r else 0

private noncomputable def optimalWeight (s : BoundingSieve) (z d : ℕ) : ℝ :=
  ((μ d : ℝ) * multipleMass s z d / sieveMass s z) / s.nu d

private theorem optimalWeight_off {s : BoundingSieve} {z d : ℕ} (hd : d ∉ cutoff s z) :
    optimalWeight s z d = 0 := by
  have hzero : multipleMass s z d = 0 := sum_eq_zero fun r hr => by
    have hrP := (mem_cutoff.mp hr).1
    have hr0 := Nat.pos_of_ne_zero (ne_zero_of_dvd_ne_zero s.prodPrimes_ne_zero hrP)
    have hnd : ¬d ∣ r := fun h => hd (mem_cutoff.mpr ⟨h.trans hrP,
      (Nat.le_of_dvd hr0 h).trans (mem_cutoff.mp hr).2⟩)
    simp [hnd]
  simp [optimalWeight, hzero]

private theorem optimalWeight_one {s : BoundingSieve} {z : ℕ} (hz : 1 ≤ z) :
    optimalWeight s z 1 = 1 := by
  have hmass : (∑ d ∈ cutoff s z, s.selbergTerms d) ≠ 0 := (sieveMass_pos (s := s) hz).ne'
  simp [optimalWeight, multipleMass, sieveMass, hmass, s.nu_mult.map_one]

private theorem abs_optimalWeight_le {s : BoundingSieve} {z : ℕ} (hz : 1 ≤ z) (d : ℕ) :
    |optimalWeight s z d| ≤ 1 := by
  by_cases hd : d ∈ cutoff s z
  · have hdP := (mem_cutoff.mp hd).1
    have hpos := s.nu_pos_of_dvd_prodPrimes hdP
    have hmass := sieveMass_pos (s := s) hz
    have hnonneg : 0 ≤ multipleMass s z d := by
      rw [multipleMass, ← sum_filter]
      exact sum_nonneg fun r hr => (s.selbergTerms_pos (mem_cutoff.mp (mem_filter.mp hr).1).1).le
    have hbound : multipleMass s z d ≤ s.nu d * sieveMass s z := by
      rw [multipleMass, ← sum_filter]
      exact sum_selbergTerms_multiples_le s hd
    have hmu : |(μ d : ℝ)| = 1 := by
      exact_mod_cast ArithmeticFunction.abs_moebius_eq_one_of_squarefree (s.squarefree_of_dvd_prodPrimes hdP)
    rw [optimalWeight, abs_div, abs_div, abs_mul, hmu, one_mul, abs_of_nonneg hnonneg,
      abs_of_pos hmass, abs_of_pos hpos, div_le_iff₀ hpos, one_mul, div_le_iff₀ hmass]
    exact hbound
  · simp [optimalWeight_off hd]

private theorem sum_moebius {n : ℕ} : (∑ e ∈ n.divisors, (μ e : ℝ)) = if n = 1 then 1 else 0 := by
  calc
    _ = ((ζ : ArithmeticFunction ℝ) * (μ : ArithmeticFunction ℝ)) n := by
      simpa only [ArithmeticFunction.intCoe_apply] using
        (ArithmeticFunction.coe_zeta_mul_apply (f := (μ : ArithmeticFunction ℝ)) (x := n)).symm
    _ = _ := by rw [ArithmeticFunction.coe_zeta_mul_coe_moebius, ArithmeticFunction.one_apply]

private theorem moebius_slice {f r : ℕ} (hr : Squarefree r) :
    ∑ d ∈ r.divisors.filter (f ∣ ·), (μ d : ℝ) = if f = r then (μ f : ℝ) else 0 := by
  by_cases hf : f ∣ r
  · have hf0 : 0 < f := Nat.pos_of_ne_zero (ne_zero_of_dvd_ne_zero hr.ne_zero hf)
    have hfr : f * (r / f) = r := Nat.mul_div_cancel' hf
    have hq0 : r / f ≠ 0 := right_ne_zero_of_mul (hfr ▸ hr.ne_zero)
    have hc : f.Coprime (r / f) := Nat.coprime_of_squarefree_mul (by rwa [hfr])
    have hmap (e : ℕ) (he : e ∈ (r / f).divisors) : f * e ∈ r.divisors.filter (f ∣ ·) := by
      refine mem_filter.mpr ⟨Nat.mem_divisors.mpr ⟨?_, hr.ne_zero⟩, Nat.dvd_mul_right _ _⟩
      rw [← hfr]
      exact Nat.mul_dvd_mul_left _ (Nat.dvd_of_mem_divisors he)
    have hs : (∑ d ∈ r.divisors.filter (f ∣ ·), (μ d : ℝ)) =
        ∑ e ∈ (r / f).divisors, (μ (f * e) : ℝ) := by
      symm
      refine sum_bij (fun e _ => f * e) hmap (fun _ _ _ _ he => Nat.eq_of_mul_eq_mul_left hf0 he) ?_ ?_
      · intro d hd
        obtain ⟨hd', hfd⟩ := mem_filter.mp hd
        refine ⟨d / f, Nat.mem_divisors.mpr ⟨?_, hq0⟩, Nat.mul_div_cancel' hfd⟩
        exact (Nat.dvd_div_iff_mul_dvd hf).mpr (by
          rw [Nat.mul_div_cancel' hfd]
          exact Nat.dvd_of_mem_divisors hd')
      · intro e he
        rfl
    have hm (e : ℕ) (he : e ∈ (r / f).divisors) : (μ (f * e) : ℝ) = (μ f : ℝ) * (μ e : ℝ) := by
      exact_mod_cast ArithmeticFunction.isMultiplicative_moebius.map_mul_of_coprime
        (hc.of_dvd_right (Nat.dvd_of_mem_divisors he))
    have heq : r / f = 1 ↔ f = r := by
      constructor
      · intro he
        simpa [he] using hfr
      · rintro rfl
        exact Nat.div_self hf0
    rw [hs, sum_congr rfl hm, ← mul_sum, sum_moebius]
    simp [heq, mul_ite]
  · have he : f ≠ r := fun e => hf (e ▸ dvd_rfl)
    rw [if_neg he]
    exact sum_eq_zero fun d hd => (hf ((mem_filter.mp hd).2.trans
      (Nat.dvd_of_mem_divisors (mem_filter.mp hd).1))).elim

private theorem optimalWeight_transform (s : BoundingSieve) (z f : ℕ) :
    (∑ d ∈ s.prodPrimes.divisors, if f ∣ d then s.nu d * optimalWeight s z d else 0) =
      if f ∈ cutoff s z then (μ f : ℝ) * s.selbergTerms f / sieveMass s z else 0 := by
  have hslice (r : ℕ) (hr : r ∈ cutoff s z) :
      (∑ d ∈ s.prodPrimes.divisors, if f ∣ d ∧ d ∣ r then (μ d : ℝ) else 0) =
        if f = r then (μ f : ℝ) else 0 := by
    have hrP := (mem_cutoff.mp hr).1
    rw [← sum_filter, show s.prodPrimes.divisors.filter (fun d => f ∣ d ∧ d ∣ r) =
      (s.prodPrimes.divisors.filter (· ∣ r)).filter (f ∣ ·) by ext d; simp only [mem_filter]; tauto,
      Nat.divisors_filter_dvd_of_dvd s.prodPrimes_ne_zero hrP]
    exact moebius_slice (s.squarefree_of_dvd_prodPrimes hrP)
  have hcancel (d : ℕ) (hd : d ∈ s.prodPrimes.divisors) :
      s.nu d * optimalWeight s z d = (μ d : ℝ) * multipleMass s z d / sieveMass s z := by
    unfold optimalWeight
    field_simp [(s.nu_pos_of_dvd_prodPrimes (Nat.dvd_of_mem_divisors hd)).ne']
  calc
    _ = (∑ d ∈ s.prodPrimes.divisors, if f ∣ d then (μ d : ℝ) * multipleMass s z d else 0) /
        sieveMass s z := by
      rw [sum_div]
      apply sum_congr rfl
      intro d hd
      by_cases h : f ∣ d <;> simp [h, hcancel d hd]
    _ = (∑ r ∈ cutoff s z, (if f = r then (μ f : ℝ) else 0) * s.selbergTerms r) /
        sieveMass s z := by
      congr 1
      simp_rw [multipleMass, mul_sum, ite_sum_zero, mul_ite, mul_zero, ← ite_and]
      rw [sum_comm]
      apply sum_congr rfl
      intro r hr
      rw [← hslice r hr, sum_mul]
      simp_rw [ite_mul, zero_mul]
    _ = _ := by
      simp only [ite_mul, zero_mul, sum_ite_eq]
      by_cases hf : f ∈ cutoff s z <;> simp [hf]

private theorem mainSum_optimalWeight {s : BoundingSieve} {z : ℕ} (hz : 1 ≤ z) :
    s.mainSum (BoundingSieve.lambdaSquared (optimalWeight s z)) = 1 / sieveMass s z := by
  have hmass := (sieveMass_pos (s := s) hz).ne'
  rw [s.mainSum_lambdaSquared_eq_sum_mul_sum_sq]
  simp_rw [optimalWeight_transform]
  calc
    _ = ∑ f ∈ cutoff s z, (s.selbergTerms f)⁻¹ *
        ((μ f : ℝ) * s.selbergTerms f / sieveMass s z) ^ 2 := by
      rw [cutoff, sum_filter]
      apply sum_congr rfl
      intro f hf
      simp only [mem_filter, hf, true_and]
      by_cases h : f ≤ z <;> simp [h]
    _ = ∑ f ∈ cutoff s z, s.selbergTerms f / (sieveMass s z) ^ 2 := by
      apply sum_congr rfl
      intro f hf
      have hfP := (mem_cutoff.mp hf).1
      have hgn := (s.selbergTerms_pos hfP).ne'
      have hmu : (μ f : ℝ) ^ 2 = 1 := by
        exact_mod_cast ArithmeticFunction.moebius_sq_eq_one_of_squarefree (s.squarefree_of_dvd_prodPrimes hfP)
      rw [div_pow, mul_pow, hmu, one_mul]
      field_simp
    _ = _ := by
      rw [← sum_div, ← sieveMass]
      field_simp

end SelbergWeights

/- Exact shape of the weight input to the registered Selberg sieve. -/


namespace SelbergWeights

def UniformWeights (W a b : ℕ) (r : ZMod W) : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ᶠ N : ℕ in atTop,
    ∃ lam : ℕ → ℝ, lam 1 = 1 ∧ (∀ d, |lam d| ≤ 1) ∧
      Real.log ((N : ℝ) + 2) ^ 2 *
        (∑ d₁ ∈ Icc 1 (Nat.sqrt (Nat.sqrt N)),
          ∑ d₂ ∈ Icc 1 (Nat.sqrt (Nat.sqrt N)),
            lam d₁ * lam d₂ * kernel W a b (d₁.lcm d₂) r) ≤ C

private theorem weighted_product_sum_eq {T U : Finset ℕ} (hTU : T ⊆ U) {w : ℕ → ℝ}
    (hw : ∀ d ∉ T, w d = 0) (K : ℕ → ℝ) :
    (∑ d ∈ U, ∑ e ∈ U, w d * w e * K (d.lcm e)) = ∑ d ∈ T, ∑ e ∈ T, w d * w e * K (d.lcm e) := by
  symm
  calc
    _ = ∑ d ∈ T, ∑ e ∈ U, w d * w e * K (d.lcm e) := by
      apply sum_congr rfl
      intro d hd
      exact sum_subset hTU fun e _ he => by simp [hw e he]
    _ = _ := sum_subset hTU fun d _ hd => by simp [hw d hd]

private theorem mainSum_as_Icc {s : BoundingSieve} {z : ℕ} (w : ℕ → ℝ)
    (hw : ∀ d ∉ cutoff s z, w d = 0) (K : ℕ → ℝ) (hK : ∀ d, d ∣ s.prodPrimes → K d = s.nu d) :
    (∑ d ∈ Icc 1 z, ∑ e ∈ Icc 1 z, w d * w e * K (d.lcm e)) = s.mainSum (BoundingSieve.lambdaSquared w) := by
  have hIcc : cutoff s z ⊆ Icc 1 z := by
    intro d hd
    obtain ⟨hdP, hdz⟩ := mem_cutoff.mp hd
    exact mem_Icc.mpr ⟨Nat.pos_of_ne_zero (ne_zero_of_dvd_ne_zero s.prodPrimes_ne_zero hdP), hdz⟩
  have hdiv : cutoff s z ⊆ s.prodPrimes.divisors := fun _ hd => (mem_filter.mp hd).1
  calc
    _ = ∑ d ∈ cutoff s z, ∑ e ∈ cutoff s z, w d * w e * K (d.lcm e) := weighted_product_sum_eq hIcc hw K
    _ = ∑ d ∈ cutoff s z, ∑ e ∈ cutoff s z, w d * w e * s.nu (d.lcm e) := by
      refine sum_congr rfl fun d hd => sum_congr rfl fun e he => ?_
      rw [hK _ (Nat.lcm_dvd (mem_cutoff.mp hd).1 (mem_cutoff.mp he).1)]
    _ = ∑ d ∈ s.prodPrimes.divisors, ∑ e ∈ s.prodPrimes.divisors, w d * w e * s.nu (d.lcm e) :=
      (weighted_product_sum_eq hdiv hw s.nu).symm
    _ = _ := by
      rw [s.mainSum_lambdaSquared_eq_sum_sum_mul]
      refine sum_congr rfl fun d hd => sum_congr rfl fun e he => ?_
      have hgd := (Nat.gcd_dvd_left d e).trans (Nat.dvd_of_mem_divisors hd)
      rw [s.nu_mult.map_lcm (s.nu_pos_of_dvd_prodPrimes hgd).ne', div_eq_mul_inv]
      ring

private theorem mass_log_bound {M N : ℕ} (hM0 : 0 < M) (hM2 : 2 ∣ M) (hN : (M * max M 2) ^ 8 ≤ N) :
    (Real.log ((N : ℝ) + 2) / (17 * (M : ℝ))) ^ 2 ≤
      sieveMass (sieve M N.sqrt.sqrt hM2) N.sqrt.sqrt := by
  let x := N.sqrt.sqrt.sqrt
  let q := x / M + 1
  have hx : M * max M 2 ≤ x := by
    dsimp only [x]
    simp only [Nat.le_sqrt', ← pow_mul]
    exact hN
  have hq : max M 2 ≤ x / M := (Nat.le_div_iff_mul_le hM0).mpr (by simpa only [mul_comm] using hx)
  have hMq : M ≤ q := (le_max_left M 2).trans (hq.trans (Nat.le_succ _))
  have hq2 : 2 ≤ q := (le_max_right M 2).trans (hq.trans (Nat.le_succ _))
  have hsmall : x + 1 ≤ q ^ 2 := by
    have hfloor : x < q * M := (Nat.div_lt_iff_lt_mul hM0).mp (Nat.lt_succ_self _)
    exact (Nat.succ_le_of_lt hfloor).trans (by simpa only [pow_two] using Nat.mul_le_mul_left q hMq)
  have hroot : N + 1 ≤ (x + 1) ^ 8 := calc
    _ ≤ (N.sqrt + 1) ^ 2 := Nat.succ_le_succ_sqrt' _
    _ ≤ ((N.sqrt.sqrt + 1) ^ 2) ^ 2 := Nat.pow_le_pow_left (Nat.succ_le_succ_sqrt' _) _
    _ = (N.sqrt.sqrt + 1) ^ 4 := by ring
    _ ≤ ((x + 1) ^ 2) ^ 4 := Nat.pow_le_pow_left (Nat.succ_le_succ_sqrt' _) _
    _ = _ := by ring
  have hpow : N + 2 ≤ q ^ 17 := calc
    _ ≤ q ^ 16 + 1 := Nat.add_le_add_right (hroot.trans (by
      simpa only [← pow_mul] using Nat.pow_le_pow_left hsmall 8)) 1
    _ ≤ q ^ 16 + q ^ 16 := Nat.add_le_add_left (Nat.pow_pos (by omega)) _
    _ = q ^ 16 * 2 := by ring
    _ ≤ q ^ 16 * q := Nat.mul_le_mul_left _ hq2
    _ = _ := (pow_succ q 16).symm
  have hlog : Real.log ((N : ℝ) + 2) ≤ 17 * Real.log (q : ℝ) := by
    have hpow' : (N : ℝ) + 2 ≤ (q : ℝ) ^ 17 := by exact_mod_cast hpow
    simpa only [Real.log_pow, Nat.cast_ofNat] using Real.log_le_log (by positivity) hpow'
  have hM' : 0 < (M : ℝ) := by exact_mod_cast hM0
  have hcmp : Real.log ((N : ℝ) + 2) / (17 * (M : ℝ)) ≤ Real.log (q : ℝ) / M := by
    rw [← div_div]
    apply div_le_div_of_nonneg_right _ hM'.le
    exact (div_le_iff₀ (by norm_num : (0 : ℝ) < 17)).mpr (by rwa [mul_comm])
  have hnonneg : 0 ≤ Real.log ((N : ℝ) + 2) := Real.log_nonneg (by linarith [Nat.cast_nonneg (α := ℝ) N])
  exact (pow_le_pow_left₀ (div_nonneg hnonneg (by positivity)) hcmp 2).trans
    (mass_lower hM0 hM2 (Nat.sqrt_le N.sqrt.sqrt))

end SelbergWeights

namespace SelbergWeights

private theorem density_eq_two_pow {d : ℕ} (hsf : Squarefree d) :
    density d = (2 : ℝ) ^ d.primeFactors.card / (d : ℝ) := by
  have hprod : (∏ p ∈ d.primeFactors, (p : ℝ)) = (d : ℝ) := by
    rw [← Nat.cast_prod, Nat.prod_primeFactors_of_squarefree hsf]
  rw [density, ArithmeticFunction.prodPrimeFactors_apply hsf.ne_zero, prod_div_distrib, prod_const, hprod]

/-- The step: `uniformWeights` with `M = 2 W`, where on divisors of the sieve product the kernel
`2 ^ ω(d) / d` is the sieve density, and the optimal weights live on squarefree `d` coprime to `W`. -/
theorem stepWeights : OMA.R_HardyLittlewood_first_hardy_littlewood_conjecture_R2_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.H1 := by
  intro W hW
  let M := 2 * W
  have hM0 : 0 < M := by dsimp [M]; omega
  have hM2 : 2 ∣ M := Nat.dvd_mul_right 2 W
  have hWM : W ∣ M := Nat.dvd_mul_left W 2
  have hC : 0 < 17 * (M : ℝ) := by positivity
  refine ⟨(17 * (M : ℝ)) ^ 2, sq_pos_of_pos hC, ?_⟩
  filter_upwards [Filter.eventually_ge_atTop ((M * max M 2) ^ 8)] with N hN
  dsimp only
  let z := N.sqrt.sqrt
  let s := sieve M z hM2
  have hN1 : 1 ≤ N := (Nat.pow_pos (Nat.mul_pos hM0 (lt_of_lt_of_le (by decide) (le_max_right M 2)))).trans_le hN
  have hz : 1 ≤ z := by simpa only [z, Nat.le_sqrt', one_pow] using hN1
  refine ⟨optimalWeight s z, optimalWeight_one hz, abs_optimalWeight_le hz, ?_, ?_⟩
  · intro d hd
    by_contra hne
    apply hd
    have hmem : d ∈ cutoff s z := by
      by_contra hc
      exact hne (optimalWeight_off hc)
    have hdP : d ∣ sieveProduct M z := (mem_cutoff.mp hmem).1
    have hsf := (squarefree_sieveProduct M z).squarefree_of_dvd hdP
    have hgood (p : ℕ) (hp : p ∈ d.primeFactors) : p ∈ sievePrimes M z :=
      mem_sievePrimes_of_prime_dvd (Nat.prime_of_mem_primeFactors hp) ((Nat.dvd_of_mem_primeFactors hp).trans hdP)
    have hcop : W.Coprime d := by
      suffices W.Coprime (∏ p ∈ d.primeFactors, p) by rwa [Nat.prod_primeFactors_of_squarefree hsf] at this
      apply Nat.coprime_prod_right_iff.mpr
      intro p hp
      exact ((Nat.prime_of_mem_primeFactors hp).coprime_iff_not_dvd.mpr
        (fun hpW => (mem_sievePrimes.mp (hgood p hp)).2.2 (hpW.trans hWM))).symm
    exact ⟨hsf, hcop.symm⟩
  · change Real.log ((N : ℝ) + 2) ^ 2 *
      (∑ d ∈ Icc 1 z, ∑ e ∈ Icc 1 z, optimalWeight s z d * optimalWeight s z e *
        (fun n : ℕ => (2 : ℝ) ^ n.primeFactors.card / (n : ℝ)) (d.lcm e)) ≤ _
    have hK (d : ℕ) (hd : d ∣ s.prodPrimes) :
        (fun n : ℕ => (2 : ℝ) ^ n.primeFactors.card / (n : ℝ)) d = s.nu d :=
      (density_eq_two_pow ((squarefree_sieveProduct M z).squarefree_of_dvd hd)).symm
    rw [mainSum_as_Icc _ (fun _ => optimalWeight_off) _ hK, mainSum_optimalWeight hz]
    rw [mul_one_div, div_le_iff₀ (sieveMass_pos hz)]
    have hL := mass_log_bound hM0 hM2 hN
    rw [div_pow, div_le_iff₀ (sq_pos_of_pos hC)] at hL
    exact hL.trans_eq (mul_comm _ _)

end SelbergWeights

theorem OMA.solution : OMA.R_HardyLittlewood_first_hardy_littlewood_conjecture_R2_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.H1 := SelbergWeights.stepWeights

