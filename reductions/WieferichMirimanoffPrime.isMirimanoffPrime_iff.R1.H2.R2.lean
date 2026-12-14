import OMAReductions.R_WieferichMirimanoffPrime_isMirimanoffPrime_iff_R1

-- Reduction WieferichMirimanoffPrime.isMirimanoffPrime_iff.R1.H2.R2 of step WieferichMirimanoffPrime.isMirimanoffPrime_iff.R1.H2
-- Credit: @Eloitor

/-!
# Mirimanoff primes and unsigned Stirling numbers

For every prime p > 3, put n = ⌊p/3⌋. We prove that p is Mirimanoff
if and only if p divides c(n+1, 2). The two remaining problems concern
the prime factors 3n+1 and 3n+2 of the same sequence of integers.

The proof derives Lerch's weighted sum criterion for every base 1 ≤ a < p
from a product modulo p². For a = 3, reflection reduces the sum to -2 Hₙ
modulo p (compare J. B. Dobson, arXiv:1103.3907, §3.1, equation (24b)).
The Stirling recurrence gives c(n+1, 2) = n! Hₙ, with n! a unit modulo p.
-/

namespace OMA.R_WieferichMirimanoffPrime_isMirimanoffPrime_iff_R1_H2_R2

open Finset

/- Split by the two possible residues modulo three. -/
def H1 : Prop := ∀ n : ℕ, 970000000000000 ≤ 3*n+1 → (3*n+1).Prime →
    ¬ (3*n+1) ∣ Nat.stirlingFirst (n+1) 2

def H2 : Prop := ∀ n : ℕ, 970000000000000 ≤ 3*n+2 → (3*n+2).Prime →
    ¬ (3*n+2) ∣ Nat.stirlingFirst (n+1) 2

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/2f52d550c3075b4e38624fc69d743235682d3ccf/proofs/oeis-a246133.R1.H2.R1.H2.R1.H2.lean#L18-L26 (via LTS Wiki)
lemma prod_one_add_of_sq_zero {R ι : Type*} [CommRing R] (ε : R) (h : ε ^ 2 = 0)
    (s : Finset ι) (b : ι → R) :
    ∏ k ∈ s, (1 + ε * b k) = 1 + ε * ∑ k ∈ s, b k := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.sum_insert ha, ih]
    linear_combination (b a * ∑ k ∈ s, b k) * h

variable {p : ℕ} [hp : Fact p.Prime]

lemma small_ne {k : ℕ} (hk : k ∈ Ico 1 p) : (k : ZMod p) ≠ 0 := by
  obtain ⟨hl, hu⟩ := mem_Ico.mp hk
  exact fun h => (Nat.not_dvd_of_pos_of_lt hl hu) ((ZMod.natCast_eq_zero_iff k p).mp h)

lemma small_unit {k : ℕ} (hk : k ∈ Ico 1 p) : IsUnit (k : ZMod (p^2)) := by
  obtain ⟨hl, hu⟩ := mem_Ico.mp hk
  exact (ZMod.isUnit_natCast_iff_not_dvd_pow hp.out (by decide : 0 < 2)).mpr
    (Nat.not_dvd_of_pos_of_lt hl hu)

lemma residue_mem {a k : ℕ} (ha : a ∈ Ico 1 p) (hk : k ∈ Ico 1 p) :
    a*k % p ∈ Ico 1 p := by
  refine mem_Ico.mpr ⟨Nat.pos_of_ne_zero ?_, Nat.mod_lt _ hp.out.pos⟩
  intro h
  have he : ((a*k % p : ℕ) : ZMod p) = 0 := by rw [h, Nat.cast_zero]
  rw [ZMod.natCast_mod, Nat.cast_mul] at he
  exact mul_ne_zero (small_ne ha) (small_ne hk) he

lemma residue_prod {a : ℕ} (ha : a ∈ Ico 1 p) :
    (∏ k ∈ Ico 1 p, ((a*k % p : ℕ) : ZMod (p^2))) =
    ∏ k ∈ Ico 1 p, (k : ZMod (p^2)) := by
  have hi : Set.InjOn (fun k => a*k % p) ↑(Ico 1 p) := by
    intro i hi j hj he
    have eq : ((a*i : ℕ) : ZMod p) = ((a*j : ℕ) : ZMod p) :=
      (ZMod.natCast_eq_natCast_iff _ _ _).mpr he
    rw [Nat.cast_mul, Nat.cast_mul] at eq
    have hv := congrArg ZMod.val (mul_left_cancel₀ (small_ne ha) eq)
    rwa [ZMod.val_natCast_of_lt (mem_Ico.mp hi).2,
         ZMod.val_natCast_of_lt (mem_Ico.mp hj).2] at hv
  have hm : Set.MapsTo (fun k => a*k % p) ↑(Ico 1 p) ↑(Ico 1 p) :=
    fun _ hk => residue_mem ha hk
  exact prod_nbij _ (fun _ hk => hm hk) hi
    (surjOn_of_injOn_of_card_le _ hm hi le_rfl) (fun _ _ => rfl)

/-- Expanding the product of a*k = r + p*q modulo p² gives Lerch's formula.
The r are a permutation of the nonzero residues, so their product cancels. -/
lemma lerch_product {a : ℕ} (ha : a ∈ Ico 1 p) :
    (a : ZMod (p^2))^(p-1) = 1 + (p : ZMod (p^2)) *
      ∑ k ∈ Ico 1 p, ((a*k/p : ℕ) : ZMod (p^2)) * ((a*k%p : ℕ) : ZMod (p^2))⁻¹ := by
  have hu : IsUnit (∏ k ∈ Ico 1 p, (k : ZMod (p^2))) :=
    IsUnit.prod_iff.mpr fun _ hk => small_unit hk
  have hs : (p : ZMod (p^2))^2 = 0 := by rw [← Nat.cast_pow, ZMod.natCast_self]
  apply hu.mul_right_cancel
  rw [← prod_one_add_of_sq_zero _ hs, ← Nat.card_Ico 1 p, ← prod_const]
  conv_rhs => rw [← residue_prod ha]
  rw [← prod_mul_distrib, ← prod_mul_distrib]
  refine prod_congr rfl fun k hk => ?_
  have hi := ZMod.inv_mul_of_unit _ (small_unit (residue_mem ha hk))
  rw [add_mul, one_mul, mul_assoc (p : ZMod (p^2)), mul_assoc, hi, mul_one]
  simpa only [Nat.cast_add, Nat.cast_mul] using
    congrArg (fun x : ℕ => (x : ZMod (p^2))) (Nat.mod_add_div (a*k) p).symm

lemma p_mul_zero (x : ZMod (p^2)) :
    (p : ZMod (p^2)) * x = 0 ↔
    ZMod.castHom (dvd_pow_self p (by decide : 2 ≠ 0)) (ZMod p) x = 0 := by
  obtain ⟨n, rfl⟩ : ∃ n : ℕ, (n : ZMod (p^2)) = x := ⟨x.val, ZMod.natCast_zmod_val x⟩
  rw [map_natCast, ← Nat.cast_mul, ZMod.natCast_eq_zero_iff, ZMod.natCast_eq_zero_iff,
    pow_two, mul_dvd_mul_iff_left hp.out.ne_zero]

/-- The weighted reciprocal sum detects Wieferich primes to any base a in [1,p). -/
theorem lerch_criterion {a : ℕ} (ha : a ∈ Ico 1 p) :
    IsWieferichPrimeBase a p ↔
    (∑ k ∈ Ico 1 p, ((a*k/p : ℕ) : ZMod p) * (k : ZMod p)⁻¹) = 0 := by
  let π := ZMod.castHom (dvd_pow_self p (by decide : 2 ≠ 0)) (ZMod p)
  have he : ∀ k ∈ Ico 1 p,
      π (((a*k/p : ℕ) : ZMod (p^2)) * ((a*k%p : ℕ) : ZMod (p^2))⁻¹) =
      (a : ZMod p)⁻¹ * (((a*k/p : ℕ) : ZMod p) * (k : ZMod p)⁻¹) := by
    intro k hk
    have hu := ZMod.mul_inv_of_unit _ (small_unit (residue_mem ha hk))
    have hi := congrArg π hu
    rw [map_mul, map_one, map_natCast, ZMod.natCast_mod, Nat.cast_mul] at hi
    rw [map_mul, map_natCast, ← inv_eq_of_mul_eq_one_right hi, mul_inv_rev]
    ring
  have haz : a ≠ 0 := Nat.ne_of_gt (mem_Ico.mp ha).1
  rw [isWieferichPrimeBase_iff_pow_modEq haz, and_iff_right hp.out,
    ← ZMod.natCast_eq_natCast_iff, Nat.cast_pow, Nat.cast_one, lerch_product ha,
    add_eq_left, p_mul_zero, map_sum, sum_congr rfl he, ← mul_sum, mul_eq_zero,
    or_iff_right (inv_ne_zero (small_ne ha))]

lemma reflect_sum (f : ℕ → ZMod p) :
    (∑ k ∈ Ico 1 p, f (p-k)) = ∑ k ∈ Ico 1 p, f k := by
  refine sum_nbij' (fun k => p-k) (fun k => p-k) ?_ ?_ ?_ ?_ (fun _ _ => rfl) <;>
    simp only [mem_Ico] <;> intros <;> omega

lemma reflect_inv {k : ℕ} (hk : k ∈ Ico 1 p) :
    ((p-k : ℕ) : ZMod p)⁻¹ = -(k : ZMod p)⁻¹ := by
  rw [Nat.cast_sub (mem_Ico.mp hk).2.le, ZMod.natCast_self, zero_sub, inv_neg]

lemma third_sum (h : 3 < p) :
    (∑ k ∈ Ico 1 p, ((3*k/p : ℕ) : ZMod p) * (k : ZMod p)⁻¹) =
      -2 * ∑ k ∈ Icc 1 (p/3), (k : ZMod p)⁻¹ := by
  have h3 : p % 3 ≠ 0 := by
    intro hz
    have he := (Nat.prime_dvd_prime_iff_eq Nat.prime_three hp.out).mp
      (Nat.dvd_of_mod_eq_zero hz)
    omega
  have h2 : (2 : ZMod p) ≠ 0 := by
    exact_mod_cast small_ne (p := p) (k := 2) (mem_Ico.mpr ⟨by decide, by omega⟩)
  have hall : (∑ k ∈ Ico 1 p, (k : ZMod p)⁻¹) = 0 := by
    have hr := reflect_sum (p := p) (fun k => (k : ZMod p)⁻¹)
    have hz : (∑ k ∈ Ico 1 p, (k : ZMod p)⁻¹) = ∑ k ∈ Ico 1 p, -(k : ZMod p)⁻¹ :=
      hr.symm.trans (sum_congr rfl fun _ hk => reflect_inv hk)
    rw [sum_neg_distrib] at hz
    apply (mul_eq_zero.mp (show (2 : ZMod p) * (∑ k ∈ Ico 1 p, (k : ZMod p)⁻¹) = 0 from
      by linear_combination hz)).resolve_left h2
  let f : ℕ → ZMod p := fun i => if i ≤ p/3 then (i : ZMod p)⁻¹ else 0
  have hf : (∑ k ∈ Ico 1 p, f k) = ∑ k ∈ Icc 1 (p/3), (k : ZMod p)⁻¹ := by
    have hs : (Ico 1 p).filter (fun k => k ≤ p/3) = Icc 1 (p/3) := by
      ext k
      simp only [mem_filter, mem_Ico, mem_Icc]
      omega
    unfold f
    rw [← sum_filter, hs]
  have hw : ∀ k ∈ Ico 1 p,
      ((3*k/p : ℕ) : ZMod p) * (k : ZMod p)⁻¹ = (k : ZMod p)⁻¹ - f k - f (p-k) := by
    intro k hk
    have hk' := mem_Ico.mp hk
    have hq : 3*k/p = if k ≤ p/3 then 0 else if p-k ≤ p/3 then 2 else 1 := by
      split
      · exact Nat.div_eq_of_lt (by omega)
      split
      · apply Nat.div_eq_of_lt_le <;> omega
      · apply Nat.div_eq_of_lt_le <;> omega
    unfold f
    rw [hq, reflect_inv hk]
    split_ifs <;> first | omega | norm_num <;> ring
  rw [sum_congr rfl hw, sum_sub_distrib, sum_sub_distrib, hall, reflect_sum f, hf]
  ring

/-- Clearing the denominators of the harmonic sum counts two-cycle permutations. -/
lemma stirling_harmonic (n : ℕ) (hn : n < p) :
    (Nat.stirlingFirst (n+1) 2 : ZMod p) =
      (n.factorial : ZMod p) * ∑ k ∈ Icc 1 n, (k : ZMod p)⁻¹ := by
  induction n with
  | zero => simp [Nat.stirlingFirst_eq_zero_of_lt (by decide : 1 < 2)]
  | succ n ih =>
    have hn0 := small_ne (k := n+1) (p := p) (mem_Ico.mpr ⟨by omega, hn⟩)
    rw [Nat.stirlingFirst_succ_succ (n+1) 1, Nat.stirlingFirst_one_right,
      Nat.cast_add, Nat.cast_mul, ih (by omega), Nat.factorial_succ,
      Nat.cast_mul, sum_Icc_succ_top (by omega)]
    linear_combination -(n.factorial : ZMod p) * mul_inv_cancel₀ hn0

/-- A base-three Wieferich criterion in terms of a single unsigned Stirling number. -/
theorem mirimanoff_iff_stirling (h : 3 < p) :
    IsMirimanoffPrime p ↔ p ∣ Nat.stirlingFirst (p/3+1) 2 := by
  have hn : p/3 < p := by omega
  have hf : ((p/3).factorial : ZMod p) ≠ 0 := by
    rw [Ne, ZMod.natCast_eq_zero_iff, hp.out.dvd_factorial]
    omega
  have h2 : (2 : ZMod p) ≠ 0 := by
    exact_mod_cast small_ne (p := p) (k := 2) (mem_Ico.mpr ⟨by decide, by omega⟩)
  change IsWieferichPrimeBase 3 p ↔ _
  rw [lerch_criterion (a := 3) (mem_Ico.mpr ⟨by decide, h⟩), third_sum h,
    ← ZMod.natCast_eq_zero_iff, stirling_harmonic _ hn, mul_eq_zero,
    or_iff_right (neg_ne_zero.mpr h2), mul_eq_zero, or_iff_right hf]

theorem main : H1 → H2 → OMA.R_WieferichMirimanoffPrime_isMirimanoffPrime_iff_R1.H2 := by
  intro h1 h2 p h hm
  let : Fact p.Prime := ⟨hm.prime⟩
  have hd := (mirimanoff_iff_stirling (p := p) (by omega)).mp hm
  have h3 : p % 3 ≠ 0 := by
    intro hz
    have := (Nat.prime_dvd_prime_iff_eq Nat.prime_three hm.prime).mp
      (Nat.dvd_of_mod_eq_zero hz)
    omega
  rcases (show 3*(p/3)+1 = p ∨ 3*(p/3)+2 = p by omega) with he | he
  · have hh := h1 (p/3)
    rw [he] at hh
    exact hh h hm.prime hd
  · have hh := h2 (p/3)
    rw [he] at hh
    exact hh h hm.prime hd

end OMA.R_WieferichMirimanoffPrime_isMirimanoffPrime_iff_R1_H2_R2
