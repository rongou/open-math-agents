import OMAReductions.R_wp_sister_beiter_conjecture_R1

-- Step wp-sister-beiter-conjecture.R1.H3: hypothesis H3 of reduction wp-sister-beiter-conjecture.R1.
-- Vendors the merged root proof proofs/wp-sister-beiter-conjecture.lean verbatim (OMA.solution -> OMA.root;
-- statement import dropped because OMAReductions.R_wp_sister_beiter_conjecture_R1 already imports it).
-- All credit for the mathematics goes to the original proof author. 
open Polynomial Finset
open OMA.S_wp_sister_beiter_conjecture

namespace OMA.S_wp_sister_beiter_conjecture_Proof

section ModInv

private def invMod (a m : ℕ) : ℕ :=
  ((a : ZMod m)⁻¹).val

private lemma invMod_lt {a m : ℕ} (hm : 1 < m) : invMod a m < m := by
  have : NeZero m := ⟨by omega⟩
  exact ZMod.val_lt _

private lemma mul_invMod_mod {a m : ℕ} (hm : 1 < m) (hcop : Nat.Coprime a m) :
    (a * invMod a m) % m = 1 := by
  have : NeZero m := ⟨by omega⟩
  have : Fact (1 < m) := ⟨hm⟩
  have hu : IsUnit (a : ZMod m) := (ZMod.isUnit_iff_coprime a m).mpr hcop
  have h1 : ((a * invMod a m : ℕ) : ZMod m) = (1 : ZMod m) := by
    push_cast [invMod]
    rw [ZMod.natCast_zmod_val, ZMod.mul_inv_of_unit _ hu]
  have h2 := congrArg ZMod.val h1
  rw [ZMod.val_natCast, ZMod.val_one] at h2
  exact h2

private lemma invMod_pos {a m : ℕ} (hm : 1 < m) (hcop : Nat.Coprime a m) :
    0 < invMod a m := by
  by_contra h
  have h0 : invMod a m = 0 := by omega
  have h1 := mul_invMod_mod hm hcop
  rw [h0, mul_zero, Nat.zero_mod] at h1
  omega

private lemma invMod_eq_of_mul_mod {a m x : ℕ} (hm : 1 < m) (hcop : Nat.Coprime a m)
    (hx : x < m) (hmod : (a * x) % m = 1) : x = invMod a m := by
  have : NeZero m := ⟨by omega⟩
  have hu : IsUnit (a : ZMod m) := (ZMod.isUnit_iff_coprime a m).mpr hcop
  have hax : (a : ZMod m) * (x : ZMod m) = 1 := by
    have : ((a * x : ℕ) : ZMod m) = ((1 : ℕ) : ZMod m) := by
      rw [ZMod.natCast_eq_natCast_iff', hmod, Nat.mod_eq_of_lt hm]
    simpa using this
  have hx_eq : (x : ZMod m) = (a : ZMod m)⁻¹ := by
    calc (x : ZMod m) = (a : ZMod m)⁻¹ * ((a : ZMod m) * (x : ZMod m)) := by
          rw [← mul_assoc, ZMod.inv_mul_of_unit _ hu, one_mul]
      _ = (a : ZMod m)⁻¹ := by rw [hax, mul_one]
  have hval := congrArg ZMod.val hx_eq
  rw [ZMod.val_natCast_of_lt hx] at hval
  exact hval

private lemma pq_inv_identity {p q : ℕ} (hp : 1 < p) (hq : 1 < q) (hcop : Nat.Coprime p q) :
    p * invMod p q + q * invMod q p = p * q + 1 := by
  set x := p * invMod p q + q * invMod q p with hx_def
  have h1 := invMod_pos hq hcop
  have h2 := invMod_pos hp hcop.symm
  have h3 := invMod_lt (a := p) hq
  have h4 := invMod_lt (a := q) hp
  have hp_le : p ≤ p * invMod p q := Nat.le_mul_of_pos_right p h1
  have hq_le : q ≤ q * invMod q p := Nat.le_mul_of_pos_right q h2
  have hlt1 : 1 < x := by omega
  have hp_lt : p * invMod p q < p * q := Nat.mul_lt_mul_of_pos_left h3 (by omega)
  have hq_lt : q * invMod q p < q * p := Nat.mul_lt_mul_of_pos_left h4 (by omega)
  have hlt2 : x < 2 * (p * q) := by
    have : q * p = p * q := mul_comm q p
    omega
  have hmodp : x % p = 1 := by
    have hq1 := mul_invMod_mod hp hcop.symm
    have : x = q * invMod q p + p * invMod p q := by rw [hx_def]; ring
    rw [this, Nat.add_mul_mod_self_left, hq1]
  have hmodq : x % q = 1 := by
    have hp1 := mul_invMod_mod hq hcop
    rw [hx_def, Nat.add_mul_mod_self_left, hp1]
  have hdvd_p : p ∣ (x - 1) := by
    have := Nat.div_add_mod x p
    rw [hmodp] at this
    exact ⟨x / p, by omega⟩
  have hdvd_q : q ∣ (x - 1) := by
    have := Nat.div_add_mod x q
    rw [hmodq] at this
    exact ⟨x / q, by omega⟩
  obtain ⟨k, hk⟩ := hcop.mul_dvd_of_dvd_of_dvd hdvd_p hdvd_q
  have hk_ne0 : k ≠ 0 := by
    intro hk0
    rw [hk0, mul_zero] at hk
    omega
  have hk_lt2 : k < 2 := by
    by_contra hk2
    have hge : 2 ≤ k := by omega
    have := Nat.mul_le_mul_left (p * q) hge
    omega
  have hk1 : k = 1 := by omega
  rw [hk1, mul_one] at hk
  omega

private lemma invMod_neg_mod {a b m : ℕ} (hm : 1 < m) (ha : Nat.Coprime a m)
    (hb : Nat.Coprime b m) (hsum : (a + b) % m = 0) :
    invMod b m = m - invMod a m := by
  have : NeZero m := ⟨by omega⟩
  have : Fact (1 < m) := ⟨hm⟩
  have hlt := invMod_lt (a := a) hm
  have hpos := invMod_pos hm ha
  have hu : IsUnit (a : ZMod m) := (ZMod.isUnit_iff_coprime a m).mpr ha
  have hab : (a : ZMod m) + (b : ZMod m) = 0 := by
    have : ((a + b : ℕ) : ZMod m) = ((0 : ℕ) : ZMod m) := by
      rw [ZMod.natCast_eq_natCast_iff', hsum, Nat.zero_mod]
    simpa using this
  have hb_eq : (b : ZMod m) = -(a : ZMod m) := eq_neg_of_add_eq_zero_right hab
  have hsub : ((m - invMod a m : ℕ) : ZMod m) = -((invMod a m : ℕ) : ZMod m) := by
    rw [Nat.cast_sub hlt.le, ZMod.natCast_self, zero_sub]
  have hmul : ((b * (m - invMod a m) : ℕ) : ZMod m) = 1 := by
    rw [Nat.cast_mul, hb_eq, hsub, neg_mul_neg]
    simp only [invMod, ZMod.natCast_zmod_val, ZMod.mul_inv_of_unit _ hu]
  have hmod : (b * (m - invMod a m)) % m = 1 := by
    have hv := congrArg ZMod.val hmul
    rwa [ZMod.val_natCast, ZMod.val_one] at hv
  exact (invMod_eq_of_mul_mod hm hb (by omega) hmod).symm

end ModInv

section Q2Poly

private noncomputable def Q2 (p q : ℕ) : ℤ[X] :=
  (∑ u ∈ range (invMod p q), X ^ (u * p)) * (∑ v ∈ range (invMod q p), X ^ (v * q)) -
  X * (∑ u ∈ range (q - invMod p q), X ^ (u * p)) *
      (∑ v ∈ range (p - invMod q p), X ^ (v * q))

private lemma geom_sum_X_pow_mul (n d : ℕ) :
    (∑ i ∈ range n, (X : ℤ[X]) ^ (i * d)) * (X ^ d - 1) = X ^ (n * d) - 1 := by
  have h1 : (∑ i ∈ range n, (X : ℤ[X]) ^ (i * d)) = ∑ i ∈ range n, ((X : ℤ[X]) ^ d) ^ i := by
    refine sum_congr rfl fun i _ => ?_
    rw [← pow_mul, mul_comm]
  rw [h1, geom_sum_mul, ← pow_mul, mul_comm]

private lemma Q2_mul_eq {p q : ℕ} (hp : 1 < p) (hq : 1 < q) (hcop : Nat.Coprime p q) :
    Q2 p q * (X ^ p - 1) * (X ^ q - 1) = (X ^ (p * q) - 1) * (X - 1) := by
  have hpq := pq_inv_identity hp hq hcop
  have hlt1 := invMod_lt (a := p) hq
  have hlt2 := invMod_lt (a := q) hp
  set a := invMod p q
  set b := invMod q p
  set SA : ℤ[X] := ∑ u ∈ range a, X ^ (u * p)
  set SB : ℤ[X] := ∑ v ∈ range b, X ^ (v * q)
  set SC : ℤ[X] := ∑ u ∈ range (q - a), X ^ (u * p)
  set SD : ℤ[X] := ∑ v ∈ range (p - b), X ^ (v * q)
  have hA : SA * (X ^ p - 1) = X ^ (a * p) - 1 := geom_sum_X_pow_mul a p
  have hB : SB * (X ^ q - 1) = X ^ (b * q) - 1 := geom_sum_X_pow_mul b q
  have hC : SC * (X ^ p - 1) = X ^ ((q - a) * p) - 1 := geom_sum_X_pow_mul (q - a) p
  have hD : SD * (X ^ q - 1) = X ^ ((p - b) * q) - 1 := geom_sum_X_pow_mul (p - b) q
  have h1 : a * p + b * q = p * q + 1 := by linarith
  have h2 : (q - a) * p + 1 = b * q := by
    have : (q - a) * p + a * p = q * p := by rw [← add_mul, Nat.sub_add_cancel hlt1.le]
    nlinarith
  have h3 : (p - b) * q + 1 = a * p := by
    have : (p - b) * q + b * q = p * q := by rw [← add_mul, Nat.sub_add_cancel hlt2.le]
    nlinarith
  have h4 : (q - a) * p + (p - b) * q + 1 = p * q := by omega
  have hLHS : Q2 p q * (X ^ p - 1) * (X ^ q - 1) =
      (X ^ (a * p) - 1) * (X ^ (b * q) - 1) -
      X * (X ^ ((q - a) * p) - 1) * (X ^ ((p - b) * q) - 1) := by
    change (SA * SB - X * SC * SD) * (X ^ p - 1) * (X ^ q - 1) = _
    calc (SA * SB - X * SC * SD) * (X ^ p - 1) * (X ^ q - 1)
        = (SA * (X ^ p - 1)) * (SB * (X ^ q - 1)) -
          X * (SC * (X ^ p - 1)) * (SD * (X ^ q - 1)) := by ring
      _ = (X ^ (a * p) - 1) * (X ^ (b * q) - 1) -
          X * (X ^ ((q - a) * p) - 1) * (X ^ ((p - b) * q) - 1) := by rw [hA, hB, hC, hD]
  rw [hLHS]
  have e1 : (X : ℤ[X]) ^ (a * p) * X ^ (b * q) = X ^ (p * q) * X := by
    rw [← pow_add, h1, pow_succ]
  have e2 : (X : ℤ[X]) * (X ^ ((q - a) * p) * X ^ ((p - b) * q)) = X ^ (p * q) := by
    rw [← pow_add, mul_comm X, ← pow_succ, h4]
  have e3 : (X : ℤ[X]) * X ^ ((q - a) * p) = X ^ (b * q) := by
    rw [mul_comm X, ← pow_succ, h2]
  have e4 : (X : ℤ[X]) * X ^ ((p - b) * q) = X ^ (a * p) := by
    rw [mul_comm X, ← pow_succ, h3]
  linear_combination e1 - e2 + e3 + e4

private lemma double_sum_X_pow_coeff {p q : ℕ} (hq : 1 < q) (hcop : Nat.Coprime p q)
    (A B : ℕ) (hA : A ≤ q) (shift m : ℕ) :
    ((X : ℤ[X]) ^ shift * (∑ u ∈ range A, X ^ (u * p)) *
      (∑ v ∈ range B, X ^ (v * q))).coeff m =
      if ∃ u < A, ∃ v < B, shift + u * p + v * q = m then 1 else 0 := by
  have hexp : (X : ℤ[X]) ^ shift * (∑ u ∈ range A, X ^ (u * p)) *
      (∑ v ∈ range B, X ^ (v * q)) =
      ∑ u ∈ range A, ∑ v ∈ range B, (X : ℤ[X]) ^ (shift + u * p + v * q) := by
    rw [mul_sum (range A), sum_mul]
    refine sum_congr rfl fun u _ => ?_
    rw [mul_sum]
    refine sum_congr rfl fun v _ => ?_
    rw [← pow_add, ← pow_add]
  rw [hexp, finsetSum_coeff]
  simp_rw [finsetSum_coeff, coeff_X_pow]
  split_ifs with h
  · obtain ⟨u₀, hu₀, v₀, hv₀, hm₀⟩ := h
    rw [Finset.sum_eq_single u₀]
    · rw [Finset.sum_eq_single v₀]
      · simp [hm₀]
      · intro v _ hne
        simp only [ite_eq_right_iff, one_ne_zero, imp_false]
        intro heq
        have : v * q = v₀ * q := by omega
        exact hne (Nat.eq_of_mul_eq_mul_right (by omega) this)
      · intro hv0; exact (hv0 (mem_range.mpr hv₀)).elim
    · intro u hu hne
      refine Finset.sum_eq_zero fun v _ => ?_
      simp only [ite_eq_right_iff, one_ne_zero, imp_false]
      intro heq
      have h1 : u * p + v * q = u₀ * p + v₀ * q := by omega
      have hmod : (u * p) % q = (u₀ * p) % q := by
        have hL : (u * p + v * q) % q = (u * p) % q := by simp [Nat.add_mul_mod_self_right]
        have hR : (u₀ * p + v₀ * q) % q = (u₀ * p) % q := by simp [Nat.add_mul_mod_self_right]
        rw [← hL, ← hR, h1]
      have : NeZero q := ⟨by omega⟩
      have hzq : ((u : ZMod q) * (p : ZMod q)) = (u₀ : ZMod q) * (p : ZMod q) := by
        have : ((u * p : ℕ) : ZMod q) = ((u₀ * p : ℕ) : ZMod q) := by
          rw [ZMod.natCast_eq_natCast_iff']; exact hmod
        simpa using this
      have hup : IsUnit (p : ZMod q) := (ZMod.isUnit_iff_coprime p q).mpr hcop
      have hu_eq : (u : ZMod q) = (u₀ : ZMod q) := hup.mul_right_cancel hzq
      have hval := congrArg ZMod.val hu_eq
      rw [ZMod.val_natCast_of_lt (lt_of_lt_of_le (mem_range.mp hu) hA),
          ZMod.val_natCast_of_lt (lt_of_lt_of_le hu₀ hA)] at hval
      exact hne hval
    · intro hu0; exact (hu0 (mem_range.mpr hu₀)).elim
  · refine Finset.sum_eq_zero fun u hu => Finset.sum_eq_zero fun v hv => ?_
    simp only [ite_eq_right_iff, one_ne_zero, imp_false]
    intro heq
    exact h ⟨u, mem_range.mp hu, v, mem_range.mp hv, heq.symm⟩

private lemma Q2_coeff_formula {p q : ℕ} (hp : 1 < p) (hq : 1 < q) (hcop : Nat.Coprime p q)
    (m : ℕ) :
    (Q2 p q).coeff m =
      (if ∃ u < invMod p q, ∃ v < invMod q p, u * p + v * q = m then (1 : ℤ) else 0) -
      (if ∃ u < q, invMod p q ≤ u ∧
          ∃ v < p, invMod q p ≤ v ∧ u * p + v * q = m + p * q then (1 : ℤ) else 0) := by
  have hpq := pq_inv_identity hp hq hcop
  have hlt1 := invMod_lt (a := p) hq
  unfold Q2
  rw [coeff_sub]
  have h1 := double_sum_X_pow_coeff hq hcop (invMod p q) (invMod q p) hlt1.le 0 m
  simp only [pow_zero, one_mul, zero_add] at h1
  have h2 := double_sum_X_pow_coeff hq hcop (q - invMod p q) (p - invMod q p)
    (Nat.sub_le _ _) 1 m
  simp only [pow_one] at h2
  rw [h1, h2]
  congr 1
  refine if_congr ?_ rfl rfl
  constructor
  · rintro ⟨u', hu', v', hv', heq⟩
    refine ⟨u' + invMod p q, by omega, by omega, v' + invMod q p, by omega, by omega, ?_⟩
    nlinarith
  · rintro ⟨u, hu2, hu1, v, hv2, hv1, heq⟩
    refine ⟨u - invMod p q, by omega, v - invMod q p, by omega, ?_⟩
    have hu' : (u - invMod p q) * p + invMod p q * p = u * p := by
      rw [← add_mul, Nat.sub_add_cancel hu1]
    have hv' : (v - invMod q p) * q + invMod q p * q = v * q := by
      rw [← add_mul, Nat.sub_add_cancel hv1]
    nlinarith

private lemma Q2_pos_neg_disjoint {p q : ℕ} (hq : 1 < q) (hcop : Nat.Coprime p q)
    (m : ℕ) :
    ¬ ((∃ u < invMod p q, ∃ v < invMod q p, u * p + v * q = m) ∧
       (∃ u < q, invMod p q ≤ u ∧
          ∃ v < p, invMod q p ≤ v ∧ u * p + v * q = m + p * q)) := by
  rintro ⟨⟨u₁, hu₁, v₁, _, hm₁⟩, ⟨u₂, hu₂q, hu₂, v₂, _, _, hm₂⟩⟩
  have hmod : (u₁ * p) % q = (u₂ * p) % q := by
    have h1 : (u₁ * p + v₁ * q) % q = (u₁ * p) % q := by simp [Nat.add_mul_mod_self_right]
    have h2 : (u₂ * p + v₂ * q) % q = (u₂ * p) % q := by simp [Nat.add_mul_mod_self_right]
    have h3 : (m + p * q) % q = m % q := by simp [Nat.add_mul_mod_self_right]
    rw [← h1, hm₁, ← h3, ← hm₂, h2]
  have : NeZero q := ⟨by omega⟩
  have hzq : ((u₁ : ZMod q) * (p : ZMod q)) = (u₂ : ZMod q) * (p : ZMod q) := by
    have : ((u₁ * p : ℕ) : ZMod q) = ((u₂ * p : ℕ) : ZMod q) := by
      rw [ZMod.natCast_eq_natCast_iff']; exact hmod
    simpa using this
  have hup : IsUnit (p : ZMod q) := (ZMod.isUnit_iff_coprime p q).mpr hcop
  have hu_eq : (u₁ : ZMod q) = (u₂ : ZMod q) := hup.mul_right_cancel hzq
  have hval := congrArg ZMod.val hu_eq
  rw [ZMod.val_natCast_of_lt (lt_trans hu₁ (invMod_lt hq)), ZMod.val_natCast_of_lt hu₂q] at hval
  omega

private lemma Q2_coeff_eq_one_iff {p q : ℕ} (hp : 1 < p) (hq : 1 < q) (hcop : Nat.Coprime p q)
    (m : ℕ) :
    (Q2 p q).coeff m = 1 ↔ ∃ u < invMod p q, ∃ v < invMod q p, u * p + v * q = m := by
  rw [Q2_coeff_formula hp hq hcop m]
  have hdisj := Q2_pos_neg_disjoint hq hcop m
  split_ifs <;> simp_all

private lemma Q2_coeff_eq_neg_one_iff {p q : ℕ} (hp : 1 < p) (hq : 1 < q) (hcop : Nat.Coprime p q)
    (m : ℕ) :
    (Q2 p q).coeff m = -1 ↔
      ∃ u < q, invMod p q ≤ u ∧
        ∃ v < p, invMod q p ≤ v ∧ u * p + v * q = m + p * q := by
  rw [Q2_coeff_formula hp hq hcop m]
  have hdisj := Q2_pos_neg_disjoint hq hcop m
  split_ifs <;> simp_all

private lemma Q2_coeff_abs_le_one {p q : ℕ} (hp : 1 < p) (hq : 1 < q) (hcop : Nat.Coprime p q)
    (m : ℕ) : |(Q2 p q).coeff m| ≤ 1 := by
  rw [Q2_coeff_formula hp hq hcop m]
  split_ifs <;> norm_num

private lemma Q2_coeff_eq_zero_of_ge {p q : ℕ} (hp : 1 < p) (hq : 1 < q) (hcop : Nat.Coprime p q)
    {m : ℕ} (hm : p * q ≤ m) : (Q2 p q).coeff m = 0 := by
  have hpq := pq_inv_identity hp hq hcop
  rw [Q2_coeff_formula hp hq hcop m]
  have h1 : ¬ ∃ u < invMod p q, ∃ v < invMod q p, u * p + v * q = m := by
    rintro ⟨u, hu, v, hv, heq⟩
    have hpos1 := invMod_pos hq hcop
    have hpos2 := invMod_pos hp hcop.symm
    have hle1 : u * p ≤ (invMod p q - 1) * p := Nat.mul_le_mul_right p (by omega)
    have hle2 : v * q ≤ (invMod q p - 1) * q := Nat.mul_le_mul_right q (by omega)
    have hmul1 : (invMod p q - 1) * p + p = invMod p q * p := by
      rw [Nat.sub_mul, one_mul, Nat.sub_add_cancel (Nat.le_mul_of_pos_left p hpos1)]
    have hmul2 : (invMod q p - 1) * q + q = invMod q p * q := by
      rw [Nat.sub_mul, one_mul, Nat.sub_add_cancel (Nat.le_mul_of_pos_left q hpos2)]
    nlinarith
  have h2 : ¬ ∃ u < q, invMod p q ≤ u ∧
      ∃ v < p, invMod q p ≤ v ∧ u * p + v * q = m + p * q := by
    rintro ⟨u, hu, _, v, hv, _, heq⟩
    nlinarith
  rw [if_neg h1, if_neg h2, sub_self]

private lemma X_pow_sub_one_ne_zero {m : ℕ} (hm : 0 < m) : (X : ℤ[X]) ^ m - 1 ≠ 0 := by
  intro h0
  have := congrArg (fun f : ℤ[X] => f.coeff 0) h0
  simp [hm.ne'.symm] at this

private lemma cyclotomic_mul_prime_eq_Q2 {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hne : p ≠ q) :
    cyclotomic (p * q) ℤ = Q2 p q := by
  have hcop : Nat.Coprime p q := (Nat.coprime_primes hp hq).mpr hne
  have hdiv : (p * q).divisors = {1, p, q, p * q} := by
    ext d
    simp only [Nat.mem_divisors, mem_insert, mem_singleton]
    constructor
    · rintro ⟨hd, _⟩
      rcases (Nat.dvd_mul.mp hd) with ⟨a, b, ha, hb, rfl⟩
      rcases hp.eq_one_or_self_of_dvd a ha with rfl | rfl <;>
        rcases hq.eq_one_or_self_of_dvd b hb with rfl | rfl <;> simp
    · rintro (rfl | rfl | rfl | rfl)
      · exact ⟨one_dvd _, mul_ne_zero hp.ne_zero hq.ne_zero⟩
      · exact ⟨dvd_mul_right _ _, mul_ne_zero hp.ne_zero hq.ne_zero⟩
      · exact ⟨dvd_mul_left _ _, mul_ne_zero hp.ne_zero hq.ne_zero⟩
      · exact ⟨dvd_rfl, mul_ne_zero hp.ne_zero hq.ne_zero⟩
  have hprod := prod_cyclotomic_eq_X_pow_sub_one (mul_pos hp.pos hq.pos) ℤ
  rw [hdiv] at hprod
  have h1p : (1 : ℕ) ≠ p := hp.ne_one.symm
  have h1q : (1 : ℕ) ≠ q := hq.ne_one.symm
  have h1pq : (1 : ℕ) ≠ p * q := by nlinarith [hp.two_le, hq.two_le]
  have hp_pq : p ≠ p * q := by nlinarith [hp.two_le, hq.two_le]
  have hq_pq : q ≠ p * q := by nlinarith [hp.two_le, hq.two_le]
  rw [prod_insert (by simp [h1p, h1q, h1pq]),
      prod_insert (by simp [hne, hp_pq]),
      prod_insert (by simp [hq_pq]),
      prod_singleton, cyclotomic_one] at hprod
  have : Fact p.Prime := ⟨hp⟩
  have : Fact q.Prime := ⟨hq⟩
  have hcp := cyclotomic_prime_mul_X_sub_one ℤ p
  have hcq := cyclotomic_prime_mul_X_sub_one ℤ q
  have hrel : cyclotomic (p * q) ℤ * (X ^ p - 1) * (X ^ q - 1) =
      (X ^ (p * q) - 1) * (X - 1) := by
    calc cyclotomic (p * q) ℤ * (X ^ p - 1) * (X ^ q - 1)
        = cyclotomic (p * q) ℤ * (cyclotomic p ℤ * (X - 1)) * (cyclotomic q ℤ * (X - 1)) := by
          rw [hcp, hcq]
      _ = ((X - 1) * (cyclotomic p ℤ * (cyclotomic q ℤ * cyclotomic (p * q) ℤ))) * (X - 1) := by
          ring
      _ = (X ^ (p * q) - 1) * (X - 1) := by rw [hprod]
  have hQ2 := Q2_mul_eq hp.one_lt hq.one_lt hcop
  exact mul_right_cancel₀ (X_pow_sub_one_ne_zero hp.pos)
    (mul_right_cancel₀ (X_pow_sub_one_ne_zero hq.pos) (hrel.trans hQ2.symm))

end Q2Poly

section EqualPrimes

private lemma cyclotomic_prime_pow_coeff_abs_le_one {p k : ℕ} (hp : p.Prime) (i : ℕ) :
    |(cyclotomic (p ^ (k + 1)) ℤ).coeff i| ≤ 1 := by
  rw [cyclotomic_prime_pow_eq_geom_sum hp, finsetSum_coeff]
  have hrew : ∑ x ∈ range p, (((X : ℤ[X]) ^ p ^ k) ^ x).coeff i =
      ∑ x ∈ range p, ((X : ℤ[X]) ^ (x * p ^ k)).coeff i := by
    refine sum_congr rfl fun x _ => ?_
    rw [← pow_mul, mul_comm]
  rw [hrew]
  simp_rw [coeff_X_pow]
  by_cases h : ∃ x ∈ range p, x * p ^ k = i
  · obtain ⟨x₀, hx₀, rfl⟩ := h
    rw [Finset.sum_eq_single x₀]
    · simp
    · intro x _ hne
      simp only [ite_eq_right_iff, one_ne_zero, imp_false]
      intro heq
      exact hne (Nat.eq_of_mul_eq_mul_right (pow_pos hp.pos k) heq.symm)
    · intro h0; exact (h0 hx₀).elim
  · rw [Finset.sum_eq_zero]
    · norm_num
    · intro x hx
      simp only [ite_eq_right_iff, one_ne_zero, imp_false]
      intro heq
      exact h ⟨x, hx, heq.symm⟩

private lemma equal_primes_bound {p q r : ℕ} (hp : p.Prime) (hq : q.Prime) (hr : r.Prime)
    (hp3 : 3 ≤ p) (heq : p = q ∨ q = r) (i : ℕ) :
    3 * |(cyclotomic (p * q * r) ℤ).coeff i| ≤ 2 * (p : ℤ) := by
  suffices h1 : |(cyclotomic (p * q * r) ℤ).coeff i| ≤ 1 by omega
  rcases heq with rfl | rfl
  · by_cases hpr : p = r
    · subst hpr
      have hpow : p * p * p = p ^ (2 + 1) := by ring
      rw [hpow]
      exact cyclotomic_prime_pow_coeff_abs_le_one hp i
    · have hdvd : p ∣ p * r := dvd_mul_right p r
      have hmul : p * p * r = (p * r) * p := by ring
      rw [hmul, ← cyclotomic_expand_eq_cyclotomic hp hdvd ℤ, coeff_expand hp.pos]
      split_ifs
      · rw [cyclotomic_mul_prime_eq_Q2 hp hr hpr]
        exact Q2_coeff_abs_le_one hp.one_lt hr.one_lt ((Nat.coprime_primes hp hr).mpr hpr) _
      · norm_num
  · by_cases hpq : p = q
    · subst hpq
      have hpow : p * p * p = p ^ (2 + 1) := by ring
      rw [hpow]
      exact cyclotomic_prime_pow_coeff_abs_le_one hp i
    · have hdvd : q ∣ p * q := dvd_mul_left q p
      rw [← cyclotomic_expand_eq_cyclotomic hq hdvd ℤ, coeff_expand hq.pos]
      split_ifs
      · rw [cyclotomic_mul_prime_eq_Q2 hp hq hpq]
        exact Q2_coeff_abs_le_one hp.one_lt hq.one_lt ((Nat.coprime_primes hp hq).mpr hpq) _
      · norm_num

end EqualPrimes

section Q3Poly

private noncomputable def Q3 (p q r : ℕ) : ℤ[X] :=
  ∏ d ∈ (p * q * r).divisors.filter (fun d => ¬ d ∣ p * q ∧ ¬ d ∣ p * r ∧ ¬ d ∣ q * r),
    cyclotomic d ℤ

private lemma Q3_swap_qr (p q r : ℕ) : Q3 p q r = Q3 p r q := by
  unfold Q3
  have hm1 : p * q * r = p * r * q := by ring
  have hm2 : q * r = r * q := by ring
  rw [hm1]
  refine prod_congr ?_ fun _ _ => rfl
  ext d
  simp only [mem_filter, hm2]
  tauto

private lemma Q3_eq_cyclotomic_of_primes {p q r : ℕ} (hp : p.Prime) (hq : q.Prime) (hr : r.Prime)
    (hpq : p ≠ q) (hpr : p ≠ r) (hqr : q ≠ r) :
    Q3 p q r = cyclotomic (p * q * r) ℤ := by
  unfold Q3
  have hfilt : (p * q * r).divisors.filter
      (fun d => ¬ d ∣ p * q ∧ ¬ d ∣ p * r ∧ ¬ d ∣ q * r) = {p * q * r} := by
    ext d
    simp only [mem_filter, Nat.mem_divisors, mem_singleton]
    constructor
    · rintro ⟨⟨hd, _⟩, h1, h2, h3⟩
      rcases Nat.dvd_mul.mp hd with ⟨ab, c, hab, hc, rfl⟩
      rcases Nat.dvd_mul.mp hab with ⟨a, b, ha, hb, rfl⟩
      rcases hp.eq_one_or_self_of_dvd a ha with rfl | rfl <;>
        rcases hq.eq_one_or_self_of_dvd b hb with rfl | rfl <;>
        rcases hr.eq_one_or_self_of_dvd c hc with rfl | rfl
      · exact (h1 (by simp)).elim
      · exact (h2 (by simp)).elim
      · exact (h1 (by simp)).elim
      · exact (h3 (by simp)).elim
      · exact (h1 (by simp)).elim
      · exact (h2 (by simp)).elim
      · exact (h1 (by simp)).elim
      · rfl
    · rintro rfl
      refine ⟨⟨dvd_rfl, mul_ne_zero (mul_ne_zero hp.ne_zero hq.ne_zero) hr.ne_zero⟩, ?_, ?_, ?_⟩
      · intro h
        have hle : p * q * r ≤ p * q := Nat.le_of_dvd (mul_pos hp.pos hq.pos) h
        nlinarith [mul_pos hp.pos hq.pos, hr.two_le]
      · intro h
        have hle : p * q * r ≤ p * r := Nat.le_of_dvd (mul_pos hp.pos hr.pos) h
        have : p * q * r = p * r * q := by ring
        nlinarith [mul_pos hp.pos hr.pos, hq.two_le]
      · intro h
        have hle : p * q * r ≤ q * r := Nat.le_of_dvd (mul_pos hq.pos hr.pos) h
        have : p * q * r = q * r * p := by ring
        nlinarith [mul_pos hq.pos hr.pos, hp.two_le]
  rw [hfilt, prod_singleton]

private lemma prod_divisors_filter {n m : ℕ} (hmn : m ∣ n) (hm : 0 < m) (hn : 0 < n) :
    (X : ℤ[X]) ^ m - 1 = ∏ d ∈ n.divisors.filter (fun d => d ∣ m), cyclotomic d ℤ := by
  rw [← prod_cyclotomic_eq_X_pow_sub_one hm ℤ]
  refine prod_congr ?_ fun _ _ => rfl
  ext d
  simp only [mem_filter, Nat.mem_divisors]
  exact ⟨fun ⟨hd, _⟩ => ⟨⟨dvd_trans hd hmn, hn.ne'⟩, hd⟩, fun ⟨_, hd⟩ => ⟨hd, hm.ne'⟩⟩

private lemma Q3_mul_identity_A {p q r : ℕ} (hp : 1 < p) (hq : 1 < q) (hr : 1 < r)
    (hpq : Nat.Coprime p q) (hpr : Nat.Coprime p r) (hqr : Nat.Coprime q r) :
    Q3 p q r * (X ^ (p * q) - 1) * (X ^ (p * r) - 1) * (X ^ (q * r) - 1) * (X - 1) =
      (X ^ (p * q * r) - 1) * (X ^ p - 1) * (X ^ q - 1) * (X ^ r - 1) := by
  set n := p * q * r
  have hn : 0 < n := by positivity
  have h1 : (X : ℤ[X]) - 1 = ∏ d ∈ n.divisors.filter (fun d => d ∣ 1), cyclotomic d ℤ := by
    simpa using prod_divisors_filter (one_dvd n) zero_lt_one hn
  rw [Q3,
    prod_divisors_filter (dvd_mul_right (p * q) r) (by positivity) hn,
    prod_divisors_filter (show p * r ∣ n from ⟨q, by ring⟩) (by positivity) hn,
    prod_divisors_filter (show q * r ∣ n from ⟨p, by ring⟩) (by positivity) hn,
    h1,
    ← prod_cyclotomic_eq_X_pow_sub_one hn ℤ,
    prod_divisors_filter (show p ∣ n from ⟨q * r, by ring⟩) (by positivity) hn,
    prod_divisors_filter (show q ∣ n from ⟨p * r, by ring⟩) (by positivity) hn,
    prod_divisors_filter (show r ∣ n from ⟨p * q, by ring⟩) (by positivity) hn]
  simp only [Finset.prod_filter]
  rw [← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib,
      ← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib,
      ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun d _ => ?_
  have hdp : d ∣ p ↔ d ∣ p * q ∧ d ∣ p * r := by
    refine ⟨fun h => ⟨dvd_mul_of_dvd_left h q, dvd_mul_of_dvd_left h r⟩, fun ⟨h1, h2⟩ => ?_⟩
    have hg : d ∣ Nat.gcd (p * q) (p * r) := Nat.dvd_gcd h1 h2
    rw [Nat.gcd_mul_left, hqr.gcd_eq_one, mul_one] at hg
    exact hg
  have hdq : d ∣ q ↔ d ∣ p * q ∧ d ∣ q * r := by
    refine ⟨fun h => ⟨dvd_mul_of_dvd_right h p, dvd_mul_of_dvd_left h r⟩, fun ⟨h1, h2⟩ => ?_⟩
    have hg : d ∣ Nat.gcd (q * p) (q * r) := Nat.dvd_gcd (by rwa [mul_comm]) h2
    rw [Nat.gcd_mul_left, hpr.gcd_eq_one, mul_one] at hg
    exact hg
  have hdr : d ∣ r ↔ d ∣ p * r ∧ d ∣ q * r := by
    refine ⟨fun h => ⟨dvd_mul_of_dvd_right h p, dvd_mul_of_dvd_right h q⟩, fun ⟨h1, h2⟩ => ?_⟩
    have hg : d ∣ Nat.gcd (r * p) (r * q) :=
      Nat.dvd_gcd (by rwa [mul_comm]) (by rwa [mul_comm])
    rw [Nat.gcd_mul_left, hpq.gcd_eq_one, mul_one] at hg
    exact hg
  have hd1 : d ∣ 1 ↔ d ∣ p * q ∧ d ∣ p * r ∧ d ∣ q * r := by
    refine ⟨fun h => ⟨dvd_trans h (one_dvd _), dvd_trans h (one_dvd _), dvd_trans h (one_dvd _)⟩,
      fun ⟨h1, h2, h3⟩ => ?_⟩
    have hp1 : d ∣ p := hdp.mpr ⟨h1, h2⟩
    have hq1 : d ∣ q := hdq.mpr ⟨h1, h3⟩
    have hg : d ∣ Nat.gcd p q := Nat.dvd_gcd hp1 hq1
    rwa [hpq.gcd_eq_one] at hg
  by_cases c1 : d ∣ p * q <;> by_cases c2 : d ∣ p * r <;> by_cases c3 : d ∣ q * r <;>
    simp [c1, c2, c3, hdp, hdq, hdr, hd1]

private lemma Q3_mul_identity_B {p q r : ℕ} (hp : 1 < p) (hq : 1 < q) (hr : 1 < r)
    (hpq : Nat.Coprime p q) (hpr : Nat.Coprime p r) (hqr : Nat.Coprime q r) :
    Q3 p q r * (X ^ (p * q) - 1) * (X - 1) =
      (Q2 p q).comp (X ^ r) * (X ^ p - 1) * (X ^ q - 1) := by
  have hA := Q3_mul_identity_A hp hq hr hpq hpr hqr
  have hQ2 := congrArg (fun f : ℤ[X] => f.comp (X ^ r)) (Q2_mul_eq hp hq hpq)
  simp only [mul_comp, sub_comp, pow_comp, X_comp, one_comp, ← pow_mul] at hQ2
  have hrp : r * p = p * r := mul_comm r p
  have hrq : r * q = q * r := mul_comm r q
  have hrpq : r * (p * q) = p * q * r := by ring
  rw [hrp, hrq, hrpq] at hQ2
  have hmul : (Q3 p q r * (X ^ (p * q) - 1) * (X - 1)) * ((X ^ (p * r) - 1) * (X ^ (q * r) - 1)) =
      ((Q2 p q).comp (X ^ r) * (X ^ p - 1) * (X ^ q - 1)) *
        ((X ^ (p * r) - 1) * (X ^ (q * r) - 1)) := by
    calc (Q3 p q r * (X ^ (p * q) - 1) * (X - 1)) * ((X ^ (p * r) - 1) * (X ^ (q * r) - 1))
        = Q3 p q r * (X ^ (p * q) - 1) * (X ^ (p * r) - 1) * (X ^ (q * r) - 1) * (X - 1) := by
          ring
      _ = (X ^ (p * q * r) - 1) * (X ^ p - 1) * (X ^ q - 1) * (X ^ r - 1) := hA
      _ = ((X ^ (p * q * r) - 1) * (X ^ r - 1)) * ((X ^ p - 1) * (X ^ q - 1)) := by ring
      _ = ((Q2 p q).comp (X ^ r) * (X ^ (p * r) - 1) * (X ^ (q * r) - 1)) *
            ((X ^ p - 1) * (X ^ q - 1)) := by rw [← hQ2]
      _ = ((Q2 p q).comp (X ^ r) * (X ^ p - 1) * (X ^ q - 1)) *
            ((X ^ (p * r) - 1) * (X ^ (q * r) - 1)) := by ring
  have hne : ((X : ℤ[X]) ^ (p * r) - 1) * (X ^ (q * r) - 1) ≠ 0 :=
    mul_ne_zero (X_pow_sub_one_ne_zero (by positivity)) (X_pow_sub_one_ne_zero (by positivity))
  exact mul_right_cancel₀ hne hmul

private lemma Q3_natDegree_lt {p q r : ℕ} (hp : 1 < p) (hq : 1 < q) (hr : 1 < r)
    (hpq : Nat.Coprime p q) (hpr : Nat.Coprime p r) (hqr : Nat.Coprime q r) :
    (Q3 p q r).natDegree < p * q * r := by
  have hA := Q3_mul_identity_A hp hq hr hpq hpr hqr
  have hmonic : ∀ m : ℕ, 0 < m → ((X : ℤ[X]) ^ m - 1).Monic := fun m hm =>
    monic_X_pow_sub_C 1 hm.ne'
  have hdeg : ∀ m : ℕ, 0 < m → ((X : ℤ[X]) ^ m - 1).natDegree = m := fun m _ =>
    natDegree_X_pow_sub_C
  have hQ3_monic : (Q3 p q r).Monic :=
    monic_prod_of_monic _ _ fun d _ => cyclotomic.monic d ℤ
  have hL := congrArg Polynomial.natDegree hA
  have hM1 := hmonic (p * q) (by positivity)
  have hM2 := hmonic (p * r) (by positivity)
  have hM3 := hmonic (q * r) (by positivity)
  have hM4 : ((X : ℤ[X]) - 1).Monic := by simpa using hmonic 1 zero_lt_one
  have hR1 := hmonic (p * q * r) (by positivity)
  have hR2 := hmonic p (by positivity)
  have hR3 := hmonic q (by positivity)
  have hR4 := hmonic r (by positivity)
  rw [((hQ3_monic.mul hM1).mul hM2 |>.mul hM3).natDegree_mul hM4,
      ((hQ3_monic.mul hM1).mul hM2).natDegree_mul hM3,
      (hQ3_monic.mul hM1).natDegree_mul hM2,
      hQ3_monic.natDegree_mul hM1,
      ((hR1.mul hR2).mul hR3).natDegree_mul hR4,
      (hR1.mul hR2).natDegree_mul hR3,
      hR1.natDegree_mul hR2,
      hdeg (p * q) (by positivity), hdeg (p * r) (by positivity), hdeg (q * r) (by positivity),
      show ((X : ℤ[X]) - 1).natDegree = 1 by simpa using hdeg 1 zero_lt_one,
      hdeg (p * q * r) (by positivity), hdeg p (by positivity), hdeg q (by positivity),
      hdeg r (by positivity)] at hL
  nlinarith

end Q3Poly

section Bzdega

private def aOf (p q r : ℕ) (k : ℤ) : ℕ :=
  ((k * (invMod (q * r) p : ℤ)) % (p : ℤ)).toNat

private def bOf (p q r : ℕ) (k : ℤ) : ℕ :=
  ((k * (invMod (p * r) q : ℤ)) % (q : ℤ)).toNat

private def cOf (p q r : ℕ) (k : ℤ) : ℕ :=
  ((k * (invMod (p * q) r : ℤ)) % (r : ℤ)).toNat

private def FOf (p q r : ℕ) (k : ℤ) : ℤ :=
  ((aOf p q r k : ℤ) * (q * r) + (bOf p q r k : ℤ) * (p * r) +
    (cOf p q r k : ℤ) * (p * q) - k) / (p * q * r : ℤ)

private lemma aOf_lt {p q r : ℕ} (hp : 1 < p) (k : ℤ) : aOf p q r k < p := by
  unfold aOf
  have hp0 : (0 : ℤ) < (p : ℤ) := by omega
  have h1 : 0 ≤ (k * (invMod (q * r) p : ℤ)) % (p : ℤ) := Int.emod_nonneg _ hp0.ne'
  have h2 : (k * (invMod (q * r) p : ℤ)) % (p : ℤ) < (p : ℤ) := Int.emod_lt_of_pos _ hp0
  omega

private lemma bOf_lt {p q r : ℕ} (hq : 1 < q) (k : ℤ) : bOf p q r k < q := by
  unfold bOf
  have hq0 : (0 : ℤ) < (q : ℤ) := by omega
  have h1 : 0 ≤ (k * (invMod (p * r) q : ℤ)) % (q : ℤ) := Int.emod_nonneg _ hq0.ne'
  have h2 : (k * (invMod (p * r) q : ℤ)) % (q : ℤ) < (q : ℤ) := Int.emod_lt_of_pos _ hq0
  omega

private lemma cOf_lt {p q r : ℕ} (hr : 1 < r) (k : ℤ) : cOf p q r k < r := by
  unfold cOf
  have hr0 : (0 : ℤ) < (r : ℤ) := by omega
  have h1 : 0 ≤ (k * (invMod (p * q) r : ℤ)) % (r : ℤ) := Int.emod_nonneg _ hr0.ne'
  have h2 : (k * (invMod (p * q) r : ℤ)) % (r : ℤ) < (r : ℤ) := Int.emod_lt_of_pos _ hr0
  omega

private lemma aOf_cast {p q r : ℕ} (hp : 1 < p) (k : ℤ) :
    (aOf p q r k : ℤ) = (k * (invMod (q * r) p : ℤ)) % (p : ℤ) := by
  unfold aOf
  have hp0 : (0 : ℤ) < (p : ℤ) := by omega
  exact Int.toNat_of_nonneg (Int.emod_nonneg _ hp0.ne')

private lemma bOf_cast {p q r : ℕ} (hq : 1 < q) (k : ℤ) :
    (bOf p q r k : ℤ) = (k * (invMod (p * r) q : ℤ)) % (q : ℤ) := by
  unfold bOf
  have hq0 : (0 : ℤ) < (q : ℤ) := by omega
  exact Int.toNat_of_nonneg (Int.emod_nonneg _ hq0.ne')

private lemma cOf_cast {p q r : ℕ} (hr : 1 < r) (k : ℤ) :
    (cOf p q r k : ℤ) = (k * (invMod (p * q) r : ℤ)) % (r : ℤ) := by
  unfold cOf
  have hr0 : (0 : ℤ) < (r : ℤ) := by omega
  exact Int.toNat_of_nonneg (Int.emod_nonneg _ hr0.ne')

private lemma dvd_mod_mul_inv {a m : ℕ} (hm : 1 < m) (hcop : Nat.Coprime a m) (k : ℤ) :
    (m : ℤ) ∣ (((k * (invMod a m : ℤ)) % (m : ℤ)) * (a : ℤ) - k) := by
  have h1 : (a * invMod a m : ℤ) % (m : ℤ) = 1 := by exact_mod_cast mul_invMod_mod hm hcop
  have h2 : ((k * (invMod a m : ℤ)) % (m : ℤ)) * (a : ℤ) % (m : ℤ) = k % (m : ℤ) := by
    calc (((k * (invMod a m : ℤ)) % (m : ℤ)) * (a : ℤ)) % (m : ℤ)
        = (k * ((a : ℤ) * (invMod a m : ℤ))) % (m : ℤ) := by
          rw [Int.mul_emod, Int.emod_emod, ← Int.mul_emod]; ring_nf
      _ = ((k % (m : ℤ)) * (((a : ℤ) * (invMod a m : ℤ)) % (m : ℤ))) % (m : ℤ) := by
          rw [Int.mul_emod]
      _ = k % (m : ℤ) := by rw [h1, mul_one, Int.emod_emod]
  exact Int.dvd_iff_emod_eq_zero.mpr (by rw [Int.sub_emod, h2, sub_self, Int.zero_emod])

private lemma FOf_eq {p q r : ℕ} (hp : 1 < p) (hq : 1 < q) (hr : 1 < r)
    (hpq : Nat.Coprime p q) (hpr : Nat.Coprime p r) (hqr : Nat.Coprime q r) (k : ℤ) :
    (aOf p q r k : ℤ) * (q * r) + (bOf p q r k : ℤ) * (p * r) +
      (cOf p q r k : ℤ) * (p * q) - k = FOf p q r k * (p * q * r : ℤ) := by
  set D : ℤ := (aOf p q r k : ℤ) * (q * r) + (bOf p q r k : ℤ) * (p * r) +
      (cOf p q r k : ℤ) * (p * q) - k
  have hdp : (p : ℤ) ∣ D := by
    have h1 := dvd_mod_mul_inv hp (hpq.symm.mul_left hpr.symm) k
    rw [← aOf_cast hp, Nat.cast_mul] at h1
    have hD : D = ((aOf p q r k : ℤ) * ((q : ℤ) * (r : ℤ)) - k) +
        (p : ℤ) * ((bOf p q r k : ℤ) * (r : ℤ) + (cOf p q r k : ℤ) * (q : ℤ)) := by
      dsimp [D]; ring
    rw [hD]
    exact dvd_add h1 (dvd_mul_right _ _)
  have hdq : (q : ℤ) ∣ D := by
    have h1 := dvd_mod_mul_inv hq (hpq.mul_left hqr.symm) k
    rw [← bOf_cast hq, Nat.cast_mul] at h1
    have hD : D = ((bOf p q r k : ℤ) * ((p : ℤ) * (r : ℤ)) - k) +
        (q : ℤ) * ((aOf p q r k : ℤ) * (r : ℤ) + (cOf p q r k : ℤ) * (p : ℤ)) := by
      dsimp [D]; ring
    rw [hD]
    exact dvd_add h1 (dvd_mul_right _ _)
  have hdr : (r : ℤ) ∣ D := by
    have h1 := dvd_mod_mul_inv hr (hpr.mul_left hqr) k
    rw [← cOf_cast hr, Nat.cast_mul] at h1
    have hD : D = ((cOf p q r k : ℤ) * ((p : ℤ) * (q : ℤ)) - k) +
        (r : ℤ) * ((aOf p q r k : ℤ) * (q : ℤ) + (bOf p q r k : ℤ) * (p : ℤ)) := by
      dsimp [D]; ring
    rw [hD]
    exact dvd_add h1 (dvd_mul_right _ _)
  have hdpq : ((p * q : ℕ) : ℤ) ∣ D := by
    rw [Nat.cast_mul]
    exact (IsCoprime.mul_dvd (Nat.isCoprime_iff_coprime.mpr hpq) hdp hdq)
  have hdpqr : ((p * q * r : ℕ) : ℤ) ∣ D := by
    rw [Nat.cast_mul]
    exact IsCoprime.mul_dvd (Nat.isCoprime_iff_coprime.mpr (hpr.mul_left hqr)) hdpq hdr
  have hmul : (p * q * r : ℤ) ∣ D := by exact_mod_cast hdpqr
  unfold FOf
  exact (Int.ediv_mul_cancel hmul).symm

private lemma FOf_bounds {p q r : ℕ} (hp : 1 < p) (hq : 1 < q) (hr : 1 < r)
    (hpq : Nat.Coprime p q) (hpr : Nat.Coprime p r) (hqr : Nat.Coprime q r)
    {k : ℤ} (hlo : -((q * r + p * r + p * q : ℕ) : ℤ) < k) (hhi : k < (p * q * r : ℤ)) :
    0 ≤ FOf p q r k ∧ FOf p q r k ≤ 2 := by
  have heq := FOf_eq hp hq hr hpq hpr hqr k
  have ha : (aOf p q r k : ℤ) ≤ (p : ℤ) - 1 := by have := aOf_lt (q := q) (r := r) hp k; omega
  have hb : (bOf p q r k : ℤ) ≤ (q : ℤ) - 1 := by have := bOf_lt (p := p) (r := r) hq k; omega
  have hc : (cOf p q r k : ℤ) ≤ (r : ℤ) - 1 := by have := cOf_lt (p := p) (q := q) hr k; omega
  have hqr_nn : (0 : ℤ) ≤ (q : ℤ) * (r : ℤ) := by positivity
  have hpr_nn : (0 : ℤ) ≤ (p : ℤ) * (r : ℤ) := by positivity
  have hpq_nn : (0 : ℤ) ≤ (p : ℤ) * (q : ℤ) := by positivity
  have ha_nn : (0 : ℤ) ≤ (aOf p q r k : ℤ) * (q * r) := by positivity
  have hb_nn : (0 : ℤ) ≤ (bOf p q r k : ℤ) * (p * r) := by positivity
  have hc_nn : (0 : ℤ) ≤ (cOf p q r k : ℤ) * (p * q) := by positivity
  have hpqr_pos : (0 : ℤ) < (p * q * r : ℤ) := by positivity
  have hlow : -((p * q * r : ℤ)) < FOf p q r k * (p * q * r : ℤ) := by linarith
  have hhigh : FOf p q r k * (p * q * r : ℤ) < 3 * (p * q * r : ℤ) := by
    push_cast at hlo
    nlinarith
  constructor <;> nlinarith

private lemma FOf_eq_zero_iff {p q r : ℕ} (hp : 1 < p) (hq : 1 < q) (hr : 1 < r)
    (hpq : Nat.Coprime p q) (hpr : Nat.Coprime p r) (hqr : Nat.Coprime q r) (k : ℤ) :
    FOf p q r k = 0 ↔
      ∃ a < p, ∃ b < q, ∃ c < r,
        (a : ℤ) * (q * r) + (b : ℤ) * (p * r) + (c : ℤ) * (p * q) = k := by
  have heq := FOf_eq hp hq hr hpq hpr hqr k
  constructor
  · intro h0
    rw [h0, zero_mul] at heq
    exact ⟨aOf p q r k, aOf_lt hp k, bOf p q r k, bOf_lt hq k, cOf p q r k, cOf_lt hr k, by linarith⟩
  · rintro ⟨a, ha, b, hb, c, hc, hk⟩
    have ha_eq : aOf p q r k = a := by
      have h1 : (p : ℤ) ∣ (((aOf p q r k : ℤ) - (a : ℤ)) * ((q : ℤ) * (r : ℤ))) := by
        have h0 := dvd_mod_mul_inv hp (hpq.symm.mul_left hpr.symm) k
        rw [← aOf_cast hp, Nat.cast_mul] at h0
        have hrew : (aOf p q r k : ℤ) * ((q : ℤ) * (r : ℤ)) - k =
            ((aOf p q r k : ℤ) - (a : ℤ)) * ((q : ℤ) * (r : ℤ)) -
            (p : ℤ) * ((b : ℤ) * (r : ℤ) + (c : ℤ) * (q : ℤ)) := by rw [← hk]; ring
        rw [hrew] at h0
        have h2 := dvd_add h0 (dvd_mul_right (p : ℤ) ((b : ℤ) * (r : ℤ) + (c : ℤ) * (q : ℤ)))
        simpa using h2
      have hcop_qr : IsCoprime (p : ℤ) ((q : ℤ) * (r : ℤ)) := by
        exact_mod_cast Nat.isCoprime_iff_coprime.mpr (hpq.mul_right hpr)
      have hdvd := hcop_qr.dvd_of_dvd_mul_right h1
      have hlt := aOf_lt (q := q) (r := r) hp k
      obtain ⟨t, ht⟩ := hdvd
      have ht0 : t = 0 := by nlinarith
      rw [ht0, mul_zero] at ht
      omega
    have hb_eq : bOf p q r k = b := by
      have h1 : (q : ℤ) ∣ (((bOf p q r k : ℤ) - (b : ℤ)) * ((p : ℤ) * (r : ℤ))) := by
        have h0 := dvd_mod_mul_inv hq (hpq.mul_left hqr.symm) k
        rw [← bOf_cast hq, Nat.cast_mul] at h0
        have hrew : (bOf p q r k : ℤ) * ((p : ℤ) * (r : ℤ)) - k =
            ((bOf p q r k : ℤ) - (b : ℤ)) * ((p : ℤ) * (r : ℤ)) -
            (q : ℤ) * ((a : ℤ) * (r : ℤ) + (c : ℤ) * (p : ℤ)) := by rw [← hk]; ring
        rw [hrew] at h0
        have h2 := dvd_add h0 (dvd_mul_right (q : ℤ) ((a : ℤ) * (r : ℤ) + (c : ℤ) * (p : ℤ)))
        simpa using h2
      have hcop_pr : IsCoprime (q : ℤ) ((p : ℤ) * (r : ℤ)) := by
        exact_mod_cast Nat.isCoprime_iff_coprime.mpr (hpq.symm.mul_right hqr)
      have hdvd := hcop_pr.dvd_of_dvd_mul_right h1
      have hlt := bOf_lt (p := p) (r := r) hq k
      obtain ⟨t, ht⟩ := hdvd
      have ht0 : t = 0 := by nlinarith
      rw [ht0, mul_zero] at ht
      omega
    have hc_eq : cOf p q r k = c := by
      have h1 : (r : ℤ) ∣ (((cOf p q r k : ℤ) - (c : ℤ)) * ((p : ℤ) * (q : ℤ))) := by
        have h0 := dvd_mod_mul_inv hr (hpr.mul_left hqr) k
        rw [← cOf_cast hr, Nat.cast_mul] at h0
        have hrew : (cOf p q r k : ℤ) * ((p : ℤ) * (q : ℤ)) - k =
            ((cOf p q r k : ℤ) - (c : ℤ)) * ((p : ℤ) * (q : ℤ)) -
            (r : ℤ) * ((a : ℤ) * (q : ℤ) + (b : ℤ) * (p : ℤ)) := by rw [← hk]; ring
        rw [hrew] at h0
        have h2 := dvd_add h0 (dvd_mul_right (r : ℤ) ((a : ℤ) * (q : ℤ) + (b : ℤ) * (p : ℤ)))
        simpa using h2
      have hcop_pq : IsCoprime (r : ℤ) ((p : ℤ) * (q : ℤ)) := by
        exact_mod_cast Nat.isCoprime_iff_coprime.mpr (hpr.symm.mul_right hqr.symm)
      have hdvd := hcop_pq.dvd_of_dvd_mul_right h1
      have hlt := cOf_lt (p := p) (q := q) hr k
      obtain ⟨t, ht⟩ := hdvd
      have ht0 : t = 0 := by nlinarith
      rw [ht0, mul_zero] at ht
      omega
    rw [ha_eq, hb_eq, hc_eq, hk, sub_self] at heq
    have hpqr_ne : (p * q * r : ℤ) ≠ 0 := by positivity
    exact (mul_eq_zero.mp heq.symm).resolve_right hpqr_ne

private lemma aOf_sub_q {p q r : ℕ} (hp : 1 < p) (hpq : Nat.Coprime p q) (hpr : Nat.Coprime p r)
    (k : ℤ) :
    (aOf p q r (k - q) : ℤ) =
      if aOf p q r k < invMod r p then
        (aOf p q r k : ℤ) + (p : ℤ) - (invMod r p : ℤ)
      else
        (aOf p q r k : ℤ) - (invMod r p : ℤ) := by
  have hqr_cop : Nat.Coprime (q * r) p := hpq.symm.mul_left hpr.symm
  have h1 : (q * invMod (q * r) p) % p = invMod r p := by
    have hm1 := mul_invMod_mod hp hqr_cop
    have hm2 := mul_invMod_mod hp hpr.symm
    have hlt := invMod_lt (a := r) hp
    have : NeZero p := ⟨by omega⟩
    have hu : IsUnit (r : ZMod p) := (ZMod.isUnit_iff_coprime r p).mpr hpr.symm
    have heq : ((q * invMod (q * r) p : ℕ) : ZMod p) * (r : ZMod p) =
        ((invMod r p : ℕ) : ZMod p) * (r : ZMod p) := by
      have hL : (((q * r) * invMod (q * r) p : ℕ) : ZMod p) = 1 := by
        have : (((q * r) * invMod (q * r) p : ℕ) : ZMod p) = ((1 : ℕ) : ZMod p) := by
          rw [ZMod.natCast_eq_natCast_iff', hm1, Nat.mod_eq_of_lt hp]
        simpa using this
      have hR : ((r * invMod r p : ℕ) : ZMod p) = 1 := by
        have : ((r * invMod r p : ℕ) : ZMod p) = ((1 : ℕ) : ZMod p) := by
          rw [ZMod.natCast_eq_natCast_iff', hm2, Nat.mod_eq_of_lt hp]
        simpa using this
      calc ((q * invMod (q * r) p : ℕ) : ZMod p) * (r : ZMod p)
          = (((q * r) * invMod (q * r) p : ℕ) : ZMod p) := by push_cast; ring
        _ = 1 := hL
        _ = ((r * invMod r p : ℕ) : ZMod p) := hR.symm
        _ = ((invMod r p : ℕ) : ZMod p) * (r : ZMod p) := by push_cast; ring
    have hv := congrArg ZMod.val (hu.mul_right_cancel heq)
    rwa [ZMod.val_natCast, ZMod.val_natCast_of_lt hlt] at hv
  rw [aOf_cast hp, aOf_cast hp]
  have hqinv : ((q : ℤ) * (invMod (q * r) p : ℤ)) % (p : ℤ) = (invMod r p : ℤ) := by
    exact_mod_cast h1
  have hmod : ((k - (q : ℤ)) * (invMod (q * r) p : ℤ)) % (p : ℤ) =
      ((k * (invMod (q * r) p : ℤ)) % (p : ℤ) - (invMod r p : ℤ)) % (p : ℤ) := by
    rw [sub_mul, Int.sub_emod, hqinv]
  rw [hmod]
  have hp0 : (0 : ℤ) < (p : ℤ) := by omega
  have hA1 : 0 ≤ (k * (invMod (q * r) p : ℤ)) % (p : ℤ) := Int.emod_nonneg _ hp0.ne'
  have hA2 : (k * (invMod (q * r) p : ℤ)) % (p : ℤ) < (p : ℤ) := Int.emod_lt_of_pos _ hp0
  have hR1 := invMod_pos hp hpr.symm
  have hR2 := invMod_lt (a := r) hp
  have hcast := aOf_cast (q := q) (r := r) hp k
  split_ifs with hlt
  · have hltz : (k * (invMod (q * r) p : ℤ)) % (p : ℤ) < (invMod r p : ℤ) := by omega
    have hadd : ((k * (invMod (q * r) p : ℤ)) % (p : ℤ) - (invMod r p : ℤ)) % (p : ℤ) =
        (((k * (invMod (q * r) p : ℤ)) % (p : ℤ) - (invMod r p : ℤ)) + (p : ℤ)) % (p : ℤ) := by
      rw [Int.add_emod_right]
    rw [hadd, Int.emod_eq_of_lt (by omega) (by omega)]
    omega
  · have hgez : (invMod r p : ℤ) ≤ (k * (invMod (q * r) p : ℤ)) % (p : ℤ) := by omega
    rw [Int.emod_eq_of_lt (by omega) (by omega)]

private lemma aOf_sub_r {p q r : ℕ} (hp : 1 < p) (hpq : Nat.Coprime p q) (hpr : Nat.Coprime p r)
    (k : ℤ) :
    (aOf p q r (k - r) : ℤ) =
      if aOf p q r k < invMod q p then
        (aOf p q r k : ℤ) + (p : ℤ) - (invMod q p : ℤ)
      else
        (aOf p q r k : ℤ) - (invMod q p : ℤ) := by
  have heq : ∀ x, aOf p q r x = aOf p r q x := fun x => by simp [aOf, mul_comm q r]
  rw [heq, heq]
  exact aOf_sub_q hp hpr hpq k

private lemma bOf_sub_q {p q r : ℕ} (_hq : 1 < q) (k : ℤ) : bOf p q r (k - q) = bOf p q r k := by
  unfold bOf
  congr 1
  rw [sub_mul, Int.sub_emod, Int.mul_emod_right, sub_zero, Int.emod_emod]

private lemma cOf_sub_r {p q r : ℕ} (_hr : 1 < r) (k : ℤ) : cOf p q r (k - r) = cOf p q r k := by
  unfold cOf
  congr 1
  rw [sub_mul, Int.sub_emod, Int.mul_emod_right, sub_zero, Int.emod_emod]

private lemma cOf_sub_q {p q r : ℕ} (hr : 1 < r) (hpr : Nat.Coprime p r) (hqr : Nat.Coprime q r)
    (k : ℤ) :
    (cOf p q r (k - q) : ℤ) =
      if cOf p q r k < invMod p r then
        (cOf p q r k : ℤ) + (r : ℤ) - (invMod p r : ℤ)
      else
        (cOf p q r k : ℤ) - (invMod p r : ℤ) := by
  have heq : ∀ x, cOf p q r x = aOf r q p x := fun x => by simp [cOf, aOf, mul_comm p q]
  rw [heq, heq]
  exact aOf_sub_q hr hqr.symm hpr.symm k

private lemma bOf_sub_r {p q r : ℕ} (hq : 1 < q) (hpq : Nat.Coprime p q) (hqr : Nat.Coprime q r)
    (k : ℤ) :
    (bOf p q r (k - r) : ℤ) =
      if bOf p q r k < invMod p q then
        (bOf p q r k : ℤ) + (q : ℤ) - (invMod p q : ℤ)
      else
        (bOf p q r k : ℤ) - (invMod p q : ℤ) := by
  have heq : ∀ x, bOf p q r x = aOf q r p x := fun x => by simp [bOf, aOf, mul_comm p r]
  rw [heq, heq]
  exact aOf_sub_q hq hqr hpq.symm k

private lemma FOf_sub_q {p q r : ℕ} (hp : 1 < p) (hq : 1 < q) (hr : 1 < r)
    (hpq : Nat.Coprime p q) (hpr : Nat.Coprime p r) (hqr : Nat.Coprime q r) (k : ℤ) :
    FOf p q r k - FOf p q r (k - q) =
      1 - (if aOf p q r k < invMod r p then (1 : ℤ) else 0) -
        (if cOf p q r k < invMod p r then (1 : ℤ) else 0) := by
  have h1 := FOf_eq hp hq hr hpq hpr hqr k
  have h2 := FOf_eq hp hq hr hpq hpr hqr (k - q)
  have ha := aOf_sub_q hp hpq hpr k
  have hb := bOf_sub_q (p := p) (r := r) hq k
  have hc := cOf_sub_q hr hpr hqr k
  have hpr_id : (p : ℤ) * (invMod p r : ℤ) + (r : ℤ) * (invMod r p : ℤ) = (p : ℤ) * (r : ℤ) + 1 := by
    exact_mod_cast pq_inv_identity hp hr hpr
  have hmul : (FOf p q r k - FOf p q r (k - q)) * (p * q * r : ℤ) =
      (1 - (if aOf p q r k < invMod r p then (1 : ℤ) else 0) -
        (if cOf p q r k < invMod p r then (1 : ℤ) else 0)) * (p * q * r : ℤ) := by
    have hdiff : (FOf p q r k - FOf p q r (k - q)) * (p * q * r : ℤ) =
        ((aOf p q r k : ℤ) - (aOf p q r (k - q) : ℤ)) * (q * r) +
        ((cOf p q r k : ℤ) - (cOf p q r (k - q) : ℤ)) * (p * q) - (q : ℤ) := by
      rw [sub_mul, ← h1, ← h2, hb]; ring
    rw [hdiff, ha, hc]
    split_ifs <;> linear_combination (q : ℤ) * hpr_id
  exact mul_right_cancel₀ (by positivity : (p * q * r : ℤ) ≠ 0) hmul

private lemma FOf_sub_r {p q r : ℕ} (hp : 1 < p) (hq : 1 < q) (hr : 1 < r)
    (hpq : Nat.Coprime p q) (hpr : Nat.Coprime p r) (hqr : Nat.Coprime q r) (k : ℤ) :
    FOf p q r k - FOf p q r (k - r) =
      1 - (if aOf p q r k < invMod q p then (1 : ℤ) else 0) -
        (if bOf p q r k < invMod p q then (1 : ℤ) else 0) := by
  have heq : ∀ x, FOf p q r x = FOf p r q x := fun x => by
    unfold FOf aOf bOf cOf
    have hm1 : (q * r : ℕ) = r * q := mul_comm q r
    have hm2 : (p * q * r : ℤ) = (p * r * q : ℤ) := by ring
    simp only [hm1, hm2]
    ring_nf
  have ha : aOf p q r k = aOf p r q k := by simp [aOf, mul_comm q r]
  have hb : bOf p q r k = cOf p r q k := by simp [bOf, cOf]
  rw [heq, heq, ha, hb]
  exact FOf_sub_q hp hr hq hpr hpq hqr.symm k

private lemma FOf_four {p q r : ℕ} (hp : 1 < p) (hq : 1 < q) (hr : 1 < r)
    (hpq : Nat.Coprime p q) (hpr : Nat.Coprime p r) (hqr : Nat.Coprime q r) (k : ℤ) :
    FOf p q r k - FOf p q r (k - q) - FOf p q r (k - r) + FOf p q r (k - q - r) =
      (if aOf p q r (k - r) < invMod r p then (1 : ℤ) else 0) -
        (if aOf p q r k < invMod r p then (1 : ℤ) else 0) := by
  have h1 := FOf_sub_q hp hq hr hpq hpr hqr k
  have h2 := FOf_sub_q hp hq hr hpq hpr hqr (k - r)
  have hkr : k - r - q = k - q - r := by omega
  rw [hkr, cOf_sub_r hr] at h2
  linarith

private lemma bloom_poly_identity {p q r : ℕ} (hp : 1 < p) (hq : 1 < q) (hr : 1 < r)
    (hpq : Nat.Coprime p q) (hpr : Nat.Coprime p r) (hqr : Nat.Coprime q r) :
    Q3 p q r * (X ^ (p * q * r) - 1) ^ 2 =
      (∑ j ∈ range p, (X : ℤ[X]) ^ j) * (X ^ q - 1) * (X ^ r - 1) *
        ((∑ a ∈ range p, (X : ℤ[X]) ^ (a * (q * r))) *
         (∑ b ∈ range q, (X : ℤ[X]) ^ (b * (p * r))) *
         (∑ c ∈ range r, (X : ℤ[X]) ^ (c * (p * q)))) := by
  have hA := Q3_mul_identity_A hp hq hr hpq hpr hqr
  have hXp : (X : ℤ[X]) ^ p - 1 = (∑ j ∈ range p, (X : ℤ[X]) ^ j) * (X - 1) :=
    (geom_sum_mul (X : ℤ[X]) p).symm
  rw [hXp] at hA
  have hA' : Q3 p q r * (X ^ (p * q) - 1) * (X ^ (p * r) - 1) * (X ^ (q * r) - 1) =
      (X ^ (p * q * r) - 1) * (∑ j ∈ range p, (X : ℤ[X]) ^ j) * (X ^ q - 1) * (X ^ r - 1) := by
    refine mul_right_cancel₀ (by simpa using X_pow_sub_one_ne_zero zero_lt_one) ?_
    calc Q3 p q r * (X ^ (p * q) - 1) * (X ^ (p * r) - 1) * (X ^ (q * r) - 1) * (X - 1)
        = (X ^ (p * q * r) - 1) * ((∑ j ∈ range p, X ^ j) * (X - 1)) * (X ^ q - 1) *
            (X ^ r - 1) := hA
      _ = (X ^ (p * q * r) - 1) * (∑ j ∈ range p, X ^ j) * (X ^ q - 1) * (X ^ r - 1) *
            (X - 1) := by ring
  set SA : ℤ[X] := ∑ a ∈ range p, X ^ (a * (q * r))
  set SB : ℤ[X] := ∑ b ∈ range q, X ^ (b * (p * r))
  set SC : ℤ[X] := ∑ c ∈ range r, X ^ (c * (p * q))
  have hSA : SA * (X ^ (q * r) - 1) = X ^ (p * q * r) - 1 := by
    simpa [mul_assoc] using geom_sum_X_pow_mul p (q * r)
  have hSB : SB * (X ^ (p * r) - 1) = X ^ (p * q * r) - 1 := by
    have : q * (p * r) = p * q * r := by ring
    simpa [this] using geom_sum_X_pow_mul q (p * r)
  have hSC : SC * (X ^ (p * q) - 1) = X ^ (p * q * r) - 1 := by
    have : r * (p * q) = p * q * r := by ring
    simpa [this] using geom_sum_X_pow_mul r (p * q)
  refine mul_right_cancel₀ (X_pow_sub_one_ne_zero (by positivity : 0 < p * q * r)) ?_
  calc Q3 p q r * (X ^ (p * q * r) - 1) ^ 2 * (X ^ (p * q * r) - 1)
      = Q3 p q r * (SC * (X ^ (p * q) - 1)) * (SB * (X ^ (p * r) - 1)) *
          (SA * (X ^ (q * r) - 1)) := by rw [hSA, hSB, hSC]; ring
    _ = (Q3 p q r * (X ^ (p * q) - 1) * (X ^ (p * r) - 1) * (X ^ (q * r) - 1)) *
          (SA * SB * SC) := by ring
    _ = ((X ^ (p * q * r) - 1) * (∑ j ∈ range p, X ^ j) * (X ^ q - 1) * (X ^ r - 1)) *
          (SA * SB * SC) := by rw [hA']
    _ = (∑ j ∈ range p, X ^ j) * (X ^ q - 1) * (X ^ r - 1) * (SA * SB * SC) *
          (X ^ (p * q * r) - 1) := by ring

private lemma triple_sum_coeff {p q r : ℕ} (hp : 1 < p) (hq : 1 < q) (hr : 1 < r)
    (hpq : Nat.Coprime p q) (hpr : Nat.Coprime p r) (hqr : Nat.Coprime q r) (m : ℕ) :
    ((∑ a ∈ range p, (X : ℤ[X]) ^ (a * (q * r))) *
     (∑ b ∈ range q, (X : ℤ[X]) ^ (b * (p * r))) *
     (∑ c ∈ range r, (X : ℤ[X]) ^ (c * (p * q)))).coeff m =
      if FOf p q r (m : ℤ) = 0 then 1 else 0 := by
  have hexp :
      (∑ a ∈ range p, (X : ℤ[X]) ^ (a * (q * r))) *
      (∑ b ∈ range q, (X : ℤ[X]) ^ (b * (p * r))) *
      (∑ c ∈ range r, (X : ℤ[X]) ^ (c * (p * q))) =
      ∑ a ∈ range p, ∑ b ∈ range q, ∑ c ∈ range r,
        (X : ℤ[X]) ^ (a * (q * r) + b * (p * r) + c * (p * q)) := by
    rw [sum_mul, sum_mul]
    refine sum_congr rfl fun a _ => ?_
    rw [mul_sum (range q), sum_mul]
    refine sum_congr rfl fun b _ => ?_
    rw [mul_sum]
    refine sum_congr rfl fun c _ => ?_
    rw [← pow_add, ← pow_add]
  rw [hexp, finsetSum_coeff]
  simp_rw [finsetSum_coeff, coeff_X_pow]
  have hunique : ∀ {a₁ a₂ b₁ b₂ c₁ c₂ : ℕ},
      a₁ < p → a₂ < p → b₁ < q → b₂ < q → c₁ < r → c₂ < r →
      a₁ * (q * r) + b₁ * (p * r) + c₁ * (p * q) =
        a₂ * (q * r) + b₂ * (p * r) + c₂ * (p * q) →
      a₁ = a₂ ∧ b₁ = b₂ ∧ c₁ = c₂ := by
    intro a₁ a₂ b₁ b₂ c₁ c₂ ha₁ ha₂ hb₁ hb₂ hc₁ hc₂ heq
    have ha : a₁ = a₂ := by
      have : NeZero p := ⟨by omega⟩
      have hu : IsUnit ((q * r : ℕ) : ZMod p) :=
        (ZMod.isUnit_iff_coprime (q * r) p).mpr (hpq.symm.mul_left hpr.symm)
      have hz : ((a₁ : ZMod p) * ((q * r : ℕ) : ZMod p)) =
          (a₂ : ZMod p) * ((q * r : ℕ) : ZMod p) := by
        have hcast := congrArg (fun t : ℕ => (t : ZMod p)) heq
        simp only [Nat.cast_add, Nat.cast_mul, ZMod.natCast_self, zero_mul, mul_zero, add_zero]
          at hcast
        simpa [Nat.cast_mul] using hcast
      have hv := congrArg ZMod.val (hu.mul_right_cancel hz)
      rwa [ZMod.val_natCast_of_lt ha₁, ZMod.val_natCast_of_lt ha₂] at hv
    have hb : b₁ = b₂ := by
      have : NeZero q := ⟨by omega⟩
      have hu : IsUnit ((p * r : ℕ) : ZMod q) :=
        (ZMod.isUnit_iff_coprime (p * r) q).mpr (hpq.mul_left hqr.symm)
      have hz : ((b₁ : ZMod q) * ((p * r : ℕ) : ZMod q)) =
          (b₂ : ZMod q) * ((p * r : ℕ) : ZMod q) := by
        have hcast := congrArg (fun t : ℕ => (t : ZMod q)) heq
        simp only [Nat.cast_add, Nat.cast_mul, ZMod.natCast_self, zero_mul, mul_zero,
          zero_add, add_zero] at hcast
        simpa [Nat.cast_mul] using hcast
      have hv := congrArg ZMod.val (hu.mul_right_cancel hz)
      rwa [ZMod.val_natCast_of_lt hb₁, ZMod.val_natCast_of_lt hb₂] at hv
    have hc : c₁ = c₂ := by
      have hpq_pos : 0 < p * q := by positivity
      have : c₁ * (p * q) = c₂ * (p * q) := by rw [ha, hb] at heq; omega
      exact Nat.eq_of_mul_eq_mul_right hpq_pos this
    exact ⟨ha, hb, hc⟩
  split_ifs with hF
  · obtain ⟨a₀, ha₀, b₀, hb₀, c₀, hc₀, hm₀⟩ := (FOf_eq_zero_iff hp hq hr hpq hpr hqr (m : ℤ)).mp hF
    have hm₀_nat : a₀ * (q * r) + b₀ * (p * r) + c₀ * (p * q) = m := by exact_mod_cast hm₀
    rw [Finset.sum_eq_single a₀]
    · rw [Finset.sum_eq_single b₀]
      · rw [Finset.sum_eq_single c₀]
        · simp [hm₀_nat]
        · intro c hc hne
          simp only [ite_eq_right_iff, one_ne_zero, imp_false]
          intro h
          exact hne (hunique (mem_range.mp (mem_range.mpr ha₀)) ha₀
            hb₀ hb₀ (mem_range.mp hc) hc₀ (h.symm.trans hm₀_nat.symm)).2.2
        · intro hc0; exact (hc0 (mem_range.mpr hc₀)).elim
      · intro b hb hne
        refine Finset.sum_eq_zero fun c hc => ?_
        simp only [ite_eq_right_iff, one_ne_zero, imp_false]
        intro h
        exact hne (hunique ha₀ ha₀ (mem_range.mp hb) hb₀ (mem_range.mp hc) hc₀
          (h.symm.trans hm₀_nat.symm)).2.1
      · intro hb0; exact (hb0 (mem_range.mpr hb₀)).elim
    · intro a ha hne
      refine Finset.sum_eq_zero fun b hb => Finset.sum_eq_zero fun c hc => ?_
      simp only [ite_eq_right_iff, one_ne_zero, imp_false]
      intro h
      exact hne (hunique (mem_range.mp ha) ha₀ (mem_range.mp hb) hb₀ (mem_range.mp hc) hc₀
        (h.symm.trans hm₀_nat.symm)).1
    · intro ha0; exact (ha0 (mem_range.mpr ha₀)).elim
  · refine Finset.sum_eq_zero fun a ha => Finset.sum_eq_zero fun b hb =>
      Finset.sum_eq_zero fun c hc => ?_
    simp only [ite_eq_right_iff, one_ne_zero, imp_false]
    intro h
    apply hF
    refine (FOf_eq_zero_iff hp hq hr hpq hpr hqr (m : ℤ)).mpr
      ⟨a, mem_range.mp ha, b, mem_range.mp hb, c, mem_range.mp hc, ?_⟩
    exact_mod_cast h.symm

private lemma coeff_mul_X_pow_sub_one (f : ℤ[X]) (d m : ℕ) :
    (f * (X ^ d - 1)).coeff m = (if d ≤ m then f.coeff (m - d) else 0) - f.coeff m := by
  rw [mul_sub, mul_one, coeff_sub, coeff_mul_X_pow']

private lemma bloom_coeff_formula {p q r : ℕ} (hp : 1 < p) (hq : 1 < q) (hr : 1 < r)
    (hpq : Nat.Coprime p q) (hpr : Nat.Coprime p r) (hqr : Nat.Coprime q r)
    {n : ℕ} (hn : n < p * q * r) :
    (Q3 p q r).coeff n =
      ∑ j ∈ range p,
        ((if FOf p q r ((n : ℤ) - j) = 0 then (1 : ℤ) else 0) -
         (if FOf p q r ((n : ℤ) - j - q) = 0 then (1 : ℤ) else 0) -
         (if FOf p q r ((n : ℤ) - j - r) = 0 then (1 : ℤ) else 0) +
         (if FOf p q r ((n : ℤ) - j - q - r) = 0 then (1 : ℤ) else 0)) := by
  set T : ℤ[X] :=
    (∑ a ∈ range p, (X : ℤ[X]) ^ (a * (q * r))) *
    (∑ b ∈ range q, (X : ℤ[X]) ^ (b * (p * r))) *
    (∑ c ∈ range r, (X : ℤ[X]) ^ (c * (p * q)))
  have hT_ind : ∀ (m : ℕ) (d : ℕ),
      (if d ≤ m then T.coeff (m - d) else 0) =
        if FOf p q r ((m : ℤ) - (d : ℤ)) = 0 then (1 : ℤ) else 0 := by
    intro m d
    split_ifs with hdm hF hF
    · have hcast : ((m - d : ℕ) : ℤ) = (m : ℤ) - (d : ℤ) := by omega
      rw [triple_sum_coeff hp hq hr hpq hpr hqr, hcast, if_pos hF]
    · have hcast : ((m - d : ℕ) : ℤ) = (m : ℤ) - (d : ℤ) := by omega
      rw [triple_sum_coeff hp hq hr hpq hpr hqr, hcast, if_neg hF]
    · exfalso
      obtain ⟨a, _, b, _, c, _, hsum⟩ := (FOf_eq_zero_iff hp hq hr hpq hpr hqr _).mp hF
      have : (0 : ℤ) ≤ (a : ℤ) * (q * r) + (b : ℤ) * (p * r) + (c : ℤ) * (p * q) := by positivity
      omega
    · rfl
  have hid := congrArg (fun f : ℤ[X] => f.coeff n) (bloom_poly_identity hp hq hr hpq hpr hqr)
  have hLHS : (Q3 p q r * (X ^ (p * q * r) - 1) ^ 2).coeff n = (Q3 p q r).coeff n := by
    have hsq : ((X : ℤ[X]) ^ (p * q * r) - 1) ^ 2 =
        X ^ (2 * (p * q * r)) - 2 * X ^ (p * q * r) + 1 := by
      have : (X : ℤ[X]) ^ (p * q * r) * X ^ (p * q * r) = X ^ (2 * (p * q * r)) := by
        rw [← pow_add, two_mul]
      linear_combination this
    rw [hsq, mul_add, mul_sub, mul_one, coeff_add, coeff_sub, coeff_mul_X_pow',
        show Q3 p q r * (2 * X ^ (p * q * r)) = (2 * Q3 p q r) * X ^ (p * q * r) by ring,
        coeff_mul_X_pow']
    rw [if_neg (by omega), if_neg (by omega)]
    ring
  rw [hLHS] at hid
  rw [hid]
  have hRHS_rew :
      (∑ j ∈ range p, (X : ℤ[X]) ^ j) * (X ^ q - 1) * (X ^ r - 1) * T =
        ∑ j ∈ range p, (T * (X ^ q - 1) * (X ^ r - 1)) * (X : ℤ[X]) ^ j := by
    rw [sum_mul, sum_mul, sum_mul]
    refine sum_congr rfl fun j _ => by ring
  rw [hRHS_rew, finsetSum_coeff]
  refine sum_congr rfl fun j _ => ?_
  rw [coeff_mul_X_pow']
  by_cases hjn : j ≤ n
  · rw [if_pos hjn, coeff_mul_X_pow_sub_one (T * (X ^ q - 1)) r (n - j)]
    have hsplit : (if r ≤ n - j then (T * (X ^ q - 1)).coeff (n - j - r) else 0) =
        (if FOf p q r ((n : ℤ) - j - q - r) = 0 then (1 : ℤ) else 0) -
        (if FOf p q r ((n : ℤ) - j - r) = 0 then (1 : ℤ) else 0) := by
      have h3 := hT_ind (n - j) r
      have hc3 : ((n - j : ℕ) : ℤ) - (r : ℤ) = (n : ℤ) - j - r := by omega
      rw [hc3] at h3
      have h4 := hT_ind (n - j) (q + r)
      have hc4 : ((n - j : ℕ) : ℤ) - ((q + r : ℕ) : ℤ) = (n : ℤ) - j - q - r := by
        push_cast; omega
      rw [hc4] at h4
      rw [← h3, ← h4]
      by_cases hr1 : r ≤ n - j
      · rw [if_pos hr1, if_pos hr1, coeff_mul_X_pow_sub_one]
        by_cases hq1 : q ≤ n - j - r
        · rw [if_pos hq1, if_pos (by omega), show n - j - r - q = n - j - (q + r) by omega]
        · rw [if_neg hq1, if_neg (by omega)]
      · rw [if_neg hr1, if_neg hr1, if_neg (by omega), sub_self]
    have h1 := hT_ind n j
    rw [if_pos hjn] at h1
    have h2 := hT_ind (n - j) q
    have hc2 : ((n - j : ℕ) : ℤ) - (q : ℤ) = (n : ℤ) - j - q := by omega
    rw [hc2] at h2
    rw [hsplit, coeff_mul_X_pow_sub_one T q (n - j), h1, h2]
    ring
  · rw [if_neg hjn]
    have hneg : ∀ d : ℕ, FOf p q r ((n : ℤ) - j - d) ≠ 0 := by
      intro d hF
      obtain ⟨a, _, b, _, c, _, hsum⟩ := (FOf_eq_zero_iff hp hq hr hpq hpr hqr _).mp hF
      have hnn : (0 : ℤ) ≤ (a : ℤ) * (q * r) + (b : ℤ) * (p * r) + (c : ℤ) * (p * q) := by
        positivity
      have hlt : (n : ℤ) - j < 0 := by omega
      linarith
    have h0 := hneg 0
    have hq0 := hneg q
    have hr0 := hneg r
    have hqr0 := hneg (q + r)
    simp only [Nat.cast_zero, sub_zero] at h0
    have hqr' : (n : ℤ) - j - q - r = (n : ℤ) - j - ((q + r : ℕ) : ℤ) := by push_cast; omega
    rw [hqr', if_neg h0, if_neg hq0, if_neg hr0, if_neg hqr0]
    ring

private lemma bzdega_tuple_pos {f0 fq fr fqr : ℤ}
    (hf0 : 0 ≤ f0 ∧ f0 ≤ 2) (hfq : 0 ≤ fq ∧ fq ≤ 2)
    (hfr : 0 ≤ fr ∧ fr ≤ 2) (hfqr : 0 ≤ fqr ∧ fqr ≤ 2)
    (hs1 : |f0 - fq| ≤ 1) (hs2 : |f0 - fr| ≤ 1) (hs3 : |fr - fqr| ≤ 1) (hs4 : |fq - fqr| ≤ 1)
    (hf4 : |f0 - fq - fr + fqr| ≤ 1) :
    let t : ℤ := (if f0 = 0 then 1 else 0) - (if fq = 0 then 1 else 0) -
        (if fr = 0 then 1 else 0) + (if fqr = 0 then 1 else 0);
    t ≤ 1 ∧
      (t = 1 → (f0 - fq - fr + fqr = -1) ∨
        (f0 = 0 ∧ fq = 1 ∧ fr = 1 ∧ fqr = 2) ∨
        (f0 = 2 ∧ fq = 1 ∧ fr = 1 ∧ fqr = 0)) := by
  dsimp only
  rcases hf0 with ⟨h0a, h0b⟩; rcases hfq with ⟨hqa, hqb⟩
  rcases hfr with ⟨hra, hrb⟩; rcases hfqr with ⟨hqra, hqrb⟩
  interval_cases f0 <;> interval_cases fq <;> interval_cases fr <;> interval_cases fqr <;>
    simp_all

private lemma bzdega_tuple_neg {f0 fq fr fqr : ℤ}
    (hf0 : 0 ≤ f0 ∧ f0 ≤ 2) (hfq : 0 ≤ fq ∧ fq ≤ 2)
    (hfr : 0 ≤ fr ∧ fr ≤ 2) (hfqr : 0 ≤ fqr ∧ fqr ≤ 2)
    (hs1 : |f0 - fq| ≤ 1) (hs2 : |f0 - fr| ≤ 1) (hs3 : |fr - fqr| ≤ 1) (hs4 : |fq - fqr| ≤ 1)
    (hf4 : |f0 - fq - fr + fqr| ≤ 1) :
    let t : ℤ := (if f0 = 0 then 1 else 0) - (if fq = 0 then 1 else 0) -
        (if fr = 0 then 1 else 0) + (if fqr = 0 then 1 else 0);
    -t ≤ 1 ∧
      (t = -1 → (f0 - fq - fr + fqr = 1) ∨
        (f0 = 1 ∧ fq = 0 ∧ fr = 2 ∧ fqr = 1) ∨
        (f0 = 1 ∧ fq = 2 ∧ fr = 0 ∧ fqr = 1)) := by
  dsimp only
  rcases hf0 with ⟨h0a, h0b⟩; rcases hfq with ⟨hqa, hqb⟩
  rcases hfr with ⟨hra, hrb⟩; rcases hfqr with ⟨hqra, hqrb⟩
  interval_cases f0 <;> interval_cases fq <;> interval_cases fr <;> interval_cases fqr <;>
    simp_all

private lemma bzdega_normalized_bound {p q r : ℕ} (hp3 : 3 ≤ p) (hpq_lt : p < q) (hpr_lt : p < r)
    (hpq : Nat.Coprime p q) (hpr : Nat.Coprime p r) (hqr : Nat.Coprime q r)
    (hchain1 : p - invMod q p ≤ invMod r p)
    (hchain2 : invMod r p < p - invMod r p)
    (hchain3 : p - invMod r p ≤ invMod q p)
    (n : ℕ) :
    (Q3 p q r).coeff n ≤ (invMod r p : ℤ) ∧
      -(Q3 p q r).coeff n ≤ (p - invMod r p : ℤ) ∧
      -(Q3 p q r).coeff n ≤ (2 * p - 2 * invMod q p + invMod r p : ℤ) := by
  have hp : 1 < p := by omega
  have hq : 1 < q := by omega
  have hr : 1 < r := by omega
  set q' := invMod q p
  set r' := invMod r p
  have hq'_lt : q' < p := invMod_lt hp
  have hr'_pos : 0 < r' := invMod_pos hp hpr.symm
  by_cases hn : n < p * q * r
  · rw [bloom_coeff_formula hp hq hr hpq hpr hqr hn]
    set γ : ℕ := n / (q * r) + 1
    set term : ℕ → ℤ := fun j =>
      (if FOf p q r ((n : ℤ) - j) = 0 then (1 : ℤ) else 0) -
      (if FOf p q r ((n : ℤ) - j - q) = 0 then (1 : ℤ) else 0) -
      (if FOf p q r ((n : ℤ) - j - r) = 0 then (1 : ℤ) else 0) +
      (if FOf p q r ((n : ℤ) - j - q - r) = 0 then (1 : ℤ) else 0)
    have hF_valid : ∀ j < p,
        (0 ≤ FOf p q r ((n : ℤ) - j) ∧ FOf p q r ((n : ℤ) - j) ≤ 2) ∧
        (0 ≤ FOf p q r ((n : ℤ) - j - q) ∧ FOf p q r ((n : ℤ) - j - q) ≤ 2) ∧
        (0 ≤ FOf p q r ((n : ℤ) - j - r) ∧ FOf p q r ((n : ℤ) - j - r) ≤ 2) ∧
        (0 ≤ FOf p q r ((n : ℤ) - j - q - r) ∧ FOf p q r ((n : ℤ) - j - q - r) ≤ 2) := by
      intro j hj
      have hnz : (n : ℤ) < (p : ℤ) * q * r := by exact_mod_cast hn
      have hlo : ∀ x : ℤ, (n : ℤ) - j - q - r ≤ x → x ≤ (n : ℤ) →
          0 ≤ FOf p q r x ∧ FOf p q r x ≤ 2 := fun x hx1 hx2 =>
        FOf_bounds hp hq hr hpq hpr hqr (by push_cast; nlinarith only [hx1, hp3, hpq_lt, hpr_lt, hj])
          (by linarith)
      exact ⟨hlo _ (by omega) (by omega), hlo _ (by omega) (by omega),
        hlo _ (by omega) (by omega), hlo _ (by omega) (by omega)⟩
    have ha_inj : Set.InjOn (fun j : ℕ => aOf p q r ((n : ℤ) - j)) (range p) := by
      intro j₁ hj₁ j₂ hj₂ heq
      dsimp only at heq
      have hj₁' := mem_range.mp hj₁
      have hj₂' := mem_range.mp hj₂
      have h1 := dvd_mod_mul_inv hp (hpq.symm.mul_left hpr.symm) ((n : ℤ) - j₁)
      have h2 := dvd_mod_mul_inv hp (hpq.symm.mul_left hpr.symm) ((n : ℤ) - j₂)
      rw [← aOf_cast hp] at h1 h2
      rw [heq] at h1
      have hsub := dvd_sub h1 h2
      have hrew : ((aOf p q r ((n : ℤ) - j₂) : ℤ) * ((q * r : ℕ) : ℤ) - ((n : ℤ) - j₁)) -
          ((aOf p q r ((n : ℤ) - j₂) : ℤ) * ((q * r : ℕ) : ℤ) - ((n : ℤ) - j₂)) =
          (j₁ : ℤ) - (j₂ : ℤ) := by ring
      rw [hrew] at hsub
      obtain ⟨t, ht⟩ := hsub
      have ht0 : t = 0 := by nlinarith
      rw [ht0, mul_zero] at ht
      omega
    have h0_le_γ : ∀ x : ℤ, x ≤ (n : ℤ) → FOf p q r x = 0 → aOf p q r x < γ := by
      intro x hx hF
      have heq := FOf_eq hp hq hr hpq hpr hqr x
      rw [hF, zero_mul] at heq
      have hb_nn : (0 : ℤ) ≤ (bOf p q r x : ℤ) * (p * r) := by positivity
      have hc_nn : (0 : ℤ) ≤ (cOf p q r x : ℤ) * (p * q) := by positivity
      have hle : (aOf p q r x : ℤ) * (q * r) ≤ (n : ℤ) := by linarith
      have hle_nat : aOf p q r x * (q * r) ≤ n := by exact_mod_cast hle
      have hdiv := Nat.div_le_div_right (c := q * r) hle_nat
      rw [Nat.mul_div_cancel _ (by positivity)] at hdiv
      omega
    have h2_ge_γ : ∀ x : ℤ, (n : ℤ) < x + (p * r : ℤ) + (p * q : ℤ) →
        FOf p q r x = 2 → γ ≤ aOf p q r x := by
      intro x hx hF
      have heq := FOf_eq hp hq hr hpq hpr hqr x
      rw [hF] at heq
      have hb : (bOf p q r x : ℤ) ≤ (q : ℤ) - 1 := by have := bOf_lt (p := p) (r := r) hq x; omega
      have hc : (cOf p q r x : ℤ) ≤ (r : ℤ) - 1 := by have := cOf_lt (p := p) (q := q) hr x; omega
      have hpr_nn : (0 : ℤ) ≤ (p : ℤ) * r := by positivity
      have hpq_nn : (0 : ℤ) ≤ (p : ℤ) * q := by positivity
      have hgt : (n : ℤ) < (aOf p q r x : ℤ) * (q * r) := by nlinarith
      have hgt_nat : n < aOf p q r x * (q * r) := by exact_mod_cast hgt
      have hqr_pos : 0 < q * r := by positivity
      have hdiv := Nat.div_add_mod n (q * r)
      have hmod := Nat.mod_lt n hqr_pos
      have : (n / (q * r)) * (q * r) + n % (q * r) < aOf p q r x * (q * r) := by linarith
      have hlt_a : n / (q * r) < aOf p q r x := by
        by_contra hge
        have : aOf p q r x * (q * r) ≤ (n / (q * r)) * (q * r) :=
          Nat.mul_le_mul_right _ (by omega)
        omega
      omega
    have hfour_char : ∀ j < p,
        FOf p q r ((n : ℤ) - j) - FOf p q r ((n : ℤ) - j - q) -
          FOf p q r ((n : ℤ) - j - r) + FOf p q r ((n : ℤ) - j - q - r) =
            if q' + r' - p ≤ aOf p q r ((n : ℤ) - j) ∧ aOf p q r ((n : ℤ) - j) < r' then (-1 : ℤ)
            else if q' ≤ aOf p q r ((n : ℤ) - j) then 1 else 0 := by
      intro j _
      set k : ℤ := (n : ℤ) - j
      set a := aOf p q r k
      have ha_lt : a < p := aOf_lt hp k
      rw [FOf_four hp hq hr hpq hpr hqr k]
      have har := aOf_sub_r hp hpq hpr k
      change (if aOf p q r (k - r) < r' then (1 : ℤ) else 0) - (if a < r' then (1 : ℤ) else 0) = _
      have har' : (aOf p q r (k - r) : ℤ) =
          if a < q' then (a : ℤ) + p - q' else (a : ℤ) - q' := har
      by_cases h1 : a < q'
      · rw [if_pos h1] at har'
        by_cases h2 : a < r'
        · by_cases h3 : q' + r' - p ≤ a
          · rw [if_neg (by omega), if_pos h2, if_pos ⟨h3, h2⟩]; ring
          · rw [if_pos (by omega), if_pos h2, if_neg (by omega), if_neg (by omega)]; ring
        · rw [if_neg (by omega), if_neg h2, if_neg (by omega), if_neg (by omega)]; ring
      · rw [if_neg h1] at har'
        rw [if_pos (by omega), if_neg (by omega), if_neg (by omega), if_pos (by omega)]; ring
    have hsteps : ∀ j < p,
        |FOf p q r ((n : ℤ) - j) - FOf p q r ((n : ℤ) - j - q)| ≤ 1 ∧
        |FOf p q r ((n : ℤ) - j) - FOf p q r ((n : ℤ) - j - r)| ≤ 1 ∧
        |FOf p q r ((n : ℤ) - j - r) - FOf p q r ((n : ℤ) - j - q - r)| ≤ 1 ∧
        |FOf p q r ((n : ℤ) - j - q) - FOf p q r ((n : ℤ) - j - q - r)| ≤ 1 := by
      intro j _
      set k : ℤ := (n : ℤ) - j
      have hd1 := FOf_sub_q hp hq hr hpq hpr hqr k
      have hd2 := FOf_sub_r hp hq hr hpq hpr hqr k
      have hd3 := FOf_sub_q hp hq hr hpq hpr hqr (k - r)
      have hd4 := FOf_sub_r hp hq hr hpq hpr hqr (k - q)
      have hkr : k - r - q = k - q - r := by omega
      rw [hkr] at hd3
      refine ⟨?_, ?_, ?_, ?_⟩
      · rw [hd1]; split_ifs <;> norm_num
      · rw [hd2]; split_ifs <;> norm_num
      · rw [hd3]; split_ifs <;> norm_num
      · rw [hd4]; split_ifs <;> norm_num
    have hterm_pos : ∀ j < p, term j ≤ 1 ∧
        (term j = 1 →
          (q' + r' - p ≤ aOf p q r ((n : ℤ) - j) ∧ aOf p q r ((n : ℤ) - j) < r') ∨
          (aOf p q r ((n : ℤ) - j) < q' + r' - p ∧ aOf p q r ((n : ℤ) - j) < γ ∧
            γ + q' + r' ≤ aOf p q r ((n : ℤ) - j) + 2 * p)) := by
      intro j hj
      set k : ℤ := (n : ℤ) - j
      set a := aOf p q r k
      obtain ⟨hF0, hFq, hFr, hFqr⟩ := hF_valid j hj
      obtain ⟨hs1, hs2, hs3, hs4⟩ := hsteps j hj
      have hfour_val : FOf p q r k - FOf p q r (k - q) - FOf p q r (k - r) +
          FOf p q r (k - q - r) =
          if q' + r' - p ≤ a ∧ a < r' then (-1 : ℤ) else if q' ≤ a then 1 else 0 :=
        hfour_char j hj
      have hf4 : |FOf p q r k - FOf p q r (k - q) - FOf p q r (k - r) +
          FOf p q r (k - q - r)| ≤ 1 := by
        rw [hfour_val]; split_ifs <;> norm_num
      obtain ⟨hle1, hcases⟩ := bzdega_tuple_pos hF0 hFq hFr hFqr hs1 hs2 hs3 hs4 hf4
      refine ⟨hle1, fun ht1 => ?_⟩
      rcases hcases ht1 with hm1 | ⟨h0, hq1, hr1, h2⟩ | ⟨h2, hq1, hr1, h0⟩
      · left
        rw [hfour_val] at hm1
        by_cases h1 : q' + r' - p ≤ a ∧ a < r'
        · exact h1
        · rw [if_neg h1] at hm1
          split_ifs at hm1
      · right
        have hd1 := FOf_sub_q hp hq hr hpq hpr hqr k
        have ha_lt_r : a < r' := by rw [h0, hq1] at hd1; split_ifs at hd1 <;> omega
        have ha_lt_q : a < q' := by omega
        have hfour0 : FOf p q r k - FOf p q r (k - q) - FOf p q r (k - r) +
            FOf p q r (k - q - r) = 0 := by
          dsimp only [k]; rw [h0, hq1, hr1, h2]; ring
        rw [hfour_val] at hfour0
        have ha_lt_sum : a < q' + r' - p := by
          by_cases h1 : q' + r' - p ≤ a ∧ a < r'
          · rw [if_pos h1] at hfour0; omega
          · omega
        have ha_lt_γ : a < γ := h0_le_γ k (by omega) h0
        have hqr_gt : (n : ℤ) < (k - q - r) + (p * r : ℤ) + (p * q : ℤ) := by
          dsimp only [k]; nlinarith only [hp3, hpq_lt, hpr_lt, hj]
        have hqr_ge_γ : γ ≤ aOf p q r (k - q - r) := h2_ge_γ (k - q - r) hqr_gt h2
        have haqr : (aOf p q r (k - q - r) : ℤ) = (a : ℤ) + 2 * p - q' - r' := by
          have hkr : k - q - r = k - r - q := by omega
          rw [hkr]
          have hstep1 := aOf_sub_q hp hpq hpr (k - r)
          have har1 : (aOf p q r (k - r) : ℤ) = (a : ℤ) + p - q' := by
            rw [aOf_sub_r hp hpq hpr k, if_pos ha_lt_q]
          rw [hstep1, if_pos (by omega), har1]
          ring
        exact ⟨ha_lt_sum, ha_lt_γ, by omega⟩
      · exfalso
        have hd2 := FOf_sub_r hp hq hr hpq hpr hqr k
        rw [h2, hr1] at hd2
        have ha_ge_q : q' ≤ a := by split_ifs at hd2 <;> omega
        have hfour0 : FOf p q r k - FOf p q r (k - q) - FOf p q r (k - r) +
            FOf p q r (k - q - r) = 0 := by
          dsimp only [k]; rw [h2, hq1, hr1, h0]; ring
        rw [hfour_val, if_neg (by omega), if_pos ha_ge_q] at hfour0
        omega
    have hterm_neg : ∀ j < p, -term j ≤ 1 ∧
        (term j = -1 →
          (q' ≤ aOf p q r ((n : ℤ) - j) ∧ aOf p q r ((n : ℤ) - j) < p) ∨
          (r' ≤ aOf p q r ((n : ℤ) - j) ∧ aOf p q r ((n : ℤ) - j) < q' ∧
            aOf p q r ((n : ℤ) - j) < r' + γ ∧ γ + q' ≤ aOf p q r ((n : ℤ) - j) + p)) := by
      intro j hj
      set k : ℤ := (n : ℤ) - j
      set a := aOf p q r k
      have ha_lt : a < p := aOf_lt hp k
      obtain ⟨hF0, hFq, hFr, hFqr⟩ := hF_valid j hj
      obtain ⟨hs1, hs2, hs3, hs4⟩ := hsteps j hj
      have hfour_val : FOf p q r k - FOf p q r (k - q) - FOf p q r (k - r) +
          FOf p q r (k - q - r) =
          if q' + r' - p ≤ a ∧ a < r' then (-1 : ℤ) else if q' ≤ a then 1 else 0 :=
        hfour_char j hj
      have hf4 : |FOf p q r k - FOf p q r (k - q) - FOf p q r (k - r) +
          FOf p q r (k - q - r)| ≤ 1 := by
        rw [hfour_val]; split_ifs <;> norm_num
      obtain ⟨hle1, hcases⟩ := bzdega_tuple_neg hF0 hFq hFr hFqr hs1 hs2 hs3 hs4 hf4
      refine ⟨hle1, fun htm1 => ?_⟩
      rcases hcases htm1 with hp1 | ⟨h1, hq0, hr2, _⟩ | ⟨h1, hq2, hr0, _⟩
      · left
        rw [hfour_val] at hp1
        by_cases h1 : q' + r' - p ≤ a ∧ a < r'
        · rw [if_pos h1] at hp1; omega
        · rw [if_neg h1] at hp1
          by_cases h2 : q' ≤ a
          · exact ⟨h2, ha_lt⟩
          · rw [if_neg h2] at hp1; omega
      · right
        have hd1 := FOf_sub_q hp hq hr hpq hpr hqr k
        have hd2 := FOf_sub_r hp hq hr hpq hpr hqr k
        rw [h1, hq0] at hd1
        have ha_ge_r : r' ≤ a := by split_ifs at hd1 <;> omega
        rw [h1, hr2] at hd2
        have ha_lt_q : a < q' := by split_ifs at hd2 <;> omega
        have haq_lt : aOf p q r (k - q) < γ := h0_le_γ (k - q) (by omega) hq0
        have hr_gt : (n : ℤ) < (k - r) + (p * r : ℤ) + (p * q : ℤ) := by
          dsimp only [k]; nlinarith only [hp3, hpq_lt, hpr_lt, hj]
        have har_ge : γ ≤ aOf p q r (k - r) := h2_ge_γ (k - r) hr_gt hr2
        have haq_val : (aOf p q r (k - q) : ℤ) = (a : ℤ) - r' := by
          rw [aOf_sub_q hp hpq hpr, if_neg (by omega)]
        have har_val : (aOf p q r (k - r) : ℤ) = (a : ℤ) + p - q' := by
          rw [aOf_sub_r hp hpq hpr, if_pos ha_lt_q]
        exact ⟨ha_ge_r, ha_lt_q, by omega, by omega⟩
      · exfalso
        have hd1 := FOf_sub_q hp hq hr hpq hpr hqr k
        have hd2 := FOf_sub_r hp hq hr hpq hpr hqr k
        rw [h1, hq2] at hd1
        have ha_lt_r : a < r' := by split_ifs at hd1 <;> omega
        rw [h1, hr0] at hd2
        have ha_ge_q : q' ≤ a := by split_ifs at hd2 <;> omega
        omega
    -- Bound positive sum
    have hpos_bound : (∑ j ∈ range p, term j) ≤ (r' : ℤ) := by
      let S1 := (range p).filter (fun j => term j = 1)
      have hsum_le : (∑ j ∈ range p, term j) ≤ (S1.card : ℤ) := by
        have h1 : (∑ j ∈ range p, term j) ≤ ∑ j ∈ range p, if term j = 1 then (1 : ℤ) else 0 := by
          refine Finset.sum_le_sum fun j hj => ?_
          have := (hterm_pos j (mem_range.mp hj)).1
          split_ifs <;> omega
        simpa [S1] using h1
      let A1 := Ico (q' + r' - p) r'
      let A3 := Ico (γ + q' + r' - 2 * p) (min γ (q' + r' - p))
      have himg_sub : S1.image (fun j : ℕ => aOf p q r ((n : ℤ) - j)) ⊆ A1 ∪ A3 := by
        intro a ha
        obtain ⟨j, hj, rfl⟩ := mem_image.mp ha
        obtain ⟨hjr, htj⟩ := mem_filter.mp hj
        rcases (hterm_pos j (mem_range.mp hjr)).2 htj with h1 | h3
        · exact mem_union_left _ (mem_Ico.mpr h1)
        · exact mem_union_right _ (mem_Ico.mpr ⟨by omega, lt_min h3.2.1 h3.1⟩)
      have hcard_eq : (S1.image (fun j : ℕ => aOf p q r ((n : ℤ) - j))).card = S1.card :=
        Finset.card_image_of_injOn (ha_inj.mono (filter_subset _ _))
      have hcard_le : S1.card ≤ A1.card + A3.card := by
        rw [← hcard_eq]
        exact (Finset.card_le_card himg_sub).trans (Finset.card_union_le A1 A3)
      have hA1 : A1.card = p - q' := by simp only [A1, Nat.card_Ico]; omega
      have hA3 : A3.card ≤ q' + r' - p := by simp only [A3, Nat.card_Ico]; omega
      omega
    -- Bound negative sum
    have hneg_bound : -(∑ j ∈ range p, term j) ≤ (p - r' : ℤ) ∧
        -(∑ j ∈ range p, term j) ≤ (2 * p - 2 * q' + r' : ℤ) := by
      let S2 := (range p).filter (fun j => term j = -1)
      have hsum_le : -(∑ j ∈ range p, term j) ≤ (S2.card : ℤ) := by
        rw [← Finset.sum_neg_distrib]
        have h1 : (∑ j ∈ range p, -term j) ≤ ∑ j ∈ range p, if term j = -1 then (1 : ℤ) else 0 := by
          refine Finset.sum_le_sum fun j hj => ?_
          have := (hterm_neg j (mem_range.mp hj)).1
          split_ifs <;> omega
        simpa [S2] using h1
      let A2 := Ico q' p
      let A4 := Ico (max r' (γ + q' - p)) (min q' (r' + γ))
      have himg_sub : S2.image (fun j : ℕ => aOf p q r ((n : ℤ) - j)) ⊆ A2 ∪ A4 := by
        intro a ha
        obtain ⟨j, hj, rfl⟩ := mem_image.mp ha
        obtain ⟨hjr, htj⟩ := mem_filter.mp hj
        rcases (hterm_neg j (mem_range.mp hjr)).2 htj with h2 | h4
        · exact mem_union_left _ (mem_Ico.mpr h2)
        · exact mem_union_right _ (mem_Ico.mpr ⟨max_le h4.1 (by omega), lt_min h4.2.1 h4.2.2.1⟩)
      have hcard_eq : (S2.image (fun j : ℕ => aOf p q r ((n : ℤ) - j))).card = S2.card :=
        Finset.card_image_of_injOn (ha_inj.mono (filter_subset _ _))
      have hcard_le : S2.card ≤ A2.card + A4.card := by
        rw [← hcard_eq]
        exact (Finset.card_le_card himg_sub).trans (Finset.card_union_le A2 A4)
      have hA2 : A2.card = p - q' := by simp only [A2, Nat.card_Ico]
      have hA4_1 : A4.card ≤ q' - r' := by simp only [A4, Nat.card_Ico]; omega
      have hA4_2 : A4.card ≤ p - q' + r' := by simp only [A4, Nat.card_Ico]; omega
      constructor <;> omega
    exact ⟨hpos_bound, hneg_bound.1, hneg_bound.2⟩
  · have hdeg := Q3_natDegree_lt hp hq hr hpq hpr hqr
    have h0 : (Q3 p q r).coeff n = 0 := coeff_eq_zero_of_natDegree_lt (by omega)
    rw [h0]
    omega

end Bzdega

section ZhaoZhang

private def chi (p q r : ℕ) (k m : ℤ) : ℤ :=
  if (k - (m * r + q)) % ((p * q : ℕ) : ℤ) < (p : ℤ) then 1
  else if (k - m * r) % ((p * q : ℕ) : ℤ) < (p : ℤ) then -1
  else 0

private lemma mod_lt_iff_exists_int {p q : ℕ} (hp : 0 < p) (hq : 1 < q) (x : ℤ) :
    x % ((p * q : ℕ) : ℤ) < (p : ℤ) ↔
      ∃ s : ℤ, 0 ≤ x + s * ((p * q : ℕ) : ℤ) ∧ x + s * ((p * q : ℕ) : ℤ) < (p : ℤ) := by
  have hpq_pos : (0 : ℤ) < ((p * q : ℕ) : ℤ) := by positivity
  have hp_lt_pq : (p : ℤ) < ((p * q : ℕ) : ℤ) := by push_cast; nlinarith
  constructor
  · intro hlt
    refine ⟨-(x / ((p * q : ℕ) : ℤ)), ?_, ?_⟩
    · have hdm := Int.mul_ediv_add_emod x ((p * q : ℕ) : ℤ)
      have hnn := Int.emod_nonneg x hpq_pos.ne'
      linarith
    · have hdm := Int.mul_ediv_add_emod x ((p * q : ℕ) : ℤ)
      linarith
  · rintro ⟨s, hlo, hhi⟩
    have hmod : (x + s * ((p * q : ℕ) : ℤ)) % ((p * q : ℕ) : ℤ) = x % ((p * q : ℕ) : ℤ) :=
      Int.add_mul_emod_self_right _ _ _
    rw [← hmod, Int.emod_eq_of_lt hlo (by linarith)]
    exact hhi

private lemma chi_disjoint {p q r : ℕ} (hp : 3 ≤ p) (hpq_lt : p < q) (k m : ℤ) :
    ¬ ((k - (m * r + q)) % ((p * q : ℕ) : ℤ) < (p : ℤ) ∧
       (k - m * r) % ((p * q : ℕ) : ℤ) < (p : ℤ)) := by
  have hp0 : 0 < p := by omega
  have hq0 : 0 < q := by omega
  rintro ⟨h1, h2⟩
  obtain ⟨s₁, h1a, h1b⟩ := (mod_lt_iff_exists_int hp0 (by omega) _).mp h1
  obtain ⟨s₂, h2a, h2b⟩ := (mod_lt_iff_exists_int hp0 (by omega) _).mp h2
  have hdiff : (s₁ - s₂) * ((p * q : ℕ) : ℤ) =
      (k - (m * r + q) + s₁ * ((p * q : ℕ) : ℤ)) - (k - m * r + s₂ * ((p * q : ℕ) : ℤ)) + q := by
    ring
  have hlo : (0 : ℤ) < (s₁ - s₂) * ((p * q : ℕ) : ℤ) := by omega
  have hpq_big : (p : ℤ) + q < ((p * q : ℕ) : ℤ) := by push_cast; nlinarith
  have hhi : (s₁ - s₂) * ((p * q : ℕ) : ℤ) < ((p * q : ℕ) : ℤ) := by linarith
  have hpq_pos : (0 : ℤ) < ((p * q : ℕ) : ℤ) := by positivity
  have hs1 : (1 : ℤ) ≤ s₁ - s₂ := by nlinarith
  nlinarith

private lemma chi_eq_one_iff {p q r : ℕ} (hp : 3 ≤ p) (hpq_lt : p < q) (k m : ℤ) :
    chi p q r k m = 1 ↔
      ∃ s : ℤ, m * r + q < k + 1 + s * ((p * q : ℕ) : ℤ) ∧
        k + 1 + s * ((p * q : ℕ) : ℤ) ≤ m * r + q + p := by
  unfold chi
  by_cases h1 : (k - (m * r + q)) % ((p * q : ℕ) : ℤ) < (p : ℤ)
  · rw [if_pos h1]
    simp only [true_iff]
    obtain ⟨s, hs1, hs2⟩ := (mod_lt_iff_exists_int (by omega) (by omega) _).mp h1
    exact ⟨s, by linarith, by linarith⟩
  · rw [if_neg h1]
    constructor
    · intro h
      by_cases h2 : (k - m * r) % ((p * q : ℕ) : ℤ) < (p : ℤ)
      · rw [if_pos h2] at h; omega
      · rw [if_neg h2] at h; omega
    · rintro ⟨s, hs1, hs2⟩
      exact (h1 ((mod_lt_iff_exists_int (by omega) (by omega) _).mpr ⟨s, by linarith, by linarith⟩)).elim

private lemma chi_eq_neg_one_iff {p q r : ℕ} (hp : 3 ≤ p) (hpq_lt : p < q) (k m : ℤ) :
    chi p q r k m = -1 ↔
      ∃ s : ℤ, m * r < k + 1 + s * ((p * q : ℕ) : ℤ) ∧
        k + 1 + s * ((p * q : ℕ) : ℤ) ≤ m * r + p := by
  have hdisj := chi_disjoint hp hpq_lt k m (r := r)
  unfold chi
  by_cases h2 : (k - m * r) % ((p * q : ℕ) : ℤ) < (p : ℤ)
  · have h1 : ¬ (k - (m * r + q)) % ((p * q : ℕ) : ℤ) < (p : ℤ) := fun h1 => hdisj ⟨h1, h2⟩
    rw [if_neg h1, if_pos h2]
    simp only [true_iff]
    obtain ⟨s, hs1, hs2⟩ := (mod_lt_iff_exists_int (by omega) (by omega) _).mp h2
    exact ⟨s, by linarith, by linarith⟩
  · constructor
    · intro h
      by_cases h1 : (k - (m * r + q)) % ((p * q : ℕ) : ℤ) < (p : ℤ)
      · rw [if_pos h1] at h; omega
      · rw [if_neg h1, if_neg h2] at h; omega
    · rintro ⟨s, hs1, hs2⟩
      exact (h2 ((mod_lt_iff_exists_int (by omega) (by omega) _).mpr ⟨s, by linarith, by linarith⟩)).elim

private lemma chi_congr_k {p q r : ℕ} {k₁ k₂ m : ℤ}
    (hk : k₁ % ((p * q : ℕ) : ℤ) = k₂ % ((p * q : ℕ) : ℤ)) :
    chi p q r k₁ m = chi p q r k₂ m := by
  unfold chi
  have h1 : (k₁ - (m * r + q)) % ((p * q : ℕ) : ℤ) = (k₂ - (m * r + q)) % ((p * q : ℕ) : ℤ) := by
    rw [Int.sub_emod, hk, ← Int.sub_emod]
  have h2 : (k₁ - m * r) % ((p * q : ℕ) : ℤ) = (k₂ - m * r) % ((p * q : ℕ) : ℤ) := by
    rw [Int.sub_emod, hk, ← Int.sub_emod]
  rw [h1, h2]

private lemma chi_congr_m {p q r : ℕ} {k m₁ m₂ : ℤ}
    (hm : m₁ % ((p * q : ℕ) : ℤ) = m₂ % ((p * q : ℕ) : ℤ)) :
    chi p q r k m₁ = chi p q r k m₂ := by
  unfold chi
  have hmr : (m₁ * r) % ((p * q : ℕ) : ℤ) = (m₂ * r) % ((p * q : ℕ) : ℤ) := by
    rw [Int.mul_emod, hm, ← Int.mul_emod]
  have h1 : (k - (m₁ * r + q)) % ((p * q : ℕ) : ℤ) = (k - (m₂ * r + q)) % ((p * q : ℕ) : ℤ) := by
    rw [Int.sub_emod, Int.add_emod, hmr, ← Int.add_emod, ← Int.sub_emod]
  have h2 : (k - m₁ * r) % ((p * q : ℕ) : ℤ) = (k - m₂ * r) % ((p * q : ℕ) : ℤ) := by
    rw [Int.sub_emod, hmr, ← Int.sub_emod]
  rw [h1, h2]

private lemma chi_neg_r {p q r r' : ℕ} (hp : 3 ≤ p) (hpq_lt : p < q)
    (hsum : (r + r') % (p * q) = 0) (k m : ℤ) :
    chi p q r' ((p : ℤ) + q - 1 - k) m = -chi p q r k m := by
  have hp0 : 0 < p := by omega
  have hq0 : 0 < q := by omega
  have hpq_pos : (0 : ℤ) < ((p * q : ℕ) : ℤ) := by positivity
  have hsum_z : ((r : ℤ) + (r' : ℤ)) % ((p * q : ℕ) : ℤ) = 0 := by exact_mod_cast hsum
  have hmr : (m * (r' : ℤ)) % ((p * q : ℕ) : ℤ) = (-(m * (r : ℤ))) % ((p * q : ℕ) : ℤ) := by
    have : ((m * (r' : ℤ)) - (-(m * (r : ℤ)))) % ((p * q : ℕ) : ℤ) = 0 := by
      have hrew : m * (r' : ℤ) - -(m * (r : ℤ)) = m * ((r : ℤ) + (r' : ℤ)) := by ring
      rw [hrew, Int.mul_emod, hsum_z, mul_zero, Int.zero_emod]
    exact Int.emod_eq_emod_iff_emod_sub_eq_zero.mpr this
  have hflip : ∀ x : ℤ, ((p : ℤ) - 1 - x) % ((p * q : ℕ) : ℤ) < (p : ℤ) ↔
      x % ((p * q : ℕ) : ℤ) < (p : ℤ) := by
    intro x
    set t := x % ((p * q : ℕ) : ℤ)
    have ht0 : 0 ≤ t := Int.emod_nonneg x hpq_pos.ne'
    have ht1 : t < ((p * q : ℕ) : ℤ) := Int.emod_lt_of_pos x hpq_pos
    have heq : ((p : ℤ) - 1 - x) % ((p * q : ℕ) : ℤ) = ((p : ℤ) - 1 - t) % ((p * q : ℕ) : ℤ) := by
      rw [Int.sub_emod, Int.sub_emod ((p : ℤ) - 1) t, Int.emod_emod]
    rw [heq]
    by_cases hlt : t < (p : ℤ)
    · rw [Int.emod_eq_of_lt (by omega) (by push_cast; nlinarith)]
      omega
    · have hadd : ((p : ℤ) - 1 - t) % ((p * q : ℕ) : ℤ) =
          ((p : ℤ) - 1 - t + ((p * q : ℕ) : ℤ)) % ((p * q : ℕ) : ℤ) := by
        rw [Int.add_emod_right]
      rw [hadd, Int.emod_eq_of_lt (by omega) (by omega)]
      omega
  have hc1 : (((p : ℤ) + q - 1 - k) - (m * (r' : ℤ) + q)) % ((p * q : ℕ) : ℤ) =
      ((p : ℤ) - 1 - (k - m * (r : ℤ))) % ((p * q : ℕ) : ℤ) := by
    have hrew1 : ((p : ℤ) + q - 1 - k) - (m * (r' : ℤ) + q) =
        ((p : ℤ) - 1 - k) - m * (r' : ℤ) := by ring
    have hrew2 : (p : ℤ) - 1 - (k - m * (r : ℤ)) = ((p : ℤ) - 1 - k) - (-(m * (r : ℤ))) := by ring
    rw [hrew1, hrew2, Int.sub_emod, hmr, ← Int.sub_emod]
  have hc2 : (((p : ℤ) + q - 1 - k) - m * (r' : ℤ)) % ((p * q : ℕ) : ℤ) =
      ((p : ℤ) - 1 - (k - (m * (r : ℤ) + q))) % ((p * q : ℕ) : ℤ) := by
    have hrew1 : ((p : ℤ) + q - 1 - k) - m * (r' : ℤ) =
        ((p : ℤ) - 1 - k + q) - m * (r' : ℤ) := by ring
    have hrew2 : (p : ℤ) - 1 - (k - (m * (r : ℤ) + q)) =
        ((p : ℤ) - 1 - k + q) - (-(m * (r : ℤ))) := by ring
    rw [hrew1, hrew2, Int.sub_emod, hmr, ← Int.sub_emod]
  have hdisj := chi_disjoint hp hpq_lt k m (r := r)
  unfold chi
  rw [hc1, hc2]
  by_cases ha : (k - (m * (r : ℤ) + q)) % ((p * q : ℕ) : ℤ) < (p : ℤ)
  · have hb : ¬ (k - m * (r : ℤ)) % ((p * q : ℕ) : ℤ) < (p : ℤ) := fun hb => hdisj ⟨ha, hb⟩
    rw [if_neg (mt (hflip _).mp hb), if_pos ((hflip _).mpr ha), if_pos ha]
  · by_cases hb : (k - m * (r : ℤ)) % ((p * q : ℕ) : ℤ) < (p : ℤ)
    · rw [if_pos ((hflip _).mpr hb), if_neg ha, if_pos hb]; ring
    · rw [if_neg (mt (hflip _).mp hb), if_neg (mt (hflip _).mp ha), if_neg ha, if_neg hb]; ring

private def coeffInt (f : ℤ[X]) (k : ℤ) : ℤ :=
  if 0 ≤ k then f.coeff k.toNat else 0

private lemma zhao_zhang_formula {p q r : ℕ} (hp : 3 ≤ p) (hpq_lt : p < q) (hr : 1 < r)
    (hpq : Nat.Coprime p q) (hpr : Nat.Coprime p r) (hqr : Nat.Coprime q r) (k : ℤ) :
    coeffInt (Q3 p q r) k =
      ∑ m ∈ (range (p * q)).filter
          (fun m : ℕ => k + 1 + ((p * q : ℕ) : ℤ) ≤ (m : ℤ) * r + p + q),
        (Q2 p q).coeff m * chi p q r k (m : ℤ) := by
  classical
  have hp1 : 1 < p := by omega
  have hq1 : 1 < q := by omega
  have hpq_pos_nat : 0 < p * q := by positivity
  have hB := Q3_mul_identity_B hp1 hq1 hr hpq hpr hqr
  have hXp : (X : ℤ[X]) ^ p - 1 = (∑ j ∈ range p, (X : ℤ[X]) ^ j) * (X - 1) :=
    (geom_sum_mul (X : ℤ[X]) p).symm
  rw [hXp] at hB
  have hB' : Q3 p q r * (X ^ (p * q) - 1) =
      (Q2 p q).comp (X ^ r) * (∑ j ∈ range p, (X : ℤ[X]) ^ j) * (X ^ q - 1) := by
    refine mul_right_cancel₀ (by simpa using X_pow_sub_one_ne_zero zero_lt_one) ?_
    calc Q3 p q r * (X ^ (p * q) - 1) * (X - 1)
        = (Q2 p q).comp (X ^ r) * ((∑ j ∈ range p, X ^ j) * (X - 1)) * (X ^ q - 1) := hB
      _ = (Q2 p q).comp (X ^ r) * (∑ j ∈ range p, X ^ j) * (X ^ q - 1) * (X - 1) := by ring
  have hQ2_deg : (Q2 p q).natDegree < p * q := by
    by_cases h0 : Q2 p q = 0
    · rw [h0, natDegree_zero]; positivity
    · by_contra hge
      have hne := leadingCoeff_ne_zero.mpr h0
      rw [leadingCoeff, Q2_coeff_eq_zero_of_ge hp1 hq1 hpq (by omega)] at hne
      exact hne rfl
  have hQ2_sum : (Q2 p q).comp (X ^ r) =
      ∑ m ∈ range (p * q), C ((Q2 p q).coeff m) * (X : ℤ[X]) ^ (m * r) := by
    conv_lhs => rw [(Q2 p q).as_sum_range' (p * q) hQ2_deg]
    rw [Polynomial.sum_comp]
    refine sum_congr rfl fun m _ => ?_
    simp [← pow_mul, mul_comm]
  set RHS : ℤ[X] := (Q2 p q).comp (X ^ r) * (∑ j ∈ range p, (X : ℤ[X]) ^ j) * (X ^ q - 1)
  have hRHS_coeff : ∀ t : ℤ,
      coeffInt RHS t = ∑ m ∈ range (p * q), (Q2 p q).coeff m *
        ((if (m : ℤ) * r + q < t + 1 ∧ t + 1 ≤ (m : ℤ) * r + q + p then (1 : ℤ) else 0) -
         (if (m : ℤ) * r < t + 1 ∧ t + 1 ≤ (m : ℤ) * r + p then (1 : ℤ) else 0)) := by
    intro t
    have hexp : RHS = ∑ m ∈ range (p * q), C ((Q2 p q).coeff m) *
        ((∑ j ∈ range p, (X : ℤ[X]) ^ (m * r + q + j)) -
         (∑ j ∈ range p, (X : ℤ[X]) ^ (m * r + j))) := by
      dsimp [RHS]
      rw [hQ2_sum, sum_mul, sum_mul]
      refine sum_congr rfl fun m _ => ?_
      rw [mul_assoc, mul_assoc]
      congr 1
      rw [mul_sub, mul_one, mul_sub, sum_mul, mul_sum, mul_sum]
      congr 1
      · refine sum_congr rfl fun j _ => ?_
        rw [← pow_add, ← pow_add]; congr 1; omega
      · refine sum_congr rfl fun j _ => ?_
        rw [← pow_add]
    have hgeom : ∀ (a : ℕ),
        coeffInt (∑ j ∈ range p, (X : ℤ[X]) ^ (a + j)) t =
          if (a : ℤ) < t + 1 ∧ t + 1 ≤ (a : ℤ) + p then (1 : ℤ) else 0 := by
      intro a
      unfold coeffInt
      by_cases ht : 0 ≤ t
      · rw [if_pos ht, finsetSum_coeff]
        simp_rw [coeff_X_pow]
        split_ifs with h
        · have hlt : t.toNat - a < p := by omega
          rw [Finset.sum_eq_single (t.toNat - a)]
          · rw [if_pos (by omega)]
          · intro j _ hne; rw [if_neg (by omega)]
          · intro h0; exact (h0 (mem_range.mpr hlt)).elim
        · refine Finset.sum_eq_zero fun j hj => ?_
          have := mem_range.mp hj
          rw [if_neg (by omega)]
      · rw [if_neg ht, if_neg (by omega)]
    have hcoeff_lin : coeffInt RHS t = ∑ m ∈ range (p * q), (Q2 p q).coeff m *
        (coeffInt (∑ j ∈ range p, (X : ℤ[X]) ^ (m * r + q + j)) t -
         coeffInt (∑ j ∈ range p, (X : ℤ[X]) ^ (m * r + j)) t) := by
      unfold coeffInt
      by_cases ht : 0 ≤ t
      · simp only [if_pos ht, hexp, finsetSum_coeff, coeff_C_mul, coeff_sub]
      · simp [if_neg ht]
    rw [hcoeff_lin]
    refine sum_congr rfl fun m _ => ?_
    rw [hgeom (m * r + q), hgeom (m * r)]
    push_cast
    rfl
  set M : ℕ := k.natAbs + (Q3 p q r).natDegree + p * q * r + p + q + 2
  have hLHS_step : ∀ s : ℕ,
      coeffInt (Q3 p q r * (X ^ (p * q) - 1)) (k + ((s + 1 : ℕ) : ℤ) * ((p * q : ℕ) : ℤ)) =
        coeffInt (Q3 p q r) (k + (s : ℤ) * ((p * q : ℕ) : ℤ)) -
          coeffInt (Q3 p q r) (k + ((s + 1 : ℕ) : ℤ) * ((p * q : ℕ) : ℤ)) := by
    intro s
    set x : ℤ := k + (s : ℤ) * ((p * q : ℕ) : ℤ)
    have hstep_eq : k + ((s + 1 : ℕ) : ℤ) * ((p * q : ℕ) : ℤ) = x + ((p * q : ℕ) : ℤ) := by
      dsimp only [x]; push_cast; ring
    rw [hstep_eq]
    unfold coeffInt
    by_cases h1 : 0 ≤ x + ((p * q : ℕ) : ℤ)
    · simp only [if_pos h1, coeff_mul_X_pow_sub_one]
      by_cases h0 : 0 ≤ x
      · have hle : p * q ≤ (x + ((p * q : ℕ) : ℤ)).toNat := by omega
        have hsub : (x + ((p * q : ℕ) : ℤ)).toNat - p * q = x.toNat := by omega
        simp only [if_pos h0, if_pos hle, hsub]
      · have hlt : ¬ p * q ≤ (x + ((p * q : ℕ) : ℤ)).toNat := by omega
        simp only [if_neg h0, if_neg hlt]
    · have h0 : ¬ 0 ≤ x := by omega
      simp only [if_neg h1, if_neg h0, sub_self]
  have htelesc : ∑ s ∈ range M,
      coeffInt (Q3 p q r * (X ^ (p * q) - 1)) (k + ((s + 1 : ℕ) : ℤ) * ((p * q : ℕ) : ℤ)) =
      coeffInt (Q3 p q r) k := by
    have hsum : ∑ s ∈ range M,
        (coeffInt (Q3 p q r) (k + (s : ℤ) * ((p * q : ℕ) : ℤ)) -
         coeffInt (Q3 p q r) (k + ((s + 1 : ℕ) : ℤ) * ((p * q : ℕ) : ℤ))) =
        coeffInt (Q3 p q r) (k + (0 : ℤ) * ((p * q : ℕ) : ℤ)) -
          coeffInt (Q3 p q r) (k + (M : ℤ) * ((p * q : ℕ) : ℤ)) :=
      Finset.sum_range_sub' (fun s => coeffInt (Q3 p q r) (k + (s : ℤ) * ((p * q : ℕ) : ℤ))) M
    have hrew : ∑ s ∈ range M,
        coeffInt (Q3 p q r * (X ^ (p * q) - 1)) (k + ((s + 1 : ℕ) : ℤ) * ((p * q : ℕ) : ℤ)) =
        ∑ s ∈ range M,
          (coeffInt (Q3 p q r) (k + (s : ℤ) * ((p * q : ℕ) : ℤ)) -
           coeffInt (Q3 p q r) (k + ((s + 1 : ℕ) : ℤ) * ((p * q : ℕ) : ℤ))) :=
      sum_congr rfl fun s _ => hLHS_step s
    rw [hrew, hsum, zero_mul, add_zero]
    have hM0 : coeffInt (Q3 p q r) (k + (M : ℤ) * ((p * q : ℕ) : ℤ)) = 0 := by
      unfold coeffInt
      have hpq1 : (1 : ℤ) ≤ ((p * q : ℕ) : ℤ) := by exact_mod_cast hpq_pos_nat
      have hk_lo : -((k.natAbs : ℤ)) ≤ k := by omega
      have hM_ge : (k.natAbs : ℤ) + ((Q3 p q r).natDegree : ℤ) + 1 ≤ (M : ℤ) := by
        have : k.natAbs + (Q3 p q r).natDegree + 1 ≤ M := by dsimp only [M]; omega
        exact_mod_cast this
      have hM_mul : (M : ℤ) ≤ (M : ℤ) * ((p * q : ℕ) : ℤ) := by nlinarith
      have hgt : ((Q3 p q r).natDegree : ℤ) < k + (M : ℤ) * ((p * q : ℕ) : ℤ) := by linarith
      have hpos : 0 ≤ k + (M : ℤ) * ((p * q : ℕ) : ℤ) := by omega
      rw [if_pos hpos]
      exact coeff_eq_zero_of_natDegree_lt (by omega)
    rw [hM0, sub_zero]
  rw [← htelesc, hB']
  have hswap : ∑ s ∈ range M, coeffInt RHS (k + ((s + 1 : ℕ) : ℤ) * ((p * q : ℕ) : ℤ)) =
      ∑ m ∈ range (p * q), (Q2 p q).coeff m *
        ∑ s ∈ range M,
          ((if (m : ℤ) * r + q < k + 1 + ((s + 1 : ℕ) : ℤ) * ((p * q : ℕ) : ℤ) ∧
               k + 1 + ((s + 1 : ℕ) : ℤ) * ((p * q : ℕ) : ℤ) ≤ (m : ℤ) * r + q + p
            then (1 : ℤ) else 0) -
           (if (m : ℤ) * r < k + 1 + ((s + 1 : ℕ) : ℤ) * ((p * q : ℕ) : ℤ) ∧
               k + 1 + ((s + 1 : ℕ) : ℤ) * ((p * q : ℕ) : ℤ) ≤ (m : ℤ) * r + p
            then (1 : ℤ) else 0)) := by
    simp_rw [hRHS_coeff]
    rw [Finset.sum_comm]
    refine sum_congr rfl fun m _ => ?_
    rw [Finset.mul_sum]
    refine sum_congr rfl fun s _ => ?_
    congr 1
    have h1 : k + ((s + 1 : ℕ) : ℤ) * ((p * q : ℕ) : ℤ) + 1 =
        k + 1 + ((s + 1 : ℕ) : ℤ) * ((p * q : ℕ) : ℤ) := by ring
    rw [h1]
  rw [hswap, Finset.sum_filter]
  refine sum_congr rfl fun m hm => ?_
  have hm_lt : m < p * q := mem_range.mp hm
  have hcount : ∀ (a : ℤ),
      a + p ≤ (m : ℤ) * r + p + q →
      (m : ℤ) * r ≤ a →
      ∑ s ∈ range M,
        (if a < k + 1 + ((s + 1 : ℕ) : ℤ) * ((p * q : ℕ) : ℤ) ∧
            k + 1 + ((s + 1 : ℕ) : ℤ) * ((p * q : ℕ) : ℤ) ≤ a + p
         then (1 : ℤ) else 0) =
        if (k + 1 + ((p * q : ℕ) : ℤ) ≤ (m : ℤ) * r + p + q) ∧
           (∃ s : ℤ, a < k + 1 + s * ((p * q : ℕ) : ℤ) ∧
             k + 1 + s * ((p * q : ℕ) : ℤ) ≤ a + p)
        then 1 else 0 := by
    intro a ha1 ha2
    have hpq_pos : (0 : ℤ) < ((p * q : ℕ) : ℤ) := by exact_mod_cast hpq_pos_nat
    by_cases hcond : (k + 1 + ((p * q : ℕ) : ℤ) ≤ (m : ℤ) * r + p + q) ∧
        (∃ s : ℤ, a < k + 1 + s * ((p * q : ℕ) : ℤ) ∧
          k + 1 + s * ((p * q : ℕ) : ℤ) ≤ a + p)
    · rw [if_pos hcond]
      obtain ⟨hm_ge, s₀, hs₀1, hs₀2⟩ := hcond
      have hs₀_pos : 1 ≤ s₀ := by
        by_contra hle
        have hs0 : s₀ ≤ 0 := by omega
        have hmul0 : s₀ * ((p * q : ℕ) : ℤ) ≤ 0 :=
          mul_nonpos_of_nonpos_of_nonneg hs0 hpq_pos.le
        have hpq_gt : (p : ℤ) + q < ((p * q : ℕ) : ℤ) := by
          rw [Nat.cast_mul]; nlinarith only [hp, hpq_lt]
        linarith
      have hs₀_lt : s₀ ≤ (M : ℤ) := by
        have hpq1 : (1 : ℤ) ≤ ((p * q : ℕ) : ℤ) := by exact_mod_cast hpq_pos_nat
        have hk_lo : -((k.natAbs : ℤ)) ≤ k := by omega
        have hmr : (m : ℤ) * r ≤ ((p * q * r : ℕ) : ℤ) := by
          have : m * r ≤ p * q * r := Nat.mul_le_mul_right r hm_lt.le
          exact_mod_cast this
        have hM_ge : (k.natAbs : ℤ) + ((p * q * r : ℕ) : ℤ) + p + q + 1 ≤ (M : ℤ) := by
          have : k.natAbs + p * q * r + p + q + 1 ≤ M := by dsimp only [M]; omega
          exact_mod_cast this
        have hM_mul : ((M + 1 : ℕ) : ℤ) ≤ ((M + 1 : ℕ) : ℤ) * ((p * q : ℕ) : ℤ) := by
          simpa using mul_le_mul_of_nonneg_left hpq1 (by positivity : (0 : ℤ) ≤ ((M + 1 : ℕ) : ℤ))
        have hM_big : (m : ℤ) * r + p + q < k + 1 + ((M + 1 : ℕ) : ℤ) * ((p * q : ℕ) : ℤ) := by
          have hM1 : ((M + 1 : ℕ) : ℤ) = (M : ℤ) + 1 := by push_cast; ring
          linarith
        by_contra hgt
        have hge : ((M + 1 : ℕ) : ℤ) ≤ s₀ := by push_cast; omega
        have hsmul : ((M + 1 : ℕ) : ℤ) * ((p * q : ℕ) : ℤ) ≤ s₀ * ((p * q : ℕ) : ℤ) :=
          mul_le_mul_of_nonneg_right hge hpq_pos.le
        linarith
      set s_nat : ℕ := (s₀ - 1).toNat
      have hs_nat_mem : s_nat ∈ range M := mem_range.mpr (by omega)
      have hs_nat_cast : ((s_nat + 1 : ℕ) : ℤ) = s₀ := by omega
      rw [Finset.sum_eq_single s_nat]
      · rw [hs_nat_cast, if_pos ⟨hs₀1, hs₀2⟩]
      · intro s _ hne
        rw [if_neg]
        rintro ⟨hsa, hsb⟩
        have hne_z : ((s + 1 : ℕ) : ℤ) ≠ s₀ := by omega
        have hp_lt_pq : (p : ℤ) < ((p * q : ℕ) : ℤ) := by
          rw [Nat.cast_mul]; nlinarith only [hp, hpq_lt]
        rcases lt_or_gt_of_ne hne_z with hlt | hgt
        · have hle : ((s + 1 : ℕ) : ℤ) + 1 ≤ s₀ := by omega
          have hmul := mul_le_mul_of_nonneg_right hle hpq_pos.le
          linarith
        · have hle : s₀ + 1 ≤ ((s + 1 : ℕ) : ℤ) := by omega
          have hmul := mul_le_mul_of_nonneg_right hle hpq_pos.le
          linarith
      · intro h0; exact (h0 hs_nat_mem).elim
    · rw [if_neg hcond]
      refine Finset.sum_eq_zero fun s _ => ?_
      rw [if_neg]
      rintro ⟨hsa, hsb⟩
      apply hcond
      refine ⟨?_, ((s + 1 : ℕ) : ℤ), hsa, hsb⟩
      have h1 : (1 : ℤ) ≤ ((s + 1 : ℕ) : ℤ) := by omega
      have hmul := mul_le_mul_of_nonneg_right h1 hpq_pos.le
      linarith
  rw [Finset.sum_sub_distrib, hcount ((m : ℤ) * r + q) (by omega) (by omega),
      hcount ((m : ℤ) * r) (by omega) (by omega)]
  by_cases hm_cond : k + 1 + ((p * q : ℕ) : ℤ) ≤ (m : ℤ) * r + p + q
  · rw [if_pos hm_cond]
    congr 1
    have hdisj := chi_disjoint hp hpq_lt k m (r := r)
    have h1 := chi_eq_one_iff hp hpq_lt k m (r := r)
    have h2 := chi_eq_neg_one_iff hp hpq_lt k m (r := r)
    by_cases c1 : ∃ s : ℤ, (m : ℤ) * r + q < k + 1 + s * ((p * q : ℕ) : ℤ) ∧
        k + 1 + s * ((p * q : ℕ) : ℤ) ≤ (m : ℤ) * r + q + p
    · have hc1 : chi p q r k m = 1 := h1.mpr c1
      have nc2 : ¬ ∃ s : ℤ, (m : ℤ) * r < k + 1 + s * ((p * q : ℕ) : ℤ) ∧
          k + 1 + s * ((p * q : ℕ) : ℤ) ≤ (m : ℤ) * r + p := fun c2 => by
        have := h2.mpr c2; omega
      have hpos1 : (k + 1 + ((p * q : ℕ) : ℤ) ≤ (m : ℤ) * r + p + q) ∧
          (∃ s : ℤ, (m : ℤ) * r + q < k + 1 + s * ((p * q : ℕ) : ℤ) ∧
            k + 1 + s * ((p * q : ℕ) : ℤ) ≤ (m : ℤ) * r + q + p) := ⟨hm_cond, c1⟩
      have hneg2 : ¬ ((k + 1 + ((p * q : ℕ) : ℤ) ≤ (m : ℤ) * r + p + q) ∧
          (∃ s : ℤ, (m : ℤ) * r < k + 1 + s * ((p * q : ℕ) : ℤ) ∧
            k + 1 + s * ((p * q : ℕ) : ℤ) ≤ (m : ℤ) * r + p)) := fun h => nc2 h.2
      rw [if_pos hpos1, if_neg hneg2, hc1]; ring
    · by_cases c2 : ∃ s : ℤ, (m : ℤ) * r < k + 1 + s * ((p * q : ℕ) : ℤ) ∧
          k + 1 + s * ((p * q : ℕ) : ℤ) ≤ (m : ℤ) * r + p
      · have hc2 : chi p q r k m = -1 := h2.mpr c2
        have hneg1 : ¬ ((k + 1 + ((p * q : ℕ) : ℤ) ≤ (m : ℤ) * r + p + q) ∧
            (∃ s : ℤ, (m : ℤ) * r + q < k + 1 + s * ((p * q : ℕ) : ℤ) ∧
              k + 1 + s * ((p * q : ℕ) : ℤ) ≤ (m : ℤ) * r + q + p)) := fun h => c1 h.2
        have hpos2 : (k + 1 + ((p * q : ℕ) : ℤ) ≤ (m : ℤ) * r + p + q) ∧
            (∃ s : ℤ, (m : ℤ) * r < k + 1 + s * ((p * q : ℕ) : ℤ) ∧
              k + 1 + s * ((p * q : ℕ) : ℤ) ≤ (m : ℤ) * r + p) := ⟨hm_cond, c2⟩
        rw [if_neg hneg1, if_pos hpos2, hc2]; ring
      · have hc0 : chi p q r k m = 0 := by
          unfold chi
          rw [if_neg fun h => c1 ((chi_eq_one_iff hp hpq_lt k m (r := r)).mp (by unfold chi; rw [if_pos h])),
              if_neg fun h => c2 ((chi_eq_neg_one_iff hp hpq_lt k m (r := r)).mp
                (by unfold chi; rw [if_neg (fun h' => hdisj ⟨h', h⟩), if_pos h]))]
        have hneg1 : ¬ ((k + 1 + ((p * q : ℕ) : ℤ) ≤ (m : ℤ) * r + p + q) ∧
            (∃ s : ℤ, (m : ℤ) * r + q < k + 1 + s * ((p * q : ℕ) : ℤ) ∧
              k + 1 + s * ((p * q : ℕ) : ℤ) ≤ (m : ℤ) * r + q + p)) := fun h => c1 h.2
        have hneg2 : ¬ ((k + 1 + ((p * q : ℕ) : ℤ) ≤ (m : ℤ) * r + p + q) ∧
            (∃ s : ℤ, (m : ℤ) * r < k + 1 + s * ((p * q : ℕ) : ℤ) ∧
              k + 1 + s * ((p * q : ℕ) : ℤ) ≤ (m : ℤ) * r + p)) := fun h => c2 h.2
        rw [if_neg hneg1, if_neg hneg2, hc0]; ring
  · have hneg1 : ¬ ((k + 1 + ((p * q : ℕ) : ℤ) ≤ (m : ℤ) * r + p + q) ∧
        (∃ s : ℤ, (m : ℤ) * r + q < k + 1 + s * ((p * q : ℕ) : ℤ) ∧
          k + 1 + s * ((p * q : ℕ) : ℤ) ≤ (m : ℤ) * r + q + p)) := fun h => hm_cond h.1
    have hneg2 : ¬ ((k + 1 + ((p * q : ℕ) : ℤ) ≤ (m : ℤ) * r + p + q) ∧
        (∃ s : ℤ, (m : ℤ) * r < k + 1 + s * ((p * q : ℕ) : ℤ) ∧
          k + 1 + s * ((p * q : ℕ) : ℤ) ≤ (m : ℤ) * r + p)) := fun h => hm_cond h.1
    rw [if_neg hm_cond, if_neg hneg1, if_neg hneg2, sub_self, mul_zero]

private lemma zhao_zhang_sum_zero {p q r : ℕ} (hp : 3 ≤ p) (hpq_lt : p < q) (hr : 1 < r)
    (hpq : Nat.Coprime p q) (hpr : Nat.Coprime p r) (hqr : Nat.Coprime q r) (k : ℤ) :
    ∑ m ∈ range (p * q), (Q2 p q).coeff m * chi p q r k (m : ℤ) = 0 := by
  have hp0 : 0 < p := by omega
  have hq0 : 0 < q := by omega
  set t : ℤ := (k.natAbs : ℤ) + 2
  set k' : ℤ := k - t * ((p * q : ℕ) : ℤ)
  have hpq_pos : (0 : ℤ) < ((p * q : ℕ) : ℤ) := by positivity
  have hk_hi : k ≤ (k.natAbs : ℤ) := Int.le_natAbs
  have hpq_ge : (1 : ℤ) ≤ ((p * q : ℕ) : ℤ) := by omega
  have hpq_big : (p : ℤ) + q < ((p * q : ℕ) : ℤ) := by push_cast; nlinarith
  have ht_pos : (2 : ℤ) ≤ t := by dsimp only [t]; omega
  have hk'_neg : k' < 0 := by
    have : t * 1 ≤ t * ((p * q : ℕ) : ℤ) := mul_le_mul_of_nonneg_left hpq_ge (by omega)
    dsimp only [k', t] at this ⊢; linarith
  have hk'_lo : k' + 1 + ((p * q : ℕ) : ℤ) ≤ (p : ℤ) + q := by
    have : (t - 1) * 1 ≤ (t - 1) * ((p * q : ℕ) : ℤ) :=
      mul_le_mul_of_nonneg_left hpq_ge (by omega)
    dsimp only [k', t] at this ⊢; linarith
  have hf := zhao_zhang_formula hp hpq_lt hr hpq hpr hqr k'
  have hLHS : coeffInt (Q3 p q r) k' = 0 := by unfold coeffInt; rw [if_neg (by omega)]
  rw [hLHS] at hf
  have hfilt : (range (p * q)).filter
      (fun m : ℕ => k' + 1 + ((p * q : ℕ) : ℤ) ≤ (m : ℤ) * r + p + q) = range (p * q) := by
    refine filter_true_of_mem fun m _ => ?_
    have : (0 : ℤ) ≤ (m : ℤ) * r := by positivity
    linarith
  rw [hfilt] at hf
  calc ∑ m ∈ range (p * q), (Q2 p q).coeff m * chi p q r k (m : ℤ)
      = ∑ m ∈ range (p * q), (Q2 p q).coeff m * chi p q r k' (m : ℤ) := by
        refine sum_congr rfl fun m _ => ?_
        congr 1
        refine chi_congr_k ?_
        dsimp only [k']
        rw [sub_eq_add_neg, ← neg_mul, Int.add_mul_emod_self_right]
    _ = 0 := hf.symm

private lemma flip_r_bound {p q r : ℕ} (hp : 3 ≤ p) (hpq_lt : p < q) (hr : 1 < r)
    (hpq : Nat.Coprime p q) (hpr : Nat.Coprime p r) (hqr : Nat.Coprime q r) (i : ℕ) :
    ∃ (r' : ℕ) (i' : ℕ), p < r' ∧ Nat.Coprime p r' ∧ Nat.Coprime q r' ∧
      invMod r' p = p - invMod r p ∧
      |(Q3 p q r).coeff i| ≤ |(Q3 p q r').coeff i'| := by
  have hp0 : 0 < p := by omega
  have hq0 : 0 < q := by omega
  set r' : ℕ := 2 * (p * q) - r % (p * q)
  have hpq_pos : 0 < p * q := by positivity
  have hrmod_lt : r % (p * q) < p * q := Nat.mod_lt r hpq_pos
  have hr'_ge : p * q < r' := by omega
  have hr'_gt_p : p < r' := by nlinarith
  have hsum_pq : (r + r') % (p * q) = 0 := by
    have hdiv := Nat.div_add_mod r (p * q)
    have hrew : r + r' = (r / (p * q) + 2) * (p * q) := by
      have : (r / (p * q) + 2) * (p * q) = p * q * (r / (p * q)) + 2 * (p * q) := by ring
      omega
    rw [hrew, Nat.mul_mod_left]
  have hsum_p : (r + r') % p = 0 := by
    have : p ∣ (r + r') := dvd_trans (dvd_mul_right p q) (Nat.dvd_of_mod_eq_zero hsum_pq)
    exact Nat.mod_eq_zero_of_dvd this
  have hcop_pr' : Nat.Coprime p r' := by
    have hdvd : p ∣ r + r' := Nat.dvd_of_mod_eq_zero hsum_p
    obtain ⟨t, ht⟩ := hdvd
    have : Nat.gcd p r' = Nat.gcd p r := by
      have hr1 : Nat.gcd p r' ∣ r := by
        have ha : Nat.gcd p r' ∣ p * t := dvd_mul_of_dvd_left (Nat.gcd_dvd_left _ _) t
        have hb : Nat.gcd p r' ∣ r' := Nat.gcd_dvd_right _ _
        rw [← ht] at ha
        exact (Nat.dvd_add_left hb).mp ha
      have hle1 : Nat.gcd p r' ∣ Nat.gcd p r := Nat.dvd_gcd (Nat.gcd_dvd_left _ _) hr1
      have hr2 : Nat.gcd p r ∣ r' := by
        have ha : Nat.gcd p r ∣ p * t := dvd_mul_of_dvd_left (Nat.gcd_dvd_left _ _) t
        have hb : Nat.gcd p r ∣ r := Nat.gcd_dvd_right _ _
        rw [← ht] at ha
        exact (Nat.dvd_add_right hb).mp ha
      have hle2 : Nat.gcd p r ∣ Nat.gcd p r' := Nat.dvd_gcd (Nat.gcd_dvd_left _ _) hr2
      exact Nat.dvd_antisymm hle1 hle2
    rw [Nat.Coprime, this, hpr.gcd_eq_one]
  have hcop_qr' : Nat.Coprime q r' := by
    have hdvd : q ∣ r + r' := dvd_trans (dvd_mul_left q p) (Nat.dvd_of_mod_eq_zero hsum_pq)
    obtain ⟨t, ht⟩ := hdvd
    have : Nat.gcd q r' = Nat.gcd q r := by
      have hr1 : Nat.gcd q r' ∣ r := by
        have ha : Nat.gcd q r' ∣ q * t := dvd_mul_of_dvd_left (Nat.gcd_dvd_left _ _) t
        have hb : Nat.gcd q r' ∣ r' := Nat.gcd_dvd_right _ _
        rw [← ht] at ha
        exact (Nat.dvd_add_left hb).mp ha
      have hle1 : Nat.gcd q r' ∣ Nat.gcd q r := Nat.dvd_gcd (Nat.gcd_dvd_left _ _) hr1
      have hr2 : Nat.gcd q r ∣ r' := by
        have ha : Nat.gcd q r ∣ q * t := dvd_mul_of_dvd_left (Nat.gcd_dvd_left _ _) t
        have hb : Nat.gcd q r ∣ r := Nat.gcd_dvd_right _ _
        rw [← ht] at ha
        exact (Nat.dvd_add_right hb).mp ha
      have hle2 : Nat.gcd q r ∣ Nat.gcd q r' := Nat.dvd_gcd (Nat.gcd_dvd_left _ _) hr2
      exact Nat.dvd_antisymm hle1 hle2
    rw [Nat.Coprime, this, hqr.gcd_eq_one]
  have hinv_r' : invMod r' p = p - invMod r p :=
    invMod_neg_mod (by omega) hpr.symm hcop_pr'.symm hsum_p
  have hf := zhao_zhang_formula hp hpq_lt hr hpq hpr hqr (i : ℤ)
  have hci : coeffInt (Q3 p q r) (i : ℤ) = (Q3 p q r).coeff i := by
    unfold coeffInt; simp
  rw [hci] at hf
  set num : ℤ := (i : ℤ) + 1 + ((p * q : ℕ) : ℤ) - p - q
  set j₀ : ℕ := if num ≤ 0 then 0 else ((num + (r : ℤ) - 1) / (r : ℤ)).toNat
  have hfilt_eq : (range (p * q)).filter
      (fun m : ℕ => (i : ℤ) + 1 + ((p * q : ℕ) : ℤ) ≤ (m : ℤ) * r + p + q) =
      (range (p * q)).filter (fun m : ℕ => j₀ ≤ m) := by
    refine filter_congr fun m _ => ?_
    have hnum_def : num = (i : ℤ) + 1 + ((p * q : ℕ) : ℤ) - p - q := rfl
    by_cases hnum : num ≤ 0
    · have hj0 : j₀ = 0 := if_pos hnum
      rw [hj0]
      constructor
      · intro _; exact Nat.zero_le m
      · intro _
        have : (0 : ℤ) ≤ (m : ℤ) * r := by positivity
        linarith
    · have hj0 : j₀ = ((num + (r : ℤ) - 1) / (r : ℤ)).toNat := if_neg hnum
      rw [hj0]
      have hr_pos : (0 : ℤ) < (r : ℤ) := by omega
      have hdiv_nn : 0 ≤ (num + (r : ℤ) - 1) / (r : ℤ) :=
        Int.ediv_nonneg (by omega) hr_pos.le
      constructor
      · intro h
        have h1 : num + (r : ℤ) - 1 ≤ (m : ℤ) * (r : ℤ) + ((r : ℤ) - 1) := by linarith
        have h2 := Int.ediv_le_ediv hr_pos h1
        have h3 : ((m : ℤ) * (r : ℤ) + ((r : ℤ) - 1)) / (r : ℤ) = (m : ℤ) := by
          rw [Int.add_ediv_of_dvd_left (dvd_mul_left _ _), Int.mul_ediv_cancel _ hr_pos.ne',
              Int.ediv_eq_zero_of_lt (by omega) (by omega), add_zero]
        rw [h3] at h2
        omega
      · intro h
        have hle : (num + (r : ℤ) - 1) / (r : ℤ) ≤ (m : ℤ) := by omega
        have hdm := Int.mul_ediv_add_emod (num + (r : ℤ) - 1) (r : ℤ)
        have hmod := Int.emod_lt_of_pos (num + (r : ℤ) - 1) hr_pos
        have hmul : (r : ℤ) * ((num + (r : ℤ) - 1) / (r : ℤ)) ≤ (r : ℤ) * (m : ℤ) :=
          mul_le_mul_of_nonneg_left hle hr_pos.le
        linarith
  rw [hfilt_eq] at hf
  by_cases hj₀_ge : p * q ≤ j₀
  · refine ⟨r', 0, hr'_gt_p, hcop_pr', hcop_qr', hinv_r', ?_⟩
    have hempty : (range (p * q)).filter (fun m : ℕ => j₀ ≤ m) = ∅ := by
      ext m; simp only [mem_filter, mem_range, notMem_empty, iff_false]; omega
    rw [hempty, sum_empty] at hf
    rw [hf, abs_zero]
    exact abs_nonneg _
  · set target : ℤ := (p : ℤ) + q - 1 - (i : ℤ)
    set hi : ℤ := (j₀ : ℤ) * (r' : ℤ) + p + q - 1 - ((p * q : ℕ) : ℤ)
    set d : ℤ := (hi - target) % ((p * q : ℕ) : ℤ)
    set k' : ℤ := hi - d
    have hpq_z_pos : (0 : ℤ) < ((p * q : ℕ) : ℤ) := by positivity
    have hd0 : 0 ≤ d := Int.emod_nonneg _ hpq_z_pos.ne'
    have hd1 : d < ((p * q : ℕ) : ℤ) := Int.emod_lt_of_pos _ hpq_z_pos
    have hr'_ge_z : ((p * q : ℕ) : ℤ) < (r' : ℤ) := by exact_mod_cast hr'_ge
    have hk'_mod : k' % ((p * q : ℕ) : ℤ) = target % ((p * q : ℕ) : ℤ) := by
      have : (k' - target) % ((p * q : ℕ) : ℤ) = 0 := by
        have hrew : k' - target = (hi - target) - (hi - target) % ((p * q : ℕ) : ℤ) := by
          dsimp only [k', d]; ring
        rw [hrew, Int.sub_emod, Int.emod_emod, sub_self, Int.zero_emod]
      exact Int.emod_eq_emod_iff_emod_sub_eq_zero.mpr this
    have hk'_lo : ((j₀ : ℤ) - 1) * (r' : ℤ) + p + q < k' + 1 + ((p * q : ℕ) : ℤ) := by
      dsimp only [k', hi]; linarith
    have hk'_hi : k' + 1 + ((p * q : ℕ) : ℤ) ≤ (j₀ : ℤ) * (r' : ℤ) + p + q := by
      dsimp only [k', hi]; linarith
    have hf' := zhao_zhang_formula hp hpq_lt (by omega : 1 < r') hpq hcop_pr' hcop_qr' k'
    have hfilt' : (range (p * q)).filter
        (fun m : ℕ => k' + 1 + ((p * q : ℕ) : ℤ) ≤ (m : ℤ) * r' + p + q) =
        (range (p * q)).filter (fun m : ℕ => j₀ ≤ m) := by
      refine filter_congr fun m _ => ?_
      have hr'_nn : (0 : ℤ) ≤ (r' : ℤ) := by positivity
      constructor
      · intro h
        by_contra hlt
        have hm_le : (m : ℤ) ≤ (j₀ : ℤ) - 1 := by omega
        have hmul := mul_le_mul_of_nonneg_right hm_le hr'_nn
        linarith
      · intro h
        have hj_le : (j₀ : ℤ) ≤ (m : ℤ) := by omega
        have hmul := mul_le_mul_of_nonneg_right hj_le hr'_nn
        linarith
    rw [hfilt'] at hf'
    have hsum_eq : coeffInt (Q3 p q r') k' = -(Q3 p q r).coeff i := by
      rw [hf', hf, ← Finset.sum_neg_distrib]
      refine sum_congr rfl fun m _ => ?_
      rw [chi_congr_k hk'_mod, chi_neg_r hp hpq_lt hsum_pq (i : ℤ) (m : ℤ)]
      ring
    by_cases hk'_nn : 0 ≤ k'
    · refine ⟨r', k'.toNat, hr'_gt_p, hcop_pr', hcop_qr', hinv_r', ?_⟩
      have h1 : coeffInt (Q3 p q r') k' = (Q3 p q r').coeff k'.toNat := by
        unfold coeffInt; rw [if_pos hk'_nn]
      rw [h1] at hsum_eq
      rw [hsum_eq, abs_neg]
    · refine ⟨r', 0, hr'_gt_p, hcop_pr', hcop_qr', hinv_r', ?_⟩
      have h1 : coeffInt (Q3 p q r') k' = 0 := by unfold coeffInt; rw [if_neg hk'_nn]
      rw [h1] at hsum_eq
      have h0 : (Q3 p q r).coeff i = 0 := by omega
      rw [h0, abs_zero]
      exact abs_nonneg _

private lemma chain_reduction {p q₁ r₁ : ℕ} (hp3 : 3 ≤ p) (hp_odd : Odd p)
    (hq₁ : p < q₁) (hr₁ : p < r₁)
    (hpq₁ : Nat.Coprime p q₁) (hpr₁ : Nat.Coprime p r₁) (hqr₁ : Nat.Coprime q₁ r₁) (i₁ : ℕ) :
    ∃ (q r i : ℕ), p < q ∧ p < r ∧
      Nat.Coprime p q ∧ Nat.Coprime p r ∧ Nat.Coprime q r ∧
      p - invMod q p ≤ invMod r p ∧
      invMod r p < p - invMod r p ∧
      p - invMod r p ≤ invMod q p ∧
      |(Q3 p q₁ r₁).coeff i₁| ≤ |(Q3 p q r).coeff i| := by
  have hp1 : 1 < p := by omega
  -- Step 1: ensure min (q_p*, p - q_p*) ≤ min (r_p*, p - r_p*) by swapping (q, r) if needed
  obtain ⟨q₂, r₂, hq₂, hr₂, hpq₂, hpr₂, hqr₂, hmin, hle₂⟩ :
      ∃ q₂ r₂, p < q₂ ∧ p < r₂ ∧ Nat.Coprime p q₂ ∧ Nat.Coprime p r₂ ∧ Nat.Coprime q₂ r₂ ∧
        min (invMod q₂ p) (p - invMod q₂ p) ≤ min (invMod r₂ p) (p - invMod r₂ p) ∧
        |(Q3 p q₁ r₁).coeff i₁| ≤ |(Q3 p q₂ r₂).coeff i₁| := by
    by_cases h : min (invMod q₁ p) (p - invMod q₁ p) ≤ min (invMod r₁ p) (p - invMod r₁ p)
    · exact ⟨q₁, r₁, hq₁, hr₁, hpq₁, hpr₁, hqr₁, h, le_rfl⟩
    · refine ⟨r₁, q₁, hr₁, hq₁, hpr₁, hpq₁, hqr₁.symm, by omega, ?_⟩
      rw [Q3_swap_qr]
  -- Step 2: ensure invMod q₃ p > p / 2 by flipping q via swap-flip-swap if needed
  obtain ⟨q₃, r₃, i₃, hq₃, hr₃, hpq₃, hpr₃, hqr₃, hmin₃, hq₃_hi, hle₃⟩ :
      ∃ q₃ r₃ i₃, p < q₃ ∧ p < r₃ ∧ Nat.Coprime p q₃ ∧ Nat.Coprime p r₃ ∧ Nat.Coprime q₃ r₃ ∧
        min (invMod q₃ p) (p - invMod q₃ p) ≤ min (invMod r₃ p) (p - invMod r₃ p) ∧
        p - invMod q₃ p < invMod q₃ p ∧
        |(Q3 p q₂ r₂).coeff i₁| ≤ |(Q3 p q₃ r₃).coeff i₃| := by
    obtain ⟨m, hm⟩ := hp_odd
    have hltq := invMod_lt (a := q₂) hp1
    by_cases h : p - invMod q₂ p < invMod q₂ p
    · exact ⟨q₂, r₂, i₁, hq₂, hr₂, hpq₂, hpr₂, hqr₂, hmin, h, le_rfl⟩
    · obtain ⟨q₃, i₃, hq₃, hpq₃, hrq₃, hinv_q₃, hbound⟩ :=
        flip_r_bound hp3 hr₂ (by omega) hpr₂ hpq₂ hqr₂.symm i₁
      rw [Q3_swap_qr p r₂ q₂, Q3_swap_qr p r₂ q₃] at hbound
      refine ⟨q₃, r₂, i₃, hq₃, hr₂, hpq₃, hpr₂, hrq₃.symm, ?_, ?_, hbound⟩
      · rw [hinv_q₃, Nat.sub_sub_self hltq.le, min_comm]; exact hmin
      · rw [hinv_q₃]; omega
  -- Step 3: ensure invMod r p < p - invMod r p by flipping r if needed
  obtain ⟨m, hm⟩ := hp_odd
  have hltr := invMod_lt (a := r₃) hp1
  by_cases h : invMod r₃ p < p - invMod r₃ p
  · refine ⟨q₃, r₃, i₃, hq₃, hr₃, hpq₃, hpr₃, hqr₃, ?_, h, ?_, hle₂.trans hle₃⟩ <;> omega
  · obtain ⟨r₄, i₄, hr₄, hpr₄, hqr₄, hinv_r₄, hbound⟩ :=
      flip_r_bound hp3 hq₃ (by omega) hpq₃ hpr₃ hqr₃ i₃
    refine ⟨q₃, r₄, i₄, hq₃, hr₄, hpq₃, hpr₄, hqr₄, ?_, ?_, ?_,
      (hle₂.trans hle₃).trans hbound⟩ <;> rw [hinv_r₄] <;> omega

end ZhaoZhang

section CorrectedBeiter

private structure BeiterCtx where
  p : ℕ
  q : ℕ
  r : ℕ
  i : ℕ
  j : ℕ
  hp3 : 3 ≤ p
  hp_odd : Odd p
  hpq_lt : p < q
  hpr_lt : p < r
  hpq : Nat.Coprime p q
  hpr : Nat.Coprime p r
  hqr : Nat.Coprime q r
  hchain1_raw : p - invMod q p ≤ invMod r p
  hchain2_raw : invMod r p < p - invMod r p
  hchain3_raw : p - invMod r p ≤ invMod q p
  hr3_raw : 3 * invMod r p < p
  hminus : 3 * (∑ m ∈ (range (p * q)).filter (fun m : ℕ => j ≤ m),
      (Q2 p q).coeff m * chi p q r (i : ℤ) (m : ℤ)) < -2 * (p : ℤ)
  hplus : 2 * (p : ℤ) < 3 * (∑ m ∈ (range (p * q)).filter (fun m : ℕ => m < j),
      (Q2 p q).coeff m * chi p q r (i : ℤ) (m : ℤ))

namespace BeiterCtx

private abbrev q' (c : BeiterCtx) : ℕ := invMod c.q c.p
private abbrev r' (c : BeiterCtx) : ℕ := invMod c.r c.p
private abbrev p' (c : BeiterCtx) : ℕ := invMod c.p c.q
private abbrev qbar (c : BeiterCtx) : ℕ := c.q % c.p

private lemma hchain1 (c : BeiterCtx) : c.p - c.q' ≤ c.r' := c.hchain1_raw
private lemma hchain2 (c : BeiterCtx) : c.r' < c.p - c.r' := c.hchain2_raw
private lemma hchain3 (c : BeiterCtx) : c.p - c.r' ≤ c.q' := c.hchain3_raw
private lemma hr3 (c : BeiterCtx) : 3 * c.r' < c.p := c.hr3_raw

private lemma hp1 (c : BeiterCtx) : 1 < c.p := by have := c.hp3; omega
private lemma hq1 (c : BeiterCtx) : 1 < c.q := by have := c.hp3; have := c.hpq_lt; omega
private lemma hr1 (c : BeiterCtx) : 1 < c.r := by have := c.hp3; have := c.hpr_lt; omega
private lemma hq'_lt (c : BeiterCtx) : c.q' < c.p := invMod_lt c.hp1
private lemma hq'_pos (c : BeiterCtx) : 0 < c.q' := invMod_pos c.hp1 c.hpq.symm
private lemma hr'_lt (c : BeiterCtx) : c.r' < c.p := invMod_lt c.hp1
private lemma hr'_pos (c : BeiterCtx) : 0 < c.r' := invMod_pos c.hp1 c.hpr.symm
private lemma hp'_lt (c : BeiterCtx) : c.p' < c.q := invMod_lt c.hq1
private lemma hp'_pos (c : BeiterCtx) : 0 < c.p' := invMod_pos c.hq1 c.hpq

private lemma hqbar_lt (c : BeiterCtx) : c.qbar < c.p := Nat.mod_lt _ (by have := c.hp3; omega)

private lemma hqbar_pos (c : BeiterCtx) : 0 < c.qbar := by
  by_contra h
  have h0 : c.q % c.p = 0 := by unfold qbar at h; omega
  have hdvd : c.p ∣ c.q := Nat.dvd_of_mod_eq_zero h0
  have h1 : c.p ∣ Nat.gcd c.p c.q := Nat.dvd_gcd dvd_rfl hdvd
  rw [c.hpq.gcd_eq_one] at h1
  have := Nat.le_of_dvd zero_lt_one h1
  have := c.hp3; omega

private lemma hpq_inv (c : BeiterCtx) : c.p * c.p' + c.q * c.q' = c.p * c.q + 1 :=
  pq_inv_identity c.hp1 c.hq1 c.hpq

private lemma hpq_inv_z (c : BeiterCtx) :
    (c.p : ℤ) * c.p' + (c.q : ℤ) * c.q' = (c.p : ℤ) * c.q + 1 := by
  exact_mod_cast c.hpq_inv

private lemma hr'qr_dvd (c : BeiterCtx) :
    ((c.p * c.q : ℕ) : ℤ) ∣ ((c.r' : ℤ) * c.q * c.r - c.q) := by
  have hmod : (c.r * c.r') % c.p = 1 := mul_invMod_mod c.hp1 c.hpr.symm
  have hdvd_p : (c.p : ℤ) ∣ ((c.r' : ℤ) * c.r - 1) := by
    refine Int.dvd_of_emod_eq_zero ?_
    have h1 : ((c.r' : ℤ) * c.r) % (c.p : ℤ) = 1 := by
      have : (c.r' * c.r) % c.p = 1 := by rw [mul_comm]; exact hmod
      exact_mod_cast this
    have h1p : (1 : ℤ) % (c.p : ℤ) = 1 :=
      Int.emod_eq_of_lt (by omega) (by have := c.hp3; omega)
    rw [Int.sub_emod, h1, h1p, sub_self, Int.zero_emod]
  obtain ⟨t, ht⟩ := hdvd_p
  refine ⟨t, ?_⟩
  rw [Nat.cast_mul]
  calc (c.r' : ℤ) * c.q * c.r - c.q
      = ((c.r' : ℤ) * c.r - 1) * c.q := by ring
    _ = (c.p : ℤ) * t * c.q := by rw [ht]
    _ = (c.p : ℤ) * c.q * t := by ring

private def kOf (c : BeiterCtx) (v : ℤ) : ℕ :=
  ((v * c.q * c.r + c.q - ((c.i : ℤ) + 1)) % (c.p : ℤ)).toNat

private def uOf (c : BeiterCtx) (v : ℤ) : ℕ :=
  (((((c.i : ℤ) + 1 + (c.kOf v : ℤ) - (v * c.q * c.r + c.p + c.q)) / (c.p : ℤ)) *
    (invMod c.r c.q : ℤ)) % (c.q : ℤ)).toNat

private lemma kOf_lt (c : BeiterCtx) (v : ℤ) : c.kOf v < c.p := by
  have hp0 : (0 : ℤ) < (c.p : ℤ) := by have := c.hp3; omega
  have h1 := Int.emod_nonneg (v * c.q * c.r + c.q - ((c.i : ℤ) + 1)) hp0.ne'
  have h2 := Int.emod_lt_of_pos (v * c.q * c.r + c.q - ((c.i : ℤ) + 1)) hp0
  unfold kOf; omega

private lemma kOf_cast (c : BeiterCtx) (v : ℤ) :
    (c.kOf v : ℤ) = (v * c.q * c.r + c.q - ((c.i : ℤ) + 1)) % (c.p : ℤ) := by
  have hp0 : (0 : ℤ) < (c.p : ℤ) := by have := c.hp3; omega
  have h1 := Int.emod_nonneg (v * c.q * c.r + c.q - ((c.i : ℤ) + 1)) hp0.ne'
  unfold kOf; omega

private lemma uOf_lt (c : BeiterCtx) (v : ℤ) : c.uOf v < c.q := by
  have hq0 : (0 : ℤ) < (c.q : ℤ) := by have := c.hq1; omega
  have h1 := Int.emod_nonneg
    (((((c.i : ℤ) + 1 + (c.kOf v : ℤ) - (v * c.q * c.r + c.p + c.q)) / (c.p : ℤ)) *
      (invMod c.r c.q : ℤ))) hq0.ne'
  have h2 := Int.emod_lt_of_pos
    (((((c.i : ℤ) + 1 + (c.kOf v : ℤ) - (v * c.q * c.r + c.p + c.q)) / (c.p : ℤ)) *
      (invMod c.r c.q : ℤ))) hq0
  unfold uOf; omega

private lemma uOf_cast (c : BeiterCtx) (v : ℤ) :
    (c.uOf v : ℤ) =
      ((((c.i : ℤ) + 1 + (c.kOf v : ℤ) - (v * c.q * c.r + c.p + c.q)) / (c.p : ℤ)) *
        (invMod c.r c.q : ℤ)) % (c.q : ℤ) := by
  have hq0 : (0 : ℤ) < (c.q : ℤ) := by have := c.hq1; omega
  have h1 := Int.emod_nonneg
    (((((c.i : ℤ) + 1 + (c.kOf v : ℤ) - (v * c.q * c.r + c.p + c.q)) / (c.p : ℤ)) *
      (invMod c.r c.q : ℤ))) hq0.ne'
  unfold uOf; omega

private lemma uOf_dvd_cong (c : BeiterCtx) (v : ℤ) :
    ((c.p * c.q : ℕ) : ℤ) ∣
      (((c.uOf v : ℤ) * c.p + v * c.q) * c.r + c.p + c.q - ((c.i : ℤ) + 1 + (c.kOf v : ℤ))) := by
  set numX : ℤ := (c.i : ℤ) + 1 + (c.kOf v : ℤ) - (v * c.q * c.r + c.p + c.q)
  have hp_dvd_X : (c.p : ℤ) ∣ numX := by
    refine Int.dvd_of_emod_eq_zero ?_
    have hk := c.kOf_cast v
    have hrew : numX = ((c.kOf v : ℤ) - (v * c.q * c.r + c.q - ((c.i : ℤ) + 1))) - (c.p : ℤ) := by
      dsimp only [numX]; ring
    rw [hrew, Int.sub_emod, Int.emod_self, sub_zero, Int.emod_emod, Int.sub_emod, hk,
        Int.emod_emod, sub_self, Int.zero_emod]
  have hX_eq : (c.p : ℤ) * (numX / (c.p : ℤ)) = numX := Int.mul_ediv_cancel' hp_dvd_X
  have hq_dvd : (c.q : ℤ) ∣ ((c.uOf v : ℤ) * c.r - numX / (c.p : ℤ)) := by
    have h1 := dvd_mod_mul_inv c.hq1 c.hqr.symm (numX / (c.p : ℤ))
    rwa [← c.uOf_cast v] at h1
  obtain ⟨t, ht⟩ := hq_dvd
  refine ⟨t, ?_⟩
  rw [Nat.cast_mul]
  have hgoal : ((c.uOf v : ℤ) * c.p + v * c.q) * c.r + c.p + c.q -
      ((c.i : ℤ) + 1 + (c.kOf v : ℤ)) = (c.p : ℤ) * ((c.uOf v : ℤ) * c.r - numX / (c.p : ℤ)) := by
    have : (c.p : ℤ) * ((c.uOf v : ℤ) * c.r - numX / (c.p : ℤ)) =
        (c.uOf v : ℤ) * c.p * c.r - numX := by linear_combination -hX_eq
    dsimp only [numX] at this; linarith
  rw [hgoal, ht]; ring

private lemma uOf_sub_r'_dvd_cong (c : BeiterCtx) (v : ℤ) :
    ((c.p * c.q : ℕ) : ℤ) ∣
      (((c.uOf (v - c.r') : ℤ) * c.p + v * c.q) * c.r + c.p -
        ((c.i : ℤ) + 1 + (c.kOf (v - c.r') : ℤ))) := by
  have h1 := c.uOf_dvd_cong (v - c.r')
  have h2 := c.hr'qr_dvd
  have hadd := dvd_add h1 h2
  have hrew :
      (((c.uOf (v - c.r') : ℤ) * c.p + (v - c.r') * c.q) * c.r + c.p + c.q -
        ((c.i : ℤ) + 1 + (c.kOf (v - c.r') : ℤ))) +
      ((c.r' : ℤ) * c.q * c.r - c.q) =
      ((c.uOf (v - c.r') : ℤ) * c.p + v * c.q) * c.r + c.p -
        ((c.i : ℤ) + 1 + (c.kOf (v - c.r') : ℤ)) := by ring
  rwa [hrew] at hadd

private lemma kOf_unique (c : BeiterCtx) {v : ℤ} {u k : ℕ} (hk : k < c.p)
    (hdvd : ((c.p * c.q : ℕ) : ℤ) ∣
      (((u : ℤ) * c.p + v * c.q) * c.r + c.p + c.q - ((c.i : ℤ) + 1 + (k : ℤ)))) :
    k = c.kOf v := by
  have hp0 : (0 : ℤ) < (c.p : ℤ) := by have := c.hp3; omega
  have hp_dvd : (c.p : ℤ) ∣
      (((u : ℤ) * c.p + v * c.q) * c.r + c.p + c.q - ((c.i : ℤ) + 1 + (k : ℤ))) :=
    dvd_trans (by rw [Nat.cast_mul]; exact dvd_mul_right _ _) hdvd
  have hp_dvd2 : (c.p : ℤ) ∣ ((v * c.q * c.r + c.q - ((c.i : ℤ) + 1)) - (k : ℤ)) := by
    obtain ⟨t, ht⟩ := hp_dvd
    refine ⟨t - (u : ℤ) * c.r - 1, ?_⟩
    linarith
  have hmod : (k : ℤ) % (c.p : ℤ) = (v * c.q * c.r + c.q - ((c.i : ℤ) + 1)) % (c.p : ℤ) :=
    (Int.emod_eq_emod_iff_emod_sub_eq_zero.mpr (Int.emod_eq_zero_of_dvd hp_dvd2)).symm
  rw [Int.emod_eq_of_lt (by omega) (by omega), ← c.kOf_cast v] at hmod
  exact_mod_cast hmod

private lemma uOf_unique (c : BeiterCtx) {v : ℤ} {u k : ℕ} (hu : u < c.q) (hk : k < c.p)
    (hdvd : ((c.p * c.q : ℕ) : ℤ) ∣
      (((u : ℤ) * c.p + v * c.q) * c.r + c.p + c.q - ((c.i : ℤ) + 1 + (k : ℤ)))) :
    u = c.uOf v := by
  have hk_eq : k = c.kOf v := c.kOf_unique hk hdvd
  subst hk_eq
  have hdiff := dvd_sub hdvd (c.uOf_dvd_cong v)
  have hrew :
      ((((u : ℤ) * c.p + v * c.q) * c.r + c.p + c.q - ((c.i : ℤ) + 1 + (c.kOf v : ℤ))) -
       (((c.uOf v : ℤ) * c.p + v * c.q) * c.r + c.p + c.q - ((c.i : ℤ) + 1 + (c.kOf v : ℤ)))) =
      (c.p : ℤ) * (((u : ℤ) - (c.uOf v : ℤ)) * c.r) := by ring
  rw [hrew, Nat.cast_mul] at hdiff
  have hq_dvd : (c.q : ℤ) ∣ (((u : ℤ) - (c.uOf v : ℤ)) * c.r) := by
    obtain ⟨t, ht⟩ := hdiff
    have hp0 : (c.p : ℤ) ≠ 0 := by have := c.hp3; omega
    refine ⟨t, mul_left_cancel₀ hp0 ?_⟩
    linarith
  have hq_dvd2 : (c.q : ℤ) ∣ ((u : ℤ) - (c.uOf v : ℤ)) :=
    (Int.isCoprime_iff_nat_coprime.mpr (by simpa using c.hqr)).dvd_of_dvd_mul_right hq_dvd
  obtain ⟨t, ht⟩ := hq_dvd2
  have hu2 := c.uOf_lt v
  have ht0 : t = 0 := by nlinarith only [ht, hu, hu2]
  rw [ht0, mul_zero] at ht
  omega

private lemma chi_eq_one_iff_uOf (c : BeiterCtx) {u : ℕ} (hu : u < c.q) (v : ℤ) :
    chi c.p c.q c.r (c.i : ℤ) ((u : ℤ) * c.p + v * c.q) = 1 ↔ u = c.uOf v := by
  rw [chi_eq_one_iff c.hp3 c.hpq_lt]
  constructor
  · rintro ⟨s, hs1, hs2⟩
    set k : ℕ := (((u : ℤ) * c.p + v * c.q) * c.r + c.p + c.q -
      ((c.i : ℤ) + 1 + s * ((c.p * c.q : ℕ) : ℤ))).toNat
    have hk_lt : k < c.p := by omega
    have hk_cast : (k : ℤ) = ((u : ℤ) * c.p + v * c.q) * c.r + c.p + c.q -
        ((c.i : ℤ) + 1 + s * ((c.p * c.q : ℕ) : ℤ)) := by omega
    refine c.uOf_unique hu hk_lt ⟨s, ?_⟩
    linarith
  · rintro rfl
    obtain ⟨s, hs⟩ := c.uOf_dvd_cong v
    have hk := c.kOf_lt v
    refine ⟨s, ?_, ?_⟩ <;> linarith

private lemma chi_eq_neg_one_iff_uOf (c : BeiterCtx) {u : ℕ} (hu : u < c.q) (v : ℤ) :
    chi c.p c.q c.r (c.i : ℤ) ((u : ℤ) * c.p + v * c.q) = -1 ↔ u = c.uOf (v - c.r') := by
  rw [chi_eq_neg_one_iff c.hp3 c.hpq_lt]
  constructor
  · rintro ⟨s, hs1, hs2⟩
    set k : ℕ := (((u : ℤ) * c.p + v * c.q) * c.r + c.p -
      ((c.i : ℤ) + 1 + s * ((c.p * c.q : ℕ) : ℤ))).toNat
    have hk_lt : k < c.p := by omega
    have hk_cast : (k : ℤ) = ((u : ℤ) * c.p + v * c.q) * c.r + c.p -
        ((c.i : ℤ) + 1 + s * ((c.p * c.q : ℕ) : ℤ)) := by omega
    have hdvd1 : ((c.p * c.q : ℕ) : ℤ) ∣
        (((u : ℤ) * c.p + v * c.q) * c.r + c.p - ((c.i : ℤ) + 1 + (k : ℤ))) := ⟨s, by linarith⟩
    have hdvd2 := dvd_sub hdvd1 c.hr'qr_dvd
    have hrew :
        ((((u : ℤ) * c.p + v * c.q) * c.r + c.p - ((c.i : ℤ) + 1 + (k : ℤ))) -
         ((c.r' : ℤ) * c.q * c.r - c.q)) =
        (((u : ℤ) * c.p + (v - c.r') * c.q) * c.r + c.p + c.q - ((c.i : ℤ) + 1 + (k : ℤ))) := by
      ring
    rw [hrew] at hdvd2
    exact c.uOf_unique hu hk_lt hdvd2
  · rintro rfl
    obtain ⟨s, hs⟩ := c.uOf_sub_r'_dvd_cong v
    have hk := c.kOf_lt (v - c.r')
    refine ⟨s, ?_, ?_⟩ <;> linarith

private lemma uOf_ne_sub_r' (c : BeiterCtx) (v : ℤ) : c.uOf v ≠ c.uOf (v - c.r') := by
  intro heq
  have h1 := (c.chi_eq_one_iff_uOf (c.uOf_lt v) v).mpr rfl
  have h2 := (c.chi_eq_neg_one_iff_uOf (c.uOf_lt v) v).mpr heq
  omega

private lemma uOf_add_p (c : BeiterCtx) (v : ℤ) : c.uOf (v + c.p) = c.uOf v := by
  have h1 := (c.chi_eq_one_iff_uOf (c.uOf_lt v) v).mpr rfl
  have hcongr : chi c.p c.q c.r (c.i : ℤ) ((c.uOf v : ℤ) * c.p + (v + c.p) * c.q) =
      chi c.p c.q c.r (c.i : ℤ) ((c.uOf v : ℤ) * c.p + v * c.q) := by
    refine chi_congr_m ?_
    have hrew : (c.uOf v : ℤ) * c.p + (v + c.p) * c.q =
        ((c.uOf v : ℤ) * c.p + v * c.q) + 1 * ((c.p * c.q : ℕ) : ℤ) := by push_cast; ring
    rw [hrew, Int.add_mul_emod_self_right]
  rw [h1] at hcongr
  exact ((c.chi_eq_one_iff_uOf (c.uOf_lt v) (v + c.p)).mp hcongr).symm

private lemma uOf_sub_p (c : BeiterCtx) (v : ℤ) : c.uOf (v - c.p) = c.uOf v := by
  have := c.uOf_add_p (v - c.p)
  simpa using this.symm

private lemma kOf_injOn (c : BeiterCtx) : Set.InjOn (fun v : ℕ => c.kOf (v : ℤ)) (range c.p) := by
  intro v₁ hv₁ v₂ hv₂ heq
  dsimp only at heq
  have hv₁' := mem_range.mp hv₁
  have hv₂' := mem_range.mp hv₂
  have h1 := c.kOf_cast (v₁ : ℤ)
  have h2 := c.kOf_cast (v₂ : ℤ)
  have hmod : ((v₁ : ℤ) * c.q * c.r + c.q - ((c.i : ℤ) + 1)) % (c.p : ℤ) =
      ((v₂ : ℤ) * c.q * c.r + c.q - ((c.i : ℤ) + 1)) % (c.p : ℤ) := by rw [← h1, ← h2, heq]
  have hdvd : (c.p : ℤ) ∣ (((v₁ : ℤ) - (v₂ : ℤ)) * ((c.q * c.r : ℕ) : ℤ)) := by
    have hsub := Int.dvd_of_emod_eq_zero (Int.emod_eq_emod_iff_emod_sub_eq_zero.mp hmod)
    have hrew : (((v₁ : ℤ) * c.q * c.r + c.q - ((c.i : ℤ) + 1)) -
        ((v₂ : ℤ) * c.q * c.r + c.q - ((c.i : ℤ) + 1))) =
        ((v₁ : ℤ) - (v₂ : ℤ)) * ((c.q * c.r : ℕ) : ℤ) := by push_cast; ring
    rwa [hrew] at hsub
  have hcop : Nat.Coprime c.p (c.q * c.r) := c.hpq.mul_right c.hpr
  have hiscop : IsCoprime (c.p : ℤ) ((c.q * c.r : ℕ) : ℤ) := by
    rw [Int.isCoprime_iff_nat_coprime, Int.natAbs_natCast, Int.natAbs_natCast]
    exact hcop
  have hdvd2 : (c.p : ℤ) ∣ ((v₁ : ℤ) - (v₂ : ℤ)) := hiscop.dvd_of_dvd_mul_right hdvd
  obtain ⟨t, ht⟩ := hdvd2
  have ht0 : t = 0 := by nlinarith only [ht, hv₁', hv₂']
  rw [ht0, mul_zero] at ht
  omega

private lemma kOf_image_range (c : BeiterCtx) :
    (range c.p).image (fun v : ℕ => c.kOf (v : ℤ)) = range c.p := by
  refine Finset.eq_of_subset_of_card_le ?_ ?_
  · intro x hx
    obtain ⟨v, _, rfl⟩ := mem_image.mp hx
    exact mem_range.mpr (c.kOf_lt _)
  · rw [Finset.card_image_of_injOn c.kOf_injOn]

private def C11 (c : BeiterCtx) : Finset ℕ :=
  (range c.p).filter fun v =>
    v < c.q' ∧ c.j ≤ c.uOf ((v : ℤ) - c.r') * c.p + v * c.q ∧ c.uOf ((v : ℤ) - c.r') < c.p'

private def C12 (c : BeiterCtx) : Finset ℕ :=
  (range c.p).filter fun v =>
    c.q' ≤ v ∧ c.j + c.p * c.q ≤ c.uOf (v : ℤ) * c.p + v * c.q ∧ c.p' ≤ c.uOf (v : ℤ)

private def C21 (c : BeiterCtx) : Finset ℕ :=
  (range c.p).filter fun v =>
    v < c.q' ∧ c.uOf (v : ℤ) * c.p + v * c.q < c.j ∧ c.uOf (v : ℤ) < c.p'

private def C22 (c : BeiterCtx) : Finset ℕ :=
  (range c.p).filter fun v =>
    c.q' ≤ v ∧ c.uOf ((v : ℤ) - c.r') * c.p + v * c.q < c.j + c.p * c.q ∧
      c.p' ≤ c.uOf ((v : ℤ) - c.r')

private def S (c : BeiterCtx) : Finset ℕ :=
  (c.C11 ∩ c.C21) ∪ (c.C12 ∩ c.C22)

private def Ppos (c : BeiterCtx) : Finset ℕ :=
  c.C11.filter (fun v => c.p' ≤ c.uOf (v : ℤ)) ∪
    c.C12.filter (fun v => c.uOf ((v : ℤ) - c.r') < c.p')

private def Pneg (c : BeiterCtx) : Finset ℕ :=
  c.C21.filter (fun v => c.p' ≤ c.uOf ((v : ℤ) - c.r')) ∪
    c.C22.filter (fun v => c.uOf (v : ℤ) < c.p')

private def P (c : BeiterCtx) : Finset ℕ := c.Ppos ∪ c.Pneg

private def N (c : BeiterCtx) : Finset ℕ := range c.p \ (c.P ∪ c.S)

private lemma mem_S_low (c : BeiterCtx) {v : ℕ} (hv : v < c.q') :
    v ∈ c.S ↔ v ∈ c.C11 ∧ v ∈ c.C21 := by
  have h12 : v ∉ c.C12 := by simp only [C12, mem_filter]; omega
  simp [S, h12]

private lemma mem_S_high (c : BeiterCtx) {v : ℕ} (hv : c.q' ≤ v) :
    v ∈ c.S ↔ v ∈ c.C12 ∧ v ∈ c.C22 := by
  have h11 : v ∉ c.C11 := by simp only [C11, mem_filter]; omega
  simp [S, h11]

private lemma mem_Ppos_low (c : BeiterCtx) {v : ℕ} (hv : v < c.q') :
    v ∈ c.Ppos ↔ v ∈ c.C11 ∧ c.p' ≤ c.uOf (v : ℤ) := by
  have h12 : v ∉ c.C12 := by simp only [C12, mem_filter]; omega
  simp [Ppos, h12]

private lemma mem_Ppos_high (c : BeiterCtx) {v : ℕ} (hv : c.q' ≤ v) :
    v ∈ c.Ppos ↔ v ∈ c.C12 ∧ c.uOf ((v : ℤ) - c.r') < c.p' := by
  have h11 : v ∉ c.C11 := by simp only [C11, mem_filter]; omega
  simp [Ppos, h11]

private lemma mem_Pneg_low (c : BeiterCtx) {v : ℕ} (hv : v < c.q') :
    v ∈ c.Pneg ↔ v ∈ c.C21 ∧ c.p' ≤ c.uOf ((v : ℤ) - c.r') := by
  have h22 : v ∉ c.C22 := by simp only [C22, mem_filter]; omega
  simp [Pneg, h22]

private lemma mem_Pneg_high (c : BeiterCtx) {v : ℕ} (hv : c.q' ≤ v) :
    v ∈ c.Pneg ↔ v ∈ c.C22 ∧ c.uOf (v : ℤ) < c.p' := by
  have h21 : v ∉ c.C21 := by simp only [C21, mem_filter]; omega
  simp [Pneg, h21]

private lemma S_subset_range (c : BeiterCtx) : c.S ⊆ range c.p := by
  intro v hv; simp only [S, C11, C12, C21, C22, mem_union, mem_inter, mem_filter] at hv; tauto

private lemma Ppos_subset_range (c : BeiterCtx) : c.Ppos ⊆ range c.p := by
  intro v hv; simp only [Ppos, C11, C12, mem_union, mem_filter] at hv; tauto

private lemma Pneg_subset_range (c : BeiterCtx) : c.Pneg ⊆ range c.p := by
  intro v hv; simp only [Pneg, C21, C22, mem_union, mem_filter] at hv; tauto

private lemma disj_S_Ppos (c : BeiterCtx) : Disjoint c.S c.Ppos := by
  refine Finset.disjoint_left.mpr fun v hvS hvP => ?_
  by_cases hv : v < c.q'
  · rw [c.mem_S_low hv] at hvS
    rw [c.mem_Ppos_low hv] at hvP
    simp only [C21, mem_filter] at hvS
    omega
  · rw [c.mem_S_high (by omega)] at hvS
    rw [c.mem_Ppos_high (by omega)] at hvP
    simp only [C22, mem_filter] at hvS
    omega

private lemma disj_S_Pneg (c : BeiterCtx) : Disjoint c.S c.Pneg := by
  refine Finset.disjoint_left.mpr fun v hvS hvP => ?_
  by_cases hv : v < c.q'
  · rw [c.mem_S_low hv] at hvS
    rw [c.mem_Pneg_low hv] at hvP
    simp only [C11, mem_filter] at hvS
    omega
  · rw [c.mem_S_high (by omega)] at hvS
    rw [c.mem_Pneg_high (by omega)] at hvP
    simp only [C12, mem_filter] at hvS
    omega

private lemma disj_Ppos_Pneg (c : BeiterCtx) : Disjoint c.Ppos c.Pneg := by
  refine Finset.disjoint_left.mpr fun v hv1 hv2 => ?_
  by_cases hv : v < c.q'
  · rw [c.mem_Ppos_low hv] at hv1
    rw [c.mem_Pneg_low hv] at hv2
    simp only [C11, mem_filter] at hv1
    omega
  · rw [c.mem_Ppos_high (by omega)] at hv1
    rw [c.mem_Pneg_high (by omega)] at hv2
    simp only [C12, mem_filter] at hv1
    omega

private lemma partition_card (c : BeiterCtx) :
    c.S.card + c.Ppos.card + c.Pneg.card + c.N.card = c.p := by
  have hsub : c.P ∪ c.S ⊆ range c.p := by
    intro v hv
    simp only [P, mem_union] at hv
    rcases hv with (h | h) | h
    · exact c.Ppos_subset_range h
    · exact c.Pneg_subset_range h
    · exact c.S_subset_range h
  have hPS_card : (c.P ∪ c.S).card = c.S.card + c.Ppos.card + c.Pneg.card := by
    have hd1 : Disjoint c.P c.S := by
      rw [P, Finset.disjoint_union_left]
      exact ⟨c.disj_S_Ppos.symm, c.disj_S_Pneg.symm⟩
    rw [Finset.card_union_of_disjoint hd1, P, Finset.card_union_of_disjoint c.disj_Ppos_Pneg]
    omega
  have hN_card : c.N.card + (c.P ∪ c.S).card = c.p := by
    have := Finset.card_sdiff_add_card_eq_card hsub
    simpa [N] using this
  omega

private lemma sum_chi_over_u (c : BeiterCtx) {A : Finset ℕ} (hA : A ⊆ range c.q)
    (v : ℤ) (f : ℕ → ℤ) :
    (∑ u ∈ A, f u * chi c.p c.q c.r (c.i : ℤ) ((u : ℤ) * c.p + v * c.q)) =
      (if c.uOf v ∈ A then f (c.uOf v) else 0) -
        (if c.uOf (v - c.r') ∈ A then f (c.uOf (v - c.r')) else 0) := by
  have hterm : ∀ u ∈ A, f u * chi c.p c.q c.r (c.i : ℤ) ((u : ℤ) * c.p + v * c.q) =
      (if u = c.uOf v then f u else 0) - (if u = c.uOf (v - c.r') then f u else 0) := by
    intro u hu
    have hu_lt : u < c.q := mem_range.mp (hA hu)
    by_cases h1 : u = c.uOf v
    · have h2 : u ≠ c.uOf (v - c.r') := by rw [h1]; exact c.uOf_ne_sub_r' v
      have hc1 : chi c.p c.q c.r (c.i : ℤ) ((u : ℤ) * c.p + v * c.q) = 1 :=
        (c.chi_eq_one_iff_uOf hu_lt v).mpr h1
      rw [hc1, if_pos h1, if_neg h2]; ring
    · by_cases h2 : u = c.uOf (v - c.r')
      · have hc2 : chi c.p c.q c.r (c.i : ℤ) ((u : ℤ) * c.p + v * c.q) = -1 :=
          (c.chi_eq_neg_one_iff_uOf hu_lt v).mpr h2
        rw [hc2, if_neg h1, if_pos h2]; ring
      · have hc0 : chi c.p c.q c.r (c.i : ℤ) ((u : ℤ) * c.p + v * c.q) = 0 := by
          have nc1 : chi c.p c.q c.r (c.i : ℤ) ((u : ℤ) * c.p + v * c.q) ≠ 1 :=
            mt (c.chi_eq_one_iff_uOf hu_lt v).mp h1
          have nc2 : chi c.p c.q c.r (c.i : ℤ) ((u : ℤ) * c.p + v * c.q) ≠ -1 :=
            mt (c.chi_eq_neg_one_iff_uOf hu_lt v).mp h2
          unfold chi at nc1 nc2 ⊢
          split_ifs at nc1 nc2 ⊢ <;> omega
        rw [hc0, if_neg h1, if_neg h2]; ring
  rw [Finset.sum_congr rfl hterm, Finset.sum_sub_distrib, Finset.sum_ite_eq', Finset.sum_ite_eq']

private lemma sum_Q2_chi_split (c : BeiterCtx) (pred : ℕ → Prop) [DecidablePred pred] :
    (∑ m ∈ (range (c.p * c.q)).filter pred,
        (Q2 c.p c.q).coeff m * chi c.p c.q c.r (c.i : ℤ) (m : ℤ)) =
      (∑ v ∈ range c.q',
        ((if c.uOf (v : ℤ) < c.p' ∧ pred (c.uOf (v : ℤ) * c.p + v * c.q) then (1 : ℤ) else 0) -
         (if c.uOf ((v : ℤ) - c.r') < c.p' ∧ pred (c.uOf ((v : ℤ) - c.r') * c.p + v * c.q)
          then (1 : ℤ) else 0))) -
      (∑ v ∈ Ico c.q' c.p,
        ((if c.p' ≤ c.uOf (v : ℤ) ∧ pred (c.uOf (v : ℤ) * c.p + v * c.q - c.p * c.q)
          then (1 : ℤ) else 0) -
         (if c.p' ≤ c.uOf ((v : ℤ) - c.r') ∧
             pred (c.uOf ((v : ℤ) - c.r') * c.p + v * c.q - c.p * c.q)
          then (1 : ℤ) else 0))) := by
  let g1 : ℕ × ℕ → ℕ := fun x => x.1 * c.p + x.2 * c.q
  let g2 : ℕ × ℕ → ℕ := fun x => x.1 * c.p + x.2 * c.q - c.p * c.q
  let D1 : Finset (ℕ × ℕ) := range c.p' ×ˢ range c.q'
  let D2 : Finset (ℕ × ℕ) := Ico c.p' c.q ×ˢ Ico c.q' c.p
  have hg_inj : ∀ {u₁ v₁ u₂ v₂ : ℕ}, u₁ < c.q → u₂ < c.q →
      u₁ * c.p + v₁ * c.q = u₂ * c.p + v₂ * c.q → u₁ = u₂ ∧ v₁ = v₂ := by
    intro u₁ v₁ u₂ v₂ hu₁ hu₂ heq
    have hmod : (u₁ * c.p) % c.q = (u₂ * c.p) % c.q := by
      have h1 : (u₁ * c.p + v₁ * c.q) % c.q = (u₁ * c.p) % c.q := by
        simp [Nat.add_mul_mod_self_right]
      have h2 : (u₂ * c.p + v₂ * c.q) % c.q = (u₂ * c.p) % c.q := by
        simp [Nat.add_mul_mod_self_right]
      rw [← h1, ← h2, heq]
    have : NeZero c.q := ⟨by have := c.hq1; omega⟩
    have hzq : ((u₁ : ZMod c.q) * (c.p : ZMod c.q)) = (u₂ : ZMod c.q) * (c.p : ZMod c.q) := by
      have : ((u₁ * c.p : ℕ) : ZMod c.q) = ((u₂ * c.p : ℕ) : ZMod c.q) := by
        rw [ZMod.natCast_eq_natCast_iff']; exact hmod
      simpa using this
    have hup : IsUnit (c.p : ZMod c.q) := (ZMod.isUnit_iff_coprime c.p c.q).mpr c.hpq
    have hu_eq : u₁ = u₂ := by
      have hv := congrArg ZMod.val (hup.mul_right_cancel hzq)
      rwa [ZMod.val_natCast_of_lt hu₁, ZMod.val_natCast_of_lt hu₂] at hv
    have hv_eq : v₁ = v₂ := by
      rw [hu_eq] at heq
      have : v₁ * c.q = v₂ * c.q := by omega
      exact Nat.eq_of_mul_eq_mul_right (by have := c.hq1; omega) this
    exact ⟨hu_eq, hv_eq⟩
  have h1_inj : Set.InjOn g1 D1 := by
    intro x hx y hy hxy
    have hx' : x.1 < c.p' ∧ x.2 < c.q' := by
      simpa only [D1, Finset.mem_coe, Finset.mem_product, mem_range] using hx
    have hy' : y.1 < c.p' ∧ y.2 < c.q' := by
      simpa only [D1, Finset.mem_coe, Finset.mem_product, mem_range] using hy
    have := hg_inj (lt_trans hx'.1 c.hp'_lt) (lt_trans hy'.1 c.hp'_lt) hxy
    exact Prod.ext this.1 this.2
  have h2_ge : ∀ x ∈ D2, c.p * c.q < x.1 * c.p + x.2 * c.q := by
    intro x hx
    simp only [D2, Finset.mem_product, mem_Ico] at hx
    have hinv := c.hpq_inv
    have h1 : c.p' * c.p ≤ x.1 * c.p := Nat.mul_le_mul_right _ hx.1.1
    have h2 : c.q' * c.q ≤ x.2 * c.q := Nat.mul_le_mul_right _ hx.2.1
    nlinarith only [hinv, h1, h2]
  have h2_inj : Set.InjOn g2 D2 := by
    intro x hx y hy hxy
    have hx_gt := h2_ge x (Finset.mem_coe.mp hx)
    have hy_gt := h2_ge y (Finset.mem_coe.mp hy)
    have hx' : (c.p' ≤ x.1 ∧ x.1 < c.q) ∧ (c.q' ≤ x.2 ∧ x.2 < c.p) := by
      simpa only [D2, Finset.mem_coe, Finset.mem_product, mem_Ico] using hx
    have hy' : (c.p' ≤ y.1 ∧ y.1 < c.q) ∧ (c.q' ≤ y.2 ∧ y.2 < c.p) := by
      simpa only [D2, Finset.mem_coe, Finset.mem_product, mem_Ico] using hy
    have heq : x.1 * c.p + x.2 * c.q = y.1 * c.p + y.2 * c.q := by dsimp [g2] at hxy; omega
    have := hg_inj hx'.1.2 hy'.1.2 heq
    exact Prod.ext this.1 this.2
  have hS1_sub : D1.image g1 ⊆ range (c.p * c.q) := by
    intro m hm
    obtain ⟨x, hx, rfl⟩ := mem_image.mp hm
    simp only [D1, Finset.mem_product, mem_range] at hx
    refine mem_range.mpr ?_
    by_contra hge
    have h0 := Q2_coeff_eq_zero_of_ge c.hp1 c.hq1 c.hpq (by omega : c.p * c.q ≤ g1 x)
    have h1 := (Q2_coeff_eq_one_iff c.hp1 c.hq1 c.hpq (g1 x)).mpr ⟨x.1, hx.1, x.2, hx.2, rfl⟩
    omega
  have hS2_sub : D2.image g2 ⊆ range (c.p * c.q) := by
    intro m hm
    obtain ⟨x, hx, rfl⟩ := mem_image.mp hm
    have hgt := h2_ge x hx
    simp only [D2, Finset.mem_product, mem_Ico] at hx
    refine mem_range.mpr ?_
    have h1 : x.1 * c.p ≤ (c.q - 1) * c.p := Nat.mul_le_mul_right _ (by omega)
    have h2 : x.2 * c.q ≤ (c.p - 1) * c.q := Nat.mul_le_mul_right _ (by omega)
    have hq0 := c.hq1; have hp0 := c.hp1
    have h3 : (c.q - 1) * c.p + c.p = c.q * c.p := by
      rw [Nat.sub_mul, one_mul, Nat.sub_add_cancel (Nat.le_mul_of_pos_left _ (by omega))]
    have h4 : (c.p - 1) * c.q + c.q = c.p * c.q := by
      rw [Nat.sub_mul, one_mul, Nat.sub_add_cancel (Nat.le_mul_of_pos_left _ (by omega))]
    have hlt2 : x.1 * c.p + x.2 * c.q < 2 * (c.p * c.q) := by
      nlinarith only [h1, h2, h3, h4, hp0, hq0]
    dsimp only [g2]; omega
  have hdisj : Disjoint (D1.image g1) (D2.image g2) := by
    refine Finset.disjoint_left.mpr fun m hm1 hm2 => ?_
    obtain ⟨x, hx, rfl⟩ := mem_image.mp hm1
    obtain ⟨y, hy, hy_eq⟩ := mem_image.mp hm2
    have hgt := h2_ge y hy
    simp only [D1, D2, mem_product, mem_range, mem_Ico] at hx hy
    exact Q2_pos_neg_disjoint c.hq1 c.hpq (g1 x)
      ⟨⟨x.1, hx.1, x.2, hx.2, rfl⟩,
       ⟨y.1, hy.1.2, hy.1.1, y.2, hy.2.2, hy.2.1, by dsimp [g2] at hy_eq; omega⟩⟩
  let F : ℕ → ℤ := fun m =>
    if pred m then (Q2 c.p c.q).coeff m * chi c.p c.q c.r (c.i : ℤ) (m : ℤ) else 0
  have hzero : ∀ m ∈ range (c.p * c.q), m ∉ D1.image g1 ∪ D2.image g2 → F m = 0 := by
    intro m _ hnot
    simp only [F]
    split_ifs with hp
    · have hc0 : (Q2 c.p c.q).coeff m = 0 := by
        rw [Q2_coeff_formula c.hp1 c.hq1 c.hpq m]
        have n1 : ¬ ∃ u < c.p', ∃ v < c.q', u * c.p + v * c.q = m := by
          rintro ⟨u, hu, v, hv, rfl⟩
          exact hnot (mem_union_left _ (mem_image.mpr ⟨(u, v),
            mem_product.mpr ⟨mem_range.mpr hu, mem_range.mpr hv⟩, rfl⟩))
        have n2 : ¬ ∃ u < c.q, c.p' ≤ u ∧ ∃ v < c.p, c.q' ≤ v ∧
            u * c.p + v * c.q = m + c.p * c.q := by
          rintro ⟨u, hu2, hu1, v, hv2, hv1, heq⟩
          exact hnot (mem_union_right _ (mem_image.mpr ⟨(u, v),
            mem_product.mpr ⟨mem_Ico.mpr ⟨hu1, hu2⟩, mem_Ico.mpr ⟨hv1, hv2⟩⟩,
            by dsimp [g2]; omega⟩))
        rw [if_neg n1, if_neg n2, sub_self]
      rw [hc0, zero_mul]
    · rfl
  have hsplit_sum : (∑ m ∈ (range (c.p * c.q)).filter pred,
        (Q2 c.p c.q).coeff m * chi c.p c.q c.r (c.i : ℤ) (m : ℤ)) =
      (∑ m ∈ D1.image g1, F m) + (∑ m ∈ D2.image g2, F m) := by
    rw [Finset.sum_filter, ← Finset.sum_union hdisj]
    exact (Finset.sum_subset (Finset.union_subset hS1_sub hS2_sub) hzero).symm
  rw [hsplit_sum, Finset.sum_image h1_inj, Finset.sum_image h2_inj]
  have hsum1 : (∑ x ∈ D1, F (g1 x)) =
      ∑ v ∈ range c.q',
        ((if c.uOf (v : ℤ) < c.p' ∧ pred (c.uOf (v : ℤ) * c.p + v * c.q) then (1 : ℤ) else 0) -
         (if c.uOf ((v : ℤ) - c.r') < c.p' ∧ pred (c.uOf ((v : ℤ) - c.r') * c.p + v * c.q)
          then (1 : ℤ) else 0)) := by
    rw [Finset.sum_product_right]
    refine sum_congr rfl fun v hv => ?_
    have hv_lt : v < c.q' := mem_range.mp hv
    have hrew : ∀ u ∈ range c.p', F (g1 (u, v)) =
        (if pred (u * c.p + v * c.q) then (1 : ℤ) else 0) *
          chi c.p c.q c.r (c.i : ℤ) ((u : ℤ) * c.p + (v : ℤ) * c.q) := by
      intro u hu
      have hQ1 : (Q2 c.p c.q).coeff (g1 (u, v)) = 1 :=
        (Q2_coeff_eq_one_iff c.hp1 c.hq1 c.hpq _).mpr ⟨u, mem_range.mp hu, v, hv_lt, rfl⟩
      dsimp only [F, g1]
      rw [hQ1, one_mul]
      split_ifs <;> simp [Nat.cast_add, Nat.cast_mul]
    rw [Finset.sum_congr rfl hrew,
        c.sum_chi_over_u (Finset.range_mono c.hp'_lt.le) (v : ℤ)
          (fun u => if pred (u * c.p + v * c.q) then (1 : ℤ) else 0)]
    simp only [mem_range]
    have hite : ∀ (P Q : Prop) [Decidable P] [Decidable Q],
        (if P then (if Q then (1 : ℤ) else 0) else 0) = if P ∧ Q then 1 else 0 := by
      intro P Q _ _; by_cases hP : P <;> by_cases hQ : Q <;> simp [hP, hQ]
    rw [hite, hite]
  have hsum2 : (∑ x ∈ D2, F (g2 x)) =
      -(∑ v ∈ Ico c.q' c.p,
        ((if c.p' ≤ c.uOf (v : ℤ) ∧ pred (c.uOf (v : ℤ) * c.p + v * c.q - c.p * c.q)
          then (1 : ℤ) else 0) -
         (if c.p' ≤ c.uOf ((v : ℤ) - c.r') ∧
             pred (c.uOf ((v : ℤ) - c.r') * c.p + v * c.q - c.p * c.q)
          then (1 : ℤ) else 0))) := by
    rw [Finset.sum_product_right, ← Finset.sum_neg_distrib]
    refine sum_congr rfl fun v hv => ?_
    have hv_b := mem_Ico.mp hv
    have hrew : ∀ u ∈ Ico c.p' c.q, F (g2 (u, v)) =
        -(if pred (u * c.p + v * c.q - c.p * c.q) then (1 : ℤ) else 0) *
          chi c.p c.q c.r (c.i : ℤ) ((u : ℤ) * c.p + (v : ℤ) * c.q) := by
      intro u hu
      have hu_b := mem_Ico.mp hu
      have hgt : c.p * c.q < u * c.p + v * c.q := h2_ge (u, v) (mem_product.mpr ⟨hu, hv⟩)
      have hQ2 : (Q2 c.p c.q).coeff (g2 (u, v)) = -1 :=
        (Q2_coeff_eq_neg_one_iff c.hp1 c.hq1 c.hpq _).mpr
          ⟨u, hu_b.2, hu_b.1, v, hv_b.2, hv_b.1, by dsimp [g2]; omega⟩
      have hchi : chi c.p c.q c.r (c.i : ℤ) ((g2 (u, v) : ℕ) : ℤ) =
          chi c.p c.q c.r (c.i : ℤ) ((u : ℤ) * c.p + (v : ℤ) * c.q) := by
        refine chi_congr_m ?_
        have hcast : ((g2 (u, v) : ℕ) : ℤ) =
            ((u : ℤ) * c.p + (v : ℤ) * c.q) + (-1) * ((c.p * c.q : ℕ) : ℤ) := by
          have : g2 (u, v) + c.p * c.q = u * c.p + v * c.q := by dsimp [g2]; omega
          have hz : ((g2 (u, v) : ℕ) : ℤ) + ((c.p * c.q : ℕ) : ℤ) =
              (u : ℤ) * c.p + (v : ℤ) * c.q := by exact_mod_cast this
          linarith
        rw [hcast, Int.add_mul_emod_self_right]
      dsimp only [F]
      rw [hQ2, hchi]
      dsimp only [g2]
      split_ifs <;> ring
    have hsub : Ico c.p' c.q ⊆ range c.q := fun u hu => mem_range.mpr (mem_Ico.mp hu).2
    rw [Finset.sum_congr rfl hrew]
    have hneg : (∑ u ∈ Ico c.p' c.q,
          -(if pred (u * c.p + v * c.q - c.p * c.q) then (1 : ℤ) else 0) *
            chi c.p c.q c.r (c.i : ℤ) ((u : ℤ) * c.p + (v : ℤ) * c.q)) =
        -(∑ u ∈ Ico c.p' c.q,
          (if pred (u * c.p + v * c.q - c.p * c.q) then (1 : ℤ) else 0) *
            chi c.p c.q c.r (c.i : ℤ) ((u : ℤ) * c.p + (v : ℤ) * c.q)) := by
      rw [← Finset.sum_neg_distrib]
      refine sum_congr rfl fun u _ => by ring
    rw [hneg, c.sum_chi_over_u hsub (v : ℤ)
          (fun u => if pred (u * c.p + v * c.q - c.p * c.q) then (1 : ℤ) else 0)]
    congr 1
    have hu1 := c.uOf_lt (v : ℤ)
    have hu2 := c.uOf_lt ((v : ℤ) - c.r')
    simp only [mem_Ico, hu1, hu2, and_true]
    have hite : ∀ (P Q : Prop) [Decidable P] [Decidable Q],
        (if P then (if Q then (1 : ℤ) else 0) else 0) = if P ∧ Q then 1 else 0 := by
      intro P Q _ _; by_cases hP : P <;> by_cases hQ : Q <;> simp [hP, hQ]
    rw [hite, hite]
  rw [hsum1, hsum2]; ring

private lemma bound_S_Ppos (c : BeiterCtx) : 2 * c.p < 3 * (c.S.card + c.Ppos.card) := by
  have hsp := c.sum_Q2_chi_split (fun m => c.j ≤ m)
  have hneg : -(∑ m ∈ (range (c.p * c.q)).filter (fun m : ℕ => c.j ≤ m),
      (Q2 c.p c.q).coeff m * chi c.p c.q c.r (c.i : ℤ) (m : ℤ)) ≤
      ((c.S ∪ c.Ppos).card : ℤ) := by
    rw [hsp]
    have h1 :
        -(∑ v ∈ range c.q',
          ((if c.uOf (v : ℤ) < c.p' ∧ c.j ≤ c.uOf (v : ℤ) * c.p + v * c.q then (1 : ℤ) else 0) -
           (if c.uOf ((v : ℤ) - c.r') < c.p' ∧ c.j ≤ c.uOf ((v : ℤ) - c.r') * c.p + v * c.q
            then (1 : ℤ) else 0))) ≤
        ∑ v ∈ range c.q', if v ∈ c.S ∪ c.Ppos then (1 : ℤ) else 0 := by
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_le_sum fun v hv => ?_
      have hv_lt : v < c.q' := mem_range.mp hv
      have hv_p : v < c.p := lt_trans hv_lt c.hq'_lt
      by_cases ha : c.uOf ((v : ℤ) - c.r') < c.p' ∧ c.j ≤ c.uOf ((v : ℤ) - c.r') * c.p + v * c.q
      · by_cases hb : c.uOf (v : ℤ) < c.p' ∧ c.j ≤ c.uOf (v : ℤ) * c.p + v * c.q
        · rw [if_pos ha, if_pos hb]; split_ifs <;> norm_num
        · have hC11 : v ∈ c.C11 := mem_filter.mpr ⟨mem_range.mpr hv_p, hv_lt, ha.2, ha.1⟩
          have hmem : v ∈ c.S ∪ c.Ppos := by
            by_cases hup : c.p' ≤ c.uOf (v : ℤ)
            · exact mem_union_right _ ((c.mem_Ppos_low hv_lt).mpr ⟨hC11, hup⟩)
            · have hC21 : v ∈ c.C21 :=
                mem_filter.mpr ⟨mem_range.mpr hv_p, hv_lt, by omega, by omega⟩
              exact mem_union_left _ ((c.mem_S_low hv_lt).mpr ⟨hC11, hC21⟩)
          rw [if_pos ha, if_neg hb, if_pos hmem]; norm_num
      · rw [if_neg ha]; split_ifs <;> norm_num
    have h2 :
        (∑ v ∈ Ico c.q' c.p,
          ((if c.p' ≤ c.uOf (v : ℤ) ∧ c.j ≤ c.uOf (v : ℤ) * c.p + v * c.q - c.p * c.q
            then (1 : ℤ) else 0) -
           (if c.p' ≤ c.uOf ((v : ℤ) - c.r') ∧
               c.j ≤ c.uOf ((v : ℤ) - c.r') * c.p + v * c.q - c.p * c.q
            then (1 : ℤ) else 0))) ≤
        ∑ v ∈ Ico c.q' c.p, if v ∈ c.S ∪ c.Ppos then (1 : ℤ) else 0 := by
      refine Finset.sum_le_sum fun v hv => ?_
      have hv_b := mem_Ico.mp hv
      have hge_pq : ∀ u, c.p' ≤ u → c.p * c.q < u * c.p + v * c.q := fun u hu => by
        have hinv := c.hpq_inv
        have h1' : c.p' * c.p ≤ u * c.p := Nat.mul_le_mul_right _ hu
        have h2' : c.q' * c.q ≤ v * c.q := Nat.mul_le_mul_right _ hv_b.1
        nlinarith only [hinv, h1', h2']
      by_cases ha : c.p' ≤ c.uOf (v : ℤ) ∧ c.j ≤ c.uOf (v : ℤ) * c.p + v * c.q - c.p * c.q
      · by_cases hb : c.p' ≤ c.uOf ((v : ℤ) - c.r') ∧
            c.j ≤ c.uOf ((v : ℤ) - c.r') * c.p + v * c.q - c.p * c.q
        · rw [if_pos ha, if_pos hb]; split_ifs <;> norm_num
        · have hgt1 := hge_pq (c.uOf (v : ℤ)) ha.1
          have hC12 : v ∈ c.C12 :=
            mem_filter.mpr ⟨mem_range.mpr hv_b.2, hv_b.1, by omega, ha.1⟩
          have hmem : v ∈ c.S ∪ c.Ppos := by
            by_cases hup : c.uOf ((v : ℤ) - c.r') < c.p'
            · exact mem_union_right _ ((c.mem_Ppos_high hv_b.1).mpr ⟨hC12, hup⟩)
            · have hgt2 := hge_pq (c.uOf ((v : ℤ) - c.r')) (by omega)
              have hC22 : v ∈ c.C22 :=
                mem_filter.mpr ⟨mem_range.mpr hv_b.2, hv_b.1, by omega, by omega⟩
              exact mem_union_left _ ((c.mem_S_high hv_b.1).mpr ⟨hC12, hC22⟩)
          rw [if_pos ha, if_neg hb, if_pos hmem]; norm_num
      · rw [if_neg ha]; split_ifs <;> norm_num
    have hsplit_range : (∑ v ∈ range c.q', if v ∈ c.S ∪ c.Ppos then (1 : ℤ) else 0) +
        (∑ v ∈ Ico c.q' c.p, if v ∈ c.S ∪ c.Ppos then (1 : ℤ) else 0) =
        ((c.S ∪ c.Ppos).card : ℤ) := by
      have hunion : range c.q' ∪ Ico c.q' c.p = range c.p := by
        ext v; simp only [mem_union, mem_range, mem_Ico]; have := c.hq'_lt; omega
      have hdj : Disjoint (range c.q') (Ico c.q' c.p) := by
        refine Finset.disjoint_left.mpr fun v h1 h2 => ?_
        simp only [mem_range, mem_Ico] at h1 h2; omega
      rw [← Finset.sum_union hdj, hunion, Finset.sum_boole]
      have hsub : c.S ∪ c.Ppos ⊆ range c.p :=
        Finset.union_subset c.S_subset_range c.Ppos_subset_range
      have hfeq : (range c.p).filter (fun v => v ∈ c.S ∪ c.Ppos) = c.S ∪ c.Ppos := by
        ext v; simp only [mem_filter, and_iff_right_iff_imp]; exact fun h => hsub h
      rw [hfeq]
    linarith
  rw [Finset.card_union_of_disjoint c.disj_S_Ppos] at hneg
  have hm := c.hminus
  have hcast : ((c.S.card + c.Ppos.card : ℕ) : ℤ) = (c.S.card : ℤ) + (c.Ppos.card : ℤ) := by
    push_cast; ring
  omega

private lemma bound_S_Pneg (c : BeiterCtx) : 2 * c.p < 3 * (c.S.card + c.Pneg.card) := by
  have hsp := c.sum_Q2_chi_split (fun m => m < c.j)
  have hpos : (∑ m ∈ (range (c.p * c.q)).filter (fun m : ℕ => m < c.j),
      (Q2 c.p c.q).coeff m * chi c.p c.q c.r (c.i : ℤ) (m : ℤ)) ≤
      ((c.S ∪ c.Pneg).card : ℤ) := by
    rw [hsp]
    have h1 :
        (∑ v ∈ range c.q',
          ((if c.uOf (v : ℤ) < c.p' ∧ c.uOf (v : ℤ) * c.p + v * c.q < c.j then (1 : ℤ) else 0) -
           (if c.uOf ((v : ℤ) - c.r') < c.p' ∧ c.uOf ((v : ℤ) - c.r') * c.p + v * c.q < c.j
            then (1 : ℤ) else 0))) ≤
        ∑ v ∈ range c.q', if v ∈ c.S ∪ c.Pneg then (1 : ℤ) else 0 := by
      refine Finset.sum_le_sum fun v hv => ?_
      have hv_lt : v < c.q' := mem_range.mp hv
      have hv_p : v < c.p := lt_trans hv_lt c.hq'_lt
      by_cases ha : c.uOf (v : ℤ) < c.p' ∧ c.uOf (v : ℤ) * c.p + v * c.q < c.j
      · by_cases hb : c.uOf ((v : ℤ) - c.r') < c.p' ∧ c.uOf ((v : ℤ) - c.r') * c.p + v * c.q < c.j
        · rw [if_pos ha, if_pos hb]; split_ifs <;> norm_num
        · have hC21 : v ∈ c.C21 := mem_filter.mpr ⟨mem_range.mpr hv_p, hv_lt, ha.2, ha.1⟩
          have hmem : v ∈ c.S ∪ c.Pneg := by
            by_cases hup : c.p' ≤ c.uOf ((v : ℤ) - c.r')
            · exact mem_union_right _ ((c.mem_Pneg_low hv_lt).mpr ⟨hC21, hup⟩)
            · have hC11 : v ∈ c.C11 :=
                mem_filter.mpr ⟨mem_range.mpr hv_p, hv_lt, by omega, by omega⟩
              exact mem_union_left _ ((c.mem_S_low hv_lt).mpr ⟨hC11, hC21⟩)
          rw [if_pos ha, if_neg hb, if_pos hmem]; norm_num
      · rw [if_neg ha]; split_ifs <;> norm_num
    have h2 :
        -(∑ v ∈ Ico c.q' c.p,
          ((if c.p' ≤ c.uOf (v : ℤ) ∧ c.uOf (v : ℤ) * c.p + v * c.q - c.p * c.q < c.j
            then (1 : ℤ) else 0) -
           (if c.p' ≤ c.uOf ((v : ℤ) - c.r') ∧
               c.uOf ((v : ℤ) - c.r') * c.p + v * c.q - c.p * c.q < c.j
            then (1 : ℤ) else 0))) ≤
        ∑ v ∈ Ico c.q' c.p, if v ∈ c.S ∪ c.Pneg then (1 : ℤ) else 0 := by
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_le_sum fun v hv => ?_
      have hv_b := mem_Ico.mp hv
      have hge_pq : ∀ u, c.p' ≤ u → c.p * c.q < u * c.p + v * c.q := fun u hu => by
        have hinv := c.hpq_inv
        have h1' : c.p' * c.p ≤ u * c.p := Nat.mul_le_mul_right _ hu
        have h2' : c.q' * c.q ≤ v * c.q := Nat.mul_le_mul_right _ hv_b.1
        nlinarith only [hinv, h1', h2']
      by_cases ha : c.p' ≤ c.uOf ((v : ℤ) - c.r') ∧
          c.uOf ((v : ℤ) - c.r') * c.p + v * c.q - c.p * c.q < c.j
      · by_cases hb : c.p' ≤ c.uOf (v : ℤ) ∧ c.uOf (v : ℤ) * c.p + v * c.q - c.p * c.q < c.j
        · rw [if_pos ha, if_pos hb]; split_ifs <;> norm_num
        · have hgt1 := hge_pq (c.uOf ((v : ℤ) - c.r')) ha.1
          have hC22 : v ∈ c.C22 :=
            mem_filter.mpr ⟨mem_range.mpr hv_b.2, hv_b.1, by omega, ha.1⟩
          have hmem : v ∈ c.S ∪ c.Pneg := by
            by_cases hup : c.uOf (v : ℤ) < c.p'
            · exact mem_union_right _ ((c.mem_Pneg_high hv_b.1).mpr ⟨hC22, hup⟩)
            · have hgt2 := hge_pq (c.uOf (v : ℤ)) (by omega)
              have hC12 : v ∈ c.C12 :=
                mem_filter.mpr ⟨mem_range.mpr hv_b.2, hv_b.1, by omega, by omega⟩
              exact mem_union_left _ ((c.mem_S_high hv_b.1).mpr ⟨hC12, hC22⟩)
          rw [if_pos ha, if_neg hb, if_pos hmem]; norm_num
      · rw [if_neg ha]; split_ifs <;> norm_num
    have hsplit_range : (∑ v ∈ range c.q', if v ∈ c.S ∪ c.Pneg then (1 : ℤ) else 0) +
        (∑ v ∈ Ico c.q' c.p, if v ∈ c.S ∪ c.Pneg then (1 : ℤ) else 0) =
        ((c.S ∪ c.Pneg).card : ℤ) := by
      have hunion : range c.q' ∪ Ico c.q' c.p = range c.p := by
        ext v; simp only [mem_union, mem_range, mem_Ico]; have := c.hq'_lt; omega
      have hdj : Disjoint (range c.q') (Ico c.q' c.p) := by
        refine Finset.disjoint_left.mpr fun v h1 h2 => ?_
        simp only [mem_range, mem_Ico] at h1 h2; omega
      rw [← Finset.sum_union hdj, hunion, Finset.sum_boole]
      have hsub : c.S ∪ c.Pneg ⊆ range c.p :=
        Finset.union_subset c.S_subset_range c.Pneg_subset_range
      have hfeq : (range c.p).filter (fun v => v ∈ c.S ∪ c.Pneg) = c.S ∪ c.Pneg := by
        ext v; simp only [mem_filter, and_iff_right_iff_imp]; exact fun h => hsub h
      rw [hfeq]
    linarith
  rw [Finset.card_union_of_disjoint c.disj_S_Pneg] at hpos
  have hp := c.hplus
  omega

private lemma bound_S_sub_N (c : BeiterCtx) :
    (c.p : ℤ) < 3 * (c.S.card : ℤ) - 3 * (c.N.card : ℤ) := by
  have h1 := c.bound_S_Ppos
  have h2 := c.bound_S_Pneg
  have h3 := c.partition_card
  omega

private lemma low_S_ineq (c : BeiterCtx) {v : ℕ} (hvS : v ∈ c.S) (hv : v < c.q') :
    c.uOf (v : ℤ) < c.uOf ((v : ℤ) - c.r') ∧ c.uOf ((v : ℤ) - c.r') < c.p' := by
  obtain ⟨h11, h21⟩ := (c.mem_S_low hv).mp hvS
  simp only [C11, C21, mem_filter] at h11 h21
  have hp0 : 0 < c.p := by have := c.hp3; omega
  have hlt : c.uOf (v : ℤ) * c.p < c.uOf ((v : ℤ) - c.r') * c.p := by omega
  exact ⟨Nat.lt_of_mul_lt_mul_right hlt, h11.2.2.2⟩

private lemma high_S_ineq (c : BeiterCtx) {v : ℕ} (hvS : v ∈ c.S) (hv : c.q' ≤ v) :
    c.p' ≤ c.uOf ((v : ℤ) - c.r') ∧ c.uOf ((v : ℤ) - c.r') < c.uOf (v : ℤ) := by
  obtain ⟨h12, h22⟩ := (c.mem_S_high hv).mp hvS
  simp only [C12, C22, mem_filter] at h12 h22
  have hlt : c.uOf ((v : ℤ) - c.r') * c.p < c.uOf (v : ℤ) * c.p := by omega
  exact ⟨h22.2.2.2, Nat.lt_of_mul_lt_mul_right hlt⟩

private lemma low_S_nonempty (c : BeiterCtx) : (c.S.filter (· < c.q')).Nonempty := by
  by_contra hempty
  rw [Finset.not_nonempty_iff_eq_empty] at hempty
  have hsub : c.S ⊆ Ico c.q' c.p := by
    intro v hv
    have hv_p : v < c.p := mem_range.mp (c.S_subset_range hv)
    have hge : c.q' ≤ v := by
      by_contra hlt
      have : v ∈ c.S.filter (· < c.q') := mem_filter.mpr ⟨hv, by omega⟩
      rw [hempty] at this; exact notMem_empty _ this
    exact mem_Ico.mpr ⟨hge, hv_p⟩
  have hcard : c.S.card ≤ c.p - c.q' := by
    simpa [Nat.card_Ico] using Finset.card_le_card hsub
  have := c.bound_S_sub_N
  have := c.hchain1
  have := c.hr3
  omega

private def v0 (c : BeiterCtx) : ℕ :=
  (c.S.filter (· < c.q')).max' c.low_S_nonempty

private lemma v0_mem_S (c : BeiterCtx) : c.v0 ∈ c.S :=
  (mem_filter.mp (Finset.max'_mem _ c.low_S_nonempty)).1

private lemma v0_lt_q' (c : BeiterCtx) : c.v0 < c.q' :=
  (mem_filter.mp (Finset.max'_mem _ c.low_S_nonempty)).2

private lemma le_v0_of_low_S (c : BeiterCtx) {v : ℕ} (hvS : v ∈ c.S) (hv : v < c.q') :
    v ≤ c.v0 :=
  Finset.le_max' _ v (mem_filter.mpr ⟨hvS, hv⟩)

private lemma lem_rp_plus (c : BeiterCtx) {v v₁ : ℕ} (hv : v < c.q')
    (hv_mem : v ∈ c.S ∪ c.Pneg) (hv₁ : v₁ + (c.p - c.q') ≤ v) :
    v₁ ∉ c.S ∪ c.Ppos := by
  have hv21 : v ∈ c.C21 := by
    rcases mem_union.mp hv_mem with hS | hP
    · exact ((c.mem_S_low hv).mp hS).2
    · exact ((c.mem_Pneg_low hv).mp hP).1
  simp only [C21, mem_filter] at hv21
  intro hv₁_mem
  have hv₁_lt : v₁ < c.q' := by omega
  have hv₁11 : v₁ ∈ c.C11 := by
    rcases mem_union.mp hv₁_mem with hS | hP
    · exact ((c.mem_S_low hv₁_lt).mp hS).1
    · exact ((c.mem_Ppos_low hv₁_lt).mp hP).1
  simp only [C11, mem_filter] at hv₁11
  have h1 : (v - v₁) * c.q < (c.uOf ((v₁ : ℤ) - c.r') - c.uOf (v : ℤ)) * c.p := by
    have hlt : c.uOf (v : ℤ) * c.p + v * c.q < c.uOf ((v₁ : ℤ) - c.r') * c.p + v₁ * c.q := by omega
    have hq_sub : (v - v₁) * c.q + v₁ * c.q = v * c.q := by
      rw [← add_mul, Nat.sub_add_cancel (by omega)]
    have hu_le : c.uOf (v : ℤ) ≤ c.uOf ((v₁ : ℤ) - c.r') := by
      by_contra hgt
      have : c.uOf ((v₁ : ℤ) - c.r') * c.p ≤ c.uOf (v : ℤ) * c.p := Nat.mul_le_mul_right _ (by omega)
      have : v₁ * c.q ≤ v * c.q := Nat.mul_le_mul_right _ (by omega)
      omega
    have hp_sub : (c.uOf ((v₁ : ℤ) - c.r') - c.uOf (v : ℤ)) * c.p + c.uOf (v : ℤ) * c.p =
        c.uOf ((v₁ : ℤ) - c.r') * c.p := by
      rw [← add_mul, Nat.sub_add_cancel hu_le]
    omega
  have h2 : (c.p - c.q') * c.q ≤ (v - v₁) * c.q := Nat.mul_le_mul_right _ (by omega)
  have h3 : (c.uOf ((v₁ : ℤ) - c.r') - c.uOf (v : ℤ)) * c.p ≤ (c.p' - 1) * c.p :=
    Nat.mul_le_mul_right _ (by omega)
  have hinv := c.hpq_inv
  have hq'_lt := c.hq'_lt
  have hp'_pos := c.hp'_pos
  have h4 : (c.p - c.q') * c.q + c.q' * c.q = c.p * c.q := by
    rw [← add_mul, Nat.sub_add_cancel hq'_lt.le]
  have h5 : (c.p' - 1) * c.p + c.p = c.p' * c.p := by
    rw [Nat.sub_mul, one_mul, Nat.sub_add_cancel (Nat.le_mul_of_pos_left _ hp'_pos)]
  have hp3 := c.hp3
  nlinarith only [h1, h2, h3, h4, h5, hinv, hp3]

private lemma cor_bound (c : BeiterCtx) {v : ℕ} (hvS : v ∈ c.S) (hv : v < c.q') :
    c.v0 + c.q' + 1 ≤ v + c.p ∧ v ≤ c.v0 := by
  refine ⟨?_, c.le_v0_of_low_S hvS hv⟩
  by_contra hlt
  have hle : v + (c.p - c.q') ≤ c.v0 := by have := c.hq'_lt; omega
  exact c.lem_rp_plus c.v0_lt_q' (mem_union_left _ c.v0_mem_S) hle (mem_union_left _ hvS)

private lemma exists_high_S (c : BeiterCtx) : ∃ v' ∈ c.S, c.q' ≤ v' := by
  by_contra hnone
  push Not at hnone
  have hsub : c.S ⊆ Ico (c.v0 + 1 - (c.p - c.q')) (c.v0 + 1) := by
    intro v hv
    have hv_lt : v < c.q' := hnone v hv
    obtain ⟨hlo, hhi⟩ := c.cor_bound hv hv_lt
    exact mem_Ico.mpr ⟨by have := c.hq'_lt; omega, by omega⟩
  have hcard : c.S.card ≤ c.p - c.q' := by
    have := Finset.card_le_card hsub
    simp only [Nat.card_Ico] at this
    omega
  have := c.bound_S_sub_N
  have := c.hchain1
  have := c.hr3
  omega

private lemma lem_rp_minus (c : BeiterCtx) {v v₁ : ℕ} (hv : v < c.q')
    (hv_mem : v ∈ c.S ∪ c.Ppos) (hv₁_lo : v + c.r' ≤ v₁) (hv₁_hi : v₁ < c.q') :
    v₁ ∉ c.S ∪ c.Pneg := by
  have hv11 : v ∈ c.C11 := by
    rcases mem_union.mp hv_mem with hS | hP
    · exact ((c.mem_S_low hv).mp hS).1
    · exact ((c.mem_Ppos_low hv).mp hP).1
  simp only [C11, mem_filter] at hv11
  intro hv₁_mem
  have hv₁21 : v₁ ∈ c.C21 := by
    rcases mem_union.mp hv₁_mem with hS | hP
    · exact ((c.mem_S_low hv₁_hi).mp hS).2
    · exact ((c.mem_Pneg_low hv₁_hi).mp hP).1
  simp only [C21, mem_filter] at hv₁21
  have hlt : c.uOf (v₁ : ℤ) * c.p + v₁ * c.q < c.uOf ((v : ℤ) - c.r') * c.p + v * c.q := by omega
  have hq_sub : (v₁ - v) * c.q + v * c.q = v₁ * c.q := by
    rw [← add_mul, Nat.sub_add_cancel (by omega)]
  have hu_le : c.uOf (v₁ : ℤ) ≤ c.uOf ((v : ℤ) - c.r') := by
    by_contra hgt
    have : c.uOf ((v : ℤ) - c.r') * c.p ≤ c.uOf (v₁ : ℤ) * c.p := Nat.mul_le_mul_right _ (by omega)
    have : v * c.q ≤ v₁ * c.q := Nat.mul_le_mul_right _ (by omega)
    omega
  have hp_sub : (c.uOf ((v : ℤ) - c.r') - c.uOf (v₁ : ℤ)) * c.p + c.uOf (v₁ : ℤ) * c.p =
      c.uOf ((v : ℤ) - c.r') * c.p := by
    rw [← add_mul, Nat.sub_add_cancel hu_le]
  have h1 : (v₁ - v) * c.q < (c.uOf ((v : ℤ) - c.r') - c.uOf (v₁ : ℤ)) * c.p := by omega
  have h2 : (c.p - c.q') * c.q ≤ (v₁ - v) * c.q := by
    have := c.hchain1
    exact Nat.mul_le_mul_right _ (by omega)
  have h3 : (c.uOf ((v : ℤ) - c.r') - c.uOf (v₁ : ℤ)) * c.p ≤ (c.p' - 1) * c.p :=
    Nat.mul_le_mul_right _ (by omega)
  have hinv := c.hpq_inv
  have hq'_lt := c.hq'_lt
  have hp'_pos := c.hp'_pos
  have h4 : (c.p - c.q') * c.q + c.q' * c.q = c.p * c.q := by
    rw [← add_mul, Nat.sub_add_cancel hq'_lt.le]
  have h5 : (c.p' - 1) * c.p + c.p = c.p' * c.p := by
    rw [Nat.sub_mul, one_mul, Nat.sub_add_cancel (Nat.le_mul_of_pos_left _ hp'_pos)]
  have hp3 := c.hp3
  nlinarith only [h1, h2, h3, h4, h5, hinv, hp3]

private def hVal (c : BeiterCtx) (v : ℤ) : ℤ :=
  (c.uOf v : ℤ) - (c.uOf (v - c.r') : ℤ)

private def hqVal (c : BeiterCtx) (v : ℤ) : ℤ :=
  c.hVal v % (c.q : ℤ)

private lemma kOf_sub_r' (c : BeiterCtx) (v : ℤ) :
    ((c.kOf v : ℤ) - (c.kOf (v - c.r') : ℤ)) =
      if c.qbar ≤ c.kOf v then (c.qbar : ℤ) else (c.qbar : ℤ) - (c.p : ℤ) := by
  have hdiff := dvd_sub (c.uOf_dvd_cong v) (c.uOf_sub_r'_dvd_cong v)
  have hrew :
      ((((c.uOf v : ℤ) * c.p + v * c.q) * c.r + c.p + c.q - ((c.i : ℤ) + 1 + (c.kOf v : ℤ))) -
       (((c.uOf (v - c.r') : ℤ) * c.p + v * c.q) * c.r + c.p -
         ((c.i : ℤ) + 1 + (c.kOf (v - c.r') : ℤ)))) =
      c.hVal v * c.p * c.r + c.q - ((c.kOf v : ℤ) - (c.kOf (v - c.r') : ℤ)) := by
    unfold hVal; ring
  rw [hrew] at hdiff
  have hp_dvd : (c.p : ℤ) ∣ ((c.q : ℤ) - ((c.kOf v : ℤ) - (c.kOf (v - c.r') : ℤ))) := by
    have h1 : (c.p : ℤ) ∣ (c.hVal v * c.p * c.r + c.q - ((c.kOf v : ℤ) - (c.kOf (v - c.r') : ℤ))) :=
      dvd_trans (by rw [Nat.cast_mul]; exact dvd_mul_right _ _) hdiff
    obtain ⟨t, ht⟩ := h1
    refine ⟨t - c.hVal v * c.r, ?_⟩
    linarith
  have hq_eq : (c.q : ℤ) = (c.p : ℤ) * ((c.q / c.p : ℕ) : ℤ) + (c.qbar : ℤ) := by
    have := Nat.div_add_mod c.q c.p
    unfold qbar; exact_mod_cast this.symm
  have hp_dvd2 : (c.p : ℤ) ∣ ((c.qbar : ℤ) - ((c.kOf v : ℤ) - (c.kOf (v - c.r') : ℤ))) := by
    obtain ⟨t, ht⟩ := hp_dvd
    refine ⟨t - ((c.q / c.p : ℕ) : ℤ), ?_⟩
    linarith
  obtain ⟨t, ht⟩ := hp_dvd2
  have hk1 := c.kOf_lt v
  have hk2 := c.kOf_lt (v - c.r')
  have hqb := c.hqbar_lt
  have hqb0 := c.hqbar_pos
  have hp3 := c.hp3
  split_ifs with hge
  · have hlo : -(c.p : ℤ) < (c.qbar : ℤ) - ((c.kOf v : ℤ) - (c.kOf (v - c.r') : ℤ)) := by omega
    have hhi : (c.qbar : ℤ) - ((c.kOf v : ℤ) - (c.kOf (v - c.r') : ℤ)) < (c.p : ℤ) := by omega
    have ht0 : t = 0 := by nlinarith only [ht, hlo, hhi, hp3]
    rw [ht0, mul_zero] at ht; omega
  · have hlo : (0 : ℤ) < (c.qbar : ℤ) - ((c.kOf v : ℤ) - (c.kOf (v - c.r') : ℤ)) := by omega
    have hhi : (c.qbar : ℤ) - ((c.kOf v : ℤ) - (c.kOf (v - c.r') : ℤ)) < 2 * (c.p : ℤ) := by omega
    have ht1 : t = 1 := by nlinarith only [ht, hlo, hhi, hp3]
    rw [ht1, mul_one] at ht; omega

private lemma lem_modchi_A (c : BeiterCtx) {v : ℤ} (hk : c.qbar ≤ c.kOf v) :
    ((c.p * c.q : ℕ) : ℤ) ∣
      (((c.uOf (v - c.r') : ℤ) * c.p + v * c.q) * c.r + c.p + c.qbar -
        ((c.i : ℤ) + 1 + (c.kOf v : ℤ))) ∧
    (c.q : ℤ) ∣ (c.hVal v * c.r + ((c.q / c.p : ℕ) : ℤ)) := by
  have hkdiff := c.kOf_sub_r' v
  rw [if_pos hk] at hkdiff
  have hsub := c.uOf_sub_r'_dvd_cong v
  have h1 : ((c.p * c.q : ℕ) : ℤ) ∣
      (((c.uOf (v - c.r') : ℤ) * c.p + v * c.q) * c.r + c.p + c.qbar -
        ((c.i : ℤ) + 1 + (c.kOf v : ℤ))) := by
    have hrew :
        (((c.uOf (v - c.r') : ℤ) * c.p + v * c.q) * c.r + c.p + c.qbar -
          ((c.i : ℤ) + 1 + (c.kOf v : ℤ))) =
        (((c.uOf (v - c.r') : ℤ) * c.p + v * c.q) * c.r + c.p -
          ((c.i : ℤ) + 1 + (c.kOf (v - c.r') : ℤ))) := by omega
    rwa [hrew]
  refine ⟨h1, ?_⟩
  have h2 := dvd_sub (c.uOf_dvd_cong v) h1
  have hq_eq : (c.q : ℤ) = (c.p : ℤ) * ((c.q / c.p : ℕ) : ℤ) + (c.qbar : ℤ) := by
    have := Nat.div_add_mod c.q c.p
    unfold qbar; exact_mod_cast this.symm
  have hrew :
      ((((c.uOf v : ℤ) * c.p + v * c.q) * c.r + c.p + c.q - ((c.i : ℤ) + 1 + (c.kOf v : ℤ))) -
       (((c.uOf (v - c.r') : ℤ) * c.p + v * c.q) * c.r + c.p + c.qbar -
         ((c.i : ℤ) + 1 + (c.kOf v : ℤ)))) =
      (c.p : ℤ) * (c.hVal v * c.r + ((c.q / c.p : ℕ) : ℤ)) := by
    unfold hVal; linear_combination hq_eq
  rw [hrew, Nat.cast_mul] at h2
  obtain ⟨t, ht⟩ := h2
  have hp0 : (c.p : ℤ) ≠ 0 := by have := c.hp3; omega
  exact ⟨t, mul_left_cancel₀ hp0 (by linarith)⟩

private lemma lem_modchi_B (c : BeiterCtx) {v : ℤ} (hk : c.kOf v < c.qbar) :
    ((c.p * c.q : ℕ) : ℤ) ∣
      (((c.uOf (v - c.r') : ℤ) * c.p + v * c.q) * c.r + c.qbar -
        ((c.i : ℤ) + 1 + (c.kOf v : ℤ))) ∧
    (c.q : ℤ) ∣ (c.hVal v * c.r + ((c.q / c.p : ℕ) : ℤ) + 1) := by
  have hkdiff := c.kOf_sub_r' v
  rw [if_neg (by omega)] at hkdiff
  have hsub := c.uOf_sub_r'_dvd_cong v
  have h1 : ((c.p * c.q : ℕ) : ℤ) ∣
      (((c.uOf (v - c.r') : ℤ) * c.p + v * c.q) * c.r + c.qbar -
        ((c.i : ℤ) + 1 + (c.kOf v : ℤ))) := by
    have hrew :
        (((c.uOf (v - c.r') : ℤ) * c.p + v * c.q) * c.r + c.qbar -
          ((c.i : ℤ) + 1 + (c.kOf v : ℤ))) =
        (((c.uOf (v - c.r') : ℤ) * c.p + v * c.q) * c.r + c.p -
          ((c.i : ℤ) + 1 + (c.kOf (v - c.r') : ℤ))) := by omega
    rwa [hrew]
  refine ⟨h1, ?_⟩
  have h2 := dvd_sub (c.uOf_dvd_cong v) h1
  have hq_eq : (c.q : ℤ) = (c.p : ℤ) * ((c.q / c.p : ℕ) : ℤ) + (c.qbar : ℤ) := by
    have := Nat.div_add_mod c.q c.p
    unfold qbar; exact_mod_cast this.symm
  have hrew :
      ((((c.uOf v : ℤ) * c.p + v * c.q) * c.r + c.p + c.q - ((c.i : ℤ) + 1 + (c.kOf v : ℤ))) -
       (((c.uOf (v - c.r') : ℤ) * c.p + v * c.q) * c.r + c.qbar -
         ((c.i : ℤ) + 1 + (c.kOf v : ℤ)))) =
      (c.p : ℤ) * (c.hVal v * c.r + ((c.q / c.p : ℕ) : ℤ) + 1) := by
    unfold hVal; linear_combination hq_eq
  rw [hrew, Nat.cast_mul] at h2
  obtain ⟨t, ht⟩ := h2
  have hp0 : (c.p : ℤ) ≠ 0 := by have := c.hp3; omega
  exact ⟨t, mul_left_cancel₀ hp0 (by linarith)⟩

private lemma hqVal_eq_iff (c : BeiterCtx) (v₁ v₂ : ℤ) :
    c.hqVal v₁ = c.hqVal v₂ ↔ (c.kOf v₁ < c.qbar ↔ c.kOf v₂ < c.qbar) := by
  have hdvd_iff : c.hqVal v₁ = c.hqVal v₂ ↔ (c.q : ℤ) ∣ (c.hVal v₁ - c.hVal v₂) := by
    unfold hqVal
    rw [Int.emod_eq_emod_iff_emod_sub_eq_zero, Int.dvd_iff_emod_eq_zero]
  rw [hdvd_iff]
  have hcop : IsCoprime (c.q : ℤ) (c.r : ℤ) :=
    Int.isCoprime_iff_nat_coprime.mpr (by simpa using c.hqr)
  have hq_not_dvd_one : ¬ (c.q : ℤ) ∣ (1 : ℤ) := by
    intro h
    have := Int.le_of_dvd zero_lt_one h
    have := c.hq1; omega
  by_cases h1 : c.kOf v₁ < c.qbar <;> by_cases h2 : c.kOf v₂ < c.qbar
  · simp only [h1, h2, iff_true]
    have ha := (c.lem_modchi_B h1).2
    have hb := (c.lem_modchi_B h2).2
    have hd := dvd_sub ha hb
    have hrew : (c.hVal v₁ * c.r + ((c.q / c.p : ℕ) : ℤ) + 1) -
        (c.hVal v₂ * c.r + ((c.q / c.p : ℕ) : ℤ) + 1) = (c.hVal v₁ - c.hVal v₂) * c.r := by ring
    rw [hrew] at hd
    exact hcop.dvd_of_dvd_mul_right hd
  · simp [h1, h2]
    intro hd
    have ha := (c.lem_modchi_B h1).2
    have hb := (c.lem_modchi_A (by omega : c.qbar ≤ c.kOf v₂)).2
    have hd1 : (c.q : ℤ) ∣ ((c.hVal v₁ - c.hVal v₂) * c.r) := dvd_mul_of_dvd_left hd _
    have hd2 := dvd_sub (dvd_sub ha hb) hd1
    have hrew : ((c.hVal v₁ * c.r + ((c.q / c.p : ℕ) : ℤ) + 1) -
        (c.hVal v₂ * c.r + ((c.q / c.p : ℕ) : ℤ))) - (c.hVal v₁ - c.hVal v₂) * c.r = 1 := by ring
    rw [hrew] at hd2
    exact hq_not_dvd_one hd2
  · simp [h1, h2]
    intro hd
    have ha := (c.lem_modchi_A (by omega : c.qbar ≤ c.kOf v₁)).2
    have hb := (c.lem_modchi_B h2).2
    have hd1 : (c.q : ℤ) ∣ ((c.hVal v₂ - c.hVal v₁) * c.r) := by
      have : (c.q : ℤ) ∣ -(c.hVal v₁ - c.hVal v₂) := dvd_neg.mpr hd
      simpa [neg_sub] using dvd_mul_of_dvd_left this (c.r : ℤ)
    have hd2 := dvd_sub (dvd_sub hb ha) hd1
    have hrew : ((c.hVal v₂ * c.r + ((c.q / c.p : ℕ) : ℤ) + 1) -
        (c.hVal v₁ * c.r + ((c.q / c.p : ℕ) : ℤ))) - (c.hVal v₂ - c.hVal v₁) * c.r = 1 := by ring
    rw [hrew] at hd2
    exact hq_not_dvd_one hd2
  · simp only [h1, h2, iff_true]
    have ha := (c.lem_modchi_A (by omega : c.qbar ≤ c.kOf v₁)).2
    have hb := (c.lem_modchi_A (by omega : c.qbar ≤ c.kOf v₂)).2
    have hd := dvd_sub ha hb
    have hrew : (c.hVal v₁ * c.r + ((c.q / c.p : ℕ) : ℤ)) -
        (c.hVal v₂ * c.r + ((c.q / c.p : ℕ) : ℤ)) = (c.hVal v₁ - c.hVal v₂) * c.r := by ring
    rw [hrew] at hd
    exact hcop.dvd_of_dvd_mul_right hd

private lemma lem_chiclass (c : BeiterCtx) {v v' : ℕ} (hvS : v ∈ c.S) (hv : v < c.q')
    (hv'S : v' ∈ c.S) (hv' : c.q' ≤ v') : c.hqVal (v : ℤ) ≠ c.hqVal (v' : ℤ) := by
  intro heq
  have hdvd : (c.q : ℤ) ∣ (c.hVal (v' : ℤ) - c.hVal (v : ℤ)) := by
    unfold hqVal at heq
    exact Int.dvd_of_emod_eq_zero (Int.emod_eq_emod_iff_emod_sub_eq_zero.mp heq.symm)
  obtain ⟨hlo1, hlo2⟩ := c.low_S_ineq hvS hv
  obtain ⟨hhi1, hhi2⟩ := c.high_S_ineq hv'S hv'
  have hu' := c.uOf_lt (v' : ℤ)
  have hpos : 0 < c.hVal (v' : ℤ) - c.hVal (v : ℤ) := by unfold hVal; omega
  have hlt : c.hVal (v' : ℤ) - c.hVal (v : ℤ) < (c.q : ℤ) := by unfold hVal; omega
  have hge := Int.le_of_dvd hpos hdvd
  omega

private lemma lem_sameclass_low (c : BeiterCtx) {v₁ v₂ : ℕ} (h1 : v₁ ∈ c.S) (hl1 : v₁ < c.q')
    (h2 : v₂ ∈ c.S) (hl2 : v₂ < c.q') :
    c.hqVal (v₁ : ℤ) = c.hqVal (v₂ : ℤ) ∧ c.hVal (v₁ : ℤ) = c.hVal (v₂ : ℤ) := by
  obtain ⟨v', hv'S, hv'⟩ := c.exists_high_S
  have hn1 := c.lem_chiclass h1 hl1 hv'S hv'
  have hn2 := c.lem_chiclass h2 hl2 hv'S hv'
  simp only [ne_eq, c.hqVal_eq_iff] at hn1 hn2
  have hq : c.hqVal (v₁ : ℤ) = c.hqVal (v₂ : ℤ) := by
    rw [c.hqVal_eq_iff]; tauto
  refine ⟨hq, ?_⟩
  have hdvd : (c.q : ℤ) ∣ (c.hVal (v₁ : ℤ) - c.hVal (v₂ : ℤ)) :=
    Int.dvd_of_emod_eq_zero (Int.emod_eq_emod_iff_emod_sub_eq_zero.mp hq)
  obtain ⟨a1, _⟩ := c.low_S_ineq h1 hl1
  obtain ⟨a2, _⟩ := c.low_S_ineq h2 hl2
  have hb1 := c.uOf_lt ((v₁ : ℤ) - c.r')
  have hb2 := c.uOf_lt ((v₂ : ℤ) - c.r')
  obtain ⟨t, ht⟩ := hdvd
  have ht0 : t = 0 := by unfold hVal at ht; nlinarith only [ht, a1, a2, hb1, hb2]
  rw [ht0, mul_zero] at ht; omega

private lemma lem_s_shift_p (c : BeiterCtx) {v' v₁ : ℕ}
    (hv'_hi : c.q' ≤ v') (hv'_mem : v' ∈ c.S ∪ c.Pneg)
    (hshift_P : v' - c.r' ∈ c.P) (hv₁S : v₁ ∈ c.S) (hv₁_lo : v₁ < c.q') :
    v' - c.r' ∈ c.Ppos ∧ c.hqVal ((v' - c.r' : ℕ) : ℤ) ≠ c.hqVal (v₁ : ℤ) := by
  have hv'22 : v' ∈ c.C22 := by
    rcases mem_union.mp hv'_mem with hS | hP
    · exact ((c.mem_S_high hv'_hi).mp hS).2
    · exact ((c.mem_Pneg_high hv'_hi).mp hP).1
  simp only [C22, mem_filter, mem_range] at hv'22
  have hchain1 := c.hchain1
  have hchain2 := c.hchain2
  have hchain3 := c.hchain3
  have hr'_le : c.r' ≤ v' := by omega
  have hsh_lo : v' - c.r' < c.q' := by omega
  have hsh_cast : ((v' - c.r' : ℕ) : ℤ) = (v' : ℤ) - c.r' := by omega
  have hnot_Pneg : v' - c.r' ∉ c.Pneg := by
    intro hPn
    have h21 := ((c.mem_Pneg_low hsh_lo).mp hPn).1
    simp only [C21, mem_filter] at h21
    rw [hsh_cast] at h21
    omega
  have hsh_Ppos : v' - c.r' ∈ c.Ppos := by
    rcases mem_union.mp hshift_P with hPp | hPn
    · exact hPp
    · exact (hnot_Pneg hPn).elim
  refine ⟨hsh_Ppos, ?_⟩
  have hsh11 := ((c.mem_Ppos_low hsh_lo).mp hsh_Ppos).1
  simp only [C11, mem_filter] at hsh11
  rw [hsh_cast] at hsh11
  intro heq
  have hdvd : (c.q : ℤ) ∣ (c.hVal ((v' - c.r' : ℕ) : ℤ) - c.hVal (v₁ : ℤ)) :=
    Int.dvd_of_emod_eq_zero (Int.emod_eq_emod_iff_emod_sub_eq_zero.mp heq)
  obtain ⟨hlo1, hlo2⟩ := c.low_S_ineq hv₁S hv₁_lo
  have hpos : 0 < c.hVal ((v' - c.r' : ℕ) : ℤ) - c.hVal (v₁ : ℤ) := by
    unfold hVal; rw [hsh_cast]; omega
  have hstep : ((c.uOf ((v' : ℤ) - c.r') : ℤ) - (c.uOf ((v' : ℤ) - c.r' - c.r') : ℤ)) * c.p <
      ((c.p : ℤ) - c.r') * c.q := by
    have hlt_j : (c.uOf ((v' : ℤ) - c.r') : ℤ) * c.p + (v' : ℤ) * c.q - (c.p : ℤ) * c.q <
        (c.uOf ((v' : ℤ) - c.r' - c.r') : ℤ) * c.p + ((v' : ℤ) - c.r') * c.q := by
      have hj1 : ((c.uOf ((v' : ℤ) - c.r') * c.p + v' * c.q : ℕ) : ℤ) <
          ((c.j + c.p * c.q : ℕ) : ℤ) := by exact_mod_cast hv'22.2.2.1
      have hj2 : (c.j : ℤ) ≤ ((c.uOf ((v' : ℤ) - c.r' - c.r') * c.p + (v' - c.r') * c.q : ℕ) : ℤ) := by
        exact_mod_cast hsh11.2.2.1
      push_cast at hj1 hj2
      rw [hsh_cast] at hj2
      linarith
    linarith
  have hmul : (c.hVal ((v' - c.r' : ℕ) : ℤ) - c.hVal (v₁ : ℤ)) * c.p < (c.p : ℤ) * c.q := by
    have hinv := c.hpq_inv_z
    have hlow : ((c.uOf ((v₁ : ℤ) - c.r') : ℤ) - (c.uOf (v₁ : ℤ) : ℤ)) * c.p ≤
        ((c.p' : ℤ) - 1) * c.p := by
      have hp0 : (0 : ℤ) ≤ (c.p : ℤ) := by positivity
      exact mul_le_mul_of_nonneg_right (by omega) hp0
    have hq_le : ((c.p : ℤ) - c.r') * c.q ≤ (c.q' : ℤ) * c.q := by
      have hq0 : (0 : ℤ) ≤ (c.q : ℤ) := by positivity
      exact mul_le_mul_of_nonneg_right (by omega) hq0
    have hdiff_eq : (c.hVal ((v' - c.r' : ℕ) : ℤ) - c.hVal (v₁ : ℤ)) * c.p =
        ((c.uOf ((v' : ℤ) - c.r') : ℤ) - (c.uOf ((v' : ℤ) - c.r' - c.r') : ℤ)) * c.p +
        ((c.uOf ((v₁ : ℤ) - c.r') : ℤ) - (c.uOf (v₁ : ℤ) : ℤ)) * c.p := by
      unfold hVal; rw [hsh_cast]; ring
    have hp3 := c.hp3
    linarith
  have hge := Int.le_of_dvd hpos hdvd
  have hp0 : (0 : ℤ) < (c.p : ℤ) := by have := c.hp3; omega
  have hge_mul : (c.q : ℤ) * c.p ≤ (c.hVal ((v' - c.r' : ℕ) : ℤ) - c.hVal (v₁ : ℤ)) * c.p :=
    mul_le_mul_of_nonneg_right hge hp0.le
  linarith

private lemma lem_s_shift_p_c (c : BeiterCtx) {v' : ℕ} (hv'S : v' ∈ c.S) (hv'_hi : c.q' ≤ v')
    (hnotN : v' - c.r' ∉ c.N) :
    v' - c.r' ∈ c.Ppos ∧ c.hVal (v' : ℤ) = c.hVal ((v' - c.r' : ℕ) : ℤ) := by
  have hv'_p : v' < c.p := mem_range.mp (c.S_subset_range hv'S)
  have hchain2 := c.hchain2; have hchain3 := c.hchain3
  have hsh_lo : v' - c.r' < c.q' := by omega
  have hsh_p : v' - c.r' < c.p := lt_trans hsh_lo c.hq'_lt
  have hsh_cast : ((v' - c.r' : ℕ) : ℤ) = (v' : ℤ) - c.r' := by omega
  have hnotS : v' - c.r' ∉ c.S := by
    intro hS
    have h21 := ((c.mem_S_low hsh_lo).mp hS).2
    simp only [C21, mem_filter] at h21
    rw [hsh_cast] at h21
    have hhi := (c.high_S_ineq hv'S hv'_hi).1
    omega
  have hsh_P : v' - c.r' ∈ c.P := by
    by_contra hnotP
    exact hnotN (mem_sdiff.mpr ⟨mem_range.mpr hsh_p, by simp [hnotP, hnotS]⟩)
  obtain ⟨hPpos, hne⟩ := c.lem_s_shift_p hv'_hi (mem_union_left _ hv'S) hsh_P c.v0_mem_S c.v0_lt_q'
  refine ⟨hPpos, ?_⟩
  have hne2 := c.lem_chiclass c.v0_mem_S c.v0_lt_q' hv'S hv'_hi
  simp only [ne_eq, c.hqVal_eq_iff] at hne hne2
  have hq : c.hqVal (v' : ℤ) = c.hqVal ((v' - c.r' : ℕ) : ℤ) := by
    rw [c.hqVal_eq_iff]; tauto
  have hdvd : (c.q : ℤ) ∣ (c.hVal (v' : ℤ) - c.hVal ((v' - c.r' : ℕ) : ℤ)) :=
    Int.dvd_of_emod_eq_zero (Int.emod_eq_emod_iff_emod_sub_eq_zero.mp hq)
  obtain ⟨hhi1, hhi2⟩ := c.high_S_ineq hv'S hv'_hi
  have hsh11 := ((c.mem_Ppos_low hsh_lo).mp hPpos).1
  simp only [C11, mem_filter] at hsh11
  rw [hsh_cast] at hsh11
  have hu1 := c.uOf_lt (v' : ℤ)
  have hu2 := c.uOf_lt ((v' : ℤ) - c.r')
  obtain ⟨t, ht⟩ := hdvd
  have ht0 : t = 0 := by
    unfold hVal at ht; rw [hsh_cast] at ht
    nlinarith only [ht, hhi1, hhi2, hsh11.2.2.2, hu1, hu2]
  rw [ht0, mul_zero] at ht; omega

private lemma lem_s_shift_p_2 (c : BeiterCtx) {v' : ℕ}
    (hv'_hi : c.q' ≤ v') (hv'_mem : v' ∈ c.S ∪ c.Ppos)
    (hshift_P : v' + c.r' - c.p ∈ c.P) :
    v' + c.r' - c.p ∈ c.Pneg ∧ c.hqVal ((v' + c.r' - c.p : ℕ) : ℤ) ≠ c.hqVal (c.v0 : ℤ) := by
  have hv'12 : v' ∈ c.C12 := by
    rcases mem_union.mp hv'_mem with hS | hP
    · exact ((c.mem_S_high hv'_hi).mp hS).1
    · exact ((c.mem_Ppos_high hv'_hi).mp hP).1
  simp only [C12, mem_filter, mem_range] at hv'12
  have hchain1 := c.hchain1; have hchain2 := c.hchain2; have hchain3 := c.hchain3
  have hp_le : c.p ≤ v' + c.r' := by omega
  have hsh_lo : v' + c.r' - c.p < c.q' := by omega
  have hsh_cast : ((v' + c.r' - c.p : ℕ) : ℤ) = (v' : ℤ) + c.r' - c.p := by omega
  have hu_shift : c.uOf (((v' + c.r' - c.p : ℕ) : ℤ) - c.r') = c.uOf (v' : ℤ) := by
    rw [hsh_cast, show (v' : ℤ) + c.r' - c.p - c.r' = (v' : ℤ) - c.p by ring, c.uOf_sub_p]
  have hnot_Ppos : v' + c.r' - c.p ∉ c.Ppos := by
    intro hPp
    have h11 := ((c.mem_Ppos_low hsh_lo).mp hPp).1
    simp only [C11, mem_filter] at h11
    rw [hu_shift] at h11
    omega
  have hsh_Pneg : v' + c.r' - c.p ∈ c.Pneg := by
    rcases mem_union.mp hshift_P with hPp | hPn
    · exact (hnot_Ppos hPp).elim
    · exact hPn
  refine ⟨hsh_Pneg, ?_⟩
  have hsh21 := ((c.mem_Pneg_low hsh_lo).mp hsh_Pneg).1
  simp only [C21, mem_filter] at hsh21
  intro heq
  have hdvd : (c.q : ℤ) ∣ (c.hVal ((v' + c.r' - c.p : ℕ) : ℤ) - c.hVal (c.v0 : ℤ)) :=
    Int.dvd_of_emod_eq_zero (Int.emod_eq_emod_iff_emod_sub_eq_zero.mp heq)
  obtain ⟨hlo1, hlo2⟩ := c.low_S_ineq c.v0_mem_S c.v0_lt_q'
  have hu_v0 := c.uOf_lt ((c.v0 : ℤ) - c.r')
  have hu_v' := c.uOf_lt (v' : ℤ)
  have heq_h : c.hVal ((v' + c.r' - c.p : ℕ) : ℤ) = c.hVal (c.v0 : ℤ) := by
    obtain ⟨t, ht⟩ := hdvd
    have ht0 : t = 0 := by
      unfold hVal at ht; rw [hu_shift] at ht
      nlinarith only [ht, hlo1, hlo2, hu_v0, hu_v', hv'12.2.2.2, hsh21.2.2.2]
    rw [ht0, mul_zero] at ht; omega
  have hstep : (c.r' : ℤ) * c.q <
      ((c.uOf (v' : ℤ) : ℤ) - (c.uOf ((v' + c.r' - c.p : ℕ) : ℤ) : ℤ)) * c.p := by
    have hj1 : ((c.uOf ((v' + c.r' - c.p : ℕ) : ℤ) * c.p + (v' + c.r' - c.p) * c.q : ℕ) : ℤ) <
        (c.j : ℤ) := by exact_mod_cast hsh21.2.2.1
    have hj2 : ((c.j + c.p * c.q : ℕ) : ℤ) ≤ ((c.uOf (v' : ℤ) * c.p + v' * c.q : ℕ) : ℤ) := by
      exact_mod_cast hv'12.2.2.1
    push_cast at hj1 hj2
    have hmul_sh : ((v' + c.r' - c.p : ℕ) : ℤ) * c.q = ((v' : ℤ) + c.r' - c.p) * c.q := by
      rw [hsh_cast]
    linarith
  have hlow : ((c.uOf ((c.v0 : ℤ) - c.r') : ℤ) - (c.uOf (c.v0 : ℤ) : ℤ)) * c.p ≤
      ((c.p' : ℤ) - 1) * c.p := by
    have hp0 : (0 : ℤ) ≤ (c.p : ℤ) := by positivity
    exact mul_le_mul_of_nonneg_right (by omega) hp0
  have heq2 : (c.uOf (v' : ℤ) : ℤ) - (c.uOf ((v' + c.r' - c.p : ℕ) : ℤ) : ℤ) =
      (c.uOf ((c.v0 : ℤ) - c.r') : ℤ) - (c.uOf (c.v0 : ℤ) : ℤ) := by
    unfold hVal at heq_h; rw [hu_shift] at heq_h; linarith
  have hinv := c.hpq_inv_z
  have hq0 : (0 : ℤ) ≤ (c.q : ℤ) := by positivity
  have hqr : ((c.p : ℤ) - c.q') * c.q ≤ (c.r' : ℤ) * c.q :=
    mul_le_mul_of_nonneg_right (by have := c.hq'_lt; omega) hq0
  have hp3 := c.hp3
  rw [heq2] at hstep
  linarith

private lemma lem_plus_shift (c : BeiterCtx) (hrq : c.r' + c.q' = c.p) {v' : ℕ}
    (hv'_hi : c.q' ≤ v') (hv'_lt : v' < c.p) (hv'_P : v' ∈ c.P)
    (hsh_S : v' + c.r' - c.p ∈ c.S) :
    c.hqVal (c.v0 : ℤ) = c.hqVal (v' : ℤ) := by
  have hsh_lo : v' + c.r' - c.p < c.q' := by have := c.hchain2; omega
  have hsh_cast : ((v' + c.r' - c.p : ℕ) : ℤ) = (v' : ℤ) + c.r' - c.p := by omega
  have hu_shift : c.uOf (((v' + c.r' - c.p : ℕ) : ℤ) - c.r') = c.uOf (v' : ℤ) := by
    rw [hsh_cast, show (v' : ℤ) + c.r' - c.p - c.r' = (v' : ℤ) - c.p by ring, c.uOf_sub_p]
  have hsh11 := ((c.mem_S_low hsh_lo).mp hsh_S).1
  simp only [C11, mem_filter] at hsh11
  rw [hu_shift] at hsh11
  have hnot_Ppos : v' ∉ c.Ppos := by
    intro hPp
    have h12 := ((c.mem_Ppos_high hv'_hi).mp hPp).1
    simp only [C12, mem_filter] at h12
    omega
  have hv'_Pneg : v' ∈ c.Pneg := by
    rcases mem_union.mp hv'_P with hPp | hPn
    · exact (hnot_Ppos hPp).elim
    · exact hPn
  have hv'22 := ((c.mem_Pneg_high hv'_hi).mp hv'_Pneg).1
  simp only [C22, mem_filter] at hv'22
  have hstep : -((c.r' : ℤ) * c.q) < c.hVal (v' : ℤ) * c.p := by
    have hj1 : ((c.uOf ((v' : ℤ) - c.r') * c.p + v' * c.q : ℕ) : ℤ) <
        ((c.j + c.p * c.q : ℕ) : ℤ) := by exact_mod_cast hv'22.2.2.1
    have hj2 : (c.j : ℤ) ≤ ((c.uOf (v' : ℤ) * c.p + (v' + c.r' - c.p) * c.q : ℕ) : ℤ) := by
      exact_mod_cast hsh11.2.2.1
    push_cast at hj1 hj2
    rw [hsh_cast] at hj2
    unfold hVal; linarith
  by_contra hne
  obtain ⟨v, hvS, hv_hi⟩ := c.exists_high_S
  have hne2 := c.lem_chiclass c.v0_mem_S c.v0_lt_q' hvS hv_hi
  simp only [ne_eq, c.hqVal_eq_iff] at hne hne2
  have hq : c.hqVal (v : ℤ) = c.hqVal (v' : ℤ) := by
    rw [c.hqVal_eq_iff]; tauto
  have hdvd : (c.q : ℤ) ∣ (c.hVal (v : ℤ) - c.hVal (v' : ℤ)) :=
    Int.dvd_of_emod_eq_zero (Int.emod_eq_emod_iff_emod_sub_eq_zero.mp hq)
  obtain ⟨hhi1, hhi2⟩ := c.high_S_ineq hvS hv_hi
  have hu_v := c.uOf_lt (v : ℤ)
  have hu_v'r := c.uOf_lt ((v' : ℤ) - c.r')
  have hdiff_q : c.hVal (v : ℤ) - c.hVal (v' : ℤ) = (c.q : ℤ) := by
    obtain ⟨t, ht⟩ := hdvd
    have ht1 : t = 1 := by
      unfold hVal at ht
      nlinarith only [ht, hhi1, hhi2, hu_v, hu_v'r, hsh11.2.2.2, hv'22.2.2.2]
    rw [ht1, mul_one] at ht; exact ht
  have hv_le : c.hVal (v : ℤ) ≤ (c.q : ℤ) - 1 - (c.p' : ℤ) := by unfold hVal; omega
  have hv'_le : c.hVal (v' : ℤ) ≤ -1 - (c.p' : ℤ) := by linarith
  have hmul : c.hVal (v' : ℤ) * c.p ≤ (-1 - (c.p' : ℤ)) * c.p := by
    have hp0 : (0 : ℤ) ≤ (c.p : ℤ) := by positivity
    exact mul_le_mul_of_nonneg_right hv'_le hp0
  have hinv := c.hpq_inv_z
  have hrq_z : (c.r' : ℤ) + (c.q' : ℤ) = (c.p : ℤ) := by exact_mod_cast hrq
  have hp3 := c.hp3
  nlinarith only [hstep, hmul, hinv, hrq_z, hp3]

private def fMap (c : BeiterCtx) (v : ℕ) : ℕ :=
  if c.r' ≤ v then v - c.r' else v + c.p - c.r'

private def S0 (c : BeiterCtx) : Finset ℕ :=
  c.S.filter (fun v => c.fMap v ∈ c.P)

private lemma fMap_mem_range (c : BeiterCtx) {v : ℕ} (hv : v < c.p) : c.fMap v < c.p := by
  unfold fMap; have := c.hr'_lt; have := c.hr'_pos; split_ifs <;> omega

private lemma fMap_injOn (c : BeiterCtx) : Set.InjOn c.fMap (range c.p) := by
  intro v₁ hv₁ v₂ hv₂ heq
  have hv₁' := mem_range.mp hv₁
  have hv₂' := mem_range.mp hv₂
  unfold fMap at heq
  have := c.hr'_lt; have := c.hr'_pos
  split_ifs at heq <;> omega

private lemma lem_shiftclass (c : BeiterCtx) {v : ℕ} (hvS : v ∈ c.S) : c.fMap v ∉ c.S := by
  intro hfS
  have hv_p : v < c.p := mem_range.mp (c.S_subset_range hvS)
  have hf_p : c.fMap v < c.p := c.fMap_mem_range hv_p
  have hchain1 := c.hchain1; have hchain2 := c.hchain2; have hchain3 := c.hchain3
  have hq'_lt := c.hq'_lt; have hr'_lt := c.hr'_lt
  by_cases hv_lo : v < c.q' <;> by_cases hf_lo : c.fMap v < c.q'
  · obtain ⟨h1a, h1b⟩ := c.cor_bound hvS hv_lo
    obtain ⟨h2a, h2b⟩ := c.cor_bound hfS hf_lo
    unfold fMap at h2a h2b
    split_ifs at h2a h2b <;> omega
  · have hC11 := ((c.mem_S_low hv_lo).mp hvS).1
    have hC12 := ((c.mem_S_high (by omega)).mp hfS).1
    simp only [C11, C12, mem_filter] at hC11 hC12
    have huf : c.uOf (c.fMap v : ℤ) = c.uOf ((v : ℤ) - c.r') := by
      unfold fMap
      split_ifs with hge
      · rw [show ((v - c.r' : ℕ) : ℤ) = (v : ℤ) - c.r' by omega]
      · rw [show ((v + c.p - c.r' : ℕ) : ℤ) = ((v : ℤ) - c.r') + c.p by omega, c.uOf_add_p]
    rw [huf] at hC12
    omega
  · have hC22 := ((c.mem_S_high (by omega)).mp hvS).2
    have hC21 := ((c.mem_S_low hf_lo).mp hfS).2
    simp only [C22, C21, mem_filter] at hC22 hC21
    have huf : c.uOf (c.fMap v : ℤ) = c.uOf ((v : ℤ) - c.r') := by
      unfold fMap
      split_ifs with hge
      · rw [show ((v - c.r' : ℕ) : ℤ) = (v : ℤ) - c.r' by omega]
      · rw [show ((v + c.p - c.r' : ℕ) : ℤ) = ((v : ℤ) - c.r') + c.p by omega, c.uOf_add_p]
    rw [huf] at hC21
    omega
  · unfold fMap at hf_lo
    split_ifs at hf_lo <;> omega

private lemma fMap_mem_N_of_not_S0 (c : BeiterCtx) {v : ℕ} (hvS : v ∈ c.S) (hnot : v ∉ c.S0) :
    c.fMap v ∈ c.N := by
  have hv_p : v < c.p := mem_range.mp (c.S_subset_range hvS)
  have hf_notS : c.fMap v ∉ c.S := c.lem_shiftclass hvS
  have hf_notP : c.fMap v ∉ c.P := by
    intro hP; exact hnot (mem_filter.mpr ⟨hvS, hP⟩)
  exact mem_sdiff.mpr ⟨mem_range.mpr (c.fMap_mem_range hv_p), by simp [hf_notP, hf_notS]⟩

private lemma lem_2v0_rp_sub_v (c : BeiterCtx) {v : ℕ} (hvS0 : v ∈ c.S0) (hv_hi : c.q' ≤ v)
    (hlo : v ≤ 2 * c.v0 + c.r') (hhi : 2 * c.v0 + c.r' - v ≤ c.v0) :
    2 * c.v0 + c.r' - v ∉ c.S ∪ c.Ppos := by
  intro hg_mem
  have hvS : v ∈ c.S := (mem_filter.mp hvS0).1
  have hv_p : v < c.p := mem_range.mp (c.S_subset_range hvS)
  have hchain2 := c.hchain2; have hchain3 := c.hchain3
  have hr'_le_v : c.r' ≤ v := by omega
  have hf_eq : c.fMap v = v - c.r' := if_pos hr'_le_v
  have hf_P : v - c.r' ∈ c.P := by rw [← hf_eq]; exact (mem_filter.mp hvS0).2
  have hnotN : v - c.r' ∉ c.N := fun hN => by
    have := (mem_sdiff.mp hN).2; simp [hf_P] at this
  have hvr_cast : ((v - c.r' : ℕ) : ℤ) = (v : ℤ) - c.r' := by omega
  set g : ℕ := 2 * c.v0 + c.r' - v
  have hg_lt : g < c.q' := lt_of_le_of_lt hhi c.v0_lt_q'
  have hg_cast : (g : ℤ) = 2 * (c.v0 : ℤ) + c.r' - v := by omega
  have hg_sub_r' : (g : ℤ) - c.r' = 2 * (c.v0 : ℤ) - v := by rw [hg_cast]; ring
  set k₁ : ℕ := c.kOf (c.v0 : ℤ)
  set k₂ : ℕ := c.kOf (2 * (c.v0 : ℤ) - v)
  set k₃ : ℕ := c.kOf ((v : ℤ) - c.r')
  set k₄ : ℕ := c.kOf (v : ℤ)
  have hk1_lt : k₁ < c.p := c.kOf_lt _
  have hk2_lt : k₂ < c.p := c.kOf_lt _
  have hk3_lt : k₃ < c.p := c.kOf_lt _
  have hk4_lt : k₄ < c.p := c.kOf_lt _
  have hqb_lt : c.qbar < c.p := c.hqbar_lt
  have hne_v := c.lem_chiclass c.v0_mem_S c.v0_lt_q' hvS hv_hi
  have hne_vr := (c.lem_s_shift_p hv_hi (mem_union_left _ hvS) hf_P c.v0_mem_S c.v0_lt_q').2
  rw [hvr_cast] at hne_vr
  simp only [ne_eq, c.hqVal_eq_iff] at hne_v hne_vr
  have hp_dvd_ksum : (c.p : ℤ) ∣ ((k₃ : ℤ) + k₂ - 2 * k₁ + c.qbar) := by
    have hc1 := c.kOf_cast (c.v0 : ℤ)
    have hc2 := c.kOf_cast (2 * (c.v0 : ℤ) - v)
    have hc3 := c.kOf_cast ((v : ℤ) - c.r')
    have hmod_p : ∀ x : ℤ, (c.p : ℤ) ∣ (x - x % (c.p : ℤ)) := fun x =>
      Int.dvd_of_emod_eq_zero (by rw [Int.sub_emod, Int.emod_emod, sub_self, Int.zero_emod])
    have d1 := hmod_p ((c.v0 : ℤ) * c.q * c.r + c.q - ((c.i : ℤ) + 1))
    have d2 := hmod_p ((2 * (c.v0 : ℤ) - v) * c.q * c.r + c.q - ((c.i : ℤ) + 1))
    have d3 := hmod_p (((v : ℤ) - c.r') * c.q * c.r + c.q - ((c.i : ℤ) + 1))
    rw [← hc1] at d1; rw [← hc2] at d2; rw [← hc3] at d3
    have dr : (c.p : ℤ) ∣ ((c.r' : ℤ) * c.q * c.r - c.q) :=
      dvd_trans (by rw [Nat.cast_mul]; exact dvd_mul_right _ _) c.hr'qr_dvd
    have dq : (c.p : ℤ) ∣ ((c.q : ℤ) - c.qbar) := by
      have hq_div := Nat.div_add_mod c.q c.p
      have hq_z : (c.p : ℤ) * ((c.q / c.p : ℕ) : ℤ) + (c.qbar : ℤ) = (c.q : ℤ) := by
        exact_mod_cast hq_div
      exact ⟨((c.q / c.p : ℕ) : ℤ), by linarith⟩
    obtain ⟨a1, ha1⟩ := d1; obtain ⟨a2, ha2⟩ := d2; obtain ⟨a3, ha3⟩ := d3
    obtain ⟨ar, har⟩ := dr; obtain ⟨aq, haq⟩ := dq
    refine ⟨2 * a1 - a2 - a3 - ar - aq, ?_⟩
    linarith
  have hdvd_k3_base : ((c.p * c.q : ℕ) : ℤ) ∣
      (((c.uOf ((v : ℤ) - c.r') : ℤ) * c.p + v * c.q) * c.r + c.p - ((c.i : ℤ) + 1 + (k₃ : ℤ))) := by
    have h1 := c.uOf_dvd_cong ((v : ℤ) - c.r')
    have h2 := dvd_add h1 c.hr'qr_dvd
    have hrew :
        ((((c.uOf ((v : ℤ) - c.r') : ℤ) * c.p + ((v : ℤ) - c.r') * c.q) * c.r + c.p + c.q -
          ((c.i : ℤ) + 1 + (k₃ : ℤ))) + ((c.r' : ℤ) * c.q * c.r - c.q)) =
        (((c.uOf ((v : ℤ) - c.r') : ℤ) * c.p + v * c.q) * c.r + c.p - ((c.i : ℤ) + 1 + (k₃ : ℤ))) := by
      ring
    rwa [hrew] at h2
  have hdvd_k2 : ((c.p * c.q : ℕ) : ℤ) ∣
      (((c.uOf (2 * (c.v0 : ℤ) - v) : ℤ) * c.p + (2 * (c.v0 : ℤ) + c.r' - v) * c.q) * c.r + c.p -
        ((c.i : ℤ) + 1 + (k₂ : ℤ))) := by
    have h := c.uOf_sub_r'_dvd_cong (g : ℤ)
    rwa [hg_sub_r', hg_cast] at h
  have hq_dvd_usum : (c.q : ℤ) ∣
      ((c.uOf ((v : ℤ) - c.r') : ℤ) + (c.uOf (2 * (c.v0 : ℤ) - v) : ℤ) -
        (c.uOf (c.v0 : ℤ) : ℤ) - (c.uOf ((c.v0 : ℤ) - c.r') : ℤ)) := by
    have hpq_dvd_u : ((c.p * c.q : ℕ) : ℤ) ∣
        ((c.p : ℤ) * (((c.uOf ((v : ℤ) - c.r') : ℤ) + (c.uOf (2 * (c.v0 : ℤ) - v) : ℤ) -
          (c.uOf (c.v0 : ℤ) : ℤ) - (c.uOf ((c.v0 : ℤ) - c.r') : ℤ)) * c.r)) := by
      by_cases hk1_B : k₁ < c.qbar
      · have hk4_A : c.qbar ≤ k₄ := by
          have : ¬ k₄ < c.qbar := fun h => hne_v ⟨fun _ => h, fun _ => hk1_B⟩
          omega
        have hk3_A : c.qbar ≤ k₃ := by
          have : ¬ k₃ < c.qbar := fun h => hne_vr ⟨fun _ => hk1_B, fun _ => h⟩
          omega
        have h4 := (c.lem_modchi_A hk4_A).1
        have hdiff34 := dvd_sub h4 hdvd_k3_base
        have hrew34 :
            ((((c.uOf ((v : ℤ) - c.r') : ℤ) * c.p + v * c.q) * c.r + c.p + c.qbar -
              ((c.i : ℤ) + 1 + (k₄ : ℤ))) -
             (((c.uOf ((v : ℤ) - c.r') : ℤ) * c.p + v * c.q) * c.r + c.p -
              ((c.i : ℤ) + 1 + (k₃ : ℤ)))) = (k₃ : ℤ) - k₄ + c.qbar := by ring
        rw [hrew34] at hdiff34
        have hk34 : (k₃ : ℤ) - k₄ + c.qbar = 0 := by
          obtain ⟨t, ht⟩ := hdiff34
          have hpq_gt : (c.p : ℤ) < ((c.p * c.q : ℕ) : ℤ) := by
            rw [Nat.cast_mul]; nlinarith only [c.hp3, c.hpq_lt]
          have hlo_34 : -((c.p * c.q : ℕ) : ℤ) < (k₃ : ℤ) - k₄ + c.qbar := by omega
          have hhi_34 : (k₃ : ℤ) - k₄ + c.qbar < ((c.p * c.q : ℕ) : ℤ) := by omega
          have ht0 : t = 0 := by nlinarith only [ht, hlo_34, hhi_34, hpq_gt]
          rw [ht0, mul_zero] at ht; exact ht
        have hksum_eq : (k₃ : ℤ) + k₂ - 2 * k₁ + c.qbar = (c.p : ℤ) := by
          obtain ⟨t, ht⟩ := hp_dvd_ksum
          have hlo_k : (0 : ℤ) < (k₃ : ℤ) + k₂ - 2 * k₁ + c.qbar := by omega
          have hhi_k : (k₃ : ℤ) + k₂ - 2 * k₁ + c.qbar < 2 * (c.p : ℤ) := by omega
          have ht1 : t = 1 := by nlinarith only [ht, hlo_k, hhi_k, c.hp3]
          rw [ht1, mul_one] at ht; exact ht
        have hv0_1 := c.uOf_dvd_cong (c.v0 : ℤ)
        have hv0_2 := (c.lem_modchi_B hk1_B).1
        have hv_3 := c.uOf_dvd_cong ((v : ℤ) - c.r')
        have hcomb := dvd_sub (dvd_add hv_3 hdvd_k2) (dvd_add hv0_1 hv0_2)
        have hrew :
            (((((c.uOf ((v : ℤ) - c.r') : ℤ) * c.p + ((v : ℤ) - c.r') * c.q) * c.r + c.p + c.q -
                ((c.i : ℤ) + 1 + (k₃ : ℤ))) +
              (((c.uOf (2 * (c.v0 : ℤ) - v) : ℤ) * c.p + (2 * (c.v0 : ℤ) + c.r' - v) * c.q) * c.r +
                c.p - ((c.i : ℤ) + 1 + (k₂ : ℤ)))) -
             ((((c.uOf (c.v0 : ℤ) : ℤ) * c.p + (c.v0 : ℤ) * c.q) * c.r + c.p + c.q -
                ((c.i : ℤ) + 1 + (k₁ : ℤ))) +
              (((c.uOf ((c.v0 : ℤ) - c.r') : ℤ) * c.p + (c.v0 : ℤ) * c.q) * c.r + c.qbar -
                ((c.i : ℤ) + 1 + (k₁ : ℤ))))) =
            (c.p : ℤ) * (((c.uOf ((v : ℤ) - c.r') : ℤ) + (c.uOf (2 * (c.v0 : ℤ) - v) : ℤ) -
              (c.uOf (c.v0 : ℤ) : ℤ) - (c.uOf ((c.v0 : ℤ) - c.r') : ℤ)) * c.r) := by
          linear_combination -hksum_eq
        rwa [hrew] at hcomb
      · have hk1_A : c.qbar ≤ k₁ := by omega
        have hk4_B : k₄ < c.qbar := by
          by_contra hge
          exact hne_v ⟨fun h => (hk1_B h).elim, fun h => (hge h).elim⟩
        have hk3_B : k₃ < c.qbar := by
          by_contra hge
          exact hne_vr ⟨fun h => (hge h).elim, fun h => (hk1_B h).elim⟩
        have h4 := (c.lem_modchi_B hk4_B).1
        have hdiff34 := dvd_sub h4 hdvd_k3_base
        have hrew34 :
            ((((c.uOf ((v : ℤ) - c.r') : ℤ) * c.p + v * c.q) * c.r + c.qbar -
              ((c.i : ℤ) + 1 + (k₄ : ℤ))) -
             (((c.uOf ((v : ℤ) - c.r') : ℤ) * c.p + v * c.q) * c.r + c.p -
              ((c.i : ℤ) + 1 + (k₃ : ℤ)))) = (k₃ : ℤ) - k₄ - c.p + c.qbar := by ring
        rw [hrew34] at hdiff34
        have hk34 : (k₃ : ℤ) - k₄ - c.p + c.qbar = 0 := by
          obtain ⟨t, ht⟩ := hdiff34
          have hpq_gt : 2 * (c.p : ℤ) < ((c.p * c.q : ℕ) : ℤ) := by
            rw [Nat.cast_mul]; nlinarith only [c.hp3, c.hpq_lt]
          have hlo_34 : -((c.p * c.q : ℕ) : ℤ) < (k₃ : ℤ) - k₄ - c.p + c.qbar := by omega
          have hhi_34 : (k₃ : ℤ) - k₄ - c.p + c.qbar < ((c.p * c.q : ℕ) : ℤ) := by omega
          have ht0 : t = 0 := by nlinarith only [ht, hlo_34, hhi_34, hpq_gt]
          rw [ht0, mul_zero] at ht; exact ht
        have hksum_eq : (k₃ : ℤ) + k₂ - 2 * k₁ + c.qbar = 0 := by
          obtain ⟨t, ht⟩ := hp_dvd_ksum
          have hlo_k : -(c.p : ℤ) < (k₃ : ℤ) + k₂ - 2 * k₁ + c.qbar := by omega
          have hhi_k : (k₃ : ℤ) + k₂ - 2 * k₁ + c.qbar < (c.p : ℤ) := by omega
          have ht0 : t = 0 := by nlinarith only [ht, hlo_k, hhi_k, c.hp3]
          rw [ht0, mul_zero] at ht; exact ht
        have hv0_1 := c.uOf_dvd_cong (c.v0 : ℤ)
        have hv0_2 := (c.lem_modchi_A hk1_A).1
        have hv_3 := c.uOf_dvd_cong ((v : ℤ) - c.r')
        have hcomb := dvd_sub (dvd_add hv_3 hdvd_k2) (dvd_add hv0_1 hv0_2)
        have hrew :
            (((((c.uOf ((v : ℤ) - c.r') : ℤ) * c.p + ((v : ℤ) - c.r') * c.q) * c.r + c.p + c.q -
                ((c.i : ℤ) + 1 + (k₃ : ℤ))) +
              (((c.uOf (2 * (c.v0 : ℤ) - v) : ℤ) * c.p + (2 * (c.v0 : ℤ) + c.r' - v) * c.q) * c.r +
                c.p - ((c.i : ℤ) + 1 + (k₂ : ℤ)))) -
             ((((c.uOf (c.v0 : ℤ) : ℤ) * c.p + (c.v0 : ℤ) * c.q) * c.r + c.p + c.q -
                ((c.i : ℤ) + 1 + (k₁ : ℤ))) +
              (((c.uOf ((c.v0 : ℤ) - c.r') : ℤ) * c.p + (c.v0 : ℤ) * c.q) * c.r + c.p + c.qbar -
                ((c.i : ℤ) + 1 + (k₁ : ℤ))))) =
            (c.p : ℤ) * (((c.uOf ((v : ℤ) - c.r') : ℤ) + (c.uOf (2 * (c.v0 : ℤ) - v) : ℤ) -
              (c.uOf (c.v0 : ℤ) : ℤ) - (c.uOf ((c.v0 : ℤ) - c.r') : ℤ)) * c.r) := by
          linear_combination -hksum_eq
        rwa [hrew] at hcomb
    rw [Nat.cast_mul] at hpq_dvd_u
    obtain ⟨t, ht⟩ := hpq_dvd_u
    have hp0 : (c.p : ℤ) ≠ 0 := by have := c.hp3; omega
    have hq_r : (c.q : ℤ) ∣ (((c.uOf ((v : ℤ) - c.r') : ℤ) + (c.uOf (2 * (c.v0 : ℤ) - v) : ℤ) -
        (c.uOf (c.v0 : ℤ) : ℤ) - (c.uOf ((c.v0 : ℤ) - c.r') : ℤ)) * c.r) :=
      ⟨t, mul_left_cancel₀ hp0 (by linarith)⟩
    exact (Int.isCoprime_iff_nat_coprime.mpr (by simpa using c.hqr)).dvd_of_dvd_mul_right hq_r
  have hg11 : g ∈ c.C11 := by
    rcases mem_union.mp hg_mem with hS | hP
    · exact ((c.mem_S_low hg_lt).mp hS).1
    · exact ((c.mem_Ppos_low hg_lt).mp hP).1
  simp only [C11, mem_filter] at hg11
  rw [hg_sub_r'] at hg11
  have hv0_21 := ((c.mem_S_low c.v0_lt_q').mp c.v0_mem_S).2
  simp only [C21, mem_filter] at hv0_21
  have hu_lt_2v0 : c.uOf (c.v0 : ℤ) < c.uOf (2 * (c.v0 : ℤ) - v) := by
    have hgq : g * c.q ≤ c.v0 * c.q := Nat.mul_le_mul_right _ hhi
    have hlt_p : c.uOf (c.v0 : ℤ) * c.p < c.uOf (2 * (c.v0 : ℤ) - v) * c.p := by omega
    exact Nat.lt_of_mul_lt_mul_right hlt_p
  have hv0_lt_p' := (c.low_S_ineq c.v0_mem_S c.v0_lt_q').2
  have hv_ge_p' := (c.high_S_ineq hvS hv_hi).1
  have hpos : 0 < (c.uOf ((v : ℤ) - c.r') : ℤ) + (c.uOf (2 * (c.v0 : ℤ) - v) : ℤ) -
      (c.uOf (c.v0 : ℤ) : ℤ) - (c.uOf ((c.v0 : ℤ) - c.r') : ℤ) := by omega
  have hge_q := Int.le_of_dvd hpos hq_dvd_usum
  have hlb : 2 * ((c.q : ℤ) - c.p' + 1) ≤ 2 * (c.uOf ((v : ℤ) - c.r') : ℤ) := by
    have := hg11.2.2.2; omega
  obtain ⟨hPpos_vr, hh_eq⟩ := c.lem_s_shift_p_c hvS hv_hi hnotN
  have hvr11 := ((c.mem_Ppos_low (by omega : v - c.r' < c.q')).mp hPpos_vr).1
  simp only [C11, mem_filter] at hvr11
  rw [hvr_cast] at hvr11 hh_eq
  have hub : 2 * (c.uOf ((v : ℤ) - c.r') : ℤ) ≤ (c.q : ℤ) - 1 + c.p' := by
    unfold hVal at hh_eq
    have hu_v := c.uOf_lt (v : ℤ)
    have := hvr11.2.2.2
    omega
  have hcomb : (c.q : ℤ) + 3 ≤ 3 * (c.p' : ℤ) := by omega
  have hmul : ((c.q : ℤ) + 3) * c.p ≤ 3 * ((c.p' : ℤ) * c.p) := by
    have hp0 : (0 : ℤ) ≤ (c.p : ℤ) := by positivity
    have := mul_le_mul_of_nonneg_right hcomb hp0
    linarith
  have hinv := c.hpq_inv_z
  have h3q' : 2 * (c.p : ℤ) + 1 ≤ 3 * (c.q' : ℤ) := by
    have := c.hchain3; have := c.hr3; omega
  have h3q'q : (2 * (c.p : ℤ) + 1) * c.q ≤ 3 * ((c.q' : ℤ) * c.q) := by
    have hq0 : (0 : ℤ) ≤ (c.q : ℤ) := by positivity
    have := mul_le_mul_of_nonneg_right h3q' hq0
    linarith
  have hp3 := c.hp3; have hpq_lt := c.hpq_lt
  linarith

private lemma contradiction_case1 (c : BeiterCtx) (hc1 : c.v0 < c.r') : False := by
  let φ : ℕ → ℕ := fun w => if w < c.r' then w else w + c.r' - c.p
  have hsub : c.S.image φ ⊆ range c.r' := by
    intro y hy
    obtain ⟨w, hwS, rfl⟩ := mem_image.mp hy
    have hw_p : w < c.p := mem_range.mp (c.S_subset_range hwS)
    refine mem_range.mpr ?_
    dsimp only [φ]
    split_ifs with hlt
    · exact hlt
    · have hw_hi : c.q' ≤ w := by
        by_contra hw_lo
        have := c.le_v0_of_low_S hwS (by omega)
        omega
      have := c.hchain1
      omega
  have hinj : Set.InjOn φ c.S := by
    intro w₁ hw₁ w₂ hw₂ heq
    have hw₁_p : w₁ < c.p := mem_range.mp (c.S_subset_range hw₁)
    have hw₂_p : w₂ < c.p := mem_range.mp (c.S_subset_range hw₂)
    have hlo_or_hi : ∀ w ∈ c.S, w < c.r' ∨ c.p - c.r' ≤ w := fun w hw => by
      by_cases hlt : w < c.q'
      · left; exact lt_of_le_of_lt (c.le_v0_of_low_S hw hlt) hc1
      · right; have := c.hchain1; omega
    dsimp only [φ] at heq
    split_ifs at heq with h1 h2 h2
    · exact heq
    · exfalso
      have hge2 : c.p - c.r' ≤ w₂ := (hlo_or_hi w₂ hw₂).resolve_left h2
      have hf : c.fMap w₁ = w₂ := by unfold fMap; rw [if_neg (by omega)]; omega
      exact c.lem_shiftclass hw₁ (hf ▸ hw₂)
    · exfalso
      have hge1 : c.p - c.r' ≤ w₁ := (hlo_or_hi w₁ hw₁).resolve_left h1
      have hf : c.fMap w₂ = w₁ := by unfold fMap; rw [if_neg (by omega)]; omega
      exact c.lem_shiftclass hw₂ (hf ▸ hw₁)
    · have hge1 : c.p - c.r' ≤ w₁ := (hlo_or_hi w₁ hw₁).resolve_left h1
      have hge2 : c.p - c.r' ≤ w₂ := (hlo_or_hi w₂ hw₂).resolve_left h2
      omega
  have hcard : c.S.card ≤ c.r' := by
    rw [← Finset.card_image_of_injOn hinj]
    simpa using Finset.card_le_card hsub
  have := c.bound_S_sub_N
  have := c.hr3
  omega

private lemma contradiction_case3 (c : BeiterCtx) (hc3 : c.q' - c.r' ≤ c.v0) : False := by
  have hS_sub_N : (c.S.card : ℤ) - (c.N.card : ℤ) ≤ (c.S0.card : ℤ) := by
    have hsub : (c.S \ c.S0).image c.fMap ⊆ c.N := by
      intro y hy
      obtain ⟨v, hv, rfl⟩ := mem_image.mp hy
      obtain ⟨hvS, hnot⟩ := mem_sdiff.mp hv
      exact c.fMap_mem_N_of_not_S0 hvS hnot
    have hinj : Set.InjOn c.fMap ((c.S \ c.S0 : Finset ℕ) : Set ℕ) :=
      c.fMap_injOn.mono fun v hv => by
        simp only [Finset.mem_coe] at hv ⊢
        exact c.S_subset_range (mem_sdiff.mp hv).1
    have hcard : (c.S \ c.S0).card ≤ c.N.card := by
      rw [← Finset.card_image_of_injOn hinj]
      exact Finset.card_le_card hsub
    have hS0_sub : c.S0 ⊆ c.S := filter_subset _ _
    have hadd := Finset.card_sdiff_add_card_eq_card hS0_sub
    omega
  have hv0_ge_r' : c.r' ≤ c.v0 + 1 := by
    have := c.hchain3; have := c.hr3; omega
  let H : ℕ → ℕ := fun v =>
    if v < c.q' then v
    else if v ≤ c.v0 + c.r' then v - c.r'
    else 2 * c.v0 + c.r' - v
  let I : Finset ℕ := Ico (c.v0 + 1 - c.r') (c.v0 + 1)
  have hH_mem : ∀ v ∈ c.S0, H v ∈ I ∧
      (v < c.q' → H v ∈ c.S) ∧
      (c.q' ≤ v ∧ v ≤ c.v0 + c.r' → H v ∈ c.Ppos) ∧
      (c.v0 + c.r' < v → H v ∉ c.S ∪ c.Ppos) := by
    intro v hvS0
    have hvS : v ∈ c.S := (mem_filter.mp hvS0).1
    have hv_p : v < c.p := mem_range.mp (c.S_subset_range hvS)
    have hv0_lt := c.v0_lt_q'
    have hchain1 := c.hchain1; have hchain2 := c.hchain2; have hchain3 := c.hchain3
    dsimp only [H, I]
    by_cases h1 : v < c.q'
    · rw [if_pos h1]
      obtain ⟨hlo, hhi⟩ := c.cor_bound hvS h1
      refine ⟨mem_Ico.mpr ⟨by omega, by omega⟩, fun _ => hvS, fun h => by omega, fun h => by omega⟩
    · rw [if_neg h1]
      by_cases h2 : v ≤ c.v0 + c.r'
      · rw [if_pos h2]
        have hf_eq : c.fMap v = v - c.r' := if_pos (by omega)
        have hf_P : v - c.r' ∈ c.P := by rw [← hf_eq]; exact (mem_filter.mp hvS0).2
        have hPpos := (c.lem_s_shift_p (by omega) (mem_union_left _ hvS) hf_P c.v0_mem_S c.v0_lt_q').1
        refine ⟨mem_Ico.mpr ⟨by omega, by omega⟩, fun h => by omega, fun _ => hPpos,
          fun h => by omega⟩
      · rw [if_neg h2]
        have hlo : v ≤ 2 * c.v0 + c.r' := by omega
        have hhi : 2 * c.v0 + c.r' - v ≤ c.v0 := by omega
        have hnot := c.lem_2v0_rp_sub_v hvS0 (by omega) hlo hhi
        refine ⟨mem_Ico.mpr ⟨by omega, by omega⟩, fun h => by omega, fun h => by omega,
          fun _ => hnot⟩
  have hinj : Set.InjOn H c.S0 := by
    intro v₁ hv₁ v₂ hv₂ heq
    obtain ⟨_, h1S, h1P, h1N⟩ := hH_mem v₁ hv₁
    obtain ⟨_, h2S, h2P, h2N⟩ := hH_mem v₂ hv₂
    have hv₁_p : v₁ < c.p := mem_range.mp (c.S_subset_range (mem_filter.mp hv₁).1)
    have hv₂_p : v₂ < c.p := mem_range.mp (c.S_subset_range (mem_filter.mp hv₂).1)
    have hdSP := c.disj_S_Ppos
    have hcase : ∀ v ∈ c.S0,
        (v < c.q' ∧ H v ∈ c.S) ∨
        (c.q' ≤ v ∧ v ≤ c.v0 + c.r' ∧ H v ∈ c.Ppos) ∨
        (c.v0 + c.r' < v ∧ H v ∉ c.S ∪ c.Ppos) := fun v hv => by
      obtain ⟨_, a, b, d⟩ := hH_mem v hv
      by_cases h1 : v < c.q'
      · exact Or.inl ⟨h1, a h1⟩
      · by_cases h2 : v ≤ c.v0 + c.r'
        · exact Or.inr (Or.inl ⟨by omega, h2, b ⟨by omega, h2⟩⟩)
        · exact Or.inr (Or.inr ⟨by omega, d (by omega)⟩)
    rcases hcase v₁ hv₁ with ⟨c1, m1⟩ | ⟨c1a, c1b, m1⟩ | ⟨c1, m1⟩ <;>
      rcases hcase v₂ hv₂ with ⟨c2, m2⟩ | ⟨c2a, c2b, m2⟩ | ⟨c2, m2⟩
    · dsimp only [H] at heq; rw [if_pos c1, if_pos c2] at heq; exact heq
    · exact (Finset.disjoint_left.mp hdSP m1 (heq ▸ m2)).elim
    · exact (m2 (mem_union_left _ (heq ▸ m1))).elim
    · exact (Finset.disjoint_left.mp hdSP m2 (heq.symm ▸ m1)).elim
    · dsimp only [H] at heq
      rw [if_neg (by omega), if_pos c1b, if_neg (by omega), if_pos c2b] at heq
      have := c.hchain2; have := c.hchain3; omega
    · exact (m2 (mem_union_right _ (heq ▸ m1))).elim
    · exact (m1 (mem_union_left _ (heq.symm ▸ m2))).elim
    · exact (m1 (mem_union_right _ (heq.symm ▸ m2))).elim
    · dsimp only [H] at heq
      rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega)] at heq
      have := c.hchain1; have := c.hchain3; omega
  have hcard : c.S0.card ≤ c.r' := by
    rw [← Finset.card_image_of_injOn hinj]
    have hsub : c.S0.image H ⊆ I := by
      intro y hy; obtain ⟨v, hv, rfl⟩ := mem_image.mp hy; exact (hH_mem v hv).1
    have := Finset.card_le_card hsub
    simp only [I, Nat.card_Ico] at this
    omega
  have := c.bound_S_sub_N
  have := c.hr3
  omega

private lemma contradiction_case2 (c : BeiterCtx) (hc2a : c.r' ≤ c.v0)
    (hc2b : c.v0 + c.r' < c.q') : False := by
  have hchain1 := c.hchain1; have hchain2 := c.hchain2; have hchain3 := c.hchain3
  have hq'_lt := c.hq'_lt; have hr'_pos := c.hr'_pos; have hr3 := c.hr3
  -- Claim 1: injection from low special v < v0 into N ∪ (Ico q' p \ S)
  let Slow : Finset ℕ := c.S.filter (· < c.v0)
  let Shigh : Finset ℕ := c.S.filter (c.q' ≤ ·)
  let ψ : ℕ → ℕ := fun v =>
    if v + c.q' ≤ 2 * c.v0 + c.r' then
      if 2 * c.v0 + c.r' - v ∉ c.S then 2 * c.v0 + c.r' - v else 2 * c.v0 - v
    else if 2 * c.v0 - v ∈ c.N then 2 * c.v0 - v
    else if 2 * c.v0 - v ∈ c.Ppos then 2 * c.v0 - v + c.r'
    else 2 * c.v0 - v - c.r'
  have hψ_spec : ∀ v ∈ Slow,
      ψ v ∈ c.N ∪ (Ico c.q' c.p \ c.S) ∧
      (ψ v = 2 * c.v0 - v ∨ ψ v = 2 * c.v0 - v + c.r' ∨ ψ v + c.r' = 2 * c.v0 - v) := by
    intro v hv
    obtain ⟨hvS, hv_lt⟩ := mem_filter.mp hv
    have hv_lo : v < c.q' := lt_trans hv_lt c.v0_lt_q'
    obtain ⟨hlo_v, _⟩ := c.cor_bound hvS hv_lo
    dsimp only [ψ]
    by_cases h1 : v + c.q' ≤ 2 * c.v0 + c.r'
    · rw [if_pos h1]
      set g := 2 * c.v0 + c.r' - v
      have hg_hi : c.q' ≤ g := by omega
      have hg_lt_p : g < c.p := by omega
      by_cases hgS : g ∉ c.S
      · rw [if_pos hgS]
        exact ⟨mem_union_right _ (mem_sdiff.mpr ⟨mem_Ico.mpr ⟨hg_hi, hg_lt_p⟩, hgS⟩),
          Or.inr (Or.inl (by omega))⟩
      · rw [if_neg hgS]
        push Not at hgS
        have hg_notS0 : g ∉ c.S0 := by
          intro hgS0
          have hnot := c.lem_2v0_rp_sub_v hgS0 hg_hi (by omega) (by omega)
          have hgg : 2 * c.v0 + c.r' - g = v := by omega
          rw [hgg] at hnot
          exact hnot (mem_union_left _ hvS)
        have hf_g : c.fMap g = 2 * c.v0 - v := by
          unfold fMap; rw [if_pos (by omega)]; omega
        have hmemN : 2 * c.v0 - v ∈ c.N := by
          rw [← hf_g]; exact c.fMap_mem_N_of_not_S0 hgS hg_notS0
        exact ⟨mem_union_left _ hmemN, Or.inl rfl⟩
    · rw [if_neg h1]
      set w := 2 * c.v0 - v
      have hw_gt_v0 : c.v0 < w := by omega
      have hw_lt_q' : w < c.q' := by omega
      have hw_p : w < c.p := lt_trans hw_lt_q' hq'_lt
      have hw_notS : w ∉ c.S := fun hS => by
        have := c.le_v0_of_low_S hS hw_lt_q'; omega
      by_cases hwN : w ∈ c.N
      · rw [if_pos hwN]
        exact ⟨mem_union_left _ hwN, Or.inl rfl⟩
      · rw [if_neg hwN]
        have hwP : w ∈ c.P := by
          by_contra hnotP
          exact hwN (mem_sdiff.mpr ⟨mem_range.mpr hw_p, by simp [hnotP, hw_notS]⟩)
        by_cases hwPp : w ∈ c.Ppos
        · rw [if_pos hwPp]
          have hwr_lo : w + c.r' < c.q' := by omega
          have hwr_p : w + c.r' < c.p := lt_trans hwr_lo hq'_lt
          have hwr_not1 := c.lem_rp_minus hw_lt_q' (mem_union_right _ hwPp) le_rfl hwr_lo
          have hwr_notPp : w + c.r' ∉ c.Ppos := by
            intro hPp2
            have h11 := ((c.mem_Ppos_low hwr_lo).mp hPp2).1
            simp only [C11, mem_filter] at h11
            have hw_u := ((c.mem_Ppos_low hw_lt_q').mp hwPp).2
            rw [show ((w + c.r' : ℕ) : ℤ) - c.r' = (w : ℤ) by push_cast; ring] at h11
            omega
          have hwrN : w + c.r' ∈ c.N := by
            refine mem_sdiff.mpr ⟨mem_range.mpr hwr_p, ?_⟩
            simp only [P, mem_union, not_or]
            have hnotS : w + c.r' ∉ c.S := fun h => hwr_not1 (mem_union_left _ h)
            have hnotPn : w + c.r' ∉ c.Pneg := fun h => hwr_not1 (mem_union_right _ h)
            exact ⟨⟨hwr_notPp, hnotPn⟩, hnotS⟩
          exact ⟨mem_union_left _ hwrN, Or.inr (Or.inl rfl)⟩
        · rw [if_neg hwPp]
          have hwPn : w ∈ c.Pneg := by
            rcases mem_union.mp hwP with h | h
            · exact (hwPp h).elim
            · exact h
          have hr'_le_w : c.r' ≤ w := by omega
          have hwr_lo : w - c.r' < c.q' := by omega
          have hwr_p : w - c.r' < c.p := lt_trans hwr_lo hq'_lt
          have hwr_not1 := c.lem_rp_plus hw_lt_q' (mem_union_right _ hwPn) (by omega : w - c.r' + (c.p - c.q') ≤ w)
          have hwr_notPn : w - c.r' ∉ c.Pneg := by
            intro hPn2
            have h21 := ((c.mem_Pneg_low hwr_lo).mp hPn2).1
            simp only [C21, mem_filter] at h21
            have hw_u := ((c.mem_Pneg_low hw_lt_q').mp hwPn).2
            rw [show ((w - c.r' : ℕ) : ℤ) = (w : ℤ) - c.r' by omega] at h21
            omega
          have hwrN : w - c.r' ∈ c.N := by
            refine mem_sdiff.mpr ⟨mem_range.mpr hwr_p, ?_⟩
            simp only [P, mem_union, not_or]
            have hnotS : w - c.r' ∉ c.S := fun h => hwr_not1 (mem_union_left _ h)
            have hnotPp : w - c.r' ∉ c.Ppos := fun h => hwr_not1 (mem_union_right _ h)
            exact ⟨⟨hnotPp, hwr_notPn⟩, hnotS⟩
          exact ⟨mem_union_left _ hwrN, Or.inr (Or.inr (by omega))⟩
  have hψ_inj : Set.InjOn ψ Slow := by
    intro v₁ hv₁ v₂ hv₂ heq
    obtain ⟨hv₁S, hv₁_lt⟩ := mem_filter.mp hv₁
    obtain ⟨hv₂S, hv₂_lt⟩ := mem_filter.mp hv₂
    obtain ⟨hlo1, _⟩ := c.cor_bound hv₁S (lt_trans hv₁_lt c.v0_lt_q')
    obtain ⟨hlo2, _⟩ := c.cor_bound hv₂S (lt_trans hv₂_lt c.v0_lt_q')
    have s1 := (hψ_spec v₁ hv₁).2
    have s2 := (hψ_spec v₂ hv₂).2
    rcases s1 with a1 | a1 | a1 <;> rcases s2 with a2 | a2 | a2 <;> omega
  have hS_split : c.S.card = Slow.card + 1 + Shigh.card := by
    have hunion : c.S = Slow ∪ {c.v0} ∪ Shigh := by
      ext v
      simp only [Slow, Shigh, mem_union, mem_filter, mem_singleton]
      constructor
      · intro hvS
        by_cases hlt : v < c.q'
        · have hle := c.le_v0_of_low_S hvS hlt
          by_cases he : v = c.v0
          · exact Or.inl (Or.inr he)
          · exact Or.inl (Or.inl ⟨hvS, by omega⟩)
        · exact Or.inr ⟨hvS, by omega⟩
      · rintro ((⟨hvS, _⟩ | rfl) | ⟨hvS, _⟩)
        · exact hvS
        · exact c.v0_mem_S
        · exact hvS
    have hd1 : Disjoint Slow {c.v0} := by
      refine Finset.disjoint_singleton_right.mpr ?_
      simp [Slow]
    have hd2 : Disjoint (Slow ∪ {c.v0}) Shigh := by
      refine Finset.disjoint_left.mpr fun v h1 h2 => ?_
      simp only [Slow, Shigh, mem_union, mem_filter, mem_singleton] at h1 h2
      have := c.v0_lt_q'; omega
    rw [hunion, Finset.card_union_of_disjoint hd2, Finset.card_union_of_disjoint hd1, card_singleton]
  have hSlow_le : Slow.card + Shigh.card ≤ c.N.card + (c.p - c.q') := by
    have hsub : Slow.image ψ ⊆ c.N ∪ (Ico c.q' c.p \ c.S) := fun y hy => by
      obtain ⟨v, hv, rfl⟩ := mem_image.mp hy; exact (hψ_spec v hv).1
    have hcard := Finset.card_le_card hsub
    rw [Finset.card_image_of_injOn hψ_inj] at hcard
    have hle := hcard.trans (Finset.card_union_le _ _)
    have hSh_sub : Shigh ⊆ Ico c.q' c.p := fun v hv => by
      obtain ⟨hvS, hge⟩ := mem_filter.mp hv
      exact mem_Ico.mpr ⟨hge, mem_range.mp (c.S_subset_range hvS)⟩
    have hsdiff_eq : Ico c.q' c.p \ c.S = Ico c.q' c.p \ Shigh := by
      ext v; simp only [Shigh, mem_sdiff, mem_Ico, mem_filter]; tauto
    rw [hsdiff_eq] at hle
    have hadd := Finset.card_sdiff_add_card_eq_card hSh_sub
    simp only [Nat.card_Ico] at hadd
    omega
  have hSN_le : (c.S.card : ℤ) - (c.N.card : ℤ) ≤ 1 + ((c.p - c.q' : ℕ) : ℤ) := by omega
  -- Deduce p = 3*r' + 1, r' = p - q' = v0, N = ∅, S = S0, qbar = 3
  have h1 := c.bound_S_Ppos
  have h2 := c.bound_S_Pneg
  have hpart := c.partition_card
  have hp_eq : c.p = 3 * c.r' + 1 := by
    have hSN := c.bound_S_sub_N
    have hmod : c.p % 3 = 0 ∨ c.p % 3 = 1 ∨ c.p % 3 = 2 := by omega
    rcases hmod with h0 | h1m | h2m <;> omega
  have hr'_eq_pq' : c.r' = c.p - c.q' := by
    have hSN := c.bound_S_sub_N; omega
  have hq'_eq : c.q' = 2 * c.r' + 1 := by omega
  have hv0_eq : c.v0 = c.r' := by omega
  have hr'_even : Even c.r' := by
    obtain ⟨m, hm⟩ := c.hp_odd
    exact ⟨(c.r' / 2), by omega⟩
  have hr'_ge2 : 2 ≤ c.r' := by
    obtain ⟨t, ht⟩ := hr'_even; omega
  have hqbar_eq : c.qbar = 3 := by
    have hm := mul_invMod_mod c.hp1 c.hpq.symm
    change (c.q * c.q') % c.p = 1 at hm
    have h3 : (3 * (c.q * c.q')) % c.p = 3 := by
      rw [Nat.mul_mod, hm, Nat.mod_eq_of_lt (by omega : 3 < c.p), mul_one,
          Nat.mod_eq_of_lt (by omega : 3 < c.p)]
    have hrew : 3 * (c.q * c.q') = c.q + (2 * c.q) * c.p := by
      rw [hq'_eq, hp_eq]; ring
    rw [hrew, Nat.add_mul_mod_self_right] at h3
    exact h3
  -- Claim 2 (fgpairs): for every v < v0, v ∈ S ↔ fMap v ∉ S and v ∈ S ↔ 3*r' - v ∉ S
  have hS_le : c.S.card ≤ c.r' + 1 := by
    let φ : ℕ → ℕ := fun w => if w < c.r' then w else w - c.q'
    have hsub : (c.S.erase c.v0).image φ ⊆ range c.r' := by
      intro y hy
      obtain ⟨w, hw, rfl⟩ := mem_image.mp hy
      obtain ⟨hne, hwS⟩ := mem_erase.mp hw
      have hw_p : w < c.p := mem_range.mp (c.S_subset_range hwS)
      refine mem_range.mpr ?_
      dsimp only [φ]
      split_ifs with hlt
      · exact hlt
      · have hw_hi : c.q' ≤ w := by
          by_contra hw_lo
          have := c.le_v0_of_low_S hwS (by omega); omega
        omega
    have hinj : Set.InjOn φ (c.S.erase c.v0) := by
      intro w₁ hw₁ w₂ hw₂ heq
      obtain ⟨hn1, hS1⟩ := mem_erase.mp hw₁
      obtain ⟨hn2, hS2⟩ := mem_erase.mp hw₂
      have hp1 : w₁ < c.p := mem_range.mp (c.S_subset_range hS1)
      have hp2 : w₂ < c.p := mem_range.mp (c.S_subset_range hS2)
      have hc : ∀ w ∈ c.S.erase c.v0, w < c.r' ∨ c.q' ≤ w := fun w hw => by
        obtain ⟨hn, hS⟩ := mem_erase.mp hw
        by_cases hlt : w < c.q'
        · left; have := c.le_v0_of_low_S hS hlt; omega
        · right; omega
      dsimp only [φ] at heq
      split_ifs at heq with a1 a2 a2
      · exact heq
      · exfalso
        have hge2 := (hc w₂ hw₂).resolve_left a2
        have hf : c.fMap w₁ = w₂ := by unfold fMap; rw [if_neg (by omega)]; omega
        exact c.lem_shiftclass hS1 (hf ▸ hS2)
      · exfalso
        have hge1 := (hc w₁ hw₁).resolve_left a1
        have hf : c.fMap w₂ = w₁ := by unfold fMap; rw [if_neg (by omega)]; omega
        exact c.lem_shiftclass hS2 (hf ▸ hS1)
      · have hge1 := (hc w₁ hw₁).resolve_left a1
        have hge2 := (hc w₂ hw₂).resolve_left a2
        omega
    have hcard := Finset.card_le_card hsub
    rw [Finset.card_image_of_injOn hinj, Finset.card_erase_of_mem c.v0_mem_S, card_range] at hcard
    have := Finset.card_pos.mpr ⟨c.v0, c.v0_mem_S⟩
    omega
  have hS_eq : c.S.card = c.r' + 1 := by have := c.bound_S_sub_N; omega
  have hN_empty : c.N = ∅ := by
    have h0 : c.N.card = 0 := by have := c.bound_S_sub_N; omega
    exact Finset.card_eq_zero.mp h0
  have hS0_eq : c.S0 = c.S := by
    ext v
    simp only [S0, mem_filter, and_iff_left_iff_imp]
    intro hvS
    by_contra hnotP
    have := c.fMap_mem_N_of_not_S0 hvS (by simp [S0, hnotP])
    rw [hN_empty] at this
    exact notMem_empty _ this
  have hfg_f : ∀ v < c.r', v ∈ c.S ∨ v + c.q' ∈ c.S := by
    intro v hv
    by_contra hboth
    push Not at hboth
    let φ : ℕ → ℕ := fun w => if w < c.r' then w else w - c.q'
    have hsub : (c.S.erase c.v0).image φ ⊆ (range c.r').erase v := by
      intro y hy
      obtain ⟨w, hw, rfl⟩ := mem_image.mp hy
      obtain ⟨hne, hwS⟩ := mem_erase.mp hw
      have hw_p : w < c.p := mem_range.mp (c.S_subset_range hwS)
      have hw_cases : w < c.r' ∨ c.q' ≤ w := by
        by_cases hlt : w < c.q'
        · left; have := c.le_v0_of_low_S hwS hlt; omega
        · right; omega
      refine mem_erase.mpr ⟨?_, mem_range.mpr ?_⟩
      · dsimp only [φ]
        split_ifs with hlt
        · intro he; exact hboth.1 (he ▸ hwS)
        · have hge := hw_cases.resolve_left hlt
          intro he; exact hboth.2 ((show v + c.q' = w by omega) ▸ hwS)
      · dsimp only [φ]
        split_ifs with hlt
        · exact hlt
        · have := hw_cases.resolve_left hlt; omega
    have hinj : Set.InjOn φ (c.S.erase c.v0) := by
      intro w₁ hw₁ w₂ hw₂ heq
      obtain ⟨hn1, hS1⟩ := mem_erase.mp hw₁
      obtain ⟨hn2, hS2⟩ := mem_erase.mp hw₂
      have hc : ∀ w ∈ c.S.erase c.v0, w < c.r' ∨ c.q' ≤ w := fun w hw => by
        obtain ⟨hn, hS⟩ := mem_erase.mp hw
        by_cases hlt : w < c.q'
        · left; have := c.le_v0_of_low_S hS hlt; omega
        · right; omega
      dsimp only [φ] at heq
      split_ifs at heq with a1 a2 a2
      · exact heq
      · exfalso
        have hge2 := (hc w₂ hw₂).resolve_left a2
        have hf : c.fMap w₁ = w₂ := by unfold fMap; rw [if_neg (by omega)]; omega
        exact c.lem_shiftclass hS1 (hf ▸ hS2)
      · exfalso
        have hge1 := (hc w₁ hw₁).resolve_left a1
        have hf : c.fMap w₂ = w₁ := by unfold fMap; rw [if_neg (by omega)]; omega
        exact c.lem_shiftclass hS2 (hf ▸ hS1)
      · have hge1 := (hc w₁ hw₁).resolve_left a1
        have hge2 := (hc w₂ hw₂).resolve_left a2
        omega
    have hcard := Finset.card_le_card hsub
    rw [Finset.card_image_of_injOn hinj, Finset.card_erase_of_mem c.v0_mem_S,
        Finset.card_erase_of_mem (mem_range.mpr hv), card_range] at hcard
    omega
  have hfg_g : ∀ v < c.r', v ∈ c.S ∨ 3 * c.r' - v ∈ c.S := by
    intro v hv
    by_contra hboth
    push Not at hboth
    let φ : ℕ → ℕ := fun w => if w < c.r' then w else 3 * c.r' - w
    have hsub : (c.S.erase c.v0).image φ ⊆ (range c.r').erase v := by
      intro y hy
      obtain ⟨w, hw, rfl⟩ := mem_image.mp hy
      obtain ⟨hne, hwS⟩ := mem_erase.mp hw
      have hw_p : w < c.p := mem_range.mp (c.S_subset_range hwS)
      have hw_cases : w < c.r' ∨ c.q' ≤ w := by
        by_cases hlt : w < c.q'
        · left; have := c.le_v0_of_low_S hwS hlt; omega
        · right; omega
      refine mem_erase.mpr ⟨?_, mem_range.mpr ?_⟩
      · dsimp only [φ]
        split_ifs with hlt
        · intro he; exact hboth.1 (he ▸ hwS)
        · have hge := hw_cases.resolve_left hlt
          intro he; exact hboth.2 ((show 3 * c.r' - v = w by omega) ▸ hwS)
      · dsimp only [φ]
        split_ifs with hlt
        · exact hlt
        · have := hw_cases.resolve_left hlt; omega
    have hinj : Set.InjOn φ (c.S.erase c.v0) := by
      intro w₁ hw₁ w₂ hw₂ heq
      obtain ⟨hn1, hS1⟩ := mem_erase.mp hw₁
      obtain ⟨hn2, hS2⟩ := mem_erase.mp hw₂
      have hp1 : w₁ < c.p := mem_range.mp (c.S_subset_range hS1)
      have hp2 : w₂ < c.p := mem_range.mp (c.S_subset_range hS2)
      have hc : ∀ w ∈ c.S.erase c.v0, w < c.r' ∨ c.q' ≤ w := fun w hw => by
        obtain ⟨hn, hS⟩ := mem_erase.mp hw
        by_cases hlt : w < c.q'
        · left; have := c.le_v0_of_low_S hS hlt; omega
        · right; omega
      dsimp only [φ] at heq
      split_ifs at heq with a1 a2 a2
      · exact heq
      · exfalso
        have hge2 := (hc w₂ hw₂).resolve_left a2
        have hS02 : w₂ ∈ c.S0 := hS0_eq ▸ hS2
        have hnot := c.lem_2v0_rp_sub_v hS02 hge2 (by omega) (by omega)
        have hgw : 2 * c.v0 + c.r' - w₂ = w₁ := by omega
        rw [hgw] at hnot
        exact hnot (mem_union_left _ hS1)
      · exfalso
        have hge1 := (hc w₁ hw₁).resolve_left a1
        have hS01 : w₁ ∈ c.S0 := hS0_eq ▸ hS1
        have hnot := c.lem_2v0_rp_sub_v hS01 hge1 (by omega) (by omega)
        have hgw : 2 * c.v0 + c.r' - w₁ = w₂ := by omega
        rw [hgw] at hnot
        exact hnot (mem_union_left _ hS2)
      · have hge1 := (hc w₁ hw₁).resolve_left a1
        have hge2 := (hc w₂ hw₂).resolve_left a2
        omega
    have hcard := Finset.card_le_card hsub
    rw [Finset.card_image_of_injOn hinj, Finset.card_erase_of_mem c.v0_mem_S,
        Finset.card_erase_of_mem (mem_range.mpr hv), card_range] at hcard
    omega
  -- Claim 3 (scupp-): every high v' is in S ∪ Pneg
  have hscupp : ∀ v', c.q' ≤ v' → v' < c.p → v' ∈ c.S ∪ c.Pneg := by
    intro v' hv'_hi hv'_lt
    by_contra hnot
    have hv'_notS : v' ∉ c.S := fun h => hnot (mem_union_left _ h)
    have hv'_notPn : v' ∉ c.Pneg := fun h => hnot (mem_union_right _ h)
    have hv'_notN : v' ∉ c.N := by rw [hN_empty]; exact notMem_empty _
    have hv'_Pp : v' ∈ c.Ppos := by
      have hPS : v' ∈ c.P ∪ c.S := by
        by_contra h
        exact hv'_notN (mem_sdiff.mpr ⟨mem_range.mpr hv'_lt, h⟩)
      simp only [P, mem_union] at hPS
      tauto
    have h12 := ((c.mem_Ppos_high hv'_hi).mp hv'_Pp).1
    simp only [C12, mem_filter] at h12
    have hv_lo_S : v' - c.q' ∈ c.S := by
      rcases hfg_f (v' - c.q') (by omega) with hS | hS
      · exact hS
      · rw [Nat.sub_add_cancel hv'_hi] at hS; exact (hv'_notS hS).elim
    have h11 := ((c.mem_S_low (by omega : v' - c.q' < c.q')).mp hv_lo_S).1
    simp only [C11, mem_filter] at h11
    have hu_eq : c.uOf (((v' - c.q' : ℕ) : ℤ) - c.r') = c.uOf (v' : ℤ) := by
      rw [show ((v' - c.q' : ℕ) : ℤ) - c.r' = (v' : ℤ) - c.p by omega, c.uOf_sub_p]
    rw [hu_eq] at h11
    omega
  -- Cardinality of the hqVal class of v0
  let ClassV0 : Finset ℕ := (range c.p).filter (fun u => c.hqVal (u : ℤ) = c.hqVal (c.v0 : ℤ))
  have hClass_card : ClassV0.card = if c.kOf (c.v0 : ℤ) < 3 then 3 else c.p - 3 := by
    have hbij : ∀ u ∈ range c.p,
        (c.hqVal (u : ℤ) = c.hqVal (c.v0 : ℤ)) ↔
        (if c.kOf (c.v0 : ℤ) < 3 then c.kOf (u : ℤ) < 3 else 3 ≤ c.kOf (u : ℤ)) := by
      intro u _
      rw [c.hqVal_eq_iff, hqbar_eq]
      split_ifs with h <;> simp [h]
    have himg : (ClassV0.image (fun u : ℕ => c.kOf (u : ℤ))).card = ClassV0.card :=
      Finset.card_image_of_injOn (c.kOf_injOn.mono (filter_subset _ _))
    rw [← himg]
    have himg_eq : ClassV0.image (fun u : ℕ => c.kOf (u : ℤ)) =
        if c.kOf (c.v0 : ℤ) < 3 then range 3 else Ico 3 c.p := by
      ext x
      rw [mem_image]
      constructor
      · rintro ⟨u, hu, rfl⟩
        obtain ⟨hur, hcond⟩ := mem_filter.mp hu
        have hu_lt := c.kOf_lt (u : ℤ)
        have hiff := (hbij u hur).mp hcond
        split_ifs at hiff ⊢ with hk
        · exact mem_range.mpr hiff
        · exact mem_Ico.mpr ⟨hiff, hu_lt⟩
      · intro hx
        have hx_p : x < c.p := by
          split_ifs at hx with hk
          · have := mem_range.mp hx; omega
          · exact (mem_Ico.mp hx).2
        have hmem := c.kOf_image_range ▸ mem_range.mpr hx_p
        obtain ⟨u, hur, hu_eq⟩ := mem_image.mp hmem
        refine ⟨u, mem_filter.mpr ⟨hur, (hbij u hur).mpr ?_⟩, hu_eq⟩
        rw [hu_eq]
        split_ifs at hx ⊢ with hk
        · exact mem_range.mp hx
        · exact (mem_Ico.mp hx).1
    rw [himg_eq]
    split_ifs <;> simp [Nat.card_Ico]
  -- Claim 4 (2lowspecial): there exists v₁ < v0 in S (works for all p ≥ 7!)
  have hexists_v1 : ∃ v₁ < c.v0, v₁ ∈ c.S := by
    by_contra hnone
    push Not at hnone
    have hall_hi : ∀ w, c.q' ≤ w → w < c.p → w ∈ c.S := fun w hw1 hw2 => by
      rcases hfg_f (w - c.q') (by omega) with hS | hS
      · exact (hnone (w - c.q') (by omega) hS).elim
      · rwa [Nat.sub_add_cancel hw1] at hS
    have hcard_ge2 : 2 ≤ ClassV0.card := by
      rw [hClass_card]; split_ifs <;> omega
    have hne_exists : ∃ vt ∈ ClassV0, vt ≠ c.v0 := by
      by_contra h
      push Not at h
      have hsub : ClassV0 ⊆ {c.v0} := fun x hx => mem_singleton.mpr (h x hx)
      have := Finset.card_le_card hsub
      simp at this; omega
    obtain ⟨vt, hvt_mem, hvt_ne⟩ := hne_exists
    obtain ⟨hvt_p, hvt_hq⟩ := mem_filter.mp hvt_mem
    have hvt_lt := mem_range.mp hvt_p
    by_cases hcA : c.q' ≤ vt
    · exact c.lem_chiclass c.v0_mem_S c.v0_lt_q' (hall_hi vt hcA hvt_lt) hcA hvt_hq.symm
    · by_cases hcB : c.v0 < vt
      · set w := vt + c.r'
        have hw_hi : c.q' ≤ w := by omega
        have hw_lt : w < c.p := by omega
        have hvt_notS : vt ∉ c.S := fun hS => by
          have := c.le_v0_of_low_S hS (by omega); omega
        have hvt_P : vt ∈ c.P := by
          by_contra hnotP
          have : vt ∈ c.N := mem_sdiff.mpr ⟨hvt_p, by simp [hnotP, hvt_notS]⟩
          rw [hN_empty] at this; exact notMem_empty _ this
        have hne := (c.lem_s_shift_p hw_hi (mem_union_left _ (hall_hi w hw_hi hw_lt))
          (by rwa [show w - c.r' = vt by omega]) c.v0_mem_S c.v0_lt_q').2
        rw [show w - c.r' = vt by omega] at hne
        exact hne hvt_hq
      · have hvt_lt_v0 : vt < c.v0 := by omega
        set w := vt + c.q'
        have hw_hi : c.q' ≤ w := by omega
        have hw_lt : w < c.p := by omega
        have hvt_notS : vt ∉ c.S := hnone vt hvt_lt_v0
        have hvt_P : vt ∈ c.P := by
          by_contra hnotP
          have : vt ∈ c.N := mem_sdiff.mpr ⟨hvt_p, by simp [hnotP, hvt_notS]⟩
          rw [hN_empty] at this; exact notMem_empty _ this
        have hne := (c.lem_s_shift_p_2 hw_hi (mem_union_left _ (hall_hi w hw_hi hw_lt))
          (by rwa [show w + c.r' - c.p = vt by omega])).2
        rw [show w + c.r' - c.p = vt by omega] at hne
        exact hne hvt_hq
  obtain ⟨v₁, hv₁_lt, hv₁S⟩ := hexists_v1
  set w₁ : ℕ := v₁ + c.q'
  have hw₁_hi : c.q' ≤ w₁ := by omega
  have hw₁_lt : w₁ < c.p := by omega
  have hw₁_notS : w₁ ∉ c.S := by
    have hf : c.fMap v₁ = w₁ := by unfold fMap; rw [if_neg (by omega)]; omega
    rw [← hf]; exact c.lem_shiftclass hv₁S
  set v₂ : ℕ := c.r' - 1 - v₁
  have hv₂_lt : v₂ < c.v0 := by omega
  have hv₂S : v₂ ∈ c.S := by
    rcases hfg_g v₂ (by omega) with hS | hS
    · exact hS
    · have : 3 * c.r' - v₂ = w₁ := by omega
      rw [this] at hS; exact (hw₁_notS hS).elim
  -- Unified p = 7 & p ≥ 13 closeout: cor_bound gives 1 ≤ v₁ and 1 ≤ v₂, hence r' ≥ 4!
  have hv₁_ge1 : 1 ≤ v₁ := by
    have := (c.cor_bound hv₁S (lt_trans hv₁_lt c.v0_lt_q')).1; omega
  have hv₂_ge1 : 1 ≤ v₂ := by
    have := (c.cor_bound hv₂S (lt_trans hv₂_lt c.v0_lt_q')).1; omega
  have hr'_ge4 : 4 ≤ c.r' := by
    obtain ⟨t, ht⟩ := hr'_even; omega
  -- Every u ∈ Ico (v0 + 1) q' satisfies hqVal u ≠ hqVal v0, forcing ClassV0.card = 3
  have hmid_disj : Disjoint (Ico (c.v0 + 1) c.q') ClassV0 := by
    refine Finset.disjoint_left.mpr fun u hu1 hu2 => ?_
    obtain ⟨hu_lo, hu_hi⟩ := mem_Ico.mp hu1
    have hu_hq := (mem_filter.mp hu2).2
    set w := u + c.r'
    have hw_hi : c.q' ≤ w := by omega
    have hw_lt : w < c.p := by omega
    have hu_notS : u ∉ c.S := fun hS => by
      have := c.le_v0_of_low_S hS hu_hi; omega
    have hu_P : u ∈ c.P := by
      by_contra hnotP
      have : u ∈ c.N := mem_sdiff.mpr ⟨mem_range.mpr (lt_trans hu_hi hq'_lt),
        by simp [hnotP, hu_notS]⟩
      rw [hN_empty] at this; exact notMem_empty _ this
    have hne := (c.lem_s_shift_p hw_hi (hscupp w hw_hi hw_lt)
      (by rwa [show w - c.r' = u by omega]) c.v0_mem_S c.v0_lt_q').2
    rw [show w - c.r' = u by omega] at hne
    exact hne hu_hq
  have hClass_eq3 : ClassV0.card = 3 := by
    have hsub : Ico (c.v0 + 1) c.q' ∪ ClassV0 ⊆ range c.p := by
      refine Finset.union_subset ?_ (filter_subset _ _)
      intro u hu; exact mem_range.mpr (lt_trans (mem_Ico.mp hu).2 hq'_lt)
    have hle := Finset.card_le_card hsub
    rw [Finset.card_union_of_disjoint hmid_disj, Nat.card_Ico, card_range] at hle
    rw [hClass_card] at hle ⊢
    split_ifs at hle ⊢ <;> omega
  -- Four distinct musketeers in ClassV0: v0, v₁, v₂, w₁!
  have hv0_in : c.v0 ∈ ClassV0 :=
    mem_filter.mpr ⟨mem_range.mpr (lt_trans c.v0_lt_q' hq'_lt), rfl⟩
  have hv₁_in : v₁ ∈ ClassV0 :=
    mem_filter.mpr ⟨mem_range.mpr (lt_trans (lt_trans hv₁_lt c.v0_lt_q') hq'_lt),
      (c.lem_sameclass_low hv₁S (lt_trans hv₁_lt c.v0_lt_q') c.v0_mem_S c.v0_lt_q').1⟩
  have hv₂_in : v₂ ∈ ClassV0 :=
    mem_filter.mpr ⟨mem_range.mpr (lt_trans (lt_trans hv₂_lt c.v0_lt_q') hq'_lt),
      (c.lem_sameclass_low hv₂S (lt_trans hv₂_lt c.v0_lt_q') c.v0_mem_S c.v0_lt_q').1⟩
  have hw₁_P : w₁ ∈ c.P := by
    by_contra hnotP
    have : w₁ ∈ c.N := mem_sdiff.mpr ⟨mem_range.mpr hw₁_lt, by simp [hnotP, hw₁_notS]⟩
    rw [hN_empty] at this; exact notMem_empty _ this
  have hw₁_in : w₁ ∈ ClassV0 := by
    refine mem_filter.mpr ⟨mem_range.mpr hw₁_lt, ?_⟩
    exact (c.lem_plus_shift (by omega) hw₁_hi hw₁_lt hw₁_P
      (by rwa [show w₁ + c.r' - c.p = v₁ by omega])).symm
  have hv₁_ne_v₂ : v₁ ≠ v₂ := by
    obtain ⟨t, ht⟩ := hr'_even; omega
  have hfour_sub : ({c.v0, v₁, v₂, w₁} : Finset ℕ) ⊆ ClassV0 := by
    intro x hx
    simp only [mem_insert, mem_singleton] at hx
    rcases hx with rfl | rfl | rfl | rfl
    · exact hv0_in
    · exact hv₁_in
    · exact hv₂_in
    · exact hw₁_in
  have hfour_card : ({c.v0, v₁, v₂, w₁} : Finset ℕ).card = 4 := by
    rw [card_insert_of_notMem (by simp; omega),
        card_insert_of_notMem (by simp; omega),
        card_insert_of_notMem (by simp; omega),
        card_singleton]
  have hle4 := Finset.card_le_card hfour_sub
  omega

private lemma contradiction (c : BeiterCtx) : False := by
  by_cases hc1 : c.v0 < c.r'
  · exact c.contradiction_case1 hc1
  · by_cases hc2 : c.v0 + c.r' < c.q'
    · exact c.contradiction_case2 (by omega) hc2
    · exact c.contradiction_case3 (by omega)

end BeiterCtx

private lemma Q3_normalized_beiter_bound {p q r : ℕ} (hp3 : 3 ≤ p) (hp_odd : Odd p)
    (hpq_lt : p < q) (hpr_lt : p < r)
    (hpq : Nat.Coprime p q) (hpr : Nat.Coprime p r) (hqr : Nat.Coprime q r)
    (hchain1 : p - invMod q p ≤ invMod r p)
    (hchain2 : invMod r p < p - invMod r p)
    (hchain3 : p - invMod r p ≤ invMod q p) (i : ℕ) :
    3 * |(Q3 p q r).coeff i| ≤ 2 * (p : ℤ) := by
  by_contra hgt
  push Not at hgt
  obtain ⟨hb_pos, hb_neg1, _⟩ :=
    bzdega_normalized_bound hp3 hpq_lt hpr_lt hpq hpr hqr hchain1 hchain2 hchain3 i
  have hcoeff_neg : (Q3 p q r).coeff i < 0 := by
    by_contra hge
    rw [abs_of_nonneg (by omega)] at hgt
    omega
  have habs : |(Q3 p q r).coeff i| = -(Q3 p q r).coeff i := abs_of_neg hcoeff_neg
  rw [habs] at hgt
  have hr3 : 3 * invMod r p < p := by omega
  have hf := zhao_zhang_formula hp3 hpq_lt (by omega : 1 < r) hpq hpr hqr (i : ℤ)
  have hci : coeffInt (Q3 p q r) (i : ℤ) = (Q3 p q r).coeff i := by unfold coeffInt; simp
  rw [hci] at hf
  set num : ℤ := (i : ℤ) + 1 + ((p * q : ℕ) : ℤ) - p - q
  set j₀ : ℕ := if num ≤ 0 then 0 else ((num + (r : ℤ) - 1) / (r : ℤ)).toNat
  have hfilt_eq : (range (p * q)).filter
      (fun m : ℕ => (i : ℤ) + 1 + ((p * q : ℕ) : ℤ) ≤ (m : ℤ) * r + p + q) =
      (range (p * q)).filter (fun m : ℕ => j₀ ≤ m) := by
    refine filter_congr fun m _ => ?_
    have hnum_def : num = (i : ℤ) + 1 + ((p * q : ℕ) : ℤ) - p - q := rfl
    by_cases hnum : num ≤ 0
    · have hj0 : j₀ = 0 := if_pos hnum
      rw [hj0]
      constructor
      · intro _; exact Nat.zero_le m
      · intro _
        have : (0 : ℤ) ≤ (m : ℤ) * r := by positivity
        linarith
    · have hj0 : j₀ = ((num + (r : ℤ) - 1) / (r : ℤ)).toNat := if_neg hnum
      rw [hj0]
      have hr_pos : (0 : ℤ) < (r : ℤ) := by omega
      have hdiv_nn : 0 ≤ (num + (r : ℤ) - 1) / (r : ℤ) :=
        Int.ediv_nonneg (by omega) hr_pos.le
      constructor
      · intro h
        have h1 : num + (r : ℤ) - 1 ≤ (m : ℤ) * (r : ℤ) + ((r : ℤ) - 1) := by linarith
        have h2 := Int.ediv_le_ediv hr_pos h1
        have h3 : ((m : ℤ) * (r : ℤ) + ((r : ℤ) - 1)) / (r : ℤ) = (m : ℤ) := by
          rw [Int.add_ediv_of_dvd_left (dvd_mul_left _ _), Int.mul_ediv_cancel _ hr_pos.ne',
              Int.ediv_eq_zero_of_lt (by omega) (by omega), add_zero]
        rw [h3] at h2
        omega
      · intro h
        have hle : (num + (r : ℤ) - 1) / (r : ℤ) ≤ (m : ℤ) := by omega
        have hdm := Int.mul_ediv_add_emod (num + (r : ℤ) - 1) (r : ℤ)
        have hmod := Int.emod_lt_of_pos (num + (r : ℤ) - 1) hr_pos
        have hmul : (r : ℤ) * ((num + (r : ℤ) - 1) / (r : ℤ)) ≤ (r : ℤ) * (m : ℤ) :=
          mul_le_mul_of_nonneg_left hle hr_pos.le
        linarith
  rw [hfilt_eq] at hf
  have hminus : 3 * (∑ m ∈ (range (p * q)).filter (fun m : ℕ => j₀ ≤ m),
      (Q2 p q).coeff m * chi p q r (i : ℤ) (m : ℤ)) < -2 * (p : ℤ) := by
    rw [← hf]; omega
  have hsum0 := zhao_zhang_sum_zero hp3 hpq_lt (by omega : 1 < r) hpq hpr hqr (i : ℤ)
  have hsplit : (∑ m ∈ (range (p * q)).filter (fun m : ℕ => m < j₀),
        (Q2 p q).coeff m * chi p q r (i : ℤ) (m : ℤ)) +
      (∑ m ∈ (range (p * q)).filter (fun m : ℕ => j₀ ≤ m),
        (Q2 p q).coeff m * chi p q r (i : ℤ) (m : ℤ)) = 0 := by
    rw [← Finset.sum_union, ← hsum0]
    · refine sum_congr ?_ fun _ _ => rfl
      ext m; simp only [mem_union, mem_filter, mem_range]; omega
    · refine Finset.disjoint_left.mpr fun m h1 h2 => ?_
      simp only [mem_filter] at h1 h2; omega
  have hplus : 2 * (p : ℤ) < 3 * (∑ m ∈ (range (p * q)).filter (fun m : ℕ => m < j₀),
      (Q2 p q).coeff m * chi p q r (i : ℤ) (m : ℤ)) := by linarith
  exact (BeiterCtx.mk p q r i j₀ hp3 hp_odd hpq_lt hpr_lt hpq hpr hqr
    hchain1 hchain2 hchain3 hr3 hminus hplus).contradiction

end CorrectedBeiter

end OMA.S_wp_sister_beiter_conjecture_Proof

theorem OMA.root : type_of% @OMA.S_wp_sister_beiter_conjecture.main := by
  intro p q r hp hq hr hp3 hpq_le hqr_le i
  open OMA.S_wp_sister_beiter_conjecture_Proof in
  by_cases heq : p = q ∨ q = r
  · exact equal_primes_bound hp hq hr hp3 heq i
  · push Not at heq
    obtain ⟨hpq_ne, hqr_ne⟩ := heq
    have hpq_lt : p < q := lt_of_le_of_ne hpq_le hpq_ne
    have hqr_lt : q < r := lt_of_le_of_ne hqr_le hqr_ne
    have hpr_lt : p < r := lt_trans hpq_lt hqr_lt
    have hpr_ne : p ≠ r := hpr_lt.ne
    have hp_odd : Odd p := hp.odd_of_ne_two (by omega)
    have hpq_cop : Nat.Coprime p q := (Nat.coprime_primes hp hq).mpr hpq_ne
    have hpr_cop : Nat.Coprime p r := (Nat.coprime_primes hp hr).mpr hpr_ne
    have hqr_cop : Nat.Coprime q r := (Nat.coprime_primes hq hr).mpr hqr_ne
    rw [← Q3_eq_cyclotomic_of_primes hp hq hr hpq_ne hpr_ne hqr_ne]
    obtain ⟨q', r', i', hq'_gt, hr'_gt, hpq', hpr', hqr', hc1, hc2, hc3, hle⟩ :=
      chain_reduction hp3 hp_odd hpq_lt hpr_lt hpq_cop hpr_cop hqr_cop i
    have hbound := Q3_normalized_beiter_bound hp3 hp_odd hq'_gt hr'_gt hpq' hpr' hqr' hc1 hc2 hc3 i'
    linarith

/-- Step H3: derived directly from the proved root statement `OMA.root`. -/
theorem OMA.solution : OMA.R_wp_sister_beiter_conjecture_R1.H3 :=
  fun p q r hp hq hr h11 => OMA.root p q r hp hq hr (by omega)
