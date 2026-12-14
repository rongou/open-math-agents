import OMAReductions.R_oeis_a280443_R1
import Mathlib

/-!
For odd M, the alternating odd-power moments on the first (M-1)/2 odd
representatives satisfy the Euler binomial recurrence modulo M. The resulting
finite signed products have integral coefficients. Clearing a common rational
denominator transfers the recurrence to arbitrarily high powers of p. Modulo p,
each block of length 2p cancels, leaving the half-period product. Interpolation
over the quadratic residues identifies its denominator and yields the coefficient
formula.
-/

namespace OMA.Euler280443

open PowerSeries

/-- All entries are divisible by p^r after a single denominator is cleared. -/
def Small (p : ℕ) (f : ℕ → ℚ) : Prop :=
  ∃ D : ℕ, D ≠ 0 ∧ ∀ r : ℕ, ∃ z : ℤ, (D : ℚ) * f r = (p : ℚ) ^ r * z

theorem small_zero (p : ℕ) : Small p (fun _ => 0) := by
  exact ⟨1, one_ne_zero, fun _ => ⟨0, by simp⟩⟩

theorem small_add {p : ℕ} {f g : ℕ → ℚ} (hf : Small p f) (hg : Small p g) :
    Small p (fun r => f r + g r) := by
  obtain ⟨D, hD, h⟩ := hf
  obtain ⟨D', hD', h'⟩ := hg
  refine ⟨D * D', Nat.mul_ne_zero hD hD', fun r => ?_⟩
  obtain ⟨z, hz⟩ := h r
  obtain ⟨z', hz'⟩ := h' r
  refine ⟨D' * z + D * z', ?_⟩
  push_cast
  linear_combination (D' : ℚ) * hz + (D : ℚ) * hz'

theorem small_smul {p : ℕ} {f : ℕ → ℚ} (hf : Small p f) (a : ℚ) :
    Small p (fun r => a * f r) := by
  obtain ⟨D, hD, h⟩ := hf
  refine ⟨a.den * D, Nat.mul_ne_zero a.den_nz hD, fun r => ?_⟩
  obtain ⟨z, hz⟩ := h r
  refine ⟨a.num * z, ?_⟩
  push_cast
  have ha := a.mul_den_eq_num
  linear_combination (D : ℚ) * f r * ha + (a.num : ℚ) * hz

theorem small_zmul {p : ℕ} {f : ℕ → ℚ} (hf : Small p f) (v : ℕ → ℤ) :
    Small p (fun r => f r * (v r : ℚ)) := by
  obtain ⟨D, hD, h⟩ := hf
  refine ⟨D, hD, fun r => ?_⟩
  obtain ⟨z, hz⟩ := h r
  refine ⟨z * v r, ?_⟩
  push_cast
  linear_combination (v r : ℚ) * hz

theorem small_sum {p : ℕ} {ι : Type*} (s : Finset ι) (f : ι → ℕ → ℚ)
    (h : ∀ i ∈ s, Small p (f i)) : Small p (fun r => ∑ i ∈ s, f i r) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using small_zero p
  | @insert i s hi ih =>
    simpa [hi] using small_add (h i (by simp))
      (ih (fun j hj => h j (by simp [hj])))

theorem small_numerator {p : ℕ} (hp : p.Prime) (q : ℚ) (v : ℕ → ℤ)
    (h : Small p (fun r => q - (v r : ℚ))) :
    ∃ r : ℕ, (p : ℤ) ∣ q.num - (q.den : ℤ) * v r := by
  obtain ⟨D, hD, h⟩ := h
  let r := D + 1
  obtain ⟨z, hz⟩ := h r
  have hclear : (D : ℤ) * (q.num - (q.den : ℤ) * v r) = (p : ℤ) ^ r * (z * q.den) := by
    exact_mod_cast (show (D : ℚ) * ((q.num : ℚ) - (q.den : ℚ) * (v r : ℚ)) =
      (p : ℚ)^r * ((z : ℚ) * (q.den : ℚ)) by
        linear_combination (q.den : ℚ) * hz - (D : ℚ) * q.mul_den_eq_num)
  refine ⟨r, ?_⟩
  by_contra hc
  have hprime : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hp
  have hcop : IsCoprime ((p : ℤ)^r) (q.num - (q.den : ℤ) * v r) :=
    (hprime.coprime_iff_not_dvd.mpr hc).pow_left
  have hdd : (p : ℤ)^r ∣ (D : ℤ) := hcop.dvd_of_dvd_mul_right ⟨_, hclear⟩
  have hdd' : p^r ∣ D := by exact_mod_cast hdd
  have big : D < p^r := by
    exact lt_of_lt_of_le (Nat.lt_two_pow_self (n := D)) (by
      calc 2 ^ D ≤ p ^ D := Nat.pow_le_pow_left hp.two_le _
           _ ≤ p ^ r := Nat.pow_le_pow_right hp.pos (by dsimp [r]; omega))
  exact (not_le_of_gt big) (Nat.le_of_dvd (Nat.pos_of_ne_zero hD) hdd')

theorem small_residue {p : ℕ} (hp : p.Prime) (q : ℚ) (v : ℕ → ℤ) (z : ZMod p)
    (h : Small p (fun r => q - (v r : ℚ))) (hv : ∀ r, (v r : ZMod p) = z) :
    (q.den : ZMod p) ≠ 0 ∧ (q.den : ZMod p) * z = (q.num : ZMod p) := by
  obtain ⟨r, hr⟩ := small_numerator hp q v h
  have he := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr hr
  push_cast at he
  rw [hv r, sub_eq_zero] at he
  refine ⟨fun hd => ?_, he.symm⟩
  have hnum : (q.num : ZMod p) = 0 := by simpa [hd] using he
  have h1 := Int.natCast_dvd.mp ((ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp hnum)
  have h2 := (ZMod.natCast_eq_zero_iff _ _).mp hd
  exact hp.not_dvd_one (q.reduced.gcd_eq_one ▸ Nat.dvd_gcd h1 h2)

theorem approx_recurrence {p : ℕ} (E c : ℕ → ℚ) (A B : ℕ → ℕ → ℤ)
    (hc0 : c 0 = 1) (hB0 : ∀ r, B r 0 = 1)
    (hc : ∀ n : ℕ, (2 * (n + 1 : ℚ)) * c (n + 1) =
      ∑ k ∈ Finset.range (n+1), (-1 : ℚ)^(k+1) * E (k+1) * c (n-k))
    (hB : ∀ r n : ℕ, (2 * (n + 1 : ℚ)) * (B r (n+1) : ℚ) =
      ∑ k ∈ Finset.range (n+1), (-1 : ℚ)^(k+1) * (A r (k+1) : ℚ) * (B r (n-k) : ℚ))
    (hA : ∀ k : ℕ, Small p (fun r => E (k+1) - (A r (k+1) : ℚ))) :
    ∀ n : ℕ, Small p (fun r => c n - (B r n : ℚ)) := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    cases n with
    | zero => simpa [hc0, hB0] using small_zero p
    | succ n =>
      let S : ℕ → ℕ → ℚ := fun k r => (-1 : ℚ)^(k+1) *
        (E (k+1) * c (n-k) - (A r (k+1) : ℚ) * (B r (n-k) : ℚ))
      have hS (k : ℕ) : Small p (S k) := by
        have h₁ := small_smul (ih (n-k) (by omega)) (E (k+1))
        have h₂ := small_zmul (hA k) (fun r => B r (n-k))
        convert small_smul (small_add h₁ h₂) ((-1 : ℚ)^(k+1)) using 1
        funext r
        dsimp [S]
        ring
      have total := small_sum (Finset.range (n+1)) S (fun k _ => hS k)
      convert small_smul total (1 / (2 * ((n : ℚ) + 1))) using 1
      funext r
      dsimp [S]
      simp_rw [mul_sub, ← mul_assoc, Finset.sum_sub_distrib]
      rw [← hc, ← hB]
      field_simp

theorem normalize_recurrence (E c : ℕ → ℚ)
    (hc : ∀ n : ℕ, 1 ≤ n → (n : ℚ) * c n =
      ∑ k ∈ Finset.Icc 1 n, (k : ℚ) * ((-1)^k * E k / (2*k : ℚ)) * c (n-k)) (n : ℕ) :
    (2 * (n+1 : ℚ)) * c (n+1) =
      ∑ k ∈ Finset.range (n+1), (-1 : ℚ)^(k+1) * E (k+1) * c (n-k) := by
  have h := hc (n+1) (by omega)
  have hI : Finset.Icc 1 (n+1) = Finset.Ico 1 (n+1+1) := by
    ext j
    simp only [Finset.mem_Icc, Finset.mem_Ico]
    omega
  rw [hI, Finset.sum_Ico_eq_sum_range] at h
  simp only [Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one] at h
  calc
    _ = 2 * (((n+1 : ℕ) : ℚ) * c (n+1)) := by push_cast; ring
    _ = _ := by
      rw [show ((n+1 : ℕ) : ℚ) = n+1 by norm_num, h, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro k hk
      simp only [Nat.add_comm 1 k, Nat.add_sub_add_right]
      field_simp

private theorem split_parity {R : Type*} [AddCommMonoid R] (f : ℕ → R) (n : ℕ) :
    ∑ i ∈ Finset.range (2*n+1), f i =
      (∑ j ∈ Finset.range (n+1), f (2*j)) + ∑ j ∈ Finset.range n, f (2*j+1) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [show 2*(n+1)+1 = (2*n+1)+1+1 by omega, Finset.sum_range_succ f,
      Finset.sum_range_succ f, ih, Finset.sum_range_succ (fun j => f (2*j)) (n+1),
      Finset.sum_range_succ (fun j => f (2*j+1)) n]
    simp only [show 2*(n+1) = 2*n+2 by omega]
    ac_rfl

theorem binom_even {R : Type*} [CommRing R] (x : R) (n : ℕ) :
    (x+1)^(2*n) + (x-1)^(2*n) =
      2 * ∑ k ∈ Finset.range (n+1), ((Nat.choose (2*n) (2*k) : ℕ) : R) * x^(2*k) := by
  have hn : (x-1)^(2*n) = (-x+1)^(2*n) := by
    rw [pow_mul, pow_mul]
    congr 1
    ring
  rw [hn, add_pow, add_pow, ← Finset.sum_add_distrib, split_parity]
  simp only [one_pow, mul_one]
  have hev (j : ℕ) : (-x)^(2*j) = x^(2*j) := by rw [pow_mul, pow_mul]; simp
  have hod (j : ℕ) : (-x)^(2*j+1) = -x^(2*j+1) := by rw [pow_succ, hev, pow_succ]; ring
  simp only [hev, hod, neg_mul, add_neg_cancel, Finset.sum_const_zero, add_zero, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i hi
  ring

def moment {R : Type*} [CommRing R] (s k : ℕ) : R :=
  (if k=0 then (-1)^s else 0) +
  2 * ∑ j ∈ Finset.range s, (-1 : R)^j * ((2*j+1 : ℕ) : R)^(2*k)

theorem moment_zero {R : Type*} [CommRing R] (s : ℕ) : (moment s 0 : R) = 1 := by
  induction s with
  | zero => simp [moment]
  | succ s ih =>
    simp only [moment, if_pos, Nat.mul_zero, pow_zero, mul_one] at ih ⊢
    rw [pow_succ, Finset.sum_range_succ]
    linear_combination ih

private theorem alternating_ends {R : Type*} [CommRing R] (f : ℕ → R) (s : ℕ) :
    ∑ j ∈ Finset.range s, (-1:R)^j * (f (j+1) + f j) = f 0 - (-1)^s * f s := by
  induction s with
  | zero => simp
  | succ s ih => rw [Finset.sum_range_succ, ih, pow_succ]; ring

theorem moment_recurrence {R : Type*} [CommRing R] (s n : ℕ) (hn : 0<n) :
    (∑ k ∈ Finset.range (n+1), ((Nat.choose (2*n) (2*k) : ℕ) : R) * moment s k) =
    (-1:R)^s * (1 - ((2*s : ℕ) : R)^(2*n)) := by
  simp only [moment, mul_add, Finset.sum_add_distrib]
  have hfirst : (∑ k ∈ Finset.range (n+1), ((Nat.choose (2*n) (2*k) : ℕ) : R) *
      (if k=0 then (-1)^s else 0)) = (-1)^s := by
    rw [Finset.sum_eq_single 0]
    · simp
    · intro k hk hk0
      simp [hk0]
    · simp
  rw [hfirst]
  have swap : (∑ k ∈ Finset.range (n+1),
        ((Nat.choose (2*n) (2*k) : ℕ) : R) * (2 * ∑ j ∈ Finset.range s,
          (-1:R)^j * ((2*j+1 : ℕ) : R)^(2*k))) =
      ∑ j ∈ Finset.range s, (-1:R)^j *
        (2 * ∑ k ∈ Finset.range (n+1),
          ((Nat.choose (2*n) (2*k) : ℕ) : R) * ((2*j+1 : ℕ) : R)^(2*k)) := by
    simp only [Finset.mul_sum]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro j hj
    apply Finset.sum_congr rfl
    intro k hk
    ring
  rw [swap]
  simp_rw [← binom_even]
  let f := fun j : ℕ => ((2*j : ℕ) : R)^(2*n)
  have he (j : ℕ) : (((2*j+1 : ℕ) : R)+1)^(2*n) + (((2*j+1 : ℕ) : R)-1)^(2*n) =
      f (j+1) + f j := by
    dsimp [f]
    push_cast
    ring_nf
  simp_rw [he]
  rw [alternating_ends]
  have h0 : f 0 = 0 := by simp [f, hn.ne']
  rw [h0]
  dsimp [f]
  ring

theorem integer_moments (E : ℕ → ℚ) (he0 : E 0 = 1)
    (he : ∀ n : ℕ, 1 ≤ n → ∑ k ∈ Finset.range (n+1),
        ((Nat.choose (2*n) (2*k) : ℕ) : ℚ) * E k = 0) :
    ∃ z : ℕ → ℤ, (∀ n, (z n : ℚ) = E n) ∧ z 0 = 1 ∧
      ∀ n : ℕ, 1 ≤ n → ∑ k ∈ Finset.range (n+1),
        ((Nat.choose (2*n) (2*k) : ℕ) : ℤ) * z k = 0 := by
  classical
  have lift (n : ℕ) : ∃ a : ℤ, (a : ℚ) = E n := by
    induction n using Nat.strong_induction_on with
    | h n ih =>
      by_cases hn : n = 0
      · exact ⟨1, by simp [hn, he0]⟩
      let g : ℕ → ℤ := fun k => if h : k < n then (ih k h).choose else 0
      have hg (k : ℕ) (hk : k ∈ Finset.range n) : (g k : ℚ) = E k := by
        dsimp [g]
        rw [dif_pos (Finset.mem_range.mp hk)]
        exact (ih k (Finset.mem_range.mp hk)).choose_spec
      refine ⟨-∑ k ∈ Finset.range n, ((Nat.choose (2*n) (2*k) : ℕ) : ℤ) * g k, ?_⟩
      have e := he n (by omega)
      rw [Finset.sum_range_succ] at e
      simp only [Nat.choose_self, Nat.cast_one, one_mul] at e
      push_cast
      rw [Finset.sum_congr rfl (fun k hk => congrArg
        (fun a : ℚ => ((Nat.choose (2*n) (2*k) : ℕ) : ℚ) * a) (hg k hk))]
      linarith
  choose z hz using lift
  refine ⟨z, hz, ?_, ?_⟩
  · exact_mod_cast ((hz 0).trans he0)
  · intro n hn
    exact_mod_cast (show (∑ k ∈ Finset.range (n+1),
      ((Nat.choose (2*n) (2*k) : ℕ) : ℚ) * (z k : ℚ)) = 0 by simpa only [hz] using he n hn)

theorem cast_moment {R : Type*} [CommRing R] (s k : ℕ) :
    ((moment s k : ℤ) : R) = moment s k := by
  unfold moment
  split_ifs <;> push_cast <;> rfl

theorem finite_moments (z : ℕ → ℤ) (hz0 : z 0 = 1)
    (hz : ∀ n : ℕ, 1 ≤ n → ∑ k ∈ Finset.range (n+1),
        ((Nat.choose (2*n) (2*k) : ℕ) : ℤ) * z k = 0) (s n : ℕ) :
    ((2*s+1 : ℕ) : ℤ) ∣ z n - (moment s n : ℤ) := by
  let M := 2*s+1
  apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ M).mp
  rw [Int.cast_sub, cast_moment, sub_eq_zero]
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases hn : n = 0
    · simp [hn, hz0, moment_zero]
    have hr := congrArg (fun a : ℤ => (a : ZMod M)) (hz n (by omega))
    push_cast at hr
    have hc : ((2*s : ℕ) : ZMod M) = -1 := by
      have e : ((2*s+1 : ℕ) : ZMod M) = 0 := ZMod.natCast_self M
      rw [Nat.cast_add, Nat.cast_one] at e
      linear_combination e
    have hs := moment_recurrence (R := ZMod M) s n (by omega)
    rw [hc, pow_mul, neg_one_sq, one_pow, sub_self, mul_zero] at hs
    rw [Finset.sum_range_succ] at hs hr
    simp only [Nat.choose_self, Nat.cast_one, one_mul] at hs hr
    have sums : (∑ k ∈ Finset.range n, ((Nat.choose (2*n) (2*k) : ℕ) : ZMod M) * (z k : ZMod M)) =
      ∑ k ∈ Finset.range n, ((Nat.choose (2*n) (2*k) : ℕ) : ZMod M) * moment s k :=
      Finset.sum_congr rfl (fun k hk => congrArg (_ * ·) (ih k (Finset.mem_range.mp hk)))
    linear_combination hr - hs - sums

def halfLength (p r : ℕ) : ℕ := (p^(2*r+1)-1)/2

theorem halfLength_eq (p r : ℕ) (hodd : Odd p) :
    2 * halfLength p r + 1 = p^(2*r+1) := by
  obtain ⟨m, hm⟩ := hodd.pow (n := 2*r+1)
  dsimp [halfLength]
  omega

theorem euler_small (p : ℕ) (hodd : Odd p) (E : ℕ → ℚ) (he0 : E 0 = 1)
    (he : ∀ n : ℕ, 1 ≤ n → ∑ k ∈ Finset.range (n+1),
      ((Nat.choose (2*n) (2*k) : ℕ) : ℚ) * E k = 0) (k : ℕ) :
    Small p (fun r => E k - ((moment (halfLength p r) k : ℤ) : ℚ)) := by
  obtain ⟨z, hco, hz0, hz⟩ := integer_moments E he0 he
  refine ⟨1, one_ne_zero, fun r => ?_⟩
  have hm := finite_moments z hz0 hz (halfLength p r) k
  rw [halfLength_eq p r hodd, Nat.cast_pow] at hm
  obtain ⟨v, hv⟩ := dvd_trans (pow_dvd_pow (p : ℤ) (by omega : r ≤ 2*r+1)) hm
  refine ⟨v, ?_⟩
  simp only [Nat.cast_one, one_mul, ← hco]
  exact_mod_cast hv

private theorem geom_mul_one {R : Type*} [CommRing R] (a : R) :
    (1 + C a * X) * (mk (fun n => (-a)^n) : PowerSeries R) = 1 := by
  ext n
  rw [add_mul, one_mul, map_add, mul_assoc, coeff_C_mul, ← pow_one (X : PowerSeries R),
    coeff_X_pow_mul', coeff_one]
  cases n with
  | zero => simp [coeff_mk]
  | succ n => simp [coeff_mk, pow_succ]; ring

noncomputable def linUnit {R : Type*} [CommRing R] (a : R) : (PowerSeries R)ˣ where
  val := 1 + C a * X
  inv := mk (fun n => (-a)^n)
  val_inv := geom_mul_one a
  inv_val := by rw [mul_comm]; exact geom_mul_one a

def squareIndex {R : Type*} [CommRing R] (j : ℕ) : R := ((2*j+1 : ℕ) : R)^2

noncomputable def altFactor {R : Type*} [CommRing R] (j : ℕ) : (PowerSeries R)ˣ :=
  if j%2=0 then (linUnit (squareIndex j))⁻¹ else linUnit (squareIndex j)

noncomputable def altProduct {R : Type*} [CommRing R] (s : ℕ) : PowerSeries R :=
  ↑(∏ j ∈ Finset.range s, (altFactor j : (PowerSeries R)ˣ))

private theorem product_zero {R : Type*} [CommRing R] (s : ℕ) :
    coeff 0 (altProduct s : PowerSeries R) = 1 := by
  rw [coeff_zero_eq_constantCoeff]
  unfold altProduct
  rw [← Units.coeHom_apply, map_prod, map_prod]
  apply Finset.prod_eq_one
  intro j hj
  unfold altFactor
  split_ifs
  · change constantCoeff (mk (fun n => (-(squareIndex j : R))^n)) = 1
    rw [← coeff_zero_eq_constantCoeff, coeff_mk, pow_zero]
  · change constantCoeff (1+C (squareIndex j : R)*X) = 1
    simp

private noncomputable def logTerm (j : ℕ) : PowerSeries ℤ :=
  C (-(-1 : ℤ)^j * squareIndex j) * ↑(linUnit (squareIndex j : ℤ))⁻¹

private theorem deriv_factor (j : ℕ) :
    derivative ℤ (↑(altFactor (R := ℤ) j) : PowerSeries ℤ) =
      logTerm j * (↑(altFactor (R := ℤ) j) : PowerSeries ℤ) := by
  let a := (squareIndex j : ℤ)
  let u := linUnit a
  have du : derivative ℤ (u : PowerSeries ℤ) = C a := by
    change derivative ℤ (1 + C a * X) = C a
    rw [map_add, derivative_one, zero_add, Derivation.leibniz]
    simp
  by_cases hj : j%2 = 0
  · have hsign : (-1 : ℤ)^j = 1 := (Nat.even_iff.mpr hj).neg_one_pow
    simp only [altFactor, if_pos hj, logTerm, hsign, neg_one_mul]
    change derivative ℤ (↑u⁻¹ : PowerSeries ℤ) = C (-a) * ↑u⁻¹ * ↑u⁻¹
    rw [derivative_inv, du, map_neg]
    ring
  · have ho : Odd j := Nat.odd_iff.mpr (by omega)
    simp only [altFactor, if_neg hj, logTerm, ho.neg_one_pow, neg_neg, one_mul]
    change derivative ℤ (u : PowerSeries ℤ) = C a * ↑u⁻¹ * ↑u
    rw [du, mul_assoc, Units.inv_mul, mul_one]

private theorem deriv_product (s : ℕ) :
    derivative ℤ (altProduct s) =
      (∑ j ∈ Finset.range s, logTerm j) * (altProduct s : PowerSeries ℤ) := by
  induction s with
  | zero => simp [altProduct]
  | succ s ih =>
    have step : (altProduct (s+1) : PowerSeries ℤ) = (altProduct s : PowerSeries ℤ) * (↑(altFactor (R := ℤ) s) : PowerSeries ℤ) := by
      simp [altProduct, Finset.prod_range_succ]
    rw [step, Derivation.leibniz, ih, deriv_factor, Finset.sum_range_succ]
    simp only [smul_eq_mul]
    ring

private theorem log_coeff (s k : ℕ) :
    2 * coeff k (∑ j ∈ Finset.range s, logTerm j) =
      (-1 : ℤ)^(k+1) * moment s (k+1) := by
  simp only [map_sum, logTerm, coeff_C_mul, moment, Nat.succ_ne_zero, if_false, zero_add,
    Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j hj
  change 2 * (-(-1:ℤ)^j * squareIndex j * coeff k (mk (fun n => (-(squareIndex j : ℤ))^n))) = _
  rw [coeff_mk, neg_pow (squareIndex j : ℤ) k]
  unfold squareIndex
  rw [pow_mul]
  ring

theorem finite_product_recurrence (s n : ℕ) :
    (2 * (n + 1 : ℤ)) * coeff (n+1) (altProduct s : PowerSeries ℤ) =
      ∑ k ∈ Finset.range (n+1), (-1:ℤ)^(k+1) * moment s (k+1) *
        coeff (n-k) (altProduct s : PowerSeries ℤ) := by
  have hd := congrArg (coeff (R := ℤ) n) (deriv_product s)
  rw [coeff_derivative, coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ
    (fun i j => coeff i (∑ k ∈ Finset.range s, logTerm k) * coeff j (altProduct s)) n] at hd
  calc
    _ = 2 * (coeff (n+1) (altProduct s : PowerSeries ℤ) * (n+1 : ℤ)) := by ring
    _ = _ := by
      rw [hd, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro k hk
      rw [← mul_assoc, log_coeff]

theorem general_product_step {R : Type*} [CommRing R] (s : ℕ) :
    (altProduct (s+1) : PowerSeries R) =
      altProduct s * (↑(altFactor (R := R) s) : PowerSeries R) := by
  simp [altProduct, Finset.prod_range_succ]

theorem map_altProduct {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S) (s : ℕ) :
    PowerSeries.map f (altProduct s) = (altProduct s : PowerSeries S) := by
  induction s with
  | zero => simp [altProduct]
  | succ s ih =>
    rw [general_product_step, map_mul, ih, general_product_step]
    congr 1
    unfold altFactor
    split_ifs
    · change PowerSeries.map f (mk (fun n => (-(squareIndex s : R))^n)) =
        mk (fun n => (-(squareIndex s : S))^n)
      ext n
      simp [coeff_map, coeff_mk, squareIndex, map_ofNat]
    · change PowerSeries.map f (1 + C (squareIndex s : R) * X) =
        1 + C (squareIndex s : S) * X
      simp [map_X, squareIndex, map_ofNat]

theorem period_factor (p j : ℕ) (ho : Odd p) :
    (altFactor (j+p) : (PowerSeries (ZMod p))ˣ) = (altFactor j)⁻¹ := by
  have ha : (squareIndex (j+p) : ZMod p) = squareIndex j := by
    simp [squareIndex, Nat.cast_add]
  obtain ⟨m, hm⟩ := ho
  by_cases hj : j%2=0
  · have hnot : (j+p)%2 ≠ 0 := by omega
    simp [altFactor, hj, hnot, ha]
  · have heven : (j+p)%2 = 0 := by omega
    simp [altFactor, hj, heven, ha]

theorem period_product (p s d : ℕ) (ho : Odd p) :
    (altProduct (s+2*p*d) : PowerSeries (ZMod p)) = altProduct s := by
  have block (a : ℕ) : (∏ i ∈ Finset.range (2*p),
        (altFactor (a+i) : (PowerSeries (ZMod p))ˣ)) = 1 := by
    rw [two_mul, Finset.prod_range_add]
    have hfun (i : ℕ) : (altFactor (a+(p+i)) : (PowerSeries (ZMod p))ˣ) =
        (altFactor (a+i))⁻¹ := by
      rw [show a+(p+i) = (a+i)+p by omega]
      exact period_factor p _ ho
    simp_rw [hfun]
    rw [Finset.prod_inv_distrib, mul_inv_cancel]
  induction d with
  | zero => simp
  | succ d ih =>
    have hstep (a : ℕ) : (altProduct (a+2*p) : PowerSeries (ZMod p)) = altProduct a := by
      simp only [altProduct, Finset.prod_range_add, block, mul_one]
    rw [Nat.mul_succ, ← Nat.add_assoc, hstep, ih]

theorem halfLength_period (p r : ℕ) (ho : Odd p) :
    ∃ d : ℕ, halfLength p r = (p-1)/2 + 2*p*d := by
  obtain ⟨m, hm⟩ := ho
  have hfour (k : ℕ) : ∃ q : ℕ, p^(2*k) = 4*q+1 := by
    induction k with
    | zero => exact ⟨0, by simp⟩
    | succ k ih =>
      obtain ⟨q, hq⟩ := ih
      refine ⟨q*p^2 + m*(m+1), ?_⟩
      rw [show 2*(k+1)=2*k+2 by omega, pow_add, hq, hm]
      ring
  obtain ⟨q, hq⟩ := hfour r
  refine ⟨q, ?_⟩
  have hh : p^(2*r+1) = 2*(m+2*p*q)+1 := by
    rw [pow_succ, hq, hm]
    ring
  rw [halfLength, hh]
  omega

theorem residue_product (p r n : ℕ) (ho : Odd p) :
    ((coeff n (altProduct (halfLength p r) : PowerSeries ℤ) : ℤ) : ZMod p) =
      coeff n (altProduct ((p-1)/2) : PowerSeries (ZMod p)) := by
  change Int.castRingHom (ZMod p) _ = _
  rw [← coeff_map, map_altProduct]
  obtain ⟨d, hd⟩ := halfLength_period p r ho
  rw [hd, period_product _ _ _ ho]

theorem fraction_product {R : Type*} [CommRing R] (t : ℕ) :
    let B : ℕ → Polynomial R := fun j => 1 + Polynomial.C (squareIndex j) * Polynomial.X
    let U := ∏ j ∈ (Finset.range t).filter (fun j => j%2=1), B j
    let D := ∏ j ∈ (Finset.range t).filter (fun j => j%2=0), B j
    (D : PowerSeries R) * altProduct t = (U : PowerSeries R) := by
  let B : ℕ → Polynomial R := fun j => 1 + Polynomial.C (squareIndex j) * Polynomial.X
  change ((∏ j ∈ (Finset.range t).filter (fun j => j%2=0), B j) : Polynomial R) *
    (altProduct t : PowerSeries R) =
      ((∏ j ∈ (Finset.range t).filter (fun j => j%2=1), B j) : Polynomial R)
  simp only [Finset.prod_filter]
  induction t with
  | zero => simp [altProduct]
  | succ t ih =>
    rw [Finset.prod_range_succ, Finset.prod_range_succ, general_product_step]
    simp only [Polynomial.coe_mul]
    have hB : ((B t : Polynomial R) : PowerSeries R) = ↑(linUnit (squareIndex t : R)) := by
      simp [B, linUnit]
    by_cases ht : t%2=0
    · have h1 : t%2≠1 := by omega
      simp only [if_pos ht, if_neg h1, Polynomial.coe_one, mul_one, altFactor]
      rw [hB, mul_mul_mul_comm, ih, Units.mul_inv, mul_one]
    · have h1 : t%2=1 := by omega
      simp only [if_neg ht, if_pos h1, Polynomial.coe_one, mul_one, altFactor]
      rw [hB, ← mul_assoc, ih]

lemma geom_coeff {R : Type*} [CommRing R] (F : PowerSeries R) (Q : Polynomial R)
    (a : R) {t : ℕ} (ht : 0 < t)
    (h : (1 - C a * X ^ t) * F = (Q : PowerSeries R)) (n : ℕ) :
    coeff n F = ∑ i ∈ Finset.range (n / t + 1), a ^ i * Q.coeff (n - i * t) := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    have eqn := congrArg (coeff (R := R) n) h
    simp only [sub_mul, one_mul, map_sub, mul_assoc, coeff_C_mul, coeff_X_pow_mul',
      Polynomial.coeff_coe] at eqn
    by_cases htn : t ≤ n
    · rw [if_pos htn] at eqn
      have sublt : n - t < n := by omega
      rw [Nat.div_eq_sub_div ht htn, Finset.sum_range_succ']
      simp only [pow_zero, zero_mul, Nat.sub_zero, one_mul]
      rw [sub_eq_iff_eq_add'.mp eqn, ih (n - t) sublt, Finset.mul_sum]
      apply congrArg (· + Q.coeff n)
      apply Finset.sum_congr rfl
      intro i hi
      rw [pow_succ, Nat.add_mul, one_mul, add_comm (i * t) t, ← Nat.sub_sub]
      ring
    · rw [if_neg htn, mul_zero, sub_zero] at eqn
      simpa [Nat.div_eq_of_lt (by omega : n < t)] using eqn

end OMA.Euler280443

namespace OMA.Euler280443.FiniteField
open Polynomial

theorem prime_half_product (p : ℕ) (hp : p.Prime) (hodd : Odd p) :
    let t := (p - 1) / 2
    let B : ℕ → Polynomial (ZMod p) := fun j =>
      1 + C (((2 * j + 1 : ℕ) : ZMod p) ^ 2) * X
    (∏ j ∈ (Finset.range t).filter (fun j => j % 2 = 0), B j) *
      (∏ j ∈ (Finset.range t).filter (fun j => j % 2 = 1), B j) =
       1 - C ((-1 : ZMod p) ^ t) * X ^ t := by
  classical
  let : Fact p.Prime := ⟨hp⟩
  let t := (p - 1) / 2
  let u := fun j : ℕ => ((2*j+1 : ℕ) : ZMod p)
  let B : ℕ → Polynomial (ZMod p) := fun j => 1 + C (u j ^ 2) * X
  change _ * _ = 1 - C ((-1 : ZMod p) ^ t) * X ^ t
  have split : (Finset.range t).filter (fun j => j % 2 = 1) =
      (Finset.range t).filter (fun j => ¬ j % 2 = 0) := by
    ext j
    simp only [Finset.mem_filter, Finset.mem_range]
    omega
  change (∏ j ∈ (Finset.range t).filter (fun j => j % 2 = 0), B j) *
    (∏ j ∈ (Finset.range t).filter (fun j => j % 2 = 1), B j) = _
  rw [split, Finset.prod_filter_mul_prod_filter_not]
  obtain ⟨m, hm⟩ := hodd
  have hp2 := hp.two_le
  have ht : 0 < t := by dsimp [t]; omega
  have hpt : 2*t = p-1 := by dsimp [t]; omega
  have value : ∀ i : Fin t, (u i).val = 2*i.val+1 := by
    intro i
    exact ZMod.val_natCast_of_lt (by omega)
  have nz : ∀ i : Fin t, u i ≠ 0 := by
    intro i hi
    have e := value i
    rw [hi, ZMod.val_zero] at e
    omega
  have hsqinj : Function.Injective (fun i : Fin t => u i ^ 2) := by
    intro i j hij
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp hij with h | h
    · have h' := congrArg ZMod.val h
      rw [value, value] at h'
      exact Fin.ext (by omega)
    · let : NeZero (u j) := ⟨nz j⟩
      have h' := congrArg ZMod.val h
      rw [value, ZMod.val_neg_of_ne_zero, value] at h'
      omega
  let x : Option (Fin t) → ZMod p
    | none => 0
    | some i => -(u i ^ 2)⁻¹
  have hx : Function.Injective x := by
    intro i j hij
    cases i with
    | none =>
      cases j with
      | none => rfl
      | some j => simp [x, nz j] at hij
    | some i =>
      cases j with
      | none => simp [x, nz i] at hij
      | some j =>
        change -(u i.val ^ 2)⁻¹ = -(u j.val ^ 2)⁻¹ at hij
        exact congrArg some (hsqinj (inv_inj.mp (neg_inj.mp hij)))
  apply Polynomial.eq_of_natDegree_lt_card_of_eval_eq _ _ hx
  · intro i
    cases i with
    | none =>
      simp [x, B, ht.ne', Polynomial.eval_prod]
    | some i =>
      have hpow : (u i.val ^ 2) ^ t = 1 := by
        rw [← pow_mul, hpt, ZMod.pow_card_sub_one_eq_one (nz i)]
      have hsign : ((-1 : ZMod p) ^ t) * (-1) ^ t = 1 := by
        rw [← mul_pow]; simp
      have hroot : (-1 : ZMod p) ^ t * (-(u i.val ^ 2)⁻¹) ^ t = 1 := by
        rw [neg_pow ((u i.val ^ 2)⁻¹) t, inv_pow, hpow, inv_one, mul_one, hsign]
      simp only [x, Polynomial.eval_prod, eval_sub, eval_one, eval_mul, eval_C,
        eval_pow, eval_X, hroot, sub_self]
      apply Finset.prod_eq_zero (Finset.mem_range.mpr i.isLt)
      simp [B, nz i]
  · have hdeg (j : ℕ) : (B j).natDegree ≤ 1 := by
      exact (natDegree_add_le _ _).trans (max_le (by simp)
        ((natDegree_C_mul_le _ _).trans (by simp)))
    have hd₁ : (∏ j ∈ Finset.range t, B j).natDegree ≤ t := calc
      _ ≤ ∑ j ∈ Finset.range t, (B j).natDegree := natDegree_prod_le _ _
      _ ≤ ∑ _j ∈ Finset.range t, 1 := Finset.sum_le_sum (fun j _ => hdeg j)
      _ = t := by simp
    have hd₂ : (1 - C ((-1 : ZMod p)^t) * X ^ t).natDegree ≤ t :=
      (natDegree_sub_le _ _).trans (max_le (by simp)
        ((natDegree_C_mul_le _ _).trans (by simp)))
    simpa using Nat.lt_succ_of_le (max_le hd₁ hd₂)

end OMA.Euler280443.FiniteField

open PowerSeries OMA.Euler280443
theorem OMA.solution : OMA.R_oeis_a280443_R1.H1 := by
  intro E c he0 he hc0 hc p n hp hodd hn
  let : Fact p.Prime := ⟨hp⟩
  let t := (p-1)/2
  let a := (-1 : ZMod p)^t
  let B : ℕ → Polynomial (ZMod p) := fun j =>
    1 + Polynomial.C (((2*j+1 : ℕ) : ZMod p)^2) * Polynomial.X
  let oddPositions := (Finset.range t).filter (fun j => j%2=1)
  let evenPositions := (Finset.range t).filter (fun j => j%2=0)
  let U := ∏ j ∈ oddPositions, B j
  let D := ∏ j ∈ evenPositions, B j
  let F : PowerSeries (ZMod p) := altProduct t
  let A := fun r j => (moment (halfLength p r) j : ℤ)
  let V := fun r j => coeff j (altProduct (halfLength p r) : PowerSeries ℤ)
  have hV0 (r : ℕ) : V r 0 = 1 := product_zero _
  have hV (r k : ℕ) : (2*(k+1 : ℚ)) * (V r (k+1) : ℚ) =
      ∑ i ∈ Finset.range (k+1), (-1:ℚ)^(i+1) * (A r (i+1) : ℚ) * (V r (k-i) : ℚ) := by
    exact_mod_cast finite_product_recurrence (halfLength p r) k
  have hsmall := approx_recurrence E c A V hc0 hV0 (normalize_recurrence E c hc) hV
    (fun k => euler_small p hodd E he0 he (k+1)) n
  have hnF := small_residue hp (c n) (fun r => V r n) (coeff n F) hsmall
    (fun r => residue_product p r n hodd)
  have hprod : (D : PowerSeries (ZMod p)) * F = ↑U := fraction_product t
  have hpoly : D*U = 1 - Polynomial.C a * Polynomial.X^t :=
    FiniteField.prime_half_product p hp hodd
  have hpoly' := congrArg (fun P : Polynomial (ZMod p) => (P : PowerSeries (ZMod p))) hpoly
  simp only [Polynomial.coe_mul, Polynomial.coe_sub, Polynomial.coe_one, Polynomial.coe_C,
    Polynomial.coe_pow, Polynomial.coe_X] at hpoly'
  have seriesEq : (1 - C a * X^t) * F = ((U^2 : Polynomial (ZMod p)) : PowerSeries (ZMod p)) := by
    rw [← hpoly', Polynomial.coe_pow, pow_two, mul_comm (D : PowerSeries (ZMod p)), mul_assoc, hprod]
  have ht : 0 < t := by
    rcases hodd with ⟨m, hm⟩
    have := hp.two_le
    dsimp [t]
    omega
  have hcoeff := geom_coeff F (U^2) a ht seriesEq n
  change ((p : ℤ) ∣ (c n).num) ↔
    (∑ i ∈ Finset.range (n/t+1), a^i * (∏ j ∈ oddPositions, B j^2).coeff (n-i*t)) = 0
  rw [Finset.prod_pow, ← hcoeff, ← ZMod.intCast_zmod_eq_zero_iff_dvd, ← hnF.2]
  exact mul_eq_zero.trans (or_iff_right hnF.1)

