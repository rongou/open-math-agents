import OMAReductions.R_OeisA249609_conjecture_R1_H2_R1_H1_R1

/-!
# Two separated powers in a row of Pascal’s triangle

Author: Ethan

Write n = 2^b m + 1 with m odd. The first column forces the weight of m
to be even. For weight two, write m = 2^d+1. The base-four blocks
T_i = (4^i-1)/3 give exact formulas for column three. They reduce the
survivors to d = 2t, b = t+r with odd r. Column two removes the diagonal,
and separate borrow calculations in column four remove all sufficiently
large b outside the class 3 modulo 4.

For larger weights, column three grows linearly in b once m fits below
4^b. A second method works at any internal gap of n. For arbitrary fixed
p > 0, s and k, affinePeriod proves eventual periodicity at column k of
row 2^j p + s. The falling factorial has signed coefficients. Encoding a
borrow with a run of ones lets us use the parent rowPeriodic lemma, even
when s is smaller than k. The first eight columns have common period 24.
This also settles the three smallest possible larger odd parts for every b.
-/

namespace OMA.R_OeisA249609_conjecture_R1_H2_R1_H1_R1_H1_R3
open OeisA249609 OMA.R_OeisA249609_conjecture_R1_H2_R1_H1_R1

lemma baseFour (j : ℕ) : 4^j = 2^(2*j) := by
  rw [pow_mul]
  rfl

lemma wBlock (x y j : ℕ) (hx : x < 4^j) :
    (Nat.digits 2 (x + 4^j*y)).count 1 = (Nat.digits 2 (x)).count 1 + (Nat.digits 2 (y)).count 1 := by
  rw [baseFour] at *
  rw [add_comm, mul_comm, count_ones_append y (2*j) x hx, add_comm]

lemma wShift (x i : ℕ) : (Nat.digits 2 (2^i*x)).count 1 = (Nat.digits 2 (x)).count 1 := by
  simpa [mul_comm] using count_ones_append x i 0 (by positivity)

lemma wSingle (x b : ℕ) (hb : 0 < b) : (Nat.digits 2 (2^b*x + 1)).count 1 = (Nat.digits 2 (x)).count 1+1 := by
  have hp : 1 < 2^b := one_lt_pow₀ (by decide) hb.ne'
  simpa [mul_comm] using count_ones_append x b 1 hp

lemma geomEq (i : ℕ) : 3*((4^i-1)/3)+1 = 4^i := by
  have hm : 4^i % 3 = 1 := by rw [Nat.pow_mod]; simp
  have h := Nat.mod_add_div (4^i) 3
  rw [hm] at h
  have he : 4^i - 1 = 3*(4^i/3) := by omega
  rw [he, Nat.mul_div_cancel_left _ (by decide : 0 < 3)]
  omega

lemma geomAdd (T : ℕ → ℕ) (hT : ∀ i, 3*T i + 1 = 4^i) (i j : ℕ) :
    T (i+j) = T i + 4^i*T j := by
  apply Nat.eq_of_mul_eq_mul_left (by decide : 0 < 3)
  apply Nat.add_right_cancel (m := 1)
  rw [hT, pow_add, ← hT j]
  linear_combination -(hT i)

lemma wGeom (T : ℕ → ℕ) (hT : ∀ i, 3*T i + 1 = 4^i) (i : ℕ) :
    (Nat.digits 2 (T i)).count 1 = i := by
  have h₀ : T 0 = 0 := by have := hT 0; norm_num at this; omega
  have h₁ : T 1 = 1 := by have := hT 1; norm_num at this; omega
  induction i with
  | zero => simp [h₀]
  | succ i ih =>
    rw [add_comm i, geomAdd T hT, h₁,
      wBlock 1 (T i) 1 (by decide), ih]
    simp

lemma wThreeGeom (T : ℕ → ℕ) (hT : ∀ i, 3*T i + 1 = 4^i) (i : ℕ) :
    (Nat.digits 2 (3*T i)).count 1 = 2*i := by
  have h := hT i
  rw [baseFour] at h
  simpa using complement (2*i) (3*T i) 0 (by simpa using h)

lemma wGeomNext (T : ℕ → ℕ) (hT : ∀ i, 3*T i + 1 = 4^i) (i : ℕ) (hi : 0 < i) :
    (Nat.digits 2 (T i+1)).count 1 = i ∧ (Nat.digits 2 (2*T i + 1)).count 1 = i+1 ∧ 2*T i+1 < 4^i := by
  obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hi.ne'
  have h : T j.succ = 1 + 4^1*T j := by
    rw [Nat.succ_eq_add_one, add_comm j, geomAdd T hT]
    have := hT 1
    norm_num at this ⊢
    omega
  have h₂ : (Nat.digits 2 (2)).count 1 = 1 := by decide
  have h₃ : (Nat.digits 2 (3)).count 1 = 2 := by decide
  constructor
  · rw [h, show 1 + 4^1*T j + 1 = 2 + 4^1*T j by ring,
        wBlock 2 (T j) 1 (by decide), h₂, wGeom T hT, add_comm]
  constructor
  · rw [h, show 2*(1 + 4^1*T j) + 1 = 3 + 4^1*(2*T j) by ring,
        wBlock 3 (2*T j) 1 (by decide), h₃, even_digits_double, wGeom T hT]
    omega
  · have := hT j.succ
    rw [h] at this ⊢
    omega

lemma highEven (T : ℕ → ℕ) (hT : ∀ i, 3*T i + 1 = 4^i)
    (q t : ℕ) (ht : 0 < t) :
    (Nat.digits 2 (T (q + 2*t) + 4^q + 4^(q+t))).count 1 = q+2*t := by
  obtain ⟨hw, _, hbound⟩ := wGeomNext T hT t ht
  have hq : T q < 4^q := by have := hT q; omega
  have he : T (q + 2*t) + 4^q + 4^(q+t) =
      T q + 4^q*((T t+1) + 4^t*(T t+1)) := by
    rw [two_mul, geomAdd T hT q, geomAdd T hT t, pow_add]
    ring
  rw [he, wBlock _ _ _ hq, wBlock _ _ _ (by omega : T t+1 < 4^t), hw, wGeom T hT]
  omega

lemma highOdd (T : ℕ → ℕ) (hT : ∀ i, 3*T i + 1 = 4^i)
    (q t : ℕ) (ht : 0 < t) :
    (Nat.digits 2 (2*T (q + 2*t + 1) + 2*4^q + 4^(q+t+1))).count 1 = q+2*t+2 := by
  obtain ⟨_, hw, hbound⟩ := wGeomNext T hT t ht
  have hq : 2*T q < 4^q := by have := hT q; omega
  have h₁ : T 1 = 1 := by have := hT 1; norm_num at this; omega
  have hlow : 4^1*(2*T t+1) < 4^(t+1) := by
    rw [add_comm t, pow_add]
    exact Nat.mul_lt_mul_of_pos_left hbound (by decide)
  have he : 2*T (q + 2*t + 1) + 2*4^q + 4^(q+t+1) =
      2*T q + 4^q*(4^1*(2*T t+1) + 4^(t+1)*(2*T t+1)) := by
    rw [show q + 2*t + 1 = q + (1+t+t) by omega, geomAdd T hT q, geomAdd T hT (1+t),
      geomAdd T hT 1 t, h₁]
    simp only [pow_add]
    ring
  rw [he, wBlock _ _ _ hq, wBlock _ _ _ hlow, even_digits_double, wGeom T hT,
    baseFour 1, wShift, hw]
  omega

lemma wSecond (b m : ℕ) :
    (Nat.digits 2 ((2^b*m+1).choose 2)).count 1 = (Nat.digits 2 (m+2^b*m^2)).count 1 := by
  have h : 2*((2^b*m+1).choose 2) = 2^b*(m+2^b*m^2) := by
    rw [mul_comm 2, Nat.choose_succ_right_eq _ 1, Nat.choose_one_right, Nat.add_sub_cancel]
    ring
  rw [← even_digits_double ((2^b*m+1).choose 2), h, wShift]

lemma thirdIdentity (x : ℕ) (hx : 0 < x) : 6*(x+1).choose 3+x=x^3 := by
  have h : (x+1).descFactorial 3 = 6*(x+1).choose 3 := by
    rw [Nat.descFactorial_eq_factorial_mul_choose]
    rfl
  rw [← h]
  simp only [Nat.descFactorial_succ, Nat.descFactorial_zero, Nat.sub_zero, mul_one,
    Nat.add_sub_cancel]
  have he : x+1-2+1=x := by omega
  linear_combination (x*(x+1))*he

lemma wThird (b m D : ℕ) (hm : 0 < m) (hd : 3*D+m = 4^b*m^3) :
    (Nat.digits 2 ((2^b*m+1).choose 3)).count 1 = (Nat.digits 2 (D)).count 1 := by
  have h : 2*((2^b*m+1).choose 3) = 2^b*D := by
    apply Nat.eq_of_mul_eq_mul_left (by decide : 0 < 3)
    apply Nat.add_right_cancel (m := 2^b*m)
    rw [← mul_assoc 3 2, show 3*2 = 6 by decide, thirdIdentity _ (by positivity)]
    rw [baseFour, mul_comm 2 b, pow_mul] at hd
    linear_combination -((2^b)*hd)
  rw [← even_digits_double ((2^b*m+1).choose 3), h, wShift]

lemma wSparse (T : ℕ → ℕ) (hT : ∀ i, 3*T i + 1 = 4^i) (b d : ℕ) :
    (Nat.digits 2 ((2^b*(2^d+1)+1).choose 3)).count 1 =
      (Nat.digits 2 (T b + 2^d*T (b+d) + 4^b*2^d + 4^b*(2^d)^2)).count 1 := by
  apply wThird b (2^d+1) _ (by positivity)
  have h := hT (b+d)
  rw [pow_add, baseFour d, mul_comm 2 d, pow_mul] at h
  linear_combination hT b + 2^d*h

lemma secondAdjacent (b : ℕ) (hb : 2 ≤ b) :
    (Nat.digits 2 ((2^b*(2^1+1)+1).choose 2)).count 1 = 4 := by
  have h : 2^1+1 < 2^b := lt_of_lt_of_le (by decide : 2^1+1 < 2^2)
    (Nat.pow_le_pow_right (by decide) hb)
  rw [wSecond, add_comm, mul_comm, count_ones_append _ _ _ h]
  decide

lemma secondDiagonal (b : ℕ) (hb : 2 ≤ b) :
    (Nat.digits 2 ((2^b*(2^b+1)+1).choose 2)).count 1 = 4 := by
  have h : 2 < 2^b := lt_of_lt_of_le (by decide : 2 < 2^2)
    (Nat.pow_le_pow_right (by decide) hb)
  have he : 2^b+1+2^b*(2^b+1)^2 = ((1*2^b+2)*2^b+2)*2^b+1 := by ring
  rw [wSecond, he, count_ones_append _ _ _ (by omega : 1 < 2^b),
    count_ones_append _ _ _ h, count_ones_append _ _ _ h]
  decide

lemma geomSplit (T : ℕ → ℕ) (hT : ∀ i, 3*T i + 1 = 4^i)
    (q r t : ℕ) (hc : r = 0 ∨ q = t) : T (q+r) = T q + 4^t*T r := by
  rcases hc with h|h
  · have h₀ : T 0 = 0 := by have := hT 0; norm_num at this; omega
    simp [h, h₀]
  · rw [h, geomAdd T hT]

-- When d = 2t, the overlapped base-four digits are all twos.
lemma sparseEven (T : ℕ → ℕ) (hT : ∀ i, 3*T i + 1 = 4^i)
    (q r t : ℕ) (ht : 0 < t) (hq : q ≤ t) (hc : r = 0 ∨ q = t) :
    (Nat.digits 2 ((2^(q+r)*(2^(2*t)+1)+1).choose 3)).count 1 = 2*q+r+2*t := by
  have hlo : T q < 4^t := lt_of_lt_of_le (by have := hT q; omega : T q < 4^q)
    (Nat.pow_le_pow_right (by decide) hq)
  have hmid : 2*T r < 4^r := by have := hT r; omega
  have he : T (q+r) + 2^(2*t)*T (q+r+2*t) + 4^(q+r)*2^(2*t) + 4^(q+r)*(2^(2*t))^2 =
      T q + 4^t*(2*T r + 4^r*(T (q + 2*t) + 4^q + 4^(q+t))) := by
    rw [geomSplit T hT q r t hc, show q+r+2*t = r+(q+2*t) by omega,
      geomAdd T hT r, ← baseFour t, pow_add 4 q r, pow_add 4 q t]
    ring
  rw [wSparse T hT, he, wBlock _ _ _ hlo, wBlock _ _ _ hmid, highEven T hT q t ht,
    even_digits_double, wGeom T hT, wGeom T hT]
  omega

-- When d = 2t+1, the overlapped base-four digits are all threes.
lemma sparseOdd (T : ℕ → ℕ) (hT : ∀ i, 3*T i + 1 = 4^i)
    (q r t : ℕ) (ht : 0 < t) (hq : q ≤ t) (hc : r = 0 ∨ q = t) :
    (Nat.digits 2 ((2^(q+r)*(2^(2*t+1)+1)+1).choose 3)).count 1 = 2*q+2*r+2*t+2 := by
  have hlo : T q < 4^t := lt_of_lt_of_le (by have := hT q; omega : T q < 4^q)
    (Nat.pow_le_pow_right (by decide) hq)
  have hmid : 3*T r < 4^r := by have := hT r; omega
  have he : T (q+r) + 2^(2*t+1)*T (q+r+(2*t+1)) + 4^(q+r)*2^(2*t+1) +
      4^(q+r)*(2^(2*t+1))^2 =
      T q + 4^t*(3*T r + 4^r*(2*T (q + 2*t + 1) + 2*4^q + 4^(q+t+1))) := by
    rw [geomSplit T hT q r t hc, show q+r+(2*t+1) = r+(q+2*t+1) by omega,
      geomAdd T hT r, pow_succ 2 (2*t), ← baseFour t, pow_add 4 q r,
      pow_succ 4 (q+t), pow_add 4 q t]
    ring
  rw [wSparse T hT, he, wBlock _ _ _ hlo, wBlock _ _ _ hmid, highOdd T hT q t ht,
    wGeom T hT, wThreeGeom T hT]
  omega

/-- Integer coefficients of the falling factorial of an affine function.
The common bound on the coefficients also handles subtraction in the late factors. -/
lemma affinePoly (m s B k : ℕ) (hm : 0 < m) (hb : m+s+k ≤ B) :
    ∃ a : ℕ → ℤ, 0 < a k ∧ (∀ i, |a i| ≤ (B:ℤ)^k) ∧
      ∀ x : ℕ, k ≤ x*m+s →
        (∑ i ∈ Finset.range (k+1), a i * (x:ℤ)^i) = ↑((x*m+s).descFactorial k) := by
  induction k with
  | zero => exact ⟨fun _ => 1, by decide, by simp, by simp⟩
  | succ k ih =>
    obtain ⟨a,ha,hw,he⟩ := ih (by omega)
    let f (i : ℕ) := if i ≤ k then a i*((s:ℤ)-k) else 0
    let g (i : ℕ) := if i = 0 then 0 else a (i-1)*(m:ℤ)
    refine ⟨fun i => f i + g i, ?_, ?_, ?_⟩
    · simp only [f, g, Nat.not_succ_le_self, ↓reduceIte, Nat.succ_ne_zero,
        Nat.add_sub_cancel, zero_add]
      exact mul_pos ha (by omega)
    · intro i
      have hf : |f i| ≤ (B:ℤ)^k*(s+k) := by
        unfold f
        split
        · rw [abs_mul]
          exact mul_le_mul (hw i) (by rw [abs_le]; omega) (abs_nonneg _) (by positivity)
        · simp only [abs_zero]
          positivity
      have hg : |g i| ≤ (B:ℤ)^k*m := by
        unfold g
        split
        · simp only [abs_zero]
          positivity
        · rw [abs_mul, abs_of_nonneg (by positivity : 0 ≤ (m:ℤ))]
          exact mul_le_mul_of_nonneg_right (hw _) (by positivity)
      calc
        _ ≤ |f i| + |g i| := abs_add_le _ _
        _ ≤ (B:ℤ)^k*(s+k)+(B:ℤ)^k*m := add_le_add hf hg
        _ ≤ _ := by
          rw [← mul_add, pow_succ]
          exact mul_le_mul_of_nonneg_left (by omega) (by positivity)
    · intro x hx
      have hf : (∑ i ∈ Finset.range (k+1+1), f i * (x:ℤ)^i) =
          (∑ i ∈ Finset.range (k+1), a i * (x:ℤ)^i)*((s:ℤ)-k) := by
        rw [Finset.sum_range_succ, Finset.sum_mul]
        have hf0 : f (k+1) = 0 := by simp [f]
        rw [hf0, zero_mul, add_zero]
        apply Finset.sum_congr rfl
        intro i hi
        rw [show f i = _ from if_pos (Nat.le_of_lt_succ (Finset.mem_range.mp hi))]
        ring
      have hg : (∑ i ∈ Finset.range (k+1+1), g i * (x:ℤ)^i) =
          (∑ i ∈ Finset.range (k+1), a i * (x:ℤ)^i)*((x:ℤ)*m) := by
        rw [Finset.sum_range_succ', Finset.sum_mul]
        have hg0 : g 0 = 0 := by simp [g]
        rw [hg0, zero_mul, add_zero]
        apply Finset.sum_congr rfl
        intro i _
        simp only [g, Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel, pow_succ]
        ring
      simp only [add_mul, Finset.sum_add_distrib, hf, hg, he x (by omega),
        Nat.descFactorial_succ, Nat.cast_mul, Nat.cast_sub (by omega : k ≤ x*m+s), Nat.cast_add]
      ring

set_option maxHeartbeats 800000 in
/-- Normalize arbitrary signed coefficients by carrying a single borrow into
the next position. The resulting digits and flags work for every padding length. -/
lemma signedBlocks (t k : ℕ) (a : ℕ → ℤ) (borrow : ℤ)
    (hb : 0 ≤ borrow ∧ borrow ≤ 1) (ha : 0 < a k)
    (hc : ∀ i, |a i| < (2:ℤ)^t) :
    ∃ ds : List (Bool × ℕ), (∀ s ∈ ds, s.2 < 2^t) ∧ ∀ w : ℕ,
      (↑(ds.foldr (fun s v => (v*2^w + (if s.1 then 2^w-1 else 0))*2^t+s.2) (0:ℕ) : ℕ) : ℤ) =
        (∑ i ∈ Finset.range (k+1), a i * ((2:ℤ)^(w+t))^i) - borrow := by
  have ht : 0 < (2:ℤ)^t := by positivity
  induction k generalizing a borrow with
  | zero =>
    have h := abs_lt.mp (hc 0)
    refine ⟨[(false, (a 0-borrow).toNat)], ?_, ?_⟩
    · simp only [List.mem_singleton, forall_eq]
      have hh : (((a 0-borrow).toNat:ℕ):ℤ) < 2^t := by omega
      exact_mod_cast hh
    · intro w
      simp [Int.toNat_of_nonneg (show 0 ≤ a 0-borrow by omega)]
  | succ k ih =>
    let c := a 0 - borrow
    let r : ℤ := if c < 0 then 1 else 0
    let u := c + r*2^t
    have h := abs_lt.mp (hc 0)
    have hr : 0 ≤ r ∧ r ≤ 1 := by unfold r; split <;> omega
    have hu : 0 ≤ u ∧ u < 2^t := by
      unfold u r
      split <;> simp only [one_mul, zero_mul] <;> unfold c at * <;> omega
    obtain ⟨ds,hd,he⟩ := ih (fun i => a (i+1)) r hr ha (fun i => hc (i+1))
    refine ⟨(decide (c < 0), u.toNat) :: ds, ?_, ?_⟩
    · intro s hs
      rcases List.mem_cons.mp hs with h | h
      · subst s
        have hh : (u.toNat:ℤ) < 2^t := by omega
        exact_mod_cast hh
      exact hd s h
    · intro w
      have hp : (1:ℕ) ≤ 2^w := Nat.one_le_two_pow
      have hfill : ((↑(if decide (c < 0) then 2^w-1 else 0 : ℕ)):ℤ) =
          r*(2^w-1) := by
        by_cases hs : c < 0 <;> simp [hs, r, Nat.cast_sub hp]
      have hshift : (∑ i ∈ Finset.range (k+1+1), a i * ((2:ℤ)^(w+t))^i) =
          (∑ i ∈ Finset.range (k+1), a (i+1) * ((2:ℤ)^(w+t))^i) * 2^(w+t) + a 0 := by
        rw [Finset.sum_range_succ', Finset.sum_mul]
        simp only [pow_zero, mul_one, pow_succ, mul_assoc]
      rw [hshift, List.foldr_cons]
      simp only [Nat.cast_add, Nat.cast_mul, he w, Int.toNat_of_nonneg hu.1]
      rw [hfill]
      simp only [Nat.cast_pow, Nat.cast_ofNat]
      unfold u c
      rw [pow_add 2 w t]
      ring

/-- At any fixed column, changing the exponent in a positive affine row
index is eventually periodic for the parity of the binary weight. -/
lemma affinePeriod (m s k t b d z l : ℕ) (hm : 0 < m) (hb : t ≤ b)
    (hkt : k ≤ 2^t) (ht : (m+s+k)^k < 2^t)
    (hd : 0 < d) (hmod : 2^l%d = 1%d) (hf : k.factorial = d*2^z) :
    isEvil ((2^b*m+s).choose k) = true ↔
      isEvil ((2^((b-t)%(l+l)+t)*m+s).choose k) = true := by
  obtain ⟨a,ha,hc,hpoly⟩ := affinePoly m s (m+s+k) k hm le_rfl
  have hac (i : ℕ) : |a i| < (2:ℤ)^t := lt_of_le_of_lt (hc i) (by exact_mod_cast ht)
  obtain ⟨ds,hdig,hpack⟩ := signedBlocks t k a 0 (by decide) ha hac
  have he (w : ℕ) : ds.foldr
      (fun p v => (v*2^w + (if p.1 then 2^w-1 else 0))*2^t+p.2) 0 =
      (2^(w+t)*m+s).descFactorial k := by
    have hk : k ≤ 2^(w+t)*m+s := by
      have hp : 2^t ≤ 2^(w+t) := Nat.pow_le_pow_right (by decide) (by omega)
      have hmul := Nat.le_mul_of_pos_right (2^(w+t)) hm
      omega
    apply Int.ofNat_inj.mp
    have h := hpoly (2^(w+t)) hk
    simp only [Nat.cast_pow, Nat.cast_ofNat] at h
    rw [hpack w, sub_zero]
    exact h
  have test (v : ℕ) (hv : t ≤ v) := rowPeriodic (fun i => 2^i*m+s)
    (a:=v) (k:=k) (t:=t) (l:=l) (d:=d) (z:=z) (ds:=ds) hv hd hmod hdig he hf
  apply (test b hb).trans
  have h := test ((b-t)%(l+l)+t) (by omega)
  simpa only [Nat.add_sub_cancel, Nat.mod_mod] using h.symm

lemma affineEight (m s b k t : ℕ) (hm : 0 < m) (hb : t ≤ b)
    (ht : (m+s+8)^8 < 2^t) (hk : k ≤ 8) :
    isEvil ((2^b*m+s).choose k) = true ↔
      isEvil ((2^((b-t)%24+t)*m+s).choose k) = true := by
  have hfac : ∀ i : Fin 9, ∃ d : Fin 316, ∃ z : Fin 8,
      0 < d.val ∧ 2^12%d.val = 1%d.val ∧ i.val.factorial = d.val*2^z.val := by
    intro i
    fin_cases i
    · exact ⟨1, 0, by decide⟩
    · exact ⟨1, 0, by decide⟩
    · exact ⟨1, 1, by decide⟩
    · exact ⟨3, 1, by decide⟩
    · exact ⟨3, 3, by decide⟩
    · exact ⟨15, 3, by decide⟩
    · exact ⟨45, 4, by decide⟩
    · exact ⟨315, 4, by decide⟩
    · exact ⟨315, 7, by decide⟩
  obtain ⟨d,z,hd,hmod,hf⟩ := hfac ⟨k,by omega⟩
  have he : 8^8 ≤ (m+s+8)^8 := Nat.pow_le_pow_left (by omega) _
  have hw : (m+s+k)^k < 2^t := by
    calc
      _ ≤ (m+s+8)^k := Nat.pow_le_pow_left (by omega) _
      _ ≤ (m+s+8)^8 := Nat.pow_le_pow_right (by omega) hk
      _ < _ := ht
  exact affinePeriod m s k t b d z 12 hm hb (by omega) hw hd hmod hf

lemma wBefore (T : ℕ → ℕ) (hT : ∀ i, 3*T i + 1 = 4^i) (i : ℕ) (hi : 0 < i) :
    (Nat.digits 2 (T i-1)).count 1+1 = i ∧ (Nat.digits 2 (2*T i-1)).count 1 = i ∧ (Nat.digits 2 (T i+2)).count 1 = i+1 ∧ T i+2 < 4^i := by
  obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hi.ne'
  have he : T j.succ = 1+4^1*T j := by
    rw [Nat.succ_eq_add_one, add_comm j, geomAdd T hT]
    have := hT 1
    norm_num at this ⊢
    omega
  have h₁ : (Nat.digits 2 (1)).count 1 = 1 := by decide
  have h₃ : (Nat.digits 2 (3)).count 1 = 2 := by decide
  have hj := hT j.succ
  rw [he] at hj ⊢
  rw [show 1 + 4^1*T j - 1 = 4^1*T j by omega,
      show 2*(1+4^1*T j)-1 = 1+4^1*(2*T j) by omega,
      show 1+4^1*T j+2 = 3+4^1*T j by omega,
      wBlock 1 _ 1 (by decide), wBlock 3 _ 1 (by decide), even_digits_double,
      baseFour 1, wShift, wGeom T hT, h₁, h₃]
  omega

lemma wComplement (i u : ℕ) (h : u < 4^i) :
    (Nat.digits 2 (4^i-(u+1))).count 1 + (Nat.digits 2 (u)).count 1 = 2*i := by
  apply complement
  rw [← baseFour]
  omega

/-- Extreme digits in the radix 2^b expansion of eight times column four,
after removal of the common factor 2^b. -/
lemma fourthLow (T : ℕ → ℕ) (hT : ∀ i, 3*T i + 1 = 4^i) (j t : ℕ)
    (ht : 0 < t) (hj : t < j) :
    ∃ a : ℕ, a < 4^j ∧ 3*a = 2*(4^j + (4^t+1)) ∧ (Nat.digits 2 (a)).count 1 = j+1 := by
  refine ⟨2*(T j+T t+1), ?_, ?_, ?_⟩
  · have h := Nat.pow_le_pow_right (by decide : 0 < 4) (show t+1 ≤ j by omega)
    rw [pow_succ] at h
    have := Nat.pow_le_pow_right (by decide : 0 < 4) (show 1 ≤ t by omega)
    have := hT j
    have := hT t
    omega
  · linear_combination 2*hT j + 2*hT t
  · obtain ⟨l,rfl⟩ := Nat.exists_eq_add_of_le hj.le
    obtain ⟨_,hw,h⟩ := wGeomNext T hT t ht
    rw [even_digits_double, geomAdd T hT, show T t + 4^t*T l + T t + 1 =
        2*T t+1 + 4^t*T l by ring, wBlock _ _ _ h, hw, wGeom T hT]
    omega

lemma fourthHigh (T : ℕ → ℕ) (hT : ∀ i, 3*T i + 1 = 4^i) (t : ℕ) (ht : 0 < t) :
    ∃ d : ℕ, 3*d+1 = (4^t+1)^4 ∧ (Nat.digits 2 (d)).count 1 = 3*t := by
  by_cases hs : t = 1
  · subst t
    exact ⟨208, by decide, by decide⟩
  let v := 2*T t + 2
  have hv : v < 4^t := by
    have h := Nat.pow_le_pow_right (by decide : 0 < 4) (show 2 ≤ t by omega)
    have := hT t
    unfold v
    omega
  have hw : (Nat.digits 2 (v)).count 1 = t := by
    unfold v
    rw [show 2*T t+2 = 2*(T t+1) by ring, even_digits_double]
    exact (wGeomNext T hT t ht).1
  refine ⟨4^t*(v + 4^t*(v + 4^t*(T t+1))), ?_, ?_⟩
  · unfold v
    linear_combination (4^t*(2 + 2*4^t + (4^t)^2)) * hT t
  · have hshift (u : ℕ) : (Nat.digits 2 (4^t*u)).count 1 = (Nat.digits 2 (u)).count 1 := by rw [baseFour, wShift]
    rw [hshift, wBlock _ _ _ hv, wBlock _ _ _ hv, hw, (wGeomNext T hT t ht).1]
    omega

lemma fourthMidEven (T : ℕ → ℕ) (hT : ∀ i, 3*T i + 1 = 4^i) (j t : ℕ)
    (ht : 0 < t) (hj : 2*t ≤ j) :
    ∃ b : ℕ, b < 4^j ∧ 3*b+(4^t+1)^2+2 = 3*4^j ∧ (Nat.digits 2 (b)).count 1+t = 2*j := by
  let v := 4^t*(T t+1)
  have h : v < 4^j := by
    apply lt_of_lt_of_le _ (Nat.pow_le_pow_right (by decide : 0 < 4) hj)
    rw [two_mul, pow_add]
    apply Nat.mul_lt_mul_of_pos_left _ (by positivity)
    have := (wGeomNext T hT t ht).2.2
    omega
  refine ⟨4^j-(v+1), by omega, ?_, ?_⟩
  · have he : 3*(v+1) = (4^t+1)^2+2 := by
      unfold v
      linear_combination 4^t*hT t
    omega
  · have hw : (Nat.digits 2 (v)).count 1 = t := by
      unfold v
      rw [baseFour, wShift, (wGeomNext T hT t ht).1]
    rw [← hw]
    exact wComplement j v h

lemma fourthMidOdd (T : ℕ → ℕ) (hT : ∀ i, 3*T i + 1 = 4^i) (j t : ℕ)
    (ht : 0 < t) (hj : 2*t ≤ j) :
    ∃ b : ℕ, b < 2*4^j ∧ 3*b+(4^t+1)^2+1 = 2*4^j ∧ (Nat.digits 2 (b)).count 1+1 = j := by
  obtain ⟨l,rfl⟩ := Nat.exists_eq_add_of_le hj
  have h := hT t
  have hp := Nat.pow_le_pow_right (by decide : 0 < 4) (show 1 ≤ t by omega)
  have hv : T t-1+1 = T t := by omega
  let b := 2*T t + 4^t*((T t-1) + 4^t*(2*T l))
  have he : 3*b+(4^t+1)^2+1 = 2*4^(2*t+l) := by
    unfold b
    rw [pow_add, two_mul t, pow_add]
    linear_combination (2+4^t)*hT t + (2*4^t*4^t)*hT l + (3*4^t)*hv
  refine ⟨b, by omega, he, ?_⟩
  unfold b
  rw [wBlock _ _ _ (by omega : 2*T t < 4^t), wBlock _ _ _ (by omega : T t-1 < 4^t),
    even_digits_double, even_digits_double, wGeom T hT, wGeom T hT]
  have hw := (wBefore T hT t ht).1
  omega

lemma borrowBlock (i s u v : ℕ) (hu : u < 4^s) (hv : v < 4^i) :
    ∃ c : ℕ, c < 4^(i+s) ∧ c+v+1 = 4^i*(u+1) ∧ (Nat.digits 2 (c)).count 1 + (Nat.digits 2 (v)).count 1 = 2*i + (Nat.digits 2 (u)).count 1 := by
  refine ⟨4^i-(v+1)+4^i*u, ?_, ?_, ?_⟩
  · rw [pow_add]
    have h := Nat.mul_le_mul_left (4^i) (show u+1 ≤ 4^s from hu)
    rw [mul_add, mul_one] at h
    omega
  · rw [mul_add, mul_one]
    omega
  · rw [wBlock _ _ _ (by omega : 4^i-(v+1) < 4^i)]
    have := wComplement i v hv
    omega

lemma radixJoin (u v i j : ℕ) (hu : u < 4^i) (hv : v < 4^j) :
    u+4^i*v < 4^(i+j) := by
  rw [pow_add]
  have h := Nat.mul_le_mul_left (4^i) (show v+1 ≤ 4^j from hv)
  rw [mul_add, mul_one] at h
  omega

lemma fourthBorrowEven (T : ℕ → ℕ) (hT : ∀ i, 3*T i + 1 = 4^i) (j t : ℕ)
    (ht : 0 < t) (hj : 3*t < j) :
    ∃ c : ℕ, c < 4^j ∧ 3*c+2*(4^t+1)^3+3 = 4^j ∧ (Nat.digits 2 (c)).count 1+3 = j := by
  obtain ⟨s,rfl⟩ := Nat.exists_eq_add_of_le hj.le
  have hs : 0 < s := by omega
  obtain ⟨_,_,hw₂,h₂⟩ := wBefore T hT t ht
  have hw₁ := (wGeomNext T hT t ht).1
  let v := T t+1 + 4^t*(T t+2 + 4^t*(T t+2))
  have h₁ : T t+1 < 4^t := by omega
  have hv : v < 4^(3*t) := by
    rw [show 3*t = t+(t+t) by omega]
    exact radixJoin _ _ _ _ h₁ (radixJoin _ _ _ _ h₂ h₂)
  have hvw : (Nat.digits 2 (v)).count 1 = 3*t+2 := by
    unfold v
    rw [wBlock _ _ _ h₁, wBlock _ _ _ h₂, hw₁, hw₂]
    omega
  have hu : T s-1 < 4^s := by have := hT s; omega
  obtain ⟨c,hc,he,hw⟩ := borrowBlock (3*t) s (T s-1) v hu hv
  refine ⟨c,hc,?_,?_⟩
  · have hs' : T s-1+1 = T s := by
      have := hT s
      have := Nat.pow_le_pow_right (by decide : 0 < 4) (show 1 ≤ s by omega)
      omega
    rw [hs'] at he
    have halg : 3*v+4^(3*t) = 2*(4^t+1)^3 := by
      unfold v
      rw [show 3*t = t*3 by omega, pow_mul]
      linear_combination (1+4^t+(4^t)^2)*hT t
    rw [pow_add]
    linear_combination 3*he + 4^(3*t)*hT s - halg
  · have := (wBefore T hT s hs).1
    omega

lemma fourthBorrowOdd (T : ℕ → ℕ) (hT : ∀ i, 3*T i + 1 = 4^i) (j t : ℕ)
    (ht : 0 < t) (hj : 3*t < j) :
    ∃ c : ℕ, c < 2*4^j ∧ 3*c+2*(4^t+1)^3+1 = 2*4^j ∧ (Nat.digits 2 (c)).count 1+2 = j+3*t := by
  obtain ⟨s,rfl⟩ := Nat.exists_eq_add_of_le hj.le
  have hs : 0 < s := by omega
  have ht2 : 2 < 4^t := lt_of_lt_of_le (by decide : 2 < 4^1)
    (Nat.pow_le_pow_right (by decide) ht)
  let v := 0+4^t*(2+4^t*2)
  have hv : v < 4^(3*t) := by
    rw [show 3*t = t+(t+t) by omega]
    exact radixJoin _ _ _ _ (by omega : 0 < 4^t) (radixJoin _ _ _ _ ht2 ht2)
  have hvw : (Nat.digits 2 (v)).count 1 = 2 := by
    unfold v
    rw [wBlock _ _ _ (by omega : 0 < 4^t), wBlock _ _ _ ht2]
    decide
  have hu : 2*T s-1 < 4^s := by have := hT s; omega
  obtain ⟨c,hc,he,hw⟩ := borrowBlock (3*t) s (2*T s-1) v hu hv
  refine ⟨c,by omega,?_,?_⟩
  · have hs' : 2*T s-1+1 = 2*T s := by
      have := hT s
      have := Nat.pow_le_pow_right (by decide : 0 < 4) (show 1 ≤ s by omega)
      omega
    rw [hs'] at he
    have halg : 3*v+2*4^(3*t)+2 = 2*(4^t+1)^3 := by
      unfold v
      rw [show 3*t = t*3 by omega, pow_mul]
      ring
    rw [pow_add]
    linear_combination 3*he + (2*4^(3*t))*hT s - halg
  · have := (wBefore T hT s hs).2.1
    omega

lemma fourthIdentity (y : ℕ) (hy : 2 ≤ y) :
    24*(y+1).choose 4+2*y^3+y^2 = y^4+2*y := by
  have h := thirdIdentity y (by omega)
  have h₄ := Nat.choose_succ_right_eq (y+1) 3
  have he : y+1-3+2 = y := by omega
  linear_combination 6*h₄ + (6*(y+1).choose 3)*he + y*h - 2*h

lemma wFourth (m e X a b c d i j : ℕ) (hm : 2 ≤ m) (hx : X = 2^e)
    (la : a < X) (lb : b < X) (lc : c < X)
    (ha : 3*a = 2*m+X*i) (hb : 3*b+m^2+i = X*j)
    (hc : 3*c+2*m^3+j = X) (hd : 3*d+1 = m^4) :
    (Nat.digits 2 ((X*m+1).choose 4)).count 1 = (Nat.digits 2 (a)).count 1 + ((Nat.digits 2 (b)).count 1 + ((Nat.digits 2 (c)).count 1 + (Nat.digits 2 (d)).count 1)) := by
  let D := a+X*(b+X*(c+X*d))
  have hp : 0 < X := by rw [hx]; positivity
  have h : 3*D+2*X^2*m^3+X*m^2 = X^3*m^4+2*m := by
    unfold D
    linear_combination ha + X*hb + X^2*hc + X^3*hd
  have he : 8*(X*m+1).choose 4 = X*D := by
    have hm' : 2 ≤ X*m := le_trans hm (Nat.le_mul_of_pos_left _ hp)
    apply Nat.eq_of_mul_eq_mul_left (by decide : 0 < 3)
    linear_combination fourthIdentity (X*m) hm' - X*h
  have join (u v : ℕ) (hu : u < X) : (Nat.digits 2 (u+X*v)).count 1 = (Nat.digits 2 (u)).count 1+(Nat.digits 2 (v)).count 1 := by
    rw [hx] at hu ⊢
    rw [add_comm, mul_comm, count_ones_append _ _ _ hu, add_comm]
  have shift (z : ℕ) : (Nat.digits 2 (X*z)).count 1 = (Nat.digits 2 (z)).count 1 := by rw [hx, wShift]
  have sh8 (z : ℕ) : (Nat.digits 2 (8*z)).count 1 = (Nat.digits 2 (z)).count 1 := wShift z 3
  rw [← sh8 ((X*m+1).choose 4), he, shift]
  unfold D
  rw [join _ _ la, join _ _ lb, join _ _ lc]

/-- The even and odd lifts of the separated fourth column have exact weights. -/
lemma sparseFourthEven (T : ℕ → ℕ) (hT : ∀ i, 3*T i + 1 = 4^i)
    (t j : ℕ) (ht : 0 < t) (hj : 3*t < j) :
    (Nat.digits 2 ((2^(2*j)*(4^t+1)+1).choose 4)).count 1 + 2 = 4*j+2*t := by
  obtain ⟨a,la,ha,wa⟩ := fourthLow T hT j t ht (by omega)
  obtain ⟨b,lb,hb,wb⟩ := fourthMidEven T hT j t ht (by omega)
  obtain ⟨c,lc,hc,wc⟩ := fourthBorrowEven T hT j t ht hj
  obtain ⟨d,hd,wd⟩ := fourthHigh T hT t ht
  have hm : 2 ≤ 4^t+1 := by have : 0 < 4^t := (by positivity); omega
  rw [← baseFour j, wFourth (4^t+1) (2*j) (4^j) a b c d 2 3 hm (baseFour j)
    la lb lc (by rw [ha]; ring) (by rw [hb]; ring) hc hd]
  omega

lemma sparseFourthOdd (T : ℕ → ℕ) (hT : ∀ i, 3*T i + 1 = 4^i)
    (t j : ℕ) (ht : 0 < t) (hj : 3*t < j) :
    (Nat.digits 2 ((2^(2*j+1)*(4^t+1)+1).choose 4)).count 1 + 2 = 3*j+6*t := by
  obtain ⟨a,la,ha,wa⟩ := fourthLow T hT j t ht (by omega)
  obtain ⟨b,lb,hb,wb⟩ := fourthMidOdd T hT j t ht (by omega)
  obtain ⟨c,lc,hc,wc⟩ := fourthBorrowOdd T hT j t ht hj
  obtain ⟨d,hd,wd⟩ := fourthHigh T hT t ht
  have hm : 2 ≤ 4^t+1 := by have : 0 < 4^t := (by positivity); omega
  have hx : 2*4^j = 2^(2*j+1) := by rw [pow_succ, baseFour, mul_comm]
  rw [← hx, wFourth (4^t+1) (2*j+1) (2*4^j) a b c d 1 1 hm hx
    (by omega) lb lc (by rw [ha]; ring) (by rw [hb]; ring) hc hd]
  omega

lemma fourthPass (t b : ℕ) (ht : 0 < t) (hb : 6*t+2 ≤ b) (hmod : b%4 ≠ 3) :
    isEvil ((2^b*(2^(2*t)+1)+1).choose 4) = true := by
  let T (i : ℕ) := (4^i-1)/3
  rw [isEvil, beq_iff_eq, ← baseFour t]
  let j := b/2
  have hj : 3*t < j := by unfold j; omega
  rcases (show b = 2*j ∨ b = 2*j+1 by unfold j; omega) with h|h
  · rw [h]
    have := sparseFourthEven T geomEq t j ht hj
    omega
  · rw [h]
    have := sparseFourthOdd T geomEq t j ht hj
    omega

lemma residueCube (m : ℕ) (hm : 0 < m) :
    ∃ u r q : ℕ, 0 < u ∧ u ≤ 3 ∧ (u=3 ↔ m%3=0) ∧ 3*r+u = m ∧ 3*q+u = m^3 := by
  have hp : m^3%3 = m%3 := by
    rw [Nat.pow_mod]
    have hh := Nat.mod_lt m (by decide : 0 < 3)
    generalize m%3 = a at *
    interval_cases a <;> decide
  have hm3 : 0 < m^3 := by positivity
  have e := Nat.mod_add_div (m-1) 3
  have e' := Nat.mod_add_div (m^3-1) 3
  refine ⟨(m-1)%3+1,(m-1)/3,(m^3-1)/3,?_⟩
  omega

/-- Once m fits below 4^i, shifting it by one extra bit inserts a base-four digit
in the quotient for column three. It contributes one bit, or two if m is a multiple of three. -/
lemma thirdGrowth (m i l : ℕ) (hm : 0 < m) (hi : m ≤ 4^i) :
    (Nat.digits 2 ((2^(i+l)*m+1).choose 3)).count 1 =
      (Nat.digits 2 ((2^i*m+1).choose 3)).count 1 + (if m%3=0 then 2*l else l) := by
  let T (j : ℕ) := (4^j-1)/3
  have hT : ∀ j, 3*T j+1 = 4^j := geomEq
  obtain ⟨u,r,q,hu,hu',hm3,hr,hq⟩ := residueCube m hm
  let v := T i*u-r
  have hl : 3*v+m = 4^i*u ∧ v < 4^i := by
    unfold v
    have := hT i
    rcases (show u=1 ∨ u=2 ∨ u=3 by omega) with h|h|h <;> subst u <;> omega
  have huT : u*T l < 4^l ∧ (Nat.digits 2 (u*T l)).count 1 = (if m%3=0 then 2*l else l) := by
    have h := hT l
    rcases (show u=1 ∨ u=2 ∨ u=3 by omega) with he|he|he
    · subst u
      rw [one_mul, wGeom T hT, if_neg (by omega)]
      omega
    · subst u
      rw [even_digits_double, wGeom T hT, if_neg (by omega)]
      omega
    · subst u
      rw [wThreeGeom T hT, if_pos (by omega)]
      omega
  have hbase : 3*(v+4^i*q)+m = 4^i*m^3 := by
    linear_combination hl.1 + 4^i*hq
  have hlift : 3*(v+4^i*(u*T l+4^l*q))+m = 4^(i+l)*m^3 := by
    rw [pow_add]
    linear_combination hl.1 + (4^i*u)*hT l + (4^i*4^l)*hq
  rw [wThird _ _ _ hm hlift, wThird _ _ _ hm hbase,
    wBlock _ _ _ hl.2, wBlock _ _ _ huT.1, wBlock _ _ _ hl.2, huT.2]
  omega

lemma wSecondCarry (b m : ℕ) :
    (Nat.digits 2 ((2^b*m+1).choose 2)).count 1 = (Nat.digits 2 (m^2+m/2^b)).count 1+(Nat.digits 2 (m%2^b)).count 1 := by
  have he : m+2^b*m^2 = (m^2+m/2^b)*2^b+m%2^b := by
    rw [add_mul, add_assoc, Nat.div_add_mod']
    ring
  rw [wSecond, he, count_ones_append _ _ _ (Nat.mod_lt _ (by positivity))]

lemma wThirdQuot (b m : ℕ) (hm : 0 < m) :
    (Nat.digits 2 ((2^b*m+1).choose 3)).count 1 = (Nat.digits 2 ((4^b*m^3-m)/3)).count 1 := by
  apply wThird _ _ _ hm
  obtain ⟨u,r,q,_,_,_,hr,hq⟩ := residueCube m hm
  have hmq : m ≤ m^3 := by simpa using
    (Nat.pow_le_pow_right hm (by decide : 1 ≤ 3))
  have h : 3*(4^b*(q-r)+(4^b-1)/3*m)+m = 4^b*m^3 := by
    have he : q-r+r=q := by omega
    linear_combination (3*4^b)*he + 4^b*hq - 4^b*hr + m*geomEq b
  have he : 4^b*m^3-m = 3*(4^b*(q-r)+(4^b-1)/3*m) := by omega
  rw [he, Nat.mul_div_cancel_left _ (by decide : 0 < 3), h]

lemma wZero (x : ℕ) (h : (Nat.digits 2 (x)).count 1 = 0) : x = 0 := by
  induction x using Nat.strong_induction_on with
  | h x ih =>
    by_cases hx : x = 0
    · exact hx
    rw [half] at h
    have hh := ih (x/2) (by omega) (by omega)
    omega

lemma stripOne (x : ℕ) (hx : 1 < x) (ho : Odd x) :
    ∃ b m : ℕ, 0 < b ∧ Odd m ∧ x = 2^b*m+1 := by
  obtain ⟨b,m,hm,h⟩ := Nat.exists_eq_two_pow_mul_odd (show x-1 ≠ 0 by omega)
  refine ⟨b,m,?_,hm,by omega⟩
  by_contra! hb
  have hb' : b = 0 := by omega
  rw [hb', pow_zero, one_mul] at h
  have hh := Nat.odd_iff.mp hm
  have hx' := Nat.odd_iff.mp ho
  omega

lemma twoOnes (m : ℕ) (ho : Odd m) (hw : (Nat.digits 2 (m)).count 1 = 2) :
    ∃ d : ℕ, 0 < d ∧ m = 2^d+1 := by
  have hm : 1 < m := by
    by_contra! h
    interval_cases m <;> simp at hw
  obtain ⟨d,u,hd,hu,rfl⟩ := stripOne m hm ho
  rw [wSingle u d hd, half u] at hw
  have hh := Nat.odd_iff.mp hu
  have := wZero (u/2) (by omega)
  have hu1 : u = 1 := by omega
  exact ⟨d, hd, by rw [hu1, mul_one]⟩

lemma evilParity (x : ℕ) : isEvil x = false ↔ (Nat.digits 2 (x)).count 1%2 = 1 := by
  simp [isEvil]

lemma rowSize (e c : ℕ) (hc : 1 < c) (hbound : c ≤ 2^e) (hodd : Odd c)
    (hfirst : isEvil (2^(e+1)-c) = false) :
    7 < 2^(e+1)-c ∧ Odd (2^(e+1)-c) := by
  have ho := Nat.odd_iff.mp hodd
  have he : 3 ≤ e := by
    by_contra! h
    interval_cases e <;> norm_num at hbound
    · omega
    · omega
    · have : c = 3 := by omega
      subst c
      exact (by decide : isEvil (2^(2+1)-3) ≠ false) hfirst
  have := Nat.pow_le_pow_right (by decide : 0 < 2) he
  rw [pow_succ, Nat.odd_iff]
  omega

set_option maxRecDepth 12000 in
set_option maxHeartbeats 2000000 in
lemma test15At1 (b : ℕ) (hl : 1 ≤ b) (hu : b ≤ 3) :
    ∃ k : ℕ, 1 ≤ k ∧ k ≤ 8 ∧ isEvil ((2^b*15+1).choose k) = true := by
  interval_cases b
  · refine ⟨4, by decide, by decide, ?_⟩
    rw [Nat.choose_eq_descFactorial_div_factorial]
    decide +kernel
  · refine ⟨2, by decide, by decide, ?_⟩
    rw [Nat.choose_eq_descFactorial_div_factorial]
    decide +kernel
  · refine ⟨4, by decide, by decide, ?_⟩
    rw [Nat.choose_eq_descFactorial_div_factorial]
    decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 2000000 in
lemma test27At1 (b : ℕ) (hl : 1 ≤ b) (hu : b ≤ 4) :
    ∃ k : ℕ, 1 ≤ k ∧ k ≤ 8 ∧ isEvil ((2^b*27+1).choose k) = true := by
  interval_cases b
  · refine ⟨3, by decide, by decide, ?_⟩
    rw [Nat.choose_eq_descFactorial_div_factorial]
    decide +kernel
  · refine ⟨2, by decide, by decide, ?_⟩
    rw [Nat.choose_eq_descFactorial_div_factorial]
    decide +kernel
  · refine ⟨2, by decide, by decide, ?_⟩
    rw [Nat.choose_eq_descFactorial_div_factorial]
    decide +kernel
  · refine ⟨3, by decide, by decide, ?_⟩
    rw [Nat.choose_eq_descFactorial_div_factorial]
    decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 2000000 in
lemma test23At1 (b : ℕ) (hl : 1 ≤ b) (hu : b ≤ 8) :
    ∃ k : ℕ, 1 ≤ k ∧ k ≤ 8 ∧ isEvil ((2^b*23+1).choose k) = true := by
  interval_cases b
  · refine ⟨6, by decide, by decide, ?_⟩
    rw [Nat.choose_eq_descFactorial_div_factorial]
    decide +kernel
  · refine ⟨2, by decide, by decide, ?_⟩
    rw [Nat.choose_eq_descFactorial_div_factorial]
    decide +kernel
  · refine ⟨5, by decide, by decide, ?_⟩
    rw [Nat.choose_eq_descFactorial_div_factorial]
    decide +kernel
  · refine ⟨2, by decide, by decide, ?_⟩
    rw [Nat.choose_eq_descFactorial_div_factorial]
    decide +kernel
  · refine ⟨4, by decide, by decide, ?_⟩
    rw [Nat.choose_eq_descFactorial_div_factorial]
    decide +kernel
  · refine ⟨3, by decide, by decide, ?_⟩
    rw [Nat.choose_eq_descFactorial_div_factorial]
    decide +kernel
  · refine ⟨4, by decide, by decide, ?_⟩
    rw [Nat.choose_eq_descFactorial_div_factorial]
    decide +kernel
  · refine ⟨3, by decide, by decide, ?_⟩
    rw [Nat.choose_eq_descFactorial_div_factorial]
    decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 2000000 in
lemma test23At9 (b : ℕ) (hl : 9 ≤ b) (hu : b ≤ 16) :
    ∃ k : ℕ, 1 ≤ k ∧ k ≤ 8 ∧ isEvil ((2^b*23+1).choose k) = true := by
  interval_cases b
  · refine ⟨5, by decide, by decide, ?_⟩
    rw [Nat.choose_eq_descFactorial_div_factorial]
    decide +kernel
  · refine ⟨3, by decide, by decide, ?_⟩
    rw [Nat.choose_eq_descFactorial_div_factorial]
    decide +kernel
  · refine ⟨4, by decide, by decide, ?_⟩
    rw [Nat.choose_eq_descFactorial_div_factorial]
    decide +kernel
  · refine ⟨3, by decide, by decide, ?_⟩
    rw [Nat.choose_eq_descFactorial_div_factorial]
    decide +kernel
  · refine ⟨8, by decide, by decide, ?_⟩
    rw [Nat.choose_eq_descFactorial_div_factorial]
    decide +kernel
  · refine ⟨3, by decide, by decide, ?_⟩
    rw [Nat.choose_eq_descFactorial_div_factorial]
    decide +kernel
  · refine ⟨5, by decide, by decide, ?_⟩
    rw [Nat.choose_eq_descFactorial_div_factorial]
    decide +kernel
  · refine ⟨3, by decide, by decide, ?_⟩
    rw [Nat.choose_eq_descFactorial_div_factorial]
    decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 2000000 in
lemma test23At17 (b : ℕ) (hl : 17 ≤ b) (hu : b ≤ 24) :
    ∃ k : ℕ, 1 ≤ k ∧ k ≤ 8 ∧ isEvil ((2^b*23+1).choose k) = true := by
  interval_cases b
  · refine ⟨4, by decide, by decide, ?_⟩
    rw [Nat.choose_eq_descFactorial_div_factorial]
    decide +kernel
  · refine ⟨3, by decide, by decide, ?_⟩
    rw [Nat.choose_eq_descFactorial_div_factorial]
    decide +kernel
  · refine ⟨5, by decide, by decide, ?_⟩
    rw [Nat.choose_eq_descFactorial_div_factorial]
    decide +kernel
  · refine ⟨3, by decide, by decide, ?_⟩
    rw [Nat.choose_eq_descFactorial_div_factorial]
    decide +kernel
  · refine ⟨4, by decide, by decide, ?_⟩
    rw [Nat.choose_eq_descFactorial_div_factorial]
    decide +kernel
  · refine ⟨3, by decide, by decide, ?_⟩
    rw [Nat.choose_eq_descFactorial_div_factorial]
    decide +kernel
  · refine ⟨7, by decide, by decide, ?_⟩
    rw [Nat.choose_eq_descFactorial_div_factorial]
    decide +kernel
  · refine ⟨3, by decide, by decide, ?_⟩
    rw [Nat.choose_eq_descFactorial_div_factorial]
    decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 2000000 in
lemma test23At25 (b : ℕ) (hl : 25 ≤ b) (hu : b ≤ 32) :
    ∃ k : ℕ, 1 ≤ k ∧ k ≤ 8 ∧ isEvil ((2^b*23+1).choose k) = true := by
  interval_cases b
  · refine ⟨4, by decide, by decide, ?_⟩
    rw [Nat.choose_eq_descFactorial_div_factorial]
    decide +kernel
  · refine ⟨3, by decide, by decide, ?_⟩
    rw [Nat.choose_eq_descFactorial_div_factorial]
    decide +kernel
  · refine ⟨5, by decide, by decide, ?_⟩
    rw [Nat.choose_eq_descFactorial_div_factorial]
    decide +kernel
  · refine ⟨3, by decide, by decide, ?_⟩
    rw [Nat.choose_eq_descFactorial_div_factorial]
    decide +kernel
  · refine ⟨4, by decide, by decide, ?_⟩
    rw [Nat.choose_eq_descFactorial_div_factorial]
    decide +kernel
  · refine ⟨3, by decide, by decide, ?_⟩
    rw [Nat.choose_eq_descFactorial_div_factorial]
    decide +kernel
  · refine ⟨7, by decide, by decide, ?_⟩
    rw [Nat.choose_eq_descFactorial_div_factorial]
    decide +kernel
  · refine ⟨3, by decide, by decide, ?_⟩
    rw [Nat.choose_eq_descFactorial_div_factorial]
    decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 2000000 in
lemma test23At33 (b : ℕ) (hl : 33 ≤ b) (hu : b ≤ 40) :
    ∃ k : ℕ, 1 ≤ k ∧ k ≤ 8 ∧ isEvil ((2^b*23+1).choose k) = true := by
  interval_cases b
  · refine ⟨4, by decide, by decide, ?_⟩
    rw [Nat.choose_eq_descFactorial_div_factorial]
    decide +kernel
  · refine ⟨3, by decide, by decide, ?_⟩
    rw [Nat.choose_eq_descFactorial_div_factorial]
    decide +kernel
  · refine ⟨5, by decide, by decide, ?_⟩
    rw [Nat.choose_eq_descFactorial_div_factorial]
    decide +kernel
  · refine ⟨3, by decide, by decide, ?_⟩
    rw [Nat.choose_eq_descFactorial_div_factorial]
    decide +kernel
  · refine ⟨4, by decide, by decide, ?_⟩
    rw [Nat.choose_eq_descFactorial_div_factorial]
    decide +kernel
  · refine ⟨3, by decide, by decide, ?_⟩
    rw [Nat.choose_eq_descFactorial_div_factorial]
    decide +kernel
  · refine ⟨6, by decide, by decide, ?_⟩
    rw [Nat.choose_eq_descFactorial_div_factorial]
    decide +kernel
  · refine ⟨3, by decide, by decide, ?_⟩
    rw [Nat.choose_eq_descFactorial_div_factorial]
    decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 2000000 in
lemma test23At41 (b : ℕ) (hl : 41 ≤ b) (hu : b ≤ 48) :
    ∃ k : ℕ, 1 ≤ k ∧ k ≤ 8 ∧ isEvil ((2^b*23+1).choose k) = true := by
  interval_cases b
  · refine ⟨4, by decide, by decide, ?_⟩
    rw [Nat.choose_eq_descFactorial_div_factorial]
    decide +kernel
  · refine ⟨3, by decide, by decide, ?_⟩
    rw [Nat.choose_eq_descFactorial_div_factorial]
    decide +kernel
  · refine ⟨5, by decide, by decide, ?_⟩
    rw [Nat.choose_eq_descFactorial_div_factorial]
    decide +kernel
  · refine ⟨3, by decide, by decide, ?_⟩
    rw [Nat.choose_eq_descFactorial_div_factorial]
    decide +kernel
  · refine ⟨4, by decide, by decide, ?_⟩
    rw [Nat.choose_eq_descFactorial_div_factorial]
    decide +kernel
  · refine ⟨3, by decide, by decide, ?_⟩
    rw [Nat.choose_eq_descFactorial_div_factorial]
    decide +kernel
  · refine ⟨7, by decide, by decide, ?_⟩
    rw [Nat.choose_eq_descFactorial_div_factorial]
    decide +kernel
  · refine ⟨3, by decide, by decide, ?_⟩
    rw [Nat.choose_eq_descFactorial_div_factorial]
    decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 2000000 in
lemma test23At49 (b : ℕ) (hl : 49 ≤ b) (hu : b ≤ 56) :
    ∃ k : ℕ, 1 ≤ k ∧ k ≤ 8 ∧ isEvil ((2^b*23+1).choose k) = true := by
  interval_cases b
  · refine ⟨4, by decide, by decide, ?_⟩
    rw [Nat.choose_eq_descFactorial_div_factorial]
    decide +kernel
  · refine ⟨3, by decide, by decide, ?_⟩
    rw [Nat.choose_eq_descFactorial_div_factorial]
    decide +kernel
  · refine ⟨5, by decide, by decide, ?_⟩
    rw [Nat.choose_eq_descFactorial_div_factorial]
    decide +kernel
  · refine ⟨3, by decide, by decide, ?_⟩
    rw [Nat.choose_eq_descFactorial_div_factorial]
    decide +kernel
  · refine ⟨4, by decide, by decide, ?_⟩
    rw [Nat.choose_eq_descFactorial_div_factorial]
    decide +kernel
  · refine ⟨3, by decide, by decide, ?_⟩
    rw [Nat.choose_eq_descFactorial_div_factorial]
    decide +kernel
  · refine ⟨7, by decide, by decide, ?_⟩
    rw [Nat.choose_eq_descFactorial_div_factorial]
    decide +kernel
  · refine ⟨3, by decide, by decide, ?_⟩
    rw [Nat.choose_eq_descFactorial_div_factorial]
    decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 2000000 in
lemma test23At57 (b : ℕ) (hl : 57 ≤ b) (hu : b ≤ 64) :
    ∃ k : ℕ, 1 ≤ k ∧ k ≤ 8 ∧ isEvil ((2^b*23+1).choose k) = true := by
  interval_cases b
  · refine ⟨4, by decide, by decide, ?_⟩
    rw [Nat.choose_eq_descFactorial_div_factorial]
    decide +kernel
  · refine ⟨3, by decide, by decide, ?_⟩
    rw [Nat.choose_eq_descFactorial_div_factorial]
    decide +kernel
  · refine ⟨5, by decide, by decide, ?_⟩
    rw [Nat.choose_eq_descFactorial_div_factorial]
    decide +kernel
  · refine ⟨3, by decide, by decide, ?_⟩
    rw [Nat.choose_eq_descFactorial_div_factorial]
    decide +kernel
  · refine ⟨4, by decide, by decide, ?_⟩
    rw [Nat.choose_eq_descFactorial_div_factorial]
    decide +kernel
  · refine ⟨3, by decide, by decide, ?_⟩
    rw [Nat.choose_eq_descFactorial_div_factorial]
    decide +kernel
  · refine ⟨6, by decide, by decide, ?_⟩
    rw [Nat.choose_eq_descFactorial_div_factorial]
    decide +kernel
  · refine ⟨3, by decide, by decide, ?_⟩
    rw [Nat.choose_eq_descFactorial_div_factorial]
    decide +kernel

lemma test23 (b : ℕ) (hb : 0 < b) :
    ∃ k : ℕ, 1 ≤ k ∧ k ≤ 8 ∧ isEvil ((2^b*23+1).choose k) = true := by
  have small (i : ℕ) (hi : 1 ≤ i) (hi' : i ≤ 64) :
      ∃ k : ℕ, 1 ≤ k ∧ k ≤ 8 ∧ isEvil ((2^i*23+1).choose k) = true := by
    by_cases h1 : i ≤ 8
    · exact test23At1 i (by omega) h1
    by_cases h9 : i ≤ 16
    · exact test23At9 i (by omega) h9
    by_cases h17 : i ≤ 24
    · exact test23At17 i (by omega) h17
    by_cases h25 : i ≤ 32
    · exact test23At25 i (by omega) h25
    by_cases h33 : i ≤ 40
    · exact test23At33 i (by omega) h33
    by_cases h41 : i ≤ 48
    · exact test23At41 i (by omega) h41
    by_cases h49 : i ≤ 56
    · exact test23At49 i (by omega) h49
    by_cases h57 : i ≤ 64
    · exact test23At57 i (by omega) h57
    omega
  by_cases h : b < 41
  · exact small b hb (by omega)
  obtain ⟨k,hk,hk',hw⟩ := small ((b-41)%24+41) (by omega) (by omega)
  exact ⟨k,hk,hk',(affineEight 23 1 b k 41 (by decide) (by omega) (by decide) hk').mpr hw⟩

lemma secondSeparated (b m : ℕ) (h : m < 2^b) :
    (Nat.digits 2 ((2^b*m+1).choose 2)).count 1 = (Nat.digits 2 (m^2)).count 1+(Nat.digits 2 (m)).count 1 := by
  rw [wSecondCarry, Nat.div_eq_of_lt h, Nat.mod_eq_of_lt h, add_zero]

lemma smallDense (m b : ℕ) (hb : 0 < b) (ho : Odd m)
    (hw : 4 ≤ (Nat.digits 2 (m)).count 1) (hp : (Nat.digits 2 (m)).count 1%2 = 0) (hm : m < 29) :
    ∃ k : ℕ, 1 ≤ k ∧ k ≤ 8 ∧ isEvil ((2^b*m+1).choose k) = true := by
  have h : m = 15 ∨ m = 23 ∨ m = 27 := by
    have hcheck : ∀ i : Fin 29, i.val%2=1 → 4 ≤ (Nat.digits 2 (i.val)).count 1 → (Nat.digits 2 (i.val)).count 1%2=0 →
        i.val=15 ∨ i.val=23 ∨ i.val=27 := by decide +kernel
    exact hcheck ⟨m,hm⟩ (Nat.odd_iff.mp ho) hw hp
  rcases h with h|h|h <;> subst m
  · by_cases h : b < 4
    · exact test15At1 b hb (by omega)
    have hh : 15 < 2^b := lt_of_lt_of_le (by decide : 15 < 2^4)
      (Nat.pow_le_pow_right (by decide) (by omega))
    refine ⟨2,by decide,by decide,?_⟩
    rw [isEvil, secondSeparated _ _ hh]
    decide
  · exact test23 b hb
  · by_cases h : b < 5
    · exact test27At1 b hb (by omega)
    have hh : 27 < 2^b := lt_of_lt_of_le (by decide : 27 < 2^5)
      (Nat.pow_le_pow_right (by decide) (by omega))
    refine ⟨2,by decide,by decide,?_⟩
    rw [isEvil, secondSeparated _ _ hh]
    decide

set_option maxRecDepth 12000 in
set_option maxHeartbeats 600000 in
lemma sparseShape (b d : ℕ) (hb : 0 < b) (hd : 0 < d)
    (hn : 7 < 2^b*(2^d+1)+1)
    (h₂ : isEvil ((2^b*(2^d+1)+1).choose 2) = false)
    (h₃ : isEvil ((2^b*(2^d+1)+1).choose 3) = false)
    (h₄ : isEvil ((2^b*(2^d+1)+1).choose 4) = false) :
    ∃ t r : ℕ, 2 ≤ t ∧ Odd r ∧ r ≠ t ∧ (t+r < 6*t+2 ∨ (t+r)%4 = 3) ∧
      b = t+r ∧ d = 2*t := by
  rw [evilParity] at h₂ h₃
  have h1 : d ≠ 1 := by
    intro h
    subst d
    have hb' : 2 ≤ b := by
      by_contra! h
      have he : b = 1 := by omega
      rw [he] at hn
      norm_num at hn
    rw [secondAdjacent b hb'] at h₂
    omega
  have hdiag : d ≠ b := by
    intro h
    subst d
    rw [secondDiagonal b (by omega)] at h₂
    omega
  let t := d/2
  let q := min b t
  let r := b-q
  let T (i : ℕ) := (4^i-1)/3
  have ht : 0 < t := by unfold t; omega
  have hq : q ≤ t := min_le_right _ _
  have hc : r=0 ∨ q=t := by unfold r q; omega
  have he : b = q+r := by unfold r q; omega
  have he' : d = 2*t := by
    by_contra h
    have ho : d = 2*t+1 := by unfold t at *; omega
    rw [he, ho, sparseOdd T geomEq q r t ht hq hc] at h₃
    omega
  rw [he, he', sparseEven T geomEq q r t ht hq hc] at h₃
  have hr : Odd r := Nat.odd_iff.mpr (by omega)
  have hqt : q = t := by omega
  have hh : b < 6*t+2 ∨ b%4 = 3 := by
    by_contra! hn'
    rw [he', fourthPass t b ht hn'.1 hn'.2] at h₄
    contradiction
  have ht' : 2 ≤ t := by
    by_contra! hlt
    have hs : d = 2 := by omega
    rw [hs] at h₄
    rcases (show b=4 ∨ b=6 by omega) with h|h <;> rw [h] at h₄
    all_goals
      rw [Nat.choose_eq_descFactorial_div_factorial] at h₄
      revert h₄
      decide +kernel
  exact ⟨t,r,ht',hr,by omega,by omega,by omega,he'⟩

/-- Sparse survivors. The two exponents are t+r and 3t+r. -/
def H1 : Prop := ∀ t r : ℕ, 2 ≤ t → Odd r → r ≠ t →
  (t+r < 6*t+2 ∨ (t+r)%4 = 3) →
  let n := 2^(t+r)*(2^(2*t)+1)+1
  isEvil (n.choose 4) = false →
  ∃ k, 5 ≤ k ∧ k ≤ n/2 ∧ isEvil (n.choose k) = true

/-- At least five set bits. The odd part m of n-1 reaches or exceeds 4^b.
The first eight columns have no uniformly separated decomposition to use. -/
def H2 : Prop := ∀ e c b m : ℕ, 1 < c → c ≤ 2^e → Odd c → 2^(e+1) ≤ c*(c+1) →
  0 < b → Odd m → 29 ≤ m → 4^b ≤ m →
  let n := 2^b*m+1
  let w (x : ℕ) := (Nat.digits 2 (x)).count 1
  n+c = 2^(e+1) → 4 ≤ w m → w m%2 = 0 →
  (w (m^2+m/2^b) + w (m%2^b))%2 = 1 → w ((4^b*m^3-m)/3)%2 = 1 →
  (∀ j p s : ℕ, 0 < p → n = 2^j*p+s → 2^j ≤ (p+s+8)^8) →
  ∃ k, 4 ≤ k ∧ k ≤ n/2 ∧ isEvil (n.choose k) = true

/-- The odd part m of n-1 fits below 4^b. The single test of column three
at exponent i determines all surviving shifts for this m. -/
def H3 : Prop := ∀ e c b m : ℕ, 1 < c → c ≤ 2^e → Odd c → 2^(e+1) ≤ c*(c+1) →
  0 < b → Odd m → 29 ≤ m → m < 4^b →
  let n := 2^b*m+1
  let w (x : ℕ) := (Nat.digits 2 (x)).count 1
  let i := Nat.log 4 m + 1
  n+c = 2^(e+1) → 4 ≤ w m → w m%2 = 0 →
  (w (m^2+m/2^b) + w (m%2^b))%2 = 1 →
  (w ((2^i*m+1).choose 3) + (if m%3=0 then 0 else b-i))%2 = 1 →
  (∀ j p s : ℕ, 0 < p → n = 2^j*p+s → 2^j ≤ (p+s+8)^8) →
  ∃ k, 4 ≤ k ∧ k ≤ n/2 ∧ isEvil (n.choose k) = true

/-- A wide gap anywhere in the binary expansion. At fixed p and s there
are only 24 representatives on which to check the first eight columns. -/
def H4 : Prop := ∀ e c j p s : ℕ, 1 < c → c ≤ 2^e → Odd c → 2^(e+1) ≤ c*(c+1) →
  0 < p → (p+s+8)^8 < 2^j →
  let n := 2^j*p+s
  let t := Nat.log 2 ((p+s+8)^8)+1
  let n₀ := 2^((j-t)%24+t)*p+s
  n+c = 2^(e+1) → 5 ≤ (Nat.digits 2 (n)).count 1 →
  (∀ k, 1 ≤ k → k ≤ 8 → isEvil (n₀.choose k) = false) →
  ∃ k, 9 ≤ k ∧ k ≤ n/2 ∧ isEvil (n.choose k) = true

lemma inRow (n k : ℕ) (hlo : 1 ≤ k) (hhi : k ≤ n) (he : isEvil (n.choose k) = true) :
    ∃ k ∈ List.range' 1 n, isEvil (n.choose k) = true :=
  ⟨k, List.mem_range'_1.mpr ⟨hlo,by omega⟩, he⟩

lemma wideGap (h : H4) (e c j p s : ℕ) (hc : 1 < c) (hb : c ≤ 2^e)
    (ho : Odd c) (hlarge : 2^(e+1) ≤ c*(c+1)) (hp : 0 < p)
    (hg : (p+s+8)^8 < 2^j) (he : 2^j*p+s+c = 2^(e+1))
    (hw : 5 ≤ (Nat.digits 2 (2^j*p+s)).count 1) (hsize : 7 < 2^j*p+s) :
    ∃ k ∈ List.range' 1 (2^j*p+s), isEvil ((2^j*p+s).choose k) = true := by
  let t := Nat.log 2 ((p+s+8)^8)+1
  have ht : t ≤ j := (Nat.log_lt_iff_lt_pow (by decide : 1 < 2) (by positivity)).mpr hg
  have hwidth : (p+s+8)^8 < 2^t := Nat.lt_pow_succ_log_self (by decide) _
  by_cases hit : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 8 ∧
      isEvil ((2^((j-t)%24+t)*p+s).choose k) = true
  · obtain ⟨k,hl,hu,hk⟩ := hit
    exact inRow _ k hl (by omega) ((affineEight p s j k t hp ht hwidth hu).mpr hk)
  obtain ⟨k,hl,hu,hk⟩ := h e c j p s hc hb ho hlarge hp hg he hw (by
    intro k hl hu
    exact Bool.eq_false_iff.mpr (fun h' => hit ⟨k,hl,hu,h'⟩))
  exact inRow _ k (by omega) (by omega) hk

lemma denseCases (h₂ : H2) (h₃ : H3) (h₄ : H4) (e c b m : ℕ)
    (hc : 1 < c) (hb : c ≤ 2^e) (ho : Odd c) (hlarge : 2^(e+1) ≤ c*(c+1))
    (hb' : 0 < b) (hm : Odd m) (he : 2^b*m+1+c = 2^(e+1))
    (hweight : 4 ≤ (Nat.digits 2 (m)).count 1) (hpar : (Nat.digits 2 (m)).count 1%2=0) (hn : 7 < 2^b*m+1)
    (hfail₂ : isEvil ((2^b*m+1).choose 2) = false)
    (hfail₃ : isEvil ((2^b*m+1).choose 3) = false) :
    ∃ k ∈ List.range' 1 (2^b*m+1), isEvil ((2^b*m+1).choose k) = true := by
  by_cases hsmall : m < 29
  · obtain ⟨k,hl,hu,hk⟩ := smallDense m b hb' hm hweight hpar hsmall
    exact inRow _ _ hl (by omega) hk
  have hm' : 0 < m := by omega
  by_cases hg : ∀ j p s : ℕ, 0 < p → 2^b*m+1 = 2^j*p+s → 2^j ≤ (p+s+8)^8
  · rw [evilParity, wSecondCarry] at hfail₂
    rw [evilParity] at hfail₃
    by_cases hfit : 4^b ≤ m
    · rw [wThirdQuot b m hm'] at hfail₃
      obtain ⟨k,hl,hu,hk⟩ := h₂ e c b m hc hb ho hlarge hb' hm (by omega) hfit he
        hweight hpar hfail₂ hfail₃ hg
      exact inRow _ k (by omega) (by omega) hk
    · let i := Nat.log 4 m+1
      have hi : i ≤ b := (Nat.log_lt_iff_lt_pow (by decide : 1 < 4) hm'.ne').mpr (by omega)
      have hw := thirdGrowth m i (b-i) hm' (Nat.lt_pow_succ_log_self (by decide) _).le
      rw [Nat.add_sub_of_le hi] at hw
      rw [hw] at hfail₃
      obtain ⟨k,hl,hu,hk⟩ := h₃ e c b m hc hb ho hlarge hb' hm (by omega) (by omega) he
        hweight hpar hfail₂ (by
          change ((Nat.digits 2 ((2^i*m+1).choose 3)).count 1 + (if m%3=0 then 0 else b-i))%2 = 1
          by_cases hm3 : m%3=0
          · rw [if_pos hm3] at hfail₃ ⊢
            clear hw
            omega
          · rw [if_neg hm3] at hfail₃ ⊢
            exact hfail₃) hg
      exact inRow _ k (by omega) (by omega) hk
  · push Not at hg
    obtain ⟨j,p,s,hp,heq,ht⟩ := hg
    have hw : 5 ≤ (Nat.digits 2 (2^b*m+1)).count 1 := by rw [wSingle _ _ hb']; omega
    rw [heq] at he hw hn ⊢
    exact wideGap h₄ e c j p s hc hb ho hlarge hp ht he hw hn

theorem main : H1 → H2 → H3 → H4 → OMA.R_OeisA249609_conjecture_R1_H2_R1_H1_R1.H1 := by
  intro h₁ h₂ h₃ h₄ e c hc hb ho hlarge hfirst
  obtain ⟨hn,hnodd⟩ := rowSize e c hc hb ho hfirst
  have he : 2^(e+1)-c+c = 2^(e+1) := by rw [pow_succ]; omega
  obtain ⟨b,m,hb',hm,heq⟩ := stripOne (2^(e+1)-c) (by omega) hnodd
  rw [heq] at hn he hfirst ⊢
  rw [evilParity, wSingle m b hb'] at hfirst
  have hpar : (Nat.digits 2 (m)).count 1%2=0 := by omega
  have hpos : 0 < (Nat.digits 2 (m)).count 1 := by
    by_contra! h
    have := wZero m (by omega)
    have := Nat.odd_iff.mp hm
    omega
  by_cases hit₂ : isEvil ((2^b*m+1).choose 2) = true
  · exact inRow _ 2 (by decide) (by omega) hit₂
  by_cases hit₃ : isEvil ((2^b*m+1).choose 3) = true
  · exact inRow _ 3 (by decide) (by omega) hit₃
  have hit₂ := Bool.eq_false_iff.mpr hit₂
  have hit₃ := Bool.eq_false_iff.mpr hit₃
  by_cases hs : (Nat.digits 2 (m)).count 1 = 2
  · obtain ⟨d,hd,hmd⟩ := twoOnes m hm hs
    subst m
    by_cases hit₄ : isEvil ((2^b*(2^d+1)+1).choose 4) = true
    · exact inRow _ 4 (by decide) (by omega) hit₄
    have hit₄ := Bool.eq_false_iff.mpr hit₄
    obtain ⟨t,r,ht,hr,hrt,hres,hb'',hd'⟩ := sparseShape b d hb' hd hn hit₂ hit₃ hit₄
    subst b d
    obtain ⟨k,hl,hu,hk⟩ := h₁ t r ht hr hrt hres hit₄
    exact inRow _ k (by omega) (by omega) hk
  · exact denseCases h₂ h₃ h₄ e c b m hc hb ho hlarge hb' hm he
      (by omega) hpar hn hit₂ hit₃

end OMA.R_OeisA249609_conjecture_R1_H2_R1_H1_R1_H1_R3
