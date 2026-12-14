import OMAReductions.R_mo_491762_R1

-- Credit: @longvvy

/-!
The leading coefficient of the row at degree m is the Franel number
F m divided by (m!)². We prove the ratio bounds for F by a weighted
Pascal identity. Shifting one index on the antidiagonal then expresses
the leading Turán coefficient in terms of a square and a nonnegative
sum of differences of adjacent Franel products.
-/

open Finset Polynomial OMA.S_mo_491762 OMA.R_mo_491762_R1
open scoped fwdDiff

namespace FranelGap

def B (n i : ℕ) : ℤ := n.choose i
def F (n : ℕ) : ℤ := ∑ i ∈ range (n+1), B n i ^ 3

lemma Bpos {i n : ℕ} (h : i ≤ n) : 0 < B n i := by
  unfold B
  exact_mod_cast Nat.choose_pos h

lemma Fpos (n : ℕ) : 0 < F n := by
  apply sum_pos _ (by simp)
  intro i hi
  exact pow_pos (Bpos (Nat.le_of_lt_succ (mem_range.mp hi))) _

lemma Bstep (n i : ℕ) : ((i:ℤ)+1) * B (n+1) (i+1) = (n+1:ℤ) * B n i := by
  unfold B
  rw [mul_comm, mul_comm ((n:ℤ)+1)]
  exact_mod_cast (show (n+1).choose (i+1) * (i+1) = n.choose i * (n+1) by
    by_cases hi : i ≤ n
    · rw [Nat.choose_succ_succ', add_mul, Nat.choose_succ_right_eq, ← mul_add]
      congr 1
      omega
    · rw [Nat.choose_eq_zero_of_lt (show n+1 < i+1 by omega),
        Nat.choose_eq_zero_of_lt (by omega : n < i), zero_mul, zero_mul])

def P (n i : ℤ) := (n+1)^2 + 3*i*(n+1+2*i)

lemma split_cube (n i : ℕ) (hi : i ≤ n) :
    (n+1:ℤ)^2 * B (n+1) (i+1)^3 =
      P n ((n:ℤ)-i) * B n i ^ 3 + P n (i+1) * B n (i+1)^3 := by
  have h : ((i:ℤ)+1) * B n (i+1) = ((n:ℤ)-i) * B n i := by
    rw [mul_comm, mul_comm ((n:ℤ)-i), ← Nat.cast_sub hi]
    unfold B
    exact_mod_cast Nat.choose_succ_right_eq n i
  have e : B (n+1) (i+1) = B n i + B n (i+1) := by simp [B, Nat.choose_succ_succ']
  rw [e]
  unfold P
  linear_combination 3 * (((i:ℤ)+1+3*(n-i:ℤ))*B n i^2 +
    ((i:ℤ)+1-(n-i:ℤ))*B n i*B n (i+1) -
    (3*((i:ℤ)+1)+(n-i:ℤ))*B n (i+1)^2) * h

lemma pascal_sum (n : ℕ) :
    (n+1:ℤ)^2 * F (n+1) =
      ∑ i ∈ range (n+1), (P n ((n:ℤ)-i) + P n i) * B n i^3 := by
  unfold F
  rw [mul_sum, sum_range_succ']
  simp only [add_mul, sum_add_distrib]
  have h := sum_congr (s₁ := range (n+1)) rfl
    (fun i hi => split_cube n i (Nat.le_of_lt_succ (mem_range.mp hi)))
  rw [sum_add_distrib] at h
  rw [h, sum_range_succ' (fun i => P n i * B n i ^ 3)]
  rw [sum_range_succ (fun i => P n (↑i+1) * B n (i+1) ^ 3)]
  simp [B, P, Nat.choose_succ_self]
  ring

lemma third_moment (n : ℕ) :
    ∑ i ∈ range (n+1+1), (i:ℤ)^3 * B (n+1) i ^ 3 =
      (n+1:ℤ)^3 * F n := by
  rw [sum_range_succ', F, mul_sum]
  simp only [Nat.cast_zero, zero_pow (by decide : 3 ≠ 0), zero_mul, add_zero,
    Nat.cast_add, Nat.cast_one, ← mul_pow, Bstep]

lemma recurrence (n : ℕ) (hn : 0 < n) :
    (n+1:ℤ)^2 * F (n+1) =
    (7*n*((n:ℤ)+1)+2) * F n + 8*(n:ℤ)^2 * F (n-1) := by
  have mom : ∑ i ∈ range (n+1), (i:ℤ)^3 * B n i ^ 3 = (n:ℤ)^3 * F (n-1) := by
    obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
    simpa using third_moment k
  have rev : ∑ i ∈ range (n+1), ((n:ℤ)-i)^3 * B n i ^ 3 = (n:ℤ)^3 * F (n-1) := by
    rw [← mom, ← sum_range_reflect (fun i => (i:ℤ)^3 * B n i ^ 3)]
    apply sum_congr rfl
    intro i hi
    have h := Nat.le_of_lt_succ (mem_range.mp hi)
    simp [B, Nat.choose_symm h, Nat.cast_sub h]
  apply mul_left_cancel₀ (show (n:ℤ) ≠ 0 by positivity)
  rw [pascal_sum, mul_add, show (n:ℤ) * (8*(n:ℤ)^2 * F (n-1)) =
    4*((n:ℤ)^3 * F (n-1)) + 4*((n:ℤ)^3 * F (n-1)) by ring]
  conv_rhs =>
    rhs
    lhs
    rw [← mom]
  conv_rhs =>
    rhs
    rhs
    rw [← rev]
  unfold F
  simp only [mul_sum, ← sum_add_distrib]
  apply sum_congr rfl
  intro i _
  unfold P
  ring

/-- Consecutive intervals for F(n+1)/F(n) meet at their endpoints. -/
lemma ratios (n : ℕ) :
    8*(n:ℤ)*F n ≤ (n+1:ℤ)*F (n+1) ∧
    (n+2:ℤ)*F (n+1) ≤ 8*(n+1:ℤ)*F n := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases hn : n < 2
    · interval_cases n <;> decide
    have h := ih (n-1) (by omega)
    rw [Nat.sub_add_cancel (by omega : 1 ≤ n), Nat.cast_sub (by omega : 1 ≤ n),
      Nat.cast_one] at h
    have e := recurrence n (by omega)
    have hn' : 2 ≤ (n:ℤ) := by omega
    have hF := Fpos n
    constructor
    · apply le_of_mul_le_mul_left _ (show 0 < (n:ℤ)+1 by positivity)
      linear_combination -e + (n:ℤ) * h.2 + 2 * hF.le
    · apply le_of_mul_le_mul_left _
        (show 0 < ((n:ℤ)-1)*((n:ℤ)+1)^2 by
          have : 0 < (n:ℤ)-1 := by omega
          positivity)
      have r : 0 ≤ (5*(n:ℤ)^2-4*n-4)*F n :=
        mul_nonneg (by nlinarith) hF.le
      linear_combination (((n:ℤ)-1)*(n+2)) * e + ((n:ℤ)+2)*n^2 * h.1 + r

lemma ordered {i j : ℕ} (h : j ≤ i) : F i * F (j+1) ≤ F (i+1) * F j := by
  rcases h.eq_or_lt with rfl | h'
  · exact le_of_eq (mul_comm ..)
  have hij : ((j:ℤ)+1)*((i:ℤ)+1) ≤ i*((j:ℤ)+2) := by linarith
  apply le_of_mul_le_mul_left _ (show 0 < ((i:ℤ)+1)*((j:ℤ)+2) by positivity)
  have fi := Fpos i
  have fj := Fpos j
  linear_combination ((i:ℤ)+1)*F i * (ratios j).2 + 8*F i*F j * hij +
    ((j:ℤ)+2)*F j * (ratios i).1

def W (m i j : ℕ) := B m i ^ 2 * F i * F j

lemma Wswap {i j m : ℕ} (h : i+j=m) : W m j i = W m i j := by
  unfold W B
  rw [Nat.choose_symm_of_eq_add h.symm]
  ring

def drift (m : ℕ) (p : ℕ × ℕ) : ℤ :=
  (p.1:ℤ)^2 * ((p.1:ℤ)-p.2-1) * W m p.1 p.2

/-- Shifting i down by one absorbs i² into the binomial coefficient.
Pairing the two orders of the remaining indices exposes the ratio inequality. -/
lemma drift_nonneg (m : ℕ) : 0 ≤ ∑ p ∈ antidiagonal m, drift m p := by
  cases m with
  | zero => simp [drift]
  | succ n =>
    let t (p : ℕ × ℕ) := drift (n+1) (p.1+1,p.2)
    rw [Finset.Nat.sum_antidiagonal_succ, show drift (n+1) (0,n+1) = 0 by simp [drift],
      zero_add]
    change 0 ≤ ∑ p ∈ antidiagonal n, t p
    suffices 0 ≤ ∑ p ∈ antidiagonal n, (t p + t p.swap) by
      rw [sum_add_distrib, Finset.Nat.sum_antidiagonal_swap] at this
      omega
    apply sum_nonneg
    rintro ⟨i,j⟩ hij
    have h : i+j=n := mem_antidiagonal.mp hij
    have sym : B n j = B n i := by unfold B; rw [Nat.choose_symm_of_eq_add h.symm]
    have eq (u v : ℕ) : t (u,v) =
        ((n+1:ℤ)*B n u)^2 * (((u:ℤ)-v) * (F (u+1)*F v)) := by
      simp only [t, drift, W, Nat.cast_add, Nat.cast_one]
      rw [← Bstep]
      ring
    change 0 ≤ t (i,j) + t (j,i)
    rw [eq, eq, sym, ← mul_add]
    apply mul_nonneg (sq_nonneg _)
    rw [show (j:ℤ)-i = -((i:ℤ)-j) by ring, neg_mul, ← sub_eq_add_neg, ← mul_sub,
      mul_comm (F (j+1))]
    rcases le_total j i with hji | hij
    · exact mul_nonneg (by omega) (sub_nonneg.mpr (ordered hji))
    · apply mul_nonneg_of_nonpos_of_nonpos (by omega)
      rw [mul_comm (F (i+1)), mul_comm (F i)]
      exact sub_nonpos.mpr (ordered hij)

def term (m : ℕ) (p : ℕ × ℕ) : ℤ :=
  (2*(p.2:ℤ)*(2*p.2-1) - 4*(p.1:ℤ)*p.2) * W m p.1 p.2

/-- After symmetrization, m times the sum of the terms is four times
the sum of the drifts plus the weighted sum of (i-j)². -/
lemma weighted_pos (m : ℕ) (hm : 0 < m) :
    0 < ∑ p ∈ antidiagonal m, term m p := by
  let sqTerm (p : ℕ × ℕ) := ((p.1:ℤ)-p.2)^2 * W m p.1 p.2
  have hs : 0 < ∑ p ∈ antidiagonal m, sqTerm p := by
    refine sum_pos' ?_ ⟨(m,0), by simp, ?_⟩
    · rintro ⟨i,j⟩ _
      exact mul_nonneg (sq_nonneg _) (mul_nonneg
        (mul_nonneg (sq_nonneg _) (Fpos i).le) (Fpos j).le)
    · simp only [sqTerm, Nat.cast_zero, sub_zero, W]
      exact mul_pos (by positivity) (mul_pos
        (mul_pos (pow_pos (Bpos le_rfl) _) (Fpos m)) (Fpos 0))
  have he : (m:ℤ) * ∑ p ∈ antidiagonal m, (term m p + term m p.swap) =
      4 * ∑ p ∈ antidiagonal m, (drift m p + drift m p.swap) +
      2 * ∑ p ∈ antidiagonal m, sqTerm p := by
    rw [mul_sum, mul_sum, mul_sum, ← sum_add_distrib]
    apply sum_congr rfl
    rintro ⟨i,j⟩ hp
    have h : i+j=m := mem_antidiagonal.mp hp
    simp only [term, drift, sqTerm, Prod.swap_prod_mk, Wswap h]
    subst m
    push_cast
    ring
  rw [sum_add_distrib, sum_add_distrib, Finset.Nat.sum_antidiagonal_swap,
    Finset.Nat.sum_antidiagonal_swap] at he
  have hd := drift_nonneg m
  by_contra! hn
  have hz := mul_nonpos_of_nonneg_of_nonpos (Int.natCast_nonneg m) (add_nonpos hn hn)
  linarith

/-- A constant forward difference of order d. -/
def Top (f : ℕ → ℤ) (d : ℕ) (z : ℤ) : Prop :=
  (fwdDiff 1)^[d] f = fun _ => z

lemma Top.const_mul {g : ℕ → ℤ} {q : ℕ} {b : ℤ} (hg : Top g q b) (a : ℤ) :
    Top ((fun _ => a) * g) q (a*b) := by
  have h : (fun _ : ℕ => a) * g = a • g := by ext; simp
  unfold Top at *
  rw [h, fwdDiff_iter_const_smul, hg]
  ext
  simp

lemma Top.mul {f g : ℕ → ℤ} {p q : ℕ} {u v : ℤ} (hf : Top f p u) (hg : Top g q v) :
    Top (f*g) (p+q) (B (p+q) p * u * v) := by
  induction p generalizing f q g with
  | zero =>
    have h : f = fun _ => u := hf
    simpa [h, B] using hg.const_mul u
  | succ p ih =>
    induction q generalizing g with
    | zero =>
      have h : g = fun _ => v := hg
      rw [mul_comm, h, Nat.add_zero]
      simpa [B, mul_comm] using hf.const_mul v
    | succ q ihq =>
      have hs : Top (fun x => g (x+1)) (q+1) v := by
        unfold Top at *
        funext x
        rw [fwdDiff_iter_comp_add, hg]
      have ht : Top (fwdDiff 1 f) p u := by
        unfold Top at hf ⊢
        rwa [← Function.iterate_succ_apply]
      have hu : Top (fwdDiff 1 g) q v := by
        unfold Top at hg ⊢
        rwa [← Function.iterate_succ_apply]
      have a₁ := ih ht hs
      have a₂ := ihq hu
      rw [show p+(q+1)=p+1+q by omega] at a₁
      have prodRule : fwdDiff 1 (f*g) =
          fwdDiff 1 f * (fun x => g (x+1)) + f * fwdDiff 1 g := by
        funext x
        simp only [fwdDiff, Pi.add_apply, Pi.mul_apply]
        ring
      unfold Top at a₁ a₂ ⊢
      rw [show p+1+(q+1)=p+1+q+1 by omega, Function.iterate_succ_apply,
        prodRule, fwdDiff_iter_add, a₁, a₂]
      funext x
      simp only [Pi.add_apply, B, Nat.choose_succ_succ', Nat.cast_add]
      ring

abbrev fac (n : ℕ) : ℤ := n.factorial

lemma fac_pos (n : ℕ) : 0 < fac n := by
  unfold fac
  exact_mod_cast Nat.factorial_pos n

lemma fac_split {i j m : ℕ} (h : i+j=m) : B m i * fac i * fac j = fac m := by
  subst m
  unfold B fac
  rw [Nat.choose_symm_add]
  exact_mod_cast Nat.add_choose_mul_factorial_mul_factorial i j

def central (i : ℕ) := B (2*i) i

lemma central_fac (i : ℕ) : central i * (fac i)^2 = fac (2*i) := by
  rw [central, pow_two, ← mul_assoc]
  exact fac_split (by omega)

lemma combine {i j m : ℕ} (h : i+j=m) :
    B (2*m) (2*i) * central i * central j = central m * B m i ^ 2 := by
  apply mul_right_cancel₀ (show (fac i)^2 * (fac j)^2 ≠ 0 from
    (mul_pos (pow_pos (fac_pos i) _) (pow_pos (fac_pos j) _)).ne')
  calc
    _ = B (2*m) (2*i) * (central i * (fac i)^2) * (central j * (fac j)^2) := by ring
    _ = fac (2*m) := by rw [central_fac, central_fac]; exact fac_split (by omega)
    _ = central m * (B m i * fac i * fac j)^2 := by rw [fac_split h, central_fac]
    _ = _ := by ring

noncomputable def row (i n : ℕ) := (a n).coeff i

lemma choose_squared (i : ℕ) : Top (fun n => B n i ^ 2) (2*i) (central i) := by
  have h : Top (fun n => B n i) i 1 := by
    simpa [Top, B] using fwdDiff_iter_choose 0 i
  simpa only [central, two_mul, mul_one, Pi.mul_def, pow_two] using h.mul h

lemma row_top (m : ℕ) : Top (row m) (2*m) (central m * F m) := by
  have hr : row m = ∑ i ∈ range (m+1), B m i •
      ((fun n => B n i ^ 2) * (fun n => B n (m-i) ^ 2)) := by
    funext n
    rw [row, row_coefficient]
    simp [B, Finset.sum_apply, mul_comm]
  unfold Top
  rw [hr, fwdDiff_iter_finsetSum]
  funext x
  rw [Finset.sum_apply, F, mul_sum]
  apply sum_congr rfl
  intro i hi
  have h : i + (m-i) = m := by have := mem_range.mp hi; omega
  have ht := (choose_squared i).mul (choose_squared (m-i))
  rw [show 2*i + 2*(m-i) = 2*m by omega, combine h] at ht
  unfold Top at ht
  rw [fwdDiff_iter_const_smul, ht, Pi.smul_apply, smul_eq_mul]
  ring

lemma Top.drop {f : ℕ → ℤ} {p : ℕ} {u : ℤ} (hf : Top f p u)
    {s : ℕ} (h : s ≤ p) : Top ((fwdDiff 1)^[s] f) (p-s) u := by
  unfold Top at hf ⊢
  rwa [← Function.iterate_add_apply, Nat.sub_add_cancel h]

lemma Top.past {f : ℕ → ℤ} {p : ℕ} {u : ℤ} (hf : Top f p u)
    {s : ℕ} (h : p < s) : (fwdDiff 1)^[s] f = 0 := by
  apply difference_weaken f (d := p+1) _ h
  unfold Top at hf
  rw [Function.iterate_succ_apply', hf, fwdDiff_const]
  rfl

abbrev fall (n s : ℕ) : ℤ := n.descFactorial s

lemma fac_fall {n s : ℕ} (h : s ≤ n) : fac (n-s) * fall n s = fac n := by
  unfold fac fall
  exact_mod_cast Nat.factorial_mul_descFactorial h

/-- Product of differentiated rows, clearing the factorial denominators. -/
lemma scaled_product {f g : ℕ → ℤ} {p q : ℕ} {u v : ℤ} (hf : Top f p u)
    (hg : Top g q v) (s t d : ℕ) (h : p+q=d+s+t) :
    fac p * fac q * (fwdDiff 1)^[d] ((fwdDiff 1)^[s] f * (fwdDiff 1)^[t] g) 0 =
      fac d * fall p s * fall q t * u * v := by
  by_cases hs : s ≤ p
  · by_cases ht : t ≤ q
    · have hd : p-s + (q-t) = d := by omega
      have hx := (hf.drop hs).mul (hg.drop ht)
      unfold Top at hx
      rw [hd] at hx
      rw [hx, ← fac_fall hs, ← fac_fall ht]
      calc
        _ = (B d (p-s) * fac (p-s) * fac (q-t)) * fall p s * fall q t * u * v := by ring
        _ = _ := by rw [fac_split hd]
    · have hz : fall q t = 0 := by
        simp [fall, Nat.descFactorial_eq_zero_iff_lt.mpr (lt_of_not_ge ht)]
      rw [hg.past (lt_of_not_ge ht), mul_zero, difference_zero, hz]
      simp
  · have hz : fall p s = 0 := by
      simp [fall, Nat.descFactorial_eq_zero_iff_lt.mpr (lt_of_not_ge hs)]
    rw [hf.past (lt_of_not_ge hs), zero_mul, difference_zero, hz]
    simp

lemma scaled_row {i j m : ℕ} (h : i+j=m) (s t d : ℕ) (hd : 2*m=d+s+t) :
    (fac m)^2 * (fwdDiff 1)^[d] ((fwdDiff 1)^[s] (row i) * (fwdDiff 1)^[t] (row j)) 0 =
      fac d * (fall (2*i) s * fall (2*j) t) * W m i j := by
  have hx := scaled_product (row_top i) (row_top j) s t d (by omega)
  apply mul_left_cancel₀ (show fac (2*i) * fac (2*j) ≠ 0 from
    (mul_pos (fac_pos _) (fac_pos _)).ne')
  rw [mul_left_comm, hx, ← fac_split h, ← central_fac i, ← central_fac j, W]
  ring

lemma fall_two (n : ℕ) : fall n 2 = (n:ℤ) * (n-1:ℤ) := by
  cases n with
  | zero => simp [fall]
  | succ n => simp [fall, Nat.descFactorial_succ]; ring

noncomputable def piece (p : ℕ × ℕ) :=
  row p.1 * (fwdDiff 1)^[2] (row p.2) - fwdDiff 1 (row p.1) * fwdDiff 1 (row p.2)

lemma piece_top {i j m d : ℕ} (h : i+j=m) (hd : 2*m=d+2) :
    (fac m)^2 * (fwdDiff 1)^[d] (piece (i,j)) 0 = fac d * term m (i,j) := by
  have hl := scaled_row h 0 2 d (by omega)
  have hr := scaled_row h 1 1 d (by omega)
  simp only [Function.iterate_zero, id_eq, Function.iterate_one] at hl hr
  simp only [piece, difference_sub, Pi.sub_apply, mul_sub, hl, hr, term]
  rw [fall_two]
  simp only [fall, Nat.descFactorial_zero, Nat.descFactorial_one, Nat.cast_mul,
    Nat.cast_one, Nat.cast_ofNat]
  ring

lemma decompose (m : ℕ) :
    (fun n => (a n * a (n+2) - a (n+1)^2).coeff m) =
      ∑ p ∈ antidiagonal m, piece p := by
  funext n
  have det : a n * a (n+2) - a (n+1)^2 =
      a n * ((a (n+2) - a (n+1)) - (a (n+1) - a n)) -
        (a (n+1) - a n) * (a (n+1) - a n) := by ring
  rw [det, coeff_sub, coeff_mul, coeff_mul, ← sum_sub_distrib, Finset.sum_apply]
  apply sum_congr rfl
  intro p _
  simp [piece, row, fwdDiff, coeff_sub, Function.iterate_succ_apply]

end FranelGap

open FranelGap

theorem OMA.solution : OMA.R_mo_491762_R1.H1 := by
  intro m hm
  dsimp only
  rw [decompose, fwdDiff_iter_finsetSum, Finset.sum_apply]
  apply pos_of_mul_pos_right _ (sq_nonneg (fac m))
  rw [mul_sum]
  have h : 2*m = 2*m-2+2 := by omega
  convert mul_pos (fac_pos (2*m-2)) (weighted_pos m (by omega)) using 1
  rw [mul_sum]
  apply sum_congr rfl
  rintro ⟨i,j⟩ hij
  exact piece_top (mem_antidiagonal.mp hij) h
