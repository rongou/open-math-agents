import OMAReductions.R_oeis_a308641_R1

-- Credit: @connoranderson
-- Finite verification of Zhi-Wei Sun's first A308641 conjecture.
namespace PentagonalCoverage

open OMA.S_oeis_a308641

private def pent (z : ℤ) : ℤ := z * (3*z+1) / 2

private theorem pent_bounds (z : ℤ) : z ≤ pent z ∧ -z ≤ pent z := by
  have h : 0 ≤ z*(z+1) := by
    by_cases hz : 0 ≤ z
    · exact mul_nonneg hz (by omega)
    · exact mul_nonneg_of_nonpos_of_nonpos (by omega) (by omega)
  have k : 0 ≤ z*(z-1) := by
    by_cases hz : 0 < z
    · exact mul_nonneg (by omega) (by omega)
    · exact mul_nonneg_of_nonpos_of_nonpos (by omega) (by omega)
  have h₁ : 2*z ≤ z*(3*z+1) := by nlinarith [sq_nonneg z]
  have h₂ : 2*(-z) ≤ z*(3*z+1) := by nlinarith
  unfold pent
  omega

private theorem representation_finite (n : ℕ) :
    {t : ℕ × ℕ × ℤ × ℤ | P n t.1 t.2.1 t.2.2.1 t.2.2.2}.Finite := by
  refine ((Set.finite_Icc 0 n).prod ((Set.finite_Icc 0 n).prod
    ((Set.finite_Icc (-(n:ℤ)) n).prod (Set.finite_Icc (-(n:ℤ)) n)))).subset ?_
  rintro ⟨a,b,c,d⟩ ⟨h,_⟩
  change ((2^a*5^b : ℕ) : ℤ)^2 + pent c + pent d = n at h
  obtain ⟨hc,hc'⟩ := pent_bounds c
  obtain ⟨hd,hd'⟩ := pent_bounds d
  have H := sq_nonneg ((2^a*5^b : ℕ) : ℤ)
  have hbase : 2^a*5^b ≤ n := by
    have : ((2^a*5^b : ℕ) : ℤ) ≤ n := by
      have hp : (0:ℤ) < ((2^a*5^b : ℕ) : ℤ) := by positivity
      have hpos : (1:ℤ) ≤ ((2^a*5^b : ℕ) : ℤ) := by omega
      nlinarith [mul_nonneg (sub_nonneg.mpr hpos) hp.le]
    exact_mod_cast this
  have ha : a < 2^a := Nat.lt_pow_self (by decide : 1<2)
  have hb : b < 5^b := Nat.lt_pow_self (by decide : 1<5)
  have hsa : 2^a ≤ 2^a*5^b := Nat.le_mul_of_pos_right _ (by positivity)
  have hsb : 5^b ≤ 2^a*5^b := Nat.le_mul_of_pos_left _ (by positivity)
  change (0 ≤ a ∧ a ≤ n) ∧ (0 ≤ b ∧ b ≤ n) ∧
    (-(n:ℤ) ≤ c ∧ c ≤ n) ∧ (-(n:ℤ) ≤ d ∧ d ≤ n)
  exact ⟨⟨Nat.zero_le _,by omega⟩, ⟨Nat.zero_le _,by omega⟩, ⟨by omega,by omega⟩,
    ⟨by omega,by omega⟩⟩

private def shifts (value : α → ℕ) (mask : ℕ) : List α → ℕ
  | [] => 0
  | x :: xs => (mask <<< value x) ||| shifts value mask xs

private theorem shifts_sound {value : α → ℕ} {mask : ℕ} {n : ℕ} {xs : List α}
    (h : (shifts value mask xs).testBit n = true) :
    ∃ x ∈ xs, ∃ j, mask.testBit j = true ∧ n = value x+j := by
  induction xs with
  | nil => simp [shifts] at h
  | cons x xs ih =>
    simp only [shifts, Nat.testBit_or, Bool.or_eq_true, Nat.testBit_shiftLeft,
      Bool.and_eq_true, decide_eq_true_eq] at h
    rcases h with ⟨hx, hbit⟩ | h
    · exact ⟨x, List.mem_cons_self, n-value x, hbit, by omega⟩
    · obtain ⟨y, hy, j, hj, eq⟩ := ih h
      exact ⟨y, List.mem_cons_of_mem x hy, j, hj, eq⟩

private def zRange : List ℤ := (List.range 165).map (fun i => (i : ℤ)-82)

private def powers : List (ℕ × ℕ) :=
  [(0,0),(1,0),(2,0),(3,0),(4,0),(5,0),(6,0),
   (0,1),(1,1),(2,1),(3,1),(4,1),(0,2),(1,2),(2,2)]

private def square (ab : ℕ × ℕ) : ℕ := (2^ab.1 * 5^ab.2)^2

private def first : ℕ := shifts (fun z => (pent z).toNat) 1 zRange
private def second : ℕ := shifts (fun z => (pent z).toNat) first zRange
private def total : ℕ := shifts square second powers

private theorem all_bits : ((total >>> 1) &&& (2^10000-1)) = 2^10000-1 := by
  decide +kernel

private theorem witnesses (n : ℕ) (hn : 0 < n) (hn' : n ≤ 10000) :
    ∃ a b c d, P n a b c d := by
  have h := congrArg (fun m : ℕ => m.testBit (n-1)) all_bits
  have hi : n-1 < 10000 := by omega
  have e : 1 + (n-1) = n := by omega
  simp only [Nat.testBit_and, Nat.testBit_two_pow_sub_one, decide_eq_true hi,
    Bool.and_true, Nat.testBit_shiftRight, e] at h
  obtain ⟨⟨a,b⟩, _, j, hj, hn₁⟩ := shifts_sound (xs := powers) h
  obtain ⟨c, _, j', hj', hj₁⟩ := shifts_sound (xs := zRange) hj
  obtain ⟨d, _, k, hk, hj₂⟩ := shifts_sound (xs := zRange) hj'
  have hk₀ : k = 0 := Nat.testBit_one_eq_true_iff_self_eq_zero.mp hk
  obtain ⟨hc,hc'⟩ := pent_bounds c
  obtain ⟨hd,hd'⟩ := pent_bounds d
  have H : ((2^a*5^b : ℕ):ℤ)^2 + pent c + pent d = n := by
    rw [hn₁,hj₁,hj₂,hk₀]
    simp [square, Int.toNat_of_nonneg (by omega : 0 ≤ pent c),
      Int.toNat_of_nonneg (by omega : 0 ≤ pent d),add_assoc]
  by_cases hcd : pent c ≤ pent d
  · exact ⟨a,b,c,d,H,hcd⟩
  · exact ⟨a,b,d,c,by change _ + pent d + pent c = _; linarith, by exact le_of_not_ge hcd⟩

theorem solution : OMA.R_oeis_a308641_R1.H1 := by
  intro n hn hn'
  obtain ⟨a,b,c,d,h⟩ := witnesses n hn hn'
  exact (Set.ncard_pos (representation_finite n)).mpr ⟨⟨a,b,c,d⟩,h⟩

end PentagonalCoverage

theorem OMA.solution : OMA.R_oeis_a308641_R1.H1 := PentagonalCoverage.solution

