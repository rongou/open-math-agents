import OMAStatements.S_mo_489771
import Mathlib
namespace OMA.S_mo_489771

theorem sumUpTo_eq : ∀ (n : ℕ) (f : ℕ → ℚ), sumUpTo n f = ∑ i ∈ Finset.range (n + 1), f i
  | 0, f => by simp [sumUpTo]
  | n + 1, f => by rw [sumUpTo, sumUpTo_eq n, Finset.sum_range_succ _ (n + 1)]

theorem binom_eq : ∀ n k : ℕ, binom n k = Nat.choose n k
  | _, 0 => by simp [binom]
  | 0, _ + 1 => by simp [binom]
  | n + 1, k + 1 => by rw [binom, binom_eq n k, binom_eq n (k + 1), Nat.choose_succ_succ]

theorem eval_basis (N i : ℕ) (hi : i ≤ N) (x : ℚ) : evalPoly N (basis i) x = x ^ i := by
  rw [evalPoly, sumUpTo_eq]
  simp only [basis, ite_mul, one_mul, zero_mul]
  rw [Finset.sum_ite_eq' (Finset.range (N + 1)) i]
  simp [Finset.mem_range, Nat.lt_succ_of_le hi]

theorem binom_thm (x y : ℚ) (n : ℕ) :
    (x + y) ^ n = sumUpTo n (fun i => (binom n i : ℚ) * x ^ i * y ^ (n - i)) := by
  rw [sumUpTo_eq, add_pow]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  rw [binom_eq]; ring

end OMA.S_mo_489771

open OMA.S_mo_489771 in
/-- Field identities for the cocycles, the binomial theorem for the additive convolution, evaluation of basis monomials, and closure of p-local units under products and inverses via Euclid's lemma. -/
theorem OMA.solution : type_of% @OMA.S_mo_489771.main := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro u m v hu hm
    have h : wGen u v = wGen u m * wGen m v := by
      simp only [wGen]; field_simp
    exact ⟨h, fun n => by rw [h, mul_pow]⟩
  · intro u m v
    have h : tGen u v = tGen u m + tGen m v := by simp only [tGen]; ring
    exact ⟨h, fun n => by rw [h, binom_thm]⟩
  · intro u m₁ m₂ v hu h1 h2
    simp only [wGen]
    refine ⟨by field_simp, by field_simp, by field_simp⟩
  · intro u m₁ m₂ v
    simp only [tGen]
    refine ⟨by ring, by ring, by ring⟩
  · intro N c k ℓ
    simp only [convMul, evalPoly]
    rw [sumUpTo_eq, sumUpTo_eq]
    refine Finset.sum_congr rfl (fun n hn => ?_)
    have hn' : n ≤ N := Nat.lt_succ_iff.mp (Finset.mem_range.mp hn)
    rw [← evalPoly, ← evalPoly, eval_basis N n hn', eval_basis N n hn', mul_pow]; ring
  · intro N c k ℓ
    show sumUpTo N (fun n => c n * sumUpTo n (fun i => (binom n i : ℚ) * evalPoly N (basis i) k *
      evalPoly N (basis (n - i)) ℓ)) = sumUpTo N (fun n => c n * (k + ℓ) ^ n)
    simp only [sumUpTo_eq]
    refine Finset.sum_congr rfl (fun n hn => ?_)
    have hn' : n ≤ N := Nat.lt_succ_iff.mp (Finset.mem_range.mp hn)
    rw [add_pow, Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl (fun i hi => ?_)
    have hi' : i ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
    rw [eval_basis N i (by omega), eval_basis N (n - i) (by omega), binom_eq]
    ring
  · refine ⟨?_, ?_, ?_⟩
    · simp [convMul, sumUpTo, evalPoly, basis]; norm_num
    · simp [convAdd, sumUpTo, evalPoly, basis, binom]; norm_num
    · simp [convMul, convAdd, sumUpTo, evalPoly, basis, binom]; norm_num
  · intro p hp
    obtain ⟨hp2, heu⟩ := hp
    have hunit : IsPLocalUnit p 1 := by
      refine ⟨1, 1, one_ne_zero, one_ne_zero, ?_, ?_, by simp⟩ <;>
      · intro h
        have := Int.le_of_dvd one_pos h
        omega
    refine ⟨hunit, ?_, ?_, ?_⟩
    · rintro x y ⟨a, b, ha, hb, hpa, hpb, rfl⟩ ⟨a', b', ha', hb', hpa', hpb', rfl⟩
      refine ⟨a * a', b * b', mul_ne_zero ha ha', mul_ne_zero hb hb', ?_, ?_, ?_⟩
      · intro h; rcases heu _ _ h with h | h <;> contradiction
      · intro h; push_cast at h; rcases heu _ _ h with h | h <;> contradiction
      · push_cast; field_simp
    · rintro x ⟨a, b, ha, hb, hpa, hpb, rfl⟩
      have hbq : (b : ℚ) ≠ 0 := by exact_mod_cast hb
      rcases lt_or_gt_of_ne ha with hneg | hpos
      · refine ⟨-(b : ℤ), a.natAbs, by simpa using hb, Int.natAbs_ne_zero.mpr ha, ?_, ?_, ?_⟩
        · intro h; exact hpb ((dvd_neg).mp h)
        · intro h; apply hpa; rw [Int.natCast_natAbs] at h; exact (dvd_abs _ _).mp h
        · have e : ((a.natAbs : ℕ) : ℚ) = -(a : ℚ) := by
            rw [Nat.cast_natAbs, Int.cast_abs, abs_of_neg (by exact_mod_cast hneg)]
          rw [inv_div, e]; push_cast; rw [neg_div_neg_eq]
      · refine ⟨(b : ℤ), a.natAbs, by simpa using hb, Int.natAbs_ne_zero.mpr ha, ?_, ?_, ?_⟩
        · exact hpb
        · intro h; apply hpa; rw [Int.natCast_natAbs] at h; exact (dvd_abs _ _).mp h
        · have e : ((a.natAbs : ℕ) : ℚ) = (a : ℚ) := by
            rw [Nat.cast_natAbs, Int.cast_abs, abs_of_pos (by exact_mod_cast hpos)]
          rw [inv_div, e]; push_cast; rfl
    · intro N c hc x y hx hy
      apply hc
      obtain ⟨a, b, ha, hb, hpa, hpb, rfl⟩ := hx
      obtain ⟨a', b', ha', hb', hpa', hpb', rfl⟩ := hy
      refine ⟨a * a', b * b', mul_ne_zero ha ha', mul_ne_zero hb hb', ?_, ?_, ?_⟩
      · intro h; rcases heu _ _ h with h | h <;> contradiction
      · intro h; push_cast at h; rcases heu _ _ h with h | h <;> contradiction
      · push_cast; field_simp
