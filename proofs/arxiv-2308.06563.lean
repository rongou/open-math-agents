import OMAStatements.S_arxiv_2308_06563
import Mathlib

open OMA.S_arxiv_2308_06563 Finset

private lemma lb (n : ℕ) : 2 ≤ sylvester n := by
  induction n with
  | zero => decide
  | succ n ih => rw [sylvester]; nlinarith [Nat.sub_add_cancel (show 1 ≤ sylvester n by omega)]

private lemma prodS (n : ℕ) : sylvester n = (∏ i ∈ range n, sylvester i) + 1 := by
  induction n with
  | zero => rfl
  | succ n ih => rw [sylvester, prod_range_succ, ih]; simp [mul_comm]

private lemma dv {i n : ℕ} (hi : i < n) : sylvester i ∣ h39 n := by
  simpa [h39, prodS n] using dvd_prod_of_mem sylvester (mem_range.mpr hi)

private lemma sn (n : ℕ) : (∑ i ∈ range n, h39 n / sylvester i) + 1 = h39 n := by
  induction n with
  | zero => decide
  | succ n ih =>
    have hh : h39 (n+1) = sylvester n * h39 n := by simp [h39, sylvester]
    have hp : 0 < sylvester n := by have := lb n; omega
    rw [sum_range_succ, hh, Nat.mul_div_cancel_left _ hp]
    have he : (∑ i ∈ range n, sylvester n * h39 n / sylvester i) = sylvester n * ∑ i ∈ range n, h39 n / sylvester i := by
      rw [mul_sum]; apply sum_congr rfl; intro i hi; exact Nat.mul_div_assoc _ (dv (mem_range.mp hi))
    rw [he]; have ht : h39 n + 1 = sylvester n := by unfold h39; have := lb n; omega
    nlinarith [congrArg (sylvester n * ·) ih]

private lemma firstsum (n : ℕ) : (∑ i ∈ range n, w39 n i) + 1 = h39 n := by
  convert sn n using 2
  apply sum_congr rfl; intro i hi; simp [w39, mem_range.mp hi]

private lemma ratS (n : ℕ) : (∑ i ∈ range n, (1:ℚ) / sylvester i) = 1 - 1 / ((sylvester n : ℚ)-1) := by
  induction n with
  | zero => norm_num [sylvester]
  | succ n ih =>
    have hn := lb n
    have hq : (2:ℚ) ≤ sylvester n := by exact_mod_cast hn
    rw [sum_range_succ, ih, sylvester]; push_cast [Nat.cast_sub (show 1 ≤ sylvester n by omega)]; simp only [add_sub_cancel_right]; field_simp [show (sylvester n : ℚ)-1 ≠ 0 by linarith, show (sylvester n : ℚ) ≠ 0 by linarith] <;> ring

theorem OMA.solution : type_of% @OMA.S_arxiv_2308_06563.main := by
  refine ⟨prodS, ratS, ?_, ?_, by decide, by decide, by decide⟩
  · intro n hn
    refine ⟨fun _ hi => dv hi, ?_, ?_, ?_⟩
    · intro i hi; unfold w39; split <;> rename_i hh
      · exact Nat.div_dvd_of_dvd (dv hh)
      · exact one_dvd _
    · simpa [sum_range_succ, w39, -Nat.add_left_cancel_iff] using firstsum n
    · intro j hj; apply Nat.dvd_one.mp
      let d := ((range (n+1)).erase j).gcd (w39 n)
      have hd (i : ℕ) (hi : i ≤ n) (hne : i ≠ j) : d ∣ w39 n i := gcd_dvd (by simp [hne]; omega)
      by_cases h : n = j
      · have ha : d ∣ ∑ i ∈ range n, w39 n i := dvd_sum fun i hi => hd i (by simp at hi; omega) (by simp at hi; omega)
        have hb := hd 0 (by omega) (by omega)
        simp [w39, show 0 < n by omega] at hb
        have hc := dvd_trans hb (Nat.div_dvd_of_dvd (dv (show 0 < n by omega)))
        exact (Nat.dvd_add_iff_right ha).mpr ((firstsum n).symm ▸ hc)
      · simpa [w39] using hd n (by omega) h
  · intro n hn
    obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show n ≠ 0 by omega)
    let a := h39 m
    let b := 2 * sylvester m - 3
    have hs : sylvester m = a+1 := by dsimp [a,h39]; have := lb m; omega
    have hb : b+1 = 2*a := by dsimp [b]; have := lb m; omega
    have hh : h32 (m+1) = a*b := by simp [h32,a,b,h39]
    have hw (i : ℕ) (hi : i < m) : w32 (m+1) i = b*(h39 m / sylvester i) := by
      simp [w32, show i+2 ≤ m+1 by omega, hh, mul_comm a b, Nat.mul_div_assoc _ (dv hi), a]
    have hm : w32 (m+1) m = a := by simp [w32,a,h39]
    have hm' : w32 (m+1) (m+1) = a-1 := by simp [w32,hs]
    have hsum : (∑ i ∈ range m, w32 (m+1) i) = b*(a-1) := by
      rw [show a-1 = ∑ i ∈ range m, h39 m / sylvester i by have := sn m; dsimp [a]; omega, mul_sum]; apply sum_congr rfl; intro i hi; exact hw i (mem_range.mp hi)
    have hdiv (i : ℕ) (hi : i < m) : sylvester i ∣ h32 (m+1) := hh ▸ dvd_mul_of_dvd_left (dv hi) b
    refine ⟨fun i hi => hdiv i (by omega), ?_, ?_, ?_, ?_⟩
    · intro i hi; by_cases h : i < m
      · simpa [w32, show i+2 ≤ m+1 by omega] using Nat.div_dvd_of_dvd (hdiv i h)
      · obtain rfl : i = m := by omega
        rw [hm,hh]; exact dvd_mul_right _ _
    · rw [sum_range_succ, sum_range_succ, hm, hm', hsum, hh]; have ht : a-1+1=a := by have := lb m; omega
      nlinarith [congrArg (b * ·) ht]
    · simpa [b, hs] using hsum
    · intro j hj; apply Nat.dvd_one.mp
      let d := ((range (m+1+1)).erase j).gcd (w32 (m+1))
      have hd (i : ℕ) (hi : i ≤ m+1) (hne : i ≠ j) : d ∣ w32 (m+1) i := gcd_dvd (by simp [hne]; omega)
      change d ∣ 1
      have ht : a - (a-1) = 1 := by have := lb m; omega
      by_cases hj' : j < m
      · rw [← ht]; exact Nat.dvd_sub (hm ▸ hd m (by omega) (by omega)) (hm' ▸ hd (m+1) (by omega) (by omega))
      · have h1 : d ∣ b*(a-1) := hsum ▸ dvd_sum fun i hi => hd i (by simp at hi; omega) (by simp at hi; omega)
        have h0 := hd 0 (by omega) (by omega)
        have h2 : d ∣ a*b := hh ▸ dvd_trans h0 (by simpa [w32, show 0+2 ≤ m+1 by omega] using Nat.div_dvd_of_dvd (hdiv 0 (by omega)))
        have hb' : d ∣ b := by
          have he : a*b-b*(a-1)=b := by
            have he' : a-1+1=a := by omega
            have hf : a*b = b*(a-1)+b := by nlinarith [congrArg (b * ·) he']
            omega
          exact he ▸ Nat.dvd_sub h2 h1
        by_cases hjm : j=m
        · have ha' : d ∣ a-1 := hm' ▸ hd (m+1) (by omega) (by omega)
          have he : b-2*(a-1)=1 := by omega
          exact he ▸ Nat.dvd_sub hb' (dvd_mul_of_dvd_right ha' 2)
        · have ha' : d ∣ a := hm ▸ hd m (by omega) (by omega)
          have he : 2*a-b=1 := by omega
          exact he ▸ Nat.dvd_sub (dvd_mul_of_dvd_right ha' 2) hb'
