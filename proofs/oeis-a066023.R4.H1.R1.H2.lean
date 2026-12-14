import OMAReductions.R_oeis_a066023_R4_H1_R1

namespace A066023.FractionalAdjacent

/-- The cubic carry with adjacent primitive coordinates cannot be positive. -/
theorem no_positive_adjacent_carry {n A c : ℤ}
    (hA : 2 ≤ A) (hAn : A < n) (hc : 0 < c)
    (hcarry : c * (A*n^2 + (A-1)) = n*(A-1)^3 - A^3) : False := by
  have hA0 : 0 < A := by omega
  have hn0 : 0 < n := by omega
  have hL3 := pow_lt_pow_left₀ (show A-1 < A by omega)
    (show 0 ≤ A-1 by omega) (show (3 : ℕ) ≠ 0 by decide)
  have hpos : 0 < (A*n)*(A^2-c*n) := by
    rw [show (A*n)*(A^2-c*n) =
      n*(A^3-(A-1)^3)+A^3+c*(A-1) by linear_combination -hcarry]
    have hdiff : 0 < A^3-(A-1)^3 := sub_pos.mpr hL3
    exact add_pos (add_pos (mul_pos hn0 hdiff) (pow_pos hA0 3))
      (mul_pos hc (show 0 < A-1 by omega))
  have hcn : c*n < A^2 := sub_pos.mp
    ((mul_pos_iff_of_pos_left (mul_pos hA0 hn0)).mp hpos)
  have hcA : c < A := by
    apply lt_of_mul_lt_mul_right _ hA0.le
    have ht := mul_lt_mul_of_pos_left hAn hc
    nlinarith only [ht,hcn]
  let k := n*(A^2-3*A+3)-A^2-c*(n^2+1)
  let t := A^2-3*A+3-c*n
  let w := t-c
  have hnk : n=k*A+c := by
    dsimp [k]
    linear_combination hcarry
  have hk : 0 < k := (mul_pos_iff_of_pos_right hA0).mp (show 0 < k*A by omega)
  have hck : c*k < A := by
    apply lt_of_mul_lt_mul_right _ hA0.le
    have hnt := congrArg (fun x : ℤ => c*x) hnk
    nlinarith only [hnt,hcn,sq_nonneg c]
  have hsum : c+k ≤ A := by
    have hprod := mul_nonneg (show 0 ≤ c-1 by omega) (show 0 ≤ k-1 by omega)
    nlinarith only [hprod,hck,show c*k ≤ A-1 by omega]
  have hw : w*(n-1)=3*A+2*c+k-3 := by
    dsimp [w,t,k]
    ring
  have hn1 : 0 < n-1 := by omega
  have hwpos : 0 < w := (mul_pos_iff_of_pos_right hn1).mp (by rw [hw]; omega)
  have hline : n-1 ≤ 3*A+2*c+k-3 := by
    rw [← hw]
    simpa only [one_mul] using
      mul_le_mul_of_nonneg_right (show 1 ≤ w by omega) hn1.le
  have hk3 : k ≤ 3 := by
    by_contra! hbad
    have hfour := mul_le_mul_of_nonneg_right (show 4 ≤ k by omega) hA0.le
    nlinarith only [hfour, hline, hsum, hnk]
  rcases (show k=1 ∨ k=2 ∨ k=3 by omega) with hk1 | hk2 | hkeq
  · rw [hk1] at hnk hw
    have hwlo : 2 < w := by
      apply lt_of_mul_lt_mul_right _ hn1.le
      rw [hw]
      omega
    have hwhi : w ≤ 3 := by
      apply le_of_mul_le_mul_right _ hn1
      rw [hw]
      omega
    have hw3 : w=3 := by omega
    rw [hw3] at hw
    have hc1 : c=1 := by omega
    have hnA1 : n=A+1 := by omega
    have ht4 : t=4 := by dsimp [w] at hw3; omega
    have hAeq : A*(A-4)=2 := by
      dsimp [t] at ht4
      rw [hc1, hnA1] at ht4
      nlinarith only [ht4]
    by_cases hle : A ≤ 4
    · have hnp := mul_nonpos_of_nonneg_of_nonpos hA0.le (show A-4 ≤ 0 by omega)
      omega
    · have hge := mul_le_mul_of_nonneg_left (show 1 ≤ A-4 by omega) hA0.le
      simp only [mul_one] at hge
      omega
  · rw [hk2] at hnk hw
    have hw2 : w < 2 := by
      apply lt_of_mul_lt_mul_right _ hn1.le
      rw [hw]
      omega
    rw [show w=1 by omega] at hw
    omega
  · rw [hkeq] at hnk hw
    have hw2 : w < 2 := by
      apply lt_of_mul_lt_mul_right _ hn1.le
      rw [hw]
      omega
    rw [show w=1 by omega] at hw
    omega

/-- Adjacent coordinates are excluded by the cubic height and complementary
divisibility. -/
theorem no_adjacent_complement {n A D : ℤ}
    (hA : 2 ≤ A) (hAn : A < n) (hheight : n*A < (A-1)^3)
    (hDS : n^7+1 = D*(A*n^2+(A-1))) : False := by
  let L := A-1
  let S := A*n^2+L
  have hn : 0 < n := by omega
  have hA0 : 0 < A := by omega
  have hL : 0 < L := by dsimp [L]; omega
  have hS : 0 < S := by dsimp [S]; positivity
  have hcd : S ∣ n*L^3-A^3 := by
    refine ⟨n*(L^2-L*A*n^2+A^2*n^4)-A^3*D, ?_⟩
    dsimp [S,L]
    linear_combination -A^3*hDS
  obtain ⟨c, hc⟩ := hcd
  have hpos : 0 < n*L^3-A^3 := by
    have hlarge := mul_lt_mul_of_pos_left hheight hn
    have hsquare := pow_lt_pow_left₀ hAn hA0.le (show (2 : ℕ) ≠ 0 by decide)
    have hsmall := mul_lt_mul_of_pos_left hsquare hA0
    dsimp [L]
    nlinarith only [hlarge,hsmall]
  have hc0 : 0 < c := (mul_pos_iff_of_pos_left hS).mp (hc ▸ hpos)
  exact no_positive_adjacent_carry hA hAn hc0 (by
    dsimp [S,L] at hc
    linear_combination -hc)

end A066023.FractionalAdjacent

theorem OMA.solution : OMA.R_oeis_a066023_R4_H1_R1.H2 := by
  intro n A D m _hN hA hAn _hAn2 hheight _hApprox _hFractional hDS
  have hheightZ : (n : ℤ)*A < ((A-1 : ℕ) : ℤ)^3 := by exact_mod_cast hheight
  have hDSZ : (n : ℤ)^7+1=D*((A : ℤ)*n^2+((A-1 : ℕ) : ℤ)) := by exact_mod_cast hDS
  have hsub : ((A-1 : ℕ) : ℤ) = (A : ℤ)-1 := Nat.cast_sub (by omega)
  rw [hsub] at hheightZ hDSZ
  exact (A066023.FractionalAdjacent.no_adjacent_complement (n := (n : ℤ))
    (A := (A : ℤ)) (D := (D : ℤ)) (by exact_mod_cast hA) (by exact_mod_cast hAn)
    hheightZ hDSZ).elim
