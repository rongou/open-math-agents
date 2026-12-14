import OMAStatements.S_mo_339085

open OMA.S_mo_339085

theorem OMA.solution : type_of% @OMA.S_mo_339085.main := by
  intro ε c C hε hc hcC
  have hp : 0 < (1 : ℝ)/4 + ε := by linarith
  have htend := (tendsto_rpow_atTop hp).const_mul_atTop hc
  obtain ⟨B, hB⟩ := Filter.tendsto_atTop_atTop.mp htend 2
  refine ⟨max B 1, by positivity, ?_⟩
  intro K hK
  dsimp only
  intro r t M hrt hrM htM hr ht hM
  have hr2 : (2 : ℝ) ≤ (r : ℝ) :=
    (hB K ((le_max_left B 1).trans hK)).trans hr.1
  have hr2i : (2 : ℤ) ≤ r := by exact_mod_cast hr2
  have hD : M^2 - 4*r*t ≠ 0 := by
    intro hz
    have hd : r ∣ M*M := ⟨4*t, by nlinarith⟩
    have hu := hrM.isUnit_of_dvd (hrM.dvd_of_dvd_mul_right hd)
    have ha := Int.isUnit_iff_abs_eq.mp hu
    rw [abs_of_nonneg (by omega)] at ha
    omega
  by_cases he : 2 ∣ M
  · obtain ⟨m, hm⟩ := he
    subst M
    have hmm : (2*m : ℤ)/2 = m := by omega
    rw [if_pos (show (2 : ℤ) ∣ 2*m from dvd_mul_right 2 m), hmm]
    let d : ℤ := m^2-r*t
    let a : ℤ := |d|
    have hd : d ≠ 0 := by
      intro hz
      apply hD
      dsimp [d] at hz
      nlinarith
    have ha : 0 < a := abs_pos.mpr hd
    have ad : a ∣ d := abs_dvd_self d
    have upper (T x : ℤ) (hT : 0 < T) (hx : T ∣ x^2-r*t)
        (hy : T ∣ 2*x+2*m) : T ∣ 2*a := by
      have hh := dvd_sub (dvd_mul_of_dvd_right hx 2) (dvd_mul_of_dvd_right hy (x-m))
      have eq : 2*(x^2-r*t)-(x-m)*(2*x+2*m) = 2*d := by dsimp [d]; ring
      rw [eq] at hh
      change T ∣ 2*|d|
      rw [← abs_of_nonneg (show (0 : ℤ) ≤ 2 by norm_num), ← abs_mul, dvd_abs]
      exact hh
    change IsGreatest _ (if 2 ∣ a then a else 2*a)
    by_cases hae : 2 ∣ a
    · rw [if_pos hae]
      refine ⟨⟨ha, -m, ?_, ?_⟩, ?_⟩
      · convert ad using 1 <;> dsimp [d] <;> ring
      · rw [show 2 * (-m) + 2*m = 0 by ring]
        exact dvd_zero a
      · intro T hT
        rcases hT with ⟨hT, x, hx, hy⟩
        have huv := upper T x hT hx hy
        by_contra hn
        have hlt : a < T := lt_of_not_ge hn
        obtain ⟨k, hk⟩ := huv
        have hkpos : 0 < k := by
          by_contra hkn
          have hn' := mul_nonpos_of_nonneg_of_nonpos hT.le (le_of_not_gt hkn)
          linarith
        have hkone : k = 1 := by
          by_contra hkn
          have hkk : 2 ≤ k := by omega
          have hmul := mul_le_mul_of_nonneg_left hkk hT.le
          linarith
        have hTa : T = 2*a := by simpa [hkone] using hk.symm
        subst T
        obtain ⟨j, hj⟩ := hy
        have hj' : x+m = a*j := by nlinarith
        obtain ⟨b, hb⟩ := hae
        have hsq : 2*a ∣ (x+m)^2 := by
          refine ⟨b*j^2, ?_⟩
          rw [hj']
          conv_lhs => rw [hb]
          conv_rhs => skip
          calc
            (2*b*j)^2 = (2*(2*b))*(b*j^2) := by ring
            _ = 2*a*(b*j^2) := by rw [hb]
        have hsum := dvd_add hx (dvd_mul_of_dvd_right (show 2*a ∣ 2*x+2*m from ⟨j, hj⟩) m)
        have hh := dvd_sub hsum hsq
        have heq : x^2-r*t+m*(2*x+2*m)-(x+m)^2 = d := by dsimp [d]; ring
        rw [heq] at hh
        have hh' : 2*a ∣ a := (dvd_abs _ _).2 hh
        have := Int.le_of_dvd ha hh'
        omega
    · rw [if_neg hae]
      have hdo : ¬ (2 : ℤ) ∣ d := by
        intro h
        exact hae ((dvd_abs _ _).2 h)
      have hmod : d = 2*(d/2)+1 := by omega
      refine ⟨⟨by omega, d-m, ?_, ?_⟩, ?_⟩
      · have hdiv : 2*a ∣ 2*d := mul_dvd_mul_left 2 ad
        apply dvd_trans hdiv
        refine ⟨d/2+1-m, ?_⟩
        calc
          (d-m)^2-r*t = d*(d+1-2*m) := by dsimp [d]; ring
          _ = d*(2*(d/2)+2-2*m) := by congr 1; omega
          _ = 2*d*(d/2+1-m) := by ring
      · have hdiv : 2*a ∣ 2*d := mul_dvd_mul_left 2 ad
        convert hdiv using 1 <;> ring
      · intro T hT
        rcases hT with ⟨hT, x, hx, hy⟩
        exact Int.le_of_dvd (by omega) (upper T x hT hx hy)
  · rw [if_neg he]
    let D : ℤ := M^2-4*r*t
    have hpos : 0 < |D| := abs_pos.mpr hD
    let m : ℤ := M/2
    have hm : M = 2*m+1 := by dsimp [m]; omega
    let x : ℤ := 2*m^2+m-2*r*t
    have hx : 2*x+M = D := by dsimp [x, D]; rw [hm]; ring
    have hy : x^2-r*t = D*(m^2-r*t) := by dsimp [x, D]; rw [hm]; ring
    refine ⟨⟨hpos, x, ?_, ?_⟩, ?_⟩
    · rw [hy]
      exact dvd_mul_of_dvd_left (abs_dvd_self D) _
    · rw [hx]
      exact abs_dvd_self D
    · intro T hT
      rcases hT with ⟨hT, z, hz, hz'⟩
      have hh := dvd_sub (dvd_mul_of_dvd_right hz 4) (dvd_mul_of_dvd_right hz' (2*z-M))
      have heq : 4*(z^2-r*t)-(2*z-M)*(2*z+M) = D := by dsimp [D]; ring
      rw [heq] at hh
      exact Int.le_of_dvd hpos ((dvd_abs _ _).2 hh)
