import OMAReductions.R_mo_368734_R2

-- Credit: @longvvy

open Function OMA.R_mo_368734_R2

theorem OMA.solution : OMA.R_mo_368734_R2.H1 := by
  intro p hp
  let f : ℕ → ℕ := fun x => x ^ 5 + 3
  let g : ZMod p → ZMod p := fun x => x ^ 5 + 3
  change ∃ e : ℕ, ∀ n : ℕ, 0 < n → (f^[n] 0).factorization p ≤ e
  have hpos (n : ℕ) (hn : 0 < n) : 0 < f^[n] 0 := by
    obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
    rw [iterate_succ_apply']
    dsimp [f]
    omega
  by_cases hex : ∃ n : ℕ, 0 < n ∧ p ∣ f^[n] 0
  · obtain ⟨n, hn, hdiv⟩ := hex
    let d := minimalPeriod g 0
    have hd : 0 < d := ((orbit_return p n).mp hdiv).minimalPeriod_pos hn
    have hpd : p ∣ f^[d] 0 := (orbit_return p d).mpr (isPeriodicPt_minimalPeriod g 0)
    let e := (f^[d] 0).factorization p
    have he : 1 ≤ e := (hp.pow_dvd_iff_le_factorization (hpos d hd).ne').mp (by simpa using hpd)
    have hlow : p ^ e ∣ f^[d] 0 :=
      (hp.pow_dvd_iff_le_factorization (hpos d hd).ne').mpr le_rfl
    have hhigh : ¬ p ^ (e + 1) ∣ f^[d] 0 := by
      intro h
      have hle : e + 1 ≤ e := (hp.pow_dvd_iff_le_factorization (hpos d hd).ne').mp h
      omega
    have hf {a b : ℕ} (h : a ≡ b [MOD p ^ (e + 1)]) :
        f a ≡ f b [MOD p ^ (e + 1)] := (h.pow 5).add_right 3
    have hiter (j : ℕ) {a b : ℕ} (h : a ≡ b [MOD p ^ (e + 1)]) :
        f^[j] a ≡ f^[j] b [MOD p ^ (e + 1)] := by
      induction j with
      | zero => exact h
      | succ j ih => simpa only [iterate_succ_apply'] using hf ih
    have hblock (x : ℕ) (hx : p ^ e ∣ x) : f^[d] x ≡ f^[d] 0 [MOD p ^ (e + 1)] := by
      have hxpow : p ^ (e + 1) ∣ x ^ 5 :=
        (pow_dvd_pow p (show e + 1 ≤ e * 5 by omega)).trans
          (by simpa only [pow_mul] using pow_dvd_pow_of_dvd hx 5)
      have hstep : f x ≡ f 0 [MOD p ^ (e + 1)] := by
        simpa [f] using (Nat.modEq_zero_iff_dvd.mpr hxpow).add_right 3
      obtain ⟨j, hj⟩ := Nat.exists_eq_succ_of_ne_zero hd.ne'
      simpa only [hj, iterate_succ_apply] using hiter j hstep
    have hmul (j : ℕ) : f^[d * (j + 1)] 0 ≡ f^[d] 0 [MOD p ^ (e + 1)] := by
      induction j with
      | zero =>
        simp only [Nat.zero_add, Nat.mul_one]
        rfl
      | succ j ih =>
        have hj : p ^ e ∣ f^[d * (j + 1)] 0 :=
          Nat.modEq_zero_iff_dvd.mp
            ((ih.of_dvd (pow_dvd_pow p (Nat.le_succ e))).trans (Nat.modEq_zero_iff_dvd.mpr hlow))
        rw [Nat.mul_succ, Nat.add_comm (d * (j + 1)) d, iterate_add_apply]
        exact hblock _ hj
    refine ⟨e, ?_⟩
    intro m hm
    by_contra! h
    have hbig := (hp.pow_dvd_iff_le_factorization (hpos m hm).ne').mpr
      (show e + 1 ≤ (f^[m] 0).factorization p by omega)
    have hpdiv : p ∣ f^[m] 0 :=
      (show p ∣ p ^ (e + 1) from dvd_pow_self p (by omega)).trans hbig
    obtain ⟨j, rfl⟩ := ((orbit_return p m).mp hpdiv).minimalPeriod_dvd
    have hj : j ≠ 0 := by rintro rfl; simp at hm
    obtain ⟨l, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hj
    exact hhigh (Nat.modEq_zero_iff_dvd.mp ((hmul l).symm.trans (Nat.modEq_zero_iff_dvd.mpr hbig)))
  · refine ⟨0, ?_⟩
    intro n hn
    by_contra! h
    have hdiv := (hp.pow_dvd_iff_le_factorization (hpos n hn).ne').mpr
      (show 1 ≤ (f^[n] 0).factorization p by omega)
    exact hex ⟨n, hn, by simpa using hdiv⟩
