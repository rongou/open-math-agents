import OMAStatements.S_mo_273759

namespace OMA.P_mo_273759

open OMA.S_mo_273759

/-! ### Arithmetic helpers -/

private lemma two_mul_sum_le {k : ℕ} (f : Fin k → ℕ) (n : ℕ)
    (hf : ∀ i : Fin k, 2 * f i ≤ n) :
    2 * (∑ i : Fin k, f i) ≤ n * k := by
  induction k with
  | zero => simp
  | succ k ih =>
      rw [Fin.sum_univ_castSucc]
      have h1 : 2 * (∑ i : Fin k, f i.castSucc) ≤ n * k :=
        ih (fun i => f i.castSucc) (fun i => hf i.castSucc)
      have h2 : 2 * f (Fin.last k) ≤ n := hf (Fin.last k)
      have h3 : n * (k + 1) = n * k + n := by ring
      omega

private lemma dvd_sum_nat {k : ℕ} (D : ℕ) (f : Fin k → ℕ)
    (hf : ∀ i : Fin k, D ∣ f i) : D ∣ ∑ i : Fin k, f i := by
  induction k with
  | zero => simp
  | succ k ih =>
      rw [Fin.sum_univ_castSucc]
      exact dvd_add (ih (fun i => f i.castSucc) (fun i => hf i.castSucc)) (hf (Fin.last k))

private lemma dvd_sum_int {k : ℕ} (D : ℤ) (f : Fin k → ℤ)
    (hf : ∀ i : Fin k, D ∣ f i) : D ∣ ∑ i : Fin k, f i := by
  induction k with
  | zero => simp
  | succ k ih =>
      rw [Fin.sum_univ_castSucc]
      exact dvd_add (ih (fun i => f i.castSucc) (fun i => hf i.castSucc)) (hf (Fin.last k))

private lemma dvd_single_of_dvd_sum {k : ℕ} (D : ℕ) (f : Fin k → ℕ) (i₀ : Fin k)
    (hsum : D ∣ ∑ i : Fin k, f i) (hrest : ∀ j : Fin k, j ≠ i₀ → D ∣ f j) :
    D ∣ f i₀ := by
  induction k with
  | zero => exact Fin.elim0 i₀
  | succ k ih =>
      rw [Fin.sum_univ_castSucc] at hsum
      revert hrest
      refine Fin.lastCases ?_ ?_ i₀
      · intro hrest
        have hinit : D ∣ ∑ i : Fin k, f i.castSucc :=
          dvd_sum_nat D (fun i => f i.castSucc) (fun i => hrest i.castSucc (Fin.castSucc_ne_last i))
        exact (Nat.dvd_add_right hinit).mp hsum
      · intro j₀ hrest
        have hlast : D ∣ f (Fin.last k) := hrest (Fin.last k) (Fin.castSucc_ne_last j₀).symm
        have hinit : D ∣ ∑ i : Fin k, f i.castSucc := (Nat.dvd_add_left hlast).mp hsum
        exact ih (fun i => f i.castSucc) j₀ hinit (fun j hj =>
          hrest j.castSucc (fun heq => hj (Fin.castSucc_inj.mp heq)))

private lemma drop_common_dvd_eq_one {g n : ℕ} (C : CyclicOrbifoldCover g n) (h0 : C.h = 0)
    (i₀ : Fin C.k) (D : ℕ) (hDn : D ∣ n)
    (hDrest : ∀ j : Fin C.k, j ≠ i₀ → D ∣ n / C.m j) : D = 1 := by
  have hDa_rest : ∀ j : Fin C.k, j ≠ i₀ → D ∣ C.a j := by
    intro j hj
    have hd1 : D ∣ Nat.gcd (C.a j) n := by
      rw [C.ha_gcd j]
      exact hDrest j hj
    exact hd1.trans (Nat.gcd_dvd_left (C.a j) n)
  have hDa_i0 : D ∣ C.a i₀ :=
    dvd_single_of_dvd_sum D C.a i₀ (hDn.trans C.ha_sum) hDa_rest
  have hDa_all : ∀ j : Fin C.k, D ∣ C.a j := by
    intro j
    by_cases hj : j = i₀
    · subst hj; exact hDa_i0
    · exact hDa_rest j hj
  obtain ⟨c, hc⟩ := C.ha_gen h0
  have hDnZ : (D : ℤ) ∣ (n : ℤ) := Int.ofNat_dvd.mpr hDn
  have hDsub : (D : ℤ) ∣ (∑ j : Fin C.k, c j * (C.a j : ℤ)) - 1 := hDnZ.trans hc
  have hDsum : (D : ℤ) ∣ ∑ j : Fin C.k, c j * (C.a j : ℤ) :=
    dvd_sum_int (D : ℤ) (fun j => c j * (C.a j : ℤ)) (fun j =>
      dvd_mul_of_dvd_right (Int.ofNat_dvd.mpr (hDa_all j)) (c j))
  have hD1Z : (D : ℤ) ∣ 1 := by
    have hdiff := dvd_sub hDsum hDsub
    have heq : (∑ j : Fin C.k, c j * (C.a j : ℤ)) -
        ((∑ j : Fin C.k, c j * (C.a j : ℤ)) - 1) = 1 := by ring
    rw [heq] at hdiff
    exact hdiff
  exact Nat.eq_one_of_dvd_one (Int.ofNat_dvd.mp hD1Z)

private lemma mul_div_le_of_le {n m : ℕ} (hm : m ∣ n) {r : ℕ} (hr : r ≤ m) :
    r * (n / m) ≤ n := by
  have h1 : r * (n / m) ≤ m * (n / m) := Nat.mul_le_mul_right (n / m) hr
  rwa [Nat.mul_div_cancel' hm] at h1

/-! ### Part 1a: Wiman upper bound `n ≤ 4g + 2` -/

private lemma wiman_k3_sorted {g n d₁ d₂ d₃ : ℕ}
    (_hg : 2 ≤ g) (hn : 1 ≤ n)
    (hd1 : 1 ≤ d₁) (h12 : d₁ ≤ d₂) (h23 : d₂ ≤ d₃)
    (hd1_dvd : d₁ ∣ n) (hd2_dvd : d₂ ∣ n) (hd3_dvd : d₃ ∣ n)
    (hc12 : Nat.Coprime d₁ d₂) (hc13 : Nat.Coprime d₁ d₃) (hc23 : Nat.Coprime d₂ d₃)
    (h2d3 : 2 * d₃ ≤ n)
    (hrh : 2 * g + d₁ + d₂ + d₃ = 2 + n) :
    n ≤ 4 * g + 2 := by
  have h12_dvd : d₁ * d₂ ∣ n := hc12.mul_dvd_of_dvd_of_dvd hd1_dvd hd2_dvd
  have h123_dvd : d₁ * d₂ * d₃ ∣ n :=
    (hc13.mul_left hc23).mul_dvd_of_dvd_of_dvd h12_dvd hd3_dvd
  have h23_dvd : d₂ * d₃ ∣ n := hc23.mul_dvd_of_dvd_of_dvd hd2_dvd hd3_dvd
  by_cases h1 : 2 ≤ d₁
  · have hd2_gt : d₁ < d₂ := by
      by_contra hle
      have heq : d₁ = d₂ := by omega
      rw [heq] at hc12
      have : d₂ = 1 := by simpa [Nat.Coprime] using hc12
      omega
    have hd3_gt : d₂ < d₃ := by
      by_contra hle
      have heq : d₂ = d₃ := by omega
      rw [heq] at hc23
      have : d₃ = 1 := by simpa [Nat.Coprime] using hc23
      omega
    have hle_n : d₁ * d₂ * d₃ ≤ n := Nat.le_of_dvd hn h123_dvd
    have h6 : 6 * d₃ ≤ d₁ * d₂ * d₃ := by
      have h6' : 6 ≤ d₁ * d₂ := by
        have := Nat.mul_le_mul h1 (show 3 ≤ d₂ by omega)
        omega
      exact Nat.mul_le_mul_right d₃ h6'
    omega
  · have hd1_eq : d₁ = 1 := by omega
    subst hd1_eq
    by_cases h2 : d₂ = 1
    · subst h2; omega
    · by_cases h2' : d₂ = 2
      · subst h2'
        obtain ⟨q, hq⟩ := h23_dvd
        have hq_pos : 1 ≤ q := by
          by_contra hq0
          have : q = 0 := by omega
          rw [this, mul_zero] at hq
          omega
        by_cases hq1 : q = 1
        · subst hq1; omega
        · have h4 : 4 * d₃ ≤ n := by
            rw [hq]
            have : 2 * d₃ * 2 ≤ 2 * d₃ * q := Nat.mul_le_mul_left (2 * d₃) (by omega)
            omega
          omega
      · have hd2_ge3 : 3 ≤ d₂ := by omega
        have hd3_gt : d₂ < d₃ := by
          by_contra hle
          have heq : d₂ = d₃ := by omega
          rw [heq] at hc23
          have : d₃ = 1 := by simpa [Nat.Coprime] using hc23
          omega
        have hd3_ge4 : 4 ≤ d₃ := by omega
        have hle_n : d₂ * d₃ ≤ n := Nat.le_of_dvd hn h23_dvd
        have hprod : 2 * d₂ + 2 * d₃ ≤ d₂ * d₃ + 2 := by
          set a := d₂ - 3
          set b := d₃ - 4
          have ha : d₂ = a + 3 := by omega
          have hb : d₃ = b + 4 := by omega
          rw [ha, hb]
          have hmul : (a + 3) * (b + 4) = a * b + 4 * a + 3 * b + 12 := by ring
          have hnn : 0 ≤ a * b := Nat.zero_le _
          omega
        omega

private lemma wiman_k3 {g n : ℕ} (C : CyclicOrbifoldCover g n)
    (hg : 2 ≤ g) (hn : 1 ≤ n) (h0 : C.h = 0) (hk : C.k = 3) :
    n ≤ 4 * g + 2 := by
  let i0 : Fin C.k := ⟨0, by omega⟩
  let i1 : Fin C.k := ⟨1, by omega⟩
  let i2 : Fin C.k := ⟨2, by omega⟩
  have hsum_d :
      (∑ i : Fin C.k, n / C.m i) = n / C.m i0 + n / C.m i1 + n / C.m i2 := by
    have hcast :
        (∑ i : Fin C.k, n / C.m i) = ∑ j : Fin 3, n / C.m (Fin.cast hk.symm j) := by
      have : ∀ (k' : ℕ) (hk' : k' = 3) (f : Fin k' → ℕ),
          (∑ i : Fin k', f i) = ∑ j : Fin 3, f (Fin.cast hk'.symm j) := by
        intro k' hk' f; subst hk'; rfl
      exact this C.k hk (fun i => n / C.m i)
    rw [hcast, Fin.sum_univ_three]
    rfl
  set d0 := n / C.m i0
  set d1 := n / C.m i1
  set d2 := n / C.m i2
  have hrh : 2 * g + d0 + d1 + d2 = 2 + n := by
    have := C.hrh
    rw [h0, hsum_d, hk] at this
    omega
  have hd_dvd : ∀ i : Fin C.k, n / C.m i ∣ n := fun i =>
    ⟨C.m i, (Nat.div_mul_cancel (C.hm_dvd i)).symm⟩
  have hd_pos : ∀ i : Fin C.k, 1 ≤ n / C.m i := by
    intro i
    have hmul : (n / C.m i) * C.m i = n := Nat.div_mul_cancel (C.hm_dvd i)
    by_contra h0'
    have hzero : n / C.m i = 0 := Nat.lt_one_iff.mp (Nat.not_le.mp h0')
    rw [hzero, zero_mul] at hmul
    omega
  have hd_half : ∀ i : Fin C.k, 2 * (n / C.m i) ≤ n := fun i =>
    mul_div_le_of_le (C.hm_dvd i) (C.hm_ge i)
  have hcop : ∀ (u v w : Fin C.k), u ≠ v → u ≠ w → v ≠ w →
      Nat.Coprime (n / C.m u) (n / C.m v) := by
    intro u v w huv huw hvw
    apply drop_common_dvd_eq_one C h0 w (Nat.gcd (n / C.m u) (n / C.m v))
      ((Nat.gcd_dvd_left _ _).trans (hd_dvd u))
    intro j hj
    have hcases : j = u ∨ j = v := by
      have hju := j.2; have hu := u.2; have hv := v.2; have hw := w.2
      have : j.1 = u.1 ∨ j.1 = v.1 := by
        have h1 : u.1 ≠ v.1 := fun h => huv (Fin.ext h)
        have h2 : u.1 ≠ w.1 := fun h => huw (Fin.ext h)
        have h3 : v.1 ≠ w.1 := fun h => hvw (Fin.ext h)
        have h4 : j.1 ≠ w.1 := fun h => hj (Fin.ext h)
        omega
      rcases this with h | h
      · left; exact Fin.ext h
      · right; exact Fin.ext h
    rcases hcases with rfl | rfl
    · exact Nat.gcd_dvd_left _ _
    · exact Nat.gcd_dvd_right _ _
  have hi01 : i0 ≠ i1 := fun h => by have := congrArg Fin.val h; dsimp [i0, i1] at this; omega
  have hi02 : i0 ≠ i2 := fun h => by have := congrArg Fin.val h; dsimp [i0, i2] at this; omega
  have hi12 : i1 ≠ i2 := fun h => by have := congrArg Fin.val h; dsimp [i1, i2] at this; omega
  have hc01 : Nat.Coprime d0 d1 := hcop i0 i1 i2 hi01 hi02 hi12
  have hc02 : Nat.Coprime d0 d2 := hcop i0 i2 i1 hi02 hi01 hi12.symm
  have hc12 : Nat.Coprime d1 d2 := hcop i1 i2 i0 hi12 hi01.symm hi02.symm
  have h0_pos := hd_pos i0; have h1_pos := hd_pos i1; have h2_pos := hd_pos i2
  have h0_dvd := hd_dvd i0; have h1_dvd := hd_dvd i1; have h2_dvd := hd_dvd i2
  have h0_half := hd_half i0; have h1_half := hd_half i1; have h2_half := hd_half i2
  rcases le_total d0 d1 with h01 | h10
  · rcases le_total d1 d2 with h12 | h21
    · exact wiman_k3_sorted hg hn h0_pos h01 h12 h0_dvd h1_dvd h2_dvd hc01 hc02 hc12 h2_half hrh
    · rcases le_total d0 d2 with h02 | h20
      · exact wiman_k3_sorted hg hn h0_pos h02 h21 h0_dvd h2_dvd h1_dvd hc02 hc01 hc12.symm
          h1_half (by omega)
      · exact wiman_k3_sorted hg hn h2_pos h20 h01 h2_dvd h0_dvd h1_dvd hc02.symm hc12.symm hc01
          h1_half (by omega)
  · rcases le_total d0 d2 with h02 | h20
    · exact wiman_k3_sorted hg hn h1_pos h10 h02 h1_dvd h0_dvd h2_dvd hc01.symm hc12 hc02
        h2_half (by omega)
    · rcases le_total d1 d2 with h12 | h21
      · exact wiman_k3_sorted hg hn h1_pos h12 h20 h1_dvd h2_dvd h0_dvd hc12 hc01.symm hc02.symm
          h0_half (by omega)
      · exact wiman_k3_sorted hg hn h2_pos h21 h10 h2_dvd h1_dvd h0_dvd hc12.symm hc02.symm hc01.symm
          h0_half (by omega)

private lemma wiman_k4_ordered {g n : ℕ} (C : CyclicOrbifoldCover g n)
    (hg : 2 ≤ g) (_hn : 1 ≤ n) (h0 : C.h = 0) (hk : C.k = 4)
    (j0 j1 j2 j3 : Fin C.k)
    (h01 : j0 ≠ j1) (h02 : j0 ≠ j2) (h03 : j0 ≠ j3)
    (h12 : j1 ≠ j2) (h13 : j1 ≠ j3) (h23 : j2 ≠ j3)
    (hm01 : C.m j0 ≤ C.m j1) (hm12 : C.m j1 ≤ C.m j2) (hm23 : C.m j2 ≤ C.m j3) :
    n ≤ 4 * g + 2 := by
  have hall : ∀ j : Fin C.k, j = j0 ∨ j = j1 ∨ j = j2 ∨ j = j3 := by
    intro j
    have : j.1 = j0.1 ∨ j.1 = j1.1 ∨ j.1 = j2.1 ∨ j.1 = j3.1 := by
      have := j.2; have := j0.2; have := j1.2; have := j2.2; have := j3.2
      have : j0.1 ≠ j1.1 := fun h => h01 (Fin.ext h)
      have : j0.1 ≠ j2.1 := fun h => h02 (Fin.ext h)
      have : j0.1 ≠ j3.1 := fun h => h03 (Fin.ext h)
      have : j1.1 ≠ j2.1 := fun h => h12 (Fin.ext h)
      have : j1.1 ≠ j3.1 := fun h => h13 (Fin.ext h)
      have : j2.1 ≠ j3.1 := fun h => h23 (Fin.ext h)
      omega
    rcases this with h | h | h | h
    · exact Or.inl (Fin.ext h)
    · exact Or.inr (Or.inl (Fin.ext h))
    · exact Or.inr (Or.inr (Or.inl (Fin.ext h)))
    · exact Or.inr (Or.inr (Or.inr (Fin.ext h)))
  have hsum_d :
      (∑ i : Fin C.k, n / C.m i) = n / C.m j0 + n / C.m j1 + n / C.m j2 + n / C.m j3 := by
    let e : Fin 4 ≃ Fin C.k :=
      { toFun := fun t => match t.1 with | 0 => j0 | 1 => j1 | 2 => j2 | _ => j3
        invFun := fun j =>
          if j = j0 then ⟨0, by omega⟩
          else if j = j1 then ⟨1, by omega⟩
          else if j = j2 then ⟨2, by omega⟩
          else ⟨3, by omega⟩
        left_inv := fun t => by
          rcases t with ⟨_ | _ | _ | _ | t, ht⟩
          · simp
          · simp [h01.symm]
          · simp [h02.symm, h12.symm]
          · simp [h03.symm, h13.symm, h23.symm]
          · omega
        right_inv := fun j => by
          rcases hall j with rfl | rfl | rfl | rfl
          · simp
          · simp [h01.symm]
          · simp [h02.symm, h12.symm]
          · simp [h03.symm, h13.symm, h23.symm] }
    rw [← Equiv.sum_comp e (fun i => n / C.m i), Fin.sum_univ_four]
    rfl
  set d0 := n / C.m j0
  set d1 := n / C.m j1
  set d2 := n / C.m j2
  set d3 := n / C.m j3
  have hrh : 2 * g + d0 + d1 + d2 + d3 = 2 + 2 * n := by
    have := C.hrh
    rw [h0, hsum_d, hk] at this
    omega
  have h2d0 : 2 * d0 ≤ n := mul_div_le_of_le (C.hm_dvd j0) (C.hm_ge j0)
  have h2d1 : 2 * d1 ≤ n := mul_div_le_of_le (C.hm_dvd j1) (C.hm_ge j1)
  have h2d2 : 2 * d2 ≤ n := mul_div_le_of_le (C.hm_dvd j2) (C.hm_ge j2)
  have h2d3 : 2 * d3 ≤ n := mul_div_le_of_le (C.hm_dvd j3) (C.hm_ge j3)
  by_cases hm1_ge3 : 3 ≤ C.m j1
  · have h3d1 : 3 * d1 ≤ n := mul_div_le_of_le (C.hm_dvd j1) hm1_ge3
    have h3d2 : 3 * d2 ≤ n := mul_div_le_of_le (C.hm_dvd j2) (by omega)
    have h3d3 : 3 * d3 ≤ n := mul_div_le_of_le (C.hm_dvd j3) (by omega)
    omega
  · have hm0_eq2 : C.m j0 = 2 := by have := C.hm_ge j0; omega
    have hm1_eq2 : C.m j1 = 2 := by have := C.hm_ge j1; omega
    have h2n : 2 ∣ n := by rw [← hm0_eq2]; exact C.hm_dvd j0
    by_cases hm2_eq2 : C.m j2 = 2
    · have hD1 : n / 2 = 1 := by
        apply drop_common_dvd_eq_one C h0 j3 (n / 2) ⟨2, (Nat.div_mul_cancel h2n).symm⟩
        intro j hj
        rcases hall j with rfl | rfl | rfl | rfl
        · rw [hm0_eq2]
        · rw [hm1_eq2]
        · rw [hm2_eq2]
        · exact (hj rfl).elim
      have hn2 : n = 2 := by
        have := Nat.div_mul_cancel h2n
        omega
      have hm3_le2 : C.m j3 ≤ 2 := Nat.le_of_dvd (by omega) (hn2 ▸ C.hm_dvd j3)
      have hm3_eq2 : C.m j3 = 2 := by have := C.hm_ge j3; omega
      have hd_all : d0 = 1 ∧ d1 = 1 ∧ d2 = 1 ∧ d3 = 1 := by
        dsimp only [d0, d1, d2, d3]
        rw [hm0_eq2, hm1_eq2, hm2_eq2, hm3_eq2, hn2]
        decide
      omega
    · have hm2_ge3 : 3 ≤ C.m j2 := by have := C.hm_ge j2; omega
      by_cases hm2_ge4 : 4 ≤ C.m j2
      · have h4d2 : 4 * d2 ≤ n := mul_div_le_of_le (C.hm_dvd j2) hm2_ge4
        have h4d3 : 4 * d3 ≤ n := mul_div_le_of_le (C.hm_dvd j3) (by omega)
        omega
      · have hm2_eq3 : C.m j2 = 3 := by omega
        have h3n : 3 ∣ n := by rw [← hm2_eq3]; exact C.hm_dvd j2
        have h6n : 6 ∣ n := (by decide : Nat.Coprime 2 3).mul_dvd_of_dvd_of_dvd h2n h3n
        by_cases hm3_ge6 : 6 ≤ C.m j3
        · have h3d2 : 3 * d2 ≤ n := mul_div_le_of_le (C.hm_dvd j2) hm2_ge3
          have h6d3 : 6 * d3 ≤ n := mul_div_le_of_le (C.hm_dvd j3) hm3_ge6
          omega
        · have hm3_cases : C.m j3 = 3 ∨ C.m j3 = 4 ∨ C.m j3 = 5 := by omega
          rcases hm3_cases with hm3_3 | hm3_4 | hm3_5
          · obtain ⟨q, hq⟩ := h6n
            have hq1 : q = 1 := by
              apply drop_common_dvd_eq_one C h0 j3 q ⟨6, by rw [hq]; ring⟩
              intro j hj
              rcases hall j with rfl | rfl | rfl | rfl
              · rw [hm0_eq2, hq]; exact ⟨3, by omega⟩
              · rw [hm1_eq2, hq]; exact ⟨3, by omega⟩
              · rw [hm2_eq3, hq]; exact ⟨2, by omega⟩
              · exact (hj rfl).elim
            omega
          · have h4n : 4 ∣ n := by rw [← hm3_4]; exact C.hm_dvd j3
            have h12n : 12 ∣ n := (by decide : Nat.Coprime 3 4).mul_dvd_of_dvd_of_dvd h3n h4n
            obtain ⟨q, hq⟩ := h12n
            have h2q1 : 2 * q = 1 := by
              apply drop_common_dvd_eq_one C h0 j3 (2 * q) ⟨6, by rw [hq]; ring⟩
              intro j hj
              rcases hall j with rfl | rfl | rfl | rfl
              · rw [hm0_eq2, hq]; exact ⟨3, by omega⟩
              · rw [hm1_eq2, hq]; exact ⟨3, by omega⟩
              · rw [hm2_eq3, hq]; exact ⟨2, by omega⟩
              · exact (hj rfl).elim
            omega
          · have h5n : 5 ∣ n := by rw [← hm3_5]; exact C.hm_dvd j3
            have h30n : 30 ∣ n := (by decide : Nat.Coprime 6 5).mul_dvd_of_dvd_of_dvd h6n h5n
            obtain ⟨q, hq⟩ := h30n
            have h5q1 : 5 * q = 1 := by
              apply drop_common_dvd_eq_one C h0 j3 (5 * q) ⟨6, by rw [hq]; ring⟩
              intro j hj
              rcases hall j with rfl | rfl | rfl | rfl
              · rw [hm0_eq2, hq]; exact ⟨3, by omega⟩
              · rw [hm1_eq2, hq]; exact ⟨3, by omega⟩
              · rw [hm2_eq3, hq]; exact ⟨2, by omega⟩
              · exact (hj rfl).elim
            omega

private lemma exists_sorted_fin4 (f : Fin 4 → ℕ) :
    ∃ (j0 j1 j2 j3 : Fin 4),
      j0 ≠ j1 ∧ j0 ≠ j2 ∧ j0 ≠ j3 ∧ j1 ≠ j2 ∧ j1 ≠ j3 ∧ j2 ≠ j3 ∧
      f j0 ≤ f j1 ∧ f j1 ≤ f j2 ∧ f j2 ≤ f j3 := by
  let swapPair : Fin 4 → Fin 4 → Fin 4 × Fin 4 :=
    fun a b => if f a ≤ f b then (a, b) else (b, a)
  have hpair : ∀ a b : Fin 4, a ≠ b →
      let p := swapPair a b
      p.1 ≠ p.2 ∧ f p.1 ≤ f p.2 ∧ (∀ x, x = p.1 ∨ x = p.2 ↔ x = a ∨ x = b) := by
    intro a b hab
    dsimp only [swapPair]
    split_ifs with h
    · exact ⟨hab, h, fun _ => Iff.rfl⟩
    · exact ⟨hab.symm, by dsimp only; omega, fun _ => or_comm⟩
  let p01 := swapPair 0 1
  let p23 := swapPair 2 3
  let q0 := swapPair p01.1 p23.1
  let q3 := swapPair p01.2 p23.2
  let q12 := swapPair q0.2 q3.1
  have hp01 := hpair 0 1 (by decide)
  have hp23 := hpair 2 3 (by decide)
  have hdisj : ∀ x y, (x = p01.1 ∨ x = p01.2) → (y = p23.1 ∨ y = p23.2) → x ≠ y := by
    intro x y hx hy
    rw [hp01.2.2] at hx
    rw [hp23.2.2] at hy
    rcases hx with rfl | rfl <;> rcases hy with rfl | rfl <;> decide
  have hq0 := hpair p01.1 p23.1 (hdisj _ _ (Or.inl rfl) (Or.inl rfl))
  have hq3 := hpair p01.2 p23.2 (hdisj _ _ (Or.inr rfl) (Or.inr rfl))
  have hq02_ne_q31 : q0.2 ≠ q3.1 := by
    have h1 := (hq0.2.2 q0.2).mp (Or.inr rfl)
    have h2 := (hq3.2.2 q3.1).mp (Or.inl rfl)
    rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2
    · rw [h1, h2]; exact hp01.1
    · rw [h1, h2]; exact hdisj _ _ (Or.inl rfl) (Or.inr rfl)
    · rw [h1, h2]; exact (hdisj _ _ (Or.inr rfl) (Or.inl rfl)).symm
    · rw [h1, h2]; exact hp23.1
  have hq12 := hpair q0.2 q3.1 hq02_ne_q31
  refine ⟨q0.1, q12.1, q12.2, q3.2, ?_, ?_, ?_, hq12.1, ?_, ?_, ?_, hq12.2.1, ?_⟩
  · have h1 := (hq12.2.2 q12.1).mp (Or.inl rfl)
    rcases h1 with h1 | h1
    · rw [h1]; exact hq0.1
    · rw [h1]
      have ha := (hq0.2.2 q0.1).mp (Or.inl rfl)
      have hb := (hq3.2.2 q3.1).mp (Or.inl rfl)
      rcases ha with ha | ha <;> rcases hb with hb | hb
      · rw [ha, hb]; exact hp01.1
      · rw [ha, hb]; exact hdisj _ _ (Or.inl rfl) (Or.inr rfl)
      · rw [ha, hb]; exact (hdisj _ _ (Or.inr rfl) (Or.inl rfl)).symm
      · rw [ha, hb]; exact hp23.1
  · have h1 := (hq12.2.2 q12.2).mp (Or.inr rfl)
    rcases h1 with h1 | h1
    · rw [h1]; exact hq0.1
    · rw [h1]
      have ha := (hq0.2.2 q0.1).mp (Or.inl rfl)
      have hb := (hq3.2.2 q3.1).mp (Or.inl rfl)
      rcases ha with ha | ha <;> rcases hb with hb | hb
      · rw [ha, hb]; exact hp01.1
      · rw [ha, hb]; exact hdisj _ _ (Or.inl rfl) (Or.inr rfl)
      · rw [ha, hb]; exact (hdisj _ _ (Or.inr rfl) (Or.inl rfl)).symm
      · rw [ha, hb]; exact hp23.1
  · have ha := (hq0.2.2 q0.1).mp (Or.inl rfl)
    have hb := (hq3.2.2 q3.2).mp (Or.inr rfl)
    rcases ha with ha | ha <;> rcases hb with hb | hb
    · rw [ha, hb]; exact hp01.1
    · rw [ha, hb]; exact hdisj _ _ (Or.inl rfl) (Or.inr rfl)
    · rw [ha, hb]; exact (hdisj _ _ (Or.inr rfl) (Or.inl rfl)).symm
    · rw [ha, hb]; exact hp23.1
  · have h1 := (hq12.2.2 q12.1).mp (Or.inl rfl)
    rcases h1 with h1 | h1
    · rw [h1]
      have ha := (hq0.2.2 q0.2).mp (Or.inr rfl)
      have hb := (hq3.2.2 q3.2).mp (Or.inr rfl)
      rcases ha with ha | ha <;> rcases hb with hb | hb
      · rw [ha, hb]; exact hp01.1
      · rw [ha, hb]; exact hdisj _ _ (Or.inl rfl) (Or.inr rfl)
      · rw [ha, hb]; exact (hdisj _ _ (Or.inr rfl) (Or.inl rfl)).symm
      · rw [ha, hb]; exact hp23.1
    · rw [h1]; exact hq3.1
  · have h1 := (hq12.2.2 q12.2).mp (Or.inr rfl)
    rcases h1 with h1 | h1
    · rw [h1]
      have ha := (hq0.2.2 q0.2).mp (Or.inr rfl)
      have hb := (hq3.2.2 q3.2).mp (Or.inr rfl)
      rcases ha with ha | ha <;> rcases hb with hb | hb
      · rw [ha, hb]; exact hp01.1
      · rw [ha, hb]; exact hdisj _ _ (Or.inl rfl) (Or.inr rfl)
      · rw [ha, hb]; exact (hdisj _ _ (Or.inr rfl) (Or.inl rfl)).symm
      · rw [ha, hb]; exact hp23.1
    · rw [h1]; exact hq3.1
  · have h1 := (hq12.2.2 q12.1).mp (Or.inl rfl)
    rcases h1 with h1 | h1
    · rw [h1]; exact hq0.2.1
    · rw [h1]
      have ha := (hq0.2.2 q0.1).mp (Or.inl rfl)
      have hb := (hq3.2.2 q3.1).mp (Or.inl rfl)
      have hle01 : f q0.1 ≤ f p01.1 := by
        rcases ha with h | h
        · rw [h]
        · rcases (hq0.2.2 q0.2).mp (Or.inr rfl) with h2 | h2
          · rw [← h2]; exact hq0.2.1
          · exfalso; exact hq0.1 (h.trans h2.symm)
      have hle23 : f q0.1 ≤ f p23.1 := by
        rcases ha with h | h
        · rcases (hq0.2.2 q0.2).mp (Or.inr rfl) with h2 | h2
          · exfalso; exact hq0.1 (h.trans h2.symm)
          · rw [← h2]; exact hq0.2.1
        · rw [h]
      rcases hb with hb | hb
      · rw [hb]; exact hle01.trans hp01.2.1
      · rw [hb]; exact hle23.trans hp23.2.1
  · have h1 := (hq12.2.2 q12.2).mp (Or.inr rfl)
    rcases h1 with h1 | h1
    · rw [h1]
      have ha := (hq0.2.2 q0.2).mp (Or.inr rfl)
      have hb := (hq3.2.2 q3.2).mp (Or.inr rfl)
      have hge01 : f p01.2 ≤ f q3.2 := by
        rcases hb with h | h
        · rw [h]
        · rcases (hq3.2.2 q3.1).mp (Or.inl rfl) with h2 | h2
          · rw [← h2]; exact hq3.2.1
          · exfalso; exact hq3.1 (h2.trans h.symm)
      have hge23 : f p23.2 ≤ f q3.2 := by
        rcases hb with h | h
        · rcases (hq3.2.2 q3.1).mp (Or.inl rfl) with h2 | h2
          · exfalso; exact hq3.1 (h2.trans h.symm)
          · rw [← h2]; exact hq3.2.1
        · rw [h]
      rcases ha with ha | ha
      · rw [ha]; exact hp01.2.1.trans hge01
      · rw [ha]; exact hp23.2.1.trans hge23
    · rw [h1]; exact hq3.2.1

private theorem part1a_wiman_bound (g n : ℕ) (hg : 2 ≤ g) (hn : 1 ≤ n)
    (C : CyclicOrbifoldCover g n) : n ≤ 4 * g + 2 := by
  have h2sum : 2 * (∑ i : Fin C.k, n / C.m i) ≤ n * C.k :=
    two_mul_sum_le (fun i => n / C.m i) n (fun i => mul_div_le_of_le (C.hm_dvd i) (C.hm_ge i))
  have hrh := C.hrh
  by_cases hh2 : 2 ≤ C.h
  · have h4n : 4 * n ≤ 2 * n * C.h := by
      have := Nat.mul_le_mul_left (2 * n) hh2
      omega
    omega
  · by_cases hh1 : C.h = 1
    · rw [hh1] at hrh
      by_cases hk2 : 2 ≤ C.k
      · have h2nk : 2 * n ≤ n * C.k := by
          have := Nat.mul_le_mul_left n hk2
          omega
        omega
      · by_cases hk0 : C.k = 0
        · have hsum0 : (∑ i : Fin C.k, n / C.m i) = 0 := by
            have : ∀ (k' : ℕ) (hk' : k' = 0) (f : Fin k' → ℕ), (∑ i : Fin k', f i) = 0 := by
              intro k' hk' f; subst hk'; simp
            exact this C.k hk0 _
          rw [hsum0, hk0] at hrh
          omega
        · have hk1 : C.k = 1 := by omega
          let i0 : Fin C.k := ⟨0, by omega⟩
          have hsum_a : (∑ i : Fin C.k, C.a i) = C.a i0 := by
            have : ∀ (k' : ℕ) (hk' : k' = 1) (f : Fin k' → ℕ),
                (∑ i : Fin k', f i) = f ⟨0, by omega⟩ := by
              intro k' hk' f; subst hk'; simp
            exact this C.k hk1 C.a
          have hna : n ∣ C.a i0 := hsum_a ▸ C.ha_sum
          have hngcd : n ∣ n / C.m i0 := by
            rw [← C.ha_gcd i0]
            exact Nat.dvd_gcd hna dvd_rfl
          have hle : n ≤ n / C.m i0 := by
            have hpos : 0 < n / C.m i0 := by
              have hmul := Nat.div_mul_cancel (C.hm_dvd i0)
              by_contra h0'
              have hzero : n / C.m i0 = 0 := Nat.eq_zero_of_not_pos h0'
              rw [hzero, zero_mul] at hmul
              omega
            exact Nat.le_of_dvd hpos hngcd
          have hhalf : 2 * (n / C.m i0) ≤ n := mul_div_le_of_le (C.hm_dvd i0) (C.hm_ge i0)
          omega
    · have hh0 : C.h = 0 := by omega
      by_cases hk5 : 5 ≤ C.k
      · have h5n : 5 * n ≤ n * C.k := by
          have := Nat.mul_le_mul_left n hk5
          omega
        rw [hh0] at hrh
        omega
      · by_cases hk4 : C.k = 4
        · obtain ⟨j0, j1, j2, j3, h01, h02, h03, h12, h13, h23, hm01, hm12, hm23⟩ :=
            exists_sorted_fin4 (fun i : Fin 4 => C.m (Fin.cast hk4.symm i))
          exact wiman_k4_ordered C hg hn hh0 hk4
            (Fin.cast hk4.symm j0) (Fin.cast hk4.symm j1)
            (Fin.cast hk4.symm j2) (Fin.cast hk4.symm j3)
            (fun h => h01 (Fin.ext (by simpa using congrArg Fin.val h)))
            (fun h => h02 (Fin.ext (by simpa using congrArg Fin.val h)))
            (fun h => h03 (Fin.ext (by simpa using congrArg Fin.val h)))
            (fun h => h12 (Fin.ext (by simpa using congrArg Fin.val h)))
            (fun h => h13 (Fin.ext (by simpa using congrArg Fin.val h)))
            (fun h => h23 (Fin.ext (by simpa using congrArg Fin.val h)))
            hm01 hm12 hm23
        · by_cases hk3 : C.k = 3
          · exact wiman_k3 C hg hn hh0 hk3
          · have hk_le2 : C.k ≤ 2 := by omega
            have hnk : n * C.k ≤ 2 * n := by
              have := Nat.mul_le_mul_left n hk_le2
              omega
            rw [hh0] at hrh
            omega

/-! ### Part 1b: Sharpness (realization of `4g + 2`) -/

private theorem part1b_wiman_sharp (g : ℕ) (hg : 2 ≤ g) :
    Nonempty (CyclicOrbifoldCover g (4 * g + 2)) := by
  refine ⟨{
    h := 0
    k := 3
    m := fun i => match i.1 with | 0 => 2 | 1 => 2 * g + 1 | _ => 4 * g + 2
    a := fun i => match i.1 with | 0 => 2 * g + 1 | 1 => 2 * g | _ => 1
    hm_ge := fun i => by
      rcases i with ⟨_ | _ | _ | k, hk⟩
      · change 2 ≤ 2; omega
      · change 2 ≤ 2 * g + 1; omega
      · change 2 ≤ 4 * g + 2; omega
      · omega
    hm_dvd := fun i => by
      rcases i with ⟨_ | _ | _ | k, hk⟩
      · change 2 ∣ 4 * g + 2; exact ⟨2 * g + 1, by omega⟩
      · change 2 * g + 1 ∣ 4 * g + 2; exact ⟨2, by omega⟩
      · exact dvd_rfl
      · omega
    ha_gcd := fun i => by
      rcases i with ⟨_ | _ | _ | k, hk⟩
      · change Nat.gcd (2 * g + 1) (4 * g + 2) = (4 * g + 2) / 2
        have h1 : 4 * g + 2 = (2 * g + 1) * 2 := by omega
        rw [h1, Nat.gcd_eq_left ⟨2, rfl⟩, Nat.mul_div_cancel _ (by omega)]
      · change Nat.gcd (2 * g) (4 * g + 2) = (4 * g + 2) / (2 * g + 1)
        have h1 : 4 * g + 2 = (2 * g + 1) * 2 := by omega
        have h2 : (4 * g + 2) / (2 * g + 1) = 2 := by
          rw [h1, Nat.mul_div_cancel_left 2 (by omega)]
        rw [h2]
        apply Nat.dvd_antisymm
        · have hd1 : Nat.gcd (2 * g) (4 * g + 2) ∣ 4 * g :=
            (Nat.gcd_dvd_left (2 * g) (4 * g + 2)).trans ⟨2, by omega⟩
          have hd2 : Nat.gcd (2 * g) (4 * g + 2) ∣ 4 * g + 2 :=
            Nat.gcd_dvd_right (2 * g) (4 * g + 2)
          exact (Nat.dvd_add_right hd1).mp hd2
        · exact Nat.dvd_gcd ⟨g, by omega⟩ ⟨2 * g + 1, by omega⟩
      · change Nat.gcd 1 (4 * g + 2) = (4 * g + 2) / (4 * g + 2)
        rw [Nat.gcd_one_left, Nat.div_self (by omega)]
      · omega
    ha_sum := by
      rw [Fin.sum_univ_three]
      change 4 * g + 2 ∣ (2 * g + 1) + 2 * g + 1
      have : (2 * g + 1) + 2 * g + 1 = 4 * g + 2 := by omega
      rw [this]
    ha_gen := fun _ => by
      refine ⟨fun i => if i.1 = 2 then 1 else 0, ?_⟩
      rw [Fin.sum_univ_three]
      simp
    hrh := by
      rw [Fin.sum_univ_three]
      change 2 * g + 2 * (4 * g + 2) +
        ((4 * g + 2) / 2 + (4 * g + 2) / (2 * g + 1) + (4 * g + 2) / (4 * g + 2)) =
        2 + 2 * (4 * g + 2) * 0 + (4 * g + 2) * 3
      have h1 : (4 * g + 2) / 2 = 2 * g + 1 := by omega
      have h2 : (4 * g + 2) / (2 * g + 1) = 2 := by
        have : 4 * g + 2 = (2 * g + 1) * 2 := by omega
        rw [this, Nat.mul_div_cancel_left 2 (by omega)]
      have h3 : (4 * g + 2) / (4 * g + 2) = 1 := Nat.div_self (by omega)
      omega
  }⟩

/-! ### Part 2: Boundary-fixed torsion-freeness and puncture-forgetting order preservation -/

private theorem part2a_rotation_fixes_tangent {K : Type} [Field K] [CharZero K]
    (c s v₁ v₂ : K) (hrot : IsRotationMatrix c s) (hv : v₁ ≠ 0 ∨ v₂ ≠ 0)
    (hfix : FixesTangentVector c s v₁ v₂) : c = 1 ∧ s = 0 := by
  have h1 : (c - 1) * v₁ - s * v₂ = 0 := by
    have := hfix.1
    calc (c - 1) * v₁ - s * v₂ = (c * v₁ - s * v₂) - v₁ := by ring
      _ = v₁ - v₁ := by rw [this]
      _ = 0 := sub_self v₁
  have h2 : s * v₁ + (c - 1) * v₂ = 0 := by
    have := hfix.2
    calc s * v₁ + (c - 1) * v₂ = (s * v₁ + c * v₂) - v₂ := by ring
      _ = v₂ - v₂ := by rw [this]
      _ = 0 := sub_self v₂
  have hdet_v1 : ((c - 1) * (c - 1) + s * s) * v₁ = 0 := by
    calc ((c - 1) * (c - 1) + s * s) * v₁
        = (c - 1) * ((c - 1) * v₁ - s * v₂) + s * (s * v₁ + (c - 1) * v₂) := by ring
      _ = (c - 1) * 0 + s * 0 := by rw [h1, h2]
      _ = 0 := by ring
  have hdet_v2 : ((c - 1) * (c - 1) + s * s) * v₂ = 0 := by
    calc ((c - 1) * (c - 1) + s * s) * v₂
        = -s * ((c - 1) * v₁ - s * v₂) + (c - 1) * (s * v₁ + (c - 1) * v₂) := by ring
      _ = -s * 0 + (c - 1) * 0 := by rw [h1, h2]
      _ = 0 := by ring
  have hdet : (c - 1) * (c - 1) + s * s = 0 := by
    rcases hv with hv1 | hv2
    · exact (mul_eq_zero.mp hdet_v1).resolve_right hv1
    · exact (mul_eq_zero.mp hdet_v2).resolve_right hv2
  have h2c : (2 : K) * (1 - c) = 0 := by
    calc (2 : K) * (1 - c)
        = ((c - 1) * (c - 1) + s * s) - (c * c + s * s - 1) := by ring
      _ = 0 - (1 - 1) := by rw [hdet, hrot]
      _ = 0 := by ring
  have h2ne : (2 : K) ≠ 0 := by norm_num
  have hc1 : 1 - c = 0 := (mul_eq_zero.mp h2c).resolve_left h2ne
  have hc : c = 1 := by
    have := sub_eq_zero.mp hc1
    exact this.symm
  have hs2 : s * s = 0 := by
    rw [hc] at hrot
    calc s * s = (1 * 1 + s * s) - 1 := by ring
      _ = 1 - 1 := by rw [hrot]
      _ = 0 := sub_self 1
  have hs : s = 0 := by
    rcases mul_eq_zero.mp hs2 with h | h <;> exact h
  exact ⟨hc, hs⟩

private theorem part2b_torsion_free_kernel {G H : Type} [Group G] [Group H]
    (φ : G →* H)
    (hker : ∀ (x : G) (n : ℕ), φ x = 1 → 1 ≤ n → x ^ n = 1 → x = 1) :
    (∀ (x : G), (∃ m : ℕ, 1 ≤ m ∧ x ^ m = 1) →
      ∀ n : ℕ, 1 ≤ n → (x ^ n = 1 ↔ (φ x) ^ n = 1)) ∧
    (IsTorsionFree H → IsTorsionFree G) := by
  refine ⟨?_, ?_⟩
  · intro x ⟨m, hm, hxm⟩ n _
    constructor
    · intro hxn
      rw [← map_pow, hxn, map_one]
    · intro hφxn
      have hker_xn : φ (x ^ n) = 1 := by rw [map_pow, hφxn]
      have hpow : (x ^ n) ^ m = 1 := by
        rw [← pow_mul, mul_comm, pow_mul, hxm, one_pow]
      exact hker (x ^ n) m hker_xn hm hpow
  · intro hH x n hn hxn
    have hφx : φ x = 1 := hH (φ x) n hn (by rw [← map_pow, hxn, map_one])
    exact hker x n hφx hn hxn

end OMA.P_mo_273759

theorem OMA.solution : type_of% @OMA.S_mo_273759.main := by
  exact ⟨OMA.P_mo_273759.part1a_wiman_bound,
    OMA.P_mo_273759.part1b_wiman_sharp,
    OMA.P_mo_273759.part2a_rotation_fixes_tangent,
    OMA.P_mo_273759.part2b_torsion_free_kernel⟩
