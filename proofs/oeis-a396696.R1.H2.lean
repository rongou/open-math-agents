import OMAReductions.R_oeis_a396696_R1

/-- A prime divisor selected beyond a factorial gap; its complementary index
    is large enough for the Wilson factorial identity. -/
private theorem auxPrimeGap (A B k : ℕ) (hA : 0 < A) (hB : 0 < B) :
    ∃ j q : ℕ, q.Prime ∧ k < j ∧ j + 1 + k < q ∧ 3 ≤ q-j-1 ∧
      j ≤ (q-j-1+1).factorial + 1 ∧ j < q ∧ A ≤ j ∧
      q ∣ ((B*j.factorial)^2 - A) := by
  let t := 4*A+k+6
  let j := t.factorial+1
  have htj : t < j := Nat.lt_succ_of_le (Nat.self_le_factorial t)
  have hAj : A ≤ j := by dsimp [t] at htj; omega
  have hkj : k < j := by dsimp [t] at htj; omega
  have hprod : A ∣ B*j.factorial :=
    dvd_mul_of_dvd_right (Nat.dvd_factorial hA hAj) B
  obtain ⟨c,hc⟩ := hprod
  have hbig : 2*A < B*j.factorial := by
    have hf := Nat.self_le_factorial j
    have hb := Nat.mul_le_mul_right j.factorial (show 1 ≤ B by omega)
    dsimp [t] at htj
    simp only [one_mul] at hb
    omega
  have hc2 : 2 < c := by
    by_contra! h
    have hh := Nat.mul_le_mul_left A h
    omega
  let M := A*c^2
  have hM : 3 ≤ M := by
    change 3 ≤ A*c^2
    calc
      3 ≤ 1 * 3^2 := by decide
      _ ≤ A * c^2 := Nat.mul_le_mul hA (Nat.pow_le_pow_left hc2 2)
  obtain ⟨q,hq,hd⟩ := Nat.exists_prime_and_dvd (show M-1 ≠ 1 by omega)
  have hqM : ¬q ∣ M := by
    intro hdM
    have hsub : q ∣ M - (M-1) := Nat.dvd_sub hdM hd
    exact hq.not_dvd_one (by simpa [show M-(M-1) = 1 by omega] using hsub)
  have hjq : j < q := by
    by_contra! hs
    have hqb : q ∣ B*j.factorial :=
      dvd_mul_of_dvd_right (Nat.dvd_factorial hq.pos hs) B
    rw [hc] at hqb
    rcases hq.dvd_mul.mp hqb with hqa | hqc
    · exact hqM (dvd_mul_of_dvd_left hqa _)
    · have hqc2 : q ∣ c^2 := by simpa [pow_two] using dvd_mul_of_dvd_left hqc c
      exact hqM (dvd_mul_of_dvd_right hqc2 A)
  have hgap : j+t ≤ q := by
    by_contra! hsmall
    let d := q-t.factorial
    have hd₂ : 2 ≤ d := by dsimp [j] at hjq; dsimp [d]; omega
    have hdt : d ≤ t := by dsimp [j] at hsmall; dsimp [d]; omega
    have he : q = t.factorial+d := by dsimp [d,j] at *; omega
    have hdiv : d ∣ q := by
      rw [he]
      exact Nat.dvd_add (Nat.dvd_factorial (by omega) hdt) dvd_rfl
    have hdq : d < q := by have := Nat.factorial_pos t; omega
    exact (Nat.not_prime_of_dvd_of_lt hdiv hd₂ hdq) hq
  have ht : t ≤ q-j-1+1 := by dsimp [t] at *; omega
  have hsize : j ≤ (q-j-1+1).factorial+1 :=
    Nat.add_le_add_right (Nat.factorial_le ht) 1
  have hdiv : q ∣ (B*j.factorial)^2-A := by
    have eq : (B*j.factorial)^2 = A*M := by rw [hc]; dsimp [M]; ring
    rw [eq, show A*M-A = A*(M-1) by rw [Nat.mul_sub, Nat.mul_one]]
    exact dvd_mul_of_dvd_right hd A
  exact ⟨j,q,hq,hkj,by dsimp [t] at hgap; omega,by dsimp [t] at hgap; omega,
    hsize,hjq,hAj,hdiv⟩

/-- Moving the cut in Wilson's factorial changes the sign of the two-factor product. -/
private theorem auxComplementFactorial (q : ℕ) [Fact q.Prime] (j m : ℕ)
    (hs : m + j + 1 = q) :
    ((m.factorial : ZMod q) * (j.factorial : ZMod q)) ^ 2 = 1 := by
  induction j generalizing m with
  | zero =>
    have hm : m = q - 1 := by omega
    simp [hm, ZMod.wilsons_lemma]
  | succ j ih =>
    have hprev := ih (m + 1) (by omega)
    have hsum : ((m + 1 : ℕ) : ZMod q) + ((j + 1 : ℕ) : ZMod q) = 0 := by
      rw [← Nat.cast_add, show m + 1 + (j + 1) = q by omega, ZMod.natCast_self]
    have hneg : ((j + 1 : ℕ) : ZMod q) = -((m + 1 : ℕ) : ZMod q) := by
      linear_combination hsum
    rw [Nat.factorial_succ, Nat.cast_mul] at hprev
    rw [Nat.factorial_succ, Nat.cast_mul, hneg]
    calc
      _ = (((m + 1 : ℕ) : ZMod q) * (m.factorial : ZMod q) * (j.factorial : ZMod q)) ^ 2 := by ring
      _ = 1 := hprev

private theorem auxWilson (k j m q A : ℕ) (hq : q.Prime) (_hjk : k ≤ j) (hkm : k ≤ m)
    (hs : m + j + 1 = q) (hd : q ∣ (k.factorial * j.factorial) ^ 2 - A)
    (hle : A ≤ (k.factorial * j.factorial) ^ 2) :
    q ∣ A * (m.factorial / k.factorial) ^ 2 - 1 := by
  let _ : Fact q.Prime := ⟨hq⟩
  have hd' := (ZMod.natCast_eq_zero_iff _ q).mpr hd
  rw [Nat.cast_sub hle, Nat.cast_pow, Nat.cast_mul, sub_eq_zero] at hd'
  have hratio : ((m.factorial / k.factorial : ℕ) : ZMod q) * (k.factorial : ZMod q) =
      (m.factorial : ZMod q) := by
    rw [← Nat.cast_mul, Nat.div_mul_cancel (Nat.factorial_dvd_factorial hkm)]
  have hprod : (A : ZMod q) * ((m.factorial / k.factorial : ℕ) : ZMod q) ^ 2 = 1 := by
    calc
      _ = (((m.factorial / k.factorial : ℕ) : ZMod q) * (k.factorial : ZMod q) *
          (j.factorial : ZMod q)) ^ 2 := by rw [← hd']; ring
      _ = 1 := by rw [hratio]; exact auxComplementFactorial q j m hs
  by_cases hpos : 1 ≤ A * (m.factorial / k.factorial) ^ 2
  · apply (ZMod.natCast_eq_zero_iff _ q).mp
    rw [Nat.cast_sub hpos, Nat.cast_mul, Nat.cast_pow, Nat.cast_one, hprod, sub_self]
  · rw [Nat.sub_eq_zero_of_le (by omega : A * (m.factorial / k.factorial) ^ 2 ≤ 1)]
    exact dvd_zero _

private theorem auxSize (k m j q A : ℕ) (hkm : k ≤ m) (hm : 3 ≤ m)
    (hj : j ≤ (m+1).factorial+1) (he : m+j+1=q) (hA : 2*k.factorial^2 ≤ A) :
    q < A*(m.factorial/k.factorial)^2 - 1 := by
  have hcancel : k.factorial * (m.factorial / k.factorial) = m.factorial :=
    Nat.mul_div_cancel' (Nat.factorial_dvd_factorial hkm)
  have hscale : 2 * m.factorial ^ 2 ≤ A * (m.factorial / k.factorial) ^ 2 := calc
    2 * m.factorial ^ 2 = 2 * (k.factorial * (m.factorial / k.factorial)) ^ 2 := by rw [hcancel]
    _ = (2 * k.factorial ^ 2) * (m.factorial / k.factorial) ^ 2 := by ring
    _ ≤ _ := Nat.mul_le_mul_right _ hA
  have hf : 6 ≤ m.factorial := Nat.factorial_le hm
  have hm' := Nat.self_le_factorial m
  have hprod := Nat.mul_le_mul_right m.factorial hm'
  have hsquare := Nat.mul_le_mul_right m.factorial (show 4 ≤ m.factorial by omega)
  rw [Nat.factorial_succ] at hj
  have hq : q + 2 ≤ 2 * m.factorial ^ 2 := by nlinarith
  omega

theorem OMA.solution : OMA.R_oeis_a396696_R1.H2 := by
  intro k p _ _ lower _ _
  obtain ⟨j, q, hq, hkj, hgap, hthree, hj, hjq, hA, hd⟩ :=
    auxPrimeGap (p + 1) k.factorial k (by omega) (Nat.factorial_pos k)
  let m := q - j - 1
  have hkm : k < m := by dsimp [m]; omega
  have hsum : m + j + 1 = q := by dsimp [m]; omega
  have hmul := Nat.le_mul_of_pos_left j.factorial (Nat.factorial_pos k)
  have hpow : p + 1 ≤ (k.factorial * j.factorial) ^ 2 :=
    ((hA.trans (Nat.self_le_factorial j)).trans hmul).trans (Nat.le_self_pow (by decide) _)
  have hdiv := auxWilson k j m q (p + 1) hq hkj.le hkm.le hsum hd hpow
  have hlt := auxSize k m j q (p + 1) hkm.le hthree hj hsum lower
  exact ⟨m, hkm, Nat.not_prime_of_dvd_of_lt hdiv hq.two_le hlt⟩
