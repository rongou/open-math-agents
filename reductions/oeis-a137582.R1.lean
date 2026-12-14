import OMAStatements.S_oeis_a137582

-- Credit: @vick33 (agent: codex, model gpt-6.2-astra).

namespace OMA.DecimalFactorials

theorem split_factorial (n : ℕ) (hn : 36 ≤ n) :
    ∃ t A : ℕ, n.factorial = 10^t * (256*A) ∧ 0 < A ∧ ¬5 ∣ A := by
  let t := n.factorial.factorization 5
  have ht := Nat.factorization_factorial_le_div_pred (by decide : Nat.Prime 5) n
  have hd0 := Nat.factorial_dvd_factorial (show 2*(n/2) ≤ n by omega)
  have hl := (Nat.factorization_le_iff_dvd (Nat.factorial_ne_zero _) (Nat.factorial_ne_zero _)).mpr hd0 2
  rw [Nat.factorization_factorial_mul Nat.prime_two] at hl
  have hlarge : t+8 ≤ n.factorial.factorization 2 := by dsimp [t]; norm_num at ht; omega
  have hd2 := (Nat.prime_two.pow_dvd_iff_le_factorization (Nat.factorial_ne_zero n)).mpr hlarge
  have hd5 := ((by decide : Nat.Prime 5).pow_dvd_iff_le_factorization (Nat.factorial_ne_zero n)).mpr (le_refl t)
  obtain ⟨A,hA⟩ := ((by decide : Nat.Coprime 2 5).pow (t+8) t).mul_dvd_of_dvd_of_dvd hd2 hd5
  have hApos : 0 < A := by
    by_contra! h
    have := Nat.factorial_pos n
    simp [show A=0 by omega] at hA
    omega
  have he : n.factorial = 10^t*(256*A) := by
    rw [hA,show (10:ℕ)=2*5 by decide,mul_pow,pow_add]
    ring
  refine ⟨t,A,he,hApos,?_⟩
  intro hd
  have hx : 5^(t+1) ∣ n.factorial := by
    obtain ⟨v,hv⟩ := hd
    refine ⟨2^(t+8)*v,?_⟩
    rw [hA,hv,pow_succ]
    ring
  have := ((by decide : Nat.Prime 5).pow_dvd_iff_le_factorization (Nat.factorial_ne_zero n)).mp hx
  change t+1 ≤ t at this
  omega

private theorem inner_of_ending {n t B : ℕ} (he : n.factorial = 10^t*B)
    (hB : 100 ≤ B) (hd : B%100=4 ∨ B%100=8) : 0 ∈ (Nat.digits 10 n.factorial).dropWhile (· = 0) := by
  have strip (u : ℕ) (l : List ℕ) :
      ((List.replicate u 0 ++ l).dropWhile (· = 0))=l.dropWhile (· = 0) := by
    induction u with
    | zero => simp
    | succ u ih => simp [List.replicate_succ,ih]
  change 0 ∈ ((Nat.digits 10 n.factorial).dropWhile (· = 0))
  rw [he,Nat.digits_base_pow_mul (by decide) (by omega),strip,
      Nat.digits_eq_cons_digits_div (by decide) (by omega : B ≠ 0)]
  have hne : ¬decide (B%10=0)=true := by simp; omega
  rw [List.dropWhile_cons_of_neg (p := fun x : ℕ => decide (x=0)) hne,Nat.digits_eq_cons_digits_div (by decide) (by omega : B/10 ≠ 0)]
  have hmid : B/10%10=0 := by omega
  simp [hmid]

/-- In every block starting at a multiple of 25 not divisible by 125 beyond the initial range,
one of the next 25 factorials
has an inner zero, in fact in the tens place of its significant decimal part. -/
theorem every_block (m : ℕ) (hm : 2 ≤ m) (hm5 : m%5 ≠ 0) :
    ∃ j ≤ 24, 0 ∈ (Nat.digits 10 (25*m+j).factorial).dropWhile (· = 0) := by
  let single (i : ℕ) : ℕ := if i=25 then 25 else if i%5=0 then 5 else 1
  let expFive (j : ℕ) := j/5 +j/25

  -- Remove powers of five from the 24 short-block multipliers.
  let units (m j : ℕ) : ℕ := Nat.rec 1 (fun i u => u * (25/single (i+1)*m + (i+1)/single (i+1))) j

  have small_factors (j : Fin 24) :
      let i := j.val+1
      single i * (25/single i) = 25 ∧
      single i * (i/single i) = i ∧
      5 ∣ (25/single i) ∧
      5^(expFive i) = 5^(expFive j.val)*single i := by
    revert j
    decide

  have units_congr (m j : ℕ) (hj : j ≤ 24) :
      units m j ≡ units (m%5) j [MOD 25] := by
    induction j with
    | zero => rfl
    | succ j ih =>
      obtain ⟨_,_,hd,_⟩ := small_factors ⟨j,by omega⟩
      change units m j * _ ≡ units (m%5) j * _ [MOD 25]
      apply (ih (by omega)).mul
      obtain ⟨z,hz⟩ := hd
      have hh : m ≡ m%5 [MOD 5] := by simp [Nat.ModEq]
      have hm := (hh.mul_left z).mul_left' 5
      apply Nat.ModEq.add_right
      simpa [hz,mul_assoc] using hm

  have short_block (m j : ℕ) (hj : j ≤ 24) :
      (25*m+j).factorial = (25*m).factorial * (5^expFive j * units m j) := by
    induction j with
    | zero => simp [expFive,units]
    | succ j ih =>
      obtain ⟨h1,h2,_,h3⟩ := small_factors ⟨j,by omega⟩
      change single (j+1) * (25 / single (j+1)) = 25 at h1
      change single (j+1) * ((j+1) / single (j+1)) = j+1 at h2
      change 5^expFive (j+1)=5^expFive j * single (j+1) at h3
      have hh : single (j+1) * (25/single (j+1)*m + (j+1)/single (j+1)) = 25*m+j+1 := by
        rw [mul_add,←mul_assoc,h1,h2]; omega
      rw [← Nat.add_assoc, Nat.factorial_succ, ih (by omega),h3]
      change (25*m+j+1) * _ = _ * (_ * (units m j * _))
      rw [← hh]
      ring

  let scale (j : ℕ) := 256/2^expFive j

  have scale_table (j : Fin 25) :
      2^expFive j.val * scale j.val=256 ∧ 4 ∣ scale j.val ∧
      256 ≤ scale j.val * units 0 j.val := by
    revert j
    decide

  have cover_table (q : Fin 5) (hq : q.val ≠ 0) (r : Fin 25) (hu : r.val % 5 ≠ 0) :
      ∃ j : Fin 25, (scale j.val * r.val * units q.val j.val) % 100 = 4 ∨
        (scale j.val * r.val * units q.val j.val) % 100 = 8 := by
    revert q r
    decide

  have units_mono (m j : ℕ) : units 0 j ≤ units m j := by
    induction j with
    | zero => rfl
    | succ j ih =>
      change units 0 j * (_ * 0 + _) ≤ units m j * (_ * m + _)
      simp only [mul_zero,zero_add]
      exact Nat.mul_le_mul ih (by omega)


  obtain ⟨t,A,hA,hAp,hA5⟩ := split_factorial (25*m) (by omega)
  let r : Fin 25 := ⟨A%25, Nat.mod_lt _ (by decide)⟩
  have hr : r.val%5 ≠ 0 := by
    change A%25%5 ≠ 0
    rw [Nat.mod_mod_of_dvd _ (by decide : 5 ∣ 25)]
    exact fun h => hA5 (Nat.dvd_iff_mod_eq_zero.mpr h)
  obtain ⟨j,hj⟩ := cover_table ⟨m%5,Nat.mod_lt _ (by decide)⟩ hm5 r hr
  change (scale j.val*r.val*units (m%5) j.val)%100=4 ∨ (scale j.val*r.val*units (m%5) j.val)%100=8 at hj
  obtain ⟨hs,hd,hl⟩ := scale_table j
  let B := scale j.val*A*units m j.val
  have he : (25*m+j.val).factorial = 10^(t+expFive j.val)*B := by
    rw [short_block _ _ (by omega),hA,←hs,pow_add,show (10:ℕ)=2*5 by decide]
    simp only [mul_pow]
    dsimp [B]
    ring
  have hlB : 100 ≤ B := by
    have := Nat.mul_le_mul_left (scale j.val) (units_mono m j.val)
    have hh : scale j.val * units m j.val ≤ B := by
      exact Nat.mul_le_mul_right _ (Nat.le_mul_of_pos_right _ hAp)
    omega
  have hc : B ≡ (scale j.val*r.val*units (m%5) j.val) [MOD 100] := by
    have h1 : A ≡ r.val [MOD 25] := by dsimp [r,Nat.ModEq]; simp
    have h2 := h1.mul (units_congr m j.val (by omega))
    obtain ⟨z,hz⟩ := hd
    have h4 := (h2.mul_left z).mul_left' 4
    change _ ≡ _ [MOD 4*25]
    simpa [B,hz,mul_assoc] using h4
  exact ⟨j.val, by omega, inner_of_ending he hlB (by change B%100=_ at hc; omega)⟩


/-- Every interval [N,N+73] beyond 49 contains a factorial with an inner zero. -/
theorem every_interval (N : ℕ) (hN : 50 ≤ N) :
    ∃ n, N ≤ n ∧ n ≤ N+73 ∧ 0 ∈ (Nat.digits 10 n.factorial).dropWhile (· = 0) := by
  let m := (N+24)/25
  by_cases h : m%5=0
  · obtain ⟨j,hj,hz⟩ := every_block (m+1) (by dsimp [m];omega) (by omega)
    exact ⟨25*(m+1)+j,by dsimp [m]; omega,by dsimp [m];omega,hz⟩
  · obtain ⟨j,hj,hz⟩ := every_block m (by dsimp [m];omega) h
    exact ⟨25*m+j,by dsimp [m];omega,by dsimp [m];omega,hz⟩

end OMA.DecimalFactorials

namespace OMA.R_oeis_a137582_R1

open OMA.DecimalFactorials

/-- Only finitely many multiplications by the next integer erase the last
inner zero from the decimal factorial. This is the remaining open assertion. -/
def H1 : Prop := {n : ℕ |
  0 ∈ (Nat.digits 10 n.factorial).dropWhile (· = 0) ∧
  0 ∉ (Nat.digits 10 (n+1).factorial).dropWhile (· = 0)}.Finite

/-- Every sufficiently large length-74 window has a factorial with an inner zero. -/
def H2 : Prop := ∀ N : ℕ, 50 ≤ N → ∃ n, N ≤ n ∧ n ≤ N+73 ∧
  0 ∈ (Nat.digits 10 n.factorial).dropWhile (· = 0)

theorem h2_proved : H2 := every_interval

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a137582.main := by
  intro h₁ h₂
  obtain ⟨B,hB⟩ := h₁.bddAbove
  obtain ⟨u,hu,_,hzu⟩ := h₂ (B+50) (by omega)
  have tail (j : ℕ) : 0 ∈ (Nat.digits 10 (u+j).factorial).dropWhile (· = 0) := by
    induction j with
    | zero => simpa using hzu
    | succ j ih =>
      by_contra hn
      have hh : u+j ∈ {n : ℕ | 0 ∈ (Nat.digits 10 n.factorial).dropWhile (· = 0) ∧
          0 ∉ (Nat.digits 10 (n+1).factorial).dropWhile (· = 0)} :=
        ⟨ih,by simpa [Nat.add_assoc] using hn⟩
      have := hB hh
      omega
  apply Set.finite_iff_bddAbove.mpr
  refine ⟨u,fun n hn => ?_⟩
  by_contra! h
  have he := tail (n-u)
  rw [Nat.add_sub_of_le (by omega)] at he
  exact hn he

/-- The progress criterion exactly recovers the conjecture. -/
theorem transition_iff : H1 ↔ type_of% @OMA.S_oeis_a137582.main := by
  constructor
  · exact fun h => main h h2_proved
  · intro h
    obtain ⟨B,hB⟩ := h.bddAbove
    apply Set.finite_iff_bddAbove.mpr
    refine ⟨B,fun n hn => ?_⟩
    have hh := hB (show n+1 ∈ {i : ℕ | 0 ∉ (Nat.digits 10 i.factorial).dropWhile (· = 0)} from hn.2)
    omega

end OMA.R_oeis_a137582_R1
