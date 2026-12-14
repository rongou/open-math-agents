import OMAReductions.R_oeis_a391205_R1_H1_R3

/-!
A391205 (Robert Israel, https://oeis.org/A391205). Two decimal windows at
arbitrary scales, including the exceptional ending 65 of the parent step.

Write m=cD+h with D=10^j. Provided 196 c^12 h^2 < D, the block starting at
place jk in m^(k+1) agrees, modulo D, with (k+1)c^k m. Test these linear
expressions together with the trailing powers of m. H1 is an eight-digit
test for both c=1 and c=2. H2 keeps the unbounded case. Independently,
powers eight through fourteen force m = 1025 modulo 2560 for any exception
ending in five. Digit extraction uses the lemma of @ellisjr in R1.
-/

namespace OMA.R_oeis_a391205_R1_H1_R3_H2_R1

private theorem sameDigit {x y i d : ℕ} (h : x ≡ y [MOD 10^d]) (hi : i<d) :
    x/10^i%10 = y/10^i%10 := by
  have hh := h.of_dvd (pow_dvd_pow 10 hi : 10^(i+1) ∣ 10^d)
  rw [pow_succ] at hh
  exact (Nat.mod_mul_right_div_self x (10^i) 10).symm.trans
    ((congrArg (· / 10^i) hh).trans (Nat.mod_mul_right_div_self y (10^i) 10))

/- The suffix sieve only needs the top seven exponents. -/
set_option maxHeartbeats 1500000 in
theorem binary (m : ℕ) (hm : m%10=5)
    (miss : ¬ ∃ k, k ≤ 14 ∧ 7 ∈ Nat.digits 10 (m^k)) :
    m%2560=1025 := by
  have table : ∀ t : Fin 256, t.val ≠ 102 →
      ∃ l : Fin 7, ∃ i : Fin 9, i.val < l.val+8 ∧
        (10*t.val+5)^(l.val+8)/10^i.val%10=7 := by decide +kernel
  by_contra h
  let t : Fin 256 := ⟨m%2560/10,by omega⟩
  have ht : 10*t.val+5=m%2560 := by dsimp [t]; omega
  obtain ⟨l,i,hi,hit⟩ := table t (by omega)
  rw [ht] at hit
  apply miss
  refine ⟨l.val+8,by omega,OMA.R_oeis_a391205_R1.mem7 i.val _ ?_⟩
  let d := i.val+1
  have pow2 : 2^d ∣ 2560 := dvd_trans (pow_dvd_pow 2 (show d≤9 by dsimp [d]; omega)) (by decide)
  have he : m ≡ m%2560 [MOD 2560] := by simp [Nat.ModEq]
  have aux (x : ℕ) (hx : 5 ∣ x) : 5^d ∣ x^(l.val+8) :=
    dvd_trans (pow_dvd_pow 5 hi) (pow_dvd_pow_of_dvd hx _)
  have e5 := (aux m (by omega)).modEq_zero_nat.trans (aux (m%2560) (by omega)).zero_modEq_nat
  have hc : (2^d).Coprime (5^d) := ((show Nat.Coprime 2 5 by decide).pow_left d).pow_right d
  have e := (Nat.modEq_and_modEq_iff_modEq_mul hc).mp ⟨(he.of_dvd pow2).pow (l.val+8),e5⟩
  rw [← mul_pow,show 2*5=10 by decide] at e
  exact (sameDigit e (Nat.lt_succ_self _)).trans hit

-- Source: https://github.com/lefttosolve2/open-math-agents/pull/249127 (parent remainder estimate).
private theorem remainder (B m : ℤ) (hB : 0 < B) (hm : 0 ≤ m)
    (close : 16 * (m-B) ≤ B) (k : ℕ) (hk : k ≤ 14) :
    let E := m^k*B^2 - (B+k*(m-B))*B^(k+1)
    0 ≤ E ∧ E ≤ (k:ℤ)^2*(m-B)^2*B^k := by
  induction k with
  | zero => simp [pow_two]
  | succ k ih =>
    have prev := ih (by omega)
    dsimp only at prev ⊢
    let E := m^k*B^2 - (B+k*(m-B))*B^(k+1)
    change 0 ≤ E ∧ E ≤ _ at prev
    have ident : m^(k+1)*B^2 - (B+(k+1:ℕ)*(m-B))*B^(k+1+1)
        = m*E + k*(m-B)^2*B^(k+1) := by
      dsimp [E]; simp only [pow_succ]; ring
    rw [ident]
    constructor
    · exact add_nonneg (mul_nonneg hm prev.1) (by positivity)
    · have coef : m*(k:ℤ)^2 + k*B ≤ (k+1:ℤ)^2*B := by
        have kk : k ≤ 13 := by omega
        interval_cases k <;> norm_num at * <;> omega
      have prod := mul_le_mul_of_nonneg_right coef (show 0 ≤ (m-B)^2*B^k by positivity)
      have bound := mul_le_mul_of_nonneg_left prev.2 hm
      push_cast
      rw [pow_succ B k]
      nlinarith only [prod,bound]

/-- The quotient is taken at scale D^k, a finer scale than (cD)^k. -/
theorem tangent (D c m : ℤ) (hd : 0<D) (hc : 1≤ c) (hm : 0≤ m)
    (close : 196*c^12*(m-c*D)^2<D) (k : ℕ) (hk : k<14) :
    m^(k+1)/D^k=(c*D+(k+1:ℕ)*(m-c*D))*c^k := by
  let B := c*D
  have hc0 : 0<c := by omega
  have hb : 0<B := by dsimp [B]; positivity
  have h1 : 1 ≤ c^12 := one_le_pow₀ hc
  have hs : 196*(m-B)^2 < B := by
    change 196*c^12*(m-B)^2<D at close
    have hh := mul_le_mul_of_nonneg_right h1 (sq_nonneg (m-B))
    have hd' : D ≤ B := le_mul_of_one_le_left hd.le hc
    linarith
  have h16 : 16*(m-B) ≤ B := by nlinarith [sq_nonneg (14*(m-B)-1)]
  have he := remainder B m hb hm h16 (k+1) hk
  dsimp only at he
  let L := (B+((k+1:ℕ):ℤ)*(m-B))*c^k
  have idn : (m^(k+1)-L*D^k)*B^2 =
      m^(k+1)*B^2 - (B+((k+1:ℕ):ℤ)*(m-B))*B^(k+1+1) := by
    dsimp [L,B]; simp only [pow_succ,mul_pow]; ring
  rw [← idn] at he
  have kl : ((k+1:ℕ):ℤ)^2 ≤ 196 := by
    have h : ((k+1:ℕ):ℤ) ≤ 14 := by omega
    nlinarith
  have tight : ((k+1:ℕ):ℤ)^2*(m-B)^2*c^k < B := by
    have prod := mul_le_mul kl (pow_le_pow_right₀ hc (show k≤ 12+1 by omega))
      (show 0≤ c^k by positivity) (by norm_num)
    have h := mul_le_mul_of_nonneg_right prod (sq_nonneg (m-B))
    have hi := mul_lt_mul_of_pos_left close hc0
    change 196*c^12*(m-B)^2 < D at close
    rw [pow_succ c 12] at h
    change c*(196*c^12*(m-B)^2) < B at hi
    linarith
  have top : (m^(k+1)-L*D^k)*B^2 < D^k*B^2 := by
    apply lt_of_le_of_lt he.2
    have hh := mul_lt_mul_of_pos_right tight (show 0<D^k*B by positivity)
    dsimp [B] at hh ⊢
    simp only [pow_succ,mul_pow] at hh ⊢
    linarith
  have lo := nonneg_of_mul_nonneg_left he.1 (show 0<B^2 by positivity)
  have hi := (mul_lt_mul_iff_left₀ (show 0<B^2 by positivity)).mp top
  change _=L
  apply (Int.ediv_eq_iff_of_pos (by positivity)).mpr
  constructor <;> linarith

/-- A fixed eight-place calculation, independent of the scale j. -/
def H1 : Prop :=
  ∀ c r : ℕ, (c=1 ∧ r%2=1 ∨ c=2 ∧ r%10≠0) → r<10^8 →
    ∃ k i : ℕ, k<14 ∧ i<8 ∧
      (r^(k+1)/10^i%10=7 ∨ (k+1)*c^k*r/10^i%10=7)

/-- The unbounded case outside both families of intervals. -/
def H2 : Prop :=
  ∀ m : ℕ, 3 ≤ m → m%2560=1025 →
    (∀ k, k ≤ 14 → ∀ i, i ≤ 5 → m^k/10^i%10 ≠ 7) →
    (∀ j : ℕ, 2 ≤ j → (10:ℤ)^j ≤ |(m:ℤ)-10^j|^3) →
    (∀ j : ℕ, 2 ≤ j → (10:ℤ)^j ≤ 196*((m:ℤ)-10^j)^2) →
    (∀ j : ℕ, 2 ≤ j → (10:ℤ)^j ≤ 802816*((m:ℤ)-2*10^j)^2) →
    ∃ k, k ≤ 14 ∧ 7 ∈ Nat.digits 10 (m^k)

/-- In particular the interval about twice a power of ten works for
*every* base without a trailing zero, including even bases. -/
theorem neighborhood (cert : H1) (c m j : ℕ) (hj : 8 ≤ j)
    (mode : c=1 ∧ m%2=1 ∨ c=2 ∧ m%10≠0)
    (near : 196*(c:ℤ)^12*((m:ℤ)-c*10^j)^2<10^j) :
    ∃ k, k ≤ 14 ∧ 7 ∈ Nat.digits 10 (m^k) := by
  let r := m%10^8
  have hm : m ≡ r [MOD 10^8] := by simp [Nat.ModEq,r]
  obtain ⟨k,i,hk,hi,h⟩ := cert c r (by dsimp [r];omega) (Nat.mod_lt _ (by decide))
  refine ⟨k+1,hk,?_⟩
  rcases h with low|slope
  · exact OMA.R_oeis_a391205_R1.mem7 i _ ((sameDigit (hm.pow (k+1)) hi).trans low)
  let q := m^(k+1)/10^(j*k)
  have he : (q:ℤ) = ((c:ℤ)*10^j+((k+1:ℕ):ℤ)*(m-c*10^j))*c^k := by
    have hc : 1 ≤ (c:ℤ) := by omega
    dsimp [q]
    rw [pow_mul]
    exact_mod_cast tangent ((10:ℤ)^j) c m (by positivity) hc (by positivity) near k hk
  have hg : q ≡ (k+1)*c^k*m [MOD 10^j] := by
    rw [Nat.modEq_iff_dvd]
    push_cast at he ⊢
    rw [he]
    exact ⟨(k:ℤ)*c*c^k,by ring⟩
  have h8 := (hg.of_dvd (pow_dvd_pow 10 hj)).trans (hm.mul_left ((k+1)*c^k))
  apply OMA.R_oeis_a391205_R1.mem7 (j*k+i)
  rw [pow_add 10,← Nat.div_div_eq_div_mul]
  exact (sameDigit h8 hi).trans slope

private theorem early (m j c : ℕ) (hm : m%2560=1025) (hj : 2≤j) (hj' : j<8)
    (hc : c=1 ∨ c=2) : (10:ℤ)^j ≤ 196*((m:ℤ)-c*10^j)^2 := by
  have gap (x a : ℤ) (h : x≤ -a ∨ a≤x) (ha : 0≤a) : a^2 ≤ x^2 := by
    rcases h with h|h <;> nlinarith
  by_cases e : j≤3
  · have hh : 10 ≤ |(m:ℤ)-c*10^j| := by
      rw [le_abs]
      interval_cases j <;> rcases hc with rfl|rfl <;> norm_num <;> omega
    have hl := pow_le_pow_left₀ (by norm_num : (0:ℤ) ≤ 10) hh 2
    rw [sq_abs] at hl
    have hu := pow_le_pow_right₀ (by norm_num : (1:ℤ) ≤ 10) e
    linarith
  · have hl := gap ((m:ℤ)-c*10^j) 250 (by
      interval_cases j <;> rcases hc with rfl|rfl <;> norm_num <;> omega) (by decide)
    have hu := pow_le_pow_right₀ (by norm_num : (1:ℤ) ≤ 10) (show j≤7 by omega)
    linarith

theorem main : H1 → H2 → OMA.R_oeis_a391205_R1_H1_R3.H2 := by
  intro cert rest m hm last low cubic _
  by_contra miss
  have r := binary m last miss
  apply miss
  refine rest m hm r low cubic ?_ ?_
  · intro j hj
    by_cases h : 8 ≤ j
    · by_contra! hnear
      exact miss (neighborhood cert 1 m j h (by omega) (by simpa using hnear))
    · simpa using early m j 1 r hj (by omega) (.inl rfl)
  · intro j hj
    by_cases h : 8 ≤ j
    · by_contra! hnear
      exact miss (neighborhood cert 2 m j h (by omega) (by norm_num;exact hnear))
    · have hsmall := early m j 2 r hj (by omega) (.inr rfl)
      norm_num at hsmall
      linarith [sq_nonneg ((m:ℤ)-2*10^j)]

end OMA.R_oeis_a391205_R1_H1_R3_H2_R1
