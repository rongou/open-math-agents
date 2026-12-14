import OMAReductions.R_oeis_a391205_R1

/-! A leading-block test, on both sides of every power of ten. It uses the
digit-extraction lemma of the parent reduction by @ellisjr. -/
namespace OMA.R_oeis_a391205_R1_H1_R3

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

private theorem leadingQuotient (B m : ℤ) (hB : 0 < B) (hm : 0 ≤ m) (l : ℕ) (hk : l+1 ≤ 14)
    (close : 196*(m-B)^2 < B) :
    m^(l+1) / B^l = B+(l+1:ℤ)*(m-B) := by
  have tight : 16*(m-B) ≤ B := by nlinarith [sq_nonneg (14*(m-B)-1)]
  have he := remainder B m hB hm tight (l+1) hk
  dsimp only at he
  push_cast at he
  have size : (l+1:ℤ)^2 ≤ 196 := by
    have ll : (l:ℤ) ≤ 13 := by exact_mod_cast (show l ≤ 13 by omega)
    nlinarith [mul_nonneg (show 0 ≤ (l:ℤ)+15 by positivity) (show 0 ≤ 13-(l:ℤ) by omega)]
  have small := lt_of_le_of_lt (mul_le_mul_of_nonneg_right size (sq_nonneg (m-B))) close
  have hi := mul_lt_mul_of_pos_right small (show 0<B^(l+1) by positivity)
  have both := he.1
  have top := lt_of_le_of_lt he.2 hi
  apply (Int.ediv_eq_iff_of_pos (by positivity)).mpr
  constructor
  · apply (mul_le_mul_iff_left₀ (show 0<B^2 by positivity)).mp
    simp only [pow_succ B] at both
    nlinarith only [both]
  · apply (mul_lt_mul_iff_left₀ (show 0<B^2 by positivity)).mp
    simp only [pow_succ B] at top
    nlinarith only [top]

private theorem extractSeven (n s : ℕ)
    (h : (n/10^s%100)%10=7 ∨ (n/10^s%100)/10=7) : 7 ∈ Nat.digits 10 n := by
  rcases h with h|h
  · apply OMA.R_oeis_a391205_R1.mem7 s; omega
  · apply OMA.R_oeis_a391205_R1.mem7 (s+1)
    rw [pow_succ,← Nat.div_div_eq_div_mul]
    omega

private theorem leadingHit (m j : ℕ) (hj : 2 ≤ j) (odd : m%2=1) (other : m%100 ≠ 65)
    (close : 196*((m:ℤ)-10^j)^2 < 10^j) :
    ∃ k, k ≤ 14 ∧ 7 ∈ Nat.digits 10 (m^k) := by
  have table : ∀ r : Fin 100, r.val%2=1 → r.val ≠ 65 →
      ∃ l : Fin 14, let v := ((l.val+1)*r.val)%100
        v%10=7 ∨ v/10=7 := by decide +kernel
  obtain ⟨l,hl⟩ := table ⟨m%100,by omega⟩ (by simp; omega) (by simpa using other)
  let k := l.val+1
  have hk : k ≤ 14 := by have := l.isLt; dsimp [k]; omega
  refine ⟨k,hk,extractSeven _ (j*l.val) ?_⟩
  let Q := m^k / 10^(j*l.val)
  have he : (Q:ℤ) = 10^j+(k:ℤ)*((m:ℤ)-10^j) := by
    dsimp only [Q,k]; rw [Int.natCast_ediv]; push_cast
    rw [pow_mul]
    exact leadingQuotient _ _ (by positivity) (by positivity) l.val hk close
  have hB : (10:ℤ)^j=100*10^(j-2) := by
    conv_lhs => rw [show j=2+(j-2) by omega,pow_add]
    norm_num
  have formula : (Q:ℤ) = (k:ℤ)*(m:ℤ)+100*((10:ℤ)^(j-2)*(1-(k:ℤ))) := by
    rw [he,hB]; ring
  have eqmod : Q%100 = k*(m%100)%100 := by
    have h : (Q:ℤ)%100 = ((k:ℤ)*m)%100 := by omega
    have hn : Q%100=(k*m)%100 := by exact_mod_cast h
    simpa [Nat.mul_mod] using hn
  change (Q%100)%10=7 ∨ (Q%100)/10=7
  rw [eqmod]
  exact hl

private theorem cubicHit (m j : ℕ) (hj : 2 ≤ j) (last : m%10=5)
    (close : |(m:ℤ)-10^j|^3 < 10^j) : 7 ∈ Nat.digits 10 (m^3) := by
  let B : ℤ := 10^j
  let h : ℤ := m-B
  let U := B^2+3*B*h+3*h^2
  have hB : 0<B := by dsimp [B]; positivity
  have hsmall : |h^3|<B := by simpa only [abs_pow] using close
  obtain ⟨lo,hi⟩ := abs_lt.mp hsmall
  have expansion : (m:ℤ)^3 = U*B+h^3 := by dsimp [U,h]; ring
  let Q := m^3/10^j
  have quot : (Q:ℤ) = U ∨ (Q:ℤ) = U-1 := by
    have calcQ : (Q:ℤ) = (m:ℤ)^3 / B := by dsimp [Q,B]
    rw [calcQ]
    by_cases sg : 0 ≤ h^3
    · left; apply (Int.ediv_eq_iff_of_pos hB).mpr; omega
    · right; apply (Int.ediv_eq_iff_of_pos hB).mpr; constructor <;> nlinarith only [lo,hi,expansion,sg]
  let t : ℤ := (m/10:ℕ)
  let u : ℤ := 10^(j-2)
  have mrep : (m:ℤ)=10*t+5 := by dsimp [t]; omega
  have brep : B=100*u := by
    dsimp [B,u]
    conv_lhs => rw [show j=2+(j-2) by omega,pow_add]
    norm_num
  have ue : U = 75+100*(100*u^2-30*u*t-15*u+3*t^2+3*t) := by
    dsimp only [U,h]; rw [mrep,brep]; ring
  apply extractSeven _ j
  right
  change (Q%100)/10=7
  have zz : (Q:ℤ)%100=74 ∨ (Q:ℤ)%100=75 := by omega
  omega

/-- Odd bases prime to ten must stay outside the quadratic neighborhoods. -/
def H1 : Prop := ∀ m : ℕ, 3 ≤ m → m%2=1 → m%10 ≠ 5 →
    (∀ k, k ≤ 14 → ∀ i, i ≤ 5 → m^k/10^i%10 ≠ 7) →
    (∀ j : ℕ, 2 ≤ j → (10:ℤ)^j ≤ 196*((m:ℤ)-10^j)^2) →
    ∃ k, k ≤ 14 ∧ 7 ∈ Nat.digits 10 (m^k)

/-- Bases ending in five must stay outside the cubic neighborhoods as well. -/
def H2 : Prop := ∀ m : ℕ, 3 ≤ m → m%10=5 →
    (∀ k, k ≤ 14 → ∀ i, i ≤ 5 → m^k/10^i%10 ≠ 7) →
    (∀ j : ℕ, 2 ≤ j → (10:ℤ)^j ≤ |(m:ℤ)-10^j|^3) →
    (m%100 ≠ 65 → ∀ j : ℕ, 2 ≤ j → (10:ℤ)^j ≤ 196*((m:ℤ)-10^j)^2) →
    ∃ k, k ≤ 14 ∧ 7 ∈ Nat.digits 10 (m^k)

theorem main : H1 → H2 → OMA.R_oeis_a391205_R1.H1 := by
  intro u v m hm _ odd low
  by_contra bad
  have far (r : m%100 ≠ 65) (j : ℕ) (hj : 2 ≤ j) :
      (10:ℤ)^j ≤ 196*((m:ℤ)-10^j)^2 :=
    le_of_not_gt fun close => bad (leadingHit m j hj odd r close)
  by_cases last : m%10=5
  · apply bad (v m hm last low ?_ far)
    intro j hj
    exact le_of_not_gt fun close => bad ⟨3,by decide,cubicHit m j hj last close⟩
  · exact bad (u m hm odd last low (far (by omega)))

end OMA.R_oeis_a391205_R1_H1_R3
