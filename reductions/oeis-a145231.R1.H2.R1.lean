import OMAReductions.R_oeis_a145231_R1

namespace OMA.R_oeis_a145231_R1_H2_R1

/- The order argument and finite screen are from @Deldor14’s December 5
   desk notes #1416804, #1416946 and #1422080. -/

private theorem next (r : ℕ) : (((fun x : ℕ => x^2-2)^[r+1]) 3) = (((fun x : ℕ => x^2-2)^[r]) 3) ^ 2 - 2 :=
  Function.iterate_succ_apply' _ _ _

private theorem lower (r : ℕ) : 3 ≤ (((fun x : ℕ => x^2-2)^[r]) 3) := by
  induction r with
  | zero => decide
  | succ r ih =>
    rw [next]
    have := Nat.mul_self_le_mul_self ih
    rw [sq]; omega

private theorem term_odd (r : ℕ) : (((fun x : ℕ => x^2-2)^[r]) 3) % 2 = 1 := by
  induction r with
  | zero => decide
  | succ r ih =>
    have h := lower r
    have hs : 2 ≤ (((fun x : ℕ => x^2-2)^[r]) 3) ^ 2 := by nlinarith
    have he := Nat.sub_add_cancel hs
    have hm : (((fun x : ℕ => x^2-2)^[r]) 3) ^ 2 % 2 = 1 := by simp [Nat.pow_mod,ih]
    rw [next]; omega

private theorem trace_power {K : Type*} [Field K] (z y : K) (hs : z+y=3) (hm : z*y=1) (r : ℕ) :
    ((((fun x : ℕ => x^2-2)^[r]) 3) : K) = z^(2^r)+y^(2^r) := by
  induction r with
  | zero => simpa using hs.symm
  | succ r ih =>
    have h := lower r
    have hb : 2≤(((fun x : ℕ => x^2-2)^[r]) 3) ^ 2 := by nlinarith
    rw [next,Nat.cast_sub hb,Nat.cast_pow,Nat.cast_ofNat,ih]
    simp only [pow_succ 2 r,pow_mul]
    have hprod : z^(2^r)*y^(2^r)=1 := by rw [←mul_pow,hm,one_pow]
    linear_combination 2*hprod

/-- Each prime divisor selects a Frobenius eigenvalue of exact order 2^(r+2). -/
theorem order_divides_adjacent (r p : ℕ) (hp : p.Prime) (hd : p ∣ (((fun x : ℕ => x^2-2)^[r]) 3)) :
    2^(r+2) ∣ p-1 ∨ 2^(r+2) ∣ p+1 := by
  have hp2 : p≠2 := by
    rintro rfl
    have := Nat.mod_eq_zero_of_dvd hd
    have := term_odd r
    omega
  letI : Fact p.Prime := ⟨hp⟩
  let K := AlgebraicClosure (ZMod p)
  have two : (2:K) ≠ 0 := by
    change ¬((2:ℕ):K)=0
    rw [CharP.cast_eq_zero_iff K p]
    exact fun h => (Nat.dvd_prime Nat.prime_two).mp h |>.elim (fun h => hp.ne_one h) hp2
  obtain ⟨s,hs⟩ := IsAlgClosed.exists_pow_nat_eq (5:K) (by decide : 0<2)
  let z : K := (3+s)/2
  let y : K := (3-s)/2
  have hsum : z+y=3 := by
    change (3+s)/2+(3-s)/2=(3:K)
    rw [←add_div,div_eq_iff two]; ring
  have hmul : z*y=1 := by
    change ((3+s)/2)*((3-s)/2)=(1:K)
    rw [div_mul_div_comm,div_eq_iff (mul_ne_zero two two)]; linear_combination -hs
  have nz : z≠0 := by intro h; simp [h] at hmul
  have zero := (CharP.cast_eq_zero_iff K p ((((fun x : ℕ => x^2-2)^[r]) 3))).mpr hd
  rw [trace_power z y hsum hmul] at zero
  have hpows : z^(2^r)*y^(2^r)=1 := by rw [←mul_pow,hmul,one_pow]
  have hneg : z^(2^(r+1)) = -1 := by
    rw [pow_succ,pow_mul]
    linear_combination z^(2^r)*zero - hpows
  have hnot : z^(2^(r+1))≠1 := by
    rw [hneg]; intro h; apply two; linear_combination -h
  have hone : z^(2^((r+1)+1))=1 := by rw [pow_succ,pow_mul,hneg]; norm_num
  have ord : orderOf z = 2^(r+2) := orderOf_eq_prime_pow hnot hone
  have eqz : z^2+1=3*z := by linear_combination z*hsum - hmul
  have hf : (z^p)^2+1=3*(z^p) := by
    change (frobenius K p z)^2 + 1 = 3 * frobenius K p z
    simpa only [map_add,map_pow,map_one,map_mul,map_ofNat] using congrArg (frobenius K p) eqz
  have roots : (z^p-z)*(z^p-y)=0 := by
    linear_combination hf - z^p*hsum + hmul
  rcases mul_eq_zero.mp roots with hz|hy
  · left
    have he : z^(p-1)*z=z := by
      rw [←pow_succ, Nat.sub_add_cancel hp.pos]
      exact sub_eq_zero.mp hz
    rw [←ord]; apply orderOf_dvd_of_pow_eq_one
    exact mul_right_cancel₀ nz (he.trans (one_mul z).symm)
  · right
    rw [←ord]; apply orderOf_dvd_of_pow_eq_one
    rw [pow_succ,sub_eq_zero.mp hy,mul_comm,hmul]


/- The four Fibonacci doubling identities through factor_pow are reused from the
merged parent reduction oeis-a145231.R1. -/
private theorem factor_sub_le (m : ℕ) : Nat.fib m ≤ 2 * Nat.fib (m + 1) := by
  have h : Nat.fib m ≤ Nat.fib (m + 1) := Nat.fib_le_fib_succ
  omega

private theorem cassini (m : ℕ) :
    (Nat.fib (m + 1) : ℤ) ^ 2 - (Nat.fib m : ℤ) * Nat.fib (m + 1) - (Nat.fib m : ℤ) ^ 2 = (-1) ^ m := by
  induction m with
  | zero => decide
  | succ m ih =>
    have h : (Nat.fib (m + 1 + 1) : ℤ) = Nat.fib m + Nat.fib (m + 1) :=
      by exact_mod_cast (Nat.fib_add_two (n := m))
    rw [h, pow_succ]
    linear_combination -ih

private theorem factor_double (m : ℕ) (hm : Even m) :
    2 * Nat.fib (2 * m + 1) - Nat.fib (2 * m) = (2 * Nat.fib (m + 1) - Nat.fib m) ^ 2 - 2 := by
  have hs := factor_sub_le m
  have ht := factor_sub_le (2 * m)
  let a : ℕ := 2 * Nat.fib (m + 1) - Nat.fib m
  let b : ℕ := 2 * Nat.fib (2 * m + 1) - Nat.fib (2 * m)
  change b = a ^ 2 - 2
  have h : (b : ℤ) = (a : ℤ) ^ 2 - 2 := by
    dsimp only [a, b]
    rw [Nat.cast_sub hs, Nat.cast_sub ht, Nat.fib_two_mul_add_one, Nat.fib_two_mul]
    push_cast [Nat.cast_sub hs]
    have hc := cassini m
    rw [hm.neg_one_pow] at hc
    linear_combination -2 * hc
  have hbound : 2 ≤ a ^ 2 := by
    have hnonneg : (0 : ℤ) ≤ (b : ℤ) := by positivity
    rw [h] at hnonneg
    exact_mod_cast sub_nonneg.mp hnonneg
  exact Int.ofNat_inj.mp (by simpa [Nat.cast_sub hbound] using h)

private theorem factor_pow (r : ℕ) :
    2 * Nat.fib (2 ^ (r + 1) + 1) - Nat.fib (2 ^ (r + 1)) = ((fun x : ℕ => x ^ 2 - 2)^[r]) 3 := by
  induction r with
  | zero => decide
  | succ r ih =>
    have he : Even ((2 : ℕ) ^ (r + 1)) := even_iff_two_dvd.mpr ⟨2 ^ r, by rw [pow_succ']⟩
    rw [pow_succ', factor_double _ he, ih, Function.iterate_succ_apply']

/-- The factor at this stage divides the next doubled Fibonacci number. -/
theorem term_divides_fibonacci (r : ℕ) : (((fun x : ℕ => x^2-2)^[r]) 3) ∣ Nat.fib (2^(r+2)) := by
  rw [show (2:ℕ)^(r+2)=2*(2^(r+1)) by rw [pow_succ']]
  rw [Nat.fib_two_mul, factor_pow]
  exact dvd_mul_left _ _

/-- A repeated prime divisor transfers to the adjacent Fibonacci index selected
by the exact power-of-two order. -/
theorem repeated_prime_fibonacci (r p : ℕ) (hp : p.Prime) (hd : p^2 ∣ (((fun x : ℕ => x^2-2)^[r]) 3)) :
    (2^(r+2) ∣ p-1 ∧ p^2 ∣ Nat.fib (p-1)) ∨
    (2^(r+2) ∣ p+1 ∧ p^2 ∣ Nat.fib (p+1)) := by
  have hpterm : p ∣ (((fun x : ℕ => x^2-2)^[r]) 3) := (dvd_pow_self p (by decide : 2≠0)).trans hd
  have hf := hd.trans (term_divides_fibonacci r)
  rcases order_divides_adjacent r p hp hpterm with q|q
  · exact Or.inl ⟨q,hf.trans (Nat.fib_dvd _ _ q)⟩
  · exact Or.inr ⟨q,hf.trans (Nat.fib_dvd _ _ q)⟩
set_option maxHeartbeats 0 in
private theorem small_squarefree : ∀ r ∈ List.range 5, Squarefree ((((fun x : ℕ => x^2-2)^[r]) 3)) := by
  decide +kernel

/- All potential divisors in the two allowed progressions. The integer tests
also cover composite candidates and avoid a primality oracle. -/
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem progression_table : ∀ r ∈ List.range 15, 5 ≤ r →
    ∀ j ∈ List.range (65537 / (2^(r+2)) + 1),
    let x := 2^(r+2)*j
    (2 ≤ x+1 → ¬(x+1)^2 ∣ (((fun x : ℕ => x^2-2)^[r]) 3)) ∧ (2 ≤ x-1 → ¬(x-1)^2 ∣ (((fun x : ℕ => x^2-2)^[r]) 3)) := by
  decide +kernel

/-- No prime at most 65536 divides any term of the infinite iteration twice. -/
theorem exclude_small_prime_squares (r p : ℕ) (hp : p.Prime) (hb : p≤65536) :
    ¬p^2 ∣ (((fun x : ℕ => x^2-2)^[r]) 3) := by
  intro hd
  by_cases sm : r<5
  · have hs := small_squarefree r (List.mem_range.mpr sm)
    exact Nat.squarefree_iff_prime_squarefree.mp hs p hp (by simpa [pow_two] using hd)
  have pd := (dvd_pow_self p (by decide : 2≠0)).trans hd
  let M := (2:ℕ)^(r+2)
  have pos : 0<M := by positivity
  have p2 := hp.two_le
  have constrain (u : ℕ) (hu : 0<u) (hmax : u≤65537) (hv : M∣u) :
      ∃ j, u=M*j ∧
        (2≤M*j+1 → ¬(M*j+1)^2 ∣ (((fun x : ℕ => x^2-2)^[r]) 3)) ∧ (2≤M*j-1 → ¬(M*j-1)^2 ∣ (((fun x : ℕ => x^2-2)^[r]) 3)) := by
    have le := Nat.le_of_dvd hu hv
    have idx : r<15 := by
      by_contra! h
      have hh := Nat.pow_le_pow_right (by decide : 0<(2:ℕ)) (show 17≤r+2 by omega)
      change (2:ℕ)^17≤M at hh
      norm_num1 at hh
      omega
    obtain ⟨j,hj⟩ := hv
    have bound : j≤65537/M := (Nat.le_div_iff_mul_le pos).2 (by simpa only [Nat.mul_comm j M,←hj] using hmax)
    exact ⟨j,hj,progression_table r (List.mem_range.mpr idx) (by omega) j (List.mem_range.mpr (by change j<65537/M+1; omega))⟩
  rcases order_divides_adjacent r p hp pd with q|q
  · obtain ⟨j,hj,ok,_⟩ := constrain (p-1) (by omega) (by omega) q
    have eq : M*j+1=p := by omega
    exact (eq ▸ ok) p2 hd
  · obtain ⟨j,hj,_,ok⟩ := constrain (p+1) (by omega) (by omega) q
    have eq : M*j-1=p := by omega
    exact (eq ▸ ok) p2 hd

/-- Only candidates with square divisibility at the adjacent lower Fibonacci
index and the required power-of-two order survive in the split case. -/
def H1 : Prop := ∀ n p : ℕ, 3 ≤ n → p.Prime → 65536 < p → 2^(2*n+2) ∣ p-1 →
    p^2 ∣ Nat.fib (p-1) → ¬ p^2 ∣ ((fun x : ℕ => x^2-2)^[2*n]) 3

/-- The corresponding nonsplit case uses the adjacent upper Fibonacci index. -/
def H2 : Prop := ∀ n p : ℕ, 3 ≤ n → p.Prime → 65536 < p → 2^(2*n+2) ∣ p+1 →
    p^2 ∣ Nat.fib (p+1) → ¬ p^2 ∣ ((fun x : ℕ => x^2-2)^[2*n]) 3

theorem main : H1 → H2 → OMA.R_oeis_a145231_R1.H2 := by
  intro hm hp n hn
  rw [Nat.squarefree_iff_prime_squarefree]
  intro p hprime hsq
  have square : p^2 ∣ ((fun x : ℕ => x^2-2)^[2*n]) 3 := by simpa only [pow_two] using hsq
  have large : 65536 < p := by
    by_contra! h
    exact exclude_small_prime_squares (2*n) p hprime h square
  have late : 3 ≤ n := by
    by_contra! h
    exact Nat.squarefree_iff_prime_squarefree.mp
      (small_squarefree (2*n) (List.mem_range.mpr (by omega))) p hprime hsq
  rcases repeated_prime_fibonacci (2*n) p hprime square with h|h
  · exact hm n p late hprime large h.1 h.2 square
  · exact hp n p late hprime large h.1 h.2 square
end OMA.R_oeis_a145231_R1_H2_R1
