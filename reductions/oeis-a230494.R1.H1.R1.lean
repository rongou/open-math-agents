import OMAReductions.R_oeis_a230494_R1

/-!
# Prime powers one below twice a square

The parent reduction is due to @perturbedmuffin. The classification in its first
step is Proposition 8.1 of Bennett and Skinner, *Ternary Diophantine Equations
via Galois Representations and Modular Forms* (2004),
https://doi.org/10.4153/CJM-2004-002-2.

For an odd prime divisor l of the exponent, write x^l + 1 = (x + 1) B.
Put A = (x + 1)/2. Then AB is a square and gcd(A,B) divides l. Both factors
are therefore squares times the same divisor of l. For l = 3 the factor
x² - x + 1 lies strictly between consecutive squares, forcing that divisor
to be 3. The parameter u from A = 3u² then satisfies a quartic equation,
and u = 2 recovers the exceptional solution.
-/

namespace OMA.R_oeis_a230494_R1_H1_R1

private lemma normalized {a b y : ℕ} (ha : 0 < a) (h : a*b=y^2) :
    ∃ u v : ℕ, a = a.gcd b * u^2 ∧ b = a.gcd b * v^2 := by
  let g := a.gcd b
  have hg : 0 < g := Nat.gcd_pos_of_pos_left _ ha
  have hga : g ∣ a := Nat.gcd_dvd_left _ _
  have hgb : g ∣ b := Nat.gcd_dvd_right _ _
  have hgy : g ∣ y := (Nat.pow_dvd_pow_iff (by decide : 2 ≠ 0)).mp (by
    rw [← h, pow_two]
    exact Nat.mul_dvd_mul hga hgb)
  have hA := Nat.div_mul_cancel hga
  have hB := Nat.div_mul_cancel hgb
  have hY := Nat.div_mul_cancel hgy
  have h' : (a/g)*(b/g) = (y/g)^2 := by
    apply Nat.mul_left_cancel (Nat.pow_pos hg : 0 < g^2)
    calc
      g^2*((a/g)*(b/g)) = ((a/g)*g)*((b/g)*g) := by ring
      _ = y^2 := by rw [hA,hB,h]
      _ = ((y/g)*g)^2 := congrArg (·^2) hY.symm
      _ = g^2*(y/g)^2 := by ring
  have hc : (a/g).Coprime (b/g) := Nat.coprime_div_gcd_div_gcd hg
  obtain ⟨u,hu⟩ := exists_eq_pow_of_mul_eq_pow (Nat.isUnit_iff.mpr hc.gcd_eq_one) h'
  obtain ⟨v,hv⟩ := exists_eq_pow_of_mul_eq_pow (Nat.isUnit_iff.mpr hc.symm.gcd_eq_one) (show (b/g)*(a/g)=(y/g)^2 by rw [mul_comm]; exact h')
  exact ⟨u,v,by rw [←hu,mul_comm]; exact hA.symm,by rw [←hv,mul_comm]; exact hB.symm⟩

private lemma factor_eq (x j : ℕ) (hx : 1 ≤ x) :
    (x+1)*(1 + ∑ i ∈ Finset.range j, x^(2*i+1)*(x-1)) = x^(2*j+1)+1 := by
  obtain ⟨t,rfl⟩ := Nat.exists_eq_add_of_le hx
  induction j with
  | zero => simp
  | succ j ih =>
    rw [Finset.sum_range_succ, ← add_assoc, mul_add, ih]
    simp only [pow_add]
    have sub : 1+t-1=t := by omega
    rw [sub]
    ring

private lemma common_dvd_index (x a j g : ℕ) (ha : x+1=2*a) (hx : 1 ≤ x)
    (hga : g ∣ a) (hgB : g ∣ (1 + ∑ i ∈ Finset.range j, x^(2*i+1)*(x-1))) : g ∣ 2*j+1 := by
  have ha0 := (ZMod.natCast_eq_zero_iff a g).mpr hga
  have hx0 : (x : ZMod g) = -1 := by
    have h := congrArg (fun n : ℕ => (n : ZMod g)) ha
    push_cast at h
    rw [ha0] at h
    linear_combination h
  have value (i : ℕ) : ((1 + ∑ m ∈ Finset.range i, x^(2*m+1)*(x-1)) : ZMod g) = 2*i+1 := by
    induction i with
    | zero => simp
    | succ i ih =>
      rw [Finset.sum_range_succ, Nat.cast_add, ← add_assoc]
      simp only [Nat.cast_mul, Nat.cast_pow,
        Nat.cast_sub hx, ih, hx0, Nat.cast_succ]
      rw [pow_add, pow_mul]
      norm_num
      ring
  apply (ZMod.natCast_eq_zero_iff _ _).mp
  push_cast
  rw [← value]
  simpa only [Nat.cast_add, Nat.cast_one] using (ZMod.natCast_eq_zero_iff _ _).mpr hgB
set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
private lemma small_quartic {x y : ℕ} (hx : 1 < x) (hsmall : x ≤ 1024) :
    x^4+1 ≠ 2*y^2 := by
  have cert : ∀ i : Fin 1025, 1 < i.val →
      2*((i.val^4+1)/2).sqrt^2 ≠ i.val^4+1 := by decide +kernel
  intro h
  have hdiv : (x^4+1)/2 = y^2 := by omega
  exact cert ⟨x,by omega⟩ hx (by dsimp; rw [hdiv,Nat.sqrt_eq']; omega)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
private lemma small_cubic_parameter {u v : ℕ} (hu : 0 < u) (hsmall : u ≤ 200)
    (h : v^2+6*u^2=12*u^4+1) : u=2 := by
  have cert : ∀ i : Fin 201, 0 < i.val → i.val ≠ 2 →
      (12*i.val^4+1-6*i.val^2).sqrt^2 ≠ 12*i.val^4+1-6*i.val^2 := by decide +kernel
  by_contra ne
  have value : 12*u^4+1-6*u^2=v^2 := by omega
  exact cert ⟨u,by omega⟩ hu ne (by dsimp; rw [value,Nat.sqrt_eq'])

private lemma index_cases {k : ℕ} (hk : 3 ≤ k) :
    4 ∣ k ∨ ∃ l, l.Prime ∧ Odd l ∧ l ∣ k := by
  by_cases h4 : 4 ∣ k
  · exact Or.inl h4
  right
  have pick (m : ℕ) (hm : 1 < m) (odd : Odd m) (hd : m ∣ k) :
      ∃ l, l.Prime ∧ Odd l ∧ l ∣ k := by
    obtain ⟨l,hl,h⟩ := Nat.exists_prime_and_dvd hm.ne'
    have hn : l ≠ 2 := by rintro rfl; exact odd.not_two_dvd_nat h
    exact ⟨l,hl,hl.odd_of_ne_two hn,h.trans hd⟩
  by_cases h2 : 2 ∣ k
  · obtain ⟨m,rfl⟩ := h2
    apply pick m (by omega) (Nat.odd_iff.mpr (by omega)) (dvd_mul_left _ _)
  · exact pick k (by omega) (Nat.odd_iff.mpr (by omega)) (dvd_refl _)

private lemma odd_branch (h2 : ∀ u v : ℕ, 200 < u → v^2+6*u^2 ≠ 12*u^4+1)
    (h3 : ∀ j d u v : ℕ, (2*j+1).Prime → 2 ≤ j → (d=1 ∨ d=2*j+1) →
  let x := 2*d*u^2-1
  1 < x → IsPrimePow x → (1 + ∑ i ∈ Finset.range j, x^(2*i+1)*(x-1)) ≠ d*v^2) {x y j : ℕ} (hx : 1<x)
    (hpw : IsPrimePow x) (hl : (2*j+1).Prime)
    (eqn : x^(2*j+1)+1=2*y^2) : y=78 := by
  have odd : Odd x := by
    rw [Nat.odd_iff]
    by_contra! he
    have ep := (Nat.even_pow (m:=x) (n:=2*j+1)).mpr ⟨Nat.even_iff.mpr (by omega),by omega⟩
    rw [Nat.even_iff] at ep
    omega
  obtain ⟨t,ht⟩ := odd
  let a := t+1
  have ha : x+1=2*a := by dsimp [a]; omega
  let B := (1 + ∑ i ∈ Finset.range j, x^(2*i+1)*(x-1))
  let g := a.gcd B
  have fac := factor_eq x j hx.le
  have prod : a*B=y^2 := by
    change a*(1 + ∑ i ∈ Finset.range j, x^(2*i+1)*(x-1))=y^2
    rw [ha,eqn,mul_assoc] at fac
    omega
  obtain ⟨u,v,hu,hv⟩ := normalized (a:=a) (b:=B) (by dsimp [a]; omega) prod
  have gd : g ∣ 2*j+1 := common_dvd_index x a j g ha hx.le (Nat.gcd_dvd_left _ _) (Nat.gcd_dvd_right _ _)
  have gd' := hl.eq_one_or_self_of_dvd g gd
  change a = g*u^2 at hu
  change B = g*v^2 at hv
  have he : x = 2*g*u^2-1 := by rw [hu] at ha; rw [mul_assoc]; omega
  have jpos : 0 < j := by have := hl.two_le; omega
  by_cases h : j=1
  · subst j
    have poly : B = x*(x-1)+1 := by simp [B,add_comm]
    have value : B+x = x^2+1 := by
      rw [poly]
      obtain ⟨i,rfl⟩ := Nat.exists_eq_add_of_le hx.le
      have s : 1+i-1=i := by omega
      rw [s]; ring
    have gg : g=3 := by
      rcases gd' with one | three
      · rw [one,one_mul] at hv
        have lo : x-1 < v := by
          by_contra! hv'
          have bound := Nat.pow_le_pow_left hv' 2
          obtain ⟨i,rfl⟩ := Nat.exists_eq_add_of_le hx.le
          have s : 1+i-1=i := by omega
          rw [s] at bound
          nlinarith
        have hi : v < x := by
          by_contra! hv'
          have bound := Nat.pow_le_pow_left hv' 2
          nlinarith
        omega
      · exact three
    rw [gg] at hu hv
    have q : v^2+6*u^2=12*u^4+1 := by
      have fix : x+1=6*u^2 := by rw [hu] at ha; omega
      nlinarith only [value,hv,fix,congrArg (·^2) fix]
    have u0 : 0<u := by by_contra! eq; simp [a,show u=0 by omega] at hu
    have u2 : u=2 := by
      by_cases sm : u≤200
      · exact small_cubic_parameter u0 sm q
      · exact (h2 _ _ (by omega) q).elim
    rw [u2] at hu
    have h23 : x=23 := by omega
    rw [h23] at eqn
    apply (Nat.pow_left_inj (by decide : 2≠0)).mp
    norm_num at eqn ⊢
    omega
  · exact (h3 j g u v hl (by omega) gd' (he ▸ hx) (he ▸ hpw) (by simpa only [← he] using hv)).elim
/-- The residual quartic Pell equation on prime-power bases above the checked range. -/
def H1 : Prop := ∀ x y : ℕ, 1024 < x → IsPrimePow x → x^4+1 ≠ 2*y^2

/-- The remaining integral points on the quartic obtained from the cubic exponent. -/
def H2 : Prop := ∀ u v : ℕ, 200 < u → v^2+6*u^2 ≠ 12*u^4+1

/-- For an odd prime exponent at least five, just the two possible square classes
of the alternating factor must be excluded. -/
def H3 : Prop := ∀ j d u v : ℕ, (2*j+1).Prime → 2 ≤ j → (d=1 ∨ d=2*j+1) →
  let x := 2*d*u^2-1
  1 < x → IsPrimePow x → (1 + ∑ i ∈ Finset.range j, x^(2*i+1)*(x-1)) ≠ d*v^2

theorem main : H1 → H2 → H3 → OMA.R_oeis_a230494_R1.H1 := by
  intro h4 h3 hp y b k hy hb hk heq
  have hy0 : 0 < y^2 := by positivity
  have eqn : b^k+1=2*y^2 := by omega
  rcases index_cases hk with four | ⟨l,prime,odd,div⟩
  · obtain ⟨t,ht⟩ := four
    have ht0 : t ≠ 0 := by omega
    let x := b^t
    have hx : 1<x := Nat.one_lt_pow ht0 hb.one_lt
    have hpx : IsPrimePow x := (isPrimePow_nat_iff _).mpr ⟨b,t,hb,by omega,rfl⟩
    have h : x^4+1=2*y^2 := by
      dsimp [x]
      rwa [←pow_mul,mul_comm t,←ht]
    by_cases small : x≤1024
    · exact (small_quartic hx small h).elim
    · exact (h4 x y (by omega) hpx h).elim
  · obtain ⟨t,ht⟩ := div
    have ht0 : t ≠ 0 := by rintro rfl; simp at ht; omega
    obtain ⟨j,hj⟩ := odd
    have hindex : l=2*j+1 := by omega
    apply odd_branch h3 hp (x:=b^t) (j:=j) (Nat.one_lt_pow ht0 hb.one_lt)
      ((isPrimePow_nat_iff _).mpr ⟨b,t,hb,by omega,rfl⟩) (hindex ▸ prime)
    rwa [←hindex,←pow_mul,mul_comm t,←ht]

end OMA.R_oeis_a230494_R1_H1_R1
