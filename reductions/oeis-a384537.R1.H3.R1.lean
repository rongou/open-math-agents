import OMAReductions.R_oeis_a384537_R1

/-!
Base uniqueness for p^a q² with a odd. The width bounds from @iamxoghks
in the parent reduction leave three possible changes in the length of q.
The jump from three digits to one contradicts the size of the number.
Every other jump involves two digits. Completing the square then rules
out every p ≥ max 25 (a²), leaving two explicit Diophantine systems.
Source: https://github.com/lefttosolve2/open-math-agents/pull/154207
-/

namespace OMA.R_oeis_a384537_R1_H3_R1

open OMA.S_oeis_a384537 OMA.DavisWidth

/- An integral square strictly between consecutive squares is impossible.
Put P = p^((a-1)/2). Multiplying by 16 clears the denominators of the
quadratic approximation to the square root of the discriminant. -/
set_option maxHeartbeats 600000 in
private theorem gap {p P a b q t : ℤ} (hp : 25 ≤ p) (hP : p ≤ P) (ht : P = p*t)
    (ha : 3 ≤ a) (hap : a^2 ≤ p) (hb : 2 ≤ b) (hq : b ≤ q)
    (eq : p*P^2*q^2 = p*b^4+a*b^3+q*b+2) : False := by
  have hP0 : 0 < P := by omega
  have hb1 : 1 ≤ b := by omega
  have ha4 : 4*a ≤ p := by nlinarith
  have hPb : P ≤ b := by
    by_contra! h
    have low : (p*b^2 + p*b + 3)*q^2 ≤ p*P^2*q^2 := by
      gcongr
      nlinarith [mul_nonneg (show 0 ≤ p by omega)
        (show 0 ≤ P^2 - (b+1)^2 by nlinarith)]
    have u : (p*b^2 + a*b)*b^2 ≤ (p*b^2 + a*b)*q^2 := by gcongr
    have v : a*b ≤ p*b := by gcongr; omega
    nlinarith [mul_le_mul_of_nonneg_right v (sq_nonneg q), show q*b ≤ q*q by gcongr; omega]
  let C := a^2*t
  have ht0 : 0 ≤ t := by nlinarith
  have hC : 0 ≤ C := mul_nonneg (sq_nonneg _) ht0
  have hCP : C ≤ P := by unfold C; nlinarith
  have hC2 : C^2 ≤ b^2 := by gcongr; omega
  let X := 4*(2*p*P^2*q-b)
  let Y := 8*p*P*b^2+4*a*P*b-C
  have ident : X^2 - Y^2 = 16*b^2+128*p*P^2+8*a*P*b*C-C^2 := by
    dsimp [X,Y,C]
    linear_combination 64*p*P^2*eq - 16*a^2*P*b^2*ht
  have pos : Y^2 < X^2 := by
    have := show 0 ≤ 8*a*P*b*C by positivity
    nlinarith [show 0 ≤ 128*p*P^2 by positivity]
  have u : 16*b^2 ≤ p*P*b^2 := by gcongr; nlinarith
  have v : 128*p*P^2 ≤ 6*p*P*b^2 := by
    have := mul_le_mul_of_nonneg_left (show 128*P ≤ 6*b^2 by nlinarith)
      (show 0 ≤ p*P by positivity)
    linarith
  have w : 8*a*P*b*C ≤ 2*p*P*b^2 := calc
    _ = 2*(4*a)*P*b*C := by ring
    _ ≤ 2*p*P*b*b := by gcongr; omega
    _ = _ := by ring
  have upper : X^2 < (Y+1)^2 := by
    unfold Y at *
    nlinarith [show 0 ≤ p*P*b^2 by positivity, show C ≤ 4*a*P*b by
      nlinarith [show P ≤ a*P by nlinarith, show a*P ≤ a*P*b by
        simpa using mul_le_mul_of_nonneg_left hb1 (show 0 ≤ a*P by positivity)]]
  rcases le_or_gt (|X|) Y with h | h
  · nlinarith [sq_abs X, abs_nonneg X]
  · have hy : 0 ≤ Y := by nlinarith only [upper,pos]
    have := show Y+1 ≤ |X| by omega
    nlinarith [sq_abs X, abs_nonneg X]

private theorem growth (k : ℕ) : (18+k)^4 ≤ 2^(17+k) := by
  induction k with
  | zero => decide
  | succ k ih =>
    rw [← Nat.add_assoc, ← Nat.add_assoc, pow_succ 2]
    linarith [show (18+k+1)^4 ≤ 2*(18+k)^4 by
      ring_nf
      gcongr <;> omega]

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8000 in
private theorem small :
    ∀ a : Fin 18, 3 ≤ a.val → a.val % 2 = 1 →
      ∀ q : Fin 18, q.val < a.val → q.val.Prime →
      ∀ p : Fin 18, p.val < q.val → p.val.Prime →
      ∀ b : Fin 18, 2 ≤ b.val → b.val ≤ a.val →
      concatenate b.val [p.val,a.val,q.val,2] ≠ p.val^a.val*q.val^2 := by
  decide +kernel

/-- Two digits for q in base b, one in base c. -/
def H1 : Prop :=
  ∀ p q a b c : ℕ, p.Prime → q.Prime → p < q → 3 ≤ a → a % 2 = 1 →
    a ≤ q → p < max 25 (a^2) → p^a < (p+1)*q^2 →
    a < b → b ≤ q → q < b^2 → q < c →
    p^a*q^2 = ((p*b+a)*b^2+q)*b+2 →
    p^a*q^2 = ((p*c+a)*c+q)*c+2 → False

/-- Three digits for q in base b, two in base c. -/
def H2 : Prop :=
  ∀ p q a b c : ℕ, p.Prime → q.Prime → p < q → 3 ≤ a → a % 2 = 1 →
    a ≤ q → p < max 25 (a^2) → p^a < (p+1)*q^2 →
    a < b → b^2 ≤ q → q < b^3 → b < c → c ≤ q → q < c^2 →
    p^a*q^2 = ((p*b+a)*b^3+q)*b+2 →
    p^a*q^2 = ((p*c+a)*c^2+q)*c+2 → False

section

set_option maxHeartbeats 1000000 in
private theorem ordered (h1 : H1) (h2 : H2) {p q a b c : ℕ}
    (hp : p.Prime) (hq : q.Prime) (hpq : p < q)
    (ha : 3 ≤ a) (ho : a % 2 = 1)
    (hb : IsDavisIn (p^a*q^2) b) (hc : IsDavisIn (p^a*q^2) c) (hbc : b < c) : False := by
  have ha2 : 2 ≤ a := by omega
  have hp2 := hp.two_le
  have htoks : factorTokens (p ^ a * q ^ 2) = [p,a,q,2] := by
    simpa only [if_pos (show 1 < a by omega), if_pos (show 1 < (2:ℕ) by decide),
      List.cons_append, List.nil_append] using
      factorTokens_two_prime_powers hp hq hpq (by omega : 0 < a) (by decide : 0 < 2)

  have haq : a ≤ q := by
    by_contra! hqa
    by_cases h : 18 ≤ a
    · obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le h
      have aux : a^4 ≤ p^(a-1) := by
        rw [hk, show 18+k-1=17+k by omega]
        exact (growth k).trans (Nat.pow_le_pow_left hp2 _)
      have bound : (p+1)*a^3*(a*(q*2)) ≤ p^a*q^2 := calc
        _ = (2*(p+1))*a^4*q := by ring
        _ ≤ (p*q)*p^(a-1)*q := by gcongr; nlinarith
        _ = _ := by
          rw [show p^a = p*p^(a-1) by rw [← pow_succ', Nat.sub_add_cancel (by omega)]]
          ring
      exact hbc.ne (unique_base_two_prime_powers_of_size hp hq hpq ha2 le_rfl
        le_rfl hqa.le ha2 bound hb hc)
    have eb := hb.2.2.2
    have ec := hc.2.2.2
    rw [htoks] at eb ec
    by_cases hba : b ≤ a
    · exact small ⟨a,by omega⟩ ha ho ⟨q,by omega⟩ hqa hq ⟨p,by omega⟩ hpq hp
        ⟨b,by omega⟩ hb.1 hba eb
    apply hbc.ne
    apply base_eq_of_same_tail_widths hp.pos [a,q,2] ⟨a,by simp,by omega⟩ _ (eb.trans ec.symm)
    intro x hx
    simp at hx
    rw [Nat.digits_of_lt b x (by omega) (by omega), Nat.digits_of_lt c x (by omega) (by omega)]
  have hs : p^a < (p+1)*q^2 := by
    by_contra! hn
    exact hbc.ne (unique_base_two_prime_powers_second_exponent_of_size hp hq hpq ha2 haq hn hb hc)
  obtain ⟨hmin, hlt, hmax, _⟩ :=
    low_exponent_crossing_widths hp hq hpq ha2 haq (Or.inl rfl) hbc hb hc
  have read (d : ℕ) (hd : IsDavisIn (p^a*q^2) d) (had : a < d) :
      p^a*q^2 = ((p*d+a)*d^(Nat.digits d q).length+q)*d+2 := by
    have hh := hd.2.2.2
    rw [htoks] at hh
    simpa only [concatenate, List.foldl_cons, List.foldl_nil, Nat.zero_mul, Nat.zero_add,
      Nat.digits_of_lt d a (by omega) had, Nat.digits_of_lt d 2 (by decide) (by omega),
      List.length_singleton, pow_one] using hh.symm
  have cut (d : ℕ) (hd : IsDavisIn (p^a*q^2) d) (had : a < d)
      (hw : (Nat.digits d q).length = 2) : p < max 25 (a^2) := by
    by_contra! hr
    obtain ⟨hl,hpa⟩ := max_le_iff.mp hr
    have hdq : d ≤ q := by
      by_contra! h
      rw [Nat.digits_of_lt d q hq.ne_zero h] at hw
      simp at hw
    let t := p^((a-3)/2)
    let P := p*t
    have ht : 1 ≤ t := Nat.one_le_pow _ _ hp.pos
    have hP : p ≤ P := Nat.le_mul_of_pos_right _ ht
    have pow : p^a = p*P^2 := by
      dsimp [P,t]
      rw [mul_pow, ← pow_mul, ← pow_add, ← pow_succ']
      congr 1
      omega
    have eq := read d hd had
    rw [hw, pow] at eq
    have heq : p*P^2*q^2 = p*d^4+a*d^3+q*d+2 := by rw [eq]; ring
    exact gap (p := p) (P := P) (a := a) (b := d) (q := q) (t := t)
      (by exact_mod_cast hl) (by exact_mod_cast hP) (by simp [P])
      (by exact_mod_cast ha) (by exact_mod_cast hpa) (by omega)
      (by exact_mod_cast hdq) (by exact_mod_cast heq)
  have eb := read b hb (by omega)
  have ec := read c hc (by omega)
  have qb : q < b^(Nat.digits b q).length := Nat.lt_base_pow_length_digits (by omega)
  have qc : q < c^(Nat.digits c q).length := Nat.lt_base_pow_length_digits (by omega)
  have lb := Nat.base_pow_length_digits_le b q (by omega) hq.ne_zero
  have lc := Nat.base_pow_length_digits_le c q (by omega) hq.ne_zero
  have pos : (Nat.digits c q).length ≠ 0 := by
    intro h
    rw [h, pow_zero] at qc
    omega
  by_cases wb : (Nat.digits b q).length = 2
  · have wc : (Nat.digits c q).length = 1 := by omega
    rw [wb] at eb qb lb
    rw [wc,pow_one] at ec qc
    rw [pow_two] at lb
    exact h1 p q a b c hp hq hpq ha ho haq (cut b hb (by omega) wb) hs (by omega)
      (Nat.le_of_mul_le_mul_left lb (by omega)) qb qc eb ec
  have w3 : (Nat.digits b q).length = 3 := by omega
  rw [w3] at eb qb lb
  rw [show b^3=b*b^2 by ring] at lb
  have hq2 := Nat.le_of_mul_le_mul_left lb (show 0 < b by omega)
  by_cases wc : (Nat.digits c q).length = 2
  · rw [wc] at ec qc lc
    rw [pow_two] at lc
    exact h2 p q a b c hp hq hpq ha ho haq (cut c hc (by omega) wc) hs (by omega) hq2 qb hbc
      (Nat.le_of_mul_le_mul_left lc (by omega)) qc eb ec
  have w1 : (Nat.digits c q).length = 1 := by omega
  rw [w1,pow_one] at qc
  rw [w1] at ec
  have upper : p^a*q^2 < (p+1)*b^5 := by
    rw [eb]
    have h1 : (p*b+a)*b^3+q < ((p+1)*b)*b^3 := by
      nlinarith [Nat.mul_le_mul_right (b^3) (show a+1 ≤ b by omega)]
    nlinarith [Nat.mul_le_mul_right b (show (p*b+a)*b^3+q+1 ≤ ((p+1)*b)*b^3 by omega),
      show 2 < b by omega]
  have low : (p+1)*b^5 ≤ p^a*q^2 := calc
    _ ≤ (p*b)*b^5 := by gcongr; nlinarith [show 2 < b by omega]
    _ = p*(b^2)^3 := by ring
    _ ≤ p*c^3 := by gcongr; omega
    _ ≤ _ := by rw [ec]; nlinarith [show 0 ≤ a*c^2 by positivity]
  exact (not_lt_of_ge low) upper

end

theorem main : H1 → H2 → OMA.R_oeis_a384537_R1.H3 := by
  intro h1 h2 p q a b c hp hq hpq ha ho hb hc
  rcases lt_trichotomy b c with h | h | h
  · exact (ordered h1 h2 hp hq hpq ha ho hb hc h).elim
  · exact h
  · exact (ordered h1 h2 hp hq hpq ha ho hc hb h).elim

end OMA.R_oeis_a384537_R1_H3_R1
