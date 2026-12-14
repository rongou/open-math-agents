import OMAReductions.R_oeis_a384537_R1_H3_R1

/-!
Base uniqueness for p^a q² with a odd and at least three. This proof
combines our reduction (PR #268497) with complete proofs of both systems.
Only the original R1 is imported. The section DavisTwo rules out two
digits versus one by a congruence and a finite kernel check. DavisThree
rules out three digits versus two by comparing sizes and refining the gap.

The width bounds from @iamxoghks
in the parent reduction leave three possible changes in the length of q.
The jump from three digits to one contradicts the size of the number.
Every other jump involves two digits. Completing the square then rules
out every p ≥ max 25 (a²), leaving two explicit Diophantine systems.
Source: https://github.com/lefttosolve2/open-math-agents/pull/154207
-/

namespace DavisCases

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

end DavisCases

/-!
For p^a q² with a odd, the two-digit equation alone forces a small
positive discriminant gap D. Write P=p^((a-1)/2)=pt. Then tM=4b+D,
where M is odd, and 2M is a known quadratic in D modulo P. The quotient
cannot vanish by parity. This bounds P by a polynomial in a and p.
The finite check enumerates D and that single residue class of 2M,
recovering b and q by division.
-/
namespace DavisTwo

set_option maxHeartbeats 1200000 in
private theorem extract {p a t P b q : ℤ} (hp : 2 ≤ p) (ha : 3 ≤ a)
    (ht : 1 ≤ t) (hP : P = p*t) (hb : a < b) (hq : b ≤ q) (hq' : q < b^2)
    (eq : p*P^2*q^2 = p*b^4+a*b^3+q*b+2) :
    ∃ D M : ℤ, 0 < D ∧ 0 < M ∧
      M + 8*p^2*b^2 + 4*a*p*b = 8*p^2*P*q + a^2 ∧
      t*M = 4*b+D ∧ p^2*D ≤ a^3+32*p ∧
      p*D*M ≤ 4*(a^3+32*p)+p*D^2 := by
  have hp0 : 0 < p := by omega
  have hPp : p ≤ P := by nlinarith
  have hP0 : 0 < P := by omega
  have hb0 : 0 < b := by omega
  have hq0 : 0 < q := by omega
  have ratio : 2*P ≤ 3*b := by
    by_contra! h
    have low : p*(3*b)^2*b^2 ≤ p*(2*P)^2*q^2 := by gcongr
    have up : p*P^2*q^2 < (p+1)*b^4 := by
      linarith only [eq,mul_le_mul_of_nonneg_right (show a+1 ≤ b by omega)
        (show 0 ≤ b^3 by positivity),mul_le_mul_of_nonneg_right (show q+1 ≤ b^2 by omega) hb0.le,
        show 2 < b by omega]
    linarith only [up,low,mul_le_mul_of_nonneg_right hp (show 0 ≤ b^4 by positivity),
      show 0 ≤ b^4 by positivity]
  have hPb : P ≤ 2*b := by omega
  let C := a^2*t
  let X := 4*(2*p*P^2*q-b)
  let Y := 8*p*P*b^2+4*a*P*b-C
  let D := X-Y
  let M := 8*p^2*P*q+a^2-8*p^2*b^2-4*a*p*b
  have hC : 0 < C := by unfold C; positivity
  have hCC : C ≤ a*P*b := calc
    _ = a*t*a := by unfold C; ring
    _ ≤ a*P*b := by gcongr; nlinarith
  have hy : 8*p*P*b^2 ≤ Y := by unfold Y; linarith
  have hx : 0 < X := by
    have : 1 < 2*p*P^2 := by nlinarith [show 1 ≤ P^2 by nlinarith]
    unfold X
    nlinarith [mul_lt_mul_of_pos_right this hq0]
  have ident : D*(X+Y) = 16*b^2+128*p*P^2+8*a*P*b*C-C^2 := by
    dsimp [D,X,Y,C]
    linear_combination 64*p*P^2*eq - 16*a^2*P*b^2*hP
  have hD : 0 < D := by
    have pos : 0 < D*(X+Y) := by
      nlinarith only [ident,mul_le_mul_of_nonneg_right hCC hC.le, sq_pos_of_pos hC,
        sq_nonneg b,show 0 ≤ p*P^2 by positivity]
    exact pos_of_mul_pos_left pos (by linarith [show 0 ≤ p*P*b^2 by positivity])
  have hm : t*M = 4*b+D := by unfold M D X Y C; rw [hP]; ring
  have hM : 0 < M := pos_of_mul_pos_right (by rw [hm]; omega : 0 < t*M) (by omega)
  have strong : 3*p^2*b*D ≤ 2*(a^3+32*p)*P := by
    have lo := mul_le_mul_of_nonneg_left (show 16*p*P*b^2 ≤ X+Y by
      unfold D at hD; linarith) hD.le
    have absorb : 16*b^2 ≤ 4*p*P*b^2*D := calc
      _ = 4*2*2*b^2*1 := by ring
      _ ≤ _ := by gcongr <;> omega
    have aux : 3*p*P*b^2*D ≤ 32*p*P^2+2*a*P*b*C := by
      linarith only [lo,absorb,ident,sq_nonneg C]
    apply le_of_mul_le_mul_left _ (show 0 < P*b by positivity)
    have he : p*a*P*b*C = a^3*P^2*b := by unfold C; rw [hP]; ring
    linarith only [he,mul_le_mul_of_nonneg_left aux hp0.le,
      mul_le_mul_of_nonneg_left (hPp.trans hPb) (show 0 ≤ p*P^2 by positivity)]
  refine ⟨D,M,hD,hM,by unfold M; ring,hm,?_,?_⟩
  · apply le_of_mul_le_mul_right _ hb0
    linarith only [strong,mul_le_mul_of_nonneg_left ratio (show 0 ≤ a^3+32*p by positivity)]
  · apply le_of_mul_le_mul_left _ (show 0 < p*t by positivity)
    have u := congrArg (fun z : ℤ => p^2*D*z) hm
    have v := mul_le_mul_of_nonneg_right ht (show 0 ≤ p^2*D^2 by positivity)
    have bd : p^2*b*D ≤ (a^3+32*p)*P := by linarith [show 0 ≤ p^2*b*D by positivity]
    rw [hP] at bd
    linarith only [bd,u,v]

private theorem parity {p t a M D q : ℤ}
    (hpt : Odd p ∧ Odd t ∨ p = 2 ∧ Even t) (ha : Odd a) (hm : Odd M) :
    16*p^2*q-p*t*M^2+2*p*M*D-2*a*M ≠ 0 := by
  intro h
  rcases hpt with ⟨hp,ht⟩ | ⟨rfl,⟨u,hu⟩⟩
  · have hodd := (hp.mul ht).mul (hm.pow (n := 2))
    obtain ⟨v,hv⟩ := hodd
    have := show 2*v+1 = 2*(8*p^2*q+p*M*D-a*M) by linarith
    omega
  · obtain ⟨v,hv⟩ := ha.mul hm
    rw [hu] at h
    have := show 2*v+1 = 2*(16*q-u*M^2+M*D) by linarith
    omega

set_option maxHeartbeats 800000 in
private theorem residue {p a t P b q M D : ℤ} (hp : 2 ≤ p) (ha : 3 ≤ a)
    (ht : 1 ≤ t) (hP : P = p*t) (hpt : Odd p ∧ Odd t ∨ p = 2 ∧ (Even t ∨ t = 1))
    (hao : Odd a) (hD : 0 < D) (hM : 0 < M)
    (em : M+8*p^2*b^2+4*a*p*b = 8*p^2*P*q+a^2)
    (eb : t*M = 4*b+D) (bd : p^2*D ≤ a^3+32*p)
    (bm : p*D*M ≤ 4*(a^3+32*p)+p*D^2) :
    P ≤ 16*(a^3+32*p)^2 ∧ D % 4 = a*a*t % 4 ∧
    (2*M+p*p*D*D) % P = (2*a*p*D+2*a*a) % P := by
  let K := 16*p^2*q-p*t*M^2+2*p*M*D-2*a*M
  have hk : 2*M + p*p*D*D - (2*a*p*D+2*a*a) = P*K := by
    unfold K
    rw [hP] at em ⊢
    linear_combination 2*em + (p^2*(t*M-D+4*b)+2*a*p)*eb
  have md : M = a*a+4*(2*p^2*P*q-2*p^2*b^2-a*p*b) := by linarith
  refine ⟨?_,?_,?_⟩
  · let B := a^3+32*p
    have hab : a ≤ B := by unfold B; nlinarith [show 1 ≤ a^2 by nlinarith]
    have hB : 3 ≤ B := by omega
    by_cases h : p = 2 ∧ t = 1
    · change P ≤ 16*B^2
      rw [hP,h.1,h.2]
      nlinarith
    have ho : Odd M := by
      obtain ⟨u,hu⟩ := hao.mul hao
      exact ⟨u+2*(2*p^2*P*q-2*p^2*b^2-a*p*b),by linarith⟩
    have hne : K ≠ 0 := by
      apply parity _ hao ho
      rcases hpt with u | ⟨u,v⟩
      · exact Or.inl u
      exact Or.inr ⟨u,v.resolve_right (fun w => h ⟨u,w⟩)⟩
    have hd : p*D ≤ 2*B := by
      unfold B
      nlinarith [mul_le_mul_of_nonneg_right (show p ≤ p^2 by nlinarith) hD.le]
    have hm : M ≤ 6*B := by
      by_contra! h
      have hh : D ≤ 2*B := by nlinarith
      have j : M > 4*B+D := by omega
      change p*D*M ≤ 4*B+p*D^2 at bm
      linarith only [bm,mul_lt_mul_of_pos_left j (show 0 < p*D by positivity),
        mul_le_mul_of_nonneg_right (show 1 ≤ p*D by nlinarith) (show 0 ≤ B by omega)]
    have u : 2*M+p*p*D*D ≤ 16*B^2 := by nlinarith [show (p*D)^2 ≤ (2*B)^2 by gcongr]
    have v : 2*a*p*D+2*a*a ≤ 16*B^2 := by
      nlinarith [mul_le_mul_of_nonneg_left hd (show 0 ≤ a by omega)]
    have hP0 : 0 < P := by nlinarith
    change P ≤ 16*B^2
    rcases lt_or_gt_of_ne hne with h | h
    · linarith only [hk,v,mul_le_mul_of_nonneg_left (show K ≤ -1 by omega) hP0.le,
        show 0 ≤ 2*M+p*p*D*D by positivity]
    · linarith only [hk,u,mul_le_mul_of_nonneg_left (show 1 ≤ K by omega) hP0.le,
        show 0 ≤ 2*a*p*D+2*a*a by positivity]
  · have : D = a*a*t+4*(t*(2*p^2*P*q-2*p^2*b^2-a*p*b)-b) := by rw [md] at eb; linarith
    omega
  · rw [show 2*M+p*p*D*D = (2*a*p*D+2*a*a)+P*K by linarith only [hk]]
    simp

private theorem grows (p i n : ℕ) (hp : 2 ≤ p) (hn : 6 ≤ n)
    (hi : n ≤ i) (base : 16*((3+2*n)^3+32*(3+2*n)^2)^2 < p^(n+1)) :
    16*((3+2*i)^3+32*(3+2*i)^2)^2 < p^(i+1) := by
  induction i, hi using Nat.le_induction with
  | base => exact base
  | succ i hi ih =>
    rw [pow_succ p (i+1)]
    refine lt_of_le_of_lt ?_ (Nat.mul_lt_mul_of_pos_left ih (show 0 < 2 by decide) |>.trans_le
      (show 2*p^(i+1) ≤ p^(i+1)*p by rw [mul_comm]; gcongr))
    obtain ⟨j,hj⟩ := Nat.exists_eq_add_of_le (show 6 ≤ i by omega)
    rw [hj]
    ring_nf
    omega

private theorem limits {p i a : ℕ} (hp : 2 ≤ p) (hi : a = 3+2*i)
    (hpa : p < max 25 (a^2)) (h : p^(i+1) ≤ 16*(a^3+32*p)^2)
    (hp2 : p^2 ≤ 2*(a^3+32*p)) : i < 48 ∧ p < 128 := by
  have large (hi6 : 6 ≤ i) : p^(i+1) ≤ 16*((3+2*i)^3+32*(3+2*i)^2)^2 := by
    have hu : p ≤ a^2 := by
      have : 25 ≤ a^2 := by nlinarith
      omega
    rw [← hi]
    exact h.trans (by gcongr)
  constructor
  · by_contra! h48
    have h0 := Nat.pow_le_pow_left hp (48+1)
    exact (not_lt_of_ge (large (by omega))) (grows p i 48 hp (by decide) h48
      (lt_of_lt_of_le (by decide) h0))
  · by_contra! h128
    have hi6 : 6 ≤ i := by
      by_contra! hh
      have hh' := Nat.pow_le_pow_left (show a ≤ 13 by omega) 3
      nlinarith
    have h0 := Nat.pow_le_pow_left h128 (6+1)
    exact (not_lt_of_ge (large hi6)) (grows p i 6 hp le_rfl hi6
      (lt_of_lt_of_le (by decide) h0))

def allN (f : ℕ → Bool) : ℕ → Bool := Nat.rec true (fun i r => f i && r)

def leaf (p a t P D n : ℕ) : Bool :=
  let m := n / 2
  let b := (t*m-D)/4
  let q := (m+8*p*p*b*b+4*a*p*b-a*a)/(8*p*p*P)
  !(a < b && b ≤ q && p*P^2*q^2 == p*b^4+a*b^3+q*b+2)

def test (p a t P B D : ℕ) : Bool :=
  let M := 2*(4*B/(p*D)+D)
  let r := (2*a*p*D+2*a*a+P-(p*p*D*D)%P)%P
  if r > M then true else allN (fun j => leaf p a t P D (r+j*P)) (M/P+1)

def scan (p a : ℕ) : Bool :=
  let t := p^((a-3)/2)
  let P := p*t
  let B := a^3+32*p
  let s := a*a*t%4
  allN (fun i => test p a t P B (4*i+s)) (B/(4*p*p)+1)

def ok (p i : ℕ) : Bool :=
  let a := 3+2*i
  let B := a^3+32*p
  p^(i+1) > 16*B^2 || p*p > 2*B || p ≥ max 25 (a^2) || scan p a

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 32000 in
private theorem big : allN (fun i => allN (fun j => ok (3+j) i) 125) 48 = true := by decide +kernel

private theorem useAll {f : ℕ → Bool} {n : ℕ} (h : allN f n = true)
    (i : ℕ) (hi : i < n) : f i = true := by
  induction n with
  | zero => omega
  | succ n ih =>
    change (f n && allN f n) = true at h
    obtain ⟨hl,hr⟩ := Bool.and_eq_true_iff.mp h
    rcases eq_or_lt_of_le (Nat.le_of_lt_succ hi) with rfl | lt
    · exact hl
    exact ih hr lt

private theorem extend {f : ℕ → Bool} {m n : ℕ} (h : ∀ i < m, f i = true)
    (hh : allN (fun j => f (m+j)) n = true) : ∀ i < m+n, f i = true := by
  intro i hi
  by_cases lt : i < m
  · exact h i lt
  simpa only [Nat.add_sub_of_le (by omega : m ≤ i)] using useAll hh (i-m) (by omega)

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 32000 in
private theorem two22 : ∀ i < 22, ok 2 i = true := by
  exact useAll (n := 22) (by decide +kernel)

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 32000 in
private theorem two26 : ∀ i < 26, ok 2 i = true := by
  exact extend (n := 4) two22 (by decide +kernel)

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 32000 in
private theorem two29 : ∀ i < 29, ok 2 i = true := by
  exact extend (n := 3) two26 (by decide +kernel)

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 32000 in
private theorem two31 : ∀ i < 31, ok 2 i = true := by
  exact extend (n := 2) two29 (by decide +kernel)

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 32000 in
private theorem two33 : ∀ i < 33, ok 2 i = true := by
  exact extend (n := 2) two31 (by decide +kernel)

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 32000 in
private theorem two34 : ∀ i < 34, ok 2 i = true := by
  exact extend (n := 1) two33 (by decide +kernel)

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 32000 in
private theorem two35 : ∀ i < 35, ok 2 i = true := by
  exact extend (n := 1) two34 (by decide +kernel)

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 32000 in
private theorem two36 : ∀ i < 36, ok 2 i = true := by
  exact extend (n := 1) two35 (by decide +kernel)

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 32000 in
private theorem two37 : ∀ i < 37, ok 2 i = true := by
  exact extend (n := 1) two36 (by decide +kernel)

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 32000 in
private theorem two38 : ∀ i < 38, ok 2 i = true := by
  exact extend (n := 1) two37 (by decide +kernel)

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 32000 in
private theorem two39 : ∀ i < 39, ok 2 i = true := by
  exact extend (n := 1) two38 (by decide +kernel)

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 32000 in
private theorem two40 : ∀ i < 40, ok 2 i = true := by
  exact extend (n := 1) two39 (by decide +kernel)

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 32000 in
private theorem two41 : ∀ i < 41, ok 2 i = true := by
  exact extend (n := 1) two40 (by decide +kernel)

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 32000 in
private theorem two42 : ∀ i < 42, ok 2 i = true := by
  exact extend (n := 1) two41 (by decide +kernel)

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 32000 in
private theorem two43 : ∀ i < 43, ok 2 i = true := by
  exact extend (n := 1) two42 (by decide +kernel)

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 32000 in
private theorem two44 : ∀ i < 44, ok 2 i = true := by
  exact extend (n := 1) two43 (by decide +kernel)

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 32000 in
private theorem two45 : ∀ i < 45, ok 2 i = true := by
  exact extend (n := 1) two44 (by decide +kernel)

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 32000 in
private theorem two46 : ∀ i < 46, ok 2 i = true := by
  exact extend (n := 1) two45 (by decide +kernel)

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 32000 in
private theorem two47 : ∀ i < 47, ok 2 i = true := by
  exact extend (n := 1) two46 (by decide +kernel)

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 32000 in
private theorem two48 : ∀ i < 48, ok 2 i = true := by
  exact extend (n := 1) two47 (by decide +kernel)

private theorem residue_eq {x y z P : ℕ} (hP : 0 < P) (h : (x+y)%P = z%P) :
    (z+P-y%P)%P = x%P := by
  have he : z+P-y%P+y%P = z+P := Nat.sub_add_cancel (by have := Nat.mod_lt y hP; omega)
  have heq : (z+P-y%P+y%P)%P = (x+y)%P := by rw [he,h]; simp
  rw [Nat.add_mod,Nat.add_mod x y, Nat.mod_mod] at heq
  have hu := Nat.mod_lt (z+P-y%P) hP
  have hv := Nat.mod_lt x hP
  have hw := Nat.mod_lt y hP
  generalize (z+P-y%P)%P = u at *
  generalize x%P = v at *
  generalize y%P = w at *
  have split (j : ℕ) (hj : j < P) :
      (j+w)%P = if j+w < P then j+w else j+w-P := by
    split
    · exact Nat.mod_eq_of_lt (by omega)
    rw [Nat.mod_eq_sub_mod (by omega),Nat.mod_eq_of_lt (by omega)]
  rw [split u hu,split v hv] at heq
  split_ifs at heq <;> omega

private theorem tested (p i : ℕ) (hp : 2 ≤ p) (hu : p < 128) (hi : i < 48) :
    ok p i = true := by
  by_cases h : p = 2
  · rw [h]; exact two48 i hi
  simpa only [Nat.add_sub_of_le (show 3 ≤ p by omega)] using
    useAll (useAll big i hi) (p-3) (by omega)

set_option maxHeartbeats 1000000 in
private theorem finish {p a t P i b q D M : ℕ} (hp : 2 ≤ p) (hi : a = 3+2*i)
    (hpa : p < max 25 (a^2)) (ht : t = p^i) (hP : P = p*t)
    (hb : a < b) (hq : b ≤ q) (hD : 0 < D)
    (em : M+8*p^2*b^2+4*a*p*b = 8*p^2*P*q+a^2)
    (eb : t*M = 4*b+D) (bd : p^2*D ≤ a^3+32*p)
    (bm : p*D*M ≤ 4*(a^3+32*p)+p*D^2)
    (hlim : P ≤ 16*(a^3+32*p)^2) (hd4 : D % 4 = a*a*t % 4)
    (hmod : (2*M+p*p*D*D) % P = (2*a*p*D+2*a*a) % P)
    (eq : p*P^2*q^2 = p*b^4+a*b^3+q*b+2) : False := by
  have hpi : p^(i+1) = P := by rw [pow_succ',hP,ht]
  have hP0 : 0 < P := by rw [← hpi]; positivity
  have hp2 : p^2 ≤ 2*(a^3+32*p) :=
    by have h := (Nat.le_mul_of_pos_right _ hD).trans bd; omega
  obtain ⟨il,pl⟩ := limits hp hi hpa (hpi.le.trans hlim) hp2
  have good := tested p i hp pl il
  have hcheck : scan p a = true := by
    simpa [ok,← hi,hpi,not_lt.mpr hlim,show ¬ 2*(a^3+32*p) < p*p by rw [← pow_two]; exact not_lt.mpr hp2,
      not_le.mpr hpa] using good
  let B := a^3+32*p
  have ed : D = 4*(D/4)+a*a*t%4 := by omega
  have idl : D/4 < B/(4*p*p)+1 := by
    apply Nat.lt_succ_of_le
    apply (Nat.le_div_iff_mul_le (by positivity)).mpr
    unfold B
    linarith only [bd,Nat.mul_le_mul_right (p^2) (show 4*(D/4) ≤ D by omega)]
  unfold scan at hcheck
  simp only [show (a-3)/2=i by omega, ← ht, ← hP] at hcheck
  have testD := useAll hcheck (D/4) idl
  rw [← ed] at testD
  let L := 2*(4*B/(p*D)+D)
  have hl : 2*M ≤ L := by
    have hu : M-D ≤ 4*B/(p*D) := by
      apply (Nat.le_div_iff_mul_le (by positivity)).mpr
      by_cases h : D ≤ M
      · unfold B
        linarith only [bm,congrArg (fun z : ℕ => z*(p*D)) (Nat.sub_add_cancel h)]
      simp [Nat.sub_eq_zero_of_le (by omega : M ≤ D)]
    unfold L
    omega
  have hr := residue_eq hP0 hmod
  unfold test at testD
  rw [hr,if_neg (not_lt.mpr ((Nat.mod_le (2*M) P).trans hl))] at testD
  have trial := useAll testD (2*M/P) (Nat.lt_succ_of_le (Nat.div_le_div_right hl))
  rw [mul_comm (2*M/P),Nat.mod_add_div] at trial
  have h1 : (t*M-D)/4=b := by omega
  have h2 : (M+8*p*p*b*b+4*a*p*b-a*a)/(8*p*p*P) = q := by
    rw [show M+8*p*p*b*b+4*a*p*b = 8*p*p*P*q+a*a by linarith only [em],
      Nat.add_sub_cancel,Nat.mul_div_cancel_left _ (by positivity)]
  simp [leaf,Nat.mul_div_cancel_left _ (by decide : 0 < 2),h1,h2,hb,hq,eq] at trial

set_option maxHeartbeats 800000 in
theorem solve : DavisCases.H1 := by
  intro p q a b c hp _ _ ha ho _ hpa _ hb hq hq' _ e _
  let i := (a-3)/2
  let t := p^i
  let P := p*t
  have hp2 := hp.two_le
  have hi : a = 3+2*i := by unfold i; omega
  have ht : 1 ≤ t := Nat.one_le_pow _ _ hp.pos
  have pow : p^a = p*P^2 := by
    conv => lhs; rw [hi]
    dsimp only [P,t]
    rw [mul_pow,← pow_mul,← pow_add,← pow_succ']
    rw [show 3+2*i = 2+i*2+1 by omega]
  have eq : p*P^2*q^2 = p*b^4+a*b^3+q*b+2 := by rw [← pow,e]; ring
  obtain ⟨D,M,hD,hM,em,eb,bd,bm⟩ :=
    extract (p := p) (a := a) (t := t) (P := P) (b := b) (q := q)
      (by omega) (by omega) (by omega) (by simp [P]) (by omega)
      (by omega) (by exact_mod_cast hq') (by exact_mod_cast eq)
  have parity' : Odd (p:ℤ) ∧ Odd (t:ℤ) ∨ (p:ℤ) = 2 ∧ (Even (t:ℤ) ∨ (t:ℤ) = 1) := by
    rcases hp.eq_two_or_odd' with h|h
    · right
      refine ⟨by omega,?_⟩
      unfold t
      rw [h]
      cases i with
      | zero => simp
      | succ j => left; rw [pow_succ,Nat.cast_mul]; exact ⟨↑(2^j:ℕ),by simp; ring⟩
    · have hodd : Odd (p:ℤ) := by exact_mod_cast h
      left
      exact ⟨hodd, by unfold t; rw [Nat.cast_pow]; exact hodd.pow⟩
  have haodd : Odd (a:ℤ) := ⟨(a:ℤ)/2,by omega⟩
  obtain ⟨hl,hd4,hmod⟩ := residue (p := p) (a := a) (t := t) (P := P) (b := b) (q := q)
    (by omega) (by omega) (by omega) (by simp [P]) parity' haodd hD hM em eb bd bm
  lift D to ℕ using hD.le
  lift M to ℕ using hM.le
  exact finish (t := t) (P := P) (D := D) (M := M) hp2 hi hpa rfl rfl hb hq (by omega)
    (by exact_mod_cast em) (by exact_mod_cast eb) (by exact_mod_cast bd)
    (by exact_mod_cast bm) (by exact_mod_cast hl) (by exact_mod_cast hd4)
    (by exact_mod_cast hmod) eq

end DavisTwo

/-!
The three-digit equation forces b near P² or larger for P = p^((a-1)/2).
The two-digit equation then puts the scaled discriminant between adjacent
squares. For p = 2 and a ≥ 7 we use squares of multiples of four.
-/
namespace DavisThree

private theorem between {X Y k : ℤ} (hk : 0 < k) (hx : k ∣ X) (hy : k ∣ Y)
    (lo : Y^2 < X^2) (hi : X^2 < (Y+k)^2) : False := by
  have yp : 0 ≤ Y := by
    obtain ⟨y, rfl⟩ := hy
    by_contra! h
    have : y ≤ -1 := by
      by_contra! hh
      nlinarith
    nlinarith [mul_le_mul_of_nonneg_left this (sq_nonneg k)]
  have lt : Y < |X| := by
    by_contra! h
    nlinarith [sq_abs X, abs_nonneg X]
  obtain ⟨u, hu⟩ := dvd_sub (show k ∣ |X| by simpa using hx) hy
  have hu1 : 1 ≤ u := by
    by_contra! h
    nlinarith
  have : Y+k ≤ |X| := by nlinarith
  nlinarith [sq_abs X]

set_option maxHeartbeats 800000 in
private theorem gap {p P a c q t k : ℤ} (hp : 2 ≤ p) (hP : 2 ≤ P) (ht : P = p*t)
    (ha : 3 ≤ a) (hc : a < c) (hPc : P^2 ≤ c) (hk : 1 ≤ k)
    (hk4 : k ∣ 4) (hkt : k ∣ t)
    (bound : 16*p^2 + a^3*P^2 + 2*p*c ≤ 2*k*p^2*P*c)
    (eq : p*P^2*q^2 = p*c^4+a*c^3+q*c+2) : False := by
  let C := a^2*t
  have hc0 : 0 < c := by omega
  have ht0 : 0 < t := by nlinarith
  have hC : 0 < C := by unfold C; positivity
  have hCC : C ≤ a*P*c := calc
    _ = a*t*a := by unfold C; ring
    _ ≤ a*P*c := by gcongr; nlinarith
  let X := 4*(2*p*P^2*q-c)
  let Y := 8*p*P*c^2+4*a*P*c-C
  have ident : X^2 - Y^2 = 16*c^2+128*p*P^2+8*a*P*c*C-C^2 := by
    dsimp [X,Y,C]
    linear_combination 64*p*P^2*eq - 16*a^2*P*c^2*ht
  have hx : k ∣ X := dvd_mul_of_dvd_left hk4 _
  have hy : k ∣ Y := by
    rw [show Y = 4*(2*p*P*c^2+a*P*c)-a^2*t by unfold Y C; ring]
    exact dvd_sub (dvd_mul_of_dvd_left hk4 _) (dvd_mul_of_dvd_right hkt _)
  apply between (by omega : 0 < k) hx hy
  · have := mul_le_mul_of_nonneg_right hCC hC.le
    nlinarith only [this, ident, sq_pos_of_pos hC, sq_nonneg c, show 0 ≤ p*P^2 by positivity]
  have aux : 16*p + a*P*C + 2*c ≤ 2*k*p*P*c := by
    apply le_of_mul_le_mul_left _ (show 0 < p by omega)
    have e : p*(a*P*C) = a^3*P^2 := by unfold C; rw [ht]; ring
    linarith only [e,bound]
  have hi : X^2-Y^2 ≤ 16*k*p*P*c^2 := by
    linarith only [ident, mul_le_mul_of_nonneg_right aux hc0.le,
      mul_le_mul_of_nonneg_left hPc (show 0 ≤ p by omega), sq_nonneg C]
  have := mul_le_mul_of_nonneg_left hCC (show 0 ≤ k by omega)
  unfold Y at *
  nlinarith only [hi, this, sq_pos_of_pos (show 0 < k by omega), show 0 ≤ k*C by positivity]

set_option maxHeartbeats 600000 in
private theorem sizes {p P a b c q : ℕ} (hp : 2 ≤ p) (hP : 3 ≤ P)
    (ha : a ≤ P) (hb : a < b) (hb2 : 2 < b) (hbc : b < c)
    (hqb : b^2 ≤ q) (hbq : q < b^3) (hcq : q < c^2)
    (eb : p*P^2*q^2 = ((p*b+a)*b^3+q)*b+2)
    (ec : p*P^2*q^2 = ((p*c+a)*c^2+q)*c+2) :
    P^2 ≤ c ∧ (8 ≤ P → 2*P^2 ≤ c) := by
  have bl : p*P^2 ≤ p*b+a := by
    by_contra! h
    have h1 : (p*b+a+1)*(b^2)^2 ≤ p*P^2*q^2 := by gcongr; omega
    have h2 := Nat.mul_le_mul_right b (show q+1 ≤ b^3 by omega)
    linarith only [eb,h1,h2,hb2]
  have hpb : 2*P^2 ≤ 2*b+P := by
    by_contra! h
    nlinarith [Nat.mul_le_mul_left p h]
  have hmain : p*P^2*(b^2)^2 < (p+1)*c^4 := calc
    _ ≤ p*P^2*q^2 := by gcongr
    _ < _ := by
      rw [ec]
      linarith only [Nat.mul_le_mul_right (c^3) (show a+1 ≤ c by omega),
        Nat.mul_le_mul_right c (show q+1 ≤ c^2 by omega),show 2 < c by omega]
  have scaled : 2*P^2*b^4 < 3*c^4 := by
    apply lt_of_mul_lt_mul_left _ (show 0 ≤ p by omega)
    linarith only [hmain,Nat.mul_le_mul_right (c^4) hp]
  have step (k : ℕ) (hk : 2*k^2 ≤ P) : k*P^2 ≤ c := by
    by_contra! h
    have h1 : 4*P^2 ≤ 5*b := by nlinarith
    have h2 := Nat.pow_le_pow_left h1 4
    have h3 := Nat.pow_le_pow_left h.le 4
    have h4 := Nat.pow_le_pow_left hk 2
    have h5 : 3*k^4*P^8 ≤ 2*P^2*b^4 := by
      linarith only [Nat.mul_le_mul_right (P^8) h4, Nat.mul_le_mul_left (P^2) h2,
        Nat.zero_le (P^10)]
    linarith only [h3,h5,scaled]
  exact ⟨by simpa using step 1 (by omega), step 2⟩

private theorem growth (i : ℕ) :
    (3+2*i)^3 + 24 ≤ 18*3^(i+1) ∧ (7+2*i)^3 ≤ 48*2^(i+3) := by
  induction i with
  | zero => decide
  | succ i ih =>
    obtain ⟨u,v⟩ := ih
    constructor
    · rw [pow_succ 3 (i+1)]
      linarith [show (3+2*(i+1))^3+24 ≤ 3*((3+2*i)^3+24) by ring_nf; omega]
    · rw [show i+1+3=i+3+1 by omega, pow_succ 2 (i+3)]
      cases i with
      | zero => decide
      | succ j => linarith [show (7+2*(j+1+1))^3 ≤ 2*(7+2*(j+1))^3 by ring_nf; omega]

private theorem largePrime {p a P c : ℕ} (hp : 3 ≤ p) (hP : 3 ≤ P)
    (hc : P^2 ≤ c) (hg : a^3+24 ≤ 18*P) :
    16*p^2 + a^3*P^2 + 2*p*c ≤ 2*1*p^2*P*c := by
  have coeff : a^3 + 2*p + 2*p^2 ≤ 2*p^2*P := by
    linarith only [Nat.mul_le_mul_right (a^3) (show 9 ≤ p^2 by nlinarith),
      Nat.mul_le_mul_left (p^2) hg, show 3*p ≤ p^2 by nlinarith]
  linarith only [Nat.mul_le_mul_right c coeff, Nat.mul_le_mul_left (a^3) hc,
    Nat.mul_le_mul_left (p^2) (show 8 ≤ c by nlinarith)]

private def rhs (a c : ℕ) := 2*c^4+a*c^3+2

/-- A trial lower endpoint. Its accuracy is checked on the finite range below. -/
private def lower (a c : ℕ) :=
  let P := 2^((a-1)/2)
  let r := (4*P*c^2+a*P*c+c)/(2*2^a)
  if 2^a*r^2 < rhs a c+r*c then r else r-1

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 8000 in
private theorem small :
    ∀ c : Fin 128, ∀ a : Fin 6, (a.val = 3 ∨ a.val = 5) → a.val+2 ≤ c.val →
      let d := lower a.val c.val
      2^a.val*d^2 < rhs a.val c.val+d*c.val ∧
      rhs a.val c.val+(d+1)*c.val < 2^a.val*(d+1)^2 := by
  decide +kernel

private theorem smallTwo {a c q : ℕ} (ha : a = 3 ∨ a = 5) (hc : c < 128)
    (hac : a+2 ≤ c) (hq : c ≤ q) (e : 2^a*q^2 = rhs a c+q*c) : False := by
  let d := lower a c
  have H : 2^a*d^2 < rhs a c+d*c ∧ rhs a c+(d+1)*c < 2^a*(d+1)^2 :=
    small ⟨c,hc⟩ ⟨a,by omega⟩ ha hac
  have h : c ≤ 2^a*q := hq.trans (Nat.le_mul_of_pos_left _ (by positivity))
  rcases le_or_gt q d with le | lt
  · have u : c ≤ 2^a*(d+q) := h.trans (by gcongr; omega)
    have m := mul_le_mul_of_nonneg_right
      (show (c:ℤ) ≤ (2:ℤ)^a*(d+q) by exact_mod_cast u)
      (show 0 ≤ (d:ℤ)-q by omega)
    zify at e H
    linarith only [H.1,e,m]
  · have u : c ≤ 2^a*(d+1+q) := h.trans (by gcongr; omega)
    have m := mul_le_mul_of_nonneg_right
      (show (c:ℤ) ≤ (2:ℤ)^a*(d+1+q) by exact_mod_cast u)
      (show 0 ≤ (q:ℤ)-(d+1) by omega)
    zify at e H
    linarith only [H.2,e,m]

set_option maxHeartbeats 1000000 in
theorem solve : DavisCases.H2 := by
  intro p q a b c hp _ _ ha ho _ _ _ hab hbq hqb hbc hcq hqc eb ec
  have hp2 := hp.two_le
  let i := (a-3)/2
  let t := p^i
  let P := p*t
  have hi : a = 3+2*i := by unfold i; omega
  have hP : P = p^(i+1) := by unfold P t; rw [pow_succ']
  have hpP : p ≤ P := Nat.le_mul_of_pos_right _ (by unfold t; positivity)
  have he : p^a = p*P^2 := by
    conv => lhs; rw [hi]
    rw [hP, ← pow_mul, ← pow_succ']
    congr 1
    omega
  rw [he] at eb ec
  have E : p*P^2*q^2 = p*c^4+a*c^3+q*c+2 := by rw [ec]; ring
  have applyGap (k : ℕ) (hk : 1 ≤ k) (hk4 : k ∣ 4) (hkt : k ∣ t) (hPc : P^2 ≤ c)
      (bound : 16*p^2 + a^3*P^2 + 2*p*c ≤ 2*k*p^2*P*c) : False := by
    exact gap (p := p) (P := P) (a := a) (c := c) (q := q) (t := t) (k := k)
      (by omega) (by omega) (by simp [P]) (by omega) (by omega) (by exact_mod_cast hPc)
      (by omega) (by exact_mod_cast hk4) (by exact_mod_cast hkt) (by exact_mod_cast bound)
      (by exact_mod_cast E)
  by_cases h3 : 3 ≤ p
  · have hg : a^3+24 ≤ 18*P := by
      rw [hi,hP]
      exact (growth i).1.trans (by gcongr)
    have haP : a ≤ P := by
      have : 18*a ≤ a^3+27 := by
        obtain ⟨j,hj⟩ := Nat.exists_eq_add_of_le ha
        rw [hj]
        ring_nf
        omega
      omega
    have hc := (sizes hp2 (by omega) haP hab (by omega) hbc hbq hqb hqc eb ec).1
    exact applyGap 1 le_rfl (one_dvd _) (one_dvd _) hc (largePrime h3 (by omega) hc hg)
  have pp : p = 2 := by omega
  by_cases ha7 : 7 ≤ a
  · obtain ⟨j,hj⟩ := Nat.exists_eq_add_of_le (show 2 ≤ i by omega)
    have hg : a^3 ≤ 48*P := by
      rw [hP,pp,show i+1=j+3 by omega,show a=7+2*j by omega]
      exact (growth j).2
    have h8 : 8 ≤ P := by
      rw [hP,pp]
      exact Nat.pow_le_pow_right (by decide : 0 < 2) (show 3 ≤ i+1 by omega)
    have haP : a ≤ P := by
      have u : 48*a ≤ a^3 := by
        have := Nat.mul_le_mul_right a (show 48 ≤ a^2 by nlinarith)
        linarith
      omega
    obtain ⟨hc, hc'⟩ := sizes hp2 (by omega) haP hab (by omega) hbc hbq hqb hqc eb ec
    have ht : 4 ∣ t := by
      unfold t
      rw [pp]
      exact pow_dvd_pow 2 (show 2 ≤ i by omega)
    apply applyGap 4 (by decide) (dvd_refl _) ht hc
    rw [pp]
    linarith only [Nat.mul_le_mul_right (P^2) hg, Nat.mul_le_mul_left P (hc' h8),
      Nat.mul_le_mul_right c h8,show 8 ≤ c by nlinarith]
  have hs : a = 3 ∨ a = 5 := by omega
  by_cases h : c < 128
  · apply smallTwo hs h (by omega) hcq
    rw [← he] at ec
    rw [pp] at ec
    unfold rhs
    rw [ec]
    ring
  have hP' : P = 2 ∨ P = 4 := by
    rw [hP,pp]
    rcases (show i = 0 ∨ i = 1 by omega) with hh|hh <;> rw [hh] <;> decide
  apply applyGap 1 le_rfl (one_dvd _) (one_dvd _) (by rcases hP' with hu|hu <;> rw [hu] <;> omega)
  rw [pp]
  rcases hs with hh|hh <;> rcases hP' with h|h <;> rw [hh,h] <;> omega
end DavisThree

-- Step H2 of oeis-a384537.R1.H3.R1: the accepted parent proof already proves this exact statement
-- (its `DavisCases.H2`, body verbatim equal) as `DavisThree.solve`.
theorem OMA.solution : OMA.R_oeis_a384537_R1_H3_R1.H2 :=
  DavisThree.solve
