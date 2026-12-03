import OMAStatements.S_arxiv_2603_17434

/-!
For a nontrivial simultaneous divisor a, let b = n - a. Both n and a divide
b² - 1 and are coprime. Therefore a n divides b² - 1, forcing a < b.
Reflection pairs a nontrivial solution with a modular square root outside
the solution set. Four roots of unity thus suffice for the bound three.

Chinese remaindering and the two signs at each odd prime power give the
four-root bound for every odd n with at most two distinct prime factors.
The two remaining hypotheses separate odd and even n.

Source: https://arxiv.org/abs/2603.17434 (Conjecture 3.3).
-/

namespace OMA.R_arxiv_2603_17434_R4

open OMA.S_arxiv_2603_17434

private theorem sq_one_iff (m x : ℕ) (hx : 0 < x) :
    (x : ZMod m) ^ 2 = 1 ↔ m ∣ x ^ 2 - 1 := by
  have hpos : 0 < x ^ 2 := pow_pos hx _
  rw [← Nat.modEq_iff_dvd' (show 1 ≤ x ^ 2 by omega),
    ← ZMod.natCast_eq_natCast_iff]
  simp [eq_comm]

private theorem in_setA {n a : ℕ} :
    a ∈ setA n ↔ (1 ≤ a ∧ a < n) ∧ n ∣ a^2 - 1 ∧ a ∣ n^2 - 1 := by
  simp [setA]

private theorem below_half {n a : ℕ} (ha : a ∈ setA n) (h : a < n-1) :
    a < n-a := by
  obtain ⟨⟨ha1, han⟩, hna, han'⟩ := in_setA.mp ha
  have hn : 0 < n := by omega
  have hau : 0 < a := by omega
  have hcop : a.Coprime n := by
    apply Nat.dvd_one.mp
    have d1 : Nat.gcd a n ∣ a^2 :=
      (Nat.gcd_dvd_left a n).trans (dvd_pow_self a (by decide : 2 ≠ 0))
    have d2 := (Nat.gcd_dvd_right a n).trans hna
    have sub := Nat.dvd_sub d1 d2
    have hpos : 0 < a^2 := pow_pos hau _
    rwa [show a^2-(a^2-1) = 1 by omega] at sub
  have hc : 1 < n-a := by omega
  have dn : n ∣ (n-a)^2-1 := by
    apply (sq_one_iff n _ (by omega)).mp
    rw [Nat.cast_sub han.le, ZMod.natCast_self, zero_sub, neg_sq]
    exact (sq_one_iff n a hau).mpr hna
  have da : a ∣ (n-a)^2-1 := by
    apply (sq_one_iff a _ (by omega)).mp
    rw [Nat.cast_sub han.le, ZMod.natCast_self, sub_zero]
    exact (sq_one_iff a n hn).mpr han'
  have square : 1 < (n-a)^2 := by nlinarith [hc]
  have bound := Nat.le_of_dvd (show 0 < (n-a)^2-1 by omega)
    (hcop.mul_dvd_of_dvd_of_dvd da dn)
  by_contra! contra
  have t := Nat.mul_le_mul contra (show n-a ≤ n by omega)
  rw [← pow_two] at t
  omega

private def roots (n : ℕ) : Finset ℕ :=
  (Finset.Ico 1 n).filter fun a => n ∣ a^2-1

private theorem bound_of_few_roots {n : ℕ} (hn : 1 < n) (hr : (roots n).card ≤ 4) :
    (setA n).card ≤ 3 := by
  classical
  by_contra! many
  have some_other : ∃ a ∈ setA n, a ∉ ({1,n-1} : Finset ℕ) := by
    by_contra! h
    have card := Finset.card_le_card h
    have pair := Finset.card_insert_le 1 ({n-1} : Finset ℕ)
    simp only [Finset.card_singleton] at pair
    omega
  obtain ⟨a, ha, away⟩ := some_other
  obtain ⟨⟨apos,an⟩, na, _⟩ := in_setA.mp ha
  simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at away
  have ah : a < n-a := below_half ha (by omega)
  have bmem : n-a ∈ roots n := by
    simp only [roots, Finset.mem_filter, Finset.mem_Ico]
    refine ⟨⟨by omega,by omega⟩,?_⟩
    apply (sq_one_iff n _ (by omega)).mp
    rw [Nat.cast_sub an.le, ZMod.natCast_self, zero_sub, neg_sq]
    exact (sq_one_iff n a (by omega)).mpr na
  have outside : n-a ∉ setA n := by
    intro hb
    have := below_half hb (by omega)
    omega
  have subset : insert (n-a) (setA n) ⊆ roots n := by
    intro x hx
    rcases Finset.mem_insert.mp hx with rfl|hx
    · exact bmem
    · obtain ⟨hx,hroot,_⟩ := in_setA.mp hx
      exact Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr hx,hroot⟩
  have card := Finset.card_le_card subset
  rw [Finset.card_insert_of_notMem outside] at card
  omega

private def SignedRoots (m : ℕ) : Prop :=
  ∀ a : ℕ, 0 < a → m ∣ a^2-1 → (a : ZMod m) = 1 ∨ (a : ZMod m) = -1

private theorem signed_prime_power {p : ℕ} (hp : p.Prime) (hodd : 2 < p) (e : ℕ) :
    SignedRoots (p^e) := by
  intro a ha hdiv
  have ha1 : 1 ≤ a := by omega
  have factor : (a-1)*(a+1) = a^2-1 := by
    have ha2 : 0 < a^2 := pow_pos ha _
    nlinarith [Nat.sub_add_cancel ha1, Nat.sub_add_cancel (show 1 ≤ a^2 by omega)]
  rw [← factor] at hdiv
  by_cases h : p ∣ a-1
  · left
    have cp : p.Coprime (a+1) := hp.coprime_iff_not_dvd.mpr (by
      intro hplus
      have both := Nat.dvd_sub hplus h
      rw [show a+1-(a-1) = 2 by omega] at both
      exact (not_le.mpr hodd) (Nat.le_of_dvd (by decide) both))
    have power := (cp.pow_left e).dvd_of_dvd_mul_right hdiv
    simpa using (ZMod.natCast_eq_natCast_iff a 1 (p^e)).mpr
      ((Nat.modEq_iff_dvd' ha1).mpr power).symm
  · right
    have cp := (hp.coprime_iff_not_dvd.mpr h).pow_left e
    have power := cp.dvd_of_dvd_mul_left hdiv
    have hz := (ZMod.natCast_eq_zero_iff _ _).mpr power
    push_cast at hz
    exact eq_neg_of_add_eq_zero_left hz

private theorem four_roots {p q : ℕ} (hp : SignedRoots p) (hq : SignedRoots q)
    (cop : p.Coprime q) : (roots (p*q)).card ≤ 4 := by
  classical
  let s : Finset (ZMod p) := {1,-1}
  let t : Finset (ZMod q) := {1,-1}
  let f : ℕ → ZMod p × ZMod q := fun a => (a,a)
  have info {x : ℕ} (hx : x ∈ roots (p*q)) :
      (1 ≤ x ∧ x < p*q) ∧ p*q ∣ x^2-1 := by
    simpa [roots] using hx
  have bound : (roots (p*q)).card ≤ (s ×ˢ t).card := by
    apply Finset.card_le_card_of_injOn f
    · intro x hx
      obtain ⟨⟨hx1,_⟩,hd⟩ := info hx
      have h1 := hp x (by omega) ((dvd_mul_right p q).trans hd)
      have h2 := hq x (by omega) ((dvd_mul_left q p).trans hd)
      simpa [s,t,f] using And.intro h1 h2
    · intro x hx y hy he
      have e1 := congrArg Prod.fst he
      have e2 := congrArg Prod.snd he
      change (x : ZMod p) = y at e1
      change (x : ZMod q) = y at e2
      have hxy : x ≡ y [MOD p*q] :=
        (Nat.modEq_and_modEq_iff_modEq_mul cop).mp
          ⟨(ZMod.natCast_eq_natCast_iff _ _ _).mp e1,(ZMod.natCast_eq_natCast_iff _ _ _).mp e2⟩
      exact hxy.eq_of_lt_of_lt (info hx).1.2 (info hy).1.2
  have hs : s.card ≤ 2 := (Finset.card_insert_le 1 ({-1} : Finset (ZMod p))).trans (by simp)
  have ht : t.card ≤ 2 := (Finset.card_insert_le 1 ({-1} : Finset (ZMod q))).trans (by simp)
  rw [Finset.card_product] at bound
  exact bound.trans (Nat.mul_le_mul hs ht)

private theorem few_odd_primes {n : ℕ} (hn : 1 < n) (odd : Odd n)
    (few : n.primeFactors.card ≤ 2) : (roots n).card ≤ 4 := by
  classical
  have identity := Nat.prod_primeFactors_pow_factorization (show n ≠ 0 by omega)
  have prime_info {p : ℕ} (hp : p ∈ n.primeFactors) : p.Prime ∧ 2 < p := by
    obtain ⟨hprime, hdvd, _⟩ := Nat.mem_primeFactors.mp hp
    refine ⟨hprime,?_⟩
    have h2 := hprime.two_le
    by_contra! h
    obtain rfl : p = 2 := by omega
    obtain ⟨t,ht⟩ := hdvd
    obtain ⟨k,hk⟩ := odd
    omega
  have zero : n.primeFactors.card ≠ 0 := by
    intro h
    rw [Finset.card_eq_zero.mp h, Finset.prod_empty] at identity
    omega
  rcases (show n.primeFactors.card = 1 ∨ n.primeFactors.card = 2 by omega) with one|two
  · obtain ⟨p,hp⟩ := Finset.card_eq_one.mp one
    obtain ⟨prime,large⟩ := prime_info (p:=p) (by rw [hp]; simp)
    rw [hp, Finset.prod_singleton] at identity
    have s1 : SignedRoots 1 := fun _ _ _ => Or.inl (Subsingleton.elim _ _)
    have hc := four_roots (signed_prime_power prime large (n.factorization p)) s1
      (Nat.coprime_one_right _)
    rw [mul_one] at hc
    exact (congrArg (fun t => (roots t).card) identity).le.trans hc
  · obtain ⟨p,q,hpq,hs⟩ := Finset.card_eq_two.mp two
    obtain ⟨pp,lp⟩ := prime_info (p:=p) (by rw [hs]; simp)
    obtain ⟨pq,lq⟩ := prime_info (p:=q) (by rw [hs]; simp)
    rw [hs, Finset.prod_insert (by simpa using hpq), Finset.prod_singleton] at identity
    have cp := (((Nat.coprime_primes pp pq).mpr hpq).pow_left (n.factorization p)).pow_right
      (n.factorization q)
    exact (congrArg (fun t => (roots t).card) identity).le.trans
      (four_roots (signed_prime_power pp lp _) (signed_prime_power pq lq _) cp)

/-- Odd integers with at least three distinct prime factors. -/
def H1 : Prop := ∀ n : ℕ, 1 < n → Odd n → 3 ≤ n.primeFactors.card → (setA n).card ≤ 3

/-- Even integers with more than four square roots of unity modulo n. -/
def H2 : Prop := ∀ n : ℕ, 1 < n → Even n → 4 < (roots n).card → (setA n).card ≤ 3

theorem main : H1 → H2 → type_of% @OMA.S_arxiv_2603_17434.main := by
  intro oddCase evenCase n hn
  by_cases small : (roots n).card ≤ 4
  · exact bound_of_few_roots hn small
  rcases Nat.even_or_odd n with even|odd
  · exact evenCase n hn even (by omega)
  · exact oddCase n hn odd (by
      by_contra! few
      exact small (few_odd_primes hn odd (by omega)))

end OMA.R_arxiv_2603_17434_R4
