import OMAReductions.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H3_R2_H4_R1_H1_R1_H4_R1_H3_R1

namespace OMA.Aux470

theorem prim_lt {n d q : ℕ} (hn : 0 < n) (hd : d ∣ n) (hq : q.Prime) (hqn : q ∣ n)
    (hcop : Nat.Coprime q d) : d < n := by
  have h : d * q ∣ n := Nat.Coprime.mul_dvd_of_dvd_of_dvd hcop.symm hd hqn
  have h2 := Nat.le_of_dvd hn h
  have hq2 := hq.two_le
  have hdpos : 0 < d := Nat.pos_of_dvd_of_pos hd hn
  nlinarith

theorem not_prim {n d : ℕ} (hp : ∀ d ∈ n.properDivisors, d.Deficient) (hd : d ∣ n) (hlt : d < n)
    (hab : d ≤ ∑ i ∈ d.properDivisors, i) : False := by
  have := hp d (Nat.mem_properDivisors.2 ⟨hd, hlt⟩)
  unfold Nat.Deficient at this
  omega

theorem cop357' {q d : ℕ} (hq : q.Prime) (h3 : q ≠ 3) (h5 : q ≠ 5) (h7 : q ≠ 7) (a b c : ℕ)
    (hd : d = 3 ^ a * 5 ^ b * 7 ^ c) : Nat.Coprime q d := by
  subst hd
  refine Nat.Coprime.mul_right (Nat.Coprime.mul_right ?_ ?_) ?_
  · exact Nat.Coprime.pow_right _ ((Nat.coprime_primes hq Nat.prime_three).2 h3)
  · exact Nat.Coprime.pow_right _ ((Nat.coprime_primes hq (by norm_num)).2 h5)
  · exact Nat.Coprime.pow_right _ ((Nat.coprime_primes hq (by norm_num)).2 h7)

theorem dvd357 {n d a b c : ℕ} (hd : d = 3 ^ a * 5 ^ b * 7 ^ c) (h3 : 3 ^ a ∣ n)
    (h5 : 5 ^ b ∣ n) (h7 : 7 ^ c ∣ n) : d ∣ n := by
  subst hd
  refine Nat.Coprime.mul_dvd_of_dvd_of_dvd ?_ (Nat.Coprime.mul_dvd_of_dvd_of_dvd ?_ h3 h5) h7
  · exact Nat.Coprime.mul (Nat.Coprime.pow _ _ (by norm_num)) (Nat.Coprime.pow _ _ (by norm_num))
  · exact Nat.Coprime.pow _ _ (by norm_num)

theorem abund315 {p : ℕ} (hp : p.Prime) (hcop : Nat.Coprime 315 p) (hle : p ≤ 104) :
    315 * p ≤ ∑ i ∈ (315 * p).properDivisors, i := by
  have h1 : ∑ i ∈ (315 * p).divisors, i = (∑ i ∈ (315:ℕ).divisors, i) * ∑ i ∈ p.divisors, i := by
    have := (ArithmeticFunction.isMultiplicative_sigma (k := 1)).map_mul_of_coprime hcop
    simp only [ArithmeticFunction.sigma_one_apply] at this
    exact this
  have h2 : ∑ i ∈ (315:ℕ).divisors, i = 624 := by decide +kernel
  have h3 : ∑ i ∈ p.divisors, i = 1 + p := by
    rw [hp.divisors, Finset.sum_pair (Nat.Prime.one_lt hp).ne]
  have h4 := Nat.sum_divisors_eq_sum_properDivisors_add_self (n := 315 * p)
  rw [h1, h2, h3] at h4
  omega

theorem exists_sorted (S : Finset ℕ) :
    ∃ L : List ℕ, L.Pairwise (· < ·) ∧ (∀ x, x ∈ L ↔ x ∈ S) := by
  obtain ⟨N, hN⟩ : ∃ N, ∀ x ∈ S, x < N :=
    ⟨S.sup id + 1, fun x hx => Nat.lt_succ_of_le (Finset.le_sup (f := id) hx)⟩
  refine ⟨(List.range N).filter (fun x => decide (x ∈ S)), ?_, ?_⟩
  · apply List.Pairwise.filter
    first
      | exact List.pairwise_lt_range
      | exact List.pairwise_lt_range _
      | exact List.pairwise_lt_range (n := N)
  · intro x
    simp only [List.mem_filter, List.mem_range, decide_eq_true_eq]
    exact ⟨fun h => h.2, fun h => ⟨hN x h, h⟩⟩

theorem fold_ok (f : ℕ → ℕ) (L : List ℕ) : ∀ c : ℕ, L.Pairwise (· < ·) →
    (∀ p ∈ L, c ≤ p ∧ p.Prime ∧ 2 < p ∧ 0 < f p) →
    (L.map (fun p => (p, f p))).foldr (fun (x : ℕ × ℕ) (rest : ℕ → Prop) (cutoff : ℕ) =>
        cutoff ≤ x.1 ∧ 2 < x.1 ∧ x.1.Prime ∧ Odd x.1 ∧ 0 < x.2 ∧ rest (x.1 + 2))
        (fun _ : ℕ => True) c := by
  induction L with
  | nil => intro c _ _; trivial
  | cons p L ih =>
    intro c hpw h
    rw [List.pairwise_cons] at hpw
    obtain ⟨h1, h2, h3, h4⟩ := h p (by simp)
    have hpo : Odd p := h2.odd_of_ne_two (by omega)
    simp only [List.map_cons, List.foldr_cons]
    refine ⟨h1, h3, h2, hpo, h4, ?_⟩
    apply ih (p + 2) hpw.2
    intro q hq
    obtain ⟨-, q2, q3, q4⟩ := h q (by simp [hq])
    have hlt := hpw.1 q hq
    have hqo : Odd q := q2.odd_of_ne_two (by omega)
    obtain ⟨a, rfl⟩ := hpo
    obtain ⟨b, rfl⟩ := hqo
    exact ⟨by omega, q2, q3, q4⟩

theorem main_aux
    (hcl : ∀ xs ys : List (ℕ × ℕ),
      List.Forall₂ (fun (s : ℕ × ℕ × Bool) (x : ℕ × ℕ) =>
        x.1.Prime ∧ s.1 = x.1 ∧ s.2.1 ≤ x.2 ∧ (s.2.2 = true → s.2.1 = x.2))
        ([(3, 2, true), (5, 1, true), (7, 1, true)] : List (ℕ × ℕ × Bool)) xs ∧
      (ys.foldr (fun (x : ℕ × ℕ) (rest : ℕ → Prop) (cutoff : ℕ) =>
        cutoff ≤ x.1 ∧ 2 < x.1 ∧ x.1.Prime ∧ Odd x.1 ∧ 0 < x.2 ∧ rest (x.1 + 2))
        (fun _ : ℕ => True) 105) ∧ ys.length = 5 →
      ((∀ x ∈ xs ++ ys, x.1.Prime) ∧ (xs ++ ys).Pairwise (fun x y => x.1 < y.1)) →
      let n := ((xs ++ ys).map fun (p, e) => p ^ e).prod
      n < 10 ^ 21 → n.Weird → (∀ d ∈ n.properDivisors, d.Deficient) → False) :
    ∀ n < 10 ^ 21, Odd n → n.Abundant → (∀ d ∈ n.properDivisors, d.Deficient) →
    3 ∣ n → n.primeFactors.card = 8 → 5 ∣ n → 2 ≤ n.factorization 3 → n.factorization 3 < 22 →
    n.factorization 3 % 4 ≠ 3 → 7 ∣ n → n.Pseudoperfect := by
  intro n hn ho ha hp h3 hc h5 hlo hhi hmod h7
  by_contra hpp
  have hnpos : 0 < n := by have := Nat.odd_iff.1 ho; omega
  have hn0 : n ≠ 0 := hnpos.ne'
  have p3 : Nat.Prime 3 := by norm_num
  have p5 : Nat.Prime 5 := by norm_num
  have p7 : Nat.Prime 7 := by norm_num
  have h357 : ({3, 5, 7} : Finset ℕ) ⊆ n.primeFactors := by
    intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl
    · exact Nat.mem_primeFactors.2 ⟨p3, h3, hn0⟩
    · exact Nat.mem_primeFactors.2 ⟨p5, h5, hn0⟩
    · exact Nat.mem_primeFactors.2 ⟨p7, h7, hn0⟩
  obtain ⟨S, hS⟩ : ∃ S, S = n.primeFactors \ {3, 5, 7} := ⟨_, rfl⟩
  have hScard : S.card = 5 := by
    have h1 : S.card + ({3, 5, 7} : Finset ℕ).card = n.primeFactors.card := by
      rw [hS]
      first
        | exact Finset.card_sdiff_add_card_eq_card h357
        | (rw [Finset.card_sdiff_of_subset h357]; have := Finset.card_le_card h357; omega)
        | (rw [Finset.card_sdiff h357]; have := Finset.card_le_card h357; omega)
    rw [hc] at h1
    have h2 : ({3, 5, 7} : Finset ℕ).card = 3 := by decide
    omega
  have hSmem : ∀ p ∈ S, p.Prime ∧ p ∣ n ∧ p ≠ 3 ∧ p ≠ 5 ∧ p ≠ 7 := by
    intro p hpS
    rw [hS, Finset.mem_sdiff, Nat.mem_primeFactors] at hpS
    obtain ⟨⟨hpp, hpn, -⟩, hnot⟩ := hpS
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hnot
    exact ⟨hpp, hpn, hnot.1, hnot.2.1, hnot.2.2⟩
  obtain ⟨q, hqS⟩ : S.Nonempty := by rw [← Finset.card_pos]; omega
  obtain ⟨hqp, hqn, hq3, hq5, hq7⟩ := hSmem q hqS
  have h9 : 3 ^ 2 ∣ n := (p3.pow_dvd_iff_le_factorization hn0).2 (by omega)
  have ha2 : n.factorization 3 = 2 := by
    by_contra hne
    have h27 : 3 ^ 3 ∣ n := (p3.pow_dvd_iff_le_factorization hn0).2 (by omega)
    have hd : 945 ∣ n := dvd357 (a := 3) (b := 1) (c := 1) (by norm_num) h27
      (by simpa using h5) (by simpa using h7)
    exact not_prim hp hd (prim_lt hnpos hd hqp hqn
      (cop357' (d := 945) hqp hq3 hq5 hq7 3 1 1 (by norm_num))) (by decide +kernel)
  have h5e : n.factorization 5 = 1 := by
    have h1 : 1 ≤ n.factorization 5 := (p5.pow_dvd_iff_le_factorization hn0).1 (by simpa using h5)
    by_contra hne
    have h25 : 5 ^ 2 ∣ n := (p5.pow_dvd_iff_le_factorization hn0).2 (by omega)
    have hd : 1575 ∣ n := dvd357 (a := 2) (b := 2) (c := 1) (by norm_num) h9 h25
      (by simpa using h7)
    exact not_prim hp hd (prim_lt hnpos hd hqp hqn
      (cop357' (d := 1575) hqp hq3 hq5 hq7 2 2 1 (by norm_num))) (by decide +kernel)
  have h7e : n.factorization 7 = 1 := by
    have h1 : 1 ≤ n.factorization 7 := (p7.pow_dvd_iff_le_factorization hn0).1 (by simpa using h7)
    by_contra hne
    have h49 : 7 ^ 2 ∣ n := (p7.pow_dvd_iff_le_factorization hn0).2 (by omega)
    have hd : 2205 ∣ n := dvd357 (a := 2) (b := 1) (c := 2) (by norm_num) h9
      (by simpa using h5) h49
    exact not_prim hp hd (prim_lt hnpos hd hqp hqn
      (cop357' (d := 2205) hqp hq3 hq5 hq7 2 1 2 (by norm_num))) (by decide +kernel)
  have hbig : ∀ p ∈ S, 105 ≤ p := by
    intro p hpS
    obtain ⟨hpp, hpn, hp3, hp5, hp7⟩ := hSmem p hpS
    by_contra hlt
    have hc315 : Nat.Coprime 315 p :=
      (cop357' (d := 315) hpp hp3 hp5 hp7 2 1 1 (by norm_num)).symm
    have hd315 : 315 ∣ n := dvd357 (a := 2) (b := 1) (c := 1) (by norm_num) h9
      (by simpa using h5) (by simpa using h7)
    have hd : 315 * p ∣ n := Nat.Coprime.mul_dvd_of_dvd_of_dvd hc315 hd315 hpn
    obtain ⟨q', hq'⟩ : (S.erase p).Nonempty := by
      rw [← Finset.card_pos, Finset.card_erase_of_mem hpS]; omega
    rw [Finset.mem_erase] at hq'
    obtain ⟨hq'p, hq'n, hq'3, hq'5, hq'7⟩ := hSmem q' hq'.2
    have hcop : Nat.Coprime q' (315 * p) :=
      Nat.Coprime.mul_right (cop357' (d := 315) hq'p hq'3 hq'5 hq'7 2 1 1 (by norm_num))
        ((Nat.coprime_primes hq'p hpp).2 hq'.1)
    exact not_prim hp hd (prim_lt hnpos hd hq'p hq'n hcop)
      (abund315 hpp hc315 (by omega))
  obtain ⟨L, hLsorted, hLmem⟩ := exists_sorted S
  have hLnodup : L.Nodup := by
    unfold List.Nodup
    exact List.Pairwise.imp (fun h => Nat.ne_of_lt h) hLsorted
  have hL' : L.toFinset = S := by ext x; simp [hLmem]
  have hLlen : L.length = 5 := by
    rw [← List.toFinset_card_of_nodup hLnodup, hL', hScard]
  have hprodN : ∏ p ∈ n.primeFactors, p ^ n.factorization p = n := by
    have h := Nat.factorization_prod_pow_eq_self hn0
    rw [Finsupp.prod, Nat.support_factorization] at h
    exact h
  have hsplit : (∏ p ∈ S, p ^ n.factorization p) *
      ∏ p ∈ ({3, 5, 7} : Finset ℕ), p ^ n.factorization p = n := by
    rw [hS, Finset.prod_sdiff h357]
    exact hprodN
  have h357prod : ∏ p ∈ ({3, 5, 7} : Finset ℕ), p ^ n.factorization p = 315 := by
    rw [Finset.prod_insert (by simp), Finset.prod_insert (by simp), Finset.prod_singleton,
      ha2, h5e, h7e]
    all_goals norm_num
  rw [h357prod] at hsplit
  have hLprod : ((L.map fun p => (p, n.factorization p)).map
      (fun x : ℕ × ℕ => x.1 ^ x.2)).prod = ∏ p ∈ S, p ^ n.factorization p := by
    rw [List.map_map, ← hL', List.prod_toFinset _ hLnodup]
    all_goals rfl
  have hprod : n = (([(3, 2), (5, 1), (7, 1)] ++ L.map fun p => (p, n.factorization p)).map
      (fun x : ℕ × ℕ => x.1 ^ x.2)).prod := by
    rw [List.map_append, List.prod_append, hLprod]
    have hx : (List.map (fun x : ℕ × ℕ => x.1 ^ x.2) [(3, 2), (5, 1), (7, 1)]).prod = 315 := by
      decide
    rw [hx]
    linarith
  have hw : n.Weird := by unfold Nat.Weird; exact ⟨ha, hpp⟩
  have key : ∀ m, m = (([(3, 2), (5, 1), (7, 1)] ++ L.map fun p => (p, n.factorization p)).map
      (fun x : ℕ × ℕ => x.1 ^ x.2)).prod →
      m < 10 ^ 21 → m.Weird → (∀ d ∈ m.properDivisors, d.Deficient) → False := by
    intro m hm
    subst hm
    exact hcl [(3, 2), (5, 1), (7, 1)] (L.map fun p => (p, n.factorization p))
      ⟨by
        refine List.Forall₂.cons ?_ (List.Forall₂.cons ?_ (List.Forall₂.cons ?_ List.Forall₂.nil)) <;>
          exact ⟨by norm_num, rfl, le_rfl, fun _ => rfl⟩,
       fold_ok (fun p => n.factorization p) L 105 hLsorted (fun p hpL => by
          have hpS := (hLmem p).1 hpL
          obtain ⟨hpp, hpn, -, -, -⟩ := hSmem p hpS
          have := hbig p hpS
          exact ⟨this, hpp, by omega, hpp.factorization_pos_of_dvd hn0 hpn⟩),
       by simp [hLlen]⟩
      ⟨by
        intro x hx
        rw [List.mem_append] at hx
        rcases hx with hx | hx
        · simp at hx
          rcases hx with rfl | rfl | rfl <;> norm_num
        · rw [List.mem_map] at hx
          obtain ⟨p, hpL, rfl⟩ := hx
          exact (hSmem p ((hLmem p).1 hpL)).1,
       by
        rw [List.pairwise_append]
        refine ⟨by decide, by rw [List.pairwise_map]; exact hLsorted, ?_⟩
        intro a ha b hb
        rw [List.mem_map] at hb
        obtain ⟨p, hpL, rfl⟩ := hb
        have := hbig p ((hLmem p).1 hpL)
        simp at ha
        rcases ha with rfl | rfl | rfl <;> (dsimp only; omega)⟩
  exact key n hprod hn hw hp

end OMA.Aux470

theorem OMA.solution : OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H3_R2_H4_R1_H1_R1_H4_R1_H3_R1.H1 := by
  first
    | exact OMA.Aux470.main_aux
    | (intro hcl; exact OMA.Aux470.main_aux hcl)
    | (intro _ hcl; exact OMA.Aux470.main_aux hcl)
