import OMAReductions.R_Erdos287_erdos_287_R1_H2_R1_H1_R1_H2_R1

/-!
For each prime `p > 11` with every denominator below `4p`, the only possible
multiples of `p` are `p`, `2p`, and `3p`. The nonempty subsums of their
reciprocals have numerator at most `11` over `6p`, so none can occur.
When `2r+1 = 3p` for a second prime `r`, this removes consecutive entries
`2r` and `3p` in the denominator interval. The kernel certificates use
this obstruction through the stated exponent cutoff.

For larger exponents the obstruction still excludes every such prime pair
in the window. The highest remaining dyadic layer in `R` is empty or has
at least two denominators. Clearing denominators makes its cardinality even.
-/

open Finset

namespace OMA.R_Erdos287_erdos_287_R1_H2_R1_H1_R1_H2_R1_H1_R1

private theorem prime_not_dvd_lcm {p : ℕ} (hp : p.Prime) (S : Finset ℕ)
    (h : ∀ d ∈ S, ¬ p ∣ d) : ¬ p ∣ S.lcm id := by
  induction S using Finset.induction_on with
  | empty => simpa using hp.not_dvd_one
  | @insert d S hd ih =>
    rw [Finset.lcm_insert, id_eq]
    change ¬ p ∣ Nat.lcm d (S.lcm id)
    rw [hp.dvd_lcm]
    exact not_or.mpr ⟨h d (mem_insert_self _ _), ih (fun x hx => h x (mem_insert_of_mem hx))⟩

/-- When the only possible multiples of `p` are `p`, `2p`, and `3p`,
their nonempty subsums have numerators between 1 and 11 over `6p`. -/
private theorem no_large_prime_multiple (S : Finset ℕ) {p : ℕ} (hp : p.Prime)
    (hp11 : 11 < p) (hB : ∀ d ∈ S, 0 < d ∧ d < 4*p)
    (hs : ∑ d ∈ S, 1/(d:ℝ) = 1) : ∀ d ∈ S, ¬ p ∣ d := by
  intro d hd hpd
  let C := S.filter (fun t => p ∣ t)
  let A := S.filter (fun t => ¬ p ∣ t)
  let L := A.lcm id
  let Q := 6*p
  let K := ∑ t ∈ C, Q/t
  have hC (t : ℕ) (ht : t ∈ C) : t = p ∨ t = 2*p ∨ t = 3*p := by
    obtain ⟨htS, k, rfl⟩ := mem_filter.mp ht
    have ⟨hpos,hlt⟩ := hB _ htS
    have hk0 : 0 < k := Nat.pos_of_mul_pos_left hpos
    have hlt' : p*k < p*4 := by simpa [Nat.mul_comm] using hlt
    have hk4 : k < 4 := Nat.lt_of_mul_lt_mul_left hlt'
    interval_cases k <;> simp [Nat.mul_comm]
  have hp0 := hp.pos
  have hdiv (t : ℕ) (ht : t ∈ C) : t ∣ Q := by
    rcases hC t ht with rfl | rfl | rfl
    · exact ⟨6, Nat.mul_comm _ _⟩
    · exact ⟨3, by dsimp [Q]; ring⟩
    · exact ⟨2, by dsimp [Q]; ring⟩
  have hlo : 0 < K := by
    refine sum_pos' (fun _ _ => Nat.zero_le _) ⟨d, mem_filter.mpr ⟨hd,hpd⟩, ?_⟩
    exact Nat.div_pos (Nat.le_of_dvd (by dsimp [Q]; omega) (hdiv d (mem_filter.mpr ⟨hd,hpd⟩)))
      (hB d hd).1
  have hhi : K ≤ 11 := by
    have hsub : C ⊆ ({p, 2*p, 3*p} : Finset ℕ) := by
      intro t ht
      simpa only [mem_insert, mem_singleton] using hC t ht
    refine (sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => Nat.zero_le _)).trans ?_
    rw [sum_insert (by simp; omega), sum_insert (by simp; omega), sum_singleton]
    have e1 : Q/p = 6 := Nat.mul_div_cancel _ hp0
    have e2 : Q/(2*p) = 3 := by
      rw [show Q = 3*(2*p) by dsimp [Q]; ring, Nat.mul_div_cancel _ (by omega)]
    have e3 : Q/(3*p) = 2 := by
      rw [show Q = 2*(3*p) by dsimp [Q]; ring, Nat.mul_div_cancel _ (by omega)]
    rw [e1,e2,e3]
    decide
  have hL : ¬ p ∣ L := prime_not_dvd_lcm hp A (fun t ht => (mem_filter.mp ht).2)
  have heq : K*L + Q * (∑ t ∈ A, L/t) = Q*L := by
    apply Nat.cast_injective (R := ℝ)
    push_cast
    have hsum : (∑ t ∈ C, 1/(t:ℝ)) + (∑ t ∈ A, 1/(t:ℝ)) = 1 :=
      (sum_filter_add_sum_filter_not S (fun t => p ∣ t) _).trans hs
    have scaled := congrArg (fun r : ℝ => (Q:ℝ)*(L:ℝ)*r) hsum
    rw [mul_add, mul_one] at scaled
    have hfirst : (K:ℝ)*(L:ℝ) = (Q:ℝ)*(L:ℝ)*(∑ t ∈ C, 1/(t:ℝ)) := by
      dsimp only [K]
      rw [Nat.cast_sum, sum_mul, mul_sum]
      apply sum_congr rfl
      intro t ht
      rw [Nat.cast_div (hdiv t ht) (by exact_mod_cast (hB t (mem_filter.mp ht).1).1.ne')]
      ring
    have hsecond : (Q:ℝ)*(∑ t ∈ A, ((L/t:ℕ):ℝ)) = (Q:ℝ)*(L:ℝ)*(∑ t ∈ A, 1/(t:ℝ)) := by
      rw [mul_sum, mul_sum]
      apply sum_congr rfl
      intro t ht
      have hl : t ∣ L := dvd_lcm ht
      rw [Nat.cast_div hl (by exact_mod_cast (hB t (mem_filter.mp ht).1).1.ne')]
      ring
    rw [hfirst,hsecond]
    exact scaled
  have hQ : p ∣ Q := dvd_mul_left _ _
  have hK := (Nat.dvd_add_left (dvd_mul_of_dvd_left hQ (∑ t ∈ A, L/t))).mp
    (heq ▸ dvd_mul_of_dvd_left hQ L)
  have hk := (hp.dvd_mul.mp hK).resolve_right hL
  have := Nat.le_of_dvd hlo hk
  omega

private theorem gap_pair_obstruction (S : Finset ℕ) {p r a B : ℕ}
    (hp : p.Prime) (hr : r.Prime) (hp11 : 11 < p) (hrel : 2*r+1 = 3*p)
    (ha : a ∈ S) (hB : B ∈ S) (hab : a ≤ 2*r) (hlow : 3*p ≤ B) (hhigh : B < 4*p)
    (hpos : ∀ d ∈ S, 0 < d) (hmax : ∀ d ∈ S, d ≤ B)
    (hgap : ∀ a ∈ S, ∀ b ∈ S, ∀ x, a ≤ x → x < b → x ∈ S ∨ x+1 ∈ S)
    (hs : ∑ d ∈ S, 1/(d:ℝ) = 1) : False := by
  have missingp := no_large_prime_multiple S hp hp11 (fun d hd =>
    ⟨hpos d hd,(hmax d hd).trans_lt hhigh⟩) hs
  have missingr := no_large_prime_multiple S hr (by omega : 11 < r) (fun d hd =>
    ⟨hpos d hd, by have := hmax d hd; omega⟩) hs
  rcases hgap a ha B hB (2*r) hab (by omega) with h | h
  · exact missingr _ h (dvd_mul_left _ _)
  · rw [hrel] at h
    exact missingp _ h (dvd_mul_left _ _)

private theorem minimum_bound (R : Finset ℕ) {A B : ℕ}
    (hA : ∀ d ∈ R, A ≤ d) (hB : ∀ d ∈ R, d ≤ B) (hpos : ∀ d ∈ R, 0 < d)
    (hs : ∑ d ∈ R, 1/(d:ℝ) = 1) : 2*A ≤ B+1 := by
  have hR : (A:ℝ) ≤ R.card := calc
    (A:ℝ) = (A:ℝ) * ∑ d ∈ R, 1/(d:ℝ) := by rw [hs, mul_one]
    _ ≤ ∑ _ ∈ R, (1:ℝ) := by
      rw [mul_sum]
      apply sum_le_sum
      intro d hd
      have hd0 : (0:ℝ) < d := by exact_mod_cast hpos d hd
      rw [mul_one_div, div_le_one hd0]
      exact_mod_cast hA d hd
    _ = R.card := by simp
  have ha : A ≤ R.card := by exact_mod_cast hR
  have hc : R.card ≤ (Icc A B).card := card_le_card
    (fun d hd => mem_Icc.mpr ⟨hA d hd,hB d hd⟩)
  rw [Nat.card_Icc] at hc
  omega

private theorem cleared_sum (R : Finset ℕ) (hpos : ∀ d ∈ R, 0 < d) :
    (∑ d ∈ R, ((R.lcm id / d : ℕ):ℝ)) = ((R.lcm id : ℕ) : ℝ) * ∑ d ∈ R, 1/(d:ℝ) := by
  rw [mul_sum]
  apply sum_congr rfl
  intro d hd
  have hdiv : d ∣ R.lcm id := dvd_lcm hd
  rw [Nat.cast_div hdiv (by exact_mod_cast (hpos d hd).ne')]
  ring

private theorem unit_sum (R : Finset ℕ) (hpos : ∀ d ∈ R, 0 < d)
    (h : (∑ d ∈ R, R.lcm id / d) = R.lcm id) : ∑ d ∈ R, 1/(d:ℝ) = 1 := by
  have hc := congrArg (fun n : ℕ => (n:ℝ)) h
  rw [Nat.cast_sum, cleared_sum R hpos] at hc
  have hn : R.lcm id ≠ 0 := lcm_ne_zero_iff.mpr (fun d hd => (hpos d hd).ne')
  apply mul_left_cancel₀ (by exact_mod_cast hn : ((R.lcm id : ℕ) : ℝ) ≠ 0)
  simpa only [mul_one] using hc

private theorem highLayer_even (R : Finset ℕ) (s : ℕ)
    (hpos : ∀ d ∈ R, 0 < d) (hcap : ∀ d ∈ R, ¬ 2^(s+1) ∣ d)
    (hsum : Even (∑ d ∈ R, R.lcm id / d)) :
    Even ((R.filter (fun d => 2^s ∣ d)).card) := by
  let L := R.lcm id
  let S := R.filter (fun d => 2^s ∣ d)
  rcases S.eq_empty_or_nonempty with hempty | ⟨d, hd⟩
  · change Even S.card
    rw [hempty, card_empty]
    exact ⟨0,rfl⟩
  have hL0 : L ≠ 0 := lcm_ne_zero_iff.mpr (fun d hd => (hpos d hd).ne')
  have hLd : 2^s ∣ L := (mem_filter.mp hd).2.trans (dvd_lcm (mem_filter.mp hd).1)
  have hfL : L.factorization 2 = s := by
    have hlo := (Nat.prime_two.pow_dvd_iff_le_factorization hL0).mp hLd
    have hhi : L.factorization 2 ≤ s := by
      change (R.lcm id).factorization 2 ≤ s
      rw [Finset.factorization_lcm (f := id) (fun d hd => (hpos d hd).ne') 2]
      apply Finset.sup_le
      intro x hx
      exact Nat.lt_succ_iff.mp (Nat.lt_of_not_ge (fun h =>
        hcap x hx ((Nat.prime_two.pow_dvd_iff_le_factorization (hpos x hx).ne').mpr h)))
    exact le_antisymm hhi hlo
  have hpar : (∑ x ∈ R, L/x) ≡ (∑ x ∈ R, if 2^s ∣ x then 1 else 0) [MOD 2] := by
    apply Nat.ModEq.sum
    intro x hx
    have hdiv : x ∣ L := dvd_lcm hx
    have hd0 : L/x ≠ 0 := (Nat.div_pos
      (Nat.le_of_dvd (Nat.pos_of_ne_zero hL0) hdiv) (hpos x hx)).ne'
    have hfactor : (L/x).factorization 2 = s-x.factorization 2 := by
      rw [Nat.factorization_div hdiv, Finsupp.tsub_apply, hfL]
    have iff₁ := Nat.prime_two.pow_dvd_iff_le_factorization (k := s) (hpos x hx).ne'
    have iff₂ := Nat.prime_two.dvd_iff_one_le_factorization hd0
    change (L/x)%2 = (if (2:ℕ)^s ∣ x then 1 else 0)%2
    split_ifs with h
    · have hxv := iff₁.mp h
      have hn : ¬ 2 ∣ L/x := by rw [iff₂, hfactor]; omega
      rw [Nat.dvd_iff_mod_eq_zero] at hn
      omega
    · have hxv := mt iff₁.mpr h
      have hy : 2 ∣ L/x := by rw [iff₂,hfactor]; omega
      rw [Nat.dvd_iff_mod_eq_zero] at hy
      omega
  rw [← sum_filter] at hpar
  simp only [sum_const, nsmul_eq_mul, mul_one, Nat.ModEq] at hpar
  rw [Nat.even_iff] at hsum ⊢
  exact hpar.symm.trans hsum

private theorem highLayer_empty_or_two (R : Finset ℕ) (s : ℕ)
    (hpos : ∀ d ∈ R, 0 < d) (hcap : ∀ d ∈ R, ¬ 2^(s+1) ∣ d)
    (hsum : Even (∑ d ∈ R, R.lcm id / d)) :
    (∀ d ∈ R, ¬ 2^s ∣ d) ∨
      ∃ a ∈ R, ∃ b ∈ R, a ≠ b ∧ 2^s ∣ a ∧ 2^s ∣ b := by
  classical
  let S := R.filter (fun d => 2^s ∣ d)
  have hpar : Even S.card := highLayer_even R s hpos hcap hsum
  by_cases h : S.Nonempty
  · have hcard : 0 < S.card := card_pos.mpr h
    rw [Nat.even_iff] at hpar
    obtain ⟨a,ha,b,hb,hab⟩ := one_lt_card.mp (show 1 < S.card by omega)
    exact Or.inr ⟨a,(mem_filter.mp ha).1,b,(mem_filter.mp hb).1,hab,
      (mem_filter.mp ha).2,(mem_filter.mp hb).2⟩
  · left
    intro d hd hdvd
    exact h ⟨d,mem_filter.mpr ⟨hd,hdvd⟩⟩

private theorem iterated_squaring_mod (p a s : ℕ) :
    Nat.rec (a % p) (fun _ x => x ^ 2 % p) s = a ^ (2 ^ s) % p := by
  induction s with
  | zero => simp
  | succ s ih =>
    change (Nat.rec (a % p) (fun _ x => x ^ 2 % p) s) ^ 2 % p = a ^ (2 ^ (s+1)) % p
    rw [ih, pow_succ 2, pow_mul, ← Nat.pow_mod]

private theorem prime_from_squares {n k s a : ℕ} (hk : 0 < k) (hlarge : k < (1 <<< (s+1)))
    (hn : n = k * (1 <<< (s+1)) + 1)
    (hres : Nat.rec (a % n) (fun _ x => x ^ 2 % n) s = n - 1) : n.Prime := by
  simp only [Nat.shiftLeft_eq, one_mul] at hlarge hn
  let Q : ℕ := 2 ^ (s+1)
  have hQ : 0 < Q := Nat.two_pow_pos _
  have hQ2 : 2 ≤ Q := by dsimp [Q]; rw [pow_succ]; have := Nat.two_pow_pos s; omega
  have hn3 : 3 ≤ n := by
    have hmul := Nat.mul_le_mul_right Q (show 1 ≤ k by omega)
    change n = k*Q+1 at hn
    simp only [one_mul] at hmul
    omega
  have n_odd : ¬ 2 ∣ n := by
    have two_dvd : 2 ∣ k * Q := dvd_mul_of_dvd_right (dvd_pow_self 2 (by omega)) k
    change n = k*Q+1 at hn
    omega
  have hmod : a ^ (2 ^ s) ≡ n-1 [MOD n] := by
    unfold Nat.ModEq
    rw [← iterated_squaring_mod n a s, hres, Nat.mod_eq_of_lt (by omega : n - 1 < n)]
  by_contra hcomp
  let r := n.minFac
  have hr : r.Prime := Nat.minFac_prime (by omega)
  have hrn : r ∣ n := Nat.minFac_dvd n
  have hr2 : r ≠ 2 := fun h => n_odd (h ▸ hrn)
  have : Fact r.Prime := ⟨hr⟩
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have hnz : (n : ZMod r) = 0 := (ZMod.natCast_eq_zero_iff n r).mpr hrn
  have hrpow : (a : ZMod r) ^ (2 ^ s) = -1 := by
    have he := (ZMod.natCast_eq_natCast_iff _ _ _).mpr (hmod.of_dvd hrn)
    simpa [Nat.cast_sub (show 1 ≤ n by omega), hnz] using he
  have hnot : (-1 : ZMod r) ≠ 1 := by
    intro h
    have he : (2 : ZMod r) = 0 := by linear_combination -h
    exact hr2 ((Nat.prime_dvd_prime_iff_eq hr Nat.prime_two).mp
      ((ZMod.natCast_eq_zero_iff 2 r).mp (by exact_mod_cast he)))
  have ha : (a : ZMod r) ≠ 0 := by
    intro h
    rw [h, zero_pow (Nat.two_pow_pos s).ne'] at hrpow
    exact neg_ne_zero.mpr one_ne_zero hrpow.symm
  have hfull : (a : ZMod r) ^ (2 ^ (s+1)) = 1 := by
    rw [pow_succ 2, pow_mul, hrpow]
    norm_num
  have hord : orderOf (a : ZMod r) = Q :=
    orderOf_eq_prime_pow (by simpa [hrpow] using hnot) hfull
  have hdiv : Q ∣ r - 1 := hord ▸ orderOf_dvd_of_pow_eq_one (ZMod.pow_card_sub_one_eq_one ha)
  have hqr : Q < r := by
    have := hr.two_le
    have := Nat.le_of_dvd (by omega : 0 < r - 1) hdiv
    omega
  have hr_sq : r ^ 2 ≤ n := Nat.minFac_sq_le_self (by omega) hcomp
  change k < Q at hlarge
  change n = k * Q + 1 at hn
  nlinarith [Nat.mul_lt_mul_of_pos_right hlarge hQ, Nat.pow_lt_pow_left hqr (by decide : 2 ≠ 0)]



private def smallPowMod (a m k : ℕ) : ℕ :=
  Nat.binaryRec (motive := fun _ => ℕ) (1 % m)
    (fun b _ v => (v*v*(if b then a else 1)) % m) k

private theorem smallPowMod_eq (a m k : ℕ) : smallPowMod a m k = a^k % m := by
  induction k using Nat.binaryRec with
  | zero => simp [smallPowMod]
  | bit b k ih =>
    have step : smallPowMod a m (Nat.bit b k) =
        (smallPowMod a m k * smallPowMod a m k * (if b then a else 1)) % m := by
      unfold smallPowMod
      rw [Nat.binaryRec_eq]
      left
      simp only [Bool.false_eq_true, if_false, mul_one]
      rw [← Nat.mul_mod, one_mul]
    rw [step, ih]
    cases b
    · simp only [Bool.false_eq_true, if_false, mul_one, Nat.bit_false, two_mul, pow_add]
      exact (Nat.mul_mod _ _ _).symm
    · simp only [if_true, Nat.bit_true, two_mul, pow_succ, pow_add]
      rw [Nat.mul_mod _ a, ← Nat.mul_mod]
      rw [Nat.mul_mod (a^k * a^k) a, Nat.mul_mod (a^k) (a^k)]
      exact Nat.mul_mod _ _ _

private abbrev Certificate := ℕ × ℕ × ℕ × ℕ

private def candidate (c : Certificate) : ℕ := c.1 * (1 <<< (c.2.1+2)) + 1

private def verifyPair (c : Certificate) : Bool :=
  let ⟨k,s,a,b⟩ := c
  let p := candidate c
  let r := (3*k)*(1 <<< (s+1))+1
  decide (0 < k ∧ k < (1 <<< (s+2)) ∧ 3*k < (1 <<< (s+1)) ∧ 11 < p) &&
    (Nat.rec (smallPowMod a p k) (fun _ x => x^2 % p) (s+1) == p-1) &&
    (Nat.rec (smallPowMod b r (3*k)) (fun _ x => x^2 % r) s == r-1)

private theorem verifyPair_sound (c : Certificate) (h : verifyPair c = true) :
    ∃ r : ℕ, (candidate c).Prime ∧ r.Prime ∧ 11 < candidate c ∧ 2*r+1 = 3*candidate c := by
  rcases c with ⟨k,s,a,b⟩
  let p := k*(1 <<< (s+2))+1
  let r := (3*k)*(1 <<< (s+1))+1
  change (decide (0 < k ∧ k < (1 <<< (s+2)) ∧ 3*k < (1 <<< (s+1)) ∧ 11 < p) &&
    (Nat.rec (smallPowMod a p k) (fun _ x => x^2 % p) (s+1) == p-1) &&
    (Nat.rec (smallPowMod b r (3*k)) (fun _ x => x^2 % r) s == r-1)) = true at h
  simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h
  obtain ⟨⟨⟨hk,hkp,hkr,h11⟩,ha⟩,hb⟩ := h
  rw [smallPowMod_eq] at ha hb
  change ∃ r : ℕ, p.Prime ∧ r.Prime ∧ 11 < p ∧ 2*r+1 = 3*p
  refine ⟨r, prime_from_squares hk hkp rfl ha,
    prime_from_squares (by omega : 0 < 3*k) hkr rfl hb, h11, ?_⟩
  dsimp only [p,r]
  simp only [Nat.shiftLeft_eq, one_mul, show s+2 = (s+1)+1 by omega, pow_succ]
  ring

private def verifyRow (i : ℕ) (row : Certificate × Certificate) : Bool :=
  let q := 1 <<< (2*i+1)
  let A := candidate row.1
  let B := candidate row.2
  decide (3*A ≤ 2*q ∧ 3*B ≤ 4*A ∧ 3*q < 4*B) &&
    verifyPair row.1 && verifyPair row.2


private theorem verifyBlock_sound (first : ℕ) (rows : List (Certificate × Certificate))
    (verified : (rows.zipIdx first).all (fun (row, i) => verifyRow i row) = true)
    (i : ℕ) (hlo : first ≤ i) (hhi : i < first+rows.length)
    (B : ℕ) (hB0 : 2*(1 <<< (2*i+1)) < B) (hB1 : B ≤ 3*(1 <<< (2*i+1))) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧ 11 < p ∧ 2*r+1 = 3*p ∧ 3*p ≤ B ∧ B < 4*p := by
  have hn : i-first < rows.length := by omega
  let row := rows[i-first]
  have hm : (row, first+(i-first)) ∈ rows.zipIdx first := by
    rw [List.mk_add_mem_zipIdx_iff_getElem?]
    exact List.getElem?_eq_getElem hn
  rw [Nat.add_sub_of_le hlo] at hm
  have h := List.all_eq_true.mp verified _ hm
  change verifyRow i row = true at h
  simp only [verifyRow, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨ha,hb,hc⟩,hA⟩,hC⟩ := h
  by_cases hB' : B < 4*candidate row.1
  · obtain ⟨r,hp,hr,h11,hrp⟩ := verifyPair_sound _ hA
    exact ⟨candidate row.1,r,hp,hr,h11,hrp,ha.trans hB0.le,hB'⟩
  obtain ⟨r,hp,hr,h11,hrp⟩ := verifyPair_sound _ hC
  exact ⟨candidate row.2,r,hp,hr,h11,hrp,hb.trans (Nat.le_of_not_gt hB'),
    hB1.trans_lt hc⟩


set_option maxRecDepth 4096 in
set_option maxHeartbeats 40000000 in
private theorem certified_window (i : ℕ) (lo : 256 ≤ i) (hi : i ≤ 511)
    (B : ℕ) (hB0 : 2*(1 <<< (2*i+1)) < B) (hB1 : B ≤ 3*(1 <<< (2*i+1))) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧ 11 < p ∧ 2*r+1 = 3*p ∧ 3*p ≤ B ∧ B < 4*p := by
  have certify_256_263 (i : ℕ) (lo : 256 ≤ i) (hi : i ≤ 263)
      (B : ℕ) (hB0 : 2*(1 <<< (2*i+1)) < B) (hB1 : B ≤ 3*(1 <<< (2*i+1))) :
      ∃ p r : ℕ, p.Prime ∧ r.Prime ∧ 11 < p ∧ 2*r+1 = 3*p ∧ 3*p ≤ B ∧ B < 4*p := by
    let rows : List (Certificate × Certificate) := [
      ((2667189, 489, 5, 13), (843675, 491, 11, 19)),
      ((2628191, 491, 3, 7), (210594, 495, 17, 5)),
      ((172850, 497, 3, 7), (873086, 495, 3, 19)),
      ((668771, 497, 3, 5), (210845, 499, 3, 7)),
      ((168461, 501, 3, 5), (845490, 499, 7, 41)),
      ((685611, 501, 7, 5), (841409, 501, 3, 7)),
      ((10575, 509, 13, 11), (13356, 509, 23, 5)),
      ((169935, 507, 7, 7), (217346, 507, 3, 7))]
    have hlen : rows.length = 8 := rfl
    exact verifyBlock_sound 256 rows (by decide +kernel) i lo (by rw [hlen]; omega) B hB0 hB1


  have certify_264_271 (i : ℕ) (lo : 264 ≤ i) (hi : i ≤ 271)
      (B : ℕ) (hB0 : 2*(1 <<< (2*i+1)) < B) (hB1 : B ≤ 3*(1 <<< (2*i+1))) :
      ∃ p r : ℕ, p.Prime ∧ r.Prime ∧ 11 < p ∧ 2*r+1 = 3*p ∧ 3*p ≤ B ∧ B < 4*p := by
    let rows : List (Certificate × Certificate) := [
      ((667949, 507, 3, 5), (857889, 507, 7, 5)),
      ((657249, 509, 5, 17), (839199, 509, 5, 7)),
      ((2623479, 509, 5, 13), (213096, 513, 11, 5)),
      ((657765, 513, 7, 7), (854945, 513, 3, 11)),
      ((169946, 517, 3, 5), (13115, 521, 3, 7)),
      ((661979, 517, 3, 13), (3386670, 515, 11, 11)),
      ((170540, 521, 3, 7), (3460871, 517, 3, 5)),
      ((663089, 521, 3, 11), (839285, 521, 3, 7))]
    have hlen : rows.length = 8 := rfl
    exact verifyBlock_sound 264 rows (by decide +kernel) i lo (by rw [hlen]; omega) B hB0 hB1


  have certify_272_279 (i : ℕ) (lo : 272 ≤ i) (hi : i ≤ 279)
      (B : ℕ) (hB0 : 2*(1 <<< (2*i+1)) < B) (hB1 : B ≤ 3*(1 <<< (2*i+1))) :
      ∃ p r : ℕ, p.Prime ∧ r.Prime ∧ 11 < p ∧ 2*r+1 = 3*p ∧ 3*p ≤ B ∧ B < 4*p := by
    let rows : List (Certificate × Certificate) := [
      ((172776, 525, 17, 5), (846170, 523, 3, 29)),
      ((681461, 525, 3, 5), (3371606, 523, 3, 11)),
      ((657425, 527, 3, 7), (3369881, 525, 3, 5)),
      ((663705, 529, 11, 11), (868019, 529, 3, 7)),
      ((166514, 533, 3, 11), (873414, 531, 7, 5)),
      ((164339, 535, 3, 5), (846186, 533, 13, 5)),
      ((169935, 537, 7, 7), (866271, 535, 5, 11)),
      ((167049, 539, 7, 5), (857201, 537, 3, 5))]
    have hlen : rows.length = 8 := rfl
    exact verifyBlock_sound 272 rows (by decide +kernel) i lo (by rw [hlen]; omega) B hB0 hB1


  have certify_280_287 (i : ℕ) (lo : 280 ≤ i) (hi : i ≤ 287)
      (B : ℕ) (hB0 : 2*(1 <<< (2*i+1)) < B) (hB1 : B ≤ 3*(1 <<< (2*i+1))) :
      ∃ p r : ℕ, p.Prime ∧ r.Prime ∧ 11 < p ∧ 2*r+1 = 3*p ∧ 3*p ≤ B ∧ B < 4*p := by
    let rows : List (Certificate × Certificate) := [
      ((664775, 539, 3, 7), (3437651, 537, 3, 5)),
      ((670050, 541, 11, 11), (3389814, 539, 7, 5)),
      ((2625810, 541, 7, 7), (840459, 543, 7, 5)),
      ((165074, 547, 3, 5), (214494, 547, 23, 5)),
      ((169620, 549, 7, 7), (3388215, 545, 11, 43)),
      ((165726, 551, 5, 13), (853226, 549, 3, 5)),
      ((170696, 553, 3, 5), (3366650, 549, 3, 13)),
      ((164471, 555, 3, 11), (868101, 553, 17, 5))]
    have hlen : rows.length = 8 := rfl
    exact verifyBlock_sound 280 rows (by decide +kernel) i lo (by rw [hlen]; omega) B hB0 hB1


  have certify_288_295 (i : ℕ) (lo : 288 ≤ i) (hi : i ≤ 295)
      (B : ℕ) (hB0 : 2*(1 <<< (2*i+1)) < B) (hB1 : B ≤ 3*(1 <<< (2*i+1))) :
      ∃ p r : ℕ, p.Prime ∧ r.Prime ∧ 11 < p ∧ 2*r+1 = 3*p ∧ 3*p ≤ B ∧ B < 4*p := by
    let rows : List (Certificate × Certificate) := [
      ((677331, 555, 5, 13), (3398354, 553, 3, 7)),
      ((664566, 557, 11, 5), (3379751, 555, 3, 11)),
      ((10901, 565, 3, 5), (867029, 559, 3, 5)),
      ((2664686, 559, 3, 11), (857654, 561, 3, 11)),
      ((2636085, 561, 7, 11), (851549, 563, 3, 5)),
      ((661166, 565, 3, 5), (215795, 567, 3, 11)),
      ((2724491, 565, 3, 5), (3401669, 565, 3, 7)),
      ((677786, 569, 3, 5), (3369681, 567, 5, 13))]
    have hlen : rows.length = 8 := rfl
    exact verifyBlock_sound 288 rows (by decide +kernel) i lo (by rw [hlen]; omega) B hB0 hB1


  have certify_296_303 (i : ℕ) (lo : 296 ≤ i) (hi : i ≤ 303)
      (B : ℕ) (hB0 : 2*(1 <<< (2*i+1)) < B) (hB1 : B ≤ 3*(1 <<< (2*i+1))) :
      ∃ p r : ℕ, p.Prime ∧ r.Prime ∧ 11 < p ∧ 2*r+1 = 3*p ∧ 3*p ≤ B ∧ B < 4*p := by
    let rows : List (Certificate × Certificate) := [
      ((2633219, 569, 3, 11), (871214, 571, 3, 5)),
      ((2665049, 571, 3, 5), (217124, 575, 3, 5)),
      ((660350, 575, 3, 11), (842535, 575, 7, 11)),
      ((657755, 577, 3, 13), (211796, 579, 3, 11)),
      ((657155, 579, 3, 7), (214421, 581, 3, 5)),
      ((671775, 581, 7, 7), (854126, 581, 3, 5)),
      ((2664939, 581, 5, 7), (839846, 583, 3, 11)),
      ((172430, 587, 3, 7), (850059, 585, 5, 11))]
    have hlen : rows.length = 8 := rfl
    exact verifyBlock_sound 296 rows (by decide +kernel) i lo (by rw [hlen]; omega) B hB0 hB1


  have certify_304_311 (i : ℕ) (lo : 304 ≤ i) (hi : i ≤ 311)
      (B : ℕ) (hB0 : 2*(1 <<< (2*i+1)) < B) (hB1 : B ≤ 3*(1 <<< (2*i+1))) :
      ∃ p r : ℕ, p.Prime ∧ r.Prime ∧ 11 < p ∧ 2*r+1 = 3*p ∧ 3*p ≤ B ∧ B < 4*p := by
    let rows : List (Certificate × Certificate) := [
      ((2675519, 585, 3, 17), (3377049, 585, 5, 17)),
      ((2699094, 587, 7, 5), (3395699, 587, 3, 5)),
      ((2628321, 589, 11, 5), (3424379, 589, 3, 11)),
      ((169895, 595, 3, 7), (847046, 593, 3, 5)),
      ((663945, 595, 7, 17), (843129, 595, 11, 5)),
      ((2708645, 595, 3, 13), (211166, 599, 3, 7)),
      ((659121, 599, 5, 31), (860859, 599, 7, 5)),
      ((173571, 603, 5, 13), (215235, 603, 17, 17))]
    have hlen : rows.length = 8 := rfl
    exact verifyBlock_sound 304 rows (by decide +kernel) i lo (by rw [hlen]; omega) B hB0 hB1


  have certify_312_319 (i : ℕ) (lo : 312 ≤ i) (hi : i ≤ 319)
      (B : ℕ) (hB0 : 2*(1 <<< (2*i+1)) < B) (hB1 : B ≤ 3*(1 <<< (2*i+1))) :
      ∃ p r : ℕ, p.Prime ∧ r.Prime ∧ 11 < p ∧ 2*r+1 = 3*p ∧ 3*p ≤ B ∧ B < 4*p := by
    let rows : List (Certificate × Certificate) := [
      ((2632901, 601, 3, 5), (3398621, 601, 3, 5)),
      ((167139, 607, 19, 5), (853214, 605, 3, 11)),
      ((669065, 607, 3, 7), (3408146, 605, 3, 5)),
      ((666809, 609, 3, 7), (844185, 609, 17, 17)),
      ((167991, 613, 7, 5), (215841, 613, 11, 5)),
      ((171551, 615, 3, 7), (216495, 615, 11, 11)),
      ((2636706, 613, 7, 5), (3374241, 613, 11, 5)),
      ((678839, 617, 3, 19), (3389430, 615, 13, 7))]
    have hlen : rows.length = 8 := rfl
    exact verifyBlock_sound 312 rows (by decide +kernel) i lo (by rw [hlen]; omega) B hB0 hB1


  have certify_320_327 (i : ℕ) (lo : 320 ≤ i) (hi : i ≤ 327)
      (B : ℕ) (hB0 : 2*(1 <<< (2*i+1)) < B) (hB1 : B ≤ 3*(1 <<< (2*i+1))) :
      ∃ p r : ℕ, p.Prime ∧ r.Prime ∧ 11 < p ∧ 2*r+1 = 3*p ∧ 3*p ≤ B ∧ B < 4*p := by
    let rows : List (Certificate × Certificate) := [
      ((165414, 621, 5, 11), (855569, 619, 3, 5)),
      ((2649026, 619, 3, 11), (3395675, 619, 3, 13)),
      ((659915, 623, 3, 7), (217614, 625, 5, 7)),
      ((2626541, 623, 3, 11), (3414941, 623, 3, 13)),
      ((10280, 633, 3, 13), (859511, 627, 3, 7)),
      ((679274, 629, 3, 11), (13484091, 625, 7, 5)),
      ((674301, 631, 5, 7), (842745, 631, 11, 7)),
      ((2647730, 631, 3, 7), (217034, 635, 3, 5))]
    have hlen : rows.length = 8 := rfl
    exact verifyBlock_sound 320 rows (by decide +kernel) i lo (by rw [hlen]; omega) B hB0 hB1


  have certify_328_335 (i : ℕ) (lo : 328 ≤ i) (hi : i ≤ 335)
      (B : ℕ) (hB0 : 2*(1 <<< (2*i+1)) < B) (hB1 : B ≤ 3*(1 <<< (2*i+1))) :
      ∃ p r : ℕ, p.Prime ∧ r.Prime ∧ 11 < p ∧ 2*r+1 = 3*p ∧ 3*p ≤ B ∧ B < 4*p := by
    let rows : List (Certificate × Certificate) := [
      ((679509, 635, 11, 5), (3396686, 633, 3, 5)),
      ((166680, 639, 7, 7), (840414, 637, 5, 7)),
      ((2668359, 637, 5, 7), (3397445, 637, 3, 13)),
      ((679659, 641, 5, 17), (3420066, 639, 5, 23)),
      ((165524, 645, 3, 7), (212726, 645, 3, 5)),
      ((167031, 647, 5, 7), (3413889, 643, 11, 5)),
      ((2631534, 645, 5, 7), (860909, 647, 3, 5)),
      ((672390, 649, 7, 7), (13581, 655, 5, 7))]
    have hlen : rows.length = 8 := rfl
    exact verifyBlock_sound 328 rows (by decide +kernel) i lo (by rw [hlen]; omega) B hB0 hB1


  have certify_336_343 (i : ℕ) (lo : 336 ≤ i) (hi : i ≤ 343)
      (B : ℕ) (hB0 : 2*(1 <<< (2*i+1)) < B) (hB1 : B ≤ 3*(1 <<< (2*i+1))) :
      ∃ p r : ℕ, p.Prime ∧ r.Prime ∧ 11 < p ∧ 2*r+1 = 3*p ∧ 3*p ≤ B ∧ B < 4*p := by
    let rows : List (Certificate × Certificate) := [
      ((171060, 653, 7, 11), (3357509, 649, 3, 7)),
      ((656955, 653, 11, 31), (854606, 653, 3, 5)),
      ((2685390, 653, 7, 11), (857234, 655, 3, 5)),
      ((665945, 657, 3, 11), (842321, 657, 3, 5)),
      ((2757549, 657, 5, 11), (3362099, 657, 3, 17)),
      ((164345, 663, 3, 11), (3359885, 659, 3, 7)),
      ((671234, 663, 3, 5), (3362654, 661, 3, 7)),
      ((693419, 665, 3, 7), (3437949, 663, 7, 5))]
    have hlen : rows.length = 8 := rfl
    exact verifyBlock_sound 336 rows (by decide +kernel) i lo (by rw [hlen]; omega) B hB0 hB1


  have certify_344_351 (i : ℕ) (lo : 344 ≤ i) (hi : i ≤ 351)
      (B : ℕ) (hB0 : 2*(1 <<< (2*i+1)) < B) (hB1 : B ≤ 3*(1 <<< (2*i+1))) :
      ∃ p r : ℕ, p.Prime ∧ r.Prime ∧ 11 < p ∧ 2*r+1 = 3*p ∧ 3*p ≤ B ∧ B < 4*p := by
    let rows : List (Certificate × Certificate) := [
      ((170904, 669, 5, 19), (862715, 667, 3, 19)),
      ((173130, 671, 7, 7), (209810, 671, 3, 7)),
      ((2700926, 669, 3, 5), (3388626, 669, 7, 5)),
      ((10481, 679, 3, 11), (210759, 675, 7, 5)),
      ((2740659, 673, 5, 7), (853841, 675, 3, 7)),
      ((695666, 677, 3, 5), (855911, 677, 3, 5)),
      ((690209, 679, 3, 5), (212166, 681, 7, 5)),
      ((2690549, 679, 3, 5), (218124, 683, 11, 5))]
    have hlen : rows.length = 8 := rfl
    exact verifyBlock_sound 344 rows (by decide +kernel) i lo (by rw [hlen]; omega) B hB0 hB1


  have certify_352_359 (i : ℕ) (lo : 352 ≤ i) (hi : i ≤ 359)
      (B : ℕ) (hB0 : 2*(1 <<< (2*i+1)) < B) (hB1 : B ≤ 3*(1 <<< (2*i+1))) :
      ∃ p r : ℕ, p.Prime ∧ r.Prime ∧ 11 < p ∧ 2*r+1 = 3*p ∧ 3*p ≤ B ∧ B < 4*p := by
    let rows : List (Certificate × Certificate) := [
      ((2685461, 681, 3, 5), (212079, 685, 5, 11)),
      ((166490, 687, 3, 7), (3362981, 683, 3, 7)),
      ((167864, 689, 3, 7), (3479345, 685, 3, 11)),
      ((665565, 689, 11, 13), (3411195, 687, 7, 13)),
      ((2663574, 689, 5, 7), (843774, 691, 11, 5)),
      ((681519, 693, 5, 11), (3410606, 691, 3, 11)),
      ((2693606, 693, 3, 5), (3433679, 693, 3, 11)),
      ((690299, 697, 3, 7), (3381881, 695, 3, 7))]
    have hlen : rows.length = 8 := rfl
    exact verifyBlock_sound 352 rows (by decide +kernel) i lo (by rw [hlen]; omega) B hB0 hB1


  have certify_360_367 (i : ℕ) (lo : 360 ≤ i) (hi : i ≤ 367)
      (B : ℕ) (hB0 : 2*(1 <<< (2*i+1)) < B) (hB1 : B ≤ 3*(1 <<< (2*i+1))) :
      ∃ p r : ℕ, p.Prime ∧ r.Prime ∧ 11 < p ∧ 2*r+1 = 3*p ∧ 3*p ≤ B ∧ B < 4*p := by
    let rows : List (Certificate × Certificate) := [
      ((680334, 699, 7, 5), (3356321, 697, 3, 5)),
      ((656745, 701, 13, 11), (217341, 703, 5, 7)),
      ((173910, 705, 19, 7), (213891, 705, 11, 5)),
      ((693051, 705, 11, 5), (3458966, 703, 3, 11)),
      ((166166, 709, 3, 5), (852810, 707, 11, 11)),
      ((10586, 715, 3, 11), (3453531, 707, 5, 7)),
      ((171015, 713, 17, 19), (3358721, 709, 3, 5)),
      ((2637285, 711, 11, 17), (873614, 713, 3, 11))]
    have hlen : rows.length = 8 := rfl
    exact verifyBlock_sound 360 rows (by decide +kernel) i lo (by rw [hlen]; omega) B hB0 hB1


  have certify_368_375 (i : ℕ) (lo : 368 ≤ i) (hi : i ≤ 375)
      (B : ℕ) (hB0 : 2*(1 <<< (2*i+1)) < B) (hB1 : B ≤ 3*(1 <<< (2*i+1))) :
      ∃ p r : ℕ, p.Prime ∧ r.Prime ∧ 11 < p ∧ 2*r+1 = 3*p ∧ 3*p ≤ B ∧ B < 4*p := by
    let rows : List (Certificate × Certificate) := [
      ((2720849, 713, 3, 11), (869430, 715, 7, 11)),
      ((663246, 717, 7, 5), (3421941, 715, 5, 7)),
      ((675890, 719, 3, 11), (13419, 725, 5, 11)),
      ((694905, 721, 11, 7), (3359810, 719, 3, 7)),
      ((2635001, 721, 3, 5), (3366090, 721, 11, 17)),
      ((170061, 727, 5, 11), (3389411, 723, 3, 11)),
      ((2691599, 725, 3, 11), (3363359, 725, 3, 7)),
      ((697991, 729, 3, 5), (3379106, 727, 3, 11))]
    have hlen : rows.length = 8 := rfl
    exact verifyBlock_sound 368 rows (by decide +kernel) i lo (by rw [hlen]; omega) B hB0 hB1


  have certify_376_383 (i : ℕ) (lo : 376 ≤ i) (hi : i ≤ 383)
      (B : ℕ) (hB0 : 2*(1 <<< (2*i+1)) < B) (hB1 : B ≤ 3*(1 <<< (2*i+1))) :
      ∃ p r : ℕ, p.Prime ∧ r.Prime ∧ 11 < p ∧ 2*r+1 = 3*p ∧ 3*p ≤ B ∧ B < 4*p := by
    let rows : List (Certificate × Certificate) := [
      ((656810, 731, 3, 13), (847529, 731, 3, 5)),
      ((10439, 739, 3, 5), (3355794, 731, 7, 5)),
      ((679986, 735, 5, 11), (856085, 735, 3, 11)),
      ((165341, 739, 3, 7), (870401, 737, 3, 5)),
      ((10492766, 735, 3, 11), (872594, 739, 3, 5)),
      ((2687750, 739, 3, 23), (3367535, 739, 3, 11)),
      ((2692014, 741, 5, 7), (213540, 745, 7, 7)),
      ((2675345, 743, 3, 13), (848111, 745, 3, 5))]
    have hlen : rows.length = 8 := rfl
    exact verifyBlock_sound 376 rows (by decide +kernel) i lo (by rw [hlen]; omega) B hB0 hB1


  have certify_384_391 (i : ℕ) (lo : 384 ≤ i) (hi : i ≤ 391)
      (B : ℕ) (hB0 : 2*(1 <<< (2*i+1)) < B) (hB1 : B ≤ 3*(1 <<< (2*i+1))) :
      ∃ p r : ℕ, p.Prime ∧ r.Prime ∧ 11 < p ∧ 2*r+1 = 3*p ∧ 3*p ≤ B ∧ B < 4*p := by
    let rows : List (Certificate × Certificate) := [
      ((164751, 749, 7, 5), (855570, 747, 11, 7)),
      ((696455, 749, 3, 7), (3396581, 747, 3, 11)),
      ((662079, 751, 7, 5), (3455165, 749, 3, 19)),
      ((682590, 753, 13, 11), (843689, 753, 3, 31)),
      ((174681, 757, 11, 5), (3356814, 753, 5, 11)),
      ((655874, 757, 3, 17), (3359759, 755, 3, 5)),
      ((2705034, 757, 5, 11), (857801, 759, 3, 17)),
      ((2721681, 759, 5, 11), (839091, 761, 7, 5))]
    have hlen : rows.length = 8 := rfl
    exact verifyBlock_sound 384 rows (by decide +kernel) i lo (by rw [hlen]; omega) B hB0 hB1


  have certify_392_399 (i : ℕ) (lo : 392 ≤ i) (hi : i ≤ 399)
      (B : ℕ) (hB0 : 2*(1 <<< (2*i+1)) < B) (hB1 : B ≤ 3*(1 <<< (2*i+1))) :
      ∃ p r : ℕ, p.Prime ∧ r.Prime ∧ 11 < p ∧ 2*r+1 = 3*p ∧ 3*p ≤ B ∧ B < 4*p := by
    let rows : List (Certificate × Certificate) := [
      ((2639021, 761, 3, 5), (863469, 763, 7, 5)),
      ((671939, 765, 3, 7), (3362625, 763, 11, 13)),
      ((2775870, 765, 17, 11), (3375806, 765, 3, 5)),
      ((698735, 769, 3, 11), (212039, 771, 3, 5)),
      ((655554, 771, 7, 5), (3371261, 769, 3, 5)),
      ((2720025, 771, 19, 17), (863526, 773, 7, 5)),
      ((2665115, 773, 3, 13), (3424919, 773, 3, 11)),
      ((2629914, 775, 11, 5), (862031, 777, 3, 5))]
    have hlen : rows.length = 8 := rfl
    exact verifyBlock_sound 392 rows (by decide +kernel) i lo (by rw [hlen]; omega) B hB0 hB1


  have certify_400_407 (i : ℕ) (lo : 400 ≤ i) (hi : i ≤ 407)
      (B : ℕ) (hB0 : 2*(1 <<< (2*i+1)) < B) (hB1 : B ≤ 3*(1 <<< (2*i+1))) :
      ∃ p r : ℕ, p.Prime ∧ r.Prime ∧ 11 < p ∧ 2*r+1 = 3*p ∧ 3*p ≤ B ∧ B < 4*p := by
    let rows : List (Certificate × Certificate) := [
      ((2640059, 777, 3, 7), (3448626, 777, 13, 5)),
      ((693509, 781, 3, 7), (857489, 781, 3, 11)),
      ((2724471, 781, 11, 5), (212535, 785, 7, 11)),
      ((172380, 787, 7, 7), (853991, 785, 3, 5)),
      ((689405, 787, 3, 11), (3451694, 785, 3, 11)),
      ((665669, 789, 3, 11), (3464001, 787, 5, 11)),
      ((696459, 791, 7, 5), (3429009, 789, 5, 7)),
      ((2622621, 791, 5, 11), (216359, 795, 3, 5))]
    have hlen : rows.length = 8 := rfl
    exact verifyBlock_sound 400 rows (by decide +kernel) i lo (by rw [hlen]; omega) B hB0 hB1


  have certify_408_415 (i : ℕ) (lo : 408 ≤ i) (hi : i ≤ 415)
      (B : ℕ) (hB0 : 2*(1 <<< (2*i+1)) < B) (hB1 : B ≤ 3*(1 <<< (2*i+1))) :
      ∃ p r : ℕ, p.Prime ∧ r.Prime ∧ 11 < p ∧ 2*r+1 = 3*p ∧ 3*p ≤ B ∧ B < 4*p := by
    let rows : List (Certificate × Certificate) := [
      ((169146, 797, 11, 5), (3363431, 793, 3, 5)),
      ((2775615, 795, 7, 7), (13537715, 793, 3, 11)),
      ((2646071, 797, 3, 5), (212019, 801, 5, 7)),
      ((681461, 801, 3, 5), (3444506, 799, 3, 23)),
      ((2655345, 801, 17, 23), (3471086, 801, 3, 5)),
      ((2636561, 803, 3, 7), (3455841, 803, 5, 7)),
      ((164354, 809, 3, 11), (3375239, 805, 3, 11)),
      ((2705955, 807, 11, 13), (3377829, 807, 17, 5))]
    have hlen : rows.length = 8 := rfl
    exact verifyBlock_sound 408 rows (by decide +kernel) i lo (by rw [hlen]; omega) B hB0 hB1


  have certify_416_423 (i : ℕ) (lo : 416 ≤ i) (hi : i ≤ 423)
      (B : ℕ) (hB0 : 2*(1 <<< (2*i+1)) < B) (hB1 : B ≤ 3*(1 <<< (2*i+1))) :
      ∃ p r : ℕ, p.Prime ∧ r.Prime ∧ 11 < p ∧ 2*r+1 = 3*p ∧ 3*p ≤ B ∧ B < 4*p := by
    let rows : List (Certificate × Certificate) := [
      ((686829, 811, 17, 5), (13601175, 807, 13, 11)),
      ((2682755, 811, 3, 7), (848085, 813, 19, 11)),
      ((2623826, 813, 3, 5), (3368061, 813, 7, 5)),
      ((166040, 819, 3, 11), (842649, 817, 5, 11)),
      ((671895, 819, 13, 11), (3383205, 817, 11, 11)),
      ((170891, 823, 3, 13), (3385599, 819, 11, 5)),
      ((2628381, 821, 11, 5), (3394265, 821, 3, 11)),
      ((2654970, 823, 11, 11), (839351, 825, 3, 5))]
    have hlen : rows.length = 8 := rfl
    exact verifyBlock_sound 416 rows (by decide +kernel) i lo (by rw [hlen]; omega) B hB0 hB1


  have certify_424_431 (i : ℕ) (lo : 424 ≤ i) (hi : i ≤ 431)
      (B : ℕ) (hB0 : 2*(1 <<< (2*i+1)) < B) (hB1 : B ≤ 3*(1 <<< (2*i+1))) :
      ∃ p r : ℕ, p.Prime ∧ r.Prime ∧ 11 < p ∧ 2*r+1 = 3*p ∧ 3*p ≤ B ∧ B < 4*p := by
    let rows : List (Certificate × Certificate) := [
      ((166860, 829, 13, 7), (13623554, 823, 3, 5)),
      ((10505330, 825, 3, 7), (865719, 829, 5, 7)),
      ((675441, 831, 5, 43), (210630, 833, 11, 13)),
      ((2759249, 831, 3, 5), (3385875, 831, 7, 7)),
      ((2659545, 833, 17, 19), (3364074, 833, 5, 11)),
      ((173859, 839, 13, 5), (3425331, 835, 5, 11)),
      ((2726559, 837, 5, 7), (215469, 841, 5, 11)),
      ((669614, 841, 3, 7), (13514171, 837, 3, 5))]
    have hlen : rows.length = 8 := rfl
    exact verifyBlock_sound 424 rows (by decide +kernel) i lo (by rw [hlen]; omega) B hB0 hB1


  have certify_432_439 (i : ℕ) (lo : 432 ≤ i) (hi : i ≤ 439)
      (B : ℕ) (hB0 : 2*(1 <<< (2*i+1)) < B) (hB1 : B ≤ 3*(1 <<< (2*i+1))) :
      ∃ p r : ℕ, p.Prime ∧ r.Prime ∧ 11 < p ∧ 2*r+1 = 3*p ∧ 3*p ≤ B ∧ B < 4*p := by
    let rows : List (Certificate × Certificate) := [
      ((665034, 843, 13, 5), (216591, 845, 11, 5)),
      ((2701845, 843, 13, 11), (210155, 847, 3, 7)),
      ((10521371, 843, 3, 11), (215450, 849, 3, 11)),
      ((2637594, 847, 11, 5), (3428055, 847, 17, 7)),
      ((2647535, 849, 3, 7), (3363110, 849, 3, 7)),
      ((2770290, 851, 13, 11), (3407765, 851, 3, 7)),
      ((2709261, 853, 7, 5), (3359090, 853, 3, 13)),
      ((685950, 857, 7, 7), (214854, 859, 23, 5))]
    have hlen : rows.length = 8 := rfl
    exact verifyBlock_sound 432 rows (by decide +kernel) i lo (by rw [hlen]; omega) B hB0 hB1


  have certify_440_447 (i : ℕ) (lo : 440 ≤ i) (hi : i ≤ 447)
      (B : ℕ) (hB0 : 2*(1 <<< (2*i+1)) < B) (hB1 : B ≤ 3*(1 <<< (2*i+1))) :
      ∃ p r : ℕ, p.Prime ∧ r.Prime ∧ 11 < p ∧ 2*r+1 = 3*p ∧ 3*p ≤ B ∧ B < 4*p := by
    let rows : List (Certificate × Certificate) := [
      ((2635115, 857, 3, 13), (842369, 859, 3, 5)),
      ((685419, 861, 5, 11), (214484, 863, 3, 5)),
      ((658509, 863, 11, 5), (3370895, 861, 3, 7)),
      ((679325, 865, 3, 11), (3404454, 863, 19, 5)),
      ((656114, 867, 3, 5), (862451, 867, 3, 7)),
      ((2627046, 867, 5, 7), (860195, 869, 3, 11)),
      ((665355, 871, 7, 7), (3417329, 869, 3, 7)),
      ((168504, 875, 11, 5), (3489554, 871, 3, 5))]
    have hlen : rows.length = 8 := rfl
    exact verifyBlock_sound 440 rows (by decide +kernel) i lo (by rw [hlen]; omega) B hB0 hB1


  have certify_448_455 (i : ℕ) (lo : 448 ≤ i) (hi : i ≤ 455)
      (B : ℕ) (hB0 : 2*(1 <<< (2*i+1)) < B) (hB1 : B ≤ 3*(1 <<< (2*i+1))) :
      ∃ p r : ℕ, p.Prime ∧ r.Prime ∧ 11 < p ∧ 2*r+1 = 3*p ∧ 3*p ≤ B ∧ B < 4*p := by
    let rows : List (Certificate × Certificate) := [
      ((682094, 875, 3, 5), (3460649, 873, 3, 7)),
      ((10762955, 873, 3, 11), (3447374, 875, 3, 5)),
      ((174606, 881, 13, 5), (3441434, 877, 3, 13)),
      ((168276, 883, 5, 13), (862439, 881, 3, 7)),
      ((172239, 885, 5, 11), (871986, 883, 5, 11)),
      ((10550999, 881, 3, 7), (863589, 885, 5, 11)),
      ((10501370, 883, 3, 7), (214994, 889, 3, 37)),
      ((2671611, 887, 5, 11), (869174, 889, 3, 7))]
    have hlen : rows.length = 8 := rfl
    exact verifyBlock_sound 448 rows (by decide +kernel) i lo (by rw [hlen]; omega) B hB0 hB1


  have certify_456_463 (i : ℕ) (lo : 456 ≤ i) (hi : i ≤ 463)
      (B : ℕ) (hB0 : 2*(1 <<< (2*i+1)) < B) (hB1 : B ≤ 3*(1 <<< (2*i+1))) :
      ∃ p r : ℕ, p.Prime ∧ r.Prime ∧ 11 < p ∧ 2*r+1 = 3*p ∧ 3*p ≤ B ∧ B < 4*p := by
    let rows : List (Certificate × Certificate) := [
      ((2674989, 889, 5, 11), (3378879, 889, 5, 11)),
      ((698654, 893, 3, 19), (3459369, 891, 7, 5)),
      ((677649, 895, 67, 5), (3363246, 893, 13, 5)),
      ((10513539, 893, 5, 11), (861270, 897, 7, 11)),
      ((2639585, 897, 3, 11), (13628085, 895, 7, 11)),
      ((10561635, 897, 11, 17), (3356295, 899, 11, 17)),
      ((670551, 903, 5, 17), (13466619, 899, 13, 5)),
      ((671466, 905, 11, 5), (851225, 905, 3, 7))]
    have hlen : rows.length = 8 := rfl
    exact verifyBlock_sound 456 rows (by decide +kernel) i lo (by rw [hlen]; omega) B hB0 hB1


  have certify_464_471 (i : ℕ) (lo : 464 ≤ i) (hi : i ≤ 471)
      (B : ℕ) (hB0 : 2*(1 <<< (2*i+1)) < B) (hB1 : B ≤ 3*(1 <<< (2*i+1))) :
      ∃ p r : ℕ, p.Prime ∧ r.Prime ∧ 11 < p ∧ 2*r+1 = 3*p ∧ 3*p ≤ B ∧ B < 4*p := by
    let rows : List (Certificate × Certificate) := [
      ((171866, 909, 3, 5), (3416039, 905, 3, 7)),
      ((10559130, 905, 7, 11), (13589694, 905, 5, 7)),
      ((662981, 911, 3, 7), (852786, 911, 5, 7)),
      ((2752475, 911, 3, 13), (3416015, 911, 3, 11)),
      ((2631671, 913, 3, 5), (846834, 915, 13, 5)),
      ((683226, 917, 13, 5), (3485334, 915, 11, 5)),
      ((2652551, 917, 3, 5), (868619, 919, 3, 5)),
      ((688935, 921, 11, 7), (210249, 923, 11, 5))]
    have hlen : rows.length = 8 := rfl
    exact verifyBlock_sound 464 rows (by decide +kernel) i lo (by rw [hlen]; omega) B hB0 hB1


  have certify_472_479 (i : ℕ) (lo : 472 ≤ i) (hi : i ≤ 479)
      (B : ℕ) (hB0 : 2*(1 <<< (2*i+1)) < B) (hB1 : B ≤ 3*(1 <<< (2*i+1))) :
      ∃ p r : ℕ, p.Prime ∧ r.Prime ∧ 11 < p ∧ 2*r+1 = 3*p ∧ 3*p ≤ B ∧ B < 4*p := by
    let rows : List (Certificate × Certificate) := [
      ((2687030, 921, 3, 7), (3456830, 921, 3, 17)),
      ((2645081, 923, 3, 11), (3370641, 923, 5, 11)),
      ((688445, 927, 3, 7), (13534626, 923, 5, 17)),
      ((2630085, 927, 7, 7), (3379530, 927, 13, 17)),
      ((10514265, 927, 11, 11), (3424166, 929, 3, 5)),
      ((165339, 935, 7, 5), (3367359, 931, 7, 5)),
      ((661659, 935, 17, 5), (13611666, 931, 5, 7)),
      ((663299, 937, 3, 19), (3463586, 935, 3, 13))]
    have hlen : rows.length = 8 := rfl
    exact verifyBlock_sound 472 rows (by decide +kernel) i lo (by rw [hlen]; omega) B hB0 hB1


  have certify_480_487 (i : ℕ) (lo : 480 ≤ i) (hi : i ≤ 487)
      (B : ℕ) (hB0 : 2*(1 <<< (2*i+1)) < B) (hB1 : B ≤ 3*(1 <<< (2*i+1))) :
      ∃ p r : ℕ, p.Prime ∧ r.Prime ∧ 11 < p ∧ 2*r+1 = 3*p ∧ 3*p ≤ B ∧ B < 4*p := by
    let rows : List (Certificate × Certificate) := [
      ((662930, 939, 3, 7), (3363705, 937, 7, 13)),
      ((2643185, 939, 3, 11), (3405734, 939, 3, 5)),
      ((688241, 943, 3, 7), (13685289, 939, 23, 5)),
      ((10536534, 941, 5, 17), (863526, 945, 11, 5)),
      ((698291, 947, 3, 7), (211521, 949, 7, 5)),
      ((167789, 951, 3, 5), (3419274, 947, 11, 5)),
      ((2685285, 949, 11, 7), (13477989, 947, 13, 5)),
      ((171831, 955, 5, 13), (3395630, 951, 3, 11))]
    have hlen : rows.length = 8 := rfl
    exact verifyBlock_sound 480 rows (by decide +kernel) i lo (by rw [hlen]; omega) B hB0 hB1


  have certify_488_495 (i : ℕ) (lo : 488 ≤ i) (hi : i ≤ 495)
      (B : ℕ) (hB0 : 2*(1 <<< (2*i+1)) < B) (hB1 : B ≤ 3*(1 <<< (2*i+1))) :
      ∃ p r : ℕ, p.Prime ∧ r.Prime ∧ 11 < p ∧ 2*r+1 = 3*p ∧ 3*p ≤ B ∧ B < 4*p := by
    let rows : List (Certificate × Certificate) := [
      ((678506, 955, 3, 11), (3391595, 953, 3, 7)),
      ((172820, 959, 3, 7), (3440634, 955, 13, 5)),
      ((2706419, 957, 3, 7), (3469361, 957, 3, 5)),
      ((10566321, 957, 7, 5), (13489451, 957, 3, 5)),
      ((668810, 963, 3, 7), (3361206, 961, 7, 5)),
      ((2787099, 963, 13, 5), (860910, 965, 7, 13)),
      ((10549566, 963, 5, 11), (3393545, 965, 3, 11)),
      ((662741, 969, 3, 5), (3466235, 967, 3, 11))]
    have hlen : rows.length = 8 := rfl
    exact verifyBlock_sound 488 rows (by decide +kernel) i lo (by rw [hlen]; omega) B hB0 hB1


  have certify_496_503 (i : ℕ) (lo : 496 ≤ i) (hi : i ≤ 503)
      (B : ℕ) (hB0 : 2*(1 <<< (2*i+1)) < B) (hB1 : B ≤ 3*(1 <<< (2*i+1))) :
      ∃ p r : ℕ, p.Prime ∧ r.Prime ∧ 11 < p ∧ 2*r+1 = 3*p ∧ 3*p ≤ B ∧ B < 4*p := by
    let rows : List (Certificate × Certificate) := [
      ((2733005, 969, 3, 7), (209751, 973, 13, 5)),
      ((662529, 973, 5, 11), (860511, 973, 17, 5)),
      ((664709, 975, 3, 5), (864854, 975, 3, 5)),
      ((2625770, 975, 3, 11), (3493706, 975, 3, 13)),
      ((2635709, 977, 3, 7), (3421965, 977, 7, 11)),
      ((690489, 981, 5, 7), (3471569, 979, 3, 5)),
      ((2675486, 981, 3, 5), (851310, 983, 13, 19)),
      ((655874, 985, 3, 11), (3383979, 983, 11, 5))]
    have hlen : rows.length = 8 := rfl
    exact verifyBlock_sound 496 rows (by decide +kernel) i lo (by rw [hlen]; omega) B hB0 hB1


  have certify_504_511 (i : ℕ) (lo : 504 ≤ i) (hi : i ≤ 511)
      (B : ℕ) (hB0 : 2*(1 <<< (2*i+1)) < B) (hB1 : B ≤ 3*(1 <<< (2*i+1))) :
      ∃ p r : ℕ, p.Prime ∧ r.Prime ∧ 11 < p ∧ 2*r+1 = 3*p ∧ 3*p ≤ B ∧ B < 4*p := by
    let rows : List (Certificate × Certificate) := [
      ((10529379, 983, 13, 5), (3407826, 985, 7, 5)),
      ((677369, 989, 3, 13), (210015, 991, 17, 7)),
      ((659699, 991, 3, 5), (3440330, 989, 3, 11)),
      ((10493166, 989, 13, 5), (3376595, 991, 3, 7)),
      ((10518230, 991, 3, 17), (852725, 995, 3, 7)),
      ((2762969, 995, 3, 5), (3403299, 995, 13, 5)),
      ((2699294, 997, 3, 29), (13507094, 995, 3, 5)),
      ((2726406, 999, 5, 19), (864365, 1001, 3, 11))]
    have hlen : rows.length = 8 := rfl
    exact verifyBlock_sound 504 rows (by decide +kernel) i lo (by rw [hlen]; omega) B hB0 hB1

  by_cases h : i ≤ 263
  · exact certify_256_263 i (by omega) h B hB0 hB1
  by_cases h : i ≤ 271
  · exact certify_264_271 i (by omega) h B hB0 hB1
  by_cases h : i ≤ 279
  · exact certify_272_279 i (by omega) h B hB0 hB1
  by_cases h : i ≤ 287
  · exact certify_280_287 i (by omega) h B hB0 hB1
  by_cases h : i ≤ 295
  · exact certify_288_295 i (by omega) h B hB0 hB1
  by_cases h : i ≤ 303
  · exact certify_296_303 i (by omega) h B hB0 hB1
  by_cases h : i ≤ 311
  · exact certify_304_311 i (by omega) h B hB0 hB1
  by_cases h : i ≤ 319
  · exact certify_312_319 i (by omega) h B hB0 hB1
  by_cases h : i ≤ 327
  · exact certify_320_327 i (by omega) h B hB0 hB1
  by_cases h : i ≤ 335
  · exact certify_328_335 i (by omega) h B hB0 hB1
  by_cases h : i ≤ 343
  · exact certify_336_343 i (by omega) h B hB0 hB1
  by_cases h : i ≤ 351
  · exact certify_344_351 i (by omega) h B hB0 hB1
  by_cases h : i ≤ 359
  · exact certify_352_359 i (by omega) h B hB0 hB1
  by_cases h : i ≤ 367
  · exact certify_360_367 i (by omega) h B hB0 hB1
  by_cases h : i ≤ 375
  · exact certify_368_375 i (by omega) h B hB0 hB1
  by_cases h : i ≤ 383
  · exact certify_376_383 i (by omega) h B hB0 hB1
  by_cases h : i ≤ 391
  · exact certify_384_391 i (by omega) h B hB0 hB1
  by_cases h : i ≤ 399
  · exact certify_392_399 i (by omega) h B hB0 hB1
  by_cases h : i ≤ 407
  · exact certify_400_407 i (by omega) h B hB0 hB1
  by_cases h : i ≤ 415
  · exact certify_408_415 i (by omega) h B hB0 hB1
  by_cases h : i ≤ 423
  · exact certify_416_423 i (by omega) h B hB0 hB1
  by_cases h : i ≤ 431
  · exact certify_424_431 i (by omega) h B hB0 hB1
  by_cases h : i ≤ 439
  · exact certify_432_439 i (by omega) h B hB0 hB1
  by_cases h : i ≤ 447
  · exact certify_440_447 i (by omega) h B hB0 hB1
  by_cases h : i ≤ 455
  · exact certify_448_455 i (by omega) h B hB0 hB1
  by_cases h : i ≤ 463
  · exact certify_456_463 i (by omega) h B hB0 hB1
  by_cases h : i ≤ 471
  · exact certify_464_471 i (by omega) h B hB0 hB1
  by_cases h : i ≤ 479
  · exact certify_472_479 i (by omega) h B hB0 hB1
  by_cases h : i ≤ 487
  · exact certify_480_487 i (by omega) h B hB0 hB1
  by_cases h : i ≤ 495
  · exact certify_488_495 i (by omega) h B hB0 hB1
  by_cases h : i ≤ 503
  · exact certify_496_503 i (by omega) h B hB0 hB1
  exact certify_504_511 i (by omega) hi B hB0 hB1

/-- The highest remaining dyadic layer is empty. -/
def H1 : Prop :=
  ∀ e B : ℕ, 1024 < e → Odd e → B ≤ 3*2^e →
  let q := 2^e
  2*q+1 ≤ B → B < 4*q →
  ¬ (2*q-1).Prime → ¬ (2*q+1).Prime →
  (∀ p, 3 < p → 2*p < B → B < 3*p → p.Prime →
    ¬ (2*p-1).Prime ∧ ¬ (2*p+1).Prime) →
  (∀ p r : ℕ, 11 < p → p.Prime → 2*r+1 = 3*p →
    3*p ≤ B → B < 4*p → ¬ r.Prime) →
  ∀ R : Finset ℕ, (∀ d ∈ R, 2 ≤ d ∧ d ≤ B ∧ ¬ q ∣ d) →
  2*q-1 ∈ R → 2*q+1 ∈ R → B ∈ R →
  (∀ a ∈ R, ∀ b ∈ R, ∀ x, a ≤ x → x < b → x ∈ R ∨ x+1 ∈ R) →
  (∀ d ∈ R, ¬ 2^(e-1) ∣ d) →
  let L := R.lcm id
  (∑ d ∈ R, L/d) ≠ L

/-- The highest remaining dyadic layer has at least two denominators. -/
def H2 : Prop :=
  ∀ e B : ℕ, 1024 < e → Odd e → B ≤ 3*2^e →
  let q := 2^e
  2*q+1 ≤ B → B < 4*q →
  ¬ (2*q-1).Prime → ¬ (2*q+1).Prime →
  (∀ p, 3 < p → 2*p < B → B < 3*p → p.Prime →
    ¬ (2*p-1).Prime ∧ ¬ (2*p+1).Prime) →
  (∀ p r : ℕ, 11 < p → p.Prime → 2*r+1 = 3*p →
    3*p ≤ B → B < 4*p → ¬ r.Prime) →
  ∀ R : Finset ℕ, (∀ d ∈ R, 2 ≤ d ∧ d ≤ B ∧ ¬ q ∣ d) →
  2*q-1 ∈ R → 2*q+1 ∈ R → B ∈ R →
  (∀ a ∈ R, ∀ b ∈ R, ∀ x, a ≤ x → x < b → x ∈ R ∨ x+1 ∈ R) →
  (∃ a ∈ R, ∃ b ∈ R, a ≠ b ∧ 2^(e-1) ∣ a ∧ 2^(e-1) ∣ b) →
  let L := R.lcm id
  (∑ d ∈ R, L/d) ≠ L

theorem main : H1 → H2 → OMA.R_Erdos287_erdos_287_R1_H2_R1_H1_R1_H2_R1.H1 := by
  intro noLayer twoLayer e B he hpar hcutB
  dsimp only
  intro hBlo hBhi hminus hplus hnopairs R hR hlo hhi hBR hgap hsum
  let q : ℕ := 2^e
  have hpos : ∀ d ∈ R, 0 < d := fun d hd => by have := (hR d hd).1; omega
  have hcap : ∀ d ∈ R, ¬ q ∣ d := fun d hd => (hR d hd).2.2
  have hmax : ∀ d ∈ R, d ≤ B := fun d hd => (hR d hd).2.1
  let T := R
  have hTpos : ∀ d ∈ T, 0 < d := hpos
  have hTmax : ∀ d ∈ T, d ≤ B := hmax
  have hTmem : B ∈ T := hBR
  have hTsum : ∑ d ∈ T, 1/(d:ℝ) = 1 := unit_sum R hpos hsum
  obtain ⟨A,hAT,hmin⟩ := Finset.exists_min_image T id ⟨B,hTmem⟩
  have hAB : 2*A ≤ B+1 := minimum_bound T hmin hTmax hTpos hTsum
  have newPrimeGap (p r : ℕ) (hp11 : 11 < p) (hp : p.Prime)
      (hrel : 2*r+1 = 3*p) (hlow : 3*p ≤ B) (hhigh : B < 4*p) : ¬ r.Prime := by
    intro hr
    exact gap_pair_obstruction T hp hr hp11 hrel hAT hTmem (by omega)
      hlow hhigh hTpos hTmax hgap hTsum
  obtain ⟨i,hi⟩ := hpar
  have hidx : e = 2*i+1 := by omega
  have hpar₀ : Odd e := ⟨i,hi⟩
  by_cases hcert : e ≤ 1024
  · obtain ⟨p,r,hp,hr,hp11,hrel,hlo,hhi⟩ := certified_window i
      (by omega : 256 ≤ i) (by omega : i ≤ 511) B
        (by simpa only [Nat.shiftLeft_eq, one_mul, ← hidx] using (show 2*q < B by omega))
        (by simpa only [Nat.shiftLeft_eq, one_mul, ← hidx] using hcutB)
    exact newPrimeGap p r hp11 hp hrel hlo hhi hr
  let v : ℕ := 2^(e-1)
  by_cases hempty : ∀ d ∈ R, ¬ v ∣ d
  · exact noLayer e B (by omega) hpar₀ hcutB hBlo hBhi hminus hplus hnopairs newPrimeGap R hR hlo hhi hBR hgap hempty hsum
  have hsome : ∃ d ∈ R, v ∣ d := by
    by_contra! h
    exact hempty h
  obtain ⟨d,hd,hvd⟩ := hsome
  have hvL : v ∣ R.lcm id := hvd.trans (dvd_lcm hd)
  have hvEven : Even v := even_iff_two_dvd.mpr (dvd_pow_self 2 (by omega))
  have hsucc : e-1+1 = e := by omega
  have hsumEven : Even (∑ d ∈ R, R.lcm id/d) := by
    rw [hsum]
    exact even_iff_two_dvd.mpr (hvEven.two_dvd.trans hvL)
  have hcap' : ∀ d ∈ R, ¬ 2^(e-1+1) ∣ d := by
    rw [hsucc]
    exact hcap
  have htwo := (highLayer_empty_or_two R (e-1) hpos hcap' hsumEven).resolve_left hempty
  exact twoLayer e B (by omega) hpar₀ hcutB hBlo hBhi hminus hplus hnopairs newPrimeGap R hR hlo hhi hBR hgap htwo hsum


end OMA.R_Erdos287_erdos_287_R1_H2_R1_H1_R1_H2_R1_H1_R1
