import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H3_R3

-- Step Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H1.R1.H3.R3.H1: hypothesis H1 of reduction Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H1.R1.H3.R3
-- Credit: @heftystepon123-bit

open scoped BigOperators
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1

private structure q12 where
  c : ℕ
  num : ℕ
  den : ℕ
  M : ℕ
  ms : List ℕ

private def q18 : ℕ → ℕ → ℕ
  | 0, n => n
  | k + 1, n =>
    if n % 2 == 0 then q18 k (n / 2)
    else if n % 3 == 0 then q18 k (n / 3)
    else n

private lemma q15 : ∀ k n : ℕ, q18 k n ∣ n
  | 0, _ => dvd_rfl
  | k + 1, n => by
    unfold q18
    split_ifs with h2 h3
    · have hd : 2 ∣ n := Nat.dvd_of_mod_eq_zero (beq_iff_eq.mp h2)
      exact (q15 k (n / 2)).trans (Nat.div_dvd_of_dvd hd)
    · have hd : 3 ∣ n := Nat.dvd_of_mod_eq_zero (beq_iff_eq.mp h3)
      exact (q15 k (n / 3)).trans (Nat.div_dvd_of_dvd hd)
    · exact dvd_rfl

private def q7 : ℕ → ℕ → ℕ → ℕ
  | 0, _, n => n
  | fuel + 1, d, n =>
    if decide (n < d * d) then n
    else if n % d == 0 then d
    else q7 fuel (d + 2) n

private lemma q17 : ∀ fuel d n : ℕ, q7 fuel d n ∣ n
  | 0, _, _ => dvd_rfl
  | fuel + 1, d, n => by
    unfold q7
    split_ifs with h1 h2
    · exact dvd_rfl
    · exact Nat.dvd_of_mod_eq_zero (beq_iff_eq.mp h2)
    · exact q17 fuel (d + 2) n

private lemma q10 : ∀ fuel d n : ℕ, 1 < d → 1 < n → 1 < q7 fuel d n
  | 0, _, _, _, hn => hn
  | fuel + 1, d, n, hd, hn => by
    unfold q7
    split_ifs with h1 h2
    · exact hn
    · exact hd
    · exact q10 fuel (d + 2) n (by omega) hn

private def q11 (n : ℕ) : ℕ :=
  if decide (n < 2) then n
  else if n % 2 == 0 then 2
  else q7 250 3 n

private lemma q24 (n : ℕ) : q11 n ∣ n := by
  unfold q11
  split_ifs with h1 h2
  · exact dvd_rfl
  · exact Nat.dvd_of_mod_eq_zero (beq_iff_eq.mp h2)
  · exact q17 250 3 n

private lemma q16 {n : ℕ} (hn : 1 < n) : 1 < q11 n := by
  unfold q11
  split_ifs with h1 h2
  · exact hn
  · omega
  · exact q10 250 3 n (by omega) hn

private def q26 (n : ℕ) : Bool :=
  decide (n < 2) || decide (q11 n < n)

private lemma q8 {n : ℕ} (h : q26 n = true) : ¬ n.Prime := by
  intro hp
  simp only [q26, Bool.or_eq_true, decide_eq_true_eq] at h
  rcases h with h2 | hm
  · have := hp.two_le; omega
  · have hgt1 : 1 < q11 n := q16 (by have := hp.two_le; omega)
    rcases hp.eq_one_or_self_of_dvd _ (q24 n) with h1 | hself
    · omega
    · omega

private def q33 (f c m : ℕ) : Bool :=
  let x := 2 * m * c
  let p := x - 1
  q26 p || (p == f) || (x % f == 0) ||
  (let s := q18 30 x
   let d := q11 s
   decide (1 < s) && (s % 2 != 0) && (s % 3 != 0) && decide (d < c))

private lemma q21 {f c m p : ℕ} (hbad : q33 f c m = true)
    (hp : p.Prime) (hpf : p ≠ f) (hfd : ¬ f ∣ p + 1)
    (heq : p + 1 = 2 * m * c)
    (hmin : ∀ c' : ℕ, c'.Prime → c' ≠ 2 → c' ∉ ({3} : Finset ℕ) → c' ∣ p + 1 → c ≤ c') :
    False := by
  have hp_eq : p = 2 * m * c - 1 := by omega
  simp only [q33, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, bne_iff_ne, decide_eq_true_eq] at hbad
  rcases hbad with ((hc | hfeq) | hmod) | ⟨⟨⟨hs1, hs2⟩, hs3⟩, hdc⟩
  · rw [← hp_eq] at hc
    exact q8 hc hp
  · rw [← hp_eq] at hfeq
    exact hpf hfeq
  · rw [← heq] at hmod
    exact hfd (Nat.dvd_of_mod_eq_zero hmod)
  · set s := q18 30 (2 * m * c)
    set d := q11 s
    have hd1 : 1 < d := q16 hs1
    set q := Nat.minFac d
    have hqp : q.Prime := Nat.minFac_prime (by omega)
    have hqd : q ∣ d := Nat.minFac_dvd d
    have hqs : q ∣ s := hqd.trans (q24 s)
    have hqle : q ≤ d := Nat.le_of_dvd (by omega) hqd
    have hq2 : q ≠ 2 := fun h => hs2 (Nat.mod_eq_zero_of_dvd (h ▸ hqs))
    have hq3 : q ≠ 3 := fun h => hs3 (Nat.mod_eq_zero_of_dvd (h ▸ hqs))
    have hqp1 : q ∣ p + 1 := by
      rw [heq]
      exact hqs.trans (q15 30 (2 * m * c))
    have hle := hmin q hqp hq2 (by simp [hq3]) hqp1
    omega

private def q2 (f : ℕ) (tbl : List q12) (p : ℕ) : ℕ × ℕ :=
  if p == 3 || p == f then (1, 1)
  else match tbl.find? (fun e => e.c == p) with
    | some e => (e.num, e.den)
    | none => (p + 1, p - 1)

private def q1 (f : ℕ) (tbl : List q12) (p : ℕ) : ℚ :=
  let nd := q2 f tbl p
  (nd.1 : ℚ) / (nd.2 : ℚ)

private def q9 (f : ℕ) (tbl : List q12) (e : q12) : Bool :=
  let c := e.c
  let num := e.num
  let den := e.den
  let pM := 2 * e.M * c - 1
  decide (3 < c) && (c != f) && decide (0 < den) && decide (0 < e.M) &&
  decide ((c + 1) * den ≤ num * c) &&
  decide (num * (c - 1) ≤ (c + 1) * den) &&
  (List.range e.M).all (fun m => (m == 0) || e.ms.contains m || q33 f c m) &&
  e.ms.all (fun m =>
    let nd := q2 f tbl (2 * m * c - 1)
    decide (0 < nd.2) && decide ((c + 1) * nd.1 * den ≤ c * nd.2 * num)) &&
  (decide (1 < pM) && decide ((c + 1) * (pM + 1) * den ≤ c * (pM - 1) * num))

private def q5 (f : ℕ) (tbl : List q12) : Bool :=
  tbl.all (fun e => q9 f tbl e)

private lemma q31 {p m : ℕ} (hm : 2 ≤ m) (hpm : m ≤ p) :
    ((p : ℚ) + 1) / ((p : ℚ) - 1) ≤ ((m : ℚ) + 1) / ((m : ℚ) - 1) := by
  have hm' : (2 : ℚ) ≤ (m : ℚ) := by exact_mod_cast hm
  have hpm' : (m : ℚ) ≤ (p : ℚ) := by exact_mod_cast hpm
  rw [div_le_div_iff₀ (by linarith) (by linarith)]
  nlinarith

private lemma q4 {f : ℕ} {tbl : List q12} (htbl : q5 f tbl = true)
    {p : ℕ} (hp : p.Prime) (hp3 : p ≠ 3) (hpf : p ≠ f) :
    1 + 1 / (p : ℚ) ≤ q1 f tbl p ∧ q1 f tbl p ≤ ((p : ℚ) + 1) / ((p : ℚ) - 1) := by
  have h1 : (p == 3 || p == f) = false := by
    simp [hp3, hpf]
  unfold q1 q2
  rw [if_neg (by simp [h1])]
  cases hfind : tbl.find? (fun e => e.c == p) with
  | none =>
    have hp2 : 2 ≤ p := hp.two_le
    have hsub : ((p - 1 : ℕ) : ℚ) = (p : ℚ) - 1 := by
      rw [Nat.cast_sub (by omega), Nat.cast_one]
    simp only [Nat.cast_add, Nat.cast_one, hsub]
    exact ⟨one_add_le_B hp2, le_refl _⟩
  | some e =>
    have hemem : e ∈ tbl := List.mem_of_find?_eq_some hfind
    have hec : e.c = p := by
      have h := List.find?_some hfind
      exact beq_iff_eq.mp h
    have hce : q9 f tbl e = true := List.all_eq_true.mp htbl e hemem
    simp only [q9, Bool.and_eq_true, decide_eq_true_eq, bne_iff_ne] at hce
    obtain ⟨⟨⟨⟨⟨⟨⟨⟨hc3, _⟩, hden⟩, _⟩, hlo⟩, hhi⟩, _⟩, _⟩, _⟩ := hce
    rw [hec] at hc3 hlo hhi
    have hpq : (0 : ℚ) < (p : ℚ) := by exact_mod_cast hp.pos
    have hpm1 : (0 : ℚ) < (p : ℚ) - 1 := by
      have : (2 : ℚ) ≤ (p : ℚ) := by exact_mod_cast hp.two_le
      linarith
    have hdenq : (0 : ℚ) < (e.den : ℚ) := by exact_mod_cast hden
    have hloq : ((p : ℚ) + 1) * (e.den : ℚ) ≤ (e.num : ℚ) * (p : ℚ) := by exact_mod_cast hlo
    have hhiq : (e.num : ℚ) * ((p : ℚ) - 1) ≤ ((p : ℚ) + 1) * (e.den : ℚ) := by
      have hcast : ((e.num * (p - 1) : ℕ) : ℚ) ≤ (((p + 1) * e.den : ℕ) : ℚ) := by
        exact_mod_cast hhi
      have hsub : ((p - 1 : ℕ) : ℚ) = (p : ℚ) - 1 := by
        rw [Nat.cast_sub (by omega), Nat.cast_one]
      simpa only [Nat.cast_mul, Nat.cast_add, Nat.cast_one, hsub] using hcast
    constructor
    · have h1p : 1 + 1 / (p : ℚ) = ((p : ℚ) + 1) / (p : ℚ) := by field_simp
      rw [h1p, div_le_div_iff₀ hpq hdenq]
      exact hloq
    · rw [div_le_div_iff₀ hdenq hpm1]
      exact hhiq

private lemma q27 {f : ℕ} {tbl : List q12} (htbl : q5 f tbl = true)
    {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2 ∧ p ≠ 3 ∧ p ≠ f)
    (hfno : ∀ p ∈ P, ¬ f ∣ p + 1)
    {p c : ℕ} (hp : p ∈ P) (hc : c ∈ P) (hcd : c ∣ p + 1)
    (hmin : ∀ c' : ℕ, c'.Prime → c' ≠ 2 → c' ∉ ({3} : Finset ℕ) → c' ∣ p + 1 → c ≤ c')
    (hne : q1 f tbl c ≠ ((c : ℚ) + 1) / ((c : ℚ) - 1)) :
    (1 + 1 / (c : ℚ)) * q1 f tbl p ≤ q1 f tbl c := by
  have hc3 : c ≠ 3 := (hP c hc).2.2.1
  have hcf : c ≠ f := (hP c hc).2.2.2
  have hc_flag : (c == 3 || c == f) = false := by simp [hc3, hcf]
  cases hfind : tbl.find? (fun e => e.c == c) with
  | none =>
    exfalso
    apply hne
    unfold q1 q2
    rw [if_neg (by simp [hc_flag]), hfind]
    have hc2 : 2 ≤ c := (hP c hc).1.two_le
    have hsub : ((c - 1 : ℕ) : ℚ) = (c : ℚ) - 1 := by
      rw [Nat.cast_sub (by omega), Nat.cast_one]
    simp only [Nat.cast_add, Nat.cast_one, hsub]
  | some e =>
    have hemem : e ∈ tbl := List.mem_of_find?_eq_some hfind
    have hec : e.c = c := by
      have h := List.find?_some hfind
      exact beq_iff_eq.mp h
    have hce : q9 f tbl e = true := List.all_eq_true.mp htbl e hemem
    simp only [q9, Bool.and_eq_true, decide_eq_true_eq, bne_iff_ne] at hce
    obtain ⟨⟨⟨⟨⟨⟨⟨⟨hcgt3, _⟩, hden⟩, hMpos⟩, _⟩, _⟩, hallM⟩, hallms⟩, ⟨hpM1, htail⟩⟩ := hce
    rw [hec] at hcgt3 hallM hallms hpM1 htail
    have hβc : q1 f tbl c = (e.num : ℚ) / (e.den : ℚ) := by
      unfold q1 q2
      rw [if_neg (by simp [hc_flag]), hfind]
    -- Show 2 * c ∣ p + 1
    have h2p : 2 ∣ p + 1 := by
      rcases (hP p hp).1.eq_two_or_odd with h | h
      · exact absurd h (hP p hp).2.1
      · omega
    have hcop : Nat.Coprime 2 c :=
      (Nat.coprime_primes Nat.prime_two (hP c hc).1).mpr (Ne.symm (hP c hc).2.1)
    have h2c : 2 * c ∣ p + 1 := Nat.Coprime.mul_dvd_of_dvd_of_dvd hcop h2p hcd
    obtain ⟨m, hm⟩ := h2c
    have hm_eq : p + 1 = 2 * m * c := by linarith
    have hm_pos : 0 < m := by
      by_contra h0
      have : m = 0 := by omega
      subst this
      omega
    have hcq : (0 : ℚ) < (c : ℚ) := by exact_mod_cast (hP c hc).1.pos
    have hdenq : (0 : ℚ) < (e.den : ℚ) := by exact_mod_cast hden
    have h1c : 1 + 1 / (c : ℚ) = ((c : ℚ) + 1) / (c : ℚ) := by field_simp
    by_cases hmM : m < e.M
    · have hspec := List.all_eq_true.mp hallM m (List.mem_range.mpr hmM)
      simp only [Bool.or_eq_true, beq_iff_eq] at hspec
      rcases hspec with (hm0 | hmem_ms) | hbad
      · omega
      · have hms_spec := List.all_eq_true.mp hallms m (List.contains_iff_mem.mp hmem_ms)
        simp only [Bool.and_eq_true, decide_eq_true_eq] at hms_spec
        obtain ⟨hnd2, hineq⟩ := hms_spec
        have hp_eq : 2 * m * c - 1 = p := by omega
        rw [hp_eq] at hnd2 hineq
        set nd := q2 f tbl p
        have hβp : q1 f tbl p = (nd.1 : ℚ) / (nd.2 : ℚ) := rfl
        have hnd2q : (0 : ℚ) < (nd.2 : ℚ) := by exact_mod_cast hnd2
        have hineqq : ((c : ℚ) + 1) * (nd.1 : ℚ) * (e.den : ℚ) ≤
            (c : ℚ) * (nd.2 : ℚ) * (e.num : ℚ) := by exact_mod_cast hineq
        rw [hβc, hβp, h1c, div_mul_div_comm, div_le_div_iff₀ (mul_pos hcq hnd2q) hdenq]
        linarith
      · exact absurd (q21 hbad (hP p hp).1 (hP p hp).2.2.2 (hfno p hp) hm_eq hmin) id
    · have hmge : e.M ≤ m := by omega
      set pM := 2 * e.M * c - 1
      have hpge : pM ≤ p := by
        have : 2 * e.M * c ≤ 2 * m * c := Nat.mul_le_mul_right c (Nat.mul_le_mul_left 2 hmge)
        omega
      have hβp : q1 f tbl p ≤ ((pM : ℚ) + 1) / ((pM : ℚ) - 1) :=
        (q4 htbl (hP p hp).1 (hP p hp).2.2.1 (hP p hp).2.2.2).2.trans
          (q31 (by omega) hpge)
      have h1c_nn : (0 : ℚ) ≤ 1 + 1 / (c : ℚ) := by positivity
      refine (mul_le_mul_of_nonneg_left hβp h1c_nn).trans ?_
      rw [hβc, h1c, div_mul_div_comm]
      have hpM1q : (0 : ℚ) < (pM : ℚ) - 1 := by
        have : (2 : ℚ) ≤ (pM : ℚ) := by exact_mod_cast (by omega : 2 ≤ pM)
        linarith
      rw [div_le_div_iff₀ (mul_pos hcq hpM1q) hdenq]
      have hcast : (((c + 1) * (pM + 1) * e.den : ℕ) : ℚ) ≤
          ((c * (pM - 1) * e.num : ℕ) : ℚ) := by exact_mod_cast htail
      have hsub : ((pM - 1 : ℕ) : ℚ) = (pM : ℚ) - 1 := by
        rw [Nat.cast_sub (by omega), Nat.cast_one]
      simp only [Nat.cast_mul, Nat.cast_add, Nat.cast_one, hsub] at hcast
      linarith

private def q6 (f j kCut : ℕ) (S : List ℕ) : Bool :=
  (List.range kCut).all (fun k =>
    (k == 0) || S.contains (2 ^ k * 3 ^ j - 1) ||
    (2 ^ k * 3 ^ j - 1 == f) || q26 (2 ^ k * 3 ^ j - 1))

private lemma q3 {f : ℕ} {tbl : List q12} (htbl : q5 f tbl = true)
    {L : Finset ℕ} (hLp : ∀ q ∈ L, q.Prime ∧ q ≠ 2 ∧ q ≠ 3 ∧ q ≠ f)
    (hLleaf : ∀ q ∈ L, ∀ c : ℕ, c.Prime → c ≠ 2 → c ∣ q + 1 → c ∈ ({3} : Finset ℕ))
    {j kCut : ℕ} (hj : 1 ≤ j) (hkCut : 1 ≤ kCut) (ha4 : 4 ≤ 2 ^ kCut * 3 ^ j - 1)
    {S : Finset ℕ} {Slist : List ℕ} (hSlist : ∀ x, Slist.contains x = true → x ∈ S)
    (hS1 : ∀ x ∈ S, 1 ≤ q1 f tbl x)
    (hcf : q6 f j kCut Slist = true) :
    ∏ q ∈ L.filter (fun q => (q + 1).factorization 3 = j), q1 f tbl q ≤
      (∏ q ∈ S, q1 f tbl q) *
        ((((2 ^ kCut * 3 ^ j - 1 : ℕ) : ℚ) + 1) / (((2 ^ kCut * 3 ^ j - 1 : ℕ) : ℚ) - 3)) := by
  let β := q1 f tbl
  set a := 2 ^ kCut * 3 ^ j - 1
  set F := L.filter (fun q => (q + 1).factorization 3 = j)
  have hβpos : ∀ q ∈ F, 0 < β q := fun q hq => by
    have hqL := (Finset.mem_filter.mp hq).1
    have h0 : (0 : ℚ) ≤ 1 / (q : ℚ) := by positivity
    linarith [(q4 htbl (hLp q hqL).1 (hLp q hqL).2.2.1 (hLp q hqL).2.2.2).1]
  have hpow : ∀ q ∈ F, ∃ k, 1 ≤ k ∧ q + 1 = 2 ^ k * 3 ^ j := by
    intro q hq
    obtain ⟨hqL, hfj⟩ := Finset.mem_filter.mp hq
    obtain ⟨k, j', hkj⟩ := two_pow_mul_pow_of_odd_primes_eq (z := 3) (by omega : q + 1 ≠ 0)
      (fun c hc hc2 hcd => Finset.mem_singleton.mp (hLleaf q hqL c hc hc2 hcd))
    have hj'eq : j' = j := by
      have hf3 : (q + 1).factorization 3 = j' := by
        rw [hkj, Nat.factorization_mul (by positivity) (by positivity), Finsupp.add_apply,
          Nat.prime_two.factorization_pow, Nat.prime_three.factorization_pow,
          Finsupp.single_apply, Finsupp.single_apply]
        simp
      omega
    subst hj'eq
    have hk1 : 1 ≤ k := by
      by_contra hk0
      have : k = 0 := by omega
      subst this
      rw [pow_zero, one_mul] at hkj
      have h2q : 2 ∣ q + 1 := by
        rcases (hLp q hqL).1.eq_two_or_odd with h | h
        · exact absurd h (hLp q hqL).2.1
        · omega
      rw [hkj] at h2q
      have := (Nat.prime_dvd_prime_iff_eq Nat.prime_two Nat.prime_three).mp
        (Nat.prime_two.dvd_of_dvd_pow h2q)
      omega
    exact ⟨k, hk1, hkj⟩
  have hsplit := Finset.prod_filter_mul_prod_filter_not F (fun q => q < a) β
  have hsmall : ∏ q ∈ F.filter (fun q => q < a), β q ≤ ∏ q ∈ S, β q := by
    have hsub : F.filter (fun q => q < a) ⊆ S := by
      intro q hq
      obtain ⟨hqF, hqa⟩ := Finset.mem_filter.mp hq
      have hqL := (Finset.mem_filter.mp hqF).1
      obtain ⟨k, hk1, hkj⟩ := hpow q hqF
      have hklt : k < kCut := by
        by_contra hge
        have h2le : 2 ^ kCut ≤ 2 ^ k := Nat.pow_le_pow_right (by norm_num) (by omega)
        have : 2 ^ kCut * 3 ^ j ≤ 2 ^ k * 3 ^ j := Nat.mul_le_mul_right _ h2le
        omega
      have hspec := List.all_eq_true.mp hcf k (List.mem_range.mpr hklt)
      simp only [Bool.or_eq_true, beq_iff_eq] at hspec
      have hqeq : 2 ^ k * 3 ^ j - 1 = q := by omega
      rw [hqeq] at hspec
      rcases hspec with ((hk0 | hinS) | hqf) | hcomp
      · omega
      · exact hSlist q hinS
      · exact absurd hqf (hLp q hqL).2.2.2
      · exact absurd (hLp q hqL).1 (q8 hcomp)
    exact Finset.prod_le_prod_of_subset_of_one_le hsub
      (fun q hq => (hβpos q (Finset.mem_filter.mp hq).1).le)
      (fun q hq _ => hS1 q hq)
  have htail : ∏ q ∈ F.filter (fun q => ¬ q < a), β q ≤
      ((a : ℚ) + 1) / ((a : ℚ) - 3) := by
    have hle : ∏ q ∈ F.filter (fun q => ¬ q < a), β q ≤
        ∏ q ∈ F.filter (fun q => ¬ q < a), (((q : ℚ) + 1) / ((q : ℚ) - 1)) :=
      Finset.prod_le_prod
        (fun q hq => (hβpos q (Finset.mem_filter.mp hq).1).le)
        (fun q hq => by
          have hqL := (Finset.mem_filter.mp (Finset.mem_filter.mp hq).1).1
          exact (q4 htbl (hLp q hqL).1 (hLp q hqL).2.2.1 (hLp q hqL).2.2.2).2)
    refine hle.trans (tail_bound _ _ a rfl ha4
      (fun q hq => by have := (Finset.mem_filter.mp hq).2; omega)
      (fun q hq q' hq' hlt => by
        obtain ⟨k, _, he⟩ := hpow q (Finset.mem_filter.mp hq).1
        obtain ⟨k', _, he'⟩ := hpow q' (Finset.mem_filter.mp hq').1
        have hkk : k < k' := by
          by_contra hcon
          have : 2 ^ k' ≤ 2 ^ k := Nat.pow_le_pow_right (by norm_num) (by omega)
          have : 2 ^ k' * 3 ^ j ≤ 2 ^ k * 3 ^ j := Nat.mul_le_mul_right _ this
          omega
        have : 2 ^ (k + 1) ≤ 2 ^ k' := Nat.pow_le_pow_right (by norm_num) (by omega)
        have : 2 ^ (k + 1) * 3 ^ j ≤ 2 ^ k' * 3 ^ j := Nat.mul_le_mul_right _ this
        rw [pow_succ] at this
        linarith))
  rw [← hsplit]
  exact mul_le_mul hsmall htail
    (Finset.prod_nonneg fun q hq => (hβpos q (Finset.mem_filter.mp hq).1).le)
    (Finset.prod_nonneg fun q hq => by linarith [hS1 q hq])

private lemma q30 {f : ℕ} {tbl : List q12} (htbl : q5 f tbl = true)
    {L : Finset ℕ} (hLp : ∀ q ∈ L, q.Prime ∧ q ≠ 2 ∧ q ≠ 3 ∧ q ≠ f)
    (hLleaf : ∀ q ∈ L, ∀ c : ℕ, c.Prime → c ≠ 2 → c ∣ q + 1 → c ∈ ({3} : Finset ℕ)) :
    ∏ q ∈ L.filter (fun q => 7 ≤ (q + 1).factorization 3), q1 f tbl q ≤
      (2187 : ℚ) / 2184 := by
  let β := q1 f tbl
  set G := L.filter (fun q => 7 ≤ (q + 1).factorization 3)
  set T := G.image (fun q => (q + 1).factorization 3)
  have hβpos : ∀ q ∈ G, 0 < β q := fun q hq => by
    have hqL := (Finset.mem_filter.mp hq).1
    have h0 : (0 : ℚ) ≤ 1 / (q : ℚ) := by positivity
    linarith [(q4 htbl (hLp q hqL).1 (hLp q hqL).2.2.1 (hLp q hqL).2.2.2).1]
  have hfib : ∏ q ∈ G, β q =
      ∏ j ∈ T, ∏ q ∈ G.filter (fun q => (q + 1).factorization 3 = j), β q :=
    (Finset.prod_fiberwise_of_maps_to (fun q hq => Finset.mem_image_of_mem _ hq) β).symm
  rw [hfib]
  have hper : ∀ j ∈ T, ∏ q ∈ G.filter (fun q => (q + 1).factorization 3 = j), β q ≤
      (((1 : ℕ) : ℚ) * (3 : ℚ) ^ j) / (((1 : ℕ) : ℚ) * (3 : ℚ) ^ j - (2 : ℕ)) := by
    intro j hjT
    obtain ⟨q0, hq0G, rfl⟩ := Finset.mem_image.mp hjT
    set j0 := (q0 + 1).factorization 3
    have hj7 : 7 ≤ j0 := (Finset.mem_filter.mp hq0G).2
    have h3j : 3 ≤ 3 ^ j0 := by
      have := Nat.pow_le_pow_right (show 0 < 3 by norm_num) (by omega : 1 ≤ j0)
      simpa using this
    have hle : ∏ q ∈ G.filter (fun q => (q + 1).factorization 3 = j0), β q ≤
        ∏ q ∈ G.filter (fun q => (q + 1).factorization 3 = j0), (((q : ℚ) + 1) / ((q : ℚ) - 1)) :=
      Finset.prod_le_prod
        (fun q hq => (hβpos q (Finset.mem_filter.mp hq).1).le)
        (fun q hq => by
          have hqL := (Finset.mem_filter.mp (Finset.mem_filter.mp hq).1).1
          exact (q4 htbl (hLp q hqL).1 (hLp q hqL).2.2.1 (hLp q hqL).2.2.2).2)
    have hfb := fiber_bound h3j (G.filter (fun q => (q + 1).factorization 3 = j0)) (fun q hq => by
      obtain ⟨hqG, hfj⟩ := Finset.mem_filter.mp hq
      have hqL := (Finset.mem_filter.mp hqG).1
      obtain ⟨k, j', hkj⟩ := two_pow_mul_pow_of_odd_primes_eq (z := 3) (by omega : q + 1 ≠ 0)
        (fun c hc hc2 hcd => Finset.mem_singleton.mp (hLleaf q hqL c hc hc2 hcd))
      have hj'eq : j' = j0 := by
        have hf3 : (q + 1).factorization 3 = j' := by
          rw [hkj, Nat.factorization_mul (by positivity) (by positivity), Finsupp.add_apply,
            Nat.prime_two.factorization_pow, Nat.prime_three.factorization_pow,
            Finsupp.single_apply, Finsupp.single_apply]
          simp
        omega
      subst hj'eq
      have hk1 : 1 ≤ k := by
        by_contra hk0
        have : k = 0 := by omega
        subst this
        rw [pow_zero, one_mul] at hkj
        have h2q : 2 ∣ q + 1 := by
          rcases (hLp q hqL).1.eq_two_or_odd with h | h
          · exact absurd h (hLp q hqL).2.1
          · omega
        rw [hkj] at h2q
        have := (Nat.prime_dvd_prime_iff_eq Nat.prime_two Nat.prime_three).mp
          (Nat.prime_two.dvd_of_dvd_pow h2q)
        omega
      exact ⟨k, hk1, hkj⟩)
    refine (hle.trans hfb).trans ?_
    push_cast
    simp only [one_mul]
    exact le_refl _
  have hprod_le : ∏ j ∈ T, ∏ q ∈ G.filter (fun q => (q + 1).factorization 3 = j), β q ≤
      ∏ j ∈ T, ((((1 : ℕ) : ℚ) * (3 : ℚ) ^ j) / (((1 : ℕ) : ℚ) * (3 : ℚ) ^ j - (2 : ℕ))) :=
    Finset.prod_le_prod
      (fun j _ => Finset.prod_nonneg fun q hq => (hβpos q (Finset.mem_filter.mp hq).1).le)
      hper
  refine hprod_le.trans ?_
  have hgb := geom_bound (z := 3) (c := 2) (v := 1) (by norm_num) T.card T 7 rfl (by norm_num)
    (fun j hjT => by
      obtain ⟨q, hqG, rfl⟩ := Finset.mem_image.mp hjT
      exact (Finset.mem_filter.mp hqG).2)
  refine hgb.trans ?_
  norm_num

private lemma q23 (L : Finset ℕ) (g : ℕ → ℕ) (β : ℕ → ℚ) :
    ∏ q ∈ L, β q =
      (∏ q ∈ L.filter (fun q => g q = 0), β q) *
      (∏ q ∈ L.filter (fun q => g q = 1), β q) *
      (∏ q ∈ L.filter (fun q => g q = 2), β q) *
      (∏ q ∈ L.filter (fun q => g q = 3), β q) *
      (∏ q ∈ L.filter (fun q => g q = 4), β q) *
      (∏ q ∈ L.filter (fun q => g q = 5), β q) *
      (∏ q ∈ L.filter (fun q => g q = 6), β q) *
      (∏ q ∈ L.filter (fun q => 7 ≤ g q), β q) := by
  have step : ∀ (k : ℕ),
      ∏ q ∈ L.filter (fun q => k ≤ g q), β q =
        (∏ q ∈ L.filter (fun q => g q = k), β q) *
        (∏ q ∈ L.filter (fun q => k + 1 ≤ g q), β q) := by
    intro k
    have h := (Finset.prod_filter_mul_prod_filter_not
      (L.filter (fun q => k ≤ g q)) (fun q => g q = k) β).symm
    rw [Finset.filter_filter, Finset.filter_filter] at h
    have e1 : L.filter (fun q => k ≤ g q ∧ g q = k) = L.filter (fun q => g q = k) :=
      Finset.filter_congr fun q _ => by omega
    have e2 : L.filter (fun q => k ≤ g q ∧ ¬ g q = k) = L.filter (fun q => k + 1 ≤ g q) :=
      Finset.filter_congr fun q _ => by omega
    rwa [e1, e2] at h
  have h0 : L = L.filter (fun q => 0 ≤ g q) := by
    ext q; simp
  conv_lhs => rw [h0]
  rw [step 0, step 1, step 2, step 3, step 4, step 5, step 6]
  ring

private def q14 : List q12 := [
  ⟨7, 64, 51, 3, [1]⟩,
  ⟨11, 1728, 1541, 6, [2]⟩,
  ⟨13, 56, 51, 9, [4]⟩,
  ⟨17, 5184, 4811, 8, [2, 3]⟩,
  ⟨23, 96, 91, 8, [3]⟩,
  ⟨31, 3072, 2921, 9, [1]⟩,
  ⟨43, 1584, 1541, 9, [3]⟩,
  ⟨47, 192, 187, 6, [3]⟩,
  ⟨53, 2592, 2525, 9, [2, 3]⟩,
  ⟨61, 2976, 2921, 9, [4]⟩,
  ⟨67, 288, 283, 12, [3]⟩,
  ⟨71, 54, 53, 9, [2]⟩,
  ⟨101, 765, 757, 15, [12]⟩,
  ⟨107, 81, 80, 6, [3]⟩,
  ⟨127, 96, 95, 6, [3]⟩,
  ⟨137, 92, 91, 15, [2, 3]⟩,
  ⟨191, 2304, 2291, 15, [12]⟩,
  ⟨211, 2544, 2525, 6, [1]⟩,
  ⟨257, 1548, 1541, 8, [6]⟩,
  ⟨281, 188, 187, 6, [2]⟩,
  ⟨283, 213, 212, 12, [3]⟩,
  ⟨317, 1272, 1267, 6, [3]⟩,
  ⟨383, 256, 255, 3, [2]⟩,
  ⟨401, 4824, 4811, 15, [12]⟩,
  ⟨421, 2532, 2525, 9, [6]⟩,
  ⟨431, 288, 287, 6, [2]⟩,
  ⟨487, 2928, 2921, 15, [6]⟩,
  ⟨547, 274, 273, 6, [1]⟩,
  ⟨647, 486, 485, 12, [3]⟩,
  ⟨821, 4932, 4925, 15, [6]⟩,
  ⟨863, 768, 767, 15, [8]⟩,
  ⟨971, 4374, 4369, 15, [9]⟩,
  ⟨1901, 1268, 1267, 6, [2]⟩,
  ⟨2423, 1818, 1817, 8, [3]⟩
]

private def q13 : List q12 := [
  ⟨5, 720, 547, 3, [2]⟩,
  ⟨11, 1728, 1541, 6, [2]⟩,
  ⟨17, 5184, 4811, 8, [2, 3]⟩,
  ⟨19, 600, 547, 3, [1]⟩,
  ⟨23, 96, 91, 8, [3]⟩,
  ⟨31, 3072, 2921, 9, [1]⟩,
  ⟨37, 570, 547, 6, [1]⟩,
  ⟨43, 1584, 1541, 9, [3]⟩,
  ⟨47, 192, 187, 6, [3]⟩,
  ⟨53, 2592, 2525, 9, [2, 3]⟩,
  ⟨61, 2976, 2921, 9, [4]⟩,
  ⟨67, 288, 283, 12, [3]⟩,
  ⟨71, 54, 53, 9, [2]⟩,
  ⟨73, 555, 547, 15, []⟩,
  ⟨101, 765, 757, 15, [12]⟩,
  ⟨107, 81, 80, 6, [3]⟩,
  ⟨127, 96, 95, 6, [3]⟩,
  ⟨137, 92, 91, 15, [2, 3]⟩,
  ⟨191, 2304, 2291, 15, [12]⟩,
  ⟨211, 2544, 2525, 6, [1]⟩,
  ⟨257, 1548, 1541, 8, [6]⟩,
  ⟨281, 188, 187, 6, [2]⟩,
  ⟨283, 213, 212, 12, [3]⟩,
  ⟨317, 1272, 1267, 6, [3]⟩,
  ⟨383, 256, 255, 3, [2]⟩,
  ⟨401, 4824, 4811, 15, [12]⟩,
  ⟨421, 2532, 2525, 9, [6]⟩,
  ⟨431, 288, 287, 6, [2]⟩,
  ⟨487, 2928, 2921, 15, [6]⟩,
  ⟨547, 274, 273, 6, [1]⟩,
  ⟨647, 486, 485, 12, [3]⟩,
  ⟨821, 4932, 4925, 15, [6]⟩,
  ⟨863, 768, 767, 15, [8]⟩,
  ⟨971, 4374, 4369, 15, [9]⟩,
  ⟨1901, 1268, 1267, 6, [2]⟩,
  ⟨2423, 1818, 1817, 8, [3]⟩
]

set_option maxHeartbeats 4000000 in
private lemma q29 : q5 5 q14 = true := by decide

set_option maxHeartbeats 4000000 in
private lemma q28 : q5 7 q13 = true := by decide

private lemma q25 {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hs : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 3)
    (he : 10 ≤ n.factorization 3) (ha : 10 ≤ n.factorization 2) :
    let P := (n.primeFactors.erase 2).filter (fun r => ¬ r ∈ ({3} : Finset ℕ))
    (∀ p ∈ P, p.Prime ∧ p ≠ 2 ∧ p ≠ 3) ∧
    (2 ^ n.factorization 2 + 1) * (1 + 3 ^ n.factorization 3) * ∏ p ∈ P, (p + 1) =
      2 ^ (n.factorization 2 + 1) * 3 ^ n.factorization 3 * ∏ p ∈ P, p := by
  have hn0 : n ≠ 0 := hn.2.ne'
  have h3d : 3 ∣ n := Nat.dvd_of_factorization_pos (by omega)
  have h3mem : 3 ∈ n.primeFactors := Nat.mem_primeFactors.mpr ⟨Nat.prime_three, h3d, hn0⟩
  have hsimp : ∀ r ∈ n.primeFactors, r ≠ 2 → r ≠ 3 → n.factorization r = 1 := by
    intro r hr hr2 hr3
    have hrp := Nat.prime_of_mem_primeFactors hr
    have hpos := hrp.factorization_pos_of_dvd hn0 (Nat.dvd_of_mem_primeFactors hr)
    have hnot2 : ¬ 2 ≤ n.factorization r := fun h =>
      hr3 ((hs r).mp ⟨hrp, hr2, (hrp.pow_dvd_iff_le_factorization hn0).mpr h⟩)
    omega
  obtain ⟨hP2, hE⟩ := kernel_balance_one hn h3mem (by decide) hsimp
  refine ⟨fun p hp => ⟨(hP2 p hp).1, (hP2 p hp).2, fun h => ?_⟩, hE⟩
  exact (Finset.mem_filter.mp hp).2 (Finset.mem_singleton.mpr h)

private lemma q32 {a0 a1 a2 a3 a4 a5 a6 a7 b0 b1 b2 b3 b4 b5 b6 b7 : ℚ}
    (ha0 : 0 ≤ a0) (ha1 : 0 ≤ a1) (ha2 : 0 ≤ a2) (ha3 : 0 ≤ a3)
    (ha4 : 0 ≤ a4) (ha5 : 0 ≤ a5) (ha6 : 0 ≤ a6) (ha7 : 0 ≤ a7)
    (hb0 : 0 ≤ b0) (hb1 : 0 ≤ b1) (hb2 : 0 ≤ b2) (hb3 : 0 ≤ b3)
    (hb4 : 0 ≤ b4) (hb5 : 0 ≤ b5) (hb6 : 0 ≤ b6)
    (h0 : a0 ≤ b0) (h1 : a1 ≤ b1) (h2 : a2 ≤ b2) (h3 : a3 ≤ b3)
    (h4 : a4 ≤ b4) (h5 : a5 ≤ b5) (h6 : a6 ≤ b6) (h7 : a7 ≤ b7) :
    a0 * a1 * a2 * a3 * a4 * a5 * a6 * a7 ≤ b0 * b1 * b2 * b3 * b4 * b5 * b6 * b7 := by
  have p1 := mul_le_mul h0 h1 ha1 hb0
  have p2 := mul_le_mul p1 h2 ha2 (mul_nonneg hb0 hb1)
  have p3 := mul_le_mul p2 h3 ha3 (mul_nonneg (mul_nonneg hb0 hb1) hb2)
  have p4 := mul_le_mul p3 h4 ha4 (mul_nonneg (mul_nonneg (mul_nonneg hb0 hb1) hb2) hb3)
  have p5 := mul_le_mul p4 h5 ha5 (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg hb0 hb1) hb2) hb3) hb4)
  have p6 := mul_le_mul p5 h6 ha6 (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg hb0 hb1) hb2) hb3) hb4) hb5)
  exact mul_le_mul p6 h7 ha7 (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg hb0 hb1) hb2) hb3) hb4) hb5) hb6)

private lemma q22 {n f : ℕ} {tbl : List q12} (htbl : q5 f tbl = true)
    (hn : Erdos1052.IsUnitaryPerfect n)
    (hs : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 3)
    (he : 10 ≤ n.factorization 3) (ha : 10 ≤ n.factorization 2)
    (hfp : f.Prime) (hf2 : f ≠ 2) (hf3 : f ≠ 3)
    {S1 S2 S3 S4 S5 S6 : Finset ℕ} {L1 L2 L3 L4 L5 L6 : List ℕ}
    (hL1 : ∀ x, L1.contains x = true → x ∈ S1)
    (hL2 : ∀ x, L2.contains x = true → x ∈ S2)
    (hL3 : ∀ x, L3.contains x = true → x ∈ S3)
    (hL4 : ∀ x, L4.contains x = true → x ∈ S4)
    (hL5 : ∀ x, L5.contains x = true → x ∈ S5)
    (hL6 : ∀ x, L6.contains x = true → x ∈ S6)
    (hS1 : ∀ x ∈ S1, 1 ≤ q1 f tbl x)
    (hS2 : ∀ x ∈ S2, 1 ≤ q1 f tbl x)
    (hS3 : ∀ x ∈ S3, 1 ≤ q1 f tbl x)
    (hS4 : ∀ x ∈ S4, 1 ≤ q1 f tbl x)
    (hS5 : ∀ x ∈ S5, 1 ≤ q1 f tbl x)
    (hS6 : ∀ x ∈ S6, 1 ≤ q1 f tbl x)
    (hβm1 : 1 ≤ q1 f tbl 3 ∧ 1 ≤ q1 f tbl 7 ∧ 1 ≤ q1 f tbl 31 ∧ 1 ≤ q1 f tbl 127)
    (hcf1 : q6 f 1 10 L1 = true)
    (hcf2 : q6 f 2 8 L2 = true)
    (hcf3 : q6 f 3 7 L3 = true)
    (hcf4 : q6 f 4 5 L4 = true)
    (hcf5 : q6 f 5 4 L5 = true)
    (hcf6 : q6 f 6 2 L6 = true)
    (hfin : ((1025 : ℚ) / 1024) * ((59050 : ℚ) / 59049) *
      (((q1 f tbl 3 * q1 f tbl 7 * q1 f tbl 31 * q1 f tbl 127) * (2048 / 2047)) *
       ((∏ q ∈ S1, q1 f tbl q) * (768 / 767)) *
       ((∏ q ∈ S2, q1 f tbl q) * (576 / 575)) *
       ((∏ q ∈ S3, q1 f tbl q) * (864 / 863)) *
       ((∏ q ∈ S4, q1 f tbl q) * (648 / 647)) *
       ((∏ q ∈ S5, q1 f tbl q) * (972 / 971)) *
       ((∏ q ∈ S6, q1 f tbl q) * (729 / 728)) *
       (2187 / 2184)) < 2) :
    f ∣ n := by
  by_contra hfn
  let β := q1 f tbl
  obtain ⟨hP3, hE⟩ := q25 hn hs he ha
  set P := (n.primeFactors.erase 2).filter (fun r => ¬ r ∈ ({3} : Finset ℕ))
  have hfnP : f ∉ P := fun hfP => hfn (Nat.dvd_of_mem_primeFactors
    (Finset.mem_of_mem_erase (Finset.mem_filter.mp hfP).1))
  have hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2 ∧ p ≠ 3 ∧ p ≠ f :=
    fun p hp => ⟨(hP3 p hp).1, (hP3 p hp).2.1, (hP3 p hp).2.2, fun h => hfnP (h ▸ hp)⟩
  have hP2 : ∀ p ∈ P, p.Prime ∧ p ≠ 2 := fun p hp => ⟨(hP p hp).1, (hP p hp).2.1⟩
  have hK : ∀ c : ℕ, c.Prime → c ∣ 3 ^ n.factorization 3 → c ∈ ({3} : Finset ℕ) :=
    prime_dvd_prime_pow Nat.prime_three
  obtain ⟨S1f, _, _, _, _, _, _, _⟩ := facts hP2 hK hE
  have hfno : ∀ p ∈ P, ¬ f ∣ p + 1 := fun p hp hfd =>
    hfnP (S1f f hfp hf2 (by simp [hf3]) p hp hfd)
  have hB : ∀ p ∈ P, 1 + 1 / (p : ℚ) ≤ β p ∧ β p ≤ ((p : ℚ) + 1) / ((p : ℚ) - 1) :=
    fun p hp => q4 htbl (hP p hp).1 (hP p hp).2.2.1 (hP p hp).2.2.2
  have h4 : ∀ p ∈ P, ∀ c ∈ P, c ∣ p + 1 →
      (∀ c' : ℕ, c'.Prime → c' ≠ 2 → c' ∉ ({3} : Finset ℕ) → c' ∣ p + 1 → c ≤ c') →
      β c ≠ ((c : ℚ) + 1) / ((c : ℚ) - 1) → (1 + 1 / (c : ℚ)) * β p ≤ β c :=
    fun p hp c hc hcd hmin hne => q27 htbl hP hfno hp hc hcd hmin hne
  obtain ⟨L, hLP, hLleaf, hmain⟩ := master_gen (N := {3}) hP2 hK (by positivity) hE β hB h4
  have hLp : ∀ q ∈ L, q.Prime ∧ q ≠ 2 ∧ q ≠ 3 ∧ q ≠ f := fun q hq => hP q (hLP hq)
  have hβpos : ∀ q ∈ L, 0 < β q := fun q hq => by
    have h0 : (0 : ℚ) ≤ 1 / (q : ℚ) := by positivity
    linarith [(hB q (hLP hq)).1]
  have h0 : ∏ q ∈ L.filter (fun q => (q + 1).factorization 3 = 0), β q ≤
      (β 3 * β 7 * β 31 * β 127) * (2048 / 2047) := by
    refine mersenne_bound β _ (fun q hq => (hLp q (Finset.mem_filter.mp hq).1).1)
      (fun q hq => ?_)
      (fun q hq => ⟨hβpos q (Finset.mem_filter.mp hq).1, (hB q (hLP (Finset.mem_filter.mp hq).1)).2⟩)
      hβm1
    obtain ⟨hqL, hf0⟩ := Finset.mem_filter.mp hq
    refine two_pow_of_no_odd_prime (fun c hc hc2 hcd => ?_)
    have hc3 : c = 3 := Finset.mem_singleton.mp (hLleaf q hqL c hc hc2 hcd)
    subst hc3
    have hpos := Nat.prime_three.factorization_pos_of_dvd (by omega : q + 1 ≠ 0) hcd
    omega
  have h1 := q3 htbl hLp hLleaf (by decide : 1 ≤ 1) (by decide : 1 ≤ 10)
    (by decide) hL1 hS1 hcf1
  have h2 := q3 htbl hLp hLleaf (by decide : 1 ≤ 2) (by decide : 1 ≤ 8)
    (by decide) hL2 hS2 hcf2
  have h3 := q3 htbl hLp hLleaf (by decide : 1 ≤ 3) (by decide : 1 ≤ 7)
    (by decide) hL3 hS3 hcf3
  have h4b := q3 htbl hLp hLleaf (by decide : 1 ≤ 4) (by decide : 1 ≤ 5)
    (by decide) hL4 hS4 hcf4
  have h5 := q3 htbl hLp hLleaf (by decide : 1 ≤ 5) (by decide : 1 ≤ 4)
    (by decide) hL5 hS5 hcf5
  have h6 := q3 htbl hLp hLleaf (by decide : 1 ≤ 6) (by decide : 1 ≤ 2)
    (by decide) hL6 hS6 hcf6
  have h7 := q30 htbl hLp hLleaf
  norm_num at h1 h2 h3 h4b h5 h6
  have hnn : ∀ P' : Finset ℕ, P' ⊆ L → 0 ≤ ∏ q ∈ P', β q :=
    fun P' hsub => Finset.prod_nonneg fun q hq => (hβpos q (hsub hq)).le
  have hLle : ∏ q ∈ L, β q ≤
      ((β 3 * β 7 * β 31 * β 127) * (2048 / 2047)) *
      ((∏ q ∈ S1, β q) * (768 / 767)) *
      ((∏ q ∈ S2, β q) * (576 / 575)) *
      ((∏ q ∈ S3, β q) * (864 / 863)) *
      ((∏ q ∈ S4, β q) * (648 / 647)) *
      ((∏ q ∈ S5, β q) * (972 / 971)) *
      ((∏ q ∈ S6, β q) * (729 / 728)) *
      (2187 / 2184) := by
    rw [q23 L (fun q => (q + 1).factorization 3) β]
    refine q32
      (hnn _ (Finset.filter_subset _ _)) (hnn _ (Finset.filter_subset _ _))
      (hnn _ (Finset.filter_subset _ _)) (hnn _ (Finset.filter_subset _ _))
      (hnn _ (Finset.filter_subset _ _)) (hnn _ (Finset.filter_subset _ _))
      (hnn _ (Finset.filter_subset _ _)) (hnn _ (Finset.filter_subset _ _))
      (by obtain ⟨a, b, c, d⟩ := hβm1; positivity)
      (mul_nonneg (Finset.prod_nonneg fun q hq => by linarith [hS1 q hq]) (by norm_num))
      (mul_nonneg (Finset.prod_nonneg fun q hq => by linarith [hS2 q hq]) (by norm_num))
      (mul_nonneg (Finset.prod_nonneg fun q hq => by linarith [hS3 q hq]) (by norm_num))
      (mul_nonneg (Finset.prod_nonneg fun q hq => by linarith [hS4 q hq]) (by norm_num))
      (mul_nonneg (Finset.prod_nonneg fun q hq => by linarith [hS5 q hq]) (by norm_num))
      (mul_nonneg (Finset.prod_nonneg fun q hq => by linarith [hS6 q hq]) (by norm_num))
      h0 h1 h2 h3 h4b h5 h6 h7
  have h2a : 1 + 1 / (2 : ℚ) ^ n.factorization 2 ≤ 1025 / 1024 := by
    have hpow : (2 : ℚ) ^ 10 ≤ (2 : ℚ) ^ n.factorization 2 := pow_le_pow_right₀ (by norm_num) ha
    have := one_div_le_one_div_of_le (by positivity) hpow
    norm_num at this ⊢
    linarith
  have h3e : (((1 + 3 ^ n.factorization 3 : ℕ) : ℚ) / ((3 ^ n.factorization 3 : ℕ) : ℚ)) ≤
      59050 / 59049 := by
    push_cast
    have hpow : (3 : ℚ) ^ 10 ≤ (3 : ℚ) ^ n.factorization 3 := pow_le_pow_right₀ (by norm_num) he
    have hpos3 : (0 : ℚ) < (3 : ℚ) ^ n.factorization 3 := by positivity
    have hdiv : (1 + (3 : ℚ) ^ n.factorization 3) / (3 : ℚ) ^ n.factorization 3 =
        1 + 1 / (3 : ℚ) ^ n.factorization 3 := by field_simp; ring
    rw [hdiv]
    have := one_div_le_one_div_of_le (by positivity) hpow
    norm_num at this ⊢
    linarith
  have hpref : (1 + 1 / (2 : ℚ) ^ n.factorization 2) *
      (((1 + 3 ^ n.factorization 3 : ℕ) : ℚ) / ((3 ^ n.factorization 3 : ℕ) : ℚ)) ≤
      (1025 / 1024) * (59050 / 59049) :=
    mul_le_mul h2a h3e (by positivity) (by norm_num)
  have hcomb := mul_le_mul hpref hLle (hnn L (Finset.Subset.refl L)) (by norm_num)
  linarith

private lemma q20 :
    ((1025 : ℚ) / 1024) * ((59050 : ℚ) / 59049) *
      (((q1 5 q14 3 * q1 5 q14 7 * q1 5 q14 31 * q1 5 q14 127) * (2048 / 2047)) *
       ((∏ q ∈ ({11, 23, 47, 191, 383} : Finset ℕ), q1 5 q14 q) * (768 / 767)) *
       ((∏ q ∈ ({17, 71, 1151} : Finset ℕ), q1 5 q14 q) * (576 / 575)) *
       ((∏ q ∈ ({53, 107, 431, 863} : Finset ℕ), q1 5 q14 q) * (864 / 863)) *
       ((∏ q ∈ ({647} : Finset ℕ), q1 5 q14 q) * (648 / 647)) *
       ((∏ q ∈ ({971} : Finset ℕ), q1 5 q14 q) * (972 / 971)) *
       ((∏ q ∈ (∅ : Finset ℕ), q1 5 q14 q) * (729 / 728)) *
       (2187 / 2184)) < 2 := by
  norm_num [q1, q2, q14]

private lemma q19 :
    ((1025 : ℚ) / 1024) * ((59050 : ℚ) / 59049) *
      (((q1 7 q13 3 * q1 7 q13 7 * q1 7 q13 31 * q1 7 q13 127) * (2048 / 2047)) *
       ((∏ q ∈ ({5, 11, 23, 47, 191, 383} : Finset ℕ), q1 7 q13 q) * (768 / 767)) *
       ((∏ q ∈ ({17, 71, 1151} : Finset ℕ), q1 7 q13 q) * (576 / 575)) *
       ((∏ q ∈ ({53, 107, 431, 863} : Finset ℕ), q1 7 q13 q) * (864 / 863)) *
       ((∏ q ∈ ({647} : Finset ℕ), q1 7 q13 q) * (648 / 647)) *
       ((∏ q ∈ ({971} : Finset ℕ), q1 7 q13 q) * (972 / 971)) *
       ((∏ q ∈ (∅ : Finset ℕ), q1 7 q13 q) * (729 / 728)) *
       (2187 / 2184)) < 2 := by
  norm_num [q1, q2, q13]

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H3_R3.H1 := by
  intro n hn hs he ha
  have h5 : 5 ∣ n := q22 q29 hn hs he ha (by decide) (by decide) (by decide)
    (S1 := {11, 23, 47, 191, 383}) (L1 := [11, 23, 47, 191, 383])
    (S2 := {17, 71, 1151}) (L2 := [17, 71, 1151])
    (S3 := {53, 107, 431, 863}) (L3 := [53, 107, 431, 863])
    (S4 := {647}) (L4 := [647])
    (S5 := {971}) (L5 := [971])
    (S6 := ∅) (L6 := [])
    (by intro x hx; simp at hx ⊢; exact hx)
    (by intro x hx; simp at hx ⊢; exact hx)
    (by intro x hx; simp at hx ⊢; exact hx)
    (by intro x hx; simp at hx ⊢; exact hx)
    (by intro x hx; simp at hx ⊢; exact hx)
    (by intro x hx; simp at hx)
    (by intro x hx; simp at hx; rcases hx with rfl | rfl | rfl | rfl | rfl <;> norm_num [q1, q2, q14])
    (by intro x hx; simp at hx; rcases hx with rfl | rfl | rfl <;> norm_num [q1, q2, q14])
    (by intro x hx; simp at hx; rcases hx with rfl | rfl | rfl | rfl <;> norm_num [q1, q2, q14])
    (by intro x hx; simp at hx; subst hx; norm_num [q1, q2, q14])
    (by intro x hx; simp at hx; subst hx; norm_num [q1, q2, q14])
    (by intro x hx; simp at hx)
    (by norm_num [q1, q2, q14])
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    q20
  have h7 : 7 ∣ n := q22 q28 hn hs he ha (by decide) (by decide) (by decide)
    (S1 := {5, 11, 23, 47, 191, 383}) (L1 := [5, 11, 23, 47, 191, 383])
    (S2 := {17, 71, 1151}) (L2 := [17, 71, 1151])
    (S3 := {53, 107, 431, 863}) (L3 := [53, 107, 431, 863])
    (S4 := {647}) (L4 := [647])
    (S5 := {971}) (L5 := [971])
    (S6 := ∅) (L6 := [])
    (by intro x hx; simp at hx ⊢; exact hx)
    (by intro x hx; simp at hx ⊢; exact hx)
    (by intro x hx; simp at hx ⊢; exact hx)
    (by intro x hx; simp at hx ⊢; exact hx)
    (by intro x hx; simp at hx ⊢; exact hx)
    (by intro x hx; simp at hx)
    (by intro x hx; simp at hx; rcases hx with rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num [q1, q2, q13])
    (by intro x hx; simp at hx; rcases hx with rfl | rfl | rfl <;> norm_num [q1, q2, q13])
    (by intro x hx; simp at hx; rcases hx with rfl | rfl | rfl | rfl <;> norm_num [q1, q2, q13])
    (by intro x hx; simp at hx; subst hx; norm_num [q1, q2, q13])
    (by intro x hx; simp at hx; subst hx; norm_num [q1, q2, q13])
    (by intro x hx; simp at hx)
    (by norm_num [q1, q2, q13])
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    q19
  exact Nat.Coprime.mul_dvd_of_dvd_of_dvd (by decide : Nat.Coprime 5 7) h5 h7
