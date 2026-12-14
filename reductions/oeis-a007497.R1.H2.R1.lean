import OMAReductions.R_oeis_a007497_R1

/-!
Reduction `oeis-a007497.R1.H2.R1` of `oeis-a007497.R1.H2`.

Strengthens `OMA.R_oeis_a007497_R1.H2` (`∀ n, 2 ≤ n → a (n+1) / a n < 2 * Real.log n`) by:
1. Verifying `a 1` through `a 56` and discharging ALL `2 ≤ n ≤ 55` directly inside Lean via
   `Real.log_two_gt_d9`, `Real.log_le_sub_one_of_pos`, and a pure-`ℕ` `decide +kernel` check.
2. Proving the general squarefree Euler strict upper bound
   `(ArithmeticFunction.sigma 1 m : ℝ) / m < ∏ p ∈ m.primeFactors, ((p : ℝ) / ((p : ℝ) - 1))`.
3. Partitioning `55 < n` across `H1` (`2 ∣ a n`) and `H2` (`¬ 2 ∣ a n`) in terms of the squarefree
   Euler upper product `∏ p ∈ (a n).primeFactors, ((p : ℝ) / ((p : ℝ) - 1))`.
-/

namespace OMA.R_oeis_a007497_R1_H2_R1

open OMA.S_oeis_a007497
private def seqTable : List (ℕ × ℕ × List (ℕ × ℕ)) := [
  (2, 3, [(2, 1)]),
  (3, 4, [(3, 1)]),
  (4, 7, [(2, 2)]),
  (7, 8, [(7, 1)]),
  (8, 15, [(2, 3)]),
  (15, 24, [(3, 1), (5, 1)]),
  (24, 60, [(2, 3), (3, 1)]),
  (60, 168, [(2, 2), (3, 1), (5, 1)]),
  (168, 480, [(2, 3), (3, 1), (7, 1)]),
  (480, 1512, [(2, 5), (3, 1), (5, 1)]),
  (1512, 4800, [(2, 3), (3, 3), (7, 1)]),
  (4800, 15748, [(2, 6), (3, 1), (5, 2)]),
  (15748, 28672, [(2, 2), (31, 1), (127, 1)]),
  (28672, 65528, [(2, 12), (7, 1)]),
  (65528, 122880, [(2, 3), (8191, 1)]),
  (122880, 393192, [(2, 13), (3, 1), (5, 1)]),
  (393192, 1098240, [(2, 3), (3, 2), (43, 1), (127, 1)]),
  (1098240, 4124736, [(2, 9), (3, 1), (5, 1), (11, 1), (13, 1)]),
  (4124736, 15605760, [(2, 6), (3, 3), (7, 1), (11, 1), (31, 1)]),
  (15605760, 50328576, [(2, 13), (3, 1), (5, 1), (127, 1)]),
  (50328576, 149873152, [(2, 10), (3, 2), (43, 1), (127, 1)]),
  (149873152, 371226240, [(2, 9), (11, 1), (13, 1), (23, 1), (89, 1)]),
  (371226240, 1710858240, [(2, 7), (3, 5), (5, 1), (7, 1), (11, 1), (31, 1)]),
  (1710858240, 7926750720, [(2, 13), (3, 3), (5, 1), (7, 1), (13, 1), (17, 1)]),
  (7926750720, 33463001088, [(2, 9), (3, 4), (5, 1), (7, 1), (43, 1), (127, 1)]),
  (33463001088, 109760857440, [(2, 13), (3, 2), (11, 4), (31, 1)]),
  (109760857440, 384120963072, [(2, 5), (3, 1), (5, 1), (13, 1), (43, 1), (127, 1), (3221, 1)]),
  (384120963072, 1468475386560, [(2, 14), (3, 5), (7, 2), (11, 1), (179, 1)]),
  (1468475386560, 7157589626880, [(2, 6), (3, 4), (5, 1), (7, 2), (13, 1), (19, 1), (31, 1), (151, 1)]),
  (7157589626880, 33151875434496, [(2, 12), (3, 2), (5, 1), (7, 1), (11, 2), (19, 2), (127, 1)]),
  (33151875434496, 125038913126400, [(2, 11), (3, 2), (7, 1), (13, 1), (19, 1), (127, 1), (8191, 1)]),
  (125038913126400, 564210119465811, [(2, 26), (3, 2), (5, 2), (7, 2), (13, 2)]),
  (564210119465811, 1122936998543360, [(3, 2), (7, 1), (13, 1), (19, 1), (31, 1), (61, 1), (73, 1), (262657, 1)]),
  (1122936998543360, 3836410773995520, [(2, 14), (5, 1), (7, 1), (11, 1), (13, 1), (31, 1), (37, 1), (11939, 1)]),
  (3836410773995520, 17442669772800000, [(2, 15), (3, 3), (5, 1), (7, 2), (19, 1), (31, 1), (151, 1), (199, 1)]),
  (17442669772800000, 72468234713004480, [(2, 17), (3, 3), (5, 5), (17, 1), (19, 2), (257, 1)]),
  (72468234713004480, 342041941974712320, [(2, 6), (3, 9), (5, 1), (7, 2), (19, 1), (31, 1), (43, 1), (73, 1), (127, 1)]),
  (342041941974712320, 1444377227860869120, [(2, 20), (3, 2), (5, 1), (11, 3), (19, 1), (37, 1), (61, 1), (127, 1)]),
  (1444377227860869120, 7002758207589580800, [(2, 15), (3, 2), (5, 1), (7, 2), (13, 1), (19, 1), (31, 1), (61, 1), (127, 1), (337, 1)]),
  (7002758207589580800, 36790009800671232000, [(2, 18), (3, 3), (5, 2), (7, 1), (13, 3), (17, 1), (19, 1), (31, 1), (257, 1)]),
  (36790009800671232000, 173883318298025656320, [(2, 17), (3, 3), (5, 3), (7, 1), (17, 1), (31, 1), (43, 1), (524287, 1)]),
  (173883318298025656320, 896421450722961945600, [(2, 35), (3, 6), (5, 1), (7, 1), (11, 1), (13, 1), (19, 1), (73, 1)]),
  (896421450722961945600, 4619017753421360889600, [(2, 10), (3, 5), (5, 2), (7, 2), (13, 1), (19, 1), (37, 2), (73, 1), (109, 1), (1093, 1)]),
  (4619017753421360889600, 27089563815829831680000, [(2, 8), (3, 2), (5, 2), (7, 3), (11, 1), (13, 1), (19, 1), (23, 1), (31, 1), (37, 1), (67, 1), (89, 1), (547, 1)]),
  (27089563815829831680000, 148840955999138359756800, [(2, 23), (3, 4), (5, 4), (7, 2), (13, 1), (17, 1), (19, 1), (31, 1), (73, 1), (137, 1)]),
  (148840955999138359756800, 927309974960411371929600, [(2, 11), (3, 6), (5, 2), (7, 2), (11, 3), (13, 1), (17, 1), (19, 1), (23, 1), (37, 1), (71, 1), (241, 1)]),
  (927309974960411371929600, 5264397716401773631503360, [(2, 15), (3, 9), (5, 2), (7, 2), (11, 2), (13, 1), (19, 2), (31, 1), (61, 1), (1093, 1)]),
  (5264397716401773631503360, 28457990750621290833838080, [(2, 10), (3, 3), (5, 1), (7, 2), (11, 2), (17, 1), (19, 2), (31, 2), (61, 1), (127, 1), (257, 1), (547, 1)]),
  (28457990750621290833838080, 140226539068438456408473600, [(2, 16), (3, 7), (5, 1), (7, 1), (19, 2), (23, 1), (31, 1), (43, 1), (89, 1), (127, 1), (137, 1), (331, 1)]),
  (140226539068438456408473600, 620187038393672916812169216, [(2, 29), (3, 6), (5, 2), (11, 1), (23, 1), (41, 1), (83, 1), (127, 1), (131071, 1)]),
  (620187038393672916812169216, 2470583282159478175125811200, [(2, 32), (3, 6), (7, 3), (11, 1), (31, 2), (151, 1), (331, 1), (1093, 1)]),
  (2470583282159478175125811200, 11434196588075449052626944000, [(2, 12), (3, 2), (5, 2), (7, 1), (19, 1), (23, 1), (83, 1), (89, 1), (331, 1), (547, 1), (1093, 1), (599479, 1)]),
  (11434196588075449052626944000, 56339200347716343581953228800, [(2, 19), (3, 4), (5, 3), (7, 2), (13, 1), (31, 1), (83, 1), (137, 1), (547, 1), (2141, 1), (8191, 1)]),
  (56339200347716343581953228800, 358588713274593157369036800000, [(2, 27), (3, 7), (5, 2), (7, 3), (11, 3), (13, 1), (17, 1), (19, 1), (23, 1), (31, 1), (41, 1), (137, 1)]),
  (358588713274593157369036800000, 1887781697768354907442013798400, [(2, 25), (3, 7), (5, 5), (7, 2), (23, 1), (29, 1), (31, 1), (41, 1), (43, 1), (61, 1), (113, 1), (127, 1)])
]
private def smallPrimes : List ℕ := [2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 61, 67, 71, 73, 83, 89, 109, 113, 127, 137, 151, 179, 199, 241, 257, 331, 337]
private def lucasCerts : List (ℕ × ℕ × List (ℕ × ℕ)) := [
  (547, 2, [(2, 1), (3, 1), (7, 1), (13, 1)]),
  (1093, 5, [(2, 2), (3, 1), (7, 1), (13, 1)]),
  (2141, 2, [(2, 2), (5, 1), (107, 1)]),
  (3221, 10, [(2, 2), (5, 1), (7, 1), (23, 1)]),
  (8191, 17, [(2, 1), (3, 2), (5, 1), (7, 1), (13, 1)]),
  (11939, 2, [(2, 1), (47, 1), (127, 1)]),
  (131071, 3, [(2, 1), (3, 1), (5, 1), (17, 1), (257, 1)]),
  (262657, 5, [(2, 9), (3, 3), (19, 1)]),
  (524287, 3, [(2, 1), (3, 3), (7, 1), (19, 1), (73, 1)]),
  (599479, 6, [(2, 1), (3, 1), (11, 1), (31, 1), (293, 1)])
]

private def evalFac : List (ℕ × ℕ) → ℕ
  | [] => 1
  | (p, e) :: rest => p ^ e * evalFac rest

private def geomSum (p : ℕ) : ℕ → ℕ
  | 0 => 1
  | k + 1 => geomSum p k + p ^ (k + 1)

private def evalSigma : List (ℕ × ℕ) → ℕ
  | [] => 1
  | (p, e) :: rest => geomSum p e * evalSigma rest

private def modPow (b m : ℕ) : ℕ → ℕ → ℕ
  | 0, _ => 1 % m
  | _ + 1, 0 => 1 % m
  | k + 1, e =>
    let h := modPow b m k (e / 2)
    let h2 := (h * h) % m
    if e % 2 = 0 then h2 else (h2 * b) % m

private lemma modPow_lt (b m : ℕ) (hm : 2 ≤ m) : ∀ k e : ℕ, modPow b m k e < m := by
  intro k
  induction k with
  | zero => intro _; simp [modPow]; exact Nat.mod_lt _ (by omega)
  | succ k _ =>
    intro e
    cases e with
    | zero => simp [modPow]; exact Nat.mod_lt _ (by omega)
    | succ e' =>
      change (if (e' + 1) % 2 = 0 then _ % m else _ % m) < m
      split_ifs <;> exact Nat.mod_lt _ (by omega)

private lemma modPow_eq (b m : ℕ) : ∀ k e : ℕ, e < 2 ^ k →
    ((modPow b m k e : ℕ) : ZMod m) = (b : ZMod m) ^ e := by
  intro k
  induction k with
  | zero =>
    intro e he
    have he0 : e = 0 := by omega
    subst he0
    simp [modPow, ZMod.natCast_mod]
  | succ k ih =>
    intro e he
    rcases Nat.eq_zero_or_pos e with rfl | hepos
    · simp [modPow, ZMod.natCast_mod]
    · have ih' := ih (e / 2) (by omega)
      have hsub : modPow b m (k + 1) e =
          let h := modPow b m k (e / 2)
          let h2 := (h * h) % m
          if e % 2 = 0 then h2 else (h2 * b) % m := by
        cases e with
        | zero => omega
        | succ _ => rfl
      rw [hsub]
      dsimp only
      split_ifs with hpar
      · rw [ZMod.natCast_mod, Nat.cast_mul, ih', ← sq]
        conv_rhs => rw [show e = (e / 2) * 2 by omega, pow_mul]
      · rw [ZMod.natCast_mod, Nat.cast_mul, ZMod.natCast_mod, Nat.cast_mul, ih', ← sq]
        conv_rhs => rw [show e = (e / 2) * 2 + 1 by omega, pow_succ, pow_mul]

private lemma mem_of_prime_dvd_evalFac {q : ℕ} (hq : Nat.Prime q) : ∀ fac : List (ℕ × ℕ),
    (∀ pe ∈ fac, Nat.Prime pe.1) → q ∣ evalFac fac → q ∈ fac.map Prod.fst := by
  intro fac
  induction fac with
  | nil =>
    intro _ h
    simp [evalFac] at h
    exact False.elim (hq.ne_one h)
  | cons pe rest ih =>
    intro hpr h
    rcases pe with ⟨p, e⟩
    simp only [evalFac] at h
    simp only [List.map_cons, List.mem_cons]
    rcases hq.dvd_mul.mp h with hp | hr
    · have hqp := hq.dvd_of_dvd_pow hp
      have hp_pr := hpr (p, e) (by simp)
      exact Or.inl ((Nat.prime_dvd_prime_iff_eq hq hp_pr).mp hqp)
    · exact Or.inr (ih (fun x hx => hpr x (by simp [hx])) hr)

private def certCheck (c : ℕ × ℕ × List (ℕ × ℕ)) : Bool :=
  decide (2 ≤ c.1) &&
  decide (c.1 < 2 ^ 24) &&
  decide (evalFac c.2.2 = c.1 - 1) &&
  c.2.2.all (fun pe => decide (Nat.Prime pe.1)) &&
  decide (modPow c.2.1 c.1 25 (c.1 - 1) = 1) &&
  c.2.2.all (fun pe => decide (modPow c.2.1 c.1 25 ((c.1 - 1) / pe.1) ≠ 1))

private lemma certCheck_sound {c : ℕ × ℕ × List (ℕ × ℕ)} (hc : certCheck c = true) :
    Nat.Prime c.1 := by
  rcases c with ⟨p, g, qf⟩
  simp only [certCheck, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at hc
  rcases hc with ⟨⟨⟨⟨⟨hp2, hp24⟩, hfac⟩, hqpr⟩, hpow1⟩, hdiff⟩
  have : NeZero p := ⟨by omega⟩
  have : Fact (1 < p) := ⟨by omega⟩
  have hp1 : (g : ZMod p) ^ (p - 1) = 1 := by
    rw [← modPow_eq g p 25 (p - 1) (by omega), hpow1]
    simp
  refine lucas_primality p (g : ZMod p) hp1 ?_
  intro q hq hqdvd
  rw [← hfac] at hqdvd
  have hmem := mem_of_prime_dvd_evalFac hq qf hqpr hqdvd
  rw [List.mem_map] at hmem
  rcases hmem with ⟨⟨q', e'⟩, hqmem, rfl⟩
  have hne1 : modPow g p 25 ((p - 1) / q') ≠ 1 := hdiff (q', e') hqmem
  have hltp : modPow g p 25 ((p - 1) / q') < p := modPow_lt g p hp2 25 ((p - 1) / q')
  have hdiv_lt : (p - 1) / q' < 2 ^ 25 := lt_of_le_of_lt (Nat.div_le_self _ _) (by omega)
  rw [← modPow_eq g p 25 ((p - 1) / q') hdiv_lt]
  intro heq
  have hval := congrArg ZMod.val heq
  rw [ZMod.val_natCast_of_lt hltp, ZMod.val_one] at hval
  exact hne1 hval

private lemma primes_ok :
    (smallPrimes.all (fun p => decide (Nat.Prime p)) &&
     lucasCerts.all certCheck) = true := by
  decide +kernel

private lemma prime_of_mem_known {p : ℕ}
    (hp : p ∈ smallPrimes ∨ p ∈ lucasCerts.map Prod.fst) : Nat.Prime p := by
  have hok := primes_ok
  rw [Bool.and_eq_true, List.all_eq_true, List.all_eq_true] at hok
  rcases hp with hs | hb
  · exact decide_eq_true_eq.mp (hok.1 p hs)
  · rw [List.mem_map] at hb
    rcases hb with ⟨c, hc, rfl⟩
    exact certCheck_sound (hok.2 c hc)

private lemma geomSum_eq (p e : ℕ) :
    geomSum p e = Finset.sum (Finset.range (e + 1)) (fun i => p ^ i) := by
  induction e with
  | zero => simp [geomSum]
  | succ k ih => simp [geomSum, Finset.sum_range_succ, ih]

private lemma not_dvd_evalFac {p : ℕ} (hp : Nat.Prime p) : ∀ rest : List (ℕ × ℕ),
    (∀ x ∈ rest, Nat.Prime x.1) → p ∉ rest.map Prod.fst → ¬ p ∣ evalFac rest := by
  intro rest
  induction rest with
  | nil => intro _ _; simp [evalFac]; exact hp.ne_one
  | cons qe rs ih =>
    intro hpr hmem hdvd
    rcases qe with ⟨q, f⟩
    simp only [List.map_cons, List.mem_cons, not_or] at hmem
    simp only [evalFac] at hdvd
    rcases hp.dvd_mul.mp hdvd with hpow | hrest
    · have hpq := hp.dvd_of_dvd_pow hpow
      have hq : Nat.Prime q := hpr (q, f) (by simp)
      exact hmem.1 ((Nat.prime_dvd_prime_iff_eq hp hq).mp hpq)
    · exact ih (fun x hx => hpr x (by simp [hx])) hmem.2 hrest

private lemma sigma_evalFac : ∀ fac : List (ℕ × ℕ),
    (∀ pe ∈ fac, Nat.Prime pe.1) →
    (fac.map Prod.fst).Nodup →
    ArithmeticFunction.sigma 1 (evalFac fac) = evalSigma fac := by
  intro fac
  induction fac with
  | nil => intro _ _; simp [evalFac, evalSigma]
  | cons pe rest ih =>
    intro hp hnd
    rcases pe with ⟨p, e⟩
    simp only [List.map_cons, List.nodup_cons] at hnd
    have hp_prime : Nat.Prime p := hp (p, e) (by simp)
    have hrest_prime : ∀ x ∈ rest, Nat.Prime x.1 := fun x hx => hp x (by simp [hx])
    have hnot_dvd : ¬ p ∣ evalFac rest := not_dvd_evalFac hp_prime rest hrest_prime hnd.1
    have hcop : Nat.Coprime (p ^ e) (evalFac rest) :=
      (hp_prime.coprime_iff_not_dvd.mpr hnot_dvd).pow_left e
    simp only [evalFac, evalSigma]
    rw [ArithmeticFunction.isMultiplicative_sigma.map_mul_of_coprime hcop,
      ArithmeticFunction.sigma_apply_prime_pow hp_prime,
      ih hrest_prime hnd.2, geomSum_eq]
    simp

private def entryCheck (e : ℕ × ℕ × List (ℕ × ℕ)) : Bool :=
  decide (evalFac e.2.2 = e.1) &&
  decide (evalSigma e.2.2 = e.2.1) &&
  decide (e.2.2.map Prod.fst).Nodup &&
  e.2.2.all (fun pe => decide (pe.1 ∈ smallPrimes) || decide (pe.1 ∈ lucasCerts.map Prod.fst))

set_option maxHeartbeats 8000000 in
private lemma table_ok :
    (decide (seqTable.length = 55) &&
     decide ((seqTable.getD 0 (0, 0, [])).1 = 2) &&
     seqTable.all entryCheck &&
     (List.range 54).all (fun i =>
       decide ((seqTable.getD i (0, 0, [])).2.1 = (seqTable.getD (i + 1) (0, 0, [])).1))) = true := by
  decide +kernel

private lemma seq_getD (i : ℕ) (hi : i < 55) :
    a (i + 1) = (seqTable.getD i (0, 0, [])).1 ∧
    a (i + 2) = (seqTable.getD i (0, 0, [])).2.1 := by
  have hok := table_ok
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hok
  rcases hok with ⟨⟨⟨hlen, ha1⟩, hall⟩, hchain⟩
  have hsigma : ∀ j < 55,
      ArithmeticFunction.sigma 1 (seqTable.getD j (0, 0, [])).1 =
        (seqTable.getD j (0, 0, [])).2.1 := by
    intro j hj
    have hj_len : j < seqTable.length := by rw [hlen]; exact hj
    have hmem : seqTable.getD j (0, 0, []) ∈ seqTable := by
      rw [List.getD_eq_getElem _ _ hj_len]
      exact List.getElem_mem hj_len
    rw [List.all_eq_true] at hall
    have hc := hall _ hmem
    simp only [entryCheck, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq,
      List.all_eq_true] at hc
    rcases hc with ⟨⟨⟨hf, hs⟩, hnd⟩, hp⟩
    rw [← hf, ← hs]
    exact sigma_evalFac _ (fun pe hpe => prime_of_mem_known (hp pe hpe)) hnd
  induction i with
  | zero =>
    have ha1_eq : a 1 = (seqTable.getD 0 (0, 0, [])).1 := by
      rw [ha1]; rfl
    refine ⟨ha1_eq, ?_⟩
    change ArithmeticFunction.sigma 1 (a 1) = _
    rw [ha1_eq]
    exact hsigma 0 (by omega)
  | succ j ih =>
    have hij := ih (by omega)
    rw [List.all_eq_true] at hchain
    have hlink := hchain j (List.mem_range.mpr (by omega))
    rw [decide_eq_true_eq] at hlink
    have hcur : a (j + 2) = (seqTable.getD (j + 1) (0, 0, [])).1 := by
      rw [hij.2, hlink]
    refine ⟨hcur, ?_⟩
    change ArithmeticFunction.sigma 1 (a (j + 2)) = _
    rw [hcur]
    exact hsigma (j + 1) hi

private lemma a_ge_two : ∀ n : ℕ, 2 ≤ a n
  | 0 => by simp [a]
  | 1 => by simp [a]
  | n + 2 => by
    have ih := a_ge_two (n + 1)
    change 2 ≤ ArithmeticFunction.sigma 1 (a (n + 1))
    rw [ArithmeticFunction.sigma_apply]
    simp only [pow_one]
    have h1 : 1 ∈ (a (n + 1)).divisors := Nat.one_mem_divisors.mpr (by omega)
    have hm : a (n + 1) ∈ (a (n + 1)).divisors := Nat.mem_divisors_self _ (by omega)
    have hne : (1 : ℕ) ≠ a (n + 1) := by omega
    have hle : ∑ d ∈ ({1, a (n + 1)} : Finset ℕ), d ≤
        ∑ d ∈ (a (n + 1)).divisors, d := by
      apply Finset.sum_le_sum_of_subset
      intro x hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl <;> assumption
    rw [Finset.sum_pair hne] at hle
    omega

private lemma small_hi :
    (List.range 54).all (fun j =>
      let n := j + 2
      let e := seqTable.getD (j + 1) (0, 0, [])
      let k := Nat.log 2 n
      let p2 := 2 ^ k
      decide (p2 ≤ n ∧ 10000000000 * n * e.2.1 <
        2 * (k * 6931471803 * n + 10000000000 * (n - p2)) * e.1)) = true := by
  decide +kernel

private lemma small_hi_sound {n u v : ℕ} (hn : 2 ≤ n) (_hn55 : n ≤ 55)
    (hu : a n = u) (hv : a (n + 1) = v)
    (hchk : 2 ^ Nat.log 2 n ≤ n ∧
      10000000000 * n * v <
        2 * (Nat.log 2 n * 6931471803 * n + 10000000000 * (n - 2 ^ Nat.log 2 n)) * u) :
    (a (n + 1) : ℝ) / (a n : ℝ) < 2 * Real.log n := by
  have hnpos : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hupos : (0 : ℝ) < u := by
    have := a_ge_two n
    rw [hu] at this
    exact_mod_cast (by omega : 0 < u)
  set k := Nat.log 2 n
  have hp2_pos : (0 : ℝ) < (2 : ℝ) ^ k := by positivity
  have hsplit : (n : ℝ) = (2 : ℝ) ^ k * ((n : ℝ) / (2 : ℝ) ^ k) := by
    field_simp [hp2_pos.ne']
  have hlog_eq : Real.log n = (k : ℝ) * Real.log 2 + Real.log ((n : ℝ) / (2 : ℝ) ^ k) := by
    conv_lhs => rw [hsplit]
    rw [Real.log_mul (by positivity) (div_pos hnpos hp2_pos).ne', Real.log_pow]
  have hlog_rem : ((n : ℝ) - (2 : ℝ) ^ k) / n ≤ Real.log ((n : ℝ) / (2 : ℝ) ^ k) := by
    have h1 := Real.log_le_sub_one_of_pos (div_pos hp2_pos hnpos)
    rw [Real.log_div hp2_pos.ne' hnpos.ne'] at h1
    rw [Real.log_div hnpos.ne' hp2_pos.ne']
    have h2 : 1 - (2 : ℝ) ^ k / n = ((n : ℝ) - (2 : ℝ) ^ k) / n := by
      field_simp [hnpos.ne']
    linarith
  have hk_ge : 1 ≤ k := Nat.log_pos (by decide) hn
  have hlog2_val : (6931471803 / 10000000000 : ℝ) < Real.log 2 := by
    linarith [Real.log_two_gt_d9]
  have hlog2_gt : (k : ℝ) * (6931471803 / 10000000000 : ℝ) < (k : ℝ) * Real.log 2 := by
    apply mul_lt_mul_of_pos_left hlog2_val
    exact_mod_cast (by omega : 0 < k)
  have hlog_lb : (k : ℝ) * (6931471803 / 10000000000 : ℝ) + ((n : ℝ) - (2 : ℝ) ^ k) / n <
      Real.log n := by
    linarith
  have hnat_n : ((10000000000 * n * v : ℕ) : ℝ) <
      ((2 * (k * 6931471803 * n + 10000000000 * (n - 2 ^ k)) * u : ℕ) : ℝ) := by
    exact_mod_cast hchk.2
  push_cast [Nat.cast_sub hchk.1] at hnat_n
  have hdiv : (v : ℝ) / u <
      2 * ((k : ℝ) * (6931471803 / 10000000000 : ℝ) + ((n : ℝ) - (2 : ℝ) ^ k) / n) := by
    rw [div_lt_iff₀ hupos]
    have h2 : 2 * ((k : ℝ) * (6931471803 / 10000000000 : ℝ) + ((n : ℝ) - (2 : ℝ) ^ k) / n) * u *
        (10000000000 * n) =
        2 * ((k : ℝ) * 6931471803 * n + 10000000000 * ((n : ℝ) - (2 : ℝ) ^ k)) * u := by
      field_simp [hnpos.ne']
    have h1 : (v : ℝ) * (10000000000 * n) = (10000000000 * n * v : ℝ) := by ring
    nlinarith [show (0 : ℝ) < 10000000000 * n by positivity]
  rw [hu, hv]
  linarith

private lemma sigma_div_lt_euler {m : ℕ} (hm : 2 ≤ m) :
    (ArithmeticFunction.sigma 1 m : ℝ) / m <
      ∏ p ∈ m.primeFactors, ((p : ℝ) / ((p : ℝ) - 1)) := by
  have hm0 : m ≠ 0 := by omega
  have hm_prod : (∏ p ∈ m.primeFactors, p ^ m.factorization p) = m := by
    rw [← Nat.support_factorization]
    exact Nat.prod_factorization_pow_eq_self hm0
  have hσ_prod : ArithmeticFunction.sigma 1 m =
      ∏ p ∈ m.primeFactors, ArithmeticFunction.sigma 1 (p ^ m.factorization p) := by
    conv_lhs => rw [← hm_prod]
    refine ArithmeticFunction.isMultiplicative_sigma.map_prod _ m.primeFactors ?_
    intro p hp q hq hpq
    exact ((Nat.coprime_primes (Nat.prime_of_mem_primeFactors hp)
      (Nat.prime_of_mem_primeFactors hq)).mpr hpq).pow _ _
  have hnum : (ArithmeticFunction.sigma 1 m : ℝ) =
      ∏ p ∈ m.primeFactors, (ArithmeticFunction.sigma 1 (p ^ m.factorization p) : ℝ) := by
    rw [hσ_prod, Nat.cast_prod]
  have hden : (m : ℝ) = ∏ p ∈ m.primeFactors, (p ^ m.factorization p : ℝ) := by
    conv_lhs => rw [← hm_prod]
    push_cast
    rfl
  have hcast : (ArithmeticFunction.sigma 1 m : ℝ) / m =
      ∏ p ∈ m.primeFactors, ((ArithmeticFunction.sigma 1 (p ^ m.factorization p) : ℝ) /
        (p ^ m.factorization p : ℝ)) := by
    rw [hnum, hden, Finset.prod_div_distrib]
  rw [hcast]
  have hne : m.primeFactors.Nonempty := by
    obtain ⟨p, hp, hpd⟩ := Nat.exists_prime_and_dvd (by omega : m ≠ 1)
    exact ⟨p, Nat.mem_primeFactors.mpr ⟨hp, hpd, hm0⟩⟩
  refine Finset.prod_lt_prod_of_nonempty ?_ ?_ hne
  · intro p hp
    have hp_prime := Nat.prime_of_mem_primeFactors hp
    have hpe_pos : (0 : ℝ) < (p : ℝ) ^ m.factorization p := by
      have : (0 : ℝ) < p := by exact_mod_cast hp_prime.pos
      positivity
    have hσ_pos : (0 : ℝ) < (ArithmeticFunction.sigma 1 (p ^ m.factorization p) : ℝ) := by
      rw [ArithmeticFunction.sigma_apply_prime_pow hp_prime]
      have h0 : 1 ≤ ∑ j ∈ Finset.range (m.factorization p + 1), p ^ (j * 1) := by
        have hmem : 0 ∈ Finset.range (m.factorization p + 1) := Finset.mem_range.mpr (by omega)
        have hle := Finset.single_le_sum (f := fun j => p ^ (j * 1)) (fun _ _ => by positivity) hmem
        simpa using hle
      exact_mod_cast h0
    exact div_pos hσ_pos hpe_pos
  · intro p hp
    have hp_prime := Nat.prime_of_mem_primeFactors hp
    have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast hp_prime.two_le
    have hp_sub : (0 : ℝ) < (p : ℝ) - 1 := by linarith
    have hpe_pos : (0 : ℝ) < (p : ℝ) ^ m.factorization p := by positivity
    rw [ArithmeticFunction.sigma_apply_prime_pow hp_prime]
    simp only [mul_one]
    have hgeom : (∑ j ∈ Finset.range (m.factorization p + 1), (p : ℝ) ^ j) * ((p : ℝ) - 1) =
        (p : ℝ) ^ (m.factorization p + 1) - 1 := geom_sum_mul _ _
    have hlt_mul : (∑ j ∈ Finset.range (m.factorization p + 1), (p : ℝ) ^ j) * ((p : ℝ) - 1) <
        (p : ℝ) * (p : ℝ) ^ m.factorization p := by
      rw [hgeom, pow_succ']
      linarith
    push_cast
    rw [div_lt_div_iff₀ hpe_pos hp_sub]
    nlinarith

def H1 : Prop :=
  ∀ n : ℕ, 55 < n → 2 ∣ a n →
    ∏ p ∈ (a n).primeFactors, ((p : ℝ) / ((p : ℝ) - 1)) < 2 * Real.log n

def H2 : Prop :=
  ∀ n : ℕ, 55 < n → ¬ 2 ∣ a n →
    ∏ p ∈ (a n).primeFactors, ((p : ℝ) / ((p : ℝ) - 1)) < 2 * Real.log n

theorem main : H1 → H2 → OMA.R_oeis_a007497_R1.H2 := by
  intro h1 h2 n hn
  by_cases hle : n ≤ 55
  · have hget := seq_getD (n - 1) (by omega)
    have hs := small_hi
    rw [List.all_eq_true] at hs
    have hok := hs (n - 2) (List.mem_range.mpr (by omega))
    dsimp only at hok
    rw [decide_eq_true_eq, show n - 2 + 2 = n by omega, show n - 2 + 1 = n - 1 by omega] at hok
    rw [show n - 1 + 1 = n by omega, show n - 1 + 2 = n + 1 by omega] at hget
    exact small_hi_sound hn hle hget.1 hget.2 hok
  · have hn55 : 55 < n := by omega
    obtain ⟨k, hk⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
    have ha_eq : a (n + 1) = ArithmeticFunction.sigma 1 (a n) := by
      rw [hk]; rfl
    have hup := sigma_div_lt_euler (a_ge_two n)
    rw [← ha_eq] at hup
    by_cases h2d : 2 ∣ a n
    · exact lt_trans hup (h1 n hn55 h2d)
    · exact lt_trans hup (h2 n hn55 h2d)

end OMA.R_oeis_a007497_R1_H2_R1
