import OMAReductions.R_oeis_a368825_R1

-- Step oeis-a368825.R1.H1: hypothesis H1 of reduction oeis-a368825.R1
-- Credit: @absane

/-!
Kernel-checked computation of `a 1, …, a 16001`. A verified trial-division routine `pfC` computes
the powerfree part (`pf` is multiplicative on coprime factors, and `pf (p ^ e) = p` or `1`), and
`scan` walks the recurrence `a (n + 1) = pf (a n + (n + 1))` in eight chunks of 2000 steps,
checking a list of first occurrences `(m, n)` with `a n = m`. Every squarefree `m ≤ 300` occurs
(the last one, `206`, at `n = 15808`); non-squarefree `m` are excluded by a divisor `d * d ∣ m`.
-/

namespace OMA.A368825H1

open OMA.S_oeis_a368825

theorem pf_eq (k : ℕ) : pf k = ∏ p ∈ k.primeFactors, if k.factorization p = 1 then p else 1 := by
  unfold pf; rw [Finset.prod_filter]

theorem not_dvd_of_coprime {a b p : ℕ} (h : a.Coprime b) (hp : p.Prime) (ha : p ∣ a) :
    ¬ p ∣ b := fun hb => by
  have := Nat.dvd_gcd ha hb
  rw [h] at this
  exact hp.one_lt.ne' (Nat.dvd_one.mp this)

theorem pf_mul {a b : ℕ} (ha : a ≠ 0) (hb : b ≠ 0) (h : a.Coprime b) :
    pf (a * b) = pf a * pf b := by
  rw [pf_eq, pf_eq, pf_eq, Nat.Coprime.primeFactors_mul h,
    Finset.prod_union h.disjoint_primeFactors]
  congr 1
  · refine Finset.prod_congr rfl fun p hp => ?_
    obtain ⟨hpp, hpa, -⟩ := Nat.mem_primeFactors.mp hp
    rw [Nat.factorization_mul ha hb, Finsupp.add_apply,
      Nat.factorization_eq_zero_of_not_dvd (not_dvd_of_coprime h hpp hpa), add_zero]
  · refine Finset.prod_congr rfl fun p hp => ?_
    obtain ⟨hpp, hpb, -⟩ := Nat.mem_primeFactors.mp hp
    rw [Nat.factorization_mul ha hb, Finsupp.add_apply,
      Nat.factorization_eq_zero_of_not_dvd (not_dvd_of_coprime h.symm hpp hpb), zero_add]

theorem pf_prime_pow {p e : ℕ} (hp : p.Prime) (he : e ≠ 0) :
    pf (p ^ e) = if e = 1 then p else 1 := by
  rw [pf_eq, Nat.primeFactors_prime_pow he hp, Finset.prod_singleton, Nat.factorization_pow]
  simp [hp.factorization_self]

theorem pf_one : pf 1 = 1 := by simp [pf]

theorem pf_prime {p : ℕ} (hp : p.Prime) : pf p = p := by
  have := pf_prime_pow hp one_ne_zero
  rwa [pow_one, if_pos rfl] at this

def nxt (d : ℕ) : ℕ := if d = 2 then 3 else d + 2

def strip (d : ℕ) : ℕ → ℕ → ℕ × ℕ
  | 0, k => (0, k)
  | f + 1, k => if k % d = 0 then ((strip d f (k / d)).1 + 1, (strip d f (k / d)).2) else (0, k)

/-- The powerfree part of `k`, given that no prime below `d` divides `k` (fuelled). -/
def pfC : ℕ → ℕ → ℕ → Option ℕ
  | 0, _, _ => none
  | f + 1, k, d =>
    if k = 1 then some 1
    else if k < d * d then some k
    else if k % d = 0 then
      if d ^ (strip d 20 k).1 * (strip d 20 k).2 = k ∧ (strip d 20 k).2 % d ≠ 0 then
        (pfC f (strip d 20 k).2 (nxt d)).map (fun v => (if (strip d 20 k).1 = 1 then d else 1) * v)
      else none
    else pfC f k (nxt d)

theorem nxt_inv {d q : ℕ} (hd : d = 2 ∨ d % 2 = 1) (h2 : 2 ≤ d) (hq : q.Prime) (hlt : q < nxt d)
    (hne : q ≠ d) : q < d := by
  unfold nxt at hlt
  split_ifs at hlt with h
  · have := hq.two_le; omega
  · by_contra hc
    have hq1 : q = d + 1 := by omega
    have := hq.eq_one_or_self_of_dvd 2 (Nat.dvd_of_mod_eq_zero (by omega))
    omega

theorem nxt_ok {d : ℕ} (hd : d = 2 ∨ d % 2 = 1) (h2 : 2 ≤ d) :
    2 ≤ nxt d ∧ (nxt d = 2 ∨ nxt d % 2 = 1) := by
  unfold nxt; split_ifs <;> omega

theorem pfC_spec : ∀ f k d v, pfC f k d = some v → 0 < k → 2 ≤ d → (d = 2 ∨ d % 2 = 1) →
    (∀ q, q.Prime → q < d → ¬ q ∣ k) → pf k = v
  | 0, k, d, v, h, _, _, _, _ => by simp [pfC] at h
  | f + 1, k, d, v, h, hk, hd2, hdp, hinv => by
    simp only [pfC] at h
    split at h
    · rename_i h1; subst h1; cases h; exact pf_one
    rename_i h1
    split at h
    · rename_i h2
      cases h
      have hpr : k.Prime := by
        by_contra hnp
        have hm := Nat.minFac_sq_le_self hk hnp
        have hmp := Nat.minFac_prime h1
        have hge : d ≤ k.minFac := by
          by_contra hc
          exact hinv _ hmp (by omega) (Nat.minFac_dvd k)
        have : d * d ≤ k.minFac ^ 2 := by rw [sq]; exact Nat.mul_le_mul hge hge
        omega
      exact pf_prime hpr
    split at h
    · rename_i h2 h3
      split at h
      swap
      · cases h
      rename_i h4
      obtain ⟨heq, hr⟩ := h4
      set e := (strip d 20 k).1
      set r := (strip d 20 k).2
      have hdp' : d.Prime := by
        by_contra hnp
        have hlt := (Nat.not_prime_iff_minFac_lt hd2).mp hnp
        exact hinv _ (Nat.minFac_prime (by omega)) hlt
          ((Nat.minFac_dvd d).trans (Nat.dvd_of_mod_eq_zero h3))
      have he : e ≠ 0 := by
        intro he0
        rw [he0, pow_zero, one_mul] at heq
        rw [heq] at hr
        exact hr h3
      have hr0 : r ≠ 0 := by
        intro h0; rw [h0, mul_zero] at heq; omega
      obtain ⟨v0, hv0, rfl⟩ := Option.map_eq_some_iff.mp h
      have hrd : ¬ d ∣ r := fun hd => hr (Nat.mod_eq_zero_of_dvd hd)
      have hrec := pfC_spec f r (nxt d) v0 hv0 (Nat.pos_of_ne_zero hr0) (nxt_ok hdp hd2).1
        (nxt_ok hdp hd2).2 (fun q hq hlt hqr => by
          by_cases hqd : q = d
          · subst hqd; exact hrd hqr
          · exact hinv q hq (nxt_inv hdp hd2 hq hlt hqd)
              (hqr.trans ⟨d ^ e, by rw [← heq, mul_comm]⟩))
      rw [← heq, pf_mul (pow_ne_zero _ hdp'.ne_zero) hr0
        (Nat.Coprime.pow_left _ ((Nat.Prime.coprime_iff_not_dvd hdp').mpr hrd)),
        pf_prime_pow hdp' he, hrec]
    · rename_i h2 h3
      exact pfC_spec f k (nxt d) v h hk (nxt_ok hdp hd2).1 (nxt_ok hdp hd2).2 (fun q hq hlt hqk => by
        by_cases hqd : q = d
        · subst hqd; exact h3 (Nat.mod_eq_zero_of_dvd hqk)
        · exact hinv q hq (nxt_inv hdp hd2 hq hlt hqd) hqk)

theorem a_succ {n : ℕ} (hn : 1 ≤ n) : a (n + 1) = pf (a n + (n + 1)) := by
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
  exact a.eq_3 k

def scan : ℕ → ℕ → ℕ → List (ℕ × ℕ) → Option (ℕ × List (ℕ × ℕ))
  | 0, _, v, L => some (v, L)
  | f + 1, n, v, L =>
    match pfC 400 (v + (n + 1)) 2 with
    | none => none
    | some w =>
      match L with
      | [] => scan f (n + 1) w []
      | (m, k) :: L' =>
        if k = n + 1 then (if m = w then scan f (n + 1) w L' else none) else scan f (n + 1) w L

theorem scan_spec : ∀ f n v L v' L', scan f n v L = some (v', L') → 1 ≤ n → a n = v →
    a (n + f) = v' ∧ ∀ p ∈ L, p ∈ L' ∨ a p.2 = p.1
  | 0, n, v, L, v', L', h, _, hv => by
    simp only [scan, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    exact ⟨hv, fun p hp => Or.inl hp⟩
  | f + 1, n, v, L, v', L', h, hn, hv => by
    simp only [scan] at h
    split at h
    · cases h
    · rename_i w hw
      have hstep : a (n + 1) = w := by
        rw [a_succ hn, hv]
        exact pfC_spec 400 _ 2 w hw (by omega) le_rfl (Or.inl rfl)
          (fun q hq hlt _ => by have := hq.two_le; omega)
      have e : n + (f + 1) = n + 1 + f := by omega
      split at h
      · obtain ⟨h1, h2⟩ := scan_spec f (n + 1) w [] v' L' h (by omega) hstep
        exact ⟨e ▸ h1, fun p hp => by simp at hp⟩
      · rename_i m k L'' 
        split_ifs at h with hk hm
        · obtain ⟨h1, h2⟩ := scan_spec f (n + 1) w L'' v' L' h (by omega) hstep
          refine ⟨e ▸ h1, fun p hp => ?_⟩
          rcases List.mem_cons.mp hp with rfl | hp
          · right; simp only; rw [hk, hm]; exact hstep
          · exact h2 p hp
        · obtain ⟨h1, h2⟩ := scan_spec f (n + 1) w ((m, k) :: L'') v' L' h (by omega) hstep
          exact ⟨e ▸ h1, h2⟩

theorem chunk {f n v L v'} (h : scan f n v L = some (v', [])) (hn : 1 ≤ n) (hv : a n = v) :
    a (n + f) = v' ∧ ∀ p ∈ L, a p.2 = p.1 := by
  obtain ⟨h1, h2⟩ := scan_spec f n v L v' [] h hn hv
  exact ⟨h1, fun p hp => (h2 p hp).resolve_left (by simp)⟩
def L0 : List (ℕ × ℕ) := [(3, 2), (6, 3), (10, 4), (15, 5), (21, 6), (7, 7), (13, 10), (17, 16), (34, 17), (42, 21), (26, 25), (5, 27), (33, 28), (62, 29), (23, 30), (2, 31), (67, 33), (101, 34), (53, 36), (82, 40), (123, 41), (165, 42), (57, 44), (102, 45), (37, 46), (69, 48), (118, 49), (106, 53), (71, 56), (59, 58), (178, 60), (239, 61), (91, 63), (155, 64), (55, 65), (85, 68), (154, 69), (78, 71), (79, 73), (11, 76), (89, 78), (182, 81), (29, 83), (113, 84), (22, 85), (274, 92), (139, 95), (235, 96), (83, 97), (181, 98), (35, 99), (133, 104), (238, 105), (43, 106), (114, 108), (223, 109), (149, 112), (262, 113), (47, 114), (179, 120), (31, 123), (161, 126), (129, 128), (258, 129), (97, 130), (73, 138), (193, 140), (119, 142), (211, 147), (127, 149), (277, 150), (107, 151), (259, 152), (103, 153), (257, 154), (19, 158), (163, 161), (209, 166), (215, 168), (173, 170), (271, 174), (185, 184), (41, 193), (227, 202), (229, 216), (58, 220), (253, 222), (226, 225), (285, 232), (282, 235), (77, 239), (266, 255), (293, 258), (213, 262), (267, 266), (159, 282), (291, 285), (290, 289), (145, 290), (109, 291), (247, 294), (167, 302), (86, 304), (251, 307), (217, 309), (46, 312), (105, 337), (87, 343), (221, 373), (237, 418), (197, 443), (142, 448), (115, 459), (263, 470), (134, 472), (255, 511), (61, 542), (151, 543), (39, 547), (299, 639), (143, 705), (187, 725), (205, 727), (137, 755), (66, 757), (214, 771), (269, 779), (203, 794), (14, 816), (241, 857), (190, 883), (231, 921), (218, 928), (283, 971), (265, 991), (249, 994), (51, 1010), (157, 1051), (287, 1074), (201, 1171), (219, 1187), (131, 1198), (158, 1217), (233, 1291), (146, 1312), (95, 1317), (298, 1321), (70, 1375), (166, 1384), (74, 1416), (191, 1492), (273, 1581), (122, 1703), (194, 1716), (202, 1776), (30, 1813), (183, 1942), (177, 1948), (110, 1951), (199, 1992)]
def L1 : List (ℕ × ℕ) := [(230, 2069), (38, 2187), (195, 2243), (281, 2380), (246, 2701), (222, 2728), (130, 3121), (65, 3126), (286, 3241), (94, 3683), (295, 3774), (170, 3803)]
def L2 : List (ℕ × ℕ) := [(174, 4288), (254, 4699), (111, 5228)]
def L3 : List (ℕ × ℕ) := [(138, 6068)]
def L4 : List (ℕ × ℕ) := [(186, 9729)]
def L5 : List (ℕ × ℕ) := [(141, 11701)]
def L6 : List (ℕ × ℕ) := [(278, 12160)]
def L7 : List (ℕ × ℕ) := [(93, 15464), (210, 15499), (206, 15808)]
theorem s0 : scan 2000 1 1 L0 = some (7030, []) := by decide +kernel
theorem s1 : scan 2000 2001 7030 L1 = some (8002, []) := by decide +kernel
theorem s2 : scan 2000 4001 8002 L2 = some (397, []) := by decide +kernel
theorem s3 : scan 2000 6001 397 L3 = some (3001, []) := by decide +kernel
theorem s4 : scan 2000 8001 3001 L4 = some (37507, []) := by decide +kernel
theorem s5 : scan 2000 10001 37507 L5 = some (31830, []) := by decide +kernel
theorem s6 : scan 2000 12001 31830 L6 = some (68371, []) := by decide +kernel
theorem s7 : scan 2000 14001 68371 L7 = some (1051, []) := by decide +kernel

theorem a_one : a 1 = 1 := a.eq_2

def Lall : List (ℕ × ℕ) := (1, 1) :: (L0 ++ L1 ++ L2 ++ L3 ++ L4 ++ L5 ++ L6 ++ L7)

theorem all_ok : ∀ p ∈ Lall, a p.2 = p.1 := by
  obtain ⟨e0, h0⟩ := chunk s0 le_rfl a_one
  obtain ⟨e1, h1⟩ := chunk s1 (by norm_num) e0
  obtain ⟨e2, h2⟩ := chunk s2 (by norm_num) e1
  obtain ⟨e3, h3⟩ := chunk s3 (by norm_num) e2
  obtain ⟨e4, h4⟩ := chunk s4 (by norm_num) e3
  obtain ⟨e5, h5⟩ := chunk s5 (by norm_num) e4
  obtain ⟨e6, h6⟩ := chunk s6 (by norm_num) e5
  obtain ⟨_, h7⟩ := chunk s7 (by norm_num) e6
  intro p hp
  simp only [Lall, List.mem_cons, List.mem_append] at hp
  rcases hp with rfl | ((((((hp | hp) | hp) | hp) | hp) | hp) | hp) | hp
  · exact a_one
  exacts [h0 p hp, h1 p hp, h2 p hp, h3 p hp, h4 p hp, h5 p hp, h6 p hp, h7 p hp]

def nsq (m : ℕ) : Bool := (List.range 18).any (fun d => Nat.ble 2 d && m % (d * d) == 0)

def cov (m : ℕ) : Bool := Lall.any (fun p => p.1 == m && Nat.ble 1 p.2)

theorem table : ∀ m, m < 301 → 0 < m → (nsq m || cov m) = true := by decide +kernel

end OMA.A368825H1

open OMA.A368825H1 in
theorem OMA.solution : OMA.R_oeis_a368825_R1.H1 := by
  intro m hm hm0 hsq
  have ht := table m (by omega) hm0
  simp only [Bool.or_eq_true] at ht
  rcases ht with h | h
  · exfalso
    simp only [nsq, List.any_eq_true, List.mem_range, Bool.and_eq_true, Nat.ble_eq,
      beq_iff_eq] at h
    obtain ⟨d, -, hd2, hdm⟩ := h
    have := hsq d (Nat.dvd_of_mod_eq_zero hdm)
    rw [Nat.isUnit_iff] at this
    omega
  · simp only [cov, List.any_eq_true, Bool.and_eq_true, beq_iff_eq, Nat.ble_eq] at h
    obtain ⟨p, hp, hpm, hp1⟩ := h
    exact ⟨p.2, hp1, (all_ok p hp).trans hpm⟩