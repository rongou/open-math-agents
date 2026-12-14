import OMAReductions.R_oeis_a086550_R1

-- Credit: @sashaMSU

namespace A086550Certificates

private abbrev Factors := List (ℕ × ℕ)

private def value (fs : Factors) : ℕ := (fs.map (fun (p, e) => p ^ e)).prod

private def divisorCount (fs : Factors) : ℕ := (fs.map (fun (_, e) => e + 1)).prod

private def primeCheck (p : ℕ) : Bool := decide (2 ≤ p) && (p.minFac == p)

private theorem primeCheck_sound {p : ℕ} (h : primeCheck p = true) : p.Prime := by
  simpa [primeCheck, Nat.prime_def_minFac] using h

private def factorsCheck (fs : Factors) : Bool :=
  decide (fs.map Prod.fst).Nodup && fs.all (fun f => primeCheck f.1)

private theorem coprime_value (p : ℕ) (hp : p.Prime) (fs : Factors)
    (primes : ∀ f ∈ fs, f.1.Prime) (different : ∀ f ∈ fs, p ≠ f.1) :
    p.Coprime (value fs) := by
  induction fs with
  | nil => simp [value]
  | cons f fs ih =>
    have hpf : p.Coprime f.1 := (Nat.coprime_primes hp (primes f (by simp))).mpr
      (different f (by simp))
    have hrest := ih (fun g hg => primes g (List.mem_cons_of_mem _ hg))
      (fun g hg => different g (List.mem_cons_of_mem _ hg))
    exact (hpf.pow_right f.2).mul_right hrest

private theorem divisorCount_correct (fs : Factors)
    (primes : ∀ f ∈ fs, f.1.Prime) (distinct : (fs.map Prod.fst).Nodup) :
    (value fs).divisors.card = divisorCount fs := by
  induction fs with
  | nil => simp [value, divisorCount]
  | cons f fs ih =>
    obtain ⟨headDistinct, tailDistinct⟩ := List.nodup_cons.mp distinct
    have hp := primes f (by simp)
    have tailPrimes (g : ℕ × ℕ) (hg : g ∈ fs) : g.1.Prime :=
      primes g (List.mem_cons_of_mem _ hg)
    have hcop := coprime_value f.1 hp fs tailPrimes (by
      intro g hg heq
      apply headDistinct
      rw [heq]
      exact List.mem_map_of_mem hg)
    have hpow : (f.1 ^ f.2).divisors.card = f.2 + 1 := by
      rw [← ArithmeticFunction.sigma_zero_apply, ArithmeticFunction.sigma_zero_apply_prime_pow hp]
    change (f.1 ^ f.2 * value fs).divisors.card = (f.2 + 1) * divisorCount fs
    rw [(hcop.pow_left f.2).card_divisors_mul, hpow, ih tailPrimes tailDistinct]

private theorem factorsCheck_sound {fs : Factors} (h : factorsCheck fs = true) :
    (value fs).divisors.card = divisorCount fs := by
  simp only [factorsCheck, Bool.and_eq_true, decide_eq_true_eq] at h
  exact divisorCount_correct fs (fun f hf => primeCheck_sound (List.all_eq_true.mp h.2 f hf)) h.1

private abbrev Certificate := Factors × Factors

/-- The product of the first factorization is one more than the product of the second. -/
private def checkPair (n : ℕ) (r : Certificate) : Bool :=
  (factorsCheck r.1 && factorsCheck r.2) &&
    decide (2 ≤ value r.1 ∧ value r.2 + 1 = value r.1 ∧
      divisorCount r.1 = divisorCount r.2 + n)

private theorem checkPair_sound {n : ℕ} {r : Certificate} (h : checkPair n r = true) :
    ∃ k : ℕ, 2 ≤ k ∧ k.divisors.card = (k - 1).divisors.card + n := by
  simp only [checkPair, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨hFirst, hSecond⟩, hMin, hStep, hCount⟩ := h
  refine ⟨value r.1, hMin, ?_⟩
  have hm : value r.1 - 1 = value r.2 := by omega
  rw [hm, factorsCheck_sound hFirst, factorsCheck_sound hSecond, hCount]

private def checkRows (start : ℕ) : List Certificate → Bool
  | [] => true
  | r :: rs => checkPair start r && checkRows (start + 1) rs

private theorem checkRows_sound {rows : List Certificate} {start j : ℕ} (hj : j < rows.length)
    (h : checkRows start rows = true) :
    ∃ k : ℕ, 2 ≤ k ∧ k.divisors.card = (k - 1).divisors.card + (start + j) := by
  induction rows generalizing start j with
  | nil => simp at hj
  | cons r rs ih =>
    rw [checkRows, Bool.and_eq_true] at h
    obtain ⟨h0, hTail⟩ := h
    cases j with
    | zero => simpa using checkPair_sound h0
    | succ j =>
      have hj' : j < rs.length := by simpa using hj
      simpa [Nat.add_assoc, Nat.add_comm 1 j] using ih hj' hTail

/-- Factorizations of the consecutive witnesses in the OEIS A086550 b-file
(https://oeis.org/A086550/b086550.txt), compiled by Giovanni Resta with initial data from
Donovan Johnson. -/
private def witnesses : List Certificate :=
  [([(3, 1)], [(2, 1)]),
   ([(2, 1)], []),
   ([(2, 1), (3, 1)], [(5, 1)]),
   ([(2, 1), (5, 2)], [(7, 2)]),
   ([(2, 2), (3, 1)], [(11, 1)]),
   ([(2, 2), (3, 2)], [(5, 1), (7, 1)]),
   ([(2, 3), (3, 1)], [(23, 1)]),
   ([(2, 4), (5, 2)], [(3, 1), (7, 1), (19, 1)]),
   ([(2, 4), (3, 1)], [(47, 1)]),
   ([(2, 1), (5, 2), (37, 1)], [(43, 2)]),
   ([(2, 2), (3, 1), (5, 1)], [(59, 1)]),
   ([(2, 4), (3, 2)], [(11, 1), (13, 1)]),
   ([(2, 3), (3, 1), (5, 1)], [(7, 1), (17, 1)]),
   ([(2, 6), (5, 2)], [(3, 1), (13, 1), (41, 1)]),
   ([(2, 3), (3, 1), (7, 1)], [(167, 1)]),
   ([(2, 6), (3, 2)], [(5, 2), (23, 1)]),
   ([(2, 2), (3, 2), (5, 1)], [(179, 1)]),
   ([(2, 4), (3, 4)], [(5, 1), (7, 1), (37, 1)]),
   ([(2, 4), (3, 1), (5, 1)], [(239, 1)]),
   ([(2, 2), (3, 2), (11, 2)], [(5, 1), (13, 1), (67, 1)]),
   ([(2, 1), (3, 2), (5, 1), (7, 1)], [(17, 1), (37, 1)]),
   ([(2, 8), (3, 2)], [(7, 2), (47, 1)]),
   ([(2, 3), (3, 2), (5, 1)], [(359, 1)]),
   ([(2, 2), (3, 2), (5, 2)], [(29, 1), (31, 1)]),
   ([(2, 6), (3, 1), (5, 1)], [(7, 1), (137, 1)]),
   ([(2, 10), (3, 2)], [(5, 1), (19, 1), (97, 1)]),
   ([(2, 4), (3, 2), (7, 1)], [(19, 1), (53, 1)]),
   ([(2, 6), (5, 4)], [(3, 1), (67, 1), (199, 1)]),
   ([(2, 4), (3, 2), (5, 1)], [(719, 1)]),
   ([(2, 8), (3, 4)], [(5, 1), (11, 1), (13, 1), (29, 1)]),
   ([(2, 3), (3, 1), (5, 1), (7, 1)], [(839, 1)]),
   ([(2, 6), (3, 4)], [(71, 1), (73, 1)]),
   ([(2, 3), (3, 2), (5, 2)], [(7, 1), (257, 1)]),
   ([(2, 6), (3, 6)], [(5, 1), (7, 1), (31, 1), (43, 1)]),
   ([(2, 2), (3, 2), (5, 1), (7, 1)], [(1259, 1)]),
   ([(2, 12), (3, 2)], [(191, 1), (193, 1)]),
   ([(2, 4), (3, 1), (5, 1), (7, 1)], [(23, 1), (73, 1)]),
   ([(2, 4), (3, 2), (7, 2)], [(5, 1), (17, 1), (83, 1)]),
   ([(2, 4), (3, 3), (7, 1)], [(3023, 1)]),
   ([(2, 1), (5, 2), (13, 1), (37, 1), (41, 1)], [(3, 2), (331, 2)]),
   ([(2, 6), (3, 2), (5, 1)], [(2879, 1)]),
   ([(2, 4), (3, 2), (5, 2)], [(59, 1), (61, 1)]),
   ([(2, 4), (3, 4), (5, 1)], [(11, 1), (19, 1), (31, 1)]),
   ([(2, 10), (3, 4)], [(7, 1), (17, 2), (41, 1)]),
   ([(2, 3), (3, 2), (5, 1), (7, 1)], [(11, 1), (229, 1)]),
   ([(2, 6), (5, 2), (11, 2)], [(3, 2), (7, 2), (439, 1)]),
   ([(2, 5), (3, 1), (5, 1), (7, 1)], [(3359, 1)]),
   ([(2, 6), (3, 2), (19, 2)], [(5, 1), (7, 1), (13, 1), (457, 1)]),
   ([(2, 6), (3, 3), (7, 1)], [(5, 1), (41, 1), (59, 1)]),
   ([(2, 8), (5, 2), (7, 2)], [(3, 1), (11, 1), (13, 1), (17, 1), (43, 1)]),
   ([(2, 5), (3, 2), (5, 2)], [(23, 1), (313, 1)]),
   ([(2, 6), (3, 2), (5, 2)], [(7, 1), (11, 2), (17, 1)]),
   ([(2, 2), (3, 2), (5, 2), (7, 1)], [(6299, 1)]),
   ([(2, 12), (3, 4)], [(5, 2), (23, 1), (577, 1)]),
   ([(2, 6), (3, 1), (5, 1), (7, 1)], [(6719, 1)]),
   ([(2, 6), (3, 2), (11, 2)], [(5, 1), (53, 1), (263, 1)]),
   ([(2, 4), (3, 1), (5, 2), (7, 1)], [(37, 1), (227, 1)]),
   ([(2, 6), (3, 2), (7, 2)], [(13, 2), (167, 1)]),
   ([(2, 4), (3, 2), (5, 1), (7, 1)], [(5039, 1)]),
   ([(2, 2), (3, 6), (5, 2)], [(269, 1), (271, 1)]),
   ([(2, 3), (3, 1), (5, 1), (7, 1), (13, 1)], [(61, 1), (179, 1)]),
   ([(2, 8), (3, 2), (13, 2)], [(5, 4), (7, 1), (89, 1)]),
   ([(2, 3), (3, 3), (5, 1), (7, 1)], [(7559, 1)]),
   ([(2, 4), (5, 4), (19, 2)], [(3, 2), (211, 1), (1901, 1)]),
   ([(2, 5), (3, 2), (5, 1), (17, 1)], [(7, 1), (13, 1), (269, 1)]),
   ([(2, 8), (3, 2), (17, 2)], [(5, 1), (19, 1), (43, 1), (163, 1)]),
   ([(2, 5), (3, 2), (7, 1), (11, 1)], [(5, 2), (887, 1)]),
   ([(2, 4), (3, 4), (7, 2)], [(11, 1), (23, 1), (251, 1)]),
   ([(2, 3), (3, 2), (5, 2), (7, 1)], [(43, 1), (293, 1)]),
   ([(2, 8), (3, 2), (11, 2)], [(17, 1), (23, 2), (31, 1)]),
   ([(2, 5), (3, 2), (5, 1), (7, 1)], [(10079, 1)]),
   ([(2, 4), (3, 4), (5, 2)], [(179, 1), (181, 1)]),
   ([(2, 4), (3, 3), (7, 1), (11, 1)], [(29, 1), (31, 1), (37, 1)]),
   ([(2, 2), (3, 2), (5, 2), (7, 2)], [(11, 1), (19, 1), (211, 1)]),
   ([(2, 7), (3, 4), (7, 1)], [(5, 2), (2903, 1)]),
   ([(2, 10), (3, 2), (29, 2)], [(5, 1), (11, 2), (23, 1), (557, 1)]),
   ([(2, 4), (3, 3), (5, 1), (7, 1)], [(13, 1), (1163, 1)]),
   ([(2, 8), (3, 2), (5, 2)], [(239, 1), (241, 1)]),
   ([(2, 4), (3, 1), (5, 1), (7, 1), (13, 1)], [(21839, 1)]),
   ([(3, 4), (5, 2), (7, 2), (13, 2)], [(2, 13), (23, 1), (89, 1)]),
   ([(2, 6), (3, 2), (5, 1), (7, 1)], [(19, 1), (1061, 1)]),
   ([(2, 6), (3, 2), (7, 4)], [(5, 2), (11, 1), (47, 1), (107, 1)]),
   ([(2, 6), (3, 1), (5, 2), (7, 1)], [(33599, 1)]),
   ([(2, 10), (3, 2), (11, 2)], [(5, 1), (7, 1), (151, 1), (211, 1)]),
   ([(2, 2), (3, 4), (5, 2), (7, 1)], [(31, 2), (59, 1)]),
   ([(2, 12), (7, 2), (11, 2)], [(3, 1), (13, 1), (31, 1), (53, 1), (379, 1)]),
   ([(2, 4), (3, 2), (5, 2), (7, 1)], [(113, 1), (223, 1)]),
   ([(2, 6), (3, 4), (17, 2)], [(5, 2), (7, 2), (1223, 1)]),
   ([(2, 3), (3, 2), (5, 1), (7, 1), (13, 1)], [(17, 1), (41, 1), (47, 1)]),
   ([(2, 6), (3, 4), (11, 2)], [(7, 1), (13, 1), (61, 1), (113, 1)]),
   ([(2, 3), (3, 2), (5, 1), (7, 1), (23, 1)], [(11, 2), (479, 1)]),
   ([(2, 10), (3, 2), (5, 2)], [(13, 1), (37, 1), (479, 1)]),
   ([(2, 3), (3, 2), (5, 1), (7, 1), (11, 1)], [(53, 1), (523, 1)]),
   ([(2, 4), (3, 6), (5, 2)], [(7, 2), (11, 1), (541, 1)]),
   ([(2, 3), (3, 3), (5, 2), (7, 1)], [(37799, 1)]),
   ([(2, 4), (5, 2), (7, 2), (11, 2)], [(3, 4), (19, 1), (23, 1), (67, 1)]),
   ([(2, 4), (3, 4), (5, 1), (7, 1)], [(67, 1), (677, 1)]),
   ([(2, 6), (3, 4), (7, 2)], [(5, 1), (101, 1), (503, 1)]),
   ([(2, 4), (3, 4), (5, 1), (13, 1)], [(84239, 1)]),
   ([(2, 6), (3, 4), (5, 2)], [(19, 2), (359, 1)]),
   ([(2, 5), (3, 2), (5, 2), (13, 1)], [(11, 1), (67, 1), (127, 1)]),
   ([(2, 6), (3, 2), (5, 4)], [(599, 1), (601, 1)]),
   ([(2, 2), (3, 2), (5, 2), (7, 1), (11, 1)], [(23, 2), (131, 1)]),
   ([(2, 4), (3, 2), (11, 2), (13, 2)], [(5, 1), (7, 3), (17, 1), (101, 1)]),
   ([(2, 5), (3, 2), (5, 2), (7, 1)], [(101, 1), (499, 1)]),
   ([(2, 12), (3, 2), (5, 2)], [(7, 1), (31, 2), (137, 1)]),
   ([(2, 2), (3, 2), (5, 2), (7, 1), (13, 1)], [(81899, 1)])]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
private theorem witnesses_check : checkRows 0 witnesses = true := by decide +kernel

/-- The factorization certificates cover all indices from 0 to 106 inclusive. -/
theorem finiteBlock (n : ℕ) (hn : n ≤ 106) :
    ∃ k : ℕ, 2 ≤ k ∧ k.divisors.card = (k - 1).divisors.card + n := by
  have hLen : witnesses.length = 107 := by decide +kernel
  have hIndex : n < witnesses.length := by omega
  simpa using checkRows_sound hIndex witnesses_check

end A086550Certificates

theorem OMA.solution : OMA.R_oeis_a086550_R1.H1 :=
  A086550Certificates.finiteBlock
