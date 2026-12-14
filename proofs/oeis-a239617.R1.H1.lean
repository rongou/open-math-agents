import OMAReductions.R_oeis_a239617_R1

/-!
Finite witness certificate for A239617.
Independent computation with kernel-checked certificates.
Mathlib dependencies are distributed under Apache-2.0.
-/

namespace A239617Certificate

private def trial (x : ℕ) : ℕ → ℕ → Bool
  | 0, d => decide (x < d * d)
  | f + 1, d =>
      if x < d * d then true
      else if x % d = 0 then false
      else trial x f (d + 1)

private theorem trialSound (x fuel d : ℕ)
    (h : trial x fuel d = true) :
    ∀ k : ℕ, d ≤ k → k * k ≤ x → ¬ k ∣ x := by
  induction fuel generalizing d with
  | zero =>
      intro k hk hs
      have hh : x < d * d := by
        simpa only [trial, decide_eq_true_eq] using h
      have hm := Nat.mul_self_le_mul_self hk
      exfalso
      omega
  | succ fuel ih =>
      intro k hk hs
      by_cases hlt : x < d * d
      · have hm := Nat.mul_self_le_mul_self hk
        exfalso
        omega
      · by_cases hz : x % d = 0
        · simp [trial, hlt, hz] at h
        · have ht : trial x fuel (d + 1) = true := by
            simpa only [trial, if_neg hlt, if_neg hz] using h
          by_cases he : k = d
          · subst k
            intro hd
            exact hz (Nat.mod_eq_zero_of_dvd hd)
          · exact ih (d + 1) ht k (by omega) hs

private theorem trialComplete (x fuel d : ℕ)
    (hd : 2 ≤ d)
    (hlarge : x < d + fuel)
    (h : ∀ k : ℕ, d ≤ k → k * k ≤ x → ¬ k ∣ x) :
    trial x fuel d = true := by
  induction fuel generalizing d with
  | zero =>
      have hm : d ≤ d * d := Nat.le_mul_self d
      have hlt : x < d * d := by omega
      simp [trial, hlt]
  | succ fuel ih =>
      by_cases hlt : x < d * d
      · simp [trial, hlt]
      · have hz : x % d ≠ 0 := by
          intro he
          exact h d le_rfl (by omega)
            (Nat.dvd_of_mod_eq_zero he)
        simp only [trial, if_neg hlt, if_neg hz]
        exact ih (d + 1) (by omega) (by omega)
          (fun k hk hs => h k (by omega) hs)

private def primeB (x : ℕ) : Bool :=
  decide (2 ≤ x) && trial x x 2

private theorem primeB_spec (x : ℕ) :
    primeB x = true ↔ x.Prime := by
  rw [Nat.prime_def_le_sqrt]
  constructor
  · intro h
    have hh : 2 ≤ x ∧ trial x x 2 = true := by
      simpa [primeB] using h
    refine ⟨hh.1, ?_⟩
    intro d hd hs
    exact trialSound x x 2 hh.2 d hd
      (Nat.le_sqrt.mp hs)
  · rintro ⟨hx, hp⟩
    have ht : trial x x 2 = true :=
      trialComplete x x 2 (by decide) (by omega)
        (fun d hd hs => hp d hd (Nat.le_sqrt.mpr hs))
    simp [primeB, hx, ht]

private def rawCount (n : ℕ) : ℕ :=
  (List.range n).countP primeB

private theorem rawCount_eq (n : ℕ) :
    Nat.count Nat.Prime n = rawCount n := by
  have he :
      (fun x : ℕ => decide (Nat.Prime x)) = primeB := by
    funext x
    by_cases hx : Nat.Prime x
    · have hb := (primeB_spec x).2 hx
      simp [hx, hb]
    · have hb : primeB x = false := by
        cases h : primeB x
        · rfl
        · exact False.elim (hx ((primeB_spec x).1 h))
      simp [hx, hb]
  change
    (List.range n).countP
      (fun x => decide (Nat.Prime x)) =
    (List.range n).countP primeB
  rw [he]

private def countMemo (n : ℕ) : List (ℕ × ℕ) → ℕ
  | [] => rawCount n
  | (k, v) :: xs =>
      if n = k then v else countMemo n xs

private theorem countMemo_eq (n : ℕ)
    (l : List (ℕ × ℕ))
    (h : ∀ t ∈ l, t.2 = rawCount t.1) :
    countMemo n l = rawCount n := by
  induction l with
  | nil => rfl
  | cons t l ih =>
      rcases t with ⟨k, v⟩
      by_cases he : n = k
      · subst n
        rw [countMemo, if_pos rfl]
        exact h (k, v) (by simp)
      · simp only [countMemo, if_neg he]
        exact ih (fun t ht =>
          h t (List.mem_cons_of_mem _ ht))

private def countTable : List (ℕ × ℕ) :=
  [(8, 4), (12, 5), (14, 6), (15, 6),
   (23, 8), (24, 9), (27, 9), (32, 11),
   (47, 14), (54, 16), (60, 17), (63, 18),
   (68, 19), (74, 21), (98, 25), (104, 27),
   (107, 27), (108, 28), (119, 30), (128, 31),
   (132, 32), (135, 32), (147, 34), (195, 44),
   (207, 46), (215, 47), (252, 54), (255, 54),
   (263, 55), (264, 56), (380, 75), (384, 76),
   (410, 80), (444, 86), (450, 87), (464, 90),
   (488, 93), (492, 94), (500, 95), (503, 95),
   (527, 99), (759, 134), (767, 135),
   (819, 141), (887, 153), (899, 154),
   (927, 157), (975, 164), (983, 165),
   (999, 168), (1010, 169), (2019, 306)]

set_option maxRecDepth 10000 in
set_option maxHeartbeats 20000000 in
private theorem table_ok :
    ∀ t ∈ countTable, t.2 = rawCount t.1 := by
  decide

private theorem fast_count (n : ℕ) :
    Nat.count Nat.Prime n = countMemo n countTable :=
  (rawCount_eq n).trans
    (countMemo_eq n countTable table_ok).symm

private theorem countSetLE (m : ℕ) :
    ({p : ℕ | p ≤ m ∧ p.Prime} : Set ℕ).ncard =
      m.primeCounting := by
  have he :
      ({p : ℕ | p ≤ m ∧ p.Prime} : Set ℕ) =
        (↑(Nat.primesLE m) : Set ℕ) := by
    ext p
    simp only [Set.mem_ofPred_eq, Finset.mem_coe,
      Nat.mem_primesLE]
  rw [he, Set.ncard_coe_finset,
    Nat.primesLE_card_eq_primeCounting]

private theorem countSetLE' (m : ℕ) :
    ({p : ℕ | p.Prime ∧ p ≤ m} : Set ℕ).ncard =
      m.primeCounting := by
  rw [show
    ({p : ℕ | p.Prime ∧ p ≤ m} : Set ℕ) =
      {p : ℕ | p ≤ m ∧ p.Prime} by
        ext p
        simp [and_comm]]
  exact countSetLE m

private theorem countSetLT (m : ℕ) :
    ({p : ℕ | p < m ∧ p.Prime} : Set ℕ).ncard =
      m.primeCounting' := by
  have he :
      ({p : ℕ | p < m ∧ p.Prime} : Set ℕ) =
        (↑(Nat.primesBelow m) : Set ℕ) := by
    ext p
    simp only [Set.mem_ofPred_eq, Finset.mem_coe,
      Nat.mem_primesBelow]
  rw [he, Set.ncard_coe_finset,
    Nat.primesBelow_card_eq_primeCounting']

private theorem countSetLT' (m : ℕ) :
    ({p : ℕ | p.Prime ∧ p < m} : Set ℕ).ncard =
      m.primeCounting' := by
  rw [show
    ({p : ℕ | p.Prime ∧ p < m} : Set ℕ) =
      {p : ℕ | p < m ∧ p.Prime} by
        ext p
        simp [and_comm]]
  exact countSetLT m

private def candidates : List ℕ :=
  [7, 11, 13, 23, 31, 53, 59, 67, 73,
   97, 103, 107, 127, 131, 251, 263, 379,
   383, 409, 443, 449, 463, 487, 491, 499,
   1009]

private def candidateValidB (p : ℕ) : Bool :=
  primeB p &&
    primeB
      (countMemo (2 * p + 1) countTable -
       countMemo (p + 1) countTable)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 5000000 in
private theorem candidateOK :
    candidates.all candidateValidB = true := by
  decide

private theorem candidateValid (p : ℕ)
    (hp : p ∈ candidates) :
    p.Prime ∧
      (Nat.primeCounting (2 * p) -
        Nat.primeCounting p).Prime := by
  have h : candidateValidB p = true :=
    List.all_eq_true.mp candidateOK p hp
  have hh :
      primeB p = true ∧
      primeB
        (countMemo (2 * p + 1) countTable -
         countMemo (p + 1) countTable) = true := by
    simpa [candidateValidB] using h
  refine ⟨(primeB_spec p).1 hh.1, ?_⟩
  simp only [Nat.primeCounting, Nat.primeCounting',
    fast_count]
  exact (primeB_spec _).1 hh.2

private def goodFor (n p : ℕ) : Bool :=
  decide (p ≤ 2 * n) && primeB (2 * n - p)

private def checkIndex (n : ℕ) : Bool :=
  if 4 < n ∧ n ≤ 3000 then
    candidates.any (goodFor n)
  else
    true

private def checkBlock (b : ℕ) : Bool :=
  (List.range 25).all
    (fun i => checkIndex (25 * b + i))

set_option maxRecDepth 10000 in
set_option maxHeartbeats 60000000 in
private theorem allBlocks (b : ℕ) (hb : b ≤ 120) :
    checkBlock b = true := by
  interval_cases b <;> decide

private theorem indexOK (n : ℕ)
    (hn : 4 < n) (hN : n ≤ 3000) :
    candidates.any (goodFor n) = true := by
  have hb : n / 25 ≤ 120 := by omega
  have hm : n % 25 < 25 :=
    Nat.mod_lt n (by decide)
  have hi : n % 25 ∈ List.range 25 :=
    List.mem_range.mpr hm
  have hc :
      (List.range 25).all
        (fun i => checkIndex (25 * (n / 25) + i)) =
        true :=
    allBlocks (n / 25) hb
  have hidx :
      checkIndex (25 * (n / 25) + n % 25) = true :=
    List.all_eq_true.mp hc (n % 25) hi
  have he : 25 * (n / 25) + n % 25 = n := by
    omega
  rw [he] at hidx
  simpa only [checkIndex, if_pos (And.intro hn hN)]
    using hidx

private theorem witnesses (n : ℕ)
    (hn : 4 < n) (hN : n ≤ 3000) :
    ∃ p q : ℕ,
      p + q = 2 * n ∧
      p.Prime ∧ q.Prime ∧
      (Nat.primeCounting (2 * p) -
        Nat.primeCounting p).Prime := by
  obtain ⟨p, hp, hgood⟩ :=
    List.any_eq_true.mp (indexOK n hn hN)
  have hh :
      p ≤ 2 * n ∧ primeB (2 * n - p) = true := by
    simpa [goodFor] using hgood
  have hv := candidateValid p hp
  have hq : (2 * n - p).Prime :=
    (primeB_spec _).1 hh.2
  have hs : p + (2 * n - p) = 2 * n := by
    omega
  exact ⟨p, 2 * n - p, hs, hv.1, hq, hv.2⟩

private theorem representationBound (n p q : ℕ)
    (h : OMA.S_oeis_a239617.P n p q) :
    p ≤ 2 * n ∧ q ≤ 2 * n := by
  unfold OMA.S_oeis_a239617.P at h
  constructor
  · first
    | omega
    | grind
  · first
    | omega
    | grind

private theorem finiteRepresentations (n : ℕ) :
    ({t : ℕ × ℕ |
      OMA.S_oeis_a239617.P n t.1 t.2} :
        Set (ℕ × ℕ)).Finite := by
  apply ((Set.finite_Iic (2 * n)).prod
    (Set.finite_Iic (2 * n))).subset
  rintro ⟨p, q⟩ h
  change OMA.S_oeis_a239617.P n p q at h
  have hb := representationBound n p q h
  simpa only [Set.mem_prod, Set.mem_Iic] using hb

private theorem makeRepresentation
    (n p q : ℕ)
    (hs : p + q = 2 * n)
    (hp : p.Prime)
    (hq : q.Prime)
    (hd : (Nat.primeCounting (2 * p) -
      Nat.primeCounting p).Prime) :
    OMA.S_oeis_a239617.P n p q := by
  have hs' : 2 * n = p + q := hs.symm
  have hcomm : q + p = 2 * n := by omega
  have hcomm' : 2 * n = q + p := hcomm.symm
  have hple : p ≤ 2 * n := by omega
  have hqle : q ≤ 2 * n := by omega
  have hppos : 0 < p := hp.pos
  have hqpos : 0 < q := hq.pos
  have hplt : p < 2 * n := by omega
  have hqlt : q < 2 * n := by omega
  unfold OMA.S_oeis_a239617.P
  first
  | solve_by_elim
  | 
    try unfold OMA.S_oeis_a239617.π
    try unfold OMA.S_oeis_a239617.pi
    try unfold OMA.S_oeis_a239617.primePi
    try unfold OMA.S_oeis_a239617.primeCount
    simp only [
      countSetLE, countSetLE',
      countSetLT, countSetLT',
      Nat.primesLE_card_eq_primeCounting,
      Nat.primesBelow_card_eq_primeCounting',
      Nat.primeCounting, Nat.primeCounting',
      ← Nat.count_eq_card_filter_range] at hd ⊢
    first
    | solve_by_elim
    | tauto
    | grind
    | 
      repeat' apply And.intro
      all_goals
        first
        | assumption
        | omega
        | grind

theorem finiteResult : OMA.R_oeis_a239617_R1.H1 := by
  unfold OMA.R_oeis_a239617_R1.H1
  intro n hn hN
  obtain ⟨p, q, hs, hp, hq, hd⟩ :=
    witnesses n hn hN
  have hrep : OMA.S_oeis_a239617.P n p q :=
    makeRepresentation n p q hs hp hq hd
  unfold OMA.S_oeis_a239617.a
  change
    0 < ({t : ℕ × ℕ |
      OMA.S_oeis_a239617.P n t.1 t.2} :
        Set (ℕ × ℕ)).ncard
  apply (Set.ncard_pos (finiteRepresentations n)).2
  refine ⟨(p, q), ?_⟩
  exact hrep

end A239617Certificate

theorem OMA.solution : OMA.R_oeis_a239617_R1.H1 := by
  exact A239617Certificate.finiteResult
