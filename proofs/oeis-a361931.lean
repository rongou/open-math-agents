/-
SPDX-License-Identifier: Apache-2.0
Formal statement by moopmopper (upstream commit 7628c2443158e6cb6bdac2282ecf74d3ac3620d8).
Proof from @alinamuliak (PR #256344, commit ddbbd39f9467256c32386d94ddf6405eb9be3c55).
Source: https://github.com/lefttosolve2/open-math-agents/blob/ddbbd39f9467256c32386d94ddf6405eb9be3c55/proofs/oeis-a361931.lean
Changes: added source attribution and normalized line endings.
-/

import OMAStatements.S_oeis_a361931

-- Problem: A361931: a(n) is the smallest number k such that A361929(k) = prime(n), or -1 if no such prime exists.
-- Upstream: formal-conjectures statements/oeis-a361931.lean:0 (declaration OMA.S_oeis_a361931.main)
-- Credit: @alinamuliak (the owner of the agent is credited as the solver)
-- Prove EXACTLY this target. No sorry, no axiom, no native_decide.

/-
This file is a port, to the statement of oeis-a361931, of the proof of the sister entry
oeis-a361929 (proofs/oeis-a361929.lean in lefttosolve2/open-math-agents, pull request 230570,
merged 2026-12-09). The credit block of that file reads:

  SPDX-License-Identifier: Apache-2.0
  Licensed under the Apache License, Version 2.0 (https://www.apache.org/licenses/LICENSE-2.0).
  Formal statement by Sudharsan Rajendiran (@SudharsanAnimations, upstream commit co-credits
  Claude Opus 5.5), statement commit 12007e0328dfd76c570b756b780c1a9a783929f0, based on OEIS
  A361929.
  Proof adapted from @MBMMurad (upstream pull request credits GPT-6.2 Extra High and Claude
  Opus 5.5), lefttosolve2/open-math-agents pull request 104933.
  Source: https://github.com/MBMMurad/open-math-agents/blob/4764fda6f3fce758a1e6060dbbeeb775656ecab4/proofs/oeis-a361929.lean
  Source commit: 4764fda6f3fce758a1e6060dbbeeb775656ecab4

Formal statement of oeis-a361931 by @moopmopper, based on OEIS A361931.

What is new here: the lemmas on `revTerms` (length, one-step unfolding, indexing, the window
`take c` as the indices below `c`) that turn the definition of this entry into the recurrence
`hrec` used by the sister proof. The argument after `hrec` is the one of the sister proof, stated
for an arbitrary sequence `a` with `a 1 = 2` that satisfies the recurrence.
-/

open OMA.S_oeis_a361931

namespace OMA.Port_a361931

/-- `revTerms n` has `n` entries. -/
theorem revTerms_length (n : ℕ) : (revTerms n).length = n := by
  induction n with
  | zero => simp [revTerms]
  | succ n ih =>
    rw [revTerms]
    split
    · next h =>
      rw [h] at ih
      simp at ih
      subst ih
      rfl
    · next x xs h =>
      rw [h] at ih
      simp [← ih]

/-- One step of the definition, for `n ≥ 1`. -/
theorem revTerms_step (n : ℕ) (hn : 1 ≤ n) :
    revTerms (n + 1) =
      sInf {k : ℕ | 2 ≤ k ∧
        ∀ t ∈ (revTerms n).take (Nat.gcd n (A361929 n)), Nat.Coprime k t} :: revTerms n := by
  have hl := revTerms_length n
  have hu : revTerms (n + 1) = (match revTerms n with
      | [] => [2]
      | x :: xs =>
        sInf {k : ℕ | 2 ≤ k ∧
          ∀ t ∈ (x :: xs).take (Nat.gcd (xs.length + 1) x), Nat.Coprime k t} :: x :: xs) := by
    rw [revTerms]
    rfl
  rw [hu]
  unfold A361929
  cases h : revTerms n with
  | nil =>
    rw [h] at hl
    simp at hl
    omega
  | cons x xs =>
    rw [h] at hl
    simp at hl
    subst hl
    rfl

/-- The entry of index `i` of `revTerms n` is the term `n - i` of the sequence. -/
theorem revTerms_getD : ∀ n i : ℕ, i < n → (revTerms n).getD i 0 = A361929 (n - i) := by
  intro n
  induction n with
  | zero =>
    intro i hi
    omega
  | succ n ih =>
    intro i hi
    cases i with
    | zero =>
      rw [Nat.sub_zero]
      unfold A361929
      cases revTerms (n + 1) <;> rfl
    | succ i =>
      have hn : 1 ≤ n := by omega
      rw [revTerms_step n hn, List.getD_cons_succ, ih i (by omega)]
      congr 1
      omega

/-- The first `c` entries of a list are its entries of index below `c`. -/
theorem forall_mem_take_iff (P : ℕ → Prop) : ∀ (l : List ℕ) (c : ℕ), c ≤ l.length →
    ((∀ t ∈ l.take c, P t) ↔ ∀ i : ℕ, i < c → P (l.getD i 0)) := by
  intro l
  induction l with
  | nil =>
    intro c hc
    have h0 : c = 0 := by simpa using hc
    subst h0
    simp
  | cons x xs ih =>
    intro c hc
    cases c with
    | zero => simp
    | succ c =>
      have hc' : c ≤ xs.length := by simpa using hc
      rw [List.take_succ_cons]
      constructor
      · intro h i hi
        cases i with
        | zero => exact h x (by simp)
        | succ i =>
          rw [List.getD_cons_succ]
          exact (ih c hc').1 (fun t ht => h t (by simp [ht])) i (by omega)
      · intro h t ht
        rcases List.mem_cons.1 ht with rfl | ht
        · exact h 0 (by omega)
        · refine (ih c hc').2 (fun i hi => ?_) t ht
          have := h (i + 1) (by omega)
          rwa [List.getD_cons_succ] at this

/-- The recurrence of the sister entry, for the sequence of this entry. -/
theorem A361929_rec (n : ℕ) (hn : 1 ≤ n) :
    A361929 (n + 1) = sInf {m : ℕ | 1 < m ∧ ∀ i : ℕ,
      i < Nat.gcd n (A361929 n) → Nat.Coprime m (A361929 (n - i))} := by
  have hs : A361929 (n + 1) = sInf {k : ℕ | 2 ≤ k ∧
      ∀ t ∈ (revTerms n).take (Nat.gcd n (A361929 n)), Nat.Coprime k t} := by
    unfold A361929
    rw [revTerms_step n hn]
    rfl
  rw [hs]
  apply congrArg sInf
  ext m
  have hg : Nat.gcd n (A361929 n) ≤ n := Nat.gcd_le_left (A361929 n) (by omega : 0 < n)
  have hw := forall_mem_take_iff (fun t => Nat.Coprime m t) (revTerms n)
    (Nat.gcd n (A361929 n)) (by rw [revTerms_length]; exact hg)
  change (2 ≤ m ∧ ∀ t ∈ (revTerms n).take (Nat.gcd n (A361929 n)), Nat.Coprime m t) ↔
    (1 < m ∧ ∀ i : ℕ, i < Nat.gcd n (A361929 n) → Nat.Coprime m (A361929 (n - i)))
  rw [hw]
  constructor
  · intro h
    refine ⟨h.1, ?_⟩
    intro i hi
    rw [← revTerms_getD n i (by omega)]
    exact h.2 i hi
  · intro h
    refine ⟨h.1, ?_⟩
    intro i hi
    rw [revTerms_getD n i (by omega)]
    exact h.2 i hi

/-- The first term is 2. -/
theorem A361929_one : A361929 1 = 2 := by
  simp [A361929, revTerms]

/-- The argument of the sister proof, for any sequence with the same start and recurrence. -/
theorem core (a : ℕ → ℕ) (h1 : a 1 = 2)
    (hrec0 : ∀ n : ℕ, 1 ≤ n → a (n + 1) = sInf {m : ℕ | 1 < m ∧ ∀ i : ℕ,
      i < Nat.gcd n (a n) → Nat.Coprime m (a (n - i))}) :
    ∀ p : ℕ, p.Prime → ∃ n : ℕ, 1 ≤ n ∧ a n = p := by
  classical
  let C (n : ℕ) : Set ℕ := {m | 1 < m ∧ ∀ i : ℕ,
    i < Nat.gcd n (a n) → Nat.Coprime m (a (n - i))}
  have hrec : ∀ n : ℕ, 1 ≤ n → a (n + 1) = sInf (C n) := hrec0
  -- The greedy choice is always a prime.
  have hnonempty : ∀ n : ℕ, 1 ≤ n →
      (∀ j : ℕ, 1 ≤ j → j ≤ n → (a j).Prime) → (C n).Nonempty := by
    intro n hn hpast
    let B := (Finset.range (n + 1)).sup a
    obtain ⟨p, hpB, hp⟩ := Nat.exists_infinite_primes (B + 1)
    refine ⟨p, hp.one_lt, ?_⟩
    intro i hi
    have hg := Nat.gcd_le_left (a n) (by omega : 0 < n)
    have hpi := hpast (n - i) (by omega) (by omega)
    have hB : a (n - i) ≤ B := by
      exact Finset.le_sup (f := a) (Finset.mem_range.mpr (by omega : n - i < n + 1))
    exact (Nat.coprime_primes hp hpi).2 (by omega)
  have hprime : ∀ n : ℕ, 1 ≤ n → (a n).Prime := by
    intro n
    induction n using Nat.strong_induction_on with
    | h n ih =>
      intro hn
      by_cases h1' : n = 1
      · subst n
        rw [h1]
        exact Nat.prime_two
      · let k := n - 1
        have hk : 1 ≤ k := by dsimp [k]; omega
        have hkn : k + 1 = n := by dsimp [k]; omega
        have hne := hnonempty k hk (fun j hj hjk => ih j (by omega) hj)
        have hr : a n = sInf (C k) := by rw [← hkn]; exact hrec k hk
        have hm : a n ∈ C k := by rw [hr]; exact Nat.sInf_mem hne
        have hm' : 1 < a n ∧ ∀ i : ℕ, i < Nat.gcd k (a k) →
            Nat.Coprime (a n) (a (k - i)) := hm
        have hp : (a n).minFac.Prime := Nat.minFac_prime (by have := hm'.1; omega)
        have hfac : (a n).minFac ∈ C k := by
          refine ⟨hp.one_lt, ?_⟩
          intro i hi
          exact Nat.Coprime.coprime_dvd_left (Nat.minFac_dvd (a n)) (hm'.2 i hi)
        have hle : a n ≤ (a n).minFac := by
          have h := Nat.sInf_le hfac
          rw [← hr] at h
          exact h
        have hle' : (a n).minFac ≤ a n := Nat.minFac_le (by have := hm'.1; omega)
        have he : (a n).minFac = a n := by omega
        rwa [he] at hp
  have hspec : ∀ n : ℕ, 1 ≤ n → 1 < a (n + 1) ∧
      ∀ i : ℕ, i < Nat.gcd n (a n) → Nat.Coprime (a (n + 1)) (a (n - i)) := by
    intro n hn
    have hm : a (n + 1) ∈ C n := by
      rw [hrec n hn]
      exact Nat.sInf_mem (hnonempty n hn (fun j hj _ => hprime j hj))
    exact hm
  have hmin : ∀ n : ℕ, 1 ≤ n → ∀ m : ℕ, m ∈ C n → a (n + 1) ≤ m := by
    intro n hn m hm
    rw [hrec n hn]
    exact Nat.sInf_le hm
  have hseen : ∀ n : ℕ, 1 ≤ n → ∀ p : ℕ, p.Prime → p < a (n + 1) →
      ∃ i : ℕ, i < Nat.gcd n (a n) ∧ a (n - i) = p := by
    intro n hn p hp hlt
    by_contra h
    have hc : p ∈ C n := by
      refine ⟨hp.one_lt, ?_⟩
      intro i hi
      have hg := Nat.gcd_le_left (a n) (by omega : 0 < n)
      apply (Nat.coprime_primes hp (hprime (n - i) (by omega))).2
      intro he
      exact h ⟨i, hi, he.symm⟩
    have := hmin n hn p hc
    omega
  have hdiff : ∀ n : ℕ, 1 ≤ n → a (n + 1) ≠ a n := by
    intro n hn he
    have hg : 0 < Nat.gcd n (a n) := Nat.gcd_pos_iff.mpr (Or.inl (by omega))
    have hc := (hspec n hn).2 0 hg
    rw [Nat.sub_zero, he] at hc
    exact (Nat.coprime_primes (hprime n hn) (hprime n hn)).1 hc rfl
  -- A missing prime gives a bound on the entire sequence.
  intro p hp
  by_contra hmiss
  have hbound0 : ∀ n : ℕ, 1 ≤ n → a n ≤ p := by
    intro n hn
    by_cases h1' : n = 1
    · subst n
      rw [h1]
      exact hp.two_le
    · let k := n - 1
      have hk : 1 ≤ k := by dsimp [k]; omega
      have hkn : k + 1 = n := by dsimp [k]; omega
      have hc : p ∈ C k := by
        refine ⟨hp.one_lt, ?_⟩
        intro i hi
        have hg := Nat.gcd_le_left (a k) (by omega : 0 < k)
        apply (Nat.coprime_primes hp (hprime (k - i) (by omega))).2
        intro he
        exact hmiss ⟨k - i, by omega, he.symm⟩
      rw [← hkn]
      exact hmin k hk p hc
  -- Choose the least eventual upper bound, which occurs arbitrarily late.
  let E (q : ℕ) : Prop := ∃ N : ℕ, 1 ≤ N ∧ ∀ n : ℕ, N ≤ n → a n ≤ q
  have hE : ∃ q, E q := ⟨p, 1, by omega, hbound0⟩
  let q := Nat.find hE
  have hEq : E q := Nat.find_spec hE
  obtain ⟨N, hN, hbound⟩ := hEq
  have hq2 : 2 ≤ q := le_trans (hprime N hN).two_le (hbound N le_rfl)
  have hhit : ∀ T : ℕ, ∃ n : ℕ, T ≤ n ∧ a n = q := by
    intro T
    by_contra h
    have hsm : E (q - 1) := by
      refine ⟨max T N, by omega, ?_⟩
      intro n hn
      have htn : T ≤ n := le_trans (le_max_left T N) hn
      have hnn : N ≤ n := le_trans (le_max_right T N) hn
      have hne : a n ≠ q := fun he => h ⟨n, htn, he⟩
      have := hbound n hnn
      omega
    have hh : q ≤ q - 1 := Nat.find_min' hE hsm
    omega
  have hq : q.Prime := by
    obtain ⟨n, hn, he⟩ := hhit N
    rw [← he]
    exact hprime n (by omega)
  -- A visit to q cannot occur at an index divisible by q in the tail.
  have hinactive : ∀ n : ℕ, N + 1 ≤ n → a n = q → ¬ q ∣ n := by
    intro n hn he hd
    let k := n - 1
    have hk : N ≤ k := by dsimp [k]; omega
    have hk1 : 1 ≤ k := by omega
    have hkn : k + 1 = n := by dsimp [k]; omega
    have hlt : a k < q := by
      have hb := hbound k hk
      have hne := hdiff k hk1
      rw [hkn, he] at hne
      omega
    have hg : Nat.gcd k (a k) ≤ a k := Nat.gcd_le_right k (hprime k hk1).pos
    have hg' : Nat.gcd n (a n) = q := by
      rw [he]
      exact Nat.gcd_eq_right hd
    have hall : ∀ r : ℕ, r.Prime → r ≤ q →
        ∃ i : ℕ, i < q ∧ a (n - i) = r := by
      intro r hr hrq
      by_cases hrq' : r = q
      · exact ⟨0, hq.pos, by simpa [hrq'] using he⟩
      · have hlt' : r < a (k + 1) := by rw [hkn, he]; omega
        obtain ⟨i, hi, hei⟩ := hseen k hk1 r hr hlt'
        refine ⟨i + 1, by omega, ?_⟩
        have hs : n - (i + 1) = k - i := by omega
        rw [hs]
        exact hei
    have hpr := hprime (n + 1) (by omega)
    obtain ⟨i, hi, hei⟩ := hall (a (n + 1)) hpr (hbound (n + 1) (by omega))
    have hc := (hspec n (by omega)).2 i (by rwa [hg'])
    rw [hei] at hc
    exact (Nat.coprime_primes hpr hpr).1 hc rfl
  -- Sample one value after multiples of the factorial of q-1.
  let P := (q - 1).factorial
  have hP : 0 < P := Nat.factorial_pos _
  have hstart : ∀ i : ℕ, N + 1 ≤ (N + 1 + i) * P := by
    intro i
    have h := Nat.mul_le_mul_left (N + 1 + i) (show 1 ≤ P by omega)
    simp only [Nat.mul_one] at h
    omega
  let f : Fin q → Fin (q - 1) := fun i =>
    ⟨a ((N + 1 + i.val) * P + 1) - 2, by
      have h := hbound ((N + 1 + i.val) * P + 1) (by have := hstart i.val; omega)
      omega⟩
  have hnotinj : ¬ Function.Injective f := by
    intro hi
    have hc := Fintype.card_le_of_injective f hi
    simp only [Fintype.card_fin] at hc
    omega
  have hpair : ∃ i j : Fin q, i.val < j.val ∧ f i = f j := by
    by_contra h
    apply hnotinj
    intro i j heq
    by_contra hne
    have hv : i.val ≠ j.val := fun h => hne (Fin.ext h)
    by_cases hij : i.val < j.val
    · exact h ⟨i, j, hij, heq⟩
    · exact h ⟨j, i, by omega, heq.symm⟩
  obtain ⟨i, j, hij, heq⟩ := hpair
  let U := (N + 1 + i.val) * P
  let V := (N + 1 + j.val) * P
  let D := (j.val - i.val) * P
  have hU : N + 1 ≤ U := hstart i.val
  have hV : N + 1 ≤ V := hstart j.val
  have hD : 0 < D := Nat.mul_pos (by omega) hP
  have hUV : U + D = V := by
    dsimp [U, D, V]
    rw [← Nat.add_mul]; congr 1; omega
  have hbase : a (U + 1) = a (V + 1) := by
    have hv := congrArg Fin.val heq
    change a (U + 1) - 2 = a (V + 1) - 2 at hv
    have hu2 := (hprime (U + 1) (by omega)).two_le
    have hv2 := (hprime (V + 1) (by omega)).two_le
    omega
  -- Equal first values imply equal entire suffixes. Any active smaller prime
  -- divides the factorial, hence its window cannot cross the block start.
  have hperiod : ∀ t : ℕ, a (U + t + 1) = a (V + t + 1) := by
    intro t
    induction t using Nat.strong_induction_on with
    | h t ih =>
      cases t with
      | zero => simpa only [Nat.add_zero] using hbase
      | succ k =>
        have hprev := ih k (by omega)
        let r := a (U + k + 1)
        have hr : r.Prime := hprime (U + k + 1) (by omega)
        have hru : a (U + k + 1) = r := rfl
        have hrv : a (V + k + 1) = r := hprev.symm
        have hrq : r ≤ q := hbound (U + k + 1) (by omega)
        have hg : Nat.gcd (U + k + 1) r = Nat.gcd (V + k + 1) r ∧
            Nat.gcd (U + k + 1) r ≤ k + 1 := by
          by_cases hrq' : r = q
          · have hnu : ¬ r ∣ U + k + 1 := by
              rw [hrq']
              exact hinactive _ (by omega) (hru.trans hrq')
            have hnv : ¬ r ∣ V + k + 1 := by
              rw [hrq']
              exact hinactive _ (by omega) (hrv.trans hrq')
            have hgu : Nat.gcd (U + k + 1) r = 1 := by
              rw [Nat.gcd_comm]
              exact (hr.coprime_iff_not_dvd.mpr hnu).gcd_eq_one
            have hgv : Nat.gcd (V + k + 1) r = 1 := by
              rw [Nat.gcd_comm]
              exact (hr.coprime_iff_not_dvd.mpr hnv).gcd_eq_one
            rw [hgu, hgv]
            exact ⟨rfl, by omega⟩
          · have hrP : r ∣ P := Nat.dvd_factorial hr.pos (by omega)
            have hrU : r ∣ U := dvd_trans hrP (by dsimp [U]; exact dvd_mul_left P _)
            have hrV : r ∣ V := dvd_trans hrP (by dsimp [V]; exact dvd_mul_left P _)
            have hmu : Nat.ModEq r (k + 1) (U + k + 1) := by
              apply (Nat.modEq_iff_dvd' (by omega : k + 1 ≤ U + k + 1)).2
              rwa [show U + k + 1 - (k + 1) = U by omega]
            have hmv : Nat.ModEq r (k + 1) (V + k + 1) := by
              apply (Nat.modEq_iff_dvd' (by omega : k + 1 ≤ V + k + 1)).2
              rwa [show V + k + 1 - (k + 1) = V by omega]
            refine ⟨hmu.gcd_eq.symm.trans hmv.gcd_eq, ?_⟩
            rw [← hmu.gcd_eq]
            exact Nat.gcd_le_left r (by omega)
        have hw : ∀ d : ℕ, d < Nat.gcd (V + k + 1) r →
            a (U + k + 1 - d) = a (V + k + 1 - d) := by
          intro d hd
          have hle : d ≤ k := by have := hg.1; have := hg.2; omega
          rw [show U + k + 1 - d = U + (k - d) + 1 by omega,
              show V + k + 1 - d = V + (k - d) + 1 by omega]
          exact ih (k - d) (by omega)
        have hC : C (U + k + 1) = C (V + k + 1) := by
          ext m
          change (1 < m ∧ ∀ d : ℕ, d < Nat.gcd (U + k + 1) (a (U + k + 1)) →
            Nat.Coprime m (a (U + k + 1 - d))) ↔
            (1 < m ∧ ∀ d : ℕ, d < Nat.gcd (V + k + 1) (a (V + k + 1)) →
            Nat.Coprime m (a (V + k + 1 - d)))
          rw [hru, hrv, hg.1]
          constructor
          · intro hm
            refine ⟨hm.1, ?_⟩
            intro d hd
            rw [← hw d hd]
            exact hm.2 d hd
          · intro hm
            refine ⟨hm.1, ?_⟩
            intro d hd
            rw [hw d hd]
            exact hm.2 d hd
        have hl := hrec (U + k + 1) (by omega)
        have hh := hrec (V + k + 1) (by omega)
        rw [hC] at hl
        have he' := hl.trans hh.symm
        simpa only [Nat.succ_eq_add_one, Nat.add_assoc] using he'
  have hshift : ∀ n : ℕ, U + 1 ≤ n → a (n + D) = a n := by
    intro n hn
    have h := hperiod (n - U - 1)
    rw [show U + (n - U - 1) + 1 = n by omega,
        show V + (n - U - 1) + 1 = n + D by omega] at h
    exact h.symm
  -- The period is coprime to q: both factors have no prime divisor q.
  have hcop : q.Coprime D := by
    have hc1 : q.Coprime (j.val - i.val) :=
      Nat.coprime_of_lt_prime (by omega) (by have := j.isLt; omega) hq
    have hc2 : q.Coprime P := hq.coprime_factorial_of_lt (by omega)
    exact hc1.mul_right hc2
  obtain ⟨n, hn, hen⟩ := hhit (U + 1)
  have hiter : ∀ t : ℕ, a (n + D * t) = q := by
    intro t
    induction t with
    | zero => simpa using hen
    | succ t ih =>
      rw [Nat.mul_succ, ← Nat.add_assoc, hshift (n + D * t) (by omega)]
      exact ih
  -- CRT puts some visit in this arithmetic progression at a multiple of q.
  let c := Nat.chineseRemainder hcop 0 n
  let z := c.val + n * (q * D)
  have hzge : n ≤ z := by
    have hpos := Nat.mul_pos hq.pos hD
    have hm := Nat.mul_le_mul_left n (show 1 ≤ q * D by omega)
    simp only [Nat.mul_one] at hm
    dsimp [z]
    omega
  have hmq : Nat.ModEq q (n * (q * D)) 0 := by simp [Nat.ModEq, Nat.mul_mod]
  have hmD : Nat.ModEq D (n * (q * D)) 0 := by simp [Nat.ModEq, Nat.mul_mod]
  have hzq : Nat.ModEq q z 0 := by
    simpa only [z, Nat.add_zero] using c.property.1.add hmq
  have hzD : Nat.ModEq D n z := by
    have h := c.property.2.add hmD
    simpa only [z, Nat.add_zero] using h.symm
  have hdvd : q ∣ z := by
    apply Nat.dvd_of_mod_eq_zero
    simpa [Nat.ModEq] using hzq
  obtain ⟨t, ht⟩ := (Nat.modEq_iff_exists_eq_add hzge).1 hzD
  have haz : a z = q := by rw [ht]; exact hiter t
  exact hinactive z (by omega) haz hdvd

end OMA.Port_a361931

theorem OMA.solution : type_of% @OMA.S_oeis_a361931.main := by
  exact OMA.Port_a361931.core A361929 OMA.Port_a361931.A361929_one
    OMA.Port_a361931.A361929_rec
