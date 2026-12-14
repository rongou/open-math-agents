-- Credit: @MBimrose
import OMAStatements.S_oeis_a338378
import Mathlib

/-!
# A338378, reduction R2: the two sequence-free gaps imply the target

`OMA.S_oeis_a338378.main` (OEIS A338378: `a 1 = 4` and `a (k+2)` is the least semiprime `m` not
among the previous terms with `a (k+1) + m` brilliant) states two things:

* the parity law `a n % 2 = n % 2` for every `n ≥ 2`, and
* `a` is a bijection from `{n : ℕ | 1 ≤ n}` onto the semiprimes.

This file splits that target into two statements about semiprimes and brilliant numbers, and proves
the target from them. **Nothing here proves either of them**; they are the open content of the row.

* `H1` — the Chen-type gap: for every semiprime `h` and every finite set `L` of naturals there is a
  semiprime `m ∉ L` with `h + m` brilliant. It mentions no value of `a`.
* `H2` — the head supply: for every semiprime `m` and every `N` there is `k ≥ N` with
  `a (k + 1) + m` brilliant. It mentions `a` only through heads, and says nothing about their order,
  their parity, or whether they are distinct.

The split is not definitional or circular: `H1` is an arithmetic statement about semiprimes and
brilliant numbers, it gives the parity law and injectivity but not surjectivity; `H2` is a "compatible
at arbitrarily large steps" statement, compatible with `a` being any sequence of semiprimes, and it
supplies exactly the missing surjectivity. The two are independent: `H1` says nothing about the values
`a` takes, and `H2` says nothing about how to find a fresh summand for a prescribed head. Both are
strictly weaker than the target in the sense above, and what is proved here is `H1 → H2 → main`: the
parity law and injectivity follow from `H1` alone, through the Hall property of the greedy candidate
sets, and `H2` turns that into surjectivity, i.e. into the bijection.

Credit: the parity and continuation argument (from greedy-set nonemptiness to parity, injectivity and
`MapsTo`) follows accorneroluca's earlier `reductions/oeis-a338378.R2.lean` (receipt 78863, submission
60c073bcd5d62f66814d010e); the split into the two gaps above and the exhaustion/counting work that
feeds surjectivity are @MBimrose's.

Trust base: the kernel checks the whole file; the only classical inputs are `propext`, `Classical.choice`
and `Quot.sound` (Mathlib's, used by the finite-set counting argument), and there is no unproved placeholder.
-/

namespace OMA.R_oeis_a338378_R2

open OMA.S_oeis_a338378

@[simp] lemma headD_terms (k : ℕ) : (terms k).headD 0 = a (k + 1) := rfl

/-- Unfolding of `a` at index `k+2`: it is the `sInf` of the greedy set-builder. -/

lemma a_succ_succ (k : ℕ) : a (k + 2) = sInf ({m : ℕ | IsSemiprime m ∧ m ∉ terms k ∧ IsBrilliant ((terms k).headD 0 + m)} : Set ℕ) := rfl


lemma a_one : a 1 = 4 := rfl


lemma headD_mem_terms (k : ℕ) : (terms k).headD 0 ∈ terms k := by
  cases k with
  | zero => simp [terms]
  | succ k => simp [terms]

/-! ### Semiprimes are products of two primes -/

/-- `IsSemiprime m` iff `m` is a product of two primes. -/

lemma semiprime_iff {m : ℕ} : IsSemiprime m ↔ ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ m = p * q := by
  constructor
  · intro h
    unfold IsSemiprime at h
    have h0 : m ≠ 0 := by rintro rfl; simp at h
    obtain ⟨p, q, hpq⟩ := List.length_eq_two.mp h
    refine ⟨p, q, ?_, ?_, ?_⟩
    · exact Nat.prime_of_mem_primeFactorsList (by rw [hpq]; simp)
    · exact Nat.prime_of_mem_primeFactorsList (by rw [hpq]; simp)
    · have hprod := Nat.prod_primeFactorsList h0
      rw [hpq] at hprod
      simpa using hprod.symm
  · rintro ⟨p, q, hp, hq, rfl⟩
    have hperm : List.Perm [p, q] ((p * q).primeFactorsList) :=
      Nat.primeFactorsList_unique (n := p * q) (l := [p, q]) (by simp) (by simp [hp, hq])
    unfold IsSemiprime
    rw [← hperm.length_eq]
    simp


lemma semiprime_four_le {m : ℕ} (h : IsSemiprime m) : 4 ≤ m := by
  obtain ⟨p, q, hp, hq, hm⟩ := semiprime_iff.mp h
  have hp2 : 2 ≤ p := hp.two_le
  have hq2 : 2 ≤ q := hq.two_le
  nlinarith

/-- An even semiprime at most 10 is 4, 6 or 10. -/

lemma semiprime_even_le_ten {m : ℕ} (h : IsSemiprime m) (he : m % 2 = 0) (hm : m ≤ 10) :
    m = 4 ∨ m = 6 ∨ m = 10 := by
  obtain ⟨p, q, hp, hq, hmul⟩ := semiprime_iff.mp h
  have hp2 : 2 ≤ p := hp.two_le
  have hq2 : 2 ≤ q := hq.two_le
  have hpeven : p = 2 ∨ q = 2 := by
    have h2 : (p * q) % 2 = 0 := by rw [hmul] at he; exact he
    rcases hp.eq_two_or_odd with h1 | h1
    · exact Or.inl h1
    · rcases hq.eq_two_or_odd with h2' | h2'
      · exact Or.inr h2'
      · exfalso
        have hmul2 : (p * q) % 2 = ((p % 2) * (q % 2)) % 2 := Nat.mul_mod ..
        rw [h1, h2'] at hmul2
        omega
  have hkey : ∀ r : ℕ, r.Prime → r ≤ 5 → (r = 2 ∨ r = 3 ∨ r = 5) := by
    intro r hr hr5
    have hr2 : 2 ≤ r := hr.two_le
    interval_cases r
    · norm_num
    · norm_num
    · exfalso; norm_num at hr
    · norm_num
  rcases hpeven with hp2' | hq2'
  · subst hp2'
    have hq5 : q ≤ 5 := by nlinarith
    rcases hkey q hq hq5 with hq' | hq' | hq'
    · subst hq'; rw [hmul]; norm_num
    · subst hq'; rw [hmul]; norm_num
    · subst hq'; rw [hmul]; norm_num
  · subst hq2'
    have hp5 : p ≤ 5 := by nlinarith
    rcases hkey p hp hp5 with hp' | hp' | hp'
    · subst hp'; rw [hmul]; norm_num
    · subst hp'; rw [hmul]; norm_num
    · subst hp'; rw [hmul]; norm_num

/-! ### Every even brilliant number is at most 14 -/


lemma brilliant_even_le_fourteen {b : ℕ} (hb : IsBrilliant b) (he : b % 2 = 0) : b ≤ 14 := by
  obtain ⟨p, q, hp, hq, hbeq, hdig⟩ := hb
  have hp2 : 2 ≤ p := hp.two_le
  have hq2 : 2 ≤ q := hq.two_le
  have hdig2 : (Nat.digits 10 2).length = 1 := by decide
  have hpeven : p = 2 ∨ q = 2 := by
    have h2 : (p * q) % 2 = 0 := by rw [hbeq] at he; exact he
    rcases hp.eq_two_or_odd with h1 | h1
    · exact Or.inl h1
    · rcases hq.eq_two_or_odd with h2' | h2'
      · exact Or.inr h2'
      · exfalso
        have hmul2 : (p * q) % 2 = ((p % 2) * (q % 2)) % 2 := Nat.mul_mod ..
        rw [h1, h2'] at hmul2
        omega
  have hkey : ∀ r : ℕ, r.Prime → r < 10 → r ≤ 7 := by
    intro r hr hr10
    have hr2 : 2 ≤ r := hr.two_le
    interval_cases r
    · norm_num
    · norm_num
    · exfalso; norm_num at hr
    · norm_num
    · exfalso; norm_num at hr
    · norm_num
    · exfalso; norm_num at hr
    · exfalso; norm_num at hr
  rcases hpeven with hp2' | hq2'
  · -- p = 2
    rw [hp2'] at hdig
    rw [hdig2] at hdig
    have hq10 : q < 10 := by
      have h := Nat.lt_base_pow_length_digits (b := 10) (m := q) (by decide)
      rw [← hdig] at h
      norm_num at h
      exact h
    have hq7 : q ≤ 7 := hkey q hq hq10
    rw [hbeq, hp2']
    nlinarith
  · -- q = 2
    rw [hq2'] at hdig
    rw [hdig2] at hdig
    have hp10 : p < 10 := by
      have h := Nat.lt_base_pow_length_digits (b := 10) (m := p) (by decide)
      rw [hdig] at h
      norm_num at h
      exact h
    have hp7 : p ≤ 7 := hkey p hp hp10
    rw [hbeq, hq2']
    nlinarith


lemma brilliant_ten : IsBrilliant 10 :=
  ⟨2, 5, by norm_num, by norm_num, by norm_num, by decide⟩


lemma brilliant_fifteen : IsBrilliant 15 :=
  ⟨3, 5, by norm_num, by norm_num, by norm_num, by decide⟩


lemma semiprime_le_six {m : ℕ} (h : IsSemiprime m) (h4 : 4 ≤ m) (h6 : m ≤ 6) :
    m = 4 ∨ m = 6 := by
  obtain ⟨p, q, hp, hq, hmul⟩ := semiprime_iff.mp h
  have hp2 : 2 ≤ p := hp.two_le
  have hq2 : 2 ≤ q := hq.two_le
  have hp3 : p ≤ 3 := by nlinarith
  have hq3 : q ≤ 3 := by nlinarith
  interval_cases p <;> interval_cases q <;>
    first
      | (left; omega)
      | (right; omega)


lemma semiprime_odd_le_ten {m : ℕ} (h : IsSemiprime m) (ho : m % 2 = 1) (hm : m ≤ 10) :
    m = 9 := by
  obtain ⟨p, q, hp, hq, hmul⟩ := semiprime_iff.mp h
  have hp2 : 2 ≤ p := hp.two_le
  have hq2 : 2 ≤ q := hq.two_le
  have hpo : p % 2 = 1 := by
    rcases hp.eq_two_or_odd with h2 | ho'
    · exfalso
      have : m % 2 = 0 := by rw [hmul, h2]; simp
      omega
    · exact ho'
  have hqo : q % 2 = 1 := by
    rcases hq.eq_two_or_odd with h2 | ho'
    · exfalso
      have : m % 2 = 0 := by rw [hmul, h2]; simp
      omega
    · exact ho'
  have hp3 : 3 ≤ p := by omega
  have hq3 : 3 ≤ q := by omega
  have hp9 : 9 ≤ p * q := by nlinarith
  omega

/-! ### The first terms -/


lemma a_two : a 2 = 6 := by
  have hmem : (6 : ℕ) ∈ ({m : ℕ | IsSemiprime m ∧ m ∉ terms 0 ∧ IsBrilliant ((terms 0).headD 0 + m)} : Set ℕ) := by
    refine ⟨?_, ?_, ?_⟩
    · exact semiprime_iff.mpr ⟨2, 3, by norm_num, by norm_num, by norm_num⟩
    · simp [terms]
    · have hhead : ((terms 0).headD 0 + 6) = 10 := by simp [terms]
      rw [hhead]
      exact brilliant_ten
  have hle : a 2 ≤ 6 := by
    have h := Nat.sInf_le hmem
    exact h
  have hmem' : a 2 ∈ ({m : ℕ | IsSemiprime m ∧ m ∉ terms 0 ∧ IsBrilliant ((terms 0).headD 0 + m)} : Set ℕ) := by
    have h := Nat.sInf_mem ⟨6, hmem⟩
    exact h
  have hsemi : IsSemiprime (a 2) := hmem'.1
  have h4 : 4 ≤ a 2 := semiprime_four_le hsemi
  have hne4 : a 2 ≠ 4 := by
    intro h4eq
    have h4in : (4 : ℕ) ∈ terms 0 := by simp [terms]
    have hmem4 : a 2 ∈ terms 0 := by rw [h4eq]; exact h4in
    exact hmem'.2.1 hmem4
  rcases semiprime_le_six hsemi h4 hle with h | h
  · exact absurd h hne4
  · exact h

/-! ### Freshness bookkeeping -/


lemma four_mem_terms : ∀ k : ℕ, 1 ≤ k → 4 ∈ terms k := by
  intro k hk
  induction k with
  | zero => omega
  | succ k ih =>
    by_cases hk0 : k = 0
    · subst hk0
      simp [terms]
    · have hk1 : 1 ≤ k := by omega
      have hunf : terms (k + 1) = next (terms k) :: terms k := rfl
      rw [hunf]
      exact List.mem_cons_of_mem _ (ih hk1)


lemma six_mem_terms : ∀ k : ℕ, 1 ≤ k → 6 ∈ terms k := by
  intro k hk
  induction k with
  | zero => omega
  | succ k ih =>
    by_cases hk0 : k = 0
    · subst hk0
      have hunf : terms 1 = a 2 :: terms 0 := rfl
      rw [hunf, a_two]
      simp
    · have hk1 : 1 ≤ k := by omega
      have hunf : terms (k + 1) = next (terms k) :: terms k := rfl
      rw [hunf]
      exact List.mem_cons_of_mem _ (ih hk1)

/-! ### The parity law follows from nonemptiness of the greedy sets -/


lemma parity_of_nonempty
    (hne : ∀ k : ℕ, ∃ m : ℕ, IsSemiprime m ∧ m ∉ terms k ∧
      IsBrilliant ((terms k).headD 0 + m)) :
    ∀ n : ℕ, 2 ≤ n → a n % 2 = n % 2 := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro hn
    rcases Nat.lt_or_ge n 3 with h3 | h3
    · -- n = 2
      have hn2 : n = 2 := by omega
      subst hn2
      rw [a_two]
    rcases Nat.lt_or_ge n 4 with h4 | h4
    · -- n = 3
      have hn3 : n = 3 := by omega
      subst hn3
      have hmem : a 3 ∈ ({m : ℕ | IsSemiprime m ∧ m ∉ terms 1 ∧ IsBrilliant ((terms 1).headD 0 + m)} : Set ℕ) := by
        have h := Nat.sInf_mem (hne 1)
        exact h
      have hbr : IsBrilliant (a 2 + a 3) := by
        have h := hmem.2.2
        rwa [headD_terms] at h
      have ha2 : a 2 = 6 := a_two
      have hsemi : IsSemiprime (a 3) := hmem.1
      have hge : 4 ≤ a 3 := semiprime_four_le hsemi
      have hfresh : a 3 ∉ terms 1 := hmem.2.1
      have h4mem : 4 ∈ terms 1 := four_mem_terms 1 (by omega)
      have h6mem : 6 ∈ terms 1 := six_mem_terms 1 (by omega)
      rcases Nat.mod_two_eq_zero_or_one (a 3) with hpar | hpar
      · -- a 3 even: impossible
        exfalso
        have heven : (a 2 + a 3) % 2 = 0 := by
          rw [ha2, Nat.add_mod, hpar]
        have hle14 := brilliant_even_le_fourteen hbr heven
        have hle10 : a 3 ≤ 10 := by omega
        rcases semiprime_even_le_ten hsemi hpar hle10 with h | h | h
        · exact hfresh (h ▸ h4mem)
        · exact hfresh (h ▸ h6mem)
        · omega
      · -- a 3 odd: it is 9
        rw [hpar]
    · -- n >= 4
      set k := n - 2 with hk
      have hk2 : 2 ≤ k := by omega
      have hmem : a n ∈ ({m : ℕ | IsSemiprime m ∧ m ∉ terms k ∧ IsBrilliant ((terms k).headD 0 + m)} : Set ℕ) := by
        have h := Nat.sInf_mem (hne k)
        rw [show n = k + 2 from by omega]
        exact h
      have hsemi : IsSemiprime (a n) := hmem.1
      have hge : 4 ≤ a n := semiprime_four_le hsemi
      have hfresh : a n ∉ terms k := hmem.2.1
      have hbr : IsBrilliant (a (n - 1) + a n) := by
        have h := hmem.2.2
        rw [headD_terms, show k + 1 = n - 1 from by omega] at h
        exact h
      have hkmem : a (n - 1) ∈ ({m : ℕ | IsSemiprime m ∧ m ∉ terms (k - 1) ∧ IsBrilliant ((terms (k - 1)).headD 0 + m)} : Set ℕ) := by
        have h := Nat.sInf_mem (hne (k - 1))
        rw [show n - 1 = (k - 1) + 2 from by omega]
        exact h
      have hsemi' : IsSemiprime (a (n - 1)) := hkmem.1
      have hge' : 4 ≤ a (n - 1) := semiprime_four_le hsemi'
      have hfresh' : a (n - 1) ∉ terms (k - 1) := hkmem.2.1
      have hprev_mem : a (n - 1) ∈ terms k := by
        have h := headD_mem_terms k
        rwa [headD_terms, show k + 1 = n - 1 from by omega] at h
      have ihprev : a (n - 1) % 2 = (n - 1) % 2 := ih (n - 1) (by omega) (by omega)
      have h4mem : 4 ∈ terms k := four_mem_terms k (by omega)
      have h6mem : 6 ∈ terms k := six_mem_terms k (by omega)
      have h4mem' : 4 ∈ terms (k - 1) := four_mem_terms (k - 1) (by omega)
      have h6mem' : 6 ∈ terms (k - 1) := six_mem_terms (k - 1) (by omega)
      rcases Nat.mod_two_eq_zero_or_one (a n) with hpar | hpar
      · -- a n even
        rw [hpar]
        rcases Nat.mod_two_eq_zero_or_one n with hn0 | hn1
        · rw [hn0]
        · -- n odd: then a (n-1) is even too, and both would be in {4,6,10}
          exfalso
          have hprev : a (n - 1) % 2 = 0 := by
            have h1 : (n - 1) % 2 = 0 := by omega
            omega
          have heven : (a (n - 1) + a n) % 2 = 0 := by omega
          have hle14 := brilliant_even_le_fourteen hbr heven
          have hle10 : a n ≤ 10 := by omega
          have hle10' : a (n - 1) ≤ 10 := by omega
          rcases semiprime_even_le_ten hsemi hpar hle10 with h | h | h
          · exact hfresh (h ▸ h4mem)
          · exact hfresh (h ▸ h6mem)
          · have hne10 : a (n - 1) ≠ 10 := by
              intro hh
              apply hfresh
              have h10 : a n ∈ terms k := by rw [h, ← hh]; exact hprev_mem
              exact h10
            rcases semiprime_even_le_ten hsemi' hprev hle10' with h' | h' | h'
            · exact hfresh' (h' ▸ h4mem')
            · exact hfresh' (h' ▸ h6mem')
            · exact hne10 h'
      · -- a n odd
        rw [hpar]
        rcases Nat.mod_two_eq_zero_or_one n with hn0 | hn1
        · -- n even: a (n-1) is odd too, so both are 9
          exfalso
          have hprev : a (n - 1) % 2 = 1 := by
            have h1 : (n - 1) % 2 = 1 := by omega
            omega
          have heven : (a (n - 1) + a n) % 2 = 0 := by omega
          have hle14 := brilliant_even_le_fourteen hbr heven
          have hle10 : a n ≤ 10 := by omega
          have hle10' : a (n - 1) ≤ 10 := by omega
          have an9 : a n = 9 := semiprime_odd_le_ten hsemi hpar hle10
          have ap9 : a (n - 1) = 9 := semiprime_odd_le_ten hsemi' hprev hle10'
          apply hfresh
          have : a n ∈ terms k := by rw [an9, ← ap9]; exact hprev_mem
          exact this
        · rw [hn1]


lemma terms_succ (k : ℕ) : terms (k + 1) = a (k + 2) :: terms k := rfl

/-- Unfolding of `a` at index `k + 2`: it is the `sInf` of the greedy candidate set (the set `G k`,
written out). -/


lemma a_eq_sInf {n : ℕ} (hn : 2 ≤ n) :
    a n = sInf {m : ℕ | IsSemiprime m ∧ m ∉ terms (n - 2) ∧
      IsBrilliant ((terms (n - 2)).headD 0 + m)} := by
  rw [show n = n - 2 + 2 from by omega]
  rfl

/-! ### Bookkeeping: used terms are fresh, values lie in `terms k` -/

/-- Every earlier value is still in `terms k`: `terms k` lists `a (k+1), …, a 1`. -/

lemma value_mem_terms {j k : ℕ} (hj : 1 ≤ j) (hk : j ≤ k + 1) : a j ∈ terms k := by
  induction k with
  | zero =>
    have hj1 : j = 1 := by omega
    subst hj1
    simp [terms, a_one]
  | succ k ih =>
    rw [terms_succ]
    by_cases h : j = k + 2
    · subst h
      simp
    · exact List.mem_cons_of_mem _ (ih (by omega))

/-- A genuine (attained) term is not among the previously used terms. -/

lemma not_mem_terms_of_nonempty {k : ℕ}
    (h : ∃ m : ℕ, IsSemiprime m ∧ m ∉ terms k ∧ IsBrilliant ((terms k).headD 0 + m)) :
    a (k + 2) ∉ terms k := by
  have hm : sInf {m : ℕ | IsSemiprime m ∧ m ∉ terms k ∧
      IsBrilliant ((terms k).headD 0 + m)}
      ∈ {m : ℕ | IsSemiprime m ∧ m ∉ terms k ∧
        IsBrilliant ((terms k).headD 0 + m)} :=
    Nat.sInf_mem (show ({m : ℕ | IsSemiprime m ∧ m ∉ terms k ∧
        IsBrilliant ((terms k).headD 0 + m)} : Set ℕ).Nonempty from h)
  rw [← a_succ_succ k] at hm
  exact hm.2.1


lemma isSemiprime_four : IsSemiprime 4 :=
  semiprime_iff.mpr ⟨2, 2, by norm_num, by norm_num, by norm_num⟩

/-! ### Injectivity and the bijection half -/

/-- Terms are pairwise distinct: injectivity of the sequence on the positive indices. -/

lemma injOn_pos
    (Hall : ∀ k : ℕ, ∃ m : ℕ, IsSemiprime m ∧ m ∉ terms k ∧
      IsBrilliant ((terms k).headD 0 + m)) :
    Set.InjOn a {n : ℕ | 1 ≤ n} := by
  intro i hi j hj hij
  have hi1 : 1 ≤ i := by simpa using hi
  have hj1 : 1 ≤ j := by simpa using hj
  by_contra hne
  rcases Nat.lt_or_gt_of_ne hne with hlt | hlt
  · have hk : j - 2 + 2 = j := by omega
    have hmemi : a i ∈ terms (j - 2) := value_mem_terms (by omega) (by omega)
    have hnot : a j ∉ terms (j - 2) := hk ▸ not_mem_terms_of_nonempty (Hall (j - 2))
    exact hnot (hij ▸ hmemi)
  · have hk : i - 2 + 2 = i := by omega
    have hmemj : a j ∈ terms (i - 2) := value_mem_terms (by omega) (by omega)
    have hnot : a i ∉ terms (i - 2) := hk ▸ not_mem_terms_of_nonempty (Hall (i - 2))
    exact hnot (hij.symm ▸ hmemj)

/-- **The bijection half**, from nonemptiness of the greedy sets plus surjectivity onto the
semiprimes.  Values are semiprimes and pairwise distinct; surjectivity is the hypothesis. -/

lemma bijOn_of_surj
    (Hall : ∀ k : ℕ, ∃ m : ℕ, IsSemiprime m ∧ m ∉ terms k ∧
      IsBrilliant ((terms k).headD 0 + m))
    (Hsurj : ∀ m : ℕ, IsSemiprime m → ∃ n : ℕ, 1 ≤ n ∧ a n = m) :
    Set.BijOn a {n : ℕ | 1 ≤ n} {m : ℕ | IsSemiprime m} := by
  refine ⟨?_, injOn_pos Hall, ?_⟩
  · intro n hn
    have hn1' : 1 ≤ n := by simpa using hn
    rcases Nat.lt_or_ge n 2 with h1 | h2
    · have hn1 : n = 1 := by omega
      rw [hn1, a_one]
      exact isSemiprime_four
    · have hm : sInf {m : ℕ | IsSemiprime m ∧ m ∉ terms (n - 2) ∧
          IsBrilliant ((terms (n - 2)).headD 0 + m)}
          ∈ {m : ℕ | IsSemiprime m ∧ m ∉ terms (n - 2) ∧
            IsBrilliant ((terms (n - 2)).headD 0 + m)} :=
        Nat.sInf_mem (show ({m : ℕ | IsSemiprime m ∧ m ∉ terms (n - 2) ∧
            IsBrilliant ((terms (n - 2)).headD 0 + m)} : Set ℕ).Nonempty from Hall (n - 2))
      rw [← a_eq_sInf h2] at hm
      exact hm.1
  · intro m hm
    obtain ⟨n, hn, hna⟩ := Hsurj m hm
    exact ⟨n, hn, hna⟩

lemma mem_terms : ∀ (j k : ℕ), 1 ≤ j → j ≤ k + 1 → a j ∈ terms k := by
  intro j k
  induction k with
  | zero =>
      intro hj hj1
      have hj' : j = 1 := by omega
      subst hj'
      have ht : terms 0 = [4] := rfl
      rw [ht]
      exact List.mem_singleton.mpr rfl
  | succ k ih =>
      intro hj hj2
      show a j ∈ next (terms k) :: terms k
      by_cases h : j = k + 2
      · subst h
        exact List.mem_cons_self ..
      · exact List.mem_cons_of_mem _ (ih hj (by omega))

/-- Every element of `terms k` is a value of the sequence at a positive index. -/

lemma exists_a_of_mem_terms : ∀ {k m : ℕ}, m ∈ terms k → ∃ j : ℕ, 1 ≤ j ∧ a j = m := by
  intro k
  induction k with
  | zero =>
      intro m h
      have hm : m = 4 := List.mem_singleton.mp h
      exact ⟨1, le_rfl, by rw [hm]; rfl⟩
  | succ k ih =>
      intro m h
      rcases List.mem_cons.mp h with h' | h'
      · exact ⟨k + 2, by omega, by rw [h']; rfl⟩
      · exact ih h'

/-- Companion exhaustion: a semiprime that never appears loses all brilliant-compatible heads
after finitely many steps. -/

lemma never_used_eventually_avoids (m : ℕ) (hm : IsSemiprime m)
    (hnever : ∀ n : ℕ, 1 ≤ n → a n ≠ m) :
    ∃ K : ℕ, ∀ k : ℕ, K ≤ k → ¬ IsBrilliant (a (k + 1) + m) := by
  -- `m` is fresh at every step
  have hnot : ∀ k : ℕ, m ∉ terms k := by
    intro k hk
    obtain ⟨j, hj1, hj2⟩ := exists_a_of_mem_terms hk
    exact hnever j hj1 hj2
  -- at a brilliant-compatible step, `m` itself is a candidate
  have hmemG : ∀ k : ℕ, IsBrilliant (a (k + 1) + m) →
      m ∈ {p : ℕ | IsSemiprime p ∧ p ∉ terms k ∧ IsBrilliant ((terms k).headD 0 + p)} := by
    intro k hb
    refine ⟨hm, hnot k, ?_⟩
    rw [headD_terms]
    exact hb
  -- ... so the greedy value is `≤ m`, and not `m`, hence a fresh semiprime below `m`
  have key : ∀ k : ℕ, IsBrilliant (a (k + 1) + m) → a (k + 2) < m := by
    intro k hb
    have hmg := hmemG k hb
    have hle : sInf {p : ℕ | IsSemiprime p ∧ p ∉ terms k ∧
        IsBrilliant ((terms k).headD 0 + p)} ≤ m := Nat.sInf_le hmg
    have hlt : sInf {p : ℕ | IsSemiprime p ∧ p ∉ terms k ∧
        IsBrilliant ((terms k).headD 0 + p)} < m := by
      rcases lt_or_eq_of_le hle with h | h
      · exact h
      · exfalso
        exact hnever (k + 2) (by omega) (by rw [a_succ_succ, ← h])
    rwa [a_succ_succ]
  have fresh : ∀ k : ℕ, IsBrilliant (a (k + 1) + m) → a (k + 2) ∉ terms k := by
    intro k hb
    have hsinf := Nat.sInf_mem (⟨m, hmemG k hb⟩ :
      ({p : ℕ | IsSemiprime p ∧ p ∉ terms k ∧
        IsBrilliant ((terms k).headD 0 + p)} : Set ℕ).Nonempty)
    show a (k + 2) ∉ terms k
    rw [a_succ_succ]
    exact hsinf.2.1
  -- the set of brilliant-compatible steps is finite: `k ↦ a (k+2)` is injective on it and
  -- lands in `{0, ..., m-1}`
  set S : Set ℕ := {k : ℕ | IsBrilliant (a (k + 1) + m)} with hS
  have hinj : Set.InjOn (fun k : ℕ => a (k + 2)) S := by
    intro k1 hk1 k2 hk2 heq
    rw [hS] at hk1 hk2
    have heq' : a (k1 + 2) = a (k2 + 2) := heq
    rcases lt_trichotomy k1 k2 with h | h | h
    · exfalso
      have hmem : a (k1 + 2) ∈ terms k2 := mem_terms (k1 + 2) k2 (by omega) (by omega)
      have hfr := fresh k2 hk2
      rw [← heq'] at hfr
      exact hfr hmem
    · exact h
    · exfalso
      have hmem : a (k2 + 2) ∈ terms k1 := mem_terms (k2 + 2) k1 (by omega) (by omega)
      have hfr := fresh k1 hk1
      rw [heq'] at hfr
      exact hfr hmem
  have hfin : S.Finite := by
    have himg : ((fun k : ℕ => a (k + 2)) '' S).Finite := by
      refine Set.Finite.subset (Finset.finite_toSet (Finset.range m)) ?_
      rintro v ⟨k, hk, rfl⟩
      rw [hS] at hk
      have := key k hk
      simpa using this
    exact himg.of_finite_image hinj
  -- a finite set of indices is bounded
  refine ⟨hfin.toFinset.sup id + 1, ?_⟩
  intro k hk hb
  have hkS : k ∈ S := hb
  have hle : k ≤ hfin.toFinset.sup id := by
    have := Finset.le_sup (s := hfin.toFinset) (f := id) (hfin.mem_toFinset.mpr hkS)
    simpa using this
  omega

/-- The permutation half from head supply: if every semiprime `m` is brilliant-compatible with
the heads `a (k+1)` at arbitrarily large steps, then every semiprime occurs as a term. -/

lemma surj_of_gap
    (hgap : ∀ (m : ℕ), IsSemiprime m → ∀ N : ℕ, ∃ k : ℕ, N ≤ k ∧ IsBrilliant (a (k + 1) + m)) :
    ∀ m : ℕ, IsSemiprime m → ∃ n : ℕ, 1 ≤ n ∧ a n = m := by
  intro m hm
  by_contra hcon
  have hnever : ∀ n : ℕ, 1 ≤ n → a n ≠ m := by
    intro n hn heq
    exact hcon ⟨n, hn, heq⟩
  obtain ⟨K, hK⟩ := never_used_eventually_avoids m hm hnever
  obtain ⟨k, hkK, hb⟩ := hgap m hm K
  exact hK k hkK hb

lemma w1_headD_terms (k : ℕ) : (terms k).headD 0 = a (k + 1) := rfl

/-- Unfolding of `a` at index `k+2`: it is the `sInf` of the greedy candidate set. -/

lemma w1_a_succ_succ (k : ℕ) :
    a (k + 2) = sInf ({m : ℕ | IsSemiprime m ∧ m ∉ terms k ∧
      IsBrilliant ((terms k).headD 0 + m)} : Set ℕ) := rfl

/-- The list `terms (k+1)` is the head followed by `terms k`. -/

lemma w1_terms_succ (k : ℕ) : terms (k + 1) = a (k + 2) :: terms k := rfl


lemma w1_a_one : a 1 = 4 := rfl

/-! ### Semiprimes are products of two primes -/

/-- `IsSemiprime m` iff `m` is a product of two primes. -/

lemma w1_semiprime_iff {m : ℕ} : IsSemiprime m ↔ ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ m = p * q := by
  constructor
  · intro h
    unfold IsSemiprime at h
    have h0 : m ≠ 0 := by rintro rfl; simp at h
    obtain ⟨p, q, hpq⟩ := List.length_eq_two.mp h
    refine ⟨p, q, ?_, ?_, ?_⟩
    · exact Nat.prime_of_mem_primeFactorsList (by rw [hpq]; simp)
    · exact Nat.prime_of_mem_primeFactorsList (by rw [hpq]; simp)
    · have hprod := Nat.prod_primeFactorsList h0
      rw [hpq] at hprod
      simpa using hprod.symm
  · rintro ⟨p, q, hp, hq, rfl⟩
    have hperm : List.Perm [p, q] ((p * q).primeFactorsList) :=
      Nat.primeFactorsList_unique (n := p * q) (l := [p, q]) (by simp) (by simp [hp, hq])
    unfold IsSemiprime
    rw [← hperm.length_eq]
    simp

/-- A semiprime is at least `4`. -/

lemma w1_four_le {m : ℕ} (h : IsSemiprime m) : 4 ≤ m := by
  obtain ⟨p, q, hp, hq, rfl⟩ := w1_semiprime_iff.mp h
  have hp2 : 2 ≤ p := hp.two_le
  have hq2 : 2 ≤ q := hq.two_le
  nlinarith [Nat.mul_le_mul hp2 hq2]

/-- A prime squared is a semiprime. -/

lemma w1_semiprime_sq {p : ℕ} (hp : p.Prime) : IsSemiprime (p * p) :=
  w1_semiprime_iff.mpr ⟨p, p, hp, hp, rfl⟩

/-- A prime squared is brilliant (the two factors have one digit length, being equal). -/

lemma w1_brilliant_sq {p : ℕ} (hp : p.Prime) : IsBrilliant (p * p) :=
  ⟨p, p, hp, hp, rfl, rfl⟩

/-! ### A finite bound for the used values -/

/-- Every used value is at most the sum of the list. -/

lemma w1_le_sum_terms (k : ℕ) : ∀ m ∈ terms k, m ≤ (terms k).sum := by
  induction k with
  | zero => intro m hm; simp only [terms, List.mem_singleton, List.sum_singleton] at hm ⊢; omega
  | succ k ih =>
      intro m hm
      rw [w1_terms_succ] at hm ⊢
      rcases List.mem_cons.mp hm with rfl | hm'
      · simp
      · have := ih m hm'
        simp only [List.sum_cons]
        omega

/-! ### Infinitely many brilliant semiprimes, hence a fresh one -/

/-- There is a brilliant semiprime outside any `terms k`: take `m = p * p` for a prime `p` beyond the
sum of the list. -/

lemma w1_exists_fresh_brilliant (k : ℕ) :
    ∃ m : ℕ, m ∉ terms k ∧ IsSemiprime m ∧ IsBrilliant m := by
  obtain ⟨p, hp, hprime⟩ := Nat.exists_infinite_primes ((terms k).sum + 2)
  refine ⟨p * p, ?_, w1_semiprime_sq hprime, w1_brilliant_sq hprime⟩
  intro hmem
  have hle := w1_le_sum_terms k (p * p) hmem
  have hp2 : 2 ≤ p := hprime.two_le
  nlinarith [Nat.mul_le_mul hp2 hp2]

/-! ### The head-`0` case is free -/

/-- If the head is `0`, then `head + m = m`, so the fresh brilliant semiprime supplied above is a
witness. -/

lemma w1_G_nonempty_of_head_zero (k : ℕ) (h : (terms k).headD 0 = 0) :
    ∃ m : ℕ, IsSemiprime m ∧ m ∉ terms k ∧ IsBrilliant ((terms k).headD 0 + m) := by
  obtain ⟨m, hmL, hsem, hbr⟩ := w1_exists_fresh_brilliant k
  exact ⟨m, hsem, hmL, by rw [h, Nat.zero_add]; exact hbr⟩

/-- A positive head is a semiprime: for `k = 0` it is `a 1 = 4`, and for `k = j+1` it is the nonzero
`sInf` of an inhabited candidate set. -/

lemma w1_head_semiprime_of_pos (k : ℕ) (h : 0 < (terms k).headD 0) :
    IsSemiprime ((terms k).headD 0) := by
  cases k with
  | zero =>
      rw [w1_headD_terms, w1_a_one]
      exact w1_semiprime_iff.mpr ⟨2, 2, Nat.prime_two, Nat.prime_two, by norm_num⟩
  | succ j =>
      rw [w1_headD_terms] at h ⊢
      show IsSemiprime (a (j + 2))
      have h' : 0 < a (j + 2) := h
      have hne : a (j + 2) ≠ 0 := by omega
      have hne' :
          ({m : ℕ | IsSemiprime m ∧ m ∉ terms j ∧
            IsBrilliant ((terms j).headD 0 + m)} : Set ℕ).Nonempty := by
        rw [Set.nonempty_iff_ne_empty]
        intro hemp
        exact hne (by rw [w1_a_succ_succ j, hemp, Nat.sInf_empty])
      have hm : sInf ({m : ℕ | IsSemiprime m ∧ m ∉ terms j ∧
            IsBrilliant ((terms j).headD 0 + m)} : Set ℕ) ∈
          ({m : ℕ | IsSemiprime m ∧ m ∉ terms j ∧
            IsBrilliant ((terms j).headD 0 + m)} : Set ℕ) :=
        Nat.sInf_mem hne'
      rw [w1_a_succ_succ j]
      exact hm.1

/-! ### A step with positive head is nonempty, given the gap -/

/-- The gap applied at the head itself, with freshness list `terms k`. -/

lemma w1_G_nonempty_of_gap
    (hg : ∀ (h : ℕ), IsSemiprime h → ∀ L : Finset ℕ,
      ∃ m : ℕ, m ∉ L ∧ IsSemiprime m ∧ IsBrilliant (h + m))
    (k : ℕ) (h : 0 < (terms k).headD 0) :
    ∃ m : ℕ, IsSemiprime m ∧ m ∉ terms k ∧ IsBrilliant ((terms k).headD 0 + m) := by
  obtain ⟨m, hmL, hsem, hbr⟩ :=
    hg ((terms k).headD 0) (w1_head_semiprime_of_pos k h) (terms k).toFinset
  exact ⟨m, hsem, by simpa [List.mem_toFinset] using hmL, hbr⟩

/-- The named Chen gap gives the Hall property: split on the head; head `0` is the free case, a
positive head is a semiprime and the gap supplies a fresh witness. -/

lemma hall_of_chenGap
    (hg : ∀ (h : ℕ), IsSemiprime h → ∀ L : Finset ℕ,
      ∃ m : ℕ, m ∉ L ∧ IsSemiprime m ∧ IsBrilliant (h + m)) :
    ∀ k : ℕ, ∃ m : ℕ, IsSemiprime m ∧ m ∉ terms k ∧
      IsBrilliant ((terms k).headD 0 + m) := by
  intro k
  rcases Nat.eq_zero_or_pos ((terms k).headD 0) with h0 | hpos
  · exact w1_G_nonempty_of_head_zero k h0
  · exact w1_G_nonempty_of_gap hg k hpos

/-! ### The two hypotheses and the assembly -/

/-- The Chen-type gap: every semiprime is a brilliant number minus a fresh semiprime.
Stated with no reference to the sequence. -/
def H1 : Prop :=
  ∀ (h : ℕ), IsSemiprime h → ∀ L : Finset ℕ,
    ∃ m : ℕ, m ∉ L ∧ IsSemiprime m ∧ IsBrilliant (h + m)

/-- The head supply: every semiprime `m` is brilliant-compatible with heads `a (k+1)` at
arbitrarily large steps `k`. -/
def H2 : Prop :=
  ∀ (m : ℕ), IsSemiprime m → ∀ N : ℕ, ∃ k : ℕ, N ≤ k ∧ IsBrilliant (a (k + 1) + m)

/-- **The target, from the two gaps.** `H1` makes every greedy candidate set nonempty (so each chosen
value is a fresh semiprime, giving the parity law and injectivity), and `H2` then rules out a semiprime
that never appears. -/
theorem main : H1 → H2 → type_of% @OMA.S_oeis_a338378.main := by
  intro h1 h2
  have hall : ∀ k : ℕ, ∃ m : ℕ, IsSemiprime m ∧ m ∉ terms k ∧ IsBrilliant ((terms k).headD 0 + m) :=
    hall_of_chenGap h1
  exact ⟨parity_of_nonempty hall, bijOn_of_surj hall (surj_of_gap h2)⟩

end OMA.R_oeis_a338378_R2
