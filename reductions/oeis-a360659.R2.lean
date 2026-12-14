import OMAStatements.S_oeis_a360659

/-!
Credit: @vick33, Codex. Source: https://oeis.org/A360659.
The earlier R1 separates the two OEIS assertions. This reduction selects
a minimizer of a second integer objective to handle ties and checks the
cost of correcting an inversion. The accompanying written localization
uses Granville and Soundararajan, Ann. of Math. 153 (2001), Corollary 1.
-/

namespace OMA.R_oeis_a360659_R2

open OMA.S_oeis_a360659

/-- If an inversion extends outside the prescribed window, find one exchange.
    The companion analysis proves this implication for all sufficiently large n
    by excluding exterior inversions altogether. -/
def H1 : Prop :=
  let flip := fun (s : ℕ → ℤ) (p q : ℕ) => if q = p then -s q else s q
  let oddLayer := fun (s : ℕ → ℤ) (p n : ℕ) => ∑ k ∈ Finset.Icc 1 n, if Odd (k.factorization p) then val s k else 0
  let Admissible := fun (s : ℕ → ℤ) => ∀ p : ℕ, p.Prime → s p = 1 ∨ s p = -1
  let Inv := fun (n : ℕ) (s : ℕ → ℤ) (p q : ℕ) => p.Prime ∧ q.Prime ∧ p < q ∧ q ≤ n ∧ s p = -1 ∧ s q = 1
  let Window := fun (n p : ℕ) => n^3 < p^8 ∧ p^21 < n^8
  let Exchange := fun (n : ℕ) (s : ℕ → ℤ) => ∃ p q : ℕ, Inv n s p q ∧ 0 ≤ oddLayer s p n + oddLayer (flip s p) q n
  ∀ n : ℕ, 22 ≤ n → ∀ s : ℕ → ℤ, Admissible s → S s n = a n →
    (∃ p q : ℕ, Inv n s p q ∧ ¬(Window n p ∧ Window n q)) → Exchange n s

/-- The remaining exchange question concerns configurations whose inverted
    prime pairs are confined to the fixed window. -/
def H2 : Prop :=
  let flip := fun (s : ℕ → ℤ) (p q : ℕ) => if q = p then -s q else s q
  let oddLayer := fun (s : ℕ → ℤ) (p n : ℕ) => ∑ k ∈ Finset.Icc 1 n, if Odd (k.factorization p) then val s k else 0
  let Admissible := fun (s : ℕ → ℤ) => ∀ p : ℕ, p.Prime → s p = 1 ∨ s p = -1
  let Inv := fun (n : ℕ) (s : ℕ → ℤ) (p q : ℕ) => p.Prime ∧ q.Prime ∧ p < q ∧ q ≤ n ∧ s p = -1 ∧ s q = 1
  let Window := fun (n p : ℕ) => n^3 < p^8 ∧ p^21 < n^8
  let Exchange := fun (n : ℕ) (s : ℕ → ℤ) => ∃ p q : ℕ, Inv n s p q ∧ 0 ≤ oddLayer s p n + oddLayer (flip s p) q n
  ∀ n : ℕ, 22 ≤ n → ∀ s : ℕ → ℤ, Admissible s → S s n = a n →
    (∃ p q : ℕ, Inv n s p q) →
    (∀ p q : ℕ, Inv n s p q → Window n p ∧ Window n q) → Exchange n s

/-- The separate strict Liouville inequality of R1.H2.
    An existing checker-tested proof is recorded in upstream PR 143712. -/
def H3 : Prop := ∀ n : ℕ, 20 < n → a n < S (fun _ => -1) n

theorem main : H1 → H2 → H3 → type_of% @OMA.S_oeis_a360659.main := by
  let flip := fun (s : ℕ → ℤ) (p q : ℕ) => if q = p then -s q else s q
  let oddLayer := fun (s : ℕ → ℤ) (p n : ℕ) => ∑ k ∈ Finset.Icc 1 n, if Odd (k.factorization p) then val s k else 0
  let Admissible := fun (s : ℕ → ℤ) => ∀ p : ℕ, p.Prime → s p = 1 ∨ s p = -1
  let Inv := fun (n : ℕ) (s : ℕ → ℤ) (p q : ℕ) => p.Prime ∧ q.Prime ∧ p < q ∧ q ≤ n ∧ s p = -1 ∧ s q = 1
  let Window := fun (n p : ℕ) => n^3 < p^8 ∧ p^21 < n^8
  let Exchange := fun (n : ℕ) (s : ℕ → ℤ) => ∃ p q : ℕ, Inv n s p q ∧ 0 ≤ oddLayer s p n + oddLayer (flip s p) q n
  let rank := fun (n : ℕ) (s : ℕ → ℤ) => ∑ r ∈ Finset.Icc 1 n, if s r = 1 then r else 0
  let values := fun (n : ℕ) => {v : ℤ | ∃ s : ℕ → ℤ, Admissible s ∧ S s n = v}
  have flip_admissible (s : ℕ → ℤ) (p : ℕ)
      (hs : ∀ q : ℕ, q.Prime → s q = 1 ∨ s q = -1) :
      ∀ q : ℕ, q.Prime → flip s p q = 1 ∨ flip s p q = -1 := by
    intro q hq
    by_cases e : q = p
    · subst q
      rcases hs p hq with h | h <;> simp [flip,h]
    · simpa [flip,e] using hs q hq
  have val_flip (s : ℕ → ℤ) (p k : ℕ) :
      val (flip s p) k = (-1 : ℤ) ^ k.factorization p * val s k := by
    unfold val
    have h (q : ℕ) : flip s p q = (if q = p then -1 else 1) * s q := by
      by_cases h : q = p <;> simp [flip,h]
    simp_rw [h, mul_pow]
    rw [Finset.prod_mul_distrib]
    congr 1
    by_cases hp : p ∈ k.primeFactors
    · rw [Finset.prod_eq_single p]
      · simp
      · intro q hq hne
        simp [hne]
      · exact fun h => (h hp).elim
    · have hz : k.factorization p = 0 := by
        exact Finsupp.notMem_support_iff.mp (by simpa only [Nat.support_factorization] using hp)
      simp [hp,hz]
  have sum_flip (s : ℕ → ℤ) (p n : ℕ) :
      S (flip s p) n = S s n - 2 * oddLayer s p n := by
    unfold S oddLayer
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro k hk
    rw [val_flip]
    rcases Nat.even_or_odd (k.factorization p) with he | ho
    · simp [he.neg_one_pow, Nat.not_odd_iff_even.mpr he]
    · simp [ho.neg_one_pow, ho]
      ring
  have val_abs (s : ℕ → ℤ) (hs : ∀ q : ℕ, q.Prime → s q = 1 ∨ s q = -1) (k : ℕ) :
      |val s k| = 1 := by
    rw [val, Finset.abs_prod]
    apply Finset.prod_eq_one
    intro q hq
    rcases hs q (Nat.prime_of_mem_primeFactors hq) with h | h <;> simp [abs_pow,h]
  have rank_swap (n : ℕ) (s : ℕ → ℤ) {p q : ℕ} (h : Inv n s p q) :
      rank n (flip (flip s p) q) < rank n s := by
    obtain ⟨hp,hq,hpq,hqn,hpneg,hqpos⟩ := h
    have hpI : p ∈ Finset.Icc 1 n := Finset.mem_Icc.mpr ⟨hp.pos,by omega⟩
    have hqI : q ∈ Finset.Icc 1 n := Finset.mem_Icc.mpr ⟨hq.pos,hqn⟩
    have eq : rank n (flip (flip s p) q) + q = rank n s + p := by
      unfold rank
      have term (t : ℕ) (ht : t ∈ Finset.Icc 1 n) :
          t = ∑ r ∈ Finset.Icc 1 n, (if r = t then r else 0) := by
        rw [Finset.sum_ite_eq' (Finset.Icc 1 n) t (fun r => r),if_pos ht]
      conv_lhs => rhs; rw [term q hqI]
      conv_rhs => rhs; rw [term p hpI]
      rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro i hi
      by_cases ep : i = p
      · subst i; simp [flip,hpq.ne,hpneg]
      · by_cases eq : i = q
        · subst i; simp [flip,hpq.ne',hqpos]
        · simp [flip,ep,eq]
    omega
  have sum_bound (n : ℕ) (s : ℕ → ℤ) (hs : Admissible s) :
      -(n : ℤ) ≤ S s n := by
    unfold S
    calc
      _ = ∑ _k ∈ Finset.Icc 1 n, (-1 : ℤ) := by simp
      _ ≤ _ := Finset.sum_le_sum fun k _ => by have h := (abs_le.mp (le_of_eq (val_abs s hs k))).1; exact h
  have values_bdd (n : ℕ) : BddBelow (values n) :=
    ⟨-(n : ℤ), fun _ ⟨s,hs,e⟩ => e ▸ sum_bound n s hs⟩
  have canonical (n : ℕ) :
      ∃ s : ℕ → ℤ, Admissible s ∧ S s n = a n ∧
        ∀ g : ℕ → ℤ, Admissible g → S g n = a n → rank n s ≤ rank n g := by
    classical
    have ne : (values n).Nonempty := ⟨_,fun _ => 1,fun _ _ => Or.inl rfl,rfl⟩
    obtain ⟨s, hs, he⟩ := Int.csInf_mem ne (values_bdd n)
    have ex : ∃ t : ℕ, ∃ s : ℕ → ℤ, Admissible s ∧ S s n = a n ∧ rank n s = t :=
      ⟨_,s,hs,he,rfl⟩
    obtain ⟨g,hg,hge,hgr⟩ := Nat.find_spec ex
    exact ⟨g,hg,hge,fun k hk he => hgr ▸ Nat.find_min' ex ⟨k,hk,he,rfl⟩⟩
  have no_inversion_threshold {n : ℕ} {s : ℕ → ℤ} (hs : Admissible s)
      (hn : ∀ p q : ℕ, ¬ Inv n s p q) : ∃ j : ℕ, S (initSigns j) n = S s n := by
    classical
    have ex : ∃ r : ℕ, r.Prime ∧ (n < r ∨ s r = -1) := by
      obtain ⟨r, hr, hp⟩ := Nat.exists_infinite_primes (n+1)
      exact ⟨r,hp,Or.inl (by omega)⟩
    let c := Nat.find ex
    have hc : c.Prime ∧ (n < c ∨ s c = -1) := Nat.find_spec ex
    refine ⟨Nat.count Nat.Prime c, Finset.sum_congr rfl fun k hk => ?_⟩
    unfold val
    have hkI := Finset.mem_Icc.mp hk
    apply Finset.prod_congr rfl
    intro r hr
    have hpr := Nat.prime_of_mem_primeFactors hr
    have hrn : r ≤ n := (Nat.le_of_mem_primeFactors hr).trans hkI.2
    have hval : initSigns (Nat.count Nat.Prime c) r = s r := by
      unfold initSigns
      rw [Nat.nth_count hc.1]
      by_cases hrc : r < c
      · rw [if_pos hrc]
        rcases hs r hpr with h | h
        · exact h.symm
        · exact (Nat.find_min ex hrc ⟨hpr,Or.inr h⟩).elim
      · rw [if_neg hrc]
        have hcn : c ≤ n := by omega
        have hneg : s c = -1 := hc.2.resolve_left (by omega)
        rcases eq_or_lt_of_le (Nat.le_of_not_gt hrc) with e | e
        · simpa [e] using hneg.symm
        · rcases hs r hpr with h | h
          · exact (hn c r ⟨hc.1,hpr,e,hrn,hneg,h⟩).elim
          · exact h.symm
    rw [hval]
  intro exterior interior strict
  refine ⟨?_,strict⟩
  intro n hn
  obtain ⟨s,hs,hmin,hcanon⟩ := canonical n
  have none : ∀ p q : ℕ, ¬ Inv n s p q := by
    intro p q inv
    have exchange : Exchange n s := by
      classical
      by_cases h : ∃ p q : ℕ, Inv n s p q ∧ ¬(Window n p ∧ Window n q)
      · exact exterior n hn s hs hmin h
      · exact interior n hn s hs hmin ⟨p,q,inv⟩ fun r t hrt =>
          by_contra fun bad => h ⟨r,t,hrt,bad⟩
    obtain ⟨r,t,hrt,hgain⟩ := exchange
    have hvalid : Admissible (flip (flip s r) t) :=
      flip_admissible _ _ (flip_admissible _ _ hs)
    have hle : a n ≤ S (flip (flip s r) t) n :=
      csInf_le (values_bdd n) (show S (flip (flip s r) t) n ∈ values n from ⟨_,hvalid,rfl⟩)
    have he : S (flip (flip s r) t) n = a n := by
      apply le_antisymm _ hle
      rw [sum_flip, sum_flip,hmin]
      omega
    exact (Nat.not_lt_of_ge (hcanon _ hvalid he)) (rank_swap n s hrt)
  obtain ⟨j,hj⟩ := no_inversion_threshold hs none
  exact ⟨j,hj.trans hmin⟩

end OMA.R_oeis_a360659_R2
