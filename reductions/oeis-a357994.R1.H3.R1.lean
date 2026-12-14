import OMAReductions.R_oeis_a357994_R1

-- Reduction oeis-a357994.R1.H3.R1 of step oeis-a357994.R1.H3
-- Credit: @TheBeems

/-!
# A357994: odd prime powers from first joint occurrences

For a fixed odd prime `p`, consider large primes `q` that first share a term
with `p` while a prime at most `p * n²` still divides no term. The reduction
pairs an upper bound on the exceptional composite selectors with a supply
of more than `n` such partners.
-/

namespace OMA.R_oeis_a357994_R1_H3_R1

open OMA.S_oeis_a357994 Sycamore357994

/-- There are at most `n` exceptional large prime multipliers of composite
selectors while some prime at most `p * n²` still divides no term. -/
def H1 : Prop :=
  ∀ p : ℕ, p.Prime → p ≠ 2 → ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
    ∃ E : Finset ℕ, E.card ≤ n ∧
      ∀ q : ℕ, q.Prime → n * n ≤ q →
        ∀ (k x y : ℕ) (l : List ℕ), seqList k = x :: y :: l →
          let d := x.primeFactors.prod id
          1 < d → ¬ d.Prime →
          nxt (seqList k) = firstNew d (seqList k) →
          nxt (seqList k) = d * q →
          (∃ L : ℕ, L.Prime ∧ L ≤ p * (n * n) ∧
            ∀ t ∈ seqList (k + 1), ¬ L ∣ t) →
          q ∈ E

/-- At arbitrarily large scales, more than `n` large primes have a first
joint occurrence with `p` while a prime at most `p * n²` is still absent. -/
def H2 : Prop :=
  ∀ p : ℕ, p.Prime → p ≠ 2 → ∀ N : ℕ, ∃ n : ℕ, N ≤ n ∧
    ∃ Q : Finset ℕ, n < Q.card ∧
      ∀ q ∈ Q, q.Prime ∧ p < q ∧ n * n ≤ q ∧
        ∃ k : ℕ, n ≤ k ∧ p ∣ nxt (seqList k) ∧ q ∣ nxt (seqList k) ∧
          (∀ t ∈ seqList k, ¬ (p ∣ t ∧ q ∣ t)) ∧
          ∃ L : ℕ, L.Prime ∧ L ≤ p * (n * n) ∧
            ∀ t ∈ seqList (k + 1), ¬ L ∣ t

section

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/e0dfb0cc794637d33127087327143083939f1fb4/proofs/oeis-a357994.R1.H2.lean#L33-L42 (via LTS Wiki)
private theorem fold_constant (l : List ℕ) (v : ℕ)
    (h : ∀ x ∈ l, x = v) :
    l.foldr max 0 = if l = [] then 0 else v := by
  induction l with
  | nil => simp
  | cons b l ih =>
    have hb : b = v := h b (by simp)
    have ht : ∀ x ∈ l, x = v := fun x hx => h x (by simp [hx])
    rw [List.foldr_cons, hb, ih ht]
    by_cases he : l = [] <;> simp [he]

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/e0dfb0cc794637d33127087327143083939f1fb4/proofs/oeis-a357994.R1.H2.lean#L44-L67 (via LTS Wiki)
private theorem nxt_unique {x y p : ℕ} (hx : 0 < x) (hp : p.Prime)
    (hpx : p ∣ x) (hpy : ¬ p ∣ y)
    (hu : ∀ q, q.Prime → q ∣ x → (¬ q ∣ y) → q = p)
    (l : List ℕ) :
    nxt (x :: y :: l) = firstNew p (x :: y :: l) := by
  let c := (List.range (x + 1)).filter
    (fun q => decide (q.Prime ∧ q ∣ x ∧ ¬ q ∣ y))
  have hmem : p ∈ c := by
    apply List.mem_filter.mpr
    exact ⟨List.mem_range.mpr (by have := Nat.le_of_dvd hx hpx; omega),
      by simp [hp, hpx, hpy]⟩
  have hc : c ≠ [] := by
    intro he
    simpa [he] using hmem
  let vs := c.map (fun q => firstNew q (x :: y :: l))
  have hvs : vs ≠ [] := by simpa [vs] using hc
  have hall : ∀ v ∈ vs, v = firstNew p (x :: y :: l) := by
    intro v hv
    obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hv
    have hq' : q.Prime ∧ q ∣ x ∧ ¬ q ∣ y :=
      of_decide_eq_true (List.mem_filter.mp hq).2
    rw [hu q hq'.1 hq'.2.1 hq'.2.2]
  change (if c.isEmpty then _ else vs.foldr max 0) = _
  simp [List.isEmpty_iff, hc, fold_constant vs _ hall, hvs]

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/e0dfb0cc794637d33127087327143083939f1fb4/reductions/oeis-a357994.R1.lean#L40-L52 (via LTS Wiki)
private theorem max_origin (l : List ℕ) (h : l ≠ []) :
    l.foldr max 0 ∈ l := by
  induction l with
  | nil => contradiction
  | cons a t ih =>
    by_cases ht : t = []
    · simp [ht]
    · have mem := ih ht
      simp only [List.foldr_cons,List.mem_cons]
      by_cases le : t.foldr max 0 ≤ a
      · exact Or.inl (max_eq_left le)
      · rw [max_eq_right (by omega : a ≤ t.foldr max 0)]
        exact Or.inr mem

-- Adapted from Sycamore357994.selector in the parent reduction.
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/e0dfb0cc794637d33127087327143083939f1fb4/reductions/oeis-a357994.R1.lean#L54-L75
/-- The origin of the next term is either a prime or the radical of `x`. -/
private theorem selector_origin {x y : ℕ} (hx : 1 < x) (l : List ℕ) :
    ∃ d : ℕ, 1 < d ∧ d ∣ x ∧ (d.Prime ∨ d = x.primeFactors.prod id) ∧
      nxt (x :: y :: l) = firstNew d (x :: y :: l) := by
  let c := (List.range (x + 1)).filter (fun p => decide (p.Prime ∧ p ∣ x ∧ ¬ p ∣ y))
  by_cases hc : c = []
  · let d := x.primeFactors.prod id
    have hdx : d ∣ x := Nat.prod_primeFactors_dvd x
    have hd : 1 < d := by
      have hrad : 1 < UniqueFactorizationMonoid.radical x := Nat.one_lt_radical_iff.mpr hx
      rw [Nat.radical_eq_prod_primeFactors] at hrad
      exact hrad
    refine ⟨d, hd, hdx, Or.inr rfl, ?_⟩
    change (if c.isEmpty then _ else _) = _
    simp [hc, d]
  · let vs := c.map (fun p => firstNew p (x :: y :: l))
    have hv : vs ≠ [] := by simpa [vs] using hc
    obtain ⟨d, hd, he⟩ := List.mem_map.mp (max_origin vs hv)
    have h : d.Prime ∧ d ∣ x ∧ ¬ d ∣ y := of_decide_eq_true (List.mem_filter.mp hd).2
    refine ⟨d, h.1.one_lt, h.2.1, Or.inl h.1, ?_⟩
    change (if c.isEmpty then _ else vs.foldr max 0) = _
    simpa [List.isEmpty_iff, hc] using he.symm

private theorem late_prime_selector (hExceptional : H1) (hPartners : H2)
    {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) (N : ℕ) :
    ∃ k : ℕ, N ≤ k ∧ nxt (seqList k) = firstNew p (seqList k) := by
  obtain ⟨N₀, hExceptional⟩ := hExceptional p hp hp2
  obtain ⟨n, hn, Q, hQ, hPartners⟩ := hPartners p hp hp2 (max N N₀)
  obtain ⟨E, hE, hExceptional⟩ := hExceptional n ((le_max_right N N₀).trans hn)
  have hNn : N ≤ n := (le_max_left N N₀).trans hn
  obtain ⟨q, hqQ, hqE⟩ : ∃ q ∈ Q, q ∉ E := by
    by_contra hnone
    have hsub : Q ⊆ E := by
      intro q hq
      by_contra hqE
      exact hnone ⟨q, hq, hqE⟩
    exact (not_lt_of_ge ((Finset.card_le_card hsub).trans hE)) hQ
  obtain ⟨hq, hpq, hqn, k, hk, hpOut, hqOut, hOld, L, hLp, hLn, hMissing⟩ :=
    hPartners q hqQ
  have hNk : N ≤ k := hNn.trans hk
  obtain ⟨x, y, l, hList, hx⟩ := pair_form k
  obtain ⟨d, hd, hdx, hOrigin, hSelect⟩ := selector_origin hx (y := y) l
  have hWin : nxt (seqList k) = firstNew d (seqList k) := by simpa only [hList] using hSelect
  obtain ⟨m, hm, hFirst, _, hMin⟩ := first_spec (by omega : 0 < d) (seqList k)
  have hVal : nxt (seqList k) = d * m := hWin.trans hFirst
  have hpm : p ∣ d * m := hVal ▸ hpOut
  have hqm : q ∣ d * m := hVal ▸ hqOut
  have hxOld : x ∈ seqList k := by rw [hList]; simp
  have hmL : m < L := by
    by_contra! hLm
    refine hMissing (d * L) ?_ ⟨d, Nat.mul_comm d L⟩
    rw [seqList, hVal]
    rcases lt_or_eq_of_le hLm with hlt | heq
    · exact List.mem_cons_of_mem _ (hMin L hLp.pos hlt)
    · simp [heq]
  -- When one partner divides the selector, the other is the least multiplier.
  have multiplier {r s : ℕ} (hs : s.Prime) (hrd : r ∣ d) (hsd : ¬ s ∣ d)
      (hsOut : s ∣ d * m) (hOld' : ∀ t ∈ seqList k, ¬ (r ∣ t ∧ s ∣ t)) : m = s := by
    have hsm := (hs.dvd_mul.mp hsOut).resolve_left hsd
    apply le_antisymm ?_ (Nat.le_of_dvd hm hsm)
    by_contra! hlt
    exact hOld' (d * s) (hMin s hs.pos hlt)
      ⟨dvd_trans hrd ⟨s, rfl⟩, ⟨d, Nat.mul_comm d s⟩⟩
  by_cases hpd : p ∣ d
  · have hqd : ¬ q ∣ d := fun h => hOld x hxOld ⟨dvd_trans hpd hdx, dvd_trans h hdx⟩
    have hmEq : m = q := multiplier hq hpd hqd hqm hOld
    have hdPrime : d.Prime := by
      by_contra hNot
      have hRad := hOrigin.resolve_left hNot
      apply hqE
      apply hExceptional q hq hqn k x y l hList
      · simpa only [← hRad] using hd
      · simpa only [← hRad] using hNot
      · simpa only [← hRad] using hWin
      · simpa only [← hRad, hmEq] using hVal
      · exact ⟨L, hLp, hLn, hMissing⟩
    have hdp : p = d := ((Nat.dvd_prime hdPrime).mp hpd).resolve_left hp.ne_one
    exact ⟨k, hNk, by simpa only [← hdp] using hWin⟩
  · by_cases hqd : q ∣ d
    · have hpx : ¬ p ∣ x := fun h => hOld x hxOld ⟨h, dvd_trans hqd hdx⟩
      have hmEq : m = p := multiplier hp hqd hpd hpm (fun t ht h => hOld t ht ⟨h.2, h.1⟩)
      have hVal' : nxt (seqList k) = d * p := by simpa only [hmEq] using hVal
      have hList' : seqList (k + 1) = (d * p) :: x :: y :: l := by
        rw [seqList, hVal', hList]
      refine ⟨k + 1, by omega, ?_⟩
      rw [hList']
      apply nxt_unique (Nat.mul_pos (by omega : 0 < d) hp.pos) hp
        (show p ∣ d * p from ⟨d, Nat.mul_comm d p⟩) hpx
      intro r hr hrProd hrx
      have hrp := (hr.dvd_mul.mp hrProd).resolve_left (fun h => hrx (dvd_trans h hdx))
      exact ((Nat.dvd_prime hp).mp hrp).resolve_left hr.ne_one
    · exfalso
      obtain ⟨j, hj⟩ := (hp.dvd_mul.mp hpm).resolve_left hpd
      have hqj := (hq.dvd_mul.mp hqm).resolve_left hqd
      rw [hj] at hqj
      have hqnp : ¬ q ∣ p := by
        intro hqp
        exact ((Nat.dvd_prime hp).mp hqp).elim hq.ne_one (by omega : q ≠ p)
      obtain ⟨u, hu⟩ := (hq.dvd_mul.mp hqj).resolve_left hqnp
      have hpqm : p * q ∣ m := by
        refine ⟨u, ?_⟩
        rw [hj, hu, Nat.mul_assoc]
      have hqn' := Nat.mul_le_mul_left p hqn
      have hm' := Nat.le_of_dvd hm hpqm
      omega

private theorem eventually_above (b : ℕ) : ∃ N : ℕ, ∀ i ≥ N, b < a (i + 3) := by
  induction b with
  | zero => exact ⟨0, fun _ _ => pos_term (by omega)⟩
  | succ b ih =>
    obtain ⟨N, hN⟩ := ih
    by_cases hex : ∃ j : ℕ, a (j + 3) = b + 1
    · obtain ⟨j, hj⟩ := hex
      refine ⟨max N (j + 1), ?_⟩
      intro i hi
      have hNi := hN i ((le_max_left N (j + 1)).trans hi)
      have hji := (le_max_right N (j + 1)).trans hi
      have hne : a (i + 3) ≠ b + 1 := by
        intro h
        have he : i + 3 = j + 3 := positive_inj (by omega) (by omega) (h.trans hj.symm)
        omega
      omega
    · refine ⟨N, ?_⟩
      intro i hi
      have hNi := hN i hi
      have hne : a (i + 3) ≠ b + 1 := fun h => hex ⟨i, h⟩
      omega

end

theorem main : H1 → H2 → OMA.R_oeis_a357994_R1.H3 := by
  intro hExceptional hPartners p hp hp2 B
  have hPow (j : ℕ) : j + 1 ≤ p ^ j := by
    induction j with
    | zero => simp
    | succ j ih =>
      rw [pow_succ]
      have h := Nat.mul_le_mul ih hp.two_le
      omega
  let v := p ^ ((B + 1) + 1)
  have hv : B + 3 ≤ v := hPow ((B + 1) + 1)
  obtain ⟨N, hN⟩ := eventually_above v
  obtain ⟨k, hk, hSelect⟩ := late_prime_selector hExceptional hPartners hp hp2 N
  obtain ⟨m, _, hFirst, _, hMin⟩ := first_spec hp.pos (seqList k)
  have hOut : v < p * m := by simpa only [step_value, hSelect, hFirst] using hN k hk
  have hvEq : v = p * p ^ (B + 1) := pow_succ' _ _
  have hm : p ^ (B + 1) < m := by
    rw [hvEq] at hOut
    exact (Nat.mul_lt_mul_left hp.pos).mp hOut
  have hmem : p * p ^ (B + 1) ∈ seqList k := hMin _ (pow_pos hp.pos _) hm
  obtain ⟨i, hi, _, hEq⟩ := history_index hmem
  have hValue : a i = v := hEq.trans hvEq.symm
  have hi3 : 3 ≤ i := by
    by_contra! hi3
    have hSmall : a i ≤ 2 := by
      have he : i = 1 ∨ i = 2 := by omega
      rcases he with rfl | rfl <;> decide
    omega
  refine ⟨i, (B + 1) + 1, hi3, ?_, hValue⟩
  change B < v
  omega

end OMA.R_oeis_a357994_R1_H3_R1
