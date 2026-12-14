import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R3_H1_R5_H1_R1

namespace OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H1_R5_H1_R1_H2_R2

/- Recover the full shifted product from its odd part and binary valuation.
The elements of Q contribute only powers of two on the shifted side. -/
def H1 : Prop :=
  ∀ (s c h : ℕ) (U Q : Finset ℕ), 0 < s → 0 < c →
    (∀ p ∈ U, 0 < p) → Disjoint U Q →
    (∀ q ∈ Q, ordCompl[2] (1+q) = 1) →
    let d := c * ∏ p ∈ U, p
    let f := ordCompl[2] s * ∏ p ∈ U, ordCompl[2] (1+p)
    d / d.gcd f = h → f / d.gcd f = ∏ q ∈ Q, q →
    let V := U ∪ Q
    let w := s.factorization 2 + ∑ p ∈ V, (1+p).factorization 2
    h * (s * ∏ p ∈ V, (1+p)) = 2^w * (c * ∏ p ∈ V, p) ∧
      h.Coprime (∏ q ∈ Q, q)

/- Count Mersenne primes in squarefree products with prescribed ratio
between the shifted and unshifted products. -/
def H2 : Prop :=
  ∀ c : ℕ, Odd c → (∀ p ∈ c.primeFactors, 2 ≤ c.factorization p) →
    ∃ K : ℕ, ∀ (V : Finset ℕ) (a : ℕ),
      let s := ∏ p ∈ c.primeFactors, (1 + p ^ c.factorization p)
      let h := 2^a+1
      let x := 2^(a+1)+1
      let M := V.filter (fun q => 3 < q ∧ ordCompl[2] (1+q) = 1)
      4 ≤ a → x.Prime → ¬x ∣ c →
      (∀ r : ℕ, r.Prime → r ≠ 2 → r*r ∣ 1+x → r ∣ c) →
      x ∉ V → V ⊆ Finset.Icc 3 (x*s) →
      (∀ p ∈ V, p.Prime ∧ ¬p ∣ (x-1)*c) →
      h * (s * ∏ p ∈ V, (1+p)) = 2^(a+1) * (c * ∏ p ∈ V, p) →
      h.Coprime (∏ q ∈ M, q) → M.card ≤ K

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H1_R5_H1_R1.H2 := by
  classical
  intro ledger bound c hc powerful
  obtain ⟨K, count⟩ := bound c hc powerful
  refine ⟨K, ?_⟩
  intro U a
  dsimp only
  intro ha hd xp xc sieve weight hu hq hy dis xv box primes
  let s := ∏ p ∈ c.primeFactors, (1 + p ^ c.factorization p)
  let d := c * ∏ p ∈ U, p
  let f := ordCompl[2] s * ∏ p ∈ U, ordCompl[2] (1+p)
  let Q := (f / d.gcd f).primeFactors
  let V := U ∪ Q
  have select : V.filter (fun q => 3 < q ∧ ordCompl[2] (1+q) = 1) = Q := by
    ext q
    constructor
    · intro hm
      obtain ⟨hv,gt,one⟩ := Finset.mem_filter.mp hm
      rcases Finset.mem_union.mp hv with mem | mem
      · rcases hu q mem with eq | ne
        · omega
        · exact (ne one).elim
      · exact mem
    · intro mem
      exact Finset.mem_filter.mpr ⟨Finset.mem_union_right U mem,hq q mem⟩
  have sp : 0 < s := Finset.prod_pos fun p _ => by positivity
  obtain ⟨eqn,cop⟩ := ledger s c (2^a+1) U Q sp hc.pos
    (fun p hp => (primes p (Finset.mem_union_left _ hp)).1.pos)
    dis (fun q mem => (hq q mem).2) hd hy
  rw [show s.factorization 2 + (∑ p ∈ U ∪ Q, (1+p).factorization 2) = a+1 from weight] at eqn
  have result := count V a
  dsimp only at result
  rw [select] at result
  exact result ha xp xc sieve xv box primes eqn cop

end OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H1_R5_H1_R1_H2_R2
