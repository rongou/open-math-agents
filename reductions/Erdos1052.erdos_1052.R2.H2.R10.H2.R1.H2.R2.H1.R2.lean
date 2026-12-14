import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R10_H2_R1_H2_R2

namespace OMA.R_Erdos1052_erdos_1052_R2_H2_R10_H2_R1_H2_R2_H1_R2

/-- Bound the length of affine powers of two in the support. -/
def H1 : Prop :=
  ∀ c : ℕ, Odd c → (∀ p ∈ c.primeFactors, 2 ≤ c.factorization p) → c ≠ 3^7*139^2 →
    ∃ L : ℕ,
    ∀ (a : ℕ) (S : Finset ℕ),
      let b := 2^a*c
      let u := ∏ p ∈ b.primeFactors, (1+p^b.factorization p)
      5 ≤ a → 4 ≤ S.card → S ⊆ Finset.Icc 3 u →
      (∀ p ∈ S, p.Prime ∧ ¬p ∣ b) →
      u*(∏ p ∈ S, (1+p)) = 2*b*(∏ p ∈ S, p) →
      ∀ t : ℕ, 15 ∣ t → ∃ i ≤ L, 1 + 2^i*t ∉ S

/-- Bound the number of edges with extra binary cancellation in a single run. -/
def H2 : Prop :=
  ∀ c : ℕ, Odd c → (∀ p ∈ c.primeFactors, 2 ≤ c.factorization p) → c ≠ 3^7*139^2 →
    ∃ L : ℕ,
    ∀ (a : ℕ) (S : Finset ℕ),
      let b := 2^a*c
      let u := ∏ p ∈ b.primeFactors, (1+p^b.factorization p)
      5 ≤ a → 4 ≤ S.card → S ⊆ Finset.Icc 3 u →
      (∀ p ∈ S, p.Prime ∧ ¬p ∣ b) →
      u*(∏ p ∈ S, (1+p)) = 2*b*(∏ p ∈ S, p) →
      let d := fun q : ℕ => ordCompl[2] (1+q)
      ∀ q n : ℕ, (∀ i ≤ n, d^[i] q ∈ S ∧ d^[i] q % 15 = 1) →
        ((Finset.range n).filter (fun i => 1+d^[i] q ≠ 2*d^[i+1] q)).card ≤ L

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R2_H2_R10_H2_R1_H2_R2.H1 := by
  classical
  intro hlin hjump c hc hp he
  obtain ⟨A, ha⟩ := hlin c hc hp he
  obtain ⟨B, hb⟩ := hjump c hc hp he
  let w := A+1
  let n := (B+1)*w
  refine ⟨n, ?_⟩
  intro a S b u h₁ h₂ h₃ h₄ h₅ d q
  by_contra! stay
  let x (i : ℕ) := d^[i] q
  change ∀ i ≤ n, x i ∈ S ∧ x i % 15 = 1 at stay
  let J := (Finset.range n).filter (fun i => 1+x i ≠ 2*x (i+1))
  have small : J.card ≤ B := hb a S h₁ h₂ h₃ h₄ h₅ q n stay
  have block (k : ℕ) (hk : k < B+1) :
      ∃ i ∈ J, k*w ≤ i ∧ i < (k+1)*w := by
    have bound : (k+1)*w ≤ n := Nat.mul_le_mul_right _ hk
    by_contra! miss
    let e := k*w+A
    have he' : e ≤ n := by dsimp [e]; rw [Nat.add_mul] at bound; dsimp [w] at *; omega
    let t := x e - 1
    have ht : 15 ∣ t := by have := (stay e he').2; dsimp [t]; omega
    obtain ⟨i, hi, absent⟩ := ha a S h₁ h₂ h₃ h₄ h₅ t ht
    have chain (j : ℕ) (hj : j ≤ A) : x (e-j) = 1+2^j*t := by
      induction j with
      | zero =>
        have := (stay e he').2
        simp [t]; omega
      | succ j ih =>
        let v := e-(j+1)
        have hv : k*w ≤ v := by dsimp [v,e]; omega
        have hv' : v < (k+1)*w := by dsimp [v,e]; rw [Nat.add_mul]; dsimp [w]; omega
        have hvn : v < n := lt_of_lt_of_le hv' bound
        have edge : 1+x v = 2*x (v+1) := by
          by_contra bad
          exact (Nat.not_le_of_lt hv') (miss v (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hvn,bad⟩) hv)
        have idx : v+1 = e-j := by dsimp [v,e]; omega
        rw [idx, ih (by omega)] at edge
        change x v = _
        rw [pow_succ]
        nlinarith
    exact absent ((chain i hi) ▸ (stay (e-i) (by omega)).1)
  choose f hf using block
  have emb : (Finset.range (B+1)).card ≤ J.card := by
    apply Finset.card_le_card_of_injOn (fun k => if h : k < B+1 then f k h else 0)
    · intro k hk
      have h := Finset.mem_range.mp hk
      simpa [h] using (hf k h).1
    · intro k hk l hl eq
      have h := Finset.mem_range.mp hk
      have h' := Finset.mem_range.mp hl
      simp only [dif_pos h, dif_pos h'] at eq
      have sep (r s : ℕ) (hr : r < B+1) (hs : s < B+1) (hlt : r < s) : f r hr < f s hs :=
        lt_of_lt_of_le (hf r hr).2.2 ((Nat.mul_le_mul_right w hlt).trans (hf s hs).2.1)
      rcases lt_trichotomy k l with lt|rfl|gt
      · exact False.elim ((sep k l h h' lt).ne eq)
      · rfl
      · exact False.elim ((sep l k h' h gt).ne eq.symm)
  simp only [Finset.card_range] at emb
  omega

end OMA.R_Erdos1052_erdos_1052_R2_H2_R10_H2_R1_H2_R2_H1_R2
