import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R7_H1_R3_H1_R2

/-! Enumerate the ancestors of a prime by reversing its divisibility chain. -/

namespace OMA.R_Erdos1052_erdos_1052_R2_H2_R7_H1_R3_H1_R2_H2_R1

/- Each odd prime in S occurs just once on the right of the product equation. -/
def H1 : Prop :=
  ∀ (b u : ℕ) (S : Finset ℕ),
    (∀ p ∈ S, 3 ≤ p ∧ p.Prime ∧ ¬ p ∣ b) →
    u*(∏ p ∈ S, (1+p)) = (2*b)*(∏ p ∈ S, p) →
    ∀ q ∈ S, ∀ x ∈ S, ∀ y ∈ S, q ∣ x+1 → q ∣ y+1 → x = y

/- A uniform bound for the length of increasing successor-divisibility chains. -/
def H2 : Prop :=
  ∀ c : ℕ, Odd c → (∀ p ∈ c.primeFactors, 2 ≤ c.factorization p) →
    (¬ ∃ k h : ℕ, 2 ≤ k ∧ 2 ≤ h ∧ c = 19^k*181^h) →
    ∃ D : ℕ, ∀ a : ℕ, 5 ≤ a → ∀ S : Finset ℕ,
      let b := 2^a*c
      let u := ∏ q ∈ b.primeFactors, (1+q^b.factorization q)
      4 ≤ S.card → S ⊆ Finset.Icc 3 u → (∀ p ∈ S, p.Prime ∧ ¬ p ∣ b) →
      u*(∏ p ∈ S, (1+p)) = (2*b)*(∏ p ∈ S, p) →
      ∀ (v : ℕ → ℕ) (n : ℕ), v 0 ∈ S →
        (∀ i < n, v (i+1) ∈ S ∧ v i < v (i+1) ∧ v i ∣ v (i+1)+1) → n ≤ D

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R2_H2_R7_H1_R3_H1_R2.H2 := by
  classical
  intro unique depth c hc hpow hex
  obtain ⟨D, bound⟩ := depth c hc hpow hex
  refine ⟨D+1, ?_⟩
  intro a ha S b u hcard hsub hp he r hr _
  let R := fun x y : ℕ => y ∈ S ∧ y < x ∧ y ∣ x+1
  let next := fun q : ℕ =>
    if h : ∃ x ∈ S, R x q then h.choose else q
  have step {x q : ℕ} (hx : x ∈ S) (h : R x q) : next q = x := by
    have ex : ∃ t ∈ S, R t q := ⟨x, hx, h⟩
    dsimp only [next]
    rw [dif_pos ex]
    exact unique b u S (fun p hs => ⟨(Finset.mem_Icc.mp (hsub hs)).1, hp p hs⟩)
      he q h.1 _ ex.choose_spec.1 x hx ex.choose_spec.2.2.2 h.2.2
  let v := fun i : ℕ => next^[i] r
  have succ (i : ℕ) : v (i+1) = next (v i) := Function.iterate_succ_apply' ..
  let edge := fun i : ℕ => v (i+1) ∈ S ∧ v i < v (i+1) ∧ v i ∣ v (i+1)+1
  have enumerate (p : ℕ) (hs : p ∈ S) (path : Relation.ReflTransGen R p r) :
      ∃ n, v n = p ∧ ∀ i < n, edge i := by
    induction p using Nat.strong_induction_on with
    | h p ih =>
      rcases path.cases_head with e | ⟨q, hq, rest⟩
      · exact ⟨0, e.symm, by simp⟩
      · obtain ⟨n, hn, edges⟩ := ih q hq.2.1 hq.1 rest
        have last : v (n+1) = p := by rw [succ, hn, step hs hq]
        refine ⟨n+1, last, ?_⟩
        intro i hi
        rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hi) with lt | eq
        · exact edges _ lt
        · subst i
          exact show v (n+1) ∈ S ∧ v n < v (n+1) ∧ v n ∣ v (n+1)+1 from
            by simpa only [last, hn] using And.intro hs hq.2
  apply le_trans (Finset.card_le_card (t := (Finset.range (D+1)).image v) ?_)
  · exact (Finset.card_image_le).trans (by simp)
  · intro p h
    obtain ⟨hs, path⟩ := Finset.mem_filter.mp h
    obtain ⟨n, hn, edges⟩ := enumerate p hs path
    have le := bound a ha S hcard hsub hp he v n hr edges
    exact Finset.mem_image.mpr ⟨n, Finset.mem_range.mpr (by omega), hn⟩

end OMA.R_Erdos1052_erdos_1052_R2_H2_R7_H1_R3_H1_R2_H2_R1
