import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R10_H1_R3_H2_R1_H2_R2

/-! Bound the two residue classes of the closure separately, then apply a uniform product gap. -/
namespace OMA.R_Erdos1052_erdos_1052_R2_H2_R10_H1_R3_H2_R1_H2_R2_H2_R1

open scoped Classical

/- At bounded length, products of successor ratios have a uniform gap
below a fixed positive rational. In increasing order the denominator
primes have a coordinatewise nondecreasing subsequence at fixed length. -/
def H1 : Prop :=
  ∀ a b m : ℕ, 0 < a → 0 < b → ∃ D : ℕ, ∀ P : Finset ℕ,
    P.card ≤ m → (∀ p ∈ P, 0 < p) → ∀ n : ℕ,
    (n+1)*a*(∏ p ∈ P, (p+1)) = n*b*(∏ p ∈ P, p) → n ≤ D

/- Each successor divisible by three spends at least one of the four
factors of three available on the right of the balance. -/
def H2 : Prop :=
  ∀ (P : Finset ℕ) (x y : ℕ), (∀ p ∈ P, ¬ 3 ∣ p) → ¬ 3 ∣ y →
    x * (∏ p ∈ P, (p+1)) = y * 1565001 * (∏ p ∈ P, p) →
    (P.filter fun p => 3 ∣ p+1).card ≤ 4

/- Uniformly bound the number of reachable primes with successors coprime to three in
closures that pass both arithmetic tests. -/
def H3 : Prop :=
  ∃ m : ℕ, ∀ k : ℕ,
    let F := 2^(2^k)+1
    let S := ((Finset.range (F+1)).filter fun q =>
      ∃ r : ℕ, r.Prime ∧ r ≠ 2 ∧ r ≠ 3 ∧ r ≠ 139 ∧ r ∣ F ∧
        Relation.ReflTransGen (fun (p s : ℕ) =>
          s.Prime ∧ s ≠ 2 ∧ s ≠ 3 ∧ s ≠ 139 ∧ s ∣ p+1) r q)
    ¬ (∃ p ∈ S, p ∈ ({5,19,23,137,151,547,4831,9661} : Finset ℕ)) →
    F*2^21*(∏ p ∈ S, (p+1)) = 2^(2^k+1)*1565001*(∏ p ∈ S, p) → (S.filter fun p => ¬ 3 ∣ p+1).card ≤ m

theorem main : H1 → H2 → H3 → OMA.R_Erdos1052_erdos_1052_R2_H2_R10_H1_R3_H2_R1_H2_R2.H2 := by
  intro gap budget ⟨m, bound⟩
  obtain ⟨D, hD⟩ := gap (2^20) 1565001 (m+4) (by positivity) (by decide)
  refine ⟨D+1, ?_⟩
  intro k hk
  let F := 2^(2^k)+1
  let S := ((Finset.range (F+1)).filter fun q =>
      ∃ r : ℕ, r.Prime ∧ r ≠ 2 ∧ r ≠ 3 ∧ r ≠ 139 ∧ r ∣ F ∧
        Relation.ReflTransGen (fun (p s : ℕ) =>
          s.Prime ∧ s ≠ 2 ∧ s ≠ 3 ∧ s ≠ 139 ∧ s ∣ p+1) r q)
  change (∃ p ∈ S, _) ∨ _
  by_cases hit : ∃ p ∈ S, p ∈ ({5,19,23,137,151,547,4831,9661} : Finset ℕ)
  · exact Or.inl hit
  right
  intro bal
  have rest := bound k hit bal
  have eligible (p : ℕ) (hp : p ∈ S) : p.Prime ∧ p ≠ 3 := by
    obtain ⟨r, hr, _, h3, _, _, path⟩ := (Finset.mem_filter.mp hp).2
    cases path with
    | refl => exact ⟨hr, h3⟩
    | tail _ step => exact ⟨step.1, step.2.2.1⟩
  have limited := budget S (F*2^21) (2^(2^k+1))
    (fun p hp h => (eligible p hp).2 (((eligible p hp).1.eq_one_or_self_of_dvd 3 h).resolve_left (by decide)).symm)
    (fun h => (by decide : ¬ (3:ℕ) ∣ 2) (Nat.prime_three.dvd_of_dvd_pow h)) bal
  have split := Finset.card_filter_add_card_filter_not (s := S) (fun p => 3 ∣ p+1)
  have card : S.card ≤ m+4 := by
    rw [← split, Nat.add_comm m]
    exact Nat.add_le_add limited rest
  have pos := fun p hp => (eligible p hp).1.pos
  have eqn : (2^(2^k)+1)*(2^20)*(∏ p ∈ S, (p+1)) =
      2^(2^k)*1565001*(∏ p ∈ S, p) := by
    change F*2^21*(∏ p ∈ S, (p+1)) = 2^(2^k+1)*1565001*(∏ p ∈ S, p) at bal
    rw [show (2:ℕ)^(2^k+1) = 2^(2^k)*2 by rw [pow_succ]] at bal
    dsimp only [F] at bal
    nlinarith only [bal]
  have small := hD S card pos _ eqn
  have h₁ : k < 2^k := Nat.lt_two_pow_self
  have h₂ : 2^k < 2^(2^k) := Nat.lt_two_pow_self
  omega

end OMA.R_Erdos1052_erdos_1052_R2_H2_R10_H1_R3_H2_R1_H2_R2_H2_R1
