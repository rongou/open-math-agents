import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R4_H1_R3

namespace OMA.R_Erdos1052_erdos_1052_R2_H2_R4_H1_R3_H1_R1

/- Expand odd prime factors recursively by replacing p with the factors of
p+1. L records the odd labels and t counts terminal twos. The marked
homomorphisms count visits to one label at a time. -/
def H1 : Prop :=
  ∃ (L : ℕ → List ℕ) (t : ℕ → ℕ) (f : ℕ →* ℕ) (g : ℕ → ℕ →* ℕ),
    f 2 = 2 ∧ (∀ m, m ≤ f m) ∧
    (∀ p, Nat.Prime p → 3 ≤ p → f p ≤ f (1+p)) ∧
    (∀ r, g r 2 = 1 ∧ (∀ m, 0 < m → 0 < g r m) ∧
      ∀ p, Nat.Prime p → 3 ≤ p →
        g r p ≤ (if p = r then 2 else 1) * g r (1+p)) ∧
    ∀ n, Odd n → f n = 2 ^ t n ∧
      (∀ r, g r n = 2 ^ (L n).count r) ∧
      (∀ p ∈ L n, Nat.Prime p ∧ 3 ≤ p) ∧
      n * ((L n).map (fun p => 1+p)).prod = f n * (L n).prod

/- Removing one copy of each distinct label leaves a submultiset of C,
so both the remaining product and its shifted product are bounded. -/
def H2 : Prop :=
  ∀ C : List ℕ, ∃ D : ℕ, ∀ X : List ℕ,
    (∀ p ∈ X, 0 < p) → (∀ r, X.count r ≤ C.count r + 1) →
    ∃ u v : ℕ, 0 < u ∧ u ≤ D ∧ 0 < v ∧ v ≤ D ∧
      X.prod = u * ∏ p ∈ X.toFinset, p ∧
      (X.map (fun p => 1+p)).prod = v * ∏ p ∈ X.toFinset, (1+p)

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R2_H2_R4_H1_R3.H1 := by
  intro expansion compress c hc
  obtain ⟨L,t,f,g,f2,dom,shift,marked,encode⟩ := expansion
  obtain ⟨D,split⟩ := compress (L c)
  let A := 4 * f c
  refine ⟨max D (A*D), ?_⟩
  intro a n hn lower upper test mark
  obtain ⟨power,counts,labels,balance⟩ := encode n hn
  have countBound (r : ℕ) : (L n).count r ≤ (L c).count r + 1 := by
    obtain ⟨g2,gpos,gshift⟩ := marked r
    have h := mark r (g r) g2 gpos gshift
    rw [counts r, (encode c hc).2.1 r] at h
    apply (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp
    simpa [pow_succ, Nat.mul_comm] using h
  obtain ⟨u,v,hu,ud,hv,vd,pu,pv⟩ := split (L n) (fun p hp => (labels p hp).1.pos) countBound
  have atle : a ≤ t n := (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp
    (power ▸ lower.trans (dom n))
  let w := 2 ^ (t n - a)
  have fw : f n = w * 2^a := by
    rw [power, ← Nat.sub_add_cancel atle, pow_add]
  have wb : w ≤ A := by
    apply Nat.le_of_mul_le_mul_right _ (Nat.two_pow_pos a)
    calc
      w * 2^a = f n := fw.symm
      _ ≤ 2 * f c * n := test f f2 dom shift
      _ ≤ 2 * f c * (2 * 2^a) := Nat.mul_le_mul_left _ upper
      _ = A * 2^a := by dsimp [A]; ring
  refine ⟨v, Finset.mem_Icc.mpr ⟨hv,vd.trans (Nat.le_max_left ..)⟩,
    w*u, Finset.mem_Icc.mpr ⟨Nat.mul_pos (Nat.two_pow_pos _) hu,
      (Nat.mul_le_mul wb ud).trans (Nat.le_max_right ..)⟩,
    (L n).toFinset, fun p hp => labels p (List.mem_toFinset.mp hp), ?_⟩
  rw [pu,pv,fw] at balance
  linear_combination balance

end OMA.R_Erdos1052_erdos_1052_R2_H2_R4_H1_R3_H1_R1
