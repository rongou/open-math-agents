import OMAReductions.R_Erdos101_erdos_101_R9_H2_R1_H2_R1

namespace OMA.R_Erdos101_erdos_101_R9_H2_R1_H2_R1_H2_R1

open scoped Classical

/-- Count the completions of a pinned side in affine coordinates. At most two
remaining points at infinity give exceptional directions, with at most three
other points per starting point in each direction. -/
def H1 : Prop :=
  ∀ V : Finset (Fin 3 → ℝ),
    let inc := fun (w v : Fin 3 → ℝ) => w 0 * v 0 + w 1 * v 1 + w 2 * v 2 = 0
    (∀ v ∈ V, v ≠ 0) →
    (∀ u ∈ V, ∀ v ∈ V, u ≠ v → ∀ t : ℝ, u ≠ t • v) →
    (∀ w, w ≠ 0 → (V.filter (inc w)).card ≤ 4) →
    ∀ Q : Finset (Fin 4 → V),
      (∀ q ∈ Q, Function.Injective q ∧ ∃ s : Fin 4 → Fin 4 → Fin 3 → ℝ,
        (∀ i j, i < j → s i j ≠ 0 ∧ (V.filter (inc (s i j))).card = 4 ∧
          inc (s i j) (q i) ∧ inc (s i j) (q j)) ∧
        ∀ i j k l, i < j → k < l → (i,j) ≠ (k,l) → ∀ t : ℝ, s i j ≠ t • s k l) →
      ∃ S : Finset (ℝ × ℝ), S.card ≤ V.card ∧
        (∀ a b c : ℝ, a ≠ 0 ∨ b ≠ 0 →
          (S.filter fun p => a*p.1+b*p.2=c).card ≤ 4) ∧
        let G := S.filter fun p => (S.filter fun r => r.1=p.1).card = 3 ∧
          (S.filter fun r => r.2=p.2).card = 3
        let D := (G ×ˢ G).filter fun (p,r) => p ≠ r ∧ ∃ a b c : ℝ,
          (a ≠ 0 ∨ b ≠ 0) ∧ a*p.1+b*p.2=c ∧ a*r.1+b*r.2=c ∧
          (S.filter fun z => a*z.1+b*z.2=c).card = 4
        Q.card ≤ V.card ^ 2 * (D.card + 6 * V.card)

/-- Four-point secants between points simultaneously in triple rows and
triple columns. The ambient size bound also allows small affine charts. -/
def H2 : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ n : ℕ, N ≤ n → ∀ S : Finset (ℝ × ℝ),
    S.card ≤ n →
    (∀ a b c : ℝ, a ≠ 0 ∨ b ≠ 0 → (S.filter fun p => a*p.1+b*p.2=c).card ≤ 4) →
    let G := S.filter fun p => (S.filter fun r => r.1=p.1).card = 3 ∧
      (S.filter fun r => r.2=p.2).card = 3
    let D := (G ×ˢ G).filter fun (p,r) => p ≠ r ∧ ∃ a b c : ℝ,
      (a ≠ 0 ∨ b ≠ 0) ∧ a*p.1+b*p.2=c ∧ a*r.1+b*r.2=c ∧
      (S.filter fun z => a*z.1+b*z.2=c).card = 4
    (D.card : ℝ) ≤ ε * (n : ℝ)^2

private lemma combine (n d q : ℕ) (η : ℝ) (pos : 0 < (n : ℝ))
    (large : 12 < (n : ℝ) * η) (count : q ≤ n ^ 2 * (d + 6 * n))
    (small : (d : ℝ) ≤ η / 2 * (n : ℝ)^2) : (q : ℝ) < η * (n : ℝ)^4 := by
  have upper : (q : ℝ) ≤ (n : ℝ)^2 * ((d : ℝ) + 6 * n) := by exact_mod_cast count
  nlinarith only [upper, mul_nonneg (sq_nonneg (n : ℝ)) (sub_nonneg.mpr small),
    mul_pos (pow_pos pos 3) (sub_pos.mpr large)]

theorem main : H1 → H2 → OMA.R_Erdos101_erdos_101_R9_H2_R1_H2_R1.H2 := by
  intro pin sparse η hη
  obtain ⟨N, bound⟩ := sparse (η / 2) (by positivity)
  obtain ⟨M, hM⟩ := exists_nat_gt (12 / η)
  refine ⟨max M N, ?_⟩
  intro V inc hn nz sep cap Q good
  obtain ⟨S, hs, hc, count⟩ := pin V nz sep cap Q good
  have small := bound V.card ((le_max_right M N).trans hn) S hs hc
  have hlarge : 12 / η < (V.card : ℝ) :=
    hM.trans_le (by exact_mod_cast (le_max_left M N).trans hn)
  have h := (div_lt_iff₀ hη).mp hlarge
  have pos : 0 < (V.card : ℝ) := (by positivity : 0 < 12 / η).trans hlarge
  exact combine _ _ _ η pos h count small

end OMA.R_Erdos101_erdos_101_R9_H2_R1_H2_R1_H2_R1
