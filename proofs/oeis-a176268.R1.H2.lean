import OMAReductions.R_oeis_a176268_R1

open Finset

/-- For a prime power with exponent at least two, halve the exponent and round
down. The resulting integer q recovers the original as q² or q² minFac(q). -/
private theorem count_higher_prime_powers (N : ℕ) (A : Finset ℕ)
    (hA : ∀ y ∈ A, y ≤ N ∧ ∃ p k : ℕ, p.Prime ∧ 2 ≤ k ∧ y = p^k) :
    A.card ≤ 2 * N.sqrt := by
  let R := Icc 1 N.sqrt
  have cover : A ⊆ R.image (fun q => q^2) ∪ R.image (fun q => q^2 * q.minFac) := by
    intro y hy
    obtain ⟨hN, p, k, hp, hk, rfl⟩ := hA y hy
    let q := p^(k/2)
    have sq : q^2 = p^((k/2)*2) := (pow_mul p (k/2) 2).symm
    have small : q^2 ≤ p^k := sq.le.trans (Nat.pow_le_pow_right hp.pos (by omega))
    have hq : q ∈ R :=
      mem_Icc.mpr ⟨Nat.succ_le_of_lt (pow_pos hp.pos _), Nat.le_sqrt'.mpr (small.trans hN)⟩
    by_cases even : k%2=0
    · apply mem_union_left
      exact mem_image.mpr ⟨q,hq,by rw [sq, show k/2*2=k by omega]⟩
    · apply mem_union_right
      refine mem_image.mpr ⟨q,hq,?_⟩
      rw [sq, show q.minFac=p from hp.pow_minFac (by omega), ← pow_succ,
        show k/2*2+1=k by omega]
  calc
    A.card ≤ _ := card_le_card cover
    _ ≤ _ := card_union_le _ _
    _ ≤ R.card + R.card := Nat.add_le_add card_image_le card_image_le
    _ = 2 * N.sqrt := by simp [R, Nat.two_mul]

theorem OMA.solution : OMA.R_oeis_a176268_R1.H2 := by
  intro C
  refine ⟨4*C, ?_⟩
  intro t ht A hA
  apply (count_higher_prime_powers _ A hA).trans
  apply (Nat.pow_le_pow_iff_left (n := 2) (by decide)).mp
  calc
    (2 * (C*t^3).sqrt)^2 = 4 * (C*t^3).sqrt^2 := by ring
    _ ≤ 4*(C*t^3) := Nat.mul_le_mul_left _ (Nat.sqrt_le' _)
    _ = (4*C)*t^3 := by ring
    _ ≤ t*t^3 := Nat.mul_le_mul_right _ ht
    _ = (t^2)^2 := by ring
