import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R4_H2_R3_H2_R2

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R4_H2_R3_H2_R2_H1_R1

/-- Uniformly bound the number of distinct odd parts of the common divisors. -/
def H1 : Prop :=
  ∃ B : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → ¬ Squarefree (n / 2 ^ padicValNat 2 n) →
    let f := fun p => 1 + p ^ n.factorization p
    let G := n.primeFactors.offDiag.image fun u => Nat.gcd (f u.1) (f u.2)
    (G.image (fun d => d / 2 ^ padicValNat 2 d)).card ≤ B

/-- Uniformly bound the number of distinct 2-adic valuations of the common divisors. -/
def H2 : Prop :=
  ∃ B : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → ¬ Squarefree (n / 2 ^ padicValNat 2 n) →
    let f := fun p => 1 + p ^ n.factorization p
    let G := n.primeFactors.offDiag.image fun u => Nat.gcd (f u.1) (f u.2)
    (G.image (padicValNat 2)).card ≤ B

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R1_H2_R4_H2_R3_H2_R2.H1 := by
  rintro ⟨a, ha⟩ ⟨b, hb⟩
  refine ⟨a * b, fun n hn hs => ?_⟩
  let f := fun p => 1 + p ^ n.factorization p
  let G := n.primeFactors.offDiag.image fun u => Nat.gcd (f u.1) (f u.2)
  let oddPart := fun d => d / 2 ^ padicValNat 2 d
  let P := (G.image oddPart) ×ˢ (G.image (padicValNat 2))
  let assemble := fun u : ℕ × ℕ => u.1 * 2 ^ u.2
  have cover : G ⊆ P.image assemble := by
    intro d hd
    exact Finset.mem_image.mpr ⟨(oddPart d, padicValNat 2 d),
      Finset.mem_product.mpr ⟨Finset.mem_image_of_mem _ hd, Finset.mem_image_of_mem _ hd⟩,
      Nat.div_mul_cancel pow_padicValNat_dvd⟩
  calc
    G.card ≤ (P.image assemble).card := Finset.card_le_card cover
    _ ≤ P.card := Finset.card_image_le
    _ = (G.image oddPart).card * (G.image (padicValNat 2)).card := Finset.card_product _ _
    _ ≤ a * b := Nat.mul_le_mul (ha n hn hs) (hb n hn hs)

end OMA.R_Erdos1052_erdos_1052_R1_H2_R4_H2_R3_H2_R2_H1_R1
