import OMAReductions.R_ComplexityTheory_P_ne_NP_R4_H1_R2_H1_R2_H2_R1
import Mathlib

-- Credit: @NotoriousPyro

/- RSA random self-reduction on unit messages. We allow one adversarial
message for each key, chosen independently of the coins. The extra random
residue is supplied in a separate field. We count failures on units only,
retaining the full modulus as denominator. Thus no rejection sampler,
totient estimate or assumption on the behavior at nonunits is needed.
See Arora and Barak, Computational Complexity, section 10.1. -/

namespace OMA.R_ComplexityTheory_P_ne_NP_R4_H1_R2_H1_R2_H2_R1_H2_R1

open ComplexityTheory Turing Computability

/-- A polynomial-time wrapper blinds the ciphertext and unblinds the reply. -/
def H1 : Prop :=
  let B := List Bool
  let I := ℕ × B × B × B × B
  let enc := fun p : I =>
    List.replicate p.1 (some true) ++ [none] ++ p.2.1.map some ++ [none] ++
      p.2.2.1.map some ++ [none] ++ p.2.2.2.1.map some ++ [none] ++ p.2.2.2.2.map some
  let ext := fun z : I × B => enc z.1 ++ [none] ++ z.2.map some
  let val : B → ℕ := List.foldr (fun b acc => 2 * acc + cond b 1 0) 0
  ∀ A : I → B, Nonempty (TM2ComputableInPolyTime enc id A) →
    ∃ W : I × B → B, Nonempty (TM2ComputableInPolyTime ext id W) ∧
      ∀ (m n e y r : ℕ) (s : B), 0 < n → r < n → Nat.Coprime r n →
        val (W ((m,encodeNat n,encodeNat e,encodeNat y,s),encodeNat r)) =
          (val (A (m,encodeNat n,encodeNat e,encodeNat ((y * (r^e % n)) % n),s)) *
            (Nat.gcdA r n % (n : ℤ)).toNat) % n

/-- For each fixed coin string, blinding maps failed trials injectively to failed messages. -/
def H2 : Prop :=
  ∀ (n x e : ℕ) (f g : ℕ → ℕ), 0 < n → x < n → Nat.Coprime x n →
    (∀ r < n, Nat.Coprime r n →
      g r = (f ((x^e % n * (r^e % n)) % n) * (Nat.gcdA r n % (n : ℤ)).toNat) % n) →
    ((Finset.range n).filter fun r => Nat.Coprime r n ∧ g r ≠ x).card ≤
      ((Finset.range n).filter fun u => f (u^e % n) ≠ u).card

/-- Average over keys, worst case over unit messages. -/
def H3 : Prop :=
  let B := List Bool
  let I := ℕ × B × B × B × B
  let enc := fun p : I =>
    List.replicate p.1 (some true) ++ [none] ++ p.2.1.map some ++ [none] ++
      p.2.2.1.map some ++ [none] ++ p.2.2.2.1.map some ++ [none] ++ p.2.2.2.2.map some
  let ext := fun z : I × B => enc z.1 ++ [none] ++ z.2.map some
  let val : B → ℕ := List.foldr (fun b acc => 2 * acc + cond b 1 0) 0
  ∃ d : ℕ, ∀ (W : I × B → B) (coins : Polynomial ℕ),
    Nonempty (TM2ComputableInPolyTime ext id W) →
    ∃ M : ℕ, ∀ m ≥ M,
      let P := (Finset.range (2 ^ m)).filter Nat.Prime
      let PP := (P ×ˢ P).filter (fun pq => pq.1 ≠ pq.2)
      let E := (Finset.Ico (2 ^ m) (2 ^ (m + 1))).filter Nat.Prime
      ∃ msg : ℕ → ℕ → ℕ, (∀ n e, 1 < n → msg n e < n ∧ Nat.Coprime (msg n e) n) ∧
        1 / (m : ℚ) ^ d ≤
          (∑ pq ∈ PP, ∑ pub ∈ E, ∑ s : Fin (coins.eval m) → Bool,
            let n := pq.1 * pq.2
            let x := msg n pub
            (((Finset.range n).filter fun r => Nat.Coprime r n ∧
              val (W ((m,encodeNat n,encodeNat pub,encodeNat (x^pub % n),List.ofFn s),
                encodeNat r)) ≠ x).card : ℚ) / (n : ℚ)) /
            ((PP.card * E.card * 2 ^ coins.eval m : ℕ) : ℚ)

theorem main : H1 → H2 → H3 → OMA.R_ComplexityTheory_P_ne_NP_R4_H1_R2_H1_R2_H2_R1.H2 := by
  rintro wrap transfer ⟨d,hard⟩
  refine ⟨d,fun A coins fast => ?_⟩
  obtain ⟨W,hw,eq⟩ := wrap A fast
  obtain ⟨M,bound⟩ := hard W coins hw
  refine ⟨M,fun m hm => ?_⟩
  obtain ⟨msg,unit,risk⟩ := bound m hm
  apply risk.trans
  apply div_le_div_of_nonneg_right _ (by positivity)
  refine Finset.sum_le_sum fun pq hp => Finset.sum_le_sum fun pub _ => Finset.sum_le_sum fun s _ => ?_
  obtain ⟨a,b⟩ := Finset.mem_product.mp (Finset.mem_filter.mp hp).1
  let n := pq.1 * pq.2
  have hn : 1 < n := by
    have ha : 1 < pq.1 := (Finset.mem_filter.mp a).2.one_lt
    have hb : 1 < pq.2 := (Finset.mem_filter.mp b).2.one_lt
    unfold n
    nlinarith
  let x := msg n pub
  let val : List Bool → ℕ := List.foldr (fun b acc => 2 * acc + cond b 1 0) 0
  let f := fun y => val (A (m,encodeNat n,encodeNat pub,encodeNat y,List.ofFn s))
  let g := fun r => val (W ((m,encodeNat n,encodeNat pub,encodeNat (x^pub % n),List.ofFn s),encodeNat r))
  have h := unit n pub hn
  have count := transfer n x pub f g (by omega) h.1 h.2
    (fun r hr cop => eq m n pub (x^pub % n) r (List.ofFn s) (by omega) hr cop)
  apply div_le_div_of_nonneg_right _ (by positivity)
  exact Nat.cast_le.mpr count

end OMA.R_ComplexityTheory_P_ne_NP_R4_H1_R2_H1_R2_H2_R1_H2_R1

