import OMAReductions.R_Erdos142_erdos_142_variants_lower_R1_H2_R3_H1_R2_H1_R2_H1_R1
import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Color-class pigeonhole, cyclic 4-AP density bound, and small-prime exact Bohr reduction

For any `q`-coloring `g : ZMod p → ℕ` without monochromatic 4-APs:
1. `H1`: Color-class partitioning forces `2 ≤ q` and gives a dense color class `s < q` with `p ≤ q * |A_s|`.
2. `H2`: Every color class `A_s` is 4-AP-free in `ZMod p`, hence `4 * |A_s| ≤ 3 * p`.
3. `H3`: For small primes `p ≤ 12 * q`, the single-character exact indicator (`m = 1`, `ξ 0 = 1`,
   `f 0 = 1_A`, `F v = v 0`) achieves Hamming error `0` and total variation `V ≤ p`, satisfying
   all logarithmic bounds whenever `3 ≤ K` and `1 ≤ D`.
4. `H4`: Residual large-prime regime `12 * q < p`, `2 ≤ q`, `∀ s, 4 * |A_s| ≤ 3 * p`.
-/

namespace OMA.R_Erdos142_erdos_142_variants_lower_R1_H2_R3_H1_R2_H1_R2_H1_R1_H1_R2

def H1 : Prop :=
  ∀ (p q : ℕ) [Fact p.Prime] (g : ZMod p → ℕ), (∀ x, g x < q) →
    (¬ ∃ a d : ZMod p, d ≠ 0 ∧ ∀ i : ℕ, i < 4 → g (a + (i : ZMod p) * d) = g a) →
    2 ≤ q ∧ ∃ s < q, p ≤ q * (Finset.univ.filter (fun x : ZMod p => g x = s)).card

def H2 : Prop :=
  ∀ (p q : ℕ) [Fact p.Prime] (g : ZMod p → ℕ),
    (¬ ∃ a d : ZMod p, d ≠ 0 ∧ ∀ i : ℕ, i < 4 → g (a + (i : ZMod p) * d) = g a) →
    ∀ s : ℕ, 4 * (Finset.univ.filter (fun x : ZMod p => g x = s)).card ≤ 3 * p

def H3 : Prop :=
  ∀ (K : ℝ) (D p q : ℕ) [Fact p.Prime] (A : Finset (ZMod p)),
    3 ≤ K → 0 < D → 2 ≤ q → p ≤ 12 * q →
    ∃ (m : ℕ) (ξ : Fin m → ZMod p) (f : Fin m → ZMod p → ℕ) (F : (Fin m → ℕ) → ℕ),
      let V := ∑ i, hammingDist (f i) (fun x => f i (x + 1))
      12 * q * hammingDist (fun x : ZMod p => if x ∈ A then 1 else 0)
        (fun x => F (fun i => f i (ξ i * x))) ≤ p ∧
      (m : ℝ) + 1 ≤ K * (2 + Real.log (q : ℝ)) ^ D ∧
      Real.log ((12 * q * (V + 1) : ℕ) : ℝ) ≤ K * (2 + Real.log (q : ℝ)) ^ D

def H4 : Prop :=
  ∃ (K : ℝ) (D : ℕ), 3 ≤ K ∧ 0 < D ∧ ∀ (p q : ℕ) [Fact p.Prime] (g : ZMod p → ℕ),
    2 ≤ q → 12 * q < p → (∀ x, g x < q) →
    (∀ s : ℕ, 4 * (Finset.univ.filter (fun x : ZMod p => g x = s)).card ≤ 3 * p) →
    (¬ ∃ a d : ZMod p, d ≠ 0 ∧ ∀ i : ℕ, i < 4 → g (a + (i : ZMod p) * d) = g a) →
    ∃ s m : ℕ, ∃ (ξ : Fin m → ZMod p) (f : Fin m → ZMod p → ℕ) (F : (Fin m → ℕ) → ℕ),
      let A := Finset.univ.filter (fun x => g x = s)
      let V := ∑ i, hammingDist (f i) (fun x => f i (x + 1))
      p ≤ q * A.card ∧
      12 * q * hammingDist (fun x : ZMod p => if x ∈ A then 1 else 0)
        (fun x => F (fun i => f i (ξ i * x))) ≤ p ∧
      (m : ℝ) + 1 ≤ K * (2 + Real.log (q : ℝ)) ^ D ∧
      Real.log ((12 * q * (V + 1) : ℕ) : ℝ) ≤ K * (2 + Real.log (q : ℝ)) ^ D

theorem main : H1 → H2 → H3 → H4 → OMA.R_Erdos142_erdos_142_variants_lower_R1_H2_R3_H1_R2_H1_R2_H1_R1.H1 := by
  intro h1 h2 h3 h4
  rcases h4 with ⟨K, D, hK, hD, hmain⟩
  refine ⟨K, D, by linarith, hD, ?_⟩
  intro p q _ g hg hfree
  obtain ⟨hq2, s, _hs, hdense⟩ := h1 p q g hg hfree
  have hcls := h2 p q g hfree
  by_cases hbig : 12 * q < p
  · exact hmain p q g hq2 hbig hg hcls hfree
  · have hple : p ≤ 12 * q := Nat.le_of_not_lt hbig
    let A := Finset.univ.filter (fun x : ZMod p => g x = s)
    obtain ⟨m, ξ, f, F, herr, hm, hV⟩ := h3 K D p q A hK hD hq2 hple
    exact ⟨s, m, ξ, f, F, hdense, herr, hm, hV⟩

end OMA.R_Erdos142_erdos_142_variants_lower_R1_H2_R3_H1_R2_H1_R2_H1_R1_H1_R2
