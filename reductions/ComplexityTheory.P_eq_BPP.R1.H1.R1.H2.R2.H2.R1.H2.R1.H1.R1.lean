import OMAReductions.R_ComplexityTheory_P_eq_BPP_R1_H1_R1_H2_R2_H2_R1_H2_R1
import Mathlib

/-!
# Splitting Worst-Case to Average-Case Hardness Amplification into Reed–Muller LDE, STV01 Local List-Decoding, and Goldreich–Levin

Splits `OMA.R_ComplexityTheory_P_eq_BPP_R1_H1_R1_H2_R2_H2_R1_H2_R1.H1` (Sudan–Trevisan–Vadhan 2001 /
Impagliazzo–Wigderson 1997 worst-case to average-case hardness amplification in `E`) into three
provable stages:

* `H1` (**Polynomial-Time Reed–Muller Low-Degree Extension in `E`**): for every fixed `r ≥ 120` and
  polynomial-time Boolean function `F` (`IsPolyTime F`), there is a length-preserving polynomial-time
  function `G : (List Bool × List Bool) → List Bool` that, on every input length `m ≥ 12 * r * max (r + 10) 30`,
  computes the exact `m`-bit binary encoding of the `r`-variate Lagrange low-degree extension of `F`
  over `ZMod p` for a Bertrand prime `p ∈ (2^(m/r - 1), 2^(m/r))`.
* `H2` (**Sudan–Trevisan–Vadhan 2001 Local List-Decoding of the Reed–Muller LDE**): for every `c ≥ 1`,
  `r = 120 * c`, `m ≥ 12 * r * max (r + 10) 30`, and prime `p ∈ (2^(m/r - 1), 2^(m/r))`, if a Boolean
  function `f` on `r * (m / r / 12)` bits has no NAND circuit of size `s` with `s ^ c < 2 ^ (r * u)`,
  then no multi-output NAND circuit of size `s` with `s ^ (12000 * c) < 2 ^ m` agrees with the
  Reed–Muller LDE of `f` on a `≥ 1 / (s + 1)` fraction of `{0, 1} ^ m`.
* `H3` (**Goldreich–Levin 1989 Hardcore Bit / Hadamard List-Decoding**): a length-preserving
  function `G` in `E` with `1 / (s + 1)`-agreement hardness against multi-output NAND circuits
  yields a Boolean function `F'` in `E` (`(x, r) ↦ ⟨G(x), r⟩ mod 2`) that no NAND circuit of size
  `s` with `s ^ c' < 2 ^ k` (`1 ≤ c'`) predicts with bias `≥ 1 / (s + 1)`.
* `main`: Chains `H1`, `H2`, and `H3`.
-/

-- Reduction ComplexityTheory.P_eq_BPP.R1.H1.R1.H2.R2.H2.R1.H2.R1.H1.R1 of step ComplexityTheory.P_eq_BPP.R1.H1.R1.H2.R2.H2.R1.H2.R1.H1
-- Credit: @Zauberio

namespace OMA.R_ComplexityTheory_P_eq_BPP_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1

/-- Polynomial-time Reed–Muller low-degree extension in `E`: for any `r ≥ 120` and `F` in `E`,
there is a length-preserving `G` in `E` computing the exact Lagrange low-degree extension of `F`
over `ZMod p` for a prime `2 ^ (m / r - 1) < p < 2 ^ (m / r)`. -/
def H1 : Prop :=
  ∀ (F : (List Bool × List Bool) → Bool) (r : ℕ), 120 ≤ r → ComplexityTheory.IsPolyTime F →
  ∃ G : (List Bool × List Bool) → List Bool,
    ComplexityTheory.IsPolyTime G ∧
    (∀ m (x : List Bool), x.length = m → (G (List.replicate (2 ^ m) false, x)).length = m) ∧
    ∀ m, 12 * r * max (r + 10) 30 ≤ m →
      let t := m / r; let u := t / 12
      ∃ p : ℕ, p.Prime ∧ 2 ^ (t - 1) < p ∧ p < 2 ^ t ∧
      ∀ x : Fin m → Bool,
        G (List.replicate (2 ^ m) false, List.ofFn x) =
        List.ofFn (fun j : Fin m =>
          if j.val < t then
            (∑ z : Fin (r * u) → Bool,
              (if F (List.replicate (2 ^ (r * u)) false, List.ofFn z) then (1 : ZMod p) else 0) *
              ∏ i : Fin r,
                let a := ∑ l : Fin u, if z ⟨i.val * u + l.val, by nlinarith [i.isLt, l.isLt]⟩ then 2 ^ l.val else 0
                let y : ZMod p := (∑ l : Fin t, if x ⟨i.val * t + l.val, by have : r * t ≤ m := Nat.mul_div_le m r; nlinarith [i.isLt, l.isLt]⟩ then 2 ^ l.val else 0 : ℕ)
                ∏ b ∈ (Finset.range (2 ^ u)).erase a, (y - (b : ZMod p)) * ((a : ZMod p) - (b : ZMod p))⁻¹).val.testBit j.val
          else false)

/-- Sudan–Trevisan–Vadhan (2001) local list-decoding of the Reed–Muller low-degree extension:
worst-case circuit hardness of `f` on `r * u` bits implies `< 1 / (s + 1)` multi-output agreement
hardness of its Reed–Muller LDE over `ZMod p` against circuits of size `s ^ (12000 * c) < 2 ^ m`. -/
def H2 : Prop :=
  ∀ (c m p : ℕ), 1 ≤ c → 12 * (120 * c) * max (120 * c + 10) 30 ≤ m →
    let r := 120 * c; let t := m / r; let u := t / 12
    p.Prime → 2 ^ (t - 1) < p → p < 2 ^ t →
    ∀ f : (Fin (r * u) → Bool) → Bool,
    (∀ (s : ℕ) (g : ℕ → ℕ × ℕ), s ^ c < 2 ^ (r * u) →
      (∀ q, r * u < q → q ≤ r * u + s → (g q).1 < q ∧ (g q).2 < q) →
      ∃ (z : Fin (r * u) → Bool) (v : ℕ → Bool), v 0 = true ∧ (∀ i : Fin (r * u), v (i.val + 1) = z i) ∧
        (∀ q, r * u < q → q ≤ r * u + s → v q = !(v (g q).1 && v (g q).2)) ∧ v (r * u + s) ≠ f z) →
    ∀ (s : ℕ) (g : ℕ → ℕ × ℕ) (out : Fin m → ℕ) (h : List Bool → List Bool),
      s ^ (12000 * c) < 2 ^ m →
      (∀ q, m < q → q ≤ m + s → (g q).1 < q ∧ (g q).2 < q) →
      (∀ j : Fin m, out j ≤ m + s) →
      (∀ (x : Fin m → Bool) (v : ℕ → Bool), v 0 = true → (∀ i : Fin m, v (i.val + 1) = x i) →
        (∀ q, m < q → q ≤ m + s → v q = !(v (g q).1 && v (g q).2)) →
        h (List.ofFn x) = List.ofFn (fun j : Fin m => v (out j))) →
      ((Finset.univ.filter fun x : Fin m → Bool =>
          h (List.ofFn x) = List.ofFn (fun j : Fin m =>
            if j.val < t then
              (∑ z : Fin (r * u) → Bool,
                (if f z then (1 : ZMod p) else 0) *
                ∏ i : Fin r,
                  let a := ∑ l : Fin u, if z ⟨i.val * u + l.val, by nlinarith [i.isLt, l.isLt]⟩ then 2 ^ l.val else 0
                  let y : ZMod p := (∑ l : Fin t, if x ⟨i.val * t + l.val, by have : r * t ≤ m := Nat.mul_div_le m r; nlinarith [i.isLt, l.isLt]⟩ then 2 ^ l.val else 0 : ℕ)
                  ∏ b ∈ (Finset.range (2 ^ u)).erase a, (y - (b : ZMod p)) * ((a : ZMod p) - (b : ZMod p))⁻¹).val.testBit j.val
            else false)).card : ℚ) / (2 : ℚ) ^ m * ((s + 1 : ℕ) : ℚ) < 1

/-- Goldreich–Levin (1989) hardcore predicate / Hadamard list-decoding: a length-preserving
function `G` in `E` hard to compute on a `≥ 1 / (s + 1)` fraction of inputs by multi-output
NAND circuits yields a Boolean function in `E` with average-case bias `< 1 / (s + 1)`. -/
def H3 : Prop :=
  (∃ (G : (List Bool × List Bool) → List Bool) (c k₀ : ℕ),
    1 ≤ c ∧ ComplexityTheory.IsPolyTime G ∧
    (∀ m (x : List Bool), x.length = m → (G (List.replicate (2 ^ m) false, x)).length = m) ∧
    ∀ m ≥ k₀, ∀ (s : ℕ) (g : ℕ → ℕ × ℕ) (out : Fin m → ℕ) (h : List Bool → List Bool),
      s ^ c < 2 ^ m →
      (∀ t, m < t → t ≤ m + s → (g t).1 < t ∧ (g t).2 < t) →
      (∀ j : Fin m, out j ≤ m + s) →
      (∀ (x : Fin m → Bool) (v : ℕ → Bool), v 0 = true → (∀ i : Fin m, v (i.val + 1) = x i) →
        (∀ t, m < t → t ≤ m + s → v t = !(v (g t).1 && v (g t).2)) →
        h (List.ofFn x) = List.ofFn (fun j : Fin m => v (out j))) →
      ((Finset.univ.filter fun x : Fin m → Bool =>
          h (List.ofFn x) = G (List.replicate (2 ^ m) false, List.ofFn x)).card : ℚ) /
        (2 : ℚ) ^ m * ((s + 1 : ℕ) : ℚ) < 1) →
  ∃ (F : (List Bool × List Bool) → Bool) (c k₀ : ℕ), 1 ≤ c ∧ ComplexityTheory.IsPolyTime F ∧
    ∀ k ≥ k₀, ∀ (s : ℕ) (g : ℕ → ℕ × ℕ) (h : List Bool → Bool), s ^ c < 2 ^ k →
      (∀ t, k < t → t ≤ k + s → (g t).1 < t ∧ (g t).2 < t) →
      (∀ (z : Fin k → Bool) (v : ℕ → Bool), v 0 = true → (∀ i : Fin k, v (i.val + 1) = z i) →
        (∀ t, k < t → t ≤ k + s → v t = !(v (g t).1 && v (g t).2)) → v (k + s) = h (List.ofFn z)) →
      |((Finset.univ.filter fun z : Fin k → Bool =>
          h (List.ofFn z) = F (List.replicate (2 ^ k) false, List.ofFn z)).card : ℚ) /
          (2 : ℚ) ^ k - (1 : ℚ) / 2| * ((s + 1 : ℕ) : ℚ) < 1

theorem main : H1 → H2 → H3 → OMA.R_ComplexityTheory_P_eq_BPP_R1_H1_R1_H2_R2_H2_R1_H2_R1.H1 := by
  rintro hpoly hdec hgl ⟨F, c, k₀, hc, hF, hwc⟩
  let r := 120 * c
  obtain ⟨G, hG_poly, hG_len, hG_rm⟩ := hpoly F r (by omega) hF
  refine hgl ⟨G, 12000 * c, max (12 * r * (k₀ / r + 1)) (12 * r * max (r + 10) 30), by omega,
    hG_poly, hG_len, ?_⟩
  intro m hm s g out h hs hg hout hh
  have hm_lo : 12 * r * max (r + 10) 30 ≤ m := le_trans (le_max_right _ _) hm
  obtain ⟨p, hp, hp_lo, hp_hi, hG_eq⟩ := hG_rm m hm_lo
  have hn_ge : k₀ ≤ r * (m / r / 12) := by
    have hm1 : 12 * r * (k₀ / r + 1) ≤ m := le_trans (le_max_left _ _) hm
    have hdiv1 : 12 * (k₀ / r + 1) ≤ m / r :=
      (Nat.le_div_iff_mul_le (by omega : 0 < r)).mpr (by linarith)
    have hdiv2 : k₀ / r + 1 ≤ m / r / 12 := by omega
    have hlt := Nat.lt_mul_div_succ k₀ (by omega : 0 < r)
    have hmul : r * (k₀ / r + 1) ≤ r * (m / r / 12) := Nat.mul_le_mul_left r hdiv2
    omega
  simp_rw [hG_eq]
  exact hdec c m p hc hm_lo hp hp_lo hp_hi
    (fun z => F (List.replicate (2 ^ (r * (m / r / 12))) false, List.ofFn z))
    (fun s' g' hs' hg' => hwc _ hn_ge s' g' hs' hg')
    s g out h hs hg hout hh

end OMA.R_ComplexityTheory_P_eq_BPP_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1
