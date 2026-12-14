import OMAReductions.R_Erdos142_erdos_142_variants_lower_R1_H2_R1_H1_R3_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1
import Mathlib

-- Credit: @LordMike
-- Port of reductions/Erdos142.erdos_142.variants.lower.R3.H2.R1.H2.R1.H1.R1.H1.R1.H1.R1.H1.R1.H2.R1.H2.R1.H2.R1.lean by its author onto the identical hypothesis statement Erdos142.erdos_142.variants.lower.R1.H2.R1.H1.R3.H1.R1.H1.R1.H1.R1.H1.R1.H2.R1.H2.R1.H2.

/-! Rectangular-grid form of OpenAI’s published pivot bound at 3344da59991e. Registry port and specialization by Thomas Fredrickson with Codex. R3 by @mucoucah. -/
namespace OMA.R_Erdos142_erdos_142_variants_lower_R1_H2_R1_H1_R3_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1
open Real Set MvPolynomial
open scoped BigOperators NNReal

def H1 : Prop :=
  ∀ k : ℕ, 4 ≤ k → ∀ δ : ℝ, 0 < δ → ∃ (ε : ℝ) (L : ℕ), 0 < ε ∧ ε < 1 ∧ 2 ≤ L ∧
  ∀ (p B : ℝ), 2 ≤ p → 1 ≤ B → ∀ (N : ℕ) [NeZero N] (F : ZMod N → ℝ),
  (∀ j : ℕ, 1 ≤ j → j ≤ k-1 → ∀ d : Fin j → ℕ,
        (∀ i, 1 ≤ d i ∧ (d i : ℝ) ≤ B*p) → ∀ e : ((i : Fin j) → Fin (d i)) → Bool,
        (𝔼 z : (i : Fin j) → Fin (d i) → ZMod N,
          ∏ b : (i : Fin j) → Fin (d i), if e b then F (∑ i, z i (b i)) else 1)
           ≤ ((1+ε)^k)^(∏ i, d i) + exp (-(L:ℝ))) →
  ∀ l ≤ k-2, ∀ q : ℕ, 1 ≤ q → (q:ℝ) ≤ B*p →
        ∀ (v : Fin l → ZMod N) (a : ZMod N), (∀ j, IsUnit (a-v j)) →
        let zsum := fun (z : Fin l → Fin q → ZMod N) (b : Fin l → Fin q) =>
          ∑ j, (a-v j)*z j (b j)
        (𝔼 z, 𝔼 u, ∏ b, F (u + zsum z b)) ≤ (1+δ)^(q^l) ∧
        ∀ e : (Fin l → Fin q) → Bool,
          (𝔼 z, 𝔼 u, 𝔼 w, ∏ b, if e b then F (u+zsum z b)*F (w+zsum z b) else 1)
            ≤ (1+δ)^(2*q^l)

def H2 : Prop :=
  ∀ k : ℕ, 4 ≤ k →
  let patch := (fun (d : ℕ) (U : ℝ) (g : ℕ → ℝ) =>
    ∃ (w : Fin d → ℕ) (P : (i : Fin d) → MvPolynomial (Unit ⊕ Fin i.val) ℝ)
      (φ : (Fin d → ℝ) → ℝ) (L : ℝ≥0), Monotone w ∧ (∀ i, 1 ≤ w i ∧ w i ≤ k-2) ∧
      (∀ i, P i ∈ restrictSupport ℝ {m | Finsupp.weight
        (Sum.elim (fun _ => 1) (fun j : Fin i.val => w (j.castLE i.isLt.le))) m ≤ w i}) ∧
      (∀ x, 0 ≤ φ x ∧ φ x ≤ 1) ∧ (∀ x, φ x ≠ 0 → ∀ i, |x i| ≤ 1/4) ∧
      LipschitzWith L φ ∧ (L : ℝ)+2 ≤ exp U ∧ ∀ t, g t = ∑' z : Fin d → ℤ,
        φ (fun i => (z i : ℝ) - aeval
          (Sum.elim (fun _ => (t : ℝ)) (fun j : Fin i.val => (z (j.castLE i.isLt.le) : ℝ))) (P i)))
  ∀ ε B : ℝ, 0 < ε → ε < 1 → 1 ≤ B → ∀ L : ℕ, 2 ≤ L → ∃ (H : ℝ) (C : ℕ), 1 < H ∧ 1 ≤ C ∧ ∀ p ≥ (2:ℝ),
    let x := (2+p)^C
    ∀ (N : ℕ) (f : ℕ → ℝ) (hp : N.Prime),
      letI : NeZero N := ⟨hp.ne_zero⟩
      let a := 𝔼 i : Fin N, f i.val
      exp (-p) ≤ a → exp x ≤ N → (∀ i < N, f i ∈ Icc 0 1) →
      (64*k ≤ N → ¬ (∀ (c : AddChar (ZMod N) ℂ) (t : Bool × Bool),
      let F := fun u : ZMod N => 1 + ((1 + (if t.2 then 1 else -1) *
        (if t.1 then (c u).re else (c u).im))/2) * (f u.val / a - 1)
      ∀ j : ℕ, 1 ≤ j → j ≤ k-1 → ∀ d : Fin j → ℕ,
        (∀ i, 1 ≤ d i ∧ (d i : ℝ) ≤ B*p) → ∀ e : ((i : Fin j) → Fin (d i)) → Bool,
        (𝔼 z : (i : Fin j) → Fin (d i) → ZMod N,
          ∏ b : (i : Fin j) → Fin (d i), if e b then F (∑ i, z i (b i)) else 1)
           ≤ ((1+ε)^k)^(∏ i, d i) + exp (-(L:ℝ)))) →
      ∃ (d : ℕ) (g : ℕ → ℝ), d ≤ ⌊x⌋₊ ∧ patch d (x-d) g ∧
        (∀ i < N, g i ∈ Icc 0 1) ∧ exp (-x) ≤ 𝔼 i : Fin N, (f i.val-H*a)*g i.val

open Real in
set_option maxHeartbeats 2000000 in
theorem main : H1 → H2 → OMA.R_Erdos142_erdos_142_variants_lower_R1_H2_R1_H1_R3_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.H2 := by
  intro restrictGrid inverse k hk patch δ B hδ hB
  obtain ⟨ε,L,hε,hε1,hL,transfer⟩ := restrictGrid k hk δ hδ
  obtain ⟨H,C,hH,hC,convert⟩ := inverse k hk ε B hε hε1 hB L hL
  refine ⟨H,C,hH,hC,?_⟩
  intro p hp x N f hprime a ha hs hf bad
  letI : NeZero N := ⟨hprime.ne_zero⟩
  apply convert p hp N f hprime ha hs hf
  intro hN grids
  apply bad hN
  intro c t
  let F := fun u : ZMod N => 1 + ((1 + (if t.2 then 1 else -1) *
    (if t.1 then (c u).re else (c u).im))/2) * (f u.val / a - 1)
  exact transfer p B hp hB N F (grids c t)

end OMA.R_Erdos142_erdos_142_variants_lower_R1_H2_R1_H1_R3_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1
