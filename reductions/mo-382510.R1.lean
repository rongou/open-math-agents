import OMAStatements.S_mo_382510

-- Credit: @bigdegenenergy
namespace OMA.R_mo_382510_R1

open OMA.S_mo_382510 (Word firstColor differential homologyDimension)
open Filter
open scoped Topology Classical

/-- The signed degree-lowering map at the first equal-color adjacency contracts
    exactly the nonalternating sector. The differential is supported on that sector. -/
def H1 : Prop :=
  ∀ n : ℕ,
    let bad : Word n → Prop := fun u =>
      ∃ (i : Fin n) (hi : i.val + 1 < n),
        firstColor (u i) ↔ firstColor (u ⟨i.val + 1, hi⟩)
    let P : Matrix (Word n) (Word n) ℚ :=
      Matrix.diagonal fun u => if bad u then 1 else 0
    differential n * differential n = 0 ∧
      (∃ S : Matrix (Word n) (Word n) ℚ,
        differential n * S + S * differential n = P ∧ differential n * P = differential n)

/-- A square-zero map that contracts onto a coordinate sector and is zero off
    that sector has rank half the dimension of the sector. -/
def H2 : Prop :=
  ∀ (ι : Type) [Fintype ι] [DecidableEq ι] (p : ι → Prop) [DecidablePred p]
    (D S : Matrix ι ι ℚ),
    let P : Matrix ι ι ℚ := Matrix.diagonal fun i => if p i then 1 else 0
    D * D = 0 → D * S + S * D = P → D * P = D →
      2 * D.rank = Fintype.card {i // p i}

/-- At positive length there are two alternating color patterns. The colors
    have respectively two and four letters, so each pair contributes eight choices. -/
def H3 : Prop :=
  ∀ n : ℕ, 0 < n →
    Fintype.card {u : Word n // ¬ ∃ (i : Fin n) (hi : i.val + 1 < n),
      firstColor (u i) ↔ firstColor (u ⟨i.val + 1, hi⟩)} =
      if n % 2 = 0 then 2 * 8 ^ (n / 2) else 6 * 8 ^ (n / 2)

/-- Equivalence to a positive exponential times an integral power forces the
    adjacent-term quotient to converge to the exponential base. -/
def H4 : Prop :=
  ∀ (f : ℕ → ℝ) (C a : ℝ) (b : ℤ), 0 < C → 0 < a →
    Asymptotics.IsEquivalent atTop f (fun n : ℕ => C * a ^ n * (n : ℝ) ^ b) →
    Tendsto (fun n : ℕ => f (n + 1) / f n) atTop (𝓝 a)

private lemma ratio_even
    (h : ∀ n : ℕ, 0 < n → homologyDimension n =
      if n % 2 = 0 then 2 * 8 ^ (n / 2) else 6 * 8 ^ (n / 2)) (k : ℕ) :
    (homologyDimension (2 * (k + 1) + 1) : ℝ) /
      (homologyDimension (2 * (k + 1)) : ℝ) = 3 := by
  have h₀ := h (2 * (k + 1)) (by omega)
  have h₁ := h (2 * (k + 1) + 1) (by omega)
  rw [if_pos (by omega : 2 * (k + 1) % 2 = 0),
    show 2 * (k + 1) / 2 = k + 1 by omega] at h₀
  rw [if_neg (by omega : (2 * (k + 1) + 1) % 2 ≠ 0),
    show (2 * (k + 1) + 1) / 2 = k + 1 by omega] at h₁
  rw [h₀, h₁]
  push_cast
  field_simp
  <;> ring

private lemma ratio_odd
    (h : ∀ n : ℕ, 0 < n → homologyDimension n =
      if n % 2 = 0 then 2 * 8 ^ (n / 2) else 6 * 8 ^ (n / 2)) (k : ℕ) :
    (homologyDimension (2 * k + 1 + 1) : ℝ) /
      (homologyDimension (2 * k + 1) : ℝ) = 8 / 3 := by
  have h₀ := h (2 * k + 1) (by omega)
  have h₁ := h (2 * k + 1 + 1) (by omega)
  rw [if_neg (by omega : (2 * k + 1) % 2 ≠ 0),
    show (2 * k + 1) / 2 = k by omega] at h₀
  rw [if_pos (by omega : (2 * k + 1 + 1) % 2 = 0),
    show (2 * k + 1 + 1) / 2 = k + 1 by omega] at h₁
  rw [h₀, h₁]
  push_cast
  rw [pow_succ]
  field_simp
  <;> ring

theorem main : H1 → H2 → H3 → H4 → type_of% @OMA.S_mo_382510.main := by
  intro h₁ h₂ h₃ h₄
  have hd : ∀ n : ℕ, 0 < n → homologyDimension n =
      if n % 2 = 0 then 2 * 8 ^ (n / 2) else 6 * 8 ^ (n / 2) := by
    intro n hn
    let p : Word n → Prop := fun u =>
      ∃ (i : Fin n) (hi : i.val + 1 < n),
        firstColor (u i) ↔ firstColor (u ⟨i.val + 1, hi⟩)
    obtain ⟨hsq, S, hS, hP⟩ := h₁ n
    have hr := h₂ (Word n) p (differential n) S hsq hS hP
    rw [homologyDimension, hr, ← Fintype.card_subtype_compl p]
    exact h₃ n hn
  refine ⟨fun n => (h₁ n).1, hd, ?_⟩
  rintro ⟨C, a, b, hC, ha, _, hequiv⟩
  have hlim := h₄ (fun n => (homologyDimension n : ℝ)) C a b hC ha hequiv
  have hE : StrictMono (fun k : ℕ => 2 * (k + 1)) := by
    intro j k hjk
    dsimp
    omega
  have hO : StrictMono (fun k : ℕ => 2 * k + 1) := by
    intro j k hjk
    dsimp
    omega
  have he : a = (3 : ℝ) := tendsto_nhds_unique_of_eventuallyEq
    (hlim.comp hE.tendsto_atTop) tendsto_const_nhds (Eventually.of_forall (ratio_even hd))
  have ho : a = (8 / 3 : ℝ) := tendsto_nhds_unique_of_eventuallyEq
    (hlim.comp hO.tendsto_atTop) tendsto_const_nhds (Eventually.of_forall (ratio_odd hd))
  rw [he] at ho
  norm_num at ho

end OMA.R_mo_382510_R1
