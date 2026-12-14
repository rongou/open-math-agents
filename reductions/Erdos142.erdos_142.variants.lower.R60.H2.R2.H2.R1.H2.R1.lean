import OMAReductions.R_Erdos142_erdos_142_variants_lower_R60_H2_R2_H2_R1

/-! Transfer a finite coloring bound to dense sets using translates. -/

namespace OMA.R_Erdos142_erdos_142_variants_lower_R60_H2_R2_H2_R1_H2_R1

open Real

/-- Cover the shifted interval by translates of a dense set. Random shifts
in the interval from zero to twice N minus one hit each point with
probability at least one over twice q per draw. -/
def H1 : Prop :=
  ∀ (N q : ℕ) (A : Finset ℕ), 0 < N → A ⊆ Finset.Icc 1 N → N ≤ q * A.card →
    ∃ m : ℕ, (m : ℝ) ≤ 4 * q * (1 + log N) ∧
      ∃ s : Fin m → ℕ, ∀ x ∈ Finset.Icc 1 N, ∃ j : Fin m, ∃ y ∈ A, y + s j = x + N

/-- Quasipolynomial bound in the number of colors for fixed progression length. -/
def H2 : Prop :=
  ∀ k : ℕ, 3 ≤ k → ∃ B : ℕ, ∀ N m : ℕ,
    (B : ℝ) * (1 + log (m + 1 : ℝ)) ^ B ≤ log N →
    ∀ color : ℕ → Fin m, ∃ a d : ℕ, 0 < d ∧
      ∀ i < k, a + i * d ∈ Finset.Icc 1 N ∧ color (a + i * d) = color a

/-- Absorb the logarithmic covering loss in the threshold exponent. -/
def H3 : Prop :=
  ∀ B : ℕ, ∃ C : ℕ, ∀ N q m : ℕ, 0 < N →
    (m : ℝ) ≤ 4 * q * (1 + log N) →
    (C : ℝ) * (1 + log (q + 1 : ℝ)) ^ C ≤ log N →
    (B : ℝ) * (1 + log (m + 1 : ℝ)) ^ B ≤ log N

theorem main : H1 → H2 → H3 → OMA.R_Erdos142_erdos_142_variants_lower_R60_H2_R2_H2_R1.H2 := by
  classical
  intro cover ramsey absorb k hk
  obtain ⟨B, hB⟩ := ramsey k hk
  obtain ⟨C, hC⟩ := absorb B
  refine ⟨C, ?_⟩
  intro N q A hN hA hsize hlog
  obtain ⟨m, hm, s, hs⟩ := cover N q A hN hA hsize
  have hone : 1 ∈ Finset.Icc 1 N := Finset.mem_Icc.mpr ⟨le_rfl, hN⟩
  let color (x : ℕ) : Fin m :=
    if hx : x ∈ Finset.Icc 1 N then (hs x hx).choose else (hs 1 hone).choose
  have hit (x : ℕ) (hx : x ∈ Finset.Icc 1 N) : ∃ y ∈ A, y + s (color x) = x + N := by
    simpa only [color, dif_pos hx] using (hs x hx).choose_spec
  obtain ⟨a, d, hd, hp⟩ := hB N m (hC N q m hN hm hlog) color
  have ha : a ∈ Finset.Icc 1 N := by simpa using (hp 0 (by omega)).1
  obtain ⟨b, hb, heq⟩ := hit a ha
  refine ⟨b, d, hd, ?_⟩
  intro i hi
  obtain ⟨hx, hc⟩ := hp i hi
  obtain ⟨y, hy, hyEq⟩ := hit _ hx
  rw [hc] at hyEq
  rwa [show b + i * d = y by omega]

end OMA.R_Erdos142_erdos_142_variants_lower_R60_H2_R2_H2_R1_H2_R1
