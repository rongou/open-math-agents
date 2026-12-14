import OMAReductions.R_Erdos142_erdos_142_variants_lower_R11_H2_R2

/-! Translate covers convert a multicolor progression bound into a density bound. -/
namespace OMA.R_Erdos142_erdos_142_variants_lower_R11_H2_R2_H2_R1

open Erdos142 Filter R_Erdos142_erdos_142_variants_lower_R11

/-- A dense set covers an interval by polynomially many translates.
The integer shifts allow translations in either direction. -/
def H1 : Prop :=
  ∀ δ : ℝ, 0 < δ → ∀ᶠ n : ℕ in atTop, ∀ S : Finset ℕ,
    S ⊆ Finset.Icc 1 (4 ^ n) →
    δ < (n : ℝ) * ((S.card : ℝ) / (4 : ℝ) ^ n) →
    ∃ t : Fin (n ^ 3) → ℤ, ∀ x ∈ Finset.Icc 1 (4 ^ n : ℕ),
      ∃ c, ∃ y ∈ S, (y : ℤ) = x + t c

/-- Multicolor van der Waerden estimate on exponential intervals. -/
def H2 : Prop :=
  ∀ k : ℕ, 4 ≤ k → ∀ᶠ n : ℕ in atTop, ∀ f : ℕ → Fin (n ^ 3),
    ∃ a d : ℕ, 0 < d ∧ ∀ i < k,
      a + i * d ∈ Finset.Icc 1 (4 ^ n) ∧ f (a + i * d) = f a

theorem main : H1 → H2 → OMA.R_Erdos142_erdos_142_variants_lower_R11_H2_R2.H2 := by
  classical
  intro hcover hcolor k hk η hη
  filter_upwards [hcover (η / 2) (by positivity), hcolor k hk, eventually_ge_atTop 1]
    with n hc hw hn
  intro j _
  have ha := blockDensity_antitone (k := k) (by omega : 1 < k)
    (show n ≤ j + n by omega)
  apply le_trans (mul_le_mul_of_nonneg_left ha (by positivity : 0 ≤ 2 * (n : ℝ)))
  by_contra! hlarge
  obtain ⟨S, hS, hf, he⟩ := exists_maximizer (k := k) (by omega) (4 ^ n)
  rw [he] at hlarge
  obtain ⟨t, ht⟩ := hc S hS (by linarith)
  have : NeZero (n ^ 3) := ⟨by positivity⟩
  let f (x : ℕ) : Fin (n ^ 3) :=
    if hx : x ∈ Finset.Icc 1 (4 ^ n) then (ht x hx).choose else 0
  have hmem (x : ℕ) (hx : x ∈ Finset.Icc 1 (4 ^ n)) :
      ∃ y ∈ S, (y : ℤ) = x + t (f x) := by
    simpa only [f, dif_pos hx] using (ht x hx).choose_spec
  obtain ⟨a, d, hd, hp⟩ := hw f
  obtain ⟨b, _, hb⟩ := hmem a (by simpa using (hp 0 (by omega)).1)
  apply (apFree_iff (by omega : 1 < k)).mp hf
  refine ⟨b, d, hd, fun i hi => ?_⟩
  obtain ⟨y, hy, hey⟩ := hmem _ (hp i hi).1
  rw [(hp i hi).2] at hey
  have eq : y = b + i * d := by
    push_cast at hey
    exact_mod_cast (show (y : ℤ) = (b : ℤ) + (i : ℤ) * d by linarith)
  simpa [← eq] using hy

end OMA.R_Erdos142_erdos_142_variants_lower_R11_H2_R2_H2_R1
