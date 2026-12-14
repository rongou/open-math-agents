import FormalConjectures.GreensOpenProblems.«43»
import Mathlib.Algebra.Field.ZMod
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-!
# The progression case of the Alon–Peres dilation problem

Credit: @bigdegenenergy
-/

namespace OMA.R_Green43_green_43_variants_alon_peres_R2

open Filter Green43

/-- A nondegenerate half-length progression has an explicit dilation meeting every
block of three consecutive residues. -/
def H1 : Prop :=
  ∀ (p : ℕ), p.Prime → 2 < p → ∀ (A : Finset (ZMod p)) (a d : ZMod p),
    d ≠ 0 → A = (Finset.range (p / 2)).image (fun j : ℕ => a + (j : ZMod p) * d) →
    ¬ HasGap (Dilate (2 * d⁻¹) A) 3

/-- The open remainder: for non-progressions, one dilation meets the forward block
from each residue with integer offsets at most the real threshold. -/
def H2 : Prop :=
  ∀ᶠ p : ℕ in atTop, p.Prime → ∀ A : Finset (ZMod p), A.card = p / 2 →
    (¬ ∃ a d : ZMod p, d ≠ 0 ∧
      A = (Finset.range (p / 2)).image (fun j : ℕ => a + (j : ZMod p) * d)) →
    ∃ n : ZMod p, ∀ x : ZMod p, ∃ a ∈ A, ∃ i : ℕ,
      (i : ℝ) ≤ (p : ℝ) ^ (0.49 : ℝ) ∧ x + (i : ZMod p) = n * a

/-- After dilation, the progression is a translate of `0, 2, …, p - 3`.
Before the last two residues, move forward by at most one to an even residue;
from the last two, wrap to zero. -/
theorem progression_case : H1 := by
  intro p hp hp₂ A a d hd hA
  let _ : Fact p.Prime := ⟨hp⟩
  have hpodd : p % 2 = 1 := hp.eq_two_or_odd.resolve_left (by omega)
  let n : ZMod p := 2 * d⁻¹
  change ¬ HasGap (Dilate n A) 3
  have hnd : n * d = 2 := by
    dsimp [n]
    rw [mul_assoc, inv_mul_cancel₀ hd, mul_one]
  have hmem (j : ℕ) (hj : j < p / 2) : n * a + 2 * (j : ZMod p) ∈ Dilate n A := by
    apply Finset.mem_image.mpr
    refine ⟨a + (j : ZMod p) * d, ?_, ?_⟩
    · rw [hA]
      exact Finset.mem_image.mpr ⟨j, Finset.mem_range.mpr hj, rfl⟩
    · calc
        n * (a + (j : ZMod p) * d) = n * a + (n * d) * (j : ZMod p) := by ring
        _ = _ := by rw [hnd]
  rintro ⟨x, hgap⟩
  let k := (x - n * a).val
  have hk : k < p := ZMod.val_lt _
  have hx : n * a + (k : ZMod p) = x := by
    dsimp [k]
    rw [ZMod.natCast_zmod_val]
    ring
  have hhit : ∃ i : ℕ, i < 3 ∧ ∃ j : ℕ, j < p / 2 ∧
      ((k + i : ℕ) : ZMod p) = 2 * (j : ZMod p) := by
    by_cases h : k < p - 2
    · let j := (k + k % 2) / 2
      have heq : k + k % 2 = 2 * j := by dsimp [j]; omega
      refine ⟨k % 2, by omega, j, by dsimp [j]; omega, ?_⟩
      simp only [heq, Nat.cast_mul, Nat.cast_ofNat]
    · refine ⟨p - k, by omega, 0, by omega, ?_⟩
      simp [show k + (p - k) = p by omega]
  obtain ⟨i, hi, j, hj, hij⟩ := hhit
  apply hgap i hi
  rw [← hx, add_assoc, ← Nat.cast_add, hij]
  exact hmem j hj

/-- For large primes the threshold is at least two, so the uniform three-residue
bound suffices on progressions; otherwise use the short-block covering in the remainder. -/
theorem main : H1 → H2 → type_of% @Green43.green_43.variants.alon_peres := by
  intro h1 h2
  have hgrow : Tendsto (fun p : ℕ => (p : ℝ) ^ (0.49 : ℝ)) atTop atTop :=
    (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 0.49)).comp
      tendsto_natCast_atTop_atTop
  have hthreshold : ∀ᶠ p : ℕ in atTop, (2 : ℝ) ≤ (p : ℝ) ^ (0.49 : ℝ) :=
    hgrow.eventually (eventually_ge_atTop (2 : ℝ))
  filter_upwards [h2, eventually_ge_atTop (3 : ℕ), hthreshold] with p hrest hp₃ hpow
  intro hp A hcard
  by_cases hprog : ∃ a d : ZMod p, d ≠ 0 ∧
      A = (Finset.range (p / 2)).image (fun j : ℕ => a + (j : ZMod p) * d)
  · obtain ⟨a, d, hd, hA⟩ := hprog
    refine ⟨2 * d⁻¹, ?_⟩
    intro L hL hgap
    have h3 : 3 ≤ L := by
      have h2L : (2 : ℝ) < (L : ℝ) := lt_of_le_of_lt hpow hL
      have h2L' : 2 < L := by exact_mod_cast h2L
      omega
    apply h1 p hp (by omega) A a d hd hA
    obtain ⟨x, hx⟩ := hgap
    exact ⟨x, fun i hi => hx i (lt_of_lt_of_le hi h3)⟩
  · obtain ⟨n, hn⟩ := hrest hp A hcard hprog
    refine ⟨n, ?_⟩
    rintro L hL ⟨x, hx⟩
    obtain ⟨a, ha, i, hi, heq⟩ := hn x
    have hiL : i < L := by exact_mod_cast (lt_of_le_of_lt hi hL)
    exact hx i hiL (Finset.mem_image.mpr ⟨a, ha, heq.symm⟩)

end OMA.R_Green43_green_43_variants_alon_peres_R2
