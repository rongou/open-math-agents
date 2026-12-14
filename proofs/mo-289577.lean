import OMAStatements.S_mo_289577
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

open OMA.S_mo_289577

private theorem cech3_cech2 {I G : Type*} [AddCommGroup G] (f : I → I → I → G)
    (i₀ i₁ i₂ i₃ i₄ : I) :
    cech3 (cech2 f) i₀ i₁ i₂ i₃ i₄ = 0 := by
  unfold cech3 cech2
  abel

theorem OMA.solution : type_of% @OMA.S_mo_289577.main := by
  intro I c cLift rLift hcoc hcLift hrLift
  -- 1. Bockstein 3-cocycle β from cLift
  have hdiv2 : ∀ i j k l : I, 2 ∣ cech2 cLift i j k l := by
    intro i j k l
    exact (ZMod.intCast_zmod_eq_zero_iff_dvd (cech2 cLift i j k l) 2).mp (by
      unfold cech2
      push_cast
      rw [hcLift j k l, hcLift i k l, hcLift i j l, hcLift i j k]
      exact hcoc i j k l)
  choose β hβ using hdiv2
  have hβ_eq : ∀ i j k l : I, 2 * β i j k l = cech2 cLift i j k l :=
    fun i j k l => (hβ i j k l).symm
  have hβ_coc : ∀ i₀ i₁ i₂ i₃ i₄ : I, cech3 β i₀ i₁ i₂ i₃ i₄ = 0 := by
    intro i₀ i₁ i₂ i₃ i₄
    have h2 : 2 * cech3 β i₀ i₁ i₂ i₃ i₄ = 0 := by
      have hlin : 2 * cech3 β i₀ i₁ i₂ i₃ i₄ =
          cech3 (fun a b c d => 2 * β a b c d) i₀ i₁ i₂ i₃ i₄ := by
        unfold cech3; ring
      rw [hlin]
      have hfun : (fun a b c d => 2 * β a b c d) = cech2 cLift := by
        funext a b c d; exact hβ_eq a b c d
      rw [hfun, cech3_cech2]
    omega
  -- 2. Compare rLift with cLift / 2: their difference is an integer 2-cochain b
  have hdiff_int : ∀ i j k : I, ∃ b : ℤ, rLift i j k - (cLift i j k : ℝ) / 2 = (b : ℝ) := by
    intro i j k
    rcases hrLift i j k with ⟨m, hm⟩
    have hmod : ((c i j k).val : ZMod 2) = (cLift i j k : ZMod 2) := by
      rw [ZMod.natCast_zmod_val, hcLift i j k]
    have hsub0 : ((cLift i j k - ((c i j k).val : ℤ) : ℤ) : ZMod 2) = 0 := by
      push_cast
      rw [hmod, sub_self]
    rcases (ZMod.intCast_zmod_eq_zero_iff_dvd _ 2).mp hsub0 with ⟨q, hq⟩
    refine ⟨m - q, ?_⟩
    have hqR : (cLift i j k : ℝ) - ((c i j k).val : ℝ) = 2 * (q : ℝ) := by
      have h1 : ((cLift i j k - ((c i j k).val : ℤ) : ℤ) : ℝ) = ((2 * q : ℤ) : ℝ) := by
        exact_mod_cast hq
      push_cast at h1
      exact h1
    change rLift i j k - ((c i j k).val : ℝ) / 2 = (m : ℝ) at hm
    push_cast
    linarith
  choose b hb using hdiff_int
  -- 3. Exponential 3-cocycle d = β + cech2 b
  let d : I → I → I → I → ℤ := fun i j k l => β i j k l + cech2 b i j k l
  have hd_eq : ∀ i j k l : I, (d i j k l : ℝ) = cech2 rLift i j k l := by
    intro i j k l
    have hβR : (2 : ℝ) * (β i j k l : ℝ) = ((cech2 cLift i j k l : ℤ) : ℝ) := by
      exact_mod_cast hβ_eq i j k l
    have h1 := hb j k l; have h2 := hb i k l; have h3 := hb i j l; have h4 := hb i j k
    dsimp only [d]
    unfold cech2 at hβR ⊢
    push_cast at hβR ⊢
    linarith
  have hd_coc : ∀ i₀ i₁ i₂ i₃ i₄ : I, cech3 d i₀ i₁ i₂ i₃ i₄ = 0 := by
    intro i₀ i₁ i₂ i₃ i₄
    have h1 := hβ_coc i₀ i₁ i₂ i₃ i₄
    have h2 := cech3_cech2 b i₀ i₁ i₂ i₃ i₄
    dsimp only [d]
    unfold cech3 at h1 h2 ⊢
    linarith
  refine ⟨β, d, hβ_eq, hβ_coc, hd_eq, hd_coc, b, ?_⟩
  intro i j k l
  dsimp only [d]
  ring
