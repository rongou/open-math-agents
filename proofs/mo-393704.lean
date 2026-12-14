import OMAStatements.S_mo_393704
import Mathlib.Data.Rat.Defs
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.TensorProduct.Basic
import Mathlib.RingTheory.PowerSeries.Basic

open TensorProduct

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_393704.main) := by
  intro hmain
  let diagSeries : MvPowerSeries (Fin 2) ℚ :=
    fun s : Fin 2 →₀ ℕ => if s 0 = s 1 then 1 else 0
  rcases hmain ℚ diagSeries with ⟨t, ht⟩
  have hrep : ∀ u : TensorProduct ℚ (PowerSeries ℚ) (PowerSeries ℚ),
      ∃ (r : ℕ) (f g : Fin r → PowerSeries ℚ),
        u = ∑ i : Fin r, f i ⊗ₜ[ℚ] g i := by
    intro u
    induction u using TensorProduct.induction_on with
    | zero =>
      exact ⟨0, Fin.elim0, Fin.elim0, by simp⟩
    | tmul a b =>
      exact ⟨1, fun _ => a, fun _ => b, by simp⟩
    | add u₁ u₂ ih₁ ih₂ =>
      rcases ih₁ with ⟨r₁, f₁, g₁, rfl⟩
      rcases ih₂ with ⟨r₂, f₂, g₂, rfl⟩
      refine ⟨r₁ + r₂, Fin.append f₁ f₂, Fin.append g₁ g₂, ?_⟩
      rw [Fin.sum_univ_add]
      congr 1
      · apply Finset.sum_congr rfl
        intro i _
        simp [Fin.append_left]
      · apply Finset.sum_congr rfl
        intro i _
        simp [Fin.append_right]
  rcases hrep t with ⟨r, f, g, rfl⟩
  have hcoeff : ∀ m n : ℕ,
      (∑ i : Fin r, PowerSeries.coeff m (f i) * PowerSeries.coeff n (g i)) =
        if m = n then (1 : ℚ) else 0 := by
    intro m n
    let s : Fin 2 →₀ ℕ := Finsupp.single 0 m + Finsupp.single 1 n
    have hs0 : s 0 = m := by simp [s]
    have hs1 : s 1 = n := by simp [s]
    have hval := congrArg (MvPowerSeries.coeff s) ht
    rw [map_sum, map_sum] at hval
    have hterm : ∀ i : Fin r,
        MvPowerSeries.coeff s (OMA.S_mo_393704.prodSeriesMap ℚ (f i ⊗ₜ[ℚ] g i)) =
          PowerSeries.coeff (s 0) (f i) * PowerSeries.coeff (s 1) (g i) := fun _ => rfl
    simp only [hterm, hs0, hs1] at hval
    change (∑ i : Fin r, PowerSeries.coeff m (f i) * PowerSeries.coeff n (g i)) =
        (if s 0 = s 1 then (1 : ℚ) else 0) at hval
    simpa [hs0, hs1] using hval
  let L : (Fin (r + 1) → ℚ) →ₗ[ℚ] (Fin r → ℚ) :=
    { toFun := fun v i => ∑ m : Fin (r + 1), v m * PowerSeries.coeff m.1 (f i)
      map_add' := fun v₁ v₂ => by
        funext i
        simp [add_mul, Finset.sum_add_distrib]
      map_smul' := fun c v => by
        funext i
        simp [mul_assoc, Finset.mul_sum] }
  have hlt : Module.finrank ℚ (Fin r → ℚ) < Module.finrank ℚ (Fin (r + 1) → ℚ) := by
    simp
  have hker : LinearMap.ker L ≠ ⊥ := L.ker_ne_bot_of_finrank_lt hlt
  have hex : ∃ v ∈ LinearMap.ker L, v ≠ 0 := Submodule.exists_mem_ne_zero_of_ne_bot hker
  rcases hex with ⟨v, hvker, hvne⟩
  have hex_n : ∃ n : Fin (r + 1), v n ≠ 0 := by
    by_contra hall
    push Not at hall
    exact hvne (funext hall)
  rcases hex_n with ⟨n, hvn⟩
  have hzero : v n = 0 := by
    calc v n
        = ∑ m : Fin (r + 1), v m * (if m.1 = n.1 then (1 : ℚ) else 0) := by
          have : ∀ m : Fin (r + 1),
              v m * (if m.1 = n.1 then (1 : ℚ) else 0) = if m = n then v m else 0 := by
            intro m
            by_cases hmn : m = n
            · subst hmn; simp
            · have hne : m.1 ≠ n.1 := fun h => hmn (Fin.ext h)
              simp [hmn, hne]
          simp [this]
      _ = ∑ m : Fin (r + 1), v m * (∑ i : Fin r, PowerSeries.coeff m.1 (f i) * PowerSeries.coeff n.1 (g i)) := by
          apply Finset.sum_congr rfl
          intro m _
          rw [hcoeff m.1 n.1]
      _ = ∑ m : Fin (r + 1), ∑ i : Fin r, (v m * PowerSeries.coeff m.1 (f i)) * PowerSeries.coeff n.1 (g i) := by
          apply Finset.sum_congr rfl
          intro m _
          rw [Finset.mul_sum]
          apply Finset.sum_congr rfl
          intro i _
          ring
      _ = ∑ i : Fin r, ∑ m : Fin (r + 1), (v m * PowerSeries.coeff m.1 (f i)) * PowerSeries.coeff n.1 (g i) := by
          rw [Finset.sum_comm]
      _ = ∑ i : Fin r, (∑ m : Fin (r + 1), v m * PowerSeries.coeff m.1 (f i)) * PowerSeries.coeff n.1 (g i) := by
          apply Finset.sum_congr rfl
          intro i _
          rw [Finset.sum_mul]
      _ = ∑ i : Fin r, (L v i) * PowerSeries.coeff n.1 (g i) := rfl
      _ = ∑ i : Fin r, 0 * PowerSeries.coeff n.1 (g i) := by
          apply Finset.sum_congr rfl
          intro i _
          have hi : L v i = 0 := congrFun hvker i
          rw [hi]
      _ = 0 := by simp
  exact hvn hzero
