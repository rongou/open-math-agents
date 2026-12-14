import OMAStatements.S_mo_257333
import Mathlib
open OMA.S_mo_257333 Filter
theorem OMA.solution : type_of% @OMA.S_mo_257333.main := by
  intro M b P hb _ _ _
  dsimp only
  suffices h : ¬ _ by exact ⟨h, fun hl => (h hl).elim⟩
  rintro ⟨c,d,hc,hd,h⟩
  obtain ⟨K,hK⟩ := eventually_atTop.1 h
  obtain ⟨L,hL⟩ := exists_nat_gt (1 / d)
  let N := K + L + 1
  have hN : 0 < N := by dsimp [N]; omega
  let j : Fin N := ⟨0,hN⟩
  let s : V N := EuclideanSpace.single j (Real.sqrt N)
  have hs : ‖s‖ = Real.sqrt N := by simp [s, Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _)]
  have hs' : s ∈ shell N := by have := Real.sqrt_nonneg (N : ℝ); constructor <;> rw [hs] <;> linarith
  have hlow := hK N (by dsimp [N]; omega) s hs'
  have sub : (Finset.univ.filter (fun i => c / (N : ℝ)^3 ≤ score (M N s) (b N i) i)) ⊆ {j} := by
    intro i hi
    by_contra hn
    have hij : i ≠ j := by simpa using hn
    have hz : s i = 0 := by simp [s, EuclideanSpace.single_apply, hij, Ne.symm hij]
    have hi' := (Finset.mem_filter.mp hi).2
    simp [score, hb, hz] at hi'
    have hpos : 0 < (N : ℝ) := by exact_mod_cast hN
    have : 0 < c / (N : ℝ)^3 := by positivity
    linarith
  have hcard := Finset.card_le_card sub
  rw [Finset.card_singleton] at hcard
  have hh : d * N ≤ 1 := hlow.trans (by exact_mod_cast hcard)
  have hLN : (L : ℝ) ≤ N := by exact_mod_cast (show L ≤ N by dsimp [N]; omega)
  have := (div_lt_iff₀ hd).1 hL
  nlinarith [mul_le_mul_of_nonneg_left hLN hd.le]
