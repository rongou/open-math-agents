import OMAReductions.R_LamLitt_lam_litt_variants_integrality_implies_algebraicity_R1
import Mathlib

/-!
If the rational span of the rows is everything, each unit vector `e_j` is a rational combination
of finitely many rows; clearing denominators gives `N_j • e_j = ∑_{r < K_j} μ_j r • A r` over `ℤ`
with `N_j ≠ 0`. Reducing modulo a prime `p > max (|N_j|, K_j)` kills every kernel vector `v`
of the first rows: `N_j * v j = 0` with `N_j` a unit, so `v = 0`. Otherwise a nonzero linear
functional vanishes on the span, and its values on the unit vectors give the kernel vector.
-/

namespace OMA.P_LamLitt_R1_H2

lemma span_clear {ι : Type} [Fintype ι] (A : ℕ → ι → ℤ) (x : ι → ℚ)
    (hx : x ∈ Submodule.span ℚ (Set.range fun r j => (A r j : ℚ))) :
    ∃ N : ℤ, N ≠ 0 ∧ ∃ K : ℕ, ∃ μ : ℕ → ℤ, (∀ r, K ≤ r → μ r = 0) ∧
      ∀ k, (N : ℚ) * x k = ∑ r ∈ Finset.range K, (μ r : ℚ) * (A r k : ℚ) := by
  classical
  induction hx using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨r0, rfl⟩ := hx
    refine ⟨1, one_ne_zero, r0 + 1, fun r => if r = r0 then 1 else 0, ?_, ?_⟩
    · intro r hr
      dsimp only
      rw [if_neg (by omega)]
    · intro k
      rw [Finset.sum_eq_single r0]
      · simp
      · intro b _ hb
        simp [hb]
      · intro h
        exact absurd (Finset.mem_range.2 (Nat.lt_succ_self r0)) h
  | zero =>
    exact ⟨1, one_ne_zero, 0, fun _ => 0, fun _ _ => rfl, by simp⟩
  | add x y _ _ hx hy =>
    obtain ⟨N1, hN1, K1, μ1, h10, h1⟩ := hx
    obtain ⟨N2, hN2, K2, μ2, h20, h2⟩ := hy
    refine ⟨N1 * N2, mul_ne_zero hN1 hN2, max K1 K2, fun r => N2 * μ1 r + N1 * μ2 r, ?_, ?_⟩
    · intro r hr
      dsimp only
      rw [h10 r (le_of_max_le_left hr), h20 r (le_of_max_le_right hr)]
      ring
    · intro k
      have e1 : ∑ r ∈ Finset.range (max K1 K2), (μ1 r : ℚ) * (A r k : ℚ) =
          ∑ r ∈ Finset.range K1, (μ1 r : ℚ) * (A r k : ℚ) := by
        symm
        apply Finset.sum_subset (Finset.range_subset_range.2 (le_max_left _ _))
        intro r _ hr
        rw [Finset.mem_range, not_lt] at hr
        rw [h10 r hr]
        simp
      have e2 : ∑ r ∈ Finset.range (max K1 K2), (μ2 r : ℚ) * (A r k : ℚ) =
          ∑ r ∈ Finset.range K2, (μ2 r : ℚ) * (A r k : ℚ) := by
        symm
        apply Finset.sum_subset (Finset.range_subset_range.2 (le_max_right _ _))
        intro r _ hr
        rw [Finset.mem_range, not_lt] at hr
        rw [h20 r hr]
        simp
      have : ∑ r ∈ Finset.range (max K1 K2), ((N2 * μ1 r + N1 * μ2 r : ℤ) : ℚ) * (A r k : ℚ) =
          (N2 : ℚ) * ∑ r ∈ Finset.range (max K1 K2), (μ1 r : ℚ) * (A r k : ℚ) +
          (N1 : ℚ) * ∑ r ∈ Finset.range (max K1 K2), (μ2 r : ℚ) * (A r k : ℚ) := by
        rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
        apply Finset.sum_congr rfl
        intro r _
        push_cast
        ring
      rw [this, e1, e2, ← h1 k, ← h2 k, Pi.add_apply]
      push_cast
      ring
  | smul a x _ hx =>
    obtain ⟨N, hN, K, μ, h0, h⟩ := hx
    refine ⟨N * a.den, mul_ne_zero hN (by exact_mod_cast a.den_nz), K, fun r => a.num * μ r, ?_, ?_⟩
    · intro r hr
      dsimp only
      rw [h0 r hr, mul_zero]
    · intro k
      have ha : (a.den : ℚ) * a = a.num := by
        rw [mul_comm]
        exact Rat.mul_den_eq_num a
      calc ((N * a.den : ℤ) : ℚ) * (a • x) k = (a.num : ℚ) * ((N : ℚ) * x k) := by
            rw [Pi.smul_apply, smul_eq_mul]
            push_cast
            rw [← ha]
            ring
        _ = ∑ r ∈ Finset.range K, ((a.num * μ r : ℤ) : ℚ) * (A r k : ℚ) := by
            rw [h k, Finset.mul_sum]
            apply Finset.sum_congr rfl
            intro r _
            push_cast
            ring

end OMA.P_LamLitt_R1_H2

open OMA.P_LamLitt_R1_H2 in
theorem OMA.solution :
    OMA.R_LamLitt_lam_litt_variants_integrality_implies_algebraicity_R1.H2 := by
  intro ι _ A hA
  classical
  by_cases hS : Submodule.span ℚ (Set.range fun r j => (A r j : ℚ)) = ⊤
  · exfalso
    have key := fun j : ι => span_clear A (Pi.single j 1) (hS ▸ Submodule.mem_top)
    choose N hN K μ hμ0 hμ using key
    obtain ⟨p, hBp, hp, v, hv0, hv⟩ :=
      hA ((Finset.univ.sup fun j => (N j).natAbs) + Finset.univ.sup K)
    have := Fact.mk hp
    apply hv0
    funext j
    have hNj : (N j).natAbs ≤ Finset.univ.sup fun j => (N j).natAbs :=
      Finset.le_sup (f := fun j => (N j).natAbs) (Finset.mem_univ j)
    have hKj : K j ≤ Finset.univ.sup K := Finset.le_sup (f := K) (Finset.mem_univ j)
    have hint : ∀ k, N j * (if k = j then 1 else 0 : ℤ) =
        ∑ r ∈ Finset.range (K j), μ j r * A r k := by
      intro k
      have h := hμ j k
      have e : (Pi.single j (1 : ℚ) : ι → ℚ) k = ((if k = j then 1 else 0 : ℤ) : ℚ) := by
        rw [Pi.single_apply]
        split_ifs <;> simp
      rw [e] at h
      exact_mod_cast h
    have hsum : (N j : ZMod p) * v j = 0 := by
      calc (N j : ZMod p) * v j
          = ∑ k, ((N j * (if k = j then 1 else 0 : ℤ) : ℤ) : ZMod p) * v k := by
            rw [Finset.sum_eq_single j]
            · simp
            · intro b _ hb
              simp [hb]
            · intro h
              exact absurd (Finset.mem_univ j) h
        _ = ∑ k, ((∑ r ∈ Finset.range (K j), μ j r * A r k : ℤ) : ZMod p) * v k := by
            simp_rw [hint]
        _ = ∑ r ∈ Finset.range (K j), (μ j r : ZMod p) * ∑ k, (A r k : ZMod p) * v k := by
            push_cast
            simp_rw [Finset.sum_mul, Finset.mul_sum]
            rw [Finset.sum_comm]
            apply Finset.sum_congr rfl
            intro r _
            apply Finset.sum_congr rfl
            intro k _
            ring
        _ = 0 := by
            apply Finset.sum_eq_zero
            intro r hr
            rw [hv r (by rw [Finset.mem_range] at hr; omega), mul_zero]
    have hN0 : (N j : ZMod p) ≠ 0 := by
      intro h0
      rw [ZMod.intCast_zmod_eq_zero_iff_dvd] at h0
      have h1 : p ∣ (N j).natAbs := Int.natCast_dvd.1 h0
      have h2 := Nat.le_of_dvd (Int.natAbs_pos.2 (hN j)) h1
      omega
    exact (mul_eq_zero.1 hsum).resolve_left hN0
  · obtain ⟨f, hf0, hle⟩ :=
      Submodule.exists_le_ker_of_lt_top _ (lt_top_iff_ne_top.2 hS)
    have hexp : ∀ x : ι → ℚ, f x = ∑ j, x j * f (Pi.single j 1) := by
      intro x
      conv_lhs => rw [← Finset.univ_sum_single x]
      rw [map_sum]
      apply Finset.sum_congr rfl
      intro j _
      have : (Pi.single j (x j) : ι → ℚ) = x j • Pi.single j (1 : ℚ) := by
        ext k
        rw [Pi.single_apply, Pi.smul_apply, Pi.single_apply]
        split_ifs <;> simp
      rw [this, map_smul, smul_eq_mul]
    refine ⟨fun j => f (Pi.single j 1), ?_, ?_⟩
    · intro hc
      apply hf0
      apply LinearMap.ext
      intro x
      rw [hexp x, LinearMap.zero_apply]
      apply Finset.sum_eq_zero
      intro j _
      have := congrFun hc j
      simp only [Pi.zero_apply] at this
      rw [this, mul_zero]
    · intro r
      have hr : (fun j => (A r j : ℚ)) ∈ LinearMap.ker f :=
        hle (Submodule.subset_span ⟨r, rfl⟩)
      rw [LinearMap.mem_ker, hexp] at hr
      exact hr
