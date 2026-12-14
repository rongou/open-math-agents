import OMAReductions.R_Erdos142_erdos_142_variants_lower_R1_H2_R1_H1_R4_H2_R3_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1
import Mathlib

/-! The additional grid coordinate indexes the independent shifts. -/

open scoped BigOperators Topology

namespace Erdos142RectangularGrid

open Filter Real

/-- Split off the shift coordinate and rescale each of the other coordinates by a unit. -/
private theorem expect_grid {N : ℕ} [NeZero N] (l q r : ℕ) (F : ZMod N → ℝ)
    (c : Fin l → (ZMod N)ˣ) (e : (Fin l → Fin q) → Bool) :
    let d : Fin (l + 1) → ℕ := Fin.cons r fun _ => q
    (𝔼 z : (i : Fin (l + 1)) → Fin (d i) → ZMod N,
      ∏ b : (i : Fin (l + 1)) → Fin (d i),
        if e (Fin.tail b) then F (∑ i, z i (b i)) else 1) =
    (𝔼 z : Fin l → Fin q → ZMod N, 𝔼 u : Fin r → ZMod N,
      ∏ t : Fin r, ∏ b : Fin l → Fin q,
        if e b then F (u t + ∑ i, (c i : ZMod N) * z i (b i)) else 1) := by
  classical
  intro d
  let points : Fin r × (Fin l → Fin q) ≃ ((i : Fin (l + 1)) → Fin (d i)) :=
    Fin.consEquiv (fun i => Fin (d i))
  let scale : Equiv.Perm (Fin l → Fin q → ZMod N) :=
    Equiv.piCongrRight fun i => Equiv.piCongrRight fun _ => (c i).mulLeft
  let samples : (Fin l → Fin q → ZMod N) × (Fin r → ZMod N) ≃
      ((i : Fin (l + 1)) → Fin (d i) → ZMod N) :=
    (Equiv.prodComm _ _).trans
      ((Equiv.prodCongr (Equiv.refl _) scale).trans
        (Fin.consEquiv (fun i => Fin (d i) → ZMod N)))
  rw [← Finset.expect_product', Finset.univ_product_univ]
  symm
  apply Fintype.expect_equiv samples
  rintro ⟨z, u⟩
  rw [← Fintype.prod_prod_type']
  apply Fintype.prod_equiv points
  rintro ⟨t, b⟩
  rw [Fin.sum_univ_succ]
  rfl

private theorem expect_one_shift {G : Type*} [Fintype G] (f : G → ℝ) :
    (𝔼 u : Fin 1 → G, f (u 0)) = 𝔼 u : G, f u := by
  refine Fintype.expect_equiv (Equiv.funUnique (Fin 1) G) _ _ ?_
  intro u
  rfl

private theorem expect_two_shifts {G : Type*} [Fintype G] (f : G → G → ℝ) :
    (𝔼 u : Fin 2 → G, f (u 0) (u 1)) = 𝔼 u : G, 𝔼 w : G, f u w := by
  calc
    _ = 𝔼 uw : G × G, f uw.1 uw.2 :=
      Fintype.expect_equiv (finTwoArrowEquiv G) _ _ (fun _ => rfl)
    _ = _ := by rw [← Finset.univ_product_univ, Finset.expect_product']

private theorem parameters (k : ℕ) {δ : ℝ} (hδ : 0 < δ) :
    ∃ (ε : ℝ) (L : ℕ), 0 < ε ∧ ε < 1 ∧ 2 ≤ L ∧
      ∀ m : ℕ, 0 < m → ((1 + ε)^k)^m + exp (-(L : ℝ)) ≤ (1 + δ)^m := by
  have hc : ContinuousAt (fun x : ℝ => (1 + x)^k) 0 :=
    (continuous_const.add continuous_id).pow k |>.continuousAt
  obtain ⟨ρ, hρ, hnear⟩ := Metric.continuousAt_iff.mp hc (δ / 2) (by positivity)
  let ε := min ρ 1 / 2
  have hε : 0 < ε := div_pos (lt_min hρ zero_lt_one) (by norm_num)
  have heρ : ε < ρ := by
    have := min_le_left ρ (1 : ℝ)
    dsimp [ε]
    linarith
  have he1 : ε < 1 := by
    have := min_le_right ρ (1 : ℝ)
    dsimp [ε]
    linarith
  have hclose := hnear (x := ε) (by simpa [Real.dist_eq, abs_of_pos hε] using heρ)
  have hbase : (1 + ε)^k ≤ 1 + δ / 2 := by
    simp only [Real.dist_eq, add_zero, one_pow] at hclose
    linarith [(abs_lt.mp hclose).2]
  have hlim : Tendsto (fun n : ℕ => exp (-(n : ℝ))) atTop (𝓝 0) :=
    tendsto_exp_neg_atTop_nhds_zero.comp tendsto_natCast_atTop_atTop
  obtain ⟨L, hL, herr⟩ :=
    ((eventually_ge_atTop (2 : ℕ)).and (hlim.eventually (gt_mem_nhds (half_pos hδ)))).exists
  refine ⟨ε, L, hε, he1, hL, ?_⟩
  intro m hm
  obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hm)
  have hpow : (1 + δ / 2)^n ≤ (1 + δ)^n :=
    pow_le_pow_left₀ (by positivity) (by linarith) _
  have hone : 1 ≤ (1 + δ)^n := one_le_pow₀ (by linarith)
  calc
    _ ≤ (1 + δ / 2)^(n + 1) + δ / 2 :=
      add_le_add (pow_le_pow_left₀ (by positivity) hbase _) herr.le
    _ ≤ (1 + δ)^n * (1 + δ / 2) + (1 + δ)^n * (δ / 2) := by
      rw [pow_succ]
      exact add_le_add (mul_le_mul_of_nonneg_right hpow (by positivity))
        (le_mul_of_one_le_left (by positivity) hone)
    _ = _ := by rw [pow_succ]; ring

end Erdos142RectangularGrid

open Erdos142RectangularGrid in
theorem OMA.solution :
    OMA.R_Erdos142_erdos_142_variants_lower_R1_H2_R1_H1_R4_H2_R3_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.H1 := by
  classical
  intro k hk δ hδ
  obtain ⟨ε, L, he, he1, hL, hbound⟩ := parameters k hδ
  refine ⟨ε, L, he, he1, hL, ?_⟩
  intro p B hp hB N inst F grids l hl q hq hqBp v a hv
  obtain ⟨c, hc⟩ := Classical.axiomOfChoice hv
  have hBp : (2 : ℝ) ≤ B * p := by
    calc
      2 ≤ p := hp
      _ ≤ B * p := le_mul_of_one_le_left (by linarith) hB
  have hgrid (r : ℕ) (hr : 1 ≤ r) (hr2 : r ≤ 2) (e : (Fin l → Fin q) → Bool) :
      (𝔼 z : Fin l → Fin q → ZMod N, 𝔼 u : Fin r → ZMod N,
        ∏ t : Fin r, ∏ b : Fin l → Fin q,
          if e b then F (u t + ∑ i, (a - v i) * z i (b i)) else 1) ≤
        (1 + δ)^(r * q^l) := by
    let d : Fin (l + 1) → ℕ := Fin.cons r fun _ => q
    have hd (i : Fin (l + 1)) : 1 ≤ d i ∧ (d i : ℝ) ≤ B * p := by
      cases i using Fin.cases with
      | zero => simpa [d] using ⟨hr, (by exact_mod_cast hr2 : (r : ℝ) ≤ 2).trans hBp⟩
      | succ i => simpa [d] using And.intro hq hqBp
    have hcard : (∏ i, d i) = r * q^l := by
      rw [Fin.prod_univ_succ]
      simp [d, Finset.prod_const]
    have h := grids (l + 1) (by omega) (by omega) d hd (fun b => e (Fin.tail b))
    rw [expect_grid l q r F c e, hcard] at h
    simp only [hc] at h
    exact h.trans (hbound _ (by positivity))
  dsimp only
  constructor
  · have h := hgrid 1 le_rfl (by decide) (fun _ => true)
    simp only [Fin.prod_univ_one, if_true, one_mul] at h
    refine le_trans (le_of_eq ?_) h
    apply Finset.expect_congr rfl
    intro z _
    exact (expect_one_shift (fun u => ∏ b : Fin l → Fin q,
      F (u + ∑ i, (a - v i) * z i (b i)))).symm
  · intro e
    have h := hgrid 2 (by decide) le_rfl e
    simp only [Fin.prod_univ_two, ← Finset.prod_mul_distrib, ← ite_mul_one] at h
    refine le_trans (le_of_eq ?_) h
    apply Finset.expect_congr rfl
    intro z _
    exact (expect_two_shifts (fun u w => ∏ b : Fin l → Fin q,
      if e b then F (u + ∑ i, (a - v i) * z i (b i)) *
        F (w + ∑ i, (a - v i) * z i (b i)) else 1)).symm
