import OMAReductions.R_Erdos142_erdos_142_variants_lower_R60_H2_R1_H2_R2
import Mathlib.NumberTheory.Harmonic.Bounds

open Erdos142 Real Filter Finset
open scoped BigOperators

private lemma block_bound (k L N : ℕ) (hL : 0 < L) (A : Finset ℕ)
    (ha : A ⊆ Icc 1 N) (hf : (A : Set ℕ).IsAPOfLengthFree k) :
    A.card * L ≤ (N + L) * r k L := by
  classical
  let B (j : ℕ) := (Icc 1 L).filter fun x => j * L + x ∈ A
  have bound (j : ℕ) : (B j).card ≤ r k L := by
    apply le_csSup (s := {card S | (S : Finset ℕ) (_ : S ⊆ Icc 1 L)
      (_ : (S : Set ℕ).IsAPOfLengthFree k)})
    · refine ⟨(Icc 1 L).card, ?_⟩
      rintro _ ⟨S, hs, _, rfl⟩
      exact card_le_card hs
    · refine ⟨B j, filter_subset .., ?_, rfl⟩
      intro t ht hp
      let f := fun x : ℕ => j * L + x
      apply hf (f '' t)
      · rintro _ ⟨x, hx, rfl⟩
        exact (mem_filter.mp (ht hx)).2
      · obtain ⟨a,d,hc,he⟩ := hp
        refine ⟨j * L + a, d, (ENat.card_image_of_injective f t (by intro x y h; exact Nat.add_left_cancel h)).trans hc, ?_⟩
        rw [he]
        ext x
        constructor
        · rintro ⟨_, ⟨n, hn, rfl⟩, rfl⟩
          exact ⟨n, hn, by simp [f, add_assoc]⟩
        · rintro ⟨n, hn, rfl⟩
          exact ⟨_, ⟨n, hn, rfl⟩, by simp [f, add_assoc]⟩
  let C (j : ℕ) := (B j).image (fun x => j * L + x)
  have cover : A ⊆ (range (N / L + 1)).biUnion C := by
    intro x hx
    obtain ⟨hx1,hxN⟩ := mem_Icc.mp (ha hx)
    let j := (x-1)/L
    let b := (x-1)%L+1
    have hb := Nat.mod_lt (x-1) hL
    have he := Nat.mod_add_div (x-1) L
    have eq : j*L+b = x := by dsimp [j,b]; rw [Nat.mul_comm]; omega
    refine mem_biUnion.mpr ⟨j, mem_range.mpr (Nat.lt_succ_of_le (Nat.div_le_div_right (by omega))), ?_⟩
    exact mem_image.mpr ⟨b, mem_filter.mpr ⟨mem_Icc.mpr ⟨by omega, by dsimp [b]; omega⟩, eq ▸ hx⟩, eq⟩
  have total : A.card ≤ (N/L+1) * r k L := calc
    _ ≤ _ := card_le_card cover
    _ ≤ _ := card_biUnion_le
    _ ≤ ∑ _j ∈ range (N/L+1), r k L := sum_le_sum fun j _ => card_image_le.trans (bound j)
    _ = _ := by simp
  calc
    _ ≤ ((N/L+1)*r k L)*L := Nat.mul_le_mul_right _ total
    _ = (N/L*L+L)*r k L := by ring
    _ ≤ _ := Nat.mul_le_mul_right _ (Nat.add_le_add_right (Nat.div_mul_le_self N L) L)

private lemma tail_bound (N : ℕ) (hN : 1 ≤ N) :
    log (N : ℝ)/2 - 1 ≤ ∑ L ∈ Icc (N.sqrt+1) N, (L : ℝ)⁻¹ := by
  let m := N.sqrt
  have hm : 0 < m := Nat.sqrt_pos.mpr hN
  have hsq : (m : ℝ)^2 ≤ N := by exact_mod_cast Nat.sqrt_le' N
  have hlog := Real.log_le_log (by positivity : 0 < (m : ℝ)^2) hsq
  rw [Real.log_pow] at hlog
  norm_num at hlog
  have hlow := (Real.log_le_log (by exact_mod_cast hN : (0:ℝ) < N)
    (by exact_mod_cast Nat.le_succ N)).trans (log_add_one_le_harmonic N)
  have hup := harmonic_le_one_add_log m
  simp only [harmonic_eq_sum_Icc, Rat.cast_sum, Rat.cast_inv, Rat.cast_natCast] at hlow hup
  have union : Icc 1 N = Icc 1 m ∪ Icc (m+1) N := by
    ext x
    simp only [mem_union, mem_Icc]
    have := Nat.sqrt_le_self N
    dsimp [m]
    omega
  rw [union, sum_union (by apply disjoint_left.mpr; intro x hx hy; simp only [mem_Icc] at hx hy; omega)] at hlow
  change _ ≤ ∑ L ∈ Icc (m+1) N, (L : ℝ)⁻¹
  linarith

theorem OMA.solution : OMA.R_Erdos142_erdos_142_variants_lower_R60_H2_R1_H2_R2.H2 := by
  intro k _
  have hlarge := (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually_ge_atTop 8
  filter_upwards [hlarge, eventually_ge_atTop (1 : ℕ)] with N hlog hN
  change 8 ≤ log (N : ℝ) at hlog
  intro A ha hf
  let S := Icc (N.sqrt+1) N
  have hn : (0:ℝ) < N := by exact_mod_cast hN
  have term (L : ℕ) (h : L ∈ S) :
      A.card * ((L : ℝ)⁻¹ - (N : ℝ)⁻¹) ≤ N * ((r k L : ℝ) / (L : ℝ)^2) := by
    obtain ⟨hl, hle⟩ := mem_Icc.mp h
    have hl' : 0 < L := by omega
    have hp : (0:ℝ) < L := by exact_mod_cast hl'
    have base : (A.card : ℝ)*L ≤ (N+L : ℝ)*r k L := by exact_mod_cast block_bound k L N hl' A ha hf
    have diff : 0 ≤ (N:ℝ)-L := by apply sub_nonneg.mpr; exact_mod_cast hle
    field_simp
    nlinarith [mul_nonneg (sub_nonneg.mpr base) diff, mul_nonneg (sq_nonneg (L:ℝ)) (Nat.cast_nonneg (r k L) : (0:ℝ) ≤ _)]
  have sum := sum_le_sum term
  rw [← mul_sum, ← mul_sum, sum_sub_distrib] at sum
  have hc : S.card ≤ N := by simp [S, Nat.card_Icc]
  have err : (∑ _L ∈ S, (N:ℝ)⁻¹) ≤ 1 := by
    simp only [sum_const, nsmul_eq_mul, ← div_eq_mul_inv]
    exact (div_le_one hn).mpr (by exact_mod_cast hc)
  have lower := tail_bound N hN
  change _ ≤ ∑ L ∈ S, (L:ℝ)⁻¹ at lower
  have w : log (N:ℝ) ≤ 4 * ((∑ L ∈ S, (L:ℝ)⁻¹) - ∑ _L ∈ S, (N:ℝ)⁻¹) := by linarith
  nlinarith only [mul_le_mul_of_nonneg_left w (Nat.cast_nonneg A.card : (0:ℝ) ≤ _), sum]
