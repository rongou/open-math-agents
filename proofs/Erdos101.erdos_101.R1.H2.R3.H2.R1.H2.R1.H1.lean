import OMAReductions.R_Erdos101_erdos_101_R1_H2_R3_H2_R1_H2_R1
import Mathlib

open EuclideanGeometry Finset
open scoped Classical

private lemma horizontal_line_eq {p q : ℝ²} (hpq : p ≠ q) (h1 : p 1 = q 1) :
    (line[ℝ, p, q] : Set ℝ²) = {z : ℝ² | z 1 = p 1} := by
  have h0 : p 0 ≠ q 0 := fun he => hpq (by ext i; fin_cases i <;> assumption)
  ext z
  constructor
  · intro hz
    have hmem := AffineSubspace.vsub_mem_direction hz (left_mem_affineSpan_pair ℝ p q)
    rw [direction_affineSpan ℝ ({p, q} : Set ℝ²), vectorSpan_pair ℝ p q] at hmem
    obtain ⟨t, ht⟩ := Submodule.mem_span_singleton.mp hmem
    have hzp : z = t • (p -ᵥ q) +ᵥ p := by rw [ht, vsub_vadd]
    simp [hzp, h1]
  · intro hz
    change z 1 = p 1 at hz
    let t : ℝ := (z 0 - p 0) / (q 0 - p 0)
    have hline : t • (q -ᵥ p) +ᵥ p = z := by
      ext i
      fin_cases i
      · simp only [vadd_eq_add, vsub_eq_sub, PiLp.add_apply, PiLp.smul_apply,
          smul_eq_mul, PiLp.sub_apply]
        dsimp [t]
        field_simp [sub_ne_zero.mpr h0.symm]
        ring
      · simp [h1, hz]
    rw [← hline]
    exact AffineSubspace.smul_vsub_vadd_mem line[ℝ, p, q] t
      (right_mem_affineSpan_pair ℝ p q) (left_mem_affineSpan_pair ℝ p q)
      (left_mem_affineSpan_pair ℝ p q)

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R1_H2_R3_H2_R1_H2_R1.H1 := by
  intro S A hA
  let H := A.filter (fun L => ∃ p ∈ S, ∃ q ∈ S, p ∈ L ∧ q ∈ L ∧ p ≠ q ∧ p 1 = q 1)
  let pts (L : AffineSubspace ℝ ℝ²) := S.filter (fun p => p ∈ L)
  have hfour : ∀ L ∈ A, (pts L).card = 4 := fun L hL => by
    simpa [pts, ← Set.ncard_coe_finset, Finset.coe_filter, Set.inter_def, and_comm] using (hA L hL).2
  have hfiber : ∀ L ∈ H, ∃ y : ℝ, (L : Set ℝ²) = {z : ℝ² | z 1 = y} := by
    intro L hL
    obtain ⟨hLA, p, _, q, _, hp, hq, hpq, hp1⟩ := Finset.mem_filter.mp hL
    obtain ⟨⟨a, _, b, _, _, rfl⟩, _⟩ := hA L hLA
    exact ⟨p 1, (affineSpan_pair_eq_of_mem_of_mem_of_ne hp hq hpq) ▸ horizontal_line_eq hpq hp1⟩
  have hdisj : (H : Set (AffineSubspace ℝ ℝ²)).PairwiseDisjoint pts := by
    intro L hL M hM hne
    apply Finset.disjoint_left.mpr
    intro z hzL hzM
    obtain ⟨x, hx⟩ := hfiber L hL
    obtain ⟨y, hy⟩ := hfiber M hM
    have hzx : z 1 = x := by
      have : z ∈ (L : Set ℝ²) := (Finset.mem_filter.mp hzL).2
      rwa [hx] at this
    have hzy : z 1 = y := by
      have : z ∈ (M : Set ℝ²) := (Finset.mem_filter.mp hzM).2
      rwa [hy] at this
    exact hne (SetLike.coe_injective (hx.trans ((hzx.symm.trans hzy) ▸ hy.symm)))
  calc
    4 * H.card = ∑ _L ∈ H, 4 := by simp [Nat.mul_comm]
    _ = ∑ L ∈ H, (pts L).card := Finset.sum_congr rfl fun L hL =>
          (hfour L (Finset.mem_filter.mp hL).1).symm
    _ = (H.biUnion pts).card := (Finset.card_biUnion hdisj).symm
    _ ≤ S.card := Finset.card_le_card fun z hz => by
          obtain ⟨L, _, hzL⟩ := Finset.mem_biUnion.mp hz
          exact (Finset.mem_filter.mp hzL).1
