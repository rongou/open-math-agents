import OMAReductions.R_Erdos101_erdos_101_R3_H2_R4_H2_R1_H2_R3

/-! A fixed sample of high-degree anchors has only finitely many neighborhood patterns. -/

open EuclideanGeometry
open Finset
open scoped Classical

private lemma degree_bound {α : Type*} [DecidableEq α] (B S : Finset α) (w : α → ℕ) (u v : ℕ)
    (hs : S ⊆ B) (hsmall : ∀ x ∈ B \ S, w x ≤ u)
    (hlarge : ∀ x ∈ S, w x ≤ v) :
    ∑ x ∈ B, w x ≤ B.card * u + S.card * v := by
  classical
  rw [← Finset.sum_sdiff hs]
  gcongr
  · calc
      _ ≤ ∑ _x ∈ B \ S, u := Finset.sum_le_sum hsmall
      _ ≤ B.card * u := by simpa using Nat.mul_le_mul_right u (Finset.card_le_card Finset.sdiff_subset)
  · simpa using Finset.sum_le_sum hlarge

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R3_H2_R4_H2_R1_H2_R3.H1 := by
  classical
  intro K t
  let D := 2 * (K + 1)
  let m := D * (t + 1)
  let L := D * (m + 1) + D * (m * (2 ^ m * t)) + 1
  refine ⟨L ^ 2 + 1, ?_⟩
  intro V B hsize hB f hf hlines
  let R (a b : ℝ²) := a ≠ b ∧ line[ℝ, a, b] ∈ V.image f
  let nb (a : ℝ²) := B.filter (R a)
  let E := B.biUnion fun a => (nb a).image (Prod.mk a)
  have he : V.image f ⊆ E.image (fun p => line[ℝ, p.1, p.2]) := by
    intro M hM
    obtain ⟨a, ha, b, hb, hab, h⟩ := hlines M hM
    apply Finset.mem_image.mpr
    refine ⟨(a,b), Finset.mem_biUnion.mpr ⟨a, ha, ?_⟩, h.symm⟩
    exact Finset.mem_image_of_mem _ (Finset.mem_filter.mpr ⟨hb, hab, h ▸ hM⟩)
  have hev : V.card ≤ ∑ a ∈ B, (nb a).card := calc
    _ = (V.image f).card := (Finset.card_image_of_injOn hf).symm
    _ ≤ _ := Finset.card_le_card he
    _ ≤ E.card := Finset.card_image_le
    _ ≤ _ := (Finset.card_biUnion_le).trans (Finset.sum_le_sum fun _ _ => Finset.card_image_le)
  have hdeg (a) : (nb a).card ≤ B.card := Finset.card_filter_le ..
  have hv : V.card ≤ B.card ^ 2 := hev.trans (by
    simpa [pow_two] using Finset.sum_le_sum (s := B) (fun a _ => hdeg a))
  have hn : L < B.card := by
    by_contra! h
    have := Nat.pow_le_pow_left h 2
    omega
  let S := B.filter fun a => B.card ≤ D * (nb a).card
  have hs : m ≤ S.card := by
    by_contra! h
    have hh := degree_bound B S (fun a => D * (nb a).card) B.card (D * B.card)
      (Finset.filter_subset ..) (fun a ha => by
        have := (Finset.mem_sdiff.mp ha).2
        simp [S, (Finset.mem_sdiff.mp ha).1] at this
        omega) (fun a _ => Nat.mul_le_mul_left _ (hdeg a))
    rw [← Finset.mul_sum] at hh
    have hh' := (Nat.mul_le_mul_left D hev).trans hh
    have hmn : D * m < B.card := by simp only [L, Nat.mul_add, Nat.mul_one] at hn; omega
    have hprod := Nat.mul_lt_mul_of_pos_right hmn (show 0 < B.card by omega)
    have hup := Nat.mul_le_mul_right (D * B.card) h.le
    dsimp [D] at hh' hprod hup
    nlinarith
  obtain ⟨P, hPS, hP⟩ := Finset.exists_subset_card_eq hs
  let pat (b : ℝ²) := P.filter fun a => R a b
  let T := B.filter fun b => t ≤ (pat b).card
  have hcount : ∑ a ∈ P, (nb a).card = ∑ b ∈ B, (pat b).card := by
    simp only [nb, pat, Finset.card_filter]
    rw [Finset.sum_comm]
  have hlo : m * B.card ≤ D * ∑ b ∈ B, (pat b).card := by
    rw [← hcount, Finset.mul_sum, ← hP]
    simpa using Finset.sum_le_sum (fun a ha => (Finset.mem_filter.mp (hPS ha)).2)
  have hT : 2 ^ m * t < T.card := by
    by_contra! h
    have hh := degree_bound B T (fun b => (pat b).card) t m (Finset.filter_subset ..)
      (fun b hb => by
        have := (Finset.mem_sdiff.mp hb).2
        simp [T, (Finset.mem_sdiff.mp hb).1] at this
        omega) (fun b _ => hP ▸ Finset.card_filter_le ..)
    have hh' := hlo.trans (Nat.mul_le_mul_left D hh)
    have hu := Nat.mul_le_mul_right m h
    have hbig : D * (m * (2 ^ m * t)) < B.card := by dsimp [L] at hn; omega
    have hu' := Nat.mul_le_mul_left D hu
    dsimp [m] at hh'
    dsimp [m] at hu' hbig
    have hd : 1 ≤ D := by dsimp [D]; omega
    have := Nat.mul_le_mul_right B.card hd
    nlinarith
  have hmap : ∀ b ∈ T, pat b ∈ P.powerset := fun b _ =>
    Finset.mem_powerset.mpr (Finset.filter_subset ..)
  have hsum := Finset.card_eq_sum_card_fiberwise hmap
  obtain ⟨A, hA, hC⟩ : ∃ A ∈ P.powerset, t < (T.filter fun b => pat b = A).card := by
    by_contra! h
    have hh := Finset.sum_le_sum h
    simp [← hsum, hP] at hh
    omega
  let C := T.filter fun b => pat b = A
  obtain ⟨b, hb⟩ := Finset.card_pos.mp (Nat.zero_lt_of_lt hC)
  have edge {a b} (ha : a ∈ A) (hb : b ∈ C) : R a b := by
    rw [← (Finset.mem_filter.mp hb).2] at ha
    exact (Finset.mem_filter.mp ha).2
  refine ⟨A, (Finset.mem_powerset.mp hA).trans (hPS.trans (Finset.filter_subset ..)),
    C, (Finset.filter_subset ..).trans (Finset.filter_subset ..),
    Finset.disjoint_left.mpr (fun _ ha hb => (edge ha hb).1 rfl), ?_, hC.le,
    fun _ ha _ hc => (edge ha hc).2⟩
  rw [← (Finset.mem_filter.mp hb).2]
  exact (Finset.mem_filter.mp (Finset.mem_filter.mp hb).1).2
