import OMAReductions.R_Erdos396_erdos_396_R6_H2_R3_H1_R1_H1_R2

open Finset

private lemma hit_progression {M a T n : ℕ} (ha : 0 < a) (haM : a ≤ M)
    (hn : n < T) (hc : n.Coprime M) :
    ∃ d t : ℕ, 0 < d ∧ d ≤ M ∧ t < T ∧ M * (t + 1) - a = d * n := by
  have hM : 0 < M := ha.trans_le haM
  letI : NeZero M := ⟨by omega⟩
  let r : ZMod M := -(a : ZMod M) * (n : ZMod M)⁻¹ - 1
  let d := r.val + 1
  have hd : 0 < d := Nat.succ_pos _
  have hdM : d ≤ M := r.val_lt
  have hdiv : M ∣ d * n + a := by
    apply (ZMod.natCast_eq_zero_iff _ _).mp
    simp only [d, Nat.cast_add, Nat.cast_mul, Nat.cast_one, ZMod.natCast_zmod_val,
      r, sub_add_cancel]
    rw [mul_assoc, mul_comm (n : ZMod M)⁻¹, ZMod.coe_mul_inv_eq_one _ hc, mul_one, neg_add_cancel]
  obtain ⟨q, hq⟩ := hdiv
  have hqpos : 0 < q := by
    by_contra! hz
    simp [Nat.eq_zero_of_le_zero hz] at hq
    omega
  have hbound : M * q ≤ M * T := calc
    M * q = d * n + a := hq.symm
    _ ≤ M * n + M := Nat.add_le_add (Nat.mul_le_mul_right _ hdM) haM
    _ = M * (n + 1) := by rw [Nat.mul_succ]
    _ ≤ M * T := Nat.mul_le_mul_left _ hn
  have hqT := Nat.le_of_mul_le_mul_left hbound hM
  refine ⟨d, q - 1, hd, hdM, by omega, ?_⟩
  rw [show q - 1 + 1 = q by omega, ← hq]
  omega

theorem OMA.solution : OMA.R_Erdos396_erdos_396_R6_H2_R3_H1_R1_H1_R2.H2 := by
  classical
  intro M a T ha haM S hS hc
  let G := (range T).filter fun t =>
    ∃ n ∈ S, ∃ d : ℕ, 0 < d ∧ d ≤ M ∧ M * (t + 1) - a = d * n
  let P := range M ×ˢ G
  let recover := fun p : ℕ × ℕ => (M * (p.2 + 1) - a) / (p.1 + 1)
  have hcover : S ⊆ P.image recover := by
    intro n hn
    obtain ⟨d, t, hd, hdM, ht, he⟩ :=
      hit_progression ha haM (mem_range.mp (hS hn)) (hc n hn)
    have htG : t ∈ G := mem_filter.mpr ⟨mem_range.mpr ht, n, hn, d, hd, hdM, he⟩
    refine mem_image.mpr ⟨(d - 1, t), mem_product.mpr ⟨mem_range.mpr (by omega), htG⟩, ?_⟩
    change (M * (t + 1) - a) / (d - 1 + 1) = n
    rw [he, show d - 1 + 1 = d by omega, Nat.mul_div_cancel_left _ hd]
  calc
    S.card ≤ (P.image recover).card := card_le_card hcover
    _ ≤ P.card := card_image_le
    _ = M * G.card := by simp [P]
