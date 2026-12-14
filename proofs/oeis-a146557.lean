import OMAStatements.S_oeis_a146557

open Finset OMA.S_oeis_a146557

private def shift {n : ℕ} (t : Point n) (s : {s : Finset (Point n) // valid s}) :
    {s : Finset (Point n) // valid s} := by
  refine ⟨s.1.image (t + ·), ?_⟩
  refine ⟨(card_image_of_injective _ (add_right_injective t)).trans s.2.1, ?_, ?_⟩ <;>
    simp only [mem_image]
  · rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩ hne
    simpa using s.2.2.1 x hx y hy (fun eq => hne (congrArg (t + ·) eq))
  · rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩ _ ⟨z, hz, rfl⟩
    simpa using s.2.2.2 x hx y hy z hz

theorem OMA.solution : type_of% @OMA.S_oeis_a146557.main := by
  intro n hn hthree
  have : NeZero n := ⟨hn.ne'⟩
  obtain ⟨u, hu⟩ := (ZMod.isUnit_iff_coprime 3 n).2 ((Nat.Prime.coprime_iff_not_dvd Nat.prime_three).2 hthree)
  let S := {s : Finset (Point n) // valid s}
  let center (s : S) : Point n := (↑u⁻¹ : ZMod n) • ∑ x ∈ s.1, x
  have move (s : S) (t : Point n) : center (shift t s) = t + center s := by
    change (↑u⁻¹ : ZMod n) • ∑ x ∈ s.1.image (t + ·), x = _
    rw [sum_image (add_right_injective t).injOn, sum_add_distrib, sum_const, s.2.1, smul_add]
    congr 1
    rw [← Nat.cast_smul_eq_nsmul (ZMod n), ← hu, smul_smul, ← Units.val_mul, inv_mul_cancel, Units.val_one, one_smul]
  have cancel (s : S) (t : Point n) : shift t (shift (-t) s) = s := by
    apply Subtype.ext
    change (s.1.image (-t + ·)).image (t + ·) = s.1
    simp only [image_image, Function.comp_def, ← add_assoc, add_neg_cancel, zero_add]
    exact image_id
  let C := {s : S // center s = 0}
  let e : S ≃ Point n × C :=
    ⟨fun s => (center s, ⟨shift (-center s) s, by simp [move]⟩),
     fun p => shift p.1 p.2.1, fun s => cancel s _, fun p => by
       rcases p with ⟨t, s, hs⟩
       have h := move s t
       rw [hs, add_zero] at h
       exact Prod.ext h (Subtype.ext (by dsimp; rw [h]; simpa using cancel s (-t)))⟩
  unfold a
  rw [Nat.card_congr e, Nat.card_prod, Nat.card_prod, Nat.card_zmod, ← sq]
  exact dvd_mul_right _ _
