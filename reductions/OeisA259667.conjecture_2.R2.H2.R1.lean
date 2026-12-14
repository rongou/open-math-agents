import OMAReductions.R_OeisA259667_conjecture_2_R2

namespace OMA.R_OeisA259667_conjecture_2_R2_H2_R1

open Finset

private theorem support (w x : ℕ) (hx : x < 3^w) (hd : 2 ∉ Nat.digits 3 x) :
    ∃ S ⊆ range w, (∑ i ∈ S, (3:ℕ)^i) = x := by
  induction w generalizing x with
  | zero =>
    rw [pow_zero] at hx
    exact ⟨∅, empty_subset _, by simp [show x = 0 by omega]⟩
  | succ w ih =>
    rcases Nat.eq_zero_or_pos x with rfl | pos
    · exact ⟨∅, empty_subset _, by simp⟩
    rw [Nat.digits_def' (by norm_num) pos, List.mem_cons, not_or] at hd
    have hdiv : x/3 < 3^w := by
      rw [Nat.div_lt_iff_lt_mul (by decide : 0 < 3)]
      simpa only [pow_succ] using hx
    obtain ⟨S, hs, hsum⟩ := ih (x/3) hdiv hd.2
    let U := S.image Nat.succ
    have hu : U ⊆ range (w+1) := by
      intro i hi
      obtain ⟨j, hj, rfl⟩ := mem_image.mp hi
      exact mem_range.mpr (Nat.succ_lt_succ (mem_range.mp (hs hj)))
    have he : (∑ i ∈ U, (3:ℕ)^i) = x / 3 * 3 := by
      unfold U
      rw [sum_image (fun _ _ _ _ h => Nat.succ.inj h)]
      simp only [pow_succ, ← sum_mul, hsum]
    have hmod := hd.1
    rcases (show x % 3 = 0 ∨ x % 3 = 1 by omega) with h | h
    · exact ⟨U, hu, by omega⟩
    · have hz : 0 ∉ U := by simp [U]
      refine ⟨insert 0 U, insert_subset (mem_range.mpr (by omega)) hu, ?_⟩
      rw [sum_insert hz, pow_zero, he]
      omega

/-- Sparse ones. Exclude all short subset sums from the required residue. -/
def H1 : Prop :=
  ∀ j : ℕ, 3^8 ≤ j →
    let d := Nat.log 9 j + 4
    2 ∉ Nat.digits 3 (4 ^ (j % 3 ^ d) % 3 ^ (d + 1)) →
    let cut := Nat.log 3 (4 ^ j) - d
    2 ∉ Nat.digits 3 (4 ^ j / 3 ^ cut) →
    let w := cut - (d+1)
    let ends := (4^j % 3^cut) % 3^(d+1) + 3^cut * (4^j / 3^cut)
    ∀ S ⊆ range w, 2*S.card ≤ w →
      ¬ 4^j ∣ ends + 3^(d+1) * ∑ i ∈ S, 3^i

/-- Sparse zeroes. Start with all positions and delete the indicated subset. -/
def H2 : Prop :=
  ∀ j : ℕ, 3^8 ≤ j →
    let d := Nat.log 9 j + 4
    2 ∉ Nat.digits 3 (4 ^ (j % 3 ^ d) % 3 ^ (d + 1)) →
    let cut := Nat.log 3 (4 ^ j) - d
    2 ∉ Nat.digits 3 (4 ^ j / 3 ^ cut) →
    let w := cut - (d+1)
    let ends := (4^j % 3^cut) % 3^(d+1) + 3^cut * (4^j / 3^cut)
    ∀ S ⊆ range w, 2*S.card ≤ w →
      ¬ 4^j ∣ ends + 3^(d+1) * ∑ i ∈ range w \ S, 3^i

theorem main : H1 → H2 → OMA.R_OeisA259667_conjecture_2_R2.H2 := by
  intro ones zeros j hj d hlo cut hhi
  by_contra hno
  let w := cut - (d+1)
  let R := 4^j % 3^cut
  let x := R / 3^(d+1)
  have hx : x < 3^w := by
    apply (Nat.div_lt_iff_lt_mul (by positivity : 0 < 3^(d+1))).2
    rw [← pow_add]
    exact (Nat.mod_lt _ (by positivity : 0 < 3^cut)).trans_le
      (Nat.pow_le_pow_right (by decide) (by unfold w; omega))
  obtain ⟨S, hs, hsum⟩ := support w x hx hno
  let ends := R % 3^(d+1) + 3^cut * (4^j / 3^cut)
  have hit : 4^j ∣ ends + 3^(d+1) * ∑ i ∈ S, 3^i := by
    rw [hsum]
    unfold ends x
    rw [add_right_comm, Nat.mod_add_div]
    unfold R
    simpa only [Nat.mod_add_div] using dvd_refl (4^j : ℕ)
  by_cases h : 2*S.card ≤ w
  · exact ones j hj hlo hhi S hs h hit
  · let T := range w \ S
    have ht : T ⊆ range w := sdiff_subset
    have ht' : 2*T.card ≤ w := by
      unfold T
      rw [card_sdiff_of_subset hs, card_range]
      omega
    have back : range w \ T = S := by
      ext i
      simp only [T, mem_sdiff]
      exact ⟨fun h => by tauto, fun hi => ⟨hs hi, fun hh => hh.2 hi⟩⟩
    apply zeros j hj hlo hhi T ht ht'
    change 4^j ∣ ends + 3^(d+1) * ∑ i ∈ range w \ T, 3^i
    rwa [back]

end OMA.R_OeisA259667_conjecture_2_R2_H2_R1
