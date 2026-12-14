import OMAReductions.R_Erdos142_erdos_142_variants_lower_R1_H2_R22_H1_R2

/-! Count shift tuples missing a point and sum over the interval. -/
open Filter Finset

private lemma small_miss {L m r : ℕ} (hL : 0 < L) (hm : m ≤ 2*L)
    (hr : 2*(L : ℝ)*Real.log L < r*(m : ℝ)) :
    L * (2*L-m)^r < (2*L)^r := by
  have h : (0 : ℝ) < 2*L := by positivity
  let p := (m : ℝ)/(2*L)
  have hp : 0 ≤ 1-p := by
    dsimp [p]
    have hh : (m : ℝ) ≤ 2*L := by exact_mod_cast hm
    linarith [ (div_le_one h).2 hh ]
  have he : (1-p)^r ≤ Real.exp (-(p*(r : ℝ))) := by
    rw [show -(p*(r : ℝ)) = (r : ℝ)*(-p) by ring, Real.exp_nat_mul]
    exact pow_le_pow_left₀ hp (Real.one_sub_le_exp_neg _) _
  have hh : Real.log L < p*r := by
    dsimp [p]
    rw [div_mul_eq_mul_div, lt_div_iff₀ h]
    linarith
  have hlt : (L : ℝ)*(1-p)^r < 1 := calc
    _ ≤ (L : ℝ)*Real.exp (-(p*r)) := by gcongr
    _ < (L : ℝ)*Real.exp (-Real.log L) := by gcongr
    _ = 1 := by rw [Real.exp_neg, Real.exp_log (by exact_mod_cast hL)]; field_simp
  have heq : 1-p = ((2:ℝ)*L-m)/(2*L) := by dsimp [p]; field_simp
  rw [heq, div_pow, ← mul_div_assoc, div_lt_iff₀ (pow_pos h _), one_mul] at hlt
  exact_mod_cast (show (L : ℝ)*(↑(2*L-m) : ℝ)^r < ((2:ℝ)*L)^r by
    rw [Nat.cast_sub hm]; push_cast; exact hlt)

theorem OMA.solution : OMA.R_Erdos142_erdos_142_variants_lower_R1_H2_R22_H1_R2.H1 := by
  classical
  have hlogs := (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually_ge_atTop 4
  filter_upwards [hlogs, eventually_ge_atTop 1] with L hl hL
  change 4 ≤ Real.log L at hl
  intro t T hT hd
  let a := Real.log L
  change (L : ℝ) < a^2*T.card at hd
  have ha : 4 ≤ a := hl
  let r := ⌈3*a^3⌉₊
  have hr : 3*a^3 ≤ (r : ℝ) := Nat.le_ceil _
  refine ⟨r, ?_⟩
  have hbound : (r : ℝ) ≤ a^4 := by
    have hc := Nat.ceil_lt_add_one (show 0 ≤ 3*a^3 by positivity)
    change (r : ℝ) < _ at hc
    nlinarith [mul_nonneg (sub_nonneg.mpr ha) (show 0 ≤ a^3 by positivity),
      show 1 ≤ a^3 by exact one_le_pow₀ (by linarith) ]
  have hm : T.card ≤ L := by simpa using card_le_card hT
  have hcount := small_miss (L := L) (m := T.card) (r := r) (by omega) (by omega) (by
    change 2*(L : ℝ)*a < r*(T.card : ℝ)
    nlinarith [mul_lt_mul_of_pos_right hd (show 0 < 2*a by linarith),
      mul_le_mul_of_nonneg_right hr (Nat.cast_nonneg T.card),
      mul_nonneg (show 0 ≤ a^3 by positivity) (Nat.cast_nonneg T.card)])
  let S := range (2*L)
  let X := Icc 1 L
  let G (x : ℕ) := T.image (fun y => y+L-(t+x))
  have bounds {y} (hy : y ∈ T) := mem_Ioc.mp (hT hy)
  have good {x} (hx : x ∈ X) : G x ⊆ S := by
    obtain ⟨hx₁,hx₂⟩ := mem_Icc.mp hx
    intro s hs
    obtain ⟨y,hy,rfl⟩ := mem_image.mp hs
    have := bounds hy
    apply mem_range.mpr
    omega
  have size {x} (hx : x ∈ X) : (G x).card = T.card := by
    apply card_image_of_injOn
    intro y hy z hz he
    have := bounds hy
    have := bounds hz
    have := mem_Icc.mp hx
    change y+L-(t+x) = z+L-(t+x) at he
    omega
  let bad (x : ℕ) := Fintype.piFinset (fun _ : Fin r => S \ G x)
  have hb {x} (hx : x ∈ X) : (bad x).card = (2*L-T.card)^r := by
    simp [bad, card_sdiff_of_subset (good hx), size hx, S]
  let allChoices := Fintype.piFinset (fun _ : Fin r => S)
  have hn : ¬ allChoices ⊆ X.biUnion bad := by
    intro hs
    have hc := (card_le_card hs).trans (card_biUnion_le)
    rw [sum_congr rfl (fun x hx => hb hx)] at hc
    simp [allChoices, S, X, Nat.card_Icc] at hc
    omega
  obtain ⟨s, hs, hout⟩ := Set.not_subset.mp hn
  refine ⟨s, hbound, ?_⟩
  intro x hx
  have hnmem : s ∉ bad x := fun h => hout (mem_biUnion.mpr ⟨x,hx,h⟩)
  obtain ⟨j,hj⟩ : ∃ j, s j ∈ G x := by
    by_contra! h
    exact hnmem (Fintype.mem_piFinset.mpr fun j => mem_sdiff.mpr ⟨Fintype.mem_piFinset.mp hs j,h j⟩)
  obtain ⟨y,hy,he⟩ := mem_image.mp hj
  have := bounds hy
  have := mem_Icc.mp hx
  exact ⟨j,y,hy,by omega⟩
