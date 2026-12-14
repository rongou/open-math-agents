import OMAReductions.R_Erdos101_erdos_101_R12_H2_R1_H3_R1

/-! A separating shear sends each selected quadruple to a distinct fourfold crossing. -/

open EuclideanGeometry
open scoped Classical

private lemma separating_shear (S : Finset ℝ²) :
    ∃ k : ℝ, Set.InjOn (fun a : ℝ² => a 0 + k * a 1) (S : Set ℝ²) := by
  classical
  let bad := (S ×ˢ S).image (fun p => (p.2 0 - p.1 0) / (p.1 1 - p.2 1))
  obtain ⟨k, hk⟩ := Infinite.exists_notMem_finset bad
  refine ⟨k, ?_⟩
  intro a ha b hb he
  change a 0 + k * a 1 = b 0 + k * b 1 at he
  by_cases h : a 1 = b 1
  · rw [h] at he
    ext i
    fin_cases i
    · exact add_right_cancel he
    · exact h
  · exfalso
    apply hk
    apply Finset.mem_image.mpr
    refine ⟨(a,b), Finset.mem_product.mpr ⟨ha,hb⟩, ?_⟩
    apply (div_eq_iff (sub_ne_zero.mpr h)).mpr
    linarith only [he]

private lemma determinant_zero (k : ℝ) (z : ℝ × ℝ) (a b c : ℝ²)
    (ha : z.2 = (a 0 + k * a 1) * z.1 + a 1)
    (hb : z.2 = (b 0 + k * b 1) * z.1 + b 1)
    (hc : z.2 = (c 0 + k * c 1) * z.1 + c 1) :
    (b 0 - a 0) * (c 1 - a 1) - (b 1 - a 1) * (c 0 - a 0) = 0 := by
  by_cases hx : z.1 = 0
  · simp [hx] at ha hb hc
    rw [← ha, ← hb, ← hc]
    ring
  · apply (mul_eq_zero.mp (show ((b 0 - a 0) * (c 1 - a 1) -
        (b 1 - a 1) * (c 0 - a 0)) * z.1 = 0 by
        linear_combination (c 1 - a 1) * (ha - hb) - (b 1 - a 1) * (ha - hc))).resolve_right hx

set_option maxHeartbeats 1200000 in
theorem OMA.solution : OMA.R_Erdos101_erdos_101_R12_H2_R1_H3_R1.H1 := by
  classical
  intro S Q hf hq hp
  obtain ⟨k, hsep⟩ := separating_shear S
  let m (a : ℝ²) := a 0 + k * a 1
  let line (a : ℝ²) := (m a, a 1)
  let L := S.image line
  have hi : Set.InjOn line (S : Set ℝ²) := fun _ ha _ hb e => hsep ha hb (congrArg Prod.fst e)
  let fiber (z : ℝ × ℝ) := S.filter (fun a => z.2 = m a * z.1 + a 1)
  have count (z : ℝ × ℝ) :
      (L.filter (fun l => z.2 = l.1 * z.1 + l.2)).card = (fiber z).card := by
    have he : L.filter (fun l => z.2 = l.1 * z.1 + l.2) = (fiber z).image line := by
      ext l
      constructor
      · intro h
        obtain ⟨hl, hz⟩ := Finset.mem_filter.mp h
        obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hl
        exact Finset.mem_image.mpr ⟨a, Finset.mem_filter.mpr ⟨ha, hz⟩, rfl⟩
      · intro h
        obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp h
        obtain ⟨haS, hz⟩ := Finset.mem_filter.mp ha
        exact Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨a, haS, rfl⟩, hz⟩
    rw [he, Finset.card_image_of_injOn (hi.mono (Finset.filter_subset ..))]
  have cap (z) : (fiber z).card ≤ 4 := by
    by_contra! hn
    obtain ⟨G, hG, hsize⟩ := Finset.exists_subset_card_eq (show 5 ≤ (fiber z).card by omega)
    apply hf G (hG.trans (Finset.filter_subset ..)) hsize
    intro a ha b hb c hc
    exact determinant_zero k z a b c (Finset.mem_filter.mp (hG ha)).2
      (Finset.mem_filter.mp (hG hb)).2 (Finset.mem_filter.mp (hG hc)).2
  let block (q : ℝ² × ℝ² × ℝ² × ℝ²) : Finset ℝ² := {q.1,q.2.1,q.2.2.1,q.2.2.2}
  have hit (q) (hqQ : q ∈ Q) : ∃ z, fiber z = block q := by
    obtain ⟨ha,hb,hc,hd,hab,hac,had,hbc,hbd,hcd,t,u,_,_,_,et,eu⟩ := hq q hqQ
    let x := (q.2.2.2 1 - q.1 1) / (m q.1 - m q.2.2.2)
    let y := m q.1 * x + q.1 1
    have hden : m q.1 ≠ m q.2.2.2 := fun e => had (hsep ha hd e)
    have hex : x * (m q.1 - m q.2.2.2) = q.2.2.2 1 - q.1 1 :=
      div_mul_cancel₀ _ (sub_ne_zero.mpr hden)
    have hend : y = m q.2.2.2 * x + q.2.2.2 1 := by dsimp [y]; linarith only [hex]
    have hinter (s : ℝ) (p : ℝ²) (e : p = (1-s) • q.1 + s • q.2.2.2) :
        y = m p * x + p 1 := by
      subst p
      change y = (((1-s) * q.1 0 + s * q.2.2.2 0) + k *
        ((1-s) * q.1 1 + s * q.2.2.2 1)) * x + ((1-s) * q.1 1 + s * q.2.2.2 1)
      dsimp [y,m] at hend ⊢
      linear_combination s * hend
    have hsub : block q ⊆ fiber (x,y) := by
      intro p h
      simp only [block, Finset.mem_insert, Finset.mem_singleton] at h
      rcases h with e | e | e | e <;> subst p
      · exact Finset.mem_filter.mpr ⟨ha,rfl⟩
      · exact Finset.mem_filter.mpr ⟨hb,hinter t _ et⟩
      · exact Finset.mem_filter.mpr ⟨hc,hinter u _ eu⟩
      · exact Finset.mem_filter.mpr ⟨hd,hend⟩
    have hcard : (block q).card = 4 := by simp [block, hab,hac,had,hbc,hbd,hcd]
    exact ⟨(x,y), (Finset.eq_of_subset_of_card_le hsub (hcard ▸ cap (x,y))).symm⟩
  let cross (q) := if h : q ∈ Q then (hit q h).choose else (0,0)
  have spec (q) (h : q ∈ Q) : fiber (cross q) = block q := by
    simpa [cross,h] using (hit q h).choose_spec
  have four (q) (h : q ∈ Q) : (block q).card = 4 := by
    obtain ⟨_,_,_,_,ab,ac,ad,bc,bd,cd,_⟩ := hq q h
    simp [block,ab,ac,ad,bc,bd,cd]
  refine ⟨L, Q.image cross, Finset.card_image_of_injOn hi, Finset.card_image_of_injOn ?_, ?_,
    fun z => (count z).trans_le (cap z), ?_⟩
  · intro q h r g e
    have same : block q = block r := by rw [← spec q h, e, spec r g]
    apply hp q h r g
    change 2 ≤ (block q ∩ block r).card
    rw [same, Finset.inter_self, four r g]
    decide
  · intro l hl n hn e
    obtain ⟨a,ha,rfl⟩ := Finset.mem_image.mp hl
    obtain ⟨b,hb,rfl⟩ := Finset.mem_image.mp hn
    exact congrArg line (hsep ha hb e)
  · intro z hz
    obtain ⟨q,h,rfl⟩ := Finset.mem_image.mp hz
    rw [count, spec q h, four q h]
