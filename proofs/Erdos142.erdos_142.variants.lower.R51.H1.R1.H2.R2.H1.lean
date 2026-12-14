import OMAReductions.R_Erdos142_erdos_142_variants_lower_R51_H1_R1_H2_R2

open Finset Filter Real

private lemma shrink {N : ℕ} (hN : 0 < N) (A U : Finset ℕ)
    (ha : A ⊆ Icc 1 N) (hu : U ⊆ Icc 1 N) (hd : N ≤ 2 * A.card) :
    ∃ d : ℕ, ∃ V ⊆ U, 4 * V.card ≤ 3 * U.card ∧
      ∀ x ∈ U, x ∉ V → ∃ b ∈ A, x + N = b + d := by
  classical
  let f (p : ℕ × ℕ) := p.1 + N - p.2
  let P := U ×ˢ A
  let fiber (d : ℕ) := P.filter fun p => f p = d
  have bounds {p : ℕ × ℕ} (hp : p ∈ P) :
      p.1 ≤ N ∧ 1 ≤ p.2 ∧ p.2 ≤ N := by
    obtain ⟨hx, hb⟩ := mem_product.mp hp
    exact ⟨(mem_Icc.mp (hu hx)).2, mem_Icc.mp (ha hb)⟩
  have maps : ∀ p ∈ P, f p ∈ range (2*N) := by
    intro p hp
    obtain ⟨hx,hb,hle⟩ := bounds hp
    simp only [f, mem_range]
    omega
  obtain ⟨d, hdm, hm⟩ := exists_max_image (range (2*N)) (fun d => (fiber d).card)
    (nonempty_range_iff.mpr (by omega))
  have count := card_le_mul_card_image_of_maps_to maps (fiber d).card hm
  change (U ×ˢ A).card ≤ (fiber d).card * (range (2*N)).card at count
  rw [card_product, card_range] at count
  have quarter : U.card ≤ 4 * (fiber d).card := by
    refine Nat.le_of_mul_le_mul_right ?_ hN
    nlinarith [Nat.mul_le_mul_left U.card hd]
  let C := (fiber d).image Prod.fst
  have spec {p : ℕ × ℕ} (hp : p ∈ fiber d) :
      p.1 ∈ U ∧ p.2 ∈ A ∧ p.1 + N = p.2 + d := by
    obtain ⟨hm,he⟩ := mem_filter.mp hp
    obtain ⟨hx,hb⟩ := mem_product.mp hm
    have := (bounds hm).2.2
    change p.1 + N - p.2 = d at he
    exact ⟨hx,hb,by omega⟩
  have sub : C ⊆ U := by
    intro x hx
    obtain ⟨p,hp,rfl⟩ := mem_image.mp hx
    exact (spec hp).1
  have hc : C.card = (fiber d).card := by
    apply card_image_of_injOn
    intro p hp q hq he
    apply Prod.ext he
    have := (spec hp).2.2
    have := (spec hq).2.2
    change p.1 = q.1 at he
    omega
  refine ⟨d,U \ C,sdiff_subset,?_,?_⟩
  · rw [card_sdiff_of_subset sub, hc]
    omega
  · intro x hx hmiss
    have hxc : x ∈ C := by simpa [hx] using hmiss
    obtain ⟨p,hp,rfl⟩ := mem_image.mp hxc
    exact ⟨p.2,(spec hp).2⟩

theorem OMA.solution : OMA.R_Erdos142_erdos_142_variants_lower_R51_H1_R1_H2_R2.H1 := by
  classical
  filter_upwards [eventually_ge_atTop (2 : ℕ)] with N hN
  intro A ha hd
  let I := Icc 1 N
  have iter (k : ℕ) : ∃ t : Fin k → ℕ, ∃ U ⊆ I,
      (U.card : ℝ) ≤ N * exp (-(k : ℝ) / 4) ∧
      ∀ x ∈ I, x ∉ U → ∃ u, ∃ b ∈ A, x + N = b + t u := by
    induction k with
    | zero =>
      exact ⟨Fin.elim0,I,Subset.rfl,by simp [I, Nat.card_Icc],by simp⟩
    | succ k ih =>
      obtain ⟨t,U,hu,hsize,hcov⟩ := ih
      obtain ⟨d,V,hv,hsmall,hnew⟩ := shrink (by omega) A U ha hu hd
      refine ⟨Fin.cons d t,V,hv.trans hu,?_,?_⟩
      · have hs : 4 * (V.card : ℝ) ≤ 3 * U.card := by exact_mod_cast hsmall
        have he := Real.add_one_le_exp (-(1:ℝ)/4)
        rw [Nat.cast_succ, show -((k : ℝ)+1)/4 = -(k : ℝ)/4 + -(1:ℝ)/4 by ring,
          Real.exp_add, ← mul_assoc]
        nlinarith [mul_le_mul_of_nonneg_left he (show 0 ≤ (N : ℝ) * exp (-(k : ℝ)/4) by positivity)]
      · intro x hx hmiss
        by_cases h : x ∈ U
        · obtain ⟨b,hb,he⟩ := hnew x h hmiss
          exact ⟨0,b,hb,by simpa using he⟩
        · obtain ⟨u,b,hb,he⟩ := hcov x hx h
          exact ⟨u.succ,b,hb,by simpa using he⟩
  let k := ⌈8 * log (N : ℝ)⌉₊
  obtain ⟨t,U,hu,hsize,hcov⟩ := iter k
  have hn : 1 < (N : ℝ) := by exact_mod_cast (show 1 < N by omega)
  have hk : 8 * log (N : ℝ) ≤ (k : ℝ) := Nat.le_ceil _
  have he : (N : ℝ) * exp (-(k : ℝ)/4) < 1 := by
    rw [← Real.exp_log (show 0 < (N : ℝ) by positivity), ← Real.exp_add, ← Real.exp_zero]
    apply Real.exp_lt_exp.mpr
    linarith [Real.log_pos hn]
  have hz : U.card = 0 := by
    by_contra h
    have hp : 1 ≤ (U.card : ℝ) := by exact_mod_cast (show 1 ≤ U.card by omega)
    linarith
  refine ⟨fun _ => N,t,?_⟩
  intro x hx
  exact hcov x hx (by simp [card_eq_zero.mp hz])
