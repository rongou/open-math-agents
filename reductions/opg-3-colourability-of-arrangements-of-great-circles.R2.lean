import OMAStatements.S_opg_3_colourability_of_arrangements_of_great_circles

/-!
# Finite determinant-sign graphs for great-circle arrangements

Credit: @Deldor14. Source: Felsner, Hurtado, Noy and Streinu, Open Problem Garden.
An ordered pair (i,j) represents the positive ray through the cross product of the
two normals. Reversing the pair gives the antipode, with no constraint tying its
colour to the original. The finite graph uses only integer scalar triple products.
The sign criterion is the oriented-matroid description of arcs. See Chiu et al.,
arXiv:2205.08181, and the computation in desk note 1721705. The arc separation
and symmetry lemmas below are adapted from @minimumnz's R1 on main, blob
45aaee6ed24c764e327780e3899a031806803114.
-/
open OMA.S_opg_3_colourability_of_arrangements_of_great_circles
open scoped Matrix
namespace OMA.R_opg_3_colourability_of_arrangements_of_great_circles_R2

/-- Each vertex has an oriented label whose nonzero incidences have the
signs of the corresponding triple products. -/
def H1 : Prop :=
  ∀ (k : ℕ) (n : Fin k → EuclideanSpace ℝ (Fin 3)), 3 ≤ k →
    (∀ i j l, i ≠ j → i ≠ l → j ≠ l → LinearIndependent ℝ ![n i, n j, n l]) →
    let v : Fin k → Fin 3 → ℝ := fun i => ⇑(n i)
    (∀ i j l, i ≠ j → i ≠ l → j ≠ l → v l ⬝ᵥ (v i ⨯₃ v j) ≠ 0) ∧
    ∀ p, IsVertex n p → ∃ i j, i ≠ j ∧ OnCircle (n i) p ∧ OnCircle (n j) p ∧
      ∀ l, i ≠ l → j ≠ l → 0 < inner ℝ (n l) p * (v l ⬝ᵥ (v i ⨯₃ v j))

/-- Preserve the chirotope of a uniform rank-three arrangement with integer coordinates. -/
def H2 : Prop :=
  ∀ k (v : Fin k → Fin 3 → ℝ),
    (∀ i j l, i ≠ j → i ≠ l → j ≠ l → v l ⬝ᵥ (v i ⨯₃ v j) ≠ 0) →
    ∃ z : Fin k → Fin 3 → ℤ, ∀ i j l, i ≠ j → i ≠ l → j ≠ l →
      0 < (v l ⬝ᵥ (v i ⨯₃ v j)) * ((z l ⬝ᵥ (z i ⨯₃ z j) : ℤ) : ℝ)

/-- The discrete problem. Two distinct ordered pairs share a carrier and are
consecutive when all external signs match. -/
def H3 : Prop :=
  ∀ k (z : Fin k → Fin 3 → ℤ), 3 ≤ k →
    (∀ i j l, i ≠ j → i ≠ l → j ≠ l → z l ⬝ᵥ (z i ⨯₃ z j) ≠ 0) →
    ∃ c : Fin k → Fin k → Fin 3, ∀ i j a b, i ≠ j → a ≠ b →
      (i ≠ a ∨ j ≠ b) → (∃ m, (i = m ∨ j = m) ∧ (a = m ∨ b = m)) →
      (∀ l, i ≠ l → j ≠ l → a ≠ l → b ≠ l →
        0 < (z l ⬝ᵥ (z i ⨯₃ z j)) * (z l ⬝ᵥ (z a ⨯₃ z b))) → c i j ≠ c a b

private lemma finrank_e3 : Module.finrank ℝ (EuclideanSpace ℝ (Fin 3)) = 3 := by
  simp

lemma eq_zero_of_inner_three_zero {u v w x : (EuclideanSpace ℝ (Fin 3))}
    (hlin : LinearIndependent ℝ ![u, v, w])
    (hu : inner ℝ u x = 0) (hv : inner ℝ v x = 0) (hw : inner ℝ w x = 0) :
    x = 0 := by
  have hcard : Fintype.card (Fin 3) = Module.finrank ℝ (EuclideanSpace ℝ (Fin 3)) := by
    rw [finrank_e3]; simp
  let B := basisOfLinearIndependentOfCardEqFinrank hlin hcard
  have hB : ∀ m : Fin 3, inner ℝ (B m) x = 0 := by
    intro m
    rw [coe_basisOfLinearIndependentOfCardEqFinrank]
    fin_cases m
    · simpa using hu
    · simpa using hv
    · simpa using hw
  have hsum : ∑ m : Fin 3, (B.repr x m) • B m = x := B.sum_repr x
  have hself : inner ℝ x x = 0 := by
    calc inner ℝ x x
        = inner ℝ (∑ m : Fin 3, (B.repr x m) • B m) x := by rw [hsum]
      _ = ∑ m : Fin 3, (B.repr x m) * inner ℝ (B m) x := by
          rw [sum_inner]
          refine Finset.sum_congr rfl ?_
          intro m _
          rw [real_inner_smul_left]
      _ = 0 := by
          refine Finset.sum_eq_zero ?_
          intro m _
          rw [hB m, mul_zero]
  exact inner_self_eq_zero.mp hself

lemma exists_third_index {k : ℕ} (hk : 3 ≤ k) (i j : Fin k) :
    ∃ l : Fin k, i ≠ l ∧ j ≠ l := by
  let a0 : Fin k := ⟨0, by omega⟩
  let a1 : Fin k := ⟨1, by omega⟩
  let a2 : Fin k := ⟨2, by omega⟩
  by_cases h0 : i ≠ a0 ∧ j ≠ a0
  · exact ⟨a0, h0⟩
  · by_cases h1 : i ≠ a1 ∧ j ≠ a1
    · exact ⟨a1, h1⟩
    · refine ⟨a2, ?_⟩
      have hi_val : i.val = 0 ∨ j.val = 0 := by
        by_contra h
        exact h0 ⟨fun he => h (Or.inl (congr_arg Fin.val he)),
                  fun he => h (Or.inr (congr_arg Fin.val he))⟩
      have hj_val : i.val = 1 ∨ j.val = 1 := by
        by_contra h
        exact h1 ⟨fun he => h (Or.inl (congr_arg Fin.val he)),
                  fun he => h (Or.inr (congr_arg Fin.val he))⟩
      refine ⟨fun he => ?_, fun he => ?_⟩
      · have h2 : i.val = 2 := congr_arg Fin.val he
        omega
      · have h2 : j.val = 2 := congr_arg Fin.val he
        omega

lemma no_three_circles {k : ℕ} {n : Fin k → (EuclideanSpace ℝ (Fin 3))}
    (hlin : ∀ i j l, i ≠ j → i ≠ l → j ≠ l → LinearIndependent ℝ ![n i, n j, n l])
    {i j l : Fin k} (hij : i ≠ j) (hil : i ≠ l) (hjl : j ≠ l)
    {x : (EuclideanSpace ℝ (Fin 3))} (hi : OnCircle (n i) x) (hj : OnCircle (n j) x) (hl : OnCircle (n l) x) :
    False := by
  have hx0 : x = 0 := eq_zero_of_inner_three_zero (hlin i j l hij hil hjl) hi.2 hj.2 hl.2
  have hnorm : ‖x‖ = 1 := hi.1
  rw [hx0, norm_zero] at hnorm
  norm_num at hnorm

lemma two_circles_antipodal {k : ℕ} {n : Fin k → (EuclideanSpace ℝ (Fin 3))} (hk : 3 ≤ k)
    (hlin : ∀ i j l, i ≠ j → i ≠ l → j ≠ l → LinearIndependent ℝ ![n i, n j, n l])
    {i j : Fin k} (hij : i ≠ j)
    {p q : (EuclideanSpace ℝ (Fin 3))} (hpi : OnCircle (n i) p) (hpj : OnCircle (n j) p)
    (hqi : OnCircle (n i) q) (hqj : OnCircle (n j) q) :
    q = p ∨ q = -p := by
  rcases exists_third_index hk i j with ⟨l, hil, hjl⟩
  let sp : ℝ := inner ℝ (n l) p
  let sq : ℝ := inner ℝ (n l) q
  have hsp_ne : sp ≠ 0 := by
    intro h0
    have hp0 : p = 0 := eq_zero_of_inner_three_zero (hlin i j l hij hil hjl) hpi.2 hpj.2 h0
    have hn : ‖p‖ = 1 := hpi.1
    rw [hp0, norm_zero] at hn
    norm_num at hn
  let z : (EuclideanSpace ℝ (Fin 3)) := sq • p - sp • q
  have hzi : inner ℝ (n i) z = 0 := by
    simp only [z, inner_sub_right, real_inner_smul_right, hpi.2, hqi.2, mul_zero, sub_self]
  have hzj : inner ℝ (n j) z = 0 := by
    simp only [z, inner_sub_right, real_inner_smul_right, hpj.2, hqj.2, mul_zero, sub_self]
  have hzl : inner ℝ (n l) z = 0 := by
    simp only [z, inner_sub_right, real_inner_smul_right]
    change sq * sp - sp * sq = 0
    ring
  have hz0 : z = 0 := eq_zero_of_inner_three_zero (hlin i j l hij hil hjl) hzi hzj hzl
  have hq_eq : q = (sq / sp) • p := by
    have h1 : sp • q = sq • p := (sub_eq_zero.mp hz0).symm
    calc q = sp⁻¹ • (sp • q) := (inv_smul_smul₀ hsp_ne q).symm
    _ = sp⁻¹ • (sq • p) := by rw [h1]
    _ = (sq / sp) • p := by rw [smul_smul, div_eq_inv_mul]
  have habs : |sq / sp| = 1 := by
    have hn : ‖q‖ = ‖(sq / sp) • p‖ := congr_arg Norm.norm hq_eq
    rw [hqi.1, norm_smul, hpi.1, mul_one, Real.norm_eq_abs] at hn
    exact hn.symm
  rcases eq_or_eq_neg_of_abs_eq habs with h1 | hm1
  · left; rw [hq_eq, h1, one_smul]
  · right; rw [hq_eq, hm1, neg_one_smul]

lemma isArc_symm {k : ℕ} {n : Fin k → (EuclideanSpace ℝ (Fin 3))} {p q : (EuclideanSpace ℝ (Fin 3))} (h : IsArc n p q) :
    IsArc n q p := by
  rcases h with ⟨hpq, hqnp, i, hpi, hqi, hno⟩
  refine ⟨hpq.symm, ?_, i, hqi, hpi, ?_⟩
  · intro hp_eq
    apply hqnp
    rw [hp_eq, neg_neg]
  · intro r hr hri ⟨a, b, ha, hb, hr_eq⟩
    exact hno r hr hri ⟨b, a, hb, ha, by rw [add_comm]; exact hr_eq⟩

lemma no_arc_across_equator {k : ℕ} {n : Fin k → (EuclideanSpace ℝ (Fin 3))} (i₀ : Fin k)
    {p q : (EuclideanSpace ℝ (Fin 3))} (hp_pos : 0 < inner ℝ (n i₀) p) (hq_neg : inner ℝ (n i₀) q < 0) :
    ¬ IsArc n p q := by
  rintro ⟨hpq, hqnp, m, hpm, hqm, hno⟩
  have hi0_ne_m : i₀ ≠ m := by
    intro h; rw [← h] at hpm; linarith [hpm.2]
  let a₀ : ℝ := -inner ℝ (n i₀) q
  let b₀ : ℝ := inner ℝ (n i₀) p
  have ha₀ : 0 < a₀ := by dsimp only [a₀]; linarith
  have hb₀ : 0 < b₀ := hp_pos
  let w : (EuclideanSpace ℝ (Fin 3)) := a₀ • p + b₀ • q
  have hw_ne : w ≠ 0 := by
    intro hw0
    have hbq : b₀ • q = -(a₀ • p) := eq_neg_of_add_eq_zero_right hw0
    have hq_eq : q = (-(a₀ / b₀)) • p := by
      calc q = b₀⁻¹ • (b₀ • q) := (inv_smul_smul₀ (ne_of_gt hb₀) q).symm
      _ = b₀⁻¹ • (-(a₀ • p)) := by rw [hbq]
      _ = (-(a₀ / b₀)) • p := by
        rw [smul_neg, smul_smul, ← neg_smul, div_eq_inv_mul]
    have habs : |-(a₀ / b₀)| = 1 := by
      have hn : ‖q‖ = ‖(-(a₀ / b₀)) • p‖ := congr_arg Norm.norm hq_eq
      rw [hqm.1, norm_smul, hpm.1, mul_one, Real.norm_eq_abs] at hn
      exact hn.symm
    rw [abs_neg, abs_of_pos (div_pos ha₀ hb₀)] at habs
    rw [hq_eq, habs, neg_one_smul] at hqnp
    exact hqnp rfl
  have hw_norm_pos : 0 < ‖w‖ := norm_pos_iff.mpr hw_ne
  let r : (EuclideanSpace ℝ (Fin 3)) := ‖w‖⁻¹ • w
  have hr_norm : ‖r‖ = 1 := by
    simp only [r, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hw_norm_pos)]
    exact inv_mul_cancel₀ (ne_of_gt hw_norm_pos)
  have hr_i0 : OnCircle (n i₀) r := by
    refine ⟨hr_norm, ?_⟩
    simp only [r, w, real_inner_smul_right, inner_add_right]
    dsimp only [a₀, b₀]
    ring
  have hr_m : OnCircle (n m) r := by
    refine ⟨hr_norm, ?_⟩
    simp only [r, w, real_inner_smul_right, inner_add_right, hpm.2, hqm.2]
    ring
  have hr_vert : IsVertex n r := ⟨i₀, m, hi0_ne_m, hr_i0, hr_m⟩
  refine hno r hr_vert hr_m ⟨‖w‖⁻¹ * a₀, ‖w‖⁻¹ * b₀,
    mul_pos (inv_pos.mpr hw_norm_pos) ha₀,
    mul_pos (inv_pos.mpr hw_norm_pos) hb₀, ?_⟩
  simp only [r, w, smul_add, smul_smul]

lemma signs_trans {x y z : ℝ} (h : 0 < x*y) (k : 0 < y*z) : 0 < x*z := by
  rcases mul_pos_iff.mp h with ⟨hx,hy⟩|⟨hx,hy⟩ <;>
    rcases mul_pos_iff.mp k with ⟨hy',hz⟩|⟨hy',hz⟩
  · exact mul_pos hx hz
  · linarith
  · linarith
  · exact mul_pos_of_neg_of_neg hx hz

theorem main : H1 → H2 → H3 → type_of% @OMA.S_opg_3_colourability_of_arrangements_of_great_circles.main := by
  intro encode perturb paint k n hk hlin
  classical
  let v : Fin k → Fin 3 → ℝ := fun i => ⇑(n i)
  obtain ⟨gen,entry⟩ := encode k n hk hlin
  obtain ⟨z,hz⟩ := perturb k v gen
  have good : ∀ i j l, i ≠ j → i ≠ l → j ≠ l → z l ⬝ᵥ (z i ⨯₃ z j) ≠ 0 := by
    intro i j l hij hil hjl e
    simpa [e] using hz i j l hij hil hjl
  obtain ⟨c,hc⟩ := paint k z hk good
  let P := {p // IsVertex n p}
  choose i j h using fun p : P => entry p.val p.property
  have sign : ∀ (p : P) l, i p ≠ l → j p ≠ l →
      0 < inner ℝ (n l) p.val * ((z l ⬝ᵥ (z (i p) ⨯₃ z (j p)) : ℤ) : ℝ) :=
    fun p l a b => signs_trans ((h p).2.2.2 l a b) (hz _ _ _ (h p).1 a b)
  have carry : ∀ (p : P) m, OnCircle (n m) p.val → i p = m ∨ j p = m := by
    intro p m hm
    by_contra! e
    exact no_three_circles hlin (h p).1 e.1 e.2 (h p).2.1 (h p).2.2.1 hm
  let col := fun x => if hx : IsVertex n x then c (i ⟨x,hx⟩) (j ⟨x,hx⟩) else 0
  refine ⟨col, ?_⟩
  intro x y hx hy ha
  let p : P := ⟨x,hx⟩
  let q : P := ⟨y,hy⟩
  simp only [col, dif_pos hx, dif_pos hy]
  refine hc (i p) (j p) (i q) (j q) (h p).1 (h q).1 ?_ ?_ ?_
  · by_contra! e
    have hi : OnCircle (n (i p)) q.val := e.1.symm ▸ (h q).2.1
    have hj : OnCircle (n (j p)) q.val := e.2.symm ▸ (h q).2.2.1
    rcases two_circles_antipodal hk hlin (h p).1 (h p).2.1 (h p).2.2.1 hi hj with he|he
    · exact ha.1 he.symm
    · exact ha.2.1 he
  · obtain ⟨m,hm,hm',_⟩ := ha.2.2
    exact ⟨m,carry p m hm,carry q m hm'⟩
  intro l hil hjl hal hbl
  have hp := sign p l hil hjl
  have hq := sign q l hal hbl
  have pos : 0 < inner ℝ (n l) p.val * inner ℝ (n l) q.val := by
    rcases mul_pos_iff.mp hp with ⟨hp,_⟩|⟨hp,_⟩ <;>
      rcases mul_pos_iff.mp hq with ⟨hq,_⟩|⟨hq,_⟩
    · exact mul_pos hp hq
    · exact (no_arc_across_equator l hp hq ha).elim
    · exact (no_arc_across_equator l hq hp (isArc_symm ha)).elim
    · exact mul_pos_of_neg_of_neg hp hq
  rw [mul_comm] at hp
  exact_mod_cast signs_trans hp (signs_trans pos hq)

end OMA.R_opg_3_colourability_of_arrangements_of_great_circles_R2
