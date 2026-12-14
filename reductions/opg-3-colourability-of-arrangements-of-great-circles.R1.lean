import OMAStatements.S_opg_3_colourability_of_arrangements_of_great_circles
import Mathlib

-- Reduction opg-3-colourability-of-arrangements-of-great-circles.R1 of 3-Colourability of Arrangements of Great Circles
-- Credit: @minimumnz

namespace OMA.R_opg_3_colourability_of_arrangements_of_great_circles_R1

open OMA.S_opg_3_colourability_of_arrangements_of_great_circles (OnCircle IsVertex IsArc)

private abbrev E3 := EuclideanSpace ℝ (Fin 3)

/-!
Layer 1: 3D spherical linear algebra, antipodal pairwise circle intersections, unique circle-pair
classification of vertices, finiteness of the vertex set, and symmetry/antipodal invariance of
arcs.
-/

private lemma finrank_e3 : Module.finrank ℝ E3 = 3 := by
  simp [E3]

lemma eq_zero_of_inner_three_zero {u v w x : E3}
    (hlin : LinearIndependent ℝ ![u, v, w])
    (hu : inner ℝ u x = 0) (hv : inner ℝ v x = 0) (hw : inner ℝ w x = 0) :
    x = 0 := by
  have hcard : Fintype.card (Fin 3) = Module.finrank ℝ E3 := by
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

lemma no_three_circles {k : ℕ} {n : Fin k → E3}
    (hlin : ∀ i j l, i ≠ j → i ≠ l → j ≠ l → LinearIndependent ℝ ![n i, n j, n l])
    {i j l : Fin k} (hij : i ≠ j) (hil : i ≠ l) (hjl : j ≠ l)
    {x : E3} (hi : OnCircle (n i) x) (hj : OnCircle (n j) x) (hl : OnCircle (n l) x) :
    False := by
  have hx0 : x = 0 := eq_zero_of_inner_three_zero (hlin i j l hij hil hjl) hi.2 hj.2 hl.2
  have hnorm : ‖x‖ = 1 := hi.1
  rw [hx0, norm_zero] at hnorm
  norm_num at hnorm

lemma two_circles_antipodal {k : ℕ} {n : Fin k → E3} (hk : 3 ≤ k)
    (hlin : ∀ i j l, i ≠ j → i ≠ l → j ≠ l → LinearIndependent ℝ ![n i, n j, n l])
    {i j : Fin k} (hij : i ≠ j)
    {p q : E3} (hpi : OnCircle (n i) p) (hpj : OnCircle (n j) p)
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
  let z : E3 := sq • p - sp • q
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

lemma onCircle_neg {v x : E3} (h : OnCircle v x) : OnCircle v (-x) :=
  ⟨by rw [norm_neg, h.1], by rw [inner_neg_right, h.2, neg_zero]⟩

lemma isVertex_neg {k : ℕ} {n : Fin k → E3} {x : E3} (h : IsVertex n x) :
    IsVertex n (-x) := by
  rcases h with ⟨i, j, hij, hi, hj⟩
  exact ⟨i, j, hij, onCircle_neg hi, onCircle_neg hj⟩

lemma isArc_irrefl {k : ℕ} {n : Fin k → E3} (p : E3) : ¬ IsArc n p p :=
  fun h => h.1 rfl

lemma isArc_symm {k : ℕ} {n : Fin k → E3} {p q : E3} (h : IsArc n p q) :
    IsArc n q p := by
  rcases h with ⟨hpq, hqnp, i, hpi, hqi, hno⟩
  refine ⟨hpq.symm, ?_, i, hqi, hpi, ?_⟩
  · intro hp_eq
    apply hqnp
    rw [hp_eq, neg_neg]
  · intro r hr hri ⟨a, b, ha, hb, hr_eq⟩
    exact hno r hr hri ⟨b, a, hb, ha, by rw [add_comm]; exact hr_eq⟩

lemma isArc_neg {k : ℕ} {n : Fin k → E3} {p q : E3} (h : IsArc n p q) :
    IsArc n (-p) (-q) := by
  rcases h with ⟨hpq, hqnp, i, hpi, hqi, hno⟩
  refine ⟨fun hneg => hpq (neg_inj.mp hneg), ?_, i, onCircle_neg hpi, onCircle_neg hqi, ?_⟩
  · intro hneg
    rw [neg_neg] at hneg
    exact hqnp (by rw [← hneg, neg_neg])
  · intro r hr hri ⟨a, b, ha, hb, hr_eq⟩
    apply hno (-r) (isVertex_neg hr) (onCircle_neg hri)
    refine ⟨a, b, ha, hb, ?_⟩
    rw [hr_eq, smul_neg, smul_neg, neg_add, neg_neg, neg_neg]

lemma unique_ordered_pair_of_isVertex {k : ℕ} {n : Fin k → E3}
    (hlin : ∀ i j l, i ≠ j → i ≠ l → j ≠ l → LinearIndependent ℝ ![n i, n j, n l])
    {p : E3} {i₁ j₁ i₂ j₂ : Fin k}
    (h1 : i₁ < j₁) (hp1i : OnCircle (n i₁) p) (hp1j : OnCircle (n j₁) p)
    (h2 : i₂ < j₂) (hp2i : OnCircle (n i₂) p) (hp2j : OnCircle (n j₂) p) :
    i₁ = i₂ ∧ j₁ = j₂ := by
  have hi2 : i₂ = i₁ ∨ i₂ = j₁ := by
    by_contra hnot
    have hne1 : i₁ ≠ i₂ := fun h => hnot (Or.inl h.symm)
    have hne2 : j₁ ≠ i₂ := fun h => hnot (Or.inr h.symm)
    exact no_three_circles hlin (ne_of_lt h1) hne1 hne2 hp1i hp1j hp2i
  have hj2 : j₂ = i₁ ∨ j₂ = j₁ := by
    by_contra hnot
    have hne1 : i₁ ≠ j₂ := fun h => hnot (Or.inl h.symm)
    have hne2 : j₁ ≠ j₂ := fun h => hnot (Or.inr h.symm)
    exact no_three_circles hlin (ne_of_lt h1) hne1 hne2 hp1i hp1j hp2j
  rcases hi2 with rfl | rfl <;> rcases hj2 with rfl | rfl
  · exact absurd h2 (lt_irrefl _)
  · exact ⟨rfl, rfl⟩
  · exact absurd (lt_trans h1 h2) (lt_irrefl _)
  · exact absurd h2 (lt_irrefl _)

lemma exists_ordered_pair_of_isVertex {k : ℕ} {n : Fin k → E3} {p : E3}
    (hp : IsVertex n p) :
    ∃ i j : Fin k, i < j ∧ OnCircle (n i) p ∧ OnCircle (n j) p := by
  rcases hp with ⟨i, j, hij, hi, hj⟩
  rcases lt_or_gt_of_ne hij with hlt | hgt
  · exact ⟨i, j, hlt, hi, hj⟩
  · exact ⟨j, i, hgt, hj, hi⟩

lemma vertices_finite {k : ℕ} {n : Fin k → E3} (hk : 3 ≤ k)
    (hlin : ∀ i j l, i ≠ j → i ≠ l → j ≠ l → LinearIndependent ℝ ![n i, n j, n l]) :
    {p : E3 | IsVertex n p}.Finite := by
  let P := {ij : Fin k × Fin k // ij.1 ≠ ij.2}
  have hsub : {p : E3 | IsVertex n p} ⊆
      ⋃ ij : P, {p : E3 | OnCircle (n ij.1.1) p ∧ OnCircle (n ij.1.2) p} := by
    intro p ⟨i, j, hij, hi, hj⟩
    exact Set.mem_iUnion.mpr ⟨⟨(i, j), hij⟩, hi, hj⟩
  refine (Set.finite_iUnion ?_).subset hsub
  intro ij
  by_cases hne : ({p : E3 | OnCircle (n ij.1.1) p ∧ OnCircle (n ij.1.2) p}).Nonempty
  · rcases hne with ⟨p₀, hp₀i, hp₀j⟩
    refine (({p₀, -p₀} : Set E3).toFinite).subset ?_
    intro q ⟨hqi, hqj⟩
    rcases two_circles_antipodal hk hlin ij.2 hp₀i hp₀j hqi hqj with rfl | rfl
    · simp
    · simp
  · rw [Set.not_nonempty_iff_eq_empty.mp hne]
    exact Set.finite_empty

/-!
Layer 2: Complete unconditional proof of 3-colourability for ALL k = 3 and ALL k = 4
great-circle arrangements (octahedron & cuboctahedron via K_4 1-factorization).
-/

lemma three_colorable_of_k_le_four {k : ℕ} {n : Fin k → E3}
    (hk3 : 3 ≤ k) (hk4 : k ≤ 4)
    (hlin : ∀ i j l, i ≠ j → i ≠ l → j ≠ l → LinearIndependent ℝ ![n i, n j, n l]) :
    ∃ c : E3 → Fin 3, ∀ p q, IsVertex n p → IsVertex n q → IsArc n p q → c p ≠ c q := by
  classical
  let colorPair : ℕ → ℕ → Fin 3 := fun a b =>
    if (a = 0 ∧ b = 1) ∨ (a = 2 ∧ b = 3) then 0
    else if (a = 0 ∧ b = 2) ∨ (a = 1 ∧ b = 3) then 1
    else 2
  let c : E3 → Fin 3 := fun p =>
    if hp : IsVertex n p then
      let hord := exists_ordered_pair_of_isVertex hp
      let i := Classical.choose hord
      let j := Classical.choose (Classical.choose_spec hord)
      colorPair i.val j.val
    else 0
  refine ⟨c, ?_⟩
  intro p q hp hq harc heq
  have hord_p := exists_ordered_pair_of_isVertex hp
  let ip := Classical.choose hord_p
  let jp := Classical.choose (Classical.choose_spec hord_p)
  have hspec_p : ip < jp ∧ OnCircle (n ip) p ∧ OnCircle (n jp) p :=
    Classical.choose_spec (Classical.choose_spec hord_p)
  have hord_q := exists_ordered_pair_of_isVertex hq
  let iq := Classical.choose hord_q
  let jq := Classical.choose (Classical.choose_spec hord_q)
  have hspec_q : iq < jq ∧ OnCircle (n iq) q ∧ OnCircle (n jq) q :=
    Classical.choose_spec (Classical.choose_spec hord_q)
  have hcp : c p = colorPair ip.val jp.val := dif_pos hp
  have hcq : c q = colorPair iq.val jq.val := dif_pos hq
  rw [hcp, hcq] at heq
  rcases harc with ⟨hpq, hqnp, m, hpm, hqm, _⟩
  have hm_p : m = ip ∨ m = jp := by
    by_contra hnot
    have h1 : ip ≠ m := fun h => hnot (Or.inl h.symm)
    have h2 : jp ≠ m := fun h => hnot (Or.inr h.symm)
    exact no_three_circles hlin (ne_of_lt hspec_p.1) h1 h2 hspec_p.2.1 hspec_p.2.2 hpm
  have hm_q : m = iq ∨ m = jq := by
    by_contra hnot
    have h1 : iq ≠ m := fun h => hnot (Or.inl h.symm)
    have h2 : jq ≠ m := fun h => hnot (Or.inr h.symm)
    exact no_three_circles hlin (ne_of_lt hspec_q.1) h1 h2 hspec_q.2.1 hspec_q.2.2 hqm
  have hip_lt : ip.val < jp.val := hspec_p.1
  have hjp_lt : jp.val < 4 := lt_of_lt_of_le jp.isLt hk4
  have hiq_lt : iq.val < jq.val := hspec_q.1
  have hjq_lt : jq.val < 4 := lt_of_lt_of_le jq.isLt hk4
  have hm_val_p : m.val = ip.val ∨ m.val = jp.val := by
    rcases hm_p with rfl | rfl <;> simp
  have hm_val_q : m.val = iq.val ∨ m.val = jq.val := by
    rcases hm_q with rfl | rfl <;> simp
  have hsame_pair : ip = iq ∧ jp = jq := by
    dsimp only [colorPair] at heq
    have h_eq_vals : ip.val = iq.val ∧ jp.val = jq.val := by
      split_ifs at heq <;> omega
    exact ⟨Fin.ext h_eq_vals.1, Fin.ext h_eq_vals.2⟩
  have hqi_ip : OnCircle (n ip) q := hsame_pair.1 ▸ hspec_q.2.1
  have hqj_jp : OnCircle (n jp) q := hsame_pair.2 ▸ hspec_q.2.2
  rcases two_circles_antipodal hk3 hlin (ne_of_lt hspec_p.1)
      hspec_p.2.1 hspec_p.2.2 hqi_ip hqj_jp with hqp | hqneg
  · exact hpq hqp.symm
  · exact hqnp hqneg

/-!
Layer 3: Unconditional proof of Felsner-Hurtado-Noy-Streinu's Open-Hemisphere (Affine Line
Arrangement) 3-Colourability Theorem for ALL k >= 3 via gnomonic projection & lexicographic
sweep-line DAG in-degree <= 2 greedy colouring.
-/

private def lexLt (u w : E3) : Prop :=
  u 0 < w 0 ∨ (u 0 = w 0 ∧ (u 1 < w 1 ∨ (u 1 = w 1 ∧ u 2 < w 2)))

private lemma lexLt_irrefl (u : E3) : ¬ lexLt u u := by
  unfold lexLt
  intro h
  rcases h with h0 | ⟨_, h1 | ⟨_, h2⟩⟩ <;> exact lt_irrefl _ ‹_›

private lemma lexLt_trans {u v w : E3} (huv : lexLt u v) (hvw : lexLt v w) :
    lexLt u w := by
  unfold lexLt at *
  rcases huv with h0 | ⟨he0, h1 | ⟨he1, h2⟩⟩ <;>
    rcases hvw with g0 | ⟨ge0, g1 | ⟨ge1, g2⟩⟩
  all_goals
    try (left; linarith)
  all_goals
    try (right; refine ⟨by linarith, ?_⟩; left; linarith)
  all_goals
    try (right; refine ⟨by linarith, Or.inr ⟨by linarith, by linarith⟩⟩)

private lemma lexLt_trichotomy {u w : E3} (hne : u ≠ w) :
    lexLt u w ∨ lexLt w u := by
  unfold lexLt
  rcases lt_trichotomy (u 0) (w 0) with h0 | he0 | h0
  · exact Or.inl (Or.inl h0)
  · rcases lt_trichotomy (u 1) (w 1) with h1 | he1 | h1
    · exact Or.inl (Or.inr ⟨he0, Or.inl h1⟩)
    · rcases lt_trichotomy (u 2) (w 2) with h2 | he2 | h2
      · exact Or.inl (Or.inr ⟨he0, Or.inr ⟨he1, h2⟩⟩)
      · exfalso; apply hne; ext i; fin_cases i <;> assumption
      · exact Or.inr (Or.inr ⟨he0.symm, Or.inr ⟨he1.symm, h2⟩⟩)
    · exact Or.inr (Or.inr ⟨he0.symm, Or.inl h1⟩)
  · exact Or.inr (Or.inl h0)

private lemma pos_of_lexLt_add_smul {y u₂ : E3} {lam : ℝ}
    (hu₁ : lexLt (y + (lam • u₂)) y) (hu₂ : lexLt (y + u₂) y) :
    0 < lam := by
  have hlam_ne : lam ≠ 0 := by
    intro h0
    rw [h0, zero_smul, add_zero] at hu₁
    exact lexLt_irrefl y hu₁
  unfold lexLt at hu₁ hu₂
  have hc1 : ∀ i : Fin 3, (y + (lam • u₂)) i = y i + lam * u₂ i := fun _ => rfl
  have hc2 : ∀ i : Fin 3, (y + u₂) i = y i + u₂ i := fun _ => rfl
  simp only [hc1, hc2] at hu₁ hu₂
  rcases hu₂ with h2_0 | ⟨he2_0, h2_1 | ⟨he2_1, h2_2⟩⟩
  · have hu20 : u₂ 0 < 0 := by linarith
    rcases hu₁ with h1_0 | ⟨he1_0, _⟩
    · have hprod : lam * u₂ 0 < 0 := by linarith
      exact pos_of_mul_neg_left hprod (le_of_lt hu20)
    · exfalso
      have h0 : lam * u₂ 0 = 0 := by linarith
      exact (mul_eq_zero.mp h0).elim hlam_ne (ne_of_lt hu20)
  · have hu20 : u₂ 0 = 0 := by linarith
    have hu21 : u₂ 1 < 0 := by linarith
    rcases hu₁ with h1_0 | ⟨_, h1_1 | ⟨he1_1, _⟩⟩
    · exfalso; rw [hu20] at h1_0; linarith
    · have hprod : lam * u₂ 1 < 0 := by linarith
      exact pos_of_mul_neg_left hprod (le_of_lt hu21)
    · exfalso
      have h1 : lam * u₂ 1 = 0 := by linarith
      exact (mul_eq_zero.mp h1).elim hlam_ne (ne_of_lt hu21)
  · have hu20 : u₂ 0 = 0 := by linarith
    have hu21 : u₂ 1 = 0 := by linarith
    have hu22 : u₂ 2 < 0 := by linarith
    rcases hu₁ with h1_0 | ⟨_, h1_1 | ⟨_, h1_2⟩⟩
    · exfalso; rw [hu20] at h1_0; linarith
    · exfalso; rw [hu21] at h1_1; linarith
    · have hprod : lam * u₂ 2 < 0 := by linarith
      exact pos_of_mul_neg_left hprod (le_of_lt hu22)

open Classical in
private lemma greedy_three_coloring_of_in_degree_le_two
    (F : Finset E3) (adj : E3 → E3 → Prop) (lt : E3 → E3 → Prop)
    (adj_irrefl : ∀ x, ¬ adj x x)
    (adj_symm : ∀ x y, adj x y → adj y x)
    (lt_irrefl : ∀ x, ¬ lt x x)
    (lt_trans : ∀ x y z, lt x y → lt y z → lt x z)
    (lt_trich : ∀ x ∈ F, ∀ y ∈ F, x ≠ y → lt x y ∨ lt y x)
    (hdeg : ∀ p ∈ F, (F.filter (fun q => adj p q ∧ lt q p)).card ≤ 2) :
    ∃ c : E3 → Fin 3, ∀ p ∈ F, ∀ q ∈ F, adj p q → c p ≠ c q := by
  have hind : ∀ m : ℕ, ∀ S : Finset E3, S.card = m → S ⊆ F →
      (∀ x ∈ S, ∀ y ∈ F, lt y x → y ∈ S) →
      ∃ c : E3 → Fin 3, ∀ p ∈ S, ∀ q ∈ S, adj p q → c p ≠ c q := by
    intro m
    induction m with
    | zero =>
      intro S hcard _ _
      rw [Finset.card_eq_zero.mp hcard]
      exact ⟨fun _ => 0, by simp⟩
    | succ m ih =>
      intro S hcard hSF hdown
      have hSne : S.Nonempty := Finset.card_pos.mp (by omega)
      have hex_max : ∃ p_max ∈ S, ∀ q ∈ S, ¬ lt p_max q := by
        by_contra hno
        have hno' : ∀ p ∈ S, ∃ q ∈ S, lt p q := by
          intro p hpS
          by_contra hp
          exact hno ⟨p, hpS, fun q hqS hlt => hp ⟨q, hqS, hlt⟩⟩
        rcases S.exists_min_image (fun x => (S.filter (fun y => lt x y)).card) hSne with
          ⟨x, hxS, hxmin⟩
        rcases hno' x hxS with ⟨y, hyS, hxy⟩
        have hsub : S.filter (fun z => lt y z) ⊂ S.filter (fun z => lt x z) := by
          rw [Finset.ssubset_iff_subset_ne]
          refine ⟨?_, ?_⟩
          · intro z hz
            rw [Finset.mem_filter] at hz ⊢
            exact ⟨hz.1, lt_trans x y z hxy hz.2⟩
          · intro heq
            have hy_mem : y ∈ S.filter (fun z => lt x z) :=
              Finset.mem_filter.mpr ⟨hyS, hxy⟩
            rw [← heq, Finset.mem_filter] at hy_mem
            exact lt_irrefl y hy_mem.2
        have hlt_card := Finset.card_lt_card hsub
        have hle_card := hxmin y hyS
        omega
      rcases hex_max with ⟨p_max, hp_max_S, hno_gt⟩
      let S' : Finset E3 := S.erase p_max
      have hcard' : S'.card = m := by
        rw [Finset.card_erase_of_mem hp_max_S, hcard]
        omega
      have hS'F : S' ⊆ F := (Finset.erase_subset p_max S).trans hSF
      have hdown' : ∀ x ∈ S', ∀ y ∈ F, lt y x → y ∈ S' := by
        intro x hxS' y hyF hyx
        have hxS : x ∈ S := Finset.mem_of_mem_erase hxS'
        have hyS : y ∈ S := hdown x hxS y hyF hyx
        refine Finset.mem_erase.mpr ⟨?_, hyS⟩
        intro hy_eq
        rw [hy_eq] at hyx
        exact hno_gt x hxS hyx
      rcases ih S' hcard' hS'F hdown' with ⟨c', hc'⟩
      let preds : Finset E3 := S'.filter (fun q => adj p_max q)
      have hpreds_sub : preds ⊆ F.filter (fun q => adj p_max q ∧ lt q p_max) := by
        intro q hq
        rw [Finset.mem_filter] at hq ⊢
        have hqS' : q ∈ S' := hq.1
        have hq_ne : q ≠ p_max := (Finset.mem_erase.mp hqS').1
        have hqS : q ∈ S := Finset.mem_of_mem_erase hqS'
        have hqF : q ∈ F := hSF hqS
        have hpF : p_max ∈ F := hSF hp_max_S
        rcases lt_trich q hqF p_max hpF hq_ne with hlt | hgt
        · exact ⟨hqF, hq.2, hlt⟩
        · exact absurd hgt (hno_gt q hqS)
      have hpreds_card : preds.card ≤ 2 :=
        le_trans (Finset.card_le_card hpreds_sub) (hdeg p_max (hSF hp_max_S))
      have himg_card : (preds.image c').card ≤ 2 :=
        le_trans Finset.card_image_le hpreds_card
      have havail_pos : 0 < ((Finset.univ : Finset (Fin 3)) \ preds.image c').card := by
        have hsub_u : preds.image c' ⊆ (Finset.univ : Finset (Fin 3)) := Finset.subset_univ _
        rw [Finset.card_sdiff_of_subset hsub_u, Finset.card_fin]
        omega
      rcases Finset.card_pos.mp havail_pos with ⟨col, hcol⟩
      rw [Finset.mem_sdiff] at hcol
      let c : E3 → Fin 3 := fun x => if x = p_max then col else c' x
      refine ⟨c, ?_⟩
      intro p hpS q hqS hpq
      by_cases hp_eq : p = p_max
      · by_cases hq_eq : q = p_max
        · exfalso
          rw [hp_eq, hq_eq] at hpq
          exact adj_irrefl p_max hpq
        · have hqS' : q ∈ S' := Finset.mem_erase.mpr ⟨hq_eq, hqS⟩
          have hq_pred : q ∈ preds := Finset.mem_filter.mpr ⟨hqS', hp_eq ▸ hpq⟩
          have hcol_ne : c' q ≠ col := fun h => hcol.2 (h ▸ Finset.mem_image_of_mem c' hq_pred)
          simp only [c, if_pos hp_eq, if_neg hq_eq]
          exact hcol_ne.symm
      · by_cases hq_eq : q = p_max
        · have hpS' : p ∈ S' := Finset.mem_erase.mpr ⟨hp_eq, hpS⟩
          have hp_pred : p ∈ preds :=
            Finset.mem_filter.mpr ⟨hpS', adj_symm p p_max (hq_eq ▸ hpq)⟩
          have hcol_ne : c' p ≠ col := fun h => hcol.2 (h ▸ Finset.mem_image_of_mem c' hp_pred)
          simp only [c, if_neg hp_eq, if_pos hq_eq]
          exact hcol_ne
        · have hpS' : p ∈ S' := Finset.mem_erase.mpr ⟨hp_eq, hpS⟩
          have hqS' : q ∈ S' := Finset.mem_erase.mpr ⟨hq_eq, hqS⟩
          simp only [c, if_neg hp_eq, if_neg hq_eq]
          exact hc' p hpS' q hqS' hpq
  exact hind F.card F rfl (Finset.Subset.refl F) (fun _ _ _ hyF _ => hyF)

/-- Complete unconditional proof of Felsner-Hurtado-Noy-Streinu's affine/open-hemisphere
3-colourability theorem for ALL `k ≥ 3`: the strictly northern hemisphere arrangement subgraph
`0 < inner ℝ (n i₀) p` is properly 3-colourable. -/
lemma open_hemisphere_three_colorable {k : ℕ} {n : Fin k → E3} (hk : 3 ≤ k)
    (hlin : ∀ i j l, i ≠ j → i ≠ l → j ≠ l → LinearIndependent ℝ ![n i, n j, n l])
    (i₀ : Fin k) :
    ∃ c : E3 → Fin 3,
      ∀ p q, IsVertex n p → IsVertex n q →
        0 < inner ℝ (n i₀) p → 0 < inner ℝ (n i₀) q →
        IsArc n p q → c p ≠ c q := by
  classical
  let Vpos : Set E3 := {p : E3 | IsVertex n p ∧ 0 < inner ℝ (n i₀) p}
  have hVpos_fin : Vpos.Finite :=
    (vertices_finite hk hlin).subset (fun _ h => h.1)
  let F : Finset E3 := hVpos_fin.toFinset
  let φ : E3 → E3 := fun x => (inner ℝ (n i₀) x)⁻¹ • x
  have hφ_inj : ∀ x ∈ F, ∀ y ∈ F, φ x = φ y → x = y := by
    intro x hx y hy hφ
    rcases hVpos_fin.mem_toFinset.mp hx with ⟨hxV, hx_pos⟩
    rcases hVpos_fin.mem_toFinset.mp hy with ⟨hyV, hy_pos⟩
    rcases hxV with ⟨ix, _, _, hxi, _⟩
    rcases hyV with ⟨iy, _, _, hyi, _⟩
    have hnorm_eq : ‖φ x‖ = ‖φ y‖ := congr_arg Norm.norm hφ
    simp only [φ, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hx_pos),
      abs_of_pos (inv_pos.mpr hy_pos), hxi.1, hyi.1, mul_one] at hnorm_eq
    have hinv_eq : (inner ℝ (n i₀) x)⁻¹ = (inner ℝ (n i₀) y)⁻¹ := hnorm_eq
    calc x = (inner ℝ (n i₀) x) • φ x := (smul_inv_smul₀ (ne_of_gt hx_pos) x).symm
    _ = (inner ℝ (n i₀) y) • φ y := by rw [inv_inj.mp hinv_eq, hφ]
    _ = y := smul_inv_smul₀ (ne_of_gt hy_pos) y
  let lt : E3 → E3 → Prop := fun x y => lexLt (φ x) (φ y)
  have hunique_pred_on_circle :
      ∀ p ∈ F, ∀ m : Fin k, i₀ ≠ m → OnCircle (n m) p →
        ∀ q₁ ∈ F, ∀ q₂ ∈ F,
          OnCircle (n m) q₁ → OnCircle (n m) q₂ →
          IsArc n p q₁ → IsArc n p q₂ →
          lt q₁ p → lt q₂ p → q₁ = q₂ := by
    intro p hpF m hi0m hpm q₁ hq1F q₂ hq2F hq1m hq2m harc1 harc2 hlt1 hlt2
    rcases hVpos_fin.mem_toFinset.mp hpF with ⟨hpV, hp_pos⟩
    rcases hVpos_fin.mem_toFinset.mp hq1F with ⟨hq1V, hq1_pos⟩
    rcases hVpos_fin.mem_toFinset.mp hq2F with ⟨hq2V, hq2_pos⟩
    let u₁ : E3 := φ q₁ - φ p
    let u₂ : E3 := φ q₂ - φ p
    have hφ_i0 : ∀ x : E3, 0 < inner ℝ (n i₀) x → inner ℝ (n i₀) (φ x) = 1 := by
      intro x hx
      simp only [φ, real_inner_smul_right]
      exact inv_mul_cancel₀ (ne_of_gt hx)
    have hφ_m : ∀ x : E3, OnCircle (n m) x → inner ℝ (n m) (φ x) = 0 := by
      intro x hx
      simp only [φ, real_inner_smul_right, hx.2, mul_zero]
    have hu1_i0 : inner ℝ (n i₀) u₁ = 0 := by
      simp only [u₁, inner_sub_right, hφ_i0 q₁ hq1_pos, hφ_i0 p hp_pos, sub_self]
    have hu2_i0 : inner ℝ (n i₀) u₂ = 0 := by
      simp only [u₂, inner_sub_right, hφ_i0 q₂ hq2_pos, hφ_i0 p hp_pos, sub_self]
    have hu1_m : inner ℝ (n m) u₁ = 0 := by
      simp only [u₁, inner_sub_right, hφ_m q₁ hq1m, hφ_m p hpm, sub_self]
    have hu2_m : inner ℝ (n m) u₂ = 0 := by
      simp only [u₂, inner_sub_right, hφ_m q₂ hq2m, hφ_m p hpm, sub_self]
    rcases exists_third_index hk i₀ m with ⟨l, hi0l, hml⟩
    have hu2_ne : u₂ ≠ 0 := by
      intro h0
      have hφ_eq : φ q₂ = φ p := sub_eq_zero.mp h0
      exact harc2.1 (hφ_inj q₂ hq2F p hpF hφ_eq).symm
    have hsu2_ne : inner ℝ (n l) u₂ ≠ 0 := by
      intro h0
      exact hu2_ne (eq_zero_of_inner_three_zero (hlin i₀ m l hi0m hi0l hml) hu2_i0 hu2_m h0)
    let s₁ : ℝ := inner ℝ (n l) u₁
    let s₂ : ℝ := inner ℝ (n l) u₂
    let z : E3 := s₂ • u₁ - s₁ • u₂
    have hz_i0 : inner ℝ (n i₀) z = 0 := by
      simp only [z, inner_sub_right, real_inner_smul_right, hu1_i0, hu2_i0, mul_zero, sub_self]
    have hz_m : inner ℝ (n m) z = 0 := by
      simp only [z, inner_sub_right, real_inner_smul_right, hu1_m, hu2_m, mul_zero, sub_self]
    have hz_l : inner ℝ (n l) z = 0 := by
      simp only [z, inner_sub_right, real_inner_smul_right]
      change s₂ * s₁ - s₁ * s₂ = 0
      ring
    have hz0 : z = 0 := eq_zero_of_inner_three_zero (hlin i₀ m l hi0m hi0l hml) hz_i0 hz_m hz_l
    let lam : ℝ := s₁ / s₂
    have hu1_eq : u₁ = lam • u₂ := by
      have h1 : s₂ • u₁ = s₁ • u₂ := sub_eq_zero.mp hz0
      calc u₁ = s₂⁻¹ • (s₂ • u₁) := (inv_smul_smul₀ hsu2_ne u₁).symm
      _ = s₂⁻¹ • (s₁ • u₂) := by rw [h1]
      _ = lam • u₂ := by rw [smul_smul]; dsimp only [lam]; rw [div_eq_inv_mul]
    have hlex1 : lexLt (φ p + lam • u₂) (φ p) := by
      have hsum1 : φ p + lam • u₂ = φ q₁ := by
        rw [← hu1_eq]
        dsimp only [u₁]
        abel
      rw [hsum1]
      exact hlt1
    have hlex2 : lexLt (φ p + u₂) (φ p) := by
      have hsum2 : φ p + u₂ = φ q₂ := by dsimp only [u₂]; abel
      rw [hsum2]
      exact hlt2
    have hlam_pos : 0 < lam := pos_of_lexLt_add_smul hlex1 hlex2
    rcases lt_trichotomy lam 1 with hlt_one | hlam1 | hgt_one
    · exfalso
      have hconv : φ q₁ = (1 - lam) • φ p + lam • φ q₂ := by
        have h1 : φ q₁ = φ p + lam • (φ q₂ - φ p) := by
          calc φ q₁ = φ p + u₁ := by dsimp only [u₁]; abel
          _ = φ p + lam • u₂ := by rw [hu1_eq]
        rw [h1, smul_sub, sub_smul, one_smul]
        abel
      let a : ℝ := (1 - lam) * inner ℝ (n i₀) q₁ / inner ℝ (n i₀) p
      let b : ℝ := lam * inner ℝ (n i₀) q₁ / inner ℝ (n i₀) q₂
      have ha_pos : 0 < a := div_pos (mul_pos (by linarith) hq1_pos) hp_pos
      have hb_pos : 0 < b := div_pos (mul_pos hlam_pos hq1_pos) hq2_pos
      have hq1_comb : q₁ = a • p + b • q₂ := by
        calc q₁ = (inner ℝ (n i₀) q₁) • φ q₁ := (smul_inv_smul₀ (ne_of_gt hq1_pos) q₁).symm
        _ = (inner ℝ (n i₀) q₁) • ((1 - lam) • φ p + lam • φ q₂) := by rw [hconv]
        _ = a • p + b • q₂ := by
          rw [smul_add, smul_smul, smul_smul]
          dsimp only [φ]
          rw [smul_smul, smul_smul]
          congr 1 <;> (congr 1; dsimp only [a, b]; field_simp [ne_of_gt hp_pos, ne_of_gt hq2_pos])
      rcases harc2 with ⟨hpq2, hq2np, m2, hpm2, hq2m2, hno2⟩
      have hm2_eq : m2 = m := by
        by_contra hne_m
        rcases two_circles_antipodal hk hlin hne_m hpm2 hpm hq2m2 hq2m with heq | hneg
        · exact hpq2 heq.symm
        · exact hq2np hneg
      rw [hm2_eq] at hno2
      exact hno2 q₁ hq1V hq1m ⟨a, b, ha_pos, hb_pos, hq1_comb⟩
    · have hφ_eq : φ q₁ = φ q₂ := by
        have h : u₁ = u₂ := by rw [hu1_eq, hlam1, one_smul]
        exact sub_left_inj.mp h
      exact hφ_inj q₁ hq1F q₂ hq2F hφ_eq
    · exfalso
      have hinv_pos : 0 < lam⁻¹ := inv_pos.mpr hlam_pos
      have hinv_lt : lam⁻¹ < 1 := inv_lt_one_of_one_lt₀ hgt_one
      have hu2_eq : u₂ = lam⁻¹ • u₁ := by
        rw [hu1_eq, inv_smul_smul₀ (ne_of_gt hlam_pos)]
      have hconv : φ q₂ = (1 - lam⁻¹) • φ p + lam⁻¹ • φ q₁ := by
        have h1 : φ q₂ = φ p + lam⁻¹ • (φ q₁ - φ p) := by
          calc φ q₂ = φ p + u₂ := by dsimp only [u₂]; abel
          _ = φ p + lam⁻¹ • u₁ := by rw [hu2_eq]
        rw [h1, smul_sub, sub_smul, one_smul]
        abel
      let a : ℝ := (1 - lam⁻¹) * inner ℝ (n i₀) q₂ / inner ℝ (n i₀) p
      let b : ℝ := lam⁻¹ * inner ℝ (n i₀) q₂ / inner ℝ (n i₀) q₁
      have ha_pos : 0 < a := div_pos (mul_pos (by linarith) hq2_pos) hp_pos
      have hb_pos : 0 < b := div_pos (mul_pos hinv_pos hq2_pos) hq1_pos
      have hq2_comb : q₂ = a • p + b • q₁ := by
        calc q₂ = (inner ℝ (n i₀) q₂) • φ q₂ := (smul_inv_smul₀ (ne_of_gt hq2_pos) q₂).symm
        _ = (inner ℝ (n i₀) q₂) • ((1 - lam⁻¹) • φ p + lam⁻¹ • φ q₁) := by rw [hconv]
        _ = a • p + b • q₁ := by
          rw [smul_add, smul_smul, smul_smul]
          dsimp only [φ]
          rw [smul_smul, smul_smul]
          congr 1 <;> (congr 1; dsimp only [a, b]; field_simp [ne_of_gt hp_pos, ne_of_gt hq1_pos])
      rcases harc1 with ⟨hpq1, hq1np, m1, hpm1, hq1m1, hno1⟩
      have hm1_eq : m1 = m := by
        by_contra hne_m
        rcases two_circles_antipodal hk hlin hne_m hpm1 hpm hq1m1 hq1m with heq | hneg
        · exact hpq1 heq.symm
        · exact hq1np hneg
      rw [hm1_eq] at hno1
      exact hno1 q₂ hq2V hq2m ⟨a, b, ha_pos, hb_pos, hq2_comb⟩
  have hdeg : ∀ p ∈ F, (F.filter (fun q => IsArc n p q ∧ lt q p)).card ≤ 2 := by
    intro p hpF
    rcases hVpos_fin.mem_toFinset.mp hpF with ⟨hpV, hp_pos⟩
    rcases exists_ordered_pair_of_isVertex hpV with ⟨i₁, j₁, hij₁, hpi1, hpj1⟩
    have hi0_ne_i1 : i₀ ≠ i₁ := by
      intro h; rw [← h] at hpi1; linarith [hpi1.2]
    have hi0_ne_j1 : i₀ ≠ j₁ := by
      intro h; rw [← h] at hpj1; linarith [hpj1.2]
    let P₁ : Finset E3 := F.filter (fun q => OnCircle (n i₁) q ∧ IsArc n p q ∧ lt q p)
    let P₂ : Finset E3 := F.filter (fun q => OnCircle (n j₁) q ∧ IsArc n p q ∧ lt q p)
    have hsub : F.filter (fun q => IsArc n p q ∧ lt q p) ⊆ P₁ ∪ P₂ := by
      intro q hq
      rw [Finset.mem_filter] at hq
      rcases hq with ⟨hqF, harc, hlt⟩
      rcases harc with ⟨hpq, hqnp, m, hpm, hqm, hno⟩
      have hm_eq : m = i₁ ∨ m = j₁ := by
        by_contra hnot
        have h1 : i₁ ≠ m := fun h => hnot (Or.inl h.symm)
        have h2 : j₁ ≠ m := fun h => hnot (Or.inr h.symm)
        exact no_three_circles hlin (ne_of_lt hij₁) h1 h2 hpi1 hpj1 hpm
      rw [Finset.mem_union, Finset.mem_filter, Finset.mem_filter]
      rcases hm_eq with rfl | rfl
      · exact Or.inl ⟨hqF, hqm, ⟨hpq, hqnp, m, hpm, hqm, hno⟩, hlt⟩
      · exact Or.inr ⟨hqF, hqm, ⟨hpq, hqnp, m, hpm, hqm, hno⟩, hlt⟩
    have hP1_le : P₁.card ≤ 1 := by
      refine Finset.card_le_one.mpr ?_
      intro q₁ hq1 q₂ hq2
      rw [Finset.mem_filter] at hq1 hq2
      exact hunique_pred_on_circle p hpF i₁ hi0_ne_i1 hpi1
        q₁ hq1.1 q₂ hq2.1 hq1.2.1 hq2.2.1 hq1.2.2.1 hq2.2.2.1 hq1.2.2.2 hq2.2.2.2
    have hP2_le : P₂.card ≤ 1 := by
      refine Finset.card_le_one.mpr ?_
      intro q₁ hq1 q₂ hq2
      rw [Finset.mem_filter] at hq1 hq2
      exact hunique_pred_on_circle p hpF j₁ hi0_ne_j1 hpj1
        q₁ hq1.1 q₂ hq2.1 hq1.2.1 hq2.2.1 hq1.2.2.1 hq2.2.2.1 hq1.2.2.2 hq2.2.2.2
    calc (F.filter (fun q => IsArc n p q ∧ lt q p)).card
        ≤ (P₁ ∪ P₂).card := Finset.card_le_card hsub
      _ ≤ P₁.card + P₂.card := Finset.card_union_le P₁ P₂
      _ ≤ 1 + 1 := add_le_add hP1_le hP2_le
      _ = 2 := rfl
  rcases greedy_three_coloring_of_in_degree_le_two F (IsArc n) lt
      isArc_irrefl (fun _ _ => isArc_symm)
      (fun x => lexLt_irrefl (φ x))
      (fun _ _ _ => lexLt_trans)
      (fun x hx y hy hne => lexLt_trichotomy (fun hφ => hne (hφ_inj x hx y hy hφ)))
      hdeg with ⟨c, hc⟩
  refine ⟨c, ?_⟩
  intro p q hp hq hp_pos hq_pos harc
  exact hc p (hVpos_fin.mem_toFinset.mpr ⟨hp, hp_pos⟩)
    q (hVpos_fin.mem_toFinset.mpr ⟨hq, hq_pos⟩) harc

/-!
Layer 4: Unconditional Hemisphere Separation, Sphere-Minus-Circle 3-Colourability,
and Antipodal Equatorial Gluing Equivalence.
-/

lemma no_arc_across_equator {k : ℕ} {n : Fin k → E3} (i₀ : Fin k)
    {p q : E3} (hp_pos : 0 < inner ℝ (n i₀) p) (hq_neg : inner ℝ (n i₀) q < 0) :
    ¬ IsArc n p q := by
  rintro ⟨hpq, hqnp, m, hpm, hqm, hno⟩
  have hi0_ne_m : i₀ ≠ m := by
    intro h; rw [← h] at hpm; linarith [hpm.2]
  let a₀ : ℝ := -inner ℝ (n i₀) q
  let b₀ : ℝ := inner ℝ (n i₀) p
  have ha₀ : 0 < a₀ := by dsimp only [a₀]; linarith
  have hb₀ : 0 < b₀ := hp_pos
  let w : E3 := a₀ • p + b₀ • q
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
  let r : E3 := ‖w‖⁻¹ • w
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

/-- Deleting any single great circle `C_{i₀}` leaves a two-hemisphere arrangement subgraph
(`¬ OnCircle (n i₀) p`) that is unconditionally 3-colourable for every `k ≥ 3`. -/
lemma sphere_minus_circle_three_colorable {k : ℕ} {n : Fin k → E3} (hk : 3 ≤ k)
    (hlin : ∀ i j l, i ≠ j → i ≠ l → j ≠ l → LinearIndependent ℝ ![n i, n j, n l])
    (i₀ : Fin k) :
    ∃ c : E3 → Fin 3,
      ∀ p q, IsVertex n p → IsVertex n q →
        ¬ OnCircle (n i₀) p → ¬ OnCircle (n i₀) q →
        IsArc n p q → c p ≠ c q := by
  classical
  rcases open_hemisphere_three_colorable hk hlin i₀ with ⟨c_pos, hc_pos⟩
  refine ⟨fun x => if 0 < inner ℝ (n i₀) x then c_pos x else c_pos (-x), ?_⟩
  intro p q hp hq hnp0 hnq0 harc
  have hp_ne0 : inner ℝ (n i₀) p ≠ 0 := by
    rcases hp with ⟨i, _, _, hpi, _⟩
    exact fun h0 => hnp0 ⟨hpi.1, h0⟩
  have hq_ne0 : inner ℝ (n i₀) q ≠ 0 := by
    rcases hq with ⟨i, _, _, hqi, _⟩
    exact fun h0 => hnq0 ⟨hqi.1, h0⟩
  by_cases hp_pos : 0 < inner ℝ (n i₀) p
  · by_cases hq_pos : 0 < inner ℝ (n i₀) q
    · simp only [if_pos hp_pos, if_pos hq_pos]
      exact hc_pos p q hp hq hp_pos hq_pos harc
    · have hq_neg : inner ℝ (n i₀) q < 0 := lt_of_le_of_ne (le_of_not_gt hq_pos) hq_ne0
      exact absurd harc (no_arc_across_equator i₀ hp_pos hq_neg)
  · have hp_neg : inner ℝ (n i₀) p < 0 := lt_of_le_of_ne (le_of_not_gt hp_pos) hp_ne0
    by_cases hq_pos : 0 < inner ℝ (n i₀) q
    · exact absurd (isArc_symm harc) (no_arc_across_equator i₀ hq_pos hp_neg)
    · have hq_neg : inner ℝ (n i₀) q < 0 := lt_of_le_of_ne (le_of_not_gt hq_pos) hq_ne0
      have hnp_pos : 0 < inner ℝ (n i₀) (-p) := by rw [inner_neg_right]; linarith
      have hnq_pos : 0 < inner ℝ (n i₀) (-q) := by rw [inner_neg_right]; linarith
      simp only [if_neg hp_pos, if_neg hq_pos]
      exact hc_pos (-p) (-q) (isVertex_neg hp) (isVertex_neg hq) hnp_pos hnq_pos (isArc_neg harc)

lemma three_colorable_of_closed_hemisphere_pair {k : ℕ} {n : Fin k → E3} (i₀ : Fin k)
    {c_N c_S : E3 → Fin 3}
    (hN : ∀ p q, IsVertex n p → IsVertex n q →
      0 ≤ inner ℝ (n i₀) p → 0 ≤ inner ℝ (n i₀) q → IsArc n p q → c_N p ≠ c_N q)
    (hS : ∀ p q, IsVertex n p → IsVertex n q →
      0 ≤ inner ℝ (n i₀) p → 0 ≤ inner ℝ (n i₀) q → IsArc n p q → c_S p ≠ c_S q)
    (heq_antipodal : ∀ p, IsVertex n p → OnCircle (n i₀) p → c_S p = c_N (-p)) :
    ∃ c : E3 → Fin 3, ∀ p q, IsVertex n p → IsVertex n q → IsArc n p q → c p ≠ c q := by
  classical
  let c : E3 → Fin 3 := fun x => if 0 ≤ inner ℝ (n i₀) x then c_N x else c_S (-x)
  refine ⟨c, ?_⟩
  intro p q hp hq harc
  rcases hp with ⟨ip, jp, hijp, hpip, hpjp⟩
  have hp_norm : ‖p‖ = 1 := hpip.1
  have hpV : IsVertex n p := ⟨ip, jp, hijp, hpip, hpjp⟩
  by_cases hp0 : 0 ≤ inner ℝ (n i₀) p
  · by_cases hq0 : 0 ≤ inner ℝ (n i₀) q
    · simp only [c, if_pos hp0, if_pos hq0]
      exact hN p q hpV hq hp0 hq0 harc
    · have hq_neg : inner ℝ (n i₀) q < 0 := lt_of_not_ge hq0
      rcases lt_or_eq_of_le hp0 with hp_pos | hp_eq0
      · exact absurd harc (no_arc_across_equator i₀ hp_pos hq_neg)
      · have hp_on0 : OnCircle (n i₀) p := ⟨hp_norm, hp_eq0.symm⟩
        have hnp_on0 : OnCircle (n i₀) (-p) := onCircle_neg hp_on0
        have hnp_ge : 0 ≤ inner ℝ (n i₀) (-p) := by
          rw [inner_neg_right, ← hp_eq0]; norm_num
        have hnq_ge : 0 ≤ inner ℝ (n i₀) (-q) := by
          rw [inner_neg_right]; linarith
        have hsync : c_N p = c_S (-p) := by
          have h1 := heq_antipodal (-p) (isVertex_neg hpV) hnp_on0
          rw [neg_neg] at h1
          exact h1.symm
        simp only [c, if_pos hp0, if_neg hq0, hsync]
        exact hS (-p) (-q) (isVertex_neg hpV) (isVertex_neg hq) hnp_ge hnq_ge (isArc_neg harc)
  · have hp_neg : inner ℝ (n i₀) p < 0 := lt_of_not_ge hp0
    by_cases hq0 : 0 ≤ inner ℝ (n i₀) q
    · rcases hq with ⟨iq, jq, hijq, hqiq, hqjq⟩
      have hq_norm : ‖q‖ = 1 := hqiq.1
      have hqV : IsVertex n q := ⟨iq, jq, hijq, hqiq, hqjq⟩
      rcases lt_or_eq_of_le hq0 with hq_pos | hq_eq0
      · exact absurd (isArc_symm harc) (no_arc_across_equator i₀ hq_pos hp_neg)
      · have hq_on0 : OnCircle (n i₀) q := ⟨hq_norm, hq_eq0.symm⟩
        have hnq_on0 : OnCircle (n i₀) (-q) := onCircle_neg hq_on0
        have hnp_ge : 0 ≤ inner ℝ (n i₀) (-p) := by
          rw [inner_neg_right]; linarith
        have hnq_ge : 0 ≤ inner ℝ (n i₀) (-q) := by
          rw [inner_neg_right, ← hq_eq0]; norm_num
        have hsync : c_N q = c_S (-q) := by
          have h1 := heq_antipodal (-q) (isVertex_neg hqV) hnq_on0
          rw [neg_neg] at h1
          exact h1.symm
        simp only [c, if_neg hp0, if_pos hq0, hsync]
        exact hS (-p) (-q) (isVertex_neg hpV) (isVertex_neg hqV) hnp_ge hnq_ge (isArc_neg harc)
    · have hq_neg : inner ℝ (n i₀) q < 0 := lt_of_not_ge hq0
      have hnp_ge : 0 ≤ inner ℝ (n i₀) (-p) := by rw [inner_neg_right]; linarith
      have hnq_ge : 0 ≤ inner ℝ (n i₀) (-q) := by rw [inner_neg_right]; linarith
      simp only [c, if_neg hp0, if_neg hq0]
      exact hS (-p) (-q) (isVertex_neg hpV) (isVertex_neg hq) hnp_ge hnq_ge (isArc_neg harc)

/-!
Layer 5: Clean two-stage pipeline reduction for k >= 5 (after unconditionally settling k = 3,
k = 4, and open-hemisphere / sphere-minus-circle 3-colourability for all k >= 3).
- H1 is the true closed-hemisphere (projective disk) 3-colourability theorem for k >= 5.
- H2 is antipodal equatorial synchronization of closed-hemisphere 3-colourings along V_0.
-/

/-- Closed-hemisphere (projective disk) arrangement 3-colourability for `k ≥ 5`
(Felsner-Hurtado-Noy-Streinu): for every arrangement of `k ≥ 5` great circles in general
position and every equatorial circle `i₀`, the closed northern hemisphere subgraph
(`0 ≤ inner ℝ (n i₀) p`) admits a proper 3-colouring. -/
def H1 : Prop :=
  ∀ (k : ℕ) (n : Fin k → EuclideanSpace ℝ (Fin 3)), 5 ≤ k →
    (∀ i j l, i ≠ j → i ≠ l → j ≠ l → LinearIndependent ℝ ![n i, n j, n l]) →
    ∀ i₀ : Fin k,
      ∃ c_N : EuclideanSpace ℝ (Fin 3) → Fin 3,
        ∀ p q, IsVertex n p → IsVertex n q →
          0 ≤ inner ℝ (n i₀) p → 0 ≤ inner ℝ (n i₀) q →
          IsArc n p q → c_N p ≠ c_N q

/-- Antipodal equatorial synchronization of closed-hemisphere 3-colourings for `k ≥ 5`:
whenever the closed northern hemisphere `0 ≤ inner ℝ (n i₀) p` admits a proper 3-colouring,
it admits a compatible pair of closed-hemisphere 3-colourings `c_N, c_S` agreeing antipodally
(`c_S p = c_N (-p)`) along all vertices on the equator `OnCircle (n i₀) p`. -/
def H2 : Prop :=
  ∀ (k : ℕ) (n : Fin k → EuclideanSpace ℝ (Fin 3)), 5 ≤ k →
    (∀ i j l, i ≠ j → i ≠ l → j ≠ l → LinearIndependent ℝ ![n i, n j, n l]) →
    ∀ i₀ : Fin k,
      (∃ c₀ : EuclideanSpace ℝ (Fin 3) → Fin 3,
        ∀ p q, IsVertex n p → IsVertex n q →
          0 ≤ inner ℝ (n i₀) p → 0 ≤ inner ℝ (n i₀) q →
          IsArc n p q → c₀ p ≠ c₀ q) →
      ∃ c_N c_S : EuclideanSpace ℝ (Fin 3) → Fin 3,
        (∀ p q, IsVertex n p → IsVertex n q →
          0 ≤ inner ℝ (n i₀) p → 0 ≤ inner ℝ (n i₀) q →
          IsArc n p q → c_N p ≠ c_N q) ∧
        (∀ p q, IsVertex n p → IsVertex n q →
          0 ≤ inner ℝ (n i₀) p → 0 ≤ inner ℝ (n i₀) q →
          IsArc n p q → c_S p ≠ c_S q) ∧
        (∀ p, IsVertex n p → OnCircle (n i₀) p → c_S p = c_N (-p))

theorem main :
    H1 → H2 → type_of% @OMA.S_opg_3_colourability_of_arrangements_of_great_circles.main := by
  intro hH1 hH2 k n hk3 hlin
  by_cases hk4 : k ≤ 4
  · exact three_colorable_of_k_le_four hk3 hk4 hlin
  · have hk5 : 5 ≤ k := by omega
    let i₀ : Fin k := ⟨0, by omega⟩
    have hex := hH1 k n hk5 hlin i₀
    rcases hH2 k n hk5 hlin i₀ hex with ⟨c_N, c_S, hN, hS, hsync⟩
    exact three_colorable_of_closed_hemisphere_pair i₀ hN hS hsync

end OMA.R_opg_3_colourability_of_arrangements_of_great_circles_R1
