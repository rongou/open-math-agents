import OMAStatements.S_mo_168954

-- Problem mo-168954 (MathOverflow question 168954): does every infinite regular, connected,
-- locally connected space without cut points have a base of connected open sets whose
-- complements are connected?
-- Upstream: statements/mo-168954.lean (declaration OMA.S_mo_168954.main)

/-!
The answer is no, and `OMA.S_mo_168954.main` states exactly that. A negative answer was given on
MathOverflow (https://mathoverflow.net/a/365747, 2020) with a one-dimensional subspace of the plane
made of loops through a point `p` joined by short arcs near `p`. This file formalizes a counterexample
built on the same idea, with a planar region in place of the curves so that all connectedness
proofs reduce to convexity and to segments from the origin.

The space is `S = {0} ∪ W ⊆ ℝ × ℝ` (sup metric), where `W` is the open set of points `(x, y)` with
`0 < x`, `0 < y` and either `x ^ 2 < y` (a cusp at the origin) or
`(2 n + 2) y < x < (2 n + 3) y` for some natural `n` (an open sector, a tooth).

* `S` is star-shaped about `0` (`S_smul`), hence connected, and its small balls about `0` are
  connected; around the points of the open set `W` small balls are convex. So `S` is locally
  connected (`S_locallyConnected`).
* `S \ {0} = W` is connected: every point of `W` is joined along its ray to the convex cusp
  (`W_preconnected`). For `q ∈ W`, `S \ {q}` is connected: a point behind `q` on the ray through
  `q` is first moved inside a small ball and then joined to `0` along another ray
  (`S_diff_preconnected`). So `S` has no cut point (`S_noCut`).
* If `U` is open, contains `0` and lies in the ball of radius `1/2`, then `U` contains a ball of
  some radius `δ` about `0`. For `n` large, the points of `S` on the line `x = (2 n + 3) y` other
  than `0` lie in the cusp, hence within `δ` of `0`, hence in `U` (`line_mem_ball`). So the two
  open half planes of that line cover the complement of `U`, and both meet it (in the far points
  `(3/4, ·)` of the teeth `n + 1` and `0`): the complement of `U` is not connected (`S_noBasis`).
-/

namespace MO168954

open Set Topology

/-- The open planar region: a parabolic cusp at the origin together with infinitely many
open sectors (teeth) of slopes in `(1/(2n+3), 1/(2n+2))`. -/
def W : Set (ℝ × ℝ) :=
  {q | 0 < q.1 ∧ 0 < q.2 ∧
    (q.1 ^ 2 < q.2 ∨ ∃ n : ℕ, (2 * (n : ℝ) + 2) * q.2 < q.1 ∧ q.1 < (2 * (n : ℝ) + 3) * q.2)}

/-- The counterexample space (as a subset of the plane). -/
def S : Set (ℝ × ℝ) := {q | q = 0 ∨ q ∈ W}

/-- The cusp region. -/
def R0 : Set (ℝ × ℝ) := {q | q.1 ∈ Ioi (0 : ℝ) ∧ q.1 ^ 2 < q.2}

/-- The segment from the origin to `z`. -/
def ray (z : ℝ × ℝ) : Set (ℝ × ℝ) := (fun θ : ℝ => θ • z) '' Icc (0 : ℝ) 1

lemma W_open : IsOpen W := by
  have h : W = {q : ℝ × ℝ | 0 < q.1} ∩ ({q | 0 < q.2} ∩ ({q | q.1 ^ 2 < q.2} ∪
      ⋃ n : ℕ, ({q | (2 * (n : ℝ) + 2) * q.2 < q.1} ∩ {q | q.1 < (2 * (n : ℝ) + 3) * q.2}))) := by
    ext q
    simp [W]
  rw [h]
  refine (isOpen_lt continuous_const continuous_fst).inter
    ((isOpen_lt continuous_const continuous_snd).inter
      (IsOpen.union (isOpen_lt (by fun_prop) (by fun_prop))
        (isOpen_iUnion fun n => (isOpen_lt (by fun_prop) (by fun_prop)).inter
          (isOpen_lt (by fun_prop) (by fun_prop)))))

lemma zero_notMem_W : (0 : ℝ × ℝ) ∉ W := by
  intro h
  have := h.1
  simp at this

lemma zero_mem_S : (0 : ℝ × ℝ) ∈ S := Or.inl rfl

lemma W_subset_S : W ⊆ S := fun _ h => Or.inr h

lemma W_smul {q : ℝ × ℝ} (hq : q ∈ W) {θ : ℝ} (h0 : 0 < θ) (h1 : θ ≤ 1) : θ • q ∈ W := by
  obtain ⟨hx, hy, h⟩ := hq
  refine ⟨?_, ?_, ?_⟩
  · simpa using mul_pos h0 hx
  · simpa using mul_pos h0 hy
  · rcases h with h | ⟨n, hn1, hn2⟩
    · left
      simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
      have h2 : θ * q.1 ^ 2 < θ * q.2 := mul_lt_mul_of_pos_left h h0
      have h3 : θ * (θ * q.1 ^ 2) ≤ 1 * (θ * q.1 ^ 2) :=
        mul_le_mul_of_nonneg_right h1 (by positivity)
      nlinarith
    · right
      refine ⟨n, ?_, ?_⟩
      · simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
        have := mul_lt_mul_of_pos_left hn1 h0
        nlinarith
      · simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
        have := mul_lt_mul_of_pos_left hn2 h0
        nlinarith

lemma S_smul {q : ℝ × ℝ} (hq : q ∈ S) {θ : ℝ} (hθ : θ ∈ Icc (0 : ℝ) 1) : θ • q ∈ S := by
  rcases hq with rfl | hq
  · left; simp
  · rcases hθ.1.eq_or_lt with h | h
    · left; rw [← h]; simp
    · exact Or.inr (W_smul hq h hθ.2)

lemma ray_subset_S {z : ℝ × ℝ} (hz : z ∈ S) : ray z ⊆ S := by
  rintro _ ⟨θ, hθ, rfl⟩
  exact S_smul hz hθ

lemma zero_mem_ray (z : ℝ × ℝ) : (0 : ℝ × ℝ) ∈ ray z :=
  ⟨0, ⟨le_rfl, zero_le_one⟩, by simp⟩

lemma self_mem_ray (z : ℝ × ℝ) : z ∈ ray z :=
  ⟨1, ⟨zero_le_one, le_rfl⟩, by simp⟩

lemma ray_preconnected (z : ℝ × ℝ) : IsPreconnected (ray z) :=
  isPreconnected_Icc.image _ (by fun_prop)

lemma S_preconnected : IsPreconnected S :=
  isPreconnected_of_forall 0 fun z hz =>
    ⟨ray z, ray_subset_S hz, zero_mem_ray z, self_mem_ray z, ray_preconnected z⟩

lemma R0_subset_W : R0 ⊆ W := by
  rintro q ⟨h1, h2⟩
  have h1' : 0 < q.1 := h1
  exact ⟨h1', lt_trans (by positivity) h2, Or.inl h2⟩

lemma R0_preconnected : IsPreconnected R0 := by
  have h : ConvexOn ℝ (Ioi (0 : ℝ)) (fun x : ℝ => x ^ 2) :=
    (convexOn_pow 2).subset Ioi_subset_Ici_self (convex_Ioi 0)
  have h2 : Convex ℝ {p : ℝ × ℝ | p.1 ∈ Ioi (0 : ℝ) ∧ (fun x : ℝ => x ^ 2) p.1 < p.2} :=
    h.convex_strict_epigraph
  exact h2.isPreconnected

lemma c0_mem_R0 : ((1 / 2 : ℝ), (1 / 2 : ℝ)) ∈ R0 := by
  constructor
  · show (0 : ℝ) < 1 / 2
    norm_num
  · show ((1 / 2 : ℝ)) ^ 2 < 1 / 2
    norm_num

lemma W_preconnected : IsPreconnected W := by
  refine isPreconnected_of_forall ((1 / 2 : ℝ), (1 / 2 : ℝ)) fun z hz => ?_
  obtain ⟨hx, hy, -⟩ := id hz
  set θ0 : ℝ := z.2 / (z.1 ^ 2 + z.2) with hθ0
  have hden : 0 < z.1 ^ 2 + z.2 := by positivity
  have hθpos : 0 < θ0 := div_pos hy hden
  have hmul : θ0 * (z.1 ^ 2 + z.2) = z.2 := div_mul_cancel₀ _ hden.ne'
  have hθle : θ0 ≤ 1 := by
    rw [hθ0, div_le_one hden]
    nlinarith [sq_nonneg z.1]
  have hθz : θ0 • z ∈ R0 := by
    constructor
    · show 0 < (θ0 • z).1
      simpa using mul_pos hθpos hx
    · simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
      have h1 : θ0 * z.1 ^ 2 < z.2 := by nlinarith [mul_pos hθpos hy]
      have h2 : θ0 * (θ0 * z.1 ^ 2) < θ0 * z.2 := mul_lt_mul_of_pos_left h1 hθpos
      nlinarith
  refine ⟨R0 ∪ (fun θ : ℝ => θ • z) '' Icc θ0 1, ?_, Or.inl c0_mem_R0,
    Or.inr ⟨1, ⟨hθle, le_rfl⟩, by simp⟩, ?_⟩
  · rintro q (hq | ⟨θ, hθ, rfl⟩)
    · exact R0_subset_W hq
    · exact W_smul hz (lt_of_lt_of_le hθpos hθ.1) hθ.2
  · exact IsPreconnected.union (θ0 • z) hθz ⟨θ0, ⟨le_rfl, hθle⟩, rfl⟩ R0_preconnected
      (isPreconnected_Icc.image _ (by fun_prop))

lemma c0_mem_W : ((1 / 2 : ℝ), (1 / 2 : ℝ)) ∈ W := R0_subset_W c0_mem_R0

/-- Removing a point of `W` does not disconnect `S`. -/
lemma S_diff_preconnected {q : ℝ × ℝ} (hq : q ∈ W) : IsPreconnected (S \ {q}) := by
  refine isPreconnected_of_forall 0 fun z hz => ?_
  obtain ⟨hzS, hzq⟩ := hz
  have hzq' : z ≠ q := hzq
  by_cases hqr : q ∈ ray z
  · -- `q` lies on the segment from `0` to `z`: go around it
    obtain ⟨θ, hθ, hθq⟩ := hqr
    have hθq' : θ • z = q := hθq
    have hzW : z ∈ W := by
      rcases hzS with rfl | h
      · exfalso
        apply zero_notMem_W
        have : q = 0 := by rw [← hθq']; simp
        rw [← this]; exact hq
      · exact h
    have hθpos : 0 < θ := by
      rcases hθ.1.eq_or_lt with h | h
      · exfalso
        apply zero_notMem_W
        have : q = 0 := by rw [← hθq', ← h]; simp
        rw [← this]; exact hq
      · exact h
    obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp (W_open.inter isOpen_compl_singleton) z
      ⟨hzW, hzq'⟩
    set z' : ℝ × ℝ := (z.1, z.2 + ε / 2) with hz'
    have hz'ball : z' ∈ Metric.ball z ε := by
      rw [Metric.mem_ball, Prod.dist_eq]
      simp only [hz', Real.dist_eq]
      have : |z.2 + ε / 2 - z.2| = ε / 2 := by
        rw [show z.2 + ε / 2 - z.2 = ε / 2 by ring, abs_of_pos (by linarith)]
      rw [this]
      simp
      linarith
    have hz'W : z' ∈ W := (hball hz'ball).1
    have hqz' : q ∉ ray z' := by
      rintro ⟨θ', -, hθ'q⟩
      have hθ'q' : θ' • z' = q := hθ'q
      have e1 : θ' * z.1 = θ * z.1 := by
        have := congrArg Prod.fst (hθ'q'.trans hθq'.symm)
        simpa [hz'] using this
      have e2 : θ' * (z.2 + ε / 2) = θ * z.2 := by
        have := congrArg Prod.snd (hθ'q'.trans hθq'.symm)
        simpa [hz'] using this
      have hx : 0 < z.1 := hzW.1
      have e3 : θ' = θ := mul_right_cancel₀ hx.ne' e1
      rw [e3] at e2
      have : θ * (ε / 2) = 0 := by linarith
      have : 0 < θ * (ε / 2) := by positivity
      linarith
    refine ⟨Metric.ball z ε ∪ ray z', ?_, Or.inr (zero_mem_ray z'),
      Or.inl (Metric.mem_ball_self hε), ?_⟩
    · rintro w (hw | hw)
      · exact ⟨W_subset_S (hball hw).1, (hball hw).2⟩
      · refine ⟨ray_subset_S (W_subset_S hz'W) hw, ?_⟩
        rintro rfl
        exact hqz' hw
    · exact IsPreconnected.union z' hz'ball (self_mem_ray z') (convex_ball z ε).isPreconnected
        (ray_preconnected z')
  · refine ⟨ray z, ?_, zero_mem_ray z, self_mem_ray z, ray_preconnected z⟩
    intro w hw
    refine ⟨ray_subset_S hzS hw, ?_⟩
    rintro rfl
    exact hqr hw

lemma image_compl_singleton (x : ↥S) :
    (Subtype.val '' ({x}ᶜ : Set ↥S) : Set (ℝ × ℝ)) = S \ {(x : ℝ × ℝ)} := by
  ext q
  constructor
  · rintro ⟨y, hy, rfl⟩
    exact ⟨y.2, fun h => hy (Subtype.ext h)⟩
  · rintro ⟨hq, hne⟩
    exact ⟨⟨q, hq⟩, fun h => hne (congrArg Subtype.val h), rfl⟩

instance : Nontrivial ↥S :=
  ⟨⟨⟨0, zero_mem_S⟩, ⟨((1 / 2 : ℝ), (1 / 2 : ℝ)), W_subset_S c0_mem_W⟩, by
    intro h
    have := congrArg (fun x : ↥S => (x : ℝ × ℝ).1) h
    norm_num at this⟩⟩

lemma S_noCut (x : ↥S) : IsConnected ({x}ᶜ : Set ↥S) := by
  refine ⟨?_, ?_⟩
  · obtain ⟨y, hy⟩ := exists_ne x
    exact ⟨y, hy⟩
  · rw [← IsInducing.subtypeVal.isPreconnected_image, image_compl_singleton]
    rcases x.2 with h | h
    · have : S \ {(x : ℝ × ℝ)} = W := by
        rw [h]
        ext q
        constructor
        · rintro ⟨hq | hq, hne⟩
          · exact absurd hq hne
          · exact hq
        · intro hq
          refine ⟨W_subset_S hq, ?_⟩
          rintro rfl
          exact zero_notMem_W hq
      rw [this]
      exact W_preconnected
    · exact S_diff_preconnected h

lemma S_ball_zero_preconnected (ε : ℝ) : IsPreconnected (S ∩ Metric.ball (0 : ℝ × ℝ) ε) := by
  refine isPreconnected_of_forall 0 fun z hz => ?_
  have h0 : (0 : ℝ × ℝ) ∈ Metric.ball (0 : ℝ × ℝ) ε := by
    have : 0 < ε := lt_of_le_of_lt dist_nonneg (Metric.mem_ball.mp hz.2)
    exact Metric.mem_ball_self this
  refine ⟨ray z, ?_, zero_mem_ray z, self_mem_ray z, ray_preconnected z⟩
  rintro _ ⟨θ, hθ, rfl⟩
  exact ⟨S_smul hz.1 hθ, (convex_ball (0 : ℝ × ℝ) ε).smul_mem_of_zero_mem h0 hz.2 hθ⟩

instance S_locallyConnected : LocallyConnectedSpace ↥S := by
  rw [locallyConnectedSpace_iff_connected_subsets]
  intro x U hU
  obtain ⟨u, hu, huU⟩ := mem_nhds_subtype S x U |>.mp hU
  obtain ⟨ε, hε, hεu⟩ := Metric.mem_nhds_iff.mp hu
  rcases x.2 with h | h
  · refine ⟨Subtype.val ⁻¹' Metric.ball (x : ℝ × ℝ) ε,
      continuous_subtype_val.continuousAt (Metric.ball_mem_nhds _ hε), ?_,
      fun y hy => huU (hεu hy)⟩
    rw [← IsInducing.subtypeVal.isPreconnected_image, Subtype.image_preimage_coe, h]
    exact S_ball_zero_preconnected ε
  · obtain ⟨ε', hε', hε'W⟩ := Metric.isOpen_iff.mp W_open _ h
    refine ⟨Subtype.val ⁻¹' Metric.ball (x : ℝ × ℝ) (min ε ε'),
      continuous_subtype_val.continuousAt (Metric.ball_mem_nhds _ (lt_min hε hε')), ?_,
      fun y hy => huU (hεu (Metric.ball_subset_ball (min_le_left _ _) hy))⟩
    rw [← IsInducing.subtypeVal.isPreconnected_image, Subtype.image_preimage_coe]
    have : S ∩ Metric.ball (x : ℝ × ℝ) (min ε ε') = Metric.ball (x : ℝ × ℝ) (min ε ε') :=
      inter_eq_self_of_subset_right fun y hy =>
        W_subset_S (hε'W (Metric.ball_subset_ball (min_le_right _ _) hy))
    rw [this]
    exact (convex_ball _ _).isPreconnected

instance : ConnectedSpace ↥S := Subtype.connectedSpace ⟨⟨0, zero_mem_S⟩, S_preconnected⟩

instance : Infinite ↥S := PreconnectedSpace.infinite

/-- The far point of the tooth with index `n + 1`. -/
lemma far1_mem_W (n : ℕ) : ((3 / 4 : ℝ), 3 / (8 * (n : ℝ) + 18)) ∈ W := by
  have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  have hd : (0 : ℝ) < 8 * (n : ℝ) + 18 := by linarith
  refine ⟨by norm_num, by positivity, Or.inr ⟨n + 1, ?_, ?_⟩⟩
  · show (2 * ((n + 1 : ℕ) : ℝ) + 2) * (3 / (8 * (n : ℝ) + 18)) < 3 / 4
    rw [← mul_div_assoc, div_lt_iff₀ hd]
    push_cast
    nlinarith
  · show (3 / 4 : ℝ) < (2 * ((n + 1 : ℕ) : ℝ) + 3) * (3 / (8 * (n : ℝ) + 18))
    rw [← mul_div_assoc, lt_div_iff₀ hd]
    push_cast
    nlinarith

/-- A far point of the tooth with index `0`. -/
lemma far2_mem_W : ((3 / 4 : ℝ), (3 / 10 : ℝ)) ∈ W := by
  refine ⟨by norm_num, by norm_num, Or.inr ⟨0, ?_, ?_⟩⟩
  · show (2 * ((0 : ℕ) : ℝ) + 2) * (3 / 10 : ℝ) < 3 / 4
    norm_num
  · show (3 / 4 : ℝ) < (2 * ((0 : ℕ) : ℝ) + 3) * (3 / 10 : ℝ)
    norm_num

lemma far_notMem_ball (y : ℝ) : ((3 / 4 : ℝ), y) ∉ Metric.ball (0 : ℝ × ℝ) (1 / 2) := by
  intro h
  rw [Metric.mem_ball, Prod.dist_eq] at h
  have h1 : dist (3 / 4 : ℝ) 0 < 1 / 2 := lt_of_le_of_lt (le_max_left _ _) h
  rw [Real.dist_eq] at h1
  norm_num at h1

/-- A point of `W` on the line `x = (2n+3) y` is close to the origin. -/
lemma line_mem_ball {q : ℝ × ℝ} (hq : q ∈ W) (n : ℕ) (hl : q.1 = (2 * (n : ℝ) + 3) * q.2)
    {δ : ℝ} (hδ : 1 < δ * (2 * (n : ℝ) + 3)) : q ∈ Metric.ball (0 : ℝ × ℝ) δ := by
  obtain ⟨hx, hy, h⟩ := hq
  have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  have hsq : q.1 ^ 2 < q.2 := by
    rcases h with h | ⟨m, hm1, hm2⟩
    · exact h
    · exfalso
      rw [hl] at hm1 hm2
      have h1 : (2 * (m : ℝ) + 2) < 2 * (n : ℝ) + 3 := lt_of_mul_lt_mul_right hm1 hy.le
      have h2 : 2 * (n : ℝ) + 3 < 2 * (m : ℝ) + 3 := lt_of_mul_lt_mul_right hm2 hy.le
      have h1' : 2 * m + 2 < 2 * n + 3 := by exact_mod_cast h1
      have h2' : 2 * n + 3 < 2 * m + 3 := by exact_mod_cast h2
      omega
  have hδpos : 0 < δ := by
    by_contra hneg
    have hneg' : δ ≤ 0 := not_lt.mp hneg
    nlinarith
  have hx' : q.1 < δ := by
    -- q.1 ^ 2 < q.2 and q.1 = (2n+3) q.2 give q.1 (2n+3) < 1
    have h3 : q.1 * (q.1 * (2 * (n : ℝ) + 3)) < q.1 * 1 := by
      have : q.1 ^ 2 * (2 * (n : ℝ) + 3) < q.2 * (2 * (n : ℝ) + 3) :=
        mul_lt_mul_of_pos_right hsq (by linarith)
      nlinarith
    have h4 : q.1 * (2 * (n : ℝ) + 3) < 1 := lt_of_mul_lt_mul_left h3 hx.le
    by_contra hge
    have hge' : δ ≤ q.1 := not_lt.mp hge
    have : δ * (2 * (n : ℝ) + 3) ≤ q.1 * (2 * (n : ℝ) + 3) :=
      mul_le_mul_of_nonneg_right hge' (by linarith)
    linarith
  have hy' : q.2 < δ := by nlinarith
  rw [Metric.mem_ball, Prod.dist_eq, max_lt_iff, Real.dist_eq, Real.dist_eq]
  simp only [Prod.fst_zero, Prod.snd_zero, sub_zero]
  exact ⟨by rwa [abs_of_pos hx], by rwa [abs_of_pos hy]⟩

/-- No topological basis of `S` consists of sets with preconnected complements. -/
lemma S_noBasis (B : Set (Set ↥S)) (hB : TopologicalSpace.IsTopologicalBasis B)
    (hBc : ∀ U ∈ B, IsPreconnected U ∧ IsPreconnected Uᶜ) : False := by
  set p0 : ↥S := ⟨0, zero_mem_S⟩ with hp0
  have hO : IsOpen (Subtype.val ⁻¹' Metric.ball (0 : ℝ × ℝ) (1 / 2) : Set ↥S) :=
    Metric.isOpen_ball.preimage continuous_subtype_val
  have hp0O : p0 ∈ (Subtype.val ⁻¹' Metric.ball (0 : ℝ × ℝ) (1 / 2) : Set ↥S) := by
    show (0 : ℝ × ℝ) ∈ Metric.ball (0 : ℝ × ℝ) (1 / 2)
    exact Metric.mem_ball_self (by norm_num)
  obtain ⟨U, hUB, hp0U, hUO⟩ := hB.exists_subset_of_mem_open hp0O hO
  have hUopen : IsOpen U := hB.isOpen hUB
  obtain ⟨u, hu, huU⟩ := (mem_nhds_subtype S p0 U).mp (hUopen.mem_nhds hp0U)
  obtain ⟨δ, hδ, hδu⟩ := Metric.mem_nhds_iff.mp hu
  obtain ⟨n, hn⟩ := exists_nat_gt (1 / δ)
  have hδn : 1 < δ * (2 * (n : ℝ) + 3) := by
    have h1 : 1 < δ * (n : ℝ) := by
      have := (div_lt_iff₀ hδ).mp hn
      linarith
    have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    nlinarith
  have hpre := (hBc U hUB).2
  set u1 : Set ↥S := Subtype.val ⁻¹' {q : ℝ × ℝ | (2 * (n : ℝ) + 3) * q.2 < q.1} with hu1
  set v1 : Set ↥S := Subtype.val ⁻¹' {q : ℝ × ℝ | q.1 < (2 * (n : ℝ) + 3) * q.2} with hv1
  have hu1o : IsOpen u1 :=
    (isOpen_lt (by fun_prop) (by fun_prop)).preimage continuous_subtype_val
  have hv1o : IsOpen v1 :=
    (isOpen_lt (by fun_prop) (by fun_prop)).preimage continuous_subtype_val
  have hcov : Uᶜ ⊆ u1 ∪ v1 := by
    intro x hx
    rcases lt_trichotomy ((2 * (n : ℝ) + 3) * (x : ℝ × ℝ).2) (x : ℝ × ℝ).1 with h | h | h
    · exact Or.inl h
    · exfalso
      apply hx
      rcases x.2 with h0 | hW
      · have : x = p0 := Subtype.ext h0
        rw [this]; exact hp0U
      · exact huU (hδu (line_mem_ball hW n h.symm hδn))
    · exact Or.inr h
  have hne1 : (Uᶜ ∩ u1).Nonempty := by
    refine ⟨⟨((3 / 4 : ℝ), 3 / (8 * (n : ℝ) + 18)), W_subset_S (far1_mem_W n)⟩, ?_, ?_⟩
    · intro h
      exact far_notMem_ball _ (hUO h)
    · have hW := far1_mem_W n
      obtain ⟨-, hy, -⟩ := id hW
      have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
      have hd : (0 : ℝ) < 8 * (n : ℝ) + 18 := by linarith
      show (2 * (n : ℝ) + 3) * (3 / (8 * (n : ℝ) + 18)) < 3 / 4
      rw [← mul_div_assoc, div_lt_iff₀ hd]
      nlinarith
  have hne2 : (Uᶜ ∩ v1).Nonempty := by
    refine ⟨⟨((3 / 4 : ℝ), (3 / 10 : ℝ)), W_subset_S far2_mem_W⟩, ?_, ?_⟩
    · intro h
      exact far_notMem_ball _ (hUO h)
    · have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
      show (3 / 4 : ℝ) < (2 * (n : ℝ) + 3) * (3 / 10)
      nlinarith
  obtain ⟨x, -, hx1, hx2⟩ := hpre u1 v1 hu1o hv1o hcov hne1 hne2
  have h1 : (2 * (n : ℝ) + 3) * (x : ℝ × ℝ).2 < (x : ℝ × ℝ).1 := hx1
  have h2 : (x : ℝ × ℝ).1 < (2 * (n : ℝ) + 3) * (x : ℝ × ℝ).2 := hx2
  exact lt_irrefl _ (h1.trans h2)

end MO168954

theorem OMA.solution : type_of% @OMA.S_mo_168954.main := by
  intro h
  obtain ⟨B, hB, hBc⟩ := h ↥MO168954.S MO168954.S_noCut
  exact MO168954.S_noBasis B hB hBc
