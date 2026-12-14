import OMAReductions.R_wpc_kalai_3d_conjecture_R1

-- Reduction wpc-kalai-3d-conjecture.R1.H2.R2 of step wpc-kalai-3d-conjecture.R1.H2
-- Credit: @Eloitor

/-!
# Kalai via ternary words and low-rank families of scalar tests

For a family of generating pairs ±sᵢ, evaluate a functional at the sᵢ.
These evaluations form a d-dimensional subspace V of the coordinate space.
A point of V in the cube gives a ternary word by recording coordinates equal
to 1, equal to -1, or strictly between them. Different words give different
exposed faces, with the all-free word representing the entire polytope.

## Unconditional results

* `few_relations` proves the sharp word bound in codimension at most one.
  `few_pairs` deduces the face bound for symmetric hulls of at most d+1 pairs
  in every dimension. For a single relation, orient by coefficient signs and
  cycle the three labels. One of the three choices satisfies the relation.
  Compare Wu and Peng, Central hyperplane sections of Hanner polytopes and
  Kalai's 3^d conjecture, https://hexagonmath.org/2611.01416v1. The proof
  here works directly with the evaluation map and does not import their code.
* `joint_test` proves that separate witnesses for all annihilating rows
  suffice for simultaneous feasibility. The open ball of free coordinates
  maps onto a relatively open set in the quotient by V.
* `amplify` turns a linear-loss estimate restricted to small codimension
  into the sharp bound. For k independent copies, add (k n)^2 free coordinates.
  Their exact factor cancels and the remaining loss is polynomial in k.

## Remaining work

* H1 asks for a small conformal generating family in a space of rows.
  The intended route is Rockafellar's elementary-vector decomposition
  (see Müller and Regensburger, https://arxiv.org/abs/1512.00267), with
  directions counted by choosing r-1 independent vanishing coordinates.
* H2 is the counting problem. For every listed row the absolute imbalance
  of the marked coordinates must vanish or be strictly less than the sum
  of the absolute coefficients on free coordinates. It suffices to count
  words up to a factor n+1 and only in the regime 2 ≤ r and r² ≤ n-r.
  The general counting inequality is left open.
-/

namespace OMA.R_wpc_kalai_3d_conjecture_R1_H2_R2

open Set Module Filter OMA.S_wpc_kalai_3d_conjecture

private lemma eval_injective {d : ℕ} (S : Finset (EuclideanSpace ℝ (Fin d)))
    (P : Set (EuclideanSpace ℝ (Fin d))) (h : (interior P).Nonempty)
    (hp : P ⊆ convexHull ℝ ((S : Set (EuclideanSpace ℝ (Fin d))) ∪
      (fun x => -x) '' (S : Set (EuclideanSpace ℝ (Fin d))))) :
    Function.Injective (fun f : Module.Dual ℝ (EuclideanSpace ℝ (Fin d)) =>
      fun i : S => f i) := by
  intro f g he
  let M := LinearMap.ker (f - g)
  have hs : (S : Set (EuclideanSpace ℝ (Fin d))) ⊆ (M : Set _) := by
    intro x hx
    exact sub_eq_zero.mpr (congrFun he ⟨x, hx⟩)
  have hn : (fun x => -x) '' (S : Set (EuclideanSpace ℝ (Fin d))) ⊆ (M : Set _) := by
    rintro _ ⟨x, hx, rfl⟩
    exact M.neg_mem (hs hx)
  have htop : M = ⊤ := M.eq_top_of_nonempty_interior'
    (h.mono (interior_mono (hp.trans (convexHull_min (union_subset hs hn) M.convex))))
  exact sub_eq_zero.mp (LinearMap.ker_eq_top.mp htop)

/-- Decode the whole polytope as the all-slack word. On a proper supporting
face the two antipodes cannot both belong to the face. -/
private lemma words_le_faces {d : ℕ} (S : Finset (EuclideanSpace ℝ (Fin d)))
    (P : Set (EuclideanSpace ℝ (Fin d))) (hS : (S : Set (EuclideanSpace ℝ (Fin d))) ⊆ P)
    (hP : P ⊆ convexHull ℝ ((S : Set (EuclideanSpace ℝ (Fin d))) ∪
      (fun x => -x) '' (S : Set (EuclideanSpace ℝ (Fin d)))))
    (hne : P.Nonempty) (hs : ∀ x ∈ P, -x ∈ P) (hf : (nonemptyFaces P).Finite) :
    {w : S → Fin 3 | ∃ f : Module.Dual ℝ (EuclideanSpace ℝ (Fin d)), ∀ i : S,
      |f i| ≤ 1 ∧ (w i = 1 ↔ f i = 1) ∧ (w i = 2 ↔ f i = -1)}.ncard ≤
        (nonemptyFaces P).ncard := by
  classical
  let code : Set (EuclideanSpace ℝ (Fin d)) → S → Fin 3 := fun F i =>
    if (i : EuclideanSpace ℝ (Fin d)) ∈ F ∧ -(i : EuclideanSpace ℝ (Fin d)) ∉ F then 1
    else if -(i : EuclideanSpace ℝ (Fin d)) ∈ F ∧ (i : EuclideanSpace ℝ (Fin d)) ∉ F then 2
    else 0
  have hi (i : S) : (i : EuclideanSpace ℝ (Fin d)) ∈ P := hS i.property
  refine le_trans (ncard_le_ncard (t := code '' nonemptyFaces P) ?_ (hf.image _))
    (ncard_image_le hf)
  rintro w ⟨f, hw⟩
  have hub : ∀ x ∈ P, f x ≤ 1 := by
    refine hP.trans (convexHull_min ?_ (convex_halfSpace_le f.isLinear 1))
    rintro x (hx | ⟨y, hy, rfl⟩)
    · exact (abs_le.mp (hw ⟨x, hx⟩).1).2
    · change f (-y) ≤ 1
      rw [map_neg, neg_le]
      exact (abs_le.mp (hw ⟨y, hy⟩).1).1
  by_cases hm : ∃ x ∈ P, f x = 1
  · obtain ⟨x, hx, hx1⟩ := hm
    let F := {y ∈ P | f y = 1}
    have hex : IsExposed ℝ P F := by
      intro _
      refine ⟨f.toContinuousLinearMap, ?_⟩
      ext y
      change (y ∈ P ∧ f y = 1) ↔ (y ∈ P ∧ ∀ z ∈ P, f z ≤ f y)
      exact and_congr_right fun hy => ⟨fun h z hz => (hub z hz).trans_eq h.symm,
        fun h => le_antisymm (hub y hy) (hx1 ▸ h x hx)⟩
    refine ⟨F, ⟨⟨x, hx, hx1⟩, hex⟩, ?_⟩
    funext i
    have hpos := (hw i).2.1
    have hneg := (hw i).2.2
    simp only [code, F, mem_ofPred_eq, hi i, hs _ (hi i), true_and, map_neg,
      neg_eq_iff_eq_neg, ← hpos, ← hneg]
    generalize w i = a
    fin_cases a <;> decide
  · refine ⟨P, ⟨hne, IsExposed.refl P⟩, ?_⟩
    funext i
    have h1 : w i ≠ 1 := fun e => hm ⟨_, hi i, (hw i).2.1.mp e⟩
    have h2 : w i ≠ 2 := fun e => hm ⟨_, hs _ (hi i), by rw [map_neg, (hw i).2.2.mp e, neg_neg]⟩
    have hw0 : w i = 0 := by omega
    simp [code, hi i, hs _ (hi i), hw0]

/-- Polynomial losses disappear on taking arbitrarily many independent copies. -/
private lemma remove_loss (a b c : ℕ)
    (h : ∀ k : ℕ, 0 < k → a ^ k ≤ (k * c + 1) ^ 2 * b ^ k) : a ≤ b := by
  by_contra! hlt
  have ha : 0 < (a : ℝ) := by exact_mod_cast (Nat.zero_le b).trans_lt hlt
  have hr : (b : ℝ) / a < 1 := (div_lt_one ha).mpr (by exact_mod_cast hlt)
  have ht := (tendsto_pow_const_mul_const_pow_of_lt_one 2 (by positivity) hr).const_mul
    (((c : ℝ) + 1) ^ 2)
  rw [mul_zero] at ht
  obtain ⟨k, hk, hsmall⟩ := ((eventually_gt_atTop (0 : ℕ)).and
    (ht.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1)))).exists
  have hlarge : a ^ k ≤ ((c + 1) * k) ^ 2 * b ^ k := by
    refine (h k hk).trans (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left ?_ _))
    rw [add_mul, one_mul, mul_comm c]
    omega
  have hreal : (a : ℝ) ^ k ≤ (((c : ℝ) + 1) * k) ^ 2 * (b : ℝ) ^ k := by
    exact_mod_cast hlarge
  apply (not_lt_of_ge hreal)
  have he : (((c : ℝ) + 1) * k) ^ 2 * (b : ℝ) ^ k / (a : ℝ) ^ k < 1 := by
    rw [mul_pow, mul_div_assoc, ← div_pow, mul_assoc]
    exact hsmall
  exact (div_lt_one (pow_pos ha _)).mp he

/-- The extra free coordinates contribute at most three choices apiece. -/
private lemma block_count {I : Type} [Fintype I] (k m : ℕ)
    (W : Set (I → Fin 3)) (U : Set (((Fin k × I) ⊕ Fin m) → Fin 3))
    (h : ∀ w ∈ U, ∀ j : Fin k, (fun i => w (.inl (j, i))) ∈ W) :
    U.ncard ≤ W.ncard ^ k * 3 ^ m := by
  let split : U → (Fin k → W) × (Fin m → Fin 3) := fun w =>
    (fun j => ⟨_, h w w.property j⟩, fun t => w.val (.inr t))
  have hinj : Function.Injective split := by
    intro w v hw
    apply Subtype.ext
    funext a
    rcases a with ⟨j, i⟩ | t
    · exact congrArg (fun z : (Fin k → W) × (Fin m → Fin 3) => (z.1 j).val i) hw
    · exact congrArg (fun z : (Fin k → W) × (Fin m → Fin 3) => z.2 t) hw
  simpa only [Nat.card_prod, Nat.card_fun, Nat.card_fin, Nat.card_coe_set_eq] using
    Nat.card_le_card_of_injective split hinj

/-- Use k blocks and add (k * |I|)^2 completely free coordinates. This ensures
that the square of the codimension is at most the dimension. The exact factor
from the free coordinates cancels before passing to the limit. -/
private lemma amplify
    (weak : ∀ (J : Type) [Fintype J] [DecidableEq J] (V : Submodule ℝ (J → ℝ)),
      5 ≤ finrank ℝ V → (Fintype.card J - finrank ℝ V) ^ 2 ≤ finrank ℝ V →
      3 ^ finrank ℝ V ≤ (Fintype.card J + 1) *
        {w : J → Fin 3 | ∃ x ∈ V, ∀ i, |x i| ≤ 1 ∧
          (w i = 1 ↔ x i = 1) ∧ (w i = 2 ↔ x i = -1)}.ncard)
    {I E : Type} [Fintype I] [AddCommGroup E] [Module ℝ E] [FiniteDimensional ℝ E]
    (L : E →ₗ[ℝ] (I → ℝ)) (hl : Function.Injective L) (hd : 5 ≤ finrank ℝ E) :
    3 ^ finrank ℝ E ≤ {w : I → Fin 3 | ∃ x : E, ∀ i, |L x i| ≤ 1 ∧
      (w i = 1 ↔ L x i = 1) ∧ (w i = 2 ↔ L x i = -1)}.ncard := by
  classical
  let W := {w : I → Fin 3 | ∃ x : E, ∀ i, |L x i| ≤ 1 ∧
    (w i = 1 ↔ L x i = 1) ∧ (w i = 2 ↔ L x i = -1)}
  apply remove_loss _ _ (Fintype.card I)
  intro k hk
  let n := k * Fintype.card I
  let m := n ^ 2
  let J := (Fin k × I) ⊕ Fin m
  let A : ((Fin k → E) × (Fin m → ℝ)) →ₗ[ℝ] (J → ℝ) :=
    { toFun := fun p => Sum.elim (fun ji => L (p.1 ji.1) ji.2) p.2
      map_add' := by
        intro x y
        funext a
        cases a <;> simp
      map_smul' := by
        intro c x
        funext a
        cases a <;> simp }
  have ha : Function.Injective A := by
    intro x y e
    refine Prod.ext (funext fun j => hl (funext fun i => ?_)) (funext fun t => ?_)
    · exact congrFun e (.inl (j, i))
    · exact congrFun e (.inr t)
  let V := LinearMap.range A
  have hr : finrank ℝ V = k * finrank ℝ E + m := by
    rw [show V = LinearMap.range A from rfl, LinearMap.finrank_range_of_inj ha,
      Module.finrank_prod, Module.finrank_pi, Module.finrank_pi_fintype]
    simp
  have hJ : Fintype.card J = n + m := by simp [J, n]
  have h5 : 5 ≤ finrank ℝ V := by
    rw [hr]
    exact (hd.trans (Nat.le_mul_of_pos_left _ hk)).trans (Nat.le_add_right _ _)
  have hc : (Fintype.card J - finrank ℝ V) ^ 2 ≤ finrank ℝ V := by
    rw [hr, hJ]
    exact (Nat.pow_le_pow_left (show n + m - (k * finrank ℝ E + m) ≤ n by omega) 2).trans
      (Nat.le_add_left m _)
  let U := {w : J → Fin 3 | ∃ x ∈ V, ∀ i, |x i| ≤ 1 ∧
    (w i = 1 ↔ x i = 1) ∧ (w i = 2 ↔ x i = -1)}
  have hU : U.ncard ≤ W.ncard ^ k * 3 ^ m := by
    apply block_count k m W U
    rintro w ⟨_, ⟨p, rfl⟩, hw⟩ j
    exact ⟨p.1 j, fun i => hw (.inl (j, i))⟩
  have hfactor : Fintype.card J + 1 ≤ (n + 1) ^ 2 := by
    rw [hJ]
    dsimp [m]
    nlinarith
  have hb : 3 ^ finrank ℝ V ≤ (n + 1) ^ 2 * (W.ncard ^ k * 3 ^ m) :=
    (weak J V h5 hc).trans (Nat.mul_le_mul hfactor hU)
  rw [hr, pow_add, mul_comm k, pow_mul, ← mul_assoc] at hb
  exact Nat.le_of_mul_le_mul_right hb (by positivity)

/-- An open convex image can be tested one linear functional at a time,
even if the image lies in a proper subspace of the codomain. -/
private lemma image_test {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    (T : E →ₗ[ℝ] F) (s : Set E) (ho : IsOpen s) (hc : Convex ℝ s) (b : F)
    (h : ∀ f : Module.Dual ℝ F, ∃ u ∈ s, f (T u) = f b) :
    ∃ u ∈ s, T u = b := by
  have hb : b ∈ LinearMap.range T := by
    apply (Subspace.forall_mem_dualAnnihilator_apply_eq_zero_iff _ _).mp
    intro f hf
    obtain ⟨u, _, hu⟩ := h f
    exact hu.symm.trans ((Submodule.mem_dualAnnihilator _).mp hf _ ⟨u, rfl⟩)
  let y : LinearMap.range T := ⟨b, hb⟩
  have hs : IsOpen (T.rangeRestrict '' s) := by
    refine T.rangeRestrict.isOpenMap_of_finiteDimensional ?_ _ ho
    rintro ⟨_, u, rfl⟩
    exact ⟨u, rfl⟩
  suffices y ∈ T.rangeRestrict '' s by
    obtain ⟨u, hu, he⟩ := this
    exact ⟨u, hu, congrArg Subtype.val he⟩
  by_contra hn
  obtain ⟨l, hl⟩ := geometric_hahn_banach_open_point (hc.linear_image T.rangeRestrict) hs hn
  obtain ⟨f, hf⟩ := LinearMap.exists_extend l.toLinearMap
  obtain ⟨u, hu, he⟩ := h f
  have eq (z : LinearMap.range T) : f z = l z := DFunLike.congr_fun hf z
  exact (hl _ (mem_image_of_mem T.rangeRestrict hu)).ne
    ((eq (T.rangeRestrict u)).symm.trans (he.trans (eq y)))

/-- Freeze the marked coordinates and vary all others in the open unit ball.
Pass to the quotient by V to express membership as a linear equation. -/
private lemma joint_test {I : Type} [Fintype I] (V : Submodule ℝ (I → ℝ))
    (w : I → Fin 3)
    (h : ∀ f ∈ V.dualAnnihilator, ∃ x : I → ℝ, f x = 0 ∧ ∀ i, |x i| ≤ 1 ∧
      (w i = 1 ↔ x i = 1) ∧ (w i = 2 ↔ x i = -1)) :
    ∃ x ∈ V, ∀ i, |x i| ≤ 1 ∧ (w i = 1 ↔ x i = 1) ∧ (w i = 2 ↔ x i = -1) := by
  let : IsClosed (V : Set (I → ℝ)) := V.closed_of_finiteDimensional
  let a : I → ℝ := fun i => if w i = 1 then 1 else if w i = 2 then -1 else 0
  let D : (I → ℝ) →ₗ[ℝ] (I → ℝ) :=
    { toFun := fun x i => if w i = 0 then x i else 0
      map_add' := by intro x y; funext i; by_cases e : w i = 0 <;> simp [e]
      map_smul' := by intro c x; funext i; by_cases e : w i = 0 <;> simp [e] }
  have hb : ∃ u ∈ Metric.ball (0 : I → ℝ) 1, (V.mkQ.comp D) u = V.mkQ (-a) := by
    apply image_test _ _ Metric.isOpen_ball (convex_ball _ _)
    intro l
    obtain ⟨x, hx, hw⟩ := h (l.comp V.mkQ) (by
      apply (Submodule.mem_dualAnnihilator _).mpr
      intro v hv
      rw [LinearMap.comp_apply, Submodule.mkQ_apply, (Submodule.Quotient.mk_eq_zero V).mpr hv,
        map_zero])
    refine ⟨D x, ?_, ?_⟩
    · rw [Metric.mem_ball, dist_zero_right, pi_norm_lt_iff (by norm_num : (0 : ℝ) < 1)]
      intro i
      by_cases e : w i = 0
      · have hp : x i ≠ 1 := mt (hw i).2.1.mpr (by simp [e])
        have hn : x i ≠ -1 := mt (hw i).2.2.mpr (by simp [e])
        obtain ⟨hb, ht⟩ := abs_le.mp (hw i).1
        simpa [D, e, Real.norm_eq_abs] using abs_lt.mpr ⟨lt_of_le_of_ne hb hn.symm,
          lt_of_le_of_ne ht hp⟩
      · simp [D, e]
    · have hD : D (D x) = x - a := by
        funext i
        have h1 := (hw i).2.1.mp
        have h2 := (hw i).2.2.mp
        rcases (show w i = 0 ∨ w i = 1 ∨ w i = 2 by omega) with e | e | e
        · simp [D, a, e]
        · simp [D, a, e, h1 e]
        · simp [D, a, e, h2 e]
      change l (V.mkQ x) = 0 at hx
      rw [LinearMap.comp_apply, hD, map_sub, map_sub, hx, zero_sub, map_neg, map_neg]
  obtain ⟨u, hu, he⟩ := hb
  refine ⟨D u + a, ?_, ?_⟩
  · rw [← Submodule.Quotient.mk_eq_zero V, ← Submodule.mkQ_apply, map_add]
    rw [LinearMap.comp_apply, map_neg] at he
    rw [he, neg_add_cancel]
  · rw [Metric.mem_ball, dist_zero_right, pi_norm_lt_iff (by norm_num : (0 : ℝ) < 1)] at hu
    intro i
    have hu' : |u i| < 1 := by simpa [Real.norm_eq_abs] using hu i
    rcases (show w i = 0 ∨ w i = 1 ∨ w i = 2 by omega) with e | e | e
    · have hpos := (abs_lt.mp hu').2.ne
      have hneg := (abs_lt.mp hu').1.ne'
      simp [D, a, e, hpos, hneg, hu'.le]
    · norm_num [D, a, e, show (1 : Fin 3) ≠ 2 by decide]
    · norm_num [D, a, e, show (2 : Fin 3) ≠ 0 by decide, show (2 : Fin 3) ≠ 1 by decide]

/-- The free coordinates fill an open interval under a nonzero row.
Interpolate towards the sign vector that maximizes the row there. -/
private lemma one_row {I : Type} [Fintype I] [DecidableEq I] (w : I → Fin 3)
    (f : Module.Dual ℝ (I → ℝ))
    (h : let a : I → ℝ := fun i => if w i = 1 then 1 else if w i = 2 then -1 else 0
         f a = 0 ∨ |f a| < ∑ i, if w i = 0 then |f (Pi.single i 1)| else 0) :
    ∃ x : I → ℝ, f x = 0 ∧ ∀ i, |x i| ≤ 1 ∧
      (w i = 1 ↔ x i = 1) ∧ (w i = 2 ↔ x i = -1) := by
  let a : I → ℝ := fun i => if w i = 1 then 1 else if w i = 2 then -1 else 0
  let v : I → ℝ := fun i =>
    if w i = 0 then (if f (Pi.single i 1) < 0 then -1 else 1) else 0
  have hv : f v = ∑ i, if w i = 0 then |f (Pi.single i 1)| else 0 := by
    conv => lhs; rw [← LinearMap.sum_single_apply (fun _ : I => ℝ) v, map_sum]
    apply Finset.sum_congr rfl
    intro i _
    by_cases hz : w i = 0
    · by_cases hs : f (Pi.single i 1) < 0
      · simp [v, hz, hs, Pi.single_neg, abs_of_neg hs]
      · simp [v, hz, hs, abs_of_nonneg (le_of_not_gt hs)]
    · simp [v, hz]
  have ht : ∃ t : ℝ, |t| < 1 ∧ t * f v = f a := by
    rcases h with he | hlt
    · exact ⟨0, by norm_num, (zero_mul _).trans he.symm⟩
    · change |f a| < _ at hlt
      rw [← hv] at hlt
      have hp := (abs_nonneg _).trans_lt hlt
      refine ⟨f a / f v, ?_, div_mul_cancel₀ _ hp.ne'⟩
      rw [abs_div, abs_of_pos hp, div_lt_one hp]
      exact hlt
  obtain ⟨t, ht, he⟩ := ht
  refine ⟨a - t • v, by rw [map_sub, map_smul, smul_eq_mul, he, sub_self], ?_⟩
  intro i
  rcases (show w i = 0 ∨ w i = 1 ∨ w i = 2 by omega) with e | e | e
  · have hb : |(a - t • v) i| < 1 := by
      by_cases hs : f (Pi.single i 1) < 0 <;> simpa [a, v, e, hs] using ht
    exact ⟨hb.le, iff_of_false (by simp [e]) (abs_lt.mp hb).2.ne,
      iff_of_false (by simp [e]) (abs_lt.mp hb).1.ne'⟩
  · norm_num [v, a, e, show (1 : Fin 3) ≠ 2 by decide]
  · norm_num [v, a, e, show (2 : Fin 3) ≠ 0 by decide, show (2 : Fin 3) ≠ 1 by decide]

/-- One of the three cyclic choices of the free class always works. If
two equal largest classes exhaust the mass, take the remaining class. -/
private lemma three_classes (B : Fin 3 → ℝ) (hb : ∀ i, 0 ≤ B i) :
    ∃ j : Fin 3, B (j + 1) - B (j + 2) = 0 ∨ |B (j + 1) - B (j + 2)| < B j := by
  by_contra! h
  have h0 : B 1 - B 2 ≠ 0 ∧ B 0 ≤ |B 1 - B 2| := h 0
  have h1 : B 2 - B 0 ≠ 0 ∧ B 1 ≤ |B 2 - B 0| := h 1
  have h2 : B 0 - B 1 ≠ 0 ∧ B 2 ≤ |B 0 - B 1| := h 2
  have hb0 := hb 0
  have hb1 := hb 1
  have hb2 := hb 2
  simp only [abs_eq_max_neg, le_max_iff] at h0 h1 h2
  grind

/-- For a single equation, at least a third of all ternary words are realizable.
Orient each coordinate by its coefficient, then rotate the labels together. -/
private lemma one_row_count {I : Type} [Fintype I] [DecidableEq I]
    (f : Module.Dual ℝ (I → ℝ)) :
    3 ^ Fintype.card I ≤ 3 * {w : I → Fin 3 | ∃ x : I → ℝ, f x = 0 ∧ ∀ i, |x i| ≤ 1 ∧
      (w i = 1 ↔ x i = 1) ∧ (w i = 2 ↔ x i = -1)}.ncard := by
  let W := {w : I → Fin 3 | ∃ x : I → ℝ, f x = 0 ∧ ∀ i, |x i| ≤ 1 ∧
    (w i = 1 ↔ x i = 1) ∧ (w i = 2 ↔ x i = -1)}
  let b := fun i => f (Pi.single i 1)
  let rot := fun (j : Fin 3) (z : I → Fin 3) (i : I) =>
    if b i < 0 then j - z i else z i - j
  have good (z : I → Fin 3) : ∃ j, rot j z ∈ W := by
    let B : Fin 3 → ℝ := fun r => ∑ i, if z i = r then |b i| else 0
    obtain ⟨j, hj⟩ := three_classes B (fun r => Finset.sum_nonneg fun i _ => by split <;> simp)
    refine ⟨j, one_row (rot j z) f ?_⟩
    let a : I → ℝ := fun i => if rot j z i = 1 then 1 else if rot j z i = 2 then -1 else 0
    have mass : (∑ i, if rot j z i = 0 then |f (Pi.single i 1)| else 0) = B j := by
      apply Finset.sum_congr rfl
      intro i _
      by_cases hs : b i < 0 <;>
        simp only [rot, hs, if_true, if_false, sub_eq_zero, show j = z i ↔ z i = j from eq_comm] <;>
        rfl
    have score : f a = B (j + 1) - B (j + 2) := by
      dsimp only [B]
      rw [← Finset.sum_sub_distrib]
      conv => lhs; rw [← LinearMap.sum_single_apply (fun _ : I => ℝ) a, map_sum]
      apply Finset.sum_congr rfl
      intro i _
      have aux (j t : Fin 3) :
          f (Pi.single i (if (if b i < 0 then j - t else t - j) = 1 then 1
            else if (if b i < 0 then j - t else t - j) = 2 then -1 else 0)) =
            (if t = j + 1 then |b i| else 0) - (if t = j + 2 then |b i| else 0) := by
        have hb : f (Pi.single i 1) = b i := rfl
        by_cases hs : b i < 0
        · simp only [if_pos hs, abs_of_neg hs]
          fin_cases t <;> fin_cases j <;> simp +decide [Pi.single_neg, hb]
        · simp only [if_neg hs, abs_of_nonneg (le_of_not_gt hs)]
          fin_cases t <;> fin_cases j <;> simp +decide [Pi.single_neg, hb]
      exact aux j (z i)
    rw [← score, ← mass] at hj
    exact hj
  choose j hj using good
  let enc : (I → Fin 3) → Fin 3 × W := fun z => ⟨j z, rot (j z) z, hj z⟩
  have hi : Function.Injective enc := by
    intro x y he
    have hj' : j x = j y := congrArg Prod.fst he
    have hrot : rot (j x) x = rot (j y) y := congrArg (fun p : Fin 3 × W => p.2.val) he
    rw [hj'] at hrot
    funext i
    have hh := congrFun hrot i
    by_cases hs : b i < 0 <;> simpa [rot, hs] using hh
  simpa only [Nat.card_prod, Nat.card_fun, Nat.card_fin, Nat.card_coe_set_eq,
    Nat.card_eq_fintype_card (α := I)] using Nat.card_le_card_of_injective enc hi

/-- Sharp bound for sections of codimension zero or one, with no loss. -/
lemma few_relations {I : Type} [Fintype I] [DecidableEq I] (V : Submodule ℝ (I → ℝ))
    (h : Fintype.card I ≤ finrank ℝ V + 1) :
    3 ^ finrank ℝ V ≤ {w : I → Fin 3 | ∃ x ∈ V, ∀ i, |x i| ≤ 1 ∧
      (w i = 1 ↔ x i = 1) ∧ (w i = 2 ↔ x i = -1)}.ncard := by
  let W := {w : I → Fin 3 | ∃ x ∈ V, ∀ i, |x i| ≤ 1 ∧
    (w i = 1 ↔ x i = 1) ∧ (w i = 2 ↔ x i = -1)}
  have hr : finrank ℝ V + finrank ℝ V.dualAnnihilator = Fintype.card I :=
    (Subspace.finrank_add_finrank_dualAnnihilator_eq V).trans (Module.finrank_pi ℝ)
  by_cases ht : finrank ℝ V = Fintype.card I
  · have htop : V = ⊤ := Submodule.eq_top_of_finrank_eq (ht.trans (Module.finrank_pi ℝ).symm)
    have hw : (univ : Set (I → Fin 3)) ⊆ W := by
      intro w _
      obtain ⟨x, _, hx⟩ := one_row w 0 (Or.inl rfl)
      exact ⟨x, by rw [htop]; trivial, hx⟩
    have hc := ncard_le_ncard hw
    rw [ncard_univ, Nat.card_fun, Nat.card_fin, Nat.card_eq_fintype_card] at hc
    rw [ht]
    exact hc
  have h1 : finrank ℝ V.dualAnnihilator = 1 := by omega
  have hnt : Nontrivial ↥V.dualAnnihilator :=
    Module.nontrivial_of_finrank_pos (R := ℝ) (by omega)
  obtain ⟨f, hn⟩ := exists_ne (0 : ↥V.dualAnnihilator)
  have hf := (finrank_eq_one_iff_of_nonzero' (K := ℝ) f hn).mp h1
  have hsub : {w : I → Fin 3 | ∃ x : I → ℝ, f.val x = 0 ∧ ∀ i, |x i| ≤ 1 ∧
      (w i = 1 ↔ x i = 1) ∧ (w i = 2 ↔ x i = -1)} ⊆ W := by
    rintro w ⟨x, hx, hw⟩
    refine ⟨x, (Subspace.forall_mem_dualAnnihilator_apply_eq_zero_iff V x).mp ?_, hw⟩
    intro g hg
    obtain ⟨c, hc⟩ := hf ⟨g, hg⟩
    have he : c • f.val = g := congrArg Subtype.val hc
    rw [← he, LinearMap.smul_apply, hx, smul_zero]
  have hc := (one_row_count f.val).trans (Nat.mul_le_mul_left 3 (ncard_le_ncard hsub))
  rw [← hr, h1, pow_succ, mul_comm _ 3] at hc
  exact Nat.le_of_mul_le_mul_left hc (by decide)

/-- Kalai's sharp bound in every dimension for the symmetric hull of at most
d+1 pairs, allowing redundant generators and arbitrary linear dependence. -/
theorem few_pairs {d : ℕ} (S : Finset (EuclideanSpace ℝ (Fin d))) (hc : S.card ≤ d + 1)
    (P : Set (EuclideanSpace ℝ (Fin d)))
    (hp : P = convexHull ℝ ((S : Set (EuclideanSpace ℝ (Fin d))) ∪
      (fun x => -x) '' (S : Set (EuclideanSpace ℝ (Fin d)))))
    (hint : (interior P).Nonempty) (hneg : ∀ x ∈ P, -x ∈ P) (hf : (nonemptyFaces P).Finite) :
    3 ^ d ≤ (nonemptyFaces P).ncard := by
  classical
  let L : Module.Dual ℝ (EuclideanSpace ℝ (Fin d)) →ₗ[ℝ] (S → ℝ) :=
    { toFun := fun f i => f i
      map_add' := by intros; rfl
      map_smul' := by intros; rfl }
  have hr : finrank ℝ (LinearMap.range L) = d := by
    rw [LinearMap.finrank_range_of_inj (f := L) (eval_injective S P hint hp.le),
      Subspace.dual_finrank_eq, finrank_euclideanSpace_fin]
  have hS : (S : Set (EuclideanSpace ℝ (Fin d))) ⊆ P := by
    rw [hp]
    exact subset_union_left.trans (subset_convexHull ℝ _)
  have hb := few_relations (LinearMap.range L) (by rwa [hr, Fintype.card_coe])
  rw [hr] at hb
  refine hb.trans (le_trans (ncard_le_ncard ?_) (words_le_faces S P hS hp.le
    (hint.mono interior_subset) hneg hf))
  rintro w ⟨_, ⟨f, rfl⟩, hw⟩
  exact ⟨f, hw⟩

/-- Conformal sums preserve strict slack. If the total evaluation is nonzero,
at least one summand has a strict inequality. -/
private lemma strict_sum {K : Type} [Fintype K] (x b : K → ℝ)
    (hb : ∀ j, 0 ≤ b j) (h : ∀ j, x j = 0 ∨ |x j| < b j) :
    (∑ j, x j) = 0 ∨ |∑ j, x j| < ∑ j, b j := by
  by_cases hz : ∀ j, x j = 0
  · left
    simp [hz]
  push Not at hz
  obtain ⟨j, hj⟩ := hz
  right
  refine lt_of_le_of_lt (Finset.abs_sum_le_sum_abs _ _) (Finset.sum_lt_sum ?_ ?_)
  · intro i _
    rcases h i with e | e
    · simpa only [e, abs_zero] using hb i
    · exact e.le
  · exact ⟨j, Finset.mem_univ _, (h j).resolve_left hj⟩

private lemma transfer {I : Type} [Fintype I] [DecidableEq I]
    (C : Finset (Module.Dual ℝ (I → ℝ))) (w : I → Fin 3) (a : I → ℝ)
    (ht : ∀ g ∈ C, g a = 0 ∨ |g a| < ∑ i, if w i = 0 then |g (Pi.single i 1)| else 0)
    (f : Module.Dual ℝ (I → ℝ)) (c : C → ℝ)
    (he : f = ∑ g : C, c g • g.val)
    (ha : ∀ i, |f (Pi.single i 1)| = ∑ g : C, |c g| * |g.val (Pi.single i 1)|) :
    f a = 0 ∨ |f a| < ∑ i, if w i = 0 then |f (Pi.single i 1)| else 0 := by
  let B : C → ℝ := fun g => ∑ i, if w i = 0 then |g.val (Pi.single i 1)| else 0
  have he' : f a = ∑ g : C, c g * g.val a := by
    rw [he, LinearMap.sum_apply]
    rfl
  have ha' : (∑ i, if w i = 0 then |f (Pi.single i 1)| else 0) = ∑ g : C, |c g| * B g := by
    simp only [B, Finset.mul_sum]
    rw [Finset.sum_comm (s := Finset.univ (α := C))]
    apply Finset.sum_congr rfl
    intro i _
    by_cases hz : w i = 0 <;> simp [hz, ha i]
  rw [he', ha']
  refine strict_sum _ _ (fun g => mul_nonneg (abs_nonneg _) ?_) ?_
  · exact Finset.sum_nonneg fun i _ => by split <;> simp
  intro g
  by_cases hz : c g = 0
  · left
    rw [hz, zero_mul]
  rcases ht g g.property with h | h
  · left
    rw [h, mul_zero]
  · right
    rw [abs_mul]
    exact mul_lt_mul_of_pos_left h (abs_pos.mpr hz)

/-- A rank r space has a small generating family for decompositions without
coordinate cancellation. One expects to take one representative per elementary
direction, each cut out by r-1 independent coordinate equations. -/
def H1 : Prop :=
  ∀ (I : Type) [Fintype I] [DecidableEq I] (M : Submodule ℝ (Module.Dual ℝ (I → ℝ))),
    2 ≤ finrank ℝ M →
    ∃ C : Finset (Module.Dual ℝ (I → ℝ)), (∀ g ∈ C, g ∈ M) ∧
      C.card ≤ (Fintype.card I).choose (finrank ℝ M - 1) ∧
      ∀ f ∈ M, ∃ c : C → ℝ, f = ∑ g : C, c g • g.val ∧
        ∀ i, |f (Pi.single i 1)| = ∑ g : C, |c g| * |g.val (Pi.single i 1)|

/-- Count ternary words passing a finite list of scalar tests. Only low rank
is needed and a linear loss in the word length is allowed. -/
def H2 : Prop :=
  ∀ (I : Type) [Fintype I] [DecidableEq I] (M : Submodule ℝ (Module.Dual ℝ (I → ℝ)))
    (C : Finset (Module.Dual ℝ (I → ℝ))),
    (∀ g ∈ C, g ∈ M) → C.card ≤ (Fintype.card I).choose (finrank ℝ M - 1) →
    2 ≤ finrank ℝ M → 5 ≤ Fintype.card I - finrank ℝ M →
    (finrank ℝ M) ^ 2 ≤ Fintype.card I - finrank ℝ M →
    3 ^ (Fintype.card I - finrank ℝ M) ≤ (Fintype.card I + 1) *
      {w : I → Fin 3 | ∀ g ∈ C,
        let a : I → ℝ := fun i => if w i = 1 then 1 else if w i = 2 then -1 else 0
        g a = 0 ∨ |g a| < ∑ i, if w i = 0 then |g (Pi.single i 1)| else 0}.ncard

lemma weak_bound (h1 : H1) (h2 : H2)
    (J : Type) [Fintype J] [DecidableEq J] (V : Submodule ℝ (J → ℝ))
    (hd : 5 ≤ finrank ℝ V) (hc : (Fintype.card J - finrank ℝ V) ^ 2 ≤ finrank ℝ V) :
    3 ^ finrank ℝ V ≤ (Fintype.card J + 1) *
      {w : J → Fin 3 | ∃ x ∈ V, ∀ i, |x i| ≤ 1 ∧
        (w i = 1 ↔ x i = 1) ∧ (w i = 2 ↔ x i = -1)}.ncard := by
  let M := V.dualAnnihilator
  have hr : finrank ℝ V + finrank ℝ M = Fintype.card J :=
    (Subspace.finrank_add_finrank_dualAnnihilator_eq V).trans (Module.finrank_pi ℝ)
  have he : Fintype.card J - finrank ℝ M = finrank ℝ V := by omega
  by_cases hm : 2 ≤ finrank ℝ M
  case neg =>
    exact (few_relations V (by omega)).trans (Nat.le_mul_of_pos_left _ (by omega))
  obtain ⟨C, hC, hcard, hdec⟩ := h1 J M hm
  have hb := h2 J M C hC hcard hm (by omega) (by rwa [he, show finrank ℝ M =
    Fintype.card J - finrank ℝ V by omega])
  rw [he] at hb
  refine hb.trans (Nat.mul_le_mul_left _ (ncard_le_ncard ?_))
  intro w hw
  apply joint_test V w
  intro f hf
  obtain ⟨c, heq, habs⟩ := hdec f hf
  apply one_row w f
  exact transfer C w _ hw f c heq habs

theorem main : H1 → H2 → OMA.R_wpc_kalai_3d_conjecture_R1.H2 := by
  intro h1 h2 d hd S hint hneg hf
  let L : Module.Dual ℝ (EuclideanSpace ℝ (Fin d)) →ₗ[ℝ] (S → ℝ) :=
    { toFun := fun f i => f i
      map_add' := by intros; rfl
      map_smul' := by intros; rfl }
  have hr : finrank ℝ (Module.Dual ℝ (EuclideanSpace ℝ (Fin d))) = d := by
    rw [Subspace.dual_finrank_eq, finrank_euclideanSpace_fin]
  have hp : convexHull ℝ (S : Set (EuclideanSpace ℝ (Fin d))) ⊆
      convexHull ℝ ((S : Set (EuclideanSpace ℝ (Fin d))) ∪
        (fun x => -x) '' (S : Set (EuclideanSpace ℝ (Fin d)))) :=
    convexHull_mono subset_union_left
  have hb := amplify (weak_bound h1 h2) L (eval_injective S _ hint hp) (by rwa [hr])
  rw [hr] at hb
  exact hb.trans (words_le_faces S _ (subset_convexHull ℝ _) hp (hint.mono interior_subset) hneg hf)

end OMA.R_wpc_kalai_3d_conjecture_R1_H2_R2
