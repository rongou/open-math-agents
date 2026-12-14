import OMAStatements.S_mo_504313

namespace OMA.S_mo_504313
open Finset Set Filter
open scoped BigOperators Topology

section Words
variable {r m : ℕ} {P : RootPairing (Fin m) ℝ (WeightSpace r) (WeightSpace r)}
variable (B : P.Base)

@[local simp] theorem wp_cons (a : ↥B.support) (s : List ↥B.support) :
    wordProduct B (a :: s) = P.reflection a.val * wordProduct B s := rfl

@[local simp] theorem wp_nil : wordProduct B [] = 1 := rfl

@[local simp] theorem wp_apply_cons (a : ↥B.support) (s : List ↥B.support) (x : WeightSpace r) :
    wordProduct B (a :: s) x = P.reflection a.val (wordProduct B s x) := rfl

noncomputable def iperm (B : P.Base) : List ↥B.support → Fin m → Fin m
  | [], i => i
  | a :: s, i => iperm B s (P.reflectionPerm a.val i)

theorem reflect_coord (a i : Fin m) (x : WeightSpace r) :
    P.coroot' i (P.reflection a x) = P.coroot' (P.reflectionPerm a i) x := by
  rw [P.coroot'_reflectionPerm]
  rfl

theorem wp_coord (s : List ↥B.support) (i : Fin m) (x : WeightSpace r) :
    P.coroot' i (wordProduct B s x) = P.coroot' (iperm B s i) x := by
  induction s generalizing i with
  | nil => rfl
  | cons a s ih => rw [wp_apply_cons, reflect_coord, ih]; rfl

theorem iperm_eq (s t : List ↥B.support) (h : wordProduct B s = wordProduct B t) (i : Fin m) :
    iperm B s i = iperm B t i := by
  apply P.coroot.injective
  apply P.toPerfPair.flip.injective
  apply LinearMap.ext
  intro x
  change P.coroot' (iperm B s i) x = P.coroot' (iperm B t i) x
  rw [← wp_coord, ← wp_coord, h]

theorem dom_pos [P.IsCrystallographic] (x : WeightSpace r) (h : ∀ a : ↥B.support, 0 ≤ P.coroot' a.val x)
    (i : Fin m) (hi : B.flip.IsPos i) : 0 ≤ P.coroot' i x := by
  apply hi.induction_on_add (p := fun i => 0 ≤ P.coroot' i x)
  · intro j hj
    exact h ⟨j,hj⟩
  · intro j k l he ha hk
    have hb := h ⟨k,hk⟩
    change P.coroot l = P.coroot j + P.coroot k at he
    change 0 ≤ P.toPerfPair x (P.coroot l)
    rw [he, map_add]
    exact add_nonneg ha hb

theorem del_neg [P.IsReduced] [P.IsCrystallographic] (s : List ↥B.support) (i : Fin m) (hi : B.flip.IsPos i)
    (hn : ¬ B.flip.IsPos (iperm B s i)) :
    ∃ t : List ↥B.support, t.Sublist s ∧ t.length < s.length ∧
      wordProduct B t = P.reflection i * wordProduct B s := by
  induction s generalizing i with
  | nil => exact (hn hi).elim
  | cons a s ih =>
    by_cases e : i = a.val
    · subst i
      refine ⟨s, List.sublist_cons_self .., by simp, ?_⟩
      rw [wp_cons, ← mul_assoc]
      simp [← pow_two, P.reflection_sq]
    · have hp : B.flip.IsPos (P.reflectionPerm a.val i) := hi.reflectionPerm a.property e
      obtain ⟨t, ht, hlt, he⟩ := ih _ hp hn
      refine ⟨a :: t, ht.cons_cons a, by simpa, ?_⟩
      rw [wp_cons, wp_cons, he, P.reflection_reflectionPerm]
      simp only [← mul_assoc]
      rw [← pow_two, P.reflection_sq, one_mul]

noncomputable def sg (i : Fin m) : ℤ := by
  classical
  exact if B.flip.IsPos i then 1 else -1

noncomputable def ni (P : RootPairing (Fin m) ℝ (WeightSpace r) (WeightSpace r)) (i : Fin m) :=
  P.reflectionPerm i i

@[local simp] theorem root_ni (i : Fin m) : P.root (ni P i) = -P.root i := by
  simp [ni, P.root_reflectionPerm]

theorem iperm_neg (s : List ↥B.support) (i : Fin m) : iperm B s (ni P i) = ni P (iperm B s i) := by
  induction s generalizing i with
  | nil => rfl
  | cons a s ih =>
    change iperm B s (P.reflectionPerm a.val (ni P i)) = ni P (iperm B s (P.reflectionPerm a.val i))
    rw [show P.reflectionPerm a.val (ni P i) = ni P (P.reflectionPerm a.val i) by
      apply P.root.injective
      rw [P.root_reflectionPerm, root_ni, map_neg, root_ni, P.root_reflectionPerm]]
    exact ih _

theorem sg_neg (i : Fin m) : sg B (ni P i) = -sg B i := by
  have hn : B.flip.IsPos (ni P i) ↔ ¬B.flip.IsPos i := RootPairing.Base.IsPos.neg_iff_not B.flip i
  classical
  by_cases h : B.flip.IsPos i <;> simp [sg, hn, h]

theorem sg_simple (a : ↥B.support) : sg B a.val = 1 := by
  classical
  simp [sg, B.flip.isPos_of_mem_support a.property]

theorem sg_refl [P.IsReduced] [P.IsCrystallographic] (a : ↥B.support) (i : Fin m) :
    sg B (P.reflectionPerm a.val i) - sg B i =
      (if i = a.val then -2 else 0) + (if i = ni P a.val then 2 else 0) := by
  have hne : a.val ≠ ni P a.val := P.ne_neg _
  have ha : P.reflectionPerm a.val a.val = ni P a.val := rfl
  have hb : P.reflectionPerm a.val (ni P a.val) = a.val := by
    rw [← ha]
    exact P.reflectionPerm_involutive _ _
  by_cases e : i = a.val
  · subst i
    simp [ha, sg_neg, sg_simple, hne]
  by_cases en : i = ni P a.val
  · subst i
    simp [hb, sg_neg, sg_simple, Ne.symm hne]
  have hh : B.flip.IsPos (P.reflectionPerm a.val i) ↔ B.flip.IsPos i := by
    refine ⟨fun hn => ?_, fun hi => hi.reflectionPerm a.property e⟩
    have h' : P.reflectionPerm a.val i ≠ a.val := by
      intro h'
      apply en
      exact (P.reflectionPerm_involutive a.val i).symm.trans (congrArg (P.reflectionPerm a.val) h')
    have hh := hn.reflectionPerm a.property h'
    exact (congrArg B.flip.IsPos (P.reflectionPerm_involutive a.val i)).mp hh
  classical
  simp [e, en, sg, hh]

noncomputable def cost (s : List ↥B.support) : ℤ := -(∑ i, sg B i * sg B (iperm B s i))

variable [P.IsReduced] [P.IsCrystallographic]

theorem cost_cons (a : ↥B.support) (s : List ↥B.support) :
    cost B (a :: s) = cost B s + 4 * sg B (iperm B s a.val) := by
  let q := P.reflectionPerm a.val
  have hsum : (∑ i, sg B i * sg B (iperm B (a :: s) i)) =
      ∑ i, sg B (q i) * sg B (iperm B s i) := by
    rw [← q.sum_comp (fun i => sg B i * sg B (iperm B (a :: s) i))]
    apply Finset.sum_congr rfl
    intro i _
    change sg B (q i) * sg B (iperm B s (q (q i))) = _
    rw [P.reflectionPerm_involutive a.val i]
  unfold cost
  rw [hsum]
  have hd : (∑ i, sg B (q i) * sg B (iperm B s i)) -
      (∑ i, sg B i * sg B (iperm B s i)) = -4 * sg B (iperm B s a.val) := by
    rw [← Finset.sum_sub_distrib]
    dsimp only [q]
    simp_rw [← sub_mul, sg_refl B, add_mul, Finset.sum_add_distrib]
    simp [ite_mul, iperm_neg, sg_neg]
    ring
  linarith

theorem cost_upper (s : List ↥B.support) : cost B s ≤ cost B [] + 4 * (s.length : ℤ) := by
  induction s with
  | nil => simp
  | cons a s ih =>
    rw [cost_cons, List.length_cons, Nat.cast_succ]
    have hs : sg B (iperm B s a.val) ≤ 1 := by
      classical
      unfold sg
      split <;> norm_num
    linarith

theorem cost_or_del (s : List ↥B.support) : cost B s = cost B [] + 4 * (s.length : ℤ) ∨
    ∃ t : List ↥B.support, t.Sublist s ∧ t.length < s.length ∧ wordProduct B t = wordProduct B s := by
  induction s with
  | nil => left; simp
  | cons a s ih =>
    rcases ih with h | ⟨t, ht, hlt, hw⟩
    · by_cases hp : B.flip.IsPos (iperm B s a.val)
      · left
        have hs : sg B (iperm B s a.val) = 1 := by
          classical
          simp [sg, hp]
        rw [cost_cons, hs, h, List.length_cons, Nat.cast_succ]
        ring
      · right
        obtain ⟨t, ht, hlt, hw⟩ := del_neg B s a.val (B.flip.isPos_of_mem_support a.property) hp
        exact ⟨t, ht.cons a, by simp only [List.length_cons]; omega, hw.trans (wp_cons B a s).symm⟩
    · right
      exact ⟨a :: t, ht.cons_cons a, by simpa, by simp [hw]⟩

theorem compress (s : List ↥B.support) : ∃ t : List ↥B.support,
    t.Sublist s ∧ IsReducedWord B t ∧ wordProduct B t = wordProduct B s := by
  induction h : s.length using Nat.strong_induction_on generalizing s with
  | h n ih =>
    rcases cost_or_del B s with hs | ⟨t, ht, hlt, hw⟩
    · refine ⟨s, List.Sublist.refl _, ?_, rfl⟩
      intro t he
      have hcost : cost B t = cost B s := by unfold cost; simp_rw [iperm_eq B t s he]
      have hu := cost_upper B t
      rw [hcost, hs] at hu
      omega
    · obtain ⟨v, hvt, hv, hvw⟩ := ih t.length (h ▸ hlt) t rfl
      exact ⟨v, hvt.trans ht, hv, hvw.trans hw⟩

def points (x : WeightSpace r) (s : List ↥B.support) : Set (WeightSpace r) :=
  {y | ∃ t : List ↥B.support, t.Sublist s ∧ y = wordProduct B t x}

theorem hull_points (x : WeightSpace r) (s : List ↥B.support) :
    demazurePolytope B x s = convexHull ℝ (points B x s) := by
  unfold demazurePolytope
  congr 1
  ext y
  constructor
  · rintro ⟨t, ht, _, rfl⟩
    exact ⟨t, ht, rfl⟩
  · rintro ⟨t, ht, rfl⟩
    obtain ⟨v, hv, hr, he⟩ := compress B t
    exact ⟨v, hv.trans ht, hr, by rw [he]⟩

theorem points_cons (x : WeightSpace r) (a : ↥B.support) (s : List ↥B.support) :
    points B x (a :: s) = points B x s ∪ (P.reflection a.val) '' points B x s := by
  ext y
  constructor
  · rintro ⟨t, ht, rfl⟩
    cases ht with
    | cons _ h => exact Or.inl ⟨_, h, rfl⟩
    | cons_cons _ h => exact Or.inr ⟨_, ⟨_, h, rfl⟩, rfl⟩
  · rintro (⟨t, ht, rfl⟩ | ⟨z, ⟨t, ht, rfl⟩, rfl⟩)
    · exact ⟨t, ht.cons a, rfl⟩
    · exact ⟨a :: t, ht.cons_cons a, rfl⟩

theorem points_toward (x : WeightSpace r) (hx : ∀ a : ↥B.support, 0 ≤ P.coroot' a.val x)
    (s : List ↥B.support) (a : ↥B.support) {y : WeightSpace r} (hy : y ∈ points B x s)
    (hn : P.coroot' a.val y < 0) : P.reflection a.val y ∈ points B x s := by
  rcases hy with ⟨t, ht, rfl⟩
  rw [wp_coord] at hn
  have hn' : ¬ B.flip.IsPos (iperm B t a.val) := fun hp => (not_lt_of_ge (dom_pos B x hx _ hp)) hn
  obtain ⟨v,hv,_,he⟩ := del_neg B t a.val (B.flip.isPos_of_mem_support a.property) hn'
  exact ⟨v,hv.trans ht, by rw [he]; rfl⟩

theorem unique_score (x : WeightSpace r) (hx : ∀ a : ↥B.support, 0 ≤ P.coroot' a.val x)
    (s : List ↥B.support) (L : WeightSpace r →ₗ[ℝ] ℝ) (hL : ∀ i, L (P.root i) ≠ 0) :
    ∃ y ∈ points B x s, ∀ z ∈ points B x s, z = y ∨ L z < L y := by
  induction s generalizing L with
  | nil =>
    refine ⟨x, ⟨[], List.Sublist.refl _, rfl⟩, ?_⟩
    rintro z ⟨t, ht, rfl⟩
    simp at ht
    subst t
    left
    rfl
  | cons a s ih =>
    have hp (M : WeightSpace r →ₗ[ℝ] ℝ) (hM : ∀ i, M (P.root i) ≠ 0)
        (hpos : 0 < M (P.root a.val)) :
        ∃ y ∈ points B x (a :: s), ∀ z ∈ points B x (a :: s), z = y ∨ M z < M y := by
      obtain ⟨y,hy,hbest⟩ := ih M hM
      rw [points_cons]
      refine ⟨y, Or.inl hy, ?_⟩
      rintro z (hz | ⟨u,hu,rfl⟩)
      · exact hbest z hz
      obtain hn | he | hq := lt_trichotomy (P.coroot' a.val u) 0
      · exact hbest _ (points_toward B x hx s a hu hn)
      · rw [P.reflection_apply, he, zero_smul, sub_zero]
        exact hbest u hu
      · have hlt : M (P.reflection a.val u) < M u := by
          rw [P.reflection_apply, map_sub, map_smul, smul_eq_mul]
          linarith [mul_pos hq hpos]
        rcases hbest u hu with rfl | hb
        · exact Or.inr hlt
        · exact Or.inr (hlt.trans hb)
    rcases lt_or_gt_of_ne (hL a.val) with hneg | hpos
    · let M := L.comp (P.reflection a.val).toLinearMap
      have hm : ∀ i, M (P.root i) ≠ 0 := by
        intro i
        change L (P.reflection a.val (P.root i)) ≠ 0
        rw [← P.root_reflectionPerm]
        exact hL _
      have hp' : 0 < M (P.root a.val) := by
        change 0 < L (P.reflection a.val (P.root a.val))
        rw [P.reflection_apply_self, map_neg]
        linarith
      obtain ⟨y,hy,hbest⟩ := hp M hm hp'
      have hsym (u : WeightSpace r) (hu : u ∈ points B x (a :: s)) :
          P.reflection a.val u ∈ points B x (a :: s) := by
        rw [points_cons] at hu ⊢
        rcases hu with hu | ⟨v,hv,rfl⟩
        · exact Or.inr ⟨u,hu,rfl⟩
        · exact Or.inl (by simpa using hv)
      refine ⟨_, hsym y hy, fun z hz => ?_⟩
      rcases hbest _ (hsym z hz) with he | he
      · left
        have hh := congrArg (P.reflection a.val) he
        simpa using hh
      · right
        change L (P.reflection a.val (P.reflection a.val z)) < L (P.reflection a.val y) at he
        simpa using he
    · exact hp L hL hpos
end Words

section Directions
variable {r m : ℕ} (P : RootPairing (Fin m) ℝ (WeightSpace r) (WeightSpace r))

theorem f_apply {n : ℕ} (f : AffineMap ℝ (Ambient n) (WeightSpace r)) (x : Ambient n) :
    f x = f.linear x + f 0 := by
  simpa [vadd_eq_add] using f.map_vadd (0 : Ambient n) x

theorem left_inverse_linear {n : ℕ} (f : AffineMap ℝ (Ambient n) (WeightSpace r)) (hf : Function.Injective f) :
    ∃ g : WeightSpace r →ₗ[ℝ] Ambient n, Function.LeftInverse g f.linear := by
  have hlin : Function.Injective f.linear := by
    intro x y he
    apply hf
    rw [f_apply f x, f_apply f y, he]
  exact ⟨f.linear.leftInverse, f.linear.leftInverse_apply_of_inj (LinearMap.ker_eq_bot.mpr hlin)⟩

theorem generic_in_ann (d : WeightSpace r)
    (hd : ∀ i, P.root i ∉ Submodule.span ℝ {d}) :
    ∃ L : WeightSpace r →ₗ[ℝ] ℝ, L d = 0 ∧ ∀ i, L (P.root i) ≠ 0 := by
  let A := (Submodule.span ℝ {d}).dualAnnihilator
  let T (i : Fin m) : A →ₗ[ℝ] ℝ := (Module.Dual.eval ℝ (WeightSpace r) (P.root i)).comp A.subtype
  have hT (i : Fin m) : (T i).ker ≠ ⊤ := by
    obtain ⟨L,hne,hL⟩ := Submodule.exists_le_ker_of_notMem (hd i)
    have hLA : L ∈ A := (Submodule.mem_dualAnnihilator L).2 (fun x h => hL h)
    intro he
    have hw : (⟨L,hLA⟩ : A) ∈ (T i).ker := by rw [he]; trivial
    exact hne hw
  obtain ⟨L,hL⟩ := Submodule.exists_forall_notMem_of_forall_ne_top (M := A) (fun i => (T i).ker) hT
  exact ⟨L.val, (Submodule.mem_dualAnnihilator L.val).mp L.property d (Submodule.subset_span (Set.mem_singleton d)), hL⟩

theorem preserve_tie {I : Type} [Finite I] (p : I → WeightSpace r) (x y : WeightSpace r)
    (L₀ L₁ : WeightSpace r →ₗ[ℝ] ℝ) (h₀ : L₀ x = L₀ y) (h₁ : L₁ x = L₁ y)
    (hstr : ∀ i, p i = x ∨ p i = y ∨ L₀ (p i) < L₀ x)
    (hreg : ∀ i, L₁ (P.root i) ≠ 0) :
    ∃ L : WeightSpace r →ₗ[ℝ] ℝ, (∀ i, L (p i) ≤ L x) ∧ L x = L y ∧ ∀ i, L (P.root i) ≠ 0 := by
  let v (t : ℝ) := L₀ + t • L₁
  have hev (i : I) : ∀ᶠ t : ℝ in 𝓝[≠] 0, v t (p i) ≤ v t x := by
    rcases hstr i with hi | hi | hi
    · simp [hi]
    · apply Eventually.of_forall
      intro t
      simp [hi, v, h₀, h₁]
    · have hcont (z : WeightSpace r) : Continuous (fun t : ℝ => L₀ z + t * L₁ z) := by fun_prop
      have hh := (hcont (p i)).continuousAt.eventually_lt (hcont x).continuousAt
        (x₀ := (0 : ℝ)) (by simpa using hi)
      exact (hh.mono fun t ht => le_of_lt ht).filter_mono nhdsWithin_le_nhds
  have hr (i : Fin m) : ∀ᶠ t : ℝ in 𝓝[≠] 0, v t (P.root i) ≠ 0 := by
    by_cases hi : L₀ (P.root i) = 0
    · filter_upwards [self_mem_nhdsWithin] with t ht
      have ht' : t ≠ 0 := ht
      simp [v, hi, ht', hreg i]
    · have hc : ContinuousAt (fun t : ℝ => L₀ (P.root i) + t * L₁ (P.root i)) 0 := by fun_prop
      exact (hc.eventually_ne (by simpa using hi)).filter_mono nhdsWithin_le_nhds
  have hall := (eventually_all.2 hev).and (eventually_all.2 hr)
  obtain ⟨t, ht, ht'⟩ := hall.exists
  exact ⟨v t, ht, by simp [v, h₀, h₁], ht'⟩

theorem convex_one_best (L : WeightSpace r →ₗ[ℝ] ℝ) (y : WeightSpace r) :
    Convex ℝ {z | z = y ∨ L z < L y} := by
  intro u hu v hv a b ha hb hab
  change u = y ∨ L u < L y at hu
  change v = y ∨ L v < L y at hv
  change a • u + b • v = y ∨ L (a • u + b • v) < L y
  rcases ha.eq_or_lt with ha | ha
  · have hb' : b = 1 := by linarith
    simpa [ha.symm, hb'] using hv
  rcases hb.eq_or_lt with hb | hb
  · have ha' : a = 1 := by linarith
    simpa [hb.symm, ha'] using hu
  have hsum : a * L y + b * L y = L y := by rw [← add_mul, hab, one_mul]
  rcases hu with rfl | hu <;> rcases hv with rfl | hv
  · exact Or.inl (by rw [← add_smul, hab, one_smul])
  · right
    simp only [map_add, map_smul, smul_eq_mul]
    linarith [mul_lt_mul_of_pos_left hv hb]
  · right
    simp only [map_add, map_smul, smul_eq_mul]
    linarith [mul_lt_mul_of_pos_left hu ha]
  · right
    simp only [map_add, map_smul, smul_eq_mul]
    linarith [mul_lt_mul_of_pos_left hu ha, mul_lt_mul_of_pos_left hv hb]

theorem no_tie {I : Type} (p : I → WeightSpace r) (A : Set (WeightSpace r))
    (hK : convexHull ℝ (Set.range p) = convexHull ℝ A) (x y : WeightSpace r)
    (hx : x ∈ Set.range p) (hy : y ∈ Set.range p) (hne : x ≠ y)
    (L : WeightSpace r →ₗ[ℝ] ℝ) (hmax : ∀ i, L (p i) ≤ L x) (htie : L x = L y)
    (z : WeightSpace r) (hz : z ∈ A) (hbest : ∀ u ∈ A, u = z ∨ L u < L z) : False := by
  have hle : L z ≤ L x := by
    have hsubset : Set.range p ⊆ {v | L v ≤ L x} := by rintro v ⟨i,rfl⟩; exact hmax i
    have hconv : Convex ℝ {v | L v ≤ L x} :=
      convex_halfSpace_le ⟨fun u v => map_add L u v, fun a u => map_smul L a u⟩ (L x)
    exact convexHull_min hsubset hconv (hK.symm ▸ subset_convexHull ℝ A hz)
  have hall := convexHull_min hbest (convex_one_best L z)
  have hxx : x = z ∨ L x < L z := hall (hK ▸ subset_convexHull ℝ _ hx)
  have hyy : y = z ∨ L y < L z := hall (hK ▸ subset_convexHull ℝ _ hy)
  exact hne ((hxx.resolve_right (not_lt_of_ge hle)).trans
    (hyy.resolve_right (not_lt_of_ge (htie ▸ hle))).symm)

theorem root_of_tie [P.IsReduced] [P.IsCrystallographic] (B : P.Base)
    (lam : WeightSpace r) (hdom : ∀ a : ↥B.support, 0 ≤ P.coroot' a.val lam) (s : List ↥B.support)
    {I : Type} [Finite I] (p : I → WeightSpace r)
    (hK : convexHull ℝ (Set.range p) = convexHull ℝ (points B lam s)) (x y : WeightSpace r)
    (hx : x ∈ Set.range p) (hy : y ∈ Set.range p) (hne : x ≠ y)
    (L₀ : WeightSpace r →ₗ[ℝ] ℝ) (h₀ : L₀ x = L₀ y)
    (hstr : ∀ i, p i = x ∨ p i = y ∨ L₀ (p i) < L₀ x) :
    ∃ j, P.root j ∈ Submodule.span ℝ {x - y} := by
  by_contra! hn
  obtain ⟨L₁,he,hr⟩ := generic_in_ann P (x-y) hn
  rw [map_sub, sub_eq_zero] at he
  obtain ⟨L,hmax,htie,hreg⟩ := preserve_tie P p x y L₀ L₁ h₀ he hstr hr
  obtain ⟨z,hz,hbest⟩ := unique_score B lam hdom s L hreg
  exact no_tie p _ hK x y hx hy hne L hmax htie z hz hbest
end Directions

section RootCount
variable {r m : ℕ} (P : RootPairing (Fin m) ℝ (WeightSpace r) (WeightSpace r))

noncomputable def rsq (i : Fin m) : ℝ := P.RootForm (P.root i) (P.root i)

theorem rsq_pos (i : Fin m) : 0 < rsq P i := by
  rw [rsq, P.rootForm_root_self]
  have hh : P.pairing i i * P.pairing i i ≤ ∑ j, P.pairing i j * P.pairing i j :=
    Finset.single_le_sum (fun j _ => mul_self_nonneg (P.pairing i j)) (Finset.mem_univ i)
  rw [P.pairing_same] at hh
  linarith

theorem rsq_pair (i j : Fin m) : P.pairing i j * rsq P j = P.pairing j i * rsq P i := by
  have h (a b : Fin m) : P.pairing a b * rsq P b = 2 * P.RootForm (P.root b) (P.root a) := by
    have hh := congrArg (fun v => P.toPerfPair (P.root a) v) (P.rootForm_self_smul_coroot b)
    change P.toPerfPair (P.root a) (rsq P b • P.coroot b) =
       P.toPerfPair (P.root a) ((2 : ℕ) • P.Polarization (P.root b)) at hh
    rw [map_smul, map_nsmul, smul_eq_mul, two_nsmul] at hh
    change rsq P b * P.pairing a b = _ at hh
    rw [mul_comm, hh, two_mul]
    rw [← P.flip_comp_polarization_eq_rootForm]
    rfl
  have hs : P.RootForm (P.root j) (P.root i) = P.RootForm (P.root i) (P.root j) :=
    P.rootForm_symmetric.eq _ _
  rw [h i j, h j i, hs]

theorem cox_le (i j : Fin m) : P.coxeterWeight i j ≤ 4 := by
  let b := P.RootForm
  let x := P.root i
  let y := P.root j
  let d := rsq P i
  let e := rsq P j
  have hd : 0 < d := rsq_pos P i
  have he : 0 < e := rsq_pos P j
  have hh : 0 ≤ b (d • y - b x y • x) (d • y - b x y • x) :=
    (P.rootForm_self_sum_of_squares _).nonneg
  have hs : b y x = b x y := P.rootForm_symmetric.eq _ _
  simp only [map_sub, map_smul, LinearMap.sub_apply, LinearMap.smul_apply, smul_eq_mul, hs] at hh
  change 0 ≤ d * (d * e - b x y * b x y) - b x y * (d * b x y - b x y * d) at hh
  have hde : (b x y)^2 ≤ d * e := by
    by_contra! hbad
    nlinarith [mul_pos hd (sub_pos.mpr hbad)]
  have hc := P.four_smul_rootForm_sq_eq_coxeterWeight_smul i j
  change (4 : ℕ) • (b x y)^2 = P.coxeterWeight i j • (d * e) at hc
  rw [nsmul_eq_mul, smul_eq_mul] at hc
  norm_num at hc
  by_contra! hbad
  nlinarith [mul_pos (sub_pos.mpr hbad) (mul_pos hd he)]

theorem smallpair [P.IsCrystallographic] {i j : Fin m} (hind : LinearIndependent ℝ ![P.root i, P.root j])
    (hle : rsq P i ≤ rsq P j) : P.pairing i j ^ 3 - P.pairing i j = 0 := by
  let a := P.pairingIn ℤ i j
  let b := P.pairingIn ℤ j i
  have ha : (a : ℝ) = P.pairing i j := P.algebraMap_pairingIn ℤ i j
  have hb : (b : ℝ) = P.pairing j i := P.algebraMap_pairingIn ℤ j i
  have hab : (a : ℝ) * (b : ℝ) < 4 := by
    rw [ha, hb]
    change P.coxeterWeight i j < 4
    exact lt_of_le_of_ne (cox_le P i j) ((P.linearIndependent_iff_coxeterWeight_ne_four).mp hind)
  have hrel : (a : ℝ) * rsq P j = (b : ℝ) * rsq P i := by rw [ha, hb]; exact rsq_pair P i j
  have hi := rsq_pos P i
  have h1 : a ≤ 1 := by
    by_contra! hneg
    have ha2 : 2 ≤ (a : ℝ) := by exact_mod_cast (show 2 ≤ a by omega)
    have hb2 : (a : ℝ) ≤ b := by
      by_contra! hc
      have hh := mul_lt_mul_of_pos_right hc hi
      have hh2 := mul_le_mul_of_nonneg_left hle (show 0 ≤ (a : ℝ) by linarith)
      linarith
    have hh3 : 2 ≤ (b : ℝ) := ha2.trans hb2
    nlinarith [mul_nonneg (show 0 ≤ (a : ℝ) - 2 by linarith) (show 0 ≤ (b : ℝ) - 2 by linarith)]
  have h2 : -1 ≤ a := by
    by_contra! hneg
    have ha2 : (a : ℝ) ≤ -2 := by exact_mod_cast (show a ≤ -2 by omega)
    have hb2 : (b : ℝ) ≤ a := by
      by_contra! hc
      have hh := mul_lt_mul_of_pos_right hc hi
      have hh2 := mul_le_mul_of_nonpos_left hle (show (a : ℝ) ≤ 0 by linarith)
      linarith
    have hh3 : (b : ℝ) ≤ -2 := hb2.trans ha2
    nlinarith [mul_nonneg (show 0 ≤ -(a : ℝ) - 2 by linarith) (show 0 ≤ -(b : ℝ) - 2 by linarith)]
  have hh : a = -1 ∨ a = 0 ∨ a = 1 := by omega
  rw [← ha]
  rcases hh with h | h | h <;> norm_num [h]

def monoms {D : Type} (v : D → ℝ) : D ⊕ (D × D × D) → ℝ
  | Sum.inl d => v d
  | Sum.inr (d,e,f) => v d * v e * v f

noncomputable def monTest {D : Type} [Fintype D] (w : D → ℝ) : (D ⊕ (D × D × D) → ℝ) →ₗ[ℝ] ℝ :=
  ∑ d : D × D × D, (w d.1 * w d.2.1 * w d.2.2) • LinearMap.proj (Sum.inr d) -
    ∑ d : D, w d • LinearMap.proj (Sum.inl d)

theorem monCalc {D : Type} [Fintype D] (v w : D → ℝ) :
    monTest w (monoms v) = (∑ d, w d * v d)^3 - ∑ d, w d * v d := by
  simp only [monTest, LinearMap.sub_apply, LinearMap.sum_apply, LinearMap.smul_apply,
    LinearMap.proj_apply, monoms, smul_eq_mul, Fintype.sum_prod_type]
  congr 1
  simp only [pow_succ, Finset.sum_mul, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro _ _
  apply Finset.sum_congr rfl
  intro _ _
  apply Finset.sum_congr rfl
  intro _ _
  ring

theorem coord_sum {D : Type} [Fintype D] [DecidableEq D] (v : D → ℝ) (L : (D → ℝ) →ₗ[ℝ] ℝ) :
    (∑ d, L (Pi.single d 1) * v d) = L v := by
  have hh : (∑ d, v d • (Pi.single d 1 : D → ℝ)) = v := by
    ext d
    rw [Finset.sum_apply, Finset.sum_eq_single d]
    · simp
    · intro b _ h
      simp [Pi.single_eq_of_ne (Ne.symm h)]
    · simp
  calc
    _ = L (∑ d, v d • (Pi.single d 1 : D → ℝ)) := by simp [map_sum, smul_eq_mul, mul_comm]
    _ = _ := by rw [hh]

theorem triangular_indep {I V : Type} [Fintype I] [AddCommGroup V] [Module ℝ V]
    (score : I → ℝ) (v : I → V) (test : I → V →ₗ[ℝ] ℝ)
    (hdiag : ∀ i, test i (v i) ≠ 0) (htri : ∀ i j, i ≠ j → score i ≤ score j → test j (v i) = 0) :
    LinearIndependent ℝ v := by
  classical
  apply Fintype.linearIndependent_iff.mpr
  intro w hsum i
  by_contra hi
  let S := univ.filter fun j => w j ≠ 0
  have hi' : i ∈ S := by simp [S,hi]
  obtain ⟨j,hj,hmax⟩ := Finset.exists_max_image S score ⟨i,hi'⟩
  have hjne : w j ≠ 0 := (Finset.mem_filter.mp hj).2
  have hh := congrArg (test j) hsum
  simp only [map_sum, map_smul, smul_eq_mul, map_zero] at hh
  rw [Finset.sum_eq_single j] at hh
  · exact (mul_ne_zero hjne (hdiag j)) hh
  · intro k _ hkj
    by_cases hk : w k = 0
    · simp [hk]
    · simp [htri k j hkj (hmax k (by simp [S,hk]))]
  · simp

theorem root_count [P.IsCrystallographic] {I D : Type} [Fintype I] [Fintype D] [DecidableEq D]
    (a : I → Fin m) (v : I → D → ℝ) (E : (D → ℝ) →ₗ[ℝ] WeightSpace r)
    (hE : ∀ i, E (v i) = P.root (a i))
    (hind : ∀ i j, i ≠ j → LinearIndependent ℝ ![P.root (a i), P.root (a j)]) :
    Fintype.card I ≤ Fintype.card D + Fintype.card D * (Fintype.card D * Fintype.card D) := by
  let K (j : I) := (P.coroot' (a j)).comp E
  let T (j : I) := monTest (fun d : D => K j (Pi.single d 1))
  have he (i j : I) : T j (monoms (v i)) = P.pairing (a i) (a j) ^ 3 - P.pairing (a i) (a j) := by
    dsimp only [T]
    rw [monCalc, coord_sum]
    change P.coroot' (a j) (E (v i)) ^ 3 - P.coroot' (a j) (E (v i)) = _
    rw [hE]
    rfl
  have hi := triangular_indep (fun i => rsq P (a i)) (fun i => monoms (v i)) T (fun i => by
    rw [he, P.pairing_same]
    norm_num) (fun i j hn hl => by rw [he]; exact smallpair P (hind i j hn) hl)
  simpa only [Module.finrank_fintype_fun_eq_card, Fintype.card_sum, Fintype.card_prod] using
    hi.fintype_card_le_finrank
end RootCount

abbrev Keys := Fin 1000 × Fin 1000 × Fin 1000 × Fin 1000
abbrev Grid := {q : Fin 4001 × Fin 4001 // q.1.val + q.2.val ≤ 4001}
abbrev Coords := Fin 4000 ⊕ Fin 4000

def low (a : Fin 1000) : Fin 4000 := ⟨a.val, by omega⟩
def high (a : Fin 1000) : Fin 4000 := ⟨a.val + 2000, by omega⟩

@[local simp] theorem lv (a : Fin 1000) : (low a).val = a.val := rfl
@[local simp] theorem hv (a : Fin 1000) : (high a).val = a.val + 2000 := rfl

def raw (i j : ℕ) : Ambient 4001 := fun k =>
  match k with
  | Sum.inl a => if a.val + 1 = i then 1 else 0
  | Sum.inr a => if a.val + 1 = j then 1 else 0

def gridPt (q : Grid) : Ambient 4001 := raw q.val.1.val q.val.2.val

theorem given_grid : givenPolytope 4001 = convexHull ℝ (Set.range gridPt) := by
  unfold givenPolytope
  congr 1
  ext z
  constructor
  · rintro ⟨i,j,hi,hj,hij,rfl⟩
    refine ⟨⟨(⟨i,by omega⟩,⟨j,by omega⟩),hij⟩,?_⟩
    funext k
    cases k <;> simp [gridPt, raw]
  · rintro ⟨q,rfl⟩
    refine ⟨_,_,by have := q.val.1.isLt; omega,by have := q.val.2.isLt; omega,q.property,?_⟩
    funext k
    cases k <;> simp [gridPt,raw]

def pa (p : Keys) : ℕ := (high p.1).val + 1
def pb (p : Keys) : ℕ := (low p.2.1).val + 1
def pc (p : Keys) : ℕ := (high p.2.2.1).val + 1
def pd (p : Keys) : ℕ := (low p.2.2.2).val + 1

def firstPt (p : Keys) := raw (pa p) (pd p)
def secondPt (p : Keys) := raw (pb p) (pc p)
def diag (p : Keys) : Ambient 4001 := firstPt p - secondPt p

theorem bounds (p : Keys) : pa p ≤ 3000 ∧ pb p ≤ 1000 ∧ pc p ≤ 3000 ∧ pd p ≤ 1000 ∧
    2000 < pa p ∧ 2000 < pc p := by
  have := p.1.isLt
  have := p.2.1.isLt
  have := p.2.2.1.isLt
  have := p.2.2.2.isLt
  simp only [pa,pb,pc,pd,lv,hv]
  omega

theorem ends_grid (p : Keys) : firstPt p ∈ Set.range gridPt ∧ secondPt p ∈ Set.range gridPt := by
  rcases bounds p with ⟨ha,hb,hc,hd,_,_⟩
  exact ⟨⟨⟨(⟨pa p,by omega⟩,⟨pd p,by omega⟩),by dsimp; omega⟩, rfl⟩,
    ⟨⟨(⟨pb p,by omega⟩,⟨pc p,by omega⟩),by dsimp; omega⟩, rfl⟩⟩

def atCoord (k : Coords) : Ambient 4001 →ₗ[ℝ] ℝ := LinearMap.proj k

noncomputable def gridScore (p : Keys) : Ambient 4001 →ₗ[ℝ] ℝ :=
  (2 : ℝ) • atCoord (Sum.inl (high p.1)) + atCoord (Sum.inl (low p.2.1)) +
  (2 : ℝ) • atCoord (Sum.inr (high p.2.2.1)) + atCoord (Sum.inr (low p.2.2.2))

theorem gridScore_raw (p : Keys) (i j : ℕ) : gridScore p (raw i j) =
    (if pa p = i then 2 else 0) + (if pb p = i then 1 else 0) +
    (if pc p = j then 2 else 0) + (if pd p = j then 1 else 0) := by
  have h (b : Prop) [Decidable b] : (2 : ℝ) * (if b then 1 else 0) = (if b then 2 else 0) := by
    split <;> norm_num
  simp only [gridScore, atCoord, LinearMap.add_apply, LinearMap.smul_apply, LinearMap.proj_apply,
    smul_eq_mul, raw, pa, pb, pc, pd, h]
  first
  | rfl
  | by_cases h1 : (high p.1).val + 1 = i <;>
      by_cases h2 : (low p.2.1).val + 1 = i <;>
      by_cases h3 : (high p.2.2.1).val + 1 = j <;>
      by_cases h4 : (low p.2.2.2).val + 1 = j <;>
      simp_all only [if_pos, if_neg]

theorem gridScore_max (p : Keys) : gridScore p (firstPt p) = 3 ∧ gridScore p (secondPt p) = 3 := by
  rcases bounds p with ⟨ha,hb,hc,hd,ha',hc'⟩
  have hab : pa p ≠ pb p := by omega
  have hcd : pc p ≠ pd p := by omega
  norm_num [firstPt, secondPt, gridScore_raw, hab, hab.symm, hcd, hcd.symm]

theorem gridScore_strict (p : Keys) (q : Grid) :
    gridPt q = firstPt p ∨ gridPt q = secondPt p ∨ gridScore p (gridPt q) < 3 := by
  let i := q.val.1.val
  let j := q.val.2.val
  have hij : i + j ≤ 4001 := q.property
  change raw i j = _ ∨ raw i j = _ ∨ gridScore p (raw i j) < 3
  rcases bounds p with ⟨ha,hb,hc,hd,ha',hc'⟩
  by_cases hxa : pa p = i
  · by_cases hxd : pd p = j
    · left
      simp [firstPt,hxa,hxd]
    · have hxb : pb p ≠ i := by omega
      have hxc : pc p ≠ j := by omega
      right; right
      norm_num [gridScore_raw,hxa,hxb,hxc,hxd]
  · by_cases hxc : pc p = j
    · by_cases hxb : pb p = i
      · right; left
        simp [secondPt,hxb,hxc]
      · have hxd : pd p ≠ j := by omega
        right; right
        norm_num [gridScore_raw,hxa,hxb,hxc,hxd]
    · right; right
      by_cases hxb : pb p = i <;> by_cases hxd : pd p = j <;>
        norm_num [gridScore_raw,hxa,hxb,hxc,hxd]

theorem diag_coord1 (p : Keys) (a : Fin 1000) : diag p (Sum.inl (high a)) = (if a = p.1 then 1 else 0) := by
  have hb : (high a).val + 1 ≠ pb p := by simp [pb]; omega
  have ha : (high a).val + 1 = pa p ↔ a = p.1 := by simp [pa, Fin.ext_iff]
  simp only [diag, Pi.sub_apply, firstPt, secondPt, raw, if_neg hb, ha, sub_zero]

theorem diag_coord2 (p : Keys) (a : Fin 1000) : diag p (Sum.inl (low a)) = -(if a = p.2.1 then 1 else 0) := by
  have hb : (low a).val + 1 ≠ pa p := by simp [pa]; omega
  have ha : (low a).val + 1 = pb p ↔ a = p.2.1 := by simp [pb, Fin.ext_iff]
  simp only [diag, Pi.sub_apply, firstPt, secondPt, raw, if_neg hb, ha, zero_sub]

theorem diag_coord3 (p : Keys) (a : Fin 1000) : diag p (Sum.inr (high a)) = -(if a = p.2.2.1 then 1 else 0) := by
  have hb : (high a).val + 1 ≠ pd p := by simp [pd]; omega
  have ha : (high a).val + 1 = pc p ↔ a = p.2.2.1 := by simp [pc, Fin.ext_iff]
  simp only [diag, Pi.sub_apply, firstPt, secondPt, raw, if_neg hb, ha, zero_sub]

theorem diag_coord4 (p : Keys) (a : Fin 1000) : diag p (Sum.inr (low a)) = (if a = p.2.2.2 then 1 else 0) := by
  have hb : (low a).val + 1 ≠ pc p := by simp [pc]; omega
  have ha : (low a).val + 1 = pd p ↔ a = p.2.2.2 := by simp [pd, Fin.ext_iff]
  simp only [diag, Pi.sub_apply, firstPt, secondPt, raw, if_neg hb, ha, sub_zero]

theorem diag_nonzero (p : Keys) : diag p ≠ 0 := by
  intro he
  have hh := congrFun he (Sum.inl (high p.1))
  norm_num [diag_coord1] at hh

theorem diag_distinct (p q : Keys) (t : ℝ) (he : diag p = t • diag q) : p = q := by
  have e1 : p.1 = q.1 := by
    by_contra hn
    have hh := congrFun he (Sum.inl (high p.1))
    norm_num [Pi.smul_apply, smul_eq_mul, diag_coord1, hn] at hh
  have e2 : p.2.1 = q.2.1 := by
    by_contra hn
    have hh := congrFun he (Sum.inl (low p.2.1))
    norm_num [Pi.smul_apply, smul_eq_mul, diag_coord2, hn] at hh
  have e3 : p.2.2.1 = q.2.2.1 := by
    by_contra hn
    have hh := congrFun he (Sum.inr (high p.2.2.1))
    norm_num [Pi.smul_apply, smul_eq_mul, diag_coord3, hn] at hh
  have e4 : p.2.2.2 = q.2.2.2 := by
    by_contra hn
    have hh := congrFun he (Sum.inr (low p.2.2.2))
    norm_num [Pi.smul_apply, smul_eq_mul, diag_coord4, hn] at hh
  exact Prod.ext e1 (Prod.ext e2 (Prod.ext e3 e4))

end OMA.S_mo_504313

open OMA.S_mo_504313

set_option maxHeartbeats 1000000 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_504313.main) := by
  classical
  intro h
  obtain ⟨r,m,P,B,lam,s,f,hred,hcr,_,hweight,_,hf,hK⟩ := h 4001 (by omega)
  letI : P.IsReduced := hred
  letI : P.IsCrystallographic := hcr
  have hdom (a : ↥B.support) : 0 ≤ P.coroot' a.val lam := by
    obtain ⟨k,hk⟩ := hweight a
    change 0 ≤ P.toPerfPair lam (P.coroot a.val)
    rw [hk]
    exact Nat.cast_nonneg _
  let U (q : Grid) := f (gridPt q)
  have hHull : convexHull ℝ (Set.range U) = convexHull ℝ (points B lam s) := by
    rw [given_grid] at hK
    change (⇑f '' convexHull ℝ (Set.range gridPt)) = _ at hK
    rw [f.image_convexHull, hull_points] at hK
    exact (congrArg (convexHull ℝ) (Set.range_comp (f : Ambient 4001 → WeightSpace r) gridPt)).trans hK
  obtain ⟨g,hg⟩ := left_inverse_linear f hf
  have hroot (p : Keys) : ∃ i : Fin m, P.root i ∈ Submodule.span ℝ {f.linear (diag p)} := by
    let L := (gridScore p).comp g
    have hL (v : Ambient 4001) : L (f v) = gridScore p v + L (f 0) := by
      rw [f_apply f v, map_add]
      change gridScore p (g (f.linear v)) + _ = _
      rw [hg v]
    have hline : f (firstPt p) - f (secondPt p) = f.linear (diag p) := by
      rw [diag, map_sub, f_apply f (firstPt p), f_apply f (secondPt p)]
      abel
    rw [← hline]
    refine root_of_tie P B lam hdom s U hHull (f (firstPt p)) (f (secondPt p)) ?_ ?_ ?_ L ?_ ?_
    · obtain ⟨q,hq⟩ := (ends_grid p).1
      exact ⟨q, congrArg f hq⟩
    · obtain ⟨q,hq⟩ := (ends_grid p).2
      exact ⟨q, congrArg f hq⟩
    · intro he
      exact diag_nonzero p (sub_eq_zero.mpr (hf he))
    · rw [hL (firstPt p), hL (secondPt p), (gridScore_max p).1, (gridScore_max p).2]
    · intro q
      rcases gridScore_strict p q with he | he | he
      · exact Or.inl (congrArg f he)
      · exact Or.inr (Or.inl (congrArg f he))
      · right; right
        change L (f (gridPt q)) < L (f (firstPt p))
        rw [hL (gridPt q), hL (firstPt p), (gridScore_max p).1]
        linarith
  choose a ha using hroot
  have hs (p : Keys) : ∃ c : ℝ, c • f.linear (diag p) = P.root (a p) :=
    Submodule.mem_span_singleton.mp (ha p)
  choose c hc using hs
  have hn (p : Keys) : c p ≠ 0 := by
    intro he
    have hh := hc p
    rw [he, zero_smul] at hh
    exact P.ne_zero (a p) hh.symm
  let v (p : Keys) : Coords → ℝ := c p • diag p
  have hE (p : Keys) : f.linear (v p) = P.root (a p) := by
    change f.linear (c p • diag p) = _
    rw [map_smul, hc]
  have hp (i j : Keys) (hij : i ≠ j) : LinearIndependent ℝ ![P.root (a i), P.root (a j)] := by
    apply (LinearIndependent.pair_iff' (P.ne_zero (a i))).2
    intro t he
    have hh : t • v i = v j := hg.injective (by rw [map_smul, hE i, hE j, he])
    change t • (c i • diag i) = c j • diag j at hh
    have hj : diag j = ((c j)⁻¹ * (t * c i)) • diag i := by
      calc
        diag j = (c j)⁻¹ • (c j • diag j) := by rw [smul_smul, inv_mul_cancel₀ (hn j), one_smul]
        _ = _ := by rw [← hh, smul_smul, smul_smul, mul_assoc]
    exact hij (diag_distinct j i _ hj).symm
  have hcard := root_count P a v f.linear hE hp
  norm_num [Fintype.card_prod, Fintype.card_sum] at hcard
