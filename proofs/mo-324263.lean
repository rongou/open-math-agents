import OMAStatements.S_mo_324263
import Mathlib

-- Problem: mo-324263
-- Upstream: https://mathoverflow.net/questions/324263
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)


namespace OMA.Aux_mo_324263

open OMA.S_mo_324263
open scoped BigOperators unitInterval
open ContinuousMap

variable {P Q R : Type*} [Fintype P] [PartialOrder P]
  [Fintype Q] [PartialOrder Q] [Fintype R] [PartialOrder R]

theorem complex_nonneg (x : OrderComplex P) (p : P) : 0 ≤ x.1 p := x.2.1 p

theorem complex_sum (x : OrderComplex P) : ∑ p, x.1 p = 1 := x.2.2.1

theorem complex_cmp (x : OrderComplex P) {p q : P} (hp : x.1 p ≠ 0)
    (hq : x.1 q ≠ 0) : p ≤ q ∨ q ≤ p := x.2.2.2.total hp hq

theorem push_nonneg (f : P →o Q) (w : P → ℝ) (hw : ∀ p, 0 ≤ w p) (q : Q) :
    0 ≤ orderComplexFun f w q := by
  classical
  exact Finset.sum_nonneg (fun p _ => hw p)

theorem push_sum (f : P →o Q) (w : P → ℝ) :
    ∑ q, orderComplexFun f w q = ∑ p, w p := by
  classical
  exact Finset.sum_fiberwise Finset.univ f w

theorem push_support (f : P →o Q) (w : P → ℝ) {q : Q}
    (h : orderComplexFun f w q ≠ 0) : ∃ p, f p = q ∧ w p ≠ 0 := by
  classical
  obtain ⟨p, hp, hn⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
  exact ⟨p, (Finset.mem_filter.mp hp).2, hn⟩

theorem push_cont {X : Type*} [TopologicalSpace X] (f : P →o Q)
    (w : X → P → ℝ) (hw : Continuous w) : Continuous (fun x => orderComplexFun f (w x)) := by
  classical
  apply continuous_pi
  intro q
  apply continuous_finsetSum
  intro p _
  exact (continuous_apply p).comp hw

theorem push_mem (f : P →o Q) (x : OrderComplex P) :
    orderComplexFun f x.1 ∈ OrderComplex Q := by
  refine ⟨push_nonneg f x.1 (complex_nonneg x), (push_sum f x.1).trans (complex_sum x), ?_⟩
  intro a ha b hb _
  obtain ⟨p, rfl, hp⟩ := push_support f x.1 ha
  obtain ⟨q, rfl, hq⟩ := push_support f x.1 hb
  exact (complex_cmp x hp hq).imp (fun h => f.monotone h) (fun h => f.monotone h)

noncomputable def cMap (f : P →o Q) : C(OrderComplex P, OrderComplex Q) where
  toFun x := ⟨orderComplexFun f x.1, push_mem f x⟩
  continuous_toFun := (push_cont f Subtype.val continuous_subtype_val).subtype_mk _

noncomputable def above (w : P → ℝ) (p : P) : ℝ := by
  classical
  exact ∑ q ∈ Finset.univ.filter (fun q => p < q), w q

noncomputable def moved (t : ℝ) (w : P → ℝ) (p : P) : ℝ :=
  min (w p) (max 0 (t - above w p))

theorem moved_nonneg (x : OrderComplex P) (t : ℝ) (p : P) :
    0 ≤ moved t x.1 p := le_min (complex_nonneg x p) (le_max_left _ _)

theorem moved_le (w : P → ℝ) (t : ℝ) (p : P) : moved t w p ≤ w p := min_le_left _ _

theorem above_nonneg (x : OrderComplex P) (p : P) : 0 ≤ above x.1 p := by
  classical
  exact Finset.sum_nonneg (fun q _ => complex_nonneg x q)

theorem above_add_le (x : OrderComplex P) {p q : P} (h : q < p) :
    above x.1 p + x.1 p ≤ above x.1 q := by
  classical
  have hn : p ∉ Finset.univ.filter (fun r => p < r) := by simp
  have hs : insert p (Finset.univ.filter (fun r => p < r)) ⊆
      Finset.univ.filter (fun r => q < r) := by
    intro r hr
    simp only [Finset.mem_insert, Finset.mem_filter, Finset.mem_univ, true_and] at hr ⊢
    rcases hr with rfl | hr
    · exact h
    · exact h.trans hr
  have hh := Finset.sum_le_sum_of_subset_of_nonneg (f := x.1) hs
    (fun r _ _ => complex_nonneg x r)
  rw [Finset.sum_insert hn] at hh
  simpa [above, add_comm] using hh

theorem above_add_le_one (x : OrderComplex P) (p : P) :
    above x.1 p + x.1 p ≤ 1 := by
  classical
  have hn : p ∉ Finset.univ.filter (fun r => p < r) := by simp
  have hh := Finset.sum_le_sum_of_subset_of_nonneg (f := x.1)
    (Finset.subset_univ (insert p (Finset.univ.filter (fun r => p < r))))
    (fun r _ _ => complex_nonneg x r)
  rw [Finset.sum_insert hn, complex_sum x] at hh
  simpa [above, add_comm] using hh

theorem moved_zero (x : OrderComplex P) (p : P) : moved 0 x.1 p = 0 := by
  unfold moved
  rw [max_eq_left (by linarith [above_nonneg x p]), min_eq_right (complex_nonneg x p)]

theorem moved_one (x : OrderComplex P) (p : P) : moved 1 x.1 p = x.1 p := by
  apply min_eq_left
  exact le_trans (by linarith [above_add_le_one x p]) (le_max_right _ _)

theorem split_cmp (x : OrderComplex P) (t : ℝ) {p q : P}
    (hp : x.1 p - moved t x.1 p ≠ 0) (hq : moved t x.1 q ≠ 0) : p ≤ q := by
  have hp' : x.1 p ≠ 0 := by
    intro h
    have := moved_nonneg x t p
    have := moved_le x.1 t p
    apply hp
    linarith
  have hq' : x.1 q ≠ 0 := by
    intro h
    have := moved_nonneg x t q
    have := moved_le x.1 t q
    apply hq
    linarith
  rcases complex_cmp x hp' hq' with h | h
  · exact h
  by_contra h'
  have hlt : q < p := lt_of_le_not_ge h h'
  have hTime : above x.1 q < t := by
    by_contra hh
    have hmax : max 0 (t - above x.1 q) = 0 := max_eq_left (by linarith)
    apply hq
    simp only [moved, hmax, min_eq_right (complex_nonneg x q)]
  have hmin : x.1 p ≤ max 0 (t - above x.1 p) :=
    le_trans (by linarith [above_add_le x hlt]) (le_max_right _ _)
  apply hp
  simp [moved, min_eq_left hmin]

noncomputable def interpolate (f g : P →o Q) (t : ℝ) (w : P → ℝ) : Q → ℝ :=
  fun q => orderComplexFun f (fun p => w p - moved t w p) q +
    orderComplexFun g (moved t w) q

theorem interpolate_mem (f g : P →o Q) (hf : f ≤ g) (t : ℝ) (x : OrderComplex P) :
    interpolate f g t x.1 ∈ OrderComplex Q := by
  have ha : ∀ p, 0 ≤ x.1 p - moved t x.1 p := fun p => sub_nonneg.mpr (moved_le x.1 t p)
  have hb : ∀ p, 0 ≤ moved t x.1 p := moved_nonneg x t
  refine ⟨fun q => add_nonneg (push_nonneg f _ ha q) (push_nonneg g _ hb q), ?_, ?_⟩
  · simp only [interpolate, Finset.sum_add_distrib, push_sum, Finset.sum_sub_distrib]
    rw [sub_add_cancel, complex_sum]
  · intro a ha' b hb' _
    have hs : ∀ q : Q, interpolate f g t x.1 q ≠ 0 →
        (∃ p, f p = q ∧ x.1 p - moved t x.1 p ≠ 0) ∨
          (∃ p, g p = q ∧ moved t x.1 p ≠ 0) := by
      intro q h
      by_cases hh : orderComplexFun f (fun p => x.1 p - moved t x.1 p) q = 0
      · right
        apply push_support
        simpa [interpolate, hh] using h
      · exact Or.inl (push_support f _ hh)
    have hA : ∀ p, x.1 p - moved t x.1 p ≠ 0 → x.1 p ≠ 0 := by
      intro p h hzero
      have := moved_le x.1 t p
      have := moved_nonneg x t p
      apply h
      linarith
    have hB : ∀ p, moved t x.1 p ≠ 0 → x.1 p ≠ 0 := by
      intro p h hzero
      have := moved_le x.1 t p
      have := moved_nonneg x t p
      apply h
      linarith
    rcases hs a ha' with ⟨p, rfl, hp⟩ | ⟨p, rfl, hp⟩ <;>
      rcases hs b hb' with ⟨q, rfl, hq⟩ | ⟨q, rfl, hq⟩
    · exact (complex_cmp x (hA p hp) (hA q hq)).imp (fun h => f.monotone h) (fun h => f.monotone h)
    · exact Or.inl ((f.monotone (split_cmp x t hp hq)).trans (hf q))
    · exact Or.inr ((f.monotone (split_cmp x t hq hp)).trans (hf p))
    · exact (complex_cmp x (hB p hp) (hB q hq)).imp (fun h => g.monotone h) (fun h => g.monotone h)

theorem moved_cont (p : P) :
    Continuous (fun z : I × OrderComplex P => moved z.1.1 z.2.1 p) := by
  classical
  have hval (q : P) : Continuous (fun z : I × OrderComplex P => z.2.1 q) :=
    (continuous_apply q).comp (continuous_subtype_val.comp continuous_snd)
  have htime : Continuous (fun z : I × OrderComplex P => z.1.1) :=
    continuous_subtype_val.comp continuous_fst
  unfold moved above
  exact (hval p).min (continuous_const.max (htime.sub
    (continuous_finsetSum _ (fun q _ => hval q))))

theorem hom_of_le (f g : P →o Q) (hf : f ≤ g) : (cMap f).Homotopic (cMap g) := by
  classical
  have hW : Continuous (fun z : I × OrderComplex P => z.2.1) :=
    continuous_subtype_val.comp continuous_snd
  have hM : Continuous (fun z : I × OrderComplex P => moved z.1.1 z.2.1) :=
    continuous_pi moved_cont
  have hC : Continuous (fun z : I × OrderComplex P => interpolate f g z.1.1 z.2.1) :=
    (push_cont f _ (hW.sub hM)).add (push_cont g _ hM)
  refine ⟨⟨⟨fun z => ⟨interpolate f g z.1.1 z.2.1, interpolate_mem f g hf _ _⟩,
    hC.subtype_mk _⟩, ?_, ?_⟩⟩
  · intro x
    apply Subtype.ext
    funext q
    simp [interpolate, cMap, orderComplexFun, moved_zero]
  · intro x
    apply Subtype.ext
    funext q
    simp [interpolate, cMap, orderComplexFun, moved_one]

theorem cMap_id : cMap (OrderHom.id : P →o P) = ContinuousMap.id (OrderComplex P) := by
  classical
  ext x p
  change orderComplexFun OrderHom.id x.1 p = x.1 p
  simp [orderComplexFun, Finset.sum_filter]

theorem cMap_comp (g : Q →o R) (f : P →o Q) :
    cMap (g.comp f) = (cMap g).comp (cMap f) := by
  classical
  ext x r
  change orderComplexFun (g.comp f) x.1 r = orderComplexFun g (orderComplexFun f x.1) r
  unfold orderComplexFun
  symm
  exact (Finset.sum_fiberwise_eq_sum_filter Finset.univ
    (Finset.univ.filter (fun q => g q = r)) (fun p => f p) x.1).trans (by
      congr 1
      ext p
      simp)

noncomputable def vertex (p : P) : OrderComplex P := by
  classical
  refine ⟨fun q => if q = p then 1 else 0, ?_⟩
  refine ⟨fun q => by by_cases h : q = p <;> simp [h], by simp, ?_⟩
  intro a ha b hb _
  have ha' : a = p := by simpa using ha
  have hb' : b = p := by simpa using hb
  simp [ha', hb']

open Classical in
theorem vertex_apply (p q : P) :
    (vertex p : P → ℝ) q = (if q = p then 1 else 0) := by
  classical
  rfl

theorem cMap_const (p : P) :
    cMap (OrderHom.const P p) = ContinuousMap.const (OrderComplex P) (vertex p) := by
  classical
  ext x q
  change orderComplexFun (OrderHom.const P p) x.1 q = (vertex p : P → ℝ) q
  by_cases h : p = q
  · subst q
    simp [orderComplexFun, vertex_apply, complex_sum]
  · simp [orderComplexFun, vertex_apply, h, Ne.symm h]

theorem contract_via (f : P →o P) (p : P)
    (h : (∀ x, x ≤ f x ∧ p ≤ f x) ∨ (∀ x, f x ≤ x ∧ f x ≤ p)) :
    ContractibleSpace (OrderComplex P) := by
  apply (contractible_iff_id_nullhomotopic _).2
  refine ⟨vertex p, ?_⟩
  rw [← cMap_id, ← cMap_const]
  rcases h with h | h
  · exact (hom_of_le OrderHom.id f (fun x => (h x).1)).trans
      (hom_of_le (OrderHom.const P p) f (fun x => (h x).2)).symm
  · exact (hom_of_le f OrderHom.id (fun x => (h x).1)).symm.trans
      (hom_of_le f (OrderHom.const P p) (fun x => (h x).2))

theorem contract_extremum (h : (∃ t : P, ∀ x, x ≤ t) ∨ (∃ b : P, ∀ x, b ≤ x)) :
    ContractibleSpace (OrderComplex P) := by
  rcases h with ⟨t, ht⟩ | ⟨b, hb⟩
  · exact contract_via (OrderHom.const P t) t (Or.inl (fun x => ⟨ht x, le_rfl⟩))
  · exact contract_via (OrderHom.const P b) b (Or.inr (fun x => ⟨hb x, le_rfl⟩))

theorem beat_equiv [DecidableEq P] (x : P) (f : P →o P)
    (havoid : ∀ y, f y ≠ x) (hfix : ∀ y, y ≠ x → f y = y)
    (h : f ≤ OrderHom.id ∨ OrderHom.id ≤ f) :
    Nonempty (ContinuousMap.HomotopyEquiv (OrderComplex P) (OrderComplex {y : P // y ≠ x})) := by
  let r : P →o {y : P // y ≠ x} :=
    ⟨fun y => ⟨f y, havoid y⟩, fun a b hab => f.monotone hab⟩
  let i : {y : P // y ≠ x} →o P := ⟨Subtype.val, fun _ _ hab => hab⟩
  have hri : r.comp i = OrderHom.id := by
    ext y
    exact hfix y.1 y.2
  have hir : i.comp r = f := by
    ext y
    rfl
  refine ⟨{toFun := cMap r, invFun := cMap i, left_inv := ?_, right_inv := ?_}⟩
  · rw [← cMap_comp, hir, ← cMap_id]
    exact h.elim (hom_of_le f OrderHom.id) (fun hh => (hom_of_le OrderHom.id f hh).symm)
  · rw [← cMap_comp, hri, cMap_id]

theorem beat [DecidableEq P] (x : P) (hx : IsBeatPoint x) :
    Nonempty (ContinuousMap.HomotopyEquiv (OrderComplex P) (OrderComplex {y : P // y ≠ x})) := by
  rcases hx with ⟨m, hm, hleast⟩ | ⟨m, hm, hgreat⟩
  · let f : P →o P :=
      ⟨fun y => if y = x then m else y, by
        intro a b hab
        by_cases ha : a = x <;> by_cases hb : b = x <;> simp [ha, hb]
        · subst a
          exact hleast b (lt_of_le_of_ne hab (Ne.symm hb))
        · subst b
          exact hab.trans hm.le
        · exact hab⟩
    apply beat_equiv x f
    · intro y
      change (if y = x then m else y) ≠ x
      split
      · exact hm.ne'
      · assumption
    · intro y hy
      change (if y = x then m else y) = y
      simp [hy]
    · right
      intro y
      change y ≤ (if y = x then m else y)
      split
      · subst y
        exact hm.le
      · exact le_rfl
  · let f : P →o P :=
      ⟨fun y => if y = x then m else y, by
        intro a b hab
        by_cases ha : a = x <;> by_cases hb : b = x <;> simp [ha, hb]
        · subst a
          exact hm.le.trans hab
        · subst b
          exact hgreat a (lt_of_le_of_ne hab ha)
        · exact hab⟩
    apply beat_equiv x f
    · intro y
      change (if y = x then m else y) ≠ x
      split
      · exact hm.ne
      · assumption
    · intro y hy
      change (if y = x then m else y) = y
      simp [hy]
    · left
      intro y
      change (if y = x then m else y) ≤ y
      split
      · subst y
        exact hm.le
      · exact le_rfl

theorem cone (K : Set (P → ℝ)) (h : IsConeSubcomplex K) : ContractibleSpace K := by
  classical
  obtain ⟨_, p, hp, hs⟩ := h
  let v : K := ⟨fun q => if q = p then 1 else 0, hp⟩
  let H : I × K → K := fun z =>
    ⟨fun q => (1 - z.1.1) * z.2.1 q + z.1.1 * (if q = p then 1 else 0),
      hs z.2.1 z.2.2 z.1.1 (unitInterval.nonneg _) (unitInterval.le_one _)⟩
  have hcont : Continuous H := by
    apply Continuous.subtype_mk
    apply continuous_pi
    intro q
    have ht : Continuous (fun z : I × K => z.1.1) :=
      continuous_subtype_val.comp continuous_fst
    have hx : Continuous (fun z : I × K => z.2.1 q) :=
      (continuous_apply q).comp (continuous_subtype_val.comp continuous_snd)
    exact ((continuous_const.sub ht).mul hx).add (ht.mul continuous_const)
  apply (contractible_iff_id_nullhomotopic _).2
  refine ⟨v, ⟨⟨⟨H, hcont⟩, ?_, ?_⟩⟩⟩
  · intro y
    apply Subtype.ext
    funext q
    simp [H]
  · intro y
    apply Subtype.ext
    funext q
    simp [H, v]

abbrev discreteBoolOrder : PartialOrder Bool where
  le a b := a = b
  lt a b := a = b ∧ ¬ b = a
  le_refl _ := rfl
  le_trans _ _ _ := Eq.trans
  le_antisymm _ _ h _ := h

theorem not_contractible_bool :
    letI : PartialOrder Bool := discreteBoolOrder
    ¬ ContractibleSpace (OrderComplex Bool) := by
  let : PartialOrder Bool := discreteBoolOrder
  intro hc
  let e : OrderComplex Bool → ℝ := fun x => x.1 false
  have he : Continuous e := (continuous_apply false).comp continuous_subtype_val
  have hconn : (e '' Set.univ).OrdConnected :=
    (isPreconnected_univ.image e he.continuousOn).ordConnected
  have hzero : 0 ∈ e '' Set.univ := by
    refine ⟨vertex true, Set.mem_univ _, ?_⟩
    classical
    simp [e, vertex_apply]
  have hone : 1 ∈ e '' Set.univ := by
    refine ⟨vertex false, Set.mem_univ _, ?_⟩
    classical
    simp [e, vertex_apply]
  have hhalf : (1 / 2 : ℝ) ∈ e '' Set.univ :=
    hconn.out hzero hone (by constructor <;> norm_num)
  obtain ⟨x, _, hx⟩ := hhalf
  have hfalse : x.1 false = 1 / 2 := hx
  have hsum := complex_sum x
  rw [Fintype.sum_bool] at hsum
  have htrue : x.1 true ≠ 0 := by
    intro h
    linarith
  have hfn : x.1 false ≠ 0 := by rw [hfalse]; norm_num
  have hcmp := complex_cmp x hfn htrue
  change false = true ∨ true = false at hcmp
  simp at hcmp

end OMA.Aux_mo_324263

theorem OMA.solution : type_of% @OMA.S_mo_324263.main := by
  open OMA.S_mo_324263 OMA.Aux_mo_324263 in
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro P Q _ _ _ _ f g h
    exact ⟨cMap f, cMap g, fun _ => rfl, fun _ => rfl, hom_of_le f g h⟩
  · intro P _ _ f p h
    exact contract_via f p h
  · intro P _ _ h
    exact contract_extremum h
  · intro P _ _ _ x hx
    exact beat x hx
  · intro P _ _ K h
    exact cone K h
  · exact ⟨Bool, inferInstance, discreteBoolOrder, by decide, not_contractible_bool⟩
