import OMAStatements.S_mo_223124
open OMA.S_mo_223124
open CategoryTheory
universe u

namespace MO223124

open Set Opposite
open scoped Simplicial

abbrev A := Set (ULift.{u} ℕ)
abbrev J := {s : Set (A.{u}) // s.Countable}

noncomputable def v (a : A.{u}) (s : Set A.{u}) : ℝ := by
  classical
  exact if a ∈ s then 1 else 0

noncomputable def edge (a b : A.{u}) (t : ℝ) (s : Set A.{u}) : ℝ :=
  (1-t) * v a s + t * v b s

abbrev X (s : J.{u}) :=
  {x : Set A.{u} → ℝ // ∃ a ∉ s.val, ∃ b ∉ s.val, ∃ t ∈ Icc (0:ℝ) 1, x = edge a b t}

instance : OrderBot J.{u} where
  bot := ⟨∅, countable_empty⟩
  bot_le _ := empty_subset _

instance : SemilatticeSup J.{u} where
  sup a b := ⟨a.val ∪ b.val, a.prop.union b.prop⟩
  le_sup_left _ _ := subset_union_left
  le_sup_right _ _ := subset_union_right
  sup_le _ _ _ := union_subset

lemma outside (s : J.{u}) : ∃ a, a ∉ s.val := by
  by_contra! h
  have he : s.val = univ := eq_univ_of_forall h
  have hc := s.prop
  rw [he, countable_univ_iff] at hc
  letI : Countable A.{u} := hc
  have hn : Infinite (ULift.{u} ℕ) := inferInstance
  exact Cardinal.cantor (Cardinal.mk (ULift.{u} ℕ)) |>.not_ge
    (by rw [← Cardinal.mk_set]; exact (Cardinal.mk_le_aleph0_iff.mpr hc).trans (Cardinal.aleph0_le_mk _))

noncomputable def line (s : J.{u}) (a b : A.{u}) (ha : a ∉ s.val) (hb : b ∉ s.val) :
    C(unitInterval, X s) :=
  ⟨fun t => ⟨edge a b t, a, ha, b, hb, t, t.prop, rfl⟩,
    Continuous.subtype_mk (continuous_pi fun i =>
      ((continuous_const.sub continuous_subtype_val).mul continuous_const).add
        (continuous_subtype_val.mul continuous_const)) _⟩

lemma line_zero (s : J.{u}) (a b : A.{u}) (ha : a ∉ s.val) (hb : b ∉ s.val) :
    (line s a b ha hb 0).val = v a := by
  funext i
  change edge a b 0 i = _
  simp [edge]

lemma line_one (s : J.{u}) (a b : A.{u}) (ha : a ∉ s.val) (hb : b ∉ s.val) :
    (line s a b ha hb 1).val = v b := by
  funext i
  change edge a b 1 i = _
  simp [edge]

lemma conn (s : J.{u}) : PathConnectedSpace (X s) := by
  obtain ⟨a, ha⟩ := outside s
  refine ⟨⟨line s a a ha ha 0⟩, ?_⟩
  intro x y
  have reach (x : X s) : Joined (line s a a ha ha 0) x := by
    obtain ⟨b,hb,c,hc,t,ht,he⟩ := x.prop
    let z := line s a b ha hb 1
    refine Joined.trans (y := z) ⟨⟨line s a b ha hb, Subtype.ext ?_, rfl⟩⟩ ?_
    · exact (line_zero ..).trans (line_zero ..).symm
    · let q : C(unitInterval, unitInterval) :=
        ⟨fun r => ⟨r.val*t, ⟨mul_nonneg r.prop.1 ht.1, mul_le_one₀ r.prop.2 ht.1 ht.2⟩⟩,
          (continuous_subtype_val.mul continuous_const).subtype_mk (fun r =>
            ⟨mul_nonneg r.prop.1 ht.1, mul_le_one₀ r.prop.2 ht.1 ht.2⟩)⟩
      refine ⟨⟨(line s b c hb hc).comp q, Subtype.ext ?_, Subtype.ext ?_⟩⟩
      · change edge b c ((0:ℝ)*t) = z.val
        rw [zero_mul, show edge b c 0 = v b by funext i; simp [edge], line_one]
      · change edge b c ((1:ℝ)*t) = x.val
        rw [one_mul, he]
  exact (reach x).symm.trans (reach y)

abbrev I := (Cat.of J.{u})ᵒᵖ

noncomputable def obj (i : I.{u}) : TopCat.{u} := TopCat.of (X (i.unop : J.{u}))

noncomputable def diagram : I.{u} ⥤ TopCat.{u} where
  obj := obj
  map {i j} f := TopCat.ofHom (X := obj i) (Y := obj j) (by
    let h (x : X (i.unop : J.{u})) : ∃ a ∉ (j.unop : J.{u}).val,
        ∃ b ∉ (j.unop : J.{u}).val, ∃ t ∈ Icc (0:ℝ) 1, x.val = edge a b t := by
      obtain ⟨a, ha, b, hb, t, ht, h⟩ := x.prop
      exact ⟨a, fun h' => ha ((leOfHom (X := J.{u}) f.unop) h'), b,
        fun h' => hb ((leOfHom (X := J.{u}) f.unop) h'), t, ht, h⟩
    exact ⟨fun x => ⟨x.val, h x⟩, continuous_subtype_val.subtype_mk h⟩)
  map_id i := by
    apply TopCat.hom_ext
    apply ContinuousMap.ext
    intro x
    exact Subtype.ext rfl
  map_comp f g := by
    apply TopCat.hom_ext
    apply ContinuousMap.ext
    intro x
    exact Subtype.ext rfl

end MO223124
namespace MO223124

open Set Opposite Convexity
open scoped Simplicial

abbrev D (n : ℕ) := stdSimplex ℝ (Fin (n+1))

abbrev vertex {n : ℕ} (i : Fin (n+1)) : D n := stdSimplex.vertex i

abbrev base : I.{u} := op (⊥ : J.{u})

def incl {s t : J.{u}} (h : s ≤ t) : (op t : I.{u}) ⟶ op s :=
  (homOfLE h).op

abbrev B (i : I.{u}) := X (i.unop : J.{u})

noncomputable def eval (p : homotopyLimitPoints diagram.{u}) {i : I.{u}} {n : ℕ}
    (c : ComposableArrows (Over i) n) : C(D n, B i) :=
  (diagram.obj i).toSSetObjEquiv (op ⦋n⦌) (p.val i |>.app (op ⦋n⦌) c)

def overArrow {i j k : I.{u}} (f : i ⟶ j) (g : j ⟶ k) :
    Over.mk (f ≫ g) ⟶ Over.mk g := Over.homMk f

noncomputable def seg (p : homotopyLimitPoints diagram.{u}) {i j : I.{u}} (f : i ⟶ j) :
    C(D 1, B j) :=
  eval p (.mk₁ (overArrow f (𝟙 j)))

noncomputable def tri (p : homotopyLimitPoints diagram.{u}) {i j k : I.{u}}
    (f : i ⟶ j) (g : j ⟶ k) : C(D 2, B k) :=
  eval p (.mk₂ (overArrow f (g ≫ 𝟙 k)) (overArrow g (𝟙 k)))

noncomputable def face {n : ℕ} (i : Fin (n+2)) : D n → D (n+1) :=
  stdSimplex.map i.succAbove

lemma face_cont {n : ℕ} (i : Fin (n+2)) : Continuous (face i) :=
  stdSimplex.continuous_map _

lemma face_vertex {n : ℕ} (i : Fin (n+2)) (j : Fin (n+1)) :
    face i (vertex j) = vertex (i.succAbove j) :=
  stdSimplex.map_vertex _ _

lemma eval_face (p : homotopyLimitPoints diagram.{u}) {i : I.{u}} {n : ℕ}
    (c : ComposableArrows (Over i) (n+1)) (j : Fin (n+2)) (z : D n) :
    eval p ((nerve (Over i)).δ j c) z = eval p c (face j z) := by
  have h := ConcreteCategory.congr_hom ((p.val i).naturality (SimplexCategory.δ j).op) c
  change (p.val i).app (op ⦋n⦌) ((nerve (Over i)).δ j c) =
    (TopCat.toSSet.obj (diagram.obj i)).δ j ((p.val i).app (op ⦋n+1⦌) c) at h
  exact (congrArg (fun w => (diagram.obj i).toSSetObjEquiv (op ⦋n⦌) w z) h).trans
    (TopCat.toSSetObjEquiv_δ_apply _ _ _)

lemma eval_map (p : homotopyLimitPoints diagram.{u}) {i j : I.{u}} (f : i ⟶ j)
    {n : ℕ} (c : ComposableArrows (Over i) n) (z : D n) :
    (eval p ((nerveMap (Over.map f)).app (op ⦋n⦌) c) z).val = (eval p c z).val := by
  have e := ConcreteCategory.congr_hom (congr_app (p.prop f) (op ⦋n⦌)) c
  change (p.val j).app (op ⦋n⦌) ((nerveMap (Over.map f)).app (op ⦋n⦌) c) =
    (TopCat.toSSet.map (diagram.map f)).app (op ⦋n⦌) ((p.val i).app (op ⦋n⦌) c) at e
  unfold eval
  rw [e]
  rfl

lemma tri_face0 (p : homotopyLimitPoints diagram.{u}) {i j k : I.{u}}
    (f : i ⟶ j) (g : j ⟶ k) (z : D 1) :
    tri p f g (face 0 z) = seg p g z := by
  rw [tri, ← eval_face]
  congr 2

lemma tri_face1 (p : homotopyLimitPoints diagram.{u}) {i j k : I.{u}}
    (f : i ⟶ j) (g : j ⟶ k) (z : D 1) :
    tri p f g (face 1 z) = seg p (f ≫ g) z := by
  rw [tri, ← eval_face]
  congr 2
  apply ComposableArrows.ext₁ <;> first | rfl | apply Subsingleton.elim

lemma tri_face2 (p : homotopyLimitPoints diagram.{u}) {i j k : I.{u}}
    (f : i ⟶ j) (g : j ⟶ k) (z : D 1) :
    (tri p f g (face 2 z)).val = (seg p f z).val := by
  rw [tri, ← eval_face, seg, ← eval_map p g]
  congr 3
  rw [nerveMap_app_mk₁]
  apply ComposableArrows.ext₁ <;> first | rfl | apply Subsingleton.elim

lemma seg_start (p : homotopyLimitPoints diagram.{u}) {i j : I.{u}} (f : i ⟶ j) :
    (seg p f (vertex 0)).val =
      (eval p (i := i) (.mk₀ (Over.mk (𝟙 i))) (vertex 0)).val := by
  have hf : face (1 : Fin 2) (vertex 0) = vertex 0 := by rw [face_vertex]; rfl
  rw [seg, ← hf, ← eval_face, ← eval_map p f]
  congr 3
  rw [nerveMap_app_mk₀]
  apply ComposableArrows.ext₀
  rfl

end MO223124
namespace MO223124

open Set

lemma frontier_zero {T : Type*} [TopologicalSpace T] {a b c : T → ℝ}
    (ha : Continuous a) (hb : Continuous b) (hc : Continuous c)
    (hz : ∀ t, a t = 0 ∨ b t = 0 ∨ c t = 0)
    {t : T} (ht : t ∈ frontier {t | a t = 0}) :
    a t = 0 ∧ (b t = 0 ∨ c t = 0) := by
  have ha' : IsClosed {t | a t = 0} := isClosed_eq ha continuous_const
  refine ⟨?_, ?_⟩
  · have hh := frontier_subset_closure ht
    rwa [ha'.closure_eq] at hh
  ·
    have hm : {t | a t = 0}ᶜ ⊆ {t | b t = 0} ∪ {t | c t = 0} := by
      intro x hx
      exact (hz x).resolve_left hx
    have hclosed : IsClosed ({t | b t = 0} ∪ {t | c t = 0}) :=
      (isClosed_eq hb continuous_const).union (isClosed_eq hc continuous_const)
    have ht' : t ∈ closure ({t | a t = 0}ᶜ) :=
      frontier_subset_closure (by simpa only [frontier_compl] using ht)
    exact (closure_minimal hm hclosed) ht'

abbrev C3 := AddCircle (3 : ℝ)

noncomputable def q (r : ℝ) : C3 := QuotientAddGroup.mk r

lemma q_cont : Continuous q := AddCircle.continuous_mk' 3

lemma q_add (r : ℝ) : q (r+3) = q r := by
  change QuotientAddGroup.mk' _ (r+3) = QuotientAddGroup.mk' _ r
  rw [map_add]
  exact add_eq_left.mpr (AddCircle.coe_period (3:ℝ))

noncomputable def loop (a b c : ℝ) : C3 := by
  classical
  exact if a = 0 then q (1+c) else q (b-c)

lemma loop_cont {T : Type*} [TopologicalSpace T] {a b c : T → ℝ}
    (ha : Continuous a) (hb : Continuous b) (hc : Continuous c)
    (hs : ∀ t, a t + b t + c t = 1)
    (hz : ∀ t, a t = 0 ∨ b t = 0 ∨ c t = 0) :
    Continuous (fun t => loop (a t) (b t) (c t)) := by
  classical
  unfold loop
  apply Continuous.if _ (q_cont.comp (continuous_const.add hc)) (q_cont.comp (hb.sub hc))
  intro t ht
  change q (1 + c t) = q (b t - c t)
  obtain ⟨h, hb' | hc'⟩ := frontier_zero ha hb hc hz ht
  · have hc1 : c t = 1 := by linarith [hs t]
    rw [hb', hc1]
    convert q_add (-1) using 1 <;> norm_num
  · have hb1 : b t = 1 := by linarith [hs t]
    simp [hb1, hc']

lemma lift_contract {V : Type*} [TopologicalSpace V] [AddCommGroup V] [Module ℝ V]
    [ContinuousAdd V] [ContinuousSMul ℝ V] {s : Set V} (hs : Convex ℝ s)
    (g : C(s,C3)) (o : s) (e : ℝ) (he : g o = q e) :
    ∃ l : C(s,ℝ), q ∘ l = g ∧ l o = e := by
  let h : C(unitInterval × s,s) :=
    ⟨fun z => ⟨(1-z.1.val) • o.val + z.1.val • z.2.val,
      hs o.prop z.2.prop (sub_nonneg.mpr z.1.prop.2) z.1.prop.1 (by ring)⟩, by fun_prop⟩
  let H := g.comp h
  have h0 (x : s) : H (0,x) = q ((ContinuousMap.const s e) x) := by
    change g ⟨(1-(0:ℝ)) • o.val + (0:ℝ) • x.val, _⟩ = q e
    simpa using he
  let hc : IsCoveringMap q := AddCircle.isCoveringMap_coe (3:ℝ)
  let L := hc.liftHomotopy H (ContinuousMap.const s e) h0
  let l : C(s,ℝ) := L.comp ⟨fun x => (1,x), by fun_prop⟩
  have hl := hc.liftHomotopy_lifts H (ContinuousMap.const s e) h0
  refine ⟨l, funext fun x => ?_, ?_⟩
  · have h1 := congr_fun hl ((1 : unitInterval),x)
    change q (l x) = H (1,x) at h1
    refine h1.trans (congrArg g (Subtype.ext ?_))
    change (1-(1:ℝ)) • o.val + (1:ℝ) • x.val = x.val
    simp
  · have hz := hc.liftHomotopy_zero H (ContinuousMap.const s e) h0 o
    have hh : ∀ t : unitInterval, H (t,o) = q e := by
      intro t
      change g ⟨(1-t.val) • o.val + t.val • o.val, _⟩ = q e
      refine (congrArg g (Subtype.ext ?_)).trans he
      simp [← add_smul]
    have hh' : q ∘ (fun t : unitInterval => L (t,o)) = q ∘ (fun _ => e) :=
      funext fun t => (congr_fun hl (t,o)).trans (hh t)
    have hL := hc.eq_of_comp_eq (g₁ := fun t : unitInterval => L (t,o))
      (g₂ := fun _ => e) (by fun_prop) continuous_const hh' 0 hz
    exact congr_fun hL 1

end MO223124
namespace MO223124

open Set

lemma wind (a b c : D 2 → ℝ) (ha : Continuous a) (hb : Continuous b) (hc : Continuous c)
    (hs : ∀ t, a t + b t + c t = 1)
    (hz : ∀ t, a t = 0 ∨ b t = 0 ∨ c t = 0)
    (ha2 : a (vertex 2) = 1) (hb2 : b (vertex 2) = 0) (hc2 : c (vertex 2) = 0)
    (hb1 : b (vertex 1) = 1) (hc1 : c (vertex 1) = 0)
    (ha0 : a (vertex 0) = 0) (hb0 : b (vertex 0) = 0) (hc0 : c (vertex 0) = 1)
    (hab : ∀ t, c (face 0 t) = 0) (hbc : ∀ t, a (face 2 t) = 0) :
    ∃ t, b (face 1 t) = 1 := by
  classical
  by_contra! h
  let G : C(D 2,C3) := ⟨fun t => loop (a t) (b t) (c t), loop_cont ha hb hc hs hz⟩
  obtain ⟨L, hL, hL2⟩ := lift_contract (convex_stdSimplex ℝ _) G (vertex 2) 0 (by
    change loop _ _ _ = _
    simp [loop,ha2,hb2,hc2])
  have eqL (i : Fin 3) (f : D 1 → ℝ) (hf : Continuous f)
      (hp : ∀ t, q (f t) = G (face i t)) (j : Fin 2)
      (hj : L (face i (vertex j)) = f (vertex j)) :
      ∀ t, L (face i t) = f t := by
    have H := (AddCircle.isCoveringMap_coe (3:ℝ)).eq_of_comp_eq
      (L.continuous.comp (face_cont i)) hf
      (show q ∘ (fun t => L (face i t)) = q ∘ f from funext fun t =>
        (congr_fun hL (face i t)).trans (hp t).symm)
      (vertex j) hj
    exact congr_fun H
  have f01 : face (0 : Fin 3) (vertex 1) = vertex 2 := face_vertex _ _
  have f00 : face (0 : Fin 3) (vertex 0) = vertex 1 := face_vertex _ _
  have f21 : face (2 : Fin 3) (vertex 1) = vertex 1 := face_vertex _ _
  have f20 : face (2 : Fin 3) (vertex 0) = vertex 0 := face_vertex _ _
  have f11 : face (1 : Fin 3) (vertex 1) = vertex 2 := face_vertex _ _
  have f10 : face (1 : Fin 3) (vertex 0) = vertex 0 := face_vertex _ _
  have e1 : L (vertex 1) = 1 := by
    have H := eqL 0 (fun t => b (face 0 t)) (hb.comp (face_cont 0)) (fun t => by
      change q _ = loop _ _ _
      by_cases hk : a (face 0 t) = 0
      · have : b (face 0 t) = 1 := by linarith [hs (face 0 t),hab t]
        simp [loop,hk,hab t,this]
      · simp [loop,hk,hab t]) 1 (by rw [f01,hL2,hb2]) (vertex 0)
    simpa [f00,hb1] using H
  have e0 : L (vertex 0) = 2 := by
    have H := eqL 2 (fun t => 1 + c (face 2 t)) (continuous_const.add (hc.comp (face_cont 2)))
      (fun t => by change q _ = loop _ _ _; simp [loop,hbc t]) 1
      (by rw [f21,e1,hc1,add_zero]) (vertex 0)
    rw [f20,hc0] at H
    norm_num at H ⊢
    exact H
  let a' := a ∘ face (1 : Fin 3)
  let b' := b ∘ face (1 : Fin 3)
  let c' := c ∘ face (1 : Fin 3)
  let m := fun t => if c' t = 0 then b' t else a' t - b' t - 1
  have hm : Continuous m := by
    apply Continuous.if _ (hb.comp (face_cont 1))
      (((ha.comp (face_cont 1)).sub (hb.comp (face_cont 1))).sub continuous_const)
    intro t ht
    have hz' (x : D 1) : c' x = 0 ∨ a' x = 0 ∨ b' x = 0 := by
      rcases hz (face 1 x) with H | H | H
      · exact Or.inr (Or.inl H)
      · exact Or.inr (Or.inr H)
      · exact Or.inl H
    obtain ⟨H, H' | H'⟩ := frontier_zero (hc.comp (face_cont 1))
      (ha.comp (face_cont 1)) (hb.comp (face_cont 1)) hz' ht
    · exact (h t (by change b (face 1 t) = 1; change c (face 1 t) = 0 at H; change a (face 1 t) = 0 at H'; linarith [hs (face 1 t)])).elim
    · change b' t = a' t - b' t - 1
      have hh : a' t + b' t + c' t = 1 := hs _
      linarith
  have H := eqL 1 m hm (fun t => by
    change q (if c' t = 0 then b' t else a' t - b' t - 1) = loop (a' t) (b' t) (c' t)
    have hh : a' t + b' t + c' t = 1 := hs _
    have hz' : a' t = 0 ∨ b' t = 0 ∨ c' t = 0 := hz _
    by_cases hct : c' t = 0
    · have hat : a' t ≠ 0 := fun h' => h t (by change b' t = 1; linarith)
      simp [loop,hct,hat]
    · rw [if_neg hct, loop]
      by_cases hat : a' t = 0
      · rw [if_pos hat, ← q_add (a' t - b' t - 1)]
        congr 1
        linarith
      · have hbt := (hz'.resolve_left hat).resolve_right hct
        rw [if_neg hat]
        congr 1
        linarith) 1 (by
          change L (face 1 (vertex 1)) =
            (if c (face 1 (vertex 1)) = 0 then b (face 1 (vertex 1))
              else a (face 1 (vertex 1)) - b (face 1 (vertex 1)) - 1)
          simp [f11,hL2,hc2,hb2]) (vertex 0)
  change L (face 1 (vertex 0)) =
    (if c (face 1 (vertex 0)) = 0 then b (face 1 (vertex 0))
      else a (face 1 (vertex 0)) - b (face 1 (vertex 0)) - 1) at H
  norm_num [f10,e0,hc0,ha0,hb0] at H

end MO223124
namespace MO223124

open Set Opposite
open scoped Simplicial

lemma seg_end (p : homotopyLimitPoints diagram.{u}) {i j : I.{u}} (f : i ⟶ j) :
    seg p f (vertex 1) = eval p (.mk₀ (Over.mk (𝟙 j))) (vertex 0) := by
  have hf : face (0 : Fin 2) (vertex 0) = vertex 1 := face_vertex _ _
  rw [seg, ← hf, ← eval_face]
  congr 2
  apply ComposableArrows.ext₀
  rfl

lemma mass_empty {s : J.{u}} (x : X s) : x.val ∅ = 0 := by
  obtain ⟨a,ha,b,hb,t,ht,h⟩ := x.prop
  simp [h,edge,v]

lemma mass_univ {s : J.{u}} (x : X s) : x.val univ = 1 := by
  obtain ⟨a,ha,b,hb,t,ht,h⟩ := x.prop
  simp [h,edge,v]

lemma mass_disj {s : J.{u}} (x : X s) {a b : Set A.{u}} (h : Disjoint a b) :
    x.val (a ∪ b) = x.val a + x.val b := by
  classical
  obtain ⟨i,hi,j,hj,t,ht,hx⟩ := x.prop
  have V (k : A.{u}) : v k (a ∪ b) = v k a + v k b := by
    by_cases h₁ : k ∈ a <;> by_cases h₂ : k ∈ b <;> simp [v,h₁,h₂]
    exact (Set.disjoint_left.mp h h₁ h₂).elim
  rw [hx]
  simp only [edge, V]
  ring

lemma mass_mem {s : J.{u}} (x : X s) {r : Set A.{u}} (hr : r ⊆ s.val) :
    x.val r = 0 := by
  obtain ⟨a,ha,b,hb,t,ht,h⟩ := x.prop
  simp [h,edge,v, show a ∉ r from fun H => ha (hr H), show b ∉ r from fun H => hb (hr H)]

lemma mass_cover {s : J.{u}} (x : X s) {a b c : Set A.{u}}
    (hab : Disjoint a b) (hac : Disjoint a c) (hbc : Disjoint b c) :
    x.val a = 0 ∨ x.val b = 0 ∨ x.val c = 0 := by
  classical
  obtain ⟨i,hi,j,hj,t,ht,hx⟩ := x.prop
  have H (r : Set A.{u}) (h₁ : i ∉ r) (h₂ : j ∉ r) : x.val r = 0 := by
    simp [hx,edge,v,h₁,h₂]
  by_cases ia : i ∈ a
  · by_cases jb : j ∈ b
    · exact Or.inr (Or.inr (H c (fun h => Set.disjoint_left.mp hac ia h)
        (fun h => Set.disjoint_left.mp hbc jb h)))
    · exact Or.inr (Or.inl (H b (fun h => Set.disjoint_left.mp hab ia h) jb))
  · by_cases ja : j ∈ a
    · by_cases ib : i ∈ b
      · exact Or.inr (Or.inr (H c (fun h => Set.disjoint_left.mp hbc ib h)
          (fun h => Set.disjoint_left.mp hac ja h)))
      · exact Or.inr (Or.inl (H b ib (fun h => Set.disjoint_left.mp hab ja h)))
    · exact Or.inl (H a ia ja)

lemma mass_cont {T : Type*} [TopologicalSpace T] {s : J.{u}}
    (p : C(T,X s)) (r : Set A.{u}) : Continuous fun t => (p t).val r :=
  (continuous_apply r).comp (continuous_subtype_val.comp p.continuous)

lemma mass_one_path (p : C(D 1,X (⊥ : J.{u}))) (s : J.{u}) :
    ∃ t : J.{u}, s ≤ t ∧ ∀ z, (p z).val t.val = 1 := by
  classical
  obtain ⟨d,hd,hdd⟩ := TopologicalSpace.SeparableSpace.exists_countable_dense
    (α := D 1)
  have ex (z : d) : ∃ a b t, (p z.val).val = edge a b t := by
    obtain ⟨a,ha,b,hb,t,ht,he⟩ := (p z.val).prop
    exact ⟨a,b,t,he⟩
  choose a b t ht using ex
  letI : Countable d := hd
  let T : J.{u} := ⟨s.val ∪ (range a ∪ range b),
    s.prop.union ((countable_range a).union (countable_range b))⟩
  refine ⟨T, subset_union_left, ?_⟩
  have H : d ⊆ {z | (p z).val T.val = 1} := by
    intro z hz
    have h₁ : a ⟨z,hz⟩ ∈ T.val := Or.inr (Or.inl (mem_range_self _))
    have h₂ : b ⟨z,hz⟩ ∈ T.val := Or.inr (Or.inr (mem_range_self _))
    change (p z).val T.val = 1
    rw [ht ⟨z,hz⟩]
    simp [edge,v,h₁,h₂]
  have hC := closure_minimal H (isClosed_eq (mass_cont p T.val) continuous_const)
  rw [hdd.closure_eq] at hC
  exact fun z => hC (mem_univ z)

lemma mass_comp {s : J.{u}} (x : X s) (r : Set A.{u}) :
    x.val r + x.val rᶜ = 1 := by
  rw [← mass_disj x disjoint_compl_right, union_compl_self, mass_univ]

lemma small_cover (p : C(D 1,X (⊥ : J.{u}))) :
    ∃ f : Finset A.{u}, ∀ z, ∃ a ∈ f, 0 < (p z).val {a} := by
  classical
  let U (a : A.{u}) : Set (D 1) := {z | 0 < (p z).val {a}}
  have ho (a : A.{u}) : IsOpen (U a) := isOpen_lt continuous_const (mass_cont p _)
  have hc : univ ⊆ ⋃ a, U a := by
    intro z _
    obtain ⟨a,ha,b,hb,t,ht,he⟩ := (p z).prop
    rw [mem_iUnion]
    by_cases h : t < 1
    · refine ⟨a, ?_⟩
      change 0 < (p z).val {a}
      rw [he]
      by_cases h' : b = a <;> simp [edge,v,h'] <;> linarith
    · refine ⟨b, ?_⟩
      change 0 < (p z).val {b}
      rw [he]
      by_cases h' : a = b <;> simp [edge,v,h'] <;> linarith
  obtain ⟨f,hf⟩ := isCompact_univ.elim_finite_subcover U ho hc
  exact ⟨f, fun z => by simpa [U] using hf (mem_univ z)⟩

lemma mass_avoid {s : J.{u}} (x : X s) (r : Set A.{u}) (a : A.{u})
    (hr : x.val r = 1) (ha : 0 < x.val {a}) : a ∈ r := by
  by_contra hn
  have hd : Disjoint r ({a} : Set A.{u}) := Set.disjoint_singleton_right.mpr hn
  have hle : x.val (r ∪ {a}) ≤ 1 := by
    classical
    obtain ⟨i,hi,j,hj,t,ht,h⟩ := x.prop
    rw [h]
    by_cases h₁ : i ∈ r ∪ {a} <;> by_cases h₂ : j ∈ r ∪ {a} <;>
      simp only [edge,v,if_pos,if_neg,ite_false,h₁,h₂,zero_mul,mul_zero,mul_one] <;> linarith [ht.1,ht.2]
  linarith [mass_disj x hd]

set_option maxHeartbeats 2000000 in
lemma empty_diagram : IsEmpty (homotopyLimitPoints diagram.{u}) := by
  classical
  refine ⟨fun p => ?_⟩
  let P (s : J.{u}) := seg p (incl (bot_le : (⊥ : J.{u}) ≤ s))
  let step (s : J.{u}) := (mass_one_path (P s) s).choose
  have hstep (s : J.{u}) := (mass_one_path (P s) s).choose_spec
  let S : ℕ → J.{u} := fun n => step^[n+1] ⊥
  have hS (n : ℕ) : S (n+1) = step (S n) := Function.iterate_succ_apply' .. 
  have hmono : Monotone S := monotone_nat_of_le_succ (fun n => by rw [hS]; exact (hstep _).1)
  let T : J.{u} := ⟨⋃ n, (S n).val, countable_iUnion fun n => (S n).prop⟩
  have hT (n : ℕ) : S n ≤ T := fun a ha => mem_iUnion.mpr ⟨n,ha⟩
  have start (s : J.{u}) : (P s (vertex 0)).val s.val = 0 := by
    dsimp only [P]
    rw [seg_start]
    exact mass_mem _ (Subset.rfl)
  have finish (s : J.{u}) (n : ℕ) : (P s (vertex 1)).val (S n).val = 1 := by
    have h0 := (hstep (⊥ : J.{u})).2 (vertex 1)
    have h0' : (P s (vertex 1)).val (S 0).val = 1 := by
      change (P s (vertex 1)).val (step ⊥).val = 1
      dsimp only [P] at h0 ⊢
      rw [seg_end] at h0 ⊢
      exact h0
    have hap := mass_comp (P s (vertex 1)) (S n).val
    have hsub : (S 0).val ⊆ (S n).val := hmono (Nat.zero_le n)
    have hmonoMass : (P s (vertex 1)).val (S 0).val ≤ (P s (vertex 1)).val (S n).val := by
      obtain ⟨a,ha,b,hb,t,ht,he⟩ := (P s (vertex 1)).prop
      rw [he]
      have hv (i : A.{u}) : v i (S 0).val ≤ v i (S n).val := by
        by_cases H : i ∈ (S 0).val
        · simp [v,H,hsub H]
        · by_cases H' : i ∈ (S n).val <;> simp [v,H,H']
      exact add_le_add (mul_le_mul_of_nonneg_left (hv a) (by linarith [ht.2]))
        (mul_le_mul_of_nonneg_left (hv b) ht.1)
    have hp : 0 ≤ (P s (vertex 1)).val (S n).valᶜ := by
      obtain ⟨a,ha,b,hb,t,ht,he⟩ := (P s (vertex 1)).prop
      rw [he]
      unfold edge
      have nv (a : A.{u}) (r : Set A.{u}) : 0 ≤ v a r := by
        by_cases H : a ∈ r <;> simp [v,H]
      exact add_nonneg (mul_nonneg (by linarith [ht.2]) (nv ..)) (mul_nonneg ht.1 (nv ..))
    linarith
  have hit (n : ℕ) : ∃ z, (P T z).val ((S (n+1)).val \ (S n).val) = 1 := by
    let a := (S n).val
    let b := (S (n+1)).val \ a
    let c := (S (n+1)).valᶜ
    have hab : Disjoint a b := disjoint_sdiff_right
    have hac : Disjoint a c := disjoint_left.mpr fun x hx hx' => hx' (hmono (Nat.le_succ n) hx)
    have hbc : Disjoint b c := disjoint_left.mpr fun x hx hx' => hx' hx.1
    have hun : a ∪ b = (S (n+1)).val := by
      have hh : a ⊆ (S (n+1)).val := hmono (Nat.le_succ n)
      ext x
      change x ∈ a ∪ ((S (n+1)).val \ a) ↔ x ∈ (S (n+1)).val
      simp only [mem_union,mem_sdiff]
      constructor
      · rintro (H | H)
        · exact hh H
        · exact H.1
      · intro H
        by_cases H' : x ∈ a
        · exact Or.inl H'
        · exact Or.inr ⟨H,H'⟩
    let g := incl (bot_le : (⊥ : J.{u}) ≤ S n)
    let f := incl (hT n)
    let Q := tri p f g
    have q0 (z) : Q (face 0 z) = P (S n) z := tri_face0 p f g z
    have q1 (z) : Q (face 1 z) = P T z := by
      exact (tri_face1 p f g z).trans (congrArg (fun k => seg p k z) (by rfl))
    have q2 (z) : (Q (face 2 z)).val = (seg p f z).val := tri_face2 p f g z
    have ab (z) : (Q (face 0 z)).val c = 0 := by
      have hz := (hstep (S n)).2 z
      change (P (S n) z).val (step (S n)).val = 1 at hz
      rw [← hS] at hz
      have h := mass_comp (P (S n) z) (S (n+1)).val
      rw [q0]
      linarith
    have bc (z) : (Q (face 2 z)).val a = 0 := by rw [q2]; exact mass_mem _ Subset.rfl
    have v2 : Q (vertex 2) = P (S n) (vertex 1) := by
      simpa only [show face (0 : Fin 3) (vertex 1) = vertex 2 from face_vertex _ _] using q0 (vertex 1)
    have v1 : Q (vertex 1) = P (S n) (vertex 0) := by
      simpa only [show face (0 : Fin 3) (vertex 0) = vertex 1 from face_vertex _ _] using q0 (vertex 0)
    have v0 : Q (vertex 0) = P T (vertex 0) := by
      simpa only [show face (1 : Fin 3) (vertex 0) = vertex 0 from face_vertex _ _] using q1 (vertex 0)
    have eq (z) : (Q z).val a + (Q z).val b + (Q z).val c = 1 := by
      rw [← mass_disj _ hab, hun]
      exact mass_comp _ _
    have c2 : (Q (vertex 2)).val c = 0 := by
      simpa only [show face (0 : Fin 3) (vertex 1) = vertex 2 from face_vertex _ _] using ab (vertex 1)
    have c1 : (Q (vertex 1)).val c = 0 := by
      simpa only [show face (0 : Fin 3) (vertex 0) = vertex 1 from face_vertex _ _] using ab (vertex 0)
    have a2 : (Q (vertex 2)).val a = 1 := v2 ▸ finish (S n) n
    have a1 : (Q (vertex 1)).val a = 0 := v1 ▸ start (S n)
    have a0 : (Q (vertex 0)).val a = 0 := by
      simpa only [show face (2 : Fin 3) (vertex 0) = vertex 0 from face_vertex _ _] using bc (vertex 0)
    have bun : (P T (vertex 0)).val (S (n+1)).val = 0 := by
      have h := seg_start p (incl (bot_le : (⊥ : J.{u}) ≤ T))
      change (P T (vertex 0)).val = _ at h
      rw [h]
      exact mass_mem _ (hT _)
    have b0 : (Q (vertex 0)).val b = 0 := by
      have h := mass_disj (Q (vertex 0)) hab
      rw [hun,v0,bun] at h
      rw [← v0,a0] at h
      linarith
    obtain ⟨z,hz⟩ := wind (fun z => (Q z).val a) (fun z => (Q z).val b)
      (fun z => (Q z).val c) (mass_cont Q a) (mass_cont Q b) (mass_cont Q c)
      eq (fun z => mass_cover (Q z) hab hac hbc) a2 (by linarith [eq (vertex 2)]) c2
      (by linarith [eq (vertex 1)]) c1 a0 b0 (by linarith [eq (vertex 0)]) ab bc
    refine ⟨z, ?_⟩
    change (P T z).val b = 1
    rwa [q1] at hz
  obtain ⟨k,hk⟩ := small_cover (P T)
  have hx (n : ℕ) : ∃ a : ↥k, a.val ∈ (S (n+1)).val \ (S n).val := by
    obtain ⟨z,hz⟩ := hit n
    obtain ⟨a,ha,ha'⟩ := hk z
    exact ⟨⟨a,ha⟩, mass_avoid _ _ _ hz ha'⟩
  choose a ha using hx
  have hi : Function.Injective a := by
    intro n m h
    rcases lt_trichotomy n m with hn | rfl | hm
    · exact ((ha m).2 (hmono (Nat.succ_le_of_lt hn) (h ▸ (ha n).1))).elim
    · rfl
    · exact ((ha n).2 (hmono (Nat.succ_le_of_lt hm) (h.symm ▸ (ha m).1))).elim
  haveI : Finite ℕ := Finite.of_injective a hi
  exact not_finite ℕ

end MO223124

open MO223124

theorem OMA.solution : type_of% @OMA.S_mo_223124.main := by
  refine ⟨Cat.of J, ?_, diagram, fun i => conn i.unop, empty_diagram⟩
  exact inferInstanceAs (IsFiltered J)
