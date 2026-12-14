import OMAStatements.S_mo_283304
import Mathlib
open OMA.S_mo_283304
open OMA.S_mo_283304.Diagram
private theorem dc {V F : Type} [Fintype F] (D : Diagram V F) (h : V → ℝ) (s : F → Slope)
    (hn : ∀ f v, D.onFace f v → D.onFace f (D.neighbors f v).1 ∧ D.onFace f (D.neighbors f v).2)
    (he : ∀ f v w, D.onFace f v → D.onFace f w → h w-h v = s f (D.pos w-D.pos v)) (v : V) :
    D.defect (fun _ a b => h b-h a) v = D.defect (fun f a b => s f (D.pos b-D.pos a)) v := by
  classical
  unfold defect
  congr 1
  apply Finset.sum_congr rfl
  intro f _
  by_cases hv : D.onFace f v
  · simp [hv, he _ _ _ hv (hn _ _ hv).1, he _ _ _ hv (hn _ _ hv).2]
  · simp [hv]

theorem OMA.solution : type_of% @OMA.S_mo_283304.main := by
  classical
  intro V F _ _ D r hr hV hF hn geom k
  have vp (v) : D.pos v ∈ poly D := subset_convexHull ℝ _ (Set.mem_range_self v)
  have fc : cap D k ↔ D.lifted k := by
    constructor
    · rintro ⟨H,_,hz,hp,hk⟩
      refine ⟨fun v => H (D.pos v),fun v hv => hz _ ((geom.rim v).mp hv),?_,hk⟩
      intro f; obtain ⟨s,c,hs,_,he⟩ := hp f
      exact ⟨s,c,fun w => ⟨hs _ (vp w),he w⟩⟩
    · rintro ⟨h,hb,hp,hk⟩
      choose s c hc using hp
      obtain ⟨f0,_⟩ := hV r
      letI : Nonempty F := ⟨f0⟩
      let A (f : F) (x : Plane) := s f x+c f
      let H (x : Plane) := Finset.univ.inf' Finset.univ_nonempty (fun f => A f x)
      have upper (x) (f : F) : H x ≤ A f x := Finset.inf'_le _ (Finset.mem_univ f)
      have affine (f a b x y) (hab : a+b=1) : A f (a • x+b • y) = a*A f x+b*A f y := by
        simp [A,map_add,map_smul]; linear_combination -(c f)*hab
      have agree (f x) (hx : x ∈ cell D f) : H x = A f x := by
        apply le_antisymm (upper _ _); apply Finset.le_inf'; intro g _
        apply convexHull_min (t := {y | A f y ≤ A g y}) _ _ hx
        · rintro _ ⟨v,hv,rfl⟩; change s f _+c f ≤ s g _+c g
          rw [← (hc f v).2.mpr hv]; exact (hc g v).1
        · intro x hx y hy a b ha hb hab; change A f _ ≤ A g _
          rw [affine _ _ _ _ _ hab, affine _ _ _ _ _ hab]; exact add_le_add (mul_le_mul_of_nonneg_left hx ha) (mul_le_mul_of_nonneg_left hy hb)
      have vert (v) : H (D.pos v) = h v := by
        obtain ⟨f,hf⟩ := hV v; exact (agree _ _ ((geom.incidence _ _).mp hf)).trans ((hc _ _).2.mpr hf).symm
      refine ⟨H,⟨convex_convexHull ..,?_⟩,?_,?_,?_⟩
      · intro x _ y _ a b ha hb hab; apply Finset.le_inf'; intro f _
        rw [affine _ _ _ _ _ hab]; exact add_le_add (mul_le_mul_of_nonneg_left (upper x f) ha) (mul_le_mul_of_nonneg_left (upper y f) hb)
      · intro x hx
        have closedP : IsClosed (poly D) := ((Set.finite_range D.pos).isCompact_convexHull ℝ).isClosed
        have hin := frontier_subset_iff_isClosed.mpr closedP hx
        rw [geom.cover] at hin; obtain ⟨f,hf⟩ := Set.mem_iUnion.mp hin
        rw [agree _ _ hf]; apply convexHull_min (t := {y | A f y = 0}) _ _ (geom.rimSpan f ⟨hx,hf⟩)
        · rintro _ ⟨v,⟨hv,hr'⟩,rfl⟩; exact ((hc _ _).2.mpr hv).symm.trans (hb _ hr')
        · intro x hx y hy a b _ _ hab; change A f _ = 0; rw [affine _ _ _ _ _ hab,show A f x = 0 from hx, show A f y = 0 from hy]; ring
      · intro f; exact ⟨s f,c f,fun x _ => upper x f,agree f,fun w => by rw [vert]; exact (hc f w).2⟩
      · simpa only [vert] using hk
  rw [fc]
  constructor
  · rintro ⟨h,hb,hp,hk⟩
    choose s c hc using hp
    let gap (i : F × V) := if D.onFace i.1 i.2 then (1:ℝ) else s i.1 (D.pos i.2)+c i.1-h i.2
    have pos (i) : 0 < gap i := by
      dsimp [gap]; split_ifs with hi
      · norm_num
      · have := lt_of_le_of_ne (hc i.1 i.2).1 (fun e => hi ((hc _ _).2.mp e)); linarith
    obtain ⟨f,hf⟩ := hV r
    letI : Nonempty (F × V) := ⟨(f,r)⟩
    obtain ⟨i,_,hi⟩ := Finset.exists_min_image (Finset.univ : Finset (F × V)) gap Finset.univ_nonempty
    refine ⟨s,gap i,pos i,?_,?_⟩
    · have step {a b t} (e : D.Step s (gap i) a b t) : h b-h a ≤ t := by
        cases e with
        | rim a b ha hb' => simp [hb _ ha,hb _ hb']
        | face f v w hv d hd =>
          rw [map_sub, hd, (hc f a).2.mpr hv]
          split_ifs with hw
          · rw [(hc f b).2.mpr hw]; linarith
          · have hh := hi (f,b) (Finset.mem_univ _); simp [gap,hw] at hh; linarith
      have path {a b t} (p : Walk (D.Step s (gap i)) a b t) : h b-h a ≤ t := by
        induction p with
        | nil => simp
        | snoc _ e ih => linarith [step e]
      intro v t p; simpa using path p
    · intro v hv; rw [← dc D h s hn]; exact hk v hv
      intro f a b ha hb; rw [(hc f a).2.mpr ha,(hc f b).2.mpr hb,map_sub]; ring
  · rintro ⟨s,ε,hε,cy,hk⟩
    let E := D.Step s ε
    have edge (a b : V) : ∃ t, E a b t := by
      obtain ⟨f,hf⟩ := hV a
      exact ⟨_,Step.face f a b hf _ rfl⟩
    let S (v : V) : Set ℝ := {t | Walk E r v t}
    have ne (v) : (S v).Nonempty := by
      obtain ⟨t,ht⟩ := edge r v
      exact ⟨_,Walk.snoc (Walk.nil r) ht⟩
    have bd (v) : BddBelow (S v) := by
      obtain ⟨t,ht⟩ := edge v r
      refine ⟨-t,?_⟩; intro x hx; have := cy r _ (Walk.snoc hx ht); linarith
    let h (v : V) := sInf (S v) - sInf (S r)
    have diff {a b t} (e : E a b t) : h b-h a ≤ t := by
      have hh : sInf (S b)-t ≤ sInf (S a) := by
        apply le_csInf (ne a); intro x hx
        have := csInf_le (bd b) (show x+t ∈ S b from Walk.snoc hx e); linarith
      dsimp [h]; linarith
    have leq (f a b) (ha : D.onFace f a) := diff (Step.face (s:=s) (ε:=ε) f a b ha _ rfl)
    have eqn (f a b) (ha : D.onFace f a) (hb : D.onFace f b) : h b-h a = s f (D.pos b-D.pos a) := by
      have h1 := leq f a b ha; have h2 := leq f b a hb
      simp [ha,hb,map_sub] at h1 h2 ⊢; linarith
    refine ⟨h,?_,?_,?_⟩
    · intro v hv
      have h1 := diff (Step.rim r v hr hv); have h2 := diff (Step.rim v r hv hr)
      have hz : h r = 0 := sub_self _; linarith
    · intro f; obtain ⟨a,ha⟩ := hF f
      refine ⟨s f,h a-s f (D.pos a),?_⟩; intro w
      by_cases hw : D.onFace f w
      · have hh := eqn f a w ha hw; rw [map_sub] at hh; simp [hw]; constructor <;> linarith
      · have hh := leq f a w ha; simp [hw,map_sub] at hh; simp [hw]; constructor <;> linarith
    · intro v hv; rw [dc D h s hn eqn]; exact hk v hv
