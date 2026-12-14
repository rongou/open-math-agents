import OMAStatements.S_mo_357041
import Mathlib

open MeasureTheory Set
open scoped Pointwise
open OMA.S_mo_357041
namespace OMA.MO357041

abbrev XY := ℝ × ℝ

def sq : Set XY := Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1

def st : Set XY := {z | 0 ≤ z.1 ∧ 0 ≤ z.2 ∧ z.1 + z.2 ≤ 1}

abbrev tri := triangle

def par (p u v : XY) : Set XY := convexHull ℝ ({p,p+u,p+v,p+u+v} : Set XY)

lemma compact_tri (a b c : XY) : IsCompact (tri a b c) := by
  unfold tri triangle
  apply Set.Finite.isCompact_convexHull
  simp

lemma tri_a (a b c : XY) : a ∈ tri a b c := subset_convexHull ℝ _ (by simp)
lemma tri_b (a b c : XY) : b ∈ tri a b c := subset_convexHull ℝ _ (by simp)
lemma tri_c (a b c : XY) : c ∈ tri a b c := subset_convexHull ℝ _ (by simp)

lemma sq_hull : sq = convexHull ℝ ({(0,0),(1,0),(0,1),(1,1)} : Set XY) := by
  have h : Icc (0 : ℝ) 1 = convexHull ℝ ({0,1} : Set ℝ) := by rw [convexHull_pair, segment_eq_Icc (by norm_num : (0:ℝ) ≤ 1)]
  rw [sq, h, ← convexHull_prod (R := ℝ)]
  congr 1
  ext ⟨x,y⟩
  simp [and_or_left, and_comm, or_comm, or_left_comm]

lemma st_hull : st = tri (0,0) (1,0) (0,1) := by
  apply Subset.antisymm
  · rintro ⟨x,y⟩ (h : 0 ≤ x ∧ 0 ≤ y ∧ x+y ≤ 1)
    have hc := convex_convexHull ℝ ({(0,0),(1,0),(0,1)} : Set XY)
    have h0 := tri_a (0,0) (1,0) (0,1)
    have h1 := tri_b (0,0) (1,0) (0,1)
    have h2 := tri_c (0,0) (1,0) (0,1)
    by_cases hy : y = 1
    · have hx : x = 0 := by linarith [h.1,h.2.2]
      simpa [hx,hy] using h2
    · have hy' : 0 < 1-y := by linarith [h.1,h.2.2, lt_or_gt_of_ne hy |>.resolve_right (by linarith [h.1,h.2.2])]
      have hd : 0 ≤ x/(1-y) := div_nonneg h.1 hy'.le
      have hd' : x/(1-y) ≤ 1 := (div_le_iff₀ hy').mpr (by linarith [h.2.2])
      have hm := hc h0 h1 (sub_nonneg.mpr hd') hd (sub_add_cancel 1 (x/(1-y)))
      have he : (1-x/(1-y)) • ((0,0) : XY) + (x/(1-y)) • ((1,0) : XY) = (x/(1-y),0) := by
        ext <;> simp [Prod.smul_mk]
      rw [he] at hm
      have hf := hc hm h2 hy'.le h.2.1 (sub_add_cancel 1 y)
      have hh : (1-y) • ((x/(1-y),0) : XY) + y • ((0,1) : XY) = (x,y) := by
        ext <;> simp [Prod.smul_mk, mul_div_cancel₀, mul_comm, hy'.ne']
      rwa [hh] at hf
  · apply convexHull_min
    · intro z hz
      simp only [mem_insert_iff, mem_singleton_iff] at hz
      rcases hz with rfl | rfl | rfl <;> norm_num [st]
    · intro p hp q hq a b ha hb hab
      obtain ⟨hp1,hp2,hp3⟩ := hp
      obtain ⟨hq1,hq2,hq3⟩ := hq
      change 0 ≤ a*p.1+b*q.1 ∧ 0 ≤ a*p.2+b*q.2 ∧ a*p.1+b*q.1+(a*p.2+b*q.2) ≤ 1
      exact ⟨by positivity, by positivity, by nlinarith [mul_le_mul_of_nonneg_left hp3 ha, mul_le_mul_of_nonneg_left hq3 hb]⟩

lemma square_volume : volume sq = 1 := by
  rw [sq, Measure.volume_eq_prod ℝ ℝ, Measure.prod_prod, Real.volume_Icc]
  simp

lemma graph_null (f : ℝ → ℝ) (hf : Continuous f) : volume {z : XY | z.2 = f z.1} = 0 := by
  have h : MeasurableSet {z : XY | z.2 = f z.1} := (isClosed_eq continuous_snd (hf.comp continuous_fst)).measurableSet
  rw [Measure.volume_eq_prod ℝ ℝ, Measure.prod_apply h]
  have he (x : ℝ) : Prod.mk x ⁻¹' {z : XY | z.2 = f z.1} = {f x} := rfl
  simp [he]

lemma translate_volume (s : Set XY) (p : XY) : volume ((fun x => p + x) '' s) = volume s := by
  rw [show (fun x => p + x) '' s = (fun x => -p + x) ⁻¹' s by
    ext z
    simp only [mem_image, mem_preimage]
    constructor
    · rintro ⟨x,hx,rfl⟩; simpa using hx
    · intro hz; exact ⟨-p + z,hz, by simp⟩]
  exact measure_preimage_add volume (-p) s

lemma st_volume : volume st = ENNReal.ofReal (1/2) := by
  let U : Set XY := {z | z.1 ≤ 1 ∧ z.2 ≤ 1 ∧ 1 ≤ z.1 + z.2}
  have hu : MeasurableSet U :=
    ((isClosed_le continuous_fst continuous_const).inter
      ((isClosed_le continuous_snd continuous_const).inter
        (isClosed_le continuous_const (continuous_fst.add continuous_snd)))).measurableSet
  have hr : U = (fun z : XY => (1,1) - z) '' st := by
    ext z
    constructor
    · obtain ⟨x,y⟩ := z
      rintro (h : x ≤ 1 ∧ y ≤ 1 ∧ 1 ≤ x+y)
      refine ⟨(1-x,1-y), ?_, ?_⟩
      · change 0 ≤ 1-x ∧ 0 ≤ 1-y ∧ 1-x+(1-y) ≤ 1
        exact ⟨by linarith [h.1], by linarith [h.2.1], by linarith [h.2.2]⟩
      · ext <;> simp [Prod.sub_def]
    · rintro ⟨⟨a,b⟩, (h : 0 ≤ a ∧ 0 ≤ b ∧ a+b ≤ 1), rfl⟩
      change 1-a ≤ 1 ∧ 1-b ≤ 1 ∧ 1 ≤ 1-a+(1-b)
      exact ⟨by linarith [h.1], by linarith [h.2.1], by linarith [h.2.2]⟩
  have hUV : volume U = volume st := by
    have him : (fun z : XY => (1,1)-z) '' st = (fun z : XY => (1,1)+z) '' (Neg.neg '' st) := by
      rw [image_image]
      simp only [sub_eq_add_neg]
    rw [hr, him, translate_volume, Set.image_neg_eq_neg, Measure.measure_neg]
  have he : st ∪ U = sq := by
    ext ⟨x,y⟩
    change (0 ≤ x ∧ 0 ≤ y ∧ x+y ≤ 1) ∨ (x ≤ 1 ∧ y ≤ 1 ∧ 1 ≤ x+y) ↔ (0 ≤ x ∧ x ≤ 1) ∧ (0 ≤ y ∧ y ≤ 1)
    constructor
    · rintro (⟨a,b,c⟩ | ⟨a,b,c⟩) <;> exact ⟨⟨by linarith,by linarith⟩,by linarith,by linarith⟩
    · rintro ⟨⟨a,b⟩,c,d⟩
      rcases le_total (x+y) 1 with h | h
      · exact Or.inl ⟨a,c,h⟩
      · exact Or.inr ⟨b,d,h⟩
  have hn : volume (st ∩ U) = 0 := by
    apply measure_mono_null _ (graph_null (fun x => 1-x) (by fun_prop))
    rintro ⟨x,y⟩ ⟨(h : 0 ≤ x ∧ 0 ≤ y ∧ x+y ≤ 1),(h' : x ≤ 1 ∧ y ≤ 1 ∧ 1 ≤ x+y)⟩
    change y = 1-x
    linarith [h.2.2,h'.2.2]
  have hv := measure_union_add_inter (μ := volume) st hu
  rw [he, square_volume, hn, add_zero, hUV] at hv
  have hf : volume st ≠ ⊤ := by
    intro h; rw [h, top_add] at hv; exact ENNReal.one_ne_top hv
  have hh := congrArg ENNReal.toReal hv
  rw [ENNReal.toReal_add hf hf, ENNReal.toReal_one] at hh
  rw [← ENNReal.ofReal_toReal hf]
  congr 1
  linarith

noncomputable def lin (u v : XY) : XY →ₗ[ℝ] XY where
  toFun z := z.1 • u + z.2 • v
  map_add' x y := by
    change (x.1+y.1) • u + (x.2+y.2) • v = (x.1 • u + x.2 • v) + (y.1 • u + y.2 • v)
    simp only [add_smul]
    abel
  map_smul' r z := by
    change (r*z.1) • u + (r*z.2) • v = r • (z.1 • u + z.2 • v)
    rw [smul_add, mul_smul, mul_smul]

noncomputable def aff (p u v : XY) : XY →ᵃ[ℝ] XY where
  toFun z := p + lin u v z
  linear := lin u v
  map_vadd' z w := by
    change p + lin u v (w+z) = lin u v w + (p + lin u v z)
    rw [map_add]
    abel

@[local simp] lemma aff0 (p u v : XY) : aff p u v (0,0) = p := by simp [aff,lin]
@[local simp] lemma aff1 (p u v : XY) : aff p u v (1,0) = p+u := by simp [aff,lin]
@[local simp] lemma aff2 (p u v : XY) : aff p u v (0,1) = p+v := by simp [aff,lin]
@[local simp] lemma aff3 (p u v : XY) : aff p u v (1,1) = p+u+v := by simp [aff,lin,add_assoc]

lemma det_lin (u v : XY) : LinearMap.det (lin u v) = u.1*v.2-u.2*v.1 := by
  let b : Module.Basis (Fin 2) ℝ XY := (Pi.basisFun ℝ (Fin 2)).map (LinearEquiv.piFinTwo ℝ (fun _ => ℝ))
  rw [← LinearMap.det_toMatrix b, Matrix.det_fin_two]
  simp [LinearMap.toMatrix_apply, b, LinearEquiv.piFinTwo, lin, mul_comm]

lemma aff_volume (s : Set XY) (p u v : XY) :
    volume (aff p u v '' s) = ENNReal.ofReal |u.1*v.2-u.2*v.1| * volume s := by
  have he : aff p u v '' s = (fun x => p+x) '' (lin u v '' s) := by rw [Set.image_image]; rfl
  rw [he, translate_volume, Measure.addHaar_image_linearMap, det_lin]

lemma aff_tri (p u v a b c : XY) : aff p u v '' tri a b c = tri (aff p u v a) (aff p u v b) (aff p u v c) := by
  simp [tri, triangle, AffineMap.image_convexHull, Set.image_insert_eq]

lemma aff_sq (p u v : XY) : aff p u v '' sq = par p u v := by
  rw [sq_hull, AffineMap.image_convexHull]
  simp [par, Set.image_insert_eq]

lemma parallelogram_eq (p u v : XY) : parallelogram p u v = par p u v := by
  rw [← aff_sq]
  ext z
  constructor
  · rintro ⟨s,t,hs,hs',ht,ht',rfl⟩
    exact ⟨(s,t),⟨⟨hs,hs'⟩,⟨ht,ht'⟩⟩,by change p + (s • u + t • v) = p + s • u + t • v; rw [add_assoc]⟩
  · rintro ⟨⟨s,t⟩,⟨⟨hs,hs'⟩,⟨ht,ht'⟩⟩,rfl⟩
    exact ⟨s,t,hs,hs',ht,ht',by change p + (s • u + t • v) = p + s • u + t • v; rw [add_assoc]⟩

lemma aff_surj (p u v : XY) (h : u.1*v.2-u.2*v.1 ≠ 0) : Function.Surjective (aff p u v) := by
  let L := (lin u v).equivOfDetNeZero (by rwa [det_lin])
  intro z
  obtain ⟨x,hx⟩ := L.surjective (z-p)
  exact ⟨x, show p + lin u v x = z by change lin u v x = z-p at hx; rw [hx]; abel⟩

lemma aff_st (a b c : XY) : aff a (b-a) (c-a) '' st = tri a b c := by
  rw [st_hull, aff_tri]
  have hb : a+(b-a)=b := by abel
  have hc : a+(c-a)=c := by abel
  simp [hb,hc]

lemma tri_formula (a b c : XY) :
    volume (tri a b c) = ENNReal.ofReal (abs ((b.1-a.1)*(c.2-a.2) - (b.2-a.2)*(c.1-a.1)) / 2) := by
  rw [← aff_st, aff_volume, st_volume, ← ENNReal.ofReal_mul (abs_nonneg _)]
  congr 1
  change abs ((b.1-a.1)*(c.2-a.2) - (b.2-a.2)*(c.1-a.1)) * (1/2) = _
  ring

lemma bary (p u v z : XY) : z ∈ tri p u v ↔ ∃ s t : ℝ, 0 ≤ s ∧ 0 ≤ t ∧ s+t ≤ 1 ∧ p + (s • (u-p) + t • (v-p)) = z := by
  rw [← aff_st]
  constructor
  · rintro ⟨⟨s,t⟩,⟨hs,ht,hst⟩,hz⟩
    exact ⟨s,t,hs,ht,hst,hz⟩
  · rintro ⟨s,t,hs,ht,hst,hz⟩
    exact ⟨(s,t),⟨hs,ht,hst⟩,hz⟩

lemma swap_volume (s : Set XY) : volume (Prod.swap '' s) = volume s := by
  have h : MeasurePreserving (Prod.swap : XY → XY) volume volume := Measure.measurePreserving_swap
  have he : MeasurableEmbedding (Prod.swap : XY → XY) := (MeasurableEquiv.prodComm : XY ≃ᵐ XY).measurableEmbedding
  nth_rw 1 [← h.map_eq]
  rw [he.map_apply, Set.preimage_image_eq _ he.injective]

def compress (K : Set XY) : Set XY := {z | ∃ l u : ℝ,
  (z.1,l) ∈ K ∧ (z.1,u) ∈ K ∧ l ≤ u ∧ u - l = z.2}

lemma compress_compact {K : Set XY} (hK : IsCompact K) : IsCompact (compress K) := by
  let A : Set (XY × XY) := {q | q.1.1 = q.2.1 ∧ q.1.2 ≤ q.2.2}
  have hA : IsClosed A := (isClosed_eq (continuous_fst.comp continuous_fst)
    (continuous_fst.comp continuous_snd)).inter
    (isClosed_le (continuous_snd.comp continuous_fst) (continuous_snd.comp continuous_snd))
  let f : XY × XY → XY := fun q => (q.1.1, q.2.2 - q.1.2)
  have hf : Continuous f := by fun_prop
  convert ((hK.prod hK).inter_right hA).image hf using 1
  ext z
  constructor
  · rintro ⟨l,u,hl,hu,hle,he⟩
    exact ⟨((z.1,l),(z.1,u)), ⟨⟨hl,hu⟩, rfl,hle⟩, Prod.ext rfl he⟩
  · rintro ⟨⟨⟨x,l⟩,⟨y,u⟩⟩, h, rfl⟩
    obtain ⟨⟨hl,hu⟩, (hxy : x = y), (hle : l ≤ u)⟩ : (((x,l),(y,u)) : XY × XY) ∈ (K ×ˢ K) ∩ A := h
    subst y
    exact ⟨l,u,hl,hu,hle,rfl⟩

lemma compress_convex {K : Set XY} (hK : Convex ℝ K) : Convex ℝ (compress K) := by
  rintro ⟨x,y⟩ ⟨l,u,hl,hu,hlu,rfl⟩ ⟨x',y'⟩ ⟨l',u',hl',hu',hlu',rfl⟩ a b ha hb hab
  refine ⟨a*l+b*l',a*u+b*u',hK hl hl' ha hb hab,hK hu hu' ha hb hab,?_,?_⟩
  · exact add_le_add (mul_le_mul_of_nonneg_left hlu ha) (mul_le_mul_of_nonneg_left hlu' hb)
  · change a * u + b * u' - (a * l + b * l') = a * (u-l) + b * (u'-l')
    ring

lemma compress_volume {K : Set XY} (hk : IsCompact K) (hc : Convex ℝ K) : volume (compress K) = volume K := by
  rw [Measure.volume_eq_prod ℝ ℝ, Measure.prod_apply (compress_compact hk).measurableSet,
      Measure.prod_apply hk.measurableSet]
  congr 1
  funext x
  let S : Set ℝ := Prod.mk x ⁻¹' K
  by_cases hS : S.Nonempty
  · have hsc : IsCompact S := by
      have hh : IsCompact (Prod.snd '' (K ∩ {z : XY | z.1 = x})) :=
        (hk.inter_right (isClosed_eq continuous_fst continuous_const)).image continuous_snd
      convert hh using 1
      ext y
      constructor
      · intro hy; exact ⟨(x,y), ⟨hy,rfl⟩,rfl⟩
      · rintro ⟨⟨a,b⟩,ha,rfl⟩
        obtain ⟨hh,he⟩ : (a,b) ∈ K ∧ a = x := ha
        subst a
        exact hh
    obtain ⟨l,hl⟩ := hsc.exists_isLeast hS
    obtain ⟨u,hu⟩ := hsc.exists_isGreatest hS
    have hI : Icc l u = S := by
      apply Subset.antisymm
      swap
      · intro y hy; exact ⟨hl.2 hy,hu.2 hy⟩
      have hcv : Convex ℝ S := by
        intro a ha b hb s t hs ht hst
        have hh := hc (x := (x,a)) (y := (x,b)) ha hb hs ht hst
        have he : (s • (x,a) + t • (x,b) : XY) = (x, s • a + t • b) := by
          ext
          · change s*x+t*x=x
            rw [← add_mul, hst, one_mul]
          · rfl
        rw [he] at hh
        exact hh
      exact hcv.ordConnected.out hl.1 hu.1
    have hsec : Prod.mk x ⁻¹' compress K = Icc 0 (u-l) := by
      ext y
      constructor
      · rintro ⟨a,b,ha,hb,hab,hy⟩
        change 0 ≤ y ∧ y ≤ u-l
        change b-a = y at hy
        exact ⟨by linarith, by linarith [hl.2 (show a ∈ S from ha), hu.2 (show b ∈ S from hb)]⟩
      · rintro ⟨hy,hy'⟩
        change 0 ≤ y at hy
        change y ≤ u-l at hy'
        refine ⟨l,l+y,hl.1,?_,by linarith,?_⟩
        · change l+y ∈ S
          rw [← hI]
          exact ⟨by linarith, by linarith⟩
        · change l+y-l=y; ring
    change volume (Prod.mk x ⁻¹' compress K) = volume S
    rw [hsec, ← hI, Real.volume_Icc, Real.volume_Icc, sub_zero]
  · have he : S = ∅ := not_nonempty_iff_eq_empty.mp hS
    have hsec : Prod.mk x ⁻¹' compress K = ∅ := by
      apply not_nonempty_iff_eq_empty.mp
      rintro ⟨y,l,u,hl,hu,hlu,heq⟩
      exact hS ⟨l,hl⟩
    change volume (Prod.mk x ⁻¹' compress K) = volume S
    rw [hsec,he]

lemma swap_convex {K : Set XY} (h : Convex ℝ K) : Convex ℝ (Prod.swap '' K) := by
  exact h.linear_image (LinearEquiv.prodComm ℝ ℝ ℝ).toLinearMap

def compressBoth (K : Set XY) : Set XY := Prod.swap '' compress (Prod.swap '' compress K)

lemma compressBoth_convex {K : Set XY} (h : Convex ℝ K) : Convex ℝ (compressBoth K) :=
  swap_convex (compress_convex (swap_convex (compress_convex h)))

lemma compressBoth_volume {K : Set XY} (hk : IsCompact K) (hc : Convex ℝ K) : volume (compressBoth K) = volume K := by
  rw [compressBoth, swap_volume, compress_volume ((compress_compact hk).image continuous_swap) (swap_convex (compress_convex hc)), swap_volume, compress_volume hk hc]

lemma compressV_mem {K : Set XY} {x l u : ℝ} (hl : (x,l) ∈ K) (hu : (x,u) ∈ K) :
    (x, |u-l|) ∈ compress K := by
  rcases le_total l u with h | h
  · exact ⟨l,u,hl,hu,h, (abs_of_nonneg (sub_nonneg.mpr h)).symm⟩
  · exact ⟨u,l,hu,hl,h, by change l-u=|u-l|; rw [abs_of_nonpos (sub_nonpos.mpr h)]; ring⟩

lemma compressH_mem {K : Set XY} {x y t : ℝ} (hl : (x,t) ∈ compress K) (hu : (y,t) ∈ compress K) :
    (|y-x|, t) ∈ compressBoth K := by
  refine ⟨(t,|y-x|), compressV_mem (K := Prod.swap '' compress K) ?_ ?_, rfl⟩
  · exact ⟨(x,t),hl,rfl⟩
  · exact ⟨(y,t),hu,rfl⟩

lemma tri_sort (a b c : XY) : ∃ p q r : XY, p.1 ≤ q.1 ∧ q.1 ≤ r.1 ∧ tri a b c = tri p q r := by
  have hp (p q r : XY) (h : ({a,b,c} : Set XY) = {p,q,r}) : tri a b c = tri p q r := by simp [tri,triangle,h]
  rcases le_total a.1 b.1 with h | h
  · rcases le_total b.1 c.1 with h' | h'
    · exact ⟨a,b,c,h,h',rfl⟩
    · rcases le_total a.1 c.1 with h'' | h''
      · exact ⟨a,c,b,h'',h',hp _ _ _ (by ext; simp [or_comm])⟩
      · exact ⟨c,a,b,h'',h,hp _ _ _ (by ext; simp [or_comm, or_left_comm])⟩
  · rcases le_total a.1 c.1 with h' | h'
    · exact ⟨b,a,c,h,h',hp _ _ _ (by ext; simp [or_left_comm])⟩
    · rcases le_total b.1 c.1 with h'' | h''
      · exact ⟨b,c,a,h'',h',hp _ _ _ (by ext; simp [or_comm, or_left_comm])⟩
      · exact ⟨c,b,a,h'',h,hp _ _ _ (by ext; simp [or_comm, or_left_comm])⟩

lemma compressed_key {K : Set XY} (hcv : Convex ℝ K) (hS : sq ⊆ K) (a b c : XY)
    (hab : a.1 ≤ b.1) (hbc : b.1 ≤ c.1) (ha : a ∈ K) (hb : b ∈ K) (hc : c ∈ K)
    (hv : abs ((b.1-a.1)*(c.2-a.2) - (b.2-a.2)*(c.1-a.1)) = 2) :
    ∃ B H : ℝ, 0 ≤ B ∧ 0 ≤ H ∧ B*H=2 ∧
      (0,0) ∈ compressBoth K ∧ (1,1) ∈ compressBoth K ∧
      (B,0) ∈ compressBoth K ∧ (0,H) ∈ compressBoth K := by
  let B := c.1-a.1
  have hB : 0 < B := by
    change 0 < c.1-a.1
    by_contra! hn
    have hba : b.1-a.1 = 0 := by linarith
    have hca : c.1-a.1 = 0 := by linarith
    norm_num [hba,hca] at hv
  let s := (b.1-a.1)/B
  have hs : 0 ≤ s := div_nonneg (sub_nonneg.mpr hab) hB.le
  have hs' : s ≤ 1 := (div_le_iff₀ hB).mpr (by dsimp [B]; linarith)
  have hsB : s*B = b.1-a.1 := div_mul_cancel₀ _ hB.ne'
  let q : XY := (1-s) • a + s • c
  have hq : q ∈ K := hcv ha hc (sub_nonneg.mpr hs') hs (sub_add_cancel 1 s)
  have hqx : q.1 = b.1 := by
    change (1-s)*a.1+s*c.1 = b.1
    dsimp only [B] at hsB
    nlinarith
  let H := abs (q.2-b.2)
  have hH : 0 ≤ H := abs_nonneg _
  have hprod : B*H = 2 := by
    have he : B*(q.2-b.2) = (b.1-a.1)*(c.2-a.2) - (b.2-a.2)*(c.1-a.1) := by
      change (c.1-a.1)*((1-s)*a.2+s*c.2-b.2) = _
      dsimp only [B] at hsB
      linear_combination (c.2-a.2)*hsB
    calc
      B*H = abs (B*(q.2-b.2)) := by rw [abs_mul, abs_of_pos hB]
      _ = 2 := by rw [he,hv]
  have base {z : XY} (hz : z ∈ K) : (z.1,0) ∈ compress K := by
    have hp := compressV_mem (K := K) (x := z.1) (l := z.2) (u := z.2) (by simpa using hz) (by simpa using hz)
    simpa using hp
  have top : (b.1,H) ∈ compress K := compressV_mem (K := K) (by simpa using hb) (by simpa [← hqx] using hq)
  refine ⟨B,H,hB.le,hH,hprod,?_,?_,?_,?_⟩
  · simpa using compressH_mem (base ha) (base ha)
  · have hh (x : ℝ) (hx : x ∈ Icc (0:ℝ) 1) : (x,1) ∈ compress K := by
      have hp := compressV_mem (K := K) (x := x) (l := 0) (u := 1) (hS ⟨hx,by norm_num⟩) (hS ⟨hx,by norm_num⟩)
      simpa using hp
    simpa using compressH_mem (hh 0 (by norm_num)) (hh 1 (by norm_num))
  · simpa [B,abs_of_nonneg hB.le] using compressH_mem (base ha) (base hc)
  · simpa using compressH_mem top top

lemma core_ineq {B H : ℝ} (hB : 0 ≤ B) (hH : 0 ≤ H) (hp : B*H = 2) : Real.sqrt 2 ≤ (B+H)/2 := by
  have hr := Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)
  have hr0 := Real.sqrt_nonneg 2
  by_contra! hh
  nlinarith [sq_nonneg (B-H), mul_pos (show 0 < 2*Real.sqrt 2-(B+H) by linarith) (show 0 < 2*Real.sqrt 2+(B+H) by linarith)]

def corners (B H : ℝ) : Set XY := tri (0,0) (B,0) (1,1) ∪ tri (0,0) (1,1) (0,H)

lemma corners_volume {B H : ℝ} (hB : 0 ≤ B) (hH : 0 ≤ H) : volume (corners B H) = ENNReal.ofReal ((B+H)/2) := by
  let T := tri (0,0) (B,0) (1,1)
  let U := tri (0,0) (1,1) (0,H)
  have cv (k : ℝ) : Convex ℝ {z : XY | k * z.2 ≤ k * z.1} := by
    intro p hp q hq a b ha hb _
    change k * p.2 ≤ k * p.1 at hp
    change k * q.2 ≤ k * q.1 at hq
    change k * (a*p.2+b*q.2) ≤ k * (a*p.1+b*q.1)
    nlinarith [mul_le_mul_of_nonneg_left hp ha, mul_le_mul_of_nonneg_left hq hb]
  have ht : T ⊆ {z : XY | (1:ℝ) * z.2 ≤ 1 * z.1} := by
    apply convexHull_min _ (cv 1)
    intro z hz
    simp only [mem_insert_iff, mem_singleton_iff] at hz
    rcases hz with rfl | rfl | rfl <;> simp [hB]
  have hu : U ⊆ {z : XY | (-1:ℝ) * z.2 ≤ (-1) * z.1} := by
    apply convexHull_min _ (cv (-1))
    intro z hz
    simp only [mem_insert_iff, mem_singleton_iff] at hz
    rcases hz with rfl | rfl | rfl <;> simp [hH]
  have hn : volume (T ∩ U) = 0 := by
    apply measure_mono_null _ (graph_null id continuous_id)
    intro z hz
    have h1 : (1:ℝ)*z.2 ≤ 1*z.1 := ht hz.1
    have h2 : (-1:ℝ)*z.2 ≤ (-1)*z.1 := hu hz.2
    change z.2=z.1
    linarith
  have hv := measure_union_add_inter (μ := volume) T (compact_tri (0,0) (1,1) (0,H)).measurableSet
  rw [hn, add_zero] at hv
  change volume (corners B H) = _ at hv
  rw [hv]
  change volume (tri (0,0) (B,0) (1,1)) + volume (tri (0,0) (1,1) (0,H)) = _
  rw [tri_formula, tri_formula]
  simp [abs_of_nonneg hB, abs_of_nonneg hH, ← ENNReal.ofReal_add (by positivity : 0 ≤ B/2) (by positivity : 0 ≤ H/2)]
  congr 1
  ring

lemma corner_contains {K : Set XY} (hc : Convex ℝ K) (h0 : (0,0) ∈ K) (h1 : (1,1) ∈ K)
    {B H : ℝ} (hb : (B,0) ∈ K) (hh : (0,H) ∈ K) : corners B H ⊆ K := by
  apply union_subset
  · apply convexHull_min _ hc
    intro z hz
    simp only [mem_insert_iff, mem_singleton_iff] at hz
    rcases hz with rfl | rfl | rfl <;> assumption
  · apply convexHull_min _ hc
    intro z hz
    simp only [mem_insert_iff, mem_singleton_iff] at hz
    rcases hz with rfl | rfl | rfl <;> assumption

lemma lower_sq (a b c : XY) (ht : volume (tri a b c) = 1) :
    ENNReal.ofReal (Real.sqrt 2) ≤ volume (convexHull ℝ (sq ∪ tri a b c)) := by
  obtain ⟨a',b',c',hab,hbc,he⟩ := tri_sort a b c
  rw [he] at ht ⊢
  have hd : abs ((b'.1-a'.1)*(c'.2-a'.2) - (b'.2-a'.2)*(c'.1-a'.1)) = 2 := by
    have h := congrArg ENNReal.toReal ht
    rw [tri_formula, ENNReal.toReal_ofReal (by positivity), ENNReal.toReal_one] at h
    linarith
  let K := convexHull ℝ (sq ∪ tri a' b' c')
  have hk : IsCompact K := by
    dsimp only [K]
    rw [sq_hull, tri, triangle, convexHull_convexHull_union_left, convexHull_convexHull_union_right]
    apply Set.Finite.isCompact_convexHull
    simp
  have hc : Convex ℝ K := convex_convexHull ℝ _
  have hS : sq ⊆ K := fun _ h => subset_convexHull ℝ _ (Or.inl h)
  have hT : tri a' b' c' ⊆ K := fun _ h => subset_convexHull ℝ _ (Or.inr h)
  obtain ⟨B,H,hB,hH,hprod,h0,h1,hb,hh⟩ := compressed_key hc hS a' b' c' hab hbc
    (hT (tri_a a' b' c')) (hT (tri_b a' b' c')) (hT (tri_c a' b' c')) hd
  have hv := measure_mono (μ := volume) (corner_contains (compressBoth_convex hc) h0 h1 hb hh)
  rw [corners_volume hB hH, compressBoth_volume hk hc] at hv
  exact (ENNReal.ofReal_le_ofReal (core_ineq hB hH hprod)).trans hv

lemma lower_par (p u v a b c : XY) (hp : volume (par p u v) = 1) (ht : volume (tri a b c) = 1) :
    ENNReal.ofReal (Real.sqrt 2) ≤ volume (convexHull ℝ (par p u v ∪ tri a b c)) := by
  have hdet : ENNReal.ofReal |u.1*v.2-u.2*v.1| = 1 := by
    simpa only [← aff_sq, aff_volume, square_volume, mul_one] using hp
  have hne : u.1*v.2-u.2*v.1 ≠ 0 := by
    intro h
    simp [h] at hdet
  obtain ⟨a',rfl⟩ := aff_surj p u v hne a
  obtain ⟨b',rfl⟩ := aff_surj p u v hne b
  obtain ⟨c',rfl⟩ := aff_surj p u v hne c
  have hv (S : Set XY) : volume (aff p u v '' S) = volume S := by rw [aff_volume,hdet,one_mul]
  have ht' : volume (tri a' b' c') = 1 := by rwa [← aff_tri, hv] at ht
  rw [← aff_sq, ← aff_tri, ← image_union, ← AffineMap.image_convexHull, hv]
  exact lower_sq a' b' c' ht'

lemma corner_upper {r : ℝ} (h1 : 1 ≤ r) (h2 : r ≤ 2) :
    convexHull ℝ (sq ∪ tri (0,0) (r,0) (0,r)) ⊆ corners r r := by
  let P : Set XY := {z | 0 ≤ z.1 ∧ 0 ≤ z.2 ∧ z.1+(r-1)*z.2 ≤ r ∧ z.2+(r-1)*z.1 ≤ r}
  have hc : Convex ℝ P := by
    intro x hx y hy s t hs ht hst
    obtain ⟨hx1,hx2,hx3,hx4⟩ := hx
    obtain ⟨hy1,hy2,hy3,hy4⟩ := hy
    change 0 ≤ s*x.1+t*y.1 ∧ 0 ≤ s*x.2+t*y.2 ∧
      s*x.1+t*y.1+(r-1)*(s*x.2+t*y.2) ≤ r ∧ s*x.2+t*y.2+(r-1)*(s*x.1+t*y.1) ≤ r
    constructor
    · positivity
    constructor
    · positivity
    constructor
    · nlinarith [mul_le_mul_of_nonneg_left hx3 hs, mul_le_mul_of_nonneg_left hy3 ht, congrArg (fun k : ℝ => r*k) hst]
    · nlinarith [mul_le_mul_of_nonneg_left hx4 hs, mul_le_mul_of_nonneg_left hy4 ht, congrArg (fun k : ℝ => r*k) hst]
  have hs : sq ⊆ P := by
    rintro ⟨x,y⟩ ⟨⟨(hx : 0 ≤ x), (hx' : x ≤ 1)⟩,⟨(hy : 0 ≤ y), (hy' : y ≤ 1)⟩⟩
    exact ⟨hx, hy, by nlinarith [mul_le_mul_of_nonneg_left hy' (sub_nonneg.mpr h1)], by nlinarith [mul_le_mul_of_nonneg_left hx' (sub_nonneg.mpr h1)]⟩
  have ht : tri (0,0) (r,0) (0,r) ⊆ P := by
    apply convexHull_min _ hc
    intro z hz
    simp only [mem_insert_iff, mem_singleton_iff] at hz
    rcases hz with rfl | rfl | rfl <;> change 0 ≤ _ ∧ 0 ≤ _ ∧ _ ≤ r ∧ _ ≤ r
    · exact ⟨le_rfl,le_rfl,by linarith,by linarith⟩
    · exact ⟨by linarith,le_rfl,by ring_nf; exact le_rfl,by nlinarith [mul_nonneg (sub_nonneg.mpr h2) (show 0 ≤ r by linarith)]⟩
    · exact ⟨le_rfl,by linarith,by nlinarith [mul_nonneg (sub_nonneg.mpr h2) (show 0 ≤ r by linarith)],by ring_nf; exact le_rfl⟩
  apply (convexHull_min (union_subset hs ht) hc).trans
  rintro ⟨x,y⟩ (h : 0 ≤ x ∧ 0 ≤ y ∧ x+(r-1)*y ≤ r ∧ y+(r-1)*x ≤ r)
  have hr : 0 < r := by linarith
  rcases le_total y x with hle | hle
  · apply Or.inl
    apply (bary ..).mpr
    refine ⟨(x-y)/r,y,div_nonneg (sub_nonneg.mpr hle) hr.le,h.2.1,?_,?_⟩
    · have h' : (x-y)/r ≤ 1-y := (div_le_iff₀ hr).mpr (by nlinarith [h.2.2.1])
      linarith
    · ext <;> simp [Prod.smul_mk, hr.ne', sub_add_cancel]
  · apply Or.inr
    apply (bary ..).mpr
    refine ⟨x,(y-x)/r,h.1,div_nonneg (sub_nonneg.mpr hle) hr.le,?_,?_⟩
    · have h' : (y-x)/r ≤ 1-x := (div_le_iff₀ hr).mpr (by nlinarith [h.2.2.2])
      linarith
    · ext <;> simp [Prod.smul_mk, hr.ne', add_comm]

lemma attain_xy : ∃ p u v a b c : XY,
    volume (par p u v) = 1 ∧ volume (tri a b c) = 1 ∧
    volume (convexHull ℝ (par p u v ∪ tri a b c)) = ENNReal.ofReal (Real.sqrt 2) := by
  let r := Real.sqrt 2
  have hr : 0 ≤ r := Real.sqrt_nonneg _
  have hr2 : r^2=2 := Real.sq_sqrt (by norm_num)
  have h1 : 1 ≤ r := by nlinarith
  have h2 : r ≤ 2 := by nlinarith
  have hs : par (0,0) (1,0) (0,1) = sq := by
    rw [sq_hull]
    simp [par, Prod.add_def]
  have ht : volume (tri (0,0) (r,0) (0,r)) = 1 := by
    rw [tri_formula]
    simp [← pow_two, hr2]
  refine ⟨(0,0),(1,0),(0,1),(0,0),(r,0),(0,r), by rw [hs, square_volume],ht,?_⟩
  rw [hs]
  apply le_antisymm _ (lower_sq _ _ _ ht)
  have hv := measure_mono (μ := volume) (corner_upper h1 h2)
  rw [corners_volume hr hr] at hv
  simpa only [show (r+r)/2 = r by ring] using hv

lemma hull_finite_volume (p u v a b c : XY) :
    volume (convexHull ℝ (par p u v ∪ tri a b c)) ≠ ⊤ := by
  apply ne_of_lt
  apply IsCompact.measure_lt_top
  rw [par, tri, triangle, convexHull_convexHull_union_left, convexHull_convexHull_union_right]
  apply Set.Finite.isCompact_convexHull
  simp

end OMA.MO357041

open OMA.MO357041

theorem OMA.solution : type_of% @OMA.S_mo_357041.main := by
  constructor
  · obtain ⟨p,u,v,a,b,c,hp,ht,hK⟩ := attain_xy
    refine ⟨p,u,v,a,b,c,?_,ht,?_⟩
    · rwa [parallelogram_eq]
    · rw [parallelogram_eq, show triangle a b c = tri a b c from rfl, hK,
        ENNReal.toReal_ofReal (Real.sqrt_nonneg _)]
  · rintro r ⟨p,u,v,a,b,c,hp,ht,rfl⟩
    rw [parallelogram_eq] at hp ⊢
    have h := ENNReal.toReal_mono (hull_finite_volume p u v a b c) (lower_par p u v a b c hp ht)
    rwa [ENNReal.toReal_ofReal (Real.sqrt_nonneg _)] at h
