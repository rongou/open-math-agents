import OMAStatements.S_mo_373844

/-!
# Multipliers for Kyle Treleaven's Lipschitz-constrained optimization problem

We separate the open strict epigraph of perturbations from the point at
the primal value. Restricting the equality map to its range removes any
need for independent moments. Auxiliary slack variables recover
nonnegative multipliers for separate convex constraints. For actual
Lipschitz functions the infimum of admissible slopes is attained, giving
a convex Lipschitz seminorm. The integral and endpoint assertions then
use the concrete function space and signed measure data in the statement.
-/

open OMA.S_mo_373844

open Set Filter Topology
namespace SlaterResearch

variable {E Y : Type*} [AddCommGroup E] [Module ℝ E]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y] [FiniteDimensional ℝ Y]

def strictImage (A : E →ₗ[ℝ] Y) (G F : E → ℝ) : Set (Y × ℝ × ℝ) :=
  {z | ∃ x, A x = z.1 ∧ G x < z.2.1 ∧ F x < z.2.2}

theorem image_convex (A : E →ₗ[ℝ] Y) {G F : E → ℝ}
    (hG : ConvexOn ℝ univ G) (hF : ConvexOn ℝ univ F) :
    Convex ℝ (strictImage A G F) := by
  intro u hu v hv a b ha hb hab
  obtain ⟨x, hx, hGx, hFx⟩ := hu
  obtain ⟨y, hy, hGy, hFy⟩ := hv
  refine ⟨a • x + b • y, by simp [hx, hy], ?_, ?_⟩
  · exact (hG.2 (mem_univ x) (mem_univ y) ha hb hab).trans_lt
      (by change a * G x + b * G y < a * u.2.1 + b * v.2.1
          rcases ha.eq_or_lt with h | h
          · subst a; simp_all
          · nlinarith [mul_pos (sub_pos.mpr hGx) h, mul_nonneg (sub_nonneg.mpr hGy.le) hb])
  · exact (hF.2 (mem_univ x) (mem_univ y) ha hb hab).trans_lt
      (by change a * F x + b * F y < a * u.2.2 + b * v.2.2
          rcases ha.eq_or_lt with h | h
          · subst a; simp_all
          · nlinarith [mul_pos (sub_pos.mpr hFx) h, mul_nonneg (sub_nonneg.mpr hFy.le) hb])

theorem lift_continuous {F : E → ℝ} (hF : ConvexOn ℝ univ F)
    (L : Y →ₗ[ℝ] E) (x : E) (y : Y) :
    Continuous (fun z => F (x + L (z-y))) := by
  apply continuousOn_univ.mp
  apply ConvexOn.continuousOn isOpen_univ
  refine ⟨convex_univ, ?_⟩
  intro u _ v _ a b ha hb hab
  have he : x + L (a • u + b • v - y) = a • (x + L (u-y)) + b • (x + L (v-y)) := by
    simp only [map_add, map_smul, map_sub, smul_add, smul_sub]
    have h1 : a • x + b • x = x := by rw [← add_smul, hab, one_smul]
    have h2 : a • L y + b • L y = L y := by rw [← add_smul, hab, one_smul]
    linear_combination (norm := abel) - h1 + h2
  simpa only [he] using hF.2 (mem_univ (x + L (u-y))) (mem_univ (x + L (v-y))) ha hb hab

theorem image_open (A : E →ₗ[ℝ] Y) (hA : Function.Surjective A) {G F : E → ℝ}
    (hG : ConvexOn ℝ univ G) (hF : ConvexOn ℝ univ F) :
    IsOpen (strictImage A G F) := by
  obtain ⟨L,hL⟩ := A.exists_rightInverse_of_surjective (LinearMap.range_eq_top.mpr hA)
  have hAL (y : Y) : A (L y) = y := LinearMap.congr_fun hL y
  rw [isOpen_iff_mem_nhds]
  intro z hz
  obtain ⟨x,hx,hgx,hfx⟩ := hz
  let T (u : Y × ℝ × ℝ) := x + L (u.1 - z.1)
  have cg : Continuous (G ∘ T) := (lift_continuous hG L x z.1).comp continuous_fst
  have cf : Continuous (F ∘ T) := (lift_continuous hF L x z.1).comp continuous_fst
  have gv : G (T z) < z.2.1 := by simpa [T] using hgx
  have fv : F (T z) < z.2.2 := by simpa [T] using hfx
  have U := (isOpen_lt cg (continuous_fst.comp continuous_snd)).mem_nhds gv
  have V := (isOpen_lt cf (continuous_snd.comp continuous_snd)).mem_nhds fv
  filter_upwards [U,V] with u hu hv
  exact ⟨T u, by simp [T,hAL,hx], hu, hv⟩
end SlaterResearch

open Set Filter Topology
namespace SlaterResearch

variable {E Y : Type*} [AddCommGroup E] [Module ℝ E]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y] [FiniteDimensional ℝ Y]

theorem multiplier_surjective (A : E →ₗ[ℝ] Y) (hA : Function.Surjective A)
    {G F : E → ℝ} (hG : ConvexOn ℝ univ G) (hF : ConvexOn ℝ univ F)
    {b : Y} {v : ℝ} (hstrict : ∃ x, A x = b ∧ G x < 0)
    (hv : IsGLB (F '' {x | A x = b ∧ G x ≤ 0}) v) :
    ∃ (η : ℝ) (l : Y →ₗ[ℝ] ℝ), 0 ≤ η ∧
      IsGLB (range (fun x => F x + η * G x + l (A x-b))) v := by
  obtain ⟨x₀,h₀,hs⟩ := hstrict
  have hn : (b,0,v) ∉ strictImage A G F := by
    rintro ⟨x,hx,hg,hf⟩
    exact (not_lt_of_ge (hv.1 ⟨x,⟨hx,hg.le⟩,rfl⟩)) hf
  obtain ⟨D,hD⟩ := geometric_hahn_banach_point_open (image_convex A hG hF)
    (image_open A hA hG hF) hn
  let L := D.toLinearMap.comp (LinearMap.inl ℝ Y (ℝ × ℝ))
  let g := D (0,1,0)
  let k := D (0,0,1)
  have split (y : Y) (u w : ℝ) : D (y,u,w) = L y + u*g + w*k := by
    have he : (y,u,w) = (y,0,0) + u • (0,1,0) + w • (0,0,1) := by ext <;> simp
    rw [he, map_add, map_add, map_smul, map_smul]
    rfl
  let t := max (F x₀) v + 1
  have tF : F x₀ < t := by dsimp [t]; linarith [le_max_left (F x₀) v]
  have tv : v < t := by dsimp [t]; linarith [le_max_right (F x₀) v]
  have hk : 0 < k := by
    have hh := hD (b,0,t) ⟨x₀,h₀,hs,tF⟩
    rw [split,split] at hh
    exact lt_of_not_ge (fun hn => by nlinarith [mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr tv.le) hn])
  have hnon (x : E) (u : ℝ) (h : G x ≤ u) :
      L b + v*k ≤ L (A x) + u*g + F x*k := by
    have hh : ∀ᶠ e : ℝ in 𝓝[>] 0, L b + v*k ≤ L (A x) + (u+e)*g + (F x+e)*k := by
      filter_upwards [self_mem_nhdsWithin] with e he
      have hp : 0 < e := he
      have he' := hD (A x,u+e,F x+e) ⟨x,rfl,by linarith,by linarith⟩
      simpa only [split,zero_mul,add_zero] using he'.le
    have hc : Continuous (fun e : ℝ => L (A x) + (u+e)*g + (F x+e)*k) := by fun_prop
    simpa using ge_of_tendsto hc.continuousWithinAt hh
  have hg : 0 ≤ g := by
    by_contra! hn'
    let u := max (G x₀) (((F x₀-v)*k+1)/(-g))
    have h := hnon x₀ u (le_max_left _ _)
    have hu : ((F x₀-v)*k+1)/(-g) ≤ u := le_max_right _ _
    have := (div_le_iff₀ (by linarith : 0 < -g)).mp hu
    rw [h₀] at h
    nlinarith
  refine ⟨g/k,(k⁻¹) • L,div_nonneg hg hk.le, ?_, ?_⟩
  · rintro _ ⟨x,rfl⟩
    have hh := hnon x (G x) le_rfl
    change v ≤ F x + g / k * G x + k⁻¹ * L (A x - b)
    rw [map_sub]; field_simp [hk.ne']; nlinarith
  · intro z hz
    apply hv.2
    rintro _ ⟨x,⟨hx,hgx⟩,rfl⟩
    have h := hz (mem_range_self x)
    simp only [hx,sub_self,map_zero,add_zero] at h
    linarith [mul_nonpos_of_nonneg_of_nonpos (div_nonneg hg hk.le) hgx]

theorem multiplier (A : E →ₗ[ℝ] Y) {G F : E → ℝ}
    (hG : ConvexOn ℝ univ G) (hF : ConvexOn ℝ univ F)
    {b : Y} {v : ℝ} (hstrict : ∃ x, A x = b ∧ G x < 0)
    (hv : IsGLB (F '' {x | A x = b ∧ G x ≤ 0}) v) :
    ∃ (η : ℝ) (l : Y →ₗ[ℝ] ℝ), 0 ≤ η ∧
      IsGLB (range (fun x => F x + η * G x + l (A x-b))) v := by
  obtain ⟨x₀,h₀,hs⟩ := hstrict
  subst b
  let b' := A.rangeRestrict x₀
  have eqv (x : E) : A.rangeRestrict x = b' ↔ A x = A x₀ := Subtype.ext_iff
  have h' : IsGLB (F '' {x | A.rangeRestrict x = b' ∧ G x ≤ 0}) v := by simpa only [eqv] using hv
  obtain ⟨η,l,hη,hl⟩ := multiplier_surjective A.rangeRestrict (by rintro ⟨_,x,rfl⟩; exact ⟨x,rfl⟩)
    hG hF ⟨x₀,rfl,hs⟩ h'
  obtain ⟨L,hL⟩ := l.exists_extend
  refine ⟨η,L,hη,?_⟩
  have rel (y : A.range) : L y = l y := LinearMap.congr_fun hL y
  have hx (x : E) : L (A x - A x₀) = l (A.rangeRestrict x - b') := rel (A.rangeRestrict x - b')
  simpa only [hx] using hl
end SlaterResearch

open Set
namespace SlaterResearch

variable {X : Type*} [MetricSpace X]

theorem bound_add {f g : C(X, ℝ)} {r s : ℝ} (hf : slopeBound f r) (hg : slopeBound g s) :
    slopeBound (f+g) (r+s) := by
  refine ⟨add_nonneg hf.1 hg.1, fun x y => ?_⟩
  change |(f x + g x) - (f y + g y)| ≤ _
  rw [show (f x+g x)-(f y+g y)=(f x-f y)+(g x-g y) by ring, add_mul]
  exact (abs_add_le ..).trans (add_le_add (hf.2 x y) (hg.2 x y))

theorem bound_smul {f : C(X, ℝ)} {r : ℝ} (a : ℝ) (hf : slopeBound f r) :
    slopeBound (a • f) (|a| * r) := by
  refine ⟨mul_nonneg (abs_nonneg _) hf.1, fun x y => ?_⟩
  change |a * f x - a * f y| ≤ _
  rw [← mul_sub,abs_mul,mul_assoc]
  exact mul_le_mul_of_nonneg_left (hf.2 x y) (abs_nonneg _)

theorem bound_lip (f : lipSpace X) : slopeBound f.1 (lip f) := by
  let S : Set ℝ := {r | slopeBound f.1 r}
  have eq : S = Ici 0 ∩ ⋂ (x : X) (y : X), {r : ℝ | |f.1 x-f.1 y| ≤ r*dist x y} := by
    ext r; simp [S,slopeBound]
  have closed : IsClosed S := by
    rw [eq]; exact isClosed_Ici.inter (isClosed_iInter fun x => isClosed_iInter fun y =>
      isClosed_le continuous_const (continuous_id.mul continuous_const))
  exact closed.csInf_mem f.2 ⟨0,fun r hr => hr.1⟩

theorem lip_le_iff (f : lipSpace X) (r : ℝ) : lip f ≤ r ↔ slopeBound f.1 r := by
  constructor
  · intro h
    exact ⟨(bound_lip f).1.trans h,fun x y =>
      ((bound_lip f).2 x y).trans (mul_le_mul_of_nonneg_right h dist_nonneg)⟩
  · intro h
    exact csInf_le ⟨0,fun s hs => hs.1⟩ h

theorem lip_convex : ConvexOn ℝ univ (lip (X := X)) := by
  refine ⟨convex_univ, ?_⟩
  intro f _ g _ a b ha hb _
  apply (lip_le_iff _ _).mpr
  change slopeBound (a • f.1 + b • g.1) (a * lip f + b * lip g)
  have h := bound_add (bound_smul a (bound_lip f)) (bound_smul b (bound_lip g))
  simpa only [abs_of_nonneg ha,abs_of_nonneg hb] using h
end SlaterResearch

open Set
namespace SlaterResearch

variable {E Y : Type*} [AddCommGroup E] [Module ℝ E]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y] [FiniteDimensional ℝ Y]
variable {m : ℕ}

private noncomputable def worst (t : Fin m → ℝ) : ℝ := by
  classical
  exact (insert (-1) (Finset.univ.image t)).max' (Finset.insert_nonempty ..)

private theorem worst_le (t : Fin m → ℝ) (c : ℝ) :
    worst t ≤ c ↔ (-1 ≤ c ∧ ∀ i, t i ≤ c) := by
  classical
  simp [worst, Finset.max'_le_iff]

private theorem worst_lt (t : Fin m → ℝ) (c : ℝ) :
    worst t < c ↔ (-1 < c ∧ ∀ i, t i < c) := by
  classical
  simp [worst, Finset.max'_lt_iff]

private theorem worst_convex {G : Fin m → E → ℝ} (hG : ∀ i, ConvexOn ℝ univ (G i)) :
    ConvexOn ℝ univ (fun z : E × (Fin m → ℝ) => worst (fun i => G i z.1-z.2 i)) := by
  refine ⟨convex_univ, ?_⟩
  intro x _ y _ a b ha hb hab
  let u := fun i => G i x.1 - x.2 i
  let v := fun i => G i y.1 - y.2 i
  obtain ⟨hu,hu'⟩ := (worst_le u _).mp le_rfl
  obtain ⟨hv,hv'⟩ := (worst_le v _).mp le_rfl
  apply (worst_le _ _).mpr
  change -1 ≤ a*worst u + b*worst v ∧ _
  constructor
  · nlinarith [mul_nonneg ha (by linarith : 0 ≤ worst u+1),mul_nonneg hb (by linarith : 0 ≤ worst v+1)]
  · intro i
    change G i (a • x.1 + b • y.1) - (a*x.2 i+b*y.2 i) ≤ a*worst u + b*worst v
    have hi := (hG i).2 (mem_univ x.1) (mem_univ y.1) ha hb hab
    have h := add_le_add (mul_le_mul_of_nonneg_left (hu' i) ha) (mul_le_mul_of_nonneg_left (hv' i) hb)
    dsimp [u,v] at h ⊢; change G i (a • x.1 + b • y.1) ≤ a*G i x.1 + b*G i y.1 at hi
    linarith

theorem system_dual (A : E →ₗ[ℝ] Y) (F : E → ℝ) (G : Fin m → E → ℝ)
    (hF : ConvexOn ℝ univ F) (hG : ∀ i, ConvexOn ℝ univ (G i)) (b : Y)
    (hstrict : ∃ x, A x = b ∧ ∀ i, G i x < 0)
    (hb : BddBelow (F '' {x | A x = b ∧ ∀ i, G i x ≤ 0})) :
    ∃ (l : Y →ₗ[ℝ] ℝ) (weights : (Fin m → ℝ) →ₗ[ℝ] ℝ), (∀ t, 0 ≤ t → 0 ≤ weights t) ∧
      IsGLB (range (fun x => F x + weights (fun i => G i x) + l (A x-b)))
        (sInf (F '' {x | A x = b ∧ ∀ i, G i x ≤ 0})) := by
  classical
  obtain ⟨x₀,h₀,hg₀⟩ := hstrict
  let S := F '' {x | A x = b ∧ ∀ i, G i x ≤ 0}
  let v := sInf S
  have hval : IsGLB S v := isGLB_csInf ⟨_,x₀,⟨h₀,fun i => (hg₀ i).le⟩,rfl⟩ hb
  let B := A.prodMap (LinearMap.id : (Fin m → ℝ) →ₗ[ℝ] _)
  let W := fun z : E × (Fin m → ℝ) => worst (fun i => G i z.1 - z.2 i)
  have proj : (fun z : E × (Fin m → ℝ) => F z.1) '' {z | B z = (b,0) ∧ W z ≤ 0} = S := by
    ext c
    constructor
    · rintro ⟨⟨x,t⟩,⟨ht,hw⟩,rfl⟩
      change (A x,t) = (b,0) at ht
      obtain ⟨hx,rfl⟩ := Prod.mk.inj ht
      exact ⟨x,⟨hx,fun i => by simpa using ((worst_le _ _).mp hw).2 i⟩,rfl⟩
    · rintro ⟨x,⟨hx,hg⟩,rfl⟩
      exact ⟨(x,0),⟨by simpa [B],(worst_le _ _).mpr ⟨by norm_num,by simpa using hg⟩⟩,rfl⟩
  have feasible : ∃ z, B z = (b,0) ∧ W z < 0 :=
    ⟨(x₀,0),by simpa [B],(worst_lt _ _).mpr ⟨by norm_num,by simpa using hg₀⟩⟩
  have hf' : ConvexOn ℝ univ (fun z : E × (Fin m → ℝ) => F z.1) :=
    ⟨convex_univ,fun _ _ _ _ _ _ ha ht hat => hF.2 (mem_univ _) (mem_univ _) ha ht hat⟩
  obtain ⟨η,D,hη,hD⟩ := multiplier B (worst_convex hG) hf' feasible (proj ▸ hval)
  let l := D.comp (LinearMap.inl ℝ Y (Fin m → ℝ))
  let w := D.comp (LinearMap.inr ℝ Y (Fin m → ℝ))
  have split (x : Y) (t : Fin m → ℝ) : D (x,t) = l x + w t := by
    change D (x,t) = D (x,0) + D (0,t); rw [← map_add]; congr 1; simp
  have bound (x : E) (t : Fin m → ℝ) (ht : ∀ i,G i x ≤ t i) :
      v ≤ F x + w t + l (A x-b) := by
    have hw : W (x,t) ≤ 0 := (worst_le _ _).mpr ⟨by norm_num,fun i => sub_nonpos.mpr (ht i)⟩
    have h := hD.1 (mem_range_self (x,t))
    change v ≤ F x + η * W (x,t) + D (A x-b,t-0) at h
    rw [sub_zero,split] at h
    linarith [mul_nonpos_of_nonneg_of_nonpos hη hw]
  have pos (t : Fin m → ℝ) (ht : 0 ≤ t) : 0 ≤ w t := by
    by_contra! hn
    let a := max 0 (((F x₀-v)+1)/(-w t))
    have ha : 0 ≤ a := le_max_left .. 
    have h := bound x₀ (a • t) (fun i => (hg₀ i).le.trans (mul_nonneg ha (ht i)))
    have hh : ((F x₀-v)+1)/(-w t) ≤ a := le_max_right .. 
    have := (div_le_iff₀ (by linarith : 0 < - w t)).mp hh
    rw [h₀,sub_self,map_zero,add_zero,map_smul] at h
    change v ≤ F x₀ + a * w t at h
    nlinarith
  refine ⟨l,w,pos,?_,?_⟩
  · rintro _ ⟨x,rfl⟩; exact bound x _ (fun _ => le_rfl)
  · intro z hz; apply hval.2
    rintro _ ⟨x,⟨hx,hg⟩,rfl⟩
    have hp := pos (-(fun i => G i x)) (fun i => neg_nonneg.mpr (hg i))
    rw [map_neg] at hp
    have h := hz (mem_range_self x)
    simp only [hx,sub_self,map_zero,add_zero] at h
    linarith
end SlaterResearch

open Set MeasureTheory
namespace SlaterResearch
variable {X Y : Type*} [MetricSpace X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y] [FiniteDimensional ℝ Y]

theorem lip_dual (F : lipSpace X → ℝ) (hF : ConvexOn ℝ univ F)
    (A : lipSpace X →ₗ[ℝ] Y) (b : Y) (K : ℝ)
    (hstrict : ∃ f : lipSpace X, A f = b ∧ ∃ r < K, slopeBound f.1 r)
    (hb : BddBelow (F '' {f | A f = b ∧ slopeBound f.1 K})) :
    ∃ (η : ℝ) (l : Y →ₗ[ℝ] ℝ), 0 ≤ η ∧
      IsGLB (range (fun f => F f + η * (lip f - K) + l (A f - b)))
        (sInf (F '' {f | A f = b ∧ slopeBound f.1 K})) := by
  obtain ⟨f,hb₀,r,hr,hlr⟩ := hstrict
  have hK : lip f < K := ((lip_le_iff f r).mpr hlr).trans_lt hr
  have hg : ConvexOn ℝ univ (fun g : lipSpace X => lip g - K) := by
    refine ⟨convex_univ, ?_⟩
    intro x _ y _ a t ha ht hat
    have h := lip_convex.2 (mem_univ x) (mem_univ y) ha ht hat
    change lip (a • x + t • y) - K ≤ a * (lip x-K) + t * (lip y-K)
    change lip (a • x + t • y) ≤ a * lip x + t * lip y at h
    nlinarith [congrArg (fun q : ℝ => q*K) hat]
  have he (g : lipSpace X) : lip g - K ≤ 0 ↔ slopeBound g.1 K := by
    rw [sub_nonpos,lip_le_iff]
  have ne : (F '' {x | A x = b ∧ slopeBound x.1 K}).Nonempty :=
    ⟨F f,f,⟨hb₀,(lip_le_iff f K).mp hK.le⟩,rfl⟩
  apply multiplier A hg hF ⟨f,hb₀,sub_neg.mpr hK⟩
  simpa only [he] using isGLB_csInf ne hb

variable [CompactSpace X] [MeasurableSpace X] [BorelSpace X]
variable {m : ℕ}
theorem integral_dual (c d : Measure X) [IsFiniteMeasure c] [IsFiniteMeasure d]
    (μ ν : Fin m → Measure X) [∀ i, IsFiniteMeasure (μ i)] [∀ i, IsFiniteMeasure (ν i)]
    (b : Fin m → ℝ) (K : ℝ)
    (hstrict : ∃ f : lipSpace X, moments μ ν f = b ∧ ∃ r < K, slopeBound f.1 r)
    (hb : BddBelow ((fun f => (integralForm c - integralForm d) f) ''
      {f | moments μ ν f = b ∧ slopeBound f.1 K})) :
    ∃ (η : ℝ) (l : (Fin m → ℝ) →ₗ[ℝ] ℝ), 0 ≤ η ∧
      IsGLB (range (fun f => (integralForm c - integralForm d) f +
        η * (lip f-K) + l (moments μ ν f - b)))
        (sInf ((fun f => (integralForm c - integralForm d) f) ''
          {f | moments μ ν f = b ∧ slopeBound f.1 K})) :=
  lip_dual _ ((integralForm c - integralForm d).convexOn convex_univ) (moments μ ν) b K hstrict hb
end SlaterResearch

open Set
namespace SlaterResearch

theorem sharp_endpoints :
    (∃ f : C(unitInterval,ℝ), f 0 = 0 ∧ f 1 = 1 ∧ slopeBound f 1) ∧
    (∀ f : C(unitInterval,ℝ), f 0 = 0 → f 1 = 1 → ∀ r, slopeBound f r → 1 ≤ r) := by
  constructor
  · refine ⟨⟨Subtype.val,continuous_subtype_val⟩,rfl,rfl,zero_le_one,?_⟩
    intro x y
    change |(x:ℝ)-(y:ℝ)| ≤ 1 * dist (x:ℝ) (y:ℝ)
    simp [Real.dist_eq]
  · intro f hf₀ hf₁ r h
    have e := h.2 1 0
    rw [hf₁,hf₀] at e
    change |(1:ℝ)-0| ≤ r * dist (1:ℝ) 0 at e
    simpa [Real.dist_eq] using e
end SlaterResearch

theorem OMA.solution : type_of% @OMA.S_mo_373844.main := by
  refine ⟨?_, ?_, ?_, SlaterResearch.sharp_endpoints⟩
  · intro E Y _ _ _ _ _ m A F G hf hg b hs hb
    exact SlaterResearch.system_dual A F G hf hg b hs hb
  · intro X Y _ _ _ _ F hF A b K hs hb
    exact SlaterResearch.lip_dual F hF A b K hs hb
  · intro X _ _ _ _ m c d _ _ μ ν _ _ b K hs hb
    exact SlaterResearch.integral_dual c d μ ν b K hs hb
