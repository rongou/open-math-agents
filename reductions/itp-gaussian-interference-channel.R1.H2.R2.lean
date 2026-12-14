import OMAReductions.R_itp_gaussian_interference_channel_R1

/-!
The operational converse reduces to comparisons with attained Gaussian weighted-rate
maxima for nonnegative rational weights summing to one. Each maximum uses an actual
finite Gaussian strategy, with at most ten phases by the upstream compression theorem.
Compactness, convexity, downward closure and strict separation recover an actual
Gaussian realization of the target pair. The mixed and weak information-theoretic
outer bounds remain open. See also the real-weight analysis in PR 132807.
-/

namespace OMA.R_itp_gaussian_interference_channel_R1_H2_R2

open OMA.S_itp_gaussian_interference_channel
open scoped BigOperators

/-- The coded Gaussian rate region is compact and convex even as some phase weights vanish. -/
def H1 : Prop :=
  ∀ a b P₁ P₂ : ℝ, let K := {r : ℝ × ℝ | InGaussianHKRegion a b P₁ P₂ r.1 r.2}
    IsCompact K ∧ Convex ℝ K

/-- Only Gaussian schedules attaining a normalized rational weighted-rate maximum need
to be compared against operational codes. Each direction may use a different schedule. -/
def H2 : Prop :=
  ∀ (a b P₁ P₂ : ℝ), 0 ≤ a → 0 ≤ b → 0 < P₁ → 0 < P₂ →
    ∀ r : ℝ × ℝ, InGaussianICAchievable a b P₁ P₂ r.1 r.2 →
    ∀ u v : ℚ, 0 ≤ u → 0 ≤ v → u+v=1 →
    ∀ y : ℝ × ℝ, InGaussianHKRegion a b P₁ P₂ y.1 y.2 →
    (∀ z : ℝ × ℝ, InGaussianHKRegion a b P₁ P₂ z.1 z.2 →
      (u:ℝ)*z.1+(v:ℝ)*z.2 ≤ (u:ℝ)*y.1+(v:ℝ)*y.2) →
    (u:ℝ)*r.1+(v:ℝ)*r.2 ≤ (u:ℝ)*y.1+(v:ℝ)*y.2

theorem downward {a b P₁ P₂ : ℝ} {x y : ℝ × ℝ}
    (hx : InGaussianHKRegion a b P₁ P₂ x.1 x.2)
    (hy1 : 0 ≤ y.1) (hy2 : 0 ≤ y.2) (h1 : y.1 ≤ x.1) (h2 : y.2 ≤ x.2) :
    InGaussianHKRegion a b P₁ P₂ y.1 y.2 := by
  obtain ⟨_,_,m,w,c,p,C,P,hw,ht,hpos,hp,hP,b1,b2,b3,b4,b5,b6,b7⟩ := hx
  exact ⟨hy1,hy2,m,w,c,p,C,P,hw,ht,hpos,hp,hP,h1.trans b1,h2.trans b2,
    (add_le_add h1 h2).trans b3,(add_le_add h1 h2).trans b4,(add_le_add h1 h2).trans b5,
    (add_le_add (mul_le_mul_of_nonneg_left h1 (by norm_num)) h2).trans b6,
    (add_le_add h1 (mul_le_mul_of_nonneg_left h2 (by norm_num))).trans b7⟩

private theorem coordinates (f : (ℝ × ℝ) →L[ℝ] ℝ) (x : ℝ × ℝ) :
    f x = f (1,0) * x.1 + f (0,1) * x.2 := by
  have eq : x = x.1 • ((1,0) : ℝ × ℝ) + x.2 • ((0,1) : ℝ × ℝ) := by
    ext <;> simp
  calc f x = f (x.1 • ((1,0) : ℝ × ℝ) + x.2 • ((0,1) : ℝ × ℝ)) := congrArg f eq
       _ = _ := by rw [map_add, f.map_smul, f.map_smul]; change _ * _ + _ * _ = _; ring

private theorem lower_rat {s x : ℝ} (hs0 : 0 ≤ s) (hs : s < 1) (hx : 0 ≤ x) :
    ∃ q : ℚ, 0 ≤ q ∧ s*x ≤ (q:ℝ) ∧ (q:ℝ) ≤ x := by
  rcases hx.eq_or_lt with h | h
  · subst x
    exact ⟨0, by norm_num⟩
  have hlt : s*x<x := by simpa using mul_lt_mul_of_pos_right hs h
  obtain ⟨q,hq,hq'⟩ := exists_rat_btwn hlt
  exact ⟨q,by exact_mod_cast (mul_nonneg hs0 h.le).trans hq.le,hq.le,hq'.le⟩

private theorem strict_dilation {c X : ℝ} (h : c<X) (hx : 0≤X) :
    ∃ s : ℝ, 0 ≤ s ∧ s < 1 ∧ c < s * X := by
  rcases hx.eq_or_lt with he | hp
  · subst X
    exact ⟨0,by norm_num,by norm_num,by simpa using h⟩
  let m := max 0 (c/X)
  have hm : m < 1 := max_lt (by norm_num) ((div_lt_one hp).mpr h)
  let s := (m+1)/2
  have h0 : 0 ≤ m := le_max_left _ _
  have h1 : c/X ≤ m := le_max_right _ _
  refine ⟨s,by dsimp [s]; linarith, by dsimp [s]; linarith, (div_lt_iff₀ hp).mp ?_⟩
  dsimp [s]; linarith


private theorem zero_mem (a b : ℝ) {P₁ P₂ : ℝ} (hp : 0 ≤ P₁) (hP : 0 ≤ P₂) :
    InGaussianHKRegion a b P₁ P₂ 0 0 := by
  refine ⟨le_rfl, le_rfl, 1, fun _ => 1, fun _ => 0, fun _ => 0, fun _ => 0, fun _ => 0, ?_⟩
  simp [log2,hp,hP]

private theorem compare_weights (scalar : H2) {a b P₁ P₂ : ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hp : 0 < P₁) (hP : 0 < P₂) {r : ℝ × ℝ}
    (hr : InGaussianICAchievable a b P₁ P₂ r.1 r.2) (u v : ℚ) (hu : 0 ≤ u) (hv : 0 ≤ v)
    {y : ℝ × ℝ} (hy : InGaussianHKRegion a b P₁ P₂ y.1 y.2)
    (hymax : ∀ z : ℝ × ℝ, InGaussianHKRegion a b P₁ P₂ z.1 z.2 →
      (u:ℝ)*z.1+(v:ℝ)*z.2 ≤ (u:ℝ)*y.1+(v:ℝ)*y.2) :
    (u:ℝ)*r.1+(v:ℝ)*r.2 ≤ (u:ℝ)*y.1+(v:ℝ)*y.2 := by
  by_cases h : u+v=0
  · have e : u=0 := by linarith
    have d : v=0 := by linarith
    simp [e,d]
  have pos : 0 < u+v := lt_of_le_of_ne (add_nonneg hu hv) (Ne.symm h)
  let U := u/(u+v)
  let V := v/(u+v)
  have norm : U + V = 1 := by dsimp [U,V]; field_simp
  have cmp (z : ℝ × ℝ) : (U:ℝ)*z.1+(V:ℝ)*z.2 =
      ((u:ℝ)*z.1+(v:ℝ)*z.2)/((u+v:ℚ):ℝ) := by dsimp [U,V]; push_cast; ring
  have pos' : 0 < ((u+v:ℚ):ℝ) := by exact_mod_cast pos
  have le := scalar a b P₁ P₂ ha hb hp hP r hr U V (div_nonneg hu pos.le)
    (div_nonneg hv pos.le) norm y hy (fun z hz => by
      rw [cmp,cmp]; exact div_le_div_of_nonneg_right (hymax z hz) pos'.le)
  rw [cmp,cmp] at le
  exact (div_le_div_iff_of_pos_right pos').mp le

/-- The operational rate itself belongs to the Gaussian rate region, before taking its closure. -/
theorem gaussian_exact (geometry : H1) (scalar : H2) (a b P₁ P₂ : ℝ)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hp : 0 < P₁) (hP : 0 < P₂) (r : ℝ × ℝ)
    (hach : InGaussianICAchievable a b P₁ P₂ r.1 r.2) :
    InGaussianHKRegion a b P₁ P₂ r.1 r.2 := by
  let K := {z : ℝ × ℝ | InGaussianHKRegion a b P₁ P₂ z.1 z.2}
  obtain ⟨compact,convex⟩ := geometry a b P₁ P₂
  have ne : K.Nonempty := ⟨(0,0),zero_mem a b hp.le hP.le⟩
  change r ∈ K
  by_contra outside
  obtain ⟨f,c,hsep,hr⟩ := geometric_hahn_banach_closed_point convex compact.isClosed outside
  let u := f (1,0)
  let v := f (0,1)
  let U := max 0 u
  let V := max 0 v
  have hU : 0≤U := le_max_left _ _
  have hV : 0≤V := le_max_left _ _
  have hu : u≤U := le_max_right _ _
  have hv : v≤V := le_max_right _ _
  have hr1 := hach.1
  have hr2 := hach.2.1
  have hcr : c < U*r.1 + V*r.2 := by
    rw [coordinates] at hr
    exact hr.trans_le (add_le_add (mul_le_mul_of_nonneg_right hu hr1) (mul_le_mul_of_nonneg_right hv hr2))
  obtain ⟨s,hs0,hs1,hsc⟩ := strict_dilation hcr (add_nonneg (mul_nonneg hU hr1) (mul_nonneg hV hr2))
  obtain ⟨q1,hq1,hsu,huq⟩ := lower_rat hs0 hs1 hU
  obtain ⟨q2,hq2,hsv,hvq⟩ := lower_rat hs0 hs1 hV
  have hq : c < (q1:ℝ)*r.1 + (q2:ℝ)*r.2 := by
    rw [mul_add, ← mul_assoc, ← mul_assoc] at hsc
    exact hsc.trans_le (add_le_add (mul_le_mul_of_nonneg_right hsu hr1) (mul_le_mul_of_nonneg_right hsv hr2))
  let score (z : ℝ × ℝ) := (q1:ℝ)*z.1+(q2:ℝ)*z.2
  have continuous_score : Continuous score := by dsimp [score]; fun_prop
  obtain ⟨y,hy,hmax⟩ := compact.exists_isMaxOn ne continuous_score.continuousOn
  have hyc := hq.trans_le (compare_weights scalar ha hb hp hP hach q1 q2 hq1 hq2 hy
    (fun z hz => hmax hz))
  let z : ℝ × ℝ := (if 0≤u then y.1 else 0, if 0≤v then y.2 else 0)
  have hz : z ∈ K := by
    apply downward hy
    all_goals dsimp [z]
    all_goals split <;> first | exact hy.1 | exact hy.2.1 | exact le_rfl
  have heq : f z = U*y.1+V*y.2 := by
    rw [coordinates]
    change u * (if 0≤u then y.1 else 0) + v * (if 0≤v then y.2 else 0) = max 0 u * y.1 + max 0 v * y.2
    by_cases h : 0≤u <;> by_cases h' : 0≤v <;> simp [h,h',max_def]
  have hlt := hsep z hz
  rw [heq] at hlt
  exact (not_lt_of_ge ((add_le_add (mul_le_mul_of_nonneg_right huq hy.1)
    (mul_le_mul_of_nonneg_right hvq hy.2.1)).trans hlt.le)) hyc

theorem main : H1 → H2 → OMA.R_itp_gaussian_interference_channel_R1.H2 := by
  intro geometry scalar a b P₁ P₂ ha hb hp hP r hr
  apply subset_closure
  exact (OMA.R_itp_gaussian_interference_channel_R1.hk_ten_phases a b P₁ P₂ r).mp
    (gaussian_exact geometry scalar a b P₁ P₂ ha hb hp hP r hr)

end OMA.R_itp_gaussian_interference_channel_R1_H2_R2
