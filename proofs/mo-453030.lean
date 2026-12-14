import OMAStatements.S_mo_453030

/-!
# Sharp area bound for the midpoints of perimeter-halving chords

Sudharsan Rajendiran asked how much area the midpoints of perimeter-halving
chords of a planar convex body can enclose. The sharp fraction is one sixteenth.

For polygonal approximations, match opposite half-laps at unit boundary speed
and split them where either tangent changes. A quadratic area inequality for
these paired edges follows by reducing to configurations with at most three
active edges. An incidence count for the midpoint trace controls the unsigned
area, including in the presence of self-intersections. A quantitative escape
estimate retains that bound under approximation of a general convex body.
Peeling free squares from fine grids produces contractible covers in the
definition of curve area. For an equilateral triangle the midpoint locus is
the boundary of a triangle scaled by one quarter about its centroid.

Question: https://mathoverflow.net/questions/453030
-/

namespace HalvingMidpoints
open scoped BigOperators

/-- Twice the signed sum over pairs, in coordinates where the edge directions
are proportional to (1,x i) with x increasing. -/
def energy {ι : Type*} [Fintype ι] (x c : ι → ℝ) : ℝ :=
  ∑ i, ∑ j, c i * c j * |x j - x i|

/-- The distance between two ordered slopes given by finite horizontal cuts. -/
def cutDist {ι κ : Type*} [Fintype κ] (w : κ → ℝ) (χ : κ → ι → ℝ) (i j : ι) : ℝ :=
  ∑ k, w k * (χ k i - χ k j)^2

private theorem cut_one {ι : Type*} [Fintype ι] (x c : ι → ℝ)
    (hc : ∑ i, c i = 0) :
    ∑ i, ∑ j, c i * c j * (x i - x j)^2 = -2 * (∑ i, c i * x i)^2 := by
  classical
  have row (i : ι) :
      ∑ j, c i * c j * (x i - x j)^2 =
      c i * x i^2 * (∑ j, c j) -
      (2*c i*x i) * (∑ j, c j*x j) + c i * (∑ j, c j*x j^2) := by
    simp only [Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl (fun j _ => by ring)
  simp_rw [row, hc, mul_zero, zero_sub]
  rw [Finset.sum_add_distrib]
  simp_rw [neg_mul, Finset.sum_neg_distrib, ← Finset.sum_mul,
    show ∀ i, 2 * c i * x i = 2 * (c i * x i) from fun i => by ring]
  rw [← Finset.mul_sum, hc]
  ring

/-- A separation by any family of cuts is conditionally negative definite. -/
theorem cut_energy {ι κ : Type*} [Fintype ι] [Fintype κ]
    (w : κ → ℝ) (χ : κ → ι → ℝ) (c : ι → ℝ) (hc : ∑ i, c i = 0) :
    ∑ i, ∑ j, c i * c j * cutDist w χ i j =
      -2 * ∑ k, w k * (∑ i, c i * χ k i)^2 := by
  classical
  unfold cutDist
  simp_rw [Finset.mul_sum]
  calc
    _ = ∑ i, ∑ k, ∑ j, c i * c j * (w k * (χ k i - χ k j)^2) :=
      Finset.sum_congr rfl (fun _ _ => Finset.sum_comm)
    _ = ∑ k, ∑ i, ∑ j, c i * c j * (w k * (χ k i - χ k j)^2) := Finset.sum_comm
    _ = ∑ k, w k * (∑ i, ∑ j, c i * c j * (χ k i - χ k j)^2) := by
      simp_rw [Finset.mul_sum]
      exact Finset.sum_congr rfl (fun k _ => Finset.sum_congr rfl
        (fun i _ => Finset.sum_congr rfl (fun j _ => by ring)))
    _ = _ := by
      simp_rw [cut_one _ c hc]
      exact Finset.sum_congr rfl (fun k _ => by ring)

/-- The slope indices are ordered, so subtracting two indicator coordinates
has a fixed sign on every cut. -/
def leftCut {n : ℕ} (k i : Fin n) : ℝ := if k < i then 1 else 0

def slope {n : ℕ} (w : Fin n → ℝ) (i : Fin n) : ℝ :=
  ∑ k, w k * leftCut k i

theorem slope_dist {n : ℕ} (w : Fin n → ℝ) (hw : ∀ k, 0 ≤ w k)
    (i j : Fin n) :
    |slope w j - slope w i| = cutDist w leftCut i j := by
  classical
  wlog hij : i ≤ j generalizing i j
  · rw [abs_sub_comm, this j i (le_of_not_ge hij)]
    unfold cutDist
    exact Finset.sum_congr rfl (fun _ _ => by ring)
  have cut (k : Fin n) : (leftCut k i - leftCut k j)^2 =
      leftCut k j - leftCut k i := by
    unfold leftCut
    split_ifs with hi hj hj <;> first | omega | norm_num
  have pos (k : Fin n) : 0 ≤ w k * (leftCut k j - leftCut k i) := by
    rw [← cut]
    exact mul_nonneg (hw k) (sq_nonneg _)
  unfold slope cutDist
  rw [← Finset.sum_sub_distrib]
  simp_rw [← mul_sub, cut]
  exact abs_of_nonneg (Finset.sum_nonneg (fun k _ => pos k))

theorem energy_nonpos {n : ℕ} (w c : Fin n → ℝ) (hw : ∀ k, 0 ≤ w k)
    (hc : ∑ i, c i = 0) : energy (slope w) c ≤ 0 := by
  unfold energy
  simp_rw [slope_dist w hw, cut_energy w leftCut c hc]
  have h : 0 ≤ ∑ k, w k * (∑ i, c i * leftCut k i)^2 :=
    Finset.sum_nonneg (fun k _ => mul_nonneg (hw k) (sq_nonneg _))
  linarith

/-- On the closure and normalization slice the quadratic coefficient
of the signed midpoint inequality in every feasible direction is nonpositive. -/
theorem length_variation_nonpos {n : ℕ} (w A B d : Fin n → ℝ)
    (hw : ∀ k, 0 ≤ w k) (hA : ∑ i, A i * d i = 0) (hB : ∑ i, B i * d i = 0) :
    energy (slope w) (fun i => B i * d i) +
      9 * energy (slope w) (fun i => A i * d i) ≤ 0 := by
  have h₁ := energy_nonpos w _ hw hA
  have h₂ := energy_nonpos w _ hw hB
  linarith

theorem concave_energy_identity {ι : Type*} [Fintype ι] (x c d : ι → ℝ) (a : ℝ) :
    energy x (fun i => a*c i + (1-a)*d i) =
      a*energy x c + (1-a)*energy x d -
        a*(1-a)*energy x (fun i => c i-d i) := by
  unfold energy
  simp only [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl (fun i _ => Finset.sum_congr rfl (fun j _ => by ring))

/-- The angular estimate at a three-direction vertex, after rescaling the
three acute angles to have sum π and using their positive cotangents. -/
theorem cot_pair_bound (x y z : ℝ) (hx : 0 < x) (hy : 0 < y) (hz : 0 < z)
    (h : x*y + x*z + y*z ≤ 1) :
    9 ≤ 1/(x*y) + 1/(x*z) + 1/(y*z) := by
  have h₁ : 0 ≤ x*(y-z)^2 + y*(x-z)^2 + z*(x-y)^2 := by positivity
  have h₂ : 9*x*y*z ≤ x+y+z := by
    calc
      9*x*y*z ≤ (x+y+z)*(x*y+x*z+y*z) := by linarith only [h₁,
        show x*(y-z)^2 + y*(x-z)^2 + z*(x-y)^2 =
          (x+y+z)*(x*y+x*z+y*z)-9*x*y*z from by ring]
      _ ≤ x+y+z := by simpa using mul_le_mul_of_nonneg_left h (by positivity : 0 ≤ x+y+z)
  field_simp
  nlinarith

end HalvingMidpoints

namespace HalvingMidpoints
open Real

/-- Consecutive changes between opposite signs of cos δ consume angular
distance in the projective half-turn. -/
theorem acute_sum (a b c gap₁ gap₂ gap₃ : ℝ)
    (h₁ : π-a-b ≤ gap₁) (h₂ : π-b-c ≤ gap₂) (h₃ : π-c-a ≤ gap₃)
    (h : gap₁+gap₂+gap₃ = π) : π ≤ a+b+c := by linarith

theorem angle_pair_bound (a b c : ℝ)
    (ha : 0 < a ∧ a < π/2) (hb : 0 < b ∧ b < π/2) (hc : 0 < c ∧ c < π/2)
    (hs : π ≤ a+b+c) :
    9 ≤ tan a*tan b + tan a*tan c + tan b*tan c := by
  have aux (t : ℝ) (ht : 0 < t ∧ t < π/2) : 0 < sin t ∧ 0 < cos t :=
    ⟨sin_pos_of_pos_of_lt_pi ht.1 (by linarith [ht.2,pi_pos]),
     cos_pos_of_mem_Ioo ⟨by linarith [ht.1,pi_pos],ht.2⟩⟩
  obtain ⟨sa,ca⟩ := aux a ha
  obtain ⟨sb,cb⟩ := aux b hb
  obtain ⟨sc,cc⟩ := aux c hc
  have ss : sin (a+b+c) ≤ 0 := by
    have he : a+b+c = (a+b+c-π)+π := by ring
    rw [he,sin_add_pi]
    exact neg_nonpos.mpr (sin_nonneg_of_nonneg_of_le_pi (by linarith)
      (by linarith [ha.2,hb.2,hc.2,pi_pos]))
  rw [sin_add,cos_add,sin_add] at ss
  have hcot : (cos a / sin a)*(cos b / sin b) + (cos a / sin a)*(cos c / sin c) +
      (cos b / sin b)*(cos c / sin c) ≤ 1 := by
    field_simp
    nlinarith only [ss]
  have hh := cot_pair_bound _ _ _ (div_pos ca sa) (div_pos cb sb) (div_pos cc sc) hcot
  simpa only [tan_eq_sin_div_cos, one_div, mul_inv, inv_div] using hh

end HalvingMidpoints

namespace HalvingMidpoints

/-- Coefficients from three active directions: the absolute determinants of
the three sides of a closed triangle agree. This version includes zero cases. -/
theorem triple_signed_bound (x y z a b c u v w : ℝ)
    (hxy : x < y) (hyz : y < z) (hs : a+b+c=0) (hx : x*a+y*b+z*c=0)
    (hu : 9 ≤ u*v+u*w+v*w) :
    0 ≤ (y-x)*(((abs a)*u)*((abs b)*v) + 9*a*b) +
      (z-x)*(((abs a)*u)*((abs c)*w) + 9*a*c) +
      (z-y)*(((abs b)*v)*((abs c)*w) + 9*b*c) := by
  let d := (z-x)*a*c
  have d₁ : (y-x)*a*b = -d := by
    dsimp [d]; linear_combination a*hx - a*x*hs
  have d₃ : (z-y)*b*c = -d := by
    dsimp [d]; linear_combination z*c*hs - c*hx
  have hrel : (z-y)*c = (y-x)*a := by linear_combination hx - y*hs
  have hprod : 0 ≤ a*c := by
    have he : (z-y)*(a*c)=(y-x)*a^2 := by calc
      _ = a*((z-y)*c) := by ring
      _ = _ := by rw [hrel]; ring
    have hz : 0 ≤ (z-y)*(a*c) := by rw [he]; positivity
    exact nonneg_of_mul_nonneg_right hz (sub_pos.mpr hyz)
  have hd : 0 ≤ d := by
    dsimp [d]; rw [mul_assoc]; exact mul_nonneg (sub_nonneg.mpr (hxy.le.trans hyz.le)) hprod
  have h1 : (y-x)*(abs a)*(abs b)=d := by
    have h := congrArg abs d₁
    simpa [abs_mul,abs_of_nonneg (sub_nonneg.mpr hxy.le),abs_of_nonneg hd] using h
  have h2 : (z-x)*(abs a)*(abs c)=d := by
    have h := congrArg abs (show (z-x)*a*c=d from rfl)
    simpa [abs_mul,abs_of_nonneg (sub_nonneg.mpr (hxy.le.trans hyz.le)),abs_of_nonneg hd] using h
  have h3 : (z-y)*(abs b)*(abs c)=d := by
    have h := congrArg abs d₃
    simpa [abs_mul,abs_of_nonneg (sub_nonneg.mpr hyz.le),abs_of_nonneg hd] using h
  have heq : (y-x)*(((abs a)*u)*((abs b)*v)+9*a*b) +
      (z-x)*(((abs a)*u)*((abs c)*w)+9*a*c) +
      (z-y)*(((abs b)*v)*((abs c)*w)+9*b*c) = d*(u*v+u*w+v*w-9) := by
    have d₂ : (z-x)*a*c=d := rfl
    linear_combination u*v*h1 + u*w*h2 + v*w*h3 + 9*d₁ + 9*d₃ +
      9*d₂
  rw [heq]
  exact mul_nonneg hd (sub_nonneg.mpr hu)

end HalvingMidpoints

namespace HalvingMidpoints
open scoped BigOperators
open Set

variable {ι : Type*} [Fintype ι]

def lengthSlice (v : ι → Fin 3 → ℝ) (b : Fin 3 → ℝ) : Set (ι → ℝ) :=
  {t | (∀ i, 0 ≤ t i) ∧ ∑ i, t i • v i = b}

/-- For more than three strictly positive lengths satisfying the three
linear constraints, two opposite perturbations stay in the slice. -/
theorem positive_not_extreme (v : ι → Fin 3 → ℝ) (b : Fin 3 → ℝ)
    (t : ι → ℝ) (hp : ∀ i, 0 < t i) (hs : ∑ i, t i • v i = b)
    (hn : 3 < Fintype.card ι) : t ∉ (lengthSlice v b).extremePoints ℝ := by
  classical
  have hdep : ¬LinearIndependent ℝ v := by
    intro hi
    have h := hi.fintype_card_le_finrank
    simp at h
    omega
  obtain ⟨g,hg,i₀,hi₀⟩ := Fintype.not_linearIndependent_iff.mp hdep
  let d := 1 + ∑ i, |g i| / t i
  have nn (i : ι) : 0 ≤ |g i| / t i := div_nonneg (abs_nonneg _) (hp i).le
  have hd : 0 < d := by
    dsimp [d]
    linarith [Finset.sum_nonneg (fun i (_ : i ∈ Finset.univ) => nn i)]
  have bound (i : ι) : |g i| / d ≤ t i := by
    have h := Finset.single_le_sum (f := fun j => |g j|/t j)
      (fun j (_ : j ∈ Finset.univ) => nn j) (Finset.mem_univ i)
    have h' : |g i| / t i ≤ d := by dsimp [d]; linarith
    rw [div_le_iff₀ hd]
    simpa [mul_comm] using (div_le_iff₀ (hp i)).mp h'
  let a : ι → ℝ := fun i => t i + d⁻¹*g i
  let c : ι → ℝ := fun i => t i - d⁻¹*g i
  have hza : ∑ i, (d⁻¹*g i) • v i = 0 := by
    simp_rw [mul_smul, ← Finset.smul_sum, hg, smul_zero]
  have ha : a ∈ lengthSlice v b := by
    constructor
    · intro i
      have h := bound i
      have h' : -(t i) ≤ g i / d := by
        have habs : |g i / d| ≤ t i := by simpa [abs_div,abs_of_pos hd] using h
        exact (abs_le.mp habs).1
      dsimp [a]; rw [mul_comm, ← div_eq_mul_inv]; linarith
    · dsimp [a]; simp_rw [add_smul, Finset.sum_add_distrib, hs,hza,add_zero]
  have hc : c ∈ lengthSlice v b := by
    constructor
    · intro i
      have habs : |g i / d| ≤ t i := by simpa [abs_div,abs_of_pos hd] using bound i
      dsimp [c]; rw [mul_comm, ← div_eq_mul_inv]; linarith [(abs_le.mp habs).2]
    · dsimp [c]; simp_rw [sub_smul, Finset.sum_sub_distrib, hs,hza,sub_zero]
  have hseg : t ∈ openSegment ℝ a c := by
    refine ⟨1/2,1/2,by norm_num,by norm_num,by norm_num,?_⟩
    funext i
    change (1/2:ℝ)*(t i+d⁻¹*g i) + (1/2:ℝ)*(t i-d⁻¹*g i) = t i
    ring
  intro ht
  have he := congrFun ((mem_extremePoints_iff_left.mp ht).2 a ha c hc hseg) i₀
  change t i₀ + d⁻¹ * g i₀ = t i₀ at he
  exact (mul_ne_zero (inv_ne_zero hd.ne') hi₀) (by linarith)

end HalvingMidpoints

namespace HalvingMidpoints
open scoped BigOperators
open Set

variable {ι : Type*} [Fintype ι]

/-- Points of the length slice that are extreme have at most three active lengths. -/
theorem support_le_three (v : ι → Fin 3 → ℝ) (b : Fin 3 → ℝ) (t : ι → ℝ)
    (ht : t ∈ (lengthSlice v b).extremePoints ℝ) :
    Fintype.card {i // 0 < t i} ≤ 3 := by
  classical
  have hmem : t ∈ lengthSlice v b := ht.1
  let J := {i // 0 < t i}
  let u : J → ℝ := fun i => t i
  let col : J → Fin 3 → ℝ := fun i => v i
  let extend : (J → ℝ) → (ι → ℝ) :=
    fun a i => if h : 0 < t i then a ⟨i,h⟩ else 0
  have hext (a : J → ℝ) (i : J) : extend a i = a i := by simp [extend,i.2]
  have het : extend u = t := by
    funext i
    by_cases hi : 0 < t i
    · simp [extend,hi,u]
    · have heq : t i = 0 := le_antisymm (le_of_not_gt hi) (hmem.1 i)
      simp [extend,heq]
  have hsum (a : J → ℝ) :
      ∑ i, extend a i • v i = ∑ i, a i • col i := by
    rw [← Fintype.sum_subtype_add_sum_subtype (fun i => 0 < t i) (fun i => extend a i • v i)]
    have hz : ∑ i : {i // ¬0 < t i}, extend a i • v i = 0 :=
      Finset.sum_eq_zero (fun i _ => by simp [extend,i.2])
    rw [hz,add_zero]
    exact Finset.sum_congr rfl (fun i _ => by rw [hext])
  have hu : ∑ i, u i • col i = b := by rw [← hsum,het]; exact hmem.2
  have maps (a : J → ℝ) (ha : a ∈ lengthSlice col b) :
      extend a ∈ lengthSlice v b := by
    refine ⟨fun i => ?_, (hsum a).trans ha.2⟩
    by_cases hi : 0 < t i
    · simpa [extend,hi] using ha.1 ⟨i,hi⟩
    · simp [extend,hi]
  have hu_extreme : u ∈ (lengthSlice col b).extremePoints ℝ := by
    refine mem_extremePoints_iff_left.mpr ⟨⟨fun i => i.2.le,hu⟩,?_⟩
    intro a ha c hc hseg
    obtain ⟨s,r,hs,hr,hsr,he⟩ := hseg
    have hl : t ∈ openSegment ℝ (extend a) (extend c) := by
      refine ⟨s,r,hs,hr,hsr,?_⟩
      rw [← het]
      funext i
      by_cases hi : 0 < t i
      · simpa [extend,hi] using congrFun he (⟨i,hi⟩ : J)
      · simp [extend,hi]
    have hal := (mem_extremePoints_iff_left.mp ht).2 _ (maps a ha) _ (maps c hc) hl
    funext i
    exact (hext a i).symm.trans (congrFun hal i)
  by_contra! hn
  exact positive_not_extreme col b u (fun i => i.2) hu hn hu_extreme

/-- Concavity and compactness reduce the signed inequality to its triangular
extreme cases. -/
theorem from_three_lengths (v : ι → Fin 3 → ℝ) (b : Fin 3 → ℝ) (E : (ι → ℝ) → ℝ)
    (hc : IsCompact (lengthSlice v b)) (hv : Convex ℝ (lengthSlice v b))
    (hE : Continuous E) (hconc : ConcaveOn ℝ (lengthSlice v b) E)
    (h3 : ∀ t ∈ lengthSlice v b, Fintype.card {i // 0 < t i} ≤ 3 → 0 ≤ E t) :
    ∀ t ∈ lengthSlice v b, 0 ≤ E t := by
  classical
  have hset : IsClosed {t | t ∈ lengthSlice v b ∧ 0 ≤ E t} :=
    hc.isClosed.inter (isClosed_le continuous_const hE)
  have hcontain : (lengthSlice v b).extremePoints ℝ ⊆
      {t | t ∈ lengthSlice v b ∧ 0 ≤ E t} := by
    intro t ht
    exact ⟨ht.1,h3 t ht.1 (support_le_three v b t ht)⟩
  have h := closure_minimal (convexHull_min hcontain (hconc.convex_ge 0)) hset
  rw [closure_convexHull_extremePoints hc hv] at h
  exact fun t ht => (h ht).2

end HalvingMidpoints

namespace HalvingMidpoints
open scoped BigOperators
open Set

variable {n : ℕ}

def columns (x A B : Fin n → ℝ) (i : Fin n) : Fin 3 → ℝ := ![B i,A i,x i*A i]
def target : Fin 3 → ℝ := ![1,0,0]
def quad (x A B t : Fin n → ℝ) : ℝ :=
  energy x (fun i => B i*t i) + 9*energy x (fun i => A i*t i)

private theorem slice_closed (v : Fin n → Fin 3 → ℝ) (b : Fin 3 → ℝ) :
    IsClosed (lengthSlice v b) := by
  change IsClosed ({t : Fin n → ℝ | ∀ i, 0 ≤ t i} ∩ {t | ∑ i, t i • v i = b})
  have hpos : IsClosed (⋂ i : Fin n, {t : Fin n → ℝ | 0 ≤ t i}) :=
    isClosed_iInter (fun i => isClosed_le continuous_const (continuous_apply i))
  have hpos' : IsClosed {t : Fin n → ℝ | ∀ i, 0 ≤ t i} := by
    simpa only [Set.ofPred_forall] using hpos
  exact hpos'.inter (isClosed_eq (by fun_prop) continuous_const)

private theorem slice_convex (v : Fin n → Fin 3 → ℝ) (b : Fin 3 → ℝ) :
    Convex ℝ (lengthSlice v b) := by
  intro t ht u hu a c ha hc hac
  constructor
  · exact fun i => add_nonneg (mul_nonneg ha (ht.1 i)) (mul_nonneg hc (hu.1 i))
  · change ∑ i, (a*t i + c*u i) • v i = b
    simp_rw [add_smul, mul_smul, Finset.sum_add_distrib, ← Finset.smul_sum, ht.2, hu.2]
    rw [← add_smul,hac,one_smul]

private theorem sums {x A B t : Fin n → ℝ}
    (h : t ∈ lengthSlice (columns x A B) target) :
    (∑ i, B i*t i) = 1 ∧ (∑ i, A i*t i) = 0 := by
  constructor
  · simpa [columns,target,Finset.sum_apply,mul_comm] using congrFun h.2 0
  · simpa [columns,target,Finset.sum_apply,mul_comm] using congrFun h.2 1

private theorem slice_compact (x A B : Fin n → ℝ) (hb : ∀ i, 0 < B i) :
    IsCompact (lengthSlice (columns x A B) target) := by
  apply (isCompact_Icc (a := (0 : Fin n → ℝ)) (b := fun i => 1/B i)).of_isClosed_subset
    (slice_closed _ _)
  intro t ht
  refine ⟨ht.1, fun i => ?_⟩
  rw [le_div_iff₀ (hb i),mul_comm]
  calc
    B i*t i ≤ ∑ j, B j*t j := Finset.single_le_sum
      (fun j (_ : j ∈ Finset.univ) => mul_nonneg (hb j).le (ht.1 j)) (Finset.mem_univ i)
    _ = 1 := (sums ht).1

private theorem quad_concave (w A B : Fin n → ℝ) (hw : ∀ k, 0 ≤ w k) :
    ConcaveOn ℝ (lengthSlice (columns (slope w) A B) target) (quad (slope w) A B) := by
  refine ⟨slice_convex _ _, ?_⟩
  intro t ht u hu a c ha hc hac
  have hsum (C : Fin n → ℝ) (H : (∑ i, C i*t i) = ∑ i, C i*u i) :
      ∑ i, (C i*t i - C i*u i) = 0 := by rw [Finset.sum_sub_distrib,H,sub_self]
  have hA := energy_nonpos w _ hw (hsum A ((sums ht).2.trans (sums hu).2.symm))
  have hB := energy_nonpos w _ hw (hsum B ((sums ht).1.trans (sums hu).1.symm))
  have hc' : c = 1-a := by linarith
  subst c
  have mix (C : Fin n → ℝ) : (fun i => C i*((a • t + (1-a) • u) i)) =
      fun i => a*(C i*t i) + (1-a)*(C i*u i) := by
    funext i
    change C i*(a*t i + (1-a)*u i) = _
    ring
  simp only [quad, smul_eq_mul, mix, concave_energy_identity]
  have hA' := mul_nonpos_of_nonneg_of_nonpos (mul_nonneg ha hc) hA
  have hB' := mul_nonpos_of_nonneg_of_nonpos (mul_nonneg ha hc) hB
  linarith

/-- For ordered slopes, a feasible negative signed-area certificate exists
only if it already exists among supports of cardinality at most three. -/
theorem signed_reduction (w A B : Fin n → ℝ) (hw : ∀ k, 0 ≤ w k) (hb : ∀ i, 0 < B i)
    (small : ∀ t ∈ lengthSlice (columns (slope w) A B) target,
      Fintype.card {i // 0 < t i} ≤ 3 → 0 ≤ quad (slope w) A B t) :
    ∀ t ∈ lengthSlice (columns (slope w) A B) target, 0 ≤ quad (slope w) A B t := by
  apply from_three_lengths _ _ _ (slice_compact _ _ _ hb) (slice_convex _ _)
  · unfold quad energy
    fun_prop
  · exact quad_concave w A B hw
  · exact small

end HalvingMidpoints

namespace HalvingMidpoints

/-- In an ordered triple of directions a closed midpoint chain either has
zero signed area or has alternating nonzero horizontal velocities. -/
theorem ordered_three (x y z a b c p q r : ℝ)
    (hxy : x ≤ y) (hyz : y ≤ z) (hs : a+b+c=0) (hx : x*a+y*b+z*c=0)
    (hp : 0 ≤ p) (hq : 0 ≤ q) (hr : 0 ≤ r)
    (hang : x < y → y < z → a*b<0 → b*c<0 →
      9 ≤ (p/abs a)*(q/abs b) + (p/abs a)*(r/abs c) + (q/abs b)*(r/abs c)) :
    0 ≤ (y-x)*(p*q+9*a*b) + (z-x)*(p*r+9*a*c) + (z-y)*(q*r+9*b*c) := by
  let d := (z-x)*a*c
  have h₁ : (y-x)*(a*b) = -d := by
    dsimp [d]; linear_combination a*hx - a*x*hs
  have h₂ : (z-x)*(a*c) = d := by dsimp [d]; ring
  have h₃ : (z-y)*(b*c) = -d := by
    dsimp [d]; linear_combination z*c*hs - c*hx
  by_cases hd : d ≤ 0
  · have hpos : 0 ≤ (y-x)*(p*q) + (z-x)*(p*r) + (z-y)*(q*r) :=
      add_nonneg (add_nonneg (mul_nonneg (sub_nonneg.mpr hxy) (mul_nonneg hp hq))
        (mul_nonneg (sub_nonneg.mpr (hxy.trans hyz)) (mul_nonneg hp hr)))
        (mul_nonneg (sub_nonneg.mpr hyz) (mul_nonneg hq hr))
    linarith only [h₁,h₂,h₃,hpos,hd]
  have hd' : -d < 0 := neg_neg_of_pos (lt_of_not_ge hd)
  have hab : a*b < 0 := neg_of_mul_neg_right (h₁.trans_lt hd') (sub_nonneg.mpr hxy)
  have hbc : b*c < 0 := neg_of_mul_neg_right (h₃.trans_lt hd') (sub_nonneg.mpr hyz)
  have hxy' : x < y := lt_of_le_of_ne hxy (by rintro rfl; simp at h₁; linarith)
  have hyz' : y < z := lt_of_le_of_ne hyz (by rintro rfl; simp at h₃; linarith)
  have ha : a ≠ 0 := by rintro rfl; simp at hab
  have hb : b ≠ 0 := by rintro rfl; simp at hab
  have hc : c ≠ 0 := by rintro rfl; simp at hbc
  have hh := triple_signed_bound x y z a b c (p/abs a) (q/abs b) (r/abs c)
    hxy' hyz' hs hx (hang hxy' hyz' hab hbc)
  have cancel (u v : ℝ) (hv : v ≠ 0) : (abs v)*(u/abs v) = u := by
    field_simp
  simpa only [cancel _ _ ha, cancel _ _ hb, cancel _ _ hc] using hh

end HalvingMidpoints

namespace HalvingMidpoints
open scoped BigOperators

/-- The only angular condition needed by the finite calculation concerns
three directions in increasing order whose signed coefficients alternate. -/
def angleCondition {n : ℕ} (x a p : Fin n → ℝ) : Prop :=
  ∀ i j k, i < j → j < k → x i < x j → x j < x k → a i*a j<0 → a j*a k<0 →
    9 ≤ (p i/abs (a i))*(p j/abs (a j)) + (p i/abs (a i))*(p k/abs (a k)) +
      (p j/abs (a j))*(p k/abs (a k))

private theorem energy_three (x a : Fin 3 → ℝ) (hm : Monotone x) :
    energy x a = 2*((x 1-x 0)*(a 0*a 1)+(x 2-x 0)*(a 0*a 2)+(x 2-x 1)*(a 1*a 2)) := by
  have h₁ := hm (show (0:Fin 3) ≤ 1 by decide)
  have h₂ := hm (show (0:Fin 3) ≤ 2 by decide)
  have h₃ := hm (show (1:Fin 3) ≤ 2 by decide)
  simp only [energy,Fin.sum_univ_three,sub_self,abs_zero,mul_zero,
    abs_of_nonneg (sub_nonneg.mpr h₁), abs_of_nonneg (sub_nonneg.mpr h₂),
    abs_of_nonneg (sub_nonneg.mpr h₃),abs_of_nonpos (sub_nonpos.mpr h₁),
    abs_of_nonpos (sub_nonpos.mpr h₂),abs_of_nonpos (sub_nonpos.mpr h₃)]
  ring

private theorem energy_two (x a : Fin 2 → ℝ) (hm : Monotone x) :
    energy x a = 2*((x 1-x 0)*(a 0*a 1)) := by
  have h := hm (show (0:Fin 2) ≤ 1 by decide)
  simp only [energy,Fin.sum_univ_two,sub_self,abs_zero,mul_zero,
    abs_of_nonneg (sub_nonneg.mpr h),abs_of_nonpos (sub_nonpos.mpr h)]
  ring

theorem sparse_ordered {n : ℕ} (hn : n ≤ 3) (x a p : Fin n → ℝ)
    (hm : Monotone x) (hp : ∀ i, 0 ≤ p i) (hs : ∑ i,a i=0)
    (hx : ∑ i,x i*a i=0) (ha : angleCondition x a p) :
    0 ≤ energy x p + 9*energy x a := by
  interval_cases n
  · simp [energy]
  · simp [energy]
  · rw [energy_two _ _ hm,energy_two _ _ hm]
    simp only [Fin.sum_univ_two] at hs hx
    have h := ordered_three (x 0) (x 1) (x 1) (a 0) (a 1) 0 (p 0) (p 1) 0
      (hm (by decide)) le_rfl (by linarith) (by linarith) (hp 0) (hp 1) le_rfl
      (by intro _ hlt; exact (lt_irrefl _ hlt).elim)
    linarith only [h]
  · rw [energy_three _ _ hm,energy_three _ _ hm]
    simp only [Fin.sum_univ_three] at hs hx
    have h := ordered_three (x 0) (x 1) (x 2) (a 0) (a 1) (a 2) (p 0) (p 1) (p 2)
      (hm (by decide)) (hm (by decide)) hs hx (hp 0) (hp 1) (hp 2) (ha 0 1 2 (by decide) (by decide))
    linarith only [h]

end HalvingMidpoints

namespace HalvingMidpoints
open scoped BigOperators
variable {n : ℕ}

theorem slope_monotone (w : Fin n → ℝ) (hw : ∀ i,0 ≤ w i) : Monotone (slope w) := by
  intro i j hij
  apply Finset.sum_le_sum
  intro k _
  apply mul_le_mul_of_nonneg_left _ (hw k)
  unfold leftCut
  split_ifs <;> first | omega | norm_num

/-- The signed polygonal quadratic is nonnegative for every normalized length
vector once the alternating-triple angular comparisons are satisfied. -/
theorem finite_signed_bound (w A B : Fin n → ℝ) (hw : ∀ k, 0 ≤ w k) (hb : ∀ i, 0 < B i)
    (hangle : angleCondition (slope w) A B) :
    ∀ t ∈ lengthSlice (columns (slope w) A B) target, 0 ≤ quad (slope w) A B t := by
  classical
  let x := slope w
  apply signed_reduction _ _ _ hw hb
  intro t ht hsupp
  let J := {i // 0 < t i}
  let e := monoEquivOfFin J rfl
  let g : Fin (Fintype.card J) → Fin n := fun i => (e i).val
  have hg : StrictMono g := fun _ _ hij => e.strictMono hij
  have hgpos (i) : 0 < t (g i) := (e i).property
  have supportSum (f : Fin n → ℝ) (h : ∀ i,t i=0 → f i=0) :
      ∑ i,f i = ∑ i,f (g i) := by
    rw [← Fintype.sum_subtype_add_sum_subtype (fun i => 0<t i) f]
    have hz : (∑ i : {i // ¬0<t i}, f i.val) = 0 :=
      Finset.sum_eq_zero (fun i _ => h i (le_antisymm (le_of_not_gt i.property) (ht.1 i)))
    rw [hz,add_zero]
    exact (e.toEquiv.sum_comp (fun i : J => f i.val)).symm
  have supportEnergy (C : Fin n → ℝ) :
      energy x (fun i => C i*t i) = energy (x ∘ g) (fun i => C (g i)*t (g i)) := by
    unfold energy
    rw [supportSum _ (by intro i hi; simp [hi])]
    exact Finset.sum_congr rfl (fun i _ => supportSum _ (by intro j hj; simp [hj]))
  have hs : (∑ i, A i*t i)=0 := by
    simpa [columns,target,Finset.sum_apply,mul_comm] using congrFun ht.2 1
  have hx : (∑ i, x i*(A i*t i))=0 := by
    simpa [x,columns,target,Finset.sum_apply,mul_comm,mul_left_comm,mul_assoc] using congrFun ht.2 2
  rw [supportSum _ (by intro i hi; simp [hi])] at hs hx
  change 0 ≤ energy x (fun i => B i*t i) + 9*energy x (fun i => A i*t i)
  rw [supportEnergy B,supportEnergy A]
  apply sparse_ordered hsupp (x ∘ g) _ _ ((slope_monotone w hw).comp hg.monotone)
    (fun i => mul_nonneg (hb _).le (hgpos i).le) hs hx
  intro i j k hij hjk hxy hyz hab hbc
  have sign (i j) (h : A (g i)*t (g i)*(A (g j)*t (g j)) < 0) : A (g i)*A (g j)<0 := by
    have hh : (A (g i)*A (g j))*(t (g i)*t (g j)) < 0 := by linarith only [h]
    exact neg_of_mul_neg_left hh (mul_nonneg (hgpos _).le (hgpos _).le)
  have ratio (i) : B (g i)*t (g i)/abs (A (g i)*t (g i)) = B (g i)/abs (A (g i)) := by
    rw [abs_mul,abs_of_pos (hgpos i)]
    exact mul_div_mul_right _ _ (hgpos i).ne'
  have bound := hangle _ _ _ (hg hij) (hg hjk) hxy hyz (sign i j hab) (sign j k hbc)
  simpa only [ratio] using bound

end HalvingMidpoints

namespace HalvingMidpoints
open Real

noncomputable def folded (u : ℝ) : ℝ := min u (π-u)

private theorem positive_side {u : ℝ} (hu : 0<u ∧ u<π) (hc : 0<cos u) : u < π/2 := by
  by_contra! h
  exact (not_lt_of_ge (cos_nonpos_of_pi_div_two_le_of_le h (by linarith [hu.2,pi_pos]))) hc

private theorem negative_side {u : ℝ} (hu : 0<u ∧ u<π) (hc : cos u<0) : π/2 < u := by
  by_contra! h
  exact (not_lt_of_ge (cos_nonneg_of_mem_Icc ⟨by linarith [hu.1,pi_pos],h⟩)) hc

private theorem fold_range {u : ℝ} (hu : 0<u ∧ u<π) (hc : cos u ≠ 0) :
    0 < folded u ∧ folded u < π/2 := by
  constructor
  · exact lt_min hu.1 (sub_pos.mpr hu.2)
  · rcases lt_or_gt_of_ne hc with h|h
    · exact lt_of_le_of_lt (min_le_right _ _) (by linarith [negative_side hu h])
    · exact lt_of_le_of_lt (min_le_left _ _) (positive_side hu h)

private theorem opposite_gap {u v : ℝ} (hu : 0<u ∧ u<π) (hv : 0<v ∧ v<π)
    (h : cos u*cos v<0) : π-folded u-folded v = abs (v-u) := by
  rcases mul_neg_iff.mp h with ⟨h₁,h₂⟩ | ⟨h₁,h₂⟩
  · have a := positive_side hu h₁; have b := negative_side hv h₂
    rw [folded,folded,min_eq_left (by linarith : u ≤ π-u),
      min_eq_right (by linarith : π-v ≤ v),abs_of_nonneg (by linarith : 0 ≤ v-u)]
    ring
  · have a := negative_side hu h₁; have b := positive_side hv h₂
    rw [folded,folded,min_eq_right (by linarith : π-u ≤ u),
      min_eq_left (by linarith : v ≤ π-v),abs_of_nonpos (by linarith : v-u ≤ 0)]
    ring

private theorem ratio_fold (u scale : ℝ) (hc : 0<scale) (hu : 0<u ∧ u<π) :
    (scale*sin u)/abs (scale*cos u) = tan (folded u) := by
  rw [abs_mul,abs_of_pos hc,mul_div_mul_left _ _ hc.ne']
  by_cases h : u ≤ π/2
  · have hcos : 0 ≤ cos u := cos_nonneg_of_mem_Icc ⟨by linarith [hu.1,pi_pos],h⟩
    simp [folded,min_eq_left (by linarith : u ≤ π-u),abs_of_nonneg hcos,tan_eq_sin_div_cos]
  · have hcos : cos u ≤ 0 := cos_nonpos_of_pi_div_two_le_of_le (by linarith) (by linarith [hu.2,pi_pos])
    simp [folded,min_eq_right (by linarith : π-u ≤ u),abs_of_nonpos hcos,tan_eq_sin_div_cos]

/-- Convexity constrains the changes of the half-difference of tangent angles
by their mean angular change, also across the seam of the half-perimeter. -/
theorem paired_angle_condition {n : ℕ} (x θ δ scale : Fin n → ℝ)
    (hδ : ∀ i, 0 < δ i ∧ δ i < π) (hscale : ∀ i, 0<scale i)
    (forward : ∀ i j, i<j → abs (δ j-δ i) ≤ θ j-θ i)
    (wrap : ∀ i k, i<k → abs ((π-δ i)-δ k) ≤ π+θ i-θ k) :
    angleCondition x (fun i => scale i*cos (δ i)) (fun i => scale i*sin (δ i)) := by
  intro i j k hij hjk _ _ hab hbc
  have raw (i j) (h : scale i*cos (δ i)*(scale j*cos (δ j))<0) : cos (δ i)*cos (δ j)<0 := by
    have hh : (cos (δ i)*cos (δ j))*(scale i*scale j)<0 := by linarith only [h]
    exact neg_of_mul_neg_left hh (mul_nonneg (hscale _).le (hscale _).le)
  have ab := raw i j hab
  have bc := raw j k hbc
  have ac : 0 < cos (δ k)*cos (δ i) := by
    rcases mul_neg_iff.mp ab with ⟨a,b⟩ | ⟨a,b⟩ <;>
      rcases mul_neg_iff.mp bc with ⟨b',c⟩ | ⟨b',c⟩ <;> first | positivity | linarith | exact mul_pos_of_neg_of_neg c a
  have ca : cos (δ k)*cos (π-δ i)<0 := by rw [cos_pi_sub,mul_neg]; linarith
  have ne (s t : ℝ) (h : s*t<0) : s≠0 ∧ t≠0 := by
    constructor <;> rintro rfl <;> simp at h
  have gi := (opposite_gap (hδ i) (hδ j) ab).trans_le (forward i j hij)
  have gj := (opposite_gap (hδ j) (hδ k) bc).trans_le (forward j k hjk)
  have gk := (opposite_gap (hδ k) (show 0<π-δ i ∧ π-δ i<π by
    constructor <;> linarith [(hδ i).1,(hδ i).2]) ca).trans_le (wrap i k (hij.trans hjk))
  have hfold : folded (π-δ i) = folded (δ i) := by unfold folded; rw [sub_sub_cancel,min_comm]
  rw [hfold] at gk
  have total := acute_sum _ _ _ _ _ _ gi gj gk (by ring)
  simp only [ratio_fold _ _ (hscale _) (hδ _)]
  exact angle_pair_bound _ _ _ (fold_range (hδ i) (ne _ _ ab).1)
    (fold_range (hδ j) (ne _ _ ab).2) (fold_range (hδ k) (ne _ _ bc).2) total

end HalvingMidpoints

namespace HalvingMidpoints
open scoped BigOperators

private theorem slope_step {n : ℕ} (w : Fin (n+1) → ℝ) (i : Fin n) :
    slope w i.succ = slope w i.castSucc + w i.castSucc := by
  classical
  have inc (k : Fin (n+1)) : w k*leftCut k i.succ =
      w k*leftCut k i.castSucc + (if k=i.castSucc then w k else 0) := by
    unfold leftCut
    have eqv : k=i.castSucc ↔ k.val=i.val := Fin.ext_iff
    have ltv : k < i.succ ↔ k.val < i.val+1 := Iff.rfl
    have ltv' : k < i.castSucc ↔ k.val < i.val := Iff.rfl
    simp only [ltv,ltv',eqv]
    split_ifs <;> first | omega | ring
  unfold slope
  simp_rw [inc,Finset.sum_add_distrib]
  simp

theorem ordered_slopes {n : ℕ} (x : Fin n → ℝ) (hm : Monotone x) :
    ∃ (w : Fin n → ℝ) (c : ℝ), (∀ k,0 ≤ w k) ∧ ∀ i,x i = slope w i+c := by
  cases n with
  | zero => exact ⟨fun _ => 0,0,fun i => Fin.elim0 i,fun i => Fin.elim0 i⟩
  | succ n =>
    let w : Fin (n+1) → ℝ := Fin.lastCases 0 (fun i => x i.succ-x i.castSucc)
    have hw (i : Fin n) : w i.castSucc = x i.succ-x i.castSucc := by simp [w]
    refine ⟨w,x 0,?_,?_⟩
    · intro k
      refine Fin.lastCases ?_ (fun i => ?_) k
      · simp [w]
      · exact (hw i).symm ▸ sub_nonneg.mpr (hm i.castSucc_lt_succ.le)
    · intro k
      refine Fin.induction ?_ (fun i ih => ?_) k
      · simp [slope,leftCut]
      · rw [slope_step,hw]; linarith

theorem energy_shift {n : ℕ} (x s f : Fin n → ℝ) (c : ℝ) (hx : ∀ i,x i = s i+c) :
    energy x f = energy s f := by
  simp only [energy,hx,add_sub_add_right_eq_sub]

theorem energy_scale {n : ℕ} (x f : Fin n → ℝ) (r : ℝ) :
    energy x (fun i => r*f i) = r^2 * energy x f := by
  unfold energy
  simp_rw [Finset.mul_sum]
  exact Finset.sum_congr rfl (fun i _ => Finset.sum_congr rfl (fun j _ => by ring))

end HalvingMidpoints

namespace HalvingMidpoints
open scoped BigOperators
open Real

theorem homogeneous_signed_bound {n : ℕ} (x A B t : Fin n → ℝ) (hm : Monotone x)
    (hb : ∀ i,0<B i) (ht : ∀ i,0≤t i)
    (h₁ : ∑ i,A i*t i=0) (h₂ : ∑ i,x i*(A i*t i)=0) (ha : angleCondition x A B) :
    0 ≤ quad x A B t := by
  classical
  obtain ⟨w,c,hw,hx⟩ := ordered_slopes x hm
  let s := slope w
  have conv (i) : x i = s i+c := hx i
  have hs : (∑ i,s i*(A i*t i))=0 := by
    have he : (∑ i,x i*(A i*t i)) = (∑ i,s i*(A i*t i))+c*(∑ i,A i*t i) := by
      simp only [conv,add_mul,Finset.sum_add_distrib,Finset.mul_sum]
    rw [h₁,mul_zero,add_zero,h₂] at he
    exact he.symm
  by_cases hz : ∀ i,t i=0
  · simp [quad,energy,hz]
  push Not at hz
  obtain ⟨k,hk⟩ := hz
  let R := ∑ i,B i*t i
  have hR : 0<R := Finset.sum_pos' (fun i _ => mul_nonneg (hb _).le (ht _))
    ⟨k,Finset.mem_univ _,mul_pos (hb _) (lt_of_le_of_ne (ht _) (Ne.symm hk))⟩
  let u := fun i => R⁻¹*t i
  have rel (D : Fin n → ℝ) : (∑ i,D i*u i) = R⁻¹*(∑ i,D i*t i) := by
    simp only [Finset.mul_sum]; exact Finset.sum_congr rfl (fun i _ => by dsimp [u]; ring)
  have slice : u ∈ lengthSlice (columns s A B) target := by
    refine ⟨fun i => mul_nonneg (inv_nonneg.mpr hR.le) (ht i),?_⟩
    ext i
    fin_cases i
    · simpa [columns,target,Finset.sum_apply,mul_comm] using (rel B).trans (inv_mul_cancel₀ hR.ne')
    · simpa [columns,target,Finset.sum_apply,mul_comm,h₁] using rel A
    · have he : (∑ i,(s i*A i)*t i)=0 := by simpa only [mul_assoc] using hs
      have hf := rel (fun i => s i*A i)
      rw [he,mul_zero] at hf
      simpa [columns,target,Finset.sum_apply,mul_comm] using hf
  have ha' : angleCondition s A B := by
    intro i j k hij hjk hxy hyz hab hbc
    exact ha i j k hij hjk (by simpa only [conv,add_lt_add_iff_right] using hxy)
      (by simpa only [conv,add_lt_add_iff_right] using hyz) hab hbc
  have bound := finite_signed_bound w A B hw hb ha' u slice
  have scale (D : Fin n → ℝ) : energy s (fun i => D i*u i) =
      (R⁻¹)^2*energy x (fun i => D i*t i) := by
    rw [energy_shift x s _ c conv,← energy_scale]
    congr 1
    funext i
    dsimp [u]; ring
  change 0 ≤ energy s (fun i => B i*u i) + 9*energy s (fun i => A i*u i) at bound
  rw [scale,scale] at bound
  have hbnd : 0 ≤ (R⁻¹)^2*quad x A B t := by
    unfold quad; linarith only [bound]
  exact nonneg_of_mul_nonneg_right hbnd (by positivity)

/-- Half-angle formulation for paired equal-time convex polygon edges. The
hypotheses allow successive equal mean angles and stationary midpoint edges. -/
theorem paired_length_bound {n : ℕ} (θ δ t : Fin n → ℝ)
    (hchart : ∀ i, -(π/2)<θ i ∧ θ i<π/2) (hm : Monotone θ)
    (hδ : ∀ i,0<δ i ∧ δ i<π) (ht : ∀ i,0≤t i)
    (forward : ∀ i j,i<j → abs (δ j-δ i) ≤ θ j-θ i)
    (wrap : ∀ i k,i<k → abs ((π-δ i)-δ k) ≤ π+θ i-θ k)
    (hc₁ : ∑ i,(cos (θ i)*cos (δ i))*t i=0)
    (hc₂ : ∑ i,(sin (θ i)*cos (δ i))*t i=0) :
    0 ≤ quad (fun i => tan (θ i)) (fun i => cos (θ i)*cos (δ i))
      (fun i => cos (θ i)*sin (δ i)) t := by
  have hc (i) := cos_pos_of_mem_Ioo (hchart i)
  apply homogeneous_signed_bound _ _ _ _ (fun i j h => strictMonoOn_tan.monotoneOn (hchart i) (hchart j) (hm h))
    (fun i => mul_pos (hc i) (sin_pos_of_pos_of_lt_pi (hδ i).1 (hδ i).2)) ht hc₁
  · convert hc₂ using 1
    apply Finset.sum_congr rfl
    intro i _
    rw [tan_eq_sin_div_cos]
    field_simp [(hc i).ne']
  · exact paired_angle_condition _ _ _ _ hδ hc forward wrap

end HalvingMidpoints

namespace HalvingMidpoints
open scoped BigOperators
open Real

abbrev V := ℝ × ℝ
def wedge (a b : V) : ℝ := a.1*b.2-a.2*b.1
def orderedWedge {n : ℕ} (e : Fin n → V) : ℝ :=
  ∑ i, ∑ j, if i<j then wedge (e i) (e j) else 0
def vertex {n : ℕ} (e : Fin n → V) (j : Fin n) : V :=
  ∑ i, if i < j then e i else 0

/-- The signed shoelace sum, without the factor of one half. Vertices are
obtained by following the edges in order starting at the supplied point. -/
def shoelace {n : ℕ} (base : V) (e : Fin n → V) : ℝ :=
  ∑ j, wedge (base+vertex e j) (base+vertex e j+e j)

private theorem wedge_sum {n : ℕ} (e : Fin n → V) (b : V) :
    wedge (∑ i,e i) b = ∑ i,wedge (e i) b := by
  simp only [wedge,Prod.fst_sum,Prod.snd_sum,Finset.sum_mul,Finset.sum_sub_distrib]

private theorem wedge_sum_right {n : ℕ} (a : V) (e : Fin n → V) :
    wedge a (∑ i,e i) = ∑ i,wedge a (e i) := by
  simp only [wedge,Prod.fst_sum,Prod.snd_sum,Finset.mul_sum,Finset.sum_sub_distrib]

theorem shoelace_eq {n : ℕ} (base : V) (e : Fin n → V) :
    shoelace base e = wedge base (∑ i,e i) + orderedWedge e := by
  have h (j : Fin n) : wedge (base+vertex e j) (base+vertex e j+e j) =
      wedge base (e j) + wedge (vertex e j) (e j) := by simp [wedge]; ring
  have v (j : Fin n) : wedge (vertex e j) (e j) =
      ∑ i, if i<j then wedge (e i) (e j) else 0 := by
    unfold vertex
    rw [wedge_sum]
    exact Finset.sum_congr rfl (fun i _ => by split_ifs <;> simp [wedge])
  simp only [shoelace,h,v,Finset.sum_add_distrib,wedge_sum_right,orderedWedge]
  rw [Finset.sum_comm (s:=Finset.univ) (t:=Finset.univ)
    (f:=fun j i => if i<j then wedge (e i) (e j) else 0)]

def tangent (x u : ℝ) : V := (u,x*u)
def normalEdge (x u : ℝ) : V := (x*u,-u)

private theorem ordered_energy {n : ℕ} (x u : Fin n → ℝ) (hm : Monotone x) :
    energy x u = 2*orderedWedge (fun i => tangent (x i) (u i)) := by
  let f (i j : Fin n) := if i<j then wedge (tangent (x i) (u i)) (tangent (x j) (u j)) else 0
  have term (i j : Fin n) : u i*u j*abs (x j-x i) = f i j+f j i := by
    rcases lt_trichotomy i j with h|rfl|h
    · simp [f,h,not_lt_of_ge h.le,abs_of_nonneg (sub_nonneg.mpr (hm h.le)),wedge,tangent]; ring
    · simp [f]
    · simp [f,h,not_lt_of_ge h.le,abs_of_nonpos (sub_nonpos.mpr (hm h.le)),wedge,tangent]; ring
  have flip : (∑ i, ∑ j,f j i) = ∑ i, ∑ j,f i j := Finset.sum_comm
  simp only [energy,term,Finset.sum_add_distrib,flip]
  change _ = 2*(∑ i,∑ j,f i j)
  ring

private theorem normal_eq {n : ℕ} (x u : Fin n → ℝ) :
    orderedWedge (fun i => normalEdge (x i) (u i)) = orderedWedge (fun i => tangent (x i) (u i)) := by
  unfold orderedWedge
  exact Finset.sum_congr rfl (fun i _ => Finset.sum_congr rfl (fun j _ => by
    split_ifs <;> simp [wedge,normalEdge,tangent]; ring))

private theorem paired_wedge {n : ℕ} (a b : Fin n → V) :
    orderedWedge (fun i => a i+b i)+orderedWedge (fun i => a i-b i)
      = 2*orderedWedge a+2*orderedWedge b := by
  simp only [orderedWedge,Finset.mul_sum,← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl (fun i _ => Finset.sum_congr rfl (fun j _ => by
    split_ifs <;> simp [wedge]; ring))

/-- Complete signed inequality in edge coordinates. U and V are the first
and second halves of the boundary. M is the closed chain of their midpoints. -/
theorem shoelace_signed_bound {n : ℕ} (x u p : Fin n → ℝ) (hm : Monotone x)
    (hs : (∑ i,tangent (x i) (u i))=0)
    (hb : 0 ≤ energy x p+9*energy x u) (base middle : V) :
    let a := fun i => tangent (x i) (u i)
    let b := fun i => normalEdge (x i) (p i)
    let U := fun i => a i+b i
    let Vv := fun i => a i-b i
    0 ≤ shoelace base U + shoelace (base+∑ i,U i) Vv + 16*shoelace middle a := by
  dsimp only
  let a := fun i => tangent (x i) (u i)
  let b := fun i => normalEdge (x i) (p i)
  change 0 ≤ shoelace base (fun i => a i+b i) +
    shoelace (base+∑ i,(a i+b i)) (fun i => a i-b i) + 16*shoelace middle a
  change (∑ i,a i)=0 at hs
  simp only [shoelace_eq,Finset.sum_add_distrib,Finset.sum_sub_distrib,hs,zero_add,zero_sub]
  have cross (d : V) : wedge base d + wedge (base+d) (-d) = 0 := by simp [wedge]; ring
  have h := paired_wedge a b
  have hn : energy x p = 2*orderedWedge b := (ordered_energy x p hm).trans (by rw [normal_eq])
  have ht : energy x u = 2*orderedWedge a := ordered_energy x u hm
  rw [hn,ht] at hb
  have hz : wedge middle 0 = 0 := by simp [wedge]
  linarith only [cross (∑ i,b i),h,hb,hz]

end HalvingMidpoints

namespace HalvingMidpoints
open Real Set MeasureTheory intervalIntegral
open scoped Interval

noncomputable def along (m : V) (θ : ℝ) := m.1*cos θ + m.2*sin θ
noncomputable def across (m : V) (θ : ℝ) := -(m.1*sin θ) + m.2*cos θ
noncomputable def productAt (m : V) (θ : ℝ) := along m θ * across m θ

private theorem along_derivative (m : V) (θ : ℝ) :
    HasDerivAt (along m) (across m θ) θ := by
  unfold along across
  convert (((hasDerivAt_cos θ).const_mul m.1).add ((hasDerivAt_sin θ).const_mul m.2)) using 1 <;> first | rfl | ring

private theorem across_derivative (m : V) (θ : ℝ) :
    HasDerivAt (across m) (-along m θ) θ := by
  unfold across along
  convert (((hasDerivAt_sin θ).const_mul m.1).neg.add ((hasDerivAt_cos θ).const_mul m.2)) using 1 <;> first | rfl | ring

/-- After integration along lines, integrating the excess over each double
sector needs only this boundary term at the two end directions. -/
theorem sector_excess (m : V) (a b : ℝ) :
    (∫ θ in a..b, (along m θ)^2 - (across m θ)^2) = productAt m a - productAt m b := by
  have hd (θ : ℝ) : HasDerivAt (fun φ => -productAt m φ)
      ((along m θ)^2-(across m θ)^2) θ := by
    unfold productAt
    convert ((along_derivative m θ).mul (across_derivative m θ)).neg using 1 <;> first | rfl | ring
  have hc : Continuous (fun θ => (along m θ)^2-(across m θ)^2) := by unfold along across; fun_prop
  exact (integral_eq_sub_of_hasDerivAt (fun θ _ => hd θ) (hc.intervalIntegrable _ _)).trans (by ring)

/-- Integrating the absolute polar Jacobian on a chord of a disk, based at an
interior pivot. Here u,v are the two components of that pivot in the moving frame. -/
theorem radial_chord (R u v : ℝ) (hin : u^2+v^2 ≤ R^2) :
    (∫ r in (-u-sqrt (R^2-v^2))..(-u+sqrt (R^2-v^2)), abs r) = R^2+u^2-v^2 := by
  let d := sqrt (R^2-v^2)
  have hd : 0 ≤ d := sqrt_nonneg _
  have hd₂ : d^2=R^2-v^2 := sq_sqrt (by linarith [sq_nonneg u])
  have hleft : -u-d ≤ 0 := by nlinarith [sq_nonneg (u+d)]
  have hright : 0 ≤ -u+d := by nlinarith [sq_nonneg (u-d)]
  have hl : (∫ r in (-u-d)..0, abs r) = ∫ r in (-u-d)..0, -r := by
    apply intervalIntegral.integral_congr; intro r hr
    exact abs_of_nonpos ((uIcc_of_le hleft) ▸ hr).2
  have hr : (∫ r in 0..(-u+d), abs r) = ∫ r in 0..(-u+d), r := by
    apply intervalIntegral.integral_congr; intro r hr
    exact abs_of_nonneg ((uIcc_of_le hright) ▸ hr).1
  change (∫ r in (-u-d)..(-u+d), abs r) = _
  rw [← integral_add_adjacent_intervals (b:=0) (continuous_abs.intervalIntegrable _ _)
    (continuous_abs.intervalIntegrable _ _),hl,hr,intervalIntegral.integral_neg,integral_id,integral_id]
  linarith only [hd₂]

/-- At a polygon edge the two adjacent sector contributions differ by its
negative oriented shoelace determinant. -/
theorem sector_jump (m : V) (θ t : ℝ) :
    let e : V := (t*cos θ,t*sin θ)
    productAt (m+e) θ - productAt m θ = -wedge m (m+e) := by
  dsimp [productAt,along,across,wedge]
  linear_combination (t*(-m.1*sin θ+m.2*cos θ))*(sin_sq_add_cos_sq θ)


end HalvingMidpoints

namespace HalvingMidpoints
open Real Set MeasureTheory

noncomputable def pivotMap (m : V) (q : ℝ × ℝ) : V := m+polarCoord.symm q

/-- Signed radii are permitted. An angular interval of length at most π
gives at most one preimage of a point other than the pivot. -/
theorem signed_polar_inj (m : V) {a b : ℝ} (hlen : b-a ≤ π) :
    InjOn (pivotMap m) {q | q.1 ≠ 0 ∧ q.2 ∈ Ioo a b} := by
  rintro ⟨r,θ⟩ ⟨hr,hθ⟩ ⟨s,φ⟩ ⟨hs,hφ⟩ h
  change a < θ ∧ θ < b at hθ
  change a < φ ∧ φ < b at hφ
  have e : (r*cos θ,r*sin θ) = (s*cos φ,s*sin φ) := add_left_cancel (a:=m) h
  have ex := congrArg Prod.fst e; have ey := congrArg Prod.snd e
  dsimp only at ex ey
  have hzero : r*sin (θ-φ)=0 := by
    rw [sin_sub]; linear_combination cos φ * ey - sin φ * ex
  have heq : θ=φ := by
    have hh := (sin_eq_zero_iff_of_lt_of_lt (by linarith : -π < θ-φ) (by linarith : θ-φ < π)).mp
      ((mul_eq_zero.mp hzero).resolve_left hr)
    linarith
  subst φ
  have hradius : r=s := by
    by_cases c : cos θ=0
    · have ss : sin θ≠0 := by intro hh; simpa [hh,c] using sin_sq_add_cos_sq θ
      exact mul_right_cancel₀ ss ey
    · exact mul_right_cancel₀ c ex
  subst s
  rfl

theorem sector_map_measure (m : V) {a b : ℝ} (hlen : b-a≤π) (D : Set (ℝ × ℝ))
    (hD : MeasurableSet D) (hsub : D ⊆ {q | q.1 ≠ 0 ∧ q.2 ∈ Ioo a b}) :
    volume (pivotMap m '' D) = ∫⁻ q in D, ENNReal.ofReal (abs q.1) := by
  have hd (q : ℝ × ℝ) : HasFDerivAt (pivotMap m) (fderivPolarCoordSymm q) q :=
    (hasFDerivAt_polarCoord_symm q).const_add m
  simpa only [det_fderivPolarCoordSymm] using
    (lintegral_abs_det_fderiv_eq_addHaar_image volume hD (fun q _ => (hd q).hasFDerivWithinAt)
      ((signed_polar_inj m hlen).mono hsub)).symm

theorem disk_slice (m : V) (θ r R : ℝ) (hin : m.1^2+m.2^2 ≤ R^2) :
    let z := pivotMap m (r,θ)
    (z.1^2+z.2^2 ≤ R^2) ↔
      r ∈ Icc (-along m θ-sqrt (R^2-(across m θ)^2))
              (-along m θ+sqrt (R^2-(across m θ)^2)) := by
  let u := along m θ
  let v := across m θ
  have frame : u^2+v^2 = m.1^2+m.2^2 := by
    dsimp [u,v,along,across]
    linear_combination (m.1^2+m.2^2)*(sin_sq_add_cos_sq θ)
  have dist : (pivotMap m (r,θ)).1^2 + (pivotMap m (r,θ)).2^2 = (r+u)^2+v^2 := by
    change (m.1+r*cos θ)^2+(m.2+r*sin θ)^2=(r+u)^2+v^2
    dsimp [u,v,along,across]
    linear_combination (r^2-m.1^2-m.2^2)*(sin_sq_add_cos_sq θ)
  let d := sqrt (R^2-v^2)
  have hd : 0 ≤ d := sqrt_nonneg _
  have hd' : d^2 = R^2-v^2 := sq_sqrt (by linarith [sq_nonneg u])
  dsimp only
  rw [dist]
  change (r+u)^2+v^2≤R^2 ↔ -u-d ≤ r ∧ r ≤ -u+d
  rw [show (r+u)^2+v^2≤R^2 ↔ (r+u)^2≤d^2 by rw [hd']; constructor <;> intro h <;> linarith only [h]]
  rw [sq_le_sq,abs_of_nonneg hd,abs_le]
  constructor <;> intro h <;> constructor <;> linarith [h.1,h.2]

end HalvingMidpoints

namespace HalvingMidpoints
open Real MeasureTheory Set Filter intervalIntegral
open scoped Topology Interval

def radialWindow (L U : ℝ → ℝ) (a b : ℝ) : Set (ℝ × ℝ) :=
  {q | q.1 ≠ 0 ∧ q.2 ∈ Ioo a b ∧ q.1 ∈ Icc (L q.2) (U q.2)}

theorem measurable_window {L U : ℝ → ℝ} (hL : Continuous L) (hU : Continuous U)
    (a b : ℝ) : MeasurableSet (radialWindow L U a b) := by
  apply MeasurableSet.inter (isOpen_ne_fun continuous_fst continuous_const).measurableSet
  apply MeasurableSet.inter (measurable_snd measurableSet_Ioo)
  exact (measurableSet_le (hL.comp continuous_snd).measurable measurable_fst).inter
    (measurableSet_le measurable_fst (hU.comp continuous_snd).measurable)

private theorem radial_window_integral {L U : ℝ → ℝ} (hL : Continuous L) (hU : Continuous U) (a b : ℝ) :
    (∫⁻ q in radialWindow L U a b, ENNReal.ofReal (abs q.1)) =
      ∫⁻ s in Ioo a b, ∫⁻ r in Icc (L s) (U s), ENNReal.ofReal (abs r) := by
  classical
  let D := radialWindow L U a b
  have hD := measurable_window hL hU a b
  let f (q : ℝ × ℝ) : ENNReal := ENNReal.ofReal (abs q.1)
  rw [← lintegral_indicator hD,Measure.volume_eq_prod ℝ ℝ]
  change (∫⁻ q, D.indicator f q ∂(volume.prod volume)) = _
  rw [lintegral_prod_symm' _ ((by dsimp [f]; fun_prop : Measurable f).indicator hD)]
  rw [← lintegral_indicator measurableSet_Ioo]
  apply lintegral_congr
  intro s
  by_cases hs : s ∈ Ioo a b
  · rw [indicator_of_mem hs,← lintegral_indicator measurableSet_Icc]
    apply lintegral_congr
    intro r
    by_cases hr : r=0
    · subst r; simp [radialWindow,f,indicator]
    · by_cases hm : r ∈ Icc (L s) (U s)
      · rw [indicator_of_mem (show (r,s) ∈ radialWindow L U a b from ⟨hr,hs,hm⟩),indicator_of_mem hm]
      · rw [indicator_of_notMem (show (r,s) ∉ radialWindow L U a b from fun h => hm h.2.2),indicator_of_notMem hm]
  · rw [indicator_of_notMem hs]
    have hz (r : ℝ) : (r,s) ∉ radialWindow L U a b := fun h => hs h.2.1
    simp only [indicator_of_notMem (hz _),lintegral_zero]

noncomputable def sectorDomain (m : V) (R a b : ℝ) :=
  radialWindow (fun s => -along m s-sqrt (R^2-(across m s)^2))
    (fun s => -along m s+sqrt (R^2-(across m s)^2)) a b

/-- Exact ordinary area of a disk clipped by the double sector swept about
one interior midpoint vertex, with the possible pivot removed (a null set). -/
theorem disk_sector_area (m : V) (R a b : ℝ) (hab : a≤b) (hlen : b-a≤π)
    (hin : m.1^2+m.2^2 ≤ R^2) :
    volume (pivotMap m '' sectorDomain m R a b) =
      ENNReal.ofReal (R^2*(b-a)+productAt m a-productAt m b) := by
  let u := along m
  let v := across m
  let L := fun s => -u s-sqrt (R^2-(v s)^2)
  let U := fun s => -u s+sqrt (R^2-(v s)^2)
  have hl : Continuous L := by dsimp [L,u,v,along,across]; fun_prop
  have hu : Continuous U := by dsimp [U,u,v,along,across]; fun_prop
  have bounds (s) : L s ≤ U s := by dsimp [L,U]; linarith [sqrt_nonneg (R^2-(v s)^2)]
  have inside (s) : (u s)^2+(v s)^2≤R^2 := by
    have eq : (u s)^2+(v s)^2=m.1^2+m.2^2 := by
      dsimp [u,v,along,across]; linear_combination (m.1^2+m.2^2)*(sin_sq_add_cos_sq s)
    exact eq.trans_le hin
  change volume (pivotMap m '' radialWindow L U a b) = _
  rw [sector_map_measure m hlen _ (measurable_window hl hu a b)
    (fun _ h => ⟨h.1,h.2.1⟩),radial_window_integral hl hu]
  let G := fun s => R^2+((u s)^2-(v s)^2)
  have hg : Continuous G := by dsimp [G,u,v,along,across]; fun_prop
  have radial (s) : (∫⁻ r in Icc (L s) (U s), ENNReal.ofReal (abs r)) = ENNReal.ofReal (G s) := by
    rw [← ofReal_integral_eq_lintegral_ofReal (continuous_abs.integrableOn_Icc)
      (Eventually.of_forall (fun r => abs_nonneg r)),integral_Icc_eq_integral_Ioc,
      ← intervalIntegral.integral_of_le (bounds s)]
    rw [show (∫ r in L s..U s,abs r) = R^2+(u s)^2-(v s)^2 from radial_chord _ _ _ (inside s)]
    congr 1; dsimp [G]; ring
  simp_rw [radial]
  have pos (s) : 0 ≤ G s := by dsimp [G]; linarith [(inside s),sq_nonneg (u s)]
  rw [← ofReal_integral_eq_lintegral_ofReal
    (hg.integrableOn_Icc.mono_set Ioo_subset_Icc_self) (Eventually.of_forall pos),
    restrict_Ioo_eq_restrict_Ioc,← intervalIntegral.integral_of_le hab]
  have excess : (∫ s in a..b, (u s)^2-(v s)^2) = productAt m a-productAt m b := sector_excess _ _ _
  have hcont : Continuous (fun s => (u s)^2-(v s)^2) := by dsimp [u,v,along,across]; fun_prop
  dsimp only [G]
  rw [intervalIntegral.integral_add (continuous_const.intervalIntegrable _ _)
    (hcont.intervalIntegrable _ _),intervalIntegral.integral_const,excess]
  congr 1; simp only [smul_eq_mul]; ring

end HalvingMidpoints

namespace HalvingMidpoints
open Real MeasureTheory Set intervalIntegral
open scoped BigOperators Interval

private theorem sector_expression_nonnegative (m : V) (R a b : ℝ) (hab : a ≤ b)
    (hin : m.1^2+m.2^2 ≤ R^2) :
    0 ≤ R^2*(b-a)+productAt m a-productAt m b := by
  have hp (s : ℝ) : 0 ≤ R^2+((along m s)^2-(across m s)^2) := by
    have h : (along m s)^2+(across m s)^2=m.1^2+m.2^2 := by
      dsimp [along,across]; linear_combination (m.1^2+m.2^2)*(sin_sq_add_cos_sq s)
    linarith [sq_nonneg (along m s)]
  have hc : Continuous (fun s => (along m s)^2-(across m s)^2) := by dsimp [along,across]; fun_prop
  have h := intervalIntegral.integral_nonneg (μ:=volume) (a:=a) (b:=b) hab (fun s _ => hp s)
  rw [intervalIntegral.integral_add (continuous_const.intervalIntegrable _ _)
    (hc.intervalIntegrable _ _),intervalIntegral.integral_const,sector_excess] at h
  simp only [smul_eq_mul] at h
  linarith only [h]

/-- Sum of ordinary sector areas, with overlaps counted by multiplicity. A
full projective turn contributes exactly the disk area minus the doubled signed
shoelace area of its closed envelope. -/
theorem total_sector_area (m : ℕ → V) (θ : ℕ → ℝ) (n : ℕ) (R : ℝ)
    (hs : θ n=θ 0+π) (hm : m n = m 0)
    (hlen : ∀ i<n, θ i ≤ θ (i+1) ∧ θ (i+1)-θ i ≤ π)
    (hR : ∀ i<n, (m (i+1)).1^2+(m (i+1)).2^2 ≤ R^2)
    (edge : ∀ i<n, ∃ t : ℝ, m (i+1)=m i+(t*cos (θ i),t*sin (θ i))) :
    (∑ i ∈ Finset.range n,
      (volume (pivotMap (m (i+1)) '' sectorDomain (m (i+1)) R (θ i) (θ (i+1)))).toReal) =
      π*R^2 - ∑ i ∈ Finset.range n, wedge (m i) (m (i+1)) := by
  let F := fun i => productAt (m i) (θ i)
  have periodic : F n = F 0 := by simp [F,hs,hm,productAt,along,across,sin_add_pi,cos_add_pi]; ring
  have term (i) (hi : i ∈ Finset.range n) :
      (volume (pivotMap (m (i+1)) '' sectorDomain (m (i+1)) R (θ i) (θ (i+1)))).toReal =
        R^2*(θ (i+1)-θ i) - wedge (m i) (m (i+1)) - (F (i+1)-F i) := by
    have h := Finset.mem_range.mp hi
    rw [disk_sector_area _ _ _ _ (hlen i h).1 (hlen i h).2 (hR i h),
      ENNReal.toReal_ofReal (sector_expression_nonnegative _ _ _ _ (hlen i h).1 (hR i h))]
    obtain ⟨t,ht⟩ := edge i h
    have jump := sector_jump (m i) (θ i) t
    dsimp only at jump
    rw [← ht] at jump
    dsimp [F]; linarith only [jump]
  rw [Finset.sum_congr rfl term]
  rw [Finset.sum_sub_distrib,Finset.sum_sub_distrib,← Finset.mul_sum,Finset.sum_range_sub,
    Finset.sum_range_sub,periodic,hs]
  ring

end HalvingMidpoints

namespace HalvingMidpoints
open Real
open scoped BigOperators

noncomputable def polarEdge (φ t : ℝ) : V := (cos φ*t,sin φ*t)
noncomputable def averageEdge (u v : V) : V := ((u.1+v.1)/2,(u.2+v.2)/2)

/-- A closed polygonal boundary traversed in two equal-time halves. Tangents
are given by their increasing unwrapped angles. Its doubled shoelace area
plus sixteen times the doubled signed area of its midpoint chain is nonnegative. -/
theorem boundary_signed_bound {n : ℕ} (θ δ t : Fin n → ℝ)
    (hchart : ∀ i, -(π/2)<θ i ∧ θ i<π/2)
    (hδ : ∀ i,0<δ i ∧ δ i<π) (ht : ∀ i,0≤t i)
    (firstMono : Monotone (fun i => θ i-δ i)) (secondMono : Monotone (fun i => θ i+δ i))
    (turn₁ : ∀ i k,i<k → θ k-δ k ≤ θ i+δ i)
    (turn₂ : ∀ i k,i<k → θ k+δ k ≤ θ i-δ i+2*π)
    (closure : (∑ i,polarEdge (θ i-δ i) (t i)) + (∑ i,polarEdge (θ i+δ i) (t i)) = 0)
    (base middle : V) :
    let U := fun i => polarEdge (θ i-δ i) (t i)
    let Vv := fun i => polarEdge (θ i+δ i) (t i)
    0 ≤ shoelace base U + shoelace (base+∑ i,U i) Vv +
      16*shoelace middle (fun i => averageEdge (U i) (Vv i)) := by
  let x := fun i => tan (θ i)
  let A := fun i => cos (θ i)*cos (δ i)
  let B := fun i => cos (θ i)*sin (δ i)
  let u := fun i => A i*t i
  let p := fun i => B i*t i
  let a := fun i => tangent (x i) (u i)
  let b := fun i => normalEdge (x i) (p i)
  have hc (i) := cos_pos_of_mem_Ioo (hchart i)
  have mult (i) (v : ℝ) : x i*(cos (θ i)*v*t i)=sin (θ i)*v*t i := by
    dsimp [x]; rw [tan_eq_sin_div_cos]; field_simp [(hc i).ne']
  have first (i) : polarEdge (θ i-δ i) (t i)=a i+b i := by
    ext <;> simp [polarEdge,a,b,tangent,normalEdge,u,p,A,B,cos_sub,sin_sub,mult] <;> ring
  have second (i) : polarEdge (θ i+δ i) (t i)=a i-b i := by
    ext <;> simp [polarEdge,a,b,tangent,normalEdge,u,p,A,B,cos_add,sin_add,mult] <;> ring
  have average (i) : averageEdge (a i+b i) (a i-b i) = a i := by
    ext <;> simp [averageEdge]
  simp only [first,second,Finset.sum_add_distrib,Finset.sum_sub_distrib] at closure
  have haz : (∑ i,a i) = 0 := by
    have hdouble : (∑ i,a i)+(∑ i,a i)=0 := by simpa only [add_add_sub_cancel] using closure
    apply Prod.ext
    · simpa using congrArg Prod.fst hdouble
    · simpa using congrArg Prod.snd hdouble
  have h₁ : (∑ i,A i*t i)=0 := by simpa [a,tangent,u,Prod.fst_sum] using congrArg Prod.fst haz
  have h₂ : (∑ i,(sin (θ i)*cos (δ i))*t i)=0 := by
    simpa [a,tangent,u,A,Prod.snd_sum,mult] using congrArg Prod.snd haz
  have hm : Monotone θ := by
    intro i j hij
    have h₁ := firstMono hij; have h₂ := secondMono hij
    dsimp only at h₁ h₂; linarith
  have forward (i j) (hij : i<j) : abs (δ j-δ i) ≤ θ j-θ i := by
    have h₁ := firstMono hij.le; have h₂ := secondMono hij.le
    dsimp only at h₁ h₂; rw [abs_le]; constructor <;> linarith
  have wrap (i k) (hik : i<k) : abs ((π-δ i)-δ k) ≤ π+θ i-θ k := by
    rw [abs_le]; constructor <;> linarith [turn₁ i k hik,turn₂ i k hik]
  have hb := paired_length_bound θ δ t hchart hm hδ ht forward wrap h₁ h₂
  have hxm : Monotone x := fun i j hij => strictMonoOn_tan.monotoneOn (hchart i) (hchart j) (hm hij)
  have h := shoelace_signed_bound x u p hxm haz hb base middle
  dsimp only
  simp only [first,second,average]
  exact h

end HalvingMidpoints

namespace HalvingMidpoints
open Real Filter Set
open scoped Topology

/-- If the unique tangent through an exterior test point is horizontal, a
coordinate along that line identifies every other tangent by its intercept. -/
theorem intercept_limit (h : ℝ → ℝ) (h₀ : h 0 = 0) (hd : HasDerivAt h 0 0) :
    Tendsto (fun s => h s / sin s) (𝓝[>] 0) (𝓝 0) := by
  have f : Tendsto (fun s => h s/s) (𝓝[>] 0) (𝓝 0) := by
    simpa [h₀,div_eq_inv_mul] using hd.tendsto_slope_zero_right
  have g : Tendsto (fun s => sin s/s) (𝓝[>] 0) (𝓝 1) := by
    simpa [div_eq_inv_mul] using (hasDerivAt_sin 0).tendsto_slope_zero_right
  have both := f.div g one_ne_zero
  have heq : (fun s => h s/s / (sin s/s)) =ᶠ[𝓝[>] 0] fun s => h s/sin s := by
    filter_upwards [self_mem_nhdsWithin (a:=0) (s:=Ioi (0:ℝ))] with s hs
    exact div_div_div_cancel_right₀ (ne_of_gt (show 0<s from hs)) _ _
  simpa using both.congr' heq

/-- A unique incident support line puts the point in an unbounded component.
The contact is the origin, the line is the x axis, and the positive x
direction points from contact towards the test point. -/
theorem single_line_unbounded (M : Set V) (h : ℝ → ℝ) (z : ℝ) (hz : 0<z)
    (hc : ContinuousOn h (Ioo 0 π))
    (hlimit : Tendsto (fun s => h s/sin s) (𝓝[>] 0) (𝓝 0))
    (unique : ∀ s ∈ Ioo 0 π, z*sin s ≠ h s)
    (contact : ∀ r : ℝ, (r,0) ∈ M → r=0 ∨ ∃ s ∈ Ioo 0 π, r*sin s=h s) :
    ¬Bornology.IsBounded (connectedComponentIn Mᶜ (z,0)) := by
  let r := fun s => h s/sin s
  have pos (s : ℝ) (hs : s ∈ Ioo 0 π) := sin_pos_of_pos_of_lt_pi hs.1 hs.2
  have hr : ContinuousOn r (Ioo 0 π) := hc.div continuous_sin.continuousOn (fun s hs => (pos s hs).ne')
  have near : ∀ᶠ s in 𝓝[>] (0:ℝ), s ∈ Ioo 0 π ∧ r s < z :=
    Filter.Eventually.and (Ioo_mem_nhdsGT pi_pos) (hlimit.eventually_lt_const hz)
  obtain ⟨s₀,hs₀,hz₀⟩ := near.exists
  have all (s : ℝ) (hs : s ∈ Ioo 0 π) : r s < z := by
    by_contra! hle
    obtain ⟨v,hv,he⟩ := isPreconnected_Ioo.intermediate_value hs₀ hs hr ⟨hz₀.le,hle⟩
    exact unique v hv ((div_eq_iff (pos v hv).ne').mp he).symm
  let ray : Set V := (fun v : ℝ => (v,(0:ℝ))) '' Ici z
  have hout : ray ⊆ Mᶜ := by
    rintro _ ⟨v,hv,rfl⟩ hM
    rcases contact v hM with rfl|⟨s,hs,hh⟩
    · exact (not_le.mpr hz) hv
    · have he : r s=v := (div_eq_iff (pos s hs).ne').mpr hh.symm
      exact not_lt_of_ge hv (he ▸ all s hs)
  have hcRay : IsPreconnected ray := isPreconnected_Ici.image _ (by fun_prop)
  have subset := hcRay.subset_connectedComponentIn (show (z,(0:ℝ)) ∈ ray from ⟨z,Set.mem_Ici.mpr le_rfl,rfl⟩) hout
  intro hbounded
  obtain ⟨b,hb⟩ := (hbounded.subset subset).image_fst.exists_norm_le
  let q := max z b+1
  have hq : z ≤ q := by dsimp [q]; linarith [le_max_left z b]
  have hq' : b < q := by dsimp [q]; linarith [le_max_right z b]
  have hin : q ∈ Prod.fst '' ray := ⟨(q,0),⟨q,hq,rfl⟩,rfl⟩
  exact (not_lt_of_ge ((le_abs_self q).trans (hb q hin))) hq'

end HalvingMidpoints

namespace HalvingMidpoints
open Real Set MeasureTheory

noncomputable def lineValue (m z : V) (θ : ℝ) := across (z-m) θ

private theorem value_at_image (m : V) (θ r φ : ℝ) :
    lineValue m (pivotMap m (r,θ)) φ = r*sin (θ-φ) := by
  change -((m.1+r*cos θ-m.1)*sin φ)+(m.2+r*sin θ-m.2)*cos φ=_
  rw [sin_sub]; ring

private theorem on_line (m z : V) (θ : ℝ) (h : lineValue m z θ=0) :
    pivotMap m (along (z-m) θ,θ)=z := by
  change -( (z.1-m.1)*sin θ)+(z.2-m.2)*cos θ=0 at h
  have cir := sin_sq_add_cos_sq θ
  ext
  · change m.1+((z.1-m.1)*cos θ+(z.2-m.2)*sin θ)*cos θ=z.1
    linear_combination (z.1-m.1)*cir + sin θ*h
  · change m.2+((z.1-m.1)*cos θ+(z.2-m.2)*sin θ)*sin θ=z.2
    linear_combination (z.2-m.2)*cir - cos θ*h

/-- Membership in the rotating polygon-vertex sector can be tested by the
opposite endpoint signs of a single line equation. -/
theorem sector_iff_sign (m z : V) (R a b : ℝ) (hab : a≤b) (width : b-a≤π)
    (hm : m.1^2+m.2^2≤R^2) (hz : z.1^2+z.2^2≤R^2) :
    z ∈ pivotMap m '' sectorDomain m R a b ↔ lineValue m z a * lineValue m z b < 0 := by
  constructor
  · rintro ⟨⟨r,θ⟩,⟨hr,hθ,_⟩,rfl⟩
    change a < θ ∧ θ < b at hθ
    rw [value_at_image,value_at_image]
    have pos := sin_pos_of_pos_of_lt_pi (by linarith [hθ.1] : 0 < θ-a) (by linarith [hθ.2] : θ-a<π)
    have neg := sin_pos_of_pos_of_lt_pi (by linarith [hθ.2] : 0 < b-θ) (by linarith [hθ.1] : b-θ<π)
    rw [show θ-b= -(b-θ) by ring,sin_neg]
    have h := mul_pos (sq_pos_of_ne_zero hr) (mul_pos pos neg)
    linarith only [h]
  · intro signs
    have hc : ContinuousOn (lineValue m z) (Icc a b) := by unfold lineValue across; fun_prop
    have root : ∃ θ ∈ Icc a b, lineValue m z θ=0 := by
      rcases mul_neg_iff.mp signs with ⟨pa,nb⟩|⟨na,pb⟩
      · exact intermediate_value_Icc' hab hc ⟨nb.le,pa.le⟩
      · exact intermediate_value_Icc hab hc ⟨na.le,pb.le⟩
    obtain ⟨θ,hθ,h0⟩ := root
    have la : a≠θ := by rintro rfl; simp [h0] at signs
    have rb : θ≠b := by rintro rfl; simp [h0] at signs
    let r := along (z-m) θ
    have heq : pivotMap m (r,θ) = z := on_line m z θ h0
    have hr : r≠0 := by
      intro h
      have eq : z=m := by rw [← heq,h]; change (m.1+0*cos θ,m.2+0*sin θ)=m; simp
      simp [eq,lineValue,across] at signs
    refine ⟨(r,θ),⟨hr,⟨lt_of_le_of_ne hθ.1 la,lt_of_le_of_ne hθ.2 rb⟩,?_⟩,heq⟩
    apply (disk_slice m θ r R hm).mp
    simpa only [heq] using hz

end HalvingMidpoints

namespace HalvingMidpoints
open Real Set MeasureTheory
open scoped BigOperators Classical

private theorem parity_flips (σ : ℕ → Bool) (n : ℕ) :
    (∑ i ∈ Finset.range n, if σ i=σ (i+1) then 0 else 1) % 2 =
      (if σ 0=σ n then (0:ℕ) else 1) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ]
    cases ha : σ 0 <;> cases hb : σ n <;> cases hc : σ (n+1) <;>
      simp [ha,hb] at ih ⊢ <;> omega

/-- Moving a contact along a straight edge preserves the equation of its
tangent line. -/
private theorem value_edge (m z : V) (s θ : ℝ) :
    lineValue (m+(s*cos θ,s*sin θ)) z θ=lineValue m z θ := by
  dsimp [lineValue,across]; ring

/-- Away from the edge lines the double-sector incidence count over a
projective half-turn is odd. This gives one global covering and, in every
cell for which uniqueness is impossible, at least three coverings. -/
theorem odd_sector_count (m : ℕ → V) (θ : ℕ → ℝ) (n : ℕ) (R : ℝ) (z : V)
    (hz : z.1^2+z.2^2≤R^2)
    (seam : θ n=θ 0+π) (close : m n=m 0)
    (hlen : ∀ i<n, θ i ≤ θ (i+1) ∧ θ (i+1)-θ i ≤ π)
    (hR : ∀ i<n, (m (i+1)).1^2+(m (i+1)).2^2 ≤ R^2)
    (edge : ∀ i<n, ∃ t : ℝ, m (i+1)=m i+(t*cos (θ i),t*sin (θ i)))
    (avoid : ∀ i≤n, lineValue (m i) z (θ i)≠0) :
    (∑ i ∈ Finset.range n, if z ∈ pivotMap (m (i+1)) ''
      sectorDomain (m (i+1)) R (θ i) (θ (i+1)) then 1 else 0) % 2 = 1 := by
  classical
  let f := fun i => lineValue (m i) z (θ i)
  let σ := fun i => decide (0<f i)
  have seamval : f n= -f 0 := by simp [f,seam,close,lineValue,across,sin_add_pi,cos_add_pi]; ring
  have hσ : σ 0 ≠ σ n := by
    dsimp [σ]; rw [seamval]; have h := avoid 0 (Nat.zero_le n)
    change f 0 ≠ 0 at h
    rcases lt_or_gt_of_ne h with h|h <;> simp [h,not_lt_of_ge h.le]
  have term (i) (hi : i ∈ Finset.range n) :
      (if z ∈ pivotMap (m (i+1)) '' sectorDomain (m (i+1)) R (θ i) (θ (i+1)) then 1 else 0) =
      (if σ i=σ (i+1) then (0:ℕ) else 1) := by
    have h := Finset.mem_range.mp hi
    obtain ⟨t,ht⟩ := edge i h
    have he : lineValue (m (i+1)) z (θ i)=f i := by rw [ht]; exact value_edge _ _ _ _
    have hs : z ∈ pivotMap (m (i+1)) '' sectorDomain (m (i+1)) R (θ i) (θ (i+1)) ↔ f i*f (i+1)<0 := by
      rw [sector_iff_sign _ _ _ _ _ (hlen i h).1 (hlen i h).2 (hR i h) hz,he]
    have h₁ : f i ≠ 0 := avoid i h.le
    have h₂ : f (i+1) ≠ 0 := avoid (i+1) h
    simp only [hs,σ,decide_eq_decide,mul_neg_iff]
    rcases lt_or_gt_of_ne h₁ with a|a <;> rcases lt_or_gt_of_ne h₂ with b|b <;>
      simp [a,b,not_lt_of_ge a.le,not_lt_of_ge b.le]
  rw [Finset.sum_congr rfl term,parity_flips,if_neg hσ]

end HalvingMidpoints

namespace HalvingMidpoints
open Real Set MeasureTheory
open scoped BigOperators Classical

theorem ray_component_unbounded (M : Set V) (z v : V) (hv : v≠0)
    (h : ∀ t : ℝ, 0 ≤ t → z+t • v ∉ M) :
    ¬Bornology.IsBounded (connectedComponentIn Mᶜ z) := by
  let ray := (fun t : ℝ => z+t • v) '' Ici (0:ℝ)
  have conn : IsPreconnected ray := isPreconnected_Ici.image _ (by fun_prop)
  have pt : z ∈ ray := ⟨0,Set.mem_Ici.mpr le_rfl,by simp⟩
  have sub : ray ⊆ Mᶜ := by rintro _ ⟨t,ht,rfl⟩; exact h t ht
  intro hb
  obtain ⟨C,hC⟩ := (Metric.isBounded_iff_subset_closedBall z).mp (hb.subset (conn.subset_connectedComponentIn pt sub))
  let t := (abs C+1)/‖v‖
  have nv := norm_pos_iff.mpr hv
  have ht : 0 ≤ t := div_nonneg (by positivity) nv.le
  have hd := hC (show z+t • v ∈ ray from ⟨t,ht,rfl⟩)
  change dist (z+t • v) z ≤ C at hd
  rw [dist_eq_norm,add_sub_cancel_left,norm_smul,Real.norm_of_nonneg ht] at hd
  have ht' : t*‖v‖=abs C+1 := div_mul_cancel₀ _ nv.ne'
  linarith [ht',le_abs_self C]

/-- A polygon represented by increasing tangent-line directions over a half
turn. Vertices index both the envelope edges and the changes of direction. -/
structure TurningChain where
  n : ℕ
  m : ℕ → V
  θ : ℕ → ℝ
  close : m n=m 0
  seam : θ n=θ 0+π
  mono : ∀ i j, i≤j → j≤n → θ i≤θ j
  edge : ∀ i<n,∃ t : ℝ,m (i+1)=m i+(t*cos (θ i),t*sin (θ i))

namespace TurningChain

def trace (P : TurningChain) : Set V :=
  {z | ∃ j<P.n, z ∈ segment ℝ (P.m j) (P.m (j+1))}

theorem width (P : TurningChain) (i) (h : i<P.n) :
    P.θ i ≤ P.θ (i+1) ∧ P.θ (i+1)-P.θ i ≤ π := by
  refine ⟨P.mono i (i+1) (Nat.le_succ _) h,?_⟩
  linarith [P.mono 0 i (Nat.zero_le _) h.le,P.mono (i+1) P.n h le_rfl,P.seam]

private theorem values (P : TurningChain) (z : V) (i) (hi : i<P.n) :
    lineValue (P.m (i+1)) z (P.θ i)=lineValue (P.m i) z (P.θ i) := by
  obtain ⟨s,hs⟩ := P.edge i hi
  rw [hs]; dsimp [lineValue,across]; ring

private theorem trace_line (P : TurningChain) {z : V} (hz : z ∈ P.trace) :
    ∃ j<P.n,lineValue (P.m j) z (P.θ j)=0 := by
  obtain ⟨j,hj,hs⟩ := hz
  obtain ⟨t,he⟩ := P.edge j hj
  obtain ⟨a,b,_,_,hadd,rfl⟩ := hs
  refine ⟨j,hj,?_⟩
  rw [he]
  dsimp [lineValue,across]
  linear_combination (-(P.m j).1*sin (P.θ j)+(P.m j).2*cos (P.θ j))*hadd

noncomputable def sectors (P : TurningChain) (R : ℝ) (i : ℕ) :=
  pivotMap (P.m (i+1)) '' sectorDomain (P.m (i+1)) R (P.θ i) (P.θ (i+1))

noncomputable def count (P : TurningChain) (R : ℝ) (z : V) : ℕ :=
  ((Finset.range P.n).filter (fun i => z ∈ P.sectors R i)).card

theorem count_odd (P : TurningChain) (R : ℝ) (z : V) (hz : z.1^2+z.2^2≤R^2)
    (hR : ∀ i<P.n, (P.m (i+1)).1^2+(P.m (i+1)).2^2 ≤ R^2)
    (avoid : ∀ i≤P.n, lineValue (P.m i) z (P.θ i)≠0) :
    P.count R z % 2 = 1 := by
  have hh := odd_sector_count _ _ _ _ z hz P.seam P.close P.width hR P.edge avoid
  simp only [Finset.sum_boole,Nat.cast_id] at hh
  convert hh using 2
  apply congrArg Finset.card
  ext i
  simp only [Finset.mem_filter,sectors]
  exact Finset.mem_filter

/-- If no sign switches occur between two edge indices, strict signs at the
ends coincide. This lemma allows zero-length turns between tangent directions. -/
private theorem same_sign (f : ℕ → ℝ) (a b : ℕ) (hab : a≤b)
    (avoid : ∀ j≤b, f j≠0)
    (same : ∀ j, a≤j → j<b → ¬f j*f (j+1)<0) :
    (0<f a ↔ 0<f b) := by
  induction b,hab using Nat.le_induction with
  | base => rfl
  | succ b hab ih =>
    have h₁ := avoid b (Nat.le_succ _)
    have h₂ := avoid (b+1) le_rfl
    have h := same b hab (Nat.lt_succ_self _)
    have lower := ih (fun j hj => avoid j (hj.trans (Nat.le_succ _)))
      (fun j aj jb => same j aj (jb.trans (Nat.lt_succ_self _)))
    apply lower.trans
    rcases lt_or_gt_of_ne h₁ with s|s <;> rcases lt_or_gt_of_ne h₂ with t|t <;>
      first | exact (h (mul_neg_of_neg_of_pos s t)).elim | exact (h (mul_neg_of_pos_of_neg s t)).elim | simp [s,t,not_lt_of_ge s.le,not_lt_of_ge t.le]

private theorem sign_transfer (a b c : ℝ) (hab : 0<a ↔ 0<b) (hbc : 0<b*c) :
    0 ≤ a*c := by
  rcases mul_pos_iff.mp hbc with ⟨hb,hc⟩|⟨hb,hc⟩
  · exact (mul_pos (hab.mpr hb) hc).le
  · have hna : ¬0<a := fun h => hb.not_gt (hab.mp h)
    exact mul_nonneg_of_nonpos_of_nonpos (le_of_not_gt hna) hc.le

/-- If just one rotating-vertex sector contains z, a ray from that vertex
through z avoids every full polygon edge line from z onwards. -/
theorem unique_escape_certificate (P : TurningChain) (R : ℝ) (z : V) (hz : z.1^2+z.2^2≤R^2)
    (hR : ∀ i<P.n, (P.m (i+1)).1^2+(P.m (i+1)).2^2 ≤ R^2)
    (avoid : ∀ i≤P.n,lineValue (P.m i) z (P.θ i)≠0) (one : P.count R z=1) :
    ∃ k<P.n,∃ φ r : ℝ, r≠0 ∧ φ∈Ioo (P.θ k) (P.θ (k+1)) ∧
      z-P.m (k+1)=(r*cos φ,r*sin φ) ∧
      (∀ j<P.n,0 ≤ lineValue (P.m j) z (P.θ j)*across (z-P.m (k+1)) (P.θ j)) ∧
      ∀ j<P.n,∀ t : ℝ,0≤t → lineValue (P.m j) (z+t • (z-P.m (k+1))) (P.θ j) ≠ 0 := by
  obtain ⟨k,hk⟩ := Finset.card_eq_one.mp one
  have key (i : ℕ) : i<P.n ∧ z ∈ P.sectors R i ↔ i=k := by
    have hmem := Finset.ext_iff.mp hk i
    simpa only [Finset.mem_filter,Finset.mem_range,Finset.mem_singleton] using hmem
  obtain ⟨hkN,hsec⟩ := (key k).mpr rfl
  obtain ⟨⟨r,φ⟩,⟨hr,hφ,_⟩,he⟩ := hsec
  change P.θ k < φ ∧ φ < P.θ (k+1) at hφ
  let f := fun i => lineValue (P.m i) z (P.θ i)
  let v := z-P.m (k+1)
  have vec : v = (r*cos φ,r*sin φ) := by
    change z-P.m (k+1)=_
    rw [← he]; exact add_sub_cancel_left _ _
  have transv (i : ℕ) : across v (P.θ i) = r*sin (φ-P.θ i) := by rw [vec,sin_sub]; dsimp [across]; ring
  have fbeg : f k=r*sin (φ-P.θ k) := by
    change lineValue (P.m k) z (P.θ k)=_
    rw [← P.values z k hkN]; exact transv k
  have fend : f (k+1)=r*sin (φ-P.θ (k+1)) := transv (k+1)
  have gap := (P.width k hkN).2
  have sin₁ := sin_pos_of_pos_of_lt_pi (by linarith [hφ.1] : 0<φ-P.θ k) (by linarith [hφ.2] : φ-P.θ k<π)
  have sin₂ := sin_pos_of_pos_of_lt_pi (by linarith [hφ.2] : 0<P.θ (k+1)-φ) (by linarith [hφ.1] : P.θ (k+1)-φ<π)
  have pos₁ : 0<f k*r := by rw [fbeg]; linarith only [mul_pos (sq_pos_of_ne_zero hr) sin₁]
  have pos₂ : 0<f (k+1)*(-r) := by
    rw [fend,show φ-P.θ (k+1)= -(P.θ (k+1)-φ) by ring,sin_neg]
    linarith only [mul_pos (sq_pos_of_ne_zero hr) sin₂]
  have noflip (i) (hi : i<P.n) (hneq : i≠k) : ¬f i*f (i+1)<0 := by
    intro neg
    apply hneq
    refine (key i).mp ⟨hi,?_⟩
    apply (sector_iff_sign _ _ R _ _ (P.width i hi).1 (P.width i hi).2 (hR i hi) hz).mpr
    rwa [P.values z i hi]
  have coherent (j : ℕ) (hj : j<P.n) : 0 ≤ f j * across v (P.θ j) := by
    rw [transv]
    by_cases hjk : j≤k
    · have same := same_sign f j k hjk (fun i hi => avoid i (hi.trans hkN.le))
        (fun i _ hi => noflip i (hi.trans hkN) hi.ne)
      have hrj := sign_transfer _ _ _ same pos₁
      have hθ := P.mono j k hjk hkN.le
      have htop := P.mono (k+1) P.n hkN le_rfl
      have hbot := P.mono 0 j (Nat.zero_le j) hj.le
      have ps : 0 ≤ sin (φ-P.θ j) := sin_nonneg_of_nonneg_of_le_pi (by linarith [hφ.1])
        (by linarith [P.seam,hφ.2])
      simpa [mul_assoc] using mul_nonneg hrj ps
    · have hkj : k+1≤j := by omega
      have same := same_sign f (k+1) j hkj (fun i hi => avoid i (hi.trans hj.le))
        (fun i hki hi => noflip i (hi.trans hj) (by omega))
      have hrj := sign_transfer _ _ _ same.symm pos₂
      have hθ := P.mono (k+1) j hkj hj.le
      have htop := P.mono j P.n hj.le le_rfl
      have hbot := P.mono 0 k (Nat.zero_le k) hkN.le
      have ps : 0 ≤ sin (P.θ j-φ) := sin_nonneg_of_nonneg_of_le_pi (by linarith [hφ.2])
        (by linarith [P.seam,hφ.1])
      rw [show φ-P.θ j= -(P.θ j-φ) by ring,sin_neg]
      linarith only [mul_nonneg hrj ps]
  refine ⟨k,hkN,φ,r,hr,hφ,vec,coherent,?_⟩
  intro j hj t ht hz
  have step : lineValue (P.m j) (z+t • v) (P.θ j)=f j + t*across v (P.θ j) := by
    dsimp [f,lineValue,across]; ring
  rw [step] at hz
  have sq := sq_pos_of_ne_zero (avoid j hj.le)
  change 0 < (f j)^2 at sq
  have heq : (f j)^2+t*(f j*across v (P.θ j))=0 := by linear_combination (f j)*hz
  linarith only [heq,sq,mul_nonneg ht (coherent j hj)]

/-- If just one rotating-vertex sector contains z, a ray from that vertex
through z avoids every full polygon edge line from z onwards. -/
theorem unique_unbounded (P : TurningChain) (R : ℝ) (z : V) (hz : z.1^2+z.2^2≤R^2)
    (hR : ∀ i<P.n, (P.m (i+1)).1^2+(P.m (i+1)).2^2 ≤ R^2)
    (avoid : ∀ i≤P.n,lineValue (P.m i) z (P.θ i)≠0) (one : P.count R z=1) :
    ¬Bornology.IsBounded (connectedComponentIn P.traceᶜ z) := by
  obtain ⟨k,hk,φ,r,hr,_,vec,_,lines⟩ := P.unique_escape_certificate R z hz hR avoid one
  have vn : z-P.m (k+1)≠0 := by
    intro eq
    have fst := congrArg Prod.fst (vec.symm.trans eq)
    have snd := congrArg Prod.snd (vec.symm.trans eq)
    dsimp only [Prod.fst_zero,Prod.snd_zero] at fst snd
    have co := (mul_eq_zero.mp fst).resolve_left hr
    have si := (mul_eq_zero.mp snd).resolve_left hr
    simpa [co,si] using sin_sq_add_cos_sq φ
  apply ray_component_unbounded _ _ _ vn
  intro t ht hit
  obtain ⟨j,hj,hz⟩ := P.trace_line hit
  exact lines j hj t ht hz

end TurningChain
end HalvingMidpoints

namespace HalvingMidpoints
open Real MeasureTheory Set Filter
open scoped BigOperators Classical

def planeDisk (R : ℝ) : Set V := {z | z.1^2+z.2^2≤R^2}

theorem planeDisk_measurable (R : ℝ) : MeasurableSet (planeDisk R) :=
  measurableSet_le (by fun_prop) measurable_const

theorem line_ae_avoid (m : V) (θ : ℝ) : ∀ᵐ z ∂volume, lineValue m z θ ≠ 0 := by
  have hc : Continuous (fun z => lineValue m z θ) := by unfold lineValue across; fun_prop
  rw [Measure.volume_eq_prod ℝ ℝ,Measure.ae_prod_iff_ae_ae (isOpen_ne_fun hc continuous_const).measurableSet]
  by_cases c : cos θ=0
  · have s : sin θ≠0 := by intro hh; simpa [c,hh] using sin_sq_add_cos_sq θ
    filter_upwards [volume.ae_ne m.1] with x hx
    exact Eventually.of_forall (fun y => by dsimp [lineValue,across]; simp [c,s,sub_ne_zero.mpr hx])
  · apply Eventually.of_forall
    intro x
    filter_upwards [volume.ae_ne (m.2+(x-m.1)*sin θ/cos θ)] with y hy
    intro he
    apply hy
    change -((x-m.1)*sin θ)+(y-m.2)*cos θ=0 at he
    field_simp [c]
    linarith only [he]

theorem planeDisk_volume (R : ℝ) :
    volume (planeDisk R) = ENNReal.ofReal (π*R^2) := by
  let A := pivotMap 0 '' sectorDomain 0 R 0 π
  have base : (0:V).1^2 + (0:V).2^2 ≤ R^2 := by simpa using sq_nonneg R
  have same : A =ᵐ[volume] planeDisk R := by
    filter_upwards [line_ae_avoid (0:V) 0] with z hz
    apply propext
    change (z ∈ A ↔ z.1^2+z.2^2≤R^2)
    constructor
    · rintro ⟨⟨r,θ⟩,⟨_,_,hs⟩,rfl⟩
      exact (disk_slice 0 θ r R base).mpr hs
    · intro inside
      apply (sector_iff_sign 0 z R 0 π pi_pos.le (by simp) base inside).mpr
      have h : z.2 ≠ 0 := by simpa [lineValue,across] using hz
      simp [lineValue,across,h]
  rw [← measure_congr same]
  dsimp [A]; rw [disk_sector_area _ _ _ _ pi_pos.le (by simp) base]
  simp [productAt,along,across,mul_comm]

namespace TurningChain

theorem sector_measurable (P : TurningChain) (R : ℝ) (i) (hi : i<P.n) : MeasurableSet (P.sectors R i) := by
  let m := P.m (i+1)
  let a := P.θ i
  let b := P.θ (i+1)
  have hl : Continuous (fun s => -along m s-sqrt (R^2-(across m s)^2)) := by dsimp [along,across]; fun_prop
  have hu : Continuous (fun s => -along m s+sqrt (R^2-(across m s)^2)) := by dsimp [along,across]; fun_prop
  have hD := measurable_window hl hu a b
  apply measurable_image_of_fderivWithin hD (f':=fderivPolarCoordSymm)
    (fun q _ => ((hasFDerivAt_polarCoord_symm q).const_add m).hasFDerivWithinAt)
  apply (signed_polar_inj m (P.width i hi).2).mono
  intro q h
  exact ⟨h.1,h.2.1⟩

private theorem integral_count (P : TurningChain) (R : ℝ) :
    (∫⁻ z, (P.count R z : ENNReal)) = ∑ i ∈ Finset.range P.n, volume (P.sectors R i) := by
  have rep (z : V) : (P.count R z : ENNReal) =
      ∑ i ∈ Finset.range P.n, (P.sectors R i).indicator (fun _ => (1:ENNReal)) z := by
    simp only [Set.indicator_apply,Finset.sum_boole,count]
  simp_rw [rep]
  rw [lintegral_finsetSum _ (fun i hi => measurable_const.indicator (P.sector_measurable R i (Finset.mem_range.mp hi)))]
  exact Finset.sum_congr rfl (fun i hi => lintegral_indicator_fun_one (P.sector_measurable R i (Finset.mem_range.mp hi)))

/-- Signed area bounds any measurable selection of points in at least three sectors. -/
theorem triple_incidence_area (P : TurningChain) (R : ℝ) (S : Set V) (hS : MeasurableSet S)
    (inside : S ⊆ planeDisk R) (three : ∀ᵐ z ∂volume, z ∈ S → 3 ≤ P.count R z)
    (hR : ∀ i<P.n,(P.m (i+1)).1^2+(P.m (i+1)).2^2≤R^2) :
    2*(volume S).toReal ≤ -(∑ i ∈ Finset.range P.n,wedge (P.m i) (P.m (i+1))) := by
  have avoid : ∀ᵐ z ∂volume, ∀ i : ℕ,lineValue (P.m i) z (P.θ i) ≠ 0 :=
    ae_all_iff.mpr (fun i => line_ae_avoid _ _)
  have point : ∀ᵐ z ∂volume, (planeDisk R).indicator (fun _ => (1:ENNReal)) z+
      2*S.indicator (fun _ => (1:ENNReal)) z ≤ (P.count R z : ENNReal) := by
    filter_upwards [avoid,three] with z hz th
    by_cases hd : z ∈ planeDisk R
    · have ac := P.count_odd R z hd hR (fun i _ => hz i)
      rw [indicator_of_mem hd]
      by_cases hs : z ∈ S
      · have hh : 3 ≤ P.count R z := th hs
        rw [indicator_of_mem hs,mul_one]
        norm_num
        exact_mod_cast hh
      · have hh : 1 ≤ P.count R z := by omega
        simpa [hs] using (show (1:ENNReal) ≤ (P.count R z:ENNReal) by exact_mod_cast hh)
    · have hs : z ∉ S := fun h => hd (inside h)
      simp [hd,hs]
  have measureBound := lintegral_mono_ae point
  rw [lintegral_add_left (measurable_const.indicator (planeDisk_measurable R)),
    lintegral_indicator_fun_one (planeDisk_measurable R),lintegral_const_mul _ (measurable_const.indicator hS),
    lintegral_indicator_fun_one hS,integral_count,planeDisk_volume] at measureBound
  have secfinite (i) (hi : i ∈ Finset.range P.n) : volume (P.sectors R i) ≠ ⊤ := by
    have h := Finset.mem_range.mp hi
    rw [sectors,disk_sector_area _ _ _ _ (P.width i h).1 (P.width i h).2 (hR i h)]
    exact ENNReal.ofReal_ne_top
  have sumfinite := ENNReal.sum_ne_top.mpr secfinite
  have leftfin := ne_top_of_le_ne_top sumfinite measureBound
  have realBound := ENNReal.toReal_mono sumfinite measureBound
  have finS : volume S ≠ ⊤ := ne_top_of_le_ne_top (by rw [planeDisk_volume]; exact ENNReal.ofReal_ne_top) (measure_mono inside)
  rw [ENNReal.toReal_add ENNReal.ofReal_ne_top (by finiteness),ENNReal.toReal_ofReal (mul_nonneg pi_pos.le (sq_nonneg R)),
    ENNReal.toReal_mul,ENNReal.toReal_ofNat,ENNReal.toReal_sum secfinite] at realBound
  have total := total_sector_area P.m P.θ P.n R P.seam P.close P.width hR P.edge
  change (∑ i ∈ Finset.range P.n, (volume (P.sectors R i)).toReal) = _ at total
  linarith only [realBound,total]

/-- The signed polygonal bound controls every measurable part of the filled
trace in the disk. Bounded complementary components may be selected together. -/
theorem bounded_regions_area (P : TurningChain) (R : ℝ) (S : Set V) (hS : MeasurableSet S)
    (inside : S ⊆ planeDisk R) (bounded : ∀ z∈S,Bornology.IsBounded (connectedComponentIn P.traceᶜ z))
    (hR : ∀ i<P.n,(P.m (i+1)).1^2+(P.m (i+1)).2^2≤R^2) :
    2*(volume S).toReal ≤ -(∑ i ∈ Finset.range P.n,wedge (P.m i) (P.m (i+1))) := by
  apply P.triple_incidence_area R S hS inside _ hR
  have avoid : ∀ᵐ z ∂volume, ∀ i : ℕ, lineValue (P.m i) z (P.θ i) ≠ 0 :=
    ae_all_iff.mpr (fun i => line_ae_avoid _ _)
  filter_upwards [avoid] with z hz
  intro hs
  have odd := P.count_odd R z (inside hs) hR (fun i _ => hz i)
  have ne : P.count R z ≠ 1 := fun he =>
    P.unique_unbounded R z (inside hs) hR (fun i _ => hz i) he (bounded z hs)
  omega

end TurningChain
end HalvingMidpoints

namespace HalvingMidpoints
open Set ContinuousMap
open scoped Topology ContinuousMap Classical

def unitCell : Set V := Icc (-1:ℝ) 1 ×ˢ Icc (0:ℝ) 1
def threeSides : Set V := unitCell ∩ {q | q.1 = -1 ∨ q.1=1 ∨ q.2=1}

noncomputable def exitDenom (q : V) := max (1/2 : ℝ) (max (abs q.1) ((q.2+1)/2))
noncomputable def cellExit (q : V) : V := (q.1 / exitDenom q,(q.2+1)/exitDenom q-1)

private theorem denom_positive (q : V) : 0 < exitDenom q :=
  lt_of_lt_of_le (by norm_num) (le_max_left _ _)

theorem cellExit_continuous : Continuous cellExit := by
  have hd : Continuous exitDenom := by unfold exitDenom; fun_prop
  unfold cellExit
  exact (continuous_fst.div hd (fun q => (denom_positive q).ne')).prodMk
    (((continuous_snd.add continuous_const).div hd (fun q => (denom_positive q).ne')).sub continuous_const)

private theorem denom_on_cell {q : V} (hq : q ∈ unitCell) :
    exitDenom q = max (abs q.1) ((q.2+1)/2) := by
  exact max_eq_right ((by linarith [hq.2.1] : (1/2:ℝ) ≤ (q.2+1)/2).trans (le_max_right _ _))

theorem cellExit_maps : MapsTo cellExit unitCell threeSides := by
  intro q hq
  let d := exitDenom q
  have hd : 0<d := denom_positive q
  have he : d=max (abs q.1) ((q.2+1)/2) := denom_on_cell hq
  have hdx : abs q.1 ≤ d := he.symm ▸ le_max_left _ _
  have hdy : (q.2+1)/2 ≤ d := he.symm ▸ le_max_right _ _
  have hmax : d ≤ 1 := by rw [he,max_le_iff]; exact ⟨abs_le.mpr hq.1,by linarith [hq.2.2]⟩
  change ((-1 ≤ q.1/d ∧ q.1/d ≤ 1) ∧ (0 ≤ (q.2+1)/d-1 ∧ (q.2+1)/d-1 ≤ 1)) ∧
    (q.1/d= -1 ∨ q.1/d=1 ∨ (q.2+1)/d-1=1)
  constructor
  · refine ⟨⟨(le_div_iff₀ hd).mpr (by linarith [(abs_le.mp hdx).1]),
      (div_le_iff₀ hd).mpr (by linarith [(abs_le.mp hdx).2])⟩,?_,?_⟩
    · have hh : 1 ≤ (q.2+1)/d := (le_div_iff₀ hd).mpr (by linarith [hq.2.1])
      linarith
    · have hh : (q.2+1)/d ≤ 2 := (div_le_iff₀ hd).mpr (by linarith)
      linarith
  · rcases le_total ((q.2+1)/2) (abs q.1) with h|h
    · rw [max_eq_left h] at he
      rcases le_total (0:ℝ) q.1 with hq'|hq'
      · exact Or.inr (Or.inl ((div_eq_iff hd.ne').mpr (by rw [he,abs_of_nonneg hq']; ring)))
      · exact Or.inl ((div_eq_iff hd.ne').mpr (by rw [he,abs_of_nonpos hq']; ring))
    · rw [max_eq_right h] at he
      have hh : (q.2+1)/d=2 := (div_eq_iff hd.ne').mpr (by linarith)
      exact Or.inr (Or.inr (by linarith))

theorem cellExit_fixes {q : V} (hq : q ∈ threeSides) : cellExit q=q := by
  have he := denom_on_cell hq.1
  have hd : exitDenom q ≤ 1 := by rw [he,max_le_iff]; exact ⟨abs_le.mpr hq.1.1,by linarith [hq.1.2.2]⟩
  have ha : 1 ≤ exitDenom q := by
    rw [he]
    rcases hq.2 with hh|hh|hh
    · simp [hh]
    · simp [hh]
    · rw [hh]; norm_num
  ext <;> simp [cellExit,le_antisymm hd ha]

/-- Removing the interior of a closed cell and one free face preserves
contractibility. Keep all other edges, including those of previously removed
cells. The ambient closed set may contain an arbitrary finite grid complex. -/
theorem free_face_contractible {X : Type*} [TopologicalSpace X]
    (C Q T : Set X) (hC : IsClosed C) (hQ : IsClosed Q) (hT : T ⊆ Q) (overlap : C ∩ Q ⊆ T)
    (r : X → X) (hr : ContinuousOn r Q) (maps : MapsTo r Q T) (fixes : EqOn r id T)
    [ContractibleSpace (C ∪ Q : Set X)] : ContractibleSpace (C ∪ T : Set X) := by
  classical
  let F : X → X := fun x => if x ∈ Q then r x else x
  have fC : EqOn F id C := by
    intro x hx; by_cases hq : x ∈ Q
    · simp [F,hq,fixes (overlap ⟨hx,hq⟩)]
    · simp [F,hq]
  have fQ : EqOn F r Q := by intro x hx; simp [F,hx]
  have cont : ContinuousOn F (C ∪ Q) :=
    (continuousOn_id.congr fC).union_of_isClosed (hr.congr fQ) hC hQ
  have into : MapsTo F (C ∪ Q) (C ∪ T) := by
    rintro x (hc|hq)
    · exact Or.inl ((fC hc).symm ▸ hc)
    · rw [fQ hq]; exact Or.inr (maps hq)
  let small := (C ∪ T : Set X)
  let big := (C ∪ Q : Set X)
  let g : C(big,small) := ⟨fun x => ⟨F x,into x.2⟩,cont.domRestrict.subtype_mk _⟩
  let inc : C(small,big) := ⟨Set.inclusion (union_subset_union_right C hT),continuous_inclusion _⟩
  have inv : g.comp inc = ContinuousMap.id small := by
    ext x
    change F x.val = x.val
    rcases x.2 with hc|ht
    · exact fC hc
    · exact (fQ (hT ht)).trans (fixes ht)
  apply (contractible_iff_id_nullhomotopic small).mpr
  rw [← inv]
  exact ((id_nullhomotopic big).comp_right g).comp_left inc

end HalvingMidpoints

namespace HalvingMidpoints.SquareGrid
open Set

abbrev Index := ℤ × ℤ

/-- Closed and open grid squares in coordinates measured in units of h. -/
def cell (h : ℝ) (i : Index) : Set V :=
  {p | (i.1:ℝ) ≤ p.1/h ∧ p.1/h ≤ i.1+1 ∧ (i.2:ℝ) ≤ p.2/h ∧ p.2/h ≤ i.2+1}

def core (h : ℝ) (i : Index) : Set V :=
  {p | (i.1:ℝ) < p.1/h ∧ p.1/h < i.1+1 ∧ (i.2:ℝ) < p.2/h ∧ p.2/h < i.2+1}

inductive Side | down | up | left | right deriving DecidableEq

def next (d : Side) (i : Index) : Index :=
  match d with
  | .down => (i.1,i.2-1)
  | .up => (i.1,i.2+1)
  | .left => (i.1-1,i.2)
  | .right => (i.1+1,i.2)

private noncomputable def chart (h : ℝ) (hh : h≠0) (i : Index) : V ≃ₜ V where
  toFun p := (p.1/h-i.1,p.2/h-i.2)
  invFun p := ((p.1+i.1)*h,(p.2+i.2)*h)
  left_inv p := by ext <;> dsimp <;> field_simp <;> ring
  right_inv p := by ext <;> dsimp <;> field_simp <;> ring
  continuous_toFun := by fun_prop
  continuous_invFun := by fun_prop

private def orient (d : Side) : V ≃ₜ V :=
  match d with
  | .down => Homeomorph.refl _
  | .up => { toFun := fun p => (p.1,1-p.2),invFun := fun p => (p.1,1-p.2),
             left_inv := by intro p; ext <;> simp, right_inv := by intro p; ext <;> simp,
             continuous_toFun := by fun_prop,continuous_invFun := by fun_prop }
  | .left => Homeomorph.prodComm _ _
  | .right => { toFun := fun p => (p.2,1-p.1),invFun := fun p => (1-p.2,p.1),
                left_inv := by intro p; ext <;> simp,right_inv := by intro p; ext <;> simp,
                continuous_toFun := by fun_prop,continuous_invFun := by fun_prop }

private noncomputable def stretch : V ≃ₜ V where
  toFun p := (2*p.1-1,p.2)
  invFun p := ((p.1+1)/2,p.2)
  left_inv p := by ext <;> dsimp <;> ring
  right_inv p := by ext <;> dsimp <;> ring
  continuous_toFun := by fun_prop
  continuous_invFun := by fun_prop

private noncomputable def faceChart (h : ℝ) (hh : h≠0) (i : Index) (d : Side) : V ≃ₜ V :=
  ((chart h hh i).trans (orient d)).trans stretch

private def opening : Set V := Ioo (-1:ℝ) 1 ×ˢ Ioo (-1:ℝ) 1
private def below : Set V := Ioo (-1:ℝ) 1 ×ˢ Ioo (-1:ℝ) 0

private def facePoint (i : Index) (d : Side) (p : V) : V :=
  let x := p.1-i.1
  let y := p.2-i.2
  match d with
  | .down => (2*x-1,y)
  | .up => (2*x-1,1-y)
  | .left => (2*y-1,x)
  | .right => (2*y-1,1-x)

private theorem face_eq (h : ℝ) (hh : h≠0) (i : Index) (d : Side) (x : V) :
    faceChart h hh i d x=facePoint i d (x.1/h,x.2/h) := by cases d <;> rfl

private theorem chart_cell (h : ℝ) (hh : h≠0) (i : Index) (d : Side) (x : V) :
    faceChart h hh i d x ∈ unitCell ↔ x∈cell h i := by
  rw [face_eq]; cases d <;> simp only [unitCell,mem_prod,mem_Icc,facePoint,cell,mem_setOf_eq]
  all_goals
    constructor
    · rintro ⟨⟨a,b⟩,c,d⟩; exact ⟨by linarith,by linarith,by linarith,by linarith⟩
    · rintro ⟨a,b,c,d⟩; exact ⟨⟨by linarith,by linarith⟩,by linarith,by linarith⟩

private theorem chart_core (h : ℝ) (hh : h≠0) (i : Index) (d : Side) (x : V) :
    x∈core h i → faceChart h hh i d x∈opening := by
  rw [face_eq]; cases d <;> simp only [core,opening,mem_prod,mem_Ioo,facePoint,mem_setOf_eq]
  all_goals rintro ⟨a,b,c,d⟩; exact ⟨⟨by linarith,by linarith⟩,by linarith,by linarith⟩

private theorem chart_below (h : ℝ) (hh : h≠0) (i : Index) (d : Side) (x : V) :
    faceChart h hh i d x∈below → x∈core h (next d i) := by
  rw [face_eq]; cases d <;> simp only [core,below,mem_prod,mem_Ioo,facePoint,mem_setOf_eq,next,Int.cast_sub,Int.cast_one,Int.cast_add]
  all_goals rintro ⟨⟨a,b⟩,c,d⟩; exact ⟨by linarith,by linarith,by linarith,by linarith⟩

theorem closed_cell (h : ℝ) (i : Index) : IsClosed (cell h i) := by
  exact (isClosed_le continuous_const (continuous_fst.div_const _)).inter
    ((isClosed_le (continuous_fst.div_const _) continuous_const).inter
    ((isClosed_le continuous_const (continuous_snd.div_const _)).inter
      (isClosed_le (continuous_snd.div_const _) continuous_const)))

theorem closure_core (h : ℝ) (hh : h≠0) (i : Index) : closure (core h i)=cell h i := by
  let e := chart h hh i
  have a : core h i=e ⁻¹' (Ioo (0:ℝ) 1 ×ˢ Ioo (0:ℝ) 1) := by
    ext x; change (_ < _ ∧ _ < _ ∧ _ < _ ∧ _ < _) ↔ ((0 < x.1/h-i.1 ∧ x.1/h-i.1 < 1) ∧ (0 < x.2/h-i.2 ∧ x.2/h-i.2 < 1))
    constructor
    · rintro ⟨a,b,c,d⟩; exact ⟨⟨by linarith,by linarith⟩,by linarith,by linarith⟩
    · rintro ⟨⟨a,b⟩,c,d⟩; exact ⟨by linarith,by linarith,by linarith,by linarith⟩
  rw [a,←e.preimage_closure,closure_prod_eq,closure_Ioo (by norm_num : (0:ℝ)≠1)]
  ext x; change ((0 ≤ x.1/h-i.1 ∧ x.1/h-i.1 ≤ 1) ∧ (0 ≤ x.2/h-i.2 ∧ x.2/h-i.2 ≤ 1)) ↔ _ ≤ _ ∧ _ ≤ _ ∧ _ ≤ _ ∧ _ ≤ _
  constructor
  · rintro ⟨⟨a,b⟩,c,d⟩; exact ⟨by linarith,by linarith,by linarith,by linarith⟩
  · rintro ⟨a,b,c,d⟩; exact ⟨⟨by linarith,by linarith⟩,by linarith,by linarith⟩

theorem core_cell_index {h : ℝ} {i j : Index} {x : V} (a : x∈core h i) (b : x∈cell h j) : i=j := by
  obtain ⟨ax,bx,ay,by'⟩ := a
  obtain ⟨cx,dx,cy,dy⟩ := b
  have uniq {u v : ℤ} {t : ℝ} (l : (u:ℝ)<t) (r : t<u+1) (l' : (v:ℝ)≤t) (r' : t≤v+1) : u=v := by
    have lo : (u:ℝ)<((v+1:ℤ):ℝ) := by push_cast; linarith
    have hi : (v:ℝ)<((u+1:ℤ):ℝ) := by push_cast; linarith
    exact le_antisymm (Int.le_of_lt_add_one (by exact_mod_cast lo)) (Int.le_of_lt_add_one (by exact_mod_cast hi))
  exact Prod.ext (uniq ax bx cx dx) (uniq ay by' cy dy)

theorem core_sub_cell {h : ℝ} {i : Index} : core h i ⊆ cell h i :=
  fun _ ⟨a,b,c,d⟩ => ⟨a.le,b.le,c.le,d.le⟩


private theorem sides_iff {x : V} : x∈threeSides ↔ x∈unitCell ∧ x∉opening := by
  change ((-1≤x.1 ∧ x.1≤1) ∧ 0≤x.2 ∧ x.2≤1) ∧ (x.1= -1 ∨ x.1=1 ∨ x.2=1) ↔
    ((-1≤x.1 ∧ x.1≤1) ∧ 0≤x.2 ∧ x.2≤1) ∧ ¬((-1<x.1 ∧ x.1<1) ∧ -1<x.2 ∧ x.2<1)
  constructor
  · rintro ⟨mem,eq|eq|eq⟩ <;> exact ⟨mem,by rintro ⟨⟨a,b⟩,c,d⟩; linarith⟩
  · rintro ⟨mem,no⟩; refine ⟨mem,?_⟩
    by_contra! all
    exact no ⟨⟨lt_of_le_of_ne mem.1.1 all.1.symm,lt_of_le_of_ne mem.1.2 all.2.1⟩,
      by linarith only [mem.2.1],lt_of_le_of_ne mem.2.2 all.2.2⟩

/-- The open rectangle across a free face removes precisely the interior of
the current cell and its free side from the current space. The unused
neighbor's interior is the only part of the rectangle beyond this cell. -/
theorem free_opening (h : ℝ) (hh : h≠0) (i : Index) (d : Side) :
    ∃ U : Set V,IsOpen U ∧ core h i ⊆ U ∧ U ⊆ cell h i ∪ core h (next d i) ∧
      (∀ j : Index,j≠i → j≠next d i → Disjoint (cell h j) U) ∧
      ∀ S : Set V,IsClosed S → ContractibleSpace S → cell h i ⊆ S →
        Disjoint S (core h (next d i)) → ContractibleSpace (S \ U : Set V) := by
  let e := faceChart h hh i d
  let U := e ⁻¹' opening
  let Q := cell h i
  let T := e ⁻¹' threeSides
  have ou : IsOpen U := (isOpen_Ioo.prod isOpen_Ioo).preimage e.continuous
  have qt (x : V) : x∈T ↔ x∈Q ∧ x∉U := sides_iff.trans (and_congr_left' (chart_cell h hh i d x))
  have loc : U ⊆ Q ∪ core h (next d i) := by
    intro x hx
    by_cases pos : 0≤(e x).2
    · apply Or.inl; apply (chart_cell h hh i d x).mp
      exact ⟨⟨hx.1.1.le,hx.1.2.le⟩,pos,hx.2.2.le⟩
    · exact Or.inr (chart_below h hh i d x ⟨hx.1,hx.2.1,lt_of_not_ge pos⟩)
  refine ⟨U,ou,fun x hx => chart_core h hh i d x hx,loc,?_,?_⟩
  · intro j ji jn
    rw [Set.disjoint_left,←closure_core h hh j]
    exact closure_minimal (fun x hx hu => (loc hu).elim (fun q => ji (core_cell_index hx q))
      (fun n => jn (core_cell_index hx (core_sub_cell n)))) ou.isClosed_compl
  · intro S closed contr qs dis
    let C := S \ U
    have big : C ∪ Q = S := by
      apply Subset.antisymm (union_subset (fun _ hx => hx.1) qs)
      intro x hs
      by_cases xu : x∈U
      · exact Or.inr ((loc xu).resolve_right (Set.disjoint_left.mp dis hs))
      · exact Or.inl ⟨hs,xu⟩
    have overlap : C ∩ Q ⊆ T := fun x hx => (qt x).mpr ⟨hx.2,hx.1.2⟩
    have small : T ⊆ C := fun x hx => ⟨qs ((qt x).mp hx).1,((qt x).mp hx).2⟩
    letI : ContractibleSpace (C∪Q : Set V) := big ▸ contr
    have ret := free_face_contractible C Q T (closed.sdiff ou) (closed_cell h i)
      (fun x hx => ((qt x).mp hx).1) overlap (fun x => e.symm (cellExit (e x)))
      (e.symm.continuous.comp (cellExit_continuous.comp e.continuous)).continuousOn
      (fun x hx => by change e (e.symm _)∈threeSides; rw [e.apply_symm_apply]; exact cellExit_maps ((chart_cell h hh i d x).mpr hx))
      (fun x hx => by change e.symm (cellExit (e x))=x; rw [cellExit_fixes (show e x∈threeSides from hx),e.symm_apply_apply])
    rwa [union_eq_left.mpr small] at ret

end HalvingMidpoints.SquareGrid

namespace HalvingMidpoints.SquareGrid
open Set MeasureTheory

/-- A surviving square adjacent to an empty square must meet the protected
set at the end of the removals. -/
def Saturated (h : ℝ) (M : Set V) (A : Finset Index) : Prop :=
  ∀ i∈A,Disjoint (cell h i) M → ∀ d : Side,next d i∈A

structure State (h : ℝ) (M B : Set V) (A : Finset Index) (S : Set V) : Prop where
  closedSpace : IsClosed S
  contractible : ContractibleSpace S
  protectedSubset : M⊆S
  boxed : S⊆B
  full : ∀ i∈A,cell h i⊆S
  empty : ∀ i∉A,Disjoint S (core h i)

/-- Remove one exterior-facing square at a time. Each removal is a retraction
of a contractible closed space. The decreasing number of surviving squares
gives a saturated finite complex. -/
theorem saturate (h : ℝ) (hh : h≠0) (M B : Set V) (A : Finset Index) (S : Set V)
    (st : State h M B A S) : ∃ A' : Finset Index,∃ S' : Set V,
      State h M B A' S' ∧ Saturated h M A' := by
  classical
  by_cases done : Saturated h M A
  · exact ⟨A,S,st,done⟩
  · unfold Saturated at done
    push Not at done
    obtain ⟨i,live,free,d,out⟩ := done
    obtain ⟨U,ou,coreIn,locality,other,shrink⟩ := free_opening h hh i d
    have nd := st.empty _ out
    have reduced : State h M B (A.erase i) (S \ U) := by
      refine ⟨st.closedSpace.sdiff ou,shrink S st.closedSpace st.contractible (st.full _ live) nd,
        ?_,fun _ hx => st.boxed hx.1,?_,?_⟩
      · intro x hx
        exact ⟨st.protectedSubset hx,fun hu => (locality hu).elim
          (fun hc => Set.disjoint_left.mp free hc hx)
          (fun hn => Set.disjoint_left.mp nd (st.protectedSubset hx) hn)⟩
      · intro j hj x hx
        obtain ⟨ji,ja⟩ := Finset.mem_erase.mp hj
        have jn : j≠next d i := fun eq => out (eq ▸ ja)
        exact ⟨st.full j ja hx,Set.disjoint_left.mp (other j ji jn) hx⟩
      · intro j hj
        by_cases ji : j=i
        · subst j
          exact Set.disjoint_left.mpr (fun x hx hc => hx.2 (coreIn hc))
        · exact (st.empty j (fun hj' => hj (Finset.mem_erase.mpr ⟨ji,hj'⟩))).mono_left sdiff_subset
    exact saturate h hh M B (A.erase i) _ reduced
termination_by A.card
decreasing_by exact Finset.card_erase_lt_of_mem live

def box (R : ℝ) : Set V := Icc (-R) R ×ˢ Icc (-R) R

noncomputable def window (n : ℕ) : Finset Index :=
  (Finset.Ico (-(n:ℤ)) (n:ℤ)) ×ˢ (Finset.Ico (-(n:ℤ)) (n:ℤ))

theorem window_mem {n : ℕ} {i : Index} : i∈window n ↔
    (-(n:ℤ) ≤ i.1 ∧ i.1 < n) ∧ (-(n:ℤ) ≤ i.2 ∧ i.2 < n) := by simp [window]

theorem start_box (R : ℝ) (rp : 0<R) (n : ℕ) (np : 0<n) (M : Set V) (sub : M⊆box R) :
    State (R/n) M (box R) (window n) (box R) := by
  let h := R/(n:ℝ)
  have nn : (0:ℝ)<n := by exact_mod_cast np
  have pos : 0<h := div_pos rp nn
  have size : (n:ℝ)*h=R := by dsimp [h]; field_simp
  have cv : Convex ℝ (box R) := (convex_Icc ..).prod (convex_Icc ..)
  have ne : (box R).Nonempty := ⟨(0,0),⟨⟨by linarith,rp.le⟩,by linarith,rp.le⟩⟩
  refine ⟨isClosed_Icc.prod isClosed_Icc,cv.contractibleSpace ne,sub,Subset.rfl,?_,?_⟩
  · intro i hi x hx
    obtain ⟨⟨a,b⟩,c,d⟩ := window_mem.mp hi
    obtain ⟨xl,xr,yl,yr⟩ := hx
    have bounds (j : ℤ) (u : ℝ) (jl : -(n:ℤ) ≤ j) (jr : j<(n:ℤ)) (lo : (j:ℝ)≤u/h) (up : u/h≤j+1) :
        u∈Icc (-R) R := by
      have low : -(n:ℝ)≤j := by exact_mod_cast jl
      have high : (j:ℝ)+1≤n := by exact_mod_cast (show j+1≤(n:ℤ) by omega)
      have b₁ := (le_div_iff₀ pos).mp (low.trans lo)
      have b₂ := (div_le_iff₀ pos).mp (up.trans high)
      rw [neg_mul,size] at b₁; rw [size] at b₂; exact ⟨b₁,b₂⟩
    exact ⟨bounds _ _ a b xl xr,bounds _ _ c d yl yr⟩
  · intro i hi
    apply Set.disjoint_left.mpr
    rintro x ⟨bx,by'⟩ ⟨xl,xr,yl,yr⟩
    apply hi; apply window_mem.mpr
    have bounds (j : ℤ) (u : ℝ) (hu : u∈Icc (-R) R) (lo : (j:ℝ)<u/h) (up : u/h<j+1) :
        -(n:ℤ) ≤ j ∧ j<(n:ℤ) := by
      have lh : -(n:ℝ)≤u/h := (le_div_iff₀ pos).mpr (by rw [neg_mul,size]; exact hu.1)
      have rh : u/h≤n := (div_le_iff₀ pos).mpr (by rw [size]; exact hu.2)
      have jl : -(n:ℤ)<j+1 := by exact_mod_cast lh.trans_lt up
      exact ⟨by omega,by exact_mod_cast lo.trans_le rh⟩
    exact ⟨bounds _ _ bx xl xr,bounds _ _ by' yl yr⟩

end HalvingMidpoints.SquareGrid

namespace HalvingMidpoints.SquareGrid
open Set

def solid (h : ℝ) (A : Finset Index) : Set V := ⋃ i∈(A : Set Index), cell h i

theorem mem_solid {h : ℝ} {A : Finset Index} {x : V} :
    x∈solid h A ↔ ∃ i∈A,x∈cell h i := by simp [solid]

theorem closed_solid (h : ℝ) (A : Finset Index) : IsClosed (solid h A) :=
  A.finite_toSet.isClosed_biUnion (fun i _ => closed_cell h i)

def Near (i j : Index) : Prop :=
  (i.1-1 ≤ j.1 ∧ j.1 ≤ i.1+1) ∧ (i.2-1 ≤ j.2 ∧ j.2 ≤ i.2+1)

theorem near_dist {h : ℝ} (pos : 0<h) {i j : Index} {z q : V}
    (iz : z∈cell h i) (jq : q∈cell h j) (near : Near i j) : dist z q ≤ 2*h := by
  obtain ⟨zl,zr,zb,zt⟩ := iz
  obtain ⟨ql,qr,qb,qt⟩ := jq
  have coord {u v : ℝ} {a b : ℤ} (ul : (a:ℝ) ≤ u/h) (ur : u/h ≤ a+1)
      (vl : (b:ℝ) ≤ v/h) (vr : v/h ≤ b+1) (g : a-1 ≤ b ∧ b ≤ a+1) :
      dist u v ≤ 2*h := by
    have gl : (a:ℝ)-1 ≤ b := by exact_mod_cast g.1
    have gr : (b:ℝ) ≤ a+1 := by exact_mod_cast g.2
    have s : (u-v)/h ≤ 2 := by rw [sub_div]; linarith
    have t : (v-u)/h ≤ 2 := by rw [sub_div]; linarith
    rw [Real.dist_eq,abs_le]
    exact ⟨by linarith only [(div_le_iff₀ pos).mp t],(div_le_iff₀ pos).mp s⟩
  exact max_le (coord zl zr ql qr near.1) (coord zb zt qb qt near.2)

private theorem activated {h : ℝ} {M : Set V} {A : Finset Index} (sat : Saturated h M A)
    {i : Index} (live : i∈A) (free : ∀ j,Near i j → Disjoint (cell h j) M) :
    ∀ j,Near i j → j∈A := by
  rintro ⟨a,b⟩ ⟨⟨al,ar⟩,bl,br⟩
  change i.1-1 ≤ a at al
  change a ≤ i.1+1 at ar
  change i.2-1 ≤ b at bl
  change b ≤ i.2+1 at br
  have fi := free i (by unfold Near; omega)
  have mid : (a,i.2)∈A := by
    rcases (show a=i.1-1 ∨ a=i.1 ∨ a=i.1+1 by omega) with eq|eq|eq
    · simpa only [eq,next] using sat i live fi .left
    · simpa only [eq,Prod.mk.eta] using live
    · simpa only [eq,next] using sat i live fi .right
  have fm := free (a,i.2) (by exact ⟨⟨al,ar⟩,by dsimp; omega,by dsimp; omega⟩)
  rcases (show b=i.2-1 ∨ b=i.2 ∨ b=i.2+1 by omega) with eq|eq|eq
  · simpa only [eq,next] using sat (a,i.2) mid fm .down
  · simpa only [eq] using mid
  · simpa only [eq,next] using sat (a,i.2) mid fm .up

noncomputable def gridIndex (h : ℝ) (x : V) : Index := (⌊x.1/h⌋,⌊x.2/h⌋)

theorem index_cell (h : ℝ) (x : V) : x∈cell h (gridIndex h x) :=
  ⟨Int.floor_le _,(Int.lt_floor_add_one _).le,Int.floor_le _,(Int.lt_floor_add_one _).le⟩

private theorem index_near {h : ℝ} (pos : 0<h) {i : Index} {z x : V}
    (iz : z∈cell h i) (small : dist x z < h) : Near i (gridIndex h x) := by
  obtain ⟨a,b,c,d⟩ := iz
  change max (dist x.1 z.1) (dist x.2 z.2)<h at small
  obtain ⟨s,t⟩ := max_lt_iff.mp small
  have co {u v : ℝ} {k : ℤ} (lo : (k:ℝ)≤v/h) (hi : v/h≤k+1) (uv : dist u v < h) :
      k-1 ≤ ⌊u/h⌋ ∧ ⌊u/h⌋ ≤ k+1 := by
    rw [Real.dist_eq,abs_lt] at uv
    have diff : -1 < (u-v)/h ∧ (u-v)/h < 1 := by
      constructor
      · apply (lt_div_iff₀ pos).mpr; linarith only [uv.1]
      · apply (div_lt_iff₀ pos).mpr; linarith only [uv.2]
    rw [sub_div] at diff
    constructor
    · apply Int.le_floor.mpr; push_cast; linarith
    · have ub : ⌊u/h⌋ < k+2 := by
        apply Int.floor_lt.mpr; push_cast; linarith
      omega
  exact ⟨co a b s,co c d t⟩

theorem frontier_close {h : ℝ} (pos : 0<h) {M : Set V} {A : Finset Index}
    (sat : Saturated h M A) {z : V} (fr : z∈frontier (solid h A)) :
    ∃ p∈M,dist z p ≤ 2*h := by
  obtain ⟨i,live,iz⟩ := mem_solid.mp ((closed_solid h A).frontier_subset fr)
  by_contra! far
  have free (j : Index) (near : Near i j) : Disjoint (cell h j) M :=
    Set.disjoint_left.mpr (fun q jq qm => (far q qm).not_ge (near_dist pos iz jq near))
  have inside : Metric.ball z h ⊆ solid h A := by
    intro x hx
    exact mem_solid.mpr ⟨_,activated sat live free _ (index_near pos iz hx),index_cell h x⟩
  exact fr.2 (mem_interior_iff_mem_nhds.mpr (Filter.mem_of_superset (Metric.ball_mem_nhds z pos) inside))

end HalvingMidpoints.SquareGrid

namespace HalvingMidpoints
open OMA.S_mo_453030 MeasureTheory Set Filter
open scoped Topology

/-- The Hausdorff length of a connected arc dominates the distance between
any two of its points. No smoothness is required. -/
theorem chord_le_arc_length {A : Set E} (conn : IsPreconnected A)
    {x y : E} (hx : x ∈ A) (hy : y ∈ A) : edist x y ≤ μH[1] A := by
  let f := dist x
  have lip : LipschitzWith 1 f := LipschitzWith.dist_right x
  have c := conn.image f lip.continuous.continuousOn
  have h0 : (0:ℝ) ∈ f '' A := ⟨x,hx,dist_self x⟩
  have hd : dist x y ∈ f '' A := ⟨y,hy,rfl⟩
  have lower : μH[1] (Icc 0 (dist x y)) ≤ μH[1] (f '' A) := measure_mono (c.Icc_subset h0 hd)
  rw [hausdorffMeasure_real,Real.volume_Icc,sub_zero,← edist_dist] at lower
  exact lower.trans (by simpa using lip.hausdorffMeasure_image_le (d:=1) (by norm_num) A)

theorem hausdorff_interval_upper (f : ℝ → E) (L : NNReal) {l r : ℝ}
    (lip : LipschitzOnWith L f (Icc l r)) :
    μH[1] (f '' Icc l r) ≤ ENNReal.ofReal (L*(r-l)) := by
  have h := lip.hausdorffMeasure_image_le (d:=1) (by norm_num)
  simpa only [ENNReal.rpow_one,hausdorffMeasure_real,Real.volume_Icc,
    ENNReal.ofReal_mul L.coe_nonneg,ENNReal.ofReal_coe_nnreal] using h

/-- A Lipschitz parametrization that covers exactly its available Hausdorff
length budget has constant arclength speed on every subinterval. This also
works for closed curves cut at a seam, or curves initially given only as
pointwise limits of polygonal arclength parametrizations. -/
theorem arclength_on_subinterval (f : ℝ → E) (L : NNReal)
    (lip : LipschitzOnWith L f (Icc 0 1)) (saturated : (L:ENNReal) ≤ μH[1] (f '' Icc 0 1))
    {a b : ℝ} (ha : 0≤a) (hab : a≤b) (hb : b≤1) :
    μH[1] (f '' Icc a b) = ENNReal.ofReal (L*(b-a)) := by
  let len := fun l r : ℝ => μH[1] (f '' Icc l r)
  have cap {l r : ℝ} (hl : 0≤l) (hr : r≤1) :
      len l r ≤ ENNReal.ofReal (L*(r-l)) :=
    hausdorff_interval_upper f L (lip.mono (Icc_subset_Icc hl hr))
  have finite {l r : ℝ} (hl : 0≤l) (hr : r≤1) : len l r ≠ ⊤ :=
    ne_top_of_le_ne_top ENNReal.ofReal_ne_top (cap hl hr)
  have union : f '' Icc 0 1 ⊆ (f '' Icc 0 a ∪ f '' Icc a b) ∪ f '' Icc b 1 := by
    rintro z ⟨t,ht,rfl⟩
    by_cases h : t≤a
    · exact Or.inl (Or.inl ⟨t,⟨ht.1,h⟩,rfl⟩)
    by_cases j : t≤b
    · exact Or.inl (Or.inr ⟨t,⟨le_of_not_ge h,j⟩,rfl⟩)
    · exact Or.inr ⟨t,⟨le_of_not_ge j,ht.2⟩,rfl⟩
  have total : (L:ENNReal) ≤ len 0 a+len a b+len b 1 := by
    refine saturated.trans ((measure_mono union).trans ?_)
    exact (measure_union_le _ _).trans (add_le_add_left (measure_union_le _ _) _)
  have fa := finite (l:=0) (r:=a) le_rfl (hab.trans hb)
  have fb := finite ha hb
  have fc := finite (r:=1) (ha.trans hab) le_rfl
  have tr := ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨ENNReal.add_ne_top.mpr ⟨fa,fb⟩,fc⟩) total
  rw [ENNReal.toReal_add (ENNReal.add_ne_top.mpr ⟨fa,fb⟩) fc,ENNReal.toReal_add fa fb,ENNReal.coe_toReal] at tr
  have first := ENNReal.toReal_le_of_le_ofReal (mul_nonneg L.coe_nonneg (sub_nonneg.mpr ha))
    (cap (l:=0) (r:=a) le_rfl (hab.trans hb))
  have last := ENNReal.toReal_le_of_le_ofReal (mul_nonneg L.coe_nonneg (sub_nonneg.mpr hb))
    (cap (l:=b) (r:=1) (ha.trans hab) le_rfl)
  refine le_antisymm (cap ha hb) ?_
  change ENNReal.ofReal (L*(b-a)) ≤ len a b
  rw [← ENNReal.ofReal_toReal fb]
  apply ENNReal.ofReal_le_ofReal
  linarith only [tr,first,last]

end HalvingMidpoints

namespace HalvingMidpoints
open OMA.S_mo_453030 MeasureTheory Set

theorem wrapped_arc_length (f : ℝ → E) (L : NNReal) (lip : LipschitzOnWith L f (Icc 0 1))
    (sat : (L:ENNReal) ≤ μH[1] (f '' Icc 0 1)) {a b : ℝ} (ha : 0≤a) (hab : a≤b) (hb : b≤1) :
    μH[1] (f '' Icc 0 a ∪ f '' Icc b 1) = ENNReal.ofReal (L*(1-(b-a))) := by
  let U := f '' Icc 0 a ∪ f '' Icc b 1
  have middle := arclength_on_subinterval f L lip sat ha hab hb
  have start := arclength_on_subinterval f L lip sat (a:=0) le_rfl ha (hab.trans hb)
  have finish := arclength_on_subinterval f L lip sat (b:=1) (ha.trans hab) hb le_rfl
  have upper : μH[1] U ≤ ENNReal.ofReal (L*(1-(b-a))) := by
    apply (measure_union_le _ _).trans
    rw [start,finish,← ENNReal.ofReal_add (by positivity) (mul_nonneg L.coe_nonneg (sub_nonneg.mpr hb))]
    exact ENNReal.ofReal_le_ofReal (by nlinarith)
  have cover : f '' Icc 0 1 ⊆ U ∪ f '' Icc a b := by
    rintro _ ⟨t,ht,rfl⟩
    by_cases h : t≤a
    · exact Or.inl (Or.inl ⟨t,⟨ht.1,h⟩,rfl⟩)
    by_cases j : t≤b
    · exact Or.inr ⟨t,⟨le_of_not_ge h,j⟩,rfl⟩
    · exact Or.inl (Or.inr ⟨t,⟨le_of_not_ge j,ht.2⟩,rfl⟩)
  have tot := sat.trans ((measure_mono cover).trans (measure_union_le _ _))
  rw [middle] at tot
  have fu : μH[1] U ≠ ⊤ := ne_top_of_le_ne_top ENNReal.ofReal_ne_top upper
  have tr := ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨fu,ENNReal.ofReal_ne_top⟩) tot
  rw [ENNReal.toReal_add fu ENNReal.ofReal_ne_top,ENNReal.toReal_ofReal (mul_nonneg L.coe_nonneg (sub_nonneg.mpr hab)),ENNReal.coe_toReal] at tr
  refine le_antisymm upper ?_
  change _ ≤ μH[1] U
  rw [← ENNReal.ofReal_toReal fu]
  apply ENNReal.ofReal_le_ofReal
  linarith only [tr]

/-- Once the two closed half-plane sections are identified with the two
boundary arcs, a bisecting chord is equivalent to a half-period separation,
with zero or unit as possible parameter endpoints. -/
theorem bisects_iff_half_period (K : Set E) (f : ℝ → E) (L : NNReal) (pos : 0<L)
    (lip : LipschitzOnWith L f (Icc 0 1)) (sat : (L:ENNReal) ≤ μH[1] (f '' Icc 0 1))
    {a b : ℝ} (ha : 0≤a) (hab : a≤b) (hb : b≤1) (haK : f a ∈ frontier K)
    (hbK : f b ∈ frontier K) (ne : f a ≠ f b)
    (split :
      let U := frontier K ∩ {x | 0≤cross (f a) (f b) x}
      let D := frontier K ∩ {x | cross (f a) (f b) x≤0}
      let A := f '' Icc a b
      let B := f '' Icc 0 a ∪ f '' Icc b 1
      (U=A ∧ D=B) ∨ (U=B ∧ D=A)) :
    Bisects K (f a) (f b) ↔ b-a=1/2 := by
  have mid := arclength_on_subinterval f L lip sat ha hab hb
  have wrap := wrapped_arc_length f L lip sat ha hab hb
  have left : 0≤(L:ℝ)*(b-a) := mul_nonneg L.coe_nonneg (sub_nonneg.mpr hab)
  have right : 0≤(L:ℝ)*(1-(b-a)) := mul_nonneg L.coe_nonneg (by linarith)
  have eq : ENNReal.ofReal (L*(b-a))=ENNReal.ofReal (L*(1-(b-a))) ↔ b-a=1/2 := by
    rw [ENNReal.ofReal_eq_ofReal_iff left right, mul_right_inj' (by exact_mod_cast pos.ne')]
    constructor <;> intro h <;> linarith
  simp only [Bisects,haK,hbK,true_and,and_iff_right ne]
  rcases split with ⟨h,g⟩|⟨h,g⟩
  · rwa [h,g,mid,wrap]
  · rwa [h,g,mid,wrap,eq_comm (a:=ENNReal.ofReal (L*(1-(b-a))))]
end HalvingMidpoints

namespace HalvingMidpoints
open OMA.S_mo_453030 MeasureTheory Set Filter
open scoped BigOperators Topology

/-- The perimeter of a polygon inscribed in order in a simple closed curve
is at most the one-dimensional Hausdorff measure of the curve. The seam can
be repeated and consecutive sample points are allowed to coincide. -/
theorem inscribed_perimeter_le (f : ℝ → E) (ct : ContinuousOn f (Icc 0 1))
    (inj : InjOn f (Ioo 0 1)) (u : ℕ → ℝ) (mono : Monotone u)
    (n : ℕ) (lo : 0 ≤ u 0) (hi : u n ≤ 1) :
    (∑ i ∈ Finset.range n,edist (f (u i)) (f (u (i+1)))) ≤ μH[1] (f '' Icc 0 1) := by
  let A (i : ℕ) := f '' Icc (u i) (u (i+1))
  have dom (i) (h : i<n) : Icc (u i) (u (i+1)) ⊆ Icc 0 1 :=
    Icc_subset_Icc (lo.trans (mono (Nat.zero_le i))) ((mono h).trans hi)
  have edge (i) (h : i<n) : edist (f (u i)) (f (u (i+1))) ≤ μH[1] (A i) := by
    have m := mono (Nat.le_succ i)
    exact chord_le_arc_length (isPreconnected_Icc.image f (ct.mono (dom i h)))
      ⟨_,left_mem_Icc.mpr m,rfl⟩ ⟨_,right_mem_Icc.mpr m,rfl⟩
  have sep {i j : ℕ} (lt : i<j) (jn : j<n) : AEDisjoint μH[1] (A i) (A j) := by
    have null := Measure.nullSingletonClass_hausdorff E (show (0:ℝ)<1 by norm_num)
    apply measure_mono_null (t:={f 0,f 1,f (u (i+1))}) _
      ((((finite_singleton _).insert _).insert _).measure_zero _)
    rintro z ⟨⟨s,hs,rfl⟩,t,ht,eq⟩
    have s01 := dom i (lt.trans jn) hs
    have t01 := dom j jn ht
    by_cases z : f s = f 0 ∨ f s = f 1
    · exact z.elim Or.inl (fun h => Or.inr (Or.inl h))
    push Not at z
    have strict {r : ℝ} (hr : r ∈ Icc 0 1) (h : f r=f s) : r ∈ Ioo 0 1 :=
      ⟨lt_of_le_of_ne hr.1 (fun e => z.1 (h.symm.trans (congrArg f e.symm))),
       lt_of_le_of_ne hr.2 (fun e => z.2 (h.symm.trans (congrArg f e)))⟩
    have ts := inj (strict t01 eq) (strict s01 rfl) eq
    have sb : s=u (i+1) := le_antisymm hs.2 ((mono lt).trans (ts ▸ ht.1))
    exact Or.inr (Or.inr (congrArg f sb))
  apply (Finset.sum_le_sum (fun i hi => edge i (Finset.mem_range.mp hi))).trans
  rw [← measure_biUnion_finset₀]
  · apply measure_mono
    refine iUnion₂_subset fun i hi => image_mono (dom i (Finset.mem_range.mp hi))
  · intro i hi j hj ne
    rcases lt_or_gt_of_ne ne with h|h
    · exact sep h (Finset.mem_range.mp hj)
    · exact (sep h (Finset.mem_range.mp hi)).symm
  · intro i hi
    exact ((isCompact_Icc.image_of_continuousOn (ct.mono (dom i (Finset.mem_range.mp hi)))).isClosed.measurableSet).nullMeasurableSet

end HalvingMidpoints

namespace HalvingMidpoints
open OMA.S_mo_453030 MeasureTheory Set Filter
open scoped Topology BigOperators

/-- A pointwise limit of constant-speed inscribed polygon traversals is
automatically a Hausdorff arclength parametrization if it covers the same
boundary. The trick is to compare the chord sums with the original arcs in
one direction, and the Lipschitz image measure of the limit in the other. -/
theorem perimeter_limit_arclength (f g : ℝ → E) (fseq : ℕ → ℝ → E)
    (len : ℕ → NNReal) (L : NNReal) (size : ℕ → ℕ) (u : ℕ → ℕ → ℝ)
    (gcont : ContinuousOn g (Icc 0 1)) (simple : InjOn g (Ioo 0 1))
    (ordered : ∀ n,Monotone (u n)) (lo : ∀ n,0 ≤ u n 0) (hi : ∀ n,u n (size n) ≤ 1)
    (plen : ∀ n,(len n:ENNReal) =
      ∑ i ∈ Finset.range (size n), edist (g (u n i)) (g (u n (i+1))))
    (lips : ∀ n,LipschitzOnWith (len n) (fseq n) (Icc 0 1))
    (lc : Tendsto len atTop (𝓝 L)) (fc : ∀ t ∈ Icc 0 1,Tendsto (fun n => fseq n t) atTop (𝓝 (f t)))
    (cover : g '' Icc 0 1 ⊆ f '' Icc 0 1) :
    LipschitzOnWith L f (Icc 0 1) ∧ μH[1] (f '' Icc 0 1) = (L:ENNReal) ∧
    ∀ a b, 0≤a → a≤b → b≤1 → μH[1] (f '' Icc a b) = ENNReal.ofReal (L*(b-a)) := by
  have lip : LipschitzOnWith L f (Icc 0 1) := by
    apply LipschitzOnWith.of_dist_le_mul
    intro x hx y hy
    exact le_of_tendsto_of_tendsto' ((fc x hx).dist (fc y hy))
      (((NNReal.continuous_coe.tendsto _).comp lc).mul_const (dist x y))
      (fun n => (lips n).dist_le_mul x hx y hy)
  have lb : (L:ENNReal) ≤ μH[1] (f '' Icc 0 1) := by
    apply le_of_tendsto_of_tendsto' ((ENNReal.continuous_coe.tendsto _).comp lc) tendsto_const_nhds
    intro n
    change (len n:ENNReal) ≤ _
    rw [plen n]
    exact (inscribed_perimeter_le g gcont simple _ (ordered n) _ (lo n) (hi n)).trans (measure_mono cover)
  have eq : μH[1] (f '' Icc 0 1) = (L:ENNReal) := le_antisymm
    (by simpa using hausdorff_interval_upper f L lip) lb
  exact ⟨lip,eq,fun _ _ ha hab hb => arclength_on_subinterval f L lip lb ha hab hb⟩

end HalvingMidpoints

namespace HalvingMidpoints
open Set Metric ContinuousMap
open scoped Topology ContinuousMap Pointwise

theorem circle_not_simplyConnected : ¬ SimplyConnectedSpace Circle := by
  intro h
  let e : Circle.exp ⁻¹' {(1 : Circle)} := ⟨0, by simp⟩
  let F := Circle.isAddQuotientCoveringMap_exp.fundamentalGroupEquiv e
  let g : AddSubgroup.zmultiples (2 * Real.pi) := ⟨2 * Real.pi, AddSubgroup.mem_zmultiples _⟩
  have hg : g ≠ 0 := fun hh => (by positivity : (2 * Real.pi : ℝ) ≠ 0) (congrArg Subtype.val hh)
  have hh := congrArg F (Subsingleton.elim (F.symm (MulOpposite.op (Multiplicative.ofAdd g))) (F.symm 1))
  simp only [MulEquiv.apply_symm_apply] at hh
  exact hg (congrArg (fun x => Multiplicative.toAdd (MulOpposite.unop x)) hh)

theorem simplyConnected_retract {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    [PathConnectedSpace X] [SimplyConnectedSpace Y]
    (i : C(X,Y)) (r : C(Y,X)) (left : Function.LeftInverse r i) : SimplyConnectedSpace X := by
  refine simply_connected_iff_paths_homotopic'.mpr ⟨inferInstance, ?_⟩
  intro x y p q
  have h := ((SimplyConnectedSpace.paths_homotopic (p.map i.continuous) (q.map i.continuous)).map r).pathCast
    (left x).symm (left y).symm
  have eq (a : Path x y) :
      (((a.map i.continuous).map r.continuous).cast (left x).symm (left y).symm) = a :=
    Path.ext (funext fun t => left (a t))
  rwa [eq p, eq q] at h

/-- A simply connected set containing the entire unit circle contains the origin,
even if the set has no regularity beyond simple connectedness. -/
theorem circle_forces_zero {S : Set ℂ} (hS : IsSimplyConnected S)
    (sub : sphere (0 : ℂ) 1 ⊆ S) : 0 ∈ S := by
  by_contra missing
  let _ : SimplyConnectedSpace S := hS
  let i : C(Circle,S) := ⟨fun x => ⟨x.val,sub x.property⟩,continuous_subtype_val.subtype_mk _⟩
  have nz (y : S) : (y.val : ℂ) ≠ 0 := fun hh => missing (hh ▸ y.property)
  let proj (y : S) := ‖(y.val : ℂ)‖⁻¹ • y.val
  have mem (y : S) : proj y ∈ Submonoid.unitSphere ℂ := by
    change ‖(y.val : ℂ)‖⁻¹ • y.val ∈ sphere (0:ℂ) 1
    rw [mem_sphere_zero_iff_norm]
    simp [nz y]
  have cp : Continuous proj :=
    (continuous_subtype_val.norm.inv₀ (fun y => norm_ne_zero_iff.mpr (nz y))).smul continuous_subtype_val
  let r : C(S,Circle) := ⟨fun y => ⟨proj y, mem y⟩, cp.subtype_mk mem⟩
  apply circle_not_simplyConnected (simplyConnected_retract i r ?_)
  intro x
  apply Subtype.ext
  change ‖(x.val : ℂ)‖⁻¹ • x.val = x.val
  simp [Circle.norm_coe]

end HalvingMidpoints

namespace HalvingMidpoints
open Set Metric Bornology Filter MeasureTheory
open scoped Pointwise Topology

abbrev EuclidPlane := EuclideanSpace ℝ (Fin 2)

private theorem plane_sphere_forces_zero {S : Set EuclidPlane} (hs : IsSimplyConnected S)
    (sub : sphere 0 1 ⊆ S) : 0 ∈ S := by
  let e := Complex.orthonormalBasisOneI.repr.symm
  have him : e '' sphere 0 1 = sphere 0 1 := by simp
  have hi : IsSimplyConnected (e '' S) := e.toHomeomorph.isSimplyConnected_image.mpr hs
  have hz := circle_forces_zero hi (him ▸ image_mono (f := e) sub)
  rcases hz with ⟨y,hy,ey⟩
  exact (e.injective (ey.trans e.map_zero.symm)) ▸ hy

private theorem convex_center_filled {K S : Set EuclidPlane}
    (hc : Convex ℝ K) (hn : K ∈ 𝓝 0) (hb : IsBounded K)
    (hs : IsSimplyConnected S) (sub : frontier K ⊆ S) : 0 ∈ S := by
  let B : Set EuclidPlane := ball 0 1
  have cn : B ∈ 𝓝 0 := ball_mem_nhds _ one_pos
  have cb : Convex ℝ B := convex_ball _ _
  have bv := NormedSpace.isVonNBounded_of_isBounded ℝ hb
  have bb := NormedSpace.isVonNBounded_of_isBounded ℝ (isBounded_ball : IsBounded B)
  let e := gaugeRescaleHomeomorph K B hc hn bv cb cn bb
  have ez : e 0 = 0 := gaugeRescale_zero _ _
  have he₁ : e '' closure K = closure B := image_gaugeRescaleHomeomorph_closure _ _ _ _ _ _
  have he₂ : e '' interior K = interior B := image_gaugeRescaleHomeomorph_interior _ _ _ _ _ _
  have he : e '' frontier K = sphere 0 1 := by
    rw [← closure_sdiff_interior, image_sdiff e.injective, he₁, he₂, closure_sdiff_interior]
    exact frontier_ball 0 one_ne_zero
  have hz := plane_sphere_forces_zero (e.isSimplyConnected_image.mpr hs)
    (he ▸ image_mono (f := e) sub)
  rcases hz with ⟨y,hy,ey⟩
  exact (e.injective (ey.trans ez.symm)) ▸ hy

/-- A simply connected superset of a bounded convex body's boundary contains the
whole body. The superset can be nonopen and nonmeasurable. -/
theorem body_subset_of_frontier_subset {K S : Set EuclidPlane}
    (hc : Convex ℝ K) (hb : IsBounded K) (hs : IsSimplyConnected S)
    (sub : frontier K ⊆ S) : K ⊆ S := by
  intro z hz
  by_cases hi : z ∈ interior K
  · let e : EuclidPlane ≃ₜ EuclidPlane := Homeomorph.addLeft (-z)
    let T := -z +ᵥ K
    have ct : Convex ℝ T := hc.vadd _
    have ht : T ∈ 𝓝 0 := by
      simpa [T, ← mem_interior_iff_mem_nhds, interior_vadd, mem_vadd_set_iff_neg_vadd_mem] using hi
    have bt : IsBounded T := by
      exact (NormedSpace.isVonNBounded_iff ℝ).mp ((Bornology.isVonNBounded_vadd _).mpr
        (NormedSpace.isVonNBounded_of_isBounded ℝ hb))
    have ht' : e '' K = T := rfl
    have fr : e '' frontier K = frontier T := (e.image_frontier K).trans (congrArg frontier ht')
    have z0 : e z = 0 := neg_add_cancel z
    obtain ⟨y,hy,ey⟩ := convex_center_filled ct ht bt (e.isSimplyConnected_image.mpr hs)
      (fr ▸ image_mono (f := e) sub)
    exact (e.injective (ey.trans z0.symm)) ▸ hy
  · exact sub ((mem_frontier_iff_notMem_interior hz).mpr hi)

/-- The project's infimum formula for enclosed area recovers ordinary area on
the boundary of any closed bounded convex body with nonempty interior. -/
theorem convex_boundary_envelope_volume {K : Set EuclidPlane}
    (hc : Convex ℝ K) (hb : IsBounded K) (cl : IsClosed K) (hne : K.Nonempty) :
    (⨅ (S : Set EuclidPlane) (_ : frontier K ⊆ S) (_ : SimplyConnectedSpace S), volume S) = volume K := by
  apply le_antisymm
  · let _ : ContractibleSpace K := hc.contractibleSpace hne
    exact iInf_le_of_le K <| iInf_le_of_le cl.frontier_subset <| iInf_le _ (inferInstance : SimplyConnectedSpace K)
  · exact le_iInf fun S => le_iInf fun sub => le_iInf fun hs => measure_mono (body_subset_of_frontier_subset hc hb hs sub)

end HalvingMidpoints

namespace HalvingMidpoints
open OMA.S_mo_453030 Set Metric Real

noncomputable def radialDirection (θ : ℝ) : E :=
  Complex.orthonormalBasisOneI.repr (Circle.exp θ : ℂ)

theorem circle_boundary_chart {K : Set E} (h : E ≃ₜ E) (front : h '' frontier K=sphere 0 1) :
    let f := fun t : ℝ => h.symm (radialDirection (2*π*t-π))
    Continuous f ∧ f 0 = f 1 ∧ f '' Icc 0 1 = frontier K ∧ InjOn f (Ioc 0 1) := by
  let e := Complex.orthonormalBasisOneI.repr
  let g (t : ℝ) := 2*π*t-π
  let f := fun t : ℝ => h.symm (e ((Circle.exp (g t) : Circle) : ℂ))
  have gc : Continuous g := by dsimp [g]; fun_prop
  have fc : Continuous f := h.symm.continuous.comp (e.continuous.comp (continuous_subtype_val.comp
    (Circle.exp.continuous.comp gc)))
  have period : Circle.exp (g 0) = Circle.exp (g 1) := by
    simpa [g,show 2*π-π=π by ring,show -π+2*π=π by ring] using (Circle.periodic_exp (-π)).symm
  refine ⟨fc,congrArg (fun z : Circle => h.symm (e (z:ℂ))) period,?_,?_⟩
  · apply Subset.antisymm
    · rintro x ⟨t,_,rfl⟩
      have mem : e ((Circle.exp (g t) : Circle) : ℂ) ∈ sphere (0:E) 1 := by
        rw [mem_sphere_zero_iff_norm,e.norm_map]; exact Circle.norm_coe _
      rw [← front] at mem
      obtain ⟨x,hx,eq⟩ := mem
      change h.symm (e ((Circle.exp (g t):Circle):ℂ)) ∈ frontier K
      rwa [← eq,h.symm_apply_apply]
    · intro x hx
      have he : h x ∈ sphere 0 1 := front ▸ mem_image_of_mem h hx
      let z : Circle := ⟨e.symm (h x),by
        change e.symm (h x) ∈ sphere (0:ℂ) 1
        rw [mem_sphere_zero_iff_norm,e.symm.norm_map]; exact mem_sphere_zero_iff_norm.mp he⟩
      let t := (Complex.arg z + π)/(2*π)
      have denom : 0 < 2*π := by positivity
      refine ⟨t,⟨div_nonneg (by linarith [Complex.neg_pi_lt_arg (z:ℂ)]) denom.le,
        (div_le_iff₀ denom).mpr (by linarith [Complex.arg_le_pi (z:ℂ)])⟩,?_⟩
      have gt : g t = Complex.arg z := by dsimp [g,t]; field_simp; ring
      change h.symm (e ((Circle.exp (g t):Circle):ℂ))=x
      rw [gt,Circle.exp_arg]
      change h.symm (e (e.symm (h x)))=x
      rw [e.apply_symm_apply,h.symm_apply_apply]
  · intro s hs t ht eq
    have iz : Circle.exp (g s) = Circle.exp (g t) :=
      Subtype.ext (e.injective (h.symm.injective eq))
    have ga {j : ℝ} (hj : j ∈ Ioc 0 1) : -π < g j ∧ g j ≤ π := by
      dsimp [g]
      exact ⟨by nlinarith [mul_pos Real.pi_pos hj.1],by nlinarith [mul_nonneg Real.pi_pos.le (sub_nonneg.mpr hj.2)]⟩
    have ph := congrArg (fun z : Circle => Complex.arg (z:ℂ)) iz
    change Complex.arg (Circle.exp (g s):ℂ) = Complex.arg (Circle.exp (g t):ℂ) at ph
    rw [Circle.arg_exp (ga hs).1 (ga hs).2,Circle.arg_exp (ga ht).1 (ga ht).2] at ph
    dsimp [g] at ph
    exact (mul_right_inj' (by positivity : 2*π≠0)).mp (sub_left_inj.mp ph)

/-- A closed convex body as registered has a continuous simple traversal,
with precisely the chosen seam allowed to repeat. This supplies a common
ordering for arbitrary samples of the boundary. -/
theorem exists_simple_boundary_chart (K : Set E) (body : IsConvexBody K) :
    ∃ f : ℝ → E, Continuous f ∧ f 0 = f 1 ∧ f '' Icc 0 1 = frontier K ∧ InjOn f (Ioc 0 1) := by
  obtain ⟨h,_,_,front⟩ := exists_homeomorph_image_interior_closure_frontier_eq_unitBall
    body.1 body.2.2 body.2.1.isBounded
  exact ⟨_,circle_boundary_chart h front⟩

end HalvingMidpoints

namespace HalvingMidpoints
open OMA.S_mo_453030 MeasureTheory Set Metric Real Bornology
open scoped Pointwise Topology

private theorem circle_lip : LipschitzWith 2 (fun t : ℝ => (Circle.exp t : ℂ)) := by
  apply LipschitzWith.of_dist_le_mul
  intro x y
  have bound := Complex.norm_le_abs_re_add_abs_im ((Circle.exp x:ℂ)-(Circle.exp y:ℂ))
  have co := Real.lipschitzWith_cos.dist_le_mul x y
  have si := Real.lipschitzWith_sin.dist_le_mul x y
  simp only [NNReal.coe_one,one_mul,Real.dist_eq] at co si
  rw [dist_eq_norm,Real.dist_eq]
  apply bound.trans
  simp [Circle.coe_exp,Complex.exp_mul_I,← Complex.ofReal_cos,← Complex.ofReal_sin]
  linarith only [co,si]

theorem sphere_finite_length : μH[1] (sphere (0:E) 1) ≠ ⊤ := by
  let e := Complex.orthonormalBasisOneI.repr
  let f := fun t : ℝ => e (Circle.exp t:ℂ)
  have lip : LipschitzWith 2 f := by
    apply LipschitzWith.of_dist_le_mul
    intro x y
    change dist (e (Circle.exp x:ℂ)) (e (Circle.exp y:ℂ)) ≤ _
    rw [e.dist_map]
    exact circle_lip.dist_le_mul x y
  have cover : sphere (0:E) 1 ⊆ f '' Icc (-π) π := by
    intro y hy
    let z : Circle := ⟨e.symm y, by change _ ∈ sphere (0:ℂ) 1
                                    rw [mem_sphere_zero_iff_norm,e.symm.norm_map]
                                    exact mem_sphere_zero_iff_norm.mp hy⟩
    refine ⟨Complex.arg z,⟨(Complex.neg_pi_lt_arg _).le,Complex.arg_le_pi _⟩,?_⟩
    change e (Circle.exp (Complex.arg z):ℂ)=y
    rw [Circle.exp_arg]
    exact e.apply_symm_apply _
  exact ne_top_of_le_ne_top ENNReal.ofReal_ne_top ((measure_mono cover).trans
    (hausdorff_interval_upper f 2 lip.lipschitzOnWith))

noncomputable def radialGauge (K : Set E) (x : E) : E := (gauge K x)⁻¹ • x

theorem gauge_sphere_lipschitz {K : Set E} (hc : Convex ℝ K) (hn : K ∈ 𝓝 0) (hb : IsBounded K) :
    ∃ C : NNReal,LipschitzOnWith C (radialGauge K) (sphere (0:E) 1) := by
  obtain ⟨R,rp,rbound⟩ := hb.subset_closedBall_lt 0 (0:E)
  obtain ⟨c,cg⟩ := hc.lipschitz_gauge hn
  have low {x : E} (hx : x ∈ sphere (0:E) 1) : 1/R ≤ gauge K x := by
    simpa only [mem_sphere_zero_iff_norm.mp hx] using
      (le_gauge_of_subset_closedBall (x:=x) (absorbent_nhds_zero hn) rp.le rbound)
  have gp {x : E} (hx : x ∈ sphere (0:E) 1) : 0 < gauge K x := (one_div_pos.mpr rp).trans_le (low hx)
  have ui {x : E} (hx : x ∈ sphere (0:E) 1) : (gauge K x)⁻¹ ≤ R := by
    rw [inv_le_comm₀ (gp hx) rp]
    simpa [one_div] using low hx
  let C : NNReal := ⟨R+c*R*R,by positivity⟩
  refine ⟨C,LipschitzOnWith.of_dist_le_mul (fun x hx y hy => ?_)⟩
  have gt : dist (gauge K x)⁻¹ (gauge K y)⁻¹ ≤ (c*dist x y)*R*R := by
    rw [dist_inv_inv₀ (gp hx).ne' (gp hy).ne',Real.norm_eq_abs,Real.norm_eq_abs,
      abs_of_pos (gp hx),abs_of_pos (gp hy),div_eq_mul_inv,mul_inv,← mul_assoc]
    gcongr <;> first | exact cg.dist_le_mul x y | exact ui hx | exact ui hy | exact inv_nonneg.mpr (gp hx).le | exact inv_nonneg.mpr (gp hy).le
  have h := dist_triangle ((gauge K x)⁻¹ • x) ((gauge K x)⁻¹ • y) ((gauge K y)⁻¹ • y)
  change dist ((gauge K x)⁻¹ • x) ((gauge K y)⁻¹ • y) ≤ (R+↑c*R*R)*dist x y
  apply h.trans
  have h1 : dist ((gauge K x)⁻¹ • x) ((gauge K x)⁻¹ • y) = (gauge K x)⁻¹ * dist x y := by
    simp only [dist_eq_norm,← smul_sub,norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr (gp hx))]
  have h2 : dist ((gauge K x)⁻¹ • y) ((gauge K y)⁻¹ • y) = dist (gauge K x)⁻¹ (gauge K y)⁻¹ := by
    simp only [dist_eq_norm,← sub_smul,norm_smul,mem_sphere_zero_iff_norm.mp hy,mul_one]
  rw [h1,h2]
  nlinarith only [gt,mul_le_mul_of_nonneg_right (ui hx) (dist_nonneg (x:=x) (y:=y))]

private theorem centered_frontier_finite {K : Set E} (hc : Convex ℝ K) (hn : K ∈ 𝓝 0)
    (hb : IsBounded K) : μH[1] (frontier K) ≠ ⊤ := by
  obtain ⟨C,lip⟩ := gauge_sphere_lipschitz hc hn hb
  have cover : frontier K ⊆ radialGauge K '' sphere 0 1 := by
    intro x hx
    have eq := (gauge_eq_one_iff_mem_frontier hc hn).mpr hx
    have nz : x ≠ 0 := by intro he; simp [he] at eq
    let y := ‖x‖⁻¹ • x
    refine ⟨y,?_,?_⟩
    · rw [mem_sphere_zero_iff_norm]; simp [y,norm_smul,nz]
    · change (gauge K (‖x‖⁻¹ • x))⁻¹ • (‖x‖⁻¹ • x)=x
      rw [gauge_smul_of_nonneg (inv_nonneg.mpr (norm_nonneg _)), eq]
      simp [smul_smul,nz]
  have bound := (measure_mono cover).trans (lip.hausdorffMeasure_image_le (d:=1) (by norm_num))
  rw [ENNReal.rpow_one] at bound
  exact ne_top_of_le_ne_top (ENNReal.mul_ne_top ENNReal.coe_ne_top sphere_finite_length) bound

/-- Every registered body has strictly positive, finite Hausdorff perimeter. -/
theorem convex_body_perimeter (K : Set E) (body : IsConvexBody K) :
    0 < μH[1] (frontier K) ∧ μH[1] (frontier K) ≠ ⊤ := by
  constructor
  · obtain ⟨g,gc,_,image,inj⟩ := exists_simple_boundary_chart K body
    have d : g (1/2) ≠ g 1 := by
      intro eq
      have := inj (show (1/2:ℝ) ∈ Ioc 0 1 by constructor <;> norm_num)
        (show (1:ℝ) ∈ Ioc 0 1 by constructor <;> norm_num) eq
      norm_num at this
    rw [← image]
    exact (edist_pos.mpr d).trans_le (chord_le_arc_length (isPreconnected_Icc.image g gc.continuousOn)
      ⟨_,by constructor <;> norm_num,rfl⟩ ⟨_,by constructor <;> norm_num,rfl⟩)
  · obtain ⟨z,hz⟩ := body.2.2
    let e : E ≃ᵢ E := IsometryEquiv.addLeft (-z)
    let T := -z +ᵥ K
    have sub : e '' K=T := rfl
    have fr := (e.toHomeomorph.image_frontier K).trans (congrArg frontier sub)
    have ht : T ∈ 𝓝 0 := by
      simpa [T, ← mem_interior_iff_mem_nhds, interior_vadd, mem_vadd_set_iff_neg_vadd_mem] using hz
    have hb : IsBounded T := (body.2.1.image e.continuous).isBounded
    have hn := centered_frontier_finite (body.1.vadd (-z)) ht hb
    rw [← fr] at hn
    exact (e.hausdorffMeasure_image 1 (frontier K)) ▸ hn

end HalvingMidpoints

namespace HalvingMidpoints
open OMA.S_mo_453030 Set MeasureTheory Filter
open scoped Topology BigOperators

theorem chart_variation_le (f : ℝ → E) (fc : ContinuousOn f (Icc 0 1)) (inj : InjOn f (Ioo 0 1)) :
    eVariationOn f (Icc 0 1) ≤ μH[1] (f '' Icc 0 1) := by
  apply iSup_le
  rintro ⟨n,⟨u,ordered,mem⟩⟩
  simpa only [edist_comm (f (u (_+1))) (f (u _))] using
    inscribed_perimeter_le f fc inj u ordered n (mem 0).1 (mem n).2

private theorem clock_continuous {f : ℝ → E} {S : Set ℝ} (fc : ContinuousOn f S)
    (bv : BoundedVariationOn f S) {a : ℝ} (ha : a ∈ S) : ContinuousOn (variationOnFromTo f S a) S := by
  intro x hx
  let A := fun y => (eVariationOn f (S ∩ Icc x y)).toReal
  let B := fun y => (eVariationOn f (S ∩ Icc y x)).toReal
  have ac : Tendsto A (𝓝[S] x) (𝓝 0) := by
    simpa [A,Function.comp_def] using (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp
      (bv.tendsto_eVariationOn_Icc_zero_right x ((fc x hx).mono inter_subset_left))
  have bc : Tendsto B (𝓝[S] x) (𝓝 0) := by
    simpa [B,Function.comp_def] using (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp
      (bv.tendsto_eVariationOn_Icc_zero_left ((fc x hx).mono inter_subset_left))
  have h : Tendsto (fun y => variationOnFromTo f S a x + (A y-B y)) (𝓝[S] x)
      (𝓝 (variationOnFromTo f S a x)) := by
    simpa using (ac.sub bc).const_add (variationOnFromTo f S a x)
  apply h.congr'
  filter_upwards [self_mem_nhdsWithin] with y hy
  rw [←variationOnFromTo.add bv.locallyBoundedVariationOn ha hx hy]
  congr 1
  rcases lt_trichotomy x y with xy|rfl|yx
  · simp [A,B,variationOnFromTo.eq_of_le _ _ xy.le,Icc_eq_empty_of_lt xy]
  · simp [A,B,variationOnFromTo.self]
  · simp [A,B,variationOnFromTo.eq_of_ge _ _ yx.le,Icc_eq_empty_of_lt yx]

/-- For a simple closed rectifiable chart its variation from time zero is a
continuous, strictly increasing clock. Chord distances are bounded by increments
even when the two endpoints happen to coincide at the seam. -/
theorem chart_variation_clock (f : ℝ → E) (fc : ContinuousOn f (Icc 0 1))
    (inj : InjOn f (Ioc 0 1)) (fin : μH[1] (f '' Icc 0 1) ≠ ⊤) :
    let V := variationOnFromTo f (Icc 0 1) 0
    ContinuousOn V (Icc 0 1) ∧ StrictMonoOn V (Icc 0 1) ∧ V 0=0 ∧
      ENNReal.ofReal (V 1) ≤ μH[1] (f '' Icc 0 1) ∧
      ∀ a ∈ Icc 0 1, ∀ b ∈ Icc 0 1, a≤b → dist (f a) (f b) ≤ V b-V a := by
  let S : Set ℝ := Icc 0 1
  let V := variationOnFromTo f S 0
  have cap := chart_variation_le f fc (inj.mono Ioo_subset_Ioc_self)
  have bv : BoundedVariationOn f S := ne_top_of_le_ne_top fin cap
  have lv := bv.locallyBoundedVariationOn
  have z : (0:ℝ) ∈ S := ⟨le_rfl,zero_le_one⟩
  have bound {a b x y : ℝ} (ha : a ∈ S) (hb : b ∈ S) (ab : a≤b)
      (hx : x ∈ S ∩ Icc a b) (hy : y ∈ S ∩ Icc a b) : dist (f x) (f y) ≤ V b-V a := by
    change _ ≤ variationOnFromTo f S 0 b-variationOnFromTo f S 0 a
    rw [variationOnFromTo.sub_right lv z hb ha,variationOnFromTo.eq_of_le _ _ ab]
    simpa only [← dist_edist] using ENNReal.toReal_mono (lv a b ha hb) (eVariationOn.edist_le f hx hy)
  refine ⟨clock_continuous fc bv z,?_,variationOnFromTo.self _ _ _,?_,?_⟩
  · intro a ha b hb ab
    let m := (a+b)/2
    have am : a < m := by dsimp [m]; linarith
    have mb : m < b := by dsimp [m]; linarith
    have mp : 0 < m := lt_of_le_of_lt ha.1 am
    have ne : f m ≠ f b := fun e => mb.ne (inj ⟨mp,mb.le.trans hb.2⟩ ⟨mp.trans mb,hb.2⟩ e)
    have h := bound ha hb ab.le ⟨⟨mp.le,mb.le.trans hb.2⟩,am.le,mb.le⟩ ⟨hb,ab.le,le_rfl⟩
    exact sub_pos.mp ((dist_pos.mpr ne).trans_le h)
  · rw [variationOnFromTo.eq_of_le _ _ zero_le_one,inter_self,ENNReal.ofReal_toReal bv]; exact cap
  · intro a ha b hb ab
    exact bound ha hb ab ⟨ha,le_rfl,ab⟩ ⟨hb,ab,le_rfl⟩

end HalvingMidpoints

namespace HalvingMidpoints
open OMA.S_mo_453030 Set MeasureTheory

/-- A rectifiable simple closed chart can be traversed at constant speed. Its
Hausdorff length equals its total variation on the original interval. -/
theorem normalize_ordered_chart (g : ℝ → E) (gc : ContinuousOn g (Icc 0 1)) (seam : g 0=g 1)
    (inj : InjOn g (Ioc 0 1)) (fin : μH[1] (g '' Icc 0 1) ≠ ⊤) :
    ∃ (f : ℝ → E) (L : NNReal), 0<L ∧ LipschitzOnWith L f (Icc 0 1) ∧
      f 0=f 1 ∧ f '' Icc 0 1=g '' Icc 0 1 ∧ InjOn f (Ioc 0 1) ∧
      μH[1] (g '' Icc 0 1)=(L:ENNReal) ∧ eVariationOn g (Icc 0 1)=(L:ENNReal) ∧
      ∃ u : ℝ → ℝ, ContinuousOn u (Icc 0 1) ∧ StrictMonoOn u (Icc 0 1) ∧ u 0=0 ∧ u 1=1 ∧ f=g ∘ u := by
  let S : Set ℝ := Icc 0 1
  let V := variationOnFromTo g S 0
  obtain ⟨vc,strict,origin,cap,distbound⟩ := chart_variation_clock g gc inj fin
  change StrictMonoOn V S at strict
  change V 0=0 at origin
  have z : (0:ℝ) ∈ S := ⟨le_rfl,zero_le_one⟩
  have o : (1:ℝ) ∈ S := ⟨zero_le_one,le_rfl⟩
  have lp : 0 < V 1 := origin ▸ strict z o zero_lt_one
  let L : NNReal := ⟨V 1, lp.le⟩
  have onto (t : ℝ) (ht : t ∈ S) : ∃ u ∈ S, V u = t*(L:ℝ) := by
    apply (isPreconnected_Icc.image V vc).Icc_subset (mem_image_of_mem _ z) (mem_image_of_mem _ o)
    constructor
    · rw [origin]; exact mul_nonneg ht.1 lp.le
    · change t * V 1 ≤ V 1
      simpa only [one_mul] using mul_le_mul_of_nonneg_right ht.2 lp.le
  classical
  let u (t : ℝ) := if h : t ∈ S then (onto t h).choose else 0
  have us {t : ℝ} (ht : t ∈ S) : u t ∈ S ∧ V (u t)=t*(L:ℝ) := by
    simpa [u,ht] using (onto t ht).choose_spec
  have uz : u 0=0 := strict.injOn (us z).1 z (by rw [(us z).2,origin,zero_mul])
  have uo : u 1=1 := strict.injOn (us o).1 o (by rw [(us o).2,one_mul]; rfl)
  have mono {a b : ℝ} (ha : a∈S) (hb : b∈S) (ab : a≤b) : u a≤u b := by
    apply (strict.le_iff_le (us ha).1 (us hb).1).mp
    rw [(us ha).2,(us hb).2]
    exact mul_le_mul_of_nonneg_right ab lp.le
  let f := fun t => g (u t)
  have lip : LipschitzOnWith L f S := by
    apply LipschitzOnWith.of_dist_le_mul
    have bound {a b : ℝ} (ha : a∈S) (hb : b∈S) (ab : a≤b) : dist (f a) (f b) ≤ L*dist a b := by
      have h := distbound (u a) (us ha).1 (u b) (us hb).1 (mono ha hb ab)
      change dist (f a) (f b) ≤ V (u b)-V (u a) at h
      rw [(us ha).2,(us hb).2] at h
      rw [Real.dist_eq,abs_of_nonpos (sub_nonpos.mpr ab)]; linarith only [h]
    intro a ha b hb
    rcases le_total a b with ab|ba
    · exact bound ha hb ab
    · simpa only [dist_comm (f b) (f a),dist_comm b a] using bound hb ha ba
  have cover : f '' S = g '' S := by
    apply Subset.antisymm
    · rintro _ ⟨t,ht,rfl⟩
      exact ⟨u t,(us ht).1,rfl⟩
    · rintro _ ⟨v,hv,rfl⟩
      let t := V v/(L:ℝ)
      have ht : t ∈ S := ⟨div_nonneg (origin ▸ strict.monotoneOn z hv hv.1) lp.le,
        (div_le_one lp).mpr (strict.monotoneOn hv o hv.2)⟩
      have eq : u t=v := strict.injOn (us ht).1 hv ((us ht).2.trans (div_mul_cancel₀ _ lp.ne'))
      exact ⟨t,ht,congrArg g eq⟩
  have inj' : InjOn f (Ioc 0 1) := by
    intro a ha b hb eq
    have oc {t : ℝ} (ht : t∈Ioc 0 1) : u t ∈ Ioc 0 1 := by
      have tS := Ioc_subset_Icc_self ht
      have := (strict.lt_iff_lt z (us tS).1).mp
        (show V 0<V (u t) by rw [origin,(us tS).2]; exact mul_pos ht.1 lp)
      exact ⟨this,(us tS).1.2⟩
    have eq' := congrArg V (inj (oc ha) (oc hb) eq)
    rw [(us (Ioc_subset_Icc_self ha)).2,(us (Ioc_subset_Icc_self hb)).2] at eq'
    exact (mul_left_inj' lp.ne').mp eq'
  have total : μH[1] (g '' S)=(L:ENNReal) := by
    apply le_antisymm
    · rw [←cover]
      simpa [S] using hausdorff_interval_upper f L lip
    · rw [← ENNReal.ofReal_coe_nnreal]; exact cap
  have bv : BoundedVariationOn g S := ne_top_of_le_ne_top fin
    (chart_variation_le g gc (inj.mono Ioo_subset_Ioc_self))
  have var : eVariationOn g S=(L:ENNReal) := by
    rw [←ENNReal.ofReal_coe_nnreal]
    change _ = ENNReal.ofReal (variationOnFromTo g S 0 1)
    simp only [variationOnFromTo.eq_of_le _ _ zero_le_one]
    change _ = ENNReal.ofReal (eVariationOn g (S ∩ S)).toReal
    rw [inter_self,ENNReal.ofReal_toReal bv]
  have um : StrictMonoOn u S := by
    intro x hx y hy xy
    apply (strict.lt_iff_lt (us hx).1 (us hy).1).mp
    rw [(us hx).2,(us hy).2]; exact mul_lt_mul_of_pos_right xy lp
  let U (t : S) : S := ⟨u t,(us t.2).1⟩
  have um' : StrictMono U := fun x y h => um x.2 y.2 h
  have onto' : Function.Surjective U := by
    intro v
    let t := V v/(L:ℝ)
    have ht : t ∈ S := ⟨div_nonneg (origin ▸ strict.monotoneOn z v.2 v.2.1) lp.le,
      (div_le_one lp).mpr (strict.monotoneOn v.2 o v.2.2)⟩
    exact ⟨⟨t,ht⟩,Subtype.ext (strict.injOn (us ht).1 v.2 ((us ht).2.trans (div_mul_cancel₀ _ lp.ne')))⟩
  let ord := um'.orderIsoOfSurjective U onto'
  have cU : Continuous U := ord.continuous
  have uc : ContinuousOn u S := continuousOn_iff_continuous_domRestrict.mpr (continuous_subtype_val.comp cU)
  exact ⟨f,L,lp,lip,by simpa only [f,uz,uo] using seam,cover,inj',total,var,u,uc,um,uz,uo,rfl⟩

theorem normalize_simple_chart (g : ℝ → E) (gc : ContinuousOn g (Icc 0 1)) (seam : g 0=g 1)
    (inj : InjOn g (Ioc 0 1)) (fin : μH[1] (g '' Icc 0 1) ≠ ⊤) :
    ∃ (f : ℝ → E) (L : NNReal), 0<L ∧ LipschitzOnWith L f (Icc 0 1) ∧
      f 0=f 1 ∧ f '' Icc 0 1=g '' Icc 0 1 ∧ InjOn f (Ioc 0 1) ∧
      μH[1] (g '' Icc 0 1)=(L:ENNReal) ∧ eVariationOn g (Icc 0 1)=(L:ENNReal) := by
  obtain ⟨f,L,p,l,s,i,j,m,v,_⟩ := normalize_ordered_chart g gc seam inj fin
  exact ⟨f,L,p,l,s,i,j,m,v⟩

/-- Every registered convex body admits a simple constant-speed traversal.
Its speed on the unit interval is exactly its Hausdorff perimeter. -/
theorem exists_arclength_chart {K : Set E} (body : IsConvexBody K) :
    ∃ (f : ℝ → E) (L : NNReal), 0<L ∧ LipschitzOnWith L f (Icc 0 1) ∧
      f 0=f 1 ∧ f '' Icc 0 1=frontier K ∧ InjOn f (Ioc 0 1) ∧ μH[1] (frontier K)=(L:ENNReal) := by
  obtain ⟨g,gc,seam,image,inj⟩ := exists_simple_boundary_chart K body
  have fin : μH[1] (g '' Icc 0 1) ≠ ⊤ := image ▸ (convex_body_perimeter K body).2
  obtain ⟨f,L,pos,lip,ends,cover,one,len,_⟩ := normalize_simple_chart g gc.continuousOn seam inj fin
  exact ⟨f,L,pos,lip,ends,cover.trans image,one,image ▸ len⟩

end HalvingMidpoints

namespace HalvingMidpoints
open OMA.S_mo_453030 MeasureTheory Set AffineMap
open scoped Pointwise Topology

noncomputable abbrev edge (a b : E) (s : ℝ) : E := lineMap a b s

theorem edge_coord (a b : E) (s : ℝ) (i : Fin 2) :
    edge a b s i = s*(b i-a i)+a i := by
  simp [edge, lineMap_apply, vadd_eq_add, vsub_eq_sub]

theorem cross_cyclic (a b c : E) : cross b c a = cross a b c := by unfold cross; ring

theorem cross_flip (a b c : E) : cross a c b = -cross a b c := by unfold cross; ring

theorem cross_edge (a b c : E) (u : ℝ) :
    cross a b (edge a c u) = u*cross a b c := by simp only [cross,edge_coord]; ring

theorem cross_cut_leg₁ (a b c : E) (s t u : ℝ) :
    cross (edge a b s) (edge a c t) (edge a b u) = t*(s-u)*cross a b c := by
  simp only [cross,edge_coord]; ring

theorem cross_cut_leg₂ (a b c : E) (s t u : ℝ) :
    cross (edge a b s) (edge a c t) (edge a c u) = s*(t-u)*cross a b c := by
  simp only [cross,edge_coord]; ring

theorem cross_cut_base (a b c : E) (s t u : ℝ) :
    cross (edge a b s) (edge a c t) (edge b c u) =
      ((1-u)*t*(s-1)+u*s*(t-1))*cross a b c := by
  simp only [cross,edge_coord]; ring

theorem edges_meet_vertex (a b c : E) (det : cross a b c ≠ 0) :
    segment ℝ a b ∩ segment ℝ a c ⊆ {a} := by
  rintro z ⟨hb,hc⟩
  rw [segment_eq_image_lineMap] at hb hc
  obtain ⟨s,_,hs⟩ := hb
  obtain ⟨t,_,ht⟩ := hc
  have h1 : cross a b z = 0 := by rw [← hs]; change cross a b (edge a b s)=0; rw [cross_edge]; unfold cross; ring
  have h2 : t*cross a b c=0 := by rw [← cross_edge]; change cross a b (lineMap a c t) = 0; rwa [ht]
  have tz := (mul_eq_zero.mp h2).resolve_right det
  simpa [tz] using ht.symm

/-- Intersection with a unit side is measured by the length of its parameter set. -/
theorem edge_length_filter (a b : E) (unit : dist a b = 1) (N : Set E) :
    μH[1] (segment ℝ a b ∩ N) = volume (Icc 0 1 ∩ edge a b ⁻¹' N : Set ℝ) := by
  have h : nndist a b = 1 := NNReal.eq unit
  rw [segment_eq_image_lineMap, ← image_inter_preimage, hausdorffMeasure_lineMap_image,
    h, one_smul, hausdorffMeasure_real]

/-- Length on the three sides is additive, since two sides meet in a single
vertex. The formula holds for every measurable clipping region. -/
theorem triangle_clipped_length (a b c : E) (det : cross a b c ≠ 0)
    (N : Set E) (hN : MeasurableSet N) :
    μH[1] ((segment ℝ a b ∪ segment ℝ a c ∪ segment ℝ b c) ∩ N) =
    μH[1] (segment ℝ a b ∩ N)+μH[1] (segment ℝ a c ∩ N)+μH[1] (segment ℝ b c ∩ N) := by
  have dab := edges_meet_vertex a b c det
  have dbc : segment ℝ a b ∩ segment ℝ b c ⊆ {b} := by
    rw [segment_symm ℝ a b]
    apply edges_meet_vertex
    rw [cross_flip, cross_cyclic]; exact neg_ne_zero.mpr det
  have dac : segment ℝ a c ∩ segment ℝ b c ⊆ {c} := by
    rw [segment_symm ℝ a c,segment_symm ℝ b c]
    apply edges_meet_vertex
    rwa [cross_cyclic, cross_cyclic]
  have hnull {z : E} {S T : Set E} (d : S ∩ T ⊆ {z}) :
      μH[1] ((S ∩ N) ∩ (T ∩ N)) = 0 := by
    apply measure_mono_null (t := {z})
    · exact fun _ hx => d ⟨hx.1.1,hx.2.1⟩
    · have := Measure.nullSingletonClass_hausdorff E (show 0 < (1:ℝ) by norm_num)
      exact measure_singleton z
  have mseg (v w : E) : MeasurableSet (segment ℝ v w) := by
    rw [segment_eq_image_lineMap]
    exact (isCompact_Icc.image (show Continuous (lineMap v w : ℝ → E) by fun_prop)).isClosed.measurableSet
  rw [union_inter_distrib_right,union_inter_distrib_right]
  rw [measure_union₀ ((mseg _ _).inter hN).nullMeasurableSet,
      measure_union₀ ((mseg _ _).inter hN).nullMeasurableSet]
  · exact hnull dab
  · change μH[1] (_ ∩ _) = 0
    rw [union_inter_distrib_right]
    exact measure_union_null (hnull dbc) (hnull dac)

end HalvingMidpoints

namespace HalvingMidpoints
open OMA.S_mo_453030 Set AffineMap

theorem radial_coordinates (c p q r : E) (D : cross c p q ≠ 0) (i : Fin 2) :
    r i-c i = cross c r q/cross c p q*(p i-c i)+cross c p r/cross c p q*(q i-c i) := by
  field_simp [D]
  have two : i=0 ∨ i=1 := by omega
  rcases two with rfl|rfl <;> unfold cross <;> ring

private theorem extended_radial_chord {K : Set E} (cv : Convex ℝ K) {c p q r : E}
    (ci : c∈interior K) (pc : p∈closure K) (rc : r∈closure K) {a b : ℝ}
    (coord : ∀ i,r i-c i=a*(p i-c i)+b*(q i-c i)) (an : a≤0) (sum : 1<a+b) :
    q ∈ interior K := by
  have bp : 0<b := by linarith
  have ap : 0<1-a := by linarith
  have u : 1/(1-a) ∈ Icc (0:ℝ) 1 := ⟨one_div_nonneg.mpr ap.le,(div_le_one ap).mpr (by linarith)⟩
  let y := edge p r (1/(1-a))
  have yc : y ∈ closure K := cv.closure.segment_subset pc rc (lineMap_mem_segment ℝ p r u)
  have t : (1-a)/b ∈ Ioo (0:ℝ) 1 := ⟨div_pos ap bp,(div_lt_one bp).mpr (by linarith)⟩
  have qi := cv.openSegment_interior_closure_subset_interior ci yc (lineMap_mem_openSegment ℝ c y t)
  have eq : edge c y ((1-a)/b)=q := by
    ext i
    simp only [y,edge_coord]
    field_simp [bp.ne',ap.ne']
    linear_combination coord i
  exact eq ▸ qi

/-- A point of a convex body on the far side of a positively oriented
boundary chord lies strictly inside the angular cone of its endpoints as
seen from any interior point. This allows uniformly ordered radial samples
to supply supporting lines for the inscribed polygon. -/
theorem outside_chord_in_radial_sector {K : Set E} (cv : Convex ℝ K) {c p q r : E}
    (ci : c ∈ interior K) (pf : p ∈ frontier K) (qf : q ∈ frontier K) (rc : r ∈ closure K)
    (pos : 0<cross c p q) (outside : cross p q r<0) :
    0<cross c p r ∧ 0<cross c r q := by
  let D := cross c p q
  let a := cross c r q/D
  let b := cross c p r/D
  have coords : ∀ i,r i-c i=a*(p i-c i)+b*(q i-c i) := radial_coordinates c p q r pos.ne'
  have add : cross p q r=D-cross c r q-cross c p r := by unfold D cross; ring
  have sum : 1<a+b := by
    dsimp [a,b]
    rw [←add_div,lt_div_iff₀ pos]; linarith only [add,outside]
  have a' : 0<a := by
    by_contra! h
    exact qf.2 (extended_radial_chord cv ci (frontier_subset_closure pf) rc coords h sum)
  have b' : 0<b := by
    by_contra! h
    apply pf.2
    exact extended_radial_chord cv ci (frontier_subset_closure qf) rc
      (fun i => (coords i).trans (add_comm _ _)) h (by linarith only [sum])
  exact ⟨(div_pos_iff_of_pos_right pos).mp b',(div_pos_iff_of_pos_right pos).mp a'⟩

end HalvingMidpoints

namespace HalvingMidpoints
open OMA.S_mo_453030 Set Metric Real
open scoped RealInnerProductSpace

/-- A point of maximum norm on the compact frontier is strictly exposed
there by its own scalar-product functional. -/
theorem exists_exposed_seam {K : Set E} (body : IsConvexBody K) :
    ∃ p ∈ frontier K, ∀ x ∈ frontier K, x ≠ p → inner ℝ p x < inner ℝ p p := by
  obtain ⟨g,_,_,cover,_⟩ := exists_simple_boundary_chart K body
  have ne : (frontier K).Nonempty := cover ▸ ⟨g 0,mem_image_of_mem _ (left_mem_Icc.mpr zero_le_one)⟩
  have compact : IsCompact (frontier K) := body.2.1.of_isClosed_subset isClosed_frontier
    (by simpa only [body.2.1.isClosed.closure_eq] using (frontier_subset_closure : frontier K ⊆ closure K))
  obtain ⟨p,hp,hm⟩ := compact.exists_isMaxOn ne continuous_norm.continuousOn
  refine ⟨p,hp,?_⟩
  intro x hx xp
  have le := isMaxOn_iff.mp hm x hx
  have sq := sq_le_sq' (by linarith [norm_nonneg p,norm_nonneg x] : -‖p‖≤‖x‖) le
  have pos := sq_pos_of_pos (norm_pos_iff.mpr (sub_ne_zero.mpr xp.symm))
  rw [norm_sub_sq_real] at pos
  rw [real_inner_self_eq_norm_sq]; linarith

/-- A circle chart may begin at any specified point of the frontier. -/
theorem circle_chart_at {K : Set E} (h : E ≃ₜ E) (front : h '' frontier K = sphere 0 1)
    (p : E) (hp : p ∈ frontier K) :
    ∃ φ : ℝ, let g := fun t : ℝ => h.symm (radialDirection (2*π*t-π+φ))
             Continuous g ∧ g 0=g 1 ∧ g '' Icc 0 1=frontier K ∧ InjOn g (Ioc 0 1) ∧ g 0=p := by
  let e := Complex.orthonormalBasisOneI.repr
  let z (x : E) (hx : x ∈ frontier K) : Circle := ⟨e.symm (h x),by
    have mem := front ▸ mem_image_of_mem h hx
    change e.symm (h x) ∈ sphere (0:ℂ) 1
    rw [mem_sphere_zero_iff_norm,e.symm.norm_map]; exact mem_sphere_zero_iff_norm.mp mem⟩
  let φ := Complex.arg (z p hp : ℂ)+π
  let g (t : ℝ) := 2*π*t-π
  let F := fun t : ℝ => h.symm (e (Circle.exp (g t+φ):ℂ))
  have gc : Continuous (fun t => g t+φ) := by dsimp [g]; fun_prop
  have fc : Continuous F := h.symm.continuous.comp (e.continuous.comp (continuous_subtype_val.comp
    (Circle.exp.continuous.comp gc)))
  have end' : g 1+φ=(g 0+φ)+2*π := by dsimp [g]; ring
  refine ⟨φ,fc,congrArg (fun u : Circle => h.symm (e (u:ℂ))) (show Circle.exp (g 0+φ)=Circle.exp (g 1+φ) by
    rw [end',Circle.periodic_exp]),?_,?_,?_⟩
  · apply Subset.antisymm
    · rintro _ ⟨t,_,rfl⟩
      have mem : e (Circle.exp (g t+φ):ℂ) ∈ sphere (0:E) 1 := by
        rw [mem_sphere_zero_iff_norm,e.norm_map]; exact Circle.norm_coe _
      rw [←front] at mem
      obtain ⟨x,hx,eq⟩ := mem
      change h.symm (e (Circle.exp (g t+φ):ℂ)) ∈ frontier K
      rwa [←eq,h.symm_apply_apply]
    · intro x hx
      let w := z x hx / Circle.exp φ
      let t := (Complex.arg w+π)/(2*π)
      have den : 0<2*π := by positivity
      refine ⟨t,⟨div_nonneg (by linarith [Complex.neg_pi_lt_arg (w:ℂ)]) den.le,
        (div_le_iff₀ den).mpr (by linarith [Complex.arg_le_pi (w:ℂ)])⟩,?_⟩
      have gt : g t=Complex.arg w := by dsimp [g,t]; field_simp; ring
      change h.symm (e (Circle.exp (g t+φ):ℂ))=x
      rw [Circle.exp_add,gt,Circle.exp_arg,show w*Circle.exp φ=z x hx from div_mul_cancel _ _]
      change h.symm (e (e.symm (h x)))=x
      rw [e.apply_symm_apply,h.symm_apply_apply]
  · intro s hs t ht eq
    have iz : Circle.exp (g s+φ)=Circle.exp (g t+φ) :=
      Subtype.ext (e.injective (h.symm.injective eq))
    rw [Circle.exp_add (g s) φ,Circle.exp_add (g t) φ] at iz
    have same := mul_right_cancel iz
    obtain ⟨_,_,_,inj⟩ := circle_boundary_chart h front
    exact inj hs ht (congrArg (fun u : Circle => h.symm (e (u:ℂ))) same)
  · change h.symm (e (Circle.exp (g 0+φ):ℂ))=p
    rw [show g 0+φ=Complex.arg (z p hp:ℂ) by dsimp [g,φ]; ring,Circle.exp_arg]
    change h.symm (e (e.symm (h p)))=p
    rw [e.apply_symm_apply,h.symm_apply_apply]

end HalvingMidpoints

namespace HalvingMidpoints
open OMA.S_mo_453030 Set Metric Bornology Real MeasureTheory
open scoped Topology Pointwise

theorem radialDirection_coords (a : ℝ) :
    radialDirection a 0=cos a ∧ radialDirection a 1=sin a := by
  simp [radialDirection,Complex.orthonormalBasisOneI_repr_apply,Circle.coe_exp,Complex.exp_mul_I,←Complex.ofReal_cos,←Complex.ofReal_sin]

/-- The arclength clock can be chosen to traverse the radial directions of
the boundary counterclockwise through one full turn. -/
theorem exists_polar_arclength_chart_at {K : Set E} (body : IsConvexBody K) (p : E) (hp : p∈frontier K) :
    ∃ (c : E) (f : ℝ → E) (L : NNReal) (θ ρ : ℝ → ℝ),
      c∈interior K ∧ 0<L ∧ LipschitzOnWith L f (Icc 0 1) ∧ f 0=f 1 ∧
      f '' Icc 0 1=frontier K ∧ InjOn f (Ioc 0 1) ∧ μH[1] (frontier K)=(L:ENNReal) ∧
      StrictMonoOn θ (Icc 0 1) ∧ ContinuousOn θ (Icc 0 1) ∧ θ 1=θ 0+2*π ∧
      (∀ t,0<ρ t ∧ f t=c+ρ t • radialDirection (θ t)) ∧ f 0=p := by
  obtain ⟨c,ci⟩ := body.2.2
  let e : E ≃ₜ E := Homeomorph.addLeft (-c)
  let T := -c +ᵥ K
  have et : e '' K = T := rfl
  have etf : e '' frontier K=frontier T := (e.image_frontier K).trans (congrArg frontier et)
  have cv : Convex ℝ T := body.1.vadd _
  have nh : T∈𝓝 0 := by
    simpa [T,←mem_interior_iff_mem_nhds,interior_vadd,mem_vadd_set_iff_neg_vadd_mem] using ci
  have vb := (isVonNBounded_vadd (-c)).mpr (NormedSpace.isVonNBounded_of_isBounded ℝ body.2.1.isBounded)
  let B : Set E := ball 0 1
  have bh : B∈𝓝 0 := ball_mem_nhds _ one_pos
  have cb : Convex ℝ B := convex_ball _ _
  have bb := NormedSpace.isVonNBounded_of_isBounded ℝ (isBounded_ball : IsBounded B)
  let b := gaugeRescaleHomeomorph T B cv nh vb cb bh bb
  have bf : b '' frontier T=sphere 0 1 := by
    rw [←closure_sdiff_interior,image_sdiff b.injective,
      (show b '' closure T=closure B from image_gaugeRescaleHomeomorph_closure _ _ _ _ _ _),
      (show b '' interior T=interior B from image_gaugeRescaleHomeomorph_interior _ _ _ _ _ _),
      closure_sdiff_interior]
    exact frontier_ball 0 one_ne_zero
  let h := e.trans b
  have front : h '' frontier K=sphere 0 1 := by
    change (fun x => b (e x)) '' frontier K=_
    rw [←image_image b e,etf,bf]
  obtain ⟨φ,gc,gs,image,gi,base⟩ := circle_chart_at h front p hp
  let g (s : ℝ) := h.symm (radialDirection (2*π*s-π+φ))
  have fin : μH[1] (g '' Icc 0 1) ≠ ⊤ := image ▸ (convex_body_perimeter K body).2
  obtain ⟨f,L,lp,lip,seam,cover,inj,len,_,u,uc,um,u0,u1,fu⟩ :=
    normalize_ordered_chart g gc.continuousOn gs gi fin
  let θ (t : ℝ) := 2*π*u t-π+φ
  let w (t : ℝ) := radialDirection (θ t)
  let ρ (t : ℝ) := gauge B (w t)/gauge T (w t)
  refine ⟨c,f,L,θ,ρ,ci,lp,lip,seam,cover.trans image,inj,image ▸ len,?_,?_,?_,?_,?_⟩
  · intro x hx y hy xy
    dsimp [θ]; linarith only [mul_lt_mul_of_pos_left (um hx hy xy) (by positivity : 0<2*π)]
  · exact ((continuousOn_const.mul uc).sub continuousOn_const).add continuousOn_const
  · simp [θ,u0,u1]; ring
  · intro t
    have norm : ‖w t‖=1 := by
      unfold w radialDirection; rw [Complex.orthonormalBasisOneI.repr.norm_map,Circle.norm_coe]
    have nz : w t≠0 := fun eq => by rw [eq,norm_zero] at norm; exact zero_ne_one norm
    refine ⟨div_pos ((gauge_pos (absorbent_nhds_zero bh) bb).mpr nz)
      ((gauge_pos (absorbent_nhds_zero nh) vb).mpr nz),?_⟩
    rw [fu]
    change -(-c)+ρ t • w t=c+ρ t • w t
    rw [neg_neg]

  · simpa only [fu,Function.comp_apply,u0] using base

theorem exists_polar_arclength_chart {K : Set E} (body : IsConvexBody K) :
    ∃ (c : E) (f : ℝ → E) (L : NNReal) (θ ρ : ℝ → ℝ),
      c∈interior K ∧ 0<L ∧ LipschitzOnWith L f (Icc 0 1) ∧ f 0=f 1 ∧
      f '' Icc 0 1=frontier K ∧ InjOn f (Ioc 0 1) ∧ μH[1] (frontier K)=(L:ENNReal) ∧
      StrictMonoOn θ (Icc 0 1) ∧ ContinuousOn θ (Icc 0 1) ∧ θ 1=θ 0+2*π ∧
      ∀ t,0<ρ t ∧ f t=c+ρ t • radialDirection (θ t) := by
  obtain ⟨p,hp,_⟩ := exists_exposed_seam body
  obtain ⟨c,f,L,θ,ρ,ci,lp,lip,seam,image,inj,vol,sm,ct,turn,rep,_⟩ :=
    exists_polar_arclength_chart_at body p hp
  exact ⟨c,f,L,θ,ρ,ci,lp,lip,seam,image,inj,vol,sm,ct,turn,rep⟩

end HalvingMidpoints

namespace HalvingMidpoints
open OMA.S_mo_453030 Set MeasureTheory Filter
open scoped BigOperators Topology

noncomputable def meshTime (N k : ℕ) : ℝ := k / (N:ℝ)

noncomputable def meshIndex (N : ℕ) (x : ℝ) : ℕ := ⌊(N:ℝ)*x⌋₊

noncomputable def chordPrefix (f : ℝ → E) (N k : ℕ) : ℝ :=
  ∑ i ∈ Finset.range k, dist (f (meshTime N i)) (f (meshTime N (i+1)))

theorem meshTime_mem {N i : ℕ} (hi : i≤N) : meshTime N i ∈ Icc 0 1 := by
  rcases eq_or_ne N 0 with rfl|nz
  · simp [meshTime]
  · exact ⟨div_nonneg (by positivity) (by positivity), (div_le_one (Nat.cast_pos.mpr (Nat.pos_of_ne_zero nz))).mpr (by exact_mod_cast hi)⟩

theorem meshIndex_le (N : ℕ) {t : ℝ} (ht : t≤1) : meshIndex N t≤N := by
  simpa [meshIndex] using Nat.floor_mono (mul_le_mul_of_nonneg_left ht (Nat.cast_nonneg N))

theorem mesh_round_tendsto {t : ℝ} (ht : t∈Icc 0 1) :
    Tendsto (fun N => meshTime N (meshIndex N t)) atTop (𝓝 t) := by
  have small := tendsto_const_div_atTop_nhds_zero_nat (𝕜:=ℝ) 1
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' (g:=fun N : ℕ => t-1/(N:ℝ)) (h:=fun _ => t)
    (by simpa using small.const_sub t) tendsto_const_nhds
  · filter_upwards [eventually_ge_atTop 1] with N hN
    have nz : (0:ℝ)<N := by exact_mod_cast Nat.zero_lt_of_lt hN
    apply (le_div_iff₀ nz).mpr
    have e := Nat.lt_floor_add_one ((N:ℝ)*t)
    change (t-1/(N:ℝ))*N ≤ (⌊(N:ℝ)*t⌋₊:ℝ)
    rw [sub_mul,div_mul_cancel₀ _ nz.ne']; linarith only [e, mul_comm (N:ℝ) t]
  · filter_upwards [eventually_ge_atTop 1] with N hN
    have nz : (0:ℝ)<N := by exact_mod_cast Nat.zero_lt_of_lt hN
    apply (div_le_iff₀ nz).mpr
    simpa only [meshIndex,mul_comm t (N:ℝ)] using Nat.floor_le (mul_nonneg nz.le ht.1)

theorem chordPrefix_mono (f : ℝ → E) (N : ℕ) : Monotone (chordPrefix f N) :=
  fun _ _ h => Finset.sum_mono_set_of_nonneg (fun _ => dist_nonneg) (Finset.range_mono h)

theorem mesh_chord_comparison (f : ℝ → E) (N m : ℕ) (v : ℕ → ℕ) (mono : Monotone v)
    (last : v m≤N) :
    (∑ j ∈ Finset.range m,dist (f (meshTime N (v j))) (f (meshTime N (v (j+1))))) ≤ chordPrefix f N N := by
  have step (j : ℕ) : dist (f (meshTime N (v j))) (f (meshTime N (v (j+1)))) ≤
      chordPrefix f N (v (j+1))-chordPrefix f N (v j) := by
    have h := dist_le_Ico_sum_dist (fun i => f (meshTime N i)) (mono (Nat.le_succ j))
    rwa [Finset.sum_Ico_eq_sub _ (mono (Nat.le_succ j))] at h
  apply (Finset.sum_le_sum (fun i _ => step i)).trans
  rw [Finset.sum_range_sub (fun j => chordPrefix f N (v j))]
  exact (sub_le_self _ (Finset.sum_nonneg (fun _ _ => dist_nonneg))).trans (chordPrefix_mono f N last)

private theorem mesh_sum_toReal (f : ℝ → E) (n : ℕ) (u : ℕ → ℝ) :
    (∑ i ∈ Finset.range n, edist (f (u (i+1))) (f (u i))).toReal =
      ∑ i ∈ Finset.range n, dist (f (u i)) (f (u (i+1))) := by
  rw [ENNReal.toReal_sum (fun _ _ => edist_ne_top _ _)]
  simp only [←dist_edist, dist_comm (f (u (_+1))) (f (u _))]

/-- Uniformly sampled polygon lengths converge to the full variation. The
partitions in the supremum defining variation need not themselves be uniform. -/
theorem mesh_perimeters_tendsto_variation (f : ℝ → E) (fc : ContinuousOn f (Icc 0 1))
    (bv : BoundedVariationOn f (Icc 0 1)) :
    Tendsto (fun N => chordPrefix f N N) atTop (𝓝 (eVariationOn f (Icc 0 1)).toReal) := by
  let V := eVariationOn f (Icc 0 1)
  have upper (N : ℕ) : chordPrefix f N N ≤ V.toReal := by
    let u := fun i => meshTime N (min i N)
    have mono : Monotone u := fun i j le => div_le_div_of_nonneg_right
      (Nat.cast_le.mpr (min_le_min_right _ le)) (Nat.cast_nonneg _)
    have mem (i : ℕ) := meshTime_mem (N:=N) (min_le_right i N)
    let part : ℕ × {w : ℕ → ℝ // Monotone w ∧ ∀ i,w i∈Icc 0 1} := ⟨N,⟨u,mono,mem⟩⟩
    have cap := ENNReal.toReal_mono bv (le_iSup (fun p : ℕ × {w : ℕ → ℝ // Monotone w ∧ ∀ i,w i∈Icc 0 1} =>
      ∑ i ∈ Finset.range p.1, edist (f (p.2.1 (i+1))) (f (p.2.1 i))) part)
    change (∑ i ∈ Finset.range N,edist (f (u (i+1))) (f (u i))).toReal ≤ _ at cap
    rw [mesh_sum_toReal] at cap
    apply le_trans _ cap
    exact Finset.sum_le_sum (fun i hi => by
      have h := Finset.mem_range.mp hi
      simp [u,min_eq_left h.le,min_eq_left (Nat.succ_le_of_lt h)])
  apply tendsto_order.mpr
  constructor
  · intro c hc
    by_cases neg : c<0
    · exact Eventually.of_forall (fun _ => neg.trans_le (Finset.sum_nonneg (fun _ _ => dist_nonneg)))
    have hs := (ENNReal.ofReal_lt_iff_lt_toReal (le_of_not_gt neg) bv).mpr hc
    obtain ⟨⟨m,⟨u,mono,mem⟩⟩,hp⟩ := lt_iSup_iff.mp hs
    have hfin : (∑ i ∈ Finset.range m, edist (f (u (i+1))) (f (u i))) ≠ ⊤ := by simp
    have csum := (ENNReal.ofReal_lt_iff_lt_toReal (le_of_not_gt neg) hfin).mp hp
    rw [mesh_sum_toReal] at csum
    let v := fun N i => meshIndex N (u i)
    have mono' (N) : Monotone (v N) := fun _ _ ij => Nat.floor_mono
      (mul_le_mul_of_nonneg_left (mono ij) (Nat.cast_nonneg N))
    have vals (i : ℕ) : Tendsto (fun N => f (meshTime N (v N i))) atTop (𝓝 (f (u i))) :=
      (fc _ (mem i)).tendsto.comp (tendsto_nhdsWithin_iff.mpr ⟨mesh_round_tendsto (mem i),
        Eventually.of_forall (fun N => meshTime_mem (meshIndex_le N (mem i).2))⟩)
    have approx := tendsto_finsetSum (Finset.range m) (fun i _ => (vals i).dist (vals (i+1)))
    filter_upwards [(tendsto_order.mp approx).1 _ csum] with N hn
    exact hn.trans_le (mesh_chord_comparison f N m (v N) (mono' N) (meshIndex_le N (mem m).2))
  · intro c hc
    exact Eventually.of_forall (fun N => (upper N).trans_lt hc)

end HalvingMidpoints

namespace HalvingMidpoints
open OMA.S_mo_453030 Set Real

theorem radial_cross (c : E) (a b r s : ℝ) :
    cross c (c+r • radialDirection a) (c+s • radialDirection b)=r*s*sin (b-a) := by
  simp only [cross,PiLp.add_apply,PiLp.smul_apply,smul_eq_mul,add_sub_cancel_left,
    (radialDirection_coords _).1,(radialDirection_coords _).2,sin_sub]
  ring

private theorem halfturn_nonpos {a : ℝ} (lo : π≤a) (hi : a≤2*π) : sin a≤0 := by
  rw [show a=(a-π)+π by ring,sin_add_pi]
  exact neg_nonpos.mpr (sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith))

theorem exterior_sines {a b z : ℝ} (ab : a≤b)
    (outside : b≤z ∧ z≤a+2*π) : sin (z-a)≤0 ∨ sin (b-z)≤0 := by
  rcases le_total π (z-a) with h|h
  · exact Or.inl (halfturn_nonpos h (by linarith [outside.2]))
  · exact Or.inr (sin_nonpos_of_nonpos_of_neg_pi_le (by linarith [outside.1]) (by linarith))

/-- If the boundary is sampled in radial order with angular spacing <π, every
directed chord supports the sampled polygon on its left, even across flat faces. -/
theorem ordered_radial_support {K : Set E} (cv : Convex ℝ K) {c : E} (ci : c∈interior K)
    {p q r : E} (pf : p ∈ frontier K) (qf : q ∈ frontier K) (rc : r∈closure K)
    {a b z u v w : ℝ} (pu : p=c+u • radialDirection a)
    (qv : q=c+v • radialDirection b) (rw' : r=c+w • radialDirection z)
    (up : 0<u) (vp : 0<v) (wp : 0<w) (ab : a<b) (gap : b-a<π)
    (outside : (b≤z ∧ z≤a+2*π) ∨ (b≤z+2*π ∧ z≤a)) : 0≤cross p q r := by
  have d : 0<cross c p q := by
    rw [pu,qv,radial_cross]
    exact mul_pos (mul_pos up vp) (sin_pos_of_pos_of_lt_pi (sub_pos.mpr ab) gap)
  by_contra! neg
  obtain ⟨pr,rq⟩ := outside_chord_in_radial_sector cv ci pf qf rc d neg
  rw [pu,rw',radial_cross] at pr
  rw [rw',qv,radial_cross] at rq
  have sa : 0<sin (z-a) := (mul_pos_iff_of_pos_left (mul_pos up wp)).mp pr
  have sb : 0<sin (b-z) := (mul_pos_iff_of_pos_left (mul_pos wp vp)).mp rq
  have impossible : sin (z-a)≤0 ∨ sin (b-z)≤0 := by
    rcases outside with h|h
    · exact exterior_sines ab.le h
    · have h' := exterior_sines ab.le (z:=z+2*π) ⟨h.1,by linarith [h.2]⟩
      simpa only [show z+2*π-a=(z-a)+2*π by ring,show b-(z+2*π)=(b-z)-2*π by ring,
        sin_add_two_pi,sin_sub_two_pi] using h'
  exact impossible.elim sa.not_ge sb.not_ge

/-- Continuity of the reparametrized polar angle makes every consecutive
angular mesh gap less than π once the uniform partition is sufficiently fine. -/
theorem eventual_short_angles (θ : ℝ → ℝ) (ct : ContinuousOn θ (Icc 0 1)) :
    ∀ᶠ N : ℕ in Filter.atTop, ∀ i<N, θ (meshTime N (i+1))-θ (meshTime N i)<π := by
  have uc := isCompact_Icc.uniformContinuousOn_of_continuous ct
  obtain ⟨δ,dp,mod⟩ := Metric.uniformContinuousOn_iff.mp uc π pi_pos
  have cv := tendsto_const_div_atTop_nhds_zero_nat (𝕜:=ℝ) 1
  filter_upwards [(tendsto_order.mp cv).2 _ dp, Filter.eventually_ge_atTop 1] with N gap pos
  intro i hi
  have dt : dist (meshTime N (i+1)) (meshTime N i)=1/(N:ℝ) := by
    rw [Real.dist_eq,meshTime,meshTime,Nat.cast_add_one,add_div,add_sub_cancel_left,abs_of_nonneg (by positivity)]
  exact (le_abs_self _).trans_lt (mod _ (meshTime_mem (Nat.succ_le_of_lt hi)) _ (meshTime_mem hi.le) (dt ▸ gap))

end HalvingMidpoints

namespace HalvingMidpoints
open OMA.S_mo_453030 Set Real

theorem vector_polar_from (v : E) (b : ℝ) :
    ∃ γ∈Ico b (b+2*π), v = ‖v‖ • radialDirection γ := by
  let e := Complex.orthonormalBasisOneI.repr
  let z := e.symm v
  let a := Complex.arg z
  have polar : v=‖v‖ • radialDirection a := by
    apply e.symm.injective
    change z=e.symm (‖v‖ • e (Circle.exp a:ℂ))
    rw [map_smul,e.symm_apply_apply]
    change z=(‖v‖:ℂ) * Complex.exp (Complex.arg z * Complex.I)
    rw [←show ‖z‖=‖v‖ from e.symm.norm_map v,Complex.norm_mul_exp_arg_mul_I]
  have pp : 0<2*π := by positivity
  let γ := toIcoMod pp b a
  have dr : radialDirection a=radialDirection γ := by
    obtain ⟨_,n,hn⟩ := (toIcoMod_eq_iff (hp:=pp)).mp (show toIcoMod pp b a=γ from rfl)
    rw [hn]
    have nz : n • (2*π) = (n:ℝ)*(2*π) := zsmul_eq_mul .. 
    rw [nz]
    ext i
    have two : i=0 ∨ i=1 := by omega
    rcases two with rfl|rfl
    · simp only [(radialDirection_coords _).1,cos_add_int_mul_two_pi]
    · simp only [(radialDirection_coords _).2,sin_add_int_mul_two_pi]
  exact ⟨γ,toIcoMod_mem_Ico pp b a,dr ▸ polar⟩

private theorem sin_pos_first_half {x : ℝ} (lo : 0≤x) (hi : x≤2*π) (h : 0<sin x) : 0<x ∧ x<π := by
  have xp : 0<x := lt_of_le_of_ne lo (by intro eq; rw [←eq,sin_zero] at h; exact lt_irrefl _ h)
  refine ⟨xp,?_⟩
  by_contra! other
  have non := sin_nonneg_of_nonneg_of_le_pi (show 0≤x-π by linarith) (show x-π≤π by linarith)
  rw [show x=(x-π)+π by ring,sin_add_pi] at h
  linarith

/-- A positively oriented radial arc spanning less than half a turn gives a
unique lift range for its chord direction, between the ending radial angle
and the starting radial angle plus π. -/
theorem chord_direction {c p q : E} {a b u v : ℝ}
    (pu : p=c+u • radialDirection a) (qv : q=c+v • radialDirection b)
    (up : 0<u) (vp : 0<v) (ab : a<b) (gap : b-a<π) :
    ∃ γ, b<γ ∧ γ<a+π ∧ 0<dist p q ∧ q-p=dist p q • radialDirection γ := by
  have pos : 0<cross c p q := by
    rw [pu,qv,radial_cross]; exact mul_pos (mul_pos up vp) (sin_pos_of_pos_of_lt_pi (sub_pos.mpr ab) gap)
  have nz : p≠q := by rintro rfl; simp [cross,mul_comm] at pos
  have dp := dist_pos.mpr nz
  obtain ⟨γ,mem,de⟩ := vector_polar_from (q-p) b
  rw [←dist_eq_norm,dist_comm q p] at de
  have pos₁ : 0<cross c p (c+(q-p)) := by
    convert pos using 1
    simp only [cross,PiLp.add_apply,PiLp.sub_apply]; ring
  have pos₂ : 0<cross c q (c+(q-p)) := by
    convert pos using 1
    simp only [cross,PiLp.add_apply,PiLp.sub_apply]; ring
  rw [de,pu,radial_cross] at pos₁
  rw [de,qv,radial_cross] at pos₂
  have sa : 0<sin (γ-a) := (mul_pos_iff_of_pos_left (mul_pos up (dist_pos.mpr (pu ▸ nz)))).mp pos₁
  have sb : 0<sin (γ-b) := (mul_pos_iff_of_pos_left (mul_pos vp (dist_pos.mpr (qv ▸ nz)))).mp pos₂
  obtain ⟨gb,gb'⟩ := sin_pos_first_half (sub_nonneg.mpr mem.1) (by linarith [mem.2]) sb
  obtain ⟨_,ga⟩ := sin_pos_first_half (by linarith : 0≤γ-a) (by linarith) sa
  exact ⟨γ,by linarith,by linarith,dp,de⟩

/-- The support determinant at a vertex forces adjacent lifted directions to
be nondecreasing. The radial separating angles rule out wrapping by 2π. -/
theorem directions_ordered {a b c : ℝ} {p q r : E} {d e : ℝ}
    (ab : a<b) (bc : b<c) (dhi : d<a+π) (elo : c<e)
    (dv : q-p=dist p q • radialDirection d) (ev : r-q=dist q r • radialDirection e)
    (dp : 0<dist p q) (ep : 0<dist q r) (support : 0≤cross p q r) : d≤e := by
  have eq : cross p q r=cross 0 (0+(q-p)) (0+(r-q)) := by
    simp only [cross,PiLp.add_apply,PiLp.sub_apply,PiLp.zero_apply]; ring
  rw [eq,dv,ev,radial_cross] at support
  have sg := nonneg_of_mul_nonneg_right support (mul_pos dp ep)
  by_contra! rev
  have neg := sin_neg_of_neg_of_neg_pi_lt (sub_neg.mpr rev) (show -π<e-d by linarith)
  exact (not_lt_of_ge sg) neg

end HalvingMidpoints

namespace HalvingMidpoints
open OMA.S_mo_453030 Real
open scoped BigOperators

private theorem projection_telescope {n : ℕ} (F : Fin (n+1) → ℝ) :
    (∑ j : Fin n,(F j.succ-F j.castSucc))=F (Fin.last n)-F 0 := by
  rw [Finset.sum_sub_distrib]
  linarith only [Fin.sum_univ_succ F,Fin.sum_univ_castSucc F]

theorem paired_projection_closes {n : ℕ} (X Y : Fin (n+1) → E) (a b t : Fin n → ℝ)
    (join : X (Fin.last n)=Y 0) (close : Y (Fin.last n)=X 0)
    (hX : ∀ i,X i.succ-X i.castSucc=t i • radialDirection (a i))
    (hY : ∀ i,Y i.succ-Y i.castSucc=t i • radialDirection (b i)) (d : ℝ) :
    (∑ i,t i*(cos (a i-d)+cos (b i-d)))=0 := by
  let pr := fun (v : E) => v 0*cos d+v 1*sin d
  have step (W : Fin (n+1) → E) (v : Fin n → ℝ)
      (h : ∀ i,W i.succ-W i.castSucc=t i • radialDirection (v i)) (i : Fin n) :
      t i*cos (v i-d)=pr (W i.succ)-pr (W i.castSucc) := by
    have x := congrArg (fun z : E => z 0) (h i)
    have y := congrArg (fun z : E => z 1) (h i)
    simp only [PiLp.sub_apply,PiLp.smul_apply,smul_eq_mul,(radialDirection_coords _).1,(radialDirection_coords _).2] at x y
    dsimp [pr]; rw [cos_sub]
    linear_combination -cos d*x-sin d*y
  simp_rw [mul_add,step X a hX,step Y b hY]
  rw [Finset.sum_add_distrib,projection_telescope (fun j => pr (X j)),projection_telescope (fun j => pr (Y j)),
    join,close]; ring

/-- Identical parallel orientations cannot occur on a pair of open half-lap
pieces. Otherwise every pair contributes a nonnegative projection along that
direction and the coincident pair contributes strictly positively, in
contradiction with closure. The same argument excludes a full 2π separation. -/
theorem paired_tangent_separation {n : ℕ} (a b t : Fin n → ℝ) (am : Monotone a) (bm : Monotone b)
    (ab : ∀ i j,a i≤b j) (wrap : ∀ i j,b i≤a j+2*π) (pos : ∀ i,0<t i)
    (sum : ∀ d,(∑ j,t j*(cos (a j-d)+cos (b j-d)))=0) :
    ∀ i,a i<b i ∧ b i<a i+2*π := by
  intro i
  have contradiction' (d : ℝ) (all : ∀ j,cos (a j-d)=1 ∨ cos (b j-d)=1)
      (both : cos (a i-d)=1 ∧ cos (b i-d)=1) : False := by
    have non (j : Fin n) : 0≤t j*(cos (a j-d)+cos (b j-d)) := by
      apply mul_nonneg (pos j).le
      rcases all j with h|h
      · rw [h]; linarith [neg_one_le_cos (b j-d)]
      · rw [h]; linarith [neg_one_le_cos (a j-d)]
    have gt : 0 < t i*(cos (a i-d)+cos (b i-d)) := by rw [both.1,both.2]; exact mul_pos (pos i) (by norm_num)
    have hsum := Finset.sum_pos' (fun j _ => non j) ⟨i,Finset.mem_univ _,gt⟩
    exact (sum d ▸ hsum : (0:ℝ)<0).false
  constructor
  · apply lt_of_le_of_ne (ab i i)
    intro eq
    apply contradiction' (a i) _ (by simp [←eq])
    intro j
    rcases le_total j i with ji|ij
    · right; rw [show b j=a i from le_antisymm ((bm ji).trans eq.ge) (ab i j),sub_self,cos_zero]
    · left; rw [show a j=a i from le_antisymm ((ab j i).trans eq.ge) (am ij),sub_self,cos_zero]
  · apply lt_of_le_of_ne (wrap i i)
    intro eq
    apply contradiction' (a i) _ (by simp [eq])
    intro j
    rcases le_total j i with ji|ij
    · left; have e : a j=a i := le_antisymm (am ji) (by linarith only [wrap i j,eq])
      simp [e]
    · right; have e : b j=a i+2*π := le_antisymm (wrap j i) (by linarith only [bm ij,eq])
      simp [e]

end HalvingMidpoints

namespace HalvingMidpoints
open Filter Set
open scoped Topology

/-- An escaping ray and a disjoint affine line give a closed determinant
inequality that survives limits even if the two directions become parallel. -/
theorem disjoint_ray_line (z v p e : V)
    (disjoint : ∀ t : ℝ, 0 ≤ t → ∀ r : ℝ, z+t • v ≠ p+r • e) :
    wedge (p-z) e * wedge v e ≤ 0 := by
  by_contra! pos
  have hn : wedge v e ≠ 0 := by intro h; simp [h] at pos
  let t := wedge (p-z) e / wedge v e
  let r := wedge (p-z) v / wedge v e
  have ht : 0 < t := by
    dsimp [t]
    rcases mul_pos_iff.mp pos with ⟨h₁,h₂⟩|⟨h₁,h₂⟩
    · exact div_pos h₁ h₂
    · exact div_pos_of_neg_of_neg h₁ h₂
  apply disjoint t ht.le r
  have htq : t*wedge v e = wedge (p-z) e := div_mul_cancel₀ _ hn
  have hrq : r*wedge v e = wedge (p-z) v := div_mul_cancel₀ _ hn
  ext
  · apply mul_right_cancel₀ hn
    change (z.1+t*v.1)*wedge v e=(p.1+r*e.1)*wedge v e
    dsimp [wedge] at htq hrq ⊢
    linear_combination v.1*htq-e.1*hrq
  · apply mul_right_cancel₀ hn
    change (z.2+t*v.2)*wedge v e=(p.2+r*e.2)*wedge v e
    dsimp [wedge] at htq hrq ⊢
    linear_combination v.2*htq-e.2*hrq

/-- A positive point on a limiting escaping ray can only be reached by
a limiting contact with tangent parallel to that ray. -/
theorem limit_contact_parallel (z v e : V) (t : ℝ) (ht : 0<t)
    (vseq pseq eseq : ℕ → V) (hv : Tendsto vseq atTop (𝓝 v))
    (hp : Tendsto pseq atTop (𝓝 (z+t • v))) (he : Tendsto eseq atTop (𝓝 e))
    (disjoint : ∀ i,∀ s : ℝ,0 ≤ s → ∀ r : ℝ,z+s • vseq i ≠ pseq i+r • eseq i) :
    wedge v e = 0 := by
  have cont : Continuous (fun a : V × V => wedge a.1 a.2) := by unfold wedge; fun_prop
  have limit := ((cont.tendsto _).comp ((hp.sub (tendsto_const_nhds (x:=z))).prodMk_nhds he)).mul
    ((cont.tendsto _).comp (hv.prodMk_nhds he))
  change Tendsto (fun i => wedge (pseq i-z) (eseq i)*wedge (vseq i) (eseq i)) atTop
    (𝓝 (wedge (z+t • v-z) e * wedge v e)) at limit
  have bound := le_of_tendsto_of_tendsto' limit (tendsto_const_nhds (x:=0))
    (fun i => disjoint_ray_line z _ _ _ (disjoint i))
  have expand : wedge (z+t • v-z) e * wedge v e = t*(wedge v e)^2 := by dsimp [wedge]; ring
  rw [expand] at bound
  by_contra hn
  exact (not_lt_of_ge bound) (mul_pos ht (sq_pos_of_ne_zero hn))

/-- For a given unoriented direction the limiting contact interval is convex.
If it contains contacts strictly ahead of and behind z, then it contains z. -/
theorem between_contacts (K : Set V) (hc : Convex ℝ K) (z v : V) (d t : ℝ) (hd : 0<d) (ht : 0<t)
    (behind : z-d • v ∈ K) (ahead : z+t • v ∈ K) : z ∈ K := by
  have den : 0<d+t := add_pos hd ht
  have coef : t/(d+t) + d/(d+t) = 1 := by field_simp; ring
  have hz := hc behind ahead (div_nonneg ht.le den.le) (div_nonneg hd.le den.le) coef
  convert hz using 1
  ext <;> dsimp <;> field_simp [den.ne'] <;> ring

end HalvingMidpoints

namespace HalvingMidpoints
open Real MeasureTheory Set
open scoped BigOperators

theorem shoelace_chain {n : ℕ} (m : ℕ → V) (e : Fin n → V)
    (edge : ∀ i : Fin n,e i=m (i.val+1)-m i.val) :
    shoelace (m 0) e = ∑ i ∈ Finset.range n, wedge (m i) (m (i+1)) := by
  classical
  have pref (j : Fin n) : vertex e j=m j.val-m 0 := by
    unfold vertex
    simp_rw [edge]
    change (∑ i : Fin n, if i.val < j.val then m (i.val+1)-m i.val else 0) = _
    rw [Fin.sum_univ_eq_sum_range (fun i => if i<j.val then m (i+1)-m i else 0),← Finset.sum_filter]
    have sets : (Finset.range n).filter (fun i => i<j.val) = Finset.range j.val := by
      ext k; simp only [Finset.mem_filter,Finset.mem_range]; omega
    rw [sets,Finset.sum_range_sub]
  simp only [shoelace,pref,edge,add_sub_cancel]
  convert Fin.sum_univ_eq_sum_range (fun i => wedge (m i) (m (i+1))) n using 2

namespace TurningChain

/-- For a finite equal-arclength subdivision of a closed convex polygonal
boundary, the total area of a measurable selection of bounded midpoint
complement components times 16 is at most the signed boundary area. Both
sides below use the doubled shoelace normalization. -/
theorem paired_polygon_enclosed (P : TurningChain) (δ t : Fin P.n → ℝ)
    (hc : ∀ i : Fin P.n, -(π/2)<P.θ i ∧ P.θ i<π/2)
    (hd : ∀ i,0<δ i ∧ δ i<π) (ht : ∀ i,0≤t i)
    (firstMono : Monotone (fun i : Fin P.n => P.θ i-δ i))
    (secondMono : Monotone (fun i : Fin P.n => P.θ i+δ i))
    (turn₁ : ∀ i k : Fin P.n,i<k → P.θ k-δ k ≤ P.θ i+δ i)
    (turn₂ : ∀ i k : Fin P.n,i<k → P.θ k+δ k ≤ P.θ i-δ i+2*π)
    (closure : (∑ i : Fin P.n, polarEdge (P.θ i-δ i) (t i)) + (∑ i : Fin P.n,polarEdge (P.θ i+δ i) (t i)) = 0)
    (hpaired : ∀ i : Fin P.n, averageEdge (polarEdge (P.θ i-δ i) (t i))
      (polarEdge (P.θ i+δ i) (t i))=P.m (i.val+1)-P.m i.val)
    (R : ℝ) (S : Set V) (hS : MeasurableSet S) (inside : S ⊆ planeDisk R)
    (bounded : ∀ z ∈ S,Bornology.IsBounded (connectedComponentIn P.traceᶜ z))
    (hR : ∀ i<P.n,(P.m (i+1)).1^2+(P.m (i+1)).2^2≤R^2) (base : V) :
    let U := fun i : Fin P.n => polarEdge (P.θ i-δ i) (t i)
    let W := fun i : Fin P.n => polarEdge (P.θ i+δ i) (t i)
    32*(volume S).toReal ≤ shoelace base U + shoelace (base+∑ i,U i) W := by
  have area := P.bounded_regions_area R S hS inside bounded hR
  have signed := boundary_signed_bound (fun i : Fin P.n => P.θ i) δ t hc hd ht
    firstMono secondMono turn₁ turn₂ closure base (P.m 0)
  dsimp only at signed ⊢
  rw [shoelace_chain P.m _ hpaired] at signed
  linarith only [area,signed]

end TurningChain
end HalvingMidpoints

namespace HalvingMidpoints
open OMA.S_mo_453030

def cart (p : E) : V := (p 0,p 1)

end HalvingMidpoints

namespace HalvingMidpoints
open OMA.S_mo_453030 Set AffineMap

private theorem glue_unit_speed (c : ℝ) (f g : ℝ → E) (fl : LipschitzWith 1 f)
    (gl : LipschitzWith 1 g) (join : f c=g c) :
    LipschitzWith 1 (fun t => if t≤c then f t else g t) := by
  let F := fun t => if t≤c then f t else g t
  have left {a b : ℝ} (ab : a≤b) : dist (F a) (F b) ≤ dist a b := by
    by_cases ha : a≤c
    · by_cases hb : b≤c
      · simpa [F,ha,hb] using fl.dist_le_mul a b
      · have head : dist (f a) (f c) ≤ c-a := by
          simpa [Real.dist_eq,abs_of_nonpos (sub_nonpos.mpr ha)] using fl.dist_le_mul a c
        have tail' : dist (g c) (g b) ≤ b-c := by
          simpa [Real.dist_eq,abs_of_nonpos (sub_nonpos.mpr (le_of_not_ge hb))] using gl.dist_le_mul c b
        have tri := dist_triangle (f a) (f c) (g b)
        rw [join] at tri head
        simp only [F,if_pos ha,if_neg hb,Real.dist_eq,abs_of_nonpos (sub_nonpos.mpr ab)]
        linarith
    · have hb : ¬b≤c := fun h => ha (ab.trans h)
      simpa [F,ha,hb] using gl.dist_le_mul a b
  apply LipschitzWith.of_dist_le_mul
  intro x y
  simp only [NNReal.coe_one,one_mul]
  rcases le_total x y with h|h
  · exact left h
  · simpa only [dist_comm (F y) (F x),dist_comm y x] using left h

noncomputable def chordLine (a b : E) (c t : ℝ) : E :=
  lineMap a b ((t-c)/dist a b)

private theorem chordLine_speed (a b : E) (c : ℝ) : LipschitzWith 1 (chordLine a b c) := by
  apply LipschitzWith.of_dist_le_mul
  intro x y
  simp only [chordLine,dist_lineMap_lineMap,Real.dist_eq,NNReal.coe_one,one_mul]
  by_cases z : dist a b=0
  · simp [z]
  · rw [← sub_div,sub_sub_sub_cancel_right,abs_div,abs_of_nonneg dist_nonneg]
    exact le_of_eq (div_mul_cancel₀ _ z)

noncomputable def polygonWalk (f : ℝ → E) (N : ℕ) : ℕ → ℝ → E
  | 0 => fun _ => f (meshTime N 0)
  | k+1 => fun t => if t ≤ chordPrefix f N k then polygonWalk f N k t else
      chordLine (f (meshTime N k)) (f (meshTime N (k+1))) (chordPrefix f N k) t

theorem polygonWalk_end (f : ℝ → E) (N k : ℕ) :
    polygonWalk f N k (chordPrefix f N k)=f (meshTime N k) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    let a := f (meshTime N k)
    let b := f (meshTime N (k+1))
    have add : chordPrefix f N (k+1)=chordPrefix f N k+dist a b := Finset.sum_range_succ _ _
    by_cases zero : dist a b=0
    · have eq := dist_eq_zero.mp zero
      simp only [polygonWalk,add,zero,add_zero,if_pos le_rfl,ih]; exact eq
    · have lt' := add_lt_add_left (lt_of_le_of_ne dist_nonneg (Ne.symm zero)) (chordPrefix f N k)
      simp only [polygonWalk,add,if_neg (show ¬chordPrefix f N k + dist a b ≤ chordPrefix f N k by linarith only [lt'])]
      change lineMap a b ((chordPrefix f N k+dist a b-chordPrefix f N k)/dist a b)=b
      rw [add_sub_cancel_left,div_self zero,lineMap_apply_one]

theorem polygonWalk_speed (f : ℝ → E) (N k : ℕ) : LipschitzWith 1 (polygonWalk f N k) := by
  induction k with
  | zero => exact (LipschitzWith.const _).weaken (by norm_num)
  | succ k ih =>
    apply glue_unit_speed _ _ _ ih (chordLine_speed _ _ _)
    rw [polygonWalk_end]; simp [chordLine]

theorem polygonWalk_vertex (f : ℝ → E) (N : ℕ) {k i : ℕ} (hi : i≤k) :
    polygonWalk f N k (chordPrefix f N i) = f (meshTime N i) := by
  induction k with
  | zero => obtain rfl := Nat.eq_zero_of_le_zero hi; rfl
  | succ k ih =>
    rcases eq_or_lt_of_le hi with rfl|h
    · apply polygonWalk_end
    · simp only [polygonWalk,if_pos (chordPrefix_mono f N (Nat.le_of_lt_succ h))]
      exact ih (Nat.le_of_lt_succ h)

/-- The distance parameter interpolates each chord along its affine segment
at unit speed. Repeated vertices and a zero-length segment are allowed. -/
theorem polygonWalk_on_chord (f : ℝ → E) (N : ℕ) {k i : ℕ} (hi : i<k) {t : ℝ}
    (ht : t∈Icc (chordPrefix f N i) (chordPrefix f N (i+1))) :
    polygonWalk f N k t =
      chordLine (f (meshTime N i)) (f (meshTime N (i+1))) (chordPrefix f N i) t := by
  induction k with
  | zero => omega
  | succ k ih =>
    rcases eq_or_lt_of_le (Nat.le_of_lt_succ hi) with rfl|h
    · simp only [polygonWalk]
      split_ifs with atcut
      · have eq := le_antisymm atcut ht.1
        rw [eq,polygonWalk_end]; simp [chordLine]
      · rfl
    · simp only [polygonWalk,if_pos (ht.2.trans (chordPrefix_mono f N (Nat.succ_le_of_lt h)))]
      exact ih h

end HalvingMidpoints

namespace HalvingMidpoints
open OMA.S_mo_453030 Set MeasureTheory Filter
open scoped Topology BigOperators

theorem mesh_round_bounds {t : ℝ} (ht : t∈Icc 0 1) {N : ℕ} (hn : 0<N) :
    0≤t-meshTime N (meshIndex N t) ∧ t-meshTime N (meshIndex N t) ≤ 1/(N:ℝ) := by
  have nz : (0:ℝ)<N := by exact_mod_cast hn
  have leq := Nat.floor_le (mul_nonneg nz.le ht.1)
  have low := Nat.lt_floor_add_one ((N:ℝ)*t)
  unfold meshTime meshIndex
  constructor
  · exact sub_nonneg.mpr ((div_le_iff₀ nz).mpr (by linarith only [leq,mul_comm (N:ℝ) t]))
  · apply (le_div_iff₀ nz).mpr
    rw [sub_mul,div_mul_cancel₀ _ nz.ne']; linarith only [low,mul_comm (N:ℝ) t]

/-- The discrepancy at any vertex between the curve's arclength and the
inscribed polygon's arclength is bounded by the total perimeter loss. -/
theorem mesh_prefix_deficit (f : ℝ → E) (L : NNReal) (lip : LipschitzOnWith L f (Icc 0 1))
    {N i : ℕ} (hn : 0<N) (hi : i≤N) :
    0≤(L:ℝ)*meshTime N i-chordPrefix f N i ∧
    (L:ℝ)*meshTime N i-chordPrefix f N i ≤ (L:ℝ)-chordPrefix f N N := by
  let D (k : ℕ) := (L:ℝ)*meshTime N k-chordPrefix f N k
  have nz : (0:ℝ)<N := by exact_mod_cast hn
  have step (k : ℕ) (hk : k<N) : D k≤D (k+1) := by
    have diff : meshTime N (k+1)-meshTime N k = 1/(N:ℝ) := by
      simp [meshTime,add_div]
    have up : meshTime N k ≤ meshTime N (k+1) := sub_nonneg.mp (diff ▸ one_div_nonneg.mpr nz.le)
    have distb := lip.dist_le_mul _ (meshTime_mem hk.le) _ (meshTime_mem (Nat.succ_le_of_lt hk))
    rw [Real.dist_eq,abs_of_nonpos (sub_nonpos.mpr up)] at distb
    change _ ≤ L*meshTime N (k+1)-chordPrefix f N (k+1)
    rw [chordPrefix,Finset.sum_range_succ]
    change L*meshTime N k-chordPrefix f N k ≤ L*meshTime N (k+1) -
      (chordPrefix f N k + dist (f (meshTime N k)) (f (meshTime N (k+1))))
    linarith only [distb]
  have inc {a b : ℕ} (ab : a≤b) (bn : b≤N) : D a≤D b := by
    induction b,ab using Nat.le_induction with
    | base => exact le_rfl
    | succ i _ ih => exact (ih (by omega)).trans (step i (by omega))
  have x := inc (Nat.zero_le i) hi
  have y := inc hi le_rfl
  simpa [D,meshTime,chordPrefix,Nat.ne_of_gt hn] using And.intro x y

theorem mesh_perimeters_tendsto_length (f : ℝ → E) (L : NNReal) (lip : LipschitzOnWith L f (Icc 0 1))
    (seam : f 0=f 1) (inj : InjOn f (Ioc 0 1)) (len : μH[1] (f '' Icc 0 1)=(L:ENNReal)) :
    Tendsto (fun N => chordPrefix f N N) atTop (𝓝 (L:ℝ)) := by
  have fin : μH[1] (f '' Icc 0 1) ≠ ⊤ := len.trans_ne ENNReal.coe_ne_top
  obtain ⟨_,C,_,_,_,_,_,sz,var⟩ := normalize_simple_chart f lip.continuousOn seam inj fin
  have eq := var.trans (sz.symm.trans len)
  have bv : BoundedVariationOn f (Icc 0 1) := eq.trans_ne ENNReal.coe_ne_top
  simpa only [eq,ENNReal.coe_toReal] using mesh_perimeters_tendsto_variation f lip.continuousOn bv

end HalvingMidpoints

namespace HalvingMidpoints
open OMA.S_mo_453030 MeasureTheory Set AffineMap

/-- The Hausdorff lengths on either side of a chord joining two different
unit sides. Both parameters are measured from their common vertex. -/
theorem unit_triangle_cut_lengths (a b c : E) (K : Set E)
    (fr : frontier K = segment ℝ a b ∪ segment ℝ a c ∪ segment ℝ b c)
    (hab : dist a b=1) (hac : dist a c=1) (hbc : dist b c=1)
    (d : 0<cross a b c) (s t : ℝ) (sc : 0<s) (tc : 0<t)
    (sb : s≤1) (tb : t≤1) (gap : s+t<2) :
    let p := edge a b s
    let q := edge a c t
    μH[1] (frontier K ∩ {x | 0≤cross p q x}) = ENNReal.ofReal (s+t) ∧
    μH[1] (frontier K ∩ {x | cross p q x≤0}) = ENNReal.ofReal (3-s-t) := by
  let p := edge a b s
  let q := edge a c t
  let U := {x : E | 0 ≤ cross p q x}
  let D := {x : E | cross p q x ≤ 0}
  have cc : Continuous (cross p q) := by unfold cross; fun_prop
  have up := triangle_clipped_length a b c d.ne' U (measurableSet_le measurable_const cc.measurable)
  have down := triangle_clipped_length a b c d.ne' D (measurableSet_le cc.measurable measurable_const)
  rw [edge_length_filter a b hab,edge_length_filter a c hac,edge_length_filter b c hbc] at up down
  have pre {f : ℝ → E} {u w : ℝ} (uw : u ∈ Icc 0 1) (wp : 0<w)
      (form : ∀ j, cross p q (f j)=w*(u-j)*cross a b c) :
      Icc 0 1 ∩ f ⁻¹' U = Icc 0 u ∧ Icc 0 1 ∩ f ⁻¹' D = Icc u 1 := by
    constructor
    · ext j
      change (j ∈ Icc 0 1 ∧ 0 ≤ cross p q (f j)) ↔ j ∈ Icc 0 u
      rw [form, mul_nonneg_iff_of_pos_right d, mul_nonneg_iff_of_pos_left wp,sub_nonneg]
      exact ⟨fun h => ⟨h.1.1,h.2⟩,fun h => ⟨⟨h.1,h.2.trans uw.2⟩,h.2⟩⟩
    · ext j
      change (j ∈ Icc 0 1 ∧ cross p q (f j) ≤ 0) ↔ j ∈ Icc u 1
      rw [form]
      constructor
      · rintro ⟨hj,h⟩
        refine ⟨?_,hj.2⟩
        by_contra! z
        exact (mul_pos (mul_pos wp (sub_pos.mpr z)) d).not_ge h
      · intro h
        exact ⟨⟨uw.1.trans h.1,h.2⟩,mul_nonpos_of_nonpos_of_nonneg
          (mul_nonpos_of_nonneg_of_nonpos wp.le (sub_nonpos.mpr h.1)) d.le⟩
  obtain ⟨abU,abD⟩ := pre ⟨sc.le,sb⟩ tc (cross_cut_leg₁ a b c s t)
  obtain ⟨acU,acD⟩ := pre ⟨tc.le,tb⟩ sc (cross_cut_leg₂ a b c s t)
  have bd (j : ℝ) (hj : j ∈ Icc 0 1) : cross p q (edge b c j) ≤ 0 := by
    rw [cross_cut_base]
    apply mul_nonpos_of_nonpos_of_nonneg _ d.le
    exact add_nonpos (mul_nonpos_of_nonneg_of_nonpos (mul_nonneg (sub_nonneg.mpr hj.2) tc.le)
      (sub_nonpos.mpr sb)) (mul_nonpos_of_nonneg_of_nonpos (mul_nonneg hj.1 sc.le) (sub_nonpos.mpr tb))
  have bt (j : ℝ) (hj : j ∈ Ioo 0 1) : cross p q (edge b c j) < 0 := by
    rw [cross_cut_base]
    apply mul_neg_of_neg_of_pos _ d
    rcases lt_or_eq_of_le sb with h|h
    · exact add_neg_of_neg_of_nonpos (mul_neg_of_pos_of_neg (mul_pos (sub_pos.mpr hj.2) tc) (sub_neg.mpr h))
        (mul_nonpos_of_nonneg_of_nonpos (mul_nonneg hj.1.le sc.le) (sub_nonpos.mpr tb))
    · rw [h,sub_self,mul_zero,zero_add]
      exact mul_neg_of_pos_of_neg (mul_pos hj.1 zero_lt_one) (by linarith)
  have bu : volume (Icc 0 1 ∩ edge b c ⁻¹' U) = 0 := by
    apply measure_mono_null (t := ({0,1} : Set ℝ)) _ ((finite_singleton (1:ℝ)).insert 0 |>.measure_zero volume)
    intro j hj
    by_contra z
    have jl : 0 < j := lt_of_le_of_ne hj.1.1 (fun h => z (Or.inl h.symm))
    have jr : j < 1 := lt_of_le_of_ne hj.1.2 (fun h => z (Or.inr h))
    exact (bt j ⟨jl,jr⟩).not_ge hj.2
  have bcD : Icc 0 1 ∩ edge b c ⁻¹' D = Icc 0 1 :=
    inter_eq_left.mpr (fun j hj => bd j hj)
  change μH[1] (frontier K ∩ U) = _ ∧ μH[1] (frontier K ∩ D) = _
  rw [fr,up,down,abU,acU,abD,acD,bu,bcD]
  simp only [Real.volume_Icc, sub_zero,add_zero,ENNReal.ofReal_one]
  rw [← ENNReal.ofReal_add sc.le tc.le,
    ← ENNReal.ofReal_add (sub_nonneg.mpr sb) (sub_nonneg.mpr tb),← ENNReal.ofReal_one,
    ← ENNReal.ofReal_add (by linarith [sb,tb]) zero_le_one]
  constructor
  · rfl
  · congr 1; ring

/-- At a common vertex of two unit sides, choose lengths s and t summing to
half the perimeter. The corresponding chord bisects the registered closed
half-plane Hausdorff lengths, including cases where a chord hits a vertex. -/
theorem unit_triangle_bisects (a b c : E) (K : Set E)
    (fr : frontier K = segment ℝ a b ∪ segment ℝ a c ∪ segment ℝ b c)
    (hab : dist a b=1) (hac : dist a c=1) (hbc : dist b c=1)
    (d : 0<cross a b c) (s t : ℝ) (hs : s ∈ Icc (1/2:ℝ) 1)
    (ht : t ∈ Icc (1/2:ℝ) 1) (st : s+t=3/2) :
    Bisects K (edge a b s) (edge a c t) := by
  let p := edge a b s
  let q := edge a c t
  have sc : 0<s := by linarith [hs.1]
  have tc : 0<t := by linarith [ht.1]
  have pm : p ∈ segment ℝ a b := by rw [segment_eq_image_lineMap]; exact ⟨s,⟨sc.le,hs.2⟩,rfl⟩
  have qm : q ∈ segment ℝ a c := by rw [segment_eq_image_lineMap]; exact ⟨t,⟨tc.le,ht.2⟩,rfl⟩
  refine ⟨fr ▸ Or.inl (Or.inl pm),fr ▸ Or.inl (Or.inr qm),?_,?_⟩
  · intro eq
    change p=q at eq
    have he : p=a := edges_meet_vertex a b c d.ne' ⟨pm,eq.symm ▸ qm⟩
    have hh : dist p a = ‖s‖*dist a b := dist_lineMap_left a b s
    rw [he,dist_self,hab,mul_one,Real.norm_eq_abs,abs_of_pos sc] at hh
    linarith
  · have h := unit_triangle_cut_lengths a b c K fr hab hac hbc d s t sc tc hs.2 ht.2 (by linarith)
    exact h.1.trans ((congrArg ENNReal.ofReal (by linarith : s+t=3-s-t)).trans h.2.symm)

end HalvingMidpoints

namespace HalvingMidpoints
open OMA.S_mo_453030 Set MeasureTheory AffineMap

theorem bisects_swap {p q : E} {K : Set E} (h : Bisects K p q) : Bisects K q p := by
  have opp (x : E) : cross q p x = -cross p q x := by unfold cross; ring
  refine ⟨h.2.1,h.1,h.2.2.1.symm,?_⟩
  simpa only [opp, Left.nonneg_neg_iff, Left.neg_nonpos_iff] using h.2.2.2.symm

theorem support_line_cross (a b x : E) (s t : ℝ) :
    cross (edge a b s) (edge a b t) x = (t-s)*cross a b x := by
  simp only [cross,edge_coord]; ring

/-- A chord lying on a side of the triangle places the whole boundary in
one closed half-plane and only that unit side in the other. -/
theorem triangle_support_not_bisect (a b c : E) (K : Set E)
    (fr : frontier K = segment ℝ a b ∪ segment ℝ a c ∪ segment ℝ b c)
    (hab : dist a b=1) (hac : dist a c=1) (hbc : dist b c=1)
    (d : 0<cross a b c) {p q : E} (hp : p ∈ segment ℝ a b) (hq : q ∈ segment ℝ a b) :
    ¬ Bisects K p q := by
  let L := segment ℝ a b
  have cross_zero : ∀ x ∈ L,cross a b x=0 := by
    intro x hx
    change x ∈ segment ℝ a b at hx
    rw [segment_eq_image_lineMap] at hx
    obtain ⟨u,_,rfl⟩ := hx
    change cross a b (edge a b u) = 0
    rw [cross_edge]; unfold cross; ring
  have support (x : E) (hx : x ∈ frontier K) :
      0≤cross a b x ∧ (cross a b x = 0 → x ∈ L) := by
    rw [fr] at hx
    rcases hx with (h|h)|h
    · exact ⟨(cross_zero x h).ge,fun _ => h⟩
    · rw [segment_eq_image_lineMap] at h
      obtain ⟨u,hu,rfl⟩ := h
      change 0≤cross a b (edge a c u) ∧ _
      rw [cross_edge]
      refine ⟨mul_nonneg hu.1 d.le,fun hh => ?_⟩
      have uz := (mul_eq_zero.mp hh).resolve_right d.ne'
      simpa [uz,L] using left_mem_segment ℝ a b
    · rw [segment_eq_image_lineMap] at h
      obtain ⟨u,hu,rfl⟩ := h
      have f : cross a b (lineMap b c u) = u*cross a b c := by
        change cross a b (edge b c u)=_
        simp only [cross,edge_coord]; ring
      rw [f]
      refine ⟨mul_nonneg hu.1 d.le,fun hh => ?_⟩
      have uz := (mul_eq_zero.mp hh).resolve_right d.ne'
      simpa [uz,L] using right_mem_segment ℝ a b
  have length (v w : E) (h : dist v w=1) : μH[1] (segment ℝ v w)=1 := by
    simp [edist_dist,h]
  have per : μH[1] (frontier K)=3 := by
    have all := triangle_clipped_length a b c d.ne' univ MeasurableSet.univ
    simp only [inter_univ,←fr,length a b hab,length a c hac,length b c hbc] at all
    exact all.trans (by norm_num)
  have direct (s t : ℝ) (st : s<t) : ¬ Bisects K (edge a b s) (edge a b t) := by
    intro bis
    let p := edge a b s
    let q := edge a b t
    have plus : frontier K ∩ {x | 0≤cross p q x} = frontier K := by
      apply inter_eq_left.mpr
      intro x hx
      change 0≤cross (edge a b s) (edge a b t) x
      rw [support_line_cross]
      exact mul_nonneg (sub_nonneg.mpr st.le) (support x hx).1
    have minus : frontier K ∩ {x | cross p q x≤0} = L := by
      refine Subset.antisymm (fun x hx => (support x hx.1).2 ?_) ?_
      · apply le_antisymm _ (support x hx.1).1
        by_contra! xx
        exact ((support_line_cross a b x s t).symm ▸ mul_pos (sub_pos.mpr st) xx : 0<cross p q x).not_ge hx.2
      · intro x hx
        exact ⟨fr ▸ Or.inl (Or.inl hx),by change cross p q x≤0; rw [support_line_cross,cross_zero x hx,mul_zero]⟩
    have eq := bis.2.2.2
    change μH[1] (frontier K ∩ {x | 0≤cross p q x}) = μH[1] (frontier K ∩ {x | cross p q x≤0}) at eq
    rw [plus,minus,per,length a b hab] at eq
    norm_num at eq
  rw [segment_eq_image_lineMap] at hp hq
  obtain ⟨s,_,rfl⟩ := hp
  obtain ⟨t,_,rfl⟩ := hq
  rcases lt_trichotomy s t with h|rfl|h
  · exact direct s t h
  · exact fun bis => bis.2.2.1 rfl
  · exact fun bis => direct t s h (bisects_swap bis)

end HalvingMidpoints

namespace HalvingMidpoints
open OMA.S_mo_453030 MeasureTheory Set Metric Filter AffineMap
open scoped Topology

theorem cross_continuous (p q : E) : Continuous (cross p q) := by
  unfold cross
  fun_prop

theorem cross_affine (p q a b : E) (t : ℝ) :
    cross p q (edge a b t) = (1-t)*cross p q a + t*cross p q b := by
  simp only [cross,edge_coord]; ring

theorem cross_off_line (p q : E) (ne : p ≠ q) : ∃ x, cross p q x ≠ 0 := by
  by_cases h : p 0 = q 0
  · have h1 : p 1 ≠ q 1 := fun he => ne (by ext i; fin_cases i <;> assumption)
    use !₂[p 0+1, p 1]
    simpa [cross,h] using sub_ne_zero.mpr h1
  · use !₂[p 0, p 1+1]
    simpa [cross] using sub_ne_zero.mpr (Ne.symm h)

theorem frontier_off_line {K : Set E} (body : IsConvexBody K) {p q : E} (ne : p ≠ q) :
    ∃ x ∈ frontier K, cross p q x ≠ 0 := by
  by_contra! h
  let T := {x | cross p q x = 0}
  have cv : Convex ℝ T := by
    rw [convex_iff_segment_subset]
    intro a ha b hb x hx
    rw [segment_eq_image_lineMap] at hx
    obtain ⟨t,_,rfl⟩ := hx
    change cross p q (edge a b t)=0
    rw [cross_affine,show cross p q a=0 from ha,show cross p q b=0 from hb]; ring
  have pn : p ∈ T := by simp [T,cross]
  let _ := cv.contractibleSpace ⟨p,pn⟩
  have sub : K ⊆ T := body_subset_of_frontier_subset body.1 body.2.1.isBounded
    (inferInstance : SimplyConnectedSpace T) h
  obtain ⟨z,hz⟩ := body.2.2
  obtain ⟨y,hy⟩ := cross_off_line p q ne
  have ct : Continuous (edge z y) := by unfold edge; fun_prop
  have tn : Tendsto (edge z y) (𝓝[>] (0:ℝ)) (𝓝 z) := by
    simpa [edge] using (ct.continuousAt (x:=0)).tendsto.mono_left nhdsWithin_le_nhds
  obtain ⟨t,ht,mem⟩ := Filter.nonempty_of_mem (f:=𝓝[>] (0:ℝ)) (Filter.inter_mem (self_mem_nhdsWithin : Ioi (0:ℝ) ∈ 𝓝[>] 0)
    (tn (mem_interior_iff_mem_nhds.mp hz)))
  have eq : cross p q (edge z y t) = 0 := sub mem
  have zz : cross p q z=0 := sub (interior_subset hz)
  rw [cross_affine,zz,mul_zero,zero_add] at eq
  exact (mul_ne_zero (ne_of_gt ht) hy) eq

/-- Every relative neighborhood of a point on a nontrivial connected set has
positive length. The distance projection covers an interval beginning at zero. -/
theorem open_piece_length_pos {F U : Set E} (conn : IsPreconnected F) (op : IsOpen U)
    {x y : E} (hx : x ∈ F) (hu : x ∈ U) (hy : y ∈ F) (ne : x ≠ y) :
    0 < μH[1] (F ∩ U) := by
  obtain ⟨r,rp,rb⟩ := Metric.isOpen_iff.mp op x hu
  let a := min (r/2) (dist x y)
  have ap : 0<a := lt_min (by linarith) (dist_pos.mpr ne)
  have lip : LipschitzWith 1 (dist x) := LipschitzWith.dist_right x
  have intv := (conn.image _ lip.continuous.continuousOn).Icc_subset
    (show (0:ℝ) ∈ dist x '' F from ⟨x,hx,dist_self _⟩)
    (show dist x y ∈ dist x '' F from ⟨y,hy,rfl⟩)
  have sub : Icc 0 a ⊆ dist x '' (F ∩ U) := by
    intro t ht
    obtain ⟨z,hz,e⟩ := intv ⟨ht.1,ht.2.trans (min_le_right _ _)⟩
    refine ⟨z,⟨hz,rb ?_⟩,e⟩
    rw [mem_ball,dist_comm,e]; linarith [ht.2.trans (min_le_left (r/2) (dist x y))]
  have pos : 0 < μH[1] (Icc 0 a) := by simp [hausdorffMeasure_real,Real.volume_Icc,ap]
  have cap := lip.hausdorffMeasure_image_le (d:=1) (by norm_num) (F ∩ U)
  exact pos.trans_le ((measure_mono sub).trans (by simpa using cap))

/-- Both open sides of any registered perimeter-bisecting chord meet the boundary.
In particular a supporting line cannot give a bisecting pair, even on a flat face. -/
theorem bisects_straddles {K : Set E} (body : IsConvexBody K) {p q : E} (bis : Bisects K p q) :
    (∃ x ∈ frontier K, 0 < cross p q x) ∧ (∃ x ∈ frontier K, cross p q x < 0) := by
  obtain ⟨f,fc,_,image,_⟩ := exists_simple_boundary_chart K body
  have conn : IsPreconnected (frontier K) := image ▸ isPreconnected_Icc.image f fc.continuousOn
  have finite := (convex_body_perimeter K body).2
  have side (g : E → ℝ) (gc : Continuous g) (zp : g p=0)
      (off : ∃ x ∈ frontier K, g x ≠ 0)
      (eq : μH[1] (frontier K ∩ {x | 0≤g x}) = μH[1] (frontier K ∩ {x | g x≤0})) :
      ∃ x ∈ frontier K, 0 < g x := by
    by_contra! no
    obtain ⟨z,hz,nz⟩ := off
    have neg := lt_of_le_of_ne (no z hz) nz
    have op : IsOpen {x | g x < 0} := isOpen_lt gc continuous_const
    have pp := open_piece_length_pos conn op hz neg bis.1 (fun e => nz (e ▸ zp))
    have all : frontier K ∩ {x | g x≤0} = frontier K := inter_eq_left.mpr no
    rw [all] at eq
    have dis : Disjoint (frontier K ∩ {x | g x<0}) (frontier K ∩ {x | 0≤g x}) :=
      disjoint_left.mpr (fun {x} h j => (not_lt_of_ge (show 0≤g x from j.2)) (show g x<0 from h.2))
    have leq := measure_mono (μ:=μH[1]) (union_subset (inter_subset_left (t:={x | g x<0}))
      (inter_subset_left (s:=frontier K) (t:={x | 0≤g x})))
    rw [measure_union dis (isClosed_frontier.inter (isClosed_le continuous_const gc)).measurableSet,eq] at leq
    exact (ENNReal.lt_add_right finite pp.ne').not_ge (by rwa [add_comm])
  obtain ⟨z,hz,nz⟩ := frontier_off_line body bis.2.2.1
  have cc := cross_continuous p q
  have zp : cross p q p = 0 := by simp [cross]
  refine ⟨side _ cc zp ⟨z,hz,nz⟩ bis.2.2.2,?_⟩
  simpa only [Left.neg_pos_iff] using side (fun x => -cross p q x) cc.neg (by simp [zp])
    ⟨z,hz,neg_ne_zero.mpr nz⟩ (by simpa only [Left.nonneg_neg_iff,Left.neg_nonpos_iff] using bis.2.2.2.symm)

end HalvingMidpoints

namespace HalvingMidpoints
open OMA.S_mo_453030 Set AffineMap

theorem cross_zero_param {p q x : E} (ne : p ≠ q) (zero : cross p q x = 0) :
    ∃ t : ℝ, edge p q t = x := by
  unfold cross at zero
  by_cases h : q 0 = p 0
  · have h1 : q 1 ≠ p 1 := fun eq => ne (by ext i; fin_cases i <;> exact Eq.symm (by assumption))
    have h0 : x 0 = p 0 := by
      rw [h,sub_self,zero_mul,zero_sub,neg_eq_zero] at zero
      exact sub_eq_zero.mp ((mul_eq_zero.mp zero).resolve_left (sub_ne_zero.mpr h1))
    refine ⟨(x 1-p 1)/(q 1-p 1),?_⟩
    ext i
    fin_cases i
    · simp [edge_coord,h,h0]
    · simp [edge_coord,div_mul_cancel₀ _ (sub_ne_zero.mpr h1)]
  · refine ⟨(x 0-p 0)/(q 0-p 0),?_⟩
    ext i
    fin_cases i
    · simp [edge_coord,div_mul_cancel₀ _ (sub_ne_zero.mpr h)]
    · rw [edge_coord]
      change (x 0-p 0)/(q 0-p 0)*(q 1-p 1)+p 1=x 1
      field_simp [sub_ne_zero.mpr h]; linarith only [zero]

theorem secant_meets_interior {K : Set E} (body : IsConvexBody K) {p q : E}
    (bis : Bisects K p q) : ∃ t : ℝ, edge p q t ∈ interior K := by
  obtain ⟨⟨x,hx,xp⟩,⟨y,hy,yn⟩⟩ := bisects_straddles body bis
  have close := body.1.closure_interior_eq_closure_of_nonempty_interior body.2.2
  have atx : x ∈ closure (interior K) := close ▸ frontier_subset_closure hx
  have aty : y ∈ closure (interior K) := close ▸ frontier_subset_closure hy
  have cc := cross_continuous p q
  obtain ⟨a,ap,ai⟩ := mem_closure_iff.mp atx _ (isOpen_lt continuous_const cc) xp
  obtain ⟨b,bn,bi⟩ := mem_closure_iff.mp aty _ (isOpen_lt cc continuous_const) yn
  have conn := body.1.interior.isPreconnected.image _ cc.continuousOn
  obtain ⟨z,zi,zero⟩ := conn.Icc_subset (mem_image_of_mem _ bi) (mem_image_of_mem _ ai)
    (show (0:ℝ) ∈ Icc (cross p q b) (cross p q a) from ⟨le_of_lt bn,le_of_lt ap⟩)
  obtain ⟨t,eq⟩ := cross_zero_param bis.2.2.1 zero
  exact ⟨t,eq ▸ zi⟩

private theorem edge_change (p q : E) {a b : ℝ} (ne : b≠a) (s : ℝ) :
    edge (edge p q a) (edge p q b) ((s-a)/(b-a))=edge p q s := by
  ext i
  simp only [edge_coord]
  field_simp [sub_ne_zero.mpr ne]; ring

/-- A line through the interior of a convex set has only its two endpoints on
the boundary. This also applies when the boundary has flat faces elsewhere. -/
theorem bisects_line_frontier {K : Set E} (body : IsConvexBody K) {p q : E}
    (bis : Bisects K p q) {x : E} (hx : x ∈ frontier K) (zero : cross p q x=0) :
    x=p ∨ x=q := by
  obtain ⟨s,si⟩ := secant_meets_interior body bis
  have inside {a b t : ℝ} (ha : edge p q a ∈ closure K) (hb : edge p q b ∈ closure K)
      (at' : a<t) (tb : t<b) : edge p q t ∈ interior K := by
    have ab := at'.trans tb
    have ub := openSegment_subset_union (edge p q a) (edge p q b)
      (show edge p q s ∈ range (lineMap (edge p q a) (edge p q b) : ℝ → E) from
        ⟨_,edge_change p q ab.ne' s⟩)
    have mid := lineMap_mem_openSegment ℝ (edge p q a) (edge p q b)
      (show (t-a)/(b-a) ∈ Ioo 0 1 from ⟨div_pos (sub_pos.mpr at') (sub_pos.mpr ab),
        (div_lt_one (sub_pos.mpr ab)).mpr (by linarith)⟩)
    rw [← edge_change p q ab.ne' t]
    exact (ub.trans (insert_subset_iff.mpr ⟨si,union_subset
      (body.1.openSegment_closure_interior_subset_interior ha si)
      (body.1.openSegment_interior_closure_subset_interior si hb)⟩)) mid
  have p0 : edge p q 0=p := lineMap_apply_zero _ _
  have p1 : edge p q 1=q := lineMap_apply_one _ _
  obtain ⟨t,rfl⟩ := cross_zero_param bis.2.2.1 zero
  have h0 : edge p q 0 ∈ closure K := by rw [p0]; exact frontier_subset_closure bis.1
  have h1 : edge p q 1 ∈ closure K := by rw [p1]; exact frontier_subset_closure bis.2.1
  rcases lt_trichotomy t 0 with h|rfl|h
  · exact False.elim (bis.1.2 (p0 ▸ inside (frontier_subset_closure hx) h1 h zero_lt_one))
  · exact Or.inl p0
  rcases lt_trichotomy t 1 with j|rfl|j
  · exact False.elim (hx.2 (inside h0 h1 h j))
  · exact Or.inr p1
  · exact False.elim (bis.2.1.2 (p1 ▸ inside h0 (frontier_subset_closure hx) zero_lt_one j))

end HalvingMidpoints

namespace HalvingMidpoints
open OMA.S_mo_453030 Set MeasureTheory

private theorem arc_sign {A : Set E} {g : E → ℝ} (conn : IsPreconnected A) (gc : Continuous g)
    (nz : ∀ x ∈ A, g x ≠ 0) :
    (∀ x ∈ A, 0<g x) ∨ (∀ x ∈ A, g x<0) := by
  by_cases ex : ∃ x ∈ A, 0<g x
  · obtain ⟨z,hz,zp⟩ := ex
    left
    intro x hx
    by_contra! n
    obtain ⟨t,ht,eq⟩ := (conn.image g gc.continuousOn).Icc_subset
      (mem_image_of_mem _ hx) (mem_image_of_mem _ hz) (show (0:ℝ) ∈ Icc (g x) (g z) from ⟨n,zp.le⟩)
    exact nz t ht eq
  · push Not at ex
    exact Or.inr (fun x hx => lt_of_le_of_ne (ex x hx) (nz x hx))

private theorem split_by_sign {F A B C D Z : Set E} {g : E → ℝ} (gc : Continuous g)
    (cover : F=A∪B) (aa : A=Z∪C) (bb : B=Z∪D)
    (cc : IsPreconnected C) (dd : IsPreconnected D) (zz : ∀ x ∈ Z,g x=0)
    (nc : ∀ x ∈ C,g x≠0) (nd : ∀ x ∈ D,g x≠0)
    (pos : ∃ x ∈ F,0<g x) (neg : ∃ x ∈ F,g x<0) :
    (F ∩ {x | 0≤g x}=A ∧ F ∩ {x | g x≤0}=B) ∨
    (F ∩ {x | 0≤g x}=B ∧ F ∩ {x | g x≤0}=A) := by
  subst F A B
  obtain ⟨v,hv,vp⟩ := pos
  obtain ⟨w,hw,wn⟩ := neg
  rcases arc_sign cc gc nc with cp|cn <;> rcases arc_sign dd gc nd with dp|dn
  · rcases hw with (z|c)|(z|d)
    · linarith [zz _ z]
    · linarith [cp _ c]
    · linarith [zz _ z]
    · linarith [dp _ d]
  · left; constructor <;> apply Set.ext <;> intro x <;> simp only [mem_inter_iff,mem_union,mem_ofPred_eq] <;>
      have hz := zz x <;> have hc := cp x <;> have hd := dn x <;>
      by_cases z : x ∈ Z <;> by_cases c : x ∈ C <;> by_cases d : x ∈ D <;> simp_all <;> first | linarith [cp _ c, dn _ d] | linarith [cp _ c] | linarith [dn _ d]
  · right; constructor <;> apply Set.ext <;> intro x <;> simp only [mem_inter_iff,mem_union,mem_ofPred_eq] <;>
      have hz := zz x <;> have hc := cn x <;> have hd := dp x <;>
      by_cases z : x ∈ Z <;> by_cases c : x ∈ C <;> by_cases d : x ∈ D <;> simp_all <;> first | linarith [cn _ c, dp _ d] | linarith [cn _ c] | linarith [dp _ d]
  · rcases hv with (z|c)|(z|d)
    · linarith [zz _ z]
    · linarith [cn _ c]
    · linarith [zz _ z]
    · linarith [dn _ d]

/-- The two closed half-plane sections are exactly the two closed parameter
arcs of any continuous simple chart. Both parameters are taken in (0,1],
so the seam may itself be a chord endpoint. -/
theorem bisects_arc_sections {K : Set E} (body : IsConvexBody K) (f : ℝ → E)
    (fc : ContinuousOn f (Icc 0 1)) (seam : f 0=f 1)
    (image : f '' Icc 0 1 = frontier K) (inj : InjOn f (Ioc 0 1))
    {a b : ℝ} (ha : 0<a) (ab : a<b) (hb : b≤1) (bis : Bisects K (f a) (f b)) :
    let U := frontier K ∩ {x | 0≤cross (f a) (f b) x}
    let D := frontier K ∩ {x | cross (f a) (f b) x≤0}
    let A := f '' Icc a b
    let B := f '' Icc 0 a ∪ f '' Icc b 1
    (U=A ∧ D=B) ∨ (U=B ∧ D=A) := by
  let Z : Set E := {f a,f b}
  let C := f '' Ioo a b
  let D := if b=1 then f '' Ioo 0 a else f '' Ico 0 a ∪ f '' Ioc b 1
  have ah := ab.le.trans hb
  have bp := ha.trans ab
  have zz : ∀ z ∈ Z,cross (f a) (f b) z=0 := by
    intro z hz
    rcases hz with h|h
    · rw [h]; simp [cross]
    · rw [mem_singleton_iff] at h; rw [h]; unfold cross; ring
  have cov : frontier K = f '' Icc a b ∪ (f '' Icc 0 a ∪ f '' Icc b 1) := by
    rw [←image,←image_union,←image_union]
    congr 1; ext t; simp only [mem_Icc,mem_union]; grind
  have aa : f '' Icc a b = Z∪C := by
    have eq : Icc a b = ({a,b}:Set ℝ) ∪ Ioo a b := by ext t; simp; grind
    rw [eq,image_union]; simp [Z,C,image_insert_eq, image_singleton]
  have bb : f '' Icc 0 a ∪ f '' Icc b 1=Z∪D := by
    have za : f a ∈ f '' Icc 0 a := ⟨a,⟨ha.le,le_rfl⟩,rfl⟩
    have zb : f b ∈ f '' Icc b 1 := ⟨b,⟨le_rfl,hb⟩,rfl⟩
    apply Subset.antisymm
    · rintro x (⟨t,ht,rfl⟩|⟨t,ht,rfl⟩)
      · by_cases ea : t=a
        · exact Or.inl (by simp [Z,ea])
        by_cases eb : b=1
        · simp only [D,if_pos eb]
          rcases eq_or_lt_of_le ht.1 with e|tp
          · exact Or.inl (by simp [Z,← e,eb,seam])
          · exact Or.inr ⟨t,⟨tp,lt_of_le_of_ne ht.2 ea⟩,rfl⟩
        · simp only [D,if_neg eb]
          exact Or.inr (Or.inl ⟨t,⟨ht.1,lt_of_le_of_ne ht.2 ea⟩,rfl⟩)
      · by_cases eb : t=b
        · exact Or.inl (by simp [Z,eb])
        have nb : b≠1 := by intro h; exact eb (by linarith [ht.1,ht.2])
        simp only [D,if_neg nb]
        exact Or.inr (Or.inr ⟨t,⟨lt_of_le_of_ne ht.1 (Ne.symm eb),ht.2⟩,rfl⟩)
    · rintro x (xz|xd)
      · rcases xz with e|e
        · exact e ▸ Or.inl za
        · exact (mem_singleton_iff.mp e) ▸ Or.inr zb
      · by_cases eq : b=1
        · simp only [D,if_pos eq] at xd
          exact Or.inl (image_mono Ioo_subset_Icc_self xd)
        · simp only [D,if_neg eq] at xd
          exact xd.imp (fun h => image_mono Ico_subset_Icc_self h) (fun h => image_mono Ioc_subset_Icc_self h)
  have cc : IsPreconnected C := isPreconnected_Ioo.image f (fc.mono (by
    intro t ht; exact ⟨(ha.trans ht.1).le,(ht.2.trans_le hb).le⟩))
  have dd : IsPreconnected D := by
    by_cases eq : b=1
    · simp only [D,if_pos eq]; exact isPreconnected_Ioo.image f (fc.mono (fun t ht => ⟨ht.1.le,ht.2.le.trans ah⟩))
    · simp only [D,if_neg eq]
      refine IsPreconnected.union (f 0) ⟨0,⟨le_rfl,ha⟩,rfl⟩ ⟨1,⟨lt_of_le_of_ne hb eq,le_rfl⟩,seam.symm⟩
        (isPreconnected_Ico.image f (fc.mono (fun t ht => ⟨ht.1,ht.2.le.trans ah⟩)))
        (isPreconnected_Ioc.image f (fc.mono (fun t ht => ⟨(bp.trans ht.1).le,ht.2⟩)))
  have nz {t : ℝ} (ht : t ∈ Ioc 0 1) (ne₁ : t ≠ a) (ne₂ : t ≠ b) :
      cross (f a) (f b) (f t) ≠ 0 := by
    intro zero
    have fr : f t ∈ frontier K := image ▸ mem_image_of_mem _ (Ioc_subset_Icc_self ht)
    rcases bisects_line_frontier body bis fr zero with e|e
    · exact ne₁ (inj ht ⟨ha,ah⟩ e)
    · exact ne₂ (inj ht ⟨bp,hb⟩ e)
  obtain ⟨pos,neg⟩ := bisects_straddles body bis
  apply split_by_sign (cross_continuous _ _) cov aa bb cc dd zz _ _ pos neg
  · rintro _ ⟨t,ht,rfl⟩
    exact nz ⟨ha.trans ht.1,ht.2.le.trans hb⟩ ht.1.ne' ht.2.ne
  · intro x hx
    by_cases eq : b=1
    · simp only [D,if_pos eq] at hx
      obtain ⟨t,ht,rfl⟩ := hx
      exact nz ⟨ht.1,ht.2.le.trans ah⟩ ht.2.ne (ht.2.trans ab).ne
    · simp only [D,if_neg eq] at hx
      rcases hx with ⟨t,ht,rfl⟩|⟨t,ht,rfl⟩
      · rcases eq_or_lt_of_le ht.1 with e|tp
        · rw [←e,seam]
          exact nz ⟨zero_lt_one,le_rfl⟩ (ab.trans_le hb).ne' (Ne.symm eq)
        · exact nz ⟨tp,ht.2.le.trans ah⟩ ht.2.ne (ht.2.trans ab).ne
      · exact nz ⟨bp.trans ht.1,ht.2⟩ (ab.trans ht.1).ne' ht.1.ne'

end HalvingMidpoints

namespace HalvingMidpoints
open OMA.S_mo_453030 Set MeasureTheory

theorem registered_midCurve_for_chart {K : Set E} (body : IsConvexBody K)
    (f : ℝ → E) (L : NNReal) (pos : 0<L) (lip : LipschitzOnWith L f (Icc 0 1)) (seam : f 0=f 1)
    (image : f '' Icc 0 1=frontier K) (inj : InjOn f (Ioc 0 1)) (len : μH[1] (frontier K)=(L:ENNReal)) :
    midCurve K ⊆ (fun t => midpoint ℝ (f t) (f (t+1/2))) '' Icc 0 (1/2) := by
  have reps {x : E} (hx : x ∈ frontier K) : ∃ t ∈ Ioc 0 1,f t=x := by
    rw [←image] at hx
    obtain ⟨t,ht,rfl⟩ := hx
    rcases eq_or_lt_of_le ht.1 with e|s
    · exact ⟨1,⟨zero_lt_one,le_rfl⟩,e ▸ seam.symm⟩
    · exact ⟨t,⟨s,ht.2⟩,rfl⟩
  have pair {a b : ℝ} (ha : a ∈ Ioc 0 1) (hb : b ∈ Ioc 0 1) (ab : a<b)
      (h : Bisects K (f a) (f b)) : midpoint ℝ (f a) (f b) ∈
        (fun t => midpoint ℝ (f t) (f (t+1/2))) '' Icc 0 (1/2) := by
    have split := bisects_arc_sections body f lip.continuousOn seam image inj ha.1 ab hb.2 h
    have sat : (L:ENNReal) ≤ μH[1] (f '' Icc 0 1) := by rw [image,len]
    have half := (bisects_iff_half_period K f L pos lip sat ha.1.le ab.le hb.2
      h.1 h.2.1 h.2.2.1 split).mp h
    exact ⟨a,⟨ha.1.le,by linarith [hb.2]⟩,by dsimp only; rw [show a+1/2=b by linarith]⟩
  rintro _ ⟨p,q,bis,rfl⟩
  obtain ⟨a,ha,rfl⟩ := reps bis.1
  obtain ⟨b,hb,rfl⟩ := reps bis.2.1
  rcases lt_trichotomy a b with ab|rfl|ba
  · exact pair ha hb ab bis
  · exact False.elim (bis.2.2.1 rfl)
  · rw [midpoint_comm]
    exact pair hb ha ba (bisects_swap bis)

/-- Every point in the project's midpoint set is traced by the half-period
midpoint traversal of a simple arclength parametrization. This direction
suffices to bound the infimum over simply connected supersets. -/
theorem registered_midCurve_subset_half_period {K : Set E} (body : IsConvexBody K) :
    ∃ (f : ℝ → E) (L : NNReal), 0<L ∧ LipschitzOnWith L f (Icc 0 1) ∧
      f 0=f 1 ∧ f '' Icc 0 1=frontier K ∧ InjOn f (Ioc 0 1) ∧
      μH[1] (frontier K)=(L:ENNReal) ∧
      midCurve K ⊆ (fun t => midpoint ℝ (f t) (f (t+1/2))) '' Icc 0 (1/2) := by
  obtain ⟨f,L,pos,lip,seam,image,inj,len⟩ := exists_arclength_chart body
  exact ⟨f,L,pos,lip,seam,image,inj,len,registered_midCurve_for_chart body f L pos lip seam image inj len⟩

end HalvingMidpoints

namespace HalvingMidpoints
open OMA.S_mo_453030 Set Filter MeasureTheory
open scoped Topology

noncomputable def inscribedWalk (f : ℝ → E) (N : ℕ) (t : ℝ) : E :=
  polygonWalk f N N (t*chordPrefix f N N)

noncomputable def halfPeriodTrace (f : ℝ → E) (t : ℝ) : E := midpoint ℝ (f t) (f (t+1/2))

theorem inscribedWalk_error (f : ℝ → E) (L : NNReal) (lip : LipschitzOnWith L f (Icc 0 1))
    {N : ℕ} (hn : 0<N) {t : ℝ} (ht : t∈Icc 0 1) :
    dist (inscribedWalk f N t) (f t) ≤ 2*((L:ℝ)-chordPrefix f N N+L/(N:ℝ)) := by
  let i := meshIndex N t
  let s := meshTime N i
  let T := chordPrefix f N N
  let V := chordPrefix f N i
  have hin : i≤N := meshIndex_le N ht.2
  have hs := meshTime_mem hin
  have ⟨gap,piece⟩ := mesh_prefix_deficit f L lip hn hin
  change 0≤L*s-V at gap
  change L*s-V≤L-T at piece
  have deficit : 0≤(L:ℝ)-T := gap.trans piece
  have ⟨near,small⟩ := mesh_round_bounds ht hn
  change 0≤t-s at near
  change t-s≤1/(N:ℝ) at small
  have serror : L*(t-s) ≤ L/(N:ℝ) := by
    simpa only [mul_one_div] using mul_le_mul_of_nonneg_left small L.coe_nonneg
  have de : dist (f s) (f t) ≤ L/(N:ℝ) := by
    have d := lip.dist_le_mul s hs t ht
    rw [Real.dist_eq,abs_of_nonpos (sub_nonpos.mpr (sub_nonneg.mp near))] at d
    exact d.trans (by linarith only [serror])
  have resid := mul_nonneg (sub_nonneg.mpr ht.2) deficit
  have resid' := mul_nonneg ht.1 deficit
  have bound : dist (t*T) V ≤ 2*((L:ℝ)-T) + L/(N:ℝ) := by
    rw [Real.dist_eq,abs_le]
    constructor
    · nlinarith only [gap,near,serror,deficit,resid,
        mul_nonneg L.coe_nonneg near,div_nonneg L.coe_nonneg (Nat.cast_nonneg N)]
    · nlinarith only [piece,serror,deficit,resid']
  have speed := (polygonWalk_speed f N N).dist_le_mul (t*T) V
  rw [NNReal.coe_one,one_mul,polygonWalk_vertex f N hin] at speed
  have tri := dist_triangle (inscribedWalk f N t) (f s) (f t)
  change dist (inscribedWalk f N t) (f s) ≤ _ at speed
  change _ ≤ 2*((L:ℝ)-T+L/(N:ℝ))
  linarith only [tri,speed,bound,de]

/-- The distance-parametrized inscribed polygon traversals converge uniformly
to the given arclength chart, using the same time origin and orientation. -/
theorem inscribedWalk_uniform (f : ℝ → E) (L : NNReal) (lip : LipschitzOnWith L f (Icc 0 1))
    (seam : f 0=f 1) (inj : InjOn f (Ioc 0 1)) (len : μH[1] (f '' Icc 0 1)=(L:ENNReal)) :
    TendstoUniformlyOn (inscribedWalk f) f atTop (Icc 0 1) := by
  have plen := mesh_perimeters_tendsto_length f L lip seam inj len
  have small := tendsto_const_div_atTop_nhds_zero_nat (𝕜:=ℝ) (L:ℝ)
  have loss := (plen.const_sub (L:ℝ)).add small
  have zero : Tendsto (fun N => 2*((L:ℝ)-chordPrefix f N N+L/(N:ℝ))) atTop (𝓝 0) := by
    simpa using loss.const_mul 2
  apply Metric.tendstoUniformlyOn_iff.mpr
  intro ε ep
  filter_upwards [(tendsto_order.mp zero).2 _ ep,eventually_ge_atTop 1] with N he hN
  intro t ht
  rw [dist_comm]
  exact (inscribedWalk_error f L lip (Nat.zero_lt_of_lt hN) ht).trans_lt he

/-- Uniform convergence of the boundary traversals controls their
half-period midpoint traces, including both endpoints of the parameter range. -/
theorem uniform_half_period {g : ℕ → ℝ → E} {f : ℝ → E}
    (unif : TendstoUniformlyOn g f atTop (Icc 0 1)) :
    TendstoUniformlyOn (fun n => halfPeriodTrace (g n)) (halfPeriodTrace f) atTop (Icc 0 (1/2)) := by
  apply Metric.tendstoUniformlyOn_iff.mpr
  intro ε ep
  filter_upwards [Metric.tendstoUniformlyOn_iff.mp unif ε ep] with n hn
  intro t ht
  have a' := hn t (show t∈Icc 0 1 from ⟨ht.1,by linarith [ht.2]⟩)
  have b' := hn (t+1/2) (show t+1/2∈Icc 0 1 by constructor <;> linarith [ht.1,ht.2])
  exact (dist_midpoint_midpoint_le ..).trans_lt (by linarith only [a',b'])

theorem registered_inscribed_approximation {K : Set E} (body : IsConvexBody K) :
    ∃ (f : ℝ → E) (L : NNReal), 0<L ∧ LipschitzOnWith L f (Icc 0 1) ∧
      f 0=f 1 ∧ f '' Icc 0 1=frontier K ∧ InjOn f (Ioc 0 1) ∧ μH[1] (frontier K)=(L:ENNReal) ∧
      midCurve K ⊆ halfPeriodTrace f '' Icc 0 (1/2) ∧
      Tendsto (fun N => chordPrefix f N N) atTop (𝓝 (L:ℝ)) ∧
      TendstoUniformlyOn (inscribedWalk f) f atTop (Icc 0 1) ∧
      TendstoUniformlyOn (fun N => halfPeriodTrace (inscribedWalk f N)) (halfPeriodTrace f) atTop (Icc 0 (1/2)) := by
  obtain ⟨f,L,pos,lip,seam,image,inj,len,mid⟩ := registered_midCurve_subset_half_period body
  have u := inscribedWalk_uniform f L lip seam inj (by rwa [image])
  exact ⟨f,L,pos,lip,seam,image,inj,len,mid,mesh_perimeters_tendsto_length f L lip seam inj (by rwa [image]),
    u,uniform_half_period u⟩

end HalvingMidpoints

namespace HalvingMidpoints
open OMA.S_mo_453030 Set AffineMap

/-- Two translated copies of the vertex times cut a half lap into a finite
ordered list of intervals. Each interval and its translate fit within single
edges of the original polygon. Ties and zero-length edges are harmless. -/
theorem paired_breakpoints (B : ℕ → ℝ) (N : ℕ) (bz : B 0=0) (pos : 0 < B N) :
    ∃ n : ℕ, ∃ s : Fin (n+1) → ℝ, StrictMono s ∧ s 0=0 ∧ s (Fin.last n)=B N/2 ∧
      ∀ j : Fin n, ∃ i<N, ∃ k<N,
        B i ≤ s j.castSucc ∧ s j.succ≤B (i+1) ∧
        B k ≤ s j.castSucc+B N/2 ∧ s j.succ+B N/2≤B (k+1) := by
  classical
  let H := B N/2
  have hp : 0<H := half_pos pos
  let S : Finset ℝ := insert 0 (insert H ((((Finset.range (N+1)).image B) ∪
    ((Finset.range (N+1)).image (fun i => B i-H))).filter (fun x => x∈Icc 0 H)))
  have bz' : (0:ℝ) ∈ S := Finset.mem_insert_self _ _
  have bh : H∈S := Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)
  have bounds {x} (hx : x∈S) : x∈Icc 0 H := by
    simp only [S,Finset.mem_insert,Finset.mem_filter] at hx
    rcases hx with rfl|rfl|h
    · exact ⟨le_rfl,hp.le⟩
    · exact ⟨hp.le,le_rfl⟩
    · exact h.2
  have member {i : ℕ} (ih : i≤N) {x : ℝ} (xr : x∈Icc 0 H) (eq : x=B i ∨ x=B i-H) : x∈S := by
    apply Finset.mem_insert_of_mem
    apply Finset.mem_insert_of_mem
    apply Finset.mem_filter.mpr
    refine ⟨Finset.mem_union.mpr ?_,xr⟩
    rcases eq with rfl|rfl
    · exact Or.inl (Finset.mem_image.mpr ⟨i,Finset.mem_range.mpr (by omega),rfl⟩)
    · exact Or.inr (Finset.mem_image.mpr ⟨i,Finset.mem_range.mpr (by omega),rfl⟩)
  have cardPos := Finset.card_pos.mpr (show S.Nonempty from ⟨0,bz'⟩)
  let n := S.card-1
  have card : S.card = n+1 := by dsimp [n]; omega
  let ord := S.orderIsoOfFin card
  let s := fun j : Fin (n+1) => (ord j : ℝ)
  have strict : StrictMono s := fun _ _ lt => ord.strictMono lt
  have start : s 0=0 := le_antisymm
    (by have h := ord.monotone (Fin.zero_le (ord.symm ⟨0,bz'⟩)); rw [ord.apply_symm_apply] at h; exact h)
    (bounds (ord 0).2).1
  have finish : s (Fin.last n)=H := le_antisymm (bounds (ord _).2).2 (by
    have le := ord.monotone (Fin.le_last (ord.symm ⟨H,bh⟩))
    rw [ord.apply_symm_apply] at le
    exact le)
  refine ⟨n,s,strict,start,finish,?_⟩
  intro j
  let a := s j.castSucc
  let b := s j.succ
  have ab : a<b := strict (Fin.castSucc_lt_succ (i:=j))
  have lo := (bounds (ord j.castSucc).2).1
  have hi := (bounds (ord j.succ).2).2
  have no {x : ℝ} (mem : x∈S) (ax : a<x) (xb : x<b) : False := by
    let v := ord.symm ⟨x,mem⟩
    have uv : s v=x := congrArg Subtype.val (ord.apply_symm_apply _)
    have h1 := strict.lt_iff_lt.mp (show s j.castSucc < s v from uv ▸ ax)
    have h2 := strict.lt_iff_lt.mp (show s v < s j.succ from uv ▸ xb)
    have h₁ : j.val<v.val := h1
    have h₂ : v.val<j.val+1 := h2
    omega
  have cell (c d : ℝ) (cd : c<d) (bot : B 0≤c) (top : d≤B N)
      (none : ∀ i≤N,c<B i → B i<d → False) :
      ∃ i<N,B i≤c ∧ d≤B (i+1) := by
    have hit : ∃ i : ℕ,c<B i := ⟨N,cd.trans_le top⟩
    let j := Nat.find hit
    have above : c<B j := Nat.find_spec hit
    have jn : j≤N := Nat.find_min' hit (cd.trans_le top)
    have jpos : 0<j := Nat.pos_of_ne_zero (fun e => above.not_ge (e ▸ bot))
    have pred : j-1+1=j := by omega
    exact ⟨j-1,by omega,le_of_not_gt (Nat.find_min hit (show j-1<j by omega)),
      by rw [pred]; exact le_of_not_gt (none j jn above)⟩
  change 0≤a at lo
  change b≤H at hi
  obtain ⟨i,ih,ai,bi⟩ := cell a b ab (bz ▸ lo) (hi.trans (by dsimp [H]; linarith))
    (fun k hk h1 h2 => no (member hk ⟨lo.trans h1.le,h2.le.trans hi⟩ (Or.inl rfl)) h1 h2)
  have h2 : b+H≤B N := by dsimp [H] at hi ⊢; linarith
  obtain ⟨k,kh,ak,bk⟩ := cell (a+H) (b+H) (by linarith) (by rw [bz]; linarith) h2 (by
    intro t ht below above
    have q : a<B t-H := by linarith
    have r : B t-H<b := by linarith
    exact no (member ht ⟨lo.trans q.le,r.le.trans hi⟩ (Or.inr rfl)) q r)
  exact ⟨i,ih,k,kh,ai,bi,ak,bk⟩

end HalvingMidpoints

namespace HalvingMidpoints
open OMA.S_mo_453030 Set AffineMap

private theorem chordLine_increment (p q : E) (c a b : ℝ) :
    chordLine p q c b-chordLine p q c a = ((b-a)/dist p q) • (q-p) := by
  simp only [chordLine,lineMap_apply,vsub_eq_sub,vadd_eq_add,add_sub_add_right_eq_sub,←sub_smul,
    ←sub_div,sub_sub_sub_cancel_right]

private theorem chordLine_affine (p q : E) (c a b r : ℝ) :
    chordLine p q c ((1-r)*a+r*b) = edge (chordLine p q c a) (chordLine p q c b) r := by
  ext d
  change edge p q (((1-r)*a+r*b-c)/dist p q) d =
    edge (edge p q ((a-c)/dist p q)) (edge p q ((b-c)/dist p q)) r d
  simp only [edge_coord]; ring

/-- Within a single side, a subinterval of polygonal arclength is an affine
segment of precisely that length. -/
theorem walk_single_side (f : ℝ → E) (N : ℕ) {i : ℕ} (ih : i<N) {a b : ℝ}
    (ab : a<b) (lo : chordPrefix f N i≤a) (hi : b≤chordPrefix f N (i+1)) :
    dist (polygonWalk f N N a) (polygonWalk f N N b)=b-a ∧
    polygonWalk f N N b-polygonWalk f N N a = ((b-a)/dist (f (meshTime N i))
      (f (meshTime N (i+1)))) • (f (meshTime N (i+1))-f (meshTime N i)) ∧
    ∀ r∈Icc (0:ℝ) 1,polygonWalk f N N ((1-r)*a+r*b) =
      edge (polygonWalk f N N a) (polygonWalk f N N b) r := by
  let p := f (meshTime N i)
  let q := f (meshTime N (i+1))
  let c := chordPrefix f N i
  have add : chordPrefix f N (i+1)=c+dist p q := Finset.sum_range_succ _ _
  have dp : 0 < dist p q := by rw [add] at hi; change c≤a at lo; linarith
  have eq {t : ℝ} (ht : t∈Icc a b) : polygonWalk f N N t = chordLine p q c t :=
    polygonWalk_on_chord f N ih ⟨lo.trans ht.1,ht.2.trans hi⟩
  have aa := eq (left_mem_Icc.mpr ab.le)
  have bb := eq (right_mem_Icc.mpr ab.le)
  rw [aa,bb]
  refine ⟨?_,chordLine_increment ..,?_⟩
  · simp only [chordLine,dist_lineMap_lineMap,Real.dist_eq,←sub_div,sub_sub_sub_cancel_right,
      abs_div,abs_of_nonneg dist_nonneg,abs_of_nonpos (sub_nonpos.mpr ab.le),div_mul_cancel₀ _ dp.ne']
    ring
  · intro r hr
    exact (eq ⟨by nlinarith [mul_nonneg hr.1 (sub_nonneg.mpr ab.le)],
      by nlinarith [mul_nonneg (sub_nonneg.mpr hr.2) (sub_nonneg.mpr ab.le)]⟩).trans (chordLine_affine ..)

theorem ordered_side_indices {n : ℕ} (s : Fin (n+1) → ℝ) (sm : StrictMono s) (shift : ℝ)
    (B : ℕ → ℝ) (bm : Monotone B) (i : Fin n → ℕ)
    (lo : ∀ j,B (i j) ≤ s j.castSucc+shift) (hi : ∀ j,s j.succ+shift≤B (i j+1)) :
    Monotone i := by
  intro j k jk
  by_contra! rev
  have h1 := bm (Nat.succ_le_of_lt rev)
  have h2 : s j.castSucc < s k.succ := sm (show j.castSucc < k.succ by
    change j.val<k.val+1; exact Nat.lt_succ_of_le jk)
  linarith [hi k,lo j]

/-- A simultaneous subdivision of the two boundary half laps has matched side
lengths and preserves the ordering of edge indices on each half. Each half is
affine on every piece, including its endpoints. -/
theorem polygon_equal_steps (f : ℝ → E) (N : ℕ) (per : 0 < chordPrefix f N N) :
    let F := polygonWalk f N N
    let H := chordPrefix f N N/2
    ∃ n : ℕ, ∃ s : Fin (n+1) → ℝ, ∃ i k : Fin n → ℕ,
      StrictMono s ∧ s 0=0 ∧ s (Fin.last n)=H ∧ Monotone i ∧ Monotone k ∧ (∀ j l,i j≤k l) ∧
      (∀ j : Fin n,∀ d∈({0,H}:Set ℝ),∃ u<N,chordPrefix f N u ≤ s j.castSucc+d ∧ s j.succ+d ≤ chordPrefix f N (u+1)) ∧
      ∀ j : Fin n,i j<N ∧ k j<N ∧
        (∀ d ∈ ({0,H}:Set ℝ),
          dist (F (s j.castSucc+d)) (F (s j.succ+d))=s j.succ-s j.castSucc ∧
          ∀ r∈Icc (0:ℝ) 1,F ((1-r)*(s j.castSucc+d)+r*(s j.succ+d)) =
            edge (F (s j.castSucc+d)) (F (s j.succ+d)) r) ∧
        F (s j.succ)-F (s j.castSucc) = ((s j.succ-s j.castSucc)/
          dist (f (meshTime N (i j))) (f (meshTime N (i j+1)))) •
          (f (meshTime N (i j+1))-f (meshTime N (i j))) ∧
        F (s j.succ+H)-F (s j.castSucc+H) = ((s j.succ-s j.castSucc)/
          dist (f (meshTime N (k j))) (f (meshTime N (k j+1)))) •
          (f (meshTime N (k j+1))-f (meshTime N (k j))) := by
  let B := chordPrefix f N
  let H := B N/2
  have bz : B 0=0 := by simp [B,chordPrefix]
  obtain ⟨n,s,sm,start,finish,cell⟩ := paired_breakpoints B N bz per
  choose i ih k kh lo hi lo' hi' using cell
  have mi := ordered_side_indices s sm 0 B (chordPrefix_mono f N) i (by simpa using lo) (by simpa using hi)
  have mk := ordered_side_indices s sm H B (chordPrefix_mono f N) k lo' hi'
  have ordered (j l : Fin n) : i j≤k l := by
    by_contra! rev
    have ahead := chordPrefix_mono f N (Nat.succ_le_of_lt rev)
    change B (k l+1)≤B (i j) at ahead
    have before : s j.castSucc < H := by
      change s j.castSucc < B N/2; rw [←finish]; exact sm (show j.castSucc < Fin.last n from j.2)
    have after : 0<s l.succ := start ▸ sm (show (0:Fin (n+1)) < l.succ by exact Nat.zero_lt_succ _)
    have bound := hi' l
    change s l.succ+H≤B (k l+1) at bound
    linarith [lo j]
  have bounds (j : Fin n) (d : ℝ) (hd : d∈({0,H}:Set ℝ)) : ∃ u<N,B u ≤ s j.castSucc+d ∧ s j.succ+d ≤ B (u+1) := by
    rcases hd with rfl|h
    · exact ⟨i j,ih j,by simpa using lo j,by simpa using hi j⟩
    · obtain rfl := mem_singleton_iff.mp h
      exact ⟨k j,kh j,lo' j,hi' j⟩
  refine ⟨n,s,i,k,sm,start,finish,mi,mk,ordered,bounds,?_⟩
  intro j
  have gap := sm (Fin.castSucc_lt_succ (i:=j))
  have a := walk_single_side f N (ih j) gap (lo j) (hi j)
  have b := walk_single_side f N (kh j) (show s j.castSucc+H<s j.succ+H by linarith) (lo' j) (hi' j)
  refine ⟨ih j,kh j,?_,a.2.1,by simpa [H,B] using b.2.1⟩
  intro d hd
  rcases hd with rfl|hd
  · simpa using And.intro a.1 a.2.2
  · rw [mem_singleton_iff] at hd
    subst d
    simpa [H,B] using And.intro b.1 b.2.2

end HalvingMidpoints

namespace HalvingMidpoints
open OMA.S_mo_453030 Set
open scoped BigOperators

/-- Signed shoelace accumulated up to arclength t on a polygon, with a
proportional contribution from the side currently being traversed. -/
private noncomputable def partialSweep (f : ℝ → E) (N : ℕ) (t : ℝ) : ℝ :=
  ∑ i : Fin N,let p := f (meshTime N i); let q := f (meshTime N (i.val+1))
    (min (max (t-chordPrefix f N i) 0) (dist p q)/dist p q)*wedge (cart p) (cart q)

private theorem sweep_increment (f : ℝ → E) (N : ℕ) (k : Fin N) {a b : ℝ}
    (ab : a<b) (lo : chordPrefix f N k≤a) (hi : b≤chordPrefix f N (k.val+1)) :
    partialSweep f N b-partialSweep f N a=wedge (cart (polygonWalk f N N a)) (cart (polygonWalk f N N b)) := by
  let p (i : ℕ) := f (meshTime N i)
  let B := chordPrefix f N
  let d (i : ℕ) := dist (p i) (p (i+1))
  let W (i : ℕ) := wedge (cart (p i)) (cart (p (i+1)))
  let part (t : ℝ) (i : Fin N) := min (max (t-B i) 0) (d i)/d i*W i
  have step (i : ℕ) : B (i+1)=B i+d i := Finset.sum_range_succ _ _
  change (∑ i,part b i)-(∑ i,part a i)=_
  rw [←Finset.sum_sub_distrib,Finset.sum_eq_single k]
  · have up : b≤B k+d k := (step k) ▸ hi
    have bot : B k≤a := lo
    have dk : 0<d k := by linarith only [up,bot,ab]
    have term (t : ℝ) (ht : t∈Icc a b) :
        part t k = (t-B k)/d k*W k := by
      dsimp only [part]
      rw [max_eq_left (by linarith only [bot,ht.1]),min_eq_left (by linarith only [up,ht.2])]
    rw [term a (left_mem_Icc.mpr ab.le),term b (right_mem_Icc.mpr ab.le),
      polygonWalk_on_chord f N k.2 ⟨lo,ab.le.trans hi⟩,polygonWalk_on_chord f N k.2 ⟨lo.trans ab.le,hi⟩]
    change (b-B k)/d k*W k-(a-B k)/d k*W k =
      wedge (cart (edge (p k) (p (k.val+1)) ((a-B k)/d k)))
        (cart (edge (p k) (p (k.val+1)) ((b-B k)/d k)))
    simp only [W,wedge,cart,edge_coord]; ring
  · intro j _ jk
    rcases lt_or_gt_of_ne jk with je|je
    · have before : B j+d j≤a := (step j) ▸ (chordPrefix_mono f N (show j.val+1≤k.val from je)).trans lo
      have dn : 0≤d j := dist_nonneg
      simp only [part,max_eq_left (by linarith : 0≤b-B j),max_eq_left (by linarith : 0≤a-B j),
        min_eq_right (by linarith : d j≤b-B j),min_eq_right (by linarith : d j≤a-B j),sub_self]
    · have after : b≤B j := hi.trans (chordPrefix_mono f N (show k.val+1≤j.val from je))
      simp only [part,max_eq_right (by linarith : b-B j≤0),max_eq_right (by linarith : a-B j≤0),sub_self]
  · simp

private theorem sweep_endpoints (f : ℝ → E) (N : ℕ)
    (hp : ∀ j : Fin N, 0<dist (f (meshTime N j)) (f (meshTime N (j.val+1)))) :
    partialSweep f N 0=0 ∧ partialSweep f N (chordPrefix f N N)=
      ∑ i ∈ Finset.range N,wedge (cart (f (meshTime N i))) (cart (f (meshTime N (i+1)))) := by
  let p (i : ℕ) := f (meshTime N i)
  let B := chordPrefix f N
  constructor
  · apply Finset.sum_eq_zero
    intro i _
    have non : 0≤chordPrefix f N i := Finset.sum_nonneg (fun _ _ => dist_nonneg)
    change min (max (0-chordPrefix f N i) 0) (dist _ _)/_*_=0
    rw [max_eq_right (by linarith : 0-chordPrefix f N i≤0),min_eq_left dist_nonneg,zero_div,zero_mul]
  · rw [←Fin.sum_univ_eq_sum_range (fun i => wedge (cart (p i)) (cart (p (i+1))))]
    apply Finset.sum_congr rfl
    intro i _
    have le := chordPrefix_mono f N (show i.val+1≤N from i.2)
    have step : B (i.val+1)=B i+dist (p i) (p (i.val+1)) := Finset.sum_range_succ _ _
    change B (i.val+1)≤B N at le
    rw [step] at le
    change min (max (B N-B i) 0) (dist (p i) (p (i.val+1)))/dist (p i) (p (i.val+1))*_=_
    rw [max_eq_left (by linarith only [le,(hp i).le] : 0≤B N-B i),
      min_eq_right (by linarith only [le]),div_self (hp i).ne',one_mul]

theorem subdivision_boundary_sum (f : ℝ → E) (N n : ℕ) (s : Fin (n+1) → ℝ)
    (hp : ∀ j : Fin N,0<dist (f (meshTime N j)) (f (meshTime N (j.val+1))))
    (sm : StrictMono s) (start : s 0=0) (finish : s (Fin.last n)=chordPrefix f N N/2)
    (cells : ∀ j : Fin n,∀ d∈({0,chordPrefix f N N/2}:Set ℝ),∃ k<N,
      chordPrefix f N k ≤ s j.castSucc+d ∧ s j.succ+d ≤ chordPrefix f N (k+1)) :
    let F := polygonWalk f N N
    let H := chordPrefix f N N/2
    (∑ j : Fin n,wedge (cart (F (s j.castSucc))) (cart (F (s j.succ))))+
    (∑ j : Fin n,wedge (cart (F (s j.castSucc+H))) (cart (F (s j.succ+H))))=
      ∑ i ∈ Finset.range N,wedge (cart (f (meshTime N i))) (cart (f (meshTime N (i+1)))) := by
  let F := polygonWalk f N N
  let H := chordPrefix f N N/2
  let G := partialSweep f N
  have half (d : ℝ) (hd : d∈({0,H}:Set ℝ)) :
      (∑ j : Fin n,wedge (cart (F (s j.castSucc+d))) (cart (F (s j.succ+d))))=G (H+d)-G d := by
    let S (j : Fin (n+1)) := G (s j+d)
    have inc (j : Fin n) : wedge (cart (F (s j.castSucc+d))) (cart (F (s j.succ+d)))=S j.succ-S j.castSucc := by
      obtain ⟨i,ih,lo,hi⟩ := cells j d hd
      exact (sweep_increment f N ⟨i,ih⟩ (by linarith only [sm (Fin.castSucc_lt_succ (i:=j))]) lo hi).symm
    have eq := (Fin.sum_univ_succ S).symm.trans (Fin.sum_univ_castSucc S)
    simp only [inc,Finset.sum_sub_distrib]
    have a : S (Fin.last n)=G (H+d) := by simp [S,finish,H]
    have b : S 0=G d := by simp [S,start]
    linarith only [eq,a,b]
  have a := half 0 (by simp)
  have b := half H (by simp)
  simp only [add_zero] at a
  rw [show H+H=chordPrefix f N N from add_halves _] at b
  dsimp only
  change _+_=_
  obtain ⟨z,end'⟩ := sweep_endpoints f N hp
  change G 0=0 at z
  change G (chordPrefix f N N)=_ at end'
  change (∑ j : Fin n,wedge (cart (F (s j.castSucc))) (cart (F (s j.succ))))+
    (∑ j : Fin n,wedge (cart (F (s j.castSucc+H))) (cart (F (s j.succ+H))))=_
  rw [a,b,z,end']; ring

end HalvingMidpoints

namespace HalvingMidpoints
open OMA.S_mo_453030 Set Real Filter MeasureTheory
open scoped Topology

/-- The edge directions of boundary samples have nondecreasing real angle
lifts in cyclic order. Flat sides may have equal successive directions. -/
theorem radial_mesh_directions {K : Set E} (cv : Convex ℝ K) (c : E) (ci : c∈interior K)
    (N : ℕ) (hn : 0<N) (p : ℕ → E) (a r : ℕ → ℝ)
    (closed : p N=p 0) (turn : a N=a 0+2*π)
    (front : ∀ i≤N,p i∈frontier K) (rad : ∀ i≤N,p i=c+r i • radialDirection (a i))
    (pos : ∀ i≤N,0<r i) (increase : ∀ i<N,a i<a (i+1))
    (gap : ∀ i<N,a (i+1)-a i<π) :
    ∃ θ : Fin N → ℝ, Monotone θ ∧
      θ ⟨N-1,by omega⟩ ≤ θ ⟨0,hn⟩+2*π ∧
      (∀ i : Fin N,a (i.val+1)<θ i ∧ θ i<a i.val+π ∧ 0<dist (p i.val) (p (i.val+1)) ∧
        p (i.val+1)-p i.val=dist (p i.val) (p (i.val+1)) • radialDirection (θ i)) ∧
      ∀ i<N,∀ j≤N,0≤cross (p i) (p (i+1)) (p j) := by
  have mono {i j : ℕ} (ij : i≤j) (jn : j≤N) : a i≤a j := by
    induction j,ij using Nat.le_induction with
    | base => exact le_rfl
    | succ k _ h => exact (h (by omega)).trans (increase k (by omega)).le
  have spt (i : ℕ) (hi : i<N) (j : ℕ) (hj : j≤N) : 0≤cross (p i) (p (i+1)) (p j) := by
    have ni := Nat.succ_le_of_lt hi
    apply ordered_radial_support cv ci (front i hi.le) (front _ ni) (frontier_subset_closure (front j hj))
      (rad i hi.le) (rad _ ni) (rad j hj) (pos i hi.le) (pos _ ni) (pos j hj) (increase i hi) (gap i hi)
    rcases le_or_gt (i+1) j with ij|ji
    · exact Or.inl ⟨mono ij hj,by linarith only [mono hj le_rfl,mono (Nat.zero_le i) hi.le,turn]⟩
    · exact Or.inr ⟨by linarith only [mono ni le_rfl,mono (Nat.zero_le j) hj,turn],mono (by omega) hi.le⟩
  have ang (i : Fin N) := chord_direction (rad i i.2.le) (rad _ i.2) (pos i i.2.le) (pos _ i.2)
    (increase _ i.2) (gap _ i.2)
  choose θ low high distPos edge' using ang
  have sorted : Monotone θ := by
    obtain ⟨m,eq⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
    subst N
    apply Fin.monotone_iff_le_succ.mpr
    intro j
    let i := j.castSucc
    let k := j.succ
    exact directions_ordered (increase _ i.2) (increase _ k.2) (high i) (low k)
      (edge' i) (edge' k) (distPos i) (distPos k) (spt i i.2 _ k.2)
  let last : Fin N := ⟨N-1,by omega⟩
  let first : Fin N := ⟨0,hn⟩
  have en : last.val+1=N := by dsimp [last]; omega
  have wrap : θ last≤θ first+2*π := by
    have ev : p 1-p N=dist (p N) (p 1) • radialDirection (θ first+2*π) := by
      rw [closed]
      have dir : radialDirection (θ first+2*π)=radialDirection (θ first) := by
        ext k
        have two : k=0 ∨ k=1 := by omega
        rcases two with rfl|rfl <;> simp only [(radialDirection_coords _).1,(radialDirection_coords _).2,
          cos_add_two_pi,sin_add_two_pi]
      rw [dir]; exact edge' first
    have eLast : p N-p last=dist (p last) (p N) • radialDirection (θ last) := by simpa only [Nat.succ_eq_add_one,en] using edge' last
    have inc := increase _ last.2
    rw [en] at inc
    have inc' := increase 0 hn
    have lo : a 1+2*π<θ first+2*π := by have e : a 1<θ first := low first; linarith only [e]
    have posLast : 0<dist (p last) (p N) := by simpa only [Nat.succ_eq_add_one,en] using distPos last
    have posFirst : 0<dist (p N) (p 1) := by rw [closed]; exact distPos first
    have sp := spt last last.2 1 hn
    rw [en] at sp
    exact directions_ordered inc (show a N<a 1+2*π by linarith only [turn,inc'])
      (high last) lo eLast ev posLast posFirst sp
  exact ⟨θ,sorted,wrap,fun j => ⟨low j,high j,distPos j,edge' j⟩,spt⟩

end HalvingMidpoints

namespace HalvingMidpoints
open OMA.S_mo_453030 Real Set MeasureTheory Matrix
open scoped Pointwise Matrix

private def weightTriangle : Set V :=
  regionBetween (fun _ => 0) (fun t => 1-t) (Ioo 0 1)

private theorem weightTriangle_volume : volume weightTriangle=ENNReal.ofReal (1/2) := by
  have z : Continuous (fun _ : ℝ => (0:ℝ)) := continuous_const
  have l : Continuous (fun x : ℝ => 1-x) := continuous_const.sub continuous_id
  rw [weightTriangle,Measure.volume_eq_prod ℝ ℝ,volume_regionBetween_eq_integral
    (z.integrableOn_Icc.mono_set Ioo_subset_Icc_self) (l.integrableOn_Icc.mono_set Ioo_subset_Icc_self)
    measurableSet_Ioo (fun x hx => sub_nonneg.mpr hx.2.le)]
  congr 1
  change (∫ x in Ioo (0:ℝ) 1,(1-x)-0)=_
  simp only [sub_zero]
  rw [restrict_Ioo_eq_restrict_Ioc,←intervalIntegral.integral_of_le zero_le_one,
    intervalIntegral.integral_sub (continuous_const.intervalIntegrable _ _)
      ((continuous_id' : Continuous (fun x : ℝ => x)).intervalIntegrable _ _),intervalIntegral.integral_const,integral_id]
  norm_num

private noncomputable def fanLinear (v w : V) : V →ₗ[ℝ] V :=
  Matrix.toLin (.finTwoProd ℝ) (.finTwoProd ℝ) !![v.1,w.1;v.2,w.2]

private theorem fanLinear_apply (v w x : V) :
    fanLinear v w x = x.1 • v + x.2 • w := by
  change ((Matrix.toLin (.finTwoProd ℝ) (.finTwoProd ℝ) !![v.1,w.1;v.2,w.2]).toContinuousLinearMap) x=_
  rw [Matrix.toLin_finTwoProd_toContinuousLinearMap]
  ext <;> simp <;> ring

/-- Open triangle using positive barycentric coordinates. Different radial
fan triangles can be packed disjointly even on a body with flat sides. -/
def fanTriangle (c p q : V) : Set V :=
  {x | ∃ s t : ℝ, 0<s ∧ 0<t ∧ s+t<1 ∧ x=c+s • (p-c)+t • (q-c)}

theorem fanTriangle_volume (c p q : V) :
    volume (fanTriangle c p q)=ENNReal.ofReal (abs (wedge (p-c) (q-c))/2) := by
  let L := fanLinear (p-c) (q-c)
  have rep : fanTriangle c p q=c +ᵥ (L '' weightTriangle) := by
    ext x
    rw [mem_vadd_set_iff_neg_vadd_mem]
    constructor
    · rintro ⟨s,t,hs,ht,hst,rfl⟩
      refine ⟨(s,t),⟨⟨hs,by linarith⟩,ht,by linarith⟩,?_⟩
      change fanLinear _ _ (s,t) = -c+(c+s • (p-c)+t • (q-c))
      rw [fanLinear_apply]; dsimp only; abel
    · rintro ⟨⟨s,t⟩,hw,eq⟩
      change s∈Ioo (0:ℝ) 1 ∧ t∈Ioo (0:ℝ) (1-s) at hw
      refine ⟨s,t,hw.1.1,hw.2.1,by linarith only [hw.2.2],?_⟩
      change fanLinear _ _ (s,t) = -c+x at eq
      rw [fanLinear_apply] at eq
      dsimp only at eq; rw [add_assoc,eq]; abel
  have det : LinearMap.det L=wedge (p-c) (q-c) := by
    simp only [L,fanLinear,LinearMap.det_toLin,Matrix.det_fin_two_of,wedge]; ring
  rw [rep,measure_vadd,volume.addHaar_image_linearMap,det,weightTriangle_volume,←ENNReal.ofReal_mul (abs_nonneg _)]
  congr 1; ring

end HalvingMidpoints

namespace HalvingMidpoints
open OMA.S_mo_453030 MeasureTheory Real Set

private theorem cart_volume :
    MeasurePreserving cart volume volume := (volume_preserving_finTwoArrow ℝ).comp (PiLp.volume_preserving_ofLp (Fin 2))

private def cartEquiv : E ≃ᵐ V := (MeasurableEquiv.toLp 2 (Fin 2 → ℝ)).symm.trans MeasurableEquiv.finTwoArrow

def fanCell (c p q : E) : Set E := cart ⁻¹' fanTriangle (cart c) (cart p) (cart q)

theorem fanCell_volume (c p q : E) :
    volume (fanCell c p q)=ENNReal.ofReal (abs (cross c p q)/2) := by
  have mp : MeasurePreserving cartEquiv volume volume := cart_volume
  change volume (cartEquiv ⁻¹' _)=_
  rw [mp.measure_preimage_emb cartEquiv.measurableEmbedding,fanTriangle_volume]
  rfl

private theorem fanCell_weights {c p q x : E} :
    x∈fanCell c p q ↔ ∃ s t : ℝ,0<s ∧ 0<t ∧ s+t<1 ∧ x=c+s • (p-c)+t • (q-c) := by
  constructor
  · rintro ⟨s,t,hs,ht,hst,eq⟩
    refine ⟨s,t,hs,ht,hst,?_⟩
    ext i
    have two : i=0 ∨ i=1 := by omega
    rcases two with rfl|rfl
    · exact congrArg Prod.fst eq
    · exact congrArg Prod.snd eq
  · rintro ⟨s,t,hs,ht,hst,rfl⟩
    exact ⟨s,t,hs,ht,hst,rfl⟩

theorem fanCell_sides {c p q x : E} (d : 0<cross c p q) :
    x ∈ fanCell c p q ↔ 0<cross c x q ∧ 0<cross c p x ∧ cross c x q+cross c p x<cross c p q := by
  rw [fanCell_weights]
  constructor
  · rintro ⟨s,t,hs,ht,hst,rfl⟩
    have e₁ : cross c (c+s • (p-c)+t • (q-c)) q=s*cross c p q := by
      simp only [cross,PiLp.add_apply,PiLp.smul_apply,PiLp.sub_apply,smul_eq_mul]; ring
    have e₂ : cross c p (c+s • (p-c)+t • (q-c))=t*cross c p q := by
      simp only [cross,PiLp.add_apply,PiLp.smul_apply,PiLp.sub_apply,smul_eq_mul]; ring
    rw [e₁,e₂,←add_mul]
    exact ⟨mul_pos hs d,mul_pos ht d,by simpa only [one_mul] using mul_lt_mul_of_pos_right hst d⟩
  · rintro ⟨hs,ht,hst⟩
    refine ⟨_,_,div_pos hs d,div_pos ht d,?_,?_⟩
    · rw [←add_div]; exact (div_lt_one d).mpr hst
    · ext i
      simp only [PiLp.add_apply,PiLp.smul_apply,PiLp.sub_apply,smul_eq_mul]
      linarith only [radial_coordinates c p q x d.ne' i]

theorem fanCell_measurable {c p q : E} (d : 0<cross c p q) : MeasurableSet (fanCell c p q) := by
  have ca : Continuous (fun z : E => cross c z q) := by unfold cross; fun_prop
  have cb : Continuous (fun z : E => cross c p z) := by unfold cross; fun_prop
  rw [show fanCell c p q={z : E | 0<cross c z q}∩({z : E | 0<cross c p z}∩{z : E | cross c z q+cross c p z<cross c p q}) from
    Set.ext (fun _ => fanCell_sides d)]
  exact (isOpen_lt continuous_const ca).measurableSet.inter ((isOpen_lt continuous_const cb).measurableSet.inter
    (isOpen_lt (ca.add cb) continuous_const).measurableSet)

theorem fanCell_subset {K : Set E} (cv : Convex ℝ K) {c p q : E}
    (hc : c∈K) (hp : p∈K) (hq : q∈K) : fanCell c p q ⊆ K := by
  intro x hx
  obtain ⟨s,t,hs,ht,hst,rfl⟩ := fanCell_weights.mp hx
  have positive : 0<s+t := add_pos hs ht
  let w := (s/(s+t)) • p+(t/(s+t)) • q
  have hw : w∈K := cv hp hq (div_nonneg hs.le positive.le) (div_nonneg ht.le positive.le)
    (by rw [←add_div,div_self positive.ne'])
  have mem := cv hc hw (by linarith : 0≤1-(s+t)) positive.le (by ring : 1-(s+t)+(s+t)=1)
  convert mem using 1
  dsimp [w]
  ext i
  simp only [PiLp.add_apply,PiLp.smul_apply,PiLp.sub_apply,smul_eq_mul]
  field_simp [positive.ne']; ring

end HalvingMidpoints

namespace HalvingMidpoints
open OMA.S_mo_453030 Real MeasureTheory Set
open scoped BigOperators

/-- Every interior point of an open fan triangle has a polar argument
strictly between those of its two boundary vertices. -/
private theorem fan_angular_order {c p q x : E} {α β γ r s w A : ℝ}
    (pa : p=c+r • radialDirection α) (qb : q=c+s • radialDirection β)
    (xc : x=c+w • radialDirection γ) (rp : 0<r) (sp : 0<s) (wp : 0≤w)
    (ab : α<β) (short : β-α<π) (aa : A≤α) (bb : β≤A+2*π)
    (phase : γ∈Ico A (A+2*π)) (inside : x∈fanCell c p q) : γ∈Ioo α β := by
  have det : 0<cross c p q := by
    rw [pa,qb,radial_cross]; exact mul_pos (mul_pos rp sp) (sin_pos_of_pos_of_lt_pi (sub_pos.mpr ab) short)
  obtain ⟨hq,hp,_⟩ := (fanCell_sides det).mp inside
  rw [pa,xc,radial_cross] at hp
  rw [xc,qb,radial_cross] at hq
  have sa := pos_of_mul_pos_right hp (mul_nonneg rp.le wp)
  have sb := pos_of_mul_pos_right hq (mul_nonneg wp sp.le)
  have no (lo : β≤γ ∧ γ≤α+2*π) : False := (exterior_sines ab.le lo).elim sa.not_ge sb.not_ge
  constructor
  · by_contra! h
    have e := exterior_sines ab.le (z:=γ+2*π)
      ⟨by linarith only [phase.1,bb],by linarith only [h]⟩
    simp only [show γ+2*π-α=(γ-α)+2*π by ring,show β-(γ+2*π)=(β-γ)-2*π by ring,
      sin_add_two_pi,sin_sub_two_pi] at e
    exact e.elim sa.not_ge sb.not_ge
  · by_contra! h
    exact no ⟨h,by linarith only [phase.2,aa]⟩

/-- Doubled shoelace area of a polygon sampled in radial order around c
is bounded above by twice the actual Lebesgue measure of the convex body. -/
theorem radial_polygon_area_cap {K : Set E} (body : IsConvexBody K) (c : E) (ci : c∈K)
    (N : ℕ) (p : ℕ → E) (α r : ℕ → ℝ) (closed : p N=p 0) (turn : α N=α 0+2*π)
    (mem : ∀ i≤N,p i∈K) (rep : ∀ i≤N,p i=c+r i • radialDirection (α i))
    (pos : ∀ i≤N,0<r i) (increase : ∀ i<N,α i<α (i+1)) (short : ∀ i<N,α (i+1)-α i<π) :
    (∑ i ∈ Finset.range N,wedge (cart (p i)) (cart (p (i+1)))) ≤ 2*(volume K).toReal := by
  let T (i : Fin N) := fanCell c (p i) (p (i.val+1))
  let D (i : Fin N) := cross c (p i) (p (i.val+1))
  have mono {i j : ℕ} (ij : i≤j) (jn : j≤N) : α i≤α j := by
    induction j,ij using Nat.le_induction with
    | base => exact le_rfl
    | succ k _ h => exact (h (by omega)).trans (increase k (by omega)).le
  have dpos (i : Fin N) : 0<D i := by
    dsimp [D]; rw [rep i i.2.le,rep _ i.2,radial_cross]
    exact mul_pos (mul_pos (pos _ i.2.le) (pos _ i.2)) (sin_pos_of_pos_of_lt_pi (sub_pos.mpr (increase _ i.2)) (short _ i.2))
  have meas (i : Fin N) : MeasurableSet (T i) := fanCell_measurable (dpos i)
  have dis : Pairwise (fun i j => Disjoint (T i) (T j)) := by
    intro i j ij
    rw [Set.disjoint_left]
    intro x hx hy
    obtain ⟨γ,phase,coord⟩ := vector_polar_from (x-c) (α 0)
    have eq : x=c+‖x-c‖ • radialDirection γ := by rw [←coord]; abel
    have ang (k : Fin N) (hk : x∈T k) : γ∈Ioo (α k) (α (k.val+1)) :=
      fan_angular_order (rep _ k.2.le) (rep _ k.2) eq (pos _ k.2.le) (pos _ k.2) (norm_nonneg _)
        (increase _ k.2) (short _ k.2) (mono (Nat.zero_le _) k.2.le) (turn ▸ mono k.2 le_rfl) phase hk
    have u := ang i hx
    have v := ang j hy
    rcases lt_or_gt_of_ne ij with l|l
    · exact (lt_asymm u.2 (lt_of_le_of_lt (mono (show i.val+1≤j.val from l) j.2.le) v.1))
    · exact (lt_asymm v.2 (lt_of_le_of_lt (mono (show j.val+1 ≤ i.val from l) i.2.le) u.1))
  have inside : (⋃ i,T i)⊆K := iUnion_subset (fun i => fanCell_subset body.1 ci (mem _ i.2.le) (mem _ i.2))
  have cap := ENNReal.toReal_mono (body.2.1.measure_lt_top.ne) (measure_mono inside : volume (⋃ i,T i)≤volume K)
  rw [measure_iUnion dis meas,tsum_fintype,ENNReal.toReal_sum (fun i _ => ?_)] at cap
  · have val (i : Fin N) : (volume (T i)).toReal=D i/2 := by
      rw [fanCell_volume,abs_of_pos (dpos i),ENNReal.toReal_ofReal (div_nonneg (dpos i).le (by norm_num))]
    simp only [val,←Finset.sum_div] at cap
    let h (i : ℕ) := wedge (cart c) (cart (p i))
    have eq (i : ℕ) : wedge (cart (p i)) (cart (p (i+1))) =
        cross c (p i) (p (i+1))+(h (i+1)-h i) := by simp only [wedge,cart,cross,h]; ring
    rw [Finset.sum_congr rfl (fun i _ => eq i),Finset.sum_add_distrib,Finset.sum_range_sub,
      show h N=h 0 by simp [h,closed],sub_self,add_zero]
    rw [←Fin.sum_univ_eq_sum_range (fun i => cross c (p i) (p (i+1)))]
    change (∑ i,D i)≤_
    linarith only [cap]
  · rw [fanCell_volume]; exact ENNReal.ofReal_ne_top

end HalvingMidpoints

namespace HalvingMidpoints
open OMA.S_mo_453030 Set Real Filter MeasureTheory
open scoped Topology

/-- At a strictly exposed vertex, an incoming and an outgoing edge cannot
have the same oriented direction. Their exposing projections have opposite signs. -/
private theorem exposed_corner {p x y : E} {a b u v : ℝ}
    (hx : inner ℝ p x < inner ℝ p p) (hy : inner ℝ p y < inner ℝ p p)
    (hu : 0<u) (hv : 0<v)
    (incoming : p-x=u • radialDirection a) (outgoing : y-p=v • radialDirection b)
    (wrap : a≤b+2*π) : a<b+2*π := by
  refine lt_of_le_of_ne wrap ?_
  intro eq
  have periodic : radialDirection a=radialDirection b := by
    rw [eq]; unfold radialDirection; rw [Circle.periodic_exp]
  have hin : 0 < inner ℝ p (p-x) := by rw [inner_sub_right]; linarith
  have hout : inner ℝ p (y-p)<0 := by rw [inner_sub_right]; linarith
  rw [incoming,periodic,real_inner_smul_right] at hin
  rw [outgoing,real_inner_smul_right] at hout
  exact (not_lt_of_ge (nonneg_of_mul_nonneg_right hin.le hu)) (neg_of_mul_neg_right hout hv.le)

/-- The actual convex body supplies an ordered mesh with cyclic monotone
tangent angles, positive edge lengths and the supporting-line property at
every sufficiently fine level. Its paired midpoint paths converge uniformly
to a trace that contains the registered midpoint set. -/
theorem registered_oriented_polygons {K : Set E} (body : IsConvexBody K) :
    ∃ (f : ℝ → E) (L : NNReal), 0<L ∧ LipschitzOnWith L f (Icc 0 1) ∧
      f 0=f 1 ∧ f '' Icc 0 1=frontier K ∧
      midCurve K ⊆ halfPeriodTrace f '' Icc 0 (1/2) ∧
      TendstoUniformlyOn (fun N => halfPeriodTrace (inscribedWalk f N)) (halfPeriodTrace f) atTop (Icc 0 (1/2)) ∧
      Tendsto (fun N => chordPrefix f N N) atTop (𝓝 (L:ℝ)) ∧
      ∀ᶠ N : ℕ in atTop, ∃ hn : 0<N, ∃ θ : Fin N → ℝ,
        let p := fun i => f (meshTime N i)
        Monotone θ ∧ θ ⟨N-1,by omega⟩ < θ ⟨0,hn⟩+2*π ∧
        (∀ i : Fin N, 0<dist (p i) (p (i.val+1)) ∧ p (i.val+1)-p i=dist (p i) (p (i.val+1)) • radialDirection (θ i)) ∧
        (∀ i<N, ∀ j≤N,0≤cross (p i) (p (i+1)) (p j)) ∧
        (∑ i ∈ Finset.range N,wedge (cart (p i)) (cart (p (i+1)))) ≤ 2*(volume K).toReal := by
  obtain ⟨z,hz,exposed⟩ := exists_exposed_seam body
  obtain ⟨c,f,L,θ,ρ,ci,lp,lip,seam,image,inj,vol,sm,ct,turn,rep,base⟩ := exists_polar_arclength_chart_at body z hz
  have len : μH[1] (f '' Icc 0 1)=(L:ENNReal) := by rw [image,vol]
  have mid := registered_midCurve_for_chart body f L lp lip seam image inj vol
  have u := uniform_half_period (inscribedWalk_uniform f L lip seam inj len)
  refine ⟨f,L,lp,lip,seam,image,mid,u,mesh_perimeters_tendsto_length f L lip seam inj len,?_⟩
  filter_upwards [eventual_short_angles θ ct,eventually_ge_atTop 1] with N gap hN
  have pos : 0<N := Nat.zero_lt_of_lt hN
  have nz : (0:ℝ)<N := by exact_mod_cast pos
  let p := fun i => f (meshTime N i)
  let a := fun i => θ (meshTime N i)
  let r := fun i => ρ (meshTime N i)
  have origin : meshTime N 0=0 := by simp [meshTime]
  have finish : meshTime N N=1 := by simp [meshTime,pos.ne']
  have closed : p N=p 0 := by simpa only [p,finish,origin] using seam.symm
  have phase : a N=a 0+2*π := by simpa only [a,finish,origin] using turn
  have front (i : ℕ) (ih : i≤N) : p i∈frontier K := image ▸ mem_image_of_mem _ (meshTime_mem ih)
  have inc (i : ℕ) (ih : i<N) : a i<a (i+1) := by
    apply sm (meshTime_mem ih.le) (meshTime_mem (Nat.succ_le_of_lt ih))
    exact div_lt_div_of_pos_right (Nat.cast_lt.mpr (Nat.lt_succ_self _)) nz
  obtain ⟨φ,mono,wrap,all,support⟩ := radial_mesh_directions body.1 c ci N pos p a r closed phase front
    (fun i _ => (rep (meshTime N i)).2) (fun i _ => (rep (meshTime N i)).1) inc gap
  let first : Fin N := ⟨0,pos⟩
  let last : Fin N := ⟨N-1,by omega⟩
  have en : last.val+1=N := by dsimp [last]; omega
  have base' : p 0=z := by simpa only [p,origin] using base
  obtain ⟨lastPos,lastVec⟩ := (all last).2.2
  obtain ⟨firstPos,firstVec⟩ := (all first).2.2
  rw [en,closed,base'] at lastPos lastVec
  change 0<dist (p 0) (p 1) at firstPos
  change p 1-p 0=dist (p 0) (p 1) • radialDirection (φ first) at firstVec
  rw [base'] at firstPos firstVec
  have strict := exposed_corner (exposed _ (front last last.2.le) (dist_pos.mp lastPos))
    (exposed _ (front 1 pos) (dist_pos.mp firstPos).symm) lastPos firstPos lastVec firstVec wrap
  exact ⟨pos,φ,mono,strict,fun i => (all i).2.2,support,
    radial_polygon_area_cap body c (interior_subset ci) N p a r closed phase
      (fun i hi => body.2.1.isClosed.frontier_subset (front i hi))
      (fun i _ => (rep (meshTime N i)).2) (fun i _ => (rep (meshTime N i)).1) inc gap⟩

end HalvingMidpoints

namespace HalvingMidpoints
open OMA.S_mo_453030 Set Real

/-- The half-lap subdivision on an inscribed, counterclockwise convex polygon
provides ordered tangent angles for each pair, equal positive side lengths,
strict separation of the paired angles and exact closure of the full circuit. -/
theorem polygon_paired_boundary_angles (f : ℝ → E) (N : ℕ) (hn : 0<N) (seam : f 0=f 1)
    (per : 0<chordPrefix f N N) (θ : Fin N → ℝ) (cm : Monotone θ)
    (wrap : θ ⟨N-1,by omega⟩ < θ ⟨0,hn⟩+2*π)
    (edge : ∀ i : Fin N,0<dist (f (meshTime N i)) (f (meshTime N (i.val+1))) ∧
      f (meshTime N (i.val+1))-f (meshTime N i)=
      dist (f (meshTime N i)) (f (meshTime N (i.val+1))) • radialDirection (θ i)) :
    let F := polygonWalk f N N
    let H := chordPrefix f N N/2
    ∃ n : ℕ,∃ s : Fin (n+1) → ℝ,∃ a b : Fin n → ℝ,
      let X := fun j => F (s j)
      let Y := fun j => F (s j+H)
      let t := fun i : Fin n => s i.succ-s i.castSucc
      StrictMono s ∧ s 0=0 ∧ s (Fin.last n)=H ∧ Monotone a ∧ Monotone b ∧
      (∀ i j,a i≤b j) ∧ (∀ i j,b i<a j+2*π) ∧ (∀ i,a i<b i ∧ b i<a i+2*π) ∧
      X (Fin.last n)=Y 0 ∧ Y (Fin.last n)=X 0 ∧
      (∀ i,0<t i ∧ X i.succ-X i.castSucc=t i • radialDirection (a i) ∧
        Y i.succ-Y i.castSucc=t i • radialDirection (b i)) ∧
      ((∑ j : Fin n,wedge (cart (X j.castSucc)) (cart (X j.succ)))+
        (∑ j : Fin n,wedge (cart (Y j.castSucc)) (cart (Y j.succ)))=
        ∑ i ∈ Finset.range N,wedge (cart (f (meshTime N i))) (cart (f (meshTime N (i+1))))) ∧
      ∀ (i : Fin n) (d : ℝ),d∈({0,H}:Set ℝ) → ∀ r∈Icc (0:ℝ) 1,
        F ((1-r)*(s i.castSucc+d)+r*(s i.succ+d)) = HalvingMidpoints.edge (F (s i.castSucc+d)) (F (s i.succ+d)) r := by
  obtain ⟨n,s,i,k,sm,start,finish,mi,mk,crossOrder,cells,pieces⟩ := polygon_equal_steps f N per
  let I (j : Fin n) : Fin N := ⟨i j,(pieces j).1⟩
  let J (j : Fin n) : Fin N := ⟨k j,(pieces j).2.1⟩
  let a := θ ∘ I
  let b := θ ∘ J
  let H := chordPrefix f N N/2
  let F := polygonWalk f N N
  let X := fun j => F (s j)
  let Y := fun j => F (s j+H)
  let t := fun j : Fin n => s j.succ-s j.castSucc
  have am : Monotone a := fun j l jl => cm (show I j≤I l from mi jl)
  have bm : Monotone b := fun j l jl => cm (show J j≤J l from mk jl)
  have order' (j l : Fin n) : a j≤b l := cm (show I j≤J l from crossOrder j l)
  have wr (j l : Fin n) : b j<a l+2*π := by
    have mx : J j ≤ ⟨N-1,by omega⟩ := by have := (J j).isLt; change (J j).val ≤ N-1; omega
    have mn : (⟨0,hn⟩ : Fin N)≤I l := Nat.zero_le _
    change θ (J j)<θ (I l)+2*π
    linarith only [cm mx,cm mn,wrap]
  have join : X (Fin.last n)=Y 0 := by simp [X,Y,H,finish,start]
  have end' : Y (Fin.last n)=X 0 := by
    have e : F (chordPrefix f N N)=f 1 := by
      rw [show F (chordPrefix f N N)=_ from polygonWalk_end f N N]; simp [meshTime,hn.ne']
    have o := polygonWalk_vertex f N (Nat.zero_le N)
    have o' : F 0=f 0 := by simpa [chordPrefix,meshTime,F] using o
    simp only [X,Y,H,finish,start,add_halves,e,o']; exact seam.symm
  have positive (j : Fin n) : 0<t j := sub_pos.mpr (sm (Fin.castSucc_lt_succ (i:=j)))
  have hX (j : Fin n) : X j.succ-X j.castSucc=t j • radialDirection (a j) := by
    have h := (pieces j).2.2.2.1
    have dir := edge (I j)
    change _=t j • radialDirection (θ (I j))
    rw [show X j.succ-X j.castSucc=_ from h,dir.2,smul_smul,div_mul_cancel₀ _ dir.1.ne']
  have hY (j : Fin n) : Y j.succ-Y j.castSucc=t j • radialDirection (b j) := by
    have h := (pieces j).2.2.2.2
    have dir := edge (J j)
    change _=t j • radialDirection (θ (J j))
    rw [show Y j.succ-Y j.castSucc=_ from h,dir.2,smul_smul,div_mul_cancel₀ _ dir.1.ne']
  have sep := paired_tangent_separation a b t am bm order' (fun i j => (wr i j).le) positive
    (paired_projection_closes X Y a b t join end' hX hY)
  exact ⟨n,s,a,b,sm,start,finish,am,bm,order',wr,sep,join,end',
    fun j => ⟨positive j,hX j,hY j⟩,subdivision_boundary_sum f N n s (fun j => (edge j).1) sm start finish cells,fun j d hd => ((pieces j).2.2.1 d hd).2⟩

end HalvingMidpoints

namespace HalvingMidpoints
open OMA.S_mo_453030 Real
open scoped BigOperators

theorem cart_midpoint (p q : E) : cart (midpoint ℝ p q)=averageEdge (cart p) (cart q) := by
  ext <;> simp [cart,averageEdge,midpoint_eq_smul_add,invOf_eq_inv] <;> ring

private theorem coord_telescope {n : ℕ} (F : Fin (n+1) → V) :
    (∑ j : Fin n,(F j.succ-F j.castSucc))=F (Fin.last n)-F 0 := by
  rw [Finset.sum_sub_distrib]
  have h := (Fin.sum_univ_succ F).symm.trans (Fin.sum_univ_castSucc F)
  ext
  · have e := congrArg Prod.fst h; simp only [Prod.fst_add] at e; change _-_=_-_; linarith
  · have e := congrArg Prod.snd h; simp only [Prod.snd_add] at e; change _-_=_-_; linarith

theorem cart_edge {n : ℕ} (X : Fin (n+1) → E) (a t : Fin n → ℝ)
    (hX : ∀ i,X i.succ-X i.castSucc=t i • radialDirection (a i)) (i : Fin n) :
    cart (X i.succ)-cart (X i.castSucc)=polarEdge (a i) (t i) := by
  ext
  · simpa [cart,polarEdge,(radialDirection_coords _).1,mul_comm] using
      congrArg (fun z : E => z 0) (hX i)
  · simpa [cart,polarEdge,(radialDirection_coords _).2,mul_comm] using
      congrArg (fun z : E => z 1) (hX i)

theorem cart_paired_closure {n : ℕ} (X Y : Fin (n+1) → E) (a b t : Fin n → ℝ)
    (join : X (Fin.last n)=Y 0) (close : Y (Fin.last n)=X 0)
    (hX : ∀ i,X i.succ-X i.castSucc=t i • radialDirection (a i))
    (hY : ∀ i,Y i.succ-Y i.castSucc=t i • radialDirection (b i)) :
    (∑ j,polarEdge (a j) (t j))+(∑ j,polarEdge (b j) (t j))=0 := by
  simp_rw [←cart_edge X a t hX,←cart_edge Y b t hY]
  rw [coord_telescope (fun j => cart (X j)),coord_telescope (fun j => cart (Y j)),join,close]; abel

theorem cart_paired_difference {x x' y y' : E} {u w : V} (hx : cart x'-cart x=u) (hy : cart y'-cart y=w) :
    cart (midpoint ℝ x' y')-cart (midpoint ℝ x y)=averageEdge u w := by
  rw [cart_midpoint,cart_midpoint,←hx,←hy]; ext <;> dsimp [averageEdge] <;> ring

private theorem mean_polar_edge (a b t : ℝ) :
    averageEdge (polarEdge a t) (polarEdge b t) =
      (t*cos ((b-a)/2)*cos ((a+b)/2),t*cos ((b-a)/2)*sin ((a+b)/2)) := by
  let d := (b-a)/2
  let m := (a+b)/2
  have ca : cos a=cos m*cos d+sin m*sin d := by rw [←cos_sub,show m-d=a by dsimp [d,m]; ring]
  have cb : cos b=cos m*cos d-sin m*sin d := by rw [←cos_add,show m+d=b by dsimp [d,m]; ring]
  have sa : sin a=sin m*cos d-cos m*sin d := by rw [←sin_sub,show m-d=a by dsimp [d,m]; ring]
  have sb : sin b=sin m*cos d+cos m*sin d := by rw [←sin_add,show m+d=b by dsimp [d,m]; ring]
  change ((cos a*t+cos b*t)/2,(sin a*t+sin b*t)/2)=(t*cos d*cos m,t*cos d*sin m)
  rw [ca,cb,sa,sb]; congr 1 <;> ring

/-- A genuinely closed midpoint polygon with monotonically turning
unoriented tangent lines, built from paired polygon boundary data. -/
theorem turning_chain_from_paired {n : ℕ} (hn : 0<n) (X Y : Fin (n+1) → E) (a b t : Fin n → ℝ)
    (am : Monotone a) (bm : Monotone b) (order : ∀ i j,a i≤b j) (wrap : ∀ i j,b i≤a j+2*π)
    (join : X (Fin.last n)=Y 0) (close : Y (Fin.last n)=X 0)
    (hX : ∀ i,X i.succ-X i.castSucc=t i • radialDirection (a i))
    (hY : ∀ i,Y i.succ-Y i.castSucc=t i • radialDirection (b i)) :
    ∃ P : TurningChain,P.n=n ∧ (∀ j : Fin (n+1), P.m j=cart (midpoint ℝ (X j) (Y j))) ∧
      (∀ j : Fin n,P.θ j=(a j+b j)/2) ∧
      (∀ j : Fin n, P.m (j.val+1)-P.m j=averageEdge (polarEdge (a j) (t j)) (polarEdge (b j) (t j))) := by
  let first : Fin n := ⟨0,hn⟩
  let m (k : ℕ) := cart (midpoint ℝ (X ⟨min k n,by omega⟩) (Y ⟨min k n,by omega⟩))
  let θ (k : ℕ) := if h : k<n then (a ⟨k,h⟩+b ⟨k,h⟩)/2 else (a first+b first)/2+π
  have vertex (j : Fin (n+1)) : m j = cart (midpoint ℝ (X j) (Y j)) := by
    simp only [m,min_eq_left (Nat.le_of_lt_succ j.2),Fin.eta]
  have phase (j : Fin n) : θ j=(a j+b j)/2 := by simp [θ,j.2]
  have diff (j : Fin n) : m (j.val+1)-m j=averageEdge (polarEdge (a j) (t j)) (polarEdge (b j) (t j)) := by
    change m j.succ-m j.castSucc=_
    rw [vertex,vertex]
    exact cart_paired_difference (cart_edge X a t hX j) (cart_edge Y b t hY j)
  refine ⟨⟨n,m,θ,?_,?_,?_,?_⟩,rfl,vertex,phase,diff⟩
  · change m (Fin.last n)=m (0:Fin (n+1))
    rw [vertex,vertex,join,close,midpoint_comm]
  · simp [θ,hn,first]
  · intro i j ij jn
    by_cases hj : j<n
    · have hi := ij.trans_lt hj
      simp only [θ,dif_pos hi,dif_pos hj]
      have h : (⟨i,hi⟩ : Fin n)≤⟨j,hj⟩ := ij
      linarith only [am h,bm h]
    · by_cases hi : i<n
      · simp only [θ,dif_pos hi,dif_neg hj]
        linarith only [order ⟨i,hi⟩ first,wrap ⟨i,hi⟩ first]
      · simp [θ,hi,hj]
  · intro i hi
    let j : Fin n := ⟨i,hi⟩
    refine ⟨t j*cos ((b j-a j)/2),?_⟩
    change m (j.val+1)=m j+(_*cos (θ j),_*sin (θ j))
    rw [phase,←mean_polar_edge,←diff]
    abel

end HalvingMidpoints

namespace HalvingMidpoints
open OMA.S_mo_453030 Set AffineMap Filter
open scoped Topology

private theorem finite_cells_cover {n : ℕ} (hn : 0<n) (s : Fin (n+1) → ℝ) {H : ℝ}
    (sm : StrictMono s) (start : s 0=0) (finish : s (Fin.last n)=H) {x : ℝ} (hx : x∈Icc 0 H) :
    ∃ j : Fin n,x∈Icc (s j.castSucc) (s j.succ) := by
  rcases eq_or_lt_of_le hx.2 with eq|lt
  · let j : Fin n := ⟨n-1,by omega⟩
    have e : j.succ=Fin.last n := Fin.ext (by dsimp [j]; omega)
    refine ⟨j,?_⟩; rw [e,←finish] at *
    exact ⟨eq ▸ sm.monotone (Fin.le_last _),eq.le⟩
  let v (k : ℕ) := s ⟨min k n,by omega⟩
  have z : v 0=0 := by simpa [v] using start
  have last : v n=H := by simpa [v,Fin.last] using finish
  have reach : ∃ k : ℕ,x<v k := ⟨n,last ▸ lt⟩
  let k := Nat.find reach
  have left : x<v k := Nat.find_spec reach
  have bound : k≤n := Nat.find_min' reach (last ▸ lt)
  have positive : 0<k := by
    by_contra! h; have e : k=0 := by omega
    rw [e,z] at left; linarith [hx.1]
  let j : Fin n := ⟨k-1,by omega⟩
  have vj : v (k-1)=s j.castSucc := by simp [v,j,min_eq_left (show k-1≤n by omega)]
  have vk : v k=s j.succ := by
    apply congrArg s; apply Fin.ext; simp [j,min_eq_left bound]; omega
  refine ⟨j,?_⟩
  rw [←vj,←vk]
  exact ⟨le_of_not_gt (Nat.find_min reach (show k-1<k by omega)),left.le⟩

private theorem midpoint_interpolate (x y z w : E) (r : ℝ) :
    cart (midpoint ℝ (edge x y r) (edge z w r)) =
      lineMap (cart (midpoint ℝ x z)) (cart (midpoint ℝ y w)) r := by
  rw [cart_midpoint,cart_midpoint,cart_midpoint]
  ext <;> dsimp [cart,averageEdge,lineMap_apply,vadd_eq_add,vsub_eq_sub] <;> ring

theorem turning_trace_exact {n : ℕ} (hn : 0<n) (s : Fin (n+1) → ℝ) (F : ℝ → E) (H : ℝ)
    (sm : StrictMono s) (start : s 0=0) (finish : s (Fin.last n)=H)
    (aff : ∀ (j : Fin n) (d : ℝ),d∈({0,H}:Set ℝ) → ∀ r∈Icc (0:ℝ) 1,
      F ((1-r)*(s j.castSucc+d)+r*(s j.succ+d))=edge (F (s j.castSucc+d)) (F (s j.succ+d)) r)
    (P : TurningChain) (size : P.n=n)
    (vertex : ∀ j : Fin (n+1),P.m j=cart (midpoint ℝ (F (s j)) (F (s j+H)))) :
    P.trace=(fun t => cart (midpoint ℝ (F t) (F (t+H)))) '' Icc 0 H := by
  let G (t : ℝ) := cart (midpoint ℝ (F t) (F (t+H)))
  have along (i : Fin n) {r : ℝ} (hr : r∈Icc 0 1) :
      G ((1-r)*s i.castSucc+r*s i.succ) = lineMap (P.m i) (P.m (i.val+1)) r := by
    have a := aff i 0 (by simp) r hr
    simp only [add_zero] at a
    have b := aff i H (by simp) r hr
    rw [show (1-r)*(s i.castSucc+H)+r*(s i.succ+H)=(1-r)*s i.castSucc+r*s i.succ+H by ring] at b
    change _ = lineMap (P.m i.castSucc) (P.m i.succ) r
    rw [vertex,vertex]
    unfold G; rw [a,b,midpoint_interpolate]
  apply Subset.antisymm
  · rintro x ⟨j,hj,seg⟩
    let i : Fin n := ⟨j,size ▸ hj⟩
    rw [segment_eq_image_lineMap] at seg
    obtain ⟨r,hr,rfl⟩ := seg
    have lo : 0 ≤ s i.castSucc := start ▸ sm.monotone (Fin.zero_le _)
    have hi : s i.succ≤H := finish ▸ sm.monotone (Fin.le_last _)
    have ij := sm (Fin.castSucc_lt_succ (i:=i))
    refine ⟨_,⟨?_,?_⟩,along i hr⟩
    · nlinarith [mul_nonneg hr.1 (sub_nonneg.mpr ij.le)]
    · nlinarith [mul_nonneg (sub_nonneg.mpr hr.2) (sub_nonneg.mpr ij.le)]
  · rintro _ ⟨x,hx,rfl⟩
    obtain ⟨i,hi⟩ := finite_cells_cover hn s sm start finish hx
    let a := s i.castSucc
    let b := s i.succ
    have gap : 0<b-a := sub_pos.mpr (sm (Fin.castSucc_lt_succ (i:=i)))
    let r := (x-a)/(b-a)
    have hr : r∈Icc 0 1 := ⟨div_nonneg (sub_nonneg.mpr hi.1) gap.le,
      (div_le_one gap).mpr (sub_le_sub_right hi.2 _)⟩
    have eq : (1-r)*a+r*b=x := by dsimp [r]; field_simp [gap.ne']; ring
    refine ⟨i.val,size ▸ i.isLt,?_⟩
    rw [segment_eq_image_lineMap]
    exact ⟨r,hr,(along i hr).symm.trans (congrArg G eq)⟩

end HalvingMidpoints

namespace HalvingMidpoints
open OMA.S_mo_453030 Real Set Filter
open scoped Topology BigOperators

/-- Boundary edges, their positions on the actual normalized polygon, and
the full set of ordered-angle data for its midpoint turning chain. -/
structure PairedBoundaryModel (P : TurningChain) (F : ℝ → E) (H : ℝ) where
  s : Fin (P.n+1) → ℝ
  a : Fin P.n → ℝ
  b : Fin P.n → ℝ
  increasing : StrictMono s
  start : s 0=0
  finish : s (Fin.last P.n)=H
  firstMono : Monotone a
  secondMono : Monotone b
  firstBeforeSecond : ∀ i j,a i≤b j
  secondBeforeNext : ∀ i j,b i<a j+2*π
  separation : ∀ i,a i<b i ∧ b i<a i+2*π
  angle : ∀ i : Fin P.n,P.θ i=(a i+b i)/2
  closedEdges : (∑ i,polarEdge (a i) (s i.succ-s i.castSucc))+
    (∑ i,polarEdge (b i) (s i.succ-s i.castSucc))=0
  firstEdge : ∀ i : Fin P.n,cart (F (s i.succ))-cart (F (s i.castSucc))=polarEdge (a i) (s i.succ-s i.castSucc)
  secondEdge : ∀ i : Fin P.n,cart (F (s i.succ+H))-cart (F (s i.castSucc+H))=polarEdge (b i) (s i.succ-s i.castSucc)
  midpointVertex : ∀ i : Fin (P.n+1),P.m i=cart (midpoint ℝ (F (s i)) (F (s i+H)))
  midpointEdge : ∀ i : Fin P.n, P.m (i.val+1)-P.m i =
    averageEdge (polarEdge (a i) (s i.succ-s i.castSucc)) (polarEdge (b i) (s i.succ-s i.castSucc))

/-- The two signed boundary sums use vertices of the actual polygon at
the paired subdivision points. -/
noncomputable def PairedBoundaryModel.boundarySum {P : TurningChain} {F : ℝ → E} {H : ℝ} (M : PairedBoundaryModel P F H) : ℝ :=
  (∑ j : Fin P.n,wedge (cart (F (M.s j.castSucc))) (cart (F (M.s j.succ))))+
  (∑ j : Fin P.n,wedge (cart (F (M.s j.castSucc+H))) (cart (F (M.s j.succ+H))))

theorem polygon_turning_model (f : ℝ → E) (N : ℕ) (hn : 0<N) (seam : f 0=f 1)
    (per : 0<chordPrefix f N N) (θ : Fin N → ℝ) (cm : Monotone θ)
    (wrap : θ ⟨N-1,by omega⟩ < θ ⟨0,hn⟩+2*π)
    (dir : ∀ i : Fin N,0<dist (f (meshTime N i)) (f (meshTime N (i.val+1))) ∧
      f (meshTime N (i.val+1))-f (meshTime N i)=
      dist (f (meshTime N i)) (f (meshTime N (i.val+1))) • radialDirection (θ i)) :
    ∃ P : TurningChain,∃ M : PairedBoundaryModel P (polygonWalk f N N) (chordPrefix f N N/2),
      M.boundarySum=(∑ i ∈ Finset.range N,wedge (cart (f (meshTime N i))) (cart (f (meshTime N (i+1))))) ∧
      P.trace=(fun t => cart (halfPeriodTrace (inscribedWalk f N) t)) '' Icc 0 (1/2) := by
  let T := chordPrefix f N N
  let H := T/2
  let F := polygonWalk f N N
  obtain ⟨n,s,a,b,sm,start,finish,am,bm,before,after,sep,join,close,steps,area,aff⟩ :=
    polygon_paired_boundary_angles f N hn seam per θ cm wrap dir
  let X := fun j => F (s j)
  let Y := fun j => F (s j+H)
  let t := fun i : Fin n => s i.succ-s i.castSucc
  have np : 0<n := by
    by_contra! e
    have e' : Fin.last n=(0:Fin (n+1)) := Fin.ext (by simp [Nat.eq_zero_of_le_zero e])
    have sc := finish
    rw [e',start] at sc; linarith
  have hx : ∀ j,X j.succ-X j.castSucc=t j • radialDirection (a j) := fun j => (steps j).2.1
  have hy : ∀ j,Y j.succ-Y j.castSucc=t j • radialDirection (b j) := fun j => (steps j).2.2
  obtain ⟨P,size,v,ang,diff⟩ := turning_chain_from_paired np X Y a b t am bm before (fun i j => (after i j).le) join close hx hy
  subst n
  refine ⟨P,⟨s,a,b,sm,start,finish,am,bm,before,after,sep,ang,
    cart_paired_closure X Y a b t join close hx hy,cart_edge X a t hx,cart_edge Y b t hy,v,diff⟩,area,?_⟩
  rw [turning_trace_exact np s F H sm start finish aff P rfl v]
  apply Subset.antisymm
  · rintro _ ⟨w,hw,rfl⟩
    refine ⟨w/T,⟨div_nonneg hw.1 per.le,(div_le_iff₀ per).mpr (by change w ≤ (1/2)*T; linarith only [show w≤T/2 from hw.2])⟩,?_⟩
    change cart (midpoint ℝ (F (w/T*T)) (F ((w/T+1/2)*T))) = _
    rw [add_mul,div_mul_cancel₀ _ per.ne',show (1/2)*T=H by dsimp [H]; ring]
  · rintro _ ⟨w,hw,rfl⟩
    refine ⟨w*T,⟨mul_nonneg hw.1 per.le,?_⟩,?_⟩
    · change w*T≤T/2
      linarith only [mul_le_mul_of_nonneg_right hw.2 per.le]
    · change _ = cart (midpoint ℝ (F (w*T)) (F ((w+1/2)*T)))
      rw [add_mul,show (1/2)*T=H by dsimp [H]; ring]

/-- Registered perimeter-halving midpoints are contained in a uniform limit
of the traces of finite turning chains satisfying the paired boundary model. -/
theorem registered_turning_approximation {K : Set E} (body : IsConvexBody K) :
    ∃ (f : ℝ → E) (L : NNReal), LipschitzOnWith L f (Icc 0 1) ∧
      Filter.Tendsto (fun N => chordPrefix f N N) atTop (𝓝 (L:ℝ)) ∧ f '' Icc 0 1=frontier K ∧ midCurve K ⊆ halfPeriodTrace f '' Icc 0 (1/2) ∧
      TendstoUniformlyOn (fun N => halfPeriodTrace (inscribedWalk f N)) (halfPeriodTrace f) atTop (Icc 0 (1/2)) ∧
      ∀ᶠ N : ℕ in atTop, ∃ P : TurningChain,
        ∃ M : PairedBoundaryModel P (polygonWalk f N N) (chordPrefix f N N/2),
        M.boundarySum ≤ 2*(MeasureTheory.volume K).toReal ∧
        P.trace=(fun t => cart (halfPeriodTrace (inscribedWalk f N) t)) '' Icc 0 (1/2) := by
  obtain ⟨f,L,lp,lip,seam,image,mid,unif,plen,model⟩ := registered_oriented_polygons body
  refine ⟨f,L,lip,plen,image,mid,unif,?_⟩
  filter_upwards [model,(tendsto_order.mp plen).1 0 lp] with N h p
  obtain ⟨hn,θ,cm,wr,edge,_,cap⟩ := h
  obtain ⟨P,M,eq,tr⟩ := polygon_turning_model f N hn seam p θ cm wr edge
  exact ⟨P,M,eq.trans_le cap,tr⟩

end HalvingMidpoints

namespace HalvingMidpoints
open Real
open scoped BigOperators

private noncomputable def turnMap (u : ℝ) : V →+ V where
  toFun v := (cos u*v.1-sin u*v.2,sin u*v.1+cos u*v.2)
  map_zero' := by simp
  map_add' v w := by ext <;> simp <;> ring

private theorem wedge_turn (u : ℝ) (x y : V) : wedge (turnMap u x) (turnMap u y)=wedge x y := by
  change (cos u*x.1-sin u*x.2)*(sin u*y.1+cos u*y.2)-
    (sin u*x.1+cos u*x.2)*(cos u*y.1-sin u*y.2)=_
  calc
    _ = (sin u^2+cos u^2)*wedge x y := by unfold wedge; ring
    _ = _ := by rw [sin_sq_add_cos_sq,one_mul]

private theorem shoelace_turn {n : ℕ} (u : ℝ) (base : V) (e : Fin n → V) :
    shoelace (turnMap u base) (fun j => turnMap u (e j))=shoelace base e := by
  simp only [shoelace_eq,←map_sum,wedge_turn,orderedWedge]

private theorem polar_turn (u a t : ℝ) : polarEdge (a+u) t=turnMap u (polarEdge a t) := by
  ext <;> dsimp [turnMap,polarEdge] <;> simp only [cos_add,sin_add] <;> ring

private theorem average_turn (u : ℝ) (v w : V) :
    averageEdge (turnMap u v) (turnMap u w)=turnMap u (averageEdge v w) := by
  ext <;> dsimp [turnMap,averageEdge] <;> ring

/-- A common angular origin may be chosen separately on each polygon.
Rotation preserves all three signed shoelace sums. -/
theorem shifted_boundary_bound {n : ℕ} (a b t : Fin n → ℝ) (u : ℝ)
    (hc : ∀ i,-(π/2)<(a i+b i)/2+u ∧ (a i+b i)/2+u<π/2)
    (hd : ∀ i,a i<b i ∧ b i<a i+2*π) (ht : ∀ i,0≤t i)
    (am : Monotone a) (bm : Monotone b)
    (order : ∀ i j,a i≤b j) (wrap : ∀ i j,b i≤a j+2*π)
    (closure : (∑ i,polarEdge (a i) (t i))+(∑ i,polarEdge (b i) (t i))=0)
    (base middle : V) :
    let U := fun i => polarEdge (a i) (t i)
    let W := fun i => polarEdge (b i) (t i)
    0 ≤ shoelace base U+shoelace (base+∑ i,U i) W+16*shoelace middle (fun i => averageEdge (U i) (W i)) := by
  let θ := fun i => (a i+b i)/2+u
  let δ := fun i => (b i-a i)/2
  have first (i) : θ i-δ i=a i+u := by dsimp [θ,δ]; ring
  have second (i) : θ i+δ i=b i+u := by dsimp [θ,δ]; ring
  have closed : (∑ i,polarEdge (θ i-δ i) (t i))+(∑ i,polarEdge (θ i+δ i) (t i))=0 := by
    simp only [first,second,polar_turn,←map_sum,←map_add,closure,map_zero]
  have hb := boundary_signed_bound θ δ t hc (fun i => by
    dsimp [δ]; constructor <;> linarith only [(hd i).1,(hd i).2]) ht
    (fun i j ij => by simp only [first]; linarith only [am ij])
    (fun i j ij => by simp only [second]; linarith only [bm ij])
    (fun i j _ => by rw [first,second]; linarith only [order j i])
    (fun i j _ => by rw [second,first]; linarith only [wrap j i]) closed (turnMap u base) (turnMap u middle)
  dsimp only at hb ⊢
  simp only [first,second,polar_turn,average_turn,←map_sum,←map_add,shoelace_turn] at hb
  exact hb

end HalvingMidpoints

namespace HalvingMidpoints
open OMA.S_mo_453030 Real Set MeasureTheory
open scoped BigOperators

namespace PairedBoundaryModel
variable {P : TurningChain} {F : ℝ → E} {H : ℝ}

private theorem open_chart (M : PairedBoundaryModel P F H) :
    ∃ u : ℝ, ∀ i : Fin P.n, -(π/2) < (M.a i+M.b i)/2+u ∧ (M.a i+M.b i)/2+u < π/2 := by
  have hn : 0 < P.n := by
    by_contra! h
    have w := P.seam
    rw [Nat.eq_zero_of_le_zero h] at w
    linarith only [w,pi_pos]
  let k : Fin P.n := ⟨0,hn⟩
  let l : Fin P.n := ⟨P.n-1,by omega⟩
  let m (j : Fin P.n) := (M.a j+M.b j)/2
  have gap : m l-m k < π := by
    dsimp [m]; linarith only [M.firstBeforeSecond l k,M.secondBeforeNext l k]
  refine ⟨-(m k+m l)/2,?_⟩
  intro i
  have low : k ≤ i := Nat.zero_le _
  have high : i ≤ l := by change i.val ≤ P.n-1; have := i.isLt; omega
  have mi : m k ≤ m i := by dsimp [m]; linarith only [M.firstMono low,M.secondMono low]
  have ma : m i ≤ m l := by dsimp [m]; linarith only [M.firstMono high,M.secondMono high]
  change -(π/2) < m i+_ ∧ m i+_ < π/2
  constructor <;> linarith only [gap,mi,ma]

private theorem finite_shoelace {n : ℕ} (X : Fin (n+1) → V) (e : Fin n → V)
    (steps : ∀ i,X i.succ-X i.castSucc=e i) :
    shoelace (X 0) e = ∑ i : Fin n,wedge (X i.castSucc) (X i.succ) := by
  let m (j : ℕ) := X ⟨min j n,by omega⟩
  have atFin (j : Fin (n+1)) : m j=X j := by simp [m,min_eq_left (Nat.le_of_lt_succ j.2)]
  change shoelace (m 0) e=_
  rw [shoelace_chain m e (fun j => by change e j=m j.succ-m j.castSucc; rw [atFin,atFin,steps])]
  rw [←Fin.sum_univ_eq_sum_range (fun j => wedge (m j) (m (j+1)))]
  exact Finset.sum_congr rfl (fun j _ => by
    change wedge (m j.castSucc) (m j.succ)=_; rw [atFin,atFin])

private theorem finite_sum_edge {n : ℕ} (X : Fin (n+1) → V) :
    (∑ j : Fin n,(X j.succ-X j.castSucc))=X (Fin.last n)-X 0 := by
  rw [Finset.sum_sub_distrib]
  have eq := (Fin.sum_univ_succ X).symm.trans (Fin.sum_univ_castSucc X)
  exact sub_eq_sub_iff_add_eq_add.mpr (by simpa only [add_comm,add_left_comm,add_assoc] using eq)

theorem signed_area_bound (M : PairedBoundaryModel P F H) :
    -16*(∑ j ∈ Finset.range P.n,wedge (P.m j) (P.m (j+1))) ≤ M.boundarySum := by
  let t (i : Fin P.n) := M.s i.succ-M.s i.castSucc
  let U (i : Fin P.n) := polarEdge (M.a i) (t i)
  let W (i : Fin P.n) := polarEdge (M.b i) (t i)
  let X (i : Fin (P.n+1)) := cart (F (M.s i))
  let Y (i : Fin (P.n+1)) := cart (F (M.s i+H))
  obtain ⟨u,hc⟩ := M.open_chart
  have h := shifted_boundary_bound M.a M.b t u hc M.separation
    (fun j => (sub_pos.mpr (M.increasing (Fin.castSucc_lt_succ (i:=j)))).le)
    M.firstMono M.secondMono M.firstBeforeSecond (fun i j => (M.secondBeforeNext i j).le)
    M.closedEdges (X 0) (P.m 0)
  change 0 ≤ shoelace (X 0) U+shoelace (X 0+∑ j,U j) W+16*shoelace (P.m 0) (fun j => averageEdge (U j) (W j)) at h
  have first : ∀ j : Fin P.n,X j.succ-X j.castSucc=U j := M.firstEdge
  have last : X (Fin.last P.n)=Y 0 := by simp [X,Y,M.finish,M.start]
  have join : X 0+(∑ j,U j)=Y 0 := by
    simp_rw [←first,finite_sum_edge]; rw [←last]; abel
  rw [join,finite_shoelace X U first,finite_shoelace Y W M.secondEdge,
    shoelace_chain P.m _ (fun j => (M.midpointEdge j).symm)] at h
  unfold boundarySum
  change _ ≤ (∑ j : Fin P.n,wedge (X j.castSucc) (X j.succ))+
    (∑ j : Fin P.n,wedge (Y j.castSucc) (Y j.succ))
  linarith only [h]

/-- The finite geometric area bound, with a signed boundary area computed
directly from the actual half-perimeter subdivision vertices. -/
theorem enclosed_area_bound (M : PairedBoundaryModel P F H) (R : ℝ) (S : Set V)
    (hs : MeasurableSet S) (inside : S⊆planeDisk R)
    (bounded : ∀ z∈S,Bornology.IsBounded (connectedComponentIn P.traceᶜ z))
    (pivots : ∀ i < P.n,(P.m (i+1)).1^2+(P.m (i+1)).2^2 ≤ R^2) :
    32*(volume S).toReal ≤ M.boundarySum := by
  linarith only [P.bounded_regions_area R S hs inside bounded pivots,M.signed_area_bound]

end PairedBoundaryModel
end HalvingMidpoints

namespace HalvingMidpoints
open OMA.S_mo_453030 Real Set Filter
open scoped BigOperators Topology

namespace TurningChain
noncomputable def stepSize (P : TurningChain) (i : ℕ) :=
  along (P.m (i+1)-P.m i) (P.θ i)

noncomputable def chainLength (P : TurningChain) := ∑ i ∈ Finset.range P.n, abs (P.stepSize i)

theorem step_polar (P : TurningChain) {i : ℕ} (hi : i<P.n) :
    P.m (i+1)-P.m i=polarEdge (P.θ i) (P.stepSize i) := by
  obtain ⟨s,hs⟩ := P.edge i hi
  have d : P.m (i+1)-P.m i=(s*cos (P.θ i),s*sin (P.θ i)) := by rw [hs]; abel
  have e : P.stepSize i=s := by
    rw [stepSize,d]; dsimp [along]; linear_combination s*cos_sq_add_sin_sq (P.θ i)
  rw [e,d]; ext <;> dsimp [polarEdge] <;> ring

theorem across_step (P : TurningChain) {i : ℕ} (hi : i<P.n) (φ : ℝ) :
    across (P.m (i+1)) φ-across (P.m i) φ=P.stepSize i*sin (P.θ i-φ) := by
  calc
    _ = across (P.m (i+1)-P.m i) φ := by dsimp [across]; ring
    _ = _ := by rw [P.step_polar hi]; dsimp [across,polarEdge]; rw [sin_sub]; ring

theorem chainLength_nonneg (P : TurningChain) : 0≤P.chainLength :=
  Finset.sum_nonneg (fun _ _ => abs_nonneg _)

end TurningChain

theorem PairedBoundaryModel.chainLength_le {P : TurningChain} {F : ℝ → E} {H : ℝ}
    (M : PairedBoundaryModel P F H) : P.chainLength ≤ H := by
  let t (i : Fin P.n) := M.s i.succ-M.s i.castSucc
  have tpos (i) : 0<t i := sub_pos.mpr (M.increasing (Fin.castSucc_lt_succ (i:=i)))
  have bound (i : Fin P.n) : abs (P.stepSize i)≤t i := by
    have scalar (a θ t : ℝ) : along (polarEdge a t) θ=t*cos (a-θ) := by
      dsimp [along,polarEdge]; rw [cos_sub]; ring
    have avg (x y : V) (θ : ℝ) : along (averageEdge x y) θ=(along x θ+along y θ)/2 := by
      dsimp [along,averageEdge]; ring
    rw [TurningChain.stepSize,M.midpointEdge,avg,scalar,scalar]
    change |(t i*cos _+t i*cos _)/2|≤t i
    rw [abs_le]
    constructor <;> nlinarith only [mul_le_mul_of_nonneg_left (cos_le_one (M.a i-P.θ i)) (tpos i).le,
      mul_le_mul_of_nonneg_left (cos_le_one (M.b i-P.θ i)) (tpos i).le,
      mul_le_mul_of_nonneg_left (neg_one_le_cos (M.a i-P.θ i)) (tpos i).le,
      mul_le_mul_of_nonneg_left (neg_one_le_cos (M.b i-P.θ i)) (tpos i).le]
  rw [TurningChain.chainLength,←Fin.sum_univ_eq_sum_range (fun i => abs (P.stepSize i))]
  refine (Finset.sum_le_sum (fun i _ => bound i)).trans_eq ?_
  simp only [t,Finset.sum_sub_distrib]
  have eq := (Fin.sum_univ_succ M.s).symm.trans (Fin.sum_univ_castSucc M.s)
  rw [M.start,M.finish] at eq; linarith

end HalvingMidpoints

namespace HalvingMidpoints
open Real MeasureTheory Set Filter
open scoped BigOperators Topology Classical

namespace TurningChain

theorem measurable_count (P : TurningChain) (R : ℝ) : Measurable (P.count R) := by
  have eq : P.count R = fun z => ∑ i ∈ Finset.range P.n,
      (P.sectors R i).indicator (fun _ => (1:ℕ)) z := by
    ext z
    simp [count,Set.indicator_apply, Finset.sum_boole]
  rw [eq]
  exact Finset.measurable_fun_sum _ (fun i hi =>
    measurable_const.indicator (P.sector_measurable R i (Finset.mem_range.mp hi)))

def highIncidence (P : TurningChain) (R : ℝ) := planeDisk R ∩ {z | 3≤P.count R z}

theorem highIncidence_measurable (P : TurningChain) (R : ℝ) : MeasurableSet (P.highIncidence R) :=
  (planeDisk_measurable R).inter (measurableSet_le measurable_const (P.measurable_count R))

/-- Entire area of the points in three or more sectors, including any
incidences outside the bounded components. -/
theorem highIncidence_area (P : TurningChain) (R : ℝ)
    (hR : ∀ i<P.n,(P.m (i+1)).1^2+(P.m (i+1)).2^2 ≤ R^2) :
    2*(volume (P.highIncidence R)).toReal ≤ -(∑ i ∈ Finset.range P.n,wedge (P.m i) (P.m (i+1))) :=
  P.triple_incidence_area R _ (P.highIncidence_measurable R) inter_subset_left
    (.of_forall (fun _ h => h.2)) hR

end TurningChain

/-- A uniform area bound passes to all points that eventually belong to the
approximating sets. Neither the sets nor their components need to be nested. -/
theorem volume_eventual_subset {S : Set V} {H : ℕ → Set V} {bound : ENNReal}
    (eventual : ∀ᵐ z ∂volume, z ∈ S → ∀ᶠ n in atTop, z ∈ H n)
    (cap : ∀ n,volume (H n) ≤ bound) : volume S ≤ bound := by
  let F (n : ℕ) : Set V := {z | ∀ k≥n,z ∈ H k}
  have mono : Monotone F := fun _ _ hn _ hz k hk => hz k (hn.trans hk)
  have into : S ≤ᵐ[volume] ⋃ n,F n := by
    filter_upwards [eventual] with z hz
    intro h
    obtain ⟨n,hn⟩ := eventually_atTop.1 (hz h)
    exact mem_iUnion.mpr ⟨n,hn⟩
  refine (measure_mono_ae into).trans ?_
  rw [mono.measure_iUnion]
  exact iSup_le fun n => (measure_mono (fun z (h : z ∈ F n) => h n le_rfl)).trans (cap n)

/-- Passage of the signed estimates to the filled limiting trace, once
almost-everywhere eventual triple incidence on that set is established.
The area upper bound for the inscribed polygons is expressed in doubled
shoelace units. -/
theorem limit_area_of_eventual_incidence (P : ℕ → TurningChain) (R B : ℝ)
    (nonneg : 0≤B) (S : Set V) (inside : S ⊆ planeDisk R)
    (eventual : ∀ᵐ z ∂volume, z ∈ S → ∀ᶠ n in atTop,3≤(P n).count R z)
    (pivots : ∀ n, ∀ i<(P n).n, ((P n).m (i+1)).1^2+((P n).m (i+1)).2^2≤R^2)
    (cap : ∀ n, -16*(∑ i ∈ Finset.range (P n).n, wedge ((P n).m i) ((P n).m (i+1))) ≤ B) :
    32*(volume S).toReal ≤ B := by
  have cover : ∀ᵐ z ∂volume,z ∈ S → ∀ᶠ n in atTop,z ∈ (P n).highIncidence R := by
    filter_upwards [eventual] with z hz
    intro hs
    exact (hz hs).mono (fun n hn => ⟨inside hs,hn⟩)
  have non : 0 ≤ B/32 := by positivity
  have bound (n) : volume ((P n).highIncidence R) ≤ ENNReal.ofReal (B/32) := by
    have fin : volume ((P n).highIncidence R) ≠ ⊤ :=
      ne_top_of_le_ne_top (by rw [planeDisk_volume]; exact ENNReal.ofReal_ne_top) (measure_mono inter_subset_left)
    apply (ENNReal.le_ofReal_iff_toReal_le fin non).mpr
    linarith only [(P n).highIncidence_area R (pivots n), cap n]
  have lim := ENNReal.toReal_le_of_le_ofReal non (volume_eventual_subset cover bound)
  linarith only [lim]

end HalvingMidpoints

namespace HalvingMidpoints
open OMA.S_mo_453030 Real Set MeasureTheory Filter AffineMap
open scoped Topology

private theorem polygonWalk_mem {K : Set E} (cv : Convex ℝ K) (f : ℝ → E) (N : ℕ)
    (k : ℕ) (verts : ∀ i≤k,f (meshTime N i)∈K) {t : ℝ}
    (ht : t∈Icc 0 (chordPrefix f N k)) : polygonWalk f N k t∈K := by
  induction k with
  | zero => exact verts 0 le_rfl
  | succ k ih =>
    let p := f (meshTime N k)
    let q := f (meshTime N (k+1))
    let B := chordPrefix f N k
    have end' : chordPrefix f N (k+1)=B+dist p q := Finset.sum_range_succ _ _
    change (if t≤B then polygonWalk f N k t else chordLine p q B t)∈K
    split_ifs with h
    · exact ih (fun j hj => verts j (Nat.le_succ_of_le hj)) ⟨ht.1,h⟩
    · have ub := ht.2; rw [end'] at ub
      have dp : 0<dist p q := by linarith
      apply cv.segment_subset (verts _ (Nat.le_succ _)) (verts _ le_rfl)
      apply lineMap_mem_segment
      exact ⟨div_nonneg (by linarith) dp.le,(div_le_one dp).mpr (by linarith)⟩

private theorem trace_in_body {K : Set E} (body : IsConvexBody K) {f : ℝ → E}
    (image : f '' Icc 0 1=frontier K) (N : ℕ) :
    (fun t => cart (halfPeriodTrace (inscribedWalk f N) t)) '' Icc 0 (1/2) ⊆ cart '' K := by
  let T := chordPrefix f N N
  have non : 0≤T := Finset.sum_nonneg (fun _ _ => dist_nonneg)
  have verts (i) (h : i≤N) : f (meshTime N i)∈K :=
    body.2.1.isClosed.frontier_subset (image ▸ mem_image_of_mem _ (meshTime_mem h))
  have inside (t : ℝ) (ht : t∈Icc 0 1) : inscribedWalk f N t∈K :=
    polygonWalk_mem body.1 f N N verts ⟨mul_nonneg ht.1 non,
      by simpa only [one_mul] using mul_le_mul_of_nonneg_right ht.2 non⟩
  rintro _ ⟨t,ht,rfl⟩
  exact mem_image_of_mem cart (body.1.midpoint_mem
    (inside t ⟨ht.1,by linarith [ht.2]⟩)
    (inside (t+1/2) ⟨by linarith [ht.1],by linarith [ht.2]⟩))

/-- For each actual convex body there is one uniformly convergent family of
inscribed midpoint paths. In any common disk containing the body, almost every
point in a bounded component of a finite path lies in its triple-incidence
region, and the whole such region has measure at most one sixteenth of the
body. The trace/area comparison for the limiting path is a separate step. -/
theorem registered_finite_area {K : Set E} (body : IsConvexBody K) :
    ∃ (f : ℝ → E) (L : NNReal) (R : ℝ), LipschitzOnWith L f (Icc 0 1) ∧ f '' Icc 0 1=frontier K ∧ cart '' K ⊆ planeDisk R ∧
      midCurve K ⊆ halfPeriodTrace f '' Icc 0 (1/2) ∧
      TendstoUniformlyOn (fun N => halfPeriodTrace (inscribedWalk f N)) (halfPeriodTrace f) atTop (Icc 0 (1/2)) ∧
      ∀ᶠ N : ℕ in atTop, ∃ P : TurningChain,
        P.trace=(fun t => cart (halfPeriodTrace (inscribedWalk f N) t)) '' Icc 0 (1/2) ∧
        P.chainLength ≤ (L:ℝ)+1 ∧ P.trace ⊆ cart '' K ∧
        (∀ i<P.n,(P.m (i+1)).1^2+(P.m (i+1)).2^2≤R^2) ∧
        16*volume (P.highIncidence R) ≤ volume K ∧
        ∀ S : Set V,MeasurableSet S → S⊆planeDisk R →
          (∀ z∈S,Bornology.IsBounded (connectedComponentIn P.traceᶜ z)) → 16*volume S ≤ volume K := by
  obtain ⟨f,L,lip,plen,image,mid,conv,models⟩ := registered_turning_approximation body
  obtain ⟨R,hr⟩ := body.2.1.isBounded.exists_norm_le
  have cover : cart '' K⊆planeDisk R := by
    rintro _ ⟨x,hx,rfl⟩
    have sq := sq_le_sq' (by linarith [norm_nonneg x,hr x hx] : -R≤‖x‖) (hr x hx)
    change x 0^2+x 1^2≤R^2
    simpa only [EuclideanSpace.real_norm_sq_eq,Fin.sum_univ_two] using sq
  refine ⟨f,L,R,lip,image,cover,mid,conv,?_⟩
  filter_upwards [models,(tendsto_order.mp plen).2 ((L:ℝ)+1) (by linarith)] with N hm perimeter
  obtain ⟨P,M,cap,trace⟩ := hm
  have sub := trace ▸ trace_in_body body image N
  have piv (i) (hi : i<P.n) : P.m (i+1)∈planeDisk R :=
    cover (sub (show P.m (i+1)∈P.trace from ⟨i,hi,right_mem_segment ..⟩))
  have convert_bound (S : Set V) (inside : S⊆planeDisk R) (h : 32*(volume S).toReal≤M.boundarySum) :
      16*volume S ≤ volume K := by
    have fin : volume S≠⊤ := ne_top_of_le_ne_top (by rw [planeDisk_volume]; exact ENNReal.ofReal_ne_top) (measure_mono inside)
    apply (ENNReal.toReal_le_toReal (ENNReal.mul_ne_top (by norm_num) fin) body.2.1.measure_lt_top.ne).mp
    rw [ENNReal.toReal_mul]; norm_num; linarith only [h,cap]
  have len := M.chainLength_le
  have ln := L.2
  refine ⟨P,trace,(by linarith only [len,perimeter,ln]),sub,piv,convert_bound _ inter_subset_left ?_,?_⟩
  · linarith only [P.highIncidence_area R piv,M.signed_area_bound]
  · intro S hs inside bounded
    exact convert_bound S inside (M.enclosed_area_bound R S hs inside bounded piv)

end HalvingMidpoints

namespace HalvingMidpoints.TurningChain
open Real Set

private theorem sine_on_short_interval {φ ψ w : ℝ} (hφ : φ ≤ w) (hψ : w≤ψ) (gap : ψ-φ≤π/2) :
    |sin (w-φ)| ≤ |sin (ψ-φ)| ∧ |sin (w-ψ)| ≤ |sin (φ-ψ)| := by
  have aux {a b : ℝ} (an : 0 ≤ a) (ab : a ≤ b) (bp : b≤π/2) : |sin a|≤|sin b| := by
    rw [abs_of_nonneg (sin_nonneg_of_nonneg_of_le_pi an (by linarith [pi_pos])),
      abs_of_nonneg (sin_nonneg_of_nonneg_of_le_pi (an.trans ab) (by linarith [pi_pos]))]
    exact sin_le_sin_of_le_of_le_pi_div_two (by linarith [pi_pos]) bp ab
  constructor
  · exact aux (sub_nonneg.mpr hφ) (by linarith) gap
  · have h := aux (sub_nonneg.mpr hψ) (by linarith only [hφ] : ψ-w≤ψ-φ) gap
    simpa only [show w-ψ= -(ψ-w) by ring,show φ-ψ= -(ψ-φ) by ring,sin_neg,abs_neg] using h

/-- Between a sector pivot and any chosen edge there are two routes on the
closed midpoint chain. One route stays as close to the pivot direction
in transverse speed as the chosen edge, including routes across the seam. -/
theorem short_angular_route (P : HalvingMidpoints.TurningChain) (k j : ℕ) (hk : k < P.n) (hj : j < P.n)
    (φ : ℝ) (hφ : φ∈Icc (P.θ k) (P.θ (k+1))) :
    let a := min (k+1) j
    let b := max (k+1) j
    (∀ i, a ≤ i → i < b → |sin (P.θ i-φ)| ≤ |sin (P.θ j-φ)|) ∨
    (∀ i, i < P.n → (i < a ∨ b ≤ i) → |sin (P.θ i-φ)| ≤ |sin (P.θ j-φ)|) := by
  have order (i l : ℕ) (hi : i ≤ l) (hl : l ≤ P.n) := P.mono i l hi hl
  have shifted (x : ℝ) : |sin ((x+π)-φ)|=|sin (x-φ)| := by rw [show x+π-φ=(x-φ)+π by ring,sin_add_pi,abs_neg]
  have shifted' (x : ℝ) : |sin (x-(φ+π))|=|sin (x-φ)| := by rw [show x-(φ+π)=(x-φ)-π by ring,sin_sub_pi,abs_neg]
  rcases le_or_gt (k+1) j with kj|jk
  · simp only [min_eq_left kj,max_eq_right kj]
    by_cases gap : P.θ j-φ≤π/2
    · left; intro i lo hi
      exact (sine_on_short_interval (hφ.2.trans (order _ _ lo (by omega))) (order _ _ hi.le hj.le) gap).1
    · right; intro i hi h
      have top : φ+π-P.θ j≤π/2 := by linarith only [lt_of_not_ge gap]
      rcases h with before|after
      · have u := sine_on_short_interval
          (show P.θ j ≤ P.θ i+π by linarith only [order j P.n hj.le le_rfl,order 0 i (Nat.zero_le _) hi.le,P.seam])
          (show P.θ i+π≤φ+π by linarith only [order i k (by omega) hk.le,hφ.1]) top
        simpa only [add_sub_add_right_eq_sub,shifted'] using u.2
      · have u := sine_on_short_interval (order j i after hi.le)
          (show P.θ i≤φ+π by linarith only [order i P.n hi.le le_rfl,order 0 k (Nat.zero_le _) hk.le,P.seam,hφ.1]) top
        simpa only [shifted'] using u.2
  · have jk' := jk.le
    simp only [min_eq_right jk',max_eq_left jk']
    by_cases gap : φ-P.θ j≤π/2
    · left; intro i lo hi
      exact (sine_on_short_interval (order j i lo (by omega)) ((order i k (by omega) hk.le).trans hφ.1) gap).2
    · right; intro i hi h
      have top : P.θ j+π-φ≤π/2 := by linarith only [lt_of_not_ge gap]
      rcases h with before|after
      · have u := sine_on_short_interval
          (show φ ≤ P.θ i+π by linarith only [hφ.2,order (k+1) P.n hk le_rfl,order 0 i (Nat.zero_le _) hi.le,P.seam])
          (show P.θ i+π ≤ P.θ j+π by linarith only [order i j before.le hj.le]) top
        simpa only [shifted] using u.1
      · have u := sine_on_short_interval (hφ.2.trans (order (k+1) i after hi.le))
          (show P.θ i ≤ P.θ j+π by linarith only [order i P.n hi.le le_rfl,order 0 j (Nat.zero_le _) hj.le,P.seam]) top
        simpa only [shifted] using u.1

end HalvingMidpoints.TurningChain

namespace HalvingMidpoints.TurningChain
open Real Set
open scoped BigOperators

private def linearArc (P : TurningChain) (a : ℕ) : ℕ → Set V
  | 0 => {P.m a}
  | k+1 => linearArc P a k ∪ segment ℝ (P.m (a+k)) (P.m (a+k+1))

private theorem arc_endpoints (P : TurningChain) (a k : ℕ) :
    P.m a∈linearArc P a k ∧ P.m (a+k)∈linearArc P a k := by
  induction k with
  | zero => simp [linearArc]
  | succ k ih => exact ⟨Or.inl ih.1,Or.inr (right_mem_segment ..)⟩

private theorem arc_connected (P : TurningChain) (a k : ℕ) : IsPreconnected (linearArc P a k) := by
  induction k with
  | zero => exact isPreconnected_singleton
  | succ k ih => exact ih.union _ (arc_endpoints P a k).2 (left_mem_segment ..) (convex_segment ..).isPreconnected

private theorem vertex_in_trace (P : TurningChain) (a : ℕ) (an : a≤P.n) : P.m a∈P.trace := by
  have pos : 0<P.n := by
    by_contra! non
    have h := P.seam
    rw [Nat.eq_zero_of_le_zero non] at h; linarith only [h,pi_pos]
  rcases eq_or_lt_of_le an with rfl|h
  · rw [P.close]; exact ⟨0,pos,left_mem_segment ..⟩
  · exact ⟨a,h,left_mem_segment ..⟩

private theorem arc_in_trace (P : TurningChain) (a k : ℕ) (bn : a+k≤P.n) : linearArc P a k ⊆ P.trace := by
  induction k with
  | zero => exact singleton_subset_iff.mpr (vertex_in_trace P a (by omega))
  | succ k ih => exact union_subset (ih (by omega)) (fun _ hx => ⟨a+k,by omega,hx⟩)

private noncomputable def prefixLength (P : TurningChain) (k : ℕ) :=
  ∑ i ∈ Finset.range k, abs (P.stepSize i)

private theorem prefix_le (P : TurningChain) {i j : ℕ} (ij : i≤j) : prefixLength P i≤prefixLength P j :=
  Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono ij) (fun _ _ _ => abs_nonneg _)

private theorem across_segment {v w x : V} (φ : ℝ) (hx : x∈segment ℝ v w) :
    |across x φ-across v φ|≤|across w φ-across v φ| := by
  obtain ⟨u,t,hu,ht,ut,rfl⟩ := hx
  have eq : across (u • v+t • w) φ-across v φ=t*(across w φ-across v φ) := by
    dsimp [across]
    linear_combination (-(v.1*sin φ)+v.2*cos φ)*ut
  rw [eq,abs_mul,abs_of_nonneg ht]
  exact (mul_le_mul_of_nonneg_right (show t≤1 by linarith) (abs_nonneg _)).trans_eq (one_mul _)

private theorem arc_strip (P : TurningChain) (φ η : ℝ) (positive : 0≤η) (a k : ℕ) (bn : a+k≤P.n)
    (good : ∀ i,a ≤ i → i<a+k → |sin (P.θ i-φ)|≤η) :
    ∀ x∈linearArc P a k,|across x φ-across (P.m a) φ| ≤ (prefixLength P (a+k)-prefixLength P a)*η := by
  induction k with
  | zero => intro x hx; obtain rfl := mem_singleton_iff.mp hx; simp
  | succ k ih =>
    have lower := ih (by omega) (fun i il ih => good i il (by omega))
    have inc : a+k<P.n := by omega
    have step : prefixLength P (a+(k+1))=prefixLength P (a+k)+abs (P.stepSize (a+k)) := Finset.sum_range_succ _ _
    have part := mul_le_mul_of_nonneg_left (good (a+k) (by omega) (by omega)) (abs_nonneg (P.stepSize (a+k)))
    have more := mul_nonneg (abs_nonneg (P.stepSize (a+k))) positive
    intro x hx
    rw [step]
    rcases hx with h|h
    · linarith only [lower x h,more]
    · have tail := across_segment φ h
      rw [P.across_step inc,abs_mul] at tail
      have head := lower _ (arc_endpoints P a k).2
      have tri := abs_sub_le (across x φ) (across (P.m (a+k)) φ) (across (P.m a) φ)
      linarith only [tail,head,part,tri]

/-- A connected portion of the trace from vertex a through b. If each of
its tangent lines has transverse sine at most η, the portion stays within
chainLength*η of the line through its first vertex. -/
theorem straight_arc_strip (P : TurningChain) (φ η : ℝ) (en : 0≤η) (a b : ℕ) (ab : a≤b) (bn : b≤P.n)
    (good : ∀ i,a ≤ i → i<b → |sin (P.θ i-φ)|≤η) :
    ∃ S : Set V, IsPreconnected S ∧ S⊆P.trace ∧ P.m a∈S ∧ P.m b∈S ∧
      ∀ x∈S,|across x φ-across (P.m a) φ|≤P.chainLength*η := by
  have eq : a+(b-a)=b := by omega
  obtain ⟨first,last⟩ := arc_endpoints P a (b-a)
  rw [eq] at last
  refine ⟨_,arc_connected P a (b-a),arc_in_trace P a (b-a) (by omega),first,last,?_⟩
  intro x hx
  have h := arc_strip P φ η en a (b-a) (by omega) (fun i hi hj => good i hi (by omega)) x hx
  rw [eq] at h
  exact h.trans (mul_le_mul_of_nonneg_right
    ((sub_le_self _ (Finset.sum_nonneg (fun _ _ => abs_nonneg _) : 0≤prefixLength P a)).trans (prefix_le P bn)) en)

private def Link (P : TurningChain) (φ : ℝ) (A B : V) (w : ℝ) : Prop :=
  ∃ S : Set V,IsPreconnected S ∧ S⊆P.trace ∧ A∈S ∧ B∈S ∧
    ∀ x∈S,|across x φ-across A φ|≤w

private theorem link_mono {P : TurningChain} {φ w w' : ℝ} {A B : V} (l : Link P φ A B w)
    (h : w≤w') : Link P φ A B w' := by
  obtain ⟨S,co,sub,a,b,strip⟩ := l
  exact ⟨S,co,sub,a,b,fun x hx => (strip x hx).trans h⟩

private theorem link_reverse {P : TurningChain} {φ w : ℝ} {A B : V} (l : Link P φ A B w) :
    Link P φ B A (2*w) := by
  obtain ⟨S,co,sub,a,b,strip⟩ := l
  refine ⟨S,co,sub,b,a,?_⟩
  intro x hx
  have h := abs_sub_le (across x φ) (across A φ) (across B φ)
  rw [abs_sub_comm (across A φ) (across B φ)] at h
  linarith only [h,strip B b,strip x hx]

private theorem link_append {P : TurningChain} {φ u w : ℝ} {A B C : V}
    (l : Link P φ A B u) (r : Link P φ B C w) : Link P φ A C (u+w) := by
  obtain ⟨S,sc,ss,a,b,sh⟩ := l
  obtain ⟨T,tc,ts,b',c,th⟩ := r
  refine ⟨S∪T,sc.union B b b' tc,union_subset ss ts,Or.inl a,Or.inr c,?_⟩
  rintro x (hx|hx)
  · have pos := (abs_nonneg _).trans (th B b')
    linarith only [sh x hx,pos]
  · linarith only [abs_sub_le (across x φ) (across B φ) (across A φ),sh B b,th x hx]

/-- From the pivot of any sector to a point on a chosen edge there is a
connected subtrace whose transverse displacement is at most nine times
the total edge length times the sine of the angle difference. -/
theorem pivot_contact_strip (P : TurningChain) (k j : ℕ) (hk : k<P.n) (hj : j<P.n)
    (φ : ℝ) (hφ : φ∈Icc (P.θ k) (P.θ (k+1))) {y : V} (hy : y∈segment ℝ (P.m j) (P.m (j+1))) :
    ∃ S : Set V,IsPreconnected S ∧ S⊆P.trace ∧ P.m (k+1)∈S ∧ y∈S ∧
      ∀ x∈S,|across x φ-across (P.m (k+1)) φ| ≤ 9*(P.chainLength*|sin (P.θ j-φ)|) := by
  let η := |sin (P.θ j-φ)|
  let L := P.chainLength*η
  have en : 0≤η := abs_nonneg _
  have lp : 0≤L := mul_nonneg P.chainLength_nonneg en
  let a := min (k+1) j
  let b := max (k+1) j
  have ab : a≤b := (min_le_left ..).trans (le_max_left ..)
  have bn : b≤P.n := max_le hk hj.le
  have an := ab.trans bn
  have ablink : Link P φ (P.m a) (P.m b) (4*L) := by
    rcases P.short_angular_route k j hk hj φ hφ with straight|around
    · exact link_mono (straight_arc_strip P φ η en a b ab bn straight) (by linarith only [lp])
    · have start : Link P φ (P.m 0) (P.m a) L := straight_arc_strip P φ η en 0 a (Nat.zero_le _) an
        (fun i _ hi => around i (hi.trans_le an) (Or.inl hi))
      have finish : Link P φ (P.m b) (P.m P.n) L := straight_arc_strip P φ η en b P.n bn le_rfl
        (fun i lo hi => around i hi (Or.inr lo))
      rw [P.close] at finish
      exact link_mono (link_append (link_reverse start) (link_reverse finish)) (by ring_nf; exact le_rfl)
  have route : Link P φ (P.m (k+1)) (P.m j) (8*L) := by
    rcases le_total (k+1) j with h|h
    · simpa only [a,b,min_eq_left h,max_eq_right h] using link_mono ablink (show 4*L≤8*L by linarith only [lp])
    · simpa only [a,b,min_eq_right h,max_eq_left h,show 2*(4*L)=8*L by ring] using link_reverse ablink
  have edge : Link P φ (P.m j) y L := by
    refine ⟨segment ℝ (P.m j) (P.m (j+1)),(convex_segment ..).isPreconnected,
      fun x hx => ⟨j,hj,hx⟩,left_mem_segment ..,hy,?_⟩
    intro x hx
    have step := across_segment φ hx
    rw [P.across_step hj,abs_mul] at step
    apply step.trans
    apply mul_le_mul_of_nonneg_right _ en
    exact Finset.single_le_sum (fun i _ => abs_nonneg (P.stepSize i)) (Finset.mem_range.mpr hj)
  exact link_mono (link_append route edge) (by change 8*L+L≤9*L; linarith)

end HalvingMidpoints.TurningChain

namespace HalvingMidpoints.TurningChain
open Real Set Metric

private theorem sine_clearance {r u w s c : ℝ} (forward : 0<r*u) (co : |c|≤1)
    (h : (u*s-w*c)*(r*s)≤0) : |u| * |s|≤|w| := by
  have positive_case {U W : ℝ} (hu : 0<U) (bound : (U*s-W*c)*s≤0) : |U| * |s|≤|W| := by
    by_cases eq : s=0
    · simp [eq]
    have lhs : U*|s| * |s| ≤ W*c*s := by rw [mul_assoc,←sq,sq_abs]; linarith only [bound]
    have rhs : W*c*s ≤ |W| * |c| * |s| := by simpa only [abs_mul] using le_abs_self (W*c*s)
    have cap := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left co (abs_nonneg W)) (abs_nonneg s)
    rw [mul_one] at cap
    rw [abs_of_pos hu]
    exact le_of_mul_le_mul_right (lhs.trans (rhs.trans cap)) (abs_pos.mpr eq)
  rcases mul_pos_iff.mp forward with ⟨hr,hu⟩|⟨hr,hu⟩
  · apply positive_case hu
    exact nonpos_of_mul_nonpos_right (show r*((u*s-w*c)*s)≤0 by linarith only [h]) hr
  · have cap := positive_case (neg_pos.mpr hu) (W:=-w)
      (nonpos_of_mul_nonpos_right (show (-r)*(((-u)*s-(-w)*c)*s)≤0 by linarith only [h]) (neg_pos.mpr hr))
    simpa only [abs_neg] using cap

private theorem edge_line_at {P : TurningChain} {j : ℕ} (hj : j<P.n) {y : V}
    (hy : y∈segment ℝ (P.m j) (P.m (j+1))) (z : V) :
    lineValue (P.m j) z (P.θ j)=across (z-y) (P.θ j) := by
  obtain ⟨s,hs⟩ := P.edge j hj
  obtain ⟨u,v,_,_,uv,rfl⟩ := hy
  rw [hs]
  dsimp [lineValue,across]
  linear_combination (-((P.m j).1*sin (P.θ j))+(P.m j).2*cos (P.θ j))*uv

private theorem frame_dist {x z : V} (φ : ℝ) (long : along x φ=along z φ) :
    dist x z ≤ |across x φ-across z φ| := by
  let W := across x φ-across z φ
  have a : x.1-z.1= -sin φ*W := by
    dsimp [W,across,along] at *
    linear_combination cos φ*long-(x.1-z.1)*(sin_sq_add_cos_sq φ)
  have b : x.2-z.2=cos φ*W := by
    dsimp [W,across,along] at *
    linear_combination sin φ*long-(x.2-z.2)*(sin_sq_add_cos_sq φ)
  change max (dist x.1 z.1) (dist x.2 z.2)≤|W|
  rw [Real.dist_eq,Real.dist_eq,a,b,abs_mul,abs_mul,abs_neg,max_le_iff]
  exact ⟨by simpa only [one_mul] using mul_le_mul_of_nonneg_right (abs_sin_le_one φ) (abs_nonneg W),
    by simpa only [one_mul] using mul_le_mul_of_nonneg_right (abs_cos_le_one φ) (abs_nonneg W)⟩

/-- A single-incidence escape ray has quantitative clearance from every
forward trace point. A near hit forces the trace near the original test
point, uniformly for polygon families with a common length bound. -/
theorem quantitative_escape (P : TurningChain) (R : ℝ) (z : V) (hz : z∈planeDisk R)
    (piv : ∀ i<P.n,P.m (i+1)∈planeDisk R) (avoid : ∀ i≤P.n,lineValue (P.m i) z (P.θ i)≠0)
    (one : P.count R z=1) :
    ∃ φ r : ℝ, r≠0 ∧ ∀ y∈P.trace,0<r*along (y-z) φ →
      ∃ x∈P.trace, dist x z*|along (y-z) φ| ≤ 9*P.chainLength*|across (y-z) φ| := by
  obtain ⟨k,hk,φ,r,hr,hφ,vec,coherent,_⟩ := P.unique_escape_certificate R z hz piv avoid one
  refine ⟨φ,r,hr,?_⟩
  intro y hy forward
  obtain ⟨j,hj,hit⟩ := hy
  let ψ := P.θ j
  let u := along (y-z) φ
  let w := across (y-z) φ
  have same := coherent j hj
  rw [edge_line_at hj hit z,vec] at same
  have rot : across (z-y) ψ=u*sin (ψ-φ)-w*cos (ψ-φ) := by
    dsimp [u,w,across,along]; rw [sin_sub,cos_sub]
    linear_combination ((y.2-z.2)*cos ψ-(y.1-z.1)*sin ψ)* (sin_sq_add_cos_sq φ)
  have rho : across (r*cos φ,r*sin φ) ψ= -(r*sin (ψ-φ)) := by dsimp [across]; rw [sin_sub]; ring
  change 0≤across (z-y) ψ*across (r*cos φ,r*sin φ) ψ at same
  rw [rot,rho,mul_neg,neg_nonneg] at same
  have angle := sine_clearance forward (abs_cos_le_one (ψ-φ)) same
  obtain ⟨S,sc,sub,base,tip,strip⟩ := P.pivot_contact_strip k j hk hj φ (Ioo_subset_Icc_self hφ) hit
  have long : along z φ-along (P.m (k+1)) φ=r := by
    calc
      _ = along (z-P.m (k+1)) φ := by dsimp [along]; ring
      _ = r := by rw [vec]; dsimp [along]; linear_combination r*cos_sq_add_sin_sq φ
  have transv : across z φ=across (P.m (k+1)) φ := by
    apply sub_eq_zero.mp
    calc
      _ = across (z-P.m (k+1)) φ := by dsimp [across]; ring
      _ = 0 := by rw [vec]; dsimp [across]; ring
  have diff : u=along y φ-along z φ := by dsimp [u,along]; ring
  have ct : Continuous (fun x : V => along x φ) := by unfold along; fun_prop
  have pick : along z φ ∈ (fun x : V => along x φ) '' S := by
    rcases mul_pos_iff.mp forward with ⟨rr,uu⟩|⟨rr,uu⟩
    · apply sc.intermediate_value base tip ct.continuousOn
      exact ⟨by linarith only [long,rr],by linarith only [diff,uu]⟩
    · apply sc.intermediate_value tip base ct.continuousOn
      exact ⟨by linarith only [diff,uu],by linarith only [long,rr]⟩
  obtain ⟨x,xs,xe⟩ := pick
  have d := frame_dist φ xe
  rw [transv] at d
  have cap := mul_le_mul_of_nonneg_right (d.trans (strip x xs)) (abs_nonneg u)
  refine ⟨x,sub xs,?_⟩
  change dist x z*|u| ≤ 9*P.chainLength*|w|
  calc
    _ ≤ (9*(P.chainLength*|sin (ψ-φ)|))*|u| := cap
    _ = (9*P.chainLength)*(|u| * |sin (ψ-φ)|) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left angle (mul_nonneg (by norm_num) P.chainLength_nonneg)

end HalvingMidpoints.TurningChain

namespace HalvingMidpoints
open Real Set Filter MeasureTheory
open scoped Topology

def planeDot (v w : V) := v.1*w.1+v.2*w.2

private theorem escape_cone (P : TurningChain) {R d L : ℝ} (z : V) (hz : z∈planeDisk R)
    (piv : ∀ i < P.n,P.m (i+1)∈planeDisk R) (avoid : ∀ i ≤ P.n,lineValue (P.m i) z (P.θ i)≠0)
    (one : P.count R z=1) (dp : 0 < d) (gap : ∀ x∈P.trace,d ≤ dist x z) (length : P.chainLength ≤ L) :
    ∃ v∈Icc ((-1,-1):V) (1,1), planeDot v v=1 ∧
      ∀ y∈P.trace,d*planeDot v (y-z) ≤ 9*L*abs (wedge v (y-z)) := by
  obtain ⟨φ,r,hr,escape⟩ := P.quantitative_escape R z hz piv avoid one
  let e : V := (cos φ,sin φ)
  have unit : planeDot e e=1 := by dsimp [e,planeDot]; nlinarith only [cos_sq_add_sin_sq φ]
  have eq (v : V) : planeDot e v=along v φ ∧ wedge e v=across v φ := by
    dsimp [e,planeDot,wedge,along,across]; constructor <;> ring
  have negeq (v : V) : planeDot (-e) v= -along v φ ∧ wedge (-e) v= -across v φ := by
    dsimp [e,planeDot,wedge,along,across]; constructor <;> ring
  have positive (y : V) (hy : y∈P.trace) (h : 0 < r*along (y-z) φ) :
      d*abs (along (y-z) φ) ≤ 9*L*abs (across (y-z) φ) := by
    obtain ⟨x,hx,bound⟩ := escape y hy h
    exact (mul_le_mul_of_nonneg_right (gap x hx) (abs_nonneg _)).trans (bound.trans
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left length (by norm_num)) (abs_nonneg _)))
  have lp := P.chainLength_nonneg.trans length
  rcases lt_or_gt_of_ne hr with neg|pos
  · refine ⟨-e,⟨⟨by dsimp [e]; linarith [cos_le_one φ],by dsimp [e]; linarith [sin_le_one φ]⟩,
      ⟨by dsimp [e]; linarith [neg_one_le_cos φ],by dsimp [e]; linarith [neg_one_le_sin φ]⟩⟩,by simpa [planeDot] using unit,?_⟩
    intro y hy
    rw [(negeq _).1,(negeq _).2,abs_neg]
    rcases lt_or_ge (along (y-z) φ) 0 with v|v
    · simpa only [abs_of_neg v] using positive y hy (mul_pos_of_neg_of_neg neg v)
    · exact (mul_nonpos_of_nonneg_of_nonpos dp.le (neg_nonpos.mpr v)).trans (by positivity)
  · refine ⟨e,⟨⟨neg_one_le_cos _,neg_one_le_sin _⟩,⟨cos_le_one _,sin_le_one _⟩⟩,unit,?_⟩
    intro y hy
    rw [(eq _).1,(eq _).2]
    rcases lt_or_ge 0 (along (y-z) φ) with v|v
    · simpa only [abs_of_pos v] using positive y hy (mul_pos pos v)
    · exact (mul_nonpos_of_nonneg_of_nonpos dp.le v).trans (by positivity)

/-- A bounded complementary component of the limiting compact trace cannot
contain a test point with single incidence infinitely often. This uses only
pointwise approximation of each trace point, a uniform separation from the
test point, and a uniform length bound on the finite chains. -/
theorem limiting_triple_incidence (P : ℕ → TurningChain) (M : Set V) (R L d : ℝ) (z : V)
    (hz : z∈planeDisk R) (dp : 0 < d) (outside : z∉M)
    (bounded : Bornology.IsBounded (connectedComponentIn Mᶜ z))
    (piv : ∀ n,∀ i<(P n).n,(P n).m (i+1)∈planeDisk R)
    (avoid : ∀ n,∀ i≤(P n).n,lineValue ((P n).m i) z ((P n).θ i)≠0)
    (length : ∀ n,(P n).chainLength ≤ L)
    (gap : ∀ᶠ n in atTop,∀ x∈(P n).trace,d ≤ dist x z)
    (approx : ∀ y∈M,∃ points : ℕ → V,(∀ n,points n∈(P n).trace) ∧ Tendsto points atTop (𝓝 y)) :
    ∀ᶠ n in atTop,3≤(P n).count R z := by
  by_contra fail
  have freq : ∃ᶠ n in atTop,(P n).count R z<3 := by simpa only [Filter.Frequently,not_lt] using fail
  obtain ⟨k,sk,cert⟩ := extraction_of_frequently_atTop (freq.and_eventually gap)
  have one (n) := (P (k n)).count_odd R z hz (piv _) (avoid _)
  have cones (n : ℕ) := escape_cone (P (k n)) z hz (piv _) (avoid _)
    (show (P (k n)).count R z=1 by have := one n; have := (cert n).1; omega) dp (cert n).2 (length _)
  choose v hv norm support using cones
  obtain ⟨v₀,_,j,sj,cv⟩ := (isCompact_Icc : IsCompact (Icc ((-1,-1):V) (1,1))).tendsto_subseq hv
  have dc : Continuous (fun q : V × V => planeDot q.1 q.2) := by unfold planeDot; fun_prop
  have wc : Continuous (fun q : V × V => wedge q.1 q.2) := by unfold wedge; fun_prop
  have norm₀ : planeDot v₀ v₀=1 := by
    have t := (dc.tendsto _).comp (cv.prodMk_nhds cv)
    change Tendsto (fun n => planeDot (v (j n)) (v (j n))) atTop (𝓝 (planeDot v₀ v₀)) at t
    simp only [norm] at t
    exact (tendsto_nhds_unique tendsto_const_nhds t).symm
  have cap (y : V) (hy : y∈M) :
      d*planeDot v₀ (y-z) ≤ 9*L*abs (wedge v₀ (y-z)) := by
    obtain ⟨p,hp,cp⟩ := approx y hy
    have cy := (cp.comp (sk.tendsto_atTop.comp sj.tendsto_atTop)).sub (tendsto_const_nhds (x:=z))
    apply le_of_tendsto_of_tendsto' ((tendsto_const_nhds (x:=d)).mul ((dc.tendsto _).comp (cv.prodMk_nhds cy)))
      ((tendsto_const_nhds (x:=9*L)).mul (((wc.tendsto _).comp (cv.prodMk_nhds cy)).abs))
    exact fun n => support (j n) _ (hp _)
  have vn : v₀≠0 := by rintro rfl; norm_num [planeDot] at norm₀
  apply (ray_component_unbounded M z v₀ vn _ bounded)
  intro t ht hit
  rcases eq_or_lt_of_le ht with eq|pos
  · subst t; simp at hit; exact outside hit
  · have h := cap _ hit
    rw [add_sub_cancel_left] at h
    have a : planeDot v₀ (t • v₀)=t := by dsimp [planeDot] at *; linear_combination t*norm₀
    have b : wedge v₀ (t • v₀)=0 := by dsimp [wedge]; ring
    rw [a,b,abs_zero,mul_zero] at h; exact (mul_pos dp pos).not_ge h

end HalvingMidpoints

namespace HalvingMidpoints
open OMA.S_mo_453030 Real Set Filter Metric MeasureTheory
open scoped Topology

def filledTrace (M : Set V) : Set V :=
  M ∪ {z | z∉M ∧ Bornology.IsBounded (connectedComponentIn Mᶜ z)}

private theorem cart_distance (x y : E) : dist (cart x) (cart y) ≤ dist x y :=
  max_le (PiLp.dist_apply_le x y 0) (PiLp.dist_apply_le x y 1)

private theorem half_trace_lipschitz {f : ℝ → E} {L : NNReal} (lip : LipschitzOnWith L f (Icc 0 1)) :
    LipschitzOnWith L (fun t => cart (halfPeriodTrace f t)) (Icc 0 (1/2)) := by
  apply LipschitzOnWith.of_dist_le_mul
  intro a ha b hb
  have mem (x : ℝ) (h : x∈Icc 0 (1/2)) : x∈Icc 0 1 ∧ x+1/2∈Icc 0 1 := by
    constructor <;> constructor <;> linarith [h.1,h.2]
  have d := lip.dist_le_mul a (mem _ ha).1 b (mem _ hb).1
  have d' := lip.dist_le_mul _ (mem _ ha).2 _ (mem _ hb).2
  rw [dist_add_right] at d'
  exact (cart_distance _ _).trans ((dist_midpoint_midpoint_le ..).trans (by linarith only [d,d']))

private theorem trace_volume_zero {g : ℝ → V} {L : NNReal} (lip : LipschitzOnWith L g (Icc 0 (1/2))) :
    volume (g '' Icc 0 (1/2))=0 := by
  have ac := Measure.absolutelyContinuous_isAddHaarMeasure (volume : Measure V) (μH[Module.finrank ℝ V])
  have ff : Module.finrank ℝ V=2 := by simp
  rw [ff] at ac
  apply measure_zero_of_dimH_lt (d:=(2:NNReal)) ac
  refine lip.dimH_image_le.trans_lt ((dimH_mono (subset_univ _)).trans_lt ?_)
  rw [Real.dimH_univ]; norm_num

private theorem filled_in_disk {M : Set V} {R : ℝ} (inside : M⊆planeDisk R) : filledTrace M⊆planeDisk R := by
  rintro z (h|⟨_,bounded⟩)
  · exact inside h
  by_contra out
  have far : R^2<z.1^2+z.2^2 := lt_of_not_ge out
  have zn : z≠0 := by rintro rfl; norm_num at far; linarith [sq_nonneg R]
  apply (ray_component_unbounded M z z zn _ bounded)
  intro t ht hit
  have close := inside hit
  change (z.1+t*z.1)^2+(z.2+t*z.2)^2≤R^2 at close
  have non : 0≤z.1^2+z.2^2 := by positivity
  have inc : 1≤(1+t)^2 := by nlinarith [sq_nonneg t]
  nlinarith only [close,far,mul_le_mul_of_nonneg_right inc non]

/-- The union of the limiting midpoint trace and *all* its bounded
complementary components has area at most one sixteenth of the original
convex body's area. The time-parametrized trace contains every registered
perimeter-bisecting midpoint. -/
theorem registered_filled_area {K : Set E} (body : IsConvexBody K) :
    ∃ M : Set V, IsCompact M ∧ IsPreconnected M ∧ M.Nonempty ∧ cart '' midCurve K ⊆ M ∧
      volume M=0 ∧ 16*volume (filledTrace M) ≤ volume K := by
  obtain ⟨f,L,R,lip,image,cover,mid,uniform,models⟩ := registered_finite_area body
  let I : Set ℝ := Icc 0 (1/2)
  let g (t : ℝ) := cart (halfPeriodTrace f t)
  let M := g '' I
  have gl : LipschitzOnWith L g I := half_trace_lipschitz lip
  have mc : IsCompact M := isCompact_Icc.image_of_continuousOn gl.continuousOn
  have pc : IsPreconnected M := isPreconnected_Icc.image _ gl.continuousOn
  have nonempty : M.Nonempty := ⟨_,mem_image_of_mem g (left_mem_Icc.mpr (by norm_num : (0:ℝ)≤1/2))⟩
  have sub : cart '' midCurve K ⊆ M := by
    rintro _ ⟨x,hx,rfl⟩; obtain ⟨t,ht,rfl⟩ := mid hx; exact ⟨t,ht,rfl⟩
  have null : volume M=0 := trace_volume_zero gl
  have bodyMem (t : ℝ) (ht : t∈Icc 0 1) : f t∈K :=
    body.2.1.isClosed.frontier_subset (image ▸ mem_image_of_mem _ ht)
  have disk : M⊆planeDisk R := by
    rintro _ ⟨t,ht,rfl⟩
    apply cover
    exact mem_image_of_mem cart (body.1.midpoint_mem (bodyMem _ ⟨ht.1,by linarith [ht.2]⟩)
      (bodyMem _ ⟨by linarith [ht.1],by linarith [ht.2]⟩))
  obtain ⟨k,sk,hm⟩ := extraction_of_eventually_atTop models
  choose P traces len _ piv areas _ using hm
  let G (n : ℕ) (t : ℝ) := cart (halfPeriodTrace (inscribedWalk f (k n)) t)
  have ug : TendstoUniformlyOn G g atTop I := by
    apply Metric.tendstoUniformlyOn_iff.mpr
    intro ε ep
    filter_upwards [sk.tendsto_atTop.eventually (Metric.tendstoUniformlyOn_iff.mp uniform ε ep)] with n hn
    exact fun t ht => (cart_distance _ _).trans_lt (hn t ht)
  have approx (y : V) (hy : y∈M) : ∃ q : ℕ → V,(∀ n,q n∈(P n).trace) ∧ Tendsto q atTop (𝓝 y) := by
    obtain ⟨t,ht,eq⟩ := hy
    exact ⟨fun n => G n t,fun n => (traces n) ▸ mem_image_of_mem (G n) ht,eq ▸ ug.tendsto_at ht⟩
  have aeAvoid : ∀ᵐ z : V ∂volume, ∀ n i,lineValue ((P n).m i) z ((P n).θ i)≠0 :=
    ae_all_iff.mpr (fun n => ae_all_iff.mpr (fun i => line_ae_avoid _ _))
  have off : ∀ᵐ z : V ∂volume,z∉M := by simpa only [ae_iff,not_not,ofPred_mem_eq] using null
  have eventual : ∀ᵐ z ∂volume,z∈filledTrace M → ∀ᶠ n in atTop,z∈(P n).highIncidence R := by
    filter_upwards [aeAvoid,off] with z avoid outside
    intro hz
    have inside := filled_in_disk disk hz
    have bd := (hz.resolve_left outside).2
    let d := infDist z M/2
    have dp : 0<d := half_pos ((mc.isClosed.notMem_iff_infDist_pos nonempty).mp outside)
    have gap : ∀ᶠ n in atTop,∀ x∈(P n).trace,d≤dist x z := by
      filter_upwards [Metric.tendstoUniformlyOn_iff.mp ug d dp] with n h
      intro x hx
      obtain ⟨t,ht,eq⟩ := (traces n) ▸ hx
      have near := h t ht
      change G n t=x at eq
      rw [eq] at near
      have low := infDist_le_dist_of_mem (x:=z) (show g t∈M from ⟨t,ht,rfl⟩)
      have tri := dist_triangle (g t) x z
      dsimp [d] at near ⊢
      linarith only [low,near,tri,dist_comm (g t) z]
    exact (limiting_triple_incidence P M R ((L:ℝ)+1) d z inside dp outside bd piv
      (fun n i _ => avoid n i) len gap approx).mono (fun n h => ⟨inside,h⟩)
  have divide (s : ENNReal) : s≤volume K/16 ↔ 16*s≤volume K := by
    rw [ENNReal.le_div_iff_mul_le (Or.inl (by norm_num)) (Or.inl (by norm_num)),mul_comm]
  exact ⟨M,mc,pc,nonempty,sub,null,(divide _).mp (volume_eventual_subset eventual
    (fun n => (divide _).mpr (areas n)))⟩

end HalvingMidpoints

namespace HalvingMidpoints
open OMA.S_mo_453030 Set AffineMap
open scoped BigOperators

theorem triangle_independent (a b c : E) (det : cross a b c ≠ 0) :
    AffineIndependent ℝ ![a,b,c] := by
  apply affineIndependent_iff_not_collinear_set.mpr
  intro h
  obtain ⟨v,hv⟩ := (collinear_iff_of_mem (by simp : a ∈ ({a,b,c} : Set E))).mp h
  obtain ⟨r,rb⟩ := hv b (by simp)
  obtain ⟨s,sc⟩ := hv c (by simp)
  apply det
  rw [rb,sc]
  simp [cross,vadd_eq_add]
  ring

theorem basis_frontier_three (v : AffineBasis (Fin 3) ℝ E) :
    frontier (convexHull ℝ (range v)) =
      segment ℝ (v 0) (v 1) ∪ segment ℝ (v 0) (v 2) ∪ segment ℝ (v 1) (v 2) := by
  let K := convexHull ℝ (range v)
  have cl : IsClosed K := (finite_range v).isCompact_convexHull ℝ |>.isClosed
  have side {i j k : Fin 3} (ki : k ≠ i) (kj : k ≠ j) :
      segment ℝ (v i) (v j) ⊆ frontier K := by
    intro x hx
    have hk : x ∈ K := segment_subset_convexHull (mem_range_self i) (mem_range_self j) hx
    apply (mem_frontier_iff_notMem_interior hk).mpr
    rw [segment_eq_image_lineMap] at hx
    obtain ⟨t,_,rfl⟩ := hx
    intro hi
    change _ ∈ interior (convexHull ℝ (range v)) at hi
    rw [v.interior_convexHull] at hi
    have ch := hi k
    rw [apply_lineMap, v.coord_apply_ne ki, v.coord_apply_ne kj, lineMap_same] at ch
    exact lt_irrefl _ ch
  apply Subset.antisymm _ (union_subset (union_subset (side (k:=2) (by decide) (by decide))
    (side (k:=1) (by decide) (by decide))) (side (k:=0) (by decide) (by decide)))
  intro x hx
  have hk : x ∈ K := cl.frontier_subset hx
  have nonneg : ∀ i,0≤v.coord i x := by simpa only [K, v.convexHull_eq_nonneg_coord, mem_ofPred_eq] using hk
  have notall : ¬ ∀ i,0<v.coord i x := by
    intro hh
    apply (mem_frontier_iff_notMem_interior hk).mp hx
    rwa [v.interior_convexHull]
  obtain ⟨i,hi⟩ := not_forall.mp notall
  have iz : v.coord i x=0 := le_antisymm (le_of_not_gt hi) (nonneg i)
  have sw := v.sum_coord_apply_eq_one x
  have sv := v.linear_combination_coord_eq_self x
  simp only [Fin.sum_univ_three] at sw sv
  fin_cases i
  · change v.coord 0 x = 0 at iz
    simp only [iz,zero_smul,zero_add] at sw sv
    exact Or.inr ⟨_,_,nonneg 1,nonneg 2,sw,sv⟩
  · change v.coord 1 x = 0 at iz
    simp only [iz,zero_smul,add_zero] at sw sv
    exact Or.inl (Or.inr ⟨_,_,nonneg 0,nonneg 2,sw,sv⟩)
  · change v.coord 2 x = 0 at iz
    simp only [iz,zero_smul,add_zero] at sw sv
    exact Or.inl (Or.inl ⟨_,_,nonneg 0,nonneg 1,sw,sv⟩)

theorem triangle_frontier (a b c : E) (det : cross a b c ≠ 0) :
    frontier (convexHull ℝ {a,b,c}) = segment ℝ a b ∪ segment ℝ a c ∪ segment ℝ b c := by
  have ind := triangle_independent a b c det
  let v : AffineBasis (Fin 3) ℝ E := ⟨![a,b,c],ind,
    ind.affineSpan_eq_top_iff_card_eq_finrank_add_one.mpr (by simp)⟩
  have r : range v = {a,b,c} := by
    change range ![a,b,c] = _
    simp only [Matrix.range_cons, Matrix.range_empty, singleton_union, insert_empty_eq]
  rw [← r]
  exact basis_frontier_three v

end HalvingMidpoints

namespace HalvingMidpoints
open OMA.S_mo_453030 MeasureTheory Set AffineMap
open scoped Pointwise Topology

noncomputable def quarterMap (o : E) : E ≃ₜ E :=
  (Homeomorph.smulOfNeZero (1/4 : ℝ) (by norm_num)).trans (Homeomorph.addLeft o)

theorem quarterMap_value (o x : E) : quarterMap o x=o+(1/4 : ℝ) • x := rfl

theorem quarterMap_image (o : E) (K : Set E) : quarterMap o '' K = o +ᵥ ((1/4 : ℝ) • K) := by
  change ((fun y : E => o+y) ∘ (fun x : E => (1/4 : ℝ) • x)) '' K = _
  exact (image_image (fun y : E => o+y) (fun x : E => (1/4 : ℝ) • x) K).symm

theorem quarter_volume (o : E) (K : Set E) : 16*volume (quarterMap o '' K)=volume K := by
  rw [quarterMap_image,measure_vadd,Measure.addHaar_smul,← mul_assoc]
  norm_num [ENNReal.ofReal_div_of_pos]
  rw [ENNReal.mul_inv_cancel (by norm_num) (by norm_num),one_mul]

noncomputable def triangleShift (a b c : E) := (1/4:ℝ) • (a+b+c)

theorem quarter_side_on_trace (a b c : E) (K : Set E)
    (fr : frontier K = segment ℝ a b ∪ segment ℝ a c ∪ segment ℝ b c)
    (hab : dist a b=1) (hac : dist a c=1) (hbc : dist b c=1)
    (det : 0<cross a b c) :
    quarterMap (triangleShift a b c) '' segment ℝ b c ⊆ midCurve K := by
  rintro x ⟨v,hv,rfl⟩
  rw [segment_eq_image_lineMap] at hv
  obtain ⟨u,hu,rfl⟩ := hv
  let s := 1-u/2
  let t := (1+u)/2
  have hs : s ∈ Icc (1/2:ℝ) 1 := ⟨by dsimp [s]; linarith [hu.2],by dsimp [s]; linarith [hu.1]⟩
  have ht : t ∈ Icc (1/2:ℝ) 1 := ⟨by dsimp [t]; linarith [hu.1],by dsimp [t]; linarith [hu.2]⟩
  refine ⟨_,_,unit_triangle_bisects a b c K fr hab hac hbc det s t hs ht (by dsimp [s,t]; ring),?_⟩
  ext i
  simp [quarterMap_value,triangleShift,midpoint_eq_smul_add,invOf_eq_inv,edge,lineMap_apply_module,s,t]
  ring

theorem quarter_frontier_on_trace (a b c : E) (hab : dist a b=1) (hac : dist a c=1)
    (hbc : dist b c=1) (d : 0<cross a b c) :
    let K := convexHull ℝ {a,b,c}
    frontier (quarterMap (triangleShift a b c) '' K) ⊆ midCurve K := by
  dsimp only
  have ed := quarter_side_on_trace a b c _ (triangle_frontier a b c d.ne') hab hac hbc d
  have cyc (v w x : E) : ({w,x,v} : Set E)={v,w,x} := by ext; simp; tauto
  have shift (v w x : E) : triangleShift w x v=triangleShift v w x := by simp [triangleShift,add_comm,add_left_comm]
  have db : 0<cross b c a := (cross_cyclic a b c).symm ▸ d
  have dc : 0<cross c a b := (cross_cyclic b c a).symm ▸ db
  have eb := quarter_side_on_trace b c a _ (triangle_frontier b c a db.ne') hbc
    ((dist_comm b a).trans hab) ((dist_comm c a).trans hac) db
  have ec := quarter_side_on_trace c a b _ (triangle_frontier c a b dc.ne') ((dist_comm c a).trans hac)
    ((dist_comm c b).trans hbc) hab dc
  rw [cyc a b c,shift a b c,segment_symm ℝ c a] at eb
  rw [cyc b c a,cyc a b c,shift b c a,shift a b c] at ec
  rw [← Homeomorph.image_frontier,triangle_frontier a b c d.ne',image_union,image_union]
  exact union_subset (union_subset ec eb) ed

/-- The exact registered infimum already gives the sharp lower bound for a
unit equilateral triangle. Every simply connected cover must fill the
quarter-scale triangle whose boundary has just been shown to be traced. -/
theorem equilateral_volume_le (a b c : E) (hab : dist a b=1) (hac : dist a c=1)
    (hbc : dist b c=1) (d : 0<cross a b c) :
    let K := convexHull ℝ {a,b,c}
    volume K ≤ 16*curveArea (midCurve K) := by
  let K := convexHull ℝ {a,b,c}
  let o := triangleShift a b c
  let T := quarterMap o '' K
  have kc : IsCompact K := ((finite_singleton c).insert b |>.insert a).isCompact_convexHull ℝ
  have tc : Convex ℝ T := by
    dsimp only [T]
    rw [quarterMap_image]
    exact ((convex_convexHull ℝ _).smul (1/4:ℝ)).vadd _
  have tb : Bornology.IsBounded T := (kc.image (quarterMap o).continuous).isBounded
  have lower : volume T ≤ curveArea (midCurve K) := by
    apply le_iInf; intro S; apply le_iInf; intro sub; apply le_iInf; intro conn
    exact measure_mono (body_subset_of_frontier_subset tc tb conn
      ((quarter_frontier_on_trace a b c hab hac hbc d).trans sub))
  change volume K ≤ _
  rw [← quarter_volume o K]
  gcongr

end HalvingMidpoints

namespace HalvingMidpoints
open OMA.S_mo_453030 MeasureTheory Set AffineMap

structure UnitBoundary (K : Set E) where
  a : E
  b : E
  c : E
  frontier_eq : frontier K = segment ℝ a b ∪ segment ℝ a c ∪ segment ℝ b c
  ab : dist a b=1
  ac : dist a c=1
  bc : dist b c=1
  pos : 0<cross a b c

namespace UnitBoundary
variable {K : Set E} (T : UnitBoundary K)

def rotate : UnitBoundary K where
  a := T.b
  b := T.c
  c := T.a
  frontier_eq := by
    rw [T.frontier_eq,segment_symm ℝ T.b T.a,segment_symm ℝ T.c T.a]
    ext; simp only [mem_union]; tauto
  ab := T.bc
  ac := (dist_comm ..).trans T.ab
  bc := (dist_comm ..).trans T.ac
  pos := (cross_cyclic ..).symm ▸ T.pos

theorem same_side {p q : E} (bp : Bisects K p q)
    (hp : p ∈ segment ℝ T.a T.b) (hq : q ∈ segment ℝ T.a T.b) : False :=
  triangle_support_not_bisect _ _ _ _ T.frontier_eq T.ab T.ac T.bc T.pos hp hq bp

theorem between_sides {p q : E} (bp : Bisects K p q)
    (hp : p ∈ segment ℝ T.a T.b) (hq : q ∈ segment ℝ T.a T.c) :
    midpoint ℝ p q ∈ quarterMap (triangleShift T.a T.b T.c) '' segment ℝ T.b T.c := by
  rw [segment_eq_image_lineMap] at hp hq
  obtain ⟨s,hs,rfl⟩ := hp
  obtain ⟨t,ht,rfl⟩ := hq
  have as : 0<s := by
    rcases lt_or_eq_of_le hs.1 with h|h
    · exact h
    exfalso
    rw [← h,lineMap_apply_zero] at bp
    apply T.rotate.rotate.same_side bp
    · exact right_mem_segment _ _ _
    · change lineMap T.a T.c t ∈ segment ℝ T.c T.a
      rw [segment_symm ℝ T.c T.a,segment_eq_image_lineMap]
      exact ⟨t,ht,rfl⟩
  have at' : 0<t := by
    rcases lt_or_eq_of_le ht.1 with h|h
    · exact h
    exfalso
    rw [← h,lineMap_apply_zero] at bp
    apply T.same_side bp _ (left_mem_segment _ _ _)
    rw [segment_eq_image_lineMap]
    exact ⟨s,hs,rfl⟩
  have gap : s+t<2 := by
    by_contra! hh
    have so : s=1 := by linarith [hs.2,ht.2]
    have to' : t=1 := by linarith [hs.2,ht.2]
    rw [so,to',lineMap_apply_one,lineMap_apply_one] at bp
    exact T.rotate.same_side bp (left_mem_segment _ _ _) (right_mem_segment _ _ _)
  obtain ⟨u,v⟩ := unit_triangle_cut_lengths T.a T.b T.c K T.frontier_eq T.ab T.ac T.bc T.pos
    s t as at' hs.2 ht.2 gap
  have eq := (ENNReal.ofReal_eq_ofReal_iff (by linarith : 0 ≤ s+t) (by linarith : 0 ≤ 3-s-t)).mp
    (u.symm.trans (bp.2.2.2.trans v))
  let j := 2*t-1
  have hj : j ∈ Icc (0:ℝ) 1 := ⟨by dsimp [j]; linarith [hs.2],by dsimp [j]; linarith [ht.2]⟩
  refine ⟨edge T.b T.c j,?_,?_⟩
  · rw [segment_eq_image_lineMap]
    exact ⟨j,hj,rfl⟩
  · have so : s=3/2-t := by linarith
    rw [so]
    ext i
    simp [edge,lineMap_apply_module,quarterMap_value,triangleShift,midpoint_eq_smul_add,invOf_eq_inv,j]
    ring

theorem mid_subset : midCurve K ⊆ frontier (quarterMap (triangleShift T.a T.b T.c) '' K) := by
  rw [← Homeomorph.image_frontier]
  rintro _ ⟨p,q,bis,rfl⟩
  let S := quarterMap (triangleShift T.a T.b T.c) '' frontier K
  have shifts (a b c : E) : triangleShift b c a=triangleShift a b c :=
    by simp [triangleShift,add_comm,add_left_comm]
  have adj (R : UnitBoundary K) {p q : E} (bh : Bisects K p q)
      (hp : p ∈ segment ℝ R.a R.b) (hq : q ∈ segment ℝ R.c R.a) :
      midpoint ℝ p q ∈ quarterMap (triangleShift R.a R.b R.c) '' frontier K := by
    rw [segment_symm ℝ R.c R.a] at hq
    exact image_mono (R.frontier_eq ▸ (subset_union_right : segment ℝ R.b R.c ⊆
      segment ℝ R.a R.b ∪ segment ℝ R.a R.c ∪ segment ℝ R.b R.c)) (R.between_sides bh hp hq)
  have cycle₁ := shifts T.a T.b T.c
  have cycle₂ := shifts T.b T.c T.a
  have atA {v w : E} (bh : Bisects K v w) (hv : v ∈ segment ℝ T.a T.b) (hw : w ∈ segment ℝ T.c T.a) :
      midpoint ℝ v w ∈ S := adj T bh hv hw
  have atB {v w : E} (bh : Bisects K v w) (hv : v ∈ segment ℝ T.b T.c) (hw : w ∈ segment ℝ T.a T.b) :
      midpoint ℝ v w ∈ S := by simpa only [rotate,cycle₁,S] using adj T.rotate bh hv hw
  have atC {v w : E} (bh : Bisects K v w) (hv : v ∈ segment ℝ T.c T.a) (hw : w ∈ segment ℝ T.b T.c) :
      midpoint ℝ v w ∈ S := by simpa only [rotate,cycle₂,cycle₁,S] using adj T.rotate.rotate bh hv hw
  have hp := bis.1
  have hq := bis.2.1
  rw [T.frontier_eq,segment_symm ℝ T.a T.c] at hp hq
  change midpoint ℝ p q ∈ S
  rcases hp with (pa|pc)|pb <;> rcases hq with (qa|qc)|qb
  · exact (T.same_side bis pa qa).elim
  · exact atA bis pa qc
  · rw [midpoint_comm]; exact atB (bisects_swap bis) qb pa
  · rw [midpoint_comm]; exact atA (bisects_swap bis) qa pc
  · exact (T.rotate.rotate.same_side bis pc qc).elim
  · exact atC bis pc qb
  · exact atB bis pb qa
  · rw [midpoint_comm]; exact atC (bisects_swap bis) qc pb
  · exact (T.rotate.same_side bis pb qb).elim

end UnitBoundary
end HalvingMidpoints

namespace HalvingMidpoints
open OMA.S_mo_453030 MeasureTheory Set
open scoped Pointwise Topology

theorem equilateral_trace (a b c : E) (hab : dist a b=1) (hac : dist a c=1)
    (hbc : dist b c=1) (d : 0<cross a b c) :
    let K := convexHull ℝ {a,b,c}
    midCurve K = frontier (quarterMap (triangleShift a b c) '' K) := by
  let K := convexHull ℝ {a,b,c}
  let T : UnitBoundary K := ⟨a,b,c,triangle_frontier a b c d.ne',hab,hac,hbc,d⟩
  exact Subset.antisymm T.mid_subset (quarter_frontier_on_trace a b c hab hac hbc d)

theorem equilateral_exact (a b c : E) (hab : dist a b=1) (hac : dist a c=1)
    (hbc : dist b c=1) (d : 0<cross a b c) :
    let K := convexHull ℝ {a,b,c}
    16*curveArea (midCurve K) = volume K := by
  let K := convexHull ℝ {a,b,c}
  let o := triangleShift a b c
  let T := quarterMap o '' K
  have kc : IsCompact K := ((finite_singleton c).insert b |>.insert a).isCompact_convexHull ℝ
  have tc : IsCompact T := kc.image (quarterMap o).continuous
  have cv : Convex ℝ T := by
    dsimp only [T]; rw [quarterMap_image]
    exact ((convex_convexHull ℝ _).smul (1/4:ℝ)).vadd _
  have ne : T.Nonempty := (show K.Nonempty from ⟨a,subset_convexHull ℝ _ (by simp)⟩).image _
  change 16*curveArea (midCurve K) = volume K
  rw [equilateral_trace a b c hab hac hbc d]
  have ar : curveArea (frontier T) = volume T :=
    convex_boundary_envelope_volume cv tc.isBounded tc.isClosed ne
  exact (congrArg (fun x => 16*x) ar).trans (quarter_volume o K)

/-- The entire equality clause of MO-453030, with the repository's
Hausdorff lengths, midpoint set, and infimum over simply connected supersets. -/
theorem registered_triangle_sharpness : 16*curveArea (midCurve triangle) = volume triangle := by
  let a : E := !₂[0,0]
  let b : E := !₂[1,0]
  let c : E := !₂[1/2,Real.sqrt 3/2]
  have square := Real.sq_sqrt (by norm_num : (0:ℝ)≤3)
  have hx : (Real.sqrt 3/2)^2=3/4 := by ring_nf; rw [square]; norm_num
  have h (v w : E) (one : (v 0-w 0)^2 + (v 1-w 1)^2=1) : dist v w=1 := by
    rw [EuclideanSpace.dist_eq,Fin.sum_univ_two, Real.dist_eq,Real.dist_eq,sq_abs,sq_abs,one,Real.sqrt_one]
  apply equilateral_exact a b c
  · apply h; norm_num [a,b]
  · apply h; norm_num [a,c]; nlinarith [hx]
  · apply h; norm_num [b,c]; nlinarith [hx]
  · simp [cross,a,b,c]

end HalvingMidpoints

namespace HalvingMidpoints
open OMA.S_mo_453030 Set MeasureTheory

/-- The remaining planar covering statement, specialized to compact connected
sets of area zero. Its conclusion uses the catalogue's allowed supersets. -/
def PlanarCoverBound : Prop :=
  ∀ M : Set V,IsCompact M → IsPreconnected M → M.Nonempty → volume M=0 →
    ∀ ε : NNReal,0<ε → ∃ S : Set V,M ⊆ S ∧ SimplyConnectedSpace S ∧ volume S≤volume (filledTrace M)+ε

/-- The planar covering theorem is sufficient for both clauses of the
registered conjecture, including the original ENNReal infimum. -/
theorem registered_of_planar_cover (cover : PlanarCoverBound) :
    (∀ K : Set E, IsConvexBody K → 16*curveArea (midCurve K) ≤ volume K) ∧
      16*curveArea (midCurve triangle)=volume triangle := by
  refine ⟨?_,registered_triangle_sharpness⟩
  intro K body
  obtain ⟨M,compact,conn,ne,sub,null,cap⟩ := registered_filled_area body
  let e : E ≃ₜ V := (PiLp.homeomorph 2 (fun _ : Fin 2 => ℝ)).trans (Homeomorph.finTwoArrow)
  let m : E ≃ᵐ V := (MeasurableEquiv.toLp 2 (Fin 2 → ℝ)).symm.trans MeasurableEquiv.finTwoArrow
  have mp : MeasurePreserving m volume volume := (volume_preserving_finTwoArrow ℝ).comp (PiLp.volume_preserving_ofLp (Fin 2))
  have cut : curveArea (midCurve K) ≤ volume (filledTrace M) := by
    apply ENNReal.le_of_forall_pos_le_add
    intro ε ep _
    obtain ⟨S,ms,sc,small⟩ := cover M compact conn ne null ε ep
    let T := e ⁻¹' S
    have mt : midCurve K ⊆ T := fun x hx => ms (sub (mem_image_of_mem cart hx))
    have st : IsSimplyConnected T := e.isSimplyConnected_image.mp
      (show IsSimplyConnected (e '' T) by rw [show e '' T=S from e.surjective.image_preimage S]; exact sc)
    have vol : volume T=volume S := mp.measure_preimage_emb m.measurableEmbedding S
    calc
      curveArea (midCurve K) ≤ volume T := iInf_le_of_le T <| iInf_le_of_le mt <| iInf_le _ st
      _ ≤ _ := vol.trans_le small
  exact (mul_le_mul_right (a:=16) cut).trans cap

end HalvingMidpoints

namespace HalvingMidpoints.SquareGrid
open Set Metric Filter MeasureTheory
open scoped Topology

theorem volume_le_solid {h : ℝ} (pos : 0<h) {M B S : Set V} {A : Finset Index}
    (st : State h M B A S) : volume S ≤ volume (solid h A) := by
  have generic : ∀ᵐ x : V ∂volume,∀ k : ℤ,x.1 ≠ (k:ℝ)*h ∧ x.2 ≠ (k:ℝ)*h := by
    apply ae_all_iff.mpr
    intro k
    filter_upwards [line_ae_avoid ((k*h,0):V) (Real.pi/2),line_ae_avoid ((0,k*h):V) 0] with x hx hy
    constructor
    · exact Ne.symm (by simpa [lineValue,across,sub_ne_zero] using hx)
    · simpa [lineValue,across,sub_ne_zero] using hy
  apply measure_mono_ae
  filter_upwards [generic] with x hx
  intro mem
  have lo (t : ℝ) (avoid : ∀ k : ℤ,t ≠ (k:ℝ)*h) : (⌊t/h⌋:ℝ) < t/h := by
    apply lt_of_le_of_ne (Int.floor_le _) 
    intro eq
    exact avoid _ ((div_eq_iff pos.ne').mp eq.symm)
  have interiorCell : x∈core h (gridIndex h x) :=
    ⟨lo _ (fun k => (hx k).1),Int.lt_floor_add_one _,lo _ (fun k => (hx k).2),Int.lt_floor_add_one _⟩
  have live : gridIndex h x∈A := by
    by_contra absent
    exact Set.disjoint_left.mp (st.empty _ absent) mem interiorCell
  exact mem_solid.mpr ⟨_,live,index_cell h x⟩

theorem solid_boxed {h : ℝ} {M B S : Set V} {A : Finset Index} (st : State h M B A S) :
    solid h A ⊆ B := by
  intro x hx
  obtain ⟨i,hi,xi⟩ := mem_solid.mp hx
  exact st.boxed (st.full i hi xi)

theorem excludes_exterior {M B : Set V} (mc : IsCompact M) (ne : M.Nonempty)
    (bd : Bornology.IsBounded B) {z : V} (outside : z∉filledTrace M) :
    ∃ δ : ℝ,0<δ ∧ ∀ h : ℝ,0<h → 2*h<δ → ∀ A : Finset Index,
      Saturated h M A → solid h A ⊆ B → z∉solid h A := by
  have zm : z∈Mᶜ := fun hz => outside (Or.inl hz)
  let D := connectedComponentIn Mᶜ z
  have zD : z∈D := mem_connectedComponentIn zm
  have far : ¬D⊆B := fun incl => outside (Or.inr ⟨zm,bd.subset incl⟩)
  obtain ⟨y,yD,yB⟩ := Set.not_subset.mp far
  have pathConn : IsPathConnected D := (mc.isClosed.isOpen_compl.connectedComponentIn).isConnected_iff_isPathConnected.mp
    ⟨⟨z,zD⟩,isPreconnected_connectedComponentIn⟩
  obtain ⟨p,good⟩ := pathConn.joinedIn z zD y yD
  let C := range p
  have compact : IsCompact C := isCompact_range p.continuous
  have dis : C ⊆ Mᶜ := by
    rintro _ ⟨t,rfl⟩
    exact connectedComponentIn_subset Mᶜ z (good t)
  have start : z∈C := ⟨0,p.source⟩
  have finish : y∈C := ⟨1,p.target⟩
  obtain ⟨w,wC,minimal⟩ := compact.exists_isMinOn ⟨z,start⟩ (continuous_infDist_pt M).continuousOn
  refine ⟨infDist w M,(mc.isClosed.notMem_iff_infDist_pos ne).mp (dis wC),?_⟩
  intro h pos fine A sat boxed hit
  let F := solid h A
  have noFront (x : V) (xc : x∈C) (xf : x∈frontier F) : False := by
    obtain ⟨m,hm,small⟩ := frontier_close pos sat xf
    exact (small.trans_lt fine).not_ge ((minimal xc).trans (infDist_le_dist_of_mem hm))
  have inside (x : V) (xc : x∈C) (xf : x∈F) : x∈interior F := by
    by_contra no
    exact noFront x xc ⟨subset_closure xf,no⟩
  have cov : C⊆interior F ∪ Fᶜ := by
    intro x hx
    by_cases h : x∈F
    · exact Or.inl (inside x hx h)
    · exact Or.inr h
  have connected : IsPreconnected C := isPreconnected_range p.continuous
  obtain ⟨v,_,vi,vc⟩ := connected _ _ isOpen_interior (closed_solid h A).isOpen_compl cov
    ⟨z,start,inside z start hit⟩ ⟨y,finish,fun yf => yB (boxed yf)⟩
  exact vc (interior_subset vi)

end HalvingMidpoints.SquareGrid

namespace HalvingMidpoints
open Set Filter Metric MeasureTheory SquareGrid
open scoped Topology

/-- Peel exterior cells in successively finer grids. Every exterior point
eventually escapes, because it has a compact path to the outside with
positive clearance from the protected trace. -/
theorem planar_cover_bound : PlanarCoverBound := by
  classical
  intro M compact _ ne _ ε ep
  obtain ⟨R,rp,cap⟩ := compact.isBounded.exists_pos_norm_le
  let B := box R
  have sub : M⊆B := by
    intro x hx
    have lim : max |x.1| |x.2| ≤ R := cap x hx
    exact ⟨abs_le.mp (max_le_iff.mp lim).1,abs_le.mp (max_le_iff.mp lim).2⟩
  have bc : IsCompact B := isCompact_Icc.prod isCompact_Icc
  let h (n : ℕ) := R/((n+1:ℕ):ℝ)
  have pos (n : ℕ) : 0<h n := div_pos rp (by exact_mod_cast Nat.zero_lt_succ n)
  have steps (n : ℕ) := saturate (h n) (pos n).ne' M B (window (n+1)) B
    (start_box R rp (n+1) (Nat.zero_lt_succ _) M sub)
  choose A S st sat using steps
  let F (n : ℕ) := solid (h n) (A n)
  have boxed (n : ℕ) : F n ⊆ B := solid_boxed (st n)
  let T (n : ℕ) := ⋃ k : ℕ, ⋃ (_ : n≤k), F k
  have tail_mem (n : ℕ) (x : V) : x∈T n ↔ ∃ k≥n,x∈F k := by simp [T]
  have nested : Antitone T := by
    intro a b ab x hx
    obtain ⟨k,bk,hk⟩ := (tail_mem b x).mp hx
    exact (tail_mem a x).mpr ⟨k,ab.trans bk,hk⟩
  have measurable (n : ℕ) : MeasurableSet (T n) :=
    .iUnion (fun k => .iUnion (fun _ => (closed_solid _ _).measurableSet))
  have bounded (n : ℕ) : T n ⊆ B := by
    intro x hx
    obtain ⟨k,_,mem⟩ := (tail_mem n x).mp hx
    exact boxed k mem
  have finite : volume (T 0) ≠ ⊤ := ne_top_of_le_ne_top bc.measure_lt_top.ne (measure_mono (bounded 0))
  have hlim : Tendsto h atTop (𝓝 0) :=
    (tendsto_const_div_atTop_nhds_zero_nat R).comp (tendsto_add_atTop_nat 1)
  have lim : Tendsto (fun n => 2*h n) atTop (𝓝 0) := by
    simpa using (hlim.const_mul 2)
  have incl : (⋂ n,T n) ⊆ filledTrace M := by
    intro z hz
    by_contra outside
    obtain ⟨δ,dp,miss⟩ := excludes_exterior compact ne bc.isBounded outside
    obtain ⟨N,fine⟩ := eventually_atTop.mp (lim.eventually_lt_const dp)
    obtain ⟨k,nk,hit⟩ := (tail_mem N z).mp ((mem_iInter.mp hz) N)
    exact miss (h k) (pos k) (fine k nk) (A k) (sat k) (boxed k) hit
  have bound : (⨅ n,volume (T n)) ≤ volume (filledTrace M) := by
    rw [← nested.measure_iInter (fun n => (measurable n).nullMeasurableSet) ⟨0,finite⟩]
    exact measure_mono incl
  have select : ∃ n, volume (T n) ≤ volume (filledTrace M)+ε := by
    by_cases inf : volume (filledTrace M)=⊤
    · exact ⟨0,by simp [inf]⟩
    · have strict : volume (filledTrace M) < volume (filledTrace M)+ε :=
        ENNReal.lt_add_right inf (by exact_mod_cast ep.ne')
      obtain ⟨n,hn⟩ := iInf_lt_iff.mp (bound.trans_lt strict)
      exact ⟨n,hn.le⟩
  obtain ⟨n,small⟩ := select
  letI : ContractibleSpace (S n) := (st n).contractible
  exact ⟨S n,(st n).protectedSubset,inferInstance,(volume_le_solid (pos n) (st n)).trans
    ((measure_mono (fun x hx => (tail_mem n x).mpr ⟨n,le_rfl,hx⟩)).trans small)⟩

end HalvingMidpoints

theorem OMA.solution : type_of% @OMA.S_mo_453030.main := by
  exact HalvingMidpoints.registered_of_planar_cover HalvingMidpoints.planar_cover_bound
