import OMAReductions.R_mo_379560_R1

-- Credit: @longvvy

/-!
Use the regular tetrahedron on alternate vertices of a bounding cube.
At a face i, separate each edge ij from a slightly contracted body by
a plane h_j + a_j h_i = 0, where the h are scaled barycentric coordinates.
The sum of the three slopes cannot be one. At equality the three normals
sum to zero, and the diameter bound on pairs of support points contradicts
the width assumption. This gives a sign invariant as long as the edges
are avoided.
-/

noncomputable section
namespace WideCage
open OMA.S_mo_379560 Set Metric Filter Topology
open scoped InnerProductSpace

abbrev I := Fin 4

def e (i : I) : Space := WithLp.toLp 2 fun j =>
  if i.val = 0 ∨ i.val = j.val + 1 then 1 else -1

def h (o : Space) (D : ℝ) (i : I) (x : Space) := D / 2 + ⟪e i, x - o⟫_ℝ

def v (o : Space) (D : ℝ) (i : I) := o + (D/2) • e i

lemma gram (i j : I) : ⟪e i, e j⟫_ℝ = if i = j then 3 else -1 := by
  rw [EuclideanSpace.inner_eq_star_dotProduct]
  fin_cases i <;> fin_cases j <;>
    norm_num [e, Fin.val_ofNat, show (2 : Fin 3) ≠ 0 by decide, show (2 : Fin 4) ≠ 0 by decide, EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_three]

lemma esum : e 0 + e 1 + e 2 + e 3 = 0 := by
  ext i
  fin_cases i <;> norm_num [e, Fin.val_ofNat]

variable {o : Space} {D : ℝ} {K : Set Space}

lemma hc (o : Space) (D : ℝ) (i : I) : Continuous (h o D i) := by
  unfold h
  fun_prop

lemma hmix (i : I) (x y : Space) {a b : ℝ} (hs : a+b=1) :
    h o D i (a • x + b • y) = a * h o D i x + b * h o D i y := by
  unfold h
  rw [show a • x + b • y - o = a • (x-o) + b • (y-o) by
        rw [smul_sub, smul_sub, sub_add_sub_comm, ← add_smul, hs, one_smul],
      inner_add_right, real_inner_smul_right, real_inner_smul_right]
  linear_combination -(D/2) * hs

lemma hvertex (i j : I) : h o D i (v o D j) = if i = j then 2*D else 0 := by
  simp only [h, v, add_sub_cancel_left, real_inner_smul_right, gram]
  split <;> ring

lemma independent (o : Space) (hD : 0 < D) : AffineIndependent ℝ (v o D) := by
  rw [affineIndependent_iff]
  intro s w hw hz i hi
  have z := congrArg (fun x : Space => ⟪e i, x⟫_ℝ) hz
  simp only [inner_sum, real_inner_smul_right, inner_zero_right] at z
  have eq (j : I) : ⟪e i, v o D j⟫_ℝ =
      (if i = j then 2*D else 0) + (⟪e i, o⟫_ℝ - D/2) := by
    rw [← hvertex, h, inner_sub_right]
    ring
  simp_rw [eq, mul_add, mul_ite, mul_zero] at z
  rw [Finset.sum_add_distrib, ← Finset.sum_mul, hw, zero_mul, add_zero,
    Finset.sum_ite_eq, if_pos hi] at z
  exact (mul_eq_zero.mp z).resolve_right (by positivity)

def InTet (o : Space) (D : ℝ) (x : Space) := ∀ i, 0 ≤ h o D i x

lemma representation (hD : 0 < D) (o x : Space) :
    (∑ i, h o D i x / (2*D)) = 1 ∧
    (∑ i, (h o D i x / (2*D)) • v o D i) = x := by
  constructor
  · rw [← Finset.sum_div, div_eq_iff (by positivity), Fin.sum_univ_four]
    simp only [h]
    have hh := (show ⟪e 0,x-o⟫_ℝ + ⟪e 1,x-o⟫_ℝ + ⟪e 2,x-o⟫_ℝ + ⟪e 3,x-o⟫_ℝ = 0 by
      rw [← inner_add_left, ← inner_add_left, ← inner_add_left, esum, inner_zero_left])
    linarith
  · rw [Fin.sum_univ_four]
    ext i
    fin_cases i <;>
      norm_num [v, h, e, Fin.val_ofNat, show (2 : Fin 3) ≠ 0 by decide, show (2 : Fin 4) ≠ 0 by decide, EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_three] <;>
      field_simp <;> ring!

lemma mem_hull (hD : 0 < D) {x : Space} (hx : InTet o D x) :
    x ∈ convexHull ℝ (range (v o D)) := by
  obtain ⟨hs,he⟩ := representation hD o x
  exact he ▸ (convex_convexHull ℝ (range (v o D))).sum_mem
    (fun i _ => div_nonneg (hx i) (by positivity : 0 ≤ 2 * D)) hs
    (fun i _ => subset_convexHull ℝ _ (mem_range_self (f := v o D) i))

lemma edge (hD : 0 < D) {x : Space} (hx : InTet o D x)
    {i j : I} (ne : i ≠ j) (hi : h o D i x = 0) (hj : h o D j x = 0) :
    x ∈ bars (v o D) := by
  obtain ⟨k,l,hkl,all⟩ := (show ∀ a b : I, a ≠ b →
      ∃ k l : I, k ≠ l ∧ ∀ r : I, r ≠ k → r ≠ l → r = a ∨ r = b by decide) i j ne
  obtain ⟨hs, he⟩ := representation hD o x
  let w (r : I) := h o D r x / (2*D)
  have vanish (r : I) (hr : r ∈ Finset.univ) (hnot : r ∉ ({k,l} : Finset I)) : w r = 0 := by
    simp at hnot
    rcases all r hnot.1 hnot.2 with rfl | rfl <;> simp [w,hi,hj]
  have hs' : ∑ r ∈ ({k,l} : Finset I), w r = 1 :=
    (Finset.sum_subset (Finset.subset_univ _) vanish).trans hs
  have he' : ∑ r ∈ ({k,l} : Finset I), w r • v o D r = x :=
    (Finset.sum_subset (Finset.subset_univ _)
      (fun r hr hn => by rw [vanish r hr hn, zero_smul])).trans he
  simp only [Finset.sum_insert (show k ∉ ({l} : Finset I) by simp [hkl]),
    Finset.sum_singleton] at hs' he'
  exact ⟨k,l,hkl,w k,w l,div_nonneg (hx k) (by positivity),
    div_nonneg (hx l) (by positivity),hs',he'⟩


def u (i j : I) (a : ℝ) := e j + a • e i

lemma sq_u {i j : I} (hij : i ≠ j) (a : ℝ) :
    ‖u i j a‖^2 = 8/3 + 3*(a-1/3)^2 := by
  rw [← real_inner_self_eq_norm_sq]
  simp only [u, inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right,
    gram, if_true, if_neg hij, if_neg (Ne.symm hij)]
  ring

lemma lower_u {i j : I} (hij : i ≠ j) (a : ℝ) : 1.63 < ‖u i j a‖ := by
  nlinarith [sq_u hij a, sq_nonneg (a-1/3), norm_nonneg (u i j a)]

lemma side_bound {r a : ℝ} (hr : 1.63 < r) (he : r^2 = 8/3 + 3*(a-1/3)^2) :
    Real.sqrt (2 + 3*(a-1/3)^2) ≤ 1.2*r-0.54 := by
  apply Real.sqrt_le_iff.mpr
  refine ⟨by linarith, ?_⟩
  nlinarith [sq_nonneg (r - 1.63)]

lemma side_pair (a b : ℝ) :
    8 + 3*(a-b)^2 ≤ (Real.sqrt (2+3*(a-1/3)^2) + Real.sqrt (2+3*(b-1/3)^2))^2 := by
  let x := Real.sqrt (2+3*(a-1/3)^2)
  let y := Real.sqrt (2+3*(b-1/3)^2)
  have xx : x^2 = 2+3*(a-1/3)^2 := Real.sq_sqrt (by positivity)
  have yy : y^2 = 2+3*(b-1/3)^2 := Real.sq_sqrt (by positivity)
  have hp : 0 ≤ x*y := by unfold x y; positivity
  have hxy : 2-3*(a-1/3)*(b-1/3) ≤ x*y := by
    have hsq : (2-3*(a-1/3)*(b-1/3))^2 ≤ (x*y)^2 := by
      rw [mul_pow, xx, yy]
      nlinarith only [sq_nonneg (a+b-2/3)]
    exact le_of_sq_le_sq hsq hp
  change _ ≤ (x+y)^2
  nlinarith only [xx, yy, hxy]

lemma pair_bound {i j k : I} (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k)
    (a b : ℝ) : ‖u i j a - u i k b‖ ≤ 1.2 * (‖u i j a‖ + ‖u i k b‖) - 1.08 := by
  have eq : ‖u i j a - u i k b‖^2 = 8+3*(a-b)^2 := by
    rw [← real_inner_self_eq_norm_sq]
    simp only [u, inner_sub_left, inner_sub_right, inner_add_left, inner_add_right,
      real_inner_smul_left, real_inner_smul_right, gram, if_true, if_neg hij, if_neg hik,
      if_neg hjk, if_neg (Ne.symm hij), if_neg (Ne.symm hik), if_neg (Ne.symm hjk)]
    ring
  have hsq := eq.trans_le (side_pair a b)
  have hle := le_of_sq_le_sq hsq (by positivity)
  linarith [side_bound (lower_u hij a) (sq_u hij a), side_bound (lower_u hik b) (sq_u hik b)]

def Wide (D : ℝ) (K : Set Space) :=
  (∀ x ∈ K, ∀ y ∈ K, dist x y ≤ D) ∧
  ∀ w : Space, ∃ x ∈ K, ∃ y ∈ K, 0.99 * D * ‖w‖ ≤ ⟪w,x-y⟫_ℝ

def Sl (o : Space) (D : ℝ) (K : Set Space) (i j : I) (a : ℝ) :=
  ∀ x ∈ K, 0 < h o D j x + a * h o D i x

lemma support (hw : Wide D K) {i j : I} {a : ℝ} (ha : Sl o D K i j a) :
    ∃ x ∈ K, 0.99 * D * ‖u i j a‖ - D/2*(1+a) < ⟪u i j a,x-o⟫_ℝ := by
  obtain ⟨x,hx,y,hy,hw'⟩ := hw.2 (u i j a)
  refine ⟨x,hx,?_⟩
  have hb := ha y hy
  unfold h at hb
  rw [show x-y = (x-o)-(y-o) by abel, inner_sub_right] at hw'
  have hm : -(D/2*(1+a)) < ⟪u i j a,y-o⟫_ℝ := by
    rw [u, inner_add_left, real_inner_smul_left]
    linarith
  linarith

lemma pair_est (hw : Wide D K) (hD : 0 < D)
    {i j k : I} (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) (a b : ℝ)
    {x y : Space} (hx : x ∈ K) (hy : y ∈ K) :
    ⟪u i j a-u i k b,x-y⟫_ℝ ≤ (1.2*(‖u i j a‖+‖u i k b‖)-1.08)*D := by
  exact (le_abs_self _).trans ((abs_real_inner_le_norm _ _).trans
    ((mul_le_mul_of_nonneg_left (by rw [← dist_eq_norm]; exact hw.1 x hx y hy)
      (norm_nonneg _)).trans (mul_le_mul_of_nonneg_right (pair_bound hij hik hjk a b) hD.le)))

def total (i : I) (a : I → ℝ) := a (i+1) + a (i+2) + a (i+3)

def Good (o : Space) (D : ℝ) (K : Set Space) (i : I) (a : I → ℝ) :=
  ∀ j, i ≠ j → Sl o D K i j (a j)

set_option maxHeartbeats 1200000 in
lemma no_critical (hw : Wide D K) (hD : 0 < D) (i : I) {a : I → ℝ}
    (ha : Good o D K i a) : total i a ≠ 1 := by
  let j := i+1
  let k := i+2
  let l := i+3
  obtain ⟨ij,ik,il,jk,kl,lj⟩ := (show ∀ t : I, t ≠ t+1 ∧ t ≠ t+2 ∧ t ≠ t+3 ∧
      t+1 ≠ t+2 ∧ t+2 ≠ t+3 ∧ t+3 ≠ t+1 by decide) i
  intro ht
  change a j + a k + a l = 1 at ht
  have hz : u i j (a j) + u i k (a k) + u i l (a l) = 0 := by
    have hs : e j + e k + e l + e i = 0 := by
      unfold j k l
      fin_cases i
      · change e 1 + e 2 + e 3 + e 0 = 0
        convert esum using 1; abel
      · change e 2 + e 3 + e 0 + e 1 = 0
        convert esum using 1; abel
      · change e 3 + e 0 + e 1 + e 2 = 0
        convert esum using 1; abel
      · exact esum
    unfold u
    rw [show e j + a j • e i + (e k + a k • e i) + (e l + a l • e i) =
        e j + e k + e l + (a j + a k + a l) • e i by rw [add_smul, add_smul]; abel,
        ht, one_smul, hs]
  obtain ⟨x,hx,px⟩ := support hw (ha j ij)
  obtain ⟨y,hy,py⟩ := support hw (ha k ik)
  obtain ⟨z,hz',pz⟩ := support hw (ha l il)
  have s₁ := pair_est hw hD ij ik jk (a j) (a k) hx hy
  have s₂ := pair_est hw hD ik il kl (a k) (a l) hy hz'
  have s₃ := pair_est hw hD il ij lj (a l) (a j) hz' hx
  have zero (t : Space) : ⟪u i j (a j) + u i k (a k) + u i l (a l), t⟫_ℝ = 0 := by
    rw [hz, inner_zero_left]
  have z₀ := zero o
  have z₁ := zero x
  have z₂ := zero y
  have z₃ := zero z
  simp only [inner_sub_left, inner_sub_right, inner_add_left] at s₁ s₂ s₃ px py pz z₀ z₁ z₂ z₃
  linarith only [s₁,s₂,s₃,px,py,pz,z₀,z₁,z₂,z₃,congrArg (D * ·) ht, hD,
    mul_lt_mul_of_pos_left (lower_u ij (a j)) hD, mul_lt_mul_of_pos_left (lower_u ik (a k)) hD,
    mul_lt_mul_of_pos_left (lower_u il (a l)) hD]


def Plus (o : Space) (D : ℝ) (K : Set Space) (i : I) :=
  ∃ a, Good o D K i a ∧ 1 < total i a

def Minus (o : Space) (D : ℝ) (K : Set Space) (i : I) :=
  ∃ a, Good o D K i a ∧ total i a < 1

lemma excludes (hw : Wide D K) (hD : 0 < D) {i : I}
    (hp : Plus o D K i) (hm : Minus o D K i) : False := by
  obtain ⟨a,ha,hta⟩ := hp
  obtain ⟨b,hb,htb⟩ := hm
  have cv : Convex ℝ {w | Good o D K i w} := by
    intro s hs t ht c d hc hd hcd j hn x hx
    have p := hs j hn x hx
    have q := ht j hn x hx
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    have pos : 0 < c * (h o D j x + s j * h o D i x) + d * (h o D j x + t j * h o D i x) := by
      rcases hc.eq_or_lt with h0 | h0
      · rw [← h0,zero_mul,zero_add]; exact mul_pos (by linarith) q
      exact add_pos_of_pos_of_nonneg (mul_pos h0 p) (mul_nonneg hd q.le)
    apply lt_of_lt_of_eq pos
    linear_combination (h o D j x) * hcd
  have ct : Continuous (total i) := by unfold total; fun_prop
  obtain ⟨w,hw',he⟩ := cv.isPreconnected.intermediate_value (a := b) (b := a) hb ha
    ct.continuousOn (show (1 : ℝ) ∈ Icc _ _ from ⟨htb.le, hta.le⟩)
  exact no_critical hw hD i hw' he

lemma inward (hw : Wide D K) (hD : 0 < D) {i : I}
    (hp : Plus o D K i) : ∃ x ∈ K, 0 < h o D i x := by
  obtain ⟨a,ha,hta⟩ := hp
  by_contra! nonpos
  let b := fun j => a j - (total i a - 1)/3
  have hb : Good o D K i b := by
    intro j hn x hx
    have neg := mul_nonpos_of_nonneg_of_nonpos
      (show (0:ℝ) ≤ (total i a - 1)/3 by linarith) (nonpos x hx)
    dsimp [b]
    linarith [ha j hn x hx]
  apply no_critical hw hD i hb
  simp only [total, b]
  ring

def Active (o : Space) (D : ℝ) (K : Set Space) (i : I) :=
  ∃ x ∈ K, InTet o D x ∧ h o D i x = 0

lemma minus_active (hw : Wide D K) (hD : 0 < D) (cv : Convex ℝ K)
    (meet : ∃ x ∈ K, InTet o D x) {i : I} (hm : Minus o D K i) : Active o D K i := by
  obtain ⟨a,ha,hta⟩ := hm
  have neg : ∃ y ∈ K, h o D i y < 0 := by
    by_contra! hpos
    let b := fun j => a j + (1-total i a)/3
    have hb : Good o D K i b := by
      intro j hn x hx
      have hnn := mul_nonneg (show (0:ℝ) ≤ (1-total i a)/3 by linarith) (hpos x hx)
      dsimp [b]
      linarith [ha j hn x hx]
    apply no_critical hw hD i hb
    simp only [total,b]
    ring
  obtain ⟨y,hy,hy'⟩ := neg
  obtain ⟨x,hx,hx'⟩ := meet
  obtain ⟨z,hz,he⟩ := cv.isPreconnected.intermediate_value hy hx
    (hc o D i).continuousOn (show (0:ℝ) ∈ Icc _ _ from ⟨hy'.le,hx' i⟩)
  refine ⟨z,hz,fun j => ?_,he⟩
  by_cases hn : i = j
  · exact (hn ▸ he : h o D j z = 0).ge
  have := ha j hn z hz
  rw [he,mul_zero,add_zero] at this
  exact this.le

lemma section_inside (hD : 0 < D) (cv : Convex ℝ K) (avoid : Disjoint (bars (v o D)) K)
    {i : I} (act : Active o D K i) {x : Space} (hx : x ∈ K) (he : h o D i x = 0) :
    ∀ j, i ≠ j → 0 < h o D j x := by
  let S := {y | y ∈ K ∧ h o D i y = 0}
  let U := ⋂ j : I, ⋂ _ : i ≠ j, {y | 0 < h o D j y}
  let V := ⋃ j : I, {y | h o D j y < 0}
  have hu : IsOpen U := isOpen_iInter_of_finite fun j =>
    isOpen_iInter_of_finite fun _ => isOpen_lt continuous_const (hc o D j)
  have hv : IsOpen V := isOpen_iUnion fun j => isOpen_lt (hc o D j) continuous_const
  have inside (y : Space) (hy : y ∈ S) (ht : InTet o D y) : y ∈ U := by
    refine mem_iInter.mpr fun j => mem_iInter.mpr fun hij => ?_
    exact (ht j).lt_of_ne fun hj =>
      disjoint_left.mp avoid (edge hD ht hij hy.2 hj.symm) hy.1
  have sub : S ⊆ U ∪ V := by
    intro y hy
    by_cases ht : InTet o D y
    · exact Or.inl (inside y hy ht)
    unfold InTet at ht
    push Not at ht
    obtain ⟨j,hj⟩ := ht
    exact Or.inr (mem_iUnion.mpr ⟨j,hj⟩)
  have conn : Convex ℝ S := by
    rintro y ⟨hy,hey⟩ z ⟨hz,hez⟩ a b ha hb hab
    refine ⟨cv hy hz ha hb hab,?_⟩
    rw [hmix i y z hab, hey, hez, mul_zero, mul_zero, add_zero]
  have subU : S ⊆ U := by
    obtain ⟨y,hy,ht,hey⟩ := act
    have hy' : y ∈ S := ⟨hy,hey⟩
    by_contra hn
    obtain ⟨z,hz,hnu⟩ := not_subset.mp hn
    have hvz := (sub hz).resolve_left hnu
    obtain ⟨w,hw,hwu,hwv⟩ := conn.isPreconnected U V hu hv sub
      ⟨y,hy',inside y hy' ht⟩ ⟨z,hz,hvz⟩
    obtain ⟨j,hj⟩ := mem_iUnion.mp hwv
    change h o D j w < 0 at hj
    by_cases hn' : i = j
    · exact hj.ne (hn' ▸ hw.2)
    exact hj.not_ge (le_of_lt (mem_iInter.mp (mem_iInter.mp hwu j) hn'))
  intro j hij
  exact mem_iInter.mp (mem_iInter.mp (subU ⟨hx,he⟩) j) hij

/-- Separate the compact planar image from the origin. At a face contact
the coefficient on its second coordinate must be positive. -/
lemma slopes (hD : 0 < D) (ck : IsCompact K) (cv : Convex ℝ K)
    (avoid : Disjoint (bars (v o D)) K) {i : I} (act : Active o D K i) :
    ∃ a, Good o D K i a := by
  have aux (j : I) : ∃ a, i ≠ j → Sl o D K i j a := by
    by_cases hij : i = j
    · exact ⟨0,fun hn => (hn hij).elim⟩
    let g (x : Space) := (h o D i x, h o D j x)
    have cg : Continuous g := (hc o D i).prodMk (hc o D j)
    have c : Convex ℝ (g '' K) := by
      rintro _ ⟨x,hx,rfl⟩ _ ⟨y,hy,rfl⟩ a b ha hb hab
      exact ⟨_,cv hx hy ha hb hab,Prod.ext (hmix i x y hab) (hmix j x y hab)⟩
    have dj : Disjoint ({0} : Set (ℝ × ℝ)) (g '' K) := by
      rw [disjoint_singleton_left]
      rintro ⟨x,hx,he⟩
      exact (section_inside hD cv avoid act hx (congrArg Prod.fst he) j hij).ne'
        (congrArg Prod.snd he)
    obtain ⟨f,r,s,hr,hrs,hs⟩ := geometric_hahn_banach_closed_compact
      (convex_singleton (0 : ℝ × ℝ)) isClosed_singleton c (ck.image cg) dj
    have hr' := hr 0 (mem_singleton _)
    rw [map_zero] at hr'
    have p (x : Space) (hx : x ∈ K) :
        0 < h o D i x * f (1,0) + h o D j x * f (0,1) := by
      have hpos := hr'.trans (hrs.trans (hs _ (mem_image_of_mem g hx)))
      rw [show g x = h o D i x • ((1,0) : ℝ × ℝ) + h o D j x • ((0,1) : ℝ × ℝ) by
          simp [g,Prod.smul_mk], map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul] at hpos
      exact hpos
    obtain ⟨x,hx,ht,hi⟩ := act
    have fp : 0 < f (0,1) := by
      have hp := p x hx
      rw [hi,zero_mul,zero_add] at hp
      exact pos_of_mul_pos_right hp (ht j)
    refine ⟨f (1,0) / f (0,1), fun _ y hy => ?_⟩
    apply pos_of_mul_pos_left _ fp.le
    rw [add_mul, mul_right_comm _ (h o D i y), div_mul_cancel₀ _ fp.ne']
    linarith [p y hy]
  choose a ha using aux
  exact ⟨a,ha⟩


def Locked (o : Space) (D : ℝ) (K : Set Space) :=
  (∃ x ∈ K, InTet o D x) ∧ ∀ i, ¬ Minus o D K i

lemma active_plus (hD : 0 < D) (hw : Wide D K) (ck : IsCompact K)
    (cv : Convex ℝ K) (avoid : Disjoint (bars (v o D)) K)
    (lock : Locked o D K) {i : I} (act : Active o D K i) : Plus o D K i := by
  obtain ⟨a,ha⟩ := slopes hD ck cv avoid act
  exact ⟨a,ha,lt_of_le_of_ne (le_of_not_gt (fun hlt => lock.2 i ⟨a,ha,hlt⟩))
    (no_critical hw hD i ha).symm⟩

lemma strict_point (hD : 0 < D) (hw : Wide D K) (ck : IsCompact K)
    (cv : Convex ℝ K) (avoid : Disjoint (bars (v o D)) K)
    (lock : Locked o D K) : ∃ x ∈ K, ∀ i, 0 < h o D i x := by
  obtain ⟨x,hx,hxt⟩ := lock.1
  by_cases hpos : ∀ i, 0 < h o D i x
  · exact ⟨x,hx,hpos⟩
  push Not at hpos
  obtain ⟨i,hi⟩ := hpos
  have he := hi.antisymm (hxt i)
  have act : Active o D K i := ⟨x,hx,hxt,he⟩
  obtain ⟨y,hy,hy'⟩ := inward hw hD (active_plus hD hw ck cv avoid lock act)
  have ev : ∀ᶠ r : ℝ in 𝓝[>] 0, ∀ j : I, 0 < (1-r)*h o D j x + r*h o D j y := by
    apply eventually_all.mpr
    intro j
    by_cases hij : i = j
    · subst j
      filter_upwards [self_mem_nhdsWithin] with r hr
      simpa [he] using mul_pos (show 0 < r from hr) hy'
    have hj := section_inside hD cv avoid act hx he j hij
    exact mem_nhdsWithin_of_mem_nhds
      ((isOpen_lt continuous_const (show Continuous fun r : ℝ =>
        (1-r)*h o D j x + r*h o D j y by fun_prop)).mem_nhds (by simpa using hj))
  obtain ⟨r,hr,hlt,hpos'⟩ := ((show ∀ᶠ r : ℝ in 𝓝[>] 0, 0 < r from self_mem_nhdsWithin).and
    (((gt_mem_nhds (show (0:ℝ) < 1 by norm_num) : ∀ᶠ r : ℝ in 𝓝 0, r < 1).filter_mono nhdsWithin_le_nhds).and ev)).exists
  have eq : 1-r+r=1 := by ring
  refine ⟨_,cv hx hy (sub_nonneg.mpr hlt.le) hr.le eq,fun j => ?_⟩
  rw [hmix j x y eq]
  exact hpos' j

variable {A : Set Space} {F : C(Time × Space, Space)}

def body (F : C(Time × Space, Space)) (A : Set Space) (t : Time) :=
  (fun x => F (t,x)) '' A

lemma closed_hit (ca : IsCompact A) {B : Set Space} (cb : IsClosed B)
    (F : C(Time × Space, Space)) :
    IsClosed {t | ∃ x ∈ body F A t, x ∈ B} := by
  let : CompactSpace A := isCompact_iff_compactSpace.mp ca
  let g (p : Time × A) := F (p.1,p.2)
  have cg : Continuous g := by unfold g; fun_prop
  have eq : {t | ∃ x ∈ body F A t, x ∈ B} = Prod.fst '' (g ⁻¹' B) := by
    ext t
    constructor
    · rintro ⟨_,⟨x,hx,rfl⟩,h⟩
      exact ⟨(t,⟨x,hx⟩),h,rfl⟩
    · rintro ⟨⟨s,x⟩,h,rfl⟩
      exact ⟨_,⟨x,x.property,rfl⟩,h⟩
  rw [eq]
  exact isClosedMap_fst_of_compactSpace _ (cb.preimage cg)

lemma persist (ca : IsCompact A) {t : Time} {i : I} {a : I → ℝ}
    (ha : Good o D (body F A t) i a) : ∀ᶠ s in 𝓝 t, Good o D (body F A s) i a := by
  unfold Good
  apply eventually_all.mpr
  intro j
  by_cases hij : i = j
  · exact Eventually.of_forall fun _ hne => (hne hij).elim
  have cl := closed_hit ca (isClosed_le ((hc o D j).add
    ((continuous_const (y := a j)).mul (hc o D i))) (continuous_const (y := (0:ℝ)))) F
  have ev := cl.isOpen_compl.mem_nhds (x := t)
    (by rintro ⟨x,hx,hb⟩; exact (ha j hij x hx).not_ge hb)
  filter_upwards [ev] with s hs hn x hx
  exact lt_of_not_ge (fun hle => hs ⟨x,hx,hle⟩)

lemma closed_in (o : Space) (D : ℝ) : IsClosed {x | InTet o D x} := by
  simp only [InTet, ofPred_forall]
  exact isClosed_iInter fun i => isClosed_le continuous_const (hc o D i)


/-- Contact together with exclusion of the low-slope branch is clopen.
Only planes meeting their triangular face need a separation argument. -/
lemma invariant (ca : IsCompact A) (hD : 0 < D)
    (wide : ∀ t, Wide D (body F A t)) (conv : ∀ t, Convex ℝ (body F A t))
    (avoid : ∀ t, Disjoint (bars (v o D)) (body F A t)) :
    IsClopen {t | Locked o D (body F A t)} := by
  constructor
  · have cm := closed_hit ca (closed_in o D) F
    have cn (i : I) : IsClosed {t | ¬ Minus o D (body F A t) i} := by
      apply isOpen_compl_iff.mp
      rw [isOpen_iff_mem_nhds]
      intro t ht
      obtain ⟨a,ha,hta⟩ := not_not.mp (show ¬¬ Minus o D (body F A t) i from ht)
      filter_upwards [persist ca ha] with s hs
      exact fun hn => hn ⟨a,hs,hta⟩
    change IsClosed ({t | ∃ x ∈ body F A t, InTet o D x} ∩
      {t | ∀ i, ¬ Minus o D (body F A t) i})
    rw [ofPred_forall]
    exact cm.inter (isClosed_iInter cn)
  · rw [isOpen_iff_mem_nhds]
    intro t ht
    have ck : IsCompact (body F A t) := ca.image (by fun_prop)
    obtain ⟨_,⟨x,hx,rfl⟩,hxt⟩ := strict_point hD (wide t) ck (conv t) (avoid t) ht
    have mee : ∀ᶠ s in 𝓝 t, ∃ y ∈ body F A s, InTet o D y := by
      have ev : ∀ᶠ s in 𝓝 t, ∀ i, 0 < h o D i (F (s,x)) := by
        apply eventually_all.mpr
        intro i
        exact (isOpen_lt continuous_const ((hc o D i).comp
          (show Continuous fun s => F (s,x) by fun_prop))).mem_nhds (hxt i)
      filter_upwards [ev] with s hs
      exact ⟨_,⟨x,hx,rfl⟩,fun i => (hs i).le⟩
    have rest : ∀ᶠ s in 𝓝 t, ∀ i, ¬ Minus o D (body F A s) i := by
      apply eventually_all.mpr
      intro i
      by_cases act : Active o D (body F A t) i
      · obtain ⟨a,ha,hta⟩ := active_plus hD (wide t) ck (conv t) (avoid t) ht act
        filter_upwards [persist ca ha] with s hs
        exact excludes (wide s) hD ⟨a,hs,hta⟩
      have cl : IsClosed {s | Active o D (body F A s) i} :=
        closed_hit ca ((closed_in o D).inter (isClosed_eq (hc o D i) continuous_const)) F
      filter_upwards [mee,cl.isOpen_compl.mem_nhds (x := t) act] with s hs hn
      exact fun hm => hn (minus_active (wide s) hD (conv s) hs hm)
    filter_upwards [mee,rest] with s hs hs'
    exact ⟨hs,hs'⟩

def Box (o : Space) (D : ℝ) (x : Space) :=
  ∀ i j : I, i ≠ j → 0 < h o D j x + h o D i x

lemma start (hD : 0 < D) (hw : Wide D A) (cv : Convex ℝ A) (box : ∀ x ∈ A, Box o D x) :
    Locked o D A := by
  have plus (i : I) : Plus o D A i := by
    refine ⟨fun _ => 1,fun j hij x hx => ?_,by norm_num [total]⟩
    simpa using box x hx i j hij
  refine ⟨?_,fun i => excludes hw hD (plus i)⟩
  obtain ⟨x,hx,_⟩ := inward hw hD (plus 0)
  by_cases ht : InTet o D x
  · exact ⟨x,hx,ht⟩
  unfold InTet at ht
  push Not at ht
  obtain ⟨i,hi⟩ := ht
  obtain ⟨y,hy,hy'⟩ := inward hw hD (plus i)
  obtain ⟨z,hz,he⟩ := cv.isPreconnected.intermediate_value hx hy
    (hc o D i).continuousOn (show (0:ℝ) ∈ Icc _ _ from ⟨hi.le,hy'.le⟩)
  refine ⟨z,hz,fun j => ?_⟩
  by_cases hij : i = j
  · exact (hij ▸ he : h o D j z = 0).ge
  have := box z hz i j hij
  linarith

lemma clear (box : ∀ x ∈ interior K, Box o D x) :
    Disjoint (bars (v o D)) (interior K) := by
  rw [disjoint_left]
  rintro x ⟨k,l,hkl,a,b,_,_,hab,rfl⟩ hx
  obtain ⟨i,j,hij,hik,hil,hjk,hjl⟩ := (show ∀ k l : I, k ≠ l →
    ∃ i j : I, i ≠ j ∧ i ≠ k ∧ i ≠ l ∧ j ≠ k ∧ j ≠ l by decide) k l hkl
  have hb := box _ hx i j hij
  rw [hmix j _ _ hab, hmix i _ _ hab] at hb
  simp [hvertex,hik,hil,hjk,hjl] at hb

set_option maxHeartbeats 900000 in
lemma box_faces {x o : Space} (bd : ∀ r, |x r - o r| ≤ D/2)
    (i j : I) (hne : i ≠ j) : 0 ≤ h o D j x + h o D i x := by
  have b0 := abs_le.mp (bd 0)
  have b1 := abs_le.mp (bd 1)
  have b2 := abs_le.mp (bd 2)
  fin_cases i <;> fin_cases j <;> first
    | exact (hne rfl).elim
    | norm_num [h,e,Fin.val_ofNat,show (2 : Fin 3) ≠ 0 by decide,
        show (2 : Fin 4) ≠ 0 by decide,EuclideanSpace.inner_eq_star_dotProduct,
        dotProduct,Fin.sum_univ_three]
      linarith

lemma bounding (ck : IsCompact K) (ne : K.Nonempty) :
    ∃ o, ∀ x ∈ interior K, Box o (diam K) x := by
  have minim (r : Fin 3) : ∃ y ∈ K, ∀ x ∈ K, y r ≤ x r :=
    ck.exists_isMinOn ne (f := fun y : Space => y r)
      (PiLp.continuous_apply _ _ r).continuousOn
  choose y hy low using minim
  let o : Space := WithLp.toLp 2 fun r => y r r + diam K/2
  have bd (x : Space) (hx : x ∈ K) (r : Fin 3) : |x r - o r| ≤ diam K/2 := by
    change |x r - (y r r + diam K/2)| ≤ _
    have dd := dist_le_diam_of_mem ck.isBounded hx (hy r)
    rw [dist_eq_norm] at dd
    have le := (PiLp.norm_apply_le (x-y r) r).trans dd
    rw [PiLp.sub_apply,Real.norm_eq_abs] at le
    exact abs_le.mpr ⟨by linarith [low r x hx],by linarith [(abs_le.mp le).2]⟩
  refine ⟨o,fun x hx i j hij => ?_⟩
  have ev : ∀ᶠ r : ℝ in 𝓝 0, x-r • e i ∈ K := by
    have cont : Continuous fun r : ℝ => x-r • e i := by fun_prop
    apply cont.continuousAt.eventually
    simpa using (mem_interior_iff_mem_nhds.mp hx)
  obtain ⟨r,hr,hy'⟩ := ((show ∀ᶠ r : ℝ in 𝓝[>] 0, 0 < r from self_mem_nhdsWithin).and
    (ev.filter_mono nhdsWithin_le_nhds)).exists
  have p := box_faces (bd _ hy') i j hij
  unfold h at p ⊢
  rw [sub_right_comm x,inner_sub_right (e j),inner_sub_right (e i) (x-o),
    real_inner_smul_right, real_inner_smul_right,gram j i,gram i i,
    if_neg (Ne.symm hij),if_pos rfl] at p
  linarith


lemma contract (ck : IsCompact K) (cv : Convex ℝ K) (ni : (interior K).Nonempty)
    (width : ∀ w : Space, ‖w‖ = 1 → (199 / 200) * diam K ≤
      sSup ((fun p : Space => ⟪w,p⟫_ℝ) '' K) - sInf ((fun p : Space => ⟪w,p⟫_ℝ) '' K)) :
    ∃ A ⊆ interior K, IsCompact A ∧ Convex ℝ A ∧ Wide (diam K) A := by
  obtain ⟨p,hp⟩ := ni
  have ne : K.Nonempty := ⟨p,interior_subset hp⟩
  let g (x : Space) := (0.005:ℝ) • p + (0.995:ℝ) • x
  have sub : g '' K ⊆ interior K := by
    rintro _ ⟨x,hx,rfl⟩
    exact cv.combo_interior_self_mem_interior hp hx (by norm_num : (0:ℝ) < 0.005)
      (by norm_num : (0:ℝ) ≤ 0.995) (by norm_num)
  refine ⟨g '' K,sub,ck.image (by unfold g; fun_prop),?_,?_,?_⟩
  · rintro _ ⟨x,hx,rfl⟩ _ ⟨y,hy,rfl⟩ a b ha hb hab
    refine ⟨_,cv hx hy ha hb hab,?_⟩
    unfold g
    rw [smul_add a,smul_add b,add_add_add_comm (a • _),← add_smul,hab,one_smul]
    module
  · intro x hx y hy
    exact dist_le_diam_of_mem ck.isBounded (interior_subset (sub hx)) (interior_subset (sub hy))
  · intro w
    by_cases hw : w = 0
    · exact ⟨g p,mem_image_of_mem _ (interior_subset hp),g p,mem_image_of_mem _
        (interior_subset hp),by simp [hw]⟩
    let q := ‖w‖⁻¹ • w
    have hw' := norm_pos_iff.mpr hw
    have qn : ‖q‖ = 1 := by
      rw [show q = ‖w‖⁻¹ • w by rfl,norm_smul,Real.norm_eq_abs,abs_of_pos (by positivity),
        inv_mul_cancel₀ hw'.ne']
    let f (x : Space) := ⟪q,x⟫_ℝ
    have cf : Continuous f := by unfold f; fun_prop
    obtain ⟨x,hx,ex⟩ := (ck.image cf).sSup_mem (ne.image f)
    obtain ⟨y,hy,ey⟩ := (ck.image cf).sInf_mem (ne.image f)
    have bound := width q qn
    change _ ≤ sSup (f '' K) - sInf (f '' K) at bound
    rw [← ex,← ey] at bound
    refine ⟨g x,mem_image_of_mem _ hx,g y,mem_image_of_mem _ hy,?_⟩
    have eq : ⟪w,g x-g y⟫_ℝ = 0.995 * ‖w‖ * (f x - f y) := by
      have eqw : ‖w‖ • q = w := by unfold q; rw [smul_smul,mul_inv_cancel₀ hw'.ne',one_smul]
      unfold f g
      nth_rw 1 [← eqw]
      rw [real_inner_smul_left,add_sub_add_left_eq_sub,inner_sub_right,
        real_inner_smul_right,real_inner_smul_right]
      ring
    rw [eq]
    nlinarith only [mul_le_mul_of_nonneg_left bound hw'.le,
      mul_nonneg (diam_nonneg (s := K)) hw'.le]

lemma move_wide (hw : Wide D A) (R : Space ≃ᵃⁱ[ℝ] Space) :
    Wide D (R '' A) := by
  constructor
  · rintro _ ⟨x,hx,rfl⟩ _ ⟨y,hy,rfl⟩
    rw [R.isometry.dist_eq]
    exact hw.1 _ hx _ hy
  · intro w
    obtain ⟨z,rfl⟩ := R.linearIsometryEquiv.surjective w
    obtain ⟨x,hx,y,hy,eq⟩ := hw.2 z
    refine ⟨_,mem_image_of_mem R hx,_,mem_image_of_mem R hy,?_⟩
    have p : R.linearIsometryEquiv (x-y) = R x - R y := R.map_vsub x y
    rw [← p, R.linearIsometryEquiv.inner_map_map, R.linearIsometryEquiv.norm_map]
    exact eq

end WideCage

open WideCage OMA.S_mo_379560 Set Metric

theorem OMA.solution : OMA.R_mo_379560_R1.H1 := by
  intro K ck cv ni width
  have ne : K.Nonempty := ni.mono interior_subset
  have nt : K.Nontrivial := by
    by_contra hn
    obtain ⟨x,hx⟩ := ne
    have sub : K ⊆ {x} := fun _ hy => (Set.not_nontrivial_iff.mp hn) hy hx
    have hh := ni.mono (interior_mono sub)
    rw [interior_singleton] at hh
    exact not_nonempty_empty hh
  have hD := Metric.diam_pos nt ck.isBounded
  obtain ⟨o,box⟩ := bounding ck ne
  refine ⟨v o (diam K),independent o hD,clear box,?_⟩
  intro F hf
  by_cases hit : ∃ t : Time, (bars (v o (diam K)) ∩
      interior ((fun x : Space => F (t,x)) '' K)).Nonempty
  · exact Or.inr hit
  left
  obtain ⟨A,sub,ca,cva,wa⟩ := contract ck cv ni width
  let R (t : Time) : Space ≃ᵢ Space :=
    ⟨Equiv.ofBijective (fun x => F (t,x)) ⟨(hf.2 t).1.injective,(hf.2 t).2⟩,(hf.2 t).1⟩
  have conv (t : Time) : Convex ℝ (body F A t) :=
    cva.affine_image (R t).toRealAffineIsometryEquiv.toAffineEquiv.toAffineMap
  have wide (t : Time) : Wide (diam K) (body F A t) :=
    move_wide wa (R t).toRealAffineIsometryEquiv
  have avoid (t : Time) : Disjoint (bars (v o (diam K))) (body F A t) := by
    rw [disjoint_left]
    intro x hx hx'
    apply hit
    refine ⟨t,x,hx,?_⟩
    change x ∈ interior ((R t).toHomeomorph '' K)
    rw [← Homeomorph.image_interior]
    exact image_mono sub hx'
  have lock := invariant ca hD wide conv avoid
  let zero : Time := ⟨0,by norm_num⟩
  have beginLock : Locked o (diam K) (body F A zero) := by
    have eq : (fun x => F (zero,x)) = id := funext (hf.1 zero rfl)
    rw [body,eq,image_id]
    exact start hD wa cva (fun x hx => box x (sub hx))
  have all := lock.eq_univ ⟨zero,beginLock⟩
  intro t
  have lt' : Locked o (diam K) (body F A t) :=
    show t ∈ {s | Locked o (diam K) (body F A s)} from all.symm ▸ mem_univ t
  obtain ⟨x,hx,ht⟩ := lt'.1
  exact ⟨x,image_mono (sub.trans interior_subset) hx,mem_hull hD ht⟩
