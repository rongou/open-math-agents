import OMAStatements.S_arxiv_2011_07244

namespace OMA.R_arxiv_2011_07244_R1

open OMA.S_arxiv_2011_07244

/- The model of radius r is Bogosel's equilateral curved three-cap body
   (arXiv:2610.36382, Section 2.2). Each cap is the intersection of all
   closed unit disks containing both the central r-disk and its apex.
   The three unit directions u have pairwise chord length √3. -/

/-- Compare a body at its own inradius to the equally spaced three caps. -/
def H1 : Prop :=
  ∀ K : Set Plane, IsUnitWidthBody K → ∀ p : ℝ, 1 < p →
    ∃ u : Fin 3 → Plane, (∀ i, ‖u i‖ = 1) ∧
      (∀ i j, i ≠ j → dist (u i) (u j) = Real.sqrt 3) ∧
      let r := inradius K
      firstEigenvalue K p ≤ firstEigenvalue
        (⋃ i : Fin 3, {x : Plane | ∀ c : Plane,
          Metric.closedBall 0 r ⊆ Metric.closedBall c 1 →
          (1 - r) • u i ∈ Metric.closedBall c 1 → x ∈ Metric.closedBall c 1}) p

/-- Compare the equilateral three-cap models across the admissible radii. -/
def H2 : Prop :=
  ∀ r : ℝ, 1 - 1 / Real.sqrt 3 ≤ r → r ≤ 1 / 2 →
    ∀ u : Fin 3 → Plane, (∀ i, ‖u i‖ = 1) →
      (∀ i j, i ≠ j → dist (u i) (u j) = Real.sqrt 3) →
      ∀ v : Fin 3 → Plane, (∀ i j, i ≠ j → dist (v i) (v j) = 1) →
        ∀ p : ℝ, 1 < p → firstEigenvalue
          (⋃ i : Fin 3, {x : Plane | ∀ c : Plane,
            Metric.closedBall 0 r ⊆ Metric.closedBall c 1 →
            (1 - r) • u i ∈ Metric.closedBall c 1 → x ∈ Metric.closedBall c 1}) p
          ≤ firstEigenvalue (reuleaux v) p

open Set Metric

theorem support_range {K : Set Plane} (hK : IsUnitWidthBody K) {u : Plane} (hu : ‖u‖ = 1) :
    ∃ a ∈ K, ∃ b ∈ K, inner ℝ u b - inner ℝ u a = 1 ∧
      ∀ z ∈ K, inner ℝ u a ≤ inner ℝ u z ∧ inner ℝ u z ≤ inner ℝ u b := by
  let S := (fun x : Plane => inner ℝ u x) '' K
  have hc : IsCompact S := hK.1.image (continuous_const.inner continuous_id)
  have hn : S.Nonempty := (hK.2.2.1.mono interior_subset).image _
  obtain ⟨a, ha, hmin⟩ := hc.sInf_mem hn
  obtain ⟨b, hb, hmax⟩ := hc.sSup_mem hn
  refine ⟨a, ha, b, hb, ?_, ?_⟩
  · simpa only [hmin, hmax] using (show sSup S - sInf S = 1 from hK.2.2.2 u hu)
  · intro z hz
    exact ⟨hmin.trans_le (csInf_le hc.bddBelow ⟨z,hz,rfl⟩),
      (le_csSup hc.bddAbove ⟨z,hz,rfl⟩).trans_eq hmax.symm⟩

theorem dist_le_one {K : Set Plane} (hK : IsUnitWidthBody K) {x y : Plane}
    (hx : x ∈ K) (hy : y ∈ K) : dist x y ≤ 1 := by
  by_cases h : x = y
  · simp [h]
  let u := ‖x-y‖⁻¹ • (x-y)
  have hp : 0 < ‖x-y‖ := norm_pos_iff.mpr (sub_ne_zero.mpr h)
  have hu : ‖u‖ = 1 := by simp [u, norm_smul, hp.ne']
  obtain ⟨a, ha, b, hb, hab, he⟩ := support_range hK hu
  have heq : inner ℝ u x - inner ℝ u y = ‖x-y‖ := by
    rw [← inner_sub_right, show u = _ from rfl, real_inner_smul_left,
      real_inner_self_eq_norm_sq]; field_simp
  rw [dist_eq_norm]
  linarith [(he x hx).2, (he y hy).1]

theorem mem_of_dist_le_one {K : Set Plane} (hK : IsUnitWidthBody K) {x : Plane}
    (hx : ∀ y ∈ K, dist x y ≤ 1) : x ∈ K := by
  by_contra hn
  obtain ⟨q,hq,hmin⟩ := exists_norm_eq_iInf_of_complete_convex
    (hK.2.2.1.mono interior_subset) hK.1.isComplete hK.2.1 x
  have hp : 0 < ‖x-q‖ := norm_pos_iff.mpr (sub_ne_zero.mpr (fun e => hn (e ▸ hq)))
  let u := ‖x-q‖⁻¹ • (x-q)
  have hu : ‖u‖ = 1 := by simp [u, norm_smul, hp.ne']
  obtain ⟨a,ha,b,hb,hab,hr⟩ := support_range hK hu
  have hpq := (norm_eq_iInf_iff_real_inner_le_zero hK.2.1 hq).mp hmin b hb
  have hqb : inner ℝ u b ≤ inner ℝ u q := by
    have : inner ℝ u (b-q) ≤ 0 := by
      rw [show u = _ from rfl, real_inner_smul_left]
      exact mul_nonpos_of_nonneg_of_nonpos (by positivity) hpq
    simpa [inner_sub_right] using this
  have hxq : inner ℝ u x - inner ℝ u q = ‖x-q‖ := by
    rw [← inner_sub_right, show u = _ from rfl, real_inner_smul_left,
      real_inner_self_eq_norm_sq]; field_simp
  have hxa := real_inner_le_norm u (x-a)
  rw [hu, one_mul, inner_sub_right, ← dist_eq_norm] at hxa
  linarith [hx a ha]

theorem admissible_radius_le_half {K : Set Plane} (hK : IsUnitWidthBody K)
    {r : ℝ} (hr : 0 ≤ r) {c : Plane} (hc : closedBall c r ⊆ K) : r ≤ 1 / 2 := by
  let e : Plane := EuclideanSpace.single 0 1
  have he : ‖e‖ = 1 := by simp [e]
  have hA : c + r • e ∈ closedBall c r := by
    simp [Metric.mem_closedBall, norm_smul, he, Real.norm_eq_abs, abs_of_nonneg hr]
  have hB : c - r • e ∈ closedBall c r := by
    simp [Metric.mem_closedBall, norm_smul, he, Real.norm_eq_abs, abs_of_nonneg hr]
  have hab := dist_le_one hK (hc hA) (hc hB)
  rw [dist_eq_norm, show c + r • e - (c - r • e) = (2*r) • e by module,
    norm_smul, he, mul_one, Real.norm_eq_abs, abs_of_nonneg (by positivity)] at hab
  linarith

theorem inradius_le_half {K : Set Plane} (hK : IsUnitWidthBody K) : inradius K ≤ 1 / 2 := by
  obtain ⟨x,hx⟩ := hK.2.2.1.mono interior_subset
  apply csSup_le
  · exact ⟨0, le_rfl, x, by simpa using hx⟩
  · rintro r ⟨hr,c,hc⟩
    exact admissible_radius_le_half hK hr hc

theorem ball_complement {K : Set Plane} (hK : IsUnitWidthBody K) {c : Plane} {R : ℝ}
    (hc : ∀ y ∈ K, dist c y ≤ R) : closedBall c (1-R) ⊆ K := by
  intro x hx
  apply mem_of_dist_le_one hK
  intro y hy
  have hxc : dist x c ≤ 1-R := hx
  linarith [dist_triangle x c y, hc y hy]

theorem norm_sub_square (x y : Plane) :
    ‖x-y‖^2 = ‖x‖^2 + ‖y‖^2 - 2*inner ℝ x y := by
  rw [← real_inner_self_eq_norm_sq, inner_sub_right, inner_sub_left, inner_sub_left,
    real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq, real_inner_comm y x]
  ring

theorem jung_norm_bound {z : Plane} (hz : 3 * ‖z‖^2 ≤ 1) : ‖z‖ ≤ 1/Real.sqrt 3 := by
  have hs : 0 < Real.sqrt 3 := by positivity
  have he : (Real.sqrt 3)^2 = 3 := Real.sq_sqrt (by norm_num)
  apply (le_div_iff₀ hs).2
  have hh : (‖z‖ * Real.sqrt 3)^2 ≤ 1 := by rwa [mul_pow, he, mul_comm]
  nlinarith [sq_nonneg (‖z‖ * Real.sqrt 3 - 1), norm_nonneg z]

theorem three_points_longest (x y : Plane)
    (hx : ‖x‖ ≤ ‖x-y‖) (hy : ‖y‖ ≤ ‖x-y‖) (hxy : ‖x-y‖ ≤ 1) :
    ∃ w : Plane, ‖w‖ ≤ 1/Real.sqrt 3 ∧
      ‖w-x‖ ≤ 1/Real.sqrt 3 ∧ ‖w-y‖ ≤ 1/Real.sqrt 3 := by
  let a := ‖x‖^2
  let b := ‖y‖^2
  let j := inner ℝ x y
  let c := ‖x-y‖^2
  have habc : c = a+b-2*j := norm_sub_square _ _
  have hax : a ≤ c := pow_le_pow_left₀ (norm_nonneg _) hx 2
  have hby : b ≤ c := pow_le_pow_left₀ (norm_nonneg _) hy 2
  have hc : c ≤ 1 := by simpa [c] using (pow_le_pow_left₀ (norm_nonneg _) hxy 2)
  have ha : 0 ≤ a := sq_nonneg _
  have hb : 0 ≤ b := sq_nonneg _
  have hsym : inner ℝ y x = inner ℝ x y := real_inner_comm _ _
  by_cases h : j ≤ 0
  · let w := (1/2 : ℝ) • (x + y)
    have hw : ‖w‖^2 = (a+b+2*j)/4 := by
      change ‖(1/2 : ℝ) • (x+y)‖^2 = _
      rw [norm_smul, show ‖(1/2 : ℝ)‖ = 1/2 by norm_num, mul_pow,
        ← real_inner_self_eq_norm_sq (x+y), inner_add_left, inner_add_right, inner_add_right,
        real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq, hsym]
      dsimp only [a,b,j]; ring
    have hA : w-x = (-1/2 : ℝ) • (x-y) := by dsimp only [w]; module
    have hB : w-y = (1/2 : ℝ) • (x-y) := by dsimp only [w]; module
    refine ⟨w, jung_norm_bound (by linarith), jung_norm_bound ?_, jung_norm_bound ?_⟩
    · rw [hA,norm_smul,show ‖(-1/2 : ℝ)‖ = 1/2 by norm_num, mul_pow]
      change 3*((1/2)^2*c) ≤ 1
      linarith
    · rw [hB,norm_smul,show ‖(1/2 : ℝ)‖ = 1/2 by norm_num, mul_pow]
      change 3*((1/2)^2*c) ≤ 1
      linarith
  · have hj : 0 < j := lt_of_not_ge h
    have hja : 2*j ≤ a := by linarith
    have hjb : 2*j ≤ b := by linarith
    have hprod : 4*j^2 ≤ a*b := by
      nlinarith [mul_le_mul hja hjb (by linarith : 0 ≤ 2*j) ha]
    let D := a*b-j^2
    have hD : 0 < D := by dsimp [D]; nlinarith [sq_pos_of_pos hj]
    let s := b*(a-j)/(2*D)
    let t := a*(b-j)/(2*D)
    let w := s • x + t • y
    have hwx : inner ℝ w x = a / 2 := by
      simp only [w, inner_add_left, real_inner_smul_left, real_inner_self_eq_norm_sq]
      rw [hsym]
      change s*a+t*j=a/2
      dsimp only [s,t]; field_simp [hD.ne']; dsimp [D]; ring
    have hwy : inner ℝ w y = b / 2 := by
      simp only [w, inner_add_left, real_inner_smul_left, real_inner_self_eq_norm_sq]
      change s*j+t*b=b/2
      dsimp only [s,t]; field_simp [hD.ne']; dsimp [D]; ring
    have hw : ‖w‖^2 = a*b*c/(4*D) := by
      rw [← real_inner_self_eq_norm_sq]
      calc
        inner ℝ w w = s * inner ℝ w x + t * inner ℝ w y := by
          change inner ℝ w (s • x + t • y) = _
          rw [inner_add_right,real_inner_smul_right,real_inner_smul_right]
        _ = a*b*c/(4*D) := by
          rw [hwx,hwy,habc]; dsimp only [s,t]; field_simp [hD.ne']; ring
    have hw' : 3 * ‖w‖^2 ≤ 1 := by
      rw [hw, ← mul_div_assoc, div_le_iff₀ (by positivity)]
      have hh := mul_le_mul_of_nonneg_left hc (mul_nonneg ha hb)
      dsimp only [D]; linarith
    have h1 : ‖w-x‖^2 = ‖w‖^2 := by rw [norm_sub_square,hwx]; change _ + a - 2*(a/2) = _; ring
    have h2 : ‖w-y‖^2 = ‖w‖^2 := by rw [norm_sub_square,hwy]; change _ + b - 2*(b/2) = _; ring
    exact ⟨w, jung_norm_bound hw', jung_norm_bound (by simpa only [h1] using hw'),
      jung_norm_bound (by simpa only [h2] using hw')⟩

theorem ordered_triangle (o a b : Plane)
    (ha : dist a o ≤ dist a b) (hb : dist b o ≤ dist a b) (hab : dist a b ≤ 1) :
    ∃ w : Plane, dist w o ≤ 1/Real.sqrt 3 ∧ dist w a ≤ 1/Real.sqrt 3 ∧
      dist w b ≤ 1/Real.sqrt 3 := by
  have he : a-o-(b-o)=a-b := by abel
  rw [dist_eq_norm] at ha hb hab
  obtain ⟨w,hwo,hwa,hwb⟩ := three_points_longest (a-o) (b-o)
    (by simpa only [he,dist_eq_norm] using ha) (by simpa only [he,dist_eq_norm] using hb)
    (by rwa [he])
  use w+o
  simpa only [dist_eq_norm, add_sub_cancel_right, show w+o-a=w-(a-o) by abel,
    show w+o-b=w-(b-o) by abel] using And.intro hwo (And.intro hwa hwb)

theorem jung_three_points (a b c : Plane) (hab : dist a b ≤ 1)
    (hbc : dist b c ≤ 1) (hca : dist c a ≤ 1) :
    ∃ w : Plane, dist w a ≤ 1/Real.sqrt 3 ∧ dist w b ≤ 1/Real.sqrt 3 ∧
      dist w c ≤ 1/Real.sqrt 3 := by
  by_cases ha : dist a b ≤ dist b c
  · by_cases hc : dist c a ≤ dist b c
    · exact ordered_triangle a b c (by rwa [dist_comm b a]) hc hbc
    · obtain ⟨w,hw1,hw2,hw3⟩ := ordered_triangle b c a
        (by rw [dist_comm c b]; linarith) (by linarith) hca
      exact ⟨w,hw3,hw1,hw2⟩
  · by_cases hc : dist c a ≤ dist a b
    · obtain ⟨w,hw1,hw2,hw3⟩ := ordered_triangle c a b
        (by rwa [dist_comm a c]) (by linarith) hab
      exact ⟨w,hw2,hw3,hw1⟩
    · obtain ⟨w,hw1,hw2,hw3⟩ := ordered_triangle b c a
        (by rw [dist_comm c b]; linarith) (by linarith) hca
      exact ⟨w,hw3,hw1,hw2⟩

lemma planar_ball_of_triples (K : Set Plane) (hK : K.Nonempty) (R : ℝ)
    (h : ∀ a ∈ K, ∀ b ∈ K, ∀ c ∈ K,
      ∃ w : Plane, dist w a ≤ R ∧ dist w b ≤ R ∧ dist w c ≤ R) :
    ∃ w : Plane, ∀ a ∈ K, dist w a ≤ R := by
  classical
  obtain ⟨q, hq⟩ := hK
  let F (a : K) := Metric.closedBall (a : Plane) R
  have hinter : (⋂ a : K, F a).Nonempty := by
    apply Convex.helly_theorem_compact' (𝕜 := ℝ)
      (fun a : K => convex_closedBall (a : Plane) R)
      (fun a : K => isCompact_closedBall (a : Plane) R)
    intro I hI
    have hcard : I.card ≤ 3 := by simpa [Plane] using hI
    have hcover : ∃ a b c : K, ∀ i ∈ I, i = a ∨ i = b ∨ i = c := by
      have hc : I.card = 0 ∨ I.card = 1 ∨ I.card = 2 ∨ I.card = 3 := by omega
      rcases hc with h0 | h1 | h2 | h3
      · obtain rfl := Finset.card_eq_zero.mp h0
        exact ⟨⟨q, hq⟩, ⟨q, hq⟩, ⟨q, hq⟩, by simp⟩
      · obtain ⟨a, rfl⟩ := Finset.card_eq_one.mp h1
        exact ⟨a, a, a, by simp⟩
      · obtain ⟨a, b, _, rfl⟩ := Finset.card_eq_two.mp h2
        exact ⟨a, b, b, by simp⟩
      · obtain ⟨a, b, c, _, _, _, rfl⟩ := Finset.card_eq_three.mp h3
        exact ⟨a, b, c, by simp⟩
    obtain ⟨a, b, c, hcover⟩ := hcover
    obtain ⟨w, ha, hb, hc⟩ := h a a.property b b.property c c.property
    refine ⟨w, Set.mem_iInter.mpr fun i => Set.mem_iInter.mpr fun hi => ?_⟩
    rcases hcover i hi with rfl | rfl | rfl
    exacts [ha, hb, hc]
  obtain ⟨w, hw⟩ := hinter
  exact ⟨w, fun a ha => Set.mem_iInter.mp hw ⟨a, ha⟩⟩

theorem sharp_inradius_bounds {K : Set Plane} (hK : IsUnitWidthBody K) :
    1 - 1 / Real.sqrt 3 ≤ inradius K ∧ inradius K ≤ 1 / 2 := by
  obtain ⟨w,hw⟩ := planar_ball_of_triples K (hK.2.2.1.mono interior_subset) (1/Real.sqrt 3)
    (fun a ha b hb c hc => jung_three_points a b c (dist_le_one hK ha hb)
      (dist_le_one hK hb hc) (dist_le_one hK hc ha))
  refine ⟨le_csSup ?_ ?_, inradius_le_half hK⟩
  · exact ⟨1/2, fun r ⟨hr,c,hc⟩ => admissible_radius_le_half hK hr hc⟩
  · have hs : 1 ≤ Real.sqrt 3 := by
      nlinarith [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 3), Real.sqrt_nonneg 3]
    exact ⟨sub_nonneg.mpr ((div_le_one (by positivity)).2 hs), w, ball_complement hK hw⟩

lemma triangle_variance (x a b c : Plane) :
    dist x a ^ 2 + dist x b ^ 2 + dist x c ^ 2 =
      3 * dist x ((1 / 3 : ℝ) • (a + b + c)) ^ 2 +
      (dist a b ^ 2 + dist a c ^ 2 + dist b c ^ 2) / 3 := by
  simp only [dist_eq_norm, ← real_inner_self_eq_norm_sq, inner_sub_left, inner_sub_right,
    inner_add_right, real_inner_smul_right, real_inner_comm]
  ring

lemma radius_add_dist_le_of_subset {x z : Plane} {r R : ℝ} (hr : 0 ≤ r)
    (h : 0 < dist x z) (hs : Metric.closedBall x r ⊆ Metric.closedBall z R) :
    r + dist x z ≤ R := by
  let t := r / dist x z
  have ht : 0 ≤ t := div_nonneg hr h.le
  have ht' : t * ‖x - z‖ = r := by
    rw [← dist_eq_norm]
    exact div_mul_cancel₀ _ h.ne'
  let y := x + t • (x - z)
  have hy : y ∈ Metric.closedBall x r := by
    change dist (x + t • (x - z)) x ≤ r
    rw [dist_eq_norm, add_sub_cancel_left, norm_smul_of_nonneg ht, ht']
  have hyz : y - z = (1 + t) • (x - z) := by
    dsimp [y]
    rw [add_smul, one_smul]
    abel
  have hdist : dist y z = r + dist x z := by
    rw [dist_eq_norm, hyz, norm_smul_of_nonneg (by linarith : 0 ≤ 1 + t), add_mul, one_mul,
      ht', add_comm, ← dist_eq_norm]
  rw [← hdist]
  exact hs hy

lemma equilateral_inradius (v : Fin 3 → Plane)
    (hv : ∀ i j, i ≠ j → dist (v i) (v j) = 1) :
    inradius (reuleaux v) = 1 - 1 / Real.sqrt 3 := by
  let d := 1 / Real.sqrt 3
  have hd : 0 < d := by dsimp [d]; positivity
  have hd2 : d ^ 2 = 1 / 3 := by
    dsimp [d]
    norm_num [div_pow, Real.sq_sqrt]
  have h01 := hv 0 1 (by decide)
  have h02 := hv 0 2 (by decide)
  have h12 := hv 1 2 (by decide)
  let g := (1 / 3 : ℝ) • (v 0 + v 1 + v 2)
  have hsum (x : Plane) : dist x (v 0) ^ 2 + dist x (v 1) ^ 2 + dist x (v 2) ^ 2 =
      3 * dist x g ^ 2 + 1 := by
    have h := triangle_variance x (v 0) (v 1) (v 2)
    rw [h01, h02, h12] at h
    norm_num [g] at h ⊢
    exact h
  have hg (i : Fin 3) : dist g (v i) = d := by
    have h := hsum (v i)
    have hn : 0 ≤ dist (v i) g := dist_nonneg
    rw [dist_comm g (v i)]
    fin_cases i <;>
      simp_all only [Fin.isValue, Fin.reduceFinMk, dist_self,
        dist_comm (v 1) (v 0), dist_comm (v 2) (v 0), dist_comm (v 2) (v 1),
        one_pow] <;> nlinarith only [h, hd2, hd, hn]
  have hfar (x : Plane) : ∃ i, d ≤ dist x (v i) := by
    by_contra! small
    have hs (i : Fin 3) : dist x (v i) ^ 2 < d ^ 2 := by
      nlinarith only [mul_pos (sub_pos.mpr (small i))
        (add_pos_of_pos_of_nonneg hd (dist_nonneg (x := x) (y := v i)))]
    linarith [hs 0, hs 1, hs 2, hsum x, sq_nonneg (dist x g)]
  let radii := {r : ℝ | 0 ≤ r ∧ ∃ x : Plane, Metric.closedBall x r ⊆ reuleaux v}
  have hmem : 1 - d ∈ radii := by
    refine ⟨by nlinarith only [hd2, hd], g, ?_⟩
    intro x hx
    refine Set.mem_iInter.mpr fun i => ?_
    apply Metric.closedBall_subset_closedBall' (x := g) (y := v i) _ hx
    rw [hg i]
    linarith
  have hub : ∀ r ∈ radii, r ≤ 1 - d := by
    rintro r ⟨hr, x, hx⟩
    obtain ⟨i, hi⟩ := hfar x
    have hsub : Metric.closedBall x r ⊆ Metric.closedBall (v i) 1 := by
      intro y hy
      exact Set.mem_iInter.mp (hx hy) i
    linarith [radius_add_dist_le_of_subset hr (hd.trans_le hi) hsub]
  exact le_antisymm (csSup_le ⟨_, hmem⟩ hub) (le_csSup ⟨_, hub⟩ hmem)

lemma reuleaux_compact (v : Fin 3 → Plane) : IsCompact (reuleaux v) :=
  (isCompact_closedBall (v 0) 1).of_isClosed_subset (isClosed_iInter fun _ => isClosed_closedBall)
    (Set.iInter_subset _ 0)

lemma interior_nonempty_of_inradius_pos {K : Set Plane} (hp : 0 < inradius K) :
    (interior K).Nonempty := by
  let radii := {r : ℝ | 0 ≤ r ∧ ∃ x : Plane, Metric.closedBall x r ⊆ K}
  change 0 < sSup radii at hp
  have hne : radii.Nonempty := by
    by_contra hn
    rw [Set.not_nonempty_iff_eq_empty.mp hn, Real.sSup_empty] at hp
    exact lt_irrefl _ hp
  obtain ⟨t, ⟨_, c, hc⟩, ht⟩ := exists_lt_of_lt_csSup hne hp
  have hb : Metric.ball c t ⊆ K := Metric.ball_subset_closedBall.trans hc
  exact ⟨c, (Metric.isOpen_ball.subset_interior_iff.mpr hb) (Metric.mem_ball_self ht)⟩

open MeasureTheory Filter Topology
open scoped ContDiff

lemma continuousOn_integral_rpow {g : Plane → ℝ}
    (hg : Continuous g) (hc : HasCompactSupport g) :
    ContinuousOn (fun p : ℝ => ∫ x, g x ^ p) (Ioi 0) := by
  apply continuousOn_integral_of_compact_support (k := tsupport g) hc
  · exact (hg.comp continuous_snd).continuousOn.rpow continuous_fst.continuousOn
      (fun z hz => Or.inr hz.1)
  · intro p x hp hx
    rw [image_eq_zero_of_notMem_tsupport hx, Real.zero_rpow hp.ne']

theorem smoothRayleigh_den_pos {f : Plane → ℝ}
    (hf : ContDiff ℝ ∞ f) (hc : HasCompactSupport f) (hne : f ≠ 0)
    {q : ℝ} (hq : 0 < q) : 0 < ∫ x, |f x| ^ q := by
  obtain ⟨x, hx⟩ := Function.ne_iff.mp hne
  change f x ≠ 0 at hx
  have hc' : HasCompactSupport (fun x => |f x| ^ q) :=
    hc.comp_left (g := fun t : ℝ => |t| ^ q) (by simp [Real.zero_rpow hq.ne'])
  exact (hf.continuous.abs.rpow_const (fun _ => Or.inr hq.le)
      ).integral_pos_of_hasCompactSupport_nonneg_nonzero hc'
        (fun y => Real.rpow_nonneg (abs_nonneg _) _) (Real.rpow_pos_of_pos (abs_pos.mpr hx) q).ne'

theorem exists_smooth_trial {K : Set Plane} (hi : (interior K).Nonempty) :
    ∃ f : Plane → ℝ, f ≠ 0 ∧ ContDiff ℝ ∞ f ∧ HasCompactSupport f ∧
      tsupport f ⊆ interior K := by
  obtain ⟨x, hx⟩ := hi
  obtain ⟨f, hsub, hc, hf, _, hfx⟩ := exists_contDiff_tsupport_subset (n := ⊤)
    (isOpen_interior.mem_nhds hx)
  refine ⟨f, ?_, hf, hc, hsub⟩
  intro h
  simp [h] at hfx

lemma trialValues_nonempty {K : Set Plane} (hi : (interior K).Nonempty) (p : ℝ) :
    {y : ℝ | ∃ f : Plane → ℝ, f ≠ 0 ∧ ContDiff ℝ ∞ f ∧ tsupport f ⊆ interior K ∧
      y = (∫ x, ‖fderiv ℝ f x‖ ^ p) / (∫ x, |f x| ^ p)}.Nonempty := by
  obtain ⟨f, hne, hf, _, hsub⟩ := exists_smooth_trial hi
  exact ⟨(∫ x, ‖fderiv ℝ f x‖ ^ p) / (∫ x, |f x| ^ p), f, hne, hf, hsub, rfl⟩

theorem firstEigenvalue_eventually_lt_add {K : Set Plane} (hK : IsCompact K)
    (hi : (interior K).Nonempty) {q ε : ℝ} (hq : 0 < q) (hε : 0 < ε) :
    ∀ᶠ p in 𝓝 q, firstEigenvalue K p < firstEigenvalue K q + ε := by
  let smoothRayleigh (f : Plane → ℝ) (p : ℝ) : ℝ :=
    (∫ x, ‖fderiv ℝ f x‖ ^ p) / (∫ x, |f x| ^ p)
  have continuousAt_smoothRayleigh {f : Plane → ℝ}
      (hf : ContDiff ℝ ∞ f) (hc : HasCompactSupport f) (hne : f ≠ 0)
      {q : ℝ} (hq : 0 < q) : ContinuousAt (smoothRayleigh f) q := by
    have hn := continuousOn_integral_rpow (hf.continuous_fderiv (by simp)).norm
      (hc.fderiv ℝ).norm
    have hd := continuousOn_integral_rpow hf.continuous.abs hc.abs
    exact (hn.continuousAt (isOpen_Ioi.mem_nhds hq)).div
      (hd.continuousAt (isOpen_Ioi.mem_nhds hq)) (smoothRayleigh_den_pos hf hc hne hq).ne'
  let trialValues (K : Set Plane) (p : ℝ) : Set ℝ :=
    {y | ∃ f : Plane → ℝ, f ≠ 0 ∧ ContDiff ℝ ∞ f ∧ tsupport f ⊆ interior K ∧
      y = smoothRayleigh f p}
  have trialValues_bddBelow (K : Set Plane) (p : ℝ) : BddBelow (trialValues K p) := by
    refine ⟨0, ?_⟩
    rintro y ⟨f, _, _, _, rfl⟩
    exact div_nonneg (integral_nonneg fun x => Real.rpow_nonneg (norm_nonneg _) _)
      (integral_nonneg fun x => Real.rpow_nonneg (abs_nonneg _) _)
  have firstEigenvalue_le_smoothRayleigh {K : Set Plane} {f : Plane → ℝ}
      (hne : f ≠ 0) (hf : ContDiff ℝ ∞ f) (hsub : tsupport f ⊆ interior K) (p : ℝ) :
      firstEigenvalue K p ≤ smoothRayleigh f p := by
    exact csInf_le (trialValues_bddBelow K p) ⟨f, hne, hf, hsub, rfl⟩
  obtain ⟨y, ⟨f, hne, hf, hsub, rfl⟩, hy⟩ :=
    Real.lt_sInf_add_pos (trialValues_nonempty hi q) hε
  have hc : HasCompactSupport f :=
    hK.of_isClosed_subset (isClosed_tsupport _) (hsub.trans interior_subset)
  have hevent := (continuousAt_smoothRayleigh hf hc hne hq).tendsto.eventually_lt_const hy
  filter_upwards [hevent] with p hp
  exact lt_of_le_of_lt (firstEigenvalue_le_smoothRayleigh hne hf hsub p) hp

lemma eigen_one_power_test {K : Set Plane} {f : Plane → ℝ} (hf : ContDiff ℝ ∞ f)
    (hc : HasCompactSupport f) (hs : tsupport f ⊆ interior K) (hn : f ≠ 0)
    {p : ℝ} (hp : 1 < p) (hp2 : p ≤ 2) :
    firstEigenvalue K 1 * (∫ x, |f x| ^ p) ≤ p * ∫ x, |f x|^(p-1) * ‖fderiv ℝ f x‖ := by
  let regularizedPower (p ε t : ℝ) : ℝ :=
    (t ^ 2 + ε) ^ (p / 2) - ε ^ (p / 2)
  have regularizedPower_zero (p ε : ℝ) : regularizedPower p ε 0 = 0 := by
    simp [regularizedPower]
  have regularizedPower_nonneg {p ε : ℝ} (hp : 0 ≤ p) (hε : 0 < ε) (t : ℝ) :
      0 ≤ regularizedPower p ε t :=
    sub_nonneg.mpr (Real.rpow_le_rpow hε.le (by nlinarith [sq_nonneg t]) (by linarith))
  have regularizedPower_pos {p ε t : ℝ} (hp : 0 < p) (hε : 0 < ε) (ht : t ≠ 0) :
      0 < regularizedPower p ε t :=
    sub_pos.mpr (Real.rpow_lt_rpow hε.le (by nlinarith [sq_pos_of_ne_zero ht]) (by linarith))
  have regularizedPower_smooth {p ε : ℝ} (hε : 0 < ε) : ContDiff ℝ ∞ (regularizedPower p ε) :=
    ((((contDiff_id.pow 2).add contDiff_const).rpow_const_of_ne
      (fun x : ℝ => by change x^2 + ε ≠ 0; positivity)).sub contDiff_const)
  have regularizedPower_derivative {p ε : ℝ} (hε : 0 < ε) (t : ℝ) :
      HasDerivAt (regularizedPower p ε) (p*t*(t^2+ε)^(p/2-1)) t := by
    have h0 : HasDerivAt (fun s : ℝ => s^2+ε) (2*t) t := by
      simpa using ((hasDerivAt_pow 2 t).add_const ε)
    have hd := (h0.rpow_const (p := p/2) (Or.inl (by positivity))).sub_const (ε^(p/2))
    rw [show p*t = 2*t*(p/2) by ring]
    exact hd
  have regularizedPower_sq_rpow (t q : ℝ) : (t^2) ^ q = |t| ^ (2*q) := by
    rw [Real.rpow_mul (abs_nonneg t), Real.rpow_two, sq_abs]
  have regularizedPower_derivative_bound {p ε : ℝ} (hp : 1 < p) (hp2 : p ≤ 2) (hε : 0 < ε)
      (t : ℝ) : |p*t*(t^2+ε)^(p/2-1)| ≤ p*|t|^(p-1) := by
    by_cases ht : t=0
    · subst t; simp [Real.zero_rpow (by linarith : p-1 ≠ 0)]
    have hr : 0 < t^2 := sq_pos_of_ne_zero ht
    have h := Real.rpow_le_rpow_of_nonpos hr (by linarith : t^2 ≤ t^2+ε) (by linarith : p/2-1 ≤ 0)
    rw [abs_mul, abs_mul, abs_of_pos (by linarith : 0 < p), abs_of_nonneg (Real.rpow_nonneg (by positivity : 0 ≤ t^2+ε) (p/2-1))]
    calc
      p * |t| * (t^2+ε)^(p/2-1) ≤ p * |t| * (t^2)^(p/2-1) :=
        mul_le_mul_of_nonneg_left h (by positivity)
      _ = p * |t|^(p-1) := by
        rw [regularizedPower_sq_rpow, mul_assoc, mul_comm |t|,
          ← Real.rpow_add_one (abs_ne_zero.mpr ht)]
        congr 2
        ring
  have regularizedPower_le {p ε : ℝ} (hp : 1 < p) (hp2 : p ≤ 2) (hε : 0 < ε) (t : ℝ) :
      regularizedPower p ε t ≤ |t|^p := by
    have h := Real.rpow_add_le_add_rpow (sq_nonneg t) hε.le (by linarith : 0 ≤ p/2) (by linarith)
    rw [regularizedPower_sq_rpow, show 2*(p/2)=p by ring] at h
    unfold regularizedPower
    linarith
  have regularized_fderiv_le {f : Plane → ℝ} (hf : ContDiff ℝ ∞ f)
      {p ε : ℝ} (hp : 1 < p) (hp2 : p ≤ 2) (hε : 0 < ε) (x : Plane) :
      ‖fderiv ℝ (regularizedPower p ε ∘ f) x‖ ≤ p * |f x|^(p-1) * ‖fderiv ℝ f x‖ := by
    have hd := (regularizedPower_derivative hε (f x) (p := p)).comp_hasFDerivAt x
      ((hf.differentiable (by simp)).differentiableAt.hasFDerivAt)
    rw [hd.fderiv, norm_smul, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_right (regularizedPower_derivative_bound hp hp2 hε _) (norm_nonneg _)
  have eigen_one_regularized {K : Set Plane} {f : Plane → ℝ} (hf : ContDiff ℝ ∞ f)
      (hc : HasCompactSupport f) (hs : tsupport f ⊆ interior K) (hn : f ≠ 0)
      {p ε : ℝ} (hp : 1 < p) (hp2 : p ≤ 2) (hε : 0 < ε) :
      firstEigenvalue K 1 * (∫ x, regularizedPower p ε (f x)) ≤
        p * ∫ x, |f x|^(p-1) * ‖fderiv ℝ f x‖ := by
    let g := regularizedPower p ε ∘ f
    have hg : ContDiff ℝ ∞ g := (regularizedPower_smooth hε).comp hf
    have hcG : HasCompactSupport g := hc.comp_left (regularizedPower_zero _ _)
    have hsG : tsupport g ⊆ interior K := (tsupport_comp_subset (regularizedPower_zero _ _) f).trans hs
    have hG0 : ∀ x, 0 ≤ g x := fun x => regularizedPower_nonneg (by linarith) hε _
    obtain ⟨y,hy⟩ : ∃ y, f y ≠ 0 := by simpa only [Function.ne_iff, Pi.zero_apply] using hn
    have hyG : g y ≠ 0 := (regularizedPower_pos (by linarith : 0 < p) hε hy).ne'
    have hG : g ≠ 0 := fun he => hyG (congrFun he y)
    have hden : 0 < ∫ x, g x := hg.continuous.integral_pos_of_hasCompactSupport_nonneg_nonzero
      hcG hG0 hyG
    have hq : firstEigenvalue K 1 ≤ (∫ x, ‖fderiv ℝ g x‖) / ∫ x, g x := by
      apply csInf_le
      · refine ⟨0, ?_⟩
        rintro q ⟨v,_,_,_,rfl⟩
        exact div_nonneg (integral_nonneg fun x => Real.rpow_nonneg (norm_nonneg _) _)
          (integral_nonneg fun x => Real.rpow_nonneg (abs_nonneg _) _)
      · refine ⟨g,hG,hg,hsG,?_⟩
        simp only [Real.rpow_eq_pow, Real.rpow_one, abs_of_nonneg (hG0 _)]
    have hW : Continuous (fun x => |f x|^(p-1) * ‖fderiv ℝ f x‖) :=
      (hf.continuous.abs.rpow_const fun _ => Or.inr (by linarith)).mul (hf.continuous_fderiv (by simp)).norm
    have hWt : HasCompactSupport (fun x => |f x|^(p-1) * ‖fderiv ℝ f x‖) :=
      (HasCompactSupport.comp_left (g := fun s : ℝ => |s|^(p-1)) hc
        (by simp [Real.zero_rpow (by linarith : p-1 ≠ 0)])).mul_right
    calc
      firstEigenvalue K 1 * (∫ x, regularizedPower p ε (f x)) ≤ ∫ x, ‖fderiv ℝ g x‖ :=
        (le_div_iff₀ hden).mp hq
      _ ≤ ∫ x, p * (|f x|^(p-1) * ‖fderiv ℝ f x‖) := by
        apply integral_mono
        · exact (hg.continuous_fderiv (by simp)).norm.integrable_of_hasCompactSupport
            ((hcG.fderiv ℝ).comp_left norm_zero)
        · exact (hW.integrable_of_hasCompactSupport hWt).const_mul _
        · intro x
          simpa only [mul_assoc] using regularized_fderiv_le hf hp hp2 hε x
      _ = _ := integral_const_mul _ _
  let e (n : ℕ) := (1/2 : ℝ)^n
  have he : ∀ n, 0 < e n := fun n => by dsimp [e]; positivity
  have ht : Tendsto e atTop (𝓝 0) := tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
  have hp0 : 0 < p/2 := by linarith
  have hall : Tendsto (fun n => ∫ x, regularizedPower p (e n) (f x)) atTop
      (𝓝 (∫ x, |f x|^p)) := by
    apply tendsto_integral_of_dominated_convergence (fun x => |f x|^p)
    · exact fun n => ((regularizedPower_smooth (he n)).comp hf).continuous.aestronglyMeasurable
    · exact (hf.continuous.abs.rpow_const (fun _ => Or.inr (by linarith))).integrable_of_hasCompactSupport
        (hc.comp_left (g := fun t : ℝ => |t|^p) (by simp [Real.zero_rpow (by linarith : p ≠ 0)]))
    · intro n
      apply Eventually.of_forall
      intro x
      rw [Real.norm_eq_abs, abs_of_nonneg (regularizedPower_nonneg (by linarith) (he n) _)]
      exact regularizedPower_le hp hp2 (he n) _
    · apply Eventually.of_forall
      intro x
      have h1 := ((ht.const_add ((f x)^2)).rpow_const (Or.inr hp0.le)).sub
        (ht.rpow_const (Or.inr hp0.le))
      simpa only [add_zero, Real.zero_rpow hp0.ne', sub_zero, regularizedPower_sq_rpow,
        show 2*(p/2)=p by ring, regularizedPower] using h1
  exact le_of_tendsto_of_tendsto (hall.const_mul (firstEigenvalue K 1)) tendsto_const_nhds
    (Eventually.of_forall fun n => eigen_one_regularized hf hc hs hn hp hp2 (he n))

theorem holder_for_test {f : Plane → ℝ} (hf : ContDiff ℝ ∞ f)
    (hc : HasCompactSupport f) {p : ℝ} (hp : 1 < p) :
    (∫ x, |f x| ^ (p-1) * ‖fderiv ℝ f x‖) ≤
      (∫ x, |f x| ^ p) ^ (1 - 1/p) * (∫ x, ‖fderiv ℝ f x‖ ^ p) ^ (1/p) := by
  have hq := (Real.HolderConjugate.conjExponent hp).symm
  have hp0 : 0 < p := by linarith
  have hpos : 0 < p - 1 := by linarith
  have hcont : Continuous (fun x => |f x| ^ (p-1)) :=
    hf.continuous.abs.rpow_const (fun _ => Or.inr hpos.le)
  have hc' : HasCompactSupport (fun x => |f x| ^ (p-1)) :=
    hc.abs.rpow_const hpos.ne'
  have ha : MemLp (fun x => |f x| ^ (p-1)) (ENNReal.ofReal (Real.conjExponent p)) volume :=
    hcont.memLp_of_hasCompactSupport hc'
  have hb : MemLp (fun x => ‖fderiv ℝ f x‖) (ENNReal.ofReal p) volume :=
    (hf.continuous_fderiv (by simp)).norm.memLp_of_hasCompactSupport (hc.fderiv (𝕜 := ℝ)).norm
  have h := integral_mul_le_Lp_mul_Lq_of_nonneg hq
    (Filter.Eventually.of_forall (fun x => Real.rpow_nonneg (abs_nonneg (f x)) _))
    (Filter.Eventually.of_forall (fun x => norm_nonneg (fderiv ℝ f x))) ha hb
  have hprod : (p - 1) * Real.conjExponent p = p := by
    rw [Real.conjExponent]; field_simp
  have hinv : 1 / Real.conjExponent p = 1 - 1 / p := by
    rw [Real.conjExponent]; field_simp
  simpa only [← Real.rpow_mul (abs_nonneg _), hprod, hinv] using h

theorem quotient_lower_of_power_test {M N C p : ℝ} (hM : 0 < M) (hN : 0 ≤ N)
    (hC : 0 ≤ C) (hp : 0 < p)
    (h : C*M ≤ p * (M ^ (1 - 1/p) * N ^ (1/p))) :
    (C/p)^p ≤ N/M := by
  have hh : C / p ≤ (N/M) ^ p⁻¹ := by
    rw [Real.div_rpow hN hM.le, le_div_iff₀ (Real.rpow_pos_of_pos hM _),
      div_mul_eq_mul_div, div_le_iff₀ hp]
    have hpow : M ^ (1-1/p) * M ^ p⁻¹ = M := by
      rw [← Real.rpow_add hM, one_div, sub_add_cancel, Real.rpow_one]
    have he := mul_le_mul_of_nonneg_right h (Real.rpow_nonneg hM.le p⁻¹)
    have hfact : (C * M ^ p⁻¹) * M ≤ (N ^ p⁻¹ * p) * M := by
      calc
        _ = C*M * M ^ p⁻¹ := by ring
        _ ≤ _ := he
        _ = (N ^ p⁻¹ * p) * (M ^ (1-1/p) * M ^ p⁻¹) := by rw [one_div p]; ring
        _ = _ := by rw [hpow]
    exact (le_of_mul_le_mul_right hfact hM)
  exact (Real.le_rpow_inv_iff_of_pos (div_nonneg hC hp.le) (div_nonneg hN hM.le) hp).mp hh

theorem power_lower_firstEigenvalue {K : Set Plane} (hk : IsCompact K)
    (hi : (interior K).Nonempty) {p : ℝ} (hp : 1 < p) (hp2 : p ≤ 2) :
    (firstEigenvalue K 1 / p)^p ≤ firstEigenvalue K p := by
  have hnonneg : 0 ≤ firstEigenvalue K 1 := by
    apply le_csInf (trialValues_nonempty hi 1)
    rintro q ⟨f, _, _, _, rfl⟩
    exact div_nonneg (integral_nonneg fun x => Real.rpow_nonneg (norm_nonneg _) _)
      (integral_nonneg fun x => Real.rpow_nonneg (abs_nonneg _) _)
  apply le_csInf (trialValues_nonempty hi p)
  rintro q ⟨f, hne, hf, hsub, rfl⟩
  have hc : HasCompactSupport f := hk.of_isClosed_subset (isClosed_tsupport _) (hsub.trans interior_subset)
  have hpos : 0 < p := by linarith
  have hbound := eigen_one_power_test hf hc hsub hne hp hp2
  apply quotient_lower_of_power_test (smoothRayleigh_den_pos hf hc hne hpos)
    (integral_nonneg fun x => Real.rpow_nonneg (norm_nonneg _) p) hnonneg hpos
  exact hbound.trans (mul_le_mul_of_nonneg_left (holder_for_test hf hc hp) hpos.le)

theorem tendsto_firstEigenvalue_one {K : Set Plane} (hk : IsCompact K)
    (hi : (interior K).Nonempty) :
    Tendsto (firstEigenvalue K) (𝓝[>] (1 : ℝ)) (𝓝 (firstEigenvalue K 1)) := by
  refine tendsto_order.mpr ⟨fun a ha => ?_, fun b hb => ?_⟩
  · have hc : ContinuousAt (fun p : ℝ => (firstEigenvalue K 1 / p)^p) 1 :=
      (continuousAt_const.div continuousAt_id one_ne_zero).rpow continuousAt_id (Or.inr zero_lt_one)
    have hφ : a < (firstEigenvalue K 1 / (1:ℝ))^(1:ℝ) := by simpa using ha
    have hnear := hc.tendsto.eventually_const_lt hφ
    filter_upwards [hnear.filter_mono nhdsWithin_le_nhds, self_mem_nhdsWithin,
      (gt_mem_nhds (show (1:ℝ) < 2 by norm_num)).filter_mono nhdsWithin_le_nhds] with p h h1 h2
    exact h.trans_le (power_lower_firstEigenvalue hk hi h1 h2.le)
  · have he := firstEigenvalue_eventually_lt_add hk hi (q := 1) zero_lt_one (sub_pos.mpr hb)
    simp only [add_sub_cancel] at he
    exact he.filter_mono nhdsWithin_le_nhds

theorem firstEigenvalue_one_le_of_forall_gt_one {A B : Set Plane}
    (ha : IsCompact A) (hiA : (interior A).Nonempty)
    (hb : IsCompact B) (hiB : (interior B).Nonempty)
    (h : ∀ p : ℝ, 1 < p → firstEigenvalue A p ≤ firstEigenvalue B p) :
    firstEigenvalue A 1 ≤ firstEigenvalue B 1 := by
  apply le_of_tendsto_of_tendsto (tendsto_firstEigenvalue_one ha hiA) (tendsto_firstEigenvalue_one hb hiB)
  filter_upwards [self_mem_nhdsWithin] with p hp using h p hp

theorem main : H1 → H2 → type_of% @OMA.S_arxiv_2011_07244.main := by
  intro h1 h2 v hv K hK
  obtain ⟨hlo, hhi⟩ := sharp_inradius_bounds hK
  have hs : 1 < Real.sqrt 3 := by
    nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3), Real.sqrt_nonneg 3]
  have hpos : 0 < 1 - 1 / Real.sqrt 3 :=
    sub_pos.mpr ((div_lt_iff₀ (by linarith : 0 < Real.sqrt 3)).2 (by linarith))
  have spectral (p : ℝ) (hp : 1 < p) : firstEigenvalue K p ≤ firstEigenvalue (reuleaux v) p := by
    obtain ⟨u, hu, hside, hcap⟩ := h1 K hK p hp
    exact hcap.trans (h2 (inradius K) hlo hhi u hu hside v hv p hp)
  constructor
  · intro p hp
    rcases hp.eq_or_lt with rfl | hp
    · apply firstEigenvalue_one_le_of_forall_gt_one hK.1 hK.2.2.1 (reuleaux_compact v) _ spectral
      exact interior_nonempty_of_inradius_pos ((equilateral_inradius v hv).symm ▸ hpos)
    · exact spectral p hp
  · rw [equilateral_inradius v hv]
    exact inv_anti₀ hpos hlo

end OMA.R_arxiv_2011_07244_R1
