import OMAStatements.S_mo_246936

-- Crux: For every n ≥ 2, every nonempty open convex D ⊆ ℝⁿ and every bijection
-- f : D → D taking every closed segment onto a closed segment, there exists a
-- function w : ℝⁿ → ℝ such that for every x ∈ D, w x > 0, and for every x,y ∈ D
-- and every t > 0, writing u = (x + t • y)/(1+t), one has
-- w u = (w x + t * w y)/(1+t) and
-- w u • f u = ((w x) • f x + (t * w y) • f y)/(1+t).

open Set
open AffineMap

namespace OMA.Mo246936

noncomputable section

variable {n : ℕ}
private abbrev V (n : ℕ) := Fin n → ℝ
variable {D : Set (V n)} {f : V n → V n}

private def mix (t : ℝ) (x y : V n) : V n :=
  fun i => (x i + t * y i) / (1 + t)

private theorem mix_line (t : ℝ) (ht : 0 < t) (x y : V n) :
    mix t x y = lineMap x y (t / (1 + t)) := by
  ext i
  simp [mix, lineMap_apply_module, smul_eq_mul]
  field_simp
  <;> ring

private theorem mix_same (t : ℝ) (ht : 0 < t) (x : V n) : mix t x x = x := by
  rw [mix_line t ht]
  simp

private theorem mix_mem (hd : Convex ℝ D) {x y : V n} (hx : x ∈ D) (hy : y ∈ D)
    {t : ℝ} (ht : 0 < t) : mix t x y ∈ D := by
  rw [mix_line t ht]
  apply hd.segment_subset hx hy
  rw [segment_eq_image_lineMap]
  refine ⟨_, ⟨by positivity, (div_le_iff₀ (by positivity)).2 (by linarith)⟩, rfl⟩

private theorem mix_inj {x y : V n} (hxy : x ≠ y)
    {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (he : mix a x y = mix b x y) : a = b := by
  rw [mix_line a ha, mix_line b hb] at he
  have h := lineMap_injective ℝ hxy he
  field_simp at h
  linarith

private theorem mix_ne {x y : V n} (hxy : x ≠ y) {a : ℝ} (ha : 0 < a) :
    mix a x y ≠ x ∧ mix a x y ≠ y := by
  rw [mix_line a ha]
  constructor
  · intro h
    have he := lineMap_injective ℝ hxy (h.trans (lineMap_apply_zero x y).symm)
    exact (ne_of_gt (show 0 < a / (1 + a) by positivity)) he
  · intro h
    have he := lineMap_injective ℝ hxy (h.trans (lineMap_apply_one x y).symm)
    have hh := (div_eq_iff (show 1 + a ≠ 0 by positivity)).1 he
    linarith

private theorem line_line (x y : V n) (a b t : ℝ) :
    lineMap (lineMap x y a) (lineMap x y b) t = lineMap x y ((1-t)*a+t*b) := by
  ext i
  simp [lineMap_apply_module, smul_eq_mul]
  ring

private theorem line_mem_segment (x y : V n) {a b c : ℝ}
    (hab : a ≤ b) (hac : a ≤ c) (hcb : c ≤ b) :
    lineMap x y c ∈ segment ℝ (lineMap x y a) (lineMap x y b) := by
  rcases hab.eq_or_lt with rfl | hab
  · rw [le_antisymm hcb hac]
    exact left_mem_segment _ _ _
  rw [segment_eq_image_lineMap]
  have hp : 0 < b - a := sub_pos.mpr hab
  refine ⟨(c-a)/(b-a), ⟨div_nonneg (sub_nonneg.mpr hac) hp.le,
    (div_le_one hp).2 (by linarith)⟩, ?_⟩
  rw [line_line]
  congr 1
  field_simp
  <;> ring

private theorem line_segments_inter {x y : V n} (hxy : x ≠ y) {t : ℝ}
    (ht : t ∈ Icc (0 : ℝ) 1) {p : V n}
    (hl : p ∈ segment ℝ x (lineMap x y t))
    (hr : p ∈ segment ℝ (lineMap x y t) y) : p = lineMap x y t := by
  rw [segment_eq_image_lineMap] at hl hr
  obtain ⟨a, ha, hea⟩ := hl
  obtain ⟨b, hb, heb⟩ := hr
  have ea := line_line x y 0 t a
  have eb := line_line x y t 1 b
  rw [lineMap_apply_zero] at ea
  rw [lineMap_apply_one] at eb
  rw [ea] at hea
  rw [eb] at heb
  have h := lineMap_injective ℝ hxy (hea.trans heb.symm)
  have h₁ : a * t ≤ t := by nlinarith [mul_nonneg (sub_nonneg.mpr ha.2) ht.1]
  have h₂ : t ≤ (1-b)*t+b := by nlinarith [mul_nonneg hb.1 (sub_nonneg.mpr ht.2)]
  rw [← hea]
  congr 1
  linarith

private theorem image_segment_exact (hd : Convex ℝ D) (hi : InjOn f D)
    (hs : ∀ x ∈ D, ∀ y ∈ D, ∃ a b, f '' segment ℝ x y = segment ℝ a b)
    {x y : V n} (hx : x ∈ D) (hy : y ∈ D) :
    f '' segment ℝ x y = segment ℝ (f x) (f y) := by
  by_cases he : x = y
  · subst y
    simp
  obtain ⟨a, b, hab⟩ := hs x hx y hy
  have hm₁ : f x ∈ segment ℝ a b := hab ▸ mem_image_of_mem f (left_mem_segment _ _ _)
  have hm₂ : f y ∈ segment ℝ a b := hab ▸ mem_image_of_mem f (right_mem_segment _ _ _)
  have habne : a ≠ b := by
    intro h
    subst b
    simp at hm₁ hm₂
    exact he (hi hx hy (hm₁.trans hm₂.symm))
  have first_endpoint : ∀ a' b' : V n, a' ≠ b' →
      f '' segment ℝ x y = segment ℝ a' b' → a' = f x ∨ a' = f y := by
    intro a' b' hne hh
    by_contra! h
    have ha' : a' ∈ segment ℝ a' b' := left_mem_segment _ _ _
    obtain ⟨p, hp, hfp⟩ := hh.symm ▸ ha'
    have hpD := hd.segment_subset hx hy hp
    obtain ⟨c, hc, rfl⟩ := (segment_eq_image_lineMap ℝ x y) ▸ hp
    have hfx := hh ▸ mem_image_of_mem f (left_mem_segment ℝ x y)
    have hfy := hh ▸ mem_image_of_mem f (right_mem_segment ℝ x y)
    rw [segment_eq_image_lineMap] at hfx hfy
    obtain ⟨s, hsc, hse⟩ := hfx
    obtain ⟨t, htc, hte⟩ := hfy
    have hs' : 0 < s := lt_of_le_of_ne hsc.1 (by
      intro h0
      exact h.1 (by simpa [← h0] using hse))
    have ht' : 0 < t := lt_of_le_of_ne htc.1 (by
      intro h0
      exact h.2 (by simpa [← h0] using hte))
    let q := lineMap a' b' (min s t)
    have hqa : q ≠ a' := by
      intro heq
      exact (lt_min hs' ht').ne' (lineMap_injective ℝ hne
        (heq.trans (lineMap_apply_zero a' b').symm))
    have hql : q ∈ segment ℝ a' (f x) := by
      rw [← hse]
      simpa only [lineMap_apply_zero] using line_mem_segment a' b' hsc.1 (le_of_lt (lt_min hs' ht')) (min_le_left _ _)
    have hqr : q ∈ segment ℝ a' (f y) := by
      rw [← hte]
      simpa only [lineMap_apply_zero] using line_mem_segment a' b' htc.1 (le_of_lt (lt_min hs' ht')) (min_le_right _ _)
    obtain ⟨aL, bL, hL⟩ := hs x hx (lineMap x y c) hpD
    obtain ⟨aR, bR, hR⟩ := hs (lineMap x y c) hpD y hy
    have eL : q ∈ f '' segment ℝ x (lineMap x y c) := by
      rw [hL]
      apply (convex_segment aL bL).segment_subset _ _ hql
      · rw [← hL, ← hfp]
        exact mem_image_of_mem _ (right_mem_segment _ _ _)
      · rw [← hL]
        exact mem_image_of_mem _ (left_mem_segment _ _ _)
    have eR : q ∈ f '' segment ℝ (lineMap x y c) y := by
      rw [hR]
      apply (convex_segment aR bR).segment_subset _ _ hqr
      · rw [← hR, ← hfp]
        exact mem_image_of_mem _ (left_mem_segment _ _ _)
      · rw [← hR]
        exact mem_image_of_mem _ (right_mem_segment _ _ _)
    obtain ⟨pL, hpL, eqL⟩ := eL
    obtain ⟨pR, hpR, eqR⟩ := eR
    have ee := hi (hd.segment_subset hx hpD hpL) (hd.segment_subset hpD hy hpR)
      (eqL.trans eqR.symm)
    subst pR
    exact hqa (eqL.symm.trans ((congrArg f (line_segments_inter he hc hpL hpR)).trans hfp))
  have ha := first_endpoint a b habne hab
  have hb := first_endpoint b a habne.symm (hab.trans (segment_symm ℝ a b))
  rw [hab]
  rcases ha with ha | ha <;> rcases hb with hb | hb
  · exact (habne (ha.trans hb.symm)).elim
  · rw [ha, hb]
  · rw [ha, hb, segment_symm]
  · exact (habne (ha.trans hb.symm)).elim

private theorem exists_ratio (hd : Convex ℝ D) (hi : InjOn f D)
    (hs : ∀ x ∈ D, ∀ y ∈ D, f '' segment ℝ x y = segment ℝ (f x) (f y))
    {x y : V n} (hx : x ∈ D) (hy : y ∈ D) (hxy : x ≠ y)
    {t : ℝ} (ht : 0 < t) :
    ∃ a > 0, f (mix t x y) = mix a (f x) (f y) := by
  have hh : mix t x y ∈ segment ℝ x y := mix_mem (convex_segment x y)
    (left_mem_segment _ _ _) (right_mem_segment _ _ _) ht
  have hm := hs x hx y hy ▸ mem_image_of_mem f hh
  rw [segment_eq_image_lineMap] at hm
  obtain ⟨s, ⟨hs0, hs1⟩, he⟩ := hm
  have hmD := hd.segment_subset hx hy hh
  have h0 : 0 < s := lt_of_le_of_ne hs0 (by
    intro e
    exact (mix_ne hxy ht).1 (hi hmD hx (by simpa [← e] using he.symm)))
  have h1 : s < 1 := lt_of_le_of_ne hs1 (by
    intro e
    exact (mix_ne hxy ht).2 (hi hmD hy (by simpa [e] using he.symm)))
  have ha : 0 < s / (1 - s) := div_pos h0 (sub_pos.mpr h1)
  refine ⟨_, ha, ?_⟩
  rw [mix_line _ ha, ← he]
  congr 1
  field_simp [show 1 - s ≠ 0 by linarith]
  <;> ring

private def tri (x y z : V n) : Prop :=
  ∃ i j, (y i - x i) * (z j - x j) ≠ (y j - x j) * (z i - x i)

private theorem tri_open (x y : V n) : IsOpen {z | tri x y z} := by
  have he : {z | tri x y z} = ⋃ i, ⋃ j,
      {z | (y i - x i) * (z j - x j) ≠ (y j - x j) * (z i - x i)} := by
    ext z
    simp [tri]
  rw [he]
  exact isOpen_iUnion (fun i => isOpen_iUnion (fun j =>
    isOpen_ne_fun (continuous_const.mul ((continuous_apply j).sub continuous_const))
      (continuous_const.mul ((continuous_apply i).sub continuous_const))))

private theorem tri_exists (hn : 2 ≤ n) {S : Set (V n)} (hs : IsOpen S) (hne : S.Nonempty)
    {x y : V n} (hxy : x ≠ y) : ∃ z ∈ S, tri x y z := by
  classical
  obtain ⟨i, hi⟩ : ∃ i, y i ≠ x i := by
    by_contra! h
    exact hxy (funext fun i => (h i).symm)
  obtain ⟨j, hj⟩ : ∃ j : Fin n, j ≠ i := by
    let j₀ : Fin n := ⟨0, by omega⟩
    let j₁ : Fin n := ⟨1, by omega⟩
    by_cases h : j₀ = i
    · refine ⟨j₁, ?_⟩
      intro e
      have he : j₀ = j₁ := h.trans e.symm
      have := congrArg Fin.val he
      simp [j₀, j₁] at this
    · exact ⟨j₀, h⟩
  obtain ⟨p, hp⟩ := hne
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 hs p hp
  by_cases h : tri x y p
  · exact ⟨p, hp, h⟩
  let z : V n := fun k => p k + if k = j then ε / 2 else 0
  have hz : z ∈ S := by
    apply hball
    rw [Metric.mem_ball, dist_eq_norm, pi_norm_lt_iff hε]
    intro k
    simp only [Pi.sub_apply, Real.norm_eq_abs, z]
    split_ifs <;> rw [abs_lt] <;> constructor <;> linarith
  refine ⟨z, hz, i, j, ?_⟩
  have he : (y i - x i) * (p j - x j) = (y j - x j) * (p i - x i) :=
    not_ne_iff.mp fun h' => h ⟨i, j, h'⟩
  intro hz'
  have hh : (y i - x i) * (ε / 2) = 0 := by
    simp [z, Ne.symm hj] at hz'
    linear_combination hz' - he
  exact (mul_ne_zero (sub_ne_zero.mpr hi) (by positivity)) hh

private def triple (a b : ℝ) (x y z : V n) : V n :=
  fun i => (x i + a * y i + b * z i) / (1 + a + b)

private theorem triple_inj {x y z : V n} (h : tri x y z) {a b c d : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hd : 0 < d)
    (he : triple a b x y z = triple c d x y z) : a = c ∧ b = d := by
  obtain ⟨i, j, hij⟩ := h
  let A := a * (1+c+d) - c * (1+a+b)
  let B := b * (1+c+d) - d * (1+a+b)
  have eqn (k : Fin n) : A * (y k - x k) + B * (z k - x k) = 0 := by
    have h' := congrFun he k
    simp only [triple] at h'
    have h'' := (div_eq_div_iff (by positivity) (by positivity)).mp h'
    dsimp [A, B]
    linear_combination h''
  have hA : A = 0 := by
    apply (mul_eq_zero.mp (show A * ((y i-x i)*(z j-x j)-(y j-x j)*(z i-x i)) = 0 by
      linear_combination (z j-x j) * eqn i - (z i-x i) * eqn j)).resolve_right
    exact sub_ne_zero.mpr hij
  have hB : B = 0 := by
    apply (mul_eq_zero.mp (show B * ((y i-x i)*(z j-x j)-(y j-x j)*(z i-x i)) = 0 by
      linear_combination (y i-x i) * eqn j - (y j-x j) * eqn i)).resolve_right
    exact sub_ne_zero.mpr hij
  have heq : 1+c+d = 1+a+b := by
    dsimp [A, B] at hA hB
    linear_combination -hA - hB
  have hne : 1 + a + b ≠ 0 := by positivity
  change a * (1+c+d) - c * (1+a+b) = 0 at hA
  change b * (1+c+d) - d * (1+a+b) = 0 at hB
  rw [heq, ← sub_mul] at hA hB
  exact ⟨sub_eq_zero.mp ((mul_eq_zero.mp hA).resolve_right hne),
    sub_eq_zero.mp ((mul_eq_zero.mp hB).resolve_right hne)⟩

private theorem mix_xy_z (x y z : V n) {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    mix b (mix a x y) z = triple a (b*(1+a)) x y z := by
  ext i
  simp only [mix, triple]
  field_simp
  <;> ring

private theorem mix_xz_y (x y z : V n) {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    mix b (mix a x z) y = triple (b*(1+a)) a x y z := by
  ext i
  simp only [mix, triple]
  field_simp
  <;> ring

private theorem mix_x_yz (x y z : V n) {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    mix a x (mix b y z) = triple (a/(1+b)) (a*b/(1+b)) x y z := by
  ext i
  simp only [mix, triple]
  field_simp
  <;> ring

private theorem mix_chord (x y z : V n) {s t u : ℝ} (hs : 0 < s) (ht : 0 < t) (hu : 0 < u) :
    mix u (mix s x y) (mix t x z) =
      triple (s*(1+t)/(1+t+u*(1+s))) (u*t*(1+s)/(1+t+u*(1+s))) x y z := by
  ext i
  simp only [mix, triple]
  field_simp
  <;> ring

-- Compare three ways to reach the same point by joining a vertex to its opposite edge.
private theorem triple_chart (hd : Convex ℝ D)
    (r : V n → V n → ℝ → ℝ) (hp : ∀ x y t, 0 < r x y t)
    (hr : ∀ x ∈ D, ∀ y ∈ D, ∀ t > 0, f (mix t x y) = mix (r x y t) (f x) (f y))
    {x y z : V n} (hx : x ∈ D) (hy : y ∈ D) (hz : z ∈ D) (htri : tri (f x) (f y) (f z))
    {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    f (triple a b x y z) = triple (r x y a) (r x z b) (f x) (f y) (f z) ∧
      r x z b = r x y a * r y z (b/a) := by
  let u := b/(1+a)
  let v := a/(1+b)
  let w := a+b
  let t := b/a
  have hu : 0 < u := by dsimp [u]; positivity
  have hv : 0 < v := by dsimp [v]; positivity
  have hw : 0 < w := by dsimp [w]; positivity
  have ht : 0 < t := by dsimp [t]; positivity
  have h₁ : mix u (mix a x y) z = triple a b x y z := by
    rw [mix_xy_z x y z ha hu]
    congr 1
    dsimp [u]
    field_simp
  have h₂ : mix v (mix b x z) y = triple a b x y z := by
    rw [mix_xz_y x y z hb hv]
    congr 1
    dsimp [v]
    field_simp
  have h₃ : mix w x (mix t y z) = triple a b x y z := by
    rw [mix_x_yz x y z hw ht]
    have hta : 1 + t ≠ 0 := by positivity
    congr 1 <;> dsimp [w, t] at * <;> field_simp <;> ring
  let A := r x y a
  let B := r x z b
  let C := r y z t
  let U := r (mix a x y) z u
  let W := r x (mix t y z) w
  have hA : 0 < A := hp ..
  have hB : 0 < B := hp ..
  have hC : 0 < C := hp ..
  have hU : 0 < U := hp ..
  have hW : 0 < W := hp ..
  have e₁ : f (triple a b x y z) = triple A (U*(1+A)) (f x) (f y) (f z) := by
    rw [← h₁, hr _ (mix_mem hd hx hy ha) z hz _ hu, hr x hx y hy _ ha]
    exact mix_xy_z _ _ _ hA hU
  have e₂ : f (triple a b x y z) =
      triple (r (mix b x z) y v * (1+B)) B (f x) (f y) (f z) := by
    rw [← h₂, hr _ (mix_mem hd hx hz hb) y hy _ hv, hr x hx z hz _ hb]
    exact mix_xz_y _ _ _ hB (hp ..)
  have e₃ : f (triple a b x y z) = triple (W/(1+C)) (W*C/(1+C)) (f x) (f y) (f z) := by
    rw [← h₃, hr x hx _ (mix_mem hd hy hz ht) _ hw, hr y hy z hz _ ht]
    exact mix_x_yz _ _ _ hW hC
  have hb' := (triple_inj htri hA (by positivity) (by have := hp (mix b x z) y v; positivity)
    hB (e₁.symm.trans e₂)).2
  rw [hb'] at e₁
  obtain ⟨eA, eB⟩ := triple_inj htri hA hB (by positivity) (by positivity) (e₁.symm.trans e₃)
  refine ⟨e₁, ?_⟩
  change B = A*C
  rw [eA, eB]
  ring

private theorem positive_map_id (g : ℝ → ℝ) (hp : ∀ t > 0, 0 < g t)
    (h1 : g 1 = 1)
    (ha : ∀ a b, 0 < a → 0 < b → g (a+b) = g a + g b)
    (hm : ∀ a b, 0 < a → 0 < b → g (a*b) = g a * g b) :
    ∀ t > 0, g t = t := by
  have hs (a b : ℝ) (ha' : 0 < a) (hab : a < b) : g a < g b := by
    have h := ha a (b-a) ha' (sub_pos.mpr hab)
    rw [show a+(b-a)=b by ring] at h
    linarith [hp (b-a) (sub_pos.mpr hab)]
  have hnat (m : ℕ) (hm' : 0 < m) : g m = m := by
    induction m with
    | zero => omega
    | succ m ih =>
      by_cases he : m = 0
      · subst m
        simpa using h1
      rw [Nat.cast_succ, ha _ _ (by exact_mod_cast (show 0 < m by omega)) zero_lt_one,
        ih (by omega), h1]
  have hrat (q : ℚ) (hq : 0 < (q : ℝ)) : g q = q := by
    have hnum : 0 < q.num := Rat.num_pos.2 (Rat.cast_pos.1 hq)
    have hn : ((q.num.toNat : ℕ) : ℝ) = (q.num : ℝ) := by
      exact_mod_cast Int.toNat_of_nonneg hnum.le
    have hd : 0 < (q.den : ℝ) := by exact_mod_cast q.den_pos
    have hq' : (q : ℝ) * (q.den : ℝ) = (q.num.toNat : ℝ) := by
      rw [Rat.cast_def, hn]
      field_simp
    have hh := hm (q : ℝ) q.den hq hd
    rw [hq', hnat _ (by omega), hnat _ q.den_pos] at hh
    exact (mul_right_cancel₀ hd.ne' (hh.symm.trans hq'.symm))
  intro t ht
  rcases lt_trichotomy (g t) t with h | h | h
  · obtain ⟨q, hq₁, hq₂⟩ := exists_rat_btwn h
    have hq : 0 < (q : ℝ) := (hp t ht).trans hq₁
    have hh := hs (q : ℝ) t hq hq₂
    rw [hrat q hq] at hh
    linarith
  · exact h
  · obtain ⟨q, hq₁, hq₂⟩ := exists_rat_btwn h
    have hh := hs t (q : ℝ) ht hq₁
    rw [hrat q (ht.trans hq₁)] at hh
    linarith

private theorem triangle_ratios (hd : Convex ℝ D)
    (r : V n → V n → ℝ → ℝ) (hp : ∀ x y t, 0 < r x y t)
    (hr : ∀ x ∈ D, ∀ y ∈ D, ∀ t > 0, f (mix t x y) = mix (r x y t) (f x) (f y))
    {x y z : V n} (hx : x ∈ D) (hy : y ∈ D) (hz : z ∈ D) (ht : tri (f x) (f y) (f z)) :
    (∀ t > 0, r x y t = t * r x y 1) ∧ r x z 1 = r x y 1 * r y z 1 := by
  have hC (a b : ℝ) (ha : 0 < a) (hb : 0 < b) :
      r x z (a*b) = r x y a * r y z b := by
    have h := (triple_chart hd r hp hr hx hy hz ht ha (mul_pos ha hb)).2
    rwa [show a*b/a=b by field_simp] at h
  have h₁ := hC 1 1 zero_lt_one zero_lt_one
  rw [one_mul] at h₁
  have hxy₀ : r x y 1 ≠ 0 := (hp ..).ne'
  have hyz₀ : r y z 1 ≠ 0 := (hp ..).ne'
  have hxz₀ : r x z 1 ≠ 0 := (hp ..).ne'
  have hxy₀ : r x y 1 ≠ 0 := (hp ..).ne'
  have hyz₀ : r y z 1 ≠ 0 := (hp ..).ne'
  have hxz₀ : r x z 1 ≠ 0 := (hp ..).ne'
  let g (t : ℝ) := r x z t / r x z 1
  have hg (t : ℝ) : 0 < g t := div_pos (hp ..) (hp ..)
  have g₁ : g 1 = 1 := div_self (hp ..).ne'
  have hxy (t : ℝ) (ht : 0 < t) : r x y t = r x y 1 * g t := by
    have h := hC t 1 ht zero_lt_one
    rw [mul_one] at h
    dsimp [g]
    rw [h, h₁]
    field_simp [hxy₀, hyz₀, hxz₀] <;> ring
  have hyz (t : ℝ) (ht : 0 < t) : r y z t = r y z 1 * g t := by
    have h := hC 1 t zero_lt_one ht
    rw [one_mul] at h
    dsimp [g]
    rw [h, h₁]
    field_simp [hxy₀, hyz₀, hxz₀] <;> ring
  have hmul (a b : ℝ) (ha : 0 < a) (hb : 0 < b) : g (a*b) = g a * g b := by
    change r x z (a*b) / r x z 1 = _
    rw [hC a b ha hb, hxy a ha, hyz b hb, h₁]
    field_simp [hxy₀, hyz₀, hxz₀] <;> ring
  -- In the triangle chart, the chord from (a+b, 0) to (0, a+b) contains (a, b).
  have hadd (a b : ℝ) (ha : 0 < a) (hb : 0 < b) : g (a+b) = g a + g b := by
    have hab := add_pos ha hb
    have hba := div_pos hb ha
    have he : mix (b/a) (mix (a+b) x y) (mix (a+b) x z) = triple a b x y z := by
      rw [mix_chord _ _ _ hab hab hba]
      congr 1 <;> field_simp <;> ring
    let S := r x y (a+b)
    let T := r x z (a+b)
    let U := r (mix (a+b) x y) (mix (a+b) x z) (b/a)
    have hS : 0 < S := hp ..
    have hT : 0 < T := hp ..
    have hU : 0 < U := hp ..
    have he' : f (triple a b x y z) =
        triple (S*(1+T)/(1+T+U*(1+S))) (U*T*(1+S)/(1+T+U*(1+S))) (f x) (f y) (f z) := by
      rw [← he, hr _ (mix_mem hd hx hy hab) _ (mix_mem hd hx hz hab) _ hba,
        hr x hx y hy _ hab, hr x hx z hz _ hab]
      exact mix_chord _ _ _ hS hT hU
    have hchart := (triple_chart hd r hp hr hx hy hz ht ha hb).1
    obtain ⟨eA, eB⟩ := triple_inj ht (hp ..) (hp ..) (by positivity) (by positivity)
      (hchart.symm.trans he')
    have hsplit : r x y a / S + r x z b / T = 1 := by
      rw [eA, eB]
      field_simp
      <;> ring
    have hs' : S = r x y 1 * g (a+b) := hxy _ hab
    have hz' (t : ℝ) : r x z t = r x z 1 * g t := by
      dsimp [g]
      field_simp [hxz₀]
    rw [hs', hxy a ha, show T = r x z 1 * g (a+b) by exact hz' _, hz' b] at hsplit
    have hh := (hg (a+b)).ne'
    have hsimp : g a / g (a+b) + g b / g (a+b) = 1 := by
      calc
        _ = (r x y 1 * g a)/(r x y 1 * g (a+b)) +
            (r x z 1 * g b)/(r x z 1 * g (a+b)) := by
          field_simp [hxy₀, hxz₀, hh] <;> ring
        _ = 1 := hsplit
    rw [← add_div, div_eq_iff hh, one_mul] at hsimp
    exact hsimp.symm
  refine ⟨fun t ht' => ?_, h₁⟩
  rw [hxy t ht', positive_map_id g (fun t _ => hg t) g₁ hadd hmul t ht', mul_comm]

private theorem mix_flip (x y : V n) {t : ℝ} (ht : 0 < t) :
    mix t x y = mix (1/t) y x := by
  ext i
  simp only [mix]
  field_simp
  <;> ring

private theorem mix_nested (x y : V n) {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    mix a x (mix b x y) = mix (a*b/(1+b+a)) x y := by
  ext i
  simp only [mix]
  field_simp
  <;> ring

private theorem tri_distinct {x y z : V n} (h : tri x y z) :
    x ≠ y ∧ x ≠ z ∧ y ≠ z := by
  refine ⟨?_, ?_, ?_⟩ <;> intro h' <;> subst_vars <;>
    simpa [tri, mul_comm] using h

private theorem lift_weights (hn : 2 ≤ n) (ho : IsOpen D) (hd : Convex ℝ D)
    (hf : BijOn f D D) (hne : D.Nonempty)
    (hs : ∀ x ∈ D, ∀ y ∈ D, ∃ a b, f '' segment ℝ x y = segment ℝ a b) :
    ∃ w : V n → ℝ, (∀ x ∈ D, 0 < w x) ∧
      ∀ x ∈ D, ∀ y ∈ D, ∀ t > 0,
        (w (mix t x y), w (mix t x y) • f (mix t x y)) =
          (1+t)⁻¹ • ((w x, w x • f x) + t • (w y, w y • f y)) := by
  classical
  have hsex : ∀ x ∈ D, ∀ y ∈ D, f '' segment ℝ x y = segment ℝ (f x) (f y) :=
    fun _ hx _ hy => image_segment_exact hd hf.injOn hs hx hy
  have hex (x y : V n) (t : ℝ) : ∃ a : ℝ, 0 < a ∧
      (x ∈ D → y ∈ D → 0 < t → f (mix t x y) = mix a (f x) (f y)) := by
    by_cases h : x ∈ D ∧ y ∈ D ∧ 0 < t ∧ x ≠ y
    · obtain ⟨a, ha, he⟩ := exists_ratio hd hf.injOn hsex h.1 h.2.1 h.2.2.2 h.2.2.1
      exact ⟨a, ha, fun _ _ _ => he⟩
    refine ⟨1, zero_lt_one, fun hx hy ht => ?_⟩
    have he : x = y := by
      by_contra hxy
      exact h ⟨hx, hy, ht, hxy⟩
    subst y
    rw [mix_same _ ht, mix_same _ zero_lt_one]
  choose r hp hr using hex
  have hre : ∀ x ∈ D, ∀ y ∈ D, ∀ t > 0,
      f (mix t x y) = mix (r x y t) (f x) (f y) :=
    fun x hx y hy t ht => hr x y t hx hy ht
  let k (x y : V n) := if x = y then 1 else r x y 1
  have kp (x y : V n) : 0 < k x y := by
    dsimp [k]
    split_ifs
    · exact zero_lt_one
    · exact hp ..
  have kself (x : V n) : k x x = 1 := if_pos rfl
  have klin (x y : V n) (hx : x ∈ D) (hy : y ∈ D) (t : ℝ) (ht : 0 < t) :
      f (mix t x y) = mix (t*k x y) (f x) (f y) := by
    by_cases hxy : x = y
    · subst y
      rw [kself, mul_one, mix_same _ ht, mix_same _ ht]
    have hfxy : f x ≠ f y := fun e => hxy (hf.injOn hx hy e)
    obtain ⟨q, hq, htri⟩ := tri_exists hn ho hne hfxy
    obtain ⟨z, hz, rfl⟩ := hf.surjOn hq
    have h := (triangle_ratios hd r hp hre hx hy hz htri).1 t ht
    rw [hre x hx y hy t ht, h, show k x y = r x y 1 from if_neg hxy]
  have kflip (x y : V n) (hx : x ∈ D) (hy : y ∈ D) : k x y * k y x = 1 := by
    by_cases h : x = y
    · subst y
      simp [kself]
    have he := congrArg f (mix_flip x y zero_lt_one)
    rw [div_self one_ne_zero, klin x y hx hy 1 zero_lt_one, klin y x hy hx 1 zero_lt_one,
      one_mul, one_mul, mix_flip (f y) (f x) (kp y x)] at he
    have hh := mix_inj (fun e => h (hf.injOn hx hy e)) (kp x y) (div_pos zero_lt_one (kp y x)) he
    exact (eq_div_iff (kp y x).ne').mp hh
  have ktri (x y z : V n) (hx : x ∈ D) (hy : y ∈ D) (hz : z ∈ D)
      (htri : tri (f x) (f y) (f z)) : k x z = k x y * k y z := by
    obtain ⟨hxy, hxz, hyz⟩ := tri_distinct htri
    have e := (triangle_ratios hd r hp hre hx hy hz htri).2
    simpa [k, ne_of_apply_ne f hxy, ne_of_apply_ne f hxz, ne_of_apply_ne f hyz] using e
  have kcoc (x y z : V n) (hx : x ∈ D) (hy : y ∈ D) (hz : z ∈ D) :
      k x z = k x y * k y z := by
    by_cases hxy : x = y
    · subst y
      simp [kself]
    by_cases hyz : y = z
    · subst z
      simp [kself]
    by_cases hxz : x = z
    · subst z
      rw [kself, kflip x y hx hy]
    have hfxy : f x ≠ f y := fun e => hxy (hf.injOn hx hy e)
    have hfxz : f x ≠ f z := fun e => hxz (hf.injOn hx hz e)
    have hfyz : f y ≠ f z := fun e => hyz (hf.injOn hy hz e)
    let A := {u | tri (f x) (f y) u}
    let B := {u | tri (f x) (f z) u}
    have hA : IsOpen A := tri_open ..
    have hB : IsOpen B := tri_open ..
    obtain ⟨p, hpD, hpA⟩ := tri_exists hn ho hne hfxy
    obtain ⟨q, hq, hqB⟩ := tri_exists hn (ho.inter hA) ⟨p, hpD, hpA⟩ hfxz
    obtain ⟨u, hu, huC⟩ := tri_exists hn ((ho.inter hA).inter hB) ⟨q, hq, hqB⟩ hfyz
    obtain ⟨v, hv, rfl⟩ := hf.surjOn hu.1.1
    have h₁ := ktri x y v hx hy hv hu.1.2
    have h₂ := ktri x z v hx hz hv hu.2
    have h₃ := ktri y z v hy hz hv huC
    rw [h₃, ← mul_assoc, h₂] at h₁
    exact mul_right_cancel₀ (kp z v).ne' h₁
  obtain ⟨o, hoD⟩ := hne
  let w := k o
  have kw (x y : V n) (hx : x ∈ D) (hy : y ∈ D) : k x y = w y / w x := by
    have hh := kcoc o x y hoD hx hy
    exact (eq_div_iff (kp o x).ne').2 (by rw [mul_comm]; exact hh.symm)
  refine ⟨w, fun x _ => kp o x, ?_⟩
  intro x hx y hy t ht
  let u := mix t x y
  have hu := mix_mem hd hx hy ht
  have wx : 0 < w x := kp o x
  have wy : 0 < w y := kp o y
  have hweight : w u = (w x + t * w y)/(1+t) := by
    by_cases hxy : x = y
    · subst y
      dsimp [u]
      rw [mix_same _ ht]
      field_simp
      <;> ring
    have he : mix 1 x u = mix (t/(2+t)) x y := by
      rw [mix_nested x y zero_lt_one ht]
      congr 1
      ring
    have him := congrArg f he
    have hparam : 0 < t/(2+t) := by positivity
    let a := k x u
    let b := t * k x y
    have ha : 0 < a := kp x u
    have hb : 0 < b := mul_pos ht (kp x y)
    rw [klin x u hx hu 1 zero_lt_one, one_mul, klin x y hx hy _ hparam] at him
    change mix a (f x) (f (mix t x y)) = _ at him
    rw [klin x y hx hy _ ht, mix_nested _ _ ha hb] at him
    have hk := kp x y
    have h := mix_inj (fun e => hxy (hf.injOn hx hy e))
      (by positivity : 0 < a*b/(1+b+a)) (mul_pos hparam hk) him
    have h' : a*b*(2+t) = b*(1+b+a) := by
      have hc : 0 < 1+b+a := by positivity
      have hd' : 0 < 2+t := by positivity
      apply (div_eq_div_iff hc.ne' hd'.ne').1
      calc
        a*b/(1+b+a) = (t/(2+t))*k x y := h
        _ = b/(2+t) := by dsimp [b]; ring
    have h'' : a*(1+t) = 1+b := by
      have hh := mul_left_cancel₀ hb.ne' (show b*(a*(2+t)) = b*(1+b+a) by
        linear_combination h')
      linarith
    change k x u * (1+t) = 1 + t*k x y at h''
    rw [kw x u hx hu, kw x y hx hy] at h''
    apply (eq_div_iff (show 1+t ≠ 0 by positivity)).2
    field_simp at h''
    linear_combination h''
  have hfweight := klin x y hx hy t ht
  rw [kw x y hx hy] at hfweight
  change f u = _ at hfweight
  change (w u, w u • f u) = _
  rw [hweight, hfweight]
  apply Prod.ext
  · change (w x + t*w y)/(1+t) = (1+t)⁻¹ * (w x+t*w y)
    rw [div_eq_inv_mul]
  · funext i
    simp only [Prod.smul_snd, Prod.snd_add, Pi.smul_apply, Pi.add_apply, smul_eq_mul, mix]
    have hden : 0 < 1 + t*(w y/w x) := by positivity
    field_simp
    <;> ring

private abbrev W (n : ℕ) := ℝ × V n

-- Additivity on the cone makes the value on a difference independent of its representation.
private theorem extend_cone (C : Set (W n)) (F : W n → W n)
    (ha : ∀ x ∈ C, ∀ y ∈ C, x+y ∈ C)
    (hm : ∀ x ∈ C, ∀ t : ℝ, 0 < t → t • x ∈ C)
    (hfa : ∀ x ∈ C, ∀ y ∈ C, F (x+y) = F x + F y)
    (hfm : ∀ x ∈ C, ∀ t : ℝ, 0 < t → F (t • x) = t • F x)
    (hgen : ∀ v : W n, ∃ a ∈ C, ∃ b ∈ C, v = a-b) :
    ∃ L : W n →ₗ[ℝ] W n, ∀ x ∈ C, L x = F x := by
  classical
  choose a ha' b hb' hdiff using hgen
  let G (v : W n) := F (a v) - F (b v)
  have formula (v x y : W n) (hx : x ∈ C) (hy : y ∈ C) (he : v = x-y) :
      G v = F x - F y := by
    have h : a v+y = x+b v := by
      have e := (hdiff v).symm.trans he
      exact sub_eq_sub_iff_add_eq_add.mp e
    have hh := congrArg F h
    rw [hfa _ (ha' v) _ hy, hfa _ hx _ (hb' v)] at hh
    dsimp [G]
    exact (sub_eq_sub_iff_add_eq_add).2 hh
  let L : W n →ₗ[ℝ] W n :=
    { toFun := G
      map_add' := by
        intro x y
        rw [formula (x+y) (a x+a y) (b x+b y) (ha _ (ha' x) _ (ha' y))
          (ha _ (hb' x) _ (hb' y)) ((congrArg₂ (· + ·) (hdiff x) (hdiff y)).trans (by abel))]
        rw [hfa _ (ha' x) _ (ha' y), hfa _ (hb' x) _ (hb' y)]
        dsimp [G]
        abel
      map_smul' := by
        intro t x
        change G (t • x) = t • G x
        rcases lt_trichotomy t 0 with ht | rfl | ht
        · have hp := neg_pos.mpr ht
          rw [formula _ ((-t) • b x) ((-t) • a x) (hm _ (hb' x) _ hp)
            (hm _ (ha' x) _ hp) ((congrArg (t • ·) (hdiff x)).trans (by module))]
          rw [hfm _ (hb' x) _ hp, hfm _ (ha' x) _ hp]
          dsimp [G]
          module
        · rw [zero_smul, zero_smul, formula 0 (a 0) (a 0) (ha' 0) (ha' 0) (sub_self _).symm,
            sub_self]
        · rw [formula _ (t • a x) (t • b x) (hm _ (ha' x) _ ht)
            (hm _ (hb' x) _ ht) ((congrArg (t • ·) (hdiff x)).trans (smul_sub _ _ _))]
          rw [hfm _ (ha' x) _ ht, hfm _ (hb' x) _ ht]
          exact (smul_sub _ _ _).symm }
  refine ⟨L, fun x hx => ?_⟩
  change G x = F x
  rw [formula _ (x+a 0) (a 0) (ha _ hx _ (ha' 0)) (ha' 0) (by abel),
    hfa _ hx _ (ha' 0)]
  abel

private def ray (a : ℝ) (x : V n) : W n := (a, a • x)

private def unray (p : W n) : V n := p.1⁻¹ • p.2

private theorem unray_ray {a : ℝ} (ha : 0 < a) (x : V n) : unray (ray a x) = x := by
  exact inv_smul_smul₀ ha.ne' x

private theorem ray_smul (a t : ℝ) (x : V n) : t • ray a x = ray (t*a) x := by
  apply Prod.ext <;> simp [ray, smul_smul, smul_eq_mul]

private theorem ray_add {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (x y : V n) :
    ray a x + ray b y = ray (a+b) (mix (b/a) x y) := by
  apply Prod.ext
  · rfl
  · funext i
    simp only [ray, mix, Prod.snd_add, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    have hh : 0 < 1 + b/a := by positivity
    field_simp
    <;> ring

private theorem projective_from_weights (ho : IsOpen D) (hd : Convex ℝ D)
    (hf : BijOn f D D) (hne : D.Nonempty) (w : V n → ℝ) (wp : ∀ x ∈ D, 0 < w x)
    (hw : ∀ x ∈ D, ∀ y ∈ D, ∀ t > 0,
        (w (mix t x y), w (mix t x y) • f (mix t x y)) =
          (1+t)⁻¹ • ((w x, w x • f x) + t • (w y, w y • f y))) :
    ∃ P : W n ≃ₗ[ℝ] W n,
      ∀ x ∈ D, ∃ a : ℝ, 0 < a ∧ P (1, x) = a • (1, f x) := by
  let C : Set (W n) := {p | 0 < p.1 ∧ unray p ∈ D}
  let G (x : V n) : W n := (w x, w x • f x)
  let F (p : W n) := p.1 • G (unray p)
  have ray_mem {a : ℝ} {x : V n} (ha : 0 < a) (hx : x ∈ D) : ray a x ∈ C :=
    by
      refine ⟨ha, ?_⟩
      change unray (ray a x) ∈ D
      rwa [unray_ray ha]
  have repr (p : W n) (hp : p ∈ C) : ∃ a > 0, ∃ x ∈ D, p = ray a x := by
    refine ⟨p.1, hp.1, unray p, hp.2, Prod.ext rfl ?_⟩
    exact (smul_inv_smul₀ hp.1.ne' p.2).symm
  have fray {a : ℝ} (ha : 0 < a) (x : V n) : F (ray a x) = a • G x := by
    change a • G (unray (ray a x)) = _
    rw [unray_ray ha]
  have hadd (p : W n) (hp : p ∈ C) (q : W n) (hq : q ∈ C) : p+q ∈ C := by
    obtain ⟨a, ha, x, hx, rfl⟩ := repr p hp
    obtain ⟨b, hb, y, hy, rfl⟩ := repr q hq
    rw [ray_add ha hb]
    exact ray_mem (add_pos ha hb) (mix_mem hd hx hy (div_pos hb ha))
  have hsmul (p : W n) (hp : p ∈ C) (t : ℝ) (ht : 0 < t) : t • p ∈ C := by
    obtain ⟨a, ha, x, hx, rfl⟩ := repr p hp
    rw [ray_smul]
    exact ray_mem (mul_pos ht ha) hx
  have hfadd (p : W n) (hp : p ∈ C) (q : W n) (hq : q ∈ C) : F (p+q) = F p + F q := by
    obtain ⟨a, ha, x, hx, rfl⟩ := repr p hp
    obtain ⟨b, hb, y, hy, rfl⟩ := repr q hq
    have h := hw x hx y hy _ (div_pos hb ha)
    change G (mix (b/a) x y) = _ at h
    rw [ray_add ha hb, fray (add_pos ha hb), h, fray ha, fray hb, smul_smul]
    have he : (a+b)*(1+b/a)⁻¹ = a := by
      have hd' : 0 < 1+b/a := by positivity
      field_simp
      <;> ring
    rw [he, smul_add, smul_smul]
    congr 2
    field_simp
  have hfsmul (p : W n) (hp : p ∈ C) (t : ℝ) (ht : 0 < t) :
      F (t • p) = t • F p := by
    obtain ⟨a, ha, x, hx, rfl⟩ := repr p hp
    rw [ray_smul, fray (mul_pos ht ha), fray ha, smul_smul]
  obtain ⟨o, hoD⟩ := hne
  let c : W n := (1,o)
  have hc : c ∈ C := by
    exact ⟨zero_lt_one, by simpa [c, unray] using hoD⟩
  have hcn : C ∈ nhds c := by
    have hn : ContinuousAt unray c :=
      (continuousAt_fst.inv₀ (by simp [c])).smul continuous_snd.continuousAt
    have h₁ := (isOpen_lt continuous_const (continuous_fst : Continuous (Prod.fst : W n → ℝ))).mem_nhds
      (show c ∈ {p : W n | 0 < p.1} from hc.1)
    exact Filter.inter_mem h₁ (hn.preimage_mem_nhds (ho.mem_nhds hc.2))
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp hcn
  have hdiff (v : W n) : ∃ a ∈ C, ∃ b ∈ C, v = a-b := by
    let t := ε/(2*(‖v‖+1))
    have ht : 0 < t := by dsimp [t]; positivity
    have hct : c+t • v ∈ C := by
      apply hball
      rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs,
        abs_of_pos ht]
      dsimp [t]
      rw [div_mul_eq_mul_div]
      exact (div_lt_iff₀ (by positivity)).2 (by nlinarith [norm_nonneg v])
    refine ⟨t⁻¹ • (c+t • v), hsmul _ hct _ (inv_pos.mpr ht),
      t⁻¹ • c, hsmul _ hc _ (inv_pos.mpr ht), ?_⟩
    rw [← smul_sub, add_sub_cancel_left, inv_smul_smul₀ ht.ne']
  obtain ⟨L, hL⟩ := extend_cone C F hadd hsmul hfadd hfsmul hdiff
  have hsurj : SurjOn F C C := by
    intro p hp
    obtain ⟨a, ha, x, hx, rfl⟩ := repr p hp
    obtain ⟨y, hy, rfl⟩ := hf.surjOn hx
    have hw' := wp y hy
    have hq : 0 < a / w y := div_pos ha hw'
    refine ⟨ray (a/w y) y, ray_mem hq hy, ?_⟩
    rw [fray hq]
    have he : G y = ray (w y) (f y) := rfl
    rw [he, ray_smul, div_mul_cancel₀ _ hw'.ne']
  have hLs : Function.Surjective L := by
    intro v
    obtain ⟨a, ha, b, hb, rfl⟩ := hdiff v
    obtain ⟨a', ha', rfl⟩ := hsurj ha
    obtain ⟨b', hb', rfl⟩ := hsurj hb
    exact ⟨a'-b', by rw [map_sub, hL _ ha', hL _ hb']⟩
  refine ⟨LinearEquiv.ofBijective L ⟨LinearMap.injective_iff_surjective.mpr hLs, hLs⟩,
    fun x hx => ⟨w x, wp x hx, ?_⟩⟩
  have he : (1, x) = ray 1 x := by simp [ray]
  change L (1, x) = _
  rw [he, hL _ (ray_mem zero_lt_one hx), fray zero_lt_one, one_smul]
  simp [G, smul_eq_mul]

private def bend (x : ℝ) : ℝ :=
  if x ≤ 0 then x else if x ≤ 1/2 then x/2 else 3*x/2-1/2

private theorem bend_mono : StrictMono bend := by
  intro x y h
  unfold bend
  split_ifs <;> linarith

private theorem bend_surj : Function.Surjective bend := by
  intro y
  by_cases h : y ≤ 0
  · exact ⟨y, if_pos h⟩
  by_cases h' : y ≤ 1/4
  · refine ⟨2*y, ?_⟩
    unfold bend
    rw [if_neg (by linarith), if_pos (by linarith)]
    ring
  · refine ⟨(2*y+1)/3, ?_⟩
    unfold bend
    rw [if_neg (by linarith), if_neg (by linarith)]
    ring

private def pnt (t : ℝ) : V 1 := fun _ => t

private theorem pnt_eta (x : V 1) : pnt (x 0) = x := by
  funext i
  rw [Subsingleton.elim i (0 : Fin 1)]
  rfl

private theorem pnt_ball (t : ℝ) :
    pnt t ∈ Metric.ball (0 : V 1) 1 ↔ t ∈ Ioo (-1 : ℝ) 1 := by
  rw [Metric.mem_ball, dist_zero_right, pi_norm_lt_iff zero_lt_one]
  simp only [pnt, Real.norm_eq_abs, abs_lt, mem_Ioo]
  exact ⟨fun h => h 0, fun h _ => h⟩

private theorem pnt_segment (a b : ℝ) :
    pnt '' segment ℝ a b = segment ℝ (pnt a) (pnt b) := by
  rw [segment_eq_image_lineMap, segment_eq_image_lineMap, image_image]
  congr 1

theorem dimension_one :
    ∃ h : (V 1) ≃ₜ (V 1),
      h '' Metric.ball 0 1 = Metric.ball 0 1 ∧
      (∀ x ∈ Metric.ball (0 : V 1) 1, ∀ y ∈ Metric.ball (0 : V 1) 1,
        h '' segment ℝ x y = segment ℝ (h x) (h y)) ∧
      ¬ ∃ P : W 1 ≃ₗ[ℝ] W 1,
        ∀ x ∈ Metric.ball (0 : V 1) 1, ∃ a : ℝ, P (1, x) = a • (1, h x) := by
  let e : ℝ ≃o ℝ := StrictMono.orderIsoOfSurjective bend bend_mono bend_surj
  let E := Homeomorph.funUnique (Fin 1) ℝ
  let h := (E.trans e.toHomeomorph).trans E.symm
  have happly (t : ℝ) : h (pnt t) = pnt (bend t) := rfl
  have he_image (S : Set ℝ) : h '' (pnt '' S) = pnt '' (bend '' S) := by
    rw [image_image, image_image]
    simp only [happly]
  have hball : Metric.ball (0 : V 1) 1 = pnt '' Ioo (-1 : ℝ) 1 := by
    ext x
    rw [← pnt_eta x]
    constructor
    · intro hx
      exact ⟨x 0, (pnt_ball _).1 hx, rfl⟩
    · rintro ⟨t, ht, he⟩
      rw [← he]
      exact (pnt_ball t).2 ht
  have hIoo : bend '' Ioo (-1 : ℝ) 1 = Ioo (-1 : ℝ) 1 := by
    change (⇑e) '' Ioo (-1 : ℝ) 1 = _
    rw [e.image_Ioo]
    change Ioo (bend (-1)) (bend 1) = _
    norm_num [bend]
  have hseg (a b : ℝ) : bend '' segment ℝ a b = segment ℝ (bend a) (bend b) := by
    simp only [segment_eq_uIcc]
    change (⇑e) '' uIcc a b = uIcc (e a) (e b)
    rw [uIcc, e.image_Icc, map_inf, map_sup]
    rfl
  refine ⟨h, by rw [hball, he_image, hIoo], ?_, ?_⟩
  · intro x _ y _
    rw [← pnt_eta x, ← pnt_eta y, ← pnt_segment, he_image, hseg, pnt_segment, happly, happly]
  rintro ⟨P, hP⟩
  let A := P (1, (0 : V 1))
  let B := P (0, pnt 1)
  have hcalc (t : ℝ) : P (1, pnt t) = A + t • B := by
    have he : ((1 : ℝ), pnt t) = (1, (0 : V 1)) + t • ((0 : ℝ), pnt 1) := by
      apply Prod.ext
      · simp [smul_eq_mul]
      · funext i
        simp [pnt, smul_eq_mul]
    rw [he, map_add, map_smul]
  have heq (t : ℝ) (ht : t ∈ Ioo (-1 : ℝ) 1) :
      A.2 0 + t * B.2 0 = (A.1 + t * B.1) * bend t := by
    obtain ⟨a, ha⟩ := hP (pnt t) ((pnt_ball t).2 ht)
    rw [hcalc, happly] at ha
    have h₁ := congrArg Prod.fst ha
    have h₂ := congrArg (fun p : W 1 => p.2 0) ha
    simp [smul_eq_mul, pnt] at h₁ h₂
    rw [h₁]
    exact h₂
  have h₀ := heq 0 (by norm_num)
  have h₁ := heq (-1/2) (by norm_num)
  have h₂ := heq (-1/4) (by norm_num)
  have h₃ := heq (1/2) (by norm_num)
  norm_num [bend] at h₀ h₁ h₂ h₃
  have hA : A.1 = 0 := by linarith
  have hA0 : A = 0 := by
    apply Prod.ext hA
    funext i
    rw [Subsingleton.elim i (0 : Fin 1)]
    exact h₀
  have hfalse : ((1 : ℝ), (0 : V 1)) = 0 :=
    P.injective (hA0.trans P.map_zero.symm)
  exact one_ne_zero (congrArg Prod.fst hfalse)

theorem higher_dimension :
    ∀ n : ℕ, n ≠ 1 → ∀ (D : Set (V n)) (f : V n → V n),
      IsOpen D → Convex ℝ D → BijOn f D D →
      (∀ x ∈ D, ∀ y ∈ D, ∃ a b : V n, f '' segment ℝ x y = segment ℝ a b) →
      ∃ P : W n ≃ₗ[ℝ] W n, ∀ x ∈ D, ∃ a : ℝ, 0 < a ∧ P (1, x) = a • (1, f x) := by
  intro n hn D f ho hd hf hs
  by_cases h : D.Nonempty
  · by_cases hz : n = 0
    · subst n
      exact ⟨LinearEquiv.refl _ _, fun x _ =>
        ⟨1, zero_lt_one, by rw [one_smul]; exact Prod.ext rfl (Subsingleton.elim _ _)⟩⟩
    obtain ⟨w, wp, hw⟩ := lift_weights (show 2 ≤ n by omega) ho hd hf h hs
    exact projective_from_weights ho hd hf h w wp hw
  · exact ⟨LinearEquiv.refl _ _, fun x hx => (h ⟨x, hx⟩).elim⟩

end

end OMA.Mo246936

theorem OMA.solution : type_of% @OMA.S_mo_246936.main := by
  exact ⟨OMA.Mo246936.higher_dimension, OMA.Mo246936.dimension_one⟩
