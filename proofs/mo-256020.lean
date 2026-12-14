import OMAStatements.S_mo_256020

namespace OMA.S_mo_256020

lemma modLower {E : Type*} [NormedAddCommGroup E] {e c : ℝ} (hc : c ≤ 1)
    (h : ∀ x y : E, ‖x‖ = 1 → ‖y‖ = 1 → e ≤ ‖x - y‖ →
      c ≤ 1 - ‖x + y‖ / 2) : c ≤ convexityModulus E e := by
  unfold convexityModulus
  apply le_csInf (Set.insert_nonempty _ _)
  rintro d (rfl | ⟨x, y, hx, hy, he, rfl⟩)
  · exact hc
  · exact h x y hx hy he

lemma modBdd {E : Type*} [NormedAddCommGroup E] (e : ℝ) :
    BddBelow (insert 1 {d : ℝ | ∃ x y : E,
      ‖x‖ = 1 ∧ ‖y‖ = 1 ∧ e ≤ ‖x - y‖ ∧ d = 1 - ‖x + y‖ / 2}) := by
  refine ⟨0, ?_⟩
  rintro d (rfl | ⟨x, y, hx, hy, _, rfl⟩)
  · norm_num
  · have hh := norm_add_le x y
    linarith

lemma modLeOne (E : Type*) [NormedAddCommGroup E] (e : ℝ) :
    convexityModulus E e ≤ 1 :=
  csInf_le (modBdd e) (Set.mem_insert _ _)

lemma modNonneg (E : Type*) [NormedAddCommGroup E] (e : ℝ) :
    0 ≤ convexityModulus E e := by
  apply modLower (by norm_num)
  intro x y hx hy _
  have hh := norm_add_le x y
  linarith

lemma modPair {E : Type*} [NormedAddCommGroup E] {e : ℝ} {x y : E}
    (hx : ‖x‖ = 1) (hy : ‖y‖ = 1) (he : e ≤ ‖x - y‖) :
    convexityModulus E e ≤ 1 - ‖x + y‖ / 2 :=
  csInf_le (modBdd e) (Set.mem_insert_of_mem _ ⟨x, y, hx, hy, he, rfl⟩)

lemma upperLp {B : ℕ → Type*} [∀ i, NormedAddCommGroup (B i)]
    [Fact (1 ≤ (2 : ENNReal))] (e : ℝ) :
    convexityModulus (lp B (2 : ENNReal)) e ≤ ⨅ i, convexityModulus (B i) e := by
  apply le_ciInf
  intro i
  apply modLower (modLeOne _ _)
  intro x y hx hy hxy
  have ht : 0 < (2 : ENNReal) := by norm_num
  rw [← lp.norm_single ht i (x + y), lp.single_add]
  apply modPair
  · simpa only [lp.norm_single ht] using hx
  · simpa only [lp.norm_single ht] using hy
  · simpa only [← lp.single_sub, lp.norm_single ht] using hxy

lemma scalarBound {a b m l h e d : ℝ} (ha : 0 ≤ a) (hab : a ≤ b)
    (hm : 0 ≤ m) (hl : 0 ≤ l) (hh : 0 ≤ h) (hh2 : h ≤ 2)
    (hd : 0 ≤ d) (hd1 : d ≤ 1) (hlb : l ≤ b-a+a*h) (hmb : m ≤ a+b)
    (hq : e/2 ≤ h → m ≤ a+b-2*a*d) :
    d*l^2 ≤ 2*(2*a^2+2*b^2-m^2) + d*(e^2/4)*(a^2+b^2) := by
  have hb : 0 ≤ b := ha.trans hab
  let L := 2*a^2+2*b^2-m^2
  have hls : l^2 ≤ 2*(b-a)^2+2*a^2*h^2 := calc
    _ ≤ (b-a+a*h)^2 := by gcongr
    _ ≤ _ := by nlinarith only [sq_nonneg (b-a-a*h)]
  have hi : d*l^2 ≤ 2*(b-a)^2+2*d*a^2*h^2 := calc
    _ ≤ d*(2*(b-a)^2+2*a^2*h^2) := mul_le_mul_of_nonneg_left hls hd
    _ ≤ _ := by nlinarith only [mul_nonneg (sub_nonneg.mpr hd1) (sq_nonneg (b-a))]
  have hms : m^2 ≤ (a+b)^2 := by gcongr
  have hL : (b-a)^2 ≤ L := by dsimp [L]; nlinarith only [hms]
  change _ ≤ 2*L + _
  by_cases H : e/2 ≤ h
  · have hP := mul_le_mul_of_nonneg_right
      (show 2*a*d ≤ a+b-m by linarith only [hq H])
      (show 0 ≤ a+b+m by positivity)
    have hQ := mul_le_mul_of_nonneg_left
      (show 2*a ≤ a+b+m by linarith) (show 0 ≤ 2*a*d by positivity)
    have hL' : (b-a)^2 + 4*d*a^2 ≤ L := by dsimp [L]; nlinarith only [hP,hQ]
    have hh' : h^2 ≤ (2:ℝ)^2 := by gcongr
    have hB := mul_le_mul_of_nonneg_left hh' (show 0 ≤ d*a^2 by positivity)
    have hT : 0 ≤ d*(e^2/4)*(a^2+b^2) := by positivity
    nlinarith only [hi,hL',hB,hT]
  · have heh : h^2 ≤ (e/2)^2 := by gcongr; exact le_of_not_ge H
    have H1 := mul_le_mul_of_nonneg_left heh (show 0 ≤ d*a^2 by positivity)
    have H2 := mul_le_mul_of_nonneg_left (show a^2 ≤ b^2 by gcongr)
      (show 0 ≤ d*(e^2/4) by positivity)
    nlinarith only [hi,hL,H1,H2]

lemma coordBound {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {e d : ℝ} (hd : 0 ≤ d) (hd1 : d ≤ 1)
    (hdE : ∀ u v : E, ‖u‖ = 1 → ‖v‖ = 1 → e/2 ≤ ‖u-v‖ → d ≤ 1 - ‖u+v‖/2)
    (x y : E) :
    d*‖x-y‖^2 ≤ 2*(2*‖x‖^2+2*‖y‖^2-‖x+y‖^2) + d*(e^2/4)*(‖x‖^2+‖y‖^2) := by
  wlog hxy : ‖x‖ ≤ ‖y‖ generalizing x y
  · specialize this y x (le_of_not_ge hxy)
    simpa only [norm_sub_rev y x, add_comm y x, add_comm (2*‖y‖^2) (2*‖x‖^2),
      add_comm (‖y‖^2) (‖x‖^2)] using this
  by_cases hx : x = 0
  · refine scalarBound (e := e) (h := 0) (norm_nonneg x) hxy (norm_nonneg _) (norm_nonneg _)
      le_rfl (by norm_num) hd hd1 ?_ (norm_add_le _ _) ?_
    all_goals simp [hx]
  · have hy : y ≠ 0 := by
      intro he
      rw [he, norm_zero] at hxy
      exact hx (norm_le_zero_iff.mp hxy)
    let a := ‖x‖
    let b := ‖y‖
    let u := a⁻¹ • x
    let v := b⁻¹ • y
    have hu : ‖u‖ = 1 := norm_smul_inv_norm (𝕜 := ℝ) hx
    have hv : ‖v‖ = 1 := norm_smul_inv_norm (𝕜 := ℝ) hy
    have eqx : a • u = x := by simp [a, u, smul_smul, mul_inv_cancel₀ (norm_ne_zero_iff.mpr hx)]
    have eqy : b • v = y := by simp [b, v, smul_smul, mul_inv_cancel₀ (norm_ne_zero_iff.mpr hy)]
    have hba : 0 ≤ b-a := sub_nonneg.mpr hxy
    have hn (w : E) : ‖a • w‖ = a * ‖w‖ := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (norm_nonneg x)]
    have hn' : ‖(b-a) • v‖ = b-a := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hba, hv, mul_one]
    have hdif : x-y = a • (u-v) - (b-a) • v := by
      rw [smul_sub, sub_smul, eqx, eqy]; abel
    have hsum : x+y = a • (u+v) + (b-a) • v := by
      rw [smul_add, sub_smul, eqx, eqy]; abel
    refine scalarBound (e := e) (norm_nonneg x) hxy (norm_nonneg _) (norm_nonneg _)
      (norm_nonneg (u-v)) ?_ hd hd1 ?_ (norm_add_le _ _) ?_
    · have h := norm_sub_le u v
      linarith only [h, hu, hv]
    · rw [hdif]
      have h := norm_sub_le (a • (u-v)) ((b-a) • v)
      rw [hn, hn'] at h
      change _ ≤ b-a+a*‖u-v‖
      linarith only [h]
    · intro ht
      have h := hdE u v hu hv ht
      have h1 : ‖u+v‖ ≤ 2-2*d := by linarith
      have h2 := mul_le_mul_of_nonneg_left h1 (norm_nonneg x)
      have h3 := norm_add_le (a • (u+v)) ((b-a) • v)
      rw [← hsum, hn, hn'] at h3
      change a * ‖u+v‖ ≤ a * (2-2*d) at h2
      change ‖x+y‖ ≤ a+b-2*a*d
      linarith only [h2,h3]

lemma lpSq {B : ℕ → Type*} [∀ i, NormedAddCommGroup (B i)]
    (x : lp B (2 : ENNReal)) : HasSum (fun i => ‖x i‖ ^ 2) (‖x‖ ^ 2) := by
  have h : (2 : ENNReal).toReal = 2 := by norm_num
  simpa only [h, Real.rpow_two] using lp.hasSum_norm (p := (2 : ENNReal)) (by rw [h]; norm_num) x

lemma sumBound {B : ℕ → Type*} [∀ i, NormedAddCommGroup (B i)]
    [Fact (1 ≤ (2 : ENNReal))] {e d : ℝ} (he : 0 ≤ e) (hd : 0 ≤ d)
    (x y : lp B (2 : ENNReal)) (hx : ‖x‖ = 1) (hy : ‖y‖ = 1) (hxy : e ≤ ‖x-y‖)
    (hc : ∀ i, d*‖x i-y i‖^2 ≤ 2*(2*‖x i‖^2+2*‖y i‖^2-‖x i+y i‖^2) +
      d*(e^2/4)*(‖x i‖^2+‖y i‖^2)) :
    1 - Real.sqrt (1 - e^2/16*d) ≤ 1 - ‖x+y‖/2 := by
  have hs := (((lpSq x).mul_left (2:ℝ)).add ((lpSq y).mul_left (2:ℝ))).sub (lpSq (x+y))
  have hr := (hs.mul_left (2:ℝ)).add (((lpSq x).add (lpSq y)).mul_left (d*(e^2/4)))
  have hl := (lpSq (x-y)).mul_left d
  have h := hasSum_mono hl hr (by
    intro i
    simpa only [lp.coeFn_add, lp.coeFn_sub, Pi.add_apply, Pi.sub_apply] using hc i)
  rw [hx,hy] at h
  have hle : e^2 ≤ ‖x-y‖^2 := by gcongr
  have hdle := mul_le_mul_of_nonneg_left hle hd
  have hm : (‖x+y‖/2)^2 ≤ 1-e^2/16*d := by nlinarith only [h, hdle]
  have hsqrt := Real.le_sqrt_of_sq_le hm
  linarith

lemma lowerLp {B : ℕ → Type*} [∀ i, NormedAddCommGroup (B i)]
    [∀ i, NormedSpace ℝ (B i)] [Fact (1 ≤ (2 : ENNReal))] {e : ℝ} (he : 0 ≤ e) :
    1 - Real.sqrt (1 - e^2/16 * (⨅ i, convexityModulus (B i) (e/2))) ≤
      convexityModulus (lp B (2 : ENNReal)) e := by
  let f (i : ℕ) := convexityModulus (B i) (e/2)
  let d := ⨅ i, f i
  have hd : 0 ≤ d := le_ciInf fun i => modNonneg (B i) _
  have hb : BddBelow (Set.range f) := by
    refine ⟨0, ?_⟩
    rintro _ ⟨i, rfl⟩
    exact modNonneg (B i) _
  have hdf (i : ℕ) : d ≤ f i := ciInf_le hb i
  have hd1 : d ≤ 1 := (hdf 0).trans (modLeOne (B 0) _)
  change 1 - Real.sqrt (1-e^2/16*d) ≤ _
  apply modLower (sub_le_self _ (Real.sqrt_nonneg _))
  intro x y hx hy hxy
  apply sumBound he hd x y hx hy hxy
  intro i
  apply coordBound (e := e) hd hd1 _ (x i) (y i)
  intro u v hu hv huv
  exact (hdf i).trans (modPair hu hv huv)

universe u v

noncomputable instance liftNF : NormedField (ULift.{u} ℝ) where
  dist_eq x y := NormedField.dist_eq x.down y.down
  norm_mul x y := norm_mul x.down y.down

noncomputable instance liftDNF : DenselyNormedField (ULift.{u} ℝ) where
  toNormedField := liftNF
  lt_norm_lt a b ha hab := by
    obtain ⟨x, hx⟩ := DenselyNormedField.lt_norm_lt (α := ℝ) a b ha hab
    exact ⟨ULift.up x, hx⟩

noncomputable instance liftRCLike : RCLike (ULift.{u} ℝ) where
  toDenselyNormedField := liftDNF
  toStarRing := { star := id, star_involutive := fun _ => rfl, star_mul := fun _ _ => mul_comm _ _, star_add := fun _ _ => rfl }
  toPartialOrder := PartialOrder.lift ULift.down Equiv.ulift.injective
  toNormedAlgebra := { (inferInstance : Algebra ℝ (ULift.{u} ℝ)) with
    norm_smul_le := fun a x => le_of_eq (norm_smul a x.down) }
  toCompleteSpace := completeSpace_ulift_iff.mpr inferInstance
  re := AddEquiv.ulift.toAddMonoidHom
  im := 0
  I := 0
  I_re_ax := rfl
  I_mul_I_ax := Or.inl rfl
  re_add_im_ax := by rintro ⟨x⟩; change ULift.up (x + 0 * 0) = _; simp
  ofReal_re_ax _ := rfl
  ofReal_im_ax _ := rfl
  mul_re_ax x y := by change x.down * y.down = x.down * y.down - 0 * 0; ring
  mul_im_ax x y := by change (0 : ℝ) = x.down * 0 + 0 * y.down; ring
  conj_re_ax _ := rfl
  conj_im_ax _ := by change (0 : ℝ) = -0; simp
  conj_I_ax := by change (0 : ULift.{u} ℝ) = -0; simp
  norm_sq_eq_def_ax x := by change ‖x.down‖ ^ 2 = x.down * x.down + 0 * 0; rw [Real.norm_eq_abs, sq_abs]; ring
  mul_im_I_ax _ := by change (0 : ℝ) * 0 = 0; simp
  le_iff_re_im := by intro x y; change x.down ≤ y.down ↔ x.down ≤ y.down ∧ (0 : ℝ) = 0; simp

noncomputable instance liftSpace : NormedSpace (ULift.{u} ℝ) (ULift.{v} ℝ) where
  toModule := Module.compHom (ULift.{v} ℝ) (ULift.ringEquiv.toRingHom)
  norm_smul_le a x := by change ‖a.down * x.down‖ ≤ ‖a.down‖ * ‖x.down‖; exact le_of_eq (norm_mul _ _)

lemma realMod : convexityModulus (ULift.{v} ℝ) 1 = 1 := by
  refine le_antisymm (modLeOne _ _) (modLower le_rfl ?_)
  rintro ⟨x⟩ ⟨y⟩ hx hy he
  change |x| = 1 at hx
  change |y| = 1 at hy
  change 1 ≤ |x-y| at he
  change 1 ≤ 1 - |x+y| / 2
  rw [abs_eq (by norm_num : (0 : ℝ) ≤ 1)] at hx hy
  rcases hx with rfl | rfl <;> rcases hy with rfl | rfl
  · norm_num at he
  · norm_num
  · norm_num
  · norm_num at he

lemma realSumMod [Fact (1 ≤ (2 : ENNReal))] :
    convexityModulus (lp (fun _ : ℕ => ULift.{v} ℝ) (2 : ENNReal)) 1 < 1 := by
  have hp : 0 < (2 : ENNReal) := by norm_num
  let x := lp.single (E := fun _ : ℕ => ULift.{v} ℝ) (2 : ENNReal) 0 1
  let y := lp.single (E := fun _ : ℕ => ULift.{v} ℝ) (2 : ENNReal) 1 1
  have h1 : ‖(1 : ULift.{v} ℝ)‖ = 1 := by change ‖(1 : ℝ)‖ = 1; simp
  have hx : ‖x‖ = 1 := (lp.norm_single hp _ _).trans h1
  have hy : ‖y‖ = 1 := (lp.norm_single hp _ _).trans h1
  have hx0 : x 0 = 1 := lp.single_apply_self _ _ _
  have hy0 : y 0 = 0 := lp.single_apply_ne _ _ _ (by norm_num)
  have hxy : 1 ≤ ‖x - y‖ := by
    have h := lp.norm_apply_le_norm hp.ne' (x - y) 0
    simpa only [lp.coeFn_sub, Pi.sub_apply, hx0, hy0, sub_zero, h1] using h
  have hs : 1 ≤ ‖x + y‖ := by
    have h := lp.norm_apply_le_norm hp.ne' (x + y) 0
    simpa only [lp.coeFn_add, Pi.add_apply, hx0, hy0, add_zero, h1] using h
  have hh := modPair hx hy hxy
  linarith

end OMA.S_mo_256020

open OMA.S_mo_256020

theorem OMA.solution : type_of% @OMA.S_mo_256020.main := by
  letI : Fact (1 ≤ (2 : ENNReal)) := ⟨by norm_num⟩
  dsimp only
  constructor
  · intro k _ B _ _ _ e
    letI (i : ℕ) : NormedSpace ℝ (B i) := NormedSpace.restrictScalars ℝ k (B i)
    exact ⟨lowerLp e.prop.1, upperLp e.val⟩
  · intro H
    let e : Set.Icc (0 : ℝ) 2 := ⟨1, by constructor <;> norm_num⟩
    have h := H (ULift ℝ) (fun _ => ULift ℝ) e
    change convexityModulus (lp (fun _ : ℕ => ULift ℝ) (2 : ENNReal)) 1 =
      ⨅ _ : ℕ, convexityModulus (ULift ℝ) 1 at h
    rw [ciInf_const, realMod] at h
    exact (ne_of_lt realSumMod) h