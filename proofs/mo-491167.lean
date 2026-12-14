import OMAStatements.S_mo_491167

open Set Filter Topology OMA.S_mo_491167

namespace OMAWork

universe u v w

def sol : Subgroup (ℕ → Circle) where
  carrier := {x | ∀ n, x (n + 1) ^ 2 = x n}
  one_mem' := by simp
  mul_mem' := by
    intro a b ha hb n
    change (a (n+1) * b (n+1)) ^ 2 = a n * b n
    rw [mul_pow, ha n, hb n]
  inv_mem' := by
    intro a ha n
    change (a (n+1))⁻¹ ^ 2 = (a n)⁻¹
    rw [inv_pow, ha n]

instance : CompactSpace ↥sol := by
  apply isCompact_iff_compactSpace.mp
  apply IsClosed.isCompact
  change IsClosed {x : ℕ → Circle | ∀ n, x (n + 1) ^ 2 = x n}
  rw [Set.ofPred_forall]
  exact isClosed_iInter fun n => isClosed_eq ((continuous_apply (n+1)).pow 2) (continuous_apply n)

lemma exp_double (r : ℝ) : Circle.exp (2*r) = Circle.exp r ^ 2 := by
  rw [two_mul, Circle.exp_add, pow_two]

noncomputable def line (r : ℝ) : ↥sol := ⟨fun n => Circle.exp (r / 2^n), fun n => by
  rw [← exp_double, pow_succ]
  congr 1
  ring⟩

lemma continuous_line : Continuous line := by
  apply Continuous.subtype_mk
  exact continuous_pi fun n => Circle.isCoveringMap_exp.continuous.comp (continuous_id.div_const _)

lemma equate {a b : ↥sol} {i j : ℕ} (hij : i ≤ j) (h : a.val j = b.val j) : a.val i = b.val i := by
  induction j, hij using Nat.le_induction with
  | base => exact h
  | succ j hj ih =>
    apply ih
    rw [← a.property j, ← b.property j, h]

lemma dense_line : DenseRange line := by
  intro x
  let r (n : ℕ) := (2:ℝ)^n * Complex.arg (x.val n)
  have h : Tendsto (fun n => line (r n)) atTop (𝓝 x) := by
    apply tendsto_subtype_rng.mpr
    rw [tendsto_pi_nhds]
    intro i
    apply tendsto_const_nhds.congr'
    filter_upwards [eventually_ge_atTop i] with n hn
    symm
    apply equate hn
    change Circle.exp (r n / (2:ℝ)^n) = x.val n
    convert Circle.exp_arg (x.val n) using 1
    congr 1
    dsimp [r]
    field_simp
  exact mem_closure_of_tendsto h (Eventually.of_forall fun n => mem_range_self _)

instance : ConnectedSpace ↥sol :=
  connectedSpace_iff_univ.mpr (by simpa [dense_line.closure_range] using (isConnected_range continuous_line).closure)

lemma coord_pow (x : ↥sol) (n : ℕ) : x.val n ^ (2^n : ℕ) = x.val 0 := by
  induction n with
  | zero => simp
  | succ n ih => rw [pow_succ (2:ℕ), mul_comm, pow_mul, x.property n, ih]

lemma exp_nmul (k : ℕ) (r : ℝ) : Circle.exp (k*r) = Circle.exp r ^ k := by
  induction k with
  | zero => simp
  | succ k ih => rw [Nat.cast_succ, add_mul, one_mul, Circle.exp_add, ih, pow_succ]

lemma path_line {x : ↥sol} (p : Path 1 x) : x ∈ range line := by
  let c (n : ℕ) : C(↑unitInterval, Circle) := ⟨fun t => (p t).val n,
    (continuous_apply n).comp (continuous_subtype_val.comp p.continuous)⟩
  have h0 (n : ℕ) : c n 0 = Circle.exp 0 := by change (p 0).val n = _; rw [p.source]; simp
  let f (n : ℕ) := Circle.isCoveringMap_exp.liftPath (c n) 0 (h0 n)
  have hf (n : ℕ) (t : unitInterval) : Circle.exp (f n t) = c n t :=
    congrFun (Circle.isCoveringMap_exp.liftPath_lifts (c n) 0 (h0 n)) t
  have hz (n : ℕ) : f n 0 = 0 := Circle.isCoveringMap_exp.liftPath_zero (c n) 0 (h0 n)
  refine ⟨f 0 1, Subtype.ext (funext fun n => ?_)⟩
  have he : (fun t => (2:ℝ)^n * f n t) = ⇑(f 0) := by
    apply (Circle.isCoveringMap_exp.eq_liftPath_iff (h0 0)).mpr
    refine ⟨continuous_const.mul (f n).continuous, funext fun t => ?_, by simp [hz]⟩
    change Circle.exp ((2:ℝ)^n * f n t) = c 0 t
    rw [← Nat.cast_ofNat (R := ℝ) (n := 2), ← Nat.cast_pow, exp_nmul, hf]
    exact coord_pow (p t) n
  have hh := congrFun he 1
  change Circle.exp (f 0 1 / (2:ℝ)^n) = x.val n
  rw [← hh, mul_comm, mul_div_cancel_right₀ _ (pow_ne_zero _ (by norm_num))]
  simpa only [c, ContinuousMap.coe_mk, p.target] using hf n 1

noncomputable def bad : ↥sol := ⟨fun n => Circle.exp ((-1:ℝ)^n * (2 * Real.pi / 3)), fun n => by
  rw [← exp_double, Circle.exp_eq_exp]
  refine ⟨-((-1:ℤ)^n), ?_⟩
  push_cast
  rw [pow_succ]
  ring⟩

lemma bad_not_joined : ¬ Joined (1 : ↥sol) bad := by
  rintro ⟨p⟩
  obtain ⟨r, hr⟩ := path_line p
  have ht : Tendsto (fun n : ℕ => Circle.exp (r / (2:ℝ)^(2*n))) atTop (𝓝 1) := by
    have ht0 : Tendsto (fun n : ℕ => r / (2:ℝ)^n) atTop (𝓝 0) := by
      simpa [div_eq_mul_inv, inv_pow] using (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : 0 ≤ (2:ℝ)⁻¹) (by norm_num : (2:ℝ)⁻¹ < 1)).const_mul r
    have hmul : Tendsto (fun n : ℕ => 2*n) atTop atTop := tendsto_atTop_mono (fun n => by change n ≤ 2*n; omega) tendsto_id
    simpa only [Circle.exp_zero, Function.comp_def] using (Circle.isCoveringMap_exp.continuous.tendsto 0).comp (ht0.comp hmul)
  have hh (n : ℕ) : Circle.exp (r / (2:ℝ)^(2*n)) = Circle.exp (2 * Real.pi / 3) := by
    change (line r).val (2*n) = _
    rw [hr]
    simp [bad, pow_mul]
  have he := tendsto_nhds_unique ht (show Tendsto (fun n : ℕ => Circle.exp (r / (2:ℝ)^(2*n))) atTop (𝓝 (Circle.exp (2 * Real.pi / 3))) by simp only [hh, tendsto_const_nhds])
  obtain ⟨k, hk⟩ := Circle.exp_eq_one.mp he.symm
  have hp := Real.pi_pos
  have hk' : (k : ℝ) = 1/3 := by nlinarith
  rcases (show k ≤ 0 ∨ 1 ≤ k by omega) with h | h
  · have : (k : ℝ) ≤ 0 := by exact_mod_cast h
    linarith
  · have : (1 : ℝ) ≤ k := by exact_mod_cast h
    linarith

lemma model_of_coords {G E : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [TopologicalSpace E] [MulAction G E] [ContinuousSMul G E]
    (r : E → ℕ → ℝ) (hr : Continuous r) (ri : ∀ (g : G) x, r (g • x) = r x)
    (rp : ∀ x, ∃ i, 0 < r x i)
    (a : ∀ i, {x : E | 0 < r x i} → G) (ha : ∀ i, Continuous (a i))
    (ae : ∀ i (g : G) (x : {x : E | 0 < r x i}) (h : 0 < r (g • x.val) i),
      a i ⟨g • x.val, h⟩ = g * a i x) : IsNumerablePrincipalModel G E := by
  classical
  let p := orbitProjection G E
  have hp : IsOpenQuotientMap p := MulAction.isOpenQuotientMap_quotientMk
  have pe (g : G) (x : E) : p (g • x) = p x := MulAction.orbitRel.Quotient.quotient_smul_eq
  have po {x y : E} (h : p x = p y) : ∃ g : G, g • y = x := by
    have hh : MulAction.orbitRel G E x y := Quotient.exact h
    exact hh
  let W := {w : ℕ → ℝ | ∃ i, 0 < w i}
  let R : BorelBase G E → W := Quotient.lift (fun x => ⟨r x, rp x⟩) (by
    intro x y h
    obtain ⟨g, hg⟩ := po (Quotient.sound h)
    exact Subtype.ext (hg ▸ ri g y))
  have hR : Continuous R := hp.isQuotientMap.continuous_iff.mpr (hr.subtype_mk _)
  let V (i : ℕ) : Set W := {w | 0 < w.val i}
  have hV (i : ℕ) : IsOpen (V i) := isOpen_lt continuous_const ((continuous_apply i).comp continuous_subtype_val)
  have cV : (univ : Set W) ⊆ ⋃ i, V i := by
    intro w _
    exact mem_iUnion.mpr w.property
  let : MetricSpace W := TopologicalSpace.metrizableSpaceMetric W
  obtain ⟨φ, hφ⟩ := PartitionOfUnity.exists_isSubordinate isClosed_univ V hV cV
  let U (i : ℕ) := R ⁻¹' V i
  let ψ : PartitionOfUnity ℕ (BorelBase G E) univ := {
    toFun := fun i => (φ i).comp ⟨R, hR⟩
    locallyFinite' := φ.locallyFinite'.preimage_continuous hR
    nonneg' := fun i x => φ.nonneg i (R x)
    sum_eq_one' := fun x _ => φ.sum_eq_one (mem_univ (R x))
    sum_le_one' := fun x => φ.sum_le_one (R x) }
  refine ⟨U, ψ, fun i => (hR.closure_preimage_subset _).trans (preimage_mono (hφ i)), fun i => ⟨(hV i).preimage hR, ?_⟩⟩
  let F := ↥(p ⁻¹' U i)
  let pi' : F → ↥(U i) := (U i).restrictPreimage p
  have hpi : Continuous pi' := (hp.continuous.comp continuous_subtype_val).subtype_mk _
  have hsurj : Function.Surjective pi' := by
    intro b
    obtain ⟨x,hx⟩ := hp.surjective b.val
    exact ⟨⟨x, show p x ∈ U i from hx ▸ b.property⟩, Subtype.ext hx⟩
  have hquot : IsQuotientMap pi' := (hp.isOpenMap.restrictPreimage _).isQuotientMap hpi hsurj
  let ai : F → G := a i
  have hai : Continuous ai := ha i
  let act (g : G) (x : F) : F := ⟨g • x.val, show p (g • x.val) ∈ U i from (pe g x.val).symm ▸ x.property⟩
  have aei (g : G) (x : F) : ai (act g x) = g * ai x := ae i g x _
  let norm (x : F) : E := (ai x)⁻¹ • x.val
  have hn : Continuous norm := hai.inv.smul continuous_subtype_val
  have hpn (x : F) : p (norm x) = p x.val := pe _ _
  have hnorm (x y : F) (h : pi' x = pi' y) : norm x = norm y := by
    obtain ⟨g,hg⟩ := po (congrArg Subtype.val h)
    have hx : x = act g y := Subtype.ext hg.symm
    rw [hx]
    change (ai (act g y))⁻¹ • (g • y.val) = (ai y)⁻¹ • y.val
    rw [aei, mul_inv_rev, mul_smul, inv_smul_smul]
  let out (b : ↥(U i)) := Classical.choose (hsurj b)
  have hout (b : ↥(U i)) : pi' (out b) = b := Classical.choose_spec (hsurj b)
  let s (b : ↥(U i)) := norm (out b)
  have hs : Continuous s := by
    apply hquot.continuous_iff.mpr
    have h : s ∘ pi' = norm := funext fun x => hnorm _ _ (hout _)
    rw [h]
    exact hn
  have hps (b : ↥(U i)) : p (s b) = b.val := (hpn _).trans (congrArg Subtype.val (hout b))
  let f (z : ↥(U i) × G) : F := ⟨z.2 • s z.1, show p (z.2 • s z.1) ∈ U i from
    ((pe _ _).trans (hps _)).symm ▸ z.1.property⟩
  have hpf (b : ↥(U i)) (k : G) : pi' (f (b,k)) = b := Subtype.ext ((pe _ _).trans (hps _))
  have haf (b : ↥(U i)) (k : G) : ai (f (b,k)) = k := by
    have he : f (b,k) = act (k * (ai (out b))⁻¹) (out b) := by
      apply Subtype.ext
      exact (mul_smul k (ai (out b))⁻¹ (out b).val).symm
    rw [he, aei, mul_assoc, inv_mul_cancel, mul_one]
  let h : (↥(U i) × G) ≃ₜ F := {
    toFun := f
    invFun := fun x => (pi' x, ai x)
    left_inv := fun ⟨b,k⟩ => Prod.ext (hpf b k) (haf b k)
    right_inv := fun x => Subtype.ext (by
      change ai x • norm (out (pi' x)) = x.val
      rw [hnorm _ x (hout _)]
      exact smul_inv_smul _ _)
    continuous_toFun := (continuous_snd.smul (hs.comp continuous_fst)).subtype_mk _
    continuous_invFun := hpi.prodMk hai }
  exact ⟨h, fun b k => congrArg Subtype.val (hpf b k), fun b g k => mul_smul _ _ _⟩

abbrev Ambient := ℕ → ℝ × (ℕ → ℂ)
abbrev EC (P : Subgroup (ℕ → Circle)) :=
  {x : Ambient | (∀ i, 0 ≤ (x i).1 ∧ ∃ k : P, ∀ j, (x i).2 j = ((x i).1 : ℂ) * (k.val j : ℂ)) ∧ ∃ i, 0 < (x i).1}
abbrev E (P : Subgroup (ℕ → Circle)) := ULift.{v} (EC P)
abbrev G (P : Subgroup (ℕ → Circle)) := ULift.{u} ↥P

section
variable (P : Subgroup (ℕ → Circle))

lemma ccoord (j : ℕ) : Continuous (fun k : G.{u} P => (k.down.val j : ℂ)) :=
  continuous_subtype_val.comp ((continuous_apply j).comp (continuous_subtype_val.comp Homeomorph.ulift.continuous))

noncomputable def sm (k : G.{u} P) (x : E.{v} P) : E.{v} P :=
  ⟨⟨fun i => ((x.down.val i).1, fun j => (k.down.val j : ℂ) * (x.down.val i).2 j), by
    refine ⟨fun i => ?_, x.down.property.2⟩
    obtain ⟨hn, a, ha⟩ := x.down.property.1 i
    refine ⟨hn, k.down * a, fun j => ?_⟩
    change (k.down.val j : ℂ) * (x.down.val i).2 j = _
    rw [ha j]
    change _ = _ * ((k.down.val j * a.val j : Circle) : ℂ)
    rw [Circle.coe_mul]
    ring⟩⟩

noncomputable instance : MulAction (G.{u} P) (E.{v} P) where
  smul := sm P
  one_smul x := by
    apply ULift.ext
    apply Subtype.ext
    funext i
    apply Prod.ext
    · rfl
    · funext j
      change (1 : ℂ) * _ = _
      simp
  mul_smul a b x := by
    apply ULift.ext
    apply Subtype.ext
    funext i
    apply Prod.ext
    · rfl
    · funext j
      change ((a.down.val j * b.down.val j : Circle) : ℂ) * _ = _ * (_ * _)
      rw [Circle.coe_mul, mul_assoc]

lemma cval : Continuous (fun x : E.{v} P => x.down.val) := continuous_subtype_val.comp Homeomorph.ulift.continuous

instance : ContinuousSMul (G.{u} P) (E.{v} P) where
  continuous_smul := by
    apply Homeomorph.ulift.isInducing.continuous_iff.mpr
    apply Continuous.subtype_mk
    apply continuous_pi
    intro i
    refine (((continuous_apply i).comp ((cval P).comp continuous_snd)).fst).prodMk ?_
    apply continuous_pi
    intro j
    exact ((ccoord P j).comp continuous_fst).mul ((continuous_apply j).comp (((continuous_apply i).comp ((cval P).comp continuous_snd)).snd))

noncomputable def aa (t : ℝ) (i : ℕ) := max (1 - 2 * ((i:ℝ)+1) * t) 0
noncomputable def bb (t : ℝ) (i : ℕ) := max (2 * ((i:ℝ)+1) * t - 1) 0

noncomputable def ee (t : unitInterval) (x : E.{v} P) : E.{v} P :=
  ⟨⟨fun i => (aa t i * (x.down.val i).1 + bb t i, fun j =>
    (aa t i : ℂ) * (x.down.val i).2 j + (bb t i : ℂ)), by
    constructor
    · intro i
      obtain ⟨hn, k, hk⟩ := x.down.property.1 i
      refine ⟨add_nonneg (mul_nonneg (le_max_right _ _) hn) (le_max_right _ _), ?_⟩
      by_cases h : 2 * ((i:ℝ)+1) * (t:ℝ) ≤ 1
      · have hb : bb t i = 0 := max_eq_right (sub_nonpos.mpr h)
        refine ⟨k, fun j => ?_⟩
        simp [hb, hk j, mul_assoc]
      · have ha : aa t i = 0 := max_eq_right (sub_nonpos.mpr (le_of_lt (lt_of_not_ge h)))
        refine ⟨1, fun j => ?_⟩
        change (aa t i : ℂ) * (x.down.val i).2 j + (bb t i : ℂ) = _ * (1 : ℂ)
        simp [ha]
    · by_cases h : (t:ℝ) = 0
      · obtain ⟨i, hi⟩ := x.down.property.2
        exact ⟨i, by simpa [aa, bb, h] using hi⟩
      · have ht : 0 < (t:ℝ) := lt_of_le_of_ne t.property.1 (Ne.symm h)
        obtain ⟨i, hi⟩ := exists_nat_gt (1 / (2 * (t:ℝ)))
        have hi' := (div_lt_iff₀ (by positivity : 0 < 2 * (t:ℝ))).mp hi
        have hb : 0 < bb t i := lt_max_of_lt_left (sub_pos.mpr (by nlinarith))
        exact ⟨i, add_pos_of_nonneg_of_pos (mul_nonneg (le_max_right _ _) (x.down.property.1 i).1) hb⟩⟩⟩

lemma ee_cont : Continuous (fun tx : unitInterval × E.{v} P => ee P tx.1 tx.2) := by
  apply Homeomorph.ulift.isInducing.continuous_iff.mpr
  apply Continuous.subtype_mk
  apply continuous_pi
  intro i
  have ca : Continuous (fun tx : unitInterval × E.{v} P => aa tx.1 i) :=
    (continuous_const.sub (continuous_const.mul (continuous_subtype_val.comp continuous_fst))).max continuous_const
  have cb : Continuous (fun tx : unitInterval × E.{v} P => bb tx.1 i) :=
    ((continuous_const.mul (continuous_subtype_val.comp continuous_fst)).sub continuous_const).max continuous_const
  have cv := (continuous_apply i).comp ((cval P).comp (continuous_snd (X := unitInterval)))
  refine ((ca.mul cv.fst).add cb).prodMk (continuous_pi fun j => ?_)
  exact ((Complex.continuous_ofReal.comp ca).mul ((continuous_apply j).comp cv.snd)).add (Complex.continuous_ofReal.comp cb)

noncomputable def e0 : E.{v} P := ⟨⟨fun _ => (1, fun _ => 1), by
  constructor
  · intro i
    refine ⟨by norm_num, 1, fun j => ?_⟩
    change (1:ℂ) = ((1:ℝ):ℂ) * (1:ℂ)
    norm_num
  · exact ⟨0, by norm_num⟩⟩⟩

instance : ContractibleSpace (E.{v} P) := by
  apply (contractible_iff_id_nullhomotopic _).mpr
  refine ⟨ee P 1 (e0 P), ⟨⟨fun tx => ee P tx.1 tx.2, ee_cont P⟩, ?_, ?_⟩⟩
  · intro x
    apply ULift.ext
    apply Subtype.ext
    funext i
    apply Prod.ext
    · change aa 0 i * (x.down.val i).1 + bb 0 i = _
      simp [aa, bb]
    · funext j
      change (aa 0 i : ℂ) * (x.down.val i).2 j + (bb 0 i : ℂ) = _
      simp [aa, bb]
  · intro x
    apply ULift.ext
    apply Subtype.ext
    have ha (i : ℕ) : aa 1 i = 0 := max_eq_right (by linarith [Nat.cast_nonneg (α := ℝ) i])
    funext i
    apply Prod.ext
    · change aa 1 i * (x.down.val i).1 + bb 1 i = aa 1 i * ((e0.{v} P).down.val i).1 + bb 1 i
      simp [ha]
    · funext j
      change (aa 1 i : ℂ) * (x.down.val i).2 j + (bb 1 i : ℂ) = (aa 1 i : ℂ) * ((e0.{v} P).down.val i).2 j + (bb 1 i : ℂ)
      simp [ha]

def rad (x : E.{v} P) (i : ℕ) : ℝ := (x.down.val i).1

noncomputable def coord (i : ℕ) (x : {x : E.{v} P | 0 < rad P x i}) : G.{u} P :=
  ⟨Classical.choose (x.val.down.property.1 i).2⟩

lemma coord_spec (i j : ℕ) (x : {x : E.{v} P | 0 < rad P x i}) :
    ((coord.{u,v} P i x).down.val j : ℂ) = (x.val.down.val i).2 j / (rad P x.val i : ℂ) := by
  have hr : (rad P x.val i : ℂ) ≠ 0 := by exact_mod_cast x.property.ne'
  apply (eq_div_iff hr).mpr
  rw [mul_comm]
  exact (Classical.choose_spec (x.val.down.property.1 i).2 j).symm

lemma ccoord' (i : ℕ) : Continuous (coord.{u,v} P i) := by
  apply Homeomorph.ulift.isInducing.continuous_iff.mpr
  apply continuous_induced_rng.mpr
  apply continuous_pi
  intro j
  apply continuous_induced_rng.mpr
  change Continuous (fun x => ((coord.{u,v} P i x).down.val j : ℂ))
  simp only [coord_spec]
  have cv := (continuous_apply i).comp ((cval P).comp (continuous_subtype_val (p := fun x : E.{v} P => 0 < rad P x i)))
  exact ((continuous_apply j).comp cv.snd).div (Complex.continuous_ofReal.comp cv.fst) (fun x => by
    change (rad P x.val i : ℂ) ≠ 0
    exact_mod_cast x.property.ne')

lemma ecoord (i : ℕ) (k : G.{u} P) (x : {x : E.{v} P | 0 < rad P x i})
    (h : 0 < rad P (k • x.val) i) : coord.{u,v} P i ⟨k • x.val, h⟩ = k * coord.{u,v} P i x := by
  apply ULift.ext
  apply Subtype.ext
  funext j
  apply Subtype.ext
  change ((coord.{u,v} P i ⟨k • x.val, h⟩).down.val j : ℂ) = (((k.down.val j) * (coord.{u,v} P i x).down.val j : Circle) : ℂ)
  rw [Circle.coe_mul, coord_spec, coord_spec]
  change _ * _ / _ = _ * (_ / _)
  rw [mul_div_assoc] <;> rfl

lemma model : IsNumerablePrincipalModel (G.{u} P) (E.{v} P) :=
  model_of_coords (rad P)
    (continuous_pi fun i => ((continuous_apply i).comp (cval P)).fst)
    (fun _ _ => rfl) (fun x => x.down.property.2) (coord.{u,v} P) (ccoord' P) (ecoord P)

noncomputable instance : MulAction (G.{u} P) (G.{v} P) where
  smul g x := ⟨g.down * x.down⟩
  one_smul x := by apply ULift.ext; exact one_mul x.down
  mul_smul g h x := by apply ULift.ext; exact mul_assoc g.down h.down x.down

instance : ContinuousSMul (G.{u} P) (G.{v} P) where
  continuous_smul := Homeomorph.ulift.isInducing.continuous_iff.mpr
    (((Homeomorph.ulift.continuous).comp continuous_fst).mul (Homeomorph.ulift.continuous.comp continuous_snd))

end

lemma deg_zero {G X : Type*} [Group G] [TopologicalSpace G] [TopologicalSpace X]
    [MulAction G X] [ContinuousSMul G X] {g : G} {x : X}
    (h : ¬ Joined x (g⁻¹ • x)) (hf : ∀ y : X, y ∉ MulAction.fixedPoints G X) :
    ¬ InducesIdentity (MulAction.fixedPoints G X) 0
      ⟨fun y => g⁻¹ • y, continuous_const_smul (g⁻¹)⟩ := by
  classical
  let t0 : ↥(SimplexCategory.toTop₀.obj (SimplexCategory.mk 0)) := Classical.choice inferInstance
  let c : SingularSimplex X 0 → ℚ := fun s => if Joined x (s t0) then 1 else 0
  intro hid
  have hb : VanishesOn (MulAction.fixedPoints G X) c := fun s hs => False.elim (hf _ (hs t0))
  have hz : ∀ s, coboundary c s = 0 := by
    intro s
    have hj : Joined (singularFace 0 s t0) (singularFace 1 s t0) := by
      apply Joined.map (f := s) _ s.continuous
      exact PathConnectedSpace.joined _ _
    have he : c (singularFace 0 s) = c (singularFace 1 s) := by
      dsimp [c]
      rw [show Joined x (singularFace 0 s t0) ↔ Joined x (singularFace 1 s t0) from
        ⟨fun ht => ht.trans hj, fun ht => ht.trans hj.symm⟩]
    simp [coboundary, Fin.sum_univ_two, he]
  have he := hid c hb hz (ContinuousMap.const _ x)
  change (if Joined x (g⁻¹ • x) then (1 : ℚ) else 0) - (if Joined x x then (1 : ℚ) else 0) = 0 at he
  simp [h, Joined.refl] at he

lemma detects {G X E : Type*} [CommGroup G] [TopologicalSpace G] [IsTopologicalGroup G]
    [T2Space G] [CompactSpace G] [ConnectedSpace G]
    [TopologicalSpace X] [CompactSpace X] [MulAction G X] [ContinuousSMul G X]
    [TopologicalSpace E] [MulAction G E] [ContinuousSMul G E] [ContractibleSpace E]
    (M : IsNumerablePrincipalModel G E) (e : E) (g : G)
    (hne : ¬ InducesIdentity (MulAction.fixedPoints G X) 0
      ⟨fun y => g⁻¹ • y, continuous_const_smul (g⁻¹)⟩)
    (h : UniversallyTrivial.{u_1,u_2,u_3} true) : False := by
  let p := orbitProjection G E
  have hp : Continuous p := (MulAction.isOpenQuotientMap_quotientMk (Γ := G) (T := E)).continuous
  have he : p (g • e) = p e := MulAction.orbitRel.Quotient.quotient_smul_eq
  let l := (PathConnectedSpace.joined e (g • e)).some
  let pl := (l.map hp).cast rfl he.symm
  apply hne
  exact h G X E M e 0 (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk pl)) pl g l rfl (fun _ => rfl)

lemma counter : ¬ UniversallyTrivial.{u,v,w} true := by
  intro h
  let : ConnectedSpace (G.{u} sol) := Homeomorph.ulift.connectedSpace_iff.mpr inferInstance
  let g : G.{u} sol := ⟨bad⁻¹⟩
  let x : G.{v} sol := ⟨1⟩
  apply detects (X := G.{v} sol) (model.{u,w} sol) (e0 sol) g _ h
  apply deg_zero (x := x)
  · intro hj
    apply bad_not_joined
    have ht := hj.map Homeomorph.ulift.continuous
    change Joined (1 : ↥sol) ((bad⁻¹)⁻¹ * 1) at ht
    simpa using ht
  · intro y hy
    apply bad_not_joined
    have he := congrArg ULift.down (hy (ULift.up.{u} bad))
    change bad * y.down = y.down at he
    have h1 : bad = 1 := mul_right_cancel (he.trans (one_mul _).symm)
    rw [h1]

lemma fixed : UniversallyTrivial false := by
  intro G _ _ _ _ _ _ X _ _ _ _ E _ _ _ _ hm e q b γ p g lift hp hl
  change InducesIdentity (∅ : Set ↥(MulAction.fixedPoints G X)) q (fixedTranslation (X := X) (g⁻¹))
  have he : fixedTranslation (X := X) (g⁻¹) = ContinuousMap.id _ := by
    apply ContinuousMap.ext
    intro x
    exact Subtype.ext (x.property _)
  rw [he]
  intro c hc hd
  have hz : (fun s => c ((ContinuousMap.id _).comp s) - c s) = (fun _ => 0) := by
    funext s
    simp
  rw [hz]
  cases q with
  | zero => intro s; rfl
  | succ q =>
    refine ⟨fun _ => 0, fun _ _ => rfl, fun s => ?_⟩
    simp [coboundary]

end OMAWork

theorem OMA.solution : type_of% @OMA.S_mo_491167.main := by
  exact ⟨OMAWork.counter, OMAWork.fixed⟩