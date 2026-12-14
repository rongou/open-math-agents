import OMAStatements.S_mo_187968

open OMA.S_mo_187968 Set Filter Topology

namespace OMA.Counter187968

abbrev Circle := AddCircle (1 : ℝ)
instance : Fact ((0 : ℝ) < 1) := ⟨zero_lt_one⟩

noncomputable def unitFrac (d : ℕ) : Circle := ((1 / (d : ℝ) : ℝ) : Circle)
lemma unitFrac_order (d : ℕ) (hd : 0 < d) : addOrderOf (unitFrac d) = d := by
  simpa [unitFrac] using (AddCircle.addOrderOf_div_of_gcd_eq_one (𝕜 := ℝ) (p := 1) (m := 1) hd (Nat.gcd_one_left d))
lemma unitFrac_kill (d : ℕ) (hd : 0 < d) : d • unitFrac d = 0 := by
  conv_lhs => congr; rw [← unitFrac_order d hd]
  exact addOrderOf_nsmul_eq_zero (unitFrac d)
lemma circle_ne : unitFrac 2 ≠ 0 := by
  intro h
  have hh := unitFrac_order 2 (by decide)
  rw [h, addOrderOf_zero] at hh
  omega

noncomputable def rot (n : ℕ) : ZMod (2 ^ n) →+ Circle :=
  ZMod.lift _ ⟨zmultiplesHom Circle (unitFrac (2 ^ n)), by
    change ((2 ^ n : ℕ) : ℤ) • unitFrac (2 ^ n) = 0
    rw [natCast_zsmul]
    exact unitFrac_kill _ (by positivity)⟩
lemma rot_inj (n : ℕ) : Function.Injective (rot n) := by
  unfold rot
  rw [ZMod.lift_injective]
  intro m hm
  change m • unitFrac (2 ^ n) = 0 at hm
  rw [← addOrderOf_dvd_iff_zsmul_eq_zero, unitFrac_order _ (by positivity)] at hm
  exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr hm

noncomputable def prElt (k : ℕ) : Prufer2 :=
  ⟨unitFrac (2 ^ k), ⟨k, unitFrac_kill _ (by positivity)⟩⟩
lemma pr_ne : prElt 1 ≠ 0 := fun h => circle_ne (congrArg Subtype.val h)
lemma pr_mul (k : ℕ) : (2 ^ k : ℕ) • prElt (k+1) = prElt 1 := by
  apply Subtype.ext
  change (2 ^ k : ℕ) • unitFrac (2 ^ (k+1)) = unitFrac 2
  unfold unitFrac
  rw [← AddCircle.coe_nsmul]
  congr 1
  push_cast
  rw [pow_succ, nsmul_eq_mul]
  push_cast
  field_simp

lemma pr_finite {B : Type*} [AddGroup B] [Fintype B] (f : Prufer2 →+ B) : f (prElt 1) = 0 := by
  let k := Fintype.card B
  let b := prElt (k+1)
  have hb : (2 ^ (k+1) : ℕ) • f b = 0 := by
    rw [← map_nsmul, ← map_zero f]
    apply congrArg f
    apply Subtype.ext
    exact unitFrac_kill _ (by positivity)
  have hd := addOrderOf_dvd_iff_nsmul_eq_zero.mpr hb
  obtain ⟨j, _, hj⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp hd
  have hjk : j ≤ k := by
    have hle : addOrderOf (f b) ≤ k := addOrderOf_le_card_univ
    rw [hj] at hle
    exact Nat.lt_two_pow_self.le.trans hle
  rw [← pr_mul k, map_nsmul]
  apply addOrderOf_dvd_iff_nsmul_eq_zero.mp
  rw [hj]
  exact pow_dvd_pow _ hjk

noncomputable def act {G Y : Type} [AddGroup G] [TopologicalSpace Y] [AddAction G Y]
    (hc : ∀ a : G, Continuous fun y : Y => a +ᵥ y) (a : G) : Y ≃ₜ Y where
  toFun y := a +ᵥ y
  invFun y := (-a) +ᵥ y
  left_inv y := by
    change (-a) +ᵥ (a +ᵥ y) = y
    rw [← add_vadd, neg_add_cancel, zero_vadd]
  right_inv y := by
    change a +ᵥ ((-a) +ᵥ y) = y
    rw [← add_vadd, add_neg_cancel, zero_vadd]
  continuous_toFun := hc a
  continuous_invFun := hc (-a)

-- Connected components on different levels have distinct cardinalities.
noncomputable def Tags : ℕ → Type
  | 0 => PUnit
  | n+1 => Set (Tags n → Circle)
abbrev Piece (n : ℕ) := Tags n → Circle

noncomputable def tag (n : ℕ) : Tags n := by
  cases n with
  | zero => exact PUnit.unit
  | succ n => exact (∅ : Set (Piece n))

lemma piece_card : StrictMono (fun n => Cardinal.mk (Piece n)) := by
  apply strictMono_nat_of_lt_succ
  intro n
  refine (Cardinal.cantor (Cardinal.mk (Piece n))).trans_le ?_
  rw [← Cardinal.mk_set]
  change Cardinal.mk (Tags (n+1)) ≤ Cardinal.mk (Tags (n+1) → Circle)
  classical
  apply Cardinal.mk_le_of_injective (f := fun i j : Tags (n+1) => if j = i then unitFrac 2 else 0)
  intro i j hij
  by_contra hne
  have hh := congrFun hij i
  simp [hne, circle_ne] at hh

lemma piece_big (n : ℕ) : 1 < Cardinal.mk (Piece n) := by
  apply Cardinal.one_lt_iff_nontrivial.mpr
  refine ⟨⟨(fun _ => unitFrac 2), 0, ?_⟩⟩
  intro h
  exact circle_ne (congrFun h (tag n))

abbrev Digit (n : ℕ) := ZMod (2 ^ n)
instance (n : ℕ) : NeZero (2 ^ n) := ⟨by positivity⟩
abbrev Digits := ∀ n, Digit n
abbrev Base := OnePoint ℕ × Digits
abbrev Amb := Base × (∀ n, Piece n)

def good : Set Amb := {v |
  (∀ m i : ℕ, v.1.1 = (m : OnePoint ℕ) → m ≤ i → v.1.2 i = 0) ∧
  (∀ i : ℕ, v.1.1 ≠ (i : OnePoint ℕ) → v.2 i = 0)}

abbrev X := ↥good
def lev (x : X) : OnePoint ℕ := x.1.1.1
def digs (x : X) : Digits := x.1.1.2
def pcs (x : X) : ∀ n, Piece n := x.1.2
def base (x : X) : Base := x.1.1

lemma cont_base : Continuous base := continuous_fst.comp continuous_subtype_val
lemma cont_lev : Continuous lev := continuous_fst.comp cont_base
lemma cont_digs : Continuous digs := continuous_snd.comp cont_base
lemma cont_pcs : Continuous pcs := continuous_snd.comp continuous_subtype_val

lemma clopen_level (n : ℕ) : IsClopen ({(n : OnePoint ℕ)} : Set (OnePoint ℕ)) := by
  refine ⟨isClosed_singleton, ?_⟩
  simpa using (OnePoint.isOpenMap_coe ({n} : Set ℕ) (isOpen_discrete _))

lemma closed_good : IsClosed good := by
  change IsClosed ({v : Amb | _} ∩ {v : Amb | _})
  apply IsClosed.inter
  · simp only [Set.ofPred_forall]
    apply isClosed_iInter
    intro m
    apply isClosed_iInter
    intro i
    by_cases h : m ≤ i
    · simp only [h, true_implies]
      let s : Set Amb := (fun v : Amb => v.1.1) ⁻¹' {(m : OnePoint ℕ)}
      rw [show {v : Amb | v.1.1 = (m : OnePoint ℕ) → v.1.2 i = 0} = sᶜ ∪ {v : Amb | v.1.2 i = 0} by
        ext v
        change (v.1.1 = (m : OnePoint ℕ) → v.1.2 i = 0) ↔ v.1.1 ≠ (m : OnePoint ℕ) ∨ v.1.2 i = 0
        by_cases hv : v.1.1 = (m : OnePoint ℕ) <;> simp [hv]]
      exact ((clopen_level m).2.preimage (continuous_fst.comp continuous_fst)).isClosed_compl.union
        (isClosed_eq ((continuous_apply i).comp (continuous_snd.comp continuous_fst)) continuous_const)
    · simp [h]
  · simp only [Set.ofPred_forall]
    apply isClosed_iInter
    intro i
    let s : Set Amb := (fun v : Amb => v.1.1) ⁻¹' {(i : OnePoint ℕ)}
    rw [show {v : Amb | v.1.1 ≠ (i : OnePoint ℕ) → v.2 i = 0} = s ∪ {v : Amb | v.2 i = 0} by
      ext v
      change (v.1.1 ≠ (i : OnePoint ℕ) → v.2 i = 0) ↔ v.1.1 = (i : OnePoint ℕ) ∨ v.2 i = 0
      by_cases hv : v.1.1 = (i : OnePoint ℕ) <;> simp [hv]]
    exact (isClosed_singleton.preimage (continuous_fst.comp continuous_fst)).union
      (isClosed_eq ((continuous_apply i).comp continuous_snd) continuous_const)

instance : CompactSpace X := isCompact_iff_compactSpace.mp closed_good.isCompact

abbrev Prefix (n : ℕ) := {g : Digits // ∀ i, n ≤ i → g i = 0}

noncomputable instance (n : ℕ) : Fintype (Prefix n) :=
  Fintype.ofInjective (fun g (i : Fin n) => g.val i) (by
    intro g h he
    apply Subtype.ext
    funext i
    by_cases hi : i < n
    · exact congrFun he ⟨i, hi⟩
    · rw [g.prop i (by omega), h.prop i (by omega)])

noncomputable def point (n : ℕ) (g : Prefix n) (p : Piece n) : X := by
  classical
  refine ⟨((n, g.val), Function.update 0 n p), ?_⟩
  constructor
  · intro m i he hi
    have hm : n = m := OnePoint.coe_injective he
    exact g.prop i (hm ▸ hi)
  · intro i hi
    have hn : i ≠ n := fun hn => hi (by simp [hn])
    exact Function.update_of_ne hn _ _

noncomputable def limPoint : X :=
  ⟨((OnePoint.infty, 0), 0), ⟨by intros; rfl, by intros; rfl⟩⟩

noncomputable def seq (n : ℕ) : X := point n ⟨0, by intros; rfl⟩ 0

lemma seq_eq (n : ℕ) : (seq n).val = (((n : OnePoint ℕ), 0), 0) := by
  classical
  change (((n : OnePoint ℕ), 0), Function.update (0 : ∀ i, Piece i) n 0) = _
  congr 1
  funext i
  by_cases h : i = n <;> simp [h]

lemma seq_tendsto : Tendsto seq atTop (𝓝 limPoint) := by
  apply (Topology.IsEmbedding.subtypeVal.tendsto_nhds_iff).mpr
  change Tendsto (fun n => (seq n).val) atTop (𝓝 (((OnePoint.infty, 0), 0) : Amb))
  simp_rw [seq_eq]
  apply Tendsto.prodMk_nhds _ tendsto_const_nhds
  apply Tendsto.prodMk_nhds _ tendsto_const_nhds
  apply OnePoint.tendsto_coe_infty.mono_left
  rw [Filter.coclosedCompact_eq_cocompact, Filter.cocompact_eq_cofinite]
  exact Filter.atTop_le_cofinite

lemma cont_point (n : ℕ) (g : Prefix n) : Continuous (point n g) := by
  classical
  apply Continuous.subtype_mk
  change Continuous (fun p => (((n : OnePoint ℕ), g.val), Function.update (0 : ∀ i, Piece i) n p))
  apply continuous_const.prodMk
  rw [continuous_pi_iff]
  intro i
  by_cases hi : i = n
  · subst i
    simp only [Function.update_self]
    exact continuous_id
  · simp only [Function.update_of_ne hi]
    exact continuous_const

lemma point_decomp (x : X) (n : ℕ) (hn : lev x = (n : OnePoint ℕ)) :
    point n ⟨digs x, fun i hi => x.prop.1 n i hn hi⟩ (pcs x n) = x := by
  classical
  apply Subtype.ext
  apply Prod.ext
  · exact Prod.ext hn.symm rfl
  · change Function.update (0 : ∀ i, Piece i) n (pcs x n) = pcs x
    funext i
    by_cases hi : i = n
    · subst i
      exact Function.update_self _ _ _
    · rw [Function.update_of_ne hi]
      exact (x.prop.2 i (by rw [show x.val.1.1 = lev x from rfl, hn]; exact fun h => hi (OnePoint.coe_injective h).symm)).symm

lemma base_eq_of_mem {x y : X} (h : y ∈ connectedComponent x) : base y = base x := by
  have hh := cont_base.mapsTo_connectedComponent x h
  simpa only [connectedComponent_eq_singleton, mem_singleton_iff] using hh

lemma finite_comp (x : X) (n : ℕ) (hn : lev x = (n : OnePoint ℕ)) :
    connectedComponent x = range (point n ⟨digs x, fun i hi => x.prop.1 n i hn hi⟩) := by
  let g : Prefix n := ⟨digs x, fun i hi => x.prop.1 n i hn hi⟩
  apply Subset.antisymm
  · intro y hy
    have hh := base_eq_of_mem hy
    have h1 : lev y = (n : OnePoint ℕ) := (congrArg Prod.fst hh).trans hn
    have h2 : digs y = digs x := congrArg Prod.snd hh
    refine ⟨pcs y n, ?_⟩
    have he : (⟨digs y, fun i hi => y.prop.1 n i h1 hi⟩ : Prefix n) = g := Subtype.ext h2
    simpa only [he] using point_decomp y n h1
  · exact (isPreconnected_range (cont_point n g)).subset_connectedComponent ⟨pcs x n, point_decomp x n hn⟩

lemma inf_pcs (x : X) (hx : lev x = OnePoint.infty) : pcs x = 0 := by
  funext i
  apply x.prop.2 i
  change lev x ≠ (i : OnePoint ℕ)
  rw [hx]
  exact OnePoint.infty_ne_coe i

lemma inf_comp (x : X) (hx : lev x = OnePoint.infty) : connectedComponent x = {x} := by
  apply Subset.antisymm
  · intro y hy
    have hh := base_eq_of_mem hy
    apply Set.mem_singleton_iff.mpr
    apply Subtype.ext
    refine Prod.ext hh ?_
    exact (inf_pcs y ((congrArg Prod.fst hh).trans hx)).trans (inf_pcs x hx).symm
  · exact singleton_subset_iff.mpr mem_connectedComponent

noncomputable def levCard (l : OnePoint ℕ) : Cardinal.{0} := l.elim 1 (fun n => Cardinal.mk (Piece n))

lemma levCard_inj : Function.Injective levCard := by
  intro a b h
  induction a using OnePoint.rec with
  | infty =>
    induction b using OnePoint.rec with
    | infty => rfl
    | coe n => exact ((piece_big n).ne h).elim
  | coe m =>
    induction b using OnePoint.rec with
    | infty => exact ((piece_big m).ne h.symm).elim
    | coe n => exact congrArg OnePoint.some (piece_card.injective h)

lemma comp_card (x : X) : Cardinal.mk ↥(connectedComponent x) = levCard (lev x) := by
  classical
  by_cases h : lev x = OnePoint.infty
  · rw [inf_comp x h, h]
    exact Cardinal.mk_singleton _
  · obtain ⟨n, hn⟩ := OnePoint.ne_infty_iff_exists.mp h
    have hn' := hn.symm
    rw [finite_comp x n hn', hn']
    let g : Prefix n := ⟨digs x, fun i hi => x.prop.1 n i hn' hi⟩
    apply Cardinal.mk_congr
    apply (Equiv.ofInjective (point n g) ?_).symm
    intro p q hpq
    have hh := congrArg (fun x : X => pcs x n) hpq
    change Function.update (0 : ∀ i, Piece i) n p n = Function.update (0 : ∀ i, Piece i) n q n at hh
    simpa only [Function.update_self] using hh

lemma homeo_comp (e : X ≃ₜ X) (x : X) : e '' connectedComponent x = connectedComponent (e x) := by
  have he : e '' (univ : Set X) = univ := by rw [Set.image_univ, e.surjective.range_eq]
  simpa only [connectedComponentIn_univ, he] using
    (e.image_connectedComponentIn (s := univ) (x := x) (mem_univ _))

lemma lev_pres (e : X ≃ₜ X) (x : X) : lev (e x) = lev x := by
  apply levCard_inj
  rw [← comp_card, ← comp_card, ← homeo_comp e x]
  exact (Cardinal.mk_congr (e.image (connectedComponent x)).toEquiv).symm

noncomputable def small (n : ℕ) : Set (OnePoint ℕ) := OnePoint.some '' Iic n

lemma small_clopen (n : ℕ) : IsClopen (small n) :=
  ⟨OnePoint.isClosed_image_coe.mpr ⟨isClosed_discrete _, (Set.finite_Iic n).isCompact⟩,
   OnePoint.isOpen_image_coe.mpr (isOpen_discrete _)⟩

-- At levels where digit n is unavailable, rotate the circle factors instead.
noncomputable def dShift (n : ℕ) (a : Digit n) (l : OnePoint ℕ) : Digits :=
  (small n)ᶜ.indicator (fun _ => Pi.single n a) l
noncomputable def pShift (n : ℕ) (a : Digit n) (l : OnePoint ℕ) : ∀ i, Piece i :=
  fun i => ({(i : OnePoint ℕ)} : Set (OnePoint ℕ)).indicator (fun _ _ => rot n a) l

lemma dShift_cont (n : ℕ) (a : Digit n) : Continuous (dShift n a) :=
  (small_clopen n).compl.continuous_indicator continuous_const
lemma pShift_cont (n : ℕ) (a : Digit n) : Continuous (pShift n a) :=
  continuous_pi fun i => (clopen_level i).continuous_indicator continuous_const

noncomputable def step (n : ℕ) (a : Digit n) (x : X) : X := by
  classical
  refine ⟨((lev x, digs x + dShift n a (lev x)), pcs x + pShift n a (lev x)), ?_⟩
  constructor
  · intro m i hm hi
    change lev x = (m : OnePoint ℕ) at hm
    change digs x i + dShift n a (lev x) i = 0
    have hz : digs x i = 0 := x.prop.1 m i hm hi
    rw [hz, zero_add]
    by_cases hs : lev x ∈ (small n)ᶜ
    · rw [dShift, Set.indicator_of_mem hs]
      have hn : n < m := by
        by_contra! hle
        exact hs ⟨m, hle, hm.symm⟩
      exact Pi.single_eq_of_ne (by omega) a
    · rw [dShift, Set.indicator_of_notMem hs]
      rfl
  · intro i hi
    change lev x ≠ (i : OnePoint ℕ) at hi
    change pcs x i + pShift n a (lev x) i = 0
    have hz : pcs x i = 0 := x.prop.2 i hi
    have hn : lev x ∉ ({(i : OnePoint ℕ)} : Set (OnePoint ℕ)) := hi
    rw [hz, zero_add, pShift, Set.indicator_of_notMem hn]

lemma step_cont (n : ℕ) (a : Digit n) : Continuous (step n a) := by
  apply Continuous.subtype_mk
  exact (cont_lev.prodMk (cont_digs.add ((dShift_cont n a).comp cont_lev))).prodMk
    (cont_pcs.add ((pShift_cont n a).comp cont_lev))

lemma step_zero (n : ℕ) (x : X) : step n 0 x = x := by
  classical
  apply Subtype.ext
  refine Prod.ext (Prod.ext ?_ ?_) ?_
  · rfl
  · change digs x + dShift n 0 (lev x) = digs x
    have hz : dShift n 0 (lev x) = 0 := by
      by_cases h : lev x ∈ (small n)ᶜ
      · rw [dShift, Set.indicator_of_mem h, Pi.single_zero]
      · exact Set.indicator_of_notMem h _
    rw [hz, add_zero]
  · change pcs x + pShift n 0 (lev x) = pcs x
    have hz : pShift n 0 (lev x) = 0 := by
      funext i
      by_cases h : lev x ∈ ({(i : OnePoint ℕ)} : Set (OnePoint ℕ))
      · rw [pShift, Set.indicator_of_mem h, map_zero]
        rfl
      · exact Set.indicator_of_notMem h _
    rw [hz, add_zero]

lemma step_add (n : ℕ) (a b : Digit n) (x : X) : step n (a+b) x = step n a (step n b x) := by
  classical
  apply Subtype.ext
  refine Prod.ext (Prod.ext ?_ ?_) ?_
  · rfl
  · change digs x + dShift n (a+b) (lev x) = (digs x + dShift n b (lev x)) + dShift n a (lev x)
    rw [add_assoc, add_comm (dShift n b _), add_right_inj]
    by_cases hh : lev x ∈ (small n)ᶜ
    · simp only [dShift, Set.indicator_of_mem hh, Pi.single_add]
    · simp only [dShift, Set.indicator_of_notMem hh, add_zero]
  · change pcs x + pShift n (a+b) (lev x) = (pcs x + pShift n b (lev x)) + pShift n a (lev x)
    rw [add_assoc, add_comm (pShift n b _), add_right_inj]
    funext i j
    change pShift n (a+b) (lev x) i j = pShift n a (lev x) i j + pShift n b (lev x) i j
    by_cases hh : lev x ∈ ({(i : OnePoint ℕ)} : Set (OnePoint ℕ))
    · simp only [pShift, Set.indicator_of_mem hh, map_add]
    · simp only [pShift, Set.indicator_of_notMem hh, Pi.zero_apply, add_zero]

lemma step_free (n : ℕ) (a : Digit n) (x : X) (h : step n a x = x) : a = 0 := by
  classical
  by_cases hs : lev x ∈ (small n)ᶜ
  · have he := congrArg (fun x : X => digs x n) h
    change digs x n + dShift n a (lev x) n = digs x n at he
    rw [dShift, Set.indicator_of_mem hs, Pi.single_eq_same] at he
    exact add_left_cancel (he.trans (add_zero _).symm)
  · have hs' : lev x ∈ small n := by simpa using hs
    obtain ⟨i, _, hi⟩ := hs'
    have he := congrArg (fun x : X => pcs x i (tag i)) h
    change pcs x i (tag i) + pShift n a (lev x) i (tag i) = pcs x i (tag i) at he
    rw [pShift, Set.indicator_of_mem (Set.mem_singleton_iff.mpr hi.symm)] at he
    apply rot_inj n
    rw [map_zero]
    exact add_left_cancel (he.trans (add_zero _).symm)

lemma finite_actions (n : ℕ) : ∃ a : AddAction (Digit n) X, IsFreeAction (Digit n) X a := by
  let a : AddAction (Digit n) X :=
    { vadd := step n, zero_vadd := step_zero n, add_vadd := step_add n }
  exact ⟨a, step_cont n, fun g hg x hx => hg (step_free n g x hx)⟩

-- Each homeomorphism permutes the finite set of components on each finite level.
noncomputable def prefMap (n : ℕ) (e : X ≃ₜ X) (g : Prefix n) : Prefix n :=
  ⟨digs (e (point n g 0)), fun i hi => (e (point n g 0)).prop.1 n i (lev_pres e _ ) hi⟩

lemma prefMap_apply (n : ℕ) (e : X ≃ₜ X) (x : X) (hx : lev x = (n : OnePoint ℕ)) :
    (prefMap n e ⟨digs x, fun i hi => x.prop.1 n i hx hi⟩).val = digs (e x) := by
  have h : point n ⟨digs x, fun i hi => x.prop.1 n i hx hi⟩ 0 ∈ connectedComponent x := by
    rw [finite_comp x n hx]
    exact ⟨0, rfl⟩
  exact congrArg Prod.snd (base_eq_of_mem (e.continuous.mapsTo_connectedComponent x h))

noncomputable def prefPerm (n : ℕ) (e : X ≃ₜ X) : Equiv.Perm (Prefix n) where
  toFun := prefMap n e
  invFun := prefMap n e.symm
  left_inv g := by
    apply Subtype.ext
    have hh : (prefMap n e.symm (prefMap n e g)).val = digs (e.symm (e (point n g 0))) :=
      prefMap_apply n e.symm (e (point n g 0)) (lev_pres e _)
    rw [hh, e.symm_apply_apply] <;> rfl
  right_inv g := by
    apply Subtype.ext
    have hh : (prefMap n e (prefMap n e.symm g)).val = digs (e (e.symm (point n g 0))) :=
      prefMap_apply n e (e.symm (point n g 0)) (lev_pres e.symm _)
    rw [hh, e.apply_symm_apply] <;> rfl

noncomputable def permAction [AddAction Prufer2 X] (n : ℕ)
    (hc : ∀ a : Prufer2, Continuous fun x : X => a +ᵥ x) :
    Prufer2 →+ Additive (Equiv.Perm (Prefix n)) where
  toFun a := Additive.ofMul (prefPerm n (act hc a))
  map_zero' := by
    change prefPerm n (act hc 0) = (1 : Equiv.Perm (Prefix n))
    apply Equiv.ext
    intro g
    apply Subtype.ext
    change digs ((0 : Prufer2) +ᵥ point n g 0) = g.val
    rw [zero_vadd]
    rfl
  map_add' a b := by
    change prefPerm n (act hc (a+b)) = prefPerm n (act hc a) * prefPerm n (act hc b)
    apply Equiv.ext
    intro g
    apply Subtype.ext
    change digs ((a+b) +ᵥ point n g 0) = (prefMap n (act hc a) (prefMap n (act hc b) g)).val
    rw [add_vadd]
    exact (prefMap_apply n (act hc a) (act hc b (point n g 0)) (lev_pres (act hc b) _)).symm

lemma no_prufer : ¬ (∃ a : AddAction Prufer2 X, IsFreeAction Prufer2 X a) := by
  classical
  rintro ⟨a, hf⟩
  letI := a
  obtain ⟨hc, hfree⟩ := hf
  let e := act hc (prElt 1)
  have he (n : ℕ) : digs (e (seq n)) = 0 := by
    have h := pr_finite (permAction n hc)
    change prefPerm n e = (1 : Equiv.Perm (Prefix n)) at h
    exact congrArg (fun p : Equiv.Perm (Prefix n) => (p ⟨0, by intros; rfl⟩).val) h
  have hlim : digs (e limPoint) = 0 := by
    have hh := (cont_digs.comp e.continuous).continuousAt.tendsto.comp seq_tendsto
    have heq : (digs ∘ ⇑e) ∘ seq = (fun _ : ℕ => (0 : Digits)) := funext he
    rw [heq] at hh
    exact tendsto_nhds_unique hh tendsto_const_nhds
  have hlev : lev (e limPoint) = OnePoint.infty := lev_pres e limPoint
  have hfix : e limPoint = limPoint := Subtype.ext (Prod.ext (Prod.ext hlev hlim) (inf_pcs _ hlev))
  exact hfree (prElt 1) pr_ne limPoint hfix

end OMA.Counter187968

open OMA.Counter187968

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_187968.main) := by
  intro h
  exact no_prufer (h X finite_actions)
