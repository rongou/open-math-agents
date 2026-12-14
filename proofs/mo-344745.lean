import OMAStatements.S_mo_344745
import Mathlib.Geometry.Manifold.Instances.Sphere
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff

/- Crux. Let I be the real unit interval, and let i, j, k be the three
imaginary quaternion units. For every continuous map H : I × I → ℍ × ℍ
such that for every s,t the two components of H(s,t) are purely imaginary,
have norm one, and anticommute, if H(s,0) = H(s,1) for every s and
H(0,t) = (cos(2πt)i + sin(2πt)j, -sin(2πt)i + cos(2πt)j) for every t,
then there exists t ∈ I for which H(1,t) ≠ H(1,0). -/

open Set Topology Filter MeasureTheory
open scoped ContDiff Manifold Quaternion ENNReal InnerProductSpace NNReal

namespace OMA.S_mo_344745.Counterexample

noncomputable section

private abbrev Interval := Set.Icc (0 : ℝ) 1

private theorem endpoints_of_lifted_contraction {E X : Type*}
    [TopologicalSpace E] [TopologicalSpace X] {p : E → X}
    (hp : IsCoveringMap p) (H : C(Interval × Interval, X)) (l : C(Interval, E))
    (h₀ : ∀ t, H (0, t) = p (l t)) (hloop : ∀ s, H (s, 0) = H (s, 1))
    (h₁ : ∀ t, H (1, t) = H (1, 0)) : l 0 = l 1 := by
  let L := hp.liftHomotopy H l h₀
  have hL (x : Interval × Interval) : p (L x) = H x :=
    congrFun (hp.liftHomotopy_lifts H l h₀) x
  have he : L (1, 0) = L (1, 1) :=
    hp.const_of_comp
      (L.continuous.comp (continuous_const.prodMk continuous_id))
      (fun t t' => (hL (1,t)).trans ((h₁ t).trans ((h₁ t').symm.trans (hL (1,t')).symm))) 0 1
  have h (s : Interval) : L (s, 0) = L (s, 1) := by
    apply congrFun (hp.eq_of_comp_eq
      (L.continuous.comp (continuous_id.prodMk continuous_const))
      (L.continuous.comp (continuous_id.prodMk continuous_const)) ?_ 1 he) s
    funext u
    exact (hL (u,0)).trans ((hloop u).trans (hL (u,1)).symm)
  simpa only [L, hp.liftHomotopy_zero] using h 0

private def qi : ℍ[ℝ] := ⟨0, 1, 0, 0⟩
private def qj : ℍ[ℝ] := ⟨0, 0, 1, 0⟩
private def qk : ℍ[ℝ] := ⟨0, 0, 0, 1⟩

private abbrev Q := ↥({q : ℍ[ℝ] | ‖q‖ = 1} : Set ℍ[ℝ])

private def negQ (q : Q) : Q := ⟨-q.val, by change ‖-q.val‖ = 1; rw [norm_neg]; exact q.property⟩

private theorem continuous_negQ : Continuous negQ :=
  continuous_subtype_val.neg.subtype_mk _

private theorem negQ_negQ (q : Q) : negQ (negQ q) = q :=
  Subtype.ext (neg_neg _)

private theorem negQ_ne (q : Q) : negQ q ≠ q := by
  intro h
  have he : -q.val = q.val := congrArg Subtype.val h
  have hz : q.val = 0 := by
    apply (smul_eq_zero.mp (show (2 : ℝ) • q.val = 0 by calc
      (2 : ℝ) • q.val = q.val + q.val := two_smul ℝ _
      _ = -q.val + q.val := congrArg (· + q.val) he.symm
      _ = 0 := neg_add_cancel _)).resolve_left
    norm_num
  simpa [hz] using q.property

private def spin (q : Q) : ℍ[ℝ] × ℍ[ℝ] :=
  (q.val * qi * star q.val, q.val * qj * star q.val)

private theorem continuous_spin : Continuous spin := by
  unfold spin
  fun_prop

private theorem spin_neg (q : Q) : spin (negQ q) = spin q := by
  simp [spin, negQ]

private theorem unit_star_left (q : Q) : star q.val * q.val = 1 := by
  rw [Quaternion.star_mul_self, Quaternion.normSq_eq_norm_mul_self, q.property, mul_one]
  exact Quaternion.coe_one

private theorem unit_star_right (q : Q) : q.val * star q.val = 1 := by
  rw [Quaternion.self_mul_star, Quaternion.normSq_eq_norm_mul_self, q.property, mul_one]
  exact Quaternion.coe_one

private theorem spin_fiber (q r : Q) : spin q = spin r ↔ q = r ∨ q = negQ r := by
  constructor
  · intro h
    let u := star r.val * q.val
    have hcomm (a : ℍ[ℝ]) (ha : q.val * a * star q.val = r.val * a * star r.val) :
        u * a = a * u := by
      have hh := congrArg (fun v => star r.val * (v * q.val)) ha
      simpa only [u, mul_assoc, unit_star_left, one_mul, mul_one, ← mul_assoc (star r.val) r.val,
        unit_star_left r] using hh
    have hi := hcomm qi (congrArg Prod.fst h)
    have hj := hcomm qj (congrArg Prod.snd h)
    have huI : u.imI = 0 := by
      have hh := congrArg (fun v : ℍ[ℝ] => v.imK) hj
      simp only [Quaternion.imK_mul] at hh
      norm_num [qj] at hh
      linarith
    have huJ : u.imJ = 0 := by
      have hh := congrArg (fun v : ℍ[ℝ] => v.imK) hi
      simp only [Quaternion.imK_mul] at hh
      norm_num [qi] at hh
      linarith
    have huK : u.imK = 0 := by
      have hh := congrArg (fun v : ℍ[ℝ] => v.imJ) hi
      simp only [Quaternion.imJ_mul] at hh
      norm_num [qi] at hh
      linarith
    have hu : u = (u.re : ℍ[ℝ]) := by ext <;> simp [huI, huJ, huK]
    have hn : ‖u‖ = 1 := by
      change ‖star r.val * q.val‖ = 1
      rw [norm_mul, norm_star, show ‖q.val‖ = 1 from q.property,
        show ‖r.val‖ = 1 from r.property, mul_one]
    rw [hu, Quaternion.norm_coe, Real.norm_eq_abs, abs_eq (by norm_num : (0 : ℝ) ≤ 1)] at hn
    have hq : r.val * u = q.val := by simp [u, ← mul_assoc, unit_star_right]
    rcases hn with h₁ | h₁
    · left
      apply Subtype.ext
      rw [hu, h₁, Quaternion.coe_one, mul_one] at hq
      exact hq.symm
    · right
      apply Subtype.ext
      rw [hu, h₁, Quaternion.coe_neg, Quaternion.coe_one, mul_neg, mul_one] at hq
      exact hq.symm
  · rintro (rfl | rfl)
    · rfl
    · exact spin_neg r

private abbrev SpinRange := Set.range spin

private def spinCover : Q → SpinRange := fun q => ⟨spin q, mem_range_self q⟩

private theorem spinCover_covering : IsCoveringMap spinCover := by
  haveI : CompactSpace Q := isCompact_iff_compactSpace.mp (by
    have heq : Metric.sphere (0 : ℍ[ℝ]) 1 = {q : ℍ[ℝ] | ‖q‖ = 1} := by
      ext q
      simp [dist_eq_norm]
    exact heq ▸ isCompact_sphere (0 : ℍ[ℝ]) 1)
  have hc : Continuous spinCover := continuous_spin.subtype_mk _
  have hs : Function.Surjective spinCover := by
    rintro ⟨_, q, rfl⟩
    exact ⟨q, rfl⟩
  have hq := hc.isClosedMap.isQuotientMap hc hs
  have he (u v : Q) : spinCover u = spinCover v ↔ u = v ∨ u = negQ v :=
    Subtype.ext_iff.trans (spin_fiber u v)
  have hop : IsOpenMap spinCover := by
    intro V hV
    apply hq.isOpen_preimage.mp
    have hset : spinCover ⁻¹' (spinCover '' V) = V ∪ negQ ⁻¹' V := by
      ext q
      constructor
      · rintro ⟨u, hu, eq⟩
        rcases (he u q).mp eq with rfl | rfl
        · exact Or.inl hu
        · exact Or.inr hu
      · rintro (hqV | hqV)
        · exact mem_image_of_mem _ hqV
        · exact ⟨negQ q, hqV, (he _ _).mpr (Or.inr rfl)⟩
    rw [hset]
    exact hV.union (hV.preimage continuous_negQ)
  apply isLocalHomeomorph_iff_isCoveringMap.mp
  apply isLocalHomeomorph_iff_isOpenEmbedding_restrict.mpr
  intro q
  let V := {u : Q | dist u q < dist (negQ u) q}
  have hV : IsOpen V := isOpen_lt (continuous_id.dist continuous_const)
    (continuous_negQ.dist continuous_const)
  refine ⟨V, hV.mem_nhds ?_, ?_⟩
  · exact (dist_self q).trans_lt (dist_pos.mpr (negQ_ne q))
  · apply IsOpenEmbedding.of_continuous_injective_isOpenMap
    · exact hc.comp continuous_subtype_val
    · intro a b hab
      rcases (he a.val b.val).mp hab with eq | eq
      · exact Subtype.ext eq
      · have ha : dist a.val q < dist (negQ a.val) q := a.property
        have hb : dist b.val q < dist (negQ b.val) q := b.property
        rw [eq, negQ_negQ] at ha
        exact (lt_asymm ha hb).elim
    · exact hop.comp (hV.isOpenMap_subtype_val)

private def frameSet : Set (ℍ[ℝ] × ℍ[ℝ]) :=
  {ab | ab.1.re = 0 ∧ ab.2.re = 0 ∧ ‖ab.1‖ = 1 ∧ ‖ab.2‖ = 1 ∧
    ab.1 * ab.2 = -(ab.2 * ab.1)}

private theorem pure_unit_sq {a : ℍ[ℝ]} (hp : a.re = 0) (hn : ‖a‖ = 1) :
    a * a = -1 := by
  have hs := Quaternion.self_mul_star a
  rw [Quaternion.star_eq_neg.mpr hp, mul_neg, Quaternion.normSq_eq_norm_mul_self, hn, mul_one,
    Quaternion.coe_one] at hs
  exact neg_eq_iff_eq_neg.mp hs

private theorem qi_sq : qi * qi = -1 := by
  apply Quaternion.ext <;>
    simp only [Quaternion.re_mul, Quaternion.imI_mul, Quaternion.imJ_mul, Quaternion.imK_mul] <;>
    norm_num [qi]

private theorem qj_sq : qj * qj = -1 := by
  apply Quaternion.ext <;>
    simp only [Quaternion.re_mul, Quaternion.imI_mul, Quaternion.imJ_mul, Quaternion.imK_mul] <;>
    norm_num [qj]

private theorem qi_qj_anticommute : qi * qj = -(qj * qi) := by
  apply Quaternion.ext <;>
    simp only [Quaternion.re_mul, Quaternion.imI_mul, Quaternion.imJ_mul, Quaternion.imK_mul,
      Quaternion.re_neg, Quaternion.imI_neg, Quaternion.imJ_neg, Quaternion.imK_neg] <;>
    norm_num [qi, qj]

private theorem qi_unit : ‖qi‖ = 1 := by
  have h : ‖qi‖ * ‖qi‖ = 1 := by
    rw [← Quaternion.normSq_eq_norm_mul_self, Quaternion.normSq_def']
    norm_num [qi]
  nlinarith [norm_nonneg qi]

private theorem qj_unit : ‖qj‖ = 1 := by
  have h : ‖qj‖ * ‖qj‖ = 1 := by
    rw [← Quaternion.normSq_eq_norm_mul_self, Quaternion.normSq_def']
    norm_num [qj]
  nlinarith [norm_nonneg qj]

private def normalizeQ (q : ℍ[ℝ]) (hq : q ≠ 0) : Q :=
  ⟨‖q‖⁻¹ • q, by
    change ‖‖q‖⁻¹ • q‖ = 1
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr (norm_nonneg q)),
      inv_mul_cancel₀ (norm_ne_zero_iff.mpr hq)]⟩

private theorem normalizeQ_mul {q a b : ℍ[ℝ]} (hq : q ≠ 0) (h : q * a = b * q) :
    (normalizeQ q hq).val * a = b * (normalizeQ q hq).val := by
  simpa only [normalizeQ, Algebra.smul_mul_assoc, Algebra.mul_smul_comm] using
    congrArg (‖q‖⁻¹ • ·) h

private theorem one_sub_mul_intertwines {a b : ℍ[ℝ]} (ha : a * a = -1) (hb : b * b = -1) :
    (1 - b * a) * a = b * (1 - b * a) := by
  rw [sub_mul, mul_sub, one_mul, mul_one, mul_assoc b a, ← mul_assoc b b, ha, hb,
    mul_neg, mul_one, neg_mul, one_mul, sub_neg_eq_add, sub_neg_eq_add, add_comm]

private theorem one_sub_mul_ne_zero {a b : ℍ[ℝ]} (ha : a * a = -1) (h : b ≠ -a) :
    1 - b * a ≠ 0 := by
  intro he
  have hh := congrArg (· * a) he
  rw [sub_mul, one_mul, mul_assoc b a, ha, mul_neg, mul_one, sub_neg_eq_add, zero_mul] at hh
  exact h (eq_neg_of_add_eq_zero_right hh)

private theorem frameSet_subset_range : frameSet ⊆ range spin := by
  rintro ⟨a, b⟩ ⟨ha, hb, hna, hnb, hab⟩
  have asq := pure_unit_sq ha hna
  have bsq := pure_unit_sq hb hnb
  have htrans : ∃ q : Q, q.val * qi = a * q.val := by
    by_cases h : a = -qi
    · subst a
      exact ⟨⟨qj, qj_unit⟩, by rw [neg_mul, qi_qj_anticommute, neg_neg]⟩
    · exact ⟨normalizeQ _ (one_sub_mul_ne_zero qi_sq h),
        normalizeQ_mul _ (one_sub_mul_intertwines qi_sq asq)⟩
  obtain ⟨q, hq⟩ := htrans
  have hq' : qi * star q.val = star q.val * a := by
    have h₁ := congrArg (fun v => star q.val * (v * star q.val)) hq
    calc
      qi * star q.val = star q.val * ((q.val * qi) * star q.val) := by
        rw [← mul_assoc (star q.val), ← mul_assoc (star q.val), unit_star_left, one_mul]
      _ = star q.val * ((a * q.val) * star q.val) := h₁
      _ = star q.val * a := by rw [mul_assoc a, unit_star_right, mul_one]
  let c := star q.val * b * q.val
  have hqc : q.val * c = b * q.val := by
    change q.val * (star q.val * b * q.val) = b * q.val
    rw [← mul_assoc, ← mul_assoc, unit_star_right, one_mul]
  have hcsq : c * c = -1 := by
    calc
      c * c = star q.val * (b * (q.val * star q.val) * b) * q.val := by
        dsimp [c]
        noncomm_ring
      _ = -1 := by rw [unit_star_right, mul_one, bsq, mul_neg, mul_one, neg_mul,
        unit_star_left]
  have hci : qi * c = -(c * qi) := by
    calc
      qi * c = (qi * star q.val) * b * q.val := by simp only [c, mul_assoc]
      _ = star q.val * (a * b) * q.val := by rw [hq', mul_assoc (star q.val) a]
      _ = -(star q.val * b * (a * q.val)) := by rw [hab, mul_neg, neg_mul]; simp only [mul_assoc]
      _ = -(c * qi) := by rw [← hq, ← mul_assoc]
  have htrans' : ∃ u : Q, u.val * qi = qi * u.val ∧ u.val * qj = c * u.val := by
    by_cases h : c = -qj
    · exact ⟨⟨qi, qi_unit⟩, rfl, qi_qj_anticommute.trans (by rw [h, neg_mul])⟩
    · refine ⟨normalizeQ _ (one_sub_mul_ne_zero qj_sq h), normalizeQ_mul _ ?_,
        normalizeQ_mul _ (one_sub_mul_intertwines qj_sq hcsq)⟩
      rw [sub_mul, mul_sub, one_mul, mul_one, ← mul_assoc qi, hci, neg_mul,
        mul_assoc c qi, qi_qj_anticommute, mul_neg, neg_neg, mul_assoc c qj]
  obtain ⟨u, hui, huj⟩ := htrans'
  let v : Q := ⟨q.val * u.val, by
    change ‖q.val * u.val‖ = 1
    rw [norm_mul, show ‖q.val‖ = 1 from q.property,
      show ‖u.val‖ = 1 from u.property, mul_one]⟩
  refine ⟨v, Prod.ext ?_ ?_⟩
  · change v.val * qi * star v.val = a
    have hv : v.val * qi = a * v.val := by
      change (q.val * u.val) * qi = a * (q.val * u.val)
      rw [mul_assoc q.val, hui, ← mul_assoc, hq, mul_assoc]
    rw [hv, mul_assoc, unit_star_right, mul_one]
  · change v.val * qj * star v.val = b
    have hv : v.val * qj = b * v.val := by
      change (q.val * u.val) * qj = b * (q.val * u.val)
      rw [mul_assoc q.val, huj, ← mul_assoc, hqc, mul_assoc]
    rw [hv, mul_assoc, unit_star_right, mul_one]

private def halfQuaternion (t : Interval) : ℍ[ℝ] :=
  (Real.cos (Real.pi * t.val) : ℍ[ℝ]) + Real.sin (Real.pi * t.val) • qk

private def halfTurn (t : Interval) : Q :=
  ⟨halfQuaternion t, by
    change ‖halfQuaternion t‖ = 1
    have h := Real.sin_sq_add_cos_sq (Real.pi * t.val)
    have hs : ‖halfQuaternion t‖ * ‖halfQuaternion t‖ = (1 : ℝ) * 1 := by
      rw [← Quaternion.normSq_eq_norm_mul_self, Quaternion.normSq_def']
      simp only [halfQuaternion, Quaternion.re_add, Quaternion.imI_add, Quaternion.imJ_add,
        Quaternion.imK_add, Quaternion.re_smul, Quaternion.imI_smul, Quaternion.imJ_smul,
        Quaternion.imK_smul, Quaternion.re_coe, Quaternion.imI_coe, Quaternion.imJ_coe,
        Quaternion.imK_coe]
      simpa [qk, add_comm] using h
    nlinarith [norm_nonneg (halfQuaternion t)]⟩

private theorem continuous_halfTurn : Continuous halfTurn := by
  apply Continuous.subtype_mk
  exact (Quaternion.continuous_coe.comp (Real.continuous_cos.comp
      (continuous_const.mul continuous_subtype_val))).add
    ((Real.continuous_sin.comp (continuous_const.mul continuous_subtype_val)).smul continuous_const)

private theorem spin_halfTurn (t : Interval) :
    spin (halfTurn t) =
      ((Real.cos (2 * Real.pi * t.val)) • qi + (Real.sin (2 * Real.pi * t.val)) • qj,
       (-Real.sin (2 * Real.pi * t.val)) • qi + (Real.cos (2 * Real.pi * t.val)) • qj) := by
  rw [mul_assoc, Real.cos_two_mul, Real.sin_two_mul]
  apply Prod.ext <;> apply Quaternion.ext <;>
    simp only [spin, halfTurn, halfQuaternion, Prod.fst, Prod.snd, Quaternion.re_mul,
      Quaternion.imI_mul, Quaternion.imJ_mul, Quaternion.imK_mul, Quaternion.re_add,
      Quaternion.imI_add, Quaternion.imJ_add, Quaternion.imK_add, Quaternion.re_star,
      Quaternion.imI_star, Quaternion.imJ_star, Quaternion.imK_star, Quaternion.re_smul,
      Quaternion.imI_smul, Quaternion.imJ_smul, Quaternion.imK_smul, Quaternion.re_coe,
      Quaternion.imI_coe, Quaternion.imJ_coe, Quaternion.imK_coe] <;>
    norm_num [qi, qj, qk] <;>
    nlinarith [Real.sin_sq_add_cos_sq (Real.pi * t.val)]

private theorem spin_loop_obstruction
    (H : C(Interval × Interval, ℍ[ℝ] × ℍ[ℝ]))
    (hH : ∀ st, H st ∈ frameSet)
    (h₀ : ∀ t, H (0, t) = spin (halfTurn t))
    (hloop : ∀ s, H (s, 0) = H (s, 1)) :
    ∃ t, H (1, t) ≠ H (1, 0) := by
  by_contra! h₁
  let F : C(Interval × Interval, SpinRange) :=
    ⟨fun st => ⟨H st, frameSet_subset_range (hH st)⟩, H.continuous.subtype_mk _⟩
  let l : C(Interval, Q) := ⟨halfTurn, continuous_halfTurn⟩
  have he := endpoints_of_lifted_contraction spinCover_covering F l
    (fun t => Subtype.ext (h₀ t)) (fun s => Subtype.ext (hloop s))
    (fun t => Subtype.ext (h₁ t))
  have hre := congrArg (fun q : Q => q.val.re) he
  change (halfQuaternion 0).re = (halfQuaternion 1).re at hre
  simp only [halfQuaternion, Quaternion.re_add, Quaternion.re_coe, Quaternion.re_smul] at hre
  norm_num [qk, Real.cos_pi] at hre

private def partialCoord (i : Fin 2) (f : Plane → Space) (z : Plane) : Space :=
  fderiv ℝ f z (PiLp.single 2 i 1)

private theorem contDiffOn_partialCoord {U : Set Plane} (hU : IsOpen U) {f : Plane → Space}
    (hf : ContDiffOn ℝ ∞ f U) (i : Fin 2) : ContDiffOn ℝ ∞ (partialCoord i f) U :=
  ((contDiffOn_infty_iff_fderiv_of_isOpen hU).mp hf).2.clm_apply contDiffOn_const

private theorem integrable_smul_supported {U : Set Plane} (hU : IsOpen U)
    {φ : Plane → ℝ} {f : Plane → Space} (hφ : Continuous φ) (hc : HasCompactSupport φ)
    (hs : tsupport φ ⊆ U) (hf : ContinuousOn f U) :
    Integrable (fun z => φ z • f z) := by
  have ht : tsupport (fun z => φ z • f z) ⊆ tsupport φ := tsupport_smul_subset_left φ f
  apply Continuous.integrable_of_hasCompactSupport
  · apply continuous_of_tsupport
    intro z hz
    exact hφ.continuousAt.smul ((hf z (hs (ht hz))).continuousAt (hU.mem_nhds (hs (ht hz))))
  · exact hc.of_isClosed_subset (isClosed_tsupport _) ht

private theorem weakPartial_classical {U : Set Plane} (hU : IsOpen U) {f : Plane → Space}
    (hf : ContDiffOn ℝ ∞ f U) (i : Fin 2) : HasWeakPartial U i f (partialCoord i f) := by
  intro φ hφ hc hs
  let v : Plane := PiLp.single 2 i 1
  let dφ : Plane → ℝ := fun z => fderiv ℝ φ z v
  have hs' : tsupport dφ ⊆ U := (tsupport_fderiv_apply_subset ℝ v).trans hs
  have hdf := (contDiffOn_partialCoord hU hf i).continuousOn
  have hdφ : Continuous dφ :=
    (hφ.continuous_fderiv (by simp)).clm_apply continuous_const
  have h1 := integrable_smul_supported hU hdφ (hc.fderiv_apply ℝ v) hs' hf.continuousOn
  have h2 := integrable_smul_supported hU hφ.continuous hc hs hdf
  have h3 := integrable_smul_supported hU hφ.continuous hc hs hf.continuousOn
  have hibp := integral_smul_fderiv_eq_neg_fderiv_smul_of_integrable h1 h2 h3
    (fun z _ => hφ.differentiable (by simp) z)
    (fun z hz => (hf.differentiableOn (by simp) z (hs hz)).differentiableAt
      (hU.mem_nhds (hs hz)))
  have hex (ψ : Plane → ℝ) (hψ : tsupport ψ ⊆ U) (k : Plane → Space) :
      (∫ z in U, ψ z • k z) = ∫ z, ψ z • k z := by
    apply setIntegral_eq_integral_of_forall_compl_eq_zero
    intro z hz
    rw [image_eq_zero_of_notMem_tsupport (fun h => hz (hψ h)), zero_smul]
  change (∫ z in U, dφ z • f z) = -(∫ z in U, φ z • partialCoord i f z)
  rw [hex dφ hs', hex φ hs]
  change (∫ z, φ z • partialCoord i f z) = -(∫ z, dφ z • f z) at hibp
  rw [hibp, neg_neg]

private theorem weakPartial_unique {U : Set Plane} (hU : IsOpen U)
    {f g k : Plane → Space} {i : Fin 2} (hg : HasWeakPartial U i f g)
    (hk : HasWeakPartial U i f k) (hgL : LocallyIntegrableOn g U)
    (hkL : LocallyIntegrableOn k U) : g =ᵐ[volume.restrict U] k := by
  have h := hU.ae_eq_zero_of_integral_contDiff_smul_eq_zero (hgL.sub hkL)
    (fun φ hφ hc hs => by
      have hint (u : Plane → Space) (hu : LocallyIntegrableOn u U) :
          Integrable (fun z => φ z • u z) (volume.restrict U) := by
        have hk := (hu.integrableOn_compact_subset hs hc).continuousOn_smul
          hφ.continuous.continuousOn hc
        apply Integrable.mono_measure _ Measure.restrict_le_self
        apply IntegrableOn.integrable_of_forall_notMem_eq_zero hk
        intro z hz
        rw [image_eq_zero_of_notMem_tsupport hz, zero_smul]
      have hEq : (∫ z in U, φ z • g z) = ∫ z in U, φ z • k z := by
        exact neg_injective ((hg φ hφ hc hs).symm.trans (hk φ hφ hc hs))
      change (∫ z, φ z • (g z - k z)) = 0
      rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s := U)
        (fun z hz => by rw [image_eq_zero_of_notMem_tsupport (fun ht => hz (hs ht)), zero_smul])]
      simp_rw [smul_sub]
      rw [integral_sub (hint g hgL) (hint k hkL), hEq, sub_self])
  exact ((ae_restrict_iff' hU.measurableSet).mpr h).mono fun z hz => sub_eq_zero.mp hz

private theorem weakPartial_congr_left {U : Set Plane} {f f' g : Plane → Space} {i : Fin 2}
    (he : f =ᵐ[volume.restrict U] f') (h : HasWeakPartial U i f g) : HasWeakPartial U i f' g := by
  intro φ hφ hc hs
  have he' : (fun z => fderiv ℝ φ z (PiLp.single 2 i 1) • f z) =ᵐ[volume.restrict U]
      (fun z => fderiv ℝ φ z (PiLp.single 2 i 1) • f' z) :=
    he.mono fun _ hz => congrArg (_ • ·) hz
  exact (integral_congr_ae he').symm.trans (h φ hφ hc hs)

private theorem classical_of_W22 {U : Set Plane} (hU : IsOpen U) {f : Plane → Space}
    (hf : ContDiffOn ℝ ∞ f U) (d : W22Data U f) :
    (∀ i, d.first i =ᵐ[volume.restrict U] partialCoord i f) ∧
    (∀ i j, d.second i j =ᵐ[volume.restrict U] partialCoord j (partialCoord i f)) := by
  have hl {u : Plane → Space} (hu : MemLp u 2 (volume.restrict U)) :
      LocallyIntegrableOn u U :=
    locallyIntegrableOn_of_locallyIntegrable_restrict
      (hu.locallyIntegrable (by norm_num))
  have hcls (u v : Plane → Space) (i : Fin 2) (hu : ContDiffOn ℝ ∞ u U)
      (hw : HasWeakPartial U i u v) (hv : MemLp v 2 (volume.restrict U)) :
      v =ᵐ[volume.restrict U] partialCoord i u :=
    weakPartial_unique hU hw (weakPartial_classical hU hu i) (hl hv)
      ((contDiffOn_partialCoord hU hu i).continuousOn.locallyIntegrableOn hU.measurableSet)
  have he (i : Fin 2) := hcls f (d.first i) i hf (d.weakFirst i) (d.firstLp i)
  refine ⟨he, fun i j => ?_⟩
  exact hcls _ _ j (contDiffOn_partialCoord hU hf i)
    (weakPartial_congr_left (he i) (d.weakSecond i j)) (d.secondLp i j)

private theorem interval_enorm_le_trace {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {u : ℝ → E} {A : ℝ → ℝ≥0∞}
    (hu : ContDiffOn ℝ 1 u (Icc 0 1)) (hA : Measurable A)
    (h₁ : ∀ t ∈ Icc (0 : ℝ) 1, ‖u t‖ₑ ≤ A t)
    (h₂ : ∀ t ∈ Icc (0 : ℝ) 1, ‖deriv u t‖ₑ ≤ A t)
    {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    ‖u t‖ₑ ≤ 2 * ∫⁻ s in Icc (0 : ℝ) 1, A s := by
  let J := ∫⁻ s in Icc (0 : ℝ) 1, A s
  have hder {a b : ℝ} (ha : a ∈ Icc (0 : ℝ) 1) (hb : b ∈ Icc (0 : ℝ) 1) (hab : a ≤ b) :
      ‖u b - u a‖ₑ ≤ J := by
    have hab' : Icc a b ⊆ Icc (0 : ℝ) 1 := Icc_subset_Icc ha.1 hb.2
    calc
      _ ≤ ∫⁻ x in Icc a b, ‖deriv u x‖ₑ :=
        enorm_sub_le_lintegral_deriv_of_contDiffOn_Icc (hu.mono hab') hab
      _ ≤ ∫⁻ x in Icc a b, A x := setLIntegral_mono hA
        (fun x hx => h₂ x (hab' hx))
      _ ≤ J := lintegral_mono' (Measure.restrict_mono hab' le_rfl) le_rfl
  have hall (s : ℝ) (hs : s ∈ Icc (0 : ℝ) 1) : ‖u t‖ₑ ≤ A s + J := by
    have hdist : ‖u t - u s‖ₑ ≤ J := by
      rcases le_total s t with h | h
      · exact hder hs ht h
      · rw [← enorm_neg, neg_sub]
        exact hder ht hs h
    calc
      ‖u t‖ₑ = ‖(u t - u s) + u s‖ₑ := by rw [sub_add_cancel]
      _ ≤ ‖u t - u s‖ₑ + ‖u s‖ₑ := enorm_add_le _ _
      _ ≤ A s + J := by rw [add_comm]; exact add_le_add (h₁ s hs) hdist
  have he (v : ℝ≥0∞) : (∫⁻ _ in Icc (0 : ℝ) 1, v) = v := by
    rw [lintegral_const, Measure.restrict_apply_univ, Real.volume_Icc]
    simp
  calc
    _ = ∫⁻ _ in Icc (0 : ℝ) 1, ‖u t‖ₑ := (he _).symm
    _ ≤ ∫⁻ s in Icc (0 : ℝ) 1, A s + J := setLIntegral_mono (hA.add measurable_const) hall
    _ = 2 * J := by rw [lintegral_add_right _ measurable_const, he, two_mul]

private theorem translate_trace_bound {B : Set Plane} (hB : MeasurableSet B)
    {γ : ℝ → Plane} (hγ : Continuous γ) {A : Plane → ℝ≥0∞} (hA : Measurable A)
    {δ : ℝ≥0∞} (hsmall : (∫⁻ x, A x) < δ * volume B) :
    ∃ c ∈ B, (∫⁻ t in Icc (0 : ℝ) 1, A (c + γ t)) < δ := by
  let μ := volume.restrict B
  let ν := volume.restrict (Icc (0 : ℝ) 1)
  have hm : Measurable (fun x : Plane × ℝ => A (x.1 + γ x.2)) :=
    hA.comp ((continuous_fst.add (hγ.comp continuous_snd)).measurable)
  have hvol : ν univ = 1 := by
    simp [ν, Real.volume_Icc]
  have haverage : (∫⁻ c, ∫⁻ t, A (c + γ t) ∂ν ∂μ) ≤ ∫⁻ x, A x := by
    rw [lintegral_lintegral_swap hm.aemeasurable]
    calc
      _ ≤ ∫⁻ t, (∫⁻ x, A x) ∂ν := lintegral_mono (fun t => by
        calc
          _ ≤ ∫⁻ c, A (c + γ t) := lintegral_mono' Measure.restrict_le_self le_rfl
          _ = ∫⁻ x, A x := lintegral_add_right_eq_self A (γ t))
      _ = _ := by rw [lintegral_const, hvol, mul_one]
  by_contra! h
  have hlow : δ * volume B ≤ ∫⁻ c, ∫⁻ t, A (c + γ t) ∂ν ∂μ := by
    rw [← Measure.restrict_apply_univ B, ← lintegral_const]
    exact setLIntegral_mono hm.lintegral_prod_right h
  exact (not_lt_of_ge (hlow.trans haverage)) hsmall


private theorem plane_decompose (z : Plane) :
    z = z 0 • PiLp.single 2 0 1 + z 1 • PiLp.single 2 1 1 := by
  ext i
  fin_cases i <;> simp

private theorem enorm_clm_apply_le_columns (L : Plane →L[ℝ] Space) (z : Plane) :
    ‖L z‖ₑ ≤ ‖z‖ₑ * (‖L (PiLp.single 2 0 1)‖ₑ + ‖L (PiLp.single 2 1 1)‖ₑ) := by
  have h0 : ‖z 0‖ₑ ≤ ‖z‖ₑ := by
    exact ENNReal.coe_le_coe.mpr (by exact_mod_cast (PiLp.norm_apply_le z 0))
  have h1 : ‖z 1‖ₑ ≤ ‖z‖ₑ := by
    exact ENNReal.coe_le_coe.mpr (by exact_mod_cast (PiLp.norm_apply_le z 1))
  conv_lhs => rw [plane_decompose z]
  rw [map_add, map_smul, map_smul, mul_add]
  exact (enorm_add_le _ _).trans (by
    rw [enorm_smul, enorm_smul]
    gcongr)

private theorem L2_to_lintegral_enorm {V : Set Plane} [IsFiniteMeasure (volume.restrict V)]
    {u : ℕ → Plane → Space} (hU : ∀ n, AEStronglyMeasurable (u n) (volume.restrict V))
    (h : Tendsto (fun n => eLpNorm (u n) 2 (volume.restrict V)) atTop (𝓝 0)) :
    Tendsto (fun n => ∫⁻ x in V, ‖u n x‖ₑ) atTop (𝓝 0) := by
  let C := (volume.restrict V) univ ^ (1 / (1 : ℝ≥0∞).toReal - 1 / (2 : ℝ≥0∞).toReal)
  have hC : C ≠ ⊤ := by
    apply ENNReal.rpow_ne_top_of_nonneg
    · norm_num
    · exact measure_ne_top _ _
  have hlim := ENNReal.Tendsto.mul_const (b := C) h (Or.inr hC)
  rw [zero_mul] at hlim
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hlim (fun _ => bot_le)
  intro n
  change (∫⁻ x in V, ‖u n x‖ₑ) ≤ eLpNorm (u n) 2 (volume.restrict V) * C
  rw [← eLpNorm_one_eq_lintegral_enorm]
  exact eLpNorm_le_eLpNorm_mul_rpow_measure_univ (by norm_num) (hU n)

private theorem shifted_trace_of_L2 {V B : Set Plane} (hV : IsOpen V) (hB : MeasurableSet B)
    (hBpos : 0 < volume B) [IsFiniteMeasure (volume.restrict V)]
    {γ : ℝ → Plane} (hγ : ContDiff ℝ 1 γ) {K : ℝ≥0}
    (hspeed : ∀ t ∈ Icc (0 : ℝ) 1, ‖deriv γ t‖ₑ ≤ K)
    (hinside : ∀ c ∈ B, ∀ t ∈ Icc (0 : ℝ) 1, c + γ t ∈ V)
    {u : ℕ → Fin 2 → Plane → Space} (hu : ∀ n i, ContDiffOn ℝ ∞ (u n i) V)
    (hlp₁ : ∀ i, ConvergesL2 V 0 (fun n => u n i))
    (hlp₂ : ∀ i j, ConvergesL2 V 0 (fun n => partialCoord j (u n i)))
    {ε : ℝ≥0} (hε : 0 < ε) :
    ∃ n c, c ∈ B ∧ ∀ i t, t ∈ Icc (0 : ℝ) 1 → ‖u n i (c + γ t)‖ₑ < ε := by
  classical
  let Φ (n : ℕ) (x : Plane) : ℝ≥0∞ :=
    ∑ i : Fin 2, (‖u n i x‖ₑ +
      (K : ℝ≥0∞) * (‖partialCoord 0 (u n i) x‖ₑ + ‖partialCoord 1 (u n i) x‖ₑ))
  let A (n : ℕ) := V.indicator (Φ n)
  have h1 (n : ℕ) (i : Fin 2) := (hu n i).continuousOn
  have h2 (n : ℕ) (i j : Fin 2) := (contDiffOn_partialCoord hV (hu n i) j).continuousOn
  have hm (n : ℕ) : Measurable (A n) := by
    change Measurable (V.piecewise (Φ n) 0)
    apply ContinuousOn.measurable_piecewise _ continuousOn_const hV.measurableSet
    apply continuousOn_finset_sum
    intro i hi
    exact (h1 n i).enorm.add ((ENNReal.continuous_const_mul ENNReal.coe_ne_top).comp_continuousOn
      ((h2 n i 0).enorm.add (h2 n i 1).enorm))
  have hL1 (i : Fin 2) : Tendsto (fun n => ∫⁻ x in V, ‖u n i x‖ₑ) atTop (𝓝 0) :=
    L2_to_lintegral_enorm (fun n => (h1 n i).aestronglyMeasurable hV.measurableSet)
      (by simpa [ConvergesL2] using hlp₁ i)
  have hL2 (i j : Fin 2) :
      Tendsto (fun n => ∫⁻ x in V, ‖partialCoord j (u n i) x‖ₑ) atTop (𝓝 0) :=
    L2_to_lintegral_enorm (fun n => (h2 n i j).aestronglyMeasurable hV.measurableSet)
      (by simpa [ConvergesL2] using hlp₂ i j)
  have hlim : Tendsto (fun n => ∫⁻ x, A n x) atTop (𝓝 0) := by
    simp only [A, lintegral_indicator hV.measurableSet, Φ]
    have hparts (n : ℕ) (i : Fin 2) :
        (∫⁻ x in V, ‖u n i x‖ₑ +
          (K : ℝ≥0∞) * (‖partialCoord 0 (u n i) x‖ₑ + ‖partialCoord 1 (u n i) x‖ₑ)) =
        (∫⁻ x in V, ‖u n i x‖ₑ) + (K : ℝ≥0∞) *
          ((∫⁻ x in V, ‖partialCoord 0 (u n i) x‖ₑ) +
           (∫⁻ x in V, ‖partialCoord 1 (u n i) x‖ₑ)) := by
      have ha := ((h1 n i).enorm.aestronglyMeasurable (μ := volume) hV.measurableSet).aemeasurable
      have hb (j : Fin 2) :=
        ((h2 n i j).enorm.aestronglyMeasurable (μ := volume) hV.measurableSet).aemeasurable
      have hb' : AEMeasurable
          (fun x => ‖partialCoord 0 (u n i) x‖ₑ + ‖partialCoord 1 (u n i) x‖ₑ)
          (volume.restrict V) := (hb 0).add (hb 1)
      rw [lintegral_add_left' ha, lintegral_const_mul'' _ hb', lintegral_add_left' (hb 0)]
    have heq (n : ℕ) : _ := calc
      (∫⁻ x in V, Φ n x) = ∑ i : Fin 2, (∫⁻ x in V, ‖u n i x‖ₑ +
          (K : ℝ≥0∞) * (‖partialCoord 0 (u n i) x‖ₑ + ‖partialCoord 1 (u n i) x‖ₑ)) := by
        apply lintegral_finsetSum'
        intro i hi
        exact (((h1 n i).enorm.add ((ENNReal.continuous_const_mul ENNReal.coe_ne_top).comp_continuousOn
          ((h2 n i 0).enorm.add (h2 n i 1).enorm))).aestronglyMeasurable
            hV.measurableSet).aemeasurable
      _ = ∑ i : Fin 2, ((∫⁻ x in V, ‖u n i x‖ₑ) + (K : ℝ≥0∞) *
          ((∫⁻ x in V, ‖partialCoord 0 (u n i) x‖ₑ) +
           (∫⁻ x in V, ‖partialCoord 1 (u n i) x‖ₑ))) := Finset.sum_congr rfl (fun i _ => hparts n i)
    change Tendsto (fun n => ∫⁻ x in V, Φ n x) atTop (𝓝 0)
    simp_rw [heq, Fin.sum_univ_two]
    have hi (i : Fin 2) := (hL1 i).add
      (ENNReal.Tendsto.const_mul (a := (K : ℝ≥0∞)) ((hL2 i 0).add (hL2 i 1))
        (Or.inr ENNReal.coe_ne_top))
    simpa using (hi 0).add (hi 1)
  let δ : ℝ≥0∞ := ↑(ε / 2 : ℝ≥0)
  have hδ : 0 < δ := ENNReal.coe_pos.mpr (div_pos hε (by norm_num))
  obtain ⟨n, hn⟩ := (hlim.eventually (gt_mem_nhds (ENNReal.mul_pos hδ.ne' hBpos.ne'))).exists
  obtain ⟨c, hc, htrace⟩ := translate_trace_bound hB hγ.continuous (hm n) hn
  refine ⟨n, c, hc, fun i t ht => ?_⟩
  let w : ℝ → Space := fun s => u n i (c + γ s)
  have hpath : ContDiff ℝ 1 (fun s => c + γ s) := contDiff_const.add hγ
  have hw : ContDiffOn ℝ 1 w (Icc 0 1) :=
    ((hu n i).of_le (by simp)).comp hpath.contDiffOn (hinside c hc)
  have hA : Measurable (fun s => A n (c + γ s)) := (hm n).comp hpath.continuous.measurable
  have hb (s : ℝ) (hs : s ∈ Icc (0 : ℝ) 1) :
      ‖u n i (c + γ s)‖ₑ +
        (K : ℝ≥0∞) * (‖partialCoord 0 (u n i) (c + γ s)‖ₑ +
          ‖partialCoord 1 (u n i) (c + γ s)‖ₑ) ≤ A n (c + γ s) := by
    change _ ≤ V.indicator (Φ n) (c + γ s)
    rw [indicator_of_mem (hinside c hc s hs)]
    let F (j : Fin 2) : ℝ≥0∞ := ‖u n j (c + γ s)‖ₑ +
      (K : ℝ≥0∞) * (‖partialCoord 0 (u n j) (c + γ s)‖ₑ +
        ‖partialCoord 1 (u n j) (c + γ s)‖ₑ)
    exact Finset.single_le_sum (f := F) (fun _ _ => zero_le) (Finset.mem_univ i)
  have hb₁ (s : ℝ) (hs : s ∈ Icc (0 : ℝ) 1) :
      ‖w s‖ₑ ≤ A n (c + γ s) := le_trans le_self_add (hb s hs)
  have hb₂ (s : ℝ) (hs : s ∈ Icc (0 : ℝ) 1) :
      ‖deriv w s‖ₑ ≤ A n (c + γ s) := by
    have hdu : DifferentiableAt ℝ (u n i) (c + γ s) :=
      ((hu n i).contDiffAt (hV.mem_nhds (hinside c hc s hs))).differentiableAt (by simp)
    change ‖deriv (u n i ∘ fun t => c + γ t) s‖ₑ ≤ _
    rw [fderiv_comp_deriv s hdu (hpath.differentiable (by simp) s), deriv_const_add]
    apply (enorm_clm_apply_le_columns _ _).trans
    refine le_trans ?_ (le_trans le_add_self (hb s hs))
    exact mul_le_mul' (hspeed s hs) le_rfl
  apply (interval_enorm_le_trace (u := w) (A := fun s => A n (c + γ s)) hw hA hb₁ hb₂ ht).trans_lt
  calc
    _ < 2 * δ := ENNReal.mul_lt_mul_right (a := 2) (by norm_num) (by simp) htrace
    _ = _ := by
      change ((2 : ℝ≥0) : ℝ≥0∞) * ↑(ε / 2 : ℝ≥0) = ↑ε
      rw [← ENNReal.coe_mul, mul_comm, div_mul_cancel₀ _ (by norm_num)]

private def partialWithin (T : Set Plane) (i : Fin 2) (f : Plane → Space) (z : Plane) : Space :=
  fderivWithin ℝ f T z (PiLp.single 2 i 1)

private theorem contDiffOn_partialWithin {T : Set Plane} (hT : UniqueDiffOn ℝ T) {f : Plane → Space}
    (hf : ContDiffOn ℝ ∞ f T) (i : Fin 2) : ContDiffOn ℝ ∞ (partialWithin T i f) T :=
  ((contDiffOn_infty_iff_fderivWithin hT).mp hf).2.clm_apply contDiffOn_const

private theorem memLp_of_compact_extension {V K : Set Plane} (hV : IsOpen V) (hVK : V ⊆ K)
    (hK : IsCompact K) {f f' : Plane → Space} (hf : ContinuousOn f K) (he : EqOn f f' V) :
    MemLp f' 2 (volume.restrict V) := by
  haveI : IsFiniteMeasure (volume.restrict V) := ⟨by
    rw [Measure.restrict_apply_univ]
    exact (measure_mono hVK).trans_lt hK.measure_lt_top⟩
  obtain ⟨C, hC⟩ := hK.exists_bound_of_continuousOn hf
  have hmeas := (hf.mono hVK).aestronglyMeasurable (μ := volume) hV.measurableSet
  have hAE : f =ᵐ[volume.restrict V] f' :=
    (ae_restrict_mem hV.measurableSet).mono he
  exact (memLp_congr_ae hAE).mp (MemLp.of_bound (p := 2) hmeas C
    ((ae_restrict_mem hV.measurableSet).mono fun x hx => hC x (hVK hx)))

private def smoothW22Data {V K T : Set Plane} (hV : IsOpen V) (hVK : V ⊆ K)
    (hK : IsCompact K) (hKT : K ⊆ T) (hT : UniqueDiffOn ℝ T)
    {f : Plane → Space} (hf : ContDiffOn ℝ ∞ f T) : W22Data V f := by
  have hVT := hVK.trans hKT
  have hfirst (i : Fin 2) : EqOn (partialWithin T i f) (partialCoord i f) V := by
    intro z hz
    change fderivWithin ℝ f T z _ = fderiv ℝ f z _
    rw [fderivWithin_of_mem_nhds (mem_of_superset (hV.mem_nhds hz) hVT)]
  have hsecond (i j : Fin 2) :
      EqOn (partialWithin T j (partialWithin T i f)) (partialCoord j (partialCoord i f)) V := by
    intro z hz
    change fderivWithin ℝ (partialWithin T i f) T z _ = fderiv ℝ (partialCoord i f) z _
    rw [fderivWithin_of_mem_nhds (mem_of_superset (hV.mem_nhds hz) hVT),
      Filter.EventuallyEq.fderiv_eq (Filter.Eventually.mono (hV.mem_nhds hz) (hfirst i))]
  exact ⟨(partialCoord · f), fun i j => partialCoord j (partialCoord i f),
    memLp_of_compact_extension hV hVK hK (hf.continuousOn.mono hKT) (fun _ _ => rfl),
    fun i => memLp_of_compact_extension hV hVK hK
      ((contDiffOn_partialWithin hT hf i).continuousOn.mono hKT) (hfirst i),
    fun i j => memLp_of_compact_extension hV hVK hK
      ((contDiffOn_partialWithin hT (contDiffOn_partialWithin hT hf i) j).continuousOn.mono hKT)
      (hsecond i j),
    fun i => weakPartial_classical hV (hf.mono hVT) i,
    fun i j => weakPartial_classical hV (contDiffOn_partialCoord hV (hf.mono hVT) i) j⟩

section
variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 2) M]
  [IsManifold (𝓡∂ 2) ∞ M]

private theorem contDiffOn_chart_target {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : M → E} (hf : ContMDiff (𝓡∂ 2) (𝓘(ℝ, E)) ∞ f)
    (x : M) : ContDiffOn ℝ ∞ (f ∘ (surfaceChart x).symm) (surfaceChart x).target := by
  rw [← contMDiffOn_iff_contDiffOn]
  exact hf.comp_contMDiffOn (contMDiffOn_extChartAt_symm x)

private theorem smooth_full_rank_of_chart_rank [CompactSpace M] {f : M → Space}
    (hf : ContMDiff (𝓡∂ 2) (𝓘(ℝ, Space)) ∞ f)
    (hrank : ∀ x : M, ∀ᵐ z ∂volume.restrict (interior (surfaceChart x).target),
      LinearIndependent ℝ (fun i => partialCoord i (f ∘ (surfaceChart x).symm) z)) :
    W22FullRank f := by
  intro x U hU
  let e := surfaceChart x
  let K := e '' closure U
  have hK : IsCompact K :=
    isClosed_closure.isCompact.image_of_continuousOn ((continuousOn_extChartAt x).mono hU.2)
  have hVK : coordinateDomain x U ⊆ K := interior_subset.trans (image_mono subset_closure)
  have hKT : K ⊆ e.target := (image_mono hU.2).trans e.image_source_subset
  have hV : IsOpen (coordinateDomain x U) := isOpen_interior
  refine ⟨smoothW22Data hV hVK hK hKT (uniqueDiffOn_extChartAt_target x)
    (contDiffOn_chart_target hf x), ?_⟩
  exact ae_mono (Measure.restrict_mono
    (interior_mono ((image_mono (subset_closure.trans hU.2)).trans e.image_source_subset)) le_rfl)
    (hrank x)

private theorem converges_classical_partials {f : M → Space} {g : ℕ → M → Space}
    (hf : ContMDiff (𝓡∂ 2) (𝓘(ℝ, Space)) ∞ f)
    (hg : ∀ n, ContMDiff (𝓡∂ 2) (𝓘(ℝ, Space)) ∞ (g n))
    (hconv : ConvergesW22 f g) (x : M) (U : Set M) (hU : IsChartPatch x U) :
    let V := coordinateDomain x U
    let e := (surfaceChart x).symm
    (∀ i, ConvergesL2 V (partialCoord i (f ∘ e)) (fun n => partialCoord i (g n ∘ e))) ∧
    (∀ i j, ConvergesL2 V (partialCoord j (partialCoord i (f ∘ e)))
      (fun n => partialCoord j (partialCoord i (g n ∘ e)))) := by
  let V := coordinateDomain x U
  let e := (surfaceChart x).symm
  have hsub : V ⊆ (surfaceChart x).target :=
    interior_subset.trans ((image_mono (subset_closure.trans hU.2)).trans
      (surfaceChart x).image_source_subset)
  obtain ⟨d, a, _, hc₁, hc₂⟩ := hconv x U hU
  have he := classical_of_W22 isOpen_interior ((contDiffOn_chart_target hf x).mono hsub) d
  have ha (n : ℕ) :=
    classical_of_W22 isOpen_interior ((contDiffOn_chart_target (hg n) x).mono hsub) (a n)
  have transfer {u u' : Plane → Space} {v v' : ℕ → Plane → Space}
      (hu : u =ᵐ[volume.restrict V] u') (hv : ∀ n, v n =ᵐ[volume.restrict V] v' n)
      (hc : ConvergesL2 V u v) : ConvergesL2 V u' v' := by
    unfold ConvergesL2 at hc ⊢
    convert hc using 1
    funext n
    exact (eLpNorm_congr_ae ((hv n).sub hu)).symm
  exact ⟨fun i => transfer (he.1 i) (fun n => (ha n).1 i) (hc₁ i),
    fun i j => transfer (he.2 i j) (fun n => (ha n).2 i j) (hc₂ i j)⟩

end

section
variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 2) M]
  [IsManifold (𝓡∂ 2) ∞ M]

private theorem chart_fderivWithin {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : M → E} (hf : ContMDiff (𝓡∂ 2) (𝓘(ℝ, E)) ∞ f)
    (x : M) {z : Plane} (hz : z ∈ (surfaceChart x).target) :
    fderivWithin ℝ (f ∘ (surfaceChart x).symm) (surfaceChart x).target z =
      (mfderiv (𝓡∂ 2) (𝓘(ℝ, E)) f ((surfaceChart x).symm z)) ∘L
        (mfderivWithin (𝓘(ℝ, Plane)) (𝓡∂ 2) (surfaceChart x).symm (range (𝓡∂ 2)) z) := by
  have he := (contMDiffWithinAt_extChartAt_symm_range x hz :
    ContMDiffWithinAt (𝓘(ℝ, Plane)) (𝓡∂ 2) ∞ (surfaceChart x).symm (range (𝓡∂ 2)) z)
  have hU : UniqueMDiffWithinAt (𝓘(ℝ, Plane)) (range (𝓡∂ 2)) z :=
    ((𝓡∂ 2).uniqueDiffOn _ (extChartAt_target_subset_range _ hz)).uniqueMDiffWithinAt
  have ha := hf.mdifferentiable (by simp) ((surfaceChart x).symm z)
  have hb := he.mdifferentiableWithinAt (by simp)
  have hd := mdifferentiableWithinAt_iff_differentiableWithinAt.mp
    (MDifferentiableAt.comp_mdifferentiableWithinAt z ha hb)
  rw [← fderivWithin_of_mem_nhdsWithin (extChartAt_target_mem_nhdsWithin_of_mem hz)
    (((𝓡∂ 2).uniqueDiffOn _ (extChartAt_target_subset_range _ hz)))
    (hd.mono (extChartAt_target_subset_range x)), ← mfderivWithin_eq_fderivWithin]
  exact mfderiv_comp_mfderivWithin z ha hb hU

private theorem chart_fderiv_injective {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : M → E} (hf : ContMDiff (𝓡∂ 2) (𝓘(ℝ, E)) ∞ f)
    (x : M) {z : Plane} (hz : z ∈ interior (surfaceChart x).target)
    (hi : Function.Injective (mfderiv (𝓡∂ 2) (𝓘(ℝ, E)) f ((surfaceChart x).symm z))) :
    Function.Injective (fderiv ℝ (f ∘ (surfaceChart x).symm) z) := by
  rw [← fderivWithin_of_mem_nhds (mem_interior_iff_mem_nhds.mp hz),
    chart_fderivWithin hf x (interior_subset hz)]
  exact hi.comp
    (isInvertible_mfderivWithin_extChartAt_symm (interior_subset hz)).injective

private theorem chart_first_independent {f : M → Space}
    (hf : ContMDiff (𝓡∂ 2) (𝓘(ℝ, Space)) ∞ f)
    (x : M) {z : Plane} (hz : z ∈ interior (surfaceChart x).target)
    (hi : Function.Injective (mfderiv (𝓡∂ 2) (𝓘(ℝ, Space)) f ((surfaceChart x).symm z))) :
    LinearIndependent ℝ (fun i => partialCoord i (f ∘ (surfaceChart x).symm) z) := by
  have h := (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis.linearIndependent.map'
      (fderiv ℝ (f ∘ (surfaceChart x).symm) z).toLinearMap
      (LinearMap.ker_eq_bot.mpr (chart_fderiv_injective hf x hz hi))
  have he : ((fderiv ℝ (f ∘ (surfaceChart x).symm) z).toLinearMap ∘
      (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis) =
      (fun i => partialCoord i (f ∘ (surfaceChart x).symm) z) := by
    funext i
    simp [partialCoord, EuclideanSpace.basisFun_apply]
  rwa [he] at h

private theorem smooth_full_rank_off_finite [CompactSpace M] {f : M → Space} {K : Set M}
    (hK : K.Finite) (hf : ContMDiff (𝓡∂ 2) (𝓘(ℝ, Space)) ∞ f)
    (hi : ∀ p ∉ K, Function.Injective (mfderiv (𝓡∂ 2) (𝓘(ℝ, Space)) f p)) :
    W22FullRank f := by
  apply smooth_full_rank_of_chart_rank hf
  intro x
  have hnull : volume ((surfaceChart x) '' K) = 0 := (hK.image _).countable.measure_zero _
  have hAE : ∀ᵐ z ∂volume.restrict (interior (surfaceChart x).target),
      z ∉ (surfaceChart x) '' K := by
    apply ae_mono Measure.restrict_le_self (ae_iff.mpr ?_)
    have he : {z | ¬ z ∉ (surfaceChart x) '' K} = (surfaceChart x) '' K := by ext z; simp
    rwa [he]
  filter_upwards [hAE, ae_restrict_mem isOpen_interior.measurableSet] with z hz hzt
  apply chart_first_independent hf x hzt (hi _ ?_)
  intro hc
  exact hz ⟨_, hc, (surfaceChart x).right_inv (interior_subset hzt)⟩

end

private def FrameDomain : Set (ℍ[ℝ] × ℍ[ℝ]) :=
  {v | v.1.re = 0 ∧ v.2.re = 0 ∧ v.1 ≠ 0 ∧ ∀ r : ℝ, v.2 ≠ r • v.1}

private def unitize (a : ℍ[ℝ]) : ℍ[ℝ] := ‖a‖⁻¹ • a

private def perpendicularPart (a b : ℍ[ℝ]) : ℍ[ℝ] :=
  b - ⟪unitize a, b⟫_ℝ • unitize a

private def orthFrame (v : ℍ[ℝ] × ℍ[ℝ]) : ℍ[ℝ] × ℍ[ℝ] :=
  (unitize v.1, unitize (perpendicularPart v.1 v.2))

private theorem norm_unitize {a : ℍ[ℝ]} (ha : a ≠ 0) : ‖unitize a‖ = 1 :=
  (normalizeQ a ha).property

private theorem perpendicularPart_ne_zero {v : ℍ[ℝ] × ℍ[ℝ]} (hv : v ∈ FrameDomain) :
    perpendicularPart v.1 v.2 ≠ 0 := by
  intro hz
  apply hv.2.2.2 (⟪unitize v.1, v.2⟫_ℝ * ‖v.1‖⁻¹)
  simpa only [unitize, smul_smul] using sub_eq_zero.mp hz

private theorem anticommuting_iff_realInner_zero {a b : ℍ[ℝ]}
    (ha : a.re = 0) (hb : b.re = 0) : a * b = -(b * a) ↔ ⟪a, b⟫_ℝ = 0 := by
  have h : ⟪a, b⟫_ℝ = -(a * b).re := by
    simp only [Quaternion.inner_def, Quaternion.re_mul, Quaternion.re_star, Quaternion.imI_star,
      Quaternion.imJ_star, Quaternion.imK_star, ha, hb]
    ring
  constructor
  · intro hab
    have he := congrArg (fun q : ℍ[ℝ] => q.re) hab
    rw [h]
    simp only [Quaternion.re_mul, Quaternion.re_neg, ha, hb] at he ⊢
    linarith only [he, mul_comm a.imI b.imI, mul_comm a.imJ b.imJ, mul_comm a.imK b.imK]
  · intro hab
    apply Quaternion.ext <;>
      simp only [Quaternion.re_mul, Quaternion.imI_mul, Quaternion.imJ_mul, Quaternion.imK_mul,
        Quaternion.re_neg, Quaternion.imI_neg, Quaternion.imJ_neg, Quaternion.imK_neg, ha, hb]
    · simp only [h, Quaternion.re_mul, ha, hb] at hab
      linarith only [hab, mul_comm a.imI b.imI, mul_comm a.imJ b.imJ, mul_comm a.imK b.imK]
    all_goals ring

private theorem orthFrame_mem {v : ℍ[ℝ] × ℍ[ℝ]} (hv : v ∈ FrameDomain) :
    orthFrame v ∈ frameSet := by
  have ha : (unitize v.1).re = 0 := by
    simp [unitize, Quaternion.re_smul, hv.1]
  have hb : (perpendicularPart v.1 v.2).re = 0 := by
    simp [perpendicularPart, Quaternion.re_sub, Quaternion.re_smul, hv.2.1, ha]
  have hc : (unitize (perpendicularPart v.1 v.2)).re = 0 := by
    simp [unitize, Quaternion.re_smul, hb]
  have han := norm_unitize hv.2.2.1
  have hbn := norm_unitize (perpendicularPart_ne_zero hv)
  have hinner : ⟪unitize v.1, perpendicularPart v.1 v.2⟫_ℝ = 0 := by
    rw [perpendicularPart, inner_sub_right, real_inner_smul_right, real_inner_self_eq_norm_sq,
      han, one_pow, mul_one, sub_self]
  refine ⟨ha, hc, han, hbn, (anticommuting_iff_realInner_zero ha hc).mpr ?_⟩
  change ⟪unitize v.1, ‖perpendicularPart v.1 v.2‖⁻¹ • perpendicularPart v.1 v.2⟫_ℝ = 0
  rw [real_inner_smul_right, hinner, mul_zero]

private theorem continuousOn_unitize {X : Type*} [TopologicalSpace X]
    {D : Set X} {a : X → ℍ[ℝ]} (ha : ContinuousOn a D)
    (hna : ∀ x ∈ D, a x ≠ 0) : ContinuousOn (fun x => unitize (a x)) D :=
  (ha.norm.inv₀ (fun x hx => norm_ne_zero_iff.mpr (hna x hx))).smul ha

private theorem continuousOn_orthFrame : ContinuousOn orthFrame FrameDomain := by
  have ha : ContinuousOn (fun v : ℍ[ℝ] × ℍ[ℝ] => unitize v.1) FrameDomain :=
    continuousOn_unitize (D := FrameDomain) (a := Prod.fst) continuous_fst.continuousOn
      (fun _ hx => (show _ ∧ _ ∧ _ ∧ _ from hx).2.2.1)
  have hi : ContinuousOn (fun v : ℍ[ℝ] × ℍ[ℝ] => ⟪unitize v.1, v.2⟫_ℝ) FrameDomain :=
    ha.inner continuous_snd.continuousOn
  have hb : ContinuousOn (fun v : ℍ[ℝ] × ℍ[ℝ] => perpendicularPart v.1 v.2) FrameDomain :=
    continuous_snd.continuousOn.sub (hi.smul ha)
  exact ha.prodMk (continuousOn_unitize hb (fun _ hx => perpendicularPart_ne_zero hx))

private theorem orthFrame_of_mem {v : ℍ[ℝ] × ℍ[ℝ]} (hv : v ∈ frameSet) :
    orthFrame v = v := by
  rcases hv with ⟨ha, hb, hna, hnb, hab⟩
  have hi := (anticommuting_iff_realInner_zero ha hb).mp hab
  have ha' : unitize v.1 = v.1 := by
    change ‖v.1‖⁻¹ • v.1 = v.1
    rw [hna, inv_one, one_smul]
  have hb' : perpendicularPart v.1 v.2 = v.2 := by
    rw [perpendicularPart, ha', hi, zero_smul, sub_zero]
  apply Prod.ext
  · exact ha'
  · change unitize (perpendicularPart v.1 v.2) = v.2
    rw [hb']
    change ‖v.2‖⁻¹ • v.2 = v.2
    rw [hnb, inv_one, one_smul]

private def Nondegenerate : Set (ℍ[ℝ] × ℍ[ℝ]) :=
  {v | v.1 ≠ 0 ∧ perpendicularPart v.1 v.2 ≠ 0}

private theorem nondegenerate_iff {v : ℍ[ℝ] × ℍ[ℝ]} :
    v ∈ Nondegenerate ↔ v.1 ≠ 0 ∧ ∀ r : ℝ, v.2 ≠ r • v.1 := by
  constructor
  · rintro ⟨ha, hb⟩
    refine ⟨ha, ?_⟩
    intro r hr
    apply hb
    have he : v.1 = ‖v.1‖ • unitize v.1 := by
      rw [unitize, smul_smul, mul_inv_cancel₀ (norm_ne_zero_iff.mpr ha), one_smul]
    have hb' : v.2 = (r * ‖v.1‖) • unitize v.1 :=
      hr.trans ((congrArg (r • ·) he).trans (smul_smul _ _ _))
    rw [perpendicularPart, hb', real_inner_smul_right, real_inner_self_eq_norm_sq, norm_unitize ha,
      one_pow, mul_one, sub_self]
  · rintro ⟨ha, hb⟩
    refine ⟨ha, fun hz => hb (⟪unitize v.1, v.2⟫_ℝ * ‖v.1‖⁻¹) ?_⟩
    simpa only [unitize, smul_smul] using sub_eq_zero.mp hz

private theorem isOpen_nondegenerate : IsOpen Nondegenerate := by
  let U : Set (ℍ[ℝ] × ℍ[ℝ]) := {v | v.1 ≠ 0}
  have hU : IsOpen U := isOpen_ne_fun continuous_fst continuous_const
  have ha : ContinuousOn (fun v : ℍ[ℝ] × ℍ[ℝ] => unitize v.1) U := by
    apply (continuous_fst.norm.continuousOn.inv₀
      (fun (v : ℍ[ℝ] × ℍ[ℝ]) hv => norm_ne_zero_iff.mpr hv)).smul continuous_fst.continuousOn
  have hi : ContinuousOn (fun v : ℍ[ℝ] × ℍ[ℝ] => ⟪unitize v.1, v.2⟫_ℝ) U :=
    ha.inner continuous_snd.continuousOn
  have hb : ContinuousOn (fun v : ℍ[ℝ] × ℍ[ℝ] => perpendicularPart v.1 v.2) U :=
    continuous_snd.continuousOn.sub (hi.smul ha)
  exact hb.isOpen_inter_preimage hU isOpen_compl_singleton

private theorem frameSet_subset_domain : frameSet ⊆ FrameDomain := by
  intro v hv
  obtain ⟨ha, hb, hn₁, hn₂, hab⟩ := hv
  have ha' : v.1 ≠ 0 := fun hz => by simp [hz] at hn₁
  refine ⟨ha, hb, ha', ?_⟩
  intro r hr
  have hi := (anticommuting_iff_realInner_zero ha hb).mp hab
  rw [hr, real_inner_smul_right, real_inner_self_eq_norm_sq, hn₁, one_pow, mul_one] at hi
  rw [hi, zero_smul] at hr
  simp [hr] at hn₂

private theorem pure_frame_in_neighborhood {A : Set (ℍ[ℝ] × ℍ[ℝ])} (hA : IsCompact A)
    (hsub : A ⊆ FrameDomain) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ (v w : ℍ[ℝ] × ℍ[ℝ]), v ∈ A →
      w.1.re = 0 → w.2.re = 0 → ‖w - v‖ < ε →
      ∀ s : Interval, v + s.val • (w - v) ∈ FrameDomain := by
  have hsub' : A ⊆ Nondegenerate := fun v hv =>
    nondegenerate_iff.mpr (hsub hv).2.2
  obtain ⟨ε, hε, hN⟩ := hA.exists_thickening_subset_open isOpen_nondegenerate hsub'
  refine ⟨ε, hε, fun v w hv hw₁ hw₂ hd s => ?_⟩
  have hdist : dist (v + s.val • (w - v)) v < ε := by
    rw [dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs,
      abs_of_nonneg s.property.1]
    exact (mul_le_of_le_one_left (norm_nonneg _) s.property.2).trans_lt hd
  have hn := hN ((Metric.ball_subset_thickening hv ε) hdist)
  refine ⟨?_, ?_, (nondegenerate_iff.mp hn).1, (nondegenerate_iff.mp hn).2⟩
  · change (v.1 + s.val • (w.1 - v.1)).re = 0
    simp only [Quaternion.re_add, Quaternion.re_smul, Quaternion.re_sub, (hsub hv).1, hw₁,
      sub_self, smul_zero, add_zero]
  · change (v.2 + s.val • (w.2 - v.2)).re = 0
    simp only [Quaternion.re_add, Quaternion.re_smul, Quaternion.re_sub, (hsub hv).2.1, hw₂,
      sub_self, smul_zero, add_zero]

private abbrev OrthogonalFrame := ↥frameSet
private abbrev QuaternionFrame := ↥FrameDomain

private def unitFrame : C(QuaternionFrame, OrthogonalFrame) :=
  ⟨fun v => ⟨orthFrame v, orthFrame_mem v.property⟩,
    (continuousOn_orthFrame.comp_continuous continuous_subtype_val (fun v => v.property)).subtype_mk _⟩

private abbrev ClosedLoop {T : Type*} [TopologicalSpace T] (l : C(Interval, T)) : Prop :=
  l 0 = l 1

private theorem no_frame_homotopy {α β : C(Interval, QuaternionFrame)}
    (hα : ∀ t, orthFrame (α t).val = spin (halfTurn t))
    (hβ : ∀ t, β t = β 0) (H : ContinuousMap.HomotopyWith α β ClosedLoop) : False := by
  let F : C(Interval × Interval, ℍ[ℝ] × ℍ[ℝ]) :=
    ⟨fun st => (unitFrame (H st)).val,
      continuous_subtype_val.comp (unitFrame.continuous.comp H.continuous)⟩
  obtain ⟨t, ht⟩ := spin_loop_obstruction F (fun st => (unitFrame (H st)).property)
    (fun t => by change orthFrame (H (0, t)).val = _; rw [H.apply_zero, hα])
    (fun s => congrArg (fun v => (unitFrame v).val) (H.prop s))
  apply ht
  change orthFrame (H (1, t)).val = orthFrame (H (1, 0)).val
  rw [H.apply_one, H.apply_one, hβ t]


private def transportedCharts {H H' M : Type*} [TopologicalSpace H] [TopologicalSpace H']
    [TopologicalSpace M] [ChartedSpace H M] (h : H ≃ₜ H') : ChartedSpace H' M where
  atlas := (fun e : OpenPartialHomeomorph M H => e.trans h.toOpenPartialHomeomorph) '' atlas H M
  chartAt x := (chartAt H x).trans h.toOpenPartialHomeomorph
  mem_chart_source x := by simp [mfld_simps]
  chart_mem_atlas x := ⟨chartAt H x, chart_mem_atlas H x, rfl⟩

private theorem transportedIsManifold {E E' H H' M : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup E'] [NormedSpace ℝ E']
    [TopologicalSpace H] [TopologicalSpace H'] [TopologicalSpace M] [ChartedSpace H M]
    {I : ModelWithCorners ℝ E H} {J : ModelWithCorners ℝ E' H'} {n : ℕ∞ω}
    [IsManifold I n M] (h : H ≃ₜ H') (L : E ≃L[ℝ] E')
    (he : ∀ x : H, J (h x) = L (I x)) :
    @IsManifold ℝ _ E' _ _ H' _ J n M _ (transportedCharts h) := by
  letI := transportedCharts (M := M) h
  apply isManifold_of_contDiffOn
  rintro _ _ ⟨e, he₀, rfl⟩ ⟨e', he₁, rfl⟩
  let f := e.symm.trans e'
  let F := (e.trans h.toOpenPartialHomeomorph).symm.trans (e'.trans h.toOpenPartialHomeomorph)
  change ContDiffOn ℝ n (J ∘ F ∘ J.symm) (J.symm ⁻¹' F.source ∩ range J)
  have hf := (mem_groupoid_of_pregroupoid.mp
    (StructureGroupoid.compatible (contDiffGroupoid n I) he₀ he₁)).1
  change ContDiffOn ℝ n (I ∘ f ∘ I.symm) (I.symm ⁻¹' f.source ∩ range I) at hf
  have hcomp : MapsTo L.symm (J.symm ⁻¹' F.source ∩ range J)
      (I.symm ⁻¹' f.source ∩ range I) := by
    rintro z ⟨hz, y, rfl⟩
    let x := h.symm y
    have hy : h x = y := h.apply_symm_apply y
    have hL : L.symm (J y) = I x := by rw [← hy, he, L.symm_apply_apply]
    rw [hL]
    have hz' : y ∈ F.source := by simpa only [mem_preimage, J.left_inv] using hz
    have hx : x ∈ f.source := by
      simpa only [F, f, x, mfld_simps, Homeomorph.toOpenPartialHomeomorph_apply,
        Homeomorph.toOpenPartialHomeomorph_symm_apply] using hz'
    exact ⟨by simpa only [mem_preimage, I.left_inv], mem_range_self _⟩
  refine (L.contDiff.contDiffOn.comp
    (hf.comp L.symm.contDiff.contDiffOn hcomp) (mapsTo_univ _ _)).congr ?_
  rintro z ⟨hz, y, rfl⟩
  let x := h.symm y
  have hy : h x = y := h.apply_symm_apply y
  have hL : L.symm (J y) = I x := by rw [← hy, he, L.symm_apply_apply]
  simp only [Function.comp_apply, hL, I.left_inv, J.left_inv]
  rw [← hy]
  simpa only [F, f, mfld_simps, Homeomorph.toOpenPartialHomeomorph_apply,
    Homeomorph.toOpenPartialHomeomorph_symm_apply, h.symm_apply_apply] using he (e' (e.symm x))

private abbrev One := EuclideanSpace ℝ (Fin 1)
private abbrev HalfProd := ModelProd (EuclideanHalfSpace 1) One
private abbrev Iprod := (𝓡∂ 1).prod (𝓡 1)

private def halfProdLin : (One × One) ≃L[ℝ] Plane :=
  (EuclideanSpace.finAddEquivProd (𝕜 := ℝ) (n := 1) (m := 1)).symm

private theorem halfProdLin_zero (z : One × One) : halfProdLin z 0 = z.1 0 := rfl

private def halfProdHomeo : HalfProd ≃ₜ EuclideanHalfSpace 2 where
  toFun x := ⟨halfProdLin (x.1.val, x.2), by simpa only [halfProdLin_zero] using x.1.property⟩
  invFun z := (⟨(halfProdLin.symm z.val).1, by
    have hh := halfProdLin_zero (halfProdLin.symm z.val)
    rw [halfProdLin.apply_symm_apply] at hh
    exact hh ▸ z.property⟩, (halfProdLin.symm z.val).2)
  left_inv x := by
    apply Prod.ext
    · apply Subtype.ext
      exact congrArg Prod.fst (halfProdLin.symm_apply_apply (x.1.val, x.2))
    · change (halfProdLin.symm (halfProdLin (x.1.val, x.2))).2 = x.2
      rw [halfProdLin.symm_apply_apply]
  right_inv z := by
    apply Subtype.ext
    exact halfProdLin.apply_symm_apply z.val
  continuous_toFun := (halfProdLin.continuous.comp ((continuous_subtype_val.comp continuous_fst).prodMk
    continuous_snd)).subtype_mk (fun x => by
      simpa only [Function.comp_apply, halfProdLin_zero] using x.1.property)
  continuous_invFun :=
    ((continuous_fst.comp (halfProdLin.symm.continuous.comp continuous_subtype_val)).subtype_mk
      (fun z => by
        have h := halfProdLin_zero (halfProdLin.symm z.val)
        rw [halfProdLin.apply_symm_apply] at h
        exact h ▸ z.property)).prodMk
      (continuous_snd.comp (halfProdLin.symm.continuous.comp continuous_subtype_val))

private abbrev Cylinder := Icc (0 : ℝ) 1 × Circle

private instance : ChartedSpace (EuclideanHalfSpace 2) Cylinder := by
  letI : ChartedSpace HalfProd Cylinder :=
    prodChartedSpace (EuclideanHalfSpace 1) (Icc (0 : ℝ) 1) One Circle
  exact transportedCharts halfProdHomeo

private instance : IsManifold (𝓡∂ 2) ∞ Cylinder :=
  transportedIsManifold (I := Iprod) (J := 𝓡∂ 2) halfProdHomeo halfProdLin (fun _ => rfl)

private theorem transported_extChart {E E' H H' M : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup E'] [NormedSpace ℝ E']
    [TopologicalSpace H] [TopologicalSpace H'] [TopologicalSpace M] [ChartedSpace H M]
    {I : ModelWithCorners ℝ E H} {J : ModelWithCorners ℝ E' H'}
    (h : H ≃ₜ H') (L : E ≃L[ℝ] E') (he : ∀ x : H, J (h x) = L (I x)) (p : M) :
    (letI := transportedCharts (M := M) h; extChartAt J p p) = L (extChartAt I p p) := by
  change J (h (chartAt H p p)) = _
  exact he _

private theorem transported_extChart_symm {E E' H H' M : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup E'] [NormedSpace ℝ E']
    [TopologicalSpace H] [TopologicalSpace H'] [TopologicalSpace M] [ChartedSpace H M]
    {I : ModelWithCorners ℝ E H} {J : ModelWithCorners ℝ E' H'}
    (h : H ≃ₜ H') (L : E ≃L[ℝ] E') (he : ∀ x : H, J (h x) = L (I x)) (p : M)
    {z : E'} (hz : z ∈ range J) :
    (letI := transportedCharts (M := M) h; (extChartAt J p).symm z) =
      (extChartAt I p).symm (L.symm z) := by
  rcases hz with ⟨y, rfl⟩
  change (chartAt H p).symm (h.symm (J.symm (J y))) = (chartAt H p).symm (I.symm (L.symm (J y)))
  have hh : J y = L (I (h.symm y)) := by rw [← he, h.apply_symm_apply]
  rw [J.left_inv, hh, L.symm_apply_apply, I.left_inv]

private theorem transported_fun {E E' H H' M F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup E'] [NormedSpace ℝ E']
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    [TopologicalSpace H] [TopologicalSpace H'] [TopologicalSpace M] [ChartedSpace H M]
    {I : ModelWithCorners ℝ E H} {J : ModelWithCorners ℝ E' H'}
    (h : H ≃ₜ H') (L : E ≃L[ℝ] E') (he : ∀ x : H, J (h x) = L (I x))
    {f : M → F} (hf : ContMDiff I (𝓘(ℝ, F)) ∞ f) :
    letI := transportedCharts (M := M) h
    ContMDiff J (𝓘(ℝ, F)) ∞ f ∧
      ∀ p, mfderiv J (𝓘(ℝ, F)) f p =
        (mfderiv I (𝓘(ℝ, F)) f p) ∘L (L.symm : E' →L[ℝ] E) := by
  letI := transportedCharts (M := M) h
  have hmaps : MapsTo L.symm (range J) (range I) := by
    rintro _ ⟨y, rfl⟩
    have e : J y = L (I (h.symm y)) := by rw [← he, h.apply_symm_apply]
    rw [e, L.symm_apply_apply]
    exact mem_range_self _
  have h_eq (p : M) : EqOn (f ∘ (extChartAt J p).symm)
      ((f ∘ (extChartAt I p).symm) ∘ L.symm) (range J) :=
    fun z hz => congrArg f (transported_extChart_symm h L he p hz)
  have h_sm : ContMDiff J (𝓘(ℝ, F)) ∞ f := by
    intro p
    rw [contMDiffAt_iff_source, contMDiffWithinAt_iff_contDiffWithinAt,
      transported_extChart h L he]
    have hp := hf p
    rw [contMDiffAt_iff_source, contMDiffWithinAt_iff_contDiffWithinAt] at hp
    have hp' : ContDiffWithinAt ℝ ∞ (f ∘ (extChartAt I p).symm) (range I)
        (L.symm (L (extChartAt I p p))) := by simpa only [L.symm_apply_apply] using hp
    refine (hp'.comp (L (extChartAt I p p)) L.symm.contDiff.contDiffWithinAt hmaps).congr
      (fun z hz => h_eq p hz) ?_
    exact h_eq p (by rw [← transported_extChart h L he]; exact mem_range_self _)
  refine ⟨h_sm, fun p => ?_⟩
  have h₁ := ((hf p).mdifferentiableAt (by simp)).mfderiv
  have h₂ := ((h_sm p).mdifferentiableAt (by simp)).mfderiv
  change _ = fderivWithin ℝ (f ∘ (extChartAt I p).symm) (range I) (extChartAt I p p) at h₁
  change _ = fderivWithin ℝ (f ∘ (extChartAt J p).symm) (range J) (extChartAt J p p) at h₂
  change _ = _ at h₁ h₂
  rw [h₁, h₂, transported_extChart h L he]
  have hp := hf p
  rw [contMDiffAt_iff_source, contMDiffWithinAt_iff_contDiffWithinAt] at hp
  have hd := (hp.differentiableWithinAt (by simp)).hasFDerivWithinAt
  have hmem : L (extChartAt I p p) ∈ range J := by
    rw [← transported_extChart h L he]
    exact mem_range_self _
  have hd' : HasFDerivWithinAt (f ∘ (extChartAt I p).symm)
      (fderivWithin ℝ (f ∘ (extChartAt I p).symm) (range I) (extChartAt I p p)) (range I)
      (L.symm (L (extChartAt I p p))) := by simpa only [L.symm_apply_apply] using hd
  have hc := hd'.comp (L (extChartAt I p p)) L.symm.hasFDerivWithinAt hmaps
  exact (hc.congr (fun z hz => h_eq p hz) (h_eq p hmem)).fderivWithin (J.uniqueDiffOn _ hmem)

private theorem intervalGerm (p : Interval) :
    ∃ l : One →L[ℝ] ℝ, Function.Injective l ∧ ∃ b : ℝ,
      (fun z => ((extChartAt (𝓡∂ 1) p).symm z : ℝ)) =ᶠ[𝓝[range (𝓡∂ 1)] (extChartAt (𝓡∂ 1) p p)]
        (fun z => l z + b) := by
  let l : One →L[ℝ] ℝ := EuclideanSpace.proj 0
  have hl : Function.Injective l := by
    intro a b h
    ext i
    rw [Subsingleton.elim i 0]
    exact h
  by_cases hp : p.val < 1
  · refine ⟨l, hl, 0, ?_⟩
    have hv : (extChartAt (𝓡∂ 1) p p) 0 < 1 := by
      simpa [extChartAt, Icc_chartedSpaceChartAt_of_le_top hp, IccLeftChart_apply, mfld_simps] using hp
    filter_upwards [self_mem_nhdsWithin,
      nhdsWithin_le_nhds ((isOpen_lt (l.continuous) continuous_const).mem_nhds hv)] with z hz hz'
    rcases hz with ⟨z, rfl⟩
    change z.val 0 < 1 at hz'
    simp only [extChartAt, Icc_chartedSpaceChartAt_of_le_top hp, mfld_simps]
    change (((IccLeftChart 0 1).symm z) : ℝ) = z.val 0 + 0
    rw [IccLeftChart_symm_apply_of_le (by simpa using hz'.le)]
  · have hp' : p.val = 1 := le_antisymm p.property.2 (le_of_not_gt hp)
    refine ⟨-l, (neg_injective.comp hl), 1, ?_⟩
    have hv : (extChartAt (𝓡∂ 1) p p) 0 < 1 := by
      simp [extChartAt, Icc_chartedSpaceChartAt_of_top_le (le_of_not_gt hp), IccRightChart_apply,
        mfld_simps, hp']
    filter_upwards [self_mem_nhdsWithin,
      nhdsWithin_le_nhds ((isOpen_lt (l.continuous) continuous_const).mem_nhds hv)] with z hz hz'
    rcases hz with ⟨z, rfl⟩
    change z.val 0 < 1 at hz'
    simp only [extChartAt, Icc_chartedSpaceChartAt_of_top_le (le_of_not_gt hp), mfld_simps]
    change (((IccRightChart 0 1).symm z) : ℝ) = -z.val 0 + 1
    rw [IccRightChart_symm_apply_of_le (by simpa using hz'.le)]
    ring

private theorem intervalSmooth : ContMDiff (𝓡∂ 1) (𝓘(ℝ, ℝ)) ∞ ((↑) : Interval → ℝ) := by
  intro p
  rw [contMDiffAt_iff_source, contMDiffWithinAt_iff_contDiffWithinAt]
  obtain ⟨l, hl, b, h⟩ := intervalGerm p
  exact (l.contDiff.contDiffWithinAt.add contDiffWithinAt_const).congr_of_eventuallyEq h
    (h.eq_of_nhdsWithin (mem_range_self _))

private theorem intervalRank (p : Interval) :
    Function.Injective (mfderiv (𝓡∂ 1) (𝓘(ℝ, ℝ)) ((↑) : Interval → ℝ) p) := by
  obtain ⟨l, hl, b, h⟩ := intervalGerm p
  have he := ((intervalSmooth p).mdifferentiableAt (by simp)).mfderiv
  change _ = fderivWithin ℝ (fun z => ((extChartAt (𝓡∂ 1) p).symm z : ℝ)) _ _ at he
  rw [he, h.fderivWithin_eq (h.eq_of_nhdsWithin (mem_range_self _))]
  have hU : UniqueDiffWithinAt ℝ (range (𝓡∂ 1)) (extChartAt (𝓡∂ 1) p p) :=
    (𝓡∂ 1).uniqueDiffOn _ (mem_range_self _)
  rw [((l.hasFDerivAt (x := extChartAt (𝓡∂ 1) p p)).add_const b).hasFDerivWithinAt.fderivWithin hU]
  exact hl

private def annular (p : Cylinder) : ℂ := (1 + p.1.val) • (p.2 : ℂ)

local instance : Fact (Module.finrank ℝ ℂ = 1 + 1) := ⟨by norm_num [Complex.finrank_real_complex]⟩

private theorem annularProdSmooth : ContMDiff Iprod (𝓘(ℝ, ℂ)) ∞ annular :=
  (contMDiff_const.add (intervalSmooth.comp contMDiff_fst)).smul
    (contMDiff_coe_sphere (E := ℂ) (n := 1) |>.comp contMDiff_snd)

private theorem annular_norm (p : Cylinder) : ‖annular p‖ = 1 + p.1.val := by
  rw [annular, norm_smul, Circle.norm_coe, mul_one, Real.norm_eq_abs,
    abs_of_nonneg (by linarith [p.1.property.1])]

private theorem annular_injective : Function.Injective annular := by
  intro p q h
  have hn := congrArg norm h
  rw [annular_norm, annular_norm] at hn
  have h₁ : p.1 = q.1 := Subtype.ext (add_left_cancel hn)
  have hr : (1 + p.1.val) ≠ 0 := by linarith [p.1.property.1]
  refine Prod.ext h₁ (Subtype.ext ?_)
  apply (smul_right_injective ℂ hr)
  simpa only [annular, ← h₁] using h

private def intervalVal (p : Interval) : ℝ := p.val
private def circleVal (p : Circle) : ℂ := p.val

private theorem annularProdRank (p : Cylinder) :
    Function.Injective (mfderiv Iprod (𝓘(ℝ, ℂ)) annular p) := by
  let K : ℂ → ℝ × ℂ := fun z => (‖z‖ - 1, ‖z‖⁻¹ • z)
  let F : Cylinder → ℝ × ℂ := Prod.map intervalVal circleVal
  have hK : ContDiffAt ℝ ∞ K (annular p) := by
    have hn : annular p ≠ 0 := by
      intro h
      have he := annular_norm p
      rw [h, norm_zero] at he
      linarith [p.1.property.1]
    have hd : ContDiffAt ℝ ∞ (norm : ℂ → ℝ) (annular p) := contDiffAt_norm ℝ hn
    exact (hd.sub contDiffAt_const).prodMk ((hd.inv (norm_ne_zero_iff.mpr hn)).smul contDiffAt_id)
  have he : K ∘ annular = F := by
    funext q
    change (‖annular q‖ - 1, ‖annular q‖⁻¹ • annular q) = (q.1.val, (q.2 : ℂ))
    rw [annular_norm]
    refine Prod.ext (by dsimp; ring) ?_
    change (1 + q.1.val)⁻¹ • ((1 + q.1.val) • (q.2 : ℂ)) = _
    rw [smul_smul, inv_mul_cancel₀ (by linarith [q.1.property.1]), one_smul]
  have hcomp := mfderiv_comp p (hK.contMDiffAt.mdifferentiableAt (by simp))
    (annularProdSmooth.mdifferentiable (by simp) p)
  rw [he] at hcomp
  have hj : Function.Injective (mfderiv Iprod (𝓘(ℝ, ℝ × ℂ)) F p) := by
    rw [modelWithCornersSelf_prod, ← chartedSpaceSelf_prod]
    have hCircle : ContMDiff (𝓡 1) (𝓘(ℝ, ℂ)) ∞ circleVal :=
      contMDiff_coe_sphere (E := ℂ) (n := 1)
    dsimp only [F]
    have hP := mfderiv_prodMap (p := p) (I := 𝓡∂ 1) (I' := 𝓡 1)
      (J := 𝓘(ℝ, ℝ)) (J' := 𝓘(ℝ, ℂ)) (f := intervalVal) (g := circleVal)
      (show MDifferentiableAt (𝓡∂ 1) (𝓘(ℝ, ℝ)) intervalVal p.1 from
        (intervalSmooth p.1).mdifferentiableAt (by simp))
      ((hCircle p.2).mdifferentiableAt (by simp))
    rw [hP]
    exact (intervalRank p.1).prodMap (mfderiv_coe_sphere_injective (n := 1) p.2)
  rw [hcomp] at hj
  intro a b hab
  apply hj
  exact congrArg (mfderiv (𝓘(ℝ, ℂ)) (𝓘(ℝ, ℝ × ℂ)) K (annular p)) hab

private theorem annularSmooth : ContMDiff (𝓡∂ 2) (𝓘(ℝ, ℂ)) ∞ annular :=
  (transported_fun (I := Iprod) (J := 𝓡∂ 2) halfProdHomeo halfProdLin (fun _ => rfl)
    annularProdSmooth).1

private theorem annularRank (p : Cylinder) : Function.Injective
    (mfderiv (𝓡∂ 2) (𝓘(ℝ, ℂ)) annular p) := by
  rw [(transported_fun (I := Iprod) (J := 𝓡∂ 2) halfProdHomeo halfProdLin (fun _ => rfl)
    annularProdSmooth).2 p]
  exact (annularProdRank p).comp halfProdLin.symm.injective

private def complexPlane : ℂ ≃L[ℝ] Plane :=
  (Complex.basisOneI.equiv (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis (Equiv.refl _)).toContinuousLinearEquiv

section
variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 2) M]
  [IsManifold (𝓡∂ 2) ∞ M]

private theorem orientation_of_planar_immersion {f : M → Plane}
    (hf : ContMDiff (𝓡∂ 2) (𝓘(ℝ, Plane)) ∞ f)
    (hi : ∀ p, Function.Injective (mfderiv (𝓡∂ 2) (𝓘(ℝ, Plane)) f p)) :
    Oriented (M := M) := by
  let A (x p : M) := fderivWithin ℝ (f ∘ (surfaceChart x).symm)
    (surfaceChart x).target ((surfaceChart x) p)
  let d (x p : M) := (A x p).det
  have hA (x p : M) (hp : p ∈ (surfaceChart x).source) :
      A x p = (mfderiv (𝓡∂ 2) (𝓘(ℝ, Plane)) f p) ∘L
        (mfderivWithin (𝓘(ℝ, Plane)) (𝓡∂ 2) (surfaceChart x).symm
          (range (𝓡∂ 2)) ((surfaceChart x) p)) := by
    dsimp only [A]
    rw [chart_fderivWithin hf x ((surfaceChart x).map_source hp), (surfaceChart x).left_inv hp]
  have hn (x p : M) (hp : p ∈ (surfaceChart x).source) : d x p ≠ 0 := by
    intro hd
    have hh := LinearMap.det_eq_zero_iff_ker_ne_bot.mp hd
    apply hh
    apply LinearMap.ker_eq_bot.mpr
    rw [hA x p hp]
    exact (hi p).comp
      (isInvertible_mfderivWithin_extChartAt_symm ((surfaceChart x).map_source hp)).injective
  let sign (x p : M) : ℝ := if 0 < d x p then 1 else -1
  refine ⟨sign, ?_, fun x p _ => by dsimp [sign]; split_ifs <;> simp, ?_⟩
  · intro x p hp
    have hx : ContDiffOn ℝ ∞ (f ∘ (surfaceChart x).symm) (surfaceChart x).target := by
      rw [← contMDiffOn_iff_contDiffOn]
      exact hf.comp_contMDiffOn (contMDiffOn_extChartAt_symm x)
    have hd : ContinuousWithinAt (d x) (surfaceChart x).source p :=
      (ContinuousLinearMap.continuous_det.comp_continuousOn
        (((contDiffOn_infty_iff_fderivWithin (uniqueDiffOn_extChartAt_target x)).mp hx).2.continuousOn.comp
          (continuousOn_extChartAt x) (fun q hq => (surfaceChart x).map_source hq))) p hp
    rcases lt_or_gt_of_ne (hn x p hp) with h | h
    · have he : sign x =ᶠ[𝓝[(surfaceChart x).source] p] fun _ => -1 := by
        filter_upwards [hd.eventually (gt_mem_nhds h)] with q hq
        simp [sign, not_lt_of_ge hq.le]
      exact (continuousWithinAt_const.congr_of_eventuallyEq he (by simp [sign, not_lt_of_ge h.le]))
    · have he : sign x =ᶠ[𝓝[(surfaceChart x).source] p] fun _ => 1 := by
        filter_upwards [hd.eventually (lt_mem_nhds h)] with q hq
        simp [sign, hq]
      exact (continuousWithinAt_const.congr_of_eventuallyEq he (by simp [sign, h]))
  · intro x y p hx hy hz
    let B := fderiv ℝ ((surfaceChart y) ∘ (surfaceChart x).symm) ((surfaceChart x) p)
    have hB : B = (mfderiv (𝓡∂ 2) (𝓘(ℝ, Plane)) (surfaceChart y) p) ∘L
        (mfderivWithin (𝓘(ℝ, Plane)) (𝓡∂ 2) (surfaceChart x).symm
          (range (𝓡∂ 2)) ((surfaceChart x) p)) := by
      let z := (surfaceChart x) p
      have hN : range (𝓡∂ 2) ∈ 𝓝 z :=
        mem_of_superset (isOpen_interior.mem_nhds hz)
          (interior_subset.trans (extChartAt_target_subset_range x))
      have hdy := mdifferentiableAt_extChartAt (I := 𝓡∂ 2) (x := y)
        (by simpa only [surfaceChart, extChartAt_source] using hy)
      have hdx := mdifferentiableWithinAt_extChartAt_symm ((surfaceChart x).map_source hx)
      have hdx' : MDifferentiableWithinAt (𝓘(ℝ, Plane)) (𝓡∂ 2) (surfaceChart x).symm
          (range (𝓡∂ 2)) z := hdx
      have hdy' : MDifferentiableAt (𝓡∂ 2) (𝓘(ℝ, Plane)) (surfaceChart y) ((surfaceChart x).symm z) := by
        rwa [(surfaceChart x).left_inv hx]
      dsimp only [B]
      rw [← fderivWithin_of_mem_nhds hN, ← mfderivWithin_eq_fderivWithin,
        mfderiv_comp_mfderivWithin z hdy' hdx' ((𝓡∂ 2).uniqueDiffOn _
          (mem_range_self _)).uniqueMDiffWithinAt, (surfaceChart x).left_inv hx]
    have he : (A y p) ∘L B = A x p := by
      rw [hA y p hy, hA x p hx, hB]
      let Y : Plane →L[ℝ] Plane := mfderivWithin (𝓘(ℝ, Plane)) (𝓡∂ 2) (surfaceChart y).symm
        (range (𝓡∂ 2)) ((surfaceChart y) p)
      let T : Plane →L[ℝ] Plane := mfderiv (𝓡∂ 2) (𝓘(ℝ, Plane)) (surfaceChart y) p
      let X : Plane →L[ℝ] Plane := mfderivWithin (𝓘(ℝ, Plane)) (𝓡∂ 2) (surfaceChart x).symm
        (range (𝓡∂ 2)) ((surfaceChart x) p)
      let J : Plane →L[ℝ] Plane := mfderiv (𝓡∂ 2) (𝓘(ℝ, Plane)) f p
      have hI : Y ∘L T = ContinuousLinearMap.id ℝ Plane :=
        mfderivWithin_extChartAt_symm_comp_mfderiv_extChartAt' (I := 𝓡∂ 2) hy
      change (J ∘L Y) ∘L (T ∘L X) = J ∘L X
      calc
        _ = J ∘L ((Y ∘L T) ∘L X) := by ext v : 1; rfl
        _ = J ∘L ((ContinuousLinearMap.id ℝ Plane) ∘L X) :=
          congrArg (fun Q : Plane →L[ℝ] Plane => J ∘L (Q ∘L X)) hI
        _ = _ := by rw [ContinuousLinearMap.id_comp]
    have hd : d y p * B.det = d x p := by
      change (A y p).det * B.det = (A x p).det
      rw [← LinearMap.det_comp]
      exact congrArg ContinuousLinearMap.det he
    change sign x p * sign y p * B.det > 0
    rcases lt_or_gt_of_ne (hn x p hx) with hp | hp <;>
      rcases lt_or_gt_of_ne (hn y p hy) with hq | hq
    · have h := mul_neg_iff.mp (hd.trans_lt hp)
      have hb := h.resolve_left (fun hh => (not_lt_of_ge hq.le) hh.1)
      simpa [sign, not_lt_of_ge hp.le, not_lt_of_ge hq.le] using hb.2
    · have h := mul_neg_iff.mp (hd.trans_lt hp)
      have hb := h.resolve_right (fun hh => (not_lt_of_ge hq.le) hh.1)
      simpa [sign, not_lt_of_ge hp.le, hq] using hb.2
    · have h := mul_pos_iff.mp (show 0 < d y p * B.det by rwa [hd])
      have hb := h.resolve_left (fun hh => (not_lt_of_ge hq.le) hh.1)
      simpa [sign, hp, not_lt_of_ge hq.le] using hb.2
    · have h := mul_pos_iff.mp (show 0 < d y p * B.det by rwa [hd])
      have hb := h.resolve_right (fun hh => (not_lt_of_ge hh.1.le) hq)
      simpa [sign, hp, hq] using hb.2

end

private def spaceQuatFun (v : Space) : ℍ[ℝ] := ⟨0, v 0, v 1, v 2⟩

private def spaceQuat : Space →L[ℝ] ℍ[ℝ] :=
  Quaternion.linearIsometryEquivTuple.symm.toContinuousLinearEquiv.toContinuousLinearMap ∘L
    LinearMap.toContinuousLinearMap
      { toFun := fun v => WithLp.toLp 2 ![0, v 0, v 1, v 2]
        map_add' := by intro a b; ext i; fin_cases i <;> simp <;> rfl
        map_smul' := by intro r a; ext i; fin_cases i <;> simp <;> rfl }

private theorem spaceQuat_apply (v : Space) : spaceQuat v = spaceQuatFun v := rfl

private theorem spaceQuat_injective : Function.Injective spaceQuat := by
  intro u v h
  ext i
  fin_cases i
  · exact congrArg QuaternionAlgebra.imI h
  · exact congrArg QuaternionAlgebra.imJ h
  · exact congrArg QuaternionAlgebra.imK h

private def complexSpace : ℂ →L[ℝ] Space :=
  LinearMap.toContinuousLinearMap
    { toFun := fun z => WithLp.toLp 2 ![z.re, z.im, 0]
      map_add' := by intro a b; ext i; fin_cases i <;> simp <;> rfl
      map_smul' := by intro r a; ext i; fin_cases i <;> simp <;> rfl }

private theorem complexSpace_injective : Function.Injective complexSpace := by
  intro a b h
  exact Complex.ext (congrArg (fun v : Space => v 0) h) (congrArg (fun v : Space => v 1) h)

private def branchSquare (z : ℂ) : Space := complexSpace (z * z)

private theorem branchSquare_smooth : ContDiff ℝ ∞ branchSquare :=
  complexSpace.contDiff.comp (contDiff_id.mul contDiff_id)

private theorem branchSquare_hasFDerivAt (z : ℂ) :
    HasFDerivAt branchSquare (complexSpace ∘L ContinuousLinearMap.mul ℝ ℂ (2 * z)) z := by
  have hs := (hasFDerivAt_id (𝕜 := ℝ) z).mul (hasFDerivAt_id (𝕜 := ℝ) z)
  have h := complexSpace.hasFDerivAt.comp z hs
  change HasFDerivAt branchSquare (complexSpace ∘L
    (z • ContinuousLinearMap.id ℝ ℂ + z • ContinuousLinearMap.id ℝ ℂ)) z at h
  convert h using 1
  apply ContinuousLinearMap.ext
  intro v
  change complexSpace ((2 * z) * v) = complexSpace (z * v + z * v)
  rw [two_mul, add_mul]

private theorem branchSquare_rank {z : ℂ} (hz : z ≠ 0) :
    Function.Injective (fderiv ℝ branchSquare z) := by
  rw [(branchSquare_hasFDerivAt z).fderiv]
  apply complexSpace_injective.comp
  exact mul_right_injective₀ (mul_ne_zero (by norm_num : (2 : ℂ) ≠ 0) hz)

private def roundLoop (t : ℝ) : ℂ :=
  ⟨Real.cos (2 * Real.pi * t), Real.sin (2 * Real.pi * t)⟩

private theorem roundLoop_smooth : ContDiff ℝ ∞ roundLoop := by
  change ContDiff ℝ ∞ (fun t : ℝ => Complex.equivRealProdCLM.symm
    (Real.cos (2 * Real.pi * t), Real.sin (2 * Real.pi * t)))
  exact Complex.equivRealProdCLM.symm.contDiff.comp
    ((Real.contDiff_cos.comp (contDiff_const.mul contDiff_id)).prodMk
      (Real.contDiff_sin.comp (contDiff_const.mul contDiff_id)))

private theorem roundLoop_norm (t : ℝ) : ‖roundLoop t‖ = 1 := by
  rw [← sq_eq_sq₀ (norm_nonneg _) (by norm_num : (0 : ℝ) ≤ 1), Complex.sq_norm, Complex.normSq_apply]
  simpa [roundLoop, pow_two, add_comm] using Real.sin_sq_add_cos_sq (2 * Real.pi * t)

private theorem roundLoop_closed : roundLoop 0 = roundLoop 1 := by
  apply Complex.ext <;> simp [roundLoop, Real.cos_two_pi, Real.sin_two_pi]

private def quatPair (L : ℂ →L[ℝ] Space) : ℍ[ℝ] × ℍ[ℝ] :=
  (spaceQuat (L 1), spaceQuat (L Complex.I))

private theorem quatPair_frame {L : ℂ →L[ℝ] Space} (hL : Function.Injective L) :
    quatPair L ∈ FrameDomain := by
  refine ⟨rfl, rfl, ?_, ?_⟩
  · change spaceQuat (L 1) ≠ 0
    intro h
    apply (one_ne_zero : (1 : ℂ) ≠ 0)
    apply hL
    apply spaceQuat_injective
    simpa using h
  · intro a ha
    change spaceQuat (L Complex.I) = a • spaceQuat (L 1) at ha
    have he := hL (spaceQuat_injective (show spaceQuat (L Complex.I) = spaceQuat (L (a • 1)) by
      simpa only [map_smul] using ha))
    have hi := congrArg Complex.im he
    simpa using hi

private theorem quatPair_rotating {r : ℝ} (hr : 0 < r) (t : Interval) :
    quatPair ((2 * r)⁻¹ • fderiv ℝ branchSquare (r • roundLoop t)) = spin (halfTurn t) := by
  rw [spin_halfTurn, (branchSquare_hasFDerivAt _).fderiv]
  have hs (z : ℂ) : (2 * r)⁻¹ • ((2 : ℂ) * (r • roundLoop t) * z) = roundLoop t * z := by
    simp only [Complex.real_smul]
    have h : (↑((2 * r)⁻¹) : ℂ) * (2 * (r : ℂ)) = 1 := by
      exact_mod_cast (inv_mul_cancel₀ (show 2 * r ≠ 0 by positivity))
    calc
      _ = ((↑((2 * r)⁻¹) : ℂ) * (2 * (r : ℂ))) * (roundLoop t * z) := by ring
      _ = _ := by rw [h, one_mul]
  have he (z : ℂ) : ((2 * r)⁻¹ • (complexSpace ∘L
      ContinuousLinearMap.mul ℝ ℂ (2 * (r • roundLoop t)))) z = complexSpace (roundLoop t * z) := by
    simp only [ContinuousLinearMap.smul_apply, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.mul_apply', ← map_smul, hs]
  apply Prod.ext
  · change spaceQuat (((2 * r)⁻¹ • (complexSpace ∘L
          ContinuousLinearMap.mul ℝ ℂ (2 * (r • roundLoop t)))) 1) = _
    rw [he, mul_one]
    apply Quaternion.ext <;>
      simp only [Quaternion.re_add, Quaternion.imI_add, Quaternion.imJ_add,
        Quaternion.imK_add, Quaternion.re_smul, Quaternion.imI_smul, Quaternion.imJ_smul,
        Quaternion.imK_smul] <;> simp [spaceQuat_apply, spaceQuatFun, complexSpace, roundLoop, qi, qj]
  · change spaceQuat (((2 * r)⁻¹ • (complexSpace ∘L
          ContinuousLinearMap.mul ℝ ℂ (2 * (r • roundLoop t)))) Complex.I) = _
    rw [he]
    apply Quaternion.ext <;>
      simp only [Quaternion.re_add, Quaternion.imI_add, Quaternion.imJ_add,
        Quaternion.imK_add, Quaternion.re_smul, Quaternion.imI_smul, Quaternion.imJ_smul,
        Quaternion.imK_smul] <;> simp [spaceQuat_apply, spaceQuatFun, complexSpace, roundLoop, qi, qj,
          Complex.mul_re, Complex.mul_im]

private theorem uniform_open_zero {X E : Type*} [TopologicalSpace X] [CompactSpace X]
    [NormedAddCommGroup E] {O : Set (X × E)} (hO : IsOpen O) (h₀ : ∀ x, (x, 0) ∈ O) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ x (e : E), ‖e‖ < δ → (x, e) ∈ O := by
  obtain ⟨U, W, _, hW, hU, hw, hs⟩ :=
    generalized_tube_lemma (isCompact_univ (X := X)) (isCompact_singleton (x := (0 : E)))
      hO (by rintro ⟨x,e⟩ ⟨_, he⟩; change e = 0 at he; subst e; exact h₀ x)
  obtain ⟨r, hr, hsub⟩ := Metric.isOpen_iff.mp hW 0 (hw rfl)
  exact ⟨r, hr, fun x e he => hs ⟨hU (mem_univ x), hsub (by simpa [Metric.mem_ball] using he)⟩⟩

private def clmFromPair (w : Space × Space) : Plane →L[ℝ] Space :=
  (EuclideanSpace.proj 0).smulRight w.1 + (EuclideanSpace.proj 1).smulRight w.2

private theorem clmFromPair_apply (w : Space × Space) (v : Plane) :
    clmFromPair w v = v 0 • w.1 + v 1 • w.2 := rfl

private theorem clmFromPair_columns (L : Plane →L[ℝ] Space) :
    clmFromPair (L (PiLp.single 2 0 1), L (PiLp.single 2 1 1)) = L := by
  ext v : 1
  rw [clmFromPair_apply, ← map_smul, ← map_smul, ← map_add, ← plane_decompose]

private theorem clmFromPair_continuous : Continuous clmFromPair := by
  exact ((ContinuousLinearMap.smulRightL ℝ Plane Space (EuclideanSpace.proj 0)).continuous.comp
    continuous_fst).add ((ContinuousLinearMap.smulRightL ℝ Plane Space
      (EuclideanSpace.proj 1)).continuous.comp continuous_snd)

private def homotopy_of_frames {α β : C(Interval, QuaternionFrame)}
    (F : Interval × Interval → ℍ[ℝ] × ℍ[ℝ]) (hF : Continuous F)
    (hframe : ∀ st, F st ∈ FrameDomain)
    (hzero : ∀ t, F (0,t) = (α t).val)
    (hone : ∀ t, F (1,t) = (β t).val)
    (hloop : ∀ s, F (s,0) = F (s,1)) :
    ContinuousMap.HomotopyWith α β ClosedLoop where
  toHomotopy :=
    { toFun := fun st => ⟨F st, hframe st⟩
      continuous_toFun := hF.subtype_mk _
      map_zero_left := fun t => Subtype.ext (hzero t)
      map_one_left := fun t => Subtype.ext (hone t) }
  prop' s := Subtype.ext (hloop s)

private theorem spin_halfTurn_mem (t : Interval) : spin (halfTurn t) ∈ frameSet := by
  have hp : (spin (halfTurn t)).1.re = 0 ∧ (spin (halfTurn t)).2.re = 0 := by
    rw [spin_halfTurn]
    simp only [Quaternion.re_add, Quaternion.re_smul]
    simp [qi, qj]
  have hnorm (a : ℍ[ℝ]) : ‖(halfTurn t).val * a * star (halfTurn t).val‖ = ‖a‖ := by
    rw [norm_mul, norm_mul, Quaternion.norm_star, (halfTurn t).property, one_mul, mul_one]
  refine ⟨hp.1, hp.2, (hnorm qi).trans qi_unit, (hnorm qj).trans qj_unit, ?_⟩
  let q := halfTurn t
  have hm (a b : ℍ[ℝ]) :
      (q.val * a * star q.val) * (q.val * b * star q.val) = q.val * (a * b) * star q.val := by
    calc
      _ = q.val * a * (star q.val * q.val) * b * star q.val := by noncomm_ring
      _ = _ := by rw [unit_star_left, mul_one, mul_assoc q.val a b]
  change (q.val * qi * star q.val) * (q.val * qj * star q.val) = _
  rw [hm, show (spin q).2 * (spin q).1 = q.val * (qj * qi) * star q.val from hm qj qi,
    qi_qj_anticommute, mul_neg, neg_mul]


private theorem contraction_of_spin_frames
    {S : Interval → ℍ[ℝ] × ℍ[ℝ]} {G : Interval × Interval → ℍ[ℝ] × ℍ[ℝ]}
    (cS : Continuous S) (cG : Continuous G)
    (hS : ∀ t, S t ∈ FrameDomain) (hG : ∀ st, G st ∈ FrameDomain)
    (hspin : ∀ t, S t = spin (halfTurn t))
    (hSloop : S 0 = S 1) (hGloop : ∀ s, G (s,0) = G (s,1))
    (hGpoint : ∀ t, G (1,t) = G (1,0))
    (hinterp : ∀ t s : Interval, S t + s.val • (G (0,t) - S t) ∈ FrameDomain) : False := by
  let α : C(Interval, QuaternionFrame) := ⟨fun t => ⟨S t, hS t⟩, cS.subtype_mk _⟩
  let β : C(Interval, QuaternionFrame) :=
    ⟨fun t => ⟨G (0,t), hG _⟩, (cG.comp (continuous_const.prodMk continuous_id)).subtype_mk _⟩
  let κ : C(Interval, QuaternionFrame) := ⟨fun _ => ⟨G (1,0), hG _⟩, continuous_const⟩
  let F (st : Interval × Interval) := S st.2 + st.1.val • (G (0,st.2) - S st.2)
  have hF : ∀ st, F st ∈ FrameDomain := fun st => hinterp st.2 st.1
  let H₁ : ContinuousMap.HomotopyWith α β ClosedLoop := homotopy_of_frames (α := α) (β := β) F
    ((cS.comp continuous_snd).add ((continuous_subtype_val.comp continuous_fst).smul
      ((cG.comp (continuous_const.prodMk continuous_snd)).sub (cS.comp continuous_snd))))
    hF (fun t => by
      change S t + (0 : ℝ) • (G (0,t) - S t) = S t
      rw [zero_smul, add_zero]) (fun t => by
      change S t + (1 : ℝ) • (G (0,t) - S t) = G (0,t)
      rw [one_smul, add_comm, sub_add_cancel])
    (fun s => by
      change S 0 + s.val • (G (0,0) - S 0) = S 1 + s.val • (G (0,1) - S 1)
      rw [hSloop, hGloop])
  let H₂ : ContinuousMap.HomotopyWith β κ ClosedLoop :=
    homotopy_of_frames (α := β) (β := κ) G cG hG (fun _ => rfl) hGpoint hGloop
  exact no_frame_homotopy (α := α) (β := κ) (fun t => by
    change orthFrame (S t) = spin (halfTurn t)
    rw [hspin]
    exact orthFrame_of_mem (spin_halfTurn_mem t)) (fun _ => rfl) (H₁.trans H₂)


set_option maxHeartbeats 450000 in
private theorem local_branch_obstruction {V : Set Plane} {D : Set ℂ} {r : ℝ}
    (hV : IsOpen V) [IsFiniteMeasure (volume.restrict V)] (hD : IsOpen D)
    (hr : 0 < r) (hball : Metric.closedBall (0 : ℂ) r ⊆ D)
    {h : Plane → ℂ} {k : ℂ → Plane} (hh : ContDiffOn ℝ ∞ h V) (hk : ContDiffOn ℝ ∞ k D)
    (hmap : MapsTo k D V) (hinv : ∀ z ∈ D, h (k z) = z)
    {f : Plane → Space} (hf : EqOn f (branchSquare ∘ h) V)
    {g : ℕ → Plane → Space} (hg : ∀ n, ContDiffOn ℝ ∞ (g n) V)
    (hgr : ∀ n x, x ∈ V → Function.Injective (fderiv ℝ (g n) x))
    (hl₁ : ∀ i, ConvergesL2 V (partialCoord i f) (fun n => partialCoord i (g n)))
    (hl₂ : ∀ i j, ConvergesL2 V (partialCoord j (partialCoord i f))
      (fun n => partialCoord j (partialCoord i (g n)))) : False := by
  let R (t : ℝ) : ℂ := r • roundLoop t
  have hR (t : ℝ) : R t ∈ D := hball (by
    simpa [Metric.mem_closedBall, R, dist_zero_right, norm_smul, roundLoop_norm,
      Real.norm_eq_abs, abs_of_pos hr])
  have hRclosed : R 0 = R 1 := congrArg (fun z : ℂ => r • z) roundLoop_closed
  let Z (st : Interval × Interval) : ℂ := (1 - st.1.val) • R st.2
  have hZ (st : Interval × Interval) : Z st ∈ D := hball (by
    have hs := st.1.property
    rw [Metric.mem_closedBall, dist_zero_right]
    change ‖(1 - st.1.val) • (r • roundLoop st.2)‖ ≤ r
    rw [norm_smul, norm_smul, roundLoop_norm, Real.norm_eq_abs, Real.norm_eq_abs,
      abs_of_pos hr, abs_of_nonneg (sub_nonneg.mpr hs.2), mul_one]
    exact mul_le_of_le_one_left hr.le (by linarith [hs.1]))
  have cR : Continuous R := roundLoop_smooth.continuous.const_smul r
  have cZ : Continuous Z :=
    (continuous_const.sub (continuous_subtype_val.comp continuous_fst)).smul
      (cR.comp (continuous_subtype_val.comp continuous_snd))
  let γ : ℝ → Plane := k ∘ R
  have hγ : ContDiff ℝ ∞ γ := contDiffOn_univ.mp
    (hk.comp (roundLoop_smooth.const_smul r).contDiffOn (fun t _ => hR t))
  let Γ (st : Interval × Interval) : Plane := k (Z st)
  have cΓ : Continuous Γ := hk.continuousOn.comp_continuous cZ hZ
  have hΓ (st : Interval × Interval) : Γ st ∈ V := hmap (hZ st)
  have hΓ0 (t : Interval) : Γ (0,t) = γ t := by simp [Γ, Z, γ]
  have hdK (z : ℂ) (hz : z ∈ D) : DifferentiableAt ℝ k z :=
    ((hk z hz).contDiffAt (hD.mem_nhds hz)).differentiableAt (by simp)
  have hdH (x : Plane) (hx : x ∈ V) : DifferentiableAt ℝ h x :=
    ((hh x hx).contDiffAt (hV.mem_nhds hx)).differentiableAt (by simp)
  have hfs : ContDiffOn ℝ ∞ f V :=
    (branchSquare_smooth.comp_contDiffOn hh).congr hf
  have hfd (z : ℂ) (hz : z ∈ D) :
      fderiv ℝ f (k z) ∘L fderiv ℝ k z = fderiv ℝ branchSquare z := by
    rw [← fderiv_comp z (((hfs (k z) (hmap hz)).contDiffAt (hV.mem_nhds (hmap hz))).differentiableAt (by simp)) (hdK z hz)]
    apply Filter.EventuallyEq.fderiv_eq
    filter_upwards [hD.mem_nhds hz] with w hw
    exact (hf (hmap hw)).trans (congrArg branchSquare (hinv w hw))
  have hkr (z : ℂ) (hz : z ∈ D) : Function.Injective (fderiv ℝ k z) := by
    have he : fderiv ℝ (h ∘ k) z = fderiv ℝ (id : ℂ → ℂ) z := by
      apply Filter.EventuallyEq.fderiv_eq
      filter_upwards [hD.mem_nhds hz] with w hw
      exact hinv w hw
    rw [fderiv_comp z (hdH (k z) (hmap hz)) (hdK z hz), fderiv_id] at he
    intro a b hab
    have eq := congrArg (fderiv ℝ h (k z)) hab
    change (fderiv ℝ h (k z) ∘L fderiv ℝ k z) a =
      (fderiv ℝ h (k z) ∘L fderiv ℝ k z) b at eq
    simpa only [he, ContinuousLinearMap.id_apply] using eq
  have cQ : Continuous quatPair :=
    (spaceQuat.continuous.comp (continuous_id.clm_apply continuous_const)).prodMk
      (spaceQuat.continuous.comp (continuous_id.clm_apply continuous_const))
  let S (t : Interval) := spin (halfTurn t)
  have cS : Continuous S := continuous_spin.comp continuous_halfTurn
  have hS (t : Interval) : S t ∈ FrameDomain :=
    frameSet_subset_domain (spin_halfTurn_mem t)
  have hSloop : S 0 = S 1 := by
    change spin (halfTurn 0) = spin (halfTurn 1)
    rw [← quatPair_rotating hr 0, ← quatPair_rotating hr 1]
    exact congrArg (fun z => quatPair ((2*r)⁻¹ • fderiv ℝ branchSquare z)) hRclosed
  obtain ⟨ε, hε, hinterp⟩ := pure_frame_in_neighborhood (isCompact_range cS)
    (range_subset_iff.mpr hS)
  let P (p : Interval × (Plane × (Space × Space))) :=
    quatPair (((2*r)⁻¹ • (fderiv ℝ f (p.2.1 + γ p.1) + clmFromPair p.2.2)) ∘L
      fderiv ℝ k (R p.1))
  have cX : Continuous (fun p : Interval × (Plane × (Space × Space)) => p.2.1 + γ p.1) :=
    (continuous_fst.comp continuous_snd).add (hγ.continuous.comp (continuous_subtype_val.comp continuous_fst))
  let W := (fun p : Interval × (Plane × (Space × Space)) => p.2.1 + γ p.1) ⁻¹' V
  have hW : IsOpen W := hV.preimage cX
  have cP : ContinuousOn P W := by
    have c₁ := (hfs.continuousOn_fderiv_of_isOpen hV (by simp)).comp
      cX.continuousOn (show MapsTo _ W V from fun _ hw => hw)
    have c₂ : Continuous (fun p : Interval × (Plane × (Space × Space)) => fderiv ℝ k (R p.1)) :=
      (hk.continuousOn_fderiv_of_isOpen hD (by simp)).comp_continuous
        (cR.comp (continuous_subtype_val.comp continuous_fst)) (fun p => hR p.1)
    exact cQ.comp_continuousOn
      (((c₁.add (clmFromPair_continuous.comp
        (continuous_snd.comp continuous_snd)).continuousOn).const_smul ((2*r)⁻¹)).clm_comp c₂.continuousOn)
  have hP0 (t : Interval) : P (t,0) = S t := by
    change quatPair (((2*r)⁻¹ • (fderiv ℝ f (0 + k (R t)) + clmFromPair (0,0))) ∘L
      fderiv ℝ k (R t)) = S t
    have hzero : clmFromPair (0,0) = 0 := by ext v : 1; simp [clmFromPair_apply]
    rw [zero_add, hzero, add_zero, ContinuousLinearMap.smul_comp, hfd _ (hR _)]
    exact quatPair_rotating hr t
  let O := W ∩ {p | ‖P p - S p.1‖ < ε}
  have hO : IsOpen O := by
    exact ((cP.sub (cS.comp continuous_fst).continuousOn).norm.isOpen_inter_preimage
      hW isOpen_Iio)
  obtain ⟨δ, hδ, hclose⟩ := uniform_open_zero hO (fun t => by
    refine ⟨?_, ?_⟩
    · change (0 : Plane) + k (R t) ∈ V
      rw [zero_add]
      exact hmap (hR t)
    · change ‖P (t,0) - S t‖ < ε
      simpa [hP0] using hε)
  let T := {p : (Interval × Interval) × Plane | p.2 + Γ p.1 ∈ V}
  have hT : IsOpen T := hV.preimage (continuous_snd.add (cΓ.comp continuous_fst))
  obtain ⟨δ', hδ', hins⟩ := uniform_open_zero hT (fun st => by
    change (0 : Plane) + Γ st ∈ V
    simpa using hΓ st)
  let η : ℝ := min δ δ'
  have hη : 0 < η := lt_min hδ hδ'
  let B := Metric.ball (0 : Plane) η
  have hB (c : Plane) (hc : c ∈ B) (st : Interval × Interval) : c + Γ st ∈ V :=
    hins st c ((by simpa [B, Metric.mem_ball] using hc : ‖c‖ < η).trans_le (min_le_right _ _))
  let u (n : ℕ) (i : Fin 2) := fun x => partialCoord i (g n) x - partialCoord i f x
  have hu (n : ℕ) (i : Fin 2) : ContDiffOn ℝ ∞ (u n i) V :=
    (contDiffOn_partialCoord hV (hg n) i).sub (contDiffOn_partialCoord hV hfs i)
  have hu₁ (i : Fin 2) : ConvergesL2 V 0 (fun n => u n i) := by
    simpa [ConvergesL2, u] using hl₁ i
  have hu₂ (i j : Fin 2) : ConvergesL2 V 0 (fun n => partialCoord j (u n i)) := by
    have hh₂ := hl₂ i j
    unfold ConvergesL2 at hh₂ ⊢
    convert hh₂ using 1
    funext n
    apply eLpNorm_congr_ae
    filter_upwards [ae_restrict_mem hV.measurableSet] with x hx
    have hd (w : Plane → Space) (hw : ContDiffOn ℝ ∞ w V) :
        DifferentiableAt ℝ (partialCoord i w) x :=
      (((contDiffOn_partialCoord hV hw i) x hx).contDiffAt (hV.mem_nhds hx)).differentiableAt (by simp)
    simp only [Pi.zero_apply, sub_zero, partialCoord, u]
    change (fderiv ℝ (fun y => partialCoord i (g n) y - partialCoord i f y) x)
        (PiLp.single 2 j 1) =
      (fderiv ℝ (partialCoord i (g n)) x) (PiLp.single 2 j 1) -
        (fderiv ℝ (partialCoord i f) x) (PiLp.single 2 j 1)
    rw [fderiv_fun_sub (hd (g n) (hg n)) (hd f hfs)]
    rfl
  obtain ⟨K, hK⟩ := (isCompact_Icc.image (hγ.continuous_deriv (by simp)).norm).bddAbove
  let K' : ℝ≥0 := ⟨max K 0, le_max_right _ _⟩
  have hspeed (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) : ‖deriv γ t‖ₑ ≤ K' := by
    have hb : ‖deriv γ t‖ ≤ (K' : ℝ) := (hK ⟨t, ht, rfl⟩).trans (le_max_left _ _)
    exact_mod_cast hb
  let e : ℝ≥0 := ⟨η, hη.le⟩
  have he : 0 < e := hη
  obtain ⟨n, c, hc, herr⟩ := shifted_trace_of_L2 hV Metric.isOpen_ball.measurableSet
    (Metric.measure_ball_pos volume 0 hη) (hγ.of_le (by simp)) hspeed
    (fun c hc t ht => by simpa only [hΓ0] using hB c hc (0, ⟨t, ht⟩)) hu hu₁ hu₂ he
  let G (st : Interval × Interval) :=
    quatPair (((2*r)⁻¹ • fderiv ℝ (g n) (c + Γ st)) ∘L fderiv ℝ k (Z st))
  have cG : Continuous G := by
    have cg : Continuous (fun st => fderiv ℝ (g n) (c + Γ st)) :=
      ((hg n).continuousOn_fderiv_of_isOpen hV (by simp)).comp_continuous
        (continuous_const.add cΓ) (hB c hc)
    exact cQ.comp ((cg.const_smul ((2*r)⁻¹)).clm_comp
      ((hk.continuousOn_fderiv_of_isOpen hD (by simp)).comp_continuous cZ hZ))
  have hG (st : Interval × Interval) : G st ∈ FrameDomain := by
    apply quatPair_frame
    exact ((smul_right_injective Space (inv_ne_zero (show 2*r ≠ 0 by positivity))).comp
      (hgr n _ (hB c hc st))).comp (hkr _ (hZ st))
  have hGloop (s : Interval) : G (s,0) = G (s,1) := by
    have he : Z (s,0) = Z (s,1) := congrArg (fun z : ℂ => (1 - s.val) • z) hRclosed
    simp only [G, Γ, he]
  have hGpoint (t : Interval) : G (1,t) = G (1,0) := by
    have hz (v : Interval) : Z (1,v) = 0 := by simp [Z]
    simp only [G, Γ, hz]
  have hnear (t : Interval) : ‖G (0,t) - S t‖ < ε := by
    let x := c + γ t
    let w := (u n 0 x, u n 1 x)
    have hn (i : Fin 2) : ‖u n i x‖ < η := by
      have h := herr i t.val t.property
      exact_mod_cast h
    have hsmall : ‖(c,w)‖ < δ := by
      rw [Prod.norm_def, max_lt_iff, Prod.norm_def, max_lt_iff]
      exact ⟨(by simpa [B, Metric.mem_ball] using hc : ‖c‖ < η).trans_le (min_le_left _ _),
        (hn 0).trans_le (min_le_left _ _), (hn 1).trans_le (min_le_left _ _)⟩
    have hp : ‖P (t,c,w) - S t‖ < ε := (hclose t (c,w) hsmall).2
    have hw : clmFromPair w = fderiv ℝ (g n) x - fderiv ℝ f x := by
      exact clmFromPair_columns (fderiv ℝ (g n) x - fderiv ℝ f x)
    have hEq : P (t,c,w) = G (0,t) := by
      have hZ0 (t : Interval) : Z (0,t) = R t := by simp [Z]
      simp only [P, hw, G, hΓ0, x, add_sub_cancel, hZ0]
    rwa [hEq] at hp
  apply contraction_of_spin_frames cS cG hS hG (fun _ => rfl) hSloop hGloop hGpoint
  intro t s
  exact hinterp (S t) (G (0,t)) (mem_range_self t) (hG (0,t)).1 (hG (0,t)).2.1 (hnear t) s

private def cylinderCenter : Cylinder := (⟨1 / 2, by constructor <;> norm_num⟩, 1)

private theorem cylinderCenter_interior :
    (surfaceChart cylinderCenter) cylinderCenter ∈ interior (range (𝓡∂ 2)) := by
  change (extChartAt (𝓡∂ 2) cylinderCenter) cylinderCenter ∈ _
  have he := transported_extChart (I := Iprod) (J := 𝓡∂ 2) halfProdHomeo halfProdLin
    (fun _ => rfl) cylinderCenter
  rw [interior_range_modelWithCornersEuclideanHalfSpace, he, mem_setOf_eq, halfProdLin_zero,
    extChartAt_prod]
  change 0 < extChartAt (𝓡∂ 1) cylinderCenter.1 cylinderCenter.1 0
  have hp : (0 : ℝ) < cylinderCenter.1.val ∧ cylinderCenter.1.val < 1 := by
    change 0 < (1 : ℝ) / 2 ∧ (1 : ℝ) / 2 < 1
    norm_num
  rw [extChartAt, Icc_chartedSpaceChartAt_of_le_top hp.2]
  exact IccLeftChart_extend_interior_pos hp

private def centeredAnnular (p : Cylinder) : ℂ := annular p - annular cylinderCenter

private theorem centeredAnnular_smooth : ContMDiff (𝓡∂ 2) (𝓘(ℝ, ℂ)) ∞ centeredAnnular :=
  annularSmooth.sub contMDiff_const

private theorem centeredAnnular_rank (p : Cylinder) :
    Function.Injective (mfderiv (𝓡∂ 2) (𝓘(ℝ, ℂ)) centeredAnnular p) := by
  change Function.Injective (mfderiv (𝓡∂ 2) (𝓘(ℝ, ℂ))
    (annular - fun _ : Cylinder => annular cylinderCenter) p)
  rw [mfderiv_sub (annularSmooth.mdifferentiable (by simp) p) mdifferentiableAt_const,
    mfderiv_const]
  let A : Plane →L[ℝ] ℂ := mfderiv (𝓡∂ 2) (𝓘(ℝ, ℂ)) annular p
  change Function.Injective ⇑(A - (0 : Plane →L[ℝ] ℂ))
  rw [sub_zero]
  exact annularRank p

private def cylinderBranch : Cylinder → Space := branchSquare ∘ centeredAnnular

private theorem cylinderBranch_smooth : ContMDiff (𝓡∂ 2) (𝓘(ℝ, Space)) ∞ cylinderBranch :=
  branchSquare_smooth.contMDiff.comp centeredAnnular_smooth

private theorem cylinderBranch_fullRank : W22FullRank cylinderBranch := by
  apply smooth_full_rank_off_finite (finite_singleton cylinderCenter) cylinderBranch_smooth
  intro p hp
  have hz : centeredAnnular p ≠ 0 := fun h => hp (mem_singleton_iff.mpr
    (annular_injective (sub_eq_zero.mp h)))
  unfold cylinderBranch
  rw [mfderiv_comp p (branchSquare_smooth.contMDiff.mdifferentiable (by simp) _)
    (centeredAnnular_smooth.mdifferentiable (by simp) p), mfderiv_eq_fderiv]
  exact (branchSquare_rank hz).comp (centeredAnnular_rank p)

private theorem cylinder_oriented : Oriented (M := Cylinder) := by
  have hc : ContMDiff (𝓘(ℝ, ℂ)) (𝓘(ℝ, Plane)) ∞ (complexPlane : ℂ → Plane) :=
    complexPlane.contDiff.contMDiff
  apply orientation_of_planar_immersion (f := complexPlane ∘ annular) (hc.comp annularSmooth)
  intro p
  rw [mfderiv_comp p (hc.mdifferentiable (by simp) (annular p))
    (annularSmooth.mdifferentiable (by simp) p), mfderiv_eq_fderiv]
  let A : Plane →L[ℝ] ℂ := mfderiv (𝓡∂ 2) (𝓘(ℝ, ℂ)) annular p
  change Function.Injective ((fderiv ℝ (complexPlane : ℂ → Plane) (annular p)) ∘L A)
  have hL : fderiv ℝ (complexPlane : ℂ → Plane) (annular p) =
      complexPlane.toContinuousLinearMap := complexPlane.toContinuousLinearMap.fderiv
  rw [hL]
  exact complexPlane.injective.comp (annularRank p)

private def planeComplexEquiv {A : Plane →L[ℝ] ℂ} (hA : Function.Injective A) : Plane ≃L[ℝ] ℂ :=
  ContinuousLinearEquiv.ofBijective A (LinearMap.ker_eq_bot.mpr hA)
    (LinearMap.range_eq_top.mpr ((LinearMap.injective_iff_surjective_of_finrank_eq_finrank
      (show Module.finrank ℝ Plane = Module.finrank ℝ ℂ by
        rw [finrank_euclideanSpace_fin, Complex.finrank_real_complex])).mp hA))

private theorem localInverse_on_open {V : Set Plane} (hV : IsOpen V) {x : Plane} (hx : x ∈ V)
    {h : Plane → ℂ} (hh : ContDiffOn ℝ ∞ h V) (hzero : h x = 0)
    (hrank : ∀ z ∈ V, Function.Injective (fderiv ℝ h z)) :
    ∃ (D : Set ℂ) (r : ℝ) (k : ℂ → Plane),
      IsOpen D ∧ 0 < r ∧ Metric.closedBall 0 r ⊆ D ∧ ContDiffOn ℝ ∞ k D ∧
        MapsTo k D V ∧ ∀ z ∈ D, h (k z) = z := by
  have hc (z : Plane) (hz : z ∈ V) : ContDiffAt ℝ ∞ h z :=
    (hh z hz).contDiffAt (hV.mem_nhds hz)
  have hd (z : Plane) (hz : z ∈ V) :
      HasFDerivAt h (planeComplexEquiv (hrank z hz) : Plane →L[ℝ] ℂ) z :=
    ((hc z hz).differentiableAt (by simp)).hasFDerivAt
  let e := (hc x hx).toOpenPartialHomeomorph h (hd x hx) (by simp)
  have hs : x ∈ e.source := (hc x hx).mem_toOpenPartialHomeomorph_source (hd x hx) (by simp)
  have ht : (0 : ℂ) ∈ e.target := hzero ▸ e.map_source hs
  let D := e.target ∩ (e.symm ⁻¹' V)
  have hD : IsOpen D := e.symm.continuousOn.isOpen_inter_preimage e.open_target hV
  have hkinv : e.symm (h x) = x := e.left_inv hs
  have h0 : (0 : ℂ) ∈ D := ⟨ht, by
    change e.symm 0 ∈ V
    rw [← hzero, hkinv]
    exact hx⟩
  obtain ⟨R, hR, hsub⟩ := Metric.isOpen_iff.mp hD 0 h0
  refine ⟨D, R / 2, e.symm, hD, by positivity,
    (Metric.closedBall_subset_ball (by linarith)).trans hsub, ?_, fun _ hz => hz.2,
    fun z hz => e.right_inv hz.1⟩
  intro z hz
  exact (e.contDiffAt_symm hz.1 (hd _ hz.2) (hc _ hz.2)).contDiffWithinAt

private theorem cylinderBranch_no_approximation
    {g : ℕ → Cylinder → Space}
    (hg : ∀ n, ContMDiff (𝓡∂ 2) (𝓘(ℝ, Space)) ∞ (g n) ∧
      ∀ p, Function.Injective (mfderiv (𝓡∂ 2) (𝓘(ℝ, Space)) (g n) p))
    (hconv : ConvergesW22 cylinderBranch g) : False := by
  let p := cylinderCenter
  let e := surfaceChart p
  have hp : p ∈ e.source := mem_extChartAt_source p
  have hN : e.source ∈ 𝓝 p := extChartAt_source_mem_nhds (I := 𝓡∂ 2) p
  obtain ⟨U, hU, hpu, hcl⟩ := (isCompact_singleton (x := p)).exists_isOpen_closure_subset
    (show e.source ∈ 𝓝ˢ ({p} : Set Cylinder) from by rwa [nhdsSet_singleton])
  have hpatch : IsChartPatch p U := ⟨hU, hcl⟩
  let V := coordinateDomain p U
  have hV : IsOpen V := isOpen_interior
  have hvp : e p ∈ V := mem_interior_iff_mem_nhds.mpr
    (extChartAt_image_nhds_mem_nhds_of_mem_interior_range hp cylinderCenter_interior
      (hU.mem_nhds (hpu rfl)))
  have hsub : V ⊆ interior e.target :=
    interior_mono ((image_mono (subset_closure.trans hcl)).trans e.image_source_subset)
  have hcpt : IsCompact (e '' closure U) :=
    isClosed_closure.isCompact.image_of_continuousOn ((continuousOn_extChartAt p).mono hcl)
  haveI : IsFiniteMeasure (volume.restrict V) := isFiniteMeasure_restrict.mpr
    (ne_of_lt ((measure_mono (interior_subset.trans (image_mono subset_closure))).trans_lt
      hcpt.measure_lt_top))
  let h := centeredAnnular ∘ e.symm
  have hh : ContDiffOn ℝ ∞ h V :=
    (contDiffOn_chart_target centeredAnnular_smooth p).mono (hsub.trans interior_subset)
  have hrank (z : Plane) (hz : z ∈ V) : Function.Injective (fderiv ℝ h z) :=
    chart_fderiv_injective centeredAnnular_smooth p (hsub hz) (centeredAnnular_rank _)
  have hzero : h (e p) = 0 := by
    change centeredAnnular (e.symm (e p)) = 0
    rw [e.left_inv hp]
    exact sub_self _
  obtain ⟨D, r, k, hD, hr, hb, hk, hmap, hinv⟩ := localInverse_on_open hV hvp hh hzero hrank
  have hconv' := converges_classical_partials cylinderBranch_smooth (fun n => (hg n).1)
    hconv p U hpatch
  exact local_branch_obstruction (f := cylinderBranch ∘ e.symm)
    (g := fun n => g n ∘ e.symm) hV hD hr hb hh hk hmap hinv
    (fun _ _ => rfl)
    (fun n => (contDiffOn_chart_target (hg n).1 p).mono (hsub.trans interior_subset))
    (fun n z hz => chart_fderiv_injective (hg n).1 p (hsub hz) ((hg n).2 _))
    hconv'.1 hconv'.2



universe u

private def liftDown : ULift.{u} Cylinder ≃ₜ Cylinder := Homeomorph.ulift

private instance : SecondCountableTopology (ULift.{u} Cylinder) :=
  (liftDown : ULift.{u} Cylinder ≃ₜ Cylinder).secondCountableTopology

private instance : T2Space (ULift.{u} Cylinder) := (liftDown : ULift.{u} Cylinder ≃ₜ Cylinder).symm.t2Space

private def liftChart (e : OpenPartialHomeomorph Cylinder (EuclideanHalfSpace 2)) :
    OpenPartialHomeomorph (ULift.{u} Cylinder) (EuclideanHalfSpace 2) :=
  liftDown.toOpenPartialHomeomorph.trans e

private instance : ChartedSpace (EuclideanHalfSpace 2) (ULift.{u} Cylinder) where
  atlas := liftChart '' atlas (EuclideanHalfSpace 2) Cylinder
  chartAt x := liftChart (chartAt (EuclideanHalfSpace 2) x.down)
  mem_chart_source x := by
    simpa [liftChart, mfld_simps, liftDown, Homeomorph.ulift] using
      (mem_chart_source (EuclideanHalfSpace 2) x.down)
  chart_mem_atlas x := ⟨_, chart_mem_atlas _ _, rfl⟩

private instance : IsManifold (𝓡∂ 2) ∞ (ULift.{u} Cylinder) := by
  apply isManifold_of_contDiffOn
  rintro _ _ ⟨e, he, rfl⟩ ⟨e', he', rfl⟩
  have hd := (mem_groupoid_of_pregroupoid.mp
    (StructureGroupoid.compatible (contDiffGroupoid ∞ (𝓡∂ 2)) he he')).1
  change ContDiffOn ℝ ∞ ((𝓡∂ 2) ∘ (liftChart e).symm.trans (liftChart e') ∘ (𝓡∂ 2).symm) _
  change ContDiffOn ℝ ∞ ((𝓡∂ 2) ∘ e.symm.trans e' ∘ (𝓡∂ 2).symm) _ at hd
  apply hd.mono
  intro z hz
  simpa [liftChart, mfld_simps, liftDown, Homeomorph.ulift] using hz

private theorem lift_source {x p : ULift.{u} Cylinder} :
    p ∈ (surfaceChart x).source ↔ p.down ∈ (surfaceChart x.down).source := by
  rw [extChartAt_source, extChartAt_source]
  change p ∈ (liftChart (chartAt (EuclideanHalfSpace 2) x.down)).source ↔ _
  simp [liftChart, mfld_simps, liftDown, Homeomorph.ulift]

private theorem lift_target (x : ULift.{u} Cylinder) :
    (surfaceChart x).target = (surfaceChart x.down).target := by
  rw [extChartAt_target, extChartAt_target]
  change (𝓡∂ 2).symm ⁻¹' (liftChart (chartAt (EuclideanHalfSpace 2) x.down)).target ∩
    range (𝓡∂ 2) = _
  simp [liftChart, mfld_simps, liftDown, Homeomorph.ulift]

private theorem lift_oriented : Oriented (M := ULift.{u} Cylinder) := by
  obtain ⟨s, hs, hval, hpos⟩ := cylinder_oriented
  refine ⟨fun x p => s x.down p.down, ?_, ?_, ?_⟩
  · intro x
    exact (hs x.down).comp liftDown.continuous.continuousOn (fun _ hp => lift_source.mp hp)
  · exact fun x p hp => hval x.down p.down (lift_source.mp hp)
  · intro x y p hx hy hpt
    rw [lift_target] at hpt
    exact hpos x.down y.down p.down (lift_source.mp hx) (lift_source.mp hy) hpt

private theorem lift_patch {x : ULift.{u} Cylinder} {U : Set (ULift.{u} Cylinder)}
    (hU : IsChartPatch x U) : IsChartPatch x.down (liftDown '' U) := by
  refine ⟨liftDown.isOpenMap _ hU.1, ?_⟩
  rw [← liftDown.image_closure]
  rintro _ ⟨p, hp, rfl⟩
  exact lift_source.mp (hU.2 hp)

private theorem lift_domain (x : ULift.{u} Cylinder) (U : Set (ULift.{u} Cylinder)) :
    coordinateDomain x U = coordinateDomain x.down (liftDown '' U) := by
  unfold coordinateDomain
  rw [image_image]
  rfl

private theorem lift_fullRank : W22FullRank (cylinderBranch ∘ (ULift.down : ULift.{u} Cylinder → Cylinder)) := by
  intro x U hU
  rw [lift_domain]
  exact cylinderBranch_fullRank x.down (liftDown '' U) (lift_patch hU)

private theorem lift_smooth_rank {g : ULift.{u} Cylinder → Space}
    (hg : ContMDiff (𝓡∂ 2) (𝓘(ℝ, Space)) ∞ g)
    (hg' : ∀ p, Function.Injective (mfderiv (𝓡∂ 2) (𝓘(ℝ, Space)) g p)) :
    ContMDiff (𝓡∂ 2) (𝓘(ℝ, Space)) ∞ (g ∘ ULift.up) ∧
      ∀ p : Cylinder, Function.Injective (mfderiv (𝓡∂ 2) (𝓘(ℝ, Space)) (g ∘ ULift.up) p) := by
  have h : ContMDiff (𝓡∂ 2) (𝓘(ℝ, Space)) ∞ (g ∘ ULift.up) := by
    intro p
    rw [contMDiffAt_iff_source, contMDiffWithinAt_iff_contDiffWithinAt]
    have h := hg (ULift.up p)
    rw [contMDiffAt_iff_source, contMDiffWithinAt_iff_contDiffWithinAt] at h
    exact h
  refine ⟨h, fun p => ?_⟩
  have h' := (h.mdifferentiable (by simp) p).mfderiv
  have h'' := (hg.mdifferentiable (by simp) (ULift.up p)).mfderiv
  change _ = fderivWithin ℝ ((g ∘ ULift.up) ∘ (surfaceChart p).symm)
    (range (𝓡∂ 2)) ((surfaceChart p) p) at h'
  change _ = fderivWithin ℝ ((g ∘ ULift.up) ∘ (surfaceChart p).symm)
    (range (𝓡∂ 2)) ((surfaceChart p) p) at h''
  rw [h']
  have H := hg' (ULift.up p)
  rwa [h''] at H

private theorem lift_convergence {g : ℕ → ULift.{u} Cylinder → Space}
    (hg : ConvergesW22 (cylinderBranch ∘ ULift.down) g) :
    ConvergesW22 cylinderBranch (fun n => g n ∘ ULift.up) := by
  intro x U hU
  let x' : ULift.{u} Cylinder := ULift.up x
  let U' : Set (ULift.{u} Cylinder) := liftDown ⁻¹' U
  have hpatch : IsChartPatch x' U' := by
    refine ⟨liftDown.continuous.isOpen_preimage _ hU.1, ?_⟩
    have hc : closure U' = liftDown ⁻¹' closure U := (liftDown.preimage_closure _).symm
    rw [hc]
    exact fun p hp => lift_source.mpr (hU.2 hp)
  have hv : coordinateDomain x' U' = coordinateDomain x U := by
    rw [lift_domain, liftDown.surjective.image_preimage]
  have h := hg x' U' hpatch
  dsimp only at h ⊢
  rw [hv] at h
  exact h


end

end OMA.S_mo_344745.Counterexample

open OMA.S_mo_344745.Counterexample in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_344745.main) := by
  intro H
  obtain ⟨g, hg, hc⟩ := H (ULift Cylinder) lift_oriented
    (cylinderBranch ∘ ULift.down) lift_fullRank
  exact cylinderBranch_no_approximation (fun n => lift_smooth_rank (hg n).1 (hg n).2)
    (lift_convergence hc)
