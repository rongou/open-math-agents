import OMAStatements.S_mo_311936

/- Crux. For every integer d ≥ 2, put I = [-1,1] and K = I × I × I^d
in ℝ × ℝ × ℝ^d. For every closed S ⊆ K with dimH S ≤ d - 2, disjoint
from (∂(I × I)) × I^d, and every family of real-valued functions p
and (q_j, r_j) for j ∈ {1, ..., d}, continuously differentiable on an
open neighborhood of K \ S, assume that for every (t₁, t₂, y) ∈ K \ S
we have p(t₁, t₂, y) ≥ 0 and for every j ∈ {1, ..., d} we have
∂_{y_j} p(t₁, t₂, y) = ∂_{t₁} q_j(t₁, t₂, y) + ∂_{t₂} r_j(t₁, t₂, y).
Then the zero extension of p from K \ S has finite Lebesgue integral on K.

The exceptional transverse parameters are the projection of S. Deleting
any one transverse coordinate gives a null projection, so for almost all
pairs of parameters the coordinate-by-coordinate path misses the
exceptional set. Along each segment, integrate the displayed identity
over I × I. Its right side is a boundary integral and is uniformly bounded
because the side faces are compact and disjoint from S. In a complex chart,
apply this to the Fubini–Study form in independent complex directions whose
centered coordinate lines avoid the analytic set away from the center.
-/

open Set Filter MeasureTheory
open scoped BigOperators ENNReal NNReal Manifold ContDiff Topology
open OMA.S_mo_311936

private noncomputable def faceFlux
    (F : (Fin 3 → ℝ) → Fin 3 → ℝ) (a b : Fin 3 → ℝ) (i : Fin 3) (t : ℝ) : ℝ :=
  ∫ x in Icc (a ∘ i.succAbove) (b ∘ i.succAbove), F (i.insertNth t x) i

private theorem bound_slice_difference
    {F : (Fin 3 → ℝ) → Fin 3 → ℝ} {a b : Fin 3 → ℝ} (hab : a ≤ b)
    (hF : ∀ x ∈ Icc a b, DifferentiableAt ℝ F x)
    (hdiv : ∀ x ∈ Icc a b, ∑ i, fderiv ℝ F x (Pi.single i 1) i = 0)
    {C : ℝ} (hC : 0 ≤ C)
    (hside : ∀ (i : Fin 3), i ≠ 0 → ∀ x ∈ Icc a b,
      (x i = a i ∨ x i = b i) → ‖F x i‖ ≤ C) :
    ‖faceFlux F a b 0 (b 0) - faceFlux F a b 0 (a 0)‖ ≤
      2 * C * ((volume : Measure (Fin 2 → ℝ)).real
        (Icc (a ∘ (1 : Fin 3).succAbove) (b ∘ (1 : Fin 3).succAbove)) +
        (volume : Measure (Fin 2 → ℝ)).real
        (Icc (a ∘ (2 : Fin 3).succAbove) (b ∘ (2 : Fin 3).succAbove))) := by
  have hint : IntegrableOn (fun x => ∑ i, fderiv ℝ F x (Pi.single i 1) i) (Icc a b) volume :=
    (integrableOn_congr_fun hdiv measurableSet_Icc).mpr (integrable_zero _ _ _)
  have h := integral_divergence_of_hasFDerivAt_off_countable a b hab F
    (fderiv ℝ F) ∅ countable_empty
    (fun x hx => (hF x hx).continuousAt.continuousWithinAt)
    (fun x hx => (hF x ⟨fun i => (hx.1 i (mem_univ _)).1.le,
      fun i => (hx.1 i (mem_univ _)).2.le⟩).hasFDerivAt) hint
  rw [setIntegral_congr_fun measurableSet_Icc hdiv, integral_zero, Fin.sum_univ_three] at h
  change 0 = (faceFlux F a b 0 (b 0) - faceFlux F a b 0 (a 0)) +
    (faceFlux F a b 1 (b 1) - faceFlux F a b 1 (a 1)) +
    (faceFlux F a b 2 (b 2) - faceFlux F a b 2 (a 2)) at h
  have hbface (i : Fin 3) (hi : i ≠ 0) (t : ℝ) (ht : t = a i ∨ t = b i) :
      ‖faceFlux F a b i t‖ ≤ C * (volume : Measure (Fin 2 → ℝ)).real
        (Icc (a ∘ i.succAbove) (b ∘ i.succAbove)) := by
    have hti : t ∈ Icc (a i) (b i) := by
      rcases ht with rfl | rfl
      · exact left_mem_Icc.2 (hab i)
      · exact right_mem_Icc.2 (hab i)
    apply norm_setIntegral_le_of_norm_le_const isCompact_Icc.measure_lt_top
    intro x hx
    have hmem : i.insertNth t x ∈ Icc a b := by
      constructor <;> intro j
      · refine Fin.succAboveCases i ?_ (fun k => ?_) j
        · simpa using hti.1
        · simpa using hx.1 k
      · refine Fin.succAboveCases i ?_ (fun k => ?_) j
        · simpa using hti.2
        · simpa using hx.2 k
    exact hside i hi _ hmem (by simpa using ht)
  have hdiff (i : Fin 3) (hi : i ≠ 0) :
      ‖faceFlux F a b i (b i) - faceFlux F a b i (a i)‖ ≤
      2 * C * (volume : Measure (Fin 2 → ℝ)).real
        (Icc (a ∘ i.succAbove) (b ∘ i.succAbove)) := by
    calc
      _ ≤ ‖faceFlux F a b i (b i)‖ + ‖faceFlux F a b i (a i)‖ := norm_sub_le _ _
      _ ≤ _ := by
        linarith [hbface i hi (b i) (Or.inr rfl), hbface i hi (a i) (Or.inl rfl)]
  have hh : faceFlux F a b 0 (b 0) - faceFlux F a b 0 (a 0) =
      -((faceFlux F a b 1 (b 1) - faceFlux F a b 1 (a 1)) +
        (faceFlux F a b 2 (b 2) - faceFlux F a b 2 (a 2))) := by linarith
  rw [hh, norm_neg]
  refine (norm_add_le _ _).trans ?_
  linarith [hdiff 1 (by decide), hdiff 2 (by decide)]
private theorem dense_pairs_avoiding {d : ℕ} {S : Set (Fin (d + 1) → ℝ)}
    (hS : IsCompact S) (hdim : dimH S < (d : ℝ≥0∞)) :
    Dense {yz : (Fin (d + 1) → ℝ) × (Fin (d + 1) → ℝ) |
      ∀ (i : Fin (d + 1)) (w : Fin (d + 1) → ℝ),
        (∀ j, w (i.succAbove j) =
          if (i.succAbove j).val < i.val then yz.2 (i.succAbove j) else yz.1 (i.succAbove j)) →
        w ∉ S} := by
  let D (i : Fin (d + 1)) : (Fin (d + 1) → ℝ) →L[ℝ] (Fin d → ℝ) :=
    ContinuousLinearMap.pi fun j => ContinuousLinearMap.proj (i.succAbove j)
  let P (i : Fin (d + 1)) :
      ((Fin (d + 1) → ℝ) × (Fin (d + 1) → ℝ)) →L[ℝ] (Fin d → ℝ) :=
    ContinuousLinearMap.pi fun j =>
      (ContinuousLinearMap.proj (i.succAbove j)).comp
        (if (i.succAbove j).val < i.val then ContinuousLinearMap.snd ℝ _ _
        else ContinuousLinearMap.fst ℝ _ _)
  have hP (i) (yz) (j) : P i yz j =
      if (i.succAbove j).val < i.val then yz.2 (i.succAbove j) else yz.1 (i.succAbove j) := by
    by_cases h : (i.succAbove j).val < i.val
    · simp only [P, ContinuousLinearMap.pi_apply, ContinuousLinearMap.comp_apply, if_pos h]
      rfl
    · simp only [P, ContinuousLinearMap.pi_apply, ContinuousLinearMap.comp_apply, if_neg h]
      rfl
  have hsurj (i) : Function.Surjective (P i) := by
    intro v
    let w := i.insertNth (α := fun _ => ℝ) 0 v
    refine ⟨(w, w), ?_⟩
    ext j
    simp [hP, w]
  let good (i : Fin (d + 1)) :=
    (P i) ⁻¹' (D i '' S)ᶜ
  have hopen (i) : IsOpen (good i) :=
    (hS.image (D i).continuous).isClosed.isOpen_compl.preimage (P i).continuous
  have hdense (i) : Dense (good i) := by
    have hdim' := (D i).lipschitz.dimH_image_le S
    have hdc : Dense (D i '' S)ᶜ := by
      apply dense_compl_of_dimH_lt_finrank
      simpa [Module.finrank_pi] using hdim'.trans_lt hdim
    refine dense_iff_inter_open.2 fun U hU hUne => ?_
    obtain ⟨v, hv, hv'⟩ := hdc.inter_open_nonempty _ ((P i).isOpenMap (hsurj i) U hU)
      (hUne.image (P i))
    obtain ⟨x, hx, rfl⟩ := hv
    exact ⟨x, hx, hv'⟩
  refine (dense_iInter_of_isOpen hopen hdense).mono ?_
  intro yz hyz i w hw hws
  have hyi : P i yz ∉ D i '' S := mem_iInter.1 hyz i
  apply hyi
  refine ⟨w, hws, ?_⟩
  ext j
  exact (hw j).trans (hP i yz j).symm

private theorem bounded_slices {d : ℕ} {S : Set (Fin (d + 1) → ℝ)}
    (hS : IsCompact S) (hdim : dimH S < (d : ℝ≥0∞))
    {a b : Fin (d + 1) → ℝ} (hab : ∀ j, a j < b j)
    {M : (Fin (d + 1) → ℝ) → ℝ}
    (hM : ContinuousOn M ((univ.pi fun j => Ioo (a j) (b j)) \ S))
    {C : ℝ} (hstep : ∀ (i : Fin (d + 1)) (y z : Fin (d + 1) → ℝ),
      y ∈ Icc a b → z ∈ Icc a b →
      (∀ j, y (i.succAbove j) = z (i.succAbove j)) →
      (∀ w, (∀ j, w (i.succAbove j) = y (i.succAbove j)) → w ∉ S) →
      dist (M y) (M z) ≤ C) :
    ∃ B : ℝ, ∀ y ∈ ((univ.pi fun j => Ioo (a j) (b j)) \ S), ‖M y‖ ≤ B := by
  let U := (univ.pi fun j => Ioo (a j) (b j)) \ S
  have hU : IsOpen U := (isOpen_set_pi finite_univ (fun _ _ => isOpen_Ioo)).sdiff hS.isClosed
  have hdim' : dimH S < Module.finrank ℝ (Fin (d + 1) → ℝ) := by
    simpa [Module.finrank_pi] using hdim.trans (by
      exact_mod_cast Nat.lt_succ_self d : (d : ℝ≥0∞) < ↑(d + 1))
  have hU_ne : U.Nonempty := by
    obtain ⟨y, hy, hyS⟩ := (dense_compl_of_dimH_lt_finrank hdim').inter_open_nonempty
      (univ.pi fun j => Ioo (a j) (b j))
      (isOpen_set_pi finite_univ (fun _ _ => isOpen_Ioo))
      ⟨fun j => (a j + b j) / 2, fun j _ => ⟨by linarith [hab j], by linarith [hab j]⟩⟩
    exact ⟨y, hy, hyS⟩
  let P : Set ((Fin (d + 1) → ℝ) × (Fin (d + 1) → ℝ)) :=
    {yz | ∀ (i : Fin (d + 1)) (w : Fin (d + 1) → ℝ),
      (∀ j, w (i.succAbove j) =
        if (i.succAbove j).val < i.val then yz.2 (i.succAbove j) else yz.1 (i.succAbove j)) →
      w ∉ S}
  have hP : Dense P := dense_pairs_avoiding hS hdim
  have hPbound (yz : (Fin (d + 1) → ℝ) × (Fin (d + 1) → ℝ))
      (hyz : yz ∈ P) (hy : yz.1 ∈ Icc a b) (hz : yz.2 ∈ Icc a b) :
      dist (M yz.1) (M yz.2) ≤ (d + 1 : ℕ) * C := by
    let mix (k : ℕ) (j : Fin (d + 1)) :=
      if j.val < k then yz.2 j else yz.1 j
    have hmix (k) : mix k ∈ Icc a b := by
      constructor <;> intro j
      · change a j ≤ if j.val < k then yz.2 j else yz.1 j
        split
        · exact hz.1 j
        · exact hy.1 j
      · change (if j.val < k then yz.2 j else yz.1 j) ≤ b j
        split
        · exact hz.2 j
        · exact hy.2 j
    have hsucc (i : Fin (d + 1)) (j : Fin d) :
        mix i.val (i.succAbove j) = mix (i.val + 1) (i.succAbove j) := by
      have hne : (i.succAbove j).val ≠ i.val := fun h => Fin.succAbove_ne _ _ (Fin.ext h)
      have htl : (i.succAbove j).val < i.val ↔ (i.succAbove j).val < i.val + 1 := by omega
      simp [mix, htl]
    have hb (k : ℕ) (hk : k ≤ d + 1) :
        dist (M (mix 0)) (M (mix k)) ≤ k * C := by
      induction k with
      | zero => simp
      | succ k ih =>
        have hkd : k < d + 1 := by omega
        have hs := hstep ⟨k, hkd⟩ (mix k) (mix (k + 1)) (hmix k) (hmix _)
          (hsucc _) (by exact hyz _)
        calc
          _ ≤ dist (M (mix 0)) (M (mix k)) + dist (M (mix k)) (M (mix (k + 1))) :=
            dist_triangle _ _ _
          _ ≤ (k + 1 : ℕ) * C := by push_cast; linarith [ih hkd.le]
    have h0 : mix 0 = yz.1 := by ext j; simp [mix]
    have h1 : mix (d + 1) = yz.2 := by ext j; simp [mix, j.isLt]
    simpa only [h0, h1] using hb (d + 1) le_rfl
  have hbound (y z) (hy : y ∈ U) (hz : z ∈ U) : dist (M y) (M z) ≤ (d + 1 : ℕ) * C := by
    by_contra! hn
    have hc : ContinuousAt (fun yz => dist (M yz.1) (M yz.2)) (y, z) :=
      ((hM.continuousAt (hU.mem_nhds hy)).comp continuous_fst.continuousAt).dist
        ((hM.continuousAt (hU.mem_nhds hz)).comp continuous_snd.continuousAt)
    have hv : {yz | yz ∈ U ×ˢ U ∧ (d + 1 : ℕ) * C < dist (M yz.1) (M yz.2)} ∈ 𝓝 (y, z) :=
      inter_mem ((hU.prod hU).mem_nhds ⟨hy, hz⟩) (hc.eventually (lt_mem_nhds hn))
    obtain ⟨yz, hyz, ⟨hUyz, hlt⟩⟩ := hP.inter_nhds_nonempty hv
    have hmem (w : Fin (d + 1) → ℝ) (hw : w ∈ U) : w ∈ Icc a b :=
      ⟨fun j => (hw.1 j (mem_univ _)).1.le, fun j => (hw.1 j (mem_univ _)).2.le⟩
    exact hlt.not_ge (hPbound yz hyz (hmem _ hUyz.1) (hmem _ hUyz.2))
  obtain ⟨z, hz⟩ := hU_ne
  refine ⟨‖M z‖ + (d + 1 : ℕ) * C, fun y hy => ?_⟩
  have hyz := hbound y z hy hz
  rw [dist_eq_norm] at hyz
  calc
    ‖M y‖ = ‖M z + (M y - M z)‖ := by rw [add_sub_cancel]
    _ ≤ ‖M z‖ + ‖M y - M z‖ := norm_add_le _ _
    _ ≤ _ := by linarith

private def unitBox (k : ℕ) : Set (Fin k → ℝ) :=
  Icc (fun _ => -1) (fun _ => 1)

private noncomputable def stepLinear {d : ℕ} (i : Fin (d + 1)) :
    (Fin 3 → ℝ) →L[ℝ] (Fin 2 → ℝ) × (Fin (d + 1) → ℝ) :=
  (ContinuousLinearMap.pi fun j => ContinuousLinearMap.proj j.succ).prod
    (ContinuousLinearMap.pi fun j => if j = i then ContinuousLinearMap.proj 0 else 0)

private theorem linear_step_components {d : ℕ} (i : Fin (d + 1))
    (y : Fin (d + 1) → ℝ) (x : Fin 3 → ℝ) :
    stepLinear i x + (0, Function.update y i 0) =
      (fun j => x j.succ, Function.update y i (x 0)) := by
  classical
  apply Prod.ext
  · ext j
    simp [stepLinear]
  · ext j
    change (if j = i then ContinuousLinearMap.proj 0 else 0) x + Function.update y i 0 j =
      Function.update y i (x 0) j
    by_cases h : j = i
    · subst j
      simp
    · simp [h, Function.update_of_ne]

private theorem slice_distance_step {d : ℕ} {A : Set ((Fin 2 → ℝ) × (Fin (d + 1) → ℝ))}
    {p : (Fin 2 → ℝ) × (Fin (d + 1) → ℝ) → ℝ}
    (i : Fin (d + 1)) (F : (Fin 2 → ℝ) × (Fin (d + 1) → ℝ) → Fin 3 → ℝ)
    (hp : ∀ x, F x 0 = p x)
    (hdiff : ∀ x ∈ (unitBox 2 ×ˢ unitBox (d + 1)) \ A, DifferentiableAt ℝ F x)
    (hdiv : ∀ x ∈ (unitBox 2 ×ˢ unitBox (d + 1)) \ A,
      ∑ j, fderiv ℝ F x (stepLinear i (Pi.single j 1)) j = 0)
    {C : ℝ} (hC : 0 ≤ C)
    (hside : ∀ (x) (hx : x ∈ (unitBox 2 ×ˢ unitBox (d + 1)) \ A) (j : Fin 2),
      (x.1 j = -1 ∨ x.1 j = 1) → ‖F x j.succ‖ ≤ C)
    (y z : Fin (d + 1) → ℝ) (hy : y ∈ unitBox (d + 1)) (hz : z ∈ unitBox (d + 1))
    (hyz : ∀ j, y (i.succAbove j) = z (i.succAbove j))
    (hsafe : ∀ w, (∀ j, w (i.succAbove j) = y (i.succAbove j)) → w ∉ Prod.snd '' A) :
    dist (∫ x in unitBox 2, p (x, y)) (∫ x in unitBox 2, p (x, z)) ≤ 16 * C := by
  classical
  let lift (x : Fin 3 → ℝ) := (fun j : Fin 2 => x j.succ, Function.update y i (x 0))
  let lower : Fin 3 → ℝ := Fin.cons (min (y i) (z i)) (fun _ => -1)
  let upper : Fin 3 → ℝ := Fin.cons (max (y i) (z i)) (fun _ => 1)
  have hlu : lower ≤ upper := by
    intro j
    refine Fin.cases ?_ (fun _ => ?_) j
    · simp [lower, upper, min_le_max]
    · norm_num [lower, upper]
  have hlift (x) : HasFDerivAt lift (stepLinear i) x := by
    have heq : lift = fun t => stepLinear i t + (0, Function.update y i 0) :=
      funext fun t => (linear_step_components i y t).symm
    rw [heq]
    exact (stepLinear i).hasFDerivAt.add_const _
  have hmem (x) (hx : x ∈ Icc lower upper) :
      lift x ∈ (unitBox 2 ×ˢ unitBox (d + 1)) \ A := by
    constructor
    · constructor
      · exact ⟨fun j => hx.1 j.succ, fun j => hx.2 j.succ⟩
      · constructor
        · intro j
          change -1 ≤ Function.update y i (x 0) j
          by_cases h : j = i
          · subst j
            rw [Function.update_self]
            exact (le_min (hy.1 i) (hz.1 i)).trans (by simpa [lift, lower] using hx.1 0)
          · simpa [lift, Function.update_of_ne h] using hy.1 j
        · intro j
          change Function.update y i (x 0) j ≤ 1
          by_cases h : j = i
          · subst j
            rw [Function.update_self]
            exact (by simpa [lift, upper] using hx.2 0 : x 0 ≤ max (y i) (z i)).trans
              (max_le (hy.2 i) (hz.2 i))
          · simpa [lift, Function.update_of_ne h] using hy.2 j
    · intro h
      apply hsafe (lift x).2 _ ⟨lift x, h, rfl⟩
      intro j
      simp [lift, Function.update_of_ne (Fin.succAbove_ne _ _)]
  let F' := F ∘ lift
  have hchain (x) (hx : x ∈ Icc lower upper) :
      HasFDerivAt F' ((fderiv ℝ F (lift x)).comp (stepLinear i)) x :=
    (hdiff _ (hmem x hx)).hasFDerivAt.comp x (hlift x)
  have hclosed (x) (hx : x ∈ Icc lower upper) :
      ∑ j, fderiv ℝ F' x (Pi.single j 1) j = 0 := by
    rw [(hchain x hx).fderiv]
    exact hdiv _ (hmem x hx)
  have hbounded (k : Fin 3) (hk : k ≠ 0) (x) (hx : x ∈ Icc lower upper)
      (hface : x k = lower k ∨ x k = upper k) : ‖F' x k‖ ≤ C := by
    revert hk hface
    refine Fin.cases (fun h _ => (h rfl).elim) (fun j _ h => ?_) k
    exact hside _ (hmem x hx) j (by simpa [lift, lower, upper] using h)
  have hf := bound_slice_difference hlu (fun x hx => (hchain x hx).differentiableAt)
    hclosed hC hbounded
  have hvol (k : Fin 3) : (volume : Measure (Fin 2 → ℝ)).real
      (Icc (lower ∘ k.succAbove) (upper ∘ k.succAbove)) ≤ 4 := by
    have hsub : Icc (lower ∘ k.succAbove) (upper ∘ k.succAbove) ⊆ unitBox 2 := by
      have hlow (j : Fin 3) : -1 ≤ lower j := by
        refine Fin.cases ?_ (fun _ => ?_) j
        · exact le_min (hy.1 i) (hz.1 i)
        · exact le_rfl
      have hupp (j : Fin 3) : upper j ≤ 1 := by
        refine Fin.cases ?_ (fun _ => ?_) j
        · exact max_le (hy.2 i) (hz.2 i)
        · exact le_rfl
      exact fun t ht => ⟨fun j => (hlow _).trans (ht.1 j), fun j => (ht.2 j).trans (hupp _)⟩
    have hfinite : (volume : Measure (Fin 2 → ℝ)) (unitBox 2) ≠ ⊤ :=
      isCompact_Icc.measure_lt_top.ne
    refine (measureReal_mono hsub hfinite).trans ?_
    unfold unitBox
    rw [Measure.real, Real.volume_Icc_pi_toReal (fun _ => by norm_num)]
    norm_num [Fin.prod_univ_two]
  have hbf : ‖faceFlux F' lower upper 0 (upper 0) - faceFlux F' lower upper 0 (lower 0)‖ ≤
      16 * C := by
    refine hf.trans ?_
    calc
      _ ≤ 2 * C * (4 + 4) :=
        mul_le_mul_of_nonneg_left (add_le_add (hvol 1) (hvol 2)) (by positivity)
      _ = 16 * C := by ring
  have hflux (t) : faceFlux F' lower upper 0 t = ∫ x in unitBox 2, p (x, Function.update y i t) := by
    have hdom : Icc (lower ∘ (0 : Fin 3).succAbove) (upper ∘ (0 : Fin 3).succAbove) = unitBox 2 := by
      unfold unitBox
      congr 1 <;> ext j <;> simp [lower, upper]
    unfold faceFlux
    rw [hdom]
    apply setIntegral_congr_fun (by exact measurableSet_Icc)
    intro x _
    change F (lift ((0 : Fin 3).insertNth t x)) 0 = _
    rw [hp]
    congr 1
  have hy' : Function.update y i (y i) = y := by simp
  have hz' : Function.update y i (z i) = z := by
    ext j
    refine Fin.succAboveCases i (by simp) (fun k => ?_) j
    simpa [Function.update_of_ne (Fin.succAbove_ne _ _)] using hyz k
  rw [hflux, hflux] at hbf
  by_cases h : y i ≤ z i
  · rw [dist_comm, dist_eq_norm]
    simpa [lower, upper, min_eq_left h, max_eq_right h, hy', hz'] using hbf
  · rw [dist_eq_norm]
    simpa [lower, upper, min_eq_right (le_of_not_ge h), max_eq_left (le_of_not_ge h), hy', hz']
      using hbf

private theorem volume_pi_null_of_dimH_lt {k : ℕ} {S : Set (Fin k → ℝ)}
    (h : dimH S < (k : ℝ≥0∞)) : (volume : Measure (Fin k → ℝ)) S = 0 := by
  have h' : dimH S < ((k : ℝ≥0) : ℝ≥0∞) := by rwa [ENNReal.coe_natCast]
  have hz := hausdorffMeasure_of_dimH_lt (d := (k : ℝ≥0)) h'
  rw [NNReal.coe_natCast] at hz
  have he := hausdorffMeasure_pi_real (ι := Fin k)
  rw [Fintype.card_fin] at he
  rwa [he] at hz

private theorem closed_form_slice_integrable {d : ℕ}
    {A : Set ((Fin 2 → ℝ) × (Fin (d + 1) → ℝ))}
    (hA : IsCompact A) (hdim : dimH A < (d : ℝ≥0∞))
    {p : (Fin 2 → ℝ) × (Fin (d + 1) → ℝ) → ℝ}
    (F : Fin (d + 1) → ((Fin 2 → ℝ) × (Fin (d + 1) → ℝ)) → Fin 3 → ℝ)
    (hF : ∀ i x, F i x 0 = p x)
    (hp : ContinuousOn p ((unitBox 2 ×ˢ unitBox (d + 1)) \ A))
    (hnn : ∀ x ∈ ((unitBox 2 ×ˢ unitBox (d + 1)) \ A), 0 ≤ p x)
    (hg : Measurable (((unitBox 2 ×ˢ unitBox (d + 1)) \ A).indicator
      (fun x => ENNReal.ofReal (p x))))
    (hdiff : ∀ i, ∀ x ∈ (unitBox 2 ×ˢ unitBox (d + 1)) \ A, DifferentiableAt ℝ (F i) x)
    (hdiv : ∀ i, ∀ x ∈ (unitBox 2 ×ˢ unitBox (d + 1)) \ A,
      ∑ j, fderiv ℝ (F i) x (stepLinear i (Pi.single j 1)) j = 0)
    {C : ℝ} (hC : 0 ≤ C)
    (hside : ∀ (i x) (hx : x ∈ (unitBox 2 ×ˢ unitBox (d + 1)) \ A) (j : Fin 2),
      (x.1 j = -1 ∨ x.1 j = 1) → ‖F i x j.succ‖ ≤ C) :
    (∫⁻ x in unitBox 2 ×ˢ unitBox (d + 1),
      ((unitBox 2 ×ˢ unitBox (d + 1)) \ A).indicator (fun w => ENNReal.ofReal (p w)) x) < ⊤ := by
  let K := unitBox 2
  let B := unitBox (d + 1)
  let S := Prod.snd '' A
  let U := (univ.pi fun _ : Fin (d + 1) => Ioo (-1 : ℝ) 1) \ S
  let g := ((K ×ˢ B) \ A).indicator (fun w => ENNReal.ofReal (p w))
  have hS : IsCompact S := hA.image continuous_snd
  have hSdim : dimH S < (d : ℝ≥0∞) := by
    exact ((ContinuousLinearMap.snd ℝ (Fin 2 → ℝ) (Fin (d + 1) → ℝ)).lipschitz.dimH_image_le A).trans_lt hdim
  have hSnull : (volume : Measure (Fin (d + 1) → ℝ)) S = 0 := by
    have hh : (d : ℝ≥0∞) < ↑(d + 1) := by exact_mod_cast Nat.lt_succ_self d
    exact volume_pi_null_of_dimH_lt (hSdim.trans hh)
  have hK : MeasurableSet K := measurableSet_Icc
  have hB : MeasurableSet B := measurableSet_Icc
  have hUsub (y) (hy : y ∈ U) : y ∈ B :=
    ⟨fun j => (hy.1 j (mem_univ _)).1.le, fun j => (hy.1 j (mem_univ _)).2.le⟩
  have hgood (y) (hy : y ∈ U) (x) (hx : x ∈ K) : (x, y) ∈ (K ×ˢ B) \ A :=
    ⟨⟨hx, hUsub y hy⟩, fun hxy => hy.2 ⟨(x, y), hxy, rfl⟩⟩
  have hM : ContinuousOn (fun y => ∫ x in K, p (x, y)) U := by
    have hU : IsOpen U := (isOpen_set_pi finite_univ (fun _ _ => isOpen_Ioo)).sdiff hS.isClosed
    letI : LocallyCompactSpace U := hU.locallyCompactSpace
    let ν := (volume : Measure (Fin 2 → ℝ)).comap (Subtype.val : K → (Fin 2 → ℝ))
    haveI : IsFiniteMeasure ν := ⟨by
      rw [Measure.comap_apply _ Subtype.coe_injective
        (fun _ hs => (MeasurableEmbedding.subtype_coe hK).measurableSet_image.mpr hs) _ MeasurableSet.univ]
      have he : (Subtype.val : K → (Fin 2 → ℝ)) '' univ = K := Subtype.coe_image_univ K
      rw [he]
      exact (show IsCompact K from isCompact_Icc).measure_lt_top⟩
    have hc : Continuous (Function.uncurry (fun (y : U) (x : K) => p (x, y))) :=
      hp.comp_continuous ((continuous_subtype_val.comp continuous_snd).prodMk
        (continuous_subtype_val.comp continuous_fst))
        (fun xy : U × K => hgood xy.1 xy.1.property xy.2 xy.2.property)
    have hi := continuous_parametric_integral_of_continuous (μ := ν) hc
      (@isCompact_univ K _ (isCompact_iff_compactSpace.mp (isCompact_Icc : IsCompact K)))
    apply continuousOn_iff_continuous_restrict.2
    change Continuous (fun y : U => ∫ x in K, p (x, (y : Fin (d + 1) → ℝ)))
    convert hi using 1
    funext y
    rw [Measure.restrict_univ]
    exact (integral_subtype_comap (μ := volume) hK (fun x => p (x, (y : Fin (d + 1) → ℝ)))).symm
  obtain ⟨D, hD⟩ := bounded_slices hS hSdim (fun _ => by norm_num : ∀ _ : Fin (d + 1), (-1 : ℝ) < 1)
    hM (fun i y z hy hz he hs =>
      slice_distance_step i (F i) (hF i) (hdiff i) (hdiv i) hC (hside i) y z hy hz he hs)
  have hUae : ∀ᵐ y ∂(volume.restrict B), y ∈ U := by
    rw [ae_restrict_iff' hB]
    have hSae : ∀ᵐ y ∂(volume : Measure (Fin (d + 1) → ℝ)), y ∉ S :=
      ae_iff.2 (by simpa using hSnull)
    filter_upwards [Measure.univ_pi_Ioo_ae_eq_Icc, hSae] with y hy hyS hyB
    exact ⟨hy.mpr hyB, hyS⟩
  have hinner : ∀ᵐ y ∂(volume.restrict B), (∫⁻ x in K, g (x, y)) ≤ ENNReal.ofReal D := by
    filter_upwards [hUae] with y hy
    have hc : ContinuousOn (fun x => p (x, y)) K :=
      hp.comp (continuous_id.prodMk continuous_const).continuousOn (fun x hx => hgood y hy x hx)
    have hi : IntegrableOn (fun x => p (x, y)) K volume := hc.integrableOn_compact isCompact_Icc
    have hnonneg : ∀ᵐ x ∂(volume.restrict K), 0 ≤ p (x, y) :=
      (ae_restrict_iff' hK).2 (Eventually.of_forall fun x hx => hnn _ (hgood y hy x hx))
    have heq : (∫⁻ x in K, g (x, y)) = ∫⁻ x in K, ENNReal.ofReal (p (x, y)) := by
      apply lintegral_congr_ae
      exact (ae_restrict_iff' hK).2 (Eventually.of_forall fun x hx => indicator_of_mem (hgood y hy x hx) _)
    rw [heq, ← ofReal_integral_eq_lintegral_ofReal hi hnonneg]
    exact ENNReal.ofReal_le_ofReal ((le_abs_self _).trans (hD y hy))
  change (∫⁻ x in K ×ˢ B, g x) < ⊤
  rw [Measure.volume_eq_prod, ← Measure.prod_restrict, lintegral_prod_symm g hg.aemeasurable]
  refine (lintegral_mono_ae hinner).trans_lt ?_
  rw [setLIntegral_const]
  exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top isCompact_Icc.measure_lt_top
private theorem sh_add_left {k : ℕ} (a b c : Coordinates k) :
    standardHermitian (a + b) c = standardHermitian a c + standardHermitian b c := by
  simp [standardHermitian, add_mul, Finset.sum_add_distrib]

private theorem sh_add_right {k : ℕ} (a b c : Coordinates k) :
    standardHermitian a (b + c) = standardHermitian a b + standardHermitian a c := by
  simp [standardHermitian, mul_add, Finset.sum_add_distrib]

private theorem sh_smul_left {k : ℕ} (a b : Coordinates k) (c : ℂ) :
    standardHermitian (c • a) b = star c * standardHermitian a b := by
  simp [standardHermitian, Finset.mul_sum, mul_assoc]

private theorem sh_smul_right {k : ℕ} (a b : Coordinates k) (c : ℂ) :
    standardHermitian a (c • b) = c * standardHermitian a b := by
  simp [standardHermitian, Finset.mul_sum, mul_left_comm]

private theorem sh_self_ne_zero {k : ℕ} {a : Coordinates k} (ha : a ≠ 0) :
    standardHermitian a a ≠ 0 := by
  obtain ⟨i, hi⟩ : ∃ i, a i ≠ 0 := by
    contrapose! ha
    exact funext ha
  have hsum : 0 < ∑ j, Complex.normSq (a j) :=
    Finset.sum_pos' (fun j _ => Complex.normSq_nonneg _) ⟨i, Finset.mem_univ _, Complex.normSq_pos.mpr hi⟩
  have hre : (standardHermitian a a).re = ∑ j, Complex.normSq (a j) := by
    simp [standardHermitian, Complex.mul_re, Complex.normSq_apply, pow_two]
  exact fun h => by simpa [← hre, h] using hsum

private noncomputable def horizontalPair {k : ℕ} (a u v : Coordinates k) : ℂ :=
  standardHermitian u v / standardHermitian a a -
    standardHermitian u a * standardHermitian a v / standardHermitian a a ^ 2

private theorem horizontalPair_scale_add {k : ℕ} {a u v : Coordinates k}
    (ha : a ≠ 0) {c : ℂ} (hc : c ≠ 0) (d e : ℂ) :
    horizontalPair (c • a) (c • u + d • a) (c • v + e • a) =
      horizontalPair a u v := by
  have hs : star c ≠ 0 := star_ne_zero.mpr hc
  simp only [horizontalPair, sh_add_left, sh_add_right, sh_smul_left, sh_smul_right]
  field_simp [hc, hs, sh_self_ne_zero ha]
  <;> ring

private theorem horizontalPair_sum_scale {k l : ℕ} (a : Coordinates k)
    (u v : Fin l → Coordinates k) (c d : Fin l → ℂ) :
    horizontalPair a (∑ i, c i • u i) (∑ j, d j • v j) =
      ∑ i, ∑ j, star (c i) * horizontalPair a (u i) (v j) * d j := by
  classical
  have left (b : Coordinates k) (w : Fin l → Coordinates k) (e : Fin l → ℂ) :
      standardHermitian (∑ j, e j • w j) b = ∑ j, star (e j) * standardHermitian (w j) b := by
    have aux (s : Finset (Fin l)) :
        standardHermitian (∑ j ∈ s, e j • w j) b =
          ∑ j ∈ s, star (e j) * standardHermitian (w j) b := by
      induction s using Finset.induction_on with
      | empty => simp [standardHermitian]
      | insert i s hi ih => rw [Finset.sum_insert hi, Finset.sum_insert hi, sh_add_left, sh_smul_left, ih]
    exact aux Finset.univ
  have right (b : Coordinates k) (w : Fin l → Coordinates k) (e : Fin l → ℂ) :
      standardHermitian b (∑ j, e j • w j) = ∑ j, e j * standardHermitian b (w j) := by
    have aux (s : Finset (Fin l)) :
        standardHermitian b (∑ j ∈ s, e j • w j) =
          ∑ j ∈ s, e j * standardHermitian b (w j) := by
      induction s using Finset.induction_on with
      | empty => simp [standardHermitian]
      | insert i s hi ih => rw [Finset.sum_insert hi, Finset.sum_insert hi, sh_add_right, sh_smul_right, ih]
    exact aux Finset.univ
  simp only [horizontalPair, left, right, Finset.mul_sum, Finset.sum_mul, Finset.sum_div,
    mul_sub, sub_mul]
  rw [Finset.sum_comm (f := fun i j => _ / standardHermitian a a ^ 2)]
  simp only [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  ring

private theorem same_pullback {m n : ℕ} {s t : Coordinates m → Coordinates (n + 1)}
    {z : Coordinates m} (hs : DifferentiableAt ℂ s z) (ht : DifferentiableAt ℂ t z)
    (hproj : ∀ᶠ w in 𝓝 z, ∃ (h₁ : s w ≠ 0) (h₂ : t w ≠ 0),
      Projectivization.mk ℂ (s w) h₁ = Projectivization.mk ℂ (t w) h₂) :
    fubiniStudyPullback s z = fubiniStudyPullback t z := by
  obtain ⟨hsz, htz, _⟩ := hproj.self_of_nhds
  obtain ⟨i, hi⟩ : ∃ i, s z i ≠ 0 := by
    by_contra! h
    exact hsz (funext h)
  let c (w : Coordinates m) := t w i / s w i
  let ev : Coordinates (n + 1) →L[ℂ] ℂ := ContinuousLinearMap.proj i
  have hcs : DifferentiableAt ℂ (fun w => s w i) z := ev.differentiableAt.comp z hs
  have hct : DifferentiableAt ℂ (fun w => t w i) z := ev.differentiableAt.comp z ht
  have hc : DifferentiableAt ℂ c z := by
    have hinv : DifferentiableAt ℂ (Inv.inv : ℂ → ℂ) (s z i) := differentiableAt_inv hi
    simpa only [c, div_eq_mul_inv, Function.comp_apply, Pi.mul_def] using hct.mul (hinv.comp z hcs)
  have hts : t =ᶠ[𝓝 z] fun w => c w • s w := by
    filter_upwards [hproj, hcs.continuousAt.eventually_ne hi] with w hw hwi
    obtain ⟨hsw, htw, he⟩ := hw
    obtain ⟨d, hd⟩ := (Projectivization.mk_eq_mk_iff ℂ (t w) (s w) htw hsw).mp he.symm
    have hdi : d * s w i = t w i := congrFun hd i
    have hdc : d = c w := (eq_div_iff hwi).2 hdi
    exact hdc ▸ hd.symm
  have hcz : c z ≠ 0 := fun hh => htz (by simpa [hh] using hts.self_of_nhds)
  have hd : fderiv ℂ (fun w => c w • s w) z =
      c z • fderiv ℂ s z + (fderiv ℂ c z).smulRight (s z) :=
    (hc.hasFDerivAt.smul hs.hasFDerivAt).fderiv
  ext i j
  change horizontalPair (s z) (fderiv ℂ s z (Pi.single i 1))
      (fderiv ℂ s z (Pi.single j 1)) =
    horizontalPair (t z) (fderiv ℂ t z (Pi.single i 1)) (fderiv ℂ t z (Pi.single j 1))
  rw [hts.fderiv_eq, hd, hts.self_of_nhds]
  exact (horizontalPair_scale_add hsz hcz _ _).symm

private theorem dense_avoiding_slopes {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℂ E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {A : Set (ℂ × E)} (hA : dimH A < Module.finrank ℝ E) (x : ℂ × E) :
    Dense {v : E | ∀ t : ℂ, t ≠ 0 → (x.1 + t, x.2 + t • v) ∉ A} := by
  let W : Set (ℂ × E) := A ∩ {z | z.1 ≠ x.1}
  let slope (z : ℂ × E) : E := (z.1 - x.1)⁻¹ • (z.2 - x.2)
  have hdim : dimH (slope '' W) ≤ dimH W := by
    apply dimH_image_le_of_locally_lipschitzOn
    intro z hz
    have hd : ContDiffAt ℂ 1 slope z :=
      ((contDiffAt_fst.sub contDiffAt_const).inv (sub_ne_zero.mpr hz.2)).smul
        (contDiffAt_snd.sub contDiffAt_const)
    obtain ⟨K, U, hU, hL⟩ := hd.exists_lipschitzOnWith
    exact ⟨K, U, mem_nhdsWithin_of_mem_nhds hU, hL⟩
  apply (dense_compl_of_dimH_lt_finrank (hdim.trans_lt ((dimH_mono inter_subset_left).trans_lt hA))).mono
  intro v hv t ht hbad
  apply hv
  refine ⟨(x.1 + t, x.2 + t • v), ⟨hbad, ?_⟩, ?_⟩
  · simpa using ht
  · simp [slope, inv_smul_smul₀ ht]

private theorem transition_differentiable {m : ℕ} {X : Type*} [TopologicalSpace X]
    [ChartedSpace (Coordinates m) X] [IsManifold 𝓘(ℂ, Coordinates m) (∞ : ℕ∞ω) X]
    {x y p : X} (hx : p ∈ (chartAt (Coordinates m) x).source)
    (hy : p ∈ (chartAt (Coordinates m) y).source) :
    DifferentiableAt ℂ (chartAt (Coordinates m) y ∘ (chartAt (Coordinates m) x).symm)
      (chartAt (Coordinates m) x p) := by
  let e := chartAt (Coordinates m) x
  let e' := chartAt (Coordinates m) y
  let U := (e.symm.trans e').source
  have hU : IsOpen U := (e.symm.trans e').open_source
  have hmem : e p ∈ U := ⟨e.map_source hx, by
    change e.symm (e p) ∈ e'.source
    rwa [e.left_inv hx]⟩
  have h₁ : ContMDiffOn 𝓘(ℂ, Coordinates m) 𝓘(ℂ, Coordinates m) (∞ : ℕ∞ω) e' e'.source :=
    contMDiffOn_chart
  have h₂ : ContMDiffOn 𝓘(ℂ, Coordinates m) 𝓘(ℂ, Coordinates m) (∞ : ℕ∞ω) e.symm e.target :=
    contMDiffOn_chart_symm
  have htarget : U ⊆ e.target := fun _ hz => hz.1
  have hmaps : MapsTo e.symm U e'.source := fun _ hz => hz.2
  have h := (h₁.comp (h₂.mono htarget) hmaps).contDiffOn
  exact (h.differentiableOn (by simp)).differentiableAt (hU.mem_nhds hmem)

private theorem metric_det_unit {m : ℕ} {A : Matrix (Fin m) (Fin m) ℂ}
    (hA : ∀ v : Coordinates m, v ≠ 0 → 0 < (hermitianValue A v v).re) :
    IsUnit A.det := by
  refine (Matrix.isUnit_iff_isUnit_det A).1 (Matrix.mulVec_injective_iff_isUnit.1 ?_)
  intro u v huv
  by_contra hne
  have h : A.mulVec (u - v) = 0 := by
    rw [← Matrix.toLin'_apply, map_sub, Matrix.toLin'_apply, Matrix.toLin'_apply, huv, sub_self]
  have hz : hermitianValue A (u - v) (u - v) = 0 := by
    have he : hermitianValue A (u - v) (u - v) =
        ∑ i, star ((u - v) i) * (A.mulVec (u - v)) i := by
      simp [hermitianValue, Matrix.mulVec, dotProduct, Finset.mul_sum, mul_assoc]
    simp [he, h]
  simpa [hz] using hA (u - v) (sub_ne_zero.mpr hne)

private theorem hermitian_basis_entry {m : ℕ} (A : Matrix (Fin m) (Fin m) ℂ) (i j : Fin m) :
    hermitianValue A (Pi.single i 1) (Pi.single j 1) = A i j := by
  classical
  simp [hermitianValue, Pi.single_apply, Finset.sum_ite_eq', ite_mul, mul_ite]

private theorem hermitian_mul_conjTranspose_entry {m : ℕ} (A D : Matrix (Fin m) (Fin m) ℂ)
    (i j : Fin m) :
    hermitianValue A (D.col i) (D.col j) = (D.conjTranspose * A * D) i j := by
  simp only [hermitianValue, Matrix.col_apply, Matrix.mul_apply, Matrix.conjTranspose_apply,
    Finset.sum_mul]
  rw [Finset.sum_comm]

private theorem trace_congr {m : ℕ} {G D F : Matrix (Fin m) (Fin m) ℂ}
    (hG : IsUnit G.det) (hGD : IsUnit (D.conjTranspose * G * D).det) :
    ((D.conjTranspose * G * D)⁻¹ * (D.conjTranspose * F * D)).trace = (G⁻¹ * F).trace := by
  have hD : IsUnit D.det := isUnit_iff_ne_zero.2 (fun hd =>
    hGD.ne_zero (by simp [Matrix.det_mul, hd]))
  have hDt : IsUnit D.conjTranspose.det := by
    rw [Matrix.det_conjTranspose]
    exact isUnit_iff_ne_zero.2 (star_ne_zero.mpr hD.ne_zero)
  let A := D.conjTranspose
  have hright : (A * G * D) * (D⁻¹ * G⁻¹ * A⁻¹) = 1 := by
    calc
      _ = A * (G * ((D * D⁻¹) * (G⁻¹ * A⁻¹))) := by simp only [Matrix.mul_assoc]
      _ = 1 := by
        rw [Matrix.mul_nonsing_inv _ hD, one_mul, ← Matrix.mul_assoc G G⁻¹,
          Matrix.mul_nonsing_inv _ hG, one_mul, Matrix.mul_nonsing_inv _ hDt]
  have hInv : (A * G * D)⁻¹ = D⁻¹ * G⁻¹ * A⁻¹ := by
    calc
      _ = (A * G * D)⁻¹ * ((A * G * D) * (D⁻¹ * G⁻¹ * A⁻¹)) := by rw [hright, mul_one]
      _ = _ := by rw [← Matrix.mul_assoc, Matrix.nonsing_inv_mul _ hGD, one_mul]
  change ((A * G * D)⁻¹ * (A * F * D)).trace = _
  rw [hInv]
  calc
    _ = (D⁻¹ * (G⁻¹ * ((A⁻¹ * A) * (F * D)))).trace := by simp only [Matrix.mul_assoc]
    _ = (D⁻¹ * ((G⁻¹ * F) * D)).trace := by
      rw [Matrix.nonsing_inv_mul _ hDt, one_mul, Matrix.mul_assoc G⁻¹]
    _ = _ := by
      rw [Matrix.trace_mul_comm, Matrix.mul_assoc, Matrix.mul_nonsing_inv _ hD, mul_one]

private theorem pullback_comp {m n : ℕ} {s : Coordinates m → Coordinates (n + 1)}
    {t : Coordinates m → Coordinates m} {z : Coordinates m}
    (hs : DifferentiableAt ℂ s (t z)) (ht : DifferentiableAt ℂ t z) :
    let D := LinearMap.toMatrix' (fderiv ℂ t z).toLinearMap
    fubiniStudyPullback (s ∘ t) z = D.conjTranspose * fubiniStudyPullback s (t z) * D := by
  intro D
  let d := fderiv ℂ t z
  let b := fderiv ℂ s (t z)
  have hcol (i : Fin m) : D.col i = d (Pi.single i 1) := by
    ext k
    simp [D, d, LinearMap.toMatrix'_apply, Pi.basisFun_apply]
  have hexpand (u : Coordinates m) : b u = ∑ k, u k • b (Pi.single k 1) := by
    simp only [← map_smul b, ← map_sum b]
    congr 1
    ext k
    simp [Pi.single_apply, Finset.sum_ite_eq', mul_ite]
  ext i j
  rw [← hermitian_mul_conjTranspose_entry]
  change horizontalPair (s (t z)) (fderiv ℂ (s ∘ t) z (Pi.single i 1))
      (fderiv ℂ (s ∘ t) z (Pi.single j 1)) =
    ∑ k, ∑ l, star (D k i) * horizontalPair (s (t z)) (b (Pi.single k 1)) (b (Pi.single l 1)) * D l j
  rw [(hs.hasFDerivAt.comp z ht.hasFDerivAt).fderiv]
  change horizontalPair (s (t z)) (b (d (Pi.single i 1))) (b (d (Pi.single j 1))) = _
  rw [← hcol, ← hcol]
  simpa only [hexpand (D.col i), hexpand (D.col j), horizontalPair_sum_scale, Matrix.col_apply]

private theorem mixedDensity_in_chart {m n : ℕ} {X : Type*} [TopologicalSpace X]
    [ChartedSpace (Coordinates m) X] [IsManifold 𝓘(ℂ, Coordinates m) (∞ : ℕ∞ω) X]
    {V : Set X} {f : X → ProjectiveSpace n} {G : X → Coordinates m → Matrix (Fin m) (Fin m) ℂ}
    (hf : IsHolomorphicOff V f) (hG : IsKahlerMetric G) {x p : X}
    (hp : p ∈ (chartAt (Coordinates m) x).source)
    {s : Coordinates m → Coordinates (n + 1)}
    (hs : IsLocalLift V f x (chartAt (Coordinates m) x p) s) :
    mixedDensity V f hf G p = ENNReal.ofReal
      (((G x (chartAt (Coordinates m) x p))⁻¹ *
        fubiniStudyPullback s (chartAt (Coordinates m) x p)).trace.re / (m : ℝ)) := by
  let e := chartAt (Coordinates m) p
  let e' := chartAt (Coordinates m) x
  let z := e p
  let z' := e' p
  have hp₀ : p ∈ e.source := mem_chart_source (H := Coordinates m) p
  obtain ⟨U, ho, hu, hUV, hsa, hsl⟩ := hs
  have hpV : p ∈ Vᶜ := by
    have h := (hUV hu).2
    change e'.symm (e' p) ∈ Vᶜ at h
    rwa [e'.left_inv hp] at h
  have hz : z ∈ chartPart p Vᶜ := ⟨e.map_source hp₀, by
    change e.symm (e p) ∈ Vᶜ
    rwa [e.left_inv hp₀]⟩
  let r := Classical.choose (hf p z hz)
  obtain ⟨W, hWo, hWz, _, hra, hrl⟩ := Classical.choose_spec (hf p z hz)
  let a := e' ∘ e.symm
  have ha : DifferentiableAt ℂ a z := transition_differentiable hp₀ hp
  have haz : a z = z' := by
    change e' (e.symm (e p)) = e' p
    rw [e.left_inv hp₀]
  have hs' : DifferentiableAt ℂ s (a z) := by rw [haz]; exact (hsa _ hu).differentiableAt
  have hr' : DifferentiableAt ℂ r z := (hra _ hWz).differentiableAt
  have hevent : ∀ᶠ w in 𝓝 z, ∃ (h₁ : r w ≠ 0) (h₂ : (s ∘ a) w ≠ 0),
      Projectivization.mk ℂ (r w) h₁ = Projectivization.mk ℂ ((s ∘ a) w) h₂ := by
    have hU' : ∀ᶠ w in 𝓝 z, a w ∈ U := ha.continuousAt (ho.mem_nhds (by rwa [haz]))
    have hsource : ∀ᶠ w in 𝓝 z, e.symm w ∈ e'.source :=
      (e.continuousAt_symm (e.map_source hp₀)) (e'.open_source.mem_nhds (by
        change e.symm (e p) ∈ e'.source
        rwa [e.left_inv hp₀]))
    filter_upwards [hWo.mem_nhds hWz, hU', hsource] with w hw huw hws
    obtain ⟨h₁, hrw⟩ := hrl w hw
    obtain ⟨h₂, hsw⟩ := hsl (a w) huw
    refine ⟨h₁, h₂, hrw.trans ?_⟩
    change f (e.symm w) = Projectivization.mk ℂ (s (a w)) h₂
    rw [hsw]
    change f (e.symm w) = f (e'.symm (e' (e.symm w)))
    rw [e'.left_inv hws]
  let D := LinearMap.toMatrix' (fderiv ℂ a z).toLinearMap
  have hc (i : Fin m) : D.col i = fderiv ℂ a z (Pi.single i 1) := by
    ext k
    simp [D, LinearMap.toMatrix'_apply, Pi.basisFun_apply]
  have hmetric : G p z = D.conjTranspose * G x z' * D := by
    ext i j
    rw [← hermitian_mul_conjTranspose_entry, hc, hc, ← hermitian_basis_entry (G p z) i j]
    exact hG.2.2.1 p x p hp₀ hp _ _
  have hFs : fubiniStudyPullback r z = D.conjTranspose * fubiniStudyPullback s z' * D := by
    rw [same_pullback hr' (hs'.comp z ha) hevent, pullback_comp hs' ha, haz]
  have hpdet := metric_det_unit (hG.2.1 p z (e.map_source hp₀)).2
  have hxdet := metric_det_unit (hG.2.1 x z' (e'.map_source hp)).2
  have htrace := trace_congr (F := fubiniStudyPullback s z') hxdet (hmetric ▸ hpdet)
  unfold mixedDensity
  rw [dif_pos hz]
  change ENNReal.ofReal (((G p z)⁻¹ * fubiniStudyPullback r z).trace.re / (m : ℝ)) = _
  rw [hmetric, hFs, htrace]
open Metric

private theorem chart_compact_measure_lt_top {m : ℕ} {X : Type*} [TopologicalSpace X]
    [ChartedSpace (Coordinates m) X] [MeasurableSpace X] [BorelSpace X]
    {G : X → Coordinates m → Matrix (Fin m) (Fin m) ℂ} {μ : Measure X}
    (hG : IsKahlerMetric G) (hμ : IsKahlerVolume G μ) (x : X)
    {K : Set (Coordinates m)} (hK : IsCompact K)
    (hsub : K ⊆ (chartAt (Coordinates m) x).target) :
    μ ((chartAt (Coordinates m) x).source ∩ chartAt (Coordinates m) x ⁻¹' K) < ⊤ := by
  let e := chartAt (Coordinates m) x
  have hreal : ContinuousOn (fun z => (m.factorial : ℝ) * (G x z).det.re) e.target := by
    have hc : ContinuousOn (G x) e.target := continuousOn_pi.2 fun i =>
      continuousOn_pi.2 fun j => (hG.1 x i j).continuousOn
    exact continuousOn_const.mul (Complex.continuous_re.comp_continuousOn
      ((continuous_id.matrix_det : Continuous fun A : Matrix (Fin m) (Fin m) ℂ => A.det).comp_continuousOn hc))
  obtain ⟨C, hC⟩ := hK.exists_bound_of_continuousOn (hreal.mono hsub)
  have he : AEMeasurable e (μ.restrict e.source) :=
    aemeasurable_restrict_of_measurable_subtype e.open_source.measurableSet
      (continuousOn_iff_continuous_restrict.mp e.continuousOn).measurable
  calc
    μ (e.source ∩ e ⁻¹' K) = Measure.map e (μ.restrict e.source) K := by
      rw [Measure.map_apply_of_aemeasurable he hK.measurableSet,
        Measure.restrict_apply' e.open_source.measurableSet, inter_comm]
    _ = ∫⁻ z in K, ENNReal.ofReal ((m.factorial : ℝ) * (G x z).det.re)
        ∂(volume.restrict e.target) := by
      rw [hμ x, withDensity_apply _ hK.measurableSet]
    _ ≤ ∫⁻ z in K, ENNReal.ofReal C ∂(volume.restrict e.target) := by
      apply lintegral_mono_ae
      exact (ae_restrict_iff' hK.measurableSet).2 (Eventually.of_forall fun z hz =>
        ENNReal.ofReal_le_ofReal ((le_abs_self _).trans (by simpa only [Real.norm_eq_abs] using hC z hz)))
    _ < ⊤ := by
      rw [setLIntegral_const, Measure.restrict_apply hK.measurableSet, inter_eq_left.mpr hsub]
      exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top hK.measure_lt_top

private theorem regular_local_finiteness {m n : ℕ} {X : Type*} [TopologicalSpace X]
    [ChartedSpace (Coordinates m) X] [IsManifold 𝓘(ℂ, Coordinates m) (∞ : ℕ∞ω) X]
    [MeasurableSpace X] [BorelSpace X]
    {V : Set X} {f : X → ProjectiveSpace n} {G : X → Coordinates m → Matrix (Fin m) (Fin m) ℂ}
    {μ : Measure X} (hf : IsHolomorphicOff V f) (hG : IsKahlerMetric G)
    (hμ : IsKahlerVolume G μ) {x : X} (hx : x ∈ Vᶜ) :
    ∃ U : Set X, IsOpen U ∧ x ∈ U ∧ (∫⁻ y in U, mixedDensity V f hf G y ∂μ) < ⊤ := by
  let e := chartAt (Coordinates m) x
  let z := e x
  have hxe : x ∈ e.source := mem_chart_source (H := Coordinates m) x
  have hz : z ∈ chartPart x Vᶜ := ⟨e.map_source hxe, by
    change e.symm (e x) ∈ Vᶜ
    rwa [e.left_inv hxe]⟩
  obtain ⟨s, W, hW, hzW, hWsub, hsa, hsl⟩ := hf x z hz
  obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhds_iff.mp (hW.mem_nhds hzW)
  let ε := δ / 2
  have hε : 0 < ε := by dsimp [ε]; positivity
  have hKsub : closedBall z ε ⊆ W := fun w hw => hball
    (mem_ball.2 ((mem_closedBall.1 hw).trans_lt (by dsimp [ε]; linarith)))
  let K := closedBall z ε
  let U := e.source ∩ e ⁻¹' ball z ε
  have htarget : W ⊆ e.target := fun _ hw => (hWsub hw).1
  have hK : IsCompact K := isCompact_closedBall z ε
  have hU : IsOpen U := e.continuousOn.isOpen_inter_preimage e.open_source isOpen_ball
  have hmass : μ U < ⊤ := (measure_mono (inter_subset_inter_right _ (preimage_mono ball_subset_closedBall))).trans_lt
    (chart_compact_measure_lt_top hG hμ x hK (hKsub.trans htarget))
  let wr := fun w => (((G x w)⁻¹ * fubiniStudyPullback s w).trace.re / (m : ℝ))
  have hinv : ContinuousOn (fun w => (G x w)⁻¹) W := by
    have hc : ContinuousOn (G x) W := continuousOn_pi.2 fun i =>
      continuousOn_pi.2 fun j => (hG.1 x i j).continuousOn.mono htarget
    intro w hw
    have hdet : (G x w).det ≠ 0 := (metric_det_unit (hG.2.1 x w (htarget hw)).2).ne_zero
    have hinv : ContinuousAt Ring.inverse (G x w).det := by
      rw [show (Ring.inverse : ℂ → ℂ) = Inv.inv from funext fun a => by rw [Ring.inverse_eq_inv]]
      exact continuousAt_inv₀ hdet
    exact (continuousAt_matrix_inv (G x w) hinv).comp_continuousWithinAt (hc w hw)
  have hds : ContinuousOn (fderiv ℂ s) W :=
    (hsa.contDiffOn (n := 1) hW.uniqueDiffOn).continuousOn_fderiv_of_isOpen hW le_rfl
  have hF : ContinuousOn (fubiniStudyPullback s) W := by
    have hsc := hsa.continuousOn
    have hsh (a b : Coordinates m → Coordinates (n + 1))
        (ha : ContinuousOn a W) (hb : ContinuousOn b W) :
        ContinuousOn (fun y => standardHermitian (a y) (b y)) W := by
      unfold standardHermitian
      exact continuousOn_finset_sum _ fun i _ =>
        (continuous_star.comp_continuousOn ((continuous_apply i).comp_continuousOn ha)).mul
          ((continuous_apply i).comp_continuousOn hb)
    have hdc (i : Fin m) : ContinuousOn (fun w => fderiv ℂ s w (Pi.single i 1)) W :=
      (ContinuousLinearMap.apply ℂ (Coordinates (n + 1)) (Pi.single i 1)).continuous.comp_continuousOn hds
    have hn (w) (hw : w ∈ W) : standardHermitian (s w) (s w) ≠ 0 :=
      sh_self_ne_zero (hsl w hw).choose
    refine continuousOn_pi.2 fun i => continuousOn_pi.2 fun j => ?_
    exact ((hsh _ _ (hdc i) (hdc j)).div (hsh _ _ hsc hsc) hn).sub
      (((hsh _ _ (hdc i) hsc).mul (hsh _ _ hsc (hdc j))).div ((hsh _ _ hsc hsc).pow 2)
        (fun w hw => pow_ne_zero _ (hn w hw)))
  have hwr : ContinuousOn wr W := by
    apply continuousOn_iff_continuous_restrict.2
    have hh := ((continuousOn_iff_continuous_restrict.mp hinv).matrix_mul
      (continuousOn_iff_continuous_restrict.mp hF)).matrix_trace
    exact (Complex.continuous_re.comp hh).div_const _
  obtain ⟨C, hC⟩ := hK.exists_bound_of_continuousOn (hwr.mono hKsub)
  refine ⟨U, hU, ⟨hxe, mem_ball_self hε⟩, ?_⟩
  have hb : ∀ᵐ y ∂μ.restrict U, mixedDensity V f hf G y ≤ ENNReal.ofReal C := by
    apply (ae_restrict_iff' hU.measurableSet).2
    exact Eventually.of_forall fun y hy => by
      have hyK : e y ∈ K := ball_subset_closedBall hy.2
      rw [mixedDensity_in_chart hf hG hy.1 ⟨W, hW, hKsub hyK, hWsub, hsa, hsl⟩]
      exact ENNReal.ofReal_le_ofReal ((le_abs_self (wr (e y))).trans
        (by simpa only [Real.norm_eq_abs] using hC (e y) hyK))
  refine (lintegral_mono_ae hb).trans_lt ?_
  rw [setLIntegral_const]
  exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top hmass


private theorem exact_form_closed {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {z u v w : E} {a b c : E → ℝ} (ha : ContDiffAt ℝ 2 a z) (hb : ContDiffAt ℝ 2 b z)
    (hc : ContDiffAt ℝ 2 c z) :
    fderiv ℝ (fun x => fderiv ℝ c x v - fderiv ℝ b x w) z u +
      fderiv ℝ (fun x => fderiv ℝ a x w - fderiv ℝ c x u) z v +
      fderiv ℝ (fun x => fderiv ℝ b x u - fderiv ℝ a x v) z w = 0 := by
  have deriv (g : E → ℝ) (hg : ContDiffAt ℝ 2 g z) (d : E) :
      HasFDerivAt (fun x => fderiv ℝ g x d)
        ((ContinuousLinearMap.apply ℝ ℝ d).comp (fderiv ℝ (fderiv ℝ g) z)) z := by
    have h : ContDiffAt ℝ 1 (fderiv ℝ g) z := hg.fderiv_right (by norm_num)
    exact (ContinuousLinearMap.apply ℝ ℝ d).hasFDerivAt.comp z (h.differentiableAt (by simp)).hasFDerivAt
  have hcb : HasFDerivAt (fun x => fderiv ℝ c x v - fderiv ℝ b x w) _ z := (deriv c hc v).sub (deriv b hb w)
  have hac : HasFDerivAt (fun x => fderiv ℝ a x w - fderiv ℝ c x u) _ z := (deriv a ha w).sub (deriv c hc u)
  have hba : HasFDerivAt (fun x => fderiv ℝ b x u - fderiv ℝ a x v) _ z := (deriv b hb u).sub (deriv a ha v)
  rw [hcb.fderiv, hac.fderiv, hba.fderiv]
  change ((fderiv ℝ (fderiv ℝ c) z) u v - (fderiv ℝ (fderiv ℝ b) z) u w) +
    ((fderiv ℝ (fderiv ℝ a) z) v w - (fderiv ℝ (fderiv ℝ c) z) v u) +
    ((fderiv ℝ (fderiv ℝ b) z) w u - (fderiv ℝ (fderiv ℝ a) z) w v) = 0
  rw [ha.isSymmSndFDerivAt (by simp) v w, hb.isSymmSndFDerivAt (by simp) u w,
    hc.isSymmSndFDerivAt (by simp) u v]
  ring

private theorem derivative_hermitian {m k : ℕ} {s t : Coordinates m → Coordinates k}
    {z u : Coordinates m} (hs : DifferentiableAt ℝ s z) (ht : DifferentiableAt ℝ t z) :
    fderiv ℝ (fun x => standardHermitian (s x) (t x)) z u =
    standardHermitian (fderiv ℝ s z u) (t z) + standardHermitian (s z) (fderiv ℝ t z u) := by
  let e (i : Fin k) : Coordinates k →L[ℝ] ℂ := ContinuousLinearMap.proj i
  have hh (i : Fin k) := (Complex.conjCLE.toContinuousLinearMap.hasFDerivAt.comp z
    ((e i).hasFDerivAt.comp z hs.hasFDerivAt)).mul ((e i).hasFDerivAt.comp z ht.hasFDerivAt)
  have he (i : Fin k) : HasFDerivAt (fun x => star (s x i) * t x i) _ z := hh i
  have hf := HasFDerivAt.fun_sum (u := Finset.univ) (fun i _ => he i)
  unfold standardHermitian
  rw [hf.fderiv]
  simp [e, Finset.sum_add_distrib, Complex.conjCLE_apply, Complex.star_def, mul_comm, add_comm]

private theorem star_standardHermitian {k : ℕ} (a b : Coordinates k) :
    star (standardHermitian a b) = standardHermitian b a := by
  simp [standardHermitian, mul_comm]

private noncomputable def liftForm {m k : ℕ} (s : Coordinates m → Coordinates k)
    (x u v : Coordinates m) : ℝ :=
  (horizontalPair (s x) (fderiv ℝ s x u) (fderiv ℝ s x v)).im

private noncomputable def liftPrimitive {m k : ℕ} (s : Coordinates m → Coordinates k)
    (v x : Coordinates m) : ℝ :=
  (standardHermitian (s x) (fderiv ℝ s x v) / standardHermitian (s x) (s x)).im

private theorem liftForm_exact {m k : ℕ} {s : Coordinates m → Coordinates k}
    {z : Coordinates m} (hs : ContDiffAt ℝ 2 s z) (hz : s z ≠ 0) (u v : Coordinates m) :
    fderiv ℝ (liftPrimitive s v) z u - fderiv ℝ (liftPrimitive s u) z v =
      2 * liftForm s z u v := by
  let b := fun x => standardHermitian (s x) (s x)
  let d := fun x => fderiv ℝ s x
  let a := fun w x => standardHermitian (s x) (d x w)
  have hsd : DifferentiableAt ℝ s z := hs.differentiableAt (by norm_num)
  have hd : DifferentiableAt ℝ d z := (hs.fderiv_right (by norm_num : (1 : ℕ∞ω) + 1 ≤ 2)).differentiableAt (by simp)
  have hdir (w : Coordinates m) : HasFDerivAt (fun x => d x w)
      ((ContinuousLinearMap.apply ℝ (Coordinates k) w).comp (fderiv ℝ d z)) z :=
    (ContinuousLinearMap.apply ℝ (Coordinates k) w).hasFDerivAt.comp z hd.hasFDerivAt
  have hHerm (r t : Coordinates m → Coordinates k) (hr : DifferentiableAt ℝ r z)
      (ht : DifferentiableAt ℝ t z) : DifferentiableAt ℝ (fun x => standardHermitian (r x) (t x)) z := by
    unfold standardHermitian
    apply DifferentiableAt.fun_sum
    intro i _
    let e : Coordinates k →L[ℝ] ℂ := ContinuousLinearMap.proj i
    exact (Complex.conjCLE.differentiableAt.comp z (e.differentiableAt.comp z hr)).mul
      (e.differentiableAt.comp z ht)
  have hb : DifferentiableAt ℝ b z := hHerm s s hsd hsd
  have hB : b z ≠ 0 := sh_self_ne_zero hz
  have ha (w : Coordinates m) : DifferentiableAt ℝ (a w) z := hHerm s _ hsd (hdir w).differentiableAt
  have hder (r t : Coordinates m) :
      fderiv ℝ (liftPrimitive s t) z r =
      (((standardHermitian (d z r) (d z t) + standardHermitian (s z) (fderiv ℝ d z r t)) * b z -
        a t z * (standardHermitian (d z r) (s z) + standardHermitian (s z) (d z r))) / b z ^ 2).im := by
    have hi := ((hasDerivAt_inv hB).hasFDerivAt.restrictScalars ℝ).comp z hb.hasFDerivAt
    have hq := (ha t).hasFDerivAt.mul hi
    have hf := Complex.imCLM.hasFDerivAt.comp z hq
    have he : liftPrimitive s t = Complex.imCLM ∘ (a t * (Inv.inv ∘ b)) := by
      funext x
      simp only [liftPrimitive, div_eq_mul_inv, Function.comp_apply, Pi.mul_def, a, b, d,
        Complex.imCLM_apply]
    rw [he, hf.fderiv]
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.add_apply,
      ContinuousLinearMap.smul_apply, 
      ContinuousLinearMap.toSpanSingleton_apply, Complex.imCLM_apply, Function.comp_apply, smul_eq_mul]
    change (a t z * (fderiv ℝ b z r * -(b z ^ 2)⁻¹) + (b z)⁻¹ * fderiv ℝ (a t) z r).im = _
    rw [derivative_hermitian hsd (hdir t).differentiableAt, (hdir t).fderiv,
      derivative_hermitian hsd hsd]
    apply congrArg Complex.im
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.apply_apply]
    field_simp [hB]
    ring
  have hsymmetric : fderiv ℝ d z u v = fderiv ℝ d z v u := hs.isSymmSndFDerivAt (by simp) u v
  rw [hder, hder, hsymmetric]
  have hdiff : ((standardHermitian (d z u) (d z v) + standardHermitian (s z) (fderiv ℝ d z v u)) * b z -
        a v z * (standardHermitian (d z u) (s z) + standardHermitian (s z) (d z u))) / b z ^ 2 -
      ((standardHermitian (d z v) (d z u) + standardHermitian (s z) (fderiv ℝ d z v u)) * b z -
        a u z * (standardHermitian (d z v) (s z) + standardHermitian (s z) (d z v))) / b z ^ 2 =
      horizontalPair (s z) (d z u) (d z v) - star (horizontalPair (s z) (d z u) (d z v)) := by
    dsimp only [a, b]
    simp only [horizontalPair, star_sub, star_div₀, star_mul, star_pow, star_standardHermitian]
    field_simp [sh_self_ne_zero hz] <;> ring
  rw [← Complex.sub_im, hdiff, Complex.sub_im]
  change _ - -(horizontalPair (s z) (d z u) (d z v)).im = _
  unfold liftForm
  ring

private theorem liftPrimitive_smooth {m k : ℕ} {s : Coordinates m → Coordinates k}
    {z v : Coordinates m} (hs : ContDiffAt ℝ 3 s z) (hz : s z ≠ 0) :
    ContDiffAt ℝ 2 (liftPrimitive s v) z := by
  have h₂ : ContDiffAt ℝ 2 s z := hs.of_le (by norm_num)
  have hD : ContDiffAt ℝ 2 (fderiv ℝ s) z := hs.fderiv_right (by norm_num)
  have hdir : ContDiffAt ℝ 2 (fun x => fderiv ℝ s x v) z := hD.clm_apply contDiffAt_const
  have hsh (a b : Coordinates m → Coordinates k) (ha : ContDiffAt ℝ 2 a z) (hb : ContDiffAt ℝ 2 b z) :
      ContDiffAt ℝ 2 (fun x => standardHermitian (a x) (b x)) z := by
    unfold standardHermitian
    have hi (i : Fin k) : ContDiffAt ℝ 2 (fun x => star (a x i) * b x i) z := by
      let e : Coordinates k →L[ℝ] ℂ := ContinuousLinearMap.proj i
      exact (Complex.conjCLE.toContinuousLinearMap.contDiff.contDiffAt.comp z
        (e.contDiff.contDiffAt.comp z ha)).mul (e.contDiff.contDiffAt.comp z hb)
    have aux (t : Finset (Fin k)) : ContDiffAt ℝ 2 (fun x => ∑ i ∈ t, star (a x i) * b x i) z := by
      induction t using Finset.induction_on with
      | empty => simpa using (contDiffAt_const : ContDiffAt ℝ 2 (fun _ : Coordinates m => (0 : ℂ)) z)
      | insert i t hi' ih => simpa only [Finset.sum_insert hi'] using (hi i).add ih
    exact aux Finset.univ
  have hi : ContDiffAt ℝ 2 (Inv.inv : ℂ → ℂ) (standardHermitian (s z) (s z)) :=
    (contDiffAt_inv (𝕜 := ℂ) (sh_self_ne_zero hz)).restrict_scalars ℝ
  have hp : ContDiffAt ℝ 2 (fun x => (standardHermitian (s x) (fderiv ℝ s x v)) /
      standardHermitian (s x) (s x)) z := by
    simpa only [div_eq_mul_inv, Function.comp_def] using (hsh s _ h₂ hdir).mul (hi.comp z (hsh s s h₂ h₂))
  exact Complex.imCLM.contDiff.contDiffAt.comp z hp

private theorem liftForm_differentiable {m k : ℕ} {s : Coordinates m → Coordinates k}
    {z : Coordinates m} (hs : ContDiffAt ℝ 2 s z) (hz : s z ≠ 0) (u v : Coordinates m) :
    DifferentiableAt ℝ (fun x => liftForm s x u v) z := by
  have hD : ContDiffAt ℝ 1 (fderiv ℝ s) z := hs.fderiv_right (by norm_num)
  have hdir (w : Coordinates m) : DifferentiableAt ℝ (fun x => fderiv ℝ s x w) z :=
    (hD.clm_apply contDiffAt_const).differentiableAt (by simp)
  have hsh (a b : Coordinates m → Coordinates k)
      (ha : DifferentiableAt ℝ a z) (hb : DifferentiableAt ℝ b z) :
      DifferentiableAt ℝ (fun x => standardHermitian (a x) (b x)) z := by
    unfold standardHermitian
    apply DifferentiableAt.fun_sum
    intro i _
    let e : Coordinates k →L[ℝ] ℂ := ContinuousLinearMap.proj i
    exact (Complex.conjCLE.differentiableAt.comp z (e.differentiableAt.comp z ha)).mul
      (e.differentiableAt.comp z hb)
  have hds := hs.differentiableAt (by norm_num)
  have hb := hsh s s hds hds
  have hbn := sh_self_ne_zero hz
  have hi (a : Coordinates m → ℂ) (ha : DifferentiableAt ℝ a z) (hn : a z ≠ 0) :
      DifferentiableAt ℝ (fun x => (a x)⁻¹) z :=
    ((hasDerivAt_inv hn).hasFDerivAt.restrictScalars ℝ).differentiableAt.comp z ha
  have h1 := (hsh _ _ (hdir u) (hdir v)).mul (hi _ hb hbn)
  have h2 := ((hsh _ s (hdir u) hds).mul (hsh s _ hds (hdir v))).mul
    (hi _ (hb.pow 2) (pow_ne_zero _ hbn))
  simpa only [liftForm, horizontalPair, div_eq_mul_inv, Function.comp_def, Pi.mul_apply, Pi.sub_apply, Pi.pow_apply, Complex.imCLM_apply] using
    Complex.imCLM.differentiableAt.comp z (h1.sub h2)

private theorem liftForm_closed {m k : ℕ} {s : Coordinates m → Coordinates k}
    {z : Coordinates m} (h : ∀ᶠ x in 𝓝 z, ContDiffAt ℝ 3 s x ∧ s x ≠ 0) (u v w : Coordinates m) :
    fderiv ℝ (fun x => liftForm s x v w) z u + fderiv ℝ (fun x => liftForm s x w u) z v +
      fderiv ℝ (fun x => liftForm s x u v) z w = 0 := by
  have hs := h.self_of_nhds
  have hscaled (a b c : Coordinates m) :
      2 * fderiv ℝ (fun x => liftForm s x a b) z c =
        fderiv ℝ (fun x => fderiv ℝ (liftPrimitive s b) x a - fderiv ℝ (liftPrimitive s a) x b) z c := by
    have he : (fun x => fderiv ℝ (liftPrimitive s b) x a - fderiv ℝ (liftPrimitive s a) x b) =ᶠ[𝓝 z]
        fun x => 2 * liftForm s x a b := h.mono fun x hx =>
      liftForm_exact (hx.1.of_le (by norm_num)) hx.2 a b
    rw [he.fderiv_eq, fderiv_const_mul (liftForm_differentiable (hs.1.of_le (by norm_num)) hs.2 a b)]
    rfl
  have he := exact_form_closed (u := u) (v := v) (w := w)
    (liftPrimitive_smooth (v := u) hs.1 hs.2) (liftPrimitive_smooth (v := v) hs.1 hs.2)
    (liftPrimitive_smooth (v := w) hs.1 hs.2)
  rw [← hscaled v w u, ← hscaled w u v, ← hscaled u v w] at he
  linarith


private theorem sh_self_re {k : ℕ} (u : Coordinates k) :
    (standardHermitian u u).re = ∑ j, Complex.normSq (u j) := by
  simp [standardHermitian, Complex.mul_re, Complex.normSq_apply, pow_two]

private theorem sh_self_im {k : ℕ} (u : Coordinates k) :
    (standardHermitian u u).im = 0 := by
  simp [standardHermitian, Complex.mul_im, mul_comm]

private theorem horizontalPair_diag_nonneg {k : ℕ} {a : Coordinates k} (ha : a ≠ 0) (u : Coordinates k) :
    0 ≤ (horizontalPair a u u).re := by
  let b := standardHermitian a a
  let c := standardHermitian a u / b
  let w := u + (-c) • a
  have hw : standardHermitian a w = 0 := by
    simp only [w, b, c, sh_add_right, sh_smul_right]
    field_simp [sh_self_ne_zero ha]
    ring
  have he := horizontalPair_scale_add (a := a) (u := u) (v := u) ha one_ne_zero (-c) (-c)
  simp only [one_smul] at he
  change horizontalPair a w w = _ at he
  rw [← he]
  simp only [horizontalPair, hw, mul_zero, zero_div, sub_zero, Complex.div_re, sh_self_im, zero_mul,
    add_zero, sh_self_re]
  exact div_nonneg (mul_nonneg (Finset.sum_nonneg fun j _ => Complex.normSq_nonneg _)
    (Finset.sum_nonneg fun j _ => Complex.normSq_nonneg _)) (add_nonneg (mul_self_nonneg _)  (mul_self_nonneg _))

private theorem horizontalPair_complex_line {k : ℕ} (a u : Coordinates k) :
    (horizontalPair a u (Complex.I • u)).im = (horizontalPair a u u).re := by
  have h : horizontalPair a u (Complex.I • u) = Complex.I * horizontalPair a u u := by
    simp only [horizontalPair, sh_smul_right]
    ring
  simp [h, Complex.mul_im]


private theorem liftForm_eq_matrix {m n : ℕ} {s : Coordinates m → Coordinates (n + 1)}
    {z : Coordinates m} (hs : DifferentiableAt ℂ s z) (u v : Coordinates m) :
    liftForm s z u v = formValue (fubiniStudyPullback s z) u v := by
  have hr : fderiv ℝ s z = (fderiv ℂ s z).restrictScalars ℝ :=
    (hs.hasFDerivAt.restrictScalars ℝ).fderiv
  let D := fderiv ℂ s z
  have hv (w : Coordinates m) : D w = ∑ i, w i • D (Pi.single i 1) := by
    simp only [← map_smul D, ← map_sum D]
    congr 1
    ext i
    simp [Pi.single_apply, Finset.sum_ite_eq', mul_ite]
  unfold liftForm formValue hermitianValue
  rw [hr]
  change (horizontalPair (s z) (D u) (D v)).im = _
  rw [hv u, hv v, horizontalPair_sum_scale]
  rfl

private theorem liftForm_line {m n : ℕ} {s : Coordinates m → Coordinates (n + 1)}
    {z : Coordinates m} (hs : DifferentiableAt ℂ s z) (u : Coordinates m) :
    liftForm s z u (Complex.I • u) =
      (horizontalPair (s z) (fderiv ℂ s z u) (fderiv ℂ s z u)).re := by
  rw [liftForm, (hs.hasFDerivAt.restrictScalars ℝ).fderiv]
  change (horizontalPair (s z) (fderiv ℂ s z u) (fderiv ℂ s z (Complex.I • u))).im = _
  rw [map_smul, horizontalPair_complex_line]

private theorem chartPart_open {m : ℕ} {X : Type*} [TopologicalSpace X]
    [ChartedSpace (Coordinates m) X] (x : X) {S : Set X} (hS : IsOpen S) :
    IsOpen (chartPart (m := m) x S) :=
  (chartAt (Coordinates m) x).continuousOn_symm.isOpen_inter_preimage
    (chartAt (Coordinates m) x).open_target hS

private noncomputable def chartPullback {m n : ℕ} {X : Type*} [TopologicalSpace X]
    [ChartedSpace (Coordinates m) X] {V : Set X} {f : X → ProjectiveSpace n}
    (hf : IsHolomorphicOff (m := m) V f) (x : X) (z : Coordinates m) :
    Matrix (Fin m) (Fin m) ℂ := by
  classical
  exact if hz : z ∈ chartPart x Vᶜ then fubiniStudyPullback (Classical.choose (hf x z hz)) z
    else 0

private theorem chartPullback_eq {m n : ℕ} {X : Type*} [TopologicalSpace X]
    [ChartedSpace (Coordinates m) X] {V : Set X} {f : X → ProjectiveSpace n}
    (hf : IsHolomorphicOff (m := m) V f) {x : X} {z : Coordinates m}
    {s : Coordinates m → Coordinates (n + 1)} (hs : IsLocalLift V f x z s) :
    chartPullback hf x z = fubiniStudyPullback s z := by
  obtain ⟨U, hU, hzU, hUV, hsa, hsl⟩ := hs
  have hz := hUV hzU
  rw [chartPullback, dif_pos hz]
  let r := Classical.choose (hf x z hz)
  obtain ⟨W, hW, hzW, _, hra, hrl⟩ := Classical.choose_spec (hf x z hz)
  refine same_pullback (hra _ hzW).differentiableAt (hsa _ hzU).differentiableAt ?_
  filter_upwards [hU.mem_nhds hzU, hW.mem_nhds hzW] with y hy hy'
  obtain ⟨ha, hh⟩ := hrl y hy'
  obtain ⟨hb, he⟩ := hsl y hy
  exact ⟨ha, hb, hh.trans he.symm⟩

private theorem chartForm_local {m n : ℕ} {X : Type*} [TopologicalSpace X]
    [ChartedSpace (Coordinates m) X] {V : Set X} {f : X → ProjectiveSpace n}
    (hf : IsHolomorphicOff (m := m) V f) {x : X} {z : Coordinates m}
    (hz : z ∈ chartPart x Vᶜ) :
    ∃ s : Coordinates m → Coordinates (n + 1),
      (∀ᶠ w in 𝓝 z, AnalyticAt ℂ s w ∧ s w ≠ 0 ∧
        chartPullback hf x w = fubiniStudyPullback s w) ∧
      ∀ u v, (fun w => formValue (chartPullback hf x w) u v) =ᶠ[𝓝 z]
        fun w => liftForm s w u v := by
  obtain ⟨s, W, hW, hzW, hsub, hsa, hsl⟩ := hf x z hz
  have he : ∀ᶠ w in 𝓝 z, AnalyticAt ℂ s w ∧ s w ≠ 0 ∧
      chartPullback hf x w = fubiniStudyPullback s w := by
    filter_upwards [hW.mem_nhds hzW] with w hw
    exact ⟨hsa w hw, (hsl w hw).choose, chartPullback_eq hf ⟨W, hW, hw, hsub, hsa, hsl⟩⟩
  refine ⟨s, he, fun u v => he.mono fun w hw => ?_⟩
  change formValue (chartPullback hf x w) u v = liftForm s w u v
  rw [hw.2.2, liftForm_eq_matrix hw.1.differentiableAt]

private theorem chartForm_closed {m n : ℕ} {X : Type*} [TopologicalSpace X]
    [ChartedSpace (Coordinates m) X] {V : Set X} {f : X → ProjectiveSpace n}
    (hf : IsHolomorphicOff (m := m) V f) {x : X} {z : Coordinates m}
    (hz : z ∈ chartPart x Vᶜ) :
    let form := fun u v w => formValue (chartPullback hf x w) u v
    (∀ u v, DifferentiableAt ℝ (form u v) z) ∧
      ∀ u v w, fderiv ℝ (form v w) z u + fderiv ℝ (form w u) z v +
        fderiv ℝ (form u v) z w = 0 := by
  obtain ⟨s, hs, he⟩ := chartForm_local hf hz
  have ha : ∀ᶠ w in 𝓝 z, ContDiffAt ℝ 3 s w ∧ s w ≠ 0 :=
    hs.mono fun w hw => ⟨hw.1.contDiffAt.restrict_scalars ℝ, hw.2.1⟩
  have h := ha.self_of_nhds
  dsimp only
  refine ⟨fun u v => (liftForm_differentiable (h.1.of_le (by norm_num)) h.2 u v).congr_of_eventuallyEq
    (he u v), fun u v w => ?_⟩
  rw [(he v w).fderiv_eq, (he w u).fderiv_eq, (he u v).fderiv_eq]
  exact liftForm_closed ha u v w

private theorem chartForm_line_nonneg {m n : ℕ} {X : Type*} [TopologicalSpace X]
    [ChartedSpace (Coordinates m) X] {V : Set X} {f : X → ProjectiveSpace n}
    (hf : IsHolomorphicOff (m := m) V f) {x : X} {z : Coordinates m}
    (hz : z ∈ chartPart x Vᶜ) (u : Coordinates m) :
    0 ≤ formValue (chartPullback hf x z) u (Complex.I • u) := by
  obtain ⟨s, hs, he⟩ := chartForm_local hf hz
  have hEq : formValue (chartPullback hf x z) u (Complex.I • u) = liftForm s z u (Complex.I • u) :=
    (he u (Complex.I • u)).self_of_nhds
  rw [hEq, liftForm_line hs.self_of_nhds.1.differentiableAt]
  exact horizontalPair_diag_nonneg hs.self_of_nhds.2.1 _



private noncomputable def splitCoordinate {k : ℕ} (i : Fin (k + 1)) :
    Coordinates (k + 1) ≃L[ℂ] ℂ × Coordinates k :=
  ((LinearEquiv.piCongrLeft' ℂ (fun _ : Fin (k + 1) => ℂ) (finSuccEquiv' i)).trans
    (LinearEquiv.piOptionEquivProd ℂ)).toContinuousLinearEquiv

private theorem splitCoordinate_apply {k : ℕ} (i : Fin (k + 1)) (x : Coordinates (k + 1)) :
    splitCoordinate i x = (x i, x ∘ i.succAbove) := by
  rfl

private theorem splitCoordinate_single {k : ℕ} (i : Fin (k + 1)) :
    splitCoordinate i (Pi.single i 1) = (1, 0) := by
  classical
  rw [splitCoordinate_apply]
  apply Prod.ext
  · simp
  · funext j
    simp [Function.comp_def, Pi.single_apply, Fin.succAbove_ne]

private theorem good_basis {k : ℕ} {A : Set (Coordinates (k + 2))}
    (hA : dimH A ≤ (2 * k : ℕ)) (z : Coordinates (k + 2)) :
    ∃ L : Coordinates (k + 2) ≃L[ℂ] Coordinates (k + 2),
      ∀ i : Fin (k + 2), ∀ t : ℂ, t ≠ 0 → z + t • L (Pi.single i 1) ∉ A := by
  let e := fun i : Fin (k + 2) => splitCoordinate i
  let S := fun i : Fin (k + 2) => {v : Coordinates (k + 1) |
    ∀ t : ℂ, t ≠ 0 → ((e i z).1 + t, (e i z).2 + t • v) ∉ e i '' A}
  have hS (i : Fin (k + 2)) : Dense (S i) := by
    apply dense_avoiding_slopes _ (e i z)
    have hdim : Module.finrank ℝ (Coordinates (k + 1)) = 2 * (k + 1) := by
      simp [Module.finrank_pi_fintype, Complex.finrank_real_complex, Nat.mul_comm]
    rw [hdim]
    refine ((e i).toContinuousLinearMap.lipschitz.dimH_image_le A).trans_lt (hA.trans_lt ?_)
    exact_mod_cast (show 2 * k < 2 * (k + 1) by omega)
  let D (v : Fin (k + 2) → Coordinates (k + 1)) : Matrix (Fin (k + 2)) (Fin (k + 2)) ℂ :=
    fun j i => (e i).symm (1, v i) j
  have hD : Continuous D := by
    refine continuous_pi fun j => continuous_pi fun i => ?_
    exact (continuous_apply j).comp ((e i).symm.continuous.comp
      (continuous_const.prodMk (continuous_apply i)))
  have hD0 : D 0 = 1 := by
    ext j i
    have h := congrArg (fun a : Coordinates (k + 2) => a j)
      ((e i).symm_apply_apply (Pi.single i 1))
    rw [show e i (Pi.single i 1) = (1, 0) from splitCoordinate_single i] at h
    simpa [D, Matrix.one_apply, Pi.single_apply, eq_comm] using h
  have hU : IsOpen {v | (D v).det ≠ 0} :=
    isOpen_ne_fun (continuous_id.matrix_det.comp hD) continuous_const
  have hn : ({v | (D v).det ≠ 0} : Set (Fin (k + 2) → Coordinates (k + 1))).Nonempty :=
    ⟨0, by simp [hD0]⟩
  obtain ⟨v, hv, hvS⟩ := (dense_pi univ (fun i _ => hS i)).inter_open_nonempty _ hU hn
  have hunit : IsUnit (D v) := (Matrix.isUnit_iff_isUnit_det _).2 (isUnit_iff_ne_zero.2 hv)
  let L := (Matrix.toLinearEquiv' (D v) hunit.invertible).toContinuousLinearEquiv
  refine ⟨L, fun i t ht hbad => ?_⟩
  have hLi : L (Pi.single i 1) = (e i).symm (1, v i) := by
    ext j
    change Matrix.mulVec (D v) (Pi.single i 1) j = _
    simp [Matrix.mulVec, dotProduct, D, Pi.single_apply]
  have he : e i (z + t • L (Pi.single i 1)) =
      ((e i z).1 + t, (e i z).2 + t • v i) := by
    rw [map_add, map_smul, hLi, ContinuousLinearEquiv.apply_symm_apply]
    apply Prod.ext <;> simp
  exact (hvS i (mem_univ i) t ht) ⟨_, hbad, he⟩

private noncomputable def transverseCoordinates (k : ℕ) :
    (Fin (2 * k + 2) → ℝ) ≃L[ℝ] Coordinates (k + 1) :=
  ContinuousLinearEquiv.ofFinrankEq (by
    simp [Module.finrank_pi, Module.finrank_pi_fintype, Complex.finrank_real_complex]
    omega)

private noncomputable def lineCoordinates {k : ℕ} (i : Fin (k + 2))
    (L : Coordinates (k + 2) ≃L[ℂ] Coordinates (k + 2)) :
    ((Fin 2 → ℝ) × (Fin (2 * k + 2) → ℝ)) ≃L[ℝ] Coordinates (k + 2) :=
  let a := (LinearEquiv.piFinTwo ℝ (fun _ => ℝ)).toContinuousLinearEquiv.trans
    Complex.equivRealProdCLM.symm
  let b := transverseCoordinates k
  let c : (ℂ × Coordinates (k + 1)) ≃L[ℂ] Coordinates (k + 2) :=
    (splitCoordinate i).symm.trans L
  let c' : (ℂ × Coordinates (k + 1)) ≃ₗ[ℝ] Coordinates (k + 2) :=
    { c.toEquiv with
      map_add' := c.map_add
      map_smul' := (c.toContinuousLinearMap.restrictScalars ℝ).map_smul }
  (a.prodCongr b).trans c'.toContinuousLinearEquiv

private theorem lineCoordinates_axis {k : ℕ} (i : Fin (k + 2))
    (L : Coordinates (k + 2) ≃L[ℂ] Coordinates (k + 2)) (x : Fin 2 → ℝ) :
    lineCoordinates i L (x, 0) = (⟨x 0, x 1⟩ : ℂ) • L (Pi.single i 1) := by
  let t : ℂ := ⟨x 0, x 1⟩
  have h : (t, (0 : Coordinates (k + 1))) = t • splitCoordinate i (Pi.single i 1) := by
    rw [splitCoordinate_single]
    simp
  change L ((splitCoordinate i).symm (t, transverseCoordinates k 0)) = _
  rw [map_zero]
  change L ((splitCoordinate i).symm (t, 0)) = _
  rw [h, map_smul, ContinuousLinearEquiv.symm_apply_apply, map_smul]



private def boxSide : Set (Fin 2 → ℝ) :=
  {x ∈ unitBox 2 | ∃ j : Fin 2, x j = -1 ∨ x j = 1}

private theorem boxSide_compact : IsCompact boxSide := by
  have he : boxSide = unitBox 2 ∩ ⋃ j : Fin 2, {x | x j = -1} ∪ {x | x j = 1} := by
    ext x
    simp [boxSide] <;> tauto
  rw [he]
  exact (isCompact_Icc : IsCompact (unitBox 2)).inter_right
    (isClosed_iUnion_of_finite fun j =>
      (isClosed_eq (continuous_apply j) continuous_const).union
        (isClosed_eq (continuous_apply j) continuous_const))

private theorem unitBox_eq_closedBall (k : ℕ) :
    unitBox k = closedBall (0 : Fin k → ℝ) 1 := by
  ext x
  simp only [unitBox, mem_Icc, Pi.le_def, mem_closedBall, dist_zero_right,
    pi_norm_le_iff_of_nonneg (by norm_num : (0 : ℝ) ≤ 1), Real.norm_eq_abs, abs_le]
  exact forall_and.symm

private noncomputable def boxScale (k : ℕ) (r s : ℝ) (hr : r ≠ 0) (hs : s ≠ 0) :
    ((Fin 2 → ℝ) × (Fin k → ℝ)) ≃L[ℝ] ((Fin 2 → ℝ) × (Fin k → ℝ)) :=
  (LinearEquiv.smulOfNeZero ℝ _ r hr).toContinuousLinearEquiv.prodCongr
    (LinearEquiv.smulOfNeZero ℝ _ s hs).toContinuousLinearEquiv

private theorem scaled_closedBox_mem {k : ℕ} {r : ℝ} (hr : 0 < r)
    {x : Fin k → ℝ} (hx : x ∈ unitBox k) :
    r • x ∈ closedBall (0 : Fin k → ℝ) r := by
  rw [unitBox_eq_closedBall, mem_closedBall, dist_zero_right] at hx
  rw [mem_closedBall, dist_zero_right, norm_smul, Real.norm_eq_abs, abs_of_pos hr]
  exact mul_le_of_le_one_right hr.le hx

private theorem fit_slice_box {k m : ℕ}
    (L : ((Fin 2 → ℝ) × (Fin k → ℝ)) ≃L[ℝ] Coordinates m)
    {z : Coordinates m} {T S : Set (Coordinates m)} (hT : IsOpen T) (hz : z ∈ T)
    (hS : IsClosed S)
    (haxis : ∀ a : Fin 2 → ℝ, a ≠ 0 → z + L (a, 0) ∉ S) :
    ∃ (r s : ℝ) (hr : 0 < r) (hs : 0 < s),
      let f := fun x => z + L (boxScale k r s hr.ne' hs.ne' x)
      MapsTo f (unitBox 2 ×ˢ unitBox k) T ∧
      MapsTo f (boxSide ×ˢ unitBox k) (T \ S) := by
  let f := fun x : (Fin 2 → ℝ) × (Fin k → ℝ) => z + L x
  have hf : Continuous f := continuous_const.add L.continuous
  have hz' : f 0 ∈ T := by simpa [f] using hz
  obtain ⟨δ, hδ, hδT⟩ := Metric.mem_nhds_iff.1 ((hT.preimage hf).mem_nhds hz')
  let r := δ / 2
  have hr : 0 < r := by dsimp [r]; positivity
  have hrδ : r < δ := by dsimp [r]; linarith
  let g := fun x : (Fin 2 → ℝ) × (Fin k → ℝ) => f (r • x.1, x.2)
  have hg : Continuous g := hf.comp (((continuous_const : Continuous (fun _ : (Fin 2 → ℝ) × (Fin k → ℝ) => r)).smul continuous_fst).prodMk continuous_snd)
  have hball (a : Fin 2 → ℝ) (b : Fin k → ℝ) (ha : a ∈ unitBox 2)
      (hb : b ∈ closedBall (0 : Fin k → ℝ) r) : g (a, b) ∈ T := by
    apply hδT
    have ha' := scaled_closedBox_mem hr ha
    rw [mem_closedBall, dist_zero_right] at ha' hb
    exact mem_ball.2 (by
      rw [dist_zero_right, Prod.norm_def, max_lt_iff]
      exact ⟨ha'.trans_lt hrδ, hb.trans_lt hrδ⟩)
  have hfaces : boxSide ×ˢ ({0} : Set (Fin k → ℝ)) ⊆ g ⁻¹' (T \ S) := by
    rintro ⟨a, b⟩ ⟨ha, hb⟩
    have hb' : b = 0 := hb
    subst b
    refine ⟨hball a 0 ha.1 (mem_closedBall_self hr.le), haxis _ ?_⟩
    obtain ⟨j, hj⟩ := ha.2
    have hne : a ≠ 0 := by
      intro h
      rcases hj with hj | hj <;> simp [h] at hj
    exact smul_ne_zero hr.ne' hne
  obtain ⟨U, V, _, hV, hU, h0, hUV⟩ :=
    generalized_tube_lemma boxSide_compact isCompact_singleton
      ((hT.sdiff hS).preimage hg) hfaces
  obtain ⟨ε, hε, hεV⟩ := Metric.mem_nhds_iff.1 (hV.mem_nhds (h0 (mem_singleton 0)))
  let s := min ε r / 2
  have hs : 0 < s := by dsimp [s]; positivity
  have hsε : s < ε := by dsimp [s]; linarith [min_le_left ε r]
  have hsr : s ≤ r := by dsimp [s]; linarith [min_le_right ε r]
  refine ⟨r, s, hr, hs, ?_, ?_⟩
  · rintro ⟨a, b⟩ ⟨ha, hb⟩
    exact hball a (s • b) ha (closedBall_subset_closedBall hsr (scaled_closedBox_mem hs hb))
  · rintro ⟨a, b⟩ ⟨ha, hb⟩
    have hmem : (a, s • b) ∈ U ×ˢ V := ⟨hU ha, hεV (closedBall_subset_ball hsε (scaled_closedBox_mem hs hb))⟩
    exact hUV hmem

private theorem lintegral_affine_box {m k : ℕ}
    (L : ((Fin 2 → ℝ) × (Fin k → ℝ)) ≃L[ℝ] Coordinates m)
    (z : Coordinates m) (g : Coordinates m → ℝ≥0∞)
    (hf : (∫⁻ x in unitBox 2 ×ˢ unitBox k, g (z + L x)) < ⊤) :
    ∃ U : Set (Coordinates m), IsOpen U ∧ z ∈ U ∧
      U ⊆ (fun x => z + L x) '' (unitBox 2 ×ˢ unitBox k) ∧
      (∫⁻ y in U, g y) < ⊤ := by
  let e := L.toHomeomorph.trans (Homeomorph.addLeft z)
  let K := unitBox 2 ×ˢ unitBox k
  letI : (volume : Measure ((Fin 2 → ℝ) × (Fin k → ℝ))).IsAddHaarMeasure := by
    rw [Measure.volume_eq_prod]
    exact Measure.prod.instIsAddHaarMeasure (volume : Measure (Fin 2 → ℝ)) (volume : Measure (Fin k → ℝ))
  obtain ⟨c, _, hc⟩ := L.symm.toLinearEquiv.toLinearMap.exists_map_addHaar_eq_smul_addHaar
    (volume : Measure (Coordinates m)) (volume : Measure ((Fin 2 → ℝ) × (Fin k → ℝ))) L.symm.surjective
  have hm : Measure.map e.symm volume = c • volume := by
    change Measure.map (L.symm ∘ fun y => -z + y) volume = _
    rw [← Measure.map_map L.symm.continuous.measurable
      (measurePreserving_add_left volume (-z)).measurable,
      (measurePreserving_add_left volume (-z)).map_eq]
    exact hc
  have heq : (∫⁻ y in e '' K, g y) = ∫⁻ x in K, g (e x) ∂(c • volume) := by
    have he : e.symm ⁻¹' K = e '' K := by
      ext y
      constructor
      · exact fun h => ⟨e.symm y, h, e.apply_symm_apply y⟩
      · rintro ⟨x, hx, rfl⟩
        simpa using hx
    let em := e.symm.toMeasurableEquiv
    rw [← hm]
    change _ = ∫⁻ x, g (e x) ∂(Measure.map em volume).restrict K
    rw [em.restrict_map, lintegral_map_equiv]
    change (∫⁻ y in e '' K, g y) = ∫⁻ y in e.symm ⁻¹' K, g (e (e.symm y))
    simp [he]
  have hfin : (∫⁻ y in e '' K, g y) < ⊤ := by
    rw [heq, Measure.restrict_smul, lintegral_smul_measure]
    have hKpos : 0 < (volume : Measure ((Fin 2 → ℝ) × (Fin k → ℝ))) K := by
      apply Measure.measure_pos_of_nonempty_interior
      have h0 : (0 : (Fin 2 → ℝ) × (Fin k → ℝ)) ∈ interior K := by
        rw [mem_interior_iff_mem_nhds]
        exact prod_mem_nhds (by rw [unitBox_eq_closedBall]; exact closedBall_mem_nhds _ (by norm_num))
          (by rw [unitBox_eq_closedBall]; exact closedBall_mem_nhds _ (by norm_num))
      exact ⟨0, h0⟩
    have hctop : c < ⊤ := by
      by_contra! hctop
      have h : (volume : Measure (Coordinates m)) (e '' K) < ⊤ :=
        ((isCompact_Icc.prod isCompact_Icc : IsCompact K).image e.continuous).measure_lt_top
      rw [← show e.symm ⁻¹' K = e '' K by
        ext y
        constructor
        · exact fun hy => ⟨e.symm y, hy, e.apply_symm_apply y⟩
        · rintro ⟨x, hx, rfl⟩; simpa using hx] at h
      let em := e.symm.toMeasurableEquiv
      change (volume : Measure (Coordinates m)) (em ⁻¹' K) < ⊤ at h
      rw [← em.map_apply K] at h
      change Measure.map e.symm volume K < ⊤ at h
      rw [hm, Measure.smul_apply, top_unique hctop, smul_eq_mul, ENNReal.top_mul hKpos.ne'] at h
      exact h.false
    exact ENNReal.mul_lt_top hctop hf
  let U := e '' ball 0 1
  have hsub : U ⊆ e '' K := by
    apply image_mono
    rw [show K = closedBall 0 1 ×ˢ closedBall 0 1 by simp [K, unitBox_eq_closedBall]]
    intro a ha
    have hh := mem_ball.1 ha
    rw [dist_zero_right, Prod.norm_def, max_lt_iff] at hh
    exact ⟨mem_closedBall.2 (by simpa using hh.1.le), mem_closedBall.2 (by simpa using hh.2.le)⟩
  exact ⟨U, e.isOpenMap _ isOpen_ball, ⟨0, mem_ball_self (by norm_num), by simp [e]⟩,
    hsub, (lintegral_mono_set hsub).trans_lt hfin⟩



private theorem basis_stepLinear {d : ℕ} (i : Fin (d + 1)) :
    stepLinear i (Pi.single 0 1) = (0, Pi.single i 1) ∧
    stepLinear i (Pi.single 1 1) = (Pi.single 0 1, 0) ∧
    stepLinear i (Pi.single 2 1) = (Pi.single 1 1, 0) := by
  classical
  refine ⟨?_, ?_, ?_⟩ <;> apply Prod.ext <;> ext j
  · fin_cases j <;> simp [stepLinear, Pi.single_apply]
  · by_cases h : j = i <;> simp [stepLinear, Pi.single_apply, h]
  · fin_cases j <;> simp [stepLinear, Pi.single_apply]
  · by_cases h : j = i <;> simp [stepLinear, Pi.single_apply, h]
  · fin_cases j <;> simp [stepLinear, Pi.single_apply]
  · by_cases h : j = i <;> simp [stepLinear, Pi.single_apply, h]

private theorem closed_form_box {d m : ℕ}
    (L : ((Fin 2 → ℝ) × (Fin (d + 1) → ℝ)) ≃L[ℝ] Coordinates m)
    (z : Coordinates m) {T S : Set (Coordinates m)} (hS : IsClosed S)
    (hdim : dimH S < (d : ℝ≥0∞))
    (hT : MapsTo (fun x => z + L x) (unitBox 2 ×ˢ unitBox (d + 1)) T)
    (hside : MapsTo (fun x => z + L x) (boxSide ×ˢ unitBox (d + 1)) (T \ S))
    (form : Coordinates m → Coordinates m → Coordinates m → ℝ)
    (hnn : ∀ y ∈ T \ S, 0 ≤ form (L (Pi.single 0 1, 0)) (L (Pi.single 1 1, 0)) y)
    (hmeas : Measurable (fun y =>
      ENNReal.ofReal (form (L (Pi.single 0 1, 0)) (L (Pi.single 1 1, 0)) y)))
    (hzS : ∀ y ∈ S, ∀ u v, form u v y = 0)
    (hclosed : ∀ y ∈ T \ S, (∀ u v, DifferentiableAt ℝ (form u v) y) ∧
      ∀ u v w, fderiv ℝ (form v w) y u + fderiv ℝ (form w u) y v +
        fderiv ℝ (form u v) y w = 0) :
    (∫⁻ x in unitBox 2 ×ˢ unitBox (d + 1), ENNReal.ofReal
      (form (L (Pi.single 0 1, 0)) (L (Pi.single 1 1, 0)) (z + L x))) < ⊤ := by
  classical
  let E := (Fin 2 → ℝ) × (Fin (d + 1) → ℝ)
  let K := unitBox 2 ×ˢ unitBox (d + 1)
  let f : E → Coordinates m := fun x => z + L x
  have hf : Continuous f := continuous_const.add L.continuous
  have hdf (x : E) : HasFDerivAt f L.toContinuousLinearMap x :=
    L.toContinuousLinearMap.hasFDerivAt.const_add z
  let A := K ∩ f ⁻¹' S
  have hK : IsCompact K := isCompact_Icc.prod isCompact_Icc
  have hA : IsCompact A := hK.inter_right (hS.preimage hf)
  have hAdim : dimH A < (d : ℝ≥0∞) := by
    let g : Coordinates m → E := fun y => L.symm (-z + y)
    have hg : ∃ c, LipschitzWith c g := ⟨_, L.symm.toContinuousLinearMap.lipschitz.comp
      (isometry_add_left (-z)).lipschitz⟩
    have hsub : A ⊆ g '' S := by
      intro x hx
      exact ⟨f x, hx.2, by simp [g, f]⟩
    obtain ⟨c, hc⟩ := hg
    exact ((dimH_mono hsub).trans (hc.dimH_image_le _)).trans_lt hdim
  have hreg (x : E) (hx : x ∈ K \ A) : f x ∈ T \ S :=
    ⟨hT hx.1, fun h => hx.2 ⟨hx.1, h⟩⟩
  let u := L (Pi.single 0 1, 0)
  let v := L (Pi.single 1 1, 0)
  let w := fun i : Fin (d + 1) => L (0, Pi.single i 1)
  let p := fun x => form u v (f x)
  let F := fun (i : Fin (d + 1)) (x : E) => ![p x, form v (w i) (f x), form (w i) u (f x)]
  have hdiff (a b : Coordinates m) (x : E) (hx : f x ∈ T \ S) :
      DifferentiableAt ℝ (fun x => form a b (f x)) x :=
    ((hclosed _ hx).1 a b).comp x (hdf x).differentiableAt
  have hc (i : Fin (d + 1)) (x : E) (hx : f x ∈ T \ S) (j : Fin 3) :
      DifferentiableAt ℝ (fun y => F i y j) x := by
    fin_cases j
    · exact hdiff u v x hx
    · exact hdiff v (w i) x hx
    · exact hdiff (w i) u x hx
  have hdiv (i : Fin (d + 1)) (x : E) (hx : x ∈ K \ A) :
      ∑ j, fderiv ℝ (F i) x (stepLinear i (Pi.single j 1)) j = 0 := by
    have h := hreg x hx
    have hC (a b : Coordinates m) :
        fderiv ℝ (fun y => form a b (f y)) x =
          (fderiv ℝ (form a b) (f x)).comp L.toContinuousLinearMap :=
      (((hclosed _ h).1 a b).hasFDerivAt.comp x (hdf x)).fderiv
    rw [fderiv_pi (hc i x h), Fin.sum_univ_three]
    obtain ⟨h0, h1, h2⟩ := basis_stepLinear i
    rw [h0, h1, h2]
    change fderiv ℝ (fun y => form u v (f y)) x (0, Pi.single i 1) +
      fderiv ℝ (fun y => form v (w i) (f y)) x (Pi.single 0 1, 0) +
      fderiv ℝ (fun y => form (w i) u (f y)) x (Pi.single 1 1, 0) = 0
    rw [hC, hC, hC]
    change fderiv ℝ (form u v) (f x) (w i) + fderiv ℝ (form v (w i)) (f x) u +
      fderiv ℝ (form (w i) u) (f x) v = 0
    linarith [(hclosed _ h).2 u v (w i)]
  have hB : IsCompact (boxSide ×ˢ unitBox (d + 1)) :=
    boxSide_compact.prod isCompact_Icc
  choose C hC using fun i => hB.exists_bound_of_continuousOn
    (show ContinuousOn (F i) (boxSide ×ˢ unitBox (d + 1)) from
      fun x hx => (differentiableAt_pi.2 (hc i x (hside hx))).continuousAt.continuousWithinAt)
  let C' := ∑ i, max (C i) 0
  have hC' : 0 ≤ C' := Finset.sum_nonneg fun _ _ => le_max_right _ _
  have hB' (i : Fin (d + 1)) (x : E) (hx : x ∈ K \ A) (j : Fin 2)
      (hj : x.1 j = -1 ∨ x.1 j = 1) : ‖F i x j.succ‖ ≤ C' := by
    have hh : x ∈ boxSide ×ˢ unitBox (d + 1) := ⟨⟨hx.1.1, j, hj⟩, hx.1.2⟩
    exact (norm_le_pi_norm (F i x) j.succ).trans ((hC i x hh).trans
      ((le_max_left _ _).trans (Finset.single_le_sum (fun i _ => le_max_right (C i) 0)
        (Finset.mem_univ i))))
  have hmeas' : Measurable (fun x => ENNReal.ofReal (p x)) := hmeas.comp hf.measurable
  have hfin := closed_form_slice_integrable hA hAdim F (fun _ _ => rfl)
    (fun x hx => (hdiff u v x (hreg x hx)).continuousAt.continuousWithinAt)
    (fun x hx => hnn _ (hreg x hx)) (hmeas'.indicator (hK.measurableSet.diff hA.measurableSet))
    (fun i x hx => differentiableAt_pi.2 (hc i x (hreg x hx))) hdiv hC' hB'
  apply lt_of_eq_of_lt _ hfin
  apply lintegral_congr_ae
  apply (ae_restrict_iff' hK.measurableSet).2
  exact Eventually.of_forall fun x hx => by
    by_cases h : x ∈ A
    · rw [indicator_of_notMem (show x ∉ K \ A from fun hh => hh.2 h)]
      exact (congrArg ENNReal.ofReal (hzS _ h.2 u v)).trans ENNReal.ofReal_zero
    · exact (indicator_of_mem (show x ∈ K \ A from ⟨hx, h⟩) (fun x => ENNReal.ofReal (p x))).symm



private theorem sh_norm_le {k : ℕ} (u v : Coordinates k) :
    ‖standardHermitian u v‖ ≤ (standardHermitian u u).re + (standardHermitian v v).re := by
  rw [sh_self_re, sh_self_re, ← Finset.sum_add_distrib]
  unfold standardHermitian
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ => ?_)
  rw [norm_mul, norm_star, Complex.normSq_eq_norm_sq, Complex.normSq_eq_norm_sq]
  nlinarith [sq_nonneg (‖u j‖ - ‖v j‖), sq_nonneg ‖u j‖, sq_nonneg ‖v j‖]

private theorem horizontalPair_norm_le {k : ℕ} {a : Coordinates k} (ha : a ≠ 0)
    (u v : Coordinates k) :
    ‖horizontalPair a u v‖ ≤ (horizontalPair a u u).re + (horizontalPair a v v).re := by
  let b := standardHermitian a a
  let w (u : Coordinates k) := u + (-(standardHermitian a u / b)) • a
  have hw (u : Coordinates k) : standardHermitian a (w u) = 0 := by
    simp only [w, b, sh_add_right, sh_smul_right]
    field_simp [sh_self_ne_zero ha]
    ring
  have he (u v : Coordinates k) : horizontalPair a u v = standardHermitian (w u) (w v) / b := by
    rw [← horizontalPair_scale_add (a := a) (u := u) (v := v) ha
      one_ne_zero (-(standardHermitian a u / b)) (-(standardHermitian a v / b))]
    simp only [one_smul]
    change horizontalPair a (w u) (w v) = _
    simp [horizontalPair, hw, b]
  have hb : 0 ≤ b.re := by
    rw [show b.re = ∑ j, Complex.normSq (a j) from sh_self_re a]
    exact Finset.sum_nonneg fun j _ => Complex.normSq_nonneg _
  have hbi : b.im = 0 := sh_self_im a
  have hbr : b = (b.re : ℂ) := Complex.ext (by simp) (by simpa using hbi)
  have hr (q : ℂ) : (q / b).re = q.re / b.re := by
    conv_lhs => rw [hbr]
    exact Complex.div_ofReal_re q b.re
  rw [he, he u u, he v v, norm_div, hr, hr, ← add_div]
  conv_lhs => rw [show ‖b‖ = b.re by
    conv_lhs => rw [hbr]
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hb]]
  exact div_le_div_of_nonneg_right (sh_norm_le _ _) hb

private theorem form_real_scale {m : ℕ} (A : Matrix (Fin m) (Fin m) ℂ)
    (r : ℝ) (u v : Coordinates m) :
    formValue A (r • u) (r • v) = r ^ 2 * formValue A u v := by
  have h : hermitianValue A (r • u) (r • v) = ((r : ℂ) ^ 2) * hermitianValue A u v := by
    simp only [hermitianValue, Pi.smul_apply, Complex.real_smul, star_mul,
      Complex.star_def, Complex.conj_ofReal, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    ring
  rw [formValue, h, ← Complex.ofReal_pow, Complex.mul_im]
  simp [formValue, pow_two, Complex.mul_re, Complex.mul_im]

private theorem basisPullback_entry {m n : ℕ} {s : Coordinates m → Coordinates (n + 1)}
    {z : Coordinates m} (L : Coordinates m ≃L[ℂ] Coordinates m)
    (i j : Fin m) :
    let D := LinearMap.toMatrix' L.toLinearEquiv.toLinearMap
    (D.conjTranspose * fubiniStudyPullback s z * D) i j =
      horizontalPair (s z) (fderiv ℂ s z (L (Pi.single i 1)))
        (fderiv ℂ s z (L (Pi.single j 1))) := by
  intro D
  have hcol (i : Fin m) : D.col i = L (Pi.single i 1) := by
    ext k
    simp [D, LinearMap.toMatrix'_apply, Pi.basisFun_apply]
  let b := fderiv ℂ s z
  have hexpand (u : Coordinates m) : b u = ∑ k, u k • b (Pi.single k 1) := by
    simp only [← map_smul b, ← map_sum b]
    congr 1
    ext k
    simp [Pi.single_apply, Finset.sum_ite_eq', mul_ite]
  rw [← hermitian_mul_conjTranspose_entry, ← hcol i, ← hcol j]
  change (∑ k, ∑ l, star (D k i) * horizontalPair (s z) (b (Pi.single k 1))
    (b (Pi.single l 1)) * D l j) = horizontalPair (s z) (b (D.col i)) (b (D.col j))
  rw [hexpand (D.col i), hexpand (D.col j), horizontalPair_sum_scale]
  rfl

private theorem trace_bound_entries {m : ℕ} {A B : Matrix (Fin m) (Fin m) ℂ}
    {C : ℝ} (hC : 0 ≤ C) (hA : ∀ i j, ‖A i j‖ ≤ C)
    (hB0 : ∀ i, 0 ≤ (B i i).re)
    (hB : ∀ i j, ‖B i j‖ ≤ (B i i).re + (B j j).re) :
    (A * B).trace.re / (m : ℝ) ≤ (2 * C * m ^ 2) * ∑ i, (B i i).re := by
  let S := ∑ i, (B i i).re
  have hS : 0 ≤ S := Finset.sum_nonneg fun i _ => hB0 i
  have hle (i : Fin m) : (B i i).re ≤ S :=
    Finset.single_le_sum (fun j _ => hB0 j) (Finset.mem_univ i)
  have hterm (i j : Fin m) : ‖A i j * B j i‖ ≤ C * (2 * S) := by
    rw [norm_mul]
    exact mul_le_mul (hA i j) ((hB j i).trans (by linarith [hle i, hle j])) (norm_nonneg _) hC
  have hn : ‖(A * B).trace‖ ≤ (2 * C * (m : ℝ) ^ 2) * S := by
    calc
      _ ≤ ∑ i, ∑ j, ‖A i j * B j i‖ := by
        unfold Matrix.trace Matrix.diag
        refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => ?_)
        exact norm_sum_le Finset.univ (fun j => A i j * B j i)
      _ ≤ ∑ _i : Fin m, ∑ _j : Fin m, C * (2 * S) :=
        Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => hterm i j
      _ = _ := by simp; ring
  by_cases hm : m = 0
  · subst m
    simp
  have hm' : (1 : ℝ) ≤ m := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hm
  have hR : 0 ≤ (2 * C * (m : ℝ) ^ 2) * S := by positivity
  exact (div_le_iff₀ (by linarith : (0 : ℝ) < m)).2
    (((Complex.re_le_norm _).trans hn).trans (le_mul_of_one_le_right hR hm'))



private theorem chartForm_measurable {m n : ℕ} {X : Type*} [TopologicalSpace X]
    [ChartedSpace (Coordinates m) X] {V : Set X} (hV : IsClosed V)
    {f : X → ProjectiveSpace n} (hf : IsHolomorphicOff (m := m) V f)
    (x : X) (u v : Coordinates m) :
    Measurable (fun z => ENNReal.ofReal (formValue (chartPullback hf x z) u v)) := by
  classical
  let O := chartPart (m := m) x Vᶜ
  let g := fun z => ENNReal.ofReal (formValue (chartPullback hf x z) u v)
  have hO : IsOpen O := chartPart_open x hV.isOpen_compl
  have hg : ContinuousOn g O := fun z hz =>
    (ENNReal.continuous_ofReal.continuousAt.comp
      ((chartForm_closed hf hz).1 u v).continuousAt).continuousWithinAt
  have hm := hg.measurable_piecewise (g := fun _ => (0 : ℝ≥0∞)) continuousOn_const hO.measurableSet
  convert hm using 1
  funext z
  by_cases hz : z ∈ O
  · simp [piecewise, hz, g]
  · simp [piecewise, hz, g, chartPullback, O, formValue, hermitianValue] at *

set_option maxHeartbeats 1200000 in
private theorem one_direction_local {k n : ℕ} {X : Type*} [TopologicalSpace X]
    [ChartedSpace (Coordinates (k + 2)) X] {V : Set X} (hV : IsClosed V)
    {f : X → ProjectiveSpace n} (hf : IsHolomorphicOff (m := k + 2) V f)
    (x : X) {z : Coordinates (k + 2)} {T S : Set (Coordinates (k + 2))}
    (hT : IsOpen T) (hz : z ∈ T) (hS : IsClosed S)
    (hdim : dimH S ≤ (2 * k : ℕ))
    (hSV : S ⊆ chartPart x V)
    (hreg : T \ S ⊆ chartPart x Vᶜ)
    (L : Coordinates (k + 2) ≃L[ℂ] Coordinates (k + 2)) (i : Fin (k + 2))
    (haxis : ∀ t : ℂ, t ≠ 0 → z + t • L (Pi.single i 1) ∉ S) :
    ∃ U : Set (Coordinates (k + 2)), IsOpen U ∧ z ∈ U ∧ U ⊆ T ∧
      (∫⁻ y in U, ENNReal.ofReal
        (formValue (chartPullback hf x y) (L (Pi.single i 1)) (Complex.I • L (Pi.single i 1)))) < ⊤ := by
  let L₀ := lineCoordinates i L
  have ha (a : Fin 2 → ℝ) (ha : a ≠ 0) : z + L₀ (a, 0) ∉ S := by
    rw [lineCoordinates_axis]
    apply haxis
    intro h
    apply ha
    funext j
    fin_cases j
    · exact congrArg Complex.re h
    · exact congrArg Complex.im h
  obtain ⟨r, s, hr, hs, hbox, hside⟩ := fit_slice_box L₀ hT hz hS ha
  let M := (boxScale (2 * k + 2) r s hr.ne' hs.ne').trans L₀
  let u := L (Pi.single i 1)
  have hM0 : M (Pi.single 0 1, 0) = r • u := by
    change L₀ (r • Pi.single 0 1, s • 0) = _
    rw [smul_zero, lineCoordinates_axis]
    have h : (⟨(r • (Pi.single 0 1 : Fin 2 → ℝ)) 0,
      (r • (Pi.single 0 1 : Fin 2 → ℝ)) 1⟩ : ℂ) = r := by
      apply Complex.ext <;> simp [Pi.smul_apply, Pi.single_apply] <;> norm_num
    rw [h]
    rfl
  have hM1 : M (Pi.single 1 1, 0) = r • (Complex.I • u) := by
    change L₀ (r • Pi.single 1 1, s • 0) = _
    rw [smul_zero, lineCoordinates_axis]
    have h : (⟨(r • (Pi.single 1 1 : Fin 2 → ℝ)) 0,
      (r • (Pi.single 1 1 : Fin 2 → ℝ)) 1⟩ : ℂ) = (r : ℂ) * Complex.I := by
      apply Complex.ext <;> simp [Pi.smul_apply, Pi.single_apply, Complex.mul_re, Complex.mul_im] <;> norm_num
    rw [h, mul_smul]
    rfl
  let form := fun u v y => formValue (chartPullback hf x y) u v
  have hdim' : dimH S < ((2 * k + 1 : ℕ) : ℝ≥0∞) :=
    hdim.trans_lt (by exact_mod_cast (Nat.lt_succ_self (2 * k)))
  have hnon : ∀ y ∈ T \ S, 0 ≤ form (M (Pi.single 0 1, 0)) (M (Pi.single 1 1, 0)) y := by
    intro y hy
    rw [hM0, hM1]
    change 0 ≤ formValue (chartPullback hf x y) (r • u) (r • (Complex.I • u))
    rw [form_real_scale]
    exact mul_nonneg (sq_nonneg _) (chartForm_line_nonneg hf (hreg hy) _)
  have hzero : ∀ y ∈ S, ∀ u v, form u v y = 0 := by
    intro y hy u v
    have hh := (hSV hy).2
    have hn : y ∉ chartPart (m := k + 2) x Vᶜ := fun hy' => hy'.2 hh
    simp [form, chartPullback, hn, formValue, hermitianValue]
  have hfin := closed_form_box (d := 2 * k + 1) M z hS hdim' hbox hside form hnon
    (chartForm_measurable hV hf x _ _) hzero (fun y hy => chartForm_closed hf (hreg hy))
  obtain ⟨U, hU, hzU, hsub, hUfin⟩ := lintegral_affine_box M z
    (fun y => ENNReal.ofReal (form (M (Pi.single 0 1, 0)) (M (Pi.single 1 1, 0)) y)) hfin
  refine ⟨U, hU, hzU, hsub.trans (image_subset_iff.mpr hbox), ?_⟩
  let g := fun y => ENNReal.ofReal (form u (Complex.I • u) y)
  have hg : Measurable g := chartForm_measurable hV hf x _ _
  have heq : (fun y => ENNReal.ofReal (form (M (Pi.single 0 1, 0)) (M (Pi.single 1 1, 0)) y)) =
      fun y => ENNReal.ofReal (r ^ 2) * g y := by
    funext y
    rw [hM0, hM1]
    change ENNReal.ofReal (formValue (chartPullback hf x y) (r • u) (r • (Complex.I • u))) = _
    rw [form_real_scale, ENNReal.ofReal_mul (sq_nonneg _)]
  simp only [heq, lintegral_const_mul _ hg] at hUfin
  change (∫⁻ y in U, g y) < ⊤
  by_contra! h
  have hh : (∫⁻ y in U, g y) = ⊤ := top_unique h
  rw [hh, ENNReal.mul_top (by simp [hr.ne'])] at hUfin
  exact hUfin.false



private theorem mixedDensity_zero {m n : ℕ} {X : Type*} [TopologicalSpace X]
    [ChartedSpace (Coordinates m) X] {V : Set X} {f : X → ProjectiveSpace n}
    (hf : IsHolomorphicOff V f)
    (G : X → Coordinates m → Matrix (Fin m) (Fin m) ℂ) {x : X} (hx : x ∈ V) :
    mixedDensity V f hf G x = 0 := by
  have hz : chartAt (Coordinates m) x x ∉ chartPart x Vᶜ := by
    intro hz
    have h := hz.2
    change (chartAt (Coordinates m) x).symm (chartAt (Coordinates m) x x) ∉ V at h
    rw [(chartAt (Coordinates m) x).left_inv (mem_chart_source _ x)] at h
    exact h hx
  simp [mixedDensity, hz]

private theorem finite_lintegral_of_open_cover {X : Type*} [TopologicalSpace X]
    [CompactSpace X] [MeasurableSpace X] {μ : Measure X} {g : X → ℝ≥0∞}
    (h : ∀ x : X, ∃ U : Set X, IsOpen U ∧ x ∈ U ∧ (∫⁻ y in U, g y ∂μ) < ⊤) :
    (∫⁻ y, g y ∂μ) < ⊤ := by
  classical
  choose U hU hx hfin using h
  have cover : (univ : Set X) ⊆ ⋃ i, U i := fun x _ => mem_iUnion.2 ⟨x, hx x⟩
  obtain ⟨t, ht⟩ := isCompact_univ.elim_finite_subcover U hU cover
  have ht' : (⋃ i : ↥t, U i) = univ := by
    apply eq_univ_of_univ_subset
    intro x _
    obtain ⟨i, hi⟩ := mem_iUnion.1 (ht (mem_univ x))
    obtain ⟨hit, hxi⟩ := mem_iUnion.1 hi
    exact mem_iUnion.2 ⟨⟨i, hit⟩, hxi⟩
  calc
    (∫⁻ y, g y ∂μ) = ∫⁻ y in ⋃ i : ↥t, U i, g y ∂μ := by
      rw [ht', Measure.restrict_univ]
    _ ≤ ∑' i : ↥t, ∫⁻ y in U i, g y ∂μ := lintegral_iUnion_le _ _
    _ < ⊤ := by
      rw [tsum_fintype, ENNReal.sum_lt_top]
      exact fun i _ => hfin i

private theorem chart_transfer_integral {m : ℕ} {X : Type*} [TopologicalSpace X]
    [ChartedSpace (Coordinates m) X] [MeasurableSpace X] [BorelSpace X]
    {G : X → Coordinates m → Matrix (Fin m) (Fin m) ℂ} {μ : Measure X}
    (hG : IsKahlerMetric G) (hμ : IsKahlerVolume G μ) (x : X)
    {K U : Set (Coordinates m)} (hK : IsCompact K)
    (hKT : K ⊆ (chartAt (Coordinates m) x).target)
    (hU : IsOpen U) (hUK : U ⊆ K) {g : Coordinates m → ℝ≥0∞} (hg : Measurable g)
    (hfin : (∫⁻ y in U, g y) < ⊤) :
    (∫⁻ p in (chartAt (Coordinates m) x).source ∩ (chartAt (Coordinates m) x) ⁻¹' U,
        g (chartAt (Coordinates m) x p) ∂μ) < ⊤ := by
  let e := chartAt (Coordinates m) x
  let W := e.source ∩ e ⁻¹' U
  have hW : IsOpen W := e.continuousOn.isOpen_inter_preimage e.open_source hU
  have he : AEMeasurable e (μ.restrict e.source) :=
    aemeasurable_restrict_of_measurable_subtype e.open_source.measurableSet
      (continuousOn_iff_continuous_restrict.mp e.continuousOn).measurable
  have heW : AEMeasurable e (μ.restrict W) :=
    he.mono_measure (Measure.restrict_mono inter_subset_left le_rfl)
  have hmap : Measure.map e (μ.restrict W) = (Measure.map e (μ.restrict e.source)).restrict U := by
    ext B hB
    rw [Measure.map_apply_of_aemeasurable heW hB, Measure.restrict_apply' hW.measurableSet,
      Measure.restrict_apply hB, Measure.map_apply_of_aemeasurable he (hB.inter hU.measurableSet),
      Measure.restrict_apply' e.open_source.measurableSet]
    apply congrArg μ
    refine Set.ext fun p => ?_
    simp only [W, mem_inter_iff, mem_preimage]
    tauto
  have hreal : ContinuousOn (fun y => (m.factorial : ℝ) * (G x y).det.re) e.target := by
    have hc : ContinuousOn (G x) e.target := continuousOn_pi.2 fun i =>
      continuousOn_pi.2 fun j => (hG.1 x i j).continuousOn
    exact continuousOn_const.mul (Complex.continuous_re.comp_continuousOn
      ((continuous_id.matrix_det : Continuous fun A : Matrix (Fin m) (Fin m) ℂ => A.det).comp_continuousOn hc))
  obtain ⟨C, hC⟩ := hK.exists_bound_of_continuousOn (hreal.mono hKT)
  let d := fun y => ENNReal.ofReal ((m.factorial : ℝ) * (G x y).det.re)
  have hd : ∀ᵐ y ∂(volume.restrict U), d y ≤ ENNReal.ofReal C :=
    (ae_restrict_iff' hU.measurableSet).2 (Eventually.of_forall fun y hy =>
      ENNReal.ofReal_le_ofReal ((le_abs_self _).trans
        (by simpa only [Real.norm_eq_abs] using hC y (hUK hy))))
  have hmap' : Measure.map e (μ.restrict W) = (volume.restrict U).withDensity d := by
    rw [hmap, hμ x, restrict_withDensity hU.measurableSet, Measure.restrict_restrict hU.measurableSet,
      inter_eq_left.mpr (hUK.trans hKT)]
  change (∫⁻ p in W, g (e p) ∂μ) < ⊤
  rw [← lintegral_map' hg.aemeasurable heW, hmap']
  calc
    _ ≤ ∫⁻ y, g y ∂(volume.restrict U).withDensity (fun _ => ENNReal.ofReal C) :=
      lintegral_mono' (withDensity_mono hd) le_rfl
    _ < ⊤ := by
      rw [withDensity_const, lintegral_smul_measure]
      exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top hfin

private theorem basis_density_bound {m n : ℕ} {X : Type*} [TopologicalSpace X]
    [ChartedSpace (Coordinates m) X] [IsManifold 𝓘(ℂ, Coordinates m) (∞ : ℕ∞ω) X]
    {V : Set X} {f : X → ProjectiveSpace n} {G : X → Coordinates m → Matrix (Fin m) (Fin m) ℂ}
    (hf : IsHolomorphicOff (m := m) V f) (hG : IsKahlerMetric G)
    (x : X) (L : Coordinates m ≃L[ℂ] Coordinates m)
    {K : Set (Coordinates m)} (hK : IsCompact K)
    (hKT : K ⊆ (chartAt (Coordinates m) x).target) :
    ∃ C : ℝ≥0∞, C < ⊤ ∧
      ∀ p ∈ (chartAt (Coordinates m) x).source,
        (chartAt (Coordinates m) x) p ∈ K →
        mixedDensity V f hf G p ≤ C * ∑ i : Fin m, ENNReal.ofReal
          (formValue (chartPullback hf x ((chartAt (Coordinates m) x) p))
            (L (Pi.single i 1)) (Complex.I • L (Pi.single i 1))) := by
  let e := chartAt (Coordinates m) x
  let D := LinearMap.toMatrix' L.toLinearEquiv.toLinearMap
  let A := fun y => D.conjTranspose * G x y * D
  have hD : IsUnit D.det := by
    simpa [D] using L.toLinearEquiv.isUnit_det (Pi.basisFun ℂ (Fin m)) (Pi.basisFun ℂ (Fin m))
  have hD' : IsUnit D.conjTranspose.det := by
    rw [Matrix.det_conjTranspose]
    exact isUnit_iff_ne_zero.2 (star_ne_zero.mpr hD.ne_zero)
  have hdet (y : Coordinates m) (hy : y ∈ e.target) : IsUnit (A y).det := by
    simp only [A, Matrix.det_mul]
    exact (hD'.mul (metric_det_unit (hG.2.1 x y hy).2)).mul hD
  have hA : ContinuousOn A e.target := by
    have hG' : ContinuousOn (G x) e.target := continuousOn_pi.2 fun i =>
      continuousOn_pi.2 fun j => (hG.1 x i j).continuousOn
    rw [continuousOn_iff_continuous_restrict] at hG' ⊢
    exact (continuous_const.matrix_mul hG').matrix_mul continuous_const
  have hI : ContinuousOn (fun y => (A y)⁻¹) e.target := by
    intro y hy
    have hi : ContinuousAt Ring.inverse (A y).det := by
      rw [show (Ring.inverse : ℂ → ℂ) = Inv.inv from funext fun t => by rw [Ring.inverse_eq_inv]]
      exact continuousAt_inv₀ (hdet _ hy).ne_zero
    exact (continuousAt_matrix_inv (A y) hi).comp_continuousWithinAt (hA y hy)
  let J (y : Coordinates m) : Fin m → Fin m → ℂ := fun i j => (A y)⁻¹ i j
  have hJ : ContinuousOn J e.target := by
    refine continuousOn_pi.2 fun i => continuousOn_pi.2 fun j => ?_
    have hrow : Continuous (fun M : Matrix (Fin m) (Fin m) ℂ => (M i : Fin m → ℂ)) :=
      continuous_apply i
    exact (continuous_apply j).comp_continuousOn (hrow.comp_continuousOn hI)
  obtain ⟨C, hC⟩ := hK.exists_bound_of_continuousOn (hJ.mono hKT)
  let C' := 2 * max C 0 * (m : ℝ) ^ 2
  have hC' : 0 ≤ C' := by dsimp [C']; positivity
  refine ⟨ENNReal.ofReal C', ENNReal.ofReal_lt_top, fun p hp hy => ?_⟩
  let y := e p
  by_cases hv : p ∈ V
  · rw [mixedDensity_zero hf G hv]
    exact zero_le
  have hy' : y ∈ chartPart x Vᶜ := ⟨e.map_source hp, by
    change e.symm (e p) ∈ Vᶜ
    rwa [e.left_inv hp]⟩
  obtain ⟨s, hs⟩ := hf x y hy'
  have hs' := hs
  obtain ⟨W, hW, hyW, _, hsa, hsl⟩ := hs'
  let F := fubiniStudyPullback s y
  let B := D.conjTranspose * F * D
  have hB (i j : Fin m) : B i j =
      horizontalPair (s y) (fderiv ℂ s y (L (Pi.single i 1)))
        (fderiv ℂ s y (L (Pi.single j 1))) := basisPullback_entry (s := s) (z := y) L i j
  have hB' (i : Fin m) : (B i i).re =
      formValue (chartPullback hf x y) (L (Pi.single i 1)) (Complex.I • L (Pi.single i 1)) := by
    rw [chartPullback_eq hf hs, ← liftForm_eq_matrix (hsa _ hyW).differentiableAt,
      liftForm_line (hsa _ hyW).differentiableAt, hB]
  have hp' := mixedDensity_in_chart hf hG hp hs
  change mixedDensity V f hf G p = ENNReal.ofReal (((G x y)⁻¹ * F).trace.re / (m : ℝ)) at hp'
  rw [hp', ← trace_congr (F := F) (metric_det_unit (hG.2.1 x y (e.map_source hp)).2)
    (hdet y (e.map_source hp))]
  change ENNReal.ofReal (((A y)⁻¹ * B).trace.re / (m : ℝ)) ≤ _
  have hb0 (i : Fin m) : 0 ≤ (B i i).re := by rw [hB']; exact chartForm_line_nonneg hf hy' _
  have ha (i j : Fin m) : ‖(A y)⁻¹ i j‖ ≤ max C 0 :=
    (norm_le_pi_norm (J y i) j).trans ((norm_le_pi_norm (J y) i).trans
      ((hC y hy).trans (le_max_left _ _)))
  have hb (i j : Fin m) : ‖B i j‖ ≤ (B i i).re + (B j j).re := by
    rw [hB i j, hB i i, hB j j]
    exact horizontalPair_norm_le (hsl y hyW).choose _ _
  refine (ENNReal.ofReal_le_ofReal (trace_bound_entries (le_max_right C 0) ha hb0 hb)).trans_eq ?_
  rw [ENNReal.ofReal_mul hC', ENNReal.ofReal_sum_of_nonneg (fun i _ => hb0 i)]
  simp only [hB']
  rfl

private theorem singular_local_finiteness {m n : ℕ} {X : Type*} [TopologicalSpace X]
    [ChartedSpace (Coordinates m) X] [T2Space X]
    [IsManifold 𝓘(ℂ, Coordinates m) (∞ : ℕ∞ω) X] [MeasurableSpace X] [BorelSpace X]
    {V : Set X} {f : X → ProjectiveSpace n} {G : X → Coordinates m → Matrix (Fin m) (Fin m) ℂ}
    {μ : Measure X} (hV : IsAnalyticOfCodimTwo (m := m) V)
    (hf : IsHolomorphicOff (m := m) V f) (hG : IsKahlerMetric G) (hμ : IsKahlerVolume G μ)
    {x : X} (hx : x ∈ V) :
    ∃ U : Set X, IsOpen U ∧ x ∈ U ∧ (∫⁻ p in U, mixedDensity V f hf G p ∂μ) < ⊤ := by
  classical
  have hdim := (hV.2 x).1
  have hmem : chartAt (Coordinates m) x x ∈ chartPart x V :=
    ⟨(chartAt (Coordinates m) x).map_source (mem_chart_source _ x), by
      change (chartAt (Coordinates m) x).symm (chartAt (Coordinates m) x x) ∈ V
      rwa [(chartAt (Coordinates m) x).left_inv (mem_chart_source _ x)]⟩
  rcases hdim with he | ⟨hm, hdim⟩
  · simp [he] at hmem
  obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le hm
  have hm' : m = k + 2 := by omega
  clear hk
  subst m
  let e := chartAt (Coordinates (k + 2)) x
  let z := e x
  have he : x ∈ e.source := mem_chart_source _ x
  obtain ⟨δ, hδ, hδT⟩ := Metric.mem_nhds_iff.1 (e.open_target.mem_nhds (e.map_source he))
  let r := δ / 2
  have hr : 0 < r := by dsimp [r]; positivity
  let K := closedBall z r
  let T := ball z r
  have hK : IsCompact K := isCompact_closedBall _ _
  have hKT : K ⊆ e.target := (closedBall_subset_ball (by dsimp [r]; linarith)).trans hδT
  let S := K ∩ e.symm ⁻¹' V
  have hSV : S ⊆ chartPart x V := fun _ hy => ⟨hKT hy.1, hy.2⟩
  have hS : IsClosed S := by
    have hc : Continuous (fun y : K => e.symm y) :=
      continuousOn_iff_continuous_restrict.mp (e.continuousOn_symm.mono hKT)
    convert hK.isClosed.isClosedMap_subtype_val _ (hV.1.preimage hc) using 1
    ext y
    simp [S, and_comm]
  have hSd : dimH S ≤ (2 * k : ℕ) := by
    refine (dimH_mono hSV).trans ?_
    simpa using hdim
  have hreg : T \ S ⊆ chartPart x Vᶜ := fun y hy =>
    ⟨hKT (ball_subset_closedBall hy.1), fun h => hy.2 ⟨ball_subset_closedBall hy.1, h⟩⟩
  obtain ⟨L, hL⟩ := good_basis hSd z
  choose U hU hzU hUT hfin using fun i =>
    one_direction_local hV.1 hf x (T := T) (z := z) (S := S) isOpen_ball (mem_ball_self hr) hS hSd hSV hreg L i (hL i)
  let W := ⋂ i, U i
  have hW : IsOpen W := isOpen_iInter_of_finite hU
  have hzW : z ∈ W := mem_iInter.2 hzU
  have hWK : W ⊆ K := (iInter_subset U 0).trans ((hUT 0).trans ball_subset_closedBall)
  let g (i : Fin (k + 2)) := fun y => ENNReal.ofReal
    (formValue (chartPullback hf x y) (L (Pi.single i 1)) (Complex.I • L (Pi.single i 1)))
  have hg (i) : Measurable (g i) := chartForm_measurable hV.1 hf x _ _
  let g' := fun y => ∑ i, g i y
  have hg' : Measurable g' := Finset.measurable_sum _ fun i _ => hg i
  have hfin' : (∫⁻ y in W, g' y) < ⊤ := by
    change (∫⁻ y in W, ∑ i, g i y) < ⊤
    rw [lintegral_finsetSum _ (fun i _ => hg i), ENNReal.sum_lt_top]
    exact fun i _ => (lintegral_mono_set (iInter_subset U i)).trans_lt (hfin i)
  let W' := e.source ∩ e ⁻¹' W
  have hW' : IsOpen W' := e.continuousOn.isOpen_inter_preimage e.open_source hW
  refine ⟨W', hW', ⟨he, hzW⟩, ?_⟩
  obtain ⟨C, hC, hbound⟩ := basis_density_bound hf hG x L hK hKT
  have hchart := chart_transfer_integral hG hμ x hK hKT hW hWK (g := fun y => C * g' y) (measurable_const.mul hg') (by
      rw [lintegral_const_mul _ hg']
      exact ENNReal.mul_lt_top hC hfin')
  refine (lintegral_mono_ae ((ae_restrict_iff' hW'.measurableSet).2
    (Eventually.of_forall fun p hp => hbound p hp.1 (hWK hp.2)))).trans_lt hchart



theorem OMA.solution : type_of% @OMA.S_mo_311936.main := by
  intro m n X _ _ _ _ _ _ _ _ hm V hV f hf G hG μ hμ
  have heq : (∫⁻ x, mixedDensity V f hf G x ∂μ) =
      ∫⁻ x in Vᶜ, mixedDensity V f hf G x ∂μ := by
    rw [← lintegral_indicator hV.1.isOpen_compl.measurableSet]
    apply lintegral_congr
    intro x
    by_cases hx : x ∈ V
    · rw [mixedDensity_zero hf G hx, indicator_of_notMem (by simpa using hx)]
    · exact (indicator_of_mem hx _).symm
  refine ⟨heq, heq ▸ finite_lintegral_of_open_cover ?_⟩
  intro x
  by_cases hx : x ∈ V
  · exact singular_local_finiteness hV hf hG hμ hx
  · exact regular_local_finiteness hf hG hμ hx
