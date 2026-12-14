import OMAStatements.S_mo_463794
/- References:
Peter Schneider, Nonarchimedean Functional Analysis, Proposition 9.2 (2002), https://doi.org/10.1007/978-3-662-04728-6
Kiran S. Kedlaya, A little p-adic functional analysis, part 2, Tensor products (2004), https://kskedlaya.org/18.727/p-adic2.pdf
-/

open scoped TensorProduct
open OMA.S_mo_463794
namespace OMA.Mo463794Proof

section
variable {p : ℕ} [Fact p.Prime] {M L : Type*}
  [SeminormedAddCommGroup M] [NormedSpace ℚ_[p] M]
  [SeminormedAddCommGroup L] [NormedSpace ℚ_[p] L]

private abbrev radii (z : M ⊗[ℚ_[p]] L) : Set ℝ :=
  {r | 0 ≤ r ∧ ∃ l : List (M × L),
    z = (l.map fun x => x.1 ⊗ₜ[ℚ_[p]] x.2).sum ∧ ∀ x ∈ l, ‖x.1‖ * ‖x.2‖ ≤ r}

private theorem radii_bdd (z : M ⊗[ℚ_[p]] L) : BddBelow (radii z) :=
  ⟨0, fun _ hr => hr.1⟩

private theorem radii_zero : 0 ∈ radii (0 : M ⊗[ℚ_[p]] L) :=
  ⟨le_rfl, [], rfl, by simp⟩

private theorem radii_tmul (x : M) (y : L) : ‖x‖ * ‖y‖ ∈ radii (x ⊗ₜ[ℚ_[p]] y) :=
  ⟨mul_nonneg (norm_nonneg _) (norm_nonneg _), [(x, y)], by simp, by simp⟩

private theorem radii_add {x y : M ⊗[ℚ_[p]] L} {r s : ℝ}
    (hr : r ∈ radii x) (hs : s ∈ radii y) : max r s ∈ radii (x + y) := by
  obtain ⟨hr, lx, rfl, hx⟩ := hr
  obtain ⟨hs, ly, rfl, hy⟩ := hs
  refine ⟨hr.trans (le_max_left ..), lx ++ ly, by simp, ?_⟩
  intro a ha
  rcases List.mem_append.mp ha with ha | ha
  · exact (hx a ha).trans (le_max_left ..)
  · exact (hy a ha).trans (le_max_right ..)

private theorem radii_nonempty (z : M ⊗[ℚ_[p]] L) : (radii z).Nonempty := by
  induction z using TensorProduct.induction_on with
  | zero => exact ⟨0, radii_zero⟩
  | tmul x y => exact ⟨_, radii_tmul x y⟩
  | add x y hx hy =>
    obtain ⟨r, hr⟩ := hx
    obtain ⟨s, hs⟩ := hy
    exact ⟨_, radii_add hr hs⟩

private theorem tensor_nonneg (z : M ⊗[ℚ_[p]] L) : 0 ≤ tensorNorm z :=
  le_csInf (radii_nonempty z) fun _ hr => hr.1

private theorem tensor_zero : tensorNorm (0 : M ⊗[ℚ_[p]] L) = 0 :=
  le_antisymm (csInf_le (radii_bdd _) radii_zero) (tensor_nonneg _)

private theorem tensor_add (x y : M ⊗[ℚ_[p]] L) :
    tensorNorm (x + y) ≤ max (tensorNorm x) (tensorNorm y) := by
  refine le_of_forall_pos_le_add fun ε hε => ?_
  obtain ⟨r, hr, hrt⟩ := exists_lt_of_csInf_lt (radii_nonempty x)
    (lt_add_of_pos_right (tensorNorm x) hε)
  obtain ⟨s, hs, hst⟩ := exists_lt_of_csInf_lt (radii_nonempty y)
    (lt_add_of_pos_right (tensorNorm y) hε)
  refine (csInf_le (radii_bdd _) (radii_add hr hs)).trans (max_le ?_ ?_)
  · exact hrt.le.trans (add_le_add_left (le_max_left ..) _)
  · exact hst.le.trans (add_le_add_left (le_max_right ..) _)

private theorem radii_smul (a : ℚ_[p]) {x : M ⊗[ℚ_[p]] L} {r : ℝ}
    (hr : r ∈ radii x) : ‖a‖ * r ∈ radii (a • x) := by
  obtain ⟨hr, l, rfl, hl⟩ := hr
  refine ⟨mul_nonneg (norm_nonneg _) hr, l.map (fun v => (a • v.1, v.2)), ?_, ?_⟩
  · induction l with
    | nil => simp
    | cons b l ih =>
      have ht := ih (fun v hv => hl v (List.mem_cons_of_mem _ hv))
      simp only [List.map_cons, List.sum_cons, smul_add, ht, TensorProduct.smul_tmul']
  · intro v hv
    obtain ⟨w, hw, rfl⟩ := List.mem_map.mp hv
    dsimp
    rw [norm_smul, mul_assoc]
    exact mul_le_mul_of_nonneg_left (hl w hw) (norm_nonneg _)

private theorem tensor_smul (a : ℚ_[p]) (x : M ⊗[ℚ_[p]] L) :
    tensorNorm (a • x) ≤ ‖a‖ * tensorNorm x := by
  by_cases ha : a = 0
  · simp [ha, tensor_zero]
  have hp : 0 < ‖a‖ := norm_pos_iff.mpr ha
  refine le_of_forall_pos_le_add fun ε hε => ?_
  obtain ⟨r, hr, hrt⟩ := exists_lt_of_csInf_lt (radii_nonempty x)
    (lt_add_of_pos_right (tensorNorm x) (div_pos hε hp))
  refine (csInf_le (radii_bdd _) (radii_smul a hr)).trans ?_
  apply le_of_lt
  calc
    ‖a‖ * r < ‖a‖ * (tensorNorm x + ε / ‖a‖) := mul_lt_mul_of_pos_left hrt hp
    _ = ‖a‖ * tensorNorm x + ε := by field_simp

private noncomputable def tensorSeminorm : Seminorm ℚ_[p] (M ⊗[ℚ_[p]] L) :=
  Seminorm.ofSMulLE tensorNorm tensor_zero
    (fun x y => (tensor_add x y).trans
      (max_le (le_add_of_nonneg_right (tensor_nonneg y)) (le_add_of_nonneg_left (tensor_nonneg x))))
    tensor_smul

private noncomputable abbrev tensorGroup : SeminormedAddCommGroup (M ⊗[ℚ_[p]] L) :=
  (tensorSeminorm (p := p) (M := M) (L := L)).toAddGroupSeminorm.toSeminormedAddCommGroup

private theorem tensor_dist :
    letI := tensorGroup (p := p) (M := M) (L := L)
    ∀ x y : M ⊗[ℚ_[p]] L, dist x y = tensorNorm (x - y) := by
  letI := tensorGroup (p := p) (M := M) (L := L)
  intro x y
  rw [dist_eq_norm]
  rfl

private theorem tensor_ultra :
    letI := tensorGroup (p := p) (M := M) (L := L)
    IsUltrametricDist (M ⊗[ℚ_[p]] L) := by
  letI := tensorGroup (p := p) (M := M) (L := L)
  constructor
  intro x y z
  rw [tensor_dist, tensor_dist, tensor_dist, ← sub_add_sub_cancel x y z]
  exact tensor_add _ _

private theorem tensor_space :
    letI := tensorGroup (p := p) (M := M) (L := L)
    Nonempty (NormedSpace ℚ_[p] (M ⊗[ℚ_[p]] L)) := by
  letI := tensorGroup (p := p) (M := M) (L := L)
  exact ⟨@NormedSpace.mk _ _ _ _ (TensorProduct.instModule) tensor_smul⟩

end

section
variable {K E : Type*} [NormedField K] [ProperSpace K] [IsUltrametricDist K]
  [NormedAddCommGroup E] [NormedSpace K E] [IsUltrametricDist E]

private abbrev Contractive (f : E →ₗ.[K] K) : Prop :=
  ∀ y : f.domain, ‖f y‖ ≤ ‖(y : E)‖

private theorem compatibleValue (f : E →ₗ.[K] K) (hf : Contractive f) (x : E) :
    ∃ b : K, ∀ y : f.domain, ‖b - f y‖ ≤ ‖x - (y : E)‖ := by
  -- Each ball expresses the contraction bound on a difference with the new vector.
  let balls := fun y : f.domain => Metric.closedBall (f y) ‖x - (y : E)‖
  have hsub (y z : f.domain) (h : ‖x - (y : E)‖ ≤ ‖x - (z : E)‖) :
      balls y ⊆ balls z := by
    intro b hb
    change dist b (f y) ≤ ‖x - (y : E)‖ at hb
    change dist b (f z) ≤ ‖x - (z : E)‖
    have hyz : dist (f y) (f z) ≤ ‖x - (z : E)‖ := by
      rw [dist_eq_norm]
      change ‖f.toFun y - f.toFun z‖ ≤ _
      rw [← map_sub]
      apply (hf (y - z)).trans
      change ‖(y : E) - (z : E)‖ ≤ ‖x - (z : E)‖
      rw [← dist_eq_norm]
      apply (IsUltrametricDist.dist_triangle_max (y : E) x (z : E)).trans
      apply max_le
      · rwa [dist_comm, dist_eq_norm]
      · rw [dist_eq_norm]
    exact (IsUltrametricDist.dist_triangle_max b (f y) (f z)).trans
      (max_le (hb.trans h) hyz)
  obtain ⟨b, hb⟩ := IsCompact.nonempty_iInter_of_directed_nonempty_isCompact_isClosed
    balls (fun y z => by
      rcases le_total ‖x - (y : E)‖ ‖x - (z : E)‖ with h | h
      · exact ⟨y, Set.Subset.rfl, hsub y z h⟩
      · exact ⟨z, hsub z y h, Set.Subset.rfl⟩)
    (fun y => ⟨f y, Metric.mem_closedBall.mpr (by simp)⟩)
    (fun _ => isCompact_closedBall _ _) (fun _ => Metric.isClosed_closedBall)
  refine ⟨b, fun y => ?_⟩
  have hy := Set.mem_iInter.mp hb y
  simpa only [balls, Metric.mem_closedBall, dist_eq_norm] using hy

private theorem extendStep (f : E →ₗ.[K] K) (hf : Contractive f)
    (x : E) (hx : x ∉ f.domain) :
    ∃ g : E →ₗ.[K] K, f ≤ g ∧ Contractive g ∧ x ∈ g.domain := by
  obtain ⟨b, hb⟩ := compatibleValue f hf x
  let g := f.supSpanSingleton x b hx
  refine ⟨g, LinearPMap.left_le_sup .., ?_, ?_⟩
  · rintro ⟨z, hz⟩
    rw [LinearPMap.domain_supSpanSingleton] at hz
    obtain ⟨u, hu, v, hv, rfl⟩ := Submodule.mem_sup.mp hz
    obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.mp hv
    change ‖g ⟨u + a • x, _⟩‖ ≤ ‖u + a • x‖
    rw [LinearPMap.supSpanSingleton_apply_mk]
    change ‖f ⟨u, hu⟩ + a * b‖ ≤ ‖u + a • x‖
    by_cases ha : a = 0
    · simpa [ha] using hf ⟨u, hu⟩
    let y : f.domain := (-a⁻¹) • (⟨u, hu⟩ : f.domain)
    have hE : a • (x - (y : E)) = u + a • x := by
      change a • (x - (-a⁻¹) • u) = _
      rw [smul_sub, smul_smul, mul_neg, mul_inv_cancel₀ ha, neg_smul, one_smul, sub_neg_eq_add,
        add_comm]
    have hK : a * (b - f y) = f ⟨u, hu⟩ + a * b := by
      change a * (b - f.toFun ((-a⁻¹) • (⟨u, hu⟩ : f.domain))) = _
      rw [map_smul, smul_eq_mul, mul_sub, ← mul_assoc, mul_neg, mul_inv_cancel₀ ha, neg_mul,
        one_mul, sub_neg_eq_add, add_comm]
      rfl
    rw [← hK, ← hE, norm_mul, norm_smul]
    exact mul_le_mul_of_nonneg_left (hb y) (norm_nonneg _)
  · rw [LinearPMap.domain_supSpanSingleton]
    exact (le_sup_right : K ∙ x ≤ f.domain ⊔ K ∙ x) (Submodule.mem_span_singleton_self x)

private theorem existsContractiveExtension (f : E →ₗ.[K] K) (hf : Contractive f) :
    ∃ G : E →ₗ[K] K, (∀ x, ‖G x‖ ≤ ‖x‖) ∧ ∀ y : f.domain, G y = f y := by
  let S : Set (E →ₗ.[K] K) := {g | Contractive g}
  obtain ⟨m, hfm, hm⟩ := zorn_le_nonempty₀ S (fun c hcs hc y hy => by
    let g := LinearPMap.sSup c hc.directedOn
    refine ⟨g, ?_, fun z hz => LinearPMap.le_sSup hc.directedOn hz⟩
    rintro ⟨x, hx⟩
    obtain ⟨l, hl, hxl⟩ :=
      (LinearPMap.mem_domain_sSup_iff ⟨y, hy⟩ hc.directedOn).mp hx
    change ‖g ⟨x, hx⟩‖ ≤ ‖x‖
    rw [LinearPMap.sSup_apply hc.directedOn hl (⟨x, hxl⟩ : l.domain)]
    exact hcs hl ⟨x, hxl⟩) f hf
  have hall (x : E) : x ∈ m.domain := by
    by_contra hx
    obtain ⟨g, hmg, hg, hxg⟩ := extendStep m hm.prop x hx
    have h : g = m := (hm.eq_of_le hg hmg).symm
    exact hx (h ▸ hxg)
  obtain ⟨G, hG⟩ := m.toFun.exists_extend
  have hval (y : m.domain) : G y = m y := LinearMap.congr_fun hG y
  refine ⟨G, fun x => ?_, fun y => ?_⟩
  · rw [show G x = m ⟨x, hall x⟩ from hval ⟨x, hall x⟩]
    exact hm.prop ⟨x, hall x⟩
  · rw [show G y = m ⟨y, hall y⟩ from hval ⟨y, hall y⟩]
    exact (hfm.2 rfl).symm

private theorem existsContractiveRetraction (x : E) (hx : ‖x‖ = 1) :
    ∃ G : E →ₗ[K] K, (∀ y, ‖G y‖ ≤ ‖y‖) ∧ G x = 1 := by
  have hne : x ≠ 0 := by
    intro h
    simp [h] at hx
  let f : E →ₗ.[K] K := LinearPMap.mkSpanSingleton x 1 hne
  have hd : f.domain = K ∙ x := LinearPMap.domain_mkSpanSingleton ..
  have hmem : x ∈ f.domain := hd ▸ Submodule.mem_span_singleton_self x
  let u : f.domain := ⟨x, hmem⟩
  have hu : f u = 1 := LinearPMap.mkSpanSingleton_apply K K hne 1
  have hf : Contractive f := by
    rintro ⟨y, hy⟩
    obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.mp (hd ▸ hy)
    change ‖f.toFun (a • u)‖ ≤ ‖a • x‖
    rw [map_smul, norm_smul, norm_smul]
    change ‖a‖ * ‖f u‖ ≤ ‖a‖ * ‖x‖
    rw [hu, hx, norm_one]
  obtain ⟨G, hG, hval⟩ := existsContractiveExtension f hf
  exact ⟨G, hG, (hval u).trans hu⟩

end

private theorem cpUltra (p : ℕ) [Fact p.Prime] : IsUltrametricDist (Cp p) := by
  letI : IsUltrametricDist (QpBar p) :=
    IsUltrametricDist.isUltrametricDist_of_isNonarchimedean_norm (by
      change IsNonarchimedean (spectralNorm ℚ_[p] (QpBar p))
      exact isNonarchimedean_spectralNorm (K := ℚ_[p]) (L := QpBar p))
  constructor
  intro x y z
  refine UniformSpace.Completion.induction_on₃ x y z ?_ ?_
  · exact isClosed_le (continuous_fst.dist continuous_snd.snd)
      ((continuous_fst.dist continuous_snd.fst).max
        (continuous_snd.fst.dist continuous_snd.snd))
  · intro a b c
    simp only [UniformSpace.Completion.dist_eq]
    exact IsUltrametricDist.dist_triangle_max a b c

private theorem cpOne (p : ℕ) [Fact p.Prime] : ‖(1 : Cp p)‖ = 1 := by
  rw [← UniformSpace.Completion.coe_one, UniformSpace.Completion.norm_coe, norm_one]

section
variable {p : ℕ} [Fact p.Prime] {M L : Type*}
  [NormedAddCommGroup M] [NormedSpace ℚ_[p] M] [IsUltrametricDist M]
  [NormedRing L] [NormedAlgebra ℚ_[p] L] [IsUltrametricDist L]

private theorem tensor_one (h : ‖(1 : L)‖ = 1) (m : M) :
    tensorNorm (m ⊗ₜ[ℚ_[p]] (1 : L)) = ‖m‖ := by
  apply le_antisymm
  · change sInf (radii (m ⊗ₜ[ℚ_[p]] (1 : L))) ≤ ‖m‖
    simpa only [h, mul_one] using csInf_le (radii_bdd _) (radii_tmul m (1 : L))
  obtain ⟨f, hf, hf1⟩ := existsContractiveRetraction (K := ℚ_[p]) (1 : L) h
  -- Applying the retraction to the right factor recovers the original vector.
  let F : M ⊗[ℚ_[p]] L →ₗ[ℚ_[p]] M :=
    (TensorProduct.rid ℚ_[p] M).toLinearMap.comp (TensorProduct.map LinearMap.id f)
  have hF (u : M) (v : L) : F (u ⊗ₜ[ℚ_[p]] v) = f v • u := by
    simp [F]
  have hsum (r : ℝ) (hr : 0 ≤ r) (l : List (M × L))
      (hl : ∀ x ∈ l, ‖x.1‖ * ‖x.2‖ ≤ r) :
      ‖F (l.map fun x => x.1 ⊗ₜ[ℚ_[p]] x.2).sum‖ ≤ r := by
    induction l with
    | nil => simpa using hr
    | cons v l ih =>
      simp only [List.map_cons, List.sum_cons, map_add, hF]
      apply (IsUltrametricDist.norm_add_le_max _ _).trans
      apply max_le
      · rw [norm_smul, mul_comm]
        exact (mul_le_mul_of_nonneg_left (hf v.2) (norm_nonneg v.1)).trans
          (hl v (List.mem_cons_self ..))
      · exact ih (fun x hx => hl x (List.mem_cons_of_mem v hx))
  apply le_csInf (radii_nonempty _)
  rintro r ⟨hr, l, hl, hb⟩
  have he : F (m ⊗ₜ[ℚ_[p]] (1 : L)) = m := by rw [hF, hf1, one_smul]
  rw [← he, hl]
  exact hsum r hr l hb

private theorem tensor_isometry (h : ‖(1 : L)‖ = 1)
    (inst : SeminormedAddCommGroup (M ⊗[ℚ_[p]] L)) :
    letI := inst
    (∀ x y : M ⊗[ℚ_[p]] L, dist x y = tensorNorm (x - y)) →
      Isometry (fun m : M => ((m ⊗ₜ[ℚ_[p]] (1 : L) : M ⊗[ℚ_[p]] L) :
        UniformSpace.Completion (M ⊗[ℚ_[p]] L))) := by
  letI := inst
  intro hd
  apply Isometry.of_dist_eq
  intro x y
  rw [UniformSpace.Completion.dist_eq, hd, ← TensorProduct.sub_tmul, tensor_one h, dist_eq_norm]

end

private theorem generalTensor (p : ℕ) [Fact p.Prime] :
    ∀ (M : Type) [NormedAddCommGroup M] [NormedSpace ℚ_[p] M]
      [IsUltrametricDist M] [CompleteSpace M]
      (L : Type) [NormedRing L] [NormedAlgebra ℚ_[p] L]
      [IsUltrametricDist L] [CompleteSpace L],
    ‖(1 : L)‖ = 1 →
    (∀ m : M, tensorNorm (p := p) (m ⊗ₜ[ℚ_[p]] (1 : L)) = ‖m‖) ∧
    (∃ inst : SeminormedAddCommGroup (TensorProduct ℚ_[p] M L),
      letI := inst
      IsUltrametricDist (TensorProduct ℚ_[p] M L) ∧
      Nonempty (NormedSpace ℚ_[p] (TensorProduct ℚ_[p] M L)) ∧
      (∀ z : TensorProduct ℚ_[p] M L, ‖z‖ = tensorNorm (p := p) z) ∧
      (∀ x y : TensorProduct ℚ_[p] M L,
        dist x y = tensorNorm (p := p) (x - y))) ∧
    (∀ inst : SeminormedAddCommGroup (TensorProduct ℚ_[p] M L),
      letI := inst
      (∀ x y : TensorProduct ℚ_[p] M L,
        dist x y = tensorNorm (p := p) (x - y)) →
      Isometry (fun m : M =>
        ((m ⊗ₜ[ℚ_[p]] (1 : L) : TensorProduct ℚ_[p] M L) :
          UniformSpace.Completion (TensorProduct ℚ_[p] M L)))) := by
  intro M hM hSpace hUltra hComplete L hL hAlg hLUltra hLComplete h
  exact ⟨tensor_one h, ⟨tensorGroup, tensor_ultra, tensor_space, fun _ => rfl, tensor_dist⟩,
    tensor_isometry h⟩

end OMA.Mo463794Proof

open OMA.Mo463794Proof in
theorem OMA.solution : type_of% @OMA.S_mo_463794.main := by
  intro p hp
  have hCp := cpUltra p
  have hOne := cpOne p
  refine ⟨hCp, hOne, generalTensor p, ?_⟩
  intro M hM hSpace hUltra hComplete
  obtain ⟨hone, ⟨t, hu, hs, hn, hd⟩, hi⟩ :=
    @generalTensor p hp M hM hSpace hUltra hComplete (Cp p) _ _ hCp _ hOne
  exact ⟨hone, t, hu, hs, hn, hd, hi t hd⟩
