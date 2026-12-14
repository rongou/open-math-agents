import OMAReductions.R_dales_zelazko_conjecture_R4

-- Reduction dales-zelazko-conjecture.R4.H1.R1 of step dales-zelazko-conjecture.R4.H1
-- Credit: @Ethant35

namespace OMA.R_dales_zelazko_conjecture_R4_H1_R1

/-!
We work at accumulation points of the spectral boundary. Enlarge the principal
left ideal by the kernels of all powers of right multiplication, and close it.
Finite generation of maximal left ideals forces this enlarged ideal to have
infinite codimension. After excluding countably many finite matrix spectra,
the maximal ideals above it all give faithful simple modules. For one such
ideal, bounded approximate annihilation of some power gives interpolation.
Its failure gives continuous linear functionals and fast resolvent growth.

The arguments with corners and isolated spectrum build on @faddat in R4.
-/
open private BarnesMinimalIdempotent.exists_corner_alg from OMAReductions.R_dales_zelazko_conjecture_R4
open private BarnesMinimalIdempotent.exists_isolated_of_countable_open from OMAReductions.R_dales_zelazko_conjecture_R4
open private R3ModB2.exists_isMaximal_mem_of_not_left_inv from OMAReductions.R_dales_zelazko_conjecture_R4
open private R3ModB2.E_lin_subset_E_peak from OMAReductions.R_dales_zelazko_conjecture_R4
open private R3ModB2.E_lin from OMAReductions.R_dales_zelazko_conjecture_R4
open private R3ModB2.E_peak from OMAReductions.R_dales_zelazko_conjecture_R4
open Filter Topology

-- We use the parent R4 development of corners, Riesz idempotents, and the binary
-- tree of orthogonal idempotents. The centralizer argument removes its finite
-- primitive-quotient hypothesis in the countable-spectrum step.
private lemma proper_projection {E : Type} [NormedRing E] [NormedAlgebra ℂ E]
    [CompleteSpace E] [Nontrivial E] (y : E)
    (h1 : (1:ℂ) ∈ spectrum ℂ y) (h0 : ¬ ∃ a : E, a*y=1)
    (hy : (spectrum ℂ y).Countable) :
    ∃ p : E, p*p=p ∧ p ≠ 0 ∧ p ≠ 1 := by
  let S := {z : ℂ // z ∈ spectrum ℂ y}
  let _ : CompleteSpace S := (spectrum.isClosed (𝕜:=ℂ) y).completeSpace_coe
  let _ : Countable S := hy.to_subtype
  let U : Set S := {z | (1/2:ℝ) < ‖(z:ℂ)‖}
  have hU : IsOpen U := isOpen_lt continuous_const (continuous_norm.comp continuous_subtype_val)
  have hne : U.Nonempty := ⟨⟨1,h1⟩,by change (1/2:ℝ) < ‖(1:ℂ)‖; norm_num⟩
  obtain ⟨a,ha,hopen⟩ := BarnesMinimalIdempotent.exists_isolated_of_countable_open hU hne
  rw [isOpen_induced_iff] at hopen
  obtain ⟨V,hV,hpre⟩ := hopen
  have haV : (a:ℂ) ∈ V := by
    change a ∈ Subtype.val ⁻¹' V
    rw [hpre]; exact Set.mem_singleton a
  obtain ⟨d,hd,hdV⟩ := Metric.isOpen_iff.mp hV _ haV
  let r := min (d/2) (‖(a:ℂ)‖/2)
  have hap : 0 < ‖(a:ℂ)‖ := lt_trans (by norm_num : (0:ℝ)<1/2) ha
  have hr : 0 < r := lt_min (half_pos hd) (half_pos hap)
  have hr' : r < ‖(a:ℂ)‖ := (min_le_right _ _).trans_lt (half_lt_self hap)
  have hiso (z : ℂ) (hne' : z ≠ (a:ℂ)) (hz : ‖z - (a:ℂ)‖ ≤ r) :
      IsUnit (algebraMap ℂ E z - y) := by
    by_contra hbad
    have hzV : z ∈ V := by
      apply hdV
      rw [Metric.mem_ball,dist_eq_norm]
      exact hz.trans_lt ((min_le_left _ _).trans_lt (half_lt_self hd))
    have hh : (⟨z,hbad⟩ : S) ∈ Subtype.val ⁻¹' V := hzV
    rw [hpre, Set.mem_singleton_iff] at hh
    exact hne' (congrArg Subtype.val hh)
  -- Work inside the commutant of y. Its resolvents still belong to it,
  -- while the core of a maximal left ideal containing y now contains y.
  let C := Subalgebra.centralizer ℂ ({y} : Set E)
  have hc : IsClosed (C : Set E) := Set.isClosed_centralizer {y}
  let _ : CompleteSpace C := hc.completeSpace_coe
  let t : C := ⟨y, by
    change y ∈ Set.centralizer ({y} : Set E)
    rw [Set.mem_centralizer_iff]
    rintro m (rfl : m = y)
    rfl⟩
  have ht (b : C) : t*b = b*t := by
    apply Subtype.ext
    exact (Set.mem_centralizer_iff.mp b.property) y (Set.mem_singleton y)
  have htc : (a:ℂ) ∈ spectrum ℂ t := by
    intro hu
    have hz := (show IsUnit (algebraMap ℂ C (a:ℂ) - t) from hu).map C.val
    change IsUnit (algebraMap ℂ E (a:ℂ) - y) at hz
    exact a.property hz
  have hres (z : ℂ) (hne' : z ≠ (a:ℂ)) (hz : ‖z - (a:ℂ)‖ ≤ r) :
      IsUnit (algebraMap ℂ C z - t) := by
    obtain ⟨w,hw⟩ := hiso z hne' hz
    have hcomm : Commute y (w:E) := by
      rw [hw]
      exact Commute.sub_right (show Commute y (algebraMap ℂ E z) from (Algebra.commutes z y).symm) (Commute.refl y)
    let u : C := ⟨↑w⁻¹, by
      change (↑w⁻¹ : E) ∈ Set.centralizer ({y} : Set E)
      rw [Set.mem_centralizer_iff]
      rintro m (rfl : m = y)
      exact hcomm.units_inv_right⟩
    refine ⟨⟨algebraMap ℂ C z - t, u, ?_, ?_⟩, rfl⟩
    · apply Subtype.ext
      change (algebraMap ℂ E z - y) * (↑w⁻¹ : E) = 1
      rw [← hw,w.mul_inv]
    · apply Subtype.ext
      change (↑w⁻¹ : E) * (algebraMap ℂ E z - y) = 1
      rw [← hw,w.inv_mul]
  have hnt : ¬ ∃ u : C, u*t = 1 := by
    rintro ⟨u,hu⟩
    exact h0 ⟨u,congrArg Subtype.val hu⟩
  obtain ⟨M,hM,htM⟩ := R3ModB2.exists_isMaximal_mem_of_not_left_inv hnt
  let Q : Ideal C :=
    { carrier := {b | ∀ u : C, b*u ∈ M}
      add_mem' := fun ha' hb u => by rw [add_mul]; exact M.add_mem (ha' u) (hb u)
      zero_mem' := fun u => by rw [zero_mul]; exact M.zero_mem
      smul_mem' := fun c b hb u => by
        change c*b*u ∈ M; rw [mul_assoc]; exact M.mul_mem_left _ (hb u) }
  have hQ : Q.IsTwoSided :=
    { mul_mem_of_left := fun b ha' u => by rw [mul_assoc]; exact ha' (b*u) }
  have hQc : IsClosed (Q : Set C) := R2Bridge.isClosed_of_core_eq M Q hM (fun _ => Iff.rfl)
  have htQ : t ∈ Q := fun u => by rw [ht u]; exact M.mul_mem_left _ htM
  obtain ⟨p,hp,hpn,hpm⟩ := exists_riesz_idempotent t a r hr htc hres hr'
  have hpQ := hpm Q hQ hQc htQ
  refine ⟨p,congrArg Subtype.val hp,fun h => hpn (Subtype.ext h),?_⟩
  intro he
  have hep : p = 1 := Subtype.ext he
  have hpM : p ∈ M := by simpa using hpQ 1
  exact hM.ne_top (Ideal.eq_top_of_isUnit_mem M hpM (hep.symm ▸ isUnit_one))

/-- A semisimple corner with no nontrivial idempotents and countable
spectra is scalar. The one-sided inverse case itself yields a projection. -/
private lemma projection_or_scalar {E : Type} [NormedRing E] [NormedAlgebra ℂ E]
    [CompleteSpace E] [Nontrivial E] (hss : Ring.jacobson E = ⊥)
    (hcnt : ∀ y : E, (spectrum ℂ y).Countable)
    (hn : ¬ ∃ p : E, p*p=p ∧ p ≠ 0 ∧ p ≠ 1) (a : E) :
    ∃ c : ℂ, a = algebraMap ℂ E c := by
  obtain ⟨c,hc⟩ := spectrum.nonempty a
  refine ⟨c,?_⟩
  by_contra hne
  let z := algebraMap ℂ E c - a
  have hz : z ≠ 0 := sub_ne_zero.mpr (Ne.symm hne)
  have hzl : ¬ ∃ u, u*z = 1 := by
    rintro ⟨u,hu⟩
    have hzu : z*u ≠ 1 := fun h => hc ⟨⟨z,u,h,hu⟩, rfl⟩
    have hzn : z*u ≠ 0 := by
      intro h
      apply hz
      calc z = z * (u*z) := by rw [hu,mul_one]
           _ = 0 := by rw [← mul_assoc,h,zero_mul]
    exact hn ⟨z*u, by rw [mul_assoc, ← mul_assoc u z u, hu, one_mul],hzn,hzu⟩
  have hnz : z ∉ Ring.jacobson E := by rw [hss,Ideal.mem_bot]; exact hz
  rw [← Ideal.jacobson_bot, Ideal.mem_jacobson_iff] at hnz
  push Not at hnz
  obtain ⟨b,hb⟩ := hnz
  let y := (-b)*z
  have h0 : ¬ ∃ u, u*y = 1 := by
    rintro ⟨u,hu⟩
    exact hzl ⟨u*(-b), by rw [mul_assoc]; exact hu⟩
  have h1 : (1:ℂ) ∈ spectrum ℂ y := by
    rintro ⟨u,hu⟩
    have he : (u:E) = 1+b*z := by rw [hu,map_one]; unfold y; rw [neg_mul,sub_neg_eq_add]
    apply hb (↑u⁻¹ : E)
    rw [Ideal.mem_bot]
    calc
      (↑u⁻¹ : E)*b*z + (↑u⁻¹ : E) - 1 = (↑u⁻¹ : E)*(1+b*z) - 1 := by noncomm_ring
      _ = 0 := by rw [← he,u.inv_mul,sub_self]
  exact hn (proper_projection y h1 h0 (hcnt y))

/-- The binary-tree construction in R4 now yields uncountable spectrum
without a restriction on the dimensions of the primitive quotients. -/
private lemma uncountable_spectrum {B : Type} [NormedRing B] [NormedAlgebra ℂ B]
    [CompleteSpace B] [Nontrivial B] (hss : Ring.jacobson B = ⊥)
    (hsoc : ∀ p : B, p*p=p → (∀ x : B, ∃ c : ℂ, p*x*p = c • p) → p = 0) :
    ∃ v : B, ¬(spectrum ℂ v).Countable := by
  by_contra! hcount
  suffices hsplit : ∀ e : B, e*e=e → e ≠ 0 →
      ∃ e₀ e₁ : B, e₀*e₀=e₀ ∧ e₁*e₁=e₁ ∧ e₀ ≠ 0 ∧ e₁ ≠ 0 ∧
        e₀*e₁=0 ∧ e₁*e₀=0 ∧ e₀+e₁=e by
    obtain ⟨v,hv⟩ := BinaryTreeSpectrum.exists_uncountable_spectrum_of_split hsplit
    exact hv (hcount v)
  intro e he hne
  obtain ⟨E, _, _, _, _, val, hval_inj, hss_E, hmul_E, hsurj_E, h1_E, hmul_hom_E, halg_E⟩ :=
    BarnesMinimalIdempotent.exists_corner_alg hss he hne
  -- The corner spectrum inclusion and recombination are adapted from @faddat,
  -- BarnesMinimalIdempotent.exists_minimal_idempotent_of_countable_spectrum in R4.
  have hcountE (y : E) : (spectrum ℂ y).Countable := by
    apply (hcount (val y)).mono
    intro z hz hunitB
    apply hz
    obtain ⟨w, hw⟩ := hunitB
    let v : B := ↑w⁻¹
    have hw_eq : (w : B) = algebraMap ℂ B z - val y := hw
    have hwv : (w : B) * v = 1 := w.mul_inv
    have hvw : v * (w : B) = 1 := w.inv_mul
    have hwe : (w : B) * e = e * (w : B) := by
      rw [hw_eq, sub_mul, mul_sub, Algebra.commutes, (hmul_E y).2, (hmul_E y).1]
    obtain ⟨vE, hvE⟩ := hsurj_E (e * v * e) (by rw [← mul_assoc, ← mul_assoc, he]) (by rw [mul_assoc, he])
    have hzw_E : val (algebraMap ℂ E z - y) = (w : B) * e := by
      rw [val.map_sub, halg_E z, hw_eq, sub_mul, ← Algebra.smul_def, (hmul_E y).2]
    have hmul_r : (algebraMap ℂ E z - y) * vE = 1 := by
      apply hval_inj
      rw [hmul_hom_E, hzw_E, hvE, h1_E]
      calc
        (w : B) * e * (e * v * e) = (w : B) * (e * e) * v * e := by noncomm_ring
        _ = (w : B) * e * v * e := by rw [he]
        _ = (e * (w : B)) * v * e := by rw [hwe]
        _ = e * ((w : B) * v) * e := by noncomm_ring
        _ = e := by rw [hwv, mul_one, he]
    have hmul_l : vE * (algebraMap ℂ E z - y) = 1 := by
      apply hval_inj
      rw [hmul_hom_E, hzw_E, hvE, h1_E]
      calc
        (e * v * e) * ((w : B) * e) = e * v * ((e * (w : B)) * e) := by noncomm_ring
        _ = e * v * ((w : B) * e * e) := by rw [hwe]
        _ = e * (v * (w : B)) * (e * e) := by noncomm_ring
        _ = e := by rw [hvw, he, mul_one, he]
    exact ⟨⟨algebraMap ℂ E z - y, vE, hmul_r, hmul_l⟩, rfl⟩

  have hex : ∃ p : E, p*p=p ∧ p ≠ 0 ∧ p ≠ 1 := by
    by_contra hn
    apply hne
    apply hsoc e he
    intro x
    obtain ⟨u,hu⟩ := hsurj_E (e*x*e) (by rw [← mul_assoc, ← mul_assoc, he]) (by rw [mul_assoc, he])
    obtain ⟨c,hc⟩ := projection_or_scalar hss_E hcountE hn u
    exact ⟨c,by rw [← hu,hc,halg_E]⟩
  obtain ⟨e₁E, he₁E_idem, he₁E_ne, he₁E_ne_one⟩ := hex
  let e₁ : B := val e₁E
  let e₀ : B := e - e₁
  have he₁_idem : e₁ * e₁ = e₁ := by
    change val e₁E * val e₁E = val e₁E
    rw [← hmul_hom_E, he₁E_idem]
  have he₁_ne : e₁ ≠ 0 := fun h => he₁E_ne (hval_inj (h.trans (map_zero val).symm))
  have he₁_l : e * e₁ = e₁ := (hmul_E e₁E).1
  have he₁_r : e₁ * e = e₁ := (hmul_E e₁E).2
  have he₀_idem : e₀ * e₀ = e₀ := by
    dsimp [e₀]
    calc
      (e - e₁) * (e - e₁) = e * e - e * e₁ - e₁ * e + e₁ * e₁ := by noncomm_ring
      _ = e - e₁ := by rw [he, he₁_l, he₁_r, he₁_idem]; abel
  have he₀_ne : e₀ ≠ 0 := by
    intro h0
    have heq : e = e₁ := sub_eq_zero.mp h0
    exact he₁E_ne_one (hval_inj (heq.symm.trans h1_E.symm))
  have he₀₁ : e₀ * e₁ = 0 := by
    dsimp [e₀]
    rw [sub_mul, he₁_l, he₁_idem, sub_self]
  have he₁₀ : e₁ * e₀ = 0 := by
    dsimp [e₀]
    rw [mul_sub, he₁_r, he₁_idem, sub_self]
  exact ⟨e₀, e₁, he₀_idem, he₁_idem, he₀_ne, he₁_ne, he₀₁, he₁₀, sub_add_cancel e e₁⟩

private lemma many_boundary {S : Set ℂ} (hc : IsCompact S) (hu : ¬ S.Countable) :
    ¬ (frontier S).Countable := by
  intro h
  have hpre := (Set.Countable.isPathConnected_compl_of_one_lt_rank
    (show 1 < Module.rank ℝ ℂ by rw [Complex.rank_real_complex]; norm_num) h).isConnected.isPreconnected
  have hsub : (frontier S)ᶜ ⊆ interior S ∪ Sᶜ := by
    intro x hx
    by_cases hxs : x ∈ S
    · exact Or.inl (by by_contra hn; exact hx ⟨subset_closure hxs,hn⟩)
    · exact Or.inr hxs
  have hdis : Disjoint (interior S) Sᶜ :=
    Set.disjoint_left.mpr fun _ hx hn => hn (interior_subset hx)
  rcases hpre.subset_or_subset isOpen_interior hc.isClosed.isOpen_compl hdis hsub with hi | he
  · apply hc.ne_univ
    refine Set.eq_univ_of_forall fun x => ?_
    by_cases hx : x ∈ frontier S
    · exact hc.isClosed.frontier_subset hx
    · exact interior_subset (hi hx)
  · apply hu
    exact h.mono fun _ hx => by by_contra hn; exact he hn hx

private lemma many_accumulations {S : Set ℂ} (hu : ¬ S.Countable) :
    ¬ {w ∈ S | w ∈ closure (S \ {w})}.Countable := by
  intro h
  let D := {w ∈ S | w ∉ closure (S \ {w})}
  have hd : IsDiscrete D := by
    apply isDiscrete_iff_forall_mem_exists_isOpen.mpr
    intro w hw
    refine ⟨(closure (S \ {w}))ᶜ,isClosed_closure.isOpen_compl,?_⟩
    ext z
    constructor
    · intro hz
      by_contra hne
      exact hz.1 (subset_closure ⟨hz.2.1,hne⟩)
    · rintro (rfl : z = w)
      exact ⟨hw.2,hw⟩
  let _ : DiscreteTopology D := isDiscrete_iff_discreteTopology.mp hd
  have hcnt : D.Countable := Set.countable_coe_iff.mp
    (TopologicalSpace.separableSpace_iff_countable.mp inferInstance)
  apply hu
  apply (h.union hcnt).mono
  intro w hw
  by_cases ha : w ∈ closure (S \ {w})
  · exact Or.inl ⟨hw,ha⟩
  · exact Or.inr ⟨hw,ha⟩

section
variable {B : Type} [NormedRing B] [NormedAlgebra ℂ B] [CompleteSpace B]

omit [CompleteSpace B] in
private lemma unit_shift {v : B} {z : ℂ} (hz : z ∉ spectrum ℂ v) :
    IsUnit (v-algebraMap ℂ B z) := by
  rw [spectrum.mem_iff] at hz
  simpa only [neg_sub] using (not_not.mp hz).neg

private lemma no_left_inv {v : B} {w : ℂ} (hw : w ∈ frontier (spectrum ℂ v)) :
    ¬ ∃ u : B, u * (v-algebraMap ℂ B w) = 1 := by
  rintro ⟨u,hu⟩
  have hu' : IsUnit (u*(v-algebraMap ℂ B w)) := hu.symm ▸ isUnit_one
  have ht : Continuous (fun z : ℂ => u*(v-algebraMap ℂ B z)) := by
    simp only [Algebra.algebraMap_eq_smul_one]
    fun_prop
  have good : ∀ᶠ z : ℂ in 𝓝 w, IsUnit (u*(v-algebraMap ℂ B z)) :=
    (ht.continuousAt (x:=w)) (Units.isOpen.mem_nhds hu')
  have freq : ∃ᶠ z : ℂ in 𝓝 w, z ∉ spectrum ℂ v :=
    by rw [frontier_eq_closure_inter_closure] at hw; exact mem_closure_iff_frequently.mp hw.2
  obtain ⟨z,hz,hzu⟩ := (freq.and_eventually good).exists
  have hunit := ((unit_shift hz).mul_right_iff.mp hzu).mul_left_iff.mp hu'
  have hin := (spectrum.isClosed v).frontier_subset hw
  apply hin
  change IsUnit (algebraMap ℂ B w - v)
  simpa only [neg_sub] using hunit.neg

/-- At an accumulation of boundary points the ideal enlarged by all generalized
left annihilators is still proper. Otherwise the powers would stabilize. -/
private lemma no_stabilization {v : B} {w : ℂ}
    (hw : w ∈ closure (frontier (spectrum ℂ v) \ {w}))
    (n : ℕ) (u : B) :
    (v-algebraMap ℂ B w)^n ≠ u*(v-algebraMap ℂ B w)^(n+1) := by
  intro he
  let a := v-algebraMap ℂ B w
  have ht : Continuous (fun z : ℂ => (1:B) - (z-w) • u) := by fun_prop
  have good : ∀ᶠ z : ℂ in 𝓝 w, IsUnit ((1:B) - (z-w) • u) := by
    have h₀ : IsUnit ((1:B) - (w-w) • u) := by simp
    exact (ht.continuousAt (x:=w)) (Units.isOpen.mem_nhds h₀)
  obtain ⟨z,⟨hz,hne⟩,hzu⟩ := ((mem_closure_iff_frequently.mp hw).and_eventually good).exists
  obtain ⟨M,hM,hm⟩ := R3ModB2.exists_isMaximal_mem_of_not_left_inv (no_left_inv hz)
  let d := z-w
  have hd : d ≠ 0 := sub_ne_zero.mpr (show z ≠ w from hne)
  have hu : a - algebraMap ℂ B d ∈ M := by
    unfold a d
    rw [map_sub,sub_sub_sub_cancel_right]
    exact hm
  have hp (j : ℕ) : a^j - (algebraMap ℂ B d)^j ∈ M := by
    induction j with
    | zero => simp
    | succ j ih =>
      have h := M.add_mem (M.mul_mem_left (a^j) hu)
        (M.mul_mem_left (algebraMap ℂ B d) ih)
      rw [mul_sub (a^j) a _,mul_sub (algebraMap ℂ B d) (a^j) _,
        Algebra.commutes d (a^j),← pow_succ a j,← pow_succ' (algebraMap ℂ B d) j,
        sub_add_sub_cancel] at h
      exact h
  have he' : a^n = u*a^(n+1) := he
  have hfinal : ((1:B) - d • u) * (algebraMap ℂ B d)^n ∈ M := by
    have h := M.sub_mem (M.mul_mem_left u (hp (n+1))) (hp n)
    rw [mul_sub,← he',sub_sub_sub_cancel_left] at h
    rw [sub_mul,one_mul,Algebra.smul_def,Algebra.commutes,mul_assoc,← pow_succ']
    exact h
  exact hM.ne_top (Ideal.eq_top_of_isUnit_mem M hfinal
    (hzu.mul (((isUnit_iff_ne_zero.mpr hd).map (algebraMap ℂ B)).pow n)))

end

section
variable {B : Type} [NormedRing B] [NormedAlgebra ℂ B] [CompleteSpace B]

omit [NormedAlgebra ℂ B] [CompleteSpace B] in
private lemma raise_power {a x b : B} {i j : ℕ} (hij : i ≤ j)
    (h : x*a^i = b*a^(i+1)) : x*a^j = b*a^(j+1) := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le hij
  rw [show i+k+1=i+1+k by omega,pow_add a i k,pow_add a (i+1) k,
    ← mul_assoc,← mul_assoc,h]

/-- Open mapping on a finite generating tuple supplies a uniform power
and a uniform lift for the entire ideal. -/
private lemma uniform_lift (a : B) (M : Ideal B)
    (hc : IsClosed (M : Set B)) (hfg : M.FG)
    (hm : ∀ x ∈ M, ∃ (n : ℕ) (u : B), x*a^n=u*a^(n+1)) :
    ∃ (n : ℕ) (C : ℝ), 0 < C ∧
      ∀ x ∈ M, ∃ u : B, u*a^(n+1)=x*a^n ∧ ‖u‖ ≤ C*‖x‖ := by
  obtain ⟨m,g,K,hg,hk,hopen⟩ := DZFinCodim.exists_fg_open_mapping M hc hfg
  choose t b hb using fun i => hm (g i) (hg i)
  let n := Finset.univ.sup t
  have he (i : Fin m) : g i*a^n = b i*a^(n+1) :=
    raise_power (Finset.le_sup (Finset.mem_univ i)) (hb i)
  refine ⟨n,K*(1+∑ i, ‖b i‖),by positivity,?_⟩
  intro x hx
  obtain ⟨d,hd,hd'⟩ := hopen x hx
  refine ⟨∑ i,d i*b i,?_,?_⟩
  · rw [hd,Finset.sum_mul,Finset.sum_mul]
    exact Finset.sum_congr rfl fun i _ => by rw [mul_assoc, mul_assoc, he]
  · calc
      ‖∑ i,d i*b i‖ ≤ ∑ i, ‖d i*b i‖ := norm_sum_le _ _
      _ ≤ ∑ i, K*‖x‖*‖b i‖ := Finset.sum_le_sum fun i _ =>
        (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right (hd' i) (norm_nonneg _))
      _ = K*‖x‖*(∑ i, ‖b i‖) := (Finset.mul_sum _ _ _).symm
      _ ≤ K*(1+∑ i, ‖b i‖)*‖x‖ := by nlinarith [mul_nonneg hk.le (norm_nonneg x)]

end

section
variable {B : Type} [NormedRing B] [NormedAlgebra ℂ B]

/-- Absorb the resolvent term on the union of the kernels. No closedness of
this union or complementability of any kernel is needed. -/
private lemma kernel_bound (a : B) (n : ℕ) (C : ℝ) (hC : 0 < C)
    (hl : ∀ x : B, (∃ j : ℕ, x*a^j = 0) →
      ∃ u : B, u*a^(n+1)=x*a^n ∧ ‖u‖ ≤ C*‖x‖)
    (d : ℂ) (r : B) (hr : a*r = 1 + d • r) (hd : ‖d‖*C ≤ 1/2)
    (x : B) (hx : x*a^(n+1) = 0) :
    ‖x*a^n*r‖ ≤ 2*C*‖a^n‖*‖x‖ := by
  let K : Submodule ℂ B :=
    { carrier := {b | ∃ j : ℕ, b*a^j=0}
      add_mem' := by
        rintro b c ⟨i,hi⟩ ⟨j,hj⟩
        refine ⟨i+j,?_⟩
        rw [add_mul,pow_add,← mul_assoc,hi,zero_mul,zero_add,
          ← pow_add,add_comm i j,pow_add,← mul_assoc,hj,zero_mul]
      zero_mem' := ⟨0,zero_mul _⟩
      smul_mem' := by
        rintro t b ⟨j,hj⟩
        exact ⟨j, by rw [smul_mul_assoc,hj,smul_zero]⟩ }
  let T : K →L[ℂ] B :=
    { toFun := fun b => b.val*a^n*r
      map_add' := fun b c => by simp only [Submodule.coe_add,add_mul]
      map_smul' := fun t b => by simp only [Submodule.coe_smul,smul_mul_assoc,RingHom.id_apply]
      cont := by fun_prop }
  have hb : ‖T‖ ≤ C*‖a^n‖ + ‖d‖*C*‖T‖ := by
    apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
    intro b
    obtain ⟨m,hm⟩ := (show ∃ j : ℕ, (b:B)*a^j=0 from b.property)
    obtain ⟨u,hu,hn⟩ := hl b ⟨m,hm⟩
    have huK : u ∈ K := by
      refine ⟨n+1+m,?_⟩
      rw [pow_add,← mul_assoc,hu,mul_assoc,← pow_add,add_comm n m,pow_add,← mul_assoc,hm,zero_mul]
    have hT : ‖u*a^n*r‖ ≤ ‖T‖ * ‖u‖ := T.le_opNorm ⟨u,huK⟩
    have he : T b = u*a^n + d • (u*a^n*r) := by
      change (b:B)*a^n*r = _
      rw [← hu,pow_succ,← mul_assoc,mul_assoc _ a r,hr,mul_add,mul_one,mul_smul_comm]
    have hn' : ‖u‖ ≤ C*‖b‖ := hn
    rw [he]
    calc
      _ ≤ ‖u*a^n‖ + ‖d • (u*a^n*r)‖ := norm_add_le _ _
      _ ≤ ‖u‖*‖a^n‖ + ‖d‖*(‖T‖*‖u‖) := by
        rw [norm_smul]; exact add_le_add (norm_mul_le _ _) (mul_le_mul_of_nonneg_left hT (norm_nonneg _))
      _ ≤ C*‖b‖*‖a^n‖ + ‖d‖*(‖T‖*(C*‖b‖)) := by gcongr
      _ = _ := by ring
  have hsmall : ‖T‖ ≤ 2*C*‖a^n‖ := by
    nlinarith only [hb,mul_le_mul_of_nonneg_right hd (norm_nonneg T)]
  exact (T.le_opNorm ⟨x,⟨n+1,hx⟩⟩).trans (mul_le_mul_of_nonneg_right hsmall (norm_nonneg x))

/-- If the normalized lifts exist on the generalized kernels, the kernel
filtration stabilizes by the given power. -/
private lemma kernel_stop [CompleteSpace B] (v : B) (w : ℂ)
    (hw : w ∈ frontier (spectrum ℂ v)) (a : B) (ha : a = v-algebraMap ℂ B w)
    (n : ℕ) (C : ℝ) (hC : 0 < C)
    (hl : ∀ x : B, (∃ j : ℕ, x*a^j = 0) →
      ∃ u : B, u*a^(n+1)=x*a^n ∧ ‖u‖ ≤ C*‖x‖)
    (x : B) (hx : x*a^(n+1) = 0) : x*a^n = 0 := by
  by_contra hne
  let L := 2*C*‖a^n‖*‖x‖
  have freq : ∃ᶠ z : ℂ in 𝓝 w, z ∉ spectrum ℂ v := by
    rw [frontier_eq_closure_inter_closure] at hw
    exact mem_closure_iff_frequently.mp hw.2
  have sm : ∀ᶠ z : ℂ in 𝓝 w, ‖z-w‖*C < 1/2 ∧ ‖z-w‖*L < ‖x*a^n‖ := by
    apply Filter.Eventually.and
    · exact (show Continuous (fun z : ℂ => ‖z-w‖*C) by fun_prop).continuousAt.eventually
        (gt_mem_nhds (by simp))
    · exact (show Continuous (fun z : ℂ => ‖z-w‖*L) by fun_prop).continuousAt.eventually
        (gt_mem_nhds (by simpa using norm_pos_iff.mpr hne))
  obtain ⟨z,hz,hsmall,hlt⟩ := (freq.and_eventually sm).exists
  let r := Ring.inverse (v-algebraMap ℂ B z)
  have hr : a*r = 1 + (z-w) • r := by
    have h := Ring.mul_inverse_cancel _ (unit_shift hz)
    have he : a = (v-algebraMap ℂ B z) + (algebraMap ℂ B (z-w)) := by rw [ha,map_sub]; abel
    rw [he,add_mul,Algebra.smul_def]
    exact congrArg (· + algebraMap ℂ B (z-w)*r) h
  have hb : ‖x*a^n*r‖ ≤ L := kernel_bound a n C hC hl (z-w) r hr hsmall.le x hx
  have he : x*a^n = -((z-w) • (x*a^n*r)) := by
    apply eq_neg_of_add_eq_zero_left
    simpa only [pow_succ, mul_assoc, hr, mul_add, mul_one, mul_smul_comm, zero_mul] using
      congrArg (· * r) hx
  have he' : ‖x*a^n‖ = ‖z-w‖*‖x*a^n*r‖ := by
    conv_lhs => rw [he,norm_neg,norm_smul]
  exact hlt.not_ge (he'.trans_le (mul_le_mul_of_nonneg_left hb (norm_nonneg _)))

end

section
variable {B : Type} [NormedRing B] [NormedAlgebra ℂ B] [CompleteSpace B]

/-- A small resolvent shift gives a nonempty set of lifts of the inverse
modulo the kernel. Every such lift could be replaced by one with half the
norm, contradicting the positive distance from the identity to the ideal. -/
private lemma no_uniform_lift (v : B) (w : ℂ) (hw : w ∈ frontier (spectrum ℂ v))
    (a : B) (ha : a = v-algebraMap ℂ B w)
    (M : Ideal B) (hm : ∀ x : B, x ∈ M ↔ ∃ (j : ℕ) (b : B), x*a^j=b*a^(j+1))
    (hproper : M ≠ ⊤) (n : ℕ) (C : ℝ) (hC : 0 < C)
    (hl : ∀ x ∈ M, ∃ u : B, u*a^(n+1)=x*a^n ∧ ‖u‖ ≤ C*‖x‖) : False := by
  have hstop (x : B) (hx : x*a^(n+1)=0) : x*a^n=0 := by
    apply kernel_stop v w hw a ha n C hC _ x hx
    rintro b ⟨j,hj⟩
    exact hl b ((hm b).mpr ⟨j,0,by rw [zero_mul,hj]⟩)
  have freq : ∃ᶠ z : ℂ in 𝓝 w, z ∉ spectrum ℂ v := by
    rw [frontier_eq_closure_inter_closure] at hw
    exact mem_closure_iff_frequently.mp hw.2
  have sm : ∀ᶠ z : ℂ in 𝓝 w, ‖z-w‖*(C*(‖(1:B)‖+1)) < 1/2 :=
    (show Continuous (fun z : ℂ => ‖z-w‖*(C*(‖(1:B)‖+1))) by fun_prop).continuousAt.eventually
      (gt_mem_nhds (by simp))
  obtain ⟨z,hz,hsmall⟩ := (freq.and_eventually sm).exists
  let d := z-w
  let r := Ring.inverse (v-algebraMap ℂ B z)
  have hr : r*a = 1 + d • r := by
    have h : r*(v-algebraMap ℂ B z) = 1 := Ring.inverse_mul_cancel _ (unit_shift hz)
    have he : a = (v-algebraMap ℂ B z) + algebraMap ℂ B d := by unfold d; rw [ha,map_sub]; abel
    rw [he,mul_add,h,Algebra.smul_def,Algebra.commutes]
  let P := fun u : B => (1 + d • u)*a^n = u*a^(n+1)
  let S := {t : ℝ | ∃ u : B, P u ∧ t = ‖u‖}
  have hne : S.Nonempty := by
    refine ⟨‖r‖,r,?_,rfl⟩
    unfold P
    rw [← hr,mul_assoc,← pow_succ']
  have hin (u : B) (h : P u) : (1 + d • u) ∈ M := (hm _).mpr ⟨n,u,h⟩
  have hlow (u : B) (h : P u) : 1 ≤ ‖d‖*‖u‖ := by
    by_contra! hlt
    apply hproper
    apply Ideal.eq_top_of_norm_lt_one M (hin u h)
    simpa [norm_smul] using hlt
  have hbd : BddBelow S := by
    refine ⟨0,?_⟩
    rintro _ ⟨u,_,rfl⟩
    exact norm_nonneg u
  have hs : 0 < sInf S := by
    have : (‖d‖+1)⁻¹ ≤ sInf S := by
      apply le_csInf hne
      rintro _ ⟨u,hu,rfl⟩
      rw [inv_le_iff_one_le_mul₀ (by positivity : 0 < ‖d‖+1)]
      nlinarith only [hlow u hu,norm_nonneg u]
    exact lt_of_lt_of_le (by positivity) this
  obtain ⟨_,⟨u,hu,rfl⟩,hu'⟩ := exists_lt_of_csInf_lt hne (show sInf S < 2*sInf S by linarith)
  obtain ⟨y,hy,hy'⟩ := hl _ (hin u hu)
  have hker : (y-u)*a^n = 0 :=
    hstop _ (by rw [sub_mul,hy,show (1 + d • u)*a^n = u*a^(n+1) from hu,sub_self])
  have hpow : y*a^n = u*a^n := sub_eq_zero.mp (by rw [← sub_mul,hker])
  have hpy : P y := by
    unfold P
    rw [hy,add_mul,add_mul,smul_mul_assoc,smul_mul_assoc,hpow]
  have hhalf : ‖y‖ ≤ (1/2:ℝ)*‖u‖ := by
    calc
      _ ≤ C*‖(1:B)+d • u‖ := hy'
      _ ≤ C*(‖(1:B)‖+‖d‖*‖u‖) := by
        rw [← norm_smul]; exact mul_le_mul_of_nonneg_left (norm_add_le _ _) hC.le
      _ ≤ C*(‖(1:B)‖*(‖d‖*‖u‖)+‖d‖*‖u‖) := by
        apply mul_le_mul_of_nonneg_left _ hC.le
        exact add_le_add_left (le_mul_of_one_le_right (norm_nonneg _) (hlow u hu)) _
      _ = (‖d‖*(C*(‖(1:B)‖+1)))*‖u‖ := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right hsmall.le (norm_nonneg _)
  have hmin : sInf S ≤ ‖y‖ := csInf_le hbd ⟨y,hpy,rfl⟩
  linarith only [hu',hhalf,hmin]

end

section
variable {B : Type} [NormedRing B] [NormedAlgebra ℂ B] [CompleteSpace B]

/- The sum of the principal left ideal and the union of the left
annihilators of powers is an ideal. The power can depend on the element. -/
omit [NormedAlgebra ℂ B] [CompleteSpace B] in
private lemma enlarged (a : B) :
    ∃ I : Ideal B, ∀ x : B, x ∈ I ↔ ∃ (j : ℕ) (b : B), x*a^j = b*a^(j+1) := by
  let I : Ideal B :=
    { carrier := {x | ∃ (j : ℕ) (b : B), x*a^j = b*a^(j+1)}
      zero_mem' := ⟨0,0,by simp⟩
      add_mem' := by
        rintro x y ⟨j,b,hb⟩ ⟨k,c,hc⟩
        refine ⟨max j k,b+c,?_⟩
        rw [add_mul,add_mul,raise_power (le_max_left j k) hb,raise_power (le_max_right j k) hc]
      smul_mem' := by
        rintro t x ⟨j,b,hb⟩
        exact ⟨j,t*b,by rw [smul_eq_mul,mul_assoc,mul_assoc,hb]⟩ }
  exact ⟨I,fun _ => Iff.rfl⟩

private lemma obstruction (v : B) (w : ℂ)
    (hw : w ∈ frontier (spectrum ℂ v)) (a : B) (ha : a = v-algebraMap ℂ B w)
    (M : Ideal B) (hm : ∀ x : B, x ∈ M ↔ ∃ (j : ℕ) (b : B), x*a^j=b*a^(j+1))
    (hp : M ≠ ⊤) : ¬ M.topologicalClosure.FG := by
  intro hfg
  have hc : IsClosed (M : Set B) := OMA.P_dales_zelazko_commutative.isClosed_of_closure_fg M hfg
  rw [hc.submodule_topologicalClosure_eq] at hfg
  obtain ⟨n,C,hC,hl⟩ := uniform_lift a M hc hfg (fun x => (hm x).mp)
  exact no_uniform_lift v w hw a ha M hm hp n C hC hl

/-- At every limit point of the boundary the enlarged ideal has
infinite codimension even after taking the closure. -/
private lemma large_quotient (v : B) (w : ℂ)
    (hw : w ∈ frontier (spectrum ℂ v))
    (hacc : w ∈ closure (frontier (spectrum ℂ v) \ {w}))
    (hfg : ∀ M : Ideal B, M.IsMaximal → M.FG) :
    let a := v - algebraMap ℂ B w
    ∃ J : Ideal B, IsClosed (J : Set B) ∧ ¬ J.FG ∧
      ¬ Module.Finite ℂ (B ⧸ J) ∧ (J : Set B) =
        closure {x : B | ∃ (j : ℕ) (b : B), x*a^j=b*a^(j+1)} := by
  intro a
  obtain ⟨M,hm⟩ := enlarged a
  have hp : M ≠ ⊤ := by
    intro he
    obtain ⟨j,b,h⟩ := (hm 1).mp ((Ideal.eq_top_iff_one M).mp he)
    rw [one_mul] at h
    exact no_stabilization hacc j b h
  have hn := obstruction v w hw a rfl M hm hp
  refine ⟨M.topologicalClosure,M.isClosed_topologicalClosure,hn,
    fun hf => hn (DZFinCodim.fg_of_finite_codim_of_DZ hfg _ hf),?_⟩
  exact congrArg closure (show (M : Set B) = _ from Set.ext hm)

/-- Primeness makes every nonscalar central shift regular. Just-infiniteness
would force its closed principal ideal to have finite codimension. -/
private lemma central_scalar [Nontrivial B]
    (hj : ∀ K : Ideal B, K.IsTwoSided → IsClosed (K : Set B) → K ≠ ⊥ → Module.Finite ℂ (B ⧸ K))
    (hp : ∀ a b : B, (∀ x : B, a*x*b=0) → a=0 ∨ b=0)
    (hfg : ∀ M : Ideal B, M.IsMaximal → M.FG)
    (v : B) (hv : ∀ b : B, v*b=b*v) : ∃ w : ℂ, v = algebraMap ℂ B w := by
  obtain ⟨w,hw⟩ := nonempty_frontier_iff.mpr
    ⟨spectrum.nonempty v,(spectrum.isCompact (𝕜:=ℂ) v).ne_univ⟩
  refine ⟨w,?_⟩
  by_contra hn
  let a := v - algebraMap ℂ B w
  have hne : a ≠ 0 := sub_ne_zero.mpr hn
  have he (x : B) : a*x=x*a := by
    unfold a
    rw [sub_mul,mul_sub,hv,Algebra.commutes]
  have hreg (x : B) (hx : x*a=0) : x=0 :=
    (hp x a (fun u => by rw [mul_assoc,← he,← mul_assoc,hx,zero_mul])).resolve_right hne
  have hpow (x : B) (j : ℕ) (hx : x*a^j=0) : x=0 := by
    induction j with
    | zero => simpa using hx
    | succ j ih => rw [pow_succ,← mul_assoc] at hx; exact ih (hreg _ hx)
  obtain ⟨M,hm⟩ := enlarged a
  have hpr (x : B) : x ∈ M ↔ ∃ b : B, b*a=x := by
    constructor
    · intro h
      obtain ⟨j,b,hb⟩ := (hm x).mp h
      exact ⟨b,sub_eq_zero.mp (hpow (b*a-x) j (by rw [sub_mul,mul_assoc,← pow_succ',hb,sub_self]))⟩
    · rintro ⟨b,rfl⟩
      exact (hm _).mpr ⟨0,b,by simp⟩
  have hproper : M ≠ ⊤ :=
    fun ht => no_left_inv hw ((hpr 1).mp ((Ideal.eq_top_iff_one M).mp ht))
  have htwo : Ideal.IsTwoSided M.topologicalClosure := by
    refine ⟨fun {x} b hx => ?_⟩
    have hpre : IsClosed {u : B | u*b ∈ M.topologicalClosure} :=
      M.isClosed_topologicalClosure.preimage (continuous_mul_const b)
    refine closure_minimal ?_ hpre (show x ∈ closure (M : Set B) from hx)
    intro u hu
    obtain ⟨t,rfl⟩ := (hpr u).mp hu
    exact M.le_topologicalClosure ((hpr _).mpr ⟨t*b,by rw [mul_assoc,mul_assoc,he]⟩)
  have hnon : M.topologicalClosure ≠ ⊥ := by
    have hmem := M.le_topologicalClosure ((hpr a).mpr ⟨1,one_mul _⟩)
    intro ht
    exact hne (by simpa [ht] using hmem)
  exact obstruction v w hw a rfl M hm hproper
    (DZFinCodim.fg_of_finite_codim_of_DZ hfg _ (hj _ htwo M.isClosed_topologicalClosure hnon))

end

-- Razmyslov's central polynomial from R4 rules out a separating collection
-- of matrix quotients of the same size. The trace polynomial detects every
-- entry in the image of an element in the kernel of one quotient.
set_option maxHeartbeats 850000 in
private lemma matrix_not_separating {B : Type} [Ring B] [Algebra ℂ B] [Nontrivial B]
    (hinf : ¬ Module.Finite ℂ B)
    (hcenter : ∀ a : B, (∀ x : B, a*x=x*a) → ∃ c : ℂ, a = algebraMap ℂ B c)
    (d : ℕ) (hd : 0 < d)
    (P : (B →ₐ[ℂ] Matrix (Fin d) (Fin d) ℂ) → Prop)
    (hs : ∀ f, P f → Function.Surjective f) :
    ∃ z : B, z ≠ 0 ∧ ∀ f, P f → f z = 0 := by
  classical
  let _ : NeZero d := ⟨hd.ne'⟩
  by_contra hbad
  have sep (a : B) (h : ∀ f, P f → f a = 0) : a = 0 := by
    by_contra hn; exact hbad ⟨a,hn,h⟩
  obtain ⟨f,hf⟩ : ∃ f, P f := by
    by_contra! hnone
    exact one_ne_zero (sep 1 fun f h => (hnone f h).elim)
  have central (z : B) (hz : ∀ g, P g → ∃ c : ℂ, g z = c • 1) :
      ∃ c : ℂ, z = algebraMap ℂ B c := by
    apply hcenter
    intro b
    apply sub_eq_zero.mp
    apply sep
    intro g hg
    obtain ⟨c,hc⟩ := hz g hg
    rw [map_sub,map_mul,map_mul,hc,smul_mul_assoc,mul_smul_comm,one_mul,mul_one,sub_self]
  obtain ⟨C,T,hCmap,_,hCne,hCcenter,_,_,hTmap,_,_,_,_,hTmat⟩ :=
    R2Razmyslov.razmyslov_package
  obtain ⟨U,V,W,hW⟩ := hCne hd (le_refl d)
  choose X hX using fun i => hs f hf (U i)
  choose Y hY using fun i => hs f hf (V i)
  obtain ⟨b,hb⟩ := hs f hf W
  let p := C d X Y b
  have cp (g : B →ₐ[ℂ] Matrix (Fin d) (Fin d) ℂ) :
      g p = C d (g ∘ X) (g ∘ Y) (g b) := hCmap g.toRingHom d X Y b
  have hp₀ : f p ≠ 0 := by
    rw [cp,show f ∘ X = U from funext hX,show f ∘ Y = V from funext hY,hb]
    exact hW
  obtain ⟨c,hc⟩ := central p (fun g _ => by rw [cp]; exact hCcenter _ _ _ _)
  have hp (g : B →ₐ[ℂ] Matrix (Fin d) (Fin d) ℂ) : g p ≠ 0 := by
    rw [hc,AlgHom.commutes] at hp₀ ⊢
    exact hp₀
  have ht (a : B) (g : B →ₐ[ℂ] Matrix (Fin d) (Fin d) ℂ) :
      g (T d X Y b a) = ((d:ℂ) * Matrix.trace (g a)) • g p := by
    rw [cp, ← hTmat]
    exact hTmap g.toRingHom d X Y b a
  have kill (a : B) (ha : f a = 0) (g : B →ₐ[ℂ] Matrix (Fin d) (Fin d) ℂ) :
      Matrix.trace (g a) = 0 := by
    obtain ⟨μ,hμ⟩ := central (T d X Y b a) (fun u _ => by
      refine ⟨((d:ℂ) * Matrix.trace (u a)) * c,?_⟩
      rw [ht,hc,AlgHom.commutes,Algebra.algebraMap_eq_smul_one,smul_smul])
    have hz : g (T d X Y b a) = f (T d X Y b a) := by rw [hμ,AlgHom.commutes,AlgHom.commutes]
    rw [ht,ht,ha,Matrix.trace_zero,mul_zero,zero_smul] at hz
    exact (mul_eq_zero.mp ((smul_eq_zero.mp hz).resolve_right (hp g))).resolve_left
      (by exact_mod_cast hd.ne')
  have hi : Function.Injective f.toLinearMap := by
    rw [injective_iff_map_eq_zero]
    intro a ha
    apply sep
    intro g hg
    ext i j
    obtain ⟨u,hu⟩ := hs g hg (Matrix.single j i 1)
    have h := kill (u*a) (by rw [map_mul,show f a = 0 from ha,mul_zero]) g
    rw [map_mul,hu,Matrix.trace_single_mul] at h
    simpa using h
  exact hinf (Module.Finite.of_injective f.toLinearMap hi)

open private R2Bridge.spectrum_finite_of_finiteDim from OMAReductions.R_dales_zelazko_conjecture_R4

section
variable {B : Type} [NormedRing B] [NormedAlgebra ℂ B] [CompleteSpace B] [Nontrivial B]

/- Every family of closed matrix quotients of a fixed size sees only
finitely many spectral values of a given element. -/
omit [CompleteSpace B] in
private lemma visible_finite
    (hinf : ¬ Module.Finite ℂ B)
    (hj : ∀ K : Ideal B, K.IsTwoSided → IsClosed (K : Set B) → K ≠ ⊥ → Module.Finite ℂ (B ⧸ K))
    (hcenter : ∀ a : B, (∀ x : B, a*x=x*a) → ∃ c : ℂ, a = algebraMap ℂ B c)
    (v : B) (d : ℕ) (hd : 0 < d) :
    {w : ℂ | ∃ f : B →ₐ[ℂ] Matrix (Fin d) (Fin d) ℂ,
      Function.Surjective f ∧ IsClosed {x : B | f x = 0} ∧ w ∈ spectrum ℂ (f v)}.Finite := by
  let P := fun f : B →ₐ[ℂ] Matrix (Fin d) (Fin d) ℂ =>
    Function.Surjective f ∧ IsClosed {x : B | f x = 0}
  obtain ⟨z,hz,hcommon⟩ := matrix_not_separating hinf hcenter d hd P (fun _ h => h.1)
  let K : Ideal B :=
    { carrier := {x | ∀ f, P f → f x = 0}
      zero_mem' := fun f _ => map_zero f
      add_mem' := fun hx hy f h => by rw [map_add,hx f h,hy f h,zero_add]
      smul_mem' := fun r x hx f h => by rw [smul_eq_mul,map_mul,hx f h,mul_zero] }
  have htwo : K.IsTwoSided :=
    ⟨fun {x} a hx f h => by rw [map_mul,hx f h,zero_mul]⟩
  have hcl : IsClosed (K : Set B) := by
    have he : (K : Set B) = ⋂ f, ⋂ (_ : P f), {x : B | f x = 0} := by
      ext x
      exact (by simp [K])
    rw [he]
    exact isClosed_iInter fun f => isClosed_iInter fun h => h.2
  have hk : K ≠ ⊥ := by
    intro ht
    have h : z ∈ K := hcommon
    exact hz (by simpa [ht] using h)
  have hf := hj K htwo hcl hk
  apply (R2Bridge.spectrum_finite_of_finiteDim (Ideal.Quotient.mkₐ ℂ K v)).subset
  rintro w ⟨f,hf',hfcl,hw⟩
  let q := Ideal.Quotient.liftₐ K f (fun _ hx => hx f ⟨hf',hfcl⟩)
  exact (AlgHom.spectrum_apply_subset q (Ideal.Quotient.mkₐ ℂ K v)) hw

omit [CompleteSpace B] [Nontrivial B] in
private lemma sees_value {D : Type} [Ring D] [Algebra ℂ D] (f : B →ₐ[ℂ] D)
    (hs : Function.Surjective f) (v : B) (w : ℂ) (M : Ideal B) (hM : M.IsMaximal)
    (hm : v - algebraMap ℂ B w ∈ M) (hk : ∀ a : B, f a=0 → a ∈ M) :
    w ∈ spectrum ℂ (f v) := by
  intro h
  have h' : IsUnit (f v - algebraMap ℂ D w) := by
    simpa only [neg_sub] using (show IsUnit (algebraMap ℂ D w - f v) from h).neg
  obtain ⟨u,hu⟩ := hs (Ring.inverse (f v - algebraMap ℂ D w))
  have h₁ : 1-u*(v-algebraMap ℂ B w) ∈ M := by
    apply hk
    rw [map_sub,map_one,map_mul,map_sub,AlgHom.commutes,hu,Ring.inverse_mul_cancel _ h',sub_self]
  have htop : (1:B) ∈ M := by
    simpa using M.add_mem h₁ (M.mul_mem_left u hm)
  exact hM.ne_top ((Ideal.eq_top_iff_one M).mpr htop)

/-- Except for countably many spectral values, every maximal left
ideal containing the shift gives a faithful simple module. -/
private lemma few_bad_cores (hinf : ¬ Module.Finite ℂ B)
    (hj : ∀ K : Ideal B, K.IsTwoSided → IsClosed (K : Set B) → K ≠ ⊥ → Module.Finite ℂ (B ⧸ K))
    (hp : ∀ a b : B, (∀ x : B, a*x*b=0) → a=0 ∨ b=0)
    (hfg : ∀ M : Ideal B, M.IsMaximal → M.FG)
    (v : B) :
    {w : ℂ | ∃ M : Ideal B, M.IsMaximal ∧ v - algebraMap ℂ B w ∈ M ∧
      ∃ a : B, a ≠ 0 ∧ ∀ x : B, a*x ∈ M}.Countable := by
  let S : ℕ → Set ℂ := fun n => {w | ∃ f : B →ₐ[ℂ] Matrix (Fin (n+1)) (Fin (n+1)) ℂ,
      Function.Surjective f ∧ IsClosed {x : B | f x = 0} ∧ w ∈ spectrum ℂ (f v)}
  have hc : (⋃ n, S n).Countable :=
    Set.countable_iUnion fun n =>
      (visible_finite hinf hj (central_scalar hj hp hfg) v (n+1) (Nat.succ_pos _)).countable
  apply hc.mono
  rintro w ⟨M,hM,hm,a,ha,hcore⟩
  let Q : Ideal B :=
    { carrier := {b | ∀ x : B, b*x ∈ M}
      add_mem' := fun hb hc' x => by rw [add_mul]; exact M.add_mem (hb x) (hc' x)
      zero_mem' := fun x => by rw [zero_mul]; exact M.zero_mem
      smul_mem' := fun b c hh x => by
        change b*c*x ∈ M; rw [mul_assoc]; exact M.mul_mem_left _ (hh x) }
  have htwo : Q.IsTwoSided :=
    ⟨fun {b} x hb y => by rw [mul_assoc]; exact hb (x*y)⟩
  have hdef (b : B) : b ∈ Q ↔ ∀ x : B, b*x ∈ M := Iff.rfl
  have hcl := R2Bridge.isClosed_of_core_eq M Q hM hdef
  have hq : Q ≠ ⊥ := by
    intro he
    have hh : a ∈ Q := hcore
    exact ha (by simpa [he] using hh)
  obtain ⟨d,hd,⟨e⟩⟩ :=
    R2Bridge.primitive_quotient_iso_matrix M Q hM hdef (hj Q htwo hcl hq)
  obtain ⟨n,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hd.ne'
  let f := e.toAlgHom.comp (Ideal.Quotient.mkₐ ℂ Q)
  have hs : Function.Surjective f := e.surjective.comp (Ideal.Quotient.mkₐ_surjective ℂ Q)
  have hker (b : B) : f b=0 ↔ b ∈ Q := by
    change e (Ideal.Quotient.mk Q b)=0 ↔ b ∈ Q
    rw [map_eq_zero_iff e e.injective,Ideal.Quotient.eq_zero_iff_mem]
  have hclosed : IsClosed {x | f x = 0} := by
    rw [show {x | f x = 0} = (Q : Set B) from Set.ext hker]; exact hcl
  refine Set.mem_iUnion.mpr ⟨n,f,hs,hclosed,sees_value f hs v w M hM hm ?_⟩
  intro b hb
  simpa using (hdef b).mp ((hker b).mp hb) 1

end

private lemma phase (z : ℂ) : ∃ c : ℂ, ‖c‖ = 1 ∧ c*z = ↑‖z‖ := by
  by_cases hz : z = 0
  · exact ⟨1,norm_one,by simp [hz]⟩
  have hn := norm_pos_iff.mpr hz
  have hne : (‖z‖:ℂ) ≠ 0 := by exact_mod_cast hn.ne'
  refine ⟨(starRingEnd ℂ) z / ↑‖z‖,?_,?_⟩
  · rw [norm_div,Complex.norm_conj,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hn,div_self hn.ne']
  · rw [div_mul_eq_mul_div,Complex.conj_mul',div_eq_iff hne,pow_two]

section
variable {B : Type} [NormedRing B] [NormedAlgebra ℂ B]

/-- Failure to approximate the identity coset by bounded approximate
left annihilators gives normalized approximate dual Jordan chains. -/
private lemma approximate_dual (a : B) (M : Ideal B)
    (hn : ¬ ∃ (C : ℝ) (b : ℕ → B), 0 < C ∧
      (∀ n, b n-1 ∈ M) ∧ (∀ n, ‖b n‖ ≤ C) ∧
      Tendsto (fun n => ‖b n*a‖) atTop (𝓝 0))
    (ε : ℝ) (hε : 0 < ε) :
    ∃ f : B →L[ℂ] ℂ, f a=1 ∧ ∀ x ∈ M, ‖f (x*a)‖ ≤ ε*‖x‖ := by
  let _ := NormedAlgebra.restrictScalars ℝ ℂ B
  let _ : IsScalarTower ℝ ℂ B := IsScalarTower.restrictScalars ℝ ℂ B
  let R : ℝ := 1/ε
  have hR : 0 < R := by unfold R; positivity
  let S := {x : B | x ∈ M ∧ ‖x‖ ≤ R}
  let T := (fun x : B => x*a) '' S
  have hS : Convex ℝ S := by
    have hs : S = ((M.restrictScalars ℝ : Submodule ℝ B) : Set B) ∩
        Metric.closedBall (0:B) R := by
      ext x; simp [S, Metric.mem_closedBall]
    rw [hs]
    exact (M.restrictScalars ℝ).convex.inter (convex_closedBall _ _)
  have ht : Convex ℝ T := hS.linear_image (LinearMap.mulRight ℝ a)
  have ha : a ∉ closure T := by
    intro h
    obtain ⟨y,hy,hlim⟩ := mem_closure_iff_seq_limit.mp h
    have hex (n : ℕ) : ∃ x ∈ S, x*a = y n := hy n
    choose x hx he using hex
    apply hn
    refine ⟨‖(1:B)‖+R,fun n => 1-x n,by positivity,?_,?_,?_⟩
    · intro n; simpa using M.neg_mem (hx n).1
    · intro n
      exact (norm_sub_le _ _).trans (by gcongr; exact (hx n).2)
    · simp only [sub_mul,one_mul,he]
      simpa using (tendsto_const_nhds (x:=a) |>.sub hlim).norm
  obtain ⟨f,t,hsep,hfa⟩ := RCLike.geometric_hahn_banach_closed_point
    (𝕜:=ℂ) ht.closure isClosed_closure ha
  have hlt (x : B) (hx : x ∈ M) (hxr : ‖x‖ ≤ R) :
      (f (x*a)).re < ‖f a‖ :=
    lt_of_lt_of_le ((hsep _ (subset_closure (show x*a ∈ T from ⟨x,⟨hx,hxr⟩,rfl⟩))).trans hfa)
      (Complex.re_le_norm _)
  have hpos : 0 < ‖f a‖ := by simpa using hlt 0 M.zero_mem (by simpa using hR.le)
  have hne := norm_pos_iff.mp hpos
  refine ⟨(f a)⁻¹ • f,by simp [hne],?_⟩
  intro x hx
  by_cases hx0 : x = 0
  · simp [hx0]
  obtain ⟨c,hc,hphase⟩ := phase (f (x*a))
  have hxp := norm_pos_iff.mpr hx0
  let u : ℂ := ↑(R/‖x‖)*c
  have hu : ‖u • x‖ ≤ R := by
    unfold u
    rw [norm_smul,norm_mul,hc,mul_one,Complex.norm_real,Real.norm_eq_abs,
      abs_of_pos (div_pos hR hxp),div_mul_cancel₀ _ hxp.ne']
  have huM : u • x ∈ M := by rw [Algebra.smul_def]; exact M.mul_mem_left _ hx
  have hval := hlt _ huM hu
  rw [smul_mul_assoc,map_smul,smul_eq_mul] at hval
  unfold u at hval
  rw [mul_assoc,hphase,← Complex.ofReal_mul,Complex.ofReal_re,
      div_mul_eq_mul_div,div_lt_iff₀ hxp] at hval
  unfold R at hval
  rw [one_div,inv_mul_lt_iff₀ hε] at hval
  rw [smul_apply,norm_smul,norm_inv,inv_mul_le_iff₀ hpos]
  exact hval.le.trans_eq (by ring)

end

section
variable {B : Type} [NormedRing B] [NormedAlgebra ℂ B]

/-- A normalized polynomial that vanishes on the given finite set. Both
factorizations are recorded, avoiding any commutativity hypothesis on B. -/
private lemma factor_set (v : B) (w : ℂ) (F : Finset ℂ) (hw : w ∉ F) :
    let a := v - algebraMap ℂ B w
    ∃ p x : B, p = 1 + a*x ∧ p = 1 + x*a ∧
      ∀ z ∈ F, ∃ b : B, p = b*(v-algebraMap ℂ B z) := by
  classical
  intro a
  induction F using Finset.induction_on with
  | empty => exact ⟨1,0,by simp,by simp,by simp⟩
  | @insert z F hz ih =>
    obtain ⟨p,x,hL,hR,hp⟩ := ih (fun h => hw (Finset.mem_insert_of_mem h))
    have hne : w ≠ z := fun h => hw (Finset.mem_insert.mpr (Or.inl h))
    let c := (w-z)⁻¹
    let q := 1 + c • a
    have hpa : a*p=p*a := by
      calc
        a*p = a + a*x*a := by conv_lhs => rw [hR,mul_add,mul_one,← mul_assoc]
        _ = p*a := by conv_rhs => rw [hL,add_mul,one_mul]
    have hq : q = c • (v-algebraMap ℂ B z) := by
      have he : v-algebraMap ℂ B z = (w-z) • (1:B) + a := by
        unfold a; rw [← Algebra.algebraMap_eq_smul_one,map_sub]; abel
      rw [he,smul_add,smul_smul,show c*(w-z)=1 from inv_mul_cancel₀ (sub_ne_zero.mpr hne),one_smul]
    have hqp : q*p=p*q := by
      unfold q
      rw [add_mul,mul_add,one_mul,mul_one,smul_mul_assoc,mul_smul_comm,hpa]
    refine ⟨q*p,x+c • p,?_,?_,?_⟩
    · calc
        q*p = p + a*(c • p) := by unfold q; rw [add_mul,one_mul,smul_mul_assoc,mul_smul_comm]
        _ = _ := by rw [mul_add,← add_assoc]; exact congrArg (· + a*(c • p)) hL
    · calc
        q*p = p + (c • p)*a := by rw [hqp]; unfold q; rw [mul_add,mul_one,mul_smul_comm,smul_mul_assoc]
        _ = _ := by rw [add_mul,← add_assoc]; exact congrArg (· + (c • p)*a) hR
    · intro u hu
      rcases Finset.mem_insert.mp hu with rfl | hu
      · exact ⟨c • p,by rw [hqp,hq,mul_smul_comm,smul_mul_assoc]⟩
      · obtain ⟨b,hb⟩ := hp u hu
        exact ⟨q*b,by rw [hb,mul_assoc]⟩


omit [NormedAlgebra ℂ B] in
private lemma powered_factor {p a b : B} (hp : p=b*a) (h : Commute p a) (j : ℕ) :
    p^j=b^j*a^j := by
  induction j with
  | zero => simp
  | succ j ih =>
    calc
      p^(j+1) = b*a*p^j := by rw [pow_succ' p j,← hp]
      _ = b*p^j*a := by rw [mul_assoc,mul_assoc, (h.pow_left j).eq]
      _ = b^(j+1)*a^(j+1) := by rw [ih,pow_succ' b j,pow_succ a j]; simp only [mul_assoc]

/-- Finite Hermite interpolation in one algebra element. We can prescribe
zeroes of any order while preserving the value one modulo the nth power. -/
private lemma jet_factor (v : B) (w : ℂ) (F : Finset ℂ) (hw : w ∉ F) (j n : ℕ) :
    let a := v - algebraMap ℂ B w
    ∃ p x : B, p = 1 + a^n*x ∧ p = 1 + x*a^n ∧
      ∀ z ∈ F, ∃ b : B, p = b*(v-algebraMap ℂ B z)^j := by
  intro a
  obtain ⟨p,x,hL,hR,hp⟩ := factor_set v w F hw
  have hcomm : Commute p a := by
    change p*a = a*p
    calc
      p*a = a + a*x*a := by conv_lhs => rw [hL,add_mul,one_mul]
      _ = a*p := by conv_rhs => rw [hR,mul_add,mul_one,← mul_assoc]
  have hv : Commute p v := by
    have h := hcomm.add_right (show Commute p (algebraMap ℂ B w) from (Algebra.commutes w p).symm)
    rwa [show a + algebraMap ℂ B w = v by unfold a; abel] at h
  have hex (k : ℕ) : ∃ b : B, 1-p^k=a*b ∧ 1-p^k=b*a := by
    induction k with
    | zero => exact ⟨0,by simp,by simp⟩
    | succ k ih =>
      obtain ⟨b,hb,hb'⟩ := ih
      refine ⟨b-x*p^k,?_,?_⟩
      · rw [mul_sub,← hb,← mul_assoc,pow_succ' p k]
        have hx : a*x=p-1 := eq_sub_of_add_eq' hL.symm
        rw [hx,sub_mul,one_mul]; abel
      · rw [sub_mul,← hb',mul_assoc,(hcomm.pow_left k).eq,← mul_assoc,pow_succ' p k]
        have hx : x*a=p-1 := eq_sub_of_add_eq' hR.symm
        rw [hx,sub_mul,one_mul]; abel
  obtain ⟨b,hb,hb'⟩ := hex j
  have hba : Commute a b := hb.symm.trans hb'
  let q := 1-p^j
  refine ⟨1-q^n,-(b^n),?_,?_,?_⟩
  · unfold q; rw [hb,hba.mul_pow,mul_neg,sub_eq_add_neg]
  · unfold q; rw [hb',hba.symm.mul_pow,neg_mul,sub_eq_add_neg]
  · intro z hz
    obtain ⟨c,hc⟩ := hp z hz
    have hpow := powered_factor hc
      (hv.sub_right (show Commute p (algebraMap ℂ B z) from (Algebra.commutes z p).symm)) j
    refine ⟨(∑ i ∈ Finset.range n, q^i)*c^j,?_⟩
    rw [mul_assoc,← hpow,show p^j=1-q by unfold q; abel,← neg_sub q 1,mul_neg,
      geom_sum_mul,neg_sub]

/-- One bounded approximate peak of a given order gives the same norm bound
for interpolation on all finite sets, with arbitrary orders of vanishing. -/
private lemma finite_interpolation (v : B) (w : ℂ) (n : ℕ) (hn : 0 < n)
    (M : Ideal B) (hm : v - algebraMap ℂ B w ∈ M)
    (h : ∃ (C : ℝ) (b : ℕ → B), 0 < C ∧
      (∀ i, b i-1 ∈ M) ∧ (∀ i, ‖b i‖ ≤ C) ∧
      Tendsto (fun i => ‖b i*(v-algebraMap ℂ B w)^n‖) atTop (𝓝 0)) :
    ∃ K : ℕ, ∀ F : Finset ℂ, w ∉ F → ∀ j : ℕ,
      ∃ y : B, y-1 ∈ M ∧ ‖y‖ ≤ K ∧ ∀ z ∈ F, ∃ u : B, y=u*(v-algebraMap ℂ B z)^j := by
  obtain ⟨C,b,_,hb,hb',ht⟩ := h
  obtain ⟨K,hK⟩ := exists_nat_gt (C+1)
  refine ⟨K,?_⟩
  intro F hF j
  obtain ⟨p,x,hL,hR,hp⟩ := jet_factor v w F hF j n
  have ht' := ht.mul_const ‖x‖
  obtain ⟨i,hi⟩ := (ht'.eventually_lt_const (by simp : 0*‖x‖ < 1)).exists
  have hm' : (v-algebraMap ℂ B w)^n ∈ M := by
    obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
    rw [pow_succ]
    exact M.mul_mem_left _ hm
  refine ⟨b i*p,?_,?_,?_⟩
  · rw [hR,mul_add,mul_one,add_sub_right_comm,← mul_assoc]
    exact M.add_mem (hb i) (M.mul_mem_left _ hm')
  · rw [hL,mul_add,mul_one,← mul_assoc]
    exact (norm_add_le _ _).trans
      ((add_le_add (hb' i) ((norm_mul_le _ _).trans hi.le)).trans hK.le)
  · intro z hz
    obtain ⟨u,hu⟩ := hp z hz
    exact ⟨b i*u,by rw [hu,mul_assoc]⟩

end

open private R3ModB2.countable_of_uniformly_separated_map from OMAReductions.R_dales_zelazko_conjecture_R4
open private R3ModB2.omt_bound_of_isMaximal_FG from OMAReductions.R_dales_zelazko_conjecture_R4

/-- A bounded separator for each pair suffices for the separable case.
Only the first-order one-point instances of finite interpolation are needed. -/
private lemma few_interpolated {B : Type} [NormedRing B] [NormedAlgebra ℂ B]
    [CompleteSpace B] [TopologicalSpace.SeparableSpace B]
    (hfg : ∀ M : Ideal B, M.IsMaximal → M.FG)
    (v : B) (K : ℕ) (S : Set ℂ)
    (hs : ∀ w ∈ S, ∃ M : Ideal B, M.IsMaximal ∧ v - algebraMap ℂ B w ∈ M ∧
      ∀ z : ℂ, z ≠ w → ∃ y : B, y-1 ∈ M ∧ ‖y‖ ≤ K ∧ ∃ u : B, y=u*(v-algebraMap ℂ B z)) :
    S.Countable := by
  let T : ℕ → ℕ → Set ℂ := fun k L => {w |
    ∃ (M : Ideal B) (g : Fin k → B), M.IsMaximal ∧ v - algebraMap ℂ B w ∈ M ∧
      (∀ z : ℂ, z ≠ w → ∃ y : B, y-1 ∈ M ∧ ‖y‖ ≤ K ∧ ∃ u : B, y=u*(v-algebraMap ℂ B z)) ∧
      (∀ i, g i ∈ M) ∧
      ∀ m ∈ M, ∃ c : Fin k → B, (∑ i, c i*g i = m) ∧ (∀ i, ‖c i‖ ≤ (L:ℝ)*‖m‖)}
  have hcover : S ⊆ ⋃ k, ⋃ L, T k L := by
    intro w hw
    obtain ⟨M,hM,hm,hy⟩ := hs w hw
    obtain ⟨k,g,L,_,hg,hopen⟩ :=
      R3ModB2.omt_bound_of_isMaximal_FG (R2Bridge.isClosed_of_isMaximal M hM) (hfg M hM)
    exact Set.mem_iUnion.mpr ⟨k,Set.mem_iUnion.mpr ⟨L,M,g,hM,hm,hy,hg,hopen⟩⟩
  apply Set.Countable.mono hcover
  refine Set.countable_iUnion fun k => Set.countable_iUnion fun L => ?_
  choose M g hM hm hy hg hopen using fun w : T k L => w.property
  let D := (k:ℝ)*((L:ℝ)*(K:ℝ))
  have hd : 0 < D+1 := by unfold D; positivity
  refine R3ModB2.countable_of_uniformly_separated_map _ k g _ (inv_pos.mpr hd) ?_
  intro w z hne
  obtain ⟨y,hyw,hyk,u,he⟩ := hy w z (fun h => hne (Subtype.ext h.symm))
  have hyz : y ∈ M z := he.symm ▸ (M z).mul_mem_left u (hm z)
  obtain ⟨c,hc,hc'⟩ := hopen z y hyz
  let t := ∑ i, c i*g w i
  have ht : t ∈ M w := (M w).sum_mem fun i _ => (M w).mul_mem_left _ (hg w i)
  have hlow : 1 ≤ ‖y-t‖ := by
    by_contra! h
    apply (hM w).ne_top
    apply Ideal.eq_top_of_norm_lt_one (M w) ((M w).sub_mem ht hyw)
    rwa [show 1 - (t - (y-1))=y-t by abel]
  have hup : ‖y-t‖ ≤ D * dist (g w) (g z) := by
    have heq : y-t=∑ i, c i*(g z i-g w i) := by
      simp only [mul_sub,Finset.sum_sub_distrib,hc,t]
    rw [heq]
    calc
      _ ≤ ∑ i, ‖c i*(g z i-g w i)‖ := norm_sum_le _ _
      _ ≤ ∑ _i : Fin k, (L:ℝ)*(K:ℝ)*dist (g w) (g z) := by
        apply Finset.sum_le_sum
        intro i _
        apply (norm_mul_le _ _).trans
        refine mul_le_mul ((hc' i).trans (mul_le_mul_of_nonneg_left hyk (by positivity)))
          ?_ (norm_nonneg _) (by positivity)
        rw [← dist_eq_norm,dist_comm]
        exact dist_le_pi_dist _ _ i
      _ = _ := by simp [D,mul_assoc]
  rw [inv_le_iff_one_le_mul₀ hd]
  nlinarith only [hlow,hup,dist_nonneg (x:=g w) (y:=g z)]

/-- If even first-order approximate peaks are absent, the product of the
distance to w with the resolvent norm diverges on every exterior approach. -/
private lemma resolvent_growth {B : Type} [NormedRing B] [NormedAlgebra ℂ B]
    [CompleteSpace B] (v : B) (w : ℂ) (hw : w ∈ frontier (spectrum ℂ v))
    (M : Ideal B) (hM : M.IsMaximal) (hm : v - algebraMap ℂ B w ∈ M)
    (hn : ¬ ∃ (n : ℕ), 0 < n ∧ ∃ (C : ℝ) (b : ℕ → B), 0 < C ∧
      (∀ i, b i-1 ∈ M) ∧ (∀ i, ‖b i‖ ≤ C) ∧
      Tendsto (fun i => ‖b i*(v-algebraMap ℂ B w)^n‖) atTop (𝓝 0)) :
    ∀ L : ℝ, 0 < L → ∃ δ : ℝ, 0 < δ ∧ ∀ z : ℂ, z ∉ spectrum ℂ v → ‖z-w‖ < δ →
      L < ‖z-w‖*‖Ring.inverse (v-algebraMap ℂ B z)‖ := by
  intro L hL
  by_contra! hbad
  let S := {z : ℂ | z ∉ spectrum ℂ v ∧ ‖z-w‖*‖Ring.inverse (v-algebraMap ℂ B z)‖ ≤ L}
  have hs : w ∈ closure S := by
    apply Metric.mem_closure_iff.mpr
    intro δ hδ
    obtain ⟨z,hz,hzw,hbd⟩ := hbad δ hδ
    exact ⟨z,⟨hz,hbd⟩,by rw [dist_comm,dist_eq_norm]; exact hzw⟩
  obtain ⟨ζ,hζ,hlim⟩ := mem_closure_iff_seq_limit.mp hs
  have hlin : w ∈ R3ModB2.E_lin B v :=
    ⟨(spectrum.isClosed v).frontier_subset hw,L,ζ,hL,hlim,fun i => (hζ i).1,fun i => (hζ i).2⟩
  obtain ⟨_,_,hpeak⟩ := R3ModB2.E_lin_subset_E_peak v hlin
  apply hn
  exact ⟨1,one_pos,by simpa only [pow_one] using hpeak M hM hm⟩

/-- Count the points that admit bounded interpolation at any finite set of
other complex numbers, with arbitrary orders of vanishing. The separable
case is proved below from a separation estimate on generators. -/
def H1 : Prop :=
  ∀ (B : Type) [NormedRing B] [NormedAlgebra ℂ B] [CompleteSpace B],
    (∀ K : Ideal B, K.IsTwoSided → IsClosed (K : Set B) → K ≠ ⊥ → Module.Finite ℂ (B ⧸ K)) →
    Ring.jacobson B = ⊥ →
    (∀ a b : B, (∀ x : B, a*x*b=0) → a=0 ∨ b=0) →
    (∀ p : B, p*p=p → (∀ x : B, ∃ c : ℂ, p*x*p=c • p) → p=0) →
    (∀ M : Ideal B, M.IsMaximal → M.FG) →
    (∀ M : Ideal B, M.IsMaximal → ∀ F : Finset B, Ideal.span (F : Set B) = M →
      ∃ ε : ℝ, 0 < ε ∧ ∀ d ∈ M, ∃ a ∈ F, ε ≤ ‖a-a*d‖) →
    ¬ TopologicalSpace.SeparableSpace B → ∀ (v : B) (K : ℕ),
    (
    {w ∈ frontier (spectrum ℂ v) |
      let a := v - algebraMap ℂ B w
      (∀ N : Ideal B, N.IsMaximal → a ∈ N →
        ∀ b : B, (∀ x : B, b*x ∈ N) → b=0) ∧
      ∃ J M : Ideal B, IsClosed (J : Set B) ∧ ¬ J.FG ∧ ¬ Module.Finite ℂ (B ⧸ J) ∧
        (J : Set B) = closure {x : B | ∃ (j : ℕ) (b : B), x*a^j=b*a^(j+1)} ∧
        M.IsMaximal ∧ J < M ∧ a ∈ M ∧
        ∀ F : Finset ℂ, w ∉ F → ∀ j : ℕ,
          ∃ y : B, y-1 ∈ M ∧ ‖y‖ ≤ K ∧
            ∀ z ∈ F, ∃ u : B, y=u*(v-algebraMap ℂ B z)^j}).Countable

/-- Count the points with fast resolvent growth and continuous linear
functionals that distinguish every power from its bounded left multiples
by the maximal ideal. -/
def H2 : Prop :=
  ∀ (B : Type) [NormedRing B] [NormedAlgebra ℂ B] [CompleteSpace B],
    (∀ K : Ideal B, K.IsTwoSided → IsClosed (K : Set B) → K ≠ ⊥ → Module.Finite ℂ (B ⧸ K)) →
    Ring.jacobson B = ⊥ →
    (∀ a b : B, (∀ x : B, a*x*b=0) → a=0 ∨ b=0) →
    (∀ p : B, p*p=p → (∀ x : B, ∃ c : ℂ, p*x*p=c • p) → p=0) →
    (∀ M : Ideal B, M.IsMaximal → M.FG) →
    (∀ M : Ideal B, M.IsMaximal → ∀ F : Finset B, Ideal.span (F : Set B) = M →
      ∃ ε : ℝ, 0 < ε ∧ ∀ d ∈ M, ∃ a ∈ F, ε ≤ ‖a-a*d‖) →
    ∀ v : B,
    (
    {w ∈ frontier (spectrum ℂ v) |
      let a := v - algebraMap ℂ B w
      (∀ N : Ideal B, N.IsMaximal → a ∈ N →
        ∀ b : B, (∀ x : B, b*x ∈ N) → b=0) ∧
      ∃ J M : Ideal B, IsClosed (J : Set B) ∧ ¬ J.FG ∧ ¬ Module.Finite ℂ (B ⧸ J) ∧
        (J : Set B) = closure {x : B | ∃ (j : ℕ) (b : B), x*a^j=b*a^(j+1)} ∧
        M.IsMaximal ∧ J < M ∧ a ∈ M ∧
        (∀ L : ℝ, 0 < L → ∃ δ : ℝ, 0 < δ ∧ ∀ z : ℂ, z ∉ spectrum ℂ v → ‖z-w‖ < δ →
          L < ‖z-w‖*‖Ring.inverse (v-algebraMap ℂ B z)‖) ∧
        ∀ n : ℕ, 0 < n → ∀ ε : ℝ, 0 < ε → ∃ f : B →L[ℂ] ℂ,
          f (a^n)=1 ∧ ∀ x ∈ M, ‖f (x*a^n)‖ ≤ ε*‖x‖}).Countable

section
set_option maxHeartbeats 1700000 in
theorem main : H1 → H2 → OMA.R_dales_zelazko_conjecture_R4.H1 := by
  intro h₁ h₂ B _ _ _ hj hss hp hprim hsoc hrau _ _ hfg
  by_contra hinf
  obtain ⟨M₀,hM₀,_⟩ := hprim
  have hnt : Nontrivial B := by
    refine ⟨1,0,fun he => hM₀.ne_top ((Ideal.eq_top_iff_one _).mpr ?_)⟩
    rw [he]
    exact M₀.zero_mem
  obtain ⟨v,hv⟩ := uncountable_spectrum hss hsoc
  have hunc := many_accumulations (many_boundary (spectrum.isCompact (𝕜:=ℂ) v) hv)
  have hbad := few_bad_cores hinf hj hp hfg v
  let S : ℕ → Set ℂ := fun K =>
    {w ∈ frontier (spectrum ℂ v) |
      let a := v - algebraMap ℂ B w
      (∀ N : Ideal B, N.IsMaximal → a ∈ N →
        ∀ b : B, (∀ x : B, b*x ∈ N) → b=0) ∧
      ∃ J M : Ideal B, IsClosed (J : Set B) ∧ ¬ J.FG ∧ ¬ Module.Finite ℂ (B ⧸ J) ∧
        (J : Set B) = closure {x : B | ∃ (j : ℕ) (b : B), x*a^j=b*a^(j+1)} ∧
        M.IsMaximal ∧ J < M ∧ a ∈ M ∧
        ∀ F : Finset ℂ, w ∉ F → ∀ j : ℕ,
          ∃ y : B, y-1 ∈ M ∧ ‖y‖ ≤ K ∧
            ∀ z ∈ F, ∃ u : B, y=u*(v-algebraMap ℂ B z)^j}
  let T : Set ℂ :=
    {w ∈ frontier (spectrum ℂ v) |
      let a := v - algebraMap ℂ B w
      (∀ N : Ideal B, N.IsMaximal → a ∈ N →
        ∀ b : B, (∀ x : B, b*x ∈ N) → b=0) ∧
      ∃ J M : Ideal B, IsClosed (J : Set B) ∧ ¬ J.FG ∧ ¬ Module.Finite ℂ (B ⧸ J) ∧
        (J : Set B) = closure {x : B | ∃ (j : ℕ) (b : B), x*a^j=b*a^(j+1)} ∧
        M.IsMaximal ∧ J < M ∧ a ∈ M ∧
        (∀ L : ℝ, 0 < L → ∃ δ : ℝ, 0 < δ ∧ ∀ z : ℂ, z ∉ spectrum ℂ v → ‖z-w‖ < δ →
          L < ‖z-w‖*‖Ring.inverse (v-algebraMap ℂ B z)‖) ∧
        ∀ n : ℕ, 0 < n → ∀ ε : ℝ, 0 < ε → ∃ f : B →L[ℂ] ℂ,
          f (a^n)=1 ∧ ∀ x ∈ M, ‖f (x*a^n)‖ ≤ ε*‖x‖}
  have hT : T.Countable := h₂ B hj hss hp hsoc hfg hrau v
  have hS (K : ℕ) : (S K).Countable := by
    by_cases hsep : TopologicalSpace.SeparableSpace B
    · apply few_interpolated hfg v K
      rintro w ⟨_,_,J,M,_,_,_,_,hM,_,hm,hint⟩
      refine ⟨M,hM,hm,?_⟩
      intro z hne
      obtain ⟨y,hy,hk,hh⟩ := hint {z} (by simpa using hne.symm) 1
      exact ⟨y,hy,hk,by simpa only [pow_one] using hh z (Finset.mem_singleton_self _)⟩
    · exact h₁ B hj hss hp hsoc hfg hrau hsep v K
  apply hunc
  apply (hbad.union ((Set.countable_iUnion hS).union hT)).mono
  rintro w ⟨hw,hacc⟩
  rw [Set.mem_union]
  apply or_iff_not_imp_left.mpr
  intro hgood
  let a := v-algebraMap ℂ B w
  have hfaithful (N : Ideal B) (hN : N.IsMaximal) (ha : a ∈ N)
      (b : B) (hb : ∀ x : B, b*x ∈ N) : b=0 := by
    by_contra hn
    exact hgood ⟨N,hN,ha,b,hn,hb⟩
  obtain ⟨J,hcl,hJ,hq,he⟩ := large_quotient v w hw hacc hfg
  have hproper : J ≠ ⊤ := by
    intro e
    apply hJ
    rw [e]
    exact Ideal.fg_top B
  obtain ⟨M,hM,hJM⟩ := Ideal.exists_le_maximal J hproper
  have hlt : J < M := lt_of_le_of_ne hJM (fun e => hJ (e.symm ▸ hfg M hM))
  have hm : a ∈ M := by
    apply hJM
    change a ∈ (J : Set B)
    rw [he]
    apply subset_closure
    exact ⟨0,1,by simp [a]⟩
  by_cases h : ∃ (n : ℕ), 0 < n ∧ ∃ (C : ℝ) (b : ℕ → B), 0 < C ∧
      (∀ i, b i-1 ∈ M) ∧ (∀ i, ‖b i‖ ≤ C) ∧ Tendsto (fun i => ‖b i*a^n‖) atTop (𝓝 0)
  · obtain ⟨n,hn,hpeak⟩ := h
    obtain ⟨K,hint⟩ := finite_interpolation v w n hn M hm hpeak
    exact Or.inl (Set.mem_iUnion.mpr ⟨K,hw,hfaithful,J,M,hcl,hJ,hq,he,hM,hlt,hm,hint⟩)
  · refine Or.inr ⟨hw,hfaithful,J,M,hcl,hJ,hq,he,hM,hlt,hm,
        resolvent_growth v w hw M hM hm h,?_⟩
    intro n hn ε hε
    exact approximate_dual (a^n) M (fun hpeak => h ⟨n,hn,hpeak⟩) ε hε
end

end OMA.R_dales_zelazko_conjecture_R4_H1_R1
