import OMAStatements.S_mo_153578
open OMA.S_mo_153578
open Filter Set
open scoped Topology
universe u

namespace OMA.Mo153578

variable {G : Type u} [Group G]

@[simp] lemma adj_single (g : G) (z : ℂ) :
    adjoint (MonoidAlgebra.single g z) = MonoidAlgebra.single g⁻¹ (star z) := by
  classical
  simp [adjoint, Finsupp.sum_single_index]

lemma adj_add (a b : MonoidAlgebra ℂ G) : adjoint (a + b) = adjoint a + adjoint b := by
  classical
  unfold adjoint
  change (a.coeff + b.coeff).sum _ = _
  rw [Finsupp.sum_add_index]
  · intro; simp
  · intros; simp [MonoidAlgebra.single_add]

lemma adj_smul (z : ℂ) (a : MonoidAlgebra ℂ G) :
    adjoint (z • a) = star z • adjoint a := by
  classical
  unfold adjoint
  change (z • a.coeff).sum _ = _
  rw [Finsupp.sum_smul_index]
  · simp [Finsupp.sum, Finset.smul_sum, MonoidAlgebra.smul_single, star_mul, mul_comm]
  · intro; simp

lemma adj_adj (a : MonoidAlgebra ℂ G) : adjoint (adjoint a) = a := by
  induction a using MonoidAlgebra.induction_on with
  | of g => simp [MonoidAlgebra.of_apply]
  | add a b ha hb => simp [adj_add, ha, hb]
  | smul z a ha => simp [adj_smul, ha]

lemma adj_mul (a b : MonoidAlgebra ℂ G) : adjoint (a * b) = adjoint b * adjoint a := by
  induction a using MonoidAlgebra.induction_on with
  | of g =>
    induction b using MonoidAlgebra.induction_on with
    | of h => simp [MonoidAlgebra.of_apply, MonoidAlgebra.single_mul_single]
    | add a b ha hb => simp only [mul_add, add_mul, adj_add, ha, hb]
    | smul z a ha => simp only [mul_smul_comm, smul_mul_assoc, adj_smul, ha]
  | add a c ha hc => simp [add_mul, mul_add, adj_add, ha, hc]
  | smul z a ha => simp only [smul_mul_assoc, mul_smul_comm, adj_smul, ha]

lemma sym_mul (a b : G) : symbol (a * b) = symbol a * symbol b := by
  simp [symbol, MonoidAlgebra.single_mul_single]

lemma sym_one : symbol (1 : G) = 1 := rfl

lemma adj_sym (g : G) : adjoint (symbol g) = symbol g⁻¹ := by simp [symbol]

noncomputable def eval {A : Type u} [CStarAlgebra A] (e : G →* unitary A) :
    MonoidAlgebra ℂ G →ₐ[ℂ] A :=
  MonoidAlgebra.lift ℂ A G ((unitary A).subtype.comp e)

@[simp] lemma eval_sym {A : Type u} [CStarAlgebra A] (e : G →* unitary A) (g : G) :
    eval e (symbol g) = (e g : A) := by
  exact MonoidAlgebra.lift_of _ _

lemma eval_adj {A : Type u} [CStarAlgebra A] (e : G →* unitary A) (a : MonoidAlgebra ℂ G) :
    eval e (adjoint a) = star (eval e a) := by
  induction a using MonoidAlgebra.induction_on with
  | of g =>
    change eval e (adjoint (symbol g)) = star (eval e (symbol g))
    rw [adj_sym, eval_sym, eval_sym, map_inv]
    rfl
  | add a b ha hb => simp [adj_add, ha, hb]
  | smul z a ha => simp [adj_smul, ha, star_smul]

end OMA.Mo153578

namespace OMA.Mo153578

set_option maxHeartbeats 1500000 in
lemma polar {A : Type u} [CStarAlgebra A] (ε : ℝ) (hε : 0 < ε) :
    ∃ η > 0, ∀ a : A, ‖star a * a - 1‖ < η → ‖a * star a - 1‖ < η →
      ∃ v : unitary A, ‖a - (v : A)‖ < ε := by
  cases subsingleton_or_nontrivial A with
  | inl h =>
    exact ⟨1, zero_lt_one, fun a _ _ => ⟨1, by
      rw [Subsingleton.elim a ((1 : unitary A) : A), sub_self, norm_zero]
      exact hε⟩⟩
  | inr h =>
    let f : ℝ → ℝ := fun t => (Real.sqrt (1 + t))⁻¹
    have hc : ContinuousAt f 0 := by
      apply ContinuousAt.inv₀
      · fun_prop
      · simp
    obtain ⟨δ, hδ, hb⟩ := Metric.continuousAt_iff.mp hc (ε / 4) (by positivity)
    refine ⟨min δ 1, by positivity, fun a hal har => ?_⟩
    let d := star a * a - 1
    have hd : IsSelfAdjoint d := by
      change star (star a * a - 1) = star a * a - 1
      simp
    have hspec (t : ℝ) (ht : t ∈ spectrum ℝ d) : ‖t‖ < min δ 1 :=
      (spectrum.norm_le_norm_of_mem ht).trans_lt hal
    have hp (t : ℝ) (ht : t ∈ spectrum ℝ d) : 0 < 1 + t := by
      have hh := (lt_min_iff.mp (hspec t ht)).2
      rw [Real.norm_eq_abs, abs_lt] at hh
      linarith
    have hf : ContinuousOn f (spectrum ℝ d) := by
      intro t ht
      apply ContinuousAt.continuousWithinAt
      apply ContinuousAt.inv₀
      · fun_prop
      · exact ne_of_gt (Real.sqrt_pos.2 (hp t ht))
    have hg : ContinuousOn (fun t : ℝ => 1 + t) (spectrum ℝ d) :=
      (continuous_const.add continuous_id).continuousOn
    let c : A := cfc f d
    have hsc : star c = c := (cfc_predicate f d : IsSelfAdjoint c).star_eq
    have hsum : cfc (fun t : ℝ => 1 + t) d = star a * a := by
      have h : cfc (fun t : ℝ => 1 + t) d =
          cfc (fun _ : ℝ => (1 : ℝ)) d + cfc (fun t : ℝ => t) d :=
        cfc_add (f := fun _ : ℝ => (1 : ℝ)) (g := fun t : ℝ => t) (a := d)
          continuousOn_const continuousOn_id
      rw [h, cfc_const_one ℝ d hd]
      change 1 + cfc (id : ℝ → ℝ) d = _
      rw [cfc_id ℝ d hd]
      dsimp [d]
      abel
    have hprod : c * (star a * a) * c = 1 := by
      rw [← hsum]
      change cfc f d * cfc (fun t : ℝ => 1 + t) d * cfc f d = _
      rw [← cfc_mul _ _ _ hf hg, ← cfc_mul (fun t => f t * (1 + t)) f d (hf.mul hg) hf,
        ← cfc_const_one ℝ d hd]
      apply cfc_congr
      intro t ht
      have ht' := hp t ht
      have hn := ne_of_gt (Real.sqrt_pos.2 ht')
      dsimp [f]
      field_simp
      nlinarith [Real.sq_sqrt ht'.le]
    have hcomm : c * (star a * a) = (star a * a) * c := by
      rw [← hsum]
      change cfc f d * cfc (fun t : ℝ => 1 + t) d =
        cfc (fun t : ℝ => 1 + t) d * cfc f d
      rw [← cfc_mul _ _ _ hf hg, ← cfc_mul _ _ _ hg hf]
      exact congrArg (fun k : ℝ → ℝ => cfc k d) (funext fun t => mul_comm _ _)
    have hprod' : c * (c * (star a * a)) = 1 := by
      rw [hcomm, ← mul_assoc, hprod]
    let q := Units.oneSub (1 - a * star a)
      (by rw [norm_sub_rev]; exact har.trans_le (min_le_right _ _))
    let b := star a * (↑q⁻¹ : A)
    have hq : (q : A) = a * star a := by
      rw [Units.val_oneSub]
      abel
    have hab : a * b = 1 := by
      rw [← mul_assoc, ← hq]
      exact q.val_inv
    have hl : star (a * c) * (a * c) = 1 := by
      rw [star_mul, hsc, ← hprod]
      noncomm_ring
    have hr : (a * c) * star (a * c) = 1 := by
      have hh : ((a * c) * star (a * c)) * a = a := by
        rw [star_mul, hsc]
        simp only [mul_assoc, hprod', mul_one]
      calc
        (a * c) * star (a * c) = (((a * c) * star (a * c)) * a) * b := by
          rw [mul_assoc (a * c * star (a * c)) a b, hab, mul_one]
        _ = 1 := by rw [hh, hab]
    refine ⟨⟨a * c, Unitary.mem_iff.mpr ⟨hl, hr⟩⟩, ?_⟩
    have hn : ‖c - 1‖ ≤ ε / 4 := by
      change ‖cfc f d - 1‖ ≤ _
      rw [← cfc_const_one ℝ d hd, ← cfc_sub _ _ _ hf continuousOn_const]
      apply norm_cfc_le (by positivity)
      intro t ht
      have hh := hb ((show dist t 0 < δ by
        rw [dist_zero_right]; exact (lt_min_iff.mp (hspec t ht)).1))
      simpa only [Real.dist_eq, show f 0 = 1 by simp [f], Real.norm_eq_abs] using hh.le
    have ha : ‖a‖ ≤ 2 := by
      have hb : ‖star a * a‖ ≤ ‖d‖ + 1 := by
        simpa only [d, sub_add_cancel, norm_one] using (norm_add_le d (1 : A))
      rw [CStarRing.norm_star_mul_self] at hb
      have := hal.trans_le (min_le_right δ 1)
      change ‖d‖ < 1 at this
      nlinarith [norm_nonneg a]
    change ‖a - a * c‖ < ε
    rw [norm_sub_rev, show a * c - a = a * (c - 1) by rw [mul_sub, mul_one]]
    calc
      ‖a * (c - 1)‖ ≤ ‖a‖ * ‖c - 1‖ := norm_mul_le _ _
      _ ≤ 2 * (ε / 4) := mul_le_mul ha hn (norm_nonneg _) (by norm_num)
      _ < ε := by linarith

variable {G : Type u} [Group G] [TopologicalSpace G]

set_option maxHeartbeats 1500000 in
lemma forward
    (h : ∃ (A : Type u) (_ : CStarAlgebra A), Nonempty (G ≃ₜ* unitary A)) :
    admitsUnitarySeminorm (G := G) := by
  rcases h with ⟨A, iA, ⟨e⟩⟩
  let F := eval e.toMulEquiv.toMonoidHom
  let p : RingSeminorm (MonoidAlgebra ℂ G) :=
    { toFun := fun a => ‖F a‖
      map_zero' := by simp
      add_le' := fun a b => by simpa only [map_add] using norm_add_le (F a) (F b)
      neg' := fun a => by simp
      mul_le' := fun a b => by simpa only [map_mul] using norm_mul_le (F a) (F b) }
  have hd (g h : G) : symbolDist p g h = dist (e g) (e h) := by
    change ‖F (symbol g - symbol h)‖ = dist (e g : A) (e h : A)
    rw [dist_eq_norm, map_sub]
    simp [F]
    rfl
  refine ⟨p, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro z a
    change ‖F (z • a)‖ = ‖z‖ * ‖F a‖
    rw [map_smul, norm_smul]
  · intro a
    change ‖F (adjoint a)‖ = ‖F a‖
    simp [F, eval_adj]
  · intro a
    change ‖F (adjoint a * a)‖ = ‖F a‖ ^ 2
    rw [map_mul, eval_adj, CStarRing.norm_star_mul_self, pow_two]
  · intro g h hh
    exact e.injective (dist_eq_zero.mp ((hd g h).symm.trans hh))
  · intro s hs
    let : CompleteSpace (unitary A) := isClosed_unitary.completeSpace_coe
    obtain ⟨v, hv⟩ := cauchySeq_tendsto_of_complete
      (Metric.cauchySeq_iff.mpr (by simpa only [hd] using hs) :
        CauchySeq (fun n => e (s n)))
    exact ⟨e.symm v, by simpa only [hd, e.apply_symm_apply] using Metric.tendsto_atTop.mp hv⟩
  · intro ε hε
    obtain ⟨η, hη, hr⟩ := polar (A := A) ε hε
    refine ⟨η, hη, fun a hl hh => ?_⟩
    change ‖F (adjoint a * a - 1)‖ < η at hl
    change ‖F (a * adjoint a - 1)‖ < η at hh
    have hF (a : MonoidAlgebra ℂ G) : F (adjoint a) = star (F a) := eval_adj _ _
    simp only [map_sub, map_mul, hF, map_one] at hl hh
    obtain ⟨v, hv⟩ := hr (F a) hl hh
    refine ⟨e.symm v, ?_⟩
    change ‖F (a - symbol (e.symm v))‖ < ε
    rw [map_sub, show F (symbol (e.symm v)) = (e (e.symm v) : A) from eval_sym _ _,
      e.apply_symm_apply]
    exact hv
  · intro S
    rw [← e.toHomeomorph.isOpen_image, Metric.isOpen_iff]
    constructor
    · rintro h g hg
      obtain ⟨ε, hε, hb⟩ := h (e g) ⟨g, hg, rfl⟩
      refine ⟨ε, hε, fun k hk => ?_⟩
      have hm : e k ∈ Metric.ball (e g) ε := by
        change dist (e k) (e g) < ε
        rwa [dist_comm, ← hd]
      obtain ⟨j, hj, hjk⟩ := hb hm
      rwa [← e.injective hjk]
    · rintro h _ ⟨g, hg, rfl⟩
      obtain ⟨ε, hε, hb⟩ := h g hg
      refine ⟨ε, hε, ?_⟩
      intro y hy
      obtain ⟨k, rfl⟩ := e.surjective y
      change dist (e k) (e g) < ε at hy
      exact ⟨k, hb k (by rwa [hd, dist_comm]), rfl⟩

end OMA.Mo153578

namespace OMA.Mo153578

open UniformSpace
variable {G : Type u} [Group G]

lemma adj_sub (a b : MonoidAlgebra ℂ G) : adjoint (a - b) = adjoint a - adjoint b := by
  have ha := adj_add (a - b) b
  rw [sub_add_cancel] at ha
  exact eq_sub_of_add_eq ha.symm

set_option maxHeartbeats 1500000 in
lemma backward [TopologicalSpace G] (hp : admitsUnitarySeminorm (G := G)) :
    ∃ (A : Type u) (_ : CStarAlgebra A), Nonempty (G ≃ₜ* unitary A) := by
  classical
  rcases hp with ⟨p, hs, hstar, hcs, hinj, hcomplete, hround, hopen⟩
  let R := MonoidAlgebra ℂ G
  let : SeminormedRing R := p.toSeminormedRing
  let : NormedAlgebra ℂ R := { norm_smul_le := fun z a => (hs z a).le }
  let A := Completion R
  let σ : A → A := Completion.map (adjoint : R → R)
  have hi : Isometry (adjoint : R → R) := by
    refine Isometry.of_dist_eq fun a b => ?_
    rw [dist_eq_norm, dist_eq_norm, ← adj_sub]
    exact hstar _
  have hσ : Continuous σ := Completion.continuous_map
  have hcoe (a : R) : σ (a : A) = ((adjoint a : R) : A) :=
    Completion.map_coe hi.uniformContinuous a
  let instA : CStarAlgebra A :=
    { star := σ
      star_involutive := by
        intro a
        refine Completion.induction_on a (isClosed_eq (hσ.comp hσ) continuous_id) fun b => ?_
        rw [hcoe, hcoe, adj_adj]
      star_mul := by
        intro a b
        refine Completion.induction_on₂ a b
          (isClosed_eq (hσ.comp (continuous_fst.mul continuous_snd))
            ((hσ.comp continuous_snd).mul (hσ.comp continuous_fst))) fun a b => ?_
        change σ ((a : A) * (b : A)) = σ (b : A) * σ (a : A)
        rw [← Completion.coe_mul, hcoe, adj_mul, Completion.coe_mul, hcoe, hcoe]
      star_add := by
        intro a b
        refine Completion.induction_on₂ a b
          (isClosed_eq (hσ.comp (continuous_fst.add continuous_snd))
            ((hσ.comp continuous_fst).add (hσ.comp continuous_snd))) fun a b => ?_
        change σ ((a : A) + (b : A)) = σ (a : A) + σ (b : A)
        rw [← Completion.coe_add, hcoe, adj_add, Completion.coe_add, hcoe, hcoe]
      star_smul := by
        intro z a
        refine Completion.induction_on a
          (isClosed_eq (hσ.comp (continuous_id.const_smul z))
            (hσ.const_smul (star z))) fun b => ?_
        change σ (z • (b : A)) = star z • σ (b : A)
        rw [← Completion.coe_smul, hcoe, adj_smul, Completion.coe_smul, hcoe]
      norm_smul_le := fun z a => (norm_smul z a).le
      norm_mul_self_le := by
        intro a
        refine Completion.induction_on a
          (isClosed_le (continuous_norm.mul continuous_norm)
            (continuous_norm.comp (hσ.mul continuous_id))) fun b => ?_
        change ‖(b : A)‖ * ‖(b : A)‖ ≤ ‖σ (b : A) * (b : A)‖
        rw [hcoe, ← Completion.coe_mul, Completion.norm_coe, Completion.norm_coe, ← pow_two]
        exact (hcs b).ge }
  have hstarcoe (a : R) : star (a : A) = ((adjoint a : R) : A) := hcoe a
  let f : G →* unitary A :=
    { toFun := fun g => ⟨(symbol g : R), by
        rw [Unitary.mem_iff]
        change star ((symbol g : R) : A) * _ = _ ∧ _ * star ((symbol g : R) : A) = _
        rw [hstarcoe, adj_sym, ← Completion.coe_mul, ← Completion.coe_mul,
          ← sym_mul, ← sym_mul, inv_mul_cancel, mul_inv_cancel, sym_one, Completion.coe_one]
        exact ⟨rfl, rfl⟩⟩
      map_one' := by
        apply Subtype.ext
        change ((symbol (1 : G) : R) : A) = 1
        rw [sym_one, Completion.coe_one]
      map_mul' := fun g h => by
        apply Subtype.ext
        change ((symbol (g * h) : R) : A) = ((symbol g : R) : A) * ((symbol h : R) : A)
        rw [sym_mul, Completion.coe_mul] }
  have hd (g h : G) : dist (f g) (f h) = symbolDist p g h := by
    change dist ((symbol g : R) : A) ((symbol h : R) : A) = _
    rw [dist_eq_norm, ← Completion.coe_sub, Completion.norm_coe]
    rfl
  have hfi : Function.Injective f := by
    intro g h hh
    apply hinj g h
    rw [← hd, hh, dist_self]
  have hfs : Function.Surjective f := by
    intro v
    have hu : ∀ ε > 0, ∃ g, dist (f g) v < ε := by
      intro ε hε
      obtain ⟨η, hη, hr⟩ := hround (ε / 2) (by positivity)
      have hl : Continuous (fun x : A => star x * x - 1) := by fun_prop
      have hh : Continuous (fun x : A => x * star x - 1) := by fun_prop
      have hv := (Unitary.mem_iff.mp v.property)
      obtain ⟨δ, hδ, hδl⟩ := Metric.continuousAt_iff.mp hl.continuousAt η hη
      obtain ⟨ξ, hξ, hξr⟩ := Metric.continuousAt_iff.mp hh.continuousAt η hη
      obtain ⟨x, ⟨a, rfl⟩, hx⟩ :=
        Metric.mem_closure_iff.mp (Completion.denseRange_coe (v : A))
          (min (ε / 2) (min δ ξ)) (by positivity)
      rw [dist_comm, lt_min_iff, lt_min_iff] at hx
      have hla := hδl hx.2.1
      have hra := hξr hx.2.2
      simp only [hv.1, hv.2, sub_self, dist_zero_right, hstarcoe] at hla hra
      rw [← Completion.coe_mul, ← Completion.coe_one, ← Completion.coe_sub, Completion.norm_coe] at hla hra
      obtain ⟨g, hg⟩ := hr a hla hra
      refine ⟨g, (dist_triangle ((symbol g : R) : A) (a : A) (v : A)).trans_lt ?_⟩
      have hga : dist ((symbol g : R) : A) (a : A) < ε / 2 := by
        rw [dist_comm, dist_eq_norm, ← Completion.coe_sub, Completion.norm_coe]
        exact hg
      linarith [hx.1]
    choose s hseq using fun n : ℕ => hu (1 / ((n : ℝ) + 1)) (by positivity)
    have hlim : Tendsto (fun n => f (s n)) atTop (𝓝 v) := by
      apply tendsto_iff_dist_tendsto_zero.mpr
      exact squeeze_zero (fun _ => dist_nonneg) (fun n => (hseq n).le)
        tendsto_one_div_add_atTop_nhds_zero_nat
    obtain ⟨g, hg⟩ := hcomplete s (by
      intro ε hε
      simpa only [hd] using (Metric.cauchySeq_iff.mp hlim.cauchySeq ε hε))
    have hg' : Tendsto (fun n => f (s n)) atTop (𝓝 (f g)) := by
      apply Metric.tendsto_atTop.mpr
      simpa only [hd] using hg
    exact ⟨g, tendsto_nhds_unique hg' hlim⟩
  let e := MulEquiv.ofBijective f ⟨hfi, hfs⟩
  have htop (S : Set G) : IsOpen S ↔ IsOpen (e '' S) := by
    rw [hopen S, Metric.isOpen_iff]
    constructor
    · rintro h _ ⟨g, hg, rfl⟩
      obtain ⟨ε, hε, hb⟩ := h g hg
      refine ⟨ε, hε, ?_⟩
      intro y hy
      obtain ⟨k, rfl⟩ := e.surjective y
      change dist (f k) (f g) < ε at hy
      exact ⟨k, hb k (by rwa [← hd, dist_comm]), rfl⟩
    · intro h g hg
      obtain ⟨ε, hε, hb⟩ := h (e g) ⟨g, hg, rfl⟩
      refine ⟨ε, hε, fun k hk => ?_⟩
      have hm : e k ∈ Metric.ball (e g) ε := by
        change dist (f k) (f g) < ε
        rwa [dist_comm, hd]
      obtain ⟨j, hj, hjk⟩ := hb hm
      rwa [← e.injective hjk]
  refine ⟨A, instA, ⟨{ e with continuous_toFun := ?_, continuous_invFun := ?_ }⟩⟩
  · apply continuous_def.mpr
    intro S hS
    apply (htop _).mpr
    change IsOpen (e '' (e ⁻¹' S))
    rwa [Set.image_preimage_eq _ e.surjective]
  · apply continuous_def.mpr
    intro S hS
    convert (htop S).mp hS using 1
    ext x
    change e.symm x ∈ S ↔ x ∈ e '' S
    constructor
    · exact fun hx => ⟨e.symm x, hx, e.apply_symm_apply x⟩
    · rintro ⟨y, hy, rfl⟩
      simpa only [e.symm_apply_apply] using hy

end OMA.Mo153578

theorem OMA.solution : type_of% @OMA.S_mo_153578.main := by
  intro G _ _ _
  exact ⟨OMA.Mo153578.forward, OMA.Mo153578.backward⟩
