import OMAStatements.S_mo_104373
import Mathlib
open Set Filter Topology


namespace OMA.Aux104373

def ultra_projective (X : Type) : CompactT2.Projective (Ultrafilter X) := by
  intro Y Z _tsY _tsZ _csY _t2Y _csZ _t2Z f g hf hg g_sur
  let s : Z → Y := fun z => Classical.choose <| g_sur z
  have hs : g ∘ s = id := funext fun z => Classical.choose_spec (g_sur z)
  let t : X → Y := s ∘ f ∘ (pure : X → Ultrafilter X)
  let h : Ultrafilter X → Y := Ultrafilter.extend t
  have hh : Continuous h := continuous_ultrafilter_extend _
  refine ⟨h, hh, denseRange_pure.equalizer (hg.comp hh) hf ?_⟩
  rw [Function.comp_assoc, ultrafilter_extend_extends, ← Function.comp_assoc, hs,
    Function.id_comp]

def gleasonX {A D : Type} [TopologicalSpace A] [TopologicalSpace D] [T2Space A]
    [CompactSpace A] [CompactSpace D] [T2Space D] [ExtremallyDisconnected D]
    (q : D → A) (hq : Continuous q) (hs : q.Surjective) :
    ∃ E0 : Set D, CompactSpace E0 ∧ ExtremallyDisconnected E0 ∧
      (fun x : E0 => q x.1).Surjective ∧
      ∀ V : Set E0, IsOpen V → V.Nonempty → ∃ O : Set A, IsOpen O ∧ O.Nonempty ∧
        (fun x : E0 => q x.1) ⁻¹' O ⊆ V := by
  obtain ⟨E0, hc, honto, hmin⟩ := exists_compact_surjective_zorn_subset hq hs
  haveI := hc
  set ρ : E0 → A := fun x => q x.1 with hρ
  have ρc : Continuous ρ := hq.comp continuous_subtype_val
  have ρs : ρ.Surjective := by
    intro a
    have : a ∈ q '' E0 := by rw [honto]; trivial
    obtain ⟨d, hd, rfl⟩ := this
    exact ⟨⟨d, hd⟩, rfl⟩
  have opn : ∀ V : Set E0, IsOpen V → IsOpen (ρ '' Vᶜ)ᶜ := fun V hV =>
    ((hV.isClosed_compl.isCompact).image ρc).isClosed.isOpen_compl
  have KF : ∀ V : Set E0, IsOpen V → V.Nonempty →
      IsOpen (ρ '' Vᶜ)ᶜ ∧ (ρ '' Vᶜ)ᶜ.Nonempty ∧ ρ ⁻¹' (ρ '' Vᶜ)ᶜ ⊆ V := by
    intro V hV hne
    refine ⟨opn V hV, ?_, ?_⟩
    · have h1 : Vᶜ ≠ univ := by
        intro h; obtain ⟨x, hx⟩ := hne
        have : x ∈ Vᶜ := h ▸ trivial
        exact this hx
      have := hmin Vᶜ h1 hV.isClosed_compl
      exact nonempty_compl.mpr this
    · intro x hx
      by_contra h
      exact hx ⟨x, h, rfl⟩
  have sub : ∀ U : Set E0, IsOpen U →
      closure U ⊆ Subtype.val ⁻¹' closure (q ⁻¹' (ρ '' Uᶜ)ᶜ) := by
    intro U hU
    have hU' : U ⊆ closure (ρ ⁻¹' (ρ '' Uᶜ)ᶜ) := by
      intro e he
      rw [mem_closure_iff]
      intro N hN heN
      obtain ⟨-, ⟨a, ha⟩, hsub⟩ := KF (N ∩ U) (hN.inter hU) ⟨e, heN, he⟩
      obtain ⟨y, rfl⟩ := ρs a
      refine ⟨y, (hsub ha).1, ?_⟩
      intro hy
      apply ha
      obtain ⟨z, hz, hzy⟩ := hy
      exact ⟨z, fun hz' => hz hz'.2, hzy⟩
    calc closure U ⊆ closure (ρ ⁻¹' (ρ '' Uᶜ)ᶜ) := closure_minimal hU' isClosed_closure
      _ ⊆ _ := (continuous_subtype_val (p := (· ∈ E0))).closure_preimage_subset
              (q ⁻¹' (ρ '' Uᶜ)ᶜ)
  have disj : ∀ U1 U2 : Set E0, IsOpen U1 → IsOpen U2 → Disjoint U1 U2 →
      Disjoint (closure U1) (closure U2) := by
    intro U1 U2 h1 h2 hd
    have hD : Disjoint (q ⁻¹' (ρ '' U1ᶜ)ᶜ) (q ⁻¹' (ρ '' U2ᶜ)ᶜ) := by
      rw [Set.disjoint_left]
      intro d hd1 hd2
      obtain ⟨x, hx⟩ := ρs (q d)
      have m1 : x ∈ U1 := by
        by_contra h; exact hd1 ⟨x, h, hx⟩
      have m2 : x ∈ U2 := by
        by_contra h; exact hd2 ⟨x, h, hx⟩
      exact Set.disjoint_left.mp hd m1 m2
    have hcl := ExtremallyDisconnected.disjoint_closure_of_disjoint_isOpen hD
      ((opn U1 h1).preimage hq) ((opn U2 h2).preimage hq)
    rw [Set.disjoint_left]
    intro x hx1 hx2
    exact Set.disjoint_left.mp hcl (sub U1 h1 hx1) (sub U2 h2 hx2)
  have ed : ExtremallyDisconnected E0 := by
    refine ⟨fun U hU => ?_⟩
    have hV : IsOpen (closure U)ᶜ := isClosed_closure.isOpen_compl
    have hd := disj U _ hU hV (disjoint_compl_right.mono_left subset_closure)
    have : closure U = (closure (closure U)ᶜ)ᶜ := by
      ext x; constructor
      · intro hx hx2; exact Set.disjoint_left.mp hd hx hx2
      · intro hx; by_contra h; exact hx (subset_closure h)
    rw [this]; exact isClosed_closure.isOpen_compl
  refine ⟨E0, hc, ed, ρs, fun V hV hne => ?_⟩
  obtain ⟨h1, h2, h3⟩ := KF V hV hne
  exact ⟨_, h1, h2, h3⟩

def ui_interval (U : Set unitInterval) (hU : IsOpen U) (hne : U.Nonempty) :
    ∃ a b : ℝ, a < b ∧ ∀ x : ℝ, a < x → x < b →
      ∃ h : x ∈ unitInterval, (⟨x, h⟩ : unitInterval) ∈ U := by
  obtain ⟨t, ht, rfl⟩ := isOpen_induced_iff.mp hU
  obtain ⟨⟨t0, h0⟩, ht0⟩ := hne
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp ht t0 ht0
  rcases lt_or_ge t0 1 with h1 | h1
  · refine ⟨t0, min (t0 + ε) 1, lt_min (by linarith) h1, fun x hx1 hx2 =>
      ⟨⟨by linarith [h0.1], (lt_of_lt_of_le hx2 (min_le_right _ _)).le⟩, hball ?_⟩⟩
    rw [Metric.mem_ball, Real.dist_eq, abs_lt]
    constructor <;> linarith [min_le_left (t0 + ε) 1]
  · have : t0 = 1 := le_antisymm h0.2 h1
    subst this
    refine ⟨max (1 - ε) 0, 1, max_lt (by linarith) one_pos, fun x hx1 hx2 =>
      ⟨⟨(lt_of_le_of_lt (le_max_right _ _) hx1).le, hx2.le⟩, hball ?_⟩⟩
    rw [Metric.mem_ball, Real.dist_eq, abs_lt]
    constructor <;> linarith [le_max_left (1 - ε) 0]

def SQ : Set unitInterval := {t | ∃ r : ℚ, (t : ℝ) = r}

def dens (U : Set unitInterval) (hU : IsOpen U) (hne : U.Nonempty) :
    (U ∩ SQ).Nonempty ∧ (U \ SQ).Nonempty := by
  obtain ⟨a, b, hab, h⟩ := ui_interval U hU hne
  obtain ⟨r, hr1, hr2⟩ := exists_rat_btwn hab
  obtain ⟨y, hy, hy1, hy2⟩ := exists_irrational_btwn hab
  obtain ⟨m1, k1⟩ := h r hr1 hr2
  obtain ⟨m2, k2⟩ := h y hy1 hy2
  refine ⟨⟨_, k1, r, rfl⟩, ⟨_, k2, ?_⟩⟩
  rintro ⟨s, hs⟩
  exact hy ⟨s, hs.symm⟩

def infQ {A : Type} [TopologicalSpace A] [T1Space A] (S : Set A)
    (dn : ∀ U : Set A, IsOpen U → U.Nonempty → (U ∩ S).Nonempty ∧ (U \ S).Nonempty)
    (O : Set A) (hO : IsOpen O) (hne : O.Nonempty) : (O ∩ S).Infinite ∧ (O \ S).Infinite := by
  constructor
  · intro hF
    obtain ⟨z, hz1, hz2⟩ := (dn O hO hne).2
    have hO' : IsOpen (O ∩ (O ∩ S)ᶜ) := hO.inter hF.isClosed.isOpen_compl
    obtain ⟨w, ⟨hw1, hw2⟩, hw3⟩ := (dn _ hO' ⟨z, hz1, fun h => hz2 h.2⟩).1
    exact hw2 ⟨hw1, hw3⟩
  · intro hF
    obtain ⟨z, hz1, hz2⟩ := (dn O hO hne).1
    have hO' : IsOpen (O ∩ (O \ S)ᶜ) := hO.inter hF.isClosed.isOpen_compl
    obtain ⟨w, ⟨hw1, hw2⟩, hw3⟩ := (dn _ hO' ⟨z, hz1, fun h => h.2 hz2⟩).2
    exact hw2 ⟨hw1, hw3⟩

/-- F1: a diffuse extremally disconnected compact space with a doubly dense set. -/
def existsSpace : ∃ (X : Type) (_ : TopologicalSpace X) (_ : CompactSpace X) (_ : T2Space X)
    (_ : ExtremallyDisconnected X) (E : Set X), Nonempty X ∧
    ∀ V : Set X, IsOpen V → V.Nonempty → (V ∩ E).Infinite ∧ (V \ E).Infinite := by
  haveI : ExtremallyDisconnected (Ultrafilter unitInterval) :=
    CompactT2.Projective.extremallyDisconnected (ultra_projective unitInterval)
  obtain ⟨E0, hc, ed, ρs, KF⟩ := gleasonX (Ultrafilter.extend (id : unitInterval → unitInterval))
    (continuous_ultrafilter_extend _)
    (fun a => ⟨pure a, congr_fun (ultrafilter_extend_extends id) a⟩)
  haveI := hc
  refine ⟨E0, inferInstance, hc, inferInstance, ed,
    (fun x : E0 => Ultrafilter.extend (id : unitInterval → unitInterval) x.1) ⁻¹' SQ, ?_, ?_⟩
  · obtain ⟨x, _⟩ := ρs ⟨0, unitInterval.zero_mem⟩
    exact ⟨x⟩
  · intro V hV hne
    obtain ⟨O, hO, hOne, hsub⟩ := KF V hV hne
    have hσ := Function.surjInv_eq ρs
    have hinj := Function.injective_surjInv ρs
    obtain ⟨i1, i2⟩ := infQ SQ dens O hO hOne
    constructor
    · refine (Set.Infinite.image hinj.injOn i1).mono ?_
      rintro _ ⟨a, ⟨ha1, ha2⟩, rfl⟩
      exact ⟨hsub ((congrArg (fun z => z ∈ O) (hσ a)).mpr ha1),
        (congrArg (fun z => z ∈ SQ) (hσ a)).mpr ha2⟩
    · refine (Set.Infinite.image hinj.injOn i2).mono ?_
      rintro _ ⟨a, ⟨ha1, ha2⟩, rfl⟩
      exact ⟨hsub ((congrArg (fun z => z ∈ O) (hσ a)).mpr ha1),
        fun h => ha2 ((congrArg (fun z => z ∈ SQ) (hσ a)).mp h)⟩

/-- F2: least upper bounds of bounded families of real continuous functions on ED spaces. -/
def edLub {X : Type} [TopologicalSpace X] [CompactSpace X] [T2Space X]
    [ExtremallyDisconnected X] (S : Set (X → ℝ)) (hS : ∀ f ∈ S, Continuous f)
    (M : ℝ) (hM : ∀ f ∈ S, ∀ x, f x ≤ M) (hne : S.Nonempty) :
    ∃ g : X → ℝ, Continuous g ∧ (∀ f ∈ S, ∀ x, f x ≤ g x) ∧
      ∀ k : X → ℝ, Continuous k → (∀ f ∈ S, ∀ x, f x ≤ k x) → ∀ x, g x ≤ k x := by
  obtain ⟨f0, hf0⟩ := hne
  set W : ℝ → Set X := fun r => closure {x | ∃ f ∈ S, r < f x} with hW
  have Wopen : ∀ r, IsOpen (W r) := by
    intro r
    apply ExtremallyDisconnected.open_closure
    have : {x | ∃ f ∈ S, r < f x} = ⋃ f ∈ S, f ⁻¹' Ioi r := by ext x; simp
    rw [this]; exact isOpen_biUnion fun f hf => isOpen_Ioi.preimage (hS f hf)
  have Wmono : ∀ r r' : ℝ, r ≤ r' → W r' ⊆ W r := fun r r' h =>
    closure_mono (fun x ⟨f, hf, hx⟩ => ⟨f, hf, lt_of_le_of_lt h hx⟩)
  have Wbd : ∀ r x, x ∈ W r → r < M := by
    intro r x hx; by_contra h; push Not at h
    have h0 : {x | ∃ f ∈ S, r < f x} = ∅ := by
      ext y; simp only [mem_ofPred_eq, mem_empty_iff_false, iff_false]
      rintro ⟨f, hf, hy⟩; linarith [hM f hf y]
    have : W r = ∅ := by simp only [hW, h0, closure_empty]
    rw [this] at hx; exact hx
  have Wsub : ∀ x, ∀ f ∈ S, ∀ r, r < f x → x ∈ W r := fun x f hf r h =>
    subset_closure ⟨f, hf, h⟩
  have nonem : ∀ x, ({r | x ∈ W r}).Nonempty := fun x =>
    ⟨f0 x - 1, Wsub x f0 hf0 _ (by linarith)⟩
  have bdd : ∀ x, BddAbove {r | x ∈ W r} := fun x => ⟨M, fun r hr => (Wbd r x hr).le⟩
  set g : X → ℝ := fun x => sSup {r | x ∈ W r} with hg
  have le_g : ∀ x r, x ∈ W r → r ≤ g x := fun x r h => le_csSup (bdd x) h
  have g_le : ∀ x r, x ∉ W r → g x ≤ r := by
    intro x r h
    apply csSup_le (nonem x)
    intro r' hr'
    by_contra h'; push Not at h'
    exact h (Wmono r r' h'.le hr')
  refine ⟨g, ?_, ?_, ?_⟩
  · rw [continuous_iff_continuousAt]
    intro x
    refine tendsto_order.2 ⟨fun a ha => ?_, fun a ha => ?_⟩
    · obtain ⟨r, hr, har⟩ := exists_lt_of_lt_csSup (nonem x) ha
      filter_upwards [(Wopen r).mem_nhds hr] with y hy
      exact lt_of_lt_of_le har (le_g y r hy)
    · have hx : x ∉ W ((g x + a) / 2) := by
        intro h; have := le_g x _ h; linarith
      filter_upwards [isClosed_closure.isOpen_compl.mem_nhds hx] with y hy
      have := g_le y _ hy; linarith
  · intro f hf x
    by_contra h; push Not at h
    have := le_g x ((g x + f x) / 2) (Wsub x f hf _ (by linarith))
    linarith
  · intro k hk hfk x
    apply csSup_le (nonem x)
    intro r hr
    have : W r ⊆ {y | r ≤ k y} := closure_minimal
      (fun y ⟨f, hf, hy⟩ => (hy.trans_le (hfk f hf y)).le) (isClosed_le continuous_const hk)
    exact this hr

end OMA.Aux104373

open Set Filter Topology
open scoped Classical ComplexOrder

namespace OMA.Aux104373

variable {X : Type}

noncomputable abbrev H2 (X : Type) := lp (fun _ : X => ℂ) 2
noncomputable abbrev Li (X : Type) := lp (fun _ : X => ℂ) ⊤

def normApplyLe (g : Li X) (x : X) : ‖g x‖ ≤ ‖g‖ :=
  lp.norm_apply_le_norm ENNReal.top_ne_zero g x

def mulVec (g : Li X) (ξ : H2 X) : H2 X :=
  ⟨fun x => g x * ξ x, by
    refine Memℓp.mono ((lp.memℓp ξ).norm.const_mul ‖g‖) ?_
    intro i
    simp only [norm_mul]
    exact mul_le_mul_of_nonneg_right (normApplyLe g i) (norm_nonneg _)⟩

def mulVec_apply (g : Li X) (ξ : H2 X) (x : X) : mulVec g ξ x = g x * ξ x := rfl

def mulVec_norm_le (g : Li X) (ξ : H2 X) : ‖mulVec g ξ‖ ≤ ‖g‖ * ‖ξ‖ := by
  have : ‖mulVec g ξ‖ ≤ ‖‖g‖ • ξ‖ := by
    refine lp.norm_mono (by norm_num) (fun i => ?_)
    rw [mulVec_apply, lp.coeFn_smul, Pi.smul_apply, norm_mul, norm_smul, norm_norm]
    exact mul_le_mul_of_nonneg_right (normApplyLe g i) (norm_nonneg _)
  refine this.trans ?_
  rw [norm_smul, norm_norm]

def mulLin (g : Li X) : H2 X →ₗ[ℂ] H2 X where
  toFun := mulVec g
  map_add' a b := by ext x; simp [mulVec_apply, mul_add]
  map_smul' c a := by ext x; simp [mulVec_apply]; ring

noncomputable def mulOp (g : Li X) : H2 X →L[ℂ] H2 X :=
  (mulLin g).mkContinuous ‖g‖ (fun ξ => mulVec_norm_le g ξ)

def mulOp_apply (g : Li X) (ξ : H2 X) (x : X) : mulOp g ξ x = g x * ξ x := rfl

def mulOp_norm_le (g : Li X) : ‖mulOp g‖ ≤ ‖g‖ :=
  LinearMap.mkContinuous_norm_le _ (norm_nonneg _) _

def mulOp_ext {S T : H2 X →L[ℂ] H2 X} (h : ∀ ξ x, S ξ x = T ξ x) : S = T := by
  ext ξ x; exact h ξ x

noncomputable def M : Li X →⋆ₐ[ℂ] (H2 X →L[ℂ] H2 X) where
  toFun := mulOp
  map_one' := mulOp_ext (fun ξ x => by simp [mulOp_apply, lp.infty_coeFn_one])
  map_mul' a b := mulOp_ext (fun ξ x => by
    simp [mulOp_apply, lp.infty_coeFn_mul, mul_assoc])
  map_zero' := mulOp_ext (fun ξ x => by simp [mulOp_apply])
  map_add' a b := mulOp_ext (fun ξ x => by simp [mulOp_apply, add_mul])
  commutes' c := mulOp_ext (fun ξ x => by
    simp [mulOp_apply, Algebra.algebraMap_eq_smul_one, lp.infty_coeFn_one])
  map_star' a := by
    show mulOp (star a) = ContinuousLinearMap.adjoint (mulOp a)
    rw [ContinuousLinearMap.eq_adjoint_iff]
    intro ξ η
    rw [lp.inner_eq_tsum, lp.inner_eq_tsum]
    congr 1; ext x
    simp [mulOp_apply, lp.star_apply, inner, mul_comm, mul_left_comm]; ring

def M_apply (g : Li X) (ξ : H2 X) (x : X) : M g ξ x = g x * ξ x := rfl


noncomputable def e1 (x : X) : H2 X := lp.single (E := fun _ : X => ℂ) 2 x 1

def e1_self (x : X) : e1 x x = 1 := lp.single_apply_self _ _ _

def e1_norm (x : X) : ‖e1 x‖ = 1 := by
  unfold e1
  rw [lp.norm_single (p := (2 : ENNReal)) (by simp)]
  simp

def M_norm [Nonempty X] (g : Li X) : ‖M g‖ = ‖g‖ := by
  refine le_antisymm (mulOp_norm_le g) ?_
  refine lp.norm_le_of_forall_le' _ (fun x => ?_)
  have h1 : ‖M g (e1 x)‖ ≤ ‖M g‖ * ‖e1 x‖ := (M g).le_opNorm _
  have h3 : ‖g x‖ ≤ ‖M g (e1 x)‖ := by
    have := lp.norm_apply_le_norm (p := 2) (by simp) (M g (e1 x)) x
    rw [M_apply, e1_self, mul_one] at this
    exact this
  rw [e1_norm, mul_one] at h1
  exact h3.trans h1

def M_injective [Nonempty X] : Function.Injective (M : Li X → (H2 X →L[ℂ] H2 X)) := by
  intro a b h
  have : ‖a - b‖ = 0 := by rw [← M_norm, map_sub, h, sub_self, norm_zero]
  exact sub_eq_zero.mp (norm_eq_zero.mp this)

def M_isometry [Nonempty X] : Isometry (M : Li X → (H2 X →L[ℂ] H2 X)) := by
  refine AddMonoidHomClass.isometry_of_norm (M : Li X →⋆ₐ[ℂ] (H2 X →L[ℂ] H2 X)) ?_
  intro g; exact M_norm g

def inner_M_self (g : Li X) (ξ : H2 X) :
    inner ℂ (M g ξ) ξ = ∑' x, (starRingEnd ℂ) (g x) * ((‖ξ x‖ ^ 2 : ℝ) : ℂ) := by
  rw [lp.inner_eq_tsum]
  congr 1; ext x
  rw [M_apply]
  simp only [inner, map_mul]
  push_cast
  rw [← Complex.mul_conj']
  rw [show star (g x * ξ x) = (starRingEnd ℂ) (g x * ξ x) from rfl, map_mul]
  ring

def M_nonneg_iff (g : Li X) : 0 ≤ M g ↔ ∀ x, (0 : ℂ) ≤ g x := by
  rw [ContinuousLinearMap.le_def, sub_zero, ContinuousLinearMap.isPositive_iff_complex]
  constructor
  · intro h x
    have hx := h (e1 x)
    have e : inner ℂ (M g (e1 x)) (e1 x) = (starRingEnd ℂ) (g x) := by
      unfold e1
      rw [lp.inner_single_right, M_apply, lp.single_apply_self]
      simp [inner]
    rw [e] at hx
    rw [Complex.nonneg_iff]
    obtain ⟨h1, h2⟩ := hx
    have him := congrArg Complex.im h1
    simp at him h2
    exact ⟨h2, by linarith⟩
  · intro h ξ
    have hre : ∀ x, g x = (((g x).re : ℝ) : ℂ) := by
      intro x
      have := (Complex.nonneg_iff.mp (h x)).2
      apply Complex.ext <;> simp [← this]
    have e : inner ℂ (M g ξ) ξ = ((∑' x, (g x).re * ‖ξ x‖ ^ 2 : ℝ) : ℂ) := by
      rw [inner_M_self, Complex.ofReal_tsum]
      congr 1; ext x
      rw [hre x]; simp
    rw [e]
    refine ⟨by simp, ?_⟩
    simp only [Complex.ofReal_re]
    refine tsum_nonneg (fun x => mul_nonneg ?_ (by positivity))
    exact (Complex.nonneg_iff.mp (h x)).1

def M_le_iff (a b : Li X) : M a ≤ M b ↔ ∀ x, (a x : ℂ) ≤ b x := by
  have : M a ≤ M b ↔ 0 ≤ M (b - a) := by
    rw [map_sub, sub_nonneg]
  rw [this, M_nonneg_iff]
  simp [sub_nonneg]

noncomputable abbrev sot' (T : H2 X →L[ℂ] H2 X) : H2 X →Lₚₜ[ℂ] H2 X :=
  ContinuousLinearMap.toUniformConvergenceCLM (RingHom.id ℂ) (H2 X)
    {s : Set (H2 X) | s.Finite} T

def truncApply (ξ : H2 X) (t : Finset X) (x : X) :
    (∑ i ∈ t, lp.single 2 i (ξ i)) x = if x ∈ t then ξ x else 0 := by
  classical
  rw [lp.coeFn_sum, Finset.sum_apply]
  simp only [lp.coeFn_single]
  rw [Finset.sum_pi_single]

def sotApprox (G : Finset X → Li X) (g : Li X) (C : ℝ) (hC : ∀ s, ‖G s‖ ≤ C)
    (hG : ∀ s, ∀ x ∈ s, G s x = g x) :
    Tendsto (fun s => sot' (M (G s))) atTop (𝓝 (sot' (M g))) := by
  rw [PointwiseConvergenceCLM.tendsto_iff_forall_tendsto]
  intro ξ
  show Tendsto (fun s => M (G s) ξ) atTop (𝓝 (M g ξ))
  refine Metric.tendsto_nhds.mpr (fun ε hε => ?_)
  have hS := lp.hasSum_single (p := 2) (by norm_num) ξ
  have hK : 0 < C + ‖g‖ + 1 := by
    have := (norm_nonneg (G ∅)).trans (hC ∅); positivity
  obtain ⟨t, ht⟩ := Filter.eventually_atTop.mp
    ((Metric.tendsto_nhds.mp hS) (ε / (C + ‖g‖ + 1)) (by positivity))
  refine Filter.eventually_atTop.mpr ⟨t, fun s hs => ?_⟩
  have hts : t ⊆ s := hs
  set P : H2 X := ∑ i ∈ t, lp.single 2 i (ξ i)
  have hP : dist P ξ < ε / (C + ‖g‖ + 1) := ht t le_rfl
  have hzero : (M (G s) - M g) P = 0 := by
    ext x
    rw [ContinuousLinearMap.sub_apply, lp.coeFn_sub, Pi.sub_apply, M_apply, M_apply,
      truncApply]
    by_cases hx : x ∈ t
    · rw [hG s x (hts hx)]; simp
    · simp [hx]
  have key : M (G s) ξ - M g ξ = (M (G s) - M g) (ξ - P) := by
    rw [map_sub, hzero, sub_zero, ContinuousLinearMap.sub_apply]
  rw [dist_eq_norm, key]
  calc ‖(M (G s) - M g) (ξ - P)‖ ≤ ‖M (G s) - M g‖ * ‖ξ - P‖ := ContinuousLinearMap.le_opNorm _ _
    _ ≤ (C + ‖g‖ + 1) * ‖ξ - P‖ := by
        gcongr
        calc ‖M (G s) - M g‖ ≤ ‖M (G s)‖ + ‖M g‖ := norm_sub_le _ _
          _ ≤ C + ‖g‖ + 1 := by
            have := mulOp_norm_le (G s); have := mulOp_norm_le g; have := hC s
            change ‖mulOp (G s)‖ + ‖mulOp g‖ ≤ _; linarith
    _ < (C + ‖g‖ + 1) * (ε / (C + ‖g‖ + 1)) := by
        gcongr; rw [← dist_eq_norm, dist_comm]; exact hP
    _ = ε := by field_simp


section Alg
variable [TopologicalSpace X]

def Cset : Set (Li X) := {g | Continuous (fun x => (g x : ℂ))}
def c0set : Set (Li X) := {h | ∀ ε : ℝ, 0 < ε → {x | ε ≤ ‖h x‖}.Finite}
def Dec (k f : Li X) : Prop := f ∈ Cset ∧ k - f ∈ c0set

def c0_add {a b : Li X} (ha : a ∈ c0set) (hb : b ∈ c0set) : a + b ∈ c0set := by
  intro ε hε
  refine ((ha (ε / 2) (by positivity)).union (hb (ε / 2) (by positivity))).subset ?_
  intro x hx
  simp only [mem_setOf_eq, mem_union] at hx ⊢
  rw [lp.coeFn_add, Pi.add_apply] at hx
  by_contra hc; push_neg at hc
  have := norm_add_le (a x) (b x); linarith [hc.1, hc.2]

def c0_mul_left (a : Li X) {b : Li X} (hb : b ∈ c0set) : a * b ∈ c0set := by
  intro ε hε
  refine (hb (ε / (‖a‖ + 1)) (by positivity)).subset ?_
  intro x hx
  simp only [mem_setOf_eq] at hx ⊢
  rw [lp.infty_coeFn_mul, Pi.mul_apply, norm_mul] at hx
  have h1 := normApplyLe a x
  rw [div_le_iff₀ (by positivity)]
  nlinarith [norm_nonneg (b x), norm_nonneg (a x)]

def c0_mul_right {a : Li X} (ha : a ∈ c0set) (b : Li X) : a * b ∈ c0set := by
  rw [mul_comm]; exact c0_mul_left b ha

def c0_neg {a : Li X} (ha : a ∈ c0set) : -a ∈ c0set := by
  intro ε hε
  refine (ha ε hε).subset ?_
  intro x hx; simpa using hx

def c0_sub {a b : Li X} (ha : a ∈ c0set) (hb : b ∈ c0set) : a - b ∈ c0set := by
  rw [sub_eq_add_neg]; exact c0_add ha (c0_neg hb)

def c0_zero : (0 : Li X) ∈ c0set := by
  intro ε hε
  convert (Set.finite_empty : (∅ : Set X).Finite)
  ext x; simp; linarith

def c0_star {a : Li X} (ha : a ∈ c0set) : star a ∈ c0set := by
  intro ε hε
  refine (ha ε hε).subset ?_
  intro x hx; simpa [lp.star_apply] using hx

def C_add {a b : Li X} (ha : a ∈ Cset) (hb : b ∈ Cset) : a + b ∈ Cset := by
  show Continuous (fun x => ((a + b : Li X) x : ℂ))
  simp only [lp.coeFn_add, Pi.add_apply]; exact ha.add hb

def C_mul {a b : Li X} (ha : a ∈ Cset) (hb : b ∈ Cset) : a * b ∈ Cset := by
  show Continuous (fun x => ((a * b : Li X) x : ℂ))
  simp only [lp.infty_coeFn_mul, Pi.mul_apply]; exact ha.mul hb

def C_star {a : Li X} (ha : a ∈ Cset) : star a ∈ Cset := by
  show Continuous (fun x => ((star a : Li X) x : ℂ))
  simp only [lp.star_apply]; exact continuous_star.comp ha

def C_alg (c : ℂ) : algebraMap ℂ (Li X) c ∈ Cset := by
  show Continuous (fun x => ((algebraMap ℂ (Li X) c : Li X) x : ℂ))
  have : ∀ x, ((algebraMap ℂ (Li X) c : Li X) x : ℂ) = c := by
    intro x; rw [Algebra.algebraMap_eq_smul_one, lp.coeFn_smul, lp.infty_coeFn_one]; simp
  simp only [this]; exact continuous_const

def Dec_add {k f k' f' : Li X} (h : Dec k f) (h' : Dec k' f') : Dec (k + k') (f + f') :=
  ⟨C_add h.1 h'.1, by
    have := c0_add h.2 h'.2
    convert this using 1; abel⟩

def Dec_mul {k f k' f' : Li X} (h : Dec k f) (h' : Dec k' f') : Dec (k * k') (f * f') :=
  ⟨C_mul h.1 h'.1, by
    have := c0_add (c0_mul_right h.2 k') (c0_mul_left f h'.2)
    convert this using 1; rw [sub_mul, mul_sub]; abel⟩

def Dec_star {k f : Li X} (h : Dec k f) : Dec (star k) (star f) :=
  ⟨C_star h.1, by rw [← star_sub]; exact c0_star h.2⟩

def Dec_self {f : Li X} (h : f ∈ Cset) : Dec f f := ⟨h, by rw [sub_self]; exact c0_zero⟩

def A0 : StarSubalgebra ℂ (Li X) where
  carrier := Cset
  mul_mem' := C_mul
  add_mem' := C_add
  algebraMap_mem' := C_alg
  star_mem' := C_star

def Bset : Set (Li X) := {k | ∃ f, Dec k f}

def B0 : StarSubalgebra ℂ (Li X) where
  carrier := Bset
  mul_mem' := fun ⟨_, hf⟩ ⟨_, hf'⟩ => ⟨_, Dec_mul hf hf'⟩
  add_mem' := fun ⟨_, hf⟩ ⟨_, hf'⟩ => ⟨_, Dec_add hf hf'⟩
  algebraMap_mem' c := ⟨_, Dec_self (C_alg c)⟩
  star_mem' := fun ⟨_, hf⟩ => ⟨_, Dec_star hf⟩

def A0_le_B0 : (A0 : StarSubalgebra ℂ (Li X)) ≤ B0 := fun f hf => ⟨f, Dec_self hf⟩

end Alg


section Interp
variable [TopologicalSpace X] [CompactSpace X] [T2Space X]

def realExt (s : Finset X) (u : X → ℝ) (c : ℝ) (hc : 0 ≤ c) (hu : ∀ x, |u x| ≤ c) :
    ∃ g : X → ℝ, Continuous g ∧ (∀ x ∈ s, g x = u x) ∧ ∀ x, |g x| ≤ c := by
  have hcl : IsClosed ((s : Set X)) := s.finite_toSet.isClosed
  haveI : Finite (s : Set X) := s.finite_toSet.to_subtype
  let f0 : C((s : Set X), ℝ) := ⟨fun x => u x, continuous_of_discreteTopology⟩
  obtain ⟨g, hg1, hg2⟩ := ContinuousMap.exists_extension_forall_mem_of_isClosedEmbedding f0
    (t := Icc (-c) c) (fun x => abs_le.mp (hu x)) ⟨0, by simp [hc]⟩
    hcl.isClosedEmbedding_subtypeVal
  refine ⟨g, g.continuous, fun x hx => ?_, fun x => abs_le.mpr (hg1 x)⟩
  have := congrFun hg2 ⟨x, hx⟩
  simpa [f0] using this

def interp (s : Finset X) (k : Li X) :
    ∃ f ∈ (Cset : Set (Li X)), (∀ x ∈ s, (f x : ℂ) = k x) ∧ ‖f‖ ≤ 2 * ‖k‖ := by
  have hk : ∀ x, ‖(k x : ℂ)‖ ≤ ‖k‖ := normApplyLe k
  obtain ⟨gr, hgr, hgr1, hgr2⟩ := realExt s (fun x => (k x : ℂ).re) ‖k‖ (norm_nonneg _)
    (fun x => (Complex.abs_re_le_norm _).trans (hk x))
  obtain ⟨gi, hgi, hgi1, hgi2⟩ := realExt s (fun x => (k x : ℂ).im) ‖k‖ (norm_nonneg _)
    (fun x => (Complex.abs_im_le_norm _).trans (hk x))
  have hb : ∀ x, ‖((gr x : ℂ) + (gi x : ℂ) * Complex.I)‖ ≤ 2 * ‖k‖ := by
    intro x
    calc ‖((gr x : ℂ) + (gi x : ℂ) * Complex.I)‖ ≤ ‖(gr x : ℂ)‖ + ‖(gi x : ℂ) * Complex.I‖ :=
          norm_add_le _ _
      _ = |gr x| + |gi x| := by simp [Complex.norm_real]
      _ ≤ 2 * ‖k‖ := by linarith [hgr2 x, hgi2 x]
  let f : Li X := ⟨fun x => (gr x : ℂ) + (gi x : ℂ) * Complex.I,
    memℓp_infty ⟨2 * ‖k‖, by rintro _ ⟨x, rfl⟩; exact hb x⟩⟩
  refine ⟨f, ?_, ?_, ?_⟩
  · show Continuous (fun x => (gr x : ℂ) + (gi x : ℂ) * Complex.I)
    fun_prop
  · intro x hx
    show (gr x : ℂ) + (gi x : ℂ) * Complex.I = k x
    rw [hgr1 x hx, hgi1 x hx]
    exact Complex.re_add_im _
  · exact lp.norm_le_of_forall_le (by positivity) hb

def awStar [ExtremallyDisconnected X] (S : Set (Li X)) (hS : S ⊆ Cset) :
    ∃ p ∈ (Cset : Set (Li X)), (∀ x, (p x : ℂ) = 0 ∨ (p x : ℂ) = 1) ∧
      ∀ a ∈ (Cset : Set (Li X)), ((∀ b ∈ S, b * a = 0) ↔ p * a = a) := by
  classical
  let O : Set X := ⋃ b ∈ S, {x | (b x : ℂ) ≠ 0}
  have hO : IsOpen O := by
    refine isOpen_biUnion (fun b hb => ?_)
    exact isOpen_ne_fun (hS hb) continuous_const
  let C : Set X := (closure O)ᶜ
  have hC : IsClopen C :=
    ⟨(ExtremallyDisconnected.open_closure O hO).isClosed_compl, isClosed_closure.isOpen_compl⟩
  have hpc : Continuous (C.indicator (fun _ => (1 : ℂ))) := by
    refine continuous_indicator (fun a ha => ?_) continuous_const.continuousOn
    rw [hC.frontier_eq] at ha; exact absurd ha (Set.notMem_empty a)
  have hpv : ∀ x, ‖C.indicator (fun _ => (1 : ℂ)) x‖ ≤ 1 := by
    intro x; by_cases hx : x ∈ C <;> simp [hx]
  let p : Li X := ⟨fun x => C.indicator (fun _ => (1 : ℂ)) x,
    memℓp_infty ⟨1, by rintro _ ⟨x, rfl⟩; exact hpv x⟩⟩
  have hp : ∀ x, (p x : ℂ) = C.indicator (fun _ => (1 : ℂ)) x := fun x => rfl
  refine ⟨p, hpc, fun x => ?_, fun a ha => ?_⟩
  · rw [hp]; by_cases hx : x ∈ C <;> simp [hx]
  have ha' : Continuous (fun x => (a x : ℂ)) := ha
  have e1 : (∀ b ∈ S, b * a = 0) ↔ ∀ x ∈ O, (a x : ℂ) = 0 := by
    constructor
    · intro h x hx
      simp only [O, mem_iUnion, mem_setOf_eq] at hx
      obtain ⟨b, hb, hbx⟩ := hx
      have := congrFun (congrArg (fun f : Li X => (f : X → ℂ)) (h b hb)) x
      simp only [lp.infty_coeFn_mul, Pi.mul_apply, lp.coeFn_zero, Pi.zero_apply] at this
      exact (mul_eq_zero.mp this).resolve_left hbx
    · intro h b hb
      refine lp.ext (funext fun x => ?_)
      simp only [lp.infty_coeFn_mul, Pi.mul_apply, lp.coeFn_zero, Pi.zero_apply]
      by_cases hbx : (b x : ℂ) = 0
      · rw [hbx, zero_mul]
      · have hx : x ∈ O := by
          simp only [O, mem_iUnion, mem_setOf_eq]; exact ⟨b, hb, hbx⟩
        rw [h x hx, mul_zero]
  have e2 : (∀ x ∈ O, (a x : ℂ) = 0) ↔ ∀ x ∈ closure O, (a x : ℂ) = 0 := by
    constructor
    · intro h
      have hcl : closure O ⊆ {x | (a x : ℂ) = 0} :=
        closure_minimal h (isClosed_eq ha' continuous_const)
      exact fun x hx => hcl hx
    · exact fun h x hx => h x (subset_closure hx)
  have e3 : p * a = a ↔ ∀ x ∈ closure O, (a x : ℂ) = 0 := by
    constructor
    · intro h x hx
      have := congrFun (congrArg (fun f : Li X => (f : X → ℂ)) h) x
      simp only [lp.infty_coeFn_mul, Pi.mul_apply] at this
      rw [hp] at this
      have hxC : x ∉ C := fun h' => h' hx
      simp [hxC] at this
      exact this.symm
    · intro h
      refine lp.ext (funext fun x => ?_)
      simp only [lp.infty_coeFn_mul, Pi.mul_apply]
      rw [hp]
      by_cases hxC : x ∈ C
      · simp [hxC]
      · have hx : x ∈ closure O := by simpa [C] using hxC
        simp [hxC, h x hx]
  rw [e1, e2, e3]

end Interp


section Anal
variable [TopologicalSpace X]

def C_closed : IsClosed (Cset : Set (Li X)) := by
  refine isClosed_of_closure_subset (fun k hk => ?_)
  rw [Metric.mem_closure_iff] at hk
  show Continuous (fun x => (k x : ℂ))
  rw [continuous_iff_continuousAt]
  intro x0
  rw [Metric.continuousAt_iff']
  intro ε hε
  obtain ⟨f, hf, hkf⟩ := hk (ε / 3) (by positivity)
  have hfc : ContinuousAt (fun x => (f x : ℂ)) x0 := (show Continuous (fun x => (f x : ℂ)) from hf).continuousAt
  have hev := (Metric.continuousAt_iff'.mp hfc) (ε / 3) (by positivity)
  refine hev.mono (fun x hx => ?_)
  have h1 : ‖(k x : ℂ) - f x‖ < ε / 3 := by
    have := normApplyLe (k - f) x
    rw [lp.coeFn_sub, Pi.sub_apply] at this
    rw [dist_eq_norm] at hkf; linarith
  have h2 : ‖(k x0 : ℂ) - f x0‖ < ε / 3 := by
    have := normApplyLe (k - f) x0
    rw [lp.coeFn_sub, Pi.sub_apply] at this
    rw [dist_eq_norm] at hkf; linarith
  rw [dist_eq_norm] at hx ⊢
  calc ‖(k x : ℂ) - k x0‖ = ‖((k x : ℂ) - f x) + ((f x : ℂ) - f x0) - ((k x0 : ℂ) - f x0)‖ := by
        congr 1; ring
    _ ≤ ‖(k x : ℂ) - f x‖ + ‖(f x : ℂ) - f x0‖ + ‖(k x0 : ℂ) - f x0‖ := norm_sub_le_of_le
        (norm_add_le _ _) le_rfl
    _ < ε := by linarith

def c0_closed : IsClosed (c0set : Set (Li X)) := by
  refine isClosed_of_closure_subset (fun k hk => ?_)
  rw [Metric.mem_closure_iff] at hk
  intro ε hε
  obtain ⟨h, hh, hkh⟩ := hk (ε / 2) (by positivity)
  refine (hh (ε / 2) (by positivity)).subset (fun x hx => ?_)
  simp only [mem_setOf_eq] at hx ⊢
  have := normApplyLe (k - h) x
  rw [lp.coeFn_sub, Pi.sub_apply] at this
  rw [dist_eq_norm] at hkh
  have := norm_sub_norm_le (k x) (h x)
  linarith

variable (hInf : ∀ V : Set X, IsOpen V → V.Nonempty → V.Infinite)
include hInf

def coreBound {f h : Li X} (hf : f ∈ Cset) (hh : h ∈ c0set) (x0 : X) :
    ‖f x0‖ ≤ ‖f + h‖ := by
  refine le_of_forall_pos_lt_add (fun ε hε => ?_)
  have hfc : Continuous (fun x => (f x : ℂ)) := hf
  set V : Set X := {x | ‖(f x : ℂ) - f x0‖ < ε / 2} with hV
  have hVo : IsOpen V := isOpen_lt (continuous_norm.comp (hfc.sub continuous_const))
    continuous_const
  have hVn : V.Nonempty := ⟨x0, by simp [hV]; positivity⟩
  obtain ⟨y, hyV, hyF⟩ := ((hInf V hVo hVn).diff (hh (ε / 2) (by positivity))).nonempty
  simp only [hV, mem_setOf_eq, not_le] at hyV hyF
  have h1 := normApplyLe (f + h) y
  rw [lp.coeFn_add, Pi.add_apply] at h1
  have h2 := norm_sub_norm_le (f x0 : ℂ) (f y)
  have h3 : ‖(f x0 : ℂ) - f y‖ < ε / 2 := by rw [norm_sub_rev]; exact hyV
  have h4 : ‖(f y : ℂ)‖ ≤ ‖(f y + h y : ℂ)‖ + ‖(h y : ℂ)‖ := by
    simpa using norm_sub_le (f y + h y : ℂ) (h y)
  linarith

def Dec_unique {k f f' : Li X} (h : Dec k f) (h' : Dec k f') : f = f' := by
  have hc : f - f' ∈ Cset := by
    have := C_add h.1 (C_star (C_star h'.1))
    simp only [star_star] at this
    have h2 := C_add h.1 (show -f' ∈ Cset from by
      show Continuous (fun x => ((-f' : Li X) x : ℂ))
      simp only [lp.coeFn_neg, Pi.neg_apply]; exact (show Continuous (fun x => (f' x : ℂ)) from h'.1).neg)
    rwa [← sub_eq_add_neg] at h2
  have hz : ‖f - f' + ((k - f) - (k - f'))‖ = 0 := by
    rw [show f - f' + ((k - f) - (k - f')) = 0 by abel, norm_zero]
  have hb : ∀ x, ‖(f - f') x‖ ≤ 0 := fun x => by
    have := coreBound hInf hc (c0_sub h.2 h'.2) x
    rwa [hz] at this
  apply sub_eq_zero.mp
  ext x
  have := hb x
  have : ‖(f - f') x‖ = 0 := le_antisymm this (norm_nonneg _)
  simpa using this

noncomputable def Phi0 (k : Li X) : Li X := if h : ∃ f, Dec k f then h.choose else 0

omit hInf in
def Phi0_spec {k : Li X} (hk : k ∈ (Bset : Set (Li X))) : Dec k (Phi0 k) := by
  have hk' : ∃ f, Dec k f := hk
  unfold Phi0; rw [dif_pos hk']; exact hk'.choose_spec

def Phi0_eq {k f : Li X} (h : Dec k f) : Phi0 k = f :=
  Dec_unique hInf (Phi0_spec ⟨f, h⟩) h

def Phi0_lip {a b : Li X} (ha : a ∈ (Bset : Set (Li X))) (hb : b ∈ (Bset : Set (Li X))) :
    ‖Phi0 a - Phi0 b‖ ≤ ‖a - b‖ := by
  have da := Phi0_spec ha; have db := Phi0_spec hb
  have hc : Phi0 a - Phi0 b ∈ Cset := by
    have h2 := C_add da.1 (show -(Phi0 b) ∈ Cset from by
      show Continuous (fun x => ((-(Phi0 b) : Li X) x : ℂ))
      simp only [lp.coeFn_neg, Pi.neg_apply]
      exact (show Continuous (fun x => (Phi0 b x : ℂ)) from db.1).neg)
    rwa [← sub_eq_add_neg] at h2
  have e : Phi0 a - Phi0 b + ((a - Phi0 a) - (b - Phi0 b)) = a - b := by abel
  refine lp.norm_le_of_forall_le (norm_nonneg _) (fun x => ?_)
  have := coreBound hInf hc (c0_sub da.2 db.2) x
  rwa [e] at this

def B_closed : IsClosed (Bset : Set (Li X)) := by
  refine isClosed_of_closure_subset (fun k hk => ?_)
  obtain ⟨b, hbB, hbk⟩ := mem_closure_iff_seq_limit.mp hk
  have hcb : CauchySeq b := hbk.cauchySeq
  have hcf : CauchySeq (fun n => Phi0 (b n)) := by
    rw [Metric.cauchySeq_iff] at hcb ⊢
    intro ε hε
    obtain ⟨N, hN⟩ := hcb ε hε
    refine ⟨N, fun m hm n hn => ?_⟩
    rw [dist_eq_norm]
    exact (Phi0_lip hInf (hbB m) (hbB n)).trans_lt (by rw [← dist_eq_norm]; exact hN m hm n hn)
  obtain ⟨f, hf⟩ := cauchySeq_tendsto_of_complete hcf
  have hfC : f ∈ Cset := C_closed.mem_of_tendsto hf
    (Eventually.of_forall (fun n => (Phi0_spec (hbB n)).1))
  have hkf : k - f ∈ c0set := c0_closed.mem_of_tendsto (hbk.sub hf)
    (Eventually.of_forall (fun n => (Phi0_spec (hbB n)).2))
  exact ⟨f, hfC, hkf⟩

end Anal

section Main
variable [TopologicalSpace X]

noncomputable def mkLi (f : X → ℂ) (C : ℝ) (h : ∀ x, ‖f x‖ ≤ C) : Li X :=
  ⟨f, memℓp_infty ⟨C, by rintro _ ⟨x, rfl⟩; exact h x⟩⟩

def mkLi_apply (f : X → ℂ) (C : ℝ) (h : ∀ x, ‖f x‖ ≤ C) (x : X) : mkLi f C h x = f x := rfl

def zero_C : (0 : Li X) ∈ Cset := by
  have := C_alg (X := X) 0
  rwa [map_zero] at this

noncomputable def gfun (E : Set X) (x : X) : ℂ := if x ∈ E then 2 else 1

def gfun_le (E : Set X) (x : X) : ‖gfun E x‖ ≤ 2 := by
  unfold gfun; split_ifs <;> norm_num

noncomputable def gE (E : Set X) : Li X := mkLi (gfun E) 2 (gfun_le E)

noncomputable def ufun (E : Set X) (s : Finset X) (x : X) : ℂ := if x ∈ s then gfun E x else 0

def ufun_le (E : Set X) (s : Finset X) (x : X) : ‖ufun E s x‖ ≤ 2 := by
  unfold ufun; split_ifs
  · exact gfun_le E x
  · norm_num

noncomputable def us (E : Set X) (s : Finset X) : Li X := mkLi (ufun E s) 2 (ufun_le E s)

def us_dec (E : Set X) (s : Finset X) : Dec (us E s) 0 := by
  refine ⟨zero_C, ?_⟩
  rw [sub_zero]
  intro ε hε
  refine s.finite_toSet.subset (fun x hx => ?_)
  simp only [mem_setOf_eq] at hx
  by_contra hxs
  have : (us E s x : ℂ) = 0 := by
    show ufun E s x = 0
    unfold ufun; rw [if_neg (fun h => hxs (by simpa using h))]
  rw [this, norm_zero] at hx; linarith

def notB (E : Set X)
    (hE : ∀ V : Set X, IsOpen V → V.Nonempty → (V ∩ E).Infinite ∧ (V \ E).Infinite)
    [Nonempty X] : ¬ ∃ f, Dec (gE E) f := by
  rintro ⟨f, hfC, hfc0⟩
  obtain ⟨x0⟩ := ‹Nonempty X›
  have hfc : Continuous (fun x => (f x : ℂ)) := hfC
  set V : Set X := {x | ‖(f x : ℂ) - f x0‖ < 1 / 4} with hV
  have hVo : IsOpen V := isOpen_lt (continuous_norm.comp (hfc.sub continuous_const))
    continuous_const
  have hVn : V.Nonempty := ⟨x0, by simp [hV]⟩
  have hF := hfc0 (1 / 4) (by norm_num)
  obtain ⟨y1, ⟨hy1V, hy1E⟩, hy1F⟩ := ((hE V hVo hVn).1.diff hF).nonempty
  obtain ⟨y2, ⟨hy2V, hy2E⟩, hy2F⟩ := ((hE V hVo hVn).2.diff hF).nonempty
  simp only [hV, mem_setOf_eq, not_le] at hy1V hy2V hy1F hy2F
  rw [lp.coeFn_sub, Pi.sub_apply] at hy1F hy2F
  have g1 : (gE E y1 : ℂ) = 2 := by
    show gfun E y1 = 2; unfold gfun; rw [if_pos hy1E]
  have g2 : (gE E y2 : ℂ) = 1 := by
    show gfun E y2 = 1; unfold gfun; rw [if_neg hy2E]
  rw [g1] at hy1F; rw [g2] at hy2F
  have : ‖((2 : ℂ) - f y1) + ((f y1 : ℂ) - f x0) - ((f y2 : ℂ) - f x0) - ((1 : ℂ) - f y2)‖ < 1 := by
    calc _ ≤ ‖((2 : ℂ) - f y1) + ((f y1 : ℂ) - f x0) - ((f y2 : ℂ) - f x0)‖ + ‖(1 : ℂ) - f y2‖ :=
          norm_sub_le _ _
      _ ≤ ‖((2 : ℂ) - f y1) + ((f y1 : ℂ) - f x0)‖ + ‖(f y2 : ℂ) - f x0‖ + ‖(1 : ℂ) - f y2‖ := by
          gcongr; exact norm_sub_le _ _
      _ ≤ ‖(2 : ℂ) - f y1‖ + ‖(f y1 : ℂ) - f x0‖ + ‖(f y2 : ℂ) - f x0‖ + ‖(1 : ℂ) - f y2‖ := by
          gcongr; exact norm_add_le _ _
      _ < 1 := by linarith
  have e : ((2 : ℂ) - f y1) + ((f y1 : ℂ) - f x0) - ((f y2 : ℂ) - f x0) - ((1 : ℂ) - f y2) = 1 := by
    ring
  rw [e, norm_one] at this; exact lt_irrefl _ this

noncomputable def Psi (T : H2 X →L[ℂ] H2 X) : H2 X →L[ℂ] H2 X :=
  if h : ∃ k, k ∈ (Bset : Set (Li X)) ∧ M k = T then M (Phi0 h.choose) else 0

def Psi_M [Nonempty X] {k : Li X} (hk : k ∈ (Bset : Set (Li X))) : Psi (M k) = M (Phi0 k) := by
  have h : ∃ k', k' ∈ (Bset : Set (Li X)) ∧ M k' = M k := ⟨k, hk, rfl⟩
  unfold Psi; rw [dif_pos h]
  rw [M_injective h.choose_spec.2]

def memB {b : H2 X →L[ℂ] H2 X} (hb : b ∈ (B0 : StarSubalgebra ℂ (Li X)).map M) :
    ∃ k ∈ (Bset : Set (Li X)), M k = b := StarSubalgebra.mem_map.mp hb

def memA {b : H2 X →L[ℂ] H2 X} (hb : b ∈ (A0 : StarSubalgebra ℂ (Li X)).map M) :
    ∃ k ∈ (Cset : Set (Li X)), M k = b := StarSubalgebra.mem_map.mp hb

def one_C : (1 : Li X) ∈ Cset := by
  have := C_alg (X := X) 1
  rwa [map_one] at this

section Phi
variable [Nonempty X] (hInf : ∀ V : Set X, IsOpen V → V.Nonempty → V.Infinite)
include hInf

theorem Psi_lin {k : Li X} (hk : k ∈ (Bset : Set (Li X))) (f : Li X) (hf : Dec k f) :
    Psi (M k) = M f := by
  rw [Psi_M hk, Phi0_eq hInf hf]

theorem Psi_zero : Psi (0 : H2 X →L[ℂ] H2 X) = 0 := by
  have := Psi_lin hInf (k := 0) ⟨0, Dec_self zero_C⟩ 0 (Dec_self zero_C)
  rwa [map_zero] at this

theorem Psi_one : Psi (1 : H2 X →L[ℂ] H2 X) = 1 := by
  have := Psi_lin hInf (k := 1) ⟨1, Dec_self one_C⟩ 1 (Dec_self one_C)
  rwa [map_one] at this

theorem Psi_alg (c : ℂ) :
    Psi (algebraMap ℂ (H2 X →L[ℂ] H2 X) c) = algebraMap ℂ (H2 X →L[ℂ] H2 X) c := by
  have := Psi_lin hInf (k := algebraMap ℂ (Li X) c) ⟨_, Dec_self (C_alg c)⟩ _ (Dec_self (C_alg c))
  rwa [AlgHomClass.commutes] at this

theorem Psi_mul {a b : H2 X →L[ℂ] H2 X} (ha : a ∈ (B0 : StarSubalgebra ℂ (Li X)).map M)
    (hb : b ∈ (B0 : StarSubalgebra ℂ (Li X)).map M) : Psi (a * b) = Psi a * Psi b := by
  obtain ⟨k1, h1, e1⟩ := memB ha
  obtain ⟨k2, h2, e2⟩ := memB hb
  rw [← e1, ← e2, ← map_mul, Psi_lin hInf ⟨_, Dec_mul (Phi0_spec h1) (Phi0_spec h2)⟩ _
    (Dec_mul (Phi0_spec h1) (Phi0_spec h2)), Psi_M h1, Psi_M h2, map_mul]

theorem Psi_add {a b : H2 X →L[ℂ] H2 X} (ha : a ∈ (B0 : StarSubalgebra ℂ (Li X)).map M)
    (hb : b ∈ (B0 : StarSubalgebra ℂ (Li X)).map M) : Psi (a + b) = Psi a + Psi b := by
  obtain ⟨k1, h1, e1⟩ := memB ha
  obtain ⟨k2, h2, e2⟩ := memB hb
  rw [← e1, ← e2, ← map_add, Psi_lin hInf ⟨_, Dec_add (Phi0_spec h1) (Phi0_spec h2)⟩ _
    (Dec_add (Phi0_spec h1) (Phi0_spec h2)), Psi_M h1, Psi_M h2, map_add]

theorem Psi_star {a : H2 X →L[ℂ] H2 X} (ha : a ∈ (B0 : StarSubalgebra ℂ (Li X)).map M) :
    Psi (star a) = star (Psi a) := by
  obtain ⟨k1, h1, e1⟩ := memB ha
  rw [← e1, ← map_star, Psi_lin hInf ⟨_, Dec_star (Phi0_spec h1)⟩ _ (Dec_star (Phi0_spec h1)),
    Psi_M h1, map_star]

theorem Psi_memA {a : H2 X →L[ℂ] H2 X} (ha : a ∈ (B0 : StarSubalgebra ℂ (Li X)).map M) :
    Psi a ∈ (A0 : StarSubalgebra ℂ (Li X)).map M := by
  obtain ⟨k, hk, hkb⟩ := memB ha
  rw [← hkb, Psi_M hk]
  exact StarSubalgebra.mem_map.mpr ⟨Phi0 k, (Phi0_spec hk).1, rfl⟩

noncomputable def phiH : ((B0 : StarSubalgebra ℂ (Li X)).map M) →⋆ₐ[ℂ]
    ((A0 : StarSubalgebra ℂ (Li X)).map M) where
  toFun b := ⟨Psi (b : H2 X →L[ℂ] H2 X), Psi_memA hInf b.2⟩
  map_one' := Subtype.ext (Psi_one hInf)
  map_mul' a b := Subtype.ext (Psi_mul hInf a.2 b.2)
  map_zero' := Subtype.ext (Psi_zero hInf)
  map_add' a b := Subtype.ext (Psi_add hInf a.2 b.2)
  commutes' c := Subtype.ext (Psi_alg hInf c)
  map_star' a := Subtype.ext (Psi_star hInf a.2)

theorem phiH_apply (b) : (phiH hInf b : H2 X →L[ℂ] H2 X) = Psi (b : H2 X →L[ℂ] H2 X) := rfl

end Phi

end Main


section Clauses
variable [TopologicalSpace X] [CompactSpace X] [T2Space X] [Nonempty X]

def closedA : IsClosed (((A0 : StarSubalgebra ℂ (Li X)).map M : StarSubalgebra ℂ (H2 X →L[ℂ] H2 X)) :
    Set (H2 X →L[ℂ] H2 X)) := by
  rw [StarSubalgebra.coe_map]
  exact M_isometry.isClosedEmbedding.isClosedMap _ C_closed

def closedB (hInf : ∀ V : Set X, IsOpen V → V.Nonempty → V.Infinite) :
    IsClosed (((B0 : StarSubalgebra ℂ (Li X)).map M : StarSubalgebra ℂ (H2 X →L[ℂ] H2 X)) :
    Set (H2 X →L[ℂ] H2 X)) := by
  rw [StarSubalgebra.coe_map]
  exact M_isometry.isClosedEmbedding.isClosedMap _ (B_closed hInf)

def inClos (k : Li X) : sot' (M k) ∈ closure (sot' '' ((((A0 : StarSubalgebra ℂ (Li X)).map M :
    StarSubalgebra ℂ (H2 X →L[ℂ] H2 X))) : Set (H2 X →L[ℂ] H2 X))) := by
  choose G hG1 hG2 hG3 using fun s : Finset X => interp s k
  refine mem_closure_of_tendsto (sotApprox G k (2 * ‖k‖) hG3 hG2) (Eventually.of_forall ?_)
  intro s
  exact ⟨M (G s), StarSubalgebra.mem_map.mpr ⟨G s, hG1 s, rfl⟩, rfl⟩

def Li_comm (f g : Li X) : f * g = g * f := by
  ext x; simp only [lp.infty_coeFn_mul, Pi.mul_apply]; ring

def realOf {f : Li X} (h : IsSelfAdjoint (M f)) (x : X) : (f x : ℂ) = (((f x).re : ℝ) : ℂ) := by
  have h1 : M (star f) = M f := by rw [map_star]; exact h
  have h2 := congrArg (fun g : Li X => (g x : ℂ)) (M_injective h1)
  simp only [lp.star_apply] at h2
  exact (Complex.conj_eq_iff_re.mp h2).symm

end Clauses


section Clauses2
variable [TopologicalSpace X] [CompactSpace X] [T2Space X] [ExtremallyDisconnected X] [Nonempty X]

def awClause (S : Set ((A0 : StarSubalgebra ℂ (Li X)).map M)) :
    ∃ p : ((A0 : StarSubalgebra ℂ (Li X)).map M), IsStarProjection p ∧
      ∀ a : ((A0 : StarSubalgebra ℂ (Li X)).map M), (∀ b ∈ S, b * a = 0) ↔ p * a = a := by
  set S' : Set (Li X) := {f | f ∈ Cset ∧ ∃ b ∈ S, (b : H2 X →L[ℂ] H2 X) = M f} with hS'
  obtain ⟨p0, hp0C, hp01, hp⟩ := awStar S' (fun f hf => hf.1)
  refine ⟨⟨M p0, StarSubalgebra.mem_map.mpr ⟨p0, hp0C, rfl⟩⟩, ⟨?_, ?_⟩, ?_⟩
  · apply Subtype.ext
    show M p0 * M p0 = M p0
    rw [← map_mul]; congr 1; ext x
    simp only [lp.infty_coeFn_mul, Pi.mul_apply]
    rcases hp01 x with h | h <;> rw [h] <;> norm_num
  · apply Subtype.ext
    show star (M p0) = M p0
    rw [← map_star]; congr 1; ext x
    simp only [lp.star_apply]
    rcases hp01 x with h | h <;> rw [h] <;> simp
  · intro a
    obtain ⟨fa, hfa, hfae⟩ := memA a.2
    have key1 : (∀ b ∈ S, b * a = 0) ↔ ∀ fb ∈ S', fb * fa = 0 := by
      constructor
      · rintro h fb ⟨_, b, hb, hbe⟩
        have := congrArg Subtype.val (h b hb)
        change (b : H2 X →L[ℂ] H2 X) * a = 0 at this
        rw [hbe, ← hfae, ← map_mul, ← map_zero (M : Li X →⋆ₐ[ℂ] _)] at this
        exact M_injective this
      · intro h b hb
        obtain ⟨fb, hfb, hfbe⟩ := memA b.2
        have := h fb ⟨hfb, b, hb, hfbe.symm⟩
        apply Subtype.ext
        change (b : H2 X →L[ℂ] H2 X) * a = 0
        rw [← hfbe, ← hfae, ← map_mul, this, map_zero]
    have key2 : (⟨M p0, StarSubalgebra.mem_map.mpr ⟨p0, hp0C, rfl⟩⟩ :
        ((A0 : StarSubalgebra ℂ (Li X)).map M)) * a = a ↔ p0 * fa = fa := by
      constructor
      · intro h
        have := congrArg Subtype.val h
        change M p0 * (a : H2 X →L[ℂ] H2 X) = a at this
        rw [← hfae, ← map_mul] at this
        exact M_injective this
      · intro h
        apply Subtype.ext
        change M p0 * (a : H2 X →L[ℂ] H2 X) = a
        rw [← hfae, ← map_mul, h]
    rw [key1, key2]
    exact hp fa hfa

def mcClause : ∀ S : Set (H2 X →L[ℂ] H2 X), S.Nonempty →
    S ⊆ (((A0 : StarSubalgebra ℂ (Li X)).map M : StarSubalgebra ℂ (H2 X →L[ℂ] H2 X)) :
      Set (H2 X →L[ℂ] H2 X)) →
    (∀ a ∈ S, IsSelfAdjoint a) → DirectedOn (· ≤ ·) S →
    (∃ z ∈ ((A0 : StarSubalgebra ℂ (Li X)).map M), IsSelfAdjoint z ∧ ∀ a ∈ S, a ≤ z) →
    ∃ y ∈ ((A0 : StarSubalgebra ℂ (Li X)).map M), IsSelfAdjoint y ∧ (∀ a ∈ S, a ≤ y) ∧
      ∀ z ∈ ((A0 : StarSubalgebra ℂ (Li X)).map M), IsSelfAdjoint z → (∀ a ∈ S, a ≤ z) → y ≤ z := by
  intro S hne hSA hsa _ ⟨z, hzA, hzsa, hz⟩
  obtain ⟨fz, hfzC, rfl⟩ := memA hzA
  set SR : Set (X → ℝ) := {r | ∃ f ∈ (Cset : Set (Li X)), M f ∈ S ∧ r = fun x => (f x).re}
    with hSR
  have hSRc : ∀ r ∈ SR, Continuous r := by
    rintro r ⟨f, hf, -, rfl⟩
    exact Complex.continuous_re.comp (show Continuous (fun x => (f x : ℂ)) from hf)
  have hSRb : ∀ r ∈ SR, ∀ x, r x ≤ ‖fz‖ := by
    rintro r ⟨f, hf, hfS, rfl⟩ x
    have h1 := (Complex.le_def.mp ((M_le_iff f fz).mp (hz _ hfS) x)).1
    have h2 := Complex.re_le_norm (fz x)
    have h3 := normApplyLe fz x
    show (f x).re ≤ ‖fz‖
    linarith
  have hSRne : SR.Nonempty := by
    obtain ⟨a, ha⟩ := hne
    obtain ⟨f, hf, rfl⟩ := memA (hSA ha)
    exact ⟨_, f, hf, ha, rfl⟩
  obtain ⟨g, hgc, hgub, hgl⟩ := edLub SR hSRc ‖fz‖ hSRb hSRne
  obtain ⟨C, hC⟩ := IsCompact.exists_bound_of_continuousOn isCompact_univ hgc.continuousOn
  have hCb : ∀ x, ‖((g x : ℝ) : ℂ)‖ ≤ C := fun x => by
    rw [Complex.norm_real]; exact hC x (mem_univ x)
  set w : Li X := mkLi (fun x => ((g x : ℝ) : ℂ)) C hCb with hw
  have hwC : w ∈ Cset := Complex.continuous_ofReal.comp hgc
  have hwsa : IsSelfAdjoint (M w) := by
    show star (M w) = M w
    rw [← map_star]; congr 1; ext x
    simp only [lp.star_apply]
    show (starRingEnd ℂ) ((g x : ℝ) : ℂ) = ((g x : ℝ) : ℂ)
    exact Complex.conj_ofReal _
  refine ⟨M w, StarSubalgebra.mem_map.mpr ⟨w, hwC, rfl⟩, hwsa, ?_, ?_⟩
  · intro a ha
    obtain ⟨f, hf, rfl⟩ := memA (hSA ha)
    rw [M_le_iff]; intro x
    rw [realOf (hsa _ ha) x]
    show (((f x).re : ℝ) : ℂ) ≤ ((g x : ℝ) : ℂ)
    exact_mod_cast hgub _ ⟨f, hf, ha, rfl⟩ x
  · intro z' hz'A hz'sa hz'
    obtain ⟨fz', hfz', rfl⟩ := memA hz'A
    rw [M_le_iff]; intro x
    rw [realOf hz'sa x]
    show ((g x : ℝ) : ℂ) ≤ (((fz' x).re : ℝ) : ℂ)
    have := hgl (fun x => (fz' x).re)
      (Complex.continuous_re.comp (show Continuous (fun x => (fz' x : ℂ)) from hfz'))
      (by
        rintro r ⟨f, hf, hfS, rfl⟩ y
        exact (Complex.le_def.mp ((M_le_iff f fz').mp (hz' _ hfS) y)).1) x
    exact_mod_cast this

end Clauses2


section Final
open OMA.S_mo_104373

def neg_one_C {X : Type} [TopologicalSpace X] : (-1 : Li X) ∈ Cset := by
  have := C_alg (X := X) (-1)
  rwa [map_neg, map_one] at this


section PsiSec
variable {X : Type} [TopologicalSpace X] [CompactSpace X] [T2Space X] [Nonempty X]

noncomputable def Bm : Submodule ℂ (H2 X →L[ℂ] H2 X) :=
  (((B0 : StarSubalgebra ℂ (Li X)).map M).toSubalgebra).toSubmodule

noncomputable def toB : (Bm : Submodule ℂ (H2 X →L[ℂ] H2 X)) →ₗ[ℂ]
    ((B0 : StarSubalgebra ℂ (Li X)).map M) where
  toFun b := ⟨b.1, b.2⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

noncomputable def f0 (hInf : ∀ V : Set X, IsOpen V → V.Nonempty → V.Infinite) :
    (H2 X →L[ℂ] H2 X) →ₗ.[ℂ] ((A0 : StarSubalgebra ℂ (Li X)).map M) where
  domain := Bm
  toFun := (phiH hInf).toAlgHom.toLinearMap ∘ₗ toB

def f0_apply (hInf : ∀ V : Set X, IsOpen V → V.Nonempty → V.Infinite)
    (y : (f0 hInf).domain) : f0 hInf y = phiH hInf ⟨y.1, y.2⟩ := rfl

def psiClause (hInf : ∀ V : Set X, IsOpen V → V.Nonempty → V.Infinite) (E : Set X)
    (hxB : M (gE E) ∉ ((B0 : StarSubalgebra ℂ (Li X)).map M)) :
    let U := Submodule.span ℂ ((((B0 : StarSubalgebra ℂ (Li X)).map M :
      StarSubalgebra ℂ (H2 X →L[ℂ] H2 X)) : Set (H2 X →L[ℂ] H2 X)) ∪ {M (gE E)})
    ∃ (ψ : U →ₗ[ℂ] ((A0 : StarSubalgebra ℂ (Li X)).map M)) (v : U),
      (∀ (b : ((B0 : StarSubalgebra ℂ (Li X)).map M)) (h : (b : H2 X →L[ℂ] H2 X) ∈ U),
        ψ ⟨b, h⟩ = phiH hInf b) ∧
      (∀ h : M (gE E) ∈ U, ψ ⟨M (gE E), h⟩ = 0) ∧
      (v : H2 X →L[ℂ] H2 X).IsPositive ∧ ¬ (ψ v : H2 X →L[ℂ] H2 X).IsPositive := by
  intro U
  have hxd : M (gE E) ∉ (f0 hInf).domain := hxB
  have hU : U ≤ ((f0 hInf).supSpanSingleton (M (gE E)) 0 hxd).domain := by
    refine Submodule.span_le.mpr ?_
    rintro y (hy | hy)
    · exact Submodule.mem_sup_left hy
    · rw [mem_singleton_iff.mp hy]
      exact Submodule.mem_sup_right (Submodule.mem_span_singleton_self _)
  have hm1 : (-1 : H2 X →L[ℂ] H2 X) ∈ (f0 hInf).domain := by
    show (-1 : H2 X →L[ℂ] H2 X) ∈ ((B0 : StarSubalgebra ℂ (Li X)).map M)
    exact neg_mem (one_mem _)
  have hvU : M (gE E) - 1 ∈ U := Submodule.sub_mem _ (Submodule.subset_span (Or.inr rfl))
    (Submodule.subset_span (Or.inl (one_mem _)))
  refine ⟨((f0 hInf).supSpanSingleton (M (gE E)) 0 hxd).toFun.comp (Submodule.inclusion hU),
    ⟨M (gE E) - 1, hvU⟩, ?_, ?_, ?_, ?_⟩
  · intro b h
    exact LinearPMap.supSpanSingleton_apply_of_mem (f0 hInf) 0 hxd ⟨b, hU h⟩ b.2
  · intro h
    exact LinearPMap.supSpanSingleton_apply_self (f0 hInf)
      (0 : ((A0 : StarSubalgebra ℂ (Li X)).map M)) hxd
  · have h0 : 0 ≤ M (gE E - 1) := by
      rw [M_nonneg_iff]
      intro x
      rw [lp.coeFn_sub, Pi.sub_apply, lp.infty_coeFn_one, Pi.one_apply]
      show (0 : ℂ) ≤ gfun E x - 1
      unfold gfun; split_ifs <;> norm_num
    rw [map_sub, map_one] at h0
    have := (ContinuousLinearMap.le_def _ _).mp h0
    rwa [sub_zero] at this
  · have e1 : (((f0 hInf).supSpanSingleton (M (gE E)) 0 hxd).toFun.comp
        (Submodule.inclusion hU)) ⟨M (gE E) - 1, hvU⟩ =
        (f0 hInf).supSpanSingleton (M (gE E)) 0 hxd ⟨-1 + (1 : ℂ) • M (gE E),
          Submodule.mem_sup.2 ⟨-1, hm1, _, Submodule.mem_span_singleton.2 ⟨1, rfl⟩, rfl⟩⟩ := by
      show (f0 hInf).supSpanSingleton (M (gE E)) 0 hxd _ = _
      congr 1
      apply Subtype.ext
      show M (gE E) - 1 = -1 + (1 : ℂ) • M (gE E)
      rw [one_smul]; abel
    rw [e1, LinearPMap.supSpanSingleton_apply_mk (f0 hInf) _ _ hxd _ hm1, smul_zero, add_zero, f0_apply]
    intro hpos
    have hv : ((phiH hInf ⟨-1, hm1⟩ : ((A0 : StarSubalgebra ℂ (Li X)).map M)) :
        H2 X →L[ℂ] H2 X) = M (-1) := by
      show Psi (-1 : H2 X →L[ℂ] H2 X) = M (-1)
      rw [show (-1 : H2 X →L[ℂ] H2 X) = M (-1) by rw [map_neg, map_one]]
      exact Psi_lin hInf ⟨_, Dec_self neg_one_C⟩ _ (Dec_self neg_one_C)
    rw [hv] at hpos
    have h0 : 0 ≤ M (-1 : Li X) := by
      rw [ContinuousLinearMap.le_def, sub_zero]; exact hpos
    obtain ⟨x0⟩ := ‹Nonempty X›
    have := (M_nonneg_iff _).mp h0 x0
    rw [lp.coeFn_neg, Pi.neg_apply, lp.infty_coeFn_one, Pi.one_apply] at this
    norm_num at this

end PsiSec

def mainGen (X : Type) [TopologicalSpace X] [CompactSpace X] [T2Space X]
    [ExtremallyDisconnected X] (E : Set X) (hne : Nonempty X)
    (hE : ∀ V : Set X, IsOpen V → V.Nonempty → (V ∩ E).Infinite ∧ (V \ E).Infinite) :

    ∃ (H : Type) (_ : NormedAddCommGroup H) (_ : InnerProductSpace ℂ H)
      (_ : CompleteSpace H) (K : Type) (A B : StarSubalgebra ℂ (Op H))
      (hAB : A ≤ B) (φ : B →⋆ₐ[ℂ] A) (u : Finset K → B) (x : Op H),
      IsClosed (A : Set (Op H)) ∧ IsClosed (B : Set (Op H)) ∧
      (∀ b ∈ B, sot b ∈ closure (sot '' (A : Set (Op H)))) ∧
      (∀ a : A, φ (StarSubalgebra.inclusion hAB a) = a) ∧
      (∀ a b : A, Commute a b) ∧
      (∀ S : Set A, ∃ p : A, IsStarProjection p ∧
        ∀ a : A, (∀ b ∈ S, b * a = 0) ↔ p * a = a) ∧
      (∀ S : Set (Op H), S.Nonempty → S ⊆ (A : Set (Op H)) →
        (∀ a ∈ S, IsSelfAdjoint a) → DirectedOn (· ≤ ·) S →
        (∃ z ∈ A, IsSelfAdjoint z ∧ ∀ a ∈ S, a ≤ z) →
        ∃ y ∈ A, IsSelfAdjoint y ∧ (∀ a ∈ S, a ≤ y) ∧
          ∀ z ∈ A, IsSelfAdjoint z → (∀ a ∈ S, a ≤ z) → y ≤ z) ∧
      Monotone (fun s => (u s : Op H)) ∧
      (∀ s, IsSelfAdjoint (u s : Op H)) ∧
      (∀ s t, Commute (u s : Op H) (u t : Op H)) ∧
      (∀ s, ‖(u s : Op H)‖ ≤ 2) ∧
      Tendsto (fun s => sot (u s : Op H)) atTop (𝓝 (sot x)) ∧
      sot x ∈ closure (sot '' (A : Set (Op H))) ∧ x ∉ B ∧
      (∀ s, φ (u s) = 0) ∧
      ((∀ s, (φ (u s) : Op H) ≤ 0) ∧
        ∀ a : A, IsSelfAdjoint (a : Op H) →
          (∀ s, (φ (u s) : Op H) ≤ a) → (0 : Op H) ≤ a) ∧
      Tendsto (fun s => sot (φ (u s) : Op H)) atTop (𝓝 (sot 0)) ∧
      (let U := Submodule.span ℂ ((B : Set (Op H)) ∪ {x})
       ∃ (ψ : U →ₗ[ℂ] A) (v : U),
         (∀ (b : B) (h : (b : Op H) ∈ U), ψ ⟨b, h⟩ = φ b) ∧
         (∀ h : x ∈ U, ψ ⟨x, h⟩ = 0) ∧
         (v : Op H).IsPositive ∧ ¬ (ψ v : Op H).IsPositive) := by
  have hInf : ∀ V : Set X, IsOpen V → V.Nonempty → V.Infinite :=
    fun V hV hn => (hE V hV hn).1.mono inter_subset_left
  have phiu : ∀ s : Finset X, phiH hInf (⟨M (us E s), StarSubalgebra.mem_map.mpr
      ⟨us E s, ⟨0, us_dec E s⟩, rfl⟩⟩ : ((B0 : StarSubalgebra ℂ (Li X)).map M)) = 0 := by
    intro s
    apply Subtype.ext
    show Psi (M (us E s)) = 0
    rw [Psi_lin hInf ⟨0, us_dec E s⟩ 0 (us_dec E s), map_zero]
  have hxB : M (gE E) ∉ ((B0 : StarSubalgebra ℂ (Li X)).map M) := by
    intro h
    obtain ⟨k, hk, hkx⟩ := memB h
    have := M_injective hkx
    subst this
    exact notB E hE hk
  have usle : ∀ s, ‖us E s‖ ≤ 2 := fun s =>
    lp.norm_le_of_forall_le (by norm_num) (fun x => ufun_le E s x)
  refine ⟨H2 X, inferInstance, inferInstance, inferInstance, X,
    (A0 : StarSubalgebra ℂ (Li X)).map M, (B0 : StarSubalgebra ℂ (Li X)).map M,
    StarSubalgebra.map_mono A0_le_B0, phiH hInf,
    fun s => ⟨M (us E s), StarSubalgebra.mem_map.mpr ⟨us E s, ⟨0, us_dec E s⟩, rfl⟩⟩,
    M (gE E), closedA, closedB hInf, ?_, ?_, ?_, awClause, mcClause, ?_, ?_, ?_, ?_, ?_,
    inClos _, hxB, phiu, ?_, ?_, ?_⟩
  · intro b hb
    obtain ⟨k, hk, rfl⟩ := memB hb
    exact inClos k
  · intro a
    apply Subtype.ext
    show Psi (a : H2 X →L[ℂ] H2 X) = a
    obtain ⟨f, hf, e⟩ := memA a.2
    rw [← e]
    exact Psi_lin hInf ⟨f, Dec_self hf⟩ f (Dec_self hf)
  · intro a b
    apply Subtype.ext
    show (a : H2 X →L[ℂ] H2 X) * b = b * a
    obtain ⟨f, hf, ea⟩ := memA a.2
    obtain ⟨g, hg, eb⟩ := memA b.2
    rw [← ea, ← eb, ← map_mul, ← map_mul, Li_comm]
  · intro s t hst
    show M (us E s) ≤ M (us E t)
    rw [M_le_iff]
    intro x
    show ufun E s x ≤ ufun E t x
    unfold ufun
    by_cases h1 : x ∈ s
    · rw [if_pos h1, if_pos (hst h1)]
    · rw [if_neg h1]
      split_ifs
      · unfold gfun; split_ifs <;> norm_num
      · exact le_rfl
  · intro s
    show star (M (us E s)) = M (us E s)
    rw [← map_star]; congr 1; ext x
    simp only [lp.star_apply]
    show (starRingEnd ℂ) (ufun E s x) = ufun E s x
    unfold ufun gfun
    split_ifs <;> simp [Complex.ext_iff]
  · intro s t
    show Commute (M (us E s)) (M (us E t))
    rw [Commute, SemiconjBy, ← map_mul, ← map_mul, Li_comm]
  · intro s
    exact (mulOp_norm_le _).trans (usle s)
  · exact sotApprox (us E) (gE E) 2 usle (fun s x hx => by
      show ufun E s x = gfun E x
      unfold ufun; rw [if_pos hx])
  · refine ⟨fun s => ?_, fun a _ h => ?_⟩
    · rw [phiu s]; exact le_rfl
    · have := h ∅
      rw [phiu ∅] at this
      exact this
  · have : (fun s : Finset X => sot ((phiH hInf (⟨M (us E s), StarSubalgebra.mem_map.mpr
        ⟨us E s, ⟨0, us_dec E s⟩, rfl⟩⟩ : ((B0 : StarSubalgebra ℂ (Li X)).map M)) :
        H2 X →L[ℂ] H2 X))) = fun _ => sot 0 := by
      funext s; rw [phiu s]; rfl
    rw [this]
    exact tendsto_const_nhds
  · exact psiClause hInf E hxB

end Final

end OMA.Aux104373

theorem OMA.solution : type_of% @OMA.S_mo_104373.main := by
  obtain ⟨X, t, c, t2, ed, E, hne, hE⟩ := OMA.Aux104373.existsSpace
  exact OMA.Aux104373.mainGen X E hne hE
