import OMAStatements.S_mo_365240
import Mathlib.Topology.UrysohnsLemma
import Mathlib.Topology.ContinuousMap.CompactlySupported
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.RingTheory.TwoSidedIdeal.BigOperators
import Mathlib.RingTheory.TwoSidedIdeal.Lattice

-- Credit: @bigdegenenergy.
open ZeroAtInfty Filter Topology
open OMA.S_mo_365240 (IsLeftIdeal IsModularMaximalLeftIdeal IsPrimitiveIdeal IsModularIdeal)

namespace OMA.R_mo_365240_R1

/-- On a finite Hausdorff base with scalar coefficients, recover an ideal from its
closed evaluation images. The proof splits each section into coordinate spikes. -/
def H1 : Prop :=
  ∀ (X : Type) [TopologicalSpace X] [LocallyCompactSpace X] [T2Space X]
    [Finite X] (A : Type) [NonUnitalCStarAlgebra A],
    Nonempty (A ≃+* ℂ) →
    ∀ I : TwoSidedIdeal C₀(X, A), IsClosed (I : Set C₀(X, A)) →
      ∃ Q : X → TwoSidedIdeal A,
        (∀ x, (Q x : Set A) = closure ((fun f : C₀(X, A) => f x) '' (I : Set C₀(X, A)))) ∧
        ∀ f : C₀(X, A), f ∈ I ↔ ∀ x, f x ∈ Q x

/-- The closed evaluation images recover closed ideals on infinite bases in the
scalar-coefficient case. -/
def H2 : Prop :=
  ∀ (X : Type) [TopologicalSpace X] [LocallyCompactSpace X] [T2Space X]
    [Infinite X] (A : Type) [NonUnitalCStarAlgebra A],
    Nonempty (A ≃+* ℂ) →
    ∀ I : TwoSidedIdeal C₀(X, A), IsClosed (I : Set C₀(X, A)) →
      ∃ Q : X → TwoSidedIdeal A,
        (∀ x, (Q x : Set A) = closure ((fun f : C₀(X, A) => f x) '' (I : Set C₀(X, A)))) ∧
        ∀ f : C₀(X, A), f ∈ I ↔ ∀ x, f x ∈ Q x

/-- The corresponding closed-ideal reconstruction for nonscalar coefficients,
with no finiteness restriction on the base. -/
def H3 : Prop :=
  ∀ (X : Type) [TopologicalSpace X] [LocallyCompactSpace X] [T2Space X]
    (A : Type) [NonUnitalCStarAlgebra A],
    ¬ Nonempty (A ≃+* ℂ) →
    ∀ I : TwoSidedIdeal C₀(X, A), IsClosed (I : Set C₀(X, A)) →
      ∃ Q : X → TwoSidedIdeal A,
        (∀ x, (Q x : Set A) = closure ((fun f : C₀(X, A) => f x) '' (I : Set C₀(X, A)))) ∧
        ∀ f : C₀(X, A), f ∈ I ↔ ∀ x, f x ∈ Q x

section

open ZeroAtInftyContinuousMap

private theorem finite_scalar_reconstruction : H1 := by
  classical
  intro X _ _ _ _ A _ ⟨e⟩ I hI
  letI : Fintype X := Fintype.ofFinite X
  letI : DiscreteTopology X := discreteTopology_iff_forall_isClosed.mpr (fun s => s.toFinite.isClosed)
  let d (x : X) (a : A) : C₀(X, A) := ContinuousMap.liftZeroAtInfty
    ⟨fun y => if y = x then a else 0, continuous_of_discreteTopology⟩
  have hd (x y : X) (a : A) : d x a y = if y = x then a else 0 := rfl
  have hu (a : A) : e.symm 1 * a = a := by
    apply e.injective
    simp
  have hdI (x : X) (f : C₀(X, A)) (hf : f ∈ I) : d x (f x) ∈ I := by
    have he : d x (f x) = d x (e.symm 1) * f := by
      ext y
      rw [ZeroAtInftyContinuousMap.mul_apply, hd, hd]
      split_ifs with h
      · subst y; exact (hu _).symm
      · simp
    exact he ▸ I.mul_mem_left _ _ hf
  let Q (x : X) : TwoSidedIdeal A := TwoSidedIdeal.mk' {a | d x a ∈ I}
    (by
      change d x 0 ∈ I
      have he : d x 0 = 0 := by ext y; simp [hd]
      rw [he]; exact I.zero_mem)
    (by
      intro a b ha hb
      change d x a ∈ I at ha
      change d x b ∈ I at hb
      change d x (a + b) ∈ I
      convert I.add_mem ha hb using 1
      ext y; by_cases h : y = x <;> simp [hd, h])
    (by
      intro a ha
      change d x a ∈ I at ha
      change d x (-a) ∈ I
      convert I.neg_mem ha using 1
      ext y; by_cases h : y = x <;> simp [hd, h])
    (by
      intro a b hb
      change d x b ∈ I at hb
      change d x (a * b) ∈ I
      convert I.mul_mem_left (d x a) _ hb using 1
      ext y; by_cases h : y = x <;> simp [hd, h])
    (by
      intro a b ha
      change d x a ∈ I at ha
      change d x (a * b) ∈ I
      convert I.mul_mem_right (d x a) (d x b) ha using 1
      ext y; by_cases h : y = x <;> simp [hd, h])
  have hQ (x : X) (a : A) : a ∈ Q x ↔ d x a ∈ I := TwoSidedIdeal.mem_mk' ..
  refine ⟨Q, ?_, ?_⟩
  · intro x
    have himage : (fun f : C₀(X, A) => f x) '' (I : Set C₀(X, A)) = (Q x : Set A) := by
      ext a
      constructor
      · rintro ⟨f, hf, rfl⟩
        exact (hQ x _).mpr (hdI x f hf)
      · intro ha
        exact ⟨d x a, (hQ x a).mp ha, by simp [hd]⟩
    have hc : IsClosed (Q x : Set A) := by
      have hcD : Continuous (d x) := by
        apply LipschitzWith.continuous (K := 1)
        refine LipschitzWith.of_dist_le_mul fun a b => ?_
        simp only [NNReal.coe_one, one_mul, dist_eq_norm]
        rw [← norm_toBCF_eq_norm]
        apply (BoundedContinuousFunction.norm_le (norm_nonneg (a - b))).mpr
        intro y
        change ‖d x a y - d x b y‖ ≤ ‖a - b‖
        by_cases h : y = x <;> simp [hd, h]
      convert hI.preimage hcD using 1
      ext a; exact hQ x a
    rw [himage, hc.closure_eq]
  · intro f
    refine ⟨fun hf x => (hQ x _).mpr (hdI x f hf), ?_⟩
    intro hf
    have he : (∑ x, d x (f x)) = f := by
      ext y
      let ev : C₀(X, A) →+ A := ⟨⟨fun g => g y, rfl⟩, fun _ _ => rfl⟩
      change ev (∑ x, d x (f x)) = f y
      rw [map_sum]
      change (∑ x, d x (f x) y) = f y
      simp [hd, eq_comm]
    rw [← he]
    exact sum_mem fun x _ => (hQ x _).mp (hf x)

private theorem section_bump {X A : Type} [TopologicalSpace X] [LocallyCompactSpace X]
    [T2Space X] [NonUnitalCStarAlgebra A] {U : Set X} (hU : IsOpen U)
    {x : X} (hx : x ∈ U) (a : A) :
    ∃ f : C₀(X, A), f x = a ∧ ∀ y ∉ U, f y = 0 := by
  obtain ⟨g, hg1, hg0, hgc, _⟩ := exists_continuous_one_zero_of_isCompact
    (isCompact_singleton (x := x)) hU.isClosed_compl (by simpa using hx)
  have hcs : HasCompactSupport (fun y => g y • a) :=
    hgc.mono fun y hy hz => hy (by simp [hz])
  let f : C₀(X, A) := ⟨⟨fun y => g y • a, g.continuous.smul continuous_const⟩,
    hcs.is_zero_at_infty⟩
  refine ⟨f, ?_, ?_⟩
  · change g x • a = a
    have h : g x = (1 : ℝ) := hg1 (Set.mem_singleton x)
    rw [h, one_smul]
  · intro y hy
    change g y • a = 0
    have h : g y = (0 : ℝ) := hg0 hy
    rw [h, zero_smul]

private theorem eval_surj {X A : Type} [TopologicalSpace X] [LocallyCompactSpace X]
    [T2Space X] [NonUnitalCStarAlgebra A] (x : X) :
    Function.Surjective (fun f : C₀(X, A) => f x) := by
  intro a
  obtain ⟨f, hf, _⟩ := section_bump isOpen_univ (Set.mem_univ x) a
  exact ⟨f, hf⟩

private theorem left_sub {R : Type} [NonUnitalRing R] {L : Set R} (hL : IsLeftIdeal L)
    {a b : R} (ha : a ∈ L) (hb : b ∈ L) : a - b ∈ L := by
  rw [sub_eq_add_neg]
  exact hL.2.1 _ _ ha (hL.2.2.1 _ hb)

private theorem left_add {R : Type} [NonUnitalRing R] {L : Set R} (hL : IsLeftIdeal L)
    {a b : R} (ha : a - b ∈ L) (hb : b ∈ L) : a ∈ L := by
  simpa using hL.2.1 _ _ ha hb

private theorem left_preimage {R S : Type} [NonUnitalRing R] [NonUnitalRing S]
    (e : R →ₙ+* S) {M : Set S} (hM : IsLeftIdeal M) : IsLeftIdeal (e ⁻¹' M) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · change e 0 ∈ M; simpa using hM.1
  · intro a b ha hb
    change e (a + b) ∈ M
    rw [map_add]; exact hM.2.1 _ _ ha hb
  · intro a ha
    change e (-a) ∈ M
    rw [map_neg]; exact hM.2.2.1 _ ha
  · intro r a ha
    change e (r * a) ∈ M
    rw [map_mul]; exact hM.2.2.2 _ _ ha

private theorem left_image {R S : Type} [NonUnitalRing R] [NonUnitalRing S]
    (e : R →ₙ+* S) (he : Function.Surjective e) {L : Set R} (hL : IsLeftIdeal L) :
    IsLeftIdeal (e '' L) := by
  refine ⟨⟨0, hL.1, map_zero e⟩, ?_, ?_, ?_⟩
  · rintro _ _ ⟨a, ha, rfl⟩ ⟨b, hb, rfl⟩
    exact ⟨a + b, hL.2.1 _ _ ha hb, map_add e _ _⟩
  · rintro _ ⟨a, ha, rfl⟩
    exact ⟨-a, hL.2.2.1 _ ha, map_neg e _⟩
  · rintro s _ ⟨a, ha, rfl⟩
    obtain ⟨r, rfl⟩ := he s
    exact ⟨r * a, hL.2.2.2 _ _ ha, map_mul e _ _⟩

private theorem left_saturated {R S : Type} [NonUnitalRing R] [NonUnitalRing S]
    (e : R →ₙ+* S) {L : Set R} (hL : IsLeftIdeal L)
    (hk : ∀ a, e a = 0 → a ∈ L) : e ⁻¹' (e '' L) = L := by
  ext a
  constructor
  · rintro ⟨b, hb, hab⟩
    apply left_add hL ?_ hb
    apply hk
    rw [map_sub, hab, sub_self]
  · intro ha
    exact ⟨a, ha, rfl⟩

private theorem modular_left_preimage_iff {R S : Type} [NonUnitalRing R] [NonUnitalRing S]
    (e : R →ₙ+* S) (he : Function.Surjective e) (M : Set S) :
    IsModularMaximalLeftIdeal (e ⁻¹' M) ↔ IsModularMaximalLeftIdeal M := by
  have hs (N : Set S) : e '' (e ⁻¹' N) = N := Set.image_preimage_eq N he
  constructor
  · rintro ⟨hL, hne, ⟨u, hu⟩, hmax⟩
    refine ⟨hs M ▸ left_image e he hL, fun h => hne (by simp [h]), ⟨e u, ?_⟩, ?_⟩
    · intro s
      obtain ⟨a, rfl⟩ := he s
      have hm : e (a - a * u) ∈ M := hu a
      simpa only [map_sub, map_mul] using hm
    · intro N hN hMN
      rcases hmax (e ⁻¹' N) (left_preimage e hN) (Set.preimage_mono hMN) with h | h
      · left
        simpa only [hs] using congrArg (fun T : Set R => e '' T) h
      · right
        simpa only [hs, Set.image_univ_of_surjective he] using
          congrArg (fun T : Set R => e '' T) h
  · rintro ⟨hM, hne, ⟨v, hv⟩, hmax⟩
    obtain ⟨u, rfl⟩ := he v
    refine ⟨left_preimage e hM, ?_, ⟨u, ?_⟩, ?_⟩
    · intro h
      apply hne
      simpa only [hs, Set.image_univ_of_surjective he] using
        congrArg (fun T : Set R => e '' T) h
    · intro a
      change e (a - a * u) ∈ M
      simpa only [map_sub, map_mul] using hv (e a)
    · intro L hL hML
      have hsat := left_saturated e hL (fun a ha => hML (show e a ∈ M by rw [ha]; exact hM.1))
      rcases hmax (e '' L) (left_image e he hL) (by rw [← hs M]; exact Set.image_mono hML) with h | h
      · left; rw [← hsat, h]
      · right; rw [← hsat, h, Set.preimage_univ]

private theorem primitive_proper {R : Type} [NonUnitalRing R] {P : TwoSidedIdeal R}
    (hp : IsPrimitiveIdeal P) : P ≠ ⊤ := by
  rintro rfl
  obtain ⟨L, ⟨hL, hne, ⟨u, hu⟩, _⟩, hP⟩ := hp
  apply hne
  apply Set.eq_univ_of_forall
  intro a
  exact left_add hL (hu a) ((hP a).mp (TwoSidedIdeal.mem_top R) u)

-- A primitive ideal cannot miss both members of a pair with zero sandwich products.
private theorem primitive_sandwich {R : Type} [NonUnitalRing R] {P : TwoSidedIdeal R}
    (hp : IsPrimitiveIdeal P) {a b : R} (ha : a ∉ P) (hz : ∀ r : R, a * r * b = 0) : b ∈ P := by
  obtain ⟨L, ⟨hL, _, ⟨u, hu⟩, hmax⟩, hP⟩ := hp
  let N : Set R := {z | ∀ r : R, a * r * z ∈ L}
  have hN : IsLeftIdeal N := by
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro r; simpa only [mul_zero] using hL.1
    · intro x y hx hy r
      simpa only [mul_add] using hL.2.1 _ _ (hx r) (hy r)
    · intro x hx r
      simpa only [mul_neg] using hL.2.2.1 _ (hx r)
    · intro s x hx r
      simpa only [mul_assoc] using hx (r * s)
  have hLN : L ⊆ N := fun x hx r => hL.2.2.2 (a * r) x hx
  have hNL : N = L := by
    rcases hmax N hN hLN with h | h
    · exact h
    · exfalso
      apply ha
      apply (hP a).mpr
      intro r
      have hn : u ∈ N := h.symm ▸ Set.mem_univ u
      exact left_add hL (hu (a * r)) (hn r)
  apply (hP b).mpr
  intro t
  rw [← hNL]
  intro r
  rw [← mul_assoc, hz, zero_mul]
  exact hL.1

private theorem primitive_transfer {R S : Type} [NonUnitalRing R] [NonUnitalRing S]
    (e : R →ₙ+* S) (he : Function.Surjective e) {P : TwoSidedIdeal R} {Q : TwoSidedIdeal S}
    (hPQ : ∀ a, a ∈ P ↔ e a ∈ Q) : IsPrimitiveIdeal P ↔ IsPrimitiveIdeal Q := by
  have hcore (M : Set S) (a : R) :
      (∀ r : R, a * r ∈ e ⁻¹' M) ↔ ∀ s : S, e a * s ∈ M := by
    constructor
    · intro h s
      obtain ⟨r, rfl⟩ := he s
      rw [← map_mul]; exact h r
    · intro h r
      change e (a * r) ∈ M
      rw [map_mul]; exact h (e r)
  constructor
  · rintro ⟨L, hL, hP⟩
    obtain ⟨u, hu⟩ := hL.2.2.1
    have hsat := left_saturated e hL.1 (fun a ha => by
      have haP : a ∈ P := (hPQ a).mpr (ha.symm ▸ Q.zero_mem)
      exact left_add hL.1 (hu a) ((hP a).mp haP u))
    refine ⟨e '' L, (modular_left_preimage_iff e he _).mp (hsat.symm ▸ hL), ?_⟩
    intro s
    obtain ⟨a, rfl⟩ := he s
    rw [← hPQ, hP, ← hcore, hsat]
  · rintro ⟨M, hM, hQ⟩
    exact ⟨e ⁻¹' M, (modular_left_preimage_iff e he _).mpr hM,
      fun a => (hPQ a).trans ((hQ (e a)).trans (hcore M a).symm)⟩

private theorem top_of_all {R : Type} [NonUnitalRing R] {Q : TwoSidedIdeal R}
    (h : ∀ a : R, a ∈ Q) : Q = ⊤ := by
  exact top_unique (fun a _ => h a)

-- Iterating right multiplication by a representative of norm < 1 shows that
-- each coset of the closed ideal is zero.
private theorem top_of_small_unit {A : Type} [NonUnitalCStarAlgebra A] {Q : TwoSidedIdeal A}
    (hQ : IsClosed (Q : Set A)) {u : A} (hu : ‖u‖ < 1)
    (hm : ∀ a : A, a - a * u ∈ Q) : Q = ⊤ := by
  apply top_of_all
  intro a
  let b : ℕ → A := Nat.rec a (fun _ z => z * u)
  have hb (n : ℕ) : b (n + 1) = b n * u := rfl
  have hnorm (n : ℕ) : ‖b n‖ ≤ ‖a‖ * ‖u‖ ^ n := by
    induction n with
    | zero => simp [b]
    | succ n ih =>
      rw [hb, pow_succ, ← mul_assoc]
      exact (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right ih (norm_nonneg _))
  have ht : Tendsto (fun n => ‖a‖ * ‖u‖ ^ n) atTop (𝓝 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (norm_nonneg u) hu).const_mul ‖a‖
  have hb0 : Tendsto b atTop (𝓝 0) := by
    apply tendsto_iff_norm_sub_tendsto_zero.mpr
    simpa only [sub_zero] using
      tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ht (fun n => norm_nonneg (b n)) hnorm
  have hmem (n : ℕ) : a - b n ∈ Q := by
    induction n with
    | zero => simpa [b] using Q.zero_mem
    | succ n ih =>
      rw [hb]
      simpa only [sub_add_sub_cancel] using Q.add_mem ih (hm (b n))
  have hlim : Tendsto (fun n => a - b n) atTop (𝓝 a) := by
    simpa only [sub_zero] using (tendsto_const_nhds (x := a)).sub hb0
  exact hQ.mem_of_tendsto hlim (Eventually.of_forall hmem)

variable {X A : Type} [TopologicalSpace X] [LocallyCompactSpace X] [T2Space X]
  [NonUnitalCStarAlgebra A]

private theorem evaluation_primitive_iff (x : X) {P : TwoSidedIdeal C₀(X, A)}
    {Q : TwoSidedIdeal A} (h : ∀ f : C₀(X, A), f ∈ P ↔ f x ∈ Q) :
    IsPrimitiveIdeal P ↔ IsPrimitiveIdeal Q := by
  let e : C₀(X, A) →ₙ+* A :=
    { toFun := fun f => f x
      map_zero' := rfl
      map_add' := fun _ _ => rfl
      map_mul' := fun _ _ => rfl }
  exact primitive_transfer e (eval_surj x) h

private theorem primitive_coordinate {P : TwoSidedIdeal C₀(X, A)}
    (hp : IsPrimitiveIdeal P) (Q : X → TwoSidedIdeal A)
    (hP : ∀ f : C₀(X, A), f ∈ P ↔ ∀ x, f x ∈ Q x) :
    ∃ x, ∀ f : C₀(X, A), f ∈ P ↔ f x ∈ Q x := by
  classical
  obtain ⟨x, hx⟩ : ∃ x, Q x ≠ ⊤ := by
    by_contra h
    push Not at h
    exact primitive_proper hp (top_of_all (fun f => (hP f).mpr fun y => h y ▸ TwoSidedIdeal.mem_top A))
  have hone (y : X) (hy : y ≠ x) : Q y = ⊤ := by
    by_contra hne
    obtain ⟨a, ha⟩ : ∃ a : A, a ∉ Q x := by
      by_contra h; push Not at h; exact hx (top_of_all h)
    obtain ⟨b, hb⟩ : ∃ b : A, b ∉ Q y := by
      by_contra h; push Not at h; exact hne (top_of_all h)
    obtain ⟨U, V, hU, hV, hxu, hyv, hd⟩ := t2_separation (Ne.symm hy)
    obtain ⟨f, hf, hf0⟩ := section_bump hU hxu a
    obtain ⟨g, hg, hg0⟩ := section_bump hV hyv b
    have hfP : f ∉ P := fun hm => ha (hf ▸ (hP f).mp hm x)
    have hgP : g ∉ P := fun hm => hb (hg ▸ (hP g).mp hm y)
    apply hgP (primitive_sandwich hp hfP ?_)
    intro r
    ext z
    simp only [mul_apply, ZeroAtInftyContinuousMap.zero_apply]
    by_cases hz : z ∈ U
    · rw [hg0 z (fun hzv => Set.disjoint_left.mp hd hz hzv), mul_zero]
    · rw [hf0 z hz, zero_mul, zero_mul]
  refine ⟨x, fun f => ⟨fun hf => (hP f).mp hf x, fun hf => (hP f).mpr fun y => ?_⟩⟩
  by_cases hy : y = x
  · subst y; exact hf
  · rw [hone y hy]; exact TwoSidedIdeal.mem_top A

private theorem coordinate_unique {P : TwoSidedIdeal C₀(X, A)}
    {x y : X} {Q S : TwoSidedIdeal A} (hQ : Q ≠ ⊤)
    (hx : ∀ f : C₀(X, A), f ∈ P ↔ f x ∈ Q)
    (hy : ∀ f : C₀(X, A), f ∈ P ↔ f y ∈ S) : y = x ∧ S = Q := by
  classical
  have he : y = x := by
    by_contra hne
    apply hQ
    apply top_of_all
    intro a
    obtain ⟨f, hf, h0⟩ := section_bump (isClosed_singleton (x := y)).isOpen_compl
      (show x ∈ ({y} : Set X)ᶜ from Ne.symm hne) a
    have hz : f y = 0 := h0 y (by simp)
    have hfy : f y ∈ S := hz.symm ▸ S.zero_mem
    exact hf ▸ (hx f).mp ((hy f).mpr hfy)
  subst y
  refine ⟨rfl, TwoSidedIdeal.ext_iff.mpr fun a => ?_⟩
  obtain ⟨f, rfl⟩ := eval_surj x a
  exact (hy f).symm.trans (hx f)

-- The proper fibers of a modular ideal form a closed subset of the norm
-- superlevel set of a unit representative, which is compact by vanishing at infinity.
private theorem modular_support {I : TwoSidedIdeal C₀(X, A)} (hm : IsModularIdeal I)
    (Q : X → TwoSidedIdeal A)
    (hc : ∀ x, (Q x : Set A) = closure ((fun f : C₀(X, A) => f x) '' (I : Set C₀(X, A))))
    (hI : ∀ f : C₀(X, A), f ∈ I ↔ ∀ x, f x ∈ Q x) :
    ∃ K : Set X, IsCompact K ∧
      (∀ x ∈ K, IsClosed (Q x : Set A) ∧ IsModularIdeal (Q x) ∧ Q x ≠ ⊤) ∧
      ∀ f : C₀(X, A), f ∈ I ↔ ∀ x ∈ K, f x ∈ Q x := by
  classical
  obtain ⟨u, hu⟩ := hm
  have hclosed (x : X) : IsClosed (Q x : Set A) := hc x ▸ isClosed_closure
  have hunit (x : X) (a : A) : a - a * u x ∈ Q x ∧ a - u x * a ∈ Q x := by
    obtain ⟨f, rfl⟩ := eval_surj x a
    exact ⟨(hI _).mp (hu f).1 x, (hI _).mp (hu f).2 x⟩
  let K : Set X := {x | Q x ≠ ⊤}
  have hkclosed : IsClosed K := by
    apply isOpen_compl_iff.mp
    apply isOpen_iff_mem_nhds.mpr
    intro x hx
    have htop : Q x = ⊤ := not_not.mp hx
    have hux : u x ∈ (Q x : Set A) := htop.symm ▸ TwoSidedIdeal.mem_top A
    rw [hc] at hux
    obtain ⟨_, ⟨f, hf, rfl⟩, hne⟩ := Metric.mem_closure_iff.mp hux 1 zero_lt_one
    let V : Set X := {y | dist (u y) (f y) < 1}
    have hV : IsOpen V := isOpen_lt (u.continuous.dist f.continuous) continuous_const
    apply Filter.mem_of_superset (hV.mem_nhds hne)
    intro y hy
    have hy' : ‖u y - f y‖ < 1 := by
      change dist (u y) (f y) < 1 at hy
      simpa only [dist_eq_norm] using hy
    have hfQ := (hI f).mp hf y
    change ¬ Q y ≠ ⊤
    apply not_not.mpr (top_of_small_unit (hclosed y) hy' fun a => ?_)
    rw [mul_sub, sub_sub_eq_add_sub, add_sub_right_comm]
    exact (Q y).add_mem (hunit y a).1 ((Q y).mul_mem_left _ _ hfQ)
  have hz := (zero_at_infty u) (Metric.ball_mem_nhds (0 : A) zero_lt_one :
    Metric.ball 0 1 ∈ 𝓝 (0 : A))
  obtain ⟨T, hT, hcov⟩ := mem_cocompact.mp hz
  have hKT : K ⊆ T := by
    intro x hx
    by_contra hn
    have hs : u x ∈ Metric.ball (0 : A) 1 := hcov hn
    have hs' : ‖u x‖ < 1 := by simpa only [Metric.mem_ball, dist_zero_right] using hs
    exact hx (top_of_small_unit (hclosed x) hs' (fun a => (hunit x a).1))
  refine ⟨K, hT.of_isClosed_subset hkclosed hKT,
    fun x hx => ⟨hclosed x, ⟨u x, hunit x⟩, hx⟩, fun f => ?_⟩
  refine ⟨fun hf x _ => (hI f).mp hf x, fun hf => (hI f).mpr fun x => ?_⟩
  by_cases hx : Q x = ⊤
  · rw [hx]; exact TwoSidedIdeal.mem_top A
  · exact hf x hx

end

theorem main : H1 → H2 → H3 → type_of% @OMA.S_mo_365240.main := by
  classical
  intro h1 h2 h3 X _ _ _ A _
  have reconstruct (I : TwoSidedIdeal C₀(X, A)) (hI : IsClosed (I : Set C₀(X, A))) :
      ∃ Q : X → TwoSidedIdeal A,
        (∀ x, (Q x : Set A) = closure ((fun f : C₀(X, A) => f x) '' (I : Set C₀(X, A)))) ∧
        ∀ f : C₀(X, A), f ∈ I ↔ ∀ x, f x ∈ Q x := by
    by_cases hs : Nonempty (A ≃+* ℂ)
    · rcases finite_or_infinite X with hX | hX
      · exact h1 X A hs I hI
      · exact h2 X A hs I hI
    · exact h3 X A hs I hI
  constructor
  · intro P
    constructor
    · rintro ⟨hP, hp⟩
      obtain ⟨Q, hc, hmem⟩ := reconstruct P hP
      obtain ⟨x, hx⟩ := primitive_coordinate hp Q hmem
      have hprim := (evaluation_primitive_iff x hx).mp hp
      refine ⟨x, Q x, ?_, hprim, hx, fun y S _ _ hy => ?_⟩
      · rw [hc]; exact isClosed_closure
      · exact coordinate_unique (primitive_proper hprim) hx hy
    · rintro ⟨x, Q, hc, hprim, hmem, _⟩
      refine ⟨?_, (evaluation_primitive_iff x hmem).mpr hprim⟩
      have he : Continuous (fun f : C₀(X, A) => f x) :=
        (BoundedContinuousFunction.lipschitz_eval_const (β := A) x).continuous.comp
          ZeroAtInftyContinuousMap.isometry_toBCF.continuous
      convert hc.preimage he using 1
      ext f; exact hmem f
  · intro I hI hm
    obtain ⟨Q, hc, hmem⟩ := reconstruct I hI
    obtain ⟨K, hK, hKQ, hKI⟩ := modular_support hm Q hc hmem
    exact ⟨K, Q, hK, hKQ, hKI⟩

end OMA.R_mo_365240_R1
