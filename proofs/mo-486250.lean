import OMAStatements.S_mo_486250
import Mathlib

-- Problem: Is there a pair of non-isomorphic torsion-free hyperbolic groups that have isomorphic von Neumann algebras?
-- Upstream: formal-conjectures statements/mo-486250.lean:0 (declaration OMA.S_mo_486250.main)
-- Credit: @borkchop (port). Mathematics and the original Lean: OpenAI, openai/math family 287.
/-!
Port of OpenAI, openai/math@3344da59991ed94f9ba711217b29c1d760badfa6 (Apache-2.0),
lean/OAI/Analysis/FreeGroupFactor (theorem OAI.FreeGroupFactorMain.rankTwo : L(F_2) ≅ L(F_3), part of
family 287, An isomorphism of the free group factors, Sep 2026), plus tree-distance lemmas adapted from
lean/OAI/Analysis/Pureness/GroupAlgebra/FreeWordTreeDistance.lean. This is a port, not an independent proof.
Changes for Lean 4.33.1 / Mathlib 0df444a: modules bundled into sections, FreeGroup.induction_on case name
`one` renamed `C1`, ite/dite lemma names, a few `convert` side goals, local notation inlined,
non-simp attributes removed. Bridging lemmas added for mo-486250: commutant of right translations equals
OpenAI's double commutant of left translations (via OpenAI's zz03), free groups
are word-hyperbolic (four-point, delta = 0) and torsion-free, F_2 is not isomorphic to F_3.
-/

-- ===== module OAI.Analysis.FreeGroupFactor.Model =====
section M_Model
namespace OAI

noncomputable section

namespace FreeGroupFactorMain

universe u uG

open scoped ENNReal

abbrev GroupHilbert (G : Type u) := lp (fun _ : G => ℂ) 2
abbrev GroupOperator (G : Type u) := GroupHilbert G →L[ℂ] GroupHilbert G

def leftTranslations (G : Type u) [Group G] : Set (GroupOperator G) :=
  {T | ∃ g : G, ∀ (ξ : GroupHilbert G) (h : G), (T ξ) h = ξ (g⁻¹ * h)}

def groupVonNeumann (G : Type u) [Group G] : StarSubalgebra ℂ (GroupOperator G) :=
  StarSubalgebra.centralizer ℂ
    (StarSubalgebra.centralizer ℂ (leftTranslations G) : Set (GroupOperator G))

def canonicalTrace {G : Type u} [Group G] (T : groupVonNeumann G) : ℂ := by
  classical
  exact ((T : GroupOperator G) (lp.single 2 (1 : G) (1 : ℂ))) 1

def ultraweakOperatorTopology (G : Type u) : TopologicalSpace (GroupOperator G) :=
  ⨅ (ξ : lp (fun _ : ℕ => GroupHilbert G) 2)
    (η : lp (fun _ : ℕ => GroupHilbert G) 2),
    TopologicalSpace.induced
      (fun T : GroupOperator G => ∑' k : ℕ, inner ℂ (η k) (T (ξ k)))
      inferInstance

def groupUltraweakTopology (G : Type u) [Group G] :
    TopologicalSpace (groupVonNeumann G) :=
  TopologicalSpace.induced (fun T : groupVonNeumann G => (T : GroupOperator G))
    (ultraweakOperatorTopology G)

abbrev FreeGroupRank (n : ℕ) := FreeGroup (Fin n)

instance groupVN_isClosed (G : Type uG) [Group G] :
    IsClosed (groupVonNeumann G : Set (GroupOperator G)) := by
  unfold groupVonNeumann
  rw [StarSubalgebra.coe_centralizer]
  exact Set.isClosed_centralizer _

instance groupVN_CStarAlgebra (G : Type uG) [Group G] :
    CStarAlgebra (groupVonNeumann G) := inferInstance

end FreeGroupFactorMain

universe u_1 u_2 u_3 u_4 u_5 u_6 u_7 u_8 u_9 u_10 u_11 u_42 u_43

namespace FreeGroupFactorMain.Amplification

open scoped ENNReal

section
variable {A : Type u_1} {B : Type u_2} [CStarAlgebra A] [CStarAlgebra B]

def cornerSubalgebra (p : A) (hp : IsStarProjection p) : NonUnitalStarSubalgebra ℂ A where
  carrier := {x | p*x=x ∧ x*p=x}
  zero_mem' := by simp
  add_mem' hx hy := by constructor <;> simp [mul_add,add_mul,hx.1,hx.2,hy.1,hy.2]
  mul_mem' hx hy := by
    constructor
    · rw [← mul_assoc,hx.1]
    · rw [mul_assoc,hy.2]
  smul_mem' c x hx := by
    constructor
    · rw [mul_smul_comm,hx.1]
    · rw [smul_mul_assoc,hx.2]
  star_mem' hx := by
    constructor
    · simpa only [star_mul,hp.isSelfAdjoint.star_eq] using congrArg star hx.2
    · simpa only [star_mul,hp.isSelfAdjoint.star_eq] using congrArg star hx.1

abbrev Corner (p : A) (hp : IsStarProjection p) := ↥(cornerSubalgebra p hp)

instance cornerClosed (p : A) (hp : IsStarProjection p) :
    IsClosed (cornerSubalgebra p hp : Set A) :=
  (isClosed_eq (continuous_const.mul continuous_id) continuous_id).inter
    (isClosed_eq (continuous_id.mul continuous_const) continuous_id)

instance cornerSemiring (p : A) (hp : IsStarProjection p) : Semiring (Corner p hp) where
  __ : NonUnitalSemiring (Corner p hp) := inferInstance
  one := ⟨p,hp.isIdempotentElem.eq,hp.isIdempotentElem.eq⟩
  one_mul x := Subtype.ext x.property.1
  mul_one x := Subtype.ext x.property.2

instance cornerRing (p : A) (hp : IsStarProjection p) : Ring (Corner p hp) where
  __ : Semiring (Corner p hp) := inferInstance
  __ : NonUnitalRing (Corner p hp) := inferInstance

instance cornerAlgebra (p : A) (hp : IsStarProjection p) : Algebra ℂ (Corner p hp) :=
  Algebra.ofModule smul_mul_assoc mul_smul_comm

instance cornerNormedRing (p : A) (hp : IsStarProjection p) : NormedRing (Corner p hp) where
  __ : Ring (Corner p hp) := inferInstance
  __ : NonUnitalNormedRing (Corner p hp) := inferInstance

instance cornerCStarAlgebra (p : A) (hp : IsStarProjection p) : CStarAlgebra (Corner p hp) where
  __ : NonUnitalCStarAlgebra (Corner p hp) := inferInstance
  __ : NormedRing (Corner p hp) := inferInstance
  __ : Algebra ℂ (Corner p hp) := inferInstance
  norm_smul_le := norm_smul_le

end

section
variable {A : Type u_3} {B : Type u_4} [CStarAlgebra A] [CStarAlgebra B]

def cornerTopology (𝒯 : TopologicalSpace A)
    (p : A) (hp : IsStarProjection p) : TopologicalSpace (Corner p hp) :=
  TopologicalSpace.induced (fun x : Corner p hp => (x : A)) 𝒯

def normalizedCornerTrace (τ : A → ℂ) (t : ℝ) (p : A) (hp : IsStarProjection p)
    (x : Corner p hp) : ℂ := (t : ℂ)⁻¹ * τ x

end

def stabilizedRightTranslations (G : Type u_5) [Group G] : Set (GroupOperator (ℕ × G)) :=
  {T | ∃ g : G, ∀ (ξ : GroupHilbert (ℕ × G)) (x : ℕ × G),
    T ξ x = ξ (x.1,x.2*g)}

def stabilization (G : Type u_6) [Group G] : StarSubalgebra ℂ (GroupOperator (ℕ × G)) :=
  StarSubalgebra.centralizer ℂ (stabilizedRightTranslations G)

instance stabilization_isClosed (G : Type u_7) [Group G] :
    IsClosed (stabilization G : Set (GroupOperator (ℕ × G))) := by
  rw [stabilization,StarSubalgebra.coe_centralizer]
  exact Set.isClosed_centralizer _

instance stabilization_CStarAlgebra (G : Type u_8) [Group G] : CStarAlgebra (stabilization G) :=
  inferInstance

def stabilizedProjectionTrace {G : Type u_9} [Group G] (p : stabilization G) : ℝ≥0∞ := by
  classical
  exact ∑' k : ℕ, ENNReal.ofReal (‖(p : GroupOperator (ℕ × G))
    (lp.single 2 (k,1) (1 : ℂ))‖ ^ 2)

def stabilizedTrace {G : Type u_10} [Group G] (T : stabilization G) : ℂ := by
  classical
  exact ∑' k : ℕ, inner ℂ (lp.single 2 (k,1) (1 : ℂ))
    ((T : GroupOperator (ℕ × G)) (lp.single 2 (k,1) (1 : ℂ)))

def stabilizationTopology (G : Type u_11) [Group G] :
    TopologicalSpace (stabilization G) :=
  TopologicalSpace.induced (fun T : stabilization G => (T : GroupOperator (ℕ × G)))
    (ultraweakOperatorTopology (ℕ × G))

section
variable {A : Type u_42} {B : Type u_43} [CStarAlgebra A] [CStarAlgebra B]

structure NormalTracialEquiv (τA : A → ℂ) (τB : B → ℂ)
    (𝒯A : TopologicalSpace A) (𝒯B : TopologicalSpace B) where
  equiv : A ≃⋆ₐ[ℂ] B
  trace_eq : ∀x,τB (equiv x)=τA x
  normal : @Continuous _ _ 𝒯A 𝒯B equiv
  inverse_normal : @Continuous _ _ 𝒯B 𝒯A equiv.symm

end

end FreeGroupFactorMain.Amplification

namespace FreeGroupFactorMain.Interpolation

open Amplification
open scoped ENNReal

abbrev RankTwoProjection := {p : stabilization (FreeGroupRank 2) // IsStarProjection p}

instance rankTwoProjectionInhabited : Inhabited RankTwoProjection :=
  ⟨⟨0,IsStarProjection.zero _⟩⟩

def selectedProjection (a : ℝ) : RankTwoProjection :=
  Classical.epsilon (fun p : RankTwoProjection => stabilizedProjectionTrace p.val=ENNReal.ofReal a)

def interpolationScale (r : ℝ) : ℝ := (Real.sqrt (r-1))⁻¹

inductive Model where
  | integer (n : ℕ)
  | continuous (r : ℝ)
  | infinity

def Model.Algebra : Model → Type
  | .integer n => groupVonNeumann (FreeGroupRank n)
  | .continuous r => Corner (selectedProjection (interpolationScale r)).val
      (selectedProjection (interpolationScale r)).property
  | .infinity => groupVonNeumann (FreeGroup ℕ)

instance modelCStarAlgebra (m : Model) : CStarAlgebra m.Algebra := by
  cases m <;> dsimp only [Model.Algebra] <;> infer_instance

def Model.trace : (m : Model) → m.Algebra → ℂ
  | .integer _ => canonicalTrace
  | .continuous r => normalizedCornerTrace stabilizedTrace (interpolationScale r)
      (selectedProjection (interpolationScale r)).val (selectedProjection (interpolationScale r)).property
  | .infinity => canonicalTrace

def Model.topology : (m : Model) → TopologicalSpace m.Algebra
  | .integer n => groupUltraweakTopology (FreeGroupRank n)
  | .continuous r => cornerTopology (stabilizationTopology (FreeGroupRank 2))
      (selectedProjection (interpolationScale r)).val (selectedProjection (interpolationScale r)).property
  | .infinity => groupUltraweakTopology (FreeGroup ℕ)

def parameterModel (r : ℝ≥0∞) : Model := by
  classical
  exact if r=⊤ then .infinity else
    if h : ∃n : ℕ,r=(n:ℝ≥0∞) then .integer h.choose else .continuous r.toReal

abbrev InterpolatedFactor (r : ℝ≥0∞) := (parameterModel r).Algebra
abbrev interpolatedTrace (r : ℝ≥0∞) := (parameterModel r).trace
abbrev interpolatedTopology (r : ℝ≥0∞) := (parameterModel r).topology

end FreeGroupFactorMain.Interpolation

namespace FreeGroupFactorMain

universe u v

def HasNormalTracialIso (G : Type u) (H : Type v) [Group G] [Group H] : Prop :=
  ∃ Φ : groupVonNeumann G ≃⋆ₐ[ℂ] groupVonNeumann H,
    (∀ T, canonicalTrace (Φ T) = canonicalTrace T) ∧
    @Continuous _ _ (groupUltraweakTopology G) (groupUltraweakTopology H) Φ

end FreeGroupFactorMain

end

end OAI
end M_Model

-- ===== module OAI.Analysis.FreeGroupFactor.GlobalODE =====
section M_GlobalODE
namespace OAI

noncomputable section

universe uA uE uι

open Set Metric
open scoped NNReal Topology

open Set Metric
open scoped NNReal Topology
namespace FreeGroupFactorMain

theorem zz1d
    {E : Type uE} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    (f : E → E) (K L : ℝ≥0) (hf : LipschitzWith K f)
    (hbound : ∀ x, ‖f x‖ ≤ L) (x₀ : E) :
    ∃ X : ℝ → E, X 0 = x₀ ∧ ∀ t, HasDerivAt X (f (X t)) t := by
  have hlocal (R : ℝ) (hR : 0 < R) :
      ∃ X : ℝ → E, X 0 = x₀ ∧
        ∀ t ∈ Ioo (-R) R, HasDerivAt X (f (X t)) t := by
    let r : ℝ≥0 := NNReal.mk R hR.le
    have hp : IsPicardLindelof (fun _ : ℝ => f)
        (⟨0, by constructor <;> linarith⟩ : Icc (-R) R)
        x₀ (L * r) 0 L K := by
      constructor
      · intro t ht
        exact hf.lipschitzOnWith
      · intro x hx
        exact continuousOn_const
      · intro t ht x hx
        exact hbound x
      · simp [r, NNReal.coe_mul]
    obtain ⟨X, hX₀, hX⟩ := hp.exists_eq_forall_mem_Icc_hasDerivWithinAt₀
    refine ⟨X, hX₀, fun t ht => ?_⟩
    exact (hX t ⟨ht.1.le, ht.2.le⟩).hasDerivAt (Icc_mem_nhds ht.1 ht.2)
  choose sol init deriv using hlocal
  have agree (R Q : ℝ) (hR : 0 < R) (hQ : 0 < Q) (t : ℝ)
      (htR : t ∈ Ioo (-R) R) (htQ : t ∈ Ioo (-Q) Q) :
      sol R hR t = sol Q hQ t := by
    have hm : 0 < min R Q := lt_min hR hQ
    have heq : EqOn (sol R hR) (sol Q hQ) (Ioo (-min R Q) (min R Q)) := by
      apply ODE_solution_unique_of_mem_Ioo
        (v := fun _ : ℝ => f) (s := fun _ => univ) (t₀ := 0)
        (fun _ _ => hf.lipschitzOnWith)
        (by constructor <;> linarith) _ _ (by rw [init, init])
      · intro u hu
        refine ⟨deriv R hR u ?_, mem_univ _⟩
        constructor <;> have := min_le_left R Q <;> linarith [hu.1, hu.2]
      · intro u hu
        refine ⟨deriv Q hQ u ?_, mem_univ _⟩
        constructor <;> have := min_le_right R Q <;> linarith [hu.1, hu.2]
    apply heq
    constructor
    · have hh : -t < min R Q := lt_min (by linarith [htR.1]) (by linarith [htQ.1])
      linarith
    · exact lt_min htR.2 htQ.2
  let X : ℝ → E := fun t => sol (|t| + 1) (by positivity) t
  have hEq (R : ℝ) (hR : 0 < R) : EqOn X (sol R hR) (Ioo (-R) R) := by
    intro t ht
    apply agree
    · constructor <;> linarith [neg_abs_le t, le_abs_self t]
    · exact ht
  refine ⟨X, ?_, fun t => ?_⟩
  · exact init _ _
  · let R := |t| + 1
    have hR : 0 < R := by dsimp [R]; positivity
    have ht : t ∈ Ioo (-R) R := by
      dsimp [R]
      constructor <;> linarith [neg_abs_le t, le_abs_self t]
    have hh : X =ᶠ[nhds t] sol R hR :=
      Filter.eventuallyEq_of_mem (isOpen_Ioo.mem_nhds ht) (hEq R hR)
    rw [hEq R hR ht]
    exact (deriv R hR t ht).congr_of_eventuallyEq hh

end FreeGroupFactorMain

open scoped NNReal
namespace FreeGroupFactorMain

variable {E : Type uE} [NormedAddCommGroup E] [NormedSpace ℝ E]

def radialClip (x : E) : E := (max 1 ‖x‖)⁻¹ • x

theorem radialClip_eq {x : E} (hx : ‖x‖ ≤ 1) : radialClip x = x := by
  simp [radialClip, max_eq_left hx]

theorem norm_radialClip_le (x : E) : ‖radialClip x‖ ≤ 1 := by
  have ha : 0 < max 1 ‖x‖ := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  rw [radialClip, norm_smul, norm_inv, Real.norm_eq_abs, abs_of_pos ha]
  simpa only [div_eq_mul_inv, mul_comm] using (div_le_one ha).mpr (le_max_right 1 ‖x‖)

theorem radialClip_lipschitz : LipschitzWith 2 (radialClip : E → E) := by
  have hle (x y : E) (hxy : max 1 ‖y‖ ≤ max 1 ‖x‖) :
      ‖radialClip x - radialClip y‖ ≤ 2 * ‖x - y‖ := by
    let a := max 1 ‖x‖
    let b := max 1 ‖y‖
    have ha1 : 1 ≤ a := le_max_left _ _
    have hb1 : 1 ≤ b := le_max_left _ _
    have ha : 0 < a := lt_of_lt_of_le zero_lt_one ha1
    have hb : 0 < b := lt_of_lt_of_le zero_lt_one hb1
    have hba : b ≤ a := hxy
    have hiny : ‖y‖ ≤ b := le_max_right _ _
    have hdiff : a - b ≤ ‖x - y‖ := by
      have := (lipschitzWith_one_norm.const_max 1).dist_le_mul x y
      exact (le_abs_self (a - b)).trans (by simpa [a, b, Real.dist_eq, dist_eq_norm] using this)
    have hinv : a⁻¹ ≤ b⁻¹ := inv_anti₀ hb hba
    have hterm : (b⁻¹ - a⁻¹) * ‖y‖ ≤ a - b := by
      calc
        (b⁻¹ - a⁻¹) * ‖y‖ = (a - b) * (‖y‖ / (a * b)) := by
          field_simp
        _ ≤ (a - b) * 1 := by
          apply mul_le_mul_of_nonneg_left _ (sub_nonneg.mpr hba)
          apply (div_le_one (mul_pos ha hb)).mpr
          exact hiny.trans (by nlinarith [mul_nonneg (sub_nonneg.mpr ha1) hb.le])
        _ = a - b := mul_one _
    have hfirst : a⁻¹ * ‖x - y‖ ≤ ‖x - y‖ :=
      mul_le_of_le_one_left (norm_nonneg _) ((inv_le_one₀ ha).mpr ha1)
    have hid : radialClip x - radialClip y =
        a⁻¹ • (x - y) + (a⁻¹ - b⁻¹) • y := by
      dsimp [radialClip, a, b]
      module
    rw [hid]
    calc
      ‖a⁻¹ • (x - y) + (a⁻¹ - b⁻¹) • y‖ ≤
          ‖a⁻¹ • (x - y)‖ + ‖(a⁻¹ - b⁻¹) • y‖ := norm_add_le _ _
      _ = a⁻¹ * ‖x - y‖ + (b⁻¹ - a⁻¹) * ‖y‖ := by
        rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
          abs_of_pos (inv_pos.mpr ha), abs_of_nonpos (sub_nonpos.mpr hinv)]
        ring
      _ ≤ 2 * ‖x - y‖ := by linarith
  apply LipschitzWith.of_dist_le_mul
  intro x y
  simp only [NNReal.coe_ofNat, dist_eq_norm]
  rcases le_total (max 1 ‖y‖) (max 1 ‖x‖) with h | h
  · exact hle x y h
  · simpa only [norm_sub_rev (radialClip y), norm_sub_rev y] using hle y x h

end FreeGroupFactorMain

open scoped NNReal BigOperators
namespace FreeGroupFactorMain

variable {E : Type uE} {A : Type uA} [NormedAddCommGroup E] [NormedRing A]

def BoundedLip (f : E → A) : Prop :=
  ∃ M K : ℝ, 0 ≤ M ∧ 0 ≤ K ∧ (∀ x, ‖f x‖ ≤ M) ∧
    ∀ x y, ‖f x - f y‖ ≤ K * ‖x - y‖

namespace BoundedLip

theorem const (c : A) : BoundedLip (fun _ : E => c) := by
  refine ⟨‖c‖, 0, norm_nonneg _, le_rfl, fun _ => le_rfl, ?_⟩
  intro x y
  simp

theorem add {f g : E → A} (hf : BoundedLip f) (hg : BoundedLip g) :
    BoundedLip (fun x => f x + g x) := by
  obtain ⟨M, K, hM, hK, hfb, hfl⟩ := hf
  obtain ⟨N, L, hN, hL, hgb, hgl⟩ := hg
  refine ⟨M + N, K + L, add_nonneg hM hN, add_nonneg hK hL, ?_, ?_⟩
  · intro x
    exact (norm_add_le _ _).trans (add_le_add (hfb x) (hgb x))
  · intro x y
    rw [show f x + g x - (f y + g y) = (f x - f y) + (g x - g y) by abel]
    exact (norm_add_le _ _).trans (by nlinarith only [hfl x y, hgl x y])

theorem mul {f g : E → A} (hf : BoundedLip f) (hg : BoundedLip g) :
    BoundedLip (fun x => f x * g x) := by
  obtain ⟨M, K, hM, hK, hfb, hfl⟩ := hf
  obtain ⟨N, L, hN, hL, hgb, hgl⟩ := hg
  refine ⟨M * N, M * L + K * N, mul_nonneg hM hN,
    add_nonneg (mul_nonneg hM hL) (mul_nonneg hK hN), ?_, ?_⟩
  · intro x
    exact (norm_mul_le _ _).trans (mul_le_mul (hfb x) (hgb x) (norm_nonneg _) hM)
  · intro x y
    calc
      ‖f x * g x - f y * g y‖ =
          ‖f x * (g x - g y) + (f x - f y) * g y‖ := by
        congr 1
        noncomm_ring
      _ ≤ ‖f x‖ * ‖g x - g y‖ + ‖f x - f y‖ * ‖g y‖ :=
        (norm_add_le _ _).trans (add_le_add (norm_mul_le _ _) (norm_mul_le _ _))
      _ ≤ M * (L * ‖x - y‖) + (K * ‖x - y‖) * N := by
        exact add_le_add
          (mul_le_mul (hfb x) (hgl x y) (norm_nonneg _) hM)
          (mul_le_mul (hfl x y) (hgb y) (norm_nonneg _)
            (mul_nonneg hK (norm_nonneg _)))
      _ = (M * L + K * N) * ‖x - y‖ := by ring

theorem star [StarRing A] [NormedStarGroup A] {f : E → A} (hf : BoundedLip f) :
    BoundedLip (fun x => star (f x)) := by
  obtain ⟨M, K, hM, hK, hfb, hfl⟩ := hf
  refine ⟨M, K, hM, hK, ?_, ?_⟩
  · simpa only [norm_star] using hfb
  · simpa only [← star_sub, norm_star] using hfl

theorem sum {ι : Type uι} (s : Finset ι) (f : ι → E → A)
    (hf : ∀ i ∈ s, BoundedLip (f i)) : BoundedLip (fun x => ∑ i ∈ s, f i x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using (const (E := E) (0 : A))
  | @insert i s hi ih =>
    simpa [Finset.sum_insert hi] using
      (hf i (Finset.mem_insert_self i s)).add
        (ih (fun j hj => hf j (Finset.mem_insert_of_mem hj)))

theorem smul [NormedAlgebra ℂ A] (c : ℂ) {f : E → A} (hf : BoundedLip f) :
    BoundedLip (fun x => c • f x) := by
  simpa only [Algebra.smul_def] using (const (E := E) (algebraMap ℂ A c)).mul hf

theorem pi {ι : Type uι} [Fintype ι] {f : E → ι → A}
    (hf : ∀ i, BoundedLip (fun x => f x i)) : BoundedLip f := by
  classical
  choose M K hM hK hb hl using hf
  have hMs (i : ι) : M i ≤ ∑ j, M j :=
    Finset.single_le_sum (fun j _ => hM j) (Finset.mem_univ i)
  have hKs (i : ι) : K i ≤ ∑ j, K j :=
    Finset.single_le_sum (fun j _ => hK j) (Finset.mem_univ i)
  have hMsum : 0 ≤ ∑ j, M j := Finset.sum_nonneg fun j _ => hM j
  have hKsum : 0 ≤ ∑ j, K j := Finset.sum_nonneg fun j _ => hK j
  refine ⟨∑ j, M j, ∑ j, K j, hMsum, hKsum, ?_, ?_⟩
  · intro x
    exact (pi_norm_le_iff_of_nonneg hMsum).mpr fun i => (hb i x).trans (hMs i)
  · intro x y
    apply (pi_norm_le_iff_of_nonneg (mul_nonneg hKsum (norm_nonneg _))).mpr
    intro i
    exact (hl i x y).trans (mul_le_mul_of_nonneg_right (hKs i) (norm_nonneg _))

theorem to_bounds {f : E → A} (hf : BoundedLip f) :
    ∃ M K : ℝ≥0, (∀ x, ‖f x‖ ≤ M) ∧ LipschitzWith K f := by
  obtain ⟨M, K, hM, hK, hb, hl⟩ := hf
  refine ⟨NNReal.mk M hM, NNReal.mk K hK, hb, LipschitzWith.of_dist_le_mul ?_⟩
  intro x y
  simpa only [dist_eq_norm, NNReal.coe_mk] using hl x y

end BoundedLip
end FreeGroupFactorMain

end

end OAI
end M_GlobalODE

-- ===== module OAI.Analysis.FreeGroupFactor.PolynomialFlow =====
section M_PolynomialFlow
namespace OAI

noncomputable section

universe uA uι

open Set Metric
open scoped NNReal Topology BigOperators

open scoped BigOperators ContDiff
namespace FreeGroupFactorMain
namespace PolynomialFlow

section

variable {A : Type uA} [CStarAlgebra A]
variable {ι : Type uι} [Fintype ι] [DecidableEq ι]

def wordList (w : List (ι × Bool)) (X : ι → A) : A :=
  (w.map (fun ib => if ib.2 then X ib.1 else star (X ib.1))).prod

def word (g : FreeGroup ι) (X : ι → A) : A := wordList g.toWord X

def hamiltonian (S : A) (h : FreeGroup ι →₀ ℝ) (X : ι → A) : A :=
  h.sum (fun g c => (c : ℂ) • (word g X * S * star (word g X)))

def field (S : A) (h : ι → FreeGroup ι →₀ ℝ) (X : ι → A) : ι → A :=
  fun j => Complex.I • (hamiltonian S (h j) X * X j)

 omit [DecidableEq ι] in
 theorem smooth_wordList (w : List (ι × Bool)) :
    ContDiff ℝ ∞ (wordList (A := A) w) := by
  induction w with
  | nil =>
    change ContDiff ℝ ∞ (fun _ : ι → A => (1 : A))
    exact contDiff_const
  | cons a w ih =>
    rcases a with ⟨i, b⟩
    cases b
    · change ContDiff ℝ ∞ (fun X : ι → A => star (X i) * wordList w X)
      exact ((starL ℝ (A := A)).contDiff.comp (contDiff_apply ℝ A i)).mul ih
    · change ContDiff ℝ ∞ (fun X : ι → A => X i * wordList w X)
      exact (contDiff_apply ℝ A i).mul ih

 theorem smooth_word (g : FreeGroup ι) : ContDiff ℝ ∞ (word (A := A) g) :=
  smooth_wordList _

 theorem smooth_hamiltonian (S : A) (h : FreeGroup ι →₀ ℝ) :
    ContDiff ℝ ∞ (hamiltonian S h) := by
  classical
  unfold hamiltonian Finsupp.sum
  apply ContDiff.sum
  intro g hg
  exact (contDiff_const (c := (h g : ℂ))).smul
    (((smooth_word (A := A) g).mul (contDiff_const (c := S))).mul
      ((starL ℝ (A := A)).contDiff.comp (smooth_word (A := A) g)))

 theorem smooth_field (S : A) (h : ι → FreeGroup ι →₀ ℝ) :
    ContDiff ℝ ∞ (field S h) := by
  apply contDiff_pi.mpr
  intro j
  exact (contDiff_const (c := Complex.I)).smul
    ((smooth_hamiltonian S (h j)).mul (contDiff_apply ℝ A j))

 omit [Fintype ι] in
 theorem zz0q (S : A) (hS : IsSelfAdjoint S)
    (h : FreeGroup ι →₀ ℝ) (X : ι → A) : IsSelfAdjoint (hamiltonian S h X) := by
  classical
  unfold hamiltonian Finsupp.sum
  change star (∑ g ∈ h.support, (h g : ℂ) • (word g X * S * star (word g X))) = _
  simp only [star_sum, star_smul, Complex.star_def, Complex.conj_ofReal, star_mul, star_star, hS.star_eq, mul_assoc]

end

section
open scoped NNReal BigOperators
variable {A : Type uA} [CStarAlgebra A]
variable {ι : Type uι} [Fintype ι] [DecidableEq ι]

omit [DecidableEq ι] in
theorem zz0c (j : ι) :
    BoundedLip (fun X : ι → A => radialClip X j) := by
  refine ⟨1, 2, by positivity, by positivity, ?_, ?_⟩
  · intro X
    exact (norm_le_pi_norm (radialClip X) j).trans (norm_radialClip_le X)
  · intro X Y
    exact (norm_le_pi_norm (radialClip X - radialClip Y) j).trans
      (by simpa only [dist_eq_norm, NNReal.coe_ofNat] using radialClip_lipschitz.dist_le_mul X Y)

omit [DecidableEq ι] in
theorem boundedLip_clip_wordList (w : List (ι × Bool)) :
    BoundedLip (fun X : ι → A => wordList w (radialClip X)) := by
  induction w with
  | nil => exact BoundedLip.const 1
  | cons a w ih =>
    rcases a with ⟨i, b⟩
    cases b
    · exact (zz0c i).star.mul ih
    · exact (zz0c i).mul ih

theorem boundedLip_clip_word (g : FreeGroup ι) :
    BoundedLip (fun X : ι → A => word g (radialClip X)) :=
  boundedLip_clip_wordList _

theorem boundedLip_clip_hamiltonian (S : A) (h : FreeGroup ι →₀ ℝ) :
    BoundedLip (fun X : ι → A => hamiltonian S h (radialClip X)) := by
  classical
  unfold hamiltonian Finsupp.sum
  apply BoundedLip.sum
  intro g hg
  exact ((boundedLip_clip_word g).mul (BoundedLip.const S) |>.mul
    (boundedLip_clip_word g).star).smul (h g : ℂ)

theorem boundedLip_clip_field (S : A) (h : ι → FreeGroup ι →₀ ℝ) :
    BoundedLip (fun X => field S h (radialClip X)) := by
  apply BoundedLip.pi
  intro j
  exact ((boundedLip_clip_hamiltonian S (h j)).mul
    (zz0c j)).smul Complex.I

theorem tangent_clipped (S : A) (hS : IsSelfAdjoint S)
    (h : ι → FreeGroup ι →₀ ℝ) (X : ι → A) (j : ι) :
    star (field S h (radialClip X) j) * X j +
      star (X j) * field S h (radialClip X) j = 0 := by
  let r : ℝ := (max 1 ‖X‖)⁻¹
  have he : radialClip X j = r • X j := rfl
  simp only [field, he, mul_smul_comm, smul_comm Complex.I r, star_smul,
    star_trivial, star_mul, (zz0q S hS (h j) (radialClip X)).star_eq,
    Complex.star_def, Complex.conj_I, neg_smul, neg_mul, smul_mul_assoc,
    mul_assoc]
  module

theorem global_unitary_solution [Nontrivial A]
    (S : A) (hS : IsSelfAdjoint S) (h : ι → FreeGroup ι →₀ ℝ)
    (V : ι → A) (hV : ∀ j, V j ∈ unitary A) :
    ∃ X : ℝ → ι → A, X 0 = V ∧
      (∀ t, HasDerivAt X (field S h (X t)) t) ∧
      ∀ t j, X t j ∈ unitary A := by
  obtain ⟨M, K, hb, hl⟩ := (boundedLip_clip_field S h).to_bounds
  obtain ⟨X, hX₀, hX⟩ := zz1d
    (fun X => field S h (radialClip X)) K M hl hb V
  have hd (j : ι) (t : ℝ) :
      HasDerivAt (fun u => star (X u j) * X u j) 0 t := by
    have hj := hasDerivAt_pi.mp (hX t) j
    convert! hj.star.mul hj using 1
    exact (tangent_clipped S hS h (X t) j).symm
  have hisom (t : ℝ) (j : ι) : star (X t j) * X t j = 1 := by
    have he := is_const_of_deriv_eq_zero (fun u => (hd j u).differentiableAt)
      (fun u => (hd j u).deriv) t 0
    rw [he, hX₀]
    exact (Unitary.mem_iff.mp (hV j)).1
  have hn (t : ℝ) : ‖X t‖ ≤ 1 := by
    apply (pi_norm_le_iff_of_nonneg zero_le_one).mpr
    intro j
    have he := congrArg norm (hisom t j)
    rw [CStarRing.norm_star_mul_self, norm_one] at he
    nlinarith [norm_nonneg (X t j)]
  have hder (t : ℝ) : HasDerivAt X (field S h (X t)) t := by
    simpa only [radialClip_eq (hn t)] using hX t
  refine ⟨X, hX₀, hder, ?_⟩
  intro t j
  have hc : Continuous (fun u => X u j) :=
    continuous_iff_continuousAt.mpr fun u => (hasDerivAt_pi.mp (hder u) j).continuousAt
  have hset : {u | X u j ∈ unitary A} = {u | IsUnit (X u j)} := by
    ext u
    constructor
    · intro hu
      exact Unitary.isUnit_coe (U := ⟨X u j, hu⟩)
    · exact fun hu => hu.mem_unitary_of_star_mul_self (hisom u j)
  have hcl : IsClosed {u | X u j ∈ unitary A} := isClosed_unitary.preimage hc
  have hop : IsOpen {u | X u j ∈ unitary A} := by
    rw [hset]
    exact Units.isOpen.preimage hc
  have hall := (IsClopen.eq_univ ⟨hcl, hop⟩ ⟨0, by change X 0 j ∈ unitary A; rw [hX₀]; exact hV j⟩)
  exact (show t ∈ {u | X u j ∈ unitary A} from by rw [hall]; trivial)

end

variable {A : Type uA} [CStarAlgebra A]
variable {ι : Type uι} [Fintype ι] [DecidableEq ι]

theorem smooth_solution (S : A) (h : ι → FreeGroup ι →₀ ℝ)
    (X : ℝ → ι → A) (hX : ∀ t, HasDerivAt X (field S h (X t)) t) :
    ContDiff ℝ ∞ X := by
  have hdiff : Differentiable ℝ X := fun t => (hX t).differentiableAt
  apply contDiff_infty.mpr
  intro n
  induction n with
  | zero => exact contDiff_zero.mpr hdiff.continuous
  | succ n ih =>
    rw [Nat.cast_add, Nat.cast_one, contDiff_succ_iff_deriv]
    refine ⟨hdiff, by simp, ?_⟩
    have heq : deriv X = fun t => field S h (X t) := funext fun t => (hX t).deriv
    rw [heq]
    exact (contDiff_infty.mp (smooth_field S h) n).comp ih

omit [DecidableEq ι] in
theorem norm_unitary_tuple_le [Nontrivial A] (V : ι → A)
    (hV : ∀ j, V j ∈ unitary A) : ‖V‖ ≤ 1 := by
  apply (pi_norm_le_iff_of_nonneg zero_le_one).mpr
  intro j
  exact (CStarRing.norm_of_mem_unitary (hV j)).le

theorem unitary_solutions_unique [Nontrivial A]
    (S : A) (h : ι → FreeGroup ι →₀ ℝ) (X Y : ℝ → ι → A)
    (hX : ∀ t, HasDerivAt X (field S h (X t)) t)
    (hY : ∀ t, HasDerivAt Y (field S h (Y t)) t)
    (hUX : ∀ t j, X t j ∈ unitary A) (hUY : ∀ t j, Y t j ∈ unitary A)
    (t₀ : ℝ) (hinit : X t₀ = Y t₀) : X = Y := by
  obtain ⟨M, K, _hb, hl⟩ := (boundedLip_clip_field S h).to_bounds
  funext t
  let R := |t| + |t₀| + 1
  have ht : t ∈ Set.Ioo (-R) R := by
    dsimp [R]
    constructor <;> linarith [neg_abs_le t, le_abs_self t, abs_nonneg t₀]
  have ht₀ : t₀ ∈ Set.Ioo (-R) R := by
    dsimp [R]
    constructor <;> linarith [neg_abs_le t₀, le_abs_self t₀, abs_nonneg t]
  have heq : Set.EqOn X Y (Set.Ioo (-R) R) := by
    apply ODE_solution_unique_of_mem_Ioo
      (v := fun _ Z => field S h (radialClip Z)) (s := fun _ => Set.univ) (t₀ := t₀)
      (fun _ _ => hl.lipschitzOnWith) ht₀ _ _ hinit
    · intro u _
      rw [radialClip_eq (norm_unitary_tuple_le _ (hUX u))]
      exact ⟨hX u, Set.mem_univ _⟩
    · intro u _
      rw [radialClip_eq (norm_unitary_tuple_le _ (hUY u))]
      exact ⟨hY u, Set.mem_univ _⟩
  exact heq ht

end PolynomialFlow
end FreeGroupFactorMain

end

end OAI
end M_PolynomialFlow

-- ===== module OAI.Analysis.FreeGroupFactor.NCPolynomial =====
section M_NCPolynomial
namespace OAI

noncomputable section

universe uA uι

open Set Metric
open scoped NNReal Topology BigOperators ContDiff

open scoped BigOperators ContDiff
namespace FreeGroupFactorMain
namespace NCPolynomial

inductive Expr (ι : Type uι) where
  | scalar : ℂ → Expr ι
  | gen : ι → Expr ι
  | add : Expr ι → Expr ι → Expr ι
  | mul : Expr ι → Expr ι → Expr ι

def degree {ι : Type uι} : Expr ι → ℕ
  | .scalar _ => 0
  | .gen _ => 1
  | .add p q => max (degree p) (degree q)
  | .mul p q => degree p + degree q

def mass {ι : Type uι} : Expr ι → ℝ
  | .scalar c => ‖c‖
  | .gen _ => 1
  | .add p q => mass p + mass q
  | .mul p q => mass p * mass q

def eval {ι : Type uι} {A : Type uA} [Semiring A] [Algebra ℂ A] (X : ι → A) : Expr ι → A
  | .scalar c => algebraMap ℂ A c
  | .gen i => X i
  | .add p q => eval X p + eval X q
  | .mul p q => eval X p * eval X q

def delta {ι : Type uι} (V : ι → Expr ι) : Expr ι → Expr ι
  | .scalar _ => .scalar 0
  | .gen i => V i
  | .add p q => .add (delta V p) (delta V q)
  | .mul p q => .add (.mul (delta V p) q) (.mul p (delta V q))

 theorem mass_nonneg {ι : Type uι} (p : Expr ι) : 0 ≤ mass p := by
  induction p with
  | scalar c => exact norm_nonneg _
  | gen i => exact zero_le_one
  | add p q hp hq => exact add_nonneg hp hq
  | mul p q hp hq => exact mul_nonneg hp hq

 theorem degree_delta {ι : Type uι} (V : ι → Expr ι) (J : ℕ)
    (hV : ∀ i, degree (V i) ≤ J + 1) (p : Expr ι) :
    degree (delta V p) ≤ degree p + J := by
  induction p with
  | scalar c => simp [delta, degree]
  | gen i => simpa [delta, degree, Nat.add_comm] using hV i
  | add p q hp hq =>
    simp only [delta, degree]
    omega
  | mul p q hp hq =>
    simp only [delta, degree]
    omega

 theorem mass_delta {ι : Type uι} (V : ι → Expr ι) (B : ℝ) (hB : 0 ≤ B)
    (hV : ∀ i, mass (V i) ≤ B) (p : Expr ι) :
    mass (delta V p) ≤ mass p * (degree p : ℝ) * B := by
  induction p with
  | scalar c => simp [delta, mass, degree]
  | gen i => simpa [delta, mass, degree] using hV i
  | add p q hp hq =>
    simp only [delta, mass, degree]
    have hl : (degree p : ℝ) ≤ (max (degree p) (degree q) : ℕ) := by exact_mod_cast le_max_left _ _
    have hr : (degree q : ℝ) ≤ (max (degree p) (degree q) : ℕ) := by exact_mod_cast le_max_right _ _
    calc
      mass (delta V p) + mass (delta V q) ≤
          mass p * (degree p : ℝ) * B + mass q * (degree q : ℝ) * B := add_le_add hp hq
      _ ≤ mass p * (max (degree p) (degree q) : ℕ) * B +
          mass q * (max (degree p) (degree q) : ℕ) * B := by
        gcongr
        · exact mass_nonneg p
        · exact mass_nonneg q
      _ = _ := by ring
  | mul p q hp hq =>
    simp only [delta, mass, degree, Nat.cast_add]
    calc
      mass (delta V p) * mass q + mass p * mass (delta V q) ≤
          (mass p * (degree p : ℝ) * B) * mass q +
          mass p * (mass q * (degree q : ℝ) * B) := by
        exact add_le_add (mul_le_mul_of_nonneg_right hp (mass_nonneg q))
          (mul_le_mul_of_nonneg_left hq (mass_nonneg p))
      _ = _ := by ring

 theorem degree_iterate {ι : Type uι} (V : ι → Expr ι) (J : ℕ)
    (hV : ∀ i, degree (V i) ≤ J + 1) (p : Expr ι) (r : ℕ) :
    degree ((delta V)^[r] p) ≤ degree p + r * J := by
  induction r with
  | zero => simp
  | succ r ih =>
    rw [Function.iterate_succ_apply']
    exact (degree_delta V J hV _).trans (by simpa [Nat.add_mul, Nat.add_assoc] using Nat.add_le_add_right ih J)

 theorem mass_iterate {ι : Type uι} (V : ι → Expr ι) (J : ℕ) (B : ℝ) (hB : 0 ≤ B)
    (hdeg : ∀ i, degree (V i) ≤ J + 1) (hmass : ∀ i, mass (V i) ≤ B)
    (p : Expr ι) (r : ℕ) :
    mass ((delta V)^[r] p) ≤
      mass p * (B * ((degree p : ℝ) + J)) ^ r * (r.factorial : ℝ) := by
  induction r with
  | zero => simp
  | succ r ih =>
    rw [Function.iterate_succ_apply']
    have hd : (degree ((delta V)^[r] p) : ℝ) ≤ ((degree p : ℝ) + J) * (r + 1) := by
      have := degree_iterate V J hdeg p r
      have hh : (degree ((delta V)^[r] p) : ℝ) ≤ (degree p : ℝ) + r * J := by exact_mod_cast this
      nlinarith [Nat.cast_nonneg (α := ℝ) (degree p)]
    calc
      mass (delta V ((delta V)^[r] p)) ≤
          mass ((delta V)^[r] p) * (degree ((delta V)^[r] p) : ℝ) * B :=
        mass_delta V B hB hmass _
      _ ≤ (mass p * (B * ((degree p : ℝ) + J)) ^ r * (r.factorial : ℝ)) *
          (((degree p : ℝ) + J) * (r + 1)) * B := by
        gcongr
        exact mul_nonneg (mul_nonneg (mass_nonneg p) (pow_nonneg (mul_nonneg hB (by positivity)) _)) (by positivity)
      _ = _ := by simp [pow_succ, Nat.factorial_succ, Nat.cast_mul, Nat.cast_add]; ring

 theorem norm_eval {ι : Type uι} {A : Type uA} [NormedRing A] [NormedAlgebra ℂ A] [NormOneClass A]
    (X : ι → A) (R : ℝ) (hR : 1 ≤ R) (hX : ∀ i, ‖X i‖ ≤ R) (p : Expr ι) :
    ‖eval X p‖ ≤ mass p * R ^ degree p := by
  induction p with
  | scalar c => simp [eval, mass, degree, norm_algebraMap']
  | gen i => simpa [eval, mass, degree] using hX i
  | add p q hp hq =>
    simp only [eval, mass, degree]
    calc
      ‖eval X p + eval X q‖ ≤ ‖eval X p‖ + ‖eval X q‖ := norm_add_le _ _
      _ ≤ mass p * R ^ degree p + mass q * R ^ degree q := add_le_add hp hq
      _ ≤ mass p * R ^ max (degree p) (degree q) +
          mass q * R ^ max (degree p) (degree q) := by
        gcongr
        · exact mass_nonneg p
        · exact le_max_left _ _
        · exact mass_nonneg q
        · exact le_max_right _ _
      _ = _ := by ring
  | mul p q hp hq =>
    simp only [eval, mass, degree, pow_add]
    calc
      ‖eval X p * eval X q‖ ≤ ‖eval X p‖ * ‖eval X q‖ := norm_mul_le _ _
      _ ≤ (mass p * R ^ degree p) * (mass q * R ^ degree q) := by
        exact mul_le_mul hp hq (norm_nonneg _) (mul_nonneg (mass_nonneg _) (pow_nonneg (by linarith) _))
      _ = _ := by ring

 theorem hasDerivAt_eval {ι : Type uι} {A : Type uA} [NormedRing A] [NormedAlgebra ℂ A]
    (X : ℝ → ι → A) (V : ι → Expr ι) (t : ℝ)
    (hX : ∀ i, HasDerivAt (fun s => X s i) (eval (X t) (V i)) t) (p : Expr ι) :
    HasDerivAt (fun s => eval (X s) p) (eval (X t) (delta V p)) t := by
  induction p with
  | scalar c => simpa [eval, delta] using hasDerivAt_const t (algebraMap ℂ A c)
  | gen i => exact hX i
  | add p q hp hq => exact hp.add hq
  | mul p q hp hq => exact hp.mul hq

theorem norm_eval_iterate {ι : Type uι} {A : Type uA} [NormedRing A] [NormedAlgebra ℂ A]
    [NormOneClass A] (X : ι → A) (R : ℝ) (hR : 1 ≤ R) (hX : ∀ i, ‖X i‖ ≤ R)
    (V : ι → Expr ι) (J : ℕ) (B : ℝ) (hB : 0 ≤ B)
    (hdeg : ∀ i, degree (V i) ≤ J + 1) (hmass : ∀ i, mass (V i) ≤ B)
    (p : Expr ι) (r : ℕ) :
    ‖eval X ((delta V)^[r] p)‖ ≤
      (mass p * R ^ degree p) * (B * ((degree p : ℝ) + J) * R ^ J) ^ r *
        (r.factorial : ℝ) := by
  have hR0 : 0 ≤ R := le_trans zero_le_one hR
  calc
    ‖eval X ((delta V)^[r] p)‖ ≤ mass ((delta V)^[r] p) * R ^ degree ((delta V)^[r] p) :=
      norm_eval X R hR hX _
    _ ≤ (mass p * (B * ((degree p : ℝ) + J)) ^ r * (r.factorial : ℝ)) *
        R ^ (degree p + r * J) := by
      apply mul_le_mul (mass_iterate V J B hB hdeg hmass p r)
      · exact pow_le_pow_right₀ hR (degree_iterate V J hdeg p r)
      · exact pow_nonneg hR0 _
      · exact mul_nonneg (mul_nonneg (mass_nonneg p) (pow_nonneg (mul_nonneg hB (by positivity)) _)) (by positivity)
    _ = _ := by simp only [pow_add, mul_pow, ← pow_mul]; rw [Nat.mul_comm r J]; ring

theorem smooth_eval {ι : Type uι} {A : Type uA} [NormedRing A] [NormedAlgebra ℂ A]
    (X : ℝ → ι → A) (hX : ∀ i, ContDiff ℝ ∞ (fun t => X t i)) (p : Expr ι) :
    ContDiff ℝ ∞ (fun t => eval (X t) p) := by
  induction p with
  | scalar c => exact contDiff_const
  | gen i => exact hX i
  | add p q hp hq => exact hp.add hq
  | mul p q hp hq => exact hp.mul hq

end NCPolynomial
end FreeGroupFactorMain

end

end OAI
end M_NCPolynomial

-- ===== module OAI.Analysis.FreeGroupFactor.TraceCocycle =====
section M_TraceCocycle
namespace OAI

noncomputable section

universe uA uB uG uι

open Set Metric
open scoped NNReal Topology BigOperators ContDiff

namespace FreeGroupFactorMain
namespace TraceCocycle

abbrev CF (G : Type uG) := G →₀ ℂ

def shift {G : Type uG} [Group G] (g : G) : CF G ≃+ CF G :=
  Finsupp.domCongr (MulAut.conj g).toEquiv

@[simp] theorem shift_apply {G : Type uG} [Group G] (g : G) (p : CF G) (b : G) :
    shift g p b = p (g⁻¹ * b * g) := rfl

@[simp] theorem shift_one {G : Type uG} [Group G] (p : CF G) : shift (1 : G) p = p := by
  ext b
  simp

@[simp] theorem shift_mul {G : Type uG} [Group G] (g b : G) (p : CF G) :
    shift (g * b) p = shift g (shift b p) := by
  ext c
  simp [mul_assoc]

def action (G : Type uG) [Group G] : G →* MulAut (Multiplicative (CF G)) where
  toFun g := AddEquiv.toMultiplicative (shift g)
  map_one' := by
    apply MulEquiv.ext
    intro p
    exact shift_one p.toAdd
  map_mul' g b := by
    apply MulEquiv.ext
    intro p
    exact shift_mul g b p.toAdd

def graph {ι : Type uι} (h : ι → CF (FreeGroup ι)) :
    FreeGroup ι →* (Multiplicative (CF (FreeGroup ι)) ⋊[action (FreeGroup ι)] FreeGroup ι) :=
  FreeGroup.lift (fun i => ⟨Multiplicative.ofAdd (h i), FreeGroup.of i⟩)

@[simp] theorem graph_right {ι : Type uι} (h : ι → CF (FreeGroup ι)) (g : FreeGroup ι) :
    (graph h g).right = g := by
  have hr : SemidirectProduct.rightHom.comp (graph h) = MonoidHom.id _ := by
    ext i
    simp [graph]
  exact DFunLike.congr_fun hr g

def cocycle {ι : Type uι} (h : ι → CF (FreeGroup ι)) (g : FreeGroup ι) : CF (FreeGroup ι) :=
  (graph h g).left.toAdd

@[simp] theorem cocycle_of {ι : Type uι} (h : ι → CF (FreeGroup ι)) (i : ι) :
    cocycle h (FreeGroup.of i) = h i := by
  simp [cocycle, graph]

@[simp] theorem cocycle_one {ι : Type uι} (h : ι → CF (FreeGroup ι)) : cocycle h 1 = 0 := by
  simp [cocycle]

theorem cocycle_mul {ι : Type uι} (h : ι → CF (FreeGroup ι)) (g b : FreeGroup ι) :
    cocycle h (g * b) = cocycle h g + shift g (cocycle h b) := by
  unfold cocycle
  rw [map_mul, SemidirectProduct.mul_left, graph_right]
  rfl

theorem cocycle_inv {ι : Type uι} (h : ι → CF (FreeGroup ι)) (g : FreeGroup ι) :
    cocycle h g⁻¹ = -shift g⁻¹ (cocycle h g) := by
  have he := cocycle_mul h g⁻¹ g
  simp only [inv_mul_cancel, cocycle_one] at he
  exact eq_neg_of_add_eq_zero_left he.symm

def traceDerivative {ι : Type uι} (h : ι → CF (FreeGroup ι)) (g : FreeGroup ι) : ℂ :=
  cocycle h g g⁻¹

theorem traceDerivative_conjugate {ι : Type uι} (h : ι → CF (FreeGroup ι))
    (a g : FreeGroup ι) :
    traceDerivative h (a * g * a⁻¹) = traceDerivative h g := by
  simp only [traceDerivative, cocycle_mul, cocycle_inv, shift_apply,
    Finsupp.add_apply, Finsupp.neg_apply, mul_inv_rev, inv_inv]
  simp only [mul_assoc, inv_mul_cancel_left, inv_mul_cancel, mul_one]
  ring

def CyclicConjugate {G : Type uG} [Group G] (c b : G) : Prop :=
  ∃ (a : G) (k : ℤ), b = a * c ^ k * a⁻¹

theorem CyclicConjugate.conj {G : Type uG} [Group G] {c b : G}
    (hb : CyclicConjugate c b) (g : G) : CyclicConjugate c (g * b * g⁻¹) := by
  obtain ⟨a, k, rfl⟩ := hb
  exact ⟨g * a, k, by simp [mul_assoc]⟩

theorem CyclicConjugate.inv {G : Type uG} [Group G] {c b : G}
    (hb : CyclicConjugate c b) : CyclicConjugate c b⁻¹ := by
  obtain ⟨a, k, rfl⟩ := hb
  exact ⟨a, -k, by simp [mul_assoc]⟩

def SupportedOn {G : Type uG} (P : G → Prop) (p : CF G) : Prop :=
  ∀ b, ¬P b → p b = 0

@[simp] theorem supported_zero {G : Type uG} (P : G → Prop) : SupportedOn P (0 : CF G) := by
  intro b hb
  rfl

theorem supported_add {G : Type uG} {P : G → Prop} {p q : CF G}
    (hp : SupportedOn P p) (hq : SupportedOn P q) : SupportedOn P (p + q) := by
  intro b hb
  simp [hp b hb, hq b hb]

theorem supported_neg {G : Type uG} {P : G → Prop} {p : CF G}
    (hp : SupportedOn P p) : SupportedOn P (-p) := by
  intro b hb
  simp [hp b hb]

theorem supported_shift {G : Type uG} [Group G] {c : G} {p : CF G}
    (hp : SupportedOn (CyclicConjugate c) p) (g : G) :
    SupportedOn (CyclicConjugate c) (shift g p) := by
  intro b hb
  apply hp
  intro h
  have := h.conj g
  apply hb
  simpa [mul_assoc] using this

end TraceCocycle
end FreeGroupFactorMain

namespace FreeGroupFactorMain.TraceCocycle

 theorem cocycle_supported {ι : Type uι} (h : ι → CF (FreeGroup ι)) (c : FreeGroup ι)
    (hh : ∀ i, SupportedOn (CyclicConjugate c) (h i)) (g : FreeGroup ι) :
    SupportedOn (CyclicConjugate c) (cocycle h g) := by
  induction g using FreeGroup.induction_on with
  | C1 => simp
  | of i => simpa using hh i
  | inv_of g hg => rw [cocycle_inv]; exact supported_neg (supported_shift hg _)
  | mul g b hg hb => rw [cocycle_mul]; exact supported_add hg (supported_shift hb _)

 theorem cocycle_pow_zero {ι : Type uι} (h : ι → CF (FreeGroup ι)) (c : FreeGroup ι)
    (hc : cocycle h c = 0) (k : ℕ) : cocycle h (c ^ k) = 0 := by
  induction k with
  | zero => simp
  | succ k ih => simp [pow_succ, cocycle_mul, ih, hc]

 theorem cocycle_zpow_zero {ι : Type uι} (h : ι → CF (FreeGroup ι)) (c : FreeGroup ι)
    (hc : cocycle h c = 0) (k : ℤ) : cocycle h (c ^ k) = 0 := by
  cases k with
  | ofNat k => simpa using cocycle_pow_zero h c hc k
  | negSucc k => simp [zpow_negSucc, cocycle_inv, cocycle_pow_zero h c hc]

 theorem universalGroupTraceIdentity {ι : Type uι} (h : ι → CF (FreeGroup ι)) (c : ι)
    (hh : ∀ i, SupportedOn (CyclicConjugate (FreeGroup.of c)) (h i))
    (hc : h c = 0) (g : FreeGroup ι) : traceDerivative h g = 0 := by
  classical
  by_cases hg : CyclicConjugate (FreeGroup.of c) g
  · obtain ⟨a, k, rfl⟩ := hg
    rw [traceDerivative_conjugate, traceDerivative,
      cocycle_zpow_zero h _ (by simpa using hc)]
    rfl
  · apply cocycle_supported h (FreeGroup.of c) hh g
    intro hginv
    exact hg (by simpa using hginv.inv)

def rightShift {G : Type uG} [Group G] (g : G) : CF G ≃ₗ[ℂ] CF G :=
  Finsupp.domLCongr (Equiv.mulRight g)

@[simp] theorem rightShift_apply {G : Type uG} [Group G] (g : G) (p : CF G) (b : G) :
    rightShift g p b = p (b * g⁻¹) := rfl

def polynomialDerivative {ι : Type uι} (h : ι → CF (FreeGroup ι)) :
    CF (FreeGroup ι) →ₗ[ℂ] CF (FreeGroup ι) :=
  Finsupp.linearCombination ℂ (fun g => rightShift g (cocycle h g))

@[simp] theorem polynomialDerivative_single {ι : Type uι} (h : ι → CF (FreeGroup ι))
    (g : FreeGroup ι) (a : ℂ) :
    polynomialDerivative h (Finsupp.single g a) = a • rightShift g (cocycle h g) := by
  simp [polynomialDerivative]

 theorem polynomialDerivative_trace_zero {ι : Type uι} (h : ι → CF (FreeGroup ι)) (c : ι)
    (hh : ∀ i, SupportedOn (CyclicConjugate (FreeGroup.of c)) (h i))
    (hc : h c = 0) (p : CF (FreeGroup ι)) : (polynomialDerivative h p) 1 = 0 := by
  induction p using Finsupp.induction_linear with
  | zero => simp
  | add p q hp hq => simp [map_add, hp, hq]
  | single g a =>
    simp only [polynomialDerivative_single, Finsupp.smul_apply, smul_eq_mul,
      rightShift_apply, one_mul]
    change a * traceDerivative h g = 0
    rw [universalGroupTraceIdentity h c hh hc, mul_zero]

def algebraDerivative {ι : Type uι} (h : ι → CF (FreeGroup ι)) :
    MonoidAlgebra ℂ (FreeGroup ι) →ₗ[ℂ] MonoidAlgebra ℂ (FreeGroup ι) :=
  (MonoidAlgebra.coeffLinearEquiv ℂ).symm.toLinearMap ∘ₗ
    polynomialDerivative h ∘ₗ (MonoidAlgebra.coeffLinearEquiv ℂ).toLinearMap

@[simp] theorem algebraDerivative_coeff {ι : Type uι} (h : ι → CF (FreeGroup ι))
    (p : MonoidAlgebra ℂ (FreeGroup ι)) :
    (algebraDerivative h p).coeff = polynomialDerivative h p.coeff := rfl

@[simp] theorem algebraDerivative_of_coeff {ι : Type uι} (h : ι → CF (FreeGroup ι))
    (g : FreeGroup ι) (b : FreeGroup ι) :
    (algebraDerivative h (MonoidAlgebra.of ℂ (FreeGroup ι) g)).coeff b =
      cocycle h g (b * g⁻¹) := by
  simp [MonoidAlgebra.of_apply]

theorem algebraDerivative_mul_of {ι : Type uι} (h : ι → CF (FreeGroup ι))
    (g b : FreeGroup ι) :
    algebraDerivative h (MonoidAlgebra.of ℂ (FreeGroup ι) g *
      MonoidAlgebra.of ℂ (FreeGroup ι) b) =
      algebraDerivative h (MonoidAlgebra.of ℂ (FreeGroup ι) g) *
        MonoidAlgebra.of ℂ (FreeGroup ι) b +
      MonoidAlgebra.of ℂ (FreeGroup ι) g *
        algebraDerivative h (MonoidAlgebra.of ℂ (FreeGroup ι) b) := by
  rw [← map_mul]
  ext x
  simp [MonoidAlgebra.of_apply, cocycle_mul, mul_assoc]

theorem algebraDerivative_mul {ι : Type uι} (h : ι → CF (FreeGroup ι))
    (p q : MonoidAlgebra ℂ (FreeGroup ι)) :
    algebraDerivative h (p * q) = algebraDerivative h p * q + p * algebraDerivative h q := by
  induction p using MonoidAlgebra.induction_on with
  | of g =>
    induction q using MonoidAlgebra.induction_on with
    | of b => exact algebraDerivative_mul_of h g b
    | add q₁ q₂ ih₁ ih₂ => simp only [mul_add, map_add, ih₁, ih₂]; abel
    | smul r q ih => simp only [mul_smul_comm, map_smul, ih, smul_add]
  | add p₁ p₂ ih₁ ih₂ => simp only [add_mul, map_add, ih₁, ih₂]; abel
  | smul r p ih => simp only [smul_mul_assoc, map_smul, ih, smul_add]

def laurent {G : Type uG} [Group G] (c : G) (l : ℤ →₀ ℂ) : CF G :=
  Finsupp.linearCombination ℂ (fun k => Finsupp.single (c ^ k) 1) l

theorem supported_smul {G : Type uG} {P : G → Prop} {p : CF G}
    (hp : SupportedOn P p) (a : ℂ) : SupportedOn P (a • p) := by
  intro b hb
  simp [hp b hb]

theorem laurent_supported {G : Type uG} [Group G] (c : G) (l : ℤ →₀ ℂ) :
    SupportedOn (CyclicConjugate c) (laurent c l) := by
  classical
  induction l using Finsupp.induction_linear with
  | zero => simp [laurent]
  | add p q hp hq => simpa only [laurent, map_add] using supported_add hp hq
  | single k a =>
    simp only [laurent, Finsupp.linearCombination_single]
    apply supported_smul
    intro b hb
    apply Finsupp.single_eq_of_ne
    intro heq
    apply hb
    exact ⟨1, k, by simpa using heq⟩

def fieldCoefficients {ι : Type uι} (h : ι → FreeGroup ι →₀ ℝ) (l : ℤ →₀ ℂ) :
    Option ι → CF (FreeGroup (Option ι))
  | none => 0
  | some i => (h i).sum fun g a => ((a : ℂ) * Complex.I) •
      shift (FreeGroup.map Option.some g) (laurent (FreeGroup.of none) l)

theorem fieldCoefficients_supported {ι : Type uι} (h : ι → FreeGroup ι →₀ ℝ)
    (l : ℤ →₀ ℂ) (i : Option ι) :
    SupportedOn (CyclicConjugate (FreeGroup.of none)) (fieldCoefficients h l i) := by
  classical
  cases i with
  | none => exact supported_zero _
  | some i =>
    intro b hb
    simp only [fieldCoefficients, Finsupp.sum, Finsupp.finsetSum_apply]
    apply Finset.sum_eq_zero
    intro g hg
    exact supported_smul (supported_shift (laurent_supported _ _) _) _ b hb

theorem sourceLaurentTraceIdentity {ι : Type uι} (h : ι → FreeGroup ι →₀ ℝ)
    (l : ℤ →₀ ℂ) (p : MonoidAlgebra ℂ (FreeGroup (Option ι))) (r : ℕ) :
    ((algebraDerivative (fieldCoefficients h l))^[r + 1] p).coeff 1 = 0 := by
  rw [Function.iterate_succ_apply', algebraDerivative_coeff]
  exact polynomialDerivative_trace_zero _ none (fieldCoefficients_supported h l) rfl _

end FreeGroupFactorMain.TraceCocycle

namespace FreeGroupFactorMain
namespace AlgebraPolynomial
open NCPolynomial

def signed {ι : Type uι} (ib : ι × Bool) : FreeGroup ι :=
  if ib.2 then FreeGroup.of ib.1 else (FreeGroup.of ib.1)⁻¹

def wordExpr {ι : Type uι} : List (ι × Bool) → Expr (ι × Bool)
  | [] => .scalar 1
  | a :: w => .mul (.gen a) (wordExpr w)

theorem eval_wordExpr {ι : Type uι} {A : Type uA} [Semiring A] [Algebra ℂ A]
    (ρ : FreeGroup ι →* A) (w : List (ι × Bool)) :
    eval (fun ib => ρ (signed ib)) (wordExpr w) = ρ (FreeGroup.mk w) := by
  induction w with
  | nil => simp [wordExpr, eval, ← FreeGroup.one_eq_mk]
  | cons a w ih =>
    rcases a with ⟨i, b⟩
    change ρ (signed (i, b)) * eval (fun ib => ρ (signed ib)) (wordExpr w) = _
    rw [ih, ← map_mul]
    cases b <;> rfl

def groupExpr {ι : Type uι} [DecidableEq ι] (g : FreeGroup ι) : Expr (ι × Bool) :=
  wordExpr g.toWord

theorem eval_groupExpr {ι : Type uι} {A : Type uA} [DecidableEq ι] [Semiring A] [Algebra ℂ A]
    (ρ : FreeGroup ι →* A) (g : FreeGroup ι) :
    eval (fun ib => ρ (signed ib)) (groupExpr g) = ρ g := by
  rw [groupExpr, eval_wordExpr, FreeGroup.mk_toWord]

def sumExpr {ι : Type uι} : List (Expr ι) → Expr ι
  | [] => .scalar 0
  | p :: ps => .add p (sumExpr ps)

theorem eval_sumExpr {ι : Type uι} {A : Type uA} [Semiring A] [Algebra ℂ A]
    (X : ι → A) (ps : List (Expr ι)) :
    eval X (sumExpr ps) = (ps.map (eval X)).sum := by
  induction ps with
  | nil => simp [sumExpr, eval]
  | cons p ps ih => simp [sumExpr, eval, ih]

def encode {ι : Type uι} [DecidableEq ι] (p : MonoidAlgebra ℂ (FreeGroup ι)) :
    Expr (ι × Bool) :=
  sumExpr (p.coeff.support.toList.map fun g => .mul (.scalar (p.coeff g)) (groupExpr g))

theorem eval_encode {ι : Type uι} [DecidableEq ι] (p : MonoidAlgebra ℂ (FreeGroup ι)) :
    eval (fun ib => MonoidAlgebra.of ℂ (FreeGroup ι) (signed ib)) (encode p) = p := by
  classical
  rw [encode, eval_sumExpr, List.map_map]
  simp only [Function.comp_def, eval]
  simp_rw [eval_groupExpr]
  simp only [Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul,
    MonoidAlgebra.of_apply, MonoidAlgebra.smul_single, smul_eq_mul, mul_one]
  rw [Finset.sum_map_toList]
  simpa only [Finsupp.sum] using (MonoidAlgebra.sum_coeff_single p)

def encodedField {ι : Type uι} [DecidableEq ι]
    (h : ι → TraceCocycle.CF (FreeGroup ι)) (ib : ι × Bool) : Expr (ι × Bool) :=
  encode (TraceCocycle.algebraDerivative h (MonoidAlgebra.of ℂ (FreeGroup ι) (signed ib)))

theorem algebraDerivative_one {ι : Type uι} (h : ι → TraceCocycle.CF (FreeGroup ι)) :
    TraceCocycle.algebraDerivative h 1 = 0 := by
  have he := TraceCocycle.algebraDerivative_mul h 1 1
  simp only [one_mul, mul_one] at he
  exact (add_eq_left.mp he.symm)

theorem eval_delta_encoded {ι : Type uι} [DecidableEq ι]
    (h : ι → TraceCocycle.CF (FreeGroup ι)) (p : Expr (ι × Bool)) :
    eval (fun ib => MonoidAlgebra.of ℂ (FreeGroup ι) (signed ib))
      (delta (encodedField h) p) =
    TraceCocycle.algebraDerivative h
      (eval (fun ib => MonoidAlgebra.of ℂ (FreeGroup ι) (signed ib)) p) := by
  induction p with
  | scalar c =>
    simp only [delta, eval, Algebra.algebraMap_eq_smul_one, map_smul,
      algebraDerivative_one, smul_zero, zero_smul]
  | gen ib => exact eval_encode _
  | add p q hp hq => simp only [delta, eval, hp, hq, map_add]
  | mul p q hp hq => simp only [delta, eval, hp, hq, TraceCocycle.algebraDerivative_mul]

theorem map_eval {ι : Type uι} {A : Type uA} {B : Type uB} [Semiring A] [Semiring B]
    [Algebra ℂ A] [Algebra ℂ B] (φ : A →ₐ[ℂ] B) (X : ι → A) (p : Expr ι) :
    φ (eval X p) = eval (fun i => φ (X i)) p := by
  induction p with
  | scalar c => exact φ.commutes c
  | gen i => rfl
  | add p q hp hq => simp only [eval, map_add, hp, hq]
  | mul p q hp hq => simp only [eval, map_mul, hp, hq]

theorem encoded_initial_trace {ι : Type uι} [DecidableEq ι]
    (h : ι → FreeGroup ι →₀ ℝ) (l : ℤ →₀ ℂ) (p : Expr ((Option ι) × Bool)) :
    (eval (fun ib => MonoidAlgebra.of ℂ (FreeGroup (Option ι)) (signed ib))
      (delta (encodedField (TraceCocycle.fieldCoefficients h l)) p)).coeff 1 = 0 := by
  rw [eval_delta_encoded]
  exact TraceCocycle.sourceLaurentTraceIdentity h l _ 0

end AlgebraPolynomial
end FreeGroupFactorMain

end

end OAI
end M_TraceCocycle

-- ===== module OAI.Analysis.FreeGroupFactor.UnitaryEvaluation =====
section M_UnitaryEvaluation
namespace OAI

noncomputable section

universe uA uG uι

open Set Metric
open scoped NNReal Topology BigOperators ContDiff

namespace FreeGroupFactorMain
namespace UnitaryEvaluation
variable {A : Type uA} [CStarAlgebra A]
variable {ι : Type uι}

def wordHom (U : ι → unitary A) : FreeGroup ι →* A :=
  (unitary A).subtype.comp (FreeGroup.lift U)

@[simp] theorem wordHom_of (U : ι → unitary A) (i : ι) :
    wordHom U (FreeGroup.of i) = (U i : A) := by
  simp [wordHom]

@[simp] theorem wordHom_inv (U : ι → unitary A) (g : FreeGroup ι) :
    wordHom U g⁻¹ = star (wordHom U g) := by
  change ((FreeGroup.lift U g⁻¹ : unitary A) : A) = _
  rw [map_inv]
  rfl

theorem wordHom_word [DecidableEq ι]
    (U : ι → unitary A) (g : FreeGroup ι) :
    wordHom U g = PolynomialFlow.word g (fun i => (U i : A)) := by
  conv_lhs => rw [← FreeGroup.mk_toWord (x := g)]
  change ((FreeGroup.lift U (FreeGroup.mk g.toWord) : unitary A) : A) = _
  rw [FreeGroup.lift_mk]
  rw [Submonoid.coe_list_prod]
  simp only [List.map_map, Function.comp_def]
  unfold PolynomialFlow.word PolynomialFlow.wordList
  apply congrArg List.prod
  apply List.map_congr_left
  intro ib _
  rcases ib with ⟨i, b⟩
  cases b <;> rfl

def algebraHom (U : ι → unitary A) : MonoidAlgebra ℂ (FreeGroup ι) →ₐ[ℂ] A :=
  MonoidAlgebra.lift ℂ A (FreeGroup ι) (wordHom U)

@[simp] theorem algebraHom_of (U : ι → unitary A) (g : FreeGroup ι) :
    algebraHom U (MonoidAlgebra.of ℂ (FreeGroup ι) g) = wordHom U g := by
  simp [algebraHom]

@[simp] theorem eval_encode [DecidableEq ι]
    (U : ι → unitary A) (p : MonoidAlgebra ℂ (FreeGroup ι)) :
    NCPolynomial.eval (fun ib => wordHom U (AlgebraPolynomial.signed ib))
      (AlgebraPolynomial.encode p) = algebraHom U p := by
  calc
    _ = algebraHom U (NCPolynomial.eval
        (fun ib => MonoidAlgebra.of ℂ (FreeGroup ι) (AlgebraPolynomial.signed ib))
        (AlgebraPolynomial.encode p)) := by
      rw [AlgebraPolynomial.map_eval]
      congr 1
      funext ib
      exact (algebraHom_of U _).symm
    _ = algebraHom U p := by rw [AlgebraPolynomial.eval_encode]

def coefficientHom {G : Type uG} (ρ : G → A) : (G →₀ ℂ) →ₗ[ℂ] A :=
  Finsupp.linearCombination ℂ ρ

@[simp] theorem zz13 {G : Type uG} (ρ : G → A) (g : G) (c : ℂ) :
    coefficientHom ρ (Finsupp.single g c) = c • ρ g := by
  exact Finsupp.linearCombination_single _ _ _

theorem algebraHom_ofCoeff (U : ι → unitary A) (p : FreeGroup ι →₀ ℂ) :
    algebraHom U (MonoidAlgebra.ofCoeff p) = coefficientHom (wordHom U) p := by
  simp [algebraHom, MonoidAlgebra.lift_apply, coefficientHom, Finsupp.linearCombination_apply]

theorem coefficientHom_shift {G : Type uG} [Group G] (ρ : G →* A)
    (g : G) (p : G →₀ ℂ) :
    coefficientHom ρ (TraceCocycle.shift g p) =
      ρ g * coefficientHom ρ p * ρ g⁻¹ := by
  induction p using Finsupp.induction_linear with
  | zero => simp
  | add p q hp hq => simp [map_add, hp, hq, mul_add, add_mul]
  | single b c =>
    have hs : TraceCocycle.shift g (Finsupp.single b c) =
        Finsupp.single (g * b * g⁻¹) c := by
      simp only [TraceCocycle.shift, Finsupp.domCongr_apply,
        Finsupp.equivMapDomain_eq_mapDomain, Finsupp.mapDomain_single]
      rfl
    rw [hs, zz13, zz13]
    simp only [map_mul, smul_mul_assoc, mul_smul_comm]

theorem derivative_of (h : ι → TraceCocycle.CF (FreeGroup ι)) (g : FreeGroup ι) :
    TraceCocycle.algebraDerivative h (MonoidAlgebra.of ℂ (FreeGroup ι) g) =
      MonoidAlgebra.ofCoeff (TraceCocycle.cocycle h g) *
        MonoidAlgebra.of ℂ (FreeGroup ι) g := by
  ext b
  simp [MonoidAlgebra.of_apply]

theorem eval_derivative_of (U : ι → unitary A)
    (h : ι → TraceCocycle.CF (FreeGroup ι)) (g : FreeGroup ι) :
    algebraHom U (TraceCocycle.algebraDerivative h (MonoidAlgebra.of ℂ (FreeGroup ι) g)) =
      coefficientHom (wordHom U) (TraceCocycle.cocycle h g) * wordHom U g := by
  rw [derivative_of, map_mul, algebraHom_ofCoeff, algebraHom_of]

theorem eval_encodedField_pos [DecidableEq ι] (U : ι → unitary A)
    (h : ι → TraceCocycle.CF (FreeGroup ι)) (i : ι) :
    NCPolynomial.eval (fun ib => wordHom U (AlgebraPolynomial.signed ib))
      (AlgebraPolynomial.encodedField h (i, true)) =
      coefficientHom (wordHom U) (h i) * (U i : A) := by
  rw [AlgebraPolynomial.encodedField, eval_encode, eval_derivative_of]
  simp only [AlgebraPolynomial.signed, ↓reduceIte, TraceCocycle.cocycle_of, wordHom_of]

theorem eval_encodedField_neg [DecidableEq ι] (U : ι → unitary A)
    (h : ι → TraceCocycle.CF (FreeGroup ι)) (i : ι) :
    NCPolynomial.eval (fun ib => wordHom U (AlgebraPolynomial.signed ib))
      (AlgebraPolynomial.encodedField h (i, false)) =
      -(star (U i : A) * coefficientHom (wordHom U) (h i)) := by
  rw [AlgebraPolynomial.encodedField, eval_encode, eval_derivative_of]
  simp only [AlgebraPolynomial.signed, Bool.false_eq_true, ↓reduceIte,
    TraceCocycle.cocycle_inv, TraceCocycle.cocycle_of, map_neg, coefficientHom_shift,
    wordHom_inv, inv_inv, wordHom_of, neg_mul]
  rw [mul_assoc, mul_assoc, (U i).property.2, mul_one]

end UnitaryEvaluation
end FreeGroupFactorMain

namespace FreeGroupFactorMain.UnitaryEvaluation
variable {A : Type uA} [CStarAlgebra A] {ι : Type uι}

def extendUnitary (U : ι → unitary A) (C : unitary A) : Option ι → unitary A :=
  fun o => o.elim C U

def laurentValue (C : unitary A) (l : ℤ →₀ ℂ) : A :=
  coefficientHom (fun k : ℤ => ((C ^ k : unitary A) : A)) l

@[simp] theorem wordHom_extend (U : ι → unitary A) (C : unitary A) (g : FreeGroup ι) :
    wordHom (extendUnitary U C) (FreeGroup.map Option.some g) = wordHom U g := by
  have he : (wordHom (extendUnitary U C)).comp (FreeGroup.map Option.some) = wordHom U := by
    apply FreeGroup.ext_hom
    intro i
    simp [extendUnitary]
  exact DFunLike.congr_fun he g

@[simp] theorem coefficientHom_laurent (U : ι → unitary A) (C : unitary A) (l : ℤ →₀ ℂ) :
    coefficientHom (wordHom (extendUnitary U C))
      (TraceCocycle.laurent (FreeGroup.of none) l) = laurentValue C l := by
  induction l using Finsupp.induction_linear with
  | zero => simp [TraceCocycle.laurent, laurentValue]
  | add p q hp hq => simpa [TraceCocycle.laurent, laurentValue, map_add] using congrArg₂ (· + ·) hp hq
  | single k c =>
    simp only [TraceCocycle.laurent, Finsupp.linearCombination_single, map_smul,
      zz13, one_smul, laurentValue]
    congr 1
    change ((FreeGroup.lift (extendUnitary U C) (FreeGroup.of none ^ k) : unitary A) : A) = _
    rw [map_zpow, FreeGroup.lift_apply_of]
    rfl

 theorem zz0g [DecidableEq ι]
    (U : ι → unitary A) (C : unitary A) (h : ι → FreeGroup ι →₀ ℝ)
    (l : ℤ →₀ ℂ) (i : ι) :
    coefficientHom (wordHom (extendUnitary U C)) (TraceCocycle.fieldCoefficients h l (some i)) =
      Complex.I • PolynomialFlow.hamiltonian (laurentValue C l) (h i) (fun j => (U j : A)) := by
  classical
  simp only [TraceCocycle.fieldCoefficients, PolynomialFlow.hamiltonian, Finsupp.sum,
    map_sum, map_smul, coefficientHom_shift, coefficientHom_laurent,
    wordHom_inv, wordHom_extend, Finset.smul_sum]
  simp only [wordHom_word]
  apply Finset.sum_congr rfl
  intro g hg
  rw [smul_smul, mul_comm]

def signedTrajectory (X : ℝ → ι → A) (hU : ∀ t j, X t j ∈ unitary A)
    (C : unitary A) (t : ℝ) (ib : Option ι × Bool) : A :=
  wordHom (extendUnitary (fun j => ⟨X t j, hU t j⟩) C) (AlgebraPolynomial.signed ib)

 theorem zz1g (X : ℝ → ι → A) (hU : ∀ t j, X t j ∈ unitary A)
    (C : unitary A) (t : ℝ) (i : ι) :
    signedTrajectory X hU C t (some i, true) = X t i := by
  simp [signedTrajectory, AlgebraPolynomial.signed, extendUnitary]

 theorem zz1h (X : ℝ → ι → A) (hU : ∀ t j, X t j ∈ unitary A)
    (C : unitary A) (t : ℝ) (i : ι) :
    signedTrajectory X hU C t (some i, false) = star (X t i) := by
  simp [signedTrajectory, AlgebraPolynomial.signed, extendUnitary]

 theorem zz1i (X : ℝ → ι → A) (hU : ∀ t j, X t j ∈ unitary A)
    (C : unitary A) (t : ℝ) :
    signedTrajectory X hU C t (none, true) = C := by
  simp [signedTrajectory, AlgebraPolynomial.signed, extendUnitary]

 theorem zz1j (X : ℝ → ι → A) (hU : ∀ t j, X t j ∈ unitary A)
    (C : unitary A) (t : ℝ) :
    signedTrajectory X hU C t (none, false) = star (C : A) := by
  simp [signedTrajectory, AlgebraPolynomial.signed, extendUnitary]

 theorem signedTrajectory_ode [Fintype ι] [DecidableEq ι]
    (C : unitary A) (h : ι → FreeGroup ι →₀ ℝ) (l : ℤ →₀ ℂ)
    (hS : IsSelfAdjoint (laurentValue C l))
    (X : ℝ → ι → A) (hU : ∀ t j, X t j ∈ unitary A)
    (hX : ∀ t, HasDerivAt X (PolynomialFlow.field (laurentValue C l) h (X t)) t)
    (t : ℝ) (ib : Option ι × Bool) :
    HasDerivAt (fun s => signedTrajectory X hU C s ib)
      (NCPolynomial.eval (signedTrajectory X hU C t)
        (AlgebraPolynomial.encodedField (TraceCocycle.fieldCoefficients h l) ib)) t := by
  have hpos (j : Option ι) : NCPolynomial.eval (signedTrajectory X hU C t)
      (AlgebraPolynomial.encodedField (TraceCocycle.fieldCoefficients h l) (j,true)) =
      coefficientHom (wordHom (extendUnitary (fun j => ⟨X t j, hU t j⟩) C))
        (TraceCocycle.fieldCoefficients h l j) *
        (extendUnitary (fun j => ⟨X t j,hU t j⟩) C j : A) :=
    eval_encodedField_pos _ _ _
  have hneg (j : Option ι) : NCPolynomial.eval (signedTrajectory X hU C t)
      (AlgebraPolynomial.encodedField (TraceCocycle.fieldCoefficients h l) (j,false)) =
      -(star (extendUnitary (fun j => ⟨X t j,hU t j⟩) C j : A) *
        coefficientHom (wordHom (extendUnitary (fun j => ⟨X t j, hU t j⟩) C))
          (TraceCocycle.fieldCoefficients h l j)) :=
    eval_encodedField_neg _ _ _
  rcases ib with ⟨i,b⟩
  cases i with
  | none =>
    cases b
    · rw [hneg]
      simp only [TraceCocycle.fieldCoefficients, map_zero, mul_zero, neg_zero]
      simpa only [zz1j] using hasDerivAt_const t (star (C : A))
    · rw [hpos]
      simp only [TraceCocycle.fieldCoefficients, map_zero, zero_mul]
      simpa only [zz1i] using hasDerivAt_const t (C : A)
  | some i =>
    have hi := hasDerivAt_pi.mp (hX t) i
    cases b
    · rw [hneg, zz0g]
      have hs := hi.star
      have he : star (PolynomialFlow.field (laurentValue C l) h (X t) i) =
          -(star (X t i) * (Complex.I • PolynomialFlow.hamiltonian (laurentValue C l) (h i) (X t))) := by
        simp only [PolynomialFlow.field, star_smul, star_mul, Complex.star_def,
          Complex.conj_I, (PolynomialFlow.zz0q _ hS _ _).star_eq,
          neg_smul, mul_smul_comm]
      rw [he] at hs
      simpa only [zz1h, extendUnitary, Option.elim_some] using hs
    · rw [hpos, zz0g]
      simpa only [zz1g, extendUnitary, Option.elim_some,
        PolynomialFlow.field, smul_mul_assoc] using hi

end FreeGroupFactorMain.UnitaryEvaluation

end

end OAI
end M_UnitaryEvaluation

-- ===== module OAI.Analysis.FreeGroupFactor.Taylor =====
section M_Taylor
namespace OAI

noncomputable section

universe uA uι

open Set Metric Filter
open scoped NNReal Topology BigOperators ContDiff

open scoped Topology ContDiff
open Set Filter
namespace FreeGroupFactorMain

theorem flat_local_of_factorial_bound (f : ℝ → ℝ) (hf : ContDiff ℝ ∞ f)
    (B c : ℝ) (_hB : 0 ≤ B) (hc : 0 < c)
    (hbound : ∀ r t, |iteratedDeriv r f t| ≤ B * c ^ r * (r.factorial : ℝ))
    (a : ℝ) (ha : ∀ r, iteratedDeriv (r + 1) f a = 0)
    (x : ℝ) (hx : c * |x - a| < 1) : f x = f a := by
  by_cases hax : a = x
  · simp [hax]
  have htaylor (n : ℕ) : taylorWithinEval f n (uIcc a x) a x = f a := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [taylorWithinEval_succ, ih,
        iteratedDerivWithin_eq_iteratedDeriv (uniqueDiffOn_uIcc hax)
          ((hf.of_le (by exact_mod_cast (le_top : ((n + 1 : ℕ) : ℕ∞) ≤ ⊤))).contDiffAt)
          (left_mem_uIcc), ha n]
      simp
  have hest (n : ℕ) : |f x - f a| ≤ B * (c * |x - a|) ^ (n + 1) := by
    obtain ⟨y, _, hy⟩ := taylor_mean_remainder_lagrange_iteratedDeriv hax
      ((hf.of_le (by exact_mod_cast (le_top : ((n + 1 : ℕ) : ℕ∞) ≤ ⊤))).contDiffOn)
    rw [htaylor] at hy
    have hfpos : (0 : ℝ) < ((n + 1).factorial : ℝ) := by positivity
    calc
      |f x - f a| = |iteratedDeriv (n + 1) f y| * |x - a| ^ (n + 1) /
          ((n + 1).factorial : ℝ) := by rw [hy, abs_div, abs_mul, abs_pow, abs_of_pos hfpos]
      _ ≤ (B * c ^ (n + 1) * ((n + 1).factorial : ℝ)) * |x - a| ^ (n + 1) /
          ((n + 1).factorial : ℝ) := by gcongr; exact hbound _ _
      _ = B * (c * |x - a|) ^ (n + 1) := by rw [mul_pow]; field_simp
  have hlim : Tendsto (fun n : ℕ => B * (c * |x - a|) ^ (n + 1)) atTop (nhds 0) := by
    have hp := (tendsto_pow_atTop_nhds_zero_of_lt_one (mul_nonneg hc.le (abs_nonneg _)) hx)
    simpa using (hp.comp (tendsto_add_atTop_nat 1)).const_mul B
  have hz : |f x - f a| ≤ 0 := ge_of_tendsto hlim (Eventually.of_forall hest)
  exact sub_eq_zero.mp (abs_nonpos_iff.mp hz)

theorem flat_global_of_factorial_bound (f : ℝ → ℝ) (hf : ContDiff ℝ ∞ f)
    (B c : ℝ) (hB : 0 ≤ B) (hc : 0 < c)
    (hbound : ∀ r t, |iteratedDeriv r f t| ≤ B * c ^ r * (r.factorial : ℝ))
    (ha : ∀ r, iteratedDeriv (r + 1) f 0 = 0) (x : ℝ) : f x = f 0 := by
  let Z : Set ℝ := {a | ∀ r, iteratedDeriv (r + 1) f a = 0}
  have hclosed : IsClosed Z := by
    change IsClosed {a | ∀ r, iteratedDeriv (r + 1) f a = 0}
    simp only [ofPred_forall]
    apply isClosed_iInter
    intro r
    exact isClosed_eq (hf.continuous_iteratedDeriv (r + 1) (by exact_mod_cast (le_top : ((r + 1 : ℕ) : ℕ∞) ≤ ⊤))) continuous_const
  have hopen : IsOpen Z := by
    apply isOpen_iff_mem_nhds.mpr
    intro a ha
    have hδ : 0 < c⁻¹ := inv_pos.mpr hc
    apply Filter.mem_of_superset (Metric.ball_mem_nhds a hδ)
    intro y hy
    have heq : f =ᶠ[nhds y] (fun _ => f a) := by
      filter_upwards [Metric.isOpen_ball.mem_nhds hy] with z hz
      apply flat_local_of_factorial_bound f hf B c hB hc hbound a ha z
      rw [Metric.mem_ball, Real.dist_eq] at hz
      have := mul_lt_mul_of_pos_left hz hc
      simpa [ne_of_gt hc] using this
    intro r
    rw [heq.iteratedDeriv_eq (r + 1)]
    simp [iteratedDeriv_const]
  have hall : Z = univ := (show IsClopen Z from ⟨hclosed, hopen⟩).eq_univ ⟨0, ha⟩
  have hderiv (a : ℝ) : deriv f a = 0 := by
    have hz : a ∈ Z := hall ▸ mem_univ a
    simpa using hz 0
  exact isOpen_univ.is_const_of_deriv_eq_zero isPreconnected_univ
    (fun a _ => ((hf.of_le (by simp : (1 : ℕ∞ω) ≤ ∞)).differentiable (by simp)).differentiableOn a (mem_univ a))
    (fun a _ => hderiv a) (mem_univ x) (mem_univ 0)

namespace NCPolynomial

theorem iteratedDeriv_moment {ι : Type uι} {A : Type uA} [NormedRing A] [NormedAlgebra ℂ A]
    (X : ℝ → ι → A) (V : ι → Expr ι) (L : A →L[ℝ] ℝ)
    (hX : ∀ t i, HasDerivAt (fun s => X s i) (eval (X t) (V i)) t)
    (p : Expr ι) (r : ℕ) :
    iteratedDeriv r (fun t => L (eval (X t) p)) =
      fun t => L (eval (X t) ((delta V)^[r] p)) := by
  induction r with
  | zero => rfl
  | succ r ih =>
    rw [iteratedDeriv_succ, ih]
    funext t
    rw [Function.iterate_succ_apply']
    convert! (L.hasFDerivAt.comp_hasDerivAt t (hasDerivAt_eval X V t (hX t) ((delta V)^[r] p))).deriv using 1

theorem polynomial_moments {ι : Type uι} {A : Type uA} [NormedRing A] [NormedAlgebra ℂ A]
    [NormOneClass A] (X : ℝ → ι → A) (V : ι → Expr ι) (L : A →L[ℝ] ℝ)
    (hsmooth : ∀ i, ContDiff ℝ ∞ (fun t => X t i))
    (hX : ∀ t i, HasDerivAt (fun s => X s i) (eval (X t) (V i)) t)
    (R : ℝ) (hR : 1 ≤ R) (hbounded : ∀ t i, ‖X t i‖ ≤ R)
    (J : ℕ) (B : ℝ) (hB : 0 ≤ B)
    (hdeg : ∀ i, degree (V i) ≤ J + 1) (hmass : ∀ i, mass (V i) ≤ B)
    (htrace : ∀ p, L (eval (X 0) (delta V p)) = 0)
    (p : Expr ι) (t : ℝ) : L (eval (X t) p) = L (eval (X 0) p) := by
  let b := ‖L‖ * (mass p * R ^ degree p)
  let c := B * ((degree p : ℝ) + J) * R ^ J + 1
  have hR0 : 0 ≤ R := le_trans zero_le_one hR
  have hbase : 0 ≤ B * ((degree p : ℝ) + J) * R ^ J := by positivity
  have hb : 0 ≤ b := mul_nonneg (norm_nonneg _) (mul_nonneg (mass_nonneg _) (pow_nonneg hR0 _))
  have hc : 0 < c := by dsimp [c]; linarith
  apply flat_global_of_factorial_bound (fun t => L (eval (X t) p)) (L.contDiff.comp (smooth_eval X hsmooth p)) b c hb hc
  · intro r u
    rw [iteratedDeriv_moment X V L hX]
    calc
      |L (eval (X u) ((delta V)^[r] p))| ≤ ‖L‖ * ‖eval (X u) ((delta V)^[r] p)‖ :=
        L.le_opNorm _
      _ ≤ ‖L‖ * ((mass p * R ^ degree p) *
          (B * ((degree p : ℝ) + J) * R ^ J) ^ r * (r.factorial : ℝ)) := by
        gcongr
        exact norm_eval_iterate (X u) R hR (hbounded u) V J B hB hdeg hmass p r
      _ ≤ b * c ^ r * (r.factorial : ℝ) := by
        dsimp [b]
        calc
          _ = (‖L‖ * (mass p * R ^ degree p)) *
              (B * ((degree p : ℝ) + J) * R ^ J) ^ r * (r.factorial : ℝ) := by ring
          _ ≤ _ := by
            gcongr
            dsimp [c]; linarith
  · intro r
    rw [iteratedDeriv_moment X V L hX, Function.iterate_succ_apply']
    exact htrace _

end NCPolynomial
end FreeGroupFactorMain

end

end OAI
end M_Taylor

-- ===== module OAI.Analysis.FreeGroupFactor.Operators =====
section M_Operators
namespace OAI

noncomputable section

universe uG uH

open Set Metric Filter
open scoped NNReal Topology BigOperators ContDiff

namespace FreeGroupFactorMain

open scoped ENNReal

def hilbertReindex {G : Type uG} {H : Type uH} (e : G ≃ H) :
    GroupHilbert G ≃ₗᵢ[ℂ] GroupHilbert H where
  toFun ξ := ⟨fun h => ξ (e.symm h), by
    apply memℓp_gen
    exact e.symm.summable_iff.mpr ((lp.memℓp ξ).summable (by norm_num))⟩
  invFun η := ⟨fun g => η (e g), by
    apply memℓp_gen
    exact e.summable_iff.mpr ((lp.memℓp η).summable (by norm_num))⟩
  left_inv ξ := by ext g; simp
  right_inv η := by ext h; simp
  map_add' ξ η := by rfl
  map_smul' c ξ := by rfl
  norm_map' ξ := by
    simp only [lp.norm_eq_tsum_rpow (by norm_num : 0 < (2 : ℝ≥0∞).toReal)]
    change (∑' h : H, ‖ξ (e.symm h)‖ ^ (2 : ℝ≥0∞).toReal) ^ (1 / (2 : ℝ≥0∞).toReal) =
      (∑' g : G, ‖ξ g‖ ^ (2 : ℝ≥0∞).toReal) ^ (1 / (2 : ℝ≥0∞).toReal)
    exact congrArg (fun t : ℝ => t ^ (1 / (2 : ℝ≥0∞).toReal))
      (e.symm.tsum_eq (fun g => ‖ξ g‖ ^ (2 : ℝ≥0∞).toReal))

@[simp] theorem hilbertReindex_apply {G : Type uG} {H : Type uH} (e : G ≃ H)
    (ξ : GroupHilbert G) (h : H) : hilbertReindex e ξ h = ξ (e.symm h) := rfl

def leftRegular {G : Type uG} [Group G] (g : G) : GroupOperator G :=
  (hilbertReindex (Equiv.mulLeft g)).toContinuousLinearEquiv.toContinuousLinearMap

@[simp] theorem zz19 {G : Type uG} [Group G] (g : G)
    (ξ : GroupHilbert G) (h : G) : leftRegular g ξ h = ξ (g⁻¹ * h) := rfl

@[simp] theorem leftRegular_one {G : Type uG} [Group G] :
    leftRegular (1 : G) = 1 := by
  ext ξ h
  simp

@[simp] theorem zz14 {G : Type uG} [Group G] (g h : G) :
    leftRegular (g * h) = leftRegular g * leftRegular h := by
  ext ξ b
  simp [mul_assoc]

theorem zz0f {G : Type uG} [Group G] (g : G) :
    leftRegular g ∈ leftTranslations G := ⟨g, fun _ _ => rfl⟩

theorem zz09 (G : Type uG) [Group G] :
    leftTranslations G = Set.range (leftRegular (G := G)) := by
  ext T
  constructor
  · rintro ⟨g, hg⟩
    refine ⟨g, ?_⟩
    ext ξ h
    exact (hg ξ h).symm
  · rintro ⟨g, rfl⟩
    exact zz0f g

def groupVonNeumannBundled (G : Type uG) [Group G] : VonNeumannAlgebra (GroupHilbert G) where
  toStarSubalgebra := groupVonNeumann G
  centralizer_centralizer' := by
    change Set.centralizer (Set.centralizer (groupVonNeumann G : Set (GroupOperator G))) =
      (groupVonNeumann G : Set (GroupOperator G))
    simp only [groupVonNeumann, StarSubalgebra.coe_centralizer_centralizer,
      Set.centralizer_centralizer_centralizer]

@[simp] theorem zz08 {G : Type uG} [Group G] (g : G) :
    star (leftRegular g) = leftRegular g⁻¹ := by
  change star ((hilbertReindex (Equiv.mulLeft g)) : GroupOperator G) = _
  rw [LinearIsometryEquiv.star_eq_symm]
  ext ξ b
  change ξ (g * b) = ξ ((g⁻¹)⁻¹ * b)
  simp

def rightRegular {G : Type uG} [Group G] (g : G) : GroupOperator G :=
  (hilbertReindex (Equiv.mulRight g⁻¹)).toContinuousLinearEquiv.toContinuousLinearMap

@[simp] theorem zz06 {G : Type uG} [Group G] (g : G)
    (ξ : GroupHilbert G) (h : G) : rightRegular g ξ h = ξ (h * g) := by
  simp [rightRegular]

@[simp] theorem rightRegular_star {G : Type uG} [Group G] (g : G) :
    star (rightRegular g) = rightRegular g⁻¹ := by
  change star ((hilbertReindex (Equiv.mulRight g⁻¹)) : GroupOperator G) = _
  rw [LinearIsometryEquiv.star_eq_symm]
  ext ξ b
  change ξ (b * g⁻¹) = rightRegular g⁻¹ ξ b
  rw [zz06]

theorem left_right_commute {G : Type uG} [Group G] (g h : G) :
    leftRegular g * rightRegular h = rightRegular h * leftRegular g := by
  ext ξ b
  simp [mul_assoc]

theorem rightRegular_mem_commutant {G : Type uG} [Group G] (g : G) :
    rightRegular g ∈ StarSubalgebra.centralizer ℂ (leftTranslations G) := by
  rw [StarSubalgebra.mem_centralizer_iff, zz09]
  rintro _ ⟨h, rfl⟩
  exact ⟨left_right_commute h g, by simp only [zz08]; exact left_right_commute _ _⟩

theorem zz0e {G : Type uG} [Group G] (T : groupVonNeumann G) (g : G) :
    rightRegular g * (T : GroupOperator G) = (T : GroupOperator G) * rightRegular g :=
  ((StarSubalgebra.mem_centralizer_iff ℂ).mp T.property _ (rightRegular_mem_commutant g)).1

theorem zz01 {G : Type uG} [Group G] [DecidableEq G]
    (T : groupVonNeumann G) :
    canonicalTrace T = inner ℂ (lp.single 2 (1 : G) (1 : ℂ))
      ((T : GroupOperator G) (lp.single 2 (1 : G) (1 : ℂ))) := by
  classical
  simp only [canonicalTrace, lp.inner_single_left, RCLike.inner_apply, map_one, mul_one]
  apply congrArg (fun v : GroupHilbert G => ((T : GroupOperator G) v) 1)
  ext b
  simp [lp.single_apply, Pi.single_apply]

theorem canonicalTrace_star_mul {G : Type uG} [Group G] [DecidableEq G]
    (T : groupVonNeumann G) :
    canonicalTrace (star T * T) =
      (‖(T : GroupOperator G) (lp.single 2 (1 : G) (1 : ℂ))‖ ^ 2 : ℂ) := by
  rw [zz01]
  change inner ℂ (lp.single 2 (1 : G) (1 : ℂ))
    (star (T : GroupOperator G) ((T : GroupOperator G) (lp.single 2 (1 : G) (1 : ℂ)))) = _
  rw [ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.adjoint_inner_right]
  exact inner_self_eq_norm_sq_to_K _

def canonicalTraceLinear {G : Type uG} [Group G] : groupVonNeumann G →ₗ[ℂ] ℂ where
  toFun := canonicalTrace
  map_add' T U := by simp [canonicalTrace]
  map_smul' c T := by simp [canonicalTrace]

theorem zz0x {G : Type uG} [Group G] (T : groupVonNeumann G) :
    ‖canonicalTrace T‖ ≤ ‖T‖ := by
  classical
  rw [zz01]
  calc
    ‖inner ℂ (lp.single 2 (1 : G) (1 : ℂ))
        ((T : GroupOperator G) (lp.single 2 (1 : G) (1 : ℂ)))‖ ≤
        ‖lp.single (E := fun _ : G => ℂ) 2 (1 : G) (1 : ℂ)‖ *
        ‖(T : GroupOperator G) (lp.single 2 (1 : G) (1 : ℂ))‖ := norm_inner_le_norm _ _
    _ ≤ ‖lp.single (E := fun _ : G => ℂ) 2 (1 : G) (1 : ℂ)‖ *
        (‖(T : GroupOperator G)‖ * ‖lp.single (E := fun _ : G => ℂ) 2 (1 : G) (1 : ℂ)‖) := by
      gcongr
      exact (T : GroupOperator G).le_opNorm _
    _ = ‖T‖ := by simp

def canonicalTraceCLM {G : Type uG} [Group G] : groupVonNeumann G →L[ℂ] ℂ :=
  canonicalTraceLinear.mkContinuous 1 (fun T => by
    change ‖canonicalTrace T‖ ≤ 1 * ‖T‖
    simpa only [one_mul] using zz0x T)

@[simp] theorem canonicalTraceCLM_apply {G : Type uG} [Group G] (T : groupVonNeumann G) :
    canonicalTraceCLM T = canonicalTrace T := rfl

theorem zz0u {G : Type uG} [Group G] (g : G) :
    leftRegular g ∈ unitary (GroupOperator G) := by
  rw [Unitary.mem_iff]
  constructor <;> simp [← zz14, zz08, leftRegular_one]

theorem leftRegular_mem_groupVN {G : Type uG} [Group G] (g : G) :
    leftRegular g ∈ groupVonNeumann G := by
  rw [groupVonNeumann, StarSubalgebra.mem_centralizer_iff]
  intro S hS
  have hs := (StarSubalgebra.mem_centralizer_iff ℂ).mp hS
  constructor
  · exact (hs _ (by rw [zz09]; exact ⟨g, rfl⟩)).1.symm
  · have hh := congrArg star (hs _ (by rw [zz09]; exact ⟨g⁻¹, rfl⟩)).1
    simpa only [star_mul, zz08, inv_inv] using hh

def groupUnitary {G : Type uG} [Group G] (g : G) : groupVonNeumann G :=
  ⟨leftRegular g, leftRegular_mem_groupVN g⟩

@[simp] theorem zz02 {G : Type uG} [Group G] [DecidableEq G] (g : G) :
    canonicalTrace (groupUnitary g) = if g = 1 then 1 else 0 := by
  classical
  simp [canonicalTrace, groupUnitary, lp.single_apply, Pi.single_apply]

end FreeGroupFactorMain

end

end OAI
end M_Operators

-- ===== module OAI.Analysis.FreeGroupFactor.MomentFlow =====
section M_MomentFlow
namespace OAI

noncomputable section

universe uA uG uι

open Set Metric Filter
open scoped NNReal Topology BigOperators ContDiff

namespace FreeGroupFactorMain

instance groupVN_normedSpaceReal (G : Type uG) [Group G] :
    NormedSpace ℝ (groupVonNeumann G) :=
  NormedSpace.restrictScalars ℝ ℂ (groupVonNeumann G)

 instance groupHilbert_nontrivial (G : Type uG) [Group G] : Nontrivial (GroupHilbert G) := by
  classical
  apply nontrivial_of_ne (lp.single 2 (1 : G) (1 : ℂ)) 0
  intro he
  have hh := congrArg (fun x : GroupHilbert G => x 1) he
  simp at hh

 instance groupVN_normOneClass (G : Type uG) [Group G] : NormOneClass (groupVonNeumann G) where
  norm_one := by
    change ‖(1 : GroupOperator G)‖ = 1
    exact norm_one

 def groupUnitaryHom (G : Type uG) [Group G] : G →* groupVonNeumann G where
  toFun := groupUnitary
  map_one' := Subtype.ext (leftRegular_one)
  map_mul' g b := Subtype.ext (zz14 g b)

 def groupAlgebraEvaluation (G : Type uG) [Group G] :
    MonoidAlgebra ℂ G →ₐ[ℂ] groupVonNeumann G :=
  MonoidAlgebra.lift ℂ (groupVonNeumann G) G (groupUnitaryHom G)

 @[simp] theorem groupAlgebraEvaluation_of {G : Type uG} [Group G] (g : G) :
    groupAlgebraEvaluation G (MonoidAlgebra.of ℂ G g) = groupUnitary g := by
  simp [groupAlgebraEvaluation, groupUnitaryHom]

 theorem zz18 {G : Type uG} [Group G] [DecidableEq G]
    (p : MonoidAlgebra ℂ G) : canonicalTrace (groupAlgebraEvaluation G p) = p.coeff 1 := by
  induction p using MonoidAlgebra.induction_on with
  | of g =>
    rw [groupAlgebraEvaluation_of, zz02]
    simp only [MonoidAlgebra.of_apply, MonoidAlgebra.coeff_single, Finsupp.single_apply]
  | add p q hp hq =>
    change canonicalTraceCLM (groupAlgebraEvaluation G (p + q)) = _
    simp only [map_add, canonicalTraceCLM_apply, hp, hq, MonoidAlgebra.coeff_add,
      Finsupp.add_apply]
  | smul c p hp =>
    change canonicalTraceCLM (groupAlgebraEvaluation G (c • p)) = _
    simp only [map_smul, canonicalTraceCLM_apply, hp, MonoidAlgebra.coeff_smul,
      Finsupp.smul_apply]

 theorem canonicalTrace_eval {ι : Type uι} [DecidableEq ι]
    (p : NCPolynomial.Expr (ι × Bool)) :
    canonicalTrace (NCPolynomial.eval (fun ib => groupUnitary (AlgebraPolynomial.signed ib)) p) =
      (NCPolynomial.eval (fun ib => MonoidAlgebra.of ℂ (FreeGroup ι)
        (AlgebraPolynomial.signed ib)) p).coeff 1 := by
  rw [← zz18]
  congr 1
  rw [AlgebraPolynomial.map_eval]
  congr 1
  funext ib
  exact (groupAlgebraEvaluation_of _).symm

theorem source_laurent_moments {ι : Type uι} [Fintype ι] [DecidableEq ι]
    (h : ι → FreeGroup ι →₀ ℝ) (l : ℤ →₀ ℂ)
    (Y : ℝ → (Option ι × Bool) → groupVonNeumann (FreeGroup (Option ι)))
    (hY₀ : ∀ ib, Y 0 ib = groupUnitary (AlgebraPolynomial.signed ib))
    (hsmooth : ∀ ib, ContDiff ℝ ∞ (fun t => Y t ib))
    (hbounded : ∀ t ib, ‖Y t ib‖ ≤ 1)
    (hODE : ∀ t ib, HasDerivAt (fun s => Y s ib)
      (NCPolynomial.eval (Y t)
        (AlgebraPolynomial.encodedField (TraceCocycle.fieldCoefficients h l) ib)) t)
    (p : NCPolynomial.Expr (Option ι × Bool)) (t : ℝ) :
    canonicalTrace (NCPolynomial.eval (Y t) p) =
      canonicalTrace (NCPolynomial.eval (Y 0) p) := by
  classical
  let V := AlgebraPolynomial.encodedField (TraceCocycle.fieldCoefficients h l)
  let J := Finset.univ.sup (fun ib => NCPolynomial.degree (V ib))
  let B := ∑ ib, NCPolynomial.mass (V ib)
  have hB : 0 ≤ B := Finset.sum_nonneg fun _ _ => NCPolynomial.mass_nonneg _
  have hdeg (ib) : NCPolynomial.degree (V ib) ≤ J + 1 := by
    exact (Finset.le_sup (f := fun ib => NCPolynomial.degree (V ib))
      (Finset.mem_univ ib)).trans (Nat.le_succ _)
  have hmass (ib) : NCPolynomial.mass (V ib) ≤ B :=
    Finset.single_le_sum (fun i _ => NCPolynomial.mass_nonneg (V i)) (Finset.mem_univ ib)
  have hinitial (q) : canonicalTrace (NCPolynomial.eval (Y 0) (NCPolynomial.delta V q)) = 0 := by
    have hinit : Y 0 = fun ib => groupUnitary (AlgebraPolynomial.signed ib) := funext hY₀
    rw [hinit, canonicalTrace_eval]
    exact AlgebraPolynomial.encoded_initial_trace h l q
  have hreal (L : ℂ →L[ℝ] ℝ) :
      L (canonicalTrace (NCPolynomial.eval (Y t) p)) =
      L (canonicalTrace (NCPolynomial.eval (Y 0) p)) := by
    let Lt := L.comp ((canonicalTraceCLM (G := FreeGroup (Option ι))).restrictScalars ℝ)
    apply NCPolynomial.polynomial_moments Y V Lt hsmooth hODE 1 le_rfl hbounded
      J B hB hdeg hmass
    intro q
    change L (canonicalTrace (NCPolynomial.eval (Y 0) (NCPolynomial.delta V q))) = 0
    rw [hinitial, map_zero]
  exact Complex.ext (hreal Complex.reCLM) (hreal Complex.imCLM)

end FreeGroupFactorMain

namespace FreeGroupFactorMain.UnitaryEvaluation
open scoped ContDiff
variable {A : Type uA} [CStarAlgebra A] {ι : Type uι}
 theorem norm_signedTrajectory_le_one [Nontrivial A]
    (X : ℝ → ι → A) (hU : ∀ t j, X t j ∈ unitary A)
    (C : unitary A) (t : ℝ) (ib : Option ι × Bool) :
    ‖signedTrajectory X hU C t ib‖ ≤ 1 := by
  change ‖((FreeGroup.lift (extendUnitary (fun j => ⟨X t j, hU t j⟩) C)
    (AlgebraPolynomial.signed ib) : unitary A) : A)‖ ≤ 1
  exact (CStarRing.norm_of_mem_unitary (Subtype.property _)).le

 theorem smooth_signedTrajectory [Fintype ι]
    (X : ℝ → ι → A) (hU : ∀ t j, X t j ∈ unitary A)
    (C : unitary A) (hs : ContDiff ℝ ∞ X) (ib : Option ι × Bool) :
    ContDiff ℝ ∞ (fun t => signedTrajectory X hU C t ib) := by
  rcases ib with ⟨i,b⟩
  cases i with
  | none => cases b <;>
      simp only [zz1i, zz1j] <;> exact contDiff_const
  | some j => cases b
              · simp only [zz1h]
                exact (starL ℝ (A := A)).contDiff.comp ((contDiff_apply ℝ A j).comp hs)
              · simp only [zz1g]
                exact (contDiff_apply ℝ A j).comp hs
end FreeGroupFactorMain.UnitaryEvaluation

namespace FreeGroupFactorMain
open scoped ContDiff

 theorem zz0m {G : Type uG} [Group G] (g : G) :
    groupUnitary g ∈ unitary (groupVonNeumann G) := by
  rw [Unitary.mem_iff]
  constructor <;> apply Subtype.ext
  · exact (Unitary.mem_iff.mp (zz0u g)).1
  · exact (Unitary.mem_iff.mp (zz0u g)).2

 def generatorUnitary {ι : Type uι} (i : ι) : unitary (groupVonNeumann (FreeGroup ι)) :=
  ⟨groupUnitary (FreeGroup.of i), zz0m _⟩

 theorem zz0k {ι : Type uι} (g : FreeGroup ι) :
    UnitaryEvaluation.wordHom generatorUnitary g = groupUnitary g := by
  have he : UnitaryEvaluation.wordHom (generatorUnitary (ι := ι)) =
      groupUnitaryHom (FreeGroup ι) := by
    apply FreeGroup.ext_hom
    intro i
    rfl
  exact DFunLike.congr_fun he g

 theorem laurent_flow_moments {ι : Type uι} [Fintype ι] [DecidableEq ι]
    (h : ι → FreeGroup ι →₀ ℝ) (l : ℤ →₀ ℂ)
    (hS : IsSelfAdjoint (UnitaryEvaluation.laurentValue
      (generatorUnitary (none : Option ι)) l))
    (X : ℝ → ι → groupVonNeumann (FreeGroup (Option ι)))
    (hU : ∀ t j, X t j ∈ unitary (groupVonNeumann (FreeGroup (Option ι))))
    (hX₀ : X 0 = fun j => groupUnitary (FreeGroup.of (some j)))
    (hX : ∀ t, HasDerivAt X (PolynomialFlow.field
      (UnitaryEvaluation.laurentValue (generatorUnitary (none : Option ι)) l) h (X t)) t) :
    ∀ t (g : FreeGroup (Option ι)),
      canonicalTrace (UnitaryEvaluation.wordHom
        (UnitaryEvaluation.extendUnitary (fun j => ⟨X t j, hU t j⟩)
          (generatorUnitary none)) g) = if g = 1 then 1 else 0 := by
  classical
  let C : unitary (groupVonNeumann (FreeGroup (Option ι))) := generatorUnitary none
  let S := UnitaryEvaluation.laurentValue C l
  let Y := UnitaryEvaluation.signedTrajectory X hU C
  have hu0 : UnitaryEvaluation.extendUnitary (fun j => ⟨X 0 j, hU 0 j⟩) C =
      generatorUnitary := by
    funext i
    cases i with
    | none => rfl
    | some j => apply Subtype.ext; exact congrFun hX₀ j
  have hY₀ (ib) : Y 0 ib = groupUnitary (AlgebraPolynomial.signed ib) := by
    dsimp [Y, UnitaryEvaluation.signedTrajectory]
    rw [hu0, zz0k]
  have hsmooth (ib) : ContDiff ℝ ∞ (fun t => Y t ib) :=
    UnitaryEvaluation.smooth_signedTrajectory X hU C
      (PolynomialFlow.smooth_solution S h X hX) ib
  have hbounded (t ib) : ‖Y t ib‖ ≤ 1 :=
    UnitaryEvaluation.norm_signedTrajectory_le_one X hU C t ib
  intro t g
  let p := AlgebraPolynomial.encode (MonoidAlgebra.of ℂ (FreeGroup (Option ι)) g)
  have hmoment := source_laurent_moments h l Y hY₀ hsmooth hbounded
    (UnitaryEvaluation.signedTrajectory_ode C h l hS X hU hX) p t
  have he (s) : NCPolynomial.eval (Y s) p =
      UnitaryEvaluation.wordHom
        (UnitaryEvaluation.extendUnitary (fun j => ⟨X s j, hU s j⟩) C) g := by
    change NCPolynomial.eval (fun ib => UnitaryEvaluation.wordHom
      (UnitaryEvaluation.extendUnitary (fun j => ⟨X s j, hU s j⟩) C)
        (AlgebraPolynomial.signed ib)) (AlgebraPolynomial.encode
          (MonoidAlgebra.of ℂ (FreeGroup (Option ι)) g)) = _
    rw [UnitaryEvaluation.eval_encode, UnitaryEvaluation.algebraHom_of]
  rw [he, he, hu0, zz0k, zz02] at hmoment
  exact hmoment

 theorem actual_laurent_flow_moments {ι : Type uι} [Fintype ι] [DecidableEq ι]
    (h : ι → FreeGroup ι →₀ ℝ) (l : ℤ →₀ ℂ)
    (hS : IsSelfAdjoint (UnitaryEvaluation.laurentValue
      (generatorUnitary (none : Option ι)) l)) :
    ∃ (X : ℝ → ι → groupVonNeumann (FreeGroup (Option ι)))
      (hU : ∀ t j, X t j ∈ unitary (groupVonNeumann (FreeGroup (Option ι)))),
      X 0 = (fun j => groupUnitary (FreeGroup.of (some j))) ∧
      (∀ t, HasDerivAt X (PolynomialFlow.field
        (UnitaryEvaluation.laurentValue (generatorUnitary (none : Option ι)) l) h (X t)) t) ∧
      ∀ t (g : FreeGroup (Option ι)),
        canonicalTrace (UnitaryEvaluation.wordHom
          (UnitaryEvaluation.extendUnitary (fun j => ⟨X t j, hU t j⟩)
            (generatorUnitary none)) g) = if g = 1 then 1 else 0 := by
  classical
  let C : unitary (groupVonNeumann (FreeGroup (Option ι))) := generatorUnitary none
  let S := UnitaryEvaluation.laurentValue C l
  obtain ⟨X, hX₀, hX, hU⟩ := PolynomialFlow.global_unitary_solution S hS h
    (fun j => groupUnitary (FreeGroup.of (some j))) (fun j => zz0m _)
  refine ⟨X,hU,hX₀,hX,?_⟩
  exact laurent_flow_moments h l hS X hU hX₀ hX

end FreeGroupFactorMain

namespace FreeGroupFactorMain.PolynomialFlow
variable {A : Type uA} [CStarAlgebra A] [Nontrivial A]
variable {ι : Type uι} [Fintype ι] [DecidableEq ι]

omit [Nontrivial A] [Fintype ι] [DecidableEq ι] in
theorem coe_wordList (E : StarSubalgebra ℂ A) [IsClosed (E : Set A)] (w : List (ι × Bool)) (X : ι → E) :
    ((wordList w X : E) : A) = wordList w (fun i => (X i : A)) := by
  induction w with
  | nil => rfl
  | cons a w ih =>
    rcases a with ⟨i, b⟩
    cases b <;> simpa [wordList] using
      congrArg (fun z : A => _ * z) ih

omit [Nontrivial A] [Fintype ι] in
theorem coe_field (E : StarSubalgebra ℂ A) [IsClosed (E : Set A)] (S : E)
    (h : ι → FreeGroup ι →₀ ℝ) (X : ι → E) (j : ι) :
    ((field S h X j : E) : A) = field (S : A) h (fun i => (X i : A)) j := by
  classical
  simp [field, hamiltonian, Finsupp.sum, word, coe_wordList]

theorem solution_mem_subalgebra (E : StarSubalgebra ℂ A) (hE : IsClosed (E : Set A))
    (S : A) (hS : IsSelfAdjoint S) (hSE : S ∈ E) (h : ι → FreeGroup ι →₀ ℝ)
    (X : ℝ → ι → A) (hX : ∀ t, HasDerivAt X (field S h (X t)) t)
    (hU : ∀ t j, X t j ∈ unitary A) (t₀ : ℝ) (h₀ : ∀ j, X t₀ j ∈ E) :
    ∀ t j, X t j ∈ E := by
  let : IsClosed (E : Set A) := hE
  let S' : E := ⟨S, hSE⟩
  let V : ι → E := fun j => ⟨X t₀ j, h₀ j⟩
  have hS' : IsSelfAdjoint S' := Subtype.ext hS
  have hV : ∀ j, V j ∈ unitary E := by
    intro j
    rw [Unitary.mem_iff]
    exact ⟨Subtype.ext (hU t₀ j).1, Subtype.ext (hU t₀ j).2⟩
  obtain ⟨Y, hY₀, hY, hUY⟩ := global_unitary_solution S' hS' h V hV
  let L : (ι → E) →L[ℝ] (ι → A) :=
    ContinuousLinearMap.pi fun j =>
      (E.toSubalgebra.toSubmodule.subtypeL.restrictScalars ℝ).comp
        (ContinuousLinearMap.proj j)
  let Z : ℝ → ι → A := fun t => L (Y (t - t₀))
  have hZ : ∀ t, HasDerivAt Z (field S h (Z t)) t := by
    intro t
    have hd := (hY (t - t₀)).scomp t ((hasDerivAt_id t).sub_const t₀)
    have hm := L.hasFDerivAt.comp_hasDerivAt t hd
    have hm' : HasDerivAt Z (L (field S' h (Y (t - t₀)))) t := by
      simpa only [Function.comp_def, id_eq, one_smul, Z] using hm
    have hf : L (field S' h (Y (t - t₀))) = field S h (Z t) := by
      ext j
      exact coe_field E S' h (Y (t - t₀)) j
    rw [hf] at hm'
    exact hm'
  have hUZ : ∀ t j, Z t j ∈ unitary A := by
    intro t j
    exact ⟨congrArg Subtype.val (hUY (t - t₀) j).1,
      congrArg Subtype.val (hUY (t - t₀) j).2⟩
  have heq : X = Z := unitary_solutions_unique S h X Z hX hZ hU hUZ t₀ (by
    ext j
    change X t₀ j = ((Y (t₀ - t₀) j : E) : A)
    rw [sub_self, hY₀])
  intro t j
  rw [heq]
  exact (Y (t - t₀) j).property

end FreeGroupFactorMain.PolynomialFlow

end

end OAI
end M_MomentFlow

-- ===== module OAI.Analysis.FreeGroupFactor.NormalExtension =====
section M_NormalExtension
namespace OAI

namespace FreeGroupFactorMain

noncomputable section

universe uG uH

open Set Metric Filter
open scoped NNReal Topology BigOperators ContDiff

open scoped ComplexConjugate

abbrev deltaOne {G : Type uG} [Group G] : GroupHilbert G := by
  classical
  exact lp.single 2 1 1

theorem deltaOne_eq {G : Type uG} [Group G] [DecidableEq G] :
    (deltaOne : GroupHilbert G) = lp.single 2 1 1 := by
  ext x
  simp [deltaOne, lp.single_apply, Pi.single_apply]

theorem groupVN_matrix {G : Type uG} [Group G] [DecidableEq G]
    (T : groupVonNeumann G) (x y : G) :
    ((T : GroupOperator G) (lp.single 2 y 1)) x =
      ((T : GroupOperator G) deltaOne) (x * y⁻¹) := by
  have hr : rightRegular y⁻¹ deltaOne = lp.single 2 y 1 := by
    ext b
    simp [deltaOne, lp.single_apply, Pi.single_apply, mul_inv_eq_one]
  rw [← hr]
  have hc := congrArg (fun f : GroupOperator G => f deltaOne)
    (zz0e T y⁻¹)
  simpa only [mul_apply_eq_comp, zz06] using
    congrArg (fun v : GroupHilbert G => v x) hc.symm

theorem groupVN_star_coefficient {G : Type uG} [Group G] [DecidableEq G]
    (T : groupVonNeumann G) (x : G) :
    ((star T : GroupOperator G) deltaOne) x =
      conj (((T : GroupOperator G) deltaOne) x⁻¹) := by
  calc
    ((star T : GroupOperator G) deltaOne) x =
        inner ℂ (lp.single 2 x (1 : ℂ)) ((star T : GroupOperator G) deltaOne) := by
      simp only [lp.inner_single_left, RCLike.inner_apply, map_one, mul_one]
    _ = inner ℂ ((T : GroupOperator G) (lp.single 2 x 1)) deltaOne := by
      exact ContinuousLinearMap.adjoint_inner_right _ _ _
    _ = conj (((T : GroupOperator G) (lp.single 2 x 1)) 1) := by
      simp only [deltaOne, lp.inner_single_right, RCLike.inner_apply, one_mul]
    _ = _ := by rw [groupVN_matrix]; simp

theorem zz04 {G : Type uG} [Group G] [DecidableEq G]
    (T U : groupVonNeumann G) :
    canonicalTrace (star T * U) = inner ℂ
      ((T : GroupOperator G) deltaOne) ((U : GroupOperator G) deltaOne) := by
  classical
  rw [zz01, ← deltaOne_eq]
  change inner ℂ deltaOne (star (T : GroupOperator G) ((U : GroupOperator G) deltaOne)) = _
  rw [ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.adjoint_inner_right]

theorem canonicalTrace_mul {G : Type uG} [Group G] [DecidableEq G]
    (T U : groupVonNeumann G) : canonicalTrace (T * U) = canonicalTrace (U * T) := by
  have he (T U : groupVonNeumann G) :
      canonicalTrace (T * U) = ∑' x : G,
        ((T : GroupOperator G) deltaOne) x⁻¹ * ((U : GroupOperator G) deltaOne) x := by
    rw [← star_star T, zz04]
    change (∑' x, inner ℂ (((star T : GroupOperator G) deltaOne) x)
      (((U : GroupOperator G) deltaOne) x)) = _
    apply tsum_congr
    intro x
    rw [groupVN_star_coefficient]
    simp [RCLike.inner_apply, mul_comm]
  rw [he, he]
  simpa only [Equiv.inv_apply, inv_inv, mul_comm] using
    ((Equiv.inv G).tsum_eq (fun x =>
      ((T : GroupOperator G) deltaOne) x⁻¹ * ((U : GroupOperator G) deltaOne) x)).symm

def hilbertSequenceMap {G : Type uG} {H : Type uH} (e : GroupHilbert G ≃ₗᵢ[ℂ] GroupHilbert H)
    (ξ : lp (fun _ : ℕ => GroupHilbert G) 2) :
    lp (fun _ : ℕ => GroupHilbert H) 2 :=
  ⟨fun n => e (ξ n), Memℓp.of_norm (by simpa only [e.norm_map] using (lp.memℓp ξ).norm)⟩

theorem zz0z {G : Type uG} {H : Type uH}
    (e : GroupHilbert G ≃ₗᵢ[ℂ] GroupHilbert H) :
    @Continuous _ _ (ultraweakOperatorTopology G) (ultraweakOperatorTopology H)
      e.conjStarAlgEquiv := by
  apply continuous_iInf_rng.mpr
  intro ξ
  apply continuous_iInf_rng.mpr
  intro η
  apply continuous_induced_rng.mpr
  have heq :
      (fun T : GroupOperator G => ∑' k : ℕ, inner ℂ (η k) (e.conjStarAlgEquiv T (ξ k))) =
      (fun T : GroupOperator G => ∑' k : ℕ,
        inner ℂ (hilbertSequenceMap e.symm η k) (T (hilbertSequenceMap e.symm ξ k))) := by
    funext T
    apply tsum_congr
    intro k
    change inner ℂ (η k) (e (T (e.symm (ξ k)))) =
      inner ℂ (e.symm (η k)) (T (e.symm (ξ k)))
    rw [← e.inner_map_map]
    simp
  change @Continuous _ _ (ultraweakOperatorTopology G) _
    (fun T : GroupOperator G => ∑' k : ℕ, inner ℂ (η k) (e.conjStarAlgEquiv T (ξ k)))
  rw [heq]
  exact continuous_iInf_dom (i := hilbertSequenceMap e.symm ξ)
    (continuous_iInf_dom (i := hilbertSequenceMap e.symm η) continuous_induced_dom)

def spatialGroupIso {G : Type uG} {H : Type uH} [Group G] [Group H]
    (e : GroupHilbert G ≃ₗᵢ[ℂ] GroupHilbert H)
    (hVN : ∀ T : GroupOperator G,
      T ∈ groupVonNeumann G ↔ e.conjStarAlgEquiv T ∈ groupVonNeumann H) :
    groupVonNeumann G ≃⋆ₐ[ℂ] groupVonNeumann H where
  toFun T := ⟨e.conjStarAlgEquiv T, (hVN T).mp T.property⟩
  invFun T := ⟨e.conjStarAlgEquiv.symm T, (hVN _).mpr (by rw [e.conjStarAlgEquiv.apply_symm_apply]; exact T.property)⟩
  left_inv T := Subtype.ext (e.conjStarAlgEquiv.symm_apply_apply T)
  right_inv T := Subtype.ext (e.conjStarAlgEquiv.apply_symm_apply T)
  map_mul' T U := Subtype.ext (map_mul e.conjStarAlgEquiv (T : GroupOperator G) (U : GroupOperator G))
  map_add' T U := Subtype.ext (map_add e.conjStarAlgEquiv (T : GroupOperator G) (U : GroupOperator G))
  map_star' T := Subtype.ext (map_star e.conjStarAlgEquiv (T : GroupOperator G))
  map_smul' c T := Subtype.ext (map_smul e.conjStarAlgEquiv c (T : GroupOperator G))

theorem zz0w {G : Type uG} {H : Type uH} [Group G] [Group H]
    (e : GroupHilbert G ≃ₗᵢ[ℂ] GroupHilbert H)
    (hVN : ∀ T : GroupOperator G,
      T ∈ groupVonNeumann G ↔ e.conjStarAlgEquiv T ∈ groupVonNeumann H) :
    @Continuous _ _ (groupUltraweakTopology G) (groupUltraweakTopology H)
      (spatialGroupIso e hVN) := by
  let : TopologicalSpace (GroupOperator G) := ultraweakOperatorTopology G
  let : TopologicalSpace (GroupOperator H) := ultraweakOperatorTopology H
  let : TopologicalSpace (groupVonNeumann G) := groupUltraweakTopology G
  let : TopologicalSpace (groupVonNeumann H) := groupUltraweakTopology H
  apply continuous_induced_rng.mpr
  have hinc : Continuous (fun T : groupVonNeumann G => (T : GroupOperator G)) :=
    continuous_induced_dom
  exact (zz0z e).comp hinc

theorem normalTracialIso_of_spatial {G : Type uG} {H : Type uH} [Group G] [Group H]
    (e : GroupHilbert G ≃ₗᵢ[ℂ] GroupHilbert H)
    (hδ : e deltaOne = deltaOne)
    (hVN : ∀ T : GroupOperator G,
      T ∈ groupVonNeumann G ↔ e.conjStarAlgEquiv T ∈ groupVonNeumann H) :
    HasNormalTracialIso G H := by
  classical
  refine ⟨spatialGroupIso e hVN, fun T => ?_, zz0w e hVN⟩
  rw [zz01, zz01]
  change inner ℂ deltaOne (e ((T : GroupOperator G) (e.symm deltaOne))) =
    inner ℂ deltaOne ((T : GroupOperator G) deltaOne)
  rw [← hδ, e.symm_apply_apply, e.inner_map_map]

open scoped ComplexConjugate ENNReal

 theorem zz0t {G : Type uG} [DecidableEq G] (T U : GroupOperator G)
    (h : ∀ g, T (lp.single 2 g 1) = U (lp.single 2 g 1)) : T = U := by
  classical
  apply ContinuousLinearMap.ext
  intro ξ
  have hT := (lp.hasSum_single (by norm_num : (2 : ℝ≥0∞) ≠ ⊤) ξ).mapL T
  have hU := (lp.hasSum_single (by norm_num : (2 : ℝ≥0∞) ≠ ⊤) ξ).mapL U
  have he (g : G) : T (lp.single 2 g (ξ g)) = U (lp.single 2 g (ξ g)) := by
    have hc : lp.single (E := fun _ : G => ℂ) 2 g (ξ g) =
        (ξ g) • lp.single (E := fun _ : G => ℂ) 2 g 1 := by
      ext b
      simp [lp.single_apply, Pi.single_apply]
    rw [hc, map_smul, map_smul, h]
  simp only [he] at hT
  exact hT.unique hU

 theorem operator_coeff_tsum {G : Type uG} [DecidableEq G] (T : GroupOperator G)
    (ξ : GroupHilbert G) (x : G) :
    (T ξ) x = ∑' y : G, (T (lp.single 2 y 1)) x * ξ y := by
  calc
    (T ξ) x = inner ℂ (lp.single 2 x 1) (T ξ) := by simp [lp.inner_single_left]
    _ = inner ℂ (star T (lp.single 2 x 1)) ξ := by
      rw [ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.adjoint_inner_left]
    _ = ∑' y : G, (T (lp.single 2 y 1)) x * ξ y := by
      rw [lp.inner_eq_tsum]
      apply tsum_congr
      intro y
      have he : conj ((star T (lp.single 2 x 1)) y) = (T (lp.single 2 y 1)) x := by
        calc
          _ = inner ℂ (star T (lp.single 2 x 1)) (lp.single 2 y 1) := by
            simp [lp.inner_single_right]
          _ = inner ℂ (lp.single 2 x 1) (T (lp.single 2 y 1)) := by
            rw [ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.adjoint_inner_left]
          _ = _ := by simp [lp.inner_single_left]
      simp only [RCLike.inner_apply, he, mul_comm]

 theorem matrix_of_commute_right {G : Type uG} [Group G] [DecidableEq G]
    (T : GroupOperator G) (hT : ∀ g, rightRegular g * T = T * rightRegular g)
    (x y : G) :
    (T (lp.single 2 y 1)) x = (T deltaOne) (x * y⁻¹) := by
  have hr : rightRegular y⁻¹ deltaOne = lp.single 2 y 1 := by
    ext b
    simp [deltaOne, lp.single_apply, Pi.single_apply, mul_inv_eq_one]
  rw [← hr]
  have hc := congrArg (fun f : GroupOperator G => f deltaOne) (hT y⁻¹)
  simpa only [mul_apply_eq_comp, zz06] using
    congrArg (fun v : GroupHilbert G => v x) hc.symm

 theorem matrix_of_commute_left {G : Type uG} [Group G] [DecidableEq G]
    (T : GroupOperator G) (hT : ∀ g, leftRegular g * T = T * leftRegular g)
    (x y : G) :
    (T (lp.single 2 y 1)) x = (T deltaOne) (y⁻¹ * x) := by
  have hl : leftRegular y deltaOne = lp.single 2 y 1 := by
    ext b
    simp [deltaOne, lp.single_apply, Pi.single_apply, inv_mul_eq_one, eq_comm]
  rw [← hl]
  have hc := congrArg (fun f : GroupOperator G => f deltaOne) (hT y)
  simpa only [mul_apply_eq_comp, zz19] using
    congrArg (fun v : GroupHilbert G => v x) hc.symm

 theorem zz03 {G : Type uG} [Group G]
    (T : GroupOperator G) : T ∈ groupVonNeumann G ↔
      ∀ g, rightRegular g * T = T * rightRegular g := by
  classical
  refine ⟨fun h g => zz0e ⟨T,h⟩ g, ?_⟩
  intro hT
  have hc (U : GroupOperator G) (hU : ∀ g, leftRegular g * U = U * leftRegular g) :
      U * T = T * U := by
    apply zz0t
    intro k
    ext x
    have hleft : ((U * T) (lp.single 2 k 1)) x =
        ∑' y : G, (U deltaOne) (y⁻¹ * x) * (T deltaOne) (y * k⁻¹) := by
      change (U (T (lp.single 2 k 1))) x = _
      rw [operator_coeff_tsum U]
      apply tsum_congr
      intro y
      rw [matrix_of_commute_left U hU x y, matrix_of_commute_right T hT y k]
    have hright : ((T * U) (lp.single 2 k 1)) x =
        ∑' y : G, (T deltaOne) (x * y⁻¹) * (U deltaOne) (k⁻¹ * y) := by
      change (T (U (lp.single 2 k 1))) x = _
      rw [operator_coeff_tsum T]
      apply tsum_congr
      intro y
      rw [matrix_of_commute_right T hT x y, matrix_of_commute_left U hU y k]
    rw [hleft, hright]
    let e : G ≃ G := ((Equiv.inv G).trans (Equiv.mulLeft x)).trans (Equiv.mulRight k)
    have hs := e.tsum_eq (fun y => (U deltaOne) (y⁻¹ * x) * (T deltaOne) (y * k⁻¹))
    change (∑' c : G, (U deltaOne) ((x * c⁻¹ * k)⁻¹ * x) *
      (T deltaOne) (x * c⁻¹ * k * k⁻¹)) = _ at hs
    simpa only [mul_inv_rev, inv_inv, mul_assoc, inv_mul_cancel,
      mul_inv_cancel, mul_one, mul_comm] using hs.symm
  rw [groupVonNeumann, StarSubalgebra.mem_centralizer_iff]
  intro U hU
  have hu : ∀ g, leftRegular g * U = U * leftRegular g := by
    intro g
    exact ((StarSubalgebra.mem_centralizer_iff ℂ).mp hU _
      (zz0f g)).1
  refine ⟨hc U hu, hc (star U) ?_⟩
  intro g
  have hh := congrArg star (hu g⁻¹)
  simpa only [star_mul, zz08, inv_inv] using hh.symm

open scoped ComplexConjugate

 theorem rightRegular_single {G : Type uG} [Group G] [DecidableEq G] (g y : G) :
    rightRegular g (lp.single 2 y (1 : ℂ)) = lp.single 2 (y * g⁻¹) 1 := by
  ext x
  simp only [zz06, lp.single_apply, Pi.single_apply]
  congr 1
  exact propext (eq_mul_inv_iff_mul_eq.symm)

 theorem mem_groupVN_of_matrix_invariant {G : Type uG} [Group G] [DecidableEq G]
    (T : GroupOperator G)
    (hT : ∀ x y g : G, (T (lp.single 2 (y*g) 1)) (x*g) =
      (T (lp.single 2 y 1)) x) : T ∈ groupVonNeumann G := by
  rw [zz03]
  intro g
  apply zz0t
  intro y
  ext x
  simp only [mul_apply_eq_comp, zz06]
  change (T (lp.single 2 y 1)) (x*g) = (T (rightRegular g (lp.single 2 y 1))) x
  rw [rightRegular_single]
  simpa only [mul_inv_cancel_right] using (hT (x*g) y g⁻¹).symm

 theorem haar_orbit_orthonormal {G : Type uG} {H : Type uH} [Group G] [Group H] [DecidableEq G]
    (ρ : G →* groupVonNeumann H)
    (hstar : ∀ g, star (ρ g) = ρ g⁻¹)
    (htrace : ∀ g, canonicalTrace (ρ g) = if g = 1 then 1 else 0) :
    Orthonormal ℂ (fun g => ((ρ g : groupVonNeumann H) : GroupOperator H) deltaOne) := by
  classical
  rw [orthonormal_iff_ite]
  intro x y
  rw [← zz04, hstar, ← map_mul, htrace]
  simp only [inv_mul_eq_one]

 theorem zz12 {G : Type uG} {H : Type uH} [Group G] [Group H] [DecidableEq G]
    (ρ : G →* groupVonNeumann H)
    (hstar : ∀ g, star (ρ g) = ρ g⁻¹)
    (htrace : ∀ g, canonicalTrace (ρ g) = if g = 1 then 1 else 0)
    (htotal : ⊤ ≤ (Submodule.span ℂ (Set.range
      (fun g => ((ρ g : groupVonNeumann H) : GroupOperator H) deltaOne))).topologicalClosure) :
    ∃ e : GroupHilbert G ≃ₗᵢ[ℂ] GroupHilbert H,
      e deltaOne = deltaOne ∧
      (∀ g, e.conjStarAlgEquiv (leftRegular g) = (ρ g : GroupOperator H)) ∧
      ∀ T : GroupOperator G, T ∈ groupVonNeumann G ↔
        e.conjStarAlgEquiv T ∈ groupVonNeumann H := by
  classical
  let v : G → GroupHilbert H := fun g => ((ρ g : groupVonNeumann H) : GroupOperator H) deltaOne
  have hon : Orthonormal ℂ v := haar_orbit_orthonormal ρ hstar htrace
  let e : GroupHilbert G ≃ₗᵢ[ℂ] GroupHilbert H :=
    (hon.isHilbertSum htotal).linearIsometryEquiv.symm
  have he (g : G) : e (lp.single 2 g 1) = v g :=
    hon.linearIsometryEquiv_symm_apply_single_one htotal g
  have hδ : e deltaOne = deltaOne := by
    rw [deltaOne_eq, he]
    simp [v]
  have hleft (g : G) : e.conjStarAlgEquiv (leftRegular g) = (ρ g : GroupOperator H) := by
    apply e.conjStarAlgEquiv.symm.injective
    change e.conjStarAlgEquiv.symm (e.conjStarAlgEquiv (leftRegular g)) =
      e.conjStarAlgEquiv.symm (ρ g : GroupOperator H)
    rw [e.conjStarAlgEquiv.symm_apply_apply]
    apply zz0t
    intro y
    apply e.injective
    change e (leftRegular g (lp.single 2 y 1)) =
      e (e.symm ((ρ g : GroupOperator H) (e (lp.single 2 y 1))))
    rw [e.apply_symm_apply, he]
    have hl : leftRegular g (lp.single 2 y (1 : ℂ)) = lp.single 2 (g*y) 1 := by
      ext x
      simp only [zz19, lp.single_apply, Pi.single_apply]
      congr 1
      exact propext (inv_mul_eq_iff_eq_mul)
    rw [hl, he]
    change ((ρ (g*y) : groupVonNeumann H) : GroupOperator H) deltaOne = _
    rw [map_mul]
    rfl
  refine ⟨e, hδ, hleft, ?_⟩
  intro T
  constructor
  · intro hT
    rw [zz03]
    intro g
    apply e.conjStarAlgEquiv.symm.injective
    change e.conjStarAlgEquiv.symm (rightRegular g * e.conjStarAlgEquiv T) =
      e.conjStarAlgEquiv.symm (e.conjStarAlgEquiv T * rightRegular g)
    rw [map_mul, map_mul, e.conjStarAlgEquiv.symm_apply_apply]
    have hc : e.conjStarAlgEquiv.symm (rightRegular g) ∈
        StarSubalgebra.centralizer ℂ (leftTranslations G) := by
      rw [StarSubalgebra.mem_centralizer_iff, zz09]
      rintro _ ⟨x,rfl⟩
      constructor
      · apply e.conjStarAlgEquiv.injective
        change e.conjStarAlgEquiv (leftRegular _ * e.conjStarAlgEquiv.symm (rightRegular g)) =
          e.conjStarAlgEquiv (e.conjStarAlgEquiv.symm (rightRegular g) * leftRegular _)
        rw [map_mul, map_mul, e.conjStarAlgEquiv.apply_symm_apply, hleft]
        exact (zz0e (ρ x) g).symm
      · rw [zz08]
        apply e.conjStarAlgEquiv.injective
        change e.conjStarAlgEquiv (leftRegular _ * e.conjStarAlgEquiv.symm (rightRegular g)) =
          e.conjStarAlgEquiv (e.conjStarAlgEquiv.symm (rightRegular g) * leftRegular _)
        rw [map_mul, map_mul, e.conjStarAlgEquiv.apply_symm_apply, hleft]
        exact (zz0e (ρ x⁻¹) g).symm
    exact ((StarSubalgebra.mem_centralizer_iff ℂ).mp hT _ hc).1
  · intro hT
    let U : groupVonNeumann H := ⟨e.conjStarAlgEquiv T, hT⟩
    have hm (x y : G) : (T (lp.single 2 y 1)) x =
        canonicalTrace (star (ρ x) * U * ρ y) := by
      calc
        (T (lp.single 2 y 1)) x = inner ℂ (lp.single 2 x 1) (T (lp.single 2 y 1)) := by
          simp [lp.inner_single_left]
        _ = inner ℂ (v x) ((U : GroupOperator H) (v y)) := by
          rw [← he x, ← he y, ← e.inner_map_map]
          change inner ℂ (e (lp.single 2 x 1)) (e (T (lp.single 2 y 1))) =
            inner ℂ (e (lp.single 2 x 1)) (e (T (e.symm (e (lp.single 2 y 1)))))
          rw [e.symm_apply_apply]
        _ = canonicalTrace (star (ρ x) * U * ρ y) := by
          rw [mul_assoc, zz04]
          rfl
    apply mem_groupVN_of_matrix_invariant T
    intro x y g
    rw [hm, hm, map_mul, map_mul, star_mul]
    have hc := canonicalTrace_mul (star (ρ g) * star (ρ x) * U * ρ y) (ρ g)
    simp only [← mul_assoc]
    rw [hc]
    simp only [hstar, ← mul_assoc, ← map_mul, mul_inv_cancel, one_mul]

 theorem zz0o {G : Type uG} {H : Type uH} [Group G] [Group H] [DecidableEq G]
    (ρ : G →* groupVonNeumann H)
    (hstar : ∀ g, star (ρ g) = ρ g⁻¹)
    (htrace : ∀ g, canonicalTrace (ρ g) = if g = 1 then 1 else 0)
    (htotal : ⊤ ≤ (Submodule.span ℂ (Set.range
      (fun g => ((ρ g : groupVonNeumann H) : GroupOperator H) deltaOne))).topologicalClosure) :
    HasNormalTracialIso G H := by
  obtain ⟨e,hδ,_hρ,hVN⟩ := zz12 ρ hstar htrace htotal
  exact normalTracialIso_of_spatial e hδ hVN

 theorem iso_extension_of_haar_total {G : Type uG} {H : Type uH} [Group G] [Group H] [DecidableEq G]
    (ρ : G →* groupVonNeumann H)
    (hstar : ∀ g, star (ρ g) = ρ g⁻¹)
    (htrace : ∀ g, canonicalTrace (ρ g) = if g = 1 then 1 else 0)
    (htotal : ⊤ ≤ (Submodule.span ℂ (Set.range
      (fun g => ((ρ g : groupVonNeumann H) : GroupOperator H) deltaOne))).topologicalClosure) :
    ∃ Φ : groupVonNeumann G ≃⋆ₐ[ℂ] groupVonNeumann H,
      (∀ T, canonicalTrace (Φ T) = canonicalTrace T) ∧
      @Continuous _ _ (groupUltraweakTopology G) (groupUltraweakTopology H) Φ ∧
      ∀ g, Φ (groupUnitary g) = ρ g := by
  classical
  obtain ⟨e,hδ,hρ,hVN⟩ := zz12 ρ hstar htrace htotal
  refine ⟨spatialGroupIso e hVN, ?_, zz0w e hVN, ?_⟩
  · intro T
    rw [zz01, zz01, ← deltaOne_eq, ← deltaOne_eq]
    change inner ℂ deltaOne (e ((T : GroupOperator G) (e.symm deltaOne))) =
      inner ℂ deltaOne ((T : GroupOperator G) deltaOne)
    rw [← hδ, e.symm_apply_apply, e.inner_map_map]
  · intro g
    apply Subtype.ext
    exact hρ g

end

end FreeGroupFactorMain

end OAI
end M_NormalExtension

-- ===== module OAI.Analysis.FreeGroupFactor.Reducing =====
section M_Reducing
namespace OAI

namespace FreeGroupFactorMain

noncomputable section

universe uA uG uH uι

open Set Metric Filter
open scoped NNReal Topology BigOperators ContDiff

section
variable {H : Type uH} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

def reducingAlgebra (K : Submodule ℂ H) : StarSubalgebra ℂ (H →L[ℂ] H) where
  carrier := {T | (∀ x ∈ K, T x ∈ K) ∧ ∀ x ∈ K, (star T) x ∈ K}
  zero_mem' := by simp
  one_mem' := by simp
  add_mem' := by
    rintro T U ⟨hT,hT'⟩ ⟨hU,hU'⟩
    constructor
    · intro x hx; exact K.add_mem (hT x hx) (hU x hx)
    · intro x hx; simpa using K.add_mem (hT' x hx) (hU' x hx)
  mul_mem' := by
    rintro T U ⟨hT,hT'⟩ ⟨hU,hU'⟩
    constructor
    · intro x hx; exact hT _ (hU x hx)
    · intro x hx; simpa using hU' _ (hT' x hx)
  algebraMap_mem' := by
    intro c
    constructor
    · intro x hx; simpa using K.smul_mem c hx
    · intro x hx; simpa only [← algebraMap_star_comm, ContinuousLinearMap.algebraMap_apply] using K.smul_mem (star c) hx
  star_mem' := by
    rintro T ⟨hT,hT'⟩
    exact ⟨hT', by simpa using hT⟩

theorem reducingAlgebra_isClosed (K : Submodule ℂ H) (hK : IsClosed (K : Set H)) :
    IsClosed (reducingAlgebra K : Set (H →L[ℂ] H)) := by
  change IsClosed {T : H →L[ℂ] H | _ ∧ _}
  simp only [Set.ofPred_and, Set.ofPred_forall]
  apply IsClosed.inter
  · apply isClosed_iInter
    intro x
    apply isClosed_iInter
    intro _hx
    exact hK.preimage (ContinuousLinearMap.apply ℂ H x).continuous
  · apply isClosed_iInter
    intro x
    apply isClosed_iInter
    intro _hx
    exact hK.preimage ((ContinuousLinearMap.apply ℂ H x).continuous.comp continuous_star)

omit [CompleteSpace H] in

theorem closedSpan_invariant {G : Type uG} [Group G]
    (ρ : G →* (H →L[ℂ] H)) (ξ : H) (g : G) :
    ∀ x ∈ (Submodule.span ℂ (Set.range (fun a => ρ a ξ))).topologicalClosure,
      ρ g x ∈ (Submodule.span ℂ (Set.range (fun a => ρ a ξ))).topologicalClosure := by
  let K := (Submodule.span ℂ (Set.range (fun a => ρ a ξ))).topologicalClosure
  change K ≤ K.comap (ρ g).toLinearMap
  apply Submodule.topologicalClosure_minimal
  · rw [Submodule.span_le]
    rintro _ ⟨a,rfl⟩
    change ρ g (ρ a ξ) ∈ K
    have he : ρ g (ρ a ξ) = ρ (g*a) ξ := by rw [map_mul]; rfl
    rw [he]
    exact Submodule.le_topologicalClosure _ (Submodule.subset_span ⟨g*a, rfl⟩)
  · exact (Submodule.isClosed_topologicalClosure _).preimage (ρ g).continuous

end

namespace UnitaryEvaluation
variable {A : Type uA} [CStarAlgebra A] {ι : Type uι}
 theorem wordHom_mem (E : StarSubalgebra ℂ A) (U : ι → unitary A)
    (hU : ∀ i, (U i : A) ∈ E) (g : FreeGroup ι) : wordHom U g ∈ E := by
  induction g using FreeGroup.induction_on with
  | C1 => rw [map_one]; exact one_mem E
  | of i => simpa only [wordHom_of] using hU i
  | inv_of i hi => rw [wordHom_inv]; exact star_mem hi
  | mul x y hx hy => rw [map_mul]; exact mul_mem hx hy

 theorem laurentValue_mem (E : StarSubalgebra ℂ A) (C : unitary A)
    (hC : (C : A) ∈ E) (l : ℤ →₀ ℂ) : laurentValue C l ∈ E := by
  have hp (k : ℤ) : ((C ^ k : unitary A) : A) ∈ E := by
    cases k with
    | ofNat n =>
      rw [Int.ofNat_eq_natCast, zpow_natCast]
      exact pow_mem hC n
    | negSucc n =>
      rw [zpow_negSucc]
      change star ((C : A) ^ (n+1)) ∈ E
      exact star_mem (pow_mem hC (n+1))
  classical
  change (∑ k ∈ l.support, l k • ((C ^ k : unitary A) : A)) ∈ E
  exact sum_mem fun k _ => E.smul_mem (hp k) _
end UnitaryEvaluation

open UnitaryEvaluation
open scoped ENNReal

 theorem flow_word_orbit_total {ι : Type uι} [Fintype ι] [DecidableEq ι]
    (h : ι → FreeGroup ι →₀ ℝ) (l : ℤ →₀ ℂ)
    (hS : IsSelfAdjoint (laurentValue (generatorUnitary (none : Option ι)) l))
    (X : ℝ → ι → groupVonNeumann (FreeGroup (Option ι)))
    (hU : ∀ t j, X t j ∈ unitary (groupVonNeumann (FreeGroup (Option ι))))
    (hX₀ : X 0 = fun j => groupUnitary (FreeGroup.of (some j)))
    (hX : ∀ t, HasDerivAt X (PolynomialFlow.field
      (laurentValue (generatorUnitary (none : Option ι)) l) h (X t)) t) (t₀ : ℝ) :
    ⊤ ≤ (Submodule.span ℂ (Set.range (fun g : FreeGroup (Option ι) =>
      ((wordHom (extendUnitary (fun j => ⟨X t₀ j, hU t₀ j⟩)
        (generatorUnitary none)) g : groupVonNeumann (FreeGroup (Option ι))) :
          GroupOperator (FreeGroup (Option ι))) deltaOne))).topologicalClosure := by
  classical
  let U := extendUnitary (fun j => ⟨X t₀ j, hU t₀ j⟩) (generatorUnitary none)
  let ρ : FreeGroup (Option ι) →* GroupOperator (FreeGroup (Option ι)) :=
    (groupVonNeumann _).subtype.toMonoidHom.comp (wordHom U)
  let K := (Submodule.span ℂ (Set.range (fun g => ρ g deltaOne))).topologicalClosure
  let E := (reducingAlgebra K).comap (groupVonNeumann _).subtype
  have hK : IsClosed (K : Set (GroupHilbert (FreeGroup (Option ι)))) :=
    Submodule.isClosed_topologicalClosure _
  have hE : IsClosed (E : Set (groupVonNeumann (FreeGroup (Option ι)))) :=
    (reducingAlgebra_isClosed K hK).preimage continuous_subtype_val
  have hρ (g) : wordHom U g ∈ E := by
    constructor
    · exact closedSpan_invariant ρ deltaOne g
    · have he : star (ρ g) = ρ g⁻¹ := by
        change ((star (wordHom U g) : groupVonNeumann (FreeGroup (Option ι))) :
          GroupOperator (FreeGroup (Option ι))) = _
        rw [← wordHom_inv]
        rfl
      change ∀ x ∈ K, (star (ρ g)) x ∈ K
      rw [he]
      exact closedSpan_invariant ρ deltaOne g⁻¹
  have hC : (generatorUnitary (none : Option ι) : groupVonNeumann _) ∈ E := by
    simpa only [wordHom_of, U, extendUnitary, Option.elim_none] using hρ (FreeGroup.of none)
  have hXt : ∀ j, X t₀ j ∈ E := by
    intro j
    simpa only [wordHom_of, U, extendUnitary, Option.elim_some] using hρ (FreeGroup.of (some j))
  have hXS := PolynomialFlow.solution_mem_subalgebra E hE
    (laurentValue (generatorUnitary (none : Option ι)) l) hS
    (laurentValue_mem E _ hC l) h X hX hU t₀ hXt
  have hgen (i : Option ι) : (generatorUnitary i : groupVonNeumann _) ∈ E := by
    cases i with
    | none => exact hC
    | some j =>
      change groupUnitary (FreeGroup.of (some j)) ∈ E
      simpa only [hX₀] using hXS 0 j
  have hgroup (g : FreeGroup (Option ι)) : groupUnitary g ∈ E := by
    rw [← zz0k]
    exact wordHom_mem E generatorUnitary hgen g
  have hδ : deltaOne ∈ K := by
    apply Submodule.le_topologicalClosure
    apply Submodule.subset_span
    exact ⟨1, by simp⟩
  have hsingle (g : FreeGroup (Option ι)) : lp.single 2 g (1 : ℂ) ∈ K := by
    have hh := (hgroup g).1 deltaOne hδ
    have he : (leftRegular g) deltaOne = lp.single 2 g 1 := by
      ext x
      simp [deltaOne, lp.single_apply, Pi.single_apply, inv_mul_eq_one, eq_comm]
    change (leftRegular g) deltaOne ∈ K at hh
    rwa [he] at hh
  change ⊤ ≤ K
  intro ξ _hξ
  have hs := lp.hasSum_single (by norm_num : (2 : ℝ≥0∞) ≠ ⊤) ξ
  apply hK.mem_of_tendsto hs
  filter_upwards [] with s
  apply K.sum_mem
  intro g _hg
  have he : lp.single 2 g (ξ g) = (ξ g) • (lp.single 2 g (1 : ℂ) : GroupHilbert (FreeGroup (Option ι))) := by
    ext x
    simp [lp.single_apply, Pi.single_apply]
  rw [he]
  exact K.smul_mem _ (hsingle g)

open UnitaryEvaluation

theorem laurent_flow_automorphisms {ι : Type uι} [Fintype ι] [DecidableEq ι]
    (h : ι → FreeGroup ι →₀ ℝ) (l : ℤ →₀ ℂ)
    (hS : IsSelfAdjoint (laurentValue (generatorUnitary (none : Option ι)) l)) :
    ∃ (X : ℝ → ι → groupVonNeumann (FreeGroup (Option ι)))
      (hU : ∀ t j, X t j ∈ unitary (groupVonNeumann (FreeGroup (Option ι)))),
      X 0 = (fun j => groupUnitary (FreeGroup.of (some j))) ∧
      (∀ t, HasDerivAt X (PolynomialFlow.field
        (laurentValue (generatorUnitary (none : Option ι)) l) h (X t)) t) ∧
      ∀ t, ∃ Φ : groupVonNeumann (FreeGroup (Option ι)) ≃⋆ₐ[ℂ]
          groupVonNeumann (FreeGroup (Option ι)),
        (∀ T, canonicalTrace (Φ T) = canonicalTrace T) ∧
        @Continuous _ _ (groupUltraweakTopology (FreeGroup (Option ι)))
          (groupUltraweakTopology (FreeGroup (Option ι))) Φ ∧
        ∀ g, Φ (groupUnitary g) = wordHom
          (extendUnitary (fun j => ⟨X t j, hU t j⟩) (generatorUnitary none)) g := by
  classical
  obtain ⟨X,hU,hX₀,hX,hm⟩ := actual_laurent_flow_moments h l hS
  refine ⟨X,hU,hX₀,hX,?_⟩
  intro t
  apply iso_extension_of_haar_total
    (wordHom (extendUnitary (fun j => ⟨X t j, hU t j⟩) (generatorUnitary none)))
  · intro g
    exact (wordHom_inv _ g).symm
  · exact hm t
  · exact flow_word_orbit_total h l hS X hU hX₀ hX t

end

end FreeGroupFactorMain

end OAI
end M_Reducing

-- ===== module OAI.Analysis.FreeGroupFactor.FreeSum =====
section M_FreeSum
namespace OAI

namespace FreeGroupFactorMain

noncomputable section

universe uG uH uα uι

open Set Metric Filter
open scoped NNReal Topology BigOperators ContDiff

namespace ConjugateSectors

 def basisAction {ι : Type uι} : FreeGroup ι →* MulAut (FreeGroup (FreeGroup ι)) where
  toFun g := FreeGroup.freeGroupCongr (Equiv.mulLeft g)
  map_one' := by
    apply MulEquiv.toMonoidHom_injective
    apply FreeGroup.ext_hom
    intro j
    simp [FreeGroup.freeGroupCongr_apply]
  map_mul' g h := by
    apply MulEquiv.toMonoidHom_injective
    apply FreeGroup.ext_hom
    intro j
    simp [FreeGroup.freeGroupCongr_apply, mul_assoc]

 abbrev Witness (ι : Type uι) := FreeGroup (FreeGroup ι) ⋊[basisAction] FreeGroup ι

 @[simp] theorem basisAction_of {ι : Type uι} (g j : FreeGroup ι) :
    basisAction g (FreeGroup.of j) = FreeGroup.of (g * j) := by
  simp [basisAction, FreeGroup.freeGroupCongr_apply]

 def witness {ι : Type uι} : FreeGroup (Option ι) →* Witness ι :=
  FreeGroup.lift (fun i => match i with
    | none => SemidirectProduct.inl (FreeGroup.of 1)
    | some j => SemidirectProduct.inr (FreeGroup.of j))

 @[simp] theorem witness_some {ι : Type uι} (g : FreeGroup ι) :
    witness (FreeGroup.map Option.some g) = SemidirectProduct.inr g := by
  have hh : (witness (ι := ι)).comp (FreeGroup.map Option.some) = SemidirectProduct.inr := by
    apply FreeGroup.ext_hom
    intro j
    simp [witness]
  exact DFunLike.congr_fun hh g

 @[simp] theorem witness_none {ι : Type uι} :
    witness (FreeGroup.of (none : Option ι)) = SemidirectProduct.inl (FreeGroup.of 1) := by
  simp [witness]

 def conjugate {ι : Type uι} (g : FreeGroup ι) : FreeGroup (Option ι) :=
  FreeGroup.map Option.some g * FreeGroup.of none * (FreeGroup.map Option.some g)⁻¹

 @[simp] theorem witness_conjugate {ι : Type uι} (g : FreeGroup ι) :
    witness (conjugate g) = SemidirectProduct.inl (FreeGroup.of g) := by
  simp only [conjugate, map_mul, map_inv, witness_some, witness_none]
  rw [← map_inv, ← SemidirectProduct.inl_aut, basisAction_of, mul_one]

 def begins {ι : Type uι} [DecidableEq ι] (i : ι) (g : FreeGroup ι) : Prop :=
  ∃ b w, g.toWord = (i, b) :: w

 theorem begins_unique {ι : Type uι} [DecidableEq ι] {i j : ι} {g : FreeGroup ι}
    (hi : begins i g) (hj : begins j g) : i = j := by
  obtain ⟨b, w, hi⟩ := hi
  obtain ⟨c, v, hj⟩ := hj
  rw [hi] at hj
  exact congrArg Prod.fst (List.cons.inj hj).1

 theorem reduce_prepend {ι : Type uι} [DecidableEq ι] (i : ι) (b : Bool)
    (w : List (ι × Bool)) (hw : FreeGroup.reduce w = w)
    (hhead : ∀ c v, w ≠ (i, c) :: v) (n : ℕ) :
    FreeGroup.reduce (List.replicate n (i, b) ++ w) = List.replicate n (i, b) ++ w := by
  induction n with
  | zero => simpa using hw
  | succ n ih =>
    rw [List.replicate_succ, List.cons_append, FreeGroup.reduce.cons, ih]
    cases n with
    | zero =>
      cases w with
      | nil => rfl
      | cons a v =>
        rcases a with ⟨j, c⟩
        have hij : i ≠ j := by
          intro he
          subst j
          exact hhead c v rfl
        simp [hij]
    | succ n => simp [List.replicate_succ]

 theorem begins_pow_mul {ι : Type uι} [DecidableEq ι] (i : ι) (g : FreeGroup ι)
    (hg : ¬ begins i g) (k : ℤ) (hk : k ≠ 0) : begins i ((FreeGroup.of i) ^ k * g) := by
  have hh : ∀ c v, g.toWord ≠ (i, c) :: v := by
    intro c v eq
    exact hg ⟨c, v, eq⟩
  cases k with
  | ofNat n =>
    cases n with
    | zero => exact (hk rfl).elim
    | succ n =>
      refine ⟨true, List.replicate n (i, true) ++ g.toWord, ?_⟩
      rw [Int.ofNat_eq_natCast, zpow_natCast, FreeGroup.toWord_mul, FreeGroup.toWord_of_pow,
        reduce_prepend i true g.toWord (FreeGroup.reduce_toWord g) hh]
      simp [List.replicate_succ]
  | negSucc n =>
    refine ⟨false, List.replicate n (i, false) ++ g.toWord, ?_⟩
    rw [zpow_negSucc, FreeGroup.toWord_mul, FreeGroup.toWord_inv, FreeGroup.toWord_of_pow]
    simp only [FreeGroup.invRev, List.reverse_replicate, List.map_replicate, Bool.not_true]
    rw [reduce_prepend i false g.toWord (FreeGroup.reduce_toWord g) hh]
    simp [List.replicate_succ]

 def sector {ι : Type uι} [DecidableEq ι] (i : FreeGroup ι) : Set (FreeGroup (Option ι)) :=
  {g | begins i (witness g).left}

 theorem sector_disjoint {ι : Type uι} [DecidableEq ι] {i j : FreeGroup ι} (hij : i ≠ j) :
    Disjoint (sector i) (sector j) := by
  rw [Set.disjoint_left]
  intro g hi hj
  exact hij (begins_unique hi hj)

 theorem sector_prefix {ι : Type uι} [DecidableEq ι] (i : FreeGroup ι)
    (g : FreeGroup (Option ι)) (hg : g ∉ sector i) (k : ℤ) (hk : k ≠ 0) :
    (conjugate i) ^ k * g ∈ sector i := by
  change begins i (witness ((conjugate i) ^ k * g)).left
  rw [map_mul, map_zpow, witness_conjugate, ← map_zpow]
  simp only [SemidirectProduct.mul_left, SemidirectProduct.left_inl,
    SemidirectProduct.right_inl, map_one, MulAut.one_apply]
  exact begins_pow_mul i (witness g).left hg k hk

end ConjugateSectors

namespace CoordinateProjection

abbrev Hilbert (α : Type uα) := lp (fun _ : α => ℂ) 2

def restrict {α : Type uα} (s : Set α) (ξ : Hilbert α) : Hilbert α := by
  classical
  refine ⟨s.indicator ξ, (lp.memℓp ξ).mono' ?_⟩
  intro a
  by_cases ha : a ∈ s <;> simp [Set.indicator, ha]

@[simp] theorem restrict_apply {α : Type uα} (s : Set α) (ξ : Hilbert α) (a : α) :
    restrict s ξ a = s.indicator ξ a := rfl

theorem norm_restrict_le {α : Type uα} (s : Set α) (ξ : Hilbert α) :
    ‖restrict s ξ‖ ≤ ‖ξ‖ := by
  classical
  apply lp.norm_mono (by norm_num)
  intro a
  by_cases ha : a ∈ s <;> simp [Set.indicator, ha]

def linearMap {α : Type uα} (s : Set α) : Hilbert α →ₗ[ℂ] Hilbert α where
  toFun := restrict s
  map_add' ξ η := by
    classical
    ext a
    by_cases ha : a ∈ s <;> simp [Set.indicator, ha]
  map_smul' c ξ := by
    classical
    ext a
    by_cases ha : a ∈ s <;> simp [Set.indicator, ha]

def proj {α : Type uα} (s : Set α) : Hilbert α →L[ℂ] Hilbert α :=
  (linearMap s).mkContinuous 1 (fun ξ => by
    change ‖restrict s ξ‖ ≤ 1 * ‖ξ‖
    simpa only [one_mul] using norm_restrict_le s ξ)

@[simp] theorem proj_apply {α : Type uα} (s : Set α) (ξ : Hilbert α) (a : α) :
    proj s ξ a = s.indicator ξ a := rfl

theorem norm_proj_le {α : Type uα} (s : Set α) : ‖proj s‖ ≤ 1 := by
  apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
  intro ξ
  change ‖restrict s ξ‖ ≤ 1 * ‖ξ‖
  simpa only [one_mul] using norm_restrict_le s ξ

theorem star_proj {α : Type uα} (s : Set α) : star (proj s) = proj s := by
  classical
  rw [ContinuousLinearMap.star_eq_adjoint, eq_comm, ContinuousLinearMap.eq_adjoint_iff]
  intro ξ η
  simp only [lp.inner_eq_tsum]
  apply tsum_congr
  intro a
  by_cases ha : a ∈ s <;> simp [Set.indicator, ha]

theorem proj_orthogonal {α : Type uα} (s t : Set α) (hst : Disjoint s t)
    (ξ η : Hilbert α) : inner ℂ (proj s ξ) (proj t η) = 0 := by
  classical
  rw [lp.inner_eq_tsum]
  have hz (a : α) : inner ℂ (proj s ξ a) (proj t η a) = 0 := by
    by_cases hs : a ∈ s
    · have ht : a ∉ t := fun ht => Set.disjoint_left.mp hst hs ht
      simp [Set.indicator, ht]
    · simp [Set.indicator, hs]
  simp only [hz, tsum_zero]

@[simp] theorem complement_apply {α : Type uα} (s : Set α) (ξ : Hilbert α) (a : α) :
    ((1 - proj s) ξ) a = sᶜ.indicator ξ a := by
  classical
  by_cases ha : a ∈ s <;> simp [Set.indicator, ha]

end CoordinateProjection

open scoped BigOperators
namespace FreeSum
variable {ι : Type uι} {H : Type uH} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]


omit [CompleteSpace H] in
theorem norm_sum_sq (s : Finset ι) (v : ι → H)
    (hv : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → inner ℂ (v i) (v j) = 0) :
    ‖∑ i ∈ s, v i‖ ^ 2 = ∑ i ∈ s, ‖v i‖ ^ 2 := by
  classical
  have hh : inner ℂ (∑ i ∈ s, v i) (∑ i ∈ s, v i) =
      ∑ i ∈ s, inner ℂ (v i) (v i) := by
    rw [sum_inner]
    apply Finset.sum_congr rfl
    intro i hi
    rw [inner_sum]
    apply Finset.sum_eq_single i
    · intro j hj hji
      exact hv i hi j hj hji.symm
    · simp_all
  simp only [inner_self_eq_norm_sq_to_K] at hh
  exact_mod_cast hh

omit [CompleteSpace H] in

theorem norm_sum_orthogonal (s : Finset ι) (T : ι → (H →L[ℂ] H)) (b : ι → ℝ)
    (hT : ∀ i ∈ s, ‖T i‖ ≤ b i)
    (horth : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → ∀ x y,
      inner ℂ (T i x) (T j y) = 0) :
    ‖∑ i ∈ s, T i‖ ≤ Real.sqrt (∑ i ∈ s, b i ^ 2) := by
  classical
  apply ContinuousLinearMap.opNorm_le_bound _ (Real.sqrt_nonneg _)
  intro x
  simp only [sum_apply]
  have hsq := norm_sum_sq s (fun i => T i x) (fun i hi j hj hij => horth i hi j hj hij x x)
  have hle : ∑ i ∈ s, ‖T i x‖ ^ 2 ≤ (∑ i ∈ s, b i ^ 2) * ‖x‖ ^ 2 := by
    rw [Finset.sum_mul]
    apply Finset.sum_le_sum
    intro i hi
    have hnorm : ‖T i x‖ ≤ b i * ‖x‖ :=
      (T i).le_opNorm x |>.trans (mul_le_mul_of_nonneg_right (hT i hi) (norm_nonneg x))
    calc
      ‖T i x‖ ^ 2 ≤ (b i * ‖x‖) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hnorm _
      _ = b i ^ 2 * ‖x‖ ^ 2 := mul_pow _ _ _
  have hsum : 0 ≤ ∑ i ∈ s, b i ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hsqrt := Real.sq_sqrt hsum
  have hn := norm_nonneg (∑ i ∈ s, T i x)
  have hr := mul_nonneg (Real.sqrt_nonneg (∑ i ∈ s, b i ^ 2)) (norm_nonneg x)
  nlinarith

omit [CompleteSpace H] in

theorem zz10 (s : Finset ι) (T : ι → (H →L[ℂ] H)) (k : ι → ℝ)
    (K : ℝ) (hK : 0 ≤ K) (hT : ∀ i ∈ s, ‖T i‖ ≤ K)
    (horth : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → ∀ x y,
      inner ℂ (T i x) (T j y) = 0) :
    ‖∑ i ∈ s, (k i : ℂ) • T i‖ ≤ K * Real.sqrt (∑ i ∈ s, k i ^ 2) := by
  have hh := norm_sum_orthogonal s (fun i => (k i : ℂ) • T i)
    (fun i => |k i| * K) (by
      intro i hi
      rw [norm_smul, Complex.norm_real, Real.norm_eq_abs]
      exact mul_le_mul_of_nonneg_left (hT i hi) (abs_nonneg _)) (by
      intro i hi j hj hij x y
      simp only [smul_apply, inner_smul_left, inner_smul_right,
        horth i hi j hj hij, mul_zero])
  have hs : Real.sqrt (∑ i ∈ s, (|k i| * K) ^ 2) =
      K * Real.sqrt (∑ i ∈ s, k i ^ 2) := by
    simp_rw [mul_pow, sq_abs]
    rw [← Finset.sum_mul, Real.sqrt_mul (Finset.sum_nonneg fun _ _ => sq_nonneg _),
      Real.sqrt_sq hK, mul_comm]
  rwa [hs] at hh

theorem three_block_bound (s : Finset ι) (P S : ι → (H →L[ℂ] H)) (k : ι → ℝ)
    (K : ℝ) (hK : 0 ≤ K)
    (hP : ∀ i ∈ s, star (P i) = P i) (hPn : ∀ i ∈ s, ‖P i‖ ≤ 1)
    (hS : ∀ i ∈ s, star (S i) = S i) (hSn : ∀ i ∈ s, ‖S i‖ ≤ K)
    (horth : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → ∀ x y,
      inner ℂ (P i x) (P j y) = 0)
    (hcompression : ∀ i ∈ s, (1 - P i) * S i * (1 - P i) = 0) :
    ‖∑ i ∈ s, (k i : ℂ) • S i‖ ≤ 3 * K * Real.sqrt (∑ i ∈ s, k i ^ 2) := by
  classical
  let A : (H →L[ℂ] H) := ∑ i ∈ s, (k i : ℂ) • (P i * S i)
  let D : (H →L[ℂ] H) := ∑ i ∈ s, (k i : ℂ) • (P i * S i * P i)
  have hPS (i : ι) (hi : i ∈ s) : ‖P i * S i‖ ≤ K := by
    calc
      ‖P i * S i‖ ≤ ‖P i‖ * ‖S i‖ := norm_mul_le _ _
      _ ≤ 1 * K := mul_le_mul (hPn i hi) (hSn i hi) (norm_nonneg _) (by norm_num)
      _ = K := one_mul _
  have hA : ‖A‖ ≤ K * Real.sqrt (∑ i ∈ s, k i ^ 2) := by
    apply zz10 s _ k K hK hPS
    intro i hi j hj hij x y
    exact horth i hi j hj hij (S i x) (S j y)
  have hD : ‖D‖ ≤ K * Real.sqrt (∑ i ∈ s, k i ^ 2) := by
    apply zz10 s _ k K hK
    · intro i hi
      calc
        ‖P i * S i * P i‖ ≤ ‖P i * S i‖ * ‖P i‖ := norm_mul_le _ _
        _ ≤ K * 1 := mul_le_mul (hPS i hi) (hPn i hi) (norm_nonneg _) hK
        _ = K := mul_one _
    · intro i hi j hj hij x y
      exact horth i hi j hj hij (S i (P i x)) (S j (P j y))
  have heq : (∑ i ∈ s, (k i : ℂ) • S i) = A + star A - D := by
    dsimp [A, D]
    simp only [star_sum, star_smul, star_trivial,
      star_mul, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro i hi
    rw [hP i hi, hS i hi, ← smul_add, ← smul_sub]
    congr 1
    apply sub_eq_zero.mp
    calc
      S i - (P i * S i + S i * P i - P i * S i * P i) =
          (1 - P i) * S i * (1 - P i) := by noncomm_ring
      _ = 0 := hcompression i hi
  rw [heq]
  calc
    ‖A + star A - D‖ ≤ ‖A + star A‖ + ‖D‖ := norm_sub_le _ _
    _ ≤ (‖A‖ + ‖star A‖) + ‖D‖ := by gcongr; exact norm_add_le _ _
    _ = 2 * ‖A‖ + ‖D‖ := by rw [norm_star]; ring
    _ ≤ 2 * (K * Real.sqrt (∑ i ∈ s, k i ^ 2)) +
        K * Real.sqrt (∑ i ∈ s, k i ^ 2) := by gcongr
    _ = _ := by ring

end FreeSum

open scoped BigOperators ENNReal
open ConjugateSectors CoordinateProjection

 theorem operator_eq_zero_of_single {α : Type uα} [DecidableEq α]
    (T : GroupOperator α) (hT : ∀ g, T (lp.single 2 g 1) = 0) : T = 0 := by
  apply zz0t
  intro g
  simpa only [zero_apply] using hT g

 theorem sector_compression {ι : Type uι} [DecidableEq ι] (i : FreeGroup ι)
    (T : groupVonNeumann (FreeGroup (Option ι)))
    (hsupport : ∀ g, ((T : GroupOperator _) (lp.single 2 1 1)) g ≠ 0 →
      ∃ k : ℤ, k ≠ 0 ∧ g = conjugate i ^ k) :
    (1 - proj (sector i)) * (T : GroupOperator _) * (1 - proj (sector i)) = 0 := by
  classical
  apply operator_eq_zero_of_single
  intro y
  have hQ : (1 - proj (sector i)) (lp.single 2 y 1) =
      if y ∈ sector i then 0 else lp.single 2 y 1 := by
    ext x
    by_cases hy : y ∈ sector i <;> by_cases hx : x ∈ sector i <;>
      simp_all [Set.indicator, lp.single_apply, Pi.single_apply] <;>
      intro he <;> subst x <;> contradiction
  change (1 - proj (sector i)) ((T : GroupOperator _)
    ((1 - proj (sector i)) (lp.single 2 y 1))) = 0
  rw [hQ]
  split_ifs with hy
  · simp
  · ext x
    change ((1 - proj (sector i)) ((T : GroupOperator _) (lp.single 2 y 1))) x = 0
    rw [complement_apply]
    by_cases hx : x ∈ sector i
    · simp [Set.indicator, hx]
    · simp only [Set.indicator_of_mem (Set.mem_compl hx)]
      rw [groupVN_matrix]
      by_contra hne
      obtain ⟨k, hk, he⟩ := hsupport (x * y⁻¹) (by rwa [deltaOne_eq] at hne)
      have hx' : x = conjugate i ^ k * y := by
        rw [← he, inv_mul_cancel_right]
      exact hx (hx'.symm ▸ sector_prefix i y hy k hk)

 theorem concrete_free_sum {ι : Type uι} [DecidableEq ι]
    (s : Finset (FreeGroup ι)) (T : FreeGroup ι → groupVonNeumann (FreeGroup (Option ι)))
    (k : FreeGroup ι → ℝ) (K : ℝ) (hK : 0 ≤ K)
    (hsa : ∀ i ∈ s, star (T i) = T i) (hn : ∀ i ∈ s, ‖T i‖ ≤ K)
    (hsupport : ∀ i ∈ s, ∀ g, ((T i : GroupOperator (FreeGroup (Option ι))) (lp.single 2 1 1)) g ≠ 0 →
      ∃ m : ℤ, m ≠ 0 ∧ g = conjugate i ^ m) :
    ‖∑ i ∈ s, (k i : ℂ) • (T i : GroupOperator (FreeGroup (Option ι)))‖ ≤
      3 * K * Real.sqrt (∑ i ∈ s, k i ^ 2) := by
  apply FreeSum.three_block_bound s (fun i => proj (sector i))
    (fun i => (T i : GroupOperator (FreeGroup (Option ι)))) k K hK
  · intro i _; exact star_proj _
  · intro i _; exact norm_proj_le _
  · intro i hi; exact congrArg Subtype.val (hsa i hi)
  · exact hn
  · intro i _ j _ hij x y
    exact proj_orthogonal _ _ (sector_disjoint hij) x y
  · intro i hi
    exact sector_compression i (T i) (hsupport i hi)

open scoped BigOperators

@[simp] theorem groupUnitary_mul {G : Type uG} [Group G] (g h : G) :
    groupUnitary (g*h) = groupUnitary g * groupUnitary h := by
  apply Subtype.ext
  exact zz14 g h

@[simp] theorem groupUnitary_inv {G : Type uG} [Group G] (g : G) :
    groupUnitary g⁻¹ = star (groupUnitary g) := by
  apply Subtype.ext
  exact (zz08 g).symm

@[simp] theorem groupUnitary_one {G : Type uG} [Group G] : groupUnitary (1 : G) = 1 := by
  apply Subtype.ext
  exact leftRegular_one

def groupLaurent {G : Type uG} [Group G] (g : G) (l : ℤ →₀ ℂ) : groupVonNeumann G :=
  l.sum (fun m c => c • groupUnitary (g^m))

theorem groupLaurent_conjugate {G : Type uG} [Group G] (g c : G) (l : ℤ →₀ ℂ) :
    groupLaurent (g*c*g⁻¹) l = groupUnitary g * groupLaurent c l * star (groupUnitary g) := by
  classical
  simp only [groupLaurent, Finsupp.sum, Finset.mul_sum, Finset.sum_mul,
    mul_smul_comm, smul_mul_assoc]
  apply Finset.sum_congr rfl
  intro m _hm
  rw [conj_zpow, groupUnitary_mul, groupUnitary_mul, groupUnitary_inv]

theorem groupLaurent_coe {G : Type uG} [Group G] (c : G) (l : ℤ →₀ ℂ) :
    (groupLaurent c l : GroupOperator G) = ∑ m ∈ l.support, l m • leftRegular (c^m) := by
  change (groupVonNeumann G).subtype (∑ m ∈ l.support, l m • groupUnitary (c^m)) = _
  simp only [map_sum, map_smul]
  rfl

theorem groupLaurent_support {G : Type uG} [Group G] [DecidableEq G]
    (c : G) (l : ℤ →₀ ℂ) (h0 : l 0 = 0) (x : G)
    (hne : ((groupLaurent c l : GroupOperator G) (lp.single 2 1 1)) x ≠ 0) :
    ∃ m : ℤ, m ≠ 0 ∧ x = c^m := by
  classical
  by_contra! hn
  apply hne
  rw [groupLaurent_coe]
  simp only [sum_apply, smul_apply,
    lp.coeFn_sum, Finset.sum_apply, lp.coeFn_smul, Pi.smul_apply, smul_eq_mul]
  apply Finset.sum_eq_zero
  intro m hm
  have hm0 : m ≠ 0 := by
    intro he
    subst m
    exact (Finsupp.mem_support_iff.mp hm) h0
  simp [zz19, lp.single_apply, inv_mul_eq_one, (hn m hm0).symm]

theorem centered_laurent_free_sum {ι : Type uι} [DecidableEq ι]
    (l : ℤ →₀ ℂ) (h0 : l 0 = 0)
    (hsa : IsSelfAdjoint (groupLaurent (FreeGroup.of (none : Option ι)) l))
    (K : ℝ) (hK : 0 ≤ K)
    (hn : ‖groupLaurent (FreeGroup.of (none : Option ι)) l‖ ≤ K)
    (k : FreeGroup ι →₀ ℝ) :
    ‖k.sum (fun g r => (r : ℂ) • groupLaurent (ConjugateSectors.conjugate g) l)‖ ≤
      3*K*Real.sqrt (k.sum (fun _ r => r^2)) := by
  classical
  have he (g : FreeGroup ι) := groupLaurent_conjugate
    (FreeGroup.map Option.some g) (FreeGroup.of (none : Option ι)) l
  change ‖(groupVonNeumann (FreeGroup (Option ι))).subtype
    (∑ g ∈ k.support, (k g : ℂ) • groupLaurent (ConjugateSectors.conjugate g) l)‖ ≤ _
  simp only [map_sum, map_smul]
  apply concrete_free_sum k.support (fun g => groupLaurent (ConjugateSectors.conjugate g) l)
    k K hK
  · intro g _hg
    rw [ConjugateSectors.conjugate] at *
    rw [he, star_mul, star_mul, star_star, hsa.star_eq, mul_assoc]
  · intro g _hg
    change ‖(groupLaurent (ConjugateSectors.conjugate g) l : GroupOperator (FreeGroup (Option ι)))‖ ≤ _
    rw [ConjugateSectors.conjugate, he]
    change ‖leftRegular _ * (groupLaurent (FreeGroup.of (none : Option ι)) l :
      GroupOperator (FreeGroup (Option ι))) * star (leftRegular _)‖ ≤ _
    rw [CStarRing.norm_mul_mem_unitary _ (Unitary.star_mem (zz0u _)),
      CStarRing.norm_mem_unitary_mul _ (zz0u _)]
    exact hn
  · intro g _hg x hx
    exact groupLaurent_support _ l h0 x hx

end

end FreeGroupFactorMain

end OAI
end M_FreeSum

-- ===== module OAI.Analysis.FreeGroupFactor.Cocycles =====
section M_Cocycles
namespace OAI

namespace FreeGroupFactorMain

noncomputable section

universe uA uB uG uH uι

open Set Metric Filter
open scoped NNReal Topology BigOperators ContDiff

abbrev Coeff (G : Type uG) := G →₀ ℝ

def coefficientShift {G : Type uG} [Group G] (g : G) : Coeff G ≃+ Coeff G :=
  Finsupp.domCongr (Equiv.mulLeft g)

@[simp] theorem coefficientShift_apply {G : Type uG} [Group G] (g : G) (h : Coeff G) (b : G) :
    coefficientShift g h b = h (g⁻¹ * b) := rfl

@[simp] theorem zz1b {G : Type uG} [Group G] (h : Coeff G) :
    coefficientShift (1 : G) h = h := by
  ext b
  simp

@[simp] theorem coefficientShift_mul {G : Type uG} [Group G] (g b : G) (h : Coeff G) :
    coefficientShift (g * b) h = coefficientShift g (coefficientShift b h) := by
  ext c
  simp [mul_assoc]

def coefficientAction (G : Type uG) [Group G] : G →* MulAut (Multiplicative (Coeff G)) where
  toFun g := AddEquiv.toMultiplicative (coefficientShift g)
  map_one' := by
    apply MulEquiv.ext
    intro h
    exact zz1b h.toAdd
  map_mul' g b := by
    apply MulEquiv.ext
    intro h
    exact coefficientShift_mul g b h.toAdd

def cocycleGraph {ι : Type uι} (h : ι → Coeff (FreeGroup ι)) :
    FreeGroup ι →* (Multiplicative (Coeff (FreeGroup ι)) ⋊[coefficientAction (FreeGroup ι)]
      FreeGroup ι) :=
  FreeGroup.lift (fun i => ⟨Multiplicative.ofAdd (h i), FreeGroup.of i⟩)

@[simp] theorem cocycleGraph_right {ι : Type uι} (h : ι → Coeff (FreeGroup ι))
    (g : FreeGroup ι) : (cocycleGraph h g).right = g := by
  have hr : SemidirectProduct.rightHom.comp (cocycleGraph h) = MonoidHom.id _ := by
    ext i
    simp [cocycleGraph]
  exact DFunLike.congr_fun hr g

def freeCocycle {ι : Type uι} (h : ι → Coeff (FreeGroup ι)) (g : FreeGroup ι) :
    Coeff (FreeGroup ι) := (cocycleGraph h g).left.toAdd

@[simp] theorem freeCocycle_of {ι : Type uι} (h : ι → Coeff (FreeGroup ι)) (i : ι) :
    freeCocycle h (FreeGroup.of i) = h i := by
  simp [freeCocycle, cocycleGraph]

@[simp] theorem freeCocycle_one {ι : Type uι} (h : ι → Coeff (FreeGroup ι)) :
    freeCocycle h 1 = 0 := by simp [freeCocycle]

theorem zz05 {ι : Type uι} (h : ι → Coeff (FreeGroup ι)) (g b : FreeGroup ι) :
    freeCocycle h (g * b) = freeCocycle h g + coefficientShift g (freeCocycle h b) := by
  unfold freeCocycle
  rw [map_mul]
  rw [SemidirectProduct.mul_left, cocycleGraph_right]
  rfl

theorem freeCocycle_inv {ι : Type uι} (h : ι → Coeff (FreeGroup ι)) (g : FreeGroup ι) :
    freeCocycle h g⁻¹ = -coefficientShift g⁻¹ (freeCocycle h g) := by
  have he := zz05 h g⁻¹ g
  simp only [inv_mul_cancel, freeCocycle_one] at he
  exact eq_neg_of_add_eq_zero_left he.symm

namespace UnitaryEvaluation
variable {A : Type uA} [CStarAlgebra A] {ι : Type uι}

def hamiltonianLinear (S : A) (U : ι → unitary A) : (FreeGroup ι →₀ ℝ) →ₗ[ℝ] A :=
  Finsupp.linearCombination ℝ (fun g => wordHom U g * S * star (wordHom U g))

theorem zz1a [DecidableEq ι] (S : A) (U : ι → unitary A) (k : FreeGroup ι →₀ ℝ) :
    hamiltonianLinear S U k = PolynomialFlow.hamiltonian S k (fun i => (U i : A)) := by
  classical
  simp only [hamiltonianLinear, Finsupp.linearCombination_apply,
    PolynomialFlow.hamiltonian, Finsupp.sum, wordHom_word]
  apply Finset.sum_congr rfl
  intro g _hg
  exact (Complex.coe_smul (k g) _).symm

theorem hamiltonianLinear_shift (S : A) (U : ι → unitary A)
    (g : FreeGroup ι) (k : FreeGroup ι →₀ ℝ) :
    hamiltonianLinear S U (coefficientShift g k) =
      wordHom U g * hamiltonianLinear S U k * star (wordHom U g) := by
  induction k using Finsupp.induction_linear with
  | zero => simp
  | add p q hp hq => simp only [map_add, hp, hq, mul_add, add_mul]
  | single b c =>
    have he : coefficientShift g (Finsupp.single b c) = Finsupp.single (g*b) c := by
      simp only [coefficientShift, Finsupp.domCongr_apply,
        Finsupp.equivMapDomain_eq_mapDomain, Finsupp.mapDomain_single]
      rfl
    rw [he]
    simp only [hamiltonianLinear, Finsupp.linearCombination_single, map_mul, star_mul,
      smul_mul_assoc, mul_smul_comm, mul_assoc]

theorem wordHom_mem_unitary (U : ι → unitary A) (g : FreeGroup ι) :
    wordHom U g ∈ unitary A := (FreeGroup.lift U g).property

theorem hasDerivAt_wordHom_cocycle [Fintype ι] [DecidableEq ι]
    (S : A) (hS : IsSelfAdjoint S) (h : ι → FreeGroup ι →₀ ℝ)
    (U : ℝ → ι → unitary A)
    (hU : ∀ t, HasDerivAt (fun t j => (U t j : A))
      (PolynomialFlow.field S h (fun j => (U t j : A))) t)
    (g : FreeGroup ι) (t : ℝ) :
    HasDerivAt (fun s => wordHom (U s) g)
      (Complex.I • (hamiltonianLinear S (U t) (freeCocycle h g) * wordHom (U t) g)) t := by
  induction g using FreeGroup.induction_on with
  | C1 => simpa using hasDerivAt_const t (1:A)
  | of i =>
    simpa only [freeCocycle_of, wordHom_of, zz1a,
      PolynomialFlow.field, smul_mul_assoc] using
      (hasDerivAt_pi.mp (hU t) i)
  | inv_of i ih =>
    let g := FreeGroup.of i
    change HasDerivAt (fun s => wordHom (U s) g⁻¹) _ t
    have hs : IsSelfAdjoint (hamiltonianLinear S (U t) (freeCocycle h g)) := by
      rw [zz1a]
      exact PolynomialFlow.zz0q S hS _ _
    simp only [wordHom_inv]
    convert ih.star using 1 <;> try rfl
    dsimp [g] at hs
    simp only [freeCocycle_inv, map_neg, hamiltonianLinear_shift, wordHom_inv,
      star_smul, Complex.star_def, Complex.conj_I, star_mul, hs.star_eq, star_star,
      neg_mul, neg_smul, smul_neg]
    rw [mul_assoc, mul_assoc, (wordHom_mem_unitary (U t) g).2, mul_one]
  | mul g b hg hb =>
    simp only [map_mul]
    convert hg.mul hb using 1 <;> try rfl
    simp only [zz05, map_add, hamiltonianLinear_shift, add_mul,
      smul_add, smul_mul_assoc, mul_smul_comm]
    simp only [mul_assoc]
    rw [← mul_assoc (star (wordHom (U t) g)),
      (wordHom_mem_unitary (U t) g).1, one_mul]

end UnitaryEvaluation

section
open UnitaryEvaluation

def groupUnitaryUHom (G : Type uG) [Group G] : G →* unitary (groupVonNeumann G) where
  toFun g := ⟨groupUnitary g, zz0m g⟩
  map_one' := Subtype.ext groupUnitary_one
  map_mul' g b := Subtype.ext (groupUnitary_mul g b)

theorem laurentValue_group (ι : Type uι) (l : ℤ →₀ ℂ) :
    laurentValue (generatorUnitary (none : Option ι)) l =
      groupLaurent (FreeGroup.of (none : Option ι)) l := by
  classical
  unfold laurentValue coefficientHom groupLaurent
  rw [Finsupp.linearCombination_apply]
  apply Finsupp.sum_congr
  intro m _hm
  change l m • (((generatorUnitary (none : Option ι))^m :
    unitary (groupVonNeumann (FreeGroup (Option ι)))) : groupVonNeumann (FreeGroup (Option ι))) =
    l m • groupUnitary (FreeGroup.of (none : Option ι) ^ m)
  congr 1
  have hh := (groupUnitaryUHom (FreeGroup (Option ι))).map_zpow
    (FreeGroup.of none) m
  exact congrArg Subtype.val hh.symm

theorem wordHom_original {ι : Type uι} (g : FreeGroup ι) :
    wordHom (fun j => generatorUnitary (some j)) g = groupUnitary (FreeGroup.map Option.some g) := by
  have he : wordHom (fun j : ι => generatorUnitary (some j)) =
      (groupUnitaryHom (FreeGroup (Option ι))).comp (FreeGroup.map Option.some) := by
    apply FreeGroup.ext_hom
    intro i
    simp only [MonoidHom.comp_apply, FreeGroup.map.of, wordHom_of]
    rfl
  exact DFunLike.congr_fun he g

theorem hamiltonianLinear_original_bound {ι : Type uι} [DecidableEq ι]
    (l : ℤ →₀ ℂ) (h0 : l 0 = 0)
    (hS : IsSelfAdjoint (laurentValue (generatorUnitary (none : Option ι)) l))
    (K : ℝ) (hK : 0 ≤ K)
    (hn : ‖laurentValue (generatorUnitary (none : Option ι)) l‖ ≤ K)
    (k : FreeGroup ι →₀ ℝ) :
    ‖hamiltonianLinear (laurentValue (generatorUnitary (none : Option ι)) l)
      (fun j => generatorUnitary (some j)) k‖ ≤ 3*K*Real.sqrt (k.sum (fun _ r => r^2)) := by
  rw [laurentValue_group] at hS hn ⊢
  convert centered_laurent_free_sum l h0 hS K hK hn k using 1
  congr 1
  unfold hamiltonianLinear
  rw [Finsupp.linearCombination_apply]
  apply Finsupp.sum_congr
  intro g _hg
  rw [wordHom_original, ← groupLaurent_conjugate]
  rfl

variable {A : Type uA} {B : Type uB} [CStarAlgebra A] [CStarAlgebra B]

theorem hamiltonianLinear_map {ι : Type uι}
    (Φ : A ≃⋆ₐ[ℂ] B) (S : A) (U : ι → unitary A) (V : ι → unitary B)
    (hUV : ∀ g, Φ (wordHom U g) = wordHom V g) (k : FreeGroup ι →₀ ℝ) :
    Φ (hamiltonianLinear S U k) = hamiltonianLinear (Φ S) V k := by
  classical
  simp only [hamiltonianLinear, Finsupp.linearCombination_apply, Finsupp.sum,
    map_sum, ← Complex.coe_smul, map_smul, map_mul, map_star, hUV]

theorem hamiltonianLinear_single_one {ι : Type uι} (S : A) (U : ι → unitary A) :
    hamiltonianLinear S U (Finsupp.single 1 1) = S := by
  simp [hamiltonianLinear]

end
section

variable {A : Type uA} [CStarAlgebra A]

theorem zz15 (S : A) (hS : IsSelfAdjoint S)
    (W : ℝ → unitary A) (H : ℝ → A)
    (hW : ∀ t, HasDerivAt (fun s => (W s : A))
      (Complex.I • (H t * (W t : A))) t)
    (B : ℝ) (hB : ∀ t ∈ Set.Icc (0:ℝ) 1, ‖H t-S‖ ≤ B) :
    ‖(W 1 : A) - NormedSpace.exp (Complex.I • S) * (W 0 : A)‖ ≤ B := by
  let : NormedAlgebra ℚ A := NormedAlgebra.restrictScalars ℚ ℂ A
  let E (t : ℝ) : A := NormedSpace.exp (t • (-Complex.I • S))
  have hEu (t : ℝ) : E t ∈ unitary A := by
    apply NormedSpace.exp_mem_unitary_of_mem_skewAdjoint
    change star (t • (-Complex.I • S)) = -(t • (-Complex.I • S))
    rw [star_smul, star_smul, star_trivial, star_neg, Complex.star_def,
      Complex.conj_I, neg_neg, hS.star_eq, neg_smul, smul_neg]
    rw [neg_neg]
  let D (t : ℝ) : A := Complex.I • (E t * (H t-S) * (W t : A))
  have hd (t : ℝ) : HasDerivAt (fun s => E s * (W s : A)) (D t) t := by
    have he := hasDerivAt_exp_smul_const (-Complex.I • S) t
    convert he.mul (hW t) using 1 <;> try rfl
    dsimp [E, D]
    simp only [mul_sub, sub_mul, smul_sub, mul_smul_comm, smul_mul_assoc,
      neg_smul, mul_neg, neg_mul, smul_neg, mul_assoc]
    abel
  have hb (t : ℝ) (ht : t ∈ Set.Icc (0:ℝ) 1) : ‖D t‖ ≤ B := by
    dsimp [D]
    rw [norm_smul, Complex.norm_I, one_mul,
      CStarRing.norm_mul_mem_unitary _ (W t).property,
      CStarRing.norm_mem_unitary_mul _ (hEu t)]
    exact hB t ht
  have hm := (convex_Icc (0:ℝ) 1).norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun t _ => (hd t).hasDerivWithinAt) hb (by simp : (0:ℝ) ∈ Set.Icc 0 1)
    (by simp : (1:ℝ) ∈ Set.Icc 0 1)
  have hE0 : E 0 = 1 := by simp [E]
  have hE1 : E 1 * NormedSpace.exp (Complex.I • S) = 1 := by
    dsimp [E]
    rw [one_smul, neg_smul, ← NormedSpace.exp_add_of_commute (Commute.refl _).neg_left,
      neg_add_cancel, NormedSpace.exp_zero]
  have heq : E 1 * ((W 1 : A) - NormedSpace.exp (Complex.I • S) * (W 0 : A)) =
      E 1 * (W 1 : A) - E 0 * (W 0 : A) := by
    rw [mul_sub, ← mul_assoc, hE1, hE0]
  rw [← heq, CStarRing.norm_mem_unitary_mul _ (hEu 1)] at hm
  simpa using hm

end

namespace UnitaryEvaluation
variable {A : Type uA} [CStarAlgebra A] {ι : Type uι} [Fintype ι] [DecidableEq ι]

omit [Fintype ι] [DecidableEq ι] in
theorem hamiltonianLinear_norm_map (Φ : A ≃⋆ₐ[ℂ] A)
    (S : A) (hS : Φ S = S) (U V : ι → unitary A)
    (hUV : ∀ g, Φ (wordHom U g) = wordHom V g) (k : FreeGroup ι →₀ ℝ) :
    ‖hamiltonianLinear S V k‖ = ‖hamiltonianLinear S U k‖ := by
  have he := FreeGroupFactorMain.hamiltonianLinear_map Φ S U V hUV k
  rw [hS] at he
  rw [← he, StarAlgEquiv.norm_map]

omit [Fintype ι] in
theorem generator_displacement (S : A) (h : ι → FreeGroup ι →₀ ℝ)
    (U : ℝ → ι → unitary A)
    (hU : ∀ t, HasDerivAt (fun t j => (U t j : A))
      (PolynomialFlow.field S h (fun j => (U t j : A))) t)
    (B : ι → ℝ) (hb : ∀ t j, ‖hamiltonianLinear S (U t) (h j)‖ ≤ B j) (j : ι) :
    ‖(U 1 j : A) - (U 0 j : A)‖ ≤ B j := by
  have hd := zz15 (0 : A) (by simp)
    (fun t => U t j) (fun t => hamiltonianLinear S (U t) (h j))
    (fun t => by
      simpa only [zz1a, PolynomialFlow.field] using
        (hasDerivAt_pi.mp (hU t) j))
    (B j) (fun t _ => by simpa only [sub_zero] using hb t j)
  simpa only [smul_zero, NormedSpace.exp_zero, one_mul] using hd

theorem word_displacement (S : A) (hS : IsSelfAdjoint S)
    (h : ι → FreeGroup ι →₀ ℝ) (U : ℝ → ι → unitary A)
    (hU : ∀ t, HasDerivAt (fun t j => (U t j : A))
      (PolynomialFlow.field S h (fun j => (U t j : A))) t)
    (w : FreeGroup ι) (B : ℝ)
    (hb : ∀ t, ‖hamiltonianLinear S (U t) (freeCocycle h w - Finsupp.single 1 1)‖ ≤ B) :
    ‖wordHom (U 1) w - NormedSpace.exp (Complex.I • S) * wordHom (U 0) w‖ ≤ B := by
  apply zz15 S hS (fun t => FreeGroup.lift (U t) w)
    (fun t => hamiltonianLinear S (U t) (freeCocycle h w))
    (fun t => hasDerivAt_wordHom_cocycle S hS h U hU w t)
  intro t _ht
  simpa only [map_sub, FreeGroupFactorMain.hamiltonianLinear_single_one] using hb t

end UnitaryEvaluation

section
open UnitaryEvaluation

variable {ι : Type uι} [Fintype ι] [DecidableEq ι]

omit [Fintype ι] [DecidableEq ι] in
theorem wordHom_extend_none_zpow {A : Type uA} [CStarAlgebra A]
    (U : ι → unitary A) (C : unitary A) (m : ℤ) :
    wordHom (extendUnitary U C) (FreeGroup.of none ^ m) = ((C^m : unitary A) : A) := by
  change ((FreeGroup.lift (extendUnitary U C) (FreeGroup.of none ^ m) : unitary A) : A) = _
  simp only [map_zpow, FreeGroup.lift_apply_of, extendUnitary, Option.elim_none]

omit [Fintype ι] [DecidableEq ι] in
theorem flow_iso_fix_laurent (l : ℤ →₀ ℂ)
    (U : ι → unitary (groupVonNeumann (FreeGroup (Option ι))))
    (Φ : groupVonNeumann (FreeGroup (Option ι)) ≃⋆ₐ[ℂ] groupVonNeumann (FreeGroup (Option ι)))
    (hΦ : ∀ g, Φ (groupUnitary g) = wordHom (extendUnitary U (generatorUnitary (none : Option ι))) g) :
    Φ (laurentValue (generatorUnitary (none : Option ι)) l) =
      laurentValue (generatorUnitary (none : Option ι)) l := by
  classical
  conv_lhs => rw [laurentValue_group]
  simp only [groupLaurent, Finsupp.sum, map_sum, map_smul, hΦ, wordHom_extend_none_zpow]
  rfl

omit [Fintype ι] in
theorem flow_iso_hamiltonian_bound (l : ℤ →₀ ℂ) (h0 : l 0 = 0)
    (hS : IsSelfAdjoint (laurentValue (generatorUnitary (none : Option ι)) l))
    (K : ℝ) (hK : 0 ≤ K) (hn : ‖laurentValue (generatorUnitary (none : Option ι)) l‖ ≤ K)
    (U : ι → unitary (groupVonNeumann (FreeGroup (Option ι))))
    (Φ : groupVonNeumann (FreeGroup (Option ι)) ≃⋆ₐ[ℂ] groupVonNeumann (FreeGroup (Option ι)))
    (hΦ : ∀ g, Φ (groupUnitary g) = wordHom (extendUnitary U (generatorUnitary (none : Option ι))) g)
    (k : FreeGroup ι →₀ ℝ) :
    ‖hamiltonianLinear (laurentValue (generatorUnitary (none : Option ι)) l) U k‖ ≤
      3*K*Real.sqrt (k.sum (fun _ r => r^2)) := by
  have hword (g : FreeGroup ι) :
      Φ (wordHom (fun j => generatorUnitary (some j)) g) = wordHom U g := by
    rw [wordHom_original, hΦ, wordHom_extend]
  rw [hamiltonianLinear_norm_map Φ
    (laurentValue (generatorUnitary (none : Option ι)) l)
    (flow_iso_fix_laurent l U Φ hΦ) (fun j => generatorUnitary (some j)) U hword k]
  exact hamiltonianLinear_original_bound l h0 hS K hK hn k

theorem laurent_bounded_flow
    (h : ι → FreeGroup ι →₀ ℝ) (l : ℤ →₀ ℂ) (h0 : l 0 = 0)
    (hS : IsSelfAdjoint (laurentValue (generatorUnitary (none : Option ι)) l))
    (K : ℝ) (hK : 0 ≤ K) (hn : ‖laurentValue (generatorUnitary (none : Option ι)) l‖ ≤ K) :
    ∃ U : ℝ → ι → unitary (groupVonNeumann (FreeGroup (Option ι))),
      U 0 = (fun j => generatorUnitary (some j)) ∧
      (∀ t, HasDerivAt (fun t j => (U t j : groupVonNeumann (FreeGroup (Option ι))))
        (PolynomialFlow.field (laurentValue (generatorUnitary (none : Option ι)) l) h
          (fun j => (U t j : groupVonNeumann (FreeGroup (Option ι))))) t) ∧
      (∀ t k, ‖hamiltonianLinear (laurentValue (generatorUnitary (none : Option ι)) l) (U t) k‖ ≤
        3*K*Real.sqrt (k.sum (fun _ r => r^2))) ∧
      ∃ β : groupVonNeumann (FreeGroup (Option ι)) ≃⋆ₐ[ℂ] groupVonNeumann (FreeGroup (Option ι)),
        (∀ T, canonicalTrace (β T) = canonicalTrace T) ∧
        @Continuous _ _ (groupUltraweakTopology (FreeGroup (Option ι)))
          (groupUltraweakTopology (FreeGroup (Option ι))) β ∧
        ∀ g, β (groupUnitary g) = wordHom (extendUnitary (U 1) (generatorUnitary (none : Option ι))) g := by
  classical
  obtain ⟨X,hU,hX₀,hX,hiso⟩ := laurent_flow_automorphisms h l hS
  let U (t : ℝ) : ι → unitary (groupVonNeumann (FreeGroup (Option ι))) := fun j => ⟨X t j, hU t j⟩
  refine ⟨U,?_,hX,?_,hiso 1⟩
  · funext j
    exact Subtype.ext (congrFun hX₀ j)
  · intro t k
    obtain ⟨Φ,_ht,_hc,hΦ⟩ := hiso t
    exact flow_iso_hamiltonian_bound l h0 hS K hK hn (U t) Φ hΦ k

theorem flow_displacements_from_bounds
    (h : ι → FreeGroup ι →₀ ℝ) (l : ℤ →₀ ℂ)
    (hS : IsSelfAdjoint (laurentValue (generatorUnitary (none : Option ι)) l)) (K : ℝ)
    (U : ℝ → ι → unitary (groupVonNeumann (FreeGroup (Option ι))))
    (hU₀ : U 0 = fun j => generatorUnitary (some j))
    (hX : ∀ t, HasDerivAt (fun t j => (U t j : groupVonNeumann (FreeGroup (Option ι))))
      (PolynomialFlow.field (laurentValue (generatorUnitary (none : Option ι)) l) h
        (fun j => (U t j : groupVonNeumann (FreeGroup (Option ι))))) t)
    (hbound : ∀ t k, ‖hamiltonianLinear (laurentValue (generatorUnitary (none : Option ι)) l) (U t) k‖ ≤
      3*K*Real.sqrt (k.sum (fun _ r => r^2))) :
    (∀ j, ‖(U 1 j : groupVonNeumann (FreeGroup (Option ι))) - groupUnitary (FreeGroup.of (some j))‖ ≤
      3*K*Real.sqrt ((h j).sum (fun _ r => r^2))) ∧
    ∀ w : FreeGroup ι, ‖wordHom (U 1) w - NormedSpace.exp (Complex.I • laurentValue (generatorUnitary (none : Option ι)) l) *
      groupUnitary (FreeGroup.map Option.some w)‖ ≤
      3*K*Real.sqrt ((freeCocycle h w - Finsupp.single 1 1).sum (fun _ r => r^2)) := by
  constructor
  · intro j
    have hd := generator_displacement (laurentValue (generatorUnitary (none : Option ι)) l) h U hX
      (fun j => 3*K*Real.sqrt ((h j).sum (fun _ r => r^2)))
      (fun t j => hbound t (h j)) j
    rw [hU₀] at hd
    exact hd
  · intro w
    have hd := word_displacement (laurentValue (generatorUnitary (none : Option ι)) l) hS h U hX w
      (3*K*Real.sqrt ((freeCocycle h w - Finsupp.single 1 1).sum (fun _ r => r^2)))
      (fun t => hbound t (freeCocycle h w - Finsupp.single 1 1))
    rwa [hU₀, wordHom_original] at hd

theorem laurent_flow_displacement
    (h : ι → FreeGroup ι →₀ ℝ) (l : ℤ →₀ ℂ) (h0 : l 0 = 0)
    (hS : IsSelfAdjoint (laurentValue (generatorUnitary (none : Option ι)) l))
    (K : ℝ) (hK : 0 ≤ K) (hn : ‖laurentValue (generatorUnitary (none : Option ι)) l‖ ≤ K) :
    ∃ β : groupVonNeumann (FreeGroup (Option ι)) ≃⋆ₐ[ℂ] groupVonNeumann (FreeGroup (Option ι)),
      (∀ T, canonicalTrace (β T) = canonicalTrace T) ∧
      @Continuous _ _ (groupUltraweakTopology (FreeGroup (Option ι)))
        (groupUltraweakTopology (FreeGroup (Option ι))) β ∧
      β (groupUnitary (FreeGroup.of none)) = groupUnitary (FreeGroup.of none) ∧
      (∀ j : ι, ‖β (groupUnitary (FreeGroup.of (some j))) - groupUnitary (FreeGroup.of (some j))‖ ≤
        3*K*Real.sqrt ((h j).sum (fun _ r => r^2))) ∧
      ∀ w : FreeGroup ι, ‖β (groupUnitary (FreeGroup.map Option.some w)) -
        NormedSpace.exp (Complex.I • laurentValue (generatorUnitary (none : Option ι)) l) *
          groupUnitary (FreeGroup.map Option.some w)‖ ≤
        3*K*Real.sqrt ((freeCocycle h w - Finsupp.single 1 1).sum (fun _ r => r^2)) := by
  classical
  obtain ⟨U,hU₀,hX,hbound,β,hβt,hβc,hβ⟩ := laurent_bounded_flow (ι := ι) h l h0 hS K hK hn
  obtain ⟨hgen,hword⟩ := flow_displacements_from_bounds (ι := ι) h l hS K U hU₀ hX hbound
  refine ⟨β,hβt,hβc,?_,?_,?_⟩
  · exact (hβ (FreeGroup.of (none : Option ι))).trans (wordHom_of _ _)
  · intro j
    rw [hβ]
    simpa only [wordHom_of, extendUnitary, Option.elim_some] using hgen j
  · intro w
    rw [hβ]
    simpa only [wordHom_extend] using hword w

end

def groupL2 {G : Type uG} [Group G] : groupVonNeumann G →L[ℂ] GroupHilbert G :=
  ({ toFun := fun T => (T : GroupOperator G) deltaOne
     map_add' := by intros; rfl
     map_smul' := by intros; rfl } : groupVonNeumann G →ₗ[ℂ] GroupHilbert G).mkContinuous 1 (by
    intro T
    calc
      ‖(T : GroupOperator G) deltaOne‖ ≤ ‖T‖ * ‖(deltaOne : GroupHilbert G)‖ :=
        ContinuousLinearMap.le_opNorm _ _
      _ = 1 * ‖T‖ := by simp [deltaOne, lp.norm_single])

abbrev twoNorm {G : Type uG} [Group G] (T : groupVonNeumann G) : ℝ := ‖groupL2 T‖

@[simp] theorem groupL2_apply {G : Type uG} [Group G] (T : groupVonNeumann G) :
    groupL2 T = (T : GroupOperator G) deltaOne := rfl

theorem twoNorm_le_norm {G : Type uG} [Group G] (T : groupVonNeumann G) :
    twoNorm T ≤ ‖T‖ := by
  calc
    _ ≤ ‖(T : GroupOperator G)‖ * ‖(deltaOne : GroupHilbert G)‖ :=
      ContinuousLinearMap.le_opNorm _ _
    _ = _ := by simp [deltaOne, lp.norm_single]

theorem twoNorm_sq {G : Type uG} [Group G] (T : groupVonNeumann G) :
    (twoNorm T : ℂ)^2 = canonicalTrace (star T*T) := by
  classical
  rw [canonicalTrace_star_mul, ← deltaOne_eq]
  rfl

theorem twoNorm_star {G : Type uG} [Group G] (T : groupVonNeumann G) :
    twoNorm (star T) = twoNorm T := by
  classical
  have hsq : (twoNorm (star T) : ℂ)^2 = (twoNorm T : ℂ)^2 := by
    rw [twoNorm_sq, twoNorm_sq, star_star]
    exact canonicalTrace_mul T (star T)
  have hr := congrArg Complex.re hsq
  norm_cast at hr
  nlinarith [norm_nonneg (groupL2 (star T)), norm_nonneg (groupL2 T)]

theorem zz0l {G : Type uG} [Group G]
    (U : unitary (groupVonNeumann G)) (T : groupVonNeumann G) :
    twoNorm ((U : groupVonNeumann G)*T) = twoNorm T := by
  apply ContinuousLinearMap.norm_map_of_mem_unitary
  exact ⟨congrArg Subtype.val U.property.1, congrArg Subtype.val U.property.2⟩

theorem zz1e {G : Type uG} [Group G]
    (U : unitary (groupVonNeumann G)) (T : groupVonNeumann G) :
    twoNorm (T*(U : groupVonNeumann G)) = twoNorm T := by
  rw [← twoNorm_star, star_mul]
  change twoNorm (((star U : unitary (groupVonNeumann G)) : groupVonNeumann G) * star T) = _
  rw [zz0l, twoNorm_star]

theorem twoNorm_iso {G : Type uG} {H : Type uH} [Group G] [Group H]
    (Φ : groupVonNeumann G ≃⋆ₐ[ℂ] groupVonNeumann H)
    (hΦ : ∀ T, canonicalTrace (Φ T) = canonicalTrace T) (T : groupVonNeumann G) :
    twoNorm (Φ T) = twoNorm T := by
  have hs : Φ (star T) = star (Φ T) := Φ.map_star' T
  have hm : Φ (star T * T) = Φ (star T) * Φ T := Φ.map_mul' (star T) T
  have hsq : (twoNorm (Φ T) : ℂ)^2 = (twoNorm T : ℂ)^2 := by
    rw [twoNorm_sq, twoNorm_sq, ← hs, ← hm, hΦ]
  have hr := congrArg Complex.re hsq
  norm_cast at hr
  nlinarith [norm_nonneg (groupL2 (Φ T)), norm_nonneg (groupL2 T)]

theorem canonicalTrace_star {G : Type uG} [Group G] (T : groupVonNeumann G) :
    canonicalTrace (star T) = star (canonicalTrace T) := by
  classical
  have hh := groupVN_star_coefficient T 1
  change ((star T : GroupOperator G) (lp.single 2 1 1)) 1 =
    (starRingEnd ℂ) (((T : GroupOperator G) (lp.single 2 1 1)) 1)
  simpa only [deltaOne_eq, inv_one] using hh

end

end FreeGroupFactorMain

end OAI
end M_Cocycles

-- ===== module OAI.Analysis.FreeGroupFactor.RadialCoefficients =====
section M_RadialCoefficients
namespace OAI

noncomputable section

universe uE uG uI uι

open Set Metric Filter
open scoped NNReal Topology BigOperators ContDiff

namespace FreeGroupFactorMain

def coefficientSqNorm {G : Type uG} (h : G →₀ ℝ) : ℝ := h.sum (fun _ r => r ^ 2)

@[simp] theorem coefficientSqNorm_zero {G : Type uG} : coefficientSqNorm (0 : G →₀ ℝ) = 0 := by
  simp [coefficientSqNorm]

@[simp] theorem coefficientSqNorm_single {G : Type uG} (g : G) (c : ℝ) :
    coefficientSqNorm (Finsupp.single g c) = c ^ 2 := by
  simp [coefficientSqNorm]

@[simp] theorem zz00 {G : Type uG} (c : ℝ) (h : G →₀ ℝ) :
    coefficientSqNorm (c • h) = c ^ 2 * coefficientSqNorm h := by
  classical
  rw [coefficientSqNorm, Finsupp.sum_of_support_subset _ Finsupp.support_smul
    (fun (_ : G) (r : ℝ) => r ^ 2) (by simp)]
  simp [Finsupp.smul_apply, mul_pow, coefficientSqNorm, Finsupp.sum, Finset.mul_sum]

theorem coefficientSqNorm_add_of_disjoint {G : Type uG} (f g : G →₀ ℝ)
    (hfg : Disjoint f.support g.support) :
    coefficientSqNorm (f + g) = coefficientSqNorm f + coefficientSqNorm g := by
  classical
  rw [coefficientSqNorm, Finsupp.sum_of_support_subset _ Finsupp.support_add
      (fun (_ : G) (r : ℝ) => r ^ 2) (by simp),
    coefficientSqNorm, Finsupp.sum_of_support_subset f Finset.subset_union_left
      (fun (_ : G) (r : ℝ) => r ^ 2) (by simp),
    coefficientSqNorm, Finsupp.sum_of_support_subset g Finset.subset_union_right
      (fun (_ : G) (r : ℝ) => r ^ 2) (by simp), ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro a _
  by_cases hf : f a = 0
  · simp [hf]
  · have hg : g a = 0 := by
      by_contra hg
      exact Finset.disjoint_left.mp hfg (Finsupp.mem_support_iff.mpr hf)
        (Finsupp.mem_support_iff.mpr hg)
    simp [hg]

theorem zz0d {I : Type uI} {G : Type uG} (s : Finset I) (f : I → G →₀ ℝ)
    (hf : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → Disjoint (f i).support (f j).support) :
    coefficientSqNorm (∑ i ∈ s, f i) = ∑ i ∈ s, coefficientSqNorm (f i) := by
  classical
  revert hf
  induction s using Finset.induction_on with
  | empty => intro _; simp
  | @insert a s ha ih =>
    intro hf
    rw [Finset.sum_insert ha, Finset.sum_insert ha, coefficientSqNorm_add_of_disjoint]
    · exact congrArg (coefficientSqNorm (f a) + ·) (ih (fun i hi j hj hij =>
        hf i (Finset.mem_insert_of_mem hi) j (Finset.mem_insert_of_mem hj) hij))
    · apply Finset.disjoint_left.mpr
      intro g hg hs
      obtain ⟨i, hi, hgi⟩ := Finsupp.mem_support_finsetSum g hs
      have hai : a ≠ i := by intro h; exact ha (h.symm ▸ hi)
      exact Finset.disjoint_left.mp (hf a (Finset.mem_insert_self ..) i
        (Finset.mem_insert_of_mem hi) hai) hg hgi

theorem zz0a {I : Type uI} {G : Type uG} (s : Finset I) (f : I → G →₀ ℝ) :
    coefficientSqNorm (∑ i ∈ s, f i) ≤ (s.card : ℝ) * ∑ i ∈ s, coefficientSqNorm (f i) := by
  classical
  let t := s.biUnion (fun i => (f i).support)
  have hsupp (i : I) (hi : i ∈ s) : (f i).support ⊆ t :=
    Finset.subset_biUnion_of_mem (fun i => (f i).support) hi
  have hsum : (∑ i ∈ s, f i).support ⊆ t := by
    intro g hg
    obtain ⟨i, hi, hgi⟩ := Finsupp.mem_support_finsetSum g hg
    exact hsupp i hi hgi
  rw [coefficientSqNorm, Finsupp.sum_of_support_subset _ hsum _ (by simp)]
  have hq (g : G) : ((∑ i ∈ s, f i) g) ^ 2 ≤
      (s.card : ℝ) * ∑ i ∈ s, (f i g) ^ 2 := by
    simpa using Finset.sum_mul_sq_le_sq_mul_sq s (fun _ => (1 : ℝ)) (fun i => f i g)
  calc
    _ ≤ ∑ g ∈ t, (s.card : ℝ) * ∑ i ∈ s, (f i g) ^ 2 := Finset.sum_le_sum (fun g _ => hq g)
    _ = (s.card : ℝ) * ∑ i ∈ s, ∑ g ∈ t, (f i g) ^ 2 := by
      rw [← Finset.mul_sum, Finset.sum_comm]
    _ = _ := by
      congr 1
      apply Finset.sum_congr rfl
      intro i hi
      exact (Finsupp.sum_of_support_subset (f i) (hsupp i hi)
        (fun (_ : G) (r : ℝ) => r ^ 2) (by simp)).symm

theorem zz0n {G : Type uG} (f g : G →₀ ℝ) :
    coefficientSqNorm (f + g) ≤ 2 * (coefficientSqNorm f + coefficientSqNorm g) := by
  simpa using zz0a (Finset.univ : Finset Bool) (fun b => if b then f else g)

namespace Radial

section
variable {ι : Type uι} [DecidableEq ι] [Fintype ι]

def paths (i : ι) : ℕ → Finset (List ι)
  | 0 => {[]}
  | k + 1 => (Finset.univ.erase i).biUnion (fun j => (paths j k).image (List.cons j))

def sphere : ℕ → Finset (List ι)
  | 0 => {[]}
  | k + 1 => Finset.univ.biUnion (fun j : ι => (paths j k).image (List.cons j))

theorem paths_mem_length (i : ι) (k : ℕ) {w : List ι} (hw : w ∈ paths i k) :
    w.length = k := by
  induction k generalizing i w with
  | zero => simpa [paths] using hw
  | succ k ih =>
    simp only [paths, Finset.mem_biUnion, Finset.mem_image] at hw
    obtain ⟨j, _, v, hv, rfl⟩ := hw
    simp [ih j hv]

theorem sphere_mem_length (k : ℕ) {w : List ι} (hw : w ∈ sphere (ι := ι) k) :
    w.length = k := by
  cases k with
  | zero => simpa [sphere] using hw
  | succ k =>
    simp only [sphere, Finset.mem_biUnion, Finset.mem_image] at hw
    obtain ⟨j, _, v, hv, rfl⟩ := hw
    simp [paths_mem_length j k hv]

omit [Fintype ι] in
theorem zz0i {i j : ι} (hij : i ≠ j) (s t : Finset (List ι)) :
    Disjoint (s.image (List.cons i)) (t.image (List.cons j)) := by
  apply Finset.disjoint_left.mpr
  intro w hw ht
  obtain ⟨v, _, rfl⟩ := Finset.mem_image.mp hw
  obtain ⟨u, _, hu⟩ := Finset.mem_image.mp ht
  exact hij (List.cons.inj hu).1.symm

theorem card_paths (i : ι) (k : ℕ) :
    (paths i k).card = (Fintype.card ι - 1) ^ k := by
  induction k generalizing i with
  | zero => simp [paths]
  | succ k ih =>
    rw [paths, Finset.card_biUnion]
    · simp only [Finset.card_image_of_injective _ (fun _ _ h => (List.cons.inj h).2), ih]
      simp [pow_succ, Nat.mul_comm]
    · intro a _ b _ hab
      exact zz0i hab _ _

theorem card_sphere_succ (k : ℕ) :
    (sphere (ι := ι) (k + 1)).card = Fintype.card ι * (Fintype.card ι - 1) ^ k := by
  rw [sphere, Finset.card_biUnion]
  · simp only [Finset.card_image_of_injective _ (fun _ _ h => (List.cons.inj h).2), card_paths]
    simp
  · intro a _ b _ hab
    exact zz0i hab _ _

def signed (b : Bool) : List ι → List (ι × Bool)
  | [] => []
  | i :: w => (i, b) :: signed (!b) w

omit [DecidableEq ι] [Fintype ι] in
@[simp] theorem signed_length (b : Bool) (w : List ι) : (signed b w).length = w.length := by
  induction w generalizing b with
  | nil => rfl
  | cons i w ih => simp [signed, ih]

omit [DecidableEq ι] [Fintype ι] in
@[simp] theorem signed_map_fst (b : Bool) (w : List ι) :
    (signed b w).map Prod.fst = w := by
  induction w generalizing b with
  | nil => rfl
  | cons i w ih => simp [signed, ih]

omit [DecidableEq ι] [Fintype ι] in
theorem signed_injective (b : Bool) : Function.Injective (signed (ι := ι) b) := by
  intro u v huv
  simpa using congrArg (List.map Prod.fst) huv

theorem signed_reduced_paths (b : Bool) (i : ι) (k : ℕ) {w : List ι}
    (hw : w ∈ paths i k) : FreeGroup.IsReduced ((i, b) :: signed (!b) w) := by
  induction k generalizing b i w with
  | zero =>
    have : w = [] := by simpa [paths] using hw
    subst w
    exact FreeGroup.IsReduced.singleton
  | succ k ih =>
    simp only [paths, Finset.mem_biUnion, Finset.mem_image, Finset.mem_erase,
      Finset.mem_univ, and_true] at hw
    obtain ⟨j, hji, v, hv, rfl⟩ := hw
    rw [signed, FreeGroup.isReduced_cons_cons]
    exact ⟨fun hij => False.elim (hji hij.symm), ih (!b) j hv⟩

theorem signed_reduced_sphere (b : Bool) (k : ℕ) {w : List ι}
    (hw : w ∈ sphere (ι := ι) k) : FreeGroup.IsReduced (signed b w) := by
  cases k with
  | zero =>
    have : w = [] := by simpa [sphere] using hw
    subst w
    exact FreeGroup.IsReduced.nil
  | succ k =>
    simp only [sphere, Finset.mem_biUnion, Finset.mem_image] at hw
    obtain ⟨j, _, v, hv, rfl⟩ := hw
    exact signed_reduced_paths b j k hv

def vertex (b : Bool) (w : List ι) : FreeGroup ι := FreeGroup.mk (signed b w)

theorem toWord_vertex (b : Bool) (k : ℕ) {w : List ι}
    (hw : w ∈ sphere (ι := ι) k) : (vertex b w).toWord = signed b w := by
  rw [vertex, FreeGroup.toWord_mk, (signed_reduced_sphere b k hw).reduce_eq]

theorem vertex_injOn (b : Bool) (k : ℕ) :
    Set.InjOn (vertex (ι := ι) b) (↑(sphere (ι := ι) k) : Set (List ι)) := by
  intro u hu v hv huv
  have hh := congrArg FreeGroup.toWord huv
  rw [toWord_vertex b k hu, toWord_vertex b k hv] at hh
  exact signed_injective b hh

theorem sum_sphere_succ {E : Type uE} [AddCommMonoid E] (f : List ι → E) (k : ℕ) :
    ∑ w ∈ sphere (ι := ι) (k + 1), f w =
      ∑ j : ι, ∑ w ∈ paths j k, f (j :: w) := by
  rw [sphere, Finset.sum_biUnion (fun i _ j _ hij => zz0i hij _ _)]
  apply Finset.sum_congr rfl
  intro j _
  exact Finset.sum_image (fun _ _ _ _ h => (List.cons.inj h).2)

theorem sum_paths_succ {E : Type uE} [AddCommMonoid E] (f : List ι → E) (i : ι) (k : ℕ) :
    ∑ w ∈ paths i (k + 1), f w =
      ∑ j ∈ Finset.univ.erase i, ∑ w ∈ paths j k, f (j :: w) := by
  rw [paths, Finset.sum_biUnion (fun a _ b _ hab => zz0i hab _ _)]
  apply Finset.sum_congr rfl
  intro j _
  exact Finset.sum_image (fun _ _ _ _ h => (List.cons.inj h).2)

omit [DecidableEq ι] [Fintype ι] in
@[simp] theorem vertex_nil (b : Bool) : vertex (ι := ι) b [] = 1 := rfl

omit [DecidableEq ι] [Fintype ι] in
@[simp] theorem vertex_cons_true (i : ι) (w : List ι) :
    vertex true (i :: w) = FreeGroup.of i * vertex false w := by
  rfl

omit [DecidableEq ι] [Fintype ι] in
@[simp] theorem vertex_cons_false (i : ι) (w : List ι) :
    vertex false (i :: w) = (FreeGroup.of i)⁻¹ * vertex true w := by
  rfl

def shell (b : Bool) (k : ℕ) : FreeGroup ι →₀ ℝ :=
  ∑ w ∈ sphere k, Finsupp.single (vertex b w) 1

def shift (g : FreeGroup ι) : (FreeGroup ι →₀ ℝ) →ₗ[ℝ] (FreeGroup ι →₀ ℝ) :=
  (Finsupp.domLCongr (Equiv.mulLeft g)).toLinearMap

omit [DecidableEq ι] [Fintype ι] in
@[simp] theorem shift_single (g a : FreeGroup ι) (r : ℝ) :
    shift g (Finsupp.single a r) = Finsupp.single (g * a) r := by
  exact Finsupp.equivMapDomain_single (Equiv.mulLeft g) a r

def sumShift : (FreeGroup ι →₀ ℝ) →ₗ[ℝ] (FreeGroup ι →₀ ℝ) :=
  ∑ i : ι, shift (FreeGroup.of i)

omit [DecidableEq ι] in
@[simp] theorem sumShift_apply (h : FreeGroup ι →₀ ℝ) :
    sumShift h = ∑ i : ι, shift (FreeGroup.of i) h := by
  simp [sumShift]

@[simp] theorem shell_zero (b : Bool) : shell (ι := ι) b 0 = Finsupp.single 1 1 := by
  simp [shell, sphere]

theorem shell_succ (b : Bool) (k : ℕ) :
    shell (ι := ι) b (k + 1) =
      ∑ j : ι, ∑ w ∈ paths j k, Finsupp.single (vertex b (j :: w)) 1 := by
  exact sum_sphere_succ _ _

theorem outward_shell (k : ℕ) :
    (∑ j : ι, ∑ w ∈ paths j k, ∑ i ∈ Finset.univ.erase j,
      Finsupp.single (FreeGroup.of i * vertex false (j :: w)) (1 : ℝ)) =
        shell (ι := ι) true (k + 2) := by
  rw [shell_succ]
  simp only [sum_paths_succ]
  simp_rw [vertex_cons_true]
  simp_rw [Finset.sum_comm (s := paths _ _) (t := Finset.univ.erase _)]
  apply Finset.sum_comm'
  intro x y
  simp [ne_comm, and_comm]

theorem sumShift_shell (k : ℕ) :
    sumShift (shell (ι := ι) false (k + 1)) =
      (∑ j : ι, ∑ w ∈ paths j k, Finsupp.single (vertex true w) (1 : ℝ)) +
        shell (ι := ι) true (k + 2) := by
  rw [shell_succ, map_sum]
  simp only [map_sum, sumShift_apply, shift_single]
  have hs (j : ι) (w : List ι) :
      (∑ i : ι, Finsupp.single (FreeGroup.of i * vertex false (j :: w)) (1 : ℝ)) =
        Finsupp.single (vertex true w) 1 +
          ∑ i ∈ Finset.univ.erase j,
            Finsupp.single (FreeGroup.of i * vertex false (j :: w)) 1 := by
    rw [← Finset.sum_erase_add _ _ (Finset.mem_univ j)]
    simp [add_comm, vertex_cons_false]
  simp_rw [hs, Finset.sum_add_distrib]
  rw [outward_shell]

theorem sumShift_shell_one :
    sumShift (shell (ι := ι) false 1) =
      (Fintype.card ι : ℝ) • Finsupp.single 1 1 + shell (ι := ι) true 2 := by
  rw [show 1 = 0 + 1 from rfl, sumShift_shell]
  simp [paths, Nat.cast_smul_eq_nsmul]

theorem inward_shell [Nonempty ι] (k : ℕ) :
    (∑ j : ι, ∑ w ∈ paths j (k + 1), Finsupp.single (vertex true w) (1 : ℝ)) =
      ((Fintype.card ι - 1 : ℕ) : ℝ) • shell (ι := ι) true (k + 1) := by
  simp_rw [sum_paths_succ, Finset.sum_erase_eq_sub (Finset.mem_univ _)]
  rw [Finset.sum_sub_distrib]
  simp only [Finset.sum_const, Finset.card_univ]
  rw [← shell_succ, ← Nat.cast_smul_eq_nsmul ℝ, Nat.cast_sub Fintype.card_pos,
      Nat.cast_one, sub_smul, one_smul]

theorem sumShift_shell_succ [Nonempty ι] (k : ℕ) :
    sumShift (shell (ι := ι) false (k + 2)) =
      ((Fintype.card ι - 1 : ℕ) : ℝ) • shell (ι := ι) true (k + 1) +
        shell (ι := ι) true (k + 3) := by
  rw [show k + 2 = (k + 1) + 1 from rfl, sumShift_shell, inward_shell]

def vertices (b : Bool) (k : ℕ) : Finset (FreeGroup ι) :=
  (sphere k).image (vertex b)

theorem shell_eq_sum_vertices (b : Bool) (k : ℕ) :
    shell (ι := ι) b k = ∑ g ∈ vertices b k, Finsupp.single g 1 := by
  rw [vertices, Finset.sum_image (vertex_injOn b k)]
  rfl

@[simp] theorem shell_apply (b : Bool) (k : ℕ) (g : FreeGroup ι) :
    shell (ι := ι) b k g = if g ∈ vertices b k then 1 else 0 := by
  rw [shell_eq_sum_vertices]
  simp [Finsupp.single_apply]

@[simp] theorem shell_support (b : Bool) (k : ℕ) :
    (shell (ι := ι) b k).support = vertices b k := by
  ext g
  simp only [Finsupp.mem_support_iff, shell_apply]
  split_ifs <;> simp_all

theorem card_vertices (b : Bool) (k : ℕ) :
    (vertices (ι := ι) b k).card = (sphere (ι := ι) k).card :=
  Finset.card_image_iff.mpr (vertex_injOn b k)

theorem vertices_disjoint (b c : Bool) {k l : ℕ} (hkl : k ≠ l) :
    Disjoint (vertices (ι := ι) b k) (vertices (ι := ι) c l) := by
  apply Finset.disjoint_left.mpr
  intro g hg hk
  obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hg
  obtain ⟨v, hv, hveq⟩ := Finset.mem_image.mp hk
  have heq := congrArg (fun x : FreeGroup ι => x.toWord.length) hveq
  rw [toWord_vertex c l hv, toWord_vertex b k hu, signed_length,
    signed_length, sphere_mem_length l hv, sphere_mem_length k hu] at heq
  exact hkl heq.symm

end

def rightShell (m k : ℕ) : FreeGroup (Fin m) →₀ ℝ :=
  (1 / ((m : ℝ) * ((m : ℝ) - 1) ^ k)) • shell false (2 * k + 1)

def leftShell (m k : ℕ) : FreeGroup (Fin m) →₀ ℝ :=
  (1 / ((m : ℝ) * ((m : ℝ) - 1) ^ k)) • shell true (2 * k + 2)

theorem sqNorm_shell_succ (m k : ℕ) (hm : 1 ≤ m) (b : Bool) :
    coefficientSqNorm (shell (ι := Fin m) b (k + 1)) =
      (m : ℝ) * ((m : ℝ) - 1) ^ k := by
  classical
  rw [coefficientSqNorm, Finsupp.sum, shell_support]
  have hs : (∑ g ∈ vertices (ι := Fin m) b (k + 1), (shell b (k + 1) g) ^ 2) =
      ((vertices (ι := Fin m) b (k + 1)).card : ℝ) := by
    simp only [shell_apply]
    simp
  rw [hs, card_vertices, card_sphere_succ]
  simp [Nat.cast_sub hm]

theorem sumShift_rightShell_zero (m : ℕ) (hm : 2 ≤ m) :
    sumShift (rightShell m 0) = Finsupp.single 1 1 + leftShell m 0 := by
  have hm0 : (m : ℝ) ≠ 0 := by exact_mod_cast (by omega : m ≠ 0)
  rw [rightShell, map_smul]
  simp only [mul_zero, zero_add]
  rw [sumShift_shell_one, smul_add, smul_smul]
  simp [leftShell, hm0]

theorem sumShift_rightShell_succ (m k : ℕ) (hm : 2 ≤ m) :
    sumShift (rightShell m (k + 1)) = leftShell m k + leftShell m (k + 1) := by
  let : NeZero m := ⟨by omega⟩
  have hm1 : 1 ≤ m := by omega
  have hm0 : (m : ℝ) ≠ 0 := by exact_mod_cast (by omega : m ≠ 0)
  have hq0 : (m : ℝ) - 1 ≠ 0 := by
    have : (2 : ℝ) ≤ m := by exact_mod_cast hm
    linarith
  rw [rightShell, map_smul, show 2 * (k + 1) + 1 = (2 * k + 1) + 2 by omega,
    sumShift_shell_succ, smul_add, smul_smul]
  simp only [Fintype.card_fin, Nat.cast_sub hm1, Nat.cast_one, leftShell]
  have heq : 1 / ((m : ℝ) * ((m : ℝ) - 1) ^ (k + 1)) * ((m : ℝ) - 1) =
      1 / ((m : ℝ) * ((m : ℝ) - 1) ^ k) := by
    rw [pow_succ]
    field_simp
  rw [heq]
  congr 2

theorem sqNorm_rightShell (m k : ℕ) (hm : 2 ≤ m) :
    coefficientSqNorm (rightShell m k) = 1 / (m : ℝ) := by
  have hm1 : 1 ≤ m := by omega
  have hm0 : (m : ℝ) ≠ 0 := by exact_mod_cast (by omega : m ≠ 0)
  have hq0 : (m : ℝ) - 1 ≠ 0 := by
    have : (2 : ℝ) ≤ m := by exact_mod_cast hm
    linarith
  rw [rightShell, zz00, sqNorm_shell_succ m (2 * k) hm1]
  rw [show 2 * k = k * 2 by omega, pow_mul]
  field_simp

theorem sqNorm_leftShell (m k : ℕ) (hm : 2 ≤ m) :
    coefficientSqNorm (leftShell m k) = ((m : ℝ) - 1) / (m : ℝ) := by
  have hm1 : 1 ≤ m := by omega
  have hm0 : (m : ℝ) ≠ 0 := by exact_mod_cast (by omega : m ≠ 0)
  have hq0 : (m : ℝ) - 1 ≠ 0 := by
    have : (2 : ℝ) ≤ m := by exact_mod_cast hm
    linarith
  rw [leftShell, zz00,
    show 2 * k + 2 = (2 * k + 1) + 1 by omega, sqNorm_shell_succ m (2 * k + 1) hm1,
    pow_succ ((m : ℝ) - 1) (2 * k), show 2 * k = k * 2 by omega, pow_mul]
  field_simp

def partialInverse (m N : ℕ) : FreeGroup (Fin m) →₀ ℝ :=
  ∑ k ∈ Finset.range N, (-1 : ℝ) ^ k • rightShell m k

@[simp] theorem partialInverse_zero (m : ℕ) : partialInverse m 0 = 0 := by
  simp [partialInverse]

theorem partialInverse_succ (m N : ℕ) :
    partialInverse m (N + 1) = partialInverse m N + (-1 : ℝ) ^ N • rightShell m N := by
  exact Finset.sum_range_succ _ _

theorem sumShift_partialInverse (m N : ℕ) (hm : 2 ≤ m) :
    sumShift (partialInverse m (N + 1)) =
      Finsupp.single 1 1 + (-1 : ℝ) ^ N • leftShell m N := by
  induction N with
  | zero => simp only [partialInverse_succ, partialInverse_zero, pow_zero, one_smul,
      zero_add, sumShift_rightShell_zero m hm]
  | succ N ih =>
    rw [partialInverse_succ, map_add, ih, map_smul, sumShift_rightShell_succ m N hm]
    simp only [pow_succ, mul_neg_one, neg_smul, smul_add]
    abel

theorem rightShell_disjoint (m : ℕ) {j k : ℕ} (hjk : j ≠ k) :
    Disjoint (rightShell m j).support (rightShell m k).support := by
  exact Finset.disjoint_of_subset_left Finsupp.support_smul
    (Finset.disjoint_of_subset_right Finsupp.support_smul
      (by rw [shell_support, shell_support]; exact vertices_disjoint _ _ (by omega)))

theorem leftShell_disjoint (m : ℕ) {j k : ℕ} (hjk : j ≠ k) :
    Disjoint (leftShell m j).support (leftShell m k).support := by
  exact Finset.disjoint_of_subset_left Finsupp.support_smul
    (Finset.disjoint_of_subset_right Finsupp.support_smul
      (by rw [shell_support, shell_support]; exact vertices_disjoint _ _ (by omega)))

theorem sqNorm_partialInverse (m N : ℕ) (hm : 2 ≤ m) :
    coefficientSqNorm (partialInverse m N) = (N : ℝ) / m := by
  rw [partialInverse, zz0d]
  · have hsign (k : ℕ) : ((-1 : ℝ) ^ k) ^ 2 = 1 := by
      rw [← pow_mul, Nat.mul_comm, pow_mul]
      norm_num
    simp [zz00, sqNorm_rightShell m _ hm, hsign, div_eq_mul_inv]
  · intro i _ j _ hij
    exact Finset.disjoint_of_subset_left Finsupp.support_smul
      (Finset.disjoint_of_subset_right Finsupp.support_smul (rightShell_disjoint m hij))

def averagedInverse (m N : ℕ) : FreeGroup (Fin m) →₀ ℝ :=
  (1 / (N + 1 : ℝ)) • ∑ k ∈ Finset.range (N + 1), partialInverse m (k + 1)

theorem sumShift_averagedInverse (m N : ℕ) (hm : 2 ≤ m) :
    sumShift (averagedInverse m N) - Finsupp.single 1 1 =
      (1 / (N + 1 : ℝ)) •
        ∑ k ∈ Finset.range (N + 1), (-1 : ℝ) ^ k • leftShell m k := by
  rw [averagedInverse, map_smul, map_sum]
  simp_rw [sumShift_partialInverse m _ hm]
  rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_range,
    smul_add, ← Nat.cast_smul_eq_nsmul ℝ, smul_smul]
  have hN : (N + 1 : ℝ) ≠ 0 := by positivity
  simp [hN]

theorem zz1f (m N : ℕ) (hm : 2 ≤ m) :
    coefficientSqNorm (averagedInverse m N) ≤ (N + 1 : ℝ) / m := by
  have hmpos : (0 : ℝ) < m := by exact_mod_cast (by omega : 0 < m)
  have hNpos : (0 : ℝ) < N + 1 := by positivity
  have hb : coefficientSqNorm (∑ k ∈ Finset.range (N + 1), partialInverse m (k + 1)) ≤
      (N + 1 : ℝ) ^ 2 * ((N + 1 : ℝ) / m) := by
    calc
      _ ≤ ((Finset.range (N + 1)).card : ℝ) *
          ∑ k ∈ Finset.range (N + 1), coefficientSqNorm (partialInverse m (k + 1)) :=
        zz0a _ _
      _ ≤ ((Finset.range (N + 1)).card : ℝ) *
          ∑ _k ∈ Finset.range (N + 1), (N + 1 : ℝ) / m := by
        gcongr with k hk
        rw [sqNorm_partialInverse m (k + 1) hm]
        apply div_le_div_of_nonneg_right _ hmpos.le
        exact_mod_cast (by have := Finset.mem_range.mp hk; omega : k + 1 ≤ N + 1)
      _ = _ := by simp [pow_two, mul_assoc]
  rw [averagedInverse, zz00]
  calc
    _ ≤ (1 / (N + 1 : ℝ)) ^ 2 * ((N + 1 : ℝ) ^ 2 * ((N + 1 : ℝ) / m)) :=
      mul_le_mul_of_nonneg_left hb (sq_nonneg _)
    _ = _ := by field_simp

theorem sqNorm_averagedInverse_residual (m N : ℕ) (hm : 2 ≤ m) :
    coefficientSqNorm (sumShift (averagedInverse m N) - Finsupp.single 1 1) =
      ((m : ℝ) - 1) / ((m : ℝ) * (N + 1 : ℝ)) := by
  rw [sumShift_averagedInverse m N hm, zz00,
    zz0d]
  · have hsign (k : ℕ) : ((-1 : ℝ) ^ k) ^ 2 = 1 := by
      rw [← pow_mul, Nat.mul_comm, pow_mul]
      norm_num
    simp only [zz00, hsign, sqNorm_leftShell m _ hm, one_mul,
      Finset.sum_const, Finset.card_range, nsmul_eq_mul, Nat.cast_add, Nat.cast_one]
    field_simp
  · intro i _ j _ hij
    exact Finset.disjoint_of_subset_left Finsupp.support_smul
      (Finset.disjoint_of_subset_right Finsupp.support_smul (leftShell_disjoint m hij))

theorem sqNorm_averagedInverse_residual_le (m N : ℕ) (hm : 2 ≤ m) :
    coefficientSqNorm (sumShift (averagedInverse m N) - Finsupp.single 1 1) ≤
      1 / (N + 1 : ℝ) := by
  rw [sqNorm_averagedInverse_residual m N hm]
  have hmpos : (0 : ℝ) < m := by exact_mod_cast (by omega : 0 < m)
  have hNpos : (0 : ℝ) < N + 1 := by positivity
  apply (div_le_iff₀ (mul_pos hmpos hNpos)).mpr
  field_simp
  linarith

def prefixSumOperator (m : ℕ) (h : FreeGroup (Fin m) →₀ ℝ) : FreeGroup (Fin m) →₀ ℝ :=
  h + sumShift h

theorem sqNorm_prefixSum_residual_le (m N : ℕ) (hm : 2 ≤ m) :
    coefficientSqNorm (prefixSumOperator m (averagedInverse m N) - Finsupp.single 1 1) ≤
      2 * ((N + 1 : ℝ) / m + 1 / (N + 1 : ℝ)) := by
  rw [prefixSumOperator, add_sub_assoc]
  exact (zz0n _ _).trans
    (mul_le_mul_of_nonneg_left
      (add_le_add (zz1f m N hm)
        (sqNorm_averagedInverse_residual_le m N hm)) (by norm_num))

theorem exists_small_prefix_inverse (ε : ℝ) (hε : 0 < ε) :
    ∃ m : ℕ, 2 ≤ m ∧ ∃ h : FreeGroup (Fin m) →₀ ℝ,
      coefficientSqNorm h < ε ∧
        coefficientSqNorm (prefixSumOperator m h - Finsupp.single 1 1) < ε := by
  obtain ⟨N, hN⟩ := exists_nat_one_div_lt (by positivity : 0 < ε / 4)
  obtain ⟨m, hm⟩ := exists_nat_gt (max (2 : ℝ) (4 * (N + 1 : ℝ) / ε))
  have hm2 : 2 ≤ m := by
    have := (le_max_left (2 : ℝ) _).trans_lt hm
    exact_mod_cast this.le
  have hmpos : (0 : ℝ) < m := by exact_mod_cast (by omega : 0 < m)
  have hsmall : (N + 1 : ℝ) / m < ε / 4 := by
    apply (div_lt_iff₀ hmpos).mpr
    have h := (le_max_right (2 : ℝ) _).trans_lt hm
    have h' := (div_lt_iff₀ hε).mp h
    nlinarith
  refine ⟨m, hm2, averagedInverse m N, ?_, ?_⟩
  · exact (zz1f m N hm2).trans_lt (hsmall.trans (by linarith))
  · exact (sqNorm_prefixSum_residual_le m N hm2).trans_lt (by linarith)

end Radial
end FreeGroupFactorMain

end

end OAI
end M_RadialCoefficients

-- ===== module OAI.Analysis.FreeGroupFactor.SmallCocycle =====
section M_SmallCocycle
namespace OAI

noncomputable section

universe uG uH uι

open Set Metric Filter
open scoped NNReal Topology BigOperators ContDiff

namespace FreeGroupFactorMain

def coefficientNorm {G : Type uG} (h : Coeff G) : ℝ :=
  Real.sqrt (h.sum (fun _ r => r ^ 2))

theorem zz0s {ι : Type uι} (h : ι → Coeff (FreeGroup ι))
    (g : FreeGroup ι) (hg : freeCocycle h g = 0) (k : ℕ) :
    freeCocycle h (g ^ k) = 0 := by
  induction k with
  | zero => simp
  | succ k ih => simp [pow_succ, zz05, ih, hg]

def firstCoefficients {n : ℕ} (h : Coeff (FreeGroup (Fin n))) :
    Fin n → Coeff (FreeGroup (Fin n)) := fun i => if i.val = 0 then h else 0

def sourceA (n : ℕ) (hn : 3 ≤ n) : FreeGroup (Fin n) :=
  FreeGroup.of ⟨0, by omega⟩

def sourceB (n : ℕ) (hn : 3 ≤ n) (j : ℕ) : FreeGroup (Fin n) :=
  (FreeGroup.of ⟨1, by omega⟩) ^ j * FreeGroup.of ⟨2, by omega⟩ *
    ((FreeGroup.of ⟨1, by omega⟩) ^ j)⁻¹

def sourcePrefix (n : ℕ) (hn : 3 ≤ n) : ℕ → FreeGroup (Fin n)
  | 0 => 1
  | k + 1 => sourcePrefix n hn k * (sourceA n hn * sourceB n hn (k + 1))

def sourceWord (n : ℕ) (hn : 3 ≤ n) (m : ℕ) : FreeGroup (Fin n) :=
  sourcePrefix n hn m * sourceA n hn

@[simp] theorem freeCocycle_sourceA (n : ℕ) (hn : 3 ≤ n)
    (h : Coeff (FreeGroup (Fin n))) :
    freeCocycle (firstCoefficients h) (sourceA n hn) = h := by
  simp [sourceA, firstCoefficients]

@[simp] theorem freeCocycle_sourceB (n : ℕ) (hn : 3 ≤ n)
    (h : Coeff (FreeGroup (Fin n))) (j : ℕ) :
    freeCocycle (firstCoefficients h) (sourceB n hn j) = 0 := by
  have hg : freeCocycle (firstCoefficients h)
      (FreeGroup.of (⟨1, by omega⟩ : Fin n)) = 0 := by
    simp [firstCoefficients]
  have hz := zz0s (firstCoefficients h) _ hg j
  simp [sourceB, zz05, freeCocycle_inv, hz, firstCoefficients]

theorem freeCocycle_sourcePrefix (n : ℕ) (hn : 3 ≤ n)
    (h : Coeff (FreeGroup (Fin n))) (m : ℕ) :
    freeCocycle (firstCoefficients h) (sourcePrefix n hn m) =
      ∑ j ∈ Finset.range m, coefficientShift (sourcePrefix n hn j) h := by
  induction m with
  | zero => simp [sourcePrefix]
  | succ m ih =>
    rw [sourcePrefix, zz05, zz05]
    simp [ih, Finset.sum_range_succ]

theorem freeCocycle_sourceWord (n : ℕ) (hn : 3 ≤ n)
    (h : Coeff (FreeGroup (Fin n))) (m : ℕ) :
    freeCocycle (firstCoefficients h) (sourceWord n hn m) =
      ∑ j ∈ Finset.range (m + 1), coefficientShift (sourcePrefix n hn j) h := by
  rw [sourceWord, zz05, freeCocycle_sourcePrefix, freeCocycle_sourceA,
    Finset.sum_range_succ]

namespace PrefixSeparation

def integerAction : Multiplicative ℤ →* MulAut (FreeGroup ℤ) where
  toFun k := FreeGroup.freeGroupCongr (Equiv.addLeft k.toAdd)
  map_one' := by
    apply MulEquiv.toMonoidHom_injective
    apply FreeGroup.ext_hom
    intro j
    simp [FreeGroup.freeGroupCongr_apply]
  map_mul' k l := by
    apply MulEquiv.toMonoidHom_injective
    apply FreeGroup.ext_hom
    intro j
    simp [FreeGroup.freeGroupCongr_apply, add_assoc]

abbrev Witness := FreeGroup ℤ ⋊[integerAction] Multiplicative ℤ

@[simp] theorem integerAction_of (k : Multiplicative ℤ) (j : ℤ) :
    integerAction k (FreeGroup.of j) = FreeGroup.of (k.toAdd + j) := by
  simp [integerAction, FreeGroup.freeGroupCongr_apply]

def witnessHom (n : ℕ) : FreeGroup (Fin n) →* Witness :=
  FreeGroup.lift (fun i =>
    if i.val = 1 then SemidirectProduct.inr (Multiplicative.ofAdd (1 : ℤ))
    else if i.val = 2 then SemidirectProduct.inl (FreeGroup.of (0 : ℤ)) else 1)

@[simp] theorem witnessHom_sourceA (n : ℕ) (hn : 3 ≤ n) :
    witnessHom n (sourceA n hn) = 1 := by
  simp [witnessHom, sourceA]

@[simp] theorem witnessHom_sourceB (n : ℕ) (hn : 3 ≤ n) (j : ℕ) :
    witnessHom n (sourceB n hn j) = SemidirectProduct.inl (FreeGroup.of (j : ℤ)) := by
  simp only [sourceB, map_mul, map_inv, map_pow]
  simp only [witnessHom, FreeGroup.lift_apply_of, show (2 : ℕ) ≠ 1 by decide, ↓reduceIte]
  rw [← map_pow, ← map_inv, ← SemidirectProduct.inl_aut, integerAction_of]
  simp

def integerPrefix : ℕ → FreeGroup ℤ
  | 0 => 1
  | k + 1 => integerPrefix k * FreeGroup.of (k + 1 : ℤ)

@[simp] theorem witnessHom_sourcePrefix (n : ℕ) (hn : 3 ≤ n) (j : ℕ) :
    witnessHom n (sourcePrefix n hn j) = SemidirectProduct.inl (integerPrefix j) := by
  induction j with
  | zero => simp [sourcePrefix, integerPrefix]
  | succ j ih => simp [sourcePrefix, integerPrefix, ih]

def prefixHom (n : ℕ) (hn : 3 ≤ n) (m : ℕ) : FreeGroup (Fin m) →* FreeGroup (Fin n) :=
  FreeGroup.lift (fun i => sourcePrefix n hn (i.val + 1))

def targetPrefix (m k : ℕ) : FreeGroup (Fin m) :=
  if k = 0 then 1 else if h : k - 1 < m then FreeGroup.of ⟨k - 1, h⟩ else 1

@[simp] theorem targetPrefix_zero (m : ℕ) : targetPrefix m 0 = 1 := by
  simp [targetPrefix]

@[simp] theorem targetPrefix_generator (m : ℕ) (i : Fin m) :
    targetPrefix m (i.val + 1) = FreeGroup.of i := by
  simp [targetPrefix, i.isLt]

def telescopeHom (m : ℕ) : FreeGroup ℤ →* FreeGroup (Fin m) :=
  FreeGroup.lift (fun z => (targetPrefix m (z.toNat - 1))⁻¹ * targetPrefix m z.toNat)

@[simp] theorem telescopeHom_integerPrefix (m j : ℕ) :
    telescopeHom m (integerPrefix j) = targetPrefix m j := by
  induction j with
  | zero => simp [integerPrefix]
  | succ j ih =>
    rw [integerPrefix, map_mul, ih]
    simp [telescopeHom]

theorem witnessHom_prefixHom (n : ℕ) (hn : 3 ≤ n) (m : ℕ) :
    (witnessHom n).comp (prefixHom n hn m) =
      (SemidirectProduct.inl (φ := integerAction)).comp
        (FreeGroup.lift (fun i : Fin m => integerPrefix (i.val + 1))) := by
  apply FreeGroup.ext_hom
  intro i
  simp [prefixHom]

theorem telescope_leftInverse (m : ℕ) :
    (telescopeHom m).comp (FreeGroup.lift (fun i : Fin m => integerPrefix (i.val + 1))) =
      MonoidHom.id (FreeGroup (Fin m)) := by
  ext i
  simp

theorem prefixHom_injective (n : ℕ) (hn : 3 ≤ n) (m : ℕ) :
    Function.Injective (prefixHom n hn m) := by
  intro g h hgh
  have he := congrArg (witnessHom n) hgh
  have hw := witnessHom_prefixHom n hn m
  change ((witnessHom n).comp (prefixHom n hn m)) g =
    ((witnessHom n).comp (prefixHom n hn m)) h at he
  rw [hw] at he
  have he' := SemidirectProduct.inl_injective he
  have he'' := congrArg (telescopeHom m) he'
  change ((telescopeHom m).comp _) g = ((telescopeHom m).comp _) h at he''
  simpa only [telescope_leftInverse, MonoidHom.id_apply] using he''

end PrefixSeparation

def pushCoefficients {G : Type uG} {H : Type uH} [Group G] [Group H] (f : G →* H) :
    (G →₀ ℝ) →ₗ[ℝ] (H →₀ ℝ) := Finsupp.lmapDomain ℝ ℝ f

@[simp] theorem zz0r {G : Type uG} {H : Type uH} [Group G] [Group H]
    (f : G →* H) (g : G) (c : ℝ) :
    pushCoefficients f (Finsupp.single g c) = Finsupp.single (f g) c := by
  exact Finsupp.mapDomain_single

@[simp] theorem coefficientShift_single {G : Type uG} [Group G] (g b : G) (c : ℝ) :
    coefficientShift g (Finsupp.single b c) = Finsupp.single (g * b) c := by
  exact Finsupp.equivMapDomain_single (Equiv.mulLeft g) b c

theorem pushCoefficients_shift {ι : Type uι} {H : Type uH} [Group H]
    (f : FreeGroup ι →* H) (g : FreeGroup ι) (h : FreeGroup ι →₀ ℝ) :
    pushCoefficients f (Radial.shift g h) = coefficientShift (f g) (pushCoefficients f h) := by
  induction h using Finsupp.induction_linear with
  | zero => simp
  | add h k ih ik => simp only [map_add, ih, ik]
  | single b c => simp [Radial.shift_single]

theorem zz0p {G : Type uG} {H : Type uH} [Group G] [Group H]
    (f : G →* H) (hf : Function.Injective f) (h : G →₀ ℝ) :
    coefficientSqNorm (pushCoefficients f h) = coefficientSqNorm h := by
  exact Finsupp.sum_mapDomain_index_inj hf

theorem cocycle_push_prefix_inverse (n : ℕ) (hn : 3 ≤ n) (m : ℕ)
    (h : FreeGroup (Fin m) →₀ ℝ) :
    freeCocycle (firstCoefficients (pushCoefficients (PrefixSeparation.prefixHom n hn m) h))
        (sourceWord n hn m) =
      pushCoefficients (PrefixSeparation.prefixHom n hn m) (Radial.prefixSumOperator m h) := by
  rw [freeCocycle_sourceWord, Finset.sum_range_succ']
  rw [show sourcePrefix n hn 0 = 1 from rfl, zz1b]
  rw [Radial.prefixSumOperator, map_add, Radial.sumShift_apply, map_sum]
  simp_rw [pushCoefficients_shift]
  have hpf (i : Fin m) : PrefixSeparation.prefixHom n hn m (FreeGroup.of i) =
      sourcePrefix n hn (i.val + 1) := by simp [PrefixSeparation.prefixHom]
  simp_rw [hpf]
  rw [Fin.sum_univ_eq_sum_range (fun k => coefficientShift (sourcePrefix n hn (k + 1))
    (pushCoefficients (PrefixSeparation.prefixHom n hn m) h)) m]
  exact add_comm _ _

theorem smallCocycle (n : ℕ) (hn : 3 ≤ n) (η : ℝ) (hη : 0 < η) :
    ∃ (w : FreeGroup (Fin n)) (h : Coeff (FreeGroup (Fin n))),
      coefficientNorm h < η ∧
        coefficientNorm (freeCocycle (firstCoefficients h) w - Finsupp.single 1 1) < η := by
  obtain ⟨m, _hm, h, hh, herr⟩ := Radial.exists_small_prefix_inverse (η ^ 2) (sq_pos_of_pos hη)
  let f := PrefixSeparation.prefixHom n hn m
  have hf : Function.Injective f := PrefixSeparation.prefixHom_injective n hn m
  refine ⟨sourceWord n hn m, pushCoefficients f h, ?_, ?_⟩
  · apply (Real.sqrt_lt' hη).mpr
    change coefficientSqNorm (pushCoefficients f h) < η ^ 2
    rwa [zz0p f hf]
  · apply (Real.sqrt_lt' hη).mpr
    change coefficientSqNorm
        (freeCocycle (firstCoefficients (pushCoefficients f h)) (sourceWord n hn m) -
          Finsupp.single 1 1) < η ^ 2
    rw [cocycle_push_prefix_inverse]
    have hδ : pushCoefficients f (Finsupp.single 1 1) = Finsupp.single 1 1 := by simp
    rw [← hδ, ← map_sub, zz0p f hf]
    exact herr

end FreeGroupFactorMain

end

end OAI
end M_SmallCocycle

-- ===== module OAI.Analysis.FreeGroupFactor.LaurentApproximation =====
section M_LaurentApproximation
namespace OAI

noncomputable section

universe uA uG

open Set Metric Filter
open scoped NNReal Topology BigOperators ContDiff

namespace FreeGroupFactorMain.MobiusLog
variable {A : Type uA} [CommCStarAlgebra A] [Nontrivial A]

theorem norm_neg_smul_star_lt (C : unitary A) {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) :
    ‖-r • star (C : A)‖ < 1 := by
  calc
    ‖-r • star (C : A)‖ = r * ‖(C : A)‖ := by
      rw [norm_smul, norm_star, Real.norm_eq_abs, abs_neg, abs_of_nonneg hr0]
    _ ≤ r * 1 := mul_le_mul_of_nonneg_left (CStarRing.norm_coe_unitary C).le hr0
    _ < 1 := by simpa using hr1

def denominator (C : unitary A) (r : ℝ) (hr0 : 0 ≤ r) (hr1 : r < 1) : Aˣ :=
  Units.oneSub (-r • star (C : A)) (norm_neg_smul_star_lt C hr0 hr1)

@[simp] theorem denominator_coe (C : unitary A) (r : ℝ) (hr0 : 0 ≤ r) (hr1 : r < 1) :
    (denominator C r hr0 hr1 : A) = 1 + r • star (C : A) := by
  simp [denominator, sub_neg_eq_add]

def mobius (C : unitary A) (r : ℝ) (hr0 : 0 ≤ r) (hr1 : r < 1) : unitary A :=
  ⟨((star (denominator C r hr0 hr1)) * (denominator C r hr0 hr1)⁻¹ : Aˣ), by
    apply (Units.mul_inv_mem_unitary _ _).mpr
    rw [star_star, mul_comm]⟩

theorem denominator_add_star_isUnit (C : unitary A) (r : ℝ)
    (hr0 : 0 ≤ r) (hr1 : r < 1) :
    IsUnit ((denominator C r hr0 hr1 : A) + star (denominator C r hr0 hr1 : A)) := by
  have hn : ‖-(r/2) • ((C : A) + star (C : A))‖ < 1 := by
    calc
      _ = (r/2) * ‖(C : A) + star (C : A)‖ := by
        rw [norm_smul, Real.norm_eq_abs, abs_neg, abs_of_nonneg (by positivity)]
      _ ≤ (r/2) * (1+1) := by
        gcongr
        exact (norm_add_le _ _).trans (by
          rw [norm_star]
          exact add_le_add (CStarRing.norm_coe_unitary C).le (CStarRing.norm_coe_unitary C).le)
      _ < 1 := by linarith
  have hu := isUnit_one_sub_of_norm_lt_one hn
  have he : (denominator C r hr0 hr1 : A) + star (denominator C r hr0 hr1 : A) =
      (2 : ℝ) • (1 - (-(r/2) • ((C : A) + star (C : A)))) := by
    simp only [denominator_coe, star_add, star_one, star_smul, star_trivial, star_star]
    module
  rw [he]
  rw [Algebra.smul_def]
  exact ((isUnit_iff_ne_zero.mpr (by norm_num) : IsUnit (2 : ℝ)).map
    (algebraMap ℝ A)).mul hu

theorem mobius_add_one_isUnit (C : unitary A) (r : ℝ)
    (hr0 : 0 ≤ r) (hr1 : r < 1) :
    IsUnit ((mobius C r hr0 hr1 : A) + 1) := by
  have hu := denominator_add_star_isUnit C r hr0 hr1
  have he : ((mobius C r hr0 hr1 : A) + 1) * (denominator C r hr0 hr1 : A) =
      (denominator C r hr0 hr1 : A) + star (denominator C r hr0 hr1 : A) := by
    simp only [mobius, Units.val_mul, Units.coe_star, add_mul, mul_assoc,
      Units.inv_mul, mul_one, one_mul]
    exact add_comm _ _
  rw [← he] at hu
  exact (IsUnit.mul_iff.mp hu).1

theorem mobius_norm_sub_one_lt_two (C : unitary A) (r : ℝ)
    (hr0 : 0 ≤ r) (hr1 : r < 1) :
    ‖(mobius C r hr0 hr1 : A) - 1‖ < 2 := by
  apply (Unitary.norm_sub_one_lt_two_iff (mobius C r hr0 hr1).property).mpr
  rw [spectrum.notMem_iff]
  simpa [sub_eq_add_neg, add_comm] using
    (mobius_add_one_isUnit C r hr0 hr1).neg

theorem mobius_bounded_log (C : unitary A) (r : ℝ)
    (hr0 : 0 ≤ r) (hr1 : r < 1) :
    ∃ S : selfAdjoint A, ‖S‖ ≤ Real.pi ∧ selfAdjoint.expUnitary S = mobius C r hr0 hr1 := by
  exact ⟨Unitary.argSelfAdjoint _, Unitary.norm_argSelfAdjoint_le_pi _,
    expUnitary_argSelfAdjoint (mobius_norm_sub_one_lt_two C r hr0 hr1)⟩

theorem mobius_decomp (C : unitary A) (r : ℝ) (hr0 : 0 ≤ r) (hr1 : r < 1) :
    (mobius C r hr0 hr1 : A) = r • (C : A) +
      (1-r^2) • ((denominator C r hr0 hr1)⁻¹ : Aˣ) := by
  let q := denominator C r hr0 hr1
  have he : (r • (C : A) + (1-r^2) • ((q⁻¹ : Aˣ) : A)) * (q : A) = star (q : A) := by
    rw [add_mul, smul_mul_assoc, smul_mul_assoc, Units.inv_mul, denominator_coe,
      mul_add, mul_one, mul_smul_comm, C.property.2]
    simp only [star_add, star_one, star_smul, star_trivial, star_star, smul_add, smul_smul]
    module
  have hh := congrArg (fun x : A => x * ((q⁻¹ : Aˣ) : A)) he
  simpa only [mul_assoc, Units.mul_inv, mul_one, mobius, Units.val_mul, Units.coe_star]
    using hh.symm

theorem trace_star_mul_denominator_inv (C : unitary A) (τ : A →L[ℂ] ℂ)
    (hτ : ∀ m : ℤ, τ ((C^m : unitary A) : A) = if m = 0 then 1 else 0)
    (r : ℝ) (hr0 : 0 ≤ r) (hr1 : r < 1) :
    τ (star (C : A) * ((denominator C r hr0 hr1)⁻¹ : Aˣ)) = 0 := by
  let t : A := -r • star (C : A)
  have hs := summable_geometric_of_norm_lt_one (norm_neg_smul_star_lt C hr0 hr1)
  change τ (star (C : A) * ∑' m : ℕ, t^m) = _
  rw [← hs.tsum_mul_left, τ.map_tsum (hs.mul_left _)]
  have hz : ∀ m : ℕ, τ (star (C : A) * t^m) = 0 := by
    intro m
    have he : star (C : A) * (star (C : A))^m = ((C^(-(m+1 : ℤ)) : unitary A) : A) := by
      rw [show (m:ℤ)+1 = ((m+1:ℕ):ℤ) by simp, zpow_neg, zpow_natCast,
        ← Unitary.star_eq_inv]
      rw [Unitary.coe_star, SubmonoidClass.coe_pow, star_pow, pow_succ']
    dsimp [t]
    rw [smul_pow, mul_smul_comm, he, τ.map_smul_of_tower]
    rw [hτ, if_neg (by omega), smul_zero]
  change (∑' m : ℕ, τ (star (C : A) * t^m)) = 0
  simp only [hz, tsum_zero]

theorem trace_star_mul_mobius (C : unitary A) (τ : A →L[ℂ] ℂ)
    (hτ : ∀ m : ℤ, τ ((C^m : unitary A) : A) = if m = 0 then 1 else 0)
    (r : ℝ) (hr0 : 0 ≤ r) (hr1 : r < 1) :
    τ (star (C : A) * (mobius C r hr0 hr1 : A)) = (r : ℂ) := by
  rw [mobius_decomp, mul_add, mul_smul_comm, mul_smul_comm, C.property.1,
    map_add, τ.map_smul_of_tower, τ.map_smul_of_tower,
    trace_star_mul_denominator_inv C τ hτ r hr0 hr1]
  have ht : τ 1 = 1 := by simpa using hτ 0
  simp [ht]

end FreeGroupFactorMain.MobiusLog
namespace FreeGroupFactorMain.ElementalMobius
variable {A : Type uA} [CStarAlgebra A] [Nontrivial A]

abbrev unitaryElemental (C : unitary A) : unitary (StarAlgebra.elemental ℂ (C : A)) :=
  ⟨⟨C, StarAlgebra.elemental.self_mem ℂ (C : A)⟩,
    ⟨Subtype.ext C.property.1, Subtype.ext C.property.2⟩⟩

def inclusion (C : unitary A) : (StarAlgebra.elemental ℂ (C : A)) →L[ℂ] A :=
  (StarAlgebra.elemental ℂ (C : A)).subtype.toAlgHom.toLinearMap.mkContinuous 1
    (fun _ => by simp)

omit [Nontrivial A] in
@[simp] theorem inclusion_apply (C : unitary A) (x : StarAlgebra.elemental ℂ (C : A)) :
    inclusion C x = (x : A) := rfl

omit [Nontrivial A] in
theorem unitaryElemental_zpow (C : unitary A) (m : ℤ) :
    (((unitaryElemental C ^ m : unitary (StarAlgebra.elemental ℂ (C : A))) :
      StarAlgebra.elemental ℂ (C : A)) : A) = ((C ^ m : unitary A) : A) := by
  let f : unitary (StarAlgebra.elemental ℂ (C : A)) →* unitary A :=
    Unitary.map (StarMonoidHom.ofClass (StarAlgebra.elemental ℂ (C : A)).subtype)
  exact congrArg (fun u : unitary A => (u : A)) (f.map_zpow (unitaryElemental C) m)

def value (C : unitary A) (r : ℝ) (hr0 : 0 ≤ r) (hr1 : r < 1) : unitary A :=
  Unitary.map (StarMonoidHom.ofClass (StarAlgebra.elemental ℂ (C : A)).subtype)
    (MobiusLog.mobius (unitaryElemental C) r hr0 hr1)

theorem trace (C : unitary A) (τ : A →L[ℂ] ℂ)
    (hτ : ∀ m : ℤ, τ ((C^m : unitary A) : A) = if m = 0 then 1 else 0)
    (r : ℝ) (hr0 : 0 ≤ r) (hr1 : r < 1) :
    τ (star (C : A) * (value C r hr0 hr1 : A)) = r := by
  have ht (m : ℤ) : (τ.comp (inclusion C)) ((unitaryElemental C^m : unitary _) :
      StarAlgebra.elemental ℂ (C : A)) = if m = 0 then 1 else 0 := by
    simp only [ContinuousLinearMap.comp_apply, inclusion_apply, unitaryElemental_zpow, hτ]
  exact MobiusLog.trace_star_mul_mobius (unitaryElemental C) (τ.comp (inclusion C)) ht r hr0 hr1

theorem bounded_log (C : unitary A) (r : ℝ) (hr0 : 0 ≤ r) (hr1 : r < 1) :
    ∃ S : A, S ∈ StarAlgebra.elemental ℂ (C : A) ∧ IsSelfAdjoint S ∧ ‖S‖ ≤ Real.pi ∧
      NormedSpace.exp (Complex.I • S) = (value C r hr0 hr1 : A) := by
  let B := StarAlgebra.elemental ℂ (C : A)
  obtain ⟨S,hSn,hSexp⟩ := MobiusLog.mobius_bounded_log (unitaryElemental C) r hr0 hr1
  have hTsa : IsSelfAdjoint ((S : B) : A) := congrArg (fun x : B => (x : A)) S.property
  refine ⟨((S : B) : A), (S : B).property, hTsa, hSn, ?_⟩
  have hmap := congrArg (fun x : unitary B => ((x : B) : A)) hSexp
  change B.subtype (NormedSpace.exp (Complex.I • (S : B))) = _ at hmap
  let : NormedAlgebra ℚ A := NormedAlgebra.restrictScalars ℚ ℂ A
  let : NormedAlgebra ℚ B := NormedAlgebra.restrictScalars ℚ ℂ B
  rw [NormedSpace.map_exp B.subtype continuous_subtype_val] at hmap
  exact hmap

end FreeGroupFactorMain.ElementalMobius
namespace FreeGroupFactorMain
variable {G : Type uG} [Group G]

@[simp] theorem twoNorm_one : twoNorm (1 : groupVonNeumann G) = 1 := by
  simp [twoNorm, groupL2, deltaOne, lp.norm_single]

@[simp] theorem twoNorm_unitary (U : unitary (groupVonNeumann G)) :
    twoNorm (U : groupVonNeumann G) = 1 := by
  simpa using zz0l U 1

theorem twoNorm_sub_unitary_sq (U V : unitary (groupVonNeumann G)) :
    twoNorm ((U : groupVonNeumann G) - (V : groupVonNeumann G)) ^ 2 =
      2 - 2 * (canonicalTrace (star (U : groupVonNeumann G) * (V : groupVonNeumann G))).re := by
  classical
  unfold twoNorm
  rw [map_sub, norm_sub_sq (𝕜 := ℂ)]
  change (twoNorm (U : groupVonNeumann G))^2 -
    2*(inner ℂ (groupL2 (U : groupVonNeumann G)) (groupL2 (V : groupVonNeumann G))).re +
    (twoNorm (V : groupVonNeumann G))^2 = _
  rw [twoNorm_unitary, twoNorm_unitary, zz04]
  simp only [groupL2_apply, deltaOne_eq]
  ring

def canonicalTraceContinuous : groupVonNeumann G →L[ℂ] ℂ :=
  (canonicalTraceLinear (G := G)).mkContinuous 1 (fun T => by
    change ‖canonicalTrace T‖ ≤ 1 * ‖T‖
    simpa only [one_mul] using zz0x T)

@[simp] theorem canonicalTraceContinuous_apply (T : groupVonNeumann G) :
    canonicalTraceContinuous T = canonicalTrace T := rfl

theorem haar_approx_log (C : unitary (groupVonNeumann G))
    (hτ : ∀ m : ℤ, canonicalTrace ((C^m : unitary (groupVonNeumann G)) : groupVonNeumann G) =
      if m = 0 then 1 else 0)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ S : groupVonNeumann G,
      S ∈ StarAlgebra.elemental ℂ (C : groupVonNeumann G) ∧ IsSelfAdjoint S ∧
      ‖S‖ ≤ Real.pi ∧ twoNorm (NormedSpace.exp (Complex.I • S) - (C : groupVonNeumann G)) < ε := by
  classical
  let r : ℝ := 1 - min (ε^2/4) (1/2)
  have hpos : 0 < min (ε^2/4) (1/2:ℝ) := lt_min (by positivity) (by norm_num)
  have hr0 : 0 ≤ r := by dsimp [r]; have := min_le_right (ε^2/4) (1/2:ℝ); linarith
  have hr1 : r < 1 := by dsimp [r]; linarith
  obtain ⟨S,hSm,hSsa,hSn,hSexp⟩ := ElementalMobius.bounded_log C r hr0 hr1
  refine ⟨S,hSm,hSsa,hSn,?_⟩
  rw [hSexp]
  have he := twoNorm_sub_unitary_sq C (ElementalMobius.value C r hr0 hr1)
  rw [← canonicalTraceContinuous_apply, ElementalMobius.trace C canonicalTraceContinuous hτ r hr0 hr1, Complex.ofReal_re] at he
  have hs : twoNorm ((ElementalMobius.value C r hr0 hr1 : groupVonNeumann G)-(C : groupVonNeumann G)) =
      twoNorm ((C : groupVonNeumann G)-(ElementalMobius.value C r hr0 hr1 : groupVonNeumann G)) := by
    unfold twoNorm
    rw [map_sub, map_sub, norm_sub_rev]
  rw [hs]
  have hm := min_le_left (ε^2/4) (1/2:ℝ)
  dsimp [r] at he
  nlinarith [norm_nonneg (groupL2 ((C : groupVonNeumann G)-(ElementalMobius.value C r hr0 hr1 : groupVonNeumann G)))]

end FreeGroupFactorMain

open scoped BigOperators
namespace FreeGroupFactorMain.LaurentApprox

section
variable {A : Type uA} [CStarAlgebra A]

def value (C : unitary A) (l : ℤ →₀ ℂ) : A :=
  l.sum (fun m c => c • ((C^m : unitary A) : A))

def powers (C : unitary A) : Submonoid A where
  carrier := Set.range (fun m : ℤ => ((C^m : unitary A) : A))
  one_mem' := ⟨0, by simp⟩
  mul_mem' := by
    rintro x y ⟨m, rfl⟩ ⟨n, rfl⟩
    exact ⟨m+n, by simp [zpow_add]⟩

theorem adjoin_mem_span (C : unitary A) {x : A}
    (hx : x ∈ StarAlgebra.adjoin ℂ ({(C : A)} : Set A)) :
    x ∈ Submodule.span ℂ (Set.range (fun m : ℤ => ((C^m : unitary A) : A))) := by
  have hs : Submonoid.closure ({(C : A)} ∪ star ({(C : A)} : Set A)) ≤ powers C := by
    apply Submonoid.closure_le.mpr
    intro y hy
    simp only [Set.mem_union, Set.mem_singleton_iff, Set.star_singleton] at hy
    rcases hy with rfl | rfl
    · exact ⟨1, by simp⟩
    · exact ⟨-1, by change (((C^(-1:ℤ) : unitary A) : A)) = _; simp only [zpow_neg_one]; rfl⟩
  exact Submodule.span_mono hs (by
    rw [← StarAlgebra.adjoin_eq_span]
    exact hx)

theorem approx_selfAdjoint (C : unitary A) {x : A}
    (hx : x ∈ StarAlgebra.elemental ℂ (C : A)) (hsa : IsSelfAdjoint x)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ l : ℤ →₀ ℂ, IsSelfAdjoint (value C l) ∧ ‖value C l - x‖ < ε := by
  change x ∈ closure (StarAlgebra.adjoin ℂ ({(C : A)} : Set A) : Set A) at hx
  obtain ⟨y, hy, hxy⟩ := Metric.mem_closure_iff.mp hx ε hε
  let z : A := (1/2 : ℝ) • (y + star y)
  have hz : z ∈ StarAlgebra.adjoin ℂ ({(C : A)} : Set A) := by
    exact (StarAlgebra.adjoin ℂ ({(C : A)} : Set A)).smul_mem
      (by exact add_mem hy (star_mem hy)) (1/2 : ℝ)
  obtain ⟨l, hl⟩ := Finsupp.mem_span_range_iff_exists_finsupp.mp (adjoin_mem_span C hz)
  have hl' : value C l = z := hl
  refine ⟨l, ?_, ?_⟩
  · rw [hl']
    show star z = z
    simp [z, add_comm]
  · rw [hl']
    have hz' : z - x = (1/2:ℝ) • ((y-x) + star (y-x)) := by
      simp only [z, star_sub, hsa.star_eq]
      module
    rw [hz', norm_smul, Real.norm_eq_abs, abs_of_pos (by norm_num : (0:ℝ)<1/2)]
    have hn := norm_add_le (y-x) (star (y-x))
    rw [norm_star] at hn
    have hh : ‖y-x‖ < ε := by simpa only [dist_eq_norm, norm_sub_rev] using hxy
    nlinarith

@[simp] theorem value_add (C : unitary A) (l k : ℤ →₀ ℂ) :
    value C (l+k) = value C l + value C k :=
  (Finsupp.linearCombination ℂ (fun m : ℤ => ((C^m : unitary A) : A))).map_add l k

@[simp] theorem value_sub (C : unitary A) (l k : ℤ →₀ ℂ) :
    value C (l-k) = value C l - value C k :=
  (Finsupp.linearCombination ℂ (fun m : ℤ => ((C^m : unitary A) : A))).map_sub l k

@[simp] theorem value_single (C : unitary A) (m : ℤ) (c : ℂ) :
    value C (Finsupp.single m c) = c • ((C^m : unitary A) : A) := by
  simp [value]

theorem trace_value (C : unitary A) (τ : A →L[ℂ] ℂ)
    (hτ : ∀ m : ℤ, τ ((C^m : unitary A) : A) = if m = 0 then 1 else 0)
    (l : ℤ →₀ ℂ) : τ (value C l) = l 0 := by
  classical
  simp only [value, Finsupp.sum, map_sum, map_smul, hτ]
  simp [smul_eq_mul, mul_ite, eq_comm]

theorem approx_selfAdjoint_exp (C : unitary A) {x : A}
    (hx : x ∈ StarAlgebra.elemental ℂ (C : A)) (hsa : IsSelfAdjoint x)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ l : ℤ →₀ ℂ, IsSelfAdjoint (value C l) ∧ ‖value C l‖ ≤ ‖x‖+1 ∧
      ‖NormedSpace.exp (Complex.I • value C l) - NormedSpace.exp (Complex.I • x)‖ < ε := by
  have hc : ContinuousAt (fun y : A => NormedSpace.exp (Complex.I • y)) x := by
    exact (NormedSpace.exp_analytic (𝕂 := ℂ) _).continuousAt.comp
      (continuous_const_smul _).continuousAt
  obtain ⟨δ, hδ, hd⟩ := Metric.continuousAt_iff.mp hc ε hε
  obtain ⟨l, hsa', hl⟩ := approx_selfAdjoint C hx hsa (ε := min δ 1) (lt_min hδ (by norm_num))
  refine ⟨l, hsa', ?_, ?_⟩
  · have hh := norm_add_le (value C l-x) x
    rw [sub_add_cancel] at hh
    have := (lt_min_iff.mp hl).2
    linarith
  · simpa only [dist_eq_norm] using
      hd (by simpa only [dist_eq_norm] using (lt_min_iff.mp hl).1)

end

variable {A : Type uA} [CStarAlgebra A] [Nontrivial A]

theorem center (C : unitary A) (τ : A →L[ℂ] ℂ)
    (hτ : ∀ m : ℤ, τ ((C^m : unitary A) : A) = if m = 0 then 1 else 0)
    (hstar : ∀ x, τ (star x) = star (τ x)) (hb : ∀ x, ‖τ x‖ ≤ ‖x‖)
    (l : ℤ →₀ ℂ) (hsa : IsSelfAdjoint (value C l)) (K : ℝ) (hn : ‖value C l‖ ≤ K) :
    ∃ k : ℤ →₀ ℂ, k 0 = 0 ∧ IsSelfAdjoint (value C k) ∧ ‖value C k‖ ≤ 2*K ∧
      ∃ z : unitary ℂ, NormedSpace.exp (Complex.I • value C k) =
        (z : ℂ) • NormedSpace.exp (Complex.I • value C l) := by
  let : NormedAlgebra ℚ A := NormedAlgebra.restrictScalars ℚ ℂ A
  have hre : IsSelfAdjoint (l 0) := by
    change star (l 0) = l 0
    rw [← trace_value C τ hτ l, ← hstar, hsa.star_eq]
  have hbn : ‖l 0‖ ≤ ‖value C l‖ := by rw [← trace_value C τ hτ l]; exact hb _
  let k : ℤ →₀ ℂ := l - Finsupp.single 0 (l 0)
  have hk : value C k = value C l - (l 0) • (1 : A) := by
    simp only [k,value_sub,value_single,zpow_zero,Submonoid.coe_one]
  refine ⟨k,by simp [k],?_,?_,?_⟩
  · rw [hk]
    exact hsa.sub (hre.smul (IsSelfAdjoint.one A))
  · rw [hk]
    calc
      ‖value C l - (l 0) • (1 : A)‖ ≤ ‖value C l‖ + ‖(l 0) • (1 : A)‖ := norm_sub_le _ _
      _ ≤ ‖value C l‖ + ‖l 0‖ := by
        gcongr
        simp only [norm_smul, norm_one, mul_one, le_refl]
      _ ≤ 2*K := by linarith
  · let z : unitary ℂ := selfAdjoint.expUnitary ⟨-(l 0), hre.neg⟩
    refine ⟨z,?_⟩
    have he : NormedSpace.exp ((Complex.I * (-(l 0))) • (1 : A)) = (z : ℂ) • (1 : A) := by
      rw [← Algebra.algebraMap_eq_smul_one, ← NormedSpace.algebraMap_exp_comm]
      exact Algebra.algebraMap_eq_smul_one _
    rw [hk]
    have hs : Complex.I • (value C l - (l 0) • (1 : A)) =
        (Complex.I * (-(l 0))) • (1 : A) + Complex.I • value C l := by module
    rw [hs, NormedSpace.exp_add_of_commute, he, smul_mul_assoc, one_mul]
    exact (Commute.one_left (Complex.I • value C l)).smul_left _

end FreeGroupFactorMain.LaurentApprox

namespace FreeGroupFactorMain
variable {G : Type uG} [Group G]

theorem haar_centered_laurent (C : unitary (groupVonNeumann G))
    (hτ : ∀ m : ℤ, canonicalTrace ((C^m : unitary (groupVonNeumann G)) : groupVonNeumann G) =
      if m = 0 then 1 else 0) {ε : ℝ} (hε : 0 < ε) :
    ∃ k : ℤ →₀ ℂ, k 0 = 0 ∧ IsSelfAdjoint (LaurentApprox.value C k) ∧
      ‖LaurentApprox.value C k‖ ≤ 2*(Real.pi+1) ∧ ∃ z : unitary ℂ,
      twoNorm (NormedSpace.exp (Complex.I • LaurentApprox.value C k) - (z : ℂ) • (C : groupVonNeumann G)) < ε := by
  obtain ⟨S,hSm,hSsa,hSn,hSe⟩ := haar_approx_log C hτ (half_pos hε)
  obtain ⟨l,hlS,hln,hle⟩ := LaurentApprox.approx_selfAdjoint_exp C hSm hSsa (half_pos hε)
  obtain ⟨k,hk0,hkS,hkn,z,hze⟩ := LaurentApprox.center C canonicalTraceContinuous hτ
    canonicalTrace_star zz0x l hlS (Real.pi+1) (hln.trans (by linarith))
  refine ⟨k,hk0,hkS,hkn,z,?_⟩
  have hsmul : (z : ℂ) •
      (NormedSpace.exp (Complex.I • LaurentApprox.value C l) - (C : groupVonNeumann G)) =
      (z : ℂ) • NormedSpace.exp (Complex.I • LaurentApprox.value C l) -
        (z : ℂ) • (C : groupVonNeumann G) :=
    smul_sub (z : ℂ) (NormedSpace.exp (Complex.I • LaurentApprox.value C l))
      (C : groupVonNeumann G)
  rw [hze, ← hsmul]
  change ‖groupL2 ((z : ℂ) • _)‖ < ε
  rw [map_smul, norm_smul, CStarRing.norm_coe_unitary, one_mul]
  have he : NormedSpace.exp (Complex.I • LaurentApprox.value C l) - (C : groupVonNeumann G) =
      (NormedSpace.exp (Complex.I • LaurentApprox.value C l) - NormedSpace.exp (Complex.I • S)) +
      (NormedSpace.exp (Complex.I • S) - (C : groupVonNeumann G)) := by abel
  rw [he, map_add]
  have ht := norm_add_le (groupL2 (NormedSpace.exp (Complex.I • LaurentApprox.value C l) - NormedSpace.exp (Complex.I • S)))
    (groupL2 (NormedSpace.exp (Complex.I • S) - (C : groupVonNeumann G)))
  have hb := twoNorm_le_norm (NormedSpace.exp (Complex.I • LaurentApprox.value C l) - NormedSpace.exp (Complex.I • S))
  change ‖groupL2 (NormedSpace.exp (Complex.I • S) - (C : groupVonNeumann G))‖ < ε/2 at hSe
  linarith

end FreeGroupFactorMain

end

end OAI
end M_LaurentApproximation

-- ===== module OAI.Analysis.FreeGroupFactor.Nielsen =====
section M_Nielsen
namespace OAI

noncomputable section

universe uG uH uι

open Set Metric Filter
open scoped NNReal Topology BigOperators ContDiff

namespace FreeGroupFactorMain
open scoped ENNReal

variable {G : Type uG} [Group G]

@[simp] theorem zz0h [DecidableEq G] (g : G) :
    groupL2 (groupUnitary g) = lp.single 2 g (1 : ℂ) := by
  classical
  ext x
  simp [groupL2, groupUnitary, deltaOne, zz19,
    lp.single_apply, Pi.single_apply, inv_mul_eq_one, eq_comm]

omit [Group G] in
theorem zz11 [DecidableEq G] (K : Submodule ℂ (GroupHilbert G))
    (hK : IsClosed (K : Set (GroupHilbert G)))
    (hsingle : ∀ g : G, lp.single 2 g (1 : ℂ) ∈ K) : ⊤ ≤ K := by
  classical
  intro ξ _hξ
  have hs := lp.hasSum_single (by norm_num : (2 : ℝ≥0∞) ≠ ⊤) ξ
  apply hK.mem_of_tendsto hs
  filter_upwards [] with s
  apply K.sum_mem
  intro g _hg
  have he : lp.single 2 g (ξ g) = (ξ g) • (lp.single 2 g (1 : ℂ) : GroupHilbert G) := by
    ext x
    simp [lp.single_apply, Pi.single_apply]
  rw [he]
  exact K.smul_mem _ (hsingle g)

theorem spatialGroupIso_symm_normal {H : Type uH} [Group H]
    (e : GroupHilbert G ≃ₗᵢ[ℂ] GroupHilbert H)
    (hVN : ∀ T : GroupOperator G,
      T ∈ groupVonNeumann G ↔ e.conjStarAlgEquiv T ∈ groupVonNeumann H) :
    @Continuous _ _ (groupUltraweakTopology H) (groupUltraweakTopology G)
      (spatialGroupIso e hVN).symm := by
  let : TopologicalSpace (GroupOperator G) := ultraweakOperatorTopology G
  let : TopologicalSpace (GroupOperator H) := ultraweakOperatorTopology H
  let : TopologicalSpace (groupVonNeumann G) := groupUltraweakTopology G
  let : TopologicalSpace (groupVonNeumann H) := groupUltraweakTopology H
  apply continuous_induced_rng.mpr
  have hinc : Continuous (fun T : groupVonNeumann H => (T : GroupOperator H)) :=
    continuous_induced_dom
  exact (zz0z e.symm).comp hinc

def gaugedRepresentation (e : G ≃* G) (χ : G →* unitary ℂ) : G →* groupVonNeumann G where
  toFun g := (χ g : ℂ) • groupUnitary (e g)
  map_one' := by
    simp only [map_one, Submonoid.coe_one, one_smul]
    exact Subtype.ext leftRegular_one
  map_mul' g h := by
    simp only [map_mul, Submonoid.coe_mul, smul_mul_smul_comm]
    congr 1
    exact Subtype.ext (zz14 _ _)

@[simp] theorem zz16 (e : G ≃* G) (χ : G →* unitary ℂ) (g : G) :
    gaugedRepresentation e χ g = (χ g : ℂ) • groupUnitary (e g) := rfl

theorem gaugedRepresentation_star (e : G ≃* G) (χ : G →* unitary ℂ) (g : G) :
    star (gaugedRepresentation e χ g) = gaugedRepresentation e χ g⁻¹ := by
  simp only [zz16, star_smul, map_inv]
  have hg : star (groupUnitary (e g)) = groupUnitary ((e g)⁻¹) :=
    Subtype.ext (zz08 _)
  rw [hg]
  congr 1

theorem gaugedRepresentation_trace [DecidableEq G] (e : G ≃* G) (χ : G →* unitary ℂ) (g : G) :
    canonicalTrace (gaugedRepresentation e χ g) = if g = 1 then 1 else 0 := by
  classical
  change canonicalTraceLinear ((χ g : ℂ) • groupUnitary (e g)) = _
  rw [map_smul]
  change (χ g : ℂ) • canonicalTrace (groupUnitary (e g)) = _
  rw [zz02]
  simp only [e.map_eq_one_iff]
  split_ifs with hg
  · subst g; simp
  · simp

theorem gaugedRepresentation_total (e : G ≃* G) (χ : G →* unitary ℂ) :
    ⊤ ≤ (Submodule.span ℂ (Set.range
      (fun g => groupL2 (gaugedRepresentation e χ g)))).topologicalClosure := by
  classical
  let K := (Submodule.span ℂ (Set.range
    (fun g => groupL2 (gaugedRepresentation e χ g)))).topologicalClosure
  apply zz11 K (Submodule.isClosed_topologicalClosure _)
  intro g
  have hg : groupL2 (gaugedRepresentation e χ (e.symm g)) ∈ K :=
    Submodule.le_topologicalClosure _ (Submodule.subset_span ⟨e.symm g,rfl⟩)
  have hs := K.smul_mem (star (χ (e.symm g) : ℂ)) hg
  simp only [zz16, map_smul, zz0h,
    e.apply_symm_apply, smul_smul, (χ (e.symm g)).property.1, one_smul] at hs
  exact hs

theorem gaugedIso (e : G ≃* G) (χ : G →* unitary ℂ) :
    ∃ Φ : groupVonNeumann G ≃⋆ₐ[ℂ] groupVonNeumann G,
      (∀ T, canonicalTrace (Φ T) = canonicalTrace T) ∧
      @Continuous _ _ (groupUltraweakTopology G) (groupUltraweakTopology G) Φ ∧
      @Continuous _ _ (groupUltraweakTopology G) (groupUltraweakTopology G) Φ.symm ∧
      ∀ g, Φ (groupUnitary g) = (χ g : ℂ) • groupUnitary (e g) := by
  classical
  obtain ⟨f,hδ,hρ,hVN⟩ := zz12 (gaugedRepresentation e χ)
    (gaugedRepresentation_star e χ) (gaugedRepresentation_trace e χ)
    (gaugedRepresentation_total e χ)
  refine ⟨spatialGroupIso f hVN, ?_, zz0w f hVN,
    spatialGroupIso_symm_normal f hVN, ?_⟩
  · intro T
    rw [zz01, zz01]
    change inner ℂ deltaOne (f ((T : GroupOperator G) (f.symm deltaOne))) =
      inner ℂ deltaOne ((T : GroupOperator G) deltaOne)
    have hf : f.symm deltaOne = deltaOne := f.injective (by simpa only [f.apply_symm_apply] using hδ.symm)
    rw [hf]
    simpa only [hδ] using f.inner_map_map deltaOne ((T : GroupOperator G) deltaOne)
  · intro g
    apply Subtype.ext
    exact hρ g

variable {ι : Type uι}

def nielsenHom (w : FreeGroup ι) : FreeGroup (Option ι) →* FreeGroup (Option ι) :=
  FreeGroup.lift (fun j => j.elim (FreeGroup.of none * FreeGroup.map Option.some w)
    (fun j => FreeGroup.of (some j)))

@[simp] theorem nielsenHom_of_some (w : FreeGroup ι) (j : ι) :
    nielsenHom w (FreeGroup.of (some j)) = FreeGroup.of (some j) := by
  simp [nielsenHom]

@[simp] theorem nielsenHom_of_none (w : FreeGroup ι) :
    nielsenHom w (FreeGroup.of none) = FreeGroup.of none * FreeGroup.map Option.some w := by
  simp [nielsenHom]

@[simp] theorem nielsenHom_map_some (w v : FreeGroup ι) :
    nielsenHom w (FreeGroup.map Option.some v) = FreeGroup.map Option.some v := by
  have he : (nielsenHom w).comp (FreeGroup.map Option.some) = FreeGroup.map Option.some := by
    apply FreeGroup.ext_hom
    intro j
    simp
  exact DFunLike.congr_fun he v

theorem nielsenHom_inv_comp (w : FreeGroup ι) :
    (nielsenHom w⁻¹).comp (nielsenHom w) = MonoidHom.id _ := by
  apply FreeGroup.ext_hom
  intro j
  cases j <;> simp [mul_assoc]

def nielsenEquiv (w : FreeGroup ι) : FreeGroup (Option ι) ≃* FreeGroup (Option ι) where
  toFun := nielsenHom w
  invFun := nielsenHom w⁻¹
  left_inv g := DFunLike.congr_fun (nielsenHom_inv_comp w) g
  right_inv g := by simpa using DFunLike.congr_fun (nielsenHom_inv_comp w⁻¹) g
  map_mul' := map_mul (nielsenHom w)

theorem gauged_nielsen_iso (w : FreeGroup ι) (z : unitary ℂ) :
    ∃ γ : groupVonNeumann (FreeGroup (Option ι)) ≃⋆ₐ[ℂ] groupVonNeumann (FreeGroup (Option ι)),
      (∀ T, canonicalTrace (γ T) = canonicalTrace T) ∧
      @Continuous _ _ (groupUltraweakTopology (FreeGroup (Option ι)))
        (groupUltraweakTopology (FreeGroup (Option ι))) γ ∧
      @Continuous _ _ (groupUltraweakTopology (FreeGroup (Option ι)))
        (groupUltraweakTopology (FreeGroup (Option ι))) γ.symm ∧
      (∀ j, γ (groupUnitary (FreeGroup.of (some j))) = groupUnitary (FreeGroup.of (some j))) ∧
      γ (groupUnitary (FreeGroup.of none)) =
        (z : ℂ) • (groupUnitary (FreeGroup.of none) * groupUnitary (FreeGroup.map Option.some w)) := by
  let χ : FreeGroup (Option ι) →* unitary ℂ := FreeGroup.lift (fun j => j.elim z (fun _ => 1))
  obtain ⟨γ,ht,hc,hci,hg⟩ := gaugedIso (nielsenEquiv w) χ
  refine ⟨γ,ht,hc,hci,?_,?_⟩
  · intro j
    rw [hg]
    change ((χ (FreeGroup.of (some j)) : unitary ℂ) : ℂ) •
      groupUnitary (nielsenHom w (FreeGroup.of (some j))) = _
    simp only [χ, FreeGroup.lift_apply_of, Option.elim_some, Submonoid.coe_one,
      nielsenHom_of_some, one_smul]
  · rw [hg]
    change ((χ (FreeGroup.of none) : unitary ℂ) : ℂ) •
      groupUnitary (nielsenHom w (FreeGroup.of none)) = _
    simp only [χ, FreeGroup.lift_apply_of, Option.elim_none, nielsenHom_of_none]
    congr 1
    exact Subtype.ext (zz14 _ _)

end FreeGroupFactorMain

end

end OAI
end M_Nielsen

-- ===== module OAI.Analysis.FreeGroupFactor.LocalAutomorphism =====
section M_LocalAutomorphism
namespace OAI

noncomputable section

universe uA uG uι

open Set Metric Filter
open scoped NNReal Topology BigOperators ContDiff

namespace FreeGroupFactorMain.Generation
variable {A : Type uA} [CStarAlgebra A] {ι : Type uι}

def word (U : ι → unitary A) : FreeGroup ι →* A :=
  (unitary A).subtype.comp (FreeGroup.lift U)

@[simp] theorem word_of (U : ι → unitary A) (i : ι) : word U (FreeGroup.of i) = (U i : A) := by
  simp [word]

@[simp] theorem word_inv (U : ι → unitary A) (g : FreeGroup ι) :
    word U g⁻¹ = star (word U g) := by
  change ((FreeGroup.lift U g⁻¹ : unitary A) : A) = _
  rw [map_inv]
  rfl

theorem word_continuous (g : FreeGroup ι) : Continuous (fun U : ι → unitary A => word U g) := by
  induction g using FreeGroup.induction_on with
  | C1 => simpa only [map_one] using (continuous_const : Continuous (fun _ : ι → unitary A => (1 : A)))
  | of i =>
    simp only [word_of]
    exact continuous_subtype_val.comp (continuous_apply i)
  | inv_of i ih => simpa only [word_inv] using ih.star
  | mul g h hg hh =>
    simp only [map_mul]
    exact hg.mul hh

def poly (U : ι → unitary A) (p : FreeGroup ι →₀ ℂ) : A := p.sum (fun g c => c • word U g)

@[simp] theorem poly_zero (U : ι → unitary A) : poly U 0 = 0 := by simp [poly]
@[simp] theorem poly_add (U : ι → unitary A) (p q : FreeGroup ι →₀ ℂ) :
    poly U (p+q) = poly U p + poly U q :=
  (Finsupp.linearCombination ℂ (word U)).map_add p q
@[simp] theorem poly_single (U : ι → unitary A) (g : FreeGroup ι) (c : ℂ) :
    poly U (Finsupp.single g c) = c • word U g := by simp [poly]

theorem poly_continuous (p : FreeGroup ι →₀ ℂ) : Continuous (fun U : ι → unitary A => poly U p) := by
  classical
  unfold poly Finsupp.sum
  exact continuous_finsetSum _ (fun g _ => (word_continuous g).const_smul _)

variable {G : Type uG} [Group G]

@[simp] theorem twoNorm_zero : twoNorm (0 : groupVonNeumann G) = 0 := by
  simp [twoNorm]

theorem twoNorm_add_le (x y : groupVonNeumann G) : twoNorm (x+y) ≤ twoNorm x + twoNorm y := by
  change ‖groupL2 (x+y)‖ ≤ _
  rw [map_add]
  exact norm_add_le _ _

theorem twoNorm_smul (c : ℂ) (x : groupVonNeumann G) : twoNorm (c • x) = ‖c‖ * twoNorm x := by
  change ‖groupL2 (c • x)‖ = _
  rw [map_smul, norm_smul]

theorem twoNorm_mul_sub_le (U V U' V' : unitary (groupVonNeumann G)) :
    twoNorm ((U : groupVonNeumann G)*(V : groupVonNeumann G)-
      (U' : groupVonNeumann G)*(V' : groupVonNeumann G)) ≤
      twoNorm ((U : groupVonNeumann G)-(U' : groupVonNeumann G)) +
      twoNorm ((V : groupVonNeumann G)-(V' : groupVonNeumann G)) := by
  have he : (U : groupVonNeumann G)*(V : groupVonNeumann G)-
      (U' : groupVonNeumann G)*(V' : groupVonNeumann G) =
      ((U : groupVonNeumann G)-(U' : groupVonNeumann G))*(V : groupVonNeumann G) +
      (U' : groupVonNeumann G)*((V : groupVonNeumann G)-(V' : groupVonNeumann G)) := by noncomm_ring
  rw [he]
  exact (twoNorm_add_le _ _).trans_eq (by rw [zz1e, zz0l])

theorem word_twoNorm_bound (g : FreeGroup ι) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ (U V : ι → unitary (groupVonNeumann G)) (δ : ℝ), 0 ≤ δ →
      (∀ j, twoNorm ((U j : groupVonNeumann G)-(V j : groupVonNeumann G)) ≤ δ) →
      twoNorm (word U g-word V g) ≤ K*δ := by
  induction g using FreeGroup.induction_on with
  | C1 =>
    refine ⟨0,le_rfl,?_⟩
    intro U V δ _hδ _hUV
    simp only [map_one, sub_self, twoNorm_zero, zero_mul, le_refl]
  | of j =>
    refine ⟨1,by norm_num,?_⟩
    intro U V δ _hδ hUV
    simpa only [word_of,one_mul] using hUV j
  | inv_of j ih =>
    obtain ⟨K,hK,hb⟩ := ih
    refine ⟨K,hK,?_⟩
    intro U V δ hδ hUV
    rw [word_inv, word_inv, ← star_sub, twoNorm_star]
    exact hb U V δ hδ hUV
  | mul g h hg hh =>
    obtain ⟨K,hK,hb⟩ := hg
    obtain ⟨L,hL,hl⟩ := hh
    refine ⟨K+L,add_nonneg hK hL,?_⟩
    intro U V δ hδ hUV
    rw [map_mul,map_mul]
    exact (twoNorm_mul_sub_le (FreeGroup.lift U g) (FreeGroup.lift U h)
      (FreeGroup.lift V g) (FreeGroup.lift V h)).trans
      (by simpa only [add_mul, word, MonoidHom.comp_apply, Submonoid.subtype_apply] using add_le_add (hb U V δ hδ hUV) (hl U V δ hδ hUV))

theorem poly_twoNorm_bound (p : FreeGroup ι →₀ ℂ) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ (U V : ι → unitary (groupVonNeumann G)) (δ : ℝ), 0 ≤ δ →
      (∀ j, twoNorm ((U j : groupVonNeumann G)-(V j : groupVonNeumann G)) ≤ δ) →
      twoNorm (poly U p-poly V p) ≤ K*δ := by
  induction p using Finsupp.induction_linear with
  | zero =>
    refine ⟨0,le_rfl,?_⟩
    intro U V δ _hδ _hUV
    simp only [poly_zero,sub_self,twoNorm_zero,zero_mul,le_refl]
  | add p q ihp ihq =>
    obtain ⟨K,hK,hb⟩ := ihp
    obtain ⟨L,hL,hl⟩ := ihq
    refine ⟨K+L,add_nonneg hK hL,?_⟩
    intro U V δ hδ hUV
    simp only [poly_add]
    have he : poly U p+poly U q-(poly V p+poly V q) =
      (poly U p-poly V p)+(poly U q-poly V q) := by abel
    rw [he]
    exact (twoNorm_add_le _ _).trans (by
      simpa only [add_mul] using add_le_add (hb U V δ hδ hUV) (hl U V δ hδ hUV))
  | single g c =>
    obtain ⟨K,hK,hb⟩ := word_twoNorm_bound (G := G) g
    refine ⟨‖c‖*K,mul_nonneg (norm_nonneg _) hK,?_⟩
    intro U V δ hδ hUV
    simp only [poly_single,← smul_sub,twoNorm_smul]
    exact (mul_le_mul_of_nonneg_left (hb U V δ hδ hUV) (norm_nonneg c)).trans_eq (mul_assoc _ _ _).symm

end FreeGroupFactorMain.Generation

namespace FreeGroupFactorMain
open UnitaryEvaluation

@[simp] theorem generator_haar {ι : Type uι} (i : ι) (m : ℤ) :
    canonicalTrace (((generatorUnitary i)^m : unitary (groupVonNeumann (FreeGroup ι))) : groupVonNeumann (FreeGroup ι)) =
      if m = 0 then 1 else 0 := by
  classical
  have hz : (((generatorUnitary i)^m : unitary (groupVonNeumann (FreeGroup ι))) : groupVonNeumann (FreeGroup ι)) =
      groupUnitary ((FreeGroup.of i)^m) :=
    congrArg Subtype.val ((groupUnitaryUHom (FreeGroup ι)).map_zpow (FreeGroup.of i) m).symm
  rw [hz,zz02]
  have hi : (FreeGroup.of i)^m = 1 ↔ m = 0 := by
    constructor
    · intro h
      have he := congrArg (FreeGroup.lift (fun _ : ι => Multiplicative.ofAdd (1 : ℤ))) h
      simp only [map_zpow,FreeGroup.lift_apply_of,map_one] at he
      simpa using congrArg Multiplicative.toAdd he
    · rintro rfl; simp
  simp only [hi]

theorem trace_symm {G : Type uG} [Group G]
    (γ : groupVonNeumann G ≃⋆ₐ[ℂ] groupVonNeumann G)
    (ht : ∀ T, canonicalTrace (γ T) = canonicalTrace T) (T : groupVonNeumann G) :
    canonicalTrace (γ.symm T) = canonicalTrace T := by
  simpa only [γ.apply_symm_apply] using (ht (γ.symm T)).symm

theorem norm_symm_sub {A : Type uA} [CStarAlgebra A]
    (γ : A ≃⋆ₐ[ℂ] A) (X Y : A) : ‖γ.symm X - Y‖ = ‖X - γ Y‖ := by
  have he : γ.symm (X - γ Y) = γ.symm X - Y := by simp only [map_sub,γ.symm_apply_apply]
  rw [← he,StarAlgEquiv.norm_map]

theorem twoNorm_symm_sub {G : Type uG} [Group G]
    (γ : groupVonNeumann G ≃⋆ₐ[ℂ] groupVonNeumann G)
    (ht : ∀ T, canonicalTrace (γ T) = canonicalTrace T) (X Y : groupVonNeumann G) :
    twoNorm (γ.symm X-Y) = twoNorm (X-γ Y) := by
  have he : γ.symm (X-γ Y) = γ.symm X-Y := by simp only [map_sub,γ.symm_apply_apply]
  rw [← he,twoNorm_iso γ.symm (trace_symm γ ht)]

theorem laurentValue_eq_value {A : Type uA} [CStarAlgebra A] (C : unitary A) (l : ℤ →₀ ℂ) :
    laurentValue C l = LaurentApprox.value C l := rfl

theorem firstCoefficients_norm_le {n : ℕ} (h : Coeff (FreeGroup (Fin n))) (j : Fin n) :
    coefficientNorm (firstCoefficients h j) ≤ coefficientNorm h := by
  unfold firstCoefficients
  split_ifs
  · exact le_rfl
  · simp only [coefficientNorm,Finsupp.sum_zero_index,Real.sqrt_zero]
    exact Real.sqrt_nonneg _

theorem one_step_generator_estimate {G : Type uG} [Group G]
    (β γ : groupVonNeumann G ≃⋆ₐ[ℂ] groupVonNeumann G)
    (A : groupVonNeumann G) (hγ : γ A = A)
    {K ε c : ℝ} (hK : 0 < K) (hε : 0 < ε)
    (hb : ‖β A-A‖ ≤ 3*K*c) (hc : c < (ε/2)/(3*K)) :
    ‖γ.symm (β A)-A‖ < ε := by
  rw [norm_symm_sub,hγ]
  have hd := (lt_div_iff₀ (by positivity : 0 < 3*K)).mp hc
  nlinarith

theorem one_step_word_estimate {G : Type uG} [Group G]
    (β γ : groupVonNeumann G ≃⋆ₐ[ℂ] groupVonNeumann G)
    (hγt : ∀ T, canonicalTrace (γ T) = canonicalTrace T)
    (C W : unitary (groupVonNeumann G)) (E : groupVonNeumann G) (z : unitary ℂ)
    (hγC : γ (C : groupVonNeumann G) = (z : ℂ) • ((C : groupVonNeumann G)*(W : groupVonNeumann G)))
    {K ε c : ℝ} (hK : 0 < K)
    (hb : ‖β (W : groupVonNeumann G)-E*(W : groupVonNeumann G)‖ ≤ 3*K*c)
    (hc : c < (ε/2)/(3*K)) (hze : twoNorm (E-(z : ℂ) • (C : groupVonNeumann G)) < ε/2) :
    twoNorm (γ.symm (β (W : groupVonNeumann G))-(C : groupVonNeumann G)) < ε := by
  rw [twoNorm_symm_sub γ hγt,hγC]
  have he : β (W : groupVonNeumann G) - (z : ℂ) • ((C : groupVonNeumann G)*(W : groupVonNeumann G)) =
      (β (W : groupVonNeumann G)-E*(W : groupVonNeumann G)) +
      (E-(z : ℂ) • (C : groupVonNeumann G))*(W : groupVonNeumann G) := by
    simp only [sub_mul,smul_mul_assoc]
    abel
  rw [he]
  have ht := Generation.twoNorm_add_le
    (β (W : groupVonNeumann G)-E*(W : groupVonNeumann G))
    ((E-(z : ℂ) • (C : groupVonNeumann G))*(W : groupVonNeumann G))
  rw [zz1e] at ht
  have hle := twoNorm_le_norm (β (W : groupVonNeumann G)-E*(W : groupVonNeumann G))
  have hd := (lt_div_iff₀ (by positivity : 0 < 3*K)).mp hc
  nlinarith

theorem one_step_from_laurent (n : ℕ) {ε : ℝ} (hε : 0 < ε)
    (l : ℤ →₀ ℂ) (hl0 : l 0 = 0)
    (hlS : IsSelfAdjoint (laurentValue (generatorUnitary (none : Option (Fin n))) l))
    (hln : ‖laurentValue (generatorUnitary (none : Option (Fin n))) l‖ ≤ 2*(Real.pi+1))
    (z : unitary ℂ) (hze : twoNorm (NormedSpace.exp (Complex.I • laurentValue
      (generatorUnitary (none : Option (Fin n))) l) - (z : ℂ) • groupUnitary (FreeGroup.of none)) < ε/2)
    (w : FreeGroup (Fin n)) (h : Coeff (FreeGroup (Fin n)))
    (hh : coefficientNorm h < (ε/2)/(3*(2*(Real.pi+1))))
    (hw : coefficientNorm (freeCocycle (firstCoefficients h) w-Finsupp.single 1 1) <
      (ε/2)/(3*(2*(Real.pi+1)))) :
    ∃ α : groupVonNeumann (FreeGroup (Option (Fin n))) ≃⋆ₐ[ℂ] groupVonNeumann (FreeGroup (Option (Fin n))),
      (∀ T, canonicalTrace (α T) = canonicalTrace T) ∧
      @Continuous _ _ (groupUltraweakTopology (FreeGroup (Option (Fin n))))
        (groupUltraweakTopology (FreeGroup (Option (Fin n)))) α ∧
      ∃ w : FreeGroup (Fin n),
        (∀ j : Fin n, ‖α (groupUnitary (FreeGroup.of (some j))) - groupUnitary (FreeGroup.of (some j))‖ < ε) ∧
        twoNorm (α (groupUnitary (FreeGroup.map Option.some w)) - groupUnitary (FreeGroup.of none)) < ε := by
  let K : ℝ := 2*(Real.pi+1)
  have hK : 0 < K := by dsimp [K]; positivity
  obtain ⟨β,hβt,hβn,_hβC,hβgen,hβword⟩ :=
    laurent_flow_displacement (ι := Fin n) (firstCoefficients h) l hl0 hlS K hK.le hln
  obtain ⟨γ,hγt,_hγn,hγi,hγgen,hγC⟩ := gauged_nielsen_iso (ι := Fin n) w z
  have hnormal : @Continuous _ _ (groupUltraweakTopology (FreeGroup (Option (Fin n))))
      (groupUltraweakTopology (FreeGroup (Option (Fin n)))) (β.trans γ.symm) := by
    let : TopologicalSpace (groupVonNeumann (FreeGroup (Option (Fin n)))) :=
      groupUltraweakTopology (FreeGroup (Option (Fin n)))
    exact hγi.comp hβn
  refine ⟨β.trans γ.symm,?_,hnormal,w,?_,?_⟩
  · intro T
    change canonicalTrace (γ.symm (β T)) = canonicalTrace T
    rw [trace_symm γ hγt,hβt]
  · intro j
    exact one_step_generator_estimate (G := FreeGroup (Option (Fin n))) β γ _ (hγgen j) hK hε (hβgen j)
      ((firstCoefficients_norm_le h j).trans_lt hh)
  · exact one_step_word_estimate (G := FreeGroup (Option (Fin n))) β γ hγt (generatorUnitary (none : Option (Fin n)))
      (groupUnitaryUHom (FreeGroup (Option (Fin n))) (FreeGroup.map Option.some w))
      _ z hγC hK (hβword w) hw hze

theorem one_step (n : ℕ) (hn : 3 ≤ n) {ε : ℝ} (hε : 0 < ε) :
    ∃ α : groupVonNeumann (FreeGroup (Option (Fin n))) ≃⋆ₐ[ℂ] groupVonNeumann (FreeGroup (Option (Fin n))),
      (∀ T, canonicalTrace (α T) = canonicalTrace T) ∧
      @Continuous _ _ (groupUltraweakTopology (FreeGroup (Option (Fin n))))
        (groupUltraweakTopology (FreeGroup (Option (Fin n)))) α ∧
      ∃ w : FreeGroup (Fin n),
        (∀ j : Fin n, ‖α (groupUnitary (FreeGroup.of (some j))) - groupUnitary (FreeGroup.of (some j))‖ < ε) ∧
        twoNorm (α (groupUnitary (FreeGroup.map Option.some w)) - groupUnitary (FreeGroup.of none)) < ε := by
  obtain ⟨l,hl0,hlS,hln,z,hze⟩ := haar_centered_laurent (G := FreeGroup (Option (Fin n)))
    (generatorUnitary (none : Option (Fin n))) (generator_haar (none : Option (Fin n))) (half_pos hε)
  rw [← laurentValue_eq_value] at hlS hln hze
  obtain ⟨w,h,hh,hw⟩ := smallCocycle n hn ((ε/2)/(3*(2*(Real.pi+1)))) (by positivity)
  exact one_step_from_laurent n hε l hl0 hlS hln z hze w h hh hw

end FreeGroupFactorMain

end

end OAI
end M_LocalAutomorphism

-- ===== module OAI.Analysis.FreeGroupFactor.Generation =====
section M_Generation
namespace OAI

noncomputable section

universe uA uB uC uG uH uI uK uP uX uY uι uκ

open Set Metric Filter
open scoped NNReal Topology BigOperators ContDiff

namespace FreeGroupFactorMain.Generation

section
variable {A : Type uA} {B : Type uB} [CStarAlgebra A] [CStarAlgebra B] {ι : Type uι} {κ : Type uκ}

def mapTuple (Φ : A ≃⋆ₐ[ℂ] B) (U : ι → unitary A) : ι → unitary B :=
  fun j => ⟨Φ (U j : A), Unitary.map_mem Φ (U j).property⟩

@[simp] theorem mapTuple_coe (Φ : A ≃⋆ₐ[ℂ] B) (U : ι → unitary A) (j : ι) :
    (mapTuple Φ U j : B) = Φ (U j : A) := rfl

@[simp] theorem word_mapTuple (Φ : A ≃⋆ₐ[ℂ] B) (U : ι → unitary A) (g : FreeGroup ι) :
    word (mapTuple Φ U) g = Φ (word U g) := by
  induction g using FreeGroup.induction_on with
  | C1 => simp only [map_one]
  | of j => simp only [word_of,mapTuple_coe]
  | inv_of j ih => rw [word_inv,word_inv,ih,map_star]
  | mul g h hg hh => rw [map_mul,map_mul,map_mul,hg,hh]

@[simp] theorem poly_mapTuple (Φ : A ≃⋆ₐ[ℂ] B) (U : ι → unitary A) (p : FreeGroup ι →₀ ℂ) :
    poly (mapTuple Φ U) p = Φ (poly U p) := by
  classical
  simp only [poly,Finsupp.sum,map_sum,map_smul,word_mapTuple]

def substitute (w : κ → FreeGroup ι) : (FreeGroup κ →₀ ℂ) →ₗ[ℂ] FreeGroup ι →₀ ℂ :=
  Finsupp.lmapDomain ℂ ℂ (FreeGroup.lift w)

def wordTuple (U : ι → unitary A) (w : κ → FreeGroup ι) : κ → unitary A :=
  fun j => FreeGroup.lift U (w j)

@[simp] theorem word_wordTuple (U : ι → unitary A) (w : κ → FreeGroup ι) (g : FreeGroup κ) :
    word (wordTuple U w) g = word U (FreeGroup.lift w g) := by
  have he : word (wordTuple U w) = (word U).comp (FreeGroup.lift w) := by
    apply FreeGroup.ext_hom
    intro j
    simp only [word_of,MonoidHom.comp_apply,FreeGroup.lift_apply_of]
    rfl
  exact DFunLike.congr_fun he g

@[simp] theorem poly_substitute (U : ι → unitary A) (w : κ → FreeGroup ι) (p : FreeGroup κ →₀ ℂ) :
    poly U (substitute w p) = poly (wordTuple U w) p := by
  induction p using Finsupp.induction_linear with
  | zero => simp only [map_zero,poly_zero]
  | add p q hp hq => simp only [map_add,poly_add,hp,hq]
  | single g c =>
    simp only [substitute,Finsupp.lmapDomain_apply,Finsupp.mapDomain_single,poly_single,word_wordTuple]

instance unitary_isClosed (A : Type uA) [CStarAlgebra A] : IsClosed (unitary A : Set A) :=
  isClosed_unitary

instance unitary_completeSpace (A : Type uA) [CStarAlgebra A] : CompleteSpace (unitary A) := by
  change CompleteSpace ↥(unitary A : Set A)
  infer_instance

end

@[simp] theorem word_canonical {ι : Type uι} (g : FreeGroup ι) :
    word (generatorUnitary (ι := ι)) g = groupUnitary g := by
  have he : word (generatorUnitary (ι := ι)) =
      (unitary (groupVonNeumann (FreeGroup ι))).subtype.comp (groupUnitaryUHom (FreeGroup ι)) := by
    apply FreeGroup.ext_hom
    intro i
    simp only [word_of,MonoidHom.comp_apply]
    rfl
  exact DFunLike.congr_fun he g

theorem canonical_poly_dense {ι : Type uι} (ξ : GroupHilbert (FreeGroup ι)) {ε : ℝ} (hε : 0 < ε) :
    ∃ p : FreeGroup ι →₀ ℂ, ‖groupL2 (poly generatorUnitary p)-ξ‖ < ε := by
  classical
  let K := Submodule.span ℂ (Set.range (fun g : FreeGroup ι => groupL2 (groupUnitary g)))
  have ht : ⊤ ≤ K.topologicalClosure := by
    apply zz11 _ (Submodule.isClosed_topologicalClosure _)
    intro g
    rw [← zz0h g]
    exact Submodule.le_topologicalClosure _ (Submodule.subset_span ⟨g,rfl⟩)
  have hx : ξ ∈ closure (K : Set (GroupHilbert (FreeGroup ι))) := by
    rw [← Submodule.topologicalClosure_coe]
    exact ht trivial
  obtain ⟨x,hx,hd⟩ := Metric.mem_closure_iff.mp hx ε hε
  obtain ⟨p,hp⟩ := Finsupp.mem_span_range_iff_exists_finsupp.mp hx
  refine ⟨p,?_⟩
  have he : groupL2 (poly generatorUnitary p) = x := by
    rw [poly,Finsupp.sum]
    simp only [map_sum,map_smul,word_canonical]
    exact hp
  rw [he,← dist_eq_norm,dist_comm]
  exact hd

theorem automorphism_poly_dense {ι : Type uι}
    (Φ : groupVonNeumann (FreeGroup ι) ≃⋆ₐ[ℂ] groupVonNeumann (FreeGroup ι))
    (ht : ∀ T, canonicalTrace (Φ T) = canonicalTrace T)
    (T : groupVonNeumann (FreeGroup ι)) {ε : ℝ} (hε : 0 < ε) :
    ∃ p : FreeGroup ι →₀ ℂ, twoNorm (poly (mapTuple Φ generatorUnitary) p-T) < ε := by
  obtain ⟨p,hp⟩ := canonical_poly_dense (groupL2 (Φ.symm T)) hε
  refine ⟨p,?_⟩
  rw [poly_mapTuple,← Φ.apply_symm_apply T,← map_sub,twoNorm_iso Φ ht]
  change ‖groupL2 (poly generatorUnitary p-Φ.symm T)‖ < ε
  rw [map_sub]
  exact hp

abbrev Ambient (n : ℕ) := groupVonNeumann (FreeGroup (Option (Fin n)))
abbrev Tuple (n : ℕ) := Fin n → unitary (Ambient n)
def initial (n : ℕ) : Tuple n := fun j => generatorUnitary (some j)

theorem word_initial (n : ℕ) (g : FreeGroup (Fin n)) :
    word (initial n) g = groupUnitary (FreeGroup.map Option.some g) := by
  have he : word (initial n) =
      (unitary (Ambient n)).subtype.comp
        ((groupUnitaryUHom (FreeGroup (Option (Fin n)))).comp (FreeGroup.map Option.some)) := by
    apply FreeGroup.ext_hom
    intro j
    simp only [word_of,MonoidHom.comp_apply,FreeGroup.map.of]
    rfl
  exact DFunLike.congr_fun he g

def orbit (n : ℕ) : Set (Tuple n) :=
  {U | ∃ Φ : Ambient n ≃⋆ₐ[ℂ] Ambient n,
    (∀ T, canonicalTrace (Φ T) = canonicalTrace T) ∧ U = mapTuple Φ (initial n)}

theorem orbit_nonempty (n : ℕ) : (orbit n).Nonempty := by
  refine ⟨mapTuple (StarAlgEquiv.refl ℂ (Ambient n)) (initial n),StarAlgEquiv.refl ℂ (Ambient n),?_,rfl⟩
  intro T
  rfl

@[simp] theorem mapTuple_trans {A : Type uA} {B : Type uB} {C : Type uC} [CStarAlgebra A] [CStarAlgebra B] [CStarAlgebra C]
    {ι : Type uι} (Φ : A ≃⋆ₐ[ℂ] B) (Ψ : B ≃⋆ₐ[ℂ] C) (U : ι → unitary A) :
    mapTuple (Φ.trans Ψ) U = mapTuple Ψ (mapTuple Φ U) := rfl

theorem poly_groupL2_continuous (n : ℕ) (p : FreeGroup (Fin n) →₀ ℂ) :
    Continuous (fun U : Tuple n => groupL2 (poly U p)) :=
  (groupL2 (G := FreeGroup (Option (Fin n)))).continuous.comp (poly_continuous p)

theorem orbit_trace (n : ℕ) (U : Tuple n) (hU : U ∈ orbit n) (g : FreeGroup (Fin n)) :
    canonicalTrace (word U g) = if g = 1 then 1 else 0 := by
  classical
  obtain ⟨Φ,ht,rfl⟩ := hU
  rw [word_mapTuple,ht,word_initial,zz02]
  have hi : FreeGroup.map (Option.some : Fin n → Option (Fin n)) g = 1 ↔ g = 1 := by
    rw [← (FreeGroup.map Option.some).map_one]
    exact (FreeGroup.map_injective (Option.some_injective (Fin n))).eq_iff
  simp only [hi]

theorem closure_orbit_trace (n : ℕ) (U : Tuple n) (hU : U ∈ closure (orbit n)) (g : FreeGroup (Fin n)) :
    canonicalTrace (word U g) = if g = 1 then 1 else 0 := by
  classical
  have hc : Continuous (fun V : Tuple n => canonicalTrace (word V g)) :=
    (canonicalTraceCLM (G := FreeGroup (Option (Fin n)))).continuous.comp (word_continuous g)
  have hclosed : IsClosed {V : Tuple n | canonicalTrace (word V g) = if g = 1 then 1 else 0} :=
    isClosed_eq hc continuous_const
  exact (closure_minimal (fun V hV => orbit_trace n V hV g) hclosed) hU

theorem poly_l2_mem {G : Type uG} [Group G] {ι : Type uι}
    (U : ι → unitary (groupVonNeumann G)) (p : FreeGroup ι →₀ ℂ) :
    groupL2 (poly U p) ∈ Submodule.span ℂ (Set.range (fun g => groupL2 (word U g))) := by
  classical
  rw [poly,Finsupp.sum,map_sum]
  apply Submodule.sum_mem
  intro g _hg
  rw [map_smul]
  exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨g,rfl⟩)

theorem total_of_poly_approx {G : Type uG} [Group G] [DecidableEq G] {ι : Type uι}
    (U : ι → unitary (groupVonNeumann G))
    (hU : ∀ g : G, ∀ ε : ℝ, 0 < ε → ∃ p : FreeGroup ι →₀ ℂ,
      dist (groupL2 (poly U p)) (lp.single 2 g (1 : ℂ)) < ε) :
    ⊤ ≤ (Submodule.span ℂ (Set.range (fun g => groupL2 (word U g)))).topologicalClosure := by
  classical
  apply zz11 _ (Submodule.isClosed_topologicalClosure _)
  intro g
  change lp.single 2 g (1 : ℂ) ∈ closure (Submodule.span ℂ (Set.range (fun g => groupL2 (word U g))) : Set (GroupHilbert G))
  apply Metric.mem_closure_iff.mpr
  intro ε hε
  obtain ⟨p,hp⟩ := hU g ε hε
  exact ⟨groupL2 (poly U p),poly_l2_mem U p,by simpa only [dist_comm] using hp⟩

end FreeGroupFactorMain.Generation

namespace FreeGroupFactorMain

theorem baire_local_approximation
    {X : Type uX} {Y : Type uY} {I : Type uI} {P : Type uP} [MetricSpace X] [CompleteSpace X] [MetricSpace Y] [Countable I]
    (S : Set X) (hS : S.Nonempty) (a : P → X → Y) (ha : ∀ p, Continuous (a p))
    (v : I → Y)
    (hlocal : ∀ x ∈ S, ∀ δ : ℝ, 0 < δ → ∀ i : I, ∀ ε : ℝ, 0 < ε →
      ∃ y ∈ S, dist y x < δ ∧ ∃ p, dist (a p y) (v i) < ε) :
    ∃ x ∈ closure S, ∀ i : I, ∀ ε : ℝ, 0 < ε → ∃ p, dist (a p x) (v i) < ε := by
  let T := closure S
  let : IsClosed T := isClosed_closure
  let : Nonempty T := by
    obtain ⟨x,hx⟩ := hS
    exact ⟨⟨x, subset_closure hx⟩⟩
  let O (ik : I × ℕ) : Set T := {x | ∃ p, dist (a p x) (v ik.1) < 1 / (ik.2 + 1 : ℝ)}
  have hopen (ik : I × ℕ) : IsOpen (O ik) := by
    simp only [O, Set.ofPred_exists]
    apply isOpen_iUnion
    intro p
    exact isOpen_lt (((ha p).comp continuous_subtype_val).dist continuous_const) continuous_const
  have hdense (ik : I × ℕ) : Dense (O ik) := by
    intro x
    apply Metric.mem_closure_iff.mpr
    intro δ hδ
    obtain ⟨y,hy,hxy⟩ := Metric.mem_closure_iff.mp x.property (δ/2) (half_pos hδ)
    obtain ⟨z,hz,hzy,p,hp⟩ := hlocal y hy (δ/2) (half_pos hδ) ik.1
      (1/(ik.2+1:ℝ)) (by positivity)
    refine ⟨⟨z,subset_closure hz⟩, ⟨p,hp⟩, ?_⟩
    change dist (x : X) z < δ
    have htri := dist_triangle (x : X) y z
    rw [dist_comm y z] at htri
    linarith
  obtain ⟨x,hx⟩ := (dense_iInter_of_isOpen hopen hdense).nonempty
  refine ⟨x,x.property,?_⟩
  intro i ε hε
  obtain ⟨k,hk⟩ := exists_nat_one_div_lt hε
  obtain ⟨p,hp⟩ := Set.mem_iInter.mp hx (i,k)
  exact ⟨p, hp.trans hk⟩

theorem normalTracialIso_of_groupEquiv {G : Type uG} {H : Type uH} [Group G] [Group H] (e : G ≃* H) :
    HasNormalTracialIso G H := by
  classical
  let ρ : G →* groupVonNeumann H := (groupUnitaryHom H).comp e.toMonoidHom
  apply zz0o ρ
  · intro g
    change star (groupUnitary (e g)) = groupUnitary (e g⁻¹)
    rw [map_inv]
    exact Subtype.ext (zz08 (e g))
  · intro g
    change canonicalTrace (groupUnitary (e g)) = _
    rw [zz02]
    simp only [e.map_eq_one_iff]
  · apply zz11 _ (Submodule.isClosed_topologicalClosure _)
    intro h
    have hh : groupL2 (groupUnitary h) = ((ρ (e.symm h) : groupVonNeumann H) : GroupOperator H) deltaOne := by
      simp only [ρ,MonoidHom.comp_apply,MulEquiv.coe_toMonoidHom,e.apply_symm_apply]
      rfl
    rw [← zz0h h,hh]
    exact Submodule.le_topologicalClosure _ (Submodule.subset_span ⟨e.symm h,rfl⟩)

theorem HasNormalTracialIso.trans {G : Type uG} {H : Type uH} {K : Type uK} [Group G] [Group H] [Group K]
    (hGH : HasNormalTracialIso G H) (hHK : HasNormalTracialIso H K) : HasNormalTracialIso G K := by
  obtain ⟨Φ,hΦt,hΦn⟩ := hGH
  obtain ⟨Ψ,hΨt,hΨn⟩ := hHK
  refine ⟨Φ.trans Ψ,?_,?_⟩
  · intro T
    simp only [StarAlgEquiv.trans_apply,hΨt,hΦt]
  · let : TopologicalSpace (groupVonNeumann G) := groupUltraweakTopology G
    let : TopologicalSpace (groupVonNeumann H) := groupUltraweakTopology H
    let : TopologicalSpace (groupVonNeumann K) := groupUltraweakTopology K
    exact hΨn.comp hΦn

def optionRankEquiv (n : ℕ) : FreeGroup (Option (Fin n)) ≃* FreeGroupRank (n+1) :=
  FreeGroup.freeGroupCongr (finSuccEquiv n).symm

open Generation

end FreeGroupFactorMain

end

end OAI
end M_Generation

-- ===== module OAI.Analysis.FreeGroupFactor.RankTwoWords =====
section M_RankTwoWords
namespace OAI

namespace FreeGroupFactorMain

noncomputable section

universe uG uH uι

open Set Metric Filter
open scoped NNReal Topology BigOperators ContDiff

open scoped Classical

namespace RankTwo

section
open Monoid.CoprodI

abbrev SyllableGroups (_ : Bool) := Multiplicative ℤ
abbrev SyllableGroup := Monoid.CoprodI SyllableGroups
abbrev NW (i j : Bool) := Monoid.CoprodI.NeWord SyllableGroups i j

def syllable (i : Bool) (z : ℤ) : SyllableGroup :=
  Monoid.CoprodI.of (i := i) (Multiplicative.ofAdd z)

def singleWord (i : Bool) (z : ℤ) (hz : z ≠ 0) : NW i i :=
  NeWord.singleton (Multiplicative.ofAdd z) hz

@[simp] theorem singleWord_prod (i : Bool) (z : ℤ) (hz : z ≠ 0) :
    (singleWord i z hz).prod = syllable i z := by
  exact NeWord.prod_singleton _ _

@[simp] theorem syllable_add (i : Bool) (z w : ℤ) :
    syllable i (z+w) = syllable i z * syllable i w := by
  exact map_mul (Monoid.CoprodI.of (i := i)) (Multiplicative.ofAdd z) (Multiplicative.ofAdd w)

@[simp] theorem syllable_neg (i : Bool) (z : ℤ) :
    syllable i (-z) = (syllable i z)⁻¹ := by
  exact map_inv _ _

@[simp] theorem syllable_zero (i : Bool) : syllable i 0 = 1 := map_one _

theorem neWord_prod_ne_one {i j : Bool} (w : NW i j) : w.prod ≠ 1 := by
  classical
  intro h
  have hinj : Function.Injective (Word.prod : Word SyllableGroups → SyllableGroup) :=
    (Word.equiv (M := SyllableGroups)).symm.injective
  have heq : w.toWord = Word.empty := hinj (by simpa [NeWord.prod] using h)
  exact w.toList_ne_nil (congrArg Word.toList heq)

variable {ι : Type uι}

def longBlock (start finish : ι → ℤ) (core : ι → NW true true) (i : ι) : SyllableGroup :=
  syllable true 1 * syllable false (start i) * (core i).prod * syllable false (finish i)

def PositiveHead (start : ι → ℤ) (i : ι) (g : SyllableGroup) : Prop :=
  ∃ j, ∃ W : NW false j, W.head = Multiplicative.ofAdd (start i) ∧
    g = syllable true 1 * W.prod

def NegativeHead (finish : ι → ℤ) (i : ι) (g : SyllableGroup) : Prop :=
  ∃ j, ∃ W : NW true j, g = syllable false (-(finish i)) * W.prod

theorem positiveHead_ne_one {start : ι → ℤ} {i : ι} {g : SyllableGroup}
    (h : PositiveHead start i g) : g ≠ 1 := by
  obtain ⟨j,W,_hW,rfl⟩ := h
  exact neWord_prod_ne_one ((singleWord true 1 (by norm_num)).append (by decide) W)

theorem negativeHead_ne_one {finish : ι → ℤ} {i : ι} (hi : finish i ≠ 0)
    {g : SyllableGroup} (h : NegativeHead finish i g) : g ≠ 1 := by
  obtain ⟨j,W,rfl⟩ := h
  exact neWord_prod_ne_one ((singleWord false (-finish i) (neg_ne_zero.mpr hi)).append (by decide) W)

variable (start finish : ι → ℤ) (core : ι → NW true true)
variable (hs : ∀ i, start i ≠ 0) (ht : ∀ i, finish i ≠ 0)
include hs ht

theorem longBlock_positive (i : ι) :
    PositiveHead start i (longBlock start finish core i) := by
  let W := ((singleWord false (start i) (hs i)).append (by decide) (core i)).append
    (by decide) (singleWord false (finish i) (ht i))
  refine ⟨false,W,?_,?_⟩
  · rfl
  · simp [W,longBlock,mul_assoc]

omit ht in
theorem longBlock_negative (i : ι) :
    NegativeHead finish i (longBlock start finish core i)⁻¹ := by
  let W := ((core i).inv.append (by decide) (singleWord false (-start i) (neg_ne_zero.mpr (hs i)))).append
    (by decide) (singleWord true (-1) (by norm_num))
  refine ⟨true,W,?_⟩
  simp [W,longBlock,mul_inv_rev,mul_assoc]

theorem positive_mul_positive (i j : ι) {g : SyllableGroup}
    (h : PositiveHead start j g) :
    PositiveHead start i (longBlock start finish core i * g) := by
  obtain ⟨k,V,_hV,rfl⟩ := h
  let W := ((((singleWord false (start i) (hs i)).append (by decide) (core i)).append
    (by decide) (singleWord false (finish i) (ht i))).append (by decide)
    (singleWord true 1 (by norm_num))).append (by decide) V
  refine ⟨k,W,rfl,?_⟩
  simp [W,longBlock,mul_assoc]

theorem negative_mul_negative (i j : ι) {g : SyllableGroup}
    (h : NegativeHead finish j g) :
    NegativeHead finish i ((longBlock start finish core i)⁻¹ * g) := by
  obtain ⟨k,V,rfl⟩ := h
  let W := ((((core i).inv.append (by decide) (singleWord false (-start i) (neg_ne_zero.mpr (hs i)))).append
    (by decide) (singleWord true (-1) (by norm_num))).append (by decide)
    (singleWord false (-finish j) (neg_ne_zero.mpr (ht j)))).append (by decide) V
  refine ⟨k,W,?_⟩
  simp [W,longBlock,mul_inv_rev,mul_assoc]

omit ht in
theorem positive_mul_negative (i j : ι) (hij : finish i ≠ finish j) {g : SyllableGroup}
    (h : NegativeHead finish j g) :
    PositiveHead start i (longBlock start finish core i * g) := by
  obtain ⟨k,V,rfl⟩ := h
  let W := (((singleWord false (start i) (hs i)).append (by decide) (core i)).append
    (by decide) (singleWord false (finish i-finish j) (sub_ne_zero.mpr hij))).append (by decide) V
  refine ⟨k,W,rfl,?_⟩
  simp [W,longBlock,sub_eq_add_neg,mul_assoc]

omit hs ht in
theorem negative_mul_positive (i j : ι) (hij : start i ≠ start j) {g : SyllableGroup}
    (h : PositiveHead start j g) :
    NegativeHead finish i ((longBlock start finish core i)⁻¹ * g) := by
  obtain ⟨k,V,hV,rfl⟩ := h
  have hno : (Multiplicative.ofAdd (-(start i))) * V.head ≠ 1 := by
    rw [hV]
    change -(start i) + start j ≠ 0
    omega
  let W := (core i).inv.append (by decide) (V.mulHead (Multiplicative.ofAdd (-(start i))) hno)
  refine ⟨k,W,?_⟩
  simp [W,longBlock,mul_inv_rev,syllable,mul_assoc]

variable (hinjs : Function.Injective start) (hinjt : Function.Injective finish)
include hinjs hinjt

def evalLetters (f : ι → SyllableGroup) (L : List (ι × Bool)) : SyllableGroup :=
  (L.map (fun x => cond x.2 (f x.1) (f x.1)⁻¹)).prod

omit hs ht hinjs hinjt in
@[simp] theorem evalLetters_nil (f : ι → SyllableGroup) : evalLetters f [] = 1 := rfl

omit hs ht hinjs hinjt in
@[simp] theorem evalLetters_cons (f : ι → SyllableGroup) (i : ι) (b : Bool) (L : List (ι × Bool)) :
    evalLetters f ((i,b)::L) = (cond b (f i) (f i)⁻¹) * evalLetters f L := rfl

theorem longBlock_head (L : List (ι × Bool)) (i : ι) (b : Bool)
    (hL : FreeGroup.IsReduced ((i,b)::L)) :
    if b then PositiveHead start i (evalLetters (longBlock start finish core) ((i,b)::L))
    else NegativeHead finish i (evalLetters (longBlock start finish core) ((i,b)::L)) := by
  induction L generalizing i b with
  | nil =>
    cases b
    · simpa using longBlock_negative start finish core hs i
    · simpa using longBlock_positive start finish core hs ht i
  | cons a L ih =>
    obtain ⟨j,c⟩ := a
    obtain ⟨hij,hred⟩ := FreeGroup.isReduced_cons_cons.mp hL
    have hrec := ih j c hred
    cases b <;> cases c
    · simpa using negative_mul_negative start finish core hs ht i j hrec
    · have hne : start i ≠ start j := fun h => by simpa using hij (hinjs h)
      simpa using negative_mul_positive start finish core i j hne hrec
    · have hne : finish i ≠ finish j := fun h => by simpa using hij (hinjt h)
      simpa using positive_mul_negative start finish core hs i j hne hrec
    · simpa using positive_mul_positive start finish core hs ht i j hrec

theorem longBlock_injective :
    Function.Injective (FreeGroup.lift (longBlock start finish core)) := by
  classical
  apply (injective_iff_map_eq_one _).mpr
  intro g hg
  have hred := FreeGroup.isReduced_toWord (x := g)
  have he : evalLetters (longBlock start finish core) g.toWord = 1 := by
    unfold evalLetters
    rw [← FreeGroup.lift_mk,FreeGroup.mk_toWord]
    exact hg
  cases hw : g.toWord with
  | nil => exact FreeGroup.toWord_eq_nil_iff.mp hw
  | cons a L =>
    obtain ⟨i,b⟩ := a
    rw [hw] at hred he
    have hh := longBlock_head start finish core hs ht hinjs hinjt L i b hred
    cases b
    · exact False.elim (negativeHead_ne_one (ht i) hh he)
    · exact False.elim (positiveHead_ne_one hh he)

end
open Monoid.CoprodI

def piece (E : ℕ → ℤ) (j : ℕ) : SyllableGroup := syllable true 1 * syllable false (E j)

def segment (E : ℕ → ℤ) (s : ℕ) : ℕ → SyllableGroup
  | 0 => 1
  | k+1 => segment E s k * piece E (s+k)

@[simp] theorem segment_zero (E : ℕ → ℤ) (s : ℕ) : segment E s 0 = 1 := rfl
@[simp] theorem segment_succ (E : ℕ → ℤ) (s k : ℕ) :
    segment E s (k+1) = segment E s k * piece E (s+k) := rfl

@[simp] theorem segment_one (E : ℕ → ℤ) (s : ℕ) : segment E s 1 = piece E s := by simp

theorem segment_append (E : ℕ → ℤ) (s j k : ℕ) :
    segment E s (j+k) = segment E s j * segment E (s+j) k := by
  induction k with
  | zero => simp
  | succ k ih => simp only [Nat.add_succ,segment_succ,ih,Nat.add_assoc,mul_assoc]

theorem segment_cons (E : ℕ → ℤ) (s k : ℕ) :
    segment E s (k+1) = piece E s * segment E (s+1) k := by
  simpa [Nat.add_comm] using segment_append E s 1 k

def coreWord (E : ℕ → ℤ) (hE : ∀ j, E j ≠ 0) (s : ℕ) : ℕ → NW true true
  | 0 => singleWord true 1 (by norm_num)
  | k+1 => ((coreWord E hE s k).append (by decide)
      (singleWord false (E (s+k)) (hE (s+k)))).append (by decide)
      (singleWord true 1 (by norm_num))

theorem segment_core (E : ℕ → ℤ) (hE : ∀ j, E j ≠ 0) (s k : ℕ) :
    segment E s (k+1) = (coreWord E hE s k).prod * syllable false (E (s+k)) := by
  induction k with
  | zero => simp [coreWord,piece]
  | succ k ih =>
    rw [segment_succ,ih]
    simp only [coreWord,NeWord.append_prod,singleWord_prod,piece,mul_assoc]

theorem segment_longBlock (E : ℕ → ℤ) (hE : ∀ j, E j ≠ 0) (s k : ℕ) :
    segment E s (k+2) = syllable true 1 * syllable false (E s) *
      (coreWord E hE (s+1) k).prod * syllable false (E (s+k+1)) := by
  rw [show k+2 = (k+1)+1 by omega,segment_cons,segment_core E hE]
  have he : s+1+k = s+k+1 := by omega
  simp only [piece,mul_assoc,he]

def cumulative {G : Type uG} [Group G] (f : ℕ → G) : ℕ → G
  | 0 => 1
  | k+1 => cumulative f k * f k

@[simp] theorem cumulative_zero {G : Type uG} [Group G] (f : ℕ → G) : cumulative f 0 = 1 := rfl
@[simp] theorem cumulative_succ {G : Type uG} [Group G] (f : ℕ → G) (k : ℕ) :
    cumulative f (k+1) = cumulative f k * f k := rfl

def finGenerator (m j : ℕ) : FreeGroup (Fin m) :=
  if h : j < m then FreeGroup.of ⟨j,h⟩ else 1

def prefixGenerator (m j : ℕ) : FreeGroup (Fin m) :=
  if j = 0 then 1 else finGenerator m (j-1)

@[simp] theorem prefixGenerator_zero (m : ℕ) : prefixGenerator m 0 = 1 := by simp [prefixGenerator]
@[simp] theorem prefixGenerator_succ (m j : ℕ) : prefixGenerator m (j+1) = finGenerator m j := by
  simp [prefixGenerator]

@[simp] theorem finGenerator_fin {m : ℕ} (i : Fin m) : finGenerator m i.val = FreeGroup.of i := by
  simp [finGenerator,i.is_lt]

def triangularHom (m : ℕ) : FreeGroup (Fin m) →* FreeGroup (Fin m) :=
  FreeGroup.lift (fun i => cumulative (finGenerator m) (i.val+1))

def differenceHom (m : ℕ) : FreeGroup (Fin m) →* FreeGroup (Fin m) :=
  FreeGroup.lift (fun i => (prefixGenerator m i.val)⁻¹ * prefixGenerator m (i.val+1))

theorem difference_cumulative (m k : ℕ) (hk : k ≤ m) :
    differenceHom m (cumulative (finGenerator m) k) = prefixGenerator m k := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hkm : k < m := by omega
    rw [cumulative_succ,map_mul,ih (by omega)]
    simp only [finGenerator,dif_pos hkm,differenceHom,FreeGroup.lift_apply_of]
    simp

theorem triangularHom_injective (m : ℕ) : Function.Injective (triangularHom m) := by
  have hcomp : (differenceHom m).comp (triangularHom m) = MonoidHom.id _ := by
    ext i
    simp only [MonoidHom.comp_apply,triangularHom,FreeGroup.lift_apply_of,MonoidHom.id_apply]
    rw [difference_cumulative m (i.val+1) (by omega)]
    simp
  intro x y hxy
  have := congrArg (differenceHom m) hxy
  change ((differenceHom m).comp (triangularHom m)) x =
    ((differenceHom m).comp (triangularHom m)) y at this
  simpa only [hcomp,MonoidHom.id_apply] using this

theorem cumulative_injective {G : Type uG} [Group G] (m : ℕ) (f : ℕ → G)
    (hf : Function.Injective (FreeGroup.lift (fun i : Fin m => f i.val))) :
    Function.Injective (FreeGroup.lift (fun i : Fin m => cumulative f (i.val+1))) := by
  have hc (k : ℕ) (hk : k ≤ m) :
      FreeGroup.lift (fun i : Fin m => f i.val) (cumulative (finGenerator m) k) = cumulative f k := by
    induction k with
    | zero => simp
    | succ k ih =>
      have hkm : k < m := by omega
      rw [cumulative_succ,map_mul,ih (by omega),cumulative_succ]
      simp only [finGenerator,dif_pos hkm,FreeGroup.lift_apply_of]
  have he : FreeGroup.lift (fun i : Fin m => cumulative f (i.val+1)) =
      (FreeGroup.lift (fun i : Fin m => f i.val)).comp (triangularHom m) := by
    ext i
    simp only [MonoidHom.comp_apply,triangularHom,FreeGroup.lift_apply_of]
    exact (hc (i.val+1) (by omega)).symm
  rw [he]
  exact hf.comp (triangularHom_injective m)

theorem intervalBlocks_injective (E : ℕ → ℤ) (hE : ∀ j, E j ≠ 0)
    (hiE : Function.Injective E) (k : ℕ) (b : Fin (k+1) → ℕ)
    (hb : ∀ i : Fin k, b i.castSucc + 2 ≤ b i.succ) :
    Function.Injective (FreeGroup.lift (fun i : Fin k =>
      segment E (b i.castSucc) (b i.succ - b i.castSucc))) := by
  have hbm : StrictMono b := Fin.strictMono_iff_lt_succ.mpr (fun i => by have := hb i; omega)
  let start (i : Fin k) : ℤ := E (b i.castSucc)
  let finish (i : Fin k) : ℤ := E (b i.succ-1)
  let core (i : Fin k) : NW true true :=
    coreWord E hE (b i.castSucc+1) (b i.succ-b i.castSucc-2)
  have hstart : Function.Injective start := by
    intro i j hij
    have he := congrArg Fin.val (hbm.injective (hiE hij))
    exact Fin.ext he
  have hfinish : Function.Injective finish := by
    intro i j hij
    have he := hiE hij
    have hi := hb i
    have hj := hb j
    have he' : b i.succ = b j.succ := by omega
    have hev := congrArg Fin.val (hbm.injective he')
    apply Fin.ext
    exact Nat.add_right_cancel hev
  have hh := longBlock_injective start finish core (fun i => hE _) (fun i => hE _) hstart hfinish
  have he (i : Fin k) : segment E (b i.castSucc) (b i.succ-b i.castSucc) =
      longBlock start finish core i := by
    have hbi := hb i
    have hn : b i.succ-b i.castSucc = (b i.succ-b i.castSucc-2)+2 := by omega
    rw [hn,segment_longBlock E hE]
    dsimp only [longBlock,start,finish,core]
    have he' : b i.castSucc+(b i.succ-b i.castSucc-2)+1 = b i.succ-1 := by omega
    rw [he']
  simpa only [he] using hh

theorem boundaryPrefixes_injective (E : ℕ → ℤ) (hE : ∀ j, E j ≠ 0)
    (hiE : Function.Injective E) (k : ℕ) (b : Fin (k+1) → ℕ)
    (hb0 : b 0 = 0) (hb : ∀ i : Fin k, b i.castSucc + 2 ≤ b i.succ) :
    Function.Injective (FreeGroup.lift (fun i : Fin k => segment E 0 (b i.succ))) := by
  let f (j : ℕ) : SyllableGroup := if h : j < k then
      segment E (b (⟨j,h⟩ : Fin k).castSucc) (b (⟨j,h⟩ : Fin k).succ-b (⟨j,h⟩ : Fin k).castSucc)
    else 1
  have hf : Function.Injective (FreeGroup.lift (fun i : Fin k => f i.val)) := by
    simpa only [f,dif_pos (Fin.is_lt _)] using intervalBlocks_injective E hE hiE k b hb
  have hc (j : ℕ) (hj : j ≤ k) : cumulative f j = segment E 0 (b ⟨j,by omega⟩) := by
    induction j with
    | zero => simp [hb0]
    | succ j ih =>
      have hjk : j < k := by omega
      have hbj := hb ⟨j,hjk⟩
      change b (⟨j,by omega⟩ : Fin (k+1))+2 ≤ b (⟨j+1,by omega⟩ : Fin (k+1)) at hbj
      rw [cumulative_succ,ih (by omega)]
      simp only [f,dif_pos hjk]
      have happ := segment_append E 0 (b (⟨j,by omega⟩ : Fin (k+1)))
        (b (⟨j+1,by omega⟩ : Fin (k+1))-b (⟨j,by omega⟩ : Fin (k+1)))
      simp only [zero_add] at happ
      change segment E 0 (b (⟨j,by omega⟩ : Fin (k+1))) *
        segment E (b (⟨j,by omega⟩ : Fin (k+1)))
          (b (⟨j+1,by omega⟩ : Fin (k+1))-b (⟨j,by omega⟩ : Fin (k+1))) = _
      rw [← happ]
      congr 1
      change b (⟨j,by omega⟩ : Fin (k+1)) +
        (b (⟨j+1,by omega⟩ : Fin (k+1))-b (⟨j,by omega⟩ : Fin (k+1))) = _
      omega
  have he (i : Fin k) : cumulative f (i.val+1) = segment E 0 (b i.succ) := hc _ (by omega)
  simpa only [he] using cumulative_injective k f hf

theorem separatedPrefixes_injective (E : ℕ → ℤ) (hE : ∀ j, E j ≠ 0)
    (hiE : Function.Injective E) (k : ℕ) (r : Fin k → ℕ)
    (hr : ∀ i j : Fin k, i < j → r i + 2 ≤ r j) :
    Function.Injective (FreeGroup.lift (fun i : Fin k => segment E 0 (r i+2))) := by
  let b : Fin (k+1) → ℕ := Fin.cases 0 (fun i => r i+2)
  have hb0 : b 0 = 0 := rfl
  have hb (i : Fin k) : b i.castSucc+2 ≤ b i.succ := by
    change b i.castSucc+2 ≤ r i+2
    by_cases hi : i.val = 0
    · have he : i.castSucc = 0 := Fin.ext hi
      rw [he,hb0]
      omega
    · let j : Fin k := ⟨i.val-1,by have := i.is_lt; omega⟩
      have hji : j < i := by change i.val-1 < i.val; omega
      have he : i.castSucc = j.succ := Fin.ext (by dsimp [j]; omega)
      rw [he]
      have hg := hr j i hji
      change (r j+2)+2 ≤ r i+2
      omega
  simpa only [b,Fin.cases_succ] using boundaryPrefixes_injective E hE hiE k b hb0 hb

def runExponent (B j : ℕ) : ℤ := ((B : ℤ)-1)*(B : ℤ)^j

theorem runExponent_pos {B : ℕ} (hB : 2 ≤ B) (j : ℕ) : 0 < runExponent B j := by
  have hb : (1 : ℤ) < B := by exact_mod_cast hB
  unfold runExponent
  positivity

theorem runExponent_strictMono {B : ℕ} (hB : 2 ≤ B) : StrictMono (runExponent B) := by
  apply strictMono_nat_of_lt_succ
  intro j
  have hp := runExponent_pos hB j
  have hb : (1 : ℤ) < B := by exact_mod_cast hB
  have he : runExponent B (j+1) = runExponent B j * B := by simp [runExponent,pow_succ,mul_assoc]
  rw [he]
  nlinarith

theorem separatedSetPrefixes_injective (E : ℕ → ℤ) (hE : ∀ j, E j ≠ 0)
    (hiE : Function.Injective E) {m : ℕ} (s : Finset (Fin m))
    (hs : ∀ i ∈ s, ∀ j ∈ s, i.val+1 ≠ j.val) :
    Function.Injective (FreeGroup.lift (fun i : s => segment E 0 (i.val.val+2))) := by
  classical
  let e : Fin s.card ≃o s := s.orderIsoOfFin rfl
  have hr (i j : Fin s.card) (hij : i < j) : (e i).val.val+2 ≤ (e j).val.val := by
    have hlt : (e i).val < (e j).val := e.strictMono hij
    have hne := hs (e i).val (e i).property (e j).val (e j).property
    change (e i).val.val < (e j).val.val at hlt
    omega
  have hf := separatedPrefixes_injective E hE hiE s.card (fun i => (e i).val.val) hr
  have he : (FreeGroup.lift (fun i : Fin s.card => segment E 0 ((e i).val.val+2))).comp
      (FreeGroup.map e.symm) = FreeGroup.lift (fun i : s => segment E 0 (i.val.val+2)) := by
    ext i
    simp
  rw [← he]
  exact hf.comp (FreeGroup.map_injective e.symm.injective)

theorem mk_eq_one_of_restricted_lift {ι : Type uι} {G : Type uG} [Group G]
    (f : ι → G) (s : Finset ι)
    (hf : Function.Injective (FreeGroup.lift (fun i : s => f i.val)))
    (L : List (ι × Bool)) (hL : ∀ p ∈ L, p.1 ∈ s)
    (he : FreeGroup.lift f (FreeGroup.mk L) = 1) : FreeGroup.mk L = 1 := by
  classical
  by_cases hs : s.Nonempty
  · let z : s := ⟨hs.choose,hs.choose_spec⟩
    let r (i : ι) : s := if h : i ∈ s then ⟨i,h⟩ else z
    have hr (i : ι) (hi : i ∈ s) : (r i).val = i := by simp [r,hi]
    let R := (FreeGroup.map r) (FreeGroup.mk L)
    have hR : FreeGroup.map (fun i : s => i.val) R = FreeGroup.mk L := by
      simp only [R,FreeGroup.map.mk,List.map_map]
      congr 1
      have hmap : L.map ((fun x : s × Bool => (x.1.val,x.2)) ∘
          (fun x : ι × Bool => (r x.1,x.2))) = L.map id := by
        apply List.map_congr_left
        intro p hp
        exact Prod.ext (hr p.1 (hL p hp)) rfl
      exact hmap.trans (List.map_id L)
    have hh : (FreeGroup.lift f).comp (FreeGroup.map (fun i : s => i.val)) =
        FreeGroup.lift (fun i : s => f i.val) := by ext i; simp
    have heR : FreeGroup.lift (fun i : s => f i.val) R = 1 := by
      rw [← hh, MonoidHom.comp_apply,hR,he]
    have hR1 : R = 1 := hf (heR.trans (map_one _).symm)
    rw [← hR,hR1,map_one]
  · have hnil : L = [] := by
      apply List.eq_nil_iff_forall_not_mem.mpr
      intro p hp
      exact hs ⟨p.1,hL p hp⟩
    subst L
    rfl

theorem prefixRelation_of_separated {m : ℕ} (E : ℕ → ℤ) (hE : ∀ j, E j ≠ 0)
    (hiE : Function.Injective E) (L : List (Fin m × Bool))
    (hsep : ∀ p ∈ L, ∀ q ∈ L, p.1.val+1 ≠ q.1.val)
    (he : FreeGroup.lift (fun i : Fin m => segment E 0 (i.val+2)) (FreeGroup.mk L) = 1) :
    FreeGroup.mk L = 1 := by
  classical
  let s := (L.map Prod.fst).toFinset
  have hs : ∀ i ∈ s, ∀ j ∈ s, i.val+1 ≠ j.val := by
    intro i hi j hj
    obtain ⟨p,hp,rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hi)
    obtain ⟨q,hq,rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hj)
    exact hsep p hp q hq
  apply mk_eq_one_of_restricted_lift _ s (separatedSetPrefixes_injective E hE hiE s hs) L _ he
  intro p hp
  exact List.mem_toFinset.mpr (List.mem_map.mpr ⟨p,hp,rfl⟩)

end RankTwo

end

end FreeGroupFactorMain

end OAI
end M_RankTwoWords

-- ===== module OAI.Analysis.FreeGroupFactor.RankTwoCounting =====
section M_RankTwoCounting
namespace OAI

noncomputable section

universe uG uI uJ uι

open Set Metric Filter
open scoped NNReal Topology BigOperators ContDiff

open scoped Classical

namespace FreeGroupFactorMain
namespace RankTwo

section

theorem top_power_dominates (B L k : ℕ) (hB : L < B) (hk : 0 < k) :
    (L : ℤ) * (B : ℤ)^(k-1) < (B : ℤ)^k := by
  have hb : (0 : ℤ) < B := by omega
  have hp : (0 : ℤ) < (B : ℤ)^(k-1) := pow_pos hb _
  calc
    _ < (B : ℤ) * (B : ℤ)^(k-1) := mul_lt_mul_of_pos_right (by exact_mod_cast hB) hp
    _ = (B : ℤ)^k := by rw [mul_comm, ← pow_succ]; congr 1; omega

theorem power_sum_ne_zero {m B L : ℕ} (hB : m * L < B)
    (c : Fin m → ℤ) (hc : ∀ i, |c i| ≤ L) (hne : ∃ i, c i ≠ 0) :
    ∑ i, c i * (B : ℤ)^i.val ≠ 0 := by
  classical
  let s : Finset (Fin m) := Finset.univ.filter (fun i => c i ≠ 0)
  have hs : s.Nonempty := by obtain ⟨i,hi⟩ := hne; exact ⟨i,by simp [s,hi]⟩
  let j := s.max' hs
  have hj : c j ≠ 0 := (Finset.mem_filter.mp (Finset.max'_mem s hs)).2
  have hm : 0 < m := by obtain ⟨i,_⟩ := hne; exact lt_of_le_of_lt (Nat.zero_le i.val) i.is_lt
  have hL : 0 < L := by
    obtain ⟨i,hi⟩ := hne
    have hci := hc i
    have : 1 ≤ |c i| := by have := abs_pos.mpr hi; omega
    omega
  have hb : (0 : ℤ) < B := by
    have : 0 < m * L := Nat.mul_pos hm hL
    omega
  have hvan (i : Fin m) (hij : j < i) : c i = 0 := by
    by_contra hi
    have him : i ∈ s := by simp [s,hi]
    exact (not_lt_of_ge (Finset.le_max' s i him)) hij
  have hsplit : (∑ i, c i * (B : ℤ)^i.val) =
      c j * (B : ℤ)^j.val + ∑ i ∈ Finset.univ.erase j, c i * (B : ℤ)^i.val := by
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ j)]
  rw [hsplit]
  by_cases hj0 : j.val = 0
  · have hrest : ∑ i ∈ Finset.univ.erase j, c i * (B : ℤ)^i.val = 0 := by
      apply Finset.sum_eq_zero
      intro i hi
      have hij : j < i := by
        have hine := (Finset.mem_erase.mp hi).1
        have hiv : i.val ≠ j.val := fun h => hine (Fin.ext h)
        change j.val < i.val
        omega
      rw [hvan i hij,zero_mul]
    simpa [hrest,hj0] using hj
  · have hrest : |∑ i ∈ Finset.univ.erase j, c i * (B : ℤ)^i.val| ≤
        (m : ℤ) * L * (B : ℤ)^(j.val-1) := by
      calc
        _ ≤ ∑ i ∈ Finset.univ.erase j, |c i * (B : ℤ)^i.val| :=
          Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ _i ∈ Finset.univ.erase j, (L : ℤ) * (B : ℤ)^(j.val-1) := by
          apply Finset.sum_le_sum
          intro i hi
          by_cases hij : i < j
          · rw [abs_mul,abs_of_nonneg (pow_nonneg hb.le _)]
            gcongr
            · exact hc i
            · exact_mod_cast (by omega : i.val ≤ j.val-1)
          · have hji : j < i := lt_of_le_of_ne (le_of_not_gt hij)
                (by exact (Finset.mem_erase.mp hi).1.symm)
            rw [hvan i hji,zero_mul,abs_zero]
            positivity
        _ ≤ (m : ℤ) * L * (B : ℤ)^(j.val-1) := by
          simp only [Finset.sum_const, nsmul_eq_mul]
          have hcard : ((Finset.univ.erase j).card : ℤ) ≤ m := by
            exact_mod_cast (show (Finset.univ.erase j).card ≤ m by simp only [Finset.card_erase_of_mem (Finset.mem_univ j),Finset.card_univ,Fintype.card_fin]; omega)
          have hn : 0 ≤ (L : ℤ) * (B : ℤ)^(j.val-1) := by positivity
          nlinarith [mul_le_mul_of_nonneg_right hcard hn]
    have hdom : (m : ℤ) * L * (B : ℤ)^(j.val-1) < (B : ℤ)^j.val := by
      simpa [Nat.cast_mul] using top_power_dominates B (m*L) j.val hB (Nat.pos_of_ne_zero hj0)
    have hlead : (B : ℤ)^j.val ≤ |c j * (B : ℤ)^j.val| := by
      rw [abs_mul,abs_of_nonneg (pow_nonneg hb.le _)]
      have hci : 1 ≤ |c j| := by have := abs_pos.mpr hj; omega
      nlinarith [pow_nonneg hb.le j.val]
    intro heq
    have habs : |c j * (B : ℤ)^j.val| =
        |∑ i ∈ Finset.univ.erase j, c i * (B : ℤ)^i.val| := by
      have := eq_neg_of_add_eq_zero_left heq
      rw [this,abs_neg]
    omega

def bExponentHom : SyllableGroup →* Multiplicative ℤ :=
  Monoid.CoprodI.lift (fun i => if i then 1 else MonoidHom.id _)

def bExponent (g : SyllableGroup) : ℤ := Multiplicative.toAdd (bExponentHom g)

@[simp] theorem bExponent_one : bExponent 1 = 0 := by simp [bExponent]
@[simp] theorem bExponent_mul (g h : SyllableGroup) : bExponent (g*h) = bExponent g+bExponent h := by
  simp [bExponent]
@[simp] theorem bExponent_inv (g : SyllableGroup) : bExponent g⁻¹ = -bExponent g := by
  simp [bExponent]
@[simp] theorem bExponent_a (z : ℤ) : bExponent (syllable true z) = 0 := by
  simp [bExponent,bExponentHom,syllable]
@[simp] theorem bExponent_b (z : ℤ) : bExponent (syllable false z) = z := by
  simp [bExponent,bExponentHom,syllable]
@[simp] theorem bExponent_piece (E : ℕ → ℤ) (j : ℕ) : bExponent (piece E j) = E j := by
  simp [piece]

theorem bExponent_segment (B k : ℕ) :
    bExponent (segment (runExponent B) 0 k) = (B : ℤ)^k-1 := by
  induction k with
  | zero => simp
  | succ k ih => simp only [segment_succ,bExponent_mul,bExponent_piece,zero_add,ih]
                 simp only [runExponent,pow_succ]
                 ring

def boolSign (b : Bool) : ℤ := if b then 1 else -1

@[simp] theorem boolSign_true : boolSign true = 1 := rfl
@[simp] theorem boolSign_false : boolSign false = -1 := rfl
@[simp] theorem boolSign_not (b : Bool) : boolSign (!b) = -boolSign b := by cases b <;> rfl
@[simp] theorem abs_boolSign (b : Bool) : |boolSign b| = 1 := by cases b <;> norm_num [boolSign]

def labelCoefficient {I : Type uI} [Fintype I] {m : ℕ}
    (b : I → Bool) (x : I → Fin m) (j : Fin m) : ℤ :=
  ∑ i, if x i = j then boolSign (b i) else 0

theorem labelCoefficient_abs_le {I : Type uI} [Fintype I] {m : ℕ}
    (b : I → Bool) (x : I → Fin m) (j : Fin m) :
    |labelCoefficient b x j| ≤ Fintype.card I := by
  classical
  unfold labelCoefficient
  calc
    _ ≤ ∑ i, |if x i = j then boolSign (b i) else 0| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _i : I, (1 : ℤ) := by apply Finset.sum_le_sum; intro i _; split_ifs <;> simp
    _ = _ := by simp

theorem labelCoefficient_sum_mul {I : Type uI} [Fintype I] {m : ℕ}
    (b : I → Bool) (x : I → Fin m) (f : Fin m → ℤ) :
    ∑ j, labelCoefficient b x j * f j = ∑ i, boolSign (b i)*f (x i) := by
  classical
  simp only [labelCoefficient,Finset.sum_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  simp [ite_mul]

theorem labelCoefficient_eq_zero {I : Type uI} [Fintype I] {m B : ℕ}
    (hB : m * Fintype.card I < B) (hb : 2 ≤ B)
    (b : I → Bool) (x : I → Fin m)
    (hcharge : ∑ i, boolSign (b i) = 0)
    (hexp : ∑ i, boolSign (b i)*((B : ℤ)^((x i).val+2)-1) = 0) :
    ∀ j, labelCoefficient b x j = 0 := by
  classical
  have hn : (B : ℤ) ≠ 0 := by omega
  have he : ∑ i, boolSign (b i)*(B : ℤ)^(x i).val = 0 := by
    have hh : ∑ i, boolSign (b i)*((B : ℤ)^((x i).val+2)-1) =
        (∑ i, boolSign (b i)*(B : ℤ)^(x i).val)*(B : ℤ)^2 - ∑ i, boolSign (b i) := by
      simp only [pow_add,mul_sub,mul_one,Finset.sum_sub_distrib,Finset.sum_mul,mul_assoc]
    rw [hh,hcharge,sub_zero] at hexp
    exact (mul_eq_zero.mp hexp).resolve_right (pow_ne_zero _ hn)
  intro j
  by_contra hj
  have hne := power_sum_ne_zero hB (labelCoefficient b x) (labelCoefficient_abs_le b x) ⟨j,hj⟩
  apply hne
  rw [labelCoefficient_sum_mul]
  exact he

def AdjacentValues {m r : ℕ} (p : Fin r → Fin m) : Prop :=
  ∃ i j, (p i).val + 1 = (p j).val

def Covers {m r : ℕ} (p q : Fin r → Fin m) : Prop := ∀ i, ∃ j, p j = q i

theorem covers_iff {m r : ℕ} (p q : Fin r → Fin m) :
    Covers p q ↔ ∃ σ : Fin r → Fin r, q = p ∘ σ := by
  classical
  constructor
  · intro h
    choose σ hσ using h
    exact ⟨σ,funext (fun i => (hσ i).symm)⟩
  · rintro ⟨σ,rfl⟩ i
    exact ⟨σ i,rfl⟩

def adjacentPairs (m r : ℕ) (i j : Fin r) : Finset (Fin r → Fin m) :=
  Finset.univ.filter (fun p => (p i).val+1 = (p j).val)

theorem card_adjacentPairs_le (m r : ℕ) (i j : Fin r) :
    (adjacentPairs m r i j).card ≤ m^(r-1) := by
  classical
  by_cases hij : i = j
  · subst j
    simp [adjacentPairs]
  · let restrict : {p // p ∈ adjacentPairs m r i j} → ({x : Fin r // x ≠ j} → Fin m) :=
      fun p x => p.val x.val
    have hinj : Function.Injective restrict := by
      intro p q hpq
      apply Subtype.ext
      funext x
      by_cases hx : x = j
      · subst x
        have hpi := (Finset.mem_filter.mp p.property).2
        have hqi := (Finset.mem_filter.mp q.property).2
        have hei : p.val i = q.val i := congrFun hpq ⟨i,hij⟩
        apply Fin.ext
        omega
      · exact congrFun hpq ⟨x,hx⟩
    have hc := Fintype.card_le_of_injective restrict hinj
    have hj : Fintype.card {x : Fin r // x ≠ j} = r-1 := by
      simp [Fintype.card_subtype_compl]
    simpa only [Fintype.card_coe,Fintype.card_fun,Fintype.card_fin,hj] using hc

def adjacentFunctions (m r : ℕ) : Finset (Fin r → Fin m) := by
  classical
  exact Finset.univ.filter AdjacentValues

theorem adjacentFunctions_eq (m r : ℕ) :
    adjacentFunctions m r = Finset.univ.biUnion (fun i : Fin r =>
      Finset.univ.biUnion (fun j : Fin r => adjacentPairs m r i j)) := by
  classical
  ext p
  simp [adjacentFunctions,AdjacentValues,adjacentPairs]

theorem card_adjacentFunctions_le (m r : ℕ) :
    (adjacentFunctions m r).card ≤ r^2 * m^(r-1) := by
  classical
  rw [adjacentFunctions_eq]
  calc
    _ ≤ ∑ i : Fin r, (Finset.univ.biUnion (fun j : Fin r => adjacentPairs m r i j)).card :=
      Finset.card_biUnion_le
    _ ≤ ∑ i : Fin r, ∑ j : Fin r, (adjacentPairs m r i j).card :=
      Finset.sum_le_sum (fun _ _ => Finset.card_biUnion_le)
    _ ≤ ∑ _i : Fin r, ∑ _j : Fin r, m^(r-1) := by
      gcongr with i _ j _
      exact card_adjacentPairs_le m r i j
    _ = _ := by simp [pow_two,Nat.mul_assoc]

def coveredPairs (m r : ℕ) : Finset ((Fin r → Fin m) × (Fin r → Fin m)) := by
  classical
  exact Finset.univ.filter (fun p => Covers p.1 p.2)

def badCoveredPairs (m r : ℕ) : Finset ((Fin r → Fin m) × (Fin r → Fin m)) := by
  classical
  exact Finset.univ.filter (fun p => Covers p.1 p.2 ∧ AdjacentValues p.1)

theorem coveredPairs_param (m r : ℕ) :
    coveredPairs m r = Finset.univ.image (fun t : (Fin r → Fin m) × (Fin r → Fin r) =>
      (t.1,t.1 ∘ t.2)) := by
  classical
  ext ⟨p,q⟩
  constructor
  · intro h
    obtain ⟨σ,hσ⟩ := (covers_iff p q).mp (Finset.mem_filter.mp h).2
    apply Finset.mem_image.mpr
    exact ⟨(p,σ),Finset.mem_univ _,Prod.ext rfl hσ.symm⟩
  · intro h
    obtain ⟨⟨p',σ⟩,_,he⟩ := Finset.mem_image.mp h
    have hp : p' = p := congrArg Prod.fst he
    have hq : p' ∘ σ = q := congrArg Prod.snd he
    subst p'
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,(covers_iff p q).mpr ⟨σ,hq.symm⟩⟩

theorem card_coveredPairs_le (m r : ℕ) :
    (coveredPairs m r).card ≤ m^r * r^r := by
  classical
  rw [coveredPairs_param]
  simpa using Finset.card_image_le (s := (Finset.univ : Finset ((Fin r → Fin m) × (Fin r → Fin r))))
    (f := fun t => (t.1,t.1 ∘ t.2))

theorem badCoveredPairs_param (m r : ℕ) :
    badCoveredPairs m r = ((adjacentFunctions m r) ×ˢ (Finset.univ : Finset (Fin r → Fin r))).image
      (fun t => (t.1,t.1 ∘ t.2)) := by
  classical
  ext ⟨p,q⟩
  constructor
  · intro h
    obtain ⟨hc,ha⟩ := (Finset.mem_filter.mp h).2
    obtain ⟨σ,hσ⟩ := (covers_iff p q).mp hc
    apply Finset.mem_image.mpr
    refine ⟨(p,σ),?_,Prod.ext rfl hσ.symm⟩
    exact Finset.mem_product.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _,ha⟩,Finset.mem_univ _⟩
  · intro h
    obtain ⟨⟨p',σ⟩,hm,he⟩ := Finset.mem_image.mp h
    have hp : p' = p := congrArg Prod.fst he
    have hq : p' ∘ σ = q := congrArg Prod.snd he
    subst p'
    have ha := (Finset.mem_filter.mp (Finset.mem_product.mp hm).1).2
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,(covers_iff p q).mpr ⟨σ,hq.symm⟩,ha⟩

theorem card_badCoveredPairs_le (m r : ℕ) :
    (badCoveredPairs m r).card ≤ (r^2 * r^r) * m^(r-1) := by
  classical
  rw [badCoveredPairs_param]
  calc
    _ ≤ ((adjacentFunctions m r) ×ˢ (Finset.univ : Finset (Fin r → Fin r))).card := Finset.card_image_le
    _ = (adjacentFunctions m r).card * r^r := by simp
    _ ≤ (r^2 * m^(r-1)) * r^r := Nat.mul_le_mul_right _ (card_adjacentFunctions_le m r)
    _ = _ := by ring

variable {I : Type uI}

def coloredEncode {m r : ℕ} (b : I → Bool)
    (eP : Fin r ≃ {i // b i = true}) (eN : Fin r ≃ {i // b i = false})
    (x : I → Fin m) : (Fin r → Fin m) × (Fin r → Fin m) :=
  (fun j => x (eP j).val, fun j => x (eN j).val)

theorem coloredEncode_injective {m r : ℕ} (b : I → Bool)
    (eP : Fin r ≃ {i // b i = true}) (eN : Fin r ≃ {i // b i = false}) :
    Function.Injective (coloredEncode (m := m) b eP eN) := by
  intro x y h
  funext i
  cases hi : b i with
  | false =>
    have he := congrFun (congrArg Prod.snd h) (eN.symm ⟨i,hi⟩)
    simpa only [coloredEncode,Equiv.apply_symm_apply] using he
  | true =>
    have he := congrFun (congrArg Prod.fst h) (eP.symm ⟨i,hi⟩)
    simpa only [coloredEncode,Equiv.apply_symm_apply] using he

def ColoredCovers {m : ℕ} (b : I → Bool) (x : I → Fin m) : Prop :=
  ∀ i, b i = false → ∃ j, b j = true ∧ x j = x i

def ColoredAdjacent {m : ℕ} (b : I → Bool) (x : I → Fin m) : Prop :=
  ∃ i j, b i = true ∧ b j = true ∧ (x i).val+1 = (x j).val

theorem coloredEncode_covers {m r : ℕ} (b : I → Bool)
    (eP : Fin r ≃ {i // b i = true}) (eN : Fin r ≃ {i // b i = false})
    (x : I → Fin m) (h : ColoredCovers b x) :
    Covers (coloredEncode b eP eN x).1 (coloredEncode b eP eN x).2 := by
  intro i
  obtain ⟨j,hj,he⟩ := h (eN i).val (eN i).property
  refine ⟨eP.symm ⟨j,hj⟩,?_⟩
  simpa only [coloredEncode,Equiv.apply_symm_apply] using he

theorem coloredEncode_adjacent {m r : ℕ} (b : I → Bool)
    (eP : Fin r ≃ {i // b i = true}) (eN : Fin r ≃ {i // b i = false})
    (x : I → Fin m) (h : ColoredAdjacent b x) :
    AdjacentValues (coloredEncode b eP eN x).1 := by
  obtain ⟨i,j,hi,hj,he⟩ := h
  refine ⟨eP.symm ⟨i,hi⟩,eP.symm ⟨j,hj⟩,?_⟩
  simpa only [coloredEncode,Equiv.apply_symm_apply] using he

theorem card_coloredCovered_le {m r : ℕ} (b : I → Bool)
    (eP : Fin r ≃ {i // b i = true}) (eN : Fin r ≃ {i // b i = false})
    (s : Finset (I → Fin m)) (hs : ∀ x ∈ s, ColoredCovers b x) :
    s.card ≤ m^r * r^r := by
  classical
  have he : s.image (coloredEncode b eP eN) ⊆ coveredPairs m r := by
    intro y hy
    obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp hy
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,coloredEncode_covers b eP eN x (hs x hx)⟩
  calc
    _ = (s.image (coloredEncode b eP eN)).card := (Finset.card_image_of_injective s (coloredEncode_injective b eP eN)).symm
    _ ≤ (coveredPairs m r).card := Finset.card_le_card he
    _ ≤ _ := card_coveredPairs_le m r

theorem card_coloredBad_le {m r : ℕ} (b : I → Bool)
    (eP : Fin r ≃ {i // b i = true}) (eN : Fin r ≃ {i // b i = false})
    (s : Finset (I → Fin m))
    (hs : ∀ x ∈ s, ColoredCovers b x ∧ ColoredAdjacent b x) :
    s.card ≤ (r^2 * r^r) * m^(r-1) := by
  classical
  have he : s.image (coloredEncode b eP eN) ⊆ badCoveredPairs m r := by
    intro y hy
    obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp hy
    obtain ⟨hc,ha⟩ := hs x hx
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,coloredEncode_covers b eP eN x hc,
      coloredEncode_adjacent b eP eN x ha⟩
  calc
    _ = (s.image (coloredEncode b eP eN)).card := (Finset.card_image_of_injective s (coloredEncode_injective b eP eN)).symm
    _ ≤ (badCoveredPairs m r).card := Finset.card_le_card he
    _ ≤ _ := card_badCoveredPairs_le m r

end

def prefixHom (B m : ℕ) : FreeGroup (Fin m) →* SyllableGroup :=
  FreeGroup.lift (fun i => segment (runExponent B) 0 (i.val+2))

def patternWord {m l : ℕ} (b : Fin l → Bool) (x : Fin l → Fin m) : FreeGroup (Fin m) :=
  FreeGroup.mk (List.ofFn (fun i => (x i,b i)))

def pairColors {I : Type uI} {J : Type uJ} (b : I → Bool) (c : J → Bool) : I ⊕ J → Bool :=
  Sum.elim b (fun j => !(c j))

def pairLabels {I : Type uI} {J : Type uJ} {m : ℕ} (x : I → Fin m) (y : J → Fin m) : I ⊕ J → Fin m :=
  Sum.elim x y

theorem pairLabels_injective {I : Type uI} {J : Type uJ} {m : ℕ} :
    Function.Injective (fun p : (I → Fin m) × (J → Fin m) => pairLabels p.1 p.2) := by
  intro p q h
  apply Prod.ext
  · funext i; exact congrFun h (.inl i)
  · funext j; exact congrFun h (.inr j)

theorem bExponent_lift_mk {ι : Type uι} (f : ι → SyllableGroup) (L : List (ι × Bool)) :
    bExponent (FreeGroup.lift f (FreeGroup.mk L)) =
      (L.map (fun p => boolSign p.2 * bExponent (f p.1))).sum := by
  rw [FreeGroup.lift_mk]
  induction L with
  | nil => simp
  | cons p L ih =>
    try simp only [Bool.cond_eq_ite] at ih ⊢
    cases p with | mk i b => cases b <;> simp [ih]

theorem bExponent_pattern (B m l : ℕ) (b : Fin l → Bool) (x : Fin l → Fin m) :
    bExponent (prefixHom B m (patternWord b x)) =
      ∑ i, boolSign (b i) * ((B : ℤ)^((x i).val+2)-1) := by
  unfold prefixHom patternWord
  rw [bExponent_lift_mk,List.map_ofFn,List.sum_ofFn]
  simp only [bExponent_segment]
  rfl

theorem covers_of_balanced {I : Type uI} [Fintype I] {m : ℕ}
    (b : I → Bool) (x : I → Fin m) (he : ∀ j, labelCoefficient b x j = 0) :
    ColoredCovers b x := by
  classical
  intro i hi
  by_contra hn
  have hno (j : I) (hj : x j = x i) : b j = false := by
    cases hb : b j with
    | false => rfl
    | true => exact False.elim (hn ⟨j,hb,hj⟩)
  have hle (j : I) : (if x j = x i then boolSign (b j) else 0 : ℤ) ≤ 0 := by
    split_ifs with hj
    · rw [hno j hj]; norm_num
    · rfl
  have hlt : (∑ j, if x j = x i then boolSign (b j) else 0 : ℤ) < ∑ _j : I, 0 := by
    apply Finset.sum_lt_sum (fun j _ => hle j)
    exact ⟨i,Finset.mem_univ _,by simp [hi]⟩
  have hz := he (x i)
  simp only [labelCoefficient] at hz
  simp only [Finset.sum_const_zero] at hlt
  omega

theorem collision_covers {m l k B : ℕ} (hB : m * (l+k) < B) (hb : 2 ≤ B)
    (b : Fin l → Bool) (c : Fin k → Bool) (x : Fin l → Fin m) (y : Fin k → Fin m)
    (hc : ∑ i, boolSign (b i) = ∑ j, boolSign (c j))
    (he : prefixHom B m (patternWord b x) = prefixHom B m (patternWord c y)) :
    ColoredCovers (pairColors b c) (pairLabels x y) := by
  have he' := congrArg bExponent he
  rw [bExponent_pattern,bExponent_pattern] at he'
  have hcharge : ∑ i, boolSign (pairColors b c i) = 0 := by
    simp only [Fintype.sum_sum_type,pairColors,Sum.elim_inl,Sum.elim_inr,boolSign_not,
      Finset.sum_neg_distrib,hc,add_neg_cancel]
  have hexp : ∑ i, boolSign (pairColors b c i)*((B : ℤ)^((pairLabels x y i).val+2)-1) = 0 := by
    simp only [Fintype.sum_sum_type,pairColors,pairLabels,Sum.elim_inl,Sum.elim_inr,
      boolSign_not,neg_mul,Finset.sum_neg_distrib,he',add_neg_cancel]
  apply covers_of_balanced
  apply labelCoefficient_eq_zero (by simpa only [Fintype.card_sum,Fintype.card_fin] using hB) hb _ _ hcharge hexp

theorem separated_of_covers {I : Type uI} {m : ℕ} (b : I → Bool) (x : I → Fin m)
    (hc : ColoredCovers b x) (ha : ¬ColoredAdjacent b x) :
    ∀ i j, (x i).val+1 ≠ (x j).val := by
  have hp (i : I) : ∃ j, b j = true ∧ x j = x i := by
    cases hi : b i with
    | false => exact hc i hi
    | true => exact ⟨i,hi,rfl⟩
  intro i j he
  obtain ⟨u,hu,heu⟩ := hp i
  obtain ⟨v,hv,hev⟩ := hp j
  exact ha ⟨u,v,hu,hv,by simpa only [heu,hev] using he⟩

theorem collision_free_of_separated {m l k B : ℕ} (hb : 2 ≤ B)
    (b : Fin l → Bool) (c : Fin k → Bool) (x : Fin l → Fin m) (y : Fin k → Fin m)
    (hs : ∀ i j, (pairLabels x y i).val+1 ≠ (pairLabels x y j).val)
    (he : prefixHom B m (patternWord b x) = prefixHom B m (patternWord c y)) :
    patternWord b x = patternWord c y := by
  let L := List.ofFn (fun i => (x i,b i)) ++ FreeGroup.invRev (List.ofFn (fun j => (y j,c j)))
  have hlabel (p : Fin m × Bool) (hp : p ∈ L) : ∃ i, pairLabels x y i = p.1 := by
    simp only [L,List.mem_append,FreeGroup.invRev,List.mem_reverse,List.mem_map,List.mem_ofFn] at hp
    rcases hp with h | ⟨q,⟨j,hj⟩,hq⟩
    · obtain ⟨i,hi⟩ := h
      exact ⟨.inl i,congrArg Prod.fst hi⟩
    · subst q
      exact ⟨.inr j,congrArg Prod.fst hq⟩
  have hsep : ∀ p ∈ L, ∀ q ∈ L, p.1.val+1 ≠ q.1.val := by
    intro p hp q hq
    obtain ⟨i,hi⟩ := hlabel p hp
    obtain ⟨j,hj⟩ := hlabel q hq
    simpa only [hi,hj] using hs i j
  have hmk : FreeGroup.mk L = patternWord b x * (patternWord c y)⁻¹ := by
    rw [patternWord,patternWord,FreeGroup.inv_mk,FreeGroup.mul_mk]
  have hrel : prefixHom B m (FreeGroup.mk L) = 1 := by
    rw [hmk,map_mul,map_inv,he,mul_inv_cancel]
  have hzero := prefixRelation_of_separated (runExponent B)
    (fun j => ne_of_gt (runExponent_pos hb j)) (runExponent_strictMono hb).injective L hsep hrel
  rw [hmk,mul_inv_eq_one] at hzero
  exact hzero

theorem collision_bad_adjacent {m l k B : ℕ} (hB : m * (l+k) < B) (hb : 2 ≤ B)
    (b : Fin l → Bool) (c : Fin k → Bool) (x : Fin l → Fin m) (y : Fin k → Fin m)
    (hc : ∑ i, boolSign (b i) = ∑ j, boolSign (c j))
    (he : prefixHom B m (patternWord b x) = prefixHom B m (patternWord c y))
    (hne : patternWord b x ≠ patternWord c y) :
    ColoredCovers (pairColors b c) (pairLabels x y) ∧
      ColoredAdjacent (pairColors b c) (pairLabels x y) := by
  have hc' := collision_covers hB hb b c x y hc he
  refine ⟨hc',?_⟩
  by_contra ha
  exact hne (collision_free_of_separated hb b c x y (separated_of_covers _ _ hc' ha) he)

theorem card_patternCollisions_le {m l k B r : ℕ} (hB : m*(l+k) < B) (hb : 2 ≤ B)
    (b : Fin l → Bool) (c : Fin k → Bool)
    (eP : Fin r ≃ {i // pairColors b c i = true})
    (eN : Fin r ≃ {i // pairColors b c i = false})
    (hc : ∑ i, boolSign (b i) = ∑ j, boolSign (c j))
    (s : Finset ((Fin l → Fin m) × (Fin k → Fin m)))
    (hs : ∀ p ∈ s, prefixHom B m (patternWord b p.1) = prefixHom B m (patternWord c p.2)) :
    s.card ≤ m^r * r^r := by
  classical
  let t := s.image (fun p => pairLabels p.1 p.2)
  have ht : ∀ x ∈ t, ColoredCovers (pairColors b c) x := by
    intro x hx
    obtain ⟨p,hp,rfl⟩ := Finset.mem_image.mp hx
    exact collision_covers hB hb b c p.1 p.2 hc (hs p hp)
  have hh := card_coloredCovered_le (pairColors b c) eP eN t ht
  rwa [Finset.card_image_of_injective s pairLabels_injective] at hh

theorem card_patternBadCollisions_le {m l k B r : ℕ} (hB : m*(l+k) < B) (hb : 2 ≤ B)
    (b : Fin l → Bool) (c : Fin k → Bool)
    (eP : Fin r ≃ {i // pairColors b c i = true})
    (eN : Fin r ≃ {i // pairColors b c i = false})
    (hc : ∑ i, boolSign (b i) = ∑ j, boolSign (c j))
    (s : Finset ((Fin l → Fin m) × (Fin k → Fin m)))
    (hs : ∀ p ∈ s, prefixHom B m (patternWord b p.1) = prefixHom B m (patternWord c p.2) ∧
      patternWord b p.1 ≠ patternWord c p.2) :
    s.card ≤ (r^2*r^r)*m^(r-1) := by
  classical
  let t := s.image (fun p => pairLabels p.1 p.2)
  have ht : ∀ x ∈ t, ColoredCovers (pairColors b c) x ∧ ColoredAdjacent (pairColors b c) x := by
    intro x hx
    obtain ⟨p,hp,rfl⟩ := Finset.mem_image.mp hx
    exact collision_bad_adjacent hB hb b c p.1 p.2 hc (hs p hp).1 (hs p hp).2
  have hh := card_coloredBad_le (pairColors b c) eP eN t ht
  rwa [Finset.card_image_of_injective s pairLabels_injective] at hh

theorem card_patternCollisions_le_free_add {m l k B r : ℕ} (hB : m*(l+k) < B) (hb : 2 ≤ B)
    (b : Fin l → Bool) (c : Fin k → Bool)
    (eP : Fin r ≃ {i // pairColors b c i = true})
    (eN : Fin r ≃ {i // pairColors b c i = false})
    (hc : ∑ i, boolSign (b i) = ∑ j, boolSign (c j))
    (s : Finset ((Fin l → Fin m) × (Fin k → Fin m))) :
    (s.filter (fun p => prefixHom B m (patternWord b p.1) = prefixHom B m (patternWord c p.2))).card ≤
      (s.filter (fun p => patternWord b p.1 = patternWord c p.2)).card + (r^2*r^r)*m^(r-1) := by
  classical
  let t := s.filter (fun p => prefixHom B m (patternWord b p.1) = prefixHom B m (patternWord c p.2))
  let u := t.filter (fun p => patternWord b p.1 = patternWord c p.2)
  let v := t.filter (fun p => ¬ patternWord b p.1 = patternWord c p.2)
  have huc : u.card ≤ (s.filter (fun p => patternWord b p.1 = patternWord c p.2)).card := by
    apply Finset.card_le_card
    intro p hp
    exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp (Finset.mem_filter.mp hp).1).1,
      (Finset.mem_filter.mp hp).2⟩
  have hvc : v.card ≤ (r^2*r^r)*m^(r-1) := by
    apply card_patternBadCollisions_le hB hb b c eP eN hc v
    intro p hp
    exact ⟨(Finset.mem_filter.mp (Finset.mem_filter.mp hp).1).2,(Finset.mem_filter.mp hp).2⟩
  have he : u.card+v.card = t.card := Finset.card_filter_add_card_filter_not _
  change t.card ≤ _
  omega

def alternating (b : Bool) : (l : ℕ) → Fin l → Bool
  | 0 => Fin.elim0
  | l+1 => Fin.cases b (alternating (!b) l)

@[simp] theorem alternating_zero (b : Bool) (l : ℕ) : alternating b (l+1) 0 = b := rfl
@[simp] theorem alternating_succ (b : Bool) (l : ℕ) (i : Fin l) :
    alternating b (l+1) i.succ = alternating (!b) l i := rfl

theorem signed_ofFn {ι : Type uι} (b : Bool) (l : ℕ) (x : Fin l → ι) :
    Radial.signed b (List.ofFn x) = List.ofFn (fun i => (x i,alternating b l i)) := by
  induction l generalizing b with
  | zero => simp [Radial.signed]
  | succ l ih =>
    rw [List.ofFn_succ,Radial.signed,ih,List.ofFn_succ]
    rfl

theorem vertex_ofFn {m l : ℕ} (b : Bool) (x : Fin l → Fin m) :
    Radial.vertex b (List.ofFn x) = patternWord (alternating b l) x := by
  unfold Radial.vertex patternWord
  rw [signed_ofFn]

def positiveCount (b : Bool) (l : ℕ) : ℕ := ∑ i, if alternating b l i = true then 1 else 0

@[simp] theorem positiveCount_zero (b : Bool) : positiveCount b 0 = 0 := by simp [positiveCount]
@[simp] theorem positiveCount_succ (b : Bool) (l : ℕ) :
    positiveCount b (l+1) = (if b = true then 1 else 0)+positiveCount (!b) l := by
  simp only [positiveCount,Fin.sum_univ_succ,alternating_zero,alternating_succ]
  rfl

theorem positiveCount_two (b : Bool) (l : ℕ) : positiveCount b (l+2) = 1+positiveCount b l := by
  rw [positiveCount_succ,positiveCount_succ]
  cases b <;> simp

theorem positiveCount_even (b : Bool) (k : ℕ) : positiveCount b (2*k) = k := by
  induction k with
  | zero => simp
  | succ k ih => rw [Nat.mul_succ,positiveCount_two,ih]; omega

theorem positiveCount_odd (b : Bool) (k : ℕ) :
    positiveCount b (2*k+1) = (if b = true then 1 else 0)+k := by
  rw [positiveCount_succ,positiveCount_even]

theorem zz0b (b : Bool) (l : ℕ) :
    Fintype.card {i // alternating b l i = true} = positiveCount b l := by
  classical
  rw [Fintype.card_subtype,Finset.card_filter]
  rfl

theorem zz0j (b : Bool) (l : ℕ) :
    Fintype.card {i // alternating b l i = false} = l-positiveCount b l := by
  classical
  have hh := Fintype.card_subtype_compl (fun i : Fin l => alternating b l i = true)
  simpa only [Bool.not_eq_true,Fintype.card_fin,zz0b] using hh

theorem alternating_charge (b : Bool) (l : ℕ) :
    (∑ i, boolSign (alternating b l i)) = 2*(positiveCount b l : ℤ)-l := by
  classical
  have hh (i : Fin l) : boolSign (alternating b l i) =
      2*(if alternating b l i = true then (1 : ℤ) else 0)-1 := by
    cases alternating b l i <;> norm_num
  simp only [hh,Finset.sum_sub_distrib,← Finset.mul_sum,Finset.sum_const,Finset.card_univ,
    Fintype.card_fin,nsmul_eq_mul,mul_one,positiveCount]
  push_cast
  rfl

theorem card_pairColors_pos {I : Type uI} {J : Type uJ} [Fintype I] [Fintype J]
    (b : I → Bool) (c : J → Bool) :
    Fintype.card {i // pairColors b c i = true} =
      Fintype.card {i // b i = true} + Fintype.card {j // c j = false} := by
  classical
  simp only [Fintype.card_subtype,Finset.card_filter]
  rw [Fintype.sum_sum_type]
  simp only [pairColors,Sum.elim_inl,Sum.elim_inr,Bool.not_eq_true_eq_eq_false]
  rfl

theorem card_pairColors_neg {I : Type uI} {J : Type uJ} [Fintype I] [Fintype J]
    (b : I → Bool) (c : J → Bool) :
    Fintype.card {i // pairColors b c i = false} =
      Fintype.card {i // b i = false} + Fintype.card {j // c j = true} := by
  classical
  simp only [Fintype.card_subtype,Finset.card_filter]
  rw [Fintype.sum_sum_type]
  simp only [pairColors,Sum.elim_inl,Sum.elim_inr,Bool.not_eq_false_eq_eq_true]
  rfl

end RankTwo

def coefficientPair {G : Type uG} (h k : G →₀ ℝ) : ℝ := h.sum (fun g c => c * k g)

@[simp] theorem zz1c {G : Type uG} (h : G →₀ ℝ) :
    coefficientPair h h = coefficientSqNorm h := by
  unfold coefficientPair coefficientSqNorm
  apply Finsupp.sum_congr
  intro g _
  exact (pow_two (h g)).symm

@[simp] theorem coefficientPair_zero_left {G : Type uG} (k : G →₀ ℝ) : coefficientPair 0 k = 0 := by
  simp [coefficientPair]

@[simp] theorem coefficientPair_single_left {G : Type uG} (g : G) (c : ℝ) (k : G →₀ ℝ) :
    coefficientPair (Finsupp.single g c) k = c * k g := by simp [coefficientPair]

@[simp] theorem coefficientPair_add_left {G : Type uG} (h k l : G →₀ ℝ) :
    coefficientPair (h+k) l = coefficientPair h l + coefficientPair k l := by
  exact Finsupp.sum_add_index' (fun _ => zero_mul _) (fun _ _ _ => add_mul ..)

@[simp] theorem coefficientPair_sum_left {I : Type uI} {G : Type uG} (s : Finset I) (h : I → G →₀ ℝ) (k : G →₀ ℝ) :
    coefficientPair (∑ i ∈ s, h i) k = ∑ i ∈ s, coefficientPair (h i) k := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih => simp [Finset.sum_insert hi,ih]

@[simp] theorem coefficientPair_zero_right {G : Type uG} (h : G →₀ ℝ) : coefficientPair h 0 = 0 := by
  simp [coefficientPair]

@[simp] theorem coefficientPair_add_right {G : Type uG} (h k l : G →₀ ℝ) :
    coefficientPair h (k+l) = coefficientPair h k + coefficientPair h l := by
  simp [coefficientPair,mul_add,Finsupp.sum_add]

@[simp] theorem coefficientPair_single_right {G : Type uG} (h : G →₀ ℝ) (g : G) (c : ℝ) :
    coefficientPair h (Finsupp.single g c) = h g * c := by
  classical
  simp [coefficientPair,Finsupp.sum,Finsupp.single_apply]
  exact fun h => Or.inl h

@[simp] theorem coefficientPair_sum_right {I : Type uI} {G : Type uG} (s : Finset I) (h : G →₀ ℝ) (k : I → G →₀ ℝ) :
    coefficientPair h (∑ i ∈ s, k i) = ∑ i ∈ s, coefficientPair h (k i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih => simp [Finset.sum_insert hi,ih]

theorem coefficientPair_smul_left {G : Type uG} (c : ℝ) (h k : G →₀ ℝ) :
    coefficientPair (c • h) k = c * coefficientPair h k := by
  unfold coefficientPair
  rw [Finsupp.sum_smul_index (fun _ => zero_mul _)]
  simp only [mul_assoc,Finsupp.mul_sum]

theorem zz17 {G : Type uG} (c : ℝ) (h k : G →₀ ℝ) :
    coefficientPair h (c • k) = c * coefficientPair h k := by
  unfold coefficientPair
  simp only [Finsupp.smul_apply,smul_eq_mul,Finsupp.mul_sum,mul_left_comm]

theorem coefficientPair_single_sums {I : Type uI} {J : Type uJ} {G : Type uG} (s : Finset I) (t : Finset J)
    (f : I → G) (g : J → G) (a : I → ℝ) (b : J → ℝ) :
    coefficientPair (∑ i ∈ s, Finsupp.single (f i) (a i)) (∑ j ∈ t, Finsupp.single (g j) (b j)) =
      ∑ i ∈ s, ∑ j ∈ t, if f i = g j then a i * b j else 0 := by
  classical
  rw [coefficientPair_sum_left]
  apply Finset.sum_congr rfl
  intro i _
  rw [coefficientPair_sum_right]
  simp only [coefficientPair_single_left,Finsupp.single_apply]
  apply Finset.sum_congr rfl
  intro j _
  by_cases h : f i = g j
  · rw [if_pos h.symm,if_pos h]
  · rw [if_neg (Ne.symm h),if_neg h,mul_zero]

theorem zz0y {I : Type uI} {J : Type uJ} {G : Type uG} (s : Finset I) (t : Finset J)
    (f : I → G) (g : J → G) :
    coefficientPair (∑ i ∈ s, Finsupp.single (f i) 1) (∑ j ∈ t, Finsupp.single (g j) 1) =
      ((s ×ˢ t).filter (fun p : I × J => f p.1 = g p.2)).card := by
  classical
  rw [coefficientPair_single_sums]
  simp only [mul_one,Finset.card_filter,Finset.sum_product]
  push_cast
  rfl

end FreeGroupFactorMain

end

end OAI
end M_RankTwoCounting

-- ===== module OAI.Analysis.FreeGroupFactor.RankTwoCoefficients =====
section M_RankTwoCoefficients
namespace OAI

noncomputable section

universe uG uH uK uι

open Set Metric Filter
open scoped NNReal Topology BigOperators ContDiff

open scoped Classical

namespace FreeGroupFactorMain

namespace RankTwo

def tupleSphere (m l : ℕ) : Finset (Fin l → Fin m) :=
  Finset.univ.filter (fun x => List.ofFn x ∈ Radial.sphere l)

theorem tupleSphere_image (m l : ℕ) :
    (tupleSphere m l).image List.ofFn = Radial.sphere l := by
  classical
  ext w
  constructor
  · intro hw
    obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp hw
    exact (Finset.mem_filter.mp hx).2
  · intro hw
    have hl := Radial.sphere_mem_length l hw
    subst l
    refine Finset.mem_image.mpr ⟨w.get,?_,List.ofFn_get w⟩
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,by simpa only [List.ofFn_get] using hw⟩

theorem shell_eq_tuple (m l : ℕ) (b : Bool) :
    Radial.shell (ι := Fin m) b l =
      ∑ x ∈ tupleSphere m l, Finsupp.single (patternWord (alternating b l) x) (1 : ℝ) := by
  classical
  unfold Radial.shell
  rw [← tupleSphere_image,Finset.sum_image (fun _ _ _ _ he => List.ofFn_injective he)]
  simp only [vertex_ofFn]

theorem pair_push_pattern_le {m l k B r : ℕ} (hB : m*(l+k) < B) (hb : 2 ≤ B)
    (b : Fin l → Bool) (c : Fin k → Bool)
    (eP : Fin r ≃ {i // pairColors b c i = true})
    (eN : Fin r ≃ {i // pairColors b c i = false})
    (hc : ∑ i, boolSign (b i) = ∑ j, boolSign (c j))
    (s : Finset (Fin l → Fin m)) (t : Finset (Fin k → Fin m)) :
    coefficientPair
        (pushCoefficients (prefixHom B m) (∑ x ∈ s, Finsupp.single (patternWord b x) 1))
        (pushCoefficients (prefixHom B m) (∑ y ∈ t, Finsupp.single (patternWord c y) 1)) ≤
      (m : ℝ)^r * r^r := by
  classical
  simp only [map_sum,zz0r]
  rw [zz0y]
  have hh := card_patternCollisions_le hB hb b c eP eN hc
    ((s ×ˢ t).filter (fun p => prefixHom B m (patternWord b p.1) = prefixHom B m (patternWord c p.2)))
    (fun p hp => (Finset.mem_filter.mp hp).2)
  convert (Nat.cast_le (α := ℝ)).mpr hh using 1
  all_goals push_cast
  all_goals (first | rfl | congr 4)

theorem pair_push_pattern_le_free_add {m l k B r : ℕ} (hB : m*(l+k) < B) (hb : 2 ≤ B)
    (b : Fin l → Bool) (c : Fin k → Bool)
    (eP : Fin r ≃ {i // pairColors b c i = true})
    (eN : Fin r ≃ {i // pairColors b c i = false})
    (hc : ∑ i, boolSign (b i) = ∑ j, boolSign (c j))
    (s : Finset (Fin l → Fin m)) (t : Finset (Fin k → Fin m)) :
    coefficientPair
        (pushCoefficients (prefixHom B m) (∑ x ∈ s, Finsupp.single (patternWord b x) 1))
        (pushCoefficients (prefixHom B m) (∑ y ∈ t, Finsupp.single (patternWord c y) 1)) ≤
      coefficientPair (∑ x ∈ s, Finsupp.single (patternWord b x) 1)
        (∑ y ∈ t, Finsupp.single (patternWord c y) 1) + (r^2*r^r : ℝ)*m^(r-1) := by
  classical
  simp only [map_sum,zz0r]
  rw [zz0y,zz0y]
  convert (Nat.cast_le (α := ℝ)).mpr (card_patternCollisions_le_free_add hB hb b c eP eN hc (s ×ˢ t)) using 1
  all_goals push_cast
  all_goals (first | rfl | congr 4)

theorem right_pairColors_card (k : ℕ) (d : Bool) :
    Fintype.card {i // pairColors (alternating false (2*k+1)) (alternating false (2*k+1)) i = d} =
      2*k+1 := by
  cases d
  · rw [card_pairColors_neg]
    simp only [zz0b,zz0j,positiveCount_odd,Bool.false_eq_true,
      ↓reduceIte,zero_add]
    omega
  · rw [card_pairColors_pos]
    simp only [zz0b,zz0j,positiveCount_odd,Bool.false_eq_true,
      ↓reduceIte,zero_add]
    omega

theorem zz07 (b : Bool) (k : ℕ) : positiveCount b (2*k+2) = k+1 := by
  rw [positiveCount_two,positiveCount_even]
  omega

theorem left_pairColors_card (k l : ℕ) (d : Bool) :
    Fintype.card {i // pairColors (alternating true (2*k+2)) (alternating true (2*l+2)) i = d} =
      k+l+2 := by
  cases d
  · rw [card_pairColors_neg]
    simp only [zz0b,zz0j,zz07]
    omega
  · rw [card_pairColors_pos]
    simp only [zz0b,zz0j,zz07]
    omega

theorem pair_shell_right_le {m k B : ℕ} (hB : m*((2*k+1)+(2*k+1)) < B) (hb : 2 ≤ B) :
    coefficientPair (pushCoefficients (prefixHom B m) (Radial.shell false (2*k+1)))
      (pushCoefficients (prefixHom B m) (Radial.shell false (2*k+1))) ≤
      (m : ℝ)^(2*k+1) * (2*k+1 : ℝ)^(2*k+1) := by
  let eP : Fin (2*k+1) ≃ {i // pairColors (alternating false (2*k+1)) (alternating false (2*k+1)) i = true} :=
    (Fintype.equivFinOfCardEq (right_pairColors_card k true)).symm
  let eN : Fin (2*k+1) ≃ {i // pairColors (alternating false (2*k+1)) (alternating false (2*k+1)) i = false} :=
    (Fintype.equivFinOfCardEq (right_pairColors_card k false)).symm
  rw [shell_eq_tuple m _ false]
  convert pair_push_pattern_le hB hb _ _ eP eN rfl (tupleSphere m _) (tupleSphere m _) using 1
  all_goals push_cast
  all_goals rfl

theorem pair_shell_left_le_free_add {m k l B : ℕ} (hB : m*((2*k+2)+(2*l+2)) < B) (hb : 2 ≤ B) :
    coefficientPair (pushCoefficients (prefixHom B m) (Radial.shell true (2*k+2)))
      (pushCoefficients (prefixHom B m) (Radial.shell true (2*l+2))) ≤
      coefficientPair (Radial.shell (ι := Fin m) true (2*k+2)) (Radial.shell true (2*l+2)) +
        ((k+l+2 : ℝ)^2*(k+l+2 : ℝ)^(k+l+2))*(m : ℝ)^(k+l+1) := by
  let eP : Fin (k+l+2) ≃ {i // pairColors (alternating true (2*k+2)) (alternating true (2*l+2)) i = true} :=
    (Fintype.equivFinOfCardEq (left_pairColors_card k l true)).symm
  let eN : Fin (k+l+2) ≃ {i // pairColors (alternating true (2*k+2)) (alternating true (2*l+2)) i = false} :=
    (Fintype.equivFinOfCardEq (left_pairColors_card k l false)).symm
  have hc : ∑ i, boolSign (alternating true (2*k+2) i) = ∑ i, boolSign (alternating true (2*l+2) i) := by
    rw [alternating_charge,alternating_charge,zz07,zz07]
    push_cast
    ring
  rw [shell_eq_tuple m _ true,shell_eq_tuple m _ true]
  convert pair_push_pattern_le_free_add hB hb _ _ eP eN hc (tupleSphere m _) (tupleSphere m _) using 1
  all_goals push_cast
  all_goals rfl

end RankTwo

theorem coefficientPair_nonneg {G : Type uG} (h k : G →₀ ℝ)
    (hh : ∀ g, 0 ≤ h g) (hk : ∀ g, 0 ≤ k g) : 0 ≤ coefficientPair h k := by
  exact Finset.sum_nonneg (fun g _ => mul_nonneg (hh g) (hk g))

theorem coefficientPair_eq_zero_of_disjoint {G : Type uG} (h k : G →₀ ℝ)
    (hd : Disjoint h.support k.support) : coefficientPair h k = 0 := by
  classical
  apply Finset.sum_eq_zero
  intro g hg
  have hk : k g = 0 := by
    by_contra hn
    exact Finset.disjoint_left.mp hd hg (Finsupp.mem_support_iff.mpr hn)
  simp [hk]

theorem pushCoefficients_nonneg {G : Type uG} {H : Type uH} [Group G] [Group H]
    (f : G →* H) (h : G →₀ ℝ) (hh : ∀ g, 0 ≤ h g) (a : H) :
    0 ≤ pushCoefficients f h a := by
  classical
  change 0 ≤ Finsupp.mapDomain f h a
  rw [Finsupp.mapDomain,Finsupp.sum_apply]
  apply Finset.sum_nonneg
  intro g _
  change 0 ≤ Finsupp.single (f g) (h g) a
  rw [Finsupp.single_apply]
  split_ifs
  · exact hh g
  · rfl

namespace RankTwo

def shellWeight (m k : ℕ) : ℝ := 1 / ((m : ℝ)*((m : ℝ)-1)^k)

theorem shellWeight_nonneg {m : ℕ} (hm : 2 ≤ m) (k : ℕ) : 0 ≤ shellWeight m k := by
  have hm' : (2 : ℝ) ≤ m := by exact_mod_cast hm
  have hq : 0 ≤ (m : ℝ)-1 := by linarith
  unfold shellWeight
  positivity

theorem shellWeight_product_bound {m : ℕ} (hm : 2 ≤ m) (k l : ℕ) :
    shellWeight m k * shellWeight m l * (m : ℝ)^(k+l+1) ≤ 2^(k+l)/(m : ℝ) := by
  have hm' : (2 : ℝ) ≤ m := by exact_mod_cast hm
  have hp : (0 : ℝ) < m := by linarith
  have hq : (0 : ℝ) < (m : ℝ)-1 := by linarith
  have he : shellWeight m k * shellWeight m l * (m : ℝ)^(k+l+1) =
      ((m : ℝ)/((m : ℝ)-1))^(k+l)/(m : ℝ) := by
    simp only [shellWeight,pow_succ,pow_add,div_pow]
    field_simp
  rw [he]
  apply div_le_div_of_nonneg_right _ hp.le
  apply pow_le_pow_left₀ (by positivity)
  apply (div_le_iff₀ hq).mpr
  linarith

def rightConstant (k : ℕ) : ℝ := 2^(2*k)*(2*k+1 : ℝ)^(2*k+1)
def leftConstant (k l : ℕ) : ℝ := 2^(k+l)*(k+l+2 : ℝ)^2*(k+l+2 : ℝ)^(k+l+2)

theorem pair_rightShell_le {m k B : ℕ} (hm : 2 ≤ m)
    (hB : m*((2*k+1)+(2*k+1)) < B) (hb : 2 ≤ B) :
    coefficientSqNorm (pushCoefficients (prefixHom B m) (Radial.rightShell m k)) ≤
      rightConstant k / m := by
  rw [Radial.rightShell,map_smul,zz00,← zz1c]
  change (shellWeight m k)^2 * _ ≤ _
  calc
    _ ≤ (shellWeight m k)^2 * ((m : ℝ)^(2*k+1)*(2*k+1 : ℝ)^(2*k+1)) :=
      mul_le_mul_of_nonneg_left (pair_shell_right_le hB hb) (sq_nonneg _)
    _ = (2*k+1 : ℝ)^(2*k+1) *
        (shellWeight m k * shellWeight m k * (m : ℝ)^(k+k+1)) := by
      rw [show k+k=2*k by omega]; ring
    _ ≤ (2*k+1 : ℝ)^(2*k+1) * (2^(k+k)/(m : ℝ)) :=
      mul_le_mul_of_nonneg_left (shellWeight_product_bound hm k k) (by positivity)
    _ = _ := by rw [show k+k=2*k by omega]; unfold rightConstant; ring

theorem pair_leftShell_le_free_add {m k l B : ℕ} (hm : 2 ≤ m)
    (hB : m*((2*k+2)+(2*l+2)) < B) (hb : 2 ≤ B) :
    coefficientPair (pushCoefficients (prefixHom B m) (Radial.leftShell m k))
      (pushCoefficients (prefixHom B m) (Radial.leftShell m l)) ≤
      coefficientPair (Radial.leftShell m k) (Radial.leftShell m l) + leftConstant k l / m := by
  simp only [Radial.leftShell,map_smul,coefficientPair_smul_left,zz17]
  change shellWeight m l * (shellWeight m k * _) ≤
    shellWeight m l * (shellWeight m k * _) + _
  have hh := mul_le_mul_of_nonneg_left (pair_shell_left_le_free_add hB hb)
    (mul_nonneg (shellWeight_nonneg hm k) (shellWeight_nonneg hm l))
  have he := mul_le_mul_of_nonneg_left (shellWeight_product_bound hm k l)
    (show 0 ≤ (k+l+2 : ℝ)^2*(k+l+2 : ℝ)^(k+l+2) by positivity)
  calc
    _ = (shellWeight m k * shellWeight m l) * _ := by ring
    _ ≤ (shellWeight m k * shellWeight m l) *
        (coefficientPair (Radial.shell true (2*k+2)) (Radial.shell true (2*l+2)) +
          ((k+l+2 : ℝ)^2*(k+l+2 : ℝ)^(k+l+2))*(m : ℝ)^(k+l+1)) := hh
    _ = shellWeight m l * (shellWeight m k *
        coefficientPair (Radial.shell true (2*k+2)) (Radial.shell true (2*l+2))) +
        ((k+l+2 : ℝ)^2*(k+l+2 : ℝ)^(k+l+2)) *
          (shellWeight m k * shellWeight m l * (m : ℝ)^(k+l+1)) := by ring
    _ ≤ shellWeight m l * (shellWeight m k *
        coefficientPair (Radial.shell true (2*k+2)) (Radial.shell true (2*l+2))) +
        ((k+l+2 : ℝ)^2*(k+l+2 : ℝ)^(k+l+2)) * (2^(k+l)/(m : ℝ)) := add_le_add le_rfl he
    _ = _ := by unfold leftConstant; ring

theorem pair_leftShell_free_le {m : ℕ} (hm : 2 ≤ m) (k l : ℕ) :
    coefficientPair (Radial.leftShell m k) (Radial.leftShell m l) ≤ if k=l then 1 else 0 := by
  classical
  by_cases h : k=l
  · subst l
    rw [if_pos rfl,zz1c,Radial.sqNorm_leftShell m k hm]
    have hp : (0 : ℝ) < m := by exact_mod_cast (by omega : 0 < m)
    apply (div_le_iff₀ hp).mpr
    linarith
  · rw [if_neg h,coefficientPair_eq_zero_of_disjoint _ _ (Radial.leftShell_disjoint m h)]

theorem leftShell_nonneg {m : ℕ} (hm : 2 ≤ m) (k : ℕ) (g : FreeGroup (Fin m)) :
    0 ≤ Radial.leftShell m k g := by
  change 0 ≤ shellWeight m k * Radial.shell true (2*k+2) g
  apply mul_nonneg (shellWeight_nonneg hm k)
  rw [Radial.shell_apply]
  split_ifs <;> norm_num

theorem pair_leftShell_push_nonneg {m B : ℕ} (hm : 2 ≤ m) (k l : ℕ) :
    0 ≤ coefficientPair (pushCoefficients (prefixHom B m) (Radial.leftShell m k))
      (pushCoefficients (prefixHom B m) (Radial.leftShell m l)) := by
  apply coefficientPair_nonneg
  · exact pushCoefficients_nonneg _ _ (leftShell_nonneg hm k)
  · exact pushCoefficients_nonneg _ _ (leftShell_nonneg hm l)

def partialConstant (N : ℕ) : ℝ := (N : ℝ)*∑ k ∈ Finset.range N, rightConstant k
def inverseConstant (N : ℕ) : ℝ :=
  (1/(N+1 : ℝ))^2*(N+1 : ℝ)*∑ k ∈ Finset.range (N+1), partialConstant (k+1)
def residualConstant (N : ℕ) : ℝ :=
  (1/(N+1 : ℝ))^2*∑ k ∈ Finset.range (N+1), ∑ l ∈ Finset.range (N+1), leftConstant k l

theorem neg_one_pow_sq (k : ℕ) : ((-1 : ℝ)^k)^2 = 1 := by
  rw [← pow_mul,Nat.mul_comm,pow_mul]
  norm_num

theorem sqNorm_push_partial_le {m N B : ℕ} (hm : 2 ≤ m)
    (hB : m*(4*N+4) < B) (hb : 2 ≤ B) (j : ℕ) (hj : j ≤ N+1) :
    coefficientSqNorm (pushCoefficients (prefixHom B m) (Radial.partialInverse m j)) ≤
      partialConstant j / m := by
  rw [Radial.partialInverse,map_sum]
  calc
    _ ≤ ((Finset.range j).card : ℝ)*∑ k ∈ Finset.range j,
        coefficientSqNorm (pushCoefficients (prefixHom B m) ((-1 : ℝ)^k • Radial.rightShell m k)) :=
      zz0a _ _
    _ ≤ (j : ℝ)*∑ k ∈ Finset.range j, rightConstant k / m := by
      rw [Finset.card_range]
      apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
      apply Finset.sum_le_sum
      intro k hk
      rw [map_smul,zz00,neg_one_pow_sq,one_mul]
      apply pair_rightShell_le hm _ hb
      have hkN : k ≤ N := by have := Finset.mem_range.mp hk; omega
      exact lt_of_le_of_lt (Nat.mul_le_mul_left m (by omega)) hB
    _ = _ := by rw [← Finset.sum_div]; unfold partialConstant; ring

theorem sqNorm_push_inverse_le {m N B : ℕ} (hm : 2 ≤ m)
    (hB : m*(4*N+4) < B) (hb : 2 ≤ B) :
    coefficientSqNorm (pushCoefficients (prefixHom B m) (Radial.averagedInverse m N)) ≤
      inverseConstant N / m := by
  rw [Radial.averagedInverse,map_smul,zz00,map_sum]
  calc
    _ ≤ (1/(N+1 : ℝ))^2 * (((Finset.range (N+1)).card : ℝ)*∑ k ∈ Finset.range (N+1),
        coefficientSqNorm (pushCoefficients (prefixHom B m) (Radial.partialInverse m (k+1)))) :=
      mul_le_mul_of_nonneg_left (zz0a _ _) (sq_nonneg _)
    _ ≤ (1/(N+1 : ℝ))^2 * ((N+1 : ℝ)*∑ k ∈ Finset.range (N+1), partialConstant (k+1)/m) := by
      simp only [Finset.card_range,Nat.cast_add,Nat.cast_one]
      apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      exact Finset.sum_le_sum (fun k hk => sqNorm_push_partial_le hm hB hb (k+1)
        (by have := Finset.mem_range.mp hk; omega))
    _ = _ := by rw [← Finset.sum_div]; unfold inverseConstant; ring

theorem signed_left_pair_le {m B k l : ℕ} (hm : 2 ≤ m)
    (hB : m*((2*k+2)+(2*l+2)) < B) (hb : 2 ≤ B) :
    (-1 : ℝ)^k * ((-1 : ℝ)^l *
      coefficientPair (pushCoefficients (prefixHom B m) (Radial.leftShell m k))
        (pushCoefficients (prefixHom B m) (Radial.leftShell m l))) ≤
      (if k=l then (1 : ℝ) else 0) + leftConstant k l/m := by
  have hsign : (-1 : ℝ)^k*(-1 : ℝ)^l ≤ 1 := by
    rw [← pow_add]
    rcases neg_one_pow_eq_or ℝ (k+l) with h | h <;> simp [h]
  have hp := pair_leftShell_push_nonneg (B := B) hm k l
  have hsign' := mul_le_mul_of_nonneg_right hsign hp
  rw [mul_assoc,one_mul] at hsign'
  exact hsign'.trans ((pair_leftShell_le_free_add hm hB hb).trans
    (add_le_add (pair_leftShell_free_le hm k l) le_rfl))

theorem sqNorm_signed_left_sum_le {m N B : ℕ} (hm : 2 ≤ m)
    (hB : m*(4*N+4) < B) (hb : 2 ≤ B) :
    coefficientSqNorm (∑ k ∈ Finset.range (N+1), (-1 : ℝ)^k •
      pushCoefficients (prefixHom B m) (Radial.leftShell m k)) ≤
      (N+1 : ℝ) + (∑ k ∈ Finset.range (N+1), ∑ l ∈ Finset.range (N+1), leftConstant k l)/m := by
  classical
  rw [← zz1c,coefficientPair_sum_left]
  simp_rw [coefficientPair_sum_right,coefficientPair_smul_left,zz17]
  calc
    _ ≤ ∑ k ∈ Finset.range (N+1), ∑ l ∈ Finset.range (N+1),
        ((if k=l then (1 : ℝ) else 0) + leftConstant k l / m) := by
      apply Finset.sum_le_sum
      intro k hk
      apply Finset.sum_le_sum
      intro l hl
      apply signed_left_pair_le hm (B := B) (k := k) (l := l) _ hb
      have hkN : k ≤ N := by have := Finset.mem_range.mp hk; omega
      have hlN : l ≤ N := by have := Finset.mem_range.mp hl; omega
      exact lt_of_le_of_lt (Nat.mul_le_mul_left m (by omega)) hB
    _ = _ := by
      simp only [Finset.sum_add_distrib,← Finset.sum_div]
      have hdiag : (∑ k ∈ Finset.range (N+1), ∑ l ∈ Finset.range (N+1),
          if k=l then (1 : ℝ) else 0) = N+1 := by
        calc
          _ = ∑ _k ∈ Finset.range (N+1), (1 : ℝ) := by
            apply Finset.sum_congr rfl
            intro k hk
            simp [hk]
          _ = _ := by simp
      rw [hdiag]

theorem sqNorm_push_residual_le {m N B : ℕ} (hm : 2 ≤ m)
    (hB : m*(4*N+4) < B) (hb : 2 ≤ B) :
    coefficientSqNorm (pushCoefficients (prefixHom B m)
      (Radial.sumShift (Radial.averagedInverse m N) - Finsupp.single 1 1)) ≤
      1/(N+1 : ℝ)+residualConstant N/m := by
  rw [Radial.sumShift_averagedInverse m N hm,map_smul,zz00,map_sum]
  simp_rw [map_smul]
  calc
    _ ≤ (1/(N+1 : ℝ))^2 * ((N+1 : ℝ) +
        (∑ k ∈ Finset.range (N+1), ∑ l ∈ Finset.range (N+1), leftConstant k l)/m) :=
      mul_le_mul_of_nonneg_left (sqNorm_signed_left_sum_le hm hB hb) (sq_nonneg _)
    _ = _ := by
      unfold residualConstant
      have hN : (N+1 : ℝ) ≠ 0 := by positivity
      field_simp

theorem exists_small_pushed_inverse (ε : ℝ) (hε : 0 < ε) :
    ∃ m B : ℕ, 2 ≤ m ∧ 2 ≤ B ∧ ∃ h : FreeGroup (Fin m) →₀ ℝ,
      coefficientSqNorm (pushCoefficients (prefixHom B m) h) < ε ∧
      coefficientSqNorm (pushCoefficients (prefixHom B m)
        (Radial.sumShift h-Finsupp.single 1 1)) < ε := by
  obtain ⟨N,hN⟩ := exists_nat_one_div_lt (by positivity : 0 < ε/2)
  obtain ⟨m,hm⟩ := exists_nat_gt (max (2 : ℝ) (max (2*inverseConstant N/ε) (2*residualConstant N/ε)))
  have hm2 : 2 ≤ m := by exact_mod_cast ((le_max_left _ _).trans_lt hm).le
  have hmp : (0 : ℝ) < m := by exact_mod_cast (by omega : 0 < m)
  have hmI : inverseConstant N/m < ε/2 := by
    apply (div_lt_iff₀ hmp).mpr
    have hh := (le_max_left (2*inverseConstant N/ε) _).trans_lt ((le_max_right _ _).trans_lt hm)
    have hh' := (div_lt_iff₀ hε).mp hh
    nlinarith
  have hmR : residualConstant N/m < ε/2 := by
    apply (div_lt_iff₀ hmp).mpr
    have hh := (le_max_right _ (2*residualConstant N/ε)).trans_lt ((le_max_right _ _).trans_lt hm)
    have hh' := (div_lt_iff₀ hε).mp hh
    nlinarith
  let B := m*(4*N+4)+2
  have hB : m*(4*N+4)<B := by dsimp [B]; omega
  have hb : 2 ≤ B := by dsimp [B]; omega
  refine ⟨m,B,hm2,hb,Radial.averagedInverse m N,?_,?_⟩
  · exact (sqNorm_push_inverse_le hm2 hB hb).trans_lt (hmI.trans (by linarith))
  · exact (sqNorm_push_residual_le hm2 hB hb).trans_lt (by linarith)

def twoGenerator (b : Bool) : FreeGroup (Fin 2) := FreeGroup.of (if b then 0 else 1)

def realizeSummand (b : Bool) : Multiplicative ℤ →* FreeGroup (Fin 2) where
  toFun z := twoGenerator b ^ Multiplicative.toAdd z
  map_one' := zpow_zero _
  map_mul' z w := zpow_add _ (Multiplicative.toAdd z) (Multiplicative.toAdd w)

def realize : SyllableGroup →* FreeGroup (Fin 2) := Monoid.CoprodI.lift realizeSummand

@[simp] theorem realize_syllable (b : Bool) (z : ℤ) : realize (syllable b z) = twoGenerator b ^ z := by
  simp [realize,syllable,realizeSummand]

def syllabify : FreeGroup (Fin 2) →* SyllableGroup :=
  FreeGroup.lift (fun i => if i = 0 then syllable true 1 else syllable false 1)

@[simp] theorem syllabify_generator (b : Bool) : syllabify (twoGenerator b) = syllable b 1 := by
  cases b <;> simp [syllabify,twoGenerator]

@[simp] theorem syllable_zpow (b : Bool) (z : ℤ) : (syllable b 1)^z = syllable b z := by
  unfold syllable
  rw [← map_zpow]
  congr 1
  change Multiplicative.ofAdd (z • (1 : ℤ)) = Multiplicative.ofAdd z
  simp

theorem syllabify_realize : syllabify.comp realize = MonoidHom.id _ := by
  apply Monoid.CoprodI.ext_hom
  intro b
  apply DFunLike.ext
  intro z
  change syllabify (realize (syllable b (Multiplicative.toAdd z))) = syllable b (Multiplicative.toAdd z)
  rw [realize_syllable,map_zpow,syllabify_generator,syllable_zpow]

theorem realize_injective : Function.Injective realize := by
  intro x y he
  have hh := congrArg syllabify he
  simpa only [← MonoidHom.comp_apply,syllabify_realize,MonoidHom.id_apply] using hh

end RankTwo

theorem pushCoefficients_comp {G : Type uG} {H : Type uH} {K : Type uK} [Group G] [Group H] [Group K]
    (f : G →* H) (g : H →* K) (h : G →₀ ℝ) :
    pushCoefficients (g.comp f) h = pushCoefficients g (pushCoefficients f h) := by
  induction h using Finsupp.induction_linear with
  | zero => simp
  | add h k ih ik => simp only [map_add,ih,ik]
  | single a c => simp

theorem coefficientSqNorm_shift {G : Type uG} [Group G] (g : G) (h : Coeff G) :
    coefficientSqNorm (coefficientShift g h) = coefficientSqNorm h := by
  rw [coefficientShift,Finsupp.domCongr_apply,Finsupp.equivMapDomain_eq_mapDomain]
  exact Finsupp.sum_mapDomain_index_inj (Equiv.mulLeft g).injective

theorem freeCocycle_zpow_of_zero {ι : Type uι} (h : ι → Coeff (FreeGroup ι))
    (g : FreeGroup ι) (hg : freeCocycle h g = 0) (k : ℤ) : freeCocycle h (g^k) = 0 := by
  cases k with
  | ofNat k => simpa using zz0s h g hg k
  | negSucc k => simp only [zpow_negSucc,freeCocycle_inv,zz0s h g hg,map_zero,neg_zero]

namespace RankTwo

def concretePrefix (B j : ℕ) : FreeGroup (Fin 2) := realize (segment (runExponent B) 0 j)
def concreteWord (B m : ℕ) : FreeGroup (Fin 2) := concretePrefix B (m+1) * twoGenerator true

def concretePrefixHom (B m : ℕ) : FreeGroup (Fin m) →* FreeGroup (Fin 2) :=
  realize.comp (prefixHom B m)

@[simp] theorem concretePrefixHom_of (B m : ℕ) (i : Fin m) :
    concretePrefixHom B m (FreeGroup.of i) = concretePrefix B (i.val+2) := by
  simp [concretePrefixHom,prefixHom,concretePrefix]

@[simp] theorem concretePrefix_zero (B : ℕ) : concretePrefix B 0 = 1 := by simp [concretePrefix]
@[simp] theorem concretePrefix_succ (B j : ℕ) :
    concretePrefix B (j+1) = concretePrefix B j *
      (twoGenerator true * (twoGenerator false)^(runExponent B j)) := by
  simp only [concretePrefix,segment_succ,Nat.zero_add,map_mul,piece,realize_syllable,zpow_one]

theorem cocycle_twoGenerator_true (h : Coeff (FreeGroup (Fin 2))) :
    freeCocycle (firstCoefficients h) (twoGenerator true) = h := by
  simp [twoGenerator,firstCoefficients]

theorem cocycle_twoGenerator_false (h : Coeff (FreeGroup (Fin 2))) :
    freeCocycle (firstCoefficients h) (twoGenerator false) = 0 := by
  simp [twoGenerator,firstCoefficients]

theorem cocycle_concretePrefix (B m : ℕ) (h : Coeff (FreeGroup (Fin 2))) :
    freeCocycle (firstCoefficients h) (concretePrefix B m) =
      ∑ j ∈ Finset.range m, coefficientShift (concretePrefix B j) h := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [concretePrefix_succ,zz05,zz05,
      cocycle_twoGenerator_true,freeCocycle_zpow_of_zero _ _ (cocycle_twoGenerator_false h)]
    simp only [map_zero,add_zero,ih,Finset.sum_range_succ]

theorem cocycle_concreteWord (B m : ℕ) (h : Coeff (FreeGroup (Fin 2))) :
    freeCocycle (firstCoefficients h) (concreteWord B m) =
      h + coefficientShift (concretePrefix B 1) h +
        ∑ i : Fin m, coefficientShift (concretePrefix B (i.val+2)) h := by
  rw [concreteWord,zz05,cocycle_concretePrefix,cocycle_twoGenerator_true,
    ← Finset.sum_range_succ]
  rw [Finset.sum_range_succ',Finset.sum_range_succ']
  simp only [concretePrefix_zero,zz1b,Nat.zero_add]
  rw [Fin.sum_univ_eq_sum_range (fun k : ℕ => coefficientShift (concretePrefix B (k+2)) h)]
  simpa only [Nat.add_assoc,Nat.one_add] using (by abel :
    (∑ j ∈ Finset.range m, coefficientShift (concretePrefix B (j+1+1)) h) +
        coefficientShift (concretePrefix B 1) h + h =
      h + coefficientShift (concretePrefix B 1) h +
        (∑ j ∈ Finset.range m, coefficientShift (concretePrefix B (j+2)) h))

theorem push_sumShift (B m : ℕ) (h : FreeGroup (Fin m) →₀ ℝ) :
    pushCoefficients (concretePrefixHom B m) (Radial.sumShift h) =
      ∑ i : Fin m, coefficientShift (concretePrefix B (i.val+2))
        (pushCoefficients (concretePrefixHom B m) h) := by
  rw [Radial.sumShift_apply,map_sum]
  simp only [pushCoefficients_shift,concretePrefixHom_of]

theorem rank_two_cocycle_identity (B m : ℕ) (h : FreeGroup (Fin m) →₀ ℝ) :
    freeCocycle (firstCoefficients (pushCoefficients (concretePrefixHom B m) h)) (concreteWord B m) =
      pushCoefficients (concretePrefixHom B m) h +
        coefficientShift (concretePrefix B 1) (pushCoefficients (concretePrefixHom B m) h) +
        pushCoefficients (concretePrefixHom B m) (Radial.sumShift h) := by
  rw [cocycle_concreteWord,push_sumShift]

theorem sqNorm_concrete_push (B m : ℕ) (h : FreeGroup (Fin m) →₀ ℝ) :
    coefficientSqNorm (pushCoefficients (concretePrefixHom B m) h) =
      coefficientSqNorm (pushCoefficients (prefixHom B m) h) := by
  rw [concretePrefixHom,pushCoefficients_comp,zz0p realize realize_injective]

end RankTwo

theorem smallCocycleTwo (η : ℝ) (hη : 0 < η) :
    ∃ (w : FreeGroup (Fin 2)) (h : Coeff (FreeGroup (Fin 2))),
      coefficientNorm h < η ∧
        coefficientNorm (freeCocycle (firstCoefficients h) w-Finsupp.single 1 1) < η := by
  obtain ⟨m,B,_hm,_hB,h,hh,hr⟩ := RankTwo.exists_small_pushed_inverse (η^2/16) (by positivity)
  let f := RankTwo.concretePrefixHom B m
  let h₂ := pushCoefficients f h
  have hsmall : coefficientSqNorm h₂ < η^2/16 := by
    simpa only [h₂,f,RankTwo.sqNorm_concrete_push] using hh
  have hrsmall : coefficientSqNorm (pushCoefficients f (Radial.sumShift h-Finsupp.single 1 1)) < η^2/16 := by
    simpa only [f,RankTwo.sqNorm_concrete_push] using hr
  refine ⟨RankTwo.concreteWord B m,h₂,?_,?_⟩
  · apply (Real.sqrt_lt' hη).mpr
    exact hsmall.trans (by nlinarith [sq_pos_of_pos hη])
  · apply (Real.sqrt_lt' hη).mpr
    change coefficientSqNorm (freeCocycle (firstCoefficients h₂) (RankTwo.concreteWord B m)-_) < η^2
    have hid : freeCocycle (firstCoefficients h₂) (RankTwo.concreteWord B m)-Finsupp.single 1 1 =
        (h₂+coefficientShift (RankTwo.concretePrefix B 1) h₂) +
          pushCoefficients f (Radial.sumShift h-Finsupp.single 1 1) := by
      dsimp only [h₂,f]
      rw [RankTwo.rank_two_cocycle_identity,map_sub]
      simp only [zz0r,map_one]
      abel
    rw [hid]
    have hshift := coefficientSqNorm_shift (RankTwo.concretePrefix B 1) h₂
    have hsum := zz0n h₂ (coefficientShift (RankTwo.concretePrefix B 1) h₂)
    have htot := zz0n (h₂+coefficientShift (RankTwo.concretePrefix B 1) h₂)
      (pushCoefficients f (Radial.sumShift h-Finsupp.single 1 1))
    nlinarith

end FreeGroupFactorMain

end

end OAI
end M_RankTwoCoefficients

-- ===== module OAI.Analysis.FreeGroupFactor.FiniteRank =====
section M_FiniteRank
namespace OAI

namespace FreeGroupFactorMain

noncomputable section

open Set Metric Filter
open scoped NNReal Topology BigOperators ContDiff

open scoped Classical

open UnitaryEvaluation
theorem one_step_of_coefficient_estimate (n : ℕ)
    (hc : ∀ η : ℝ, 0 < η → ∃ (w : FreeGroup (Fin n)) (h : Coeff (FreeGroup (Fin n))),
      coefficientNorm h < η ∧
        coefficientNorm (freeCocycle (firstCoefficients h) w-Finsupp.single 1 1) < η) {ε : ℝ} (hε : 0 < ε) :
    ∃ α : groupVonNeumann (FreeGroup (Option (Fin n))) ≃⋆ₐ[ℂ] groupVonNeumann (FreeGroup (Option (Fin n))),
      (∀ T, canonicalTrace (α T) = canonicalTrace T) ∧
      @Continuous _ _ (groupUltraweakTopology (FreeGroup (Option (Fin n))))
        (groupUltraweakTopology (FreeGroup (Option (Fin n)))) α ∧
      ∃ w : FreeGroup (Fin n),
        (∀ j : Fin n, ‖α (groupUnitary (FreeGroup.of (some j))) - groupUnitary (FreeGroup.of (some j))‖ < ε) ∧
        twoNorm (α (groupUnitary (FreeGroup.map Option.some w)) - groupUnitary (FreeGroup.of none)) < ε := by
  obtain ⟨l,hl0,hlS,hln,z,hze⟩ := haar_centered_laurent (G := FreeGroup (Option (Fin n)))
    (generatorUnitary (none : Option (Fin n))) (generator_haar (none : Option (Fin n))) (half_pos hε)
  rw [← laurentValue_eq_value] at hlS hln hze
  obtain ⟨w,h,hh,hw⟩ := hc ((ε/2)/(3*(2*(Real.pi+1)))) (by positivity)
  exact one_step_from_laurent n hε l hl0 hlS hln z hze w h hh hw

theorem one_step_two {ε : ℝ} (hε : 0 < ε) :
    ∃ α : groupVonNeumann (FreeGroup (Option (Fin 2))) ≃⋆ₐ[ℂ] groupVonNeumann (FreeGroup (Option (Fin 2))),
      (∀ T, canonicalTrace (α T) = canonicalTrace T) ∧
      @Continuous _ _ (groupUltraweakTopology (FreeGroup (Option (Fin 2))))
        (groupUltraweakTopology (FreeGroup (Option (Fin 2)))) α ∧
      ∃ w : FreeGroup (Fin 2),
        (∀ j : Fin 2, ‖α (groupUnitary (FreeGroup.of (some j))) - groupUnitary (FreeGroup.of (some j))‖ < ε) ∧
        twoNorm (α (groupUnitary (FreeGroup.map Option.some w)) - groupUnitary (FreeGroup.of none)) < ε :=
  one_step_of_coefficient_estimate 2 smallCocycleTwo hε

theorem one_step_ge_two (n : ℕ) (hn : 2 ≤ n) {ε : ℝ} (hε : 0 < ε) :
    ∃ α : groupVonNeumann (FreeGroup (Option (Fin n))) ≃⋆ₐ[ℂ] groupVonNeumann (FreeGroup (Option (Fin n))),
      (∀ T, canonicalTrace (α T) = canonicalTrace T) ∧
      @Continuous _ _ (groupUltraweakTopology (FreeGroup (Option (Fin n))))
        (groupUltraweakTopology (FreeGroup (Option (Fin n)))) α ∧
      ∃ w : FreeGroup (Fin n),
        (∀ j : Fin n, ‖α (groupUnitary (FreeGroup.of (some j))) - groupUnitary (FreeGroup.of (some j))‖ < ε) ∧
        twoNorm (α (groupUnitary (FreeGroup.map Option.some w)) - groupUnitary (FreeGroup.of none)) < ε := by
  by_cases h : n = 2
  · subst n
    exact one_step_two hε
  · exact one_step n (by omega) hε

namespace Generation

theorem orbit_step_ge_two (n : ℕ) (hn : 2 ≤ n)
    (Φ : Ambient n ≃⋆ₐ[ℂ] Ambient n)
    (ht : ∀ T, canonicalTrace (Φ T) = canonicalTrace T) {θ : ℝ} (hθ : 0 < θ) :
    ∃ V ∈ orbit n, dist V (mapTuple Φ (initial n)) < θ ∧
      ∃ w : FreeGroup (Fin n), ∀ j : Option (Fin n),
        twoNorm ((wordTuple V (fun j => j.elim w FreeGroup.of) j : Ambient n) -
          (mapTuple Φ generatorUnitary j : Ambient n)) < θ := by
  obtain ⟨α,hαt,_hαn,w,hgen,hword⟩ := one_step_ge_two n hn hθ
  let V : Tuple n := mapTuple (α.trans Φ) (initial n)
  have hdist : dist V (mapTuple Φ (initial n)) < θ := by
    apply (dist_pi_lt_iff hθ).mpr
    intro j
    change dist (Φ (α (groupUnitary (FreeGroup.of (some j))))) (Φ (groupUnitary (FreeGroup.of (some j)))) < θ
    have hnorm (T : Ambient n) : ‖Φ T‖ = ‖T‖ :=
      NonUnitalStarAlgHom.norm_map Φ.toStarAlgHom Φ.injective T
    rw [dist_eq_norm, ← map_sub, hnorm]
    exact hgen j
  refine ⟨V,⟨α.trans Φ,?_,rfl⟩,hdist,w,?_⟩
  · intro T
    simp only [StarAlgEquiv.trans_apply,ht,hαt]
  · intro j
    cases j with
    | none =>
      change twoNorm (word V w-Φ (groupUnitary (FreeGroup.of none))) < θ
      rw [show V = mapTuple (α.trans Φ) (initial n) from rfl,word_mapTuple,
        word_initial,StarAlgEquiv.trans_apply,← map_sub,twoNorm_iso Φ ht]
      exact hword
    | some j =>
      change twoNorm ((V j : Ambient n)-Φ (groupUnitary (FreeGroup.of (some j)))) < θ
      have hj := (dist_pi_lt_iff hθ).mp hdist j
      change dist (V j : Ambient n) (Φ (groupUnitary (FreeGroup.of (some j)))) < θ at hj
      rw [dist_eq_norm] at hj
      exact (twoNorm_le_norm _).trans_lt hj

theorem orbit_local_approximation_ge_two (n : ℕ) (hn : 2 ≤ n)
    (U : Tuple n) (hU : U ∈ orbit n) (δ : ℝ) (hδ : 0 < δ)
    (g : FreeGroup (Option (Fin n))) (ε : ℝ) (hε : 0 < ε) :
    ∃ V ∈ orbit n, dist V U < δ ∧ ∃ p : FreeGroup (Fin n) →₀ ℂ,
      dist (groupL2 (poly V p)) (lp.single 2 g (1 : ℂ)) < ε := by
  classical
  obtain ⟨Φ,ht,rfl⟩ := hU
  obtain ⟨p,hp⟩ := automorphism_poly_dense Φ ht (groupUnitary g) (half_pos hε)
  obtain ⟨K,hK,hbound⟩ := poly_twoNorm_bound (G := FreeGroup (Option (Fin n))) p
  let θ := min δ (ε/(2*(K+1)))
  have hθ : 0 < θ := lt_min hδ (div_pos hε (by positivity))
  obtain ⟨V,hV,hd,w,hw⟩ := orbit_step_ge_two n hn Φ ht hθ
  refine ⟨V,hV,hd.trans_le (min_le_left _ _),substitute (fun j => j.elim w FreeGroup.of) p,?_⟩
  have hb := hbound (wordTuple V (fun j => j.elim w FreeGroup.of)) (mapTuple Φ generatorUnitary)
    θ hθ.le (fun j => (hw j).le)
  have hθe : θ*(2*(K+1)) ≤ ε :=
    (le_div_iff₀ (by positivity : 0 < 2*(K+1))).mp (min_le_right _ _)
  have hKe : K*θ < ε/2 := by nlinarith
  rw [dist_eq_norm,← zz0h g,← map_sub]
  change twoNorm (poly V (substitute (fun j => j.elim w FreeGroup.of) p)-groupUnitary g) < ε
  rw [poly_substitute]
  have he : poly (wordTuple V (fun j => j.elim w FreeGroup.of)) p-groupUnitary g =
      (poly (wordTuple V (fun j => j.elim w FreeGroup.of)) p-poly (mapTuple Φ generatorUnitary) p)+
      (poly (mapTuple Φ generatorUnitary) p-groupUnitary g) := by abel
  rw [he]
  exact (twoNorm_add_le _ _).trans_lt (by linarith)

end Generation

open Generation

theorem generating_haar_tuple_ge_two (n : ℕ) (hn : 2 ≤ n) :
    ∃ U : Tuple n,
      (∀ g : FreeGroup (Fin n), canonicalTrace (word U g) = if g = 1 then 1 else 0) ∧
      ⊤ ≤ (Submodule.span ℂ (Set.range (fun g => groupL2 (word U g)))).topologicalClosure := by
  classical
  obtain ⟨U,hU,happrox⟩ := baire_local_approximation (orbit n) (orbit_nonempty n)
    (fun p U => groupL2 (poly U p)) (poly_groupL2_continuous n)
    (fun g : FreeGroup (Option (Fin n)) => lp.single 2 g (1 : ℂ))
    (orbit_local_approximation_ge_two n hn)
  exact ⟨U,closure_orbit_trace n U hU,total_of_poly_approx U happrox⟩

theorem rank_step_option_ge_two (n : ℕ) (hn : 2 ≤ n) :
    HasNormalTracialIso (FreeGroupRank n) (FreeGroup (Option (Fin n))) := by
  classical
  obtain ⟨U,htrace,htotal⟩ := generating_haar_tuple_ge_two n hn
  apply zz0o (word U)
  · intro g
    exact (word_inv U g).symm
  · exact htrace
  · exact htotal

theorem rank_step_ge_two (n : ℕ) (hn : 2 ≤ n) :
    HasNormalTracialIso (FreeGroupRank n) (FreeGroupRank (n+1)) :=
  (rank_step_option_ge_two n hn).trans (normalTracialIso_of_groupEquiv (optionRankEquiv n))

theorem rankTwo : HasNormalTracialIso (FreeGroupRank 2) (FreeGroupRank 3) :=
  rank_step_ge_two 2 le_rfl

end

end FreeGroupFactorMain

end OAI
end M_FiniteRank

-- ===== bridge =====
/-! Bridge from OpenAI family 287 (openai/math@3344da5, Apache-2.0) to mo-486250.
The tree-distance lemmas are adapted from OAI/Analysis/Pureness/GroupAlgebra/FreeWordTreeDistance.lean. -/

namespace OAI.Port486250

open FreeGroup

section TreeDistance

variable {X : Type} [DecidableEq X]

def wtd {X : Type} [DecidableEq X] : List X → List X → ℕ
  | [], v => v.length
  | u, [] => u.length
  | a :: u, b :: v => if a = b then wtd u v else u.length + v.length + 2

lemma reduced_invRev {u : List (X × Bool)} (hu : FreeGroup.IsReduced u) :
    FreeGroup.IsReduced (FreeGroup.invRev u) := by
  apply FreeGroup.IsReduced.of_reduce_eq
  rw [FreeGroup.reduce_invRev, hu.reduce_eq]

lemma reduced_invRev_append_of_heads_ne (a b : X × Bool)
    (u v : List (X × Bool)) (hu : FreeGroup.IsReduced (a :: u))
    (hv : FreeGroup.IsReduced (b :: v)) (hab : a ≠ b) :
    FreeGroup.IsReduced (FreeGroup.invRev (a :: u) ++ (b :: v)) := by
  apply List.IsChain.append (reduced_invRev hu) hv
  simp only [FreeGroup.invRev, List.map_cons,
    List.reverse_cons, List.getLast?_append,
    List.getLast?_singleton, Option.some_or, List.head?_cons, Option.mem_def,
    Option.some.injEq]
  intro x hx y hy
  subst x; subst y
  dsimp
  intro h
  have hb : a.2 ≠ b.2 := fun hb => hab (Prod.ext h hb)
  cases a with | mk a s => cases b with | mk b t => cases s <;> cases t <;> simp_all

theorem reduced_word_distance (u v : List (X × Bool))
    (hu : FreeGroup.IsReduced u) (hv : FreeGroup.IsReduced v) :
    (FreeGroup.reduce (FreeGroup.invRev u ++ v)).length = wtd u v := by
  induction u generalizing v with
  | nil => simp [wtd, hv.reduce_eq]
  | cons a u ih =>
    cases v with
    | nil => simp [wtd, (reduced_invRev hu).reduce_eq, FreeGroup.invRev_length]
    | cons b v =>
      by_cases hab : a = b
      · subst b
        have hm : FreeGroup.mk (FreeGroup.invRev (a :: u) ++ (a :: v)) =
            FreeGroup.mk (FreeGroup.invRev u ++ v) := by
          have hu' : FreeGroup.mk (a :: u) = FreeGroup.mk [a] * FreeGroup.mk u :=
            by rw [FreeGroup.mul_mk]; rfl
          have hv' : FreeGroup.mk (a :: v) = FreeGroup.mk [a] * FreeGroup.mk v :=
            by rw [FreeGroup.mul_mk]; rfl
          calc
            _ = (FreeGroup.mk (a :: u))⁻¹ * FreeGroup.mk (a :: v) := by
              rw [FreeGroup.inv_mk, FreeGroup.mul_mk]
            _ = (FreeGroup.mk u)⁻¹ * FreeGroup.mk v := by
              rw [hu', hv', mul_inv_rev, mul_assoc, inv_mul_cancel_left]
            _ = _ := by rw [FreeGroup.inv_mk, FreeGroup.mul_mk]
        have he' := congrArg FreeGroup.toWord hm
        simp only [FreeGroup.toWord_mk] at he'
        rw [he', wtd, if_pos rfl]
        exact ih v hu.tail hv.tail
      · rw [(reduced_invRev_append_of_heads_ne a b u v hu hv hab).reduce_eq]
        simp [wtd, hab, FreeGroup.invRev_length, List.length_append]
        omega

theorem inv_mul_length (a b : FreeGroup X) :
    (a⁻¹ * b).toWord.length = wtd a.toWord b.toWord := by
  rw [FreeGroup.toWord_mul, FreeGroup.toWord_inv]
  exact reduced_word_distance _ _ FreeGroup.isReduced_toWord FreeGroup.isReduced_toWord

lemma wtd_nil_left (v : List X) : wtd [] v = v.length := by cases v <;> rfl
lemma wtd_nil_right (u : List X) : wtd u [] = u.length := by cases u <;> rfl
lemma zz0v (a : X) (u v : List X) : wtd (a :: u) (a :: v) = wtd u v := by simp [wtd]
lemma wtd_cons_ne {a b : X} (h : a ≠ b) (u v : List X) :
    wtd (a :: u) (b :: v) = u.length + v.length + 2 := by simp [wtd, h]

lemma wtd_le (u v : List X) : wtd u v ≤ u.length + v.length := by
  induction u generalizing v with
  | nil => rw [wtd_nil_left]; simp
  | cons a u ih =>
    cases v with
    | nil => rw [wtd_nil_right]; simp
    | cons b v =>
      by_cases h : a = b
      · subst h; rw [zz0v]; have := ih v; simp only [List.length_cons]; omega
      · rw [wtd_cons_ne h]; simp only [List.length_cons]; omega

/-- The four-point condition (δ = 0) for the prefix-tree metric, with one point at the root. -/
lemma wtd_three (A B D : List X) :
    wtd A B + D.length ≤ max (A.length + wtd B D) (wtd A D + B.length) := by
  induction A generalizing B D with
  | nil =>
    rw [wtd_nil_left, wtd_nil_left]
    exact le_max_of_le_right (by omega)
  | cons a A ih =>
    cases B with
    | nil =>
      rw [wtd_nil_right, wtd_nil_left]
      exact le_max_of_le_left (by simp)
    | cons b B =>
      cases D with
      | nil =>
        have := wtd_le (a :: A) (b :: B)
        rw [wtd_nil_right]
        exact le_max_of_le_left (by simp only [List.length_nil, add_zero]; exact this)
      | cons d D =>
        have hle1 := wtd_le A B
        have hle2 := wtd_le A D
        have hle3 := wtd_le B D
        simp only [List.length_cons]
        by_cases hab : a = b
        · subst hab
          by_cases had : a = d
          · subst had
            rw [zz0v, zz0v, zz0v]
            have := ih B D
            omega
          · rw [zz0v, wtd_cons_ne had, wtd_cons_ne had]
            omega
        · by_cases had : a = d
          · subst had
            rw [wtd_cons_ne hab, zz0v, wtd_cons_ne (Ne.symm hab)]
            omega
          · by_cases hbd : b = d
            · subst hbd
              rw [wtd_cons_ne hab, zz0v, wtd_cons_ne had]
              omega
            · rw [wtd_cons_ne hab, wtd_cons_ne hbd, wtd_cons_ne had]
              omega

end TreeDistance

section Cayley

variable {X : Type} [DecidableEq X]

def gens (X : Type) [Fintype X] [DecidableEq X] : Finset (FreeGroup X) :=
  Finset.univ.image FreeGroup.of

variable [Fintype X]

lemma mem_gens {g : FreeGroup X} : g ∈ (gens X : Set (FreeGroup X)) ↔ ∃ x, FreeGroup.of x = g := by
  simp [gens]

lemma closure_gens : Subgroup.closure (gens X : Set (FreeGroup X)) = ⊤ := by
  have : (gens X : Set (FreeGroup X)) = Set.range FreeGroup.of := by
    ext g; simp [gens]
  rw [this, FreeGroup.closure_range_of]

lemma norm_step {u v : FreeGroup X} (h : (SimpleGraph.mulCayley (gens X : Set (FreeGroup X))).Adj u v)
    (a : FreeGroup X) : (a⁻¹ * v).toWord.length ≤ (a⁻¹ * u).toWord.length + 1 := by
  rw [SimpleGraph.mulCayley_adj] at h
  have key : (u⁻¹ * v).toWord.length = 1 := by
    rcases h.2 with h1 | h1
    · obtain ⟨x, hx⟩ := mem_gens.mp h1
      rw [← hx]; exact FreeGroup.norm_of x
    · obtain ⟨x, hx⟩ := mem_gens.mp h1
      have : u⁻¹ * v = (FreeGroup.of x)⁻¹ := by rw [hx]; group
      rw [this]
      change FreeGroup.norm _ = 1
      rw [FreeGroup.norm_inv_eq]; exact FreeGroup.norm_of x
  have hv : a⁻¹ * v = (a⁻¹ * u) * (u⁻¹ * v) := by group
  have := FreeGroup.norm_mul_le (a⁻¹ * u) (u⁻¹ * v)
  rw [← hv] at this
  change FreeGroup.norm _ ≤ FreeGroup.norm _ + 1
  change FreeGroup.norm _ = 1 at key
  omega

lemma norm_walk (a : FreeGroup X) {u v : FreeGroup X}
    (p : (SimpleGraph.mulCayley (gens X : Set (FreeGroup X))).Walk u v) :
    (a⁻¹ * v).toWord.length ≤ (a⁻¹ * u).toWord.length + p.length := by
  induction p with
  | nil => simp
  | cons h p ih =>
    have := norm_step h a
    simp only [SimpleGraph.Walk.length_cons]
    omega

lemma walk_word (a : FreeGroup X) (L : List (X × Bool)) :
    ∃ p : (SimpleGraph.mulCayley (gens X : Set (FreeGroup X))).Walk a (a * FreeGroup.mk L),
      p.length ≤ L.length := by
  induction L generalizing a with
  | nil =>
    have h1 : a = a * FreeGroup.mk [] := by
      rw [show (FreeGroup.mk [] : FreeGroup X) = 1 from rfl, mul_one]
    exact ⟨SimpleGraph.Walk.nil.copy rfl h1, by simp⟩
  | cons l L ih =>
    obtain ⟨x, bo⟩ := l
    set a' := a * FreeGroup.mk [(x, bo)] with ha'
    obtain ⟨p, hp⟩ := ih a'
    have hmk : a * FreeGroup.mk ((x, bo) :: L) = a' * FreeGroup.mk L := by
      rw [ha', mul_assoc, FreeGroup.mul_mk]; rfl
    have hadj : (SimpleGraph.mulCayley (gens X : Set (FreeGroup X))).Adj a a' := by
      rw [SimpleGraph.mulCayley_adj]
      have hne : FreeGroup.of x ≠ 1 := FreeGroup.of_ne_one x
      cases bo with
      | true =>
        have e : a⁻¹ * a' = FreeGroup.of x := by rw [ha']; group; rfl
        refine ⟨fun h => hne ?_, Or.inl (mem_gens.mpr ⟨x, e.symm⟩)⟩
        rw [← e, ← h, inv_mul_cancel]
      | false =>
        have e : a'⁻¹ * a = FreeGroup.of x := by
          rw [ha']
          have : FreeGroup.mk [(x, false)] = (FreeGroup.of x)⁻¹ := by
            rw [FreeGroup.of, FreeGroup.inv_mk]; rfl
          rw [this]; group
        refine ⟨fun h => hne ?_, Or.inr (mem_gens.mpr ⟨x, e.symm⟩)⟩
        rw [← e, ← h, inv_mul_cancel]
    refine ⟨(SimpleGraph.Walk.cons hadj p).copy rfl hmk.symm, ?_⟩
    simp only [SimpleGraph.Walk.length_copy, SimpleGraph.Walk.length_cons, List.length_cons]
    omega

lemma cayley_dist (a b : FreeGroup X) :
    (SimpleGraph.mulCayley (gens X : Set (FreeGroup X))).dist a b = (a⁻¹ * b).toWord.length := by
  obtain ⟨p, hp⟩ := walk_word a (a⁻¹ * b).toWord
  have hb : a * FreeGroup.mk (a⁻¹ * b).toWord = b := by
    rw [FreeGroup.mk_toWord, mul_inv_cancel_left]
  let q := p.copy rfl hb
  have hq : q.length ≤ (a⁻¹ * b).toWord.length := by
    simp only [q, SimpleGraph.Walk.length_copy]; exact hp
  have hreach : (SimpleGraph.mulCayley (gens X : Set (FreeGroup X))).Reachable a b := ⟨q⟩
  obtain ⟨r, hr⟩ := hreach.exists_walk_length_eq_dist
  apply le_antisymm
  · exact (SimpleGraph.dist_le q).trans hq
  · have := norm_walk a r
    rw [inv_mul_cancel] at this
    simp only [FreeGroup.toWord_one, List.length_nil, zero_add] at this
    omega

lemma fourPoint (a b c d : FreeGroup X) :
    let dist := (SimpleGraph.mulCayley (gens X : Set (FreeGroup X))).dist
    dist a b + dist c d ≤ max (dist a c + dist b d) (dist a d + dist b c) + 0 := by
  intro dist
  simp only [dist, cayley_dist, add_zero]
  have e1 : a⁻¹ * b = (c⁻¹ * a)⁻¹ * (c⁻¹ * b) := by group
  have e2 : a⁻¹ * d = (c⁻¹ * a)⁻¹ * (c⁻¹ * d) := by group
  have e3 : b⁻¹ * d = (c⁻¹ * b)⁻¹ * (c⁻¹ * d) := by group
  have e4 : a⁻¹ * c = (c⁻¹ * a)⁻¹ := by group
  have e5 : b⁻¹ * c = (c⁻¹ * b)⁻¹ := by group
  rw [e1, e2, e3, e4, e5, inv_mul_length (c⁻¹ * a) (c⁻¹ * b), inv_mul_length (c⁻¹ * a) (c⁻¹ * d),
    inv_mul_length (c⁻¹ * b) (c⁻¹ * d),
    FreeGroup.toWord_inv, FreeGroup.toWord_inv, FreeGroup.invRev_length, FreeGroup.invRev_length]
  exact wtd_three (c⁻¹ * a).toWord (c⁻¹ * b).toWord (c⁻¹ * d).toWord

end Cayley

theorem free_wordHyperbolic (n : ℕ) : OMA.S_mo_486250.wordHyperbolic (FreeGroup (Fin n)) :=
  ⟨gens (Fin n), closure_gens, 0, fun a b c d => fourPoint a b c d⟩

theorem free_torsionFree (n : ℕ) (g : FreeGroup (Fin n)) (k : ℕ) (hk : 0 < k) (h : g ^ k = 1) :
    g = 1 := by
  have : g ^ k = (1 : FreeGroup (Fin n)) ^ k := by rw [h, one_pow]
  exact pow_left_injective (Nat.pos_iff_ne_zero.mp hk) this

theorem free_two_ne_three : ¬ Nonempty (FreeGroup (Fin 2) ≃* FreeGroup (Fin 3)) := by
  rintro ⟨e⟩
  have := Fintype.card_congr (Equiv.ofFreeGroupEquiv e)
  simp at this

open OAI.FreeGroupFactorMain in
theorem vonNeumann_eq (G : Type) [Group G] :
    OMA.S_mo_486250.groupVonNeumann G = OAI.FreeGroupFactorMain.groupVonNeumann G := by
  ext T
  rw [OMA.S_mo_486250.groupVonNeumann, StarSubalgebra.mem_centralizer_iff,
    zz03]
  constructor
  · intro h g
    exact (h (rightRegular g) ⟨g, fun f x => zz06 g f x⟩).1
  · rintro h R ⟨g, hg⟩
    have hR : R = rightRegular g := by
      ext f x
      rw [hg, zz06]
    subst hR
    exact ⟨h g, by rw [rightRegular_star]; exact h g⁻¹⟩

theorem portSolution : type_of% @OMA.S_mo_486250.main := by
  refine ⟨FreeGroup (Fin 2), FreeGroup (Fin 3), inferInstance, inferInstance,
    free_wordHyperbolic 2, free_wordHyperbolic 3, free_torsionFree 2, free_torsionFree 3,
    free_two_ne_three, ?_⟩
  obtain ⟨Φ, -, -⟩ := OAI.FreeGroupFactorMain.rankTwo
  rw [vonNeumann_eq, vonNeumann_eq]
  exact ⟨Φ⟩


end OAI.Port486250

theorem OMA.solution : type_of% @OMA.S_mo_486250.main := OAI.Port486250.portSolution
