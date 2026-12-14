import OMAReductions.R_mo_296585_R1
import Mathlib

-- Step mo-296585.R1.H1 of reduction mo-296585.R1.
-- The body below is the ACCEPTED root proof proofs/mo-296585.lean vendored verbatim, except: line 1 is the
-- reduction import (the root imported OMAStatements.S_mo_296585, which the reduction imports), its Mathlib
-- imports follow it; and its final theorem is renamed (OMA.solution -> oma_root_main_mo_296585).
-- The step is derived from the root proof in the tail after it. All credit for the proof goes
-- to its authors. Assembled by @poyih (Claude Code, claude-opus-5-5).

-- Credit: @ilpoli
/-!
We do not need the Jordan disk containment in reduction R1. For each
pair of summands, failure of alignment would force zero logarithmic
increment on the remaining coordinate loops. Two square lifts then give
zero increment on an antipodal chord loop, contradicting its odd symmetry.
-/
namespace Contact
open Set Topology Real
abbrev E := EuclideanSpace ℝ (Fin 2)
noncomputable abbrev coord := Complex.orthonormalBasisOneI.repr.symm

-- Vanishing of the logarithmic increment around a loop.
def Flat (f : ℝ → E) : Prop :=
  ∀ g : ℝ → ℂ, Continuous g →
    (∀ t ∈ Icc (0:ℝ) 1, Complex.exp (g t) = coord (f t)) → g 0 = g 1

theorem same {g h : ℝ → ℂ} {r : ℝ} (hr : 0 ≤ r)
    (cg : Continuous g) (ch : Continuous h)
    (he : ∀ t ∈ Icc 0 r, Complex.exp (g t) = Complex.exp (h t)) (e : g 0 = h 0) :
    g r = h r := by
  apply Complex.isCoveringMap_exp.eqOn_of_comp_eqOn isPreconnected_Icc
    cg.continuousOn ch.continuousOn _ (left_mem_Icc.mpr hr) e (right_mem_Icc.mpr hr)
  intro x hx
  exact Subtype.ext (he x hx)

theorem compareEnds {g h : ℝ → ℂ} (cg : Continuous g) (ch : Continuous h)
    (he : ∀ t ∈ Icc (0:ℝ) 1, Complex.exp (g t) = Complex.exp (h t))
    (endh : h 0 = h 1) : g 0 = g 1 := by
  have heq : h 1 - g 1 = h 0 - g 0 := by
    refine same (g := fun t => h t - g t) (h := fun _ => h 0 - g 0)
      zero_le_one (ch.sub cg) continuous_const ?_ rfl
    intro t ht
    rw [Complex.exp_sub, Complex.exp_sub, he t ht, he 0 (by simp),
        div_self (Complex.exp_ne_zero _), div_self (Complex.exp_ne_zero _)]
  rw [endh] at heq
  linear_combination heq

theorem constant (v : E) : Flat (fun _ => v) := by
  intro g cg hg
  exact (same zero_le_one cg (continuous_const (y := g 0))
    (fun t ht => (hg t ht).trans (hg 0 (by simp)).symm) rfl).symm

theorem liftSquare (f : ℝ → ℝ → E) (cf : Continuous (Function.uncurry f))
    (hn : ∀ x ∈ Icc (0:ℝ) 1, ∀ y ∈ Icc (0:ℝ) 1, f x y ≠ 0) :
    ∃ G : ℝ × ℝ → ℂ, Continuous G ∧
      ∀ x ∈ Icc (0:ℝ) 1, ∀ y ∈ Icc (0:ℝ) 1, Complex.exp (G (x,y)) = coord (f x y) := by
  let c : ℝ → ℝ := fun t => min 1 (max 0 t)
  have hc : Continuous c := by unfold c; fun_prop
  have mc (t) : c t ∈ Icc (0:ℝ) 1 := ⟨le_min zero_le_one (le_max_left _ _), min_le_left _ _⟩
  have ec (t) (ht : t ∈ Icc (0:ℝ) 1) : c t = t := by
    simp [c, max_eq_right ht.1, min_eq_right ht.2]
  let F : C(ℝ × ℝ, ℂ) := ⟨fun z => coord (f (c z.1) (c z.2)),
    coord.continuous.comp (cf.comp ((hc.comp continuous_fst).prodMk (hc.comp continuous_snd)))⟩
  have nf (z) : F z ≠ 0 := coord.map_ne_zero_iff.mpr (hn _ (mc z.1) _ (mc z.2))
  obtain ⟨G, ⟨_, eq⟩, _⟩ := Complex.isCoveringMapOn_exp.existsUnique_continuousMap_lifts
    F (Complex.exp_log (nf 0)) nf
  refine ⟨G, G.continuous, fun x hx y hy => ?_⟩
  rw [show Complex.exp (G (x,y)) = coord (f (c x) (c y)) from congrFun eq (x,y),
      ec x hx, ec y hy]

theorem slide (f : ℝ → ℝ → E) (cf : Continuous (Function.uncurry f))
    (hn : ∀ x ∈ Icc (0:ℝ) 1, ∀ y ∈ Icc (0:ℝ) 1, f x y ≠ 0)
    (loop : ∀ x ∈ Icc (0:ℝ) 1, f x 0 = f x 1)
    (base : Flat (f 0)) : Flat (f 1) := by
  obtain ⟨G,cG,eG⟩ := liftSquare f cf hn
  have first : G (0,0) = G (0,1) :=
    base (fun t => G (0,t)) (by fun_prop) (eG 0 (by simp))
  have last : G (1,0) = G (1,1) := by
    refine same (g := fun x => G (x,0)) (h := fun x => G (x,1)) zero_le_one
      (by fun_prop) (by fun_prop) ?_ first
    intro t ht
    rw [eG t ht 0 (by simp), eG t ht 1 (by simp), loop t ht]
  intro g cg gg
  exact compareEnds (h := fun y => G (1,y)) cg (by fun_prop)
    (fun t ht => (gg t ht).trans (eG 1 (by simp) t ht).symm) last

theorem corner (f : ℝ → ℝ → E) (cf : Continuous (Function.uncurry f))
    (hn : ∀ x ∈ Icc (0:ℝ) 1, ∀ y ∈ Icc (0:ℝ) 1, f x y ≠ 0)
    (bottom : Flat (fun t => f t 0)) (right : Flat (f 1)) :
    Flat (fun t => f t t) := by
  obtain ⟨G,cG,eG⟩ := liftSquare f cf hn
  have first : G (0,0) = G (1,0) :=
    bottom (fun t => G (t,0)) (by fun_prop) (fun t ht => eG t ht 0 (by simp))
  have last : G (1,0) = G (1,1) :=
    right (fun t => G (1,t)) (by fun_prop) (eG 1 (by simp))
  intro g cg gg
  exact compareEnds (h := fun t => G (t,t)) cg (by fun_prop)
    (fun t ht => (gg t ht).trans (eG t ht t ht).symm) (first.trans last)

noncomputable def turn (t : ℝ) : Circle := Circle.exp (t * (2 * π))

theorem continuous_turn : Continuous turn := by unfold turn; fun_prop

@[simp] theorem turn_zero : turn 0 = 1 := by simp [turn]
@[simp] theorem turn_one : turn 1 = 1 := by
  rw [← turn_zero]
  exact Circle.exp_eq_exp.mpr ⟨1, by simp⟩

theorem turn_period (t : ℝ) : turn (1 + t) = turn t :=
  Circle.exp_eq_exp.mpr ⟨1, by push_cast; ring⟩

theorem turn_half (t : ℝ) : turn (t + 1/2) = -turn t := by
  have hp : Circle.exp π = -1 := by
    apply Subtype.ext
    rw [Circle.coe_exp, Circle.coe_neg, Circle.coe_one, Complex.exp_pi_mul_I]
  unfold turn
  rw [add_mul, show (1/2:ℝ) * (2*π) = π by ring, Circle.exp_add, hp]
  simp

theorem turn_eq {x y : ℝ} (h : turn x = turn y) : ∃ m : ℤ, x = y + m := by
  obtain ⟨m,hm⟩ := Circle.exp_eq_exp.mp h
  exact ⟨m, mul_right_cancel₀ (show (2:ℝ) * π ≠ 0 by positivity) (by rwa [add_mul])⟩

theorem opposite (c : Circle → E) (hc : IsEmbedding c) :
    ¬ Flat (fun t => c (-turn t) - c (turn t)) := by
  have cc := hc.continuous
  have ct := continuous_turn
  obtain ⟨G, cG, eG⟩ := liftSquare (fun _ t => c (-turn t) - c (turn t))
    (by unfold Function.uncurry; fun_prop)
    (fun _ _ t _ => sub_ne_zero.mpr (fun e => Circle.neg_ne_self _ (hc.injective e)))
  let h := fun t : ℝ => G (0,t)
  have ch : Continuous h := by unfold h; fun_prop
  have eh : ∀ t ∈ Icc (0:ℝ) 1, Complex.exp (h t) = coord (c (-turn t) - c (turn t)) :=
    eG 0 (by simp)
  intro hflat
  have h01 := hflat h ch eh
  have step (t : ℝ) (ht : t ∈ Icc (0:ℝ) (1/2)) :
      Complex.exp (h (t+1/2) - h t) = -1 := by
    have ht' : t ∈ Icc (0:ℝ) 1 := ⟨ht.1, by linarith [ht.2]⟩
    rw [Complex.exp_sub, eh _ ⟨by linarith [ht.1], by linarith [ht.2]⟩, turn_half, neg_neg,
      ← neg_sub (c (-turn t)), map_neg, ← eh t ht', neg_div, div_self (Complex.exp_ne_zero _)]
  have heq : h (1/2+1/2) - h (1/2) = h (0+1/2) - h 0 :=
    same (g := fun t => h (t+1/2) - h t) (h := fun _ => h (0+1/2) - h 0)
      (by norm_num : (0:ℝ) ≤ 1/2) (by fun_prop) continuous_const
      (fun t ht => (step t ht).trans (step 0 (by norm_num)).symm) rfl
  rw [show (1/2:ℝ)+1/2 = 1 by norm_num, zero_add] at heq
  have he : h (1/2) = h 0 := by linear_combination -heq / 2 - h01 / 2
  have hh := step 0 (by norm_num)
  rw [zero_add, he, sub_self, Complex.exp_zero] at hh
  norm_num at hh


def Aligned (a b : Circle → E) : Prop :=
  ∀ ℓ : E →ₗ[ℝ] ℝ, ℓ ≠ 0 → ∀ i j : Circle, (∀ s, ℓ (a s) ≤ ℓ (a i)) →
    (∀ s, ℓ (b s) ≤ ℓ (b j)) → i = j

-- Misaligned maxima place a whole loop in a half-plane. Move the two
-- fixed parameters together, keeping their quotient away from one.
theorem axis (a b c : Circle → E) (ca : Continuous a) (cb : Continuous b) (cc : Continuous c)
    (hd : ∀ s, a s + b s + c s = 0)
    (hu : ∀ x y z, a x + b y + c z = 0 → x = y ∧ y = z)
    (h : ¬Aligned a b) (x y : Circle) (hne : x ≠ y)
    (w : ℝ → Circle) (cw : Continuous w) (ew : w 0 = w 1) :
    Flat (fun t => a x + b y + c (w t)) := by
  unfold Aligned at h
  push Not at h
  obtain ⟨ℓ,hl,i,j,hi,hj,hij⟩ := h
  obtain ⟨v,hv⟩ := LinearMap.surjective hl 1
  let L := fun t => a i + b j + c (w t)
  have cL : Continuous L := by unfold L; fun_prop
  have pos (t : ℝ) : 0 ≤ ℓ (L t) := by
    have e := congrArg ℓ (hd (w t))
    simp only [L, map_add, map_zero] at e ⊢
    linarith [hi (w t), hj (w t)]
  have base : Flat L := by
    let f := fun u t : ℝ => (1-u) • v + u • L t
    have hn (u : ℝ) (hu' : u ∈ Icc (0:ℝ) 1) (t : ℝ) (_ : t ∈ Icc (0:ℝ) 1) :
        f u t ≠ 0 := by
      intro he
      rcases hu'.2.eq_or_lt with heq | hlt
      · subst u
        simp [f,L] at he
        exact hij (hu _ _ _ he).1
      · have he' := congrArg ℓ he
        simp only [f, map_add, map_smul, hv, smul_eq_mul, map_zero] at he'
        linarith [mul_nonneg hu'.1 (pos t)]
    have hf := slide f (by unfold f Function.uncurry; fun_prop) hn
      (by intro u _; simp only [f, L, ew]) (by simpa [f] using constant v)
    simpa [f] using hf
  let p := (PathConnectedSpace.joined i x).somePath
  have d := (Circle.isPathConnected_compl_singleton 1).joinedIn (j/i)
    (show j/i ≠ 1 from div_ne_one.mpr hij.symm) (y/x) (div_ne_one.mpr hne.symm)
  let f := fun u t : ℝ => a (p.extend u) + b (d.somePath.extend u * p.extend u) + c (w t)
  have hn (u : ℝ) (hu' : u ∈ Icc (0:ℝ) 1) (t : ℝ) (_ : t ∈ Icc (0:ℝ) 1) :
      f u t ≠ 0 := by
    intro he
    have heq := (hu _ _ _ he).1
    rw [d.somePath.extend_apply hu'] at heq
    exact d.somePath_mem ⟨u,hu'⟩ (mul_right_cancel (heq.symm.trans (one_mul _).symm))
  have hf := slide f (by unfold f Function.uncurry; fun_prop) hn
    (by intro u _; simp only [f, ew]) (by simpa [f,L] using base)
  simpa [f] using hf

theorem Flat.congr {f g : ℝ → E} (hf : Flat f) (he : ∀ t ∈ Icc (0:ℝ) 1, f t = g t) :
    Flat g := by
  intro h ch eh
  exact hf h ch (fun t ht => by rw [he t ht]; exact eh t ht)

theorem separated {x y : ℝ} (hx : x ∈ Icc (0:ℝ) 1) (hy : y ∈ Icc (0:ℝ) 1)
    (h : turn (1/4) = turn (max x y)) (e : turn (max x y) = -turn y) : False := by
  obtain ⟨m,hm⟩ := turn_eq h.symm
  have up : max x y ≤ 1 := max_le hx.2 hy.2
  have lo : y ≤ max x y := le_max_right _ _
  have mm : (-1:ℝ) < m ∧ (m:ℝ) < 1 := by constructor <;> linarith [hy.1]
  have mm' : (-1:ℤ) < m ∧ m < 1 := by exact_mod_cast mm
  have m0 : m = 0 := by omega
  rw [m0, Int.cast_zero] at hm
  rw [← turn_half] at e
  obtain ⟨n,hn⟩ := turn_eq (h.trans e).symm
  have nn : (0:ℝ) < n ∧ (n:ℝ) < 1 := by constructor <;> linarith [hy.1]
  have nn' : (0:ℤ) < n ∧ n < 1 := by exact_mod_cast nn
  omega


-- Split the antipodal chord into three coordinate loops. Shift the first
-- parameter a quarter turn, then sweep the last two in triangular order.
theorem alignment (a b c : Circle → E) (ha : IsEmbedding a) (hb : IsEmbedding b)
    (hc : IsEmbedding c) (hd : ∀ s, a s + b s + c s = 0)
    (hu : ∀ x y z, a x + b y + c z = 0 → x = y ∧ y = z) :
    Aligned a b ∨ Aligned b c ∨ Aligned c a := by
  by_contra! h
  obtain ⟨hab,hbc,hca⟩ := h
  have ca := ha.continuous
  have cb := hb.continuous
  have cc := hc.continuous
  have ct := continuous_turn
  have fc := axis a b c ca cb cc hd hu hab
  have fa := axis b c a cb cc ca
    (fun s => by rw [add_comm, ← add_assoc, hd])
    (fun x y z e => by
      obtain ⟨u,v⟩ := hu z x y (by rw [add_assoc,add_comm]; exact e)
      exact ⟨v,(u.trans v).symm⟩) hbc
  have fb := axis c a b cc ca cb
    (fun s => by rw [add_assoc, add_comm, hd])
    (fun x y z e => by
      obtain ⟨u,v⟩ := hu y z x (by rw [add_comm,← add_assoc]; exact e)
      exact ⟨(u.trans v).symm,u⟩) hca
  let q := turn (1/4)
  have q1 : q ≠ 1 := by
    intro eq
    obtain ⟨m,hm⟩ := turn_eq (show turn (1/4) = turn 0 by rw [turn_zero]; exact eq)
    have mm : (0:ℝ) < m ∧ (m:ℝ) < 1 := by constructor <;> linarith
    have mm' : (0:ℤ) < m ∧ m < 1 := by exact_mod_cast mm
    omega
  have q2 : -1 ≠ q := by
    intro eq
    obtain ⟨m,hm⟩ := turn_eq (show turn (0+1/2) = turn (1/4) by
      rw [turn_half, turn_zero]; exact eq)
    have mm : (0:ℝ) < m ∧ (m:ℝ) < 1 := by constructor <;> linarith
    have mm' : (0:ℤ) < m ∧ m < 1 := by exact_mod_cast mm
    omega
  have tri : Flat (fun t => a q + b (turn t) + c (-turn t)) := by
    let f := fun x y : ℝ => a q + b (turn (max x y)) + c (-turn y)
    have hn (x : ℝ) (hx : x ∈ Icc (0:ℝ) 1) (y : ℝ) (hy : y ∈ Icc (0:ℝ) 1) :
        f x y ≠ 0 := by
      intro e
      obtain ⟨h₁,h₂⟩ := hu _ _ _ e
      exact separated hx hy h₁ h₂
    have bot : Flat (fun t => f t 0) := by
      apply (fb _ _ q2 (fun t => turn (max t 0)) (by fun_prop) (by norm_num)).congr
      intro t _
      simp only [f,turn_zero]
      abel
    have rt : Flat (f 1) := by
      apply (fc _ _ q1 (fun t => -turn t) (by fun_prop) (by simp)).congr
      intro t ht
      simp only [f, max_eq_left ht.2, turn_one]
    simpa [f] using corner f (by unfold f Function.uncurry; fun_prop) hn bot rt
  have sq : Flat (fun t => a (turn (t+1/4)) + b (turn t) + c (-turn t)) := by
    let f := fun x y : ℝ => a (turn (x+1/4)) + b (turn y) + c (-turn y)
    apply corner f (by unfold f Function.uncurry; fun_prop)
    · intro x _ y _ e
      exact Circle.neg_ne_self _ (hu _ _ _ e).2.symm
    · apply (fa 1 (-1) (Circle.neg_ne_self _).symm (fun t => turn (t+1/4))
        (by fun_prop) (by rw [zero_add, turn_period])).congr
      intro t _
      simp only [f, turn_zero]
      abel
    · simpa only [f, turn_period, q] using tri
  let f := fun u t : ℝ => a (turn (t+(1-u)/4)) + b (turn t) + c (-turn t)
  have hn (u : ℝ) (_ : u ∈ Icc (0:ℝ) 1) (t : ℝ) (_ : t ∈ Icc (0:ℝ) 1) :
      f u t ≠ 0 := fun e => Circle.neg_ne_self _ (hu _ _ _ e).2.symm
  have hf := slide f (by unfold f Function.uncurry; fun_prop) hn
    (by intro u _; simp only [f, zero_add, turn_period, turn_zero, turn_one])
    (by simpa only [f,sub_zero] using sq)
  apply opposite c hc
  apply hf.congr
  intro t _
  simp only [f, sub_self, zero_div, add_zero]
  rw [eq_neg_of_add_eq_zero_left (hd (turn t))]
  abel

end Contact


open OMA.S_mo_296585 Set Topology
open scoped Real Pointwise
namespace Contact

-- Source: https://github.com/lefttosolve2/open-math-agents/pull/201098 (via LTS Wiki)
/-- A Jordan curve on which every nonzero linear functional has a unique
maximizer is the frontier of its convex hull, which is a convex body. -/
def H2 : Prop :=
  ∀ a : Circle → Plane, Topology.IsEmbedding a →
    (∀ ℓ : Plane →ₗ[ℝ] ℝ, ℓ ≠ 0 →
      ∀ i j : Circle, (∀ s, ℓ (a s) ≤ ℓ (a i)) →
        (∀ s, ℓ (a s) ≤ ℓ (a j)) → i = j) →
    IsConvexBody (convexHull ℝ (range a)) ∧
      range a = frontier (convexHull ℝ (range a))


-- Source: https://github.com/lefttosolve2/open-math-agents/pull/257490

/-!
# Proof of mo-296585.R1.H2

A Jordan curve `a : Circle → Plane` on which every nonzero linear functional has a unique
maximizer is the frontier of its convex hull `K = convexHull ℝ (range a)`, and `K` is a
convex body.

Proof outline (elementary convex geometry and topology of `Circle`, avoiding the Jordan
Curve Theorem):
1. `K` is compact (`IsCompact.convexHull`) and convex (`convex_convexHull`).
2. `interior K` is nonempty: pick two distinct points `a 1 ≠ a (-1)`, take a nonzero functional
   perpendicular to `a (-1) - a 1`, and maximize it at `a s₃`. By uniqueness of maximizers,
   `a 1, a (-1), a s₃` are non-collinear, so their barycenter has an open neighborhood in `K`
   via Cramer's rule.
3. `frontier K ⊆ range a`: every `x ∈ frontier K` is supported by a nonzero functional `ℓ`
   (Hahn-Banach). Its maximum on `range a` is attained at a unique `a i`, which forces every
   convex combination of `range a` summing to `x` to place all positive weight on `a i`.
4. Radial projection from `p ∈ interior K` gives a homeomorphism `frontier K ≃ₜ Circle`.
5. `range a ⊆ frontier K`: if some `q : Circle` satisfied `a q ∉ frontier K`, composing
   `Circle ≃ₜ frontier K ↪ Circle \ {q}` with stereographic projection `Circle \ {q} → ℝ`
   would produce a continuous injective map `Circle → ℝ`, contradicting the intermediate value
   theorem on the two arcs between its minimum and maximum.
-/


namespace MO296585H2

private noncomputable def toC (x : Plane) : ℂ := ⟨x 0, x 1⟩

private noncomputable def fromC (z : ℂ) : Plane :=
  (EuclideanSpace.equiv (Fin 2) ℝ).symm ![z.re, z.im]

private lemma toC_fromC (z : ℂ) : toC (fromC z) = z := by
  apply Complex.ext <;> simp [toC, fromC]

private lemma fromC_toC (x : Plane) : fromC (toC x) = x := by
  ext i
  fin_cases i <;> simp [toC, fromC]

private lemma toC_add (x y : Plane) : toC (x + y) = toC x + toC y := by
  apply Complex.ext <;> simp [toC]

private lemma toC_sub (x y : Plane) : toC (x - y) = toC x - toC y := by
  apply Complex.ext <;> simp [toC]

private lemma toC_smul (t : ℝ) (x : Plane) : toC (t • x) = (t : ℂ) * toC x := by
  apply Complex.ext <;> simp [toC]

private lemma norm_toC (x : Plane) : ‖toC x‖ = ‖x‖ := by
  have h1 : ‖toC x‖ ^ 2 = x 0 ^ 2 + x 1 ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]
    simp [toC, sq]
  have h2 : ‖x‖ ^ 2 = x 0 ^ 2 + x 1 ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
    simp [Real.norm_eq_abs, sq_abs]
  nlinarith [norm_nonneg (toC x), norm_nonneg x]

private lemma norm_circle (u : Circle) : ‖(u : ℂ)‖ = 1 :=
  mem_sphere_zero_iff_norm.mp u.2

private lemma continuous_toC : Continuous toC := by
  have h0 : Continuous (fun x : Plane => x 0) := PiLp.continuous_apply 2 _ 0
  have h1 : Continuous (fun x : Plane => x 1) := PiLp.continuous_apply 2 _ 1
  exact ((Complex.continuous_ofReal.comp h0).add
    ((Complex.continuous_ofReal.comp h1).mul (continuous_const (y := Complex.I)))).congr fun x => by
    apply Complex.ext <;> simp [toC]

private lemma circle_one_ne_neg_one : (1 : Circle) ≠ (-1 : Circle) := by
  intro h
  have hc : ((1 : Circle) : ℂ) = ((-1 : Circle) : ℂ) := congrArg Subtype.val h
  simp at hc
  norm_num at hc

private lemma nonempty_interior_convexHull (a : Circle → Plane) (ha : IsEmbedding a)
    (huniq : ∀ ℓ : Plane →ₗ[ℝ] ℝ, ℓ ≠ 0 →
      ∀ i j : Circle, (∀ s, ℓ (a s) ≤ ℓ (a i)) →
        (∀ s, ℓ (a s) ≤ ℓ (a j)) → i = j) :
    (interior (convexHull ℝ (range a))).Nonempty := by
  let s₁ : Circle := 1
  let s₂ : Circle := -1
  have hs12 : s₁ ≠ s₂ := circle_one_ne_neg_one
  let p₁ : Plane := a s₁
  let p₂ : Plane := a s₂
  let u₁ : Plane := p₂ - p₁
  have hu₁ : u₁ ≠ 0 := by
    intro h
    exact hs12 (ha.injective (sub_eq_zero.mp h).symm)
  let ℓ : Plane →ₗ[ℝ] ℝ :=
    { toFun := fun x => u₁ 1 * x 0 - u₁ 0 * x 1
      map_add' := fun x y => by simp; ring
      map_smul' := fun r x => by simp; ring }
  have hℓ : ℓ ≠ 0 := by
    intro h0
    have e0 : ℓ (fromC 1) = 0 := by rw [h0]; rfl
    have e1 : ℓ (fromC Complex.I) = 0 := by rw [h0]; rfl
    have h0' : u₁ 1 = 0 := by
      simpa [ℓ, fromC] using e0
    have h1' : u₁ 0 = 0 := by
      have : -u₁ 0 = 0 := by simpa [ℓ, fromC] using e1
      linarith
    apply hu₁
    ext i
    fin_cases i
    · simpa using h1'
    · simpa using h0'
  have hℓ12 : ℓ p₁ = ℓ p₂ := by
    have hdiff : ℓ (p₂ - p₁) = 0 := by
      simp only [ℓ, LinearMap.coe_mk, AddHom.coe_mk]
      change u₁ 1 * u₁ 0 - u₁ 0 * u₁ 1 = 0
      ring
    rw [map_sub, sub_eq_zero] at hdiff
    exact hdiff.symm
  obtain ⟨s₃, -, hs₃⟩ := isCompact_univ.exists_isMaxOn
    (univ_nonempty : (univ : Set Circle).Nonempty)
    ((ℓ.continuous_of_finiteDimensional.comp ha.continuous).continuousOn)
  let p₃ : Plane := a s₃
  have hmax₃ : ∀ s, ℓ (a s) ≤ ℓ p₃ := fun s => hs₃ (mem_univ s)
  have hstrict : ℓ p₁ < ℓ p₃ := by
    refine lt_of_le_of_ne (hmax₃ s₁) ?_
    intro heq
    have hm1 : ∀ s, ℓ (a s) ≤ ℓ (a s₁) := fun s => (hmax₃ s).trans_eq heq.symm
    have hm2 : ∀ s, ℓ (a s) ≤ ℓ (a s₂) := fun s => (hm1 s).trans_eq hℓ12
    exact hs12 (huniq ℓ hℓ s₁ s₂ hm1 hm2)
  let u₂ : Plane := p₃ - p₁
  let det : ℝ := u₁ 0 * u₂ 1 - u₁ 1 * u₂ 0
  have hdet : det ≠ 0 := by
    have hval : det = -(ℓ p₃ - ℓ p₁) := by
      have : ℓ p₃ - ℓ p₁ = ℓ (p₃ - p₁) := (map_sub ℓ p₃ p₁).symm
      rw [this]
      simp only [det, ℓ, LinearMap.coe_mk, AddHom.coe_mk]
      change u₁ 0 * u₂ 1 - u₁ 1 * u₂ 0 = -(u₁ 1 * u₂ 0 - u₁ 0 * u₂ 1)
      ring
    linarith
  let p : Plane := (1 / 3 : ℝ) • p₁ + (1 / 3 : ℝ) • p₂ + (1 / 3 : ℝ) • p₃
  let t₁ : Plane → ℝ := fun q => ((q - p) 0 * u₂ 1 - (q - p) 1 * u₂ 0) / det
  let t₂ : Plane → ℝ := fun q => (u₁ 0 * (q - p) 1 - u₁ 1 * (q - p) 0) / det
  have ht₁_cont : Continuous t₁ := by
    have h0 : Continuous (fun q : Plane => (q - p) 0) :=
      (PiLp.continuous_apply 2 _ 0).comp (continuous_id.sub continuous_const)
    have h1 : Continuous (fun q : Plane => (q - p) 1) :=
      (PiLp.continuous_apply 2 _ 1).comp (continuous_id.sub continuous_const)
    exact ((h0.mul continuous_const).sub (h1.mul continuous_const)).div_const det
  have ht₂_cont : Continuous t₂ := by
    have h0 : Continuous (fun q : Plane => (q - p) 0) :=
      (PiLp.continuous_apply 2 _ 0).comp (continuous_id.sub continuous_const)
    have h1 : Continuous (fun q : Plane => (q - p) 1) :=
      (PiLp.continuous_apply 2 _ 1).comp (continuous_id.sub continuous_const)
    exact ((continuous_const.mul h1).sub (continuous_const.mul h0)).div_const det
  let U : Set Plane := {q | |t₁ q| < 1 / 6 ∧ |t₂ q| < 1 / 6}
  have hU_open : IsOpen U :=
    (isOpen_lt (continuous_abs.comp ht₁_cont) continuous_const).inter
      (isOpen_lt (continuous_abs.comp ht₂_cont) continuous_const)
  have hpU : p ∈ U := by
    simp [U, t₁, t₂]
  have hU_sub : U ⊆ convexHull ℝ (range a) := by
    intro q hq
    have hq1 : |t₁ q| < 1 / 6 := hq.1
    have hq2 : |t₂ q| < 1 / 6 := hq.2
    rw [abs_lt] at hq1 hq2
    let w₁ : ℝ := 1 / 3 - t₁ q - t₂ q
    let w₂ : ℝ := 1 / 3 + t₁ q
    let w₃ : ℝ := 1 / 3 + t₂ q
    have hw1 : 0 ≤ w₁ := by dsimp [w₁]; linarith
    have hw2 : 0 ≤ w₂ := by dsimp [w₂]; linarith
    have hw3 : 0 ≤ w₃ := by dsimp [w₃]; linarith
    have hcomb : w₁ • p₁ + w₂ • p₂ + w₃ • p₃ = q := by
      ext i
      fin_cases i
      · change w₁ * p₁ 0 + w₂ * p₂ 0 + w₃ * p₃ 0 = q 0
        dsimp only [w₁, w₂, w₃, t₁, t₂, p, u₁, u₂]
        simp only [PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]
        field_simp [hdet]
        dsimp only [det, u₁, u₂]
        simp only [PiLp.sub_apply]
        ring
      · change w₁ * p₁ 1 + w₂ * p₂ 1 + w₃ * p₃ 1 = q 1
        dsimp only [w₁, w₂, w₃, t₁, t₂, p, u₁, u₂]
        simp only [PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]
        field_simp [hdet]
        dsimp only [det, u₁, u₂]
        simp only [PiLp.sub_apply]
        ring
    have hp1K : p₁ ∈ convexHull ℝ (range a) := subset_convexHull ℝ _ ⟨s₁, rfl⟩
    have hp2K : p₂ ∈ convexHull ℝ (range a) := subset_convexHull ℝ _ ⟨s₂, rfl⟩
    have hp3K : p₃ ∈ convexHull ℝ (range a) := subset_convexHull ℝ _ ⟨s₃, rfl⟩
    have hconv : Convex ℝ (convexHull ℝ (range a)) := convex_convexHull ℝ (range a)
    have hsum12 : 0 < w₁ + w₂ := by dsimp [w₁, w₂]; linarith
    have h12 : (w₁ / (w₁ + w₂)) • p₁ + (w₂ / (w₁ + w₂)) • p₂ ∈ convexHull ℝ (range a) := by
      refine hconv hp1K hp2K (div_nonneg hw1 hsum12.le) (div_nonneg hw2 hsum12.le) ?_
      rw [← add_div, div_self hsum12.ne']
    have h123 : (w₁ + w₂) • ((w₁ / (w₁ + w₂)) • p₁ + (w₂ / (w₁ + w₂)) • p₂) + w₃ • p₃ ∈
        convexHull ℝ (range a) := by
      refine hconv h12 hp3K hsum12.le hw3 ?_
      dsimp [w₁, w₂, w₃]
      ring
    have heq : (w₁ + w₂) • ((w₁ / (w₁ + w₂)) • p₁ + (w₂ / (w₁ + w₂)) • p₂) + w₃ • p₃ = q := by
      rw [smul_add, smul_smul, smul_smul, mul_div_cancel₀ _ hsum12.ne',
        mul_div_cancel₀ _ hsum12.ne', hcomb]
    rwa [heq] at h123
  exact ⟨p, mem_interior.mpr ⟨U, hU_sub, hU_open, hpU⟩⟩

private lemma frontier_has_max {K : Set Plane} (hK : IsConvexBody K)
    {x : Plane} (hx : x ∈ frontier K) :
    ∃ ℓ : Plane →ₗ[ℝ] ℝ, ℓ ≠ 0 ∧ ∀ y ∈ K, ℓ y ≤ ℓ x := by
  have hnot : x ∉ interior K := hx.2
  obtain ⟨ℓ, hl⟩ := geometric_hahn_banach_open_point hK.2.1.interior isOpen_interior hnot
  refine ⟨ℓ.toLinearMap, ?_, ?_⟩
  · obtain ⟨z, hz⟩ := hK.2.2
    intro hzero
    have hlt := hl z hz
    change ℓ.toLinearMap z < ℓ.toLinearMap x at hlt
    simp [hzero] at hlt
  · have hsub : interior K ⊆ ℓ ⁻¹' Iic (ℓ x) := fun y hy => (hl y hy).le
    have hclosed : IsClosed (ℓ ⁻¹' Iic (ℓ x)) := isClosed_Iic.preimage ℓ.continuous
    have hlimit := closure_minimal hsub hclosed
    rw [hK.2.1.closure_interior_eq_closure_of_nonempty_interior hK.2.2,
      hK.1.isClosed.closure_eq] at hlimit
    exact hlimit

private lemma frontier_subset_range (a : Circle → Plane) (ha : IsEmbedding a)
    (huniq : ∀ ℓ : Plane →ₗ[ℝ] ℝ, ℓ ≠ 0 →
      ∀ i j : Circle, (∀ s, ℓ (a s) ≤ ℓ (a i)) →
        (∀ s, ℓ (a s) ≤ ℓ (a j)) → i = j)
    (hK : IsConvexBody (convexHull ℝ (range a))) :
    frontier (convexHull ℝ (range a)) ⊆ range a := by
  intro x hx
  obtain ⟨ℓ, hℓ, hmaxK⟩ := frontier_has_max hK hx
  obtain ⟨i, -, hi⟩ := isCompact_univ.exists_isMaxOn
    (univ_nonempty : (univ : Set Circle).Nonempty)
    ((ℓ.continuous_of_finiteDimensional.comp ha.continuous).continuousOn)
  have hmaxi : ∀ s, ℓ (a s) ≤ ℓ (a i) := fun s => hi (mem_univ s)
  have hleK : ∀ y ∈ convexHull ℝ (range a), ℓ y ≤ ℓ (a i) := by
    have hc : Convex ℝ (ℓ ⁻¹' Iic (ℓ (a i))) := (convex_Iic _).is_linear_preimage ℓ.isLinear
    exact convexHull_min (by rintro _ ⟨s, rfl⟩; exact hmaxi s) hc
  have hxK : x ∈ convexHull ℝ (range a) := by
    have := hx.1
    rwa [hK.1.isClosed.closure_eq] at this
  have hℓx : ℓ x = ℓ (a i) :=
    le_antisymm (hleK x hxK) (hmaxK (a i) (subset_convexHull ℝ _ ⟨i, rfl⟩))
  rw [convexHull_eq] at hxK
  obtain ⟨ι, t, w, z, hw0, hw1, hz, rfl⟩ := hxK
  have hsum_zero : ∑ k ∈ t, w k * (ℓ (a i) - ℓ (z k)) = 0 := by
    have h1 : ∑ k ∈ t, w k * ℓ (a i) = ℓ (a i) := by
      rw [← Finset.sum_mul, hw1, one_mul]
    have h2 : ∑ k ∈ t, w k * ℓ (z k) = ℓ (a i) := by
      rw [← hℓx, Finset.centerMass, hw1, inv_one, one_smul, map_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [map_smul, smul_eq_mul]
    calc
      ∑ k ∈ t, w k * (ℓ (a i) - ℓ (z k))
          = ∑ k ∈ t, (w k * ℓ (a i) - w k * ℓ (z k)) := by
            refine Finset.sum_congr rfl fun k _ => by ring
      _ = (∑ k ∈ t, w k * ℓ (a i)) - ∑ k ∈ t, w k * ℓ (z k) := Finset.sum_sub_distrib _ _
      _ = 0 := by rw [h1, h2, sub_self]
  have hnonneg : ∀ k ∈ t, 0 ≤ w k * (ℓ (a i) - ℓ (z k)) := by
    intro k hk
    obtain ⟨s, hs⟩ := hz k hk
    exact mul_nonneg (hw0 k hk) (sub_nonneg.mpr (hs ▸ hmaxi s))
  have hall_eq : ∀ k ∈ t, w k • z k = w k • a i := by
    intro k hk
    have hterm : w k * (ℓ (a i) - ℓ (z k)) = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg hnonneg).mp hsum_zero k hk
    rcases mul_eq_zero.mp hterm with hwk | hdiff
    · simp [hwk]
    · obtain ⟨s, hs⟩ := hz k hk
      rw [← hs] at hdiff
      have hle : ℓ (a s) = ℓ (a i) := by linarith
      have hsi : s = i := huniq ℓ hℓ s i (fun r => (hmaxi r).trans_eq hle.symm) hmaxi
      rw [← hs, hsi]
  refine ⟨i, ?_⟩
  rw [Finset.centerMass, hw1, inv_one, one_smul, Finset.sum_congr rfl hall_eq, ← Finset.sum_smul,
    hw1, one_smul]

private lemma open_ball_in_convex_of_interior {K : Set Plane} (hconv : Convex ℝ K)
    {p y : Plane} {δ t : ℝ} (hball : Metric.ball p δ ⊆ K) (hy : y ∈ K)
    (ht0 : 0 < t) (ht1 : t < 1) :
    Metric.ball ((1 - t) • p + t • y) ((1 - t) * δ) ⊆ K := by
  intro z hz
  have h1t : 0 < 1 - t := sub_pos.mpr ht1
  let w : Plane := p + (1 - t)⁻¹ • (z - ((1 - t) • p + t • y))
  have hw : w ∈ Metric.ball p δ := by
    rw [Metric.mem_ball, dist_eq_norm] at hz ⊢
    have hsub : w - p = (1 - t)⁻¹ • (z - ((1 - t) • p + t • y)) := by
      dsimp [w]
      abel
    rw [hsub, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr h1t), ← div_eq_inv_mul,
      div_lt_iff₀ h1t]
    linarith [hz]
  have hz_eq : (1 - t) • w + t • y = z := by
    dsimp [w]
    rw [smul_add, smul_smul, mul_inv_cancel₀ h1t.ne', one_smul]
    abel
  rw [← hz_eq]
  exact hconv (hball hw) hy h1t.le ht0.le (by ring)

private lemma radial_homeomorph {K : Set Plane} (hK : IsConvexBody K) :
    Nonempty (frontier K ≃ₜ Circle) := by
  obtain ⟨p, hp⟩ := hK.2.2
  obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.mp isOpen_interior p hp
  have hballK : Metric.ball p δ ⊆ K := hball.trans interior_subset
  have hne : ∀ x : frontier K, toC ((x : Plane) - p) ≠ 0 := by
    intro x h0
    have hxp : (x : Plane) = p := by
      rw [← sub_eq_zero, ← norm_eq_zero, ← norm_toC, h0, norm_zero]
    exact x.property.2 (hxp ▸ hp)
  let r : frontier K → Circle := fun x =>
    ⟨toC ((x : Plane) - p) / (‖toC ((x : Plane) - p)‖ : ℂ),
      mem_sphere_zero_iff_norm.mpr (by
        rw [norm_div, Complex.norm_real, Real.norm_eq_abs,
          abs_of_pos (norm_pos_iff.mpr (hne x)), div_self (norm_ne_zero_iff.mpr (hne x))])⟩
  have hr_cont : Continuous r := by
    apply Continuous.subtype_mk
    have hnum : Continuous (fun x : frontier K => toC ((x : Plane) - p)) :=
      continuous_toC.comp (continuous_subtype_val.sub continuous_const)
    exact hnum.div (Complex.continuous_ofReal.comp hnum.norm) fun x =>
      Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr (hne x))
  have hr_inj : Function.Injective r := by
    intro x y hxy
    have hceq : toC ((x : Plane) - p) / (‖toC ((x : Plane) - p)‖ : ℂ) =
        toC ((y : Plane) - p) / (‖toC ((y : Plane) - p)‖ : ℂ) := congrArg Subtype.val hxy
    have hnx : 0 < ‖(x : Plane) - p‖ := by
      rw [← norm_toC]
      exact norm_pos_iff.mpr (hne x)
    have hny : 0 < ‖(y : Plane) - p‖ := by
      rw [← norm_toC]
      exact norm_pos_iff.mpr (hne y)
    have hscale : (x : Plane) - p = (‖(x : Plane) - p‖ / ‖(y : Plane) - p‖) • ((y : Plane) - p) := by
      apply (fromC_toC _).symm.trans
      rw [← fromC_toC ((‖(x : Plane) - p‖ / ‖(y : Plane) - p‖) • ((y : Plane) - p))]
      congr 1
      rw [toC_smul]
      rw [norm_toC, norm_toC] at hceq
      have h1 : toC ((x : Plane) - p) =
          (‖(x : Plane) - p‖ : ℂ) * (toC ((y : Plane) - p) / (‖(y : Plane) - p‖ : ℂ)) := by
        rw [← hceq, mul_div_cancel₀ _ (Complex.ofReal_ne_zero.mpr hnx.ne')]
      rw [h1, Complex.ofReal_div]
      ring
    rcases lt_trichotomy ‖(x : Plane) - p‖ ‖(y : Plane) - p‖ with hlt | heq | hgt
    · exfalso
      let t := ‖(x : Plane) - p‖ / ‖(y : Plane) - p‖
      have ht0 : 0 < t := div_pos hnx hny
      have ht1 : t < 1 := (div_lt_one hny).mpr hlt
      have hx_eq : (x : Plane) = (1 - t) • p + t • (y : Plane) := by
        have := congrArg (fun v => p + v) hscale
        simp only [add_sub_cancel, smul_sub] at this
        rw [this, sub_smul, one_smul]
        abel
      have hyK : (y : Plane) ∈ K := by
        have := y.property.1
        rwa [hK.1.isClosed.closure_eq] at this
      have hsub := open_ball_in_convex_of_interior hK.2.1 hballK hyK ht0 ht1
      have hxint : (x : Plane) ∈ interior K := by
        rw [hx_eq]
        exact mem_interior.mpr ⟨_, hsub, Metric.isOpen_ball,
          Metric.mem_ball_self (mul_pos (sub_pos.mpr ht1) hδ)⟩
      exact x.property.2 hxint
    · apply Subtype.ext
      rw [heq, div_self hny.ne', one_smul] at hscale
      exact sub_left_inj.mp hscale
    · exfalso
      let t := ‖(y : Plane) - p‖ / ‖(x : Plane) - p‖
      have ht0 : 0 < t := div_pos hny hnx
      have ht1 : t < 1 := (div_lt_one hnx).mpr hgt
      have hscale' : (y : Plane) - p = t • ((x : Plane) - p) := by
        dsimp [t]
        nth_rw 2 [hscale]
        rw [smul_smul, div_mul_div_comm, mul_comm ‖(y : Plane) - p‖,
          div_self (mul_pos hnx hny).ne', one_smul]
      have hy_eq : (y : Plane) = (1 - t) • p + t • (x : Plane) := by
        have := congrArg (fun v => p + v) hscale'
        simp only [add_sub_cancel, smul_sub] at this
        rw [this, sub_smul, one_smul]
        abel
      have hxK : (x : Plane) ∈ K := by
        have := x.property.1
        rwa [hK.1.isClosed.closure_eq] at this
      have hsub := open_ball_in_convex_of_interior hK.2.1 hballK hxK ht0 ht1
      have hyint : (y : Plane) ∈ interior K := by
        rw [hy_eq]
        exact mem_interior.mpr ⟨_, hsub, Metric.isOpen_ball,
          Metric.mem_ball_self (mul_pos (sub_pos.mpr ht1) hδ)⟩
      exact y.property.2 hyint
  have hr_surj : Function.Surjective r := by
    intro u
    let v : Plane := fromC (u : ℂ)
    have hv_norm : ‖v‖ = 1 := by
      rw [← norm_toC, toC_fromC]
      exact norm_circle u
    let S : Set ℝ := {t : ℝ | 0 ≤ t ∧ p + t • v ∈ K}
    have hS_ne : S.Nonempty := ⟨0, le_rfl, by simpa using interior_subset hp⟩
    obtain ⟨R, hR⟩ := hK.1.isBounded.subset_closedBall 0
    have hS_bdd : BddAbove S := by
      refine ⟨R + ‖p‖, fun t ht => ?_⟩
      have h1 : ‖p + t • v‖ ≤ R := by
        simpa [Metric.mem_closedBall, dist_zero_right] using hR ht.2
      have h2 : ‖t • v‖ ≤ ‖p + t • v‖ + ‖p‖ := by
        have := norm_sub_le (p + t • v) p
        simpa [add_sub_cancel_left] using this
      rw [norm_smul, hv_norm, mul_one, Real.norm_eq_abs, abs_of_nonneg ht.1] at h2
      linarith
    let t₀ := sSup S
    have hhalf : δ / 2 ∈ S := by
      refine ⟨by linarith, hballK ?_⟩
      rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul, hv_norm, mul_one,
        Real.norm_eq_abs, abs_of_pos (by linarith)]
      linarith
    have ht₀_pos : 0 < t₀ := lt_of_lt_of_le (by linarith) (le_csSup hS_bdd hhalf)
    have ht₀_mem : p + t₀ • v ∈ K := by
      have hcl : t₀ ∈ closure S := csSup_mem_closure hS_ne hS_bdd
      have hcont : Continuous (fun t : ℝ => p + t • v) :=
        continuous_const.add (continuous_id.smul continuous_const)
      have hmem_cl : p + t₀ • v ∈ closure K := by
        refine (image_closure_subset_closure_image hcont ⟨t₀, hcl, rfl⟩) |>
          closure_mono (by rintro _ ⟨t, ht, rfl⟩; exact ht.2)
      rwa [hK.1.isClosed.closure_eq] at hmem_cl
    have ht₀_not_int : p + t₀ • v ∉ interior K := by
      intro hint
      obtain ⟨ε, hε, hball'⟩ := Metric.isOpen_iff.mp isOpen_interior (p + t₀ • v) hint
      have hmem' : p + (t₀ + ε / 2) • v ∈ K := by
        apply interior_subset
        apply hball'
        rw [Metric.mem_ball, dist_eq_norm]
        have hsub : p + (t₀ + ε / 2) • v - (p + t₀ • v) = (ε / 2) • v := by
          rw [add_smul]
          abel
        rw [hsub, norm_smul, hv_norm, mul_one, Real.norm_eq_abs, abs_of_pos (by linarith)]
        linarith
      have hle : t₀ + ε / 2 ≤ t₀ :=
        le_csSup hS_bdd ⟨by linarith, hmem'⟩
      linarith
    have hx_fr : p + t₀ • v ∈ frontier K :=
      ⟨by rwa [hK.1.isClosed.closure_eq], ht₀_not_int⟩
    refine ⟨⟨p + t₀ • v, hx_fr⟩, ?_⟩
    apply Subtype.ext
    change toC (p + t₀ • v - p) / (‖toC (p + t₀ • v - p)‖ : ℂ) = (u : ℂ)
    rw [add_sub_cancel_left, toC_smul, toC_fromC, norm_mul, Complex.norm_real,
      Real.norm_eq_abs, abs_of_pos ht₀_pos, norm_circle, mul_one,
      mul_div_cancel_left₀ _ (Complex.ofReal_ne_zero.mpr ht₀_pos.ne')]
  have : CompactSpace (frontier K) := isCompact_iff_compactSpace.mp
    (hK.1.of_isClosed_subset isClosed_frontier (by rw [frontier, hK.1.isClosed.closure_eq]; exact sdiff_subset))
  exact ⟨hr_cont.homeoOfEquivCompactToT2 (f := Equiv.ofBijective r ⟨hr_inj, hr_surj⟩)⟩

private lemma circle_exp_injective_on_Ioo {t₁ t₂ : ℝ}
    (h1 : 0 < t₁) (h1' : t₁ < 2 * π) (h2 : 0 < t₂) (h2' : t₂ < 2 * π)
    (heq : Circle.exp t₁ = Circle.exp t₂) : t₁ = t₂ := by
  have hc : Complex.exp ((t₁ : ℂ) * Complex.I) = Complex.exp ((t₂ : ℂ) * Complex.I) :=
    congrArg Subtype.val heq
  have h1eq : Complex.exp (((t₂ - t₁ : ℝ) : ℂ) * Complex.I) = 1 := by
    rw [Complex.ofReal_sub, sub_mul, Complex.exp_sub, hc, div_self (Complex.exp_ne_zero _)]
  obtain ⟨n, hn⟩ := Complex.exp_eq_one_iff.mp h1eq
  have him := congrArg Complex.im hn
  simp only [Complex.mul_im, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re,
    Complex.I_im, mul_one, mul_zero, add_zero, zero_mul, sub_zero, Complex.intCast_re,
    Complex.intCast_im, Complex.re_ofNat, Complex.im_ofNat] at him
  have hpi : 0 < π := Real.pi_pos
  have hn_lt : (n : ℝ) < 1 := by nlinarith
  have hn_gt : (-1 : ℝ) < (n : ℝ) := by nlinarith
  have hn0 : n = 0 := by
    have h1z : n < 1 := by exact_mod_cast hn_lt
    have h2z : -1 < n := by exact_mod_cast hn_gt
    omega
  subst hn0
  simp at him
  linarith

private lemma exists_exp_eq_of_ne_one (z : Circle) (hz : z ≠ 1) :
    ∃ θ : ℝ, 0 < θ ∧ θ < 2 * π ∧ Circle.exp θ = z := by
  let α := Complex.arg (z : ℂ)
  have hα_lo : -π < α := Complex.neg_pi_lt_arg (z : ℂ)
  have hα_hi : α ≤ π := Complex.arg_le_pi (z : ℂ)
  have hexp : Complex.exp ((α : ℂ) * Complex.I) = (z : ℂ) := by
    have h := Complex.norm_mul_exp_arg_mul_I (z : ℂ)
    rw [norm_circle, Complex.ofReal_one, one_mul] at h
    exact h
  have hα_ne : α ≠ 0 := by
    intro h0
    apply hz
    apply Subtype.ext
    rw [← hexp, h0]
    simp
  rcases lt_or_gt_of_ne hα_ne with hneg | hpos
  · refine ⟨α + 2 * π, by linarith [Real.pi_pos], by linarith [Real.pi_pos], ?_⟩
    apply Subtype.ext
    change Complex.exp (((α + 2 * π : ℝ) : ℂ) * Complex.I) = (z : ℂ)
    rw [Complex.ofReal_add, add_mul, Complex.exp_add, hexp, Complex.ofReal_mul,
      Complex.ofReal_ofNat, Complex.exp_two_pi_mul_I, mul_one]
  · refine ⟨α, hpos, by linarith [Real.pi_pos], ?_⟩
    apply Subtype.ext
    exact hexp

private lemma no_continuous_injective_circle_to_real (φ : Circle → ℝ)
    (hcont : Continuous φ) (hinj : Function.Injective φ) : False := by
  obtain ⟨s₀, -, hs₀⟩ := isCompact_univ.exists_isMinOn
    (univ_nonempty : (univ : Set Circle).Nonempty) hcont.continuousOn
  obtain ⟨s₁, -, hs₁⟩ := isCompact_univ.exists_isMaxOn
    (univ_nonempty : (univ : Set Circle).Nonempty) hcont.continuousOn
  have hs01 : s₀ ≠ s₁ := by
    intro heq
    subst heq
    have hconst : ∀ s : Circle, φ s = φ s₀ := fun s =>
      le_antisymm (hs₁ (mem_univ s)) (hs₀ (mem_univ s))
    exact circle_one_ne_neg_one (hinj ((hconst 1).trans (hconst (-1)).symm))
  have hlt : φ s₀ < φ s₁ :=
    lt_of_le_of_ne (hs₀ (mem_univ s₁)) (fun h => hs01 (hinj h))
  have hne1 : s₁ * s₀⁻¹ ≠ 1 := by
    intro h
    exact hs01 (mul_inv_eq_one.mp h).symm
  obtain ⟨θ₁, hθ₁_lo, hθ₁_hi, hθ₁_eq⟩ := exists_exp_eq_of_ne_one (s₁ * s₀⁻¹) hne1
  let ψ : ℝ → ℝ := fun θ => φ (Circle.exp θ * s₀)
  have hψ_cont : Continuous ψ :=
    hcont.comp ((Circle.exp.continuous).mul continuous_const)
  have hψ0 : ψ 0 = φ s₀ := by simp [ψ]
  have hψ1 : ψ θ₁ = φ s₁ := by simp [ψ, hθ₁_eq]
  have hψ2π : ψ (2 * π) = φ s₀ := by
    have h2pi : Circle.exp (2 * π) = 1 := by
      apply Subtype.ext
      change Complex.exp (((2 * π : ℝ) : ℂ) * Complex.I) = 1
      rw [Complex.ofReal_mul, Complex.ofReal_ofNat, Complex.exp_two_pi_mul_I]
    simp [ψ, h2pi]
  let m : ℝ := (φ s₀ + φ s₁) / 2
  have hm_lo : φ s₀ < m := by dsimp [m]; linarith
  have hm_hi : m < φ s₁ := by dsimp [m]; linarith
  have hm1 : m ∈ Icc (ψ 0) (ψ θ₁) := ⟨by rw [hψ0]; exact hm_lo.le, by rw [hψ1]; exact hm_hi.le⟩
  have hm2 : m ∈ Icc (ψ (2 * π)) (ψ θ₁) := ⟨by rw [hψ2π]; exact hm_lo.le, by rw [hψ1]; exact hm_hi.le⟩
  obtain ⟨t₁, ht₁_mem, ht₁_eq⟩ := intermediate_value_Icc hθ₁_lo.le hψ_cont.continuousOn hm1
  obtain ⟨t₂, ht₂_mem, ht₂_eq⟩ := intermediate_value_Icc' hθ₁_hi.le hψ_cont.continuousOn hm2
  have ht₁_pos : 0 < t₁ := lt_of_le_of_ne ht₁_mem.1 (by
    rintro rfl; rw [hψ0] at ht₁_eq; linarith)
  have ht₁_lt : t₁ < θ₁ := lt_of_le_of_ne ht₁_mem.2 (by
    rintro rfl; rw [hψ1] at ht₁_eq; linarith)
  have ht₂_gt : θ₁ < t₂ := lt_of_le_of_ne ht₂_mem.1 (by
    rintro rfl; rw [hψ1] at ht₂_eq; linarith)
  have ht₂_lt : t₂ < 2 * π := lt_of_le_of_ne ht₂_mem.2 (by
    rintro rfl; rw [hψ2π] at ht₂_eq; linarith)
  have hexp_eq : Circle.exp t₁ = Circle.exp t₂ :=
    mul_right_cancel (hinj (ht₁_eq.trans ht₂_eq.symm))
  have ht_eq : t₁ = t₂ :=
    circle_exp_injective_on_Ioo ht₁_pos (ht₁_lt.trans hθ₁_hi) (hθ₁_lo.trans ht₂_gt) ht₂_lt hexp_eq
  linarith

private lemma stereo_injective {q : Circle} {z₁ z₂ : Circle} (h1 : z₁ ≠ q) (h2 : z₂ ≠ q)
    (heq : ((z₁ * q⁻¹ : Circle) : ℂ).im / (1 - ((z₁ * q⁻¹ : Circle) : ℂ).re) =
           ((z₂ * q⁻¹ : Circle) : ℂ).im / (1 - ((z₂ * q⁻¹ : Circle) : ℂ).re)) :
    z₁ = z₂ := by
  let w₁ : ℂ := (z₁ * q⁻¹ : Circle)
  let w₂ : ℂ := (z₂ * q⁻¹ : Circle)
  have hw₁_norm : w₁.re ^ 2 + w₁.im ^ 2 = 1 := by
    have h := Complex.sq_norm w₁
    rw [norm_circle, one_pow, Complex.normSq_apply] at h
    linarith [sq w₁.re, sq w₁.im]
  have hw₂_norm : w₂.re ^ 2 + w₂.im ^ 2 = 1 := by
    have h := Complex.sq_norm w₂
    rw [norm_circle, one_pow, Complex.normSq_apply] at h
    linarith [sq w₂.re, sq w₂.im]
  have hw₁_ne : 1 - w₁.re ≠ 0 := by
    intro h0
    have hre : w₁.re = 1 := by linarith
    have him : w₁.im = 0 := by nlinarith
    have hw1 : z₁ * q⁻¹ = 1 := Subtype.ext (Complex.ext hre him)
    exact h1 (mul_inv_eq_one.mp hw1)
  have hw₂_ne : 1 - w₂.re ≠ 0 := by
    intro h0
    have hre : w₂.re = 1 := by linarith
    have him : w₂.im = 0 := by nlinarith
    have hw2 : z₂ * q⁻¹ = 1 := Subtype.ext (Complex.ext hre him)
    exact h2 (mul_inv_eq_one.mp hw2)
  set t := w₁.im / (1 - w₁.re)
  have ht2 : w₂.im / (1 - w₂.re) = t := heq.symm
  have hy1 : w₁.im = t * (1 - w₁.re) := (div_eq_iff hw₁_ne).mp rfl
  have hy2 : w₂.im = t * (1 - w₂.re) := (div_eq_iff hw₂_ne).mp ht2
  have hx1 : (1 - w₁.re) * (1 + w₁.re - t ^ 2 * (1 - w₁.re)) = 0 := by
    rw [hy1] at hw₁_norm
    nlinarith
  have hx2 : (1 - w₂.re) * (1 + w₂.re - t ^ 2 * (1 - w₂.re)) = 0 := by
    rw [hy2] at hw₂_norm
    nlinarith
  have h1' : 1 + w₁.re - t ^ 2 * (1 - w₁.re) = 0 := (mul_eq_zero.mp hx1).resolve_left hw₁_ne
  have h2' : 1 + w₂.re - t ^ 2 * (1 - w₂.re) = 0 := (mul_eq_zero.mp hx2).resolve_left hw₂_ne
  have hre_eq : w₁.re = w₂.re := by nlinarith [sq_nonneg t]
  have him_eq : w₁.im = w₂.im := by rw [hy1, hy2, hre_eq]
  have hw_eq : z₁ * q⁻¹ = z₂ * q⁻¹ := Subtype.ext (Complex.ext hre_eq him_eq)
  exact mul_right_cancel hw_eq

private lemma isCompact_convexHull_range (a : Circle → Plane) (ha : Continuous a) :
    IsCompact (convexHull ℝ (range a)) := by
  let S : Set ((Fin 3 → ℝ) × (Fin 3 → Circle)) :=
    stdSimplex ℝ (Fin 3) ×ˢ (univ : Set (Fin 3 → Circle))
  let F : (Fin 3 → ℝ) × (Fin 3 → Circle) → Plane :=
    fun p => ∑ i : Fin 3, p.1 i • a (p.2 i)
  have hS : IsCompact S := IsCompact.prod (isCompact_stdSimplex ℝ (Fin 3)) isCompact_univ
  have hF : Continuous F := by
    refine continuous_finsetSum Finset.univ fun i _ => ?_
    exact ((continuous_apply i).comp continuous_fst).smul
      (ha.comp ((continuous_apply i).comp continuous_snd))
  have himg : F '' S = convexHull ℝ (range a) := by
    apply Subset.antisymm
    · rintro _ ⟨⟨w, s⟩, ⟨hw, -⟩, rfl⟩
      exact (convex_convexHull ℝ (range a)).sum_mem (fun i _ => hw.1 i) hw.2
        (fun i _ => subset_convexHull ℝ _ ⟨s i, rfl⟩)
    · intro x hx
      obtain ⟨ι, hfin, z, w, hz_sub, haff, hw_pos, hw_sum, hx_eq⟩ :=
        eq_pos_convex_span_of_mem_convexHull hx
      have hcard_le : Fintype.card ι ≤ 3 := by
        have h := AffineIndependent.card_le_finrank_succ haff
        have hle := Submodule.finrank_le (vectorSpan ℝ (range z))
        rw [finrank_euclideanSpace_fin] at hle
        omega
      let e : Fin (Fintype.card ι) ≃ ι := (Fintype.equivFin ι).symm
      have hpre : ∀ j : Fin (Fintype.card ι), ∃ s : Circle, a s = z (e j) :=
        fun j => hz_sub ⟨e j, rfl⟩
      choose s hs using hpre
      let w' : Fin 3 → ℝ := fun i => if h : i.val < Fintype.card ι then w (e ⟨i.val, h⟩) else 0
      let s' : Fin 3 → Circle := fun i => if h : i.val < Fintype.card ι then s ⟨i.val, h⟩ else 1
      have hw'_mem : w' ∈ stdSimplex ℝ (Fin 3) := by
        refine ⟨fun i => ?_, ?_⟩
        · dsimp [w']
          split_ifs with h
          · exact (hw_pos (e ⟨i.val, h⟩)).le
          · exact le_rfl
        · have hsum : ∑ i : Fin 3, w' i = ∑ j : Fin (Fintype.card ι), w (e j) := by
            have h1 : ∑ i : Fin 3, w' i =
                ∑ i ∈ Finset.univ.filter (fun i : Fin 3 => i.val < Fintype.card ι), w' i := by
              rw [Finset.sum_filter]
              refine Finset.sum_congr rfl fun i _ => ?_
              dsimp [w']
              split_ifs <;> rfl
            rw [h1]
            refine Finset.sum_bij (fun i hi => ⟨i.val, (Finset.mem_filter.mp hi).2⟩)
              (fun _ _ => Finset.mem_univ _)
              (fun i₁ _ i₂ _ h => Fin.ext (congrArg (fun j : Fin (Fintype.card ι) => j.val) h))
              (fun j _ => ⟨⟨j.val, lt_of_lt_of_le j.isLt hcard_le⟩,
                Finset.mem_filter.mpr ⟨Finset.mem_univ _, j.isLt⟩, rfl⟩)
              (fun i hi => ?_)
            simp only [w', dif_pos (Finset.mem_filter.mp hi).2]
          rw [hsum, Equiv.sum_comp e w, hw_sum]
      refine ⟨(w', s'), ⟨hw'_mem, mem_univ _⟩, ?_⟩
      change ∑ i : Fin 3, w' i • a (s' i) = x
      rw [← hx_eq]
      have hsum2 : ∑ i : Fin 3, w' i • a (s' i) = ∑ j : Fin (Fintype.card ι), w (e j) • z (e j) := by
        have h1 : ∑ i : Fin 3, w' i • a (s' i) =
            ∑ i ∈ Finset.univ.filter (fun i : Fin 3 => i.val < Fintype.card ι), w' i • a (s' i) := by
          rw [Finset.sum_filter]
          refine Finset.sum_congr rfl fun i _ => ?_
          dsimp [w', s']
          split_ifs with h
          · rfl
          · simp
        rw [h1]
        refine Finset.sum_bij (fun i hi => ⟨i.val, (Finset.mem_filter.mp hi).2⟩)
          (fun _ _ => Finset.mem_univ _)
          (fun i₁ _ i₂ _ h => Fin.ext (congrArg (fun j : Fin (Fintype.card ι) => j.val) h))
          (fun j _ => ⟨⟨j.val, lt_of_lt_of_le j.isLt hcard_le⟩,
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, j.isLt⟩, rfl⟩)
          (fun i hi => ?_)
        have hi' : i.val < Fintype.card ι := (Finset.mem_filter.mp hi).2
        simp only [w', s', dif_pos hi', hs]
      rw [hsum2, Equiv.sum_comp e (fun y : ι => w y • z y)]
  rw [← himg]
  exact hS.image hF

end MO296585H2

theorem body : H2 := by
  intro a ha huniq
  let K := convexHull ℝ (range a)
  have hcomp : IsCompact K := MO296585H2.isCompact_convexHull_range a ha.continuous
  have hconv : Convex ℝ K := convex_convexHull ℝ (range a)
  have hint : (interior K).Nonempty := MO296585H2.nonempty_interior_convexHull a ha huniq
  have hK : IsConvexBody K := ⟨hcomp, hconv, hint⟩
  refine ⟨hK, ?_⟩
  have hfr_sub : frontier K ⊆ range a := MO296585H2.frontier_subset_range a ha huniq hK
  refine Subset.antisymm ?_ hfr_sub
  rintro _ ⟨q, rfl⟩
  by_contra hnot
  obtain ⟨e⟩ := MO296585H2.radial_homeomorph hK
  have hex : ∀ u : Circle, ∃ s : Circle, a s = (e.symm u : Plane) :=
    fun u => hfr_sub (e.symm u).property
  choose g hg using hex
  have hg_cont : Continuous g := by
    rw [ha.continuous_iff]
    exact (continuous_subtype_val.comp e.symm.continuous).congr (fun u => (hg u).symm)
  have hg_inj : Function.Injective g := by
    intro u₁ u₂ h
    apply e.symm.injective
    apply Subtype.ext
    rw [← hg u₁, ← hg u₂, h]
  have hg_ne : ∀ u : Circle, g u ≠ q := by
    intro u hq
    apply hnot
    rw [← hq, hg u]
    exact (e.symm u).property
  let φ : Circle → ℝ := fun u =>
    ((g u * q⁻¹ : Circle) : ℂ).im / (1 - ((g u * q⁻¹ : Circle) : ℂ).re)
  have hφ_cont : Continuous φ := by
    have hmul : Continuous (fun u : Circle => ((g u * q⁻¹ : Circle) : ℂ)) :=
      continuous_subtype_val.comp (hg_cont.mul continuous_const)
    refine (Complex.continuous_im.comp hmul).div
      (continuous_const.sub (Complex.continuous_re.comp hmul)) ?_
    intro u h0
    let w : ℂ := (g u * q⁻¹ : Circle)
    have hw_norm : w.re ^ 2 + w.im ^ 2 = 1 := by
      have h := Complex.sq_norm w
      rw [MO296585H2.norm_circle, one_pow, Complex.normSq_apply] at h
      linarith [sq w.re, sq w.im]
    have hre : w.re = 1 := by linarith
    have him : w.im = 0 := by nlinarith
    have hw1 : g u * q⁻¹ = 1 := Subtype.ext (Complex.ext hre him)
    exact hg_ne u (mul_inv_eq_one.mp hw1)
  have hφ_inj : Function.Injective φ := fun u₁ u₂ heq =>
    hg_inj (MO296585H2.stereo_injective (hg_ne u₁) (hg_ne u₂) heq)
  exact MO296585H2.no_continuous_injective_circle_to_real φ hφ_cont hφ_inj


-- Source: https://github.com/lefttosolve2/open-math-agents/pull/201098 (via LTS Wiki)
-- Adapted to use alignment directly in place of Jordan disk containment.
private theorem bound_on_hull {a : Circle → Plane} {x : Plane}
    {ℓ : Plane →ₗ[ℝ] ℝ} (h : ∀ s, ℓ (a s) ≤ ℓ x) :
    ∀ y ∈ convexHull ℝ (range a), ℓ y ≤ ℓ x := by
  have hc : Convex ℝ (ℓ ⁻¹' Iic (ℓ x)) :=
    (convex_Iic _).is_linear_preimage ℓ.isLinear
  exact convexHull_min (by rintro _ ⟨s, rfl⟩; exact h s) hc

private theorem frontier_has_max {K : Set Plane} (hK : IsConvexBody K)
    {x : Plane} (hx : x ∈ frontier K) :
    ∃ ℓ : Plane →ₗ[ℝ] ℝ, ℓ ≠ 0 ∧ ∀ y ∈ K, ℓ y ≤ ℓ x := by
  have hnot := (show x ∉ interior K from (mem_sdiff _).mp hx |>.2)
  obtain ⟨ℓ, hl⟩ := geometric_hahn_banach_open_point hK.2.1.interior isOpen_interior hnot
  refine ⟨ℓ.toLinearMap, ?_, ?_⟩
  · obtain ⟨z, hz⟩ := hK.2.2
    intro hzero
    have hlt := hl z hz
    change ℓ.toLinearMap z < ℓ.toLinearMap x at hlt
    simp [hzero] at hlt
  · have hsub : interior K ⊆ ℓ ⁻¹' Iic (ℓ x) :=
      fun y hy => (hl y hy).le
    have hclosed : IsClosed (ℓ ⁻¹' Iic (ℓ x)) := isClosed_Iic.preimage ℓ.continuous
    have hlimit := closure_minimal hsub hclosed
    rw [hK.2.1.closure_interior_eq_closure_of_nonempty_interior hK.2.2,
      hK.1.isClosed.closure_eq] at hlimit
    exact hlimit

private theorem ordered_case (hbody : H2)
    {a b c : Circle → Plane} (ha : Topology.IsEmbedding a)
    (hb : Topology.IsEmbedding b) (hc : Topology.IsEmbedding c)
    (hdiag : ∀ s, a s + b s + c s = 0)
    (hunique : ∀ x y z, a x + b y + c z = 0 → x = y ∧ y = z)
    (align : Aligned a b) :
    ∃ A B C : Set Plane, IsConvexBody A ∧ IsConvexBody B ∧ IsConvexBody C ∧
      range a = frontier A ∧ range b = frontier B ∧ range c = frontier C ∧
      ∀ s, ∃ ℓ : Plane →ₗ[ℝ] ℝ, ℓ ≠ 0 ∧
        SupportsAt ℓ A (a s) ∧ SupportsAt ℓ B (b s) ∧ SupportsAt ℓ C (c s) := by
  have haMax : ∀ ℓ : Plane →ₗ[ℝ] ℝ, ∃ i, ∀ s, ℓ (a s) ≤ ℓ (a i) := by
    intro ℓ
    obtain ⟨i, -, hi⟩ := isCompact_univ.exists_isMaxOn
      (univ_nonempty : (univ : Set Circle).Nonempty)
      (ℓ.continuous_of_finiteDimensional.comp ha.continuous).continuousOn
    exact ⟨i, fun s => hi (mem_univ s)⟩
  have hbMax : ∀ ℓ : Plane →ₗ[ℝ] ℝ, ∃ i, ∀ s, ℓ (b s) ≤ ℓ (b i) := by
    intro ℓ
    obtain ⟨i, -, hi⟩ := isCompact_univ.exists_isMaxOn
      (univ_nonempty : (univ : Set Circle).Nonempty)
      (ℓ.continuous_of_finiteDimensional.comp hb.continuous).continuousOn
    exact ⟨i, fun s => hi (mem_univ s)⟩
  have hau (ℓ : Plane →ₗ[ℝ] ℝ) (hℓ : ℓ ≠ 0) (i j : Circle)
      (hi : ∀ s, ℓ (a s) ≤ ℓ (a i)) (hj : ∀ s, ℓ (a s) ≤ ℓ (a j)) : i = j := by
    obtain ⟨k, hk⟩ := hbMax ℓ
    exact (align ℓ hℓ i k hi hk).trans (align ℓ hℓ j k hj hk).symm
  have hbu (ℓ : Plane →ₗ[ℝ] ℝ) (hℓ : ℓ ≠ 0) (i j : Circle)
      (hi : ∀ s, ℓ (b s) ≤ ℓ (b i)) (hj : ∀ s, ℓ (b s) ≤ ℓ (b j)) : i = j := by
    obtain ⟨k, hk⟩ := haMax ℓ
    exact (align ℓ hℓ k i hk hi).symm.trans (align ℓ hℓ k j hk hj)
  have hcVal (ℓ : Plane →ₗ[ℝ] ℝ) (s : Circle) :
      ℓ (c s) = -(ℓ (a s) + ℓ (b s)) := by
    have h := congrArg ℓ (hdiag s)
    simp only [map_add, map_zero] at h
    linarith
  have hcOpp (ℓ : Plane →ₗ[ℝ] ℝ) (s : Circle) :
      ℓ (c s) = (-ℓ) (a s) + (-ℓ) (b s) := by
    rw [hcVal]; simp; ring
  have hcu (ℓ : Plane →ₗ[ℝ] ℝ) (hℓ : ℓ ≠ 0) (i j : Circle)
      (hi : ∀ s, ℓ (c s) ≤ ℓ (c i)) (hj : ∀ s, ℓ (c s) ≤ ℓ (c j)) : i = j := by
    have hn : -ℓ ≠ 0 := neg_ne_zero.mpr hℓ
    obtain ⟨k, hk⟩ := haMax (-ℓ)
    obtain ⟨l, hl⟩ := hbMax (-ℓ)
    have he := align (-ℓ) hn k l hk hl
    subst l
    have hAt (u : Circle) (hu : ∀ s, ℓ (c s) ≤ ℓ (c u)) : u = k := by
      apply hau (-ℓ) hn _ _ _ hk
      intro s
      have hsum := hu k
      rw [hcOpp, hcOpp] at hsum
      linarith [hk s, hl u]
    exact (hAt i hi).trans (hAt j hj).symm
  obtain ⟨hA, hfA⟩ := hbody a ha hau
  obtain ⟨hB, hfB⟩ := hbody b hb hbu
  obtain ⟨hC, hfC⟩ := hbody c hc hcu
  refine ⟨_, _, _, hA, hB, hC, hfA, hfB, hfC, fun s => ?_⟩
  obtain ⟨ℓ, hℓ, hsa⟩ := frontier_has_max hA (hfA ▸ mem_range_self s)
  have hsa' : ∀ t, ℓ (a t) ≤ ℓ (a s) :=
    fun t => hsa _ (subset_convexHull _ _ (mem_range_self t))
  obtain ⟨j, hj⟩ := hbMax ℓ
  have hs_eq := align ℓ hℓ s j hsa' hj
  subst j
  have hsc : ∀ t, (-ℓ) (c t) ≤ (-ℓ) (c s) := by
    intro t
    simp only [LinearMap.neg_apply]
    rw [hcVal, hcVal]
    simpa only [neg_neg] using add_le_add (hsa' t) (hj t)
  refine ⟨ℓ, hℓ, ⟨subset_convexHull _ _ (mem_range_self s), Or.inl hsa⟩,
    ⟨subset_convexHull _ _ (mem_range_self s), Or.inl (bound_on_hull hj)⟩,
    ⟨subset_convexHull _ _ (mem_range_self s), Or.inr ?_⟩⟩
  intro y hy
  have h := bound_on_hull hsc y hy
  simpa only [LinearMap.neg_apply, neg_le_neg_iff] using h


end Contact

open Contact

theorem oma_root_main_mo_296585 : type_of% @OMA.S_mo_296585.main := by
  have hbody := Contact.body
  intro γ δ hγ hδ htouch
  let c : Circle → Plane := fun s => δ s - γ s
  have hdiag (s : Circle) : γ s + (-δ s) + c s = 0 := by
    dsimp [c]
    abel
  have hunique (x y z : Circle) (h : γ x + (-δ y) + c z = 0) : x = y ∧ y = z := by
    have he : γ x - γ z + δ z = δ y := by
      dsimp [c] at h
      linear_combination (norm := abel) h
    have hm : δ y ∈ range (fun t => γ t - γ z + δ z) ∩ range δ :=
      ⟨⟨x, he⟩, mem_range_self y⟩
    rw [htouch z, mem_singleton_iff] at hm
    have hy := hδ.injective hm
    subst y
    exact ⟨hγ.injective (by linear_combination (norm := abel) he), rfl⟩
  have hc : Topology.IsEmbedding c := by
    refine ((hδ.continuous.sub hγ.continuous).isClosedEmbedding ?_).isEmbedding
    intro i j hij
    change c i = c j at hij
    exact (hunique i i j (by rw [← hij]; exact hdiag i)).2
  have hb : Topology.IsEmbedding (fun s => -δ s) :=
    (Homeomorph.neg Plane).isEmbedding.comp hδ
  obtain ⟨G, B, hG, hB, hfG, hfB, hsupports⟩ :
      ∃ G B : Set Plane, IsConvexBody G ∧ IsConvexBody B ∧
        range γ = frontier G ∧ range (fun s => -δ s) = frontier B ∧
        ∀ s, ∃ ℓ : Plane →ₗ[ℝ] ℝ, ℓ ≠ 0 ∧
          SupportsAt ℓ G (γ s) ∧ SupportsAt ℓ B (-δ s) := by
    rcases Contact.alignment γ (fun s => -δ s) c hγ hb hc hdiag hunique with h | h | h
    · obtain ⟨G, B, _, hG, hB, _, hfG, hfB, _, hs⟩ :=
        ordered_case hbody hγ hb hc hdiag hunique h
      exact ⟨G, B, hG, hB, hfG, hfB, fun s => by
        obtain ⟨ℓ, hℓ, hsg, hsb, _⟩ := hs s
        exact ⟨ℓ, hℓ, hsg, hsb⟩⟩
    · have hd (s : Circle) : -δ s + c s + γ s = 0 := by
        linear_combination (norm := abel) hdiag s
      have hu (x y z : Circle) (he : -δ x + c y + γ z = 0) : x = y ∧ y = z := by
        obtain ⟨h₁, h₂⟩ := hunique z x y (by linear_combination (norm := abel) he)
        exact ⟨h₂, h₂.symm.trans h₁.symm⟩
      obtain ⟨B, _, G, hB, _, hG, hfB, _, hfG, hs⟩ :=
        ordered_case hbody hb hc hγ hd hu h
      exact ⟨G, B, hG, hB, hfG, hfB, fun s => by
        obtain ⟨ℓ, hℓ, hsb, _, hsg⟩ := hs s
        exact ⟨ℓ, hℓ, hsg, hsb⟩⟩
    · have hd (s : Circle) : c s + γ s + (-δ s) = 0 := by
        linear_combination (norm := abel) hdiag s
      have hu (x y z : Circle) (he : c x + γ y + (-δ z) = 0) : x = y ∧ y = z := by
        obtain ⟨h₁, h₂⟩ := hunique y z x (by linear_combination (norm := abel) he)
        exact ⟨h₂.symm.trans h₁.symm, h₁⟩
      obtain ⟨_, G, B, _, hG, hB, _, hfG, hfB, hs⟩ :=
        ordered_case hbody hc hγ hb hd hu h
      exact ⟨G, B, hG, hB, hfG, hfB, fun s => by
        obtain ⟨ℓ, hℓ, _, hsg, hsb⟩ := hs s
        exact ⟨ℓ, hℓ, hsg, hsb⟩⟩
  refine ⟨G, -B, hG, ⟨hB.1.neg, hB.2.1.neg, ?_⟩, hfG, ?_, ?_⟩
  · have h := (Homeomorph.neg Plane).image_interior B
    change (fun x => -x) '' interior B = interior ((fun x => -x) '' B) at h
    rw [Set.image_neg_eq_neg, Set.image_neg_eq_neg] at h
    rw [← h]
    exact hB.2.2.neg
  · have hfront := (Homeomorph.neg Plane).image_frontier B
    change (fun x => -x) '' frontier B = frontier ((fun x => -x) '' B) at hfront
    rw [Set.image_neg_eq_neg, Set.image_neg_eq_neg] at hfront
    rw [← hfront, ← hfB]
    ext x
    change (∃ s, δ s = x) ↔ ∃ s, -δ s = -x
    simp
  · intro s
    obtain ⟨ℓ, hℓ, hAtG, hAtB⟩ := hsupports s
    refine ⟨ℓ, hℓ, hAtG, hAtB.1, ?_⟩
    rcases hAtB.2 with hlo | hhi
    · right
      intro y hy
      simpa using hlo (-y) hy
    · left
      intro y hy
      simpa using hhi (-y) hy

-- Step tail for H1 of mo-296585.R1 (the "Jordan disk containment"), derived from the root's own lemmas.
-- `Contact.alignment` (root) says that for three matched embedded curves a + b + c = 0 with unique
-- contact, one cyclic pair is `Contact.Aligned`: every nonzero functional is maximized at the same
-- parameter on both curves. For an aligned pair (a, b) take K = convexHull (range (-c)):
-- * since -c s = a s + b s, a maximizer of ℓ on -c maximizes ℓ on a (alignment), so maximizers on -c
--   are unique, and `Contact.body` (root) makes K a convex body (compact) with frontier K = range (-c);
-- * range a + range b ⊆ K: otherwise Hahn-Banach separates a i + b j from the closed convex K by some f
--   with f < u on K < f (a i + b j); at the common maximizer k of f on a and b,
--   f (a i) + f (b j) ≤ f (a k) + f (b k) = f (-c k) < u, a contradiction.
namespace MO296585R1H1

open OMA.S_mo_296585 Set
open scoped Pointwise

theorem r1h1_exists_max {a : Circle → Plane} (ha : Continuous a) (ℓ : Plane →ₗ[ℝ] ℝ) :
    ∃ i, ∀ s, ℓ (a s) ≤ ℓ (a i) := by
  obtain ⟨i, -, hi⟩ := isCompact_univ.exists_isMaxOn
    (univ_nonempty : (univ : Set Circle).Nonempty)
    (ℓ.continuous_of_finiteDimensional.comp ha).continuousOn
  exact ⟨i, fun s => hi (mem_univ s)⟩

theorem r1h1_neg_val {a b c : Circle → Plane} (hd : ∀ s, a s + b s + c s = 0)
    (ℓ : Plane →ₗ[ℝ] ℝ) (s : Circle) : ℓ (-c s) = ℓ (a s) + ℓ (b s) := by
  first
    | rw [← eq_neg_of_add_eq_zero_left (hd s), map_add]
    | (have h := congrArg ℓ (hd s)
       simp only [map_add, map_zero, map_neg] at h ⊢
       linarith)

theorem r1h1_neg_unique {a b c : Circle → Plane} (ha : Continuous a) (hb : Continuous b)
    (hd : ∀ s, a s + b s + c s = 0) (al : Contact.Aligned a b) :
    ∀ ℓ : Plane →ₗ[ℝ] ℝ, ℓ ≠ 0 → ∀ i j : Circle, (∀ s, ℓ (-c s) ≤ ℓ (-c i)) →
      (∀ s, ℓ (-c s) ≤ ℓ (-c j)) → i = j := by
  intro ℓ hℓ i j hi hj
  obtain ⟨k, hk⟩ := r1h1_exists_max ha ℓ
  obtain ⟨m, hm⟩ := r1h1_exists_max hb ℓ
  have hkm : k = m := al ℓ hℓ k m hk hm
  rw [← hkm] at hm
  have hAt : ∀ u : Circle, (∀ s, ℓ (-c s) ≤ ℓ (-c u)) → u = k := by
    intro u hu
    refine al ℓ hℓ u k ?_ hm
    intro s
    have h1 : ℓ (-c k) ≤ ℓ (-c u) := hu k
    rw [r1h1_neg_val hd ℓ k, r1h1_neg_val hd ℓ u] at h1
    linarith [hk s, hm u]
  exact (hAt i hi).trans (hAt j hj).symm

theorem r1h1_sum_le {a b c : Circle → Plane} (ha : Continuous a) (hb : Continuous b)
    (hd : ∀ s, a s + b s + c s = 0) (al : Contact.Aligned a b)
    (ℓ : Plane →ₗ[ℝ] ℝ) (i j : Circle) : ∃ k, ℓ (a i) + ℓ (b j) ≤ ℓ (-c k) := by
  by_cases hℓ : ℓ = 0
  · refine ⟨i, ?_⟩
    subst hℓ
    first
      | simp
      | (simp only [LinearMap.zero_apply, add_zero]; exact le_refl 0)
  obtain ⟨k, hk⟩ := r1h1_exists_max ha ℓ
  obtain ⟨m, hm⟩ := r1h1_exists_max hb ℓ
  have hkm : k = m := al ℓ hℓ k m hk hm
  rw [← hkm] at hm
  refine ⟨k, ?_⟩
  rw [r1h1_neg_val hd ℓ k]
  linarith [hk i, hm j]

theorem r1h1_aligned_case {a b c : Circle → Plane} (ha : Continuous a) (hb : Continuous b)
    (hc : Topology.IsEmbedding c) (hd : ∀ s, a s + b s + c s = 0) (al : Contact.Aligned a b) :
    ∃ K : Set Plane, IsCompact K ∧ range a + range b ⊆ K ∧
      frontier K = range (fun s => -c s) := by
  have hnc : Topology.IsEmbedding (fun s => -c s) :=
    (Homeomorph.neg Plane).isEmbedding.comp hc
  obtain ⟨hK, hfr⟩ := Contact.body (fun s => -c s) hnc (r1h1_neg_unique ha hb hd al)
  refine ⟨convexHull ℝ (range (fun s => -c s)), hK.1, ?_, hfr.symm⟩
  intro z hz
  obtain ⟨x, hx, y, hy, hxy⟩ := Set.mem_add.mp hz
  obtain ⟨i, rfl⟩ := hx
  obtain ⟨j, rfl⟩ := hy
  subst hxy
  show a i + b j ∈ convexHull ℝ (range (fun s => -c s))
  by_contra hnot
  obtain ⟨f, u, hfK, hfx⟩ := geometric_hahn_banach_closed_point hK.2.1 hK.1.isClosed hnot
  obtain ⟨k, hk⟩ := r1h1_sum_le ha hb hd al f.toLinearMap i j
  have hmem : -c k ∈ convexHull ℝ (range (fun s => -c s)) :=
    subset_convexHull ℝ (range (fun s => -c s)) (mem_range_self (f := fun s => -c s) k)
  have h1 : f (-c k) < u := hfK (-c k) hmem
  have h2 : f (a i + b j) = f (a i) + f (b j) := map_add f (a i) (b j)
  have h3 : f (a i) + f (b j) ≤ f (-c k) := hk
  have h4 : f (a i + b j) ≤ f (-c k) := by rw [h2]; exact h3
  first
    | exact absurd (lt_trans (lt_of_lt_of_le hfx h4) h1) (lt_irrefl u)
    | linarith

end MO296585R1H1

theorem OMA.solution : OMA.R_mo_296585_R1.H1 := by
  intro a b c ha hb hc hd hu
  rcases Contact.alignment a b c ha hb hc hd hu with h | h | h
  · exact Or.inl (MO296585R1H1.r1h1_aligned_case ha.continuous hb.continuous hc hd h)
  · exact Or.inr (Or.inl (MO296585R1H1.r1h1_aligned_case hb.continuous hc.continuous ha
      (fun s => by rw [add_comm, ← add_assoc, hd]) h))
  · exact Or.inr (Or.inr (MO296585R1H1.r1h1_aligned_case hc.continuous ha.continuous hb
      (fun s => by rw [add_assoc, add_comm, hd]) h))
