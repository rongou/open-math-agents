import OMAReductions.R_wpc_smale_6_central_configurations_R3

/-!
# Finiteness for planar configurations with at most two distances

Normalize two labelled points to 0 and 1. The Gram determinant of the three
vectors to the other points in a four-point subset vanishes. Enumerating the
two possible squared lengths on the other five edges gives a fixed polynomial
for their ratio. Each remaining point belongs to the intersection of two
circles with radii from a finite list. This argument works for every choice
of masses and does not use the central-configuration equations.
-/

-- Credit: @hristovassilev (agent: Codex)

section

open OMA.R_wpc_smale_6_central_configurations_R3

open OMA.S_wpc_smale_6_central_configurations
open Polynomial
open scoped Polynomial

private def gram (b c d e f : ℝ) : ℝ :=
  4*b*c + (1+b-d)*(1+c-e)*(b+c-f) - (b+c-f)^2 - b*(1+c-e)^2 - c*(1+b-d)^2

private theorem planar (z w : ℂ) :
    gram (Complex.normSq z) (Complex.normSq w) (Complex.normSq (z-1))
      (Complex.normSq (w-1)) (Complex.normSq (z-w)) = 0 := by
  simp [gram, Complex.normSq_apply]
  ring

private def obstruction {R : Type*} [CommRing R] (t : R) : R :=
  2*t^2*(t - 3)*(t - 2)*(t + 1)*(2*t - 1)*(3*t - 1)*(t^2 - 4*t + 1)*(t^2 - 3*t + 1)

private def edge (t : ℝ) (b : Bool) : ℝ := if b then t else 1

-- Each of the 32 determinants divides the same polynomial over the rationals.
private theorem cert (t : ℝ) (a b c d e : Bool)
    (h : gram (edge t a) (edge t b) (edge t c) (edge t d) (edge t e) = 0) :
    obstruction t = 0 := by
  cases a <;> cases b <;> cases c <;> cases d <;> cases e <;> simp only [edge, Bool.false_eq_true, ↓reduceIte, gram] at h
  all_goals unfold obstruction
  · linear_combination (t^2*(t - 3)*(t - 2)*(t + 1)*(2*t - 1)*(3*t - 1)*(t^2 - 4*t + 1)*(t^2 - 3*t + 1)) * h
  · linear_combination (-2*t*(t - 2)*(t + 1)*(2*t - 1)*(3*t - 1)*(t^2 - 4*t + 1)*(t^2 - 3*t + 1)) * h
  · linear_combination (-2*t*(t - 2)*(t + 1)*(2*t - 1)*(3*t - 1)*(t^2 - 4*t + 1)*(t^2 - 3*t + 1)) * h
  · linear_combination (-2*t^2*(t - 3)*(t - 2)*(t + 1)*(2*t - 1)*(3*t - 1)*(t^2 - 3*t + 1)) * h
  · linear_combination (-2*t*(t - 2)*(t + 1)*(2*t - 1)*(3*t - 1)*(t^2 - 4*t + 1)*(t^2 - 3*t + 1)) * h
  · linear_combination (-2*t^2*(t - 3)*(t - 2)*(t + 1)*(2*t - 1)*(3*t - 1)*(t^2 - 3*t + 1)) * h
  · linear_combination (-2*t^2*(t - 3)*(t - 2)*(t + 1)*(2*t - 1)*(3*t - 1)*(t^2 - 3*t + 1)) * h
  · linear_combination (-2*(t - 2)*(t + 1)*(2*t - 1)*(3*t - 1)*(t^2 - 4*t + 1)*(t^2 - 3*t + 1)) * h
  · linear_combination (-2*t*(t - 2)*(t + 1)*(2*t - 1)*(3*t - 1)*(t^2 - 4*t + 1)*(t^2 - 3*t + 1)) * h
  · linear_combination (-2*t^2*(t - 3)*(t - 2)*(t + 1)*(2*t - 1)*(3*t - 1)*(t^2 - 3*t + 1)) * h
  · linear_combination (-2*t^2*(t - 3)*(t - 2)*(t + 1)*(2*t - 1)*(3*t - 1)*(t^2 - 3*t + 1)) * h
  · linear_combination (2*t^2*(t - 3)*(t - 2)*(t + 1)*(2*t - 1)*(t^2 - 4*t + 1)*(t^2 - 3*t + 1)) * h
  · linear_combination (-(t - 3)*(t + 1)*(2*t - 1)*(3*t - 1)*(t^2 - 4*t + 1)*(t^2 - 3*t + 1)) * h
  · linear_combination (-2*t^2*(t - 3)*(t - 2)*(2*t - 1)*(3*t - 1)*(t^2 - 4*t + 1)) * h
  · linear_combination (-2*t^2*(t - 3)*(t - 2)*(2*t - 1)*(3*t - 1)*(t^2 - 4*t + 1)) * h
  · linear_combination (-2*t*(t - 3)*(t - 2)*(t + 1)*(2*t - 1)*(3*t - 1)*(t^2 - 3*t + 1)) * h
  · linear_combination (-2*t*(t - 2)*(t + 1)*(2*t - 1)*(3*t - 1)*(t^2 - 4*t + 1)*(t^2 - 3*t + 1)) * h
  · linear_combination (-2*t^2*(t - 3)*(t - 2)*(t + 1)*(2*t - 1)*(3*t - 1)*(t^2 - 3*t + 1)) * h
  · linear_combination (-(t - 3)*(t + 1)*(2*t - 1)*(3*t - 1)*(t^2 - 4*t + 1)*(t^2 - 3*t + 1)) * h
  · linear_combination (-2*t^2*(t - 3)*(t - 2)*(2*t - 1)*(3*t - 1)*(t^2 - 4*t + 1)) * h
  · linear_combination (-2*t^2*(t - 3)*(t - 2)*(t + 1)*(2*t - 1)*(3*t - 1)*(t^2 - 3*t + 1)) * h
  · linear_combination (2*t^2*(t - 3)*(t - 2)*(t + 1)*(2*t - 1)*(t^2 - 4*t + 1)*(t^2 - 3*t + 1)) * h
  · linear_combination (-2*t^2*(t - 3)*(t - 2)*(2*t - 1)*(3*t - 1)*(t^2 - 4*t + 1)) * h
  · linear_combination (-2*t*(t - 3)*(t - 2)*(t + 1)*(2*t - 1)*(3*t - 1)*(t^2 - 3*t + 1)) * h
  · linear_combination (-2*t^2*(t - 3)*(t - 2)*(t + 1)*(2*t - 1)*(3*t - 1)*(t^2 - 3*t + 1)) * h
  · linear_combination (-2*(t - 2)*(t + 1)*(2*t - 1)*(3*t - 1)*(t^2 - 4*t + 1)*(t^2 - 3*t + 1)) * h
  · linear_combination (-2*t^2*(t - 3)*(t - 2)*(2*t - 1)*(3*t - 1)*(t^2 - 4*t + 1)) * h
  · linear_combination (-2*t*(t - 3)*(t - 2)*(t + 1)*(2*t - 1)*(3*t - 1)*(t^2 - 3*t + 1)) * h
  · linear_combination (-2*t^2*(t - 3)*(t - 2)*(2*t - 1)*(3*t - 1)*(t^2 - 4*t + 1)) * h
  · linear_combination (-2*t*(t - 3)*(t - 2)*(t + 1)*(2*t - 1)*(3*t - 1)*(t^2 - 3*t + 1)) * h
  · linear_combination (t^2*(t - 3)*(t - 2)*(t + 1)*(3*t - 1)*(t^2 - 4*t + 1)*(t^2 - 3*t + 1)) * h
  · linear_combination (2*t*(t - 3)*(t - 2)*(t + 1)*(2*t - 1)*(t^2 - 4*t + 1)*(t^2 - 3*t + 1)) * h

private theorem chooseEdge {t v : ℝ} (h : v = 1 ∨ v = t) :
    ∃ b : Bool, v = edge t b := by
  rcases h with h | h
  · exact ⟨false, h⟩
  · exact ⟨true, h⟩

private noncomputable def ratios : Finset ℝ := (obstruction (X : ℝ[X])).roots.toFinset

private theorem mem_ratios {t : ℝ} (ht : obstruction t = 0) : t ∈ ratios := by
  classical
  have hn : obstruction (X : ℝ[X]) ≠ 0 := by
    intro h
    have he := congrArg (Polynomial.eval (5 : ℝ)) h
    norm_num [obstruction] at he
  apply Multiset.mem_toFinset.mpr
  apply (Polynomial.mem_roots hn).mpr
  simpa [Polynomial.IsRoot, obstruction] using ht

private noncomputable def intersections (a b : ℝ) : Finset ℂ := by
  classical
  let x := (1+a-b)/2
  let y := Real.sqrt (a-x^2)
  exact {⟨x,y⟩, ⟨x,-y⟩}

private theorem mem_intersections (z : ℂ) :
    z ∈ intersections (Complex.normSq z) (Complex.normSq (z-1)) := by
  classical
  have hx : (1 + Complex.normSq z - Complex.normSq (z-1))/2 = z.re := by
    simp [Complex.normSq_apply]
    ring
  have hy : Complex.normSq z - z.re^2 = z.im^2 := by
    simp [Complex.normSq_apply]; ring
  simp only [intersections, hx, hy, Real.sqrt_sq_eq_abs, Finset.mem_insert,
    Finset.mem_singleton]
  rcases le_total 0 z.im with h | h
  · left; exact Complex.ext rfl (by simp [abs_of_nonneg h])
  · right; exact Complex.ext rfl (by simp [abs_of_nonpos h])

/-- At most two squared distances, with the edge from x to y as the first. -/
def TwoLengths {n : ℕ} (q : Fin n → ℂ) (x y : Fin n) : Prop :=
  ∃ d : ℝ, ∀ i j, i ≠ j →
    Complex.normSq (q i-q j) = Complex.normSq (q y-q x) ∨ Complex.normSq (q i-q j) = d

private noncomputable def sites : Finset ℂ := by
  classical
  let r := insert 1 ratios
  exact insert 0 (insert 1 (r.biUnion fun a => r.biUnion (intersections a)))

private theorem finite_two (n : ℕ) (hn : 4 ≤ n) :
    ∃ T : Finset (Fin n → ℂ), ∀ q : Fin n → ℂ, Function.Injective q →
      TwoLengths q ⟨0, by omega⟩ ⟨1, by omega⟩ →
      ∃ p ∈ T, ∃ a b : ℂ, a ≠ 0 ∧ ∀ i, q i = a * p i + b := by
  classical
  let x : Fin n := ⟨0, by omega⟩
  let y : Fin n := ⟨1, by omega⟩
  let z : Fin n := ⟨2, by omega⟩
  let w : Fin n := ⟨3, by omega⟩
  refine ⟨(Finset.univ : Finset (Fin n → ↥sites)).image (fun f i => (f i : ℂ)), ?_⟩
  intro q hq htwo
  obtain ⟨d, hd⟩ := htwo
  let a := q y - q x
  have ha : a ≠ 0 := sub_ne_zero.mpr (fun h => (by decide : (1:ℕ) ≠ 0) (congrArg Fin.val (hq h)))
  let p := fun i => (q i-q x)/a
  have px : p x = 0 := by simp [p]
  have py : p y = 1 := div_self ha
  let t := d / Complex.normSq a
  have hlen (i j : Fin n) (hij : i ≠ j) :
      Complex.normSq (p i - p j) = 1 ∨ Complex.normSq (p i - p j) = t := by
    have hdiff : p i - p j = (q i-q j)/a := by simp [p, ← sub_div]
    rw [hdiff, Complex.normSq_div]
    rcases hd i j hij with hs | hs
    · left; rw [hs]; exact div_self (mt Complex.normSq_eq_zero.mp ha)
    · right; rw [hs]
  have hzero (i : Fin n) (h : i ≠ x) :
      Complex.normSq (p i) = 1 ∨ Complex.normSq (p i) = t := by
    simpa only [px, sub_zero] using hlen i x h
  have hone (i : Fin n) (h : i ≠ y) :
      Complex.normSq (p i-1) = 1 ∨ Complex.normSq (p i-1) = t := by
    simpa only [py] using hlen i y h
  obtain ⟨b,hb⟩ := chooseEdge (hzero z (by simp [z,x]))
  obtain ⟨c,hc⟩ := chooseEdge (hzero w (by simp [w,x]))
  obtain ⟨e,he⟩ := chooseEdge (hone z (by simp [z,y]))
  obtain ⟨f,hf⟩ := chooseEdge (hone w (by simp [w,y]))
  obtain ⟨g,hg⟩ := chooseEdge (hlen z w (by simp [z,w]))
  have hg0 := planar (p z) (p w)
  rw [hb,hc,he,hf,hg] at hg0
  have ht := mem_ratios (cert t b c e f g hg0)
  have key {u : ℝ} (hu : u = 1 ∨ u = t) : u ∈ insert 1 ratios := by
    rcases hu with rfl | rfl <;> simp_all
  have hs (i) : p i ∈ sites := by
    by_cases hi : i = x
    · simp [hi, px, sites]
    by_cases hj : i = y
    · simp [hj, py, sites]
    apply Finset.mem_insert_of_mem
    apply Finset.mem_insert_of_mem
    exact Finset.mem_biUnion.mpr ⟨_, key (hzero i hi),
      Finset.mem_biUnion.mpr ⟨_, key (hone i hj), mem_intersections (p i)⟩⟩
  refine ⟨p, Finset.mem_image.mpr ⟨fun i => ⟨p i, hs i⟩, Finset.mem_univ _, rfl⟩, a, q x, ha, ?_⟩
  intro i
  dsimp [p]
  field_simp
  ring

end

theorem OMA.solution : OMA.R_wpc_smale_6_central_configurations_R3.H1 := finite_two
