import OMAStatements.S_mo_460882

/-!
# Bounded finite tests for MathOverflow 460882

Credit: @Deldor14. Inspired by the compact approximation and closed
grid arguments of @yuka30240 in desk notes #2485213 and #2485214.
Here each precision may use a different, unstructured finite set.
One compact fragment of the density set works for all these tests:
translate each test separately and average the number of hits.
-/
-- uses note #2485213
-- uses note #2485214
namespace OMA.R_mo_460882_R1
open OMA.S_mo_460882 MeasureTheory Metric

/-- A compact fragment survives a prescribed enlargement of its window,
with any fixed density loss. -/
def H1 : Prop :=
  ∀ X : Set P2, HasDensityHalf X → ∀ R t : ℝ, 0 < R → 0 < t → t < 1 / 2 →
    ∃ r : ℝ, ∃ C : Set P2, IsCompact C ∧ C ⊆ X ∩ ball 0 r ∧
      t * volume.real (ball (0 : P2) (r + R)) < volume.real C

/-- Arbitrarily accurate placements in a fixed compact set give an exact copy. -/
def H2 : Prop :=
  ∀ P : Finset P2, P.Nonempty → ∀ C : Set P2, IsCompact C →
    (∀ ε : ℝ, 0 < ε → ∃ f : P2 ≃ᵢ P2, ∀ p ∈ P, ∃ c ∈ C, dist (f p) c ≤ ε) →
      ∃ f : P2 ≃ᵢ P2, ∀ p ∈ P, f p ∈ C

/-- Remaining finite geometry question. Can bounded point sets force an
approximate pattern at every precision with a uniform gap below half? -/
def H3 : Prop :=
  ∃ P : Finset P2, P.card = 100 ∧ ∃ R t : ℝ, 0 < R ∧ 0 < t ∧ t < 1 / 2 ∧
    ∀ ε : ℝ, 0 < ε → ∃ F : Finset P2, F.Nonempty ∧
      (∀ a ∈ F, dist a 0 ≤ R) ∧ ∀ A : Finset P2, A ⊆ F →
        t * F.card < (A.card : ℝ) →
        ∃ f : P2 ≃ᵢ P2, ∀ p ∈ P, ∃ a ∈ A, dist (f p) a ≤ ε

theorem hits {C : Set P2} {r R t : ℝ} (hc : IsCompact C) (sub : C ⊆ ball 0 r)
    (h : t * volume.real (ball (0 : P2) (r+R)) < volume.real C)
    (F : Finset P2) (hf : F.Nonempty) (bound : ∀ a ∈ F, dist a 0 ≤ R) :
    ∃ v : P2, ∃ A : Finset P2, A ⊆ F ∧ t * F.card < (A.card : ℝ) ∧
      ∀ a ∈ A, v + a ∈ C := by
  classical
  let B := ball (0 : P2) (r + R)
  let S (a : P2) := (fun v => v + a) ⁻¹' C
  have sm (a : P2) : MeasurableSet (S a) :=
    hc.measurableSet.preimage (measurable_id.add_const a)
  have size (a : P2) : volume (S a) = volume C := measure_preimage_add_right volume a C
  have inside (a : P2) (ha : a ∈ F) : S a ⊆ B := by
    intro v hv
    have d : dist (v+a) 0 < r := mem_ball.mp (sub hv)
    have h₁ : dist v (v+a) ≤ R := by
      rw [dist_comm, dist_eq_norm, add_sub_cancel_left, ← dist_zero_right]
      exact bound a ha
    exact mem_ball.mpr (by linarith [dist_triangle v (v+a) 0])
  let g (a : P2) := (S a).indicator (1 : P2 → ℝ)
  have ig (a : P2) (_ : a ∈ F) : Integrable (g a) volume := by
    apply (integrable_indicator_iff (sm a)).mpr
    exact integrableOn_const ((size a).trans_ne hc.measure_lt_top.ne)
  have eq (a : P2) : (∫ v, g a v) = volume.real C := by
    rw [show g a = (S a).indicator (1 : P2 → ℝ) from rfl, integral_indicator_one (sm a),
      measureReal_def, size, measureReal_def]
  have ib : Integrable (B.indicator (1 : P2 → ℝ)) volume :=
    (integrable_indicator_iff measurableSet_ball).mpr (integrableOn_const measure_ball_lt_top.ne)
  by_contra fail
  have upper (v : P2) :
      ∑ a ∈ F, g a v ≤ t * F.card * B.indicator (1 : P2 → ℝ) v := by
    by_cases vB : v ∈ B
    · rw [Set.indicator_of_mem vB, Pi.one_apply, mul_one]
      have hsum : ∑ a ∈ F, g a v = ((F.filter (fun a => v ∈ S a)).card : ℝ) := by
        simp only [g, Set.indicator, Pi.one_apply, Finset.sum_boole]
      rw [hsum]
      exact le_of_not_gt fun hh => fail ⟨v, _, Finset.filter_subset _ _, hh,
        fun a ha => (Finset.mem_filter.mp ha).2⟩
    rw [Set.indicator_of_notMem vB, mul_zero]
    exact le_of_eq (Finset.sum_eq_zero fun a ha =>
      Set.indicator_of_notMem (fun hv => vB (inside a ha hv)) _)
  have hi := integral_mono (integrable_finsetSum F ig) (ib.const_mul (t * F.card)) upper
  rw [integral_finsetSum F ig, integral_const_mul, integral_indicator_one measurableSet_ball] at hi
  simp only [eq, Finset.sum_const, nsmul_eq_mul] at hi
  have hp : (0 : ℝ) < F.card := by exact_mod_cast hf.card_pos
  nlinarith [mul_lt_mul_of_pos_left h hp]

theorem main : H1 → H2 → H3 → type_of% @OMA.S_mo_460882.main := by
  intro fragment limit tests
  obtain ⟨P,hP,R,t,hR,ht,ht',cert⟩ := tests
  refine ⟨P,hP,fun X hX => ?_⟩
  obtain ⟨r,C,hc,sub,h⟩ := fragment X hX R t hR ht ht'
  have approx (ε : ℝ) (hε : 0 < ε) :
      ∃ f : P2 ≃ᵢ P2, ∀ p ∈ P, ∃ c ∈ C, dist (f p) c ≤ ε := by
    obtain ⟨F,hF,bound,force⟩ := cert ε hε
    obtain ⟨v,A,hA,large,hit⟩ := hits hc (fun _ hx => (sub hx).2) h F hF bound
    obtain ⟨f,hf⟩ := force A hA large
    refine ⟨f.trans (IsometryEquiv.addLeft v), fun p hp => ?_⟩
    obtain ⟨a,ha,hd⟩ := hf p hp
    exact ⟨v+a,hit a ha,by change dist (v+f p) (v+a) ≤ ε; rwa [dist_add_left]⟩
  obtain ⟨f,hf⟩ := limit P (Finset.card_pos.mp (by omega)) C hc approx
  exact ⟨f,fun p hp => (sub (hf p hp)).1⟩

end OMA.R_mo_460882_R1
