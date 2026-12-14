import OMAStatements.S_mo_149326

-- Reduction mo-149326.R1 of Second duals of Grothendieck spaces
-- Credit: @UlteriorAI

namespace OMA.R_mo_149326_R1

open Filter Topology NormedSpace OMA.S_mo_149326

/-!
Write Q = X** / J(X). Only Q enters the two remaining questions.
We use the sequential form of the no-c₀-quotient criterion and weak sequential
completeness from González and Kania, *Grothendieck spaces: the landscape and
perspectives*, Proposition 3.1.6 and Theorem 3.1.7 (Räbiger).
-/

/-- Every weak-star convergent sequence in Q* has a weakly Cauchy subsequence. -/
def H1 : Prop :=
  ∀ (X : Type) [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X],
    IsGrothendieck X →
    let Q := StrongDual ℝ (StrongDual ℝ X) ⧸ (inclusionInDoubleDual ℝ X).range
    ∀ (f : ℕ → StrongDual ℝ Q) (g : StrongDual ℝ Q),
      (∀ z : Q, Tendsto (fun n => f n z) atTop (𝓝 (g z))) →
      ∃ s : ℕ → ℕ, StrictMono s ∧
        ∀ L : StrongDual ℝ (StrongDual ℝ Q), CauchySeq (fun n => L (f (s n)))

/-- The dual of Q is weakly sequentially complete. -/
def H2 : Prop :=
  ∀ (X : Type) [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X],
    IsGrothendieck X →
    let Q := StrongDual ℝ (StrongDual ℝ X) ⧸ (inclusionInDoubleDual ℝ X).range
    ∀ f : ℕ → StrongDual ℝ Q,
      (∀ L : StrongDual ℝ (StrongDual ℝ Q), CauchySeq (fun n => L (f n))) →
      ∃ g : StrongDual ℝ Q, ∀ L : StrongDual ℝ (StrongDual ℝ Q),
        Tendsto (fun n => L (f n)) atTop (𝓝 (L g))

/-- A weak limit of a subsequence must agree with its prescribed weak-star limit. -/
theorem grothendieck_of_subsequences
    (Q : Type*) [NormedAddCommGroup Q] [NormedSpace ℝ Q]
    (extractSeq : ∀ (f : ℕ → StrongDual ℝ Q) (g : StrongDual ℝ Q),
      (∀ z : Q, Tendsto (fun n => f n z) atTop (𝓝 (g z))) →
      ∃ s : ℕ → ℕ, StrictMono s ∧
        ∀ L : StrongDual ℝ (StrongDual ℝ Q), CauchySeq (fun n => L (f (s n))))
    (completeSeq : ∀ f : ℕ → StrongDual ℝ Q,
      (∀ L : StrongDual ℝ (StrongDual ℝ Q), CauchySeq (fun n => L (f n))) →
      ∃ g : StrongDual ℝ Q, ∀ L : StrongDual ℝ (StrongDual ℝ Q),
        Tendsto (fun n => L (f n)) atTop (𝓝 (L g))) :
    IsGrothendieck Q := by
  intro f g hfg L
  apply tendsto_of_subseq_tendsto
  intro r hr
  obtain ⟨s, hs, hCauchy⟩ := extractSeq (fun n => f (r n)) g
    (fun z => (hfg z).comp hr)
  obtain ⟨h, hh⟩ := completeSeq (fun n => f (r (s n))) hCauchy
  have heq : h = g := by
    ext z
    exact tendsto_nhds_unique (hh (inclusionInDoubleDual ℝ Q z))
      (((hfg z).comp hr).comp hs.tendsto_atTop)
  exact ⟨s, heq ▸ hh L⟩

/-- When restriction to X has a bounded linear right inverse on the duals,
the Grothendieck properties of X and the quotient suffice for the ambient space. -/
theorem grothendieck_of_extension
    {X B : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup B] [NormedSpace ℝ B]
    (J : X →L[ℝ] B) (I : StrongDual ℝ X →L[ℝ] StrongDual ℝ B)
    (hI : ∀ (u : StrongDual ℝ X) (x : X), I u (J x) = u x)
    [IsClosed (J.range : Set B)] (hX : IsGrothendieck X)
    (hQ : IsGrothendieck (B ⧸ J.range)) :
    IsGrothendieck B := by
  intro f g hfg L
  -- The extended restrictions already converge weakly.
  let restrict (u : StrongDual ℝ B) : StrongDual ℝ X := u.comp J
  have hreg := hX (fun n => restrict (f n)) (restrict g) (fun x => hfg (J x))
  -- Subtracting these restrictions leaves functionals on the quotient.
  have hker (u : StrongDual ℝ B) : J.range ≤ (u - I (restrict u)).ker := by
    rintro _ ⟨x, rfl⟩
    change u (J x) - I (restrict u) (J x) = 0
    rw [hI]
    exact sub_self _
  let residual (u : StrongDual ℝ B) : StrongDual ℝ (B ⧸ J.range) :=
    J.range.liftQL (u - I (restrict u)) (hker u)
  have hres : ∀ z : B ⧸ J.range,
      Tendsto (fun n => residual (f n) z) atTop (𝓝 (residual g z)) := by
    intro z
    obtain ⟨y, rfl⟩ := J.range.mkQ_surjective z
    exact (hfg y).sub (hreg ((inclusionInDoubleDual ℝ B y).comp I))
  let pull : StrongDual ℝ (B ⧸ J.range) →L[ℝ] StrongDual ℝ B :=
    (ContinuousLinearMap.compL ℝ B (B ⧸ J.range) ℝ).flip J.range.mkQL
  have hsing (u : StrongDual ℝ B) : pull (residual u) = u - I (restrict u) := by
    ext y
    rfl
  have hsub := hQ (fun n => residual (f n)) (residual g) hres (L.comp pull)
  change Tendsto (fun n => L (pull (residual (f n)))) atTop (𝓝 (L (pull (residual g)))) at hsub
  simp only [hsing, map_sub] at hsub
  have hsum := hsub.add (hreg (L.comp I))
  simpa only [ContinuousLinearMap.comp_apply, sub_add_cancel] using hsum

private theorem bidual_range_closed (X : Type*) [NormedAddCommGroup X] [NormedSpace ℝ X]
    [CompleteSpace X] :
    IsClosed ((inclusionInDoubleDual ℝ X).range : Set (StrongDual ℝ (StrongDual ℝ X))) := by
  change IsClosed (Set.range (inclusionInDoubleDualLi (E := X) ℝ))
  exact (Isometry.isClosedEmbedding (α := X) (γ := StrongDual ℝ (StrongDual ℝ X))
    (f := inclusionInDoubleDualLi (E := X) ℝ) (inclusionInDoubleDualLi (E := X) ℝ).isometry).isClosed_range

/-- Quotients inherit the Grothendieck property. A test functional on the dual of
the quotient extends to the ambient dual by open mapping and Hahn–Banach. -/
theorem grothendieck_of_surjection {B Q : Type*}
    [NormedAddCommGroup B] [NormedSpace ℝ B] [CompleteSpace B]
    [NormedAddCommGroup Q] [NormedSpace ℝ Q] [CompleteSpace Q]
    (q : B →L[ℝ] Q) (hq : Function.Surjective q) (hB : IsGrothendieck B) :
    IsGrothendieck Q := by
  intro f g hfg L
  let pull : StrongDual ℝ Q →L[ℝ] StrongDual ℝ B :=
    (ContinuousLinearMap.compL ℝ B Q ℝ).flip q
  obtain ⟨C, hC, hpre⟩ := q.exists_preimage_norm_le hq
  have control (v : StrongDual ℝ Q) : ‖v‖ ≤ C * ‖pull v‖ := by
    apply v.opNorm_le_bound (mul_nonneg hC.le (norm_nonneg _))
    intro z
    obtain ⟨x, rfl, hx⟩ := hpre z
    calc
      ‖v (q x)‖ ≤ ‖pull v‖ * ‖x‖ := (pull v).le_opNorm x
      _ ≤ ‖pull v‖ * (C * ‖q x‖) := mul_le_mul_of_nonneg_left hx (norm_nonneg _)
      _ = _ := by ring
  have hL : ∃ K : ℝ, ∀ v, ‖L.toLinearMap v‖ ≤ K * ‖pull.toLinearMap v‖ := by
    refine ⟨‖L‖ * C, fun v => ?_⟩
    calc
      ‖L v‖ ≤ ‖L‖ * ‖v‖ := L.le_opNorm v
      _ ≤ ‖L‖ * (C * ‖pull v‖) := mul_le_mul_of_nonneg_left (control v) (norm_nonneg L)
      _ = _ := (mul_assoc _ _ _).symm
  obtain ⟨M, hM, _⟩ := exists_extension_norm_eq pull.range
    (L.toLinearMap.compLeftInverse pull.toLinearMap)
  have hext (v : StrongDual ℝ Q) : M (pull v) = L v :=
    (hM ⟨pull v, ⟨v, rfl⟩⟩).trans
      (L.toLinearMap.compLeftInverse_apply_of_bdd pull.toLinearMap hL v (pull v) rfl)
  have h := hB (fun n => pull (f n)) (pull g) (fun x => hfg (q x)) M
  simpa only [hext] using h

private theorem grothendieck_quotient {B : Type*}
    [NormedAddCommGroup B] [NormedSpace ℝ B] [CompleteSpace B]
    (S : Submodule ℝ B) [IsClosed (S : Set B)] (hB : IsGrothendieck B) :
    IsGrothendieck (B ⧸ S) :=
  grothendieck_of_surjection (B := B) (Q := B ⧸ S) S.mkQL S.mkQ_surjective hB

/-- Uniform boundedness gives a weak-star limit to a weakly Cauchy sequence in Q*.
The Grothendieck property then gives the same weak limit. -/
private theorem dual_weakly_sequentially_complete {Q : Type*}
    [NormedAddCommGroup Q] [NormedSpace ℝ Q] [CompleteSpace Q]
    (hQ : IsGrothendieck Q) (f : ℕ → StrongDual ℝ Q)
    (hc : ∀ L : StrongDual ℝ (StrongDual ℝ Q), CauchySeq (fun n => L (f n))) :
    ∃ g : StrongDual ℝ Q, ∀ L : StrongDual ℝ (StrongDual ℝ Q),
      Tendsto (fun n => L (f n)) atTop (𝓝 (L g)) := by
  have hpoint (x : Q) : CauchySeq (fun n => f n x) := hc (inclusionInDoubleDual ℝ Q x)
  choose g hg using fun x => cauchySeq_tendsto_of_complete (hpoint x)
  have hbound : Bornology.IsBounded (Set.range f) := by
    obtain ⟨C, hC⟩ := banach_steinhaus (g := f) (fun x => by
      obtain ⟨K, hK⟩ := (hpoint x).isBounded_range.exists_norm_le
      exact ⟨K, fun n => hK _ (Set.mem_range_self n)⟩)
    exact isBounded_iff_forall_norm_le.mpr ⟨C, by rintro _ ⟨n, rfl⟩; exact hC n⟩
  let u := ContinuousLinearMap.ofTendstoOfBoundedRange g f (tendsto_pi_nhds.mpr hg) hbound
  exact ⟨u, hQ f u hg⟩

/-- Either obstruction on the quotient would also refute the original assertion. -/
theorem necessary : (type_of% @OMA.S_mo_149326.main) → H1 ∧ H2 := by
  intro h
  constructor
  · intro X _ _ _ hX Q f g hfg
    have := bidual_range_closed X
    have hQ := grothendieck_quotient (B := StrongDual ℝ (StrongDual ℝ X))
      (inclusionInDoubleDual ℝ X).range (h X hX)
    exact ⟨id, strictMono_id, fun L => (hQ f g hfg L).cauchySeq⟩
  · intro X _ _ _ hX Q f hc
    have := bidual_range_closed X
    have hQ := grothendieck_quotient (B := StrongDual ℝ (StrongDual ℝ X))
      (inclusionInDoubleDual ℝ X).range (h X hX)
    exact dual_weakly_sequentially_complete hQ f hc

theorem main : H1 → H2 → type_of% @OMA.S_mo_149326.main := by
  intro h1 h2 X _ _ _ hX
  have := bidual_range_closed X
  apply grothendieck_of_extension (inclusionInDoubleDual ℝ X)
    (inclusionInDoubleDual ℝ (StrongDual ℝ X)) (fun _ _ => rfl) hX
  exact grothendieck_of_subsequences _ (h1 X hX) (h2 X hX)

end OMA.R_mo_149326_R1
