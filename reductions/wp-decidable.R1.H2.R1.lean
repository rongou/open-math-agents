import OMAReductions.R_wp_decidable_R1

-- Reduction wp-decidable.R1.H2.R1 of step wp-decidable.R1.H2
-- Credit: @Eloitor

namespace OMA.R_wp_decidable_R1_H2_R1

open FirstOrder OMA.S_wp_decidable Cardinal Polynomial

/-- A purely syntactic task. Compute codes for both prenex forms.
On malformed input it suffices to normalize some fixed sentence. -/
def H1 : Prop :=
  ∃ a b : ℕ → ℕ, Computable a ∧ Computable b ∧
    (∀ n, ∃ φ : Language.ring.Sentence,
      a n = sentenceCode φ.toPrenex ∧ b n = sentenceCode φ.not.toPrenex) ∧
    ∀ φ : Language.ring.Sentence, a (sentenceCode φ) = sentenceCode φ.toPrenex

/-- One-sided search on the prenex fragment over just one countable
algebraically closed constant field of countably infinite transcendence degree.
The search need have no specified behavior on other inputs. -/
def H2 : Prop :=
  ∃ (K : Type) (_ : Field K) (_ : CharZero K) (_ : IsAlgClosed K) (_ : Countable K),
    Algebra.trdeg ℚ K = ℵ₀ ∧
    letI := FirstOrder.Ring.compatibleRingOfRing (RatFunc K)
    ∃ p : ℕ → Prop, REPred p ∧ ∀ φ : Language.ring.Sentence, φ.IsPrenex →
      (p (sentenceCode φ) ↔ φ ∈ Language.ring.completeTheory (RatFunc K))

lemma decide_pair (p : ℕ → Prop) (a b : ℕ → ℕ) (hp : REPred p)
    (ha : Computable a) (hb : Computable b) (h : ∀ n, p (b n) ↔ ¬ p (a n)) :
    ComputablePred (fun n => p (a n)) := by
  apply ComputablePred.computable_iff_re_compl_re'.2
  have hre : REPred (fun n => p (b n)) := Partrec.comp hp hb
  exact ⟨Partrec.comp hp ha, hre.of_eq h⟩

/-- Close a countable set under countably many outputs per finite input. -/
lemma countable_hull (F : Finset ℂ → Set ℂ) (hF : ∀ s, (F s).Countable)
    (u : Set ℂ) (hu : u.Countable) :
    ∃ D : Set ℂ, D.Countable ∧ u ⊆ D ∧ ∀ s : Finset ℂ, ↑s ⊆ D → F s ⊆ D := by
  let step (A : Set ℂ) := A ∪ ⋃ s : Finset ℂ, ⋃ (_ : ↑s ⊆ A), F s
  let chain : ℕ → Set ℂ := Nat.rec u (fun _ A => step A)
  have hc : ∀ n, (chain n).Countable := by
    intro n
    induction n with
    | zero => exact hu
    | succ n ih =>
      have hs : {s : Finset ℂ | (s : Set ℂ) ⊆ chain n}.Countable :=
        ((Set.countable_ofPred_finite_subset ih).preimage
          (f := fun s : Finset ℂ => (s : Set ℂ)) Finset.coe_injective).mono
          (by
            intro s h
            exact And.intro s.finite_toSet h)
      exact ih.union (hs.biUnion (fun s _ => hF s))
  have hm : Monotone chain := monotone_nat_of_le_succ (fun _ => Set.subset_union_left)
  refine ⟨⋃ n, chain n, Set.countable_iUnion hc, Set.subset_iUnion chain 0, ?_⟩
  intro s hs
  obtain ⟨n, hn⟩ := hm.directed_le.exists_mem_subset_of_finset_subset_biUnion hs
  exact fun x hx => Set.mem_iUnion.mpr ⟨n+1, Or.inr (Set.mem_iUnion₂_of_mem hn hx)⟩

lemma rat_countable (K : Type) [Field K] [Countable K] : Countable (RatFunc K) := by
  have : Countable K[X] := mk_le_aleph0_iff.mp
    (Polynomial.cardinalMk_le_max.trans (max_le mk_le_aleph0 le_rfl))
  apply Function.Injective.countable (f := fun x : RatFunc K => (x.num, x.denom))
  intro x y he
  obtain ⟨hn, hd⟩ := Prod.mk.inj he
  rw [← RatFunc.num_div_denom x, hn, hd, RatFunc.num_div_denom]

/-- The image of coefficient extension consists exactly of fractions
that admit a presentation over the smaller field. -/
lemma frac_map {K L : Type} [Field K] [Field L] (i : K →+* L) :
    ∃ f : RatFunc K →+* RatFunc L, ∀ x, x ∈ Set.range f ↔
      ∃ p q : L[X], p ∈ lifts i ∧ q ∈ lifts i ∧
        algebraMap L[X] (RatFunc L) p / algebraMap L[X] (RatFunc L) q = x := by
  let g := Polynomial.mapRingHom i
  have hg : Function.Injective g := Polynomial.map_injective i i.injective
  let f := RatFunc.mapRingHom g (nonZeroDivisors_le_comap_nonZeroDivisors_of_injective g hg)
  have he (p q : K[X]) :
      f (algebraMap K[X] _ p / algebraMap K[X] _ q) =
      algebraMap L[X] _ (p.map i) / algebraMap L[X] _ (q.map i) := by
    unfold f
    rw [RatFunc.coe_mapRingHom_eq_coe_map, RatFunc.map_apply_div]
    rfl
  refine ⟨f, fun x => ⟨?_, ?_⟩⟩
  · rintro ⟨y, rfl⟩
    exact ⟨_, _, (mem_lifts _).2 ⟨y.num, rfl⟩, (mem_lifts _).2 ⟨y.denom, rfl⟩,
      (he y.num y.denom).symm.trans (congrArg f y.num_div_denom)⟩
  · rintro ⟨p, q, hp, hq, rfl⟩
    obtain ⟨p', rfl⟩ := (mem_lifts p).1 hp
    obtain ⟨q', rfl⟩ := (mem_lifts q).1 hq
    exact ⟨_, he p' q'⟩

lemma rat_iso {K L : Type} [Field K] [Field L] (i : K ≃+* L) :
    Nonempty (RatFunc K ≃+* RatFunc L) := by
  obtain ⟨f, hf⟩ := frac_map i.toRingHom
  refine ⟨RingEquiv.ofBijective f ⟨f.injective, fun x => (hf x).2 ?_⟩⟩
  exact ⟨x.num, x.denom, mem_lifts_of_surjective i.surjective _,
    mem_lifts_of_surjective i.surjective _, x.num_div_denom⟩

lemma lifts_subfield (K : IntermediateField ℚ ℂ) (p : ℂ[X]) :
    p ∈ lifts (algebraMap K ℂ) ↔ (p.coeffs : Set ℂ) ⊆ K := by
  rw [lifts_iff_coeffs_subset_range]
  have h : Set.range (algebraMap K ℂ) = (K : Set ℂ) := by
    ext x
    exact ⟨fun ⟨y, hy⟩ => by rw [← hy]; exact y.property, fun hx => ⟨⟨x, hx⟩, rfl⟩⟩
  rw [h]

/-- A set closed under algebraic elements over its finite subsets
is already an algebraically closed subfield. -/
lemma closed_constants (D : Set ℂ)
    (h : ∀ s : Finset ℂ, ↑s ⊆ D → ∀ x : ℂ,
      IsAlgebraic (IntermediateField.adjoin ℚ (s : Set ℂ)) x → x ∈ D) :
    (↑(IntermediateField.adjoin ℚ D) : Set ℂ) = D ∧
      IsAlgClosed (IntermediateField.adjoin ℚ D) := by
  classical
  let K := IntermediateField.adjoin ℚ D
  have he : (K : Set ℂ) = D := by
    refine Set.Subset.antisymm ?_ (IntermediateField.subset_adjoin ℚ D)
    intro x hx
    obtain ⟨s, hs, hxs⟩ := IntermediateField.exists_finset_of_mem_adjoin hx
    exact h s hs x (isAlgebraic_algebraMap (A := ℂ) (⟨x, hxs⟩ : IntermediateField.adjoin ℚ (s : Set ℂ)))
  refine ⟨he, IsAlgClosed.of_exists_root K ?_⟩
  intro p _ hp
  let i := algebraMap K ℂ
  let q := p.map i
  have hq : q.degree ≠ 0 := by
    rw [show q = p.map i from rfl, degree_map]
    exact (degree_pos_of_irreducible hp).ne'
  obtain ⟨z, hz⟩ := IsAlgClosed.exists_root q hq
  have hs : (q.coeffs : Set ℂ) ⊆ D := by
    rw [← he]
    exact (lifts_subfield K q).mp ((mem_lifts q).mpr ⟨p, rfl⟩)
  let E := IntermediateField.adjoin ℚ (q.coeffs : Set ℂ)
  obtain ⟨r, hr⟩ := (mem_lifts q).mp ((lifts_subfield E q).mpr
    (IntermediateField.subset_adjoin ℚ _))
  have hzK : z ∈ K := by
    change z ∈ (K : Set ℂ)
    rw [he]
    apply h q.coeffs hs
    refine ⟨r, ?_, ?_⟩
    · intro hr0
      have hz0 : q = 0 := by rw [← hr, hr0, Polynomial.map_zero]
      exact (Polynomial.map_ne_zero (f := i) hp.ne_zero) hz0
    · rw [aeval_def, eval₂_eq_eval_map, hr]
      exact hz
  let w : K := ⟨z, hzK⟩
  refine ⟨w, i.injective ?_⟩
  rw [map_zero, ← eval₂_at_apply, eval₂_eq_eval_map]
  exact hz

/-- Choose witnesses for all formulas on all tuples from a countable
coefficient field. Keep just the coefficients used by the witnesses. -/
lemma witness_coeffs (E : IntermediateField ℚ ℂ) [Countable E] :
    letI := FirstOrder.Ring.compatibleRingOfRing (RatFunc ℂ)
    ∃ T : Set ℂ, T.Countable ∧
      ∀ (n : ℕ) (φ : Language.ring.BoundedFormula Empty (n + 1))
        (x : Fin n → RatFunc ℂ),
        (∀ j, ∃ p q : ℂ[X], (p.coeffs : Set ℂ) ⊆ E ∧ (q.coeffs : Set ℂ) ⊆ E ∧
          algebraMap ℂ[X] (RatFunc ℂ) p / algebraMap ℂ[X] (RatFunc ℂ) q = x j) →
        ∀ a : RatFunc ℂ, φ.Realize (@default (Empty → RatFunc ℂ) Unique.instInhabited) (Fin.snoc x a : Fin (n+1) → RatFunc ℂ) →
        ∃ b : RatFunc ℂ, (b.num.coeffs : Set ℂ) ⊆ T ∧ (b.denom.coeffs : Set ℂ) ⊆ T ∧
          φ.Realize (@default (Empty → RatFunc ℂ) Unique.instInhabited) (Fin.snoc x b : Fin (n+1) → RatFunc ℂ) := by
  classical
  let _ := FirstOrder.Ring.compatibleRingOfRing (RatFunc ℂ)
  obtain ⟨f, hf⟩ := frac_map (algebraMap E ℂ)
  have : Countable (RatFunc E) := rat_countable E
  have hc (n : ℕ) : Countable (Language.ring.BoundedFormula Empty (n+1)) :=
    Function.Injective.countable (f := fun φ => (⟨n+1, φ⟩ : Σ m, Language.ring.BoundedFormula Empty m))
      (fun _ _ h => eq_of_heq (Sigma.mk.inj h).2)
  let W (n : ℕ) (φ : Language.ring.BoundedFormula Empty (n+1)) (y : Fin n → RatFunc E)
      (b : RatFunc ℂ) := φ.Realize (@default (Empty → RatFunc ℂ) Unique.instInhabited) (Fin.snoc (f ∘ y) b : Fin (n+1) → RatFunc ℂ)
  let w (n : ℕ) (φ : Language.ring.BoundedFormula Empty (n+1)) (y : Fin n → RatFunc E) :=
    Classical.epsilon (W n φ y)
  let T (b : RatFunc ℂ) := (b.num.coeffs : Set ℂ) ∪ (b.denom.coeffs : Set ℂ)
  refine ⟨⋃ n, ⋃ φ, ⋃ y, T (w n φ y), ?_, ?_⟩
  · apply Set.countable_iUnion
    intro n
    have := hc n
    exact Set.countable_iUnion fun φ => Set.countable_iUnion fun y =>
      (Finset.countable_toSet _).union (Finset.countable_toSet _)
  intro n φ x hx a ha
  have hr (j : Fin n) : x j ∈ Set.range f := by
    obtain ⟨p, q, hp, hq, he⟩ := hx j
    exact (hf _).2 ⟨p, q, (lifts_subfield E p).2 hp, (lifts_subfield E q).2 hq, he⟩
  choose y hy using hr
  have he : f ∘ y = x := funext hy
  subst x
  have hs : T (w n φ y) ⊆ ⋃ m, ⋃ ψ, ⋃ z, T (w m ψ z) :=
    fun _ h => Set.mem_iUnion.mpr ⟨n, Set.mem_iUnion.mpr ⟨φ, Set.mem_iUnion.mpr ⟨y, h⟩⟩⟩
  exact ⟨w n φ y, Set.subset_union_left.trans hs, Set.subset_union_right.trans hs,
    Classical.epsilon_spec (p := W n φ y) ⟨a, ha⟩⟩

set_option maxHeartbeats 1200000 in
/-- Downward transfer that preserves the rational function presentation.
For every finite parameter set, put the coefficients of its Skolem
witnesses into the hull along with all algebraic elements. -/
lemma elementary_constants (u : Set ℂ) (hu : u.Countable) :
    ∃ K : IntermediateField ℚ ℂ, u ⊆ K ∧ Countable K ∧ IsAlgClosed K ∧
      letI := FirstOrder.Ring.compatibleRingOfRing (RatFunc K)
      letI := FirstOrder.Ring.compatibleRingOfRing (RatFunc ℂ)
      Language.ring.completeTheory (RatFunc K) = Language.ring.completeTheory (RatFunc ℂ) := by
  classical
  let _ := FirstOrder.Ring.compatibleRingOfRing (RatFunc ℂ)
  let E (s : Finset ℂ) := IntermediateField.adjoin ℚ (s : Set ℂ)
  have hc (s : Finset ℂ) : Countable (E s) :=
    mk_le_aleph0_iff.mp ((IntermediateField.cardinalMk_adjoin_le ℚ (s : Set ℂ)).trans
      (max_le (max_le mk_le_aleph0 s.countable_toSet.le_aleph0) le_rfl))
  choose T hT hw using fun s => @witness_coeffs (E s) (hc s)
  let F (s : Finset ℂ) := {x : ℂ | IsAlgebraic (E s) x} ∪ T s
  have hF (s : Finset ℂ) : (F s).Countable := by
    have := hc s
    exact (Algebraic.countable (E s) ℂ).union (hT s)
  obtain ⟨D, hD, huD, hclosed⟩ := countable_hull F hF u hu
  let K := IntermediateField.adjoin ℚ D
  obtain ⟨he, ha⟩ := closed_constants D
    (fun s hs _ hx => hclosed s hs (Or.inl hx))
  change (K : Set ℂ) = D at he
  refine ⟨K, he.symm ▸ huD, ?_, ha, ?_⟩
  · exact (show (K : Set ℂ).Countable by rw [he]; exact hD).to_subtype
  let _ := FirstOrder.Ring.compatibleRingOfRing (RatFunc K)
  obtain ⟨f, hf⟩ := frac_map (algebraMap K ℂ)
  let e : Language.ring.Embedding (RatFunc K) (RatFunc ℂ) :=
    { toFun := f
      inj' := f.injective
      map_fun' := fun {n} g => by cases g <;> simp
      map_rel' := fun {n} r => by cases r }
  refine (e.toElementaryEmbedding ?_).elementarilyEquivalent
  intro n φ x a h
  have hpq (j : Fin n) := (hf (f (x j))).mp ⟨x j, rfl⟩
  choose p q hp hq heq using hpq
  let s := Finset.univ.biUnion (fun j => (p j).coeffs ∪ (q j).coeffs)
  have hs : (s : Set ℂ) ⊆ D := by
    rw [← he]
    intro c hcs
    obtain ⟨j, _, hj⟩ := Finset.mem_biUnion.mp hcs
    rcases Finset.mem_union.mp hj with hj | hj
    · exact (lifts_subfield K _).mp (hp j) hj
    · exact (lifts_subfield K _).mp (hq j) hj
  have harg (j : Fin n) : ∃ v w : ℂ[X], (v.coeffs : Set ℂ) ⊆ E s ∧
      (w.coeffs : Set ℂ) ⊆ E s ∧
      algebraMap ℂ[X] (RatFunc ℂ) v / algebraMap ℂ[X] (RatFunc ℂ) w = (e ∘ x) j := by
    refine ⟨p j, q j, ?_, ?_, heq j⟩
    · exact fun _ ht => IntermediateField.subset_adjoin ℚ (s : Set ℂ)
        (Finset.mem_biUnion.mpr ⟨j, Finset.mem_univ _, Finset.mem_union_left _ ht⟩)
    · exact fun _ ht => IntermediateField.subset_adjoin ℚ (s : Set ℂ)
        (Finset.mem_biUnion.mpr ⟨j, Finset.mem_univ _, Finset.mem_union_right _ ht⟩)
  obtain ⟨b, hb, hd, hφ⟩ := hw s n φ (e ∘ x) harg a h
  have hTK : T s ⊆ K := by
    rw [he]
    exact fun _ ht => hclosed s hs (Or.inr ht)
  obtain ⟨y, hy⟩ := (hf b).mpr ⟨b.num, b.denom, (lifts_subfield K _).mpr (hb.trans hTK),
    (lifts_subfield K _).mpr (hd.trans hTK), b.num_div_denom⟩
  exact ⟨y, (show e y = b from hy).symm ▸ hφ⟩

set_option maxHeartbeats 800000 in
/-- The complete theory is unchanged when we replace the constants by
any algebraically closed characteristic-zero field of transcendence
degree aleph zero. The seed of the hull enforces this degree. -/
lemma countable_transfer (K : Type) [Field K] [CharZero K] [IsAlgClosed K]
    (hK : Algebra.trdeg ℚ K = ℵ₀) :
    letI := FirstOrder.Ring.compatibleRingOfRing (RatFunc K)
    letI := FirstOrder.Ring.compatibleRingOfRing (RatFunc ℂ)
    Language.ring.completeTheory (RatFunc K) = Language.ring.completeTheory (RatFunc ℂ) := by
  let _ := FirstOrder.Ring.compatibleRingOfRing (RatFunc K)
  let _ := FirstOrder.Ring.compatibleRingOfRing (RatFunc ℂ)
  obtain ⟨B, hB⟩ := exists_isTranscendenceBasis ℚ ℂ
  have hc : ℵ₀ < #ℂ := mk_complex.symm ▸ aleph0_lt_continuum
  have hb : #ℂ = #B :=
    IsAlgClosed.cardinal_eq_cardinal_transcendence_basis_of_aleph0_lt' _ hB mk_le_aleph0 hc
  obtain ⟨j⟩ := (Cardinal.le_def ℕ B).mp (mk_nat.trans_le (hc.le.trans_eq hb))
  let v : ℕ → ℂ := Subtype.val ∘ j
  have hv : AlgebraicIndependent ℚ v := hB.1.comp j j.injective
  obtain ⟨L, hvL, hL, halg, ht⟩ := elementary_constants (Set.range v) (Set.countable_range _)
  let _ := FirstOrder.Ring.compatibleRingOfRing (RatFunc L)
  let w : ℕ → L := fun n => ⟨v n, hvL (Set.mem_range_self n)⟩
  have hw : AlgebraicIndependent ℚ w := AlgebraicIndependent.of_comp L.val hv
  obtain ⟨S, hS⟩ := exists_isTranscendenceBasis ℚ K
  obtain ⟨T, hT⟩ := exists_isTranscendenceBasis ℚ L
  have hcard : #T = ℵ₀ := by
    refine le_antisymm ((mk_le_of_injective (Subtype.val_injective (p := (· ∈ T)))).trans
      mk_le_aleph0) ?_
    rw [hT.cardinalMk_eq_trdeg, ← mk_nat]
    exact hw.cardinalMk_le_trdeg
  obtain ⟨e⟩ := Cardinal.eq.mp (hS.cardinalMk_eq_trdeg.trans (hK.trans hcard.symm))
  obtain ⟨r⟩ := rat_iso (IsAlgClosed.equivOfTranscendenceBasis _ _ e hS hT)
  have he : Language.ring.Equiv (RatFunc K) (RatFunc L) :=
    FirstOrder.Ring.languageEquivEquivRingEquiv.symm r
  exact Eq.trans he.toElementaryEmbedding.elementarilyEquivalent ht

theorem main : H1 → H2 → OMA.R_wp_decidable_R1.H2 := by
  rintro ⟨a, b, ha, hb, hab, hcode⟩ ⟨K, hfield, hzero, halg, _, hdeg, p, hp, hs⟩
  let _ := FirstOrder.Ring.compatibleRingOfRing (RatFunc ℂ)
  let _ := FirstOrder.Ring.compatibleRingOfRing (RatFunc K)
  have ht (φ : Language.ring.Sentence) :
      p (sentenceCode φ.toPrenex) ↔ φ ∈ Language.ring.completeTheory (RatFunc ℂ) := by
    rw [hs _ φ.toPrenex_isPrenex, countable_transfer K hdeg]
    exact φ.realize_toPrenex
  have hpair (n : ℕ) : p (b n) ↔ ¬ p (a n) := by
    obtain ⟨φ, h₁, h₂⟩ := hab n
    rw [h₁, h₂, ht, ht]
    exact Language.Sentence.realize_not _
  obtain ⟨f, hf, he⟩ := ComputablePred.computable_iff.mp (decide_pair p a b hp ha hb hpair)
  refine ⟨f, hf, fun φ => ?_⟩
  have h := congrFun he (sentenceCode φ)
  change p (a (sentenceCode φ)) = (f (sentenceCode φ) = true) at h
  rw [← h, hcode]
  exact ht φ

end OMA.R_wp_decidable_R1_H2_R1
