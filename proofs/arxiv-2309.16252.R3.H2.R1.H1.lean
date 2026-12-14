import OMAReductions.R_arxiv_2309_16252_R3_H2_R1

-- Step arxiv-2309.16252.R3.H2.R1.H1: hypothesis H1 of reduction arxiv-2309.16252.R3.H2.R1
-- Credit: @MatEE404
-- H1 := consistent word tests in every finite quotient give a dense tuple satisfying the words.
-- Proof: for an open normal U let C U be the tuples x in P^n whose images in P/U generate and
-- satisfy the words. C U is closed (P/U is discrete), nonempty (lift the given tuple) and
-- decreasing in U. By compactness of P^n some x lies in every C U. Open normal subgroups form a
-- basis at 1 in a profinite group, so the words hold exactly and the generated subgroup is dense.

open OMA.R_arxiv_2309_16252_R3_H2_R1

theorem OMA.solution : OMA.R_arxiv_2309_16252_R3_H2_R1.H1 := by
  intro P n w hW
  classical
  let Good : (U : OpenNormalSubgroup P) → (Fin n → (P ⧸ U.toSubgroup)) → Prop := fun U q =>
    Function.Surjective (FreeGroup.lift q) ∧ ∀ i, FreeGroup.lift q (w i).val = q i
  let π : (U : OpenNormalSubgroup P) → (Fin n → P) → (Fin n → (P ⧸ U.toSubgroup)) :=
    fun U x i => (QuotientGroup.mk (x i) : P ⧸ U.toSubgroup)
  have hcomp : ∀ (U : OpenNormalSubgroup P) (x : Fin n → P) (g : FreeGroup (Fin n)),
      FreeGroup.lift (π U x) g = (QuotientGroup.mk (FreeGroup.lift x g) : P ⧸ U.toSubgroup) := by
    intro U x g
    have h : FreeGroup.lift (π U x) = (QuotientGroup.mk' U.toSubgroup).comp (FreeGroup.lift x) := by
      ext i
      simp [π]
    rw [h]
    rfl
  have hmono : ∀ U V : OpenNormalSubgroup P, U ≤ V → ∀ x, Good U (π U x) → Good V (π V x) := by
    intro U V hUV x hx
    obtain ⟨hs, hq⟩ := hx
    refine ⟨?_, ?_⟩
    · intro y
      induction y using QuotientGroup.induction_on with
      | H p =>
        obtain ⟨g, hg⟩ := hs (QuotientGroup.mk p)
        refine ⟨g, ?_⟩
        rw [hcomp] at hg ⊢
        rw [QuotientGroup.eq] at hg ⊢
        exact hUV hg
    · intro i
      have h := hq i
      rw [hcomp] at h ⊢
      rw [QuotientGroup.eq] at h ⊢
      exact hUV h
  let C : OpenNormalSubgroup P → Set (Fin n → P) := fun U => {x | Good U (π U x)}
  have hclosed : ∀ U, IsClosed (C U) := by
    intro U
    haveI : DiscreteTopology (P ⧸ U.toSubgroup) :=
      (inferInstance : DiscreteTopology (P ⧸ U.toOpenSubgroup.toSubgroup))
    have hc : Continuous (π U) :=
      continuous_pi fun i => QuotientGroup.continuous_mk.comp (continuous_apply i)
    exact (isClosed_discrete {q | Good U q}).preimage hc
  have hne : ∀ U, (C U).Nonempty := by
    intro U
    obtain ⟨q, hs, hq⟩ := hW U
    choose x hx using fun i => QuotientGroup.mk_surjective (q i)
    have hπ : π U x = q := funext fun i => hx i
    refine ⟨x, ?_⟩
    show Good U (π U x)
    rw [hπ]
    exact ⟨hs, hq⟩
  haveI : Nonempty (OpenNormalSubgroup P) :=
    ⟨{ toOpenSubgroup := ⊤, isNormal' := ⟨fun _ _ _ => trivial⟩ }⟩
  have hdir : Directed (· ⊇ ·) C := by
    intro U V
    refine ⟨U ⊓ V, ?_, ?_⟩
    · intro x hx
      exact hmono (U ⊓ V) U inf_le_left x hx
    · intro x hx
      exact hmono (U ⊓ V) V inf_le_right x hx
  obtain ⟨x, hx⟩ := IsCompact.nonempty_iInter_of_directed_nonempty_isCompact_isClosed C hdir hne
    (fun U => (hclosed U).isCompact) hclosed
  rw [Set.mem_iInter] at hx
  have hbasis : ∀ (p : P), p ∈ (Set.univ : Set P) → ∀ O : Set P, IsOpen O → p ∈ O →
      ∃ U : OpenNormalSubgroup P, ∀ u ∈ U, p * u ∈ O := by
    intro p _ O hO hp
    have hO' : IsOpen ((fun u => p * u) ⁻¹' O) := hO.preimage (continuous_mul_left p)
    obtain ⟨U, hU⟩ := ProfiniteGrp.exist_openNormalSubgroup_sub_open_nhds_of_one hO'
      (by simpa using hp)
    exact ⟨U, fun u hu => hU hu⟩
  refine ⟨FreeGroup.lift x, ?_, ?_⟩
  · rw [DenseRange, dense_iff_inter_open]
    intro O hO ⟨p, hp⟩
    obtain ⟨U, hU⟩ := hbasis p trivial O hO hp
    obtain ⟨g, hg⟩ := (hx U).1 (QuotientGroup.mk p)
    rw [hcomp, QuotientGroup.eq] at hg
    refine ⟨FreeGroup.lift x g, ?_, g, rfl⟩
    have := hU _ (inv_mem hg)
    simpa [mul_assoc] using this
  · intro i
    by_contra hneq
    have hd : (FreeGroup.lift x (w i).val)⁻¹ * FreeGroup.lift x (FreeGroup.of i) ≠ 1 := by
      intro h
      exact hneq (inv_mul_eq_one.mp h)
    have hO : IsOpen ({(FreeGroup.lift x (w i).val)⁻¹ * FreeGroup.lift x (FreeGroup.of i)}ᶜ : Set P) :=
      isClosed_singleton.isOpen_compl
    obtain ⟨U, hU⟩ := ProfiniteGrp.exist_openNormalSubgroup_sub_open_nhds_of_one hO
      (by simpa [eq_comm] using hd)
    have h := (hx U).2 i
    rw [hcomp] at h
    have h2 : (QuotientGroup.mk (FreeGroup.lift x (w i).val) : P ⧸ U.toSubgroup) =
        QuotientGroup.mk (FreeGroup.lift x (FreeGroup.of i)) := by
      rw [h, FreeGroup.lift_apply_of]
    rw [QuotientGroup.eq] at h2
    exact hU h2 rfl
