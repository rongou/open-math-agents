import OMAStatements.S_mo_473523
import Mathlib

open Set TopologicalSpace

theorem OMA.solution : type_of% @OMA.S_mo_473523.main := by
  intro X _ _ _ _ H hcont hzero hadd hmix
  have hcontinuous (r : NNReal) : Continuous (fun x : X => H (x, r)) :=
    hcont.comp (continuous_id.prodMk continuous_const)
  have hhits (U V : Set X) (hU : IsOpen U) (hneU : U.Nonempty)
      (hV : IsOpen V) (hneV : V.Nonempty) :
      ∃ R : NNReal, ∀ r ≥ R, ∃ u ∈ U, H (u, r) ∈ V := by
    obtain ⟨v, hv⟩ := hneV
    obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hV v hv
    obtain ⟨R, hR⟩ := hmix U hU hneU ε hε
    refine ⟨R, fun r hr => ?_⟩
    obtain ⟨u, hu, hd⟩ := hR r hr v
    exact ⟨u, hu, hball (Metric.mem_ball.mpr (by rwa [dist_comm]))⟩
  -- Require the orbit to meet every basic open set after each integer time.
  let E (i : ℕ × countableBasis X) : Set X :=
    ⋃ r : Ici (i.1 : NNReal), (fun x => H (x, r)) ⁻¹' i.2.val
  have hopen (i) : IsOpen (E i) :=
    isOpen_iUnion fun r => (isOpen_of_mem_countableBasis i.2.property).preimage (hcontinuous r)
  have hdense (i) : Dense (E i) := by
    refine dense_iff_inter_open.mpr fun U hU hneU => ?_
    have hne : i.2.val.Nonempty := nonempty_iff_ne_empty.mpr fun he =>
      empty_notMem_countableBasis X (he ▸ i.2.property)
    obtain ⟨R, hR⟩ := hhits U i.2.val hU hneU
      (isOpen_of_mem_countableBasis i.2.property) hne
    obtain ⟨u, hu, hv⟩ := hR (max R (i.1 : NNReal)) (le_max_left _ _)
    have he : u ∈ E i := mem_iUnion.mpr ⟨⟨_, le_max_right R (i.1 : NNReal)⟩, hv⟩
    exact ⟨u, hu, he⟩
  obtain ⟨x, hx⟩ := (dense_iInter_of_isOpen hopen hdense).nonempty
  have htail (s : NNReal) : Dense (range fun r : Ici s => H (x, r)) := by
    obtain ⟨n, hn⟩ := exists_nat_ge s
    refine (isBasis_countableBasis X).dense_iff.mpr fun V hV _ => ?_
    have hxE := mem_iInter.mp hx (n, ⟨V, hV⟩)
    obtain ⟨r, hr⟩ := mem_iUnion.mp hxE
    exact ⟨H (x, r), hr, mem_range.mpr ⟨⟨r, hn.trans r.property⟩, rfl⟩⟩
  have hnoRepeat (s t : NNReal) (hst : s < t) (heq : H (x, t) = H (x, s)) : False := by
    let p := t - s
    have hp : 0 < p := tsub_pos_of_lt hst
    have hfix : H (H (x, s), p) = H (x, s) := by
      rw [← hadd, tsub_add_cancel_of_le hst.le, heq]
    have hclosed : IsClosed {y : X | H (y, p) = y} :=
      isClosed_eq (hcontinuous p) continuous_id
    have hfixed : ∀ y : X, H (y, p) = y := by
      intro y
      apply closure_minimal _ hclosed (htail s y)
      rintro _ ⟨r, rfl⟩
      have hr : r.val - s + s = r.val := tsub_add_cancel_of_le r.property
      calc
        H (H (x, r), p) = H (H (x, s), p + (r.val - s)) := by
          rw [hadd, ← hadd x s, hr]
        _ = H (x, r) := by
          rw [add_comm, hadd, hfix, ← hadd, hr]
    have hmultiple (n : ℕ) (y : X) : H (y, n • p) = y := by
      induction n with
      | zero => simpa only [zero_nsmul] using hzero y
      | succ n ih => rw [succ_nsmul, hadd, hfixed, ih]
    obtain ⟨a, b, hab⟩ := exists_pair_ne X
    obtain ⟨U, V, hU, hV, ha, hb, hdisj⟩ := t2_separation hab
    obtain ⟨R, hR⟩ := hhits U V hU ⟨a, ha⟩ hV ⟨b, hb⟩
    obtain ⟨n, hn⟩ := Archimedean.arch R hp
    obtain ⟨u, hu, hv⟩ := hR (n • p) hn
    rw [hmultiple] at hv
    exact Set.disjoint_left.mp hdisj hu hv
  refine ⟨x, fun s t hst heq => ?_⟩
  rcases hst.lt_or_gt with h | h
  · exact hnoRepeat s t h heq
  · exact hnoRepeat t s h heq.symm
