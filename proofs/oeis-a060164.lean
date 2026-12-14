import OMAStatements.S_oeis_a060164

open Function

theorem OMA.solution : type_of% @OMA.S_oeis_a060164.main := by
  classical
  intro X f h₁ h₃
  let : Fact (Nat.Prime 3) := ⟨by decide⟩
  have a : (ptsOfPeriod f 3).Finite := Set.finite_of_ncard_ne_zero (by omega)
  have b : (ptsOfPeriod f 3 \ fixedPoints f).Finite := a.sdiff
  let S := b.toFinset
  have c {x : X} : x ∈ S ↔ minimalPeriod f x = 3 :=
    b.mem_toFinset.trans minimalPeriod_eq_prime_iff.symm
  have d {x : X} (k : x ∈ S) : x ∈ periodicPts f :=
    minimalPeriod_pos_iff_mem_periodicPts.mp (by rw [c.mp k]; decide)
  have e : fixedPoints f ⊆ ptsOfPeriod f 3 := fun _ k => IsFixedPt.isPeriodicPt k 3
  have g : S.card = 60 := by
    rw [← Set.ncard_eq_toFinset_card _ b, Set.ncard_sdiff' e a, h₁, h₃]
  -- The fiber over an orbit is the finite set of entries in that cycle.
  have h (x : X) (k : x ∈ S) : (S.filter (fun y => periodicOrbit f y = periodicOrbit f x)).card = 3 := by
    have h := d k
    have e : S.filter (fun y => periodicOrbit f y = periodicOrbit f x) = (periodicOrbit f x).toFinset := by
      ext y
      have i : y ∈ (periodicOrbit f x).toFinset ↔ y ∈ periodicOrbit f x := by
        rw [periodicOrbit_def]; simp
      rw [Finset.mem_filter, i]
      constructor
      · rintro ⟨j, e⟩
        rw [← e]
        exact self_mem_periodicOrbit (d j)
      · intro o
        obtain ⟨j, rfl⟩ := (mem_periodicOrbit_iff h).mp o
        exact ⟨c.mpr (by rw [minimalPeriod_apply_iterate h j, c.mp k]),
          periodicOrbit_apply_iterate_eq h j⟩
    rw [e, periodicOrbit_def, Cycle.coe_toFinset, List.toFinset_card_of_nodup, List.length_map, List.length_range]
    · exact c.mp k
    · simpa only [← Cycle.nodup_coe_iff, ← periodicOrbit_def] using nodup_periodicOrbit (f := f) (x := x)
  have l := Finset.card_eq_sum_card_image (periodicOrbit f) S
  rw [Finset.sum_const_nat (m := 3) (fun c m => by
    obtain ⟨x, k, rfl⟩ := Finset.mem_image.mp m
    exact h x k), g] at l
  rw [show {x | minimalPeriod f x = 3} = (S : Set X) from Set.ext (fun _ => c.symm),
    ← Finset.coe_image, Set.ncard_coe_finset]
  omega

