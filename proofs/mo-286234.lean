import OMAStatements.S_mo_286234

open OMA.S_mo_286234

open Function

theorem OMA.solution : type_of% @OMA.S_mo_286234.main := by
  intro f n hn
  classical
  let g : {x : ℕ+ // minimalPeriod f x = n} → InvariantOrbits f n :=
    fun x => ⟨periodicOrbit f x.val, x, rfl⟩
  have per : ∀ x : {x : ℕ+ // minimalPeriod f x = n}, x.val ∈ periodicPts f := fun x =>
    minimalPeriod_pos_iff_mem_periodicPts.1 (by rw [x.2]; exact hn)
  have key : ∀ O : InvariantOrbits f n,
      Nonempty ({x // g x = O} ≃ Fin n) := by
    rintro ⟨c, r, hr⟩
    have hrp := per r
    let F : Fin n → {x // g x = ⟨c, r, hr⟩} := fun k =>
      ⟨⟨f^[k.val] r.val, by rw [minimalPeriod_apply_iterate hrp]; exact r.2⟩,
        Subtype.ext ((periodicOrbit_apply_iterate_eq hrp _).trans hr)⟩
    have hF : Bijective F := by
      constructor
      · intro a b hab
        have h1 : f^[a.val] r.val = f^[b.val] r.val := by
          have := congrArg (fun z => z.val.val) hab
          simpa [F] using this
        have ha : a.val ∈ Set.Iio (minimalPeriod f r.val) := by
          rw [r.2]; exact a.2
        have hb : b.val ∈ Set.Iio (minimalPeriod f r.val) := by
          rw [r.2]; exact b.2
        exact Fin.ext (iterate_injOn_Iio_minimalPeriod ha hb h1)
      · rintro ⟨x, hx⟩
        have hc : periodicOrbit f x.val = periodicOrbit f r.val := by
          have := congrArg Subtype.val hx
          simp only [g] at this
          rw [this]; exact hr.symm
        have hmem : x.val ∈ periodicOrbit f r.val := by
          rw [← hc]; exact self_mem_periodicOrbit (per x)
        obtain ⟨m, hm⟩ := (mem_periodicOrbit_iff hrp).1 hmem
        refine ⟨⟨m % n, Nat.mod_lt _ hn⟩, ?_⟩
        apply Subtype.ext
        apply Subtype.ext
        show f^[m % n] r.val = x.val
        have h2 := iterate_mod_minimalPeriod_eq (f := f) (x := r.val) (n := m)
        rw [r.2] at h2
        rw [h2, hm]
    exact ⟨(Equiv.ofBijective F hF).symm⟩
  have e := fun O => (key O).some
  exact ⟨(Equiv.sigmaFiberEquiv g).symm.trans
    ((Equiv.sigmaCongrRight e).trans (Equiv.sigmaEquivProd _ _))⟩
