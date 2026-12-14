import OMAReductions.R_mo_390539_R1

open OMA.S_mo_390539 Finset

theorem OMA.solution : OMA.R_mo_390539_R1.H1 := by
  intro k N f v hk hN div hv inj r
  have le := Nat.le_of_dvd hN div
  have count : M k N = (N-1).choose (k-1) := by
    have e := Nat.add_one_mul_choose_eq (N-1) (k-1)
    rw [Nat.sub_add_cancel hN,Nat.sub_add_cancel (by omega : 1 ≤ k)] at e
    unfold M
    rw [Nat.mul_comm,← e,Nat.mul_div_cancel_left _ hN]
  have pos : 0 < M k N := count.symm ▸ Nat.choose_pos (by omega)
  have vp : v ∈ range N := mem_range.mpr hv
  let S := powersetCard (k-1) ((range N).erase v)
  have card : Fintype.card S = Fintype.card (Fin (M k N)) := by
    rw [Fintype.card_coe,Fintype.card_fin,count]
    simp only [S,card_powersetCard,card_erase_of_mem vp,card_range]
  have sub (s : S) : s.val ⊆ (range N).erase v := (mem_powersetCard.mp s.property).1
  have miss (s : S) : v ∉ s.val := fun h => (mem_erase.mp (sub s h)).1 rfl
  have size (s : S) : (insert v s.val).card = k := by
    rw [card_insert_of_notMem (miss s),(mem_powersetCard.mp s.property).2]
    omega
  let a (s : S) : Fin k → ℕ := (insert v s.val).orderEmbOfFin (size s)
  have mono (s : S) : StrictMono (a s) := (orderEmbOfFin _ (size s)).strictMono
  have bound (s : S) (i : Fin k) : a s i < N := by
    rcases mem_insert.mp (orderEmbOfFin_mem _ (size s) i) with e|h
    · exact lt_of_eq_of_lt e hv
    exact mem_range.mp (mem_erase.mp (sub s h)).2
  have image (s : S) : Set.range (a s) = (↑(insert v s.val) : Set ℕ) :=
    range_orderEmbOfFin _ _
  have through (s : S) : v ∈ Set.range (a s) := by rw [image]; exact mem_insert_self _ _
  have posZ : 0 < (M k N : ℤ) := by exact_mod_cast pos
  let color (z : ℤ) : Fin (M k N) :=
    ⟨(z % (M k N : ℤ)).toNat,by
      have := Int.emod_lt_of_pos z posZ
      omega⟩
  have back (z : ℤ) : ((color z).val : ℤ) = z % (M k N : ℤ) :=
    Int.toNat_of_nonneg (Int.emod_nonneg _ posZ.ne')
  let g (s : S) := color (f (a s))
  have one : Function.Injective g := by
    intro s t e
    have eq := congrArg (fun i : Fin (M k N) => (i.val : ℤ)) e
    change ((color (f (a s))).val : ℤ) = ((color (f (a t))).val : ℤ) at eq
    rw [back,back] at eq
    have same := inj _ _ (mono s) (mono t) (bound s) (bound t) (through s) (through t) eq
    have st : insert v s.val = insert v t.val := by
      apply coe_injective
      rw [← image,← image,same]
    apply Subtype.ext
    simpa only [erase_insert (miss s),erase_insert (miss t)] using
      congrArg (fun u : Finset ℕ => u.erase v) st
  obtain ⟨s,e⟩ := ((Fintype.bijective_iff_injective_and_card g).mpr ⟨one,card⟩).2 (color r)
  refine ⟨a s,mono s,bound s,through s,?_⟩
  rw [← back,← back]
  exact congrArg (fun i : Fin (M k N) => (i.val : ℤ)) e
