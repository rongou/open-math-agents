import OMAStatements.S_mo_513893

private lemma seq_injective {V : Type} {edge : V → V → Prop} (hwf : WellFounded edge)
    (f : ℕ → V) (hf : ∀ n, edge (f n) (f (n + 1))) : Function.Injective f := by
  intro m n hmn
  by_contra hne
  wlog hlt : m < n generalizing m n
  · exact this hmn.symm (Ne.symm hne) (lt_of_le_of_ne (not_lt.mp hlt) (Ne.symm hne))
  let T : Set V := {v | ∃ k, m ≤ k ∧ k < n ∧ f k = v}
  have hT : T.Nonempty := ⟨f m, m, le_rfl, hlt, rfl⟩
  obtain ⟨v, ⟨k, hmk, hkn, rfl⟩, hmin⟩ := hwf.has_min T hT
  by_cases hkm : k = m
  · subst hkm
    have hmem : f (n - 1) ∈ T := ⟨n - 1, Nat.le_sub_one_of_lt hlt, Nat.sub_lt (lt_of_le_of_lt (Nat.zero_le k) hlt) Nat.one_pos, rfl⟩
    have hedge : edge (f (n - 1)) (f k) := by
      rw [hmn]
      have h1 : n - 1 + 1 = n := Nat.sub_add_cancel (lt_of_le_of_lt (Nat.zero_le k) hlt)
      simpa [h1] using hf (n - 1)
    exact hmin (f (n - 1)) hmem hedge
  · have hmk' : m < k := lt_of_le_of_ne hmk (Ne.symm hkm)
    have hmem : f (k - 1) ∈ T := ⟨k - 1, Nat.le_sub_one_of_lt hmk', lt_trans (Nat.sub_lt (lt_of_le_of_lt (Nat.zero_le m) hmk') Nat.one_pos) hkn, rfl⟩
    have hedge : edge (f (k - 1)) (f k) := by
      have h1 : k - 1 + 1 = k := Nat.sub_add_cancel (lt_of_le_of_lt (Nat.zero_le m) hmk')
      simpa [h1] using hf (k - 1)
    exact hmin (f (k - 1)) hmem hedge

private lemma vertexRank_eq {V : Type} {edge : V → V → Prop}
    (hwf : WellFounded edge) (v : V) :
    OMA.S_mo_513893.vertexRank hwf v =
      ⨆ u : {u // edge u v}, OMA.S_mo_513893.vertexRank hwf u.1 + 1 := by
  simpa [OMA.S_mo_513893.vertexRank] using
    WellFounded.fix_eq (C := fun _ => Ordinal.{0}) hwf
      (fun x r => ⨆ u : {u // edge u x}, r u.1 u.2 + 1) v

theorem OMA.solution : type_of% @OMA.S_mo_513893.main := by
  intro V edge hwf hleaf hrank
  have hne : Nonempty V := by
    by_contra h
    rw [not_nonempty_iff] at h
    have h0 : OMA.S_mo_513893.graphRank hwf = 0 := by
      simp [OMA.S_mo_513893.graphRank]
    rw [h0] at hrank
    have hpos : (0 : Ordinal) < Ordinal.omega0 ^ (2 : Ordinal) :=
      Ordinal.opow_pos (2 : Ordinal) Ordinal.omega0_pos
    exact ne_of_lt hpos hrank
  obtain ⟨v0⟩ := hne
  let f : ℕ → V := Nat.rec v0 (fun _ v => Classical.choose (hleaf v))
  have hf_step : ∀ n, edge (f n) (f (n + 1)) := fun n => Classical.choose_spec (hleaf (f n))
  have hf_inj : Function.Injective f := seq_injective hwf f hf_step
  let S : Set V := Set.range f
  let edgeH : S → S → Prop := fun u v => ∃ n : ℕ, u.1 = f n ∧ v.1 = f (n + 1)
  have hsub : ∀ u v : S, edgeH u v → edge u.1 v.1 := by
    rintro u v ⟨n, hu, hv⟩
    rw [hu, hv]
    exact hf_step n
  have hwfH : WellFounded edgeH :=
    Subrelation.wf (fun {u v} h => hsub u v h) (InvImage.wf Subtype.val hwf)
  have hleafH : OMA.S_mo_513893.IsLeafless edgeH := by
    rintro ⟨v, n, rfl⟩
    exact ⟨⟨f (n + 1), ⟨n + 1, rfl⟩⟩, n, rfl, rfl⟩
  have hvr : ∀ n : ℕ, OMA.S_mo_513893.vertexRank hwfH ⟨f n, ⟨n, rfl⟩⟩ = (n : Ordinal) := by
    intro n
    induction n with
    | zero =>
      rw [vertexRank_eq]
      have : IsEmpty {w : S // edgeH w ⟨f 0, ⟨0, rfl⟩⟩} := by
        refine ⟨fun ⟨w, m, _, hm⟩ => ?_⟩
        exact Nat.succ_ne_zero m (hf_inj hm.symm)
      simp
    | succ n ih =>
      rw [vertexRank_eq]
      have hpred : ∀ w : {w : S // edgeH w ⟨f (n + 1), ⟨n + 1, rfl⟩⟩},
          w.1 = ⟨f n, ⟨n, rfl⟩⟩ := by
        rintro ⟨⟨v, _⟩, m, hm1, hm2⟩
        have hmn : m = n := Nat.succ.inj (hf_inj hm2.symm)
        subst hmn
        exact Subtype.ext hm1
      have hle : (⨆ w : {w : S // edgeH w ⟨f (n + 1), ⟨n + 1, rfl⟩⟩},
          OMA.S_mo_513893.vertexRank hwfH w.1 + 1) ≤ ((n + 1 : ℕ) : Ordinal) := by
        refine ciSup_le' (fun w => ?_)
        rw [hpred w, ih, Nat.cast_add, Nat.cast_one]
      have hge : ((n + 1 : ℕ) : Ordinal) ≤
          ⨆ w : {w : S // edgeH w ⟨f (n + 1), ⟨n + 1, rfl⟩⟩},
            OMA.S_mo_513893.vertexRank hwfH w.1 + 1 := by
        let w0 : {w : S // edgeH w ⟨f (n + 1), ⟨n + 1, rfl⟩⟩} :=
          ⟨⟨f n, ⟨n, rfl⟩⟩, n, rfl, rfl⟩
        have hbdd : BddAbove (Set.range (fun w : {w : S // edgeH w ⟨f (n + 1), ⟨n + 1, rfl⟩⟩} =>
            OMA.S_mo_513893.vertexRank hwfH w.1 + 1)) :=
          ⟨((n + 1 : ℕ) : Ordinal), by
            rintro _ ⟨w, rfl⟩
            dsimp only
            rw [hpred w, ih, Nat.cast_add, Nat.cast_one]⟩
        calc ((n + 1 : ℕ) : Ordinal)
            = OMA.S_mo_513893.vertexRank hwfH w0.1 + 1 := by
              change ((n + 1 : ℕ) : Ordinal) = OMA.S_mo_513893.vertexRank hwfH ⟨f n, ⟨n, rfl⟩⟩ + 1
              rw [ih, Nat.cast_add, Nat.cast_one]
          _ ≤ ⨆ w : {w : S // edgeH w ⟨f (n + 1), ⟨n + 1, rfl⟩⟩},
              OMA.S_mo_513893.vertexRank hwfH w.1 + 1 :=
              le_ciSup hbdd w0
      exact le_antisymm hle hge
  refine ⟨S, edgeH, hwfH, hsub, hleafH, ?_⟩
  apply le_antisymm
  · refine ciSup_le' (fun u => ?_)
    rcases u with ⟨v, n, rfl⟩
    rw [hvr n]
    have hlt : (n : Ordinal) + 1 < Ordinal.omega0 := by
      rw [← Nat.cast_one, ← Nat.cast_add]
      exact Ordinal.natCast_lt_omega0 (n + 1)
    exact le_of_lt hlt
  · rw [Ordinal.omega0_le]
    intro n
    have hbdd : BddAbove (Set.range (fun u : S => OMA.S_mo_513893.vertexRank hwfH u + 1)) :=
      ⟨Ordinal.omega0, by
        rintro _ ⟨⟨v, m, rfl⟩, rfl⟩
        dsimp only
        rw [hvr m]
        rw [← Nat.cast_one, ← Nat.cast_add]
        exact le_of_lt (Ordinal.natCast_lt_omega0 (m + 1))⟩
    calc (n : Ordinal)
        ≤ (n : Ordinal) + 1 := by rw [← Order.succ_eq_add_one]; exact Order.le_succ _
      _ = OMA.S_mo_513893.vertexRank hwfH ⟨f n, ⟨n, rfl⟩⟩ + 1 := by rw [hvr n]
      _ ≤ OMA.S_mo_513893.graphRank hwfH := le_ciSup hbdd ⟨f n, ⟨n, rfl⟩⟩
