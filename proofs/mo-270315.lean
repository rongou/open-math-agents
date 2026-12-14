import OMAStatements.S_mo_270315

open OMA.S_mo_270315

-- Key lemma: RelPos C (push i) g holds iff 0 < g (r i); everything else follows from it in term mode.
theorem OMA.solution : type_of% @OMA.S_mo_270315.main := fun {N W I} _ _ _ _ C push r d hne hcone f hf =>
  have key i (g : N →ₗ[ℝ] ℝ) : RelPos C (push i) g ↔ 0 < g (r i) :=
    ⟨fun h => ((hcone i (r i)).2 ⟨1, by simp⟩).elim (h _ · · (hne i)), fun h x hx a n => by
      obtain ⟨t, ht, rfl⟩ := (hcone i x).1 ⟨hx, a⟩
      simp_all [ht.lt_iff_ne']⟩
  have k := (key f d).1 hf
  ⟨fun h => (neg_pos.1 ((key f _).1 h)).asymm k, fun i => ⟨fun h => ⟨(key i _).2 (neg_pos.2 h), by rintro rfl; linarith,
    fun x hx a b => by_contra fun n => (hf x hx b n).asymm (neg_pos.1 ((key i (-d)).2 (neg_pos.2 h) x hx a n))⟩, fun ⟨h, _⟩ => neg_pos.1 ((key i _).1 h)⟩⟩
