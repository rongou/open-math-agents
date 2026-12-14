import OMAStatements.S_mo_396893

theorem OMA.solution : type_of% @OMA.S_mo_396893.main := by
  classical
  intro Prog hProg evWrite
  dsimp only
  let W : Ordinal.{0} → Set (ℕ → Bool) :=
    fun γ => {x | ∃ p : Prog, evWrite p γ = some x}
  have hW (γ : Ordinal.{0}) : (W γ).Countable := by
    refine (Set.countable_range (fun p : Prog => (evWrite p γ).getD (fun _ => false))).mono ?_
    rintro x ⟨p, hp⟩
    exact ⟨p, by simp [hp]⟩
  have hI : ¬ Countable (Set.Iio (Cardinal.aleph 1).ord : Set Ordinal.{0}) := by
    intro h
    have hc := Cardinal.mk_le_aleph0_iff.mpr h
    rw [Cardinal.mk_Iio_ordinal, Cardinal.lift_le_aleph0, Cardinal.card_ord] at hc
    exact Cardinal.aleph0_lt_aleph_one.not_ge hc
  refine ⟨hW, hI, ?_⟩
  change ∀ (code : Set.Iio (Cardinal.aleph 1).ord → (ℕ → Bool)),
    Function.Injective code →
    (∀ β, ∃ α, α < (Cardinal.aleph 1).ord ∧ code β ∈ W α) →
    ∃ α x, α < (Cardinal.aleph 1).ord ∧ x ∈ W α ∧ x ∉ W (Cardinal.aleph 1).ord
  intro code hinj hw
  by_contra hn
  have hm (β : Set.Iio (Cardinal.aleph 1).ord) : code β ∈ W (Cardinal.aleph 1).ord := by
    obtain ⟨α, hα, hβ⟩ := hw β
    by_contra hx
    exact hn ⟨α, code β, hα, hβ, hx⟩
  let hCount : Countable (W (Cardinal.aleph 1).ord) := hW _
  let f (β : Set.Iio (Cardinal.aleph 1).ord) : W (Cardinal.aleph 1).ord := ⟨code β, hm β⟩
  have hf : Function.Injective f := fun _ _ h => hinj (congrArg Subtype.val h)
  exact hI hf.countable
