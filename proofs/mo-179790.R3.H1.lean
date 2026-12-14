import OMAReductions.R_mo_179790_R3

/-!
# Proof of mo-179790.R3.H1

Credit: @bigdegenenergy

Every totally ordered poset with the fixed point property is Dedekind-complete:
every subset has a least upper bound.
-/

private lemma exists_strict_inc_monotone_of_no_max {S : Type*} [PartialOrder S]
    (hTot : ∀ a b : S, a ≤ b ∨ b ≤ a) (hNoMax : ∀ x : S, ∃ y : S, x < y) :
    ∃ f : S →o S, ∀ x : S, x < f x := by
  let C : Set S := {c : S | ∀ z : S, WellOrderingRel z c → z < c}
  have hwf : WellFounded (WellOrderingRel : S → S → Prop) := WellOrderingRel.isWellOrder.wf
  have hC_cofinal : ∀ x : S, ∃ c ∈ C, x < c := by
    intro x
    obtain ⟨y, hy⟩ := hNoMax x
    let E : Set S := {z : S | x < z}
    have hE : E.Nonempty := ⟨y, hy⟩
    let m := hwf.min E hE
    have hmE : m ∈ E := hwf.min_mem E hE
    refine ⟨m, ?_, hmE⟩
    intro z hzm
    have hzE : z ∉ E := fun hz => hwf.not_lt_min E hz hzm
    have hzx : z ≤ x := by
      rcases hTot x z with hxz | hzx
      · rcases eq_or_lt_of_le hxz with rfl | hlt
        · exact le_rfl
        · exact False.elim (hzE hlt)
      · exact hzx
    exact lt_of_le_of_lt hzx hmE
  have hC_min : ∀ T : Set S, T ⊆ C → T.Nonempty → ∃ m ∈ T, ∀ t ∈ T, m ≤ t := by
    intro T hTC hT
    let m := hwf.min T hT
    have hmT : m ∈ T := hwf.min_mem T hT
    refine ⟨m, hmT, fun t ht => ?_⟩
    rcases hTot m t with hmt | htm
    · exact hmt
    · rcases eq_or_lt_of_le htm with rfl | hlt
      · exact le_rfl
      · exfalso
        rcases trichotomous_of WellOrderingRel t m with h1 | rfl | h2
        · exact hwf.not_lt_min T ht h1
        · exact lt_irrefl _ hlt
        · exact lt_asymm hlt ((hTC ht) m h2)
  have hex : ∀ x : S, ∃ m ∈ {c ∈ C | x < c}, ∀ c' ∈ {c ∈ C | x < c}, m ≤ c' := by
    intro x
    obtain ⟨c, hcC, hxc⟩ := hC_cofinal x
    exact hC_min {c ∈ C | x < c} (fun _ h => h.1) ⟨c, hcC, hxc⟩
  let f : S → S := fun x => (hex x).choose
  have hf_mem : ∀ x : S, f x ∈ C ∧ x < f x := fun x => (hex x).choose_spec.1
  have hf_min : ∀ x : S, ∀ c' ∈ C, x < c' → f x ≤ c' :=
    fun x c' hc' hxc' => (hex x).choose_spec.2 c' ⟨hc', hxc'⟩
  refine ⟨⟨f, fun x y hxy => ?_⟩, fun x => (hf_mem x).2⟩
  exact hf_min x (f y) (hf_mem y).1 (lt_of_le_of_lt hxy (hf_mem y).2)

private lemma exists_strict_dec_monotone_of_no_min {S : Type*} [PartialOrder S]
    (hTot : ∀ a b : S, a ≤ b ∨ b ≤ a) (hNoMin : ∀ x : S, ∃ y : S, y < x) :
    ∃ f : S →o S, ∀ x : S, f x < x := by
  have hTotDual : ∀ a b : Sᵒᵈ, a ≤ b ∨ b ≤ a :=
    fun a b => hTot (OrderDual.ofDual b) (OrderDual.ofDual a)
  have hNoMaxDual : ∀ x : Sᵒᵈ, ∃ y : Sᵒᵈ, x < y := fun x =>
    let ⟨y, hy⟩ := hNoMin (OrderDual.ofDual x)
    ⟨OrderDual.toDual y, hy⟩
  obtain ⟨g, hg⟩ := exists_strict_inc_monotone_of_no_max hTotDual hNoMaxDual
  exact ⟨g.dual, fun x => hg (OrderDual.toDual x)⟩

theorem OMA.solution : OMA.R_mo_179790_R3.H1 := by
  intro P _ hTot hFPP s
  by_contra hNoLUB
  let A : Set P := {x : P | x ∉ upperBounds s}
  let B : Set P := upperBounds s
  have hAB : ∀ a ∈ A, ∀ b ∈ B, a < b := by
    intro a ha b hb
    have hnot : ∃ y ∈ s, ¬ (y ≤ a) := by
      by_contra hall
      apply ha
      intro y hy
      by_contra hya
      exact hall ⟨y, hy, hya⟩
    obtain ⟨y, hys, hya⟩ := hnot
    have hay : a < y := by
      rcases hTot.total a y with hay | hya'
      · exact lt_of_le_of_ne hay (fun h => hya (h ▸ le_rfl))
      · exact False.elim (hya hya')
    exact lt_of_lt_of_le hay (hb hys)
  have hA_no_max : ∀ a : A, ∃ a' : A, a < a' := by
    intro ⟨a, ha⟩
    have hnot : ∃ y ∈ s, ¬ (y ≤ a) := by
      by_contra hall
      apply ha
      intro y hy
      by_contra hya
      exact hall ⟨y, hy, hya⟩
    obtain ⟨y, hys, hya⟩ := hnot
    have hay : a < y := by
      rcases hTot.total a y with hay | hya'
      · exact lt_of_le_of_ne hay (fun h => hya (h ▸ le_rfl))
      · exact False.elim (hya hya')
    have hyA : y ∈ A := by
      intro hyB
      apply hNoLUB
      exact ⟨y, hyB, fun z hz => hz hys⟩
    exact ⟨⟨y, hyA⟩, hay⟩
  have hB_no_min : ∀ b : B, ∃ b' : B, b' < b := by
    intro ⟨b, hb⟩
    have hnot : ∃ b' ∈ upperBounds s, ¬ (b ≤ b') := by
      by_contra hall
      apply hNoLUB
      refine ⟨b, hb, fun b' hb' => ?_⟩
      by_contra hbb'
      exact hall ⟨b', hb', hbb'⟩
    obtain ⟨b', hb'B, hbb'⟩ := hnot
    have hb'b : b' < b := by
      rcases hTot.total b' b with hb'b | hbb''
      · exact lt_of_le_of_ne hb'b (fun h => hbb' (h ▸ le_rfl))
      · exact False.elim (hbb' hbb'')
    exact ⟨⟨b', hb'B⟩, hb'b⟩
  have hTotA : ∀ a₁ a₂ : A, a₁ ≤ a₂ ∨ a₂ ≤ a₁ := fun a₁ a₂ => hTot.total a₁.1 a₂.1
  have hTotB : ∀ b₁ b₂ : B, b₁ ≤ b₂ ∨ b₂ ≤ b₁ := fun b₁ b₂ => hTot.total b₁.1 b₂.1
  obtain ⟨fA, hfA⟩ := exists_strict_inc_monotone_of_no_max hTotA hA_no_max
  obtain ⟨fB, hfB⟩ := exists_strict_dec_monotone_of_no_min hTotB hB_no_min
  classical
  let f : P → P := fun x => if hx : x ∈ A then (fA ⟨x, hx⟩).1 else (fB ⟨x, not_not.mp hx⟩).1
  have hf_mono : Monotone f := by
    intro x y hxy
    by_cases hx : x ∈ A <;> by_cases hy : y ∈ A
    · simp only [f, dif_pos hx, dif_pos hy]
      exact fA.monotone hxy
    · simp only [f, dif_pos hx, dif_neg hy]
      exact le_of_lt (hAB _ (fA ⟨x, hx⟩).2 _ (fB ⟨y, not_not.mp hy⟩).2)
    · exfalso
      exact lt_irrefl x (lt_of_le_of_lt hxy (hAB y hy x (not_not.mp hx)))
    · simp only [f, dif_neg hx, dif_neg hy]
      exact fB.monotone hxy
  obtain ⟨x₀, hx₀⟩ := hFPP ⟨f, hf_mono⟩
  change f x₀ = x₀ at hx₀
  by_cases hx : x₀ ∈ A
  · simp only [f, dif_pos hx] at hx₀
    have hlt : x₀ < (fA ⟨x₀, hx⟩).1 := hfA ⟨x₀, hx⟩
    rw [hx₀] at hlt
    exact lt_irrefl x₀ hlt
  · simp only [f, dif_neg hx] at hx₀
    have hlt : (fB ⟨x₀, not_not.mp hx⟩).1 < x₀ := hfB ⟨x₀, not_not.mp hx⟩
    rw [hx₀] at hlt
    exact lt_irrefl x₀ hlt
