import OMAStatements.S_erdos_1172

/-!
# Erdős Problem 1172 — Reduction R2

Credit: @bigdegenenergy

We reduce Erdős Problem 1172 (`OMA.S_erdos_1172.main`) to three independent partition-calculus
hypotheses:

* `H1`: The balanced Erdős–Rado case at `ℵ₁`, stating that `2 ^ ℵ₁ = ℵ₂` implies
  `ω₃ → (ω₂, ω₂)²`. Under GCH (`2 ^ ℵ₁ = ℵ₂`), downward monotonicity of `OrdinalRamsey` along
  `ω₁ + 2 ≤ ω₂` yields the first Erdős–Hajnal relation `ω₃ → (ω₂, ω₁ + 2)²`.
* `H2`: The open Erdős–Hajnal partition relation `GCH → ω₃ → (ω₂ + ω₁, ω₂ + ω)²`.
* `H3`: The open Erdős–Hajnal partition relation `GCH → ω₂ → (ω₁ ^ (ω + 2) + 2, ω₁ + 2)²`.
-/

namespace OMA.R_erdos_1172_R2

open Cardinal Ordinal

/-- Special case of the Erdős–Rado partition theorem at `ℵ₁`: assuming `2 ^ ℵ₁ = ℵ₂`, every
red/blue colouring of pairs in `ω₃` admits a monochromatic clique of order type `ω₂`. -/
def H1 : Prop :=
  (2 : Cardinal.{0}) ^ ℵ_ 1 = ℵ_ 2 →
    OMA.S_erdos_1172.OrdinalRamsey (ω_ 3) (ω_ 2) (ω_ 2)

/-- First open Erdős–Hajnal relation on `ω₃`: under GCH, `ω₃ → (ω₂ + ω₁, ω₂ + ω)²`. -/
def H2 : Prop :=
  OMA.S_erdos_1172.GCH →
    OMA.S_erdos_1172.OrdinalRamsey (ω_ 3) (ω_ 2 + ω_ 1) (ω_ 2 + ω)

/-- Second open Erdős–Hajnal relation on `ω₂`: under GCH, `ω₂ → (ω₁ ^ (ω + 2) + 2, ω₁ + 2)²`. -/
def H3 : Prop :=
  OMA.S_erdos_1172.GCH →
    OMA.S_erdos_1172.OrdinalRamsey (ω_ 2) (ω_ 1 ^ (ω + 2) + 2) (ω_ 1 + 2)

/-- Every subset `s` of `α.ToType` contains an initial segment of any prescribed order type
`β ≤ orderTypeOf s`. -/
lemma exists_subset_orderTypeOf_eq {α β : Ordinal.{0}} {s : Set α.ToType}
    (hβ : β ≤ OMA.S_erdos_1172.orderTypeOf s) :
    ∃ t : Set α.ToType, t ⊆ s ∧ OMA.S_erdos_1172.orderTypeOf t = β := by
  rcases hβ.eq_or_lt with rfl | hlt
  · exact ⟨s, Set.Subset.rfl, rfl⟩
  · obtain ⟨x, hx⟩ := Ordinal.typein_surj ((· < ·) : s → s → Prop) hlt
    refine ⟨{y : α.ToType | y ∈ s ∧ y < x.1}, fun _ hy => hy.1, ?_⟩
    have e : {y : α.ToType | y ∈ s ∧ y < x.1} ≃o Set.Iio x :=
      { toFun := fun z => ⟨⟨z.1, z.2.1⟩, z.2.2⟩
        invFun := fun u => ⟨u.1.1, u.1.2, u.2⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl
        map_rel_iff' := fun {_ _} => Iff.rfl }
    exact (OrderIso.ordinalType_congr e).trans ((Ordinal.type_Iio_lt x).trans hx)

/-- Downward monotonicity of `OrdinalRamsey` in both target order types. -/
lemma ordinalRamsey_mono {α β β' γ γ' : Ordinal.{0}}
    (hβ : β' ≤ β) (hγ : γ' ≤ γ)
    (h : OMA.S_erdos_1172.OrdinalRamsey α β γ) :
    OMA.S_erdos_1172.OrdinalRamsey α β' γ' := by
  intro red blue hcompl
  rcases h red blue hcompl with ⟨s, hs, htype⟩ | ⟨s, hs, htype⟩
  · obtain ⟨t, hts, ht⟩ := exists_subset_orderTypeOf_eq (htype ▸ hβ)
    exact Or.inl ⟨t, hs.subset hts, ht⟩
  · obtain ⟨t, hts, ht⟩ := exists_subset_orderTypeOf_eq (htype ▸ hγ)
    exact Or.inr ⟨t, hs.subset hts, ht⟩

/-- Specialising `GCH` at ordinal `1` yields `2 ^ ℵ₁ = ℵ₂`. -/
lemma gch_aleph_one (hgch : OMA.S_erdos_1172.GCH) :
    (2 : Cardinal.{0}) ^ ℵ_ 1 = ℵ_ 2 := by
  simpa [Order.succ_eq_add_one, one_add_one_eq_two] using hgch 1

/-- Because `ω₂` is a limit ordinal strictly above `ω₁`, we have `ω₁ + 2 ≤ ω₂`. -/
lemma omega_one_add_two_le_omega_two :
    (ω_ 1 : Ordinal.{0}) + 2 ≤ ω_ 2 := by
  have h12 : (ω_ 1 : Ordinal.{0}) < ω_ 2 := Ordinal.omega_lt_omega.mpr one_lt_two
  have hlim : Order.IsSuccLimit (ω_ 2 : Ordinal.{0}) := Cardinal.isSuccLimit_omega 2
  have hlt : (ω_ 1 : Ordinal.{0}) + (2 : ℕ) < ω_ 2 := hlim.add_natCast_lt h12 2
  rw [Nat.cast_two] at hlt
  exact hlt.le

/-- Combining the Erdős–Rado special case `H1` (via `GCH` at `ℵ₁` and downward monotonicity of
`OrdinalRamsey` along `ω₁ + 2 ≤ ω₂`) with the complementary open relations `H2` and `H3` yields
`OMA.S_erdos_1172.main`. -/
theorem main : H1 → H2 → H3 → type_of% @OMA.S_erdos_1172.main := by
  intro h1 h2 h3 hgch
  refine ⟨?_, h2 hgch, h3 hgch⟩
  exact ordinalRamsey_mono le_rfl omega_one_add_two_le_omega_two (h1 (gch_aleph_one hgch))

end OMA.R_erdos_1172_R2
