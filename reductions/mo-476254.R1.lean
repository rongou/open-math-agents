import OMAStatements.S_mo_476254

/- Credit: @bigdegenenergy

The special case is the whole class of finite nonempty commutative aperiodic
semigroups. Aperiodicity is expressed by eventual stabilization of the positive
powers of each element. The two remaining estimates concern the zero-free
classes relative to their respective sectors, not relative to all semigroups.
Multiplicative bounds also make sense when a sector is empty.
-/

namespace OMA.R_mo_476254_R1

open OMA.S_mo_476254
open Filter
open scoped Function

/-- The commutative aperiodic sector has no exceptions at positive orders. -/
def H1 : Prop :=
  ∀ (n : ℕ) (op : Fin n → Fin n → Fin n),
    0 < n → Assoc op → (∀ a b, op a b = op b a) →
    (∀ a, ∃ k : ℕ, op a (((op a)^[k]) a) = ((op a)^[k]) a) → HasZero op

/-- Within the commutative sector with nonstabilizing powers, the zero-free
isomorphism classes have vanishing relative density. -/
def H2 : Prop :=
  let p := fun (n : ℕ) (op : Fin n → Fin n → Fin n) =>
    (∀ a b, op a b = op b a) ∧
      ¬ (∀ a, ∃ k : ℕ, op a (((op a)^[k]) a) = ((op a)^[k]) a)
  ∀ ε : ℝ, 0 < ε → ∀ᶠ n : ℕ in atTop,
    (Nat.card (Quot fun s t : {op // Assoc op ∧ p n op ∧ ¬ HasZero op} =>
      Iso s.1 t.1) : ℝ) ≤ ε *
    (Nat.card (Quot fun s t : {op // Assoc op ∧ p n op} => Iso s.1 t.1) : ℝ)

/-- Within the noncommutative sector, the zero-free isomorphism classes have
vanishing relative density. -/
def H3 : Prop :=
  let p := fun (n : ℕ) (op : Fin n → Fin n → Fin n) => ¬ (∀ a b, op a b = op b a)
  ∀ ε : ℝ, 0 < ε → ∀ᶠ n : ℕ in atTop,
    (Nat.card (Quot fun s t : {op // Assoc op ∧ p n op ∧ ¬ HasZero op} =>
      Iso s.1 t.1) : ℝ) ≤ ε *
    (Nat.card (Quot fun s t : {op // Assoc op ∧ p n op} => Iso s.1 t.1) : ℝ)

/-- Multiply individual fixed-point witnesses to obtain a common fixed point.
The finite-set induction starts with any element, so no identity is needed. -/
theorem commutative_aperiodic_zero : H1 := by
  classical
  intro n op hn ha hc hp
  have fixed (s : Finset (Fin n)) : ∃ z, ∀ a ∈ s, op a z = z := by
    induction s using Finset.induction_on with
    | empty => exact ⟨⟨0, hn⟩, by simp⟩
    | @insert a s _ ih =>
      obtain ⟨z, hz⟩ := ih
      obtain ⟨k, hk⟩ := hp a
      let y := ((op a)^[k]) a
      refine ⟨op y z, ?_⟩
      intro b hb
      rcases Finset.mem_insert.mp hb with rfl | hb
      · rw [← ha, show op b y = y from hk]
      · calc
          op b (op y z) = op (op b y) z := (ha _ _ _).symm
          _ = op y (op b z) := by rw [hc b y, ha]
          _ = op y z := by rw [hz b hb]
  obtain ⟨z, hz⟩ := fixed Finset.univ
  exact ⟨z, fun a => ⟨hz a (Finset.mem_univ a), (hc z a).trans (hz a (Finset.mem_univ a))⟩⟩

private theorem iso_equivalence (n : ℕ) :
    Equivalence (@Iso n) := by
  constructor
  · intro a
    exact ⟨Equiv.refl _, fun _ _ => rfl⟩
  · rintro a b ⟨σ, hσ⟩
    refine ⟨σ.symm, fun x y => σ.injective ?_⟩
    simpa using (hσ (σ.symm x) (σ.symm y)).symm
  · rintro a b c ⟨σ, hσ⟩ ⟨τ, hτ⟩
    refine ⟨σ.trans τ, fun x y => ?_⟩
    change τ (σ (a x y)) = c (τ (σ x)) (τ (σ y))
    rw [hσ, hτ]

private theorem quot_card_mono {α : Type*} [Finite α] {r : α → α → Prop}
    (hr : Equivalence r) {p q : α → Prop} (hpq : ∀ x, p x → q x) :
    Nat.card (Quot fun x y : Subtype p => r x.1 y.1) ≤
      Nat.card (Quot fun x y : Subtype q => r x.1 y.1) := by
  let f : (Quot fun x y : Subtype p => r x.1 y.1) →
      (Quot fun x y : Subtype q => r x.1 y.1) :=
    Quot.lift (fun x : Subtype p => Quot.mk _ ⟨x.1, hpq x.1 x.2⟩)
      (fun _ _ h => Quot.sound h)
  apply Nat.card_le_card_of_injective f
  rintro ⟨x⟩ ⟨y⟩ h
  apply Quot.sound
  have hq : Equivalence (fun x y : Subtype q => r x.1 y.1) :=
    ⟨fun x => hr.refl x.1, fun h => hr.symm h, fun h j => hr.trans h j⟩
  exact hq.eqvGen_iff.mp (Quot.eqvGen_exact h)

/-- Quotient counts are subadditive for a cover of the representatives. -/
private theorem quot_card_cover {α : Type*} [Finite α] {r : α → α → Prop}
    {p q s t : α → Prop} (hp : ∀ x, p x → t x) (hq : ∀ x, q x → t x)
    (hs : ∀ x, s x → t x) (hc : ∀ x, t x → p x ∨ q x ∨ s x) :
    Nat.card (Quot fun x y : Subtype t => r x.1 y.1) ≤
      Nat.card (Quot fun x y : Subtype p => r x.1 y.1) +
      Nat.card (Quot fun x y : Subtype q => r x.1 y.1) +
      Nat.card (Quot fun x y : Subtype s => r x.1 y.1) := by
  let f (u : α → Prop) (hu : ∀ x, u x → t x) :
      (Quot fun x y : Subtype u => r x.1 y.1) →
      (Quot fun x y : Subtype t => r x.1 y.1) :=
    Quot.lift (fun x : Subtype u => Quot.mk _ ⟨x.1, hu x.1 x.2⟩)
      (fun _ _ h => Quot.sound h)
  have hf : Function.Surjective (Sum.elim (Sum.elim (f p hp) (f q hq)) (f s hs)) := by
    rintro ⟨x⟩
    rcases hc x.1 x.2 with h | h | h
    · exact ⟨Sum.inl (Sum.inl (Quot.mk _ ⟨x.1, h⟩)), rfl⟩
    · exact ⟨Sum.inl (Sum.inr (Quot.mk _ ⟨x.1, h⟩)), rfl⟩
    · exact ⟨Sum.inr (Quot.mk _ ⟨x.1, h⟩), rfl⟩
  simpa only [Nat.card_sum] using Nat.card_le_card_of_surjective _ hf

private theorem total_pos (n : ℕ) (hn : 0 < n) : (0 : ℝ) < classes n := by
  let x : Fin n := ⟨0, hn⟩
  letI : Nonempty (Quot fun s t : {op : Fin n → Fin n → Fin n // Assoc op} =>
      Iso s.1 t.1) := ⟨Quot.mk _ ⟨fun _ _ => x, fun _ _ _ => rfl⟩⟩
  exact_mod_cast (show 0 < classes n from Nat.card_pos)

private theorem sector_le_total {n : ℕ} (p : (Fin n → Fin n → Fin n) → Prop) :
    (Nat.card (Quot fun s t : {op // Assoc op ∧ p op} => Iso s.1 t.1) : ℝ) ≤
      classes n := by
  exact_mod_cast quot_card_mono (iso_equivalence n)
    (p := fun op => Assoc op ∧ p op) (q := Assoc) (fun _ h => h.1)

/-- The good classes inject into the total, and the good classes together with
both zero-free sectors cover the total. The sector bounds then control the
missing fraction even if the sectors have very different sizes. -/
theorem main : H1 → H2 → H3 → type_of% @OMA.S_mo_476254.main := by
  classical
  intro h1 h2 h3
  let C (n : ℕ) (op : Fin n → Fin n → Fin n) :=
    (∀ a b, op a b = op b a) ∧
      ¬ (∀ a, ∃ k : ℕ, op a (((op a)^[k]) a) = ((op a)^[k]) a)
  let N (n : ℕ) (op : Fin n → Fin n → Fin n) := ¬ (∀ a b, op a b = op b a)
  change (∀ ε : ℝ, 0 < ε → ∀ᶠ n : ℕ in atTop,
    (Nat.card (Quot fun s t : {op // Assoc op ∧ C n op ∧ ¬ HasZero op} =>
      Iso s.1 t.1) : ℝ) ≤ ε *
    (Nat.card (Quot fun s t : {op // Assoc op ∧ C n op} => Iso s.1 t.1) : ℝ)) at h2
  change (∀ ε : ℝ, 0 < ε → ∀ᶠ n : ℕ in atTop,
    (Nat.card (Quot fun s t : {op // Assoc op ∧ N n op ∧ ¬ HasZero op} =>
      Iso s.1 t.1) : ℝ) ≤ ε *
    (Nat.card (Quot fun s t : {op // Assoc op ∧ N n op} => Iso s.1 t.1) : ℝ)) at h3
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  have hδ : 0 < ε / 4 := by positivity
  have hnpos : ∀ᶠ n : ℕ in atTop, 0 < n := eventually_gt_atTop 0
  filter_upwards [h2 (ε / 4) hδ, h3 (ε / 4) hδ, hnpos] with n hC hN hn
  let B₂ := Nat.card (Quot fun s t : {op // Assoc op ∧ C n op ∧ ¬ HasZero op} =>
    Iso s.1 t.1)
  let B₃ := Nat.card (Quot fun s t : {op // Assoc op ∧ N n op ∧ ¬ HasZero op} =>
    Iso s.1 t.1)
  have hcover : classes n ≤ classesWithZero n + B₂ + B₃ := by
    apply quot_card_cover (r := @Iso n) (fun _ h => h.1) (fun _ h => h.1) (fun _ h => h.1)
    intro op ha
    by_cases hz : HasZero op
    · exact Or.inl ⟨ha, hz⟩
    · by_cases hc : ∀ a b, op a b = op b a
      · exact Or.inr (Or.inl ⟨ha, ⟨hc, fun hp => hz (h1 n op hn ha hc hp)⟩, hz⟩)
      · exact Or.inr (Or.inr ⟨ha, hc, hz⟩)
  have hcoverR : (classes n : ℝ) ≤ (classesWithZero n : ℝ) + B₂ + B₃ := by
    exact_mod_cast hcover
  have hB₂ : (B₂ : ℝ) ≤ (ε / 4) * classes n :=
    hC.trans (mul_le_mul_of_nonneg_left (sector_le_total (C n)) hδ.le)
  have hB₃ : (B₃ : ℝ) ≤ (ε / 4) * classes n :=
    hN.trans (mul_le_mul_of_nonneg_left (sector_le_total (N n)) hδ.le)
  have ht := total_pos n hn
  have hg : (classesWithZero n : ℝ) ≤ classes n := sector_le_total HasZero
  have hupper : (classesWithZero n : ℝ) / classes n ≤ 1 := (div_le_one ht).mpr hg
  have hlower : 1 - ε < (classesWithZero n : ℝ) / classes n := by
    apply (lt_div_iff₀ ht).mpr
    have hprod : 0 < ε * (classes n : ℝ) := mul_pos hε ht
    linarith [hcoverR, hB₂, hB₃]
  rw [Real.dist_eq, abs_of_nonpos (sub_nonpos.mpr hupper)]
  linarith

end OMA.R_mo_476254_R1
