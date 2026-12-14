import OMAStatements.S_mo_149208

namespace B6mo149208

open Pointwise

abbrev V := Fin 2 → ZMod 2

def A0 : Finset V := {![0, 0], ![1, 0], ![0, 1]}

theorem two_A0 : (2 • A0) = Finset.univ := by
  rw [two_nsmul]
  decide

theorem card_A0 : A0.card = 3 := by decide

theorem card_V : Nat.card V = 4 := by
  rw [Nat.card_eq_fintype_card]; simp

theorem mA0 (m : ℕ) (hm : 2 ≤ m) : (m • A0) = Finset.univ := by
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le' hm
  rw [add_nsmul, two_A0]
  obtain ⟨a, ha⟩ : (j • A0).Nonempty :=
    Finset.Nonempty.nsmul ⟨![0, 0], by simp [A0]⟩
  rw [Finset.eq_univ_iff_forall]
  intro x
  exact Finset.mem_add.2 ⟨a, ha, x - a, Finset.mem_univ _, by abel⟩

theorem cardm (m : ℕ) (hm : 2 ≤ m) : (((m • A0)).card : ℚ) = 4 := by
  simp [mA0 m hm, V]

theorem ratio (k : ℕ) (hk : 1 ≤ k) :
    (((2 ^ (k + 1) • A0 : Finset V)).card : ℚ) / ((2 ^ k • A0 : Finset V)).card ≤
      (((2 ^ k • A0 : Finset V)).card : ℚ) / ((2 ^ (k - 1) • A0 : Finset V)).card := by
  have grow (j : ℕ) (hj : 1 ≤ j) := cardm _ (Nat.le_self_pow (by omega : j ≠ 0) 2)
  rw [grow _ (by omega), grow k hk]
  by_cases h : k=1
  · subst k; norm_num [card_A0]
  · rw [grow _ (by omega)]

theorem not_coset : ¬ ∃ H : AddSubgroup V, ∃ g : V,
      (A0 : Set V) = g +ᵥ (H : Set V) := by
  rintro ⟨H, g, h⟩
  have h1 : (A0 : Set V).ncard = 3 := by
    simpa using card_A0
  have h2 : (g +ᵥ (H : Set V)).ncard = (H : Set V).ncard := by
    rw [← Set.image_vadd]
    exact Set.ncard_image_of_injective _ (add_right_injective g)
  have h3 : Nat.card H = (H : Set V).ncard := Nat.card_coe_set_eq (H : Set V)
  have h4 : Nat.card H ∣ Nat.card V := AddSubgroup.card_addSubgroup_dvd_card H
  rw [h, h2, ← h3] at h1
  rw [card_V, h1] at h4
  omega

end B6mo149208

open B6mo149208

theorem OMA.solution : type_of% @OMA.S_mo_149208.main :=
  ⟨2, A0, ⟨![0, 0], by simp [A0]⟩, not_coset,
    fun k hk => ratio k hk⟩
