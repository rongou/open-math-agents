import OMAStatements.S_mo_264072

open OMA.S_mo_264072

lemma prime_37 : Nat.Prime 37 := by decide

def B7 : Finset (ZMod 37) := {1, 3, 20, 26, 27, 35, 36}

lemma B7_card : B7.card = 7 := by decide

lemma B7_basis : IsDifferenceBasis (B7 : Set (ZMod 37)) := by
  have h : ∀ x : ZMod 37, ∃ a ∈ B7, ∃ b ∈ B7, x = a - b := by decide +kernel
  intro x
  obtain ⟨a, ha, b, hb, hEq⟩ := h x
  exact ⟨a, Finset.mem_coe.mpr ha, b, Finset.mem_coe.mpr hb, hEq⟩

lemma delta_37_le : Delta (ZMod 37) ≤ 7 :=
  Nat.sInf_le ⟨B7, B7_card, B7_basis⟩

def g2 : (ZMod 37)ˣ := Units.mkOfMulEqOne 2 19 (by decide)

lemma g2_val : (g2 : ZMod 37) = 2 := rfl

lemma g2_pow_18_ne : (2 : ZMod 37) ^ 18 ≠ 1 := by decide

lemma g2_pow_12_ne : (2 : ZMod 37) ^ 12 ≠ 1 := by decide

lemma zpowers_g2_top : Subgroup.zpowers g2 = ⊤ := by
  have h : ∀ x : ZMod 37, x ≠ 0 → ∃ i : Fin 36, (2 : ZMod 37) ^ i.1 = x := by decide +kernel
  rw [eq_top_iff]
  intro u _
  have hu0 : (u : ZMod 37) ≠ 0 := by
    intro h0
    have h1 := u.mul_inv
    rw [h0, zero_mul] at h1
    exact absurd h1 (by decide)
  obtain ⟨i, hi⟩ := h (u : ZMod 37) hu0
  refine ⟨(i.1 : ℤ), ?_⟩
  apply Units.ext
  simpa [g2_val] using hi

lemma g2_basis_36 : IsDifferenceBasis (powerSet 37 g2 36) := by
  have h : ∀ x : ZMod 37, ∃ i : Fin 36, ∃ j : Fin 36,
      x = (2 : ZMod 37) ^ (i.1 + 1) - (2 : ZMod 37) ^ (j.1 + 1) := by decide +kernel
  intro x
  obtain ⟨i, j, hij⟩ := h x
  refine ⟨((g2 ^ (i.1 + 1) : (ZMod 37)ˣ) : ZMod 37),
    ⟨i.1 + 1, by omega, by omega, rfl⟩,
    ((g2 ^ (j.1 + 1) : (ZMod 37)ˣ) : ZMod 37),
    ⟨j.1 + 1, by omega, by omega, rfl⟩, ?_⟩
  simpa [g2_val] using hij

lemma pow_ne_one_of_zpowers_top {g : (ZMod 37)ˣ} (hg : Subgroup.zpowers g = ⊤)
    {n : ℕ} (hn : (2 : ZMod 37) ^ n ≠ 1) : (g : ZMod 37) ^ n ≠ 1 := by
  intro hgn
  have hmem : g2 ∈ Subgroup.zpowers g := by rw [hg]; trivial
  obtain ⟨m, hm⟩ := hmem
  have hgn' : g ^ n = 1 := by
    apply Units.ext
    simpa using hgn
  have hg2n : g2 ^ n = 1 := by
    rw [← hm, ← zpow_natCast, ← zpow_mul, mul_comm, zpow_mul, zpow_natCast, hgn', one_zpow]
  have hval : (2 : ZMod 37) ^ n = 1 := by
    have := congrArg (fun z : (ZMod 37)ˣ => (z : ZMod 37)) hg2n
    simpa [g2_val] using this
  exact hn hval

lemma no_basis_8_check :
    ∀ a : ZMod 37, a ^ 18 ≠ 1 → a ^ 12 ≠ 1 →
      ∃ x : ZMod 37, ∀ i : Fin 8, ∀ j : Fin 8,
        x ≠ a ^ (i.1 + 1) - a ^ (j.1 + 1) := by
  decide +kernel

lemma nine_le_beta_37 : 9 ≤ beta 37 := by
  refine le_csInf ⟨36, g2, zpowers_g2_top, g2_basis_36⟩ ?_
  rintro k ⟨g, hg, hbasis⟩
  by_contra hlt
  have hk8 : k ≤ 8 := by omega
  have h18 := pow_ne_one_of_zpowers_top hg g2_pow_18_ne
  have h12 := pow_ne_one_of_zpowers_top hg g2_pow_12_ne
  obtain ⟨x, hx⟩ := no_basis_8_check (g : ZMod 37) h18 h12
  obtain ⟨a, ⟨i, hi1, hik, rfl⟩, b, ⟨j, hj1, hjk, rfl⟩, hEq⟩ := hbasis x
  have hi8 : i - 1 < 8 := by omega
  have hj8 : j - 1 < 8 := by omega
  have hsub := hx ⟨i - 1, hi8⟩ ⟨j - 1, hj8⟩
  have hi_eq : i - 1 + 1 = i := by omega
  have hj_eq : j - 1 + 1 = j := by omega
  rw [hi_eq, hj_eq] at hsub
  exact hsub (by simpa using hEq)


theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_264072.main) := by
  intro h
  have h37 := h 37 prime_37
  have hd := delta_37_le
  have hb := nine_le_beta_37
  omega
