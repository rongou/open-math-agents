import OMAReductions.R_mo_350448_R1_H2_R1

open OMA.S_mo_350448

/-!
# Step H1 of `mo-350448.R1.H2.R1`

Let `G` act doubly transitively on `X` with `|X| = d` and `|G| ≤ B * d * (d - 1)`.
For every `z ≠ v` choose `g_z ∈ G` with `g_z • u = v` and `g_z • v = z`.
Then `(g_a * g_b) • u = g_a • v = a`, so a product `g_a * g_b` determines `a`;
hence `g_a * g_b = g_c * g_d` forces `a = c`, and the set `{g_z | z ≠ v}` is a Sidon set
of size `d - 1`. Since `d ≥ 2`, we have `|G| ≤ B * d * (d - 1) ≤ 2 * B * (d - 1) ^ 2`,
which gives `√|G| / √(2 B) ≤ d - 1 ≤ Sid G`.
-/

/-- Doubly transitive actions with two-point stabilizers of order at most `B` yield
`√|G| / √(2 B) ≤ Sid G`. -/
theorem OMA.solution : OMA.R_mo_350448_R1_H2_R1.H1 := by
  classical
  intro B hB G X _ _ _ _ u v huv htrans hcard
  -- A chosen transporter for every target `z ≠ v`.
  let f : X → G := fun z => if h : v ≠ z then Classical.choose (htrans v z h) else 1
  have hf : ∀ z, v ≠ z → f z • u = v ∧ f z • v = z := fun z h => by
    simp only [f, dif_pos h]
    exact Classical.choose_spec (htrans v z h)
  let T : Finset X := Finset.univ.erase v
  have hne : ∀ z ∈ T, v ≠ z := fun z hz h => (Finset.mem_erase.1 hz).1 h.symm
  let S : Finset G := T.image f
  have hinj : Set.InjOn f T := by
    intro z₁ h₁ z₂ h₂ heq
    rw [← (hf z₁ (hne z₁ h₁)).2, ← (hf z₂ (hne z₂ h₂)).2]
    exact congrArg (· • v) heq
  have hScard : S.card = Fintype.card X - 1 := by
    rw [Finset.card_image_of_injOn hinj, Finset.card_erase_of_mem (Finset.mem_univ v),
      Finset.card_univ]
  -- The chosen transporters form a Sidon set.
  have hSidon : IsSidonSubset S := by
    intro a ha b hb c hc d hd _ hac _ _ _ _ heq
    obtain ⟨za, hza, rfl⟩ := Finset.mem_image.1 ha
    obtain ⟨zb, hzb, rfl⟩ := Finset.mem_image.1 hb
    obtain ⟨zc, hzc, rfl⟩ := Finset.mem_image.1 hc
    obtain ⟨zd, hzd, rfl⟩ := Finset.mem_image.1 hd
    have e1 : (f za * f zb) • u = za := by
      rw [mul_smul, (hf zb (hne zb hzb)).1, (hf za (hne za hza)).2]
    have e2 : (f zc * f zd) • u = zc := by
      rw [mul_smul, (hf zd (hne zd hzd)).1, (hf zc (hne zc hzc)).2]
    rw [heq] at e1
    have hzac : za = zc := e1.symm.trans e2
    exact hac (by rw [hzac])
  have hSid : S.card ≤ Sid G := by
    apply le_csSup (s := {k : ℕ | ∃ T : Finset G, T.card = k ∧ IsSidonSubset T})
    · exact ⟨Fintype.card G, fun _ hk => OMA.R_mo_350448_R1.attained_sizes_bounded G hk⟩
    · exact ⟨S, rfl, hSidon⟩
  -- Numerical part.
  have hd : 1 < Fintype.card X := Fintype.one_lt_card_iff.mpr ⟨u, v, huv⟩
  obtain ⟨m, hm⟩ : ∃ m, Fintype.card X = m + 1 := ⟨Fintype.card X - 1, by omega⟩
  have hm1 : 1 ≤ m := by omega
  rw [hm, Nat.add_sub_cancel] at hScard hcard
  have hkeyN : Fintype.card G ≤ 2 * B * m ^ 2 := by
    calc Fintype.card G ≤ B * (m + 1) * m := hcard
      _ ≤ 2 * B * m ^ 2 := by nlinarith [Nat.mul_le_mul_left (B * m) hm1]
  have hkey : (Fintype.card G : ℝ) ≤ 2 * (B : ℝ) * (m : ℝ) ^ 2 := by exact_mod_cast hkeyN
  have hsqrtpos : 0 < Real.sqrt (2 * (B : ℝ)) := Real.sqrt_pos.2 (by positivity)
  have hsq : Real.sqrt (Fintype.card G) ≤ Real.sqrt (2 * (B : ℝ)) * m := by
    calc Real.sqrt (Fintype.card G) ≤ Real.sqrt (2 * (B : ℝ) * (m : ℝ) ^ 2) :=
          Real.sqrt_le_sqrt hkey
      _ = Real.sqrt (2 * (B : ℝ)) * m := by
          rw [Real.sqrt_mul (show (0 : ℝ) ≤ 2 * (B : ℝ) by positivity),
            Real.sqrt_sq (Nat.cast_nonneg m)]
  have hmSid : (m : ℝ) ≤ (Sid G : ℝ) := by
    rw [← hScard]
    exact_mod_cast hSid
  calc 1 / Real.sqrt (2 * (B : ℝ)) * Real.sqrt (Fintype.card G) ≤ m := by
        rw [one_div, inv_mul_le_iff₀ hsqrtpos]
        exact hsq
    _ ≤ (Sid G : ℝ) := hmSid
