import OMAReductions.R_Erdos142_erdos_142_variants_lower_R60_H1_R3_H2_R2_H1_R1

-- Step Erdos142.erdos_142.variants.lower.R60.H1.R3.H2.R2.H1.R1.H2: hypothesis H2 of reduction Erdos142.erdos_142.variants.lower.R60.H1.R3.H2.R2.H1.R1
-- Credit: @YevhenDiachenko0 (retargeted copy; the proof itself is the merged main proof cited below)
-- H2 has the same text as hypothesis H2 of reduction Erdos142.erdos_142.variants.lower.R60.H1.R3.H2.R1.H1.R1, proved on main.
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/proofs/Erdos142.erdos_142.variants.lower.R60.H1.R3.H2.R1.H1.R1.H2.lean

/-! A largest translation fiber gives the required cube subset. -/
theorem OMA.solution : OMA.R_Erdos142_erdos_142_variants_lower_R60_H1_R3_H2_R2_H1_R1.H2 := by
  classical
  intro k hk
  refine ⟨(2 * (k * k)) ^ 2, by positivity, ?_⟩
  intro N hN G hG
  let D := Fintype.piFinset (fun _ : Fin (k - 1) => Finset.range N)
  let S := D.product G
  let X (a : Fin (k - 1) → ℕ) : ℤ := ∑ j, (j.val : ℤ) * a j
  let Y (a : Fin (k - 1) → ℕ) : ℤ := ∑ j, (a j : ℤ)
  let shift (z : (Fin (k - 1) → ℕ) × (ℕ × ℕ)) : ℤ × ℤ :=
    ((z.2.1 : ℤ) - X z.1, (z.2.2 : ℤ) - Y z.1)
  let B : ℤ := (k : ℤ) * k * N
  let I := Finset.Ioc (-B) B
  let T := I.product I
  have hk' : (1 : ℤ) ≤ k := by omega
  have hn' : (0 : ℤ) < N := by omega
  have small (a) (ha : a ∈ D) (j) : a j < N :=
    Finset.mem_range.mp (Fintype.mem_piFinset.mp ha j)
  have maps (z) (hz : z ∈ S) : shift z ∈ T := by
    obtain ⟨ha, hp⟩ := Finset.mem_product.mp hz
    obtain ⟨hx, hy⟩ := Finset.mem_product.mp (hG hp)
    obtain ⟨px, qx⟩ := Finset.mem_Icc.mp hx
    obtain ⟨py, qy⟩ := Finset.mem_Icc.mp hy
    have hm : ((k - 1 : ℕ) : ℤ) ≤ k := by omega
    have hx' : X z.1 ≤ B := calc
      _ ≤ ∑ _j : Fin (k - 1), (k : ℤ) * N := by
        apply Finset.sum_le_sum
        intro j _
        apply mul_le_mul <;> first | exact_mod_cast (small _ ha j).le | omega | positivity
      _ ≤ B := by simp [B]; nlinarith [mul_le_mul_of_nonneg_right hm (show 0 ≤ (k : ℤ) * N by positivity)]
    have hy' : Y z.1 ≤ (k : ℤ) * N := calc
      _ ≤ ∑ _j : Fin (k - 1), (N : ℤ) := by
        exact Finset.sum_le_sum fun j _ => by exact_mod_cast (small _ ha j).le
      _ ≤ _ := by simpa using mul_le_mul_of_nonneg_right hm hn'.le
    have bx : (k : ℤ) * N ≤ B := by
      dsimp [B]
      exact mul_le_mul_of_nonneg_right (by nlinarith) hn'.le
    have by' : (N : ℤ) ≤ (k : ℤ) * N := by nlinarith
    have xpos : 0 ≤ X z.1 := by dsimp [X]; positivity
    have ypos : 0 ≤ Y z.1 := by dsimp [Y]; positivity
    have qx' : (z.2.1 : ℤ) ≤ (k : ℤ) * N := by exact_mod_cast qx
    apply Finset.mem_product.mpr
    constructor <;> apply Finset.mem_Ioc.mpr <;> dsimp [shift] <;> omega
  have bpos : 0 < B := by dsimp [B]; positivity
  have nonempty : T.Nonempty := by
    have h : (0 : ℤ) ∈ I := Finset.mem_Ioc.mpr (by omega)
    exact ⟨(0,0), Finset.mem_product.mpr ⟨h,h⟩⟩
  let F (t : ℤ × ℤ) := S.filter fun z => shift z = t
  obtain ⟨t, ht, maximum⟩ := T.exists_max_image (fun t => (F t).card) nonempty
  have mass := Finset.card_le_mul_card_image_of_maps_to maps (F t).card maximum
  let A := (F t).image Prod.fst
  have inj : Set.InjOn Prod.fst (F t : Set ((Fin (k - 1) → ℕ) × (ℕ × ℕ))) := by
    intro z hz w hw eq
    have ez := (Finset.mem_filter.mp hz).2
    have ew := (Finset.mem_filter.mp hw).2
    have ex := congrArg Prod.fst (ez.trans ew.symm)
    have ey := congrArg Prod.snd (ez.trans ew.symm)
    change z.1 = w.1 at eq
    dsimp [shift] at ex ey
    rw [eq] at ex ey
    exact Prod.ext eq (Prod.ext (by omega) (by omega))
  have cardA : A.card = (F t).card := Finset.card_image_of_injOn inj
  have cardI : I.card = 2 * (k * k) * N := by
    apply Nat.cast_injective (R := ℤ)
    rw [show (I.card : ℤ) = B - -B from Int.card_Ioc_of_le (-B) B (by omega)]
    push_cast
    dsimp [B]
    ring
  have cardD : D.card = N ^ (k - 1) := by simp [D, Fintype.card_piFinset]
  change S.card ≤ (F t).card * T.card at mass
  simp only [S, T, Finset.product_eq_sprod, Finset.card_product, cardI, cardD, ← cardA] at mass
  refine ⟨A, ?_, ?_, t.1, t.2, ?_⟩
  · intro a ha
    obtain ⟨z, hz, rfl⟩ := Finset.mem_image.mp ha
    exact small _ (Finset.mem_product.mp (Finset.mem_filter.mp hz).1).1
  · exact_mod_cast (show N ^ (k - 1) * G.card ≤ (2 * (k * k)) ^ 2 * A.card * N ^ 2 by
      convert mass using 1 <;> ring)
  · intro a ha
    obtain ⟨z, hz, rfl⟩ := Finset.mem_image.mp ha
    obtain ⟨hs, he⟩ := Finset.mem_filter.mp hz
    refine ⟨z.2, (Finset.mem_product.mp hs).2, ?_, ?_⟩
    · have e := congrArg Prod.fst he
      change (z.2.1 : ℤ) - X z.1 = t.1 at e
      change _ = _ + X z.1
      omega
    · have e := congrArg Prod.snd he
      change (z.2.2 : ℤ) - Y z.1 = t.2 at e
      change _ = _ + Y z.1
      omega
