import OMAReductions.R_oeis_a328825_R1

-- Step oeis-a328825.R1.H2: hypothesis H2 of reduction oeis-a328825.R1
-- Credit: @sashaMSU

open OMA.S_oeis_a328825

private def goodForm (n : ℕ) (f : ℤ × ℤ × ℤ) : Bool :=
  decide (f.2.1 ^ 2 - 4 * f.1 * f.2.2 = -(n : ℤ) ∧
    Int.gcd f.1 (Int.gcd f.2.1 f.2.2) = 1 ∧
    |f.2.1| ≤ f.1 ∧ f.1 ≤ f.2.2 ∧
    ((|f.2.1| = f.1 ∨ f.1 = f.2.2) → 0 ≤ f.2.1))

private lemma goodForm_iff (n : ℕ) (f : ℤ × ℤ × ℤ) :
    goodForm n f = true ↔ f ∈ reducedForms n := by
  simp only [goodForm, decide_eq_true_eq, reducedForms, Set.mem_ofPred_eq]

private def completeForm (n : ℕ) : (ℕ × ℕ) ↪ (ℤ × ℤ × ℤ) where
  toFun p :=
    let a := (p.1 : ℤ) + 1
    let b := (p.2 : ℤ) - 18
    (a, b, (b ^ 2 + n) / (4 * a))
  inj' := by
    intro p q h
    have ha := congrArg (fun f : ℤ × ℤ × ℤ => f.1) h
    have hb := congrArg (fun f : ℤ × ℤ × ℤ => f.2.1) h
    change (p.1 : ℤ) + 1 = (q.1 : ℤ) + 1 at ha
    change (p.2 : ℤ) - 18 = (q.2 : ℤ) - 18 at hb
    exact Prod.ext (by omega) (by omega)

private def candidates (n : ℕ) : Finset (ℤ × ℤ × ℤ) :=
  (((Finset.range 18) ×ˢ (Finset.range 37)).map (completeForm n)).filter
    (fun f => goodForm n f = true)

private lemma candidates_eq (n : ℕ) (hn : 0 < n) (hnmax : n ≤ 907) :
    reducedForms n = (candidates n : Set (ℤ × ℤ × ℤ)) := by
  ext f
  change f ∈ reducedForms n ↔ f ∈ candidates n
  unfold candidates
  rw [Finset.mem_filter]
  refine ⟨fun hf => ⟨?_, (goodForm_iff n f).mpr hf⟩, fun hf => (goodForm_iff n f).mp hf.2⟩
  rcases f with ⟨a, b, c⟩
  simp only [reducedForms, Set.mem_ofPred_eq] at hf
  obtain ⟨hdisc, _, hab, hac, _⟩ := hf
  have ha0 : 0 ≤ a := (abs_nonneg b).trans hab
  have ha : 0 < a := by
    by_contra! hzero
    have haz : a = 0 := by omega
    have hbz : b = 0 := abs_eq_zero.mp (le_antisymm (haz ▸ hab) (abs_nonneg b))
    have hnpos : (0 : ℤ) < n := by exact_mod_cast hn
    simp [haz, hbz] at hdisc
    omega
  have hbsq : b ^ 2 ≤ a ^ 2 := sq_le_sq' (abs_le.mp hab).1 (abs_le.mp hab).2
  have hac' : a * a ≤ a * c := mul_le_mul_of_nonneg_left hac ha0
  have hbound : 3 * a ^ 2 ≤ (n : ℤ) := by nlinarith only [hdisc, hbsq, hac']
  have hamax : a ≤ 18 := by
    by_contra! hlarge
    have hsq : (19 : ℤ) ^ 2 ≤ a ^ 2 := sq_le_sq' (by omega) (by omega)
    have hmax : (n : ℤ) ≤ 907 := by exact_mod_cast hnmax
    nlinarith only [hbound, hsq, hmax]
  have hc : (b ^ 2 + (n : ℤ)) / (4 * a) = c := by
    have he : b ^ 2 + (n : ℤ) = c * (4 * a) := by nlinarith only [hdisc]
    rw [he, Int.mul_ediv_cancel _ (by omega : 4 * a ≠ 0)]
  obtain ⟨hbl, hbu⟩ := abs_le.mp hab
  let p : ℕ × ℕ := ((a - 1).toNat, (b + 18).toNat)
  have hpa : (p.1 : ℤ) + 1 = a := by dsimp [p]; omega
  have hpb : (p.2 : ℤ) - 18 = b := by dsimp [p]; omega
  refine Finset.mem_map.mpr ⟨p, ?_, ?_⟩
  · rw [Finset.mem_product, Finset.mem_range, Finset.mem_range]
    exact ⟨by omega, by omega⟩
  · change ((p.1 : ℤ) + 1, (p.2 : ℤ) - 18,
      (((p.2 : ℤ) - 18) ^ 2 + n) / (4 * ((p.1 : ℤ) + 1))) = (a, b, c)
    rw [hpa, hpb, hc]

private def values : Finset ℕ :=
  {23, 31, 44, 59, 76, 83, 92, 107, 108, 124, 139, 172, 211, 243, 268, 283, 307, 331, 379,
    499, 547, 643, 652, 883, 907}

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
private lemma checked_counts : ∀ n : ↥values, 0 < n.val ∧ n.val ≤ 907 ∧ (candidates n.val).card = 3 := by
  decide +kernel

theorem OMA.solution : OMA.R_oeis_a328825_R1.H2 := by
  intro n hn
  have hn' : n ∈ values := hn
  obtain ⟨hpos, hmax, hcard⟩ := checked_counts ⟨n, hn'⟩
  change (reducedForms n).ncard = 3
  rw [candidates_eq n hpos hmax, Set.ncard_coe_finset]
  exact hcard

