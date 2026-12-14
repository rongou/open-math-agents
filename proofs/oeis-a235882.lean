import OMAStatements.S_oeis_a235882

/-! The row-transfer counting framework is from @jleguina, PR #29537. -/

namespace OMA.S_oeis_a235882

open PowerSeries Finset



/-! ## The window condition, rows and the transfer -/

/-- A row. -/
abbrev q0 := Fin 7 → Fin 3

/-- The window condition on the 2 X 2 block with top row (p, q) and bottom row (r, s). -/
def q1 (p q r s : Fin 3) : Prop :=
  medEq (p).val (q).val (r).val (s).val = true

instance (p q r s : Fin 3) : Decidable (q1 p q r s) := by unfold q1; infer_instance

/-- q0 s may follow row r: every block between them satisfies q1. -/
def q2 (r s : Fin 7 → Fin 3) : Prop :=
  ∀ j j' : Fin 7, j'.val = j.val + 1 → q1 (r j) (r j') (s j) (s j')

instance : DecidableRel q2 := fun r s => by unfold q2; infer_instance

/-- Consecutive rows allowed. -/
def q3 {m : ℕ} (x : Fin m → Fin 7 → Fin 3) : Prop :=
  ∀ i i' : Fin m, i'.val = i.val + 1 → q2 (x i) (x i')

instance {m : ℕ} : DecidablePred (@q3 m) := fun x => by unfold q3; infer_instance

/-- The number of valid arrays with n + 1 rows. -/
def q4 (n : ℕ) : ℕ :=
  ((univ : Finset (Fin (n + 1) → Fin 7 → Fin 3)).filter q3).card

lemma q5 (n : ℕ) : a n = q4 n := by
  unfold a q4
  exact congrArg Finset.card (Finset.filter_congr (fun x _ => Iff.rfl))

/-- The count with first row fixed to r, summed over the remaining n rows. -/
def q6 (n : ℕ) (r : q0) : ℕ :=
  ∑ y : Fin n → q0, if q3 (Fin.cons r y) then 1 else 0

lemma q7 {n : ℕ} (r : q0) (g : Fin (n + 1) → q0) :
    q3 (Fin.cons r g : Fin (n + 2) → q0) ↔ q2 r (g 0) ∧ q3 g := by
  constructor
  · intro h
    refine ⟨?_, ?_⟩
    · have := h 0 1 (by simp)
      simpa using this
    · intro i j hij
      have := h i.succ j.succ (by simp [hij])
      simpa using this
  · rintro ⟨h0, hg⟩ i j hij
    induction i using Fin.cases with
    | zero =>
      induction j using Fin.cases with
      | zero => simp at hij
      | succ j =>
        have hj : j = 0 := by ext; simp at hij; omega
        subst hj
        simpa using h0
    | succ i =>
      induction j using Fin.cases with
      | zero => simp at hij
      | succ j =>
        simp only [Fin.cons_succ]
        exact hg i j (by simp at hij; omega)

lemma q8 (n : ℕ) : q4 n = ∑ r : q0, q6 n r := by
  rw [q4, card_filter, ← (Fin.consEquiv (fun _ : Fin (n + 1) => q0)).sum_comp,
    Fintype.sum_prod_type]
  rfl

lemma q9 (r : q0) : q6 0 r = 1 := by
  simp [q6, q3]

lemma q10 (n : ℕ) (r : q0) :
    q6 (n + 1) r = ∑ s : q0, if q2 r s then q6 n s else 0 := by
  unfold q6
  rw [← (Fin.consEquiv (fun _ : Fin (n + 1) => q0)).sum_comp, Fintype.sum_prod_type]
  refine sum_congr rfl fun s _ => ?_
  change (∑ y : Fin n → q0, if q3 (Fin.cons r (Fin.cons s y)) then 1 else 0) = _
  simp only [q7, Fin.cons_zero]
  by_cases hr : q2 r s
  · rw [if_pos hr]
    exact sum_congr rfl fun y _ => ite_cond_congr (propext ⟨And.right, fun h => ⟨hr, h⟩⟩)
  · simp only [hr, false_and, if_false, sum_const_zero]

/-! The median condition says each color occurs an even number of times.
The three q35 embed in the two-bit group, so successor rows differ by
one fixed XOR translation. A row can use any translation that avoids the
fourth vector, and translations preserve the number of q35 in a row. -/

private abbrev q11 := Bool × Bool

private def q12 (u v : q11) : q11 := (u.1 != v.1, u.2 != v.2)

private def q13 (c : Fin 3) : q11 := (c == 1, c == 2)

private def q14 : q11 := (true, true)

private def q15 (v : q11) : Fin 3 := if v.1 then 1 else if v.2 then 2 else 0

private theorem q16 (u v : q11) : q12 (q12 u v) v = u :=
  (by decide : ∀ u v, q12 (q12 u v) v = u) u v

private theorem q17 (u v : q11) : q12 u (q12 u v) = v :=
  (by decide : ∀ u v, q12 u (q12 u v) = v) u v

private theorem q18 : Function.Injective q13 := by decide

private theorem q19 (c : Fin 3) : q13 c ≠ q14 :=
  (by decide : ∀ c, q13 c ≠ q14) c

private theorem q20 (v : q11) (h : v ≠ q14) : q13 (q15 v) = v :=
  (by decide : ∀ v, v ≠ q14 → q13 (q15 v) = v) v h

private theorem q21 (p q r s : Fin 3) :
    q1 p q r s ↔ q12 (q13 r) (q13 p) = q12 (q13 s) (q13 q) :=
  (by decide : ∀ p q r s,
    q1 p q r s ↔ q12 (q13 r) (q13 p) = q12 (q13 s) (q13 q)) p q r s

private theorem q22 (r s : q0) : q2 r s ↔
    ∀ j, q12 (q13 (s j)) (q13 (r j)) = q12 (q13 (s 0)) (q13 (r 0)) := by
  constructor
  · intro h j
    induction j using Fin.induction with
    | zero => rfl
    | succ i ih =>
      exact ((q21 _ _ _ _).1 (h i.castSucc i.succ rfl)).symm.trans ih
  · intro h j j' _
    exact (q21 _ _ _ _).2 ((h j).trans (h j').symm)

private def q23 (r : q0) : Finset q11 := univ.image fun j : Fin 7 => q13 (r j)

private def q24 (r : q0) : Finset q11 :=
  univ \ (univ.image fun j : Fin 7 => q12 q14 (q13 (r j)))

private theorem q25 {r : q0} {v : q11} :
    v ∈ q24 r ↔ ∀ j, q12 v (q13 (r j)) ≠ q14 := by
  simp only [q24, mem_sdiff, mem_univ, true_and, mem_image, not_exists]
  apply forall_congr'
  intro j
  constructor <;> intro h he <;> apply h <;>
    simpa only [q16] using (congrArg (fun u => q12 u (q13 (r j))) he).symm

private def q26 (r : q0) (v : q11) : q0 := fun j => q15 (q12 v (q13 (r j)))

private theorem q27 {r : q0} {v : q11} (hv : v ∈ q24 r) (j : Fin 7) :
    q13 (q26 r v j) = q12 v (q13 (r j)) := q20 _ (q25.1 hv j)

private def q28 (r : q0) : Finset q0 := univ.filter (q2 r)

private theorem q29 (r : q0) : q28 r = (q24 r).image (q26 r) := by
  ext s
  simp only [q28, mem_filter, mem_univ, true_and, mem_image, q22]
  constructor
  · intro h
    let v := q12 (q13 (s 0)) (q13 (r 0))
    have he (j : Fin 7) : q12 v (q13 (r j)) = q13 (s j) := by
      change q12 (q12 (q13 (s 0)) (q13 (r 0))) (q13 (r j)) = _
      rw [← h j, q16]
    have hv : v ∈ q24 r := q25.2 fun j => by rw [he j]; exact q19 _
    exact ⟨v, hv, funext fun j => q18 ((q27 hv j).trans (he j))⟩
  · rintro ⟨v, hv, rfl⟩ j
    rw [q27 hv j, q27 hv 0, q16, q16]

private def q30 (r : q0) : ℕ := 4 - (q23 r).card

private theorem q31 (v : q11) : Function.Injective (q12 v) := by
  intro u w h
  simpa only [q17] using congrArg (q12 v) h

private theorem q32 (r : q0) : (q28 r).card = q30 r := by
  rw [q29, card_image_of_injOn]
  · have h : (univ.image fun j : Fin 7 => q12 q14 (q13 (r j))).card = (q23 r).card := by
      change (univ.image (q12 q14 ∘ fun j : Fin 7 => q13 (r j))).card = (q23 r).card
      rw [← image_image, card_image_of_injective _ (q31 q14)]
      rfl
    rw [q24, card_sdiff_of_subset (subset_univ _), h, q30]
    simp [Fintype.card_prod]
  · intro v hv w hw he
    have h := congrArg (fun s : q0 => q13 (s 0)) he
    change q13 (q26 r v 0) = q13 (q26 r w 0) at h
    rw [q27 hv, q27 hw] at h
    simpa only [q16] using congrArg (fun u => q12 u (q13 (r 0))) h

private theorem q33 {r s : q0} (h : q2 r s) : (q23 s).card = (q23 r).card := by
  have hs : s ∈ q28 r := mem_filter.2 ⟨mem_univ _, h⟩
  rw [q29] at hs
  obtain ⟨v, hv, rfl⟩ := mem_image.1 hs
  have he : q23 (q26 r v) = (q23 r).image (q12 v) := by
    unfold q23
    rw [image_image]
    congr 1
    funext j
    exact q27 hv j
  rw [he, card_image_of_injective _ (q31 v)]

private theorem q34 (n : ℕ) (r : q0) : q6 n r = q30 r ^ n := by
  induction n generalizing r with
  | zero => simp [q9]
  | succ n ih =>
    rw [q10, ← sum_filter]
    calc
      _ = ∑ s ∈ q28 r, q30 r ^ n := by
        apply sum_congr rfl
        intro s hs
        have h := q33 (mem_filter.1 hs).2
        simpa only [q30, h] using ih s
      _ = _ := by rw [sum_const, smul_eq_mul, q32, pow_succ, Nat.mul_comm]

private def q35 (r : q0) : Finset (Fin 3) := univ.image r

private theorem q36 (r : q0) : (q23 r).card = (q35 r).card := by
  change (univ.image (q13 ∘ r)).card = (q35 r).card
  rw [← image_image, card_image_of_injective _ q18]
  rfl

private def q37 (s : Finset (Fin 3)) : ℕ :=
  ((univ : Finset q0).filter (fun r => q35 r = s)).card

private theorem q38 (s : Finset (Fin 3)) :
    ∑ t ∈ s.powerset, q37 t = s.card ^ 7 := by
  let R : Finset q0 := univ.filter (fun r => ∀ j, r j ∈ s)
  have hCard : R.card = s.card ^ 7 := by
    let e : {r : q0 // ∀ j, r j ∈ s} ≃ (Fin 7 → ↥s) := Equiv.subtypePiEquivPi
    rw [show R.card = Fintype.card {r : q0 // ∀ j, r j ∈ s} from
      (Fintype.card_subtype _).symm, Fintype.card_congr e]
    simp
  have supported (r : q0) : q35 r ⊆ s ↔ ∀ j, r j ∈ s := by simp [q35, image_subset_iff]
  have hMaps : (R : Set q0).MapsTo q35 s.powerset := fun r hr =>
    mem_powerset.mpr ((supported r).mpr (mem_filter.mp hr).2)
  rw [← hCard, card_eq_sum_card_fiberwise hMaps]
  apply sum_congr rfl
  intro t ht
  unfold q37
  congr 1
  ext r
  simp only [R, mem_filter, mem_univ, true_and]
  symm
  apply and_iff_right_of_imp
  intro he
  apply (supported r).mp
  rw [he]
  exact mem_powerset.mp ht

/-- Counts for an exact palette of zero, one, two, or three q35. -/
private def q39 : ℕ → ℕ
  | 1 => 1
  | 2 => 126
  | 3 => 1806
  | _ => 0

private theorem q40 : ∀ s : Finset (Fin 3),
    ∑ t ∈ s.powerset, q39 t.card = s.card ^ 7 := by decide

private theorem q41 (s : Finset (Fin 3)) : q37 s = q39 s.card := by
  induction s using Finset.strongInductionOn with
  | _ s ih =>
    have h : ∑ t ∈ s.powerset.erase s, q37 t =
        ∑ t ∈ s.powerset.erase s, q39 t.card := by
      apply sum_congr rfl
      intro t ht
      exact ih t (ssubset_of_subset_of_ne (mem_powerset.1 (mem_erase.1 ht).2) (mem_erase.1 ht).1)
    have hs := mem_powerset_self s
    have h₁ := (sum_erase_add _ q37 hs).trans (q38 s)
    have h₂ := (sum_erase_add _ (fun t => q39 t.card) hs).trans (q40 s)
    omega

private theorem q42 (n : ℕ) :
    ∑ s : Finset (Fin 3), q39 s.card * (4 - s.card) ^ n = 1806 + 378 * 2 ^ n + 3 * 3 ^ n := by
  let size (s : Finset (Fin 3)) : Fin 4 := ⟨s.card, by simpa using Nat.lt_succ_of_le (card_le_univ s)⟩
  have sizes : ∀ k : Fin 4, (univ.filter fun s : Finset (Fin 3) => s.card = k.val).card =
      Nat.choose 3 k.val := by decide
  change (∑ s : Finset (Fin 3), q39 (size s).val * (4 - (size s).val) ^ n) = _
  rw [← sum_fiberwise_of_maps_to' (g := size) (t := univ) (fun _ _ => mem_univ _)
    (fun k => q39 k.val * (4 - k.val) ^ n)]
  simp only [sum_const, smul_eq_mul, Fin.ext_iff, size, sizes]
  norm_num [Fin.sum_univ_succ, q39, Nat.choose]
  ring

private theorem q43 (n : ℕ) : a n = 1806 + 378 * 2 ^ n + 3 * 3 ^ n := by
  rw [q5, q8]
  simp only [q34, q30, q36]
  rw [← sum_fiberwise_of_maps_to' (g := q35) (t := univ) (fun _ _ => mem_univ _)
    (fun s => (4 - s.card) ^ n)]
  simp only [sum_const, smul_eq_mul]
  change (∑ s : Finset (Fin 3), q37 s * (4 - s.card) ^ n) = _
  simp only [q41]
  exact q42 n

private theorem q44 (k : ℕ) : (a (k + 3) : ℚ) + 11 * (a (k + 1) : ℚ) =
    6 * (a (k + 2) : ℚ) + 6 * (a (k + 0) : ℚ) := by
  simp only [q43, Nat.cast_add, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat, pow_add]
  ring

private theorem q45 : (a 1 : ℚ) = 2571 := by norm_num [q43]
private theorem q46 : (a 2 : ℚ) = 3345 := by norm_num [q43]
private theorem q47 : (a 3 : ℚ) = 4911 := by norm_num [q43]

private theorem q48 : ∀ n : ℕ, 1 ≤ n → (a n : ℚ) = 3 * (602 + 63 * 2 ^ (1 + n) + 3 ^ n) := by
  intro n _
  simp only [q43, Nat.cast_add, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat, pow_add]
  ring

/-- The g.f. as stated. -/
theorem q49 : PowerSeries.mk (fun n => if n = 0 then (0 : ℚ) else (a n : ℚ)) *
    ((1 - X) * (1 - 2 * X) * (1 - 3 * X)) =
      3 * X * (857 - 4027 * X + 4374 * X ^ 2) := by
  set A := PowerSeries.mk (fun n => if n = 0 then (0 : ℚ) else (a n : ℚ)) with hA
  have e1 : A * ((1 - X) * (1 - 2 * X) * (1 - 3 * X)) =
      A - C 6 * (A * X ^ 1) + C 11 * (A * X ^ 2) - C 6 * (A * X ^ 3) := by
    simp only [map_ofNat]
    ring
  have e2 : (3 * X * (857 - 4027 * X + 4374 * X ^ 2) : ℚ⟦X⟧) =
      C 2571 * X ^ 1 - C 12081 * X ^ 2 + C 13122 * X ^ 3 := by
    simp only [map_ofNat]
    ring
  rw [e1, e2]
  ext n
  simp only [map_sub, map_add, coeff_C_mul, coeff_mul_X_pow', coeff_X_pow, coeff_C, hA,
    coeff_mk]
  rcases Nat.lt_or_ge n 4 with hn | hn
  · interval_cases n <;> norm_num only [q45, q46, q47, if_true, if_false]
  · obtain ⟨k, rfl⟩ : ∃ k, n = k + 4 := ⟨n - 4, by omega⟩
    have h := q44 (k + 1)
    norm_num only [Nat.add_assoc, Nat.reduceAdd, Nat.add_zero] at h
    simp (disch := omega) [Nat.add_sub_assoc]
    linear_combination h

/-- Controls: the entry's data. -/
theorem q50 : a 1 = 2571 ∧ a 2 = 3345 ∧ a 3 = 4911 ∧ a 4 = 8097 ∧ a 5 = 14631 ∧ a 6 = 28185 ∧ a 7 = 56751 ∧ a 8 = 118257 ∧ a 9 = 254391 ∧ a 10 = 566025 ∧ a 11 = 1307391 ∧ a 12 = 3144417 ∧ a 13 = 7881351 ∧ a 14 = 20543865 ∧ a 15 = 55434831 ∧ a 16 = 153914577 ∧ a 17 = 436967511 ∧ a 18 = 1261353705 ∧ a 19 = 3684967071 ∧ a 20 = 10856716737 ∧ a 21 = 32173784871 ∧ a 22 = 95728627545 ∧ a 23 = 285600432111 := by
  norm_num [q43]

/-- The conjunction stated as `main`. -/
theorem q51 :
    PowerSeries.mk (fun n => if n = 0 then (0 : ℚ) else (a n : ℚ)) *
      ((1 - X) * (1 - 2 * X) * (1 - 3 * X)) =
        3 * X * (857 - 4027 * X + 4374 * X ^ 2) ∧
      ∀ n : ℕ, 1 ≤ n → (a n : ℚ) = 3 * (602 + 63 * 2 ^ (1 + n) + 3 ^ n) :=
  ⟨q49, q48⟩

end OMA.S_oeis_a235882

theorem OMA.solution : type_of% @OMA.S_oeis_a235882.main :=
  OMA.S_oeis_a235882.q51
