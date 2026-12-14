import OMAStatements.S_mo_424850

open OMA.S_mo_424850

namespace OMA.P_mo_424850

private lemma fin6_elim {P : Fin 6 → Prop}
    (h0 : P 0) (h1 : P 1) (h2 : P 2) (h3 : P 3) (h4 : P 4) (h5 : P 5) :
    ∀ i : Fin 6, P i := by
  intro ⟨n, hn⟩
  match n, hn with
  | 0, _ => exact h0
  | 1, _ => exact h1
  | 2, _ => exact h2
  | 3, _ => exact h3
  | 4, _ => exact h4
  | 5, _ => exact h5

private lemma fin5_elim {P : Fin 5 → Prop}
    (h0 : P 0) (h1 : P 1) (h2 : P 2) (h3 : P 3) (h4 : P 4) :
    ∀ i : Fin 5, P i := by
  intro ⟨n, hn⟩
  match n, hn with
  | 0, _ => exact h0
  | 1, _ => exact h1
  | 2, _ => exact h2
  | 3, _ => exact h3
  | 4, _ => exact h4

private lemma int_sq_nonneg (x : ℤ) : 0 ≤ x ^ 2 := by
  have hsq : x ^ 2 = x * x := by ring
  rw [hsq]
  rcases Int.le_total 0 x with h | h
  · exact Int.mul_nonneg h h
  · have hneg : 0 ≤ -x := by omega
    have hmul : 0 ≤ (-x) * (-x) := Int.mul_nonneg hneg hneg
    have heq : (-x) * (-x) = x * x := by ring
    omega

private lemma int_sq_eq_zero {x : ℤ} (h : x ^ 2 = 0) : x = 0 := by
  have hmul : x * x = 0 := by
    have hsq : x ^ 2 = x * x := by ring
    omega
  rcases Int.mul_eq_zero.mp hmul with h1 | h1 <;> exact h1

private lemma e6Pair_symm : ∀ u v : Fin 6 → ℤ, e6Pair u v = e6Pair v u := by
  intro u v
  unfold e6Pair
  ring

private lemma e6Pair_simpleRoot :
    ∀ i j : Fin 6, e6Pair (simpleRoot i) (simpleRoot j) = e6Cartan i j := by
  intro i j
  revert j
  refine fin6_elim ?_ ?_ ?_ ?_ ?_ ?_ <;>
    (revert i; refine fin6_elim ?_ ?_ ?_ ?_ ?_ ?_ <;> decide)

private lemma e6Pair_pos_def :
    ∀ v : Fin 6 → ℤ, (∃ i : Fin 6, v i ≠ 0) → 0 < e6Pair v v := by
  intro v hv
  have h_sos :
      60 * e6Pair v v =
        30 * (2 * v 0 - v 2) ^ 2 +
        30 * (2 * v 1 - v 3) ^ 2 +
        10 * (3 * v 2 - 2 * v 3) ^ 2 +
        2 * (5 * v 3 - 6 * v 4) ^ 2 +
        3 * (4 * v 4 - 5 * v 5) ^ 2 +
        45 * (v 5) ^ 2 := by
    unfold e6Pair
    ring
  have hs0 := int_sq_nonneg (2 * v 0 - v 2)
  have hs1 := int_sq_nonneg (2 * v 1 - v 3)
  have hs2 := int_sq_nonneg (3 * v 2 - 2 * v 3)
  have hs3 := int_sq_nonneg (5 * v 3 - 6 * v 4)
  have hs4 := int_sq_nonneg (4 * v 4 - 5 * v 5)
  have hs5 := int_sq_nonneg (v 5)
  have hdec : 0 < e6Pair v v ∨ e6Pair v v ≤ 0 := by omega
  rcases hdec with hpos | hle
  · exact hpos
  · exfalso
    have h0 : (2 * v 0 - v 2) ^ 2 = 0 := by omega
    have h1 : (2 * v 1 - v 3) ^ 2 = 0 := by omega
    have h2 : (3 * v 2 - 2 * v 3) ^ 2 = 0 := by omega
    have h3 : (5 * v 3 - 6 * v 4) ^ 2 = 0 := by omega
    have h4 : (4 * v 4 - 5 * v 5) ^ 2 = 0 := by omega
    have h5 : (v 5) ^ 2 = 0 := by omega
    have hv5 : v 5 = 0 := int_sq_eq_zero h5
    have hv4 : 4 * v 4 - 5 * v 5 = 0 := int_sq_eq_zero h4
    have hv3 : 5 * v 3 - 6 * v 4 = 0 := int_sq_eq_zero h3
    have hv2 : 3 * v 2 - 2 * v 3 = 0 := int_sq_eq_zero h2
    have hv1 : 2 * v 1 - v 3 = 0 := int_sq_eq_zero h1
    have hv0 : 2 * v 0 - v 2 = 0 := int_sq_eq_zero h0
    rcases hv with ⟨i, hi⟩
    have hvi : v i = 0 := by
      revert i
      refine fin6_elim ?_ ?_ ?_ ?_ ?_ ?_ <;> omega
    exact hi hvi

private lemma e6Refl_invol_and_isom :
    ∀ k : Fin 6, ∀ u v : Fin 6 → ℤ,
      e6Refl k (e6Refl k u) = u ∧ e6Pair (e6Refl k u) (e6Refl k v) = e6Pair u v := by
  intro k u v
  revert k
  refine fin6_elim ?_ ?_ ?_ ?_ ?_ ?_ <;>
    (constructor
     · funext i
       revert i
       refine fin6_elim ?_ ?_ ?_ ?_ ?_ ?_ <;> (simp [e6Refl, e6Pair, simpleRoot]; try ring)
     · simp [e6Refl, e6Pair, simpleRoot]; ring)

private lemma applyWeylWord_preserves_pair (w : List (Fin 6)) :
    ∀ u v : Fin 6 → ℤ, e6Pair (applyWeylWord w u) (applyWeylWord w v) = e6Pair u v := by
  induction w with
  | nil =>
      intro u v
      rfl
  | cons k ks ih =>
      intro u v
      simp only [applyWeylWord]
      rw [ih (e6Refl k u) (e6Refl k v)]
      exact (e6Refl_invol_and_isom k u v).2

private lemma highest_root_props :
    e6Pair e6HighestRoot e6HighestRoot = 2 ∧
    (∃ w : List (Fin 6), applyWeylWord w (simpleRoot 0) = e6HighestRoot) ∧
    (∀ k : Fin 6, e6Pair e6Alpha0 (simpleRoot k) = if k = 1 then -1 else 0) := by
  refine ⟨by decide, ?_, ?_⟩
  · refine ⟨[2, 3, 1, 4, 3, 2, 5, 4, 3, 1], ?_⟩
    funext i
    revert i
    refine fin6_elim ?_ ?_ ?_ ?_ ?_ ?_ <;> decide
  · refine fin6_elim ?_ ?_ ?_ ?_ ?_ ?_ <;> decide

private lemma gram_A2x3 :
    ∀ i j : Fin 6, e6Pair (basisA2x3 i) (basisA2x3 j) = cartanA2x3 i j := by
  intro i j
  revert j
  refine fin6_elim ?_ ?_ ?_ ?_ ?_ ?_ <;>
    (revert i; refine fin6_elim ?_ ?_ ?_ ?_ ?_ ?_ <;> decide)

private lemma a2x3_div3 : ∀ v : Fin 6 → ℤ, inIntSpan6 basisA2x3 v → 3 ∣ v 3 := by
  rintro v ⟨c, rfl⟩
  refine ⟨-c 5, ?_⟩
  simp [intComb6, basisA2x3, simpleRoot, e6Alpha0, e6HighestRoot]
  ring

private lemma a2x3_not_simple3 : ¬ inIntSpan6 basisA2x3 (simpleRoot 3) := by
  intro h
  rcases a2x3_div3 (simpleRoot 3) h with ⟨k, hk⟩
  simp [simpleRoot] at hk
  omega

private lemma gram_A5xA1Del2 :
    ∀ i j : Fin 6, e6Pair (basisA5xA1Del2 i) (basisA5xA1Del2 j) = cartanA5xA1 i j := by
  intro i j
  revert j
  refine fin6_elim ?_ ?_ ?_ ?_ ?_ ?_ <;>
    (revert i; refine fin6_elim ?_ ?_ ?_ ?_ ?_ ?_ <;> decide)

private lemma a5xa1_div2 : ∀ v : Fin 6 → ℤ, inIntSpan6 basisA5xA1Del2 v → 2 ∣ v 1 := by
  rintro v ⟨c, rfl⟩
  refine ⟨-c 5, ?_⟩
  simp [intComb6, basisA5xA1Del2, simpleRoot, e6Alpha0, e6HighestRoot]
  ring

private lemma a5xa1_not_simple1 : ¬ inIntSpan6 basisA5xA1Del2 (simpleRoot 1) := by
  intro h
  rcases a5xa1_div2 (simpleRoot 1) h with ⟨k, hk⟩
  simp [simpleRoot] at hk
  omega

private lemma gram_A5xA1Del3 :
    ∀ i j : Fin 6, e6Pair (basisA5xA1Del3 i) (basisA5xA1Del3 j) = cartanA5xA1 i j := by
  intro i j
  revert j
  refine fin6_elim ?_ ?_ ?_ ?_ ?_ ?_ <;>
    (revert i; refine fin6_elim ?_ ?_ ?_ ?_ ?_ ?_ <;> decide)

private lemma weyl_equiv_A5xA1 :
    ∃ w : List (Fin 6),
      (∀ u v : Fin 6 → ℤ, e6Pair (applyWeylWord w u) (applyWeylWord w v) = e6Pair u v) ∧
      (∀ i : Fin 6, inIntSpan6 basisA5xA1Del3 (applyWeylWord w (basisA5xA1Del2 i))) ∧
      (∀ i : Fin 6, inIntSpan6 basisA5xA1Del2 (applyWeylWord w.reverse (basisA5xA1Del3 i))) := by
  refine ⟨[1, 3, 4, 5, 2, 3, 4, 1, 3, 2, 0],
    applyWeylWord_preserves_pair [1, 3, 4, 5, 2, 3, 4, 1, 3, 2, 0], ?_, ?_⟩
  · refine fin6_elim ?_ ?_ ?_ ?_ ?_ ?_
    · refine ⟨fun | 0 => -1 | 1 => -1 | 2 => -1 | 3 => -1 | 4 => -1 | 5 => 0, ?_⟩
      funext j; revert j; refine fin6_elim ?_ ?_ ?_ ?_ ?_ ?_ <;> decide
    · refine ⟨fun | 4 => 1 | _ => 0, ?_⟩
      funext j; revert j; refine fin6_elim ?_ ?_ ?_ ?_ ?_ ?_ <;> decide
    · refine ⟨fun | 3 => 1 | _ => 0, ?_⟩
      funext j; revert j; refine fin6_elim ?_ ?_ ?_ ?_ ?_ ?_ <;> decide
    · refine ⟨fun | 2 => 1 | _ => 0, ?_⟩
      funext j; revert j; refine fin6_elim ?_ ?_ ?_ ?_ ?_ ?_ <;> decide
    · refine ⟨fun | 1 => 1 | _ => 0, ?_⟩
      funext j; revert j; refine fin6_elim ?_ ?_ ?_ ?_ ?_ ?_ <;> decide
    · refine ⟨fun | 5 => 1 | _ => 0, ?_⟩
      funext j; revert j; refine fin6_elim ?_ ?_ ?_ ?_ ?_ ?_ <;> decide
  · refine fin6_elim ?_ ?_ ?_ ?_ ?_ ?_
    · refine ⟨fun | 0 => -1 | 1 => -1 | 2 => -1 | 3 => -1 | 4 => -1 | 5 => 0, ?_⟩
      funext j; revert j; refine fin6_elim ?_ ?_ ?_ ?_ ?_ ?_ <;> decide
    · refine ⟨fun | 4 => 1 | _ => 0, ?_⟩
      funext j; revert j; refine fin6_elim ?_ ?_ ?_ ?_ ?_ ?_ <;> decide
    · refine ⟨fun | 3 => 1 | _ => 0, ?_⟩
      funext j; revert j; refine fin6_elim ?_ ?_ ?_ ?_ ?_ ?_ <;> decide
    · refine ⟨fun | 2 => 1 | _ => 0, ?_⟩
      funext j; revert j; refine fin6_elim ?_ ?_ ?_ ?_ ?_ ?_ <;> decide
    · refine ⟨fun | 1 => 1 | _ => 0, ?_⟩
      funext j; revert j; refine fin6_elim ?_ ?_ ?_ ?_ ?_ ?_ <;> decide
    · refine ⟨fun | 5 => 1 | _ => 0, ?_⟩
      funext j; revert j; refine fin6_elim ?_ ?_ ?_ ?_ ?_ ?_ <;> decide

private lemma gram_D5 :
    ∀ i j : Fin 5, e6Pair (basisD5 i) (basisD5 j) = cartanD5 i j := by
  intro i j
  revert j
  refine fin5_elim ?_ ?_ ?_ ?_ ?_ <;>
    (revert i; refine fin5_elim ?_ ?_ ?_ ?_ ?_ <;> decide)

private lemma gram_A5 :
    ∀ i j : Fin 5, e6Pair (basisA5 i) (basisA5 j) = cartanA5 i j := by
  intro i j
  revert j
  refine fin5_elim ?_ ?_ ?_ ?_ ?_ <;>
    (revert i; refine fin5_elim ?_ ?_ ?_ ?_ ?_ <;> decide)

private lemma gram_A2xA2xA1 :
    ∀ i j : Fin 5, e6Pair (basisA2xA2xA1 i) (basisA2xA2xA1 j) = cartanA2xA2xA1 i j := by
  intro i j
  revert j
  refine fin5_elim ?_ ?_ ?_ ?_ ?_ <;>
    (revert i; refine fin5_elim ?_ ?_ ?_ ?_ ?_ <;> decide)

private theorem main_proof : type_of% @OMA.S_mo_424850.main :=
  ⟨⟨e6Pair_symm, e6Pair_simpleRoot, e6Pair_pos_def, e6Refl_invol_and_isom, highest_root_props⟩,
   ⟨gram_A2x3, a2x3_div3, a2x3_not_simple3, gram_A5xA1Del2, a5xa1_div2, a5xa1_not_simple1⟩,
   ⟨gram_A5xA1Del3, weyl_equiv_A5xA1⟩,
   ⟨gram_D5, gram_A5, gram_A2xA2xA1⟩⟩

end OMA.P_mo_424850

theorem OMA.solution : type_of% @OMA.S_mo_424850.main := OMA.P_mo_424850.main_proof
