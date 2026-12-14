import OMAReductions.R_Erdos86_erdos_86_R4

-- Credit: @longvvy

/-! Count the occupied corners of a square-free subgraph of a hypercube. -/

open SimpleGraph Finset
open scoped BigOperators

private def flipBit {n : ℕ} (v : Fin n → Bool) (i : Fin n) :=
  Function.update v i (!v i)

@[simp] private theorem flip_at {n : ℕ} (v : Fin n → Bool) (i : Fin n) :
    flipBit v i i = !v i := by simp [flipBit]

private theorem flip_away {n : ℕ} (v : Fin n → Bool) {i j : Fin n} (h : j ≠ i) :
    flipBit v i j = v j := by simp [flipBit, h]

@[simp] private theorem flip_twice {n : ℕ} (v : Fin n → Bool) (i : Fin n) :
    flipBit (flipBit v i) i = v := by
  funext k
  by_cases h : k = i
  · subst k
    simp
  · rw [flip_away _ h, flip_away _ h]

private theorem flip_comm {n : ℕ} (v : Fin n → Bool) {i j : Fin n} (h : i ≠ j) :
    flipBit (flipBit v i) j = flipBit (flipBit v j) i := by
  funext k
  by_cases hi : k = i
  · subst k
    simp [flip_away, h]
  by_cases hj : k = j
  · subst k
    simp [flip_away, h.symm]
  rw [flip_away _ hj, flip_away _ hi, flip_away _ hi, flip_away _ hj]

private theorem square_copy {n : ℕ} {H : SimpleGraph (Fin n → Bool)}
    {v : Fin n → Bool} {i j : Fin n} (hij : i ≠ j)
    (hi : H.Adj v (flipBit v i)) (hj : H.Adj v (flipBit v j))
    (ha : H.Adj (flipBit v j) (flipBit (flipBit v j) i))
    (hb : H.Adj (flipBit v i) (flipBit (flipBit v i) j)) :
    cycleGraph 4 ⊑ H := by
  let f : Fin 4 → (Fin n → Bool) :=
    ![v, flipBit v i, flipBit (flipBit v i) j, flipBit v j]
  have ha' : H.Adj (flipBit v j) (flipBit (flipBit v i) j) := by
    rwa [flip_comm v hij]
  refine ⟨⟨⟨f, ?_⟩, ?_⟩⟩
  · intro a b hab
    rw [cycleGraph_adj (n := 2)] at hab
    fin_cases a <;> fin_cases b <;> first
      | exact hi
      | exact hi.symm
      | exact hj
      | exact hj.symm
      | exact ha'
      | exact ha'.symm
      | exact hb
      | exact hb.symm
      | exact False.elim ((by decide : ¬ (_ ∨ _)) hab)
  · intro a b hab
    fin_cases a <;> fin_cases b <;> try rfl
    all_goals
      exfalso
      have ei := congrFun hab i
      have ej := congrFun hab j
      simp [f, flip_away, hij, hij.symm] at ei ej

theorem OMA.solution : OMA.R_Erdos86_erdos_86_R4.H1 := by
  classical
  intro n H hsub hfree
  let E (v : Fin n → Bool) (i : Fin n) := H.Adj v (flipBit v i)
  let C (v : Fin n → Bool) (i j : Fin n) : ℕ :=
    if i ≠ j ∧ E v i ∧ E v j then 1 else 0
  let A (v : Fin n → Bool) (i j : Fin n) : ℕ :=
    if i ≠ j ∧ E v i ∧ ¬ E (flipBit v j) i then 1 else 0
  let B (v : Fin n → Bool) (i j : Fin n) : ℕ :=
    if i ≠ j ∧ ¬ E v i ∧ E (flipBit v j) i then 1 else 0
  change (∑ v, H.degree v ^ 2) ≤ 2 * H.edgeSet.ncard +
    ∑ v, ∑ i, ∑ j, if i ≠ j ∧ (E v i ↔ ¬ E (flipBit v j) i) then 1 else 0
  -- Charge each occupied corner to a forward change or to a backward change across the face.
  have pointwise (v : Fin n → Bool) (i j : Fin n) :
      C v i j ≤ A v i j + B (flipBit v i) j i := by
    by_cases hc : i ≠ j ∧ E v i ∧ E v j
    · rcases hc with ⟨hij, hi, hj⟩
      by_cases ha : E (flipBit v j) i
      · have hb : ¬ E (flipBit v i) j :=
          fun hb => hfree (square_copy hij hi hj ha hb)
        simp [C, A, B, hij, hij.symm, hi, hj, ha, hb]
      · simp [C, A, hij, hi, hj, ha]
    · simp [C, hc]
  have mismatch (v : Fin n → Bool) (i j : Fin n) :
      A v i j + B v i j =
        if i ≠ j ∧ (E v i ↔ ¬ E (flipBit v j) i) then 1 else 0 := by
    by_cases hij : i = j <;> by_cases ha : E v i <;>
      by_cases hb : E (flipBit v j) i <;> simp [A, B, hij, ha, hb]
  have reindex (F : (Fin n → Bool) → Fin n → Fin n → ℕ) :
      (∑ v, ∑ i, ∑ j, F v i j) = ∑ i, ∑ j, ∑ v, F v i j := by
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro i _
    rw [Finset.sum_comm]
  have shift :
      (∑ v, ∑ i, ∑ j, B (flipBit v i) j i) = ∑ v, ∑ i, ∑ j, B v i j := by
    rw [reindex, reindex B, Finset.sum_comm (f := fun i j => ∑ v, B v i j)]
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    let e : (Fin n → Bool) ≃ (Fin n → Bool) :=
      ⟨fun v => flipBit v i, fun v => flipBit v i,
        fun v => flip_twice v i, fun v => flip_twice v i⟩
    exact Equiv.sum_comp e (fun v => B v j i)
  have corners :
      (∑ v, ∑ i, ∑ j, C v i j) ≤
        ∑ v, ∑ i, ∑ j, if i ≠ j ∧ (E v i ↔ ¬ E (flipBit v j) i) then 1 else 0 := by
    have hsum :=
      Finset.sum_le_sum (s := Finset.univ) fun v _ =>
        Finset.sum_le_sum (s := Finset.univ) fun i _ =>
          Finset.sum_le_sum (s := Finset.univ) fun j _ => pointwise v i j
    simp only [Finset.sum_add_distrib, shift] at hsum
    simpa only [← mismatch, Finset.sum_add_distrib] using hsum
  have degree (v : Fin n → Bool) : (∑ i, if E v i then 1 else 0) = H.degree v := by
    have hinj : Function.Injective (flipBit v) := by
      intro i j he
      by_contra hij
      have hh := congrFun he i
      rw [flip_at, flip_away _ hij] at hh
      generalize v i = b at hh
      cases b <;> simp at hh
    have himage : (Finset.univ.filter (E v)).image (flipBit v) = H.neighborFinset v := by
      ext w
      simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and,
        H.mem_neighborFinset]
      constructor
      · rintro ⟨i, hi, rfl⟩
        exact hi
      · intro hw
        have h := hypercube_adj.mp (hsub hw)
        obtain ⟨i, hi⟩ := Finset.card_eq_one.mp h
        have he : w = flipBit v i := by
          funext k
          by_cases hk : k = i
          · subst k
            have hm : i ∈ Finset.univ.filter (fun j => v j ≠ w j) := by simp [hi]
            have hn := (Finset.mem_filter.mp hm).2
            rw [flip_at]
            cases hvi : v i <;> cases hwi : w i <;> simp_all
          · rw [flip_away _ hk]
            by_contra hn
            have hm : k ∈ Finset.univ.filter (fun j => v j ≠ w j) :=
              Finset.mem_filter.mpr ⟨Finset.mem_univ _, Ne.symm hn⟩
            rw [hi, Finset.mem_singleton] at hm
            exact hk hm
        refine ⟨i, ?_, he.symm⟩
        change H.Adj v (flipBit v i)
        rwa [← he]
    rw [← Finset.card_filter, ← H.card_neighborFinset_eq_degree, ← himage,
      Finset.card_image_of_injective _ hinj]
  let w (v : Fin n → Bool) (i : Fin n) : ℕ := if E v i then 1 else 0
  have split (v : Fin n → Bool) (i j : Fin n) :
      w v i * w v j = (if j = i then w v i else 0) + C v i j := by
    by_cases hij : j = i
    · subst j
      by_cases hi : E v i <;> simp [w, C, hi]
    · by_cases hi : E v i <;> by_cases hj : E v j <;>
        simp [w, C, hij, Ne.symm hij, hi, hj]
  have degree_sq (v : Fin n → Bool) : H.degree v ^ 2 = H.degree v + ∑ i, ∑ j, C v i j := by
    have hdeg : (∑ i, w v i) = H.degree v := degree v
    rw [pow_two, ← hdeg, Finset.sum_mul]
    simp_rw [Finset.mul_sum, split, Finset.sum_add_distrib, Finset.sum_ite_eq',
      Finset.mem_univ, if_true]
  have handshake : (∑ v, H.degree v) = 2 * H.edgeSet.ncard := by
    rw [H.sum_degrees_eq_twice_card_edges, H.edgeFinset_card, ← Nat.card_eq_fintype_card,
      Nat.card_coe_set_eq]
  simp_rw [degree_sq, Finset.sum_add_distrib, handshake]
  exact Nat.add_le_add_left corners _
