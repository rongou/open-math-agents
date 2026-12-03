import OMAReductions.R_CernyConjecture_cerny_conjecture_R2_H1_R1_H1_R1
-- Credit: @Oceanswave

/-!
Induction on word length `m`. For any target set `T : Set σ`, fiberwise counting over
`σ × α` using the uniform in-degree hypothesis gives
`∑ a : α, Nat.card {q : σ // M.step q a ∈ T} = Fintype.card α * Nat.card T`.
Splitting `Fin (m + 1) → α` via `Fin.consEquiv` and applying this to the preimage of `S`
under the tail word yields `∑ v : Fin m → α, Nat.card {q // M.evalFrom q (List.ofFn v) ∈ S} = Fintype.card α ^ m * Nat.card S`.
-/

theorem OMA.solution : OMA.R_CernyConjecture_cerny_conjecture_R2_H1_R1_H1_R1.H2 := by
  classical
  intro α σ _ _ M heul m S
  have hstep : ∀ T : Set σ,
      ∑ a : α, Nat.card {q : σ // M.step q a ∈ T} = Fintype.card α * Nat.card T := by
    intro T
    have h1 : ∑ a : α, Nat.card {q : σ // M.step q a ∈ T} =
        ((Finset.univ : Finset (σ × α)).filter (fun t => M.step t.1 t.2 ∈ T)).card := by
      simp_rw [Nat.card_eq_fintype_card, Fintype.card_subtype, Finset.card_filter]
      exact (Fintype.sum_prod_type_right
        (fun t : σ × α => if M.step t.1 t.2 ∈ T then (1 : ℕ) else 0)).symm
    have h2 : ((Finset.univ : Finset (σ × α)).filter (fun t => M.step t.1 t.2 ∈ T)).card =
        ∑ r ∈ (Finset.univ : Finset σ).filter (fun r => r ∈ T),
          ((Finset.univ : Finset (σ × α)).filter (fun t => M.step t.1 t.2 = r)).card := by
      rw [Finset.sum_card_fiberwise_eq_card_filter (Finset.univ : Finset (σ × α))
        ((Finset.univ : Finset σ).filter (fun r => r ∈ T)) (fun t => M.step t.1 t.2)]
      congr 1
      ext t
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    have h3 : ∀ r : σ,
        ((Finset.univ : Finset (σ × α)).filter (fun t => M.step t.1 t.2 = r)).card =
          Fintype.card α := by
      intro r
      have hr := heul r
      rwa [Nat.card_eq_fintype_card, Fintype.card_subtype] at hr
    rw [h1, h2]
    calc
      ∑ r ∈ (Finset.univ : Finset σ).filter (fun r => r ∈ T),
          ((Finset.univ : Finset (σ × α)).filter (fun t => M.step t.1 t.2 = r)).card
        = ∑ _r ∈ (Finset.univ : Finset σ).filter (fun r => r ∈ T), Fintype.card α :=
          Finset.sum_congr rfl (fun r _ => h3 r)
      _ = ((Finset.univ : Finset σ).filter (fun r => r ∈ T)).card * Fintype.card α := by
          rw [Finset.sum_const, smul_eq_mul]
      _ = Fintype.card α * Nat.card T := by
          rw [mul_comm, Nat.card_eq_fintype_card, Fintype.card_subtype]
  induction m with
  | zero =>
    simp only [List.ofFn_zero, DFA.evalFrom_nil, Finset.sum_const, Finset.card_univ,
      Fintype.card_fun, Fintype.card_fin, pow_zero, smul_eq_mul, one_mul]
  | succ m ih =>
    have hsplit :
        ∑ v : Fin (m + 1) → α, Nat.card {q : σ // M.evalFrom q (List.ofFn v) ∈ S} =
        ∑ p : α × (Fin m → α),
          Nat.card {q : σ // M.evalFrom q (List.ofFn (Fin.cons p.1 p.2)) ∈ S} :=
      (Fintype.sum_equiv (Fin.consEquiv (fun _ : Fin (m + 1) => α))
        (fun p => Nat.card {q : σ // M.evalFrom q (List.ofFn (Fin.cons p.1 p.2)) ∈ S})
        (fun v => Nat.card {q : σ // M.evalFrom q (List.ofFn v) ∈ S})
        (fun _ => rfl)).symm
    rw [hsplit, Fintype.sum_prod_type_right]
    simp_rw [List.ofFn_cons, DFA.evalFrom_cons]
    have hinner : ∀ u : Fin m → α,
        ∑ a : α, Nat.card {q : σ // M.evalFrom (M.step q a) (List.ofFn u) ∈ S} =
          Fintype.card α * Nat.card {q : σ // M.evalFrom q (List.ofFn u) ∈ S} :=
      fun u => hstep {r : σ | M.evalFrom r (List.ofFn u) ∈ S}
    simp_rw [hinner]
    rw [← Finset.mul_sum, ih, ← mul_assoc, ← pow_succ']
