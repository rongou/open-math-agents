import OMAStatements.S_mo_105448

-- Credit: @BulletproofXXII

open OMA.S_mo_105448

private def iv : Finset ℤ := {-2, -1, 0, 1}

private theorem mi (z : ℤ) : z ∈ iv ↔ -2 ≤ z ∧ z ≤ 1 := by
  simp [iv]
  omega
private def bx := iv ×ˢ iv ×ˢ iv ×ˢ iv

private def ct (n : ℕ) : ℕ :=
  (bx.filter fun z => Q z.1 z.2.1 z.2.2.1 z.2.2.2 = (n : ℤ)).card

private theorem bd {x t : ℤ} (ht : 1 ≤ t) (ht' : t ≤ 4)
    (h : (5 * x + t) ^ 2 ≤ 120) : -2 ≤ x ∧ x ≤ 1 := by
  constructor
  · by_contra! hn
    have : 5 * x + t ≤ -11 := by omega
    nlinarith [sq_nonneg (5 * x + t + 11)]
  · by_contra! hn
    have : 11 ≤ 5 * x + t := by omega
    nlinarith [sq_nonneg (5 * x + t - 11)]

private theorem ce {n : ℕ} (hn : n ≤ 12) : r n = ct n := by
  rw [ct, ← Set.ncard_coe_finset]
  unfold r
  congr 1
  ext ⟨a, b, c, d⟩
  simp only [Set.mem_ofPred_eq, Finset.coe_filter, bx, Finset.mem_product, mi]
  constructor
  · intro h
    have key : (5 * a + 1) ^ 2 + (5 * b + 2) ^ 2 + (5 * c + 3) ^ 2 + (5 * d + 4) ^ 2 +
        (5 * (a + b + c + d) + 10) ^ 2 = 10 * Q a b c d := by unfold Q; ring
    rw [h] at key
    have hn' : (n : ℤ) ≤ 12 := by exact_mod_cast hn
    have s₁ := sq_nonneg (5 * a + 1)
    have s₂ := sq_nonneg (5 * b + 2)
    have s₃ := sq_nonneg (5 * c + 3)
    have s₄ := sq_nonneg (5 * d + 4)
    have s₅ := sq_nonneg (5 * (a + b + c + d) + 10)
    refine ⟨⟨bd (t := 1) (by decide) (by decide) ?_, bd (t := 2) (by decide) (by decide) ?_,
      bd (t := 3) (by decide) (by decide) ?_, bd (t := 4) (by decide) (by decide) ?_⟩, h⟩ <;> linarith
  · exact And.right

set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
private theorem ck : ∀ m n : Fin 13, 1 ≤ m.val → 1 ≤ n.val → m.val.Coprime n.val →
    m.val * n.val ≤ 12 → ct (m.val * n.val) = ct m.val * ct n.val := by
  decide +kernel

theorem OMA.solution : type_of% @OMA.S_mo_105448.main := by
  intro m n hm hn hc hp
  have hm' := (Nat.le_mul_of_pos_right m hn).trans hp
  have hn' := (Nat.le_mul_of_pos_left n hm).trans hp
  rw [ce hp, ce hm', ce hn']
  exact ck ⟨m, by omega⟩ ⟨n, by omega⟩ hm hn hc hp

