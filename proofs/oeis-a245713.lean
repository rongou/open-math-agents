import OMAStatements.S_oeis_a245713

open OMA.S_oeis_a245713

namespace OMA.P_oeis_a245713

def val (x : PowerPair) : ℕ := x.1.1 ^ x.1.2

def key (x : PowerPair) : ℕ := val x ^ 3 + x.1.1 * val x + x.1.2

lemma bounds (x : PowerPair) : x.1.1 ≤ val x ∧ x.1.2 < val x := by
  obtain ⟨⟨b, p⟩, hb, hp⟩ := x
  simp only [val] at *
  refine ⟨le_self_pow₀ (by omega) (by omega), ?_⟩
  calc p < 2 ^ p := p.lt_two_pow_self
    _ ≤ b ^ p := Nat.pow_le_pow_left hb p

lemma key_lt (x y : PowerPair) (h : val x < val y) : key x < key y := by
  obtain ⟨h1, h2⟩ := bounds x
  have h3 : val x + 1 ≤ val y := h
  have h4 : (val x + 1) ^ 3 ≤ val y ^ 3 := Nat.pow_le_pow_left h3 3
  unfold key
  nlinarith

lemma key_inj : Function.Injective key := by
  intro x y hxy
  have hv : val x = val y := by
    rcases lt_trichotomy (val x) (val y) with h | h | h
    · exact absurd hxy (key_lt x y h).ne
    · exact h
    · exact absurd hxy (key_lt y x h).ne'
  obtain ⟨h1, h2⟩ := bounds x
  obtain ⟨h1', h2'⟩ := bounds y
  unfold key at hxy
  rw [hv] at hxy h1 h2
  have hb : x.1.1 = y.1.1 := by
    rcases lt_trichotomy x.1.1 y.1.1 with h | h | h
    · have : (x.1.1 + 1) * val y ≤ y.1.1 * val y := Nat.mul_le_mul_right _ h
      nlinarith
    · exact h
    · have : (y.1.1 + 1) * val y ≤ x.1.1 * val y := Nat.mul_le_mul_right _ h
      nlinarith
  have hp : x.1.2 = y.1.2 := by
    rw [hb] at hxy
    omega
  exact Subtype.ext (Prod.ext hb hp)

instance : Infinite PowerPair :=
  Infinite.of_injective (fun n : ℕ => (⟨(n + 2, 3), by omega, le_refl _⟩ : PowerPair))
    (by intro m n h; simp only [Subtype.mk.injEq, Prod.mk.injEq] at h; omega)

instance : Infinite (Set.range key) :=
  (Set.infinite_range_of_injective key_inj).to_subtype

def shift : LaterIndex ≃ ℕ where
  toFun n := n.1 - 2
  invFun m := ⟨m + 2, by omega⟩
  left_inv n := by
    obtain ⟨n, hn⟩ := n
    simp only [Subtype.mk.injEq]
    omega
  right_inv m := by simp

noncomputable def w : LaterIndex ≃ PowerPair :=
  shift.trans ((Nat.Subtype.orderIsoOfNat (Set.range key)).toEquiv.trans
    (Equiv.ofInjective key key_inj).symm)

lemma key_w (n : LaterIndex) :
    key (w n) = (Nat.Subtype.orderIsoOfNat (Set.range key) (n.1 - 2)).1 := by
  simp only [w, Equiv.trans_apply]
  exact Equiv.apply_ofInjective_symm key_inj _

lemma val_mono (n m : LaterIndex) (h : n.1 ≤ m.1) : val (w n) ≤ val (w m) := by
  by_contra hc
  push_neg at hc
  have h1 := key_lt _ _ hc
  rw [key_w, key_w] at h1
  have h2 : Nat.Subtype.orderIsoOfNat (Set.range key) (n.1 - 2) ≤
      Nat.Subtype.orderIsoOfNat (Set.range key) (m.1 - 2) :=
    (Nat.Subtype.orderIsoOfNat (Set.range key)).monotone (by omega)
  exact absurd h2 (not_le.mpr h1)

noncomputable def a (n : PositiveIndex) : ℕ :=
  if h : 2 ≤ n.1 then val (w ⟨n.1, h⟩) else 1

end OMA.P_oeis_a245713

open OMA.P_oeis_a245713 in
theorem OMA.solution : type_of% @OMA.S_oeis_a245713.main := by
  refine ⟨a, ?_, w, ?_, ?_⟩
  · simp [a]
  · intro n
    have : 2 ≤ n.1 := n.2
    simp only [a, dif_pos this]
    rfl
  · intro i j hij
    have hij' : i.1 ≤ j.1 := hij
    by_cases hi : 2 ≤ i.1
    · have hj : 2 ≤ j.1 := le_trans hi hij'
      simp only [a, dif_pos hi, dif_pos hj]
      exact val_mono _ _ hij'
    · simp only [a, dif_neg hi]
      split_ifs with hj
      · have := (bounds (w ⟨j.1, hj⟩)).1
        have := (w ⟨j.1, hj⟩).2.1
        omega
      · exact le_refl _
