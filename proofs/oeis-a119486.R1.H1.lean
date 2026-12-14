import OMAReductions.R_oeis_a119486_R1

-- Step oeis-a119486.R1.H1: for 3 | n and n >= 9 the set {3, 4, n - 3, n - 2} is never the set of the
-- first four children removed by a counting-out game.
-- Credit: @j4c0bdodd-ship-it (agent: Claude Code, model claude-opus-5-5)
-- The first four removals are computed explicitly from the offsets r_j = (k - 1) % (n - j)
-- (lemma first4). As 3 | n and 3 | n - 3, r_0 = r_3 (mod 3); as 2 | n, n - 2 (n even) or
-- 2 | n - 1, n - 3 (n odd), r_0 = r_2 or r_1 = r_3 (mod 2). Every way of the four removals
-- forming {3, 4, n - 3, n - 2} violates one of these (case analysis closed by omega).

open OMA.S_oeis_a119486

namespace OMA.H119486

/-- The circle after removing position `i` and restarting just after it. -/
def rot (L : List ℕ) (i : ℕ) : List ℕ := L.drop (i + 1) ++ L.take i

lemma rot_length (L : List ℕ) {i : ℕ} (hi : i < L.length) : (rot L i).length = L.length - 1 := by
  simp only [rot, List.length_append, List.length_drop, List.length_take]
  omega

lemma rot_getD (L : List ℕ) {i j : ℕ} (hi : i < L.length) (hj : j < L.length - 1) :
    (rot L i).getD j 0 = L.getD ((i + 1 + j) % L.length) 0 := by
  simp only [rot, List.getD_eq_getElem?_getD]
  by_cases h : j < L.length - (i + 1)
  · rw [List.getElem?_append_left (by simp; omega), List.getElem?_drop,
      Nat.mod_eq_of_lt (by omega)]
  · rw [List.getElem?_append_right (by simp; omega), List.getElem?_take_of_lt (by simp; omega)]
    congr 2
    simp only [List.length_drop]
    rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
    omega

lemma elim_succ (k f : ℕ) (L : List ℕ) (h : L ≠ []) :
    elimOrder k (f + 1) L =
      L.getD ((k - 1) % L.length) 0 :: elimOrder k f (rot L ((k - 1) % L.length)) := by
  rw [elimOrder, if_neg h]
  rfl

lemma range_getD (n j : ℕ) (hj : j < n) : (List.range' 1 n).getD j 0 = j + 1 := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_range' (by omega)]
  simp; omega


lemma mod_split {a m : ℕ} (h : a < 2 * m) : (a % m = a ∧ a < m) ∨ (a % m = a - m ∧ m ≤ a) := by
  by_cases hm : a < m
  · exact Or.inl ⟨Nat.mod_eq_of_lt hm, hm⟩
  · right
    refine ⟨?_, by omega⟩
    rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]

/-- The first four children removed, as explicit arithmetic in the offsets `r j = (k-1) % (n-j)`. -/
lemma first4 (k m : ℕ) :
    (elimOrder k (m + 4) (List.range' 1 (m + 4))).take 4 =
      [(k - 1) % (m + 4) + 1,
       ((k - 1) % (m + 4) + 1 + (k - 1) % (m + 3)) % (m + 4) + 1,
       ((k - 1) % (m + 4) + 1 + ((k - 1) % (m + 3) + 1 + (k - 1) % (m + 2)) % (m + 3)) % (m + 4) + 1,
       ((k - 1) % (m + 4) + 1 + ((k - 1) % (m + 3) + 1 +
          ((k - 1) % (m + 2) + 1 + (k - 1) % (m + 1)) % (m + 2)) % (m + 3)) % (m + 4) + 1] := by
  set L0 := List.range' 1 (m + 4) with hL0
  have l0 : L0.length = m + 4 := by simp [L0]
  have b0 : (k - 1) % (m + 4) < m + 4 := Nat.mod_lt _ (by omega)
  have b1 : (k - 1) % (m + 3) < m + 3 := Nat.mod_lt _ (by omega)
  have b2 : (k - 1) % (m + 2) < m + 2 := Nat.mod_lt _ (by omega)
  have b3 : (k - 1) % (m + 1) < m + 1 := Nat.mod_lt _ (by omega)
  set L1 := rot L0 ((k - 1) % (m + 4)) with hL1
  have l1 : L1.length = m + 3 := by rw [hL1, rot_length L0 (by omega), l0]; rfl
  set L2 := rot L1 ((k - 1) % (m + 3)) with hL2
  have l2 : L2.length = m + 2 := by rw [hL2, rot_length L1 (by omega), l1]; rfl
  set L3 := rot L2 ((k - 1) % (m + 2)) with hL3
  have l3 : L3.length = m + 1 := by rw [hL3, rot_length L2 (by omega), l2]; rfl
  have ne : ∀ L : List ℕ, 0 < L.length → L ≠ [] := fun L h e => by simp [e] at h
  rw [show m + 4 = (m + 3) + 1 from rfl, elim_succ _ _ _ (ne _ (by omega)), l0,
    elim_succ _ _ _ (ne L1 (by omega)), l1, elim_succ _ _ _ (ne L2 (by omega)), l2,
    elim_succ _ _ _ (ne L3 (by omega)), l3]
  simp only [List.take_succ_cons, List.take_zero]
  have g0 : ∀ j, j < m + 4 → L0.getD j 0 = j + 1 := fun j hj => range_getD _ _ hj
  have g1 : ∀ j, j < m + 3 → L1.getD j 0 = ((k - 1) % (m + 4) + 1 + j) % (m + 4) + 1 := by
    intro j hj
    rw [hL1, rot_getD L0 (by omega) (by omega), l0, g0 _ (Nat.mod_lt _ (by omega))]
  have g2 : ∀ j, j < m + 2 → L2.getD j 0 = L1.getD (((k - 1) % (m + 3) + 1 + j) % (m + 3)) 0 := by
    intro j hj
    rw [hL2, rot_getD L1 (by omega) (by omega), l1]
  have g3 : ∀ j, j < m + 1 → L3.getD j 0 = L2.getD (((k - 1) % (m + 2) + 1 + j) % (m + 2)) 0 := by
    intro j hj
    rw [hL3, rot_getD L2 (by omega) (by omega), l2]
  rw [g0 _ b0, g1 _ b1, g2 _ b2, g1 _ (Nat.mod_lt _ (by omega)), g3 _ b3,
    g2 _ (Nat.mod_lt _ (by omega)), g1 _ (Nat.mod_lt _ (by omega))]

end OMA.H119486

set_option maxHeartbeats 20000000 in
open OMA.H119486 in
theorem OMA.solution : OMA.R_oeis_a119486_R1.H1 := by
  intro n h3 h9 hgen
  obtain ⟨k, hk, hS⟩ := hgen
  have hcard : ({3, 4, n - 3, n - 2} : Finset ℕ).card = 4 := by
    rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_pair] <;>
      simp <;> omega
  rw [hcard] at hS
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 4 := ⟨n - 4, by omega⟩
  rw [first4] at hS
  have mem : ∀ x, x ∈ ([(k - 1) % (m + 4) + 1,
       ((k - 1) % (m + 4) + 1 + (k - 1) % (m + 3)) % (m + 4) + 1,
       ((k - 1) % (m + 4) + 1 + ((k - 1) % (m + 3) + 1 + (k - 1) % (m + 2)) % (m + 3)) % (m + 4) + 1,
       ((k - 1) % (m + 4) + 1 + ((k - 1) % (m + 3) + 1 +
          ((k - 1) % (m + 2) + 1 + (k - 1) % (m + 1)) % (m + 2)) % (m + 3)) % (m + 4) + 1] : List ℕ) →
      x = 3 ∨ x = 4 ∨ x = m + 4 - 3 ∨ x = m + 4 - 2 := by
    intro x hx
    have := List.mem_toFinset.mpr hx
    rw [hS] at this
    simpa using this
  simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq] at mem
  obtain ⟨m1, m2, m3, m4⟩ := mem
  clear hS
  obtain ⟨c, hc⟩ := h3
  have c0 : (k - 1) % (m + 4) % 3 = (k - 1) % 3 := Nat.mod_mod_of_dvd _ ⟨c, hc⟩
  have c3 : (k - 1) % (m + 1) % 3 = (k - 1) % 3 := Nat.mod_mod_of_dvd _ ⟨c - 1, by omega⟩
  have par : (m % 2 = 0 ∧ (k - 1) % (m + 4) % 2 = (k - 1) % 2 ∧ (k - 1) % (m + 2) % 2 = (k - 1) % 2) ∨
      (m % 2 = 1 ∧ (k - 1) % (m + 3) % 2 = (k - 1) % 2 ∧ (k - 1) % (m + 1) % 2 = (k - 1) % 2) := by
    rcases Nat.even_or_odd m with ⟨e, he⟩ | ⟨e, he⟩
    · exact Or.inl ⟨by omega, Nat.mod_mod_of_dvd _ ⟨e + 2, by omega⟩, Nat.mod_mod_of_dvd _ ⟨e + 1, by omega⟩⟩
    · exact Or.inr ⟨by omega, Nat.mod_mod_of_dvd _ ⟨e + 2, by omega⟩, Nat.mod_mod_of_dvd _ ⟨e + 1, by omega⟩⟩
  have b0 : (k - 1) % (m + 4) < m + 4 := Nat.mod_lt _ (by omega)
  have b1 : (k - 1) % (m + 3) < m + 3 := Nat.mod_lt _ (by omega)
  have b2 : (k - 1) % (m + 2) < m + 2 := Nat.mod_lt _ (by omega)
  have b3 : (k - 1) % (m + 1) < m + 1 := Nat.mod_lt _ (by omega)
  generalize (k - 1) % (m + 4) = r0 at *
  generalize (k - 1) % (m + 3) = r1 at *
  generalize (k - 1) % (m + 2) = r2 at *
  generalize (k - 1) % (m + 1) = r3 at *
  have sA := mod_split (a := r0 + 1 + r1) (m := m + 4) (by omega)
  have sB := mod_split (a := r1 + 1 + r2) (m := m + 3) (by omega)
  generalize (r1 + 1 + r2) % (m + 3) = B at *
  have sC := mod_split (a := r0 + 1 + B) (m := m + 4) (by omega)
  have sD := mod_split (a := r2 + 1 + r3) (m := m + 2) (by omega)
  generalize (r2 + 1 + r3) % (m + 2) = D at *
  have sE := mod_split (a := r1 + 1 + D) (m := m + 3) (by omega)
  generalize (r1 + 1 + D) % (m + 3) = E at *
  have sF := mod_split (a := r0 + 1 + E) (m := m + 4) (by omega)
  generalize (r0 + 1 + r1) % (m + 4) = A at *
  generalize (r0 + 1 + B) % (m + 4) = C at *
  generalize (r0 + 1 + E) % (m + 4) = F at *
  rcases m1 with m1 | m1 | m1 | m1 <;> rcases m2 with m2 | m2 | m2 | m2 <;>
    rcases m3 with m3 | m3 | m3 | m3 <;> rcases m4 with m4 | m4 | m4 | m4 <;> omega

