import OMAStatements.S_oeis_a347529

open OMA.S_oeis_a347529
open Finset

namespace OMA.P_oeis_a347529

lemma tri_double (d : ℕ) : 2 * triangular d = d * (d + 1) :=
  Nat.two_mul_div_two_of_even (Nat.even_mul_succ_self d)

lemma tri_ge (d : ℕ) : d ≤ triangular d := by
  by_cases h : d = 0
  · omega
  have h' := Nat.mul_le_mul_left d (show 2 ≤ d + 1 by omega)
  have hd := tri_double d
  omega

lemma tri_lt {d e : ℕ} (h : d < e) : triangular d < triangular e := by
  have h1 := Nat.mul_lt_mul_of_pos_right h (show 0 < d + 1 by omega)
  have h2 := Nat.mul_le_mul_left e (show d+1 ≤ e+1 by omega)
  have hd := tri_double d
  have he := tri_double e
  omega

lemma steps_mem {n x d D : ℕ} (h : d ∈ columnSteps n x D) :
    triangular d + d*x ≤ n ∧ d ∣ n - triangular d := by
  induction D with
  | zero => simp [columnSteps] at h
  | succ D ih =>
    rw [columnSteps] at h
    split at h
    · rename_i hc
      split at h
      · rcases List.mem_cons.mp h with rfl | h
        · exact hc
        · exact ih h
      · exact ih (List.mem_of_mem_drop h)
    · exact ih h

lemma steps_survive {d x D : ℕ} (hd : d % 2 = 1) (hD : d ≤ D) :
    d ∈ columnSteps (triangular d + d*x) x D := by
  induction D with
  | zero => omega
  | succ D ih =>
    by_cases he : d = D+1
    · subst d
      rw [columnSteps]
      have hc : triangular (D+1) + (D+1)*x ≤ triangular (D+1) + (D+1)*x ∧
          D+1 ∣ triangular (D+1) + (D+1)*x - triangular (D+1) := by simp
      simp [hc, hd]
    · have hl : d < D+1 := by omega
      have ht := tri_lt hl
      have hm := Nat.mul_le_mul_right x (show d ≤ D+1 by omega)
      rw [columnSteps, if_neg (by omega : ¬ (triangular (D+1) + (D+1)*x ≤ triangular d + d*x ∧
        D+1 ∣ triangular d + d*x - triangular (D+1)))]
      exact ih (by omega)

lemma support (k n : ℕ) (hk : 0 < k) :
    0 < entry n k ↔ ∃ t : ℕ, n = firstRow k + (2*k-1)*t := by
  have hd : 0 < 2*k-1 := by omega
  have ho : (2*k-1) % 2 = 1 := by omega
  unfold entry firstRow
  rw [Finset.sum_pos_iff]
  constructor
  · rintro ⟨x, hx, hp⟩
    split at hp
    · rename_i h
      obtain ⟨hl, t, ht⟩ := steps_mem h
      exact ⟨t, by omega⟩
    · omega
  · rintro ⟨t, rfl⟩
    have h1 := tri_ge (2*k-1)
    have h2 := Nat.mul_le_mul_right t (show 1 ≤ 2*k-1 by omega)
    have hm : t ∈ range (triangular (2*k-1) + (2*k-1)*t) := by
      simp only [mem_range]
      omega
    refine ⟨t, hm, ?_⟩
    rw [if_pos (steps_survive ho (by omega))]
    split <;> omega

lemma lengths (d n : ℕ) (hd : 0 < d) :
    d ∈ consecutiveLengths n ↔ d % 2 = 1 ∧ ∃ t : ℕ, n = triangular d + d*t := by
  classical
  unfold consecutiveLengths
  simp only [mem_filter, mem_Icc]
  have ht := tri_double d
  have hg := tri_ge d
  constructor
  · rintro ⟨⟨_, _⟩, ⟨q, hq⟩, s, ⟨hs, _⟩, he⟩
    have hc : d*(2*q) = d*(2*s+d-1) := by
      calc
        d*(2*q) = 2*n := by rw [hq]; ring
        _ = _ := he
    have hh := Nat.mul_left_cancel hd hc
    refine ⟨by omega, s-1, ?_⟩
    have hsplit : 2*s+d-1 = (d+1)+2*(s-1) := by omega
    rw [hsplit, Nat.mul_add, ← ht] at he
    have hring : d*(2*(s-1)) = 2*(d*(s-1)) := by ring
    omega
  · rintro ⟨ho, t, rfl⟩
    have h2 := Nat.mul_le_mul_right t (show 1 ≤ d by omega)
    have hs : d+1 = 2*((d+1)/2) := by omega
    have htri : triangular d = d*((d+1)/2) := by
      calc
        triangular d = d*(d+1)/2 := rfl
        _ = d*((d+1)/2) := by
          conv_lhs => rw [hs]
          rw [show d*(2*((d+1)/2)) = (d*((d+1)/2))*2 by ring]
          omega
    refine ⟨⟨by omega, by omega⟩, ⟨(d+1)/2+t, by rw [htri, Nat.mul_add]⟩,
      t+1, ⟨by omega, by omega⟩, ?_⟩
    rw [show 2*(t+1)+d-1 = (d+1)+2*t by omega, Nat.mul_add d (d+1), ← ht]
    ring

lemma count (n : ℕ) : (nonzeroColumns n).card = (consecutiveLengths n).card := by
  apply Finset.card_bij (fun k _ => 2*k-1)
  · intro k hk
    simp only [nonzeroColumns, mem_filter, mem_Icc] at hk
    exact (lengths _ _ (by omega)).mpr ⟨by omega, (support k n (by omega)).mp hk.2.2⟩
  · intro a ha b hb he
    simp only [nonzeroColumns, mem_filter, mem_Icc] at ha hb
    omega
  · intro d hd
    have hp : 0 < d := by
      classical
      unfold consecutiveLengths at hd
      simp only [mem_filter, mem_Icc] at hd
      omega
    obtain ⟨ho,t,ht⟩ := (lengths d n hp).mp hd
    have hg := tri_ge d
    refine ⟨(d+1)/2, ?_, by omega⟩
    simp only [nonzeroColumns, mem_filter, mem_Icc]
    have he : 2*((d+1)/2)-1 = d := by omega
    refine ⟨⟨by omega, by omega⟩, ?_, (support _ _ (by omega)).mpr ?_⟩
    · unfold firstRow
      rw [he]
      omega
    · unfold firstRow
      rw [he]
      exact ⟨t, ht⟩

end OMA.P_oeis_a347529

open OMA.P_oeis_a347529

theorem OMA.solution : type_of% @OMA.S_oeis_a347529.main := by
  refine ⟨fun n _ => count n, support, ?_⟩
  intro k i j hk hij hi hj hz
  obtain ⟨t, ht⟩ := (support k i hk).mp hi
  obtain ⟨u, hu⟩ := (support k j hk).mp hj
  have hd : 0 < 2*k-1 := by omega
  have htu : t < u := by
    by_contra! h
    have := Nat.mul_le_mul_left (2*k-1) h
    omega
  have he : u = t+1 := by
    by_contra h
    have hlt := Nat.mul_lt_mul_of_pos_left (show t+1 < u by omega) hd
    have hm : firstRow k + (2*k-1)*(t+1) ∈ Ioo i j := by
      simp only [mem_Ioo, Nat.mul_succ]
      rw [Nat.mul_succ] at hlt
      omega
    have hpos := (support k _ hk).mpr ⟨t+1, rfl⟩
    have hzero := hz _ hm
    omega
  rw [he, Nat.mul_succ] at hu
  omega
