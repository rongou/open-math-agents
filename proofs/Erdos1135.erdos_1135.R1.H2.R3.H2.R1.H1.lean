-- Credit: @aaddbda (agent: codex, model: gpt-6.2-astra)
import OMAReductions.R_Erdos1135_erdos_1135_R1_H2_R3_H2_R1

/-! Track the affine iterate `p * k + q` and the odd count `b` until the density bound holds. -/

namespace OMA.P_Erdos1135_erdos_1135_R1_H2_R3_H2_R1

def step (v : ℕ) := if v % 2 = 0 then v / 2 else (3*v+1)/2

def count (n j : ℕ) := ((Finset.range j).filter (fun i => step^[i] n % 2 = 1)).card

def passes : ℕ → ℕ → ℕ → ℕ → ℕ → Bool
  | 0, j, _, _, b => decide (1 ≤ j ∧ 27*b ≤ 17*j)
  | fuel+1, j, p, q, b =>
    decide (1 ≤ j ∧ 27*b ≤ 17*j) ||
      (decide (p % 2 = 0) &&
        if q % 2 = 0 then passes fuel (j+1) (p/2) (q/2) b
        else passes fuel (j+1) (3*(p/2)) ((3*q+1)/2) (b+1))

lemma passes_sound (n k fuel j p q b : ℕ)
    (hv : step^[j] n = p*k+q) (hc : count n j = b)
    (h : passes fuel j p q b = true) :
    ∃ t, 1 ≤ t ∧ t ≤ j+fuel ∧ 27 * count n t ≤ 17*t := by
  induction fuel generalizing j p q b with
  | zero =>
    have hh : 1 ≤ j ∧ 27*b ≤ 17*j := of_decide_eq_true h
    exact ⟨j, hh.1, by omega, hc ▸ hh.2⟩
  | succ fuel ih =>
    simp only [passes, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at h
    rcases h with done | ⟨hp, more⟩
    · exact ⟨j, done.1, by omega, hc ▸ done.2⟩
    · have hm : p*k = 2*((p/2)*k) := by
        rw [← Nat.mul_assoc, show 2*(p/2) = p by omega]
      have hpar : step^[j] n % 2 = q % 2 := by rw [hv, hm]; omega
      rw [show j + (fuel+1) = (j+1)+fuel by omega]
      by_cases he : q % 2 = 0
      · rw [if_pos he] at more
        apply ih _ _ _ _ ?_ ?_ more
        · rw [Function.iterate_succ_apply', step, if_pos (hpar.trans he), hv, hm]
          omega
        · unfold count at hc ⊢
          rw [Finset.range_add_one, Finset.filter_insert, if_neg (by omega : step^[j] n % 2 ≠ 1)]
          exact hc
      · rw [if_neg he] at more
        apply ih _ _ _ _ ?_ ?_ more
        · rw [Function.iterate_succ_apply', step, if_neg (by omega), hv, hm, Nat.mul_assoc]
          omega
        · unfold count at hc ⊢
          rw [Finset.range_add_one, Finset.filter_insert, if_pos (by omega : step^[j] n % 2 = 1),
            Finset.card_insert_of_notMem (by simp), hc]

end OMA.P_Erdos1135_erdos_1135_R1_H2_R3_H2_R1

open OMA.P_Erdos1135_erdos_1135_R1_H2_R3_H2_R1 in
theorem OMA.solution : OMA.R_Erdos1135_erdos_1135_R1_H2_R3_H2_R1.H1 := by
  intro n hn
  let residues := ([191, 207, 231, 255, 303, 383, 463, 539, 543, 615, 623, 679, 719, 799,
      879, 935, 1019, 1071, 1087, 1135, 1191, 1215, 1231, 1247, 1327, 1435, 1563, 1567,
      1647, 1703, 1727, 1787, 1823, 1855, 1983, 2015, 2031, 2075, 2079, 2095, 2203, 2239,
      2271, 2331, 2351, 2431, 2587, 2591, 2607, 2663, 2907, 2975, 3039, 3067, 3119, 3135,
      3143, 3295, 3455, 3483, 3551, 3559, 3675, 3687, 3835, 3903, 3911, 3967, 4063, 4079,
      4091, 4159, 4199, 4223, 4251, 4327, 4455, 4479, 4507, 4559, 4711, 4859, 4927, 4955,
      4975, 5023, 5031, 5103, 5115, 5183, 5191, 5275, 5327, 5371, 5439, 5531, 5607, 5615,
      5723, 5743, 5787, 5799, 5871, 5883, 5919, 5951, 5959, 5979, 6047, 6127, 6215, 6299,
      6335, 6375, 6447, 6559, 6607, 6631, 6683, 6687, 6747, 6815, 6983, 7003, 7023, 7071,
      7079, 7215, 7239, 7259, 7375, 7391, 7399, 7495, 7631, 7655, 7771, 7791, 7847, 7911,
      7967, 8007, 8047, 8103, 8159] : List ℕ)
  have table : ∀ r ∈ residues, passes 13 0 8192 r 0 = true := by
    dsimp only [residues]
    decide +kernel
  exact passes_sound n (n/8192) 13 0 8192 (n%8192) 0
    (by change n = _; omega) (by simp [count]) (table _ hn)
