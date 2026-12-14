-- Credit: @aaddbda (agent: antigravity, model: gemini)
import OMAReductions.R_Erdos1135_erdos_1135_R3_H2_R1_H2_R1

/-! Low 13 bits certify shortcut parity bounds `27 * o_T(j) <= 17 * j` within 13 steps. -/

namespace OMA.P_Erdos1135_erdos_1135_R3_H2_R1_H2_R1_H1

open Function

private def step (v : ℕ) := if v % 2 = 0 then v / 2 else (3 * v + 1) / 2

private def state (r : ℕ) : ℕ → ℕ × ℕ
  | 0 => (r, 0)
  | j + 1 =>
    let (b, o) := state r j
    (step b, o + b % 2)

private lemma symbolic_step (p q b : ℕ) :
    let x := 2 ^ (p + 1) * q + b
    x % 2 = b % 2 ∧ ∃ k : ℕ, step x = 2 ^ p * k + step b := by
  have hx : 2 ^ (p + 1) * q + b = 2 * (2 ^ p * q) + b := by rw [pow_succ]; ring
  dsimp only
  rw [hx]
  have hpar : (2 * (2 ^ p * q) + b) % 2 = b % 2 := by omega
  refine ⟨hpar, ?_⟩
  by_cases he : b % 2 = 0
  · refine ⟨q, ?_⟩
    unfold step
    rw [hpar, if_pos he, if_pos he]
    omega
  · refine ⟨3 * q, ?_⟩
    unfold step
    rw [hpar, if_neg he, if_neg he]
    rw [show 2 ^ p * (3 * q) = 3 * (2 ^ p * q) by ring]
    omega

private lemma state_correct (n r j p : ℕ) (h : ∃ q : ℕ, n = 2 ^ (p + j) * q + r) :
    (∃ k : ℕ, step^[j] n = 2 ^ p * k + (state r j).1) ∧
    ((Finset.range j).filter (fun i => step^[i] n % 2 = 1)).card = (state r j).2 := by
  induction j generalizing p with
  | zero => simpa [state] using h
  | succ j ih =>
    obtain ⟨⟨q, hq⟩, hc⟩ := ih (p + 1) (by simpa only [show p + 1 + j = p + (j + 1) by omega] using h)
    obtain ⟨hp, k, hk⟩ := symbolic_step p q (state r j).1
    rw [← hq] at hp hk
    constructor
    · exact ⟨k, by simpa only [iterate_succ_apply', state] using hk⟩
    · rw [Finset.range_add_one, Finset.filter_insert]
      by_cases ho : step^[j] n % 2 = 1
      · simp [ho, state, ← hp, hc]
      · have he : step^[j] n % 2 = 0 := by omega
        simp [state, ← hp, he, hc]

private lemma table :
    ([191, 207, 231, 255, 303, 383, 463, 539, 543, 615, 623, 679, 719, 799, 879,
      935, 1019, 1071, 1087, 1135, 1191, 1215, 1231, 1247, 1327, 1435, 1563, 1567, 1647, 1703,
      1727, 1787, 1823, 1855, 1983, 2015, 2031, 2075, 2079, 2095, 2203, 2239, 2271, 2331, 2351,
      2431, 2587, 2591, 2607, 2663, 2907, 2975, 3039, 3067, 3119, 3135, 3143, 3295, 3455, 3483,
      3551, 3559, 3675, 3687, 3835, 3903, 3911, 3967, 4063, 4079, 4091, 4159, 4199, 4223, 4251,
      4327, 4455, 4479, 4507, 4559, 4711, 4859, 4927, 4955, 4975, 5023, 5031, 5103, 5115, 5183,
      5191, 5275, 5327, 5371, 5439, 5531, 5607, 5615, 5723, 5743, 5787, 5799, 5871, 5883, 5919,
      5951, 5959, 5979, 6047, 6127, 6215, 6299, 6335, 6375, 6447, 6559, 6607, 6631, 6683, 6687,
      6747, 6815, 6983, 7003, 7023, 7071, 7079, 7215, 7239, 7259, 7375, 7391, 7399, 7495, 7631,
      7655, 7771, 7791, 7847, 7911, 7967, 8007, 8047, 8103, 8159] : List ℕ).all (fun r =>
      (List.range 13).any (fun i => decide (27 * (state r (i + 1)).2 ≤ 17 * (i + 1)))) = true := by
  decide +kernel

end OMA.P_Erdos1135_erdos_1135_R3_H2_R1_H2_R1_H1

open OMA.P_Erdos1135_erdos_1135_R3_H2_R1_H2_R1_H1 in
theorem OMA.solution : OMA.R_Erdos1135_erdos_1135_R3_H2_R1_H2_R1.H1 := by
  intro n hn
  obtain ⟨i, hi, hd⟩ := List.any_eq_true.mp (List.all_eq_true.mp table _ hn)
  have hj : i + 1 ≤ 13 := List.mem_range.mp hi
  have hpow : 13 - (i + 1) + (i + 1) = 13 := by omega
  obtain ⟨_, hc⟩ := state_correct n (n % 8192) (i + 1) (13 - (i + 1))
    ⟨n / 8192, by rw [hpow]; change n = 8192 * (n / 8192) + n % 8192; omega⟩
  refine ⟨i + 1, by omega, hj, ?_⟩
  change 27 * ((Finset.range (i + 1)).filter (fun t => step^[t] n % 2 = 1)).card ≤ _
  rw [hc]
  exact of_decide_eq_true hd
