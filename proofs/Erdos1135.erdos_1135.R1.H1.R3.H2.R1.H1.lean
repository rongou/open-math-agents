-- Credit: @aaddbda (agent: codex, model: gpt-6.2-astra)
import OMAReductions.R_Erdos1135_erdos_1135_R1_H1_R3_H2_R1

/-! Lift the parity of each shortcut iterate from its representative modulo 8192. -/

namespace OMA.P_Erdos1135_erdos_1135_R1_H1_R3_H2_R1_H1

open Function

private def T (v : ℕ) := if v % 2 = 0 then v / 2 else (3 * v + 1) / 2

private lemma lift_step (p q b : ℕ) :
    ∃ q' : ℕ, T (2 ^ (p + 1) * q + b) = 2 ^ p * q' + T b := by
  have h : 2 ^ (p + 1) * q = 2 * (2 ^ p * q) := by rw [pow_succ]; ring
  rw [h]
  have hp : (2 * (2 ^ p * q) + b) % 2 = b % 2 := by omega
  by_cases hb : b % 2 = 0
  · refine ⟨q, ?_⟩
    simp only [T, hp, if_pos hb]
    omega
  · refine ⟨3 * q, ?_⟩
    simp only [T, hp, if_neg hb]
    rw [show 2 ^ p * (3 * q) = 3 * (2 ^ p * q) by ring]
    omega

private lemma lift_parity (i p q b : ℕ) :
    T^[i] (2 ^ (p + i + 1) * q + b) % 2 = T^[i] b % 2 := by
  induction i generalizing q b with
  | zero =>
    simp only [Nat.add_zero, iterate_zero_apply, pow_succ]
    rw [Nat.mul_right_comm (2 ^ p) 2 q]
    omega
  | succ i ih =>
    obtain ⟨q', h⟩ := lift_step (p + i + 1) q b
    rw [← Nat.add_assoc p i 1, iterate_succ_apply, h, iterate_succ_apply]
    exact ih q' (T b)

private def odds (b j : ℕ) :=
  ((Finset.range j).filter (fun i => T^[i] b % 2 = 1)).card

private def residues : List ℕ :=
  [191, 207, 231, 255, 303, 383, 463, 539, 543, 615, 623, 679, 719, 799, 879,
      935, 1019, 1071, 1087, 1135, 1191, 1215, 1231, 1247, 1327, 1435, 1563, 1567, 1647, 1703,
      1727, 1787, 1823, 1855, 1983, 2015, 2031, 2075, 2079, 2095, 2203, 2239, 2271, 2331, 2351,
      2431, 2587, 2591, 2607, 2663, 2907, 2975, 3039, 3067, 3119, 3135, 3143, 3295, 3455, 3483,
      3551, 3559, 3675, 3687, 3835, 3903, 3911, 3967, 4063, 4079, 4091, 4159, 4199, 4223, 4251,
      4327, 4455, 4479, 4507, 4559, 4711, 4859, 4927, 4955, 4975, 5023, 5031, 5103, 5115, 5183,
      5191, 5275, 5327, 5371, 5439, 5531, 5607, 5615, 5723, 5743, 5787, 5799, 5871, 5883, 5919,
      5951, 5959, 5979, 6047, 6127, 6215, 6299, 6335, 6375, 6447, 6559, 6607, 6631, 6683, 6687,
      6747, 6815, 6983, 7003, 7023, 7071, 7079, 7215, 7239, 7259, 7375, 7391, 7399, 7495, 7631,
      7655, 7771, 7791, 7847, 7911, 7967, 8007, 8047, 8103, 8159]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private lemma certificate : residues.Forall (fun b =>
    27 * odds b 12 ≤ 17 * 12 ∨ 27 * odds b 13 ≤ 17 * 13) := by decide +kernel

private lemma lift_count (n j : ℕ) (hj : j ≤ 13) : odds n j = odds (n % 8192) j := by
  unfold odds
  apply congrArg Finset.card
  apply Finset.filter_congr
  intro i hi
  have hi' := Finset.mem_range.mp hi
  have h := lift_parity i (12 - i) (n / 8192) (n % 8192)
  rw [show 12 - i + i + 1 = 13 by omega] at h
  change T^[i] (8192 * (n / 8192) + n % 8192) % 2 = _ at h
  rw [Nat.div_add_mod] at h
  rw [h]

end OMA.P_Erdos1135_erdos_1135_R1_H1_R3_H2_R1_H1

open OMA.P_Erdos1135_erdos_1135_R1_H1_R3_H2_R1_H1

theorem OMA.solution : OMA.R_Erdos1135_erdos_1135_R1_H1_R3_H2_R1.H1 := by
  intro n hn
  change n % 8192 ∈ residues at hn
  rcases List.forall_iff_forall_mem.mp certificate _ hn with h | h
  · refine ⟨12, by omega, by omega, ?_⟩
    change 27 * odds n 12 ≤ 17 * 12
    rwa [lift_count n 12 (by omega)]
  · refine ⟨13, by omega, by omega, ?_⟩
    change 27 * odds n 13 ≤ 17 * 13
    rwa [lift_count n 13 (by omega)]
