import OMAStatements.S_oeis_a331957

open Finset OMA.S_oeis_a331957

namespace OMA.P331957

def g : ℕ → ℕ → ℕ → ℕ
  | 0, _, _ => 1
  | m + 1, k, s => ∑ j ∈ Ico k (s + 1), (j + 1) * g m j s

theorem S_lt : ∀ n k, n < k → stirling2 n k = 0
  | 0, k + 1, _ => rfl
  | n + 1, k + 1, h => by simp [stirling2, S_lt n (k + 1) (by omega), S_lt n k (by omega)]
  | _, 0, h => by omega

theorem S_self : ∀ n, stirling2 n n = 1
  | 0 => rfl
  | n + 1 => by simp [stirling2, S_lt n (n + 1) (by omega), S_self n]

theorem S_one : ∀ n, stirling2 (n + 1) 1 = 1
  | 0 => rfl
  | n + 1 => by rw [stirling2, Nat.zero_add, S_one n] <;> rfl

theorem g_top : ∀ m k s, k ≤ s + 1 →
    g (m + 1) k (s + 1) = (s + 2) * g m k (s + 1) + g (m + 1) k s
  | 0, k, s, h => by
    simp only [g, mul_one]
    rw [sum_Ico_succ_top h]
    ring
  | m + 1, k, s, h => by
    have e : ∀ j ∈ Ico k (s + 1 + 1), (j + 1) * g (m + 1) j (s + 1)
        = (s + 2) * ((j + 1) * g m j (s + 1)) + (j + 1) * g (m + 1) j s := fun j hj => by
      rw [g_top m j s (by simp at hj; omega)]; ring
    have z : g (m + 1) (s + 1) s = 0 := by simp [g]
    rw [g, sum_congr rfl e, sum_add_distrib, ← mul_sum,
      sum_Ico_succ_top h (fun j => (j + 1) * g (m + 1) j s), z, mul_zero, add_zero]
    rfl

theorem g_zero : ∀ m s, g m 0 s = stirling2 (m + s + 1) (s + 1)
  | 0, s => by simp [g, S_self]
  | m + 1, 0 => by simp [g, g_zero m 0, stirling2]
  | m + 1, s + 1 => by
    rw [g_top m 0 s (by omega), g_zero m (s + 1), g_zero (m + 1) s,
      show m + 1 + (s + 1) + 1 = m + (s + 1) + 1 + 1 by omega,
      show m + 1 + s + 1 = m + (s + 1) + 1 by omega]
    rfl

theorem cf : ∀ n k, k ≤ n →
    kurkovR (n + 1) k = (k + 1) * ∑ s ∈ Ico k (n + 1), g (n - s) k s * kurkovR s s
  | 0, k, h => by
    obtain rfl : k = 0 := by omega
    simp [kurkovR, g]
  | n + 1, k, h => by
    rw [kurkovR, if_pos (by omega), sum_Ico_succ_top (show k ≤ n + 1 by omega),
      sum_Ico_succ_top (show k ≤ n + 1 by omega), Nat.sub_self, g, one_mul]
    congr 2
    rw [sum_congr rfl fun j hj => cf n j (by simp at hj; omega)]
    simp only [mul_sum]
    rw [sum_comm' (t' := Ico k (n + 1)) (s' := fun s => Ico k (s + 1))
      (by intro x y; simp only [mem_Ico]; omega)]
    refine sum_congr rfl fun s hs => ?_
    simp only [mem_Ico] at hs
    rw [show n + 1 - s = n - s + 1 by omega, g, sum_mul]
    exact sum_congr rfl fun j _ => by ring

theorem dg (n : ℕ) :
    kurkovR (n + 1) (n + 1) = ∑ s ∈ range (n + 1), stirling2 (n + 2) (s + 1) * kurkovR s s := by
  rw [kurkovR, if_neg (by omega), if_pos rfl,
    Fin.sum_univ_eq_sum_range (fun j => kurkovR (n + 1) j),
    sum_congr rfl fun k hk => cf n k (by simp at hk; omega)]
  simp only [mul_sum]
  rw [sum_comm' (t' := range (n + 1)) (s' := fun s => range (s + 1))
    (by intro x y; simp only [mem_range, mem_Ico]; omega)]
  refine sum_congr rfl fun s hs => ?_
  simp only [mem_range] at hs
  rw [show stirling2 (n + 2) (s + 1) = g (n - s + 1) 0 s by
    rw [g_zero]; congr 1; omega, g, range_eq_Ico, sum_mul]
  exact sum_congr rfl fun j _ => by ring

theorem hT (k : ℕ) : kurkovR (k + 2) 0 = 2 * kurkovR (k + 1) (k + 1) := by
  rw [kurkovR, if_pos (by omega), zero_add, one_mul, ← range_eq_Ico, sum_range_succ]
  rw [show kurkovR (k + 1) (k + 1) = ∑ j ∈ range (k + 1), kurkovR (k + 1) j by
    rw [kurkovR, if_neg (by omega), if_pos rfl, Fin.sum_univ_eq_sum_range (fun j => kurkovR (k + 1) j)]]
  ring

end OMA.P331957

open OMA.P331957

theorem OMA.solution : type_of% @OMA.S_oeis_a331957.main := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    rcases n with _ | _ | n
    · simp [a331957, kurkovR]
    · rw [a331957, kurkovR, if_pos (by omega)]
      simp [kurkovR.eq_1]
    · rw [a331957, Fin.sum_univ_eq_sum_range (fun k => stirling2 (n + 2) (k + 1) * a331957 (k + 1)),
        hT, dg, sum_range_succ', sum_range_succ', S_one]
      rw [sum_congr rfl fun k hk => by
        rw [ih (k + 1 + 1) (by simp at hk; omega), hT],
        show a331957 (0 + 1) = 1 by rw [a331957]; simp, kurkovR.eq_1, mul_add, mul_sum]
      rw [sum_congr rfl fun k _ => show stirling2 (n + 2) (k + 1 + 1) * (2 * kurkovR (k + 1) (k + 1))
        = 2 * (stirling2 (n + 2) (k + 1 + 1) * kurkovR (k + 1) (k + 1)) by ring]
      ring
