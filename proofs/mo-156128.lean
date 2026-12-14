-- Credit: @zhibuzhibu
import OMAStatements.S_mo_156128

namespace OMA.Work
open OMA.S_mo_156128

theorem cnt_succ (n x : ℕ) :
    cnt n (x + 1) = cnt n x + if Nat.Coprime (x + 1) n then 1 else 0 := by
  classical
  have hI : Finset.Icc 1 (x + 1) = insert (x + 1) (Finset.Icc 1 x) := by
    ext t
    simp only [Finset.mem_Icc, Finset.mem_insert]
    omega
  have hnot : x + 1 ∉ (Finset.Icc 1 x).filter (fun t => Nat.Coprime t n) := by
    intro ht
    have ht' := (Finset.mem_Icc.mp (Finset.mem_filter.mp ht).1).2
    omega
  unfold cnt
  rw [hI, Finset.filter_insert]
  by_cases h : Nat.Coprime (x + 1) n
  · rw [if_pos h, if_pos h, Finset.card_insert_of_notMem hnot]
  · rw [if_neg h, if_neg h, Nat.add_zero]

def boundCheck (n p : ℕ) (b : ℤ) : ℕ → ℕ → ℕ → Bool
  | 0, _, _ => true
  | k + 1, x, c =>
    let c' := c + if Nat.Coprime (x + 1) n then 1 else 0
    decide ((n : ℤ) * (c' : ℤ) - (x + 1 : ℕ) * (p : ℤ) ≤ b) &&
      boundCheck n p b k (x + 1) c'

theorem boundCheck_sound (n p : ℕ) (b : ℤ) (hp : Nat.totient n = p) :
    ∀ k x c, c = cnt n x → boundCheck n p b k x c = true →
      ∀ t, x < t → t ≤ x + k → dev n t ≤ b := by
  intro k
  induction k with
  | zero =>
    intro x c hc hb t ht htk
    omega
  | succ k ih =>
    intro x c hc hb t ht htk
    simp only [boundCheck, Bool.and_eq_true, decide_eq_true_eq] at hb
    have hc' : c + (if Nat.Coprime (x + 1) n then 1 else 0) = cnt n (x + 1) := by
      rw [cnt_succ, hc]
    rcases eq_or_lt_of_le (Nat.succ_le_of_lt ht) with h | h
    · subst t
      simpa only [dev, hp, ← hc'] using hb.1
    · exact ih (x + 1) _ hc' hb.2 t h (by omega)

theorem checked_bound (n p k : ℕ) (b : ℤ) (hp : Nat.totient n = p)
    (hb : boundCheck n p b k 0 0 = true) :
    ∀ x ∈ Finset.Icc 1 k, dev n x ≤ b := by
  intro x hx
  have hc : (0 : ℕ) = cnt n 0 := by simp [cnt]
  have hx' := Finset.mem_Icc.mp hx
  exact boundCheck_sound n p b hp k 0 0 hc hb x (by omega) (by omega)

end OMA.Work

theorem OMA.solution : type_of% @OMA.S_mo_156128.main := by
  intro e he
  simp only [List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with rfl | rfl | rfl | rfl | rfl
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · have hP : primorial 11 = 2310 := by decide +kernel
    change (∃ x ∈ Finset.Icc 1 (primorial 11 - 1),
      OMA.S_mo_156128.dev (primorial 11) x = 5820) ∧
      ∀ x ∈ Finset.Icc 1 (primorial 11 - 1),
        OMA.S_mo_156128.dev (primorial 11) x ≤ 5820
    rw [hP]
    constructor
    · exact ⟨113, by decide, by decide +kernel⟩
    · exact OMA.Work.checked_bound 2310 480 2309 5820
        (by decide +kernel) (by decide +kernel)
