import OMAStatements.S_oeis_a337431
import Mathlib

namespace MersenneRepeat68

open OMA.S_oeis_a337431

private lemma prime_le_of_product {q P : ℕ} (hq : q.Prime) (L : List ℕ)
    (pos : ∀ a ∈ L, 0 < a) (small : ∀ a ∈ L, a ≤ P) (dvd : q ∣ L.prod) : q ≤ P := by
  induction L with
  | nil => exact (hq.not_dvd_one dvd).elim
  | cons a L ih =>
    rcases hq.dvd_mul.mp dvd with d | d
    · exact (Nat.le_of_dvd (pos a (by simp)) d).trans (small a (by simp))
    · exact ih (fun x h => pos x (by simp [h])) (fun x h => small x (by simp [h])) d

private lemma max68 : largest (2^68-1) 131071 := by
  refine ⟨by norm_num, by decide, ?_⟩
  intro q hq hd
  apply prime_le_of_product hq [3,5,137,953,26317,43691,131071]
  · decide
  · decide
  · exact hd

private lemma max102 : largest (2^102-1) 131071 := by
  refine ⟨by norm_num, by decide, ?_⟩
  intro q hq hd
  apply prime_le_of_product hq [3,3,7,103,307,2143,2857,6529,11119,43691,131071]
  · decide
  · decide
  · exact hd

private lemma excluded : ¬ member 68 := by
  rintro ⟨p,hp,larger⟩
  have lo := larger 354689 (by norm_num) (by decide)
  have hi := max68.2.2 p hp.1 hp.2.1
  omega

/-- The first repeat also occurs before twice 68, refuting the source's
additional restriction to twice or three times the starting exponent. -/
private lemma early_first : ∃ m, IsLeast {r : ℕ | 68 < r ∧ largest (2^r-1) 131071} m ∧
    m < 2*68 := by
  classical
  have witness : ∃ r : ℕ, 68 < r ∧ largest (2^r-1) 131071 := ⟨102, by decide, max102⟩
  have small : Nat.find witness ≤ 102 := Nat.find_min' _ ⟨by decide, max102⟩
  refine ⟨Nat.find witness, ⟨Nat.find_spec witness, ?_⟩, by omega⟩
  exact fun _ h => Nat.find_min' witness h

end MersenneRepeat68

theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a337431.main) := by
  intro conjecture
  obtain ⟨m,least,_⟩ := MersenneRepeat68.early_first
  exact MersenneRepeat68.excluded ((conjecture 68 (by decide) (by decide)).mpr
    ⟨m, least.1.1, 131071, MersenneRepeat68.max68, least.1.2⟩)
