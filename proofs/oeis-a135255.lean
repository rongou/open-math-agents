import OMAStatements.S_oeis_a135255
import Mathlib

namespace AirLyndon
open OMA.S_oeis_a135255

private theorem move_one (l : List ℕ) (hl : ∀ d ∈ l, 1 ≤ d) :
    ¬ List.Lex (· < ·) (l ++ [1]) (1::l) := by
  induction l with
  | nil => simp
  | cons b l ih =>
    have hb := hl b (by simp)
    have h' := ih (fun d hd => hl d (by simp [hd]))
    by_cases he : b=1
    · subst b
      simpa [List.cons_append,List.lex_cons_iff] using h'
    · intro h
      cases h with
      | rel h => omega
      | cons h => contradiction

private theorem last_digit {n : ℕ} (h : isLyndonNumber n) (hn : 1 < n) :
    n % 10 = 2 := by
  let l := (Nat.digits 10 (n/10)).reverse
  have hw : decimalWord n = l ++ [n%10] := by
    rw [decimalWord,Nat.digits_eq_cons_digits_div (by decide) (by omega)]
    simp [l]
  have hlast := h.1.2 (n%10) (by simp [hw])
  rcases hlast with he|he
  · have hne : l ≠ [] := by
      intro hempty
      have hz : n/10=0 := by
        have hd : Nat.digits 10 (n/10) = [] := by simpa [l] using hempty
        exact Nat.digits_eq_nil_iff_eq_zero.mp hd
      omega
    have hrot := h.2 l.length (List.length_pos_iff.mpr hne)
      (by simp [hw])
    rw [hw,List.rotate_append_length_eq,he] at hrot
    exact False.elim (move_one l (fun d hd => by
      have := h.1.2 d (by simp [hw,hd])
      omega) hrot)
  · exact he

private theorem first : isLyndonNumber 1 := by
  have hw : decimalWord 1 = [1] := by decide
  constructor
  · exact ⟨by decide, fun d hd => Or.inl (by simpa [hw] using hd)⟩
  · intro k hk hlen
    simp [hw] at hlen
    omega

open Classical in
private theorem sum_residue (m : ℕ) (hm : 1 ≤ m) :
    let W := (Finset.Icc 1 m).filter isLyndonNumber
    (partialSum m) % 10 = (1 + 2 * (W.erase 1).card) % 10 := by
  classical
  let W := (Finset.Icc 1 m).filter isLyndonNumber
  have h1 : 1 ∈ W := Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by decide,hm⟩,first⟩
  have hsum : (∑ i ∈ W.erase 1, i) % 10 = (2*(W.erase 1).card)%10 := by
    rw [Finset.sum_nat_mod]
    have he : (∑ i ∈ W.erase 1, i % 10) = ∑ _i ∈ W.erase 1, 2 := by
      refine Finset.sum_congr rfl fun i hi => ?_
      obtain ⟨hne,hi⟩ := Finset.mem_erase.mp hi
      obtain ⟨hI,hL⟩ := Finset.mem_filter.mp hi
      exact last_digit hL (by have := (Finset.mem_Icc.mp hI).1; omega)
    rw [he]
    simp [Nat.mul_comm]
  change (∑ i ∈ W, i) % 10 = _
  rw [← Finset.add_sum_erase W (fun i => i) h1]
  change (1+∑ i ∈ W.erase 1,i)%10=(1+2*(W.erase 1).card)%10
  omega

private theorem sum_large (m : ℕ) (hm : 1 < m) (h : isLyndonNumber m) :
    1 < partialSum m := by
  classical
  apply lt_of_lt_of_le hm
  apply Finset.single_le_sum (f:=fun i : ℕ => i) (fun _ _ => Nat.zero_le _)
  exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega,le_rfl⟩,h⟩

theorem impossible (m : ℕ) (hm : 1 < m) (h : isLyndonNumber m) :
    ¬ isLyndonNumber (partialSum m) := by
  classical
  intro hh
  have h₂ := last_digit hh (sum_large m hm h)
  have hr := sum_residue m hm.le
  dsimp only at hr
  omega

end AirLyndon

theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a135255.main) := by
  rintro ⟨_,m,hm,h,hbad⟩
  exact AirLyndon.impossible m hm h hbad
