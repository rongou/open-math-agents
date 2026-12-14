import OMAStatements.S_oeis_a091675

namespace OMA.R_oeis_a091675_R1

open OMA.S_oeis_a091675

/-- The orbits of distinct starting terms divisible by 3 never meet at a multiple of 15. -/
def H1 : Prop := ∀ a ∈ terms, ∀ b ∈ terms, a ≠ b → a % 3 = 0 → b % 3 = 0 →
  ∀ i j : ℕ, (R^[i] a) % 15 = 0 → R^[i] a ≠ R^[j] b

/-- For the other starting terms it suffices to exclude intersections at residue 10 modulo 15. -/
def H2 : Prop := ∀ a ∈ terms, ∀ b ∈ terms, a ≠ b → a % 3 ≠ 0 → b % 3 ≠ 0 →
  ∀ i j : ℕ, (R^[i] a) % 15 = 10 → R^[i] a ≠ R^[j] b

theorem reverse_add_mod (n : ℕ) : R n % 3 = (2*n) % 3 := by
  have digit_sum (l : List ℕ) : Nat.ofDigits 4 l % 3 = l.sum % 3 := by
    simpa [Nat.ofDigits_one] using Nat.ofDigits_mod 4 3 l
  have same : Nat.ofDigits 4 (Nat.digits 4 n).reverse % 3 = n % 3 := by
    rw [digit_sum, List.sum_reverse, ← digit_sum, Nat.ofDigits_digits]
  unfold R
  rw [Nat.add_mod, same, two_mul, Nat.add_mod n n]

theorem zero_class (n i : ℕ) : (R^[i] n) % 3 = 0 ↔ n % 3 = 0 := by
  induction i with
  | zero => rfl
  | succ i ih =>
    rw [Function.iterate_succ_apply', reverse_add_mod]
    omega



theorem reversed_mod (l : List ℕ) :
    Nat.ofDigits 4 l.reverse ≡ 4^(l.length+1)*Nat.ofDigits 4 l [MOD 5] := by
  have period (j : ℕ) : 4^(j+2) ≡ 4^j [MOD 5] := by
    rw [pow_add]
    simpa using Nat.ModEq.mul_left (4^j) (show 4^2 ≡ 1 [MOD 5] by decide)
  induction l with
  | nil => decide
  | cons d l ih =>
    rw [Nat.ofDigits_reverse_cons, List.length_cons]
    change _ ≡ 4^(l.length+1+1)*(d+4*Nat.ofDigits 4 l) [MOD 5]
    calc
      _ ≡ 4^(l.length+1)*Nat.ofDigits 4 l + 4^l.length*d [MOD 5] := ih.add_right _
      _ ≡ 4^(l.length+1+2)*Nat.ofDigits 4 l + 4^(l.length+2)*d [MOD 5] :=
        ((period (l.length+1)).symm.mul_right _).add ((period l.length).symm.mul_right _)
      _ = _ := by ring

theorem preserve_five (n : ℕ) (h : 5 ∣ n) :
    5 ∣ n + Nat.ofDigits 4 (Nat.digits 4 n).reverse := by
  have hr := reversed_mod (Nat.digits 4 n)
  rw [Nat.ofDigits_digits] at hr
  apply dvd_add h
  apply Nat.dvd_of_mod_eq_zero
  exact Eq.trans hr (Nat.mod_eq_zero_of_dvd (dvd_mul_of_dvd_right h _))


theorem after_four (a : ℕ) (ha : a ∈ terms) (i : ℕ) : 5 ∣ R^[i+4] a := by
  induction i with
  | zero =>
    have h : terms.all (fun n => decide (5 ∣ R^[4] n)) = true := by decide +kernel
    exact of_decide_eq_true (List.all_eq_true.mp h a ha)
  | succ i ih =>
    rw [show i+1+4=i+4+1 by omega, Function.iterate_succ_apply']
    exact preserve_five _ ih

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a091675.main := by
  intro h₁ h₂ a ha b hb hab i j he
  have shift (t : ℕ) : R^[i+t] a = R^[j+t] b := by
    rw [Nat.add_comm i t, Nat.add_comm j t, Function.iterate_add_apply, Function.iterate_add_apply, he]
  have f := after_four a ha i
  have za := zero_class a (i+4)
  have zb := zero_class b (j+4)
  have e := shift 4
  by_cases z : a%3=0
  · have ca := za.mpr z
    have cb := zb.mp (e ▸ ca)
    exact h₁ a ha b hb hab z cb _ _ (by omega) e
  · have nz : b%3 ≠ 0 := fun h => z (za.mp (e.symm ▸ zb.mpr h))
    by_cases r : (R^[i+4] a)%3=1
    · exact h₂ a ha b hb hab z nz _ _ (by omega) e
    · have r' : (R^[i+5] a)%3=1 := by
        rw [show i+5=i+4+1 by omega, Function.iterate_succ_apply', reverse_add_mod]
        omega
      have f' : 5 ∣ R^[i+5] a := by
        rw [show i+5=i+1+4 by omega]
        exact after_four a ha (i+1)
      exact h₂ a ha b hb hab z nz _ _ (by omega) (shift 5)

end OMA.R_oeis_a091675_R1
