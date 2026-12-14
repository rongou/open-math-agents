import OMAReductions.R_oeis_a032448_R1_H2_R1_H2_R1
import Mathlib

/-
Every prime n with 600 < n <= 620 has a prime q with n dividing q + 1 and q <= n^2 - 1.
The leftover is every prime n > 620.
-/

namespace OMA.R_oeis_a032448_R1_H2_R1_H2_R1_H2_R1

private theorem exists_601 (hp : Nat.Prime 601) :
    ∃ q : ℕ, Nat.Prime q ∧ 601 ∣ (q + 1) ∧ q ≤ 601 ^ 2 - 1 :=
  ⟨1201, by norm_num, by norm_num, by norm_num⟩
private theorem exists_602 (hp : Nat.Prime 602) :
    ∃ q : ℕ, Nat.Prime q ∧ 602 ∣ (q + 1) ∧ q ≤ 602 ^ 2 - 1 :=
  absurd hp (by norm_num)
private theorem exists_603 (hp : Nat.Prime 603) :
    ∃ q : ℕ, Nat.Prime q ∧ 603 ∣ (q + 1) ∧ q ≤ 603 ^ 2 - 1 :=
  absurd hp (by norm_num)
private theorem exists_604 (hp : Nat.Prime 604) :
    ∃ q : ℕ, Nat.Prime q ∧ 604 ∣ (q + 1) ∧ q ≤ 604 ^ 2 - 1 :=
  absurd hp (by norm_num)
private theorem exists_605 (hp : Nat.Prime 605) :
    ∃ q : ℕ, Nat.Prime q ∧ 605 ∣ (q + 1) ∧ q ≤ 605 ^ 2 - 1 :=
  absurd hp (by norm_num)
private theorem exists_606 (hp : Nat.Prime 606) :
    ∃ q : ℕ, Nat.Prime q ∧ 606 ∣ (q + 1) ∧ q ≤ 606 ^ 2 - 1 :=
  absurd hp (by norm_num)
private theorem exists_607 (hp : Nat.Prime 607) :
    ∃ q : ℕ, Nat.Prime q ∧ 607 ∣ (q + 1) ∧ q ≤ 607 ^ 2 - 1 :=
  ⟨1213, by norm_num, by norm_num, by norm_num⟩
private theorem exists_608 (hp : Nat.Prime 608) :
    ∃ q : ℕ, Nat.Prime q ∧ 608 ∣ (q + 1) ∧ q ≤ 608 ^ 2 - 1 :=
  absurd hp (by norm_num)
private theorem exists_609 (hp : Nat.Prime 609) :
    ∃ q : ℕ, Nat.Prime q ∧ 609 ∣ (q + 1) ∧ q ≤ 609 ^ 2 - 1 :=
  absurd hp (by norm_num)
private theorem exists_610 (hp : Nat.Prime 610) :
    ∃ q : ℕ, Nat.Prime q ∧ 610 ∣ (q + 1) ∧ q ≤ 610 ^ 2 - 1 :=
  absurd hp (by norm_num)
private theorem exists_611 (hp : Nat.Prime 611) :
    ∃ q : ℕ, Nat.Prime q ∧ 611 ∣ (q + 1) ∧ q ≤ 611 ^ 2 - 1 :=
  absurd hp (by norm_num)
private theorem exists_612 (hp : Nat.Prime 612) :
    ∃ q : ℕ, Nat.Prime q ∧ 612 ∣ (q + 1) ∧ q ≤ 612 ^ 2 - 1 :=
  absurd hp (by norm_num)
private theorem exists_613 (hp : Nat.Prime 613) :
    ∃ q : ℕ, Nat.Prime q ∧ 613 ∣ (q + 1) ∧ q ≤ 613 ^ 2 - 1 :=
  ⟨3677, by norm_num, by norm_num, by norm_num⟩
private theorem exists_614 (hp : Nat.Prime 614) :
    ∃ q : ℕ, Nat.Prime q ∧ 614 ∣ (q + 1) ∧ q ≤ 614 ^ 2 - 1 :=
  absurd hp (by norm_num)
private theorem exists_615 (hp : Nat.Prime 615) :
    ∃ q : ℕ, Nat.Prime q ∧ 615 ∣ (q + 1) ∧ q ≤ 615 ^ 2 - 1 :=
  absurd hp (by norm_num)
private theorem exists_616 (hp : Nat.Prime 616) :
    ∃ q : ℕ, Nat.Prime q ∧ 616 ∣ (q + 1) ∧ q ≤ 616 ^ 2 - 1 :=
  absurd hp (by norm_num)
private theorem exists_617 (hp : Nat.Prime 617) :
    ∃ q : ℕ, Nat.Prime q ∧ 617 ∣ (q + 1) ∧ q ≤ 617 ^ 2 - 1 :=
  ⟨2467, by norm_num, by norm_num, by norm_num⟩
private theorem exists_618 (hp : Nat.Prime 618) :
    ∃ q : ℕ, Nat.Prime q ∧ 618 ∣ (q + 1) ∧ q ≤ 618 ^ 2 - 1 :=
  absurd hp (by norm_num)
private theorem exists_619 (hp : Nat.Prime 619) :
    ∃ q : ℕ, Nat.Prime q ∧ 619 ∣ (q + 1) ∧ q ≤ 619 ^ 2 - 1 :=
  ⟨1237, by norm_num, by norm_num, by norm_num⟩
private theorem exists_620 (hp : Nat.Prime 620) :
    ∃ q : ℕ, Nat.Prime q ∧ 620 ∣ (q + 1) ∧ q ≤ 620 ^ 2 - 1 :=
  absurd hp (by norm_num)

private theorem exists_of_range (n : ℕ) (hn : 600 < n) (hN : n ≤ 620) (hp : Nat.Prime n) :
    ∃ q : ℕ, Nat.Prime q ∧ n ∣ (q + 1) ∧ q ≤ n ^ 2 - 1 := by
  have h0 : 601 ≤ n := Nat.succ_le_of_lt hn
  interval_cases n
  · exact exists_601 hp
  · exact exists_602 hp
  · exact exists_603 hp
  · exact exists_604 hp
  · exact exists_605 hp
  · exact exists_606 hp
  · exact exists_607 hp
  · exact exists_608 hp
  · exact exists_609 hp
  · exact exists_610 hp
  · exact exists_611 hp
  · exact exists_612 hp
  · exact exists_613 hp
  · exact exists_614 hp
  · exact exists_615 hp
  · exact exists_616 hp
  · exact exists_617 hp
  · exact exists_618 hp
  · exact exists_619 hp
  · exact exists_620 hp

def H1 : Prop :=
  ∀ n : ℕ, 600 < n → n ≤ 620 → Nat.Prime n → ∃ q : ℕ, Nat.Prime q ∧ n ∣ (q + 1) ∧ q ≤ n ^ 2 - 1

def H2 : Prop :=
  ∀ n : ℕ, 620 < n → Nat.Prime n → ∃ q : ℕ, Nat.Prime q ∧ n ∣ (q + 1) ∧ q ≤ n ^ 2 - 1

theorem H1_holds : H1 := by
  intro n hn hN hp
  exact exists_of_range n hn hN hp

theorem main : H1 → H2 → OMA.R_oeis_a032448_R1_H2_R1_H2_R1.H2 := by
  intro h1 h2 n hgt hp
  by_cases hle : n ≤ 620
  · exact h1 n hgt hle hp
  · exact h2 n (Nat.lt_of_not_ge hle) hp

end OMA.R_oeis_a032448_R1_H2_R1_H2_R1_H2_R1
