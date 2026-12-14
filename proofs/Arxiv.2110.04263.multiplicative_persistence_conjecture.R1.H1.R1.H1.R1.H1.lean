import OMAReductions.R_Arxiv_2110_04263_multiplicative_persistence_conjecture_R1_H1_R1_H1_R1

/-! Parity of the tens digit of products of powers of three and seven.
The exponent reduction uses the periodicity argument from
reductions/Arxiv.2110.04263.multiplicative_persistence_conjecture.R1.H1.R1.H1.R1.lean (Apache-2.0). -/

open Arxiv.«2110.04263»

private theorem seed_mod (b c : ℕ) : (3^b * 7^c) % 20 < 10 := by
  have periodic (a k : ℕ) (h : a ^ 4 ≡ 1 [MOD 20]) :
      a ^ k ≡ a ^ (k % 4) [MOD 20] := by
    conv_lhs => rw [← Nat.div_add_mod k 4, pow_add, pow_mul]
    simpa using (h.pow (k / 4)).mul (Nat.ModEq.refl (a ^ (k % 4)))
  have h := (periodic 3 b (by decide)).mul (periodic 7 c (by decide))
  have tab : ∀ i j : Fin 4, (3^i.val * 7^j.val) % 20 < 10 := by decide
  exact (show (3^b * 7^c) % 20 = _ from h).trans_lt
    (tab ⟨b%4, Nat.mod_lt _ (by decide)⟩ ⟨c%4, Nat.mod_lt _ (by decide)⟩)

private theorem even_prod (n : ℕ) (h : 2 ∣ n) : 2 ∣ digitProduct n := by
  cases n with
  | zero => decide
  | succ n =>
    rw [digitProduct, Nat.digits_def' (by decide) (Nat.succ_pos _), List.prod_cons]
    apply dvd_mul_of_dvd_left
    omega

private theorem prod_digits_of_pos {x : ℕ} (h : 0 < x) : digitProduct x = (Nat.digits 10 x).prod := by
  cases x with
  | zero => omega
  | succ x => rfl

theorem OMA.solution : OMA.R_Arxiv_2110_04263_multiplicative_persistence_conjecture_R1_H1_R1_H1_R1.H1 := by
  intro b c n r ds m hn hm hs ho
  apply False.elim
  apply ho
  apply even_prod
  have hres : n % 20 < 10 := seed_mod b c
  have hten : 2 ∣ (n / 10 % 10) := by omega
  have hpos : 0 < n := by omega
  rw [prod_digits_of_pos hpos, Nat.digits_def' (by decide) hpos,
    Nat.digits_def' (by decide) (show 0 < n / 10 by omega), List.prod_cons, List.prod_cons]
  exact dvd_mul_of_dvd_right (dvd_mul_of_dvd_left hten _) _

