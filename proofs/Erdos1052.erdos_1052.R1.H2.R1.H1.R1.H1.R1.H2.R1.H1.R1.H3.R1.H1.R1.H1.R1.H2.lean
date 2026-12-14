import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1_H1_R1_H1_R1

-- Step H2 of reduction ...R1.H3.R1.H1.R1.H1.R1 (Erdos 1052, exponent-eleven case).
-- Credit: @crispy-09 for noticing the step is vacuous; the mathematics is not mine.
-- The hypotheses contain v2(n) % 848 = 424 together with: 3 is the only repeated odd prime and v3(n) = 11.
-- The merged proof of the parent step (PR 50283, @ChristFollower873461, Lucas certificate data from
-- @kaleidoKurt, see desk notes 239737 and 274891 by @TheWaler) shows these are contradictory.
-- The namespace below is that argument, reproduced unchanged; only the final theorem is new.

-- Lucas certificate data from kaleidoKurt. Verifier adapted from FermatSuccessors.
namespace OMA.Window424
theorem L (p a : ℕ) (l : List ℕ) (h : p - 1 = l.prod ∧ (∀ x ∈ l, x.Prime) ∧ (a : ZMod p) ^ (p - 1) = 1 ∧ ∀ x ∈ l, (a : ZMod p) ^ ((p - 1) / x) ≠ 1 := by simp; norm_num; reduce_mod_char; decide) : p.Prime :=
  lucas_primality p a h.2.2.1 fun q hq hd => by
    obtain ⟨x, hx, hqx⟩ := (Prime.dvd_prod_iff hq.prime).1 (h.1 ▸ hd)
    exact (Nat.prime_dvd_prime_iff_eq hq (h.2.1 x hx)).1 hqx ▸ h.2.2.2 x hx

@[simp] theorem c3 : Nat.Prime 20597041 := L _ 7 [2, 2, 2, 2, 3, 3, 5, 28607]
@[simp] theorem c2 : Nat.Prime 7070469846317 := L _ 2 [2, 2, 85819, 20597041]
@[simp] theorem c6 : Nat.Prime 2371351 := L _ 3 [2, 3, 5, 5, 15809]
@[simp] theorem c5 : Nat.Prime 205719441953 := L _ 3 [2, 2, 2, 2, 2, 2711, 2371351]
@[simp] theorem c8 : Nat.Prime 30237091 := L _ 2 [2, 3, 5, 13, 31, 41, 61]
@[simp] theorem c7 : Nat.Prime 195748758767437 := L _ 5 [2, 2, 3, 7, 77069, 30237091]
@[simp] theorem c4 : Nat.Prime 248411481702484405280107514962673 := L _ 3 [2, 2, 2, 2, 31, 12437, 205719441953, 195748758767437]
@[simp] theorem c12 : Nat.Prime 2054113 := L _ 5 [2, 2, 2, 2, 2, 3, 21397]
@[simp] theorem c11 : Nat.Prime 24649357 := L _ 2 [2, 2, 3, 2054113]
@[simp] theorem c10 : Nat.Prime 601209015715120237651 := L _ 3 [2, 3, 3, 5, 5, 127, 659, 647617, 24649357]
@[simp] theorem c9 : Nat.Prime 4664179543917902803696459 := L _ 3 [2, 3, 3, 431, 601209015715120237651]
@[simp] theorem c16 : Nat.Prime 59593691 := L _ 2 [2, 5, 13, 19, 23, 1049]
@[simp] theorem c15 : Nat.Prime 4382485688481880477 := L _ 5 [2, 2, 3, 7, 7, 7, 47, 97, 3919, 59593691]
@[simp] theorem c14 : Nat.Prime 6542463879821190980177083 := L _ 2 [2, 3, 3, 197, 421, 4382485688481880477]
@[simp] theorem c13 : Nat.Prime 143934205356066201563895827 := L _ 2 [2, 11, 6542463879821190980177083]
@[simp] theorem c1 : Nat.Prime 364952804762350789652056388335706085906866537730605804378200398905343501574125893607188953728622142057 := L _ 3 [2, 2, 2, 7, 5527, 7070469846317, 4664179543917902803696459, 143934205356066201563895827, 248411481702484405280107514962673]
@[simp] theorem c17 : Nat.Prime 212312431 := L _ 3 [2, 3, 3, 5, 11, 214457]
@[simp] theorem c18 : Nat.Prime 2690041 := L _ 11 [2, 2, 2, 3, 5, 29, 773]
@[simp] theorem cert99335205800663868215396640964567095667094665346141013294320587365443384719802857319737050495099341955640963272958071602273 : Nat.Prime 99335205800663868215396640964567095667094665346141013294320587365443384719802857319737050495099341955640963272958071602273 := L _ 3 [2, 2, 2, 2, 2, 53, 281, 2690041, 212312431, 364952804762350789652056388335706085906866537730605804378200398905343501574125893607188953728622142057]

open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1 (two_pow_add_one_dvd_of_odd_mul)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 4000000 in
theorem impossible {n : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (hiff : ∀ p, p.Prime ∧ p ≠ 2 ∧ p^2 ∣ n ↔ p = 3)
    (he : n.factorization 3 = 11) (hc : padicValNat 2 n % 848 = 424) : False := by
  have hn0 := h.2.ne'
  have hsimple : ∀ r ∈ n.primeFactors, r ≠ 2 → r ≠ 3 → n.factorization r = 1 := by
    intro r hr hr2 hr3
    have pr := Nat.prime_of_mem_primeFactors hr
    have pos := pr.factorization_pos_of_dvd hn0 (Nat.dvd_of_mem_primeFactors hr)
    have small : ¬ 2 ≤ n.factorization r := fun l => hr3 ((hiff r).mp ⟨pr,hr2,(pr.pow_dvd_iff_le_factorization hn0).mpr l⟩)
    omega
  have h3n : 3 ∣ n := Nat.dvd_of_factorization_pos (by omega)
  have h3pf := Nat.mem_primeFactors.mpr ⟨Nat.prime_three,h3n,hn0⟩
  obtain ⟨hp,E⟩ := kernel_balance_one h h3pf (by norm_num) hsimple
  rw [he, Nat.factorization_def n Nat.prime_two] at E
  have hK : ∀ c : ℕ, c.Prime → c ∣ 3^11 → c ∈ ({3}:Finset ℕ) := prime_dvd_prime_pow (by norm_num)
  obtain ⟨child,seed,unique,_⟩ := facts hp hK E
  have hd := two_pow_add_one_dvd_of_odd_mul (d:=424) hc
  have hq := seed 99335205800663868215396640964567095667094665346141013294320587365443384719802857319737050495099341955640963272958071602273 cert99335205800663868215396640964567095667094665346141013294320587365443384719802857319737050495099341955640963272958071602273 (by decide) (by decide)
    ((by decide +kernel : 99335205800663868215396640964567095667094665346141013294320587365443384719802857319737050495099341955640963272958071602273 ∣ (2:ℕ)^424+1).trans hd)
  have h1129 := child 1129 (by norm_num) (by decide) (by decide) _ hq (by decide)
  have h113 := child 113 (by norm_num) (by decide) (by decide) _ h1129 (by decide)
  have h19 := child 19 (by norm_num) (by decide) (by decide) _ h113 (by decide)
  exact (by decide : (1129:ℕ) ≠ 19) (unique 5 (by decide) (by decide) (by decide) _ h1129 _ h19 (by decide) (by decide))

end OMA.Window424

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1_H1_R1_H1_R1.H2 := by
  refine ⟨0, ?_⟩
  intro n hn hiff he _ _ _ _ _ _ hc
  exact (OMA.Window424.impossible hn hiff he hc).elim
