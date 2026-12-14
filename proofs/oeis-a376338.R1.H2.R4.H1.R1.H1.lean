import OMAReductions.R_oeis_a376338_R1_H2_R4_H1_R1

namespace TotientBranch

private theorem order_dvd_totient {m : ℕ} [NeZero m] (z inv : ZMod m)
    (H : z * inv = 1) : orderOf z ∣ m.totient := by
  let unit := Units.mkOfMulEqOne z inv H
  have E : orderOf z = orderOf unit := orderOf_units (y := unit)
  rw [E, ← ZMod.card_units_eq_totient]
  exact orderOf_dvd_card

private theorem third_roots {h : ℕ} (hh : 0 < h) :
    3 ∣ (3 * h^2 + 3*h + 1).totient := by
  let m := 3 * h^2 + 3*h + 1
  let z := 3*h + 1
  have hm : 1 < m := by dsimp [m]; nlinarith
  have hz : z < m := by dsimp [m, z]; nlinarith
  haveI : NeZero m := ⟨by omega⟩
  have hn : (z : ZMod m) ≠ 1 := by
    intro E
    have H := congrArg ZMod.val E
    rw [ZMod.val_natCast_of_lt hz, ZMod.val_one_eq_one_mod, Nat.mod_eq_of_lt hm] at H
    dsimp [z] at H
    omega
  have hnumeq : z ^ 2 + z + 1 = 3*m := by dsimp [z,m]; ring
  have hring : (z : ZMod m)^2 + (z : ZMod m) + 1 = 0 := by
    have C := congrArg (fun n : ℕ => (n : ZMod m)) hnumeq
    simpa using C
  have hpow : (z : ZMod m)^3 = 1 := by
    linear_combination ((z : ZMod m) - 1) * hring
  have H := order_dvd_totient (z : ZMod m) ((z : ZMod m)^2) (by rwa [← pow_succ'])
  have E : orderOf (z : ZMod m) = 3 := orderOf_eq_prime hpow hn
  rwa [E] at H

theorem three_dvd_totient_three_odd {r : ℕ} (hr : 0 < r) :
    3 ∣ (3 ^ (2*r + 1) + 1).totient := by
  obtain ⟨h,hh⟩ : Odd (3^r) := Odd.pow (by decide : Odd (3 : ℕ))
  have hs : 1 < 3 ^ r := one_lt_pow₀ (by decide) (by omega)
  have he : 3 ^ (2*r+1) + 1 = 4 * (3*h^2+3*h+1) := by
    rw [pow_succ, Nat.mul_comm 2 r, pow_mul, hh]; ring
  rw [he]
  exact (third_roots (h := h) (by omega)).trans (Nat.totient_dvd_of_dvd (dvd_mul_left _ _))

theorem four_dvd_totient_square_add_one {x : ℕ} (hx : 1 < x) :
    4 ∣ (x^2 + 1).totient := by
  let m := x^2 + 1
  have hm : 2 < m := by dsimp [m]; nlinarith
  haveI : Fact (2 < m) := ⟨hm⟩
  haveI : NeZero m := ⟨by omega⟩
  have hsq : (x : ZMod m)^2 = -1 := by
    have H : ((x^2+1 : ℕ) : ZMod m) = 0 := ZMod.natCast_self m
    push_cast at H
    linear_combination H
  have hneg : (x : ZMod m)^2 ≠ 1 := by rw [hsq]; exact ZMod.neg_one_ne_one
  have hfour : (x : ZMod m)^4 = 1 := by
    calc
      _ = ((x : ZMod m)^2)^2 := by ring
      _ = 1 := by rw [hsq]; norm_num
  have ord : orderOf (x : ZMod m) = 4 :=
    orderOf_eq_prime_pow (p := 2) (n := 1) (by simpa using hneg) (by simpa using hfour)
  have D := order_dvd_totient (x : ZMod m) ((x : ZMod m)^3) (by rwa [← pow_succ'])
  rwa [ord] at D

theorem exclude_three_odd {r : ℕ} (hr : 0 < r)
    (E : (3 ^ (2*r+1)).totient = 2 * (3 ^ (2*r+1) + 1).totient + 2) : False := by
  rw [Nat.totient_prime_pow_succ (by decide : Nat.Prime 3)] at E
  obtain ⟨s,hs⟩ := three_dvd_totient_three_odd hr
  have H : 3 ∣ 3^(2*r) := dvd_pow_self 3 (by omega)
  omega

theorem exclude_three_mod_eight {p r : ℕ} (hp : p.Prime) (hp8 : p % 8 = 3)
    (E : (p ^ (2*r+2)).totient = 2 * (p ^ (2*r+2) + 1).totient + 2) : False := by
  have hx : 1 < p^(r+1) := one_lt_pow₀ hp.one_lt (by omega)
  have he : p ^ (2*r+2)+1 = (p^(r+1))^2+1 := by rw [←pow_mul]; congr 2 <;> omega
  have Hfour := four_dvd_totient_square_add_one hx
  rw [← he] at Hfour
  have Ep : p ^ (2*r+1) ≡ 3 [MOD 8] := by
    have H2 : p ^ 2 ≡ 1 [MOD 8] := by
      change p ^ 2 % 8 = 1
      rw [Nat.pow_mod, hp8]
    calc
      _ = (p ^ 2) ^ r * p := by ring
      _ ≡ 1 ^ r * 3 [MOD 8] := (H2.pow r).mul (show p ≡ 3 [MOD 8] by simpa [Nat.ModEq] using hp8)
      _ = _ := by simp
  have Et : p - 1 ≡ 2 [MOD 8] := by change (p-1)%8=2; omega
  have prod := Ep.mul Et
  change (p ^ (2*r+1) * (p-1)) % 8 = 6 at prod
  rw [show 2*r+2 = (2*r+1)+1 by omega, Nat.totient_prime_pow_succ hp] at E
  change p^(2*r+1)*(p-1) = 2*(p^(2*r+2)+1).totient+2 at E
  omega

private theorem term_eq {k : ℕ} (ht : OMA.S_oeis_a376338.IsTerm k) :
    k.totient = 2 * (k+1).totient + 2 := by
  have E := ht.2
  have F : (k.totient : ℚ) = 2 * ((k + 1).totient : ℚ) + 2 := by linarith
  exact_mod_cast F

end TotientBranch

theorem OMA.solution : OMA.R_oeis_a376338_R1_H2_R4_H1_R1.H1 := by
  constructor
  · intro a ha hodd ht
    obtain ⟨r, hr⟩ := hodd
    have hh : a = 2*r+1 := by omega
    rw [hh] at ht
    exact TotientBranch.exclude_three_odd (r := r) (by omega) (TotientBranch.term_eq ht)
  · intro p a hp hp8 ha heven ht
    obtain ⟨t, h⟩ := heven
    cases t with
    | zero => omega
    | succ r =>
      have hh : a = 2*r+2 := by omega
      rw [hh] at ht
      exact TotientBranch.exclude_three_mod_eight hp hp8 (TotientBranch.term_eq ht)
