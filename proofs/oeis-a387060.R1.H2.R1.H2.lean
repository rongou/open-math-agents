import OMAReductions.R_oeis_a387060_R1_H2_R1

namespace A387060Quadratic

private theorem no_short_period {k m p : ℕ} (hk : 0 < k) (hm : 0 < m)
    (hp : p.Prime) (hb : 3^(m%k)+16^(m/k) < p) (hd : p ∣ 256*9^k-1) :
    ¬ p ∣ 9^m-1 := by
  intro bad
  let : Fact p.Prime := ⟨hp⟩
  have cast_one {a : ℕ} (ha : 0<a) (hh : p ∣ a-1) : (a : ZMod p) = 1 := by
    have h := (ZMod.natCast_eq_zero_iff _ _).mpr hh
    rw [Nat.cast_sub (by omega : 1 ≤ a), Nat.cast_one] at h
    exact sub_eq_zero.mp h
  have h1 := cast_one (by positivity) hd
  have h2 := cast_one (by positivity) bad
  push_cast at h1 h2
  have he : (9 : ZMod p)^(m%k) = 256^(m/k) := by
    calc (9 : ZMod p)^(m%k) = (256*9^k)^(m/k)*9^(m%k) := by simp [h1]
         _ = 256^(m/k)*(9^m) := by rw [mul_pow,mul_assoc,← pow_mul,← pow_add,Nat.div_add_mod]
         _ = _ := by rw [h2,mul_one]
  have hs : ((3 : ZMod p)^(m%k))^2 = ((16 : ZMod p)^(m/k))^2 := by
    calc ((3 : ZMod p)^(m%k))^2 = (3^2 : ZMod p)^(m%k) := pow_right_comm _ _ _
         _ = (16^2 : ZMod p)^(m/k) := by
           norm_num at he ⊢
           exact he
         _ = _ := pow_right_comm _ _ _
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp hs with hx | hx
  · have cast : (((3^(m%k) : ℕ) : ZMod p)) = (((16^(m/k) : ℕ) : ZMod p)) := by simpa using hx
    have hz := (ZMod.natCast_eq_natCast_iff _ _ _).mp cast
    change 3^(m%k) % p = 16^(m/k) % p at hz
    have h3 : 3^(m%k) < p := (Nat.le_add_right _ _).trans_lt hb
    have h16 : 16^(m/k) < p := (Nat.le_add_left _ _).trans_lt hb
    rw [Nat.mod_eq_of_lt h3, Nat.mod_eq_of_lt h16] at hz
    by_cases hq : m/k = 0
    · have hmk : m<k := (Nat.div_eq_zero_iff.mp hq).resolve_left (by omega)
      rw [hq, Nat.mod_eq_of_lt hmk, pow_zero] at hz
      exact (Nat.one_lt_pow hm.ne' (by decide : 1<3)).ne' hz
    · have ho : Odd (3^(m%k)) := (by decide : Odd 3).pow
      have hev : Even (16^(m/k)) := (by decide : Even 16).pow_of_ne_zero hq
      exact (Nat.not_even_iff_odd.mpr ho) (hz.symm ▸ hev)
  · have hz : (((3^(m%k)+16^(m/k) : ℕ) : ZMod p)) = 0 := by
      push_cast
      exact eq_neg_iff_add_eq_zero.mp hx
    exact Nat.not_dvd_of_pos_of_lt (by positivity) hb ((ZMod.natCast_eq_zero_iff _ _).mp hz)

private theorem period_obstruction {k m : ℕ} (hk : 0 < k) (hm : 0 < m)
    (hsize : 16^(m/k) ≤ 3^k) (hp : Nat.Prime (16*3^k+1)) (hn : Nat.Prime (16*3^k-1)) :
    Nat.Coprime (9^m-1) (256*9^(k%m)-1) := by
  have hrem : 3^(m%k) ≤ 3^k := Nat.pow_le_pow_right (by decide) (Nat.mod_lt m hk).le
  have hpos : 0 < 3^k := by positivity
  have hb : 3^(m%k)+16^(m/k) < 16*3^k-1 := by omega
  have fac : (16*3^k-1)*(16*3^k+1) = 256*9^k-1 := by
    have h : (16*3^k)^2-1 = (16*3^k+1)*(16*3^k-1) := by
      simpa using Nat.pow_two_sub_pow_two (16*3^k) 1
    rw [Nat.mul_comm, ← h, mul_pow, pow_right_comm (3:ℕ) k 2]
    rfl
  have cop (p : ℕ) (h : p.Prime) (hlt : 3^(m%k)+16^(m/k) < p)
      (hd : p ∣ 256*9^k-1) : Nat.Coprime (9^m-1) p :=
    (h.coprime_iff_not_dvd.mpr (no_short_period hk hm h hlt hd)).symm
  have H := (cop _ hn hb (fac ▸ dvd_mul_right _ _)).mul_right
    (cop _ hp (by omega) (fac ▸ dvd_mul_left _ _))
  rw [fac] at H
  have per : 9^m ≡ 1 [MOD 9^m-1] := ((Nat.modEq_iff_dvd' (Nat.one_le_pow m 9 (by decide))).2 dvd_rfl).symm
  have he : 9^k ≡ 9^(k%m) [MOD 9^m-1] := by
    calc 9^k = (9^m)^(k/m)*9^(k%m) := by
          rw [← pow_mul, ← pow_add, Nat.div_add_mod]
         _ ≡ 1^(k/m)*9^(k%m) [MOD 9^m-1] := (per.pow _).mul_right _
         _ = _ := by simp
  have hpos (j : ℕ) : 1 ≤ 256*9^j := Nat.succ_le_of_lt (by positivity)
  have he' := Nat.ModEq.sub_right (hpos _) (hpos _) (he.mul_left 256)
  change Nat.gcd _ _ = 1 at H ⊢
  rw [Nat.gcd_rec] at H ⊢
  exact (congrArg (fun z => Nat.gcd z (9^m-1)) he').symm.trans H

end A387060Quadratic

theorem OMA.solution : OMA.R_oeis_a387060_R1_H2_R1.H2 := fun _ _ hk hm hs hp hn =>
  A387060Quadratic.period_obstruction hk hm hs hp hn
