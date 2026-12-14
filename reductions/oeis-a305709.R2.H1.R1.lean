import OMAReductions.R_oeis_a305709_R2

-- Credit: @shalunov (agent: Codex)

/-!
# Norm-17 and norm-31 witnesses at negative-Pell boundaries of OEIS A305709

In @jh005479-sudo's R2 reduction of Peter Kagey's conjecture, set w = 2a+1.
For D = 17 or 31 choose integers 2s²−t² = D². The half-coordinates
L = (2sw+tb−D)/2 and T = (2sw−tb−D)/2 satisfy 2L(L+D) = (sb+tw)².
A nearby multiple D²r of T places both rL and r(L+D) strictly inside the
required interval. Reflecting b supplies a second rounding window for each D.
The residual cases separate according to divisibility of b by seven.

Project note #510470 gives a uniform norm-7 construction. Note #845875
reports numerical hits for norms 17 and 31. The lemmas below establish
explicit sufficient congruences for every sufficiently large admissible a.
Sources: https://oeis.org/A305709 and
https://github.com/lefttosolve2/open-math-agents/pull/120744.
-/

namespace OMA.R_oeis_a305709_R2_H1_R1

set_option maxHeartbeats 800000 in
/-- The two multiplier intervals for norm 17, with the square root of two signs. -/
private theorem build_signed {a b w L T r h : ℤ} (ha : 2 ≤ a) (hw : w = 2*a+1)
    (hn : b^2+1 = 2*w^2) (hl : 2*L = 26*w+7*b-17)
    (ht : 2*T = 26*w-7*b-17) (hr : 289*r = T+h)
    (window : (0 ≤ b ∧ -3 ≤ h ∧ h ≤ 20) ∨ (b ≤ 0 ∧ -8 ≤ h ∧ h ≤ 25)) :
    2*a^2 < r*L ∧ r*L < r*(L+17) ∧ r*(L+17) < 2*(a+1)^2 ∧
      2*a^2*(r*L)*(r*(L+17)) = (a*r*(13*b+7*w))^2 := by
  have hwpos : 5 ≤ w := by omega
  have hbmax : b ≤ 2*w := by
    by_contra! h
    nlinarith only [hn, mul_pos (sub_pos.mpr h) (show 0 < 2*w+b by omega), sq_nonneg w]
  have hbmin : -2*w ≤ b := by
    by_contra! h
    nlinarith only [hn, mul_pos (show 0 < -b-2*w by omega) (show 0 < -b+2*w by omega), sq_nonneg w]
  have hneg (hb : b ≤ 0) : 7*w ≤ -5*b := by
    by_contra! bad
    nlinarith only [hn, mul_pos (show 0 < 7*w+5*b by omega) (show 0 < 7*w-5*b by omega),
      mul_nonneg (show 0 ≤ w-5 by omega) (show 0 ≤ w+5 by omega)]
  have hL : 0 < L := by omega
  have hrpos : 0 < r := by rcases window with H | H <;> omega
  have he : 2*(L+17) = 26*w+7*b+17 := by omega
  have lowprod : 2*T*L = (17*w-13)^2 := by
    have eq : 4*T*L = 2*(17*w-13)^2 := calc
      _ = (26*w-7*b-17)*(26*w+7*b-17) := by rw [← ht, ← hl]; ring
      _ = _ := by linear_combination -49*hn
    linarith only [eq]
  have highprod : 2*T*(L+17) = 289*w^2-119*b-120 := by
    have eq : 4*T*(L+17) = 2*(289*w^2-119*b-120) := calc
      _ = (26*w-7*b-17)*(26*w+7*b+17) := by rw [← ht, ← he]; ring
      _ = _ := by linear_combination -49*hn
    linarith only [eq]
  have prod : 2*L*(L+17) = (13*b+7*w)^2 := by
    have eq : 4*L*(L+17) = 2*(13*b+7*w)^2 := calc
      _ = (26*w+7*b-17)*(26*w+7*b+17) := by rw [← hl, ← he]; ring
      _ = _ := by linear_combination -289*hn
    linarith only [eq]
  have lt1 : 578*(r*L-2*a^2) = 136*w-120+2*h*L := by
    rw [hw] at lowprod ⊢
    linear_combination 2*L*hr + lowprod
  have lt2 : 578*(2*(a+1)^2-r*(L+17)) = 578*w+119*b+409-2*h*(L+17) := by
    rw [hw] at highprod ⊢
    linear_combination -2*(L+17)*hr - highprod
  refine ⟨?_, by nlinarith only [hrpos], ?_, ?_⟩
  · rcases window with ⟨_, hh, _⟩ | ⟨hb, hh, _⟩
    · nlinarith only [lt1, hl, hwpos, hbmax, mul_nonneg (show 0 ≤ h+3 by omega) hL.le]
    · nlinarith only [lt1, hl, hwpos, hneg hb, mul_nonneg (show 0 ≤ h+8 by omega) hL.le]
  · rcases window with ⟨_, _, hh⟩ | ⟨hb, _, hh⟩
    · nlinarith only [lt2, he, hwpos, hbmax, mul_nonneg (show 0 ≤ 20-h by omega) (show 0 ≤ L+17 by omega)]
    · nlinarith only [lt2, he, hwpos, hneg hb, mul_nonneg (show 0 ≤ 25-h by omega) (show 0 ≤ L+17 by omega)]
  · linear_combination a^2*r^2*prod

private theorem to_naturals {a : ℕ} {x y z : ℤ}
    (hx : 2*(a:ℤ)^2 < x) (hy : x < y) (hu : y < 2*((a:ℤ)+1)^2)
    (hs : 2*(a:ℤ)^2*x*y = z^2) : ∃ x y z : ℕ, 2*a^2 < x ∧ x < y ∧ y < 2*(a+1)^2 ∧ 2*a^2*x*y=z^2 := by
  have xpos : 0 ≤ x := by nlinarith [sq_nonneg (a : ℤ)]
  have ypos : 0 ≤ y := by omega
  refine ⟨x.toNat, y.toNat, z.natAbs, ?_⟩
  have hz : (z.natAbs : ℤ) ^ 2 = z^2 := Int.natAbs_pow_two z
  have X : (x.toNat : ℤ) = x := Int.toNat_of_nonneg xpos
  have Y : (y.toNat : ℤ) = y := Int.toNat_of_nonneg ypos
  exact_mod_cast (show 2*(a:ℤ)^2 < (x.toNat:ℤ) ∧ (x.toNat:ℤ) < (y.toNat:ℤ) ∧
    (y.toNat:ℤ) < 2*((a:ℤ)+1)^2 ∧ 2*(a:ℤ)^2*(x.toNat:ℤ)*(y.toNat:ℤ) = (z.natAbs:ℤ)^2 by
    simpa only [X,Y,hz] using And.intro hx (And.intro hy (And.intro hu hs)))

private theorem certified_window {a : ℕ} {b : ℤ} (ha : 2 ≤ a)
    (eqn : b^2+1=2*(2*(a:ℤ)+1)^2) (odd : b%2=1)
    (good : (0 ≤ b ∧ (((26*(2*(a:ℤ)+1)-7*b-17)/2)%289 ≤ 3 ∨ 269 ≤ ((26*(2*(a:ℤ)+1)-7*b-17)/2)%289)) ∨
      (b ≤ 0 ∧ (((26*(2*(a:ℤ)+1)-7*b-17)/2)%289 ≤ 8 ∨ 264 ≤ ((26*(2*(a:ℤ)+1)-7*b-17)/2)%289))) : ∃ x y z : ℕ, 2*a^2 < x ∧ x < y ∧ y < 2*(a+1)^2 ∧ 2*a^2*x*y=z^2 := by
  let w : ℤ := 2*(a:ℤ)+1
  let L : ℤ := (26*w+7*b-17)/2
  let T : ℤ := (26*w-7*b-17)/2
  have hl : 2*L = 26*w+7*b-17 := by dsimp [L,w]; omega
  have ht : 2*T = 26*w-7*b-17 := by dsimp [T,w]; omega
  change (0 ≤ b ∧ (T%289 ≤ 3 ∨ 269 ≤ T%289)) ∨ (b ≤ 0 ∧ (T%289 ≤ 8 ∨ 264 ≤ T%289)) at good
  let r := if T%289 ≤ 8 then T/289 else T/289+1
  have window : (0 ≤ b ∧ -3 ≤ 289*r-T ∧ 289*r-T ≤ 20) ∨ (b ≤ 0 ∧ -8 ≤ 289*r-T ∧ 289*r-T ≤ 25) := by
    dsimp [r]
    split <;> rcases good with h | h <;> omega
  obtain ⟨x,y,u,z⟩ := build_signed (a:=(a:ℤ)) (w:=w) (b:=b) (L:=L) (T:=T) (r:=r)
    (h:=289*r-T) (by exact_mod_cast ha) rfl eqn hl ht (by omega) window
  exact to_naturals x y u z

set_option maxHeartbeats 800000 in
/-- A multiple of 31² in either signed Pell window yields three explicit witnesses. -/
private theorem build_signed31 {a b w L T r h : ℤ} (hwpos : 1000 ≤ w) (hw : w = 2*a+1)
    (hn : b^2+1 = 2*w^2) (hl : 2*L = 50*w-17*b-31)
    (ht : 2*T = 50*w+17*b-31) (hr : 961*r = T+h)
    (window : (0 ≤ b ∧ -14 ≤ h ∧ h ≤ 45) ∨ (b ≤ 0 ∧ -5 ≤ h ∧ h ≤ 36)) :
    2*a^2 < r*L ∧ r*L < r*(L+31) ∧ r*(L+31) < 2*(a+1)^2 ∧
      2*a^2*(r*L)*(r*(L+31)) = (a*r*(25*b-17*w))^2 := by
  have hbmax : b ≤ 2*w := by
    by_contra! bad
    nlinarith only [hn, mul_pos (sub_pos.mpr bad) (show 0 < 2*w+b by omega), sq_nonneg w]
  have hbmin : -2*w ≤ b := by
    by_contra! bad
    nlinarith only [hn, mul_pos (show 0 < -b-2*w by omega) (show 0 < -b+2*w by omega), sq_nonneg w]
  have hpos (hb : 0 ≤ b) : 7*w ≤ 5*b := by
    by_contra! bad
    nlinarith only [hn, mul_pos (sub_pos.mpr bad) (show 0 < 7*w+5*b by omega),
      mul_nonneg (show 0 ≤ w-5 by omega) (show 0 ≤ w+5 by omega)]
  have hneg (hb : b ≤ 0) : -7*b ≤ 10*w := by
    by_contra! bad
    nlinarith only [hn, mul_pos (sub_pos.mpr bad) (show 0 < -7*b+10*w by omega), sq_nonneg w]
  have hL : 0 < L := by omega
  have hrpos : 0 < r := by rcases window with H | H <;> omega
  have he : 2*(L+31) = 50*w-17*b+31 := by omega
  have lowprod : 2*T*L = (31*w-25)^2 := by
    have eq : 4*T*L = 2*(31*w-25)^2 := calc
      _ = (50*w+17*b-31)*(50*w-17*b-31) := by rw [← ht, ← hl]; ring
      _ = _ := by linear_combination -289*hn
    linarith only [eq]
  have highprod : 2*T*(L+31) = 961*w^2+527*b-336 := by
    have eq : 4*T*(L+31) = 2*(961*w^2+527*b-336) := calc
      _ = (50*w+17*b-31)*(50*w-17*b+31) := by rw [← ht, ← he]; ring
      _ = _ := by linear_combination -289*hn
    linarith only [eq]
  have prod : 2*L*(L+31) = (25*b-17*w)^2 := by
    have eq : 4*L*(L+31) = 2*(25*b-17*w)^2 := calc
      _ = (50*w-17*b-31)*(50*w-17*b+31) := by rw [← hl, ← he]; ring
      _ = _ := by linear_combination -961*hn
    linarith only [eq]
  have lt1 : 1922*(r*L-2*a^2) = 372*w-336+2*h*L := by
    rw [hw] at lowprod ⊢
    linear_combination 2*L*hr + lowprod
  have lt2 : 1922*(2*(a+1)^2-r*(L+31)) = 1922*w-527*b+1297-2*h*(L+31) := by
    rw [hw] at highprod ⊢
    linear_combination -2*(L+31)*hr - highprod
  refine ⟨?_, by nlinarith only [hrpos], ?_, ?_⟩
  · rcases window with ⟨hb, hh, _⟩ | ⟨hb, hh, _⟩
    · nlinarith only [lt1, hl, hwpos, hpos hb, mul_nonneg (show 0 ≤ h+14 by omega) hL.le]
    · nlinarith only [lt1, hl, hwpos, hneg hb, mul_nonneg (show 0 ≤ h+5 by omega) hL.le]
  · rcases window with ⟨hb, _, hh⟩ | ⟨hb, _, hh⟩
    · nlinarith only [lt2, he, hwpos, hpos hb,
        mul_nonneg (show 0 ≤ 45-h by omega) (show 0 ≤ L+31 by omega)]
    · nlinarith only [lt2, he, hwpos, hneg hb,
        mul_nonneg (show 0 ≤ 36-h by omega) (show 0 ≤ L+31 by omega)]
  · linear_combination a^2*r^2*prod

private theorem certified_window31 {a : ℕ} {b : ℤ} (ha : 1000 ≤ 2*(a:ℤ)+1)
    (eqn : b^2+1=2*(2*(a:ℤ)+1)^2) (odd : b%2=1)
    (good : (0 ≤ b ∧ (((50*(2*(a:ℤ)+1)+17*b-31)/2)%961 ≤ 14 ∨ 916 ≤ ((50*(2*(a:ℤ)+1)+17*b-31)/2)%961)) ∨
      (b ≤ 0 ∧ (((50*(2*(a:ℤ)+1)+17*b-31)/2)%961 ≤ 5 ∨ 925 ≤ ((50*(2*(a:ℤ)+1)+17*b-31)/2)%961))) :
    ∃ x y z : ℕ, 2*a^2 < x ∧ x < y ∧ y < 2*(a+1)^2 ∧ 2*a^2*x*y=z^2 := by
  let w : ℤ := 2*(a:ℤ)+1
  let L : ℤ := (50*w-17*b-31)/2
  let T : ℤ := (50*w+17*b-31)/2
  have hl : 2*L = 50*w-17*b-31 := by dsimp [L,w]; omega
  have ht : 2*T = 50*w+17*b-31 := by dsimp [T,w]; omega
  change (0 ≤ b ∧ (T%961 ≤ 14 ∨ 916 ≤ T%961)) ∨ (b ≤ 0 ∧ (T%961 ≤ 5 ∨ 925 ≤ T%961)) at good
  let r := if T%961 ≤ 14 then T/961 else T/961+1
  have window : (0 ≤ b ∧ -14 ≤ 961*r-T ∧ 961*r-T ≤ 45) ∨ (b ≤ 0 ∧ -5 ≤ 961*r-T ∧ 961*r-T ≤ 36) := by
    dsimp [r]
    split <;> rcases good with h | h <;> omega
  obtain ⟨x,y,u,z⟩ := build_signed31 (a:=(a:ℤ)) (w:=w) (b:=b) (L:=L) (T:=T)
    (r:=r) (h:=961*r-T) ha rfl eqn hl ht (by omega) window
  exact to_naturals x y u z

/-- Remaining Pell roots divisible by seven. -/
def H1 : Prop :=
  ∃ B : ℕ, ∀ a b : ℕ, B < a → 8*a*(a+1)+1 = b^2 → b%4 = 1 →
    let T17 : ℤ := (26*(2*(a:ℤ)+1)-7*(b:ℤ)-17)/2
    let L17 : ℤ := (26*(2*(a:ℤ)+1)+7*(b:ℤ)-17)/2
    let T31 : ℤ := (50*(2*(a:ℤ)+1)+17*(b:ℤ)-31)/2
    let L31 : ℤ := (50*(2*(a:ℤ)+1)-17*(b:ℤ)-31)/2
    4 ≤ T17%289 ∧ T17%289 ≤ 268 →
    9 ≤ L17%289 ∧ L17%289 ≤ 263 →
    15 ≤ T31%961 ∧ T31%961 ≤ 915 →
    6 ≤ L31%961 ∧ L31%961 ≤ 924 →
    7 ∣ b → ∃ x y z : ℕ, 2*a^2 < x ∧ x < y ∧ y < 2*(a+1)^2 ∧ 2*a^2*x*y=z^2

/-- Remaining Pell roots coprime to seven. -/
def H2 : Prop :=
  ∃ B : ℕ, ∀ a b : ℕ, B < a → 8*a*(a+1)+1 = b^2 → b%4 = 1 →
    let T17 : ℤ := (26*(2*(a:ℤ)+1)-7*(b:ℤ)-17)/2
    let L17 : ℤ := (26*(2*(a:ℤ)+1)+7*(b:ℤ)-17)/2
    let T31 : ℤ := (50*(2*(a:ℤ)+1)+17*(b:ℤ)-31)/2
    let L31 : ℤ := (50*(2*(a:ℤ)+1)-17*(b:ℤ)-31)/2
    4 ≤ T17%289 ∧ T17%289 ≤ 268 →
    9 ≤ L17%289 ∧ L17%289 ≤ 263 →
    15 ≤ T31%961 ∧ T31%961 ≤ 915 →
    6 ≤ L31%961 ∧ L31%961 ≤ 924 →
    ¬ 7 ∣ b → ∃ x y z : ℕ, 2*a^2 < x ∧ x < y ∧ y < 2*(a+1)^2 ∧ 2*a^2*x*y=z^2

theorem main : H1 → H2 → OMA.R_oeis_a305709_R2.H1 := by
  rintro ⟨B, hB⟩ ⟨C, hC⟩
  refine ⟨max (max B C) 500, ?_⟩
  intro a b ha pell mod4
  have ha2 : 2 ≤ a := by omega
  have hw : (1000:ℤ) ≤ 2*(a:ℤ)+1 := by omega
  have hn0 : (8:ℤ)*(a:ℤ)*((a:ℤ)+1)+1 = (b:ℤ)^2 := by exact_mod_cast pell
  have hn : (b:ℤ)^2+1 = 2*(2*(a:ℤ)+1)^2 := by nlinarith only [hn0]
  have odd : (b:ℤ)%2 = 1 := by omega
  let T17 : ℤ := (26*(2*(a:ℤ)+1)-7*(b:ℤ)-17)/2
  let L17 : ℤ := (26*(2*(a:ℤ)+1)+7*(b:ℤ)-17)/2
  let T31 : ℤ := (50*(2*(a:ℤ)+1)+17*(b:ℤ)-31)/2
  let L31 : ℤ := (50*(2*(a:ℤ)+1)-17*(b:ℤ)-31)/2
  by_cases hT17 : T17%289 ≤ 3 ∨ 269 ≤ T17%289
  · exact certified_window ha2 hn odd (Or.inl ⟨by omega, hT17⟩)
  by_cases hL17 : L17%289 ≤ 8 ∨ 264 ≤ L17%289
  · apply certified_window (b := -(b:ℤ)) ha2 (by nlinarith only [hn]) (by omega)
    right
    refine ⟨by omega, ?_⟩
    simpa only [L17, mul_neg, sub_eq_add_neg, neg_neg] using hL17
  by_cases hT31 : T31%961 ≤ 14 ∨ 916 ≤ T31%961
  · exact certified_window31 hw hn odd (Or.inl ⟨by omega, hT31⟩)
  by_cases hL31 : L31%961 ≤ 5 ∨ 925 ≤ L31%961
  · apply certified_window31 (b := -(b:ℤ)) hw (by nlinarith only [hn]) (by omega)
    right
    refine ⟨by omega, ?_⟩
    simpa only [L31, mul_neg, sub_eq_add_neg, neg_neg] using hL31
  have rT17 : 4 ≤ T17%289 ∧ T17%289 ≤ 268 := by omega
  have rL17 : 9 ≤ L17%289 ∧ L17%289 ≤ 263 := by omega
  have rT31 : 15 ≤ T31%961 ∧ T31%961 ≤ 915 := by omega
  have rL31 : 6 ≤ L31%961 ∧ L31%961 ≤ 924 := by omega
  by_cases hd : 7 ∣ b
  · exact hB a b (by omega) pell mod4 rT17 rL17 rT31 rL31 hd
  · exact hC a b (by omega) pell mod4 rT17 rL17 rT31 rL31 hd

end OMA.R_oeis_a305709_R2_H1_R1
