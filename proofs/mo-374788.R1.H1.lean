import OMAReductions.R_mo_374788_R1

namespace MO374788H1

private def powModFast (a m : ℕ) : ℕ → ℕ → ℕ
  | 0, _ => 1 % m
  | k + 1, e =>
    if e == 0 then 1 % m
    else
      let r2 := (powModFast a m k (e / 2)) ^ 2 % m
      if e % 2 == 1 then (r2 * a) % m else r2

private theorem powModFast_zmod (a m k e : ℕ) (he : e < 2 ^ k) :
    (powModFast a m k e : ZMod m) = (a : ZMod m) ^ e := by
  induction k generalizing e with
  | zero =>
    have he0 : e = 0 := by omega
    subst he0
    unfold powModFast
    rw [ZMod.natCast_mod]
    simp
  | succ k ih =>
    unfold powModFast
    by_cases h0 : e = 0
    · subst h0
      simp only [beq_self_eq_true, ↓reduceIte, ZMod.natCast_mod, Nat.cast_one, pow_zero]
    · have h0b : (e == 0) = false := by simp [h0]
      simp only [h0b, Bool.false_eq_true, ↓reduceIte]
      have hdiv : e / 2 < 2 ^ k := by rw [Nat.pow_succ] at he; omega
      have hrec := ih (e / 2) hdiv
      set r := powModFast a m k (e / 2)
      have hr2 : (((r ^ 2 % m) : ℕ) : ZMod m) = (a : ZMod m) ^ (2 * (e / 2)) := by
        rw [ZMod.natCast_mod, Nat.cast_pow, hrec, ← pow_mul, mul_comm]
      by_cases hodd : e % 2 = 1
      · simp only [hodd, beq_self_eq_true, ↓reduceIte]
        rw [ZMod.natCast_mod, Nat.cast_mul, hr2]
        have heq : 2 * (e / 2) + 1 = e := by omega
        rw [← pow_succ, heq]
      · have hoddb : (e % 2 == 1) = false := by simp [hodd]
        simp only [hoddb, Bool.false_eq_true, ↓reduceIte]
        rw [hr2]
        have heq : 2 * (e / 2) = e := by omega
        rw [heq]

private def checkOdd (i : ℕ) : Bool :=
  let p := 2 * i + 3
  if p > 4000 then true
  else decide (powModFast 2 (p ^ 3) 12 (p - 1) % (p ^ 3) ≠ 1)

private def checkTree : ℕ → ℕ → Bool
  | 0, i => checkOdd i
  | d + 1, i => checkTree d i && checkTree d (i + 2 ^ d)

private theorem checkTree_merge (d i : ℕ)
    (h1 : checkTree d i = true) (h2 : checkTree d (i + 2 ^ d) = true) :
    checkTree (d + 1) i = true := by
  unfold checkTree
  rw [h1, h2]
  rfl

private theorem checkTree_sound (d i : ℕ) (h : checkTree d i = true) :
    ∀ t, i ≤ t → t < i + 2 ^ d → checkOdd t = true := by
  induction d generalizing i with
  | zero =>
    intro t h1 h2
    have : t = i := by omega
    subst this; exact h
  | succ d ih =>
    intro t h1 h2
    unfold checkTree at h
    rw [Bool.and_eq_true] at h
    by_cases hmid : t < i + 2 ^ d
    · exact ih i h.1 t h1 hmid
    · exact ih (i + 2 ^ d) h.2 t (by omega) (by rw [Nat.pow_succ] at h2; omega)

private theorem ok_0 : checkTree 9 0 = true := by decide
private theorem ok_1 : checkTree 9 512 = true := by decide
private theorem ok_2 : checkTree 9 1024 = true := by decide
private theorem ok_3 : checkTree 9 1536 = true := by decide

private theorem all_ok : checkTree 11 0 = true :=
  checkTree_merge 10 0 (checkTree_merge 9 0 ok_0 ok_1) (checkTree_merge 9 1024 ok_2 ok_3)

end MO374788H1

theorem OMA.solution : OMA.R_mo_374788_R1.H1 := by
  intro p hp hne2 hle hdvd
  have hodd : p % 2 = 1 := by
    rcases hp.eq_two_or_odd with rfl | h
    · exact absurd rfl hne2
    · exact h
  have hp3 : 3 ≤ p := by have := hp.two_le; omega
  set i := (p - 3) / 2
  have hpi : 2 * i + 3 = p := by omega
  have hilt : i < 2 ^ 11 := by omega
  have hck := MO374788H1.checkTree_sound 11 0 MO374788H1.all_ok i (Nat.zero_le _) (by simpa using hilt)
  unfold MO374788H1.checkOdd at hck
  rw [hpi] at hck
  have hnotgt : ¬ p > 4000 := by omega
  simp only [hnotgt, ↓reduceIte, decide_eq_true_eq] at hck
  have hm1 : 1 < p ^ 3 := by
    have h3 : 3 ^ 3 ≤ p ^ 3 := Nat.pow_le_pow_left hp3 3
    omega
  have : NeZero (p ^ 3) := ⟨by omega⟩
  have : Fact (1 < p ^ 3) := ⟨hm1⟩
  have hpow_ge : 1 ≤ (2 : ℕ) ^ (p - 1) := Nat.one_le_pow _ _ (by omega)
  have hmod : (2 : ℕ) ^ (p - 1) ≡ 1 [MOD p ^ 3] :=
    (Nat.modEq_iff_dvd' hpow_ge).mpr hdvd |>.symm
  have hz1 : ((2 : ZMod (p ^ 3)) ^ (p - 1)) = 1 := by
    have hcast : (((2 : ℕ) ^ (p - 1) : ℕ) : ZMod (p ^ 3)) = ((1 : ℕ) : ZMod (p ^ 3)) :=
      (ZMod.natCast_eq_natCast_iff _ _ _).mpr hmod
    simpa using hcast
  have hpm := MO374788H1.powModFast_zmod 2 (p ^ 3) 12 (p - 1) (by omega)
  simp only [Nat.cast_ofNat] at hpm
  rw [hz1] at hpm
  have hval := congrArg ZMod.val hpm
  rw [ZMod.val_natCast, ZMod.val_one] at hval
  exact hck hval
