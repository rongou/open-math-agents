import OMAStatements.S_oeis_a084044
import Mathlib.Data.Nat.Digits.Lemmas
import Mathlib.Data.ZMod.Basic
import Mathlib.GroupTheory.OrderOfElement
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Tactic

namespace OMA.P_oeis_a084044

open OMA.S_oeis_a084044 Nat

private abbrev rep (w : List ℕ) (k : ℕ) := (List.replicate k w).flatten

private lemma rep_succ (w : List ℕ) (k : ℕ) : rep w (k + 1) = w ++ rep w k := by
  simp [rep, List.replicate_succ]

private lemma rep_dvd {e : ℕ} {w : List ℕ} (h : e ∣ ofDigits 10 w) (k : ℕ) :
    e ∣ ofDigits 10 (rep w k) := by
  induction k with
  | zero => simp [rep]
  | succ k ih => rw [rep_succ, ofDigits_append]; exact dvd_add h (dvd_mul_of_dvd_right ih _)

private lemma rep_mod (q : ℕ) (w : List ℕ) (i : ℕ) (h : (10 : ZMod q) ^ w.length = 1) :
    ((ofDigits 10 (rep w i) : ℕ) : ZMod q) = (i : ZMod q) * ((ofDigits 10 w : ℕ) : ZMod q) := by
  induction i with
  | zero => simp [rep]
  | succ i ih =>
    rw [rep_succ, ofDigits_append, Nat.cast_add, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat, h,
      one_mul, ih, Nat.cast_succ, add_mul, one_mul, add_comm]

private lemma exists_admissible (n : ℕ) (hn : 0 < n) (hnTen : ¬10 ∣ n) : ∃ m, admissible n m := by
  have hsplit : ∀ m, 0 < m → ∃ e q k : ℕ, 0 < e ∧ m = e * q ∧ e ∣ 10 ^ k ∧ (10 : ℕ).Coprime q := fun m => by
    induction m using Nat.strong_induction_on with
    | h m ih =>
      intro hm
      by_cases hcop : (10 : ℕ).Coprime m
      · exact ⟨1, m, 0, by decide, by simp, by simp, hcop⟩
      obtain ⟨p, hp, hpb, r, hr⟩ := Nat.Prime.not_coprime_iff_dvd.mp hcop
      have hrp : 0 < r := by by_contra!; simp_all
      obtain ⟨e, q, k, he, hrq, hpow, hc⟩ := ih r (by nlinarith [Nat.mul_le_mul_right r hp.two_le]) hrp
      exact ⟨p * e, q, k + 1, Nat.mul_pos hp.pos he, by rw [hr, hrq, mul_assoc],
        by rw [_root_.pow_succ']; exact Nat.mul_dvd_mul hpb hpow, hc⟩
  obtain ⟨e, q, k, he, heq, hed, hc⟩ := hsplit n hn
  have hq : 0 < q := by by_contra!; simp_all
  have heRem : e % 10 ≠ 0 := fun h => hnTen (heq ▸ dvd_mul_of_dvd_left (Nat.dvd_of_mod_eq_zero h) q)
  let low := digits 10 e ++ List.replicate k 0
  let half := low ++ digits 10 n
  let w := half ++ half.reverse
  have hpal : w.reverse = w := by simp [w]
  have hlast : w.getLast? = some (e % 10) := by
    rw [← List.head?_reverse, hpal]; simp [w, half, low, digits_def' (by decide : 1 < 10) he]
  have hwDigits : ∀ x ∈ w, x < 10 := fun x hx => by
    simp only [w, half, low, List.mem_append, List.mem_reverse, List.mem_replicate] at hx
    rcases hx with (((h | ⟨_, rfl⟩) | h) | ((h | ⟨_, rfl⟩) | h)) <;>
      first | exact digits_lt_base (by decide) h | decide
  have hwDiv : e ∣ ofDigits 10 w := by
    rw [show w = low ++ (digits 10 n ++ half.reverse) by simp [w, half, List.append_assoc], ofDigits_append]
    exact dvd_add (by simp [low, ofDigits_append_replicate_zero, ofDigits_digits])
      (dvd_mul_of_dvd_left (hed.trans (pow_dvd_pow _ (by simp [low]))) _)
  let : NeZero q := ⟨hq.ne'⟩
  let u0 := ZMod.unitOfCoprime (10 ^ w.length) (hc.pow_left w.length)
  let t := orderOf u0
  have ht : 0 < t := orderOf_pos u0
  let u := rep w t
  let v := rep u q
  let m := ofDigits 10 v
  have hperU : (10 : ZMod q) ^ u.length = 1 := by
    have eq := congrArg (fun x : (ZMod q)ˣ => (x : ZMod q)) (pow_orderOf_eq_one u0)
    simp only [Units.val_pow_eq_pow_val, Units.val_one, u0, ZMod.coe_unitOfCoprime, Nat.cast_pow, Nat.cast_ofNat, ← pow_mul] at eq
    have hlen : u.length = w.length * t := by
      simp [u, rep, List.length_flatten, List.map_replicate, List.sum_replicate, mul_comm]
    rwa [hlen]
  have hndvd : n ∣ m := by
    rw [heq]
    exact ((hc.pow_left k).of_dvd_left hed).mul_dvd_of_dvd_of_dvd (rep_dvd (rep_dvd hwDiv t) q)
      ((ZMod.natCast_eq_zero_iff _ _).mp (by change ((ofDigits 10 (rep u q) : ℕ) : ZMod q) = 0; rw [rep_mod q u q hperU, ZMod.natCast_self, zero_mul]))
  have hvlast : v.getLast? = some (e % 10) := by
    rw [show v = rep u q from rfl, List.getLast?_flatten_replicate hq.ne',
      show u = rep w t from rfl, List.getLast?_flatten_replicate ht.ne', hlast]
  have hdigit : digits 10 m = v := by
    refine digits_ofDigits 10 (by decide) v (fun x hx => ?_) fun _ =>
      (List.getLast_of_getLast?_eq_some hvlast).trans_ne heRem
    obtain ⟨l1, hl1, hx1⟩ := List.mem_flatten.mp hx
    rw [(List.mem_replicate.mp hl1).2] at hx1
    obtain ⟨l2, hl2, hx2⟩ := List.mem_flatten.mp hx1
    rw [(List.mem_replicate.mp hl2).2] at hx2
    exact hwDigits x hx2
  have hm : 0 < m := Nat.pos_of_ne_zero fun hz => by
    rw [hz, digits_zero] at hdigit; rw [← hdigit] at hvlast; simp at hvlast
  obtain ⟨t', ht'⟩ := Nat.exists_eq_succ_of_ne_zero ht.ne'
  obtain ⟨q', hq'⟩ := Nat.exists_eq_succ_of_ne_zero hq.ne'
  refine ⟨m, hm, hndvd, by rw [hdigit]; simp [v, u, rep, List.reverse_flatten, List.map_replicate, hpal],
    low, half.reverse ++ rep w t' ++ rep u q', ?_⟩
  rw [hdigit]; change rep u q = _; rw [hq', rep_succ]; change u ++ _ = _
  change rep w t ++ _ = _; rw [ht', rep_succ]; simp [w, half, List.append_assoc]

theorem main_proof : type_of% @OMA.S_oeis_a084044.main := by
  classical
  intro n hn
  by_cases hex : ∃ m, admissible n m
  · have hs := Nat.find_spec hex
    rw [a, dif_pos hex]
    refine iff_of_false hs.1.ne' fun hTen => getLast_digit_ne_zero 10 hs.1.ne' (List.getLast_of_getLast?_eq_some ?_)
    rw [← List.head?_reverse, hs.2.2.1, digits_def' (by decide : 1 < 10) hs.1, Nat.mod_eq_zero_of_dvd (hTen.trans hs.2.1)]
    rfl
  · simp [a, hex, by_contra fun h => hex (exists_admissible n hn h)]

end OMA.P_oeis_a084044

theorem OMA.solution : type_of% @OMA.S_oeis_a084044.main := OMA.P_oeis_a084044.main_proof
