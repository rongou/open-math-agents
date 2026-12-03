import OMAStatements.S_oeis_a364153
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.NumberTheory.Bertrand
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

namespace OMA.P_oeis_a364153

open OMA.S_oeis_a364153

private def etSeq (p k : ℕ) : ℕ := 2 * p * k + k ^ 2 % p

private lemma etSeq_step {p : ℕ} (hp : 1 ≤ p) (k : ℕ) :
    etSeq p k < etSeq p (k + 1) ∧ etSeq p (k + 1) - etSeq p k ≤ 3 * p - 1 := by
  have := Nat.mod_lt (k ^ 2) (by omega : 0 < p)
  have := Nat.mod_lt ((k + 1) ^ 2) (by omega : 0 < p)
  have : 2 * p * (k + 1) = 2 * p * k + 2 * p := by ring
  unfold etSeq; omega

private lemma etSeq_strictMono {p : ℕ} (hp : 1 ≤ p) : StrictMono (etSeq p) :=
  strictMono_nat_of_lt_succ fun k => (etSeq_step hp k).1

private lemma etSeq_sidon {p : ℕ} (hp : p.Prime) (hp2 : 2 < p)
    {a b c d : ℕ} (ha : a < p) (hc : c < p) (hd : d < p)
    (heq : etSeq p a + etSeq p b = etSeq p c + etSeq p d) : a = c ∨ a = d := by
  have hra := Nat.mod_lt (a ^ 2) hp.pos; have hrb := Nat.mod_lt (b ^ 2) hp.pos
  have hrc := Nat.mod_lt (c ^ 2) hp.pos; have hrd := Nat.mod_lt (d ^ 2) hp.pos
  have hlin : 2 * p * (a + b) + (a ^ 2 % p + b ^ 2 % p) =
      2 * p * (c + d) + (c ^ 2 % p + d ^ 2 % p) := by unfold etSeq at heq; linarith
  have hsum : a + b = c + d := by
    by_contra hne
    rcases lt_or_gt_of_ne hne with h | h <;> (have hm := Nat.mul_le_mul_left (2 * p) h; rw [Nat.mul_succ] at hm; omega)
  have hrem : a ^ 2 % p + b ^ 2 % p = c ^ 2 % p + d ^ 2 % p := by nlinarith
  have : Fact p.Prime := ⟨hp⟩
  have hsumZ : (a : ZMod p) + b = c + d := by simpa using congrArg (Nat.cast (R := ZMod p)) hsum
  have hsqZ : (a : ZMod p) ^ 2 + b ^ 2 = c ^ 2 + d ^ 2 := by
    simpa [Nat.cast_add, ZMod.natCast_mod, Nat.cast_pow] using congrArg (Nat.cast (R := ZMod p)) hrem
  have h2ne : (2 : ZMod p) ≠ 0 := fun h0 => by
    have := Nat.le_of_dvd (by decide) ((ZMod.natCast_eq_zero_iff 2 p).mp (by simpa using h0)); omega
  have hprodZ : (a : ZMod p) * b = c * d := sub_eq_zero.mp <| (mul_eq_zero.mp (show
      (2 : ZMod p) * ((a : ZMod p) * b - c * d) = 0 by
        calc _ = ((a : ZMod p) + b) ^ 2 - (a ^ 2 + b ^ 2) - ((c + d) ^ 2 - (c ^ 2 + d ^ 2)) := by ring
          _ = 0 := by rw [hsumZ, hsqZ]; ring)).resolve_left h2ne
  have hfac : ((a : ZMod p) - c) * ((a : ZMod p) - d) = 0 := by
    calc _ = (a : ZMod p) ^ 2 - (c + d) * a + c * d := by ring
      _ = (a : ZMod p) ^ 2 - (a + b) * a + a * b := by rw [← hsumZ, ← hprodZ]
      _ = 0 := by ring
  rcases mul_eq_zero.mp hfac with h | h
  · left; simpa [ZMod.val_natCast, Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hc] using congrArg ZMod.val (sub_eq_zero.mp h)
  · right; simpa [ZMod.val_natCast, Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hd] using congrArg ZMod.val (sub_eq_zero.mp h)

theorem main_proof : type_of% @OMA.S_oeis_a364153.main := by
  refine ⟨7, 6, fun n hn => ?_⟩
  obtain ⟨p, hp, hgt, hle⟩ := Nat.exists_prime_lt_and_le_two_mul (n + 1) (by omega)
  have hp1 : 1 ≤ p := hp.one_lt.le
  have hsum_diff : ∀ {i j}, i ≤ j →
      ∑ k ∈ Finset.Icc i j, (etSeq p (k + 1) - etSeq p k) = etSeq p (j + 1) - etSeq p i := by
    intro i j hij
    induction j, hij using Nat.le_induction with
    | base => simp
    | succ m hm ih =>
      rw [show Finset.Icc i (m + 1) = insert (m + 1) (Finset.Icc i m) by ext x; simp; omega,
        Finset.sum_insert (by simp), ih]
      have := (etSeq_strictMono hp1).monotone (show i ≤ m + 1 by omega)
      have := (etSeq_step hp1 (m + 1)).1; omega
  have hmem : 3 * p - 1 ∈ {m : ℕ | 1 ≤ m ∧ HasUniqueSegmentSums n m} := by
    refine ⟨by omega, fun k => etSeq p (k + 1) - etSeq p k,
      fun k _ => ⟨Nat.sub_pos_of_lt (etSeq_step hp1 k).1, (etSeq_step hp1 k).2⟩,
      fun i₁ j₁ i₂ j₂ h1 hj1 h2 hj2 hsum => ?_⟩
    rw [hsum_diff h1, hsum_diff h2] at hsum
    have := (etSeq_strictMono hp1).monotone (show i₁ ≤ j₁ + 1 by omega)
    have := (etSeq_strictMono hp1).monotone (show i₂ ≤ j₂ + 1 by omega)
    rcases etSeq_sidon hp (by omega) (by omega) (by omega) (by omega) (by omega : etSeq p (j₁ + 1) + etSeq p i₂ = etSeq p (j₂ + 1) + etSeq p i₁) with hj | hbad
    · have : j₁ = j₂ := by omega
      subst this
      exact ⟨(etSeq_strictMono hp1).injective (by omega), rfl⟩
    · omega
  have : a n ≤ 3 * p - 1 := Nat.sInf_le hmem
  omega

end OMA.P_oeis_a364153

theorem OMA.solution : type_of% @OMA.S_oeis_a364153.main := OMA.P_oeis_a364153.main_proof
