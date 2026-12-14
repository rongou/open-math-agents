import OMAStatements.S_mo_473419
import Mathlib.Tactic.NoncommRing

open OMA.S_mo_473419

private lemma koszulSign_eq (n : ℤ) : koszulSign n = 1 ∨ koszulSign n = -1 := by
  simp only [koszulSign]
  split_ifs <;> simp

private lemma koszulSign_add (a b : ℤ) :
    koszulSign (a + b) = koszulSign a * koszulSign b := by
  simp only [koszulSign]
  split_ifs <;> omega

private lemma koszulSign_mul (a b : ℤ) :
    koszulSign (a * b) = if a % 2 = 1 ∧ b % 2 = 1 then -1 else 1 := by
  have ha : a % 2 = 0 ∨ a % 2 = 1 := by omega
  have hb : b % 2 = 0 ∨ b % 2 = 1 := by omega
  unfold koszulSign
  rw [Int.mul_emod]
  rcases ha with ha | ha <;> rcases hb with hb | hb <;> simp [ha, hb]

private lemma map_koszulSign_mul {A : Type} [Ring A] (d : A →+ A) (n : ℤ) (x : A) :
    d ((koszulSign n : A) * x) = (koszulSign n : A) * d x := by
  rcases koszulSign_eq n with h | h <;> simp [h]

theorem OMA.solution : type_of% @OMA.S_mo_473419.main := by
  intro k A _ _ _ h2 P d hLeibniz
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro m n a b
    simp only [gradedComm, mul_comm n m]
    rcases koszulSign_eq (m * n) with h | h <;> simp [h] <;> first | noncomm_ring | abel
  · intro m n p a b c
    have hm : m % 2 = 0 ∨ m % 2 = 1 := by omega
    have hn : n % 2 = 0 ∨ n % 2 = 1 := by omega
    have hp : p % 2 = 0 ∨ p % 2 = 1 := by omega
    simp only [gradedComm, mul_add, koszulSign_add, koszulSign_mul]
    rcases hm with hm | hm <;> rcases hn with hn | hn <;> rcases hp with hp | hp <;>
      simp [hm, hn, hp] <;> first | noncomm_ring | abel
  · intro m n a b ha hb
    simp only [gradedComm, map_sub, map_koszulSign_mul, hLeibniz m a b ha, hLeibniz n b a hb]
    have hm : m % 2 = 0 ∨ m % 2 = 1 := by omega
    have hn : n % 2 = 0 ∨ n % 2 = 1 := by omega
    simp only [add_mul, mul_add, one_mul, mul_one, koszulSign_add, koszulSign_mul]
    have hkm : koszulSign m = if m % 2 = 0 then 1 else -1 := rfl
    have hkn : koszulSign n = if n % 2 = 0 then 1 else -1 := rfl
    rw [hkm, hkn]
    rcases hm with hm | hm <;> rcases hn with hn | hn <;>
      simp [hm, hn] <;> first | noncomm_ring | abel
  · intro ξ
    have hgc : gradedComm 1 1 ξ ξ = (2 : A) * (ξ * ξ) := by
      simp only [gradedComm, koszulSign]
      norm_num
      rw [two_mul]
    refine ⟨hgc, ?_⟩
    rw [hgc]
    have hhalf : (2 : k)⁻¹ • ((2 : A) * (ξ * ξ)) = ξ * ξ := by
      have h2eq : (2 : A) = (2 : k) • (1 : A) := by rw [two_smul, one_add_one_eq_two]
      rw [h2eq, smul_mul_assoc, one_mul, smul_smul, inv_mul_cancel₀ h2, one_smul]
    rw [hhalf]
