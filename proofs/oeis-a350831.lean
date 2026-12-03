import OMAStatements.S_oeis_a350831
import Mathlib.Data.Nat.Digits.Lemmas
import Mathlib.Algebra.Order.BigOperators.Group.List
import Mathlib.Data.Set.Finite.Basic
import Mathlib.Data.Fintype.Pigeonhole

namespace OMA.P_oeis_a350831

open OMA.S_oeis_a350831

private lemma exists_paired {d : ℕ} (hd1 : 1 ≤ d) (hd9 : d ≤ 9) :
    ∃ f : ℕ, 1 ≤ f ∧ f ≤ 9 ∧ paired d f := by
  have chk : ∀ i : Fin 9, ∃ j : Fin 9, paired (i.val + 1) (j.val + 1) := by unfold paired; decide +kernel
  obtain ⟨j, hj⟩ := chk ⟨d - 1, by omega⟩
  rw [show d - 1 + 1 = d by omega] at hj
  exact ⟨j.val + 1, by omega, by have := j.isLt; omega, hj⟩

private lemma getLastD_mul_pow_add {f e k : ℕ} (hf1 : 1 ≤ f) (hf9 : f ≤ 9)
    (he1 : 1 ≤ e) (he9 : e ≤ 9) (hk : 1 ≤ k) :
    (Nat.digits 10 (f * 10 ^ k + e)).getLastD 0 = f := by
  have h := Nat.digits_append_zeroes_append_digits (b := 10) (k := k - 1) (m := f) (n := e) (by decide) (by omega)
  rw [Nat.digits_of_lt 10 e (by omega) (by omega), Nat.digits_of_lt 10 f (by omega) (by omega)] at h
  simp only [List.length_singleton, show 1 + (k - 1) = k by omega] at h
  rw [show f * 10 ^ k + e = e + 10 ^ k * f by ring, ← h, List.getLastD_eq_getLast?, List.getLast?_append]
  rfl

private lemma cand_nonempty (used : List ℕ) (hmod : used.headD 1 % 10 ≠ 0) :
    {y : ℕ | y ∉ used ∧ 0 < y ∧ allowed (used.headD 1) y}.Nonempty := by
  obtain ⟨f, hf1, hf9, hpf⟩ := exists_paired (by omega : 1 ≤ used.headD 1 % 10) (by omega)
  let k := used.sum + 1
  refine ⟨f * 10 ^ k + 1, fun hmem => ?_, by omega, ?_, ?_⟩
  · have hle := List.le_sum_of_mem hmem
    have hpow : k < 10 ^ k := Nat.lt_pow_self (by decide : 1 < 10)
    have : 10 ^ k ≤ f * 10 ^ k := Nat.le_mul_of_pos_left _ (by omega)
    dsimp only [k] at hle hpow this; omega
  · dsimp only [k]; rw [pow_succ 10 used.sum, ← mul_assoc, Nat.mul_add_mod_self_right]; decide
  · rw [getLastD_mul_pow_add hf1 hf9 (by decide) (by decide) (by omega)]; exact hpf

private lemma history_mod (n : ℕ) : (history n).headD 1 % 10 ≠ 0 ∧ 0 < (history n).headD 1 := by
  induction n with
  | zero => simp [history]
  | succ n ih =>
    have hmem := Nat.sInf_mem (cand_nonempty (history n) ih.1)
    exact ⟨hmem.2.2.1, hmem.2.1⟩

private lemma mem_history_iff (n x : ℕ) : x ∈ history n ↔ ∃ i ≤ n, term i = x := by
  induction n with
  | zero =>
    simp only [history, List.mem_singleton]
    constructor
    · intro h; exact ⟨0, le_rfl, by simp [term, history, h]⟩
    · rintro ⟨i, hi, rfl⟩
      obtain rfl : i = 0 := by omega
      rfl
  | succ n ih =>
    simp only [history, List.mem_cons, ih]
    exact ⟨fun h => h.elim (fun h => ⟨n + 1, le_rfl, h.symm⟩) fun ⟨i, hi, h⟩ => ⟨i, by omega, h⟩,
      fun ⟨i, hi, h⟩ => (Nat.eq_or_lt_of_le hi).elim (fun e => Or.inl (by rw [← h, e]; rfl))
        (fun lt => Or.inr ⟨i, by omega, h⟩)⟩

private lemma mem_range_of_inf {d f m : ℕ} (hinf : {n : ℕ | term n % 10 = d}.Infinite)
    (hpf : paired d f) (hm : 0 < m) (hmod : m % 10 ≠ 0) (hf : (Nat.digits 10 m).getLastD 0 = f) :
    ∃ n : ℕ, term n = m := by
  have hinj : Function.Injective term := by
    intro i j hij; by_contra hne
    have hlt : ∀ a b, a < b → term a ≠ term b := fun a b hab h =>
      (Nat.sInf_mem (cand_nonempty (history (b - 1)) (history_mod (b - 1)).1)).1 (by
        change next (history (b - 1)) ∈ history (b - 1)
        rw [show next (history (b - 1)) = term b by rw [show b = (b - 1) + 1 by omega]; rfl,
          ← h, mem_history_iff]
        exact ⟨a, by omega, rfl⟩)
    rcases Nat.lt_or_gt_of_ne hne with h | h
    · exact hlt i j h hij
    · exact hlt j i h hij.symm
  by_contra hnot; push Not at hnot
  have hsub : (fun n => term (n + 1)) '' {n | term n % 10 = d} ⊆ (Finset.range (m + 1) : Set ℕ) := by
    rintro _ ⟨n, hn, rfl⟩
    simp only [Finset.coe_range, Set.mem_Iio]
    have hle : term (n + 1) ≤ m := Nat.sInf_le ⟨fun h => by
      obtain ⟨i, _, hi⟩ := (mem_history_iff n m).mp h; exact hnot i hi, hm, hmod, by
      show paired (term n % 10) _; rw [hn, hf]; exact hpf⟩
    omega
  exact (hinf.image (hinj.comp fun _ _ h => by omega).injOn) ((Finset.finite_toSet _).subset hsub)

theorem main_proof : type_of% @OMA.S_oeis_a350831.main := by
  intro m hm hmod
  have hne : Nat.digits 10 m ≠ [] := Nat.digits_ne_nil_iff_ne_zero.mpr hm.ne'
  have hfb : 1 ≤ (Nat.digits 10 m).getLastD 0 ∧ (Nat.digits 10 m).getLastD 0 ≤ 9 := by
    rw [List.getLastD_eq_getLast?, List.getLast?_eq_some_getLast hne, Option.getD_some]
    have := Nat.getLast_digit_ne_zero 10 hm.ne'
    have := Nat.digits_lt_base (by decide : 1 < 10) (List.getLast_mem hne)
    omega
  obtain ⟨e, he1, he9, hpe⟩ := exists_paired hfb.1 hfb.2
  obtain ⟨d0, hd0⟩ := Finite.exists_infinite_fiber (fun n => (⟨term n % 10, Nat.mod_lt _ (by decide)⟩ : Fin 10))
  have hd_inf : {n | term n % 10 = d0.val}.Infinite :=
    (Set.infinite_coe_iff.mp hd0).mono fun n (h : (⟨term n % 10, Nat.mod_lt _ (by decide)⟩ : Fin 10) = d0) => congrArg Fin.val h
  obtain ⟨n0, hn0⟩ := hd_inf.nonempty
  have hmod0 : term n0 % 10 ≠ 0 := (history_mod n0).1
  have hlt0 := d0.isLt
  have hn0' : term n0 % 10 = d0.val := hn0
  obtain ⟨f0, hf1, hf9, hpf0⟩ := exists_paired (by omega : 1 ≤ d0.val) (by omega : d0.val ≤ 9)
  have hex : ∀ k : ℕ, ∃ n, term n = f0 * 10 ^ (k + 1) + e := fun k => by
    have hm10 : (f0 * 10 ^ (k + 1) + e) % 10 = e := by
      rw [pow_succ, ← mul_assoc, Nat.mul_add_mod_self_right]; exact Nat.mod_eq_of_lt (by omega)
    exact mem_range_of_inf hd_inf hpf0 (by omega) (by omega) (getLastD_mul_pow_add hf1 hf9 he1 he9 (by omega))
  choose g hg using hex
  have hg_inj : Function.Injective g := fun k1 k2 h => by
    have h1 : f0 * 10 ^ (k1 + 1) + e = f0 * 10 ^ (k2 + 1) + e := by rw [← hg k1, ← hg k2, h]
    have h2 : 10 ^ (k1 + 1) = 10 ^ (k2 + 1) :=
      Nat.eq_of_mul_eq_mul_left (by omega : 0 < f0) (by omega : f0 * 10 ^ (k1 + 1) = f0 * 10 ^ (k2 + 1))
    have h3 := Nat.pow_right_injective (by decide : 2 ≤ 10) h2
    omega
  have he_inf : {n | term n % 10 = e}.Infinite :=
    (Set.infinite_range_of_injective hg_inj).mono (by
      rintro _ ⟨k, rfl⟩
      simp only [Set.mem_ofPred_eq, hg k, pow_succ, ← mul_assoc, Nat.mul_add_mod_self_right]
      exact Nat.mod_eq_of_lt (by omega))
  exact mem_range_of_inf he_inf hpe.symm hm hmod rfl

end OMA.P_oeis_a350831

theorem OMA.solution : type_of% @OMA.S_oeis_a350831.main := OMA.P_oeis_a350831.main_proof
