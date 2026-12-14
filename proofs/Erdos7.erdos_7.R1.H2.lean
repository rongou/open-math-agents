import OMAReductions.R_Erdos7_erdos_7_R1
import Mathlib

/-!
Repair prescribed holes with one fresh odd prime and a separate divisor column
for each hole and nonzero digit that needs repair
-/

namespace DivisorRepair

-- Split at the first nonzero base digit, or stay in the zero branch
private lemma first_digit (q : ℕ) (hq : 3 ≤ q) (z : ℤ) (n : ℕ) :
    (q : ℤ) ^ n ∣ z ∨
      ∃ k < n, ∃ d : ℤ, 0 < d ∧ d < q ∧ (q : ℤ) ^ (k + 1) ∣ z - (q : ℤ) ^ k * d := by
  induction n with
  | zero => exact Or.inl (by simp)
  | succ n ih =>
    rcases ih with ⟨w, hw⟩ | ⟨k, hk, d, hd, hlt, hdiv⟩
    · by_cases h : (q : ℤ) ∣ w
      · rcases h with ⟨v, hv⟩
        exact Or.inl ⟨v, by rw [hw, hv, pow_succ, mul_assoc]⟩
      · have hq' : 0 < (q : ℤ) := by omega
        refine Or.inr ⟨n, Nat.lt_succ_self n, w % q, ?_, Int.emod_lt_of_pos _ hq', ?_⟩
        · have := Int.emod_nonneg w hq'.ne'
          rw [Int.dvd_iff_emod_eq_zero] at h
          omega
        · refine ⟨w / q, ?_⟩
          rw [hw, pow_succ, mul_assoc, ← mul_sub]
          congr 1
          have := Int.emod_add_mul_ediv w q
          omega
    · exact Or.inr ⟨k, Nat.lt_succ_of_lt hk, d, hd, hlt, hdiv⟩

private lemma combine {a b : ℕ} (cop : a.Coprime b) (x y : ℤ) :
    ∃ r : ℤ, ∀ z : ℤ, (a : ℤ) ∣ z - x → (b : ℤ) ∣ z - y →
      ((a * b : ℕ) : ℤ) ∣ z - r := by
  obtain ⟨s, t, h⟩ := cop.isCoprime
  let r := x * (t * b) + y * (s * a)
  have hx : (a : ℤ) ∣ r - x := ⟨s * (y - x), by
    calc
      r - x = r - x * (s * a + t * b) := by rw [h, mul_one]
      _ = _ := by dsimp [r]; ring⟩
  have hy : (b : ℤ) ∣ r - y := ⟨t * (x - y), by
    calc
      r - y = r - y * (s * a + t * b) := by rw [h, mul_one]
      _ = _ := by dsimp [r]; ring⟩
  refine ⟨r, fun z hxz hyz => ?_⟩
  rw [Nat.cast_mul]
  apply cop.isCoprime.mul_dvd
  · convert dvd_sub hxz hx using 1
    ring
  · convert dvd_sub hyz hy using 1
    ring

end DivisorRepair

theorem OMA.solution : OMA.R_Erdos7_erdos_7_R1.H2 := by
  intro M p h u hprime hp3 hM hcop budget
  classical
  let Columns := Fin (p - 2) × Fin h ⊕ Unit
  let Divisors := M.divisors.erase 1
  obtain ⟨pick⟩ : Nonempty (Columns ↪ ↥Divisors) :=
    Function.Embedding.nonempty_of_card_le (by
      simpa [Columns, Divisors] using Nat.succ_le_of_lt budget)
  let label : Option Columns → ℕ
    | none => 1
    | some c => (pick c).val
  have mem (c : Columns) := Finset.mem_erase.mp (pick c).property
  have label_dvd (c : Option Columns) : label c ∣ M := by
    cases c with
    | none => exact one_dvd _
    | some c => exact Nat.dvd_of_mem_divisors (mem c).2
  have label_inj : Function.Injective label := by
    intro a b hab
    cases a <;> cases b
    · rfl
    · exact ((mem _).1 hab.symm).elim
    · exact ((mem _).1 hab).elim
    · exact congrArg some (pick.injective (Subtype.ext hab))
  have label_pos (c : Option Columns) : 0 < label c :=
    Nat.pos_of_dvd_of_pos (label_dvd c) hM.pos
  have label_odd (c : Option Columns) : Odd (label c) := by
    refine Nat.not_even_iff_odd.mp (fun he => (Nat.not_even_iff_odd.mpr hM) ?_)
    exact even_iff_two_dvd.mpr (he.two_dvd.trans (label_dvd c))
  have label_cop (c : Option Columns) : p.Coprime (label c) := hcop.coprime_dvd_right (label_dvd c)
  let Slot := Fin h × Option Columns
  let scale (t : Slot) := p ^ (t.1.val + 1)
  let modulus (t : Slot) := scale t * label t.2
  have depth (t : Slot) : (modulus t).factorization p = t.1.val + 1 := by
    rw [show modulus t = p ^ (t.1.val + 1) * label t.2 from rfl,
      Nat.factorization_mul (pow_ne_zero _ hprime.ne_zero) (label_pos _).ne',
      Finsupp.add_apply, Nat.factorization_pow_self hprime,
      Nat.factorization_eq_zero_of_not_dvd (hprime.coprime_iff_not_dvd.mp (label_cop _)), add_zero]
  have mod_inj : Function.Injective modulus := by
    intro s t heq
    have same := congrArg (fun m : ℕ => m.factorization p) heq
    rw [depth, depth] at same
    have first : s.1 = t.1 := Fin.ext (Nat.succ.inj same)
    refine Prod.ext first (label_inj ?_)
    change scale s * label s.2 = scale t * label t.2 at heq
    have hs : scale s = scale t := congrArg (fun k : Fin h => p ^ (k.val + 1)) first
    rw [hs] at heq
    exact Nat.eq_of_mul_eq_mul_left (pow_pos hprime.pos _) heq
  let digit : Option Columns → ℤ
    | none => 1
    | some (.inl (j, _)) => (j.val : ℤ) + 2
    | some (.inr _) => 0
  let phase : Slot → ℤ
    | (_, none) => 0
    | (_, some (.inl (_, i))) => u i
    | (k, some (.inr _)) => u k
  let target (t : Slot) := (p : ℤ) ^ t.1.val * digit t.2
  have choose_phase (t : Slot) :=
    DivisorRepair.combine ((label_cop t.2).pow_left (t.1.val + 1)) (target t) (phase t)
  let residue (t : Slot) := Classical.choose (choose_phase t)
  let S := (Finset.univ : Finset Slot).image modulus
  let a (m : ℕ) := ((Function.partialInv modulus m).map residue).getD 0
  refine ⟨S, a, ?_, ?_⟩
  · intro m hm
    obtain ⟨t, _, rfl⟩ := Finset.mem_image.mp hm
    have hd : p ∣ modulus t := dvd_mul_of_dvd_left (dvd_pow_self _ (by omega)) _
    have hpos : 0 < modulus t := Nat.mul_pos (pow_pos hprime.pos _) (label_pos _)
    have ho := hprime.odd_of_ne_two (by omega)
    exact ⟨by have := Nat.le_of_dvd hpos hd; omega, ho.pow.mul (label_odd _), hd⟩
  · rintro z ⟨i, hi⟩
    have hit (t : Slot) (fresh : (p : ℤ) ^ (t.1.val + 1) ∣ z - target t)
        (old : (label t.2 : ℤ) ∣ z - phase t) : ∃ d ∈ S, (d : ℤ) ∣ z - a d := by
      refine ⟨modulus t, Finset.mem_image_of_mem modulus (Finset.mem_univ _), ?_⟩
      have fresh' : (scale t : ℤ) ∣ z - target t := by simpa [scale] using fresh
      simpa [a, modulus, scale, residue, Function.partialInv_left mod_inj t] using
        (Classical.choose_spec (choose_phase t) z fresh' old)
    have old_hit (c : Option Columns) : (label c : ℤ) ∣ z - u i :=
      dvd_trans (by exact_mod_cast label_dvd c) hi
    by_cases hz : (p : ℤ) ^ (i.val + 1) ∣ z
    · exact hit (i, some (.inr ())) (by simpa [target, digit] using hz) (old_hit (some (.inr ())))
    · obtain ⟨k, hk, d, hd, hdp, hdiv⟩ := (DivisorRepair.first_digit p hp3 z _).resolve_left hz
      let j : Fin h := ⟨k, hk.trans_le (Nat.succ_le_of_lt i.isLt)⟩
      by_cases hone : d = 1
      · exact hit (j, none) (by simpa [j, target, digit, hone] using hdiv) (one_dvd _)
      · let column : Fin (p - 2) := ⟨(d - 2).toNat, by omega⟩
        have hcolumn : (column.val : ℤ) + 2 = d := by dsimp [column]; omega
        exact hit (j, some (.inl (column, i))) (by simpa [j, target, digit, hcolumn] using hdiv)
          (old_hit (some (.inl (column, i))))
