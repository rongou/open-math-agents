import OMAStatements.S_oeis_a349945
import Mathlib

namespace OMA.R_oeis_a349945_R2

open OMA.S_oeis_a349945

def H1 : Prop := ∀ n : ℕ, Odd n → 2 ≤ a n

def H2 : Prop := ∀ n : ℕ, Even n → ¬ 16 ∣ n → n ≠ 8 → 2 ≤ a n

theorem cleared (n x y z w : ℕ) :
    P n x y z w ↔ 5 * x ^ 4 + 5 * y ^ 2 + z ^ 4 + w ^ 2 = 5 * n := by
  unfold P
  omega

private theorem fourthMod (x : ℕ) : Nat.ModEq 16 ((x % 4) ^ 4) (x ^ 4) := by
  change (x % 4) ^ 4 % 16 = x ^ 4 % 16
  have split : x = x % 4 + 4 * (x / 4) := by omega
  conv_rhs => rw [split]
  ring_nf
  omega

private theorem squareMod (y : ℕ) : Nat.ModEq 16 ((y % 8) ^ 2) (y ^ 2) := by
  change (y % 8) ^ 2 % 16 = y ^ 2 % 16
  have split : y = y % 8 + 8 * (y / 8) := by omega
  conv_rhs => rw [split]
  ring_nf
  omega

private theorem residueTable : ∀ (x : Fin 4) (y : Fin 8) (z : Fin 4) (w : Fin 8),
    (5 * x.val ^ 4 + 5 * y.val ^ 2 + z.val ^ 4 + w.val ^ 2) % 16 = 0 →
      x.val % 2 = 0 ∧ y.val % 4 = 0 ∧ z.val % 2 = 0 ∧ w.val % 4 = 0 := by decide

theorem forced (n x y z w : ℕ) (rep : P (16 * n) x y z w) :
    x % 2 = 0 ∧ y % 4 = 0 ∧ z % 2 = 0 ∧ w % 4 = 0 := by
  have eqn := (cleared _ _ _ _ _).mp rep
  have congr := ((((fourthMod x).mul_left 5).add ((squareMod y).mul_left 5)).add
    (fourthMod z)).add (squareMod w)
  change (5 * (x % 4) ^ 4 + 5 * (y % 8) ^ 2 + (z % 4) ^ 4 + (w % 8) ^ 2) % 16 =
    (5 * x ^ 4 + 5 * y ^ 2 + z ^ 4 + w ^ 2) % 16 at congr
  rw [eqn] at congr
  have zero : (5 * (16 * n)) % 16 = 0 := by omega
  rw [zero] at congr
  have result := residueTable ⟨x % 4, by omega⟩ ⟨y % 8, by omega⟩
    ⟨z % 4, by omega⟩ ⟨w % 8, by omega⟩ congr
  dsimp at result
  omega

theorem scaleRep (n x y z w : ℕ) :
    P (16 * n) (2 * x) (4 * y) (2 * z) (4 * w) ↔ P n x y z w := by
  rw [cleared, cleared]
  ring_nf
  omega

private abbrev Tuple := ℕ × ℕ × ℕ × ℕ

private def reps (n : ℕ) : Set Tuple := {t | P n t.1 t.2.1 t.2.2.1 t.2.2.2}

private def dilate (t : Tuple) : Tuple := (2 * t.1, 4 * t.2.1, 2 * t.2.2.1, 4 * t.2.2.2)

private theorem dilateInj : Function.Injective dilate := by
  rintro ⟨x, y, z, w⟩ ⟨u, v, s, t⟩ eqn
  simp only [dilate, Prod.mk.injEq] at eqn ⊢
  omega

theorem scaleCount (n : ℕ) : a (16 * n) = a n := by
  change (reps (16 * n)).ncard = (reps n).ncard
  have image : reps (16 * n) = dilate '' reps n := by
    apply Set.ext
    rintro ⟨x, y, z, w⟩
    constructor
    · intro rep
      change P (16 * n) x y z w at rep
      obtain ⟨hx, hy, hz, hw⟩ := forced _ _ _ _ _ rep
      have ex : 2 * (x / 2) = x := by omega
      have ey : 4 * (y / 4) = y := by omega
      have ez : 2 * (z / 2) = z := by omega
      have ew : 4 * (w / 4) = w := by omega
      refine ⟨(x / 2, y / 4, z / 2, w / 4), ?_, ?_⟩
      · apply (scaleRep _ _ _ _ _).mp
        rwa [ex, ey, ez, ew]
      · simp only [dilate, ex, ey, ez, ew]
    · rintro ⟨⟨u, v, s, t⟩, rep, eqn⟩
      rw [← eqn]
      exact (scaleRep _ _ _ _ _).mpr rep
  rw [image]
  exact Set.ncard_image_of_injective _ dilateInj

theorem countZero : a 0 = 1 := by
  have unique : reps 0 = {(0, 0, 0, 0)} := by
    apply Set.ext
    rintro ⟨x, y, z, w⟩
    change P 0 x y z w ↔ (x, y, z, w) = (0, 0, 0, 0)
    rw [cleared]
    simp [and_assoc]
  change (reps 0).ncard = 1
  rw [unique, Set.ncard_singleton]

private theorem eightTable : ∀ (x : Fin 2) (y : Fin 3) (z : Fin 3) (w : Fin 7),
    5 * x.val ^ 4 + 5 * y.val ^ 2 + z.val ^ 4 + w.val ^ 2 = 40 →
      x.val = 0 ∧ y.val = 2 ∧ z.val = 2 ∧ w.val = 2 := by decide

theorem countEight : a 8 = 1 := by
  have unique : reps 8 = {(0, 2, 2, 2)} := by
    apply Set.ext
    rintro ⟨x, y, z, w⟩
    change P 8 x y z w ↔ (x, y, z, w) = (0, 2, 2, 2)
    rw [cleared]
    simp only [Prod.mk.injEq]
    constructor
    · intro eqn
      have hx : x < 2 := by
        by_contra! h
        have bound := Nat.pow_le_pow_left h 4
        omega
      have hy : y < 3 := by
        by_contra! h
        have bound := Nat.pow_le_pow_left h 2
        omega
      have hz : z < 3 := by
        by_contra! h
        have bound := Nat.pow_le_pow_left h 4
        omega
      have hw : w < 7 := by
        by_contra! h
        have bound := Nat.pow_le_pow_left h 2
        omega
      exact eightTable ⟨x, hx⟩ ⟨y, hy⟩ ⟨z, hz⟩ ⟨w, hw⟩ eqn
    · rintro ⟨rfl, rfl, rfl, rfl⟩
      decide
  change (reps 8).ncard = 1
  rw [unique, Set.ncard_singleton]

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a349945.main := by
  intro oddCase evenCase n
  induction n using Nat.strong_induction_on with
  | h n smaller =>
    by_cases zero : n = 0
    · subst n
      exact ⟨by rw [countZero]; decide, fun _ => Or.inl rfl⟩
    by_cases multiple : 16 ∣ n
    · have factor : 16 * (n / 16) = n := by omega
      have count : a n = a (n / 16) := (congrArg a factor).symm.trans (scaleCount (n / 16))
      obtain ⟨positive, single⟩ := smaller (n / 16) (by omega)
      rw [count]
      refine ⟨positive, fun one => ?_⟩
      rcases single one with empty | ⟨k, exponent⟩
      · omega
      · right
        refine ⟨k + 1, ?_⟩
        calc
          n = 16 * (n / 16) := factor.symm
          _ = 16 * 2 ^ (4 * k + 3) := by rw [exponent]
          _ = 2 ^ (4 * (k + 1) + 3) := by
            rw [show 4 * (k + 1) + 3 = (4 * k + 3) + 4 by omega, pow_add]
            ring
    by_cases eight : n = 8
    · subst n
      exact ⟨by rw [countEight]; decide, fun _ => Or.inr ⟨0, by decide⟩⟩
    have two : 2 ≤ a n := (Nat.even_or_odd n).elim
      (fun even => evenCase n even multiple eight) (fun odd => oddCase n odd)
    exact ⟨by omega, fun one => by omega⟩

end OMA.R_oeis_a349945_R2
