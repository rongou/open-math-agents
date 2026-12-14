import OMAStatements.S_oeis_a074636
import Mathlib

/-!
OEIS A074636, https://oeis.org/A074636. Credit: @ddanila.

H1 is a local escape estimate for arbitrary signed initial states. At a
sign change x,y the next state z satisfies |y+z| ≥ 2|x+y|. Two flips
break even an initial tie. Thus a surviving trajectory soon has adjacent
states of the same sign. Unless the first already has square above 3k/2,
the second is so small that division forces a large third state.

H2 asks for one block with fewer than the square root of its length
many excursions. It imposes no sign or exact value at any particular time.
This remains open. The count below packs disjoint windows and works even
if the orbit has no bound on its magnitude. Conversely a zero is absorbing,
so a sufficiently late block has count zero.
-/

namespace OMA.R_oeis_a074636_R2
open OMA.S_oeis_a074636 Finset

def H1 : Prop :=
  ∀ k : ℕ, 576 ≤ k → ∀ x : ℕ → ℤ,
    (∀ i : ℕ, x (i+1) = x i - Int.fdiv ((k:ℤ)+i) (x i)) →
    (∀ i ≤ Nat.log 4 k + 6, x i ≠ 0) →
    ∃ i ≤ Nat.log 4 k + 7, 3 * ((k:ℤ)+i) < 2 * x i ^ 2

def H2 : Prop :=
  ∀ n : ℕ, 1 ≤ n → ∃ m : ℕ, 5 ≤ m ∧
    ((Ico (4^m) (2*4^m)).filter fun t : ℕ => 3 * (t:ℤ) < 2 * b n t ^ 2).card < 2^m

theorem width {m : ℕ} (hm : 5 ≤ m) : m+8 ≤ 2^m := by
  induction m, hm using Nat.le_induction with
  | base => decide
  | succ k _ ih => rw [pow_succ]; omega

theorem count (escape : H1) (n m : ℕ) (hm : 5 ≤ m)
    (alive : ∀ t : ℕ, 1 ≤ t → b n t ≠ 0) :
    2^m ≤ ((Ico (4^m) (2*4^m)).filter fun t : ℕ =>
      3 * (t:ℤ) < 2 * b n t ^ 2).card := by
  have large : 576 ≤ 4^m :=
    le_trans (by decide : 576 ≤ 4^5) (Nat.pow_le_pow_right (by decide) hm)
  have room : 2^m * (m+8) ≤ 4^m := by
    calc
      _ ≤ 2^m * 2^m := Nat.mul_le_mul_left _ (width hm)
      _ = _ := by rw [← mul_pow]; rfl
  have pick (j : Fin (2^m)) :
      ∃ t : ℕ, 4^m+j.val*(m+8) ≤ t ∧ t < 4^m+(j.val+1)*(m+8) ∧
        3*(t:ℤ) < 2*b n t ^ 2 := by
    let k := 4^m+j.val*(m+8)
    have hk : 576 ≤ k := by unfold k; omega
    have le := (Nat.mul_le_mul_right (m+8) j.isLt).trans room
    have lg : Nat.log 4 k < m+1 := by
      apply Nat.log_lt_of_lt_pow (by omega)
      rw [pow_succ]
      unfold k
      rw [Nat.succ_mul] at le
      omega
    have orbit (i : ℕ) : b n (k+(i+1)) = b n (k+i) - Int.fdiv ((k:ℤ)+i) (b n (k+i)) := by
      rw [← Nat.add_assoc, ← Nat.cast_add]
      obtain ⟨r, hr⟩ := Nat.exists_eq_succ_of_ne_zero (show k+i ≠ 0 by omega)
      rw [hr]
      simp [b]
    obtain ⟨i,hi,out⟩ := escape k hk (fun i => b n (k+i)) orbit
      (fun i _ => alive (k+i) (by omega))
    refine ⟨k+i, by unfold k; omega, ?_, by simpa using out⟩
    rw [Nat.succ_mul]
    unfold k
    omega
  choose t ht using pick
  have order (i j : Fin (2^m)) (h : i < j) : t i < t j := by
    have a := (ht i).2.1
    have c := (ht j).1
    have d := Nat.mul_le_mul_right (m+8) (show i.val+1 ≤ j.val from h)
    omega
  have inj : Function.Injective t := StrictMono.injective (fun i j h => order i j h)
  have sub : univ.image t ⊆ ((Ico (4^m) (2*4^m)).filter fun u : ℕ =>
      3*(u:ℤ) < 2*b n u ^ 2) := by
    intro u hu
    obtain ⟨i,_,rfl⟩ := mem_image.mp hu
    obtain ⟨a,c,d⟩ := ht i
    have bound := (Nat.mul_le_mul_right (m+8) (show i.val+1 ≤ 2^m from i.isLt)).trans room
    exact mem_filter.mpr ⟨mem_Ico.mpr ⟨by omega, by omega⟩, d⟩
  simpa only [card_image_of_injective _ inj, card_univ, Fintype.card_fin] using
    card_le_card sub

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a074636.main := by
  intro escape sparse n hn
  obtain ⟨m,hm,small⟩ := sparse n hn
  by_contra! h
  exact small.not_ge (count escape n m hm h)

end OMA.R_oeis_a074636_R2
