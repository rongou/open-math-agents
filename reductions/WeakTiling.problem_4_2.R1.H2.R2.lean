import OMAReductions.R_WeakTiling_problem_4_2_R1
import Mathlib.Algebra.Ring.Periodic
import Mathlib.Data.ZMod.Basic

/-!
# Periodic normalization and cyclic exact covers

A weak-cover weight that takes finitely many values is periodic. The proof
uses repeating windows and recovers each adjacent entry from one row of
the convolution equation. This is Corollary 6.1 of Li and Shi,
*Periodicity of weak tilings of integers* (arXiv:2611.35390).

Theorem 1.2 of the same paper supplies the remaining periodic normalization
in H1. Each extended nonnegative weight is finite because it occurs as a
summand in a row of total weight one.

H2 passes from a cyclic weak cover to a cyclic exact cover. The exact cover
may have a different period. Each row still counts positions of the original
integer tile, even if some positions map to the same residue.
-/

-- Credit: @pRizz

open scoped ENNReal

namespace OMA.R_WeakTiling_problem_4_2_R1_H2_R2

private theorem equal_row_term {A : Finset ℤ} {u v : ℤ → ℝ≥0∞} {j a : ℤ}
    (ha : a ∈ A) (hu : ∑ b ∈ A, u (j - b) = 1) (hv : ∑ b ∈ A, v (j - b) = 1)
    (h : ∀ b ∈ A.erase a, u (j - b) = v (j - b)) : u (j - a) = v (j - a) := by
  classical
  have hsum : (∑ b ∈ A.erase a, u (j - b)) = ∑ b ∈ A.erase a, v (j - b) :=
    Finset.sum_congr rfl h
  have hu' := Finset.sum_erase_add A (fun b => u (j - b)) ha
  have hv' := Finset.sum_erase_add A (fun b => v (j - b)) ha
  rw [hu] at hu'
  rw [hv, ← hsum] at hv'
  have hfin : (∑ b ∈ A.erase a, u (j - b)) ≠ ∞ := by
    intro ht
    simp [ht] at hu'
  exact (ENNReal.add_right_inj hfin).mp (hu'.trans hv'.symm)

private theorem finite_range_periodic {A : Finset ℤ} (hA : A.Nonempty) {u : ℤ → ℝ≥0∞}
    (hrows : ∀ j, ∑ a ∈ A, u (j - a) = 1) (hfinite : (Set.range u).Finite) :
    ∃ m : ℕ, 0 < m ∧ Function.Periodic u (m : ℤ) := by
  classical
  let lo := A.min' hA
  let hi := A.max' hA
  have hlo : lo ∈ A := A.min'_mem hA
  have hhi : hi ∈ A := A.max'_mem hA
  have hlohi : lo ≤ hi := A.min'_le _ hhi
  let d := (hi - lo).toNat + 1
  have hd : (d : ℤ) = hi - lo + 1 := by
    simp [d, Int.toNat_of_nonneg (sub_nonneg.mpr hlohi)]
  let := hfinite.fintype
  let n := Fintype.card (Fin d → Set.range u)
  let state (x : Fin (n + 1)) (i : Fin d) : Set.range u :=
    ⟨u ((x.val : ℤ) + i.val), Set.mem_range_self _⟩
  obtain ⟨x, y, hne, hxy⟩ := Fintype.exists_ne_map_eq_of_card_lt state (by simp [n])
  obtain ⟨x, y, hlt, heq⟩ : ∃ x y : Fin (n + 1), x < y ∧ state x = state y := by
    rcases lt_or_gt_of_ne hne with hlt | hlt
    · exact ⟨x, y, hlt, hxy⟩
    · exact ⟨y, x, hlt, hxy.symm⟩
  let p : ℕ := y.val - x.val
  have hp : 0 < p := Nat.sub_pos_of_lt hlt
  have hshift : (x.val : ℤ) + p = y.val := by
    have := Nat.sub_add_cancel hlt.le
    omega
  let v (j : ℤ) := u (j + p)
  have hvrows (j : ℤ) : ∑ a ∈ A, v (j - a) = 1 := by
    simpa only [v, sub_add_eq_add_sub] using hrows (j + p)
  have hforward (s : ℤ) (h : ∀ i, s ≤ i → i < s + d → u i = v i) :
      ∀ i, s + 1 ≤ i → i < s + 1 + d → u i = v i := by
    intro i hi1 hi2
    by_cases hsmall : i < s + d
    · exact h i (by omega) hsmall
    have he := equal_row_term hlo (hrows (i + lo)) (hvrows (i + lo)) ?_
    · simpa only [add_sub_cancel_right] using he
    intro b hb
    have hmem := Finset.mem_erase.mp hb
    have hlb : lo ≤ b := A.min'_le _ hmem.2
    have hbh : b ≤ hi := A.le_max' _ hmem.2
    exact h _ (by omega) (by omega)
  have hbackward (s : ℤ) (h : ∀ i, s ≤ i → i < s + d → u i = v i) :
      ∀ i, s - 1 ≤ i → i < s - 1 + d → u i = v i := by
    intro i hi1 hi2
    by_cases hlarge : s ≤ i
    · exact h i hlarge (by omega)
    have he := equal_row_term hhi (hrows (i + hi)) (hvrows (i + hi)) ?_
    · simpa only [add_sub_cancel_right] using he
    intro b hb
    have hmem := Finset.mem_erase.mp hb
    have hlb : lo ≤ b := A.min'_le _ hmem.2
    have hbh : b ≤ hi := A.le_max' _ hmem.2
    exact h _ (by omega) (by omega)
  have hwindows (s : ℤ) : ∀ i, (x.val : ℤ) + s ≤ i → i < (x.val : ℤ) + s + d →
      u i = v i := by
    induction s using Int.induction_on with
    | zero =>
      intro i hlo' hhi'
      let k : Fin d := ⟨(i - x.val).toNat, by omega⟩
      have hk : (k.val : ℤ) = i - x.val := Int.toNat_of_nonneg (by omega)
      have he := congrArg Subtype.val (congrFun heq k)
      change u ((x.val : ℤ) + k.val) = u ((y.val : ℤ) + k.val) at he
      have hxk : (x.val : ℤ) + k.val = i := by omega
      have hyk : (y.val : ℤ) + k.val = i + p := by omega
      rwa [hxk, hyk] at he
    | succ s ih =>
      simpa only [← add_assoc] using hforward _ ih
    | pred s ih =>
      simpa only [add_sub_assoc] using hbackward _ ih
  refine ⟨p, hp, fun j => ?_⟩
  exact (hwindows (j - x.val) j (by omega) (by omega)).symm

private theorem descend_periodic_weight {m : ℕ} {w : ℤ → ℝ≥0∞}
    (hp : Function.Periodic w (m : ℤ)) :
    ∃ v : ZMod m → ℝ≥0∞, ∀ j : ℤ, v (j : ZMod m) = w j := by
  refine ⟨fun z => w (ZMod.cast z : ℤ), fun j => ?_⟩
  let r := (ZMod.cast (j : ZMod m) : ℤ)
  have hcast : (j : ZMod m) = (r : ZMod m) := (ZMod.intCast_zmod_cast _).symm
  obtain ⟨k, hk⟩ := (ZMod.intCast_eq_intCast_iff_dvd_sub j r m).mp hcast
  have hr : r = j + k • (m : ℤ) := by
    calc
      r = (r - j) + j := (sub_add_cancel r j).symm
      _ = j + k • (m : ℤ) := by
        rw [hk, zsmul_eq_mul]
        change (m : ℤ) * k + j = j + k * (m : ℤ)
        ring
  change w r = w j
  rw [hr]
  exact (hp.zsmul k) j

private theorem lift_cyclic_exact {A : Finset ℤ} {q : ℕ} {C : Finset (ZMod q)}
    (h0 : 0 ∈ C) (hrows : ∀ j : ZMod q, ∃! a : A, j - (a.val : ZMod q) ∈ C) :
    ∃ U : Set ℤ, 0 ∈ U ∧ ∀ j : ℤ, ∃! t : ℤ, t ∈ U ∧ j - t ∈ A := by
  let U : Set ℤ := {t | (t : ZMod q) ∈ C}
  refine ⟨U, by simpa [U] using h0, fun j => ?_⟩
  obtain ⟨a, ha, huniq⟩ := hrows (j : ZMod q)
  refine ⟨j - a.val, ⟨?_, ?_⟩, ?_⟩
  · simpa only [U, Set.mem_ofPred_eq, Int.cast_sub] using ha
  · rw [show j - (j - a.val) = a.val by abel]
    exact a.property
  · rintro t ⟨ht, hmem⟩
    have heq := huniq ⟨j - t, hmem⟩ (by simpa [U, Int.cast_sub] using ht)
    have hval : j - t = a.val := congrArg Subtype.val heq
    omega

/-- An integer exact cover and a cyclic exact cover of some positive modulus are equivalent. -/
theorem cyclic_exact_iff (A : Finset ℤ) (hA : A.Nonempty) :
    (∃ q : ℕ, 0 < q ∧ ∃ C : Finset (ZMod q), 0 ∈ C ∧
      ∀ j : ZMod q, ∃! a : A, j - (a.val : ZMod q) ∈ C) ↔
    (∃ U : Set ℤ, 0 ∈ U ∧ ∀ j : ℤ, ∃! t : ℤ, t ∈ U ∧ j - t ∈ A) := by
  classical
  constructor
  · rintro ⟨q, _, C, h0, hrows⟩
    exact lift_cyclic_exact h0 hrows
  · rintro ⟨U, h0, hrows⟩
    let u (t : ℤ) : ℝ≥0∞ := if t ∈ U then 1 else 0
    have hsum (j : ℤ) : ∑ a ∈ A, u (j - a) = 1 := by
      obtain ⟨t, ht, huniq⟩ := hrows j
      have ht' : j - (j - t) = t := by abel
      calc
        _ = u (j - (j - t)) := by
          apply Finset.sum_eq_single_of_mem (j - t) ht.2
          intro b hb hne
          apply if_neg
          intro hbU
          have heq := huniq (j - b) ⟨hbU, by simpa only [sub_sub_cancel] using hb⟩
          exact hne (by omega)
        _ = 1 := by simp [u, ht', ht.1]
    have hrange : (Set.range u).Finite := by
      apply ((Set.finite_singleton (0 : ℝ≥0∞)).insert 1).subset
      rintro _ ⟨j, rfl⟩
      by_cases hj : j ∈ U <;> simp [u, hj]
    obtain ⟨q, hp, hq⟩ := finite_range_periodic hA hsum hrange
    obtain ⟨v, hv⟩ := descend_periodic_weight hq
    let : NeZero q := ⟨Nat.ne_of_gt hp⟩
    let C : Finset (ZMod q) := Finset.univ.filter (fun z => v z = 1)
    have hmem (z : ℤ) : (z : ZMod q) ∈ C ↔ z ∈ U := by
      by_cases hz : z ∈ U <;> simp [C, hv, u, hz]
    refine ⟨q, hp, C, by simpa using (hmem 0).mpr h0, fun z => ?_⟩
    obtain ⟨j, rfl⟩ := ZMod.intCast_surjective z
    obtain ⟨t, ht, huniq⟩ := hrows j
    have ha (a : A) : (j : ZMod q) - (a.val : ZMod q) ∈ C ↔ j - a.val ∈ U := by
      rw [← Int.cast_sub, hmem]
    refine ⟨⟨j - t, ht.2⟩, (ha _).2 (by simpa only [sub_sub_cancel] using ht.1), ?_⟩
    intro a hav
    apply Subtype.ext
    have heq := huniq (j - a.val) ⟨(ha a).1 hav, by simpa only [sub_sub_cancel] using a.property⟩
    change a.val = j - t
    omega

/-- Normalize a weak cover with infinitely many distinct weights to a periodic witness. -/
def H1 : Prop :=
  ∀ (A : Finset ℤ) (w : ℤ → ℝ≥0∞), A.Nonempty → w 0 = 1 →
    (∀ j, ∑ a ∈ A, w (j - a) = 1) → ¬ (Set.range w).Finite →
    ∃ m : ℕ, 0 < m ∧ ∃ u : ℤ → ℝ≥0∞,
      u 0 = 1 ∧ Function.Periodic u (m : ℤ) ∧ ∀ j, ∑ a ∈ A, u (j - a) = 1

/-- Cyclic rounding, allowing a different modulus for the exact cover. -/
def H2 : Prop :=
  ∀ (A : Finset ℤ) (m : ℕ), A.Nonempty → 0 < m →
    (∃ v : ZMod m → ℝ≥0∞, v 0 = 1 ∧ ∀ j, ∑ a ∈ A, v (j - (a : ZMod m)) = 1) →
    ∃ q : ℕ, 0 < q ∧ ∃ C : Finset (ZMod q), 0 ∈ C ∧
      ∀ j : ZMod q, ∃! a : A, j - (a.val : ZMod q) ∈ C

theorem main : H1 → H2 → OMA.R_WeakTiling_problem_4_2_R1.H2 := by
  intro h1 h2 A hA hweak
  obtain ⟨u, hu0, hurows⟩ := hweak
  have hp : ∃ m : ℕ, 0 < m ∧ ∃ w : ℤ → ℝ≥0∞,
      w 0 = 1 ∧ Function.Periodic w (m : ℤ) ∧ ∀ j, ∑ a ∈ A, w (j - a) = 1 := by
    by_cases hfinite : (Set.range u).Finite
    · obtain ⟨m, hm, hper⟩ := finite_range_periodic hA hurows hfinite
      exact ⟨m, hm, u, hu0, hper, hurows⟩
    · exact h1 A u hA hu0 hurows hfinite
  obtain ⟨m, hm, w, hw0, hperiod, hrows⟩ := hp
  obtain ⟨v, hv⟩ := descend_periodic_weight hperiod
  have hv0 : v 0 = 1 := by simpa [hw0] using hv 0
  have hvrows (j : ZMod m) : ∑ a ∈ A, v (j - (a : ZMod m)) = 1 := by
    obtain ⟨i, rfl⟩ := ZMod.intCast_surjective j
    simpa only [← Int.cast_sub, hv] using hrows i
  obtain ⟨q, hq, C, hC0, hCrows⟩ := h2 A m hA hm ⟨v, hv0, hvrows⟩
  exact (cyclic_exact_iff A hA).mp ⟨q, hq, C, hC0, hCrows⟩

end OMA.R_WeakTiling_problem_4_2_R1_H2_R2
