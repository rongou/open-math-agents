-- Credit: @longvvy
import OMAReductions.R_Green21_green_21_R2
import Mathlib.Order.Filter.Ultrafilter.Basic

/-! The bridge follows from the counterexample to its modular premise.
The counterexample proof is adapted from @bufoproover's merged proof of
Green21.green_21.variants.milicevic. -/

open Filter Finset
open scoped BigOperators

namespace OMA

lemma eventualColor {K : ℕ} (f : ℕ → Fin K) :
    ∃ q, ∀ᶠ n in (hyperfilter ℕ : Filter ℕ), f n = q := by
  exact Ultrafilter.eventually_exists_iff.mp (Eventually.of_forall fun n => ⟨f n, rfl⟩)

lemma tailColor (b : ℕ) : ∀ᶠ n in (hyperfilter ℕ : Filter ℕ), b < n :=
  Nat.hyperfilter_le_atTop (eventually_gt_atTop b)

-- Iterated ultrafilter limits supply a monochromatic pattern on four-tuples.
lemma pattern {K : ℕ} (f : ℕ → ℕ → ℕ → ℕ → Fin K) :
    ∃ a b m c e q, b < c ∧ f a b m c = q ∧ f b m c e = q ∧ f a b c e = q := by
  classical
  choose g hg using fun a b c => eventualColor (f a b c)
  choose j hj using fun a b => eventualColor (g a b)
  choose k hk using fun a => eventualColor (j a)
  obtain ⟨q, hq⟩ := eventualColor k
  obtain ⟨a, ha⟩ := hq.exists
  obtain ⟨b, hab, hb⟩ := ((hk a).and hq).exists
  obtain ⟨m, habm, hbm⟩ := ((hj a b).and (hk b)).exists
  obtain ⟨c, hbc, h₁, hbmc, habc⟩ :=
    ((tailColor b).and ((hg a b m).and ((hj b m).and (hj a b)))).exists
  obtain ⟨e, h₂, h₃⟩ := ((hg b m c).and (hg a b c)).exists
  exact ⟨a, b, m, c, e, q, hbc, h₁.trans (habm.trans (hab.trans ha)),
    h₂.trans (hbmc.trans (hbm.trans hb)), h₃.trans (habc.trans (hab.trans ha))⟩

abbrev R (d : ℕ) := ZMod (2 ^ (d + d))
def coeff (d : ℕ) : Fin 3 → R d := ![1, 1, -1 - 2 ^ d]
def point (d a b c e : ℕ) : R d := (b : R d) - c + (2 : R d) ^ d * ((a : R d) - e)

lemma reduce_zero {n m : ℕ} [NeZero n] (h : m ∣ n) (z : ZMod n) :
    ZMod.castHom h (ZMod m) z = 0 ↔ m ∣ z.val := by
  rw [ZMod.castHom_apply, ZMod.cast_eq_val, ZMod.natCast_eq_zero_iff]

lemma subset_enum (I : Finset (Fin 3)) :
    I = ∅ ∨ I = {0} ∨ I = {1} ∨ I = {2} ∨ I = {0, 1} ∨ I = {0, 2} ∨
      I = {1, 2} ∨ I = {0, 1, 2} := by
  revert I
  decide

lemma depth_bound (d : ℕ) (hd : 2 ≤ d) : Green21.maxDepth (r := d+d) (coeff d) ≤ d := by
  let hdiv : 2 ^ (d+1) ∣ 2 ^ (d+d) := pow_dvd_pow 2 (by omega)
  let S := ZMod (2 ^ (d+1))
  let ρ := ZMod.castHom hdiv S
  have hpow : 2 ^ (d+1) = (2 : ℕ)^d * 2 := by rw [pow_succ]
  have hbig : 4 ≤ (2 : ℕ)^d := Nat.pow_le_pow_right (show 0 < (2 : ℕ) by decide) hd
  have hn (n : ℕ) (h0 : 0 < n) (hlt : n < 2 ^ (d+1)) : (n : S) ≠ 0 := fun e =>
    (Nat.not_dvd_of_pos_of_lt h0 hlt) ((ZMod.natCast_eq_zero_iff _ _).mp e)
  have h1 : (1 : S) ≠ 0 := by simpa using hn 1 (by decide) (by omega)
  have h2 : (2 : S) ≠ 0 := by simpa using hn 2 (by decide) (by omega)
  have ht : (2 : S)^d ≠ 0 := by
    exact_mod_cast hn (2^d) (by omega) (by omega)
  have hplus : (1 : S) + 2^d ≠ 0 := by
    exact_mod_cast hn (1 + 2^d) (by omega) (by omega)
  have hminus : (1 : S) - 2^d ≠ 0 := by
    apply sub_ne_zero.mpr
    intro h
    have hv : ((1 : ℕ) : S).val = ((2^d : ℕ) : S).val := by
      exact congrArg ZMod.val (by exact_mod_cast h : ((1 : ℕ) : S) = ((2^d : ℕ) : S))
    rw [ZMod.val_natCast_of_lt (by omega : 1 < 2^(d+1)),
      ZMod.val_natCast_of_lt (by omega : 2^d < 2^(d+1))] at hv
    omega
  have hρ (i : Fin 3) : ρ (coeff d i) = (![1, 1, -1 - 2^d] : Fin 3 → S) i := by
    fin_cases i <;> simp [-ZMod.castHom_apply, map_ofNat, coeff]
  have hs : (1 : S) + (-1 - 2^d) = -(2^d) := by ring
  have hw : (-1 : S) - 2^d = -(1 + 2^d) := by ring
  have hss : (1 : S) + -(2^d) = 1 - 2^d := by ring
  have h11 : (1 : S) + 1 = 2 := by ring
  unfold Green21.maxDepth
  apply csSup_le'
  rintro j ⟨hj, I, hI, h⟩
  by_contra! hlt
  have hz := (reduce_zero hdiv (∑ i ∈ I, coeff d i)).2
    ((pow_dvd_pow 2 (show d+1 ≤ j by omega)).trans h)
  change ρ (∑ i ∈ I, coeff d i) = 0 at hz
  rw [map_sum] at hz
  simp_rw [hρ] at hz
  rcases subset_enum I with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp [Finset.sum_insert] at hI hz
  · exact h1 hz
  · exact h1 hz
  · exact hplus (by simpa only [hw, neg_eq_zero] using hz)
  · exact h2 (h11.symm.trans hz)
  · exact ht (by simpa only [hs, neg_eq_zero] using hz)
  · exact ht (by simpa only [hs, neg_eq_zero] using hz)
  · exact hminus (by simpa only [hs, hss] using hz)

-- The three points solve the equation because the square of 2^d vanishes.
lemma point_eq (d a b m c e : ℕ) :
    point d a b m c + point d b m c e + (-1 - 2^d) * point d a b c e = 0 := by
  have hsq : (2 : R d)^d * (2 : R d)^d = 0 := by
    rw [← pow_add]
    exact_mod_cast (ZMod.natCast_self (2 ^ (d+d)))
  unfold point
  calc
    _ = -((2 : R d)^d * 2^d) * ((a : R d) - e) := by ring
    _ = 0 := by rw [hsq]; simp

lemma point_bad {d a b c e : ℕ} (hbc : b < c) (hc : c < 2^d) :
    ¬ (2^d ∣ (point d a b c e).val) := by
  let hdiv : 2^d ∣ 2^(d+d) := pow_dvd_pow 2 (by omega)
  let ρ := ZMod.castHom hdiv (ZMod (2^d))
  intro h
  have hz : ρ (point d a b c e) = 0 := (reduce_zero hdiv _).2 h
  have hz' : (b : ZMod (2^d)) = c := by
    apply sub_eq_zero.mp
    have hp : (2 : ZMod (2^d))^d = 0 := by
      exact_mod_cast ZMod.natCast_self (2^d)
    simpa only [point, map_add, map_sub, map_mul, map_pow, map_ofNat, map_natCast,
      hp, zero_mul, add_zero] using hz
  have hv := congrArg ZMod.val hz'
  rw [ZMod.val_natCast_of_lt (hbc.trans hc), ZMod.val_natCast_of_lt hc] at hv
  omega

lemma below_pow (n : ℕ) : n < 2^n := by
  induction n with
  | zero => decide
  | succ n ih => rw [pow_succ]; omega

end OMA

private theorem modularPremiseFalse : ¬ OMA.R_Green21_green_21_R2.H1 := by
  classical
  intro h
  obtain ⟨K, hK⟩ := h 3
  choose col hcol using fun n : ℕ =>
    hK ((n+2)+(n+2)) (by omega) (OMA.coeff (n+2))
  choose f hf using fun a b c e => OMA.eventualColor (fun n => col n (OMA.point (n+2) a b c e))
  obtain ⟨a, b, m, c, e, q, hbc, h₁, h₂, h₃⟩ := OMA.pattern f
  obtain ⟨n, hn, hn₁, hn₂, hn₃⟩ := ((OMA.tailColor c).and
    ((hf a b m c).and ((hf b m c e).and (hf a b c e)))).exists
  let d := n+2
  let x : Fin 3 → OMA.R d := ![OMA.point d a b m c, OMA.point d b m c e, OMA.point d a b c e]
  have hmono (i : Fin 3) : col n (x i) = q := by
    fin_cases i
    · exact hn₁.trans h₁
    · exact hn₂.trans h₂
    · exact hn₃.trans h₃
  have heq : ∑ i, OMA.coeff d i * x i = 0 := by
    simpa [Fin.sum_univ_three, OMA.coeff, x] using OMA.point_eq d a b m c e
  have hv := hcol n x (fun i j => (hmono i).trans (hmono j).symm) heq (2 : Fin 3)
  have hd : 2 ≤ d := by omega
  have hdep := OMA.depth_bound d hd
  have hpow : d ≤ d + d - Green21.maxDepth (r := d+d) (OMA.coeff d) := by omega
  have hc : c < 2^d := lt_trans (show c < d by omega) (OMA.below_pow d)
  exact OMA.point_bad hbc hc ((pow_dvd_pow 2 hpow).trans hv)

theorem OMA.solution : OMA.R_Green21_green_21_R2.H2 := by
  intro h
  exact (modularPremiseFalse h).elim
