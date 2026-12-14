import OMAReductions.R_PartitionParity_subbarao_even_R1
import Mathlib

/-!
# Square-root counting for Subbarao's even-parity reduction

Use the Hecke operator at one split prime to get a zero residue class. Count that
class in the odd-square bands from the merged R1 by @tkaiman. The eta-quotient
coefficient lemma below is adapted from the H2 proof by @gdyan2022 in PR #154409
at commit 7260f8ace91819de5d61b0eab124c28d2052cafa (Apache-2.0).
-/

noncomputable section


namespace PartitionParityOnePrime

def recurrenceStep {V : Type*} [Add V] (A : V → V) (x : V × V) : V × V :=
  (A x.1 + x.2, x.1)

theorem recurrenceStep_injective {V : Type*} [AddCommGroup V] (A : V → V) :
    Function.Injective (recurrenceStep A) := by
  intro x y hxy
  have hfirst : x.1 = y.1 := congrArg Prod.snd hxy
  have hsecond : A x.1 + x.2 = A y.1 + y.2 := congrArg Prod.fst hxy
  rw [hfirst] at hsecond
  exact Prod.ext hfirst (add_left_cancel hsecond)

/-- An injective transition on a finite state space has a common positive period. -/
theorem exists_iterate_eq_id {V : Type*} [Finite V] (T : V → V)
    (hT : Function.Injective T) : ∃ n : ℕ, 0 < n ∧ T^[n] = id := by
  obtain ⟨i, j, hij, hperiod⟩ : ∃ i j : ℕ, i < j ∧ T^[i] = T^[j] := by
    obtain ⟨i, j, hne, heq⟩ :=
      Finite.exists_ne_map_eq_of_infinite (fun n : ℕ => T^[n])
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · exact ⟨i, j, hlt, heq⟩
    · exact ⟨j, i, hgt, heq.symm⟩
  let n := j - i
  have hin : i + n = j := by
    dsimp [n]
    rw [Nat.add_comm, Nat.sub_add_cancel hij.le]
  refine ⟨n, Nat.sub_pos_of_lt hij, funext fun x => ?_⟩
  apply hT.iterate i
  change T^[i] (T^[n] x) = T^[i] x
  rw [← Function.iterate_add_apply, hin, ← hperiod]

theorem recurrence_returns_to_zero {V : Type*} [Finite V] [AddCommGroup V]
    (A : V → V) (u : ℕ → V) (hzero : u 0 = 0)
    (hstep : ∀ n, u (n + 2) = A (u (n + 1)) + u n) :
    ∃ n : ℕ, 0 < n ∧ u n = 0 := by
  let state : ℕ → V × V := fun n => (u (n + 1), u n)
  have hnext (n : ℕ) : recurrenceStep A (state n) = state (n + 1) := by
    exact Prod.ext (hstep n).symm rfl
  have hiterate (k : ℕ) : state k = (recurrenceStep A)^[k] (state 0) := by
    induction k with
    | zero => rfl
    | succ k ih =>
      rw [← hnext, ih, Function.iterate_succ_apply']
  obtain ⟨n, hn, hperiod⟩ :=
    exists_iterate_eq_id (recurrenceStep A) (recurrenceStep_injective A)
  have hreturn : state n = state 0 := by rw [hiterate n, hperiod, id_eq]
  exact ⟨n, hn, (congrArg Prod.snd hreturn).trans hzero⟩

/-- The mod-two coefficient action of a Hecke prime whose diamond operator is the identity. -/
def hecke (p : ℕ) (a : ℕ → ZMod 2) (m : ℕ) : ZMod 2 :=
  a (p * m) + if p ∣ m then a (m / p) else 0

/-- If a finite family of coefficient sequences is closed under the Hecke action,
one common level of the prime-power progression vanishes on every sequence. -/
theorem exists_uniform_zero_level (p : ℕ) (hp : 0 < p)
    (S : Set (ℕ → ZMod 2)) (hfinite : S.Finite)
    (hstable : ∀ a ∈ S, hecke p a ∈ S) :
    ∃ j : ℕ, ∀ m : ℕ, ¬ p ∣ m → ∀ a ∈ S, a (p ^ j * m) = 0 := by
  let : Finite S := hfinite.to_subtype
  let V := S → ZMod 2
  let A : V → V := fun u a => u ⟨hecke p a.1, hstable a.1 a.2⟩
  obtain ⟨d, hd, hTd⟩ :=
    exists_iterate_eq_id (recurrenceStep A) (recurrenceStep_injective A)
  obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hd)
  refine ⟨j, ?_⟩
  intro m hm a ha
  let evalAt : ℕ → V := fun i b => b.1 i
  have hfirst : A (evalAt m) = evalAt (p * m) := by
    funext b
    change hecke p b.1 m = b.1 (p * m)
    simp [hecke, hm]
  have hrec (k : ℕ) :
      A (evalAt (p ^ (k + 1) * m)) =
        evalAt (p ^ (k + 2) * m) + evalAt (p ^ k * m) := by
    funext b
    change hecke p b.1 (p ^ (k + 1) * m) =
      b.1 (p ^ (k + 2) * m) + b.1 (p ^ k * m)
    have hprev : p ^ (k + 1) * m = p * (p ^ k * m) := by
      rw [pow_succ', Nat.mul_assoc]
    have hnext : p * (p ^ (k + 1) * m) = p ^ (k + 2) * m := by
      rw [pow_succ' p (k + 1), Nat.mul_assoc]
    have hdvd : p ∣ p ^ (k + 1) * m := ⟨p ^ k * m, hprev⟩
    have hdiv : (p ^ (k + 1) * m) / p = p ^ k * m := by
      rw [hprev, Nat.mul_div_cancel_left _ hp]
    simp only [hecke, if_pos hdvd, hnext, hdiv]
  have hdouble (v : V) : v + v = 0 := by
    funext b
    change v b + v b = 0
    rw [← two_mul, show (2 : ZMod 2) = 0 by decide, zero_mul]
  have hstate (k : ℕ) : (recurrenceStep A)^[k + 1] (evalAt m, 0) =
      (evalAt (p ^ (k + 1) * m), evalAt (p ^ k * m)) := by
    induction k with
    | zero =>
      rw [Function.iterate_succ_apply']
      simp [recurrenceStep, hfirst]
    | succ k ih =>
      rw [Function.iterate_succ_apply', ih]
      apply Prod.ext
      · change A (evalAt (p ^ (k + 1) * m)) + evalAt (p ^ k * m) =
          evalAt (p ^ (k + 2) * m)
        rw [hrec, add_assoc, hdouble, add_zero]
      · rfl
  have hreturn : (recurrenceStep A)^[j + 1] (evalAt m, 0) = (evalAt m, 0) :=
    congrFun hTd _
  rw [hstate] at hreturn
  exact congrFun (congrArg Prod.snd hreturn) ⟨a, ha⟩

/-- The common zero level gives a full residue class of even coefficients. -/
theorem exists_zero_residue (p : ℕ) (hp : 1 < p)
    (S : Set (ℕ → ZMod 2)) (hfinite : S.Finite)
    (hstable : ∀ a ∈ S, hecke p a ∈ S) :
    ∃ j : ℕ, ∀ n : ℕ, n ≡ p ^ j [MOD p ^ (j + 1)] → ∀ a ∈ S, a n = 0 := by
  have hp0 : 0 < p := Nat.zero_lt_of_lt hp
  obtain ⟨j, hzero⟩ := exists_uniform_zero_level p hp0 S hfinite hstable
  refine ⟨j, ?_⟩
  intro n hmod a ha
  have hlt : p ^ j < p ^ (j + 1) := calc
    p ^ j = p ^ j * 1 := (Nat.mul_one _).symm
    _ < p ^ j * p := Nat.mul_lt_mul_of_pos_left hp (pow_pos hp0 j)
    _ = p ^ (j + 1) := (pow_succ p j).symm
  change n % p ^ (j + 1) = p ^ j % p ^ (j + 1) at hmod
  have hrem := hmod.trans (Nat.mod_eq_of_lt hlt)
  let m := 1 + p * (n / p ^ (j + 1))
  have hform : p ^ j * m = n := by
    dsimp [m]
    rw [Nat.mul_add, Nat.mul_one, ← Nat.mul_assoc, ← pow_succ, ← hrem]
    exact Nat.mod_add_div n _
  have hm : ¬ p ∣ m := by
    intro hdvd
    have hp1 : p ∣ 1 :=
      (Nat.dvd_add_iff_left (dvd_mul_right p (n / p ^ (j + 1)))).mpr hdvd
    exact (not_le_of_gt hp) (Nat.le_of_dvd Nat.one_pos hp1)
  simpa only [hform] using hzero m hm a ha

end PartitionParityOnePrime


namespace PartitionParityOnePrime

/-- An affine map with invertible slope modulo a positive modulus has a preimage
among the least nonnegative residues. -/
theorem exists_affine_modEq (a d c m : ℕ) (hm : 0 < m) (hc : Nat.Coprime a m) :
    ∃ b : ℕ, b < m ∧ d + a * b ≡ c [MOD m] := by
  let : NeZero m := ⟨hm.ne'⟩
  let x : ZMod m := (a : ZMod m)⁻¹ * ((c : ZMod m) - d)
  refine ⟨x.val, ZMod.val_lt x, (ZMod.natCast_eq_natCast_iff _ _ _).mp ?_⟩
  rw [Nat.cast_add, Nat.cast_mul, ZMod.natCast_zmod_val]
  calc
    (d : ZMod m) + (a : ZMod m) * x = d + ((a : ZMod m) * (a : ZMod m)⁻¹) * (c - d) := by
      dsimp only [x]
      rw [mul_assoc]
    _ = c := by rw [ZMod.coe_mul_inv_eq_one _ hc, one_mul, add_comm (d : ZMod m), sub_add_cancel]

/-- Along the chosen residue class, the shifted partition index is congruent to
`p ^ j` modulo `p ^ (j + 1)`. -/
theorem exists_band_index_residue (p t r j : ℕ) (hp : 1 < p) (ht : 0 < t)
    (hc : Nat.Coprime (24 * t) p) :
    ∃ b : ℕ, b < p ^ (j + 1) ∧ ∀ n : ℕ, 1 ≤ n → n ≡ b [MOD p ^ (j + 1)] →
      (24 * (r + t * n) - 1) ≡ p ^ j [MOD p ^ (j + 1)] := by
  obtain ⟨b, hb, hpreimage⟩ := exists_affine_modEq (24 * t) (24 * r) (p ^ j + 1)
    (p ^ (j + 1)) (pow_pos (Nat.zero_lt_of_lt hp) _) (hc.pow_right _)
  refine ⟨b, hb, fun n hn hnb => ?_⟩
  have hsum : 24 * (r + t * n) ≡ p ^ j + 1 [MOD p ^ (j + 1)] := by
    simpa [Nat.mul_add, Nat.mul_assoc] using
      (((hnb.mul_left (24 * t)).add_left (24 * r)).trans hpreimage)
  have hleft : 1 ≤ 24 * (r + t * n) :=
    Nat.mul_pos (by decide) (Nat.add_pos_right _ (Nat.mul_pos ht hn))
  simpa using hsum.sub hleft (Nat.zero_lt_succ _) (Nat.ModEq.refl 1)

end PartitionParityOnePrime


namespace PartitionParityOnePrime

open Finset

def oddSquareBands (d K : ℕ) : Finset ℕ :=
  (Finset.range K).biUnion fun k => Finset.Ico (d * (4 * k + 1) ^ 2) (d * (4 * k + 3) ^ 2)

private lemma exists_modEq_in_block (u q b : ℕ) (hq : 0 < q) :
    ∃ x : ℕ, u ≤ x ∧ x < u + q ∧ x ≡ b [MOD q] := by
  let x := b % q + u / q * q
  have hx : x ≡ b [MOD q] := by
    change (b % q + u / q * q) % q = b % q
    simp
  have hsplit := Nat.mod_add_div u q
  rw [Nat.mul_comm q (u / q)] at hsplit
  have hu := Nat.mod_lt u hq
  have hb := Nat.mod_lt b hq
  by_cases h : u ≤ x
  · refine ⟨x, h, ?_, hx⟩
    dsimp [x]
    omega
  · refine ⟨x + q, ?_, by omega, ?_⟩
    · dsimp [x]
      omega
    · simpa using hx.add (show q ≡ 0 [MOD q] by simp [Nat.ModEq])

private lemma interval_length_le_residue_count (u v q b : ℕ) (huv : u ≤ v) (hq : 0 < q) :
    v - u ≤ q * (((Finset.Ico u v).filter (fun n => n ≡ b [MOD q])).card + 1) := by
  obtain ⟨x, hxlo, hxhi, hxres⟩ := exists_modEq_in_block u q b hq
  have hinj : (v - u) / q ≤ ((Finset.Ico u v).filter (fun n => n ≡ b [MOD q])).card := by
    rw [← Finset.card_range ((v - u) / q)]
    refine Finset.card_le_card_of_injOn (fun i => x + i * q) ?_ ?_
    · intro i hi
      have hir : i < (v - u) / q := Finset.mem_range.mp (Finset.mem_coe.mp hi)
      have hiq : (i + 1) * q ≤ v - u := (Nat.le_div_iff_mul_le hq).mp (by omega)
      have hup : x + i * q < (u + q) + i * q := Nat.add_lt_add_right hxhi _
      have hbound : (u + q) + i * q ≤ v := by
        rw [show (u + q) + i * q = u + (i + 1) * q by ring]
        omega
      have hres : x + i * q ≡ b [MOD q] := by
        simpa using hxres.add (show i * q ≡ 0 [MOD q] by simp [Nat.ModEq])
      exact Finset.mem_coe.mpr (Finset.mem_filter.mpr
        ⟨Finset.mem_Ico.mpr ⟨hxlo.trans (Nat.le_add_right x _), hup.trans_le hbound⟩, hres⟩)
    · intro i _ j _ hij
      change x + i * q = x + j * q at hij
      exact Nat.eq_of_mul_eq_mul_right hq (Nat.add_left_cancel hij)
  have hlength : v - u < q * ((v - u) / q + 1) := by
    have hsplit := Nat.mod_add_div (v - u) q
    have hrem := Nat.mod_lt (v - u) hq
    rw [Nat.mul_add, Nat.mul_one]
    omega
  exact hlength.le.trans (Nat.mul_le_mul_left q (Nat.add_le_add_right hinj 1))

theorem band_residue_lower (d K q b : ℕ) (hd : 0 < d) (hq : 0 < q)
    (hlarge : q ≤ 4 * d * K) :
    4 * d * K ^ 2 ≤ q * ((oddSquareBands d K).filter (fun n => n ≡ b [MOD q])).card := by
  let B := fun k : ℕ => Finset.Ico (d * (4 * k + 1) ^ 2) (d * (4 * k + 3) ^ 2)
  let C := fun k : ℕ => (B k).filter (fun n => n ≡ b [MOD q])
  have hdisjoint : Set.PairwiseDisjoint (Finset.range K : Set ℕ) C := by
    intro i _ j _ hij
    rw [Function.onFun, Finset.disjoint_left]
    intro x hxi hxj
    obtain ⟨hxiLo, hxiHi⟩ := Finset.mem_Ico.mp (Finset.mem_filter.mp hxi).1
    obtain ⟨hxjLo, hxjHi⟩ := Finset.mem_Ico.mp (Finset.mem_filter.mp hxj).1
    rcases lt_or_gt_of_ne hij with hlt | hgt
    · have hsquare : (4 * i + 3) ^ 2 ≤ (4 * j + 1) ^ 2 := by nlinarith
      exact (hxiHi.trans_le (Nat.mul_le_mul_left d hsquare)).not_ge hxjLo
    · have hsquare : (4 * j + 3) ^ 2 ≤ (4 * i + 1) ^ 2 := by nlinarith
      exact (hxjHi.trans_le (Nat.mul_le_mul_left d hsquare)).not_ge hxiLo
  have hcard : ((oddSquareBands d K).filter (fun n => n ≡ b [MOD q])).card =
      ∑ k ∈ Finset.range K, (C k).card := by
    unfold oddSquareBands
    rw [Finset.filter_biUnion]
    exact Finset.card_biUnion hdisjoint
  have hterm (k : ℕ) : 8 * d * (2 * k + 1) ≤ q * ((C k).card + 1) := by
    have hlength : d * (4 * k + 1) ^ 2 + 8 * d * (2 * k + 1) = d * (4 * k + 3) ^ 2 := by
      ring
    have hwidth : 0 < 8 * d * (2 * k + 1) := by positivity
    have hord : d * (4 * k + 1) ^ 2 ≤ d * (4 * k + 3) ^ 2 := by omega
    have hcount := interval_length_le_residue_count _ _ q b hord hq
    have hdiff : d * (4 * k + 3) ^ 2 - d * (4 * k + 1) ^ 2 = 8 * d * (2 * k + 1) := by
      omega
    rwa [hdiff] at hcount
  have hsumOdd (N : ℕ) : ∑ k ∈ Finset.range N, (2 * k + 1) = N ^ 2 := by
    induction N with
    | zero => simp
    | succ n ih => rw [Finset.sum_range_succ, ih]; ring
  have hsum := Finset.sum_le_sum (s := Finset.range K) (fun k _ => hterm k)
  have hones : ∑ _ ∈ Finset.range K, (1 : ℕ) = K := by simp
  rw [← Finset.mul_sum, hsumOdd, ← Finset.mul_sum, Finset.sum_add_distrib,
    ← hcard, hones, Nat.mul_add] at hsum
  have hloss : q * K ≤ 4 * d * K ^ 2 := by
    calc
      q * K ≤ (4 * d * K) * K := Nat.mul_le_mul_right K hlarge
      _ = 4 * d * K ^ 2 := by ring
  have htwice : 8 * d * K ^ 2 = 2 * (4 * d * K ^ 2) := by ring
  omega

end PartitionParityOnePrime



/-
# Counting even values from one class of convolution indices

The parity and double-counting arguments are adapted from @tkaiman's merged
reduction `PartitionParity.ahlgren.even.R1` in open-math-agents (Apache-2.0).
The input here is a residue-class lower bound on the bands.
-/

namespace PartitionParityOnePrime

open Filter Finset
open scoped BigOperators Topology

def oddSquareConvolution (d : ℕ) (a : ℕ → ℕ) (n : ℕ) : ℕ :=
  ∑ j ∈ (Finset.range (n + 1)).filter (fun j => d * (2 * j + 1) ^ 2 ≤ n),
    a (n - d * (2 * j + 1) ^ 2)

def countingBands (d K : ℕ) : Finset ℕ :=
  (Finset.range K).biUnion fun k =>
    Finset.Ico (d * (4 * k + 1) ^ 2) (d * (4 * k + 3) ^ 2)

private theorem exists_even_of_even_sum_odd_card {α : Type*} (s : Finset α) (f : α → ℕ)
    (hcard : Odd s.card) (heven : Even (∑ x ∈ s, f x)) : ∃ x ∈ s, Even (f x) := by
  by_contra h
  push Not at h
  have hall : ∀ x ∈ s, f x % 2 = 1 := fun x hx =>
    Nat.odd_iff.mp (Nat.not_even_iff_odd.mp (h x hx))
  have hmod : (∑ x ∈ s, f x) % 2 = s.card % 2 := by
    rw [Finset.sum_nat_mod s 2 f, Finset.sum_congr rfl hall,
      Finset.sum_const, smul_eq_mul, mul_one]
  exact (Nat.not_odd_iff_even.mpr heven) (Nat.odd_iff.mpr
    (hmod.trans (Nat.odd_iff.mp hcard)))

private theorem mem_countingBands_bounds {d K n : ℕ} (hd : 0 < d)
    (hn : n ∈ countingBands d K) : 1 ≤ n ∧ n < 16 * d * K ^ 2 := by
  obtain ⟨k, hkK, hkIco⟩ := Finset.mem_biUnion.mp hn
  have hk : k < K := Finset.mem_range.mp hkK
  obtain ⟨hlo, hhi⟩ := Finset.mem_Ico.mp hkIco
  constructor
  · have hsq : 1 ≤ (4 * k + 1) ^ 2 := by nlinarith
    have hmul : 1 * 1 ≤ d * (4 * k + 1) ^ 2 := Nat.mul_le_mul hd hsq
    omega
  · have hsq : (4 * k + 3) ^ 2 ≤ (4 * K) ^ 2 := by nlinarith
    have hmul := Nat.mul_le_mul_left d hsq
    have h16 : d * (4 * K) ^ 2 = 16 * d * K ^ 2 := by ring
    omega

private theorem shift_filter_eq {d k n : ℕ} (hd : 0 < d)
    (hlo : d * (4 * k + 1) ^ 2 ≤ n) (hhi : n < d * (4 * k + 3) ^ 2) :
    (Finset.range (n + 1)).filter (fun j => d * (2 * j + 1) ^ 2 ≤ n) =
      Finset.range (2 * k + 1) := by
  ext j
  simp only [Finset.mem_filter, Finset.mem_range]
  constructor
  · rintro ⟨_, hjle⟩
    by_contra hge
    have hj : 2 * k + 1 ≤ j := by omega
    have hsq : (4 * k + 3) ^ 2 ≤ (2 * j + 1) ^ 2 := by nlinarith
    have hmul := Nat.mul_le_mul_left d hsq
    omega
  · intro hj
    have hsq : (2 * j + 1) ^ 2 ≤ (4 * k + 1) ^ 2 := by nlinarith
    have hmul := Nat.mul_le_mul_left d hsq
    have hj_le_sq : j ≤ (2 * j + 1) ^ 2 := by nlinarith
    have hj_le_d : (2 * j + 1) ^ 2 ≤ d * (2 * j + 1) ^ 2 := Nat.le_mul_of_pos_left _ hd
    exact ⟨by omega, by omega⟩

/-- Each qualifying row gives an even term, and each even term accounts for at most
`2 * K` rows. -/
theorem even_prefix_bound_of_band_residue
    (a : ℕ → ℕ) (d K q b : ℕ) (hd : 0 < d) (hK : 0 < K)
    (hband : 4 * d * K ^ 2 ≤
      q * ((countingBands d K).filter fun n => n ≡ b [MOD q]).card)
    (hrow : ∀ n : ℕ, 1 ≤ n → n ≡ b [MOD q] → Even (oddSquareConvolution d a n)) :
    2 * d * K ≤ q * ((Finset.range (16 * d * K ^ 2)).filter fun m => Even (a m)).card := by
  let rows := (countingBands d K).filter fun n => n ≡ b [MOD q]
  let entries := (Finset.range (16 * d * K ^ 2)).filter fun m => Even (a m)
  have hsub : rows ⊆ (entries ×ˢ Finset.range (2 * K)).image
      (fun pair => pair.1 + d * (2 * pair.2 + 1) ^ 2) := by
    intro n hn
    obtain ⟨hnB, hnMod⟩ := Finset.mem_filter.mp hn
    have hnbounds := mem_countingBands_bounds hd hnB
    obtain ⟨k, hkK, hkIco⟩ := Finset.mem_biUnion.mp hnB
    have hk := Finset.mem_range.mp hkK
    obtain ⟨hlo, hhi⟩ := Finset.mem_Ico.mp hkIco
    have hfilt := shift_filter_eq hd hlo hhi
    have hsum : Even (∑ j ∈ Finset.range (2 * k + 1), a (n - d * (2 * j + 1) ^ 2)) := by
      simpa only [oddSquareConvolution, hfilt] using hrow n hnbounds.1 hnMod
    have hodd : Odd (Finset.range (2 * k + 1)).card := by
      rw [Finset.card_range]
      exact ⟨k, rfl⟩
    obtain ⟨j, hj, heven⟩ := exists_even_of_even_sum_odd_card _ _ hodd hsum
    have hjk := Finset.mem_range.mp hj
    have hj_le : d * (2 * j + 1) ^ 2 ≤ n := by
      have hsq : (2 * j + 1) ^ 2 ≤ (4 * k + 1) ^ 2 := by nlinarith
      exact (Nat.mul_le_mul_left d hsq).trans hlo
    let m := n - d * (2 * j + 1) ^ 2
    have hm : m < 16 * d * K ^ 2 := by dsimp [m]; omega
    exact Finset.mem_image.mpr ⟨(m, j), Finset.mem_product.mpr
      ⟨Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hm, heven⟩,
        Finset.mem_range.mpr (by omega)⟩, Nat.sub_add_cancel hj_le⟩
  have hcard : rows.card ≤ entries.card * (2 * K) := calc
    rows.card ≤ ((entries ×ˢ Finset.range (2 * K)).image
        (fun pair => pair.1 + d * (2 * pair.2 + 1) ^ 2)).card :=
      Finset.card_le_card hsub
    _ ≤ (entries ×ˢ Finset.range (2 * K)).card := Finset.card_image_le
    _ = entries.card * (2 * K) := by rw [Finset.card_product, Finset.card_range]
  change 2 * d * K ≤ q * entries.card
  apply Nat.le_of_mul_le_mul_right _ (by omega : 0 < 2 * K)
  calc
    (2 * d * K) * (2 * K) = 4 * d * K ^ 2 := by ring
    _ ≤ q * rows.card := hband
    _ ≤ q * (entries.card * (2 * K)) := Nat.mul_le_mul_left q hcard
    _ = (q * entries.card) * (2 * K) := (Nat.mul_assoc _ _ _).symm

/-- A uniform even-convolution residue gives the square-root lower bound along
the original progression. Here `a` is the sequence evaluated on that progression. -/
theorem even_progression_isBigO_of_residue
    (a : ℕ → ℕ) (r t d q b : ℕ) (ht : 0 < t) (hr : r < t)
    (hd : 0 < d) (hq : 0 < q)
    (hband : ∀ K : ℕ, q ≤ 4 * d * K →
      4 * d * K ^ 2 ≤ q * ((countingBands d K).filter fun n => n ≡ b [MOD q]).card)
    (hrow : ∀ n : ℕ, 1 ≤ n → n ≡ b [MOD q] →
      Even (oddSquareConvolution d (fun m => a (r + t * m)) n)) :
    (fun X : ℝ => Real.sqrt X) =O[atTop]
      fun X : ℝ => ({u : ℕ | (u : ℝ) ≤ X ∧ u ≡ r [MOD t] ∧ Even (a u)}.ncard : ℝ) := by
  rw [Asymptotics.isBigO_iff]
  let D : ℝ := 17 * (t : ℝ) * (d : ℝ)
  let C : ℝ := (Real.sqrt D / (d : ℝ)) * (q : ℝ)
  refine ⟨C, ?_⟩
  let X₀ : ℝ := D * ((q + 1 : ℕ) : ℝ) ^ 2
  filter_upwards [eventually_ge_atTop (max 1 X₀)] with X hX
  have hX1 : 1 ≤ X := (le_max_left _ _).trans hX
  have hX₀ : X₀ ≤ X := (le_max_right _ _).trans hX
  have hD : 0 < D := by dsimp [D]; positivity
  let K : ℕ := ⌊Real.sqrt (X / D)⌋₊
  have hKlarge : q + 1 ≤ K := by
    apply Nat.le_floor
    rw [← Real.sqrt_sq (Nat.cast_nonneg _)]
    apply Real.sqrt_le_sqrt
    rw [le_div_iff₀ hD]
    simpa [X₀, mul_comm D] using hX₀
  have hK : 0 < K := by omega
  have hqK : q ≤ 4 * d * K := by
    have hcoef : 1 ≤ 4 * d := by omega
    have hmul := Nat.mul_le_mul_right K hcoef
    omega
  have hKsq : D * (K : ℝ) ^ 2 ≤ X := by
    have hKfloor : (K : ℝ) ≤ Real.sqrt (X / D) :=
      Nat.floor_le (Real.sqrt_nonneg _)
    have hsq : (K : ℝ) ^ 2 ≤ X / D := by
      have h := sq_le_sq' (by linarith [Nat.cast_nonneg (α := ℝ) K]) hKfloor
      rwa [Real.sq_sqrt (div_nonneg (by linarith) hD.le)] at h
    rwa [le_div_iff₀ hD, mul_comm] at hsq
  let entries := (Finset.range (16 * d * K ^ 2)).filter fun m => Even (a (r + t * m))
  let targets : Set ℕ := {u : ℕ | (u : ℝ) ≤ X ∧ u ≡ r [MOD t] ∧ Even (a u)}
  have hfinite : targets.Finite :=
    (Set.finite_Iic ⌊X⌋₊).subset fun u hu => Nat.le_floor hu.1
  have hinj : entries.card ≤ targets.ncard := by
    rw [Set.ncard_eq_toFinset_card targets hfinite]
    refine Finset.card_le_card_of_injOn (fun m => r + t * m) ?_ ?_
    · intro m hm
      obtain ⟨hm, heven⟩ := Finset.mem_filter.mp hm
      have hm' := Finset.mem_range.mp hm
      have hu : ((r + t * m : ℕ) : ℝ) ≤ X := by
        have hnat : r + t * m ≤ 17 * t * d * K ^ 2 := by
          have hstep := Nat.mul_le_mul_left t (show m + 1 ≤ 16 * d * K ^ 2 by omega)
          have hstep' : t * m + t ≤ 16 * t * d * K ^ 2 := by
            calc
              t * m + t = t * (m + 1) := by ring
              _ ≤ t * (16 * d * K ^ 2) := hstep
              _ = 16 * t * d * K ^ 2 := by ring
          have hcoef : 16 * t * d * K ^ 2 ≤ 17 * t * d * K ^ 2 := by nlinarith
          omega
        have hcast : ((r + t * m : ℕ) : ℝ) ≤
            17 * (t : ℝ) * (d : ℝ) * (K : ℝ) ^ 2 := by exact_mod_cast hnat
        exact hcast.trans hKsq
      have hmod : r + t * m ≡ r [MOD t] := by
        calc
          r + t * m ≡ r + 0 [MOD t] :=
            Nat.ModEq.add_left r (Nat.modEq_zero_iff_dvd.mpr (dvd_mul_right t m))
          _ = r := add_zero r
      exact Finset.mem_coe.mpr (hfinite.mem_toFinset.mpr ⟨hu, hmod, heven⟩)
    · intro m₁ _ m₂ _ h
      have heq : t * m₁ = t * m₂ := by dsimp only at h; omega
      exact Nat.eq_of_mul_eq_mul_left ht heq
  have hcount : (2 : ℝ) * (d : ℝ) * (K : ℝ) ≤ (q : ℝ) * (targets.ncard : ℝ) := by
    have hnat := (even_prefix_bound_of_band_residue (fun m => a (r + t * m)) d K q b
      hd hK (hband K hqK) hrow).trans (Nat.mul_le_mul_left q hinj)
    exact_mod_cast hnat
  have hsqrtK : Real.sqrt (X / D) ≤ 2 * (K : ℝ) := by
    have hlt := Nat.lt_floor_add_one (Real.sqrt (X / D))
    have hK1 : 1 ≤ (K : ℝ) := by exact_mod_cast hK
    dsimp [K] at hlt ⊢
    linarith
  have hsqrtD : 0 < Real.sqrt D := Real.sqrt_pos.mpr hD
  have hdR : 0 < (d : ℝ) := by exact_mod_cast hd
  have hscale : 0 ≤ Real.sqrt D / (d : ℝ) := by positivity
  change ‖Real.sqrt X‖ ≤ C * ‖(targets.ncard : ℝ)‖
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg X),
    abs_of_nonneg (Nat.cast_nonneg _)]
  calc
    Real.sqrt X = Real.sqrt D * Real.sqrt (X / D) := by
      rw [Real.sqrt_div (by linarith), mul_div_cancel₀ _ hsqrtD.ne']
    _ ≤ Real.sqrt D * (2 * (K : ℝ)) := mul_le_mul_of_nonneg_left hsqrtK hsqrtD.le
    _ = (Real.sqrt D / (d : ℝ)) * (2 * (d : ℝ) * (K : ℝ)) := by field_simp [hdR.ne']
    _ ≤ (Real.sqrt D / (d : ℝ)) * ((q : ℝ) * (targets.ncard : ℝ)) :=
      mul_le_mul_of_nonneg_left hcount hscale
    _ = C * (targets.ncard : ℝ) := by dsimp [C]; ring

end PartitionParityOnePrime

namespace PartitionParityOnePrime

open Filter Asymptotics

/-- A single Hecke prime on a finite family suffices for the square-root count. -/
theorem even_progression_isBigO_of_hecke_stable
    (a : ℕ → ℕ) (r t d p : ℕ) (ht : 0 < t) (hr : r < t) (hd : 0 < d)
    (hp : 1 < p) (hc : Nat.Coprime (24 * t) p)
    (S : Set (ℕ → ZMod 2)) (hfinite : S.Finite)
    (hstable : ∀ c ∈ S, hecke p c ∈ S) (c : ℕ → ZMod 2) (hmem : c ∈ S)
    (hlink : ∀ n : ℕ, 1 ≤ n → c (24 * (r + t * n) - 1) = 0 →
      Even (oddSquareConvolution d (fun m => a (r + t * m)) n)) :
    (fun X : ℝ => Real.sqrt X) =O[atTop]
      fun X : ℝ => ({u : ℕ | (u : ℝ) ≤ X ∧ u ≡ r [MOD t] ∧ Even (a u)}.ncard : ℝ) := by
  obtain ⟨j, hzero⟩ := exists_zero_residue p hp S hfinite hstable
  obtain ⟨b, _, hres⟩ := exists_band_index_residue p t r j hp ht hc
  have hq : 0 < p ^ (j + 1) := pow_pos (Nat.zero_lt_of_lt hp) _
  refine even_progression_isBigO_of_residue a r t d (p ^ (j + 1)) b ht hr hd hq ?_ ?_
  · intro K hK
    exact band_residue_lower d K (p ^ (j + 1)) b hd hq hK
  · intro n hn hnmod
    exact hlink n hn (hzero _ (hres n hn hnmod) c hmem)

/-- The eta coefficient implication and a finite stable family imply Ahlgren's bound. -/
theorem ahlgren_even_of_hecke_stable_eta
    (h : ∀ r t : ℕ, 0 < t → r < t →
      ∃ (d p : ℕ) (c : ℕ → ℤ) (S : Set (ℕ → ZMod 2)),
        0 < d ∧ 1 < p ∧ Nat.Coprime (24 * t) p ∧ S.Finite ∧
        (∀ f ∈ S, hecke p f ∈ S) ∧ (fun m => (c m : ZMod 2)) ∈ S ∧
        (∀ n : ℕ, 1 ≤ n →
          Odd (oddSquareConvolution d (fun m => Nat.partitionNumber (r + t * m)) n) →
          Odd (c (24 * (r + t * n) - 1)))) :
    ∀ r t : ℕ, 0 < t → (fun X : ℝ => Real.sqrt X) =O[atTop]
      fun X : ℝ => ({u : ℕ | (u : ℝ) ≤ X ∧ u ≡ r [MOD t] ∧
        Even (Nat.partitionNumber u)}.ncard : ℝ) := by
  intro r t ht
  let r₀ := r % t
  have hr₀ : r₀ < t := Nat.mod_lt r ht
  obtain ⟨d, p, c, S, hd, hp, hc, hfinite, hstable, hmem, hodd⟩ := h r₀ t ht hr₀
  have hnormalized := even_progression_isBigO_of_hecke_stable Nat.partitionNumber r₀ t d p
    ht hr₀ hd hp hc S hfinite hstable (fun m => (c m : ZMod 2)) hmem (by
      intro n hn hz
      apply Nat.not_odd_iff_even.mp
      intro ho
      have htwo : (2 : ℤ) ∣ c (24 * (r₀ + t * n) - 1) :=
        (ZMod.intCast_zmod_eq_zero_iff_dvd _ 2).mp hz
      exact (Int.not_odd_iff_even.mpr (even_iff_two_dvd.mpr htwo)) (hodd n hn ho))
  have hcong (u : ℕ) : u ≡ r₀ [MOD t] ↔ u ≡ r [MOD t] :=
    ⟨fun hu => hu.trans (Nat.mod_modEq r t), fun hu => hu.trans (Nat.mod_modEq r t).symm⟩
  simpa only [hcong] using hnormalized

end PartitionParityOnePrime


namespace PartitionParityOnePrime

/-- Choose a Hecke prime whose diamond operator at level `L` is the identity
and which is coprime to the slope `24 * t`. -/
theorem exists_split_prime (L t : ℕ) (hL : 0 < L) (ht : 0 < t) :
    ∃ p : ℕ, p.Prime ∧ 24 * t < p ∧ p ≡ 1 [MOD L] ∧ Nat.Coprime (24 * t) p := by
  have ht' : 0 < 24 * t := Nat.mul_pos (by decide) ht
  obtain ⟨p, hp, hlarge, hmod⟩ :=
    Nat.exists_prime_gt_modEq_one (24 * t) (Nat.mul_pos ht' hL).ne'
  refine ⟨p, hp, hlarge, hmod.of_mul_left (24 * t), ?_⟩
  exact (hp.coprime_iff_not_dvd.mpr fun hdvd => hlarge.not_ge (Nat.le_of_dvd ht' hdvd)).symm

end PartitionParityOnePrime


namespace PartitionParityOnePrime

private def initialCoordinates {K : Type*} [Field K] (E : Submodule K (ℕ → K))
    (n : ℕ) : E →ₗ[K] (Fin n → K) :=
  LinearMap.pi fun i => (LinearMap.proj (R := K) i.val).comp E.subtype

private theorem exists_injective_initial_coordinates {K : Type*} [Field K]
    (E : Submodule K (ℕ → K)) [Module.Finite K E] :
    ∃ n, Function.Injective (fun x : E => fun i : Fin n => x.val i.val) := by
  let coordinates := initialCoordinates E
  have hanti : Antitone (fun n => (coordinates n).ker) := by
    intro a b hab x hx
    change coordinates b x = 0 at hx
    change coordinates a x = 0
    funext i
    exact congrFun hx ⟨i.val, i.isLt.trans_le hab⟩
  let chain : ℕ →o (Submodule K E)ᵒᵈ :=
    ⟨fun n => OrderDual.toDual (coordinates n).ker, hanti⟩
  obtain ⟨n, hn⟩ := IsArtinian.monotone_stabilizes chain
  refine ⟨n, ?_⟩
  change Function.Injective (coordinates n)
  apply LinearMap.ker_eq_bot.mp
  rw [eq_bot_iff]
  intro x hx
  rw [Submodule.mem_bot]
  apply Subtype.ext
  funext i
  let j := max n (i + 1)
  have hj : (coordinates n).ker = (coordinates j).ker := hn j (le_max_left _ _)
  have hxj : x ∈ (coordinates j).ker := hj ▸ hx
  exact congrFun (show coordinates j x = 0 from hxj)
    ⟨i, (Nat.lt_succ_self i).trans_le (le_max_right _ _)⟩

/-- The pointwise reductions modulo `m` of integral sequences in a finite-dimensional
space over a characteristic-zero field form a finite set. -/
theorem finite_modular_reductions {K : Type*} [Field K] [CharZero K]
    (E : Submodule K (ℕ → K)) [Module.Finite K E] (m : ℕ) [NeZero m] :
    ((fun b : ℕ → ℤ => fun i => (b i : ZMod m)) ''
      {b : ℕ → ℤ | (fun i => (b i : K)) ∈ E}).Finite := by
  let castSeq : (ℕ → ℤ) →ₗ[ℤ] (ℕ → K) :=
    LinearMap.pi fun i => (Algebra.linearMap ℤ K).comp (LinearMap.proj i)
  let L := (E.restrictScalars ℤ).comap castSeq
  obtain ⟨n, hn⟩ := exists_injective_initial_coordinates E
  let restrict : L →ₗ[ℤ] (Fin n → ℤ) :=
    LinearMap.pi fun i => (LinearMap.proj (R := ℤ) i.val).comp L.subtype
  have hrestrict : Function.Injective restrict := by
    intro x y hxy
    let xK : E := ⟨castSeq x.val, x.property⟩
    let yK : E := ⟨castSeq y.val, y.property⟩
    have h : xK = yK := hn (funext fun i => congrArg (fun z : ℤ => (z : K)) (congrFun hxy i))
    apply Subtype.ext
    funext i
    apply Int.cast_injective (α := K)
    exact congrArg (fun z : E => z.val i) h
  have : IsNoetherian ℤ L := isNoetherian_of_injective restrict hrestrict
  obtain ⟨G, hG⟩ := IsNoetherian.noetherian (⊤ : Submodule ℤ L)
  let reduce : L →ₗ[ℤ] (ℕ → ZMod m) :=
    (LinearMap.pi fun i => (Algebra.linearMap ℤ (ZMod m)).comp
      (LinearMap.proj i)).comp L.subtype
  let W := Submodule.span (ZMod m) (reduce '' (G : Set L))
  have hspan : Submodule.span ℤ (G : Set L) ≤ (W.restrictScalars ℤ).comap reduce := by
    apply Submodule.span_le.mpr
    intro x hx
    exact Submodule.subset_span ⟨x, hx, rfl⟩
  rw [hG] at hspan
  have hfinite : (W : Set (ℕ → ZMod m)).Finite :=
    (G.finite_toSet.image reduce).submoduleSpan (ZMod m)
  apply hfinite.subset
  rintro _ ⟨b, hb, rfl⟩
  exact hspan (Submodule.mem_top (x := (⟨b, hb⟩ : L)))

/-- An injective finite truncation suffices for finiteness of the reductions. -/
theorem finite_modular_reductions_of_truncation {K : Type*} [Field K] [CharZero K]
    (E : Submodule K (ℕ → K)) (n : ℕ)
    (hn : Function.Injective (fun x : E => fun i : Fin n => x.val i.val))
    (m : ℕ) [NeZero m] :
    ((fun b : ℕ → ℤ => fun i => (b i : ZMod m)) ''
      {b : ℕ → ℤ | (fun i => (b i : K)) ∈ E}).Finite := by
  have : FiniteDimensional K E := FiniteDimensional.of_injective (initialCoordinates E n) hn
  exact finite_modular_reductions E m

end PartitionParityOnePrime


namespace PartitionParityOnePrime

/-- The good-prime coefficient formula with the weight factor left as a parameter. -/
def weightedHecke {R : Type*} [Semiring R] (p : ℕ) (w : R) (a : ℕ → R) (m : ℕ) : R :=
  a (p * m) + if p ∣ m then w * a (m / p) else 0

/-- An integral odd-weight-factor coefficient action preserves the finite set of reductions. -/
theorem exists_finite_stable_family_of_weightedHecke {K : Type*} [Field K] [CharZero K]
    (E : Submodule K (ℕ → K)) [Module.Finite K E] (p : ℕ) (w : ℤ)
    (hw : (w : ZMod 2) = 1)
    (hstable : ∀ f ∈ E, weightedHecke p (w : K) f ∈ E)
    (b : ℕ → ℤ) (hb : (fun m => (b m : K)) ∈ E) :
    ∃ S : Set (ℕ → ZMod 2), S.Finite ∧ (∀ c ∈ S, hecke p c ∈ S) ∧
      (fun m => (b m : ZMod 2)) ∈ S := by
  let reduce : (ℕ → ℤ) → ℕ → ZMod 2 := fun a m => (a m : ZMod 2)
  let S := reduce '' {a : ℕ → ℤ | (fun m => (a m : K)) ∈ E}
  refine ⟨S, finite_modular_reductions E 2, ?_, ⟨b, hb, rfl⟩⟩
  rintro _ ⟨a, ha, rfl⟩
  refine ⟨weightedHecke p w a, ?_, ?_⟩
  · have hcast : (fun m => ((weightedHecke p w a m : ℤ) : K)) =
        weightedHecke p (w : K) (fun m => (a m : K)) := by
      funext m
      by_cases hm : p ∣ m <;> simp [weightedHecke, hm]
    change (fun m => ((weightedHecke p w a m : ℤ) : K)) ∈ E
    rw [hcast]
    exact hstable _ ha
  · funext m
    by_cases hm : p ∣ m <;> simp [reduce, weightedHecke, hecke, hm, hw]

end PartitionParityOnePrime

namespace PartitionParityOnePrime

open UpperHalfPlane

private theorem one_mem_gamma1_periods (L : ℕ) :
    (1 : ℝ) ∈ (↑(CongruenceSubgroup.Gamma1 L) : Subgroup (GL (Fin 2) ℝ)).strictPeriods := by
  simp

/-- The linear map from cusp forms to period-one coefficient sequences. -/
noncomputable def gamma1Coefficients (L : ℕ) (k : ℤ) :
    CuspForm (↑(CongruenceSubgroup.Gamma1 L) : Subgroup (GL (Fin 2) ℝ)) k →ₗ[ℂ] (ℕ → ℂ) where
  toFun f n := (qExpansion 1 f).coeff n
  map_add' f g := by
    funext n
    change (qExpansion 1 (f + g : ℍ → ℂ)).coeff n =
      (qExpansion 1 f).coeff n + (qExpansion 1 g).coeff n
    rw [ModularForm.qExpansion_add zero_lt_one (one_mem_gamma1_periods L) f g,
      map_add]
  map_smul' a f := by
    funext n
    change (qExpansion 1 (a • (f : ℍ → ℂ))).coeff n = a • (qExpansion 1 f).coeff n
    rw [ModularForm.qExpansion_smul zero_lt_one (one_mem_gamma1_periods L) a f,
      PowerSeries.coeff_smul]

/-- A finite coefficient truncation and the single-prime cusp formula yield the stable family. -/
theorem exists_finite_stable_family_of_gamma1 (L : ℕ) (k : ℤ) (N p : ℕ) (w : ℤ)
    (htrunc : Function.Injective (fun f => fun i : Fin N => gamma1Coefficients L k f i.val))
    (hw : (w : ZMod 2) = 1)
    (hhecke : ∀ f, ∃ g, gamma1Coefficients L k g =
      weightedHecke p (w : ℂ) (gamma1Coefficients L k f))
    (F : CuspForm (↑(CongruenceSubgroup.Gamma1 L) : Subgroup (GL (Fin 2) ℝ)) k)
    (b : ℕ → ℤ) (hb : ∀ m, (qExpansion 1 F).coeff m = (b m : ℂ)) :
    ∃ S : Set (ℕ → ZMod 2), S.Finite ∧ (∀ c ∈ S, hecke p c ∈ S) ∧
      (fun m => (b m : ZMod 2)) ∈ S := by
  let coeffs := gamma1Coefficients L k
  let trunc := (LinearMap.pi fun i : Fin N => LinearMap.proj (R := ℂ) i.val).comp coeffs
  have hfin : Module.Finite ℂ
      (CuspForm (↑(CongruenceSubgroup.Gamma1 L) : Subgroup (GL (Fin 2) ℝ)) k) :=
    FiniteDimensional.of_injective trunc htrunc
  have hstable : ∀ f ∈ coeffs.range, weightedHecke p (w : ℂ) f ∈ coeffs.range := by
    rintro _ ⟨f, rfl⟩
    exact hhecke f
  have hmem : (fun m => (b m : ℂ)) ∈ coeffs.range := ⟨F, funext hb⟩
  exact exists_finite_stable_family_of_weightedHecke coeffs.range p w hw hstable b hmem

end PartitionParityOnePrime


open UpperHalfPlane
open Function Matrix.SpecialLinearGroup
open scoped MatrixGroups ModularForm Pointwise

namespace PartitionParityOnePrime

open CongruenceSubgroup

theorem qExpansion_nat_period {F : Type*} [FunLike F ℍ ℂ]
    {Γ : Subgroup (GL (Fin 2) ℝ)} {k : ℤ} [ModularFormClass F Γ k]
    (f : F) (L : ℕ) (hL : 0 < L)
    (hOne : (1 : ℝ) ∈ Γ.strictPeriods) (hPeriod : (L : ℝ) ∈ Γ.strictPeriods) :
    qExpansion L f = (qExpansion 1 f).expand L hL.ne' := by
  have hL' : (0 : ℝ) < L := by exact_mod_cast hL
  have : Fact (IsCusp OnePoint.infty Γ) := ⟨Γ.isCusp_of_mem_strictPeriods hL' hPeriod⟩
  apply PowerSeries.ext
  intro m
  symm
  apply ModularFormClass.qExpansion_coeff_unique hL' hPeriod (f := f) _ m
  intro τ
  let c := (qExpansion 1 f).expand L hL.ne'
  let g : ℕ → ℕ := fun n ↦ L * n
  have hg : Injective g := fun _ _ h ↦ Nat.eq_of_mul_eq_mul_left hL h
  have hv (n : ℕ) (h : n ∉ Set.range g) : c.coeff n • Periodic.qParam L τ ^ n = 0 := by
    have hndvd : ¬ L ∣ n := by
      rintro ⟨a, rfl⟩
      exact h ⟨a, rfl⟩
    simp [c, PowerSeries.coeff_expand_of_not_dvd _ _ _ hndvd]
  apply (hg.hasSum_iff hv).mp
  have hq : Periodic.qParam L τ ^ L = Periodic.qParam 1 τ := by
    have hLc : (L : ℂ) ≠ 0 := by exact_mod_cast hL.ne'
    simp only [Periodic.qParam, Complex.ofReal_natCast, Complex.ofReal_one, div_one,
      ← Complex.exp_nat_mul]
    congr 1
    field_simp
  refine (ModularForm.hasSum_qExpansion f zero_lt_one hOne τ).congr_fun fun n ↦ ?_
  simp [c, g, pow_mul, hq, smul_eq_mul]

private def restrictTo {H G : Subgroup (GL (Fin 2) ℝ)} {k : ℤ} (hle : H ≤ G)
    (f : ModularForm G k) : ModularForm H k where
  toFun := f
  holo' := f.holo'
  bdd_at_cusps' hc := f.bdd_at_cusps' (hc.mono hle)
  slash_action_eq' γ hγ := f.slash_action_eq' γ (hle hγ)

private lemma nat_mem_zmultiples_one (L : ℕ) : (L : ℝ) ∈ AddSubgroup.zmultiples 1 := by
  rw [AddSubgroup.mem_zmultiples_iff]
  exact ⟨(L : ℤ), by simp⟩

private lemma gamma_in_conj_gamma1 (L : ℕ) (r : 𝒮ℒ) :
    (↑(Gamma L) : Subgroup (GL (Fin 2) ℝ)) ≤
      ConjAct.toConjAct ((r.val⁻¹)⁻¹) • (↑(Gamma1 L) : Subgroup (GL (Fin 2) ℝ)) := by
  intro x hx
  obtain ⟨b, hb, rfl⟩ : ∃ b ∈ Gamma L, mapGL ℝ b = x := hx
  obtain ⟨a, ha⟩ : ∃ a : SL(2, ℤ), mapGL ℝ a = r.val := r.property
  rw [inv_inv, Subgroup.mem_pointwise_smul_iff_inv_smul_mem, ← ConjAct.toConjAct_inv,
    ConjAct.toConjAct_inv_smul, ← ha]
  have hmap : (mapGL ℝ a)⁻¹ * mapGL ℝ b * mapGL ℝ a = mapGL ℝ (a⁻¹ * b * a) := by simp
  rw [hmap]
  apply Subgroup.mem_map_of_mem
  apply (Gamma1_mem L _).mpr
  have hc := Gamma_mem.mp ((Gamma_normal L).conj_mem b hb a⁻¹)
  simpa only [inv_inv] using And.intro hc.1 (And.intro hc.2.2.2 hc.2.2.1)

private lemma gamma1_norm_order (L : ℕ) (hL : 0 < L) (k : ℤ) (f : ModularForm
    (↑(Gamma1 L) : Subgroup (GL (Fin 2) ℝ)) k) [NeZero L] :
    (qExpansion L f).order ≤ (qExpansion L (ModularForm.norm 𝒮ℒ f)).order := by
  classical
  let G : Subgroup (GL (Fin 2) ℝ) := ↑(Gamma1 L)
  let H : Subgroup (GL (Fin 2) ℝ) := ↑(Gamma L)
  let Q := 𝒮ℒ ⧸ G.subgroupOf 𝒮ℒ
  let : Fintype Q := Fintype.ofFinite Q
  let E (q : Q) : ModularForm H k :=
    restrictTo (gamma_in_conj_gamma1 L q.out) (ModularForm.translate f q.out.val⁻¹)
  have hE (q : Q) : (E q : ℍ → ℂ) = SlashInvariantForm.quotientFunc f q := by
    have hq : (⟦q.out⟧ : Q) = q := Quotient.out_eq q
    conv_rhs => rw [← hq, SlashInvariantForm.quotientFunc_mk]
    change (ModularForm.translate f q.out.val⁻¹ : ℍ → ℂ) = _
    exact ModularForm.coe_translate f _
  let e : Q := ⟦(1 : 𝒮ℒ)⟧
  have he : SlashInvariantForm.quotientFunc f e = (f : ℍ → ℂ) := by simp [e]
  let g := ModularForm.prodEqualWeights (s := Finset.univ.erase e) E
  have hmul : (ModularForm.norm 𝒮ℒ f : ℍ → ℂ) = (f : ℍ → ℂ) * (g : ℍ → ℂ) := by
    rw [ModularForm.coe_norm]
    change (∏ q : Q, SlashInvariantForm.quotientFunc f q) = _
    rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ e), he]
    congr 1
    simp [g, ModularForm.prodEqualWeights, ModularForm.coe_prod, hE]
  have hp : (L : ℝ) ∈ G.strictPeriods := by
    change (L : ℝ) ∈ (↑(Gamma1 L) : Subgroup (GL (Fin 2) ℝ)).strictPeriods
    rw [strictPeriods_Gamma1]
    exact nat_mem_zmultiples_one L
  have hpg : (L : ℝ) ∈ H.strictPeriods := by
    change (L : ℝ) ∈ (↑(Gamma L) : Subgroup (GL (Fin 2) ℝ)).strictPeriods
    simp
  have hL' : (0 : ℝ) < L := by exact_mod_cast hL
  rw [hmul, UpperHalfPlane.qExpansion_mul (ModularFormClass.analyticAt_cuspFunction_zero f hL' hp)
    (ModularFormClass.analyticAt_cuspFunction_zero g hL' hpg), PowerSeries.order_mul]
  exact le_self_add

theorem gamma1_qExpansion_finite_injective (L : ℕ) (hL : 0 < L) (k : ℤ) :
    ∃ N : ℕ, Function.Injective (fun (f : ModularForm
      (↑(Gamma1 L) : Subgroup (GL (Fin 2) ℝ)) k) (i : Fin N) ↦ (qExpansion 1 f).coeff i) := by
  let : NeZero L := ⟨hL.ne'⟩
  let G : Subgroup (GL (Fin 2) ℝ) := ↑(Gamma1 L)
  let Q := 𝒮ℒ ⧸ G.subgroupOf 𝒮ℒ
  let B := (k * Nat.card Q).toNat / 12
  have hvanish (f : ModularForm G k) (hf : ∀ m < B + 1, (qExpansion 1 f).coeff m = 0) : f = 0 := by
    let g := ModularForm.norm 𝒮ℒ f
    have hp1 : (1 : ℝ) ∈ G.strictPeriods := by
      change (1 : ℝ) ∈ (↑(Gamma1 L) : Subgroup (GL (Fin 2) ℝ)).strictPeriods
      simp
    have hpL : (L : ℝ) ∈ G.strictPeriods := by
      change (L : ℝ) ∈ (↑(Gamma1 L) : Subgroup (GL (Fin 2) ℝ)).strictPeriods
      rw [strictPeriods_Gamma1]
      exact nat_mem_zmultiples_one L
    have hpSL : (L : ℝ) ∈ (𝒮ℒ : Subgroup (GL (Fin 2) ℝ)).strictPeriods := by
      rw [Subgroup.strictPeriods_SL2Z]
      exact nat_mem_zmultiples_one L
    have hOrd : (↑(L * (B + 1)) : ℕ∞) ≤ (qExpansion L f).order := by
      apply PowerSeries.nat_le_order
      intro n hn
      rw [qExpansion_nat_period f L hL hp1 hpL, PowerSeries.coeff_expand]
      split_ifs with hd
      · exact hf _ ((Nat.div_lt_iff_lt_mul hL).2 (by simpa [mul_comm] using hn))
      · rfl
    have hOrd' := hOrd.trans (gamma1_norm_order L hL k f)
    have hgOrd : ((B + 1 : ℕ) : ℕ∞) ≤ (qExpansion 1 g).order := by
      apply PowerSeries.nat_le_order
      intro n hn
      have hlt : ((L * n : ℕ) : ℕ∞) < ((L * (B + 1) : ℕ) : ℕ∞) := by
        exact_mod_cast Nat.mul_lt_mul_of_pos_left hn hL
      have hz := PowerSeries.coeff_of_lt_order _ (hlt.trans_le hOrd')
      rwa [qExpansion_nat_period g L hL (by simp) hpSL, PowerSeries.coeff_expand_mul] at hz
    have hbound : (B : ℕ∞) < ((B + 1 : ℕ) : ℕ∞) := by exact_mod_cast Nat.lt_succ_self B
    have hg0 : g = 0 := ModularForm.sturm_bound_levelOne (hbound.trans_le hgOrd)
    exact DFunLike.coe_injective ((ModularForm.norm_eq_zero_iff 𝒮ℒ f).mp hg0)
  refine ⟨B + 1, fun f g hfg ↦ sub_eq_zero.mp (hvanish (f - g) ?_)⟩
  intro m hm
  have hEq := congr_fun hfg ⟨m, hm⟩
  have hp1 : (1 : ℝ) ∈ G.strictPeriods := by
    change (1 : ℝ) ∈ (↑(Gamma1 L) : Subgroup (GL (Fin 2) ℝ)).strictPeriods
    simp
  rw [FunLike.coe_sub, ModularForm.qExpansion_sub one_pos hp1, map_sub]
  exact sub_eq_zero.mpr hEq

end PartitionParityOnePrime


namespace PartitionParityOnePrime

open Filter Asymptotics UpperHalfPlane

/-- The eta-quotient input in the merged reduction `PartitionParity.ahlgren.even.R1`. -/
def EtaCoefficientCondition : Prop :=
  ∀ r t : ℕ, 0 < t → r < t →
    ∃ (d L : ℕ) (k : ℤ)
      (F : CuspForm (↑(CongruenceSubgroup.Gamma1 L) : Subgroup (GL (Fin 2) ℝ)) k)
      (b : ℕ → ℤ), 0 < d ∧ 0 < L ∧
      (∀ m : ℕ, (qExpansion 1 F).coeff m = (b m : ℂ)) ∧
      (∀ n : ℕ, 1 ≤ n →
        Odd (oddSquareConvolution d (fun m => Nat.partitionNumber (r + t * m)) n) →
        Odd (b (24 * (r + t * n) - 1)))

/-- The merged eta-quotient interface and the coefficient formula at one split prime
imply Ahlgren's bound. -/
theorem ahlgren_even_of_eta_and_gamma1_prime
    (hEta : EtaCoefficientCondition)
    (hPrime : ∀ (L : ℕ) (k : ℤ) (p : ℕ), 0 < L → p.Prime → 2 < p → p ≡ 1 [MOD L] →
      ∃ w : ℤ, (w : ZMod 2) = 1 ∧
        ∀ f, ∃ g, gamma1Coefficients L k g =
          weightedHecke p (w : ℂ) (gamma1Coefficients L k f)) :
    ∀ r t : ℕ, 0 < t → (fun X : ℝ => Real.sqrt X) =O[atTop]
      fun X : ℝ => ({u : ℕ | (u : ℝ) ≤ X ∧ u ≡ r [MOD t] ∧
        Even (Nat.partitionNumber u)}.ncard : ℝ) := by
  apply ahlgren_even_of_hecke_stable_eta
  intro r t ht hr
  obtain ⟨d, L, k, F, b, hd, hL, hcoeff, hparity⟩ := hEta r t ht hr
  obtain ⟨p, hprime, hgt, hmod, hcoprime⟩ := exists_split_prime L t hL ht
  have hp : 2 < p := by omega
  obtain ⟨N, hN⟩ := gamma1_qExpansion_finite_injective L hL k
  have hTrunc : Function.Injective (fun f => fun i : Fin N => gamma1Coefficients L k f i.val) := by
    intro f g hfg
    apply CuspForm.toModularFormₗ_injective
    apply hN
    exact hfg
  obtain ⟨w, hw, hhecke⟩ := hPrime L k p hL hprime hp hmod
  obtain ⟨S, hfinite, hstable, hb⟩ :=
    exists_finite_stable_family_of_gamma1 L k N p w hTrunc hw hhecke F b hcoeff
  exact ⟨d, p, b, S, hd, by omega, hcoprime, hfinite, hstable, hb, hparity⟩

end PartitionParityOnePrime


namespace PartitionParityOnePrime

open scoped Matrix

/-- If `B` has zero determinant modulo `p` and its kernel modulo `p` is contained in
the kernel of `A` modulo `p`, then every entry of `A * B.adjugate` is divisible by `p`. -/
theorem dvd_mul_adjugate_of_kernel_le {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A B : Matrix ι ι ℤ) (p : ℕ) (hdet : (B.det : ZMod p) = 0)
    (hker : ∀ v : ι → ZMod p,
      (Int.castRingHom (ZMod p)).mapMatrix B *ᵥ v = 0 →
      (Int.castRingHom (ZMod p)).mapMatrix A *ᵥ v = 0) (i j : ι) :
    (p : ℤ) ∣ (A * B.adjugate) i j := by
  let reduce := Int.castRingHom (ZMod p)
  have hdet' : (reduce.mapMatrix B).det = 0 := (reduce.map_det B).symm.trans hdet
  have hmul : reduce.mapMatrix B * (reduce.mapMatrix B).adjugate = 0 := by
    rw [Matrix.mul_adjugate, hdet', zero_smul]
  let column : ι → ZMod p := fun k => (reduce.mapMatrix B).adjugate k j
  have hcolumn : reduce.mapMatrix B *ᵥ column = 0 := by
    funext k
    exact congrArg (fun M : Matrix ι ι (ZMod p) => M k j) hmul
  apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mp
  change (reduce.mapMatrix (A * B.adjugate)) i j = 0
  rw [map_mul, reduce.map_adjugate]
  exact congrFun (hker column hcolumn) i

end PartitionParityOnePrime



namespace PartitionParityOnePrime

/-- The normalized rows `(0, 1)` and `(1, j)`. -/
def heckeRowForm (K : Type*) [Field K] : Option K → (Fin 2 → K) →ₗ[K] K
  | none => LinearMap.proj 1
  | some j => LinearMap.proj 0 + j • LinearMap.proj 1

theorem heckeRowForm_ne_zero (K : Type*) [Field K] (j : Option K) :
    heckeRowForm K j ≠ 0 := by
  intro h
  cases j with
  | none => simpa [heckeRowForm] using DFunLike.congr_fun h (![0, 1] : Fin 2 → K)
  | some j => simpa [heckeRowForm] using DFunLike.congr_fun h (![1, 0] : Fin 2 → K)

/-- Distinct normalized rows have distinct kernels. -/
theorem heckeRowKernels_injective (K : Type*) [Field K] :
    Function.Injective (fun j => (heckeRowForm K j).ker) := by
  intro i j h
  change (heckeRowForm K i).ker = (heckeRowForm K j).ker at h
  cases i with
  | none =>
    cases j with
    | none => rfl
    | some b =>
      have hz : (![1, 0] : Fin 2 → K) ∈ (heckeRowForm K none).ker := by
        simp [heckeRowForm]
      rw [h] at hz
      simp [heckeRowForm] at hz
  | some a =>
    cases j with
    | none =>
      have hz : (![1, 0] : Fin 2 → K) ∈ (heckeRowForm K none).ker := by
        simp [heckeRowForm]
      rw [← h] at hz
      simp [heckeRowForm] at hz
    | some b =>
      have hz : (![-a, 1] : Fin 2 → K) ∈ (heckeRowForm K (some a)).ker := by
        simp [heckeRowForm]
      rw [h] at hz
      have hab : b - a = 0 := by simpa [heckeRowForm, sub_eq_add_neg, add_comm] using hz
      exact congrArg some (sub_eq_zero.mp hab).symm

/-- Every nonzero row on a two-dimensional coordinate space has one of the normalized kernels. -/
theorem exists_heckeRowKernel {K : Type*} [Field K] (f : (Fin 2 → K) →ₗ[K] K)
    (hf : f ≠ 0) : ∃ j : Option K, (heckeRowForm K j).ker = f.ker := by
  let a := f (![1, 0] : Fin 2 → K)
  let b := f (![0, 1] : Fin 2 → K)
  have happly (v : Fin 2 → K) : f v = a * v 0 + b * v 1 := by
    have hv : v = v 0 • (![1, 0] : Fin 2 → K) + v 1 • (![0, 1] : Fin 2 → K) := by
      funext i
      fin_cases i <;> simp [Pi.add_apply, smul_eq_mul]
    calc
      f v = f (v 0 • (![1, 0] : Fin 2 → K) + v 1 • (![0, 1] : Fin 2 → K)) := congrArg f hv
      _ = a * v 0 + b * v 1 := by
        rw [map_add, map_smul, map_smul]
        simp only [a, b, smul_eq_mul, mul_comm]
  by_cases ha : a = 0
  · have hb : b ≠ 0 := by
      intro hb
      apply hf
      apply LinearMap.ext
      intro v
      simp [happly, ha, hb]
    have hform : f = b • heckeRowForm K none := by
      apply LinearMap.ext
      intro v
      simp [happly, ha, heckeRowForm, smul_eq_mul]
    exact ⟨none, by rw [hform, LinearMap.ker_smul _ _ hb]⟩
  · have hform : f = a • heckeRowForm K (some (a⁻¹ * b)) := by
      apply LinearMap.ext
      intro v
      change f v = a * (v 0 + (a⁻¹ * b) * v 1)
      rw [happly, mul_add, ← mul_assoc a (a⁻¹ * b) (v 1),
        ← mul_assoc a a⁻¹ b, mul_inv_cancel₀ ha, one_mul]
    exact ⟨some (a⁻¹ * b), by rw [hform, LinearMap.ker_smul _ _ ha]⟩

theorem existsUnique_heckeRowKernel {K : Type*} [Field K] (f : (Fin 2 → K) →ₗ[K] K)
    (hf : f ≠ 0) : ∃! j : Option K, (heckeRowForm K j).ker = f.ker := by
  obtain ⟨j, hj⟩ := exists_heckeRowKernel f hf
  exact ⟨j, hj, fun k hk => heckeRowKernels_injective K (hk.trans hj.symm)⟩

/-- Pullback along an invertible linear map permutes the normalized row kernels. -/
theorem exists_heckeRowKernelPerm {K : Type*} [Field K] [Finite K]
    (e : (Fin 2 → K) ≃ₗ[K] (Fin 2 → K)) :
    ∃ σ : Equiv.Perm (Option K), ∀ j,
      (heckeRowForm K (σ j)).ker = ((heckeRowForm K j).ker).comap e.toLinearMap := by
  classical
  have hnonzero (j : Option K) : (heckeRowForm K j).comp e.toLinearMap ≠ 0 := by
    intro h
    apply heckeRowForm_ne_zero K j
    apply LinearMap.ext
    intro v
    obtain ⟨x, rfl⟩ := e.surjective v
    exact DFunLike.congr_fun h x
  choose σ hσ using fun j => exists_heckeRowKernel _ (hnonzero j)
  simp only [LinearMap.ker_comp] at hσ
  have hinj : Function.Injective σ := by
    intro i j hij
    apply heckeRowKernels_injective K
    apply Submodule.comap_injective_of_surjective (f := e.toLinearMap) e.surjective
    rw [← hσ i, ← hσ j, hij]
  exact ⟨Equiv.ofBijective σ (Finite.injective_iff_bijective.mp hinj), hσ⟩

end PartitionParityOnePrime



namespace PartitionParityOnePrime

open scoped Matrix MatrixGroups

theorem exists_gamma1_mul_eq_of_kernel_le
    (A B : Matrix (Fin 2) (Fin 2) ℤ) (p L : ℕ) (hp : 0 < p)
    (hA : A.det = (p : ℤ)) (hB : B.det = (p : ℤ))
    (hA00 : (A 0 0 : ZMod L) = 1) (hA11 : (A 1 1 : ZMod L) = 1)
    (hA10 : (A 1 0 : ZMod L) = 0)
    (hB00 : (B 0 0 : ZMod L) = 1) (hB11 : (B 1 1 : ZMod L) = 1)
    (hB10 : (B 1 0 : ZMod L) = 0)
    (hker : ∀ v : Fin 2 → ZMod p,
      (Int.castRingHom (ZMod p)).mapMatrix B *ᵥ v = 0 →
      (Int.castRingHom (ZMod p)).mapMatrix A *ᵥ v = 0) :
    ∃ D : SL(2, ℤ), D ∈ CongruenceSubgroup.Gamma1 L ∧ D.val * B = A := by
  have hp0 : (p : ℤ) ≠ 0 := by exact_mod_cast hp.ne'
  have hBmod : (B.det : ZMod p) = 0 := by
    rw [hB, Int.cast_natCast, ZMod.natCast_self]
  let D : Matrix (Fin 2) (Fin 2) ℤ := Matrix.of fun i j => (A * B.adjugate) i j / (p : ℤ)
  have hD : (p : ℤ) • D = A * B.adjugate := by
    ext i j
    change (p : ℤ) * ((A * B.adjugate) i j / (p : ℤ)) = (A * B.adjugate) i j
    exact Int.mul_ediv_cancel' (dvd_mul_adjugate_of_kernel_le A B p hBmod hker i j)
  have hsmul : (p : ℤ) • (D * B) = (p : ℤ) • A := by
    rw [← Matrix.smul_mul, hD, Matrix.mul_assoc, Matrix.adjugate_mul, hB,
      Matrix.mul_smul, mul_one]
  have hmul : D * B = A := by
    ext i j
    apply mul_left_cancel₀ hp0
    exact congrArg (fun M : Matrix (Fin 2) (Fin 2) ℤ => M i j) hsmul
  have hdetD : D.det = 1 := by
    apply mul_right_cancel₀ hp0
    calc
      D.det * (p : ℤ) = D.det * B.det := by rw [hB]
      _ = (D * B).det := (Matrix.det_mul D B).symm
      _ = (1 : ℤ) * p := by rw [hmul, hA, one_mul]
  have hentry (i j : Fin 2) :
      (D i 0 : ZMod L) * (B 0 j : ZMod L) + (D i 1 : ZMod L) * (B 1 j : ZMod L) =
        (A i j : ZMod L) := by
    simpa only [Matrix.mul_apply, Fin.sum_univ_two, Int.cast_add, Int.cast_mul] using
      congrArg (fun M : Matrix (Fin 2) (Fin 2) ℤ => (M i j : ZMod L)) hmul
  have hD00 : (D 0 0 : ZMod L) = 1 := by
    simpa [hA00, hB00, hB10] using hentry 0 0
  have hD10 : (D 1 0 : ZMod L) = 0 := by
    simpa [hA10, hB00, hB10] using hentry 1 0
  have hD11 : (D 1 1 : ZMod L) = 1 := by
    simpa [hA11, hB11, hD10] using hentry 1 1
  let S : SL(2, ℤ) := ⟨D, hdetD⟩
  exact ⟨S, (CongruenceSubgroup.Gamma1_mem L S).mpr ⟨hD00, hD11, hD10⟩, hmul⟩

end PartitionParityOnePrime



namespace PartitionParityOnePrime

/-- The geometric sum over a primitive root retains exactly the multiples of its order. -/
theorem sum_pow_primitive_root {ζ : ℂ} {p : ℕ} (hζ : IsPrimitiveRoot ζ p) (m : ℕ) :
    (∑ j ∈ Finset.range p, (ζ ^ m) ^ j) = if p ∣ m then (p : ℂ) else 0 := by
  by_cases hm : p ∣ m
  · rw [if_pos hm, (hζ.pow_eq_one_iff_dvd m).mpr hm]
    simp
  · have hne : ζ ^ m ≠ 1 := fun heq => hm ((hζ.pow_eq_one_iff_dvd m).mp heq)
    rw [if_neg hm, geom_sum_eq hne, ← pow_mul, mul_comm m p, pow_mul, hζ.pow_eq_one]
    simp

theorem sum_exp_hecke_root (p m : ℕ) (hp : 0 < p) :
    (∑ j ∈ Finset.range p, Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (m * j) / p)) =
      if p ∣ m then (p : ℂ) else 0 := by
  rw [← sum_pow_primitive_root (Complex.isPrimitiveRoot_exp p hp.ne') m]
  apply Finset.sum_congr rfl
  intro j _
  rw [← pow_mul, ← Complex.exp_nat_mul, Nat.cast_mul]
  congr 1
  ring

/-- Averaging a convergent power series at the rotations of `q` retains only the
coefficients with indices divisible by `p`. -/
theorem hasSum_root_average (p : ℕ) (hp : 0 < p) {ζ q : ℂ}
    (hζ : IsPrimitiveRoot ζ p) {b v : ℕ → ℂ}
    (h : ∀ j ∈ Finset.range p, HasSum (fun m => b m * (q * ζ ^ j) ^ m) (v j)) :
    HasSum (fun n => b (p * n) * (q ^ p) ^ n)
      ((p : ℂ)⁻¹ * ∑ j ∈ Finset.range p, v j) := by
  have hs := (hasSum_sum h).mul_left (p : ℂ)⁻¹
  let g : ℕ → ℂ := fun m => b m * q ^ m
  have hfilter : HasSum ({m : ℕ | p ∣ m}.indicator g)
      ((p : ℂ)⁻¹ * ∑ j ∈ Finset.range p, v j) := by
    refine hs.congr_fun fun m => ?_
    symm
    calc
      (p : ℂ)⁻¹ * ∑ j ∈ Finset.range p, b m * (q * ζ ^ j) ^ m =
          (p : ℂ)⁻¹ * (b m * q ^ m * ∑ j ∈ Finset.range p, (ζ ^ m) ^ j) := by
        rw [Finset.mul_sum (Finset.range p) (fun j => (ζ ^ m) ^ j) (b m * q ^ m)]
        congr 1
        apply Finset.sum_congr rfl
        intro j _
        rw [mul_pow, mul_assoc, ← pow_mul, mul_comm j m, pow_mul]
      _ = {m : ℕ | p ∣ m}.indicator g m := by
        rw [sum_pow_primitive_root hζ m]
        by_cases hm : p ∣ m
        · rw [if_pos hm, Set.indicator_of_mem (s := {m : ℕ | p ∣ m}) hm]
          rw [mul_comm (b m * q ^ m), ← mul_assoc, inv_mul_cancel₀ (Nat.cast_ne_zero.mpr hp.ne'),
            one_mul]
        · simp [hm, Set.indicator]
  have hinj : Function.Injective (fun n : ℕ => p * n) :=
    fun _ _ heq => Nat.eq_of_mul_eq_mul_left hp heq
  have hset : Set.range (fun n : ℕ => p * n) = {m : ℕ | p ∣ m} := by
    ext m
    exact exists_congr fun n => eq_comm
  rw [← hset] at hfilter
  have hsub := hasSum_subtype_iff_indicator.mpr hfilter
  simpa [Function.comp_def, g, pow_mul] using hinj.hasSum_range_iff.mp hsub

/-- The Fourier expansion of the normalized average of the `p` translates
`(z + j) / p`, the first summand of the prime Hecke action. -/
theorem hasSum_hecke_average (p : ℕ) (hp : 0 < p) (z : ℂ) {b v : ℕ → ℂ}
    (h : ∀ j ∈ Finset.range p,
      HasSum (fun m => b m * Complex.exp (2 * (Real.pi : ℂ) * Complex.I * ((z + j) / p)) ^ m)
        (v j)) :
    HasSum (fun n => b (p * n) * Complex.exp (2 * (Real.pi : ℂ) * Complex.I * z) ^ n)
      ((p : ℂ)⁻¹ * ∑ j ∈ Finset.range p, v j) := by
  let q : ℂ := Complex.exp (2 * (Real.pi : ℂ) * Complex.I * z / p)
  let ζ : ℂ := Complex.exp (2 * (Real.pi : ℂ) * Complex.I / p)
  have hshift (j : ℕ) :
      q * ζ ^ j = Complex.exp (2 * (Real.pi : ℂ) * Complex.I * ((z + j) / p)) := by
    dsimp only [q, ζ]
    rw [← Complex.exp_nat_mul, ← Complex.exp_add]
    congr 1
    ring
  have hpower : q ^ p = Complex.exp (2 * (Real.pi : ℂ) * Complex.I * z) := by
    dsimp only [q]
    rw [← Complex.exp_nat_mul]
    congr 1
    field_simp [show (p : ℂ) ≠ 0 from Nat.cast_ne_zero.mpr hp.ne']
  have hζ : IsPrimitiveRoot ζ p := Complex.isPrimitiveRoot_exp p hp.ne'
  have hsum := hasSum_root_average p hp (q := q) hζ fun j hj => by rw [hshift]; exact h j hj
  simpa only [hpower] using hsum

end PartitionParityOnePrime


namespace PartitionParityOnePrime

open UpperHalfPlane
open scoped Matrix MatrixGroups ModularForm

/-- The determinant-`p` matrix sending `z` to `(z + j) / p`. -/
noncomputable def heckeAverageMatrix (p : ℕ) (hp : 0 < p) (j : ℕ) : GL (Fin 2) ℚ :=
  Matrix.GeneralLinearGroup.mkOfDetNeZero !![1, j; 0, p] (by
    simpa [Matrix.det_fin_two_of] using (Nat.cast_ne_zero.mpr hp.ne' : (p : ℚ) ≠ 0))

/-- The determinant-`p` matrix sending `z` to `p * z`. -/
noncomputable def heckeDilationMatrix (p : ℕ) (hp : 0 < p) : GL (Fin 2) ℚ :=
  Matrix.GeneralLinearGroup.mkOfDetNeZero !![p, 0; 0, 1] (by
    simpa [Matrix.det_fin_two_of] using (Nat.cast_ne_zero.mpr hp.ne' : (p : ℚ) ≠ 0))

/-- The `p + 1` representatives in the prime Hecke sum. -/
noncomputable def heckeMatrix (p : ℕ) (hp : 0 < p) : Option (Fin p) → GL (Fin 2) ℚ
  | none => heckeDilationMatrix p hp
  | some j => heckeAverageMatrix p hp j.val

@[simp] theorem heckeAverageMatrix_val (p : ℕ) (hp : 0 < p) (j : ℕ) :
    (heckeAverageMatrix p hp j : Matrix (Fin 2) (Fin 2) ℚ) = !![1, (j : ℚ); 0, (p : ℚ)] := rfl

@[simp] theorem heckeDilationMatrix_val (p : ℕ) (hp : 0 < p) :
    (heckeDilationMatrix p hp : Matrix (Fin 2) (Fin 2) ℚ) = !![(p : ℚ), 0; 0, 1] := rfl

@[simp] theorem heckeAverageMatrix_map_val (p : ℕ) (hp : 0 < p) (j : ℕ) :
    ((heckeAverageMatrix p hp j).map (Rat.castHom ℝ) : Matrix (Fin 2) (Fin 2) ℝ) =
      !![1, (j : ℝ); 0, (p : ℝ)] := by
  ext i l
  fin_cases i <;> fin_cases l <;> simp

@[simp] theorem heckeDilationMatrix_map_val (p : ℕ) (hp : 0 < p) :
    ((heckeDilationMatrix p hp).map (Rat.castHom ℝ) : Matrix (Fin 2) (Fin 2) ℝ) =
      !![(p : ℝ), 0; 0, 1] := by
  ext i l
  fin_cases i <;> fin_cases l <;> simp

@[simp] theorem heckeAverageMatrix_map_det (p : ℕ) (hp : 0 < p) (j : ℕ) :
    ((heckeAverageMatrix p hp j).map (Rat.castHom ℝ)).det.val = (p : ℝ) := by
  rw [Matrix.GeneralLinearGroup.val_det_apply, heckeAverageMatrix_map_val]
  simp [Matrix.det_fin_two_of]

@[simp] theorem heckeDilationMatrix_map_det (p : ℕ) (hp : 0 < p) :
    ((heckeDilationMatrix p hp).map (Rat.castHom ℝ)).det.val = (p : ℝ) := by
  rw [Matrix.GeneralLinearGroup.val_det_apply, heckeDilationMatrix_map_val]
  simp [Matrix.det_fin_two_of]

theorem heckeAverageMatrix_smul_coe (p : ℕ) (hp : 0 < p) (j : ℕ) (z : ℍ) :
    (((heckeAverageMatrix p hp j).map (Rat.castHom ℝ) • z : ℍ) : ℂ) = (z + j) / p := by
  have hdet : 0 < ((heckeAverageMatrix p hp j).map (Rat.castHom ℝ)).det.val := by
    rw [heckeAverageMatrix_map_det]
    exact Nat.cast_pos.mpr hp
  rw [UpperHalfPlane.coe_smul_of_det_pos hdet]
  simp [UpperHalfPlane.num, UpperHalfPlane.denom]

theorem heckeDilationMatrix_smul_coe (p : ℕ) (hp : 0 < p) (z : ℍ) :
    (((heckeDilationMatrix p hp).map (Rat.castHom ℝ) • z : ℍ) : ℂ) = p * z := by
  have hdet : 0 < ((heckeDilationMatrix p hp).map (Rat.castHom ℝ)).det.val := by
    rw [heckeDilationMatrix_map_det]
    exact Nat.cast_pos.mpr hp
  rw [UpperHalfPlane.coe_smul_of_det_pos hdet]
  simp [UpperHalfPlane.num, UpperHalfPlane.denom]

theorem slash_heckeAverageMatrix (p : ℕ) (hp : 0 < p) (j : ℕ) (k : ℤ)
    (f : ℍ → ℂ) (z : ℍ) :
    (f ∣[k] (heckeAverageMatrix p hp j).map (Rat.castHom ℝ)) z =
      (p : ℂ)⁻¹ * f ((heckeAverageMatrix p hp j).map (Rat.castHom ℝ) • z) := by
  have hpr : 0 < (p : ℝ) := Nat.cast_pos.mpr hp
  have hpc : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne'
  have hpow : (p : ℂ) ^ (k - 1) * (p : ℂ) ^ (-k) = (p : ℂ)⁻¹ := by
    rw [← zpow_add₀ hpc, show k - 1 + -k = -1 by omega, zpow_neg_one]
  have hdet : 0 < ((heckeAverageMatrix p hp j).map (Rat.castHom ℝ)).det.val := by
    rw [heckeAverageMatrix_map_det]
    exact hpr
  have hdenom : UpperHalfPlane.denom ((heckeAverageMatrix p hp j).map (Rat.castHom ℝ)) z =
      (p : ℂ) := by simp [UpperHalfPlane.denom]
  rw [ModularForm.slash_apply, UpperHalfPlane.σ, if_pos hdet, ContinuousAlgEquiv.refl_apply,
    heckeAverageMatrix_map_det, abs_of_pos hpr, hdenom]
  simp only [Complex.ofReal_natCast, mul_assoc, hpow]
  exact mul_comm _ _

theorem slash_heckeDilationMatrix (p : ℕ) (hp : 0 < p) (k : ℤ)
    (f : ℍ → ℂ) (z : ℍ) :
    (f ∣[k] (heckeDilationMatrix p hp).map (Rat.castHom ℝ)) z =
      (p : ℂ) ^ (k - 1) * f ((heckeDilationMatrix p hp).map (Rat.castHom ℝ) • z) := by
  have hpr : 0 < (p : ℝ) := Nat.cast_pos.mpr hp
  have hdet : 0 < ((heckeDilationMatrix p hp).map (Rat.castHom ℝ)).det.val := by
    rw [heckeDilationMatrix_map_det]
    exact hpr
  have hdenom : UpperHalfPlane.denom ((heckeDilationMatrix p hp).map (Rat.castHom ℝ)) z = 1 := by
    simp [UpperHalfPlane.denom]
  rw [ModularForm.slash_apply, UpperHalfPlane.σ, if_pos hdet, ContinuousAlgEquiv.refl_apply,
    heckeDilationMatrix_map_det, abs_of_pos hpr, hdenom]
  simp only [Complex.ofReal_natCast, one_zpow, mul_one]
  exact mul_comm _ _

/-- The slash sum separates into the normalized average and the dilation term. -/
theorem sum_slash_heckeMatrix (p : ℕ) (hp : 0 < p) (k : ℤ) (f : ℍ → ℂ) (z : ℍ) :
    (∑ i : Option (Fin p), (f ∣[k] (heckeMatrix p hp i).map (Rat.castHom ℝ)) z) =
      (p : ℂ)⁻¹ * (∑ j ∈ Finset.range p, f ((heckeAverageMatrix p hp j).map (Rat.castHom ℝ) • z)) +
        (p : ℂ) ^ (k - 1) * f ((heckeDilationMatrix p hp).map (Rat.castHom ℝ) • z) := by
  rw [Fintype.sum_option, add_comm]
  simp only [heckeMatrix, slash_heckeAverageMatrix, slash_heckeDilationMatrix, ← Finset.mul_sum]
  rw [Fin.sum_univ_eq_sum_range
    (fun j : ℕ => f ((heckeAverageMatrix p hp j).map (Rat.castHom ℝ) • z)) p]

/-- Reindexing the expansion evaluated at `q ^ p` gives the dilation coefficients. -/
theorem hasSum_hecke_dilation (p : ℕ) (hp : 0 < p) {b : ℕ → ℂ} {q v : ℂ}
    (h : HasSum (fun n => b n * (q ^ p) ^ n) v) :
    HasSum (fun m => (if p ∣ m then b (m / p) else 0) * q ^ m) v := by
  have hinj : Function.Injective (fun n : ℕ => p * n) :=
    fun _ _ heq => Nat.eq_of_mul_eq_mul_left hp heq
  have hext : HasSum (Function.extend (fun n : ℕ => p * n) (fun n => b n * q ^ (p * n)) 0) v :=
    (hasSum_extend_zero hinj).mpr (by simpa only [pow_mul] using h)
  refine hext.congr_fun fun m => ?_
  by_cases hm : p ∣ m
  · obtain ⟨n, rfl⟩ := hm
    rw [if_pos (dvd_mul_right p n), Nat.mul_div_cancel_left n hp]
    exact (hinj.extend_apply (fun i => b i * q ^ (p * i)) (0 : ℕ → ℂ) n).symm
  · simp only [if_neg hm, zero_mul]
    exact (Function.extend_apply' (f := fun i : ℕ => p * i) (fun i => b i * q ^ (p * i))
      (0 : ℕ → ℂ) m fun ⟨n, hn⟩ => hm ⟨n, hn.symm⟩).symm

end PartitionParityOnePrime

namespace PartitionParityOnePrime

open Matrix Matrix.SpecialLinearGroup CongruenceSubgroup
open scoped MatrixGroups

private def intHeckeMatrix (p : ℕ) : Option (Fin p) → Matrix (Fin 2) (Fin 2) ℤ
  | none => !![p, 0; 0, 1]
  | some j => !![1, j.val; 0, p]

private theorem det_intHeckeMatrix (p : ℕ) (j : Option (Fin p)) :
    (intHeckeMatrix p j).det = (p : ℤ) := by
  cases j <;> simp [intHeckeMatrix, Matrix.det_fin_two_of]

private theorem finEquiv_zmod_eq_natCast (p : ℕ) [NeZero p] (j : Fin p) :
    ZMod.finEquiv p j = (j.val : ZMod p) := by
  apply ZMod.val_injective p
  rw [ZMod.val_natCast, Nat.mod_eq_of_lt j.isLt]
  cases p with
  | zero => exact Fin.elim0 j
  | succ n => rfl

private theorem mem_heckeRowKernel_iff (p : ℕ) [Fact p.Prime] (j : Option (Fin p))
    (v : Fin 2 → ZMod p) :
    v ∈ (heckeRowForm (ZMod p) ((Equiv.optionCongr (ZMod.finEquiv p).toEquiv) j)).ker ↔
      (Int.castRingHom (ZMod p)).mapMatrix (intHeckeMatrix p j) *ᵥ v = 0 := by
  rw [LinearMap.mem_ker]
  cases j with
  | none =>
    constructor
    · intro hv
      funext i
      fin_cases i <;> simp [intHeckeMatrix, Matrix.mulVec, dotProduct, Fin.sum_univ_two,
        heckeRowForm] at hv ⊢
      exact hv
    · intro hv
      simpa [intHeckeMatrix, Matrix.mulVec, dotProduct, Fin.sum_univ_two, heckeRowForm]
        using congr_fun hv 1
  | some j =>
    constructor
    · intro hv
      funext i
      fin_cases i <;> simp [intHeckeMatrix, Matrix.mulVec, dotProduct, Fin.sum_univ_two,
        heckeRowForm, finEquiv_zmod_eq_natCast] at hv ⊢
      exact hv
    · intro hv
      simpa [intHeckeMatrix, Matrix.mulVec, dotProduct, Fin.sum_univ_two, heckeRowForm,
        finEquiv_zmod_eq_natCast] using congr_fun hv 0

private theorem map_intHeckeMatrix (p : ℕ) (hp : 0 < p) (j : Option (Fin p)) :
    ((heckeMatrix p hp j).map (Rat.castHom ℝ) : Matrix (Fin 2) (Fin 2) ℝ) =
      (Int.castRingHom ℝ).mapMatrix (intHeckeMatrix p j) := by
  cases j <;> ext i l <;> fin_cases i <;> fin_cases l <;> simp [heckeMatrix, intHeckeMatrix]

/-- Split-prime representatives are permuted by right multiplication, up to left Γ₁ factors. -/
theorem exists_heckeMatrix_perm_gamma1 (p L : ℕ) (hp : p.Prime) (hmod : p ≡ 1 [MOD L])
    (g : GL (Fin 2) ℝ) (hg : g ∈ (↑(Gamma1 L) : Subgroup (GL (Fin 2) ℝ))) :
    ∃ σ : Equiv.Perm (Option (Fin p)), ∀ i, ∃ d ∈ (↑(Gamma1 L) : Subgroup (GL (Fin 2) ℝ)),
      (heckeMatrix p hp.pos i).map (Rat.castHom ℝ) * g =
        d * (heckeMatrix p hp.pos (σ i)).map (Rat.castHom ℝ) := by
  let : Fact p.Prime := ⟨hp⟩
  obtain ⟨γ, hγ, rfl⟩ := hg
  obtain ⟨hγ00, hγ11, hγ10⟩ := (Gamma1_mem L γ).mp hγ
  have hp1 : (p : ZMod L) = 1 := by
    simpa using (ZMod.natCast_eq_natCast_iff p 1 L).mpr hmod
  let e := (Matrix.SpecialLinearGroup.map (Int.castRingHom (ZMod p)) γ).toLin'
  obtain ⟨σ, hσ⟩ := exists_heckeRowKernelPerm e
  let idx := Equiv.optionCongr (ZMod.finEquiv p).toEquiv
  let σ' := idx.trans (σ.trans idx.symm)
  refine ⟨σ', ?_⟩
  intro i
  let A := intHeckeMatrix p i * γ.val
  let B := intHeckeMatrix p (σ' i)
  have hA : A.det = (p : ℤ) := by
    simp [A, Matrix.det_mul, det_intHeckeMatrix, γ.property]
  have hB : B.det = (p : ℤ) := det_intHeckeMatrix _ _
  have hentries (j : Option (Fin p)) : (intHeckeMatrix p j 0 0 : ZMod L) = 1 ∧
      (intHeckeMatrix p j 1 1 : ZMod L) = 1 ∧ (intHeckeMatrix p j 1 0 : ZMod L) = 0 := by
    cases j <;> simp [intHeckeMatrix, hp1]
  obtain ⟨hi00, hi11, hi10⟩ := hentries i
  obtain ⟨hB00, hB11, hB10⟩ := hentries (σ' i)
  have hA00 : (A 0 0 : ZMod L) = 1 := by
    simp only [A, Matrix.mul_apply, Fin.sum_univ_two, Int.cast_add, Int.cast_mul, hi00, hγ00,
      hγ10, mul_zero, mul_one, add_zero]
  have hA11 : (A 1 1 : ZMod L) = 1 := by
    simp only [A, Matrix.mul_apply, Fin.sum_univ_two, Int.cast_add, Int.cast_mul, hi10, hi11, hγ11,
      zero_mul, mul_one, zero_add]
  have hA10 : (A 1 0 : ZMod L) = 0 := by
    simp only [A, Matrix.mul_apply, Fin.sum_univ_two, Int.cast_add, Int.cast_mul, hi10, hγ10,
      zero_mul, mul_zero, add_zero]
  have hker (v : Fin 2 → ZMod p)
      (hv : (Int.castRingHom (ZMod p)).mapMatrix B *ᵥ v = 0) :
      (Int.castRingHom (ZMod p)).mapMatrix A *ᵥ v = 0 := by
    have hmem := (mem_heckeRowKernel_iff p (σ' i) v).2 hv
    have heq : idx (σ' i) = σ (idx i) := by simp [σ']
    change v ∈ (heckeRowForm (ZMod p) (idx (σ' i))).ker at hmem
    rw [heq, hσ] at hmem
    have hright := (mem_heckeRowKernel_iff p i (e v)).1 hmem
    change (Int.castRingHom (ZMod p)).mapMatrix (intHeckeMatrix p i) *ᵥ
      ((Int.castRingHom (ZMod p)).mapMatrix γ.val *ᵥ v) = 0 at hright
    rw [Matrix.mulVec_mulVec, ← map_mul] at hright
    exact hright
  obtain ⟨d, hd, hmul⟩ :=
    exists_gamma1_mul_eq_of_kernel_le A B p L hp.pos hA hB hA00 hA11 hA10 hB00 hB11 hB10 hker
  refine ⟨d.mapGL ℝ, ⟨d, hd, rfl⟩, Units.ext ?_⟩
  have hreal := congrArg ((Int.castRingHom ℝ).mapMatrix) hmul.symm
  simp only [Units.val_mul, map_intHeckeMatrix, mapGL_coe_matrix, map_apply_coe]
  change (Int.castRingHom ℝ).mapMatrix (intHeckeMatrix p i) *
    (Int.castRingHom ℝ).mapMatrix γ.val =
      (Int.castRingHom ℝ).mapMatrix d.val * (Int.castRingHom ℝ).mapMatrix B
  simpa only [A, map_mul] using hreal

end PartitionParityOnePrime


open Filter UpperHalfPlane
open scoped Manifold ModularForm Pointwise

namespace PartitionParityOnePrime

/-- A permuted sum of rational translates of a cusp form is again a cusp form. -/
noncomputable def cuspTranslateSum {ι : Type} [Fintype ι]
    {Γ : Subgroup (GL (Fin 2) ℝ)} [Γ.IsArithmetic] {k : ℤ}
    (f : CuspForm Γ k) (s : ι → GL (Fin 2) ℚ)
    (hperm : ∀ g ∈ Γ, ∃ σ : Equiv.Perm ι, ∀ i, ∃ d ∈ Γ,
      (s i).map (Rat.castHom ℝ) * g = d * (s (σ i)).map (Rat.castHom ℝ)) :
    CuspForm Γ k where
  toFun := ∑ i, (f : ℍ → ℂ) ∣[k] (s i).map (Rat.castHom ℝ)
  slash_action_eq' g hg := by
    obtain ⟨σ, hσ⟩ := hperm g hg
    rw [SlashAction.sum_slash]
    calc
      _ = ∑ i, (f : ℍ → ℂ) ∣[k] (s (σ i)).map (Rat.castHom ℝ) := by
        apply Finset.sum_congr rfl
        intro i _
        obtain ⟨d, hd, heq⟩ := hσ i
        rw [← SlashAction.slash_mul, heq, SlashAction.slash_mul,
          SlashInvariantFormClass.slash_action_eq f d hd]
      _ = _ := Equiv.sum_comp σ (fun i => (f : ℍ → ℂ) ∣[k] (s i).map (Rat.castHom ℝ))
  holo' := by
    change MDiff (∑ i, (f : ℍ → ℂ) ∣[k] (s i).map (Rat.castHom ℝ))
    refine MDifferentiable.sum (f := fun i => (f : ℍ → ℂ) ∣[k] (s i).map (Rat.castHom ℝ)) ?_
    intro i _
    exact (CuspFormClass.holo f).slash k ((s i).map (Rat.castHom ℝ))
  zero_at_cusps' hc g hg := by
    rw [SlashAction.sum_slash, IsZeroAtImInfty, Filter.ZeroAtFilter, Finset.sum_fn]
    rw [show (0 : ℂ) = ∑ _ : ι, 0 by simp]
    refine tendsto_finsetSum _ (fun i _ => ?_)
    have harith : (ConjAct.toConjAct ((s i).map (Rat.castHom ℝ))⁻¹ • Γ).IsArithmetic := by
      simpa using Subgroup.IsArithmetic.conj Γ (s i)⁻¹
    have hc' : IsCusp _ (ConjAct.toConjAct ((s i).map (Rat.castHom ℝ))⁻¹ • Γ) :=
      ((Subgroup.IsArithmetic.isCusp_iff_isCusp_SL2Z _).2
        ((Subgroup.IsArithmetic.isCusp_iff_isCusp_SL2Z Γ).1 hc))
    exact (CuspForm.translate f ((s i).map (Rat.castHom ℝ))).zero_at_cusps' hc' g hg

end PartitionParityOnePrime


namespace PartitionParityOnePrime

open Function UpperHalfPlane
open scoped MatrixGroups ModularForm

/-- The prime Hecke slash sum has the usual coefficient formula when the
representatives are permuted modulo left translation by the group. -/
theorem hecke_coefficients_of_permutation {Γ : Subgroup (GL (Fin 2) ℝ)} [Γ.IsArithmetic]
    {k : ℤ} (f : CuspForm Γ k) (hOne : (1 : ℝ) ∈ Γ.strictPeriods) (p : ℕ) (hp : 0 < p)
    (hperm : ∀ a ∈ Γ, ∃ σ : Equiv.Perm (Option (Fin p)), ∀ i, ∃ d ∈ Γ,
      (heckeMatrix p hp i).map (Rat.castHom ℝ) * a =
        d * (heckeMatrix p hp (σ i)).map (Rat.castHom ℝ)) :
    ∃ g : CuspForm Γ k, ∀ n : ℕ,
      (qExpansion 1 g).coeff n = (qExpansion 1 f).coeff (p * n) +
        if p ∣ n then (p : ℂ) ^ (k - 1) * (qExpansion 1 f).coeff (n / p) else 0 := by
  let b : ℕ → ℂ := fun n => (qExpansion 1 f).coeff n
  let g := cuspTranslateSum f (heckeMatrix p hp) hperm
  refine ⟨g, fun n => ?_⟩
  symm
  apply ModularFormClass.qExpansion_coeff_unique zero_lt_one hOne (f := g) _ n
  intro z
  let q := Periodic.qParam 1 (z : ℂ)
  let averagePoint (j : ℕ) := (heckeAverageMatrix p hp j).map (Rat.castHom ℝ) • z
  let dilationPoint := (heckeDilationMatrix p hp).map (Rat.castHom ℝ) • z
  let w : ℂ := (p : ℂ) ^ (k - 1)
  have havg : HasSum (fun m => b (p * m) * q ^ m)
      ((p : ℂ)⁻¹ * ∑ j ∈ Finset.range p, f (averagePoint j)) := by
    have hs := hasSum_hecke_average p hp (z : ℂ) (b := b)
      (v := fun j => f (averagePoint j)) fun j _ => by
        simpa only [averagePoint, b, Periodic.qParam, Complex.ofReal_one, div_one,
          heckeAverageMatrix_smul_coe] using
          ModularForm.hasSum_qExpansion f zero_lt_one hOne (averagePoint j)
    simpa only [q, Periodic.qParam, Complex.ofReal_one, div_one] using hs
  have hq : Periodic.qParam 1 (dilationPoint : ℂ) = q ^ p := by
    simp only [dilationPoint, q, Periodic.qParam, Complex.ofReal_one, div_one,
      heckeDilationMatrix_smul_coe, ← Complex.exp_nat_mul]
    congr 1
    ring
  have hraw : HasSum (fun m => b m * (q ^ p) ^ m) (f dilationPoint) := by
    simpa only [b, hq] using ModularForm.hasSum_qExpansion f zero_lt_one hOne dilationPoint
  have hdil := (hasSum_hecke_dilation p hp hraw).mul_left w
  have hg : g z = (∑ i : Option (Fin p), (f : ℍ → ℂ) ∣[k]
      (heckeMatrix p hp i).map (Rat.castHom ℝ)) z := rfl
  rw [hg, Finset.sum_apply, sum_slash_heckeMatrix]
  refine (havg.add hdil).congr_fun fun m => ?_
  simp only [smul_eq_mul]
  change (b (p * m) + (if p ∣ m then w * b (m / p) else 0)) * q ^ m =
    b (p * m) * q ^ m + w * ((if p ∣ m then b (m / p) else 0) * q ^ m)
  by_cases hm : p ∣ m <;> simp [hm, add_mul, mul_assoc]

end PartitionParityOnePrime


open UpperHalfPlane

namespace PartitionParityOnePrime

theorem cusp_eq_zero_of_nonpos_weight {Γ : Subgroup (GL (Fin 2) ℝ)}
    [Γ.IsArithmetic] [Γ.HasDetOne] (hperiod : (1 : ℝ) ∈ Γ.strictPeriods)
    {k : ℤ} (hk : k ≤ 0) (f : CuspForm Γ k) : f = 0 := by
  obtain hneg | rfl := lt_or_eq_of_le hk
  · apply CuspForm.toModularFormₗ_injective
    rw [map_zero]
    exact ModularForm.isZero_of_neg_weight hneg _
  obtain ⟨c, hc⟩ := ModularForm.eq_const_of_weight_zero (CuspForm.toModularFormₗ f)
  change (f : ℍ → ℂ) = Function.const ℍ c at hc
  have hsc : (f : ℍ → ℂ) = c • (1 : ModularForm Γ 0) := by
    rw [hc]
    ext z
    simp
  have hcoeff := CuspFormClass.qExpansion_coeff_zero f zero_lt_one hperiod
  have hc0 : c = 0 := by
    rw [hsc, ModularForm.qExpansion_smul zero_lt_one hperiod c (1 : ModularForm Γ 0),
      ModularForm.qExpansion_one, PowerSeries.coeff_smul] at hcoeff
    simpa using hcoeff
  apply DFunLike.coe_injective
  simp [hc, hc0]

theorem exists_odd_hecke_weight (p : ℕ) (hp : p.Prime) (hgt : 2 < p)
    (k : ℤ) (hk : 1 ≤ k) : ∃ w : ℤ, (w : ZMod 2) = 1 ∧ (w : ℂ) = (p : ℂ) ^ (k - 1) := by
  have hnonneg : 0 ≤ k - 1 := sub_nonneg.mpr hk
  have hcast : ((k - 1).toNat : ℤ) = k - 1 := Int.toNat_of_nonneg hnonneg
  refine ⟨(p : ℤ) ^ (k - 1).toNat, ?_, ?_⟩
  · have hodd : Odd p := hp.odd_of_ne_two (ne_of_gt hgt)
    have hp1 : (p : ZMod 2) = 1 := hodd.natCast_zmod_two
    simp [hp1]
  · rw [Int.cast_pow, Int.cast_natCast]
    calc
      (p : ℂ) ^ (k - 1).toNat = (p : ℂ) ^ ((k - 1).toNat : ℤ) := (zpow_natCast _ _).symm
      _ = (p : ℂ) ^ (k - 1) := by rw [hcast]

end PartitionParityOnePrime

namespace PartitionParityOnePrime

open UpperHalfPlane CongruenceSubgroup

theorem gamma1_has_odd_hecke_action (L : ℕ) (k : ℤ) (p : ℕ)
    (hL : 0 < L) (hp : p.Prime) (hgt : 2 < p) (hmod : p ≡ 1 [MOD L]) :
    ∃ w : ℤ, (w : ZMod 2) = 1 ∧
      ∀ f, ∃ g, gamma1Coefficients L k g =
        weightedHecke p (w : ℂ) (gamma1Coefficients L k f) := by
  let : NeZero L := ⟨hL.ne'⟩
  have hperiod : (1 : ℝ) ∈ (↑(Gamma1 L) : Subgroup (GL (Fin 2) ℝ)).strictPeriods := by simp
  by_cases hk : 1 ≤ k
  · obtain ⟨w, hodd, hcast⟩ := exists_odd_hecke_weight p hp hgt k hk
    refine ⟨w, hodd, fun f => ?_⟩
    obtain ⟨g, hg⟩ := hecke_coefficients_of_permutation f hperiod p hp.pos
      (exists_heckeMatrix_perm_gamma1 p L hp hmod)
    refine ⟨g, funext fun m => ?_⟩
    change (qExpansion 1 g).coeff m =
      weightedHecke p (w : ℂ) (fun n => (qExpansion 1 f).coeff n) m
    rw [hcast]
    exact hg m
  · refine ⟨1, by norm_num, fun f => ⟨0, ?_⟩⟩
    have hf := cusp_eq_zero_of_nonpos_weight hperiod (show k ≤ 0 by omega) f
    rw [hf, map_zero]
    funext m
    simp [weightedHecke]

theorem ahlgren_even_of_eta_interface (hEta : EtaCoefficientCondition) :
    type_of% @PartitionParity.ahlgren.even :=
  ahlgren_even_of_eta_and_gamma1_prime hEta gamma1_has_odd_hecke_action

end PartitionParityOnePrime


/-
# Step `PartitionParity.ahlgren.even.R1.H2`

Proof of hypothesis `H2` (Ono 1996, Proposition 1; Ahlgren 1999, Lemma 4.2) of
`PartitionParity.ahlgren.even.R1`: for every `0 < t` and `r < t`, we construct `d = 2 ^ (t + 6)`,
`L = 1152 * t`, weight `k = 12 * d`, and the cusp form
`F(τ) = Δ(24 * t * τ) ^ d * (η(24 * τ) / η(48 * τ))` on `Γ₁(L)` with integer `q`-expansion `b`,
and prove that oddness of the odd-square partition convolution at `n ≥ 1` implies
`Odd (b (24 * (r + t * n) - 1))`.

Adapted helper lemmas from merged repository proofs (Apache-2.0):
- `proofs/OeisA179524.conjecture1.lean` (`Gamma02_eq_closure`)
- `proofs/CongruentNumber.Tunnell_even.R1.H1.R1.H1.lean` (`constant_of_pow_24`, `zero_of_pow_24`,
  `taylor_of_convergent_polynomials`)
- `proofs/PartitionParity.bellaiche_nicolas.even.R2.H1.lean` (`jacobi_cube_fin_int`)
- `proofs/PartitionParity.bellaiche_nicolas.odd_explicit.R1.H2.R1.H1.lean` and
  `proofs/PartitionParity.kolberg.lean` by @LordMike (`partPS_mul_pentagonal`, `char_two_expand`)
Credit: @gdyan2022
-/





namespace AhlgrenEvenH2

open Complex UpperHalfPlane Matrix MatrixGroups ModularForm Filter
open Matrix.GeneralLinearGroup
open scoped Manifold Topology Real

/- ### Part 1: Dilations in GL(2, ℝ) and Δ(M * τ) invariance on Γ₀(M) -/

def dilR (M : ℕ) (hM : 0 < M) : GL (Fin 2) ℝ :=
  mkOfDetNeZero !![(M : ℝ), 0; 0, 1] (by simp [Matrix.det_fin_two, hM.ne'])

lemma val_dilR (M : ℕ) (hM : 0 < M) :
    ((dilR M hM : GL (Fin 2) ℝ) : Matrix (Fin 2) (Fin 2) ℝ) = !![(M : ℝ), 0; 0, 1] := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [dilR, mkOfDetNeZero]

lemma det_dilR (M : ℕ) (hM : 0 < M) : (dilR M hM).det.val = (M : ℝ) := by
  rw [val_det_apply, val_dilR, Matrix.det_fin_two]; simp

lemma det_dilR_pos (M : ℕ) (hM : 0 < M) : 0 < (dilR M hM).det.val := by
  rw [det_dilR]; exact_mod_cast hM

@[simp] lemma coe_dilR_smul (M : ℕ) (hM : 0 < M) (τ : ℍ) :
    ((dilR M hM • τ : ℍ) : ℂ) = (M : ℂ) * (τ : ℂ) := by
  rw [UpperHalfPlane.coe_smul_of_det_pos (det_dilR_pos M hM), num, denom, val_dilR]
  simp

def conjDilGamma0 (M : ℕ) (γ : SL(2, ℤ)) (hM : (M : ℤ) ∣ γ 1 0) : SL(2, ℤ) :=
  ⟨!![γ 0 0, (M : ℤ) * γ 0 1; γ 1 0 / (M : ℤ), γ 1 1], by
    rw [Matrix.det_fin_two_of]
    have hdet : γ 0 0 * γ 1 1 - γ 0 1 * γ 1 0 = 1 := by
      have h := γ.2; rwa [Matrix.det_fin_two] at h
    have hc : (M : ℤ) * (γ 1 0 / (M : ℤ)) = γ 1 0 := Int.mul_ediv_cancel' hM
    calc γ 0 0 * γ 1 1 - (M : ℤ) * γ 0 1 * (γ 1 0 / (M : ℤ))
        = γ 0 0 * γ 1 1 - γ 0 1 * ((M : ℤ) * (γ 1 0 / (M : ℤ))) := by ring
      _ = 1 := by rw [hc, hdet]⟩

@[simp] lemma mapGL_val_apply (g : SL(2, ℤ)) (i j : Fin 2) :
    (Matrix.SpecialLinearGroup.mapGL ℝ g).1 i j = (g i j : ℝ) := by
  simp [Matrix.SpecialLinearGroup.mapGL_coe_matrix, Matrix.SpecialLinearGroup.map_apply_coe]

lemma sigma_eq_self_of_det_pos (g : GL (Fin 2) ℝ) (hg : 0 < g.det.val) (w : ℂ) :
    UpperHalfPlane.σ g w = w := by
  simp only [UpperHalfPlane.σ, if_pos hg, ContinuousAlgEquiv.refl_apply]

lemma dilR_mul_mapGL (M : ℕ) (hM : 0 < M) (γ : SL(2, ℤ)) (hdvd : (M : ℤ) ∣ γ 1 0) :
    dilR M hM * Matrix.SpecialLinearGroup.mapGL ℝ γ =
      Matrix.SpecialLinearGroup.mapGL ℝ (conjDilGamma0 M γ hdvd) * dilR M hM := by
  have hc : (M : ℤ) * (γ 1 0 / (M : ℤ)) = γ 1 0 := Int.mul_ediv_cancel' hdvd
  have hcR : (M : ℝ) * ((γ 1 0 / (M : ℤ) : ℤ) : ℝ) = (γ 1 0 : ℝ) := by exact_mod_cast hc
  apply Units.ext
  ext i j
  change ((dilR M hM).1 * (Matrix.SpecialLinearGroup.mapGL ℝ γ).1) i j =
    ((Matrix.SpecialLinearGroup.mapGL ℝ (conjDilGamma0 M γ hdvd)).1 * (dilR M hM).1) i j
  simp only [Matrix.mul_apply, Fin.sum_univ_two, mapGL_val_apply]
  rw [val_dilR]
  fin_cases i <;> fin_cases j <;> simp [conjDilGamma0]
  · ring
  · linear_combination -hcR

lemma dilR_smul_SL (M : ℕ) (hM : 0 < M) (γ : SL(2, ℤ)) (hdvd : (M : ℤ) ∣ γ 1 0) (τ : ℍ) :
    dilR M hM • (γ • τ) = conjDilGamma0 M γ hdvd • (dilR M hM • τ) := by
  change dilR M hM • (Matrix.SpecialLinearGroup.mapGL ℝ γ • τ) =
    Matrix.SpecialLinearGroup.mapGL ℝ (conjDilGamma0 M γ hdvd) • (dilR M hM • τ)
  rw [← mul_smul, dilR_mul_mapGL M hM γ hdvd, mul_smul]

def deltaDil (M : ℕ) (hM : 0 < M) (τ : ℍ) : ℂ :=
  ModularForm.discriminant (dilR M hM • τ)

lemma real_smul_slash (c : ℝ) (k : ℤ) (g : GL (Fin 2) ℝ) (f : ℍ → ℂ) :
    (c • f) ∣[k] g = c • (f ∣[k] g) := by
  ext τ
  simp only [ModularForm.slash_def, Pi.smul_apply, Complex.real_smul, map_mul,
    UpperHalfPlane.σ_ofReal]
  ring

lemma discriminant_slash_dilR (M : ℕ) (hM : 0 < M) :
    (⇑CuspForm.discriminant ∣[(12 : ℤ)] dilR M hM) = ((M : ℝ) ^ 11) • deltaDil M hM := by
  ext τ
  have hden : UpperHalfPlane.denom (dilR M hM) τ = 1 := by
    simp [UpperHalfPlane.denom, val_dilR]
  simp only [ModularForm.slash_def, sigma_eq_self_of_det_pos _ (det_dilR_pos M hM), det_dilR,
    abs_of_pos (by exact_mod_cast hM : (0 : ℝ) < M), Pi.smul_apply, Complex.real_smul,
    CuspForm.coe_discriminant, deltaDil, hden, _root_.one_zpow]
  norm_num
  ring

lemma deltaDil_eq_smul_slash (M : ℕ) (hM : 0 < M) :
    deltaDil M hM = (((M : ℝ) ^ 11)⁻¹) • (⇑CuspForm.discriminant ∣[(12 : ℤ)] dilR M hM) := by
  rw [discriminant_slash_dilR, smul_smul,
    inv_mul_cancel₀ (pow_ne_zero 11 (Nat.cast_ne_zero.mpr hM.ne')), one_smul]

lemma deltaDil_slash_of_dvd (M : ℕ) (hM : 0 < M) (γ : SL(2, ℤ)) (hdvd : (M : ℤ) ∣ γ 1 0) :
    deltaDil M hM ∣[(12 : ℤ)] γ = deltaDil M hM := by
  change deltaDil M hM ∣[(12 : ℤ)] Matrix.SpecialLinearGroup.mapGL ℝ γ = deltaDil M hM
  rw [deltaDil_eq_smul_slash M hM, real_smul_slash, ← SlashAction.slash_mul,
    dilR_mul_mapGL M hM γ hdvd, SlashAction.slash_mul]
  have hinv : ⇑CuspForm.discriminant ∣[(12 : ℤ)]
      Matrix.SpecialLinearGroup.mapGL ℝ (conjDilGamma0 M γ hdvd) = ⇑CuspForm.discriminant :=
    CuspForm.discriminant.slash_action_eq'
      (Matrix.SpecialLinearGroup.mapGL ℝ (conjDilGamma0 M γ hdvd))
      ⟨conjDilGamma0 M γ hdvd, rfl⟩
  rw [hinv]

lemma eta_dil_mdiff (M : ℕ) (hM : 0 < M) :
    MDiff (fun τ : ℍ => ModularForm.eta ((dilR M hM • τ : ℍ) : ℂ)) := by
  rw [UpperHalfPlane.mdifferentiable_iff]
  intro z hz
  have hzM : (M : ℂ) * z ∈ upperHalfPlaneSet := by
    change 0 < ((M : ℂ) * z).im
    have hz0 : 0 < z.im := hz
    simpa [Complex.mul_im] using mul_pos (Nat.cast_pos.mpr hM : 0 < (M : ℝ)) hz0
  exact ((ModularForm.differentiableAt_eta_of_mem_upperHalfPlaneSet hzM).comp z
    (differentiableAt_id.const_mul (M : ℂ))).differentiableWithinAt.congr
    (fun w hw => by simp [ofComplex_apply_of_im_pos hw])
    (by simp [ofComplex_apply_of_im_pos hz])

lemma deltaDil_mdiff (M : ℕ) (hM : 0 < M) : MDiff (deltaDil M hM) := by
  have heq : deltaDil M hM = (fun τ : ℍ => ModularForm.eta ((dilR M hM • τ : ℍ) : ℂ)) ^ 24 := by
    ext τ; simp [deltaDil, ModularForm.discriminant]
  rw [heq]
  exact (eta_dil_mdiff M hM).pow 24

/- ### Part 2: Γ₀(2) generation and 24th-root multiplier of q₀(w) = η(w) / η(2w) -/

def Umat : SL(2, ℤ) := ⟨!![1, 0; 2, 1], by decide⟩

lemma Umat_inv_coe : (Umat⁻¹ : SL(2, ℤ)).1 = !![1, 0; -2, 1] := by
  let Uinv : SL(2, ℤ) := ⟨!![1, 0; -2, 1], by decide⟩
  have hmul : Umat * Uinv = 1 := by
    ext i j; fin_cases i <;> fin_cases j <;> decide
  have hinv : Umat⁻¹ = Uinv := inv_eq_of_mul_eq_one_right hmul
  rw [hinv]

lemma neg_one_mem_Gamma02 : (-1 : SL(2, ℤ)) ∈ CongruenceSubgroup.Gamma0 2 := by
  rw [CongruenceSubgroup.Gamma0_mem]; decide

lemma T_mem_Gamma02 : ModularGroup.T ∈ CongruenceSubgroup.Gamma0 2 := by
  rw [CongruenceSubgroup.Gamma0_mem]; decide

lemma Umat_mem_Gamma02 : Umat ∈ CongruenceSubgroup.Gamma0 2 := by
  rw [CongruenceSubgroup.Gamma0_mem]; decide

-- Adapted from merged proofs/OeisA179524.conjecture1.lean (Apache-2.0)
lemma Gamma02_eq_closure :
    CongruenceSubgroup.Gamma0 2 =
      Subgroup.closure ({(-1 : SL(2, ℤ)), ModularGroup.T, Umat} : Set SL(2, ℤ)) := by
  let H := Subgroup.closure ({(-1 : SL(2, ℤ)), ModularGroup.T, Umat} : Set SL(2, ℤ))
  have hHle : H ≤ CongruenceSubgroup.Gamma0 2 := by
    rw [Subgroup.closure_le]
    intro g hg
    rcases hg with rfl | rfl | rfl
    · exact neg_one_mem_Gamma02
    · exact T_mem_Gamma02
    · exact Umat_mem_Gamma02
  apply le_antisymm _ hHle
  have hTmem : ModularGroup.T ∈ H := Subgroup.subset_closure (by simp)
  have hUmem : Umat ∈ H := Subgroup.subset_closure (by simp)
  have hNegmem : (-1 : SL(2, ℤ)) ∈ H := Subgroup.subset_closure (by simp)
  have key : ∀ n : ℕ, ∀ γ : SL(2, ℤ), γ ∈ CongruenceSubgroup.Gamma0 2 →
      (γ 0 0).natAbs + (γ 1 0).natAbs = n → γ ∈ H := by
    intro n
    induction n using Nat.strong_induction_on with
    | h n ih =>
      intro γ hγ hn
      have hc2 : (2 : ℤ) ∣ γ 1 0 := (ZMod.intCast_zmod_eq_zero_iff_dvd (γ 1 0) 2).mp hγ
      have hdet : γ 0 0 * γ 1 1 - γ 0 1 * γ 1 0 = 1 := by
        have hd := γ.2; rwa [Matrix.det_fin_two] at hd
      by_cases hc0 : γ 1 0 = 0
      · have hmul1 : γ 0 0 * γ 1 1 = 1 := by linear_combination hdet + γ 0 1 * hc0
        rcases Int.mul_eq_one_iff_eq_one_or_neg_one.mp hmul1 with ⟨ha1, hd1⟩ | ⟨ha1, hd1⟩
        · have heq : γ = ModularGroup.T ^ (γ 0 1) := by
            ext i j; fin_cases i <;> fin_cases j <;> simp [ModularGroup.coe_T_zpow, ha1, hd1, hc0]
          rw [heq]; exact Subgroup.zpow_mem _ hTmem _
        · have heq : γ = (-1) * ModularGroup.T ^ (-(γ 0 1)) := by
            ext i j; fin_cases i <;> fin_cases j <;> simp [ModularGroup.coe_T_zpow, ha1, hd1, hc0]
          rw [heq]; exact Subgroup.mul_mem _ hNegmem (Subgroup.zpow_mem _ hTmem _)
      · have ha_odd : ¬ (2 : ℤ) ∣ γ 0 0 := by
          intro ⟨k, hk⟩
          obtain ⟨m, hm⟩ := hc2
          have : 2 * (k * γ 1 1 - γ 0 1 * m) = 1 := by
            linear_combination hdet - γ 1 1 * hk + γ 0 1 * hm
          omega
        have hne_abs : (γ 0 0).natAbs ≠ (γ 1 0).natAbs := by
          intro heq
          obtain ⟨m, hm⟩ := hc2
          have : (2 : ℤ) ∣ γ 0 0 := by
            rcases Int.natAbs_eq_natAbs_iff.mp heq with h1 | h1
            · exact ⟨m, by omega⟩
            · exact ⟨-m, by omega⟩
          exact ha_odd this
        rcases lt_or_gt_of_ne hne_abs with hlt | hgt
        · let s : ℤ := if (0 < γ 0 0 ↔ 0 < γ 1 0) then -1 else 1
          let γ' : SL(2, ℤ) := Umat ^ s * γ
          have hγ' : γ' ∈ CongruenceSubgroup.Gamma0 2 :=
            Subgroup.mul_mem _ (Subgroup.zpow_mem _ Umat_mem_Gamma02 s) hγ
          have hUs : (Umat ^ s : SL(2, ℤ)).1 = !![1, 0; 2 * s, 1] := by
            dsimp [s]
            split_ifs
            · rw [_root_.zpow_neg_one, Umat_inv_coe]; norm_num
            · rw [zpow_one]; rfl
          have ha' : γ' 0 0 = γ 0 0 := by
            change (Umat ^ s * γ).1 0 0 = γ 0 0
            rw [Matrix.SpecialLinearGroup.coe_mul, hUs]
            simp [Matrix.mul_apply, Fin.sum_univ_two]
          have hc' : γ' 1 0 = γ 1 0 + 2 * s * γ 0 0 := by
            change (Umat ^ s * γ).1 1 0 = _
            rw [Matrix.SpecialLinearGroup.coe_mul, hUs]
            simp [Matrix.mul_apply, Fin.sum_univ_two]; ring
          have hdec : (γ' 1 0).natAbs < (γ 1 0).natAbs := by
            rw [hc']; dsimp [s]; split_ifs with hs <;> omega
          have hmem' : γ' ∈ H := ih _ (by omega) γ' hγ' rfl
          have heq : γ = Umat ^ (-s) * γ' := by simp [γ', ← mul_assoc]
          rw [heq]; exact Subgroup.mul_mem _ (Subgroup.zpow_mem _ hUmem _) hmem'
        · let s : ℤ := if (0 < γ 0 0 ↔ 0 < γ 1 0) then -1 else 1
          let γ' : SL(2, ℤ) := ModularGroup.T ^ s * γ
          have hγ' : γ' ∈ CongruenceSubgroup.Gamma0 2 :=
            Subgroup.mul_mem _ (Subgroup.zpow_mem _ T_mem_Gamma02 s) hγ
          have ha' : γ' 0 0 = γ 0 0 + s * γ 1 0 := by
            change (ModularGroup.T ^ s * γ).1 0 0 = _
            rw [Matrix.SpecialLinearGroup.coe_mul, ModularGroup.coe_T_zpow]
            simp [Matrix.mul_apply, Fin.sum_univ_two]
          have hc' : γ' 1 0 = γ 1 0 := by
            change (ModularGroup.T ^ s * γ).1 1 0 = _
            rw [Matrix.SpecialLinearGroup.coe_mul, ModularGroup.coe_T_zpow]
            simp [Matrix.mul_apply, Fin.sum_univ_two]
          have hdec : (γ' 0 0).natAbs < (γ 0 0).natAbs := by
            rw [ha']; dsimp [s]; split_ifs with hs <;> omega
          have hmem' : γ' ∈ H := ih _ (by omega) γ' hγ' rfl
          have heq : γ = ModularGroup.T ^ (-s) * γ' := by simp [γ', ← mul_assoc]
          rw [heq]; exact Subgroup.mul_mem _ (Subgroup.zpow_mem _ hTmem _) hmem'
  intro γ hγ
  exact key _ γ hγ rfl

def q0 (w : ℍ) : ℂ :=
  ModularForm.eta (w : ℂ) / ModularForm.eta ((dilR 2 (by decide) • w : ℍ) : ℂ)

lemma q0_ne_zero (w : ℍ) : q0 w ≠ 0 :=
  div_ne_zero (ModularForm.eta_ne_zero w.2) (ModularForm.eta_ne_zero (dilR 2 (by decide) • w).2)

lemma q0_mdiff : MDiff q0 := by
  have h1 : MDiff (fun w : ℍ => ModularForm.eta (w : ℂ)) := fun w =>
    (ModularForm.differentiableAt_eta_of_mem_upperHalfPlaneSet w.2).mdifferentiableAt.comp w
      (UpperHalfPlane.mdifferentiable_coe w)
  have h2 := eta_dil_mdiff 2 (by decide)
  intro w
  exact (h1 w).div (h2 w) (ModularForm.eta_ne_zero (dilR 2 (by decide) • w).2)

lemma dilR_one_smul (w : ℍ) : dilR 1 (by decide) • w = w := by
  ext; simp

lemma q0_pow_24 (w : ℍ) :
    q0 w ^ 24 = deltaDil 1 (by decide) w / deltaDil 2 (by decide) w := by
  simp [q0, deltaDil, ModularForm.discriminant, div_pow, dilR_one_smul]

lemma q0_pow_24_smul_Gamma02 (γ : SL(2, ℤ)) (hγ : γ ∈ CongruenceSubgroup.Gamma0 2) (w : ℍ) :
    q0 (γ • w) ^ 24 = q0 w ^ 24 := by
  have hc2 : (2 : ℤ) ∣ γ 1 0 := (ZMod.intCast_zmod_eq_zero_iff_dvd (γ 1 0) 2).mp hγ
  have hc1 : ((1 : ℕ) : ℤ) ∣ γ 1 0 := one_dvd _
  have hd1 := congrFun (deltaDil_slash_of_dvd 1 (by decide) γ hc1) w
  have hd2 := congrFun (deltaDil_slash_of_dvd 2 (by decide) γ hc2) w
  rw [SL_slash_apply] at hd1 hd2
  set denTerm : ℂ :=
    UpperHalfPlane.denom (Matrix.SpecialLinearGroup.toGL
      ((Matrix.SpecialLinearGroup.map (Int.castRingHom ℝ)) γ)) w ^ (-12 : ℤ)
  have hden_ne : denTerm ≠ 0 := zpow_ne_zero _ (UpperHalfPlane.denom_ne_zero _ w)
  rw [q0_pow_24, q0_pow_24]
  calc deltaDil 1 (by decide) (γ • w) / deltaDil 2 (by decide) (γ • w)
      = (deltaDil 1 (by decide) (γ • w) * denTerm) /
          (deltaDil 2 (by decide) (γ • w) * denTerm) :=
        (mul_div_mul_right _ _ hden_ne).symm
    _ = deltaDil 1 (by decide) w / deltaDil 2 (by decide) w := by rw [hd1, hd2]

-- Adapted from merged proofs/CongruentNumber.Tunnell_even.R1.H1.R1.H1.lean (Apache-2.0)
lemma constant_of_pow_24 (q : ℍ → ℂ) (hq : Continuous q) (hp : ∀ z, q z ^ 24 = 1)
    (x y : ℍ) : q x = q y := by
  let Z := Polynomial.nthRootsFinset 24 (1 : ℂ)
  apply isPreconnected_univ.constant_of_mapsTo (T := (Z : Set ℂ)) Z.finite_toSet.isDiscrete
    hq.continuousOn _ (Set.mem_univ x) (Set.mem_univ y)
  exact fun z _ => (Polynomial.mem_nthRootsFinset (by decide : 0 < 24) 1).mpr (hp z)

def q0Ratio (γ : CongruenceSubgroup.Gamma0 2) (w : ℍ) : ℂ :=
  q0 (γ.1 • w) / q0 w

lemma q0Ratio_pow_24 (γ : CongruenceSubgroup.Gamma0 2) (w : ℍ) :
    q0Ratio γ w ^ 24 = 1 := by
  unfold q0Ratio
  rw [div_pow, q0_pow_24_smul_Gamma02 γ.1 γ.2 w, div_self (pow_ne_zero 24 (q0_ne_zero w))]

lemma q0Ratio_const (γ : CongruenceSubgroup.Gamma0 2) (w : ℍ) :
    q0Ratio γ w = q0Ratio γ UpperHalfPlane.I := by
  apply constant_of_pow_24 _ _ (q0Ratio_pow_24 γ)
  have hslash : (q0 ∣[(0 : ℤ)] γ.1) = fun z : ℍ => q0 (γ.1 • z) := by
    ext z; simp [SL_slash_apply]
  have hsmul : Continuous (fun z : ℍ => q0 (γ.1 • z)) := by
    rw [← hslash]
    exact (q0_mdiff.slash 0 (Matrix.SpecialLinearGroup.mapGL ℝ γ.1)).continuous
  exact hsmul.div q0_mdiff.continuous q0_ne_zero

lemma q0_smul_eq (γ : CongruenceSubgroup.Gamma0 2) (w : ℍ) :
    q0 (γ.1 • w) = q0Ratio γ UpperHalfPlane.I * q0 w :=
  (div_eq_iff (q0_ne_zero w)).mp (q0Ratio_const γ w)

def chiQ0 : CongruenceSubgroup.Gamma0 2 →* ℂ where
  toFun γ := q0Ratio γ UpperHalfPlane.I
  map_one' := by simp [q0Ratio, q0_ne_zero]
  map_mul' g h := by
    have h1 := q0_smul_eq (g * h) UpperHalfPlane.I
    have h2 : (g * h).1 • UpperHalfPlane.I = g.1 • (h.1 • UpperHalfPlane.I) := mul_smul g.1 h.1 _
    rw [h2, q0_smul_eq g, q0_smul_eq h, ← mul_assoc] at h1
    exact mul_right_cancel₀ (q0_ne_zero UpperHalfPlane.I) h1.symm

lemma chiQ0_pow_24 (γ : CongruenceSubgroup.Gamma0 2) : chiQ0 γ ^ 24 = 1 :=
  q0Ratio_pow_24 γ UpperHalfPlane.I

lemma chiQ0_neg_one : chiQ0 ⟨-1, neg_one_mem_Gamma02⟩ = 1 := by
  have hneg : Matrix.SpecialLinearGroup.mapGL ℝ (-1 : SL(2, ℤ)) = (-1 : GL (Fin 2) ℝ) := by
    apply Units.ext
    ext i j; fin_cases i <;> fin_cases j <;> simp [mapGL_val_apply]
  have hact : (-1 : SL(2, ℤ)) • UpperHalfPlane.I = UpperHalfPlane.I := by
    change Matrix.SpecialLinearGroup.mapGL ℝ (-1 : SL(2, ℤ)) • UpperHalfPlane.I = UpperHalfPlane.I
    rw [hneg, UpperHalfPlane.neg_smul, one_smul]
  change q0 ((-1 : SL(2, ℤ)) • UpperHalfPlane.I) / q0 UpperHalfPlane.I = 1
  rw [hact, div_self (q0_ne_zero _)]

lemma Tinv_mul_Umat_sq : (ModularGroup.T⁻¹ * Umat) ^ 2 = (-1 : SL(2, ℤ)) := by
  ext i j; fin_cases i <;> fin_cases j <;> decide

/- ### Part 3: Explicit matrix-entry abelianization homomorphisms on Γ₀(2) -/

def phi2 (M : Matrix (Fin 2) (Fin 2) ℤ) : ZMod 2 :=
  ((M 1 0 / 2 : ℤ) : ZMod 2)

def phi8 (M : Matrix (Fin 2) (Fin 2) ℤ) : ZMod 8 :=
  ((M 0 0 * (M 0 1 + M 1 0 / 2) + (M 0 0 ^ 2 - 1) / 2 : ℤ) : ZMod 8)

def phi3 (M : Matrix (Fin 2) (Fin 2) ℤ) : ZMod 3 :=
  ((M 0 1 * M 1 1 * (1 - M 1 0 ^ 2) + M 1 0 * (M 0 0 + M 1 1) : ℤ) : ZMod 3)

lemma odd_decomp_of_det_one {M : Matrix (Fin 2) (Fin 2) ℤ} {c : ℤ}
    (hc : M 1 0 = 2 * c) (hd : M.det = 1) :
    (∃ u : ℤ, M 0 0 = 2 * u + 1) ∧ (∃ v : ℤ, M 1 1 = 2 * v + 1) := by
  have hdet : M 0 0 * M 1 1 - M 0 1 * (2 * c) = 1 := by rwa [Matrix.det_fin_two, hc] at hd
  have ha : ∃ u : ℤ, M 0 0 = 2 * u + 1 := by
    rcases Int.even_or_odd (M 0 0) with ⟨u, hu⟩ | ⟨u, hu⟩
    · exfalso
      have : 2 * (u * M 1 1 - M 0 1 * c) = 1 := by linear_combination hdet - M 1 1 * hu
      omega
    · exact ⟨u, hu⟩
  have hd' : ∃ v : ℤ, M 1 1 = 2 * v + 1 := by
    rcases Int.even_or_odd (M 1 1) with ⟨v, hv⟩ | ⟨v, hv⟩
    · exfalso
      have : 2 * (M 0 0 * v - M 0 1 * c) = 1 := by linear_combination hdet - M 0 0 * hv
      omega
    · exact ⟨v, hv⟩
  exact ⟨ha, hd'⟩

lemma even_mul_succ_int (x : ℤ) : ∃ w : ℤ, x * (x + 1) = 2 * w := by
  rcases Int.even_or_odd x with ⟨k, rfl⟩ | ⟨k, rfl⟩
  · exact ⟨k * (2 * k + 1), by ring⟩
  · exact ⟨(2 * k + 1) * (k + 1), by ring⟩

lemma phi2_mul {M₁ M₂ : Matrix (Fin 2) (Fin 2) ℤ}
    (hc1 : (2 : ℤ) ∣ M₁ 1 0) (hc2 : (2 : ℤ) ∣ M₂ 1 0)
    (hd1 : M₁.det = 1) (hd2 : M₂.det = 1) :
    phi2 (M₁ * M₂) = phi2 M₁ + phi2 M₂ := by
  obtain ⟨c1, hc1'⟩ := hc1
  obtain ⟨c2, hc2'⟩ := hc2
  obtain ⟨_, ⟨v1, hv1⟩⟩ := odd_decomp_of_det_one hc1' hd1
  obtain ⟨⟨u2, hu2⟩, _⟩ := odd_decomp_of_det_one hc2' hd2
  have h10 : (M₁ * M₂) 1 0 = 2 * (c1 * M₂ 0 0 + M₁ 1 1 * c2) := by
    simp only [Matrix.mul_apply, Fin.sum_univ_two, hc1', hc2']; ring
  have hdiv1 : M₁ 1 0 / 2 = c1 := by omega
  have hdiv2 : M₂ 1 0 / 2 = c2 := by omega
  have hdiv12 : (M₁ * M₂) 1 0 / 2 = c1 * M₂ 0 0 + M₁ 1 1 * c2 := by omega
  unfold phi2
  rw [hdiv12, hdiv1, hdiv2, ← Int.cast_add]
  have hdvd : (2 : ℤ) ∣ ((c1 * M₂ 0 0 + M₁ 1 1 * c2) - (c1 + c2)) :=
    ⟨c1 * u2 + v1 * c2, by rw [hu2, hv1]; ring⟩
  have hz : (((c1 * M₂ 0 0 + M₁ 1 1 * c2) - (c1 + c2) : ℤ) : ZMod 2) = 0 :=
    (ZMod.intCast_zmod_eq_zero_iff_dvd _ 2).mpr hdvd
  push_cast at hz ⊢
  exact sub_eq_zero.mp hz

def mkSL3 (t u v : ZMod 3) : ZMod 3 × ZMod 3 × ZMod 3 × ZMod 3 :=
  if t = 0 then
    (if u = 0 then 1 else 2, v, 0, if u = 0 then 1 else 2)
  else if t = 1 then
    (u, u * v - 1, 1, v)
  else
    (u, 2 * (u * v - 1), 2, v)

def phi3Tup (x : ZMod 3 × ZMod 3 × ZMod 3 × ZMod 3) : ZMod 3 :=
  x.2.1 * x.2.2.2 * (1 - x.2.2.1 ^ 2) + x.2.2.1 * (x.1 + x.2.2.2)

def mulTup3 (x y : ZMod 3 × ZMod 3 × ZMod 3 × ZMod 3) : ZMod 3 × ZMod 3 × ZMod 3 × ZMod 3 :=
  (x.1 * y.1 + x.2.1 * y.2.2.1, x.1 * y.2.1 + x.2.1 * y.2.2.2,
   x.2.2.1 * y.1 + x.2.2.2 * y.2.2.1, x.2.2.1 * y.2.1 + x.2.2.2 * y.2.2.2)

lemma exists_mkSL3 :
    ∀ a b c d : ZMod 3, a * d - b * c = 1 → ∃ t u v : ZMod 3, mkSL3 t u v = (a, b, c, d) := by
  decide

lemma phi3_mkSL3_mul :
    ∀ t1 u1 v1 t2 u2 v2 : ZMod 3,
      phi3Tup (mulTup3 (mkSL3 t1 u1 v1) (mkSL3 t2 u2 v2)) =
        phi3Tup (mkSL3 t1 u1 v1) + phi3Tup (mkSL3 t2 u2 v2) := by
  decide

lemma phi3_eq_phi3Tup (M : Matrix (Fin 2) (Fin 2) ℤ) :
    phi3 M = phi3Tup (M 0 0, M 0 1, M 1 0, M 1 1) := by
  unfold phi3 phi3Tup
  push_cast
  rfl

lemma phi3_mul {M₁ M₂ : Matrix (Fin 2) (Fin 2) ℤ}
    (hd1 : M₁.det = 1) (hd2 : M₂.det = 1) :
    phi3 (M₁ * M₂) = phi3 M₁ + phi3 M₂ := by
  have h1 : (M₁ 0 0 : ZMod 3) * M₁ 1 1 - M₁ 0 1 * M₁ 1 0 = 1 := by
    have h := congrArg (Int.cast : ℤ → ZMod 3) hd1
    rw [Matrix.det_fin_two] at h; push_cast at h; exact h
  have h2 : (M₂ 0 0 : ZMod 3) * M₂ 1 1 - M₂ 0 1 * M₂ 1 0 = 1 := by
    have h := congrArg (Int.cast : ℤ → ZMod 3) hd2
    rw [Matrix.det_fin_two] at h; push_cast at h; exact h
  obtain ⟨t1, u1, v1, heq1⟩ := exists_mkSL3 _ _ _ _ h1
  obtain ⟨t2, u2, v2, heq2⟩ := exists_mkSL3 _ _ _ _ h2
  rw [phi3_eq_phi3Tup, phi3_eq_phi3Tup, phi3_eq_phi3Tup]
  have hmul_tup :
      (((M₁ * M₂) 0 0 : ZMod 3), ((M₁ * M₂) 0 1 : ZMod 3),
       ((M₁ * M₂) 1 0 : ZMod 3), ((M₁ * M₂) 1 1 : ZMod 3)) =
      mulTup3 (M₁ 0 0, M₁ 0 1, M₁ 1 0, M₁ 1 1) (M₂ 0 0, M₂ 0 1, M₂ 1 0, M₂ 1 1) := by
    simp only [mulTup3, Matrix.mul_apply, Fin.sum_univ_two]
    push_cast; rfl
  rw [hmul_tup, ← heq1, ← heq2]
  exact phi3_mkSL3_mul t1 u1 v1 t2 u2 v2

lemma phi8_mul {M₁ M₂ : Matrix (Fin 2) (Fin 2) ℤ}
    (hc1 : (2 : ℤ) ∣ M₁ 1 0) (hc2 : (2 : ℤ) ∣ M₂ 1 0)
    (hd1 : M₁.det = 1) (hd2 : M₂.det = 1) :
    phi8 (M₁ * M₂) = phi8 M₁ + phi8 M₂ := by
  obtain ⟨c1, hc1'⟩ := hc1
  obtain ⟨c2, hc2'⟩ := hc2
  obtain ⟨⟨u1, hu1⟩, ⟨v1, hv1⟩⟩ := odd_decomp_of_det_one hc1' hd1
  obtain ⟨⟨u2, hu2⟩, ⟨v2, hv2⟩⟩ := odd_decomp_of_det_one hc2' hd2
  set b1 := M₁ 0 1
  set b2 := M₂ 0 1
  have he1 : (2 * u1 + 1) * (2 * v1 + 1) - 2 * b1 * c1 - 1 = 0 := by
    have h := hd1; rw [Matrix.det_fin_two, hu1, hv1, hc1'] at h; linarith
  have he2 : (2 * u2 + 1) * (2 * v2 + 1) - 2 * b2 * c2 - 1 = 0 := by
    have h := hd2; rw [Matrix.det_fin_two, hu2, hv2, hc2'] at h; linarith
  obtain ⟨wu1, hwu1⟩ := even_mul_succ_int u1
  obtain ⟨wu2, hwu2⟩ := even_mul_succ_int u2
  obtain ⟨wb1, hwb1⟩ := even_mul_succ_int b1
  obtain ⟨wc2, hwc2⟩ := even_mul_succ_int c2
  obtain ⟨wbc, hwbc⟩ := even_mul_succ_int (b1 * c2)
  set U : ℤ := u1 + u2 + 2 * u1 * u2 + b1 * c2
  have h00 : (M₁ * M₂) 0 0 = 2 * U + 1 := by
    simp only [Matrix.mul_apply, Fin.sum_univ_two, hu1, hc2', hu2, b1, U]; ring
  have h01 : (M₁ * M₂) 0 1 = (2 * u1 + 1) * b2 + b1 * (2 * v2 + 1) := by
    simp only [Matrix.mul_apply, Fin.sum_univ_two, hu1, hv2, b1, b2]
  have hdiv1 : M₁ 1 0 / 2 = c1 := by omega
  have hdiv2 : M₂ 1 0 / 2 = c2 := by omega
  have hdiv12 : (M₁ * M₂) 1 0 / 2 = c1 * (2 * u2 + 1) + (2 * v1 + 1) * c2 := by
    have : (M₁ * M₂) 1 0 = 2 * (c1 * (2 * u2 + 1) + (2 * v1 + 1) * c2) := by
      simp only [Matrix.mul_apply, Fin.sum_univ_two, hc1', hc2', hu2, hv1]; ring
    omega
  have hsqU : ((2 * U + 1) ^ 2 - 1) / 2 = 2 * U * (U + 1) := by
    have : (2 * U + 1) ^ 2 - 1 = 2 * (2 * U * (U + 1)) := by ring
    omega
  have hsq1 : ((2 * u1 + 1) ^ 2 - 1) / 2 = 2 * (u1 * (u1 + 1)) := by
    have : (2 * u1 + 1) ^ 2 - 1 = 2 * (2 * (u1 * (u1 + 1))) := by ring
    omega
  have hsq2 : ((2 * u2 + 1) ^ 2 - 1) / 2 = 2 * (u2 * (u2 + 1)) := by
    have : (2 * u2 + 1) ^ 2 - 1 = 2 * (2 * (u2 * (u2 + 1))) := by ring
    omega
  unfold phi8
  rw [h00, h01, hdiv12, hu1, hu2, hdiv1, hdiv2, hsqU, hsq1, hsq2, ← Int.cast_add]
  change (((2 * U + 1) * (((2 * u1 + 1) * b2 + b1 * (2 * v2 + 1)) +
      (c1 * (2 * u2 + 1) + (2 * v1 + 1) * c2)) + 2 * U * (U + 1) : ℤ) : ZMod 8) =
    ((((2 * u1 + 1) * (b1 + c1) + 2 * (u1 * (u1 + 1))) +
      ((2 * u2 + 1) * (b2 + c2) + 2 * (u2 * (u2 + 1))) : ℤ) : ZMod 8)
  set q8 : ℤ := b1 * c1 * u2 * c2 - b1 ^ 2 * u2 * c2 - b1 ^ 2 * u2 * b2 * c2 ^ 2 +
    b1 ^ 2 * u2 ^ 2 * c2 + 2 * b1 ^ 2 * u2 ^ 2 * v2 * c2 + u1 * u2 + u1 * u2 * b2 +
    u1 * u2 ^ 2 + u1 * c1 * u2 + u1 * c1 * u2 ^ 2 - u1 * b1 * c2 ^ 2 + u1 * b1 * b2 * c2 +
    u1 * b1 * u2 * c2 - u1 * b1 ^ 2 * c1 * c2 ^ 2 + u1 ^ 2 * u2 + u1 ^ 2 * u2 * b2 +
    u1 ^ 2 * u2 ^ 2 + u1 ^ 2 * b1 * c2 ^ 2 + 2 * u1 ^ 2 * v1 * b1 * c2 ^ 2
  have hdvd8 : (8 : ℤ) ∣
      (((2 * U + 1) * (((2 * u1 + 1) * b2 + b1 * (2 * v2 + 1)) +
          (c1 * (2 * u2 + 1) + (2 * v1 + 1) * c2)) + 2 * U * (U + 1)) -
        (((2 * u1 + 1) * (b1 + c1) + 2 * (u1 * (u1 + 1))) +
          ((2 * u2 + 1) * (b2 + c2) + 2 * (u2 * (u2 + 1))))) := by
    refine ⟨c1 * wu2 + b2 * wu1 + wb1 * wc2 + u2 * c2 * wb1 + u1 * b1 * wc2 +
      (b2 + c1) * wbc + q8, ?_⟩
    dsimp only [U, q8]
    linear_combination
      (c2 * (1 + 2 * u2) + 2 * b1 * c2 ^ 2 * (1 - 2 * u1)) * he1 +
      ((2 * u1 + 1) * b1 + 2 * b1 ^ 2 * c2 * (1 - 2 * u2)) * he2 +
      4 * c1 * hwu2 + 4 * b2 * hwu1 +
      (2 * c2 * (c2 + 1) + 4 * u2 * c2) * hwb1 +
      (4 * wb1 + 4 * u1 * b1) * hwc2 +
      4 * (b2 + c1) * hwbc
  have hz : (((((2 * U + 1) * (((2 * u1 + 1) * b2 + b1 * (2 * v2 + 1)) +
      (c1 * (2 * u2 + 1) + (2 * v1 + 1) * c2)) + 2 * U * (U + 1)) -
      (((2 * u1 + 1) * (b1 + c1) + 2 * (u1 * (u1 + 1))) +
      ((2 * u2 + 1) * (b2 + c2) + 2 * (u2 * (u2 + 1)))) : ℤ)) : ZMod 8) = 0 :=
    (ZMod.intCast_zmod_eq_zero_iff_dvd _ 8).mpr hdvd8
  push_cast at hz ⊢
  exact sub_eq_zero.mp hz

/- ### Part 4: Identification of chiQ0 on Γ₀(2) and triviality on conj(Γ₁(1152 * t)) -/

lemma pow_zmod_add {M : Type*} [CommMonoid M] (z : M) (N : ℕ) [NeZero N] (hz : z ^ N = 1)
    (x y : ZMod N) : z ^ (x + y).val = z ^ x.val * z ^ y.val := by
  calc z ^ (x + y).val
      = 1 ^ ((x.val + y.val) / N) * z ^ ((x.val + y.val) % N) := by simp [ZMod.val_add]
    _ = (z ^ N) ^ ((x.val + y.val) / N) * z ^ ((x.val + y.val) % N) := by rw [hz]
    _ = z ^ (N * ((x.val + y.val) / N) + (x.val + y.val) % N) := by rw [← pow_mul, ← pow_add]
    _ = z ^ (x.val + y.val) := by rw [Nat.div_add_mod]
    _ = z ^ x.val * z ^ y.val := pow_add z x.val y.val

def psiQ0 : CongruenceSubgroup.Gamma0 2 →* ℂ := by
  let ζT := chiQ0 ⟨ModularGroup.T, T_mem_Gamma02⟩
  let εE := chiQ0 ⟨ModularGroup.T⁻¹ * Umat,
    Subgroup.mul_mem _ (Subgroup.inv_mem _ T_mem_Gamma02) Umat_mem_Gamma02⟩
  let ζ8 := ζT ^ 9
  let ζ3 := ζT ^ 16
  refine
    { toFun := fun γ =>
        ζ8 ^ (phi8 γ.1.1).val * ζ3 ^ (phi3 γ.1.1).val * εE ^ (phi2 γ.1.1).val
      map_one' := ?_
      map_mul' := ?_ }
  · have h8 : phi8 (1 : Matrix (Fin 2) (Fin 2) ℤ) = 0 := by decide
    have h3 : phi3 (1 : Matrix (Fin 2) (Fin 2) ℤ) = 0 := by decide
    have h2 : phi2 (1 : Matrix (Fin 2) (Fin 2) ℤ) = 0 := by decide
    change ζ8 ^ (phi8 (1 : Matrix (Fin 2) (Fin 2) ℤ)).val *
      ζ3 ^ (phi3 (1 : Matrix (Fin 2) (Fin 2) ℤ)).val *
      εE ^ (phi2 (1 : Matrix (Fin 2) (Fin 2) ℤ)).val = 1
    rw [h8, h3, h2]; simp
  · intro g h
    have hζ8 : ζ8 ^ 8 = 1 := by
      dsimp [ζ8]; rw [← pow_mul, show 9 * 8 = 24 * 3 by decide, pow_mul, chiQ0_pow_24, one_pow]
    have hζ3 : ζ3 ^ 3 = 1 := by
      dsimp [ζ3]; rw [← pow_mul, show 16 * 3 = 24 * 2 by decide, pow_mul, chiQ0_pow_24, one_pow]
    have hε2 : εE ^ 2 = 1 := by
      dsimp [εE]
      rw [← map_pow]
      have hsq : (⟨ModularGroup.T⁻¹ * Umat,
          Subgroup.mul_mem _ (Subgroup.inv_mem _ T_mem_Gamma02) Umat_mem_Gamma02⟩ :
          CongruenceSubgroup.Gamma0 2) ^ 2 = ⟨-1, neg_one_mem_Gamma02⟩ :=
        Subtype.ext Tinv_mul_Umat_sq
      rw [hsq, chiQ0_neg_one]
    have hcg : (2 : ℤ) ∣ g.1.1 1 0 := (ZMod.intCast_zmod_eq_zero_iff_dvd _ 2).mp g.2
    have hch : (2 : ℤ) ∣ h.1.1 1 0 := (ZMod.intCast_zmod_eq_zero_iff_dvd _ 2).mp h.2
    change ζ8 ^ (phi8 (g.1.1 * h.1.1)).val * ζ3 ^ (phi3 (g.1.1 * h.1.1)).val *
        εE ^ (phi2 (g.1.1 * h.1.1)).val = _
    rw [phi8_mul hcg hch g.1.2 h.1.2, phi3_mul g.1.2 h.1.2, phi2_mul hcg hch g.1.2 h.1.2,
      pow_zmod_add ζ8 8 hζ8, pow_zmod_add ζ3 3 hζ3, pow_zmod_add εE 2 hε2]
    ring

lemma chiQ0_eq_psiQ0 (γ : CongruenceSubgroup.Gamma0 2) : chiQ0 γ = psiQ0 γ := by
  suffices ∀ x (hx : x ∈ CongruenceSubgroup.Gamma0 2),
      chiQ0 ⟨x, hx⟩ = psiQ0 ⟨x, hx⟩ from this γ.1 γ.2
  intro x hx
  have hx' : x ∈ Subgroup.closure ({(-1 : SL(2, ℤ)), ModularGroup.T, Umat} : Set SL(2, ℤ)) := by
    rwa [← Gamma02_eq_closure]
  induction hx' using Subgroup.closure_induction with
  | mem g hg =>
    rcases hg with rfl | rfl | rfl
    · rw [show (⟨-1, hx⟩ : CongruenceSubgroup.Gamma0 2) = ⟨-1, neg_one_mem_Gamma02⟩ from rfl,
        chiQ0_neg_one]
      have h8 : phi8 ((-1 : SL(2, ℤ)).1) = 0 := by decide
      have h3 : phi3 ((-1 : SL(2, ℤ)).1) = 0 := by decide
      have h2 : phi2 ((-1 : SL(2, ℤ)).1) = 0 := by decide
      change 1 = (chiQ0 ⟨ModularGroup.T, T_mem_Gamma02⟩ ^ 9) ^ (phi8 ((-1 : SL(2, ℤ)).1)).val *
        (chiQ0 ⟨ModularGroup.T, T_mem_Gamma02⟩ ^ 16) ^ (phi3 ((-1 : SL(2, ℤ)).1)).val *
        chiQ0 ⟨ModularGroup.T⁻¹ * Umat, _⟩ ^ (phi2 ((-1 : SL(2, ℤ)).1)).val
      rw [h8, h3, h2]; simp
    · have h8 : phi8 ModularGroup.T.1 = 1 := by decide
      have h3 : phi3 ModularGroup.T.1 = 1 := by decide
      have h2 : phi2 ModularGroup.T.1 = 0 := by decide
      have hv8 : (1 : ZMod 8).val = 1 := by decide
      have hv3 : (1 : ZMod 3).val = 1 := by decide
      change chiQ0 ⟨ModularGroup.T, T_mem_Gamma02⟩ =
        (chiQ0 ⟨ModularGroup.T, T_mem_Gamma02⟩ ^ 9) ^ (phi8 ModularGroup.T.1).val *
        (chiQ0 ⟨ModularGroup.T, T_mem_Gamma02⟩ ^ 16) ^ (phi3 ModularGroup.T.1).val *
        chiQ0 ⟨ModularGroup.T⁻¹ * Umat, _⟩ ^ (phi2 ModularGroup.T.1).val
      rw [h8, h3, h2, hv8, hv3, ZMod.val_zero, pow_one, pow_one, pow_zero, mul_one, ← pow_add,
        show 9 + 16 = 24 + 1 by decide, pow_add, chiQ0_pow_24, one_mul, pow_one]
    · have h8 : phi8 Umat.1 = 1 := by decide
      have h3 : phi3 Umat.1 = 1 := by decide
      have h2 : phi2 Umat.1 = 1 := by decide
      have hv8 : (1 : ZMod 8).val = 1 := by decide
      have hv3 : (1 : ZMod 3).val = 1 := by decide
      have hv2 : (1 : ZMod 2).val = 1 := by decide
      change chiQ0 ⟨Umat, Umat_mem_Gamma02⟩ =
        (chiQ0 ⟨ModularGroup.T, T_mem_Gamma02⟩ ^ 9) ^ (phi8 Umat.1).val *
        (chiQ0 ⟨ModularGroup.T, T_mem_Gamma02⟩ ^ 16) ^ (phi3 Umat.1).val *
        chiQ0 ⟨ModularGroup.T⁻¹ * Umat, _⟩ ^ (phi2 Umat.1).val
      rw [h8, h3, h2, hv8, hv3, hv2, pow_one, pow_one, pow_one, ← pow_add,
        show 9 + 16 = 24 + 1 by decide, pow_add, chiQ0_pow_24, one_mul, pow_one]
      have hU : (⟨Umat, Umat_mem_Gamma02⟩ : CongruenceSubgroup.Gamma0 2) =
          ⟨ModularGroup.T, T_mem_Gamma02⟩ * ⟨ModularGroup.T⁻¹ * Umat,
            Subgroup.mul_mem _ (Subgroup.inv_mem _ T_mem_Gamma02) Umat_mem_Gamma02⟩ := by
        apply Subtype.ext
        rw [Subgroup.coe_mul, ← mul_assoc, mul_inv_cancel, one_mul]
      conv_lhs => rw [hU]
      rw [map_mul]
  | one => exact (chiQ0.map_one).trans (psiQ0.map_one).symm
  | mul x y hx1 hy1 ihx ihy =>
    have hx0 : x ∈ CongruenceSubgroup.Gamma0 2 := by rwa [Gamma02_eq_closure]
    have hy0 : y ∈ CongruenceSubgroup.Gamma0 2 := by rwa [Gamma02_eq_closure]
    change chiQ0 (⟨x, hx0⟩ * ⟨y, hy0⟩) = psiQ0 (⟨x, hx0⟩ * ⟨y, hy0⟩)
    rw [map_mul, map_mul, ihx hx0, ihy hy0]
  | inv x hx1 ihx =>
    have hx0 : x ∈ CongruenceSubgroup.Gamma0 2 := by rwa [Gamma02_eq_closure]
    change chiQ0 ⟨x, hx0⟩⁻¹ = psiQ0 ⟨x, hx0⟩⁻¹
    rw [map_inv, map_inv, ihx hx0]

def Q24 (τ : ℍ) : ℂ := q0 (dilR 24 (by decide) • τ)

lemma Q24_mdiff : MDiff Q24 :=
  q0_mdiff.comp (UpperHalfPlane.mdifferentiable_smul (det_dilR_pos 24 (by decide)))

lemma Q24_slash_Gamma1 (t : ℕ) (γ : SL(2, ℤ))
    (hγ : γ ∈ CongruenceSubgroup.Gamma1 (1152 * t)) :
    Q24 ∣[(0 : ℤ)] γ = Q24 := by
  rw [CongruenceSubgroup.Gamma1_mem] at hγ
  obtain ⟨ha, _, hc⟩ := hγ
  have h1152_c : ((1152 * t : ℕ) : ℤ) ∣ γ 1 0 :=
    (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp hc
  have h1152_a : ((1152 * t : ℕ) : ℤ) ∣ (γ 0 0 - 1) := by
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]; push_cast; rw [ha, sub_self]
  have ht_dvd : (1152 : ℤ) ∣ ((1152 * t : ℕ) : ℤ) := ⟨t, by push_cast; ring⟩
  have hc1152 : (1152 : ℤ) ∣ γ 1 0 := ht_dvd.trans h1152_c
  have ha1152 : (1152 : ℤ) ∣ (γ 0 0 - 1) := ht_dvd.trans h1152_a
  have hc24 : ((24 : ℕ) : ℤ) ∣ γ 1 0 := (show (24 : ℤ) ∣ 1152 by decide).trans hc1152
  let γ' := conjDilGamma0 24 γ hc24
  have hc'_48 : (48 : ℤ) ∣ γ' 1 0 := by
    obtain ⟨m, hm⟩ := hc1152
    refine ⟨m, ?_⟩
    have h1152m : (1152 : ℤ) * m = 24 * (48 * m) := by ring
    change γ 1 0 / (24 : ℤ) = 48 * m
    rw [hm, h1152m, Int.mul_ediv_cancel_left _ (by decide : (24 : ℤ) ≠ 0)]
  have hγ'_G02 : γ' ∈ CongruenceSubgroup.Gamma0 2 := by
    rw [CongruenceSubgroup.Gamma0_mem, ZMod.intCast_zmod_eq_zero_iff_dvd]
    exact (show (2 : ℤ) ∣ 48 by decide).trans hc'_48
  have hphi2 : phi2 γ'.1 = 0 := by
    unfold phi2
    rw [ZMod.intCast_zmod_eq_zero_iff_dvd]
    obtain ⟨m, hm⟩ := hc'_48
    refine ⟨12 * m, ?_⟩
    have h48m : (48 : ℤ) * m = 2 * (2 * (12 * m)) := by ring
    rw [hm, h48m, Int.mul_ediv_cancel_left _ (by decide : (2 : ℤ) ≠ 0)]
    push_cast; ring
  have hphi3 : phi3 γ'.1 = 0 := by
    unfold phi3
    have hb : (γ' 0 1 : ZMod 3) = 0 := by
      change (((24 : ℤ) * γ 0 1 : ℤ) : ZMod 3) = 0
      rw [ZMod.intCast_zmod_eq_zero_iff_dvd]
      exact ⟨8 * γ 0 1, by ring⟩
    have hc3 : (γ' 1 0 : ZMod 3) = 0 := by
      rw [ZMod.intCast_zmod_eq_zero_iff_dvd]
      exact (show (3 : ℤ) ∣ 48 by decide).trans hc'_48
    push_cast; rw [hb, hc3]; ring
  have hphi8 : phi8 γ'.1 = 0 := by
    obtain ⟨m, hm⟩ := hc'_48
    obtain ⟨u, hu⟩ : (8 : ℤ) ∣ (γ' 0 0 - 1) := by
      change (8 : ℤ) ∣ (γ 0 0 - 1)
      exact (show (8 : ℤ) ∣ 1152 by decide).trans ha1152
    have ha' : γ' 0 0 = 8 * u + 1 := by linarith
    have hb' : γ' 0 1 = 8 * (3 * γ 0 1) := by
      change (24 : ℤ) * γ 0 1 = 8 * (3 * γ 0 1); ring
    have hc' : γ' 1 0 / 2 = 8 * (3 * m) := by
      have h48m : (48 : ℤ) * m = 2 * (8 * (3 * m)) := by ring
      rw [hm, h48m, Int.mul_ediv_cancel_left _ (by decide : (2 : ℤ) ≠ 0)]
    have hsq : (γ' 0 0 ^ 2 - 1) / 2 = 8 * (4 * u ^ 2 + u) := by
      rw [ha']
      have h2u : (8 * u + 1) ^ 2 - 1 = 2 * (8 * (4 * u ^ 2 + u)) := by ring
      rw [h2u, Int.mul_ediv_cancel_left _ (by decide : (2 : ℤ) ≠ 0)]
    unfold phi8
    rw [hb', hc', hsq, ha']
    rw [ZMod.intCast_zmod_eq_zero_iff_dvd]
    exact ⟨(8 * u + 1) * (3 * γ 0 1 + 3 * m) + (4 * u ^ 2 + u), by ring⟩
  have hchi : chiQ0 ⟨γ', hγ'_G02⟩ = 1 := by
    rw [chiQ0_eq_psiQ0]; simp [psiQ0, hphi8, hphi3, hphi2]
  ext τ
  simp only [SL_slash_apply, neg_zero, zpow_zero, mul_one]
  unfold Q24
  rw [dilR_smul_SL 24 (by decide) γ hc24 τ]
  have hsm := q0_smul_eq ⟨γ', hγ'_G02⟩ (dilR 24 (by decide) • τ)
  change q0 (γ' • (dilR 24 (by decide) • τ)) = _
  rw [hsm]
  change chiQ0 ⟨γ', hγ'_G02⟩ * q0 (dilR 24 (by decide) • τ) = _
  rw [hchi, one_mul]

/- ### Part 5: Hermite decomposition and cusp vanishing at all cusps -/

lemma pow_slash (f : ℍ → ℂ) (g : SL(2, ℤ)) (k n : ℕ) :
    (f ^ n) ∣[((n * k : ℕ) : ℤ)] g = (f ∣[(k : ℤ)] g) ^ n := by
  induction n with
  | zero => ext z; simp [SL_slash_apply]
  | succ n ih => rw [pow_succ, Nat.succ_mul, Nat.cast_add, mul_slash_SL2, ih, pow_succ]

lemma zero_of_pow_24 {f : ℍ → ℂ} (h : IsZeroAtImInfty (f ^ 24)) : IsZeroAtImInfty f := by
  rw [isZeroAtImInfty_iff] at h ⊢
  intro ε hε
  obtain ⟨b, hb⟩ := h (ε ^ 24) (by positivity)
  refine ⟨b, fun z hz => ?_⟩
  have ht := hb z hz
  simp only [Pi.pow_apply, norm_pow] at ht
  exact le_of_pow_le_pow_left₀ (by decide : 24 ≠ 0) hε.le ht

def upperGL (A : ℕ) (B : ℤ) (D : ℕ) (hA : 0 < A) (hD : 0 < D) : GL (Fin 2) ℝ :=
  mkOfDetNeZero !![(A : ℝ), (B : ℝ); 0, (D : ℝ)] (by
    rw [Matrix.det_fin_two_of]
    have hpos : (0 : ℝ) < (A : ℝ) * (D : ℝ) - (B : ℝ) * 0 := by simp [hA, hD]
    exact ne_of_gt hpos)

lemma val_upperGL (A : ℕ) (B : ℤ) (D : ℕ) (hA : 0 < A) (hD : 0 < D) :
    ((upperGL A B D hA hD : GL (Fin 2) ℝ) : Matrix (Fin 2) (Fin 2) ℝ) =
      !![(A : ℝ), (B : ℝ); 0, (D : ℝ)] := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [upperGL, mkOfDetNeZero]

lemma det_upperGL (A : ℕ) (B : ℤ) (D : ℕ) (hA : 0 < A) (hD : 0 < D) :
    (upperGL A B D hA hD).det.val = (A : ℝ) * (D : ℝ) := by
  rw [val_det_apply, val_upperGL, Matrix.det_fin_two_of]; ring

lemma im_upperGL_smul (A : ℕ) (B : ℤ) (D : ℕ) (hA : 0 < A) (hD : 0 < D) (τ : ℍ) :
    (upperGL A B D hA hD • τ).im = ((A : ℝ) / (D : ℝ)) * τ.im := by
  have hden : UpperHalfPlane.denom (upperGL A B D hA hD) τ = (D : ℂ) := by
    simp [UpperHalfPlane.denom, val_upperGL]
  rw [UpperHalfPlane.im_smul_eq_div_normSq, det_upperGL, abs_of_pos (by positivity), hden]
  have hns : Complex.normSq (D : ℂ) = (D : ℝ) ^ 2 := by
    change Complex.normSq ((D : ℝ) : ℂ) = (D : ℝ) ^ 2
    rw [Complex.normSq_ofReal]; ring
  rw [hns]
  have hDR : (D : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hD.ne'
  field_simp [hDR]

lemma hermite_dilR_mul_SL (M : ℕ) (hM : 0 < M) (γ : SL(2, ℤ)) :
    ∃ (σ : SL(2, ℤ)) (A : ℕ) (B : ℤ) (D : ℕ) (hA : 0 < A) (hD : 0 < D),
      A * D = M ∧
      dilR M hM * Matrix.SpecialLinearGroup.mapGL ℝ γ =
        Matrix.SpecialLinearGroup.mapGL ℝ σ * upperGL A B D hA hD := by
  set p : ℤ := (M : ℤ) * γ 0 0
  set r0 : ℤ := γ 1 0
  have hdetγ : γ 0 0 * γ 1 1 - γ 0 1 * γ 1 0 = 1 := by
    have h := γ.2; rwa [Matrix.det_fin_two] at h
  set A : ℕ := p.gcd r0
  have hA : 0 < A := by
    by_contra h0
    have hA0 : A = 0 := by omega
    obtain ⟨hp0, hr0⟩ := Int.gcd_eq_zero_iff.mp hA0
    have hγ00 : γ 0 0 = 0 := (mul_eq_zero.mp hp0).resolve_left (by exact_mod_cast hM.ne')
    have hγ10 : γ 1 0 = 0 := hr0
    rw [hγ00, hγ10] at hdetγ; norm_num at hdetγ
  have hdvd_p : (A : ℤ) ∣ p := Int.gcd_dvd_left p r0
  have hdvd_r : (A : ℤ) ∣ r0 := Int.gcd_dvd_right p r0
  set p' : ℤ := p / (A : ℤ)
  set r' : ℤ := r0 / (A : ℤ)
  have hp' : (A : ℤ) * p' = p := Int.mul_ediv_cancel' hdvd_p
  have hr' : (A : ℤ) * r' = r0 := Int.mul_ediv_cancel' hdvd_r
  set v0 : ℤ := p.gcdA r0
  set u0 : ℤ := -p.gcdB r0
  have hbez : p' * v0 - r' * u0 = 1 := by
    have hab : (A : ℤ) = p * p.gcdA r0 + r0 * p.gcdB r0 := Int.gcd_eq_gcd_ab p r0
    have hmul : (A : ℤ) * (p' * v0 - r' * u0) = (A : ℤ) * 1 := by
      dsimp only [v0, u0]
      linear_combination -hab + v0 * hp' + p.gcdB r0 * hr'
    exact mul_left_cancel₀ (by exact_mod_cast hA.ne') hmul
  let σ : SL(2, ℤ) := ⟨!![p', u0; r', v0], by rw [Matrix.det_fin_two_of]; linarith⟩
  set B : ℤ := v0 * ((M : ℤ) * γ 0 1) - u0 * γ 1 1
  set D_int : ℤ := -r' * ((M : ℤ) * γ 0 1) + p' * γ 1 1
  have hmat_int :
      (!![(M : ℤ), 0; 0, 1] : Matrix (Fin 2) (Fin 2) ℤ) * γ.1 =
        σ.1 * !![(A : ℤ), B; 0, D_int] := by
    ext i j
    fin_cases i <;> fin_cases j
    · simp only [Fin.zero_eta, Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply,
        Matrix.cons_val_zero, Matrix.cons_val_one, σ]
      linear_combination -hp'
    · simp only [Fin.zero_eta, Fin.mk_one, Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply,
        Matrix.cons_val_zero, Matrix.cons_val_one, σ, B, D_int]
      linear_combination -((M : ℤ) * γ 0 1) * hbez
    · simp only [Fin.zero_eta, Fin.mk_one, Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply,
        Matrix.cons_val_zero, Matrix.cons_val_one, σ]
      linear_combination -hr'
    · simp only [Fin.mk_one, Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply,
        Matrix.cons_val_zero, Matrix.cons_val_one, σ, B, D_int]
      linear_combination -(γ 1 1) * hbez
  have hAD_int : (A : ℤ) * D_int = (M : ℤ) := by
    have hd := congrArg Matrix.det hmat_int
    rw [Matrix.det_mul, Matrix.det_mul, γ.2, σ.2, Matrix.det_fin_two_of,
      Matrix.det_fin_two_of] at hd
    linarith
  have hD_pos_int : 0 < D_int := by
    by_contra hle
    have : (A : ℤ) * D_int ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (by positivity) (by omega)
    have : (0 : ℤ) < M := by exact_mod_cast hM
    omega
  set D : ℕ := D_int.toNat
  have hD_eq : (D : ℤ) = D_int := Int.toNat_of_nonneg hD_pos_int.le
  have hD : 0 < D := by omega
  have hAD : A * D = M := by
    have : ((A * D : ℕ) : ℤ) = (M : ℤ) := by push_cast; rw [hD_eq]; exact hAD_int
    exact_mod_cast this
  refine ⟨σ, A, B, D, hA, hD, hAD, ?_⟩
  apply Units.ext
  change (dilR M hM).1 * (Matrix.SpecialLinearGroup.mapGL ℝ γ).1 =
    (Matrix.SpecialLinearGroup.mapGL ℝ σ).1 * (upperGL A B D hA hD).1
  rw [val_dilR, val_upperGL]
  ext i j
  have hij := congrFun (congrFun hmat_int i) j
  have hijR := congrArg (Int.cast : ℤ → ℝ) hij
  simp only [Matrix.mul_apply, Fin.sum_univ_two, Int.cast_add, Int.cast_mul] at hijR
  fin_cases i <;> fin_cases j <;> {
    simp only [Matrix.mul_apply, Fin.sum_univ_two, Matrix.SpecialLinearGroup.mapGL_coe_matrix,
      Matrix.SpecialLinearGroup.map_apply_coe, RingHom.mapMatrix_apply]
    simpa [← hD_eq] using hijR
  }

lemma deltaDil_slash_eq_upper (M : ℕ) (hM : 0 < M) (γ : SL(2, ℤ)) :
    ∃ (A : ℕ) (B : ℤ) (D : ℕ) (hA : 0 < A) (hD : 0 < D) (C0 : ℂ),
      A * D = M ∧ C0 ≠ 0 ∧
      ∀ τ : ℍ, (deltaDil M hM ∣[(12 : ℤ)] γ) τ =
        C0 * ModularForm.discriminant (upperGL A B D hA hD • τ) := by
  obtain ⟨σ, A, B, D, hA, hD, hAD, hmul⟩ := hermite_dilR_mul_SL M hM γ
  refine ⟨A, B, D, hA, hD, (D : ℂ) ^ (-12 : ℤ), hAD,
    zpow_ne_zero _ (Nat.cast_ne_zero.mpr hD.ne'), fun τ => ?_⟩
  change (deltaDil M hM ∣[(12 : ℤ)] Matrix.SpecialLinearGroup.mapGL ℝ γ) τ = _
  rw [deltaDil_eq_smul_slash M hM, real_smul_slash, ← SlashAction.slash_mul,
    hmul, SlashAction.slash_mul]
  have hinv : ⇑CuspForm.discriminant ∣[(12 : ℤ)] Matrix.SpecialLinearGroup.mapGL ℝ σ =
      ⇑CuspForm.discriminant :=
    CuspForm.discriminant.slash_action_eq' (Matrix.SpecialLinearGroup.mapGL ℝ σ) ⟨σ, rfl⟩
  rw [hinv]
  simp only [Pi.smul_apply, Complex.real_smul, ModularForm.slash_def, CuspForm.coe_discriminant]
  have hdetU : (upperGL A B D hA hD).det.val = (M : ℝ) := by
    rw [det_upperGL, ← Nat.cast_mul, hAD]
  have hposU : 0 < (upperGL A B D hA hD).det.val := by
    rw [hdetU]; exact_mod_cast hM
  have hdenU : UpperHalfPlane.denom (upperGL A B D hA hD) τ = (D : ℂ) := by
    simp [UpperHalfPlane.denom, val_upperGL]
  rw [sigma_eq_self_of_det_pos _ hposU, hdetU, abs_of_pos (by exact_mod_cast hM), hdenU]
  have hM0 : (M : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hM.ne'
  have hD0 : (D : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hD.ne'
  norm_num
  field_simp [hM0, hD0]

lemma discriminant_upper_bound_atImInfty :
    ∀ᶠ w : ℍ in atImInfty, ‖ModularForm.discriminant w‖ ≤ 2 * Real.exp (-2 * Real.pi * w.im) := by
  have hprod := ModularForm.tendsto_atImInfty_tprod_one_sub_eta_q_pow.eventually
    (Metric.ball_mem_nhds (1 : ℂ) (by norm_num : (0 : ℝ) < 1))
  filter_upwards [hprod] with w hw
  rw [ModularForm.discriminant_eq_q_prod, norm_mul]
  have hq : ‖Function.Periodic.qParam 1 (w : ℂ)‖ = Real.exp (-2 * Real.pi * w.im) := by
    simp [Function.Periodic.qParam, Complex.norm_exp]
  rw [hq]
  have hlt : ‖(∏' n : ℕ, (1 - ModularForm.eta_q n w) ^ 24) - 1‖ < 1 := by
    rwa [Complex.dist_eq] at hw
  have hle2 : ‖∏' n : ℕ, (1 - ModularForm.eta_q n w) ^ 24‖ ≤ 2 := by
    have := norm_sub_norm_le (∏' n : ℕ, (1 - ModularForm.eta_q n w) ^ 24) 1
    rw [norm_one] at this; linarith
  nlinarith [Real.exp_pos (-2 * Real.pi * w.im)]

lemma discriminant_lower_bound_atImInfty :
    ∃ K : ℝ, 0 < K ∧ ∀ᶠ w : ℍ in atImInfty,
      Real.exp (-2 * Real.pi * w.im) ≤ K * ‖ModularForm.discriminant w‖ := by
  obtain ⟨K, hK⟩ := Asymptotics.isBigO_iff.mp ModularForm.exp_isBigO_discriminant
  refine ⟨max K 1, by positivity, ?_⟩
  filter_upwards [hK] with w hw
  rw [Real.norm_of_nonneg (Real.exp_pos _).le] at hw
  exact hw.trans (mul_le_mul_of_nonneg_right (le_max_left K 1) (norm_nonneg _))

def FVal (t d : ℕ) (ht : 0 < t) : ℍ → ℂ :=
  deltaDil (24 * t) (by positivity) ^ d * Q24

lemma FVal_mdiff (t d : ℕ) (ht : 0 < t) : MDiff (FVal t d ht) :=
  ((deltaDil_mdiff (24 * t) (by positivity)).pow d).mul Q24_mdiff

lemma FVal_slash_Gamma1 (t d : ℕ) (ht : 0 < t) (γ : SL(2, ℤ))
    (hγ : γ ∈ CongruenceSubgroup.Gamma1 (1152 * t)) :
    FVal t d ht ∣[((12 * d : ℕ) : ℤ)] γ = FVal t d ht := by
  have hc : ((24 * t : ℕ) : ℤ) ∣ γ 1 0 := by
    rw [CongruenceSubgroup.Gamma1_mem] at hγ
    have h1152 : ((1152 * t : ℕ) : ℤ) ∣ γ 1 0 :=
      (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp hγ.2.2
    exact dvd_trans ⟨48, by push_cast; ring⟩ h1152
  have hd_slash : (deltaDil (24 * t) (by positivity) ^ d) ∣[((12 * d : ℕ) : ℤ)] γ =
      deltaDil (24 * t) (by positivity) ^ d := by
    rw [Nat.mul_comm 12 d, pow_slash]
    have h12 := deltaDil_slash_of_dvd (24 * t) (by positivity) γ hc
    simpa using congrArg (fun g => g ^ d) h12
  have hQ_slash := Q24_slash_Gamma1 t γ hγ
  unfold FVal
  have hmul := mul_slash_SL2 ((12 * d : ℕ) : ℤ) (0 : ℤ) γ
    (deltaDil (24 * t) (by positivity) ^ d) Q24
  rw [add_zero] at hmul
  rw [hmul, hd_slash, hQ_slash]

lemma FVal_pow_24_slash_eq (t d : ℕ) (ht : 0 < t) (γ : SL(2, ℤ)) (τ : ℍ) :
    ((FVal t d ht ^ 24) ∣[((288 * d : ℕ) : ℤ)] γ) τ =
      ((deltaDil (24 * t) (by positivity) ∣[(12 : ℤ)] γ) τ) ^ (24 * d) *
        ((deltaDil 24 (by decide) ∣[(12 : ℤ)] γ) τ) /
        ((deltaDil 48 (by decide) ∣[(12 : ℤ)] γ) τ) := by
  have hQ24_pow : ∀ z : ℍ, Q24 z ^ 24 = deltaDil 24 (by decide) z / deltaDil 48 (by decide) z := by
    intro z
    unfold Q24
    rw [q0_pow_24]
    have h1 : dilR 1 (by decide) • (dilR 24 (by decide) • z) = dilR 24 (by decide) • z :=
      dilR_one_smul _
    have h2 : dilR 2 (by decide) • (dilR 24 (by decide) • z) = dilR 48 (by decide) • z := by
      ext; simp [coe_dilR_smul]; ring
    simp only [deltaDil, h1, h2]
  rw [SL_slash_apply, SL_slash_apply, SL_slash_apply, SL_slash_apply]
  simp only [Pi.pow_apply, Pi.mul_apply, FVal, mul_pow, ← pow_mul, Nat.mul_comm d 24, hQ24_pow]
  set den : ℂ := UpperHalfPlane.denom (Matrix.SpecialLinearGroup.toGL
    ((Matrix.SpecialLinearGroup.map (Int.castRingHom ℝ)) γ)) τ
  have hden_ne : den ≠ 0 := UpperHalfPlane.denom_ne_zero _ τ
  have hden_pow : (den ^ (-12 : ℤ)) ^ (24 * d) = den ^ (-((288 * d : ℕ) : ℤ)) := by
    rw [← zpow_natCast, ← _root_.zpow_mul]
    congr 1; push_cast; ring
  rw [hden_pow]
  have hd48_ne : deltaDil 48 (by decide) (γ • τ) ≠ 0 :=
    ModularForm.discriminant_ne_zero _
  have hden12_ne : den ^ (-12 : ℤ) ≠ 0 := zpow_ne_zero _ hden_ne
  field_simp [hd48_ne, hden12_ne]

lemma cusp_bound_real (n : ℕ) (x1 x2 x3 c1 c2 c3 K r1 r2 r3 y : ℝ)
    (hx1_0 : 0 ≤ x1) (hx2_0 : 0 ≤ x2) (_hx3_0 : 0 < x3)
    (hc1_0 : 0 ≤ c1) (hc2_0 : 0 ≤ c2) (hc3_0 : 0 < c3) (hK : 0 < K) (hy : 0 ≤ y)
    (hx1 : x1 ≤ 2 * Real.exp (-2 * Real.pi * (r1 * y)))
    (hx2 : x2 ≤ 2 * Real.exp (-2 * Real.pi * (r2 * y)))
    (hx3 : Real.exp (-2 * Real.pi * (r3 * y)) ≤ K * x3)
    (hslope : 1 ≤ (n : ℝ) * r1 + r2 - r3) :
    (c1 * x1) ^ n * (c2 * x2) / (c3 * x3) ≤
      ((2 * c1) ^ n * (2 * c2) * K / c3) * Real.exp (-2 * Real.pi * y) := by
  have h1 : (c1 * x1) ^ n ≤ (2 * c1) ^ n * Real.exp (-2 * Real.pi * ((n : ℝ) * r1 * y)) := by
    have hle : c1 * x1 ≤ (2 * c1) * Real.exp (-2 * Real.pi * (r1 * y)) := by
      have := mul_le_mul_of_nonneg_left hx1 hc1_0
      linarith
    calc (c1 * x1) ^ n ≤ ((2 * c1) * Real.exp (-2 * Real.pi * (r1 * y))) ^ n :=
          pow_le_pow_left₀ (mul_nonneg hc1_0 hx1_0) hle n
      _ = (2 * c1) ^ n * Real.exp (-2 * Real.pi * ((n : ℝ) * r1 * y)) := by
          rw [mul_pow, ← Real.exp_nat_mul]; congr 2; ring
  have h2 : c2 * x2 ≤ (2 * c2) * Real.exp (-2 * Real.pi * (r2 * y)) := by
    have := mul_le_mul_of_nonneg_left hx2 hc2_0
    linarith
  have h3 : Real.exp (-2 * Real.pi * (r3 * y)) / K ≤ x3 :=
    (div_le_iff₀ hK).mpr (by linarith [hx3])
  have hexp :
      Real.exp (-2 * Real.pi * ((n : ℝ) * r1 * y)) * Real.exp (-2 * Real.pi * (r2 * y)) /
        Real.exp (-2 * Real.pi * (r3 * y)) ≤
      Real.exp (-2 * Real.pi * y) := by
    rw [← Real.exp_add, ← Real.exp_sub]
    apply Real.exp_le_exp.mpr
    have hpi : 0 ≤ 2 * Real.pi * y := mul_nonneg (by positivity) hy
    have hrew : -2 * Real.pi * ((n : ℝ) * r1 * y) + -2 * Real.pi * (r2 * y) -
        -2 * Real.pi * (r3 * y) =
        -(2 * Real.pi * y) * ((n : ℝ) * r1 + r2 - r3) := by ring
    rw [hrew]
    nlinarith
  have hnum12 : (c1 * x1) ^ n * (c2 * x2) ≤
      ((2 * c1) ^ n * Real.exp (-2 * Real.pi * ((n : ℝ) * r1 * y))) *
        ((2 * c2) * Real.exp (-2 * Real.pi * (r2 * y))) :=
    mul_le_mul h1 h2 (mul_nonneg hc2_0 hx2_0) (by positivity)
  have hden_pos : 0 < c3 * (Real.exp (-2 * Real.pi * (r3 * y)) / K) :=
    mul_pos hc3_0 (div_pos (Real.exp_pos _) hK)
  have hden_le : c3 * (Real.exp (-2 * Real.pi * (r3 * y)) / K) ≤ c3 * x3 :=
    mul_le_mul_of_nonneg_left h3 hc3_0.le
  calc (c1 * x1) ^ n * (c2 * x2) / (c3 * x3)
      ≤ ((2 * c1) ^ n * Real.exp (-2 * Real.pi * ((n : ℝ) * r1 * y))) *
          ((2 * c2) * Real.exp (-2 * Real.pi * (r2 * y))) /
          (c3 * (Real.exp (-2 * Real.pi * (r3 * y)) / K)) :=
        div_le_div₀ (by positivity) hnum12 hden_pos hden_le
    _ = ((2 * c1) ^ n * (2 * c2) * K / c3) *
          (Real.exp (-2 * Real.pi * ((n : ℝ) * r1 * y)) * Real.exp (-2 * Real.pi * (r2 * y)) /
            Real.exp (-2 * Real.pi * (r3 * y))) := by
        field_simp [hc3_0.ne', hK.ne']
    _ ≤ ((2 * c1) ^ n * (2 * c2) * K / c3) * Real.exp (-2 * Real.pi * y) := by
        apply mul_le_mul_of_nonneg_left hexp
        positivity

lemma FVal_zero_at_all_cusps (t d : ℕ) (ht : 0 < t) (hd : 49 * t ≤ d) (γ : SL(2, ℤ)) :
    IsZeroAtImInfty (FVal t d ht ∣[((12 * d : ℕ) : ℤ)] γ) := by
  apply zero_of_pow_24
  have hpow : (FVal t d ht ∣[((12 * d : ℕ) : ℤ)] γ) ^ 24 =
      (FVal t d ht ^ 24) ∣[((288 * d : ℕ) : ℤ)] γ := by
    have hp := pow_slash (FVal t d ht) γ (12 * d) 24
    have hm : 24 * (12 * d) = 288 * d := by ring
    rw [hm] at hp
    exact hp.symm
  rw [hpow]
  obtain ⟨A1, B1, D1, hA1, hD1, C1, hAD1, _, hEq1⟩ :=
    deltaDil_slash_eq_upper (24 * t) (by positivity) γ
  obtain ⟨A2, B2, D2, hA2, hD2, C2, hAD2, _, hEq2⟩ :=
    deltaDil_slash_eq_upper 24 (by decide) γ
  obtain ⟨A3, B3, D3, hA3, hD3, C3, hAD3, hC3, hEq3⟩ :=
    deltaDil_slash_eq_upper 48 (by decide) γ
  obtain ⟨K, hKpos, hlow⟩ := discriminant_lower_bound_atImInfty
  have h1_ev := (UpperHalfPlane.tendsto_smul_atImInfty
    (g := upperGL A1 B1 D1 hA1 hD1) (by simp [val_upperGL])).eventually
    discriminant_upper_bound_atImInfty
  have h2_ev := (UpperHalfPlane.tendsto_smul_atImInfty
    (g := upperGL A2 B2 D2 hA2 hD2) (by simp [val_upperGL])).eventually
    discriminant_upper_bound_atImInfty
  have h3_ev := (UpperHalfPlane.tendsto_smul_atImInfty
    (g := upperGL A3 B3 D3 hA3 hD3) (by simp [val_upperGL])).eventually hlow
  have hslope : 1 ≤ ((24 * d : ℕ) : ℝ) * ((A1 : ℝ) / D1) + (A2 : ℝ) / D2 - (A3 : ℝ) / D3 := by
    have hD1_le : D1 ≤ 24 * t := by
      have : 1 * D1 ≤ A1 * D1 := Nat.mul_le_mul_right D1 hA1
      omega
    have hA1_ge : 1 / (24 * (t : ℝ)) ≤ (A1 : ℝ) / D1 := by
      have hD1R : (D1 : ℝ) ≤ 24 * (t : ℝ) := by exact_mod_cast hD1_le
      have hA1R : (1 : ℝ) ≤ A1 := by exact_mod_cast hA1
      calc 1 / (24 * (t : ℝ)) ≤ 1 / (D1 : ℝ) :=
            one_div_le_one_div_of_le (by positivity) hD1R
        _ ≤ (A1 : ℝ) / D1 := div_le_div_of_nonneg_right hA1R (by positivity)
    have h24d : (49 : ℝ) ≤ ((24 * d : ℕ) : ℝ) * ((A1 : ℝ) / D1) := by
      have hdR : 49 * (t : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
      push_cast
      calc (49 : ℝ) = (24 * (49 * (t : ℝ))) * (1 / (24 * (t : ℝ))) := by
            field_simp [show (t : ℝ) ≠ 0 by positivity]
        _ ≤ (24 * (d : ℝ)) * ((A1 : ℝ) / D1) :=
            mul_le_mul (by linarith) hA1_ge (by positivity) (by positivity)
    have hA3_le : (A3 : ℝ) / D3 ≤ 48 := by
      have hA3_48 : A3 ≤ 48 := by
        have : A3 * 1 ≤ A3 * D3 := Nat.mul_le_mul_left A3 hD3
        omega
      have hD3R : (1 : ℝ) ≤ D3 := by exact_mod_cast hD3
      calc (A3 : ℝ) / D3 ≤ (A3 : ℝ) / 1 :=
            div_le_div_of_nonneg_left (by positivity) one_pos hD3R
        _ ≤ 48 := by simpa using (show (A3 : ℝ) ≤ 48 by exact_mod_cast hA3_48)
    have hA2_nn : 0 ≤ (A2 : ℝ) / D2 := by positivity
    linarith
  set Mconst : ℝ := (2 * ‖C1‖) ^ (24 * d) * (2 * ‖C2‖) * K / ‖C3‖
  have hbound : ∀ᶠ τ : ℍ in atImInfty,
      ‖((FVal t d ht ^ 24) ∣[((288 * d : ℕ) : ℤ)] γ) τ‖ ≤
        Mconst * Real.exp (-2 * Real.pi * τ.im) := by
    filter_upwards [h1_ev, h2_ev, h3_ev,
      (UpperHalfPlane.atImInfty_mem _).mpr ⟨0, fun z hz => hz⟩] with τ h1 h2 h3 hτ0
    rw [FVal_pow_24_slash_eq, hEq1, hEq2, hEq3, norm_div, norm_mul, norm_pow, norm_mul, norm_mul,
      norm_mul]
    simp only [im_upperGL_smul] at h1 h2 h3
    exact cusp_bound_real (24 * d)
      ‖ModularForm.discriminant (upperGL A1 B1 D1 hA1 hD1 • τ)‖
      ‖ModularForm.discriminant (upperGL A2 B2 D2 hA2 hD2 • τ)‖
      ‖ModularForm.discriminant (upperGL A3 B3 D3 hA3 hD3 • τ)‖
      ‖C1‖ ‖C2‖ ‖C3‖ K ((A1 : ℝ) / D1) ((A2 : ℝ) / D2) ((A3 : ℝ) / D3) τ.im
      (norm_nonneg _) (norm_nonneg _)
      (norm_pos_iff.mpr (ModularForm.discriminant_ne_zero _))
      (norm_nonneg _) (norm_nonneg _) (norm_pos_iff.mpr hC3) hKpos hτ0
      h1 h2 h3 hslope
  have htend0 : Tendsto (fun τ : ℍ => Mconst * Real.exp (-2 * Real.pi * τ.im)) atImInfty (𝓝 0) := by
    have h1 : Tendsto (fun x : ℝ => -2 * Real.pi * x) atTop atBot :=
      tendsto_id.const_mul_atTop_of_neg (by linarith [Real.pi_pos])
    have h2 : Tendsto (fun τ : ℍ => Real.exp (-2 * Real.pi * τ.im)) atImInfty (𝓝 0) :=
      (Real.tendsto_exp_atBot.comp h1).comp tendsto_comap
    simpa using h2.const_mul Mconst
  rw [IsZeroAtImInfty, ZeroAtFilter]
  exact squeeze_zero_norm' hbound htend0

def mkAhlgrenCuspForm (t d : ℕ) (ht : 0 < t) (hd : 49 * t ≤ d) :
    CuspForm (↑(CongruenceSubgroup.Gamma1 (1152 * t)) : Subgroup (GL (Fin 2) ℝ))
      ((12 * d : ℕ) : ℤ) := by
  have hL : 0 < 1152 * t := by positivity
  letI : NeZero (1152 * t) := ⟨hL.ne'⟩
  refine
    { toFun := FVal t d ht
      slash_action_eq' := ?_
      holo' := FVal_mdiff t d ht
      zero_at_cusps' := ?_ }
  · rintro _ ⟨γ, hγ, rfl⟩
    exact FVal_slash_Gamma1 t d ht γ hγ
  · intro c hc
    have hcSL : IsCusp c 𝒮ℒ :=
      (Subgroup.IsArithmetic.isCusp_iff_isCusp_SL2Z _).mp hc
    rw [OnePoint.isZeroAt_iff_forall_SL2Z hcSL]
    intro γ _
    exact FVal_zero_at_all_cusps t d ht hd γ

end AhlgrenEvenH2



namespace AhlgrenEvenP3

open Complex UpperHalfPlane ModularForm Filter Finset PowerSeries PowerSeries.WithPiTopology
open scoped Manifold Topology Real Classical

/- ### Section 1: Finite Jacobi triple product & cube identity mod 2
Adapted from merged `proofs/PartitionParity.bellaiche_nicolas.even.R2.H1.lean` (Apache-2.0). -/

section JacobiCubeMod2

private abbrev QPoly := Polynomial ℤ
private abbrev ZPoly := Polynomial QPoly
private noncomputable abbrev qVar : QPoly := Polynomial.X
private noncomputable abbrev zVar : ZPoly := Polynomial.X

private noncomputable def P (N : ℕ) : ZPoly :=
  ∏ k ∈ Finset.range N,
    ((1 + Polynomial.C (qVar ^ (2 * k + 1)) * zVar) *
      (zVar + Polynomial.C (qVar ^ (2 * k + 1))))

private noncomputable def sigma : ZPoly →+* ZPoly :=
  Polynomial.eval₂RingHom Polynomial.C (Polynomial.C (qVar ^ 2) * zVar)

private lemma sigma_C (a : QPoly) : sigma (Polynomial.C a) = Polynomial.C a := by
  simp [sigma]

private lemma sigma_zVar : sigma zVar = Polynomial.C (qVar ^ 2) * zVar := by
  simp [sigma, zVar]

private lemma sigma_coeff (f : ZPoly) (r : ℕ) :
    (sigma f).coeff r = qVar ^ (2 * r) * f.coeff r := by
  induction f using Polynomial.induction_on' with
  | add f₁ f₂ ih₁ ih₂ =>
    rw [map_add, Polynomial.coeff_add, Polynomial.coeff_add, ih₁, ih₂, mul_add]
  | monomial n a =>
    have hmon : Polynomial.monomial n a = Polynomial.C a * zVar ^ n := by
      simp [zVar, Polynomial.C_mul_X_pow_eq_monomial]
    rw [hmon, map_mul, map_pow, sigma_C, sigma_zVar, mul_pow, ← Polynomial.C_pow,
      ← mul_assoc, ← Polynomial.C_mul, Polynomial.coeff_C_mul_X_pow,
      Polynomial.coeff_C_mul_X_pow]
    split_ifs with h
    · subst h; rw [← pow_mul]; ring
    · simp

private lemma P_func_eq (N : ℕ) :
    (Polynomial.C qVar * zVar + Polynomial.C (qVar ^ (2 * N))) * sigma (P N) =
      Polynomial.C (qVar ^ (2 * N)) *
        (1 + Polynomial.C (qVar ^ (2 * N + 1)) * zVar) * P N := by
  induction N with
  | zero => simp [P]; ring
  | succ N ih =>
    have hP : P (N + 1) = P N * ((1 + Polynomial.C (qVar ^ (2 * N + 1)) * zVar) *
        (zVar + Polynomial.C (qVar ^ (2 * N + 1)))) := by
      unfold P; rw [Finset.prod_range_succ]
    rw [hP, map_mul, map_mul, map_add, map_add, map_one, map_mul, sigma_C, sigma_zVar]
    have hq2 : Polynomial.C (qVar ^ 2) * zVar + Polynomial.C (qVar ^ (2 * N + 1)) =
        Polynomial.C qVar * (Polynomial.C qVar * zVar + Polynomial.C (qVar ^ (2 * N))) := by
      have h1 : qVar ^ 2 = qVar * qVar := by ring
      have h2 : qVar ^ (2 * N + 1) = qVar * qVar ^ (2 * N) := by ring
      rw [h1, h2, Polynomial.C_mul, Polynomial.C_mul]; ring
    have hq1 : 1 + Polynomial.C (qVar ^ (2 * N + 1)) * (Polynomial.C (qVar ^ 2) * zVar) =
        1 + Polynomial.C (qVar ^ (2 * (N + 1) + 1)) * zVar := by
      have h1 : qVar ^ (2 * (N + 1) + 1) = qVar ^ (2 * N + 1) * qVar ^ 2 := by ring
      rw [h1, Polynomial.C_mul]; ring
    have hq3 : (Polynomial.C qVar * zVar + Polynomial.C (qVar ^ (2 * (N + 1)))) * Polynomial.C qVar =
        Polynomial.C (qVar ^ 2) * (zVar + Polynomial.C (qVar ^ (2 * N + 1))) := by
      have h1 : qVar ^ 2 = qVar * qVar := by ring
      have h2 : qVar ^ (2 * (N + 1)) = qVar * qVar ^ (2 * N + 1) := by ring
      rw [h1, h2, Polynomial.C_mul, Polynomial.C_mul]; ring
    have hq4 : Polynomial.C (qVar ^ (2 * (N + 1))) =
        Polynomial.C (qVar ^ 2) * Polynomial.C (qVar ^ (2 * N)) := by
      have h1 : qVar ^ (2 * (N + 1)) = qVar ^ 2 * qVar ^ (2 * N) := by ring
      rw [h1, Polynomial.C_mul]
    rw [hq1, hq2]
    calc (Polynomial.C qVar * zVar + Polynomial.C (qVar ^ (2 * (N + 1)))) *
            (sigma (P N) * ((1 + Polynomial.C (qVar ^ (2 * (N + 1) + 1)) * zVar) *
              (Polynomial.C qVar * (Polynomial.C qVar * zVar + Polynomial.C (qVar ^ (2 * N))))))
        = ((Polynomial.C qVar * zVar + Polynomial.C (qVar ^ (2 * (N + 1)))) * Polynomial.C qVar) *
            (1 + Polynomial.C (qVar ^ (2 * (N + 1) + 1)) * zVar) *
            ((Polynomial.C qVar * zVar + Polynomial.C (qVar ^ (2 * N))) * sigma (P N)) := by ring
      _ = (Polynomial.C (qVar ^ 2) * (zVar + Polynomial.C (qVar ^ (2 * N + 1)))) *
            (1 + Polynomial.C (qVar ^ (2 * (N + 1) + 1)) * zVar) *
            (Polynomial.C (qVar ^ (2 * N)) * (1 + Polynomial.C (qVar ^ (2 * N + 1)) * zVar) * P N) := by
          rw [hq3, ih]
      _ = Polynomial.C (qVar ^ (2 * (N + 1))) *
            (1 + Polynomial.C (qVar ^ (2 * (N + 1) + 1)) * zVar) *
            (P N * ((1 + Polynomial.C (qVar ^ (2 * N + 1)) * zVar) *
              (zVar + Polynomial.C (qVar ^ (2 * N + 1))))) := by
          rw [hq4]; ring

private lemma P_coeff_of_gt (N : ℕ) : ∀ r : ℕ, 2 * N < r → (P N).coeff r = 0 := by
  induction N with
  | zero => intro r hr; simp [P, Polynomial.coeff_one, Nat.ne_of_gt hr]
  | succ N ih =>
    intro r hr
    have hP : P (N + 1) = P N * (Polynomial.C (qVar ^ (2 * N + 1)) +
        Polynomial.C (1 + qVar ^ (2 * (2 * N + 1))) * zVar +
        Polynomial.C (qVar ^ (2 * N + 1)) * zVar ^ 2) := by
      unfold P; rw [Finset.prod_range_succ]
      have hsq : qVar ^ (2 * (2 * N + 1)) = qVar ^ (2 * N + 1) * qVar ^ (2 * N + 1) := by ring
      rw [hsq, map_add, map_one, map_mul]; ring
    rw [hP, mul_add, mul_add, Polynomial.coeff_add, Polynomial.coeff_add]
    have h0 : (P N * Polynomial.C (qVar ^ (2 * N + 1))).coeff r = 0 := by
      rw [Polynomial.coeff_mul_C, ih r (by omega), zero_mul]
    have h1 : (P N * (Polynomial.C (1 + qVar ^ (2 * (2 * N + 1))) * zVar)).coeff r = 0 := by
      rw [mul_left_comm, Polynomial.coeff_C_mul, show r = (r - 1) + 1 by omega,
        Polynomial.coeff_mul_X, ih (r - 1) (by omega), mul_zero]
    have h2 : (P N * (Polynomial.C (qVar ^ (2 * N + 1)) * zVar ^ 2)).coeff r = 0 := by
      rw [mul_left_comm, Polynomial.coeff_C_mul, show r = (r - 2) + 2 by omega,
        Polynomial.coeff_mul_X_pow, ih (r - 2) (by omega), mul_zero]
    rw [h0, h1, h2, add_zero, add_zero]

private lemma P_coeff_top (N : ℕ) : (P N).coeff (2 * N) = qVar ^ (N ^ 2) := by
  induction N with
  | zero => simp [P]
  | succ N ih =>
    have hP : P (N + 1) = P N * (Polynomial.C (qVar ^ (2 * N + 1)) +
        Polynomial.C (1 + qVar ^ (2 * (2 * N + 1))) * zVar +
        Polynomial.C (qVar ^ (2 * N + 1)) * zVar ^ 2) := by
      unfold P; rw [Finset.prod_range_succ]
      have hsq : qVar ^ (2 * (2 * N + 1)) = qVar ^ (2 * N + 1) * qVar ^ (2 * N + 1) := by ring
      rw [hsq, map_add, map_one, map_mul]; ring
    rw [hP, mul_add, mul_add, Polynomial.coeff_add, Polynomial.coeff_add]
    have h0 : (P N * Polynomial.C (qVar ^ (2 * N + 1))).coeff (2 * (N + 1)) = 0 := by
      rw [Polynomial.coeff_mul_C, P_coeff_of_gt N _ (by omega), zero_mul]
    have h1 : (P N * (Polynomial.C (1 + qVar ^ (2 * (2 * N + 1))) * zVar)).coeff (2 * (N + 1)) = 0 := by
      rw [mul_left_comm, Polynomial.coeff_C_mul, show 2 * (N + 1) = (2 * N + 1) + 1 by omega,
        Polynomial.coeff_mul_X, P_coeff_of_gt N _ (by omega), mul_zero]
    have h2 : (P N * (Polynomial.C (qVar ^ (2 * N + 1)) * zVar ^ 2)).coeff (2 * (N + 1)) =
        qVar ^ ((N + 1) ^ 2) := by
      rw [mul_left_comm, Polynomial.coeff_C_mul, show 2 * (N + 1) = 2 * N + 2 by omega,
        Polynomial.coeff_mul_X_pow, ih, ← pow_add]
      congr 1; ring
    rw [h0, h1, h2, zero_add, zero_add]

private lemma P_coeff_symm (N : ℕ) :
    ∀ r : ℕ, r ≤ 2 * N → (P N).coeff (2 * N - r) = (P N).coeff r := by
  induction N with
  | zero =>
    intro r hr
    have hr0 : r = 0 := by omega
    subst hr0
    rfl
  | succ N ih =>
    intro r hr
    set a : QPoly := qVar ^ (2 * N + 1)
    set b : QPoly := 1 + qVar ^ (2 * (2 * N + 1))
    have hP : P (N + 1) = P N * (Polynomial.C a + Polynomial.C b * zVar + Polynomial.C a * zVar ^ 2) := by
      unfold P; rw [Finset.prod_range_succ]
      have hsq : qVar ^ (2 * (2 * N + 1)) = qVar ^ (2 * N + 1) * qVar ^ (2 * N + 1) := by ring
      dsimp only [a, b]; rw [hsq, map_add, map_one, map_mul]; ring
    have hexpand : ∀ m : ℕ, (P (N + 1)).coeff m =
        a * (P N).coeff m + b * (if 1 ≤ m then (P N).coeff (m - 1) else 0) +
          a * (if 2 ≤ m then (P N).coeff (m - 2) else 0) := by
      intro m
      rw [hP, mul_add, mul_add, Polynomial.coeff_add, Polynomial.coeff_add]
      congr 1
      · congr 1
        · rw [Polynomial.coeff_mul_C, mul_comm]
        · rw [mul_left_comm, Polynomial.coeff_C_mul]; congr 1
          change (P N * Polynomial.X).coeff m = _; rcases m with _ | m <;> simp
      · rw [mul_left_comm, Polynomial.coeff_C_mul]; congr 1
        change (P N * Polynomial.X ^ 2).coeff m = _; rw [Polynomial.coeff_mul_X_pow']
    rw [hexpand (2 * (N + 1) - r), hexpand r]
    have hterm1 : (P N).coeff (2 * (N + 1) - r) = if 2 ≤ r then (P N).coeff (r - 2) else 0 := by
      split_ifs with h2
      · rw [show 2 * (N + 1) - r = 2 * N - (r - 2) by omega, ih (r - 2) (by omega)]
      · exact P_coeff_of_gt N _ (by omega)
    have hterm2 : (if 1 ≤ 2 * (N + 1) - r then (P N).coeff (2 * (N + 1) - r - 1) else 0) =
        if 1 ≤ r then (P N).coeff (r - 1) else 0 := by
      split_ifs with h1 h2
      · by_cases hle : r - 1 ≤ 2 * N
        · rw [show 2 * (N + 1) - r - 1 = 2 * N - (r - 1) by omega, ih (r - 1) hle]
        · rw [P_coeff_of_gt N (r - 1) (by omega), P_coeff_of_gt N _ (by omega)]
      · exact P_coeff_of_gt N _ (by omega)
      · exact (P_coeff_of_gt N _ (by omega)).symm
      · rfl
    have hterm3 : (if 2 ≤ 2 * (N + 1) - r then (P N).coeff (2 * (N + 1) - r - 2) else 0) =
        (P N).coeff r := by
      split_ifs with h2
      · rw [show 2 * (N + 1) - r - 2 = 2 * N - r by omega, ih r (by omega)]
      · exact (P_coeff_of_gt N _ (by omega)).symm
    rw [hterm1, hterm2, hterm3]; ring

private lemma P_coeff_recurrence (N m : ℕ) (hm1 : 1 ≤ m) (hmN : m ≤ N) :
    (P N).coeff (N + m) * (1 - qVar ^ (2 * N + 2 * m)) =
      qVar ^ (2 * m - 1) * (1 - qVar ^ (2 * N - 2 * m + 2)) * (P N).coeff (N + m - 1) := by
  have hfe := congrArg (fun f : ZPoly => f.coeff (N + m)) (P_func_eq N)
  have hsucc : N + m = (N + m - 1) + 1 := by omega
  have hlhs : ((Polynomial.C qVar * zVar + Polynomial.C (qVar ^ (2 * N))) * sigma (P N)).coeff (N + m) =
      qVar * (qVar ^ (2 * (N + m - 1)) * (P N).coeff (N + m - 1)) +
        qVar ^ (2 * N) * (qVar ^ (2 * (N + m)) * (P N).coeff (N + m)) := by
    rw [add_mul, Polynomial.coeff_add, mul_assoc, Polynomial.coeff_C_mul, Polynomial.coeff_C_mul,
      sigma_coeff (P N) (N + m),
      show (zVar * sigma (P N)).coeff (N + m) = (sigma (P N)).coeff (N + m - 1) by
        nth_rw 1 [hsucc]; rw [Polynomial.coeff_X_mul],
      sigma_coeff (P N) (N + m - 1)]
  have hrhs : (Polynomial.C (qVar ^ (2 * N)) *
      (1 + Polynomial.C (qVar ^ (2 * N + 1)) * zVar) * P N).coeff (N + m) =
      qVar ^ (2 * N) * ((P N).coeff (N + m) + qVar ^ (2 * N + 1) * (P N).coeff (N + m - 1)) := by
    rw [mul_assoc, Polynomial.coeff_C_mul, add_mul, one_mul, Polynomial.coeff_add,
      mul_assoc, Polynomial.coeff_C_mul,
      show (zVar * P N).coeff (N + m) = (P N).coeff (N + m - 1) by
        nth_rw 1 [hsucc]; rw [Polynomial.coeff_X_mul]]
  rw [hlhs, hrhs] at hfe
  have hq_ne : qVar ^ (2 * N) ≠ 0 := pow_ne_zero _ Polynomial.X_ne_zero
  apply mul_left_cancel₀ hq_ne
  have he1 : qVar * qVar ^ (2 * (N + m - 1)) = qVar ^ (2 * N) * qVar ^ (2 * m - 1) := by
    rw [← pow_succ', ← pow_add]; congr 1; omega
  have he2 : 2 * (N + m) = 2 * N + 2 * m := by omega
  have he3 : qVar ^ (2 * N + 1) = qVar ^ (2 * m - 1) * qVar ^ (2 * N - 2 * m + 2) := by
    rw [← pow_add]; congr 1; omega
  calc qVar ^ (2 * N) * ((P N).coeff (N + m) * (1 - qVar ^ (2 * N + 2 * m)))
      = qVar ^ (2 * N) * (P N).coeff (N + m) -
          qVar ^ (2 * N) * (qVar ^ (2 * (N + m)) * (P N).coeff (N + m)) := by rw [he2]; ring
    _ = qVar * (qVar ^ (2 * (N + m - 1)) * (P N).coeff (N + m - 1)) -
          qVar ^ (2 * N) * (qVar ^ (2 * N + 1) * (P N).coeff (N + m - 1)) := by
        linear_combination -hfe
    _ = (qVar ^ (2 * N) * qVar ^ (2 * m - 1)) * (P N).coeff (N + m - 1) -
          (qVar ^ (2 * N) * (qVar ^ (2 * m - 1) * qVar ^ (2 * N - 2 * m + 2))) *
            (P N).coeff (N + m - 1) := by
        rw [← mul_assoc qVar, he1, he3]; ring
    _ = qVar ^ (2 * N) * (qVar ^ (2 * m - 1) * (1 - qVar ^ (2 * N - 2 * m + 2)) *
          (P N).coeff (N + m - 1)) := by ring

private lemma P_coeff_product (N t : ℕ) (ht : t ≤ N) :
    (P N).coeff (2 * N - t) * (∏ j ∈ Finset.range t, (1 - qVar ^ (2 * (j + 1)))) =
      qVar ^ ((N - t) ^ 2) * (∏ j ∈ Finset.range t, (1 - qVar ^ (4 * N - 2 * j))) := by
  induction t with
  | zero => simpa using P_coeff_top N
  | succ t ih =>
    have ht' : t ≤ N := by omega
    have hrec := P_coeff_recurrence N (N - t) (by omega) (by omega)
    rw [show N + (N - t) = 2 * N - t by omega, show 2 * N - t - 1 = 2 * N - (t + 1) by omega,
      show 2 * N + 2 * (N - t) = 4 * N - 2 * t by omega,
      show 2 * N - 2 * (N - t) + 2 = 2 * (t + 1) by omega] at hrec
    have hsq : (N - t) ^ 2 = (2 * (N - t) - 1) + (N - (t + 1)) ^ 2 := by
      have h1 : N - t = (N - (t + 1)) + 1 := by omega
      have h2 : 2 * (N - t) - 1 = 2 * (N - (t + 1)) + 1 := by omega
      rw [h2, h1]; ring
    apply mul_left_cancel₀ (pow_ne_zero (2 * (N - t) - 1) Polynomial.X_ne_zero)
    rw [Finset.prod_range_succ, Finset.prod_range_succ]
    calc qVar ^ (2 * (N - t) - 1) *
            ((P N).coeff (2 * N - (t + 1)) *
              ((∏ j ∈ Finset.range t, (1 - qVar ^ (2 * (j + 1)))) * (1 - qVar ^ (2 * (t + 1)))))
        = (qVar ^ (2 * (N - t) - 1) * (1 - qVar ^ (2 * (t + 1))) * (P N).coeff (2 * N - (t + 1))) *
            (∏ j ∈ Finset.range t, (1 - qVar ^ (2 * (j + 1)))) := by ring
      _ = ((P N).coeff (2 * N - t) * (1 - qVar ^ (4 * N - 2 * t))) *
            (∏ j ∈ Finset.range t, (1 - qVar ^ (2 * (j + 1)))) := by rw [← hrec]
      _ = ((P N).coeff (2 * N - t) * (∏ j ∈ Finset.range t, (1 - qVar ^ (2 * (j + 1))))) *
            (1 - qVar ^ (4 * N - 2 * t)) := by ring
      _ = (qVar ^ ((N - t) ^ 2) * (∏ j ∈ Finset.range t, (1 - qVar ^ (4 * N - 2 * j)))) *
            (1 - qVar ^ (4 * N - 2 * t)) := by rw [ih ht']
      _ = qVar ^ (2 * (N - t) - 1) *
            (qVar ^ ((N - (t + 1)) ^ 2) *
              ((∏ j ∈ Finset.range t, (1 - qVar ^ (4 * N - 2 * j))) *
                (1 - qVar ^ (4 * N - 2 * t)))) := by
          rw [hsq, pow_add]; ring

private lemma coeff_mul_prod_one_sub_q_pow {ι : Type*} (s : Finset ι) (e : ι → ℕ) (n : ℕ)
    (he : ∀ i ∈ s, n < e i) (g : QPoly) :
    (g * ∏ i ∈ s, (1 - qVar ^ (e i))).coeff n = g.coeff n := by
  induction s using Finset.induction_on generalizing g with
  | empty => simp
  | @insert i s hi ih =>
    rw [Finset.prod_insert hi, ← mul_assoc,
      ih (fun j hj => he j (Finset.mem_insert_of_mem hj)) (g * (1 - qVar ^ e i)),
      mul_sub, mul_one, Polynomial.coeff_sub]
    have hgt : (g * qVar ^ e i).coeff n = 0 := by
      change (g * Polynomial.X ^ e i).coeff n = 0
      rw [Polynomial.coeff_mul_X_pow', if_neg (not_le.mpr (he i (Finset.mem_insert_self i s)))]
    rw [hgt, sub_zero]

private lemma P_coeff_mul_even_prod_coeff (N k m : ℕ) (hk : k ≤ N)
    (hcond : m < k ^ 2 ∨ m < 2 * (N - k + 1)) :
    ((P N).coeff (N + k) * (∏ j ∈ Finset.range N, (1 - qVar ^ (2 * (j + 1))))).coeff m =
      (qVar ^ (k ^ 2)).coeff m := by
  have hsplit : Finset.range N = Finset.range (N - k) ∪ Finset.Ico (N - k) N := by
    ext j; simp only [Finset.mem_range, Finset.mem_union, Finset.mem_Ico]; omega
  have hdisj : Disjoint (Finset.range (N - k)) (Finset.Ico (N - k) N) :=
    Finset.disjoint_left.mpr fun j hj1 hj2 => by
      simp only [Finset.mem_range, Finset.mem_Ico] at hj1 hj2; omega
  rw [hsplit, Finset.prod_union hdisj, ← mul_assoc, show N + k = 2 * N - (N - k) by omega,
    P_coeff_product N (N - k) (by omega), show N - (N - k) = k by omega]
  rcases hcond with hksq | hsmall
  · have hmul0 : ∀ h : QPoly, (qVar ^ (k ^ 2) * h).coeff m = 0 := by
      intro h; change (Polynomial.X ^ (k ^ 2) * h).coeff m = 0
      rw [Polynomial.coeff_X_pow_mul', if_neg (not_le.mpr hksq)]
    rw [mul_assoc, hmul0]
    change 0 = (Polynomial.X ^ (k ^ 2) : QPoly).coeff m
    rw [Polynomial.coeff_X_pow, if_neg (by omega)]
  · rw [coeff_mul_prod_one_sub_q_pow (Finset.Ico (N - k) N) (fun j => 2 * (j + 1)) m
      (fun j hj => by simp only [Finset.mem_Ico] at hj; omega)]
    rw [coeff_mul_prod_one_sub_q_pow (Finset.range (N - k)) (fun j => 4 * N - 2 * j) m
      (fun j hj => by simp only [Finset.mem_range] at hj; omega)]

private lemma P_coeff_mul_even_prod_coeff_any (N r m : ℕ) (hr : r ≤ 2 * N)
    (hcond : m < ((r : ℤ) - N).natAbs ^ 2 ∨ m < 2 * (N - ((r : ℤ) - N).natAbs + 1)) :
    ((P N).coeff r * (∏ j ∈ Finset.range N, (1 - qVar ^ (2 * (j + 1))))).coeff m =
      (qVar ^ (((r : ℤ) - N).natAbs ^ 2)).coeff m := by
  by_cases hle : N ≤ r
  · set k := r - N
    have habs : ((r : ℤ) - N).natAbs = k := by omega
    rw [habs] at hcond ⊢; rw [show r = N + k by omega]
    exact P_coeff_mul_even_prod_coeff N k m (by omega) hcond
  · set k := N - r
    have habs : ((r : ℤ) - N).natAbs = k := by omega
    rw [habs] at hcond ⊢; rw [show r = 2 * N - (N + k) by omega, P_coeff_symm N (N + k) (by omega)]
    exact P_coeff_mul_even_prod_coeff N k m (by omega) hcond

private lemma P_eq_sum (N : ℕ) :
    P N = ∑ r ∈ Finset.range (2 * N + 1), Polynomial.C ((P N).coeff r) * zVar ^ r := by
  apply Polynomial.ext; intro r; rw [Polynomial.finsetSum_coeff]
  by_cases hr : r < 2 * N + 1
  · rw [Finset.sum_eq_single r]
    · simp [zVar]
    · intro b _ hb
      change (Polynomial.C ((P N).coeff b) * Polynomial.X ^ b).coeff r = 0
      rw [Polynomial.coeff_C_mul_X_pow, if_neg (Ne.symm hb)]
    · intro h; exact absurd (Finset.mem_range.mpr hr) h
  · rw [P_coeff_of_gt N r (by omega)]; symm
    refine Finset.sum_eq_zero fun b hb => ?_
    have hbr : r ≠ b := by have := Finset.mem_range.mp hb; omega
    change (Polynomial.C ((P N).coeff b) * Polynomial.X ^ b).coeff r = 0
    rw [Polynomial.coeff_C_mul_X_pow, if_neg hbr]

private lemma jacobi_cube_fin_int (d : ℕ) :
    let N := 6 * d + 5
    (((∏ m ∈ Finset.range N, (1 - qVar ^ (m + 1))) ^ 3).coeff d : ZMod 2) =
      if ∃ m : ℕ, m * (m + 1) / 2 = d then 1 else 0 := by
  intro N
  set ψ : ZPoly →+* ZPoly :=
    Polynomial.eval₂RingHom Polynomial.C (Polynomial.C (-qVar) * zVar)
  have hψ_C (a : QPoly) : ψ (Polynomial.C a) = Polynomial.C a := by simp [ψ]
  have hψ_z : ψ zVar = Polynomial.C (-qVar) * zVar := by simp [ψ, zVar]
  set R : ZPoly :=
    Polynomial.C (qVar ^ N) *
      (∏ k ∈ Finset.range N, (1 - Polynomial.C (qVar ^ (2 * k + 2)) * zVar)) *
      (∏ k ∈ Finset.Ico 1 N, (Polynomial.C (qVar ^ (2 * k)) - zVar))
  have hψ_P : ψ (P N) = (1 - zVar) * R := by
    unfold P; rw [map_prod]
    have hsplit : Finset.range N = insert 0 (Finset.Ico 1 N) := by
      ext k; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Ico]; omega
    have h0not : (0 : ℕ) ∉ Finset.Ico 1 N := by simp
    have hfac (k : ℕ) :
        ψ ((1 + Polynomial.C (qVar ^ (2 * k + 1)) * zVar) *
          (zVar + Polynomial.C (qVar ^ (2 * k + 1)))) =
        Polynomial.C qVar * (1 - Polynomial.C (qVar ^ (2 * k + 2)) * zVar) *
          (Polynomial.C (qVar ^ (2 * k)) - zVar) := by
      rw [map_mul, map_add, map_add, map_one, map_mul, hψ_C, hψ_z]
      have h1 : qVar ^ (2 * k + 2) = qVar * qVar * qVar ^ (2 * k) := by rw [pow_add, pow_two]; ring
      have h2 : qVar ^ (2 * k + 1) = qVar * qVar ^ (2 * k) := by rw [pow_succ']
      rw [h1, h2]; simp only [Polynomial.C_mul, Polynomial.C_neg]; ring
    simp_rw [hfac, Finset.prod_mul_distrib]
    rw [Finset.prod_const, Finset.card_range, ← Polynomial.C_pow]
    conv_lhs => arg 2; rw [hsplit, Finset.prod_insert h0not]
    simp only [mul_zero, pow_zero, map_one, R]; ring
  have hderiv_eval1 : (Polynomial.derivative (ψ (P N))).eval 1 = -R.eval 1 := by
    rw [hψ_P, Polynomial.derivative_mul]; simp [zVar]
  have hR_eval1 : R.eval 1 =
      (-1 : QPoly) ^ (N - 1) * qVar ^ N *
        (∏ j ∈ Finset.range N, (1 - qVar ^ (2 * (j + 1)))) *
        (∏ j ∈ Finset.range (N - 1), (1 - qVar ^ (2 * (j + 1)))) := by
    dsimp only [R]
    rw [Polynomial.eval_mul, Polynomial.eval_mul, Polynomial.eval_C,
      Polynomial.eval_prod, Polynomial.eval_prod]
    have h1 : (∏ k ∈ Finset.range N,
        Polynomial.eval 1 (1 - Polynomial.C (qVar ^ (2 * k + 2)) * zVar)) =
        ∏ j ∈ Finset.range N, (1 - qVar ^ (2 * (j + 1))) := by
      refine Finset.prod_congr rfl fun k _ => ?_
      simp [zVar, show 2 * (k + 1) = 2 * k + 2 by omega]
    have h2 : (∏ k ∈ Finset.Ico 1 N, Polynomial.eval 1 (Polynomial.C (qVar ^ (2 * k)) - zVar)) =
        (-1 : QPoly) ^ (N - 1) * ∏ j ∈ Finset.range (N - 1), (1 - qVar ^ (2 * (j + 1))) := by
      have hbij : Finset.Ico 1 N = (Finset.range (N - 1)).image (· + 1) := by
        ext k; simp only [Finset.mem_Ico, Finset.mem_image, Finset.mem_range]
        exact ⟨fun ⟨h1, h2⟩ => ⟨k - 1, by omega, by omega⟩, fun ⟨j, hj, hjk⟩ => by omega⟩
      rw [hbij, Finset.prod_image (fun a _ b _ h => by omega)]
      have hterm : ∀ j ∈ Finset.range (N - 1),
          Polynomial.eval 1 (Polynomial.C (qVar ^ (2 * (j + 1))) - zVar) =
          (-1 : QPoly) * (1 - qVar ^ (2 * (j + 1))) := fun j _ => by simp [zVar]
      rw [Finset.prod_congr rfl hterm, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_range]
    rw [h1, h2]; ring
  set evenProd : QPoly := ∏ j ∈ Finset.range N, (1 - qVar ^ (2 * (j + 1)))
  have hRHS_eval1 : (Polynomial.derivative (ψ (P N))).eval 1 =
      ∑ r ∈ Finset.range (2 * N + 1), (r : QPoly) * (P N).coeff r * (-qVar) ^ r := by
    conv_lhs => rw [P_eq_sum N]
    rw [map_sum, map_sum, Polynomial.eval_finsetSum]
    refine Finset.sum_congr rfl fun r _ => ?_
    rw [map_mul, map_pow, hψ_C, hψ_z, mul_pow, ← Polynomial.C_pow, ← mul_assoc,
      ← Polynomial.C_mul, Polynomial.derivative_C_mul_X_pow]; simp; ring
  have hEq : evenProd * (-R.eval 1) =
      ∑ r ∈ Finset.range (2 * N + 1), (r : QPoly) * ((P N).coeff r * evenProd) * (-qVar) ^ r := by
    rw [← hderiv_eval1, hRHS_eval1, Finset.mul_sum]
    exact Finset.sum_congr rfl fun r _ => by ring
  have hcoeff := congrArg (fun f : QPoly => f.coeff (N + 2 * d)) hEq
  have hLHS_c : (evenProd * (-R.eval 1)).coeff (N + 2 * d) =
      (-1 : ℤ) ^ N * ((∏ m ∈ Finset.range N, (1 - qVar ^ (m + 1))) ^ 3).coeff d := by
    have hN1 : N - 1 + 1 = N := by omega
    have hprod_rel : evenProd * (-R.eval 1) =
        Polynomial.C ((-1 : ℤ) ^ N) * (qVar ^ N *
          (evenProd ^ 2 * ∏ j ∈ Finset.range (N - 1), (1 - qVar ^ (2 * (j + 1))))) := by
      rw [hR_eval1]
      have hneg : -((-1 : QPoly) ^ (N - 1)) = Polynomial.C ((-1 : ℤ) ^ N) := by
        conv_rhs => rw [← hN1]; rw [map_pow, map_neg, map_one, pow_succ']; ring
      calc evenProd * -((-1 : QPoly) ^ (N - 1) * qVar ^ N * evenProd *
              ∏ j ∈ Finset.range (N - 1), (1 - qVar ^ (2 * (j + 1))))
          = -((-1 : QPoly) ^ (N - 1)) * (qVar ^ N *
              (evenProd ^ 2 * ∏ j ∈ Finset.range (N - 1), (1 - qVar ^ (2 * (j + 1))))) := by ring
        _ = _ := by rw [hneg]
    rw [hprod_rel, Polynomial.coeff_C_mul]; congr 1
    change (Polynomial.X ^ N * _).coeff (N + 2 * d) = _
    rw [Polynomial.coeff_X_pow_mul', if_pos (by omega), show N + 2 * d - N = 2 * d by omega]
    have hdrop : (evenProd ^ 2 * ∏ j ∈ Finset.range (N - 1), (1 - qVar ^ (2 * (j + 1)))).coeff (2 * d) =
        (evenProd ^ 3).coeff (2 * d) := by
      have hlast : evenProd =
          (∏ j ∈ Finset.range (N - 1), (1 - qVar ^ (2 * (j + 1)))) * (1 - qVar ^ (2 * N)) := by
        dsimp only [evenProd]; conv_lhs => rw [← hN1]; rw [Finset.prod_range_succ, hN1]
      have he3 : evenProd ^ 3 =
          (evenProd ^ 2 * ∏ j ∈ Finset.range (N - 1), (1 - qVar ^ (2 * (j + 1)))) *
            (1 - qVar ^ (2 * N)) := by
        calc evenProd ^ 3 = evenProd ^ 2 * evenProd := by ring
          _ = _ := by rw [hlast]; ring
      rw [he3, mul_sub, mul_one, Polynomial.coeff_sub]
      have h0 : ((evenProd ^ 2 * ∏ j ∈ Finset.range (N - 1), (1 - qVar ^ (2 * (j + 1)))) *
          qVar ^ (2 * N)).coeff (2 * d) = 0 := by
        change (_ * Polynomial.X ^ (2 * N)).coeff (2 * d) = 0
        rw [Polynomial.coeff_mul_X_pow', if_neg (by omega)]
      rw [h0, sub_zero]
    rw [hdrop]
    have hexp2 : evenProd ^ 3 =
        Polynomial.expand ℤ 2 ((∏ m ∈ Finset.range N, (1 - qVar ^ (m + 1))) ^ 3) := by
      rw [map_pow, map_prod]; congr 1
      refine Finset.prod_congr rfl fun m _ => ?_
      rw [map_sub, map_one, map_pow, Polynomial.expand_X, ← pow_mul]
    rw [hexp2, Polynomial.coeff_expand_mul' (by omega)]
  have hRHS_c : (∑ r ∈ Finset.range (2 * N + 1),
      (r : QPoly) * ((P N).coeff r * evenProd) * (-qVar) ^ r).coeff (N + 2 * d) =
      ∑ r ∈ Finset.range (2 * N + 1),
        (r : ℤ) * (-1 : ℤ) ^ r * (if ((r : ℤ) - N).natAbs ^ 2 + r = N + 2 * d then 1 else 0) := by
    rw [Polynomial.finsetSum_coeff]
    refine Finset.sum_congr rfl fun r hr => ?_
    have hrle : r ≤ 2 * N := by have := Finset.mem_range.mp hr; omega
    have hpow : (r : QPoly) * ((P N).coeff r * evenProd) * (-qVar) ^ r =
        Polynomial.C ((r : ℤ) * (-1 : ℤ) ^ r) * (((P N).coeff r * evenProd) * qVar ^ r) := by
      have h1 : (-qVar : QPoly) ^ r = Polynomial.C ((-1 : ℤ) ^ r) * qVar ^ r := by
        rw [show (-qVar : QPoly) = Polynomial.C (-1 : ℤ) * qVar by simp, mul_pow, map_pow]
      rw [h1, map_mul, Polynomial.C_eq_natCast]; ring
    rw [hpow, Polynomial.coeff_C_mul]; congr 1
    change (_ * Polynomial.X ^ r).coeff (N + 2 * d) = _
    rw [Polynomial.coeff_mul_X_pow']
    by_cases hle : r ≤ N + 2 * d
    · rw [if_pos hle]
      set m := N + 2 * d - r
      set k := ((r : ℤ) - N).natAbs
      have hcond : m < k ^ 2 ∨ m < 2 * (N - k + 1) := by
        by_cases hk : k ≤ 2 * d + 1
        · right; omega
        · left; have hm_le : m ≤ 2 * d + k := by omega
          have hk_ge : 2 * d + 2 ≤ k := by omega
          nlinarith
      have hmatch := P_coeff_mul_even_prod_coeff_any N r m hrle hcond
      change ((P N).coeff r * evenProd).coeff m = (Polynomial.X ^ (k ^ 2) : QPoly).coeff m at hmatch
      rw [hmatch, Polynomial.coeff_X_pow]
      split_ifs with h1 h2 h2
      · rfl
      · exfalso; apply h2; omega
      · exfalso; apply h1; omega
      · rfl
    · rw [if_neg hle, if_neg (by omega)]
  rw [hLHS_c, hRHS_c] at hcoeff
  have hzmod := congrArg (Int.cast : ℤ → ZMod 2) hcoeff
  have hneg1 : ∀ a : ℕ, (((-1 : ℤ) ^ a : ℤ) : ZMod 2) = 1 := fun a => by
    rw [Int.cast_pow]; simp [show ((-1 : ℤ) : ZMod 2) = 1 by decide]
  rw [Int.cast_mul, hneg1 N, one_mul, Int.cast_sum] at hzmod
  rw [hzmod]
  have hsimp : (∑ r ∈ Finset.range (2 * N + 1),
      (((r : ℤ) * (-1 : ℤ) ^ r *
        if ((r : ℤ) - N).natAbs ^ 2 + r = N + 2 * d then 1 else 0 : ℤ) : ZMod 2)) =
      ∑ r ∈ Finset.range (2 * N + 1),
        (if ((r : ℤ) - N).natAbs ^ 2 + r = N + 2 * d then (r : ZMod 2) else 0) := by
    refine Finset.sum_congr rfl fun r _ => ?_
    rw [Int.cast_mul, Int.cast_mul, hneg1 r, mul_one, Int.cast_natCast]
    split_ifs <;> simp
  rw [hsimp]
  by_cases hex : ∃ m : ℕ, m * (m + 1) / 2 = d
  · rw [if_pos hex]
    obtain ⟨m, hm⟩ := hex
    have hev : 2 * (m * (m + 1) / 2) = m * (m + 1) :=
      Nat.mul_div_cancel' (Nat.even_mul_succ_self m).two_dvd
    have hm2d : m * (m + 1) = 2 * d := by omega
    have hmle : m + 1 ≤ N := by dsimp only [N]; nlinarith only [hm2d]
    set r₁ : ℕ := N + m
    set r₂ : ℕ := N - (m + 1)
    have hr₁_mem : r₁ ∈ Finset.range (2 * N + 1) := by rw [Finset.mem_range]; omega
    have hr₂_mem : r₂ ∈ Finset.range (2 * N + 1) := by rw [Finset.mem_range]; omega
    have hne12 : r₁ ≠ r₂ := by omega
    have hc1 : ((r₁ : ℤ) - N).natAbs ^ 2 + r₁ = N + 2 * d := by
      have ha : ((r₁ : ℤ) - N).natAbs = m := by omega
      rw [ha]; dsimp only [r₁]; nlinarith only [hm2d]
    have hc2 : ((r₂ : ℤ) - N).natAbs ^ 2 + r₂ = N + 2 * d := by
      have ha : ((r₂ : ℤ) - N).natAbs = m + 1 := by omega
      have hr2_add : r₂ + (m + 1) = N := Nat.sub_add_cancel hmle
      rw [ha]; nlinarith only [hm2d, hr2_add]
    have honly : ∀ r ∈ Finset.range (2 * N + 1), r ≠ r₁ → r ≠ r₂ →
        (if ((r : ℤ) - N).natAbs ^ 2 + r = N + 2 * d then (r : ZMod 2) else 0) = 0 := by
      intro r _ h1 h2; rw [if_neg]; intro hcond
      set k : ℤ := (r : ℤ) - N
      have hkeq : k * (k + 1) = (m : ℤ) * ((m : ℤ) + 1) := by
        have hz : (k.natAbs : ℤ) ^ 2 + (r : ℤ) = (N : ℤ) + 2 * (d : ℤ) := by exact_mod_cast hcond
        have hm' : (m : ℤ) * ((m : ℤ) + 1) = 2 * (d : ℤ) := by exact_mod_cast hm2d
        have hsq : (k.natAbs : ℤ) ^ 2 = k ^ 2 := Int.natAbs_sq k
        have hkdef : k = (r : ℤ) - (N : ℤ) := rfl
        nlinarith only [hz, hm', hsq, hkdef]
      have hfac : (k - m) * (k + m + 1) = 0 := by linarith only [hkeq]
      rcases mul_eq_zero.mp hfac with ha | hb <;> [apply h1; apply h2] <;> omega
    have hpair : ∑ r ∈ Finset.range (2 * N + 1),
        (if ((r : ℤ) - N).natAbs ^ 2 + r = N + 2 * d then (r : ZMod 2) else 0) =
        (r₁ : ZMod 2) + (r₂ : ZMod 2) := by
      have hsub : ({r₁, r₂} : Finset ℕ) ⊆ Finset.range (2 * N + 1) := by
        intro r hr; simp only [Finset.mem_insert, Finset.mem_singleton] at hr
        rcases hr with rfl | rfl <;> assumption
      rw [← Finset.sum_subset hsub]
      · rw [Finset.sum_pair hne12, if_pos hc1, if_pos hc2]
      · intro r hr hnot
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hnot
        exact honly r hr hnot.1 hnot.2
    rw [hpair]
    have hodd : r₁ + r₂ = 2 * (N - 1) + 1 := by omega
    rw [← Nat.cast_add, hodd, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one]
    have h2 : (2 : ZMod 2) = 0 := by decide
    simp [h2]
  · rw [if_neg hex]
    refine Finset.sum_eq_zero fun r _ => ?_
    rw [if_neg]; intro hcond; apply hex
    set k : ℤ := (r : ℤ) - N
    have hkeq : k * (k + 1) = 2 * (d : ℤ) := by
      have hz : (k.natAbs ^ 2 + r : ℤ) = (N + 2 * d : ℤ) := by exact_mod_cast hcond
      nlinarith [Int.natAbs_sq k]
    by_cases h0 : 0 ≤ k
    · set m : ℕ := k.toNat
      have hkm : k = (m : ℤ) := by omega
      rw [hkm] at hkeq
      refine ⟨m, ?_⟩
      have hm' : m * (m + 1) = 2 * d := by exact_mod_cast hkeq
      omega
    · set m : ℕ := (-k).toNat - 1
      have hkm : k = -((m + 1 : ℕ) : ℤ) := by omega
      rw [hkm] at hkeq
      refine ⟨m, ?_⟩
      have hm' : (m : ℤ) * ((m : ℤ) + 1) = 2 * (d : ℤ) := by push_cast at hkeq; linarith
      have hm'' : m * (m + 1) = 2 * d := by exact_mod_cast hm'
      omega

def triPS : PowerSeries (ZMod 2) :=
  PowerSeries.mk fun n => if ∃ m : ℕ, m * (m + 1) / 2 = n then 1 else 0

lemma coeff_mul_one_sub_X_pow_ps {R : Type*} [CommRing R] (g : R⟦X⟧) {m k : ℕ} (hk : m < k) :
    (g * (1 - X ^ k)).coeff m = g.coeff m := by
  rw [mul_sub, mul_one, map_sub, PowerSeries.coeff_mul_X_pow', if_neg (not_le.mpr hk), sub_zero]

lemma coeff_prod_range_eq_pentagonal {R : Type*} [CommRing R] (n D : ℕ) (hD : n ≤ D) :
    (∏ k ∈ Finset.range D, (1 - (X : R⟦X⟧) ^ (k + 1))).coeff n =
      (PowerSeries.pentagonalSeries R).coeff n := by
  have htrim : ∀ K₁ K₂ : ℕ, n ≤ K₁ → K₁ ≤ K₂ →
      (∏ k ∈ Finset.range K₂, (1 - (X : R⟦X⟧) ^ (k + 1))).coeff n =
      (∏ k ∈ Finset.range K₁, (1 - (X : R⟦X⟧) ^ (k + 1))).coeff n := by
    intro K₁ K₂ hn h12
    induction K₂, h12 using Nat.le_induction with
    | base => rfl
    | succ M hM ih =>
      rw [Finset.prod_range_succ, coeff_mul_one_sub_X_pow_ps _ (by omega : n < M + 1), ih]
  have hev := (Filter.tendsto_finset_range.eventually
    (PowerSeries.coeff_prod_one_sub_X_pow_eventually_eq R n))
  rw [Filter.eventually_atTop] at hev
  obtain ⟨M₀, hM₀⟩ := hev
  set M := max D M₀
  rw [← htrim D M hD (le_max_left _ _)]
  exact hM₀ M (le_max_right _ _)

private lemma coeff_mul_eq_of_le {R : Type*} [Semiring R] {f f' g g' : R⟦X⟧} {d : ℕ}
    (hf : ∀ m ≤ d, f.coeff m = f'.coeff m) (hg : ∀ m ≤ d, g.coeff m = g'.coeff m) :
    (f * g).coeff d = (f' * g').coeff d := by
  rw [PowerSeries.coeff_mul, PowerSeries.coeff_mul]
  refine Finset.sum_congr rfl fun p hp => ?_
  have hsum := Finset.HasAntidiagonal.mem_antidiagonal.mp hp
  rw [hf p.1 (by omega), hg p.2 (by omega)]

lemma pentagonal_cube_eq_triPS :
    (PowerSeries.pentagonalSeries (ZMod 2)) ^ 3 = triPS := by
  apply PowerSeries.ext; intro d
  set N := 6 * d + 5
  set P_N : (ZMod 2)⟦X⟧ := ∏ m ∈ Finset.range N, (1 - (X : (ZMod 2)⟦X⟧) ^ (m + 1))
  have hagree : ∀ m ≤ d, (PowerSeries.pentagonalSeries (ZMod 2)).coeff m = P_N.coeff m :=
    fun m hm => (coeff_prod_range_eq_pentagonal m N (by omega)).symm
  have h2 : ∀ m ≤ d,
      (PowerSeries.pentagonalSeries (ZMod 2) * PowerSeries.pentagonalSeries (ZMod 2)).coeff m =
      (P_N * P_N).coeff m := fun m hm =>
    coeff_mul_eq_of_le (fun j hj => hagree j (by omega)) (fun j hj => hagree j (by omega))
  have h3 : ((PowerSeries.pentagonalSeries (ZMod 2)) ^ 3).coeff d = (P_N ^ 3).coeff d := by
    rw [pow_succ, pow_succ, pow_one, pow_succ, pow_succ, pow_one]
    exact coeff_mul_eq_of_le h2 hagree
  rw [h3]
  have hbase : P_N =
      (((∏ m ∈ Finset.range N, (1 - qVar ^ (m + 1))).map (Int.castRingHom (ZMod 2)) :
        Polynomial (ZMod 2)) : (ZMod 2)⟦X⟧) := by
    dsimp only [P_N]
    induction N with
    | zero => simp
    | succ K ih =>
      rw [Finset.prod_range_succ, Finset.prod_range_succ, Polynomial.map_mul,
        Polynomial.coe_mul, ih]
      simp [qVar]
  rw [hbase, ← Polynomial.coe_pow, ← Polynomial.map_pow, Polynomial.coeff_coe,
    Polynomial.coeff_map]
  simpa [triPS] using jacobi_cube_fin_int d

end JacobiCubeMod2

/- ### Section 2: Characteristic-2 Frobenius & partition-pentagonal inverse
Adapted from merged `proofs/PartitionParity.bellaiche_nicolas.odd_explicit.R1.H2.R1.H1.lean`
and `proofs/PartitionParity.kolberg.lean` by @LordMike (Apache-2.0). -/

abbrev partNum (n : ℕ) : ℕ := Nat.partitionNumber n

def partPS : (ZMod 2)⟦X⟧ :=
  PowerSeries.mk fun n => (partNum n : ZMod 2)

lemma partPS_mul_pentagonal : partPS * PowerSeries.pentagonalSeries (ZMod 2) = 1 := by
  let _ : TopologicalSpace (ZMod 2) := ⊥
  have _ : DiscreteTopology (ZMod 2) := ⟨rfl⟩
  have h1 : partPS = ∏' i, ∑' j : ℕ, (X ^ ((i + 1) * j) : (ZMod 2)⟦X⟧) := by
    have := Nat.Partition.powerSeriesMk_card_restricted_eq_tprod (ZMod 2) (fun _ => True)
    simpa [partPS, partNum, Nat.Partition.restricted, Nat.partitionNumber] using this
  have hm : Multipliable (fun i : ℕ => ∑' j : ℕ, (X ^ ((i + 1) * j) : (ZMod 2)⟦X⟧)) := by
    simpa using Nat.Partition.multipliable_powerSeriesMk_card_restricted (ZMod 2) (fun _ => True)
  rw [← tprod_one_sub_X_pow, h1, ← hm.tprod_mul (multipliable_one_sub_X_pow _)]
  have h2 : ∀ i : ℕ, (∑' j : ℕ, (X ^ ((i + 1) * j) : (ZMod 2)⟦X⟧)) * (1 - X ^ (i + 1)) = 1 := by
    intro i
    have := tsum_pow_mul_one_sub_of_constantCoeff_eq_zero (R := ZMod 2)
      (f := (X ^ (i + 1) : (ZMod 2)⟦X⟧)) (by simp)
    simpa [pow_mul] using this
  simp_rw [h2]
  exact tprod_one

lemma char_two_expand (P : (ZMod 2)⟦X⟧) (i : ℕ) :
    P ^ (2 ^ i) = PowerSeries.expand (2 ^ i) (by positivity) P := by
  have f : iterateFrobenius (ZMod 2) 2 i = RingHom.id _ := by
    apply RingHom.ext; intro x
    obtain ⟨n, rfl⟩ := ZMod.natCast_zmod_surjective x
    simp
  have g := MvPowerSeries.map_iterateFrobenius_expand 2 (by decide : 2 ≠ 0) P i
  rw [f, MvPowerSeries.map_id] at g
  exact g.symm

def oddSqPS : (ZMod 2)⟦X⟧ :=
  X * (PowerSeries.pentagonalSeries (ZMod 2)) ^ 24

lemma coeff_oddSqPS (m : ℕ) :
    oddSqPS.coeff m = if ∃ j : ℕ, (2 * j + 1) ^ 2 = m then 1 else 0 := by
  have h24 : (PowerSeries.pentagonalSeries (ZMod 2)) ^ 24 =
      PowerSeries.expand 8 (by decide) triPS := by
    calc (PowerSeries.pentagonalSeries (ZMod 2)) ^ 24
        = ((PowerSeries.pentagonalSeries (ZMod 2)) ^ 3) ^ (2 ^ 3) := by norm_num [← pow_mul]
      _ = triPS ^ (2 ^ 3) := by rw [pentagonal_cube_eq_triPS]
      _ = PowerSeries.expand 8 (by decide) triPS := char_two_expand triPS 3
  unfold oddSqPS
  rw [h24]
  rcases eq_or_ne m 0 with rfl | hm0
  · rw [PowerSeries.coeff_zero_X_mul, eq_comm, if_neg]
    rintro ⟨j, hj⟩
    have hpos : 0 < (2 * j + 1) ^ 2 := by positivity
    omega
  · have hm1 : m = (m - 1) + 1 := by omega
    rw [hm1, PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_expand]
    by_cases h8 : 8 ∣ (m - 1)
    · rw [if_pos h8]
      simp only [triPS, PowerSeries.coeff_mk]
      have hiff : (∃ k : ℕ, k * (k + 1) / 2 = (m - 1) / 8) ↔
          (∃ j : ℕ, (2 * j + 1) ^ 2 = (m - 1) + 1) := by
        constructor
        · rintro ⟨j, hj⟩
          refine ⟨j, ?_⟩
          have hev : 2 * (j * (j + 1) / 2) = j * (j + 1) :=
            Nat.mul_div_cancel' (Nat.even_mul_succ_self j).two_dvd
          have h8m : 8 * ((m - 1) / 8) = m - 1 := Nat.mul_div_cancel' h8
          nlinarith
        · rintro ⟨j, hj⟩
          refine ⟨j, ?_⟩
          have hev : 2 * (j * (j + 1) / 2) = j * (j + 1) :=
            Nat.mul_div_cancel' (Nat.even_mul_succ_self j).two_dvd
          have hsq : (2 * j + 1) ^ 2 = 4 * (j * (j + 1)) + 1 := by ring
          omega
      by_cases hex : ∃ k : ℕ, k * (k + 1) / 2 = (m - 1) / 8
      · rw [if_pos hex, if_pos (hiff.mp hex)]
      · rw [if_neg hex, if_neg (mt hiff.mpr hex)]
    · rw [if_neg h8, if_neg]
      rintro ⟨j, hj⟩
      apply h8
      exact ⟨j * (j + 1) / 2, by
        have hev : 2 * (j * (j + 1) / 2) = j * (j + 1) :=
          Nat.mul_div_cancel' (Nat.even_mul_succ_self j).two_dvd
        nlinarith⟩

lemma map_pentagonalSeries_zmod2 :
    PowerSeries.map (Int.castRingHom (ZMod 2)) (PowerSeries.pentagonalSeries ℤ) =
      PowerSeries.pentagonalSeries (ZMod 2) := by
  ext n
  simp only [PowerSeries.coeff_map, PowerSeries.pentagonalSeries, PowerSeries.coeff_mk]
  split_ifs with h
  · simp [Int.coe_negOnePow]
  · simp

/- ### Section 3: Analytic q-expansion of infinite products & powers on ℍ -/

def prodDisk (a : ℕ) (q : ℂ) : ℂ :=
  ∏' k : ℕ, (1 - (q ^ a) ^ (k + 1))

def prodH (a : ℕ) (τ : ℍ) : ℂ :=
  prodDisk a (Function.Periodic.qParam 1 (τ : ℂ))

def qPowH (s : ℕ) (τ : ℍ) : ℂ :=
  Function.Periodic.qParam 1 (τ : ℂ) ^ s

lemma mapsTo_pow_ball (a : ℕ) (ha : 0 < a) :
    Set.MapsTo (fun q : ℂ => q ^ a) (Metric.ball 0 1) (Metric.ball 0 1) := by
  intro q hq
  simp only [Metric.mem_ball, dist_zero_right, norm_pow] at hq ⊢
  exact pow_lt_one₀ (norm_nonneg _) hq ha.ne'

lemma prodDisk_diffOn (a : ℕ) (ha : 0 < a) :
    DifferentiableOn ℂ (prodDisk a) (Metric.ball 0 1) :=
  ModularForm.differentiableOn_tprod_one_sub_pow.comp (differentiableOn_id.pow a)
    (mapsTo_pow_ball a ha)

lemma prodDisk_zero (a : ℕ) (ha : 0 < a) : prodDisk a 0 = 1 := by
  simp [prodDisk, zero_pow ha.ne']

lemma prodDisk_ne_zero (a : ℕ) (ha : 0 < a) {q : ℂ} (hq : ‖q‖ < 1) : prodDisk a q ≠ 0 := by
  have hqa : ‖q ^ a‖ < 1 := by rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg _) hq ha.ne'
  refine tprod_one_add_ne_zero_of_summable (f := fun k : ℕ => -(q ^ a) ^ (k + 1)) ?_ ?_
  · intro k h0
    have h1 : (q ^ a) ^ (k + 1) = 1 := by linear_combination -h0
    have hnorm := congrArg norm h1
    rw [norm_pow, norm_one] at hnorm
    exact (pow_lt_one₀ (norm_nonneg _) hqa (Nat.succ_ne_zero k)).ne hnorm
  · simpa [summable_nat_add_iff 1] using summable_geometric_of_lt_one (norm_nonneg _) hqa

lemma qParam_one_periodic : Function.Periodic (Function.Periodic.qParam 1) (1 : ℝ) := by
  intro z
  simp only [Function.Periodic.qParam, Complex.ofReal_one, div_one, mul_add, mul_one,
    Complex.exp_add]
  have h1 : cexp (2 * ↑Real.pi * Complex.I) = 1 := by
    simpa only [Nat.cast_one, one_mul] using Complex.exp_nat_mul_two_pi_mul_I 1
  rw [h1, mul_one]

lemma periodic_of_qParam_fn (g : ℂ → ℂ) :
    Function.Periodic ((fun τ : ℍ => g (Function.Periodic.qParam 1 (τ : ℂ))) ∘
      UpperHalfPlane.ofComplex) (1 : ℝ) := by
  intro w
  by_cases hw : 0 < w.im
  · have hw1 : 0 < (w + (1 : ℝ)).im := by simpa using hw
    simp only [Function.comp_apply, ofComplex_apply_of_im_pos hw1, ofComplex_apply_of_im_pos hw,
      UpperHalfPlane.coe_mk]
    rw [qParam_one_periodic w]
  · have hw0 : w.im ≤ 0 := not_lt.mp hw
    have hw1 : (w + (1 : ℝ)).im ≤ 0 := by simpa using hw0
    rw [Function.comp_apply, Function.comp_apply, ofComplex_apply_of_im_nonpos hw1,
      ofComplex_apply_of_im_nonpos hw0]

lemma cuspFunction_eqOn_of_disk (g : ℂ → ℂ)
    (hg_diff : DifferentiableOn ℂ g (Metric.ball 0 1)) :
    let f : ℍ → ℂ := fun τ => g (Function.Periodic.qParam 1 (τ : ℂ))
    Set.EqOn (UpperHalfPlane.cuspFunction 1 f) g (Metric.ball 0 1) ∧
      AnalyticAt ℂ (UpperHalfPlane.cuspFunction 1 f) 0 := by
  intro f
  have hper : Function.Periodic (f ∘ UpperHalfPlane.ofComplex) 1 := periodic_of_qParam_fn g
  have hmdiff : MDiff f := by
    rw [UpperHalfPlane.mdifferentiable_iff]
    intro z hz
    have hq : Function.Periodic.qParam 1 z ∈ Metric.ball (0 : ℂ) 1 := by
      simpa using UpperHalfPlane.norm_qParam_lt_one 1 ⟨z, hz⟩
    exact ((hg_diff.differentiableAt (Metric.isOpen_ball.mem_nhds hq)).comp z
      (by fun_prop)).differentiableWithinAt.congr
      (fun w hw => by simp [f, ofComplex_apply_of_im_pos hw])
      (by simp [f, ofComplex_apply_of_im_pos hz])
  have htend : Tendsto f atImInfty (𝓝 (g 0)) := by
    have hc0 : ContinuousAt g 0 :=
      hg_diff.continuousOn.continuousAt (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self one_pos))
    exact hc0.tendsto.comp (UpperHalfPlane.qParam_tendsto_atImInfty one_pos)
  have hbdd : IsBoundedAtImInfty f := htend.isBigO_one ℝ
  have hana : AnalyticAt ℂ (UpperHalfPlane.cuspFunction 1 f) 0 :=
    UpperHalfPlane.analyticAt_cuspFunction_zero one_pos hper hmdiff hbdd
  refine ⟨?_, hana⟩
  intro q hq
  by_cases hq0 : q = 0
  · subst hq0
    rw [UpperHalfPlane.cuspFunction_apply_zero one_pos hana hper]
    exact htend.limUnder_eq
  · have him := Function.Periodic.im_invQParam_pos_of_norm_lt_one one_pos
      (by simpa using hq) hq0
    simp [UpperHalfPlane.cuspFunction, Function.Periodic.cuspFunction_eq_of_nonzero 1 _ hq0,
      ofComplex_apply_of_im_pos him, f, Function.Periodic.qParam_right_inv one_ne_zero hq0]

-- Adapted from merged proofs/CongruentNumber.Tunnell_even.R1.H1.R1.H1.lean (Apache-2.0)
lemma deriv_eval_poly (p : Polynomial ℂ) :
    deriv (fun z => p.eval z) = fun z => p.derivative.eval z :=
  funext fun z => (p.hasDerivAt z).deriv

lemma taylor_of_convergent_polynomials (P : ℕ → Polynomial ℂ) (g : ℂ → ℂ)
    (h : TendstoLocallyUniformlyOn (fun D z => (P D).eval z) g atTop (Metric.ball 0 1))
    (m : ℕ) (c : ℂ) (hst : ∀ D ≥ m, (P D).coeff m = c) :
    (m.factorial : ℂ)⁻¹ * iteratedDeriv m g 0 = c := by
  have iter (j : ℕ) : TendstoLocallyUniformlyOn
      (fun D z => (Polynomial.derivative^[j] (P D)).eval z) (iteratedDeriv j g)
      atTop (Metric.ball 0 1) := by
    induction j with
    | zero => simpa using h
    | succ j ih =>
      have h' := ih.deriv (Eventually.of_forall fun D =>
        (Polynomial.derivative^[j] (P D)).differentiableOn) Metric.isOpen_ball
      simpa only [iteratedDeriv_succ, Function.comp_def, deriv_eval_poly,
        Function.iterate_succ_apply'] using h'
  have ht := (iter m).tendsto_at (Metric.mem_ball_self one_pos)
  have hconst : ∀ᶠ D in atTop, (Polynomial.derivative^[m] (P D)).eval 0 = (m.factorial : ℂ) * c := by
    filter_upwards [eventually_ge_atTop m] with D hD
    rw [← Polynomial.coeff_zero_eq_eval_zero, Polynomial.coeff_iterate_derivative]
    simp [hst D hD, mul_comm, Nat.descFactorial_self]
  have hev : iteratedDeriv m g 0 = (m.factorial : ℂ) * c :=
    tendsto_nhds_unique ht (tendsto_nhds_of_eventually_eq hconst)
  rw [hev, ← mul_assoc, inv_mul_cancel₀ (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m)), one_mul]

lemma prodH_qExpansion (a : ℕ) (ha : 0 < a) :
    AnalyticAt ℂ (UpperHalfPlane.cuspFunction 1 (prodH a)) 0 ∧
      UpperHalfPlane.qExpansion 1 (prodH a) =
        PowerSeries.map (Int.castRingHom ℂ)
          (PowerSeries.expand a ha.ne' (PowerSeries.pentagonalSeries ℤ)) := by
  obtain ⟨heqOn, hana⟩ := cuspFunction_eqOn_of_disk (prodDisk a) (prodDisk_diffOn a ha)
  refine ⟨hana, ?_⟩
  ext m
  rw [UpperHalfPlane.qExpansion_coeff, PowerSeries.coeff_map]
  have hiter : iteratedDeriv m (UpperHalfPlane.cuspFunction 1 (prodH a)) 0 =
      iteratedDeriv m (prodDisk a) 0 := by
    unfold prodH
    exact (Filter.eventuallyEq_of_mem (Metric.ball_mem_nhds 0 one_pos) heqOn).iteratedDeriv_eq m
  rw [hiter]
  let P_int (D : ℕ) : Polynomial ℤ :=
    Polynomial.expand ℤ a (∏ k ∈ Finset.range D, (1 - (Polynomial.X : Polynomial ℤ) ^ (k + 1)))
  have hunif : TendstoLocallyUniformlyOn
      (fun D q => ((P_int D).map (Int.castRingHom ℂ)).eval q)
      (prodDisk a) atTop (Metric.ball 0 1) := by
    have hbase := (ModularForm.multipliableLocallyUniformlyOn_one_sub_pow.comp
      (fun q : ℂ => q ^ a) (mapsTo_pow_ball a ha) (by fun_prop)).hasProdLocallyUniformlyOn.tendstoLocallyUniformlyOn_finsetRange
    refine hbase.congr fun D q _ => ?_
    simp only [P_int, Polynomial.map_expand, Polynomial.expand_eval, Polynomial.map_prod,
      Polynomial.map_sub, Polynomial.map_one, Polynomial.map_pow, Polynomial.map_X,
      Polynomial.eval_prod, Polynomial.eval_sub, Polynomial.eval_one, Polynomial.eval_pow,
      Polynomial.eval_X]
  refine taylor_of_convergent_polynomials (fun D => (P_int D).map (Int.castRingHom ℂ))
    (prodDisk a) hunif m _ fun D hD => ?_
  rw [Polynomial.coeff_map]; congr 1
  dsimp only [P_int]
  rw [Polynomial.coeff_expand ha, PowerSeries.coeff_expand]
  split_ifs with hdvd
  · have hle : m / a ≤ D := (Nat.div_le_self m a).trans hD
    have hps := coeff_prod_range_eq_pentagonal (R := ℤ) (m / a) D hle
    have hcoe : ∀ K : ℕ, (∏ k ∈ Finset.range K, (1 - (X : ℤ⟦X⟧) ^ (k + 1))) =
        ((∏ k ∈ Finset.range K, (1 - (Polynomial.X : Polynomial ℤ) ^ (k + 1)) : Polynomial ℤ) : ℤ⟦X⟧) := by
      intro K
      induction K with
      | zero => simp
      | succ K ih => rw [Finset.prod_range_succ, Finset.prod_range_succ, Polynomial.coe_mul, ih]; simp
    rw [hcoe D, Polynomial.coeff_coe] at hps
    exact hps
  · rfl

lemma qPowH_qExpansion (s : ℕ) :
    AnalyticAt ℂ (UpperHalfPlane.cuspFunction 1 (qPowH s)) 0 ∧
      UpperHalfPlane.qExpansion 1 (qPowH s) =
        PowerSeries.map (Int.castRingHom ℂ) ((X : ℤ⟦X⟧) ^ s) := by
  obtain ⟨heqOn, hana⟩ := cuspFunction_eqOn_of_disk (fun q : ℂ => q ^ s)
    (differentiableOn_id.pow s)
  refine ⟨hana, ?_⟩
  ext m
  rw [UpperHalfPlane.qExpansion_coeff, PowerSeries.coeff_map]
  have hiter : iteratedDeriv m (UpperHalfPlane.cuspFunction 1 (qPowH s)) 0 =
      iteratedDeriv m (fun q : ℂ => q ^ s) 0 := by
    unfold qPowH
    exact (Filter.eventuallyEq_of_mem (Metric.ball_mem_nhds 0 one_pos) heqOn).iteratedDeriv_eq m
  rw [hiter]
  have hunif : TendstoLocallyUniformlyOn
      (fun (_ : ℕ) (q : ℂ) => ((Polynomial.X ^ s : Polynomial ℂ)).eval q)
      (fun q : ℂ => q ^ s) atTop (Metric.ball 0 1) := by
    simp only [Polynomial.eval_pow, Polynomial.eval_X]
    intro u hu x _
    exact ⟨Set.univ, Filter.univ_mem, .of_forall fun _ y _ => refl_mem_uniformity hu⟩
  refine taylor_of_convergent_polynomials (fun _ => Polynomial.X ^ s) (fun q => q ^ s)
    hunif m _ fun _ _ => ?_
  simp [Polynomial.coeff_X_pow, PowerSeries.coeff_X_pow]

lemma qExpansion_pow_nat (f : ℍ → ℂ) (hf : AnalyticAt ℂ (UpperHalfPlane.cuspFunction 1 f) 0) :
    ∀ n : ℕ, AnalyticAt ℂ (UpperHalfPlane.cuspFunction 1 (f ^ n)) 0 ∧
      UpperHalfPlane.qExpansion 1 (f ^ n) = (UpperHalfPlane.qExpansion 1 f) ^ n := by
  intro n
  induction n with
  | zero =>
    have h1 : (f ^ 0 : ℍ → ℂ) = qPowH 0 := by ext τ; simp [qPowH]
    rw [h1]
    obtain ⟨ha0, hq0⟩ := qPowH_qExpansion 0
    exact ⟨ha0, by simpa using hq0⟩
  | succ n ih =>
    rw [pow_succ, pow_succ]
    have hmul_c : UpperHalfPlane.cuspFunction 1 (f ^ n * f) =
        UpperHalfPlane.cuspFunction 1 (f ^ n) * UpperHalfPlane.cuspFunction 1 f :=
      UpperHalfPlane.cuspFunction_mul ih.1.continuousAt hf.continuousAt
    refine ⟨hmul_c ▸ ih.1.mul hf, ?_⟩
    rw [UpperHalfPlane.qExpansion_mul ih.1 hf, ih.2]

/- ### Section 4: Extracting integer coefficients `b` and proving mod-2 convolution parity -/

lemma qParam_dilate_nat (a : ℕ) (z : ℂ) :
    Function.Periodic.qParam 1 ((a : ℂ) * z) = Function.Periodic.qParam 1 z ^ a := by
  simp only [Function.Periodic.qParam, Complex.ofReal_one, div_one, ← Complex.exp_nat_mul]
  congr 1; ring

lemma qParam24_mul24 (a : ℕ) (z : ℂ) :
    Function.Periodic.qParam 24 ((24 * a : ℕ) * z) = Function.Periodic.qParam 1 z ^ a := by
  simp only [Function.Periodic.qParam, Complex.ofReal_one, div_one, ← Complex.exp_nat_mul]
  congr 1; push_cast; ring

lemma eta_mul24_eq (a : ℕ) (z : ℂ) :
    ModularForm.eta (((24 * a : ℕ) : ℂ) * z) =
      Function.Periodic.qParam 1 z ^ a * prodDisk (24 * a) (Function.Periodic.qParam 1 z) := by
  unfold ModularForm.eta prodDisk
  rw [qParam24_mul24 a z]
  congr 1
  apply tprod_congr
  intro k
  rw [ModularForm.eta_q, qParam_dilate_nat (24 * a) z]

lemma discriminant_mul24_eq (t : ℕ) (z : ℍ) (hz24 : ℍ) (hh : (hz24 : ℂ) = ((24 * t : ℕ) : ℂ) * (z : ℂ)) :
    ModularForm.discriminant hz24 =
      Function.Periodic.qParam 1 (z : ℂ) ^ (24 * t) *
        (prodH (24 * t) z) ^ 24 := by
  rw [ModularForm.discriminant_eq_q_prod hz24]
  have hq1 : Function.Periodic.qParam 1 (hz24 : ℂ) = Function.Periodic.qParam 1 (z : ℂ) ^ (24 * t) := by
    rw [hh, qParam_dilate_nat (24 * t) (z : ℂ)]
  have hprod : (∏' k : ℕ, (1 - ModularForm.eta_q k (hz24 : ℂ)) ^ 24) = (prodH (24 * t) z) ^ 24 := by
    have hq_lt : ‖Function.Periodic.qParam 1 (z : ℂ) ^ (24 * t)‖ < 1 := by
      rw [← hq1]; simpa using UpperHalfPlane.norm_qParam_lt_one 1 hz24
    have hm := ModularForm.multipliable_one_sub_pow hq_lt
    have hterm : (∏' k : ℕ, (1 - ModularForm.eta_q k (hz24 : ℂ)) ^ 24) =
        ∏' k : ℕ, (1 - (Function.Periodic.qParam 1 (z : ℂ) ^ (24 * t)) ^ (k + 1)) ^ 24 := by
      apply tprod_congr
      intro k
      rw [ModularForm.eta_q, hh, qParam_dilate_nat (24 * t) (z : ℂ)]
    rw [hterm]
    unfold prodH prodDisk
    exact hm.tprod_pow 24
  rw [hq1, hprod]

theorem qExpansion_and_parity (r t : ℕ) (ht : 0 < t) (hr : r < t) :
    let u := t + 6
    let d := 2 ^ u
    ∀ (f : ℍ → ℂ) (z24t z24 z48 : ℍ → ℍ),
      (∀ τ : ℍ, (z24t τ : ℂ) = ((24 * t : ℕ) : ℂ) * (τ : ℂ)) →
      (∀ τ : ℍ, (z24 τ : ℂ) = ((24 : ℕ) : ℂ) * (τ : ℂ)) →
      (∀ τ : ℍ, (z48 τ : ℂ) = ((48 : ℕ) : ℂ) * (τ : ℂ)) →
      (∀ τ : ℍ, f τ = ModularForm.discriminant (z24t τ) ^ d *
        (ModularForm.eta (z24 τ : ℂ) / ModularForm.eta (z48 τ : ℂ))) →
      AnalyticAt ℂ (UpperHalfPlane.cuspFunction 1 f) 0 →
      ∃ b : ℕ → ℤ,
        (∀ m : ℕ, (UpperHalfPlane.qExpansion 1 f).coeff m = (b m : ℂ)) ∧
        (∀ n : ℕ, 1 ≤ n →
          Odd (∑ j ∈ (Finset.range (n + 1)).filter (fun j => d * (2 * j + 1) ^ 2 ≤ n),
            partNum (r + t * (n - d * (2 * j + 1) ^ 2))) →
          Odd (b (24 * (r + t * n) - 1))) := by
  intro u d f z24t z24 z48 hz24t hz24 hz48 hf hanaF
  have hd_pos : 0 < d := by positivity
  have h24td_pos : 1 ≤ 24 * t * d := by nlinarith
  have hpt : prodH 48 * f =
      qPowH (24 * t * d - 1) * (prodH (24 * t)) ^ (24 * d) * prodH 24 := by
    ext τ
    simp only [Pi.mul_apply, Pi.pow_apply]
    rw [hf τ, discriminant_mul24_eq t τ (z24t τ) (hz24t τ), hz24 τ, hz48 τ]
    have he24 := eta_mul24_eq 1 (τ : ℂ)
    have he48 := eta_mul24_eq 2 (τ : ℂ)
    simp only [Nat.mul_one, show 24 * 2 = 48 by decide] at he24 he48
    rw [he24, he48]
    set q : ℂ := Function.Periodic.qParam 1 (τ : ℂ)
    have hq_ne : q ≠ 0 := Function.Periodic.qParam_ne_zero (τ : ℂ)
    have hq_lt : ‖q‖ < 1 := by simpa [q] using UpperHalfPlane.norm_qParam_lt_one 1 τ
    have hp48_ne : prodDisk 48 q ≠ 0 := prodDisk_ne_zero 48 (by decide) hq_lt
    have hqp : (q ^ (24 * t)) ^ d = q ^ (24 * t * d - 1) * q := by
      conv_lhs => rw [← pow_mul, ← Nat.sub_add_cancel h24td_pos, pow_succ]
    change prodDisk 48 q * ((q ^ (24 * t) * prodH (24 * t) τ ^ 24) ^ d *
        ((q ^ 1 * prodDisk 24 q) / (q ^ 2 * prodDisk 48 q))) =
      q ^ (24 * t * d - 1) * prodH (24 * t) τ ^ (24 * d) * prodDisk 24 q
    rw [mul_pow, hqp, ← pow_mul, pow_one, sq]
    generalize q ^ (24 * t * d - 1) = qP
    generalize prodH (24 * t) τ ^ (24 * d) = pT
    field_simp [hq_ne, hp48_ne]
  obtain ⟨hana48, hq48⟩ := prodH_qExpansion 48 (by decide)
  obtain ⟨hana24, hq24⟩ := prodH_qExpansion 24 (by decide)
  obtain ⟨hana24t, hq24t⟩ := prodH_qExpansion (24 * t) (by positivity)
  obtain ⟨hanaPow, hqPow⟩ := qPowH_qExpansion (24 * t * d - 1)
  obtain ⟨hana24t_pow, hq24t_pow⟩ := qExpansion_pow_nat (prodH (24 * t)) hana24t (24 * d)
  have hana_lhs12 : AnalyticAt ℂ
      (UpperHalfPlane.cuspFunction 1 (qPowH (24 * t * d - 1) * prodH (24 * t) ^ (24 * d))) 0 := by
    rw [UpperHalfPlane.cuspFunction_mul hanaPow.continuousAt hana24t_pow.continuousAt]
    exact hanaPow.mul hana24t_pow
  let E_int : ℤ⟦X⟧ := PowerSeries.pentagonalSeries ℤ
  let P2 : ℤ⟦X⟧ := PowerSeries.expand 48 (by decide) E_int
  let P1 : ℤ⟦X⟧ := (X : ℤ⟦X⟧) ^ (24 * t * d - 1) *
    (PowerSeries.expand (24 * t) (by positivity) E_int) ^ (24 * d) *
    PowerSeries.expand 24 (by decide) E_int
  have hqEqC : PowerSeries.map (Int.castRingHom ℂ) P2 * UpperHalfPlane.qExpansion 1 f =
      PowerSeries.map (Int.castRingHom ℂ) P1 := by
    have hL := UpperHalfPlane.qExpansion_mul hana48 hanaF
    rw [hpt, UpperHalfPlane.qExpansion_mul hana_lhs12 hana24,
      UpperHalfPlane.qExpansion_mul hanaPow hana24t_pow,
      hqPow, hq24t_pow, hq24t, hq24, hq48] at hL
    dsimp only [P1, P2, E_int]
    have hpow_map :
        PowerSeries.map (Int.castRingHom ℂ)
          ((PowerSeries.expand (24 * t) (by positivity) (PowerSeries.pentagonalSeries ℤ)) ^ (24 * d)) =
        (PowerSeries.map (Int.castRingHom ℂ)
          (PowerSeries.expand (24 * t) (by positivity) (PowerSeries.pentagonalSeries ℤ))) ^ (24 * d) :=
      map_pow _ _ _
    rw [map_mul, map_mul, hpow_map]
    exact hL.symm
  have hP2_c0 : PowerSeries.constantCoeff P2 = 1 := by
    rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply]
    dsimp only [P2, E_int]
    rw [PowerSeries.coeff_expand, if_pos (dvd_zero 48), Nat.zero_div]
    have h0 : (0 : ℕ) = pentagonal 0 := by simp [pentagonal]
    rw [h0, PowerSeries.coeff_pentagonalSeries_pentagonal]
    simp
  have hP2_unit : IsUnit P2 := by
    rw [PowerSeries.isUnit_iff_constantCoeff, hP2_c0]
    exact isUnit_one
  let B_ps : ℤ⟦X⟧ := ↑(hP2_unit.unit⁻¹) * P1
  have hP2_mul_B : P2 * B_ps = P1 := by
    dsimp only [B_ps]
    rw [← mul_assoc]
    have hinv : P2 * ↑(hP2_unit.unit⁻¹) = 1 := hP2_unit.mul_val_inv
    rw [hinv, one_mul]
  let b : ℕ → ℤ := fun m => B_ps.coeff m
  have hb_qexp : ∀ m : ℕ, (UpperHalfPlane.qExpansion 1 f).coeff m = (b m : ℂ) := by
    have hmap_unit : IsUnit (PowerSeries.map (Int.castRingHom ℂ) P2) := hP2_unit.map _
    have hmap_eq : PowerSeries.map (Int.castRingHom ℂ) P2 * UpperHalfPlane.qExpansion 1 f =
        PowerSeries.map (Int.castRingHom ℂ) P2 * PowerSeries.map (Int.castRingHom ℂ) B_ps := by
      rw [hqEqC, ← map_mul, hP2_mul_B]
    have hQ_eq : UpperHalfPlane.qExpansion 1 f = PowerSeries.map (Int.castRingHom ℂ) B_ps :=
      hmap_unit.mul_left_cancel hmap_eq
    intro m
    rw [hQ_eq, PowerSeries.coeff_map]
    rfl
  refine ⟨b, hb_qexp, ?_⟩
  -- Modulo-2 reduction in (ZMod 2)⟦X⟧
  have hmod2_rel := congrArg (PowerSeries.map (Int.castRingHom (ZMod 2))) hP2_mul_B
  let B2 : (ZMod 2)⟦X⟧ := PowerSeries.map (Int.castRingHom (ZMod 2)) B_ps
  let E2 : (ZMod 2)⟦X⟧ := PowerSeries.pentagonalSeries (ZMod 2)
  have hP2_mod2 : PowerSeries.map (Int.castRingHom (ZMod 2)) P2 =
      (PowerSeries.expand 24 (by decide) E2) ^ 2 := by
    dsimp only [P2, E_int]
    rw [PowerSeries.map_expand, map_pentagonalSeries_zmod2]
    have hsq : (PowerSeries.expand 24 (by decide) E2) ^ 2 =
        PowerSeries.expand 2 (by decide) (PowerSeries.expand 24 (by decide) E2) :=
      char_two_expand (PowerSeries.expand 24 (by decide) E2) 1
    rw [hsq]
    exact PowerSeries.expand_mul 2 (by decide) 24 (by decide) E2
  have hP1_mod2 : PowerSeries.map (Int.castRingHom (ZMod 2)) P1 =
      (X : (ZMod 2)⟦X⟧) ^ (24 * t * d - 1) *
        (PowerSeries.expand (24 * t) (by positivity) E2) ^ (24 * d) *
        PowerSeries.expand 24 (by decide) E2 := by
    dsimp only [P1, E_int]
    have hX_map : PowerSeries.map (Int.castRingHom (ZMod 2)) ((X : ℤ⟦X⟧) ^ (24 * t * d - 1)) =
        (X : (ZMod 2)⟦X⟧) ^ (24 * t * d - 1) := by
      rw [map_pow, PowerSeries.map_X]
    have hE_map : PowerSeries.map (Int.castRingHom (ZMod 2))
        ((PowerSeries.expand (24 * t) (by positivity) (PowerSeries.pentagonalSeries ℤ)) ^ (24 * d)) =
        (PowerSeries.expand (24 * t) (by positivity) E2) ^ (24 * d) := by
      rw [map_pow, PowerSeries.map_expand, map_pentagonalSeries_zmod2]
    rw [map_mul, map_mul, hX_map, hE_map, PowerSeries.map_expand, map_pentagonalSeries_zmod2]
  rw [map_mul, hP2_mod2, hP1_mod2] at hmod2_rel
  have hexp_inv : PowerSeries.expand 24 (by decide) partPS *
      PowerSeries.expand 24 (by decide) E2 = 1 := by
    rw [← map_mul, partPS_mul_pentagonal, map_one]
  have hXB2 : (X : (ZMod 2)⟦X⟧) * B2 =
      PowerSeries.expand (24 * t * d) (by positivity) oddSqPS *
        PowerSeries.expand 24 (by decide) partPS := by
    have hmul := congrArg (fun S : (ZMod 2)⟦X⟧ =>
      (X : (ZMod 2)⟦X⟧) * (PowerSeries.expand 24 (by decide) partPS) ^ 2 * S) hmod2_rel
    have hlhs : (X : (ZMod 2)⟦X⟧) * (PowerSeries.expand 24 (by decide) partPS) ^ 2 *
        ((PowerSeries.expand 24 (by decide) E2) ^ 2 * B2) = X * B2 := by
      calc (X : (ZMod 2)⟦X⟧) * (PowerSeries.expand 24 (by decide) partPS) ^ 2 *
              ((PowerSeries.expand 24 (by decide) E2) ^ 2 * B2)
          = X * ((PowerSeries.expand 24 (by decide) partPS *
              PowerSeries.expand 24 (by decide) E2) ^ 2) * B2 := by ring
        _ = X * B2 := by rw [hexp_inv, one_pow, mul_one]
    have hodd_exp : PowerSeries.expand (24 * t * d) (by positivity) oddSqPS =
        (X : (ZMod 2)⟦X⟧) ^ (24 * t * d) *
          (PowerSeries.expand (24 * t) (by positivity) E2) ^ (24 * d) := by
      have hd_pow : oddSqPS ^ d = PowerSeries.expand d hd_pos.ne' oddSqPS := by
        simpa only [d] using char_two_expand oddSqPS u
      have hmul_exp : PowerSeries.expand (24 * t * d) (by positivity) oddSqPS =
          PowerSeries.expand (24 * t) (by positivity) (PowerSeries.expand d hd_pos.ne' oddSqPS) :=
        PowerSeries.expand_mul (24 * t) (by positivity) d hd_pos.ne' oddSqPS
      rw [hmul_exp, ← hd_pow]
      unfold oddSqPS
      rw [mul_pow, ← pow_mul, map_mul, map_pow, map_pow, PowerSeries.expand_X, ← pow_mul]
    have hrhs : (X : (ZMod 2)⟦X⟧) * (PowerSeries.expand 24 (by decide) partPS) ^ 2 *
        ((X : (ZMod 2)⟦X⟧) ^ (24 * t * d - 1) *
          (PowerSeries.expand (24 * t) (by positivity) E2) ^ (24 * d) *
          PowerSeries.expand 24 (by decide) E2) =
        PowerSeries.expand (24 * t * d) (by positivity) oddSqPS *
          PowerSeries.expand 24 (by decide) partPS := by
      have hxpow : (X : (ZMod 2)⟦X⟧) * X ^ (24 * t * d - 1) = X ^ (24 * t * d) := by
        rw [← pow_succ', Nat.sub_add_cancel h24td_pos]
      calc (X : (ZMod 2)⟦X⟧) * (PowerSeries.expand 24 (by decide) partPS) ^ 2 *
              (X ^ (24 * t * d - 1) *
                (PowerSeries.expand (24 * t) (by positivity) E2) ^ (24 * d) *
                PowerSeries.expand 24 (by decide) E2)
          = ((X * X ^ (24 * t * d - 1)) *
              (PowerSeries.expand (24 * t) (by positivity) E2) ^ (24 * d)) *
              (PowerSeries.expand 24 (by decide) partPS *
                PowerSeries.expand 24 (by decide) E2) *
              PowerSeries.expand 24 (by decide) partPS := by ring
        _ = PowerSeries.expand (24 * t * d) (by positivity) oddSqPS *
              PowerSeries.expand 24 (by decide) partPS := by
            rw [hxpow, ← hodd_exp, hexp_inv, mul_one]
    rw [hlhs, hrhs] at hmul
    exact hmul
  intro n hn1 hodd_sum
  set M := 24 * (r + t * n)
  have hM_pos : 1 ≤ M := by dsimp [M]; nlinarith only [ht, hn1]
  have hcoeff := congrArg (fun S : (ZMod 2)⟦X⟧ => S.coeff M) hXB2
  have hlhs_c : ((X : (ZMod 2)⟦X⟧) * B2).coeff M = (b (M - 1) : ZMod 2) := by
    have hM1 : M = (M - 1) + 1 := (Nat.sub_add_cancel hM_pos).symm
    conv_lhs => rw [hM1]
    rw [PowerSeries.coeff_succ_X_mul]
    dsimp only [B2, b]
    rw [PowerSeries.coeff_map]
    rfl
  rw [hlhs_c, PowerSeries.coeff_mul] at hcoeff
  clear hpt hana48 hq48 hana24 hq24 hana24t hq24t hanaPow hqPow hana24t_pow hq24t_pow
    hana_lhs12 hqEqC hP2_c0 hP2_mul_B hb_qexp hmod2_rel hP2_mod2 hP1_mod2 hexp_inv hXB2
  let Jset : Finset ℕ := (Finset.range (n + 1)).filter (fun j => d * (2 * j + 1) ^ 2 ≤ n)
  let φ : ℕ → ℕ × ℕ := fun j =>
    (24 * t * d * (2 * j + 1) ^ 2, 24 * (r + t * (n - d * (2 * j + 1) ^ 2)))
  have hφ_mem : ∀ j ∈ Jset, φ j ∈ Finset.HasAntidiagonal.antidiagonal M := by
    intro j hj
    have hjle : d * (2 * j + 1) ^ 2 ≤ n := (Finset.mem_filter.mp hj).2
    rw [Finset.HasAntidiagonal.mem_antidiagonal]
    dsimp only [φ, M]
    have hsub : n - d * (2 * j + 1) ^ 2 + d * (2 * j + 1) ^ 2 = n := Nat.sub_add_cancel hjle
    calc 24 * t * d * (2 * j + 1) ^ 2 + 24 * (r + t * (n - d * (2 * j + 1) ^ 2))
        = 24 * (r + t * (n - d * (2 * j + 1) ^ 2 + d * (2 * j + 1) ^ 2)) := by ring
      _ = 24 * (r + t * n) := by rw [hsub]
  have hφ_inj : ∀ j₁ ∈ Jset, ∀ j₂ ∈ Jset, φ j₁ = φ j₂ → j₁ = j₂ := by
    intro j₁ _ j₂ _ heq
    have h1 := congrArg Prod.fst heq
    dsimp only [φ] at h1
    have hpos24td : 0 < 24 * t * d := by positivity
    have hsq : (2 * j₁ + 1) ^ 2 = (2 * j₂ + 1) ^ 2 := Nat.eq_of_mul_eq_mul_left hpos24td h1
    nlinarith only [hsq]
  have hsum_eq :
      (∑ p ∈ Finset.HasAntidiagonal.antidiagonal M,
        (PowerSeries.expand (24 * t * d) (by positivity) oddSqPS).coeff p.1 *
          (PowerSeries.expand 24 (by decide) partPS).coeff p.2) =
      ∑ j ∈ Jset, (partNum (r + t * (n - d * (2 * j + 1) ^ 2)) : ZMod 2) := by
    rw [← Finset.sum_subset (Finset.image_subset_iff.mpr hφ_mem)]
    · rw [Finset.sum_image hφ_inj]
      refine Finset.sum_congr rfl fun j hj => ?_
      dsimp only [φ]
      have hdiv1 : 24 * t * d ∣ 24 * t * d * (2 * j + 1) ^ 2 := dvd_mul_right _ _
      have hdiv2 : 24 ∣ 24 * (r + t * (n - d * (2 * j + 1) ^ 2)) := dvd_mul_right _ _
      rw [PowerSeries.coeff_expand, if_pos hdiv1,
        Nat.mul_div_cancel_left _ (by positivity), coeff_oddSqPS, if_pos ⟨j, rfl⟩, one_mul,
        PowerSeries.coeff_expand, if_pos hdiv2,
        Nat.mul_div_cancel_left _ (by decide)]
      simp only [partPS, PowerSeries.coeff_mk]
    · intro p hp hnot
      rw [PowerSeries.coeff_expand, PowerSeries.coeff_expand]
      by_cases h1 : 24 * t * d ∣ p.1
      · by_cases h2 : 24 ∣ p.2
        · rw [if_pos h1, if_pos h2]
          by_cases hsq : ∃ j : ℕ, (2 * j + 1) ^ 2 = p.1 / (24 * t * d)
          · exfalso; apply hnot
            obtain ⟨j, hj⟩ := hsq
            have hp1 : p.1 = 24 * t * d * (2 * j + 1) ^ 2 := by
              rw [hj]; exact (Nat.mul_div_cancel' h1).symm
            obtain ⟨a, hp2⟩ := h2
            have hsumM : p.1 + p.2 = 24 * (r + t * n) := Finset.HasAntidiagonal.mem_antidiagonal.mp hp
            have h24eq : t * (d * (2 * j + 1) ^ 2) + a = r + t * n := by
              apply Nat.eq_of_mul_eq_mul_left (by decide : 0 < 24)
              calc 24 * (t * (d * (2 * j + 1) ^ 2) + a)
                  = 24 * t * d * (2 * j + 1) ^ 2 + 24 * a := by ring
                _ = 24 * (r + t * n) := by rw [← hp1, ← hp2, hsumM]
            have hd_le_n : d * (2 * j + 1) ^ 2 ≤ n := by
              by_contra hgt
              have hge : n + 1 ≤ d * (2 * j + 1) ^ 2 := by omega
              have hmul : t * n + t ≤ t * (d * (2 * j + 1) ^ 2) := by
                simpa [Nat.mul_add] using Nat.mul_le_mul_left t hge
              omega
            have hj_lt : j < n + 1 := by
              have h1_le : j ≤ (2 * j + 1) ^ 2 := by nlinarith only []
              have h2_le : (2 * j + 1) ^ 2 ≤ d * (2 * j + 1) ^ 2 := Nat.le_mul_of_pos_left _ hd_pos
              omega
            have ha_eq : a = r + t * (n - d * (2 * j + 1) ^ 2) := by
              have hsub : t * (n - d * (2 * j + 1) ^ 2) + t * (d * (2 * j + 1) ^ 2) = t * n := by
                rw [← Nat.mul_add, Nat.sub_add_cancel hd_le_n]
              omega
            refine Finset.mem_image.mpr ⟨j, Finset.mem_filter.mpr
              ⟨Finset.mem_range.mpr hj_lt, hd_le_n⟩, ?_⟩
            ext <;> dsimp [φ]
            · exact hp1.symm
            · rw [hp2, ha_eq]
          · rw [coeff_oddSqPS, if_neg hsq, zero_mul]
        · rw [if_neg h2, mul_zero]
      · rw [if_neg h1, zero_mul]
  rw [hsum_eq, ← Nat.cast_sum] at hcoeff
  obtain ⟨k_odd, hk_odd⟩ := hodd_sum
  have hz1 : (b (M - 1) : ZMod 2) = 1 := by
    rw [hcoeff, hk_odd]
    push_cast
    have h2z : (2 : ZMod 2) = 0 := by decide
    rw [h2z, zero_mul, zero_add]
  by_contra hnot_odd
  rw [Int.not_odd_iff_even] at hnot_odd
  obtain ⟨m_ev, hm_ev⟩ := hnot_odd
  rw [hm_ev] at hz1
  push_cast at hz1
  have h2z : (2 : ZMod 2) = 0 := by decide
  rw [← two_mul, h2z, zero_mul] at hz1
  exact zero_ne_one hz1

end AhlgrenEvenP3

namespace AhlgrenBridge

open Complex UpperHalfPlane MatrixGroups

lemma mul_64_succ_le_two_pow_add_six (t : ℕ) : 64 * (t + 1) ≤ 2 ^ (t + 6) := by
  induction t with
  | zero => decide
  | succ t ih =>
    rw [Nat.add_right_comm t 1 6, pow_succ]
    omega

lemma mul_49_le_two_pow_add_six (t : ℕ) : 49 * t ≤ 2 ^ (t + 6) := by
  have h64 := mul_64_succ_le_two_pow_add_six t
  omega

end AhlgrenBridge

private theorem ahlgren_eta_coefficients : PartitionParityOnePrime.EtaCoefficientCondition := by
  intro r t ht hr
  let u : ℕ := t + 6
  let d : ℕ := 2 ^ u
  have hd_pos : 0 < d := by positivity
  have hd49 : 49 * t ≤ d := AhlgrenBridge.mul_49_le_two_pow_add_six t
  let L : ℕ := 1152 * t
  have hL_pos : 0 < L := by positivity
  let k : ℤ := ((12 * d : ℕ) : ℤ)
  let F := AhlgrenEvenH2.mkAhlgrenCuspForm t d ht hd49
  have h1_per : (1 : ℝ) ∈
      (↑(CongruenceSubgroup.Gamma1 L) :
        Subgroup (Matrix.GeneralLinearGroup (Fin 2) ℝ)).strictPeriods := by
    simp [L]
  have hanaF : AnalyticAt ℂ (UpperHalfPlane.cuspFunction 1 F) 0 :=
    ModularFormClass.analyticAt_cuspFunction_zero F one_pos h1_per
  let z24t : UpperHalfPlane → UpperHalfPlane :=
    fun τ => AhlgrenEvenH2.dilR (24 * t) (by positivity) • τ
  let z24 : UpperHalfPlane → UpperHalfPlane :=
    fun τ => AhlgrenEvenH2.dilR 24 (by decide) • τ
  let z48 : UpperHalfPlane → UpperHalfPlane :=
    fun τ => AhlgrenEvenH2.dilR 2 (by decide) • (AhlgrenEvenH2.dilR 24 (by decide) • τ)
  have hz24t : ∀ τ : UpperHalfPlane, (z24t τ : ℂ) = ((24 * t : ℕ) : ℂ) * (τ : ℂ) := fun τ =>
    AhlgrenEvenH2.coe_dilR_smul (24 * t) (by positivity) τ
  have hz24 : ∀ τ : UpperHalfPlane, (z24 τ : ℂ) = ((24 : ℕ) : ℂ) * (τ : ℂ) := fun τ =>
    AhlgrenEvenH2.coe_dilR_smul 24 (by decide) τ
  have hz48 : ∀ τ : UpperHalfPlane, (z48 τ : ℂ) = ((48 : ℕ) : ℂ) * (τ : ℂ) := by
    intro τ
    simp only [z48, AhlgrenEvenH2.coe_dilR_smul]
    ring
  have hf_eq : ∀ τ : UpperHalfPlane, (F : UpperHalfPlane → ℂ) τ =
      ModularForm.discriminant (z24t τ) ^ d *
        (ModularForm.eta (z24 τ : ℂ) / ModularForm.eta (z48 τ : ℂ)) := fun _ => rfl
  obtain ⟨b, hb_qexp, hb_odd⟩ :=
    AhlgrenEvenP3.qExpansion_and_parity r t ht hr (F : UpperHalfPlane → ℂ) z24t z24 z48
      hz24t hz24 hz48 hf_eq hanaF
  exact ⟨d, L, k, F, b, hd_pos, hL_pos, hb_qexp, hb_odd⟩

theorem OMA.solution : OMA.R_PartitionParity_subbarao_even_R1.H1 :=
  PartitionParityOnePrime.ahlgren_even_of_eta_interface ahlgren_eta_coefficients
end
