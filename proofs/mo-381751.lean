/-
SPDX-License-Identifier: Apache-2.0
Formal statement by Venkateshwar Reddy (upstream commit 114829a5a7cfd82bf3b50ef26863b5506ef1a160).
Proof from @xor2k (PR #249101, commit 5d9c3dfdf1be3f35e5421c5eb42db278cc447dcb).
Source: https://github.com/lefttosolve2/open-math-agents/blob/5d9c3dfdf1be3f35e5421c5eb42db278cc447dcb/proofs/mo-381751.lean
Changes: added source attribution and normalized line endings.
-/

import OMAStatements.S_mo_381751

/-!
A horizontal row has no proper crossings and gives a linear bound on the grid side.
For a fixed polygon, the vertical subdivision of a rational bounding square gives a
finite partition into convex cells with rational areas. Incidence of a cell with the
closure of another computes the components of the complement. Intersections of
component closures give the coloring constraints.
-/

open Set MeasureTheory OMA.S_mo_381751

namespace OMA.Mo381751Proof

private theorem row_attainable (n : ℕ) : attainable n n := by
  let e : Fin n ↪ Grid n :=
    ⟨fun i => (i.castSucc, 0), fun _ _ h => Fin.castSucc_injective n (congrArg Prod.fst h)⟩
  refine ⟨Finset.univ.map e, by simp, ?_⟩
  intro k v _ _ hv hc
  have yz (i : Fin k) : (toPoint v i).2 = 0 := by
    obtain ⟨j, _, hj⟩ := Finset.mem_map.mp (hv i)
    change (point (v i)).2 = 0
    rw [← hj]
    change ((0 : Fin (n+1)).val : ℝ) = 0
    simp
  obtain ⟨i, j, h, -⟩ := hc
  exact (h (by simp [yz])).elim

section Arithmetic

open Primrec Encodable

private theorem pr_pair {α β γ : Type*} [Primcodable α] [Primcodable β] [Primcodable γ]
    {f : α → β} {g : α → γ} (hf : Primrec f) (hg : Primrec g) :
    Primrec (fun x => (f x, g x)) :=
  hf.pair hg

-- The triple (a, b, d) represents the rational number (a - b) / (d + 1).
private abbrev RawRat := ℕ × ℕ × ℕ

private def rawRat (r : RawRat) : ℚ := ((r.1 : ℚ) - r.2.1) / ((r.2.2 + 1 : ℕ) : ℚ)

private def rawLE (r s : RawRat) : Prop :=
  r.1 * (s.2.2 + 1) + s.2.1 * (r.2.2 + 1) ≤ s.1 * (r.2.2 + 1) + r.2.1 * (s.2.2 + 1)

private theorem rawLE_iff (r s : RawRat) : rawLE r s ↔ rawRat r ≤ rawRat s := by
  unfold rawLE rawRat
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  have h : ((r.1 * (s.2.2 + 1) + s.2.1 * (r.2.2 + 1) : ℕ) : ℚ) ≤
      ((s.1 * (r.2.2 + 1) + r.2.1 * (s.2.2 + 1) : ℕ) : ℚ) ↔ _ :=
    Nat.cast_le
  rw [← h]
  push_cast
  constructor <;> intro H <;> linarith

private theorem rawLE_prim : PrimrecRel rawLE := by
  unfold rawLE
  have a : Primrec (fun p : RawRat × RawRat => p.1.1) := fst.comp fst
  have b : Primrec (fun p : RawRat × RawRat => p.2.1) := fst.comp snd
  have c : Primrec (fun p : RawRat × RawRat => p.1.2.1) := fst.comp (snd.comp fst)
  have d : Primrec (fun p : RawRat × RawRat => p.2.2.1) := fst.comp (snd.comp snd)
  have e : Primrec (fun p : RawRat × RawRat => p.1.2.2 + 1) :=
    nat_add.comp (snd.comp (snd.comp fst)) (const 1)
  have f : Primrec (fun p : RawRat × RawRat => p.2.2.2 + 1) :=
    nat_add.comp (snd.comp (snd.comp snd)) (const 1)
  exact nat_le.comp (nat_add.comp (nat_mul.comp a f) (nat_mul.comp d e))
    (nat_add.comp (nat_mul.comp b e) (nat_mul.comp c f))

private theorem rawEQ_prim : PrimrecRel (fun r s => rawRat r = rawRat s) :=
  (PrimrecPred.and rawLE_prim rawLE_prim.swap).of_eq fun p => by
    change (rawLE p.1 p.2 ∧ rawLE p.2 p.1) ↔ _
    simp [rawLE_iff, le_antisymm_iff]

private theorem rawRat_surj : Function.Surjective rawRat := by
  intro q
  refine ⟨(q.num.toNat, (-q.num).toNat, q.den - 1), ?_⟩
  have hd : q.den - 1 + 1 = q.den := by have := q.den_pos; omega
  have he : (q.num.toNat : ℤ) - ((-q.num).toNat : ℤ) = q.num := by omega
  have h : ((q.num.toNat : ℚ) - ((-q.num).toNat : ℚ)) = q.num := by exact_mod_cast he
  calc
    _ = (q.num : ℚ) / q.den := by simp only [rawRat, h, hd]
    _ = q := Rat.num_div_den q

private def ratCodeValue (n : ℕ) : ℚ := rawRat (Denumerable.ofNat RawRat n)

private theorem ratCodeValue_surj : Function.Surjective ratCodeValue := by
  intro q
  obtain ⟨a, rfl⟩ := rawRat_surj q
  exact ⟨encode a, by rw [ratCodeValue, Denumerable.ofNat_encode]⟩

private theorem ratCode_eq_prim : PrimrecRel (fun i j => ratCodeValue i = ratCodeValue j) :=
  rawEQ_prim.comp ((Primrec.ofNat RawRat).comp fst) ((Primrec.ofNat RawRat).comp snd)

-- Represent each rational number by the least code of a triple with that value.
private def normCode (n : ℕ) : Prop := ∀ j < n, ratCodeValue j ≠ ratCodeValue n

private theorem normCode_prim : PrimrecPred normCode := by
  exact ratCode_eq_prim.not.forall_lt.comp Primrec.id Primrec.id

private def normIndex (n : ℕ) : ℕ :=
  n - Nat.findGreatest (fun j => ratCodeValue (n - j) = ratCodeValue n) n

private theorem normIndex_value (n : ℕ) : ratCodeValue (normIndex n) = ratCodeValue n := by
  unfold normIndex
  exact Nat.findGreatest_spec (P := fun j => ratCodeValue (n - j) = ratCodeValue n)
    (Nat.zero_le n) (by rw [Nat.sub_zero])

private theorem normIndex_valid (n : ℕ) : normCode (normIndex n) := by
  intro j hj h
  have hn := Nat.findGreatest_le (P := fun i => ratCodeValue (n - i) = ratCodeValue n) n
  have hjn : j ≤ n := by unfold normIndex at hj; omega
  have h1 : n - (n - j) = j := by omega
  have h2 := Nat.le_findGreatest (P := fun i => ratCodeValue (n - i) = ratCodeValue n)
    (Nat.sub_le n j) (show ratCodeValue (n-(n-j)) = ratCodeValue n by
      rw [h1, h, normIndex_value])
  unfold normIndex at hj
  omega

private theorem normIndex_prim : Primrec normIndex := by
  unfold normIndex
  exact nat_sub.comp Primrec.id
    (nat_findGreatest Primrec.id (ratCode_eq_prim.comp nat_sub fst))

private noncomputable def ratEquiv : ℚ ≃ { n : ℕ // normCode n } :=
  (Equiv.ofBijective (fun a : { n : ℕ // normCode n } => ratCodeValue a.val) (by
    constructor
    · intro a b hab
      apply Subtype.ext
      apply le_antisymm
      · exact le_of_not_gt fun h => a.property b.val h hab.symm
      · exact le_of_not_gt fun h => b.property a.val h hab
    · intro q
      obtain ⟨n, rfl⟩ := ratCodeValue_surj q
      exact ⟨⟨normIndex n, normIndex_valid n⟩, normIndex_value n⟩)).symm

private instance (n : ℕ) : Decidable (normCode n) :=
  decidable_of_iff (∀ j : Fin n, ratCodeValue j ≠ ratCodeValue n)
    ⟨fun h j hj => h ⟨j,hj⟩, fun h j => h j j.isLt⟩

private instance : Primcodable { n : ℕ // normCode n } := Primcodable.subtype normCode_prim

private noncomputable instance : Primcodable ℚ :=
  Primcodable.ofEquiv _ ratEquiv

private theorem rawOf_prim : Primrec (fun q : ℚ => Denumerable.ofNat RawRat (ratEquiv q).val) :=
  (Primrec.ofNat RawRat).comp (subtype_val.comp of_equiv)

private theorem rawOf_value (q : ℚ) : rawRat (Denumerable.ofNat RawRat (ratEquiv q).val) = q :=
  ratEquiv.symm_apply_apply q

set_option maxHeartbeats 2000000 in
private theorem rawRat_prim : Primrec rawRat := by
  have h : Primrec (fun r : RawRat =>
      (⟨normIndex (encode r), normIndex_valid (encode r)⟩ : { n : ℕ // normCode n })) :=
    subtype_mk (normIndex_prim.comp Primrec.encode)
  apply (of_equiv_symm.comp h).of_eq
  intro r
  change ratCodeValue (normIndex (encode r)) = _
  rw [normIndex_value, ratCodeValue, Denumerable.ofNat_encode]

private theorem rat_le_prim : PrimrecRel ((· ≤ ·) : ℚ → ℚ → Prop) :=
  (rawLE_prim.comp (rawOf_prim.comp fst) (rawOf_prim.comp snd)).of_eq fun p : ℚ × ℚ => by
    rw [rawLE_iff, rawOf_value, rawOf_value]

private theorem rat_lt_prim : PrimrecRel ((· < ·) : ℚ → ℚ → Prop) :=
  rat_le_prim.swap.not.of_eq fun _ _ => not_le

private theorem rat_nat_prim : Primrec (fun n : ℕ => (n : ℚ)) :=
  (rawRat_prim.comp (pr_pair Primrec.id (const (0, 0)))).of_eq fun n => by simp [rawRat]

private def addRaw (r s : RawRat) : RawRat :=
  (r.1 * (s.2.2 + 1) + s.1 * (r.2.2 + 1), r.2.1 * (s.2.2 + 1) + s.2.1 * (r.2.2 + 1),
    (r.2.2 + 1) * (s.2.2 + 1) - 1)

private def mulRaw (r s : RawRat) : RawRat :=
  (r.1 * s.1 + r.2.1 * s.2.1, r.1 * s.2.1 + r.2.1 * s.1,
    (r.2.2 + 1) * (s.2.2 + 1) - 1)

private def negRaw (r : RawRat) : RawRat := (r.2.1, r.1, r.2.2)

private def invRaw (r : RawRat) : RawRat :=
  if r.1 < r.2.1 then (0, r.2.2 + 1, r.2.1 - r.1 - 1)
  else if r.2.1 < r.1 then (r.2.2 + 1, 0, r.1 - r.2.1 - 1)
  else (0, 0, 0)

private theorem rawRat_neg (r : RawRat) : rawRat (negRaw r) = -rawRat r := by
  simp only [rawRat, negRaw, ← neg_div, neg_sub]

private theorem rawRat_add (r s : RawRat) : rawRat (addRaw r s) = rawRat r + rawRat s := by
  have h : (r.2.2 + 1) * (s.2.2 + 1) - 1 + 1 = _ :=
    Nat.sub_add_cancel (Nat.succ_le_of_lt (by positivity))
  unfold rawRat addRaw
  simp only
  rw [h]
  push_cast
  field_simp
  ring

private theorem rawRat_mul (r s : RawRat) : rawRat (mulRaw r s) = rawRat r * rawRat s := by
  have h : (r.2.2 + 1) * (s.2.2 + 1) - 1 + 1 = _ :=
    Nat.sub_add_cancel (Nat.succ_le_of_lt (by positivity))
  unfold rawRat mulRaw
  simp only
  rw [h]
  push_cast
  rw [div_mul_div_comm]
  congr 1
  ring

private theorem rawRat_inv (r : RawRat) : rawRat (invRaw r) = (rawRat r)⁻¹ := by
  unfold invRaw
  split_ifs with h h'
  · have H : r.2.1 - r.1 - 1 + 1 = r.2.1 - r.1 := by omega
    unfold rawRat
    rw [H, Nat.cast_sub h.le, inv_div]
    push_cast
    rw [zero_sub, neg_div, ← div_neg_eq_neg_div, neg_sub]
  · have H : r.1 - r.2.1 - 1 + 1 = r.1 - r.2.1 := by omega
    unfold rawRat
    rw [H, Nat.cast_sub h'.le, inv_div]
    push_cast
    simp
  · have e : r.1 = r.2.1 := by omega
    simp [rawRat, e]

private theorem rat_neg_prim : Primrec (fun r : ℚ => -r) := by
  have h : Primrec negRaw := pr_pair (fst.comp snd) (pr_pair fst (snd.comp snd))
  apply (rawRat_prim.comp (h.comp rawOf_prim)).of_eq
  intro r
  rw [rawRat_neg, rawOf_value]

private theorem rat_add_prim : Primrec₂ ((· + ·) : ℚ → ℚ → ℚ) := by
  have a : Primrec (fun p : RawRat × RawRat => p.1.1) := fst.comp fst
  have b : Primrec (fun p : RawRat × RawRat => p.2.1) := fst.comp snd
  have c : Primrec (fun p : RawRat × RawRat => p.1.2.1) := fst.comp (snd.comp fst)
  have d : Primrec (fun p : RawRat × RawRat => p.2.2.1) := fst.comp (snd.comp snd)
  have e : Primrec (fun p : RawRat × RawRat => p.1.2.2 + 1) :=
    nat_add.comp (snd.comp (snd.comp fst)) (const 1)
  have f : Primrec (fun p : RawRat × RawRat => p.2.2.2 + 1) :=
    nat_add.comp (snd.comp (snd.comp snd)) (const 1)
  have h : Primrec₂ addRaw :=
    pr_pair (nat_add.comp (nat_mul.comp a f) (nat_mul.comp b e))
      (pr_pair (nat_add.comp (nat_mul.comp c f) (nat_mul.comp d e))
        (nat_sub.comp (nat_mul.comp e f) (const 1)))
  refine (rawRat_prim.comp (h.comp (rawOf_prim.comp fst) (rawOf_prim.comp snd))).of_eq ?_
  intro p
  rw [rawRat_add, rawOf_value, rawOf_value]

private theorem rat_mul_prim : Primrec₂ ((· * ·) : ℚ → ℚ → ℚ) := by
  have a : Primrec (fun p : RawRat × RawRat => p.1.1) := fst.comp fst
  have b : Primrec (fun p : RawRat × RawRat => p.2.1) := fst.comp snd
  have c : Primrec (fun p : RawRat × RawRat => p.1.2.1) := fst.comp (snd.comp fst)
  have d : Primrec (fun p : RawRat × RawRat => p.2.2.1) := fst.comp (snd.comp snd)
  have e : Primrec (fun p : RawRat × RawRat => p.1.2.2 + 1) :=
    nat_add.comp (snd.comp (snd.comp fst)) (const 1)
  have f : Primrec (fun p : RawRat × RawRat => p.2.2.2 + 1) :=
    nat_add.comp (snd.comp (snd.comp snd)) (const 1)
  have h : Primrec₂ mulRaw :=
    pr_pair (nat_add.comp (nat_mul.comp a b) (nat_mul.comp c d))
      (pr_pair (nat_add.comp (nat_mul.comp a d) (nat_mul.comp c b))
        (nat_sub.comp (nat_mul.comp e f) (const 1)))
  refine (rawRat_prim.comp (h.comp (rawOf_prim.comp fst) (rawOf_prim.comp snd))).of_eq ?_
  intro p
  rw [rawRat_mul, rawOf_value, rawOf_value]

private theorem rat_inv_prim : Primrec (fun r : ℚ => r⁻¹) := by
  have a : Primrec (fun p : RawRat => p.1) := fst
  have b : Primrec (fun p : RawRat => p.2.1) := fst.comp snd
  have c : Primrec (fun p : RawRat => p.2.2 + 1) := nat_add.comp (snd.comp snd) (const 1)
  have h : Primrec invRaw :=
    Primrec.ite (nat_lt.comp a b)
      (pr_pair (const 0) (pr_pair c (nat_sub.comp (nat_sub.comp b a) (const 1))))
      (Primrec.ite (nat_lt.comp b a)
        (pr_pair c (pr_pair (const 0) (nat_sub.comp (nat_sub.comp a b) (const 1))))
        (const (0, 0, 0)))
  apply (rawRat_prim.comp (h.comp rawOf_prim)).of_eq
  intro r
  rw [rawRat_inv, rawOf_value]

private theorem rat_sub_prim : Primrec₂ ((· - ·) : ℚ → ℚ → ℚ) := by
  exact (rat_add_prim.comp fst (rat_neg_prim.comp snd)).of_eq
    (fun p : ℚ × ℚ => (sub_eq_add_neg p.1 p.2).symm)

private theorem rat_div_prim : Primrec₂ ((· / ·) : ℚ → ℚ → ℚ) := by
  exact (rat_mul_prim.comp fst (rat_inv_prim.comp snd)).of_eq
    (fun p : ℚ × ℚ => (div_eq_mul_inv p.1 p.2).symm)

end Arithmetic

section Cells

private abbrev QPoint := ℚ × ℚ
private abbrev Line := ℚ × ℚ
-- The first two coordinates delimit a vertical strip. The two affine functions
-- delimit its lower and upper boundaries. Equal bounds also give cells.
private abbrev Cell := ℚ × ℚ × Line × Line

private def liftPoint (p : QPoint) : Point := (p.1, p.2)
private def lineQ (l : Line) (x : ℚ) : ℚ := l.1 * x + l.2
private def lineR (l : Line) (x : ℝ) : ℝ := l.1 * x + l.2
private def root (l u : Line) : ℚ := (u.2 - l.2) / (l.1 - u.1)
private def mid {K : Type*} [Field K] (a b : K) : K := (a + b) / 2

private theorem cast_lineQ (l : Line) (x : ℚ) : (lineQ l x : ℝ) = lineR l x := by
  simp [lineQ, lineR]

private theorem cast_mid (a b : ℚ) : ((mid a b : ℚ) : ℝ) = mid (a : ℝ) (b : ℝ) := by
  simp [mid]

-- A band has endpoints in the list and no listed coordinate strictly between them.
private def bandOK (D : List ℚ) (a b : ℚ) : Prop :=
  a ∈ D ∧ b ∈ D ∧ a ≤ b ∧ ∀ z ∈ D, ¬ (a < z ∧ z < b)

private def span {K : Type*} [LinearOrder K] (a b x : K) : Prop :=
  if a = b then x = a else a < x ∧ x < b

private def sameCmp {K : Type*} [LE K] (x z y w : K) : Prop :=
  (x ≤ z ↔ y ≤ w) ∧ (z ≤ x ↔ w ≤ y)

private theorem sameCmp.symm {K : Type*} [LE K] {x z y w : K}
    (h : sameCmp x z y w) : sameCmp y w x z := ⟨h.1.symm, h.2.symm⟩

private theorem sameCmp.trans {K : Type*} [LE K] {x z y w a b : K}
    (h : sameCmp x z y w) (g : sameCmp y w a b) : sameCmp x z a b :=
  ⟨h.1.trans g.1, h.2.trans g.2⟩

private theorem sameCmp.lt {K : Type*} [LinearOrder K] {x z y w : K}
    (h : sameCmp x z y w) : x < z ↔ y < w := by simpa only [not_le] using not_congr h.2

private theorem sameCmp.gt {K : Type*} [LinearOrder K] {x z y w : K}
    (h : sameCmp x z y w) : z < x ↔ w < y := by simpa only [not_le] using not_congr h.1

private theorem sameCmp.eq {K : Type*} [LinearOrder K] {x z y w : K}
    (h : sameCmp x z y w) : x = z ↔ y = w := by
  simp only [le_antisymm_iff, h.1, h.2]

private theorem span_mid {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    {a b : K} (h : a ≤ b) : span a b (mid a b) := by
  unfold span mid
  split_ifs with h'
  · linarith
  · have := lt_of_le_of_ne h h'
    constructor <;> linarith

private theorem span_le {K : Type*} [LinearOrder K] {a b x : K}
    (h : span a b x) : a ≤ x ∧ x ≤ b := by
  unfold span at h
  split_ifs at h with e
  · simp [e, h]
  · exact ⟨h.1.le, h.2.le⟩

private theorem span_cmp {K : Type*} [LinearOrder K] {a b x y z : K}
    (hx : span a b x) (hy : span a b y) (hz : ¬ (a < z ∧ z < b)) :
    sameCmp x z y z := by
  unfold span at hx hy
  split_ifs at hx hy
  · simp [hx, hy, sameCmp]
  · have hz' : z ≤ a ∨ b ≤ z := by grind
    rcases hz' with hz' | hz'
    · have h1 := hz'.trans_lt hx.1
      have h2 := hz'.trans_lt hy.1
      simp [sameCmp, h1.le, h2.le, not_le.mpr h1, not_le.mpr h2]
    · have h1 := hx.2.trans_le hz'
      have h2 := hy.2.trans_le hz'
      simp [sameCmp, h1.le, h2.le, not_le.mpr h1, not_le.mpr h2]

private theorem exists_band (D : List ℚ) {x : ℝ} {a b : ℚ}
    (ha : a ∈ D) (hb : b ∈ D) (hax : (a : ℝ) ≤ x) (hxb : x ≤ b) :
    ∃ c d : ℚ, bandOK D c d ∧ span (c : ℝ) (d : ℝ) x := by
  classical
  by_cases hx : ∃ z ∈ D, x = (z : ℝ)
  · obtain ⟨z, hz, rfl⟩ := hx
    exact ⟨z, z, ⟨hz, hz, le_rfl, fun _ _ h => lt_asymm h.1 h.2⟩, by simp [span]⟩
  let A : Finset ℚ := D.toFinset.filter fun (t : ℚ) => (t : ℝ) ≤ x
  let B : Finset ℚ := D.toFinset.filter fun (t : ℚ) => x ≤ (t : ℝ)
  have hA : A.Nonempty := ⟨a, by simp [A, ha, hax]⟩
  have hB : B.Nonempty := ⟨b, by simp [B, hb, hxb]⟩
  let c : ℚ := A.max' hA
  let d : ℚ := B.min' hB
  have hc : c ∈ D ∧ (c : ℝ) ≤ x := by simpa [A] using Finset.max'_mem A hA
  have hd : d ∈ D ∧ x ≤ (d : ℝ) := by simpa [B] using Finset.min'_mem B hB
  have hcd : c < d := by
    have hh : (c : ℝ) < (d : ℝ) := (hc.2.lt_of_ne (fun h => hx ⟨c, hc.1, h.symm⟩)).trans_le hd.2
    exact_mod_cast hh
  refine ⟨c, d, ⟨hc.1, hd.1, hcd.le, ?_⟩, ?_⟩
  · intro z hz h
    rcases le_total (z : ℝ) x with hzx | hxz
    · exact (not_le_of_gt h.1) (Finset.le_max' A z (by simp [A, hz, hzx]))
    · exact (not_le_of_gt h.2) (Finset.min'_le B z (by simp [B, hz, hxz]))
  · rw [span, if_neg (by exact_mod_cast hcd.ne)]
    exact ⟨hc.2.lt_of_ne (fun h => hx ⟨c, hc.1, h.symm⟩),
      hd.2.lt_of_ne (fun h => hx ⟨d, hd.1, h⟩)⟩

private theorem lines_sameCmp {a b : ℚ} {x y : ℝ} (l u : Line)
    (hx : span (a : ℝ) (b : ℝ) x) (hy : span (a : ℝ) (b : ℝ) y)
    (hr : ¬ (a < root l u ∧ root l u < b)) :
    sameCmp (lineR l x) (lineR u x) (lineR l y) (lineR u y) := by
  by_cases h : l.1 = u.1
  · unfold sameCmp lineR
    rw [h]
    constructor <;> simp
  have hr' : ¬ ((a : ℝ) < (root l u : ℝ) ∧ (root l u : ℝ) < (b : ℝ)) := by
    exact_mod_cast hr
  have H := span_cmp hx hy hr'
  have e (z : ℝ) : lineR l z - lineR u z = ((l.1 : ℝ) - u.1) * (z - (root l u : ℝ)) := by
    unfold lineR root
    push_cast
    field_simp [show (l.1 : ℝ) - u.1 ≠ 0 by exact sub_ne_zero.mpr (by exact_mod_cast h)]
    ring
  have hh : (l.1 : ℝ) ≠ u.1 := by exact_mod_cast h
  rcases lt_or_gt_of_ne hh with hlt | hgt
  · have hn : (l.1 : ℝ) - u.1 < 0 := sub_neg.mpr hlt
    have le (z : ℝ) : lineR l z ≤ lineR u z ↔ (root l u : ℝ) ≤ z := by
      rw [← sub_nonpos, e]
      simpa only [mul_zero, sub_nonneg] using
        (mul_le_mul_left_of_neg hn (a := z - (root l u : ℝ)) (b := 0))
    have ge (z : ℝ) : lineR u z ≤ lineR l z ↔ z ≤ (root l u : ℝ) := by
      rw [← sub_nonneg, e]
      simpa only [mul_zero, sub_nonpos] using
        (mul_le_mul_left_of_neg hn (a := 0) (b := z - (root l u : ℝ)))
    exact ⟨(le x).trans (H.2.trans (le y).symm), (ge x).trans (H.1.trans (ge y).symm)⟩
  · have hp : 0 < (l.1 : ℝ) - u.1 := sub_pos.mpr hgt
    have le (z : ℝ) : lineR l z ≤ lineR u z ↔ z ≤ (root l u : ℝ) := by
      rw [← sub_nonpos, e]
      simpa only [mul_zero, sub_nonpos] using
        (mul_le_mul_iff_right₀ hp (b := z - (root l u : ℝ)) (c := 0))
    have ge (z : ℝ) : lineR u z ≤ lineR l z ↔ (root l u : ℝ) ≤ z := by
      rw [← sub_nonneg, e]
      simpa only [mul_zero, sub_nonneg] using
        (mul_le_mul_iff_right₀ hp (b := 0) (c := z - (root l u : ℝ)))
    exact ⟨(le x).trans (H.1.trans (le y).symm), (ge x).trans (H.2.trans (ge y).symm)⟩

private def base (c : Cell) : ℚ := mid c.1 c.2.1
private def lo (c : Cell) : Line := c.2.2.1
private def hi (c : Cell) : Line := c.2.2.2
private def sample (c : Cell) : QPoint :=
  (base c, mid (lineQ (lo c) (base c)) (lineQ (hi c) (base c)))

private def cellOK (D : List ℚ) (L : List Line) (M : ℚ) (c : Cell) : Prop :=
  bandOK D c.1 c.2.1 ∧ lo c ∈ L ∧ hi c ∈ L ∧
  bandOK (L.map (fun l => lineQ l (base c))) (lineQ (lo c) (base c)) (lineQ (hi c) (base c)) ∧
  -1 ≤ c.1 ∧ c.2.1 ≤ M ∧ -1 ≤ lineQ (lo c) (base c) ∧ lineQ (hi c) (base c) ≤ M

private def cellSet (c : Cell) : Set Point :=
  {p | span (c.1 : ℝ) (c.2.1 : ℝ) p.1 ∧
    span (lineR (lo c) p.1) (lineR (hi c) p.1) p.2}

private def closedCell (c : Cell) : Set Point :=
  {p | (c.1 : ℝ) ≤ p.1 ∧ p.1 ≤ (c.2.1 : ℝ) ∧
    lineR (lo c) p.1 ≤ p.2 ∧ p.2 ≤ lineR (hi c) p.1}

private def sameMarks (D : List ℚ) (L : List Line) (p q : Point) : Prop :=
  (∀ a ∈ D, sameCmp p.1 (a : ℝ) q.1 (a : ℝ)) ∧
  ∀ l ∈ L, sameCmp p.2 (lineR l p.1) q.2 (lineR l q.1)

private theorem sameMarks.symm {D L p q} (h : sameMarks D L p q) : sameMarks D L q p :=
  ⟨fun a ha => (h.1 a ha).symm, fun l hl => (h.2 l hl).symm⟩

private theorem sameMarks.trans {D L p q r} (h : sameMarks D L p q) (g : sameMarks D L q r) :
    sameMarks D L p r :=
  ⟨fun a ha => (h.1 a ha).trans (g.1 a ha), fun l hl => (h.2 l hl).trans (g.2 l hl)⟩

private def rootsIncluded (D : List ℚ) (L : List Line) : Prop :=
  ∀ l ∈ L, ∀ u ∈ L, root l u ∈ D

private theorem sample_in_cell {D L M c} (hc : cellOK D L M c) :
    liftPoint (sample c) ∈ cellSet c := by
  change span (c.1 : ℝ) (c.2.1 : ℝ) ((base c : ℚ) : ℝ) ∧ _
  refine ⟨?_, ?_⟩
  · rw [base, cast_mid]
    exact span_mid (by exact_mod_cast hc.1.2.2.1)
  · change span (lineR (lo c) (base c)) (lineR (hi c) (base c))
      (↑(mid (lineQ (lo c) (base c)) (lineQ (hi c) (base c))) : ℝ)
    rw [cast_mid, ← cast_lineQ, ← cast_lineQ]
    exact span_mid (by exact_mod_cast hc.2.2.2.1.2.2.1)

private theorem cell_line_cmp {D L M c} (hD : rootsIncluded D L) (hc : cellOK D L M c)
    {x y : ℝ} (hx : span (c.1 : ℝ) (c.2.1 : ℝ) x)
    (hy : span (c.1 : ℝ) (c.2.1 : ℝ) y) {l u : Line} (hl : l ∈ L) (hu : u ∈ L) :
    sameCmp (lineR l x) (lineR u x) (lineR l y) (lineR u y) :=
  lines_sameCmp l u hx hy (hc.1.2.2.2 _ (hD _ hl _ hu))

private theorem mem_cell_iff_marks {D L M c} (hD : rootsIncluded D L) (hc : cellOK D L M c)
    (p : Point) : p ∈ cellSet c ↔ sameMarks D L p (liftPoint (sample c)) := by
  have hs := sample_in_cell hc
  change span _ _ _ ∧ span _ _ _ at hs
  generalize hs' : liftPoint (sample c) = q at hs ⊢
  have hqx : q.1 = (base c : ℝ) := by rw [← hs']; rfl
  constructor
  · intro hp
    change span _ _ _ ∧ span _ _ _ at hp
    refine ⟨fun a ha => span_cmp hp.1 hs.1 (by exact_mod_cast hc.1.2.2.2 a ha), ?_⟩
    intro l hl
    have notInside : ¬ (lineR (lo c) q.1 < lineR l q.1 ∧ lineR l q.1 < lineR (hi c) q.1) := by
      rw [hqx, ← cast_lineQ, ← cast_lineQ, ← cast_lineQ]
      exact_mod_cast hc.2.2.2.1.2.2.2 _ (List.mem_map_of_mem hl)
    have h₁ := cell_line_cmp hD hc hp.1 hs.1 hc.2.1 hl
    have h₂ := cell_line_cmp hD hc hp.1 hs.1 hl hc.2.2.1
    have huv := cell_line_cmp hD hc hp.1 hs.1 hc.2.1 hc.2.2.1
    by_cases he : lineR (lo c) q.1 = lineR (hi c) q.1
    · have he' := huv.eq.mpr he
      have ep : p.2 = lineR (lo c) p.1 := by simpa [span, he'] using hp.2
      have eq : q.2 = lineR (lo c) q.1 := by simpa [span, he] using hs.2
      rw [ep, eq]
      exact h₁
    · have he' : lineR (lo c) p.1 ≠ lineR (hi c) p.1 := fun h => he (huv.eq.mp h)
      have hp := hp.2
      have hs := hs.2
      simp only [span, he', he, if_false] at hp hs
      have hdis : lineR l q.1 ≤ lineR (lo c) q.1 ∨ lineR (hi c) q.1 ≤ lineR l q.1 := by
        grind
      rcases hdis with h | h
      · have hp' := (h₁.2.mpr h).trans_lt hp.1
        have hq' := h.trans_lt hs.1
        simp [sameCmp, hp'.le, hq'.le, not_le.mpr hp', not_le.mpr hq']
      · have hp' := hp.2.trans_le (h₂.2.mpr h)
        have hq' := hs.2.trans_le h
        simp [sameCmp, hp'.le, hq'.le, not_le.mpr hp', not_le.mpr hq']
  · intro h
    have h₁ := h.1 _ hc.1.1
    have h₂ := h.1 _ hc.1.2.1
    have h₃ := h.2 _ hc.2.1
    have h₄ := h.2 _ hc.2.2.1
    change span _ _ _ ∧ span _ _ _
    have hx : span (c.1 : ℝ) (c.2.1 : ℝ) p.1 := by
      have hsx := hs.1
      unfold span at hsx ⊢
      split_ifs at hsx ⊢
      · exact h₁.eq.mpr hsx
      · exact ⟨h₁.gt.mpr hsx.1, h₂.lt.mpr hsx.2⟩
    refine ⟨hx, ?_⟩
    have huv := cell_line_cmp hD hc hx hs.1 hc.2.1 hc.2.2.1
    unfold span
    by_cases he : lineR (lo c) p.1 = lineR (hi c) p.1
    · rw [if_pos he]
      exact h₃.eq.mpr (by simpa only [span, huv.eq.mp he, if_true] using hs.2)
    · have he' : lineR (lo c) q.1 ≠ lineR (hi c) q.1 := fun h => he (huv.eq.mpr h)
      have hs' := hs.2
      simp only [span, he', if_false] at hs'
      simp only [he, if_false]
      exact ⟨h₃.gt.mpr hs'.1, h₄.lt.mpr hs'.2⟩

private def box (M : ℚ) : Set Point := Icc (-1 : ℝ) (M : ℝ) ×ˢ Icc (-1 : ℝ) (M : ℝ)

private theorem cell_subset_box {D L M c} (hD : rootsIncluded D L) (hc : cellOK D L M c)
    (hl : (0, -1) ∈ L) (hu : (0, M) ∈ L) : cellSet c ⊆ box M := by
  intro p hp
  have hm := (mem_cell_iff_marks hD hc p).mp hp
  obtain ⟨hx, hy⟩ := hp
  have hx' := span_le hx
  have hy' := span_le (sample_in_cell hc).2
  refine ⟨⟨(by exact_mod_cast hc.2.2.2.2.1 : (-1 : ℝ) ≤ (c.1 : ℝ)).trans hx'.1,
    hx'.2.trans (by exact_mod_cast hc.2.2.2.2.2.1)⟩, ?_⟩
  have hy₁ := (hm.2 _ hl).2
  have hy₂ := (hm.2 _ hu).1
  simp [lineR] at hy₁ hy₂
  exact ⟨hy₁.mpr ((by change _ ≤ lineR _ (base c); rw [← cast_lineQ]; exact_mod_cast hc.2.2.2.2.2.2.1 :
    (-1 : ℝ) ≤ lineR (lo c) (liftPoint (sample c)).1).trans hy'.1),
    hy₂.mpr (hy'.2.trans (by change lineR _ (base c) ≤ _; rw [← cast_lineQ]; exact_mod_cast hc.2.2.2.2.2.2.2))⟩

private theorem exists_cell {D L M} (hD : rootsIncluded D L) (hlx : (-1 : ℚ) ∈ D)
    (hux : M ∈ D) (hly : (0, -1) ∈ L) (huy : (0, M) ∈ L)
    {p : Point} (hp : p ∈ box M) : ∃ c, cellOK D L M c ∧ p ∈ cellSet c := by
  obtain ⟨a,b,hab,hx⟩ := exists_band D hlx hux (by simpa using hp.1.1) hp.1.2
  let x := mid a b
  have hx' : span (a : ℝ) (b : ℝ) (x : ℝ) := by
    rw [show (x : ℝ) = mid (a : ℝ) (b : ℝ) from cast_mid _ _]
    exact span_mid (by exact_mod_cast hab.2.2.1)
  let y : ℝ := p.2
  have hs (l u : Line) (hl : l ∈ L) (hu : u ∈ L) :=
    lines_sameCmp l u hx hx' (hab.2.2.2 _ (hD l hl u hu))
  have hl : ∃ l ∈ L, lineR l p.1 ≤ y :=
    ⟨(0,-1), hly, by simpa [lineR, y] using hp.2.1⟩
  have hu : ∃ u ∈ L, y ≤ lineR u p.1 :=
    ⟨(0,M), huy, by simpa [lineR, y] using hp.2.2⟩
  classical
  let LL := L.toFinset.filter (fun l => lineR l p.1 ≤ y)
  let UU := L.toFinset.filter (fun u => y ≤ lineR u p.1)
  have hLL : LL.Nonempty := by simpa [LL, Finset.Nonempty] using hl
  have hUU : UU.Nonempty := by simpa [UU, Finset.Nonempty] using hu
  obtain ⟨l, hlm, hlmax⟩ := Finset.exists_max_image LL (fun l => lineR l p.1) hLL
  obtain ⟨u, hum, humin⟩ := Finset.exists_min_image UU (fun u => lineR u p.1) hUU
  have hlm' : l ∈ L ∧ lineR l p.1 ≤ y := by simpa [LL] using hlm
  have hum' : u ∈ L ∧ y ≤ lineR u p.1 := by simpa [UU] using hum
  have hlu := hs l u hlm'.1 hum'.1
  refine ⟨(a,b,l,u), ⟨hab, hlm'.1, hum'.1, ?_, ?_, ?_, ?_, ?_⟩, hx, ?_⟩
  · change bandOK (L.map (fun l => lineQ l x)) (lineQ l x) (lineQ u x)
    refine ⟨List.mem_map_of_mem hlm'.1, List.mem_map_of_mem hum'.1, ?_, ?_⟩
    · exact_mod_cast (show (lineQ l x : ℝ) ≤ (lineQ u x : ℝ) by
        simpa only [cast_lineQ] using hlu.1.mp (hlm'.2.trans hum'.2))
    · intro z hz hh
      obtain ⟨w, hw, rfl⟩ := List.mem_map.mp hz
      have h₁ := (hs l w hlm'.1 hw).lt.mpr (by rw [← cast_lineQ, ← cast_lineQ]; exact_mod_cast hh.1)
      have h₂ := (hs w u hw hum'.1).lt.mpr (by rw [← cast_lineQ, ← cast_lineQ]; exact_mod_cast hh.2)
      rcases le_total (lineR w p.1) y with hw' | hw'
      · exact (not_le_of_gt h₁) (hlmax w (by simp [LL, hw, hw']))
      · exact (not_le_of_gt h₂) (humin w (by simp [UU, hw, hw']))
  · by_contra! h
    have H' := span_le hx
    have he : a < -1 ∧ -1 < b := ⟨h, by
      by_contra! hh
      have hab' : (a : ℝ) < (-1 : ℝ) := by exact_mod_cast h
      have hb' : (b : ℝ) ≤ (-1 : ℝ) := by exact_mod_cast hh
      have he : p.1 = (b : ℝ) := le_antisymm H'.2 (hp.1.1.trans' hb')
      unfold span at hx
      split_ifs at hx with e
      · linarith [hp.1.1]
      · linarith [hx.2]⟩
    exact hab.2.2.2 _ hlx he
  · by_contra! h
    have H' := span_le hx
    have he : a < M ∧ M < b := ⟨by
      by_contra! hh
      have ha' : (M : ℝ) ≤ a := by exact_mod_cast hh
      have hb' : (M : ℝ) < b := by exact_mod_cast h
      unfold span at hx
      split_ifs at hx with e
      · linarith [hp.1.2]
      · linarith [hx.1, hp.1.2], h⟩
    exact hab.2.2.2 _ hux he
  · have h := (hs (0,-1) l hly hlm'.1).1.mp (hlmax _ (by
      exact Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr hly, by
        simpa [lineR, y] using hp.2.1⟩))
    have h' : (-1 : ℝ) ≤ (lineQ l x : ℝ) := by simpa [lineR, cast_lineQ] using h
    exact_mod_cast h'
  · have h := (hs u (0,M) hum'.1 huy).1.mp (humin _ (by
      exact Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr huy, by
        simpa [lineR, y] using hp.2.2⟩))
    have h' : (lineQ u x : ℝ) ≤ (M : ℝ) := by simpa [lineR, cast_lineQ] using h
    exact_mod_cast h'
  · change span (lineR l p.1) (lineR u p.1) y
    unfold span
    split_ifs with e
    · exact le_antisymm (e.symm ▸ hum'.2) hlm'.2
    · refine ⟨hlm'.2.lt_of_ne ?_, hum'.2.lt_of_ne ?_⟩
      · intro h
        exact e (le_antisymm (hlm'.2.trans hum'.2) (humin _ (by simp [UU, hlm'.1, h])))
      · intro h
        exact e (le_antisymm (hlm'.2.trans hum'.2) (hlmax _ (by simp [LL, hum'.1, h])))

private theorem cellSet_subset_closedCell (c : Cell) : cellSet c ⊆ closedCell c := by
  intro p hp
  obtain ⟨hx, hy⟩ := hp
  exact ⟨(span_le hx).1, (span_le hx).2, (span_le hy).1, (span_le hy).2⟩

private theorem closed_closedCell (c : Cell) : IsClosed (closedCell c) := by
  exact (isClosed_le continuous_const continuous_fst).inter
    ((isClosed_le continuous_fst continuous_const).inter
      ((isClosed_le (by unfold lineR; fun_prop) continuous_snd).inter
        (isClosed_le continuous_snd (by unfold lineR; fun_prop))))

private theorem lineR_combo (l : Line) (t x y : ℝ) :
    lineR l ((1-t)*x + t*y) = (1-t)*lineR l x + t*lineR l y := by unfold lineR; ring

private theorem combo_lt {x y u v t : ℝ} (h₁ : x ≤ y) (h₂ : u < v) (ht : t ∈ Ioo (0:ℝ) 1) :
    (1-t)*x + t*u < (1-t)*y + t*v :=
  add_lt_add_of_le_of_lt (mul_le_mul_of_nonneg_left h₁ (by linarith [ht.2]))
    (mul_lt_mul_of_pos_left h₂ ht.1)

private theorem combo_le {x y u v t : ℝ} (h₁ : x ≤ y) (h₂ : u ≤ v) (ht : t ∈ Ioo (0:ℝ) 1) :
    (1-t)*x + t*u ≤ (1-t)*y + t*v :=
  add_le_add (mul_le_mul_of_nonneg_left h₁ (by linarith [ht.2]))
    (mul_le_mul_of_nonneg_left h₂ ht.1.le)

private theorem cell_openSegment {D L M c} (hD : rootsIncluded D L) (hc : cellOK D L M c)
    {p q : Point} (hp : p ∈ closedCell c) (hq : q ∈ cellSet c) :
    openSegment ℝ p q ⊆ cellSet c := by
  rw [openSegment_eq_image]
  rintro z ⟨t, ht, rfl⟩
  obtain ⟨hpa, hpb, hpl, hpu⟩ := hp
  obtain ⟨hqx, hqy⟩ := hq
  let x := (1-t)*p.1 + t*q.1
  let y := (1-t)*p.2 + t*q.2
  change span (c.1 : ℝ) (c.2.1 : ℝ) x ∧ span (lineR (lo c) x) (lineR (hi c) x) y
  have hx : span (c.1 : ℝ) (c.2.1 : ℝ) x := by
    unfold span at hqx ⊢
    split_ifs at hqx ⊢ with e
    · have hp' : p.1 = (c.1 : ℝ) := le_antisymm (e.symm ▸ hpb) hpa
      dsimp [x]
      rw [hp', hqx]
      ring
    · constructor
      · have h := combo_lt hpa hqx.1 ht
        dsimp [x]
        linarith only [h]
      · have h := combo_lt hpb hqx.2 ht
        dsimp [x]
        linarith only [h]
  refine ⟨hx, ?_⟩
  have hline := cell_line_cmp hD hc hqx hx hc.2.1 hc.2.2.1
  have hyq := span_le hqy
  have hl : lineR (lo c) x ≤ y := by
    simp only [x, y, lineR_combo]
    exact combo_le hpl hyq.1 ht
  have hu : y ≤ lineR (hi c) x := by
    simp only [x, y, lineR_combo]
    exact combo_le hpu hyq.2 ht
  unfold span
  split_ifs with h
  · exact le_antisymm (h.symm ▸ hu) hl
  · have h' : lineR (lo c) q.1 ≠ lineR (hi c) q.1 := fun e => h (hline.eq.mp e)
    simp only [span, h', if_false] at hqy
    simp only [x, y, lineR_combo]
    exact ⟨combo_lt hpl hqy.1 ht, combo_lt hpu hqy.2 ht⟩

private theorem convex_cell {D L M c} (hD : rootsIncluded D L) (hc : cellOK D L M c) :
    Convex ℝ (cellSet c) :=
  convex_iff_openSegment_subset.mpr fun _ hp _ hq =>
    cell_openSegment hD hc (cellSet_subset_closedCell c hp) hq

private theorem closure_cell {D L M c} (hD : rootsIncluded D L) (hc : cellOK D L M c) :
    closure (cellSet c) = closedCell c := by
  refine subset_antisymm (closure_minimal (cellSet_subset_closedCell c) (closed_closedCell c)) ?_
  intro p hp
  have h := segment_subset_closure_openSegment (𝕜 := ℝ) (x := p) (y := liftPoint (sample c))
  exact closure_mono (cell_openSegment hD hc hp (sample_in_cell hc)) (h (left_mem_segment ℝ ..))

private theorem closedCell_marks {D L M c} (hc : cellOK D L M c)
    {p q : Point} (h : sameMarks D L p q) : p ∈ closedCell c ↔ q ∈ closedCell c := by
  simp only [closedCell, mem_ofPred_eq, (h.1 _ hc.1.1).2, (h.1 _ hc.1.2.1).1,
    (h.2 _ hc.2.1).2, (h.2 _ hc.2.2.1).1]

private theorem measurable_cell (c : Cell) : MeasurableSet (cellSet c) := by
  have h (l : Line) : Continuous (fun p : Point => lineR l p.1) := by unfold lineR; fun_prop
  have H (p : Point) : span (lineR (lo c) p.1) (lineR (hi c) p.1) p.2 ↔
      (lineR (lo c) p.1 = lineR (hi c) p.1 ∧ p.2 = lineR (lo c) p.1) ∨
        (lineR (lo c) p.1 < p.2 ∧ p.2 < lineR (hi c) p.1) := by
    unfold span
    split_ifs <;> grind
  unfold cellSet
  simp_rw [H, ofPred_and, ofPred_or]
  apply MeasurableSet.inter
  · by_cases e : (c.1 : ℝ) = c.2.1 <;> simp only [span, e, if_true, if_false, ofPred_and] <;> measurability
  · exact ((isClosed_eq (h _) (h _)).measurableSet.inter
      (isClosed_eq continuous_snd (h _)).measurableSet).union
      ((isOpen_lt (h _) continuous_snd).measurableSet.inter
        (isOpen_lt continuous_snd (h _)).measurableSet)

-- The area of a trapezoid is its width times its height at the midpoint.
private def weight (c : Cell) : ℚ :=
  (c.2.1 - c.1) * (lineQ (hi c) (base c) - lineQ (lo c) (base c))

private theorem weight_nonneg {D L M c} (hc : cellOK D L M c) : 0 ≤ weight c :=
  mul_nonneg (sub_nonneg.mpr hc.1.2.2.1) (sub_nonneg.mpr hc.2.2.2.1.2.2.1)

private theorem volume_cell {D L M c} (hD : rootsIncluded D L) (hc : cellOK D L M c) :
    volume (cellSet c) = ENNReal.ofReal (weight c : ℝ) := by
  by_cases ex : (c.1 : ℝ) = c.2.1
  · have hsub : cellSet c ⊆ ({(c.1 : ℝ)} : Set ℝ) ×ˢ (univ : Set ℝ) := by
      intro p hp
      exact ⟨by simpa [span, ex] using hp.1, trivial⟩
    have hv : volume (({(c.1 : ℝ)} : Set ℝ) ×ˢ (univ : Set ℝ)) = 0 := by
      change ((volume : Measure ℝ).prod volume) _ = _
      rw [Measure.prod_prod]
      simp
    rw [measure_mono_null hsub hv]
    simp [weight, show c.1 = c.2.1 from Rat.cast_injective ex]
  have hxle : (c.1 : ℝ) ≤ c.2.1 := by exact_mod_cast hc.1.2.2.1
  have hs := (sample_in_cell hc).1
  change span (c.1 : ℝ) (c.2.1 : ℝ) (base c : ℝ) at hs
  have hcmp (x : ℝ) (hx : x ∈ Ioo (c.1 : ℝ) (c.2.1 : ℝ)) :=
    cell_line_cmp hD hc (show span (c.1 : ℝ) (c.2.1 : ℝ) x by simpa [span, ex] using hx)
      hs hc.2.1 hc.2.2.1
  by_cases ey : lineQ (lo c) (base c) = lineQ (hi c) (base c)
  · change ((volume : Measure ℝ).prod volume) _ = _
    rw [Measure.prod_apply (measurable_cell c)]
    have hf (x : ℝ) : volume (Prod.mk x ⁻¹' cellSet c) = 0 := by
      apply measure_mono_null (t := {lineR (lo c) x}) _ (by simp)
      intro y hy
      change span (c.1 : ℝ) (c.2.1 : ℝ) x ∧ span _ _ y at hy
      have hx : x ∈ Ioo (c.1 : ℝ) (c.2.1 : ℝ) := by simpa [span, ex] using hy.1
      have e := (hcmp x hx).eq.mpr (by rw [← cast_lineQ, ← cast_lineQ, ey])
      simpa [span, e] using hy.2
    simp [hf, weight, ey]
  · have hlt : ∀ x ∈ Ioo (c.1 : ℝ) (c.2.1 : ℝ), lineR (lo c) x < lineR (hi c) x := by
      intro x hx
      apply (hcmp x hx).lt.mpr
      rw [← cast_lineQ, ← cast_lineQ]
      exact_mod_cast lt_of_le_of_ne hc.2.2.2.1.2.2.1 ey
    have he : cellSet c = regionBetween (lineR (lo c)) (lineR (hi c))
          (Ioo (c.1 : ℝ) (c.2.1 : ℝ)) := by
      ext p
      change (span _ _ _ ∧ span _ _ _) ↔ p.1 ∈ Ioo (c.1 : ℝ) (c.2.1 : ℝ) ∧
        p.2 ∈ Ioo (lineR (lo c) p.1) (lineR (hi c) p.1)
      simp only [span, ex, if_false, mem_Ioo]
      constructor <;> rintro ⟨hx, hy⟩ <;> exact ⟨hx, by simpa [(hlt p.1 hx).ne] using hy⟩
    have integrable (l : Line) : IntegrableOn (lineR l) (Ioo (c.1 : ℝ) (c.2.1 : ℝ)) :=
      ((show Continuous (lineR l) by unfold lineR; fun_prop).integrableOn_Icc).mono_set Ioo_subset_Icc_self
    rw [he]
    change ((volume : Measure ℝ).prod volume) _ = _
    rw [volume_regionBetween_eq_integral (integrable _) (integrable _) measurableSet_Ioo
      (fun x hx => (hlt x hx).le)]
    congr 1
    rw [← integral_Ico_eq_integral_Ioo, integral_Ico_eq_integral_Ioc, ← intervalIntegral.integral_of_le hxle]
    have hd (x : ℝ) : (lineR (hi c) - lineR (lo c)) x =
        (((hi c).1 : ℝ) - (lo c).1) * x + (((hi c).2 : ℝ) - (lo c).2) := by
      simp only [Pi.sub_apply, lineR]
      ring
    simp_rw [hd]
    rw [intervalIntegral.integral_add (by apply Continuous.intervalIntegrable; fun_prop)
      (by apply Continuous.intervalIntegrable; fun_prop),
      intervalIntegral.integral_const_mul, integral_id, intervalIntegral.integral_const]
    simp only [weight, Rat.cast_mul, Rat.cast_sub, cast_lineQ, base, lineR, mid, smul_eq_mul]
    push_cast
    ring

end Cells

section Edges

private abbrev Edge := QPoint × QPoint

private def slope (e : Edge) : ℚ := (e.2.2 - e.1.2) / (e.2.1 - e.1.1)

private def edgeLine (e : Edge) : Line := (slope e, e.1.2 - slope e * e.1.1)

private def lines (M : ℚ) (E : List Edge) : List Line :=
  (0,-1) :: (0,M) :: E.flatMap (fun e => [edgeLine e, (0,e.1.2), (0,e.2.2)])

private def cuts (M : ℚ) (E : List Edge) : List ℚ :=
  -1 :: M :: (E.flatMap fun e => [e.1.1, e.2.1]) ++
    ((lines M E).product (lines M E)).map (fun p => root p.1 p.2)

private theorem cuts_roots (M : ℚ) (E : List Edge) : rootsIncluded (cuts M E) (lines M E) := by
  intro l hl u hu
  simp only [cuts, List.mem_cons, List.mem_append]
  exact Or.inr (List.mem_map.mpr ⟨(l,u), List.mem_product.mpr ⟨hl,hu⟩, rfl⟩)

private theorem edge_marks {M E e} (he : e ∈ E) :
    e.1.1 ∈ cuts M E ∧ e.2.1 ∈ cuts M E ∧ edgeLine e ∈ lines M E ∧
      (0,e.1.2) ∈ lines M E ∧ (0,e.2.2) ∈ lines M E := by
  have h (x : ℚ) (hx : x = e.1.1 ∨ x = e.2.1) : x ∈ cuts M E := by
    simp only [cuts, List.mem_cons, List.mem_append]
    left
    right
    right
    exact List.mem_flatMap.mpr ⟨e,he,by simpa using hx⟩
  have g (l : Line) (hl : l ∈ [edgeLine e,(0,e.1.2),(0,e.2.2)]) : l ∈ lines M E := by
    exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_flatMap.mpr ⟨e, he, hl⟩))
  exact ⟨h _ (Or.inl rfl), h _ (Or.inr rfl), g _ (by simp), g _ (by simp), g _ (by simp)⟩

private def between {K : Type*} [LE K] (a b x : K) : Prop :=
  (a ≤ x ∧ x ≤ b) ∨ (b ≤ x ∧ x ≤ a)

private theorem real_between (a b x : ℝ) : between a b x ↔ x ∈ segment ℝ a b := by
  rw [segment_eq_uIcc]
  rcases le_total a b with h | h <;> simp [between, uIcc_of_le, uIcc_of_ge, h] <;> grind

private theorem segment_real (e : Edge) (p : Point) :
    p ∈ segment ℝ (liftPoint e.1) (liftPoint e.2) ↔
    if e.1.1 = e.2.1 then p.1 = (e.1.1 : ℝ) ∧ between (e.1.2 : ℝ) (e.2.2 : ℝ) p.2
    else p.2 = lineR (edgeLine e) p.1 ∧ between (e.1.1 : ℝ) (e.2.1 : ℝ) p.1 := by
  have seg (a b x : ℝ) : between a b x ↔
      ∃ s ∈ Icc (0:ℝ) 1, (1-s) * a + s * b = x := by
    rw [real_between, segment_eq_image]
    rfl
  by_cases hx : e.1.1 = e.2.1
  · have hx' : (e.1.1 : ℝ) = e.2.1 := by rw [hx]
    rw [if_pos hx, seg, segment_eq_image]
    simp only [mem_image, liftPoint, Prod.smul_mk, Prod.mk_add_mk, smul_eq_mul]
    have h (s : ℝ) : (1-s) * (e.1.1 : ℝ) + s * (e.2.1 : ℝ) = e.1.1 := by rw [← hx']; ring
    simp_rw [h]
    aesop
  · rw [if_neg hx, seg, segment_eq_image]
    simp only [mem_image, liftPoint, Prod.smul_mk, Prod.mk_add_mk, smul_eq_mul]
    have h1 : lineR (edgeLine e) (e.1.1 : ℝ) = e.1.2 := by
      unfold lineR edgeLine
      push_cast
      ring
    have h2 : lineR (edgeLine e) (e.2.1 : ℝ) = e.2.2 := by
      have hh : (e.2.1 : ℝ) - e.1.1 ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast Ne.symm hx)
      unfold lineR edgeLine slope
      push_cast
      field_simp
      ring
    have h (s : ℝ) :
        lineR (edgeLine e) ((1-s)*(e.1.1:ℝ)+s*(e.2.1:ℝ)) = (1-s)*(e.1.2:ℝ)+s*(e.2.2:ℝ) := by
      rw [lineR_combo, h1, h2]
    constructor
    · rintro ⟨s, hs, rfl⟩
      exact ⟨(h s).symm, s, hs, rfl⟩
    · rintro ⟨hy, s, hs, hxs⟩
      exact ⟨s, hs, Prod.ext hxs (by rw [← h, hxs, ← hy])⟩

private def onEdge (e : Edge) (p : QPoint) : Prop :=
  if e.1.1 = e.2.1 then p.1 = e.1.1 ∧ between e.1.2 e.2.2 p.2
  else p.2 = lineQ (edgeLine e) p.1 ∧ between e.1.1 e.2.1 p.1

private theorem onEdge_iff (e : Edge) (p : QPoint) :
    onEdge e p ↔ liftPoint p ∈ segment ℝ (liftPoint e.1) (liftPoint e.2) := by
  rw [segment_real]
  by_cases h : e.1.1 = e.2.1 <;>
    simp [onEdge, h, liftPoint, between, ← cast_lineQ, Rat.cast_injective.eq_iff]

private theorem segment_marks {M E e p q} (he : e ∈ E)
    (h : sameMarks (cuts M E) (lines M E) p q) :
    p ∈ segment ℝ (liftPoint e.1) (liftPoint e.2) ↔
      q ∈ segment ℝ (liftPoint e.1) (liftPoint e.2) := by
  obtain ⟨h₁,h₂,h₃,h₄,h₅⟩ := edge_marks (M := M) he
  have a := h.1 _ h₁
  have b := h.1 _ h₂
  have c := h.2 _ h₃
  have d := h.2 _ h₄
  have f := h.2 _ h₅
  simp only [lineR, Rat.cast_zero, zero_mul, zero_add] at d f
  simp only [segment_real, between, a.eq, a.1, a.2, b.1, b.2, c.eq, d.1, d.2, f.1, f.2]

private def traceEdges (E : List Edge) : Set Point :=
  ⋃ e ∈ {e | e ∈ E}, segment ℝ (liftPoint e.1) (liftPoint e.2)

private theorem mem_traceEdges (E : List Edge) (p : Point) :
    p ∈ traceEdges E ↔ ∃ e ∈ E, p ∈ segment ℝ (liftPoint e.1) (liftPoint e.2) := by
  simp [traceEdges]

private theorem trace_marks {M E p q} (h : sameMarks (cuts M E) (lines M E) p q) :
    p ∈ traceEdges E ↔ q ∈ traceEdges E := by
  simp only [mem_traceEdges]
  exact exists_congr fun e => and_congr_right (fun he => segment_marks he h)

private def det {K : Type*} [Ring K] (a b c d : K × K) : K :=
  (b.1-a.1)*(d.2-c.2) - (b.2-a.2)*(d.1-c.1)

private def numeratorS {K : Type*} [Ring K] (a c d : K × K) : K :=
  (c.1-a.1)*(d.2-c.2) - (c.2-a.2)*(d.1-c.1)

private def numeratorT {K : Type*} [Ring K] (a b c : K × K) : K :=
  (c.1-a.1)*(b.2-a.2) - (c.2-a.2)*(b.1-a.1)

private def crossQ (e f : Edge) : Prop :=
  det e.1 e.2 f.1 f.2 ≠ 0 ∧
    numeratorS e.1 f.1 f.2 / det e.1 e.2 f.1 f.2 ∈ Ioo (0:ℚ) 1 ∧
    numeratorT e.1 e.2 f.1 / det e.1 e.2 f.1 f.2 ∈ Ioo (0:ℚ) 1

private theorem crosses_det (a b c d : Point) :
    crosses a b c d ↔ det a b c d ≠ 0 ∧
      numeratorS a c d / det a b c d ∈ Ioo (0:ℝ) 1 ∧
      numeratorT a b c / det a b c d ∈ Ioo (0:ℝ) 1 := by
  unfold crosses
  change (det a b c d ≠ 0 ∧ _) ↔ _
  refine and_congr_right ?_
  intro hn
  constructor
  · rintro ⟨s, hs, t, ht, h⟩
    have h1 := congrArg Prod.fst h
    have h2 := congrArg Prod.snd h
    change (1-s)*a.1+s*b.1 = (1-t)*c.1+t*d.1 at h1
    change (1-s)*a.2+s*b.2 = (1-t)*c.2+t*d.2 at h2
    have es : numeratorS a c d / det a b c d = s := by
      apply (div_eq_iff hn).2
      unfold numeratorS det
      linear_combination -(d.2-c.2)*h1 + (d.1-c.1)*h2
    have et : numeratorT a b c / det a b c d = t := by
      apply (div_eq_iff hn).2
      unfold numeratorT det
      linear_combination -(b.2-a.2)*h1 + (b.1-a.1)*h2
    exact ⟨es.symm ▸ hs, et.symm ▸ ht⟩
  · rintro ⟨hs, ht⟩
    refine ⟨_, hs, _, ht, Prod.ext ?_ ?_⟩ <;>
      simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul] <;> field_simp [hn] <;>
      unfold numeratorS numeratorT det <;> ring

private theorem crossQ_iff (e f : Edge) :
    crossQ e f ↔ crosses (liftPoint e.1) (liftPoint e.2) (liftPoint f.1) (liftPoint f.2) := by
  rw [crosses_det]
  have h₁ : det (liftPoint e.1) (liftPoint e.2) (liftPoint f.1) (liftPoint f.2) =
      (det e.1 e.2 f.1 f.2 : ℚ) := by simp [det, liftPoint]
  have h₂ : numeratorS (liftPoint e.1) (liftPoint f.1) (liftPoint f.2) =
      (numeratorS e.1 f.1 f.2 : ℚ) := by simp [numeratorS, liftPoint]
  have h₃ : numeratorT (liftPoint e.1) (liftPoint e.2) (liftPoint f.1) =
      (numeratorT e.1 e.2 f.1 : ℚ) := by simp [numeratorT, liftPoint]
  rw [h₁,h₂,h₃]
  unfold crossQ
  rw [← Rat.cast_div, ← Rat.cast_div]
  have hz : ((det e.1 e.2 f.1 f.2 : ℚ) : ℝ) = 0 ↔ det e.1 e.2 f.1 f.2 = 0 := by
    exact_mod_cast (Iff.rfl : det e.1 e.2 f.1 f.2 = 0 ↔ det e.1 e.2 f.1 f.2 = 0)
  have hI (q : ℚ) : q ∈ Ioo (0:ℚ) 1 ↔ (q : ℝ) ∈ Ioo (0:ℝ) 1 := by
    change (0 < q ∧ q < 1) ↔ (0 < (q : ℝ) ∧ (q : ℝ) < 1)
    exact_mod_cast (Iff.rfl : (0 < q ∧ q < 1) ↔ (0 < q ∧ q < 1))
  exact and_congr (not_congr hz.symm) (and_congr (hI _) (hI _))

end Edges

section Layout

private noncomputable def filterP {α : Type*} (p : α → Prop) (xs : List α) : List α := by
  classical
  exact xs.filter (fun x => decide (p x))

@[simp] private theorem mem_filterP {α : Type*} {p : α → Prop} {xs : List α} {x : α} :
    x ∈ filterP p xs ↔ x ∈ xs ∧ p x := by simp [filterP]

private theorem filterP_sublist {α : Type*} (p : α → Prop) (xs : List α) :
    (filterP p xs).Sublist xs := List.filter_sublist

private noncomputable def dedupOn {α β : Type*} (k : α → β) (xs : List α) : List α := by
  classical
  exact xs.foldr (fun a l => if k a ∈ l.map k then l else a :: l) []

private theorem dedupOn_cons {α β : Type*} (k : α → β) (a : α) (xs : List α) :
    dedupOn k (a :: xs) = (by
      classical
      exact if k a ∈ (dedupOn k xs).map k then dedupOn k xs else a :: dedupOn k xs) := by
  classical
  rfl

private theorem dedupOn_sublist {α β : Type*} (k : α → β) (xs : List α) :
    (dedupOn k xs).Sublist xs := by
  induction xs with
  | nil => exact List.Sublist.slnil
  | cons a xs ih =>
    rw [dedupOn_cons]
    split_ifs
    · exact ih.cons _
    · exact ih.cons_cons _

private theorem dedupOn_key {α β : Type*} (k : α → β) (xs : List α) (a : α) (ha : a ∈ xs) :
    ∃ b ∈ dedupOn k xs, k a = k b := by
  induction xs with
  | nil => simp at ha
  | cons y ys ih =>
    rw [dedupOn_cons]
    rcases List.mem_cons.mp ha with rfl | ha
    · split_ifs with h
      · obtain ⟨b,hb,hb'⟩ := List.mem_map.mp h
        exact ⟨b,hb,hb'.symm⟩
      · exact ⟨a,by simp,rfl⟩
    · obtain ⟨b,hb,he⟩ := ih ha
      split_ifs
      · exact ⟨b,hb,he⟩
      · exact ⟨b,List.mem_cons_of_mem _ hb,he⟩

private theorem dedupOn_nodup {α β : Type*} (k : α → β) (xs : List α) :
    ((dedupOn k xs).map k).Nodup := by
  induction xs with
  | nil => exact List.nodup_nil
  | cons a xs ih =>
    rw [dedupOn_cons]
    split_ifs with h
    · exact ih
    · exact List.nodup_cons.mpr ⟨h,ih⟩

private def markQ (x y : ℚ) : Bool × Bool := (decide (x ≤ y), decide (y ≤ x))

private def marksQ (D : List ℚ) (L : List Line) (p : QPoint) : List (Bool × Bool) :=
  (D.map fun x => markQ p.1 x) ++ L.map (fun l => markQ p.2 (lineQ l p.1))

private theorem marksQ_iff (D : List ℚ) (L : List Line) (p q : QPoint) :
    marksQ D L p = marksQ D L q ↔ sameMarks D L (liftPoint p) (liftPoint q) := by
  have H (a b c d : ℚ) : markQ a b = markQ c d ↔ sameCmp (a : ℝ) (b : ℝ) (c : ℝ) (d : ℝ) := by
    simp [markQ, sameCmp, decide_eq_decide]
  have app : marksQ D L p = marksQ D L q ↔
      (D.map fun x => markQ p.1 x) = (D.map fun x => markQ q.1 x) ∧
        (L.map fun l => markQ p.2 (lineQ l p.1)) = (L.map fun l => markQ q.2 (lineQ l q.1)) := by
    unfold marksQ
    constructor
    · intro h
      have hl : (D.map fun x => markQ p.1 x).length = (D.map fun x => markQ q.1 x).length := by simp
      exact List.append_inj h hl
    · rintro ⟨h,g⟩
      rw [h,g]
  rw [app]
  simp only [List.map_eq_map_iff, H, cast_lineQ, sameMarks, liftPoint]

-- Cells with the same comparisons against all cuts and lines represent the same set.
private noncomputable def cells (M : ℚ) (E : List Edge) : List Cell :=
  let D := cuts M E
  let L := lines M E
  dedupOn (fun c => marksQ D L (sample c))
    (filterP (cellOK D L M) (D.product (D.product (L.product L))))

private theorem cells_ok {M E c} (hc : c ∈ cells M E) :
    cellOK (cuts M E) (lines M E) M c :=
  (mem_filterP.mp ((dedupOn_sublist _ _).subset hc)).2

private theorem cells_cover {M E p} (hp : p ∈ box M) :
    ∃ c ∈ cells M E, p ∈ cellSet c := by
  obtain ⟨c,hc,hp⟩ := exists_cell (cuts_roots M E) (by simp [cuts])
    (by simp [cuts]) (by simp [lines]) (by simp [lines]) hp
  have hm : c ∈ filterP (cellOK (cuts M E) (lines M E) M)
      ((cuts M E).product ((cuts M E).product ((lines M E).product (lines M E)))) := by
    apply mem_filterP.mpr
    refine ⟨?_,hc⟩
    rcases c with ⟨a,b,l,u⟩
    change (a,b,l,u) ∈ (cuts M E ×ˢ (cuts M E ×ˢ (lines M E ×ˢ lines M E)))
    simp only [List.mem_product]
    exact ⟨hc.1.1,hc.1.2.1,hc.2.1,hc.2.2.1⟩
  obtain ⟨d,hd,he⟩ := dedupOn_key (fun c => marksQ (cuts M E) (lines M E) (sample c)) _ c hm
  exact ⟨d, hd, (mem_cell_iff_marks (cuts_roots M E) (cells_ok hd) p).mpr <|
    ((mem_cell_iff_marks (cuts_roots M E) hc p).mp hp).trans ((marksQ_iff ..).mp he)⟩

private theorem cells_disjoint {M E c d} (hc : c ∈ cells M E) (hd : d ∈ cells M E) (hne : c ≠ d) :
    Disjoint (cellSet c) (cellSet d) := by
  refine disjoint_left.2 fun p hp hq => hne ?_
  have h₁ := (mem_cell_iff_marks (cuts_roots M E) (cells_ok hc) p).mp hp
  have h₂ := (mem_cell_iff_marks (cuts_roots M E) (cells_ok hd) p).mp hq
  have he := (marksQ_iff ..).mpr (h₁.symm.trans h₂)
  have H := dedupOn_nodup (fun c => marksQ (cuts M E) (lines M E) (sample c))
    (filterP (cellOK (cuts M E) (lines M E) M)
      ((cuts M E).product ((cuts M E).product ((lines M E).product (lines M E)))))
  exact (List.nodup_map_iff_inj_on (H.of_map _) |>.mp H) _ hc _ hd he

private theorem cells_in_box {M E c} (hc : c ∈ cells M E) : cellSet c ⊆ box M :=
  cell_subset_box (cuts_roots M E) (cells_ok hc) (by simp [lines]) (by simp [lines])

private theorem closedCells_in_box {M E c} (hc : c ∈ cells M E) : closedCell c ⊆ box M := by
  rw [← closure_cell (cuts_roots M E) (cells_ok hc)]
  exact closure_minimal (cells_in_box hc) (isClosed_Icc.prod isClosed_Icc)

-- The exterior of the bounding square is a single additional cell.
private abbrev Node := Option Cell

private def nodeSet (M : ℚ) (i : Node) : Set Point :=
  match i with
  | none => (box M)ᶜ
  | some c => cellSet c

private def nodePoint (i : Node) : QPoint :=
  match i with
  | none => (-2,-2)
  | some c => sample c

private def inInterior {K : Type*} [LinearOrder K] [Neg K] [One K] (M : K) (p : K × K) : Prop :=
  -1 < p.1 ∧ p.1 < M ∧ -1 < p.2 ∧ p.2 < M

private def closedMem (M : ℚ) (i j : Node) : Prop :=
  match i, j with
  | none, none => True
  | none, some c => ¬ inInterior M (sample c)
  | some _, none => False
  | some d, some c =>
    let p := sample c
    d.1 ≤ p.1 ∧ p.1 ≤ d.2.1 ∧ lineQ (lo d) p.1 ≤ p.2 ∧ p.2 ≤ lineQ (hi d) p.1

private noncomputable def allNodes (M : ℚ) (E : List Edge) : List Node :=
  none :: (cells M E).map some

private noncomputable def nodes (M : ℚ) (E : List Edge) : List Node :=
  filterP (fun i => match i with
    | none => True
    | some c => ¬ ∃ e ∈ E, onEdge e (sample c)) (allNodes M E)

@[simp] private theorem none_mem_allNodes (M E) : none ∈ allNodes M E := by simp [allNodes]
@[simp] private theorem none_mem_nodes (M E) : none ∈ nodes M E := by simp [nodes]
@[simp] private theorem some_mem_allNodes {M E c} : some c ∈ allNodes M E ↔ c ∈ cells M E := by
  simp [allNodes]

private theorem allNodes_ne {M E i j} (hi : i ∈ allNodes M E) (hj : j ∈ allNodes M E) (h : i ≠ j) :
    Disjoint (nodeSet M i) (nodeSet M j) := by
  cases i <;> cases j
  · exact (h rfl).elim
  · exact disjoint_left.mpr fun _ hx hy => hx (cells_in_box (some_mem_allNodes.mp hj) hy)
  · exact disjoint_left.mpr fun _ hx hy => hy (cells_in_box (some_mem_allNodes.mp hi) hx)
  · exact cells_disjoint (some_mem_allNodes.mp hi) (some_mem_allNodes.mp hj) (by simpa using h)

private theorem allNodes_cover (M E) (p : Point) : ∃ i ∈ allNodes M E, p ∈ nodeSet M i := by
  by_cases hp : p ∈ box M
  · obtain ⟨c,hc,h⟩ := cells_cover (E := E) hp
    exact ⟨some c,some_mem_allNodes.mpr hc,h⟩
  · exact ⟨none,none_mem_allNodes _ _,hp⟩

private theorem nodePoint_mem {M E i} (hi : i ∈ allNodes M E) :
    liftPoint (nodePoint i) ∈ nodeSet M i := by
  cases i with
  | none =>
    change ¬ (liftPoint ((-2,-2) : QPoint)) ∈ box M
    norm_num [liftPoint, box]
  | some c => exact sample_in_cell (cells_ok (some_mem_allNodes.mp hi))

private theorem closure_outer (M : ℚ) :
    closure ((box M)ᶜ) = {p : Point | ¬ inInterior (M : ℝ) p} := by
  rw [closure_compl, box, interior_prod_eq, interior_Icc]
  ext p
  simp only [mem_compl_iff, mem_prod, mem_Ioo, mem_ofPred_eq, inInterior]
  tauto

private theorem closedMem_at {M E i j} (hi : i ∈ allNodes M E) (hj : j ∈ allNodes M E)
    {p : Point} (hp : p ∈ nodeSet M j) :
    closedMem M i j ↔ p ∈ closure (nodeSet M i) := by
  cases i <;> cases j
  · exact iff_true_intro (subset_closure hp) |>.symm
  · rename_i c
    have H := (mem_cell_iff_marks (cuts_roots M E) (cells_ok (some_mem_allNodes.mp hj)) p).mp hp
    have h₁ := (H.1 (-1) (by simp [cuts])).gt
    have h₂ := (H.1 M (by simp [cuts])).lt
    have h₃ := (H.2 (0,-1) (by simp [lines])).gt
    have h₄ := (H.2 (0,M) (by simp [lines])).lt
    change ¬ inInterior M (sample c) ↔ p ∈ closure (box M)ᶜ
    rw [closure_outer]
    simp only [inInterior, mem_ofPred_eq]
    simp only [liftPoint, sample, Rat.cast_neg, Rat.cast_one, Rat.cast_zero, zero_mul, zero_add, lineR]
      at h₁ h₂ h₃ h₄
    simp only [h₁, h₂, h₃, h₄, sample, Rat.cast_lt]
    norm_cast
  · rename_i c
    have h := cells_ok (some_mem_allNodes.mp hi)
    change False ↔ p ∈ closure (cellSet c)
    rw [closure_cell (cuts_roots M E) h]
    exact iff_false_intro (fun h => hp (closedCells_in_box (some_mem_allNodes.mp hi) h)) |>.symm
  · rename_i c d
    have hc := cells_ok (some_mem_allNodes.mp hi)
    have hd := cells_ok (some_mem_allNodes.mp hj)
    have H := (mem_cell_iff_marks (cuts_roots M E) hd p).mp hp
    change closedMem M (some c) (some d) ↔ p ∈ closure (cellSet c)
    rw [closure_cell (cuts_roots M E) hc, closedCell_marks hc H]
    simp only [closedMem, closedCell, mem_ofPred_eq, liftPoint, ← cast_lineQ, Rat.cast_le]

private theorem nodeTrace {M E i p} (hi : i ∈ allNodes M E) (hp : p ∈ nodeSet M i)
    (ht : traceEdges E ⊆ box M) : i ∈ nodes M E ↔ p ∈ (traceEdges E)ᶜ := by
  rw [nodes, mem_filterP, and_iff_right hi]
  cases i with
  | none => exact iff_true_intro (fun h => hp (ht h)) |>.symm
  | some c =>
    have H := (mem_cell_iff_marks (cuts_roots M E) (cells_ok (some_mem_allNodes.mp hi)) p).mp hp
    simp only [mem_compl_iff, trace_marks H, mem_traceEdges, ← onEdge_iff]

private theorem outside_preconnected (M : ℚ) : IsPreconnected ((box M)ᶜ) := by
  let xl : Set Point := Iio (-1 : ℝ) ×ˢ univ
  let xr : Set Point := Ioi (M : ℝ) ×ˢ univ
  let yl : Set Point := univ ×ˢ Iio (-1 : ℝ)
  let yr : Set Point := univ ×ˢ Ioi (M : ℝ)
  have exl : IsPreconnected xl := ((convex_Iio _).prod convex_univ).isPreconnected
  have exr : IsPreconnected xr := ((convex_Ioi _).prod convex_univ).isPreconnected
  have eyl : IsPreconnected yl := (convex_univ.prod (convex_Iio _)).isPreconnected
  have eyr : IsPreconnected yr := (convex_univ.prod (convex_Ioi _)).isPreconnected
  have h₁ : IsPreconnected (xl ∪ yl) := exl.union' ⟨(-2,-2), by norm_num [xl,yl]⟩ eyl
  have h₂ : IsPreconnected ((xl ∪ yl) ∪ xr) := h₁.union'
    ⟨((M : ℝ)+1,-2), by simp [xl,xr,yl]⟩ exr
  have h₃ : IsPreconnected (((xl ∪ yl) ∪ xr) ∪ yr) := h₂.union'
    ⟨(-2,(M : ℝ)+1), by simp [xl,yr]⟩ eyr
  convert h₃ using 1
  ext p
  simp only [box, xl, xr, yl, yr, mem_compl_iff, mem_union, mem_prod, mem_Icc, mem_Iio, mem_Ioi, mem_univ, and_true, true_and, not_and_or, not_le]
  tauto

private theorem outside_unbounded (M : ℚ) : ¬ Bornology.IsBounded ((box M)ᶜ) := by
  intro h
  have h' := (LipschitzWith.prod_fst.isBounded_image h).subset
    (show Ioi (M : ℝ) ⊆ Prod.fst '' (box M)ᶜ from
      fun t ht => ⟨(t,0), fun h' => (not_le_of_gt ht) h'.1.2, rfl⟩)
  exact not_bddAbove_Ioi _ h'.bddAbove

private theorem nodePreconnected {M E i} (hi : i ∈ allNodes M E) :
    IsPreconnected (nodeSet M i) := by
  cases i with
  | none => exact outside_preconnected M
  | some c => exact (convex_cell (cuts_roots M E) (cells_ok (some_mem_allNodes.mp hi))).isPreconnected

end Layout

section Components

private def near (M : ℚ) (i j : Node) : Prop := closedMem M i j ∨ closedMem M j i

-- Two nodes are linked when every set of nodes closed under adjacency that
-- contains the first also contains the second.
private def linked (M : ℚ) (E : List Edge) (i j : Node) : Prop :=
  ∀ A ∈ (nodes M E).sublists', (∀ a ∈ A, ∀ b ∈ nodes M E, near M a b → b ∈ A) →
    i ∈ A → j ∈ A

private def component (E : List Edge) (i : Node) : Set Point :=
  connectedComponentIn (traceEdges E)ᶜ (liftPoint (nodePoint i))

private theorem nodes_all {M E i} (hi : i ∈ nodes M E) : i ∈ allNodes M E :=
  (mem_filterP.mp hi).1

private theorem nodes_subset {M E i} (ht : traceEdges E ⊆ box M) (hi : i ∈ nodes M E) :
    nodeSet M i ⊆ (traceEdges E)ᶜ := fun _ hp => (nodeTrace (nodes_all hi) hp ht).mp hi

private theorem nodes_cover {M E} (ht : traceEdges E ⊆ box M) {p : Point}
    (hp : p ∈ (traceEdges E)ᶜ) : ∃ i ∈ nodes M E, p ∈ nodeSet M i := by
  obtain ⟨i,hi,h⟩ := allNodes_cover M E p
  exact ⟨i,(nodeTrace hi h ht).mpr hp,h⟩

private theorem cell_in_component {M E i} (ht : traceEdges E ⊆ box M) (hi : i ∈ nodes M E) :
    nodeSet M i ⊆ component E i :=
  (nodePreconnected (nodes_all hi)).subset_connectedComponentIn
    (nodePoint_mem (nodes_all hi)) (nodes_subset ht hi)

private theorem component_eq_of_near {M E i j} (ht : traceEdges E ⊆ box M)
    (hi : i ∈ nodes M E) (hj : j ∈ nodes M E) (h : near M i j) :
    component E i = component E j := by
  have H (i j : Node) (hi : i ∈ nodes M E) (hj : j ∈ nodes M E)
      (h : closedMem M i j) : component E i = component E j := by
    let x := liftPoint (nodePoint j)
    have hx : x ∈ nodeSet M j := nodePoint_mem (nodes_all hj)
    have hcl := (closedMem_at (nodes_all hi) (nodes_all hj) hx).mp h
    have hc : IsPreconnected (insert x (nodeSet M i)) :=
      (nodePreconnected (nodes_all hi)).subset_closure (subset_insert _ _)
        (insert_subset_iff.mpr ⟨hcl, subset_closure⟩)
    have hsub : insert x (nodeSet M i) ⊆ component E i :=
      hc.subset_connectedComponentIn (subset_insert _ _ (nodePoint_mem (nodes_all hi)))
        (insert_subset_iff.mpr ⟨nodes_subset ht hj hx, nodes_subset ht hi⟩)
    exact connectedComponentIn_eq (hsub (mem_insert _ _))
  exact h.elim (H i j hi hj) (fun h => (H j i hj hi h).symm)

private theorem linked_iff {M E i j} (ht : traceEdges E ⊆ box M)
    (hi : i ∈ nodes M E) (hj : j ∈ nodes M E) :
    linked M E i j ↔ liftPoint (nodePoint j) ∈ component E i := by
  classical
  constructor
  · intro h
    let A := filterP (fun a => liftPoint (nodePoint a) ∈ component E i) (nodes M E)
    apply (mem_filterP.mp (h A (List.mem_sublists'.mpr (filterP_sublist ..)) ?_ ?_)).2
    · intro a ha b hb hab
      apply mem_filterP.mpr
      refine ⟨hb, ?_⟩
      have ha' := mem_filterP.mp ha
      have he : component E i = component E a := connectedComponentIn_eq ha'.2
      rw [he, component_eq_of_near ht ha'.1 hb hab]
      exact cell_in_component ht hb (nodePoint_mem (nodes_all hb))
    · exact mem_filterP.mpr ⟨hi, cell_in_component ht hi (nodePoint_mem (nodes_all hi))⟩
  · intro h A hA hnear hAi
    have hsub : A.Sublist (nodes M E) := List.mem_sublists'.mp hA
    by_contra hAj
    let F (a : Node) := closure (nodeSet M a)
    let U := ⋃ a ∈ {a : Node | a ∈ A}, F a
    let V := ⋃ a ∈ {a : Node | a ∈ nodes M E ∧ a ∉ A}, F a
    have hU : IsClosed U := (List.finite_toSet A).isClosed_biUnion (fun _ _ => isClosed_closure)
    have hV : IsClosed V := ((List.finite_toSet (nodes M E)).subset
      (show {a : Node | a ∈ nodes M E ∧ a ∉ A} ⊆ _ from fun _ h => h.1)).isClosed_biUnion
        (fun _ _ => isClosed_closure)
    have hcover : component E i ⊆ U ∪ V := by
      intro p hp
      obtain ⟨a,ha,hpa⟩ := nodes_cover ht (connectedComponentIn_subset _ _ hp)
      by_cases h : a ∈ A
      · exact Or.inl (mem_iUnion₂.mpr ⟨a,h,subset_closure hpa⟩)
      · exact Or.inr (mem_iUnion₂.mpr ⟨a,⟨ha,h⟩,subset_closure hpa⟩)
    have hdis : component E i ∩ (U ∩ V) = ∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      rintro p ⟨hp,hu,hv⟩
      obtain ⟨a,ha,hpa⟩ := nodes_cover ht (connectedComponentIn_subset _ _ hp)
      obtain ⟨b,hb,hpb⟩ := mem_iUnion₂.mp hu
      obtain ⟨c,hc,hpc⟩ := mem_iUnion₂.mp hv
      have hb' : near M b a :=
        Or.inl ((closedMem_at (nodes_all (hsub.subset hb)) (nodes_all ha) hpa).mpr hpb)
      have hc' : near M a c :=
        Or.inr ((closedMem_at (nodes_all hc.1) (nodes_all ha) hpa).mpr hpc)
      exact hc.2 (hnear a (hnear b hb a ha hb') c hc.1 hc')
    rcases isPreconnected_iff_subset_of_disjoint_closed.mp isPreconnected_connectedComponentIn
      U V hU hV hcover hdis with H | H
    · have hpU := H h
      have hpV : liftPoint (nodePoint j) ∈ V :=
        mem_iUnion₂.mpr ⟨j,⟨hj,hAj⟩,subset_closure (nodePoint_mem (nodes_all hj))⟩
      have bad : liftPoint (nodePoint j) ∈ component E i ∩ (U ∩ V) := ⟨h,hpU,hpV⟩
      simp [hdis] at bad
    · have hx := nodePoint_mem (nodes_all hi)
      have hxC := cell_in_component ht hi hx
      have hxU : liftPoint (nodePoint i) ∈ U := mem_iUnion₂.mpr ⟨i,hAi,subset_closure hx⟩
      have bad : liftPoint (nodePoint i) ∈ component E i ∩ (U ∩ V) := ⟨hxC,hxU,H hxC⟩
      simp [hdis] at bad

private theorem linked_eq {M E i j} (ht : traceEdges E ⊆ box M)
    (hi : i ∈ nodes M E) (hj : j ∈ nodes M E) :
    linked M E i j ↔ component E i = component E j := by
  rw [linked_iff ht hi hj]
  constructor
  · exact connectedComponentIn_eq
  · intro h
    rw [h]
    exact cell_in_component ht hj (nodePoint_mem (nodes_all hj))

private theorem component_union {M E i} (ht : traceEdges E ⊆ box M) (hi : i ∈ nodes M E) :
    component E i = ⋃ j ∈ {j : Node | j ∈ nodes M E ∧ linked M E i j}, nodeSet M j := by
  ext p
  simp only [mem_iUnion, mem_ofPred_eq]
  constructor
  · intro hp
    obtain ⟨j,hj,hpj⟩ := nodes_cover ht (connectedComponentIn_subset _ _ hp)
    have he := connectedComponentIn_eq (cell_in_component ht hj hpj)
    have e := connectedComponentIn_eq hp
    have eq : component E i = component E j := e.trans he.symm
    exact ⟨j,⟨hj,(linked_eq ht hi hj).mpr eq⟩,hpj⟩
  · rintro ⟨j,⟨hj,hl⟩,hp⟩
    rw [(linked_eq ht hi hj).mp hl]
    exact cell_in_component ht hj hp

private def bounded (M : ℚ) (E : List Edge) (i : Node) : Prop := ¬ linked M E i none

private theorem bounded_iff {M E i} (ht : traceEdges E ⊆ box M) (hi : i ∈ nodes M E) :
    bounded M E i ↔ Bornology.IsBounded (component E i) := by
  constructor
  · intro h
    apply ((isCompact_Icc.prod isCompact_Icc).isBounded : Bornology.IsBounded (box M)).subset
    rw [component_union ht hi]
    intro p hp
    obtain ⟨j,hj,hp⟩ := mem_iUnion₂.mp hp
    cases j with
    | none => exact (h hj.2).elim
    | some c => exact cells_in_box (some_mem_allNodes.mp (nodes_all hj.1)) hp
  · intro h he
    rw [(linked_eq ht hi (none_mem_nodes M E)).mp he] at h
    exact outside_unbounded M (h.subset (cell_in_component ht (none_mem_nodes M E)))

private theorem component_face {M E i} (ht : traceEdges E ⊆ box M) (hi : i ∈ nodes M E) :
    bounded M E i ↔ face (traceEdges E) (component E i) :=
  ⟨fun h => ⟨(bounded_iff ht hi).mp h, _, nodes_subset ht hi (nodePoint_mem (nodes_all hi)), rfl⟩,
    fun h => (bounded_iff ht hi).mpr h.1⟩

private theorem face_component {M E U} (ht : traceEdges E ⊆ box M) (h : face (traceEdges E) U) :
    ∃ i ∈ nodes M E, bounded M E i ∧ component E i = U := by
  obtain ⟨hb,p,hp,rfl⟩ := h
  obtain ⟨i,hi,hpi⟩ := nodes_cover ht hp
  have he := connectedComponentIn_eq (cell_in_component ht hi hpi)
  have he' : component E i = connectedComponentIn (traceEdges E)ᶜ p := he
  refine ⟨i,hi,(bounded_iff ht hi).mpr ?_,he'⟩
  rw [he']
  exact hb

private theorem finite_closure_union {α : Type*} {s : Set α} (hs : s.Finite) (F : α → Set Point) :
    closure (⋃ i ∈ s, F i) = ⋃ i ∈ s, closure (F i) := by
  let : Finite s := hs.to_subtype
  simp only [biUnion_eq_iUnion, closure_iUnion_of_finite]

-- The witness cell may lie on the trace. This detects contacts at a single point.
private def touching (M : ℚ) (E : List Edge) (i j : Node) : Prop :=
  ∃ a ∈ nodes M E, ∃ b ∈ nodes M E, linked M E i a ∧ linked M E j b ∧
    ∃ c ∈ allNodes M E, closedMem M a c ∧ closedMem M b c

private theorem touching_iff {M E i j} (ht : traceEdges E ⊆ box M)
    (hi : i ∈ nodes M E) (hj : j ∈ nodes M E) :
    touching M E i j ↔ (closure (component E i) ∩ closure (component E j)).Nonempty := by
  have H (i : Node) (hi : i ∈ nodes M E) :
      closure (component E i) = ⋃ a ∈ {a : Node | a ∈ nodes M E ∧ linked M E i a},
        closure (nodeSet M a) := by
    rw [component_union ht hi]
    exact finite_closure_union ((List.finite_toSet _).subset fun _ h => h.1) _
  rw [H i hi, H j hj]
  constructor
  · rintro ⟨a,ha,b,hb,hai,hbj,c,hc,hac,hbc⟩
    have hp := nodePoint_mem hc
    exact ⟨_,mem_iUnion₂.mpr ⟨a,⟨ha,hai⟩,(closedMem_at (nodes_all ha) hc hp).mp hac⟩,
      mem_iUnion₂.mpr ⟨b,⟨hb,hbj⟩,(closedMem_at (nodes_all hb) hc hp).mp hbc⟩⟩
  · rintro ⟨p,hp,hq⟩
    obtain ⟨a,ha,hpa⟩ := mem_iUnion₂.mp hp
    obtain ⟨b,hb,hpb⟩ := mem_iUnion₂.mp hq
    obtain ⟨c,hc,hpc⟩ := allNodes_cover M E p
    exact ⟨a,ha.1,b,hb.1,ha.2,hb.2,c,hc,(closedMem_at (nodes_all ha.1) hc hpc).mpr hpa,
      (closedMem_at (nodes_all hb.1) hc hpc).mpr hpb⟩

end Components

section Areas

-- Membership encodes one color. It is constant within each bounded component
-- and differs between distinct components whose closures meet.
private def paletteOK (M : ℚ) (E : List Edge) (A : List Node) : Prop :=
  ∀ i ∈ nodes M E, ∀ j ∈ nodes M E, bounded M E i → bounded M E j →
    (linked M E i j → (i ∈ A ↔ j ∈ A)) ∧
    (¬ linked M E i j → touching M E i j → (i ∈ A ↔ j ∉ A))

private noncomputable def paint (E : List Edge) (M : ℚ) (f : Set Point → Bool) : List Node :=
  filterP (fun i => f (component E i) = true) (nodes M E)

private theorem paint_ok {M E f} (ht : traceEdges E ⊆ box M) (hf : coloring (traceEdges E) f) :
    paletteOK M E (paint E M f) := by
  intro i hi j hj bi bj
  simp only [paint, mem_filterP, hi, hj, true_and, linked_eq ht hi hj, touching_iff ht hi hj]
  refine ⟨fun h => by rw [h], fun hn h => ?_⟩
  have H := hf _ _ ((component_face ht hi).mp bi) ((component_face ht hj).mp bj) hn h
  cases h₁ : f (component E i) <;> cases h₂ : f (component E j) <;> simp_all

private noncomputable def paintColor (M : ℚ) (E : List Edge) (A : List Node) (U : Set Point) : Bool := by
  classical
  exact decide (∃ i ∈ nodes M E, bounded M E i ∧ component E i = U ∧ i ∈ A)

private theorem paintColor_correct {M E A i} (ht : traceEdges E ⊆ box M)
    (hA : paletteOK M E A) (hi : i ∈ nodes M E) (bi : bounded M E i) :
    paintColor M E A (component E i) = true ↔ i ∈ A := by
  simp only [paintColor, decide_eq_true_eq]
  constructor
  · rintro ⟨j,hj,bj,e,hj'⟩
    exact ((hA j hj i hi bj bi).1 ((linked_eq ht hj hi).mpr e)).mp hj'
  · intro h
    exact ⟨i,hi,bi,rfl,h⟩

private theorem paintColor_ok {M E A} (ht : traceEdges E ⊆ box M)
    (hA : paletteOK M E A) : coloring (traceEdges E) (paintColor M E A) := by
  intro U V hU hV hn hm
  obtain ⟨i,hi,bi,rfl⟩ := face_component ht hU
  obtain ⟨j,hj,bj,rfl⟩ := face_component ht hV
  have H := (hA i hi j hj bi bj).2 (fun h => hn ((linked_eq ht hi hj).mp h))
    ((touching_iff ht hi hj).mpr hm)
  rw [← paintColor_correct ht hA hi bi, ← paintColor_correct ht hA hj bj] at H
  intro h
  rw [h] at H
  tauto

private def nodeWeight (i : Node) : ℚ := i.elim 0 weight

private noncomputable def colorNodes (M : ℚ) (E : List Edge) (A : List Node) (b : Bool) : List Node :=
  filterP (fun i => bounded M E i ∧ (i ∈ A ↔ b = true)) (nodes M E)

private noncomputable def areaQ (M : ℚ) (E : List Edge) (A : List Node) (b : Bool) : ℚ :=
  ((colorNodes M E A b).map nodeWeight).sum

private theorem nodes_nodup (M E) : (nodes M E).Nodup := by
  apply (filterP_sublist ..).nodup
  apply List.nodup_cons.mpr
  refine ⟨by simp, ?_⟩
  apply List.Nodup.map (Option.some_injective Cell)
  exact (dedupOn_nodup _ _).of_map _

private theorem coloredArea_eq {M E A f} (ht : traceEdges E ⊆ box M)
    (ha : ∀ i ∈ nodes M E, bounded M E i → (f (component E i) = true ↔ i ∈ A))
    (b : Bool) : coloredArea (traceEdges E) f b = ENNReal.ofReal (areaQ M E A b : ℝ) := by
  classical
  let l := colorNodes M E A b
  have hn : l.Nodup := (filterP_sublist ..).nodup (nodes_nodup M E)
  have no (i : Node) (hi : i ∈ l) : i ≠ none := by
    rintro rfl
    exact (mem_filterP.mp hi).2.1 ((linked_eq ht (none_mem_nodes M E) (none_mem_nodes M E)).mpr rfl)
  have aux (i : Node) (hi : i ∈ l) :
      f (component E i) = b := by
    obtain ⟨hm,hb,hc⟩ := mem_filterP.mp hi
    have H := (ha i hm hb).trans hc
    cases hb : b <;> cases hf : f (component E i) <;> simp_all
  have he : (⋃ U ∈ {U : Set Point | face (traceEdges E) U ∧ f U = b}, U) =
      ⋃ i ∈ l.toFinset, nodeSet M i := by
    ext p
    simp only [mem_iUnion, mem_ofPred_eq, List.mem_toFinset]
    constructor
    · rintro ⟨U,⟨hU,hf⟩,hp⟩
      obtain ⟨i,hi,bi,rfl⟩ := face_component ht hU
      rw [component_union ht hi] at hp
      obtain ⟨j,hj,hpj⟩ := mem_iUnion₂.mp hp
      have eq := (linked_eq ht hi hj.1).mp hj.2
      have bj := (bounded_iff ht hj.1).mpr (eq ▸ (bounded_iff ht hi).mp bi)
      refine ⟨j,mem_filterP.mpr ⟨hj.1,bj,?_⟩,hpj⟩
      rw [← ha j hj.1 bj, ← eq, hf]
    · rintro ⟨i,hi,hp⟩
      have h := mem_filterP.mp hi
      exact ⟨component E i,⟨(component_face ht h.1).mp h.2.1,aux i hi⟩,
        cell_in_component ht h.1 hp⟩
  have hdis : (↑l.toFinset : Set Node).PairwiseDisjoint (nodeSet M) := by
    intro i hi j hj h
    exact allNodes_ne (nodes_all (mem_filterP.mp (List.mem_toFinset.mp hi)).1)
      (nodes_all (mem_filterP.mp (List.mem_toFinset.mp hj)).1) h
  have hm (i : Node) (hi : i ∈ l.toFinset) : MeasurableSet (nodeSet M i) := by
    cases i with
    | none => exact (no none (List.mem_toFinset.mp hi) rfl).elim
    | some c => exact measurable_cell c
  have hweight (i : Node) (hi : i ∈ l.toFinset) :
      0 ≤ nodeWeight i ∧ volume (nodeSet M i) = ENNReal.ofReal (nodeWeight i : ℝ) := by
    cases i with
    | none => exact (no none (List.mem_toFinset.mp hi) rfl).elim
    | some c =>
      have hc := cells_ok (some_mem_allNodes.mp (nodes_all (mem_filterP.mp (List.mem_toFinset.mp hi)).1))
      exact ⟨weight_nonneg hc, volume_cell (cuts_roots M E) hc⟩
  unfold coloredArea areaQ
  rw [he, measure_biUnion_finset hdis hm, ← List.sum_toFinset nodeWeight hn]
  push_cast
  rw [ENNReal.ofReal_sum_of_nonneg fun i hi => by exact_mod_cast (hweight i hi).1]
  exact Finset.sum_congr rfl fun i hi => (hweight i hi).2

private theorem areaQ_nonneg (M E A b) : 0 ≤ areaQ M E A b := by
  unfold areaQ
  apply List.sum_nonneg
  intro w hw
  obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hw
  cases i with
  | none => exact le_rfl
  | some c => exact weight_nonneg (cells_ok (some_mem_allNodes.mp (nodes_all (mem_filterP.mp hi).1)))

private theorem rational_areas {M E A f} (ht : traceEdges E ⊆ box M)
    (ha : ∀ i ∈ nodes M E, bounded M E i → (f (component E i) = true ↔ i ∈ A)) :
    coloredArea (traceEdges E) f false ≠ coloredArea (traceEdges E) f true ↔
      areaQ M E A false ≠ areaQ M E A true := by
  rw [coloredArea_eq ht ha, coloredArea_eq ht ha]
  apply not_congr
  constructor
  · intro h
    have h' := congrArg ENNReal.toReal h
    rw [ENNReal.toReal_ofReal (by exact_mod_cast areaQ_nonneg M E A false),
        ENNReal.toReal_ofReal (by exact_mod_cast areaQ_nonneg M E A true)] at h'
    exact Rat.cast_injective h'
  · intro h
    rw [h]

private def colorTest (M : ℚ) (E : List Edge) : Prop :=
  (∃ A ∈ (nodes M E).sublists', paletteOK M E A) ∧
  ∀ A ∈ (nodes M E).sublists', paletteOK M E A → areaQ M E A false ≠ areaQ M E A true

private theorem colorTest_iff {M E} (ht : traceEdges E ⊆ box M) :
    colorTest M E ↔ (∃ f, coloring (traceEdges E) f) ∧
      ∀ f, coloring (traceEdges E) f →
        coloredArea (traceEdges E) f false ≠ coloredArea (traceEdges E) f true := by
  have H (f : Set Point → Bool) : paint E M f ∈ (nodes M E).sublists' :=
    List.mem_sublists'.mpr (filterP_sublist ..)
  constructor
  · rintro ⟨⟨A,hA,hp⟩,hu⟩
    refine ⟨⟨paintColor M E A, paintColor_ok ht hp⟩,fun f hf => ?_⟩
    apply (rational_areas (A := paint E M f) ht (fun i hi _ => by simp [paint, hi])).mpr
    exact hu _ (H f) (paint_ok ht hf)
  · rintro ⟨⟨f,hf⟩,hu⟩
    refine ⟨⟨paint E M f,H f,paint_ok ht hf⟩, fun A hA hp => ?_⟩
    exact (rational_areas ht (fun _ => paintColor_correct ht hp)).mp
      (hu _ (paintColor_ok ht hp))

end Areas

section Grid

private abbrev Site := ℕ × ℕ

private def rationalSite (x : Site) : QPoint := (x.1,x.2)

private def gridSite (m : ℕ) : Grid m ↪ Site :=
  ⟨fun x => (x.1.val,x.2.val), fun _ _ h => Prod.ext
    (Fin.ext (congrArg Prod.fst h)) (Fin.ext (congrArg Prod.snd h))⟩

private def siteGrid (m : ℕ) (x : Site) : Grid m := (Fin.ofNat _ x.1, Fin.ofNat _ x.2)

private def gridList (m : ℕ) : List Site := (List.range (m+1)).product (List.range (m+1))

private theorem mem_gridList (m : ℕ) (x : Site) : x ∈ gridList m ↔ x.1 ≤ m ∧ x.2 ≤ m := by
  rcases x with ⟨x,y⟩
  change (x,y) ∈ List.range (m+1) ×ˢ List.range (m+1) ↔ _
  simp [List.mem_product, List.mem_range]

private theorem gridSite_mem (m : ℕ) (x : Grid m) : gridSite m x ∈ gridList m :=
  (mem_gridList ..).mpr ⟨Nat.le_of_lt_succ x.1.isLt,Nat.le_of_lt_succ x.2.isLt⟩

private theorem grid_site_grid {m x} (hx : x ∈ gridList m) : gridSite m (siteGrid m x) = x := by
  obtain ⟨h₁,h₂⟩ := (mem_gridList m x).mp hx
  exact Prod.ext (Nat.mod_eq_of_lt (Nat.lt_succ_of_le h₁)) (Nat.mod_eq_of_lt (Nat.lt_succ_of_le h₂))

private def nextEdge (l : List Site) (i : ℕ) : Edge :=
  (rationalSite (l.getD i (0,0)), rationalSite (l.getD ((i+1) % l.length) (0,0)))

private def polygonEdges (l : List Site) : List Edge := (List.range l.length).map (nextEdge l)

private theorem nextEdge_ofFn {m k : ℕ} (hk : 4 ≤ k) (v : Fin k → Grid m) (i : Fin k) :
    nextEdge (List.ofFn (gridSite m ∘ v)) i.val =
      (rationalSite (gridSite m (v i)), rationalSite (gridSite m (v (finRotate k i)))) := by
  have hn : 0 < k := by omega
  have ht : (i.val+1) % k < k := Nat.mod_lt _ hn
  have H : (finRotate k i).val = (i.val+1) % k := by
    have : NeZero k := ⟨by omega⟩
    rw [finRotate_apply, Fin.val_add]
    obtain ⟨k,rfl⟩ : ∃ t, k = t+2 := ⟨k-2, by omega⟩
    rw [Fin.val_one]
  unfold nextEdge
  simp only [List.length_ofFn]
  rw [List.getD_eq_getElem _ _ (by rw [List.length_ofFn]; exact i.isLt),
    List.getD_eq_getElem _ _ (by simpa using ht), List.getElem_ofFn, List.getElem_ofFn]
  have e : (⟨(i.val+1)%k,ht⟩ : Fin k) = finRotate k i := Fin.ext H.symm
  rw [e]
  rfl

private theorem lift_gridSite {m} (p : Grid m) : liftPoint (rationalSite (gridSite m p)) = point p := by
  apply Prod.ext <;> change ((↑_ : ℚ) : ℝ) = (_ : ℕ) <;> rfl

private theorem trace_polygon {m k} (hk : 4 ≤ k) (v : Fin k → Grid m) :
    traceEdges (polygonEdges (List.ofFn (gridSite m ∘ v))) = trace v := by
  ext p
  simp only [trace, mem_iUnion, mem_traceEdges, polygonEdges, List.mem_map, List.mem_range,
    List.length_ofFn]
  constructor
  · rintro ⟨e,⟨i,hi,rfl⟩,hp⟩
    let j : Fin k := ⟨i,hi⟩
    refine ⟨j,?_⟩
    have e : nextEdge (List.ofFn (gridSite m ∘ v)) i = _ := nextEdge_ofFn hk v j
    rw [e] at hp
    simpa only [lift_gridSite, toPoint] using hp
  · rintro ⟨i,hi⟩
    exact ⟨_,⟨i.val,i.isLt,rfl⟩,by
      simpa only [nextEdge_ofFn hk v i, lift_gridSite, toPoint] using hi⟩

private def crossedList (l : List Site) : Prop :=
  ∃ e ∈ polygonEdges l, ∃ f ∈ polygonEdges l, crossQ e f

private theorem crossing_polygon {m k} (hk : 4 ≤ k) (v : Fin k → Grid m) :
    crossedList (List.ofFn (gridSite m ∘ v)) ↔ selfCrossing v := by
  unfold crossedList selfCrossing
  simp only [polygonEdges, List.mem_map, List.mem_range, List.length_ofFn]
  constructor
  · rintro ⟨e,⟨i,hi,rfl⟩,f,⟨j,hj,rfl⟩,h⟩
    let i' : Fin k := ⟨i,hi⟩
    let j' : Fin k := ⟨j,hj⟩
    refine ⟨i',j',?_⟩
    have e₁ : nextEdge (List.ofFn (gridSite m ∘ v)) i = _ := nextEdge_ofFn hk v i'
    have e₂ : nextEdge (List.ofFn (gridSite m ∘ v)) j = _ := nextEdge_ofFn hk v j'
    have H := (crossQ_iff _ _).mp h
    rw [e₁,e₂] at H
    simpa only [lift_gridSite, toPoint] using H
  · rintro ⟨i,j,h⟩
    refine ⟨_,⟨i.val,i.isLt,rfl⟩,_,⟨j.val,j.isLt,rfl⟩,(crossQ_iff _ _).mpr ?_⟩
    simpa only [nextEdge_ofFn hk v i, nextEdge_ofFn hk v j, lift_gridSite, toPoint] using h

private theorem trace_in_box {m k} (v : Fin k → Grid m) : trace v ⊆ box (m+1) := by
  have h (i : Fin k) : toPoint v i ∈ box (m+1) := by
    have h₁ := (v i).1.isLt
    have h₂ := (v i).2.isLt
    change ((-1 : ℝ) ≤ ((v i).1.val : ℝ) ∧ ((v i).1.val : ℝ) ≤ ((m : ℚ)+1 : ℚ)) ∧
        ((-1 : ℝ) ≤ ((v i).2.val : ℝ) ∧ ((v i).2.val : ℝ) ≤ ((m : ℚ)+1 : ℚ))
    push_cast
    have lo (x : ℕ) : (-1 : ℝ) ≤ (x : ℝ) :=
      (by norm_num : (-1 : ℝ) ≤ 0).trans (Nat.cast_nonneg x)
    exact ⟨⟨lo _,by exact_mod_cast h₁.le⟩,⟨lo _,by exact_mod_cast h₂.le⟩⟩
  have hbox : Convex ℝ (box (m+1)) := (convex_Icc ..).prod (convex_Icc ..)
  exact iUnion_subset fun i => hbox.segment_subset (h i) (h (finRotate k i))

private def words (s : List Site) : ℕ → List (List Site)
  | 0 => [[]]
  | n+1 => [] :: s.flatMap (fun x => (words s n).map (fun l => x :: l))

private theorem mem_words (s : List Site) (k : ℕ) (l : List Site) :
    l ∈ words s k ↔ l.length ≤ k ∧ l ⊆ s := by
  induction k generalizing l with
  | zero => cases l <;> simp [words]
  | succ k ih =>
    cases l with
    | nil => simp [words]
    | cons x xs =>
      simp only [words, List.mem_cons, List.cons_ne_nil, false_or, List.mem_flatMap,
        List.mem_map, List.cons.injEq, List.length_cons, Nat.succ_le_succ_iff]
      constructor
      · rintro ⟨p,hp,q,hq,rfl,rfl⟩
        obtain ⟨hl,hs⟩ := (ih _).mp hq
        exact ⟨hl,fun z hz => (List.mem_cons.mp hz).elim (fun h => h ▸ hp) (fun h => hs h)⟩
      · rintro ⟨hl,hs⟩
        exact ⟨x,hs (by simp),xs,(ih _).mpr ⟨hl,fun _ h => hs (List.mem_cons_of_mem _ h)⟩,rfl,rfl⟩

private def goodList (m : ℕ) (s : List Site) : Prop :=
  ∀ l ∈ words s s.length, 4 ≤ l.length → l.Nodup → crossedList l → colorTest (m+1) (polygonEdges l)

private theorem goodList_iff {m} (s : List Site) (S : Finset (Grid m)) (hs : s ⊆ gridList m)
    (he : ∀ p : Grid m, gridSite m p ∈ s ↔ p ∈ S) : goodList m s ↔ good S := by
  constructor
  · intro H k v hk hv hvS hc
    let l := List.ofFn (gridSite m ∘ v)
    have hnodup : l.Nodup := List.nodup_ofFn.mpr ((gridSite m).injective.comp hv)
    have hsub : l ⊆ s := by
      intro x hx
      obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hx
      exact (he _).mpr (hvS i)
    have h := H l ((mem_words ..).mpr ⟨hnodup.length_le_of_subset hsub,hsub⟩)
      (by simpa [l] using hk) hnodup ((crossing_polygon hk v).mpr hc)
    have htrace : traceEdges (polygonEdges l) = trace v := trace_polygon hk v
    have ht : traceEdges (polygonEdges l) ⊆ box (m+1) := by rw [htrace]; exact trace_in_box v
    simpa only [htrace] using (colorTest_iff ht).mp h
  · intro H l hl hk hnd hc
    have hsub := (mem_words ..).mp hl |>.2
    let v : Fin l.length → Grid m := fun i => siteGrid m (l.get i)
    have gv (i : Fin l.length) : gridSite m (v i) = l.get i :=
      grid_site_grid (hs (hsub (l.get_mem i)))
    have eq : List.ofFn (gridSite m ∘ v) = l := by
      rw [show (gridSite m ∘ v) = l.get from funext gv, List.ofFn_get]
    have hv : Function.Injective v := by
      intro i j h
      apply List.nodup_iff_injective_get.mp hnd
      rw [← gv i, ← gv j, h]
    have htrace : traceEdges (polygonEdges l) = trace v := by rw [← trace_polygon hk v, eq]
    have ht : traceEdges (polygonEdges l) ⊆ box (m+1) := by rw [htrace]; exact trace_in_box v
    apply (colorTest_iff ht).mpr
    rw [htrace]
    apply H _ v hk hv (fun i => (he _).mp (gv i ▸ hsub (l.get_mem i)))
    exact (crossing_polygon hk v).mp (eq.symm ▸ hc)

private def attainableList (n m : ℕ) : Prop :=
  ∃ s ∈ (gridList m).sublists', s.length = n ∧ goodList m s

private theorem attainableList_iff (n m : ℕ) : attainableList n m ↔ attainable n m := by
  classical
  have hnd : (gridList m).Nodup := List.nodup_range.product List.nodup_range
  constructor
  · rintro ⟨s,hs,hn,hg⟩
    have hsub := List.mem_sublists'.mp hs
    let S := Finset.univ.filter fun p : Grid m => gridSite m p ∈ s
    have he (p : Grid m) : gridSite m p ∈ s ↔ p ∈ S := by simp [S]
    refine ⟨S, ?_, (goodList_iff s S hsub.subset he).mp hg⟩
    have hS : S.map (gridSite m) = s.toFinset := by
      ext x
      simp only [Finset.mem_map, ← he, List.mem_toFinset]
      exact ⟨fun ⟨p,hp,e⟩ => e ▸ hp, fun h => ⟨siteGrid m x,by
        rw [grid_site_grid (hsub.subset h)]; exact h,grid_site_grid (hsub.subset h)⟩⟩
    rw [← Finset.card_map (gridSite m), hS, List.toFinset_card_of_nodup (hsub.nodup hnd), hn]
  · rintro ⟨S,hS,hg⟩
    let s := filterP (fun x => x ∈ S.map (gridSite m)) (gridList m)
    have hsub := filterP_sublist (fun x => x ∈ S.map (gridSite m)) (gridList m)
    have he (p : Grid m) : gridSite m p ∈ s ↔ p ∈ S := by
      simp only [s, mem_filterP, gridSite_mem, true_and, Finset.mem_map, (gridSite m).injective.eq_iff]
      exact ⟨fun ⟨q,hq,e⟩ => e ▸ hq, fun hp => ⟨p,hp,rfl⟩⟩
    refine ⟨s,List.mem_sublists'.mpr hsub,?_,(goodList_iff s S hsub.subset he).mpr hg⟩
    have eq : s.toFinset = S.map (gridSite m) := by
      ext x
      simp only [List.mem_toFinset, s, mem_filterP, and_iff_right_iff_imp]
      intro h
      obtain ⟨p,hp,rfl⟩ := Finset.mem_map.mp h
      exact gridSite_mem m p
    rw [← List.toFinset_card_of_nodup (hsub.nodup hnd), eq, Finset.card_map, hS]

end Grid

section Recursion

open Primrec

private theorem pr_map {α β γ : Type*} [Primcodable α] [Primcodable β] [Primcodable γ]
    {l : α → List β} {f : α × β → γ} (hl : Primrec l) (hf : Primrec f) :
    Primrec (fun a => (l a).map (fun b => f (a,b))) :=
  Primrec.list_map hl (Primrec₂.mk hf)

private theorem pr_flatMap {α β γ : Type*} [Primcodable α] [Primcodable β] [Primcodable γ]
    {l : α → List β} {f : α × β → List γ} (hl : Primrec l) (hf : Primrec f) :
    Primrec (fun a => (l a).flatMap (fun b => f (a,b))) :=
  Primrec.list_flatMap hl (Primrec₂.mk hf)

private theorem pr_foldr {α β γ : Type*} [Primcodable α] [Primcodable β] [Primcodable γ]
    {l : α → List β} {z : α → γ} {f : α × β × γ → γ}
    (hl : Primrec l) (hz : Primrec z) (hf : Primrec f) :
    Primrec (fun a => (l a).foldr (fun b c => f (a,b,c)) (z a)) :=
  Primrec.list_foldr (h := fun a p => f (a,p)) hl hz hf

private theorem pr_all {α β : Type*} [Primcodable α] [Primcodable β]
    {l : α → List β} {p : α × β → Prop} (hl : Primrec l) (hp : PrimrecPred p) :
    PrimrecPred (fun a => ∀ b ∈ l a, p (a,b)) :=
  (show PrimrecRel (fun b a => p (a,b)) from
    hp.comp (pr_pair snd fst)).forall_mem_list.comp hl Primrec.id

private theorem pr_exists {α β : Type*} [Primcodable α] [Primcodable β]
    {l : α → List β} {p : α × β → Prop} (hl : Primrec l) (hp : PrimrecPred p) :
    PrimrecPred (fun a => ∃ b ∈ l a, p (a,b)) :=
  (show PrimrecRel (fun b a => p (a,b)) from
    hp.comp (pr_pair snd fst)).exists_mem_list.comp hl Primrec.id

private theorem pr_mem {α : Type*} [Primcodable α] : PrimrecRel (fun (x : α) (l : List α) => x ∈ l) :=
  (Primrec.eq : PrimrecRel (@Eq α)).exists_mem_list.swap.of_eq fun _ _ => by simp

private theorem pr_imp {α : Type*} [Primcodable α] {p q : α → Prop}
    (hp : PrimrecPred p) (hq : PrimrecPred q) : PrimrecPred (fun a => p a → q a) :=
  (hp.not.or hq).of_eq fun _ => by tauto

private theorem pr_iff {α : Type*} [Primcodable α] {p q : α → Prop}
    (hp : PrimrecPred p) (hq : PrimrecPred q) : PrimrecPred (fun a => p a ↔ q a) :=
  ((pr_imp hp hq).and (pr_imp hq hp)).of_eq fun _ => by tauto

private theorem pr_bool {α : Type*} [Primcodable α] {f : α → Bool} (hf : Primrec f) :
    PrimrecPred (fun a => f a = true) := by
  apply Primrec.primrecPred
  exact hf.of_eq fun a => by cases f a <;> rfl

private theorem pr_true {α : Type*} [Primcodable α] : PrimrecPred (fun _ : α => True) :=
  (pr_bool (const true)).of_eq fun _ => by simp

private theorem pr_false {α : Type*} [Primcodable α] : PrimrecPred (fun _ : α => False) :=
  (pr_bool (const false)).of_eq fun _ => by simp

private theorem pr_ifP {α : Type*} [Primcodable α] {p q r : α → Prop} [DecidablePred p]
    (hp : PrimrecPred p) (hq : PrimrecPred q) (hr : PrimrecPred r) :
    PrimrecPred (fun a => if p a then q a else r a) :=
  ((hp.and hq).or (hp.not.and hr)).of_eq fun _ => by split_ifs <;> tauto

private theorem pr_optionP {α β : Type*} [Primcodable α] [Primcodable β]
    {o : α → Option β} {p : α → Prop} {q : α × β → Prop}
    (ho : Primrec o) (hp : PrimrecPred p) (hq : PrimrecPred q) :
    PrimrecPred (fun a => (o a).elim (p a) (fun b => q (a,b))) := by
  classical
  have H : Primrec₂ (fun a b => decide (q (a,b))) := hq.decide
  exact (pr_bool (option_casesOn ho hp.decide H)).of_eq fun a => by cases o a <;> simp

private theorem pr_filterP {α β : Type*} [Primcodable α] [Primcodable β]
    {l : α → List β} {p : α × β → Prop} (hl : Primrec l) (hp : PrimrecPred p) :
    Primrec (fun a => filterP (fun b => p (a,b)) (l a)) := by
  classical
  have H : PrimrecRel (fun b a => p (a,b)) := hp.comp (pr_pair snd fst)
  exact H.listFilter.comp hl Primrec.id

private theorem pr_product {α β : Type*} [Primcodable α] [Primcodable β] :
    Primrec₂ (@List.product α β) := by
  have H : Primrec (fun p : List α × List β =>
      p.1.flatMap (fun x => p.2.map (fun y => (x,y)))) :=
    pr_flatMap fst (pr_map (snd.comp fst) (pr_pair (snd.comp fst) snd))
  exact H.of_eq fun ⟨l,r⟩ => by
    change l.flatMap (fun x => r.map (fun y => (x,y))) = l ×ˢ r
    induction l with
    | nil => rfl
    | cons x l ih => simp only [List.flatMap_cons, List.product_cons, ih]

private theorem pr_sublists {α : Type*} [Primcodable α] : Primrec (@List.sublists' α) := by
  let step (p : α × List (List α)) := p.2 ++ p.2.map (List.cons p.1)
  have hs : Primrec step :=
    list_append.comp snd (pr_map snd (list_cons.comp (fst.comp fst) snd))
  refine (pr_foldr Primrec.id (const [[]]) (hs.comp snd)).of_eq ?_
  intro l
  change l.foldr (fun a s => step (a,s)) [[]] = l.sublists'
  induction l with
  | nil => rfl
  | cons a l ih => simp only [List.foldr_cons, List.sublists'_cons, ih, step]

private theorem pr_dedupOn {α β γ : Type*} [Primcodable α] [Primcodable β] [Primcodable γ]
    {l : α → List β} {k : α × β → γ} (hl : Primrec l) (hk : Primrec k) :
    Primrec (fun a => dedupOn (fun b => k (a,b)) (l a)) := by
  classical
  have h : Primrec (fun p : α × β × List β => p.2.2.map (fun b => k (p.1,b))) :=
    pr_map (snd.comp snd) (hk.comp (pr_pair (fst.comp fst) snd))
  have f : Primrec (fun p : α × β × List β =>
      if k (p.1,p.2.1) ∈ p.2.2.map (fun b => k (p.1,b)) then p.2.2 else p.2.1 :: p.2.2) :=
    Primrec.ite (pr_mem.comp (hk.comp (pr_pair fst (fst.comp snd))) h) (snd.comp snd)
      (list_cons.comp (fst.comp snd) (snd.comp snd))
  exact pr_foldr hl (const []) f

private theorem pr_nodup {α : Type*} [Primcodable α] : PrimrecPred (@List.Nodup α) := by
  classical
  let step (p : α × List α × Bool) :=
    (decide (p.1 ∉ p.2.1)) && p.2.2
  have hs : Primrec step :=
    Primrec.and.comp (pr_mem.comp fst (fst.comp snd)).not.decide (snd.comp snd)
  have ht : Primrec₂ (fun (_ : List α) p => step p) := hs.comp snd
  refine (pr_bool (list_rec Primrec.id (const true) ht)).of_eq ?_
  intro l
  change List.recOn l true (fun a l z => step (a,l,z)) = true ↔ _
  induction l with
  | nil => simp
  | cons a l ih =>
    change (decide (a ∉ l) && (List.recOn l true (fun a l z => step (a,l,z)))) = true ↔ _
    rw [Bool.and_eq_true, decide_eq_true_eq, ih, List.nodup_cons]

private theorem pr_getD {α : Type*} [Primcodable α] (d : α) :
    Primrec₂ (fun (l : List α) i => l.getD i d) :=
  (option_getD.comp list_getElem? (const d)).of_eq
    fun p : List α × ℕ => (List.getD_eq_getElem?_getD (l := p.1) (i := p.2) (a := d)).symm

private theorem pr_lineQ : Primrec₂ lineQ :=
  rat_add_prim.comp (rat_mul_prim.comp (fst.comp fst) snd) (snd.comp fst)

private theorem pr_mid : Primrec₂ (mid (K := ℚ)) :=
  rat_div_prim.comp (rat_add_prim.comp fst snd) (const 2)

private theorem pr_root : Primrec₂ root :=
  rat_div_prim.comp (rat_sub_prim.comp (snd.comp snd) (snd.comp fst))
    (rat_sub_prim.comp (fst.comp fst) (fst.comp snd))

private theorem pr_base : Primrec base := pr_mid.comp fst (fst.comp snd)
private theorem pr_lo : Primrec lo := fst.comp (snd.comp snd)
private theorem pr_hi : Primrec hi := snd.comp (snd.comp snd)

private theorem pr_sample : Primrec sample :=
  pr_pair pr_base (pr_mid.comp (pr_lineQ.comp pr_lo pr_base) (pr_lineQ.comp pr_hi pr_base))

private theorem pr_band : PrimrecPred (fun p : List ℚ × ℚ × ℚ => bandOK p.1 p.2.1 p.2.2) := by
  have a : Primrec (fun p : List ℚ × ℚ × ℚ => p.2.1) := fst.comp snd
  have b : Primrec (fun p : List ℚ × ℚ × ℚ => p.2.2) := snd.comp snd
  exact (pr_mem.comp a fst).and ((pr_mem.comp b fst).and ((rat_le_prim.comp a b).and
    (pr_all fst (((rat_lt_prim.comp (a.comp fst) snd).and
      (rat_lt_prim.comp snd (b.comp fst))).not))))

private theorem pr_cellOK :
    PrimrecPred (fun p : (List ℚ × List Line × ℚ) × Cell => cellOK p.1.1 p.1.2.1 p.1.2.2 p.2) := by
  have D : Primrec (fun p : (List ℚ × List Line × ℚ) × Cell => p.1.1) := fst.comp fst
  have L : Primrec (fun p : (List ℚ × List Line × ℚ) × Cell => p.1.2.1) := fst.comp (snd.comp fst)
  have M : Primrec (fun p : (List ℚ × List Line × ℚ) × Cell => p.1.2.2) := snd.comp (snd.comp fst)
  have x : Primrec (fun p : (List ℚ × List Line × ℚ) × Cell => p.2.1) := fst.comp snd
  have y : Primrec (fun p : (List ℚ × List Line × ℚ) × Cell => p.2.2.1) := fst.comp (snd.comp snd)
  have b := pr_base.comp (snd : Primrec (Prod.snd : (List ℚ × List Line × ℚ) × Cell → Cell))
  have p := pr_lo.comp (snd : Primrec (Prod.snd : (List ℚ × List Line × ℚ) × Cell → Cell))
  have q := pr_hi.comp (snd : Primrec (Prod.snd : (List ℚ × List Line × ℚ) × Cell → Cell))
  have u := pr_lineQ.comp p b
  have v := pr_lineQ.comp q b
  exact (pr_band.comp (pr_pair D (pr_pair x y))).and <|
    (pr_mem.comp p L).and <| (pr_mem.comp q L).and <|
    (pr_band.comp (pr_pair (pr_map L (pr_lineQ.comp snd (b.comp fst))) (pr_pair u v))).and <|
    (rat_le_prim.comp (const (-1)) x).and <| (rat_le_prim.comp y M).and <|
    (rat_le_prim.comp (const (-1)) u).and <| rat_le_prim.comp v M

private theorem pr_weight : Primrec weight :=
  rat_mul_prim.comp (rat_sub_prim.comp (fst.comp snd) fst)
    (rat_sub_prim.comp (pr_lineQ.comp pr_hi pr_base) (pr_lineQ.comp pr_lo pr_base))

private theorem pr_slope : Primrec slope :=
  rat_div_prim.comp (rat_sub_prim.comp (snd.comp snd) (snd.comp fst))
    (rat_sub_prim.comp (fst.comp snd) (fst.comp fst))

private theorem pr_edgeLine : Primrec edgeLine := pr_pair pr_slope
  (rat_sub_prim.comp (snd.comp fst) (rat_mul_prim.comp pr_slope (fst.comp fst)))

private theorem pr_lines : Primrec₂ lines :=
  list_cons.comp (const (0,-1)) (list_cons.comp (pr_pair (const 0) fst)
    (pr_flatMap snd (list_cons.comp (pr_edgeLine.comp snd)
      (list_cons.comp (pr_pair (const 0) (snd.comp (fst.comp snd)))
        (list_cons.comp (pr_pair (const 0) (snd.comp (snd.comp snd))) (const []))))))

private theorem pr_cuts : Primrec₂ cuts := by
  have h : Primrec (fun p : ℚ × List Edge => lines p.1 p.2) := pr_lines.comp fst snd
  have e : Primrec (fun p : ℚ × List Edge => p.2.flatMap (fun a => [a.1.1,a.2.1])) :=
    pr_flatMap snd (list_cons.comp (fst.comp (fst.comp snd))
      (list_cons.comp (fst.comp (snd.comp snd)) (const [])))
  have r := pr_map (pr_product.comp h h) (pr_root.comp (fst.comp snd) (snd.comp snd))
  have h' := list_append.comp (list_cons.comp (const (-1)) (list_cons.comp fst e)) r
  exact h'

private theorem pr_between {α : Type*} [Primcodable α] {a b x : α → ℚ}
    (ha : Primrec a) (hb : Primrec b) (hx : Primrec x) :
    PrimrecPred (fun s => between (a s) (b s) (x s)) :=
  ((rat_le_prim.comp ha hx).and (rat_le_prim.comp hx hb)).or
    ((rat_le_prim.comp hb hx).and (rat_le_prim.comp hx ha))

private theorem pr_onEdge : PrimrecRel onEdge := by
  have ax : Primrec (fun p : Edge × QPoint => p.1.1.1) := fst.comp (fst.comp fst)
  have ay : Primrec (fun p : Edge × QPoint => p.1.1.2) := snd.comp (fst.comp fst)
  have bx : Primrec (fun p : Edge × QPoint => p.1.2.1) := fst.comp (snd.comp fst)
  have by' : Primrec (fun p : Edge × QPoint => p.1.2.2) := snd.comp (snd.comp fst)
  have x : Primrec (fun p : Edge × QPoint => p.2.1) := fst.comp snd
  have y : Primrec (fun p : Edge × QPoint => p.2.2) := snd.comp snd
  exact pr_ifP (Primrec.eq.comp ax bx)
    ((Primrec.eq.comp x ax).and (pr_between ay by' y))
    ((Primrec.eq.comp y (pr_lineQ.comp (pr_edgeLine.comp fst) x)).and (pr_between ax bx x))

private theorem pr_crossQ : PrimrecRel crossQ := by
  have a : Primrec (fun p : Edge × Edge => p.1.1) := fst.comp fst
  have b : Primrec (fun p : Edge × Edge => p.1.2) := snd.comp fst
  have c : Primrec (fun p : Edge × Edge => p.2.1) := fst.comp snd
  have d : Primrec (fun p : Edge × Edge => p.2.2) := snd.comp snd
  have dx {f g : Edge × Edge → QPoint} (hf : Primrec f) (hg : Primrec g) :
      Primrec (fun p => (f p).1 - (g p).1) := rat_sub_prim.comp (fst.comp hf) (fst.comp hg)
  have dy {f g : Edge × Edge → QPoint} (hf : Primrec f) (hg : Primrec g) :
      Primrec (fun p => (f p).2 - (g p).2) := rat_sub_prim.comp (snd.comp hf) (snd.comp hg)
  have C {f g h i : Edge × Edge → ℚ} (hf : Primrec f) (hg : Primrec g)
      (hh : Primrec h) (hi : Primrec i) : Primrec (fun p => f p * g p - h p * i p) :=
    rat_sub_prim.comp (rat_mul_prim.comp hf hg) (rat_mul_prim.comp hh hi)
  have t := C (dx b a) (dy d c) (dy b a) (dx d c)
  have u := rat_div_prim.comp (C (dx c a) (dy d c) (dy c a) (dx d c)) t
  have v := rat_div_prim.comp (C (dx c a) (dy b a) (dy c a) (dx b a)) t
  exact (Primrec.eq.comp t (const 0)).not.and <|
    ((rat_lt_prim.comp (const 0) u).and (rat_lt_prim.comp u (const 1))).and <|
    (rat_lt_prim.comp (const 0) v).and (rat_lt_prim.comp v (const 1))

private theorem pr_markQ : Primrec₂ markQ :=
  pr_pair rat_le_prim.decide rat_le_prim.swap.decide

private theorem pr_marks :
    Primrec (fun p : (List ℚ × List Line) × QPoint => marksQ p.1.1 p.1.2 p.2) :=
  list_append.comp
    (pr_map (fst.comp fst) (pr_markQ.comp (fst.comp (snd.comp fst)) snd))
    (pr_map (snd.comp fst) (pr_markQ.comp (snd.comp (snd.comp fst))
      (pr_lineQ.comp snd (fst.comp (snd.comp fst)))))

private abbrev Arrangement := ℚ × List Edge

private theorem pr_cells : Primrec₂ cells := by
  have d : Primrec (fun p : Arrangement => cuts p.1 p.2) := pr_cuts.comp fst snd
  have l : Primrec (fun p : Arrangement => lines p.1 p.2) := pr_lines.comp fst snd
  have base : Primrec (fun p : Arrangement =>
      (cuts p.1 p.2).product ((cuts p.1 p.2).product ((lines p.1 p.2).product (lines p.1 p.2)))) :=
    pr_product.comp d (pr_product.comp d (pr_product.comp l l))
  have ok : PrimrecPred (fun p : Arrangement × Cell =>
      cellOK (cuts p.1.1 p.1.2) (lines p.1.1 p.1.2) p.1.1 p.2) :=
    pr_cellOK.comp (pr_pair (pr_pair (d.comp fst) (pr_pair (l.comp fst) (fst.comp fst))) snd)
  have key : Primrec (fun p : Arrangement × Cell =>
      marksQ (cuts p.1.1 p.1.2) (lines p.1.1 p.1.2) (sample p.2)) :=
    pr_marks.comp (pr_pair (pr_pair (d.comp fst) (l.comp fst)) (pr_sample.comp snd))
  exact pr_dedupOn (pr_filterP base ok) key

private theorem pr_allNodes : Primrec₂ allNodes :=
  list_cons.comp (const none) (pr_map (pr_cells.comp fst snd) (option_some.comp snd))

private theorem pr_nodes : Primrec₂ nodes := by
  have h : PrimrecPred (fun p : Arrangement × Cell => ¬ ∃ e ∈ p.1.2, onEdge e (sample p.2)) :=
    (pr_exists (snd.comp fst) (pr_onEdge.comp snd (pr_sample.comp (snd.comp fst)))).not
  have h' : PrimrecPred (fun p : Arrangement × Node => p.2.elim True
      (fun c => ¬ ∃ e ∈ p.1.2, onEdge e (sample c))) :=
    pr_optionP snd pr_true (h.comp (pr_pair (fst.comp fst) snd))
  have h'' : PrimrecPred (fun p : Arrangement × Node => match p.2 with
    | none => True
    | some c => ¬ ∃ e ∈ p.1.2, onEdge e (sample c)) := h'.of_eq fun ⟨_,i⟩ => by cases i <;> rfl
  exact pr_filterP (pr_allNodes.comp fst snd) h''

private theorem pr_nodeList : Primrec (fun p : Arrangement => nodes p.1 p.2) := pr_nodes.comp fst snd

private theorem pr_inInterior : PrimrecRel (@inInterior ℚ _ _ _) :=
  (rat_lt_prim.comp (const (-1)) (fst.comp snd)).and <|
    (rat_lt_prim.comp (fst.comp snd) fst).and <|
    (rat_lt_prim.comp (const (-1)) (snd.comp snd)).and <|
    rat_lt_prim.comp (snd.comp snd) fst

set_option maxHeartbeats 1500000 in
private theorem pr_closedMem : PrimrecPred (fun p : ℚ × Node × Node => closedMem p.1 p.2.1 p.2.2) := by
  have h₁ : PrimrecPred (fun p : ℚ × Node => p.2.elim True
      (fun c => ¬ inInterior p.1 (sample c))) :=
    pr_optionP snd pr_true ((pr_inInterior.comp (fst.comp fst) (pr_sample.comp snd)).not)
  have hc : PrimrecPred (fun p : Cell × Cell =>
      p.1.1 ≤ (sample p.2).1 ∧ (sample p.2).1 ≤ p.1.2.1 ∧
        lineQ (lo p.1) (sample p.2).1 ≤ (sample p.2).2 ∧
        (sample p.2).2 ≤ lineQ (hi p.1) (sample p.2).1) := by
    have x : Primrec (fun p : Cell × Cell => (sample p.2).1) := fst.comp (pr_sample.comp snd)
    have y : Primrec (fun p : Cell × Cell => (sample p.2).2) := snd.comp (pr_sample.comp snd)
    exact (rat_le_prim.comp (fst.comp fst) x).and <|
      (rat_le_prim.comp x (fst.comp (snd.comp fst))).and <|
      (rat_le_prim.comp (pr_lineQ.comp (pr_lo.comp fst) x) y).and <|
      rat_le_prim.comp y (pr_lineQ.comp (pr_hi.comp fst) x)
  have h₂ : PrimrecPred (fun p : Cell × Node => p.2.elim False
      (fun c => p.1.1 ≤ (sample c).1 ∧ (sample c).1 ≤ p.1.2.1 ∧
        lineQ (lo p.1) (sample c).1 ≤ (sample c).2 ∧
        (sample c).2 ≤ lineQ (hi p.1) (sample c).1)) :=
    pr_optionP snd pr_false (hc.comp (pr_pair (fst.comp fst) snd))
  apply (pr_optionP (fst.comp snd) (h₁.comp (pr_pair fst (snd.comp snd)))
    (h₂.comp (pr_pair snd (snd.comp (snd.comp fst))))).of_eq
  rintro ⟨m,i,j⟩
  cases i <;> cases j <;> rfl

private theorem pr_near : PrimrecPred (fun p : ℚ × Node × Node => near p.1 p.2.1 p.2.2) :=
  pr_closedMem.or (pr_closedMem.comp (pr_pair fst (pr_pair (snd.comp snd) (fst.comp snd))))

private theorem pr_stable :
    PrimrecPred (fun p : Arrangement × List Node =>
      ∀ a ∈ p.2, ∀ b ∈ nodes p.1.1 p.1.2, near p.1.1 a b → b ∈ p.2) := by
  let V := Arrangement × List Node
  have a : Primrec (Prod.snd : V → List Node) := snd
  have b : Primrec (fun p : V × Node => nodes p.1.1.1 p.1.1.2) :=
    pr_nodeList.comp (fst.comp fst)
  have h : PrimrecPred (fun p : (V × Node) × Node =>
      near p.1.1.1.1 p.1.2 p.2 → p.2 ∈ p.1.1.2) :=
    pr_imp (pr_near.comp (pr_pair (fst.comp (fst.comp (fst.comp fst)))
        (pr_pair (snd.comp fst) snd)))
      (pr_mem.comp snd (snd.comp (fst.comp fst)))
  exact pr_all a (pr_all b h)

private theorem pr_linked : PrimrecPred (fun p : Arrangement × Node × Node =>
    linked p.1.1 p.1.2 p.2.1 p.2.2) := by
  let V := Arrangement × Node × Node
  have ns : Primrec (fun p : V => nodes p.1.1 p.1.2) := pr_nodeList.comp fst
  have h : PrimrecPred (fun p : V × List Node =>
      (∀ a ∈ p.2, ∀ b ∈ nodes p.1.1.1 p.1.1.2, near p.1.1.1 a b → b ∈ p.2) →
      p.1.2.1 ∈ p.2 → p.1.2.2 ∈ p.2) :=
    pr_imp (pr_stable.comp (pr_pair (fst.comp fst) snd))
      (pr_imp (pr_mem.comp (fst.comp (snd.comp fst)) snd)
        (pr_mem.comp (snd.comp (snd.comp fst)) snd))
  exact pr_all (pr_sublists.comp ns) h

private theorem pr_bounded : PrimrecPred (fun p : Arrangement × Node => bounded p.1.1 p.1.2 p.2) :=
  (pr_linked.comp (pr_pair fst (pr_pair snd (const none)))).not

private theorem pr_touching : PrimrecPred (fun p : Arrangement × Node × Node =>
    touching p.1.1 p.1.2 p.2.1 p.2.2) := by
  let V := Arrangement × Node × Node
  have a : Primrec (fun p : (V × Node) × Node => p.1.2) := snd.comp fst
  have b : Primrec (fun p : (V × Node) × Node => p.2) := snd
  have v : Primrec (fun p : (V × Node) × Node => p.1.1.1) := fst.comp (fst.comp fst)
  have i : Primrec (fun p : (V × Node) × Node => p.1.1.2.1) := fst.comp (snd.comp (fst.comp fst))
  have j : Primrec (fun p : (V × Node) × Node => p.1.1.2.2) := snd.comp (snd.comp (fst.comp fst))
  have ns : Primrec (fun p : V => nodes p.1.1 p.1.2) := pr_nodeList.comp fst
  have ns' : Primrec (fun p : (V × Node) × Node => allNodes p.1.1.1.1 p.1.1.1.2) :=
    pr_allNodes.comp (fst.comp v) (snd.comp v)
  have hc : PrimrecPred (fun p : ((V × Node) × Node) × Node =>
      closedMem p.1.1.1.1.1 p.1.1.2 p.2 ∧ closedMem p.1.1.1.1.1 p.1.2 p.2) :=
    (pr_closedMem.comp (pr_pair (fst.comp (v.comp fst)) (pr_pair (a.comp fst) snd))).and
      (pr_closedMem.comp (pr_pair (fst.comp (v.comp fst)) (pr_pair (b.comp fst) snd)))
  have h := (pr_linked.comp (pr_pair v (pr_pair i a))).and
    ((pr_linked.comp (pr_pair v (pr_pair j b))).and (pr_exists ns' hc))
  exact pr_exists ns (pr_exists (ns.comp fst) h)

set_option maxHeartbeats 1500000 in
private theorem pr_paletteOK : PrimrecPred (fun p : Arrangement × List Node =>
    paletteOK p.1.1 p.1.2 p.2) := by
  let V := Arrangement × List Node
  have a : Primrec (fun p : (V × Node) × Node => p.1.2) := snd.comp fst
  have b : Primrec (fun p : (V × Node) × Node => p.2) := snd
  have v : Primrec (fun p : (V × Node) × Node => p.1.1.1) := fst.comp (fst.comp fst)
  have A : Primrec (fun p : (V × Node) × Node => p.1.1.2) := snd.comp (fst.comp fst)
  have aa := pr_mem.comp a A
  have bb := pr_mem.comp b A
  have lab := pr_pair v (pr_pair a b)
  have hl := pr_linked.comp lab
  have ns : Primrec (fun p : V => nodes p.1.1 p.1.2) := pr_nodeList.comp fst
  have h := pr_imp (pr_bounded.comp (pr_pair v a)) (pr_imp (pr_bounded.comp (pr_pair v b))
    ((pr_imp hl (pr_iff aa bb)).and (pr_imp hl.not (pr_imp (pr_touching.comp lab) (pr_iff aa bb.not)))))
  exact pr_all ns (pr_all (ns.comp fst) h)

private theorem pr_nodeWeight : Primrec nodeWeight :=
  (option_casesOn Primrec.id (const 0) (show Primrec₂ (fun (_ : Node) c => weight c) from pr_weight.comp snd)).of_eq fun i => by cases i <;> rfl

private theorem pr_areaQ : Primrec (fun p : Arrangement × List Node × Bool => areaQ p.1.1 p.1.2 p.2.1 p.2.2) := by
  have ns : Primrec (fun p : Arrangement × List Node × Bool => nodes p.1.1 p.1.2) :=
    pr_nodeList.comp fst
  have h : Primrec (fun p : Arrangement × List Node × Bool => colorNodes p.1.1 p.1.2 p.2.1 p.2.2) :=
    pr_filterP ns
      ((pr_bounded.comp (pr_pair (fst.comp fst) snd)).and <|
        pr_iff (pr_mem.comp snd (fst.comp (snd.comp fst)))
          (Primrec.eq.comp (snd.comp (snd.comp fst)) (const true)))
  have hsum : Primrec (List.sum : List ℚ → ℚ) := by
    have ha : Primrec (fun p : List ℚ × ℚ × ℚ => p.2.1 + p.2.2) :=
      rat_add_prim.comp (fst.comp snd) (snd.comp snd)
    refine (pr_foldr Primrec.id (const 0) ha).of_eq ?_
    intro l
    exact List.sum_eq_foldr.symm
  exact hsum.comp (pr_map h (pr_nodeWeight.comp snd))

private theorem pr_colorTest : PrimrecRel colorTest := by
  have h : Primrec (fun p : Arrangement => (nodes p.1 p.2).sublists') :=
    pr_sublists.comp (pr_nodes.comp fst snd)
  exact (pr_exists h pr_paletteOK).and (pr_all h (pr_imp pr_paletteOK
    (Primrec.eq.comp (pr_areaQ.comp (pr_pair fst (pr_pair snd (const false))))
        (pr_areaQ.comp (pr_pair fst (pr_pair snd (const true))))).not))

private theorem pr_rationalSite : Primrec rationalSite :=
  pr_pair (rat_nat_prim.comp fst) (rat_nat_prim.comp snd)

private theorem pr_nextEdge : Primrec₂ nextEdge := by
  have h : Primrec (fun p : List Site × ℕ => p.1.length) := list_length.comp fst
  exact pr_pair (pr_rationalSite.comp ((pr_getD (0,0)).comp fst snd))
    (pr_rationalSite.comp ((pr_getD (0,0)).comp fst (nat_mod.comp (nat_add.comp snd (const 1)) h)))

private theorem pr_polygonEdges : Primrec polygonEdges :=
  pr_map (list_range.comp list_length) pr_nextEdge

private theorem pr_crossedList : PrimrecPred crossedList :=
  pr_exists pr_polygonEdges (pr_exists (pr_polygonEdges.comp fst) (pr_crossQ.comp (snd.comp fst) snd))

private theorem pr_gridList : Primrec gridList := by
  have h := list_range.comp (nat_add.comp Primrec.id (const 1))
  exact pr_product.comp h h

private theorem pr_words : Primrec₂ words := by
  let step (s : List Site) (p : ℕ × List (List Site)) := [] :: s.flatMap (fun x => p.2.map (List.cons x))
  have hs : Primrec₂ step :=
    list_cons.comp (const []) (pr_flatMap fst
      (pr_map (snd.comp (snd.comp fst)) (list_cons.comp (snd.comp fst) snd)))
  refine (Primrec.nat_rec (const [[]]) hs).of_eq ?_
  intro s n
  induction n with
  | zero => rfl
  | succ n ih =>
    change step s (n, _) = words s (n+1)
    rw [words, ← ih]

private theorem pr_goodList : PrimrecRel goodList := by
  have hn : Primrec (fun p : ℕ × List Site => p.2.length) := list_length.comp snd
  have h : PrimrecPred (fun p : (ℕ × List Site) × List Site =>
      4 ≤ p.2.length → p.2.Nodup → crossedList p.2 → colorTest (p.1.1+1) (polygonEdges p.2)) :=
    pr_imp (nat_le.comp (const 4) (list_length.comp snd)) <|
      pr_imp (pr_nodup.comp snd) <| pr_imp (pr_crossedList.comp snd) <|
        pr_colorTest.comp (rat_add_prim.comp (rat_nat_prim.comp (fst.comp fst)) (const 1))
          (pr_polygonEdges.comp snd)
  exact pr_all (pr_words.comp snd hn) h

private theorem pr_attainableList : PrimrecRel attainableList :=
  pr_exists (pr_sublists.comp (pr_gridList.comp snd))
    ((Primrec.eq.comp (list_length.comp snd) (fst.comp fst)).and
      (pr_goodList.comp (snd.comp fst) snd))

end Recursion

private theorem attainable_prim : PrimrecRel attainable :=
  pr_attainableList.of_eq attainableList_iff

private theorem least_computable
    {P : ℕ → ℕ → Prop} (hp : PrimrecRel P) (hex : ∀ n, P n n) :
    ∃ f : ℕ → ℕ, Computable f ∧ (∀ n, IsLeast {m | P n m} (f n)) ∧ ∀ n, f n ≤ n := by
  classical
  let f (n : ℕ) := Nat.find (show ∃ m, P n m from ⟨n, hex n⟩)
  have hf (n : ℕ) : P n (f n) := Nat.find_spec _
  have hmin (n m : ℕ) (hm : P n m) : f n ≤ m := Nat.find_min' _ hm
  refine ⟨f, ?_, fun n => ⟨hf n, fun m hm => hmin n m hm⟩, fun n => hmin n n (hex n)⟩
  apply Partrec.of_eq_tot (Partrec.rfind hp.decide.to_comp.partrec₂)
  intro n
  apply Nat.mem_rfind.2
  exact ⟨by simpa using hf n, fun {m} hm => by simpa using
    (show ¬ P n m from fun h => (Nat.not_le_of_lt hm) (hmin n m h))⟩

end OMA.Mo381751Proof

theorem OMA.solution : type_of% @OMA.S_mo_381751.main := by
  obtain ⟨f, hf, hleast, hbound⟩ :=
    OMA.Mo381751Proof.least_computable OMA.Mo381751Proof.attainable_prim
      OMA.Mo381751Proof.row_attainable
  exact ⟨f, hf, hleast, 1, 1, fun n => by simpa using (hbound n).trans (Nat.le_succ n)⟩
