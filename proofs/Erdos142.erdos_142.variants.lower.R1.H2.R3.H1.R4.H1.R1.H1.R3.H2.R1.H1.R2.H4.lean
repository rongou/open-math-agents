import OMAReductions.R_Erdos142_erdos_142_variants_lower_R1_H2_R3_H1_R4_H1_R1_H1_R3_H2_R1_H1_R2
import Mathlib.Data.Finset.Card
import Mathlib.Data.Nat.Bitwise

/-!
Proof of Erdos142.erdos_142.variants.lower.R1.H2.R3.H1.R4.H1.R1.H1.R3.H2.R1.H1.R2.H4.

Proves that any 4-AP-free subset T of {1, ..., 90} with max(|T ∩ [1..45]|, |T ∩ [46..90]|) ≥ 24
has max = 24 and min ≤ 16, via verified branch-and-cut certificates for r_4(1..44) and r_4(45) = 24.
-/

namespace Erdos142R2H4Proof

open Finset

/- Section 1: Core 4-AP-free lemmas & symmetry -/

def no_ap4 (A : Finset ℕ) : Prop :=
  ∀ a d : ℕ, 0 < d → ¬ (a ∈ A ∧ a + d ∈ A ∧ a + 2 * d ∈ A ∧ a + 3 * d ∈ A)

lemma isAPOfLengthFree_to_no_ap4 {A : Finset ℕ} (h : (A : Set ℕ).IsAPOfLengthFree 4) :
    no_ap4 A := by
  intro a d hd ⟨h0, h1, h2, h3⟩
  let S : Finset ℕ := {a, a + d, a + 2 * d, a + 3 * d}
  have hSsub : (S : Set ℕ) ⊆ (A : Set ℕ) := by
    intro x hx
    simp only [Finset.mem_coe, S, Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl | rfl <;> assumption
  have hScard : S.card = 4 := by
    have h12 : a ∉ ({a + d, a + 2 * d, a + 3 * d} : Finset ℕ) := by simp; omega
    have h23 : a + d ∉ ({a + 2 * d, a + 3 * d} : Finset ℕ) := by simp; omega
    have h34 : a + 2 * d ∉ ({a + 3 * d} : Finset ℕ) := by simp; omega
    simp [S, Finset.card_insert_of_notMem h12, Finset.card_insert_of_notMem h23,
      Finset.card_insert_of_notMem h34]
  have hENat : ENat.card (S : Set ℕ) = (4 : ℕ∞) := by
    rw [ENat.card_coe_set_eq]
    simp [Set.encard_coe_eq_coe_finsetCard, hScard]
  have hEq : (S : Set ℕ) = {a + n • d | (n : ℕ) (_ : n < (4 : ℕ∞))} := by
    ext x
    simp only [Finset.mem_coe, S, Finset.mem_insert, Finset.mem_singleton, Set.mem_ofPred_eq,
      smul_eq_mul]
    constructor
    · rintro (rfl | rfl | rfl | rfl)
      · exact ⟨0, by simp, by ring⟩
      · exact ⟨1, by exact_mod_cast (by decide : 1 < 4), by ring⟩
      · exact ⟨2, by exact_mod_cast (by decide : 2 < 4), by ring⟩
      · exact ⟨3, by exact_mod_cast (by decide : 3 < 4), by ring⟩
    · rintro ⟨n, hn, rfl⟩
      have hn' : n < 4 := by exact_mod_cast hn
      rcases (by omega : n = 0 ∨ n = 1 ∨ n = 2 ∨ n = 3) with rfl | rfl | rfl | rfl
      · left; ring
      · right; left; ring
      · right; right; left; ring
      · right; right; right; ring
  have hle : (4 : ℕ∞) ≤ 1 := h (S : Set ℕ) hSsub ⟨a, d, hENat, hEq⟩
  exact absurd hle (by decide)

lemma no_ap4_subset {B A : Finset ℕ} (hBA : B ⊆ A) (hA : no_ap4 A) : no_ap4 B := by
  intro a d hd ⟨h0, h1, h2, h3⟩
  exact hA a d hd ⟨hBA h0, hBA h1, hBA h2, hBA h3⟩

lemma no_ap4_shift_down {A : Finset ℕ} (hA : no_ap4 A) (c : ℕ) :
    no_ap4 ((A.filter (fun x => c < x)).image (fun x => x - c)) := by
  intro a d hd ⟨h0, h1, h2, h3⟩
  rw [mem_image] at h0 h1 h2 h3
  rcases h0 with ⟨x0, hx0, rfl⟩
  rcases h1 with ⟨x1, hx1, hx1eq⟩
  rcases h2 with ⟨x2, hx2, hx2eq⟩
  rcases h3 with ⟨x3, hx3, hx3eq⟩
  have h0f := mem_filter.mp hx0
  have h1f := mem_filter.mp hx1
  have h2f := mem_filter.mp hx2
  have h3f := mem_filter.mp hx3
  exact hA x0 d hd ⟨h0f.1,
    by rw [show x0 + d = x1 by omega]; exact h1f.1,
    by rw [show x0 + 2 * d = x2 by omega]; exact h2f.1,
    by rw [show x0 + 3 * d = x3 by omega]; exact h3f.1⟩

def revN (n : ℕ) (A : Finset ℕ) : Finset ℕ := A.image (fun x => n + 1 - x)

lemma revN_subset {n : ℕ} {A : Finset ℕ} (hA : A ⊆ Icc 1 n) : revN n A ⊆ Icc 1 n := by
  intro y hy
  rw [revN, mem_image] at hy
  rcases hy with ⟨x, hx, rfl⟩
  have hx' := mem_Icc.mp (hA hx)
  exact mem_Icc.mpr ⟨by omega, by omega⟩

lemma revN_card {n : ℕ} {A : Finset ℕ} (hA : A ⊆ Icc 1 n) : (revN n A).card = A.card := by
  apply Finset.card_image_of_injOn
  intro x hx y hy hxy
  have hx' := mem_Icc.mp (hA hx)
  have hy' := mem_Icc.mp (hA hy)
  dsimp only at hxy
  omega

lemma revN_revN {n : ℕ} {A : Finset ℕ} (hA : A ⊆ Icc 1 n) : revN n (revN n A) = A := by
  ext x
  simp only [revN, mem_image]
  constructor
  · rintro ⟨y, ⟨z, hz, rfl⟩, rfl⟩
    have hz' := mem_Icc.mp (hA hz)
    rwa [show n + 1 - (n + 1 - z) = z by omega]
  · intro hx
    have hx' := mem_Icc.mp (hA hx)
    exact ⟨n + 1 - x, ⟨x, hx, rfl⟩, by omega⟩

lemma revN_no_ap4 {n : ℕ} {A : Finset ℕ} (hA : A ⊆ Icc 1 n) (hfree : no_ap4 A) :
    no_ap4 (revN n A) := by
  intro a d hd ⟨h0, h1, h2, h3⟩
  rw [revN, mem_image] at h0 h1 h2 h3
  rcases h0 with ⟨x0, hx0, hx0e⟩
  rcases h1 with ⟨x1, hx1, hx1e⟩
  rcases h2 with ⟨x2, hx2, hx2e⟩
  rcases h3 with ⟨x3, hx3, hx3e⟩
  have h0b := mem_Icc.mp (hA hx0)
  have h1b := mem_Icc.mp (hA hx1)
  have h2b := mem_Icc.mp (hA hx2)
  have h3b := mem_Icc.mp (hA hx3)
  exact hfree x3 d hd ⟨hx3,
    by rw [show x3 + d = x2 by omega]; exact hx2,
    by rw [show x3 + 2 * d = x1 by omega]; exact hx1,
    by rw [show x3 + 3 * d = x0 by omega]; exact hx0⟩

lemma revN_left_card {n : ℕ} {A : Finset ℕ} (hA : A ⊆ Icc 1 n) :
    (A.filter (fun x => x ≤ n / 2)).card +
    ((revN n A).filter (fun x => x ≤ n / 2)).card ≥
    if n % 2 = 0 then A.card else A.card - 1 := by
  have hbij : ((revN n A).filter (fun x => x ≤ n / 2)).card =
      (A.filter (fun x => n + 1 - n / 2 ≤ x)).card := by
    apply Finset.card_bij (fun x _ => n + 1 - x)
    · intro x hx
      rw [mem_filter, revN, mem_image] at hx
      rcases hx with ⟨⟨y, hy, rfl⟩, hle⟩
      have hyb := mem_Icc.mp (hA hy)
      rw [mem_filter]
      exact ⟨by rwa [show n + 1 - (n + 1 - y) = y by omega], by omega⟩
    · intro x hx y hy hxy
      rw [mem_filter] at hx hy
      have hx' := mem_Icc.mp (revN_subset hA hx.1)
      have hy' := mem_Icc.mp (revN_subset hA hy.1)
      omega
    · intro y hy
      rw [mem_filter] at hy
      have hyb := mem_Icc.mp (hA hy.1)
      refine ⟨n + 1 - y, mem_filter.mpr ⟨mem_image.mpr ⟨y, hy.1, rfl⟩, by omega⟩, by omega⟩
  rw [hbij]
  have hpart := Finset.card_filter_add_card_filter_not (s := A) (fun x => x ≤ n / 2)
  have hsub : (A.filter (fun x => ¬ x ≤ n / 2)) ⊆
      (A.filter (fun x => n + 1 - n / 2 ≤ x)) ∪ (if n % 2 = 0 then ∅ else {n / 2 + 1}) := by
    intro x hx
    rw [mem_filter] at hx
    by_cases he : n % 2 = 0
    · simp only [he, ↓reduceIte, union_empty, mem_filter]
      exact ⟨hx.1, by omega⟩
    · simp only [he, ↓reduceIte, mem_union, mem_filter, mem_singleton]
      by_cases hmid : x = n / 2 + 1
      · right; exact hmid
      · left; exact ⟨hx.1, by omega⟩
  have hcard := Finset.card_le_card hsub
  have huni := Finset.card_union_le (A.filter (fun x => n + 1 - n / 2 ≤ x))
    (if n % 2 = 0 then ∅ else {n / 2 + 1})
  by_cases he : n % 2 = 0
  · simp only [he, ↓reduceIte, card_empty, add_zero] at hcard huni ⊢
    omega
  · simp only [he, ↓reduceIte, card_singleton] at hcard huni ⊢
    omega

/- Section 2: Bitmask & Executable Verifier -/

def r4B (k : ℕ) : ℕ :=
  if k < 22 then
    if k < 11 then
      if k < 5 then (if k == 4 then 3 else k)
      else if k < 8 then (if k == 5 then 4 else 5)
      else (if k == 8 then 6 else if k == 9 then 7 else 8)
    else
      if k < 16 then (if k < 13 then 8 else if k < 15 then 9 else 10)
      else if k < 19 then (if k == 16 then 10 else 11)
      else (if k < 21 then 12 else 13)
  else
    if k < 33 then
      if k < 27 then (if k == 22 then 13 else if k < 25 then 14 else 15)
      else if k < 30 then (if k == 27 then 16 else 17)
      else 18
    else
      if k < 39 then (if k == 33 then 19 else if k < 37 then 20 else 21)
      else if k < 43 then (if k == 39 then 21 else 22)
      else if k < 45 then 23 else k

def pop6 (x : ℕ) : ℕ :=
  let a := x - ((x >>> 1) &&& 0x55)
  let b := (a &&& 0x33) + ((a >>> 2) &&& 0x33)
  (b &&& 0x0f) + ((b >>> 4) &&& 0x0f)

def popcnt45 (x : ℕ) : ℕ :=
  pop6 (x &&& 63) + pop6 ((x >>> 6) &&& 63) + pop6 ((x >>> 12) &&& 63) +
  pop6 ((x >>> 18) &&& 63) + pop6 ((x >>> 24) &&& 63) + pop6 ((x >>> 30) &&& 63) +
  pop6 ((x >>> 36) &&& 63) + pop6 (x >>> 42)

def stepMask : ℕ → ℕ
  | 1 => 0x1fffffffffff
  | 2 => 0x155555555555
  | 3 => 0x049249249249
  | 4 => 0x111111111111
  | _ => 0

def fastSliceMask (lo step L : ℕ) : ℕ :=
  (((1 <<< (L * step)) - 1) &&& stepMask step) <<< lo

def clearBit (m k : ℕ) : ℕ := if m.testBit k then m ^^^ (1 <<< k) else m

def killYD (n I U y d : ℕ) : ℕ :=
  let ok :=
    (y + 3 * d < n && I.testBit (y + d) && I.testBit (y + 2 * d) && I.testBit (y + 3 * d)) ||
    (d ≤ y && y + 2 * d < n && I.testBit (y - d) && I.testBit (y + d) && I.testBit (y + 2 * d)) ||
    (2 * d ≤ y && y + d < n && I.testBit (y - 2 * d) && I.testBit (y - d) && I.testBit (y + d)) ||
    (3 * d ≤ y && I.testBit (y - 3 * d) && I.testBit (y - 2 * d) && I.testBit (y - d))
  if ok then clearBit U y else U

structure SymStream where
  cur : ℕ
  left : ℕ
  rest : List (ℕ × ℕ)

def nextSym (s : SymStream) : Option (ℕ × SymStream) :=
  match s.left with
  | 0 =>
    match s.rest with
    | [] => none
    | (len, w) :: ws =>
      match len with
      | 0 => none
      | k + 1 => some (w &&& 63, ⟨w >>> 6, k, ws⟩)
  | k + 1 => some (s.cur &&& 63, ⟨s.cur >>> 6, k, s.rest⟩)

def checkCuts (n maxK I U : ℕ) : ℕ → ℕ → ℕ → SymStream → Option SymStream
  | 0, _, _, _ => none
  | fuel + 1, rem, need, s =>
    if need == 0 then some s else
    match nextSym s with
    | none => none
    | some (cutOp, s1) =>
      if cutOp < 45 then
        match nextSym s1 with
        | none => none
        | some (L, s2) =>
          if 1 ≤ L && L < maxK && cutOp + L ≤ n then
            let S := rem &&& fastSliceMask cutOp 1 L
            let c := popcnt45 S
            let cap := r4B L
            if cap < c then checkCuts n maxK I U fuel (rem ^^^ S) (need - (c - cap)) s2 else none
          else none
      else if cutOp ≤ 47 then
        let step := cutOp - 43
        match nextSym s1 with
        | none => none
        | some (lo, s2) =>
          match nextSym s2 with
          | none => none
          | some (L, s3) =>
            if 1 ≤ L && L < maxK && lo + (L - 1) * step < n then
              let S := rem &&& fastSliceMask lo step L
              let c := popcnt45 S
              let cap := r4B L
              if cap < c then checkCuts n maxK I U fuel (rem ^^^ S) (need - (c - cap)) s3 else none
            else none
      else if 50 ≤ cutOp then
        let d := cutOp - 49
        match nextSym s1 with
        | none => none
        | some (a, s2) =>
          if a + 3 * d < n then
            let P := (1 <<< a) ||| (1 <<< (a + d)) ||| (1 <<< (a + 2 * d)) ||| (1 <<< (a + 3 * d))
            let M := I ||| U
            if (P &&& M) == P then
              let u := P ^^^ (P &&& I)
              if u != 0 && (u &&& rem) == u then
                checkCuts n maxK I U fuel (rem ^^^ u) (need - 1) s2
              else none
            else none
          else none
      else none

def fullMask (k : ℕ) : ℕ := (1 <<< k) - 1
def S1Mask : ℕ := 0x1da82e7116e7
def S0Mask : ℕ := 0x1ced11ce82b7
def noStub (_ _ : ℕ) : Bool := false

def runCert (n maxK target half minLeft : ℕ) (checkS1 : Bool) (stubs : ℕ → ℕ → Bool) :
    ℕ → SymStream → ℕ → ℕ → Option SymStream
  | 0, _, _, _ => none
  | fuel + 1, s, I, U =>
    match nextSym s with
    | none => none
    | some (op, s1) =>
      if op < 44 then
        if op < n && U.testBit op then
          let bit := 1 <<< op
          let Uout := U ^^^ bit
          match runCert n maxK target half minLeft checkS1 stubs fuel s1 (I ||| bit) Uout with
          | none => none
          | some s2 => runCert n maxK target half minLeft checkS1 stubs fuel s2 I Uout
        else none
      else if op == 44 then
        if stubs I U then some s1 else none
      else if op == 45 then
        if popcnt45 (I ||| U) < target then some s1 else none
      else if op == 46 then
        if popcnt45 ((I ||| U) &&& fullMask half) < minLeft then some s1 else none
      else if op == 47 then
        if checkS1 && U == 0 && I == S1Mask then some s1 else none
      else if op == 48 then
        let rem := I ||| U
        let tot := popcnt45 rem
        if tot < target then some s1
        else checkCuts n maxK I U 64 rem (tot + 1 - target) s1
      else if op == 49 then
        let rem := (I ||| U) &&& fullMask half
        let tot := popcnt45 rem
        if tot < minLeft then some s1
        else checkCuts n maxK I U 64 rem (tot + 1 - minLeft) s1
      else
        let d := op - 49
        match nextSym s1 with
        | none => none
        | some (y, s2) =>
          runCert n maxK target half minLeft checkS1 stubs fuel s2 I (killYD n I U y d)

/- Section 3: Soundness of Bitmask Operations -/

def popMask (n m : ℕ) : ℕ := ((Finset.range n).filter (fun i => m.testBit i = true)).card
def cardIn (n : ℕ) (A : Finset ℕ) (m : ℕ) : ℕ :=
  ((Finset.range n).filter (fun i => m.testBit i = true ∧ i + 1 ∈ A)).card

lemma cardIn_le_popMask (n : ℕ) (A : Finset ℕ) (m : ℕ) : cardIn n A m ≤ popMask n m := by
  apply Finset.card_le_card
  intro i hi
  simp only [Finset.mem_filter, Finset.mem_range] at hi ⊢
  exact ⟨hi.1, hi.2.1⟩

lemma pop6_spec : ∀ x < 64, pop6 x = ((Finset.range 6).filter (fun i => x.testBit i = true)).card := by
  decide

lemma testBit_shiftRight' (x k i : ℕ) : (x >>> k).testBit i = x.testBit (k + i) := by
  rw [Nat.testBit_shiftRight, Nat.add_comm]

lemma testBit_and63 (x i : ℕ) (hi : i < 6) : (x &&& 63).testBit i = x.testBit i := by
  rw [Nat.testBit_and]
  have h63 : (63 : ℕ).testBit i = true := by
    revert i hi; decide
  simp [h63]

lemma range_filter_split (m k : ℕ) (P : ℕ → Bool) :
    ((Finset.range (m + k)).filter (fun i => P i = true)).card =
      ((Finset.range m).filter (fun i => P i = true)).card +
      ((Finset.range k).filter (fun j => P (m + j) = true)).card := by
  rw [Finset.range_add, Finset.filter_union, Finset.card_union_of_disjoint]
  · congr 1
    rw [Finset.filter_map, Finset.card_map]
    rfl
  · rw [Finset.disjoint_left]
    intro x hx1 hx2
    simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_map, addLeftEmbedding_apply] at hx1 hx2
    rcases hx2 with ⟨⟨y, _, rfl⟩, _⟩
    omega

lemma pop6_chunk (x k : ℕ) :
    pop6 ((x >>> k) &&& 63) = ((Finset.range 6).filter (fun j => x.testBit (k + j) = true)).card := by
  have hlt : (x >>> k) &&& 63 < 64 := Nat.lt_succ_of_le Nat.and_le_right
  rw [pop6_spec _ hlt]
  congr 1
  ext j
  simp only [Finset.mem_filter, Finset.mem_range]
  exact ⟨fun ⟨hj, htb⟩ => ⟨hj, by rw [testBit_and63 _ _ hj, testBit_shiftRight'] at htb; exact htb⟩,
         fun ⟨hj, htb⟩ => ⟨hj, by rw [testBit_and63 _ _ hj, testBit_shiftRight']; exact htb⟩⟩

lemma pop6_hi_chunk (x : ℕ) (hx : x < 2 ^ 48) :
    pop6 (x >>> 42) = ((Finset.range 6).filter (fun j => x.testBit (42 + j) = true)).card := by
  have hlt : x >>> 42 < 64 := by
    rw [Nat.shiftRight_eq_div_pow]
    exact Nat.div_lt_of_lt_mul (by omega)
  rw [pop6_spec _ hlt]
  congr 1

lemma popcnt45_eq {n x : ℕ} (hn : n ≤ 45) (hx : x < 2 ^ n) : popcnt45 x = popMask n x := by
  have hx48 : x < 2 ^ 48 := lt_of_lt_of_le hx (Nat.pow_le_pow_right (by decide) (by omega))
  have h48 : popcnt45 x = popMask 48 x := by
    unfold popcnt45 popMask
    have h0 : pop6 (x &&& 63) = ((Finset.range 6).filter (fun i => x.testBit i = true)).card := by
      have := pop6_chunk x 0
      simpa using this
    have h1 := pop6_chunk x 6
    have h2 := pop6_chunk x 12
    have h3 := pop6_chunk x 18
    have h4 := pop6_chunk x 24
    have h5 := pop6_chunk x 30
    have h6 := pop6_chunk x 36
    have h7 := pop6_hi_chunk x hx48
    rw [h0, h1, h2, h3, h4, h5, h6, h7]
    have s1 := range_filter_split 6 6 (fun i => x.testBit i)
    have s2 := range_filter_split 12 6 (fun i => x.testBit i)
    have s3 := range_filter_split 18 6 (fun i => x.testBit i)
    have s4 := range_filter_split 24 6 (fun i => x.testBit i)
    have s5 := range_filter_split 30 6 (fun i => x.testBit i)
    have s6 := range_filter_split 36 6 (fun i => x.testBit i)
    have s7 := range_filter_split 42 6 (fun i => x.testBit i)
    norm_num at s1 s2 s3 s4 s5 s6 s7
    omega
  rw [h48]
  unfold popMask
  congr 1
  ext i
  simp only [Finset.mem_filter, Finset.mem_range]
  constructor
  · rintro ⟨_, htb⟩
    refine ⟨?_, htb⟩
    by_contra hge
    have hge' : n ≤ i := by omega
    have hb0 : x.testBit i = false :=
      Nat.testBit_lt_two_pow (lt_of_lt_of_le hx (Nat.pow_le_pow_right (by decide) hge'))
    simp [hb0] at htb
  · rintro ⟨hin, htb⟩
    exact ⟨by omega, htb⟩

lemma split_xor_submask {n rem S : ℕ} (A : Finset ℕ) (hS : (S &&& rem) = S) :
    popMask n rem = popMask n (rem ^^^ S) + popMask n S ∧
    cardIn n A rem = cardIn n A (rem ^^^ S) + cardIn n A S := by
  have hbit : ∀ i, (S.testBit i = true → rem.testBit i = true) := by
    intro i hi
    have heq : (S &&& rem).testBit i = S.testBit i := by rw [hS]
    rw [Nat.testBit_and, hi] at heq
    simpa using heq
  have hpart1 : (Finset.range n).filter (fun i => rem.testBit i = true) =
      (Finset.range n).filter (fun i => (rem ^^^ S).testBit i = true) ∪
      (Finset.range n).filter (fun i => S.testBit i = true) := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_union, Nat.testBit_xor]
    constructor
    · rintro ⟨hi, hr⟩
      by_cases hs : S.testBit i = true
      · right; exact ⟨hi, hs⟩
      · left; exact ⟨hi, by simp [hr, hs]⟩
    · rintro (⟨hi, hxs⟩ | ⟨hi, hs⟩)
      · have : rem.testBit i = true := by
          cases hr : rem.testBit i <;> cases hs' : S.testBit i <;> simp_all
        exact ⟨hi, this⟩
      · exact ⟨hi, hbit i hs⟩
  have hdisj1 : Disjoint ((Finset.range n).filter (fun i => (rem ^^^ S).testBit i = true))
      ((Finset.range n).filter (fun i => S.testBit i = true)) := by
    rw [Finset.disjoint_left]
    intro i h1 h2
    simp only [Finset.mem_filter, Nat.testBit_xor] at h1 h2
    have hri := hbit i h2.2
    simp [h2.2, hri] at h1
  have hpart2 : (Finset.range n).filter (fun i => rem.testBit i = true ∧ i + 1 ∈ A) =
      (Finset.range n).filter (fun i => (rem ^^^ S).testBit i = true ∧ i + 1 ∈ A) ∪
      (Finset.range n).filter (fun i => S.testBit i = true ∧ i + 1 ∈ A) := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_union, Nat.testBit_xor]
    constructor
    · rintro ⟨hi, hr, hA⟩
      by_cases hs : S.testBit i = true
      · right; exact ⟨hi, hs, hA⟩
      · left; exact ⟨hi, by simp [hr, hs], hA⟩
    · rintro (⟨hi, hxs, hA⟩ | ⟨hi, hs, hA⟩)
      · have : rem.testBit i = true := by
          cases hr : rem.testBit i <;> cases hs' : S.testBit i <;> simp_all
        exact ⟨hi, this, hA⟩
      · exact ⟨hi, hbit i hs, hA⟩
  have hdisj2 : Disjoint ((Finset.range n).filter (fun i => (rem ^^^ S).testBit i = true ∧ i + 1 ∈ A))
      ((Finset.range n).filter (fun i => S.testBit i = true ∧ i + 1 ∈ A)) := by
    rw [Finset.disjoint_left]
    intro i h1 h2
    simp only [Finset.mem_filter, Nat.testBit_xor] at h1 h2
    have hri := hbit i h2.2.1
    simp [h2.2.1, hri] at h1
  constructor
  · unfold popMask; rw [hpart1, Finset.card_union_of_disjoint hdisj1]
  · unfold cardIn; rw [hpart2, Finset.card_union_of_disjoint hdisj2]

lemma stepMask_spec (step : ℕ) (hs : 1 ≤ step ∧ step ≤ 4) (k : ℕ) (hk : k < 48)
    (htb : (stepMask step).testBit k = true) : step ∣ k := by
  match step with
  | 1 => exact Nat.one_dvd k
  | 2 => revert k hk htb; decide
  | 3 => revert k hk htb; decide
  | 4 => revert k hk htb; decide
  | 0 | _ + 5 => omega

lemma fastSliceMask_mem {lo step L i : ℕ} (hs1 : 1 ≤ step) (hs4 : step ≤ 4)
    (hL : 1 ≤ L) (hbound : lo + (L - 1) * step < 45)
    (htb : (fastSliceMask lo step L).testBit i = true) :
    ∃ j < L, i = lo + j * step := by
  unfold fastSliceMask at htb
  simp only [Nat.testBit_shiftLeft, Nat.testBit_and, Bool.and_eq_true, decide_eq_true_eq] at htb
  rcases htb with ⟨hlo, hpow, hsm⟩
  have hm_lt : i - lo < L * step := by
    by_contra hge
    have hge' : L * step ≤ i - lo := by omega
    have hsub_lt : (1 <<< (L * step)) - 1 < 2 ^ (L * step) := by
      rw [Nat.shiftLeft_eq, one_mul]
      exact Nat.sub_lt (Nat.two_pow_pos _) (by decide)
    have hf : ((1 <<< (L * step)) - 1).testBit (i - lo) = false :=
      Nat.testBit_lt_two_pow (lt_of_lt_of_le hsub_lt (Nat.pow_le_pow_right (by decide) hge'))
    simp [hf] at hpow
  have hLs48 : L * step ≤ 48 := by
    have hL' : L = (L - 1) + 1 := by omega
    rw [hL', Nat.add_mul, one_mul]
    omega
  have hdvd : step ∣ (i - lo) := stepMask_spec step ⟨hs1, hs4⟩ (i - lo) (by omega) hsm
  rcases hdvd with ⟨j, hj⟩
  refine ⟨j, ?_, by rw [Nat.mul_comm step j] at hj; omega⟩
  rw [hj, Nat.mul_comm step j] at hm_lt
  exact Nat.lt_of_mul_lt_mul_right hm_lt

lemma slice_card_le {n maxK lo step L rem : ℕ} {A : Finset ℕ}
    (hn : n ≤ 45) (hfree : no_ap4 A)
    (hR4 : ∀ k < maxK, ∀ S : Finset ℕ, S ⊆ Icc 1 k → no_ap4 S → S.card ≤ r4B k)
    (hs1 : 1 ≤ step) (hs4 : step ≤ 4) (hL1 : 1 ≤ L) (hLk : L < maxK)
    (hbound : lo + (L - 1) * step < n) :
    cardIn n A (rem &&& fastSliceMask lo step L) ≤ r4B L := by
  set T := (Finset.range n).filter (fun i => (rem &&& fastSliceMask lo step L).testBit i = true ∧ i + 1 ∈ A)
  set phi : ℕ → ℕ := fun i => (i - lo) / step + 1
  set Q := T.image phi
  have hslice_mem : ∀ i ∈ T, ∃ j < L, i = lo + j * step ∧ i + 1 ∈ A := by
    intro i hi
    simp only [T, Finset.mem_filter, Finset.mem_range, Nat.testBit_and, Bool.and_eq_true] at hi
    rcases fastSliceMask_mem hs1 hs4 hL1 (by omega) hi.2.1.2 with ⟨j, hjL, hij⟩
    exact ⟨j, hjL, hij, hi.2.2⟩
  have hQsub : Q ⊆ Icc 1 L := by
    intro x hx
    rw [mem_image] at hx
    rcases hx with ⟨i, hi, rfl⟩
    rcases hslice_mem i hi with ⟨j, hjL, hij, _⟩
    have hphi : phi i = j + 1 := by
      dsimp [phi]
      rw [hij, Nat.add_sub_cancel_left, Nat.mul_div_cancel _ hs1]
    rw [hphi, mem_Icc]
    omega
  have hQfree : no_ap4 Q := by
    intro a d hd ⟨h0, h1, h2, h3⟩
    rw [mem_image] at h0 h1 h2 h3
    rcases h0 with ⟨i0, hi0, h0e⟩
    rcases h1 with ⟨i1, hi1, h1e⟩
    rcases h2 with ⟨i2, hi2, h2e⟩
    rcases h3 with ⟨i3, hi3, h3e⟩
    rcases hslice_mem i0 hi0 with ⟨j0, _, hij0, hi0A⟩
    rcases hslice_mem i1 hi1 with ⟨j1, _, hij1, hi1A⟩
    rcases hslice_mem i2 hi2 with ⟨j2, _, hij2, hi2A⟩
    rcases hslice_mem i3 hi3 with ⟨j3, _, hij3, hi3A⟩
    have hp0 : phi i0 = j0 + 1 := by dsimp [phi]; rw [hij0, Nat.add_sub_cancel_left, Nat.mul_div_cancel _ hs1]
    have hp1 : phi i1 = j1 + 1 := by dsimp [phi]; rw [hij1, Nat.add_sub_cancel_left, Nat.mul_div_cancel _ hs1]
    have hp2 : phi i2 = j2 + 1 := by dsimp [phi]; rw [hij2, Nat.add_sub_cancel_left, Nat.mul_div_cancel _ hs1]
    have hp3 : phi i3 = j3 + 1 := by dsimp [phi]; rw [hij3, Nat.add_sub_cancel_left, Nat.mul_div_cancel _ hs1]
    have hj1 : j1 = j0 + d := by omega
    have hj2 : j2 = j0 + 2 * d := by omega
    have hj3 : j3 = j0 + 3 * d := by omega
    have he1 : i0 + 1 + d * step = i1 + 1 := by
      rw [hij0, hij1, hj1, Nat.add_mul]; omega
    have he2 : i0 + 1 + 2 * (d * step) = i2 + 1 := by
      rw [hij0, hij2, hj2, Nat.add_mul, show 2 * (d * step) = (2 * d) * step by ring]; omega
    have he3 : i0 + 1 + 3 * (d * step) = i3 + 1 := by
      rw [hij0, hij3, hj3, Nat.add_mul, show 3 * (d * step) = (3 * d) * step by ring]; omega
    exact hfree (i0 + 1) (d * step) (Nat.mul_pos hd hs1)
      ⟨hi0A, he1 ▸ hi1A, he2 ▸ hi2A, he3 ▸ hi3A⟩
  have hcard : T.card = Q.card := by
    symm
    apply Finset.card_image_of_injOn
    intro i hi i' hi' hEq
    rcases hslice_mem i hi with ⟨j, _, hij, _⟩
    rcases hslice_mem i' hi' with ⟨j', _, hij', _⟩
    have hp : phi i = j + 1 := by dsimp [phi]; rw [hij, Nat.add_sub_cancel_left, Nat.mul_div_cancel _ hs1]
    have hp' : phi i' = j' + 1 := by dsimp [phi]; rw [hij', Nat.add_sub_cancel_left, Nat.mul_div_cancel _ hs1]
    change phi i = phi i' at hEq
    have hjj : j = j' := by omega
    rw [hij, hij', hjj]
  change T.card ≤ r4B L
  rw [hcard]
  exact hR4 L hLk Q hQsub hQfree

lemma testBit_one_shiftLeft (k i : ℕ) : (1 <<< k).testBit i = decide (k = i) := by
  rw [Nat.shiftLeft_eq, one_mul, Nat.testBit_two_pow]

structure Compat (n I U : ℕ) (A : Finset ℕ) : Prop where
  sub : A ⊆ Icc 1 n
  I_lt : I < 2 ^ n
  U_lt : U < 2 ^ n
  I_mem : ∀ i < n, I.testBit i = true → i + 1 ∈ A
  M_cov : ∀ x ∈ A, (I ||| U).testBit (x - 1) = true

lemma compat_A_card {n I U : ℕ} {A : Finset ℕ} (hc : Compat n I U A) :
    cardIn n A (I ||| U) = A.card := by
  unfold cardIn
  apply Finset.card_bij (fun i _ => i + 1)
  · intro i hi
    simp only [Finset.mem_filter] at hi
    exact hi.2.2
  · intro i _ j _ h; omega
  · intro x hx
    have hxb := mem_Icc.mp (hc.sub hx)
    refine ⟨x - 1, ?_, by omega⟩
    simp only [Finset.mem_filter, Finset.mem_range]
    exact ⟨by omega, hc.M_cov x hx, by rwa [Nat.sub_add_cancel hxb.1]⟩

lemma testBit_fullMask (k i : ℕ) : (fullMask k).testBit i = decide (i < k) := by
  unfold fullMask
  rw [Nat.shiftLeft_eq, one_mul]
  by_cases hi : i < k
  · simp [hi, Nat.testBit_two_pow_sub_one]
  · simp only [hi, decide_false]
    apply Nat.testBit_lt_two_pow
    have hlt : 2 ^ k - 1 < 2 ^ k := Nat.sub_lt (Nat.two_pow_pos _) (by decide)
    exact lt_of_lt_of_le hlt (Nat.pow_le_pow_right (by decide) (by omega))

lemma compat_left_card {n half I U : ℕ} {A : Finset ℕ} (_ : half ≤ n) (hc : Compat n I U A) :
    cardIn n A ((I ||| U) &&& fullMask half) = (A.filter (fun x => x ≤ half)).card := by
  unfold cardIn
  apply Finset.card_bij (fun i _ => i + 1)
  · intro i hi
    simp only [Finset.mem_filter, Finset.mem_range, Nat.testBit_and, Bool.and_eq_true,
      testBit_fullMask, decide_eq_true_eq] at hi
    exact Finset.mem_filter.mpr ⟨hi.2.2, by omega⟩
  · intro i _ j _ h; omega
  · intro x hx
    rw [Finset.mem_filter] at hx
    have hxb := mem_Icc.mp (hc.sub hx.1)
    refine ⟨x - 1, ?_, by omega⟩
    simp only [Finset.mem_filter, Finset.mem_range, Nat.testBit_and, Bool.and_eq_true,
      testBit_fullMask, decide_eq_true_eq]
    exact ⟨by omega, ⟨hc.M_cov x hx.1, by omega⟩, by rw [Nat.sub_add_cancel hxb.1]; exact hx.1⟩

lemma compat_branch_left {n I U op : ℕ} {A : Finset ℕ} (hc : Compat n I U A)
    (hop : op < n) (hmem : op + 1 ∈ A) :
    Compat n (I ||| (1 <<< op)) (U ^^^ (1 <<< op)) A := by
  have hbit_lt : (1 <<< op) < 2 ^ n := by
    rw [Nat.shiftLeft_eq, one_mul]
    exact Nat.pow_lt_pow_right (by decide) hop
  refine ⟨hc.sub, Nat.or_lt_two_pow hc.I_lt hbit_lt, Nat.xor_lt_two_pow hc.U_lt hbit_lt, ?_, ?_⟩
  · intro i hi htb
    rw [Nat.testBit_or, testBit_one_shiftLeft] at htb
    simp only [Bool.or_eq_true, decide_eq_true_eq] at htb
    rcases htb with hI | rfl
    · exact hc.I_mem i hi hI
    · exact hmem
  · intro x hx
    rw [Nat.testBit_or, Nat.testBit_or, testBit_one_shiftLeft, Nat.testBit_xor, testBit_one_shiftLeft]
    by_cases hxo : op = x - 1
    · simp [hxo]
    · have hcov := hc.M_cov x hx
      rw [Nat.testBit_or] at hcov
      simp [hxo] at hcov ⊢
      exact hcov

lemma compat_branch_right {n I U op : ℕ} {A : Finset ℕ} (hc : Compat n I U A)
    (hop : op < n) (hnmem : op + 1 ∉ A) :
    Compat n I (U ^^^ (1 <<< op)) A := by
  have hbit_lt : (1 <<< op) < 2 ^ n := by
    rw [Nat.shiftLeft_eq, one_mul]
    exact Nat.pow_lt_pow_right (by decide) hop
  refine ⟨hc.sub, hc.I_lt, Nat.xor_lt_two_pow hc.U_lt hbit_lt, hc.I_mem, ?_⟩
  · intro x hx
    have hxb := mem_Icc.mp (hc.sub hx)
    have hxo : op ≠ x - 1 := by
      intro heq
      apply hnmem
      rw [heq, Nat.sub_add_cancel hxb.1]
      exact hx
    have hcov := hc.M_cov x hx
    rw [Nat.testBit_or] at hcov ⊢
    rw [Nat.testBit_xor, testBit_one_shiftLeft]
    simp [hxo] at hcov ⊢
    exact hcov

lemma testBit_lt_of_lt_two_pow {x n i : ℕ} (hx : x < 2 ^ n) (htb : x.testBit i = true) : i < n := by
  by_contra hge
  have hge' : n ≤ i := by omega
  have hf : x.testBit i = false :=
    Nat.testBit_lt_two_pow (lt_of_lt_of_le hx (Nat.pow_le_pow_right (by decide) hge'))
  simp [hf] at htb

lemma compat_killYD {n I U y d : ℕ} {A : Finset ℕ}
    (hfree : no_ap4 A) (hd : 0 < d) (hc : Compat n I U A) :
    Compat n I (killYD n I U y d) A := by
  unfold killYD
  by_cases hok :
    ((y + 3 * d < n && I.testBit (y + d) && I.testBit (y + 2 * d) && I.testBit (y + 3 * d)) ||
    (d ≤ y && y + 2 * d < n && I.testBit (y - d) && I.testBit (y + d) && I.testBit (y + 2 * d)) ||
    (2 * d ≤ y && y + d < n && I.testBit (y - 2 * d) && I.testBit (y - d) && I.testBit (y + d)) ||
    (3 * d ≤ y && I.testBit (y - 3 * d) && I.testBit (y - 2 * d) && I.testBit (y - d))) = true
  · simp only [hok, ↓reduceIte]
    have hnot : y + 1 ∉ A := by
      intro hyA
      simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, and_assoc] at hok
      rcases hok with (((⟨hbn, h1, h2, h3⟩ | ⟨hle, hbn, h1, h2, h3⟩) | ⟨hle, hbn, h1, h2, h3⟩) |
        ⟨hle, h1, h2, h3⟩)
      · exact hfree (y + 1) d hd ⟨hyA,
          by rw [show y + 1 + d = y + d + 1 by omega]; exact hc.I_mem (y + d) (by omega) h1,
          by rw [show y + 1 + 2 * d = y + 2 * d + 1 by omega]; exact hc.I_mem (y + 2 * d) (by omega) h2,
          by rw [show y + 1 + 3 * d = y + 3 * d + 1 by omega]; exact hc.I_mem (y + 3 * d) (by omega) h3⟩
      · have h0A := hc.I_mem (y - d) (by omega) h1
        have h2A := hc.I_mem (y + d) (by omega) h2
        have h3A := hc.I_mem (y + 2 * d) (by omega) h3
        exact hfree (y - d + 1) d hd ⟨h0A,
          by rw [show y - d + 1 + d = y + 1 by omega]; exact hyA,
          by rw [show y - d + 1 + 2 * d = y + d + 1 by omega]; exact h2A,
          by rw [show y - d + 1 + 3 * d = y + 2 * d + 1 by omega]; exact h3A⟩
      · have h0A := hc.I_mem (y - 2 * d) (by omega) h1
        have h1A := hc.I_mem (y - d) (by omega) h2
        have h3A := hc.I_mem (y + d) (by omega) h3
        exact hfree (y - 2 * d + 1) d hd ⟨h0A,
          by rw [show y - 2 * d + 1 + d = y - d + 1 by omega]; exact h1A,
          by rw [show y - 2 * d + 1 + 2 * d = y + 1 by omega]; exact hyA,
          by rw [show y - 2 * d + 1 + 3 * d = y + d + 1 by omega]; exact h3A⟩
      · have hy3 : y - 3 * d < n := testBit_lt_of_lt_two_pow hc.I_lt h1
        have hy2 : y - 2 * d < n := testBit_lt_of_lt_two_pow hc.I_lt h2
        have hy1 : y - d < n := testBit_lt_of_lt_two_pow hc.I_lt h3
        have h0A := hc.I_mem (y - 3 * d) hy3 h1
        have h1A := hc.I_mem (y - 2 * d) hy2 h2
        have h2A := hc.I_mem (y - d) hy1 h3
        exact hfree (y - 3 * d + 1) d hd ⟨h0A,
          by rw [show y - 3 * d + 1 + d = y - 2 * d + 1 by omega]; exact h1A,
          by rw [show y - 3 * d + 1 + 2 * d = y - d + 1 by omega]; exact h2A,
          by rw [show y - 3 * d + 1 + 3 * d = y + 1 by omega]; exact hyA⟩
    unfold clearBit
    by_cases huy : U.testBit y = true
    · simp only [huy, ↓reduceIte]
      have hyn : y < n := testBit_lt_of_lt_two_pow hc.U_lt huy
      have hbit_lt : (1 <<< y) < 2 ^ n := by
        rw [Nat.shiftLeft_eq, one_mul]
        exact Nat.pow_lt_pow_right (by decide) hyn
      refine ⟨hc.sub, hc.I_lt, Nat.xor_lt_two_pow hc.U_lt hbit_lt, hc.I_mem, ?_⟩
      intro x hx
      have hxb := mem_Icc.mp (hc.sub hx)
      have hxy : y ≠ x - 1 := by
        intro heq; apply hnot; rw [heq, Nat.sub_add_cancel hxb.1]; exact hx
      have hcov := hc.M_cov x hx
      rw [Nat.testBit_or] at hcov ⊢
      rw [Nat.testBit_xor, testBit_one_shiftLeft]
      simp [hxy] at hcov ⊢
      exact hcov
    · simp only [Bool.not_eq_true] at huy
      simp only [huy, Bool.false_eq_true, ↓reduceIte]
      exact hc
  · simp only [Bool.not_eq_true] at hok
    simp only [hok, Bool.false_eq_true, ↓reduceIte]
    exact hc

lemma checkCuts_sound {n maxK I U : ℕ} {A : Finset ℕ}
    (hn : n ≤ 45) (hfree : no_ap4 A) (hc : Compat n I U A)
    (hR4 : ∀ k < maxK, ∀ S : Finset ℕ, S ⊆ Icc 1 k → no_ap4 S → S.card ≤ r4B k) :
    ∀ fuel rem need s rest, rem < 2 ^ n →
      checkCuts n maxK I U fuel rem need s = some rest →
      cardIn n A rem + need ≤ popMask n rem := by
  intro fuel
  induction fuel with
  | zero =>
    intro rem need s rest _ h
    simp [checkCuts] at h
  | succ fuel ih =>
    intro rem need s rest hrem h
    unfold checkCuts at h
    by_cases hneed0 : need = 0
    · subst hneed0
      simpa using cardIn_le_popMask n A rem
    · have hbn0 : (need == 0) = false := beq_false_of_ne hneed0
      rw [hbn0] at h
      dsimp only at h
      cases hns : nextSym s with
      | none => simp [hns] at h
      | some p1 =>
        rcases p1 with ⟨cutOp, s1⟩
        rw [hns] at h; dsimp only at h
        by_cases h45 : cutOp < 45
        · simp only [h45, ↓reduceIte] at h
          cases hns1 : nextSym s1 with
          | none => simp [hns1] at h
          | some p2 =>
            rcases p2 with ⟨L, s2⟩
            rw [hns1] at h; dsimp only at h
            cases hcond : (1 ≤ L && L < maxK && cutOp + L ≤ n)
            · simp [hcond] at h
            · simp only [hcond, ↓reduceIte] at h
              simp only [Bool.and_eq_true, decide_eq_true_eq, and_assoc] at hcond
              rcases hcond with ⟨hL1, hLk, hbound⟩
              set S := rem &&& fastSliceMask cutOp 1 L
              have hS_lt : S < 2 ^ n := lt_of_le_of_lt Nat.and_le_left hrem
              have hpopS : popcnt45 S = popMask n S := popcnt45_eq hn hS_lt
              by_cases hcap : r4B L < popcnt45 S
              · simp only [hcap, ↓reduceIte] at h
                have hSrem : (S &&& rem) = S := by
                  dsimp [S]; rw [Nat.and_comm rem, Nat.and_assoc, Nat.and_self]
                have hsp := split_xor_submask (n := n) A hSrem
                have hxor_lt : (rem ^^^ S) < 2 ^ n := Nat.xor_lt_two_pow hrem hS_lt
                have hih := ih (rem ^^^ S) (need - (popcnt45 S - r4B L)) s2 rest hxor_lt h
                have hslice : cardIn n A S ≤ r4B L :=
                  slice_card_le hn hfree hR4 (by decide) (by decide) hL1 hLk (by omega)
                rw [hpopS] at hih hcap
                omega
              · simp [hcap] at h
        · simp only [h45, ↓reduceIte] at h
          by_cases h47 : cutOp ≤ 47
          · simp only [h47, ↓reduceIte] at h
            have hs4 : cutOp - 43 ≤ 4 := by omega
            cases hns1 : nextSym s1 with
            | none => simp [hns1] at h
            | some p2 =>
              rcases p2 with ⟨lo, s2⟩
              rw [hns1] at h; dsimp only at h
              cases hns2 : nextSym s2 with
              | none => simp [hns2] at h
              | some p3 =>
                rcases p3 with ⟨L, s3⟩
                rw [hns2] at h; dsimp only at h
                cases hcond : (1 ≤ L && L < maxK && lo + (L - 1) * (cutOp - 43) < n)
                · simp [hcond] at h
                · simp only [hcond, ↓reduceIte] at h
                  simp only [Bool.and_eq_true, decide_eq_true_eq, and_assoc] at hcond
                  rcases hcond with ⟨hL1, hLk, hbound⟩
                  set S := rem &&& fastSliceMask lo (cutOp - 43) L
                  have hS_lt : S < 2 ^ n := lt_of_le_of_lt Nat.and_le_left hrem
                  have hpopS : popcnt45 S = popMask n S := popcnt45_eq hn hS_lt
                  by_cases hcap : r4B L < popcnt45 S
                  · simp only [hcap, ↓reduceIte] at h
                    have hSrem : (S &&& rem) = S := by
                      dsimp [S]; rw [Nat.and_comm rem, Nat.and_assoc, Nat.and_self]
                    have hsp := split_xor_submask (n := n) A hSrem
                    have hxor_lt : (rem ^^^ S) < 2 ^ n := Nat.xor_lt_two_pow hrem hS_lt
                    have hih := ih (rem ^^^ S) (need - (popcnt45 S - r4B L)) s3 rest hxor_lt h
                    have hslice : cardIn n A S ≤ r4B L :=
                      slice_card_le hn hfree hR4 (by omega) hs4 hL1 hLk hbound
                    rw [hpopS] at hih hcap
                    omega
                  · simp [hcap] at h
          · simp only [h47, ↓reduceIte] at h
            by_cases h50 : 50 ≤ cutOp
            · simp only [h50, ↓reduceIte] at h
              have hd : 0 < cutOp - 49 := by omega
              cases hns1 : nextSym s1 with
              | none => simp [hns1] at h
              | some p2 =>
                rcases p2 with ⟨a, s2⟩
                rw [hns1] at h; dsimp only at h
                by_cases hbn : a + 3 * (cutOp - 49) < n
                · simp only [hbn, ↓reduceIte] at h
                  set d := cutOp - 49
                  set P := (1 <<< a) ||| (1 <<< (a + d)) ||| (1 <<< (a + 2 * d)) ||| (1 <<< (a + 3 * d))
                  cases hPM : ((P &&& (I ||| U)) == P)
                  · simp [hPM] at h
                  · simp only [hPM, ↓reduceIte] at h
                    set u := P ^^^ (P &&& I)
                    cases hucond : (u != 0 && (u &&& rem) == u)
                    · simp [hucond] at h
                    · simp only [hucond, ↓reduceIte] at h
                      simp only [Bool.and_eq_true, bne_iff_ne, ne_eq, beq_iff_eq] at hucond
                      rcases hucond with ⟨_, hurem⟩
                      have hPlt : P < 2 ^ n := by
                        dsimp [P]
                        apply Nat.or_lt_two_pow
                        · apply Nat.or_lt_two_pow
                          · apply Nat.or_lt_two_pow
                            · rw [Nat.shiftLeft_eq, one_mul]; exact Nat.pow_lt_pow_right (by decide) (by omega)
                            · rw [Nat.shiftLeft_eq, one_mul]; exact Nat.pow_lt_pow_right (by decide) (by omega)
                          · rw [Nat.shiftLeft_eq, one_mul]; exact Nat.pow_lt_pow_right (by decide) (by omega)
                        · rw [Nat.shiftLeft_eq, one_mul]; exact Nat.pow_lt_pow_right (by decide) (by omega)
                      have hu_lt : u < 2 ^ n :=
                        Nat.xor_lt_two_pow hPlt (lt_of_le_of_lt Nat.and_le_left hPlt)
                      have hsp := split_xor_submask (n := n) A hurem
                      have hxor_lt : (rem ^^^ u) < 2 ^ n := Nat.xor_lt_two_pow hrem hu_lt
                      have hih := ih (rem ^^^ u) (need - 1) s2 rest hxor_lt h
                      have hex : ∃ k < n, u.testBit k = true ∧ k + 1 ∉ A := by
                        have hnotall : ¬ (a + 1 ∈ A ∧ (a + d) + 1 ∈ A ∧ (a + 2 * d) + 1 ∈ A ∧ (a + 3 * d) + 1 ∈ A) := by
                          intro h4
                          exact hfree (a + 1) d hd ⟨h4.1,
                            by rw [show a + 1 + d = a + d + 1 by omega]; exact h4.2.1,
                            by rw [show a + 1 + 2 * d = a + 2 * d + 1 by omega]; exact h4.2.2.1,
                            by rw [show a + 1 + 3 * d = a + 3 * d + 1 by omega]; exact h4.2.2.2⟩
                        have testP : ∀ j, j = a ∨ j = a + d ∨ j = a + 2 * d ∨ j = a + 3 * d →
                            P.testBit j = true := by
                          intro j hj
                          dsimp [P]
                          simp only [Nat.testBit_or, testBit_one_shiftLeft, Bool.or_eq_true,
                            decide_eq_true_eq]
                          rcases hj with rfl | rfl | rfl | rfl <;> omega
                        have mk_wit : ∀ j, j < n → P.testBit j = true → j + 1 ∉ A →
                            ∃ k < n, u.testBit k = true ∧ k + 1 ∉ A := by
                          intro j hjn hjP hjA
                          refine ⟨j, hjn, ?_, hjA⟩
                          have hI : I.testBit j = false := by
                            by_contra htrue
                            simp only [Bool.not_eq_false] at htrue
                            exact hjA (hc.I_mem j hjn htrue)
                          dsimp [u]
                          rw [Nat.testBit_xor, Nat.testBit_and, hjP, hI]
                          rfl
                        by_cases c0 : a + 1 ∈ A
                        · by_cases c1 : (a + d) + 1 ∈ A
                          · by_cases c2 : (a + 2 * d) + 1 ∈ A
                            · have c3 : (a + 3 * d) + 1 ∉ A := fun h3 => hnotall ⟨c0, c1, c2, h3⟩
                              exact mk_wit (a + 3 * d) (by omega) (testP _ (by right; right; right; rfl)) c3
                            · exact mk_wit (a + 2 * d) (by omega) (testP _ (by right; right; left; rfl)) c2
                          · exact mk_wit (a + d) (by omega) (testP _ (by right; left; rfl)) c1
                        · exact mk_wit a (by omega) (testP _ (by left; rfl)) c0
                      rcases hex with ⟨k, hkn, hku, hkA⟩
                      have hstrict : cardIn n A u < popMask n u := by
                        apply Finset.card_lt_card
                        rw [Finset.ssubset_iff_subset_ne]
                        refine ⟨?_, ?_⟩
                        · intro i hi
                          simp only [Finset.mem_filter] at hi ⊢
                          exact ⟨hi.1, hi.2.1⟩
                        · intro heq
                          have hmem : k ∈ (Finset.range n).filter (fun i => u.testBit i = true) :=
                            Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hkn, hku⟩
                          rw [← heq, Finset.mem_filter] at hmem
                          exact hkA hmem.2.2
                      omega
                · simp [hbn] at h
            · simp [h50] at h

def S1List : List ℕ := [1, 2, 3, 6, 7, 8, 10, 11, 13, 17, 21, 22, 23, 26, 27, 28, 30, 36, 38, 40, 41, 43, 44, 45]
def S1Finset : Finset ℕ := S1List.toFinset
def S0List : List ℕ := [1, 2, 3, 5, 6, 8, 10, 16, 18, 19, 20, 23, 24, 25, 29, 33, 35, 36, 38, 39, 40, 43, 44, 45]
def S0Finset : Finset ℕ := S0List.toFinset

lemma S1Mask_spec : ∀ i < 45, S1Mask.testBit i = true ↔ i + 1 ∈ S1Finset := by
  decide

lemma S1_sub_Icc : S1Finset ⊆ Icc 1 45 := by
  decide

lemma revN_45_S1 : revN 45 S1Finset = S0Finset := by
  decide

lemma runCert_sound {n maxK target half minLeft : ℕ} {checkS1 : Bool} {stubs : ℕ → ℕ → Bool}
    (hn : n ≤ 45) (hh : half ≤ n)
    (hR4 : ∀ k < maxK, ∀ S : Finset ℕ, S ⊆ Icc 1 k → no_ap4 S → S.card ≤ r4B k)
    (Hstubs : ∀ I U, stubs I U = true → ∀ A, Compat n I U A → no_ap4 A →
      target ≤ A.card → minLeft ≤ (A.filter (fun x => x ≤ half)).card →
      (if checkS1 then A = S1Finset else False)) :
    ∀ fuel s I U rest,
      runCert n maxK target half minLeft checkS1 stubs fuel s I U = some rest →
      ∀ A, Compat n I U A → no_ap4 A →
        target ≤ A.card → minLeft ≤ (A.filter (fun x => x ≤ half)).card →
        (if checkS1 then A = S1Finset else False) := by
  intro fuel
  induction fuel with
  | zero =>
    intro s I U rest h
    simp [runCert] at h
  | succ fuel ih =>
    intro s I U rest h A hc hfree hcard hleft
    unfold runCert at h
    cases hns : nextSym s with
    | none => simp [hns] at h
    | some p1 =>
      rcases p1 with ⟨op, s1⟩
      rw [hns] at h; dsimp only at h
      by_cases hop44 : op < 44
      · simp only [hop44, ↓reduceIte] at h
        cases hcond : (op < n && U.testBit op)
        · simp [hcond] at h
        · simp only [hcond, ↓reduceIte] at h
          simp only [Bool.and_eq_true, decide_eq_true_eq] at hcond
          cases hleftC : runCert n maxK target half minLeft checkS1 stubs fuel s1 (I ||| 1 <<< op) (U ^^^ 1 <<< op) with
          | none => simp [hleftC] at h
          | some s2 =>
            rw [hleftC] at h; dsimp only at h
            by_cases hmem : op + 1 ∈ A
            · exact ih s1 (I ||| 1 <<< op) (U ^^^ 1 <<< op) s2 hleftC A
                (compat_branch_left hc hcond.1 hmem) hfree hcard hleft
            · exact ih s2 I (U ^^^ 1 <<< op) rest h A
                (compat_branch_right hc hcond.1 hmem) hfree hcard hleft
      · simp only [hop44, ↓reduceIte] at h
        by_cases h44 : op = 44
        · subst h44
          simp only [beq_self_eq_true, ↓reduceIte] at h
          cases hst : stubs I U
          · simp [hst] at h
          · exact Hstubs I U hst A hc hfree hcard hleft
        · have hb44 : (op == 44) = false := beq_false_of_ne h44
          simp only [hb44, Bool.false_eq_true, ↓reduceIte] at h
          by_cases h45 : op = 45
          · subst h45
            simp only [beq_self_eq_true, ↓reduceIte] at h
            by_cases hlt : popcnt45 (I ||| U) < target
            · have hMlt : (I ||| U) < 2 ^ n := Nat.or_lt_two_pow hc.I_lt hc.U_lt
              rw [popcnt45_eq hn hMlt] at hlt
              have hcA := compat_A_card hc
              have hle := cardIn_le_popMask n A (I ||| U)
              omega
            · simp [hlt] at h
          · have hb45 : (op == 45) = false := beq_false_of_ne h45
            simp only [hb45, Bool.false_eq_true, ↓reduceIte] at h
            by_cases h46 : op = 46
            · subst h46
              simp only [beq_self_eq_true, ↓reduceIte] at h
              by_cases hlt : popcnt45 ((I ||| U) &&& fullMask half) < minLeft
              · have hMlt : ((I ||| U) &&& fullMask half) < 2 ^ n :=
                  lt_of_le_of_lt Nat.and_le_left (Nat.or_lt_two_pow hc.I_lt hc.U_lt)
                rw [popcnt45_eq hn hMlt] at hlt
                have hcL := compat_left_card hh hc
                have hle := cardIn_le_popMask n A ((I ||| U) &&& fullMask half)
                omega
              · simp [hlt] at h
            · have hb46 : (op == 46) = false := beq_false_of_ne h46
              simp only [hb46, Bool.false_eq_true, ↓reduceIte] at h
              by_cases h47 : op = 47
              · subst h47
                simp only [beq_self_eq_true, ↓reduceIte] at h
                cases hcs : (checkS1 && U == 0 && I == S1Mask)
                · simp [hcs] at h
                · simp only [Bool.and_eq_true, beq_iff_eq, and_assoc] at hcs
                  rcases hcs with ⟨hcS1, hU0, hIS1⟩
                  simp only [hcS1, ↓reduceIte]
                  subst hU0 hIS1
                  ext x
                  constructor
                  · intro hx
                    have hxb := mem_Icc.mp (hc.sub hx)
                    have hcov := hc.M_cov x hx
                    rw [Nat.or_zero] at hcov
                    have hxn : x - 1 < 45 := by omega
                    have hmem := (S1Mask_spec (x - 1) hxn).mp hcov
                    rwa [Nat.sub_add_cancel hxb.1] at hmem
                  · intro hx
                    have hxb := mem_Icc.mp (S1_sub_Icc hx)
                    have htb : S1Mask.testBit (x - 1) = true :=
                      (S1Mask_spec (x - 1) (by omega)).mpr (by rwa [Nat.sub_add_cancel hxb.1])
                    have hxn : x - 1 < n := testBit_lt_of_lt_two_pow hc.I_lt htb
                    have hin := hc.I_mem (x - 1) hxn htb
                    rwa [Nat.sub_add_cancel hxb.1] at hin
              · have hb47 : (op == 47) = false := beq_false_of_ne h47
                simp only [hb47, Bool.false_eq_true, ↓reduceIte] at h
                by_cases h48 : op = 48
                · subst h48
                  simp only [beq_self_eq_true, ↓reduceIte] at h
                  have hremlt : (I ||| U) < 2 ^ n := Nat.or_lt_two_pow hc.I_lt hc.U_lt
                  have hpop : popcnt45 (I ||| U) = popMask n (I ||| U) := popcnt45_eq hn hremlt
                  have hcA : cardIn n A (I ||| U) = A.card := compat_A_card hc
                  by_cases hlt : popcnt45 (I ||| U) < target
                  · have hle := cardIn_le_popMask n A (I ||| U)
                    omega
                  · simp only [hlt, ↓reduceIte] at h
                    have hcuts := checkCuts_sound hn hfree hc hR4 64 (I ||| U)
                      (popcnt45 (I ||| U) + 1 - target) s1 rest hremlt h
                    omega
                · have hb48 : (op == 48) = false := beq_false_of_ne h48
                  simp only [hb48, Bool.false_eq_true, ↓reduceIte] at h
                  by_cases h49 : op = 49
                  · subst h49
                    simp only [beq_self_eq_true, ↓reduceIte] at h
                    have hremlt : ((I ||| U) &&& fullMask half) < 2 ^ n :=
                      lt_of_le_of_lt Nat.and_le_left (Nat.or_lt_two_pow hc.I_lt hc.U_lt)
                    have hpop : popcnt45 ((I ||| U) &&& fullMask half) =
                        popMask n ((I ||| U) &&& fullMask half) := popcnt45_eq hn hremlt
                    have hcL : cardIn n A ((I ||| U) &&& fullMask half) =
                        (A.filter (fun x => x ≤ half)).card := compat_left_card hh hc
                    by_cases hlt : popcnt45 ((I ||| U) &&& fullMask half) < minLeft
                    · have hle := cardIn_le_popMask n A ((I ||| U) &&& fullMask half)
                      omega
                    · simp only [hlt, ↓reduceIte] at h
                      have hcuts := checkCuts_sound hn hfree hc hR4 64 ((I ||| U) &&& fullMask half)
                        (popcnt45 ((I ||| U) &&& fullMask half) + 1 - minLeft) s1 rest hremlt h
                      omega
                  · have hb49 : (op == 49) = false := beq_false_of_ne h49
                    simp only [hb49, Bool.false_eq_true, ↓reduceIte] at h
                    let d := op - 49
                    have hd : 0 < d := by omega
                    cases hns1 : nextSym s1 with
                    | none => simp [hns1] at h
                    | some p2 =>
                      rcases p2 with ⟨y, s2⟩
                      rw [hns1] at h; dsimp only at h
                      exact ih s2 I (killYD n I U y d) rest h A
                        (compat_killYD hfree hd hc) hfree hcard hleft

/- Section 4: Part A Structural & Root Helpers -/

lemma r4B_succ_flat_iff {n : ℕ} (hn1 : 1 ≤ n) (h : r4B n = r4B (n - 1)) :
    ∀ A : Finset ℕ, (∀ m < n, ∀ S : Finset ℕ, S ⊆ Icc 1 m → no_ap4 S → S.card ≤ r4B m) →
      A ⊆ Icc 1 n → no_ap4 A → r4B n + 1 ≤ A.card →
      1 ∈ A ∧ n ∈ A := by
  intro A hprev hsub hfree hcard
  have hrm : ∀ S : Finset ℕ, S ⊆ Icc 1 (n - 1) → no_ap4 S → S.card ≤ r4B n := by
    intro S hS hSf
    rw [h]
    exact hprev (n - 1) (by omega) S hS hSf
  constructor
  · by_contra h1
    let A' := (A.filter (fun x => 1 < x)).image (fun x => x - 1)
    have hA'sub : A' ⊆ Icc 1 (n - 1) := by
      intro y hy
      rw [mem_image] at hy
      rcases hy with ⟨x, hx, rfl⟩
      have hxf := mem_filter.mp hx
      have hxb := mem_Icc.mp (hsub hxf.1)
      exact mem_Icc.mpr ⟨by omega, by omega⟩
    have hA'card : A'.card = A.card := by
      rw [Finset.card_image_of_injOn]
      · congr 1
        ext x
        simp only [mem_filter, and_iff_left_iff_imp]
        intro hx
        have hxb := mem_Icc.mp (hsub hx)
        by_contra hle
        exact h1 (by rwa [show x = 1 by omega] at hx)
      · intro x hx y hy hxy
        have hxf := (mem_filter.mp hx).2
        have hyf := (mem_filter.mp hy).2
        dsimp only at hxy
        omega
    have hle := hrm A' hA'sub (no_ap4_shift_down hfree 1)
    omega
  · by_contra hn
    have hsub' : A ⊆ Icc 1 (n - 1) := by
      intro x hx
      have hxb := mem_Icc.mp (hsub hx)
      refine mem_Icc.mpr ⟨hxb.1, ?_⟩
      by_contra hgt
      exact hn (by rwa [show x = n by omega] at hx)
    have hle := hrm A hsub' hfree
    omega

lemma compat_root_ends {n : ℕ} (hn1 : 1 ≤ n) (hn45 : n ≤ 45) {A : Finset ℕ}
    (hsub : A ⊆ Icc 1 n) (h1 : 1 ∈ A) (hn : n ∈ A) :
    Compat n ((1 <<< 0) ||| (1 <<< (n - 1))) ((fullMask n) ^^^ ((1 <<< 0) ||| (1 <<< (n - 1)))) A := by
  set I0 := (1 <<< 0) ||| (1 <<< (n - 1))
  have hI0_lt : I0 < 2 ^ n := by
    apply Nat.or_lt_two_pow
    · rw [Nat.shiftLeft_eq, one_mul]; exact Nat.pow_lt_pow_right (by decide) (by omega)
    · rw [Nat.shiftLeft_eq, one_mul]; exact Nat.pow_lt_pow_right (by decide) (by omega)
  have hU0_lt : (fullMask n ^^^ I0) < 2 ^ n := by
    apply Nat.xor_lt_two_pow _ hI0_lt
    unfold fullMask; rw [Nat.shiftLeft_eq, one_mul]
    exact Nat.sub_lt (Nat.two_pow_pos _) (by decide)
  refine ⟨hsub, hI0_lt, hU0_lt, ?_, ?_⟩
  · intro i hi htb
    dsimp [I0] at htb
    rw [Nat.testBit_or, testBit_one_shiftLeft (n - 1) i] at htb
    simp only [Bool.or_eq_true, decide_eq_true_eq] at htb
    rcases htb with h10 | rfl
    · have hi0 : i = 0 := by
        cases i with
        | zero => rfl
        | succ k => simp [Nat.testBit_succ] at h10
      subst hi0; simpa using h1
    · rwa [Nat.sub_add_cancel hn1]
  · intro x hx
    have hxb := mem_Icc.mp (hsub hx)
    have hfm : (fullMask n).testBit (x - 1) = true := by
      rw [testBit_fullMask]; exact decide_eq_true (by omega)
    rw [Nat.testBit_or, Nat.testBit_xor]
    cases I0.testBit (x - 1) <;> simp [hfm]

lemma r4_step_up {n : ℕ} (h : r4B n = r4B (n - 1) + 1) (hn : 1 ≤ n)
    (hprev : ∀ S : Finset ℕ, S ⊆ Icc 1 (n - 1) → no_ap4 S → S.card ≤ r4B (n - 1)) :
    ∀ S : Finset ℕ, S ⊆ Icc 1 n → no_ap4 S → S.card ≤ r4B n := by
  intro S hS hfree
  have hpart := Finset.card_filter_add_card_filter_not (s := S) (fun x => x ≤ n - 1)
  have hL : (S.filter (fun x => x ≤ n - 1)) ⊆ Icc 1 (n - 1) := by
    intro x hx
    rw [mem_filter] at hx
    exact mem_Icc.mpr ⟨(mem_Icc.mp (hS hx.1)).1, hx.2⟩
  have hLc := hprev _ hL (no_ap4_subset (filter_subset _ _) hfree)
  have hRsub : (S.filter (fun x => ¬ x ≤ n - 1)) ⊆ {n} := by
    intro x hx
    rw [mem_filter] at hx
    have hxb := mem_Icc.mp (hS hx.1)
    simp only [mem_singleton]
    omega
  have hRc : (S.filter (fun x => ¬ x ≤ n - 1)).card ≤ 1 :=
    (Finset.card_le_card hRsub).trans (by simp)
  omega

lemma r4_bound_le_3 {n : ℕ} (hn : n ≤ 3) :
    ∀ S : Finset ℕ, S ⊆ Icc 1 n → no_ap4 S → S.card ≤ r4B n := by
  intro S hS _
  have hle : S.card ≤ n := (Finset.card_le_card hS).trans (by simp)
  have hr : ∀ k ≤ 3, r4B k = k := by decide
  have hrn := hr n hn
  omega

lemma r4_bound_4 :
    ∀ S : Finset ℕ, S ⊆ Icc 1 4 → no_ap4 S → S.card ≤ r4B 4 := by
  intro S hS hfree
  have hr : r4B 4 = 3 := by decide
  rw [hr]
  by_contra hgt
  have h4 : S.card = 4 := by
    have hle : S.card ≤ 4 := (Finset.card_le_card hS).trans (by simp)
    omega
  have hEq : S = Icc 1 4 := Finset.eq_of_subset_of_card_le hS (by simp; omega)
  apply hfree 1 1 (by decide)
  rw [hEq]
  refine ⟨by decide, by decide, by decide, by decide⟩

lemma prove_flat_by_cert (n : ℕ) (hn4 : 4 ≤ n) (hn44 : n ≤ 44) (hflat : r4B n = r4B (n - 1))
    (blks : List (ℕ × ℕ)) (stubs : ℕ → ℕ → Bool)
    (hprev : ∀ k < n, ∀ S : Finset ℕ, S ⊆ Icc 1 k → no_ap4 S → S.card ≤ r4B k)
    (Hstubs : ∀ I U, stubs I U = true → ∀ A, Compat n I U A → no_ap4 A →
      r4B n + 1 ≤ A.card → (if n % 2 = 0 then (r4B n + 1 + 1) / 2 else (r4B n + 1) / 2) ≤ (A.filter (fun x => x ≤ n / 2)).card → False)
    (hcert : (runCert n n (r4B n + 1) (n / 2)
      (if n % 2 = 0 then (r4B n + 1 + 1) / 2 else (r4B n + 1) / 2)
      false stubs 200 ⟨0, 0, blks⟩ ((1 <<< 0) ||| (1 <<< (n - 1)))
      (fullMask n ^^^ ((1 <<< 0) ||| (1 <<< (n - 1))))).isSome = true) :
    ∀ A : Finset ℕ, A ⊆ Icc 1 n → no_ap4 A → A.card ≤ r4B n := by
  intro A hsub hfree
  by_contra hgt
  have hcard : r4B n + 1 ≤ A.card := by omega
  rcases Option.isSome_iff_exists.mp hcert with ⟨rest, hcertEq⟩
  have hhalf_sum := revN_left_card hsub
  have hrev_card := revN_card hsub
  have h1 := r4B_succ_flat_iff (by omega) hflat A hprev hsub hfree hcard
  have hrev_sub := revN_subset hsub
  have hrev_free := revN_no_ap4 hsub hfree
  have hrev_1 := r4B_succ_flat_iff (by omega) hflat (revN n A) hprev hrev_sub hrev_free (by omega)
  by_cases hL : (if n % 2 = 0 then (r4B n + 1 + 1) / 2 else (r4B n + 1) / 2) ≤
      (A.filter (fun x => x ≤ n / 2)).card
  · have hf := runCert_sound (by omega) (Nat.div_le_self n 2) hprev
      (fun I U hs B hB hBf hBc hBL => by simp only [Bool.false_eq_true, ↓reduceIte]; exact Hstubs I U hs B hB hBf hBc hBL)
      200 ⟨0, 0, blks⟩ _ _ rest hcertEq A (compat_root_ends (by omega) (by omega) hsub h1.1 h1.2)
      hfree hcard hL
    simp at hf
  · have hLr : (if n % 2 = 0 then (r4B n + 1 + 1) / 2 else (r4B n + 1) / 2) ≤
        ((revN n A).filter (fun x => x ≤ n / 2)).card := by
      split at hhalf_sum <;> split at hL <;> simp_all <;> omega
    have hf := runCert_sound (by omega) (Nat.div_le_self n 2) hprev
      (fun I U hs B hB hBf hBc hBL => by simp only [Bool.false_eq_true, ↓reduceIte]; exact Hstubs I U hs B hB hBf hBc hBL)
      200 ⟨0, 0, blks⟩ _ _ rest hcertEq (revN n A)
      (compat_root_ends (by omega) (by omega) hrev_sub hrev_1.1 hrev_1.2)
      hrev_free (by omega) hLr
    simp at hf

/- Section 5: Part B (`A = S1` and `A = S0`) -/

def s1Wits : List (ℕ × ℕ) :=
  [(43, 1), (41, 2), (36, 4), (10, 13), (8, 14), (6, 15), (28, 8), (8, 15), (27, 9),
   (13, 14), (17, 13), (6, 17), (13, 15), (11, 16), (3, 19), (10, 17), (11, 17), (3, 20),
   (7, 19), (2, 21), (1, 22)]

lemma s1Wits_kill : ∀ y ∈ Icc 46 67, y ≠ 66 →
    ∃ w ∈ s1Wits, w.1 + 3 * w.2 = y ∧ 0 < w.2 ∧
      w.1 ∈ S1Finset ∧ w.1 + w.2 ∈ S1Finset ∧ w.1 + 2 * w.2 ∈ S1Finset := by
  decide

lemma case_S1 (hR4_16 : ∀ S : Finset ℕ, S ⊆ Icc 1 16 → no_ap4 S → S.card ≤ r4B 16)
    (hR4_7 : ∀ S : Finset ℕ, S ⊆ Icc 1 7 → no_ap4 S → S.card ≤ r4B 7)
    {T : Finset ℕ} (hTfree : no_ap4 T) (hA : T.filter (fun x => x ≤ 45) = S1Finset)
    (B : Finset ℕ) (hBeq : B = T.filter (fun x => ¬ x ≤ 45)) (hBsub : B ⊆ Icc 46 90) :
    B.card ≤ 16 := by
  have hAB : ∀ x ∈ S1Finset, x ∈ T := by
    intro x hx; rw [← hA] at hx; exact (mem_filter.mp hx).1
  have hBmem : ∀ x ∈ B, x ∈ T := by
    intro x hx; rw [hBeq] at hx; exact (mem_filter.mp hx).1
  have hno_low : ∀ y ∈ B, y ≤ 67 → y = 66 := by
    intro y hyB hy67
    by_contra hne
    have hy46 := (mem_Icc.mp (hBsub hyB)).1
    rcases s1Wits_kill y (mem_Icc.mpr ⟨hy46, hy67⟩) hne with ⟨⟨a, d⟩, _, rfl, hd, h0, h1, h2⟩
    exact hTfree a d hd ⟨hAB _ h0, hAB _ h1, hAB _ h2, hBmem _ hyB⟩
  have hsubB : B ⊆ ({66} : Finset ℕ) ∪ (B.filter (fun x => 68 ≤ x ∧ x ≤ 83)) ∪
      (B.filter (fun x => 84 ≤ x)) := by
    intro y hy
    have hyb := mem_Icc.mp (hBsub hy)
    simp only [mem_union, mem_singleton, mem_filter]
    by_cases h67 : y ≤ 67
    · left; left; exact hno_low y hy h67
    · by_cases h83 : y ≤ 83
      · left; right; exact ⟨hy, by omega, h83⟩
      · right; exact ⟨hy, by omega⟩
  have hBfree : no_ap4 B := no_ap4_subset (by rw [hBeq]; exact filter_subset _ _) hTfree
  let B1 := (B.filter (fun x => 68 ≤ x ∧ x ≤ 83)).image (fun x => x - 67)
  have hB1c : (B.filter (fun x => 68 ≤ x ∧ x ≤ 83)).card = B1.card := by
    symm; apply Finset.card_image_of_injOn
    intro x hx y hy hxy
    have hxf := (mem_filter.mp hx).2.1
    have hyf := (mem_filter.mp hy).2.1
    dsimp only at hxy; omega
  have hB1sub : B1 ⊆ Icc 1 16 := by
    intro z hz
    rw [mem_image] at hz
    rcases hz with ⟨x, hx, rfl⟩
    have hxf := (mem_filter.mp hx).2
    exact mem_Icc.mpr ⟨by omega, by omega⟩
  have hB1free : no_ap4 B1 := by
    have : B1 = ((B.filter (fun x => x ≤ 83)).filter (fun x => 67 < x)).image (fun x => x - 67) := by
      ext z; simp only [B1, mem_image, mem_filter]; constructor
      · rintro ⟨x, ⟨hx, h68, h83⟩, rfl⟩; exact ⟨x, ⟨⟨hx, h83⟩, by omega⟩, rfl⟩
      · rintro ⟨x, ⟨⟨hx, h83⟩, h67⟩, rfl⟩; exact ⟨x, ⟨hx, by omega, h83⟩, rfl⟩
    rw [this]
    exact no_ap4_shift_down (no_ap4_subset (filter_subset _ _) hBfree) 67
  have hle10 := hR4_16 B1 hB1sub hB1free
  have hr16 : r4B 16 = 10 := by decide
  rw [hr16] at hle10
  let B2 := (B.filter (fun x => 84 ≤ x)).image (fun x => x - 83)
  have hB2c : (B.filter (fun x => 84 ≤ x)).card = B2.card := by
    symm; apply Finset.card_image_of_injOn
    intro x hx y hy hxy
    have hxf := (mem_filter.mp hx).2
    have hyf := (mem_filter.mp hy).2
    dsimp only at hxy; omega
  have hB2sub : B2 ⊆ Icc 1 7 := by
    intro z hz
    rw [mem_image] at hz
    rcases hz with ⟨x, hx, rfl⟩
    have hxf := (mem_filter.mp hx).2
    have hxb := mem_Icc.mp (hBsub (mem_filter.mp hx).1)
    exact mem_Icc.mpr ⟨by omega, by omega⟩
  have hB2free : no_ap4 B2 := by
    have : B2 = (B.filter (fun x => 83 < x)).image (fun x => x - 83) := by
      ext z; simp only [B2, mem_image, mem_filter]; constructor
      · rintro ⟨x, ⟨hx, h84⟩, rfl⟩; exact ⟨x, ⟨hx, by omega⟩, rfl⟩
      · rintro ⟨x, ⟨hx, h83⟩, rfl⟩; exact ⟨x, ⟨hx, by omega⟩, rfl⟩
    rw [this]
    exact no_ap4_shift_down hBfree 83
  have hle5 := hR4_7 B2 hB2sub hB2free
  have hr7 : r4B 7 = 5 := by decide
  rw [hr7] at hle5
  have htot := Finset.card_le_card hsubB
  have hu1 := Finset.card_union_le (({66} : Finset ℕ) ∪ B.filter (fun x => 68 ≤ x ∧ x ≤ 83))
    (B.filter (fun x => 84 ≤ x))
  have hu2 := Finset.card_union_le ({66} : Finset ℕ) (B.filter (fun x => 68 ≤ x ∧ x ≤ 83))
  simp only [card_singleton] at hu2
  omega

def s0Wits : List (ℕ × ℕ) :=
  [(43, 1), (35, 4), (36, 4), (19, 10), (35, 5), (33, 6), (10, 14), (23, 10), (25, 10),
   (8, 16), (6, 17), (1, 19), (5, 19), (6, 19), (5, 20), (3, 21), (1, 22)]

lemma s0Wits_kill : ∀ y ∈ Icc 46 67, y ∉ ({54, 59, 60, 61, 64} : Finset ℕ) →
    ∃ w ∈ s0Wits, w.1 + 3 * w.2 = y ∧ 0 < w.2 ∧
      w.1 ∈ S0Finset ∧ w.1 + w.2 ∈ S0Finset ∧ w.1 + 2 * w.2 ∈ S0Finset := by
  decide

lemma S0Mask_spec : ∀ x, (1 ≤ x ∧ x ≤ 45 ∧ S0Mask.testBit (x - 1) = true) ↔ x ∈ S0Finset := by
  intro x
  constructor
  · rintro ⟨h1, h45, htb⟩
    revert x h1 h45 htb
    decide
  · intro hx
    revert x hx
    decide

def inSP (pm x : ℕ) : Bool :=
  (1 ≤ x && x ≤ 45 && S0Mask.testBit (x - 1)) ||
  (x == 54 && pm.testBit 0) || (x == 59 && pm.testBit 1) ||
  (x == 60 && pm.testBit 2) || (x == 61 && pm.testBit 3) ||
  (x == 64 && pm.testBit 4)

def isKilled68 (pm y : ℕ) : Bool :=
  (List.range 30).any (fun d =>
    1 ≤ d && 3 * d < y && inSP pm (y - 3 * d) && inSP pm (y - 2 * d) && inSP pm (y - d))

def availMask68 (pm : ℕ) : ℕ :=
  (List.range 23).foldl (fun m j => if isKilled68 pm (68 + j) then m else m ||| (1 <<< j)) 0

lemma availMask68_spec : ∀ pm < 32, ∀ j < 23, (availMask68 pm).testBit j = !isKilled68 pm (68 + j) := by
  decide

def bestCutAux (mask i : ℕ) : ℕ → ℕ → ℕ → List ℕ → ℕ
  | _, _, best, [] => best
  | L, c, best, d :: ds =>
    if i < L then best else
    let c' := c + (if mask.testBit (i - L) then 1 else 0)
    let best' := if 4 ≤ L then Nat.min best (d + Nat.min c' (r4B L)) else best
    bestCutAux mask i (L + 1) c' best' ds

def dp23Rev (mask : ℕ) : ℕ → List ℕ
  | 0 => [0]
  | i + 1 =>
    let prev := dp23Rev mask i
    let opt0 := prev.getD 0 0 + (if mask.testBit i then 1 else 0)
    bestCutAux mask (i + 1) 1 0 opt0 prev :: prev

def pmCard (pm : ℕ) : ℕ :=
  (if pm.testBit 0 then 1 else 0) + (if pm.testBit 1 then 1 else 0) +
  (if pm.testBit 2 then 1 else 0) + (if pm.testBit 3 then 1 else 0) +
  (if pm.testBit 4 then 1 else 0)

def checkS0DP : Bool :=
  (List.range 32).all (fun pm =>
    if pm == 27 then true
    else pmCard pm + (dp23Rev (availMask68 pm) 23).getD 0 0 ≤ 16)

set_option maxRecDepth 4096 in
lemma checkS0DP_ok : checkS0DP = true := by
  decide

lemma check27_ok : (availMask68 27 ^^^ (1 <<< 0)).testBit 0 = false ∧
    popcnt45 (availMask68 27 ^^^ (1 <<< 0)) ≤ 12 ∧
    popcnt45 (availMask68 27 ^^^ (1 <<< 7)) ≤ 12 := by
  decide

lemma dp23Rev_length (mask i : ℕ) : (dp23Rev mask i).length = i + 1 := by
  induction i with
  | zero => rfl
  | succ i ih => simp [dp23Rev, ih]

lemma count_ge_of_bestCutAux (hR4_23 : ∀ L ≤ 23, ∀ S : Finset ℕ, S ⊆ Icc 1 L → no_ap4 S → S.card ≤ r4B L)
    (mask : ℕ) (Q : Finset ℕ) (hQsub : Q ⊆ Icc 1 23) (hQfree : no_ap4 Q)
    (hQmask : ∀ x ∈ Q, mask.testBit (x - 1) = true) :
    ∀ i ≤ 23, ∀ k ≤ i, (Q.filter (fun x => x ≤ k)).card ≤ (dp23Rev mask i).getD (i - k) 0 := by
  intro i hi
  induction i with
  | zero =>
    intro k hk
    have hk0 : k = 0 := by omega
    subst hk0
    have h0 : Q.filter (fun x => x ≤ 0) = ∅ := by
      ext x; simp only [mem_filter, notMem_empty, iff_false]; rintro ⟨hx, hle⟩
      have := (mem_Icc.mp (hQsub hx)).1; omega
    rw [h0]; simp [dp23Rev]
  | succ i ih =>
    intro k hk
    have hprev_ih := fun k' (hk' : k' ≤ i) => ih (by omega) k' hk'
    by_cases hki : k ≤ i
    · have hsubeq : i + 1 - k = (i - k) + 1 := by omega
      dsimp only [dp23Rev]
      rw [hsubeq]
      exact hprev_ih k hki
    · have hkeq : k = i + 1 := by omega
      subst hkeq
      rw [Nat.sub_self]
      dsimp only [dp23Rev, List.getD, List.getElem?_cons_zero, Option.getD_some]
      set prev := dp23Rev mask i
      set opt0 := prev.getD 0 0 + (if mask.testBit i then 1 else 0)
      have hlen : prev.length = i + 1 := dp23Rev_length mask i
      have h0 : (Q.filter (fun x => x ≤ i + 1)).card ≤ opt0 := by
        have hpart : Q.filter (fun x => x ≤ i + 1) ⊆ Q.filter (fun x => x ≤ i) ∪
            (if mask.testBit i then {i + 1} else ∅) := by
          intro x hx
          rw [mem_filter] at hx
          by_cases hxi : x ≤ i
          · exact mem_union_left _ (mem_filter.mpr ⟨hx.1, hxi⟩)
          · have hxeq : x = i + 1 := by omega
            have hm := hQmask x hx.1
            rw [hxeq, Nat.add_sub_cancel] at hm
            simp only [hm, ↓reduceIte, mem_union, mem_singleton]
            right; exact hxeq
        have hpi := hprev_ih i le_rfl
        rw [Nat.sub_self] at hpi
        have hc1 := Finset.card_le_card hpart
        have hc2 := Finset.card_union_le (Q.filter (fun x => x ≤ i))
          (if mask.testBit i then {i + 1} else ∅)
        by_cases hbit : mask.testBit i = true
        · simp only [opt0, hbit, ↓reduceIte, card_singleton] at hc1 hc2 ⊢; omega
        · simp only [opt0, hbit, Bool.false_eq_true, ↓reduceIte, union_empty, card_empty, add_zero] at hc1 hc2 ⊢; omega
      have hinv : ∀ (ds : List ℕ) (L c best : ℕ),
          1 ≤ L → L + ds.length = i + 2 →
          (∀ j < ds.length, ds.getD j 0 = prev.getD (L - 1 + j) 0) →
          (Q.filter (fun x => i + 1 - (L - 1) < x ∧ x ≤ i + 1)).card ≤ c →
          (Q.filter (fun x => x ≤ i + 1)).card ≤ best →
          (Q.filter (fun x => x ≤ i + 1)).card ≤ bestCutAux mask (i + 1) L c best ds := by
        intro ds
        induction ds with
        | nil =>
          intro L c best _ _ _ _ hbest
          unfold bestCutAux; exact hbest
        | cons d ds' ih_ds =>
          intro L c best hL1 hLlen hslice hc_le hbest
          unfold bestCutAux
          have hiL : ¬ (i + 1 < L) := by
            simp only [List.length_cons] at hLlen; omega
          simp only [hiL, ↓reduceIte]
          set c' := c + (if mask.testBit (i + 1 - L) then 1 else 0)
          set best' := if 4 ≤ L then Nat.min best (d + Nat.min c' (r4B L)) else best
          have hc' : (Q.filter (fun x => i + 1 - L < x ∧ x ≤ i + 1)).card ≤ c' := by
            have hsubf : Q.filter (fun x => i + 1 - L < x ∧ x ≤ i + 1) ⊆
                Q.filter (fun x => i + 1 - (L - 1) < x ∧ x ≤ i + 1) ∪
                (if mask.testBit (i + 1 - L) then {i + 1 - L + 1} else ∅) := by
              intro x hx
              rw [mem_filter] at hx
              by_cases hbig : i + 1 - (L - 1) < x
              · exact mem_union_left _ (mem_filter.mpr ⟨hx.1, hbig, hx.2.2⟩)
              · have hxeq : x = i + 1 - L + 1 := by omega
                have hbit : mask.testBit (i + 1 - L) = true := by
                  have hm := hQmask x hx.1
                  rwa [hxeq, Nat.add_sub_cancel] at hm
                simp only [hbit, ↓reduceIte, mem_union, mem_singleton]
                right; exact hxeq
            have h1 := Finset.card_le_card hsubf
            have h2 := Finset.card_union_le
              (Q.filter (fun x => i + 1 - (L - 1) < x ∧ x ≤ i + 1))
              (if mask.testBit (i + 1 - L) then {i + 1 - L + 1} else ∅)
            by_cases hbit : mask.testBit (i + 1 - L) = true
            · simp only [c', hbit, ↓reduceIte, card_singleton] at h1 h2 ⊢; omega
            · simp only [c', hbit, Bool.false_eq_true, ↓reduceIte, union_empty, card_empty, add_zero] at h1 h2 ⊢; omega
          have hbest' : (Q.filter (fun x => x ≤ i + 1)).card ≤ best' := by
            by_cases hL4 : 4 ≤ L
            · simp only [best', hL4, ↓reduceIte]
              apply Nat.le_min.mpr
              refine ⟨hbest, ?_⟩
              have hd_eq : d = prev.getD (i - (i + 1 - L)) 0 := by
                have hs0 := hslice 0 (by simp only [List.length_cons]; omega)
                simp only [List.getD, List.getElem?_cons_zero, Option.getD_some] at hs0
                rw [hs0]
                congr 2
                omega
              have hdp_le : (Q.filter (fun x => x ≤ i + 1 - L)).card ≤ d := by
                rw [hd_eq]
                exact hprev_ih (i + 1 - L) (by omega)
              have hr4_le : (Q.filter (fun x => i + 1 - L < x ∧ x ≤ i + 1)).card ≤ r4B L := by
                let base := i + 1 - L
                let S := (Q.filter (fun x => base < x ∧ x ≤ i + 1)).image (fun x => x - base)
                have hScard : S.card = (Q.filter (fun x => base < x ∧ x ≤ i + 1)).card := by
                  apply Finset.card_image_of_injOn
                  intro x hx y hy hxy
                  have hxf := (mem_filter.mp hx).2.1
                  have hyf := (mem_filter.mp hy).2.1
                  dsimp only at hxy; omega
                have hSsub : S ⊆ Icc 1 L := by
                  intro z hz
                  rw [mem_image] at hz
                  rcases hz with ⟨x, hx, rfl⟩
                  have hxf := (mem_filter.mp hx).2
                  exact mem_Icc.mpr ⟨by omega, by omega⟩
                have hSfree : no_ap4 S := by
                  have : S = ((Q.filter (fun x => x ≤ i + 1)).filter (fun x => base < x)).image (fun x => x - base) := by
                    ext z; simp only [S, mem_image, mem_filter]; constructor
                    · rintro ⟨x, ⟨hx, hb, hi1⟩, rfl⟩; exact ⟨x, ⟨⟨hx, hi1⟩, hb⟩, rfl⟩
                    · rintro ⟨x, ⟨⟨hx, hi1⟩, hb⟩, rfl⟩; exact ⟨x, ⟨hx, hb, hi1⟩, rfl⟩
                  rw [this]
                  exact no_ap4_shift_down (no_ap4_subset (filter_subset _ _) hQfree) base
                rw [← hScard]
                exact hR4_23 L (by omega) S hSsub hSfree
              have hpart : (Q.filter (fun x => x ≤ i + 1)).card =
                  (Q.filter (fun x => x ≤ i + 1 - L)).card +
                  (Q.filter (fun x => i + 1 - L < x ∧ x ≤ i + 1)).card := by
                have heq : Q.filter (fun x => x ≤ i + 1 - L) =
                    (Q.filter (fun x => x ≤ i + 1)).filter (fun x => x ≤ i + 1 - L) := by
                  ext x; simp only [mem_filter]; constructor
                  · rintro ⟨hx, hxle⟩; exact ⟨⟨hx, by omega⟩, hxle⟩
                  · rintro ⟨⟨hx, _⟩, hxle⟩; exact ⟨hx, hxle⟩
                have heq2 : Q.filter (fun x => i + 1 - L < x ∧ x ≤ i + 1) =
                    (Q.filter (fun x => x ≤ i + 1)).filter (fun x => ¬ x ≤ i + 1 - L) := by
                  ext x; simp only [mem_filter]; constructor
                  · rintro ⟨hx, h1, h2⟩; exact ⟨⟨hx, h2⟩, by omega⟩
                  · rintro ⟨⟨hx, h2⟩, h1⟩; exact ⟨hx, by omega, h2⟩
                rw [heq, heq2, Finset.card_filter_add_card_filter_not]
              exact hpart ▸ Nat.add_le_add hdp_le (Nat.le_min.mpr ⟨by omega, hr4_le⟩)
            · simp only [best', hL4, ↓reduceIte]
              exact hbest
          apply ih_ds (L + 1) c' best' (by omega)
          · simp only [List.length_cons] at hLlen; omega
          · intro j hj
            have hsj := hslice (j + 1) (by simp only [List.length_cons]; omega)
            simp only [List.getD, List.getElem?_cons_succ] at hsj ⊢
            rw [hsj]
            congr 2
            omega
          · simp only [show L + 1 - 1 = L by omega]; exact hc'
          · exact hbest'
      have h0c : (Q.filter (fun x => i + 1 - (1 - 1) < x ∧ x ≤ i + 1)).card ≤ 0 := by
        have heq0 : Q.filter (fun x => i + 1 - (1 - 1) < x ∧ x ≤ i + 1) = ∅ := by
          ext x; simp only [mem_filter, notMem_empty, iff_false]; omega
        rw [heq0, card_empty]
      exact hinv prev 1 0 opt0 le_rfl (by omega) (fun j _ => by simp only [Nat.sub_self, Nat.zero_add]) h0c h0

lemma case_S0 (hR4_23 : ∀ L ≤ 23, ∀ S : Finset ℕ, S ⊆ Icc 1 L → no_ap4 S → S.card ≤ r4B L)
    {T : Finset ℕ} (hTfree : no_ap4 T) (hA : T.filter (fun x => x ≤ 45) = S0Finset)
    (B : Finset ℕ) (hBeq : B = T.filter (fun x => ¬ x ≤ 45)) (hBsub : B ⊆ Icc 46 90) :
    B.card ≤ 16 := by
  have hAB : ∀ x ∈ S0Finset, x ∈ T := by
    intro x hx; rw [← hA] at hx; exact (mem_filter.mp hx).1
  have hBmem : ∀ x ∈ B, x ∈ T := by
    intro x hx; rw [hBeq] at hx; exact (mem_filter.mp hx).1
  have hno_low : ∀ y ∈ B, y ≤ 67 → y ∈ ({54, 59, 60, 61, 64} : Finset ℕ) := by
    intro y hyB hy67
    by_contra hnot
    have hy46 := (mem_Icc.mp (hBsub hyB)).1
    rcases s0Wits_kill y (mem_Icc.mpr ⟨hy46, hy67⟩) hnot with ⟨⟨a, d⟩, _, rfl, hd, h0, h1, h2⟩
    exact hTfree a d hd ⟨hAB _ h0, hAB _ h1, hAB _ h2, hBmem _ hyB⟩
  let pm : ℕ :=
    (if 54 ∈ B then 1 else 0) + (if 59 ∈ B then 2 else 0) +
    (if 60 ∈ B then 4 else 0) + (if 61 ∈ B then 8 else 0) +
    (if 64 ∈ B then 16 else 0)
  have hpm_lt : pm < 32 := by
    dsimp [pm]; split <;> split <;> split <;> split <;> split <;> omega
  have hpm_bits : (pm.testBit 0 = decide (54 ∈ B)) ∧ (pm.testBit 1 = decide (59 ∈ B)) ∧
      (pm.testBit 2 = decide (60 ∈ B)) ∧ (pm.testBit 3 = decide (61 ∈ B)) ∧
      (pm.testBit 4 = decide (64 ∈ B)) := by
    dsimp [pm]
    by_cases h0 : 54 ∈ B <;> by_cases h1 : 59 ∈ B <;> by_cases h2 : 60 ∈ B <;>
      by_cases h3 : 61 ∈ B <;> by_cases h4 : 64 ∈ B <;>
      simp [h0, h1, h2, h3, h4] <;> decide
  have hinSP : ∀ x, inSP pm x = true → x ∈ T := by
    intro x hx
    unfold inSP at hx
    simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq, and_assoc] at hx
    rcases hx with (((((⟨h1, h45, htb⟩ | ⟨rfl, hb0⟩) | ⟨rfl, hb1⟩) | ⟨rfl, hb2⟩) | ⟨rfl, hb3⟩) | ⟨rfl, hb4⟩)
    · exact hAB x ((S0Mask_spec x).mp ⟨h1, h45, htb⟩)
    · rw [hpm_bits.1] at hb0; exact hBmem 54 (of_decide_eq_true hb0)
    · rw [hpm_bits.2.1] at hb1; exact hBmem 59 (of_decide_eq_true hb1)
    · rw [hpm_bits.2.2.1] at hb2; exact hBmem 60 (of_decide_eq_true hb2)
    · rw [hpm_bits.2.2.2.1] at hb3; exact hBmem 61 (of_decide_eq_true hb3)
    · rw [hpm_bits.2.2.2.2] at hb4; exact hBmem 64 (of_decide_eq_true hb4)
  let P := B.filter (fun x => x ≤ 67)
  let Q := B.filter (fun x => 68 ≤ x)
  have hBpart : B.card = P.card + Q.card := by
    have h1 : Q = B.filter (fun x => ¬ x ≤ 67) := by
      ext x; simp only [Q, mem_filter]; constructor
      · rintro ⟨hx, h68⟩; exact ⟨hx, by omega⟩
      · rintro ⟨hx, hn⟩; exact ⟨hx, by omega⟩
    rw [h1]
    exact (Finset.card_filter_add_card_filter_not (s := B) (fun x => x ≤ 67)).symm
  have hPcard : P.card ≤ pmCard pm := by
    have hsubP : P ⊆ (if 54 ∈ B then {54} else ∅) ∪ (if 59 ∈ B then {59} else ∅) ∪
        (if 60 ∈ B then {60} else ∅) ∪ (if 61 ∈ B then {61} else ∅) ∪
        (if 64 ∈ B then {64} else ∅) := by
      intro y hy
      rw [mem_filter] at hy
      have hin5 := hno_low y hy.1 hy.2
      simp only [mem_insert, mem_singleton] at hin5
      rcases hin5 with rfl | rfl | rfl | rfl | rfl <;> simp [hy.1]
    unfold pmCard
    rw [hpm_bits.1, hpm_bits.2.1, hpm_bits.2.2.1, hpm_bits.2.2.2.1, hpm_bits.2.2.2.2]
    have hc := Finset.card_le_card hsubP
    have u1 := Finset.card_union_le
      ((if 54 ∈ B then {54} else ∅) ∪ (if 59 ∈ B then {59} else ∅) ∪
       (if 60 ∈ B then {60} else ∅) ∪ (if 61 ∈ B then {61} else ∅))
      (if 64 ∈ B then {64} else ∅)
    have u2 := Finset.card_union_le
      ((if 54 ∈ B then {54} else ∅) ∪ (if 59 ∈ B then {59} else ∅) ∪ (if 60 ∈ B then {60} else ∅))
      (if 61 ∈ B then {61} else ∅)
    have u3 := Finset.card_union_le
      ((if 54 ∈ B then {54} else ∅) ∪ (if 59 ∈ B then {59} else ∅))
      (if 60 ∈ B then {60} else ∅)
    have u4 := Finset.card_union_le (if 54 ∈ B then {54} else ∅) (if 59 ∈ B then {59} else ∅)
    by_cases h0 : 54 ∈ B <;> by_cases h1 : 59 ∈ B <;> by_cases h2 : 60 ∈ B <;>
      by_cases h3 : 61 ∈ B <;> by_cases h4 : 64 ∈ B <;>
      simp [h0, h1, h2, h3, h4] at hc u1 u2 u3 u4 ⊢ <;> omega
  let Q' := Q.image (fun x => x - 67)
  have hQcard : Q.card = Q'.card := by
    symm; apply Finset.card_image_of_injOn
    intro x hx y hy hxy
    have hxf := (mem_filter.mp hx).2
    have hyf := (mem_filter.mp hy).2
    dsimp only at hxy; omega
  have hQ'sub : Q' ⊆ Icc 1 23 := by
    intro z hz
    rw [mem_image] at hz
    rcases hz with ⟨x, hx, rfl⟩
    have hxf := mem_filter.mp hx
    have hxb := mem_Icc.mp (hBsub hxf.1)
    exact mem_Icc.mpr ⟨by omega, by omega⟩
  have hQ'free : no_ap4 Q' := by
    have hBfree : no_ap4 B := no_ap4_subset (B := B) (A := T) (by rw [hBeq]; exact filter_subset _ _) hTfree
    have : Q' = (B.filter (fun x => 67 < x)).image (fun x => x - 67) := by
      ext z; simp only [Q', Q, mem_image, mem_filter]; constructor
      · rintro ⟨x, ⟨hx, h68⟩, rfl⟩; exact ⟨x, ⟨hx, by omega⟩, rfl⟩
      · rintro ⟨x, ⟨hx, h67⟩, rfl⟩; exact ⟨x, ⟨hx, by omega⟩, rfl⟩
    rw [this]
    exact no_ap4_shift_down hBfree 67
  have hQ'mask : ∀ z ∈ Q', (availMask68 pm).testBit (z - 1) = true := by
    intro z hz
    have hzb := mem_Icc.mp (hQ'sub hz)
    rw [availMask68_spec pm hpm_lt (z - 1) (by omega)]
    rw [Bool.not_eq_true']
    by_contra hkill
    rw [Bool.not_eq_false] at hkill
    unfold isKilled68 at hkill
    rw [List.any_eq_true] at hkill
    rcases hkill with ⟨d, _, hdcond⟩
    simp only [Bool.and_eq_true, decide_eq_true_eq, and_assoc] at hdcond
    rcases hdcond with ⟨hd1, hd3, hs3, hs2, hs1⟩
    rw [mem_image] at hz
    rcases hz with ⟨x, hx, rfl⟩
    have hxf := mem_filter.mp hx
    have hxe : 68 + (x - 67 - 1) = x := by omega
    rw [hxe] at hd3 hs3 hs2 hs1
    exact hTfree (x - 3 * d) d hd1 ⟨hinSP _ hs3,
      by rw [show x - 3 * d + d = x - 2 * d by omega]; exact hinSP _ hs2,
      by rw [show x - 3 * d + 2 * d = x - d by omega]; exact hinSP _ hs1,
      by rw [show x - 3 * d + 3 * d = x by omega]; exact hBmem x hxf.1⟩
  by_cases h27 : pm = 27
  · have hpm27 : pmCard 27 = 4 := by decide
    have hpmCard27 : pmCard pm = 4 := by rw [h27, hpm27]
    have h54 : 54 ∈ B := by
      have : (27 : ℕ).testBit 0 = true := by decide
      rw [← h27, hpm_bits.1] at this; exact of_decide_eq_true this
    have h61 : 61 ∈ B := by
      have : (27 : ℕ).testBit 3 = true := by decide
      rw [← h27, hpm_bits.2.2.2.1] at this; exact of_decide_eq_true this
    have hpair : ¬ (68 ∈ B ∧ 75 ∈ B) := by
      rintro ⟨h68, h75⟩
      exact hTfree 54 7 (by decide) ⟨hBmem _ h54, hBmem _ h61, hBmem _ h68, hBmem _ h75⟩
    have hQle12 : Q'.card ≤ 12 := by
      have hsub1 : ∀ (m : ℕ), (∀ z ∈ Q', m.testBit (z - 1) = true) →
          Q'.card ≤ popMask 23 m := by
        intro m hm
        have hin := Finset.card_le_card (s := Q') (t := ((Finset.range 23).filter (fun j => m.testBit j = true)).image (fun j => j + 1)) ?_
        · have himg : (((Finset.range 23).filter (fun j => m.testBit j = true)).image (fun j => j + 1)).card =
              popMask 23 m := by
            unfold popMask
            apply Finset.card_image_of_injOn
            intro a _ b _ h; exact Nat.add_right_cancel h
          omega
        · intro z hz
          have hzb := mem_Icc.mp (hQ'sub hz)
          exact mem_image.mpr ⟨z - 1, mem_filter.mpr ⟨mem_range.mpr (by omega), hm z hz⟩, by omega⟩
      have hc27 := check27_ok
      by_cases h68 : 68 ∈ B
      · have h75 : 75 ∉ B := fun h => hpair ⟨h68, h⟩
        have h8not : 8 ∉ Q' := by
          intro h8
          rw [mem_image] at h8
          rcases h8 with ⟨x, hx, hx8⟩
          have hxf := (mem_filter.mp hx).1
          exact h75 (by rwa [show x = 75 by have := (mem_filter.mp hx).2; omega] at hxf)
        let m := availMask68 27 ^^^ (1 <<< 7)
        have hm_le : popcnt45 m = popMask 23 m :=
          popcnt45_eq (n := 23) (by decide) (by dsimp [m]; decide)
        have hm_sub : ∀ z ∈ Q', m.testBit (z - 1) = true := by
          intro z hz
          have hzm := h27 ▸ hQ'mask z hz
          have hzne : z ≠ 8 := fun heq => h8not (heq ▸ hz)
          dsimp [m]
          rw [Nat.testBit_xor, hzm]
          have h128 : ∀ k < 23, k ≠ 7 → Nat.testBit (1 <<< 7) k = false := by decide
          have hzb := mem_Icc.mp (hQ'sub hz)
          have hb : Nat.testBit (1 <<< 7) (z - 1) = false := h128 (z - 1) (by omega) (by omega)
          change (true ^^ Nat.testBit (1 <<< 7) (z - 1)) = true
          rw [hb]; rfl
        have hqpop := hsub1 m hm_sub
        have hpop12 : popMask 23 m ≤ 12 := by rw [← hm_le]; exact hc27.2.2
        omega
      · have h1not : 1 ∉ Q' := by
          intro h1
          rw [mem_image] at h1
          rcases h1 with ⟨x, hx, hx1⟩
          have hxf := (mem_filter.mp hx).1
          exact h68 (by rwa [show x = 68 by have := (mem_filter.mp hx).2; omega] at hxf)
        let m := availMask68 27 ^^^ (1 <<< 0)
        have hm_le : popcnt45 m = popMask 23 m :=
          popcnt45_eq (n := 23) (by decide) (by dsimp [m]; decide)
        have hm_sub : ∀ z ∈ Q', m.testBit (z - 1) = true := by
          intro z hz
          have hzm := h27 ▸ hQ'mask z hz
          have hzne : z ≠ 1 := fun heq => h1not (heq ▸ hz)
          dsimp [m]
          rw [Nat.testBit_xor, hzm]
          have h1 : ∀ k < 23, k ≠ 0 → Nat.testBit (1 <<< 0) k = false := by decide
          have hzb := mem_Icc.mp (hQ'sub hz)
          have hb : Nat.testBit (1 <<< 0) (z - 1) = false := h1 (z - 1) (by omega) (by omega)
          change (true ^^ Nat.testBit (1 <<< 0) (z - 1)) = true
          rw [hb]; rfl
        have hqpop := hsub1 m hm_sub
        have hpop12 : popMask 23 m ≤ 12 := by rw [← hm_le]; exact hc27.2.1
        omega
    omega
  · have hdp_sum : pmCard pm + (dp23Rev (availMask68 pm) 23).getD 0 0 ≤ 16 := by
      have hok := checkS0DP_ok
      unfold checkS0DP at hok
      rw [List.all_eq_true] at hok
      have hpm := hok pm (List.mem_range.mpr hpm_lt)
      simp only [beq_iff_eq, h27, ↓reduceIte, decide_eq_true_eq] at hpm
      exact hpm
    have hQdp := count_ge_of_bestCutAux hR4_23 (availMask68 pm) Q' hQ'sub hQ'free hQ'mask 23 le_rfl 23 le_rfl
    have hflt : Q'.filter (fun x => x ≤ 23) = Q' := by
      ext x; simp only [mem_filter, and_iff_left_iff_imp]
      intro hx; exact (mem_Icc.mp (hQ'sub hx)).2
    rw [hflt, Nat.sub_self] at hQdp
    omega

/- Section 6: Top-level H4 assembly helper -/

def rev90 (T : Finset ℕ) : Finset ℕ := revN 90 T

lemma rev90_card_filter (T : Finset ℕ) (hT : T ⊆ Icc 1 90) :
    ((rev90 T).filter (fun i => i ≤ 45)).card = (T.filter (fun i => ¬ i ≤ 45)).card ∧
    ((rev90 T).filter (fun i => ¬ i ≤ 45)).card = (T.filter (fun i => i ≤ 45)).card := by
  constructor
  · apply Finset.card_bij (fun x _ => 91 - x)
    · intro x hx
      rw [mem_filter, rev90, revN, mem_image] at hx
      rcases hx with ⟨⟨y, hy, rfl⟩, hle⟩
      have hyb := mem_Icc.mp (hT hy)
      rw [mem_filter]
      exact ⟨by rwa [show 91 - (90 + 1 - y) = y by omega], by omega⟩
    · intro x hx y hy hxy
      rw [mem_filter] at hx hy
      have hx' := mem_Icc.mp (revN_subset hT hx.1)
      have hy' := mem_Icc.mp (revN_subset hT hy.1)
      omega
    · intro y hy
      rw [mem_filter] at hy
      have hyb := mem_Icc.mp (hT hy.1)
      refine ⟨90 + 1 - y, mem_filter.mpr ⟨mem_image.mpr ⟨y, hy.1, rfl⟩, by omega⟩, by omega⟩
  · apply Finset.card_bij (fun x _ => 91 - x)
    · intro x hx
      rw [mem_filter, rev90, revN, mem_image] at hx
      rcases hx with ⟨⟨y, hy, rfl⟩, hgt⟩
      have hyb := mem_Icc.mp (hT hy)
      rw [mem_filter]
      exact ⟨by rwa [show 91 - (90 + 1 - y) = y by omega], by omega⟩
    · intro x hx y hy hxy
      rw [mem_filter] at hx hy
      have hx' := mem_Icc.mp (revN_subset hT hx.1)
      have hy' := mem_Icc.mp (revN_subset hT hy.1)
      omega
    · intro y hy
      rw [mem_filter] at hy
      have hyb := mem_Icc.mp (hT hy.1)
      refine ⟨90 + 1 - y, mem_filter.mpr ⟨mem_image.mpr ⟨y, hy.1, rfl⟩, by omega⟩, by omega⟩

lemma extremal_45_helper
    (hR4_44 : ∀ S : Finset ℕ, S ⊆ Icc 1 44 → no_ap4 S → S.card ≤ r4B 44)
    (hcert45 : ∀ A : Finset ℕ, A ⊆ Icc 1 45 → no_ap4 A → 24 ≤ A.card →
      12 ≤ (A.filter (fun x => x ≤ 22)).card → A = S1Finset) :
    ∀ A : Finset ℕ, A ⊆ Icc 1 45 → no_ap4 A → 24 ≤ A.card →
      A.card = 24 ∧ (A = S1Finset ∨ A = S0Finset) := by
  intro A hsub hfree hcard
  have h44 := hR4_44
  have hr44 : r4B 44 = 23 := by decide
  have hr45_flat : r4B 44 = r4B 43 := by decide
  have h1n : 1 ∈ A ∧ 45 ∈ A := by
    have hsub' : ∀ S, S ⊆ Icc 1 44 → no_ap4 S → S.card ≤ 23 := fun S hS hSf => hr44 ▸ h44 S hS hSf
    constructor
    · by_contra h1
      let A' := (A.filter (fun x => 1 < x)).image (fun x => x - 1)
      have hA'sub : A' ⊆ Icc 1 44 := by
        intro y hy; rw [mem_image] at hy; rcases hy with ⟨x, hx, rfl⟩
        have hxf := mem_filter.mp hx; have hxb := mem_Icc.mp (hsub hxf.1); exact mem_Icc.mpr ⟨by omega, by omega⟩
      have hA'card : A'.card = A.card := by
        rw [Finset.card_image_of_injOn]
        · congr 1; ext x; simp only [mem_filter, and_iff_left_iff_imp]
          intro hx; have hxb := mem_Icc.mp (hsub hx); by_contra hle; exact h1 (by rwa [show x = 1 by omega] at hx)
        · intro x hx y hy hxy; have := (mem_filter.mp hx).2; have := (mem_filter.mp hy).2; dsimp only at hxy; omega
      have := hsub' A' hA'sub (no_ap4_shift_down hfree 1)
      omega
    · by_contra h45
      have hsub44 : A ⊆ Icc 1 44 := by
        intro x hx; have hxb := mem_Icc.mp (hsub hx); refine mem_Icc.mpr ⟨hxb.1, ?_⟩
        by_contra hgt; exact h45 (by rwa [show x = 45 by omega] at hx)
      have := hsub' A hsub44 hfree
      omega
  have hmax24 : A.card ≤ 24 := by
    have hpart := Finset.card_filter_add_card_filter_not (s := A) (fun x => x ≤ 44)
    have hL : A.filter (fun x => x ≤ 44) ⊆ Icc 1 44 := by
      intro x hx; rw [mem_filter] at hx; exact mem_Icc.mpr ⟨(mem_Icc.mp (hsub hx.1)).1, hx.2⟩
    have hLc := h44 _ hL (no_ap4_subset (filter_subset _ _) hfree)
    have hR : A.filter (fun x => ¬ x ≤ 44) ⊆ {45} := by
      intro x hx; rw [mem_filter] at hx; have := mem_Icc.mp (hsub hx.1); simp only [mem_singleton]; omega
    have hRc := (Finset.card_le_card hR).trans (by simp : ({45} : Finset ℕ).card ≤ 1)
    omega
  have h24 : A.card = 24 := by omega
  refine ⟨h24, ?_⟩
  have hhalf := revN_left_card hsub
  simp only [show (45 : ℕ) % 2 ≠ 0 by decide, show (45 : ℕ) / 2 = 22 by decide, ↓reduceIte] at hhalf
  by_cases hL12 : 12 ≤ (A.filter (fun x => x ≤ 22)).card
  · left; exact hcert45 A hsub hfree hcard hL12
  · right
    have hLr : 12 ≤ ((revN 45 A).filter (fun x => x ≤ 22)).card := by omega
    have hrevEq := hcert45 (revN 45 A) (revN_subset hsub) (revN_no_ap4 hsub hfree)
      (by rw [revN_card hsub]; exact h24.symm.le) hLr
    have hback := congrArg (revN 45) hrevEq
    rwa [revN_revN hsub, revN_45_S1] at hback

lemma solve_H4_from_parts
    (hR4_45 : ∀ k ≤ 44, ∀ S : Finset ℕ, S ⊆ Icc 1 k → no_ap4 S → S.card ≤ r4B k)
    (hcert45 : ∀ A : Finset ℕ, A ⊆ Icc 1 45 → no_ap4 A → 24 ≤ A.card →
      12 ≤ (A.filter (fun x => x ≤ 22)).card → A = S1Finset) :
    OMA.R_Erdos142_erdos_142_variants_lower_R1_H2_R3_H1_R4_H1_R1_H1_R3_H2_R1_H1_R2.H4 := by
  intro T hT hTfree
  dsimp only
  intro h24
  have hno := isAPOfLengthFree_to_no_ap4 hTfree
  set a := (T.filter (fun i => i ≤ 45)).card
  set b := (T.filter (fun i => ¬ i ≤ 45)).card
  have hhalf : ∀ T0 : Finset ℕ, T0 ⊆ Icc 1 90 → no_ap4 T0 →
      24 ≤ (T0.filter (fun i => i ≤ 45)).card →
      (T0.filter (fun i => i ≤ 45)).card = 24 ∧ (T0.filter (fun i => ¬ i ≤ 45)).card ≤ 16 := by
    intro T0 hT0sub hT0free hA24
    let A := T0.filter (fun i => i ≤ 45)
    let B := T0.filter (fun i => ¬ i ≤ 45)
    have hAsub : A ⊆ Icc 1 45 := by
      intro x hx; rw [mem_filter] at hx; exact mem_Icc.mpr ⟨(mem_Icc.mp (hT0sub hx.1)).1, hx.2⟩
    have hBsub : B ⊆ Icc 46 90 := by
      intro x hx; rw [mem_filter] at hx; have := mem_Icc.mp (hT0sub hx.1); exact mem_Icc.mpr ⟨by omega, this.2⟩
    have hAfree : no_ap4 A := no_ap4_subset (filter_subset _ _) hT0free
    obtain ⟨hAeq24, hAor⟩ := extremal_45_helper (hR4_45 44 (by decide)) hcert45 A hAsub hAfree hA24
    refine ⟨hAeq24, ?_⟩
    rcases hAor with hS1 | hS0
    · exact case_S1 (hR4_45 16 (by decide)) (hR4_45 7 (by decide)) hT0free hS1 B rfl hBsub
    · exact case_S0 (fun L hL => hR4_45 L (by omega)) hT0free hS0 B rfl hBsub
  by_cases hab : b ≤ a
  · have hmax : max a b = a := max_eq_left hab
    rw [hmax] at h24 ⊢
    obtain ⟨ha24, hb16⟩ := hhalf T hT hno h24
    rw [min_eq_right (by omega : b ≤ a)]
    exact ⟨ha24, hb16⟩
  · have hba : a ≤ b := by omega
    have hmax : max a b = b := max_eq_right hba
    rw [hmax] at h24
    have hrevCard := rev90_card_filter T hT
    have hrevFree := revN_no_ap4 hT hno
    have hrevSub : rev90 T ⊆ Icc 1 90 := revN_subset hT
    have hA24 : 24 ≤ ((rev90 T).filter (fun i => i ≤ 45)).card := by rw [hrevCard.1]; exact h24
    obtain ⟨hb24, ha16⟩ := hhalf (rev90 T) hrevSub hrevFree hA24
    rw [hrevCard.1] at hb24
    rw [hrevCard.2] at ha16
    rw [max_eq_right (by omega : a ≤ b), min_eq_left (by omega : a ≤ b)]
    exact ⟨hb24, ha16⟩

private abbrev R4B (n : ℕ) : Prop := ∀ S : Finset ℕ, S ⊆ Icc 1 n → no_ap4 S → S.card ≤ r4B n

private lemma extend_r4 (m : ℕ)
    (hprev : ∀ k < m, R4B k) (hm : R4B m) : ∀ k < m + 1, R4B k := by
  intro k hk
  by_cases hkm : k = m
  · subst hkm; exact hm
  · exact hprev k (by omega)

private lemma prove_flat_hex (n I0 U0 : ℕ) (hn4 : 4 ≤ n) (hn44 : n ≤ 44) (hflat : r4B n = r4B (n - 1))
    (hI0 : I0 = (1 <<< 0) ||| (1 <<< (n - 1))) (hU0 : U0 = fullMask n ^^^ I0)
    (blks : List (ℕ × ℕ)) (stubs : ℕ → ℕ → Bool)
    (hprev : ∀ k < n, R4B k)
    (Hstubs : ∀ I U, stubs I U = true → ∀ A, Compat n I U A → no_ap4 A →
      r4B n + 1 ≤ A.card → (if n % 2 = 0 then (r4B n + 1 + 1) / 2 else (r4B n + 1) / 2) ≤ (A.filter (fun x => x ≤ n / 2)).card → False)
    (hcert : (runCert n n (r4B n + 1) (n / 2)
      (if n % 2 = 0 then (r4B n + 1 + 1) / 2 else (r4B n + 1) / 2)
      false stubs 200 ⟨0, 0, blks⟩ I0 U0).isSome = true) :
    R4B n := by
  subst hI0 hU0
  exact prove_flat_by_cert n hn4 hn44 hflat blks stubs hprev Hstubs hcert

private def certBlks_7 : List (Nat × Nat) := [
(9,0x2ebad1330f2081)
]
set_option maxRecDepth 4096 in
set_option maxHeartbeats 1000000 in
private theorem cert_ok_7 : (runCert 7 7 6 3 3 false noStub 200 ⟨0, 0, certBlks_7⟩ 0x41 0x3e).isSome = true := rfl

private def certBlks_11 : List (Nat × Nat) := [
(5,0x7100cb0)
]
set_option maxRecDepth 4096 in
set_option maxHeartbeats 1000000 in
private theorem cert_ok_11 : (runCert 11 11 9 5 4 false noStub 200 ⟨0, 0, certBlks_11⟩ 0x401 0x3fe).isSome = true := rfl

private def certBlks_12 : List (Nat × Nat) := [
(29,0x40b1032c6eb842040f01f31430b4074c06cc3c82101)
]
set_option maxRecDepth 4096 in
set_option maxHeartbeats 1000000 in
private theorem cert_ok_12 : (runCert 12 12 9 6 5 false noStub 200 ⟨0, 0, certBlks_12⟩ 0x801 0x7fe).isSome = true := rfl

private def certBlks_14 : List (Nat × Nat) := [
(53,0xc0b0bae10a105c09d45081d41d00d40cf0104281cc0d30074035034c042840f02751f31440b20c1)
]
set_option maxRecDepth 4096 in
set_option maxHeartbeats 1000000 in
private theorem cert_ok_14 : (runCert 14 14 10 7 5 false noStub 200 ⟨0, 0, certBlks_14⟩ 0x2001 0x1ffe).isSome = true := rfl

private def certBlks_16 : List (Nat × Nat) := [
(67,0xe0b0104c41cf10f5035034c040f11f31440c0cf1033c442c4130104c0bccdd49075035c06c8bd081c50f2081d00cb1176281)
]
set_option maxRecDepth 4096 in
set_option maxHeartbeats 1000000 in
private theorem cert_ok_16 : (runCert 16 16 11 8 6 false noStub 200 ⟨0, 0, certBlks_16⟩ 0x8001 0x7ffe).isSome = true := rfl

private def certBlks_18 : List (Nat × Nat) := [
(154,0x402c0e130306c072c1d00d3010d034c043441b0106c0ed0fd4b1ee1b31f428cd481040f1b872f0233076c0fd8a274185d01d40db01b23351081f31431c5b702f3074c02d01d40db01440750743b2234c0e035c47d8c306c2e10e075c08cc1d703f628bd08105076075036c0cd87144cc60f2081)
]
set_option maxRecDepth 4096 in
set_option maxHeartbeats 1000000 in
private theorem cert_ok_18 : (runCert 18 18 12 9 6 false noStub 200 ⟨0, 0, certBlks_18⟩ 0x20001 0x1fffe).isSome = true := rfl

private def certBlks_20 : List (Nat × Nat) := [
(154,0x482c10130baebae10ec0432dc11d8c2b224bd081c510f136074035c04404d80d80d701101f5136035c0ad07144106c44171b84380df02f4204380df02f32321c44071703b53f6289144cc6075033c47dcd081cc0d31034c6e110174075036c0cd481b2144403d40d40d303772b41731c40b20c1)
]
set_option maxRecDepth 4096 in
set_option maxHeartbeats 1000000 in
private theorem cert_ok_20 : (runCert 20 20 13 10 7 false noStub 200 ⟨0, 0, certBlks_20⟩ 0x80001 0x7fffe).isSome = true := rfl

private def certBlks_22 : List (Nat × Nat) := [
(359,0x140b0484c0e230388c04405d01d70110174c044042303b3174c13d8e24bd0ad03db027534abae110c042adc13d8e2f228dd4923532e2772b63c512ebae110c0ad06d70348d03db04362ccccfd8a205103133c442741901b0034c473c41b0b8443037324447043627418fd4b33520ad041733b81c3406c0e2300b5037c071adc02dc0df0110c0ccced4a248184484142db03b81c4444241d80e302342c73c2d00e300b73f3076037c0fcc6c81d80df03b81c62b63c4171bae2b4037c0bd083b51842841704344f73b81cfd8a275345388c2eb844042703b3272c13d8e3f628dd491100b7075036c0bd0cd4816eb873f01cfc0dccb2481cf0b4075c05173334077c11d88d4c2b43b81c6cc40f2081)
]
set_option maxRecDepth 4096 in
set_option maxHeartbeats 1000000 in
private theorem cert_ok_22 : (runCert 22 22 14 11 7 false noStub 200 ⟨0, 0, certBlks_22⟩ 0x200001 0x1ffffe).isSome = true := rfl

private def certBlks_24 : List (Nat × Nat) := [
(290,0x582c14130486c01d00d31034c441b1b8743010eb704f65783891d1c10d89d06076038c09cd2d93dcd3f52c7108c46cc7d0a335204108c6eb91cc5d04dc3db03f6288114177136036c2e1d0c0ed04df04f638fd8a112078c0ac91dced0b20dd49272c48d4c12ebae1132340f6c10d8b3333f6288132274187cc50c2d01d31173c44509d05dc4d81d30111cc7c82dc2d01e00d702041f1108c6e2f34f72b41c4175350e09486c044c5dc1d40dc0db0177077038037036c2e1d1c0ed4fd8a2f33752471054730b7075037036c0bd08105c49e0bd90144cc60f2081)
]
set_option maxRecDepth 4096 in
set_option maxHeartbeats 1000000 in
private theorem cert_ok_24 : (runCert 24 24 15 12 8 false noStub 200 ⟨0, 0, certBlks_24⟩ 0x800001 0x7ffffe).isSome = true := rfl

private def certBlks_26 : List (Nat × Nat) := [
(562,0x602c16130506c01d00d71035c40d71116077038035c12e0fd50d8b1d02b02331f42861102840f040ac06cf1b874f01d3c072edc16e0f352dcc1d30f6c0cccfd8a3b44362c6bae113177039c0ed12e0b3f6286c8cd44207cc5488073c12230b844ed107b4732dc0fd4b138078077039038c0cd482b41c4584e04d83df0113b472adc074c42704b82cfd8a114138136039036c0cd483751f31444791b4243506c102b040ac2eb92cc6d85dc1df02ced4fd8a116077076038036c11d92dcc1c6baeb84501dc0e703b347630fd8a1c4146cf118bd08488c07480db0112078039c0ac881c74c4140dc0db0180dc9d82e02dc0e00db03842711d3037036c10d861f32342d1e4dd4915223040ac12cc4d82e00db0b874f0114c045301ccb705f840f4f638c1091761360b8c0a4b82d1e4dd49b93cc2dc0e40db047937524bd0cd48145cf1116173077038c0cd42e01dc0e30b84587d40e30114c04570114c18d543cec93dcd2d0d0cd40e305f837524542eb844ed1ccb703f43752452f848c138078077039038c2e112078039c01e00e7053757838dd492f414cd480b4c4cd89e512b41c6cc40f2081)
]
set_option maxRecDepth 4096 in
set_option maxHeartbeats 1000000 in
private theorem cert_ok_26 : (runCert 26 26 16 13 8 false noStub 200 ⟨0, 0, certBlks_26⟩ 0x2000001 0x1fffffe).isSome = true := rfl

private def certBlks_29 : List (Nat × Nat) := [
(57,0x1a0b0683c18170587c1427048bc16cc7d44e42e01e40e80e3037524ad07075074c4bd0cd48146cc40f2081)
]
set_option maxRecDepth 4096 in
set_option maxHeartbeats 1000000 in
private theorem cert_ok_29 : (runCert 29 29 18 14 9 false noStub 200 ⟨0, 0, certBlks_29⟩ 0x10000001 0xffffffe).isSome = true := rfl

private def certBlks_31 : List (Nat × Nat) := [
(241,0x1d0b0685032c1a130683c181f050bc142f048dc14cdbc8bdc4e01dc0e303f54362ccd481d42b02331f453b289d06589c05d01d71174c6e391c0adc1e40eb0639413d8e2f2257cc5d01e80e705794b6275354ecfd8a335206c87cc5743607c142f050bc2eb845ed1ccb701d80b8c12d0f4f6578391d8c2f3375247075c52370b81e41e00e80e704f653757838dd491cbd0cd48589c12370b8e4702b707903ac18e504f638dd492f4335207d14ecfd8a146cc3c82101)
]
set_option maxRecDepth 4096 in
set_option maxHeartbeats 1000000 in
private theorem cert_ok_31 : (runCert 31 31 19 15 9 false noStub 200 ⟨0, 0, certBlks_31⟩ 0x40000001 0x3ffffffe).isSome = true := rfl

private def certBlks_32 : List (Nat × Nat) := [
(600,0x533278c1ce5440438cd8bdc4e70679452d0f4f638c109c4fd8a375241d40db13b43352051f3035c4fd4ad05cc7103685c1a1b0174036c47c8511a1b00f5c447045c8d03e43d81e30b84704588d06e304b64f734fd472162b02331f4284103174036c47cc50d628413058a073c162b010bc4fd4ad0717210310b105c5a1b0bae11c1170f9c11cd6e0f34ed07cc50cacc4d484b731a170686c06d31109c4fd8ab8ed0acccd481f23751440f4250d8657b2da1b010bc442f110cc6ebae119b442ed1d2b705f93ce4f7344606e47e42e81df04764b7315ed0d8b1c61b4173c4dd4910c105c6ebae11c17807803a039c14dd5e0e4763071051b4c4637524bd080b50b4075c44282d711090b5c4dd49233075c46c8bd081cfd8a15823058ac2ebaeb8c5301d8c10d4fdb077a517e106333360ba0b8c19e514b43d3d8e315ecb109c4fd8a375245d01d40db1335205119b4716d118b443adc0bcdcc80e82dc0e701d90b7075039c0bd05205cc1e3137a585cf1173c4466d105b474adc076100705333f60bac1ce544b340f399cccdcbc84e41d705ba351d88d4c1f3035c442f1b8bcd0e0dd49174075c4cd4814fe57075035c4becee151f5136035c4ddd32b41c6cc40f2081),
(359,0x1d0f0685c1a1b058ac162b010cc442f13f52c42b13b53f6287184304171233c44148cf118fd8a2f42182301f31b42450d82040b0107c42d00db11441c3d711720c7cc2cb11d91f91f30f6039038c07647e45d40e40e302f40f21485ba2b43562840b010c102c40db1b96d07e40ec0eb0433578385c83374284243d713731732c9476235307d44d84d02c80d714c71b3102685c1a1b0104075036035c4511a1b010c074034c40d31106c47647e40e40e00d305ba4b64f7347608c06cc7d0a335204608c0433110cc48cf13f6288274181d40d80d711b2107cc50d81f0607c1823010bc5cc88dc5dc4e01e01dc0e70335209ccad07144608073c1823058ac2ebae314c075f01d8c075b07b85d6673)
]
set_option maxRecDepth 4096 in
set_option maxHeartbeats 1000000 in
private theorem cert_ok_32 : (runCert 32 32 19 16 10 false noStub 200 ⟨0, 0, certBlks_32⟩ 0x80000001 0x7ffffffe).isSome = true := rfl

private def certBlks_35 : List (Nat × Nat) := [
(351,0x200b0803c20070746c163041702331f4c46cf11f41b3c473b518fd8a50e105c143c417050ec046ccd45e02ec1e40e303f44b719bc9fc85e01e41e00e40e00df053720e30acc7cb11b3c6e413c11d92dcc2321ced463f6284140db143833c5cdd49689c1a27060bc042b13b53f6289cc7436188d16f0b15a230689c1637050ec2e1dc0b807903ac18ed3d94dce3f628dd492f42051f3c543f050fc143f03732c92143c2d01d70141d41e312fc59637058dc07702e01e40f00eb037524558dc163702f4147702e01e41d40f00eb0254dc81f5c47d7150ec0bd08149d8ddd363b57838ad07689c1a27060bc143f0119b4c32dc13d95e0e2f3375251d8ad07157f08d4c1b31210f2081)
]
set_option maxRecDepth 4096 in
set_option maxHeartbeats 1000000 in
private theorem cert_ok_35 : (runCert 35 35 21 17 10 false noStub 200 ⟨0, 0, certBlks_35⟩ 0x400000001 0x3fffffffe).isSome = true := rfl

private def certBlks_36 : List (Nat × Nat) := [
(600,0x57403cc1fed507b03cc18d5ce5de947330ba07b03cc1be5ae134504b43daccec84ec2e81ec0f00eb04f638c2cacf16b413b07b07a03c03b03ac0cc8b3f62842713fb479645dc0db14385cdd49144381d718325f53b80791370b903b036c20c97d4ee01e42e40ec0db010dc6eb8756d11cb701dbc047b0675779557d926ba454dce3f6144810d8dc81e40ec0eb05f8175250075c50dcfe1634ad04d80db14ca68ac04209cc8d31245d0b108c45d00db114df10e58335204385cf110e0b4c443b1234c48d311200ba07b07903ac048076443b0537578397e18e504f55b83cbbaeb876c73f06ba457e18e505b83c4708e85e81e00e80e704f65375783ae3fb47964bd0524810d0b4c48d310b4c6e1da13803cc14d17dcb11b1fa17a13ac1ae94dcbd0857838510dc4437112011b10f1f9038c1ae96e0867b14bccf444371baeb876c43f06ba679457e105b83c7708dc2e01e41e00eb05783882f3175258f13dcd173c45cf1173c4e5900703f60bb0ba07cc04782e81f301dd401c17e0967b158d5ce544b340f578384307cf110cc6eb9acc2e81f01ec0f301da07c03cc04781f305b373977a515d12419ecf3b22c9d4563c347d44db13774d1d88d4c2b41c6cc40f2081),
(600,0x204108c45d3177317a2b92321370f807a03bc0a10ccc9c80d7131be92108c44271108135c48111e59375244380d41d7110ec443b110ec4e5843b01da3352f407c03cc1411d13907c03cc1ae0ed9be53309107708dc5dc3e40e40d705b8214d4bd85dc5d03e83e40f302777fb54fc89d05d314842f110d035c4447327534b67b2b63da2b060cc2ebaeb99d06e45e43ef03782b71790fbc1eed46ba453d18e5038d333288d06cf14362d83302f3c4ed10d8b67b5b82b63c1d80db1376337488132274187cc50dd1f01b40b5076c44182d82d41db11c60b60b50b4c42d82d71233c6eb9dccee05e02ec1f01e40e70537392dccb8ccced4a1841c2db11b21c8109076c47cc8d0b244386d02d3110e105c443b110ec476c5e01f00e40e304b4476316e0810ec4cd08c86242d81db12732342c767b2b63c568ac1a2b068ac18330b8ccced4fd8a2f420614bcc2d710b4036c4bcf1b8ed4fd8a23218510d076c44342d3110d105c4bd8614ad1010bc44302d31144304141db1184282d40db1434291d8c4f71dd1f060c106c06d31bae12043607a07903b03ac17e105b83cccc80b6c50d08c93dc73b52872313f31f34362c6175258f0d689c1a2b010ec443b1baeb8c6306b4),
(600,0xd0711b2b40f723a13ac046c8e87dc7c84e80e301cbd9dcc8d08c83e43d705bc2e0c97ee12f3c60c88e84e83dc2e82e00ef025ccc3dc8e87dc4e83ec2eb02b41dbe0edd44b634cd480f50f8035c4eecdf181721b31220c2804c1d1f0689c1a2b010dc443b110dc447c1e81e00ef01370fb03bc076c43705b83d3d8e5756ba638679452d8d284209cc8d312c933520437110dc443b11da0fb079078039c046c8dc4e83ec1e40e701da13b0fb079c10c96e0f392d8d2482341f3c4fd4b1cbc58330baeb98d1ad04e41f305b6679452cd038dccfd4b248d4c2750f5035c4ee151360f5035c4ddd32b41c460cc1833060cc043b16746b40fb0f807803b038c10d13dcd3332881d8301d3010dc443b173323a1b813a0fb039038c2e11c23a2391fa1b80fbc1011c23a1b813b0fbc10c95e0e5b83d3dcd1cacccd4810fc86d43db133749a2b068ac08d312b333520410b074c48d06cf1234134c4cd4420fd471b50f60f5c4cdd24362c9d0668ac1a2b0174c45d31174c59d08e85e45d03ec0ef04f45b7639412d8d28cd48104271174c48cf12f22882b3c5ad04ec4e45dc3e41ec0f30b84685e83e01ec0f00ef04f638cc8a2c5d31b9dccee08e85e80ec0e704f638bc8a335),
(249,0x200f0804c200b0747c0acc5d42d311f40b60b4c49cc760c0b4c04342d82d312731d9ecad8f1583041701cb0b4c48d31baebae1da11003cc14d17dd167a415e0e63c348d0510b105c51d92dcc3f51cb1f41b3036c5a2b010ac48d0fd851f40b60b4c4fd472ced4a27419a27068ac03d42db110ec6e6b46740b803c03b03ac13d95e0e3f52cacc3d7147630a60cc0bccad0d24710e108c443841f12341f2c4fd4b1da2b073323a23213a1360f70b8c097330b823a1f713a0f5038c0a)
]
set_option maxRecDepth 4096 in
set_option maxHeartbeats 1000000 in
private theorem cert_ok_36 : (runCert 36 36 21 18 11 false noStub 200 ⟨0, 0, certBlks_36⟩ 0x800000001 0x7fffffffe).isSome = true := rfl

private def certBlks_38 : List (Nat × Nat) := [
(600,0x1117334773f4c134911211cf278239c101224f36753f6039c11e5911d1127f3734079039c17e5f6bc5b83cbd050b4c51ed2e9b24860ec183b060ec0bcd3d891583b060ec105b031a07903ac17e18e5012111c17a07903a039c1af16e0f4f624560ec105b06b38b26751f903a039c16e0f4f6251d05d0b537215e0e60dc18370590c2eb905b053349011db4c3adc1bed7dd138b15ace2c88d87ec4e82dc2d00e7021ccc2e8dc87ec7e42f01e307b33760ba3721fb13a0bcc07707ec7e42f301221db10fc18e5012111c1fb17a039c14dce2f45b82056bc3c43f110fc564307331fb1f90bcc0488fdc7e7012210f3f71f9c1163941af16e0f2057b33761fb13c0bc0b403cc1fecb7793b8558370b9ace2c8de47e40e80e705b83d058437053757838c688d82dc1e00e705756fb4482f3175259f53dcd333173c5bcc5ec9d07d44e42ec1f00f40e306f317b3331f51390bb07c03dc1fcc7e85cc4e44d82ec0f40eb05f8245cf14b43b85506bc3da2f068cc04804f02e81ec0f7012013c0ba07b03dc048046c4f01ec0f7012013c07b03dc1ce5de9449083243837613c0ba07b03dc1712250bc1fea0ee1f163b22c568cc0bcc5d4967d4f7351d88d4c2b41c6cc40f2081),
(600,0xec2e81ec0f301220b907b03c03bc04802e41ec0ef031ac0773011d3b813bc156b9494d115b740cc8a2cacf1109c44271b8c6b05b630c6842705b7294d1140b4ba6c5df1baeb92d91dccd80f70494d118bc3042714772ca83a4385d3d892b3138079c5939a2f060ec183b0bae73317b0ba07b03d03cc17e1039cccec82e81ec0f40f305f767945cccbe42e81ec1e40f40f305f53b64d2d0c2c96bc2b63da2f068cc164307b31770bc0b907b07a03cc046c5e82f02e41ef031ac048876f01d2bb07797fb55ae525f7453d16dd03781770bc0b907b07a03cc1de9eed438cc8b3f6299f49d4d156404230590108c0c688d88d04e84d80e70234c6e416c15d512f24f624778de48d02e42e01eb05b763940a537399f4d590c16430590c2eb84705e84ef05b56b96fa499e5131a07903ac16dd7e18e504f653738a258370590c1bd05e85e44e82f02e41eb06f473417a1790b9c13d16dd8e5053738a67d27534bd0560e108c1ecdfcc1e8de4bcc8d82dc0e7060dc077c9d41e80ec0e80e701dc2750bc03ac10c93d94dce28bcc967d35837060ec0dd492f42b615af16e0f3352043c5cf110f0b4c443f1590c12da2c82e81ec1e40e704f56bc5b83cb590c2eb9ccd1dcfd30),
(600,0xc85dc4cc3d81ec0f00ec0e703b420cc8b1b5c62c8ad45e43ec3e43e03c80ef00c5d04cc3db121fcccd8bc85e41f00f40ec0dc0d706b8310d1ce933f62a017068bc18370590c048046c8d81ec0e704736bc5b83ced0b335206c8ad044f70f31c9d4567d3601b068bc1a2f060ec0bcc91d83b060ec183b02f32471b40b6076c52dcc196430590c164302f32475901c5c0ed462b32720b6037c4c3f62964041f0233c4ccf1590c0ecca24ccc7cb14761cc0b5037c56430baeb8c6b01221dbc048876f06f33b8c1ee60ed655ae13679457e18e50537392dcc590c0ccced4a247c8660e105c183b060ec2e1db17b17807c039c14dd5e0e4b447630760ec0cd07c86256e0ad8f2f421a302d00db068bc1a3302f4201d80df1590c0cccbd083b53f628668bc1a3302f3c6eb905b011fb4c3adc1be1de9448f11db442ed30eb706fb5f7455e0e10b2f3c52dcc4362c60b60b5c5cd05dc2f02e40f00ec0e30b84882e41ec0f00ef06fb5f744ed463322d0d0fd8a68cc2e7341fb17a1790bc0b903bc0e7f31fb0bb0b907c03d03b038c0c4343f6286c8bd084f71d9f49d4d15d270590109c0ccf12b3c56430bae1dd07a03dc16d5ae525345f7450ccc2ca11db4e2adc1accccc4),
(600,0xf30639214cdbe925b7413d8e2442b3272035c4c233c56400d7010acf1590c16430b8c6b05b5678494d10cce304590035c0ed085f72c8cf12b3c6eb8c6b06f33b817ac1addeed45b7413d8e33520411db4e22dc0476d38ab7031a1d0c0c6b031ac14cd05b538cd48115d84dd2d91dc5e81f00ef05c77c4411cc5e04d80ef073a4dbe9231a1d0c0c6874306b38b207b03c03ac14d13d8e10cc88c97dcb679258e113f6281d80dc0db160ec08d00df14362c6d41db13333f6288132274187cc50e01b0806c1d27068bc1a3302f31b5c4cc90d8b289d0610d108c4437110dc44884f03ec1e80ef031a10dc13d8e638295d49108c4fcced0b444371234c50d8b2b3274188d04dc0d313f8592d8cd4868bc1a330bae416c14d1bed15783842f14b730fd50d8b19a3302f31b425ace2c87ec4e83ec0e40e00d3012211c1fb0fb039038034c1af16e0f234076c49ccfd4b4b6335213dcad0710368b103c1a3040f02f30f6076035c4ed0b21a3040f07345b623a23617913303b039c1cd16d88e85e43ec3c80ec0e704b60da3301b313530868ac1a2b0590c04884685e83e01ec0f00ef0b8e5f03b813b0fbc1de5fed553348c68c2b05f7638456dd03840c6d43cb143619aca2),
(567,0x240b0805c201b0804c1838423060ec183b060ec2ebae12211b1111ba07bc125f767945af16e0f3b44362c9207106d41db13f628660e109c01d80db1076c4acf12f228fd094b7198f48d4c60e035c18380d702f3246c8ad079051201b060e074035034c1838427060e108c0cd48590035c16400d70333c6e7342782370fc03c03ac18e5033521acccccbdc4ec0f305342346fb679453d95e0e24fd4ad07037c46d71baeb846c3f01f01ec0f3030fb447adc1ce9353463845af0f392dcc280df13f52b41c8d03d712b3335210d89d062c460e035c05d31333c45d04d71204333c56400d7010ccf1590c164306b307b03d03c03ac0c6b012211a03cc1ee9fed54b3414d13d8e304590035c0ed085f72d9e5110e035c443b110ec47744e43e41e40f7031af0431a079039035c0ed086f353527817b17413c07cc13d51dd710ec443b111d1390f907c07903dc04744e41f01e40f7011d17b13907c03dc11c904f638c6bc108e21f162d83b060ec183b0b877044705f74477c9e3047263940ed19e0b5b821af043346fa495dcf244231174c44231108c44231b8e5f04363b817a13bc156782c470420ae45e83)
]
set_option maxRecDepth 4096 in
set_option maxHeartbeats 1000000 in
private theorem cert_ok_38 : (runCert 38 38 22 19 11 false noStub 200 ⟨0, 0, certBlks_38⟩ 0x2000000001 0x1ffffffffe).isSome = true := rfl

private def certBlks_39 : List (Nat × Nat) := [
(600,0xc105f0417c105f06f38330bc07dc1ced7d9244f3448c4705e84ec1e40eb037524512311d10d23b1fa17c0b8c18e501e007923b13a039c04847ec8ec5e84e80e7012317a13b07903ac048d0dc5e81e40eb063940dd4915ee4fe1631b1f313803c039c0c6c7cc4e00e705b83d1d05d0b537210c87d714321f5c50cb110ec4c3ed11eb701ddc047d0e05ef05d1c9bf104f64b747817c17b17ac1873b496e0f5372f42052763774daf55e0e274c6ebaeb84704f01f00f40f3011fb4c42dc1de9457467849bf104f53cb274c4bcc915a2f011e17b17c17913907cc1acc5f04e02e81f01ef06b317c17b0ba07c07bc048476b011db476adc1bf1077353733917c07cc1457467848f2c57b217c1388f237913c13907cc2560bc04785f05e44e41f41f3033717c0ba07d07c07bc18cc5f02e81f41f01ef011e17c13c0ba07cc15d19e123cb163f24f58b848942f087c2d2d45f05e44e41f41f00f40f3015fea0ed6274c4bcc5d494f7345ccccf1baeb8e63011c5b61fa03dc21f165f840b25cc85f05ec5cc2ec1f00f7015fcdbc84e02ec1f00f7043327449fcc5f0fd89d02ec2e81f00f7073950ccf12f52764cf10c333075c4bc93dcd6bd578391d88d4c2b41c6cc40f2081),
(600,0xd87ec2e81ef03f34502c81de37613c17c1790b4c043f111e23b23a17c179c07788ec5f05e44f303e0cd7d88e87e45f05e704b65c81e017c0ba07bc0fcd7dc8d0b44510fc443f1b84788e88d85e708ba6fc420cc8e8fd88ec7e45f05e703c814bcc2d314b82e5f592f3039c4bcc0e7110fc6eb8c42dc1fe17dd16fc412dcdd85f04f02e81ef04733d9e0b3784b747817907dc1ced7d8bd10e484858fc602d310b4c42d31b91d90dc8e81f40f305f6639220cd2d4dd85e41f40f00e706fc154cd245010fc443f1bae8333762f60bc0ba07dc126fc411ce1f0b148e0f7fa5843f1baeb8e670399c07744f3083357553613cc1955473b6fa498e505b83cc681e00e7011db4c42dc07744f00e705b83dcedbe9257567946e4b64385c82f3175253dcd68dc048c7707cc2e01e40eb025a37031b10d1771380bac0b1231dc0b807903ac0bccdd4916ebaeb84750d45ec0eb05f840f2451236341f91731380bac0b7734b717a3b22f41fb079c116343760ba47837207d075c23f0d8bb61a37068dc1fccfe05e84ec1e40eb07f33f83b313b079c1bf17e1037524568dc23c84ec4e82e82e01e40eb0263c85f05dc4ec4e84e02eb0273161f0b7b959bd1dd07e41e48ec4ef0417),
(600,0x351cdec81f60cddd05f30804701f4ee05f05eb04bb4fa70fd8a15a3701231dc0b807903ac048c7702e01e40eb0b8774dd89dc1f7048c6f0575679450c8f34a1231dc0b807903a036c0dd454f625a37068dc04757d82f01e40eb011d5f62770bc079c048c4741e7057473b6fa48f293d898f25744783b623b17a075036c058bb43961a37068dc2e12343717a07903ac18e504f6375245075c52d50dca7b93f858434423110dc4780bd41ec0e7031b039c0c6f031bc20ccfdcde42f305534323d7d8d5b5284884208d81ec0f00e704f66fa25ced9e124741742daf54dce3352043c5cf110f0b4c443f1baeb84812dc4f02e81ef073b6fa4915b83e0cc8e82e81ec0f00eb01e00ba07b03ac0c6b031ac20ccfdc4f307fb55de944b2456e0f5f863942e4b8479650cb13f54cbbaeb8480fd07e44f301204b71f913cc07744f3083347713cc1fe576345541201114b71f913cc15cd373b499e515b83eeb84750cc8eb01dd1d0c1ad1ad55d90cf06954f273b491b8770fcc4f301231dc1cfc0476d10fb476adc25f1a5111dd1cf13cc1ced25b83ee5753f623b13cc23ed6e0f8ba479657e18e50b90f12e9b2f41492043f110fc4bcf1bae1e00ba07bc1ced7d923e0cc8e88),
(600,0x30b2b63c531b309c043b110ec447c438ee00f40ec0eb030a12311e10e10913b0ba03ac0b83303b3793320bc07b03ac11d4d544304e3110dc443314333072714b82ca47964fe0ee04ec4e84dc2ec1e40f00eb07b95872718f25f64783b92f727507c03ac14d19e514385c48c4709d04ec1e7012333313b07b079c048c9d04ec1ec1e701231dc13807bc07705ec1ec0f704b4311c903cb12311e3b313b1390ba079c143f83b83b313b0bb07903cc1ee5612307b13b07903bc048c1ec4ec1e40ef01231dc079c048c77301231dcc048c77304b73b8c22ed87fb5516782d4cd24047cee0ccc1e40f40ef02f23042714b543758fd8a274177c63c81ed7d8ad41f01e40ef03f62a0e90e17baebae31bc14d17dd9e515773cc2c42713f6290f12e9b375153d896bd3843c1d71075c477c1e45f02e41e80ef031b2750b907d03bc047c5e42e41f40ef06fc275153d0d6394043f110fc6eb8c6b0575679458e501df07903b039c1cedae5be92b91cd0d1ce933491763c8d82e00db15c1d714373f858a10f108c4bcc8cb12f3232c60ccbe4bcc2e82e41ec0f301236b52f30ba07b03cc0ac9be8973b5f6678498e50345d0b68dc1a370b84850e10cb06fc404848d85f05e41f70),
(600,0xe135743ddd1ad41ec0f40f304f23f35f74448c72c5e01f01ec0f3063573977a519e126fc40d30b10ac6ebaeb84801ec1e80f40ef06786b9497dd130b8335f62b21790bc0b907d03bc13d0d6fc5b740fd8a10fc443f1274c49d31b9dd04f01ec0f40f3073477403d03cc15cdae133ddd1ad41ec0f40f304f23f44848843c5e01ec0f3063573977a51140c2c7801ec4dc2e41e80ef0baeb9cd1dd00f40ef04f26b94915b740bc8c3f628427143c4ba6c4e00db1479645dc0db14385cdd4915d2b01ccc5a370b847c5e41f41e80ef0350ccc287801e8bc84e02e81ef02d0d44e11e0ed82f00f705752b80bc07a03d03bc048c4e01ec1e80ef007d07b07a03bc18d41f41ec0ef04f4423f0d77413807b07a03bc0dca4f4c2ca8bb60ccc5df168dc23c8bdc4ec4e01ec1e80ef02ddcc1f4ccc5dc1e80f40ef08bc30a83a5c73318f237417713b1380bb0ba07bc0b10ac52d50dca7b95842f110ac442b1bae417c07741f40f7011e47707d03dc22f1773a4c48c4781f01eb0634675779544445e85e41f40f708b87397bb50d31dd1bd0ac84ec1ec1eb05345f76782d6d5244a43c6c733168dc2eb8c6f031bc0470be40f7083b87c593574678494d17dd110ec52cdbf10372),
(600,0xcd8d936fa494d17dd9e513ee3f44b730dd49150d8b10e075c41d71075c4c6c1e70b87785e41f703448c773067937525bf0512343737417c079c1ee60ed65f647747343817c0bb079c22f17458e5010ec4dc89d16e0f31a37068dc077c6e42e01e7030fb447adc077701ddc077708335754f7c195534725f8416e0f7f34b73b617a079078c10e583756fa24573b337489cc0df14741744362d4dc868dc1a37010ec477cecc9d86e41e70ba0cc6e86e45ef01231dcc04790dcfe05ef0598d9353341cd1dd11c86e86e7043267944f1224b62761f91b9079c20e90e176fa48dd4914bcc5cf12f3c505f0417c105f04733cd7343f80bc2f8177c1ee61f167344b717b1b817a03cc11d1de9416eb9dd12dc7e40f3053467944f3731736fa245cf13f53774d24362da370b9bca0cc8d87d42f01f40f30351d10d8b272172537204304181db110c076c6e3f42f3375248c854764b7315e072b519af4e10f10ac443c4271273c49d31b8fcccc8b284271109c4476d310b701e010913a0bc03bc1ae4a4f26fa497e1010fc443f1b8c6b077437813c03dc1eed45b75f8412d0c293ccbccf57567944d2443f110fc443f12f3c472f1b84704f01f00f40f3073477403d03cc17d5a),
(600,0x77037036c5310f173037c42db1baeb8780ae0adc0ef04f2679457e101ccdc6076c4cc87ccb6b93f628dd5be89482d81d71105075037c46037c46cf11b3c46cf111f2b717907d03b037c17d9ae52453d0d284147d02db11c0df11b3c46cf11231dc1d0037c1ae5267944a1070b6c46c875f837525bf18e5010f105075c443c41710b6037c5ec88e88ec5e41f41f01df0b84786ec5e41f41f304f3447c92dc65356fc63940d0b6c52d06d0dd49316e0ad8f2f4205807c1d2b0333036c4ccf1bae4b777407b07a03cc14d19e516fc5f840cc8a10e274c4ad8f2cdd4968dc07d311f4c4488be0ae05f01e80f3011c83317c0bc07d03cc13dcd5345f744b3f628cccbc80db14763043b1b877cad41e81e40ef06fc5f840fd8a333036c51d8c2f3375255e0710ec443b1333c443b14b45b83cc2448c4747e88ec2d81e305781d3dd1dc8ec2e01f01e00e3083a5d9d51e09d88ec5e81e00f40e30439602d80eb143c6c733168dc0430ccf1476313dd5e0727535a370b9dcc7ecad47e85e81eb063941bccee48ec5e82f01f704344f7355e07b877cee41e81e40eb05f8639407c8dd493333f6294dcbd08144381d40df1273037c4bcc0df1baeb9dd12dc1ec0f301231dcc15),
(600,0xc047cee01f707ba556d1ae135353047cadc6ec5e41f40ef04f433328ad06ec6e45e41f41f3053483a87b5d138d639206d43db133748733168dc043b1b9dd06ec3e81f41f304f344ec8d5354b7316e18e482b63dbf0bd90132274187cc50e01f02f31b2c4bcc6cb12f3c4bcf11214b42f823607803bc04811d48d87ec1e00ef03f42f82f71fb03c03bc20cc2f01f40f00ef03f35f634b463c9fc99ccae08d81ec1e00ef07c7d713774c81c9cc6cb1273c6e8333791f90bc03bc13dcd1222f71f507b03c03bc0dccb1c780420ae08d81e00ef01f2219e516fa249cf12f3c47cf11f3c6e7744b71f903cc0488bdc0f306347fb544894d4bdc1ec0f307bb50b11f3f80bc03bc17d95d4bccd67944f6fa24723b4fa71ae522843f110fc443f110fc5fc8de4adc6ec1e40ec0eb0b877c0ef073b6b96fa48c6843f0575679456e0f4f434a5f8258e4810f1f41b2c472f6406d06cc2d81db14b73060b6076075036c41d80db1076036c40db12f3c6eb846e0cc2f01f41ec0f303780bc07d07b03cc1de9eed45f744b6b93f628610f076c4ad1bf1034710f10ac6ebaeb905f07744b507d07c03dc21f1653733907d07c03cc18d5de946fc415d0f34b10ac4fd8a4761c6dcc432),
(600,0xc85d01ec0f308f26b54322fa27207b03cc048dad4ccc1ec0f301232b907b03cc0c6b031ac048c77306b67fb5525b740cc8a5344f63a0ccbe88ec8e81ec0f302b23b43352045f72cccf1333c6e7741781390fa03cc24f4c7742f603d03cc14d22ed3d8e5f72c4174035c50e487f82b8619e51108c44271108c4cd48110f12e9b10e035c47784f00e4be83e70bae1231dc178c1bf18e50207744f04e44d43e40f7010c10ec443b11dd10e13c13903dc0c4f6108d0e174c6eb84744f04ec4e43e7093c38c1dc13c0fc0f9039c0cd48123ed1e59174c57d8be85f05ec5e84f01f30b8ed0cd48113d51dd710ec443b1bae11d13c13903dc04750dc0f701dec18d5de9ce546b84d7dd9e516fc41dd05f04f04e41f01e40f707b94f638c108e21f162c5d0fcb110ec443f11de2fa17713c03cc04705e84f00f3053347240e2c77443c5d04f3073b5b821dd12d92dd2cd1e04f04ec0e706043f11dd1112f513c039c1ced6e083b64ee11f3f613c0fc039c1ced6e088fb2f84796443346fa495dcad8f375245d00dc0db1174037036c442f1037c46d713325f72d8e0a1b3174c52d8810cc443314b65b8213ccbccad8f44d2b3c46cf11b3c46cf1b9dd10dc6ec3e81f701231dc),
(600,0x7dc1ad59d48ec1ee3cb011e2b98f2179c07788ec5e45d30219f4d10ae63c97d85e85dc1f707b85e53b3c4ecf13b3c60cc8ec8dc5e43ec1f70348104841f54dc5dc5d01ef077a2deed410a035c44280d7110ac6e399c1dd10d81f41f307ba55dcd4dcce43e81f41f3050d1e010a07b03bc17dd9e0b10be08e83e81f3073b53537613521244eccc74ac08cc3db10f6c4be08e81f01ef037253530ed21f0b21cdc4dd64322b3c50c8acf1432174c4cd485b710dd1ce9310ac4acf1baeb9dd12dc3ec1ef05336784a2ece4f434ccf137293d30b5b7111e08e586fc40fd8a108c45d31108c44231108c6e417c048c5e84ef06b67fb559e0b7732b917a0fcc1cecbd18e48533496dd04f638a10ccc9c80d7130acf1333c48cf1233c447cad49e08eb011db5022dc077f01dfc077f0576477c1a8bc5d67ba54eccc1df1d0237c0cd5eed44f273b490288333c4acf111db476ad10eb701df2b30fac1dd0ce4ae4acc3eb050c4364b647717a07c03bc17b8ed50dd648a1df03b23bc04840ec8ec5eb01231dcc048c77301ddc0777011f477438c1755ced22848c77305f44b35103877c450ee48ec4df0597d15d84ddad48ec8df08fa68cd48432035c4ed93123c9ad50c8be89),
(600,0x7f85352b893d6043311f67fa2b75843312b41f74d140434433110ec443311db1f61bb07d07c038c2e399c1dd0fdc6ec1f41f307ba5513b25b83d4d58e504f73472b3135212dcc2f3133037c48d06d712f31b5c43db14742b32041b3c6ebae399c04711d84f03f01f3087c58ee04f03f01f00f307ba7fb55dd04f03f01f01ec0f306f973a4d4d18e113ca23510dc92dcc388d01d00df11b5c6ebae417c12d4bdc7ec4ef07fa87c599e12534455e0e2b4108d01d314b62042c0d712b24b7313dcd3f51d0d8b2741842f110cc4bcf1baebae31ac04711d84f00f7087c59cd1dd00f40f306b86f94d5d19e125345f744f3842cbcf134c2c41740f6035c4868d035c043c0d711cb0f6c443f11cbc6e12311d13907c03cc048c4744e41f00f306b84d5d0f1236b513907b03cc13c8fcd7dd167848c2f3c52d8cd4810d1cbc5a37010ec52ccdc8c108d0e2c72f11ccc5a37010fc443b14b38bb39dd0cdcbcc5e01f41f01ec0f303b2354d64f4c2c423961bf1010ac442b110ac442b1bae399111c077c4e701df111c1ce936757797ba5448d433083a87b8bc5cd31bd1dd0ae4ac81ec1eb05345f76782d6d5263844e105d03d80d7121dd1ad57d83f03d81ef06b523b07b8f2),
(600,0x79038c20cc8e8be89e00f00e306782dcedbe92bae83323a1fb13a0fbc0c6f05f46b7519e5157838bcd2d8d63940968dc043b110dc505c4370b8c6b047737813cc1fe61ed763940c6f05f44326b739467944d10fc5dd07e44f04ec1e701dd13c0fcc11c98e5039cecdd9be9257724bd56e0f335210c84d83d40d713774cad0711a37068dc1a37010ec6ebae399c20cc8e83ec1f706f87bb518e115b83d5e0e4344f73443f13b537648a20768d133c1a37010fc443b1bae417c0e67077463413c0fcc22ed847713c13b0fcc1bd5fe574c445dd07ec7e44ec3f306b75113ce644430399c0e67012013c0fcc1bd5fe574d1c8f53363942e7735b64320fcc14cd8e506b57b93f859ced257838437173283323a1b80fb07d078039c1cca0cc8e86e03ec1f40e70417c048c773077353507dc22ed85f46b76f8510c8f83323a1b80fb07d039c1ee5fe8fe163aeb8c6b01231dcc0476d1dab7097c69be148334771b813cc1fe61ed7639416e0f6753b85514b64f73482b41c410e074c47d0ccb110c074c44301d31074c4e641d3011f1bb07d03bc047c6ec3e81f702b41dbe1ce543ce644300e302b3391dccc86ec4e43e81f41d3087b8bc5c43317746331ba07d07c038c07),
(600,0xec3ef055212311c2b90fbc15d58e1140d3322ce8f23b30fb5372fa1390f8c1eed42b5272c50dd6284389d09cf168dc043f1ba0ccbdc4f00f00ef063845dd17d84f04ec0ef04725b740e3732ddd0cc84f04dc1f00f40ef04b42f230a5773c72f110e109c472711c9c4c68727012311a1c90fbc22e1eed4575638456dd034a4ba6c4304e3110dc4acc9d313072714b82ca479650c89cf12742b4c44250c89cf12dce8a3b64c910e108c4434423110dc4437131a10dc2e77437813c0fbc0f31b10dc1adce7bb52e4343b673a4d8e0a5756792442313f33b42d13443c423110ec443b1bae6f477413c07bc07801ef05f56f94d4cd8e503d1d19e0b2843b1b9dd04f04ec1e40ef05773c77c9e03dc1e7053363940a1e01082f723707b039c19e0b4f66fa24e73b376488d04dc3db13f858cd483331f3c5a37068dc2e6b38f22f713b03c03ac14d15e0e3732c91dd3331f31fb13903dc0cccbdc7ec4e43ec0f704772781390fb03d03ac1fcc9e04e40f40eb07773732c98bc5ddd09d47ec4e41f01ec0f707ba3b8556d8c1ccc442f14b82c9e5944733168dc043b1bae417c1bd1dd04f01f30635739516d99e5140ec8d4b4315dc92f53c8d03db12340f6c48d311df433278),
(600,0x25dd12c92dd1e08d84f04ec4e00eb087a6125b83da37068dc043f17733b31bb1b917a079c2e399c0e67012113cc1ee20e97554cd24725b83d3d8e37525bf052f663940acc610e075133c4bcc8c85d01db12d2edc3352201f068d106c0bcc6cb12f31b2c4bcf1b9dd0bd07e44f04ec0f303cdcdbe8912311d23723613b03cc1ced1d09c88678495e0e4362c72f1baebae417c1dccedc7ec1f00f70739516d99e51415e0e3442f14362cfd094b723530668d035c1a3701cbc505c43c0e30bae7746b507b03dc17dd16fc41dd05f04f01f01ec0f704733cec8d7f32f353717c07c03d038c1de9ce547744b517c13a13907c03d038c11da1f1667848c10fc4bcf16b52fa23b17707d07b03cc2e1203762fa13c07bc19e124735b83dbf18e5034ed0cd482c43c0d7110e035c5cca3c8ed4ecc9d05e84ec1e701213b923717a079039c1dcc5e84f04ec1e70399c14cd1c98e505b83dceccd486fa495e0e2f3375246c854321f5136132035c4ddd32b41c4807c1d2b01ccc5a370333c6ebae417c1dd12d41f00f7087c5847ed310b7077a7395125754503b234c2c48c470ae43ec9c83e3012311c2b90fb2b30f8c07809e03e01ef01232b90fb0f807bc2e417c10d8ee0de44),
(600,0xcf11f32c910d234134c6ebae31bc11d83f03ef07787fa598e115773ca7331fb13a0fc0fb0bcc0ad15e0731b10d1370fc038c17e18e5010dc51d0ac87ccb4f625af54dce4b634cd481720c6cc40a01b0807c04141d81d40dc0db1105076075037036c6017010e105075037c4acc5c81d714b53f6281d40dc0db16b58f247807703c037036c09cd5e075345f72344362c5d01d40dc0db11fb43c6c4141d80dc0db137d27966544e185749c1d2b068dc1a3702731b5c50d8b2842f12b3c4bc8a3f44b730dcc1d80df13b64c919d2b0076037036c41d80dc0db168dc01db14b53f628acf13f22f24b730e34610e037c49d01db1274c6eb9dd04f04ec1ec0f305345f767944f77413c13907c07b07903d03cc12dcc18438ccf11b640e2eebaebae31ac048c77306b67fb5525345f7679456dd038b1b5076c461092b3037c4c3f62843c4271076037036c463b64c42711b4c442713f628643c4ba6cdd4915a34423010f174075c45d01d7168dc2e1232b917a07903bc13d8e375247805dc4e01ec1d40ef03b42dbf16dd8e503f6285234075c48d01d71234c5a3702f3c4ed19e0b15a370bae1dd13cc077705f46b7519e514f638dd451201772fa13c13607bc0dcd9e0b6fa),
(600,0xc15d58e1168dc0cc8bcd5dcf2a1ecd4385d3d8968dc043b1bae31b110c14d18e115b740fd4b37428ccc4d03d714763043b17347742b50fc0f80b803bc0a2b3274c51d8cbae11c13b0fc03cc14d115f840ccf147631cd1dd03f03e02e00f00ef033228fd4b0f50b6c443b1b90cd1d8c7347740fc0f80b803c03bc0cc8fd4b292e9b68dc0ccf13f247630bccad0d4f6255e076bd3841f1b9dd0ee44ec3f03dc0eb04f625dd07ec7e4ee44ec4d83f305781ce2342320f5c4b10ec443b110fc6eb8c6f01ddc17d5be5367848f47438b28c6c4403d40e3010fc4c6c4430b8c6f031bc04813d50e03f305d3491c8f57838778bdc4e03e40e303f52ca1c43b110ec60cd0e08e04e03e40e3087c2c72b7584884749e44dc4d83dc0eb012311e2381fa03a038c048c4747e87d40f00e80e302cac875f8258e5010e108c443841f12341f2c4fd4b1d2edc10f108c43d42e7110fc6e399110c15d97e18e503f52cac891cef5a10f108c443c41f1107c441f1107c447c8e87ec0ef01de107c17e1be895b34f273b67849163940fd5de8b1cedd42f3134c441f1107c6eb8e670399c078301dab7097c694d91d84f308ba65de1fe96513cd11ce6704f45b71f4297e18e505773c420b),
(600,0xc13d95e0e2441f13743f62871de1101790b8036c048c4744407e82e00e00db01c780440ee48e04e82e302b759bf18e50175036c4437110ec443714753491071f4c4fd8a1d2edc175036c443f110fc6eb9ad48ec5ec5e44eb06fc5f8639425f0f4753491071f4c4fd8a1cef5a175036c443f110fc6ebae1de17913cc07744484f306774d6cdced26fc5f863940f4753491071f4c4fd8a1cedd42f433520510f10ac443c427110fc443f1274c5cd1dd09e40f40ec0eb0b8e670638452d0f4f45b740c284271109c6eb8476d310b704f26786fa48c399110109c16dd8e0a4503f32c9cf1274c4424bcf12ca87b4385c42714753f754d244d03d42db11340f50b6c44d03d42db11f30b6c42db1b8780440ae00ef044cc99e0b5b73746b92843c4d313345772f53dbe925f84091dd2b07f33332750ba3b913b0fcc1fc8ee09c84dc3f03e00ef07f23792721370fc0bc03bc1cd1dd09c84dc3f00ef057563844d284389d09cf17347742741370fc0f803bc1cd1dd0dc89d03f03e00f00ef02ca5773c72f110dc443b1bae31bc15d58e115b740fccd2c43314332f230a4ba6ddd09c97d8ee4ed04ec3f03dc0eb07333b42f213a0fc0f70bc03ac0427147727213a0fc03b03a),
(600,0xe0714368d105c1a34417068dc1a3707344b77741770f903cc04720cc5dc3e42f00f30b84705e82f00f3011c8330fb0bcc16d13484720cd0c82f00f305f745bf1035cc82f0be07e85dc3e40f3093c64ecf147477a50fd55e07143d83d7147453717420b0c72c41711cbc472f110ec6eb9cd03f03ec3e82ef07347740fc0fb0fac16d1345bf18e503f2354dcbd0814430417110b105c4fd4b4765781c34b73201b0805c1a342d301750b4c4fd12dcc68dc043314764b730bcc8c95e07946d05d42d3143c4ba6c50f424ad466bd3a01f01cbc443f110fc6ebaeb9ccc7e44f02e80f40f3057467849bf104f53cd47630b1c9d05d45cf12442f110cc4bcf110bc51d8c2c7274175173c491733b2333c442c5d711ccc5cd05e84e02f02e82d80f302cccf14752f35f82473f235bf101cbc4733168dc0ccf110ec52d0f37230b247e151cbc47331432c442cccf130fd4b5781c9d936bd39d2b02b3175c45d71175c6e1231dc138c14d1111f1791380bc03bc11d4d6fc5f8413d8e3322c9173c5dccae84e05f05e84ec0ef012327913b0b803b03ac0bcd3d8957838acc5cf147630dd07109134c4ef52e5a1092b5134c50dd63f6285d40db168dc05d711233b917a17513b03a),
(600,0xfa0bb0b90b8c14d4dd8bd18e4810f0b4c49d0ad8f490303d42db11f40f50b6c4a0f60b6036c4bd082731c2d82d00e80db143c6c50f60f5c443f110fc443f1baeb848cbdc7e83e40f00ef073b6b949157663940fd4b2072f31f40f6c4d287d311f4c47d31bae8331fb03c03bc1ae4a1c47ed1dab4442dc15d9bf1031b1790b903cc14e9d8f267437517c0ba0b903cc20e19baeb8c42dc15d9bf108fc3477f82b862ebae1de2ba17903cc19dcd6386b92875324326f94d25f744b10f0f5c4ad8f1050f6036c4bd081472c6cf11cbc6ebaeb9cd06ec5ec3ec3e82ef04f3454d5bf18e503cd2f42042b12333f62851f41720f5c51d874b7309d060e01f0807c1d2b0333175036c4ccc5d71175c6e11d3b84320fc03cc14d18e117341790fc0bc03c03bc13d11d4d6fc5f840cc8a10e274c4dcd5dcad8f2c968dc1a370baeb8774440adc3f304916fc5f863942e4754b634fd8a247331333c443b14b45773c43314754b63492b3314dcbd081f40b60b4c47d02db168dc2eb9cd1dd03f03ec3e40ef063844d7732ba17a0fc0f803bc0dd1bf105b528acf137247630b0b6c5dcc7ecee45e83f00e7033329cecdd94dcbd0848733168dc0ccf1372476314dc82f52b63c9cd5),
(85,0x240f0806c201f01750b4037036c4bcc0df11f4037c4fd8a175037036c4bcc92321c61601f01750b4036c45d42d00db11750b4036c442b1109175c496748f2432)
]
set_option maxRecDepth 4096 in
set_option maxHeartbeats 3000000 in
private theorem cert_ok_39 : (runCert 39 39 22 19 11 false noStub 200 ⟨0, 0, certBlks_39⟩ 0x4000000001 0x3ffffffffe).isSome = true := rfl

private def certBlks_41 : List (Nat × Nat) := [
(600,0x13a0bc0b707d03ec22ccbcdec87f04f42f02dc1f40fb08b32f37b21fc13d0bc07d03ec10640e708b37b21fc0bc07d03ec10c8f5372f4222cced07f07e44f42f02d01f40fb083a5c53b41fc13d0bc07d07803ec07f05e84f42f01f40fb05b71fc17a0bc07d03ec10c8f1211fc17a07d03e039c14dcfe08166e5fe8bf1685e6fe578384785f0cd01f41f00fb06f497207c07bc1ed05f01f01ef06f497207c07bc1ed05f01f01ef01251dec049477b01204383f917cc17515d1240f15bd14dc4f01f01ef09fe685f19d8be01f01ec0fb097d64b17c33407d07c03e03cc1fea0ed6b9dcc5f02ec2e81f41f00fb0579152f1d63407b3351fc0bb07d07c03ec23f24f58baebae39ac1cd00f80f7083b87c597d95d1df19e123cb150f54e5c10c333c4bc9bf95e0e47623530ed25c9cd47f04e82f301257351fc13a0bc0b7c0495cd47f07e42f02df05b83c86b34741fc13c13a0bd0bcc27f9a1e010d1fc13a03e039c1cf57e10baeb8e6b05f8639416e0f20ef92e9b10dc6eb925f05b83d4ddbf8e1dd0b707803e03ac1cf57e18e50225f51e59baeb87787f01f40fb073d5f863941bdd6e0f211d4ee15274c4ccf13f26fe578391d88d4c2f3175253dcd2b41c6cc40f2081),
(600,0xf7003c4381f90bd03dc20ea2f1715fcc7e85cc2f42ec0f704f65f8252cdcf506fe578387d711f5c6ebae7f417c17b0bb03dc1fd05f05ec2ef031d113c1bdd5635527edae1373d5f840f2f32451f5c47d717b417b0bd0bb0ba07cc2e31dc0c77012517b07cc24e20ed650f12411d17b07c03cc14e8b6b84dcf50145cf1173c4c742eb07b47f417b0bd0bb0bac0573d5f840f4f6259d47e44f42f42ec2eb0baeb85ec2f42ef053573d5f840f245ec5e84f42f40f3027353a2c54f68bb93d61bf95e0e4bc751d88d4c2f3c4bcf1baeb9eccfdc8ec2f01f40fb011e37823b0bc07d03ec07788ec7ec0fb06346755545f677c4915b83cbd0814bcf12f3c6eb87785f05e40fb01de17c17903ec04810e05f05e40fb07f95d4456e0f2f420510fc443f1b87804e80fb01de17c03ec16cd44477843c5f00fb05b83c8163c8de0bcc2d01ec0f80f302c43f110fc6e12217c03e03cc04810e05f00fb05b351fe4f4772c52365ddf1210fc443f167623617c17913a03ec0fd8fc87e45f05e40fb05b83c8159d8be0bcc2e82d01ec0f80f302e2ea5f5910fc443f14b717c1770ba07d07b03e03cc0b160e63f08e5873d422ccbcc5e87f04f44e82f02dc1f40fb08b32f317a1fc13d),
(600,0x4911de10e1380bd03cc13d4f2c51251de1100b4078c18e4843203c4381fa1f917a0bd039c1773d404382d3110ec443b1b8c16e11fb8442e11ebb073d4106443b05b83c814488474bdc4f42f42d00f303f52d8d934bc75a3b068ec0ecc7d7147477a2c5237521cdcd47e47f05cc4ec2f42dc1e70173078c41e31078c6e7f33b917a13bc1fcdcd4ee44ef05f450f7b423b17a13bc14dcfe086b577c4857351f91fc13b0bdc14d08d05ce1f0b679456173c45cf111fb4416d38eb7077c48f11db4416d38eb703f267944c742d01e41e3053763921cf57e104f625bf95e0e1f5c447cce85f05ec5e05cf0144947785e0cd04e00eb0484944804601eccdccd7012511f17b337335178173c0593d607d42e3168fc21cc5f05e04e01ec0f7033a17c13c13803dc1fe53d4f2c9d312f34382458bc5c9d3168fc1fccce87e85e00f40eb0bae7f44f217c17b03dc1ae13412d0f2459725b51f517313807b03dc21f0b9726761785321f90b803d03cc22f1783b587d711f5c49d312f324543d53971fcc4e04e44d82f42ec1f00f707f31381390bd0bb07c03dc07d717f31391380bd0bb07c03dc04945ec4e42ec1f00f702f56b84d23c9d312f34f62451f5c5fcc7d47e82f42ec0),
(600,0xc18470611c2eb8c73031cc04854d51e04f306145734d11de1113f423b13cc12121b443ed1dcb708737b34723f423bc12b9ecd3e0fd08ef04843ed312b708fa465f1a7f95eeb8e6b039ac18d14d51e08eb06145f54e5ed15774ba6ee4b83f63f423b1f913cc1be928fb479656e0f24bd08147d71173c6ebaeb905f031ac18d14d51e04f308b660772dc23ddad1bd5fe57515ce7ed3679456e0f24bd08152f1d1f5c47d7168fc07d718b323a1fb1f50ba07b03cc112c921a3c5cf068fc07789ec4f05f3031d1cfc1ecd3e10d85f04f308fa691bae31d113c16d50d89ec5f308788fa69344fe1624bd08147d41e711f5079c5a3f0b89ecfd85f04f308fb5b83d1e492f42058ba65a3f068fc1a3f0b849477b01251dec049477b06745951251de112c16cd44c47a2cd2c85ec4f305b83dbe892051e21f50b407b03c03ac19e0b1251de1d013803ac05cf112411e1d023a1fa03ac0bd08153c8fc9177c49a3f068f0b4c052785da3f068fc1a3f02f35f824583923961cf501257356761f903c13bc1a3b0611c1ed08ec5ec5e84ef05b83c89727351f517713b13803cc0b15cd59d82d13e0ed44f04ef09bd69a3b068ec047ed38eb7067613b0bd03cc0440be04ec2f40f30),
(600,0xdf031d110137c04844405e85e44e81f7031dc0c77031dc17d92453d16dca3455b517a4f843623a0b903ec26f5a68e036c0dc96e0f73d63940c708d84ec1e7031c23613b079c0c708d84ec1e70275c4c708d81e706344953ca5f43b813c13b0b907903ec26f5a036c40db1497036c2e31cc1ed11dc8ec4ef083a5dae4a7b47f43b817a0bdc18d0ad8f55267944dd452b5075c4fe1631d079078075c0c742e41e40db05b729cf57e18e504f6254ddbf8e68f108c1a3f02f32b4c4e6c4440e7039b112039c11ccf5f66786b948a611c07802e81ec1e40f80eb073d5f863940fccac89110c584701220ba07903e03ac13d1cf57e18e5025844423043729fe8fe21f1634488bd40f84f41ec0f301220b907b07a03cc0c742e41ec1eb05b83c4884348d81ec1e80f80f3034a6350b93b60bc07b03cc22ed0e587742f59728b323b07b03c039c1af6610dc4ad31bae8b30bc07b03ec17d5ce9397d34c74bd42f41ef037273d639416e0f292e19273c44884344e02f41ec0f3073d5f863940ac93d894745376fe385d0b335207d711f5c58470611c2eb84812dc8ec4f01ef01204b723b1f913cc0486d1dab70121b4772dc1ad176347fb5546fa499e514f55b83cb248611173),
(600,0x289d31274c61cdcd49d04ec2f41ef0bae3f83b913b07bc1ad523d6dc9d02f41ec0f7083b321f165345f744bbaeb8c73031cc04944700f7083a8bc5d577397207c03dc1ce5eed45b56b9491325c9cd45dc4ec2e41ec0f00ef03322cfd8a138036c51e5910ec443b131d10ec0c7443b06b67fb559e122cc742e41e705b73f628bd00db14b35043b112511d07903d03cc04745ec2f40f40f304723ddd0ce81e40f40f306b67fb55ecc5ec2f41ec0f3063547477a50b4b32b331cf57e104f66fe38dd4914dcf1373c58470611c0dcf1b847c9ec8ec2f01f40ef04cc704470575679457d9ae5be923cd289611075036c0510f2b4c506473f04191cfc077c1e40f80ec0eb07738b307d03e03b03ac0e6843f057567944f4f434a2506473c1d70110c447c4405f05e41f40f80ef0347810d89ec1e40ec0eb037524fd8a15a3f068fc04431b93d12d8d3f62852785dcf58e50110075c58470611c1847037524543728fe16611c18470611c22cc5e85e44e82f01f41e80fb08b317a17913a0bc07d07a03ec047a2cc5e42f01f41eb05b55f66b949134a15a380db0373036c4737131d07ac0c73031cc19d554f345ae4a11e1cd23b1790bc07d03ec0ad855f648d5b83cc744404),
(600,0x2b817a0bc0b903d03bc22ed83844318b343217a1790bc07d03bc0d8738b34392b417713807b03bc0b4777f44f84392f60bd03e03bc12e5a31d11210ac04431b8c77031dc077f067577955eed4493d0d31d11010ac17dcb4442b14f84b9699d4ce8ae02f02e41f3083953593d60eccc5b74184442b059010ac04e01f1bd55dd0e4ad00ef08b24b85772b82b417703bc12e1bd55dcad01f00f40ef06752f907b03d03bc04804401ec0f40ef067848dc97dcb311178c52e4df9a9e6f16dd03be6c42b110ac6ebae31cc047cce81f40f70779557d96d5ae52354e4c9726767352b213b0b907b03cc14d17dcb45bf8e43d4fa70fd8a68fc1a3f01251201780ba07b03dc04805f04f02e81ec0f7012017c13c0ba07b03dc0494478be42e80f705736b84d13c494cd85e02e81ec0f7083b87c5aebae27b17c07b03dc1ecc5f01ef063577a516d1ae13423ecf47966ebae7332f927b13c07b03d03cc1367944f43d5397184701251780ba07b03d03cc1ad25c81ec0f40f301251de1d0c18d5de944f245cf503f46786fa489d314774388bc5cc2d844427087243627b43927217c07903bc0443131d112c0c74443067944c1e110943907b07903bc0b6b96fa49cf56dd7e103f6),
(600,0x47723b1b907d03ec126394125c43705b83d3dcd2f4336449c85c94dc85781cad466fe3a027074cc1a3f068fc048c5e04f42e81f01ef07352f913c0ba07c07bc05f04f02e81f01ef011e17c13c0ba07cc15d1273d40f1e017813d0ba07bc0fcd7dd17b42f99722f313d0ba07c07bc1afa712560bc23f24f581e250bc1fea0ee1f1634c68ec1847031cc0c73031cc0c7306b84d245fd18d4ed8cdc2f40f3061fd11c82f40f40f3073977a51fd0fccee0ce82f42e80f40f3054f10ec4c7444c43b06b84d2cdcf503332f5c51de2f173184707f47354320bc0ba03e03cc107f47350bc0ba03e03cc10c91ccf7f42f513d0bc0ba03e03cc20e91dd7121b472ed38eb707797fb54cc8d6fe3872f110ec5a3f012512013d0ba03dc0494480fcc4f42e80f703dbf8e30cea2ccbcc4f42f02e81fb097d362cd9d84f44f02e81f80fb087833868bcf11e250bc20ecc73443487c59ecd1e05ec5e04f42e81f80f3097737757b7c42f13f54775d34b864b61110ac0c74747031d1d1c0c7444b031dc0c77031dc049477b067577955348c7444705f47bb51117907d07c03bc12d5fea0ed634c1e210a17713807b03c03bc0b178c5ad05e05dc1ec0f80f00ef02e6f52e5a97203c3b6),
(600,0xcc9cc8ec2f01f41ec0f80f305f635210b1b4c52dcc4741744362d4dc868ec1a3b0497111c2eb9ed1fd05ec5eb06364d27f44721bc1ba17b17ac113c91525cbd07d45cf02c4898cc7e41e53e0edf04b77f41bc17b4f817a173c059bd6847ed1c7b4c4adc1a3b0611c047ed312b701221111bc1ba0bdc113c91222f41f50bdc09ce1f0b149d96dced07e45e82f40f305dfd12e05ed6c93d02f41e40f3065ee561f5c47d71baeb84844705e82f701df1b90bdc17d149fb6364d9e513cbcc9152f1d68ec1a3b07f37352761fc1fa1b90bdc1fd1cd49ec6e86e45ec2f707f47351ba1b917b0bdc14cddf123c77c4389d87f06f06e42f70679457e0914bd9041910dc106443701de2f30ba07d03ec10d8b154d51e07f06e81f41d80fb08fc61fd1cd4dc87f02f01e40fb02f317525ecd7d8ed07f07e42f01f41d81d40fb05ced16dcdc87f02f01f41d40f80f307fa7b9593dcd1b4077076c46d311b4c6e12511c17b0bb07c03dc0494474ce45ec1f3012533917b07cc1ee60ed663550f7f333927b1fa0bbc18d8fd17e096b84d010cc53dc9d4d1f5c4dc89cd0d8b151d92dcc419078077039037c07d717351f91fc0bc07d03e03cc13dcd1f5c4dc92dcc4362da3b0bae11f),
(600,0x76c18d8fd19e494773b21bc1b907903dc14d20e8bde2f176b84d174cc0bc89d4d4b730574cc0e36d1dcb7038db4772dc0c7043b01de1bc17907dc0fc8d7734f31bc438332c20ea2f1740c14c706d02e01e41d70258380fb060e03ec0c682e01e7012211c4f817a079c106443b05f840f3752455756b323a1bb1b417807c03ec0c9bd68dd31374c5dcd0d06f02f41f3037417907d07c03ec1fe8d83b3057f327b5b70bd0bb0b8079075c097b93f8584309db1373c6e11e1bc3b617b0bd07cc16e0f4781790bb07d07c03ec0fca3f0d93d306d314f63752454396183b060ec183b07f47b43b827b0b8079c1fd1ed0ee09ec5e81e70419c1067011e3b81bbc1ccd3dc6ef08fb65577b4d1c97e103e77f43b84b73b61ba17a079c10e582451cdc4778de41e40f80e701dc0bc07d03ec07707342f01f40fb0450c8f247787345e41f40f80e70275157d8d68ec1a3b031d079039c04962cc6e85ec5eb01258b33f31ba17b17ac1131d10ec17e18e503c914c747341d40e705f635cedaf6631d079236039c21cd1d62ccde85e80e70611c0c7444305f863940dd4915cd1cd53d0ee08d86f00e709bb71ad5ee4fe16337489cf1baeb84892d8be09ec2f41ef06364d6e0f25e),
(600,0xd1fd09d87f05e81e706b33381fc17b07c03dc11d8c1c5266f5a4190b8c10642e307b47f41fc17b17a0bdc10670419c12d0c5f8247151c98e504971cdc125c7370275150c8cc8d5b83c1df12b4c6e305b8c1ee11ebb063942e4344f7347144947788d87f01e80e705b56b948c7441c2e41e81e41d40e702525c73441f05b81763cccca808c1fd1cd59d88cc7f02f41dc0f00e707f47356761fc0bd03c039c2eb906704f40bd07cc20ee1f166364ddf12419c12cd7e18e5030dccac89497307c13d56e0f1d1d05d0b537220230809c1d33068ec0fcf17f43b833a0bd0bb079c106443b05b83d7e18e50611c10ccfd1230dd49611075c044318b33b82b517a07d03ec13d1de4d31d0b907a079c17e0dd4963940cccfd8a5372f42051f856027068e075c1a3b0611c1cd49ec6e85ec2f41ef01221bc1ba0bd07bc04886f06e82f41ef031cc15cd8d93499e515b73f82760bd07b079c1ee61f16bae7f473517b0bd03cc15c98d93491d1de943c9611c2eb90630419c047d2dc1f40fb08fc61de945b73b90bc0ba07d03ec21f161127350bc07d03e03cc1de5fed54d24733c9d4d2f5075c51dd74362c6d01db11b4076c443b1b84944705ec0f40f305733d4d10d8b31c113),
(600,0xe705f86fa25df12535639411d8c1f40b6c53dc9d4d1b21da3c417068f105c1a3f0373c6e419c1fcdcd45f01f00fb067577955138db4772dc1ae13535412dc6bae419c17d9df12535406c91d93dc763453547817907d07c07703e037c23f24f50e5834c68fc1a3f0b906705355f8639412d11d8c1da3f03341f218dd495b82b63cbd08160270809c1a3b068ec0ccc7d7147630b68ec0ccf1bae7f433927b17b0bbc18d9ae135f8412d0f47630bcc9173c45cf1173c6e418c0788477067487c594d17dcb12203c2b827b0bd03bc17e19e4973a4d1425c8ae07e85e85cc1e80ef05b577c6b949dce5c85cc2ec2e41f01e80f40ef043347630fd8a1ccc6eb9cd47f02f01f40f80f305345f745010dc51ccf3322e2ccde87f05e82f02d81f40f80ef04343f6293dc9d4d1c50b6075c42db1611c02db1611c2e4f723b0bb07c03dc1ae1347630977c1c57b337a23b0bc07d07707503ec17d8d4a023074cc1fcd0dc9ec5e82f41e703752454190b80b6077c074191100b8c04401d71110c44844408ec5e81f40fb03506444305f837525df0714ccd2639409d3127b7f423b03d17b17ac0597273527617b1fc1f90b6c077f41fc17a03d4f823ac125c9d01e70497178079c1e),
(600,0x7b07a03d03c03bc0dc8b77c4761c6dcc6b948fd8a68fc1a3f0611c2e3f44b7310d8b19a3f068fc2e3f44764b73062f31c2db10b6c42db1bae1202b827b1bb17cc0480ae09ec6ec5f3031dc04849ec5f308397f8616d50e49ec5f307f693b6965448044cae09ec6ec5f307bb5111dfd0ce09ec5f02ec2d80f40ef0313dd0e49ec7e85f05e00ef05b447965ce935f8406110037c58440df0110c6e1251dec049477b01251dec19d165448c4490e47eb07bb51ce931e02b81bc03bc13c99e51184947e82ec1e80f40ef04761b7317e1077c1dae5be92110c5847043618cc87ccb3f628dd492b4037c58470037c584703332861b3432c40df1bae39bc0484ce85f02ec1f70779557d92535320c8de88d86f05f05e41f40ef033318a1de1bc23517c17907dc12c96d0ad136b347437a1bb17c1791780b907dc23ea7f9a358e50458470037c58470333286110c444311e111c1780bb079c12dcc18c746cc2e41e81e702aebae7f45774761bb07ac19e5128639b1b31780bb079c0c9bc4ba6c4431110c6eb847c44c9ec6ec5f3073a4d9e5131c112079c16cdae5be927bb286335517e18e503752444041f1107c441f1b9fccce85f02ec1f01eb06b929fccce88ec7e82ec2),
(600,0xf40fb07fa4f734a2721cfe0887c5a02703f3232c4bcf1611c22ccfdc8d82f01f41e80fb04733ca611c0fccac893482f31b2c4bcc6cb12f3c47892d89cc1e706fa244847ecfd0be08ec8db027221df1ae522984441b03f53774c7809c07d711f5c584701255b75723f80b9079c1bdd3d4f2892f3c49cd3dcd1d8444230077c58470bae7b32f723b1fb0bc03ec12675453dcd289c873f8221f167fb551c89cf1077c47d712f3c53dcd207d71373232247472232c51c86cb1106c6eb84887e46f00f301e0114c18d1fed56b96fa4898b31fb1bc1ba0b907bc09c96e08459d93d4f1e2ccdd8bcc8c82f01f41ec1dc0f80f306f835eeca77a5202702f3c6ebae497c0c73012047833903ec1812511e03dc1ad22f176f877a502e81f00f80f707fa6f683b87c59357567944d3f424acc81c6077c51d874b7310d8b19d2f068fc1a3f01f5c6ebae497c05f01f41f00f80f7083b87c58478ce45f01f41f00fb05b3635515d1df1240f4f7351d8c2c7373076037c5a3f01f5c4bcf14f7350d8b077076c51d92dcc1c610ac4ad3110ac50d8b181d82d81df11c1df1611c01df1611c2e8b31bc0bc07d07b03c03bc17dd14f734b77c1c61101f4076c5011010ac41df117c2f807c),
(600,0x7903dc0fd0c7b47f423b23717a079078039c0cd4877c48bcd3d8dd491b22b4103cc55781dbf8e808c20270807c1a3c41f068f107c07d47cb11f51f2c4be4be08ec2e41f01ec0f30b906701e203cc1ad9fed54cac97e1be897b42f823b0b907c07b03ac13d56e0f77c494d58e5047630b1f40b6c443f1baeb9ed08ec1f41f01ef077c494d58e505b83d1d8c2f3c4cc90d0a2c43f1274c51d8c2f32b2253ddaf8d9c81da3c41b068f106c1a3f068fc18470bae11f27b23b0bc07d03bc136b96fa49fd1cd42f00f80ec0eb04f3575679456e0fbae31cc0c7306767bb51ae5be923ce6843f0575679447801e40f80ec0eb07fa7373f8593d18e50373c52d90e17248106c441b1106c6e1e01f91bc0bc03bc15d59e5be898b33f71f91bc0bc07d03bc09c96e0877c6b94913d0d13dc734a2b41b40b6c4dcf1baeb8e6b0575679454d57e18e5034fd09106077c51d872b3212dcc809c0bcf1497c1bce2ccbcc8d82f01f41e80fb034a49710827307903ac092125c1df0497077c125c1df0497c125f0473353d4f2884971f507903ac0dcc8c891e02701f5c47d71611c2eb84887e46f3077c6b96fa499e514f53ca24bcf12734f7347611108c01df1611c11d96dc7f02f01),
(600,0x34c035354780f61ba13b07d03ec1873513b3b42360fb07d03ec1fe57baeb848cdd84ec1e40fb025ee46112cd6dcee43ec1f40f80d300dfe88e16106c441b1034c441b1497106c0c701e7031cc04746f01f7087a8bb609d065f46b75115b82040d2f1d4323323c8d03d41db12340f5076c44348d312f3c447ed484b705f6474210d868f23762f413b07603e03cc08d8fd4377c6784843322732d3dcd8c6c043b110ec5dd1fd13e03f03e01e00ef0bae12511f23a1b90fcc049447d1dc3f306b77bb513444944804388e07e43f00ef03d8e502062341f5076c4b0f5c43d711253380fc0f507c03bc16d98e11190cc8ccc2330f5c44386cf11c6c4fd50d8b193e9c2330f5c44331bae419c22cc6f03ec1f706b77bb518e115b83cccc8234c4cc8fd4b190d13dcd7cac1a3b012511f0fc07a03b039c11d0fd4b333376216d5df06d52809c08c86d090c4d0a905c1d33068ec18470b84947744e44e00f705b65f7453d4f77297217b2f417807c03d03cc12cdcf5032eb84744ec1f40f80f305345f745cf5010dc51ccf3324f734b68ec2ebae11e23b13b07d03ec17d9df12456e0f1211fc17a13a07d03ec0fc9cf58e504f734bd0cd4810e035c443b112511e3b513907c),
(600,0x497c0c73031cc1fcd2dc8ef08bb6176b75134742c9d067b447223b1f913c13b034c0bd4f4f76764b823b23713b0f5034c24f192040e5c84d83f16dd2cc6e41e00f301f5034c65c9cd4ed06e44ec1e40f301360f5c5a3b07f33b41f51bc13b0fcc0b7b92741831184441b02f43f82116b55848c4787d4ed47e84f40e7012511f2783b50fc0f5039c0494478ed44d83f03d40e7073d1039721f91fa1bb1b913d039034c0bd861251de1103b513d079076039c0fc91533420240d70611c08d31611c2e12511e2370fc07cc04943f01f307f423b0fcc048f07353b9c1c4f74b823bc198bc5d46b587c598d934742c921eca5c87d84e44e04d81f00f7023511a380d702742f53c34331b731df12035034c40d40d3131d1f613d07903e039c0c747d84f41e40f80e707738b34391b913d07d03ec1dcdcd48d46e41f40fb031dc0c7706b751cf4cd44639209d060d1dd0e0de84f43ec1f01e40f80e705345d1420c92dceccde8dd83d81f40f80df08f23b413d13b13a03e037c0733111fb4e3adc2e11e13907c03e03dc16d9143330911fb4e3adc0cdc9d060d9d84f44ec4e83f01e40f80df097d65ecced08ec6c84e81f40f80e700f633520477c4906441b01de0f607d03e),
(600,0xcb068e103c184440f0103c6e418c106705354b72fa07d03ec21e985057f37352fa13b03ec19e05c845b73b60f207d03ec1fe9ee61f167b32fa3b80f207d03e03cc18d1fed55f54d1ccf36ebae7b423b13c13b07bc0c7044b06b7517d535b83d9e04474174376210d8b2b5337489d060e31b010e136035c44380d711f5035c50d8b1b4076c48c93d89184234136c60270234c5fcdcd4ee49ec8dc1f01e40e70bae419c1cd4ee49ec1f3067487c593535639411d0b248136c44db1136c4494474ce01f01e40f705345b645cf502c8d44300d41db1035076c5dd1fd00d53e0ed06f06e43f01db0076c6e2f4439213e11e0ed06f06e43f01d80d708bb11dd984d1274180d4ec80d310353b2c5cce5c80d53e0ec87e43f301251dd1393b22370fcc08d7177413d13c0fc07cc04944804f43f306b73352044747f95d46763b71bc1f913b03d039c1dda1e9810ec443b1b9dcc4f01f00f7031dc0480fe4fe04f305d8d5467473d411d8c11ee48e161843b110ec4c708dc1f01e7041910ec14d50316e086361361b42532f53c31f51b2c48d04db168e106c07d71b9cd4bd07e44f04ef03d3d891f5c51d09c886782c61125c4443d40d304971110f5034c08d04db1497111c2e),
(600,0x4778b313c07b03bc048cce01ec1f00ef031d3f313c07c03bc1dd04f01f01ec0ef07b477413c07c07bc14d112cf30a8b337937303b2f20fb03ec0d73213c0fb7353b81bc13907ac1c1253b707c07b07a676c1dd06f01f01ecfd84f3047507c67613c07ac0bdd9d84f01ec1eb067613c07c07b07ac19d86f04f01f01ef01251ddc15cd7d5ce9344c2d4d8a3cad99d8ddcdd4bc83ec0fb097d364f1910c0f8c4bcf177403e1ba0fc07b07a03bc11e0a12511710b3b61ba1390f807bc24f4c2e2ed87745722f413c07a13a0fcc1dd06f04f01ec0f7047797207b07a03dc11d4fe44f01e80f7077413c07b07a03dc0bdc4f03f01ec1eb063844b3ca1252b64f23b72f403dc1ce547743732b213907d03e03dc1fe8d31dd0bd04f04e83f01f307744f213c13a0fc07cc1dd0bd40f8bd03f01ef06b49723322f40fc07bc17f0c2ca73763b884331373c4433110cc4495dccfcc3f01f3031d11310cc17ecd6b873a4d8e1130a2fc85ee5674cc0438ad313335b729cf4bd90373c6ebae419c0c7307b33b82fa07dc1fed56b7518d4be81f41ec0fb087a8bb617d535b83cd4742c43b1bae11d8b30fb07d03ec0c7705f46b7516d1344fc8d73d2f663940acccd4817211a383d83),
(600,0x73053563941ae1344d2b33082b4c47884708dc3ec0e70b84951dc6ec1e80ef0639404885e41e80f80ec0e7087b34a225c8ed06cc5e03ec3e80f708bc320e9774cc043b1bae31cc0c7305f4515cdae1344c704385e03e81f3053563940c10d373c4cc8d20ad8f15833060cc043b13752b60fb07a03e039c0d33328860cc047c0f8acc3e01eb02847c6f05e48dc6cc0e702045d3cced03ec1f301bc4f32370fb07c039c0883a5d9d08dcec8cc86e85eb08fb2b63c558dc1637058dc11d40f85e81e80e7053b3f628815dc86f05e00e4cc81f00ef057a323d9e10e1b3c443b10fa9726754f723717b17a039c089727f46751b317b17a0f807a03bc0a14df6593c64dd06cf13741b3c4acf11201792371bc1b30fcc081251201133741780fc07ac134774744731bc0fc0fb07cc20e972b3c46cf11b3c5dcdfd13c86f05e85e307737f44f21bb17ac0ccdce8a6744d020de9f374c6ebae1251201d3c1dd9ae137fa364f4c43920ae1844574c036c08e0f7b959f2b010b036c4bcf1bae12511c17b03d03cc15cdae133cdc8c6b49722b20fc07b07a03cc18e0fd8a5345f744510bc6ebae8b33b60fb07d07b03e03bc1ce935b83cd333291d05d084362ded1dd04f01f01ef0),
(600,0x2b507803cc1612560a035c049582b012560bc04944744e04dc3e01f01eb03f62846754b83b923417807c039036c04d48155e8c0353b32f4c4fd8aed48f6784ec1e80f19d8dd4dc83d80fb05353746761790f603e036c11c99d85e44f44ec0f80db04f467617903e039c0434dcf13e0c85e41e81e00f80ec0e70292d88110e59d8bd05e44e00f80f00db02342c560c035c1833060cc20c85e44dc3e01e80f80ef028460cc0acd2d84d4814fc8bc8c2fa07a6765b237537217a0f607c03ec21ed71cb0f6c44344e00d711ccc4be0bd05ec5e44f44ec3ec0fb02c4348d314b633520511dd19d0acc3ec3e03d81ec0f80ec0db0296e93ddf97d34acc5d31138035c4acc4e31bae1255752b917a03bc1cf56dd8e5028bd0cd48144108c4acc5d3115dd0fe40f0fd84f44f04ec0d80d701125cecc4e01e00db0334495dcf808c2027068ec08ed3dcce09ec8d43e81f01e30313e13dcad49ec5e80ef033373a3f628bd08158d84d93808c2027010d108c52d8cd484f6125f45d4d479264f1974cc1d33010ec4ad31373c50c8f34ccca21d33031d2b30f807a03bc0a31d07a237039c0c705e03e80e707747f43390fa03e039c1dd1fd0ce43e80f80e707747f41bc0fa03dc0c),
(600,0x13703bc0a68ccf11254392f407b03d03cc0b6b497207b13703d03bc11e0a8bb60ccc5df17739722b91370f803bc2e1233b313b07bc1ee16dd04772c4951dcad40f40ef04332f28bc30a83a5c42719727323b57353b817713b139c2e7739727352b50fa07cc14e4c1251092b973507b03c03bc17dcb63829143d704389d3131d2f427413d13c13bc0fe0ee4bd09d04f44f04ef087c592dcbe8fe44f44f01f00f3083a4775cb5772b63cc74ad48dc5e84f7031d2b523717a13dc0c74ad48dc4f707b47f42b547713dc0c74ed44f70b849047308b95b5497d95d90e0ae705b740a8fa694d20e975510f8c50e58bae497c0c7305f46b751244484470438ecc5e84f30639415dd6e0ad8f2f433520dd454f6244808c0495a2b068ec044313333f628bd0814495a2b02b3138c44431110c58470433318e0a12517813d0f807b03cc14d17dd2e0b4449582f08fb2b63c568ec1a3b0611c04955d50c88dc5eb073d5b740fd8a14494bd48dc4f41ec0f304741744b82e5c8ee05e8ed88dc4e03e01e308bb43960cd48108d00db110ec443b110ec6eb8bd44f01ef073d63940f4742ca213dd1d45e85d04f44ec0db01446b54f74b64750390364b8138c129724755b55b45b2434),
(600,0x7b03d03cc13e1a3332f5c51de2f17318470bae12311c13b03e03cc1fcdcd4be84ec0fb0312b707fa87c5945f54d24733c48c474434ecc5dc4ec0f80f3073d40486d1cbb4e3adc1de5fed533234b31d30ac07884403ec0ef01e21100fb07b03bc0b1e23331781770fb03bc0c83a5dfcc0f8ed85e80f40ef012303e3b617a07b03bc048c428ccc5e85e01ec0ef030b8bb47862ebae31cc17dd8e1153930b7347352b21790fb0f803e03bc0d43d4fa72ebae12317907c07a03e03bc18e117fa34c1e210a17a0f807b07a03bc21f0b4b543758fd8a140d83db10360f6c43db10f6c4c74747012217913a0fb03e03bc12d8d63873a28568e036c0dcd6e0f4d131d2371370f6c0c744408dc5e84df0305b847ee10db847aec0c16e11fb842ae11ebb05b7292d8d15a380db03725b83dcf58e5031c2f52370f607b039c21cd7d22cc3d81ec1e80ec0e70bae31dc14cd273d63940c744480e705f573a4ddd04ec3ec1ec1e80f80ef04324b634f284dc3db13f887c591d05d0b33522027031c2372340f70f6039c125c3dc3db031d10e0f6c1cf58e5031c3b40f70f6039c1addeed42f2288d04dc3db13f858cd4831d1d0109c0ccf11e23332f407b03cc0b9726b45762b9272),
(600,0xc41d7111e1798b31bc13c079c0c701e70b87786f05e41f7034c7306793752456b7522cd1dc6f05e84f01e705343765d2dd1e08d86f04f01e7057487a8bb612456e0f1cdc5a3b0611c2e11e23b17913b07d03ec0c7307734b723b07dc22ed85726b7517d924735b83cd149d932b3184404cf1110133c444311213b317a17913a07dc2e31dc0c7705f4516d1331d1d0c17d9244612111017a17913a07d03bc06cca34531d114133079075c13d896756b517a4363b523a13613303ec14dda136133c44db168ec2e31dc0c7708b33f917b13cc20e97554cd24f62462b6151c8dc96e0f73d639420230baebae31cc0478de48ec4ec0fb054c7044b06b75135f6678496e0f349cf14f624acd0d864741742ccd48120230809c1d33068ec18470bae31cc18d9ae13452d15dd6e0f7739727351780fa07c078c12cd4d58e5030dd49110c584701e14362b517a07a03bc2e7f43b927b23a17ac1fd13c89ec8e85eb07bb51ce937b47f423b23a17ac13c94cd6d52458e5024ad314b627534cccfd8a2f42057cac1d33068ec1847073397207b03d03cc1cce5c81ec0f40f3031cc0c73031cc049447308bb93d621f164d5d1244c74c2f073950f31d30bc1cf506b56b433313c139),
(600,0x3bc19e1be921e24f82f707b03b03ac18e19e5173d5b74043322322cfd8a37524dcc1db1373076c4dcf12f3c4480be86f01f41ec0f70b8c73031cc14d4be81f7087a93d6141202fa33a07d03dc1fed5344947705ec0f7057337344fb8be96dc3e81f40f707fa34fe21f16b8fd51de2f176b86f94cb68fc1dcdcd4dd05f03e81f41f00fb077373537317c0fa07d07c03ec16e0f354d4bd98e503082b41b3c442b1baeba2ccbe41f41ec0f80f00ef073a4d7dd8e1134ccc84362cfd8a6110f6076036c0cdd2132274187cc50e4170809c2027074cc0ad31baeb8c7445b077433a13a07d07c03dc1512017913a07d03dc17d1eed46b84d1350ccc2842f1bae12567617807b03d03cc14d17dd131dd05dc4ec1f41ec0f80f00ef033234a4362c42c1eb143d71d3302f3c6eb84944705ec0f40f305736b84d4d17dd1372310d8b2b63c737168ec18470b848c4704ec0f80f307f37352fa13b03ec0c4adc1fea1f1650448ee0de44ec0f80f307fb557d534733cd6784362cad4cdd2076037036c41d80df12b3c442714362d2d4ab9dd06f04f04ec1ec0f305342d0c8cd0ad8f5769724771b913d13b037036c14d20e8bdd7679453d8dd49185808c18441d40db0141d71075),
(600,0xc07884744e701e211dc078847706b84dcf5027b47843913c139c24f583cc104904756dc8e80e40d703f8221f167f46f223a03d17c0fd03cc2e6b47f417c1390fd03d03cc0c7f47352fa23a0fd03c039c0cd48113e5b2d8449d30611274c18470611c0c73031cc0c73011db4c4adc25f1a6141de11127b23b13cc135b83cb33520431d11043327413d039c106fa49a3f068f035c042f75d9e51110035c40d718f22f827b07c13d03c039c1ad90611c18440d70107884404f40f00e706b6417dd9e51110c44431611c0c7474306b65f873d63940810ce9e035c53e52e9b7fb2cfdd5035c40d71035c477d3cc9ec5e00ec0e701df4f327b17803bc0c7444b01df4f32b927bc0c77031dc04854dd3dc9ef069957251ee1733521fcd3ccae49ec0f40ef083923960431d178039c19d14cc4dd673a4dbe92400d71035c477d1cc9ec5f05e00ef01df47327b17c03b035c16dc473a4d0035c4495cd51dc8d4ae44df07739727352352b9137c04912d91dd0d84dc1f30b8c73031dc1cdd65f457623bc23e9a8bc30c77073d5b733510c744f706b45b33355085d57b477223b4382b91370fac14ede40c747445e3053243273a4dbe92638679444431611c2e12327b4392b907b),
(600,0x35c6e31d112039c19e16dc49722f807c07b03d03c03b035c1ae0c6f973a4d240428ad03db134b110035c4ad03db1110c58470b9dcc5f03e81f41f00fb077317c07d07c03ec077c5f01f00fb067577955eed4493d1cf56dd030ad314b6335204343db10f6c44800f85f04e01ec0ef0b8e6b039ac078306b67fb55eed4678484805f01f41ec0f80ef04b634873d5b7404035c40d71b906701222f817c03cc1ad9ee9fed5535221cdcd4ae45f01ec0ef06785b723511240dc8c8b32f823a2b407b03c03bc0788ad04e01ec0f00ef0611c19d62cc8e81ec0ef04b25b7422cc1f41ec0f80f00ef04344b634810c747404280d706b831be5ce935f72d8e113f629a3c0d70274c5a3f0274c4c709d05e01f3053563940c21a3f012511d17813913807c03dc1ec89ec5ec4f04e41f00f704b43cc31d13d138c0c74bd44f44f04e303eebae1de27b23b13cc17d5367848f43960cd48101e31274c6e3f83352049723f817843327813d039c104b327b8b37f45b543707c078c22434138078c5987c58b0350f9c52e9b68f035c0c705e00e7068fc0c700e70b8c73031cc04854d51e09ec4f306144cc77073d63940f204947745e04e44d40f7030468fc1a3f012511d17813903d),
(600,0xec0fb0517d51ccf35ce8a611c0accdd8867810c744446e84e03d81ec1eb06b85bc8522f31b3c4bcf1bae31dc0c7706767bb515cd8e115f53cdc9ce8a235112dcc4c1dc1d00df1611c184702b4101d314b64f7347181df14b71353083f51cbcc4cc0df1074037c40df10f6c4ccca0f6c4ad0cd4420fd474f96d0d8b27419a3c0d7068f035c1d2f068fc07744e40f80f701dd13903e03dc0c77031dc0c7706b84d273d40f7734382f513903e03dc22f173047f47352fa0fb03e039035c12d882fa13d03d37717b0fb0f603ec25f5934dd01e31374c5a3f077437413907d07c03e03dc1fe8d303db13f833520487c5a5c9cd52c85ec0e45e43eb01e02f517913d1380fac1a3f0bae121b472ed1dcb7063940f7794b634cd48103d85e314366a5c84e16dd5c93c8bd85e43e81e3087c59fed568fc1a3c0d70100d71baeb8c7306b84d4d4c639222c8be90e41ec0f80f00d7073d110110c44431611c1dd01ec0f80f40f3031d1d0c18d544f273d40c108d922fa13d03d6763770f603e03cc15d65f593f3357dd110f035c472c3db110fc4bcf1bae1dd03e03dc1bd01ec0fb08b8635519e125b65f745a2f09fd3e6f1cf5030bcf14b6335204353e5b2cad00d71035c40d71),
(600,0xf5077c4743d709cf10f5077c4743960dd31077c41df1baeba2cc9ec9e08e87ec1ef04d9e5173d63940dce1f0b2473f859a3f068fc1a3f0611c07884409e01ec0f3073d639419e0fd4b6fa25df0737648cd48809c1a3c42302f32b4c4ad31373c5dd1fd03ec1e40f80ef04f473d639415dd6e0f2f2252d8d335207d0a11a3f068fc1a3f068fc2e4344b64f734a20768f133c1a3f068fc2ebae11d8b31b80fb07d03ec04762cc7ec3ec0fb031dc22ccde40fb07f987b5dbe1467555173d639416e0f4b64f73482b41c4373074c5dd1fd03f41dc0ec6ef0373c5dd1fd03f4ad06ec0ef0290641df02b41c4077c4dcf168fc11dc7e46e01f40fb04f7347113dd1dc3f46ec3ec1d00ef02a2f173f3074c47d31074c41d313f737907c07403ec077c1d00fb01d1b8412ec21ee2f176f8519d513c4373c4ad07dd335ee9507ac41df1b8dd13e8a1c4f5c0770f8c44944606e83e83e01f301251181ba0fa0f807c077c0773d120e54d64f583741f6137c5640dcf168fc2ebae419c1dcdcd47ec1f00fb06757ba551535639416e0f4f73472b3135212dcc2f3133037c4bcc4cf19724f64b54722f82f50f607b07ac0bcf1611c184701e211dc12dcde44e80fb0544892ccbe81),
(600,0xd8b24668f106c1a3f01f5c4bcf14f7350d8668fc0dcc6c892ccd4868f035c1a3c0d702f3035c4bcc0d7110fc6e17c07c03e03d03cc048c4781f00fb05b3635515d0f1201cb17c07b03e03dc16d97dd13048843c5f01ec0f80f305f663933521df19e1273d413dcd2da3c0d702f3375246c852b41c4808c20270807c1a3c41f0110107c584441f07356769721fc1f20f907c07b03cc04431b9ed25c88e81f01ef06f973a4ded0be08e87ec1f01ec1eb077c48a73597227b23a07c07b03ac0ac99e495b6454d58e5030fd4b1f40f5c6eb8e6c1e40e705775b83cc2f32b2252d93ddaf8d9c81e027068fc1a3f068fc09d31274c6e497c0e6b011e8b34771fb03ec1763550f11e10f07c03e03dc1df1be925755b667945cf504f734c244431110c5847012511d11007c03d03cc2e1251dec16cddf1231d110c16d91635504944401f00f40f306b67ba7fb56e4f94ba6dcf50309baebae1fb07c07b03e03dc048c4781f00fb01e003ec1ee9fed563551df125b645cf50309cd3dcd079077c52e193f52c72f3c4dcf168fc1eccbe83ec3e41ec1e40fb03f334b243d41df168fc2ebae8b327b27823a1fb07bc136794503f52c48c474de03ec3dc1e40fb02f34f73491c9cf1),
(408,0x9c2c24170809c20270611076075036c01d81d712b4c6ebae7f327b17c07c03d03bc1ae1367945cf56dd03752442b12724362ca373076c49d0ad8f4b7306158470611075c05273c4bcf1373c584703732c9198441d70611075c1eccbe8be46f06e84e01ec1d70611c0e6c44b07b32fa2f91bc1ba07bc0488be86f06e81ef031c111c15cd36fa491b92e11e5924e6c44b047367d275365075c53d51dd72c6158470611c18470611c2eb9ecc9ec8ec6e81ef05f54d9e1be927b32fa1bc1ba07b03ac23e97dd9e512c9185373273c62cd8cc6e13e0bcc8d85ec5e70275167f8d97c696e0f611108036c06cca808c1a3f0110c4443183217c17707d07b03e03bc13d0d2d6dcfd8a68f108c0dd4915a3f068f075c052b32f619cf58e50335220270077076037c5a3f0077c4fd12dcc1f5037c4dcd0)
]
set_option maxRecDepth 4096 in
set_option maxHeartbeats 3000000 in
private theorem cert_ok_41 : (runCert 41 41 23 20 11 false noStub 200 ⟨0, 0, certBlks_41⟩ 0x10000000001 0xfffffffffe).isSome = true := rfl

private def certBlks_42_0 : List (Nat × Nat) := [
(600,0xf164b341de8b7753b93f933317b07ec0bd4f4d4d9ad8ce0ccc4f02e81fb09bd6a3cd6c8cdc7e42f42e81fb043593d614149d05cf14f6438260ea2f1757838c78cd00fb083437813c07bc20d0de04f01ef012013c17c07bc2e31ec078306b67fb5541de17c13cc15d0f49015ed0de26ca3cc1ef06be9cb31b1fc1790ba03ec1d138c6eb847cfd85f05e40fb0423ecf6f42f81fa17b0ba07b03ec0b165f596f483433407d03ec1bd20d0cd01f40fb033a17b17cc0ce85f04e3033a17c17bc0482e11bb8432ec19e123cb1d4b846ee10cbb017c138c05f05ef01d4b846eec19e123d5d8b9fe68cd05f00fb0bae1e3c078f06b65544878ccd05f306bc3cb7b867d95016ebaebae1e311ec04785f309369fe69467849057b2c53f97dbd1dd07f07e45e42e81f40fb0762f17335c4cd71335c6eb849447f0125c1fe62f1777a51edd5d19e1243933717c0ba07d07c07b03ec103cb163f24f58433c50cf1433c448ccd02e81f00fb0b848c1f00fb01e2114c1ad9577a507f05f01f00fb053357449067617c3340ba07c03ec25f5917c3340ba07d07c03ec23f24f583e1f0b15fea0ed6274c4bcc5d4910c333075c4bc95e0e4f734ccc5cc1df15393fe711d88d4c2b41c6cc4),
(600,0xdcd1f5c49d311e33381fa0ba07b03ac1ed20d07e84f02e81ec0eb04f53cb247d711f5c5eca3cccd07f07e85f05e3041a112c106b05744f53d9e0b490274c49d31bae31dc0c7706f7553dc9ec5f307b68ba8fb6543cc7444b03f46fa49ae1340bcc9147d4cd711f5335c4cd49d312f324593d607d42e311f5c47d711f5c52e10e07f07e45f05e301e311e178c1ed05f04f307f94f53d9e1de8bb93c8fd15635512409d312f34382458bc5d0cc7d714331f5c50cf1baeb8c7707f46f427bc26f1b572635519d1ae135f8412d0f2f324583b587d4ccf11f5333c47847d4ccc2ec1fb07b44f71fa17b1380bb07ec19333c4ccf1b8c77012411d07ec22ea3ed9404904747394e05ef0a3c49dd4ee4ccc5ec1fb093883b5933cbe9d5366b633833313c0bb0ba07ec26f5a505333173c45cf1401c4c782e81fb031dc04904741fb08ba8fb64bcc58f33f83b91fa07e03cc20ed66b61fa0ba07ec16d5ad85ec2e81fb0160de5f26f5a5104b43d3d891f5333c45eced8cdc2f42ec1fb08f31f51380bd0ba07e03cc0b1f5c54d52cd014cd49d05cf14f6262ee4f581f5333c47d4ccf18f33b93331f90ba07ec0ccf112313807e03cc078f01e3c04997d50e306d94f73b907ec21),
(600,0xc17d927b39b23f41fb1f9c23f10e586b6537378039c17d23ea5f27f9a3781f903e039c21e5ed95d63ee5f592052f3450ccbcf123859cf8f10fc6ebaeb87745f01f40fb05f6a3c498e5073e5b83c847d57914be9d50bd0dcb12f4372c4bd312f3c6e31ec04841f80fb07f983a5c488ee45e81f80fb087c58b1e013a07e03ec17d0bcd153647917a13a07e03ec0be25f594b72f317a13a07e07d03ec22ee3f1851cf8fbae41ac12dd1e01f80fb08bb8fc6048ed38eb707fa87c597dd16782d4ccfc9010d0bac51f5d48510d234c4437110dc6e1de23b07e07d03ec1ece3cc8ec1fb01214b823b07ec25f596b57fa5901de10d23b07e07d03ec16e0f7f24b723b07e07d07803ec23f10e585f649df512f4154dc857838ecf10b7c42df10b7c6e39cc0e7306b57fa58e39cc16ccedd44916394080b7c42df11de0b71fc03ec12dd1e07f04ec0fb08fc61244c7443c0e703b24043f1baeb8c77063351ad52450c8e7fa23859cf8f10dc6e41a039c16e0f10dc54de8f8e212e9b10dc6eba0d0fd80f80eb08ba63941cf96e0f10dc54dce225f51e59baebaeb8c7701de1fcc25f27f9a8341fc03ec1eda2ea5f5951263941bddcf96e0f211d4ee153b4236c50e172f3175253),
(600,0xef040499bd07e44f00e708b85774ba6ee4b847965de94253d45d0b5b821cf8f3b3173c4bd312f4c6ebae31ec0c7b06b5597d146fa49df59e512f324510e1733b3c5073e3c73b11cec444713b3c4443153477d5f74503f52c52764c4384d82d3110ec4443110ec44905f45ec5e84ec1fb012411f17b07ec20cddd4fe45ec1fb05d1c98e506b617d17b17a07e039c25f26f5a7bc4dcf96e0f147d714746781742c43b1bae31ec0c7b06b559df59e515f86394047a3cc7f04ec2f41e7031dc04787f02f708ba8fb651c98e508f31fc13b0bd079c1fe60e90e1773e5b83c5b9ece3cc7f07e42f40e7073e5b83d1d19e05d0b4f66fa252537215e0e10f0b4c42d310b4c42d311de0b41fb13d03ec2eb8c7b01de13dc25ee6f1b7b317c13dc1fda3ea7f9a2057b48341fb13d0b4c1ad9fecb545f14d84f40fb05758ba2f897d652dd1e10e4de01f40fb07358fc239605df12365d6cd24500b4c42d318340b43781f913cc20d0de08d84f01ef0b84810e05f306b67fb2c7785f04f305f62f420555ed02d26ca3ccde07e706be9cfdc7e45ec0fb07b68ba2f897d652dd0e4de07e41f40fb05748fc2396124043f110fc6e31ec0c7b031ec1ecd5df097b9bc6dfe5755031e10f),
(600,0x7701261dec1dcd8d92dd0e70765f1a4848443d1e10e49ec4f3044c785f706b34b35986f56f443917d13cc22e26f12e9b43927b13c03ac16d1eda2ea3ed1e59b92c91cdbdd55135f840bcc916ebaebae11f27b17c17bc0c7708334f727bc23ed96f75544d024512411f11217b1fc03ac121261df1cf17d079c115374f81fa03a6b623ac14dd3e00e9ad85f45ef012611f11217bc14dc9ed0d85ef05374361fc17bc20cd0d87f05ef06b65371fc17bc15c944d224499ad94e0fdc5ec0eb06c48043dad8fcc5f01e7077d450165f1a1110b8c42e318334b21fc17b13c0b8c121261201cf13c079c1df515383f717d17c17b13c03ac13d5b15fe5710fc443f110fc44987789dc5f44f02e301261de17d13c0b8c0c785f42e30b9ed14dc7e708fa77d444854dc7f307f64725f8425f1a55be92676509153f1e111c44471baeb849847c5ec4f3012612013cc22cd2e04f308fb65fe578331f917b13cc27ee8f1d51ef136fa484984808f07e44f00eb0b849877f05384f8478c25f1a12612013cc1bd5fe577bc4c4984812dc7e44f304f26fa49477d67944fcf14b46f7549150e5810fc443f1bae1261204b71f913cc0c7b031ec1ad176347fb5524449848443c9e08e44f01),
(600,0xbae31dc19d9448c7443f0679453d1034a373c4c741e7031d2b4079c0d295dd2e9b111c44471373c52d8d290e171e00ba0b807b07903ac0dccac8b24bcc2e716b44f86b62320b807903e03ac094f80b86b653853723a0ba0b903ec1497c684449cf1111108c4dcc8cb112611f11107d03ac049047c2eb04732726782d5d17d9ae528fc34a4396043c9cc0ef14fc784348d04db110d234136c473711e13ba23c07e07bc0784434ee88f01f81ef0351d19e0b10ec4c744341e705f634bc93d9be899b27753ba2b823c1380bc03ac15d22ed0e586b948a5373843c2dc1d71111075c41d71bae41ac047c5f00fb08fb97d655c945f63449847c4485ec4f305f83756fa2521203f917c13c079c15cd2c8dcddf5163940737127653739ef132f42b615cf96e0f335204405cf11100b4c44442d311100b4c44431bae7f353727b1fa13dc15c9ef135b34ae31ec0c7b07b453713dc1fda3e9a556cd212411f1d023a13dc1ef1377d67946e57747623c23a13dc1df59e518b89bc4ba6c58f353723c1fa13d07b03c03ac20cc8f08e87ec4f41ec0f3031ec0c7b06b67fb556cd3c9be9267945de85d0b517e18e5024810f1f5c443c7d71111c443f110fc44987790cc5f44f30b8c),
(600,0xcb14f6396dd7e10baeba0ccbe4ae09ec4f00ef05734d15b75f84043b14f638dcccc8b1c9c54d91e5910f273136c473b1111c4c7473f05b75f840499dd4ee89d42f304325b54f638d1261df409c1de8b6767bb50cd1ae5be92245d8a73e3c4404202df1111108c44231108c44231bae8f33782fa13d07bc0b6b97bb28e7042305756fa256cd45f649183477537807b43213d0b803ec16d0ad1ef1340ad08d31234c6eb906b0575456dd7e102f2293d89537384444231234136c54dce8fc43960ad04e02dc1e7164d1100b7075c44441d71baebae11f0bc07e07dc049047c2f01fb067555ce935b55f66b949df5136e4f6375254dce1100b7c42df10b7c447c5f04f42dc1f701df17c13d0b7c19d555f66b949df514f436ebae1261dfc049877f08f35764f817cc1a55473a4ddf59e5139c112079c1ae5be92b877c4f42f40eb077d679453d94dce5f8375256dd8e50075c41d71075c41d71b87788ec1f81f7031ec1ecd5dcee309bca3e6d9d555f634c7b05f86793756fa25ae5277d456dd8e50393f14ede28bd0540bb4482dc102ed120b7010f2b4c4780bd44e02e81ef038fb4482dc12c911261202360ba07d07bc11cd3d0d2d028c7473f031d1cfc0c744481e70),
(600,0xbb03dc21e63ed2e195734d7dcb10fc53ccec8bccd31df51baebaeb8c7b063551345030c7b031ec0c7b031ec0c7b031ec18d544d140c1252f903dc23cc0f45f308f303d17cc23cc0f45f301e2c078b011fbb08f99bc6d81e2c1bd98d4c51345031e476c0cee087c58b3f3c4fcf18343f333a03d03cc0c7fb2dbdd51264f703d03c3f6277c23ed1e5910ec443b12f4c6e31ec04905ec1fb083b87c5a0ccce85ec1f80f307fb558d5447240c2d3d8e1cec4c7873f01e31ce13b07b03cc0e6782ccd1be922741360bac51f5d274177136c50e1737524510f178c45e314396b52f96b60ba03cc05e31178c45e31b849877b01261dec1ad98d10e709bc6d84c49877b06354f831ad96d45f02ef063387c59477d45014b1261201780ba6b64b53f2c1be92178138c51e594742f5274c573f32f6274c55249d0ecb12743b2c4cccbd312f4274c4ecf1b9ad85ec1f80f3063577a512d0c4725765f84092c51ce178c49d939bd39a2f010f178c5ecc5f0bd44e02f02e81ec0f30baeb9ad85f01f00f3063577a519e12576413e0c4732c5373274c4bcc5d4968b075c26f4e9fe365f1a80ac04db1136c4dcf13b234c2b4c4ad312b4c506873f041a309c15d4d6357bb51130438c),
(600,0x12033a07e03dc1fed573a4d9e1ae524333723042b14b543787c58a534397dcb77d44ecc9cb1333c4bd31baeb8c78743063573951240ccf153438c2c7804f4ae09c82e40ef03b3c449447cee02e40f40ef043331ed20d04f44ec2e41ef05343322ce2b5272c50dd628bd312b3c4424bd312ca4ba6c424ed314385ddf59e51111109c44404271109c6eb84893e0ae05f3012143917cc1ad9fed52d6ddeeca31e113109c18d5ae0c77d67944c785e02eb01261df3350bac1ae5eeca5725b34726fa4844313392ba7145f840ed933752457cbc043c9cc4db110ec6ebaeb8c7b063577a515cd3679457e1010ec53d8e2cdcf13b22f3352d0c2443711cec6ebaeb8c7705f74383f917cc22f17635516d135744903b234c31e30bc073b1b92dd0e45f01ec0f30404904341f81ec0f308bb3a3f0d9b233733513b0bc07b03cc24f4c604371333c6ebae31dc1dd58d92dd0e45f30616d134903b257934c53a744371333c6eb90e0fe45f02e80f40f305744903b2362f0c4f55cb10d138c473b1baebae1e007e07bc1ed98d5de945b45f54d0392e0b9b23f63773721791380bb07c03dc25f4d323ed91ce2f3c473b110f2f4c4c7873b012510f2f92f403dc20ee1f161264f72f4),
(600,0x8724f73333780bb0ba03bc17f2210bc44993dced82f02ec1f301252f913807c03cc0dc9de8b7bb290d64f5810bc4accacb1296c92c9551ae0c139c4ecf110bc54e4c2cae9c4c4431110c44431111c6eb8c78c330635739516d1ae134b340e34c1112b3c44471111c449877c1e80ef012411f3b807e03bc0c78447073a4d247807e07a03bc22ee3f24f587f333a07e07a03dc14d20ea2f178f307e07c07a03d03bc12d5fea0ed67f30bb07e07c07a03d03bc26f52e67f9a38c3b3c6eb849877f01261dfc049877f05f5577c26f1b8bc5d56357397bb51ae523b3313d16dd034a110c444311261cc3771390bb07c03dc0d30444acf14b807e07c13a0bc07a03bc12e0acc5f04f42f00ef04f45b740d296d44f5ad98c91d05e02f42e40fb06844311112b3c4a37d9444311112b3c4a375561e5911110ac444042b12b4c5ece3cd1e45f05e01ef012210a4792bb17c17807bc0a63532eb8c7b031ec1ad9fed5358d4c8f34392b92b217c07bc1eeca4f26784844318f37334792b417c0b907bc0a635a3d33970dd314b32b787c5944044042f1110c4ad3131e07ac0c7b031ec04904f708bb8fc6154f441ecd5dc5f02f01eb0a3e6ce6c443063857b7d9e1ae5236eb8c7b0),
(600,0x373235c48d41df14761c430ccc2db153738c0b60b7c42df10b7c6eb849047c5ec1fb07bc6b84d5e0e53530731e1cf0b6c0ec9df59e515f86394073b110f0b7c4447112411f1121fc17bc11c97e18e501df1fc0bd0b8079c18d94dd5e0e7bc4c73346fa48dd493730b7037c443f1baeb8c77012611fc23ee5f595726f851ef135f64843f14f377d44d373c54d52dcc10e037c4dc94dce6394043c2df10b7c42df112511f1121bb17bc047c9ec5ec2f701df27b0bdc20cd3dc9ef08334f84f727bc1a8fb65553739be925f84049877c2e02dc0eb057377d6794444713b687a43961ef13334375247c862f45b820ad8573e3e02b0110109c44444271110109c4c789d44e42f02e80eb012411f2751390bc0ba03ac13d1eeca4f86b65372751390bc0ba03b03ac27f9a2b4138c51e59b92cd3d1fe8add6517e1034eccbcb13b3272c4ecc9cb12b3c6e5343322ce70c2706b96fa4842715344385c42714b57fa437595d59e5134a4f63893b32b2c4ecf12b4c4ecf1baeb84905e82f01f81ef077a7bb516d59e1ae52390d0d2ca3332b2c5ed20d01f81f42eb01265f707d2b3c078c428acc4e302deeca1261df3334f53770ba03bc1f9325f707e43313a03c03bc20ed69b2),
(600,0xd42e81ec0f80f30b92dc7e42e81f80f80f30578393dc7436185f02e81f01ec1dc0f80f40f303b21b7320e0b4a5f4d8fb64738bcc2db110e373037c473b110fc6eba2cdec82f01f40fb083337a0bc07d03ec1ee565f46f8512432578393dcd3361cbd07d40df13735f74362c677d447385cf11cec4ecf131e1cec10cf1b849877f06b54849877c73b067441ee4e584742f5dd4fe07f05ef09fb76ebae1e211dc23cd4dd2dc7f30694d93dd2e07f06ef0656cd44903b687a62ebae7b41fc17b0bdc04907f05ef06b57b9594498da0e8e7f94385dad96d94e09ec6e85f05ec1fb05f54ba6d2cb13b8553111c6e31ec18d9331e111c1be928f36b63b71ba1b903ac26f5a1221ba1b90bd03ac14d1fe60e973aeb8c7b031ec23cd1e10e46ef087a6166f54761bb1bac25ee6f1b5134b23b25f84043f14f36f73b855df59e511c4471baeb8c7b07f417b0bdc1ee61f1657277a517d58d936fa49ece3cc9d82f41ec0f00eb053477d5f767944e1f34362c6173c45cf1173c45cf131e0ba07e038c049047c2e81f80e307b68fb64488ee49ec1f80f00e3067483b5946b84d038c782e8ec89dc5e02ef01f667944cd49d82db160bd42db14388bc5d2d06d0c3752443c1dc2df1),
(600,0xcc6cf14b2473554111107c44471111c4ccca27218bd4ddc77bc4c1dcfcb12b43f2c443c1df110fc443f1b844a0d14e07f07e46ef04849848073c7ec7e46ef04b2459d944cdd0a1c62b43f2c4ad0fcb112611f11207d1bbc0c74ad02e7067629fd20d09ec9d46ef04b267945fd20d09ecfdc6ec1e703784ba6d41843c41c1df11b21d7e0910f10603bc53f1e2b42740b6c42db12742b34b7194d4c80ac043c7d3110ac54d51d8c4f51c43c8d47d713732b25f8246d8b6394043310b6077c473731b2037c460372731f5c51d0b1cd108c48d01df12725781cccc6d4a308c4ccc7d47cb11c4180df12b52f6191c8dc98e50537396e087cbc0ccc1df110dc4ccf1baeb8c7b043817c03ec1fe62f175b363577a515d1240ec8d313d4b1c1dc1d80df1077076037c41dc0df11f5c41df1b8c7b08b30bc03ec1fe60e971cc7b05f51f74cee4de85e82f01dc0fb087c5844a2cc5e82f00f80f307fb1f85526f83442c7d714b731de8bbaeb8c7708335f74383f907ec178f33f83b907e07cc20ed66b84d8d4c5781d2ccdc8bd9050e18ccc7d71076037c473b1bae6753f61f90bd0bb07e03dc22e90578392dcc037c53d50d8b1c6076332077c44341dc0df110d077c52dc1f8b),
(600,0xd81df11cec6ebae1e01fc1f90bc03bc16d5ae5be92679455e0e4344f734acc1df14b447630a3b30b6c443f12f4c4ecf14725f8415e0e332293d4dccb2471cdc473711cec443f1baeb8c7701204b74781fc03ec1812411f1fc0bcc1ad5ee565f451be92679450c95e0e4f73491cbd09cc7d714362c43c1df110f077c4ad31baeb9fd20d13c89ec6ec6eb04d1420cddd4de8ad09d42f00fb03477f48343f84b23f21bac0447131d112c16cd1c9012411f4332751fc0bcc13dcd1dae52111c44471bae1e01fc0bcc07807f306335926b4575453dcd7f91d0e17bae83427b1fb1f91bb1bac101e2e15dcde12e9b509111273c4bcf1baeb87887e40f301e0114c18d1fed577a51ae5be9244dcc94f51d0d8b373076c41dc1db110f077c6e4f53734362c91d4ede077079076c54d993b52a02b00b5077076c51d872744b73062f31f2037c49cc2db12f31b2037c462f31f21b3c449877cfd08d82e80e80df01e35383f41f90ba0b6c078d4e07e46e82eb012411f1fc0bcc049877d01b077a2d7d9be0d337189c876b9499d9eeca504200dcdcf1273037c449877cfd46cc2e82e70274c6e8337752360bc03ec1be0d33318bc896762842311b3c442313346792464b2373449),
(600,0xc20ed65f8412dc6b848d2e07f01f305b56fa490cc6d5ce9eeca518d9ae13315e0e2f31cacf10b5c42d710b5c42d71b8e6f031ec07786f309bca3e6d51df1133b91bc07ec163849877c44f03b573a7bb298d546b84d03062f4272076c4b2f4432c444311112b3c4c1101092f4c4b6b9284442d41db133719be920373b4c4bdd0e171110b5c42d50cb10b5c6e7f48341b91bc1bbc0631e2b70b5c0a1e01131bc43603bc0ee158f31bb4f247843903bc1cd4ed984eeb8780ae06f306b97bb2865b34f23b349bd46ed1d90d40ec0e308b897b9bc4ba6d45f840bcccd8777d67944dd49235077c444710b6077c471102351f4c50284408cf10b6077c44431b90d13dcd333295e075373844041c2df1110c44471110c54d57e18e502841c8d714761cccc2db12b353738c375244402dc1d71235075c41d71075c41d718f24791bc0bb07e07c075c2e1df1bc07ec22cdfcc6f306f683b599e491df1bc07ec19d56d09d4d5f355ef1ae1377d458e50537392dcc111075c44401d71110c6eb847e3cd3c86ec5f3073a4ddf59e5139c112079c16cdae5be925f826eb849877f01261dfc19d555b35f66b949df514f46f827535eed463940ccced4a1f218bd0814c27180ac0ecc2),
(600,0xd0de81f00f80f7087c59be1de947bc4d5d59e514b73042f147453738d20bd01dc0df12321d0d8b2444041b1110c44431111c6eb8776d486b706fa495d59e514f45f86394092041b14344f71cd2b40b6c48cd2dcc11110ac444442b1111c6ebae8331bc0bc07d07b03cc1be1de9eed45f66b94914f734ccc81c4447cf1332232250d8b3b528680ac0ccc1df12b3077c4ecc1df12b3c63cc5f0be07f01f01ec1e80f40f00ef0bae8f32fa2f807e07c03dc1eed473a4d6d50cd5e0e6b948dc8c2ca1c1dc2d41d80df11a02b01110b5076c42d41db1baebae31ec0c7b0675557d18d5be145b46b84d03842f14362cad312f23b528d4b73063b3077c4ecc1df1110c6e4344f734ed4a18bd01dc1db12f4077c44471bae8331bc0bc07d07b03cc1be1eed46b9493dcd3b518440bd313741b640a5f72ccd8777d44ecc9cb10b5076037c46037c40df1037c40df18344f733527b03ac2e1df27b17cc077c9ec5f308344f727bc0c4edc26f1b65563530449fcd2e07f06dc5f304861df11233527bc1be19ea2bae7f327b17c03dc20ecc195c99d12cd6b8ce12e5a7bb51ce935f840a3b30b5c4acc0df12b3037c4ccf1b8e6f05364f733927b07ec22e997f33b933927b1fa07e),
(271,0xc27180ac04404202df11101080b7c44444231110108c54d57e18e501101c8c54dce34c248110c44431110c44431111c4ecf1110c54d19e515f840e2ca2444041c2df120ccc9cb10b7c42df1235c4ccf153738b248d713b3272288476312c87c82db13b8542dc7d07cc2db14f73470b7077076037c42df10b7c48d710b7c42df10b7c506b041ac14dc85b46364d5d59e5140e34c1060b6077c471100b7c4ecc1df12321dbe8cdd23b41b2037c50e1711110bc42dc0df1111c6ebae73483403e03dc20d06f00f706b48bc5e0)
]
set_option maxRecDepth 4096 in
set_option maxHeartbeats 3000000 in
private theorem cert_ok_42_0 : (runCert 42 42 23 21 12 false noStub 200 ⟨0, 0, certBlks_42_0⟩ 0x20000000007 0x1fffffffff0).isSome = true := rfl

private def certBlks_42_1 : List (Nat × Nat) := [
(600,0x8342351bc3320fa03dc0c7f23b823c03d1b817c0fdc28f9b8346740fa03947907e07dc0438ccb167447923c07e07d039c13dc6f06e83e81fb010ec54d58e503723088fb3e4f1910c3b4c4fe4ee0ed08f03f03ec1f81f00e70220e97374078c4dd31235c6e8344f237a1bc07d07c03dc1bd91b93d14d58e5034810ec4dc88e0f31ee5610cc4437110c235c4c211f5d10d237178c5a387383db133748bcc5d00df12f3174037c4bcc0df12f3c44984801f45f41ec0f70b8e7305352fa07dc21ea4f5812612007d03dc1de5fed53449447c5ec0f7057337377d44f83437a4f417d03dc15c8fe21f166b830447137633749ef08baeb8e7307f45354b72fa03ec21e9812253537a2fa03ec1ee61f1612658dc23ee4f25f5957248f3442f14b7311d08d0e174037c4fd51dd751be534362cad06cf110a174c50d8b2b4c4acf12b4c6eb849877c44f06f87bb51ae1343338d30bd0acb14362cad312b4c449877c44f01261df113c1be0d83443407e07dc21e64f196b77bb50e9b207d23a0f907b03c03bc0ed10d8b33320acf1baeb847cee06ec1f81f40ef05b740e34ccc810a174c50d8b9fc4fa70ad0ed06cf12f75ddf58e111110f6076c4ed4cdd23f6284c89d061f3143),
(600,0xc17d5ef132c812153727b27813d039c1011c5374f80393f9c04987700e4bd70b8774fe48ec0e70210d54dd3e09ec8f305f54d42e4d9f97c684138c44e31138c53e13dcbd49ec8ef0b847c9ec4f44f308334f727b13dc1ad94dc9ec4f7097c69750be047bc4d8e50223ed9433c48e163b3174136c4e3346fa4aebaebae31ec18d546b84d030b7b38f347813d03cc0c784e40f7031e13903d03cc0c784e40f40f3031ec0c7b07b38f347813dc1887c58c7b063573951340b305e31178c5ad4cd5ad84f40f30b849877b01261dec1cd586b65b553713dc21f1650ce1340b97c684bae8343f927813c13903dc22f0c10bdd77356345f513c53833617c0f9c27f5b10e2f4136c4e10e035c48d71bae41ac0480fe44f44f306f55d463940cd441e110e17a17807ec18d84d8e7bc4d0680e40d701261df178039c049877c0e701261dfc049877f08f36b653713dc1a404854d51e04f3043961433511ef1be535f73b42d6e08174472c4bd31174c6e31ec0c7b0312b708fa97c6985f72cc7b05f46b72f43945b822eb849877f01261dfc23cdad93e08ef06985f72def16e085323b64c44323346fa49df59e515772b63cdd49373235c4437110ec4c780e7010d373c4f3487f4),
(600,0xc936fa484400d4ed312f75c8cf12b3c6ebae12411f3b807ec17d1add45b740e3352042b3c6ebae1e111317a07ec1add440e235c4ecdae0c2049877d1cc5e04df0bae1261dfc049877f08f35764f817cc1a5449877f06b45735d45b740cd483b611ce932b323cc54ede235c40d71bae12411f23a13dc049047c8e84f701261dfc077f09bba3d71ad175542078d0d84e41f30235316dd010ecc8cf11e33b32b917a035c0ecf1b849877f05f4507845e84f705334081261df13907cc10cc8d4c1255763b83b317a035c22e5a5445b5388cf12b3c6eb8c7b031ec04904784f708b98fa6955f8416d4e33520453b78c787445e04db053243273a4dbe921102f4c4bd311e013d07b03b03ac2e7b48342b913d07bc1be92534396dd031e1d0c0ed9be5ce9310cc88c97dcb63829df59e51136c44db1136c44db139c17803cc2e31dc078847708f36b65b52fac1a87c58e31dc1ae0ed9373911fd0be85e04e43f00f307b68fb644745ec4e41f80f308b89bc9fd4f96dad8be85ec5e84e43f40f304f57b88bc5d8d5440c2c8d45d31136c6eb847c9ec5ec4f44f305f57bc6f94d8e503b42ccd445b822ebaeb8e7305f57bc4d8e502c839c039c0e700e4bd702eebae12027b23b),
(600,0x7bc0cd44219e56f211e21112b417807b03cc0788ad05e04e01ec0f30111c44911e48e81ef04b25b7420d01f41ec0f80f304344b634cd4811be5ce9311010ac444042b10f6c53f0cd48114ede80ac044311e007e07b07a03ec2e41ac0c7b07b35773b8c28f9b6b67fb5524f440d7b48342b907e07b07ac10ccdc8c8342b307e07d07b07ac21e52e24f198f33b93b52b20fc07e07b07ac10de1f16114d08d0e5f72ddf58e113f6284244db1235174c44204d84d711083b3272c48d45d313b3c48d713b330bc8a204244db1109c442711df33527b138c2e31dc0c7701261dfc077f09ba9fb7585d9e0b8344f727b07c03dc0bc8c29ad94dd3e0cd4ae49ec4e3068c745e04e305f82bb7ae3392ba715c96cd44ee5333334f6390108c44231108c4c744e3031dc0c7701261dfc20cd3df08f79fb7595cbc8a6b65374f82b927b138c1a1225374b627b138c28f4ae9c5725b351ef1363940ecc8cb14f638cd4811be922f4035c4bd00d71235136c48d71bae31e113c1ce546b8304908e84f41ec0f307bc639335204b94d18d88d04d8e6f92d340ecc0d71235c40d71035c6e31ec0c7b06b67fb558e4831ec18d5ce48d4c5b351010ccf153423438b174c40d713b6114c90),
(600,0x5044072f11cdc44431bae31ec23cd6dcee40f7087c59ae1be53574678490c8f372304534234397dcb77d44acc3db13b32b2c45d04d43db12042332b4c4ecc0d71baebae31dc04853dd2e01fb0660d13d81f81f7093d617dc1f81f40f7087b8bc5d5c945b548e6b832e4b6335210d0d10ad05d312b4174c4ad31bae31dc0c7708f36b64f82fac1a5d5c945b763940dd888f34f82fa2b417a13b07bc16d48d0e6784848f32fa2f82b307c07b03d03c035c0dc9ae0c6f92c42b12b4c4ad3110a2b3c4c6f92c423c53b79ce932b30f6c4ecc0d713b3c4acf11ccc6e1df17c07c03ec077c5f00fb01e3c1ad21ee2f175501df07e03ec17d10cce17c0fc07c03ec21e55d65f597397bb51232ebae39bc20d19d01fb097d6449047cee01fb0675557d1addeed440e4b633520ad40d7143758d108cd1c8ad311112b4035c44440d71bae31ec049877f05f37ba556d526b832e4b6335207804444e81f80f80d705f47bb520d04e83ec1f80f80ec0d7057593c97d64dbae1261dfc049877f01204f707ec24f19557d1add47bc212c8dd0ccd6dd038473a4c8d711e353813813707b035c048343781370f607d07b03ec0cc8d7358732b917c2b207bc08d43db112453813d23a0f6),
(600,0x39cc1ae134903dfcd3d90e4cdc4e40fb093d60ec8d4383f95f717a1781390fb03dc22f17310ccbcb14332f2c473b1433c4ccf1b878847706334878847706354b341ce5439ae0c8345b74b33f82f203ec10d1fe8d5f54cf87c584352cb1334c4ccf1baeba3ccbe84f40f40f30517d536b6412d0f3a0d0cd04e41f00f80f40f303b277935ee8c7fb544371333c6ebaeb84744f03ef05b38b8635739515d129bc427f4f3b234c4f96c437110bc442f110bc6e12667513b13907bc24f0e1261390fa03dc1fdceca5f4d5b45f56b86f94d08fb3cc4b864b1740f6c45d03db10f6c43db11202fa13d13c13807bc0480be84f41f41ec0fb04b6357d5ef1be532c73b13722f4398e505b83ccd48107380d71235c40d71035c40d71035c6e1df0fa07e03ec1ce4c12411f3b807ec1ef1adccd4811f53607e03e035c15d64f25f59b8cd62ec8e585f4516d1340e107331110c4444ccf13042364873311ccc443714b65b83352044f33cd1110352f3c48d50c8bcf11102f3035c4bcc0d712f3c6e83317b13d13c07b03cc0f83413d07d07b03e03cc0fccd7bc20c7844c72f06b873923531be53bae31ec07800fb07ba7fb54d73932e376335216cd3c8fc99e121102f3c4cd48e58),
(600,0xe80f80ef087c5aeb8e730123b4c4adc1dda1ea2ed8123b4c4adc1fea1f1648e2ba72e1222fa1ba03ec1ce9eeca5b24b27fb56e2b64b897d657d4f34444bcf13b4454108d04cc3db11330f6c44cc3db18f32fa1ba0fc0f607b07ac2e39cc0e730126120c24f25f597fb554d4be81f41ef087a8bb60d39c112c19e0dd922b311add4384444cf13733b4457d56e0f7bc21be532f41b3c4bd312f4c4bd311263f813c03bc0498fe04f00ef01e211dc0498fe04f307b9594d113aeb84984744f301264f7c0499ad13df069ee56464f0e53666e12613c03bc1dda2ece47893d62eb849844c4f00f7067650e4737ba7fb54498481dd51e41ec0ef06b863a5bc857d5be5ce933ca2351042cbcc0d712b2352dcc2f4077074037c44441d311b5c6eba3ccee88ec8dc7f04ec0f307bc6f94d9e122b4111d15e0e234074c52d93dcd234077c4acd2dc4d4c20fd474362c9d067cbc08d45d03db12043711cec6ebaebae31dc22cddc83f708fb97d6478c47706f587b8bc5d8d5ce545b46b84d5d1240f10c333c4e34c1cec4ecf110dc4437110dc4e704370b9fcd2dd0e4be80fb073541fcd4d52dcbe80fb04328bb398517d5348f34494774ccc5e04e40f7039cc0e73039cc0e730),
(600,0xc4c7443308343f60fc03ec22ea5f595b64506f84f735ce542b41c410c3350f8c4430cd43e31335c4cd718343b63b21b913c13907ec21e8f8bb38cd4ccb14f734ad07124f583b4074c4ed01d31074c41d314794774383f91f61bb07ac2e4794773f913c03bc16ddce8a12647947713c139c1fe56d8ad0711bd5344ce04e57dc7e46e43f01fb083a4722b3384f57dd6c90e0ee87e43f43e3053587a93d6103c7d31074c41d31074c41d3112647713a07d03bc1ad18d5be1ce544503c43732b4c47dd310c3b42b3077c4e87b362f1780ac0fccacf12b4332c4ad0ccb131d30ac0edcce06ec4f305373381bb13cc15d94dcce04f3043338a9fe690e4de4ae06e84ec0fb093d620d0ad0de4cc80f80f7087b8bc5c4304df14f27fa59be1ce5467544d10fcc1d311f4c6ebaeb8c770121537379c27f9a83437903ec21ee2f176356f8739519d56d9140f2b4113dcd3b81dee9510c235c48d71235c6ebae8347751bc0fc07ec13d91e51e06f01fb093d617d1add47bc4d110ec54d58e505b83d5e0e10c235c53dcd1cacc4d484b730bd03db12f31b5c48d03db12b320480ac0bcc6d711b5c46d71bae31dc1fcd2dcbe80fb08bb61238488be8aec6e86d40fb0284892ccde8b),
(600,0x10ec443f13b3c446c7ec7e46e83f3077523b1f90fcc11c98e509fd5b83dade8f95e0e222e0de1b5073b1110c444713b3c6e8347751bc0fc07ec0e7308346f31bcc25ee8f9b674597d1add44b2458e503906873b08346741fc47913c0fd0fcc20d04f44f03f43f30ba0d13dc4f43f706b653713d0fdc25f1a50739dcd2e08ec4f01fb039283413d13c0fdc21e52c8ec918ba419111c60d06f04f03f01fb07768bb3a1e90e58baeba0cd7dc4f44f305f74b813d13cc22e99512404987397dc4f03f3083a3a0cd1e51dd1c8ec86f04f304444711265f73b413c0fcc22ece87a43961bd5fe575b83d2c8fcf13b855ef083774c71cec4ad06d71111c443f14f45b740dcf14324b538f348cc7d0a1202b010e077c4acf1baebae41ac19d9eed473a4d6d913a0d1dd47e87d86ec3f41e80ef03b340f10cc50d13dcd2873732b3c443b11e23b72b6137c0a8342b433213a07d03ec0d12611f10c137775479338c2110ec4dcf1baeb8c7701261ddc24f25f594d140fc96e4e34aede8346731bb3360fd07e03bc22e0de1b739504381df110ec4c747db0bae31dc0c7706747b95903cc7443b05b644e8346f44f71f60fd07ec22e1b9b25365383b71f61bb13cc21e1a4c433110c),
(600,0xf9b639417d0e7fa3f8590681e00e705f48fa3b79fe694575679449234c49ccfd4b4b64f734cd482b41c41cdc473711cec4ad312b4c4dcf14325b83ce4b634a204383db11f41b5c443b1baebae39cc19d9addbe1eed4638456e0f578390d0d10fc4ed4dd9220a1cec473b1110c444718347753f21fa1f91bb0fdc105b83eebae8347750fc07ec0c7701dbb4482dc28f9b674597d1add44508347753b22371f90fc07ec16e0f4b5386d71478439612c8fcf13b855ce8a7bc20ddd31c73711cec4dcf1baebae39cc0e730675557d1addbe145b47bc4d163940434dcf13ce4b634810e0f6c443b110fc4ecf1bae39cc047d4d87f00fb093c97d654d52dd1e07f01f40fb08bb620d07f06f04ec1f706b57b97fa5925f4450c8f38d10fc4ecf1bae39cc11e07f06f03f3087a8bb6125f446e4b3472639416e0f6b738437139c039c0e700e7039cc078c47305364781bcc25f598bb610c8f3a2cd1dcee87e46f01f40e705e0cd1dcde86f06e41f40e703f858e701e00e706795fb86e6b65373f6039c25f16e0f5f48fa3b79fe6914b634810fc443f1baeb8e7301e2c049b08f797975cccde709fca3d71fe61ed711d13d0fbc23ea4ee5f27f9a675458e505b83d2d8d20ee15),
(600,0x27827413a03e03dc21ee2f17739304371baeb8746e11bbb097b5b6458d509fd3e0d0dc87ec4e83ec0f80f70a3e39ce4c8b84ba6c4371274c4ccf13f293c39ce4c97d47966e4753f73b8554253dcd110c44431111c4443141a112c106844301e00f9c07807f03e7049ad9ee9fed54478cce0bdc1ec0eb07b88bc5ee4b847966e4b347687c598d5ce5440c24cccbd04db138bd31baebae41ac20d07f07ec0fb087b8bc5e0d07f07ec1f00fb07ba7fb558d5ce54678496d9140ec8c2734f734fd4b110c44431111c4443139c110c2eb8e7308f36b653713dc1dd1a4d212411f11023a13dc1ddd17b85eeba0cc9ec8e84f701e2c20d1cd30a3d71ad1ddd77bc4d14b387c592cb1b8e7301e013dc1dddee175b348e7044f05f34b27bc4d16b67fb56e4f94ba6ee4b847965463940b24ecc8d04db13873b110f136c4447110fc60d09ec7e87e44f44f3012010f27b1f913d13cc19e517bc4d8e50b8e7305f467946e4b347263941add3d8eba0d08f07e44f44f01e706394043b14f6a3e3a2e27f52e9b515dc92f55b83c437110dc4437139b039c0e6c0e7039bc0e7308f3634535478c28f9b8bb610c8f39cce6c91dc7ec7e40e703b487b5eeb8e73011db846eec22e25ee8),
(600,0x3b3c4c744480e70b8c7444b06b7504984807384f01ef063940e5f57bc6f973a4d6e0f1113f2c4ed18e116782ca10f108136c44404231111108c4480fe4be88f04f44f30b8c77031dc04894dd3e09ef069773a4cbc9eeca47263940f234c4e704203e30290cdadd3d8e2b6136c4be11e59111108c50ccfe163b3232c53c8fdd551be8937648880ac04431110c44471110c506844308344382f703e03ac21ee2f175363772fa07c03e03ac25f51e59b92cd3d1fea1f164b2c51d5ee9fed563573951034b3332f2c53d8e2b3c4acf1baeba0d1dd4ce4aec1f00fb0516d5be923a0d1dd44f41f00f80ec0eb03b35b7415d58e19e5134444ad313b673a4cbc8a373272c4dcc9cb1373c6eb8c7701e211dc1ad96d54dc9ef06a1f165f56f94d13732cad3141a309c0e3edc078cc27087b35ad22f1744bc96ddeeca273c4ad91e5963573951010e109c4dc93d8e4b45773c92353073b11cec49d04db1110c6ebae41ac11dc4f03f707b87f98bc5d8d5ce544d6d99e514b45773c43b14b34f65783903091ccc4733110fc4ecf1bae39cc14d52dd1e07f00fb08bb60e7306336b57fa5925f4450c8f389d31333c4fc8e31d1ccc16d9183477527413b13a03ec10d64f585f73b4),
(600,0x49ef086f94c4404271110107c444441f1110107c54d58e507ba3087fb3b85442c7d03db12734f734fd4b1e02b0110273c44449cf110f2b4c44409cf1110c61c90e4fe4be84f01e80eb0b8c7705f56f973a4d2c98e115773e2c8be84f43ec3e01ec0f80eb04f43f335eed42d6dd028ecc9cf13b3273c4438bd3110dc6eb8e73083347743813d03ec21ed76fa4903f32d06843705f42f47bb5072714b57fa437595d4d63844a4f638ad84e04db14796492b4234c44204db1108136c44204db1108136c6eb8488be84f43ec0fb05b46f94cbb93d0bc96dca31c13707ec17d1adcbd13d8e515d59e5163940d24ad08d3139c30ac20cc4f57dcfe4ed0bd43ef05c78c3ec1ed4d44ec3e30439604343e7110e0f9c60d0de4bcc3ec1f81e80e7034a8b89fd6c437110ec4437147397d34b2b6653e1ad94e14dd4d0ad88e80f80e703b797c694373c4dcf12b4c4ad31b8e6f083347713d0fdc21ed734e3ed120b7037473a4dad94e14dd4d01e80fb097c69445028437110ec6eb8e6f05f46b751143234a4f638ad84db1479660c8fe4be84f44f03e41e7010ec53d8e3732b22c9cc4d83e31439615dc95b83c4340ef110dc49cc8d312c434423153b2894fc7873b11cec4ecf1),
(600,0x4b277d67945ef1363940f3b3c6e31e03ac17d1df59e51b92cd1c98e503dadd3d95e0e433136c4fe16209d04db1110c6eb8c7873f06b84d6d9df59e514b43c43b14b34f6578398d507392353142f3375246c852b41c4309c602b0308c602302342350f6c444312b4c52d8d111c50d4eccc2f22873711cec4ad31373c50c9adce4b6359d8a373233c52d10d4c39c2f5274237079039c0dccac8b5775b83c8d43e71373235c4bc8a8b83be4ba6e82342350f6c53f0aede5092073841f12b3274c48d48cf1274235233c492106873841f01cec473b1110c6e1234740fd07ac1ee104b47f93c9d3153443338a257d87f0ee88f08e88d47ec7e47cb0222f171cec473b1110c443f15363cecca221e49e591cec44471276274c4943920ae24f585b6444403df1334235c441c9d08d712487ba3b854c10c1f40f6c44307d03db11cc107c4733110dc443314355b6312d88baeb8e7305b56fa48f5f43a0d1dd4de8ce4cc81f00f80eb0310d08c98e1eeca515d59e51253dcd2f4272c48d48d07cb12202b0110109c4cccbd31111c4ecf1110c54d19e5140cc9ce8a6363892352341f2c4ecc7cb1235233c48d718f323b2371fc0fc07c03cc10cd8d8e2b224c111107c50c8ed11),
(600,0x10fc4ecf1b8e7305354b74781fc03ec22ed81231fc1bc13bc1ad5ee5fe96490c8f5f43aeb8c770635417d0e5b63f47394b731be145756794492f4273037c50d8b193dcd234c48d312f3c48d31234c48d31b8e7301204b74781fc1bc07dc1844e7304746782daddbe1448f38d18437110ec443f13b33b2c4e34641a10d138c06d8b6394043f110fc4bcf14362c63b854ed01d88db15c43c7cf110ec4ecf1baeb8e7306b7517d9be92679450c8f34ecf14743732d5e0e1b2244407d44db11cec444713f54362c9c867bc3774d0cc8d06c81df13f858cd481cec473b1110c443f14f53ccccbd07d7138c2c73313b32f3c4bcf11cbc472f112311e17703ec078c47b043817c03ec1fe574733c78c5df03f46b67fb54c7872f06f85fc88475dd45f01f00fb0a3c47d579756cd8d5ce546784903b230b4f73443c5d01df110f077c443f12f3c4bcf141a10fc1ece3ccbcc5f04f706b67797fb557d99e1263940d110c4fd4ddd32c73b13b3c6eb87788ec1f81f708f34b723b07ec1fcd2e12dc8ec1fb0662ed8497d1df514323d3dcd6b72f4578390cc5d01df13f85943352043c4d80d711cec44431111c443f1ba0cc9ec7e45ec4f44f305726fa4848073c7e45f04f44f30),
(600,0xc17d8d273c4bcf1bae1215371bc07bc1df57dd12cdd4914ede5f1a079c6e7f417a47923b17903ec0db91e4dd498fb15ed8be19273c45d01d71152dd1e0bcc6f05f44f04ef0445dd7dd2dcfe48ec4f04ef03765d7c92e12dc8ec5ec4ec1f41e702f8655d21e98174c4de09e9b512174c45d31174c6eb8e73039cc23cdad93d88ef06a1e982c539c17413bc1adce23b1ba17b03ec1fdcbe25f59572512349cf1baeb8e73039cc1ad89ec8ef097c6a1e98572519e122cdd453b6245d06e00eb16c8d84db12f55c4444db1111174c444718332f91bc1ba13cc04460d09e86f06e84f30497dcb3b667925df4557337345ef135b83c4401d713b3136c444313b3c6eb849877f01261dfc19d555f46b76f8516d1ef13110c54cd7d9277d44d3b3c53d8dd4914e0753f2c41d71075c60cddd4fe45ec6e04f701df27b23613dc0e73039cc20cd3dc9ec4f708fb65737515be8917b6b653753413d03e03ac25f1a512b8480fe45f04f44f01e7077d152c8dcd10754b2c51cd57bc4c438ecc4db1372396e0f2f663940acc6335207d40df1111076c443f1110c443f14f53cb076c4fd12dc63093332f4136c44384d80df12f4136037c50d8b195e0e1cc1f3c4733110d037c47331),
(600,0xe0d10bc52dcc4362c737110ec6eb8c7844f06b84d8d503f26f835ce52dcc5f42f477d45438ad312b3c4ad31baeb849847c44c1f40f705f46f87bb51ae1ce9377d450cce34c2f42b2c50d8b111076c4ed4cdd23f6286274136c44245d84db1284d81d80dc0db1184441db110fc44431baeb8c7b0635739515cdae13412d0f5f72c1db13f44b718c0373b22f4c53d8e3b3272c46d712b3c52dcc2f4037c50d8b184404271110c6eb849877f01261dfc17cd56357bb516dd06b84b73044442714362c63b673a4cfd8a77d67944dd491602b0110108c444042313b3232c53d8e349110174075c44445d01d71110174075c4eccad31110c6e12017c13d07d07b03ec1df57dd14f434ed0b110c6e4b36b74f638bc8dd49516dd0285111108c44445d01d71150e5823407503bc53f1e1ce075c443c9cf1111075c41d71bae39c112c17d5ef136fa2506844b05f6275359e1241a1cf079c0dcddf57dd16394053b32f3136c45d0e2e02b01cec44471baeb8e7306b77bb517d9be92575679453d8e10fc4ec93d18e5034bc89176296e0f111c44471111c444712f4c53d8e34b244445d01d71148d01d71234075c48d31174c6eb8c7b05f477d44e39c17707bc0ed0b24539c484),
(600,0xc47188cd0c81df180ac044312b3c52dcc3771cad06d713331f220673a4c7d00dc8f3153b784444285d01db180ac04431111c44431535639416d8c10ac50d13dcd3b420bd01dc0df12324361875f72ddf513f6285d00dc0db1333076036c48d45d00db11cec6e3f44b7306d713333f628bd862103b3172036c4ccc0db1274235c4ac882b3c4fd08c92dc630bcc7037276173039036c581ce105c48d46d3110e105c44384171235c6e3f423218e6c43841705f46365783946b84d6d87111333c4fd1be86dd230444acc7cb12b3172c4acc5cb12b3c44984811ccae07ec7db01e12b81f617a07ec15e0e1c49877c44ced00e703331f2223cd4e14dd3e11cc9d86ec5cb033869eed473a4c44041713b56fa3374863f6289d0bd01db1111076c49d08d71b8fd10d92dc630ed08111109174076c4fd8a5f71f32ddf59e51375245309c602b01cdc473b1110c4447110fc53d16dd03c43714b54f638d289cc4db1111273c4bd09cf14f638a4362c4d81db1136c4ad31b90cd3d8e34bc8a3f44b7306e06d04d81db14ba6cad84d81d80df14796491a02b0373076037c4dcc1d80df110d037c6ebaeb8e7307f35354b72fa03ec22ed8123b4c4adc1fea1f165725f54d9e123db),
(187,0x241b0174077037c45d01df110dc44371b8ed10d8b5b8204141dc1db11c62351f5332037c4c3c4381dc0df11cd105c473311cec473314f7356d8710c105235c52dc63087cbc1f2f010f077c48d47d71235c4fcd3dcd5b630ed081cbd0bcc5c80df1436197dcb77d44ad05d00df180ac08d45d01df1204141dc1d80df11872331f4c473311b5c4ccc81051f4037)
]
set_option maxRecDepth 4096 in
set_option maxHeartbeats 3000000 in
private theorem cert_ok_42_1 : (runCert 42 42 23 21 12 false noStub 200 ⟨0, 0, certBlks_42_1⟩ 0x20000000003 0x1fffffffff8).isSome = true := rfl

private def certBlks_42_2 : List (Nat × Nat) := [
(600,0xc19e1be92457e103f52cac891d3f1e110108c444041f1111107c444041f112411f2f61380f90b803bc2eb97d8bd87eb097a6f94deeca12411e2f61fa0f9c0ac97e091107344b62f603b03ac26ed9e12461ca3ce0d0bec8e84e03e42e00ef08eebae12411323ac1ef1be53457e098b74b32b787c59de94a3d40b1cff9c111108c444441c3d711d0e582f32b4c4dcc8cb1373232c4dcf1b906b067673e3d3d0a7f48342790f90be03ec0ac9de8b273c53d1fe8add6108c51d4fdd5517e1024dcf1373c60d1dd4de09d47dc4f44e80fb08347753781f713a03ec2e41ac20d07ec0fb08798ba660d0fe0de87ec7e80fb05944f3455ddcf8f5f8409baeb8488bec4f43ec2e80fb05b46776f94d1409ccfd4b2b41c9cc3e310f5c4dcf12f324ad078fc439609cc0ef10f5c6ebaeb906b031ec04854dc7ef09fe69de1fe966765115f8639415ddcf8f2f324ad074fc792d8d10e108c443841f1107c51d0fd4b5781c43b110ec44431bae38fb4482dc16d5ae52460d1dd47e43f43f02e704725b741cf8f295e070f5c43d719b27753ba2fb0fc0be0b9c2e39cc19e1ae523f55781d6dd0291d1be4b7bc2764c3d44d83e31439604348d04d84d314b6354dce335205c831b3102),
(600,0x50438ccb110d0b6c443b1b90cd1d8c3742874f6384d0fc84db1134472c60d1dd44e8ed04ec3f00ef0bae31dc04944743f308bb8fc60480ee47f03f306337fa597d11344944807e43f03e305b53747bb2874f638ad3112411e0bc1fc1fac0c7706763747bb2875b34723b35f8420c87f1ad92cd1c8fd82f42e00fb097c2b96943346fa495dc980ac043c4244db1111109c443f1bae31ec0788fd84f3083b87c59be53458d52d0c1261df0f803ac19d8cc96ddeeca5f840ecc9cb14744f639de94373577247d4b73e3c4404231111108c443c423110f108c443f110fc506843f0676297e091261df10f108c17d5be5de8b83413c0fd0b803cc19d12cdde0add6b92c91cc9dd551340f1111070f5c444041c3d71110107c443c41f110fc6e41ac049877f01225374f80fdc1a7785a0d08e04f03f708798ba6518341fc1fa13cc16cd1c9be922506843f06762725b7284997dcfc87e84f04df06f57f92785ee4b24732775533c49877cbd84e03e42e301e32fb1fa0f90b9c2e1261dfc049877f06b45c78c7eb07fb6b655be531261202fb1fbc13c99e1ae52449c8a1e32f61fa0f90b8c12ccade1f163f577a2d440710f108c443c0ef110fc6ebae1257b32fb23a0ba03c),
(600,0x57563844d293d8e24ecc7cc2db11101f3c47cf11f3c47cf1b8c7b06f977a2cc782eb05f86fa256cd8d5ce5449047630ecc2db1110c444713b3c44431534456d103442ccccbd3131be4b276384e04d82db1377647cd2c82db13b85533b3272c44271109c44271bae83427b1fa13d03dc0c5f86fa2449877c4e42e306786f977a2d46b94907739b23ba2ba2b313b0fc0f90b9c09d8e4c440bd31136c6e8346b61fa13d0f90bac17e10b94d13d8e2ce704e04d82e306b96fa489638336444d82db1110c44431baeb8e7306b96fa498e115f8413d8e24424acf147630b53b78ad42db11360b6c444712f4c53d8e33287c2c9437592c82db14b20b6c444714b2c60d1dd47e84f43e40ef039c110c19e1be9263845ad96dd7e107fb3322c93b854dd0a1e02b01ce134c4ccc4d31333134c473b1b906b05b440ec8d8b37752b30fd0bb0b9c0dd1eeca1fc13c13b0fd0bc0bb03bc10d64f589b23335f713c0fb0bb03d03bc1bd5fe571cec4ad8ddd9134c52d1ee8ee155134763072b40b6c4dcf1373c6ebae41ac16d19dd36355f840d4763078b37730bb13c1340fd0f80b8c22cddcc2ec4f03f43e02e300b6c50683e3041ac18d51d8c5b75f8407b91cd0d07d0d4d9d9eeca),
(600,0x37817c17b13a03ec15dcf352e9b2472360b8c5710f175c44405d7110f373c44471bae12611f17b13cc049877f08f36b64f817cc1a6745945734d2c97e1037524f1ddf51110c444312b4c51d4d2444441c7d311cfd8a1443c41f1175036c443f110fc6ebaeb8c785e40fb05b367651be925f840f4753491071f4176c4a1c54fc7844041f1110134c444041f12b4c6ebae1df11203ec1ef19dd39bb6fa4a8f57e102b41d1d4d2453fe7044441f1111036c44440db1111c6ebae1e01fc13a03ec1ef19dd35745f66fa49cf8f4758fc34ac891c54396073441f1110134c441c5d714f62473711cdc443b110dc51d4d4f6255e0773e2b63c55373a02b0110134c443c4d314f573e3c7110273c4443110fc53d5cf8f3731cac8910f1f303bc53f1e10d108c47d44d3110d107c53d895781d1d14dce1742ccd4880ac04404271111109c44404271110c444311e03770fa03e03ac0c783e40fb031e110c1be9257545ce4c77a2eeb9fd20d09e40f80eb057545ce4c1df27513d03e03ac0cc9de8b4f47bb284431b93d11e1eeca7353358fc62e4b34f47fa2b75945f840d3b32f2c4ecc9cb13b3272c4acf1b94d0cc8b39c309c1ae5be92109c54d21ed0e17109c52d5fe90dd6),
(600,0x273136c49274c49d31274c49d31b8c785e42f00eb024c789d05f05e7063532e12612043817903dc0c6f57f92785d45b44d034ecccc84db1384371333c6ebae7b38f31f917c03cc18d5de945744903b234c4f52732c710c1f5c49cc4db110dc44db110cc53dcd30bcc724ecc7dc9d312f84a3ed91ce2f30b6c473b11cec6ebae31ec1fd05f05ef083b87c598d545734d010ec53d8e4b4317dcb1cec4bcccd8737525df5114ecc2db110e274c4ecc5cc2db11c510f1f5178136c53178273c45e07cf1274c45e31bae5374f81fa17913a0bcc136fa4ae4b44f8317e0915ecc5f07e44e02f02e80f305764f52732d01c4db1136c47d71b8bcd3d895781c54323329bd387345d42db12f3467f8d97c68c27180ac073b110fc4bd313b3c51c96dd7e10578393d4b136c52d0bc91d8c24dd0717629cf8f10f134c443c41f1110107c444441f110f2b4c6e1e02771fc1f713a03ec1210fc53cd5d512b41d7e103cd26ebaebaebae83377517b03ec15c945b44dbe9240f349baebaeb906844b05b46774d240f3449877c44b01261df112c049877c44b01261df113c2e1261dfc16cd41261df112c19dd34903cd5374f81fa6b613c03ec1a6b41fa77527b2381fc179c1dbae775),
(600,0xc6eb8c7844b06774dbe924755f8249d315354763073732350f3c52d83358e5010f034c443f1baeb849877c44b05b47bc4dbe925f8639411d49373c52d89d0334dcc8d40d314b7307c862350f6172c441718331f977523c17b03e03a039c2e83377523c17b03e03ac17e18e501f2195e4d235c52d06d0c2350f6c47cc6d03256e11f5d2743b2172c49d0ecb110ec4ccf1476309cd5e0710e105037c49d060c4345d45c83db1332354dce2f420ad8573e3cc27180ac07cc4d82db11360b6c444312f4c53d95e0e3322cdd0a24780ac04244db1baebaeb8e7044b05b46b84d9e1be925f840c2cad09cb128eccbcb14f638d24ecc5cc4d31333173134c4ccc4d31333134c442b1b8c7b05b43449877f05b73747bb29012410b3332f917a03c03bc0e9b24f72f92f82f21fa03c03bc199b24f513b1380bc03c03bc10d64f5877a50b134c6e31d03ac16d19dcd7f327b1fa0bb03d03b03ac0dd0a5f840bcced89333134c44d312f33b6254e5c4b2173134c4ee156b84cc1c440bd05d42db11102f40b6c444042713b3272c53d8e110c4ecf14f657838bcccd871110b6c4bdd0e172602b02751f434a77d445309c5f2f01cdc443314b447630ecc2db14f53732c91df2f0274),
(600,0x990e17dc3ec2ec0f704b73067f95c7386e316f333217c0bb03d037c0c8b85f59fd6c43711cec56d47f14dc6ec3ec2f301fc6b61b90fb0bcc10ca6f4e6f89fe3463386aebae7f48340fd0fb03dc1de4d6b87ba3065b24b23b854731e30bc073b1bae31ec048ed312b7087c595c9238c7b05b43b257640d31e11310bc1ae12dcc197d5be47d5de8b51310d274c473b1baeb8c782e80f40f306b86f94d7e10392d0c3732d5dc7cc6d090c4347d40df110d274173c47389cf13b31f7c4bcc733418910d0370f5c44340dc3d719b21ba4f74f34341f71780fc0bac1f2f010dc4494ddc3f00f308385f577a2ccdc61ce037c4ddcbd47572492cd3dcfdc6e05f05e03f308b85f59fd2f96d44c4349d311cec5fd02f43e42e82e00f40f304b430dccb5771f31b424310d173037c4ccc9cf13331f7173c4710d0f5037c49d060d4d9e8fb644440d0ec82db11b43f22f4c47380d31034c40d31034c4c780d30635515cdae1be53404380d315343873b12741b748c0c73b12730f53361d7dcb1ccc473311ccc443f1bae31ec11e03f00fb087a8fc6049447c3f02f306b57b9597d1be14490c95e0e3361c60d3ccbcc9d4d77d443d82db12741750f3c490f33f2235c48d45d7110f),
(600,0xe41b080ac202b010fc443f1111c443f11e20ba0b903cc04993dc6ec2e80f304b2457d5ef1be5357663940b28ad0bcf14b634bcc8d712b34b7304348d00df15372b5388184447d3110fc443f1111c443f110fc6e8347751f91bb0fdc1fd20d06ec3f701251201bbc1bd5fe57778595cd11e01cf1fc1f90fdc1ae5267651ef1363940a18dcc7d314b63481cd0b70b5c4e235332037c602b02350f6c4ecc81f4c48cced52dc6291d8c2f51cdcc2df110cc4dcf110cc51d8c2841c2dc2db12072353b2c443b110ec6e3b347630a1070b70b6c481c8d4dcc7d313b2357e1010d0b623c03bc5e1ce0f6c473711cec44471b84907f03ec2f00ef06774c7360d07f03f03ec0ef0638456d4e43435ae4a1ce107c4dd881ccd1be92809c073b1235c443b1537392d0c2b220dcc7d4b5771b424310d1f5037c44349d05cf11ce273c473b110dc4437110dc4c742e00fb031dc04847f00fb07f983a5d0c8e4b71fc0b803ec0eda1ea3f181e01fc1f91b903ec18cd0d165725136fa48d2f31ccd06244340dc3d7110d0370f5c44340df131e3b6037c0c74dd0cc82f3031d3740bc037c049047c7f06e42f30432332386344950cc0f57dc5e83ef01cec44907f0dd05e82f3087b344),
(600,0xb4c47d02d311f40b4c441711261df039c049877f01261dfc049877f01e3c20e22e99617234144992d87e82d3063597a716cd0b8498ae83ec2f3083337a2ba0fb0bcc16159dd0d08d8d57277a51be536b948b1c4447d312b4c47d311f4c47d31ba0d07e86f06ef01261dfc20d13dc6f308ba65ad17420d0ddcae83ec0fb043434482e111b8c1eec21f1683323a1f71bc03cc17cdfed0d9577a51be532c7110c44431111c6e8341fb1fa1bcc049877f08335f51bcc25edb1e3c21e60e22e995d6cdde944f257640b1cdd9ae52204447d317f48341f41bc0f90b903cc1fd20d07d11e46f03e42e70111c44471120b8c1eec0482e307bb06b949be0d1dfd20d07d06ec3e704b3737421f16504471111c6e1e21b803cc1ae528344722ba03e03cc1be536753477fb436557dcb110c4ad314b6347c8bd0877d158e1110a0b6c4ad02db10b6c6ebae1261dfc049877f01261dfc1cd57d93df0722e995c482e307bb087c598d5de946b86f94c77f48341bc1bb0f90ba03cc17dd8e07d9157640dc8b148cd2dcc1f423c037c4ad02d00df11f4037c44431baeb8c7b031ec048ed1dcb7087c59fed56776f94dae5277d5f7638450d0d10ac51d92dcc2c8c87154ede3b5289d06),
(600,0xc0e73053349039acd3e06ec2f42f02eb09fe6a2cd0e0dd85e82f02e80fb087b5e0ccdd8de86e42f02e80fb043487c599ddbe5334b1c440bd311102f4c4c78440bd06f02f3083337a3741bc1b90bc03cc167f46b347203c1bb0bd0bcc27f9a3b3c6ebae1e3c12dd1e00fb0616cd48384a2e902f81fa1b90bc03ec14d24f0e2e1e53dd9110c6ebae41ac19d99d00fb093c658d10e43f00fb08fc610dcde83f02f00fb087c5929bc40e4f92e5ed4e1b1103b4c4bde1ed734777d444446d80e31544404142df12f420510bc42df10b7c48d713b234b202df1235c42df10b7c42df1b9fd20d06f03f03ef06f851fd06f05f03f03ef07bc53721ae1377d45038d2f4c6eb9fd20d0ce51e43e40fb077d5f74503b2348d0b1442c0e7110b335c42df12f443920593d60dd02df1374c4bd3110b374c4d87c2cdd02df12f420583b582dc6db10b7c48d710b7c42df10b7c6e7f48341bc03dc1be141df5021bc17cc18e485f35b46b84d9d5140e7793442f14362342c57ba5442c417110b235c442f110bc6eb8c7b031ec04990e308ba93c660e978f34373b917a0fcc21f1639be5de8b39c10bc16d19ddbe0db8bd9ee8ee1563551ae132321504761d2dcc2b40b4c47d05cb11f4),
(600,0x3330f6c4acf12b4c6eba0d0ae89ec3f03ef0572518d935b543338d235c4eccdd8829be923091100b7175c4444acc5d711100b7c44402df1111c444315355f840eccc24ad02df12754b634863829df5133317523c03bc5e1750b71780b9c5a80ac0ecc9cb13b3272c4ecf1baeb8498448ae83f03ef077a7bb516d5ae52636390d0abaeb8c7844b063577a5125b45f840ec8ac9ae0c6f94cd1102f4272c4dd51248d0b333c4ecf1333c6ebaeb8c7b063577a516d19ddae1be534903b234c2cacf13b3c4acf12b3c4acf112611f2ba2b303dc2e1261dfc18d501264f703dc10ce0e8e6745f633517ac24e65e9c5c4993dcadc0f703b583b87c59de9eed46f94d230b10ac442b110ac6eba0d0de0ae87f03ec0f707bb50c8332ba1fc0fb0bc03bc0cc9be4b6774d6d52390d0d1f4178c52e5a283d82df10f60b7c48d43db13b330a2f4204447d02d311111f4c44431110c4ad314b6358e0a537204431110c6e31e0f9c16d5ae52434358e0a5345f72342ce77d336452c87d02d82d313b8549cc7144402df11100b7c44402df12f40f6c4bd31bae7348340fb0ba03ec16d1ef19ddbe5346e474537398e481103b3c48d9257640d2c73b3c4ecf13b3c4ecf139cc0e73039c),
(470,0x9c3c241b02b4173037c4eccbc82d713b32f20b5c4ecc2d712b3037c47d00df1333c6e39cc16d5be9243428e706e02ec2e302b54b7198d99ddae1334c2f3255e0738440bd05d42db11101750b5c4440bd311111f4c4ed4a1100b5c4dd4bcc91e02b02f4c4424acf128dd491f64b730677d44ad02d82df11101070b7c44402df10b7c48d71333c54dd5e0e351d87235175c4ecc7c8a3091750b7037c44431110c4ad314753493333b5287c8633317517203bc53f1e1751781720b90b7c5a2f4205309c602b01101080b7c44402df11100b7c48d713b24b634b2350f6c4eccbc8a309204407cc2df11111f41f2c44431110c444713b3c44431534638457e105783891101070b7c482f42b40f6c49ccd2ca10ac47cf11f4c4bc8a248d47c83db12042cacc2df13331f30b7c6eb9cd20d07f07dc3ec0f705b56b948d4332f223228957838ccc7cc8f00ef1791d8c1f40b70f90b603ac5b1cad02df12b40b7c4ad02df1)
]
set_option maxRecDepth 4096 in
set_option maxHeartbeats 3000000 in
private theorem cert_ok_42_2 : (runCert 42 42 23 21 12 false noStub 200 ⟨0, 0, certBlks_42_2⟩ 0x20000000001 0x1fffffffffc).isSome = true := rfl

private def stubs_42 (I U : Nat) : Bool :=
  (I == 0x20000000007 && U == 0x1fffffffff0) ||
  (I == 0x20000000003 && U == 0x1fffffffff8) ||
  (I == 0x20000000001 && U == 0x1fffffffffc)
private def certBlks_42_top : List (Nat × Nat) := [
(7,0x2cb2c0f2081)
]
private theorem cert_ok_42_top : (runCert 42 42 23 21 12 false stubs_42 200 ⟨0, 0, certBlks_42_top⟩ 0x20000000001 0x1fffffffffe).isSome = true := rfl

private def certBlks_44_0 : List (Nat × Nat) := [
(600,0xbd07e07d03fc09e595f4510c9dfcf10e1f3c443b1b926b047817d07e03f03ec22ee3f1883317d0bc07e03f03ec1fea1f1640fccd5f7273154d19e0b49ef8cd9110e075c41d71075c60ca5cc4e87f02f40fc0eb0b9073041cc1ad566fa247805f44e81f80fc0fb02753455b84b84790bd07e07d03fc22e89e59b8dd89e177be458e50075c526920709730bd0bc03f03ac25cc2f42f01f80ff031fc21cdad80ff09bd68dd5be89162ed897337b17a13b0bd03f03ac1fe574b84791f917b13b0bd07d03f03ac197be46eb8e7b06774b80bd03fc22ea3ed95f86fa24547237263941dfd6e0f484371baeb8e7b06786fa497e18e5077f5b83cdcc94741742d4dccd483b31f50b6c4ecc2db13b3c4ccf132013807e07cc0c8308744383ba1fa07ec174b3407945e84e01fb04358bb93d625ccee4cec4e01f81f00f7087c59ce5de946b83044315345f77be33644b1cec4ccf17b597333317b07e03dc07947385ec1f80f7083a8bc5e5ccee4cecccc5ec1f81f00f7059ce546b847630bd5dfcf144407d71110c65cc5ec5e84f84ec2f41f80ff0b926b01214b823c0bd07e03fc198b423c17b0bd03fc1bd60e97491c98e5077f5b83cbd0553733521ff49d8ddd357838ad07),
(600,0x7f573313873613d1390bec22c96d1cd85e85cc4f44e42fb015ccdcd8dd84f44e84e42f81f41d7036afdc3b32f2c4eccccb13b32f2c5bd5bd14e0bc85f05e84e00ff03b3c5bd4ee44e01f00ff097317b07c03fc12ce6f1083b30ee4de05e81f40ff04323327fa361f163cb145cf1baebae39ec16d8ee49f07eb087c59ce545f840f2e5cdbd05ec5f02ec1f00ff02f314c8346f437833217313a0b807d03fc0d4ba268f9b3b3173c45ccccf1333c6eb9ad8edc7e81f80ff05f840b4b425ad8edcccc5ec5cc1f81f00ff0165f0f31ad8edcdecdc8bc81f81f41d40ff09fe35ad82e16d44f02ec1f80fc0f80f30173c54d9ad84f01f81f00fc0f30bae6b65b517b07e03fc17e1097c3cbcc983b30434bcb12759fe3454b55a6f5a3b31f3c443713b3c4ecf1bae12411e07e03fc25cd4dd2dc1f80ff0692dc1f80fc0fb07f983a5d6cd4678490c8f8fc34b3b3c4bccdd4914ccf1333c4ccf1b9fd45e82f41f80fc0f307b76784ae5354b340f2c5335274173c4910c333075c4bca3f0d93d322ed83330750bac4ffdd0753b22f4c41d4ecf1075c4c7c0eb0b849047c2f01f80ff034c7f03756fa2456b613b03f03e03ac25f26f5a32013a03f03ac18cdad564b847917b13b),
(600,0x3dc1cd0cec5f00f80f7087c597d99e12a7e77f3d5e0ce85f02f81f41f00f40f306b67797fb568f5034b274c4bccdd49154e5c112173c45cf1173c50700eb0b906f012233b33a17c13dc21f162d07302f36fa2451e51734f613d0bbc1bd1ede4f5883457533a13d03d03ac16d22e8be195521e44f94b21fa0bb0bac044b1b8e77012853627b17cc22e995b254e7444b05b36fa48912812233a17c13803cc09cdde8b158d5ce54112c444b1b848ed390b706786fa495d8b261e05e1a112c444b1bae41cc079705f65781fcc1c7b793d61bd97dcce84f40f709bc6d7dccecce85f04f40f7087c5954849c4490e05f00f40f3073977a52e5735b44b864b6b8149e22f1740794fd93e42ec1f00f70a3217b3f733a0bb07c03dc0c8074f03201d3c07945ec2ec0f70320113c18d545f84056f72551e53f64f90bb07c03dc15d09d12a3233a4f92740bb07c03dc21e05e25f1a33a7364f927413d13c0bb07c03dc14e69f9c2f577f3dff4ddd347623530eccbcb139e10c0b8c0e7842c4e02e00f302c91e43b317b07c03c075c0eccccb139e10d13803cc0ccf11e313807c03cc07905ec1f00f304b340f37230b8b47b427c17b3b90b8c0bccdd4978e784e02ec1d705fa805),
(600,0xd45438245e42e82e31762f174331f3c50cf1433c68c85f02e81f41f00f80f70b84a04884500fb063377a504a05f05e41f00f80f70533419e127fa361f0b433c4bccdd49160ed63203f607b07513cc0e7b039ec0e7b039ec0e7b0320c1ad9fed550d2c539e27713c075c0932007b3f607dc0e789dc1f703203f613c07bc0dccb2449c1ecfd85f04f01d708fb162e99407cccd71335c4cd713783fa07d07b03ec10e4fe85f01f41ec0fb0423f0d2ccd712f337524593d601d71a3233a17c1fa13c13a03dc01d717b4a322771fa13c13ac2e8b333a27c17b13cc1bdd5375158d5425012833a1fa1f313c03dc28c8ce85f05ec4f01d40f70145cf137a57b7e1f0b83b5a8c8ce85ecdec4f02ec2e00f70b84a0ce85f05ec0f40f30145f28c8ce82ec1f40f7087b368c94dc5ecbd80f80f40f3097c6ae37317343824b7f98bc5ce7b039ec0e7b039ec0e7b039ec16cd440d2c5a326f56f437817c13c0bbc1b17ca3237b13c0bbc2ebae7b4a3217cc16cd440517ca320bb03ec21ecd1236f697343803cc1af252dfe62f17baea3217c6773f60bb07c03ec0d8fb14be199b23fa33513c1380bc0bb07cc1ede4f5857427449dfcf3341f3c4cd31334c4cd31bae7f373317c03e),
(600,0xf02f80eb07b36323f717c0be03ac09df15373f62770be039c084b93f63f417c0bec09e925774f83fa3f617c0be03ac2150fda2d1bd8fdc5f02f80eb06bc9458f95f56cc800e4fd44f02f81e703200393f513c0be079c20ccfe93e44f02f81e70320119039c20ccfe93e44f02fb0320c13e05f02fb08fa97c698e506792483200390be079c1ad1bd57505baeb8c830320c0c8308333fa0bec23ea5f1a6176796fa248154c90c925737be4473f11cfc444b14f2c6e320c0c8307b597c698d15533497e10111c6e320c0c8307356144b25f8415cdef91bae12738fc20da5edef919bc423e57d55dd2e9b112c50d23ed1e5924523858bd5dfcf7fd3774eebaebaeb8e77083353627c1fc03ec25f595546fa4903493201f31380ba07bc0b39e13803ec04a04815d85f01f4ceb039e2f6138c0b545e42eb176ebaeb8e77039dc0c83012867553733ac1d7f66a2e995546fa4902f33752451f3335c4cd71335c60ca8c85f0cdc2e81f41ec0fb034b335c4bccdd49164f58537a325f543813837b03dc14de8c95ccdecce81ec0f70537a3257337b33a07b03dc2ebae12843817c03ec04a14d85f00fb097d658d544a1ecd12837b33a17c13803dc1ad9fecb405547cf1b8bccd),
(600,0x17dc1c1244f84b917dc1cce3e9a5921138748b453523a17dc12c945f3559e51250e58204471112c6eb8c8044f06b655de944b25f74502732342c593367253803c0391fbc05cf1bae8745b653813d079c18e5024bd08160ce8c99c85cc0e55dd3c87ef0568c95d45f1ac96e13d89ec7ec2eb0742d11cc2e315c2d12c90cb127a4a3e5b112173c44482d311120b4c444b112311243427b13dc2eb907301234b81fcc1cd95e12e07f307195525375364b227b13dc144f2c52d59d166851232f613d1380ba03cc05d0b1e01125b527b13d0b4c19ea26f64f26f427b1fa13d0b4c23e52e9b5f8639409a7c211f9e112c444b1112c58de2d08ec5ef0b84914d45ef01e2535c19cd7562d12dc8ec5ef05724942481448c4487e84f42e00e70422d1ed12c85ec2e1cd8feb0860ccfd05ec2e28ca5cc8f3073ea58dd4dc5ec2e13e305374f34f823c039c14dd3e08f05ec0e70bae5374f823c17bc0c830320c0788feb07b33fac26de0a7c7986735d5514dd3e08f05ef05f863940914853723c17b0b84f84b93f4c12112c444b1112c6eb9ad54d53e05ef06b55785354f8c19cd75546b34b94b63f417bc26ed224814449cd9acc7e82e00e70a3d429f9c97c6a0ccfd80e4fdc4),
(600,0xf84f02fb0bae320c1ed14dd2e42fb097c698d1548c80fd02fb06b47be45752e8b34b83f63f413c0bec128fb479662cdec8fd1fd49f04f02f81e705f97ce7843f039e10fc0e7843f07b44b95370bec0c8043f07be45fda5f1a5549334b83f613c0bec22ea3ed1e595f863942e49a079c17e18e505774ba6cdd492f4156e0877f3c4431110c44471112c4c80440bd84f42e80f30679457e102c9110c44471112c60ce5cd1cc8e84f44e02e80f304502cc80743032011207903cc0c80bd84e00f303201d0c19e5140b7756b423b5b80ba079c27edd3201131fc13d079c28111c444b13201d1c1ddd9e512d0e17244471111c444b11e563547323a0ba03cc2e320c0c8309736355781fcc1c87c5a5cd2e48ec7f00f308fa697cd5532499e512c9439608110c44471112c6eb8c830320c1cd585b25544b2679457e10244471112c6eb849044c8e87e85f44f705f35544b24503201d0c0c8074303201d0c07804485f707756b443723bc07807430a7d4509fb75c6844b1320112c15e14dc9ef0320112c15e09ef011ab8486ec15c949bb712696d22e9047964c8044c7f04f41e70a044b1111c55cd9e514385c9111c444b1111c6e8748b423b23a17dc0c8307366355b7578),
(600,0x3f743813d138c2eb848cde04f70115b4772dc25f5955487b4b6361d07ec7e84f704b23737be44b8343f7a329732361fa13ec1cfa94742f6236c5a7f92785d8e509337f23f403e17b0bec24cdfc8fd00f85ec2fb09337f23f403e17b0bec11e0fdcde05ec2fb09337f23f417b0bec24cd2e02f82f309335770be0bcc19d558b83524b96325373f70be03ec23e9a6d4464c9fccfd22d07ec2f81f706bc96ebaeb8c8308b34b81fb0bec23ed963455ad144919333780be0bc07d03ec21ed2d8d7f95eebaeb926b0634559d945f648d47e78e7b039ec0e7b039ec0e7b01281de17cc25f27f9a55448dbaeb8c830320c049f0127c049f011eb70ab98a07a1de6f1b97c69551212812043817c03ec12d8d7f95dccd5e07e45f04f307335781f917c03ec04795e0de00fb09bb5f648da3da7e712e0fd87e45f04f02fb03f61f917c0be03ec04785f02f80fb017c0be03ec12e05f02fb05764b817c0bec1a55ed945f64a5f4d8ba8fb661d08e87e45f02fb01201f917c0be03ec04807e45f02f80fb03201f90bec15dc7e42fb08b89bc6cdec5f02fb07f68fa9fe69550d8743751f917c0bec22ea3ed93201f90be07dc1bedaf254b27be458e503203f413e13c0bec0c80fd04),
(600,0x87c59ad90320c07891d84f02fb087c598d10c99e125f716e320114c18d1232010fc1ad97e106f717367925fed550dccb7be461d22d08ec2f01ec1e705356f51383f71fbc08ecfdcde0bcc2f01f70347889f0fdc7cc1e704ba25b8334790bc07b03aa32973c1cfa95765373fa03a23a0be03ec14dcfe88e84e02f81ec0fb0b8c801ef06786fa494dcfe82f81ec0eb08fa67944dcc92e5f1a3203f41fb0bec0c800eb032003ac2eb8c8306f75543203f40bec1be9244b251d31474c6e3203f40bec1be928333fa0be03ac14d23e912c997c684e01e71664ccde07cc2f82f01f40fb087b4b635fe571f3c47cf11f3c4c808d82f81ec0eb05374b93f70be07b03ec14dd2e47e42f80fb07b45374b90bec0dcdfecb6fa265f1a634559d94491f9e39ec0e7b039ec0e7b039ec0c8306b67fb55448d2ce787cc4f00eb0244a1fd4fdcfd84e01f703204363f607d03ac0c80fd84f01ef03734b82c98ba65bd01ec8ec7e84f3027c7361fa13c03ac2eb95e0fdc7e84f307fb55473373613c07bc19e1be922c97b257837823b1f307d03ec0da3da7e724cdfd4fdcbcc7e84f02fb049ac126b049ac0c8306f77fb5542d26b05752f3359e494b27be4448cfdc8d87e84f84f70833),
(600,0x37524573357813a03a73613dc048dccc7cc4f41ec0f3012373313d07b03cc048cde04f41ec0f3012373313d07b03cc2e12457837803cc1fed587373317c07bc16ce8f50512349cc52c9ddcd96d0fd85ec4f44e01f70641d50d4fd31629f9c2f6075c4bd81d712f6c5bd14dd2e4fd02f80fb02f6c54dcde02f82f01ef011e4b917c0be0bcc15d909fe34b161c94dcfd09f05cc2f80fb06fa254dcfd07e85ec2f80f80eb07b62f8655d94dd2e4fd82f80f80f00eb06334335944a5f1a7b317ca323f403ec2ebaeb84a0450de02f00fb05123457b3a3243317c0bc2f6c102cddb1376c4e42dc2e73543717c0bc03ec104b634b169f9c9326f65320bc8b44380bec1af259335b25733f61fa17b1380be07dc19baebae1281207b43f417c13cc1cd99e12416f0b14dee11f3c6e2f3375150e097f95c9d4fcb110f075c443c1d718337f53fa3f213c0be075c0c8043c4e82fb031f10fc04854dcfc89f02fb097c68dd491224394783fa0be075c1acd2d1858c8045043c1d706b47f95c43f193313a0be0bc03ec043e4cc4e82f82f00fb0422e0d87727797b6c43f13758fb27965550510f173c443c5cf110fc6e8b43fa17c17b0bec22d05f05ec2fb097343917c17bc1cd58),
(600,0xf0d617dc8d0b150cc2d3123613d5b83783750bc03e03cc28c8dd8de05f05e42f00f80f309334793782361790bc03ec0dec7e85e44f40fb012117913d03ec14cd7d929bc63940bd0815fe8d8365a5edbbaebae1dfb4e42dc1de944902e0ce5cc9f07f00f08e80e7041c1d0c20ce5cc4f48e82e80f307fb2eebae320c16cdde9449fecb43961522ebaebae320114c1fed56b45127772c84385c77ed390b701dfb4e42dc20ce5cc9f04f48eb031f1d0c25cd5d92e48ef09735764b943313dc108fa692bae31fc079047f08b463527cc26edc8fa696cd4490e585487366b463627c5b81fcc1cd98d89f16e08e87f3041c1d0c14dd2e56e10d84f708fa698e50229f5dbaebae41cc0c7f01e027cc28f29f5d8b463527c17dc21da6edc616c956b4512210e172f3145cf10b4c61d14e01ed1d88e84f7057727c47623a17d13dc0bd055f863940897b4ba6eebaeb907305b351be925f86394085752f3175359e497be447cf11f3c4e78fd04e00eb049039e3f417c03cc0790de00f02f3032043317c0bcc0c830320c0c8305b35129736374393f417c03cc182d039e07bc16e9f36e1e43f43f61fa13ac0da323f62f81fa07d07b03cc0b8fb66eb8e790ccfd05f05ef04902f3),
(600,0xc26ee8f5c7f66a2e993756fa26e3762785d8e48b9ece5ccdec5f04f42f3035ad89cd9e1de88d1fecb556cd449016ebaebae83337b13d0bc07b03ec16cdde9449034bbaeb907074305f6490360ce5cc8d84f48e82e81ec0f302eeba2d18d48d82e81ec0f80f308fc34b439608375138c59baebaeb877ed390b7031fc1ad21edcd97675556cd449036ebaeb8c7f031fc048d2e11e44f708ba657556cd449032023613a07dc0c808d84f44e81f7032023613d13a07dc0c808d84f44eb067555440d8b457647923b47403ec2e83323613d13a07dc27f8d5374364331fa13d03ec17d14423e9abaeb84a047c8ec1f40fb05b3517d928fc350e58205e71179c45e71610c04808ec4e81f40fb05f6579368f12639408a7d760ce5cc4f42f02e81ec0f302f6c5cd52e42f02e81ec0f306b64b913d0bc0ba03cc15d909fe35a375c52e195f72342c5bae83313d37b0ba07b03ec0d2ee83337b13d23a0ba07bc0b87453807b23b23a2361fcc1220dd44e31652d00e7161cd57d55dcde05f45f30375c6e1214b857317d13dc26f107356f547937823617c179c0d2195764b967247423a17d17c03ec1a4b4039c5812812003e17c1380ba07bc12d31a3263517c1380ba07b03ec23),
(600,0x433c4444dd311104f2c444b1111c55d5ef914343494c4471112c68c8de0af08d82f01e80fb07be44d27243728440423137a57b7d3c84dc1e714b864fe21f16110108c444042312b4c6e77423c43a13d03e03c03ac17e18e502b2268c8be48ecaf00f80f00e706755f72757be465e5fed5354e8ffdd8b22bc23c2360bd07f07e03c039c1ed4af08da5cc1fc1f80f00e709322bc23623c13b07e03cc2e83337923c23607e03cc0d1e12362bc23c07ec16dca63940784af08d88f01f80e7077f5b83d32f60b9c4df9a9e5cdccc8d8ee02f41fc1f81e80f00e70abf7043712b4c4c78bd42e41f80fc0e70b849047c8f02f01f80ff05f66b9490c8d77f5b83ca57b7c43712b4c44371ba1cc8f02f41f81ef08ba639420cc8f02f01f81ec0fb043497d357d5ce9377f5b83ca4b8649cf110dc6eb907306b67fb54d41c10dc16e0f6786fa497e18e502b24f6251d14dce1742ccd481f3c47cf11f3c47cf11f3c6eb9073083357553627c13d03ec25f59357e1be8932023613d03ac1ad99e1de9fecb556cd4498e50202d01d710b4075c42d01d710b4075c41d71b926b05364b817c13dc15d94d92e05f04f706a2ea5f5977935073041cc0c8301286755364b8c1d5755364b8),
(600,0x2360bcc0d31f1cf0b8c18e508b43f90bc2bc23bc22d02f1cd8af09f00eb025fd4de0af08ec2e30a3d639429f93e9c9335382bc23a07a03e039c0fcf149a1cfc17e18e5053737b27c27723a07a039c27f8d265f12e5a6763b77bb505d8a77f5b83c448bcf13202f30b907b07a03bc04471112c4fcf1111c55d1ae5244f8f2a323782f32bc23607a03ec0dbaeb8790de0dec1eb06b948f8fc351e15edf3f4c51f94ede60dd4adb14b864a10f2b4c4c7cbd42e7031f2f32b423603ec0d10f07ac44431bae31fc17d9ae52453e8a1df23607a03ec11ce9f8f368f5c2f3c4ad313f62a2e92e19baeb926b05f6499d8f351f8aede507848d84f84f701281e110f03bc0784bcc8d84f40ef034a1281e11122f513e07ac135772b64f313e13d07dc22e92e191cfc444b1bae41bc0c8307b697d6545f54d06c44b05f667848f87483437837323613d07dc1ef9134af206b67fb558e5049a111039c12684480e7049a111039c15d5ef9136ebae2f923c13d07b03ec138ba639425f4d4b8479651cc8db14385c44b13f3c4c80fd0bd44f02fb06fa49ef9149a1cfc17e18e509338323f62f527713c0be039c12e11e598b37b27f52f527c13c0be07903a039c15edf3733cac89275),
(600,0x4def919337f53f723c07543a13cc0e784480eb0112c44a07784485f01f40fb034e7844b03756fa2454844b1112c5ccc9f1cd81f40f80eb03498744b273317c17b13c075c05a3da7e7126873c1e701cfc6eb926b06755544f33526873f06793752454b27be4473f11cfc4dcf1373c6e39ec15d94dd0e02fb09fe699cdbd531223f917c0bec1ad19d53cdef9155487b4b63452785d8e50275c41d71075c41d71b926b06755f6362d1fd45e82f40ff06793756fa258d1549ef911473713f3c6eb926b011f23c07e03f03ec23ee5f59634557d924733452764c4db1136c44db18b47f523c17a0bd03fc0e7b04f65f8248f19dd2e02f42e00ff08ba8fb648f15dc5ec5e84f00ff09bca3e27a6d5485472372639414dce40db448adc0fcf11233f923c43a07ec11c9040db448adc10c8d38e784d82e01e40eb0266c99dcfd4fe8fd04f84ec2f30439621c8fe49dc1f48ec4f80fc0e70a7e4fa721ca8c8fe49dc4f82f41e80e70a3257637b13e0bd07a039c0ad09d7157623c37b07e07903f039c26f4e267f8d97c4b968737110f136c4dcf1bae97383337b0bc03fc1ae5be927be679453d8e39e10d07a07903e03ac17e18e5034957c804a0784ae00e8af301e43783732bc),
(600,0xf10d85e81f80fc0fb09bd2b968dd312b5595485110c44431b8e46d120b705b54a4cdfd50e90c85f45eb05b740a14c80ad05e48d84e81f70356e0ee81f4ee08ec4f41eb05b43b823b17d17a13d07ac21c88ec5e85e44f44e81f41eb0345abf72eb9bd4af08d84dc1f40ff034a6f52b507d17d17c17a03fc0587217c6f357747947637b03fc21baeba0cc5e44e81f40ff05f648d161d05f41f53d4af0ad7073a2a5cdbcd1cd0e85f04dc0ff04b2423e53a3e6cad31bae43a43617d17a07e03fc16dd028ad05e85e44e81f81f40ff09fe3456b647517a43207e03f03ec16d4ae528fa9bd69ef918746772b513e0bd0bc07ec21d19dcad48f02f42f01fb0baebae1e413a03ec1bd19d554d28fc344911e4af02f02e41fb07f829ef91165cd6d18d44f82f42f01f81eb0abf705e714f6751cc8db15e2ed0e58275c6ebaeb9073041cc21cd1e05f40ff08bb61783c556d5ae5be927be67944a375141d71075c5073041cc0dd456b96fa496dca31d27513703f03ac10700eb041c03ac16dca375162d05f50d84dc0fc0f80eb08fa9bd69ef99e515f8639413d89537384481d71275c41d71075c41d71b8c7f031fc1ad176796fa2526b06755f6275358d15512144471573373),
(600,0xd1349a1d0c17d9267577955445034ad312b4c4ad31bae391b448adc1ce93404a048cdecde01e80fb0675779355511111c444b17f543a17d13dc13c91404a1fd4de05e41f41eb0362cdfd52c85f41f45f3073b984471112c6eb9073012257717d13dc26f1b315b4492dc22e995544f24503765dae52110c44471baeb906f07f517d17c13dc22ea5f59517d9ae52453d10355f20111c444b14f2c449c4851d88ec5e41f7012712111147623b17907dc135f66b94917fa350dd629268743049a113c126b08b427c2bc23a17d17c07ac115b74107074306b96fa48a112c444b1b84a13dcaf09ec5f3073a4d07044b06b96fa4a2e96dd0291e59111c444b1473c507074706b96fa499e51290e17375245112075c4ad312b4c6eb907306b96fa496dd7e1037524553b291f9e111075c44481d71111275c44441d71bae8748b44b323b23a17dc1be92244a1cd8de08d80fb07798fc275361d22d13e53c85f42e41d705f373a4c4471375279660f1515fe1ef91290e582b4c4ad312b4c4e785e41fb0bae39dc0c4ed124b708ba65340e78ad01f81f7077934abaeb8e770313b709bca3e6d9cd340a3765ce785e41fb02bc5fa825cd0e85e85e41f81eb08f89bbabf722c95d48),
(600,0x7ec15dd2e897db5384f807b03d4741370bd03ec13e14cc9f09dc2f42e00fb03f3c4498fe8be41ef05b75f8404ec2e01f81ec0f304f69bd38dccb33827c2771370bd07c03e03dc0bc8c265f12e5a8b43f92770bc7361370b903fc043f1bae1e207b03cc1ae5be92447841ec0eb0a3d5b75f8409809c2afce37837613d0bc07b03f03e03cc09ccd2cce69f93e9c6767bb5073311cdc443f1baeb8c7f05f573a4d9e127be450cce37230b39e1c90b807a07903ac091cac4437110ec4ad313b29fe34c2f3136c4cc8b265f12e5a2732b5c50dcced631f409c20d0fe4fc80f5bd8de01fb083403d37827c0b807ec0780bcc9f02e01fb03322d2e8931f309c17d533203f513a07e03c03ac11d90dcced66e2d0fe4bcc0e9cd98d44dc0ff0339a7e4fa714e10e49f11d02ec1e80fb053843927c47407a03e03cc04a0424ce01f00f80f707395bb30b9b73b797c4b9699d9eed457c805d8a77f3c4431110c44471baebae41bc19d60f1551ae52453d16dd034a49a1d0c126874301281e027513a07a03e03ac07809f09d44f40f80eb04f45b740d2844b1112c444b112127c2bc13d03e03ac13d16dd097d34a4796494732360b8c57110c44471112c44431110c6e49ac17cd6),
(600,0xc29f9c80cc0fccbd314b82e3ec9e592743f33b4c4bdd7168c9fd45f00f40f10e8fcc4f301264f927c03d03c13cc04a1fd40f40f05f04f3012612033527c13cc0788cd49f04f00f3031fc0c7f031fc1acd887c5a0d22d09f00f40f306b83132d4e13e51d8cd49f04f309bc6d414c801ef012612027c03d13cc0c8306b67fb2c54f36f7559e497f56357364373f313c139079c28f69f9c1cf177c49e174b23b242033080cc09d454f32f335ef9180cc0788bd4bcc4e01ec0f301e510a13807c07b03d03cc0c2c9d49d04db11e213607b07903c03ac0dcccc8b24cd04db19737b50bc07e2f527213807b03cc0b47e78e78fd10e8ad0acc2e301281e12f513807bc043714f4347947284e01f01ec0f70307902f10e84d81ec0eb03325f824b1e310f3f707c2b82b4079c0ec9ef915b74043c9cf1809c2afce7f507d73633427213e13707c03f03dc0ca7e4fa728c90e8fd41ec0f44f82f40fb0275136c68c8ce09dc2f41f01e40f80f7030bd8bcc4db13322c93f32b2c49d49c84db1250dd61cac4acc9d712f62f3c4cc8b269f93e9c97c4b968c7d02701281e1409c203301cec44914e0decad02f01fb05ba347944447281f00f40f30315ecb8745384f92b827213a0b8),
(600,0xd71112c564f01247330bc07e07b03cc17d923448c5e84ec1ec0f00eb04f637526afce14b68dc1a37068ec0488bd45f01ec0f3031b112c16cd7d923b234b14c7044c1d40fc0eb05f8258d68f502777366745354f417b13d13807d03fc1ed99339529f9c12768bc0bd89d04db124bd89d312f6274c5ed14c89f0ecc5ec4ec1fb0334c449c5ec4ec1ec0f00eb0a3217b07c07b03d03c03ac0c25ad85ec4ec2e01f80f304b357640b83750e112136c44484db11cec6e6b64394b917b03cc1be923b6255d905f52cce1314bd84d84e7158f03fc15d93e1acd6cc5ec2e00fc0eb0112c563f0a3d5f840edc5ec4ec2e01ec0f00eb04f6abf38b241ecce09d05ec4f42ec1f00fc0f70539305a7e70bd89d312f6178c444b1112c64cdfd5ad54dc4e02f80f305766fc5f840b2f6c52d13e0c2453bd9a02f080cc0bd85e312f6178c45e3111e4b92f517c0be0bcc04a04785f01f00f704f8739316cd0112c4cd10d9fed5519e1212868bc26f4e2c580cc0bcc5d499fe365f1a2f42743f3c4cd0bd312f4274c4c7cfd04f3012627c13c0bb03dc12d0c3202f427413c03cc1fecb6f7549111136c44444db11e51112f913603d03cc1ae0c2d5cd37f56355b703a7363f313c13903f),
(600,0xf81f01ec0f40f30333c5bd9bd54e05f01f80f40f305f54d5d1231b2ce789dc4d82e306378b417c13607b03cc22d05f04d81ec0f40f308b417c27c13603d03cc22d05f0ce89f04d80f40f30554304958dc5e81f01ec0f304f54385e0d14e00f68ca5cc4d82e01ec0f30a4b39e3f41360b8c0cd1be922603301e503d43a3f607b03cc0ba3203d03c67743a3f6277136c09a325b25733f93f62f517a0b807cc1780cc22ccfe99dd2e0fd8cd04d82e306fa24be128fb66033039e38bc0e78bd45f02f301e511e2f907c03dc049c478be41f00f70b8e7b06355049c478de00f708f95f54d29bc40c9736f437a3782f517c0bc0bbc16a325b63783342f517c0bcc21ddfed56e8c80f50e8fd8bd41ec0f308fb4b897d65ed65cc5e82f01f81ec0f307b597317a0bc07e07b03cc1ece5cc2f01f81ec0f3039ec25ccee42f01fb07fa87c595c945f54d23f617a13b07e07b03cc23ed2e25f5943233238b275345334273c4cd01d71334075c5ccc0f4bd45f05ec1ec1d40f309327330bc2f507b03c03ac2e7f573317c03d03cc17d8d574274319e1240b167070abf38cd04db110cc42f22d1cd4bd44e01ec0fc0f303342f2c4c2c9d09cc4db124543da04481d71112273c44481),
(600,0x47217d17a13a0bc07c03ec15cd0d1ce932a1ecbdd727534580cc203301112b3c63c81f91e50e8ae02e41eb0111c59dd1e42f41f80fc0f706774794720bd07e03f03dc12399dd1e45f02e41e80f708ba3b340c8f213d4793b42b80b907cc1bcd3cd74f22b5c50dd677583c54a15bd81e80f50e8bd01ec0f309722f903d43a2f407b03cc2eb8494be44e41ec0f40f304cc87303d17c07b07ac22e96dd08f22b313b07e07b03f03cc14d0e28583407a03da3297343a2f407b03cc292b3c55d54e9d1782f62f4c5a4732f4c45dd74b82e4ccad05f42ecdec4e02f00fb080cc2033047217d17a1370bc07e03ec11c8dec5f42ec1f80f80f7043330a14ad05dc2f02e81f80f80f303324b82ce47617d37b13d1391380bc07a03f03ec1c2b3138c473313b3c4acf19334b837b2b317d139c1ae52318e0a2f42b2c52e0b153dd6e9f11110ac444442f1111c4447187237717d0bb07e03f03ec04852e0ddc5f41f80ff05b56b9498ece5fc30bd313325f74b82ca150ea257597d349e597be4602f080cc09d04db1136c4794be50e81ec0f40f30b8c80fd81f81ec0f30635513d8e30e78c2f06786fa497e103732c980cc0e78e2f04b76f65382f517c07e07b03cc1bd8be45f01),
(600,0x290253c84df158c812d04f42e40f303201d0c0c8074306b929be894f248794af05e00f40f3032011310903ac093201d0109c18d5073931fd1ad85f1fd51c8ae09f04e40f3057b7ced1de945f72e033031f110c0c7c447031f139c13d1030784444af0acc1f80ff038a3201102f42b207bc0b49a110c0444bdb11281e011013907bc0c2c4a04845f0af0ac81eb04b92877cc281f80ff09bd3a7f9a320c0c83043903f03ec22ece2c790af04ec1e80fb0284a1cd8af10c84ec0fb0484a04404284ec4e40fb093d31bd81e92d0de05f01f80f80f706dbd91c84f44ec1ec0f80f709b82b87e3f1832040dc044711d017c13d0bc03ec108333740bc07e03f03ec14d0e87c2e8c8de0af0ad42f01e80f80f304372a03304f2c44a078444706b94a2d13c80fc0f80f704b5390dca1e51d010b03dc0aca1f0b6f683b31fe9680cc1070443041c110c1070447043338c43947813b07a03e03dc23f186f66f337817c0bc07e07a03ec1b9333782b50bc0bb07a03ec1fe90dd62844042f1110c4ad3112411f1100bc07e03fc16d5ae5238cc8a53a2e9f55e5d80cc28c85f0dd85e85e42f01f00fb01e43783761790bcc04a1fd45f0dd85e40f708bc31ad0ed145322b5c50dd6933),
(600,0xf01fb012111a2bc2b817c07ec22d1bccaf05f04e40f706f32bc0bd03f03dc10ce8f8e30a4ba6c48c9f04f53d85e00eb01224f82bc2b803ac22d09f0ce0af00f40eb031ce8a9fb3b64c94733b40b8c51cced02e319726f32bc0b90b807a03dc04d82e41f80fc0f7053443383a3a2f0c2a3dd72b5c4ad7112577313b0b933b139c0c25dcd8d82f50cc4f42ef02b741fd53e13d93c90c84d82ec1eb04e5c92d8ae11d11cc5e82e01f308f75d3c84dc0eb13366e4e16a7d74794480bd81e80f40eb097333313b1360bd07e03fc25ccaf0acc4ec4d82e41f80ff028e8b46b417c03f03dc07841f8af01eb08b417c2bc07a03dc21ccaf02f41f80fc0f7038c295de2d1dd00fc0f50c82e7048443112512017803dc04805e04f40f701202f613d03dc13c9240c87333313b0bd03fc13d8e93387313b2bc0b907ac0cc8a8726f66b227b27217c07ec12e9b269f5d1e20b903f17d0bbc07896cc5f44d82ef01e22bc17d0b907ac0cc8a263c84ed0c8bd85f44f42ef02b7424c96ccbe45f44dc1f80eb08363366e1f16110109c4ccc4db18337f52b317d1360b907e03f03cc18e0a395edf32007ac0c801eb03202f617c13dc04865ccaf05f04f70320c04a078706b683c55ce93),
(600,0xf02e81eb0512c97e103b64c4444271110c44431110c60d22d09f00f80f40f00eb073977a50c2e0cddd49f09c84f42f00f80eb04f45b72903b32f2c4acf1b94d0cc8b41c309c16d5ae5be92293d8e11110bc44471111c62d0ee84e82f00fc0f80eb04f639ddcba324773b40bb07a03e03d03ac0bca2f0c2a1ed0e1757534980cc0444acf18f2a3257707c2b81370b907ac1fd4ed0acc4ec2f41f80ff01234733b313b07e03fc1fd51c81f81f00fc0f7043331ae524f2c52d50dd63a0f152877ed40cb703202b81370b9c0c7c4e42ec2e40f708b47f50bd0bb03f03dc22d1fd4af00fc0f705b56b948e31f1390b903dc0ecd6dd030a2b3c55dd4e11d89f05f04e41fb0b9bd4af04ec4dc2f40ff0a3e395dd4e09f05f02ec1f80f7073930a512e9b3b4c4ed313b4c47944e42ec0f701e503dc14d16d60e8e6b96fa4a2f0c290e17110c444711287f517c1390bb03dc12c97e106b830c8044cae05e02e00eb073a28ed932603301e107e2bc2b80b907ac22d1dcc5f0af02e41e80f707732bc0bd07e03f03dc1dcd1c8af02f41f80fc0f70490cce30a3b3c44944809f00f7012027c3330bd03dc0e30784accaf0ae02e7029cd18d42e5cd84f44e40ff071bd80f5bcdac85),
(600,0x3b3c60d22d00fcce8bd84e02e80f40f3031fecb3b3c47955d4acc4e40f70304a07844244e02eb07fb2cacf141c109138c0b53b78acf1b90d8cc9fecb4b968ad49cb14375a0f0a2b3c44271109c6e43a33a0ba03f03d03cc0c57713b03f03bc20f0cc96dca6b69bc428f8e7fb2d2e9b109c44271109c44a078445c1ec0ef012833a0bd07b03dc07944240f706b97bb2a2f0c1e357527c07c03bc1ad0be9d97357513b0bd07b03bc23e0ce6afdc5b251be9283a390e17544484271112c444b1bae41cc1ed49ec4f40f7083b87c59fed567848e7844b063573977a50c2dfce8c80f50e8af09ec0ef032010913807b03bc0b5b773a29bd94e01ec0f50d09ec4f7012843a2bc27b27203bc16ddce8a8f99bc4ba6cbd82e71338697e103b64cdd491602f080cc0440bd0acb12f4c4bd3112437b13d0bc0bac0490dec2f02e81f80ff039ad96dd0365cd5e0acc2e82e41f00f40f30372324ce5cc4ecbe4ac82e82e40f305f373a4e0f1fed52ca3b3272c4ccf18348b403f03d2f60ba03cc1fecb3b3c50704dc2e40f70b907305b56b9490cce307884240fcae02e82e40f302e0f0a2f4c4acf11092f4c4b83c292e9b1093b4c50e17544444271109c60ce5cd3e13e53c8cd49),
(600,0x39ec18d5ce545b44d23b234c112c68c8ce8ccc5f04e41f00f7031ece5cd2c8decbc85f04f42f30350ccdd31a3233a2f217c13907c03dc20ecc87c59fed597353617a03d17c13d07b03cc042f1b9ed05e82f01f80ff03849c42cdec5f04e40f7031fdd6d1397d362e92e19333179c54e9d3b3178c55d9a40b2b4c6ebaebae8734f32fb13b0bd07ec1551340e07e37b2b40bc07d07b03ec0d2d5de8c99dcaccac85e01f00f7030acf12b4c4428acf130b57c80acf12b4c4428acf130b53b784e71ba0ccdec4f42f01f41ec0fc0f80ef034428acf130b4fa70acc5e42eb174448acf13b3c4acf1a327f517c17907d07c03dc2e7f507e07d07c03dc20f1de5543339ce5eed43044b1112c4e785e41f81f7031fc0c8307f797d655c9eed41e5112c1dd9ede2ee3f24f587f517907e07d03d03bc21ee0ea2f1738c43473a4cdbaebae39dc07953d92dc1fb0621d17dd0e04ec1fb05e0f154d039ece5cc1f8decad05e42f3034794428be4af0acc1f00f7030ad3110a2b3c4c57b7ee8339736f237b13d0bc07b03fc0d10a2b3c4c4fa70448ecf19339733b337b3780bc07b07ac0d1e510a2f92b307c07b03dc1ce4c77a7bb519e0b6b9493c8ac8ad7143758a3b3272c4ccf1),
(376,0x80bc20330112c444b1112c4ecf14f45b740e34448428acf130b28ecc9cb13b3272c62ccce80fc0f0de42f308b303f3792721370bc03bc0a9b203f03b57543a1380bcc25f59a325b51392f60bd0bc0b907dc27f9a333c4ecf12b3c68c9cd9fd4acc1f40f40ef06b948c296e8bedf333c4ecf1b8480ce84f42e81f40f706b640ec96ecc7fb2caf2010bc4acf1bae5770bc07d03f03bc1ad96dd0a3e38cc9fecb83c292e9b10bc6ebae1265b80bc07d03f03bc1ae5be9239fecb5f703f13a07d03e03d03b03ac0bca2f0c83c2a1ed0e1754d112c444b1112c444b1bae41cc1ad9fed56fa48e7844b063573977a52e1282f903e03dc1ce5de948ba7f74b897d656d17e1034c2c448ad09cb128ed9326033011210bc4ecf1333c6ebae)
]
set_option maxRecDepth 4096 in
set_option maxHeartbeats 3000000 in
private theorem cert_ok_44_0 : (runCert 44 44 24 22 12 false noStub 200 ⟨0, 0, certBlks_44_0⟩ 0x80000000017 0x7ffffffffa0).isSome = true := rfl

private def certBlks_44_1 : List (Nat × Nat) := [
(600,0xeb06b948c8074b04732736f8360d1fd0fe4ae09f07d46e02e40f3057b7d0d8b80cc0794fdc7f42ec1f00f707f3a320bb07c03e03dc1be13dcd4761e5cd4dcbe42d81f01ec0f40f303724362c9d12dcc3b51aebaebae8b34742bc1fb03cc27f112c91c68f21bc4b64b32bc2b903ac1232010f0b8076c18d56dd05b77363762bc2731f41b80bc03ec0d57803e7363352720bb0b607c037c24e4c1b87f57367343392b82b727c1f90b907bc1f809c06d6afcea7e4fa724cd4e0fe48e87d46e8af308b437b2f32bc1b80bc07703ec0d9337f55381ba4722bc236c0c807e47d703201111f91bac0c801ef03201f91bac04a0787063483c7fb5514f52c61e42f32bc1f91b80bcc13dcd1dae52908c0c7c73c6e02e702f618c8073c7e42e41db03741d8e501221bc7362bc0b9039c04886f1cd8af02e40e70076c5cd8af08e87ec6f00e70444886f12d8af00e709bb6b948b1e2d1cd8bccaf08d86e00f80e7035cd46e1fd5cd9cd07e42e41ec0e707e9f93e9c908c0cd01df110a334c53d4b4761d0d46ccc908c0788dccaf09f06e82e7031f1cfc17e18e508b47362bc27c1bc0b9039c29f93e9cb926b05f8639415dcde12e9b33318bc87c893b75b8219d9eed417629dfcf),
(600,0x7343fa2731f21b40b807903ac099b6849cc2db1273037c4bcc0df1275c6e1235b707b03ac27f19e5137387c2ccd091c643723858c1b12751b32f6c47d07c82db10b6076c47d312f3c50d8b3335b8209d41db13342322461d54b96a0230307c55e071b5abf3a9f93e9c308c473441f12b31f2077c51d8c307c53d4b1c43f110fc443f1373c4e781e40f80eb05f863940d24810f106077c472b40b6c48cd2dcc2f32321f5037c50d8b3b518c1f110fc443f1333207d06c80df11cbcc8c80df14362ced46a7e4fa7043c9cc2d7110f0b5077c443c2d41df12b5076c53d4dce1f0b24733b238595f208c9c07d3132053327c2771f30b8c091281e14b32bc1f91f403ac1ae523342721f4c51d8c1cfc4c8044c2e02d80eb025ff4bd4ddd33b32f4077c473b1bae31fc1ae5be925f4450d13dcd3b3c51d13d4dccb249d07d71372433476315e0e1c4a04887f42e00f8af06eb01e227c4743732bc1bac07946ecaf07e46e81df03f3c4794af07f46ec6eb05f842e5754344f73491d131f30dc0c7cc37031f1d1c0c8073c7e46eb040c809d47e42f304344f73491dae521cfc473f1bae1e54761fd1bb1bac115f8415dd2e891cde1b3f3c6e32047427703cc094f51cc807440),
(600,0x5f6493dc73351b6639414038c60cc8f08d82f01f81f41ec0fc0fb0b93dd5e07190c8cc94dce473273345d0b5b822423010f1f51f2038c49d07d40e313341f5c4ecc9c96e08476307cc2d80e310b6038c40e314733322c9c96e084344f734710f077c443c1df12b4c6e1e31fd1fa1ba0b9c17e10b90d13dcd1c43f14f337567945bdd524fcc9cf12f3c6eb878cae46f41ec0f306fa499e51373253d474362cbcf1baebae1261211fb1bdc18d1fed56b94912e2ccfdc6f4bcc7e42f01f40fb03478b34f74f93f32f523c1ba0b9077c1310f2b4c448cfdc8f07e87e42e7010f3f3c513741cbd98e503f3c62cc8f0dec2f01f40f80eb08b423c37b0bc03e03ac15d59e5134e78ad06ec1e40eb05f863940bc87c895b820dcc1db1077076c51d872742334b730ed46908c043c42b11f40b6c443f17b52360bc07d07bc10d0d3341f4c51d8c2c873457803d1f30b807903ac08c891e2cd5e07e41f40e86f01db05781f907d23b1bc039c0bcf16378b423b1bc07bc1ed48d86f02f01f41ef03474362e2d15e0fe49cc1e40e80e701f22487f527707d0b607c07603dc08cd2dcc19fcded10e82d8fe8fdcdef01213f737b1bc076037c21c81f4fdc7e46f01d80df01d8e867b4),
(600,0x336465cdbd07e93e47e42f42d80fc0eb0a3e6c9d82db1439604384180df1172195e071cd075038c4dcc1d711cd075c41d7149ac126b0275160cc8f05ec0fc0f80eb07f797d65349ac19d53cc9d51634557d92106c45c93dd5e07190c8cc8d537389d310b6c6e120b8446e122b8c26ec19e51334c51d8c247106c6ebaeb8498be08e87ec6f701261212f81fb1bdc1ad17634554487120b8446e122b8c1aec07c99e49442db12744b7306274c42db1b8446e122b8c26ec19e51334c51d8c247037c6e7351bd23a1fb1bac27f11b91d92dcc1e2d1acd5e06e81e40eb03341f22460b6c46d311060b6c471a1d92ee6a7e7242303f3037c444b1111c55cd9e513342465f51f54c9d07d71111c44471334240df14f52721c657b7e423010fc6ebae320c1ad9fed551be9249a10fc19e515f8249d31535476313d471b6639424230037c6eb8484be08f02f41ec0ff05f56364dbe92334250d86274076c53d55e0747453738cd01dc1db1334077c41df1077c44a07801dc0fb08335360be07703ec25f599330be07d03ec21ed3d62f173fa0be07d07c07703ec23f24f587fb54c83337b1bd0be0bc07d07b07703ec0cdd26f81844b1bae41bc24cd4d92e0de02fb065ad9fed5),
(600,0x675553ccd30fcf1334679375246152684141e41df03361d2c913f3172236c64cc5ed0e0fe4fd4dec2f82db0373c4fcf1bae39ec1bd97d4ce82fb06d5d90e05f02fb09fe699d55464ccfe42f81f706f54736b84e1ecd144141df14761c610fc55d0dd86dd28bc309e1749a1cf106c126873c4141d70164cd2e0fdc7f45ec2f81f41e707f54b21bb1b80be079c1fd4fdcfc86ec2f81df02721c73c6ec5f02f81d708fb1f214c8046473c41707f737d9468ba7b66473c41711cfc473f1bae39ec15d94dd0e02fb09fe6954ce7b06b44f345be06164cd0e0de05c82f80fb07f94f71e0ccdd46e05ec2f81dc0fb07b697d661ed2d8d2785ccd5463940fcc0df13f3274c4fcc0df13f3c62d1fd48f06e85e82f41e40ff0b8e7b08b43f93ba1bd17b0bdc174ce7b04f3679462d15d85e81e708f89bba7eabf718d156fa48cd0918512411e43a3330b807e03fc04904790e8ccc2e01f80ff093223c43a17a07e03f037c04904790e81f80ff039ec0e7b039ec22cd3dd2e08f00ff06554dbe923345f8246163ca0c88f1fd4ccc5ec2e01f80ff08e1cc8f10e90d8ccc6ec2e01f80ff09bd691c98e50274c5ed22d09d07f45ec5e82f40ff016e7b48b41fd17a0bd07903fc05432),
(600,0x1053f423a1f9c074f26fa4911e511e2771780b607c03dc12d06d0c112c444b11e527717807c03dc12d0c1c44b13341f219eda3ed1e5950dd4916033080cc04471275c53dcd334077c51d8c2473f31b2037c44471112c5ccc9f0fccdec2f01f40f80eb04497352751bd1f91b80bc07d03ec13dc77b25781b807d07c07703e03dc09d12dcc346373334172c4dcccd3149a0b6077c078b46b35781fd1bc1b8037c067355784743f93f523617207cc177343f56333fa3f41720bc03dc20d584b63f367467253533917207dc1eda3ed950fcc9d05cb1112105c5ed22d14d51d0fcc9f05ec5c80eb0461cd4d49f09dc5e01f01e709394b41b43143752453731b4c44182d81df11cfcc5c81d713f3075c41df19726b327c27717b07c07703dc094761cfcf1373c6e33a0bc07d07cc1ae135370bc07d07cc13ce7f119396f850d2741f218c161d92ee6a7e709d01df149a106037c067b45788b417817c172075c059337b27340750377f54361fdc1f9336b33f71fd03717b07dc01dc9d31274c6e4b823b1fdc1be9273633a67717803ac0c1e3ecdd457366766772771bb075037c07c86262e998346b63f7075037a3297343a23cc1cfa91b4373c4fcc1d71373c4fcf1b926b0),
(600,0xeb07b4aba1ba602d81d80eb14f537b5d5ddb9b6867070809c2027068e075c044b1593c1cd41f41ec0f80f3073507d07b03e03cc22cd4d41f41ec0f80f305135f648d3f68b427617a0bd07b03cc0dd494362d9dcce82f42ec1f01d80f703722744b7322d1fd46e86e45e82f41d81d40df057867b8e2d1cd4fcc6e86e45ec5dc2f41d40df04329fc446161ccfd82e00ddcd56dc7d42f707b44350375b71f517b17a0bdc1cd56dc9d89d05ec2f42e308b47351ba1b917b0bd0b8037c062f32454351730377f57357345b40bdc13f57e5f111c44445cf1162d1cd47e47d46e86e42f41e709fc190c8cd913b37367355b72f31f90bc07d07503ec0cc93dcd5781e89c1c28f9babf3a9f9c80cc20330111c49d714f734cd01df14763091cfcc6c80df1275077037c49d40df1baeb8e7b0675557d9246e4764b7309c8783327c3f337b23c0bc07d03e037c07dd36f850d18dcccd05cb180cc04471baeb8e7b0634557d92453dcd334077c51d8c1cfcc0df139e3732360bc03ec2eb8e7b039ec1ad21ee2f1755139ec11cdae134b731be0d1f2184482db11053f3037c467f2a3203d3752361b807703ec25f4d7b68fb6543f3274172c444841713f3172c6eb8e7b0634546320),
(600,0x558d544c495ccd0ccfd06ec5ef06fa497e103f3c443ed312b706fa4843ed390b705f8427f19e5110fc54f13f57e5fa87112c4fcf18b45b347227a1bd07bc129fc5f7679447cd0d8b1873f13f3c62d05f05ec5e02ec1ec0f70ba2d05f02ec1ef0939635522d09f05f02ec0f705736b84d9e515f840b97227c27717b1780bb07c03dc0bcd1d874b41b430dd491473c1d711cf075c56dc6f46ec5ec6f01df08735b71bd1bb079077c044b1baeb9ccc6ec5ef05b25544e2d10cc6f46ec5ef04908746b35b73f33f217bc113751495781bb0757b27345b41bcc13f5f1c67f343a33a0753393380bb0b6037c0c8b46b33f233917b2731f507bc22d1acc5ec9cc7d46f01ec0df0436196f0b8b41fd0796334353f40bc03d03cc2ae86e980b62f50b8c5cd50e0fccfe87e45ec1f00f303f3076c473f14383391bc17b1780bbc0c7b44f817b07cc11dd0d96f0b7f91d8e863f31b4173c50e09152d8ded780bc202f080cc043f1baebae11e07d03ec22e24e54490351d8c4f52c715bd9bd19c93e46f06e01d80df0190cc1dccdb12fc5a2d09f00f9bd13e46d01e40f3049a1b407903cc02db1bae6f64371fd1bbc27f19e5140cd062f31cdd454ba25fc87ed8c90d42f00f40f00),
(600,0xcd0d8b1a5cc9f05f05cc2ec1f81e40f701b46b8323e57d535774ba6cdd4916027080bc2033010fc4cd31476313d4dccb247111273c4bcf1275c6e1235b74741bd07bc27f19e513732c9111c4bd4ddd31c73f11cfc473f17351bd4370bc07d03ec0e42dc27f19e514f7357e091cbd903f31b807603ac5b80bc01dc1db14761c9d12dcc1a02f080cc0cd31334c5cd50dcdd85f02f01ec0fb0334c45f02ec1f01ec0fb073417c0bb03ec17d95d1293963550c40d10fc4dcd7dccd914f52c7077c47d719721b81780bb07c07b03dc2eb82f02ec1f01ec0fb09396f850d4f51cc2cfccbcc2db144448bcf1111c6e7354b31fb1bd07bc27f17dd14f52e0ccde8bcc6f46e02f00fb05f64f73473374a0330077c6eb95e02ec1f00fb09396356f850d33a17c0bb07c03dc1ff5ae0ddd3322d10ccfd07e46f46ec5f01df0337495e10dd0d47e46ec5f01df04b29fc3364472f6406077076c45f0fd85e02ec1f41f00f703f61780bb07d07c07603dc25c99c8fd82ec1f01dc1d80f701c6324cd9c93d10e8fd8fd0be01f40df0498d56dd9c8fd8fccfc86f05dc2d81f7045cd51e00dd9c8fd8ddc7e41ef09778b45b47e3ed91cf173c473f168fc044b1baeb849444c6ec5ef06f7),
(600,0x5f744e2ce78747039e1d1c0e7844b03f3c4e7b039ec15cd3494d1139e114c13d60e91dd738b3f4276c444b13f3c44471574497dd13f42f4c53d8e2e1e981873c1db139e10e3b32760bd076c0e5f8404481db1a324b803c6773f62760bd0b8c044b18b43f627617a0bd07b03cc2e1e411707b03cc1ed948b41bd0bd07b03cc17d58d9383848b1276773b31ba1b90bdc22e97e0bd9018e8fb4796473f139e1cfc0e7873f03205333f41fdc1ed65cd0e4fd07f46ef0b8e7b06b351ed65cd3c90e46ef07fd4d2c91421e985844b11e53f61fd1bb1bac22e908fb4796444b13f3c6e320114c1ad14111c55cd3499e517f94385c61cec6ebae39ec0c7f06b57b9594499e5110e3b3c503201ce1b90bd079c18d9ff53bae8748b41b917b0bdc18d934849c4884446e86e42f7067945fe60e90e17195e0e2f31e03301e52f417807b03d03cc2eb8e7b06355111dfb5032dc11c8e39e11310ec1ae1340794fd85e01ec0f40f308fb479647945e85e01ec0f40f304774388bc5cb038c62d0ce89f05ec5e02ec0f70b87945ec2ec0f707fd6b84d5e0e5f840bcd1d874b41b4304386d05cf110e173c443b1b96d94e06ec6e81e709bc41bd94e06e86e42f41e70a3e39ff472f4c47),
(600,0xdf1bae320c0c830320c1ed5a87c598d1fed548cd873b43735f7454112c444b18331bd0bc07e07b03e03cc0e7844f039ec20ccde86f42f00fb087c595c926f850e34e7844c42f06b84b730bd00df1573373457d47d534362c6373038037c4cd0bcc7d713f3c58dc1f8be0bd41ec0f80f3047334fccbcb14b730bcc0e00df14f51c62e02f080cc24cd4e00f8be07e42d80f00e304f52c71284b81fd1770bd1bac04a05e8ddcbcc6e80fb0833a322f31f91ba03ec13dc7368c94dd4c92c8dd46e81ec0e3054448bd31111038c64cd8c94e0be07f45dc0f00e302c73786d1e41f81ec5e02ec1f00f701f5038c51d87a323752f20bb07c07703e03dc1be0d4b73067b6520301db080cc28c8fd8fc87e46ec6e85f01dc0e30a323f61f917c0bb07703d038c11d92dcc1a8c80f8fd8be07e45f02d80f00e304f51b62c78ba42033080cc073f11271ce1ba1b917a0bdc0e1e510f3f61780bb03d038c0c1c60bd03d9733f62f81f517707603cc0b0379736325b63f73f63f51fb17c07ec1b80bc20330111c444b19733f63f32f80bd03cc17dd139bda5ccfd85e05dc0f40f304b730b1a0cd2e46ea5ccfd87ec7d41f00e301e8d10ea27f737d963ed9111c44471112c4fcf1534),
(600,0xc202f080cc043c0e31038c52d11d8c4f53732c91df3707cdc043c1dc0e3110f038c4e78c3708b44b553727c2750bc0b8c04a07e46e42f308374329bd5783a7f9aba0ce8c90cc7e42f00fb040437157839eda5f51e593473f11cec55e0e7fd3774c43b15773784ba6d42472f41f5c4bd07d712f41f5c44480e313201d1038c19e516347fb55be92262ccee86f46e02f01f41ec1dc0f80f30473273350d8b80bc01dc1d80e314761c9d12dcc1a02f080cc0cd31334c4cd31b8e7b063530c80cd05f02f306b67fb544a10e05f02f01f00fb087b7f95e8c90e05f02f02ec1ec0fb04b387c59440d3b32f2c55e0e10f038c4dcd7dccd914f52c780cc043c1dc0e3110f038c4e78c370baeba2d15d94dc6f42f305525f4444a16d54dcfc87e42f3093b41ad92e46e45e82f304329bd5783a7f9a6f83473f11cec55e0e7fd3774d4077038c41dc0e317f3a3233a17c1780bb07cc2e320c25ccee4cec1f81f3059ff5ae1357838e7845043306f84f7358d54411d92dcc1c0e0bcc0df1038037c62d06f45e82f01ec0fb0038c6e8b41bd17a0bc03ec07905e82f306b57b958e8b45321bd0bc03ec1fecee1548712810b0bb07c07b03e03dc12dcc39e10bc17ed8e96f216f8340),
(600,0xc04a0488decadc0fb04f441be1de4d93357767753243a23a17d07ac0dd5955444e46d122b4442dc044b11261211b817907dc0e46d122b705324d112712143317c17907dc13d1035dd59d15e0adc6f301281211bc1b817907dc0d9bb4fa704471112c6eb907308b45f51bc17dc26f1b315b4492dc22e99556cd44f24503765dae52110c44471baeb907305b36f8517d9ae52453d10355f20110c4ad312b4c6eb8484de86f05f01f7083c7795508b37b24f937417907dc29f1ce935f6abd6b9491354ede111c444b1111c6eb844cde08f00fb0517cdce931e407a03bc1bd17d9ae5267583c77955fe118fc350e5849a113c126844f08b47f52bc1bb17d17c07a03bc22d1fd4af06ec5f45f00ef0b8e7707f55b54f817dc24eda83c5449448044c9f06ec5f707bb522d15dc6ec5f40ef08f98369bc6d37375914107074306b96fa4844b1b849d6e19dcaf08ec0ef06b96fa4a8c93dcaf09ec6ec0ec0eb05b473a4e2e904796444b1111c61d22d08e85f41e80ec0eb04f2c47846f45f41eb05336b96fa49683c55fe19e514396044b1473c6eb907301281e1c22d17d95e05f7071fe185b283c55eed4b95cd4c9ce936b96fa499e514385cdd493333b5287c862f420580b),
(600,0xe05f4dec2f41f81f00ff083a5cdd31374c4dd31bae41cc17cd9d1ae134048cde8dd01f00fc0fb06757793556f6460ecc7b95aeb91e08f05e42ec1f81f41f00fc0fb08fc364f4c439604431110c6eb8e7b031fc079047f06f48fc61ee564d139e110c18e501df1bc1b907e039c26eeafdc8724b83771b907e03f039c11d65f5923c57623a07e07d03f039c16d66f67f9a779557d8d337494dce49a113079039c08d71235c48d71b906f041cc22d18d09f06f05f708f96e4f585106f05356394107044c0e706f683b5956b84d9e513106f041bc106f041bc106f041cc077cce85f40ff09bca3e6d54d140c41cc1073041cc1073041cc0c7f08b4773c27ee9f5d7f57365b717dc2afdc55345083b322d15dd6e13e45f02ec0ff06dee567f297323a1bb1b917807e03fc26f5abaebae41cc077c9ec8f00ff09bca3e6d55b46b84e2e90311e59b93d90e58537384402df1110c44a077c9ec2f41e70b8c7f031fc1ad56679444a077d0d09ec2f704724d073573427b3b5079c23e26eeafdc8b47b47723b823c0bd079c2af56e5eb93d90e583ae41c079c16cd8e504f23b75156fa337491cc2dc0df14385cdd492b4c4ad312b4c61d22d05f14c88e85f41eb031f11407a03e),
(600,0x491333287d02db14f75781cd537384482db1110235c444b1bae87323c23b1fc1fa0bbc1ff5ae136fa494d4c49a1d0c0cd99e511d7e18e50110038c4ccf1333c6eb906f041cc1bda0ed6557e1041c1d1c10cdbe926366b84d9e51333c51d95e07314dce49a1d0c126844f0baeb8e77039dc1bd9683c55ae1ce93454d5041c1d0c1ae5be923044b1112c6eba4cd3dc9ec8f02ef073a4dae5be928ba53540c479644471112c55de2d08e85f42ec1e80ef08b423b17d0bbc22d12c88ec5f42ef04deddae5be927f8679464f4c439604471112c51cf1ba1ccaec9f08ec5f42ec0f7052e57353273a4dae5be92679462f0c4385c44318b47f55b823c0bd07903f03ac2eb926b039dc04895dcee45f70a3e6e1cd6d55d85f41fb09bd69673a4d9e5141c110c16d5ae5be9242e4f6439611cf14385e0f15333537387c8a375248d71235c48d71235c526844c0e70b8e7844f06f85106f05b453563941ae0c5f367577955344d110c44471112c6eb8e7b0675779556cdbe144f2458e505f634cdd241cc1073041cc1073041cc1073039ec19d5de554d140d31ecd5dc5f41f53e45f00ff0a3e6d9dc8f08e86ec1f80fc0fb0b9ec88e86ec5e41f81f40ff0353e0c9bd69fd53cd0),
(600,0x69bd14e02ec9ec2f42e02d41e40ff08f9a3e4ba6d8d9ff5357838bcc73752603302b4c48d71872a3233623517907d07a03ec0d30e46d122b4442dc0e46d122b4722dc044b112612111133617907dc1112712111017c17907dc14d5034c235c44a1fd4ce4adc5e41f70366ed3e9c6b9484431110c44471110c54d50356ecc57c804431110c4ad312b4c6eb84a0484adc5f01f709fa83c7795507b57b44f91790bb07dc10d29f1ce936b949134c53b791cc8d48db15ca1f40b6c47d02db11f40b6c47d31bae1287f54b61fa17cc16cd07bb2a8c9fd50ccdecde08ec1f40ef0344a07792e10cc8ec8d87ef02bc811e55d92e50cc8ec7ec0fb05f48fa2b9698430a3ca7d379751bae87437a37823b07dc17d9de4d83c6b97bb290d51d8c554484482db11120b6c4c8074309731fc17c0bb07cc14d51d8c391b4492d1c8b705b48ba65ed07f10e0af07e85f02db0a7c53b7a5cd6e13e0af08e87e85f00ef03384b969073a29ff4ddd31c4482db1a327363782b823617907d07703e03dc04471111c68c92ccae05e41f41f01e80fb083b93d30a4b30b6c53dc758cdc1dc0ef17a3f0d439604408cc0e3180cc0ad312b4c444311e123c07e03f039c19d60f1de555b55f66b9),
(600,0xdc641ae4a6fa4844b1112c444b1ba8c93e53cc9ec2ec0f40ef07fd6b873a4e2f12dcc2864385c77ed390b701dfb4e42dc04a0780ae06f02e40ef01dfb4e42dc04a0484ae06f02e40ef01281e12b80b903bc1cdd683c550286610c184301e02b81bc0b903bc1ed56e0af0ae06f02e70b89f06f06ef01e127c1bbc1cdd683c547807409f06f306b949eed440a1aebaebae8b427c1bc1bbc07854cc9f309387375a0f157bb5102864bca29f5d320113c0c8044f0320113c2e1281e1c04a078701281e1c07956d53e3093b6985a0f15320113c1eed440a19dd13e00ed6e13db09fba7d75acd6dd5e10d5cd8ae86f05f7072eb8784af06f45f706b973a28653243249ff53baebaeba2cd5dd1d85f705548f973a4ca195dd0d46ed3e51d85f709bc406f1bd15d13e51d85f45f00ef07aebaeb847c6f06ec5f70abc7bb526f106382864fd7e5ed2e9b111c44471473c6eb907301281e1c22d17d95e05f7071fe185b283c55eed4b95cd4c9ff5ce936b96fa48a190e1733667944ecc2d82d713b30b6c4ecf1bae41cc078c7e80ff07b983b5945f8412dcc1e01111b917d0b803fc0cd99e51184a0780ad49ec2e01e40ef01b573a2a2c93e0edced49ec2e02d41e40ff03389bd),
(600,0x4367f56730bb07a03d03bc0ed4a30427157b4362c69777c448ccf11122b3c444b11e327607b03f03c03bc0e8383322dae4a1120b5076c4cdc66fa484484271112c444b1baeba5ce0cd4d81f81ec0fc0f3077a518d9ae13392dcc2c44842713b528643a891e591120b5177c44484271baebae12453607e07b03f03cc1de946366b84e0e8e2c42713b5292dc64733b4272037c518bc310e17baebaea323382ba27b1fa17c0bb03d03bc1340c2aebaebae41bc04a14d8ce49ec5f308ba656c9563551ae1340cbae12811327b1fa1bb17cc1342ebae1271fa1bb17cc04a078701281e1c15dd4e309bc6e4eda1275751bb17cc22e995956355101281131fa4f933827b03dc1332ebae12833827b1fa17c03dc13416ecc57c82ebaeb84a07e85f00f7012812117cc04a13d85f3093d619d169fa83c55ae1340c53b7aebaeba5cd5e07e85f3083c564e58d5eed45b740c4fa70a1aebaebaeb9dd5fd4adc7e86ec5f3083c558d6af1eed440c2864fd7c4480df1112037c444b1bae1e51fa03dc0e7701281e1c1ede4f586745a0f157fd73a4d07044b05b36357bb50cb848d0d4af09f07f07eb05b37bb52e1e31fa1bdc07847f06f706745a0f15320112c16cdeed47fd73a4cc),
(600,0x7e03f03cc14d18d8e45fed56b84cc4362e1d14ce2d05f45f0af305778b417d1780bb03dc22d05f45f05e02ec0f708748b417d17c1780bbc18d5440c7f45b817c1787f52bc2b827cc1fbaebaeb84a07745f00f707f37b517d03dc1bd969fa83c55ae13450314edea327346b203d7362bc2b71bc03bc13e9cbaebae320113c1fed577a7bb51ce9344cc90d8b3b528641c1d0c1070743041c1d0c1070447041c110c14cd05b538b290707402d708348b42761bc1bd0ba07b03cc044b1b8c801ec0f3077a7bb507886f45f41ec0f3053273a4d13b5290d8b18444bdb1111076c62d1fd45f4edc9d86ec0ff0112c5ed22d09d85f41ec0ff0534450d8b5b59bd3862b968448ccc9cb1111333272c62d15e11c8ce8ccc5f42ec2e41ec0f7080cc1070743041c111c16d50cce83c6b92a8ca0c9cd8ce8ccc5e02e80f702b27fb5bc2e15511b731be922b3c44271baeba0d0ce82e81f80fc0f40f306b84d0325ccaf0acc9d82f41f80fc0f00ef028e2c2d41db10b5076c41db1baeb9073053627b03fc26f28f9b5545b44048cce82e81f80fc0f304362d8d8ea324f927b0bb07603d03bc0ed5ce8a6b84cc18acc1ef10b5c6ebaeb8478ce49ec1fb0abc516d18d9ae1340ea32),
(600,0x4e2cc6f46f05e42f01f40f304f73476b9491111c444b1b849848446044f073a4c4a12d06f00f304f26b94911e8c8dd4de02f01dc0f80f30363c87ee5ce2d02e41f41e80f3095de9eed40b6c4794be42d80f40f00ef06b873a4cdc92dcc11110ac44471bae8331fb1bc17d0bc03c03bc19e1ae52453dcd10ac51d92dcc1d5f2011110ac6ebaeba0ce8c86f01f40f306f877a7bb51ae5263844d10ac52dcc4fd1d5edf11210ac41dc0df1112c6e1e52f907b03d03cc1ae1ce938bc4b7320ce8c8dd82f01f41ec0f80f303326f84f735de9eed41d1dd74362ced4a1a03302f4c4bd312f4c4bd318b457833a17c0ba03d03cc106c44f012233a17d07e03f03cc14d1163639fed56b84d030bbaebaebae320113c1fed577a5134502e2c89f05f40f0af09d82f41fb0395de2d09f05f4acc5e02ec0f702f230acf1baebaeb84885f42f41f80f3083c7fb558d9345038cc8b53b78acf12f4c4cc8b4fa70a49a113c126844f049a113c126844f049ac106f041bc107301df33a17d03fc26f28f9b5546b84e2d1fd53c85f42f40ff06f67b983b59140e30cd49db160bd312f4c4bd318b403f33a2f90ba03d03cc2e41bc079448306f66345381bcc1b93d616c9de9412233a17d),
(600,0x3cc1de9eed440b83c73a28ee156b847631ff4ddd31e0330110038c6ebaebae1dfb4e42dc0e7b06b487b7365d9d5de555b36f85124503b3c55e0e4f7341dc0e314764b73072f4077037c41dc0df1077037c44471111c6e8b47361bd0bc03ec048ed312b7087c5926756f84f7347bae320113c1ae136756f8347d92dcc517dd1111c444b1bae49ac22d12dc0fc0fb06f48fc620cc2f01f80fc0fb07b987c593499d54d17dd13442cbd314b7307e0e038037c4de54e9d7fb550d8b2b4c4ad312b4c4ad31bae31f114c18d506756f8779347950e93e45e40f705b25f36b84d5511302db10b6c42db10b6c6e8731fa1bb17d17cc17cd112757517c07c03dc1ae11d8c5b25547fd4d00b6c50d13dcd1cad310b6077c4757c80ad310b6077c4753b7aebaebae1287361bb17907d07cc18d5be1eed49fc456dd034c1f40b6c474fa707d311f4c47d31bae7f31fa1bc17d17cc107308b45f51bc17dc26f1b315b4492dc22e995e4ce1cc7e85f706f47357f86101e4ccdecde07d06f05f42f01f7036eb84a04846f01f706f87793475f26334335a0f157bb511112432077c536b9337481df1077c62cd2d01f46f45f41e80f30bae1e21bd17d03cc07886f45f40f306f461573a),
(600,0x111108c47cf1baebae833a321bc07d03cc1be1de9eed45f66b9498e11349c884fd1d5edf4362cad02db12b40b6c4ad02db12b4c6eb844d3e49f09ec7e86ef073a4d8d57e10b90d1be13dcd1ee49a113c18d57e103751f6679460f157bb50910a0b6c49c90d8b2334b730ed4a1a02f080cc202b011010ac444042b1110c6ebae391b448adc0e46dc1ede4f584d6d525f7450ccc7b52b41770bc07e07d03cc0cc9de4d83c7fb55cfce1122f42b2c444842b12b4c68c90e85f01ec1e80f40f30372322ca8c90d4be0ac85f01ec0f304f2497dd12b4c52cd1d0ccdcfce41de9eed4a8bd0bd85e314b968b287d02d80e311f40b6038c47d02d80e311f40b6c44a0784dd92d0be02d80ef0bae41bc19d57dd1344a0ce8ce4be05f01f304763078d2d87e85f02db083c3747bb2a5cd0e47e85f05dc2f00ef07353356101e33782f80b603bc17c98cd0ce1f160b6c50d8ae5a7fb5442b143347457839de9448b110038c44400e31111038c44400e31320310c2e4b347457839de9eed440b73a28ccf12b3c4acf19732f92f82b31fc07c03d03c03bc122dce8a112c444b1112c6e33a1fc1fa17c03dc0ce87f05f00f706738bc5cce87f05f01f00f7067487c5921e511207c03d),
(600,0xc18d0de1b554448112432077c53112106c444b1112c449c4850cc8ec1f704f4639408b90d08c93dc7344a07850ccae09d46c81eb0679444448db1111c49d714f7348c874385dbe896b94844041b1110c44431111c6eb84a077d0cc8ec0fb06fa499e514f45f86394092041b14344f71cd57c8044041b12752b4c441b14344f71cd53b781dc8cb1077232c41df1077c6eb87847f06f701e21bdc07886f701e21bdc1dd59621f161261bd03cc18d23e65edb5f373a4c78b33791bd1bc0bc07703cc19d57d8d5481e22f71f31bd07a03cc08c99e5be896b94911e40bc0790b907a03cc04471112c47891d01e80f301281e11d1c1ae52679449a323762750bc07d03e03cc13dcd1c1df1baeb8790dec2f00fb012812211403ec21f1667554d1c79074c8e81dc0f3073a4d1111c444b1b84a078701281e1c04a078701281e1c22d15e11e709fc7196171281221141bcc21f16553c911c49c8ec2f01f41dc0f305f635ae52272204444231112106c4447193357353823a07a03cc24cd4e12d06f00f304f26b948810693353847407a03cc19e52e8997b4473786dde9eed4111108c44471111c6eba0cc7f07ec6f02f00f00ef06785f66b94914f7348111c4dcc8c891d5f20),
(600,0x5f66fa491d0e349204181dc0e311c44441b1275077c444841b1111275c6eba2d08ec6f42f00f80f30675557d922724f71d121be0d112c41df15781d1d08dce77a50bd310b7c6ebaeb926b08b42f923c1bcc14dd3e0be48f06f306a4f585f35544d9e5187323c0bd07e07c07903f03dc14dce248275c49d71275c44809d4ce48f01f40fb047333923c07d03ec21ee2f1727553523c07d07c03ec23f24f586f851320ec8d4f22f2c53cb14f2c53cb1bae123b4c52dc07940f706b48bc5d44dbd95d59e513499730790bd07e07c03f03dc1ee54dce220ee1f1610bc442f1234c49d713b2349214e9d106077038c51d874b73044442f111110bc42dc0df1111c6ebae31ec1fcd4d48f00fb093d608f06f00f706b487b8bc5c8f01f00f80f70a3a83b87c5aaf1be1de944d9e514b73042f147453738d2482f41b2077037c4757b7d0d8b2b4c4ad31b926844c1e705f863940ad09d713492041b1106c441b1baeb879444c7e86ef05f3554639204a044c9ec7ec6ec0e705f867925ff53450106c50d13dcd1c9d711f41b2c474fa707d311f4c47d311f4c50704500e7041c114039c1073041cc18cd65f64343478b36775324791bc039c1dd4dd599335f55384754331fb1bc),
(600,0x1d0c19e515f840dccb2b226ebaebaeb92dcde0af08ec7f01f40f30517d9ae527f8463f0d2ca1071f3c49439608110107c444441f1112107c441f1bae49a113c17e19e4963920c80c4041f073a7bb29de944b24502dff4ddd31121c7c44484271107c441f1107c64c8be4be0bd88f07f01f01e80f30b9073087333b23c23b1fc1fac166b654ac97e1be897fd4d22d4d58e482351f3c4ad13dcd411d8c3b30b6c4ecc2db13b30b6c444713b3c44431534679457e103322ca244431110c4ccf14742c9110c4ccc9c8a537207d07cc2dc2db14f7355e0e1df3707cdc04402df12750b7c444b1baeb9073083357523c03f03ec1fde5f59556d136fa494dce1100b7c55d59e515f863940d248110106038c44180e31106038c40e31baeb90730675556cdbe145f648ecf1578398e483b3c55d48c97e19e494504f734780cc20330275235c49d71275c4e741e70b8e77012027b23c07ec1fde5f5954e77057567944d391b448adc0dd1ee60ed67347363b827b23c0bb07e079c2afdc43623c0bb07e07903f03ec21e24ee6f5a4d7e18e50537389204181dc0e314761d2dcc275c48d31234c49d71baeb9073083357523c03f03ec25f598345b807d03f03ec1ee61f16558d93),
(122,0x908c07d311f3c47d31baeb907074306b96fa499e515f840dccb2891f4c47d311f4c47d31a322f823b23a2361fb07b03c03bc1ed28c88ec8e88d87ec7e81ef0b849c8ec7ec7eb083c7fb54dd1ae5eeca5b341de944912c9d71bae49a)
]
set_option maxRecDepth 4096 in
set_option maxHeartbeats 3000000 in
private theorem cert_ok_44_1 : (runCert 44 44 24 22 12 false noStub 200 ⟨0, 0, certBlks_44_1⟩ 0x80000000007 0x7ffffffffe0).isSome = true := rfl

private def certBlks_44_2 : List (Nat × Nat) := [
(600,0x7b03e03d03cc0eca5f4d323ed2e192c43c0e31baea327f517c13c13907c03dc16d9ef99e514043b1578392d0c2f337525ed0de28c88ec1ec5ec4f3049ac126b049ac126b049ac0c8306f657753813dc26f1b6b67fb55448d2e1d10d8fd85f04f44e01f708fb650236c48db1236c48db132023613dc15dd4e10e08d84f709bc6ded05f04f41f708ba8fb4b865ad955102dfe5710fc443f110fc44a04808ec7ec7e40fb049ac04885f04f40fb087b7f95d2c9067555434c8046443c1ef03735f72def912f33f4c50e5810ec6ebae8337f507e07d03fc25cd1e01f80ff04b847947807e03fc198bb61add45f649ef9143234bd15e0e10f038c443f1bae39ec0c8307b87f95d2e07e44f44f307b68ba8fb65240c8043c7e44f307be67946e4b4439615b878c5e84ec0ff07be67946e4b347263941add5e0e10ec55dd2e9b50bccdd495b83352073c0d711cfc444b18334b223c17b13d13cc2eb8c8304b813d13cc22ea3ed9512320112c19cd57b85d8e5032047347213c039c1ef99e5149a079039c17d55dd2e9b5b820fcf1bae12811333a17c17b07cc15635739507944e41f00f705735b67be6794504b46b82353091ce035c49d95e0e7fd2f53774c6c840f31cad85),
(600,0x37317b17a13c07e03fc1ef918bb38fd04db13f4c51e05e84f01f80ff012617a13c03fc15d1be928bb3844715733b64def99e51375261e90e58833a322f91bc1ba13c13807bc20ce8c8be46f06e84f01ef032007bc0c801ef031fc0c7f031fc18d49f309bb725f1a87a615c944e0ce8c91c86f06e84f01ef045be92baeba0ce8c86e84f306f77fb5544e3ed2e11e592444b1bae9337332f91ba13c07bc19d94a7c4decc8f08ec6e84f01ef0abd6786fa48947e7aebaeb8c830320c1cd46f708769bb725f1a6347fb5546786fa4894f54775e0d22d06f46e86e01ec0fb08b423b2f923c1ba07b03ec2e39ec0e7b08b46b623b1bdc27f9a87a6128b457823c1ba03ec12c9fed56f851373523c1ba1b807b03ec23ed2e25f59b93d52d9747327534ed10d8b0f218cd445b822717080cc0cd0bcf13342f3c4cd3112812237b17c13903ec04a0488dec5f04e40fb07b397337b17c13dc0cd1ad95484a04884505f04e40fb04b387c58d32010f13903cc0dcd7ddef913f42f3c4cd585103b32f3c4cccbd31372315e0e3b32f3c443f1baeb8e7b0635739512411cd6e8d3332f4c4dc8e317e55edf2f3038c68c85f04f84f04e41f01ec0f40f3010ec55e0ea3217c13e13907c),
(600,0x7fb2dbdc3dd50f7c43df10f7c478c5e84ec3dc0ff06b751be927be67944438ecc3df140bd13d8e3752473f11e11ce17a07e03fc0e31f3733722361b8c0d7f2a323f523b23a2371bb03ec25f1a1cfc447cfcc8dc1f80ff011f1ce1bb07e03fc10384a047c8ecdccdc86e00fb0368c97d91d10e8fe4fd48d85eb05c73f11241ce17a07e03fc0e7f76bc37d963ed91e03f91b813d23c1bdc0784ecc8f05e81f80ff01e123c17a07e03fc0e6c44b05f6abd490c8d39cd8fe41f90e88f06f41f705368fb64fddad5acc8f08dc6f46ec5ec0fb097c691f9e3b3c477ed504b7012812123b3f927817a13cc171283f923b43a3f613cc04990e8fd85e84f00ff0b84984784f00ff012613c03fc1ee20e978ba404999dc5e80ff07b64336b75123a3ed954c7c43f031fc0c7f031fc17d14490c8e12811f2371bc1bbc23ea5f1a7be6794444b139e112c0c7c44b01201123f913dc24ee5f1a7b85d2e09f13cc8f04f44f308ba8fb650111c6e31fc0c7f06b45d44b2415cdef99e513b64eeb84809f0fd44f44f307be679466f106f45384f917c17a13c07903fc28f8e5774ba6cdd493733f4c444b1bae7f523c17a07d03fc1addbe144e0d12c92dc1f81f40fc0fb05f648d4783f4),
(600,0x93c64484fe48f04f00ff067383a5d3472422d1fd45e84f83f00ff04f24336b7512c85f05e84f84f03f00ff08779fda3e6d8d1538dd920c3db10f6c43db132023617c13dc106c3db0b8c83012043813dc26f27f5b4a0cd0e04f43f7087b4b63570dad9fed551049a112c0e7844b01e013d23c07b03ec12d8d6f90d7d53a327360fd43a3f62f507d07bc23ed2e19112c444b1ba2cd4d4fe88f01f41ec0fb05f56f94d2d8d0d0e581cfc4fccfcb13f3c4c804641ef031fc20cdfd51e44f44f30655cdbe53639404a04808ec4f03f41ef04f24326784940cdcd7ddef913b42ce7b039ec0e7b039ec0e7b039ec0e7b012153727c23c13dc25f1a5134902c312812023b3f92f527813cc17a327363f943a3f613c138c23ed90f9c52e9b8334f927c13d17713cc04809f04f45dc4f03f7031f17713cc0c7c5dc4f44f3031fc0c7f012197353727c13dc1a2cc7f06b42f75d4404a04813d45f04f309fd2f96d30cc7c4445dc4f304326fa49ef99e51111c444718b37f553523c3fa13c03ac2eb8c7f012711f23bc23ea5f1a4d212612153547227c13cc14b93e52e9b7be46e4b847966e4f54775cb0d0e581cfc444b13203f42f513cc1ef99e5132011227813d079c1ad98e50),
(600,0x4b94794b83f423b0f9037c127b68fb644471111c6eb8e7b07f43fa23c1bc17bc24f586b86f94d14b730657b7c0df14f54775d48b473623c03d07b03ec20d0ce62d06e81ec0fb039ec0e7b06b8322d14d4fe88f01ec0f80f70613184a1cd80f4fd81ec0fb08fb97d66ebaeb84a01f40f80f707ba7fb5548bc3064f587b5c6e314f96d1cd2d8d2350f6c444b1bae83357823c07d03ec1fed5512d8d3200f607bc14d5ae0c5f56f94c43cfcc8d713735f7446d98e503b42c8d45d31235174c443b1235c6e41bc17d1443263639ae0c39e178039c17dced1be4b4d9e511cec44471bae39ec04893e12e09f08f08ef06545f54d1c98e503b42ccd1be925773751b42437cdc0fccdcb13f3c4dcf1373c60cdfd4dcc1f81f40ff0b8c7f012357703fc28f9b7f507e03fc24f25f594e5cd1e01f80ff06754f3462ed83f93ba37313b07e07d03fc21ed754e3473f18b47f53f317a0fc03fc0e8337f537313d0fb07dc0ec8d6f63f73f537817b07ec26f27f5b63942ebaeb848c4784ec1f80ff01233f913b07e03fc21ed7569f1338d1de43837223c13d0fdc18e5067647e7873f1a3257653737817b13e0fb039c27f8d3b797c6941cfc473b13f3c6e39ec04984784f00ff08fb),
(600,0x332391ccb27536717080cc0fccdcb139e1cf237c0dcf1373c4e7873f0b8e7b08b45785373f923cc1a4ce7b06b44f3461ed755031e10d3730fb03fc1adce35431f10c2351780fa07cc08d717f3a323390fa07c03ec2e31fc04a048c0fb087b8bc5dee9553540d1261df2370fa07c03fc10c8dc8e39e10ec15ccdcdae1344c10e1b8c5bd8ce48e85f03e81f81f30baeb84a06ec1f308777ba5519bc40ec94e0d321c9bd93d4fcc8f06e05f05e01fb04e7f5b3f3372c4fcf1373c44a0dcc5f03ec3e80fb08ba40d4793721780fa07e07c03fc24f0e328c99d14dcfcc3ec8d43f43f307b6528c9cd8fcd0e8fd83f43f303f3235c65cc8d45e03e81f81f00ff093c38c7f737d963ed93f3c4dcf1373c62cdfd48f05e81f40ff0b8e7b0675557d13cd16b76f850e368c94d51e0cc85ec5e03f43e81f3093d321e90e581cfc473b18b47f53f32371bd17a0fcc2e39ec0e7b067383a5d353347241fccfcc8dc6f45f05e83f309fda3e6dcd08f08dc6f05e83f01fb08f89bbabf718d1538dd8cdd218fcc0df1111c444b18b41bd3f323a1bc1bac11187944805e03e80f40df0324cd4d48e80dd4e0fdf09fd4f96cfcf13f3c6e1e533803dc1be538b45374791bc0f903dc11306),
(600,0xcf153493c38c7be4b81040cfccbd00df14361835f72c9e518fb6603040f080bc202f0334c4cd3112812217c1390fb07b03ec126b039ec15d1ce4c12843817c07c07b03ec1cda1ed7484a04884505f04e40fb04b37fa87c58fd3133561440e7844b039e112c07944804e41ec0f7039e13903dc15d1240c6335374b94f807bc0ce25f27f9a112c62d0cec4e43e80f80f70310d1fea1f165f56f94d8d68c90e8fd83e41ec0f80f30a321390f907c07b03e03d03cc28c85f04e41ec0f80f40f3012613907b03d03cc17d5ae1be538ba40c8fb4b897d6440c44840f1103c440f1bae320113c1ee9fed50ce7844f07390f211be145f56b84d2dcc4361840f1103c440f149a103c20d12dc6e84ec1f80fc0fb08348b44b71ba03f03ec0e7b07f55374f84b703fc1a8bb1b211be43620ce5cc6e44e81f80ff06336b587c5944d2103c440f18348b41ba03f03ec0c8040f01231ba03f03ec0c8309735374f803fc1a1b20e2ed8116c944e0d22d12dc3c92c80fc0f80f304a2c8ee4fd06e03e40fc0fb0877a3e6dfed58333f613807e07b03f03e03cc0fd8be03c81f81ec0fc0f80f3093c0e3ee5f59103c440f1103c5ed43c81f81f40fb05b26347fb5547364a1ed3d60e97432),
(600,0x1cec443c4db1111c6e1dfb4e42dc17d535b347242e4334744f63942c43346fa495dc980cc0fcc0df1112c6e39e113c17d5ae1be534b730fcc0df15345f744e4362c4c89d060e7170136138c44d81d80df11843330f7c4cd31ba6c80fc4f03e83e40f40f30312e0b138136c55dc91040c3dc1d80df118313603707bc4ccc1ec0d3133307bc49d04d81ef1246c840e5ddf9c5c04d81db11e440bc04980f09dc4f04d80f70253cccec1f84f01d80f7027419ce4c1123b3037c4be12128c94d45e00f03f43f03df01281d31391380fd0fcc04e04db1577244a327362f513c4333350fd0fc0f7c10a325374f21ba0fd0fc076037c04c89d060e03040f01ce1b4c44987506d04d80eb0104d89d315771b40eaf0953707e03d2fb2f527c13807603cc0b7350347366724f44353f913907b03fc1c9777ded941b4c54d45e00f22d03f43f00d300e8ca0cc9dc4e40f04f04ec3cb0106d310fa034c43536793d03f22d12e52e0fd8fd04e00e80df0484d80dc1ef1a321787f23f60fd0fc07b034c28c85e1fc8fd83f43f01ef027413607bc491b21039777347c0d0bd714f31380f2c4433c5d0ea280c103c0fccbd04e01db180bc0fccbd31a3243a13c1390f907b03d03cc0438f),
(600,0x13c13907b03d03cc04a1fd45f04e40f40f305736b84cc5f72c91cf1b4c4bd864b23b241ef911202f080cc0ecf1a3233313c1390fd0fa07c03d03cc0c112c444b11cec478c7384ec0fc0f306b655038794ccc4e43e80f40f306b8317d5be533f33f22f4c68c8cd04f04e43e40f40f3012813c1390fd03d03cc0c8073f06b86f94d2c908343f333313c07e03f03d03cc14d0e317ddef911cec68c9fc8ccdfd44f84f04e43e40f7010fc4cccbd3139fd0ccdfd4cec4f84e40f706b86f94e1f16333c53d51de2f17315edf2c410ec443b12f4c443b1bae39ec18d5444e7843b0636397d5ae1340c2c4825cc9f05dc4f40f7083397327c17713dc07944e41f00f701e513907c03dc07944e41f00f708b47f533b13903dc17dd140b32e1267f333b13907c03dc0c2fc856178c6ebaeb84854dc9f04f7053727c13dc18ce1f165135f74501287f513907c03d03cc13e0c2e5f1abaebae39e13903d03cc1ae135f840c2d1f9e10ec443b12f4c6e39ec0e7b03ba3b927c13cc22f1787c598d5ce5447240c2d3d8e104383e7110e0f9c4ced3e45f04f84f04e41f81f00f70a3217c13e13c13907c03d03cc0bd31b89f04f01f00f40f30739511ca6f10a3e393e4b3049fd6c73b1),
(600,0x3f30f5c48d00e313f3c6e12023c0fc07e03fc08f01f80ff097307e03fc1ed9987a93d617d117fd5781c4944808f01ec0fc0f705f54746f91f52d36b738bcc1df1a3237333907d07c07b03ec2e7f3a3233907c03ec19d512f54f71e8c94d41f41f01ec1dc0fb087a93d61ee953b26f835480cc0fcf1bae49ac04a048c0fb07f987b8bc5d9d5ee95453dcd10e077c55e0e1d4d4bd98e501a42303f3235c6eb84a0ce4af07ec1f00fb06767bb518e114344f734bd473b31b32a4230235c6eba1cc8f08dc1f81f00fc0f707fd4d9e5110ec54d58e5038430dcc8d7134ac8bd475771b42642301cec4447110fc54d58e503b328bd475742743761b7483135316e089c5c202f080cc09d04db1274136c44db139e113c0e7845304f6398d5ce4c112c4ecccd1be925102c9136076037c44d81d80df180cc2e83407e33a07c03d03cc1ce4c7fb4362c4d81db133424e784501d80eb04f26343374955062f6274c41d80df13b3c6ebaeb84984840ff06347fb560dd45b56fa48e4362ccd09184481d84db13384e5f1a2f42743f3c4bd0fcc0df1baebae31fc0c7f06b5598d155f451be923a0ce8c8bd06f04f01ec0f00eb05f72c44715733b64ccd091873f11cfc473f1a3217c),
(600,0xed76755541cd8343f943a3f71fb1b813dc1b83447443a43613d03ec24ee5f1a0e1d20d10e8fd47f44f44f305733734d2c9ef912b31242301cfc6e8337f537b23c1b813d07dc138337f54b237b1bd13d07dc1be9253743a43627813d03ac24ee5f27f9a10fc53cd5d5ef99e5134acc41f20f424bd869333f92bc23c13c03443ac04d86d711b5c44cf1133c4e784cc3f3039e133c19cd7553107944810d89e06d44d83f3024349ad9bd84cd0e8fdcfd43f40eb0a3e6ded0ee84f00d10e8ee08ec1f81eb0abf70784ee84d81f80fc0ef01e13ba07e03f03b034c0784ee83dc1f80fc0ef01e03f923c07e03fc0acc9d061033ba1366770fc07e03fc22e9ed8ad994b36b7524230908c2ebae39ec1be5ce9348a1e12f52bc07e03fc1ad9fed58342f513c07e07b03fc22e92e24f198329732f50fc07e07b03f03bc12cdadd41083b3c53d95dc91031b62c7381d81d311ce074c4ecc1d3112512023c2371b50fc03fc2e12612013c0fc03fc0c8308334f823c03fc25f1a4b823c13c03fc22ea4f195d21251201ce23c0fc03fc1add42b4104808f08dc3f01d00ff05f59fda3e6dff5318bd433b31360f5c4ac86c895781d1c8dc8e6394261b03f33322350f5c4fcccc83d71),
(600,0xbae49ac20cc7ec4f40fb07f987b5d9d551c48cde0af04f43ec0fb06761f42a0d0de09f04f43ec1d00fb05776792547be1034f32f3352c91986c04a0780fcc7e40ec3f701cfc6eb8e7b06f85114f71c4a0488af03f43ec1e80ef01f428d8b47363f503b43623a03ec22d14dcfdc8f08e87e40fb08b42bc23a1f90fd07a03bc0dd0a1e4eda3732b6c473f1375c53dcd3f3c54d8dd0a1e2e99112c444b1a322bc23b1fa1f91bb0fd03bc2e1fa1bd1bb0fdc04947e86f46ef06f55e0f15320112c19d9eed47fd73a4ca1d1c8dd920c44b1112c47808f07e44f43f701e01121f91bd13d0fdc121c339e1b813d0f6077c0d8343f93f70773f613dc20d13ccfd84f43f43db08343f61f913d0fdc20d12c87e46f44f43f704a0d0fd84f43f43ef04b64f73470c44b1112c448d3ccfd84f43f701234f31bd13d0fdc0c8044b0b8c8306f354c8044b06f54d77b65121c37f737d962e995373f51bd43a43613d03ec14dcfd46f50e90d84f40fb053723c1fa1f913d0fdc20d12c87e87e46f44f43f704a0d06f50d87dc6e04f43ef09fe3470e4ee5f1a8748341f91b843a13d13cc0c807e50e84f708337f513d0fb07dc20cdfd44f43ec1f708337f513d0fb07dc0c7f0320c1fe61),
(600,0xd311261df0f803f03ac0c7c0eb031fc04825cd1e01f80ff0612d8d2b41d7d1add439ef84111107136c4dcd3444471111c4bd314f63843732b21f52c4d8ad83d83d71479655dc6d090e41f0908c07cf11f3c47cf1bae39ec17d8d6fa24c808d84f40eb06b67fb2d5512112c4bd4ddd32b41c4908c0ad03df1bae8332f923c13d0fb07b03ec13360ce8c83ec4f03f41ec1e80ef02ae3732b257724b49a112108c0bd43df1112c6eb84a04844f03f7083c7fb55eed44f52c4a0484420fe4af04f01e80ef06fa24a5cdd92103dc1df1112c6ebae320c0c8307b85d47fd4dbe92577243df14b64f7344112c4dd09c84d0a2f51c31380f7077c64201d300f70f60f5c43db12b4c52e0b1080f6c55dc91f4103283dc1df1112c444b1112c61d14dc7e44f40eb05772470e0d09dcdec4f43d81dc0fb03443201192f52731380f507bc0b7b62b65241f02b60f70f5c438f23f50f79733f613d138074c1af047f737d962e990f7074c44203d710f7074c441f1108c47d433200f7074c1ad9fed55042c79047cfd48e87d41eb0107c41d31107c526841f031f107c1ad1bd5750910c7c42305f56f91f52c35734c3d4fcc0ef113e783d4fccadb1279649d47d311f40f7c43dc1d31),
(600,0x3fa7f52bc13307d07a03bc0a1332f5c47880ecee8bd41f40ff003b3ba2f513b07d03fc0bd712f5c6e1e23ba07d03fc078c0ff01245363ba03fc198bb60b1e313b03fc19ccbd535542b318439fe61ed76fd6be9c4cf1133c60cdfd46e81f81f40fc0ef08337f50f807e07d03fc2e31fc19d556f82b319ef845f46b750e4f32f3452d8d111038c44440e31112c4fcf1bae12812023b1f913c0fdc04a077c8ec3f705764b947923b0fdc25f1a320c1bcdad1fe57658d155044715737fd4d27be46ebae12512023c0fc03fc1add47fd4d21261201111f913c0fc03fc1ef915384f91f913e13c0fc03fc27f68f9bbaeb88f03f01f80ff012523c0fc03fc1bd576b751ff534a0d11c87e44f03f01f80ff07be461ea2ed8578386100e31038c40e31038c6e31fc19d5531fc1add5e0e12853547807d03e038c21e98833a321bc07dc1ad0ed1fe61ed76f851ef911844b64f7343d80e310f6038c40e31038c44a0488af03ec0fb08348b40fb03f03ec15e0e6766f87bb50d8b44792bc23b23a1f90fd03bc0ed4dd92638446111038c44471bae320c1addeed4638452d4e1281232b94f30fd0f803bc20f0ee1519ff5ce8ddd313428bd471361f20f6c441c3db10f6074c43d81),
(600,0x3202f523413c13807bc0b111c60ce8c86f0bd44f04e01ef02dfd4ee8fd08d04f03f00ff08bb3a1e98112c444b1b9ed0ee88ec4f04ec1ef0abd49ed04f04ec1ec0ff07b423b13c13b07bc2af525f5a7c4ee5364b893c64e2d1f9e2b3184234133c48d04cf1234133c48e95cd4e08ec1f81ec0ef057353823b13c07e07b03bc15cd4e08ec4f84f01f81ef02b3184877634554486d4fcf1111133c44784444f04ec4cc3f00ff0a3e3848f95f52f94e7f5b833a324f91ba13c07b03bc20cc8f06e81ec8dc1f80ff083407b03b13c13b07e03fc20d01ec4f04ec1f80ff007b23c13c13b07e03fc048c1ec8f04ec0ff06b76f85132b3184384a0480460ddcad83f301281201183772b60fcc04a0ddc6e86e03f30537a321ba0fc0f907bc0b2b31847b56721ba07b67623c0fc03bc1e97d644ccbd711332f5c44ecee8bd41f81f40fc0ef08b33ba2f507d03f03bc2eb848c8f04ec0ff06735533ba13b07d07b03fc13d4b2b311be066b750e87b5e0cc8f06e80fdfd41f7083323c1ba03f7f507dc1ece6c86e80fc1f41ef01e21ba03f23c07d07bc20cc6e80fdfd48f01f708335781ba23c07dc0c830320c078c0ff087a8bb60612612003fc1eda4f25f5939fed55132c49b2),
(600,0x7bb297d5be5340ecc9cb14744f639410dcc7d4b5771b4243986c24230077038c41dc0e31038c53d4dccb247112273c49cf1273c49cf13203f623607b03f03ac18d15512112c444b1bae320c078c0ff087a8bb61fed550e7844b0678488f04ec1f41ec0ff08f9538a3e6cd5f52c9d93381dc0e31038c40e3139e1b8038c17d99e12353d4b2721c6273038c6e83323c03f1ba13807b03ec0b273136c49106077038c47184489cf1112106c47cf1b84a14dcde06e84e01ef09fe349c864f52c73b750418bd48dc8db15e5f1a038c5f370038c60ce8c86f06e86e01f40e3034718c7c9d46c80eb0679268c95d88ec6e88dc1e40fb08fa97c68418ed08db15c41b1106c441b132003ac0c800eb0833a323f71bc13cc09c87198d1fed5519e123733b42c4447d44db15733734def91908c06cc7d0a124230112234c4fcc6d71112c4fcf1b8c801ef06767bb50e7844705f573a4d2638460d22d0bd46e83f01ec0fc0ef04744b538b286112234c61ca8c8fe44e0af04f03e01e80ef0112c60d0bd44f04ec1ec0fc0ef0b8c801ec0ff06b77bb50e7844b05f573a4d22c498484444af04f00ff02f47be63844fcc4e3153693c64e284471112c449847cfcced04f03f00ff044e),
(600,0x7fb5602f080bc044b1112c6e1dfb4c4adc19e127354b213b07d03e03cc23e1fed5abf38d10bc54e52dcc1842ba700dcbd31a327f503d2f413c13807a03cc0bd00df1833a327f52b613c03c037c18e1ce8a19ef84573373457d5be5330ac602f0baebae12337813d0fb03ec20f1fed57bb519e1234428cd31320d01f0ad84f44f03f41ef04b23737be63844ecf147237233338c807284e03e01ec0ef05f53746f973a4d6dca106d901f52cacc1df110d074c44d81d312b4c6e4f72b41cec8d3040743b2373c60d09f04f01e8ec83f41f00f70baeba0d09f0ce0ae83f41f304d06382a8c87f44f04e43f41f00f702b4125ccedc7f41f81f01d00fc0f704323871f4c41d31074c6e31fc04a048c0fb087b8bc5ca83427c1fb07c03ec0ad07635739510113ccec8d309c44381dc0ef11c4f9e309c66c8cec4f04e84e44dc4d81f00f707be11bd87d96319e513b3077c443711cec4ad3110dc53d8e34a3b3077c4ad07101d11cb1074c6ebae31fc0c7f047803fc25f27f9a8bb60c8306b57fa597d141def848348b40fb07403f03e03bc16d58e0a393ccd43267944cd1be928c9c043c4244db1111109c443c427110fc4e781e40f306354b473930c7c43f06763325b773a),
(600,0x37c0657346033080cc203306372bc13a07e07d037c10d1ce8a5381844731f7363e57d5310f1b8074c4dcc1d00df1373074037c6033080cc2eb84a1bd11d87f47e84f304473784b719ce44a327f353737833607a074037c19d9eeca51031fc8ed47ec0ed3e4cc83f00ff011110c074c5fc93e46e04f84f03f01d00fc0df01847f21b913c4f93b32b30fc03fc11c8dc90a3e3a02b05383f213a7364f913c07e07403dc047b4aba1ba604381d00df14f537b5d5de19fd6cbd00df13342f4c4bd00df12f4037c4bd31a3213c1390fd07c03d03cc0ad84f01f81f00fc0f40f3013c0fc07e07c03f03cc14d18e1139ee8c8b357813c0fd0f803c03bc0ed59e0cdd283c7fb54a1841b5c46d711b5c60d22d00fcfd06e03ec0f80ef08348b403f3f41b803e03bc17ca1f16b8ad92e25f597fb5541042c0df12b2311ccd10bc442f1baebae39ec048cde86f44ec0fb087c59448e3442f14b7306120ce8c9fd46d44f0ac80f00ef02842cad84e31644a03f00f8af03e80f301280fc03e2bc0fa03cc20ce8c80f83e80f3012803e03c03bc04984280f40f00ef0320f0aa3203e2bc13b0fc0fa03cc0e1848f29738b42bc13c0fa07d03cc2512812211203e2bc13803cc18d0cd12),
(600,0x60c8306336b57fa597d1449ef914323443b13724b7315e0e038037c40e00df1038c4c810d04f03e81f30320c0c8308745363ba13cc198bc5c498cec4f03f01f307b9595e0e6357393044b13b33374944073b110ec4c8045c43b0739516d92dcc5737be45ff4ddd31cfccccb13f3c4fcf131f113c0c7c44f05f444e739304a0488430af04e83ec1e80fb0359d94872a323f93722bc2b613c07ac28c9fd4af0ad84f01f01eb01282bc13907d07c03ec2e12812307c03ec19d60f151281232bc07c03ec19d9ce54453d0d3b3316dd0a323f92bc2b613c13b13707a03dc21e91e1810d0fac51f94ede1cfc443f11281222bc13a0fb0f803ec2e1281220fb03ec18d20f154725b7419d9eed4112c51cd0d1ce9334ed4cdd21f42861043c6e01d311b8074c46e01d311b8074c68c84e50d8dd4af07ec1f00f707ba556d91401d0fcb15741b748c1b53b2332038c6033080cc17d4cc8af04f04dc3f03e00fc0ef04b52868343b33321f913e13c13b0fc03fc0ad15e07128f8e1bb5b63f63f41fd07e07ac07381d316355384341bd1fd13c07ec044b112813c13b1370fc03bc0e73a1f4286110e8cec4f07f43e81f81e80f40df0301d11c8ecb15384781bb4761fb13e07e07a),
(600,0xd0fc8bcf1076334c4c8045043c4e41ef010fc60ce8c8fd07e46f04f00f304362ccd066f76792603302f327535551ef912f4332c4bcc0df1baebae31fc04a048c0fb087a8bb60c8306b57fa597d146fa49ef99e5134bd313732ccd0918438ecccc81db1415e0e80cc203301cfc4cd0ed8919ff4bd4ddd32b41c480cc2033080cc0c807d87e41e80ec0e301cfc68c9cd99dcaf07d86ec1f00ef01e52bc1f61bb07c03bc1ff5ce933043b1333578390038c68c9cd8af07d81f41f00f80ef03b2310d13dcd335077038c51e181cfc6ebae1281220fb03ec0c7f01234b937a1bcc1a5f25a0f156767bb518e114344f734ed4cdd22871a0301d3080cc04a1fd47e87d86e84f30833a321ba13a07d03ec04a04804e81f40f80f7012812013a07d03e03dc04a047c1f40f80f7031fc0c7f0675558d545b645030d83357813a1bc1ba13d13c139c1cbaebaeb8c83067555445087b347947e84e43ec0f70304a11d06ec6e81f00fb097c694c87db159fe570fac51f9e10fc443f110fc6e39ec20d06f44f40fb08ba97d656cd01281e010f13a03ec19d5ef91833a3243313e07d03ec1cd9fe61ed763455434cdd210ec6ebae31fc20cd9dd1e40fc0fb0651e01f40fc0fb087a8bb),
(315,0x261b08c9c1f3707cdc073f1112c6eb8488af09f06e84f40fb06767bb5124f45b74043f14f35757be67944d10ec44349d71352d53d8e1b8136c55dd2e9b2893f31b5273c4448bd09cf13f31b5c444b13f3c6e1281e1114c18d20f1fed54f26fa4918343b413c13b07e07b03f03cc12d53d8e2444b18342f513b07b03f03e03cc12d4e4732736f8359d9eeca510d8b80bc203303f3c6eba0d04f01f81ec0f40f306767bb517d5ce933f3c54d1ef9138dc90d8b289d12dcc18cd07cf1076037c6ebaebae39ec20d06f44f40fb08ba97d64c8307367b87f95d8d155b351be9240db8dcd0d8b3342461b43f22f3c46)
]
set_option maxRecDepth 4096 in
set_option maxHeartbeats 3000000 in
private theorem cert_ok_44_2 : (runCert 44 44 24 22 12 false noStub 200 ⟨0, 0, certBlks_44_2⟩ 0x80000008003 0x7ffdfff7ff8).isSome = true := rfl

private def certBlks_44_3 : List (Nat × Nat) := [
(600,0x4d2dcc11110bc44471111c4bd314b538d2f4c4dc92dcc295edf11210bc444842b110ac6ebae1281221d303ec1fed57bb521ecd1e510a07b03d03c03bc1ae22f0c6f973a4d2d60e8e291dd7baebaeb8c830320c04894dd3e08f06f306986757795544d13449c480be81f45e03e80f7083207d1bc17d1780fa03dc24ce0c81f46f05f45e03eb012007d1bc17d0fac07944803eb039dc0498483077463623cc1d97d6479448307797ba54d07d73617d0fac20d67f1c4e2d14d45f43e80fb08fa4f86a4f58511313cb14f2c53cb15b733b17d0fa07d03e03dc0cec6f05f43e81f40f708b333b1bc17d07dc22d0cec6f05f708b453633b1bc17dc1993d615c946b84d134c87c5ae8b42bc23a17d07a03c03bc18e11833a321790f807d07a03e03c03bc0d333286cf110ac442b110ac6e41cc1073033b1bc17dc26e24f58a3a87c59ae0c31fc04885f40fb0a3a87c58ccd8e1ce9eeca519dd344d57b7c6cf110ac442b110ac44a048d4d41f00f80ef06735b27797fb5544e1ecd4775c6e06cf14f96c4471112c6eba2d08e86f05f40f3093353823a1bc03cc1dd5983c7fb55eed48b42f823a1bd17d07b03cc14c9be5ce935f763844a37633748ed084362c4c89d061f3143),
(600,0x93d60ed31473c5fd4ee8ed05e41f81f40fc0f703a1ecd8bc5eebaebae41cc04811e01f40ff077693d617d1be14a7c4d15b938d57a788df14f86ae12837417c0fb07dc0d7f337417a0fc07e03fc0e33b0fc0fb9737f51bc17cc277f567517a5b817d17c179c2af9d41cc107301261df37417903fc0e360cdcd15dd3e4cd83f81fb06d9e97f22baebae39bc07741f80ff093c97d651dc1f81f40ff083a87b8bc5e9f13456e4e355e9ebaebae07e07c03fc1fd99d5de5ee958fa44e9fe364ed3e1a5356394082b3c4acf12b3c4acf1b84a048cadc1f00fb04048cde81f00fc0fb0433399d60f1de556f8518e1136ebaeba2cdfd4cec5f41f705f46f851138d1e50fc4f94f217907cc20f15baeb8c7c74f06f851dd8e351e24f58baeb8e46d122b7083c55463844dd0ecd06b873a4cacf157a53b788cca4b7304471111c444b1baeba0d22d12dc0fc0fb0675779553494d1138d3201b50f807a03bc20ca8c86d45e43e01f41e80f80ef034a4f21b5c44471112c6ebae320c19d5de554dad5253445ee4e833a321b51790f807d07a03e03bc0a361f161b51b8c53e5b2f42b2c4bd0acb12f4c44a078444f01e52f403d03cc0e83c73a28c8044c42f02b277935ee956b86f9),
(600,0xddbe1444e6773752b41b80fc0fb03ec195b81b817d0fe0fb07d03ec15e5d8b3a3237a2b41790fb07e07d03ec2834ad312b4c4ad3112511f2b417d0fcc0c7cad05f70434c4480de8ad05f7097d364f19596d93e4de05f45f03f30a3e6dadd4457e8e57c80ad312b4c4ad31bae49ac13dc8e83f81fb093c669f1341fcded48f01f80fb067577935ed50e08e85f43f03ec1fb04f35e0f15456e4e53b7aebaebae1281bb0fb07dc20f1de556f8527f1140d7340fe7363b82371bc17a0fc07ec0ebaebaeb9cd06ec3ec1fb067583c779567f1142afce354edebaebae83337a23a1790fb07dc1be149fc45ee6afce350dd64fa70a0f8c43e310f8c43e31bae39e113c19d555f444c7c74f047873a7bb29addbe147764ce350e581111b5c4440ecf1112c6eb9fcd0e86f06ec5f03fb041cc17d54e06f03fb09bc6cc56d124b708ba65ad1783c556cdeed44f244ed4a63940dd92220330baebaeb906f01204f717d07e03fc24f195b25544d13906c44f041b113c2eb8c7f031fc1bd9677955341c113c1be1444e1281201bc3771b81790fcc25f5934c7c44f031f113c0c7c44f012712011347807dc1138d1e511f4f93361b807ec1b5b74f907d7365351bc03fc1c3b6179c5d),
(600,0xe52e9b3322325f72d8e0a1102f40fac44445d03eb149a1d0c126874303b42c4405d3153557a317e18e50204404231110108c444318b47b44733b923a17d03f03ac2e7b43b923a0fe07ec29f1ce9341c110c16d5be925f84081e22f617d03f03c03ac17dc8d1fecb83c54e110233c4bc95e8c63853b284f9e67944dd497cdc0ad06d712b41b5c4ad06d711b5c44a0488adc6d43ec0fb06756f87793479444d0d83f13e45e705f34b273a4e0f157bb518e112aebaebaeb906f05364f717d07e03fc22ea4f195b2557d1add44d140e83337a23c23a03f0fbc20d22d00fcdd06ec3ef08348b403f3741bb0fbc2e5788b423c1bb0fbc16d1339e113c17d1adce51140e7844c6f03ef06be9e8c94d90e8ddcdd43f03ec0fb097d66ebae305b848ae1cdb847aec29f51abe40e57976ebaeb88f05e43ec1f40fc0fb08f95b44d19bc428f8e5386cdbaeba2d1fd51cd0d06ec5f03fb04d140e46d122b70391b448adc0e46d122b704f2c6e1e10fe07ec19dd1e43f81fb093c6551e11130fe07ec19d135f4456510ba5cd0e90d88e83f81fb093b414dda38488ad06e03ec0fb01222b41b80fb03ec2eb878701e1c07955d93e706965f355312237417c0fb03ec101e1113c17d1a),
(600,0xc07851cc8dc1fb0b8c7f031fc07955d81fb08fa6965f35478444c9f01fb06b75103881e327c33833623307cc0c8b45b84f94731780fec27ee9f5d9324f827c4f947317d137035c0ed8473a4c4912d89f08e84dc5f70baeba5cc8ec8e83fb01e30fec078c3fb01255760fec23e9a5dcdd6550224cdfd52d85f44df0235121cd1d10ccce49f05f40d7050c87227c23b1378b417d07cc1ae629337f53b32b923317dc24cdfd4ed0ae4acc5f708748b423a17dc0c7f031fc0c7f01ddb448adc2af9d5d51244360fec22e63e9a407849f05f704336b750cd48124c92d8ee0eccae48cc5f70abf716d4e1e14732b517d178c24cdfd51ccae4ad45f40d70114c90c9ce936fa484440d71235432c449877d1d03f81e80d70035c50700d7041c035c1ad17513c925b71108f27f23b72b52b317d13603fc077cad48dc5f44d80ff0b849877c8dc3fb073a4d07305b74f61107044305335b5490333217e8e235c40d71035c54e13e13d43f80d708f973a4e6f101077c8cc5f45f04d80ff05faa3e396d92e9b57c80440bd319337f52b92f417d07a03cc1070443041cc14d13d8e5b74041e22f62f417d07a03cc20f1fed52f4c6e49ac16dd08b23b717d17c07b03f03cc28f8e113),
(600,0x3041251204354322f60fe03dc08e5060c8074303201d0c13cb1123b4c4adc2e320c0c8309734b923bc23e9a6155324d21241d023a23913dc102049735b743333b17803d035c0c8b45b30352fa27b0fec24e29f5d87c584440d71235432c444317f47f51781390fe03d03cc2e7f45377f50fe03d03cc1ce544f248c83397343223a13d0fe03cc18e4cd4811057b7c8d71035c6eba1cd4e04f43f81ec0f70516d8c97323a23923513d0fe07b03cc089bc4044f94ba6cccf1333c63c8bd85f44ec0fc0f00eb01251202f617d03f03d03ac0494ed45f40fc0f7012517d03f03dc12cdad906f687c58c7fb5441e211017d17807b03f03cc04d9be53534234397dcb2b3c6ebae1e111407e03fc1add440e235c4eccc20489cd89f04dc0d701213b413703fc2e53853223a03fc1412123717c03fc16dd02048ccd81f00ff043323530e736474a328b413707e035c288b357747403f9737f5137035c27110d9cd81f96e11df057673607e477137c0491bcc4f48eb01e123707ec2e1e111ac04910d81fb08f75d539bc17d1add440e73653207e23ac24e10dd62049727733393362b307c035c0c5778b40355b847727c03fc10faaa7d744913e09f13e51cf08b427c17c47323a),
(600,0x4e0ce5cd2c89e04f43f80f306b67fb558e502b23b46782ccd4811be9280cc126844c0e70235c48d7131f113c2e31fc0c7f06f6595535418d9ae1338c204d80d71136035c44d80d7149a113035c2e31fc0c7f012357753803fc28f9b59adc81e13b727c07ec1ce48d4c4f63a0ca5cd4cc9f05f04f44d80f70239615510104804e51e01f96e03fb031b113039c08d711df11307e03f039c0e322d1dd1bcc4e56e04d80e701088b44783b76b25b823a1780fec1a235c40d71035c5cd8eddfd56e04ec1f80d70abe40e113ee7a7d740d51cced315cecc0d71333c4ecf1235c6e1dfb5032dc17d1add443338c20ecf1333c65cd4dd0cc9f01f00f701dfb5032dc17d10cce73950c8748b443317a23b23ac0c7c743031f114c0c7f031fc0c7f09735f65b7578c1c83a5d653340e237c50da3e9a7eeb877ed124b444adc17d1add48bb390e583352049c1c18470611035c0497247743643333313d039c107f23b323a8b36365b707cc25d22a00d71035c4c812cc8df05f47fc51cfce43eaa9f5d56ebae41c1d1c18d8e6b8308035c4ed845324324dbe923201112f603517dc22d1cd91c88e85f40f70111c61d22d14d48e85f708748b447223b23a17dc1220c805e04e70235),
(600,0xc1dd177bb516d4e83c8b928795ad04e41f00f40f302b27ba310d9a6787fb2d5112109c4e784485e30112c4c809e01ef031fc0c7f031fc0c8307f56b6439c2af1f8b96985d5c9eed42c794424ce0af01f00f40ef030a77577407b4f6278178c077cbe89e05e30b9dd0ce01f00f70317dd0e4ae709ba3322deeca572527eeaf9d112c444b19737360fe07c07b03dc1ae14e4c2e8f4ae9c112c444b1b8c7f031fc19d57dd2e09f307576357bb504984493dc3f80f7083c7ba55ae0c73a2a2e8be19baeba0d0ce84f43f81f00f707fb55ae0c87c2d9d14ccadd640ed933b3c4ecf15f78b427c0fc23bc0784ecc4f43fb01e13b313d0fec0c56d124b443adc22e995d0237c65cc3f04f43fb01e30fec078f01e3c25cd7d95e307197745cedd47f6422e5abae41cc19dd9d95d4ae40ff093c657e10394edebae7757f50fc03fc078c9f301ddb709bbabf704999dd5d40ff093c6576b77bb522ece43962e3b54375a0f152844b1112c6e1234f84b80fec0c7f031fc19d57dd2e09f307599735374f827cc1dd1a5cc7f067a6b98941e31124f32b90fec20f157b46764382bc2b90fec29f14ede5b763941ce8a3b64c44b1bae41cc1073012197353727c13dc1dd1a7b85d6cd4),
(600,0xdb1109136c442713201d31390fe07bc078d0e8cd43f81ef083c73a295dd3d50e8cd43f81eb08f99bc2f96ee2f63386932b3c65ccbe89c85e84ec3f01f80ff06b67fb2d3d8eba5cd0e50e85f04e43fb06b67fb87c2d7c93c8add6136c4ce8aede554404204db1108136c44204db1136c6e1e343a43617c0fec0c4ed122b709735764f817c0fec1a6735dce937757f50fc07e03fc1073012357753803fc28f9b315b708ba93c6576b74f63a0f1eecab90730320c19cdee176f94dad8ac8ed1fecb174c53c8add655463940cd4810448ccf11122b3c444b1112c6eb8494ae49e03f83f3083c7fb558d9ce93533416d4e3322ca112233c4ccf1233c48cf1b8494ae48f03f83f301e32b90fec19cdee175b53878d0d03f81f303b36b87ba320f1573a4ca112c4ecccd546394044b1112c6eb878cbe08ec3f81f00f307ba7fb55ae1353563940c2b23b42c83b3272c4ccf13b3c4acf1b84955d4ae49f00f70315b4492dc04954d09f30315b706b2664f588bc5d6d4e1e34360fe07cc18d4ecd6dd073951ee8c83c28ecf11e24b60fe03bc078c4ec0fc0ef01e327813b03fc14cd0387956e15c8adc0ef087c5a0f0a1e533313907c03d03cc0ac9ee8cbaeb878c0ff01e303f),
(600,0x3c2bcc044b131f113c0c7c44705b54911e52f413807b03cc0b384984804444285e44e81f70344a1fd52cc1f4af04ef01e510a13b13807b03cc0b47860c7c4483e301251201380fe0f807bc0b3743b35b740a3201112b407b5b80fcc18f641ddb444ed124b4732dc0448acf11e52b313807b03d03cc0b2a8c8cccac85e44e81f40f7087b3444842b11122b4c444b1bae31fc18d54678495f16dca1264330fe07d07b03dc0aca1ecd2d03ba8203309334f747217d17a1370fbc18e0a5732f7462f1780cc044b1112c6eb9bcc1f40f706f33ba07d03dc178b8516d525774b213a07d07c03dc1de55a3e38d87407d4722bc17d07e07cc16d98e114f74322bc0fe07c03dc0dd0ece6f16dd02a3e4be5b80cc1dd25cc4f44e01f01ec0fc0f40f3011010bc4443117d13d13803d03cc23e2afce320110c19d4ec9de4d7fb557dd16f92d4e4ae9c6b84cccf1333c6ebae41cc16d1ae1be536376784903b234b2b32b2c54eca47e57a788d4c10acf1109c65ccbe85e05e83f01f81ec0fc0f30baebae1281e1113c1ada0f1fed551be5ce9340cc8a38b235174c6ebaebae313b448adc16ca0f156b751ce9340e235c4eccc2f22881740fa03bc5e109276039c58109136c44244),
(600,0xe84e01ec0f308b403e17c1380fe07b03cc0c804e03f81ef012017c0fe07d07b03ec126b0320c1de5fed567848d8348b403e1380fe07bc1bda1f164509733b73332fa0fc07e07b03cc0dc8e2c4a04859dccd80fb07f303e2b50fc07ec1fcc0f8ad43f01fb01e52b90fc07ec0c7f031fc25cd5d92e41fb0692675344a07844e83f306f64b559544e7f56752b907e5b817d179c1d1271222fa2f413807b03cc0dc8bbaebae31fc047c5f41fb093c97d656d5245adce34bd313722d5f2049a10ac126842b049a10ac126b012812117c03ec1de4d10a8732fb2b917c0fec0b83c55245fd51e4af05f04e03f81f708ba64ecd6dd02a8c9fd45f04e14d14c85e83ef02b3c6ebae1e30fec20f1fed5678496dd09733b73332fa0fc07e07b03cc0e2e8c97d45e85e44dc1f40fb02f287b34a80cc0c56d124b4442dc2eb878c453083c7795527f52bc17c0fe07dc16dd087b34a6b43b42f7462f1710b0f8c442c3e3180cc2e773a3207d07c03ec0d83c47828794edc5e43e01f306787fb2dbd155b3490d64f587395203308348b40fe13807b03cc044b1bae1e5120113c1fed5507944441ec0f306784911261103350fe07d07b03cc103479442cbd04ec4e01ec0f3038b1e5111),
(600,0xbae12117d07e07dc17d1add473a4c48844c3ec1f80fc0fb067577954e7fa4b63484375a1d22d08e85f05f44e01ec1eb093337817d0f607d07b07a03ec21c85f04f43f83d81f41ec0fb04f440d111c53cb18b423b23a17d07bc04462d08ec8e85f41ef04d9e12224ccde05f43d81f41ec1e80fb0350de1f162b917d0fc07e07b03f03cc05f41f81f41ec0fc0f80f308b217d07e07b03f03e03cc19e12361ccae4ad05f43f01f81ec0ff05b7414d08d0e5f72cbd03db11df2f403e17c13d0fec25cdfc88e85f05d04f43f83db0208e91e45f04f44e03f83f01f708ba6502f42b4c4ad05d3131f2b423717d0f9c2e8744f743a23a17d07ec0e8744f743a23a17dc0ed1be4b1281200fc0f903ec1fdd0d25f4d654224cdfcd2e0ae45f43e43db053243249ce932f4c45d3193383217d07d07a03ec24ce0c8bd05f41f41e80fb02dfe8d204443db13b549bd90dd6110c444312b4c52d8d20ee8bdd757c818e0a7be44cccacb13332b2c526842f01281235772b92b317907bc20f0a8f25b73b533b17d13a13703cc1bd961ccc65c95e12d0becbd85e44ec0f302cae24f581ccc4acf112307e37617d13703ec21ecd83c63828bde2f172b3138c4dd5955180cc04a04880f8b),
(600,0xf44e81f7031f113c07804e81f80ff031fc0c7f031fc048d5dd4e00ff0a3e6d5516d13411e50e84e81f80ff093c97d64e348df1bae11f17c13d07dc16d13420cc4e81f81f40ff05373a7f8d8fa6aebaebae97347807e03fc16c99d556b75138bb38d439604431111c4443153363940e3764a0ce8c81f48e83e41ec0e70833a3207d23a0f907b039c13cb14f2c6e320c19d5ad954f463941fe8d594111c65cd0cc8e88e44f43e41ef0419e0dd928b487473647923a0f90f607b039c16f213b42c81102f4179c44445d3161017413dc2af98e50174c60c85f05d04f44e81f40fb0abe639415e52d8d229f5d0f64733b4c4bdd78b47f517c0fb03fc2ebaeb8c7f031fc048d5dd4e04f706d75544901e13b407e03fc0e8b47f517c03f0fbc12d8d208edfd55cd1e50e83f01f70655d91e45f00fd1d0ae48e80fb068ecc5e718b47363b447523a0fe0f6c18443fb08b46f347723717c0fc03fc0e3780fe0fb07e07d03ec15e52d8d6c8a7d761d13dc1f8ad05f70391b448adc0e46d122b70391b448adc0e46d122b706b750e365cc8dd0e85f03fb03744088b40fc7f52b423a17dc1be633b42b4c55cd79720fc4f94732b917d0f6c14c90c9273a4d3c8ad714f22b5c53cb1),
(600,0xf40ef097313b17c13d0fb03bc19e126b6420f1de5fed534b1122b4c4448ad31112c65cd3e05e84ec3f83f01ec0ef0b878c4ec3fb06b683c7fb554cd9e1241dd28c84ec3ec1f41ec0f80ef0b84a077cbe84ec0fb012812313b03ec20ea1ed77bb504a048c4ec3ec0f80ef07797fb559e1243434e6f92dce934f22b5c50dd628ad312b4c4ad318b47f523c17a1790fc03f039c2eba2d1fd43f83f3073a4d8e508b37f50fb07d03f039c1de4d83c7bb295dd4e13e45e85e43f00fc0ec0e70a3e6d56b750e112c444b1112c6eb9fd4ae48f03f83f01fb01e123c0fe07ec21cd5d88f03f81fb08b9699cd783c55ce9353363940e28dd922b4c4ad313202f60f903bc2eba0cc8f04f43ec1f706f94dad901283780fb07d07a03ec20f1eeca36eb84a0de03ec1f41e80fb0360f1eeca43962e12712257553407a039c20f1eeca9ba37975fed55044b1112c526844b0bae31fc1ad94dd3e03fb08b969eed46f94c78cae43f83e40ef083c7fb565ccae43f81ec0ef08769bba3d4fa71763940a67837648ed0b4f21741370f6c5621f3701102f4c44471110c444313201d0c19d5ad9fed551083443213b07e07d07b03f03e03cc14d0e34b1138b47f547917c03fc21d20d0de04),
(600,0x3cc14d10cdcfce3727ba320f1fed55f763846a2ca80cc0ad312b4c4ad312b4c478444c5f43f01f80ff01e111307e03fc19d5de4d83c557d1addeed444e110c44471110c54cd05b538dd922350f6c48d43db1111c6eb8e46d122b7083c77955eed44b634443137453541ae1ce9344eccc2330f6c51e10e5828ce62d0be08e83f83e40f30111c444b18b42bc23a17d07a03cc22d0ce4af08e85f40f301118b42bc23a17d03cc1ce93491325cc8e90e8af08d43f81e80f3040aa3293243a2bc23a2fa23b0f903cc261100fa03bc5ebaeba0cd5e08f01f40f80f306f94d1420ce8c88d43e83e41f40f80f30328c85f0af01f41e80f80f00ef033229cccbe8ac85f43f83e41f40f80f30579752d8d2350f6c44431111c4443153540c10a2b4c52d8d295edf111c44471baebae1e5120113c1de5ee9fed551ae1be53452d8d93d3044842b1478290e582350f6c444b1112c6eb848cbe08f03f81ec0f306b86f973a4d2535639422f0c10a2b4c52d8d291dd73b42c8112c444b1112c444b13b3c4ecf1ba0d1ed04ec1f40ff01e21d303fc20ea1ed75078c4484ec3ec0ff067849ad9de5fed55b46f94d038d2cecf13b3c4ecf18b34b403f0fb07d03e03bc04ec5f04f43ec1),
(600,0xe58d4be88eb09fc7185b2520cc8e87f06f00f3083397323a1fc03cc18d48e87f00f309bb9fc718532678497cd57be46eb9073041cc0c8306355f623cc2afdc7768bb6171233ba1fc13b03fc1ee61f166b7519e12474578384112c4790bdcaf08e80f00ef0b84913cc8e87f06f40f3083c554c9263844bd314b557839ce84d0a20ddc76f94cbd01d312f4c4bd31baeb849cce0be81f00f705b251be533878d1d4bd03e41f00f30638460f0a101d311e54752bc0f907c03dc2e1e547533807c03dc1be532b4116d913b81c4e41e80e31715077c5dd28c84e43e41f41f00f80f40f30bae1282fa07d07c03e03dc1be1ce545b6453dc710ec8ac8d10b13e03bc55e9e077c68c8be81f48e86f03e83e41f00f40f30077c41df1b84a0480be80f80f701282fa03e03dc21ee2f176756f8362d11e4be88e86f00f705f36f93774dee95516d874442cbd00e3138acc4d484b730bd03d87f71111c44471111c4bd314b5396e8d288d03db12b320bd03db14fd2b41c42f42b21fd035c52dcc57b7d0d8b2741a02f080cc202b0112c444b1112c4ecf14f477e41cfce34448428acf130440bd0acb18f22b9a323750fe0f903f03c03bc044711281e11191d0c1df901e51780fc07e),
(600,0xf6074c43db11281225370f62f71bc03cc2eb8c8305374b91fc1bcc23e9a320c1ad1ddd74881281225352fa0fb0f603ec0d1281222fa1bcc1acd7c92ce1f16624cc8e94e12d0bdc6f00f3097b3786ee3754b86441281232b92f71bc1b803cc2e47923a1fc1fb1bcc08e87f07ec6f3012823a1fb1bcc1dd5987c584a04847ec6f305b26b47775d28b35782f707d03e03cc1be12d8d220f18e04d0a5113b81c3d84f80ec0e317952f40f6c4bd31234c68c8af03ec3e01f40f80ef0a323b62bc0fb07d03e03bc11d0e3481110f6c4ed522844b1112c68c93d8af06d43ec1f40f80ef034a3202f72f41380f8c1ef91112234c48d31234c6e8742fa23c13b07dc0e7701e3c1dda2ed867387b5dadce308b848ae121bb06753b47be455512d8d2b32041b54f2c46d53cb11b54f2c60ce8c91c8bdc3e01f40fb0b84a048c7444ec0fb0678484a0bdcaf01f40fb04b5638294d0e7be44d113c88d04cc3db1221f162f40f6c44488d312f40f6c44471b84a18d4be88e83ec1f709fc7be452d887352fa13e13b0fb0f607d03ec23e2afce8345b85b757213e0f607d03f03ec14ca1f1654d10ae9c111074038c44440e31112c44471ba2d11e4be88e86f30320c0c830775662d11),
(600,0xb7073a4d7d12d4e1221b513d0fe0fb03ec19d53d1be0d406d714f24375a0f1551ef98e112331f428480cc20330bae7f52bc1fb1fa1bb0fe07ac16d9142e433578380e314344f734a1e0330077038c41dc0e318341fd1fb1fa1bb1390fe038c00e31b8c7f08336774790fe03ec1938c7f06753b855be1ce544f7356d91407baebaeb8e46d122b705b25544d1384a04846e04e81f40fb012812111307d03ec04a04844e81f40fb012812113a07d03ec04a04844e81f40fb012812137913a03ec19d5551346e391b705b6454e28f9b38dbaebaeb8c804e81f706b76f851344e355f201254f943a2bc1bb0fec0484af06e03f81f40fb04f434ecd6dd02b3c54e53e9c1f42840383350f8c603302b3c5dce8c8af06e04ec4dc1f41e80fb0351e0a3350f8077038c47124f584732b3c51cc1d313b4074c55e0e1c7d31baebae8340fe07d03e03dc1be1ce545b64501e8c91dcaf04e44dc1f40f80f701f42843b42b3038c4e80cc20330a324772bc1b813a07d03e03dc10d1ce8a107dd387b362f1707713e03bc55e9e80cc08d41dc0e311cacc4d484b730bd03d81d312f40f6c4bd311b5c6e8b35782f71b807d03e03cc18e112f4c52d4e360f0a2340f6c4acc8103d81d31),
(600,0x4f73477cdc2ebaebaeb906f07744f747907e03fc24f195b2557d1add44d140e83337923a03f1b80fbc20d06ec6e04f43f83ef08343791bb0fb07e03fc20d0de46ec3ec1f80ff08343791bb0fb07e03fc107305f46b76f851344e420cc3fa5cdfd46f06e03ef06be9e0d22d00fd6e0dd06e03ec0fb07fa59dd28c90e8dd46e04e83f03ec0fb097d64dbaebaebae31f113c19d555f46b76f851dd93462ece350e58110c44471110c54cd8e5038dd92203d80e310f6038c43d80e310f6c6eb906f041cc17d55dd4e04f43fb097b6d75b348841c1140f6c1be0d8729734784394331b80fec1cd48e58bae4b84791fb13dc048d2e11e44f706f35d6cd263921dd4dd62e995374331fb1fa13d0fe03e039c17d1fda4eda56eb907301261205b807d03fc1fe966f835add8e485f44b3578394450110038c44440e31110038c40e31b84825cc3f01f80ff01209735b807e03fc19d165f46b73a0d07ec7e86ec4f43fb05b25f33b8551112c51c8ecd2518e5021ff4ddd31c3d80e310f6038c44481df1112077c444b1bae41cc1073067397887b5d56b76f8512d8d3b3c4ddd5e075b93a9f18e484d047e78ad06d712b41b5c4ad06d7131f4754741b81b507ac04431b8e46d122),
(600,0xa7a5344f639ddcb87b364ce5cd1dd1d0acc3ec1e80eb02f28bc3095e2d20d11d16e0cecad44e81e80f306f6437595f2080cc0dd4bd31bae391b4492dc1ce938ba5b742e53443393c38dc8c4b82c9e599324790fe07e2bc23a0f607ac07891e43f8af08dc1eb02b4c6eb906f067583c550391b4482dc10d1ce936b738d1113b3c4dd92511cced03db15eeba0d0de04f43f83ec1f41ec0fb040d3202f72b423a07bc1be5ce93111c6eb84914e08e84f43fb083c7fb5544f2419e0dd923b42d3c88d03db143758ecf18b47364740fe03ac2eb9073041cc04955d80ff08b96976fa49041c03ac17d1add438c7d1dcee00eb06ba8cad714375a0f15111c6eb8e46d122b7083c5544b25b740ed9ce932b4c6eb906f05f46b7516dd04f6395d52d8d2f267924cd487be638447d0a11f3707cdc0ad312b4c4ad312b4c5dd5fd53c83f01f80ff041c113c19d5be0d83c557d1addeed463844e110c4ed4dd92288110038c44400e31111038c44400e31112c44431b906f041cc17d54e06f03fb097b6d7315b4492dc22e991e5390c22e63ea4eda5b3484987407ec7e86ec3fb07fd73a4e0f1546eb84825cc3f83f01fb07fd73a4d7d116b74b557839eed463940a207d03d80e31),
(600,0x587dd34b634cd483b32b2c4ecc9cb13b3272c4ecf1b90e84f43f80f80ec0eb0417dc4ec3f00fc0f80ec0eb0384a0485cd95d40f80ec0eb05fb863c80fe2d03ec0f80ec0eb077967d95fecb773a322b313907d07c03e03d03ac0bc9ee8c54d2603301122b4c4448428acf131be4b1122b4272c4ed8973a4ceccacb1109136c4ad09cb13b3272c53d8e34957c80ad08cb12b4c6eb9fd4af04ec3f83ec1f40ef040d4f625dd25cc3ec3f03e41ec0ec0e702722dfd43ee8ca2d0af04d83f00ec0e706fea17ddcd1cd8af08c83f01f80ec0e704faabf70bd84db153768e112108c444b1112c6eb87848f03fb083c7fb55be5ce93533639419e0b1083b3c53d9be8938dd92335213c89c8ad714f22332320f6c4843758bd09d7180cc2ebae1e327c07cc1ce545b56fa48e12812313a13907c03e03ac15d4d24bd313722722cc80cc25ccae4be4bdcbd0ac81ec0f302c4449d49cb13b625ce9387297347407b03a2b313d0fec23c8de0acc9d44f43f83ec0fb08b203a2f413d0fe0fb07b03ec0cc8b362d1fd4ce11cd1c84d83f83e7037473a4d6dd049a309c0440428ed3131f3b42f707a03ac28ca0cd1dced01e80f80eb0111c44889f04f40f80eb04f4404880fc0f80eb0),
(600,0x3cc121e58332fa23b23a03cc26bae320c1ad14496c93cdddd7b93e52e9b7fb55ef99e512c91d0e583b3234136038c4e234c48d3149ac0bcc91e0d0de04f4de49d41ec0f80e30568c9cd81ed0e83f01e40fb0038c4dd717742f41fa07e07b03f03ec0e2c0e312f347924797d64ed07cf1275038c48d31b8be8ee81f81f40fc0fb0391d4983437813d2f707d03ec09ccee077fb2d587b5e0d0de09d40fd6e00fb08344371fb5b81f303e038c075321f3a328b45b813d07e03ec28774a3253243a0fc07903ec00e31375c4ee96e0bd07e81f80fc0fb038b038c4bcd1e491e5f59275c40e31275c6ebae9738325b807e03fc1add46794505783891d7ecbf217fa5aebaebaeba5cdeccbe81f80fc0f302fa07e03f03cc22ea4f25f597fb55add45f840e2c91f3038c4747e788d311f3038c47439620d22d03f81ec4f84d83ec0fb08348b40fe07b13e1360fb03ec09d718b22fa13e13d0fb07b03ec09d7112223c0fe0fb07b03ec0c22e11cb8486ec15d5ef91a3d4092dcd0be8ee04f84f43ec0fb0276abf39c523ca8c94d41ed3d84f84d83ec0fb043961f370275c4ed898f92f96cdd71b8ed91e4923c13d0fe0fc0fb0f907903ec22e98e507f797d653c84db14347fa),
(600,0x5b373951ff4741cc16d07dcd4d8dd9e1be925f8415e8c2ceccbc80e314f638947e784431110c44471112c60ce5cc8e84f43f83e41ec0f3083397347223a13d0fe07b03cc1be926794502c9baebaebae41bc0c8307775dad9fed55b35124502eebaebae41cc107306b45d55b351245083397323a13d07b03cc0c804530320114c20ce5cc8e84f40f30320c0c8306b6556cd44507f46b67f527c23b03cc15edf4a5cdad0be8bdc7f03f81ec0f3074bbaebaeb95dd4e04f43fb011457753813d0fec166b67fb55497b4502d2e9b244e01e71644431111c444b183397347323a13d1380fe03cc1140b3201d0c0c807470320113c0c80bd84f40f30320112c16cd44a0ce5cd1cd1c88e84f40f304502ddd57d0be96e07f03fb07365b847323a1fc0fec04a078044f012811123b23a03cc121102fa23a13d03cc2af905f72d19fb7444b1baeb8c8305f36b65545b48ba412e0b479649110c6eb84914e11d91cc4f43fb06794504ba263e4be5b7fd4c7112c444b1112c444b141c113c2e9737b32f613d0fe03cc1ff5341c112c16cd44a4c94d88f04f43f81ec0f308ba4b866e4f94ba6d7e102c91d1f9e111c44471111c444b1111c44a14d49ec8e80f3097363547223a1fc),
(600,0xc20d07ec3f81f00fb0320c0c8301e30fec21ee2f1745ad9563573951235032ebaebaeb926b08341fb0fe03ec21ee2f1763573951245034c57b7cdd714b864b275c49d71275c49d711e34360fe07c079c077c9d43f80fb01232750fe03ec21ee2f178340fe0fb03ec22ea5f51e59358d5ce546fa490304811d25cc7f00f41ef01214749734390fe07bc14de5cc3f81f01ec0f705379730fe07c07b03dc07944801ec0f7032007bc18d541e547407b03dc1dde2f174913104b99736352f773613d13907bc1cbaebaeb94dd5dcbec3f81f30558d5ce5497b450312e9bb92e11e593732c94331f31f6c56110c44431111c444b19724792f61390fe07c03dc12c96d9140c2c44311e53381f613907c03dc0c111c4c80440bd84f7040794440ce04e41f00f70304413cb11252f633b13907c03dc11d8c87c58b7756b42f71395b84f61fc0fec27edd112c6ebae1e32f60fec18d5ce545b48ba40c4b82d1e59244431bae9b25b63381390fe07c07903dc10312e898f92f96dff4ddd33332f4077c4ecf1333c4ccf11ccc5dd22d09f00f80f40eb049ac18d52cd05f4739516d99e5134c3332f4c4dccb4f6255e0e1cecc1dc3eb10770fac44487cf11f3c47cf11f3c6eb8e770),
(600,0x350ccc1092f41f4c4b2892352341f20f6c483332f4c48d48d31320110237c0ecf11e323707c03cc2e4b353540c4742c920c80ad4acc7c80ef029dd5ad08d01f00ed6e09ec7f03fb074ecc8cc1e71111109c65c81f0be08f08dc7c80f30474226c90e08dcbe0acc3f81e40f308ba40b93c64cccbd31235234c4ecc8d3173533827b23c23b23507c079c09ec8f08ec8dc3f01f00f30b92cd4d504742cc2482baabf70ccc3e31111c479448045cad48d00f40ef073a290e4877627660acc0eb1110233c48d712b24ba2488f92f9a3e6dff4ddd357838780bc20330110c44471112c44431575450347944804404e40f708348b40fe27513903e03dc0d1e52f62f71390fb03dc22f17310cc9d71433275c44413cb1112c44471575450d0d4cc87c58bd313b3275c4d10b3332f4c4c4f6384431110c44471110c5fcd0c8be81f00f80f70abc7395105ba34c2f42f2c53d8e57b7c9d712f4c442c9d7134c4f94ba6c4db1136c60d03f84e43e41f01ec0f80f40f303b297d34c4b847964b260330baebaebae41bc0c83073560c83073677787b5dad95512450360d07f07ec0f84e41f00f708341fb2f61390fe07c03dc20d07ec4e43f81f00f80f708341fb13d0fe07c03e03d),
(600,0x1f4c4bccd247cc3e80ef178cd47cc3e31610cc7cc7db1588d47c83db12351f20f6c48d47c83db12351f2c61ca5ccaf08ec7f03e81e40e70235c50700e7097323b1fc07c03dc10d5ee8c679244865ccbe08ec8d47f302726387bb2945385775732bc23b1fc0fa039c25ec9e9b9734b94742f823b1fc0fa0f803ac10da3e9a4331f2c4cda1f16488d7110ac50d18e0a6752734b635fed544b204431110c44431111c444b1b878cce03f83e81f30635512c96d99e5140c2c9110c44431111c4443153540c2cc8074303201d0c0c8074701e53394322f607c03cc1030b7752fa23a07c5b81fc0fec27edd8f2a323382f84f44f327b1fac11e59244403eb11100fac44443eb1112c5070743067944443153557a317e102c9a7c784471111c44471112c68c9cd91c89ec8e83e81f305b6679464f4c2c94396081e31110fe07c03c2bc1f2c04471111c44471112c4790444af08e81f00f3044c2c81e323503c4322bc0fec22e90112109c48c91e496444041c3eb153b784484240e7147861ce8a23503ac444041f19730fe3382bc1f607c03d03b03ac04471110c54d58e5027220c73a2a3e4be5b7fd3774cbd07d313331f3c47d31baebae41cc17d1eed46fa496d98e19e51),
(600,0x3e03d7362fa17c13e07bc26baeb87f10e05f04e41ec0f80f70421ecd8bc311dd7375c52e194331f6c562f42f2c55e0e2d268743049a1d0c04a04888ec5e44f80f80f308b217c17913e13d03e03cc22c85f05e44f84f40f80f3049ac0c8046b0320c1ad9de557be456cd449034bbaebaeb84a04808ec7ec5e40fb05b35127be44d2d0e5849a13a07b039c1f375138c59236177c573b3234c55e0e335200d71035c40d71035c47850e51d09f05f44e70b9073041cc1ad17558e4cd485b351be927be6794503b3035c55e0e2f3375246c85111076035c44481d80d71076c68c81d8ce09ec4e41f00f70304412c80df1484a07804191cd1c89ec8e80e70335218d54e13e01d91cc9ec0d708f997b4ba6d3c90c86cb133659ef99e51244445cc0d71112173035c45cc0d71173c61d13c88e87e85f45f05dc4f70b8c8046844f05f354bcd9e4963920e46d105b4482dc18d56d9ae1ce48d4c512c9ef91406c85111076035c4cccbd313b3234c4cd481b2149d95e0e7fd3774cad0712423080bc07d311f4c6ebaebae1263391fb0fe07cc1ada0f1fed551245037230b284271109c6ebaeba5cd4dcce43f81f01ef051be9230b8b47f57364742bc2720fe03ac0a679450275),
(600,0xf41fb04f638914c806e04e81d70341d51cced315c9d4ecf13b3c4c7c7430b8c7f031fc0c7f08748b4c23de9f5d83a5d6554cce6fa24c80eccdec5e44e80eb03454f249a370110275c5a370abf3891df1d017d17c07503fc059fca3d709d50c88df111f1d017d17c13d03ec2eb879447c46844f05f45131104b943643317d13dc1be92375250d8ed45f45e84d81f80fc0fb05373858fa93b69f370110375c4dd71b8e46d124b706b7505f45e81f80fc0fb07f757597d356d13110375c54cd23858ba27965ef912f663940acc6335207cc0dc0e3180bc20330038c6ebae9735371fc07c07b03dc1ce546fa49ef99e512f4c55e0e30dccb260330038037c49d40df13b3c6eb8c7f05f46356f873951ef99e514b7315e0e3492f6190cc7d81d80e31590275c47cf11f3c6eb926874305f667848d8339732f723a13d07b03c03ac0dcd9e494502c1db1076c41db1baeb90730675556cdbe14422c88ec7f06e01ec0f80f306784362d7d9244d272187cf1106076c4647e787cf1baebaebae320c12e48ec7f308fa9fe69fed55b36f8517d99e127be44d2c9c8643960ecc8d06cb157838cd4880cc2ebaebae49ac18d5ce5449034c83213d03e03d1fb17d07bc1ef918b4834),
(600,0x39c07848dc5f41f80fc0e70b9073041cc04955d85f40ff08fa6976394107305f44336b751be9238ad714375a0f1567944a110c44471112c62d09f0af08e85f45f304b2679456dd8e5073a28ed9313603bc51f9e111c444b149a1d0c17ddef99e5163940ac8ed0b375245112c444b1112c444b1baeb90730123b5412dc21f167fb55add45f66786fa493d8e34b244485d01d71144449d48d31111174075c44441d71111c6eb8c7f031fc18cd651be924f624c804444e81fb07792753477c44c8ec5f44ec1f81d709fcabf715d8ed45f44ec4d81f80fc0fb08fa53768e111c6eb8c8046b0320c0c830320c18d94dd3e30a7d75b8fa6a2d1cd98d48e85f709fc7185b25138b447223a1bc17d03cc2e320c0c8301244b917dc23e9a87c593320c16cd3c948b463547223a17d03cc27f1c61be92244a04888ec6e00f80f30b84a04888ec0f80f3012812223b03e03cc1bd1848c8044f04b26f851377927534ed1fecb111c4bd314b87fb2ddd4dd49e593b4075c53ccbdd75457be444481d713b3136c444b13b3c6eb926b012023c07e03f03ec1fde5f59779557d928b37f523c17a17907d03fc12cdaddbe145b44cd3b3c53d8dd4914e136c4c7c44f031f113c07809f05),
(600,0xf05f44ec1fb02b3c61ccedcacc9f05f41f80f70b87849f05f701ddb4452dc22ee4f5883c284944809f06ec5f706352b741bd9654c1851e33b72b527c13b037c10cdbe9217d7363b83b733927c1bc13d13b03ac1c5f42f4513d8e309c44d81d80df1136c4ad31b90cd3d8e304244db14362c4441db13b56fa33748a195d45d4d67925ef91908c1f370391b448ad10eb7012712117c23617907d07ac1fd4ad08d85e41f81f40ff07f537b2b417907e07d03fc04844445e41f81f40ff012117907e07d03fc14cd3d105f649138d675a3257617c2b923a23707a03ec1a110c44431111c4ecf14f4417e8e355f20111c44471112c6eb8c8074f06b751dd9ce9383447217907e07d03f03ec17d927f8462ece350e582b4c51f94ede4f22b5c50dd6284431111c444b1b84805f05e41f40fb05b44cc80468743067849140d8b217d17c03e2bc13807a03cc0a2fa2f92bc03ea328b413d13803cc28110c44431111c6eb926b06784914f4416e8d295edf112c4ad3153b291f9e111c44471112c6ebae12812123b03ec20f1de555b3519e12833a324722f917907d03e03cc1ce937f87be44d290e58112c444b12b4c52d8d291dd73b42cecf13b3c4ecf18b473627c23a17d03a),
(600,0x1221114b42bc1bc17903cc19e0cdd27fb5463b45202f010ac6ebae12117c13d03ec20f1de5fed550d8732b917d17c13907b03dc0dc8c6784a3c80f85f44ec4e01f81ec0ff05343333a1cd0e50e8bd05f45f05e01ef04b237473a4d6dca1b6417dcb144271076c6ebae27c4f93382bc27b07c03dc135b740c1091b6c4b286bae8748b447417c2bc2b817dc0a1a1ccaf09f05f05f45e01f00f70313c84df1594de2d0be40f45f41ec1d80f30076c41db1076c44913e0be45f41db05b283c7fb5544ccc8a5f72c507613907ac5c076c41db1076c63c86f12ccaf0ae49f05f45df08732bc2b927c17d17713dc2e1e127c1bb17d13dc07849f05f44f706b45e0f152f6196dd050a144271baeba1ccaf09f05f44f41f00f70516dd02a5c92e45f44e41ec0f40f302b25f72c51b7304271109c6e9338732bc2b92b817d177c1ce8a3371855324324dbe92037c4acf1037c4acf14b528614c804245dc1ec1d80f302dad8ad41f1cd8ee06f04f707342b57363b81bc17d17713dc05abf700df18734393b547817d17703dc051e51772bc1b513703dc1fe0a1777365b33b82b81bc13d03dc2afdc8bb604271109c41db12b3c44246db12ca185a3e4ba6cacf12b3c61cc4dcedc9),
(600,0xed44ce290d8b13907a076c5c1121b5076c4cdd218ecc9cb1076037c46d712b3c52dcc1b5c4cc90d8b286112109c41d80df1112c68c93dd3e4ce0af09ec4dc1f00f40ef04b73044842714362dce8a18ed9337524530ac602f080cc04471111c6e5344b538d2f4c4dc92dcc4362ca1a033080cc048444d9dc1f80f85f70bae391b448adc1ae13384a04846e05e44e81f40fb034c1e511811313b03dc28c86e05e44ec1f40f80f7035fe18baebaeb8c7f012047817d07dc24f5812612007d03dc2aedfe966f851ae1338d315f204733b4c578733b443a2bc2b82b41bb17d17cc0ad318746772bc17d17c17807cc2e12812307c03ec20f1de554f46f8358d543b3316dd0bae6b673617a17913b13707e07dc2afce34acf1539327f13e9c110c44471bae12237b2b813d03ec19d60f1de556f8513d16dd034ed4cdd22868b42f92bc03f03e03d17d03cc00df1baeba0ce8c8be4ae85e40f80f304d23442b14b730a8f22bc03e17d13b07e03f03c037c0e1842b110bc46d7110a1b5c4c63828657b7c42b110bc4dd71baeb87940f40f3077583c7fb55ae1ce9338dc8c2864b86444442b111110ac6ebae1252f917d03d03cc1ae13739320f0a32011310ac19d5be1de4d128),
(188,0x9c5c23270136076037c44d81d80df12b4c44db12b4c6e4334f638c244db13324362c4481db13b533748d28680bc20330112c444b1112c4ecf14f45b740e34448428acf130b2a03302b4c4acf12b4c6ebae31f1d3c1de556f87bb51ae1343338d30a10bc442b110ac442b1bae9732fa07e07c03d03cc20f1fed56b8328c8be85e84ec1f41ec0f80f303326f835e)
]
set_option maxRecDepth 4096 in
set_option maxHeartbeats 3000000 in
private theorem cert_ok_44_3 : (runCert 44 44 24 22 12 false noStub 200 ⟨0, 0, certBlks_44_3⟩ 0x80000000003 0x7ffffff7ff8).isSome = true := rfl

private def stubs_44 (I U : Nat) : Bool :=
  (I == 0x80000000017 && U == 0x7ffffffffa0) ||
  (I == 0x80000000007 && U == 0x7ffffffffe0) ||
  (I == 0x80000008003 && U == 0x7ffdfff7ff8) ||
  (I == 0x80000000003 && U == 0x7ffffff7ff8)
private def certBlks_44_top : List (Nat × Nat) := [
(17,0x2a0b0b2c77f3ecb06cc40f2081)
]
private theorem cert_ok_44_top : (runCert 44 44 24 22 12 false stubs_44 200 ⟨0, 0, certBlks_44_top⟩ 0x80000000001 0x7fffffffffe).isSome = true := rfl

private def certBlks_45_0 : List (Nat × Nat) := [
(600,0x43110ec6e1e123c17a07f07ec10770321c26cddd91e44fb0760e9787423c17a07fc25ee8f9b8fb664c8fe88f05ec5e81fc1fb08bb621d08f05ec5e84ec1fc1fb097c9bd69ed05ec5e84f04ec1fc1fb09bba7eabf711320c21cdadd2e41fc1fb068c8706f583a5e1d05e82f41fc1fb08ba8fb644845e84f01ff09bba3da7eabf711c9efd8e504d6e0f10dc6e49bc04952dc1fc0ff04b707f03fc25ee8f9b8bb8fc612e11e44ec1fc1f80ff08fb97d656e0f320c0c8309b34b843a17dc25f5959cd9cd50dc5f41f70abf704851d85f41f40ff09bca3e6cfc9efd8e5017d13e07e07d03f039c1ecd1e41fc1f80fc0e7097c3d6d63ea6f67f9a457d93dcd7fe147d7110dc53dcd4746781742d210e075c41d71075c6e41dc21d23d17e04ec1ff083a5dff8541dc17d85d4d8737351f913b07f075c26ee9faafdc8351f913b07f03f03ec1ed05e84ec1fc0ff07fe375163ea5f26f5a679456e0f075c65cdfc88e87f01d40ff09738321fc13a03fc21ce0d45f40ff07fe37515ad5639f481c1cedaf66679461ce0d47e85f82f41fc0ff04723725b83defd7e18e506fa4aebae41cc0481ad81fc0ff097c9bd699e1be927bf5f8639416e0f4743731742d3d89537335215e0e),
(600,0xa4ee41f81f00f706b583b87c59de947fe67848bb92d0bcc91500718748f41731fa0bb07f07ec0e7d00701291231fa07e03cc04a44905ec1f80f30321c04910e81fb08fb66af0bcc9160ed612477327c1fa0bb07ec0beabfdd7c9f00f07e81fc1fb06b603c17b07f07ec09f05ec1fc1fb012127c07f07ec09f01fc1fb08ba8fb6562f324583797c9bd6aeb84a45ec2f41f80f3077a2e0e857f92788bc5d8d544b37bf409d31333173c45539a7eabf70f10c333075c4bc8d47630ecc7d42db13b30b6c4ecf1333c6e320c079707b78bb93d604a57e01f80f7083a8bc5e3ccee4cec1f81f00f7087c59ff99e1239fc21d23d07f41fb083a8bc5c4a448c1f81f3067483b87c598d52cdefd073977a50c110c54d17dccd912c73b1333c6e41dc14e12e01ff07b68fb661d14e0ee45ec1ff083b58c842ef077c6fea1ff9239fc0c8706f553807fc26f28f9b83b5a1d13dc2ec1fc1fb08ba8fb652cdefd09733fa17e17b0bb07ec1dd90d62ee4f58b84997e05ec1fc0f70321c21d17dcee70aff747901ff07b68fb658cd6487905ec1ff06354b37bf41bd5fe60ea2f17739511d8c2f53c73b1111c4ecf1110c54d17dd17bf40fd4b3389bd6852763774c4382d01df11cdc44),
(600,0xc2e320c0c8301229b34b847913ec1958d320c19e4dd49147904f82f01e705b38bb617d1444bd07cf12f4c6e32117a0bcc04a47885eb063387c594473349cc56782cbcf139e13a079c0bd313736782c95f917e7c1d71075c6eb9dd8fe02f01f7035ffa9f457757743f827c13b075c19e495f45112f3173c54e8ba3caff74bd318733b953917313b07fc1ff859727335392f313a0bc07f075c0d5b44b83f617b13b07f07d079c0be191733b4c4dd9fe57a7eabf70bcf12f4c4bcf1ba5cdbd05e82f00ff09733b917a0bc03fc21f1677a2dbd11d82f01fc0ff05f42f397b451e52cc5e81fc0ff07b68fb2f897d662e1435ff85a3e27a6d2e51e8edc7e44e01fc0fb04b947a17a13807f03ec049c4845e81fc1e702f337525ff854b747a3fa3b717e13807f03ec22ed84b647a3b717e13b13807f03ec29faafdc6f447a3b717e13b13807f03f03ec28f89e9b5b597c9bd6923c5cceccecb13b31f3c4ecf13b3c6e49bc07885f40ff012217d03fc26f28f9b87c584905f41f80fc0f308bb8fc605f44ec1f80ff08fa5b59bd9fe69ff99e125345f744b27514fc8d7bf405ccccf1274c6ebae8737b3a720bd07ec23ccfe82f41fb08bb93d604a57e02f41f80f7083a8bc5c4),
(600,0x7d07c03ec0cd31b84a0de00fb09b337b37803ec17678484a0fdc1f41f00fb04b455de943e9c8cd10e45f02e81f41f00fb040cd714be57b7cb163f24f5812812330b03ec04a048c4500fb012812311403ec04a048c4500fb012812311403ec04a048c0fb05335744903cb144a04505ec4e00fb097d644a62cccd0de01f40fb05fc8a3d07f05e42e81fc1f41f00fb074cd31433c4cd31bae321114c1bddde5552e5335744903c52fc866cd2d01fccd41f41f00f80f308fc93d61fea0ed6334c4cd31334c44a60d4cd17e00f80f301298353345f803ec04a048c4500fb012812311403ec07997e306b557448f83b5a3d1bd8fdcdec0fb09345bc85b8b43347b57b353803e03cc17f22bae12813c07c03cc1bd27e953d2de3f24f58b92f96e95edfb8fd92e25f5977a50b150fde334c4cd31334c44a44805f05e41f40f80f7083233417c07f07d03e03dc29f8f37b17c1790be07d03e03dc12da2f17b92f95edf37617c1790be07d03e03dc22ddfea0ee1f16a3d7bf40b154e5c274c49d31274c6e39fc0c8707fa83b58f39fc16ccfd128f457543a27c2740bb03ec25f59b8fdd2e9b558d5ce547bf5f840bcc5d494f7351d88d4c2f4075c4bd01d71075c41d71320079),
(600,0x17c17b13cc13424e0f24583b584489d318f46757763341780bb03ac1ff85a3c484482e31112c444b1b87905ec2ef06f54ddd52c85f05ec2ef0a3c4907f93e6cd5d57dc9ec7e42ec0eb04382456b48bc5c44b1112c444b139f17803ac2e873835a721fa17cc1ff5ae13873537a721fac13ca8f1ff9be92553cb14b383b597e102453ffacbe9d112173c49d07d713341f5c6eb8e7f01e511fc19d58d89f30aff763ed9505b449adc22f175b26f755ae134b42f32453d0d64f58739504485cf12741f5c4cd07d71baeb907708f407f03dc25e1fe62f175b29fa6f7559d9ce546b84d2d0bcc914f43f78e7f039fc0e7c2eb02c532033417907bc151291211fc07b6b713cc04a0485adc5f85e44f301281216b713c0ba07bc04a04805f85f04f02eb057640b167f9a334c69ca0d47e85f85ec5e40fb0169ca0d45ec7e82e81ec0fb04b82e5f598f48353340ba37b07d03ec20d4cd05f0dec0fb08f483533437b03ec20d4cd0dec5f00fb083537b17c03ec20d4dec5f00fb08f383537b17cc20d4dec5f3097c9fe6923e3ce0d4deccd05f306b655440b17c5f73791fc0ba07f03ec1d83517c37b17b17913803ec25f59145f81ef13f97e2f17334335c4cd0cd711284b40ba),
(600,0x72e3f79bc4ba6d5245173c45cf112912027b13d03dc0c8301e5120c1cd95e13db0a3d724f58273163d1dd8cec5cc4f40f7087c59dd9bd93e45f04f40f40f3027a6dfed567848fd4b1f5c63d0bd89ec7f47e84f44f02ec0f40eb0261e05e1a1f5c4cd31bae320c079701e5c079701e5c0486dc29de3860a3c764f589735f65781fc03dc1c6f65774f913d03dc26f1b8f35b817c13dc18ca0ee1f1655ff99e123f52dae052788bc5d3407d715778f48351fa13c27cc07d71bae8f48353f727c1fa13cc153c790ce0be47e81ef03f54d02c939f11213803ac1239f178173c0e7f039fc0e7f039fc1ae134098351fd53827717c17b13cc1b12983517c17b13c07bc13d49ccb3ce7ccd05e04e00eb0485112c4c80bd87d44e302e1ce9ca0d45f04e05e30a7283517c3341f517b13cc0f144485cf11f5c47989dc7d45ec4f30152d0f438245f82e01ef13f97e2f171734f2433c53cb14f2c53cb1b8c87012643a27c13cc23ed96f754c8444f06746b84d02451e62f91fa17313c07bc21f0b1e61143f513c0b803cc1fe62f171f5c50cd5d09d123e0ed6bae7741fa27c27b27713cc0f260d5dd49f05f05eddd85e30153cb14f2c53cb14f2c5dd89f05f05ec4f3011377627c),
(600,0xec0fb083d77a516e0f229c85f05ec4f42e81ec0f80f30234152e0b10fc443f1bae12917c13d03ec16ce0f545f67fe488f47e45f02f81fc0fb04b28fb5b83c8142d313f34b82d5d518ba97d64c8045043f032011410fc04a4490fd10e45dc0f302c5a7203c4b44393781fb17cc1b4b937b17c5334392f613cc27f9a3fa17c5b243a43937513803ec25f59a723784784391f917e07d07b03ec16e9f10fc443f1a7263517c17707d07b03e03cc0fd31473a7e3cb154d68f5c10f1790bac5d8fc23961efd08f483527c07f07d03ec04a44847f08f41f40fb039fc0e7f039fc04984849f01fc1f7083d512423d12e50d88f41fc1f709fe68f21fc95e08ed4e44f42f81f40fb072ebaebae41cc04849f02f81ff097c9fe69567683d5123c843f789df14ba6cfd00e716043f110fc63d07f14e49f04f80f80e70b907301254b727c0be07fc23f186b527c0be0bc07fc25f27f9a4848443c9f02f81fc0fb07bf63940f8f453927c13e03e039c22e25ed2e9b83d508575679449d48db14385d0cc9d41e3158bcc5d494f734cd05cf1334173c49d31334c49d3132117e0bb03dc0e7f0321c19d20ed64b43e6cddd47e85f82ec1fc0f709fb75cd95e09ec7e85f82f82ec0f70a3d),
(600,0x23b1fb13e03cc23ea7f9a558ce0f544913f8205e42e81e3174dd44e01e31645dd4c81e315dfe9610fc4e7c8db032110f23d1f907fc0f20c808d8bcc2e81ef02ce7c43c5e42d3039f10f1790b4c0e7c43c5e7039fc0c830320c0c8301e3c20d5bdb0821de2e26f1b5527f93d1ddde8b3211f917c179c20f52d8bd085d415dd9cd95e07ec2d14e4dd82fb06f537b1797345390bec2ebae12973417c179c24e60f5444557817c7343f923d07fc29f8f20bcc2d3157b2d26c43c1ef05f617e49fa3d729c8de08d9add1e90d84f44f306b637b23d47a17c17913d13cc0ded2e51e85f05e44f44f3037b4b923d23a17c17913d13cc087fe4856b64b937b6b747a13d13c0ba0b4c15d8b9fe682d10cf10b4433c4c8074303201d0c0c8074302f42051291d017c13d03cc20da5edb7747765b84331fb17d13d03cc1da726b743323a1fb17913d03cc27f9a236177c54c975514332f3c50ccbcf132011410fc0c804530320c0c830127122c04a60d70976826f1b5d4cd247387c2c4a60d54c8fc85f00f3097c9fe695e14e4dd85f00f80f308b7a3da7e71de55148e0f7fa5aeba6ccfdc8f47e42f81fc0fb03c837b23d17e17c17b17913d03ec05433078c56baeba6ccdec2f81),
(600,0x378177c1cd975544a2c95de6cc4f82f88f48db02f421dd17e14e5dd87f05f42d01ff057974549b1f917e07bc1f6b637823617913e6b7c2eb9ad4fdc8f47e42f81ff02053f76b74b923617e0be07fc123dbd29c8dd9adcbcc2e82d01ef02eebaeba0d52e48ec4f82e81ef049bed12c88b45396b75f81fb17e1790b4c053fc942d310b4c4fddadd2e48d85f82f81ff06f46b74b92360be07f07bc2eb8ded4dd2e42fb05370bec04a14df07365e1de2e1b55de947fe23414b4a5f0f47a8e7f9a375138c4dd44e31375c4dd716f49b337523d0be07f03ec17d9ff928fb3cbd08165f593f40b4c4fd313f4c4fd319b23fa5391fb17e17913ec2eba2ccfe87ec4f82fb077955fe4f4b65e6cd4e4de05f85e44f84f305f49fe6a0f542050b4c42d310b4c6e125b4e4adc17d88125b4e4adc17dc8d056f47fb55de9448fccb138c44e31baeb92dcfe8de02f81fc0fb083d517d9ff923cbd08155d65f59463f182f3c4bcf12f3c4bcf11e313e37803cc078c4f8de00f30b8c8308348356f6c22e1b87c2cc8306f62f34603c4944f95e0de02f80f30939729c94e54dd1e8de04f00f309fe695633512142d310b4c42d310b4c449c8ec7ec4f80f3012712123b1fb13ec0bd054b9),
(600,0x17dc04412e50cc7ec5f704a3e915333fa3f307fc12d1bde5f0f2457f62f6566ddaa398044b1112c444b1baeb84910e49f01ff01263fa07fc1fda5f1a6f75545b44c4990ccfe84f01ff05747fe6fa4a3ecf2451f5173c52e0b1cfc473f11f5c6eb8c8301244f9479439c1b6b67fb556d1312943917c13c07b03cc13d63ecf77a512e0b149e518ba644405cf110f1f5c4fcd8d50dcfe85f85f05ec5cc4f01ff0169f8f535a3d708e58112177c44482d314730b4c42d31bae321c04895dc5f44f709bc6cc8706f37758ba6557fe161d23d07ec7e84f41ef077a1742dad16ce0f544f2491202d0fcb10b43f2c6ebae12712117c13c07fc049c5f04f01ff08ba8fb65283d2053201380b4c1ad9de8b8748f423d1fb1fa17707fc1ad12c915783f73f223d1fa13c07fc24e68f69f9c5541cfc473f11219b323d13c0be07fc2e320c1cd57d95e01ff0a7e71add3e12e42f81ff097c6951211129b313c0be07fc20f54484866cc8f44f02f81ff05734b2466ccfc88f44f02f81ff05738ba8fb64815bd4bd535323f21f5c48e167f93c73f11cfc444b13f4c53d4f4772c5239609e177bf40bcf149b236c126cbcc8d82eb02c82f3c4bcf12f3c526f049b2f3c0b8f48355f837b),
(600,0x43417c0b4c073f112983517c13c07b03cc0b8354793f317c13cc0bd16e088fb3c573607b47a43423d1fb0bec24e68f5c87447a43423d1fb17d13d07fc15d4be9d512e11e91e51d50cc7ec5f84f704f23f22f8489e518ba6473f11cfc44a47887d42e81ec0f00eb01e647a1fb0ba07b03cc2eb8c8706f77fb55de944f53c4a47884402e81ec0f303f26fa4912c91cfc449c488440bd85f02e80f303f4c6eb8c8706b655de944b2453d4f1f5c52f95edf2cfcf1baeb8c870321c1fd9a5534449848473c9f04f01ff03c9df157747a27c17dc14e11e8fcc9f01ff03e5ed19bc6d3cb14f2c6e321c049c4847f7097b9bc6d33211cfc1bdd51dbb443ed126b70938a7daff7513dacd650c8474301e24333fa13c07fc15d11c8f7fe6fa48bcc91473f11cfc4c807d42e81ec0f00eb0a728331fb1f50ba07b03cc0e7c74303f26fa4912c91cfc44a44884405f02e81ec0f303f4c6e12912217c07b03cc1de944b2453d4f2cfcf139f113c0e7c44f039f1cfc0e7c73f01e027c27bc29f6bfdd5913c9df112027c27717dc16da5ed19bc6d41291e027b4333f2c1ff9be922f3245110173c443c7d7110f1f5c5ad94cd1e8fe87d41fc0eb024597c3c73f11cfc444b18745331fb),
(600,0x5393f21f513c07f078c047c5f14e44f01ff012117c23d13c07fc04845f08f44f01ff0b926f011f17c07fc23ea5f1a144845f09f04f01ff083d51344811f5785393f313c07fc1bdd583253943227723b17e13c07fc121cfc53cb157853917c13c07fc2e27c17c13c07fc24e545734d157853943213c07fc1ff9be92162dc8e16baeb84849f04f3083d77a5115b8215e14e44f01fc0f306f77fb554e48ec4f01fc1ec0f304726fa493d45ccb269f8fa3d707d711f5c6eb84a44913e0be42e81ef04cb8748f427723d1f513c07fc0f24812757523d1fd17c17bc049d9d50d88f45f05ef04f823d27b1fd17c17bc1416d124b70b8c4ed124b7083d5049d3dc8f45f01ff08fb3c812923d4f827b17c13cc1fd9a553247d712732342c56b767507b5390bec05cf1bae57823d13c07fc29f8f24bd0815add5e09ec2d14e47f42fb04dbd95dcbe59cd4e45f02fb06b26e8f5c4f2173078c568f44b207f4b817e13d03ac21d23d10d81fc8f44f40eb012957523d17c17b13dc04a55d48f45ec4f701296b727b17b13dc04a44494dc9ec5ec4f705136fa25ff85229ca3c92c99d52e05f84f44f00eb0941e314f453358be123f30b4c66cc1ed1e91e50d08f47ef083567747a479),
(600,0xf303200781fcc0c801e07f30b8c830320c1dd5ad16e12e70a3c756223cdadd3e12e41fc1e303da55326ebae320c0c830320c1dd5add6e12e70763e9a5952484f23f2455dd3e52e41e07f07ef09bc27a6c4a478473c8f47f00eb05b351ff92a7283547a1f517c0ba07b03cc049c488440bd85f02e80f30b84a60d45f04f00f3077a511c93d4f7fe489cc8d0b1444b1873a726b207b23d23bc0877673623d07b47a4321fbc1173657823d17d17ec1cd95e09ec8f45fb073623d47a17e17dc08f51e87f45f7023d5781fd17dc1adc5f7073623d17dc088fa7f66954b24d1263d15dc8f47f5ac87ec0eb06c4a44804405f02e81ef02732342c54f2173c53c82d314f2c53cb1bae5781fd17d17cc1adc5f705b657717dc1b7f68fa6954c44c9f08e85f45f3083d511144a5adc7ec2e81ef017487c2c9225cd5e10c88ec5f80f00eb05334a2dd6110173c44402d311100b4c44431bae12912027bc04a49ef0973578c1dd55e309fb75a8b75934a1d10dd0c88e85f70444a44695dd0dc7ef04ba6d5dc5f55e10dc7f706b64be7c5f64c9cd9add5e10dc5fb06fc98583327b57803c03ac20cc9ed5e07ec0f3012912211003cc26edbe9245ad85d1fecb549214e647f257817c),
(600,0xbe07fc1eda3ed9877634560f54111c55cd397b456e0f209e9b7fe484471baebae49bc048ed392b701e213e0bec20da5edb87c594dd2e44f82f80f308fa97c698d1577a51ff99e125f7453d4f2732342c51cfc473f13201f50ba07b03c03ac29ca0d51e87ec7d42e81ec0f3039f1d0c0fc9be9244b26e1291e20ba07b03cc0bbae9b34f227b23a1fd1fbc13444a47882e81ec0f301e623a1fb0ba07b03cc112c91291e107b4334321fc03ac12110c44431a7227b8356b707b03c03ac29c89ee0d48e87ec1ec0f3012912411023a1fc07b03cc1be9244b254f6031f2773f21f513c07fc073f11261211cf27c13c07f03ac0932110f07bc13d5de8b83d516e0f2073f139f113c0e7c44f03f3c4e7c73f039f1cfc2e12753707fc1fd951cf5374f827c07fc138fa97c6965113c932143617d23d078c0e7c44f039f113c0e7c44f0b8c830320c1dd9add6e13e307567f6544913e13c87f45f7083d523e9a44939f1cfc0c7cfcc4f01ff01261211cf27c13c07fc20f54256e0f4c88355775384f90781fbc04a04849ec8f49dc7ef04f2c53cb18744f223a17dc20da5ed12049c4851d84f01ff05772383d6260d49f01e1bd5bcd0d87f47ef07e6f1b3200781fcc0c801e07),
(600,0x8fb3d1e5924c84fd01e70baeb879848701e6121c079b07b68fb657634565f0f244992e44f84f01e705f48fa45abae1274b623a13ec19e512449c4f92d8fd05ec4f303e4e66edcbae8b33fa23c17bc079848701e6121c079848706b53fac24de9f1e6981e6117c1eda3ed95d2e52dd2d85ef09bba7e704922d0fe97e05ec2fb06bc94f255c91c9383d504471112c44471b8c830320c25cd8d56dd5e309bb7189734f84b923bc25cdadd3e12e70733623e9a121b4c5adc29f2bf9e4cc870125b4e4adc23e9a6334f283d52e5324f35d56794493f85889c1c04471111c5dd12d8fe0fd09ec4f01e703c95754b727b13c23d23bc17e0fe91d48f48ec8eb05f83f427b27923d23b23ac09444471112c6e4b753223b23ac20f54591c27ed36794493f8588591c21c97e01e53d88f48ec1e30227d9ae62a84471111c444b1bae77623b23ac1dd88ef08f76b45c451dd88ec8eb063359583d516e13d91cc8f48ec8eb09fb4def99e512483ffac44b1112c444b13fa77623d23c17b13cc2e77617b13cc1dd97e05ef06b45e0f5483317b13cc14ca7edef1363455cfabfd6e0f24847da68f1d111c44471112c6eba6cc8e82f81ff09b353807fc22cd5e01ff0a7e71ad179b3474),
(600,0xfcf4fdad1cf13f95eaf1fbae9b347327b23a1fb13ec1346eb8fe88e81ff05f607fc0fe84fb06363fa13ec1d61ad174d16335f65783f307fc151253fa3f35f807fc1af25bae9b323a07fc0fe84fb06363fa13ec1d6b53fa07fc23e9a617d5397b455ddb3d5dc8e9cd1cc87f7047873427707fc11e1cd09ec9df0afd4d3e1cd18cc9dc8e81ff068f473c4fe57abc7eebae12623a1fd1fbc04995e07f47ef01e5c04a5cd13e307c79b08b897b6e3e9a617cd57bc4ddf513fea64e5cbaeba2cc9f04f02f81ff08b33fa1fd13c0bec22cc9f04f02fb09fbaff7585f36f75537b68fb3d1e594f2c4fe1683d509204471111c444b1bae320114c04916dd5e12d84fb0a7e70e4adc23e97d25f1a634554111c55cd367944f24fcf1baeb8c830320c23cdadd3e12e44fb06985f3553463d20d52e44f8fd303203f423cc23d20d4fe84fb057345add3e12e4fd08f08eb06933205f83f4c1af253d8d55e04f84f12db073557813e13c4b6c0fd3187363547313ec0488fe84fb08b4635c0472dc24debf9e8765d5ccf6354f84b947313e13cc1a4584eebae320c0c8308f36354f84b9c1a617cd57bc4d13fea66edcbaeb8c8308b44b8c26ee9f9c4f84b94b80bec25f1a5f3634553),
(600,0x8745f83f4a729b34b9c1ff2a1121f5c51c936fa4844b11f5c52e0b4796491f5c4fcf11f5c47d719b347323a1fb13ec17d95e04f84f306f74f53dfed567944b2444b1112c444b1b95e12d84f307fb553d4f6782dbe897343f44b623a13e13803ac13c919bb484471111c444b1bae1e623a1fbc17cdfed57bc4c49c4452d88e84f81ef09bb6fa499e512c93fea64e5c111c44471112c4fcf1b84849f04f02fb01e10bec1ad1fe57634553ca8f1be9267946bfcf24be9d83d504471111c444b14f2c44471b84a60d48ec8eb0320c25cd8d56dd5e30725ce0d52e48ef08fa6981294f623b23ac27ee8f1d12223b1fcc1ed47f307335781fcc1c93761ad69f2bf9e5f34c7904508e84fb06334f283d77a51fed56fa499e5187c2c93f85883f3c4fcf13f3c6ebae9b323a1fb17d13ec04866cc7ec5f44fb01244f817d13ec079b06364f8c29f5d7b497b6e3e9a617cd54d18b33fa23c23a07fc2e1e6121c079848701e6121c079848706b5637c1ed1ad70aba869f1e6985d31263fa47323a13ec118b33fa53427b17dc2bfdd54c84fcd7e01ff06bc96eba2ccfe88f08e81ff05f54e5ed15776cfba2cddcc8f09dc4f303ded0fcd1e08e87ec5f7046e12612127713e13cc1d),
(330,0x111c44471111c6ebaeb8c830320c1cd57d95e04fb0a7e7175374b913e0bec17d25f1a123b4e4adc17ca1f166347fb55de946fa499e514f53cb247d713f3c47d711f5c47d71b8c830320c25cd3e12e48ef08fa698121b449ad1d8b70a7cafe79dd53d88ec8e84fb09fba3c757cd341cc0c8307355f657813ec29f9c7775ded1add2e42f81ff08fa97c698d13d4f7fb55be9267944b244471111c6ebae321c0c8706b45d8d1fed56784914f53cb3f3c47d711f5c47911cc8e84fb0321c0c8706b45d3d4f9b357753823a1f513ec25edb7fb5512c48ee111b847ee11eb843eec2e12612113e1f913cc0f123b8446e122b847ae10fbb07fb54b)
]
set_option maxRecDepth 4096 in
set_option maxHeartbeats 3000000 in
private theorem cert_ok_45_0 : (runCert 45 45 24 22 12 true noStub 200 ⟨0, 0, certBlks_45_0⟩ 0x100000000097 0xffffffffb20).isSome = true := rfl

private def certBlks_45_1 : List (Nat × Nat) := [
(600,0xeb0bae1e12f807f07e03fc123e3d20d5dd81f40fc0eb03f3351d13d8e2b25f824737110f136c444318b46b407903f03ac13da6f4e3f39fe357e091082b4234c52e4a57668dd08d31136c6eba3d20d4de40fc0fb06786fa48e4f4344409d713b4679457e092b73f887c59efd8e5010dc4ad312b4c4437110dc50740e7041dc0490fe88f01fc1fb08bb8fc610d0d5f573a4d9e1ae525b83ce284209cc4db124440bcc8cb13b4455edf1122f3c44489cf1111c4fcf1b84866cc4f84f02fb06347fb553c9be925b83c44715753f3359e512443f1110c6e321c19e124733cd32127307903ac097362f927c03e1380bec24e68f5c3211cfc04a47849cc4f41e40eb025ad9fed51cfc63d0decde0bcc4f41f41ec0fb04b6349e17374c53cb112912337813d07b07903ec0d5f8252ccfe21f167bf63940ad312b4c4c851ccdd48e80e707fb5511e61212f52f313c07b039c19d8fbae5f613c07bc28f58e50676a7e3e6ccdecde02f81f41ec0f80e70364e53e9c32107b07a039c044b1b8c8706347fb553c9132110f07b07ac18e503cc84bcc1ec1e80e705f6359e1ae52111c444b14f2c4798450de02f01f41eb06b94917fa350dcfe21f162727bb2a0f5de8edd41742ccd48),
(600,0x6f37756554f245ae4fd8a7fe14dd922785cdd314f2075c454b32b73f85a0f4edd47bf63940bcf13f3c4bcf12f3c4bcf19b35773792f32bc23c0bcc1573a4d9e1ae5234a41dc1077041dc1077041dc1077041dc1bd95dc8f01ff08f9a3e6d54d23cd284a4490fd0ed82f01fb08bb61ed0ee08ec4ec2f81f81eb0abf71ad08f04f04ec2e41f80fc0fb09bd6aebaebae41dc20cd5dc8f01ff0a3e6c485adc8f01fc1fb09fe6a0ccfe88f01fc1f80fb08fc61573a4cf97d34a4b8651d0e3f3c6e4744f6389d44db13f334ac89234c48d31baebae41dc07904fb083563613ec25e5d8fc607904fb06348368f96d573a4d9e1ae5246e4b547438d284209d44db124fe21f162f5236234232c5710f2b4c4bcf13f3c4bcf14f434a40bb4782dc044318f48357763f707ac11c8f8f48355773792f307ac17d8d284a4784440af08d84f41ff0ad9e1254784ee81fc1fb01e13ba07f07ec0784ee81fc1fb03202f507ec0c84bd4af30320c0c830129124c20cdbd95df081d5dbd95dc1ff05f53e3e68f9b55348a32010d2b423607ec0d37b7763b823b0be07e07ac2afdc10dc6ebae320c23d1bd95dc1ff0a3e6d55f573a4cf10dc53d25f4d292e19474384a47809ec9cc4f41e40),
(600,0x2b427c07d03ec0d12612107f07d4b227c0b9c1be9212453807f27c27523ac2eb8c8705384f827c27bc23e9a55312612127c27713c07fc0f12307f37827c03ec13d15d4d28c8473c2e706fa499e51244431112c6eba1d1fd08e85f45f308744f743a23a17d17cc19553321110c1ff9ae5244a872a722b417e17c17907d03ec0d1cfc4dcf11281211cf17c07d03ec1de551211cf17c07f07d03ec1ff9234ad8f1224f817d27c17cc04893e05f49f05f30321c22d21d08e85f45f3044e46d122b706b6abc7d52aebae1234f843a27c27bc0c8708f34f843a27cc1a128122c1fce1d67edd9bc6d54ca47966eb84989f05ec4f01ff06f75531271211cf17c13c07fc19e512b63cc844481e40db07fe6fa48dd4915cd15e00f80e82f81eb01cfc4de05f85e42f80fb0349ec8e89f02f80eb037525cd15e05f42e41d704fa3f628557517e67243a0be07d07a079c1973457807903e73617c0be07ac12ee6939a3d711cc0db18f43f917937b3782b413d07dc00db18f43f937b37937813dc0488fe4dec5f04f70321c04917d54e0dec4f706cfd8a779159d55b95ccfccad13463d10d8decde0ad04f41f707744749fe68d1cfc473f1112c6e321c04895dc5f44f709bc6cc870),
(600,0x7c5f50c8ee01f40fb01df03e03ac13d99e45d4935111f10d3f23b813c13607fc29f8f77607d7363b817c1360bec12edaf66abf389d71075c41d71075c59d15dcaf05f42f41d708f8551abf3857756742bc03f03ac09d7111f3b807d03ac2e49bc19d551dfc15d59e5be8946afce34484af05f41f40fc0eb07fe166edae5210f372c443f111f57807f07d03e03ac043f157567944d1df10d0bd07f07903ac2afce269f85d8f4fa2a8f5c473036236c40db1036c40db1bae321c04893e01fc0ff09bd68f7fe14c840db06b973a295dd3e45f02e40ff07f53f5a3e6d9cd54d2110c44431473c6e1e117d07e03fc048d1e50e81f80ff07756554f27fe6b948a14fc912b4c51cf1bae321c04917d4dec0ff0a3e6e3d15d8dec1f80ff09fe699d5de55453d0a14fc92d8d1cdc44431b87813ccfe41fc1f80ff06b9491c8f10dc53d12d8d2a9e85ea0389e17275c41d71075c41d71075c4c805e40ff0320c07805f70a3dabf70dd498f45b657717903fc28f89e9bb8dd49e59b8dda0e89e1755ad5ff9244e144404db13744cadcfe161cfc473f110fc6eb8c8708f457637807fc27f9a44f32110fc1ae52b91d4fda5f59553d0d2aeb84984849f09dc4f01ff03ca8f407f378),
(600,0xe521517bb28fe1683d3b750737110f2b4c4438ad311cdc4e7c7370110c6e39fc23d13dd2e01ff0877a3e6d34723e1d23d11d4af01fb03f24f497d35955ae5238a10f2b4c4ad31ba3d20d4ddc1fc0fb034c7cad02e41ff029bdcf1e611f3f323a03ac0dd59e5154e7c4341e40eb010dc4e7c43706b96fa48e7c4389d42f40eb067944a4f638e7cde44f04d81e40eb094910f136c44db1136c44984804d84f01ff09b31364b813c07fc23ed948f3201103b223a17d079c1110fc444315773f217b13c07fc0fa3e384a44889ecfdc1f81e704ba266f1b10ec4e7c4d81e7025ad92f9f544db1baeb8e46d1e0b708742bc17d07ec1fda3ea6f5a5533a1d1fd0af08e85f45f04db0679251110c6eb8c830320c04895d4af309bca3e6d95531e11102bc17d07ec1138c804d81e706fa25ff9ae523f62a9ca0d4ad05f85f05e41f40fb01291e02b417e17907e03ec04a4480ad05f85e41f80fb0110c6e4b843a17d07ec1ff9ae524f4295d5197d64ebaeb84a04805f01f40fb07795537fe4843cfcf144ec8ad8f275345110075c443f110fc447d5e01fc1f40f80eb010f3f3c513498743f317e17c17b13c07f075c05a7e3ddd50e85f80f8ee04db057773417d43223a079c04),
(600,0x984857e01fc0ff083a5ded05e81fc0ff08fa97c9bd698d15679453d8dd5be897fe48e2b6156e0f111c44471111c444b1b8790de02f01ff05f66b9493cd13cd289d713f3c49d71bae8b327c0bc07f03ec0c870321c1dd58d89f30aff763f184f827c0bc07fc25f27f9a5dbdd54ee4f357544f34a3211112360b9c0784444fd09f08d82e41ff03dbe9224448ad81e71644481d40db1111075036c40db1036c4c84fd08e85f70321c1ae4fd8a7fe6fa4899b337b37817e17d0bc03e036c09d4d3212b823a179c2e8b357727c23a17dc0c870321c0c870124b708b69fba7d75b8fa69fe1828dd495f34b23f34c4440db1375279655445275036c5dd95e01f45f82f82e40eb077657807d17e0be0b903ac01d4fd318b44750be0bc03ac22d12d05f42f308b44b427917d0bcc093f615fe1ae4a611036c5dd95e05f82f82e41e706fa261d8dd979bb484471111c44471112c44471573679469f8f245112373075c4d2ba4e4e5c111075c44481d71275c6eb9ed5ed11dcfd04f02fb07fe6fa4899b35f837817e1790be0bc03ec09d4d144471573373a7c4ebf916763caede0754f2c41d53cb1275472c53c81d71bae321c19d5de555f634c8445306793756fa258cd3c9ff9a),
(600,0xf81fb09fe69de5567773a4d8e11396e8d292f9f473236c57136c44db1136c44db1ba1ce0d45f44f84ec0ff01e117d13e03fc21ce6cc5f44fb087317d13ec26eeafdc8bb620e975b539077041dc04866ccaf09ef0125120c049adc22da7edd937afe78c8307bc77da58597cced9ce9355ff9ae5be9267944a3752451cdc4fcf1373c4dcf11cdc6e39ec0484af08f01fb07f797d65339ec19d53cd1634557d9238d289d44db1275136c4e78fd08d84d81e706fa48a2473713f3c4dcf1373c473718f477257537307ec18d25e555f648e34a275136c49d44db139d3f4236136079c1be922891cdc4fcf1373c60cddcc8f08d81f81f70bae39dc19d555f6493cd138d289d44db139d13607903ac04db139d13607dc17d9be9239d13603ac15d59e5134a24dccfd313bb627da2aff749d41eb127507ac49d7111e07d3b813b07f07ec0478ee04ec1fc1e70b8c73011f4b707fc23f18679444784ec1fc1f708f847554d6fa25cd57e0fe4ee04ec1fc0eb03765ca1cdc49d8ae939bb4aafcea7e70dcc2e712751360b9c4997c68fcc1d713f3075c4fcf11cdc6e1e023c07e03f03ec20cc8f01f80fc0fb08fb97d6531e013e07e03f03ec19d53cd1634779557d8dbae41cc04),
(600,0xc0b43937b17e17c17917707dc23f0d154d64f5810ac4dd85df1168f54e53e9c3b38bc3043c42b110f10ac63d20d4fe4fdcfc81fc1f3032010f10ac1de9fecb1245783f737607f07bc28f4ce69f9c2f3c52d0cd58559d941cfc4bd4dd1ce9310e3b32f5c4dc8ccce1763d1d0bd8ad0acc0db14b9696dca2785defd0baebaebaeb9077087447837913e07ec22ee3f1867555ce935b55f66b949138d289d44db126ebaebaeb8c830320c07904fb08bb8fc61673513e13bc23e26eeafdc1e147613e03fc18d28f9b13e13b07e03fc16d63ea6f67f9a67577955349138dbaebaeb907708748f413e07ec1dda2ed81234b847913e13b07ec1dd595535b549138484af08f01f81f7012712147613e07dc0480ad44f81f81f701202b513e07e07dc049c480ad44fb01225772b513ec28f9b6755533915778332b513e9b38f407dc26baebae320c1bd19d554d2461d0af0ad41f81f708bb3a6cd5d12dc8f04f84ec1f707a3f18baebae77477613e07e07dc18d935b54a9f51395e5d36ebaebae122b874aec23e19d5de555b59bb491abf38d4fa72ebaebae12913b07ec13e04f84ef05b64f813e13bc1b599d5de5573a4e3e919bd3a7f8d4b968abaebaebae39ec1fcdaddad84),
(600,0x112c63d20d4decbd41f41ec0fb034b1298353f907d17c178c0bd7183537b2f517c07d07b03ec0d2e3ce0d4deccd05f05e04e307fe4851cf177c473f112747337b17e17c07dc1036d124b704b24f33c58f483543237b07d07bc0fcc5dcb35ad111cfc473f1110c60d57dc5f85f01f7038db4492dc29f51aff3d5e4d15ad0be9d10cc6eb8c4ed124b706b84cf8f437b17907e07d03ec0fc8d83a161ce9c8bd45e82f41f81ef037277a2d1d12cce1cbc4438dd312f52f2c51dddea1f0b155c92ce0ed6635739522f0c3b31772b4c4ecc5df11e43781772bc0bcc0ecf13b3c6e320c04a44901fb08bb8fc61253444b1243b337b1770bc07ec20e85384e311e617a1380bcc056f347597d645dd7d94e4af02f01f40ff04b6a3d70ecf1b91dd4e8b97917974d112c444b1112c44a47842e81fb0321c0c8707768bb614cd283a38b159cd1ccdd1ce933b42b417ec4bedf544431112c51cf13211102f807bc1277744b112c51cf1bae8732bc17d17cc0c8306f3775655513c9ff92461ce9ca0d45f04e02e81ef04772c5baebae39fc26cd7d55dcde4af306d5512463ce0d4dec5f85f05e70163d20d45f97ccdecdd7097d653d0bc8d11010ac44431873a724392f717c13807b),
(600,0xe40f5dd82eb077577427c03d776277c0bcf133253a2c9aff754e00f5add1e8bd81fc0fb027c03d6b747a27707f03ec14e0fe9add1e81fc1ec0fb03322c997c68bcc4e71275139c6eb84804f01ef093963577a5113733322c9a3da7e70cd31baeb8490de0af02f82f307fb55de9436e57437230b31f3f42730be07fc0cd1be894726b94843c42b1274c442714b82d1e4953664cd31274c6e3212f807f07bc1be923322c931f11233507fc044b131f27707f03dc12d0c39f112109c1de8b259d942f6c6e1276b72b627707f03dc21e0cb95d8cc8b265f12e5a109c6eb8e7f05385374f827c07fc25f1a30939f109c1de8bbae320c14e10e4feb08fa97c69de8b24cd5fe18676515cd2c9137473a4cecc4db13b3136c6e49bc18d19e121e313b13807f03fc1bdd3d891232bc13b13607e03fc12cd9d9de946b67fb54b472372333385d8f5b72a037080dc0eccbd713b32f5c444b1b8c830634736493d4f9323ba3b337b2f50bc07e03fc0e10dc53cd2e25f59433372c53d21f166b67797fb54d4772c5334177c4cd05df11102f5c44431ba3ccdec5f05e44f40f707fe678491dcb334c51ccbd4f156d133472f1473332c442cbd714772e0e854b338730bd85e316844b1),
(600,0xc85f85f05e45d44f41f40fb034553593d620ca9c85f04f44e02e81ec0f70bae8732bc17d17c13d03dc1ff99e1214c804e01ef063573977a511b95d92e5a3722722ceccc109c44271109c6eb848d4e0ce0af09f09ef0635319e491e43352f92bc079c1ad9de9fecb55444e7c2e81e70baeb8e7f0320c04913e0af05f708fa69fe18519e5124c841e4af02eb06b67fb2d58745384394360794f9c2eb9bd94e13e0ae306794495380795772bcc1ad9fed58f92dbd93e19cd3e53d89ec5f42eb0766f1b391b4782dc0c802e81ef0391b4782dc0e7f0320c0c830321c1bd91e50eb0823e66f1b65fed577a5112ce7c1e7039f079c0e7c1e7039fc0e7f06755382bc27cc27edd644895dcaf09f05f70679466f1b5542f2261ce9c93d90e4ae09c85f3053593d61ae0c14448427132011213803ac0427132013803ac07944804e301e5120c079448308f46756362bcc1d64bc896f493d6153201120ba03ac18d5431ff854726b948bd312f4c63cd5d4bd8af04ec1fb087447a2f42bc17d13b07ec1187417d4f72bc13b07ec1ad8bedf9324759b38f42bc13b07bc1bf1af665458748f42bc17e13b13807ec11c94cdae5233327638dd1ce9339f10ac0e7c9dc9cb025dd1bccd),
(600,0x2f66953200ba07513dc0c802e81d44f701e10ba2bc27513dc0784af05f44f41d701e12bc17d13d075c0c801d70320075c1cd5877a50b15544c802e92d04f706f637817d4b413dc0c812d04f42eb08742bc13d0bc0bac2e5772bc17d13d0bcc158742bc53813d0bcc1de9444d2e6f0527a6ce7cae04f41ec0eb017e7c1e71375c6e4793756fa25ff852f864e7f0275c4e7f039fc0e7f057544d2c98739b32bc17d13b075c1ff85275c63cdcd84ec1ef08f373613b07bc1dd9cd82f01ef031cc18d98d51e308fc615d513492c4905f4ee04ec1d707fe168f6afdc8f45754b817e13b07d07903fc0be198f36f32bc17c13b13803fc2ebae49bc05f40ff08bb8fc6116782dffa6f058f45772bc17907d07b03fc18d15368f89e9b53339ae52baebaeb8e7f06755544913449c484af01f45f85f301212bc07d17e17d17cc04866ccaf01f45f85f70bae1225772bc17dc157fe484a60d45f85e41f708b8366f1b51114e7c1e41d40eb0249d7177583543a47a43617c03ec2ebae8742bc17d17cc1fd95523e99e513752454b9689d71bae8747342bc47a17d03ac19e51260ca9c85f85f05e45d41f40fb0345a3d539709d71baeba1ccaf0ae45f45f04f7049fe19e51260ca9),
(600,0x13a1360bb07903c03ac099733b85b343417e17d17c0bb07503cc058b7584401d71110075c44401d717766f627513803d03cc0443127b17c07903d03cc09ec0f40f3012411003cc1df516786fa48911017c07d03d03cc1de49d4d163e1ad9fed530baf23bfa8ffa980dc2037043a03e2f417c0be07b03cc0b161cd4dc1ed0dc4d82f81e41d7025cd9bd80f95e10dc9f02fb01cf075c51e90e85f02f81ec1d40f301cfc44a4bd85f01e40f3012957817c13c07903cc0f7fc244805f02f81f41ec0fb05b42753532c53bfaa037080dc1dd5ad10dc9ec5f05e41fc1e40ff02452fa7473f157843a03e43217c0be0bac1ff858735374b227c0be0ba079075c1be895b33b34a4e58d4ce54a3d70bd01d718740bc0ba07e0792bcc0bd311271210ba2bc079c21cc2e8af04ec1f81e703898740ba07e2bc1750bc07dc0d164c84ec2e81e66ce3d0af05f309a3d15dcde41e50d4af00ff08b24794352bc17c17903fc04850d4af05f01e40ff0bae320c18d5de94679461ccaf05f04ec2e81e70abf38b375245a3d709d71075c41d71b8e7f06757793526f0679375258e113852fb7c9d71baeba1ccaf05f44ec1f80ff0679466f4e24de05f4af04f42f42f01f702759fe3457f6),
(600,0x68593257807f03a5b343413a0bb03cc15e01fd6cd0d05f85f02ec0f3093257807f5b34340bb03c03ac043f1110c443cfcf13e1f0b57807f17e17803d03cc1bda0ecc67944937317e17c1790bc0bb07d03e03cc09d4d162dd69c1c1d2f01cbc443b110ec6eb90e85f00f40f308f87fb55110e17c17b07b03d03cc1dfcf6b830b11f10b17c1790bc07d03ec16d0fc8d4c737168ec04405f05e42f00f80f303f2359e0b3337fe48510e333075c4438ccf110ec443b117c07f07903d03cc23e1ad9fed530ee04ec2f41fc0f303337fe6786fa48510b275c4fcc5d4d2d3d89aeafce11010bc49d44db1275136c5dd5adc4d81ec1e40f40eb073607d07b03e03d03ac0443157567944ec8d30b258d50e8bd84d85f85f45f3043a07b17d17c17803dc04db177517c17807b07903dc2e9730bd07b03dc1df59e514f638b25cd85f45e04e00f40eb03b37fe48c110c44431b9dd45f04ec1ec0fb0678484405f04ec1f41ec0fb077d44e2c47c44042c5f05e41f40f80f70309d4d144401d4ee311100753b8c60ca3cd1e8be4bc84e01ec0f708328f32f217d17813807b03dc20ca3cc5e01ec1e40f40eb012011a8f307b07903dc12cd3d8e37524530b9b48c44042f15b88f45b3),
(600,0x12017c17903e03dc0c830320c1ad9563577a50c2d3c8fc911cfc44a04804405f05e40f80f70b849c5f01fc0f706b84d1c95d23ecf30be25f597fe4a037039fc0e7f039fc1ae13444a4780ddcdd41f80fb0644a51e01f81f40fb08bb8fc93d60c833a722f40bc07e07d07b03ec0cc8bbaebae39fc21d1dd13dd0e81fb06546366b84e9f513042cbd312d5e5d833a724321790bc07e07d03ec14ccccdff923f23a9ca0d50ccdc85f05e42f01f40f80f30a7243333217c17907d03e03d03cc0433112812110c17907d03ec18d541281cb0ba07d03e03dc21f0b12817907d03e03d03cc14ccfc8ecd26f6460ecc4f47fa589d4d1443f110fc443f1110c472ccd313cd30b275274c44409cf1110c6ebae11f57837903e03dc154d9e1be92110c55d59e5134fcf14b43733cc2c912011007f07d03d17cc21d10c82f01fc5f3012011007f17c03dc04804405f05e40f701201cb33417c07f03dc0f34c47503d43a2f817c17b07dc192cdcc1ef14be7cfcf13f3c44809ec5f01ec1e40f7012017c07f07b07903dc07801fc1ec1e703fa17b07f07bc11e0fe81ff0573679464f586f66f507f07903dc15de6f1b4cf30b73663557827b274079c1ff9be923752443cbd85e01d71),
(600,0xd8e2473f19f243a13c03d2f90ba07b03cc0bbae8b457727c17d17803dc19e51327ca2d00f4be42e81ec1e40f302dbd54e00f40f04f01fc1e70bae12727c13c07f03dc16d99e51300f67c8be49f04f01fc1e40f302ea5773c957753817807f0796f6c047c1e5bd8be42eb039f1780bac0e7c5e02e81e7024c43a6f65772fb2f92770bac152c9df147633b5a4d58e603bea26f1b110c44431110c6eb8c83012533b17d03dc21f166b65511108b48f427b03d03cc1ae1330b263d20d40f10c8fd09d04f01ff03cc8073ccd42eb05b35073f1112274c51e492f86473f11cfc444b11271202f60ba03dc13c96d9112710f2f913c07f03d03cc15d0f319e0b9bc27a6c4384db110e136c44a448ddd8ec81f80f3032010ec13d9be891291234393b63b203c03ac22ed86b6559e0b53333339ff92a7283537307b17c0bc07d03ec20ca9c8dcc1ec5f01f40f80f7039f1cfc0e7c72f039f1cbc1ae132e0d50e8ddcdd45f05ec0fb097d658d5430dcc2eb1579744a60d42e85f02f00fb0320c0c830320c0c830320c1de944cc2e1ce0d52e45f05e01ff0690e4fe85f01fc0f80f708fc60fa728354b237933417c0bc03ec1512983517c1790bc03ec04a60d45f02f02e80fb0128),
(600,0xc5a39f1cfc0e7c73f039f113c0e7f039fc15cd339f1cfc18d543cc2c73f139f113c09f1dd82ec0f7011db443ed1e0b709fb4ebfcf31dd00f49ec1fc1ec0f3053a2e9f5d8745336b743617d17813cc2ebae1e611fc0782d114b7087c59de944e5f0f1e613c0ba03d03cc13e0c5762e3e9a67946ebaeb8e7f0321c0c87012667543a27cc1d8fb660ed65543cc3200ba07b03cc0c802e81ec0f301e417b07f07b03cc0e7f0320c25ce2cccec5ef087c59fed577a50f30b2f6c4bdb112743617b0bb07fc049cedc5ec1fc1ec0f302e5f0f326f5a335c69c85ed0e42f42e81ec0f40f302e2ed82f4c4bd31b8e7f0321c0c8707f69bd6a0ed650c8306b65347fb2e1cc5f42f42ec1ef05358bb93d61530fc99e514f638910ec473f1b9bd95dd0e85f40f705b6454e0fdc5ec2ec1fc0f704723ce31bd90e8ec80f4be42e81ec0f302c438bd85e31684a44809ec1ec0f41e705774f953833527c0ba079c144f2336c5627c03d03c13c07f079c2eb9bd81fc1e40f40f306b830b03c53833527c13c07f079c144d4e11d80f5bd4be44f01ff067b8d5dcf2f4277c49df1277c44a4488edc1ec0f3053827c17b13c03cc15dcf63577a50b6f657747a2f417d03dc0fc96d99e51313),
(600,0x2f42b2c55ecb37333217607bc4f4be5ba7c9d4d16033080dc202f039f40bc073f1a723782f92f307d07b03e03d03cc22d29c8be4bcc1ec0f80f40f3039f30bc18d5467848da7243a2f92f40bd07b03d03cc12ccdca8f8e6c44042f153a3ff76b30b112273c49cf1273c49cf18f483507d33827c27b277c07910e8ce0be49cf077a7fb2d6c95635513112c444b18b48f40ba07b03e03d03cc2e1209b33792fb03e03dc1539f112c1de945b44cd6782cfd1be923073f11cfc4fcf139f113c2e39fc0498be49f04f3083b87c5933201cfc1bddfed53d8d5de941e511047a0ba07b03d03cc0fd1be9230b110273c44431110c63d20d4de09f00f80f3039f110c1be9263577a50bb93cd2d0bccf315d4d67944438ccf13332f4c4ecf1bae8f383543a0bd03cc1bddfed563577a512d0c4723cb3b32f2275c4fc8d4f638910ec443b13f3c443b110ec61ce6cd0e85f40f70320c04910e4fe85ec1ff0611c8f1291e210ec19d20ee1f167fb55338c2ce7c44c438cd42eb050438bd85e316aebaeb8e7c44f06355133cc12912443917b0ba07b03cc07945ec2e81ec0f40f30bae320c04910e4fe85ec1ff060494cec5ec1fc0f7087c59fed53ce7c44f063577a51330b2f6178),
(600,0x320c0c830320c0c8308f46f657713ec28f9b552444a4488ee41fb04b587c58e1e44b413e13b03cc23f181291241123782f42bb0bc03cc1473a4e0ce9c81f8dd42f01e80f00ef04b897d6444b112437b0bc07e03f03bc0c840ef0b8c87012912407ec22ee3f1854c8444b07bb513736493cf14b897d654cb14b587c5a0e8e4775ccc8b2f4178c4bd31baeb84a44ec1f80f308fa6755f7466f4e2d3e11ccde0af02f42f01f705b27bb51ce93b91e82ec1f81f41f00fc0f40ef09bd38bc93e0c552e67f9a11110ac4447187477407e07d07c03bc21d1dd01f81f41f00ef087477407e07d07c03bc21d1dd04f81f81f41f305324d244cb9dd1dd84f81f81f705f744cc94e8b4777765b80bb07e07d03c03bc12d56a728f47762b52b217a07e07d03bc11f692b517d17a07e07d03d03bc0428bd312d3da2ee3f187367762b52b217d17a0bc07e07d03bc13eaafdc1780bac52e67f9a395e5d3f628e7c0ef039f03b07cc0e7c0ec1f81f30baeb8e7b05f355328e7c0ef05f451138c12811f03b57647a1780bdc27f9ab84a44781f91e01f00fb093d326cd3d4af04ec0f80f40ef04782a3f18baebaebae39fc17d1eed46b84d8e29f5138c295e5d13907ac5c375c53de5f59),
(600,0xdc5dc4e42ec1f40fb08bc5c44b13b413e0bb07e07d03f03ec0ed02ec1f81f40fc0fb04730bb07e07d03fc14c9ae137b74913f22f28bb3a4f4c8fc6044443312f32f2c54e8b5797478cde0af00ff08748f42bc07e13907cc0c3211142b50bbc16375c61d23d01f8dd44e42ec1f30325f591264b32bc03f07d03dc2e1e61390bb07dc24f4c1e64b43762b507d03dc1246e1264b437b1390bb07dc24f4c3bb8a3f18bae8f433a13e0bb07e07d07c03f03dc0e314ede7b48f44730bb07e07dc0485ed42ec1f81f701217b50bb07e07dc15de3d1eccad41f709b387233a0bb07dc23d1ecc1f81f701e033a07ec19d555b538c491473c4cf178a2ccad69c93e4decaf04f81f70ac4952d0dec2ec4ef012547647313e13bc04952d04f82ec1f3047313e0bb07ec07945e81fb07b75b54a2ece3111291241158354b713bc0cf649b36344b85b237513b03dc25f598fc626c85e93c91c8de02f01f709b24f94720bb07d07c03dc23d12c82ec1f81f41f00f708f40bb07e07d03dc0784af01f80f705b2675552c97d1138c87417aa729b34f24723780bc07dc2a7bb51ce932f4c6ebae49bc04904f81f80ff08bb8fc615456d4e1e55393782f40bc03cc1eed4487904f8be40f30),
(600,0xd3149b113c2e320c25ce2cccecbe7087c59ce54574497d533b230f49b11310bc042f110bc526c42f0b87884f80ff08f45b613e03fc28f9b3849042d6dccecbe44fb0321f165531e311137813e13903cc0ed1448fcd7dd12e9ca0d4de0dd80f11e85e04f02f70a7283537837603c47a17813c0bdc04a183701122f3c44485e84f81f80fc0f30b8edc1f80fc0f305f54c4844485e81f80ff05b5491ccf38b6f43342f213e1390bb07cc13e0c12107e6b34b517813ec04884481f9acc4f80f308354b913e13903cc0ec93e0c2d7e0ff255f69b38f45374b517813e13cc22d4ef667959fe68430dd44e3111210cc6eba0ccfd81f80fc0f80f305f58fb3cea7283533a17b13907c03cc0ec9ae0c4b82c44442f15753f345397d6603701122f3c444b13f4c4fd31ba5ce0d40ff01e6c1eda5f59129124c1ed21de8f9b5444a5cd2dc1f80ff0678484a046044b083797c9bd9fe6844cee41f81f40fc0fb04b387c5945f54cfbaeba0d44f80fc0f80f306f4553678494d0fcd7dd18bb38b1e63733371390bb07dc2ebae12653537813e07d03cc144d19b337833a3730be07d03cc0f1e54b42f313903cc1edd9e122ccd31a726b73372f313907d03cc0b4f89fe6a6ccfd4decc),
(600,0x7e03dc11323e5bb87997e0be45e80f708bc311dd72ee1e517a03d2f9c1de8b5724727bb51ce93111c44471112c444711e12bc07e03f03bc04892e11e44f81fb053273a4d1e51c8af01f80ff07b78bb93d62e4f353483a8bc5ddd5544e30be192f4c449c4892d82e8af3087317d17a13b03fc078caf05dc4ec2e80ff02ce9324b613b0ba9b38f42bcc26561ce6ccaf05f44e41f00f702f2323d20d5dd80fd7e0cdc4fb0baeb8e73012517d03fc24de2ed8557debf9138cc8b53b7aebaeb8c8301255752bcc22ee4f581e557503dc20ea2f1755ce5eed438c2f847964448427112512003d47317d13ec107442705f72d4c99e513b673a4dbe89112109c444442711e217d13e0bb07a03cc2eb90770320c048ed1deb70afe7848c4fb08b69fba7d75873a4e1f0b8739b317d13e07a03dc0bca0ecc244a47882ec0f303210bbc0c80427077a87c2c96334f27bb50447133627a6c44712f827966e5324f32f75d544ed567fe6b948fd8a80dc04471112c6ebae1e113e0bb07e03fc17cd54d28748f447213e0bb07e07cc1ce5444e10c373334c4f3044842f1112c526c44f049b112c23ce0d52c8ee40ff05b63b93782f903fc28f9b87c592b8c844530736493d60e9738c),
(600,0x3dae0c534465ccfccee44ec2ec2e80ff06b587c5844b13f583a4775e3e53a3e38b27a6c444cd31274136c51e5be892f865ff922f4c4bd312f4c51e66ccbe4af00f701e12f42bc07ec23d0bd0af01fb08bb93d60e07e7765752bc17d0ba03dc1dbae391b4782dc18e1138bedfbaeb84a478b01e5c22ee4f586f644e7fb87c2d4ca0ed6b8794be45e82e80f40f302d9cd1ce2f1755ae13304244db1109136c44244db1136c6e1e127c17d07e03dc0c8701ddb449adc22ee4f586f658e1254f927c17d03dc16c8ed9312512027c17d13603dc2bf16ee08b457727c17d0bd0bb03dc23e93e1a32e320c0c8301245384f82bcc23e9a616c933b433277a7fb2ee4f33b42f75d5519e5126ebaebaeb87805f41fb047907ec1dda2ee4f587b517d07e03dc20ee1f169fa7fb55ae135f7afe44e30b109136c4953b784e71139c4bd313322c94fa70bd312f4c63c95dc5f40fcaf01f00ef0ba3c85f4ce8af01f81f00ff03a3d15dcce4bd0af01f3077a7bb50b8739b317d2bc13907cc1bd1ede4f5854cbaebae41dc21cc5f44f81fb08bb93d617cd544e31077041dc1077041dc107708739b317d13ec22ee4f5855138c41d4b407ec2eb9dd4ce8af00f70568f8e6f657717d13e),
(600,0x44cd313342f4c4fcf1334c4494480cd05f44f80fc0f7012530b17d13e03f03dc20ee1f1645ae0cbae320c22d0ee4cec0f7087c58f6b8739315c91d1de94112c4fd60e91dd74ce2cbd312f4c61cded4bd20d42f81ff0baeb848ed392b7077a5112e3ce0d4bd0ee41fc0ff03aebae41dc21cd6dcee41ff0a7eabf71444e2fc8568729b35f853217a1770be07fc178354b94b547a0be0bd07fc2eb849c4870127121c04870a7eabf71783777a516d66f4e8354b90be0bd07f03cc23e97dd12e5f1a63454f111c44471112c44471573457d4f2ced932f4c44a60d51e82e8ce81f301298350ba33a0bd07cc21ce0d4bd05f44f82f41f3044eb8c8445306b5384a048ced4ce82e81f3087c2e0ed61e547a0ba0bb07cc21ce9c82e82f42ef08733b417d0bd0bbc21cc5f42f7087333b17d0bdc165345f72d18bb39ede4f58baeb9cd45f44f82f7017d13e0bdc22ee4f585b717d13e0bd03dc21f165f7463e2afce2d4e5c544471112c6e41cc079448301e5120c1cd98d95e30a7d75c7b793d604955e05f44f80f7083b87c5955325f744b6b83b64cfd0c24444cd31111334c4cd0bd319736f433413b0bd0ba03fc0fcf157717d13e03f03dc126f063407f03fc22ee4f58574),
(600,0xed428bd09d313722b22e4f4c8bb6042c9df1277c49df110c275c4d30424bd09cf12caa3e4ba6d3d8e11210cc4ad84db1274136c444b1bae8f45754b827c07c03dc1ce5eed45b56b96fa493d8e10cc54d92d0f97d34c289cc9c84db14b82d1e5924fcf12f4c4fcf12f4c6ebae1291e033a17b07ec04a4ce85ec1fb08bb93d616c9fed573977a517d5ae133f3c54d17dd13ce30b3f3c4fcf13f3c61ce6cd4e04f85e00f701e612027713c03dc04984809dc4f84f00f70320c0494fe8be44fb093d615cdae1344f8b48f433a33b33617803dc21f16b87989dc4f00f40f307b68fb3d1e59baeb849447cbe44f80f701252f913e03dc20ee1f166b84d9e513eaf15edf2f5c51de2f1773977a50c2cbd312f4c4bd311202f433a13c07f03dc2eb849c4844f01ff03fa33a13c07fc24f585111272f413c07f03dc21f0b83b5849c4505dc4f01fc0f7083a8bc5cbd26ce3d0ce84f02ec1fc1f00f709aeb9077041dc1fcdad8ce81ff09bd6a0ed67f333a0bd0bb07fc22ee4f585f4abc5112fb7eeb8c8309738353fa0bdc181e4117c20ea2f1797333b0bd07c03dc21f167b677a51fecb8fb47964ce82f42ec1fc1f01ec1e40f708f8539a7eabf71bdd53cc4f6389111334c44),
(600,0xabf716d4e1122f42b2c444842b1bae1e12bc07e03fc18d1fed536e57437273930e7c44842b05f573a4d6d4e111334c4ed0dcd13dde9eed46782dae5228fcc9cb1275273c49d71275c6ebae8f483527c07f07c03ec04949f01fc1f305374f827c07f07cc1a8fc93d616c9bdd57bb51ce93b93cd5d513cc275c4fcccc8b28d111273c44489cf1111275c44471bae320114c18d1fed577a7bb5044715735f573a4cf111c55d4fccd2d16b9284444271112109c4444427157544d3f431be9241d1141c9c09d0bd09d7139f2b527527203bc0c7cad49d41fc0ef0b907705b5494d0dccb41d11410cc12d0bc8c3ca449d71275c4bd311e23760ba07b03cc0e7cdd82e80f3057544d2ca12511f2b55393b827307fc29f8f7b47337325f83b93b813e0be03bc1e275274272c54e4cabf709d49d312f4273c4bd09d3137230b275c6e57647a0bb07f07c03f03bc25f0f10c275c4d30424bd09cf12d2e4a9bd68fd0bd31275273c49d49cf1275c6e83537b2fa07b03fc1eed49738354782f703f03bc15d512c490ee8ae01fc0fc0ef05742f33d6d5ae522a3f0d275274c49d49d31ba3d0decde49f02ec0fb0347942f02ec2e705f47f8461cced09f02f42ec1ff03724b43dce5e),
(320,0x80cc203703342f4c444842cbcf134c2cfccacb13f32b2c4430bd3110c2f4c4fcf13f3c6e39fc23d15d8de4af01fb09fe691e0de4af01f80fb08fc93d617d19d513f234cbae1291e007e03ec17d59d8f361ccaf0ad82f41f81f00f70372311d1de9fecb5b255ce937bb50e80dc0444cd31111334c444b1111c526c44704783792bc07e03f03bc22ee3f24f58b93cd4d1cda2f176755513f25b538d30fccacb13f3c4bcf11cdc6e41dc21d0de44f81fb08bb8fc617cd141dc18d17d51ccf7fb55334cd31334c5074c2b01e530ac1dd9eddfe22ee4f588733ba13e07e07b03dc1ddcfd62f174d137230bcf1334c4dc8c4fa)
]
set_option maxRecDepth 4096 in
set_option maxHeartbeats 3000000 in
private theorem cert_ok_45_1 : (runCert 45 45 24 22 12 true noStub 200 ⟨0, 0, certBlks_45_1⟩ 0x100000000017 0xfffffffff20).isSome = true := rfl

private def certBlks_45_2 : List (Nat × Nat) := [
(600,0xcf1473c51cf18f437b37417907e07d03f03ec23d0dec5e41f81f40fc0fb012337b17d07e03fc0dec5f41f80ff07f797d655cdae138f437b37a17907d03f03ec13d1bd96460e8e3452788bc5cfccccb13f3c4dcf139f37317c0bec20d4fe4decdcc5f02fb08bc5c8e85f02f81f307f693b4f89fe6a0d4ddc5f02f81f00fb04758fb97d65de5536eb926f039fc049047c1ff0a7eabf720cd5dd3dc1fc0ff0a3e6e3ed91e307f03fc19cdbd60ea2f1755ae134723723852745b83d4d4acd2dcc1cfc443f1baeba1d23d07f07ec7eb0321c17d55dd4e07f3097b6cc56d124b708ba6571294b61fc1fb1fac26ee7f1c55244788fdcfc87e42f81ff06763e0f54112c478cfdc8f47e87e41ff0b8e7f08f44f74b83f707fc22e99320c19cdbd5fe5754c844487e41ff067683d5123ce46d1e0b708748f423d1fb1fa1f907fc15ccf4b245ce933f3c47954d10d88e87e81eb0bae3213f507fc1fd9573a4c4990d87ec1fc1eb05f48fa459d8f83d524ed2e5a112c53cb1b94cd3c9ae5245cdcfe162843f1bae1291211d023b1fc07d03ec17d92461ca6ccfc87e42f81fc1f40fb05b83e0f5be142b44f734eccec81df12b5578381dc0e315352b34764b7309c85c8763920bd86),
(600,0xfaafdc87343a43607e03fc25cc5f85ec1f80ff09734f843617b03f03ac09159d5dd9ad10d81f80ff0aff764ee6f5abaebae321c04893e01fc0ff09bd699cd56f54dff9283a149e174723725b83d4dcad4e275c49d7139f07903fc0e7c9d40ff08f48355754f743a07903fc193526f049bc126f049bc15d513498f457767343a07d07903fc19a3e6d338e7c5e40ff0baebae39fc1dd554d13a0d51e40fd0e8ddc5e7097d3591291df1bc17907ec0dd71b95dd3dd0e85f40ff0451e50e8ddc5e40ff097d368f8e666f1b49b079c126f049bc126f039fc1bd95dd3e45f709bca3e6dcd9cd05f41fb08f89fcabf7154d1bae8f48354f743a27b03fc04a477c9ef04f743a27bc23e2afdc9bca3e6d54d1e5938dd491449c4690e90d8ce08e82f70bae9736b443607e07903fc26f4e253e05a726b243633823a0bd07d075c27f8d93b689d71075c41d71075c4c845e40ff0321c048d6dc5f709fcabf70dd497f417d03f03ec23ea4ee6f5ab8dd49e5955bd91385321c0c870321c0c870321c0c8707365b7c23e27f2afdc551389166cddcc5f56e10dc9ef076ebaeb84a44849ef07344f927bc2afdc568f8e266f054766e9c89ed3e10dd0d88e82f70178699d0dd1383b591),
(600,0xf81ff09b34b81bb0be07fc23ed9544944486ec5ec2f81ff083d5134727fe6fa48dd492b6156e0f473036236c51cc0db19b34773f953937b2b407dc11cf1bae321c19d5de55453d0a8729b33f93730be07f07dc0ad8f166cc2f90d8decad08e81f7093b9fe69be0d1cfc473f1112c6e321c0c8708b457857717dc1c9bc6cc8706f37756554f245ae4fd8a7fe14dd92374c55c92ccfe1683d509e17110075c4e7cdd01e7039f110179c2eb84a07810d09ef04dff9239f110c19e51375245110c5bd9bd50d05f40eb09bc160ce9c9bd4dd05e41f40eb0344a477cdd15d45f00eb09f7868f9b075c6e4b843717907ec1ff8567773527b437075c1be899bb484409d71110c5cd8dd05f85f41f81f7035cd9cd50dc5f40eb06793752459fc463e2afdc77543a3b523a07e03f03ec1dd50e8ed48e81f80fc0fb0bae17d07e03fc13e05f40ff05b64f817d03fc1b5938fa462d09ec8e80ff05b56fa4a3cd5d50e90d00fc0eb047964dd4915fda4ee6f5a473236c49e1754e7f039fc0e7f0320c0c830320c0c8309b36754b843ac1d8fb6554dff922456f66f53f717c07f03ac28f9b1df23b07f07ec049047c5ec1fc1fb012411f17b07f07ec1cd45ec1ff09bb7fe6fa489169),
(600,0x353e12e50d90cc8ec8e80f80eb09734f84b943323b23a03ac12e4dd08ec8e85e41f40eb09fe35ff852b94a4eda110075c49d71baeb8780af06f05f707fe6b96fa499e51269ca0ca0d4adc5f85f05e45d41f40fb0345110c44431bae31fc0c7f06f6593e05f45f307f68fa93b6abf15679447810d0af09ef04727fe6b96fa48914dd1ce93294f602b4c4ad312b4c4c7cad02f81ff01219b34b80be07f07dc0e7c1eb01219b34b80be07fc13d25f4d2994f86b75764b90be07f03ec0ae5a55be9225fce6cd2c8ad86ec6e02f81ff01e11122b627c1bb0be07fc04844489f02f81fc1f40fb012127c0be07f03ec07849f02f81ff06b9499d93d0a365c8fdcde0ad89f06ec2f81ff04ba6c983d51fce6cc9dcdcc8f46ec2f81ff07f48f43f72b423d1bb07fc0c7c9dc8f46ec1ff0b84954e09f06ec1ff083d515cd331f1b807f03ec13d15d4d266cdcd09d48f46ec1ff09fca7e4fa70a3732b6c49e594b24473f1baeb8c8304f84b917c0bec27f9a83543a17c0be03ec25f597795537fe4843cfcf1461ca6ccdcc5f82f81fc1f40fb083d6f850d3f3c6eb84949f06ec5ec2f81ff06f75538733f327c1bb17c0be07fc19e5183d504948f46ec5ec2f81ff0b84944806ec2),
(600,0x8706f683b5956b873a4dfe0ed4a154d64f581f667944fd12dcc10d275077037c44349d41df1275c49d7139f27503fc1ad9ad13e09d40ff09bd9fe6a3d20d55d53dd0e80fc0fb0479656d13380e314764f71d8d4fd0c1cfc49d71b87809f02f81fc0fb083527c0be07f03ec22ea5f59634551c8f4f71d6ccecccdd2509d71baeb90730634556cd9d946b94843f157567944f275c4fd12dcc4f41f43b5289d46d02d41df15384ba6c5d4d5f8244431110c6ebaeb90730675556cdbe144914f434a49b1d0c126c74303212b727503ac13d0d2844b1112c44995d49f10e8adc0eb04f497d34a479649baebaeb8e46d122b705b255473a4d12a1ca9c8de86f0ad05f05e41f70344431112c6eb8c870321c1dd59556cd44f244a872a721bc4332b417c17907dc0d7fe4926c743049b113c0c8444f012257727c17dc1fd15dd3e45f70321c0c8707764f927cc29f5d5844d5dd3e49f05f705544e6f1b57853943717d17cc27f13e9c44c8474307fe6fa48a112c6ebae321c0c87067543a27cc27edd9bc6d5516d1ce9332143307ac1ff9be92291e59375245baebae8b44361bc17d17cc23e99e51289169c89ec5f13e10d90d08e81eb04e6cd0dd0d8ad08e86e01f41d709fe),
(600,0x321c04a048707f4773c2bf5f9fb7554e1cd6e14e13c89f30526f1bbae321c0c870128577c22d15df0a7889d9bc6dfd95524ed3e1abae97357527c1bb17cc23cd5d49f06ef01285771bbc049d6e30127c04a30b6db6faeaa29ce7964eda87574c56dc1adaaf1f6c4955d49f06ef0a746fc9a35544f48ba647160ed6baebae7755782bc1fa17cc079448307757765782bcc1d11a5785775382bcc1b1255785752bcc1bca2e996926f08f35752bc17cc22e996b6abc7d5939507156dd3e9c3b5282d710b5c40e31bae321c0c870321c1fd15dd3e707e6f1b59dd47f45f308b69fb74c4ed126b705b48ba65fcc9ec7e85f30a39afc5bb8156b873a4ced4a1c553593d6126f049bc126f049bc126f039fc20cd5dd3e49f05f70a3e6dcd9cd05f41fb09399fcabf7155133851284363381bc0bdc1bd90d8ce06f05f42f70163ea4eda4f2c53cb1321113c1cd96dcee0ce45f70abf721cd0d85f40ff093b4f89bd68e15bda0ed639fc0e7f039fc0e7f039fc04895dcaf09f05f709bc6d5513144a1dd9add0d85e308fa93b693cb1bae321c0c8707f693b69550c8444f06b84c56f683b5aeb8af11e89f05f45f309395055b79fc4fa70ed4a0b5c49db1bae8732bc17d17cc0c),
(600,0xc20da5edb5849d4dc7ec6e81ff08fa93b6a3d1fc89ec7ec6ef0638abcafd7d346e39fc0e7f0320c048ed1e0b70aff75fe21e985849d4dc6e81ff08fa7f693b69139fc23d10e49f06ec1ff087a616c91cd36f7544809f09dc6f06ec1ff06355b7a7e4fa719d94bae39fc0e7f0674598d154ce7c44b05b3676504955e14e47e86e81ff05b7a7e4fa711c9ae5be921c5d8f3b5280e31038c40e318b48f403833927c27bc2eb8e7f039fc04999d55e07f70764e5c562e878f48354f743a27b03f038c0e654e13e4ce49f09ec1fb06f633927b1fd1fa07ec126f06f65773391fdc1bd8ce47f708759fb762e993b85479bc6eeb8c8701235b727b1fdc2afdc12353827b1fd03fc28f9b38757267483b5946b84c5baebae39fc0e7f039fc23d1bd87f708759fb75b8ba6555131ce7f039fc0e7f039fc0e7f039fc04a048f0123c2af2bf5f8759fb762e995544c71276752bcc1bd93e49ef06f64f927bc1bd93e49ef0321c0c8706754f9c27edd660d5bd93e49ef08155074e0d47f5bd59cc9f307c485fd0af1dd94e07eb08a6f1b145e31178c45e31b879448309b35775382bcc1b1275752bc17cc22e99163d13e0af09ec7eb01784dfd9550793b693cb14f2c4c8444f0bae),
(600,0x7f8616c9551344739f113c0e7c44f039f113c0c8044f0bae320c0c870121b4782dc2bf205955048c44d0e708b69fb4e9f5d7f86111eebaeb848844d5dcaf09f05f705544d18744f943917dc049c48444caf301211132bc17dc049c48444caf30b8484af305b8577c20d965048444caf309fb4e9f5d611560d5bd5bccae09f07f707eebae39fc0e7f07754391fdc22da7edd616c9551347b9479bc6c5baebaeb849c4805f308f443927bc14e10e49ef09bc6d85b25544c7154cd3e07ec5f5adf08fa462d14cc9ec5f29c91e8af30aeebae11f27c1fd17d17cc23e98e111c55767e4edabaebae2bc47a27c17d17cc24e58d549fc447156dd3e9c39f1d0c0c8074303204334321fcc0c8074303201d0c07850ccaf301291e0112c27ed31e11d02bcc13ca9f51a3c7585477fe144a47807f10d46f05fb05b74fa71ae5be92112c444b1baeb8c870321c0c8706754f9c27edd6d86f643927bc2bf201184f82bc27bc24eda9b38f42bc27b1bbc1bf267f343927b1bb17cc2af2bf5f55473a4c4a448d0d52e07f301291234b84b21fcc1ce937fe6b96fa490cf14f47375a2e87151e591cfc4fcf1bae8f48351fb1ba07fc0c830320c23d18d96e10e70761e989b35381ba07f),
(600,0xfdc8f34f807f03fc20de4ee6f5a6f55b65381bb07f03fc26f28f9b3875726745aeba3d10e49f06ec1ff012527c1bb07fc22ea3ed95b26f75477353b687a6144cf140e31038c40e311251200381bb0be07fc049c7800e01ff087373507f03fc22de9f9c6b74f84b90be07fc0ed64eda5a6cd2e07e86ec2f81ff05b48fb66e5743b687a6133dff85112c444b1112c6e1251201bb0be07fc23d10e46ec1ff073587a6131251201121bb0be07fc18d159b34b84b21bb1ba0be07fc23ed93c77fe156ccecd46fa480e10cb1038432c40e3149b113c126c44f049bc0e7f01e01fd17dc27f2afdc1215b61fd17d03fc26f28f9b595e0e1c7ed3e13c89f06f05f42f708fa93b6aeb8e7f01e5c04a58d90e70763e9fda4eda5774391fd1bb17dc25ee6f1b5b25477353b6613bae1209b31bc1bb17dc0c8308734b943917dc24eda7356151d6cd3c8ecdff9be925051cfc473f13f3c4e7c73f039f1cfc0e7c73f012243927c27bc29f6bfdd87a616b84949f06e81ff05374f827c07fc18cd64c49d4dc6e81ff07f64f3563ea4eda5384763f327c1bb1ba07fc25ee6f1b47a4373f327c17c07fc24e58d67f29f9c507152c8ec8f67946ebaebae39fc0c8309b35382bc27bc25edb),
(600,0xd1745cd4fd23f181298353f23760bc03ec22ea5f59779556cdbe144f73473715335783877fe14cdd20b6036c42d80db10b6036c42db1391b4782dc0e46d1e0b7039fc23ce0d55d47f45f308ba651d8c1eeba1ce6ccaf07e85f705772bc1fa17dc25ee6f1b7f844733562eb8e7f06f65f75771fdc26f1b6358bc3076734735eeb93e0af07e85f45f308fa5f34477f693b338685bae39fc23d20d4fe4fdc1ff08bc5c49d4dc1fc1f307f687893b698d4c1d1cd9d85d8f5b255473a4c73f1110c444b1bae8739b32bc1fa17dc21ce6ccaf07e85f70320c0c870123479c28e6bf208ba64784af30675a3ca7d7585d5dcaf07e85f7063497b9bc6d5e12d8af07e85f45f306359fc7155b3513c911dff8fd856b9337480dc0db1037036c40dc0db110fc4e7c45306354b730e7c4500df07793f6157d95e0de4af00dc0db09396355b79fc726cc1f0de4af0adc2f00db07f693b4b99fe699d556f85114f41f434ed4a038c40e31038c40e3112512003827c1bb0be07fc2eb8e7f012411f07fc29faafdc4f84f707f03fc24ee6f5a54e12527c1bb0be07f038c22e878fb66eb9bd54e06ec1fc0ff05384f71bb07f03fc23ed9a3e3875779bc6eeb8e7f07f373507fc22de9faa),
(600,0xfaafdc83b5878c1fc0ff07f983a8bc5c4993dc5e81fc0ff05b48ba8fb653635311c8dc95e0e50f1c43b11cfc443b15774f717d4f90bb07c03f03dc14e0fdc5ec2ec1fc0fc0f705f54723d338c0b6038c40e31038c40e31b926f05384f707f03fc23ed96f553807f03fc19d20ed639bd85ec2f81ff05b28773b8558d545f54cc1cfc4eca5eccd913c71cfc473f1baebae7f483517b0be07fc16ca1dd5635517d533d1d8c1cefa810dc4dcf1baeb95dd3e45f41f41f00fc0f705535b644fca8f8e302d80e314f71d4e0d9bc6c512848cc02d81dc0e311c73f11cfc4dec2f8dd06e05e41f7034712811a07d3380bb0b607cc0c43a17d37217a17807e03f038c0e1fba721795f24394353bb1ba178c18144385e310b6038c473f110ec55e0e9f267207f3383350bb07c038c11d8c14737e9c4345e31077038c41dc0e31038c44a06e05e42ec1f41f3010cc55e0e63c9fe353e0c14747a8c4381df110d178c44381df110cc53e11d8c1c55767c2db10b6c42db107c9b34360be0bc07f07dc2e9b31f91ba0be07f07dc23e919b34361f60be0bc07f07d07cc0c1cf9fe35bf051cf178077c538373bd9a4eda80dc203701cfc443f110fc44a078043cdd80fb0b8c830320c1a),
(600,0xc51d8c5f824c1f14f79fe347d42db13742724b92875766843f110fc47987ed4e47e81ef032110f07bc19d8f2871e61212f32361f407d07bc0d3211102f507b07a077c133212731f207b07903ac17e092f30b9c443c1df11f5c4dd12e4a1e2d23d07d54e49f01e40f80eb02b25f8255d9a374232c41df14f2c4dd0a4f2c4dccac97e091d2ccfe21f1683d33577a3b7505d0b6392203300b6077038c4780dc073f110ec443b110ec507043b08f48354f747543a03fc0e7f012411f07fc29faafdc4728fb3d95544ce39f10c17907dc0e7cdcc6f05e41f7039f17907d03fc0e7c5e41f40ff041cc20d50e85f40ff07f797d64e7f06757795544cfc8e44d473332c473f1473c4dcf18353f937b3730be07dc1de553cd1e34f307f03fc0498430dec5e41f40ff0351d20e8e522f174f23b2c4433110cc4433132111410cc19d5de555114f4360ed610ec4dcf112637b1790bb07d03fc22ecfc8e8fc354d64f58302d81dc0e310b6077038c42d81df10b6c6e39f114c0e7c453073587a8fc61139f114c18d51d8c1e60bb1f91ba0bec11d62ea3ee5f5977936e41cc20d53dc2f81ff08ba8fb661ce0d42f81ff06737f98bc5d8d4c5b24733774d5bae41cc0c8701e107fc29),
(600,0xc91347a7e2b63c51cf077c4ae939397073c41f12751f2c443f187227c0be07f07d03e03ac043f157567944787227c2750be07f03e03ac19d87c8a3c73f12b41f74cd1cfc444b1bae1244f817b0be07fc1bdd54c4912e52c85ec2f81ff06fa48f32111a1cfc19e511cc8441c1e81e40eb03f629fd1dcc7f54e50d85f01e40db0abc4be7cdd455f82441cdd314f2075c41df14f2c4dd0a1074f2c4dd491c54b33f85a0f4cd4edd410f2b4c444042b13342f3c4cd313f3c52c9137228f307d42db11f5c6eb84a4490be4be07f01f3073a4d2334c53d4f321d23d0af0fc8bdc7ec7e81eb033644a10fc4cd3147630ad13dcd1c4340e31b8784be0bd41fc1f80ff03c43714f4347d713745781ca038c52ccdc8accc4743844042b10b6077c444311291231fc43407cc20ed1d8c737374287374233038c51d0e3f887c5aebaebae320c0c8301e007fc29faafdc65bdd54d6e0f38c1f5038c478b2a7227b0382f827423b03cc1be921100b6c443cfcc2db13ced19e51110c6e12983527b23b07d03cc1be92110c55d59e51323d20d49ec1f40fc0f00eb033247438fcc7ccd2b25f824c2312341f51f2c4ccc7d47cb147630c1f14f734757b7cc2311f50b6c48d07d713331f5),
(600,0x40ec82db1110c44431b907306b84d2cce304400e313361c43cfcc2db13b23c5679442d89df149b17827707e079c09dc2db110ec6eb926f04f707f03fc22ea3ed96b84cf476328f95e0e1e6f054ba6c4400e31110038c4ccc2db1baeb8c8701245b717dc23e2afdc55bd91380e314761cc8444303b37fe6fa499d1ae1383b3053f8584349d41df1275274c49d714b33f2389d00e314764f71cc175344408cc0db1110233c44431bae39fc0e7f01225772bc17dc26f28f9b5a1d0af05f41fb07f68fa9bd69ce9367946e320c1ce931e211027917d03fc115b57fe6b96fa48ebae39fc0c8706f683b59ae1ce9367944c842ec1e81e707fe6b96fa48eccc14c7c8cc2e41fc1e81e706f75b81763d510d275c47209d49d31313d05d4d1f2297e091cfc473f11cfc4dd0a1cad31077c4e46d122b7037428732111023617cc21ce9c87f07e85f01df0873a724321fc1fa17cc0dd0a1dff92a724f81fa53443623a17c0b903ec1a1cfc473f1bae1281211f917c07d03ec1de554448443c5f01fc1f40fb05f67fe493dcd1cad8f1443c7d311f4c47d3157843a23617d0b9c15e08d87ec7e85f42e701e6edff924443f110fc55e05f85f01fc1f40fb05781f917c07f07d03ec12),
(600,0xe05f3073a4dde946b948b3741cfd8a140d90ccdd31036433077c40d94c81df1334077c4cd01df11294341fc17cc1cdcdd1ae4fd8a154cd287c2c783b58cd01df1334077c442b1baebae8f42bc1fc03cc19cdbd1573a4dae522cdd073f628553593d60ad07e45f81ef17c42c0e3110c038c442cbd40e312e0e854b32b338c2b180cc04431ba7c8dec5f05e42ec1f40f707367fe6b9493d0d3b33f628bdc51f6462f0c2785c4408cf10b6077038c47baebaebae39fc17cd9d5de555b46b84d138d30ad08cf1282d81dc0e311c7d10c8ccf11f4432c4ad31077c6e8732bc1fc1fa17cc21ccaf07f05f306738bc5e1ce9c87f05f01f3067483b59ce93374287bae3210bbc19d57d9de4d293c87d910b6c53e0ae5a304431110c4484440af01f81f40ff05f6779356d5ae4a3331f83957fe4850773f2036c4ad0cd02db1373334c4cd01df14761cad8530438ccc0e00db1372396e0f274038c49d00e311e00be03827bc07800fc9ec9d308f483527b2741fa038c07321ce0d48ec0e29c90e81ff0aeebaeb9073012611f07f03fc25de3ed954f38c8357f30be27b1fa038c2bf474be7c0e31038c53e12e45ec2f82f41ff06b74f84b917b0be07f038c077fe48f338693144),
(600,0x73a4cbcdbe897fe491d8753593d604242db14f84b968eccc3f6284a0480c2c5f00fb01204330be17c0b603ec02db10b6c44a04805f02d80fb05b35128b433417c0be03e03cc11ccf2c712912210f03c83553917c03ec24a7253903c3751fa17c17b03ec25f59a723f203c43943517c07d03e03dc23f180b607bc52f9f3b33b22f2038c4e80cc2037012712033943217c07d07bc0cd3139f112c21d10e8be05f02f81ef097d6544733e9c90e50d4bcc5f01f41ef08fc93d60ec9ae0c2d6d07dd31cc0ba077c55e5d3b32b2c4eccacb1baeb8c8074306355123049c4294e4af05f02f00f302e4c8bd0af0ad42f01f80ff033338acf14be2fb7cacf12f64b99fe699d5de55453d07d0fd8a27534530ac603701cec473f11cec55e0e2cdd0a1cecc1dc5dc0db1112177038036c6037010fc6eb9416d1e0b4442dc18d1cd923dad91dcb4f73b81cecc5df14f41f43f629de4d5453b42b41f917e07bc5f8cac0cd01df1112c444b1334c53d4f2cdd0a1ccd01df1334c4cd3183537b37617c0ba07d03ec0cd3183537b33417c0be07d03ec1de943cd1c4481df13f56b84cb11210ac444b1873a728352f617c0ba07ac21ce9c8be07f05f01eb0873a723392f817cc0c84448b),
(600,0x173038c40e31320113c21ce9ca0d53c8eec2f703a6cd6e13d91e80e309fba7d7449047d1e85f40e30638abcafd7d9e4912912443947a1fa07b03cc0ed09cdde8b5134472f4c4bd311291df11327b276079c1bd90e89d82e81ec0f30b9bd94e01ec0f3077a51bd85f41ec0f30534636399e518f92d3245cc0e3187447a4762b81fa17d038c21d11e91d8ae05f40e302f3679265ed11c5cf1173c45cf1baeb8c8044f06b67fb563e5de8b679261d14e13c91e90e47f42e81e7097b1d44d13bea26f1b2f4c45cc0e311d6dd3e9c1734323b3c45cd2cb1baeb849d4e4af07e85f30320c1bd1cd5877a50b1c7890d4af09e45f45cf06fa253c91110c444311e25752bc27603fc0788af09e49d85f40ff044b6fa254cc7e0e173432c54cdcdced5655ff9ae52112109c444318f383543a17c0ba07b07a03cc2e3212f817cc16cdde944f27fe48b49b1d0109c19e494444b1baeb8e7f039fc0e7f08356751fdc27edd9bc6e2e9955473a4e1d23d0af07f07e81eb07fe6fa489873a728351fa17c0ba07b07ac09ccb8f35b84f21fa17e17c03cc13cb1321112c1ff9be922f325cde0ed64761c4404271109c61ce9c87f07e85f02ec1eb0bae8f42bc1fc1fac0c87067483b595),
(600,0xc20ee1f165133ce30b7f48f45750bb03f27b0ba07fc1d335276c582f4c4bd31bae1e217d07b03f03cc18d8e2ce7c44c2eb06355133073f11cfc4fcf139f1cfc18d5de9430b3b23d9e5124438bd85e31687d42d80e310b6038c40e31038c40e3141c038c04909f02f81fc0e308ba8fb647849f02f81fc0e3067483b598d546b84cc1cfc4ec8cd99e513cbcc91cbd09df12f4277c55dd4e13dc1fc0fcbe42ec0f7053803f4f927b2770bb07903dc1bd82f82e81ec1e40f40f309730ba07b07903f03cc14e13dc1fc0fc0f304725773d8d8e8f92c96b84cc1f50b6038c49dc2db110ec6ebae49bc14e13dc1fc0ff08fb65bd54e01fc0ff067483b5946366b84cf476315e0e2f32472770b6c473f11cfc49df1277c49df139f1cfc18d5de948f96b84d6d99e513091f50b6c49cc72cefa89bc6c4485ccfcb11122740b6c44431112c6e3201d0c18d5de944f267945be89112c49cd1d871f5c51c95d09d0f2cc10ec443b1110c6eb8c8308b34b807f03fc23ed91e207f03fc19d21f166b6558d934723cb6fa244385cf15781d4ccccce7fe48bd312f4c4e7c44c9d81e708b2a726b727b27607b07903cc2e39f113c19e5139f113c11d18d8e77a50b4c9173038c45cc0e31),
(377,0x2427010f1f3c4cd07cf1476304487d42db13774c73f11cfc4e7c7d42e81e40f00eb03201f50ba07903ac10cc7d714f2c6e320c1de946f74f53cc8074303f26fa499e5187c59fed51f5c55d92e5a2c9112109c4cd07d71bae1e233827c2770bb07fc18d59d944d2d0bc893d1d8c10fc443f110fc4e7c1e40eb039f03ac07984807ec1ef04b2459da9f8f93963577a50b24cd09cb1476316dd3e9c374287d4ecc2db11f53b30b6c473b13b3c4443153467944ecf14724f53cb33328910d3b32b41f30b6c4d57838710ec443b11cfc4bd31bae39f113c18d5de944d1c8f38c2ce7c44f039f113c0e7c44f039f113c25ce0d45ec1ec0fc0f3097383517b07b03f03cc0e7f0320c0c83012443ac29faafdc8fb65fed59738b317b07b03f)
]
set_option maxRecDepth 4096 in
set_option maxHeartbeats 3000000 in
private theorem cert_ok_45_2 : (runCert 45 45 24 22 12 true noStub 200 ⟨0, 0, certBlks_45_2⟩ 0x100000010007 0xfffbffeffe0).isSome = true := rfl

private def certBlks_45_3 : List (Nat × Nat) := [
(600,0xb92d11d8c246c95e0738fcc9d311120b6c444b13f3c6e321c0c8706b45d8d154f27fe4918f433a27c17807f07c03dc12d11d8c0b6c55dd2e9b2473f3037c444b13f3c6e321c0c8706b45d8d154f27fe6fa491334247c863f3c42db13f3c6eb907303fa33a1fdc0476d126b709fbaff7585f633a27c07fc22f176f755ae134763091cfcc6d311f2184449d311120b6c52e52d91c8fd01ff03346fa2471121051bd1bc1ba07f03ac0cdc69bb7fe4a4e69f9c112105079c44481e71112c65c89f09dc5e02f81fc1f00f704b4251d873f3c49d07c92dc631eda3ed983d3b750cd05cb1334c40df1bae39ec1ad55d82fb08fa9fe6a2d11e0fe82f80fb093d626cd7e0dec2f80f80f708bc5d5322ccdec6f42f82f00fb07fe3374a0f5be141aebae1219b31fb0be03ec18d1583d517d9ff921b23361c2db1105037c46a7d579aff742db1105037c465758fb97d651112c444b1bae1219b333a0be07dc0fe8ce82f81f708fc93d626ccdecce82f81f40f708bc5dde5583d6f851ae12dcc191cc7dd31cd038c4dcf11cdc47808f01f80fc0fb049bc1ecc1f80ff08fa9bd9fe693cd183323c07e03f03ec11d63ee5f59634779557d9ff921f218cc94dce275356e0ad8f2f4205),
(600,0x352dcc18aede4731b3236c571b3c46cf11b3c44953e40f49f05f41eb01254f903d27c17d07ac22d23d00f55dc9f01eb04f95394f627cc048d3d89f3033373a2a7ee9f5d846bae1244f827c17dc0c870321c0492dc22da7ee9f5d6dfe1873a2868fa338696c97cd54d1111037c44480df1037c6e321c0c870321c22d17d95e05f709fc7185c687323b17d07c03dc06dcc321114037c18cd6553c916b929ff9be92111c44471baeb926f07364f627cc1bd24f585b25f39fa569f1ae13452dcc18aede112c444b1112c4ccdeeca191e59375242d81df11120b6c42db10b6c449cde08ec2f02d81f70b8c8701e6121c04a15dc8ef08b86e5f5930c870675336458cd6779557d9ff9ae524f735eeca1121070b6c4dd491b21e0f4edd43f3274172c4fcc9d313f3037c4fcf18738353f31bd0bd07fc0784fcc6f41ff01224f81bd07fc2e321c1dd5dd86f707554f81bd07fc15cd38fa466f5a83a5d3e0ee06f05e81ff09bba7eabf72eba2cd2e08f01fc0ff04f84b823c07f03fc26f5a5f35538fb479663cd2dc5e82f41fc1e40ff08bb4f687a61ff9be923342460b6c6ebae87383523c0bd07f03fc07848f01fc0ff01224f823c07f03fc26f5a83a5d8d937fe6fa499e51),
(600,0xe40ff058e41dc0ecdce8a3210bb07ac1edceda4f58327ee9f5d5f35536fa499e511070b6038c47375240e05e02e41d71682d41d40df10b5075037c42d41d40df1075037c4c806e45e40fc0df041c037c2e320c07805f709fcabf712321c20ed2dcc7b958dd498335774f91b917d07503f037c28f9b075c5ecd3e05f40fc0f80eb05b54a3e8ce26f5abae83523c03f03ec25ce0d40ff06b57b959bd128fc348f02f42f02ec1f80ff093d4b7322eddd89d98381d71ba2cd5dcaf06f42f30320c0c8301242bcc29f2af5e8fc60c8706348366d677935077041dc0c8301e12bcc29f2af5e1232bc1bdc22da7ee9f5d6163756fa25ae523333b573a282d40df1375279657cd54d11f2188cc1d71075c41d71075c41d71075c50741d70321075c1bd9ee60ed673673417d0bb07e075c23e27f2afdcb8dd49e594f723c0bc0bb07e03fc26e22eddd89da4f585f355ae1344e301d713333b52861050b6075038c474be7c6cf11b3c46cf11b3c4c846e02f01e80fb03211b807a03dc1ae0c5b267577955344d111037c44440df1112037c40df1b8c84cd88ec0f7030c8706f8337199d5de554f244d6b929ff92111c44471baebae7f457803dc16c99d67e9de55a7c6b84d16f8),
(600,0x4cc844445e81ff0679461cd6dd4e45e81fc1e70a7eabf71ad5ee56bae8f38351b90bd07f03fc17d14679462ed3da1e983844b1b8c8045301e01141bdc27f29f9c125b4e4adc23e97d1a1e01141bd1bcc28f29f6bfdd513cd9e516343b854f18bcc71121730b5c44445cc2d71111173c6eb84866ccaf06f05f701219b32bc1bc17dc0c8301e12bcc28f29f5d8b35782bc17dc21da7f1c6171211149b32bc1bc17dc18cd67bb5078b29b32bc1bc17d03c03bc17dc7ccb1e203c2bc1bd17dc1077041dc0c830321c04944830afc824deaf5e1e12bc1bdc28f29f5d6162f31d7cd4c9ce931a5ca1c8af09d85f45dc0fc0ef05b51b51f839567945ae4fd8a1121090b6c44484271111109c4bd3112512010917d03f03d03bc0a41c111109c18d938b447233a17d03f03d03cc0ad60ed6b93cd4d20e8bde2f17559e51bae1291234b81fc07c03bc18d9ce935b528bcd1d95e072f4038c53e26f4ae5a38fd06dcc7fe6fa48dd49233c48cf1233c48cf1233c62d21d02ec8f08ec2f303202b523c0bcc0c842ec0f703b331ce8a6f65774f933623c07e07ac18d1b6757795535f6491342d81dc0e311c8cf1233c48cf1233c4c842ec9d88f01eb041d27607ac2e41cc04816e0e),
(600,0xcf18f383507f2760bd03f03cc2eba1ce0d45f42f40ff01e217d03fc1ad61f165538f38353f30bd07f03f03cc0f3f4c53d9844e1122f4c4c80444fd00f301298353bb0bd03cc04a444a0d4eec2f40f304d1d0e8b45373f41bc03f03cc24e69f9c3dde94112c444b1bae321114c18d1577a513d4f83a391dd72c4471111c61cdeccfcc2f82f41ff03ce3f3c6ebae39cc04893e06f05f709bd6954d18737b33f30be0bd07fc0f3844718b47b45374720bec0f9738325394b20bdc11d0e77a50b3f4276c4444fd313f42f4c53d8e2e4dd8112177c44485df1112c6eb84842f82f7063455de944f52cfcf15342f744f83a3a5e17111c44471112c47892ccfcc2f81ff05f744f87c2dad4ee56abd786112c444b1112c444b1b8c84453077a507904481fc0f305f54d4e4bd42f41fc0f30a7eabf71ed0bd42f82f41ff0536abd5b97ae5748bb4f687a623ecf3a0e0b191e59111038c44440e31111c4c844445e80ff0bae321c0c8701224f8c29faafdc5e0dd44e2d1ed11c85e80ff08fa466f5a12127b17d17a0bd03fc28f2bfddbae1e417a07fc04913e12e45e81ff0685e82f41ff0939a7eabf71ed944e3ed1e59bae32117a07fc0c845eb09b37766755b817ac1d8fb654),
(600,0xc1ae22f0c199ccfd60e975b277a518d8e7fb2cbd312f4c526f049bc126f053439fecbbae1e5120c1cd9ccd5e309fc71bd98d14e13e46f306dde947fb2ceda4f58ba6cc6f06e45f40f707fb87c2d4c9bda0ed66b83065f33f36794554c4242d711090b5c44242d711090b5c62ca6cd5dcaf09d85f45e01ef08b29b35772bc17d17807bc26cd5dd1e8af05f40f70320c04914e13e0af308fa68cc9de8b7f860ed465b25f355eed473a4d9e513f6282d80e00db10b6038036c42d80e00db13f3c6eb8e7c6e41fb08741fd1b907ec23ea0de6f5a1df1b90bd07ec27ee9f6bfdd1df1b90bd07f07ec27f29faafdc5f467944f636578380e313f46b8476302db1b8c4ed1e0b7031fc0c7f06f6577538c049847f0977abc7db65dd14e15d49f309fb764f588b4a724f927b03dc20f1ff6b8f42bc27b03dc23d15dcaf00f709b35f75772bc03dc1d6dfcc9ec0f706f5abcafd7d9ce2f176b830e7f0320c0c8301245384f82bcc1b8fa69fe188354f647a1fd1fbc27ee9f5d5f3336679456c953b573a7bb3f62944c62f31c4471111c44471112c4fcf15345f744f38b111c44471112c6eba1ce0d42f41fc0ff0320c07801ff0a7eabf71ad56634557d14111c55cd8d9344f38f),
(600,0xf41ec0f309396f87bb527f17dd13442b147630b1d3e9c0b61790bac5dbaeba6ccaf06f06e02f01f40f305f744d2eebaeb8c830320c1cd97320114c18cd667555be1444d3214b41bc2f8c04a60d46f06e02f01f703201b80bcc26ccaf07ec6f02f30320c0c830321c20d67f1c8fc61be14447986e02f3047583897d655344a47886e0be301291e22f81fbc04a47891d81f70320c0c83067555be14344a56dd4e4be07ef09fc711b84a60d46f12d01f708fc354cd887c5aebae320c0c8301e6c20e25f598fc616c956f851cd8d4775cb1c5e42eb1744441df1112077c41df1b8788af05f40f301e22bc17d03cc0c8707758386589b32bc17d03cc18d23e65edb1c790af02f00f306757791f73555325f744b73a4c1df1077c41df11e24b43752bc07a03cc2e1264b72bc1fb03cc19d92dd1e47ef01e2c04993e7097b6e5cd9db09376f4621f1683865ce938b32bc1fb1bc0bc03cc19d53dcd1e3c9dd92d0af07f01e80f30a7d3797555f744babd53b79ff9ae4cdd23b518fd8a2f41b4c4bd06d311b4c46d311b4c44a4780ce85ec1fb0b8c8306f73c4a4780ce81fb03f43067367333390be07ec23e2afdcbae9734f817b03fc1bdcf1a0dcce26f5abae12333a07e03f),
(600,0x6766f85113d3dcd1cbf210773f4c54cd8077532177c576b53b95aaf5e1844442ccd3111210cc47d40e31334c4ec93dcd2d1d871b731ff92baebaebaeb8e7c44f0675779557d1eed46b873a4d138d30bd0acb12c2d81dc0e311c4280e312f40b6c4bd02db12f4c6eb84994e4af07ec2f307bb517dcb3b81e3d15dc0fcaf01f00f40ef02f21f6319d5de5535110ac442b110ac63c91e4ce8eecaf05e41fb0b90770321c1dd60e1931ed23d0af01f81f70332779344951e4af02f00f706f48bb77660b5f3551382d80e313771c42b1bae1e52f92f807c03dc0c77a2cddc75724727bb51ce9311110ac42d81df1111c6eb87994e4de05e42f01f707bb517dd14f73444842b1476321f0b1ced567fe6b94842b110ac442b139f1d31b8178c2eb84951e4be4af00f705b27fb55ae0ca728350bc07d07b03e03cc0cc9be0d5f72d44d10b6077c42db10b6c42db1ba6cd1e51e8af07ef0320c0c830321c20d51e709b7afc823e9a666cd5dd4e11e8af3097b6d85f744c8301e5120c079448309b35775382bcc1b664f581252f92bc03dc19ce2f176b8476316c9fed5513a728351b81770bc07d07b03e03cc0cc93dcd2c710ac42d81df11d4ede10ac42db1baeb84a14dc2f01),
(600,0xf59463d20d41f40ff047387c2cc87047473683a5d61212f317a07d03fc16d66f67f9a2f317a07d03f03ec16ce2ee1ea3f183dbe0d57839dd19d5dd94e54d12cc6e05f41fc0e30a3c2fa7541111f5038c4ddd31e03701122f3c4fcf12f3c47371b926f07b33b807ec26f67f9a447807342f81f80fb03dcd85ec1f80fb047583897d65de554cd112c444b11e01120be03ec19d8f6f8351d1de9438b2f3038c50746e00e30bae1267b347a1fbc113e1cdecc2f41fb05783a3d20d4de0bcc0f80e3035de8b8b27366b31bc1b80be0ba038c1c6b54796765394b80ba07d038c0fd99504447d40e313774c79724722f86334b43bb1ba0bcc0fd313f4c6ebae125b4c4adc19d556f85111b80be07d03ec11ce1e8f8fc34b2f81bc1ba0bd0bc07ec22ed5e0e1111f5038c4ddd31d9d58d98cd2d0ed87f05f42f02e81ff0764dd8112177c44440e311f5038c51dcb1e2ccfd8dec5e85e45dc2f01dc0fb0736340e0fd46e05df16e5e17111c4448bcf12cbcf18b48f45393f61b8c22d23d14e4be06e30bae1e20bec07882fb083697b6d54448ed10bb4772dc1be0d6763cb504447d713774c77747766f21fc17d1790ba07fc1d111c44471baebae31ec0486d1dcb70a7e71de55),
(600,0xc5ed60d4bd4bc86e82f80fb08fb3dfecb47597d6443312f32f2c4b5f24f25956f8345e713f3c4433157934c2fa7540b6077038c47d42d80e312f3038c6ebae320c04a078308b4578537c29f9c9fe6a0d57e0dec2f80fb08bc5c48a6cc2f80fb05f283b87c5a0d42f81f00f80f307b68fb97d666cc2f82ec1f41f00fb087a8fc93d61fed56f877a50f3b2476313dcd2c71a037080dc04440e312f3038c53dcd2c780dc0448bcf1112c444b1bae320c0c8301291224b807ec1987c59de555f54c4a47884485e81f40f306f877a514e4ee05e81fc1f81f40f30a7eabf704844485e81fc1f81f40ff05b59bd9fe692cc5e81fc1f81f40fc0fb05748bb87a8fc60f34fcf1bae1e007e03f03ec20d40fc0fb06f48bb8fc625ce0cc2f01f80ff06b587c599d5de554cfccd5345f744e2cbcc0e312f3c4c84be00f94cb03202f353217bc25cc0f14dd2e51d05ef0b8ded4dd2e41f701145374b907dc21f162c4a078045306752f3467f8d68f8b453703c5783761bc0bec24e5cbaeba0d52e45ec2fb01e647a0bec079846708fb660d9697b5f7461dcf2cde1bbaeb8496d392b706755f7463f0d2dbd16ccfd1854bd312f4c4498484bcc5e81f40ff0b8c8308b34b847903fc25),
(600,0x2bc0bec16e0f7fb2d5dd9d8af08ec1ec1e3047597d64d6f47764753792bc23b07b078c28f1dbaeb8788fdcaf02fb07b46760bec1bce0e19777456e0f7fb2e5e0dd97bae2bc23b1fc07d03cc17da3f0d7fb2e4ddbd0fd185481cfcc1df13f3077c41df1077c65c92dd1d4be4af01dc0f305f37fb5511e22f82f31ba07f07bc17d47d56e0f2e9f0873a4cfcf13f3c47d711f5c63d17e12dcaf07f01e80f301e20be07f03cc0788af02f80f307775d8d13d4f7fb559e512c7275273077c4d3f3c49d71ba2cdec82f01fc1f70a7c73a4d0741eb0575679456e0f5f634bc87c886fa26af54ede6b9484286d02db13f32b2c49d712f23f4247d71109c4fd094763771dce932334b730ed4a18fccbcb10b6077038c473f32f2c4fcf12f4c4fcf1baeb926f097383307e03fc1eda3ed933a17b07e03fc22ee1ea4f585b27fb557d5ae133d1d0e30b3732f2c4794480dccbc94e7012853947a1780bdc04a04814e4bcc5e02f702e7f9a1285353bb1ba03e03dc22d18dd4d4bd06e80fb0bae125b449ad11cb706b84d18b43fa3730be03ec0f3b293d30b8fc60dcf1373c6eb8e7b01e511ec22ee3f24f586b84d13f238c2fb7e6cd7e14e51ccdec5e82f01f01ec0fb05c433110b),
(600,0x980f306348f997b6e3d13d8af07ec0f30675a3c75fed544fd4ddc74731f5c4dd972c83211d22b623d1b80bac07d713771d5c91c9473a4c4489cf11f3c47cf11f3c6e41cc0e7f012512027c07fc24e69f9c58c8045307367f95cd320114c0dcdde9fecb634559d943c4487d713774c739f114c0e7c453039f114c2e320c0c830320c1ddd787c59fed539f114c1de943cb1ddd16dc1ed4e52d82fb07342bc5394b61fc0bec2e9b35391f907f03cc29f8f8b35782bc0be0ba03cc1fed52c79fc70fd313f4c4fd31320c0c83057487a3e2d15e18d52d82fb09fc716cdde942c77f8609cf1bae39fc0e7f0320c1dd97df0938a3caff75fe5758496d1e0b444adc1fe21ea3f185b727c0bc07fc24e57da7f29f9c50f2f31d5d4d3f3077c4fcf1b8c830320c0c8301236362bcc28f1d621f165f37fb54fd47b95d4fcc7dcd2d4c9ce936794444b1112c44866cc8f42f81fc1f7039f112c1ce9312623d07f07d07ac15d21ea3f183cd3212b827523d07ac19e51111c444b18b29b33f923d1ba0be07fc0447157373a4d9e513cdd97111c444b1111c55d59e515f634fe162f21f221be892f3c4bcf12f3c5ed19d87ecaf08ec1ec1e3049b078c2e8f42bc1fb1bc03cc111e23f7),
(600,0xd0bccf366cd4e14c8fd0af06f01ef097b3786d1375c4fd995541e61212b61fb07bc0fd31baeb8c8706f45547f8444a4788ad87e7057487a3cb619d12d14e52d86f02fb0b84a0488ad87e46f06eb03d9d15e14e52d92d06f02fb054b9bb72ebaeb84820d47ec2fb0634afc7fb5513d9e0b53d82ebaeb84a478b01291e2c26cd4e06f3097b6d95f27fb558ce0f54461f0b3f858bcf11271212bc23b07d07b078c0e7c1e308f42bc1fb1bc03cc0fcdfecb67546e1272bc2b823b07d03cc0b6f43f48fc615bae321c19d5544c8706765b83c798bcc2f01f41ec0f302c4a01ec6f02f01f41e309399bb720f5be145f634887423d1fb1f90bcc01e31ba1d0de47e46e02f303e1d0de46e02f305f63f820d59dcd2d14e4dd88ec6f02fb072e11f3f83793760bcc0d1212b823d23b236078c088335f70786f34b41fb1b8c1b9f68ae7731fba727765b823d23b236c083ffad1d4adb164bcf12f3c6e7763752bc23b0bc03cc25e57d8d1237763f72f82360bec18d2bfd6e0f7fb54853a2e8f1d1cfcc1df13f3077c4fcf12f3c6e9b35773792bc0bcc0790be4af301e42bcc1bd23f1887c599d5140bb4782dc18d11cd6e0f7fb54dbae320c0c830320c04a478b083865887c587),
(600,0xd874b730bcc6cb12f31b2c62d23d08c86e80f94e54cb02f3c62d23d06e80f94e701e523a1ba539c26ccded4e4bcc2f00fb034b1291e211453303cc0fe16207944191e86e94e54c87cf0247275c4bcf1275c6eb87891d06e82fb0123b4c52dc17ca1f1644f3732c91ebf08f60275c49d71baeb8c870638457e56e0f360f49c881cbedf275c49d71bae9b31f90be0bc03ec2bfd6e0f979360f49c881cbe9d108c49df1baeb87988e82fb01291e2c04a478b08b3578c29f9c61ad1797b461dd6e0f77a7fb2e0f49c881cde1b108c41e71375c49c881cfd9955eed43f3232077c4fcc8cb13f31b2c441b1106c6e320c0c830320c04914e13e0af306e3e9a619e49321118c20f49c885b25f37fb5513f577a2c7108373c49cf1bae8b327c0bc07f03ec0c8701224f827c07fc27f9a8b327c07f03ec21ea3f185d9d8f24c8474c423077a7fb2e0f489b337b37923d0bc07b03ec19d4fcc9d515b255be07dcd7bb51ce932f3c4bcf12f3c4c84ae06e01e301291e23f41b803cc1de9fecb8b45784b61bc1b807b078c24e66edc375c4fd99560f5420bcf12f3c4c84450fd0af06e01ef03211143f42bc1bc07bc2e320c0c8307365c790450af06f02f3087c59fecb39f114c18),
(600,0xc28f0be9dbaeb8496d392b70675457da3f0d77a7fb2dbd0fd18baeb848ed392b7067545be0d77a7fb87c2d7c98ccfe16560f49c8edc85121111f51b2038c4ddd31cfccbcb13730b7c4fcc2df12f3c4bcf12f3c6e1219b30be07d03ec0fe82f81f40fb08fc93d617d4f8b457823c03e03dc17cd9d4fcd15b27fb560f5be1de944cec8d2c82750b7c4bd31baebae9b32f923c1bc03dc26cc8f06f00f708788fa697cd583d51346e474537388275c49d71275c6e321c26cc8f00fb08fc93d6118b457823c03e03dc11d559b337b27523c03e03dc22f1783d6f851320ec8d4f22f2c53cb14f2c6eba6ccce48f00fb0125b4c52dc23f24f589b323c1bc03dc1ad22f175136f657544d8f32750bd07e07c03f03dc1ee54dce220ee1f1610bc42df1baeb9fccce48f01f00fb012323c07c03ec28ea1f1623c07c03e03cc26e23f24f58abc83d6f851344ec8d215edf10bc48d31275c4ec8d214e9d10bc42df1baeba6ccce48f00fb09b323c03ec23f24f585f35b2560f5be1de947f74ceca5f4d211e592cfd091b4077038c41dc0e311f5038c6ebae1219b30be07d03ec0fe82f81f40fb08fc93d626ccdec2f81f40f80f708bc5dfed583d6f877a516e0f3b24f734b272211),
(600,0x38780dc20370111273c44489cf13f3c6e5753f3354d19e5138b248d31275c48d31275c6ebae41cc0489add3e09ec8f00ff06a2cd5d48f00fc0fb083897d663d20d49ec1f40ff06b57b987c59fed56364d7d9be9247438d2c93f3273c49cf1273c49cf1bae39ec23d20d46f40fb07f797d64d24c84be09cc6f42f707fb2c766e11ebb01d9b847aec22d00f8be307fb2c98f89bba7eabf720d41f55dd3e48f02f41ec0ff027a6e0d5dd95d4de48f02f41ec0fc0eb0aff76e2f53765d54d21cdc4fcf11cdc55d4d67924bd113f4276234c58396e0f2734b2c4bcd1cb1111275c444713f3c6e321c0c8706b45d8d1fed54f26fa496e0f111c55d4fcdbe0d77a2d9e49460f4edd420bcc6c80e312f31b2038c4bcc0e311f3038c47cc0e31038c6e41cc0e7f01e037a07fc29faafdc7b959ad81fc0ff08fa8375b59bd9fe6a0d51e06e41fc0fc0fb08bb87a8fc617d0e57536e320c0c8301e01bdc27f29f9c5c496d392b708fa5f46848ed392b705f287c598d1fed53b437377a2d9e513dbe892f3c4c846e01ef09738b323a3f71bd07bc2e39ec19d51321c11cdfecb6f834f3215734741bd07bc0dd978b44b61bd1bc1b80be07bc24e66edc77377653447523b1bd1b807f),
(600,0xcf1111c444b1111c55d59e5134fcf14b43735b83c977a2c4471275274c491122f3c44471112c4447157567944d3f3c52d0dcd6e0f25de8b73963d90c111c44471111c444b1111c55d5134c24dcccd313f3274c444b18f427c27707f07c03e03dc12d0c274c53cd5d513495b83ccd31275274c499394fa70448bcf1111c444b13f3c444715746b94915b83cdc8c27277a2c4484281e713f665eeca83d3b75082f31f2c4bcc7cb12f31f2c47cf12f3c49d71bae321c0c8706b45d9e515b83cdccb6fa260f482f3c4c848d81e30b8c8706765b83c49cde0bcc8ec1f40f305f634b83d20c844509dc8f47cc1e7025ae5eeca275c6ebae9b37f53780be07dc16e0f5f635ae5eeca107275c4983d20bedf275c6ea726f377647523b236078c1ae5eeca107275c4983d228f0be9d1f3c6ebae12737b23b07dc23f0d77a7fb2dae5eeca1071f3c4983d21bd16ccfd1855448cd07cf13342b2c441c9d07cf12484763044841c7d42db13774cbd01df12f4077c44471baebae41cc04901fc0ff08bb7f88fc617d1eed45b56b96fa499e513d3dcd2f41f5c4dccb28910bc443311f5c4dc8b289d09c81df1251d8c0b6077c42d81df11f50b6c4dccb248d01df1333272294dc8578),
(141,0x24270308c4fcc8cf1274275c4fcf1baebae41dc1ce936345f66b949bdd6e0f391d4d275274c4eccc289334234232c4cd08d312f3c6ebae41dc04852e08f01fc1fb097d65ce936345f66b9496e0f47438cc8a10bc51d4fccac8935fecb549cd1cb1111c49d49d3124448b)
]
set_option maxRecDepth 4096 in
set_option maxHeartbeats 3000000 in
private theorem cert_ok_45_3 : (runCert 45 45 24 22 12 true noStub 200 ⟨0, 0, certBlks_45_3⟩ 0x100000000007 0xffffffeffe0).isSome = true := rfl

private def certBlks_45_4 : List (Nat × Nat) := [
(600,0x12023c1bb07f03fc07848f01fc0ff08f44f81bd07fc13e08f01ff09bbabf724eda83a5d3e12e08f01fc0ff05f38fb93c644a583b09bc9fda3e6d54d1c96e0f533398e482f6404441db1112076c44441db1076c6e321c04a478b01291e2c079308b98fa69987c59dd88e80f306759baa7d762d08e85f40f309399bb9fc70b32111ac11e50e86f06ec5f03fb0656ccbd90b8c870321c04a048b08769fc726f1b321c1bcddd59416c9ad0bdd783d7bb52e1242bc23a1bd17d03cc25ce2cc8e86f40f3077583865be4b5f353243273a4d56384483b53f62a03701122f3c444b141c112c04893e1adc1fc0ff0b8c870779544884493e01fc0ff04e0dd49fe684481fc0fc0fb08388fb93c97d663d12c92dc1fc1f40fc0fb08bb87a623d20d52c8eec1fc1f40fc0fb07b987c58fbae320c0c8308f37366351bdc1c8bb61add3e0eec0ff08fa9fe6a3d20d4eec0fc0fb07b987c599d5de554d4d0fcd1112c6eba3d06f41f40fb05b26347795544f53dcda0e91de1ed72f3c54e13e68f9b390d8b112076c44441db1076c63d14e50ccaf03ec0fb08f45392bc03e03cc17dd0d8b6f87bb52e8b32f92bc1bd03e03cc0b5f353243473a4d9d5de5563844ed4fd8a23635ff8cdd2),
(600,0xf307f757997d366e9d83d5194eebaeb9ed4af01f40f80f307797fb569f1344d53b7aebae9b323a17d07d07b03cc20f5eed49fc44d4fa72ebaeb8c8444f07797fb560f5eed473a4cd47862ebaeb84a478874f07797fb560f5eed473a4e1ecd4775ced081b8174c53e5b4362cacf12b3c4acf12b3c6e39fc0e7f0321c1cd8deb0abf723ea0de7f9a58e39f2b703ec0ecd08f437a3392bc03ec0ed21ee2f1767577955be1463844dbaebae391b4782dc16c9551138e7c6e05e41f7039f113c0e7c5e41f7039fc0e7f01e6120c1fde4f25f5958e7c44f077955444e7ccd85e41f70538a3e6ce351cf1473c6e1e611307dc1be14391b4492dc14d1183a3a1ecd8bc5eebae39f1d3c1be148bb77638d47893d62ebae391b4782dc16c97cd5518e113743b341ae1ce932f4c4bd31bae320c0794483077693d60c8474f083a8bc5d6c9438788bd0af05f40f305f763845fed56b86f973a4cdc90d8b2b3c4428acf12d5e94ede23330fd8a111174c44485d312f43f3c45d31174c44848ec8dc6f43f41ff032111bc22cc6f46f01ff053823b1bd07fc27f5b8fa68ed0b4b947923b0fd0fc07fc1eda3ed9b8ed0bdd7634560f54111174c55cd35b82113c73b11cfc44431bae125),
(600,0x23a23717c0fe0fbc27f9a37a43a37517c0fe0fc0fb03ec25f594f440d2b4c4ad312b4c6eb849447c8e83f83f3031fc049447c3fb08fa93b699d164d08347f28352b407d03ec1de4d6f657723a17c1790fcc16da8f9bafc5515fa394f6020ad312b4c4ad312b4c5ed5ed0af08f08e85e41fb041dc0e7b04f477935fcdad4af08f03f81f80fb093b690bae7b54f74792bc23a07ec1341dd4dd64f19bae7f57b507ec04a5ad55d81fb069067577987b365e13ce0e975515b938853b7aebaebaeb84a08e83ec1f70779560f5be1445034873623717d07d3b817a07ec2afcebae9b27f51b81790fb07d03fc1af8d211f27baebae8f47341bc1790fb07ec1aed067cabf38d214e64baebaebae8f47342bc1bb0fb07ec19d5de559fc450abf38d214edebaebaeba3d0de85e43ec1f7083d6b76f8527f117b9abf38d210dd64fa70ad31baebae39f1d3c1addbe1eed477673a4e2ece350e4847860bd312f4c4bd318f42bc0f807d03e03c03bc23d0eecaf01f40f80f00ef0320c0488ee4af00fb087c599d54d18e11384a04884545e80f80ef067347787b5dde5fed573a4cd8b29b317d03e23d07b03cc22ca6cc5f40f88f41ec0f30375c47988e81f41ec0f30475c44a00f80),
(600,0x4f96cbd712f5c4bd712f5c4bd711282f507d03e03dc16c9de5ee9fed583d6f8521ecd8bc3084775cbd0bcb110bc442f110bc6e320c04894dd3e00ff09fe6a3d20d40fc0fb08bb87a61de4d12512010b07f03f03dc1ae1ee8c9b23b71ba0fa07f07d03fc23ee4f195b27fb5545f56f94cfcf15343735f744f234390d8b2b4c4ad312b4c4ad31bae391b4782dc0e46d126b7083793b696c9340e7c44f06756f87793555f45113aebaebae321c23cd5d93e05f03fb0693dd1e50e86ec5f03fb0656c97cd5513450321113c0c8444f0321114c0c851cc3fb0321113c17d144d1416e15dd4e13d45f301225773b417d17cc21d13e51cc5f45f308744f94f217d17cc17d144d1a3e6ce46d126b70baeb8c870321c26cdbd51e50eb06d6775557d1444e46d126b705b44d093c66ebaeba5cd0d03f81fb05f37f65538fa464ed053768e321113c0c8444f0321114c04a47885e43ef0321113c17d144d138798ddc5e43f03ef097d669c8de88e88dc5e43ec1f709fe6aebaeb84a478701291e1c04a55db08fa9fe6965f3675779553468f8e5386cc844530321114c2e321c0c8701291e2c04a44917d70a3e6e1ed7595321114c1be1444e37a77637917d17c0fbc2af9d8b4436),
(600,0x4cd30fcf1baebae321c0c8705394f823cc23ea7f9a619d5de55513466cd4e48f06e81fc1f40fb04733cd321c0c870321c0c870321c0c8706755544d134794bcc6e85ef03cc84ce7063d919d5dd8be85f45e41fc0f7075ed54d86f01fc8f00f702f3c4bcf1b8484be86f01f708b42fa1bcc19d8be86f3097d664f58461cded41fc0f706764733d4a7c4cd57a78bcf12f3c6eba6cd1e46f00f7044f1e62f307d03dc0d8b48f457817b03e03dc2357877657517d07f03dc0de5d7ba5544f868c2f3c4fcf12f3c6eb87984801f40f707797ba54f9b38321bc17d0fa07d03dc0fcd16b84cd314f60213c8bcf14f2c53cb14f2c66cc8f46f05f43e81f40f70b848a6cc6f05f709b323c1bcc22d06f309baa7d764f589b35361bc17d03dc25f5983d522d23d08f46f00f706757797ba5535b723d17d0fa07d03dc23e93e27f9a44d30fe0887c58bcf12f3c4bcf12f3c6eb8e7b01219b367723c1bcc197f43fa23c1bc17bc24f5844f9b37f57342f323c03dc19dcd9b377677373237717d07f03dc1dbae7b57f517d03dc1cd11e05f709399fc711a3a67734fe21f1683d51ae1330857b7c6e311b8c6ebaeba6cd4e05ec1fc0f708777ba7fb560f54467f56e0f2f3c54e0d308),
(600,0xc126f049bc0e7f01291dfc1cd15dd3e70abf726f1b7797ba5534503f234c07f7b357623a17803f03ec26dd0edaa3567c90dd31374c4dd3139f179178c2e39fc1cd96dc5f708f89fc71339fc13d1de4d43717d03ec1fda3ea4ed3e1a410d3137593c6556f646aecc7b93f8597e8e53d82e8f437a03f1b80fb07dc0dbaebae4794f247807e03fc17d144d1384a4de86f06e03ec1f701138f40fb07e07d03fc2eb877ed126b708f437a07d03fc165f46f85138f34f24780fb07e03fc19d5544e34c9b35361bc6345f823c1b90fac1ebaebaeb8e7844f07395f46f8513459f0e34cf64baebaebae1281134781bc07dc1ee956f851344d5fc93d30eee23b6179c5d237178c5a3f3332c4dcf13f3c4dcf1b87981f41f306b84c4a11e01f41f00fb04f345de5ee956f8364f4c3f3c4dcf1b9fd48f01f40ff01233f923c03fc19cd74c78c0ff05f46754f345de5534494430ed05ec3e81fc0ff093d315d0ed05ec1fc0fc0f703789fda3e6e2edadce521e96e0f373c4fcf1373c6ebae87347807e03fc20d0de86f30abb6f6599d5ee957766b84d18bb3f25fa38d93d314f604396082f3c4fcf12f3c6ebae1e612007d03dc1de5ee9550f8329b31bc17d0fa07d03dc0fcd16b8),
(600,0xf3032bfdd3f3235c62c8fdcfd48dc5f01fc0ff01231780fa07f07c03fc048c8dc3e81fc1f00ff012323c07f07c03fc15cdae13444385e03e81fc1f00ff05359bc40ca3e38dccdcb1373c6eb84a06ec1f308777797ba55149bc17d51cdae139bc40ec8c538367f5b3f3235c53dc1f08dc1fc1f80ff0235c53dd3cc8dc1fc1f80ff04f707f07e07c03fc14d5ae0c4d007c4793f323707f07e03fc10c913a6cd9d0dcccc86e03ec1fc0fb097d34fcc8d719336743731b80fb07f03ec24ccddc6e01fc1f00fb09333773390fd07f07cc1aed0235c55d53cd1325f4d3bc90fccdcb110ec4dccdcb1355e8c5367a3ed95b83cdcf13f3c4dcf1373c5fce9c86f20d45f01f3039f3730fdc2e39fc20d5bd97d46f306d139fc1bd51cd387b8bc5cf12823a17c07cc1fda4ed3e27f9aa7283537717c17b07c03ec11d65f59b93d2aecfe167797ba55034c39f0fa03fc049847c3e81f40ff012611f0fa07d03fc049847c3e81f40ff0b8e7b01e6120c1fde5f5930e7c3e80ff0675553450359d5dd9dd1dc85f45e40ff0765c9fc88f0ec8cc85ec1fc0ff03dfc93e45f43e81f45f03f40ff0a3e6c4385e317b237223a17917807e07d03fc27f8d9b76926c437049b10ec126f049b),
(600,0x4f937833617907d03fc1b38d3213361793390fcc243b4c51cf1bae8f437a17907d03fc1be144d1cf153444e87b362f17baebaeb9073077667603fc24f25f595f46f8529f13456e4e355e9e237c53e1a3213741bc0fec2ebae41cc0c8701235b717dc27f2afdc5954d132137417903fc0d3a3d06f10e90d03f83f01f70655dd3e50dc1f43f81fb07f343a1bc0fe07ec04846f03f81f81f701211bc0fe07e07dc04a44846f01f81f70779553356d919bc6d1cf1473c63d0dd05e41f81f40ff0b878c0ff01e303fc1bd9667577955fd45f41f81f40ff05735b44d13a1ecd8bc5eebaeb926f077343a07e03fc24f25f594770fc07e03fc25e21ee2f17a7c4d15b938d57a7aebaeb81f81f00ff07f66757797ba563e913a7f8d93b4f8694d5030fccdcb17f59b33b223c0fb539c0e78434fcf01cfc6eb8e7b08b45f65783f923cc1c4d04743a3d17e14e4fe4decdccdcb03575473f17349b323c23a1bb0fbc27f8d3b769432110c2351780fa07cc08d71235c4c848d40fb012812323503ec21ee2f177ba54d1e32370fa07c03fc10c8dc8e7f39b323c2351bc07cc15ccdcdae1344c1cfc4fcf1bae39cc1add44d1caaf9038dccdcb1579365c9dccce4cc85f45e03f83e81),
(600,0xcf1373c4e7c44f039fc19d53cd177955be1440ec8f34fcccd71373335c4cd71335c4cd718734f247807e03fc21cd1e01f80ff05b4535419d557764d18bb3f238d93d611ccccb1473332c59de3d11ccce45e83f83ef09b33f33f933917b17a0fb07fc0f3f53b4c4de26f1b10e374c55c966355108bc5c43b1373c6ebaeb9073011e67643a17d03fc24f25f595f46356f85134503f25b938d57a7843b110cc4433110cc6eb84a4de94dc1f707797ba54f37a53717d0fa07d03fc0fc8e5f46356f8523e9193b427f8d4f868cbaebaebae49bc14d93dd0e85f41f80ff093c656c955f46b751345038e7844f039e113c0e7844f03211b903fc0e7b039ec0e7b073673423cc27f2afdc5545b44d140e73637a23c23a2371bbc27f9a473c4ed31bae1e223c03fc1add45b44d1cf15344503a1ed79b353643a3773750fc0fb03ec25f59baebaeba2cddcc6f01f705f46b7516d13a7d46af90395e5dbaebae4f923c1790fb07d03f03ec16d13466f10a3e394e1b36ebaebae391b449adc16c9551344e12937a1bc1b817907dc23d0de85e41f40ff08f437a17907d03fc23d0de85e41f40ff07f517d07d03fc0784de85f40ff01e6c1cd1fde5f5958c8444f06757795544d19b2),
(145,0x203701cfc4fcf110ec443b110ec526c43b08f44f747543a07e03fc049447c1fc0ff05775384f707f03fc1b4728fb3e4f195b25544d038e7cdd00fc6e05e41f7049b113c126c44f039f37417907e03fc0e7cdd05e40ff06f8510390e8ced1e4ddc6f06e05e43f3097d651373c4d)
]
set_option maxRecDepth 4096 in
set_option maxHeartbeats 3000000 in
private theorem cert_ok_45_4 : (runCert 45 45 24 22 12 true noStub 200 ⟨0, 0, certBlks_45_4⟩ 0x10000000006b 0xffffffffd00).isSome = true := rfl

private def certBlks_45_5 : List (Nat × Nat) := [
(600,0xc1ade4f0e7f45371390fc07fc13d2aee1f16b93d4eea2f1782e33927c13c07f07e07c03cc049bc9fd4f96d8d5440c2c8d45d31136c6ebae12427c13d07fc04989f01ff027c07fc24e68f5c97c6a0f545f56f94d8e503b42ccd445b8205d31136035c445367a3ed1e591e61205392f513c039c07984804f00e701e612013c039c0495cccfe88f30bae1e5120c0794483073561440c848f48ec0e702046b76334f84b923c13cc1a4cb93323c13c7b47b3539c18de42f5c50e1779dd54d12dc8ec9ec3fb04b74b62fa27b13c0fec2eb84848f08ec4f305f59fb4cb1212fa27b27813d13cc18e502047757338357745f427b23d0fec20aff744e31138c44e31138c4790bd41ff0321c0c8701244f84b907fc1a5cbe041274b613807fc24e66edc7b683d5136394088fb64ecc5d04db1385d11cb12f4c45d31b849c4848ec4f01ff08f34b73fa23b07fc12dcfe88ec1ff08fa97c6985f72c78c4ec1fc0ff05f46b72f43a0f5422eb9073041dc23cd8d4fe84fb06366353fa23cc2bfdd9bb7184f84b923c23b07fc23ea5f1a5f72c85323b64c44326794473b11cec44471b94cd1c908f38353b93b317713b07f03fc1ad53d8e67887c2c423858cd1ff9be925772b63cdd49),
(600,0x739511caaf9038c2c48b64fb9ebfdd10e0f9c44383e7110e0f9c63d1bd0cd89f04f03e41fc1f81f3010ec6e6f427c13c07f07cc14e09f04f01ff03ba27c13c07fc22f1787c5a8f8e83553827c13c07f03cc0ed17dd12dbd14e0cd89f01ff05f56b83b62f94e6f108f463433627c13c0f907f07e07cc10d64f5873950c127f5b235174c48d45d31235c4e785e00e7012553927c23c23a039c0e7b039ec0c870321c1fd5cd0feb07e9f1e724f584356b8320f541219b373223d178039c27ee9f6bfdd5f76f92eeb926f05f483d51ae0c4326362f4393461c89f08f05dc4f44f03f41ff053913e9b38f413cc14e44fa6ce3d04f307b427c8f413d13cc09f23d04f84f44f308748f413e13d13cc07849f04f84f7012627c13ec09f04fb0939a3d723ea5f1a5134502c484470be89ec5f44f03fb0766ce3d17d8fe49e05dc4f01ff05c3e7143c9fd6e6baebae41cc047c8f04f41ff09b78fa97c69be535f74502d4f60baebae41dc0c8701e127cc29f2bf9e11db449adc27ee9f6bfdd939714e53e09f08f01ff08fa97c6a0f546f94d7dd12d0e5810ec4bd13d8e335116e08136c44db1136c44db197227c1781390fc07f07c03cc079047c5e04e41ff012511f13607f03f),
(600,0xc90c9367945ff9be9210ec443b12f4c443b110ec4e7843b039e10ec2e1e5c07970125c049708347f5c2382af1f79110e8f33b927cc0e8b7939721f16635517d5ae1340c2eebaebae39ec0e7b039fc1ee22f17598d5ce544d140c39e139c1fd23d14d44f8fe80f70335c6eb8e7b07355138f34784393fa13e139c24f4c45062ebaeb8e7b039fc048ed1deb7031ec2af1fafe79812327c13ec22dd8d68f5c5134507f48f413e33b13903dc1fd23d04f8cec4e40f707f48f413e33b03dc0e7b039fc0788cef031ec2af1fafe791635523d1cd04f8cec0f70a3d53971340c87c5ae4f54775cb178c45e31178c6eb94dc9f04f84f701e611fc1ed1ad50e49f3079cd5853727c13e13dc18ce1f165131276b713e13903d03cc13e0c8fa5f74502e5f1a10ec443b12f4c6e39ec0e7b01291e2c049f08b59b97a0de5f1a87c587984f00f307b883a8bc5d8d5ce5447240c2d3d8e10bd31136c44db19b377217d13c13913607c03d03cc0c2c4136c44db1bae8357322fa07c03cc18d9ae133a3d1dc84f04e44d81f00f40f3010c2d83f01dd3353f817713d13cc043b2a7d46af9010ec443b110ec63d1dc85dc4f04e43f80f40f302f4c6e30bb847aec0c2eec24e21f166359ba),
(600,0xd48116d4e2b3c6ebae1272bc23bc0790af3073759540c1e4c16d4cce0e8e207912d85e84dc0d70104956e00d52d85e83fb0a7d754d178fa8b969073039cc0e73039cc0e73039dc0e730abf71540e22bf849b37b46b323a17d13ec22e5a9b34b62b917d17a13ec25e10e17137c4ed562b3035c55e8c53b7a3c84f4af0ae45f40f00ef0578a729b32b90fe03c03bc21d15e29ca6ccae43f80ef0b8af26cd4e4ae45f707bb510de1f1612a87383513e2b917d03fc21ce0d44f8ae45f40ff041cc107701e017d13ec28f6afdc11ad95414d16d4e3322325f72d8e0a035c40d71320035c2eb8c830320c25cd8d56dd5e307182048f45b733b03d035c0c87c5a0d55e00d53d80f309fba7d76eb84812dc9ec8ef012227b23bc1ed49ef05b757827bc1c937621f16a7c22bf8433a7952d074423041d109c1074423033520463873a284231baeba0d52e48ec5f44f80f301244f84b917d13ec0496d1e0b701255b84b9c29f5d7b587c598d53e12e45f44fb05b39bb71854b204913e12e48c85f44fb063873a2848fa338680d715732f75c5d311e203c17d0fa03fc2e320c0c8308735b717dc26eeafdc59ee952f421ae0c41d178174c16d5ce8a233c55ce0e8bdd7636136394),
(600,0x23b13e039c0cd48121cc0f4be83fb03210fa23d23b039c088738352fa13e0fe035c048b48727330356362fa0fec22a7d740d4bdb19723375394b92f623d17dc25c94e52e4bd88f45f44fb01254b917d0fa03dc1077063557641ce48d4c1148fa680d50cf1baeb9077012213e0fec26ee8f5c639408104950dccec5f40f40d707ba307888f45f43eb0b8494cecce45f44fb0307885f44fb083d33520463343350496d392b70125b4e4adc0496d392b703352047b58fa43669587c58ccf1333c61ce0d4bd84ec0ff083577647a03fc04951e80ff08bb93d610ccc1255b833313b03fc1ad61f16121b503adc2bf8ce9e9738358f42f613b0fa03f03cc1df69544534234397dcb8739b35392bc13707c17dc0c8074308739b32bc23517d07cc0c32123d17d137c0cd448b45784b62b723d17d035c26edc20784ecc8cc5f45e80ff01e12b317d17a03fc0c845e80ff032117a03fc0784af05f40ff0321c07845f70a3dabf720e9755033520784af05f40fc0d705f44335045b53a1d0adc0d5adc5f7012553943323d17dc21d14dc5f44e44df08742bc23b17d137c0cd481141243b323317d03fc0490edcacc5f40ff012417d03fc04905f40ff01242bc17d03fc15414dcc),
(600,0xbae321c0c8701e5575c24f195e3cd2d83f309bbabf71addeed48bb390e58bae39cc20d5ad00ff09b78b9699d95d4ae40ff09f893c658e505fa3abf14f60b8ed50dd654a112c444b1b8c870321c0c870321c1dd22e5a65783d5078d3ccaf0ae43fb053255ed19d8af10e0ae43fb0a7c53b796dd8e5073a28ed93112c6eb9077041dc0c8309b37765f75b8c1d7b85e1f161224b623c0fec08f03fb08f30fec1ee178b787c5a6ee8f5c6b65531e12f627813d0fec07848f04f43fb0321c0c87077469ee175724d6ce0f5463940ac8ed19e0b3352043b3035c4c847405e80d70333c4ecf1333c54e4c123cd6dd2d88f40fc0e40d709bb21c7368354b30357764770fec00d711255b83bb23d03fc2e121b4782d112b70739304956e04ec0ff083d3352045f4516e1dd8ee05e80e70533333abe40ea7d74ccf1333c62d05e88ec5f40e703352048b433553953723717dc17d14874035a726b74740fe03fc22e6a035433c4ed568fa68ecf13b3c4e7074301e123d17d03fc21cdeccee45f40ff053340e8736374b323b23917d13bc187b44b923b23717d039c16d63e9a3b4c50e1722bf8433a7953200fa039c2ebae320c0c8307356155101e51201390fa03dc0c12712123d),
(600,0xfb01e32bc0fec078caf03fb0321c20d20d709f8afc81dd1a662f176353b342e3b543759ce547ba30a3b3c6eb8c830320c0c8306365f72bcc26eaaf9d6175103213b317a13bc0e8f47765394b62bc13d03fc1cbae41cc107708f42bcc28f6afdc9378bb617e10394edeb8ed50de1f1628ccf1ba1ce9c8be81f00f708f333b2fa07c03dc21f1638c8045306353b341ce542b27ba304271109c6e321c0c8707745e5cd2d8beb08f8abf722e5eeca109873a722fa07c03dc1ce5ee8c837516d4e436699e0b544484271320112278178138c044b1b8c830320c19ce2f177ba54c8044b06357bb51ae0cb8c830320c0c830321c21ce9cb09b7a39822e5a6177bb50c809e305326b654cc99e0b29dd5dd13d92c89e05e04e30112c6e1234f62bc278c1ad955f74392b9c15ca6e9eed46782e3d19d4af01f00f40ef02f26b830a9fbabe7444b1112c63cdcd83f83e81f00f706b8539319e0ba3d2ba72ebae8f433b13d07c03dc25cddd04f41f00f70abe75ee956b8321f0b6745332b75903b64cecf13b3c478c3f8ae708b48f40fe2370fcc0e3213b35752b9c218f35394b62b913d03fc26edcbae41cc0c8708f3736c28f6afdc8b96a5cd9d95d4ae40ff093c657e10394ede),
(600,0xc0e7c0ef039f03bc2e320c1bd93e04fb09bc6dfd959734f827c17cc20f5eed4408115d9dd9add3e03f80ef0a7d76e5345735d3c84df15a3e8ce1a39f113c0e7c44f0b8e7f039fc0c8305772bcc26f28f9b7f68fa69654e7c44f06b75102077c44c3f81fb0bae1df07ec077c1fb05762bc07ec23e9a595abe4077c44c3f81fb06b75089fba7d76ebae41dc107701225772bc0fec28f9b9b959ed0ee4af03f81fb07f68fa695429f0853b7907444f04332336b8308cf157353483a5c4d8e73a4c4db1136c6e49bc16dc41e22bc1360fe03cc1be5ce936b67fb550baeb8e7f06f973a4d0122ca6cd5dcbd8af05f41eb07fb553c84df158ed1eed43322325f72d8e0a67944448ccf11122b3c444b1112c6eb90770321c1ee20e976b6558d9ce93533416d4e3322ca112233c4ccf1233c48cf1b8494af0ae48f03f83f30321c19cdee20e975b53878d0d0af03f81f303b36b87ba31573a4ca112c4ece0f4cd546394044b1112c6eb8c84be08ec3fb087383523b0fec19ce2f178f383523b0fe07cc19d21f167ba55ae1353563940c2b23b42c83b3272c4ccf13b3c4acf1b87955d45e80f701e557503dc0c8445f07745e0dda8f47764b92bc0fcc18ed7f223878caf0ae43),
(600,0xfb03213b4137c2e1245385323b8c145773b83b4c26f16dd0a3e6d538c849f04dc0ff0a8e7c5e84df053d80cd48114e4af04dc1f9dd91df073613707e77647723dc1cd84dddd91dc8f705b87763b823dc16e1dd8ee08f707735b877623d13dc10117d84ddddb08f753483a5ce7345b857747723d17c07ec1b5489727733392bc3362b307c035c0c233c4cd8af26cddd91dc9f00ff06f35b89b377647723d03fc0cd48110faaa7d74acf1237c48d713b330812553857603f137035c0c844df0321137c2eb8c870321c1bd9655443338c321237137c0cd4873457773653913703f035c1c8442b323dc5fc9bda0d4edcaf04dc0d70126de0233c6ebae77653727c07ec1ce5438c237c4cd48108f5dd90d8acc5f04df0abe401f80d5dd9add6e15d94e43fb0929f5d233c4acf1baeb8c8708b45f617dc2afdc57717d03fc26f28f9b7f6556dd083a38cd48114d178fa683eb10fac6ebae41bc1ed1ad45f41f80ff07f68fa6955f85b740e33522bf8453b78e7c44c0d45f7039f23517c1370fec0e7c44f039f113035c047732357762bc17c137c29f6af9d5500fac50744dc0d70114ede235c40d71035c4e7c0d708355384f90fe035c1fd66f1b51ee16dd0115cd739f03b),
(600,0xa3dabf7048d5dd4e04f80ff0a3e6d6560f5463940bd13d8e3352042f4035c66cddcd6e08f43e93d84d83e70139c40d71bae8b407b03d03cc26ea0f543048d3d88f44f81ec0f3033511be4b21cd9cc94e4eecee05d01fb0136abf39c4e2d1dcd0d44d83e85f302f4c50e4be83e41ec0f307332fa27607e07b03cc0e31dd0bd04f84f43e41ec0f3010b87213607b8355b853917c03dc2431b113c20d5dcd0dc5f03eb0535322d1dd08d43e41ec0f303b42e2c80f08f45f04f84f44db0335118e48abe40bd00d712f4c6ebae7735b80fa07ec18d5ce5438c03d2f417c13e13d07b03cc0b121cdcc96e08f45f05d00d7063922af908b64fb9e9f5d2f6136c4bdb12f6c4bdb19324f84f227c17d13e0f9039c049444c9f05f44f80e70b84945f44fb01e5c04a58d93e3075ecd85b27fb55cd04f83f80f30576a3d63940b5384f84f227c13e039c1dc8be5b939720f544c4136c54dcbd0e20bd31baebae321c0c8706f659fd9ee9583763573951038bd8bd312c4235174c44d484f8323e9a0354733b4c4bdd72b3c6ebaeb8c870321c1cdd6557d20f5440e235c4eccc20acf18735382bc5393b427c137c0e7c453039f114c10cce7393147f45778f4539137c0784ed04dc1),
(600,0xc1ad9fecb4fa2a4e58d68f4ce5cbaeb8c8301235380fec28f9b8f443a0fe07ec24f19398d5ce4c6b67fb87c2d7c93c8add6136c4ce8aede554404204db1108136c44204db1136c6e321c0c870315b449adc24f195dadce3214f34360fec0ed934f95775735384360fe07ec26f1bb8c56dc1adeafce939a3d4fa71eecab87853cc8f04f43fb06f94dad8ac8ed1fecb174c53c8add6560f5463940cd4810bd312f4c4bd312f4c4e7c44f09738355782f417c03cc1fecb873a724394353bb17c07bc24f587ba55340c49b113174039c08d45d31235174c48d7139f113c0e7f039fc1bd96535418d8e320113039c0ed1be5fecb7ba553308b8e7ccd84e40f7030c804e43e41ec0f301e55350f907b03d03cc0cd7139f113c2e1e5120c23d0cec4f7087c59fed553593d31be534182c3eb10fac43eb10fac6e31ec0c7b0735616c9fed531ec18d5ce55e8c51be5340bafe78bd312f4c6eb8c8308f407e03fc22ee4f588b48f403f03dc1bda1f167ba7fb54b39f0fa07ec18d4bd1ce5440c4f63926c44c0e7032123d13e0f907b039c13cb112223d17c13e13d07bc2e320c04916dd5e04fb071fed512227c13e13dc15ca0f546f94d8e5087c58bbaeb926f039ec07844fb0),
(600,0xfb0662e20f5eed49bc416e8d3352044f96d2f95edf49bc126f049bc126f049bc0c8301e013ec28f6afdc12257713e03fc26f28f9b55240d10dd44e3164c804430320110c0c830320c19e124343446f973a4e3ccaf0ee44dc3f01f80ff04b587c59dd10c84f9dd85e43f01f80fc0f30a7d744944805f43f03e80ff012512017d0fc0fa03fc1073041dc1ce93678484bae49bc19e12113e68f9bbae12533b17d0fc0fac1ce9311bd92d61f16433372304f9adcbd8ae45f45e03f01f80fc0f80f308fa6842b12b4c6e4333723044be57b7d4d08d0e5f72d8e113f628acf1109c44271109c62d23d09ec5e85e03f01ec0fc0f30bae8b48f417a0fe0fc03cc1ad9fed550cc9ce8a6f94d038b235174c6ebaebae321c0c8701245384f90fec28f9b5cc4ed126b7093c656c9583d6b751ce9340e235c4eccc2f22881740fa03bc5e109276039c58109136c44244db1109136c442713204f33350fe07bc0e7c74c42708b37754f33352bc07bc27eeaf9d2a0d55dd4e13e53cccd43fb09bc2f96ee2f63386932b3c4c844245e83f83f30b8494af03f83f30321c0c56d126b7093c660e9728cd62ed88f457727217a13b0fe0fcc28f9b6b67fb2d3d8e136c6e8f35752bc17c03f),
(600,0x8b01291e2c1dd595078c7410e88ec3fb04086f687c5aeb87904680f301e411903cc1dd595088fa4368b9695e05f20d52e0ae48f45f40f30afc8154ae97383547a17c1391380fec108b29b35772f62bc17d139138c151e233b17d139138c1bd90de1f1623510dc8c1291e223d17803cc0c8044f0320113c07910e88f48e80f30408320113c1ae08d4c120d5dd91d4be85e03f80f30a7d744a08f45e41f40f80f3012983517907d03e03cc04a60d45e41f40f80f309b317d07d03e03cc0c8444f0779560f54204434332362ca6ccaf05f45e04e03d80f3053243249be5ce930f6c43db18737b32f617c13d1380fec03db18737b317c13d1380fec106f06757794b635ad95216dd0126cdecc4e11e8ad05f40f301257b30fe23a0f603cc0495ecc3f88e84e00f309b37b343217907d03e03cc0d129f086f973a4c4431110c4ad314b634813eac4404280d7157a314ede1e64f723d47a2b203cc0ad311e64f723d23a03cc04a0484ad08f41f40fb05ba34839f10a17813503cc0c120d53dddd91e8be8ac83f80f30a7d7442b12b4035c4453b7842b110ac6ebae7360fe07d03ec24e60f5eed4a3d416e8d3352044fa7042b110ac6ebae7f313d0fe03ec19dd1e44f43f80),
(600,0x38733157a32bf8453b784f69c9adcad43ec0ef01286b73362b30fb03bc04a1adccd83ec0ef012917c13d0fb03bc16dd06b70fb07e03f03bc16d50cce10c8fa8b99fe6873313b3c47331ba0d45f01f00fb05b7abe407801f80fb05f45b543339ce5eed4304a7d5797473313b3c47331ba0d51e45f03f81f00fb05b7404a44801f80fb05f45b543393c39ce5eed430457597d66ebae41dc04852e05f44f81fb097d645f44f81f81f7083a87b8bc5d6d4e3043202b50fac17cd9d5de551286b72b51790fb07dc23ea2e4ce27f9a53243473a4c8d8d7fe48c848f45f04e301271212bc17c0f607dc21d23d0de0af04f43d81f7010d8351387762fa1790fec07851d48f43f83db049b138c04848f45f04f44e30abe41cd9dd88f43f81f705794b6344229f5d0f62f6c62d14e5adcbd85f44e00fb02f6c6e12853737817907dc1423d17c13d0fe07dc15d909fe361d0bd88f48ec5f708b9678376488123e9a0f6137c43d84df1433c6eb84a478b01291e2c04916dd5e05f7071b1e411ac22e63e9a6784a0f48437126cd4e4de0af05f44dc3d81f40fb0355521f16235c48d7132123517dc22d0ce55dc5f45f308b457857717d17cc0c870321c1dd594355086d0cf1b84a47),
(600,0xc26cd3e45f706d683d7bb524f0e3352047f757597d650d0d2372b4c48dcad31237c43f13e0af05f03f80ef0b907706b757713e0fec28f9b6b747913e0fe07ec24f19390e93e05f03fb083d3b77bb5087f65b742eb9add5d84f81fb06b74f813ec04a701296b5c1e836a3e6dfe963885374f837823713e13ac146754347799fe355123e8ce1a0353b42b4c55cd773a4cecc0d713b3c4ecf132123d23bc0c84ecc5e83f00ff0388126cd1e4ce4af0acc1f00d70315e14e00d55dd5ccaf05f01fb06d4e41f80d5dd95d51dcaf03fb0a7d748df13b3c6e97323d17c13d0fec101243b317d17a07e03fc0e2049b35774742bc2b317d035c0c9b30356724794742bc0fcc1dd598fa8b9690cf1433035c443b55aebaeb8495ecc8e85f40ff07b423a17d03fc25e20e9712547923a17a03fc1dd64f1957723a17d17a0fc03fc26f28f9b416d4e22bf8433a53b795233c40d71035c61ccaf0ae45f43f03e81fb041dc21cdadd2e45f44f81fb0692e11e48e84f81fb077593c64cd485f3556d4e114c90c9ce933b3c478cde0af00fc4df010c804e4cd8acf030c8045073301291e217a137c078caf04df01291231141cc07ec0e8bc30473687b5c7331ba3d1ecc4dc3ec1f80ff0),
(600,0x39f13707ec1ce4c5f4399d5550dbaebae321c048d1e50e81f80ff06555f4510384a448cde04f43ef0321c0c870321c17d1441bd4de05f03ec0ff0a3e6ce12937813d0fc0fbc15d65f5936eba0d1fc8af01f81f40ff05fa38d53d82ebaeb8c870675557d20f5439fe8d43758cd48108cc5e712b3179c45e71179c45e717367764771790fc07ec20f545b7abe40e335204a7d748df157607e07d17d137c26cd5d81f48dc5f44df02049b357607d3362b317d035c0c7367340356725392b717d03fc1c7f207d03f8354762bc23d17dc26de0233c4acf1237135c4810dfa7233c4acf1bae6b617913707e07d03fc20e8e87b9fe34cd48114d178fa683eb10fac6ebaeb906f06b557607e03fc23ea7f9a8f407e03f03ec25e20ea1ed7675779556dd038d33522bf8453b78e46d1e0b4422dc0e46d1e0b442adc0e46d1e0b70391b4782dc0e46d1e0b70321c0c8701245384f90fec28f9b54e46d126b7093c660f5440e3352040fac43eb1311b477adc29f0cd48afe114ede2334f2137c5641d113c107444f041d113c2e39ec0c8308f45b657713ec28f9b7fa59de551291e117913a07ec20f5eed438810e7ccd85e40ec0d70308cf11e612033617d0fc03bc2eb879b01e6),
(600,0x335204233c4acf1bae5774f923c17a13b0fe0fcc10a3e38cd4810be5b174c4bdb1baeba1ccaf08f03f83f01fb01234f823c0fec04913e53e08f03fb06d9ce0e97558e5038bdb13b46786f92c8122e4ce1a0353b3c45d313b3c61ce9ca0d4be8ae40e703b4219e04873a722fa2f82b307c03d035c1ae0c6f92d5c9eed473a4c44b1112c444b1112c6e1e32f80fe0fa07cc1ae1be5373753563940c87c2c8112035c50dc43b558eccacb13b32b2c442b110ac6e12812017c07d03ec04a05f01f40fb087b8bc5d8d4c1271222bc17c0fbc1ad8cc99e0b12912017c07d03ec18d57da8f4ce5c5108f43b32bc2b213b0fb07e07d03f03ec0ebaeba3d1ed0af04ec1f80ff012912313b07ec1cda0ea1ed76b640e6782cce94ede77954411210ac444842b1112c6e320c04a44852e01fb097d647981f707768bb93d607981f40f7083a87b8bc5deed48f42bc07e07d07c03dc14c9de5ee956b832e320c23d12dcaf00fb08bb623d17e0af04ec0fb087b5dde551298352fa13b0fb03ec15c9eed43326786f92ce110d1ce9311210a137c4ed5623635ff922b3c6ebaebae321c0c870737599d555f483d51038d235c4eccc20acf12b3c4acf139f1391370fbc0e7c4dc1f80ff0),
(600,0x4f3237039c0ad31b8c8701291e2c23d10e81fb097d661ed7639404a448c4ec3ec1fb06774344dadce3482fb7c5d31bae313b448adc1adce639217dddd95d43e40e709ba6b67fb2eaf9037974ad31ba1ccee8be8bd84ec3f01fb03a0d04ee0d43ec3e41f40fb077935fecbafc23d805d314f243759550accacb12b32b2c4accacb12b3c6e320c049cbe8af308bb93d60c8474f083a8bc5ce1e32bc0fe07cc18d4ecd06f97fb2ee39fc23d0af01f81f708bb93d623d0af01f81f40f7087b8bc5ce4342f2779356c9551ae13235304174c45d31174c45d3123d17c1790fb07d03f03ec2eb8becaf05f03ec1f40fb056afce17c0fe0fb07d07b03ec20f4ed082e4e58d54a3d5b740d10accac80d71313e9c2b41740fac54ede3b3035c4acf13b3c4acf1ba1ce0d4bd85f03f81f30635421ce9c8edcbe81f81f00f7043339ce54304235c6ebae97387217c13d0fec1ad9583d518e5033510ed082b3c48d713b4220e04e191740fac54ede2cacf1233c6e3212f80fa07c039c0c3b42c82b3c4acf11e313b0fe2bc0fac2eb8c870321c1dda2ed840e9b35f733a2b303dc22f0c8340fe8355f807cc2bf0eea05d56782eebae41dc0c87067383a5d563940e41d039c0ed19e0b),
(600,0xd54404e5add2e40f708fa4369fe6912c7944804490c83e40f706b84e2d23d04e4dd0ceccd80f80f40f30584471112c6e320c0c8301e5c23cdcd8cef0722ee4f58593320111c1ce544f957747637803f03dc28f9b8f43b707e03f03dc16d53e27f9a4444332f238448ccc4e3147597d64fd1ee8c77956033080dc04431111c6e9b343317b0fd07f03dc1ae1347240f111c50ccfca0e8e1e640cc1de5ee958bc304334c44a60d52cc5f01f00fb0334c69ca0d50ccfd05f01f00fb040f678123d12dd2c8dd04e01f00fb03f56f94d2dd7dcbe84e03f83e41fc1f00fb0579769c8ee4eececcbd45e43f01f80fb033283a391dcb80cc20370111c444b1ba0d54c85f03f80fb0635513c91423d0cecdcc3f41fc0f705746bc3c4a4c301f80f80f7083a3a2f0c1044b1112c444b18f343317c0fe03dc07944480f705b46f94d08bc3048f48354333f40fd07f07cc13d4f2f617813cc5aa728f23bb3b32f517907e03ec0cca0e8e4772dee19f6573687b5c8d8d7fe48ad08cf12b4174c4acf1235c4ed0837230b2b4174c4ad05d311291234f307e03e039c0c8445c5d03e702b4c44a4ad03ec1f81f40fb0384a03ec3e41f40f80e703b420d2cc853ccbd8de04ef088ad31321),
(600,0xcd3d103cc87c5aebaeb9bd94e04f41fc0f40f30526f109fd3cc4f96c4431111c6e8f383517c13e0fe03cc18d5ce544f240c3f3444471bae41cc0c8308f37364b7c2afdc7768bb623ce0d4ee44ec1fc0ff087c5946f94d1ccf110c54ccfc9033238b10eccbcc5e311cdc4ecf14b713d6b74b90f907fc23d0edc4ec1fc1f80ff04323a5f0f1102f4c4fcd12c73312f3c472f1ba0d45f04f83fb08fa460d52e51e85f01ff097c3d8d5ce5440ec8b4f830bcd0cc5e313b55849fe687344e31110138c443f1111c6eb9ed60d43f41ff0635739516d1ae134724049b33f60f907f03e03d03cc20e11cc4e0b8fb3c44714333f22f293c38c97d66037080dc0bd313b3c6e49bc048ed40eb708f45b613e03fc28f9b87c5878c4f80fc0f306f48bb60e49bc0c8306f4735616cced1445ad90110c63d20d44f84ec0fc0f80f30320c23d12dd0e40ff08bb611c96d1ad90394c9be5349b11210dc044b1b848ed392b705b65383b903fc28f9b5044a3ce0d4ee40ff06f94ceb94cd3d0ec9087c5844b11213b707e03fc1ad53e0edc0ff06f94d6d4e43697c9fe698d11ccf6782c412812017c13903e03dc04a04805f04e40f80f701e512013903dc04a44804f45f00f70320139c18),
(600,0x51ae0cbae41cc23ce0d4ee41fc0ff087c59ad90394c98d0cd155f56f94cf3f3c4cd31334c47885f43e80fc0f3041cc23ce0d4ee41fc0ff087c595d0f12533417d03f03cc1ede2ee4f586b86f94ce30440ccf13f24043f1ba5ce0d51e85f03f83e80f306354043f15743dce4c4f23b4517dd12c73b1111334333c4c2f86473f11cec444313f3c6e1e123c17a07f07e03fc0485adc8f01fc1f80ff04f84b923c07fc04848f01ff0a3dabf71bd60e9797c692e08f04f01fc1f80ff05f38fb93c653472416e0fbae32111bc04914d91e41fc1f80ff0657d115b83d3c90ce0f5add454e112c444b1bae32111bc21d23d10e04f41ff012143813d07fc26f27f5b5d583d5107044b05f56f94ded23d12e48f44f43e41ff057697c6903c43f110fc6e32111bc12e48ec3f41ff08fa97c68f32111b10fc1ad90560f541113f3c50c9be535f7444471110c54cd03f887c58ed19e0b1113f4174c50e583352041ccc47371110c6ebae41cc18d545b46f94d04733cec8c2c7371110c44471bae41dc18d5ce545b44d1c903c44714333f238cbaebae1e5120c079448307356144d03c794480cdc4e7031dd4cdddd8be83f81ff0750754e40f7090dd31374c6eb90770633739513b94),
(600,0x13b0fe03cc1be5fecb553535424f58473332c51ccccb11cfc51cf18f483537313a0fd07f07dc0f87b363d0fe54c83f83f03ec1fb047483a398d5440bd4bcb12f52f2c4bd718f48350fe0f907d07bc23d0cec3f41fc1f41ef04f53e1ecd8f42f50fe0fc07e07b03cc0dca0e8e6355104772e2f171cbc472f110ec4dcf1b907705b440fc8e3507472f06f92e6cddc94e10d04f83f01f702f4c449deccbe84f80f303b297d35be4b8f63f66443312f4c442cbcf135be4b43593d6043b19b20fe5363f517a13e13a03dc21ecd10bc4fd51ddbe4b9788bc5d44d5e9e3f32f2c472f11cbc65ce0c90d0fcc5f05e41ec0f7010ec50e85f40f40f301e007fc0496dc22ee4f5807f03dc19d21f164723dbe5fecb11f17c07d03dc16d0fc8bc9de4d8f83a3cc1fd0d05f05e83ec1ec0f704738bc5c1f69c8fcccec5f01f01ec0f708f877e3bfa9ee954e8f505397072f11cbc4430bdb110ec69c94dcde0cc84e81f40f707799fe34bcf14363b47fb2e3e97d117ba55ce544f8688d4c1073c5d31111334333c473f1111334c4440cd3153563940b111334c50ccbd0e20c1cec4444cd0ccf130448ccf13b3334c473b1333c6e41dc23ccee4cec1fc0f7087c58e41dc18d4ecd0739),
(600,0xd65f5962e3f547787b5dde5fed583d51be5334bcf12f3c507708b37f52f323c0fe07dc0d43a4f823c23a13c0fe03ec1a73673417b03e23c0fec24e68f5cb8fd51dd783d51be538748f413e07d23d13dc04a4490fcc8f45ec4f7012912123d13d07dc07848f48f04f7087443a23d23c13dc25f594d1ccd3e3d10e90e0bd48f44f43ef04775c4a44841f48f45dc4f43f709bc4f96e3d1dd95d4de48f45dc4f43e41ff0abe75ad9fed5639413cb14f2c6ebae12217c13e13dc19d5ad9de5583d517dd14f463941fe8d3f887c58ed0b2073f13f3c443b110ec443b1391b4782dc0e7f01e511fc15dd4e13dc1ff06e3ee4f194723d6c9551340e39f11310cc0e7c44c4330373c6e39fc16d133f238e7c44c433067555141dd01f9dd85f44e83f81fc1f7057974d43a8f48350fd07b03cc0bd312f4c6eb8c8308f433b0fc07ec21f167fb55447240f3a9ca0d45f0bcc1f41ec0f303b234e7c44c72f06f94e0d5dd8be8bc85f43f83e41fc1ec0f3074b3f32f2c4dcf13f3c4bcf12f3c4798bcc1f40f307797fb55be5334b3f3c6ebae39f113c19d557764d13f2344a45ecbe81f81ec0f304743722e2ece5072f11cbc443b1a7243937317c13b13a07dc1de4d8f407d4393f3),
(600,0x7b039ec0e7b039ec0e7b05f45134506f513e37817c0fbc28f9b3a2d15d88f05f08e88dc3ef06a3d1cd04f94e44f43ec0fc0fb0723d0de04f4ddcdd43f03ec0fb097d64dd314f2c6ebae1e113e07e03fc19d555f46b75114f440e7fa5aebaebae77653913e0fb07e07dc1add45b44e9f51abe40e57974dbaebaebae87347813e07e03fc16c99d555f46b751dd93462ece350e583f3372c4fcf1373c4dcf1b8e7b039ec04908f308f8abf722ed84c78c4f84ec0ff04f3463d1bd0dcc4ec0ff09fda3e6e3d17e0fe4decdcc4ec1f80ff05dde5538d1cfc4dcf149b1cfc2e1223f913e13dc048d4e0fe44f84f706d11223f923c13dc1bd51cd387b5dde5536eb926f041dc04897d8fe48f01ff0abf71bd57553472372398e501cfc4fcf1b93dd3cc1fc1f80ff04d1c98e5093c3a6cd9d0dcc3f43f03ec1fc0e7097d35eda3ed91cfc4dcf123c43617c17b13d0fb07fc1ad8dd45f04f43ec1ff04f38fa458e509fe34ede5f1a516e0f10ec4dcf1baebae49bc07804f81f80ff07f68fa9fe699d5de555b44d163940434dcf13d7e8e354f603f3c4bcf12f3c4bcf19b35392f323c07d03ec2e321c23d14e53e04fb09fe6918b45393fa23c03ec11ccf9b353923c17b03ec11),
(600,0x558d546b86f94d030b3f3235174c4dcc8d45d3180dc0dcc8d71235c48d71b8c87097387247807e03fc185b250c8705b4535639417cdae1367544fc8e7ba308d71bae3211d3c1ae1be537ba307994e43ec3e83e41f706b6639416e0f8b48f45390fa0f903e03c039c19d4fcd7dd13b47fb2cdcc5d31373174c472f110cc6e320c17d4f3b46f97fb2ce7c42f05f36753f3456d1ae1363941ee8c53d81de5534880dc073f12f4c4bd31baeb9073012507f03fc1eda3ee4f198f44393fa0fcc1cd5dda2ed86b65544d1c903ce2f4c4bd312f4c61d23d04f84ec4f41f708748f413e13d07dc0c83012653643a03fc25f594743a1d23d04f90e44ec1f707356146b677955340437110dc443711e612053937207dc078d4d4fe84ef0320c1cd4ec901264353fa0fcc1eda3ee5f59604a54e54dd3e0dc85ef097c9fe69de555134733cd4f22f3c4dd0bd312f4c53cb1472413cb143247334f3a1f1610ec4bcf12f4c4434bd313ce5ba355edf10ec4bcf12f4c4434bd313e8f8e353e5b2f5c4bd71baebae1e313b03fc19cdad9de5fed5516d1be534043714f53e0e8e87b351dd72eebaebaeb926f04f747913e07e03fc1dd64f195b2557d1add44d140e12712217c13e0fbc0e),
(63,0x2033080dc0fccbcb11cbc472f11cbc473f1b84944803f01fc0ff05f53d1d0e1e610b3392f307d07cc1de4d5b27ba7fb)
]
set_option maxRecDepth 4096 in
set_option maxHeartbeats 3000000 in
private theorem cert_ok_45_5 : (runCert 45 45 24 22 12 true noStub 200 ⟨0, 0, certBlks_45_5⟩ 0x10000000002b 0xfffffffff10).isSome = true := rfl

private def certBlks_45_6 : List (Nat × Nat) := [
(600,0x51be5ce935b663844dc88cd2dcc2f41b3077c52d55e0e13428fd472f40f6c4bcc6d712340f6c4acc810bd03db12f40f6c43db10f6c5073031e0f607f03fc08bae39ec078f0835abf712360d5fd48f03d80ff021dda1ea2ed86b65374f813b07f03f03ec08de5f1ab8de88e21f1650e111234c4dcd15f53c42f31b5133c46d44cf11b5c46d7131f1b507f03ec2e39fc1ad94dd2e41ff09fe6928f483507f03ec12d62ece87a617d4f12eb878ceec3ec1ff03dadce83d1334b6206d41e3113a87c58d1112f3133c4ed18e117bb51ce8a6f94cad88d0ddc4e3164bd06cf12f4c4bd312f4c4c7cbd04f01ff01e22f433b07fc04991e8cec1ff0ba6cdad81ff083750498cec1ff08fa53444e97c696b907705b9394ede41dc1ae16f21bae1e61ddc079847708fa878684991e8cec1ff07b987c59193c3a5dd4d99bae1e613cc19d9eed47768bb3a1e91e24f585f56f973a4cf288d4410b2f3035c4ac8d4b730bd01dc1d00df1111074c46d71baeb848c8f07f04ec0fc0f3039dc078b09b37765f7c1d7b987c5878c6f40f307768bb623cc7f06e44ef08769bbabf71783d6b752bf5be5367848ad04474388d01d314b64f7348d01df12b34b71353083f51d5edf4362c9d06),
(600,0xd15e0be88f40f80f701281202fa03e03dc1ce48d441e503d035c1ad1dde1ee2f176757ba55be145b644d4b7300d71035c40d718b447903d47a2fa23d1bcc2e320c079448301e5120c079708fa87869993d60c321c20f4cd481298355754f647a035c26e9d8b447947a2fa23dc24e67f0ce5c12eb98dcbe88e86f306374f81bcc23d9dd5983da7c22bf8433a796c97cd5511111c44471112c6e833a7223a1fc1bc03cc0c830320c1dd18d96e30a3c761f169736b74b91fc03cc23e9a12963523a1fc03cc26ee7f1c618470a7cabdafe797cd553244867810cdd26f93774c8d01dc0df12f4077037c6ebae12323c1fc13b03f03cc0c870321c1dda2ed81291e21d2c1ee61f168f31fc1b913bc21da6eeafdc5e0f5add46f94d9e12b92d93dcd474335204578383db10f6c43db112812237523d1bc03cc2e320114c19d4d321114c20f4dd884a6cd5cd4e08f46f00f3097b3786c4a44888f47f06f06e00f309ba5f7769c94e4be8ae48f47ec0f80f308fa5f46957bb518e11111c444b1111c47911d4af08e80f00ef01244792bc23a1fc1bdc0490af08e87f06f709738b323a1bdc1dd60e1987c594c925f3558e1121be5ce8ddd3baebae1271223382fa2bcc17cd57bb),
(600,0xa448ddda0d53c8fcc3f3063d91ee951e61206752f40fa03dc1074c2b01271e02b60fa07fc0494480bd03f03e81ff041dc0c8306767bb51077057353444a38463a3dae16f21473c51cf1473c6eb849cce0be8af00f706735b255eed412547a3ba0fc0fa03cc1ddd4d18e1138a10fd62f173f3139c4ae9c6f94cbcf12f3c4bcf12f3c6e8f483507f07d03ec23d20d4fe81fc1f40fb0617d4f1281202fa03e03dc17cd9d4fcd15b27ba55ce546f94c43b22b234fcf12f3c4bcf12f3c6e8f433907f07d03ec23d0fe8ce41fc1f40fb0617d4f8b45782fa03e03dc17cd9d4fcd17ba560f544cdbaebae321c04941fc0ff087a93d61ee9583d6b7517d533cdc91d0e2341b8c53e5b4f2234c4fe21f162b3135212dcc0f6c43db10f6c43db1121b4e4adc0486d392b70321c0c8706b5539c23ea7f9a6048ed314b7087c592d8d218dd1e8de47f06f00f309ba762d03da9c91e8be86f00f307beaeeb9073041dc20cd5e07f04fb09fc721f1641dc1cd56cd85354b91fc13e03cc26de3ea7f9a48d23d82eb8c8307364a1ecd3210f6c20f488f423d1bd1bc0fbc25e2bf9e5b26b47775e6cd4e12d11e8bdc8f46f04f80f3097b3786ee3754b8655511100d71035c40d71035c62),
(600,0x3ec17cd4d113a3d15c8de4af04ec0f80ef0478626ce1c8de4af03e00f80ef05fb5bc863d13d8af03f00f80f00ef05f347597d655363d20d44ec4f01fc0f00ef08f483513b07f03e03c03bc078c4ec1fc0f00ef08f413b07f03c03bc25f27f9a83413b83537903e03c03bc2bf2054dbaeb879848306b74f807fc27f9a6763fa07f03ec22ed88f413b07f03ec1ee61f16564f0e97d354d992f4c55ccdcd8e115f53cfcf1bae8f483537913e03e03cc17cd5638463d20d4fd06f41fc0f80f305f54733cdbae8f48351ba07f03ec23d20d41fc0fb063387c597d4f355c91c9eed43b5678488cc473a29be532f4c4bd312f4c4bd31bae49bc0485adc1fc1f80ff097c6a3d20d44f01fc0ff06f687c5a3d0af04f01f80fc0f3077593c663d0af04f03f01f80fc0f307778bc5d13a3d20d4bd04f03f41fc1f00f3067673952e8f45722b613c07f07e03fc22ece87a47893d61ee953ca10bd312f4c4bd31bae41dc107701276b707fc25f1a93c64498cec4f03f01ff07b9598e1138498cecbd04f01fc0f706767bb50f2841276b73bb07f4f2c049dadc4ec1fd3cb01264f613c4f22bcc2e1271132fa2bc13bc1412633b2b613c13b07fc0f38a107951e91d4bd03e303f3444),
(600,0x8353b807f23c13b07dc14e4be88f04ec1f7053923c13b07f07dc22ccee08f01fc1f703b823c07f07dc21ea2ed854f83d521d0ee01fe6cc8f48f04ec1f70a8d6b74f823c13c13b0fc03f03ec14dda4743883f30f6c4fcf18f483537913e13b03f03ec2e41cc0489add3e01fc0ff09fe698d154733cdbae41cc0489add3e08f01fc0ff0698d153d1d0dd88383db1bae41cc04894dd3e01fc0ff09fe6a3d12dc1fc0fc0fb087a8bb60f361ce0d4be88f04ec0ff06b737620e572472519e121203702f34f2c478c1fced4bd04ec0ff08f48353792f413b03f03ec23d20d53c84ec1fc0fc0fb04733cd1276b707f2f413b07dc1cd12e24f197b93844f22340f6c4fe0887c583d91cf10f6473c44488d31112c6eb87888f00ff01e303fc1dda2ed86735b2560f5add44b622e573777534234461ecd3843f55c448bcf13f30f6c44471bae321113c19d55638452d8d3210f80f607fc17d59d96e0f83d7bb5081209b323c07f03e0fcc0c84edcbe83f30321c20f5adc87bb523d0af00f86e83f00ef08bb77662ebae1291e21d3c20f5addeed487b3483f55d3c81e3158bcf1534234638452d4e2f4c4bd318f44733792bc03e03bc2e1221132fa2bc03ec1eed48f483537913e),
(600,0x3b797c697634560f546784880f6c43db10f6c6e41cc04854dc1fc0ff097c9fe6a2cd7e0ee81fc0fc0fb087b5d8d121e313b0fb07f03fc20f5add2d8853623d13b0fb07f03f03ec12e24f25f5955be14391ccd3cbcc6d712f31b5c4bcf1bae8f483513c0fd07fc0c8306b47775d13c488be8bccaf03ec0fb06f8355e12d8be8af0ae46f06e3093972e3f4478612bae8f483513b0fb07f03f03ec0f6f8351d12d4e2f4c4fd92e1955eed42332842f31b5c4bcc6d712f4c6ebaeba3d20d46f01ff09b35b65381bc07fc1b5395374b90fd07fc25f1a5f255244fb91d12d4e286d4bcf12f3c63ce0d4be8bcc0ff03849c488be8bccaf06d70284a0ae54e4be8bd04f309fe697c956f834bd31bae8f38355322fa03fc22ece6f8351e0a6b34b360bcf13b92bb78bd0adb14b8654108d04cc3db13f8221f1680dc04488d312f3c6e8b323d23c1ba07f07d03f03ec0f474392d8d20bd312f3c4bd31bae41cc04894dd3e01fc0ff09fe684801fc0fc0fb07b693c97d663d20d41fc1f40fc0fb087a8bb615511ccf38d3f3c4bcf1bae41cc0c8705782fa13ec24e67f1c614e53e0be84fb08fa9fe699d55466cd4e4fcc8f06e81fc1f40fb03e0f54361cc1fc8f48f04ec3f00ff0),
(600,0xf43f30a3e3a5eebf916f66f353853613e0fd07ec24d1ae213b4c4fd62f174c73786c4331baeba3d0ed87e44f01fb0afe459da1e8f8bb3843314f734743593d60dd07db13b959ce543732b3c47d14eca115e9e373038c4fcf13f3c6e4f78f41ba07f07e07c03fc0f6b757838710c077c44301df1373c6e7f45781ba07f03ec15e11e01fc0fb087b8bc5cf4f71c498eecde40ff05f43f26b71f8399d5545be0d373c4fcf1baeb8c87040db4492dc22f176755513dbe13dcd1d036d122b7012387407f07e07c077c15e076b767c39ce58f6410cc6ebaeb926f087347807f07e03fc24f58a7c4d7d116763dadce10cc53dcd1d5e9e10c4f21f6c5683d504381df13f3038c4dcf1bae49bc047cde41f80ff08fa93b9fe697cd367544fc8ebae49bc1adc7ec1ff07f68fa93b9fe6a0d55e07ec1fc0fb07f987b8bc5d9d513d3dcee07038c53d0fe1635ee9553563940acc4d484b730bcc6d712340f6c48d03db12340f6c6ebae32111ac0c8706b47775d5498e11b91d12d4e8f43bb5390fb07f03ec11cdbe12d8d67683d7bb50f2882f40f6c4bd31234c48d31234c61c88ec8d06f44f03f41ff0b8c870777444984857e01fc0ff0474384888ec6f41fc1fb08779fd6ee474),
(600,0xc51d967395107f93ced313b4c6eba6ccee84f03f01ff01e333b07fc23d13e0cec1ff097c699d1673951bd5347241fe4f57838ad07100e0cd43e31473335074c4cd43e00e313f3335c4ed3110ec54d507f95781d5c8fe4ee8ad84f01fc1f80ff04334781f42a1e8f38493d626cd1e8ce41fc1d01f702bc8f41391bb0fe07dc23d04e47e46ec3f81f702b41d08f48350fe0743f91bc07dc1afa73350f8c4cd43e31335c63d10e44e41fc1f40fb07f93cad07124f581f4c41d31074c41d31bae6f65f513d07fc1add5d84f41ff097c699d55638291e8dd44f41fc0f7097b7f92b41d1427f4f114e1b1375321f6c5610c3b42b3038c4e4733322b4c4433110cc63d20d4cc83f81f40fb06356f8739516d109b35f72bc3321b813a07d03e03dc10d1ce8a3b42b4c55ccfcd1107dd387b362f1710e07703bc44381df139d0773f6c1ad51e8edcce06ec4f00fb09f26b547a3b73381bb13cc2e39dc19da5f0f6b547a1bb07dc20dcfc8e4f79fe3476a3d20d54d0fd8ed03ef09b37b45365343b41f9077c079788bc5c4331baebae320c26cded0ee84f308bc5dff53419d9dfcf3843314f734747eac43b110ec54dc3f94e14d87f43f41fb08350fe53847a0fdc03f94e0edc3),
(600,0xe90d8ce04f03f80fb093b68ecd6dd010ec6ebaeba0cd5e0fdc4f01ff0675567f11a3d5b740f10cc50ceafce354e53e9c1f4284373038335c4dcc0e3110e077c4fcc0e31373c6eba3cd1e04f41ff06f647813d07fc27f5b6b713d07fc1fda5f27f9a6755b6461e8f4f71eeba1cd1e01f80ff047807e03fc21e27f9a7765b44d9d513f28bb1f838d550373c4fcf1baeb8e7f01dab847eec27f9a67555187a3dbe13dcd1e9c91e01f4edced86e81f80e308bb384313c87db1590d5ce5410433110cc4433110cc6e8f44f62bc1ba07d03ec1be0d8f44f703e2bc1ba07ec1dda2ece5b255473a4c42b4c54d4ecd0335077038c44d074782a4f584732b3c473f1473c4fcf13f3c63d20d43f41fc1eb0ba3d20d46f01ff08f46f633907fc27f5b5473e3d20d4ae83f41ff04d11285370fd07ac1dd11d24eda4f2c51d966765107f93ca3b42b3c55e0e1d1ccacf13f32b3c473f13f3c6eb8e7f01e45f507fc21de7f5b55139f1cfc1bd5340a8f23f33f93ba2b307f07ec0e8f43b73381bb0fd07fc11d25f1a4f33b4c4ad994f23b4137c5673950f473c4fcf13f3c63d20d53cc4f03f41ff08f48353f30fd07fc2e320c0e3ed124b70aff75bd53320c1bcddd53cd565ad114f2),
(600,0x53833b07fc27f68f9b5a3d0ced3dc1fc1fb08ba93c6503ce7c43b07744791fd1fa07ec0e7f04f747907fc27f68f9b4323e4f195b6463d03f87f47d84f03f01fb08378786944d5e0e3201b813ac0e7f039fc0e7f05b64508f48353f73781fb13a07fc1b3e9c9dd9add1e86ec6e04f04eb06a3d20d41fcdd47e86e04e80fb097d66ebae39fc20d51e50e83f80fb097d65be145b64503f2578393dcd1cdcc0e3110e077c4fcc0e31373c6eba0cd5e0fdc1fc1f709fc44f4f71d036d120b70abf1f83a3d0fdc6f03f81f40e308b74f47fa59add1e90dcce03f81f40e307f693b9fe68d568f5053970fcf13f3c4e7c44f039f113c0c7cfcc1fc1fb039f113c1bd9644fa7277657653747a33813c07ec1abaeb844e3d13dcce0af01fb077555344fda4f1950e373c4dcf139f113c0e7c44f039fc0c83012133b07fc25f27f9a7fa593cd13ee4753f697d65550e7c44f039f113c04a0de4edcce04eb08fa9fe691375c479848044f0b879848301e6120c23d0cef08789fe696515d517f74e4f25f593f238dcf1baeb8e7f08f45775763792bcc1a6755535b644fca8f8e5386cd40db4782dc0e7cad86e03fb039f2b61b80fec0e46d1e0b7039f1cfc19d8f3744d1510e9add1),
(600,0x3f697d66e3f44786156f87bb50448dcf143473a4cd3b5488cc7d0a1203303f32b3c4dccacf13732b3c6ebae41cc0e7f0737594dcadc1ff08fa7f693b9fe69140f10cc50cce39f11310cc10d1ce932b3c51d4fda5f5955be1434a1cfc4fcf13f3c5fd23d0af03f46ec3f81eb0bae49bc14dc6f01ff05385371bc07fc1b8fa7f693b6953c49848073c7f47ec6ec3fb073a4d1baeba6cd1e47f47ec6ef077555ce9344fda2e994f2c51d965102843b1baebae39fc04a44901fb08fa837878699d9473a4d6d913d0cca578387d311f4c47d311f4c4c7c7d06f01ff07345371bb07fc1fd14dcce41ff04342a3ea7f9a67555be145b644f10c1f4c55e0e4f73471cfc4fcf110ec443b110ec4e7c43b053747a13c0fe07ec21e24eda8f44f743a3b23380fe07ec24f195b25544d038c80dd4cc86e04eb08f483543a3731b813a0fec0e7c44f0b8e7f05b44ce7c44f06f85118f443a37513a0fe07ec24f193f23903203793321b813ac19f65a727766b747a3383321bb1b813a07dc1a34fcf13f3c4e46d1e0b7039f1cfc23d20d53dc3f41ff0b8e7f07755473e0d53dd1e43f41ff04d18ba64f53747a4363381fa13c0fec24eda4f2c51d9651010ec443b1bae39fc0e7f0123),
(600,0x1fd0fc07e03fc07847f43f81fb08f47761fd1fbc28f6afdc67458fc907f37763b20fc07e03fc29f16e6bf9e4b25f4460f5add4111c44948f48f07e43f00ff012523d1f913e0fc03fc23cd1e04f83f00ff01253ba13e0fc03fc1fe575324914f923d23c1fb1f90fc03fc28f9b6b723c23a1f90fc07e03fc14de5f1a87a5b83ddda2ed0e5820ddd35783873f3c4dcf1373c4dcf1bae7f48f40fb07f03ec16c933cc84dcc4e80fb05f4460d0dce0d4de44e83ec0fb0afc823d11d4af04e83ec0fb03f693c97d6556f850e34438ad3110e2b4c473f110ec4e46d1e0b7039fc0e7f06f55d1c99d8f8f443a3b413c0fe07ec1fda0de4eda4ce10dc5fd23d0dc8af03f83ec0fb0675453d1be0d5545b74043b12b4c4ad31373c50c8f5b938d53b7843b110dc4437110dc66cd1e8de4af04dc3ef01ceb8c2aec047c4f04dc1ff03e3e17d2afce675564e5be1eed49fc44d4fa70ad312b4c443718f43f92bc13c1370fc07e03bc2eb8e7f039fc23d15d8af309fe6975b2559d9be1eed443435dd9ce9387a3e2ece4786073f110fc443f141c1d0c2e41cc0c8305b757807fc24e67f1c7fa59141c10fc16dd03ce7c45043f073687b5e6cd4e51e8af04f04dc3ef08b99fe6ae475),
(600,0xf5efab1264361fa13e13c0fec17d23ea4eda5f63f323a1fb1fa13e0fec24e67f28f5c83d512c91639404413cb13f85883774c4383db10f6c43db141dc1077041dc12d8d83d223cc6f51e08f43f01ff087a8bb62e11e8f413b07f07dc0d8f43f613b0f607fc20f489399fcabf72eb8c8301e007fc27f2afdc8b34b847907f03fc25f5963349fe8d7b9238597d113c437110ec6e41cc0c8707b97fa59dd91e44f84e80ff093c97d657d113f2360f58e484b34043b13b3c63d07ec7e44ec3f01fc0ff0b92cd1c98e509fd5b83e0f48378a3e6c43b13b3c6eb9ad43f01fc0ff04780fc07f03fc22ed85b54a3e97d1143297c3dbe27f8d8372376941cec4443110ec44984804387f46f44f03f301e612010e13c0fcc04804f83f301201bbc12e10e86ef0651c90978a7cabd79fe5777477623c1f913c0fe0fcc28f2bfdd83223c1f91bc13d13c0fc07fc26eeafdcb84a4c6f01204f723c07f03fc24f196b723c1fa07f03fc24ee5f1a4047c4388f08e83f01fc0ff097b457d67f68f9b496e0f3b3c47847388f07e41fc1f80ff0ba3d13dc1fc1f80ff0321c23cd7d81ff0abf71bd5fe574873a3d07e41fc1f80ff08ba41eda4f195b83e3d1dd87f43f01f81e00ff08f4776),
(600,0xe58baebaeb87844f84f43fb08f413e13d0fec24ee7f9a5f2675560f5be14458e507fa34fe1610fc443f132110fc07995d87ec7eb032110fc15d92e48e83f709b357643a23a0fdc1097c68f64c855cd1d07e705e3d15d83f57e04fb0b8c7b06b55760fdc25f1a8f41bb0fdc25e1fe573da4303f2afe4501255765731fa13ec23d8fd99abd7a3d1bcddd94d11d46f41ff0b9dd91dc7ec6ec4fb06754443e3d07e87e44f03f70aff3eaf90a3c75cd19c81fd2d86f46f04f706775785384b61bc13dc11e55e07e44f44f03f41ff03e3cdcc94e12d8fd84f84f70abd7a99399bb72e3f443962e4333f859583d50dd922073f1111c444b1111c55cd13c44b149b112c2eba3d13dd2e06f44f41ff08f44f71bd13d07fc21de7f5b5528f44f74b213d0fd07fc1eda0f548ba650d88f48f07e84f43f41ff08f443623d1fa1bd13d0fd07fc1293b97c687848f48f04f41ff0b907701221bd07fc21da6ee8f5c547844486f44f41ff083d5124b96b723c13d07fc2e1e6c15e13e08f307151128f41bd13dc1277483d524ee5f1abae8748f413d13c07fc1eda0f54495ce2e996f57f95cf3f3c6e39dc0c46d124b708ba657cd51231cf23c1fa1f90fe0fdc0f1e64731fb1fa07fc1f),
(600,0xe61ed76344a2e907b63d1d65f59433c50cf18f48353f21bc1ba13ec2e320c0c830123b477adc2bf9e87a610320c18d10c925781ba13ec28de4e50de7f1c89dd07f06f06e83fb0938979aff756dd4dd2d46ec6e81ff08fa97c9fe699d513d7c9fe9655be1436ebaebae49bc21d23d10e04f41ff06f453813d07fc25ee7f5b7f95c48d1e47e44f43f41ff07b68ba647e84f43f41ff05f47f68fa93b97c69551140f7f48f453913e0fe03ec1073041cc1073041cc1077073457807fc24e67f28f5c5544506b553923a07fc1ad50d88e84f41ff0425f27f9a3cdd71375c63d0fd8dd44f41fc0fb08ba40f97d666cd7dd4e44f87e41f40fb08f413e1f913d0fe07d03ec23d04f87e44f43f81f40fb08f44381f913d0fe03ec07887e44f83fb01221f913e0fec27f28f5c6b4454d87e44f43f80fb04758ba97d65551087b5eebaeba3d07e46ec4f41ff0877675565ed1427f4f5386cdbaebaeb926f041dc20cd5e10e01ff0a3d720d1ecc4f41ff097b9fd6dfe61ed76b513d0fb07fc1fda3ea4ee5f27f9a67555140f354f60baebaeb84891e06f04fb01291e2c22cd5e04fb09fc71fe578f46371f91bcc25e6bfdd6b55391f907fc23ea5f27f9a675560f5be14461e8f350),
(600,0x4d18bb38d43960fccdcb131f3f33723f607fc043b1baeb9077067555142e4744323a1ecd8b29b34f33f93b423c0fb07fc135e3d1cd03ecfd86f04f41fc0ff093970fcf1373c4dcf1b9fd48f01f40ff01233f923c03fc19cd77764c78c1fc0ff05f46754f34558bb38d87a4396073f13f3c54e0fdcfd43f01fc0ff0472639428f8e3789fd6c73f1373c50d8fd88e84f43ec1ff093b63941be27f8d3b797c6945b83c43b1373c6ebaeb926f08347f237913e07e03fc24ee7f9a5f3675556d13458e5010d373c4f38d53d8073f11cec444313f3c6e41dc107706735c4984813cc6f41ff07f693b97c6847e3d06f44f03f01ff05f59fda3e6c47c8f04f03f43f01ff08f89bba3dabf713472416e0fbae49bc19dd1e41f80ff07757b693c657d115b83d3c90ce0f5add4111c4fd22ed0e5854e37648810fc443f110fc507043f03f4c507443f0735418bae53713e13d0fec23e917f6406f54dd1e90d86e81ff097c3ee1bd53747a1ba07fc0f7f673943b927f9ab8e7cfd00fb03ce7c43f06b4463d1ecd0e07e46f44f80fb078475dd91dc7f03f81ff06b4979744f95e14d4de47e44f40fb09394b6721ed7baeba3d12e04f41ff08f45764b813d07fc1a8f413d07f03ec1f),
(600,0xf06f305783f22b91f90fd07fc0f9bb499dd5e15d55cc8ec7e86f303f66559394fa713c90cf13f85a0f5eed4112c51e10e582881cec473b110ec443b1bae1e11fd0fe0fc07ec07847f43f81fb0674597d11407844387e41fc1fb06765b83ee478439620f5addeed473a4d2d4a215e0e1f40f6038c47d03d80e311f40f6038c43d80e31bae41cc0e7f039fc1dd55e0de8af30764e67f1c58de94e54dc1ff08fa8b99fe684523d20d41fc0fb07367f987b5d54ae4b557839fd23d14e43ec1fc0f80e3083d4b65b8218e1eecabae41cc1ad41ff07f68fa93b9fe6a3d14e50e01fc0fb07f987b5d583d5b8639212c8ec8ad1010d0f6c55d4ada5f596f85113d3dcd1e0370baebaebae49bc1dd93dd1e44f81f80ff093c656c955f46b751345039fd23d14e44f83f80fb041cc1073041cc1073041cc1077012137913ec27f28f6afdc5544d140de48f08e86ec0ff05379fe68e7365360fe3773750fc03ec25f59473c4ed31baeba2cdfd4de48f00ff067355add44d1cf15344503a1ed7374c53cb1baeb8c870675557d1add4453d107b939fe96baebaeb926f08f457757637913e03fc1a5f3675556d13450a3e394e1b36ebaebaeb878c4f84e80ff0675557d1addbe14776),
(600,0xf43ec1fc0fb05773e2ca9ca6cc9f03ec3dc0fc0fb077ea8bc898f407b43a2b613d0fe0fc0fb07903ec25f59275372c4bcf110dc51d0e2722d4f60275372c4bcf110dc51d0e2722d4ede4f44b6356dd8e50335207d0a12037080dc0ad312b4c4ad312b4c6eb8e46d122b705b24d0321113c19d5be0d557d1add444e7f48f43f31bb0fb2b60fd07fc0fccdcb13f3c6eb8c870321c1bd5755347241036d122b704326f8359d9add4396e0f10ec4ad312b4c4dcf14325b83ce354f6010ec4ad312b4c4dcf14323d6e4e354ede10ec4437110dc6e9b32b723a0fb07f07dc0f123b843ae30abb06b7abf3a4e60f5be1eed49fc44d4fa72ebaebae39f1d3c1addbe1eed477673a4e1e96e0f8bb38d4784396073f13b537648a2073f11cfc444313f3c6ebae41dc23d20d53dc6f43f41ff08ba6507706736f57f95dadd3e13cc6f43f41ff07f68b993b69573a4d210f3f3c51416e0f111c444b1bae321c0c8705f55775380fec25edb5c4987ec3fb08b98fa93b69fd66cd1e47ec6ef07758ba6554a3d11cc7f47ec7e86ec3fb04b24d140c8473c7e43f41ff08f44f82b91f91bb0fd07fc26ccfccae47e46ec3f41ff08fa45a6763c43f15f653843607f5781bcc04a52d8ae47),
(600,0xd08f03f0fdf01e00f9c0780bd41fb0399e1fecb6b949510f3f3234c513e7da2110c44431baeb8c8706b683c7fb55be53678491d0e2cffebabe744403df1baeb9077039fc04955d8af03fb08b98fa69ee1755be926794443b15773d3d8e2f22443c423110e108c65cdcc92d8ee0ec8ae43f00eb0b9ccd2d84f03f41fc1ef03d1d09c99e0b9bb4aafcea3d4fa70e46d122b70391b448adc2e321c17d19e514f638910e0f7c4c7c4383dc1ff031f10e0f707fc1bd574d9d8f3211082b62340fe0f907bc0b2f6c6e1245384f84360fec23e99e512f2266cdad8bd48e83f43dc1ff067697c3cedda5f653823a07b2b60fec04203df125cd94e0ee0ed0ad88cb06b7abf3a4e68f53e9c1cfc443f132110fc1ad9fed51e31102f52b90fe07bc1be532c44b1b8c870321c1ad17553c911261211cf27c13c07fc0f2f26fa263cc1ed2d8fc8ae43f80eb09bba3d4fa704481e713f62f864ecd283d7bb523d0de01ecdc84f43f83ec0fb010dc6eb926f01223f913d07fc048d4e0fe44f41ff06e1ed78f457637813d0fb07fc27f9a54f49bc17d0fc9adce523d0de04f43f83ec1ec0fb03f33b42d1275c63d14e4de43ec1f80fb0ba3d1dd94e43ec1fb06b7515d513a3d0de0ec84),
(600,0xc6eb8e46d122b7063845adce1281222fa0fb0f803ec1be5fecb1284f60fc0fb0f903ec1fdd1d65f595b255ce93344209d44db1244471111c6e41cc17d18e19e515b56b74f639be89112108234c4b37648c7c4483e01ff0373c478c4ec3ec1ff01e33f313b0fb07fc11392d8d3212f50f80f607f07bc0b8f23f95383f70f90f80f607f07ec1b7345f60fd0f80f607f03fc2eba3d12d83f41fc1ef0498e1187323b0f807f07e07bc2afce8f40fd0fb0f807f07b03fc12d8d2e4e53e9c3f30f6c444b19b32b90fd07f07b07ac23e98e118f43780fb0f807f07b07ac12da7f8d2cede5f1a1360f6c4447149bc17d1add3d8e8f453937827c0fb07f03ec13cd2d8d63844bc95dc96765b83e0f5eed410fc44431baeb8e7b039ec26cd5dd3dcaf08f306e4f192bc23c0fc07ec1fda2e65f1a1219b33f92bc23c13cc19cdbd57553491c8f3aeb8798478ae4bd43f303ce1219b323c2bc138c1ad9fed532043813c13807bc25872a726b74381380fd07e07bc13e5b110c443cfcf13ced112c43f187343623c3b20fc07ec0e7b45f713c2341380f907bc0b7754b83b20f98357747725f4c2083367547723c07e07b2b9c20cddcc8f04e01f84f3077423c0fc3f713c07bc1fd1d),
(600,0xc25e59d5550d39f275c19e5be894528357733f22b613c0fd0f7c2bfcfabe749d71275c478caf11d03f83ec0eb0375c6e8f483537b0fe03ec25f4d4796fa2595128f48353f22b613c0fd0fb0f707fc0f8bc5c43f110fc49d7110fc55dcf349a3d53970cd3110fc6eb878caf03f81f306b67fb559e128f483513c0fd07f07c07bc12c99d8f7395113722722c43c427157a53b78cd09cb153547893d60eccc112109c49d31109c4427131f33513c07fc0e7f039fc23d10e49f01ff08b997c69833225eed449be4b8f48353fa33413c0fd07f07b03bc09dd58f48353fa3f913c0f707f07c03bc1bd4bd571380f7c54d993c424fcf139f4743f30fe0f9079c0e7c73c3e70b8e7f01255385762bc0fec21e1a563d20d49f04f03f41ff05773cbc898f48354f743a3f33380fe0f9c09e592f5c4e7cfd43fb02f267925ad15ce2f1731eed44b26384473b1112c6eb907706b67fb559e128f483513c13b07f07bc12cd9d9eed45f53c44313f253463845be4b33327638dd1ce935b740fcc3db13f30f6c43db10f6c43db1b9077012023c07f03ec24f25f598353fa23c07f07d03ec22ed835077063467837649fed55f56f973a4d6e0f47438b1081360f70f6c49234c48d31234),
(600,0xa60d4be83ec1ef05b56fa48fcc939f38ac1dd89d9be53a722fa13c1360fb07e07bc16ce0de7f9a3762fa27307e07b03e03cc24e60d53eaafdc7bb50d2e2ece1362b6138c5911210cc44d83df1112c6e8f42bc27c0fb07d03ec16d5be928bb4f63843314b45773cd2444b1112c63d0bd4ad84f01fc1f81ec0f308f43fa2f513c07f07e07bc16d59e123e2ece3722722c727157a53b7872715394fa724f4c47860ecc3df13b30f7c4ecc9cf13b3c61d23d04ecaf04f41f40ec0eb0ba3d0af04ec1f81f40ff038c8102707366786fa49ee21ed78f40fc7762bc13d0fb03b03ac25e6af9d26eb926f08f48350fd07fc1cda1ed77bb518d19e123b22773dad9fed534b3b3275c49d4bd3132027513d03bc0bd313202f413dc1ee0932027503bc1cda1ecd5ddd5dd09d5dd84f40ef05f7abe74bd312f4c5070c27039f309c1dddee21ed734957b7cbd312f4c6e49bc0488ee84f80ff077787b5e8f8e1235382bc13d0fe0fbc0ed1eed47fb54d27a6cbd312f4c5ad9adc4f43f83ec0ef09fe35be898fa5768b9699e122c43cbcc3df13b23d8e1110fc4cd3110fc6eb8e7f067555239f10fc19d8f51134e7c3dc1e40eb0249d711267732bc07d2b903ac2ebae7733782bc03e),
(600,0x5764b93792bc07ec1a557d1ce545b54913f238c2f3c4bd31baeb87801fc1f80fc0fb01223ba07f07e03f03ec21ed77fb5545b5491ccf38cc8b3752b6138c59349d49cb1275272c49d49cb1275c6eb8e7f08f45752bc27c03ec25f595f72bc27c07d03ec21ee2f1754d39f275c17d19e51739323ce0d43ecbe8ae41ec0ff04743326782d45b56fa48ebaebaeb9073012153707f03fc25f27f9a5f4516d5be9267944e3443314b430bd313733322d5dcf24bcc3eb10f7c43df1275c4fccd2c727157a30953b78448dcf11110f7c44443df1112c4447157567946e4734b45773cd3091122f3c44443df1112c4447157544fccd244471112c44471573457d4f37227230ad8ac81e714b865be4b3f32b2c4430bd313f3c4fcf1b8e7f05f467544fc8d323cd3e0be8bd4af0ac83f304747fb2d6c957bb51074c2b010c473c51ccacb13f52d71cdc4cd31375c4fca5f4d30be24f1910cc4e7cbd4ae4acb06782d5c91c9eed45b54a0370111c444b1111c63d0de4de0af00fb039fc15dd5d92e4de4af30694c925f36757ba556d9135fca3d0fccad44f03f01fc0ef05f53729fd3cc2f9a3e6c9d8e73a4c44b1112c444b1112c4fccd2c93f4136c4fd04db13f4136c4fd31b84),
(600,0x3cbcc91e4e68f5c508d00e31234038c6eb8c8446f01222fa07e03fc1ee21ed753643a2fa0fb07e03fc25f597fb54bb8bcd5e0749bc17d15d4bd19e516b75093f2398e50234c49d71275c6ebae1291e2c23cd6dcee43fb0704a448c46f08b8a3e6d7c9551047438b26ebae8f45321fb13e13d0fec1140b275c4bcc98f35b83b43b91f307e03fc15e0e1c9d48df12f6c49d712f3247cf15375783879fe680e01e71079c4dd712731d7dd0e8ee41f81e40fc0f80e3093c38b97d648d311f3038c47439609d71038c49d71baeb8c8701e113ec28f6afdc8f413e03fc22e25ee8f9b6b7519e51639415e0e2475fb2fc85fe8fe162340f7c43d40e310f7c4437157838bcc91d4f6080dc22ca6cc1fc8f48f08d03ec1ec0f80e702f3c44371474abf3a2d0be8bcc8f03ec1ec0fc0f80e7093983d51c6f92c9d71275c62c88f48f04f43f83ec1ec0fb0b907306b613e13d0fec23ea7f9a12912213d03ec1dddee21ed783d515d5163941be4bb91ccbcd5dcf3b626eb81fc8f48f04ec3ec0fc0fb093c39be4b0f7c4ed890f743a23d23c13d0fe0fc0fb0f903ec18e50234c55d4fcc9e517f797d653c84db14347fa3f8587dd34b634cd483342f4c60370334c6ebaeb8e7f08f4),
(600,0x4ba6dfed567944b24743960ecc8d04d80e31387383df11cec4447110fc443f187227c23c13d13c13807fc048443c9f08f04f44f01ff0679460f545f56f94d8e503b3c51d13d8e2473f1112c4ecf11251201ce23c0fc07f03fc17d5be536b6639411d0e2777fb54b1cec443c4db1111c443f187227c23c13d13c07f03ac21c89f08f04f44f03f41ff04b2461d23d0fc84f44f01ff06f57b87f95e1d23d07e44f44f01fc0eb07b68ba47965363942eb907308734b747807f03fc22ed86fa497d19e51b92cd1c98e506b74f63a0f542473f12773b854bd475b83c8d03df10f5038c43df1baeb926f041dc21cd1e01ff0939abf723cd8d11e01fc0ff0a3e6e2ed85f46b7519e513d5e0e2f32472750f5c478c4f81ecde03fb041d0f5c10743df02f32476b63782f623a13c0fec10d8de08e84f03fb0275c4de09f08e81ff097c5773c9b95d89ccfd4b1e7f9a8f407b3f63780fe07903ec0dd43d710f7c4bcd1e498ba1e5f592f3c44984f8de07e43f81f7012613e3780fe07d07bc0fd4b1c78cde07cc3f83dc1e707b8263d07e4de0bd89e03f81f704749fe6a1ed78f413e07b3780fe0fb07d03ec23d04f8de03f83ec3d41f40fb0275c63d0de09f03ec1fc1e40fb0577),
(600,0xd97dd0cc4f9ddb01222fa2f707b03cc08e9dd8be89e01ec0f3040b8f203c7764b243223c1fdc13111c44a4488be8bdc9ec1ec0f302d0faaa3c763cd2e44f81ed2db097323a07b4332780fec104b94b64b243227b23c1fdc13110c44431bae27b23a13e03cc17cd3444884409e03f80f306b641fed52d4e64111c444b112753923a13e07b03cc2e12712213e03cc17cdfed55324d12ddf10f689bb71be92112c6ebaeb848c8f04f43fb05f36b67fb5545b46f94e2e904b82d1e59247110c44431110c4443141c110c11cf1bae320c25ce0c83fb09bba3d71348c80443077745ee105cc807470320110278c1097347373357823b13dc1c7337745b82f727b1fc0fec1d87c5a5cd2e60d5acd7d08e80f309b74366ae4f94ba6ee4b847965fed52c91d4f60111c44471111c444b1111c6eb8c830320c25cd8d56dd5e30721f169738354b923b03cc23e9a121b4c5adc29f2bf9e77523b23a13ec04a448f063557813ec1c12923bc1ed63e9a87c5a2da7ee8f1d4d2321111c2e321c0496d126b4462dc24e5c4c496d392b704f24a3e9a77553927b23a1fc13ec26e9d1271135392fa23a13ec12ce1f1683d52eb8c87012712213ec21da6edc6b483d5125b24f37775ee4f9),
(600,0x10cc50744330b907705374b727c07fc25f27f9a3c4323d09f07f04f80fb093d322ed841dc18cdad4cd9fe9648db907706355b6312ccfc9010ec4ecf1b8e73087347807fc20d62ed88f413b07fc20de5f27f9a8735b73b907fc18cdad5fe96490c8f364e4ce6afdc10dc63d0edcde09f04f83f40f705b6739325ee8f92e9b5f467945424cccbd07cf13f52c73b13332f4c4fd4b2763774d5e0e1c4431110c44471112c44431110c6e41c113c17cdbe531e113e13d0fec16cd3c9be926b67fb5546794502c9110c44471112c44431110c6e32111bc21d23d07ec4f84f707775d6cd9e121231fa13e13d0fe03cc17cd2c9be536b67fb5544502eebaebae49bc04904f84f43fb012453813e13d0fec1b7f68fa696c97cd5513450b849d4e4bdc8e84fb0465ce1c8bd89e04f43fb0424c97d8bd84fa6ce3d0beb0993cb14f2c44904508e84f84f43fb012447323a13e13d0fec04908e84f84f43fb012912423a13dc1dddee1757251345087c5aebaeb84908f08e84f40f3012423a13d03cc1dddee17abc52bf5345057b7eebaeb95dd4e04f84f43fb011457753813e13d0fec166b67fb55497b4504f96cb111c444b11e411123a13e07b03cc112cc841ed0cd0c89e30415),
(600,0xd95512c9140794440ce04e43e81f00f701e51103381390fa07c03dc04431ba2d20d15e0ce305f3461ce0d10c84f41f306b641ee951e51113383350fa07cc1ce541291231103381390fa07cc28d58f648e0304413cb1112c53cb1ba3d0cec4f41f00f706b67ba554cd2411d8c87c58b7756b75b847713d0fa4f6c1dd5ad04f43e93d8be8bdf04f21f6c562c4490cb1112432c444b1b9dd01f00f40f306b67ba55ad03e81f00f40f309ba7395101107743381390fa03dc17dd6d9130ba3c484471111c444b1774a723381fc1390fa07c03dc16d9130b43eaa7edd112c6ebaeb8c8305f36b67ba558d5ce545b48ba40c4b82d1e59244401ef111007bc44441ef111007bc5a430b8c7708f44383381fcc22f175b3678484423d20d4ce09ec1f305b6679455ecb635abc739510309afd7c4431baebae8f48353381fd0fe0fa07cc18d5ce5497b5b6679450312e892f96cddd310f0f7077c43dc1df10f7077c43dc1df1077c50741df053853733827c07f03ec23ea5f1a8f483513c0fd07f077c1ee1fe62f1767926e39fc15d94dcde01ff097c9fe6a3d20d47ec1fc0fb087b8bc5d9d4d4f37ba277558d5ce545b645010f077c55d09d1230bd4f1ccc4733110c3b3c49d31),
(600,0xd544a1ecd1e61fb0fb03dc1ddd1422f17a721fc6b747a2f607c03e03dc1abaebae8f48351fb0fe07c03ec18dd2afe450355e9ebaebaeb926f08f37360fec1bd24f586b67ba557d92468f50354e5c32ebaebaeb907706b65371fb13e0fec23ea7f9a8f48351fb13e0fe03ec21ee2f1763573951245034c57b7cb375138c59275c49d71275c49d7139f2750fe07cc25cd4dd1e90d83f81f30b84a0783012253737b0fec177f654e7f05f4575467f8d6ae8f48356770fe0fb03ec0d8ba479650741e705f857a798d5ce546fa49032ebaebae41dc0c8307777b85e3d12d84f83fb0939635a3d71ad955124501e547a0fa07c03dc21ce9c9adc3e81f00f701e547a0fa07c03dc07951e83e81f00f701e447a13e07cc0c8306b67ba558d5449141dd51e8be87f03f83e81f00f7076ebaeba3cdcd83f81f00f706b67ba552468f5053970cbaebaeb9077039fc1dddee22f17635abc739512450315edfbaebaeba0d55dd1e8bec4f83f81f30558d5ce5497b450312e9bb92e11e593732c94331f31f6c56110c44431111c444b1bae391b4782dc1ad9ee95635739512c96d9140c2c4431111c444b11e51103381390fa07c03dc16d9140c111c444b1bae320c0c830735617cda),
(600,0x8044b0320110c15d5140d1e51122f70fb03dc22f17a726b747a3382f607c03e03dc1a110c44471baeb8e770635513afe450744430637497e10355e9e110c49d71baeba3cdcd83f80f706b67ba5535f6484431575468f50354e5c310cc9d71433275c44413cb1112c44471575450d0d4cc87c584431110c44471110c6eb9077083543837b2fa03ec22f174d28357f34322fa13e07c03ec11635abc7395105ba34c57b7cb2750f9c52e9b333275c4bd313b3275c4d10b3332f4c4c2d3d8e138136c44e04db1112c6ebae8f48350fe0fa07c03ec18d5ce547f75b46f94d04b82cccf12f24f693c3a5f4d311e5910f273136c443b1baebae41dc107705b553727c07fc23ea5f1a87c598d5ce545f56f94d9e514043b14f638b373c4ec8bccd4b4315dcf26ebaebaebae39fc04854dc7ec3fb07f69fe6a3d20d4dec7ec3f80fb08bc5dee9563573951245034cbaebaebae41dc0c830320c048ed1deb70afe79877787b5c7854d44f83fb05f6a3d723d04f84f43f83ef06348b897b6dad95512450344984807ec3f80f701e61201fb03dc04984807ec3f80f701261201fb0fe03dc0c830320c0c8308355775380fec25edb55163551240d1e52f70fb03dc2ebae1e30fec18),
(600,0xbaebae49bc0498decce47ec3fb08bc5d9d5ad9ee956355125b6450308d714b6204283db1434289cd3dcd110109c444041f1111107c444041f153563940c204283db12734f7355edf3f52c7388cf11ce107c444441f1107c441f1107c6e39fc04894dc9f01fc1fb087869ce9eeca49bc1adcac885f4518d935b6679452d0f10e235c52ccacd030910c1f40f6c44307d03db11cc107c4433110cc507043306b65372741fc03fc22e67f9a5b56fa498e1eeca10c107c52d88235c52ccfc8ad105f4519e51253dcd3b3272c4ecc8cf13b3c6ebae87323c1fd1fc0fc07c03fc048c8f07f47f01f00ff012523c1fd07cc08f07f41f309fba3c75cd24f1987c5a0f5add46364dbe92b92cd4d58e5030ac892044042715342344442cbd07d03db14f734fd4b57838780cc2037080bc073b1110c6ebaeb8e7b0635739516d17d5be5367849047377f3cec8d110c44471112c6eba3d20d55dc3f81f305b36357395121251201390fe03dc17cd2c96d1be5367545ad903442ccccbd3138fccbcb110bc47950e8bc84e40f40f305f56f94c73f13b237345ad904b477f3dee9fed5acc2c4431110c44471112c4443157545034c110c44471112c4443157545034c804430320111c0c),
(600,0xd55dd5cc8ef06c4a44820d52e08ec7ef053d82e33a53b78a32110723d23b0fac19e5be89baeb879046705f483d51ee8c8b928c8441c8f48ec3eb06796fa250da3e9a77577623d23b23a0fe0fa03ac19d57de8f1dbaea7233a23d23b23a1fc07cc24f4c67925bd0ae10e585524484331f21f6c56110c44431111c444b1bae320c17cdad9ee95635512c99e5140c261ce9c94e47f01f01e70110235c478d2d8bd88d47e83fb032111047323a2350fec19e512509322f607c0799b38f42fa23bc261100fac44443eb18b47b423b2f60fe079c0443153557a317e10269f1e110c44431a7223b83533827b0fa07c079c2eb8c8305f36b67ba559e518f383533823b0fe0fa07cc11c99e1240c254f60111c44471112c4447132123dc04a44804448ec7f30484a48ed3e09ec8f708fa697cdee95679464f4c250e58204487db11121f6c44413cb1112c6eba3ce0d48ec3f81f306b67ba552674535639411d8c24887c58c8541f0111c44471112c69c91d4be88e87f01f00f3044c223ccbe8bdcbd87f07e80f30abe41d8f30fe07c8356b72f82bc23d03cc20111c444b1bae1e24742bc0fe03cc15512c99e5140cc88c891101070fac54ede112109039c51e1873a29be53bae),
(600,0x63873a295cced115f56f94cb1ce108c48d08d71235c4eccbc8a4b4315dc95b83c9d48cf110a234c48d31275c4ec8c2b224b2342b4235c49d48d71275c6eba2cc9ec8f03ec1f41ec0ff083d6b7516d1be53474389d713b253530b275233c53d0bc8a258e5080dc203702b4c6e8f48353bb0fb07f07d07b03e03bc1be5ce93432391ccb28dccdc88cb157724dccac88d43df13b2316e0f4b63483341f4c47d03df1275c6ebaebae41cc0e7f08f35f62bc0fec24e5c8bc5c78caf03fb05f47f68b96957bb51be925b6638679450275c50d0d287d314b45773cc248d43db12350f6c43db1334c6ebae49bc26ccce47ec1ff08fa9fe6a3d0ce47ec1fc0fb087b8bc5d567683d7bb518e114b634c10f235c4dd18e505b83ca1072350f70f6c492073c41f11cfc473f1111c44431535639408d714b45775b83c92044b1112c6e4b45773c9334235c49c881113f31f2c63d20d4fccce08d47f47ec3f81f01e704b2416d98e1110f107c55e94ede73a28c3774c4271109c44271109c4427149b109c07992d87ec1f00ef0320109c1ee1be897775c7994e51e47ec0ef07758388ba27966e3352b861ad955124502351f2c48d47cb12351f2c48d71321c0c848d41f30304a04888),
(197,0x24270111233c44488d31111108233c4a244404208d71112234233c44488d31112c6eb8c8444f05f483d6b77bb51ce93110c54cd6d5be9267944bc8a234c52cd4d4accc24e6394073c8cf1235234c443f13b3c51d0e334235234c4c2873b1112c444b1ba1ce6ccedc8f03f01fc1ef0521ce6ccae48f03f01fc1ef0533498e5039ce8a334235233c4c10fc443f1111c443f153540c)
]
set_option maxRecDepth 4096 in
set_option maxHeartbeats 3000000 in
private theorem cert_ok_45_6 : (runCert 45 45 24 22 12 true noStub 200 ⟨0, 0, certBlks_45_6⟩ 0x10000000000b 0xfffffffffd0).isSome = true := rfl

private def certBlks_45_7 : List (Nat × Nat) := [
(600,0xf40ff083d6b7517d9ff92450c96e0f4f734bd15e0e3352073f13f3c4fcf141d178c2eb907706f755141d1cfc1ae133d1cf1b9416d124b706b84d416d124b706b445fe4f7b88bc5e5ce0d55d49f09e05f05ec5e308ba479658d5ce54404471112c6eb90770320c1ad1ee22f17558d5ce544f26794503f47fe6fa493c89d3147658c3f3c4fcf141d1cfc2e12123c27c17c07fc25f0f4f827c17d17c13e13cc23e91691cf11271211cf17c13c07fc1fe4f7b85ee57823c1f913c07fc0f5f63f327c23a17d13ec114f96b253827c2782771fbc1b939a3d72e87423c1f917c13d13c07fc23ecf8ba479653cb13f85a0f54639404471112c6eb87845f44f84f70321c1ad1ee17556ce0f544f2679450112c61d23d08f44f44f01ff0ba1d23d04f44f01ff0320c23cdadd3e12e41ff0695e04f01ff08769bba3d7175444a1d23d04f44f01ff083d5138744f323d13d13c07fc22ea3ed97b57b423d23c17b13d13c07fc17e1e42eb849c4848ec4f01ff01271215f823b07fc1ad17560f54111c55cd3432679456e0f1113f4c50e587fe6fa48cd483b3035c44389d31baeb878c4ec1fc0ff05f483d6b751ff9be9267944438ecf1416e0cd483d3d95e0e2f3375246c852b41c4),
(600,0xe544505f93c433157838c1cbc55ecb4be5ba7d3dcdbae87243313e17c17913d03ec1034c8446c743012712223b13e17903cc04a44885f05e44f40f3012217c17913e13d03cc04885f05e44f84f40f3032111bc0c87012357753813e13dc1b779556cd449140da726b55391fc2f623a03e03cc1a2eebaebaeb8c870392b708fa9fe69bd1de555b351244d2d0e5807bc52f9f375138c59236177c5710fc61d23d0de04f84f48db034c848db012912143817c13dc04a44848d85f04f7012912123617c13dc04a47848d84f7012957723613dc22e26f1b55435032110fc0dcd7dd12d7e14e45f1dd87f05f45e70aff763d12e4fdc4f41fc0fb02f6c6e3f74b923b07fc17d9212123617c13d07fc15d909fe34b6b55393f73f217707f03ec23e9197c68dd44e318743f63f217c13d07f07dc21d0fd8bd85f05dc4f41fc1f702e2e908fb66ebaebae49bc1ad99d5de5551140d2f3c55ecb5f94be7cbccfd31439616e0f10fc443f12f3c4bcf110fc6e49bc23ce0cc4f84f706f687c59149b10fc16e0f6b6779557d9ff99e1263940d2d4f601cfc44471112c6eba1cc7e85f45f04f84f705b26b67fb560f544b25f7458e503f52cddd31cec4ecf1baeb9ed23d04ec1fc1f81),
(600,0x409c863352073f11cfc4cd31334c443f18738352f617d17c13e138c2e41dc20d51e4ce85f01ff08fb65ad954b23d8d5ce545f7450111c444b1ba1ce0d47e85f45f04fb0635739512c97dd140fd5ae131f5c52f95edf30b1cec4cccbd07d712d5e0e4331f51f6038c5610fc4cd31334c443f18738353f217c13e07cc18d5ce545b645030cd31334c4c804530320114c0c804530320c16cd5d123cc334a7283543803cc22e26f1b97373357837617c03cc28f4ce5c3f4c4cd585101271e013913ec0c854d44f80f70335c6e320c1cd541e5120c1edd4d64f4c4906049d2d0de05f04fb012712017c13e13903dc0c97b6d0cf133687c58fcd7dd12cbdb12f6c4bd9adc7ec4f84e41f00f708fa5b644c3342f3c4cd31baeb84a60d45f01f00f30635739512315d8b3fa4741f617c13e13dc23e92c8bcd1425f0f9fe68dd44e31375138c4dd44e31334c6e12983517c03e03cc18d5ce544b82d1e4cd05f04f84e40f80f702f35b6462e908fb3cc97d6443f110fc4bcf1baeb9dd4de00fb05f743837803ec175b36359ba739528f19e12aff3e0c87f05f04f84e41f40f80f703f35b6a7d5f745030b5797473313b32f3c4cc8b578384371baebaeb8e7b06b6675779558d5c),
(600,0x3f1baeb84995e12d84f01ff0499e516f73e5cd5e0be89e01e40eb06b6a3d40913e5783782fa27323613d07d03ec0d2e4e5c10fc443f1bae7b48f413d07f07dc1ad906f75f93d1d4dabc24bedf1f33f4c50e581f3433c4fe16560f541cfc473f1111c444b1bae32111b113c17cdad9fed583d512c99e5163940fd4b24ddd33b3234077c443b13b3c6ebae41cc21cd2dd1e01fc0ff08bb620f5add45f66fa499e514325b83cd3b3c51d0dccb4f6255e0e2f3038c4bcc0e31038c6ebae8f43f71bd1bc13c07fc0c8709b35381bc13ec25edb6b47775d8d1fed5456e0fb91d15e0e6782cbcf18723f423b1fc1bd07d07b03ec2e41cc0c8701211fc13ec26ee7f1c61fecb7f48f41bd1bc1ba07fc0bccf4b923b1fc13e13c07bc23ea7f9a675455234c6e41cc22cd4d91e41fc0ff097d65141cc11d19e0b1264b723407f07d03fc21ea2ed83dadd5e0e038c44888ec7f06f40f80e3067887c2d8cdfe8fe165f66f8360f54484447d40e313774c73f110fc443f141d23613dc07846f47e44f41ff041cc21d23d10e04f41ff07f95d2c913e9c9ad55d88e88d84f44f309fe684a55d4fd88d84f40fb04758ba97d66e4b37fa3f859583d6f8513dcd3b33b2077c55e0e2f6639),
(600,0xe4c1cfc44471bae8f48351bd1bc13c07fc0c8307355f657813ec27f1c6b47775e3d20d46f46f04f01ff05f287c598d1fed5453d4f6784362dbe8cdd250918cccbd04db110e136037c4bd04d80df14362c657838bcc0dc0e3110f076038c472c0df11cb037c443f11298351fb33a2fa07cc23d20d4fdcfc8ce81fc1f303dfecb41dc1be0bd92dc66f4a7253747a13c07c037c1fd8bda7f9a8f48355755733f607b03e037c11d62ea5f59076c52cd1d9fe96558d5ce541cb037c55e0e310274038c6ebaebae41cc0c8307367b87f95e3d12e07e46f44f41ff08ba97d654dc7e87e46f44f41ff093b97c9fe698d155b351be9240f10dc55e0e038c4fd12dcc1873311ccc443f13b3c6e41cc0c8301e007fc27f2afdc7b97fa5a3cd2dd1e01fc0ff05b387a8bb61ad84ec1fc0ff08fa8375b597c9fe6924323d7d0ebae41dc18d505f4396d8fd1ce52dcc6f850657567944bcc94f73443c7cf110f1f3c443f110fc4bcf17b4a723782fa2f323607dc1ad9034b3212781f307903ac04984849e07cc4f01fc1e7012612110f23613c07fc2e321c0c8707775d112612110f27813c07fc103732e1d23d07e81fc1f707b62f84796526f73c95f853807f07903e57823b13dc04),
(600,0xc079848307b85d51128f41bd13dc20f544e3d13cd0e88f46f44f7065ff9227823d17e17b13dc22d93eebfddb95de6f12e9b1273f327823d17c07fc12ca3e9cf19e5124537e9e4ee5f1a3b3136c4ecc4db13b3c6e41dc0c870321c04999d50e89f30763ed97b85c4919d09e01ff08f8a3dabf720f5441dc0c8707b883a5ded05ec5e81ff09bba3dabf714cdff9226e8b34f723c07f03fc22ccfe48f01fc0ff06735e0f548b34b823c07f03fc04908f01fc0ff067383a5d4cdff9241d1cec1ce19ee32764c4db1b84984801fc0ff06b54b807f03fc23ed912617b07f03fc1ee20e97253e08f05ec5e81fc0ff02764d27f653793b97c6ae23d23c17b13c07f03fc17d5323c17b17a13c07f03fc14cdff928772779bca3e6d5151c8dc8e5b83cbd98e502b318cd481cfc473f11cfc44471112c44431bae41dc1ad9fed56fa4a3d20d4ce09ec7ec4f81f01ef04b24d8d5ce54450baebae8f48353f733a27c13c07f07cc15635739511412d13d4f1f5c52e11e594331f5c51da1f1630b24fcc1d80df13f3076037c4fcc1db1076c41db1076c63d20d4ce09f09ec7ec4f81db0b907709b353827b13ec25edb53727b1fb13ec23ea1e1a7fb2d0d64f585f35535b667944fd1c),
(600,0x17d13ec114f6266f05378a3e6d7d90e8ee06f06e46e04db077543a3b81bc1b917c136c0dec8f06f05f05e44e81f70275345939a3dabf712cdadce83d501d71075c41d711e00751bd13d07fc04852e06f44f41fc1f704b81bd13d07f07dc107704b81bd07fc26ee8f5c375263ec566eb9073067734917e7eeb93e46f44f41f7077935ffa6f0587727a6eeb8c830129122c21da6ee8f5c7b825ff856736f53765d54d231f1120753f607fc0c853ccfe49e08d81ff0112c6eb8c870673553321112c1ff927b8244866cc8f0fe41fc1f704b62753455e3cd7d89f0fd81ff05f627c23c17b07fc15e0fe48f01fc1f702753458734b22361bd17e07fc26ed2939a3d71bd54e0fdcfd8fd45f04f41fc0eb03786e0f54275c41d71075c6e39ec0e7b05f65783f913ec28f5c5d9d5be1de4d1e127c27813d07fc1bdd9e4dd49560f5416ebae49bc07849f04f41ff06f57b85e0f546792455733734d2c918f43f507543623d13d07fc23d12e48f48d85f84f41fc0eb0485edad50d89e08f48f06f44f41ff079ad50d8dcc8f44f41fc1e7047943637323d17c13d07fc0fcc9e49e08f45f04f41ff03752454b28fa4473f11cfc44a50d89e08f45ec4f708f423d1bd13dc2e1e6120),
(600,0x7b079c1bdd52444b1112c444b11bd8f45391ba07f07bc26cd4e48f06e81fc1ef01261211bd07fc07886f41ff012707fc24e66edc87a615c9ff924ee5774ba6cb259ec547a8c44b1112c444b1bae1e6121c049f09398769bb718d157fe6786fa493d4b2457744745c4489cf1112c5ad54e4bd46e85ec1fc1ef011223b1bd1ba07fc17d9ff99e122c9d459b323c5393752361ba07f075c0bce3e916f89fe34ede5f1a83d516e0f110075c49d71075c41d71075c6e1291e007e03ec17d9de4d8739b31bb17d17a13ec0dd5be8932117a17903ac1ad5ee568f44371bb17a17913e03ac27f28f6afdcb8dd49e5955ff92445110c44431110c6e49bc048d2e10e88f01f80ff065ff9249b110c19d516b723c23a17e07e07d03fc24ee7f9ab91cd2da0e97779556d0d149d93384481d71275432c44401d71110c61c91cc9f05f45f04f84f701e111027c17d13e13dc1be92247851cc5f84f84f706f8779275344405f45f04f84f40fb05f47f68fa93b684431375279641d714f24b359515180dc1074ed3039e3b417907dc0c84ed08f05e701e61213b423c179c1fde5f594cd3211133b413ac1ee56150744501e41d704f6244db16735774f95383b41b9c2e12211427c279),
(600,0xb708769bbabf71755ff9be924f6264c91e4fcc5f81fc1f80ff027944e8fb161ce6cd4e14e4bd45d01fc1ec1e704b82ded993f3c4fcf13f3c44948f14e41fc1ef01229b323c1bc07f07bc111255395382f927c07fc15ddb12553853907f07bc1eda3ed1e59b93d51dd72c9144471111c444711222f523b1bd07fc04884446f46f01ff05f7459e0b6fa25ff8557448fd08d04db193223c3b417e17b07f07e03fc0fd318f347807f07e03fc23cd2dd1e01fc1f80ff0497d19e514f624bd058bb3a1e98174c6ebae39ec078c0ff087a8bb6048cfe4dec8f04ec0ff05dde553851e223c1ba17407f07bc17d4b4c44b1112c478c4ec1fc1ec0ff041cc078c1fc0ff087a8bb615c9338b1e21121bd1ba17407fc1ff855f64a6cd4e4ddc8d86e85ec1ff08f45392f51ba17407f07bc12e0b7b697d660370b84984845f81fc1f40ff038c845f84fb0675779563d18dc6f05f84ec1fc1f7087a62e3b44b65c54f32f3449d44db1112c6e41cc04984841fc0ff07b697d658d154f639fd23d06f46f06e84d81ff0575679457d922f317525be0d9b353847207b5393f61ba07fc04471111c66c94e4fd89f06e81fc0eb08b323c27c1bc1ba07f03ac19e512c59f26b55394b21ba07f),
(600,0xf45e80fc0eb02f44f6391d44e04db1649373174c55e49d4d147371275136c4941b2f527323413807bc0b3f3174c4fcf139c2f507b03ac26ce1c9ccc1ec0eb0a7d5f744b31d17d17a03f03ac0bd13d8e475138136c5924dcc5d315792753459f68abfdd3f3174c48d31174c6ebae7b46b707f03fc04986f41ff05f607fc27f2afdc83a5d548e1bd6b71bc07fc17dced0b8fa4454b96b74f82f523c23a07fc0ed9317e13607bc5f136c55dd2e9b138136c51e5924fdc8f05ec0fdadc8d81ff0bae8353f72f523b1bd17b07fc12161c9adcbd44e01fc1f80ff017438b6f403f6b737523607fc13ccbce3e9137317e07bc5f275136c4bcc5d499fe365f1a2f31363f4c4dccfd05d313f4136c4fd313f3c63d20d4fcc6f46f04f01ff07fe6fa497dd9e513b42cdd49161e98111c4c849dc4f85fb0144a47845f8ed04d81fb038c840e8bd45d01ef02c4488d317754772fa27c13603ac098729b35f827717e17d174c058731bd17d07e3f92fa27bc22da7aff74fcf13f3c4fcf18739b35382f507f07bc126f09b32f923c07f07bc139fc5f744b2458f44b64b21bd1bc17e07f03ac125f83b823b1bc17413607f07ec2afce939704481e71112079c444b1bae321c0c870125),
(600,0xef117e7d1cc4db13765d3484445d31234c45d31174c45d31ba6cc8e86f05f44fb01219b31bc17d13ec04912e45f44fb04b917d13ec26ee7f1c8fa6985f72c78c4f84ec0ff05f46b72f43a2ca6cc8dc6f05f44f80f305f26335956fa491144471111c444b1ba6cd4e08e86f04fb0321c04914e13e04fb08fa6a6cd4e08e84fb09399fc7189b35394f623a13ec27ee9f5d5b2552c97dd12c53b64c5f84d81ef17c4e04db1479649112234c49d44db1112c6eb907308734b72fa03fc22ed81e313b03fc1ee61f167fb557d99e124f63844715753b467944b244485d31111174c44471321113c0c870123b4e4adc21f164f2497ddfecb1e311113e13b13a03fc17d0bd0e675779551275144441d71112075c44449d719b353947217d13e07d07b03cc09d455f48fa44b3b79fe69be0d83d507371275136c4949b2f527323413807bc0b3f3174075c4fcc5d31373c47371b926f01214b823c07e03fc25f594d26f06754f34553a3ce0d4fdcdcc8ec6f703b46782d7d8d3f3c4c80bd48ec6f701e03f31bc13ec17dd16782cc845e81e40ff02f44f638dd5be897fe4851cdc49d44db12506cbd49cc8d04e01ef02cfcc5d313f3c4fcf177527b27a23b1bd17707bc122cc745),
(600,0x4e0f545f72d9e4dd49152c9110e3b3174136c4dc8e63940734423110d3f3232c4737110f136c4ad3110dc53d8e4755f635be892b4c6eb907705f573a4dad901e023c07f07e03f03ec10c97d8d3843cdcf13b4449c99e1fecb63449580dc0c84bd48d01fc1ec0e7032123607f07b039c21d23d08d84ec1fc1f81ef0432391ccd2c73f11e11123b427c07f039c0e31f27523613607f039c0d8f43f73f537827c27a07f07e039c1b2f22603708f35f627527c07f03a039c26c9cd0ee0ed01fc0e80e70abf3898735382f323b07f07b03f039c09c8b9394fa726cdad8fdcae48e88c81fc1e80f80e703b797c699da0f5eed4176296e0f234075c48d01d71234c45d31174c45d31b878c4f84ec0ff0320c0c8308f3736635c2afdc8bb61ee5612357747613e13b03fc28f9b6b713e13b07e03fc16d63ea7f9a3a3d20d46f04f80f30320c0c830123b477adc2bf9e87c598d55e04f80f309bb9fc7188b36f61bc13e03cc18d23e5b8354b94b423b13e03cc23ea7f9a3b42d9d5de5544d149d71baeb84a60d48e86f00f30320c0c830125b4782dc23e9a87c584a18d48e80f309bb9fc718611c29f2af6bf9e8354f623b23a13e03cc27ee9f5d5516782cdd453b66fa244d81),
(600,0x67577954d49bc19e4dd495f444587207d3b42fa07e07b03fc09c85d0b4b36b73a0f5eed4112174c48d31174c6e391b448adc1adce87443a23a17d17c07bc17dced0b83d7bb5054b2444431112c6e8b447327c23a17d17cc20f5eed44b26794452f23b624dd1ce935b7298e502f3136c4fcc5d01d7114bcc4db13f3174075c453211113f423617e03ac122f3136c44445d01d7114e74fd0fcc9dc5e41ef0562ccfe89dd7e17dcfe4ed0bd48db05ebfdd111273c4448bcf1111c444b13f3c63ccfe8fcc1ff09bb7fe6fa497dd12cdd4914fe4ee08ec8d04ec4d81fc1fb05f623c3b823417e13b07f07e075c05abf3a4e5c80dc203702f3c4ed12e0b8fb144e04d81d7147925ed99111273c4448bcf1111c444b13f3c52dd2e4fcc8ec1ff07fe6fa4a3e97dd9e512cdd4914ede5f1a83d504489cf1112075c444b187223c23d23617c13d07f07d03ec04a4484bd48f45f04f41f7049b112c17d99e126b677954d8748f427823d13d13c13807fc21d08f48f05ec4f44f01ff0b907306b6544844488f04f44f01ff083d519e125f54ee5779bc4ba6cdd49075c52f95edf2c51cf2f3c473cbcf11cfc4fcf1b9ed23d04f44f01ff06f77fb561c89f08f05f04f44f01ff0573),
(600,0x321c1ff9be925f4679453d8e37514bc89108c6ebaeb8794de05e40f307fe67849134b108175c4915dd44e81e4ee08ec5d04ec1fb0abf38ed08d88cb15e4e53e9c111108c44471111c444b19b337817d07d07b07a03cc04a08ec5e40f304f28b97fe6784a3e97dd19fe34b112108175c4914edda83d7bb50a110c49d44db1244405d01d71148d01d71234c60370bae12712117c13e07d07bc17dd134ed0b149d71bae41dc17dd9e512cdd453b6248d3180dc1dd81f48f05f05dc1ec0ff02c55f64f907b27b23c07907503fc09939a3d704db157267437459341d11023613d13803ac04431110c4c8446c44305f6359e0b1291e111227813d079c0dd5be897fe156ccecd283d504401d4bd88df1688d31174c45d31174c45d31b87804f81f80fc0fb03926f06b63b42d9d5de555f67fe491345275c6ebaeb87845f45e84f80ff012417d17a13e03fc22e63e9a55ff9be9267944e37514bc8932107b03ec0c845f85f3032107bc0c841ec0fb032107b03ec0c845e40fb07fe49134b14dd44e31645dc8db15cc854d09f01e41d40eb02f226eb84a4be88d81f41ec0fb034b77557843a17703e17e17cc058f373653427c07907503ac0bc89939a3d709d71075c6eb8c870),
(600,0xd93112076c41db18739b32bc5392b917d177c01db1b8784af05f44f701e12bc17d13dc0c8309b36362bcc23de9f5d735617404866ccaf06f05f705f74362e6ccaf06f05f41db08fa5f48b969519eed4baeb9077041dc04913e05f44fb08fa8b9698557dcb194c90c9ce9344ecf12f4c6e8738352f617d13e13b03fc17dd153340b1b54f6384471111c444b1bae41dc0c830123b477adc2bf9e12313ec22da7ee9f5d60490af05f707b58fa8b969573a4c48caf0ae46f05f706334f27bb517dd187c2c63b543758fd8a112036c444b13b3c53d8e112c4ed4fd8a18be11e59333272c4ccc9cb1333272c4ccf11251202f617d13e03dc0ed17dcb9b347a2bc2b317d07c03dc0bc9eeca1e23b533b17d03c03bc17c98cd0cd655ce54679444490c89cb13b64cfd06dcc7fe6fa48dd49144488d01d71234c45d31174c45d31174c45d311271e04b42b513ec0790be44f80f30320c0c830123b477adc2bf9e87c59bd183b42dadd3e12e52d05d04fb08fa9fe699d5de5573a4d7d9ff9244d144204d81d71244488d31111174c44485d31111c6eb8c8444f07797fb5531291e211117903cc1ff99e125f72e1d23d11c85e44ec4e81f81f705f42f4391345275136c44471bae),
(600,0xb91e8af09f05f44ec4dc1fb03a4e67f0ce5cba1cc5f0af09f05f40f707398bc316c9ad0ed1755eed46794461092f4076c4b076c41db1076c66cd5dc1d91e8af05f701229b35770762bc17dc0bdb1b84913e0af05f701245384f82bcc13e0af309ba9fba7d75b2d3e0af05f45f3093b2f64068fa6981225774784362bc17dc2af0bedf5f355444e7f039fc0e7f039fc0e7f039fc04895dcaf09f05f709bc6d5511406335c6e8739b32bc17dc1fe111281202b827b17cc14d501a4f58473c51cf1473c6e39fc0c8305f75772bcc1d7f59bc6d587383527c17d17cc15cd16355101a2f172f26b8304271baebae39dc1fcd8dd0e45f45f30627e95afe457e106b8304246db12c653b784271baebae39fc0e7f06755382bc27cc27edd9bc6d7cd56357bb5106b8304246db12c6479653c89cb143758ed9ce933f628bd312f4c4bd318f48351bc03c1bd07fc0c78bd01fc0ff0bae320c07801ff09fcabf71444788bd01fc0ff087c2dee56387884512d86f45e85dc1ff05ee1261201bd17707fc0b1261214743b71bd07fc148f46b35394b61bc07f03fc1c5b76b753247a1bd07f03cc0ed5697c698d153c610f3b3076c501cfc473f1111c444b1111c55cd15f53d0d8b18e),
(600,0xd71b8ecd2dcc194ede1102b3c4acf12b3c6eb8e7f039fc1dd598739b32bc1bb17dc1fe22ed84f75772bc1bb17d13bc26f28f9b557d0e391b4782dc18d4ecdae0c7bb5111103b3c4cdd218dd1ce933b32b4c4440bd312f4c4bd3149b30ac21d23d0af04f44ec0ef06f461ad9de55678493d0d5f74444b1bae391b4782dc18d5eed46b873a4e1ccaf0ae45f45f04f40f40ef04f2678497dd13b337230bd0acb14be57b7c6d8b5b740fd8a3f3076c41db1076c41db1baeb9077041dc1bd95dc5f44fb08f96e4f585b27fb557dcb1a1ce0d53c89f05f45f04f81f01db063541ce544d9e511cfc4fcf13f3c507444f041d1cfc19e518355382f927c07f07903cc15de6f1bb93d5ee11de2f176357395102c6d0f2f61b4c53e1a30bd06d3110e076c44381db110e076c443b1b9077039fc0c8707f683793b69ee5657747627c1bb17d13ec26f28f9b5f467944fd06b907709b33ba33a17b07fc22f178b333b33a17b07fc17ca1f166f73dad91d1fec6d8b558d5ce543104f638acf12b3c4acf12b3c64c81f91e8af09f05f44df08b357747a2bc27c17d137c0784af09f05f41fb039fc0c8707757765b827cc1d8fa83769bd9643338c9b357747a2bc17d13b13703dc1fe18),
(600,0xc0e7765753b63792fa2f92bc17d178c1db8c846e05e80fb077934794ce0be45e85e40f708bc319cd1dd7baeb8788af05f701252bc17dc22ee4f586f65f744e6b8326cc4ecbe4af05dc1f40fb0332779354ca1f167fb5532c610ac442b110ac442b110ac448c478dd4ce84ec1fb08f47b437513b07ec1ed51e41f80f709fa37231fecb4796b713b07e07b03ec23e8ce1a12377657517807e07bc18da9f4de5d5f3553afe456e4e194ede10ac44e712f4c442b153930b193e9c11110ac444842b111110ac442b18748f417917813e13b07ec21d23d05e44f84ec1fb041dc21cc5f44f81fb08bb93d60dc8c6b717d13e07e03ec23ea2e4ce1a2ee3752f8657cdce9393247947a2bc17913b07e03fc13c97d0bd1eed45515b5384471111c444b1111c4c852d0af01e80ef0b8790be44fb0320c048ed1deb70afe79bd1873a4c48ed1e0b444adc13c9be1eed487c587912d0af01e80f00ef08fa8b99fe69de555f744d6782ced4cdc67fe48ecf11b5c46d711b5c46d71b8c830320c1cd977fe48e7f05f44b5384a44806d44f705f47f693b9fe699d5de556f8511346037c40df1037c69ca0d45f85f05e41f41f00fb0b8e7f067577955be12dc663573951134eccc1ccc46),
(600,0x97c9fe6aeb8c87077955be147364f583a5e3d12c92dc5e81fc1f80fc0fb087a8bb62eb8c8301265b64f903fc1b634779557d531e311217a13b07f03fc1be146b57b987c58f34fcf1bae1e013e07e03f03ec0c8301265b64f903fc1b6b57b987c5a3d20d44f80fc0f80f306f48bb61de554cfccd5345f744e43618444cd0ccf11122f3c444b1bae41dc18d5ce545f54d5d0f12712011017c17913e13903dc0fcd7dd11cbc55d93e27f9a1cbc54cd3d21f1640ec8d1b7319e0b7fe4aebaebaebae39f113c19d5de555f451ae1344e34c2f42b2c4bbaebaebae39f113c19d5de555f46f851344e36ebaebae391b4782dc16c9551344e3201b817913a07dc0e7c44f032017913a07dc0c805e44e81f7039fc0c830320c1dd96e11e4cef0765f597fa58e7c44f07795544d1b8e46d120b705b6454e28f9b38d1e612011307d2b8c23d0af01f4ae01fb08f42bc07d2b807ec23d0cec1f4ae01fb01138f407d2bc2b807ec155138bb38ed85e71764f583b4c51cf18f43b437b17913a07e07d03dc20e8e362f17ba9c9add1e86e05e44e81f41f00f709fe353e1a30bd0acb12f42b2c6eb84a07806e00fb067544d4799b32f92bc03dc0dc9ae0c8748f407d2f42bc17813b07e),
(600,0x7443b041d10ec0e46d11eb7010e5384f733a07fc23ecf9bca3e6d95b25544d03907444f041d113c107444f0b907705b44ce7844f067577955140ebaeb8e46d11eb705b6466f10a3e394e1b373c4dcf141d113c2e39ec19d5de554f345be1440ec8f34fcccd71373335c4cd71335c6eba1cd1e04f81fb0675556d101e611e11307dc10d5be147764d13f28bb38d93d611ccccb1473332c5074c3304f33b4c4dd7140db4492dc1eda3ecf12653637b377179c0fca0e8e97d3593f53b4c4de26f1b10e374c55c966355108bc5c43b1373c6ebaeb9fcc5f04f81f00f70675779556d139fc468f503f2abf38d5397043b110cc44331bae5373751ba13a07f07cc1be1ce5497c3dadccd45e44f84e81f81f41f00ff03f23a3e9193b427f8d4f868c3f32f2c4bcf13f3c4bcf12f3c4798480bcc1f40f705b27797fb55ae136f835ce4c10bc442f110bc507442f01e517b03dc1dda1ea2ed81253f613b07fc24e63e0ce6afdc5374f817b13b07f03f03ec0ce25f1ab94e0ce84f01fc0fc0f70321de3e4de28f9b5b27fb5533d1d0e10b2f5c51dd7510d8b1a0340df080dc0448bcf1112c444b149b112c0484edc1fc1f80ff01216b707f07e03fc04844494dc1fc1f80ff0513),
(600,0x5124f45b74043f14f357567944f3443b110d275c4d4b54f6389dc6e04db14ba6ca249d4acf12b4136c4ad04db12b4136c4e7ccd46e04d80ef09b35383b733503e03bc14e14dccd49f00f80ef03b6263ea1e1a39f1bb1b813603bc18f642b3c4dd49e595b25f355ce5445380cc0fccacf1373c6ebae39fc0e7f06b48bc5d56356766f87397bb5114f45b740ec8d289d0f4b730fccbcb13f32b2c4bd0acb110ac442b18748f42b213c13b07f07ec19d9eed45f573a4cfcf153437344f38a2751b4136c4fcf12f4c53d8e275136c4fccd3322894f22b2c49d46d314f2273c4cc8a24bd0bc84db12f4c4bd314f2c4fcf153444f304293c8bcf134bd09cf13324f624a7b93a1f161122f31b5c44449cf1112273c44471bae8f48351bc13c07fc0c8306b47775c4523d20d46f04f01ff087c598d157bb5044715735f573a4cf111c55d4fccd44a2f4273c4ad53d8e6fa259e0cdd22f3136037c4bcc6d71111273c4bd09cf14f63892f4c4dc89c92dcc295edf4362c680cc203703f32f2c472f11cbc472f11cfc6e41dc0c8306f657753807fc1b7b68fb657d4f4743a9ca0d4ce8bcc5f01f41f303b2779356c9fed563573951ae1340c2e03701cfc4fcf110ec443b110ec50),
(600,0x17dc23ea0de4eda5a1cd1d87f46ec5f709bca3e6d073a7bb2926d01705b66b8317d146364d9e51184386d05db13c43b1235c6ebae49bc17d20f546366b84d9e5110ec54d58e505b83cc2b21b2215e0e2f31c73c5d31111174c44485d312f43f3c44471b87886e81fc0ff05f483d6b75044715736364ce8b33f323d23a1bd1bc1ba07fc17dced0b5b8219e513c73b11cfc44431bae97223c1bb17b17a07f03fc04944808f06ec1fc0ff012543a23c1bb03fc1dd63ed9321c19cdcd9ee20e978554d1c96e0f533398e482f64061111081b5c4440ecc8cb1110c444b1bae321c0c8706b45d55b383d7bb513c99e5163920ed4bd8640fd8a111105038036c473c41f11cfc444b1bae1219b32bc1bc17dc04866ccaf06f05f70320c0784af30a3ca7d75cd585e6ccaf06f05f705f48b993b6955b37bb513c99e513f6288c86110105036c54cd5e0e40bcc7111107c44408d71110c444b1b8494af11e8ce45f41f306357bb513c96d99e512844315352b2639207404448cc0e314333a4270111c4443153563940ed082b21f32cfd06dcc7fe6fa48dd4916427080dc203701cfc4ad09d71112c6ebae1e027c13d07f03ec0e7f012153727c07fc25f27f9a7365d8d156767bb),
(600,0x17c47ac2ebaeb9dccaf06ec1fb039fc048a6cdbccaf306caf01fb07f68fa93b6965502061e011327c23707ec143a7ee9f5dbaebae7f37b52bc27b1bb07ec105b93a9f08194ede39f3362b31b317d03bc1ae0c039c4cd71b8ccd0e4819fe0ed9873a4c6cd1cced315d9e511092f4076c48c8b3f62aebaebaeb8e46d1e0b706357bb51ae1ce9345030abaebaebae49bc17cd563551ae1345032ebaebae39fc0c8301229b35772bc17dc1b7f8613e0af05f45f308fa7f693b697cd55134508732bc27c17d17c17807c03dc1bd4cd4af05f66cc1f304391fb9b327b1fd07cc07ee6cccd49ec7f41f30b8e7f0313b449adc22f17635404826cccd47f47ec5f705f3455513391b448adc21cc9f05f45f01f30391b448adc0c870321c0c8701225771fd17dc26f1b551391b4492dc22f17513420d58f64baeb8af09f05f45f01f30635523e9193b413e1aa0cbaebaeb9077041dc1bd1fe24f589fa55ae13457e10314edebaebae2bc47a27c17d17c07cc24e58d5eed49fc450313e9c286baebaebaeb8e7f039fc20d59d47f709fb766f1b5f3558d5eed46b873a4e2e9030a191e594f21f6c563f31b4176c4f3f3235c4ac86c882b3c4acf12b3c4acf1bae39fc0e7f01251fd),
(600,0x2bc1bd03cc23ea7f9a6f460b214c90d1ce87dd31f4c53cdcd88d8bdd767577955134ed4cdc67fe48fd8a1b4174c48d41db1235c46d31baebae41cc0c8701225f63f907fc2afdc7b85c4993dc1fc0ff05f37b68fb65bdd583d6b75135b83ee5353f4318e481a42702341b62ce4242703f3235174c48235c48d7149b113c126c44f049b113c2e49bc0e7f06f67b959553540c218d9338fccecb13343cbd06d313f3c6e9b32f923d23c1bc07b03d03cc133f430ed084362c62f4c48d45d312126c44c0e70235c48d7149b113c126c44f0b926f039fc1dcd6e16dccef071bd9ee56554d50218d9338c2f4c6ebae8b42f907b03d03cc26ea0f544cc3b4210d8b18fccec86d318729b373227723d1b4174039c16e08aff3c6d05d312353b2076c508b64fb9e9f5d3f3237076c443b1235174c48237076c4fd064f8323e9a1b44733b4c4bdd7679448cf12b3c6ebaebae12343a27c27b07ec0c8705384f927c27bc28f9b6735d6c9583d6b77bb51ce9363940e333206233c4acf1baebae49bc07849f05f41fb073759583d6b77bb518e5038ccc818e7c44f039f113c0e7c44f039f113c2e39fc0e7f01e5c15dcaf30a3e6dfda3ea4eda59539f113c1add440e2067f45b823d),
(600,0xe41f40f3083d511639417d8d10a235c4c2c8235c48d71235c44995e07e80f4af07ef012712123d23b1fb039c049c484af08ec7ec0e70321c0c8706f493d620f50d543085780397765752fa2bc1fbc29f5d433c4cda1f16557dd12c42b110ac442b1bae321c04a478b063387c599d5de552c49c428de08ec5e41f40f705b6320f54457d8843434710ac442b110ac442b110ac6eba1d08ec7ec5f701e5c0797077565bd24f585b630b1284b423b1f607dc1de67f8d557d20f548fa4481c8d4bd87d31422e5a112432077c44490c81df11124322b2c44490cb1932a722f92f81fc07c03c039c2e391b4782dc21ce6ccaf05f706f493d6154325b65f74444b147283d43551ae0c3771cb21ce9311010ac444042b1110c44431110c6eb926f067647917cc1dd60e22e995b645ad907b54322f92bc1fc03cc29f1ae1ce938f45732f62bc1fc07a03cc25e11de2f179fa558dcc2c42b14344f73481d4ede30ac603702f420ecc5d01df15781c4444280e31433233316d4e111105076c44484141db1111105076c44141db13214b323d07603ec2e320c0c8308f45394b92bcc27f9a6048ed392b7087c58b4342321dbe1eed4bae8b32f92bc1bd03e03cc0788af06f40f308b3),
(600,0x74cd08d85df15c4490c87d713774cbd0ccc1df11cdc4444433143330bd08578390cc7d81e01dc0e3158780d105c0448bcc5d31111038c4bcc0e314f7348c874362ccdc67fe484280e31235174c47d00e311f4c48d7137230ed0b1c82b3c6ebaebaeb848ee30ab8486ec1de555f483d6b76f851163940e34ccc81f41b3038c472f42b21b6172c4b184280e311b3076c44284140e311c653b781d80e31174172c40e01db1038076c45d31038c6e321113c1ad9fed53b42c7bae391b448adc16c956b7387c8bd86105c4ed0bdd783d7bb511639408235c48d71235c48d719b31fa2bc1fb17d03dc2e321c0e46d126b7093d620f54391b4782dc14d58e5021fed55f744b1c1db1076c41db1bae391b4782dc07984807ec5f701e61201fbc1dd5993d61fed55f72ce46d1e0b706352f64144472331aebaebaeb907701225752bc17cc199fa7fb557dd163940ba7c207105076c4653b793c87d86cf158bd00e3143323339ae0c174c4bd31174c45d311281211133b42b807d03ec2e321113c1fed55f73b42e0f5be14448188cf1baeb8e7c74f06f8511388cc62f26b83042b110ac45d3133320653b7842b12f41b3c46579750d07dcd73a4c42b1235c6ebaeb849d4e45f05),
(523,0x271b0373235038c48d4bcf12351f5c48d4bcf14f73471cb038c48d0e2e033080dc0fcc8d71373235c48d71235c48d71b8e7b087347823c03fc24f585b283d6f85126f05b4535639417cd9d5de556b84d13f238d3083f32f2c4bcf13f3c4bcf12f3c4bcf19b31bc23c07d07c03dc0c8701e607dc21ea4f585f54733d6c9de5fed583d6f851ae1334c3b4210d8b077076038c41dc1d80e311cfc6ebaeb8e7b08b4578537c1fda4ee7f9a8f443837b33903ec1fe62f17675779558d5be145b64504f7344381df157838bcc0e314f54362cf308c871a02f080cc073f11cfc44471110c54d58e50235c55d11cd6e0f5f634c3b42c810fc443f110fc6ebaeb84a0480ce8ce45f01f706b6558d54450b95d11ccf34c2cbcc8d716f4a721fa03e33423bc14da9c95dccd0bd88ef06f4a721fa2f323b03ec04a0484dd48ec8d40fb03f430d2cc84bd8cd08ec7ec1f7096eb84a08e81f4ce88ef093d30b6f43f4439629ca0c87ec0fa0d4cd0be08ec0e7053d8152043c5e7110f179c443c5e71334235c4bcc8d7157934c2c8a3c)
]
set_option maxRecDepth 4096 in
set_option maxHeartbeats 3000000 in
private theorem cert_ok_45_7 : (runCert 45 45 24 22 12 true noStub 200 ⟨0, 0, certBlks_45_7⟩ 0x100000000003 0xffffffffff0).isSome = true := rfl

private def certBlks_45_8 : List (Nat × Nat) := [
(600,0xc073f1391b701264f96733f713cc0f2841e3d19cc9ec7ec3df0263d03ddbcc7ec7dc0fb02b435b1e2cddd48e83dd0e8de308b323a1fd0f7538134c19e879f689036d122b706b42785cdd31374c53cb17755b837a3782751f703ec0d5f82473f82b75aaf8be9d2fb7362ba1fa03e0b8c29c95dc7ed9c8de03e42e306dfcd0e84d03e63d15e08e82e308dcd95e0dccad84f03f43d42e30a7e3dcd91d4ad1dd9ac82f82e3040db70391b707363f31fa1f913c0fdc0f37429cd89d5ac89ec7e82fb02b25f8247abe2fa765cc8e90d04e83f82e00f308f41fb53243413a0fe03cc13cb17362751f70fe03ec1fe8d8f42f627c0f9c0dcddea1f0b5f824757843413c13a0fd0b803cc1de29f8f8b72b75a4e68f5c3211cf1380b903ac0c850d90c84e30321112138c0c844e30321138c0c870321c079848709b3577c23d69edf97b6cb7f59b34791fbc22e8be195d54f245ae4a3211101380b9c17e1be893211cf1f91380b903ac0f1dcd15e12d90c84e02f82e40eb09399bba3d723d19d5dd94d12c8fc87f00eb01cfc4c8473f05f86fa24491bcd7dd2c8fc87eb0a3c2721dae4a6777764b64320be0b903ac24e66ee8f5cabe2fa756ccdd9283d3b751efd8e50335205c83),
(600,0x41cc23d1dd8af00ff087993c6556b96fa48fc93d8e10dc53d15d52d8d44bc87c96dca5f82473f11cfc4bcf11281223772f30fb03ec16d1be5334b321113c04a4788bd83e40f302c4a47883e54c91d03ef05c7df1bae12647323a1fd1fb03cc1344dd714f734b8ba6473f11281233781f713a0fb03ec2e321c04a478b07f987b5cc8445307fa599d554f344d2f53c73214360f92b6134c0c843e4adb0391b448adc2e321c0c8701dfb4456d124b708ba657561d23d11cc7f47ec7eb04cb3211cf1f90fdc0bd4f1dad93e10e8bd84f301e64361fb1fa0f5c075f48fa684a048cde0ad83ec0fb01281233783750fb03ec0fccb4f41f43515b7289d71321113c0c849d47dc0fb03471291e22f61f30f903cc0b3210f943613ac078d0d87f47e84eb01e32f61fa0f903cc0dccb1eaf1f373c63d0dd09f07e84f03f708f437327c1fa13c0fdc2e321c23d13e07f43f7097c693321c13cdfe8d12812313a0fdc13d21e62e995911e3d10e8bcc9f04f03e40f301f52d5dcfb84914e09f09e48eb0463d09e49f04f03f705773c48c9e4de09f03dc0fb04f434bc87c96dca5f825036dc1036dc1dd59cc8e89ec3df0275c448dbcc0fb06765773d3d0d28912667523a1fd0f7134),
(600,0x3b157838e7d1d48e83e705f73b43f52d11c43b13f3c443b1578399e878b37f25f743a2f62340f90f5c0b9f68aaf9d234c40e31baeb8e46d120b706b655be5346e47457838b1c43b177443a3f92f62340f9c0b73623a1fa1f91f50fd038c07a7e3cfcf13f3c6eba1d11cc8e87f47eb06f94d13f52c777e3bfa843b10f5038c474fa968f5c038c40e317f48f42bc0fc3f50fec2e39fc0766d126b708ba93c662d0ee83f83f306f57f95ce1233f72bc1fa1f90fec0ee151cc840e12e0fe43fb06fd9d33ce7c3e7039f0f9c2e39fc0e7f01222fb2bc0fec21de7f5b5d539fc17d5be533ce39f0f9038c0fd476782ddd8af12d8ae84e02f80ff06f54b62ba1fa0fe0be038c0488af12d83f83e70b9dd92d8be47f704eafd5e0e6783f52c79bba3d708d31038c6e49bc0e7f039fc22cd5e15dcbecaf30725edb7775d53b46782c74f23f245ae5210dc4bcf110dc51d0e2d3d07d12d8d5b7284431110c4443141c110c0e7c44302fb23b0fec048cbec3fb01231102fb0fec12462de8f5c87c5ae1234342fb13d0fec21e518ba4b866e4f94ba6dad952c7234038c53d8e2751f3136c52d8d1cdc443c4db1373c4ec92d8d1c43c4db13731f52d5dcf1360f70f6c44403df1bae),
(600,0xc07909e48e87f701255782791fdc07949e701e6734279c1f8fa6a4e5c12553927c27923ac29f2bf9e6099b35392fb13e0bc03ec19dc9ccd5b25f355be534472f31f50f7c4f0f7472c44471112c6e39ec0e7b0321c04989f30978937afe7985e3cd2d89f04fb09399bb70496d392b707f46b623b13ec2af1f5f48fa6849c4888ec4fb0125b4e4adc23e9a5f263387c5954f245be893f51d9e0dd9277a2cfcc8cb1373232c4dcf12f3c66ccdd4becae83ec2f00fb0321c1fd0fe82f80fb08fc617d51cd9d8f5b26f94dde8bb91d4bc8fdc954d111c44471112c6e321c0c8709b35f50bec21de7f5b5c4884526cc3f42fb087c5954f263844f67877a2c4444203df124dd9ae521120f5c44443d710f5c6e3211f90fdc0c84453077858f321114c0fd5de8b5b75784b61fb0be0bac24e66edcb8fd8be196b94a6cd1e54e48e87f47ec2eb05b25f34b23f34d5638449c8dd077bb2a0f4edd410ec443f1baebae41cc0e7f077887c59ad955f56f94d9e123d1d0e2c4403d40e311cbcf1373c6ebae41cc17cdad955b46776f94d13f52c710d234038c4e4b63443b13f3c443b157838739f2f62340f90f5c0b10ec4fcf1b9dd4fe4af03f03e42f703d1d0e2c3d40e313f3c44),
(600,0x39f1102751390fec18e07d913f46b96fa48eccbc8c5b7297e097bf408d313f3c4fcf1baebae41cc18d155f56f94d6d59e1ae523d1d0e2ca1081360f7c491070f5038c441c3d40e311070f5038c40e313f3c6e41dc107708739b33ba13ec26cddd99d4ee84fb0764f197f95c4807f07e44f83f309bba7eabf7047e3d07f04f83f00ff05f597b9fd6cf5b5578398e1ae4a1070f7c4ed9be89107c6e12983523b23a03cc0c830320c25cd8d56dd5e30721f169738354b923b03cc23e9a61fd08ec8e80f307f463523a03cc26e18a7bafd7c49477b01deb70125c047eec26e1f937621f161257335784b703cc1c11e4b94b723bc16d63e9aa7cafe79dd53d88ec8e87f701294f623b23ac16470a7bafd7e1f16591c29f2bf9e9fba3c74941cc107705782fb1fc13ec25ea6edc87c589c98e1ae4a5f354ed19e1be4fd4b4d2447baebaebae41dc26ccde4af08f00fb07f793c64fe8de4af08f03f00fb08bb8fc626ccde4af08f03f02f00fb07fa87c58470af04ec3f00f80f308f897aa7eabf7155f56f94cf38b284203df12441c3d40e311cdcc9d48d04d31452d8d0f70f6c4fcc3db11110f7c49d71373c55dcf4b63491c9d711f3c47cf11f3c6e12553927c27923a13e),
(600,0xbae87447a1fd1fa0bac25e9be5344b1e3d15dc7e94e4bd8af0ae83fb0568f5cbaebae8748f44392f61fd1fac1cd5de946f94cb1d1e180f5c43d710f5c6e49bc22c94dd3e07f43f83f42fb068739fc1be47d5de8b676513638455dcf2f40f7c443b12f4c4fd4b5781d3d8ebaebae1e14391fd0fe0bec19d944cf1ce7c3d42eb06782c44b1112c4e7c2eb041cc0e7f08f46351fd0fec25ea8f5c614c936782c73f7543df10f5c55e075334f638e7cecc4f44e03fb0bae41cc048d1e4af04f43fb08ba65552e53357838e7c2e80e306782c74f23f263845ae5be923b3275c4ecf1ba5c8de0becaf03f02f00ff038490eccbecaf04f42f306786fa49dd95d4becaf04f42f00eb0abe53a75539f0ba03ac2e41cc19e1be92534395d58e112f4c55d92e67f9a2c43f13b22f35773d3d07d0d2b40f70b6c4ad03df12b4c4e7cc27053853733803ec23ea5f1a6763c48d4e09ed0d8af09e703753f755bda9ca6cd1e8ad09e43df07fc77ea91bae8f48355771fd1fa0fec078caf07e83fb07f68786954e3d20d47f47e84f03f83f705773cdd11d8763573950ad31bae41cc0e7f01201fd0fec25ea8f5c93d623d12e07f44f43f80f708ba6554cdd0739f1121340fec18d5ce54),
(600,0xcc2db1275c4e7c7df063547630e7c2db06b63736f92d6c955131c9d42eb1275c6eba3d0de0de47f42ec0f80f706774cd476302db137353a2c7abe749d44e71275c6ebae8f42f61fd1fa03cc24e58d5de946f94d13732c7cf1539476307a3d7044b1112c444b139f1f71390fe03ec2e39fc23d20d59dc3f80fb08ba65ce541e01fd13d0fe03ec14c99dd356eb879447f01e511fc1dd58d87f70768f5c6b71fd13d0fec27f9a559dd35358fc93d62e5334f47fa83b58d3071102750b6c511101f3c47cf11f3c6e39fc23d0cec7f44f40f7087c58739fc16d07ccd7747762fb1f313d03d03cc2af9d6b6553110275c47d91325ce0cc2f10c8bd89f04f70112c6e39fc1ad954f244dcc739f502c18d5ce4c5b377a519e0b6fa48dcc9d03d71373274c49d31274c6e1e01fd0fe0be03ec0e7f04391fd0fec25f27f9a7358fc61be928f48353781fd0fe03ec18d52d1ce4c5b46774cd10f373c4cd911c43f18f483543a27c13c0f903cc18d52d1ce4c3731f577a2d45773c9d4ccf12f4c4ecc9d7134bd314b337230b3b31f30b6c55e0710e2740f5c4dc95dcf4f63aebaebae39fc0498484af07ec3fb07f66a0d51e91e47f47ec3fb08ba65551344739f2f60f90bac0bbae),
(600,0xe40f80f30abf57838d3f577a2c7939635339528f5c1120f5c473b1112c4ecf11cec61ccbecaf04ec3f02e80ff041cc18d14cd9e126b6557d5be533cb3b30f5c55e073873f11cfc44431110c6e39fc0e7f039fc22cd5e15dcbecaf30725edb5d9e1239fc17cd2c9be536b655de943f52c71102f4038c4fc8e63844cd31334c6ebae39fc0e7f039fc18d97dd0e47f70abe764f585e3d12d87f43f80f7097aa3d7156f94d9e1ae523f52c739f0f92b60b9c044b139f2f61fa0f9c0e7c44b06786b948bbae39fc0c8306f57f95d54ce7c44b06b9499d8bd4f1c44b1112c6eb8e7f01225374f81fd0fdc1a8b35f72bc13c0fdc1fe575531e01121f90fdc28f1ae526763c7abe2fa758d5ce541cfc4fcf139f2f62b60f9c1ce5de94b8e7f073977a513c8fc99e1ae522d8e07d913b33203703b32f3c443f1bae49bc0788becaf00ff077787b5d263844fc8e9323b33782fb2f32bc13d0fe0fb0bcc146b654b334c443f1bae39fc23d15d8de0af03fb09fe69036d1e0b706b487b5d53c78caf0de03f83ef03f26b949ce5463844eccbc8c3752b62b3138c594f41f4356dca275c49d71275c49d7139f113c23d20d50e89f09d40f80f30358d546f94cc2c7cc2db11f30b6c47),
(600,0xd9eed45b56b96fa493d8e5772f53c963833644dd0a1e033080dc043f1baebae39fc1ad955b3635519e124472ccd313cd3342f4c4dc8e39f40bc1be5330b80dc044b1112c4cd31334c63d20d4de0cd07f43ec0fb0635519dd33cd3b3332c55e0e476304400e31110038c444b1110c4e7c3e42f3039fc0e7f039fc1bd23f1887b5d3c926b6551b92cd1d15e0e50d112c4e7c3e40fb0bae39fc1ad9550e7c44b06f94d21294390fb0f903ec14d63f24f583442cecf1578391d8c1f70b6038c52e193f52d0ccdd03d42d80e3158780cc20370112c444b1334c63d0de0de47f47f03ec2ec0f80f706774cf34eccccb1578391d8c1c44042c3d7177403d7763792fb2f71380f90f503cc0737110ec52ccdc8c1f839ad9553a2eaf9d74bc04403d40e310f5038c4cd31bae3792f91fd03e03d03cc135f667848fd4b10cc4bc95e0e351d8c1c4403d713340b6c4cd02db1110c6e7345780f903e03d03cc17d99e124761c72ccd311f53cd2cc77e3bfa844042f1110038c44400e31038c6ebae9738f40fe03dc1fedad955b46f94d7d99e123b2351d8c2c73fea6037080dc04400e31112c6e8f44731fd1fb1fa03e03cc1312911f1fb03ec16cd3c97d99e12463d1cd0ed04e03),
(600,0x98de4af09f03ef08fc93d61534e7c9d43f305f463845ce4c5b52842f11e32bc0fb13b03fc16d4cc8a47467877a2c9d7110bc51d19e1de8b8375b59bd2b968bd03eb12bb78e112109c51c8ed9351be92274273136c44db1136c4dcf13b234c2f3136c4cc8b111273c6ebae41cc17d19d9eed463844d2f4c4dcd9e0b5b54f638cd1ae5be92295dcf244444331111c44471baebae41cc107701e01fc13ec29faafdc7fa5a3d12e07f04f84e80ff087993c6507706354781fc13ec2afdc4b84794781fc13e03fc195b38bb8fc6047c7f04f83f02f00ff05b597c9bd9fe697d146fa4913d3d8e349d04db14763091120f70b6c4ee151111f3038c444842f1112c6e4f657838dcc947630fd4b274038c49d00e31baebae1291e01fc1f90fdc23d0fe87f07e43f708bb93d616d5ae526763ce739309d313b6244483df13b855eed44c4484271baebae39fc1ce5de9eed46f94d6d59e1ae523042714f6255e0e3f52c4443d40e31111038c44471bae41cc107708335782fb1fc13ec25e9c87c597cd36b94a5c94e51e91ccaf09f00f3039f1d1c1ae5277a7bb52eb8e7f01275372ba1fdc23e9a5b27bb517cd37758794b866e4f94ba6d5b94d13d95e0e2c4471bae41cc17d19),
(600,0x8f427c1fb1fa1f513dc0c8473f06fa4911c4a47849d44f40eb03f31f334ac97e0910f108c47d42e71110c64c93e09f08e87e82f80eb03cac891e9c8ddcde08e87cc4f44f02e709fe34bd42e714742785d5d9a1cfc473f18f41fb2f627c1fa1f513dc17e091d3c8bcc7cf1352ccade1f1677a1742e0f4edd47bf63940cd4880cc203703342f4c444842cbcf134c2c448433111210ac444842b1baebae8b32fb2bc0fd0fb0bc03fc1577a7bb51234428cd3132ebae41cc18d1548d10a334c4c39f11210ac1de9eed45f56f94eeb9dd8af13e00fc0f40ef05f56f94cc6b62bc0fb0f90bc03f03bc0cca7f8d97c9bd4b96842b15364b893c653c8acb14b587c58f38b80dc04444331111c44471bae39fc17d1ce544926c44705f34d3cb14b57fa83b58e6753443314f34b43d530fccbd0acb13f32b2c4e7cbdcbcc3e40ff039f3342f70f903fc0dc8c5b538bcf139f11410ac1ce4c4f23b477a519e122c7343eb12f30fac4bcc3eb131e2f72f30fa0f903fc16d59e1238bafe53b78dcf13f3c4dcf1bae1284733780fc0bbc1ce5eed48784cfca6f4e9fe34c3f32f42b2c4b8fa4b9698e11289d49c84db1275272136c49d49cb1275c49d71bae1263792bc27c0fc0fbc04),
(600,0x847e45ec5e40fb04b24f3469c8fd47ec5f85ec5e40fb08b89bc6cd1cad8f149d40db11cf2b4c473f1ba2d09f09e48e85f45f3044fd8a8b417b27c17c17903ec0ad11d4d1533211cf17e0b9c1be92505b448adc14e13e09f08e84f00fb08b427b27c23a17cc04849ec9f05f301211cf27c17d17cc1197c3d3e09f08e85f05e44f309fe34569416d124b708ba663d00f92c8fc89f07f07eb08748f413c4b21fc1fa175c1ff856fa48ac875f82473c4d31036c4dcf12b4c4fd8a1e5cd1cc7e95e10d85f05e40db0565cdac95e07e90c88d80db09bb7fe485110107c444841f12ba27c27923a17d03ac1cd8ae89f08e87e85f40eb01d1163d10e8de49f05d44d00f80eb035cd89ec9d47e89f04f00e80db0a7e3d7e09939a3d709d71175c45d71175c4c844eb032113ac1bdc912727943a17c13c13ac23ed987417c17b13c13ac22de8f69f9c55de0f1c5baebaeb8c8701211fd0bec25ee6f1b4f81fd17c0bec23ea5f1a45de0f247155c99d0dd13374c55c89e174b32b758c84bd44d04e303212b4138c21d23d07f47ec7e84d30321110134c19e121cc84ad87d704b23733d17345f65782b41380bec17d95e07f47ec4e04d02fb01e4e68f5c1cfc44a47847d44f40eb0),
(600,0x3cad00e3110f2b4c44404d3110f134c53d4f1c4371baeb926f05f54d9e123c43714f434a1f5134c55e0747438737110f038c443c0e314f47fa3472b787c587d48d02e7157668b110273c44407cf110fc6eb87807f47f02f80fb05b46774dbe9210f3f3c513443f14f53732cf1c4348d00e314f63843c4db110d275c53d0d2f21f25b7297e09373038c45d44db13f3c6ebae39fc1bddde555b46774cf4753443714f657838724c80dd05ef04346b74b913c03ec04a53e1adc7e84f00fb01daa726b46757762381fc179c1d67557803e4370bec16e15e00f87e82fb05b857803e1fa0bec2e87423817b13cc29f8f1201790be03ec16d19dcd4c91e6ee8f5cbae1291215b61f717913d03ec0d1e6f09e9b10d136038c4e110038175c4fc917fe48737110f038c4dcc0e314b63472785c5d71175c4c845e45e80fc0eb0ba1ce0d50e85f05e40ff05f6347889e49d45f45e80ff06fa2517fe6b948e110136c4dd13110107038c4dd075b73f628bd051cf134c44484d31134432c44431110c6e321c0c870315b4492dc22e995dff9ae5287423a1fd1fa17d17cc17cd2c9328712812147317e17c13403ec19d5de4d5511cfc473f13211f917b17903ec0c8444b05f67fe48c),
(600,0x111c44471111c444b1111c55d513cd247112175c44485d71373c4fcf11e437b3783731790bcc0d244a4784444fd08d87f00eb0484471112c62ccfe8fcc5f44f80eb08fa4499b323c3782361791750bcc27f8d97c685d53cb13211d103ac044b1b8c8708f44b91fb13ec27f9a553cd1321112c11d5be895f6358cd277858dcf13f3c6e37823c1790bc03ec2bf534755ba36af095f94be7cdd71175c6eb87984504f30634561e513214b317903ec17d91d4d7fe6fa489111c444b1111c55ce1e5124ddd37b68fb64f1c5275c45d71373c4fcf1baeba6cc7f42f00fb05f85f61fd0bc03ec175b26f7779559dd33d1d4d24715cd15e0fd87f12cd1c88d80eb0111c44471111c6eb87f02f305b70bcc1de166774cf5f647535be891d6dc4f95e12d8fd05e40eb04f255ff851fc4b94b64b34b223a17e13c03e03ac1a9bb484471112175c453fea64e5c111c44471111c444b1111c55d516763cd244485d713f61444441c0db13741deeca1122f3232c44447cf12f3c6ebae1219b31f913e13c0bec07889f04f84f02fb05f287c598d156786fa491373253d4f111c6ebae3211f90bec1fd66cc7ec2fb05f287c598d156b94916764f53c9c8dd1eeca1dde85d0b83d3b7504),
(600,0x110c444b1bae1232bc1fa17d13dc21ce6ccaf07e85f70735615513c911cc804402eb01f36782e1ce0d45f44ec4e00fc0e305334f639ff8fd856b96fa4a42703b3c4ecf1bae39fc0490becaf00ff08bb8fc615dcbecaf02f00ff08b89bc6d438490eccbecaf04f42f306786fa49ad9de552d1d4fd854f41f4342d80db10b6036c63c94e0af0ce0ad89f09ec2db0391b4782dc2e39fc0e7f039fc20d59d47f709fb766f1b8ba6554761dae0fd85635739513275036c53d07d0d909c044b11251102bc27917d13903dc111e512017913903dc13d11d4d7fe1444b18f42bc1fc1fa13903dc23d0af09ec7e84f40f70320112c18d5ce544dff853744761cfd1ae5be923b32f2316dca5f825efd0373232038c473711cdc48d312f3c6ebae49bc18d154cf5b5474397d8d2dae4a1f5134038c47275232136c4dcc0e311f5038c4dccb2b21dbe89375136c44d00e311f7038c4ac9be891cbe19485d40e00db1175038036c4dcc0e31baebae49bc20d55dc4f80ff08bb8fc619d5de55456d4e340e313741dae4fd8a175036c4fcf1bae320c0c8307b45b7578c26ee9f9c5848d3e12e52d42fb09fe698d1de553d9dd1d4d2b21ced9be89473136036c4dd974dff922f4144471),
(600,0xe71273139c44e71139c54e47f45f05e42f00fb01201fd17c17903e03dc14e4c5b46774e9f8f2f31d1d4d168f5c909c04487cc2db11c4485d45cf1112173c444b1b84a07805e40fb0635739507944805e44e40f706776b84c712912013d0ba03e03dc07944805e44f40f70320112c1de946b84c7cd9e0b173c54cd3d20ed636eb8c80743073977a519e0b4f23751f644c7fe144489cf1112273c444b11e01790be03ec07805e42f80fb01e01fc0be03ec15c944e0d50e85e42f80fb04f78fb660ccfe87f07dc2f80fb05748fc62e5334f458d2f31dff854723343dbe922f4372333038c4438ccf13332f4c4ecf1ba5ce0d49f09dc5ec2f40f3063573977a512d0c4723cb3b32f2c4fc91d4d3b33720b6c4bcd5e07153d8e173c45cf1173c45cf112712217c2f62bc279c21d23d0bd8af07ec7eb012747a2bc1fa17cc0c830320c04914e13e0af306e3e9a12747a2bc17cc21e62e9960bcc51c788bec9e47f706b6638abc7c7ed3d91e8af09f09e45f709fb2fa745f11e8af09f09e42eb093963597aa3d7155134473f11cfc6ebae39fc1ad9bdd567677a5114f52c71763cbd00e00db14f63a42701cfc4e7c4402eb039f10f3f40be0bac0f6782c43b15334f6578387),
(600,0x2b813d138c26f1b6b6557dd1b92cd1d15e0e1dde942c51120b6c44482db1112c6ebae1291201fc17c03dc0c8301e5120c26cd8d97dcaf30764f585772bc1fc03dc23e66f1b5ddd95e12d8af05f00f70a3d7154dff99e12bae39fc0e7f06735d54ce7c44b0678498d5ce5de941eeb8e7f063573977a51312912011017c13d0ba03dc1ff99e125f71f6442db14f84b968b14eccc30ac443c7d40e313341f5c4ecd1d8c1c5d8f30ac4eccacb13b32b2c4ecf1bae320c18d5ce547fe6b948eccc8742f42bc17e17c13d0bcc1ad8cc97dcb6757795513f6153d07d0d5b72a42701cfc6ebaebae8f48353793781fd03ec15635516d19dd33cd476307d42db13732c7273c49cf1273c6e39f179c16d0d8f383543a27c27317c03cc1de8b6355133073f11cfc4fcf139f113c25ce0d4fcc9f05f05ec0f303d8d5de9430b37544bd85e05d7168e7c44f039f113c0e7c44f03211790bb03dc0e7c5e40f705b44cf34c872a725336b743617813c03ec1a277c49df1277c4e7c5e40f706f637827b1fd03dc15dcf5b46b84cd326f1b1f7c65cd5d49f05f05ec5e02ec0f70baeb8e7f01e4c1fea0ed66f7779558d548fb3d3dcd322e991cfc4dd4cd912f31c53f31f3139c4fcc5cc4),
(600,0x1f5c47944802e85e00f701f5c47d711291e01fc03ec04a47807f07d40fb02d8d5434730c80448cd0bd85e70544a0480fd42e80f80f701291203f503e03d1fcc07d711f5c5bd8decbe42e80f80f70b9bd8ded4e07f00f80f70513d4f34c2c78b2a724395774b23342f6179c159bc6ccd0dd31533582db1a728350bc2f617c0ba0b603cc17dcb4f23f24473f11cfc4cd07df1476322e872f8647340e3153333339ff921472f11f50b6c4773643217b17903dc043f110fc448072c5e44e00f7034c7767360bc1f51380b6c072dbd93e45e44e00f706f65771f50bc1fa0b6c079bc6c72f11f50b6c474be7c43cbd85e316855b85783f217c5b343413a0bb03cc22dd62f50b6376c5774bc1d2f01ccc4737110b1f5c51d8c2d5e0716afce11010bc444042f1110038c44400e31038c6eba3ce9c85f05e40f40f306b84d7d9ff99e123b2351d8c2c714ffa980dc2037080dc073f1112c6e5781fd1fa17c03e03cc131297344b217c03e03cc19e125f745cd15e05f05dc4e00f80f304f5a7e3cd3781fd17a1380be0bd03cc11d2afd5e0e77a2c7164e58d4ce54a3d704400e31110038c44400e311122f4c444b1110c61d23d0af0ae07e84f7039f110c19e125775382f92bc),
(600,0x12512013e03f03dc17cd9d5de5553244d309d93384485d712f4136c444b1bae320c04904f80ff08bb8fc61de554d4d17dd132117a1790bc03f03bc11d53d8934e111c444b112512017d13e03f03dc14d17dd138dc89c8c6782c44442b111210ac44471111c4447132117a03f03bc126f05f35324d8d19d5de5534c8355772f92b217d13e13b03fc14d17dd9e0b44e27a6c44442b1112109175c493b5584445cc0e31112109c6ebae32117a03dc1ce5de9eed44d9e0b109c53d9be895b5578391d8c3741dff9ae523f628580bc2033080dc07d40e31112c4cd314f53cec8d47630b1e033080dc072f11cbc4e7ce2f077a51ae1330b1f50b6038c47d42d80e311f50b6c47d7139f1f703ec0e7c7d706b62d8d4c39f1cf1770bc03ec19d4cd91a728351fa0bc0b603e03cc17c93d1fe96542db1b91d0cc8b3f2578384342db15792fa75434780cc203701cbc5bd90e8becbc85dc2e80f40f306f643a2fb3b20ba03d03cc049cfdcddc2e80f705b44733b2357d4f8f96b84cc2c7d42d80e311f50b6038c47d40e31bae39f113c19ddae132e9c8fdc7e47d45ec2ec0fb03c43312f2578398d4ca728351f717713a0bc03e038c25eccd9110d0b6c55e4be9d8b850d1e6f1b),
(399,0x242701f51340b6038c47d44d02d80e311f30b6038c42d80e31baebae39f114c18d1577a7bb5113cbd3157838cc99e0b3746b9284487d44d02db13b64dbe92247273038c49cf11f5c6ebaebae39ec0c8309b337b33ac23f24f587f95d6c9bddde55739519ddae133cd2f324710b136038c4e30fccbd05d42db146033080dc0444cd0bcb130b1f50b6038c444843311f5038c444b1b95d13d4f3b230b1112f3038c4cd9134780cc07dc2d80e311cbe19112274175173c49d05d40e312f4c6e3f347534bd313723f4307cd9e0b4f639be897fe4aebaebaebae39f113c19d5de555f47397bb51ae1344e34c2f42b2c4b109175136c491730b6038c4dd07112175c45d71175c4c845e45e80f70b8494af09e45f40f705f444c845e85e40f704753497397bb50c111c44471112c6e)
]
set_option maxRecDepth 4096 in
set_option maxHeartbeats 3000000 in
private theorem cert_ok_45_8 : (runCert 45 45 24 22 12 true noStub 200 ⟨0, 0, certBlks_45_8⟩ 0x100000000015 0xfffffffffa8).isSome = true := rfl

private def certBlks_45_9 : List (Nat × Nat) := [
(600,0xb926f05764f82ba17c0fec23e9a43a2ba27c23a17cc1dd61e595513743f62858f44f81fb5391fd1fa1f40fe0f7c05cc70c41f1107c40db11f31435726743745931cf1070f6c44485d40db11cfc4c8444306b93f628dd83873a724b223b1fc1fa175036c03cc77fe156cdbe929c6c04480db19b343a0be17e17903ec23d10e8ae85f85e40fb03f628d9b327927523a1bc17e17d036c11321112175036c1ce5aee45754f91bc53827c1bb036c0de26f12e9b4f2175036c52cd6147c83d065f82671b02b41b60f5c4ad06db11f41b6c66cd4e51cc8e87f47e87d00f30ba3d07f47e86f06ec0f30321c048a6cd1e47f46f306478c7f47eb073787c59ad172a3d14e47f43ec0fb05b46772b4355d866f94c71cfc6eb9fd66cc6ec2f80f305f56f94d9d8a57618dcc7d4f444406d83d711101b6c46db13211b6c0c846db07f59b34791fb1b6c22e995c49d2d87ec7e86db09399bb711b8c870321c0c8701271fdc25ea6edc8ba657195c91c9be531cc8443c6d83e42fb06761f53dae4a5b33764873f1112c65c94e49f08e87e83e40f309734b227c23b23a1fa03cc1be9244fd478f443a53927c2750f90f503e03cc12d8d2b25f81b424377a1742e0f4cd4edd463921efd0),
(600,0x1261134771fd1fb1bbc1329fd23d0dd03ec0fb02b46f834719dd56e1dd91cc8e85f05cb0379159d554473c7d3140db448adc1036d122b707751fd1bb0fdc22d1dccfcc6ec3f7044c8473f06b47f95d9d8dd0a1c6503b448adc1036d122b701f218ad855b83eaf9d0cad05cb12b4172c4ad05cb17365381f447323a1bc0fec2ebae23a1fd17c0fec17ce5e9328773447323a17c0fec27f07c867345782b417c1720fb03ec1de4d159dc5f11e51cc8e87e86f03fb03756554439c6c073c7d312b4c6e7341f70fe0fb03ec1be0d7362ba1fa1f90fe0fdc0dd0a1dcd87e4fccad88e86e03fb09fc4460c73c41711cf105c5cd0dcc5f05ec5c83f83ec0fb03432b6169f8f1cf105c473c417137537a1b80fe0fb0be03ec0dd4de85f05c83f83ec2f80fb0153d0d0e2dcadd69397073c4143db11cf105c44484171105c6eb8c870321c1fd66cd1e47ef08ba6571c6321105c1ff851fa5784b61bc17ec24e66edc6f377647723b1fc17dc19d6af9d553c91112c444b149b112c2e321c04883f82fb08779fd6d5321112c1bd537f95c7191c99d85d8f0cc84dd48ec6e00db04f45f61f40f635ae4a5b3485d43dc7cb18f44f843a27717553927c27b1f2c0ad03df11750f7c6e),
(600,0x467f8d0e4eda1cdc443f1110c6eb8c845e80ff07764f817a03fc24ee6f5a32117a03fc1ad5de164f92381bb03fc21dd7d66f27f5b57543a17a0fd0bd03fc16d23ee4f195534723ce3760dff8cdd21b4175c45d71175c45d71b926f0321c048d6dc5f709fcabf71bda0ed68354f743a17d17c03fc16d21e5944e7f087383543a17c03fc1fdd95b47794753556b84cc10ec4dc8cd0f38437110dc6eb8c8308f483543a27b03fc19320c19d1de163ce32043437223bc1de4d6b40be4f84b94340bd03ec24eda5531103b2275c517fe6fa337497e03d09110034c45d71b92d89d034f434ccced4fd8a1f218bd059c6c073c41712b4172c4fd8a1473c7d311291e21132b60fbc0c8444c7e47e87d301c4a53e0ad90d88e80fb01294f843623a1fa03ec079444c8e87eb01e511323a1fa1f9c0f37428793b6873f11cfc6ebae8f45775321fd1fa1bbc154e5ed19b34f93f71fb1fa1f91bbc27f4f2873786c6105c44171105c44171b849c8e87f47e85f301c49dfcd0e86ec5f301f2196c97cd54d12a2ca9c8de8dd4ad05f05c83ec0fb03473c41717f4a7237417c17b1720fb03ec0417112912237a17c1720fb03ec19d554f344d2b63c52b4172c4ad05cb11f4c4ad31bae),
(600,0x7f08b48f43f90fc03fc20e973ce7f05f33f24554ce39f3753320fbc23d1cd5cd0dd43ec0ff073573437317b0fb03fc29f8fbaeb8e7f0113b4782dc1fe61ed7553a7e3c499cd0ee03f03ef03f2abf391f2770d3f3c443b132147303fc2e321c0c8701235b73f9c29faafdc5d54723d9d13384a448cdd50dcde8cc83ef04f4360ed6304385e7110e179c4fcf1bae39cc0c8708b45f75f63f9c1c83a5c4950e85e82fb08fb93c6553e2d1dccfcc6f05e83f30a7d44e373c6e7f47741bc0fc0fbc29f513f2395e4d1257734f35b843717dc0dd0fe20ed64ccabe74310dc443b1373c6ebae7f45774f917a03fc19d5de554d6d913f238d32e39f37503fc0db9fd15dd3e43f00ff038e7cdd40ff083557703f4f9377c04a077cdd46f3039fc0e7f07357345774f9c2afdc553dd1e50e80ff057593c64e45334c1281221bc5734f517a0fbc178354f903f7766f35f317d179c1d374336c563f3372c5fd0fdcfd4ec85ec3f82f82ef0bae6f65f50bec21dd9d5de555b6460d4fdc5ec3f82fb05f55b44734cec8d327f4f0e6f1b10d178c44385e3110d178c45e31bae7f40fb0bb03fc19d5de55322d11d8ddc5e43ec0ff03384e6f4e7f40bb37517c0fe0fb0bec13ccec8f8fa),
(600,0xc4ecd1d8c1dff921102331f4c44408cf1110038c6ebae1272bc2ba1fa17cc049c484af0ae85f306735d7dcaf0ae87e85f30a3cabe74c870321c0c870313b70a3cabe766f1b5d9d1cde0ed65537fe6b948ecd1d8c1c8cf14f41f44b63433f6283dc5d710f7175c45d71175c45d71b8e7f0321c19d20ed644e7f05b447535fd15dd3e45d43f02ec0ff09bc6dfd0ee05f45f03f02ef09fb379abe7556b84c310e0f7c4dc8f38c233175c48cf1233c48cf139f2b723317cc049caf0ae85f03f3039fc0e7f06745782bcc25e9c9bc6ceccc5b487964488af0adc9e48cc5f309fba7dabe76e4f82bc17d0fc03fc13e0af03fb09734f80fec20d9b6747375a6f4e7f68fa3386954d11c8c53d11d4d0cfd8a1103330f6036c4440ccc3db19f28b25754322bc2b523b0f6c04431b8c830320c0484af03fb097a9bb7194c488440af09e48ec3fb044c84443073783b5833210bbc1de51d43d8d3b331ae4a1cdc4cd03dcad8f55ff9be92274038c49d3139f17903e03ac0e7c5e40eb06b8316d19dd3333c4fc95e0e3443c0e3137533644ac83cc75f824437110ec4dcf1bae32137717a17903fc16d1344fc8e34c10ec4dcf1baeb8e7f0675556d1344fc8e34fcf110ec443b1b8e),
(600,0x55be53a3c6b948b291d871b60b6c52dc630ccc8d02d40e3138ccf1233c6ebae7732bc0fc0bec17d5be536b948e334c4eccc2ca1b60b5037c46037038c40e31b848caf07e87e42fb0a3c6b948ed46334c4ecc6ccc28bd47333c48cf11252bc0fc2f50be0b9c25c9dccaf03f0bd42f82e7030b286d82d40df1180dc0e31038c6e1234b81f90bec28f1ae523b518cd313b31b330a2f51e2d9bf673f30b6c46d86cf13f3c4bd4cd87192c8ec915b83eaf9d1b60b6372c46d82db110b038c6ebae49bc13e5add5d93e0de40ff09fe697cd544c0b6c55e0710bc51d15d9be4b18e0f5c46db1bae49bc07883f82fb06f57f987b5d3e5adc7e43f82fb087893b9fe69530bd47191ccec8f1cbc4dd4dcb11cbc55d9be4b19fdc7dd95b44c72b11b6c4ccced464f41f4292d8d275c48d31234c49d713b234c2c7cc2d80e311c440ccf1110038c44400e318f38351fd2f623b1fa0fe03cc0ecd1d8c2c73766fa48c2311cdc443314b447630bd475773c4408cc3df11c80f7c53d12d8d2f21f2297e06d090cdcc0e31373038c44302db110c0b6c4fcc0e3110cc6e39fc0c8306f57f987b5cf6773b81ce7f05f36753f31f6456d1de4d55ae1330310f3330f6c443c3d80e313340f6),
(600,0xf09f05f03f3073787c58becaf05f03f00fc0f308bb8fc60e6b63322cabae39fc21cd0e85f00ff07f793c64e6b830e7c42f06b66f92ee3353b68fc616d0ad137795544753444842713211122f80bcc2eb8c83063550c3211092f80bcc0b4f428ad02eb1579abe7442715334f458dbaeb8c80743063577a50c2c788af0adc9e49c83fb0638293c8dd51175c45d718f47762bc0fc0f803fc2e1263792bc0fc0bc03fc1547534b5b52a2d23d00f0ad09ec3f00ff04726364d4ccccce3b32f6178175c4ae5a7fe6fa4873b11cec443b110ec4e7c43b012410e27c17b0bec20ee1f1663577a51ae1be534b430b10d274c4bcd1d4d5772b63c7cc51b40d7e099c6c0cd08d3110f233c44408cf1baeb8e7f05f56f94d6d5ae5238cd313b33043cfcc8cf144f2ca0f50b6038c44403d40e31334c6ebae39fc0e7f06735c78c7f47eb073783b87c5956f94dae523f52cecd1d8c2873f30b5037c443c0e31110c6ebae8739b32bc1fa1f90bec0e7f06747375a6cd6d87f47e82fb08775f59fd6d54dae5210f3f3c513ced4a038c4acd1d92dcc1c8d03d40df11100f5c4ccced4a5762c61101b6c44431baebaeb9dd48ec7f47eb07765f723b1fdc19cd75f723b1fd1fac20ee1f16),
(600,0x87a8fc62e5334f458f3443715335783873b3273c55d87ccb18eccad05cf12b41b6c444b13742f31ced466b93f628ecc5cf11b60b5c40e31bae1232bc1fa1bc17dc21ce6ccaf07e85f707356155b351ae4ed4a2f31c64f23f23754642701121f4c4bcd1d873b33f41b731ff9be921642701121f30b6c44482db1112c6eb8e7c743077a51ae528f48352f62ba1fd1fa0ba03cc12c9363844cc8b37428ecc7cc2db1110c4ecf1110c54d18e112ccccdd0a578387d03e42d80e314ba6c7387d3110cc6e3b3374292d11d8c5772f53c72f4c4bd3139f113c0e7c44f039f113c2e39fc0494bec3f00ff083b87c59553444e2dae1330bd312f4c47889f09e4bd8af0adf0bae39fc13dd1e4af02f40ff093c656c94465c8becbd0af03f00fc0f306b62ce553bae39f113c1ae1344eccbc8c29dcd4e50e82f42ec9ec5f70baeb8476e30abb09fb6b84e9f5131dccaf0adc9ec5f43f02f7033338a7347740fc2f627b27217d03cc14e8babe74acf12b3c4acf12b3c6eb9fd15dd3e45f43f00ff038c6f55382bc2ba2b32790fec0a5395384f93b72790fec1fd8ce1a5b25544d12f4272c53e4b9bc6ccd49d83e316042cad3110b2b4c442f12b3c6e8732fb2bc17c0fc03fc23cca),
(600,0xc22ee3f1843717c0fc0bc03ec21f16a3c7fe4a9f57dd1b87800fb01223ba37b03ec17a3c7fe487807f40fb04b2a7d5f7458d96d19ddbe5338d10bc51d92dcc144431110c6e4764b73053743b528fd47576194e8babe7439c6c242701750b5c45d42d711750b5c42d710b5c6e49bc20d53dd0e85f45f00ff087964e8b22bc27c2791bc17d17cc0ed4a5b255139f179c16d0ad1be11d4d51ae133203703342b63cbd06d3110bc4fcd1d4d109175c4ed4fd8a5762ccd49d86d85d40db16061b4c46d311b4c6ebae39fc04890e4fe87f42f80fb061de553dbe0639f1b417c179c18d5ae0c516d19dd336ebaebae49bc23d20d4ae89ec7f7039fc20d59d47f709fb75cd55e09ec7f7097a726f1b8ba656c9563551ae133063743f62873f11cfc6ebae391b4782dc0c8301229b35772bc17dc1b1e32bc17cc1dd61e62e997f8615e14d47f47e85f45f3097a9fc713e0af07e86f05f45f308fa7f693b696c955133f6286375336444342db1175c6eb926f05b46366776b84cd4763043b13723343c62b40b6c46d4fd8a57838bcc780d173c20370112c444b11e01790be03ec07805e42f80fb01e01fc0be03ec15c944e0d50e85e42f80fb04f78fb660cc7f07dc2f80fb0574),
(600,0xfbc13d07d0d4b730ed4a1a2d1dcd4e45e85f45f05e40db08b477353917a17d17c179036c20c94e47f45f45f05e40db0bae8355f72ba1fd17cc132a2d20c87e45f05d82fb03c4887f42f85f03ef02b4579351d8c7755391fd37217c17a0b6c0ad55e0e1c68b24b63b31fc17d17c179037036c1ff928b46b46b25341bb17e17d1791780bd036c1a1473b18b453403817e17d17cc058b46f35f74f20bd0b6037c0c8b46f35f74f20b60b90b5036c0a47a03737a3783721f41790fbc13d0d8b40380367f27745f4476433374c0cee080ac202b04331f40b6038c4715fd14c85f61ca0ccdd02d40df06bb1abe0fe247375a02b080ac14d19d59d10d05f45f05ec5e43f00df0690c11d718b267417d17c1780fb0bbc15e4d4b730ed4fd8a185afa1fa64fd0cd43e31335179036c45e40dc0db110f179c62d10d90d46e85f45f02f02ef093d4b7305e40df14783f6299e871854f63bb627da211010a038c4440acc5e711101f4038c40e31bae5f72bc2ba1fa17c03d03cc13a3c7fe6b948ecca10bc4ad15e4d47630714c2b11cdc4fccccf11cbc55e4d30ad851f53cbcc2d40df11cdc472f14b73044042b13b53f628511010bc44431110c6eb84805f03f00fb017c0fc03e),
(600,0x3790fd0b6c13ca4e1cde0ed6558d59d943d2dcc3b5286038037c40e00df1038037c40e31038c6eb84907f45ec2fb01e3c1cd57dd7db0719cdfe5754712577317a0fc0be038c0e1251fd53217b0bec24e20ed61fd3f717b0be0bbc17d66f27f5b6356b8306112037c4ecdff925133c7382db1110c6eb9dcd1d4ed06f05f02ec0f706b84ce4b7304400e313361c73c2db14b23b23c6a7d44dcc0df18350be1f717e17c0fb0b603ec0dcf1ba0d47f45f05ec3ec2f80fb03d1d8c5391f717d17c0fb03ec28f1ff8cdd21870b6c42db10b6c6eb9dd06f03f03ef0a7d45ae0c7745391fd0fb0b603ec19dc76f85131844315333337fe48fc8e1f743943537217e17d17c0fb03e03dc23f180b6433372c53d16579344482db10b6c42db10b6c6eba0d55d4ae87f45f308355f75752ba1fd17cc176356b83075754772bc1bc1bb17c0b6c29f58e115b25544c4431112c44411dd1d50cc6f05f30638468f077fe6b9337486037c53d07d15e4d3b32b4038c4ccc6d4e3f628530ac603301cec444b13b347630dd0a1e033080dc00e317741fd0be1bb1b80fb038c0d4764b73071cf1f4c473f1baebae7743f71fd1bb0bec07802fb06b46f57f95d55133d1d877740be3791bb1b8),
(600,0x8388ba6575444a0d69ca3d0ae87eb06f94e952eb8798ae87eb01e61202bac19cd755be5353593d607944507e83e40f7073783b87c58cbae8748f44392ba1fac0c830320c0c8708388ba6581297355f61fac18d65e9c5d6cd46f94d5d8cdc62c7873a728351fa2b717c177037c049c4847ecaf0adc5dc0df0b8c8474308385f72c49c484af0adc7ec5df03361d5cd1e50ccaf07e86f302f63371999321fa9b38f42bc2b7177037c1bf26553c98e117fe6b9484400e313b3038c44400e315345f763844b3331b5380df1037c40df11271220372bc2b717c0fbc19d555111b6c6eb8c84be05f305b35121281222f81bc17c03cc15d865f744cc8b10ac6ebaeb8e7c453067555be1444c10ac55d8b192f9f10ac6eb9cd29c8dd45f03ec2ef08fa44c10ac55d8b93b192e67f9a10ac46d80df1191e23f183b3c4ecf1ba3ccaf05f03f00fc0f307fe6b9494d17dd8e112cccc6d4e4f41f434fd8a14c2b180cc073b1112c4ecd1d8c37428780cc20370038c6eb8de47f46e03ec2f82ec0f80f706774cf10cc55e0e351d92dcc1c73c7d312b40b6c4ad02db12b40b6c473f1b9dd07f46ec3f42fb01252bc1bb0bec1bd5fe574d1d871231cf2bc0fb0be03ec07d1be0d114436),
(600,0x5465b33b3506d8ecf11b6c46db1bae320c26cd4e51e50e80fb064b6f8184a04814e46d85f00fb0675569c86d94e50e47e85f00fb08fc604a60d47e85f02f00fb07362f787b5d6cd436ebae320c04807ec0ff09bd9fe6a3ce0d45f00ff06b587c587944640f308388ba93c650e45f03f00fc0f80f308bb8fc60d5f72c65335783874f23f2443d71baebae320c0c83073687b5d46776b84cf1e2d23d0ce4be03ec3e43d40fb02cd112c444b1112c6e873a723391fa17cc04a60d47e85f3073687b5d4320112c19ddbe5335ad8b1cfd15a724b61fa43933417c1780bcc14d64f58baebae3212f817cc1ad9563550d5f72d3c8fc87d913743340b6c54ce0ed63b31b731ff921b60b6c46d82db139f1b60b62bac0e7d3ccae85df039f4f32ba177c06db1b8e7f039fc049d7d87f7093997a722e992ce7f06732f654cb95ccbdccd911c65e0d55dc2d94e13e53d4aeb09bc2f96e9c87e94dd3e11d10d8ae86ec3e70338682db10b6c44a47885dc2ef039f177c04a478b06b883b4763076f987c2c6572674737586db13354786144c4480df1112037c444b11e34b62bc1fa0f9c21ce6ccaf0ce47e83e70b849cce4af07e85f30320c049cce4af308b89bc6e3ce9c8ce45f30),
(600,0x3352f21780b6c0c39f5390fc03dc1aee42f4374c4bd0dd31ba3cc7f47e82f40fc0f70384a442d0dcde87dc0f80f70360ed1d8c1e1f1610bc442f110bc6eb8c8701dfb449adc22ea4f191e21fd03fc19d21f1683a398d5ae0c9b35391fd17a0bc03ec0e7f06353b26b8316d19de1ecd5131d1dd71cbc472f110ec4437147334e7c72f06356b8326cd3dd0e8bcc6e85e03f02fb05b48fb6545f54c7d4f5762c680cc06e311b8c46e311b8c6eb9fd15dd3e40fc0f705f367554d5774f75384f917a03f03dc0de146b84d6d9138c186e02d80e311cfcc6e313f31b8c62d06e0fdc7e45ec5e02f82ec0f70476307038c40e31038c54e0fdc5ec2ec0fc0f705383f71fd17b0bb03f03dc075f56b84cc191c8dc8e9fd3c72c6db11b80b6038c4fd474f92e6f1b10d1b6c43d40e310f5038c43d40e31bae320c18d153c4365ce0d45f02f00ff038c800e306f93f52d3e12e45f03d42f00e3093b9fe6a9ca0d45f03d42f00f80e3073687b5d6d19dd33461c3d52cb10f5c43d71b8c84be00fb02c4a07803d40fb06771c4a54e50e47dc6e80fb08fc604a60d4bd47dc2f00fb073687b5d36f836ebae320c20d50e82f80fb08fb644a60d45ec0fb073687b5d8d0f6f83474f22f6),
(600,0x39f0f5038c18d5ae11d8c516d19dd334780dc0e7ce3301cfc62d15e0ddcce46f03ec2fb035cd9cd0ee06f05e83f02fb0abf397d90e90e46f02f82f00ff053593d61cd94c96dd6d0dd06f02f80fc0f7083b59c30dcc0e311cfc4dcf139f113c0e7c44f039fc0e7f039fc1cd61ea3f18593cd13c7954e51cc7e42f305b287b5ee4758ba4f76553443b1bae39fc16d19dd35f444fc8d57839439f113c0e7c44f039f114c0e7c44f06774cf365c95e07f43ecce47e82f82ef0704331bae39fc0c8707f983a5cc847e40ff067483b5943c7884307f43ec2ec0ff0677353578380e31b84947e47dc2f82ef087a3c43315783a3f0d53593d611d8c1e0370373038c473f18b40be47a4361f70fbc27f8d10ec63ccde8ec87dc3ec0ff0360dd5e0e50710cc40e311284361fa0fb0bbc04310d87e83ec2ec0ff03a7f8d1c4a11d10d8ec82ec0fb08fa1f6453e0ca725f247a4394364353bb1ba17803ec1853343a0be9b347a43617803ec073f14379b34361f70fb0bcc26cd0d87dc3ec2f82f309b34361fa0fb0be0bcc13cd13e7f8d5f69b38f44363351fa03ec13e11d8c1e0dcef6693b68bd312f4c4bd3139fc0480bd07f40fc0fb03a3d10e50d4eec7f40fb0619dd334739f),
(600,0xe40ff0399dcd6356b84763071cbc4bd3110bc51d8c3f51d5d9de8b10ec47d42db11d5c99d0dd165131872f110e1b81b6c461f51b80b6038c479bc6e0340df080d037c073c0df1112c444b1b95d13d4f307d71576337184406db13f35f733644d1cdc54ccccd5e0e2c77fe484406d87d3111210a0b6c4ad06d82db14b718c2f43332b4038c46d4e3f628530ac44407d03d40e3180cc044842f13f52c4483d713b3374291d8c1e033080dc00e31baebae39fc0c8301225370bec27f9a7f987b5d56356f8516d19dd33c433157838d4764b73072f40f5037c444042f1110c4ecf1110c54d113842f14764b730710d373037c47d4f355d8b0b61b6c473c3d711b60b6c46d82db1bae39fc1fd66cc6ec2fb083b87c5915f52ee2f54761e1ce6cc7e4af06ec2fb05b24732f6566cd3e53d4fdc6ec2f82ec2db09fd2f96d8d59d944cc3c73f11cfc444315763f52c76b93374843f1baebae1229b32bc0fb0be03ec0c84453073783b5956766f8518e113d2dcc10f10ac55d8b4f41f434ed4a1a033080dc072f11cbc4bd31b8e7cdd4ce43ef0456d0ec8d39f1131cbc17d4f63551ae1330b0f50b6038c43d42d80e310f50b6038c60370bae39fc1ad955f746e47457838fd4b),
(600,0x49bc0c7b08f47b45b72bcc1c8f46f42bc1bcc25edb5956774d1362d23d06f0be03e40f308b48f41bc2f80f903cc0788af03e40f308f42bc1fb1bc03cc0788af00f308f42bc03cc25ea7f1c6f94d1b91d60e13dd954d2c5e718f27762f817d1790f903cc0ba3c747177c51cf1bae1267b3179c19ddbe5373687b351dcb1e5e17abd53b79ff9ae52112c444b1112c6ebae39fc0e7f01e0b707f46b62bcc1f9fe6a1ed79b36351fd0fb03ec25e9c5b255eed46774c790af0dd87dc0f301e55392f80fbc0798448be0ae83ef04d6cd41252bc3761f703cc24deaf54ede7fe6b94ae57953a752d314f96e3f0d2c7478604471baebae321113c17cd9d5de5583d6f87bb513638452d8d1f22f420fd8510a0b6036c44282d80db110a0b6036c44280db1036c6e41cc14dd3e0de47f42fb09fe6a6ccde4af02f80fb07f987b5cf8f48357762ba1fd0fbc1ae0fd859b34f62ba1fd0fb03e036c23f24f5867736e39f1d3c04995e14d53cc7f7093997a71ae053723f577a2c710ac4e7c5e7039f10ac1de8b6b8157ccfcd8e07d910b6036c4de0be5b5b255eed44c8cd2dcc3b5289d060e71b01cbc47d42d80e311c4342d86db110d0b61b6c6033080dc00e3139f179c0e7c4305),
(600,0xeb03f6660f487bb50fcf10f5c4fcf1bae39f113c1de9eed46f94cfd4b20773c37e9c3d51cf15345e3e92e5a63846ebaebaeb8e7c44f06755544d7dd134bbaeba3d20d53c8ae87f43ec0fb06774d134e7c7dc6f30baebae39fc0e7f05374791fdc25ea7f1c6555138fa462d14e4bedadd1e87df09fe35a4f2c53cb1bae9b35392fb2bc03ec19d55523d20d53c8ae87f40fb06774d1361f16bae8f48354f22ba1fd03ec19dd387b351dd72c7baebaebae39ec0e7b05b75781fdc25ea7f1c87c5a0d5ad4ae87f40f308fa9fe6956774d7dd134b1d4ede1790bac5d1b80f9c5b111c44471112c6e1281233782f81bc17903cc141281222f81bc17903cc14c9be535f744d2c4471112c44471b8c830320c0798487083697b6d65f34cc8074706f8519d5544d1291e21b82f803cc2eb8c8701291e2c04a478b09b35381bcc25edb661f165541281223751bc1b803cc0d8348352bc1fb1bc03cc19e20444a4788444be0ae80f30320112c0c830320c0c8301245b75782bcc1c87c595532459dcd6f94c44b11291e21142f80f9c1cda1ecd4775cb111179c44a448ddd8be05dc3e40f301291237762f81770f903cc15e4d53a2e8f1d1ee8b48f41bc1792f80f903cc0bbaebae),
(600,0xc1ae08c859b35351fd1720fb0f503ec23f24f589b30be23d1fd0fb03e03dc25e45e4be9d5b27ba55be146774c43041712f257838d4761d2dcc1120f5c44483d710f5c43d710f5c6eba6ccde47f43ec2f82f00fb03c79b32fb2ba0fb0f50bc03ec1de8bb8fd87dd95b2560f5be1eed44d2d8d20fcc3db13f30f6c43db10f6c63d20d4de46f47f46f00f3041c0f6c10743db05b757823c1fd0f6c25ea7f1c87c5888b29b323c2f81fd1bc03cc1dd4ddd95f355be533f52c73211d12b623d1b80bac0e7c744ad86e02eb03211141b80bac2e321113c19ddbe0d1e24731fd1f703cc1be5de8b4eeb8c844530321c04a478b01291e2c26cdbd54e307e5edb87c58c8706f35b25d955de8b4f237648c84fcc8e07e43f43db06762f53e0f481c3db10f6c43db1b95e0becaf08ec7ec0f30215e0becaf03d80f306756f835577a2c78f41fd4f447323d1b80bac12ca5e937365b75781f92ba23d1b80bac19da9f8f9399fc71eed42f3c43d71373c6ebae6b74f82ba23c1fdc1adcde48f07f706b75b737923c1fdc1c87c5956776f94cd3f52c81dfd29c93c94e54dcad86e02eb0373c4fcf112937a379539373c1be0d1e2d0bed4e4be83e43d40f302e6cd9dd3c94e51e46e02),
(600,0xb7c4fcc2df12f3c6eb8c84ddc2f80fb083d77a517d4f39f0ba03ec17cd9d4fcd16f94cec8d2c83f32f2c4fcf13f3c6eb8e7f05f56f94cf47438b39f3753393320fbc2eb8e7f05f54cf39fc0fcd7dd13b22dbe0d10cc4bd3110b2f3c4d2d3e1a3f3c4de4be9d50fcc2df1373c5fd23d0dd4ce43ec0fb0b8c8709b33f937b17b0bec176b84c48a6cc3ec2f80fb06754f344f83d6f852eb8e7f05f36b84d9d513f253739de4d2f42053f30b7c4fcf13f3c4bd312fb17b17a0f90bd0ba03fc2e4f35345f7461e8f8bb38b3f30b7c4bd0814dcc2d319b32fb37523d0fb03ec2eba6ccbecbd40fb087a3cb1283770fb03ec20f4bd081284783730fb0b403ec19d51166cdcd02d0dd43ec2f80fb083570dcf11792fa75be140b7c42df14781b80fb03f03ec2e9734780fb03fc1ae13537219d51779162ecfc8bc8e8fc364f5810c0b44f2c4bcc2df110c0b4c44331bae321c0c87073637ac29f9c8fa9fe68fe8de82f80fb08fc93d60f67577934edc82f3c4ed1de88d21f0b50510bc442f1bae321c25ccde80ff08fc93d60e67577934bd086b8154c8fcd310c177c54c93cd76f6460ed67ba544143d40e311050f5c44143d711050f5c63d0ce48f47f43ec3d40fb039f0f5),
(600,0x31ec1ad53e0ee309fe6911e01cd0be03ec0f8b447917b03ec20e24f1977955be533444b1112c47804482f80fb06763dbe0d47477a50e2c4443d40e318356b50be1f7179c044b1b9ad54e4be05e7051ccd3e05e705326774d13f52dccd1c87f03f03d42f705783a0c94e63d11e87f07dc3d40e308d0747dc6f03d40e306be9e3d1ccdbd07f07ec7dc3d40f80e305386cd1c4440e31111038c5cd8eec5e40fb0baeba2d06f306b54f81bcc1a77955345cd87f00fb08bb5783878b45354b22f403ec1de947363bb3751f70ba03ec20e19038c54e13e5b8fc34b1cdc65c8eecbe03e42f82f02eb02dadcfd8eec7f07d43f42f82f301d5d21e8f937604485df11110f5038c478b31f71b817a1791770bc03ec20370112c6e7b31790bc03ec19d9be144f344ee8dcc7f06e03f02f00fb05783878b357317a0bc0ba03ec13d51dc7d4b3dcda1ecd9785c4443d711122f3c44483d711110f5c6eb8c7b0121b4772dc29f9c6f850f8f47b31bc1b8c0fd61f0b8f47b31fb1bc03cc14c8fcd38b41bc03cc24ddbd14ccfd23f18b94c93cdcd8bde1ed76757795511cd6b53b95aaf5e7fe48414fcc3d82df12f42052f30b7c443312f4c442cbcf134b3730b7c4bd0814fccbcb13f3),
(600,0xee1ea3f188b41ba03f03ec1ed9fde3ee4f193d1d0eb8c830320c0c8708359fc723f181295395374f80bcc27f9a7f47b25390bc03ec29eebf5f459dcfd4ee07038c4fd51de1ed75b251de556f94cd2e03701122f3c444b1112c6eba2d23d03f00fc0fb0125b4e4adc21ea3f188b48f40fc03fc18cdad61f1677a517d538b48f44b217a0fc03f03e03cc18d1de55b94e27f53e5b3cd3f3c6eb8c83083503f03ec22ee3f189738350bc03fc1ad61f1667577955be533f3354d17dd138b1110f5038c44443d71111c47371b8c830320c04a478b083a87b5d64cc8305f44f3444a52e0dcc7f03ef08fb93c65cd87f06f05ef09395f6a7eabf707347f03f03ec0ff08375b59bd9fe687347f05e83f00fc0fb05b38bb87a8fc61be143cbd318f48350ba03f03e03cc07805f40fc0fb01e217d03fc1ad61f16534460d4bd00fc0f80f308bb7768fc62e1291e21d2c1de9473683a47787b5d9ddbe533f52ce1120f5c444711298354721bc0bc03cc0e4adc1add3e12e706b75b34f84b9c165324e3ea7f9ab94e13e5b2ee320c0c830392b708fa9fe6966f8518d13ccbd4fbae1291148351fb03ec146343d3cdcd8bde1ed767545de4ee1534780dc0448bcf13f3c4bcf11cdc6e),
(600,0xee9f5db8488af0ad49ec9e48ef02a9f0ce9eb8ed8ae185f355346e3345772b63dbe89111036c44443df1111c444b1b8c8445301291e2114c1dd61e59553c98e1131eecfd8a6fa260f4edd40f71780b7c4ae5a7fe37648bd080f60b6038036c43d82d80e00db11120b6036c44482d80db10b6036c66cd4e4de08f07f43ec2f02d80f80db05b2779559dd2d8d83d204444331111c6eb926f09733781fc03fc23f24f588f43781fc03f03dc20ea1ed75b57fe499dcd6b847631eecfd8a2375783944c4440e31111038c444712f4c4bd319738331fc0fb0bc03f03bc107044705f7638459ddbe535b57fe6b948e112c62cd5e0becaf03e40f80f00ef01265782bc1fb03c03bc0c830320c04916dd5e0af30721f165326f94dff9ae526755f763845de4ee1534a11210bc444b1baeb8c84be00fc0f70321c079701e5c23cd7db0abf7198bb93d620e9777a7bb51be535b57fe6b9495e0e372291d8c3f52342c9cc71603703f30f60b7c481110f5038c44443d40e31373038c6ebae9b353947323c1fd0bc03e03cc20f5de946776f94d12f4c55e0e3f52d2d8d207373038c4bd03d712f40f5c4bd03d712f3038c4bcf1b8e7b01225374f82fb03fc27f9a8352fb03f03ec22),
(600,0x2bc0fc03fc22e1de51d4d6e2d23d13d49ec3f03ec0ff047483a5dae0cb8e7f08f42bc03f03ec1fde4f198b42fb0fc03f03ec20ea1ed7351d0cc9be5de8b5b25544ce245d43eb153b7842b110ac44944803e85f45dc3f00ff010ac442b11e22bc0fb0fa03fc19d5de554cd44e109175c62d23d09ec3e85e85d43f00ff0175c45d7141d17503fc19d89ec9e40ff0321c1de51d4d83893c663d17e0af09ec3f03ec0ff04775d54ccc8b389112c444b1112c444b18b48f41790fc0fb03fc22d23d09ec3f03ec0ff05724ce34c261ce6ccaf14e4ed05f45d704f244c84448be09c85df077a2deed4111c44471111c444b1111c4788444af03ec0ff06757797ba55138d30bd0acb14f92c9e9b11110ac44484245d7124ed567fe6b94844842b1112109c44484271109c65c8be05e43ec0fc0f40ef05b57fe6b96fa4a2ed3d8e8fc34947860fd8a1750b7036c45d42df1175c45d71175c6eba2cd3e4ae89f09e45f706384491e63783772ba17503dc1de4dbae8f437b3782ba27c27b03dc0d259cd1cd75b2560f5eed46b84cecca3730f70b7c4ad8f30cd313f3233c4a233c48cf1233c449c4882ec9e48ef01271222bc27923b233c0a1210bb23bc0484af08ec8cf0299d67),
(600,0xcdeecfd8a320f4edd42f4205909c04471111c44471111c444b13f3c444715746b9498e113cc2ca1111080f7c493732b2c43df10f7c49d71373c55dcf30a275c4fccac8b252d8d0f72342330f6c54dce2044841c3d42db10f70f60b6c444841c2db13730f70f6c444b1baeba6ccde4de07f43ec2f80f80f705b2560f5eed46774d2d88b92d08c95dc947630f2844442b10b6c6ebae8f48354732ba1fd03e03cc1de9eed46776f94d8e11332292d882733f52cd11110cc44444331373c44331476310704444330111c5074737073687b362c87f4ee87f03ec0fc0ef03f44763175b56b96fa48ad87dc2db16443314f647860a2444442b1111109c4dcc93f52c41c3d83d42db1537215e0e1cfccbcb11750f7c45d43df12f40f7c442c3df147534c2c980cc203701113342f2c4c2c4485d71112175c44471112c6eb84944805f43f00ff012517d0fc03fc20ee1f167ba558d9ae135345f744e11210bc51d4d30b1cdc444713732ccd15dcf2603302f3c4cd0bcb1313e4b27a6dff92baebaebaeb8e7c44f0675779557d146b84d138d30bd0acb12c4245d71109175c44245d71109175c45d717f48f42bc27b1750fc03fc2e49bc04993dcaf00ff077587993c6518f4577),
(600,0x5f744f112c4fcd1d4d2c4471baeb90730320c07807f30a7eabf71ee563211b9c1cda0e9712237b1fc03fc20dd6d66f67f9a518d99dd33d1d4d2f35781ce19be8911210b2740b6c46dcc7fe4a42701730b6038c4710ac44245d71247142db11c50b6c47142db11c50b6c42db1b8e7f039fc079447f01e611fc25e9c8fc93d617311d4939f1770bcc0cc89ccb5374f84732ba1fd1730bcc0ce27f9a5b255be146774cd1c42711c50b6c4753b78ed460b61790ba0b5c5d909c04444280e31111038c444b1112c6e32117a03f03bc18d99dd35b557838d47630bcdbe891c4485d71111c44471112c444719b32bc1fb1bc0bc03c03bc22ccaf07ec6f46f02f00f305324d9d5de555f744d2c4487145d712473b533719ff9ae523f6285d40e00db1175233c441c0e314761c4309d02db12b63cc373037c4fcf1baebaeb8c806e40ff08b34b823c03fc0c8307347b95a3ed94f823c17b03fc16d66f67f9a779558d935f67fe6fa48f391d4d175c4fd12dcc245d40df13b53f6287c86112175172036c444b1112c444b1112c6eba6ccce87f42f80f709b337b33a0be03dc1fe575b26f7779559ddae134b43cd2471b4c47c92dc63f3175037c47d91112175c444841f14761c6),
(107,0x271b0273038c46d00e3110bc49cf110bc4fd0c247d47cc0e311cb18fccbd05d42db146037080dc20370111038c44471b91cd3d4f2f41f5c55e0e34b1c680d173c04485d45cf180dc04471112c4fcf1534)
]
set_option maxRecDepth 4096 in
set_option maxHeartbeats 3000000 in
private theorem cert_ok_45_9 : (runCert 45 45 24 22 12 true noStub 200 ⟨0, 0, certBlks_45_9⟩ 0x100000000005 0xfffffffffe8).isSome = true := rfl

private def stubs_45 (I U : Nat) : Bool :=
  (I == 0x100000000097 && U == 0xffffffffb20) ||
  (I == 0x100000000017 && U == 0xfffffffff20) ||
  (I == 0x100000010007 && U == 0xfffbffeffe0) ||
  (I == 0x100000000007 && U == 0xffffffeffe0) ||
  (I == 0x10000000006b && U == 0xffffffffd00) ||
  (I == 0x10000000002b && U == 0xfffffffff10) ||
  (I == 0x10000000000b && U == 0xfffffffffd0) ||
  (I == 0x100000000003 && U == 0xffffffffff0) ||
  (I == 0x100000000015 && U == 0xfffffffffa8) ||
  (I == 0x100000000005 && U == 0xfffffffffe8)
private def certBlks_45_top : List (Nat × Nat) := [
(39,0x2a0f0b2c1b3102b2cb2c132274187cc50ecb1efd0b2c2b41c6cc40f2081)
]
private theorem cert_ok_45_top : (runCert 45 45 24 22 12 true stubs_45 200 ⟨0, 0, certBlks_45_top⟩ 0x100000000001 0xffffffffffe).isSome = true := rfl


private lemma r4_all_3 : ∀ k < 4, R4B k := fun _ hk => r4_bound_le_3 (by omega)
private lemma r4_4 : R4B 4 := r4_bound_4
private lemma r4_all_4 : ∀ k < 5, R4B k := extend_r4 4 r4_all_3 r4_4
private lemma r4_5 : R4B 5 := r4_step_up (by decide) (by decide) (r4_all_4 4 (by omega))
private lemma r4_all_5 : ∀ k < 6, R4B k := extend_r4 5 r4_all_4 r4_5
private lemma r4_6 : R4B 6 := r4_step_up (by decide) (by decide) (r4_all_5 5 (by omega))
private lemma r4_all_6 : ∀ k < 7, R4B k := extend_r4 6 r4_all_5 r4_6
private lemma r4_7 : R4B 7 := prove_flat_hex 7 0x41 0x3e (by decide) (by decide) (by decide) (by decide) (by decide) certBlks_7 noStub r4_all_6
  (fun _ _ hs => by simp only [noStub] at hs; exact False.elim (Bool.false_ne_true hs)) (by exact cert_ok_7)
private lemma r4_all_7 : ∀ k < 8, R4B k := extend_r4 7 r4_all_6 r4_7
private lemma r4_8 : R4B 8 := r4_step_up (by decide) (by decide) (r4_all_7 7 (by omega))
private lemma r4_all_8 : ∀ k < 9, R4B k := extend_r4 8 r4_all_7 r4_8
private lemma r4_9 : R4B 9 := r4_step_up (by decide) (by decide) (r4_all_8 8 (by omega))
private lemma r4_all_9 : ∀ k < 10, R4B k := extend_r4 9 r4_all_8 r4_9
private lemma r4_10 : R4B 10 := r4_step_up (by decide) (by decide) (r4_all_9 9 (by omega))
private lemma r4_all_10 : ∀ k < 11, R4B k := extend_r4 10 r4_all_9 r4_10
private lemma r4_11 : R4B 11 := prove_flat_hex 11 0x401 0x3fe (by decide) (by decide) (by decide) (by decide) (by decide) certBlks_11 noStub r4_all_10
  (fun _ _ hs => by simp only [noStub] at hs; exact False.elim (Bool.false_ne_true hs)) (by exact cert_ok_11)
private lemma r4_all_11 : ∀ k < 12, R4B k := extend_r4 11 r4_all_10 r4_11
private lemma r4_12 : R4B 12 := prove_flat_hex 12 0x801 0x7fe (by decide) (by decide) (by decide) (by decide) (by decide) certBlks_12 noStub r4_all_11
  (fun _ _ hs => by simp only [noStub] at hs; exact False.elim (Bool.false_ne_true hs)) (by exact cert_ok_12)
private lemma r4_all_12 : ∀ k < 13, R4B k := extend_r4 12 r4_all_11 r4_12
private lemma r4_13 : R4B 13 := r4_step_up (by decide) (by decide) (r4_all_12 12 (by omega))
private lemma r4_all_13 : ∀ k < 14, R4B k := extend_r4 13 r4_all_12 r4_13
private lemma r4_14 : R4B 14 := prove_flat_hex 14 0x2001 0x1ffe (by decide) (by decide) (by decide) (by decide) (by decide) certBlks_14 noStub r4_all_13
  (fun _ _ hs => by simp only [noStub] at hs; exact False.elim (Bool.false_ne_true hs)) (by exact cert_ok_14)
private lemma r4_all_14 : ∀ k < 15, R4B k := extend_r4 14 r4_all_13 r4_14
private lemma r4_15 : R4B 15 := r4_step_up (by decide) (by decide) (r4_all_14 14 (by omega))
private lemma r4_all_15 : ∀ k < 16, R4B k := extend_r4 15 r4_all_14 r4_15
private lemma r4_16 : R4B 16 := prove_flat_hex 16 0x8001 0x7ffe (by decide) (by decide) (by decide) (by decide) (by decide) certBlks_16 noStub r4_all_15
  (fun _ _ hs => by simp only [noStub] at hs; exact False.elim (Bool.false_ne_true hs)) (by exact cert_ok_16)
private lemma r4_all_16 : ∀ k < 17, R4B k := extend_r4 16 r4_all_15 r4_16
private lemma r4_17 : R4B 17 := r4_step_up (by decide) (by decide) (r4_all_16 16 (by omega))
private lemma r4_all_17 : ∀ k < 18, R4B k := extend_r4 17 r4_all_16 r4_17
private lemma r4_18 : R4B 18 := prove_flat_hex 18 0x20001 0x1fffe (by decide) (by decide) (by decide) (by decide) (by decide) certBlks_18 noStub r4_all_17
  (fun _ _ hs => by simp only [noStub] at hs; exact False.elim (Bool.false_ne_true hs)) (by exact cert_ok_18)
private lemma r4_all_18 : ∀ k < 19, R4B k := extend_r4 18 r4_all_17 r4_18
private lemma r4_19 : R4B 19 := r4_step_up (by decide) (by decide) (r4_all_18 18 (by omega))
private lemma r4_all_19 : ∀ k < 20, R4B k := extend_r4 19 r4_all_18 r4_19
private lemma r4_20 : R4B 20 := prove_flat_hex 20 0x80001 0x7fffe (by decide) (by decide) (by decide) (by decide) (by decide) certBlks_20 noStub r4_all_19
  (fun _ _ hs => by simp only [noStub] at hs; exact False.elim (Bool.false_ne_true hs)) (by exact cert_ok_20)
private lemma r4_all_20 : ∀ k < 21, R4B k := extend_r4 20 r4_all_19 r4_20
private lemma r4_21 : R4B 21 := r4_step_up (by decide) (by decide) (r4_all_20 20 (by omega))
private lemma r4_all_21 : ∀ k < 22, R4B k := extend_r4 21 r4_all_20 r4_21
private lemma r4_22 : R4B 22 := prove_flat_hex 22 0x200001 0x1ffffe (by decide) (by decide) (by decide) (by decide) (by decide) certBlks_22 noStub r4_all_21
  (fun _ _ hs => by simp only [noStub] at hs; exact False.elim (Bool.false_ne_true hs)) (by exact cert_ok_22)
private lemma r4_all_22 : ∀ k < 23, R4B k := extend_r4 22 r4_all_21 r4_22
private lemma r4_23 : R4B 23 := r4_step_up (by decide) (by decide) (r4_all_22 22 (by omega))
private lemma r4_all_23 : ∀ k < 24, R4B k := extend_r4 23 r4_all_22 r4_23
private lemma r4_24 : R4B 24 := prove_flat_hex 24 0x800001 0x7ffffe (by decide) (by decide) (by decide) (by decide) (by decide) certBlks_24 noStub r4_all_23
  (fun _ _ hs => by simp only [noStub] at hs; exact False.elim (Bool.false_ne_true hs)) (by exact cert_ok_24)
private lemma r4_all_24 : ∀ k < 25, R4B k := extend_r4 24 r4_all_23 r4_24
private lemma r4_25 : R4B 25 := r4_step_up (by decide) (by decide) (r4_all_24 24 (by omega))
private lemma r4_all_25 : ∀ k < 26, R4B k := extend_r4 25 r4_all_24 r4_25
private lemma r4_26 : R4B 26 := prove_flat_hex 26 0x2000001 0x1fffffe (by decide) (by decide) (by decide) (by decide) (by decide) certBlks_26 noStub r4_all_25
  (fun _ _ hs => by simp only [noStub] at hs; exact False.elim (Bool.false_ne_true hs)) (by exact cert_ok_26)
private lemma r4_all_26 : ∀ k < 27, R4B k := extend_r4 26 r4_all_25 r4_26
private lemma r4_27 : R4B 27 := r4_step_up (by decide) (by decide) (r4_all_26 26 (by omega))
private lemma r4_all_27 : ∀ k < 28, R4B k := extend_r4 27 r4_all_26 r4_27
private lemma r4_28 : R4B 28 := r4_step_up (by decide) (by decide) (r4_all_27 27 (by omega))
private lemma r4_all_28 : ∀ k < 29, R4B k := extend_r4 28 r4_all_27 r4_28
private lemma r4_29 : R4B 29 := prove_flat_hex 29 0x10000001 0xffffffe (by decide) (by decide) (by decide) (by decide) (by decide) certBlks_29 noStub r4_all_28
  (fun _ _ hs => by simp only [noStub] at hs; exact False.elim (Bool.false_ne_true hs)) (by exact cert_ok_29)
private lemma r4_all_29 : ∀ k < 30, R4B k := extend_r4 29 r4_all_28 r4_29
private lemma r4_30 : R4B 30 := r4_step_up (by decide) (by decide) (r4_all_29 29 (by omega))
private lemma r4_all_30 : ∀ k < 31, R4B k := extend_r4 30 r4_all_29 r4_30
private lemma r4_31 : R4B 31 := prove_flat_hex 31 0x40000001 0x3ffffffe (by decide) (by decide) (by decide) (by decide) (by decide) certBlks_31 noStub r4_all_30
  (fun _ _ hs => by simp only [noStub] at hs; exact False.elim (Bool.false_ne_true hs)) (by exact cert_ok_31)
private lemma r4_all_31 : ∀ k < 32, R4B k := extend_r4 31 r4_all_30 r4_31
private lemma r4_32 : R4B 32 := prove_flat_hex 32 0x80000001 0x7ffffffe (by decide) (by decide) (by decide) (by decide) (by decide) certBlks_32 noStub r4_all_31
  (fun _ _ hs => by simp only [noStub] at hs; exact False.elim (Bool.false_ne_true hs)) (by exact cert_ok_32)
private lemma r4_all_32 : ∀ k < 33, R4B k := extend_r4 32 r4_all_31 r4_32
private lemma r4_33 : R4B 33 := r4_step_up (by decide) (by decide) (r4_all_32 32 (by omega))
private lemma r4_all_33 : ∀ k < 34, R4B k := extend_r4 33 r4_all_32 r4_33
private lemma r4_34 : R4B 34 := r4_step_up (by decide) (by decide) (r4_all_33 33 (by omega))
private lemma r4_all_34 : ∀ k < 35, R4B k := extend_r4 34 r4_all_33 r4_34
private lemma r4_35 : R4B 35 := prove_flat_hex 35 0x400000001 0x3fffffffe (by decide) (by decide) (by decide) (by decide) (by decide) certBlks_35 noStub r4_all_34
  (fun _ _ hs => by simp only [noStub] at hs; exact False.elim (Bool.false_ne_true hs)) (by exact cert_ok_35)
private lemma r4_all_35 : ∀ k < 36, R4B k := extend_r4 35 r4_all_34 r4_35
private lemma r4_36 : R4B 36 := prove_flat_hex 36 0x800000001 0x7fffffffe (by decide) (by decide) (by decide) (by decide) (by decide) certBlks_36 noStub r4_all_35
  (fun _ _ hs => by simp only [noStub] at hs; exact False.elim (Bool.false_ne_true hs)) (by exact cert_ok_36)
private lemma r4_all_36 : ∀ k < 37, R4B k := extend_r4 36 r4_all_35 r4_36
private lemma r4_37 : R4B 37 := r4_step_up (by decide) (by decide) (r4_all_36 36 (by omega))
private lemma r4_all_37 : ∀ k < 38, R4B k := extend_r4 37 r4_all_36 r4_37
private lemma r4_38 : R4B 38 := prove_flat_hex 38 0x2000000001 0x1ffffffffe (by decide) (by decide) (by decide) (by decide) (by decide) certBlks_38 noStub r4_all_37
  (fun _ _ hs => by simp only [noStub] at hs; exact False.elim (Bool.false_ne_true hs)) (by exact cert_ok_38)
private lemma r4_all_38 : ∀ k < 39, R4B k := extend_r4 38 r4_all_37 r4_38
private lemma r4_39 : R4B 39 := prove_flat_hex 39 0x4000000001 0x3ffffffffe (by decide) (by decide) (by decide) (by decide) (by decide) certBlks_39 noStub r4_all_38
  (fun _ _ hs => by simp only [noStub] at hs; exact False.elim (Bool.false_ne_true hs)) (by exact cert_ok_39)
private lemma r4_all_39 : ∀ k < 40, R4B k := extend_r4 39 r4_all_38 r4_39
private lemma r4_40 : R4B 40 := r4_step_up (by decide) (by decide) (r4_all_39 39 (by omega))
private lemma r4_all_40 : ∀ k < 41, R4B k := extend_r4 40 r4_all_39 r4_40
private lemma r4_41 : R4B 41 := prove_flat_hex 41 0x10000000001 0xfffffffffe (by decide) (by decide) (by decide) (by decide) (by decide) certBlks_41 noStub r4_all_40
  (fun _ _ hs => by simp only [noStub] at hs; exact False.elim (Bool.false_ne_true hs)) (by exact cert_ok_41)
private lemma r4_all_41 : ∀ k < 42, R4B k := extend_r4 41 r4_all_40 r4_41
private lemma Hstubs_42 : ∀ I U, stubs_42 I U = true → ∀ A, Compat 42 I U A → no_ap4 A →
    r4B 42 + 1 ≤ A.card → (if 42 % 2 = 0 then (r4B 42 + 1 + 1) / 2 else (r4B 42 + 1) / 2) ≤ (A.filter (fun x => x ≤ 42 / 2)).card → False := by
  intro I' U' hst A' hA' hA'f hA'c hA'L
  simp only [stubs_42, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at hst
  rcases hst with ((⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) | ⟨rfl, rfl⟩)
  · rcases Option.isSome_iff_exists.mp cert_ok_42_0 with ⟨_, hce⟩
    have hf := runCert_sound (n := 42) (maxK := 42) (by decide) (by decide) r4_all_41
      (fun _ _ hs => by simp only [noStub] at hs; exact False.elim (Bool.false_ne_true hs))
      200 _ _ _ _ hce A' hA' hA'f hA'c hA'L
    exact hf
  · rcases Option.isSome_iff_exists.mp cert_ok_42_1 with ⟨_, hce⟩
    have hf := runCert_sound (n := 42) (maxK := 42) (by decide) (by decide) r4_all_41
      (fun _ _ hs => by simp only [noStub] at hs; exact False.elim (Bool.false_ne_true hs))
      200 _ _ _ _ hce A' hA' hA'f hA'c hA'L
    exact hf
  · rcases Option.isSome_iff_exists.mp cert_ok_42_2 with ⟨_, hce⟩
    have hf := runCert_sound (n := 42) (maxK := 42) (by decide) (by decide) r4_all_41
      (fun _ _ hs => by simp only [noStub] at hs; exact False.elim (Bool.false_ne_true hs))
      200 _ _ _ _ hce A' hA' hA'f hA'c hA'L
    exact hf
private lemma r4_42 : R4B 42 := prove_flat_hex 42 0x20000000001 0x1fffffffffe (by decide) (by decide) (by decide) (by decide) (by decide) certBlks_42_top stubs_42 r4_all_41 Hstubs_42 (by exact cert_ok_42_top)
private lemma r4_all_42 : ∀ k < 43, R4B k := extend_r4 42 r4_all_41 r4_42
private lemma r4_43 : R4B 43 := r4_step_up (by decide) (by decide) (r4_all_42 42 (by omega))
private lemma r4_all_43 : ∀ k < 44, R4B k := extend_r4 43 r4_all_42 r4_43
private lemma Hstubs_44 : ∀ I U, stubs_44 I U = true → ∀ A, Compat 44 I U A → no_ap4 A →
    r4B 44 + 1 ≤ A.card → (if 44 % 2 = 0 then (r4B 44 + 1 + 1) / 2 else (r4B 44 + 1) / 2) ≤ (A.filter (fun x => x ≤ 44 / 2)).card → False := by
  intro I' U' hst A' hA' hA'f hA'c hA'L
  simp only [stubs_44, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at hst
  rcases hst with (((⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) | ⟨rfl, rfl⟩) | ⟨rfl, rfl⟩)
  · rcases Option.isSome_iff_exists.mp cert_ok_44_0 with ⟨_, hce⟩
    have hf := runCert_sound (n := 44) (maxK := 44) (by decide) (by decide) r4_all_43
      (fun _ _ hs => by simp only [noStub] at hs; exact False.elim (Bool.false_ne_true hs))
      200 _ _ _ _ hce A' hA' hA'f hA'c hA'L
    exact hf
  · rcases Option.isSome_iff_exists.mp cert_ok_44_1 with ⟨_, hce⟩
    have hf := runCert_sound (n := 44) (maxK := 44) (by decide) (by decide) r4_all_43
      (fun _ _ hs => by simp only [noStub] at hs; exact False.elim (Bool.false_ne_true hs))
      200 _ _ _ _ hce A' hA' hA'f hA'c hA'L
    exact hf
  · rcases Option.isSome_iff_exists.mp cert_ok_44_2 with ⟨_, hce⟩
    have hf := runCert_sound (n := 44) (maxK := 44) (by decide) (by decide) r4_all_43
      (fun _ _ hs => by simp only [noStub] at hs; exact False.elim (Bool.false_ne_true hs))
      200 _ _ _ _ hce A' hA' hA'f hA'c hA'L
    exact hf
  · rcases Option.isSome_iff_exists.mp cert_ok_44_3 with ⟨_, hce⟩
    have hf := runCert_sound (n := 44) (maxK := 44) (by decide) (by decide) r4_all_43
      (fun _ _ hs => by simp only [noStub] at hs; exact False.elim (Bool.false_ne_true hs))
      200 _ _ _ _ hce A' hA' hA'f hA'c hA'L
    exact hf
private lemma r4_44 : R4B 44 := prove_flat_hex 44 0x80000000001 0x7fffffffffe (by decide) (by decide) (by decide) (by decide) (by decide) certBlks_44_top stubs_44 r4_all_43 Hstubs_44 (by exact cert_ok_44_top)
private lemma r4_all_44 : ∀ k < 45, R4B k := extend_r4 44 r4_all_43 r4_44
private lemma r4_all : ∀ k ≤ 44, R4B k := fun k hk => r4_all_44 k (by omega)

private lemma Hstubs_45 : ∀ I U, stubs_45 I U = true → ∀ A, Compat 45 I U A → no_ap4 A →
    24 ≤ A.card → 12 ≤ (A.filter (fun x => x ≤ 22)).card → A = S1Finset := by
  intro I' U' hst A' hA' hA'f hA'c hA'L
  simp only [stubs_45, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at hst
  rcases hst with (((((((((⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) | ⟨rfl, rfl⟩) | ⟨rfl, rfl⟩) | ⟨rfl, rfl⟩) | ⟨rfl, rfl⟩) | ⟨rfl, rfl⟩) | ⟨rfl, rfl⟩) | ⟨rfl, rfl⟩) | ⟨rfl, rfl⟩)
  · rcases Option.isSome_iff_exists.mp cert_ok_45_0 with ⟨_, hce⟩
    have hf := runCert_sound (n := 45) (maxK := 45) (by decide) (by decide) r4_all_44
      (fun _ _ hs => by simp only [noStub] at hs; exact False.elim (Bool.false_ne_true hs))
      200 _ _ _ _ hce A' hA' hA'f hA'c hA'L
    simpa using hf
  · rcases Option.isSome_iff_exists.mp cert_ok_45_1 with ⟨_, hce⟩
    have hf := runCert_sound (n := 45) (maxK := 45) (by decide) (by decide) r4_all_44
      (fun _ _ hs => by simp only [noStub] at hs; exact False.elim (Bool.false_ne_true hs))
      200 _ _ _ _ hce A' hA' hA'f hA'c hA'L
    simpa using hf
  · rcases Option.isSome_iff_exists.mp cert_ok_45_2 with ⟨_, hce⟩
    have hf := runCert_sound (n := 45) (maxK := 45) (by decide) (by decide) r4_all_44
      (fun _ _ hs => by simp only [noStub] at hs; exact False.elim (Bool.false_ne_true hs))
      200 _ _ _ _ hce A' hA' hA'f hA'c hA'L
    simpa using hf
  · rcases Option.isSome_iff_exists.mp cert_ok_45_3 with ⟨_, hce⟩
    have hf := runCert_sound (n := 45) (maxK := 45) (by decide) (by decide) r4_all_44
      (fun _ _ hs => by simp only [noStub] at hs; exact False.elim (Bool.false_ne_true hs))
      200 _ _ _ _ hce A' hA' hA'f hA'c hA'L
    simpa using hf
  · rcases Option.isSome_iff_exists.mp cert_ok_45_4 with ⟨_, hce⟩
    have hf := runCert_sound (n := 45) (maxK := 45) (by decide) (by decide) r4_all_44
      (fun _ _ hs => by simp only [noStub] at hs; exact False.elim (Bool.false_ne_true hs))
      200 _ _ _ _ hce A' hA' hA'f hA'c hA'L
    simpa using hf
  · rcases Option.isSome_iff_exists.mp cert_ok_45_5 with ⟨_, hce⟩
    have hf := runCert_sound (n := 45) (maxK := 45) (by decide) (by decide) r4_all_44
      (fun _ _ hs => by simp only [noStub] at hs; exact False.elim (Bool.false_ne_true hs))
      200 _ _ _ _ hce A' hA' hA'f hA'c hA'L
    simpa using hf
  · rcases Option.isSome_iff_exists.mp cert_ok_45_6 with ⟨_, hce⟩
    have hf := runCert_sound (n := 45) (maxK := 45) (by decide) (by decide) r4_all_44
      (fun _ _ hs => by simp only [noStub] at hs; exact False.elim (Bool.false_ne_true hs))
      200 _ _ _ _ hce A' hA' hA'f hA'c hA'L
    simpa using hf
  · rcases Option.isSome_iff_exists.mp cert_ok_45_7 with ⟨_, hce⟩
    have hf := runCert_sound (n := 45) (maxK := 45) (by decide) (by decide) r4_all_44
      (fun _ _ hs => by simp only [noStub] at hs; exact False.elim (Bool.false_ne_true hs))
      200 _ _ _ _ hce A' hA' hA'f hA'c hA'L
    simpa using hf
  · rcases Option.isSome_iff_exists.mp cert_ok_45_8 with ⟨_, hce⟩
    have hf := runCert_sound (n := 45) (maxK := 45) (by decide) (by decide) r4_all_44
      (fun _ _ hs => by simp only [noStub] at hs; exact False.elim (Bool.false_ne_true hs))
      200 _ _ _ _ hce A' hA' hA'f hA'c hA'L
    simpa using hf
  · rcases Option.isSome_iff_exists.mp cert_ok_45_9 with ⟨_, hce⟩
    have hf := runCert_sound (n := 45) (maxK := 45) (by decide) (by decide) r4_all_44
      (fun _ _ hs => by simp only [noStub] at hs; exact False.elim (Bool.false_ne_true hs))
      200 _ _ _ _ hce A' hA' hA'f hA'c hA'L
    simpa using hf

private lemma cert45_main : ∀ A : Finset ℕ, A ⊆ Icc 1 45 → no_ap4 A → 24 ≤ A.card →
    12 ≤ (A.filter (fun x => x ≤ 22)).card → A = S1Finset := by
  intro A hsub hfree hcard hleft
  have h44 : ∀ S : Finset ℕ, S ⊆ Icc 1 44 → no_ap4 S → S.card ≤ 23 := by
    intro S hS hSf
    have := r4_44 S hS hSf
    have hr44 : r4B 44 = 23 := by decide
    omega
  have h1 : 1 ∈ A := by
    by_contra hnot
    let A' := (A.filter (fun x => 1 < x)).image (fun x => x - 1)
    have hA'sub : A' ⊆ Icc 1 44 := by
      intro y hy; rw [mem_image] at hy; rcases hy with ⟨x, hx, rfl⟩
      have hxf := mem_filter.mp hx; have hxb := mem_Icc.mp (hsub hxf.1); exact mem_Icc.mpr ⟨by omega, by omega⟩
    have hA'card : A'.card = A.card := by
      rw [Finset.card_image_of_injOn]
      · congr 1; ext x; simp only [mem_filter, and_iff_left_iff_imp]
        intro hx; have hxb := mem_Icc.mp (hsub hx); by_contra hle; exact hnot (by rwa [show x = 1 by omega] at hx)
      · intro x hx y hy hxy; have := (mem_filter.mp hx).2; have := (mem_filter.mp hy).2; dsimp only at hxy; omega
    have := h44 A' hA'sub (no_ap4_shift_down hfree 1)
    omega
  have h45 : 45 ∈ A := by
    by_contra hnot
    have hsub44 : A ⊆ Icc 1 44 := by
      intro x hx; have hxb := mem_Icc.mp (hsub hx); refine mem_Icc.mpr ⟨hxb.1, ?_⟩
      by_contra hgt; exact hnot (by rwa [show x = 45 by omega] at hx)
    have := h44 A hsub44 hfree
    omega
  have hc0 : Compat 45 0x100000000001 0xffffffffffe A := by
    have hI : (0x100000000001 : ℕ) = (1 <<< 0) ||| (1 <<< 44) := by decide
    have hU : (0xffffffffffe : ℕ) = fullMask 45 ^^^ ((1 <<< 0) ||| (1 <<< 44)) := by decide
    rw [hI, hU]
    exact compat_root_ends (by decide) (by decide) hsub h1 h45
  rcases Option.isSome_iff_exists.mp cert_ok_45_top with ⟨_, hce⟩
  have hf := runCert_sound (n := 45) (maxK := 45) (by decide) (by decide) r4_all_44 Hstubs_45
    200 ⟨0, 0, certBlks_45_top⟩ 0x100000000001 0xffffffffffe _ hce A hc0 hfree hcard hleft
  simpa using hf

end Erdos142R2H4Proof

theorem OMA.solution : OMA.R_Erdos142_erdos_142_variants_lower_R1_H2_R3_H1_R4_H1_R1_H1_R3_H2_R1_H1_R2.H4 :=
  Erdos142R2H4Proof.solve_H4_from_parts Erdos142R2H4Proof.r4_all Erdos142R2H4Proof.cert45_main
