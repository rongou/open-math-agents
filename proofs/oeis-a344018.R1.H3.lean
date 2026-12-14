import OMAReductions.R_oeis_a344018_R1
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.Group.Unbundled.Int
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Interval
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Int.ModEq
import Mathlib.Data.List.Count
import Mathlib.Data.Nat.Bitwise
import Mathlib.Data.Nat.GCD.Basic
import Mathlib.Data.Nat.ModEq
import Mathlib.Data.Set.Finite.Basic
import Mathlib.Data.Set.SymmDiff
import Mathlib.Data.ZMod.Basic
import Mathlib.Dynamics.PeriodicPts.Defs
import Mathlib.NumberTheory.ArithmeticFunction.Moebius
import Mathlib.SetTheory.Cardinal.Finite
import Mathlib.Tactic.Abel
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Push
import Mathlib.Tactic.Tauto

/-!
# Equal windows in cyclic binary words

A collision is recorded by a compact disagreement set for a positive shift.
We count such shifts by orbit parity, then retain only the least one.
Commutation of the two difference operations bounds the duplicate shifts.
For each such shift, a periodic tail reduces the overlap correction to a finite
table verified by bit-mask evaluation in the kernel.
-/

namespace A344018

open scoped symmDiff

variable {n : ℕ}

/-- Translation around the finite circle. -/
def shift (t : ZMod n) (S : Set (ZMod n)) : Set (ZMod n) :=
  {x | x - t ∈ S}

/-- The anchor belongs to the set, and all other elements lie at most b steps after it. -/
def Anchored (b : ℕ) (S : Set (ZMod n)) (a : ZMod n) : Prop :=
  a ∈ S ∧ ∀ x ∈ S, ∃ i : ℕ, i ≤ b ∧ x = a + (i : ZMod n)

def Compact (b : ℕ) (S : Set (ZMod n)) : Prop := ∃ a, Anchored b S a

/-- A point of circular distance at most b from zero. -/
def Nearby (b : ℕ) (x : ZMod n) : Prop :=
  ∃ z : ℤ, -(b : ℤ) ≤ z ∧ z ≤ b ∧ (z : ZMod n) = x

theorem nearby_zero (b : ℕ) : Nearby b (0 : ZMod n) :=
  ⟨0, by omega, by omega, Int.cast_zero⟩

theorem nearby_neg {b : ℕ} {x : ZMod n} (h : Nearby b x) : Nearby b (-x) := by
  obtain ⟨z, hlo, hhi, hz⟩ := h
  exact ⟨-z, by omega, by omega, by simp [hz]⟩

theorem nearby_add {a b : ℕ} {x y : ZMod n} (hx : Nearby a x) (hy : Nearby b y) :
    Nearby (a + b) (x + y) := by
  obtain ⟨z, hzl, hzh, hz⟩ := hx
  obtain ⟨w, hwl, hwh, hw⟩ := hy
  exact ⟨z + w, by omega, by omega, by simp [hz, hw]⟩

theorem nearby_sub {a b : ℕ} {x y : ZMod n} (hx : Nearby a x) (hy : Nearby b y) :
    Nearby (a + b) (x - y) := by
  simpa only [sub_eq_add_neg] using nearby_add hx (nearby_neg hy)

theorem anchored_shift {b : ℕ} {S : Set (ZMod n)} {a : ZMod n}
    (h : Anchored b S a) (t : ZMod n) : Anchored b (shift t S) (a + t) := by
  refine ⟨by simpa [shift] using h.1, ?_⟩
  intro x hx
  obtain ⟨i, hib, hi⟩ := h.2 (x - t) hx
  refine ⟨i, hib, ?_⟩
  calc
    x = (x - t) + t := by abel
    _ = a + t + (i : ZMod n) := by rw [hi]; abel

theorem compact_shift {b : ℕ} {S : Set (ZMod n)} (h : Compact b S) (t : ZMod n) :
    Compact b (shift t S) := by
  obtain ⟨a, ha⟩ := h
  exact ⟨a + t, anchored_shift ha t⟩

theorem compact_nonempty {b : ℕ} {S : Set (ZMod n)} (h : Compact b S) : S.Nonempty := by
  obtain ⟨a, ha⟩ := h
  exact ⟨a, ha.1⟩

theorem compact_near {b : ℕ} {S : Set (ZMod n)} (h : Compact b S)
    {x y : ZMod n} (hx : x ∈ S) (hy : y ∈ S) : Nearby b (y - x) := by
  obtain ⟨a, ha⟩ := h
  obtain ⟨i, hi, rfl⟩ := ha.2 x hx
  obtain ⟨j, hj, rfl⟩ := ha.2 y hy
  refine ⟨(j : ℤ) - i, by omega, by omega, ?_⟩
  push_cast
  abel

theorem anchored_unique {b : ℕ} (hn : 2 * b < n) {S : Set (ZMod n)} {a a' : ZMod n}
    (ha : Anchored b S a) (ha' : Anchored b S a') : a = a' := by
  obtain ⟨i, hib, hi⟩ := ha.2 a' ha'.1
  obtain ⟨j, hjb, hj⟩ := ha'.2 a ha.1
  have hzero : ((i + j : ℕ) : ZMod n) = 0 := by
    rw [Nat.cast_add]
    have ht : a = a + ((i : ZMod n) + (j : ZMod n)) := by
      calc
        a = a' + (j : ZMod n) := hj
        _ = a + ((i : ZMod n) + (j : ZMod n)) := by rw [hi, add_assoc]
    exact add_left_cancel (ht.symm.trans (add_zero a).symm)
  have hsmall : i + j < n := by omega
  have hij : i + j = 0 := by
    simpa only [ZMod.val_natCast_of_lt hsmall, ZMod.val_zero] using congrArg ZMod.val hzero
  have hiz : i = 0 := by omega
  simpa [hiz] using hi.symm

theorem compact_disjoint_shift {b : ℕ} {S : Set (ZMod n)} (hS : Compact b S)
    {t : ZMod n} (ht : ¬ Nearby b t) : Disjoint S (shift t S) := by
  refine Set.disjoint_left.mpr fun x hx hxt => ht ?_
  have hxt' : x - t ∈ S := hxt
  have h := compact_near hS hxt' hx
  simpa using h

private theorem symmDiff_eq_union_of_disjoint {S T : Set (ZMod n)} (h : Disjoint S T) :
    S ∆ T = S ∪ T := by
  ext x
  simp only [Set.mem_symmDiff, Set.mem_union]
  have hh : ¬ (x ∈ S ∧ x ∈ T) := fun q => Set.disjoint_left.mp h q.1 q.2
  tauto

/-- A short interval meets at most one translate when the offset exceeds twice its diameter. -/
private theorem separated_shifts {b : ℕ} {S : Set (ZMod n)} (hS : Compact b S)
    {e x y : ZMod n} (he : ¬ Nearby (b + b) e) (hx : x ∈ S) (hy : y ∈ shift e S) :
    ¬ Nearby b (y - x) := by
  intro hxy
  have hy' : y - e ∈ S := hy
  have h := nearby_sub hxy (compact_near hS hx hy')
  apply he
  convert h using 1
  abel

private theorem near_union_of_shift {b : ℕ} {T : Set (ZMod n)} (hT : Compact b T)
    {d x y : ZMod n} (hd : Nearby b d) (hx : x ∈ T ∪ shift d T) (hy : y ∈ T ∪ shift d T) :
    Nearby (b + b) (y - x) := by
  have hsame {z : ZMod n} (hz : Nearby b z) : Nearby (b + b) z := by
    simpa using nearby_add hz ((nearby_zero b) : Nearby b (0 : ZMod n))
  rcases hx with hx | hx <;> rcases hy with hy | hy
  · exact hsame (compact_near hT hx hy)
  · have hy' : y - d ∈ T := hy
    convert nearby_add (compact_near hT hx hy') hd using 1
    abel
  · have hx' : x - d ∈ T := hx
    convert nearby_sub (compact_near hT hx' hy) hd using 1
    abel
  · have hx' : x - d ∈ T := hx
    have hy' : y - d ∈ T := hy
    convert hsame (compact_near hT hx' hy') using 1
    abel

private theorem one_side {b : ℕ} {S S' U : Set (ZMod n)}
    (hU : Compact b U) (hle : U ⊆ S ∪ S')
    (hsep : ∀ x ∈ S, ∀ y ∈ S', ¬ Nearby b (y - x)) : U ⊆ S ∨ U ⊆ S' := by
  classical
  by_cases h : U ⊆ S
  · exact Or.inl h
  · right
    obtain ⟨y, hy, hys⟩ : ∃ y ∈ U, y ∉ S := by
      by_contra hy
      apply h
      intro x hx
      by_contra hxs
      exact hy ⟨x, hx, hxs⟩
    have hy' := (hle hy).resolve_left hys
    intro x hx
    exact (hle hx).resolve_left fun hs => hsep x hs y hy' (compact_near hU hx hy)

private theorem align_partition {S S' T T' : Set (ZMod n)}
    (hS : S.Nonempty) (hS' : S'.Nonempty) (hd : Disjoint S S')
    (hUnion : S ∪ S' = T ∪ T') (hT : T ⊆ S ∨ T ⊆ S')
    (hT' : T' ⊆ S ∨ T' ⊆ S') :
    (T = S ∧ T' = S') ∨ (T = S' ∧ T' = S) := by
  rcases hT with hT | hT <;> rcases hT' with hT' | hT'
  · obtain ⟨x, hx⟩ := hS'
    have hm : x ∈ T ∪ T' := hUnion ▸ Or.inr hx
    exact (Set.disjoint_left.mp hd (hm.elim (@hT x) (@hT' x)) hx).elim
  · left
    exact ⟨hT.antisymm (fun x hx =>
      ((hUnion ▸ Or.inl hx) : x ∈ T ∪ T').resolve_right
        (fun hx' => Set.disjoint_left.mp hd hx (hT' hx'))),
      hT'.antisymm (fun x hx =>
        ((hUnion ▸ Or.inr hx) : x ∈ T ∪ T').resolve_left
          (fun hx' => Set.disjoint_left.mp hd (hT hx') hx))⟩
  · right
    exact ⟨hT.antisymm (fun x hx =>
      ((hUnion ▸ Or.inr hx) : x ∈ T ∪ T').resolve_right
        (fun hx' => Set.disjoint_left.mp hd (hT' hx') hx)),
      hT'.antisymm (fun x hx =>
        ((hUnion ▸ Or.inl hx) : x ∈ T ∪ T').resolve_left
          (fun hx' => Set.disjoint_left.mp hd hx (hT hx')))⟩
  · obtain ⟨x, hx⟩ := hS
    have hm : x ∈ T ∪ T' := hUnion ▸ Or.inl hx
    exact (Set.disjoint_left.mp hd hx (hm.elim (@hT x) (@hT' x))).elim

theorem compact_overlap {b : ℕ} (hn : 2 * b < n) {S T : Set (ZMod n)}
    (hS : Compact b S) (hT : Compact b T) {d e : ZMod n} (he : ¬ Nearby (b + b) e)
    (hcomm : S ∆ shift e S = T ∆ shift d T) : d = e ∨ d = -e := by
  have hsep {x y : ZMod n} (hx : x ∈ S) (hy : y ∈ shift e S) :
      ¬ Nearby b (y - x) := separated_shifts hS he hx hy
  have hSe : Disjoint S (shift e S) := by
    refine Set.disjoint_left.mpr fun x hx hx' => hsep hx hx' ?_
    simpa using (nearby_zero b : Nearby b (0 : ZMod n))
  rw [symmDiff_eq_union_of_disjoint hSe] at hcomm
  have hd : ¬ Nearby b d := by
    intro hd
    obtain ⟨x, hx⟩ := compact_nonempty hS
    have hx' : x + e ∈ shift e S := by simpa [shift] using hx
    have hsub : S ∪ shift e S ⊆ T ∪ shift d T := by
      rw [hcomm]
      exact Set.symmDiff_subset_union
    have h := near_union_of_shift hT hd (hsub (Or.inl hx)) (hsub (Or.inr hx'))
    apply he
    convert h using 1
    abel
  rw [symmDiff_eq_union_of_disjoint (compact_disjoint_shift hT hd)] at hcomm
  have hsep' : ∀ x ∈ S, ∀ y ∈ shift e S, ¬ Nearby b (y - x) :=
    fun _ hx _ hy => hsep hx hy
  have hTside := one_side hT (fun x hx => hcomm.symm ▸ Or.inl hx) hsep'
  have hTdside := one_side (compact_shift hT d)
    (fun x hx => hcomm.symm ▸ Or.inr hx) hsep'
  obtain ⟨a, ha⟩ := hS
  rcases align_partition ⟨a, ha.1⟩
      ⟨a + e, (anchored_shift ha e).1⟩ hSe hcomm hTside hTdside with h | h
  · left
    have eqShift : shift d S = shift e S := h.1 ▸ h.2
    exact add_left_cancel (anchored_unique hn (eqShift ▸ anchored_shift ha d) (anchored_shift ha e))
  · right
    have eqShift : shift d (shift e S) = S := h.1 ▸ h.2
    have hEq : a + e + d = a := anchored_unique hn
      (eqShift ▸ anchored_shift (anchored_shift ha e) d) ha
    apply eq_neg_of_add_eq_zero_left
    rw [add_comm d e]
    exact add_left_cancel (by simpa [add_assoc] using hEq : a + (e + d) = a + 0)

def defects (w : ZMod n → Bool) (d : ZMod n) : Set (ZMod n) :=
  {x | w x ≠ w (x - d)}

theorem defects_commute (w : ZMod n → Bool) (d e : ZMod n) :
    defects w d ∆ shift e (defects w d) = defects w e ∆ shift d (defects w e) := by
  ext x
  simp only [Set.mem_symmDiff, shift, defects, Set.mem_ofPred_eq]
  rw [show x - d - e = x - e - d by abel]
  cases w x <;> cases w (x - d) <;> cases w (x - e) <;> cases w (x - e - d) <;> decide

theorem collision_shifts_near {b : ℕ} (hn : 2 * b < n) (w : ZMod n → Bool)
    {d e : ZMod n} (hd : Compact b (defects w d)) (he : Compact b (defects w e))
    (hne : d ≠ e) (hnem : d ≠ -e) : Nearby (2 * b) e := by
  by_contra h
  have hn' : ¬ Nearby (b + b) e := by simpa only [two_mul] using h
  exact (compact_overlap hn hd he hn' (defects_commute w d e)).elim hne hnem

end A344018

namespace A344018

/-- Read a word on the nonnegative integers from its initial bits and its prescribed differences. -/
def walk (a : ℕ) (seed pulse : ℕ → Bool) (i : ℕ) : Bool :=
  if _h : 0 < a ∧ a ≤ i then walk a seed pulse (i - a) ^^ pulse (i - a) else seed i
termination_by i

theorem walk_seed {a i : ℕ} (h : i < a) (seed pulse : ℕ → Bool) :
    walk a seed pulse i = seed i := by
  rw [walk]
  simp [Nat.not_le_of_lt h]

theorem walk_step {a : ℕ} (ha : 0 < a) (seed pulse : ℕ → Bool) (i : ℕ) :
    walk a seed pulse (i + a) = (walk a seed pulse i ^^ pulse i) := by
  rw [walk]
  simp [ha]

section Tail

variable {a c : ℕ} {W : ℕ → Bool}

private theorem periodic_add (hper : ∀ i, c ≤ i → W (i + a) = W i)
    {i : ℕ} (hi : c ≤ i) (m : ℕ) : W (i + a * m) = W i := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Nat.mul_succ, ← Nat.add_assoc, hper _ (by omega), ih]

theorem periodic_eval_mod (hper : ∀ i, c ≤ i → W (i + a) = W i)
    {i j : ℕ} (hi : c ≤ i) (hj : c ≤ j) (hij : i % a = j % a) :
    W i = W j := by
  have h : (i - c) % a = (j - c) % a := Nat.ModEq.sub hi hj hij Nat.ModEq.rfl
  have hi' : c + (i - c) % a + a * ((i - c) / a) = i := by
    have := Nat.mod_add_div (i - c) a
    omega
  have hj' : c + (j - c) % a + a * ((j - c) / a) = j := by
    have := Nat.mod_add_div (j - c) a
    omega
  rw [← hi', ← hj', periodic_add hper (by omega), periodic_add hper (by omega), h]

theorem walk_periodic {a c : ℕ} (ha : 0 < a) (seed pulse : ℕ → Bool)
    (hzero : ∀ i, c ≤ i → pulse i = false) :
    ∀ i, c ≤ i → walk a seed pulse (i + a) = walk a seed pulse i := by
  intro i hi
  rw [walk_step ha, hzero i hi, Bool.xor_false]

end Tail

def cyclicWord (W : ℕ → Bool) (k : ℕ) (i : ZMod k) : Bool := W i.val

def forwardDefects {k : ℕ} (W : ℕ → Bool) (d : ℕ) : Set (ZMod k) :=
  defects (cyclicWord W k) (-(d : ZMod k))

theorem forwardDefects_mem {k d : ℕ} {W : ℕ → Bool} {x : ZMod k} :
    x ∈ forwardDefects W d ↔ W x.val ≠ W (x + (d : ZMod k)).val := by
  simp [forwardDefects, defects, cyclicWord]

theorem forwardDefects_nat {k d i : ℕ} (W : ℕ → Bool) (hi : i < k) :
    (i : ZMod k) ∈ forwardDefects W d ↔ W i ≠ W ((i + d) % k) := by
  rw [forwardDefects_mem, ← Nat.cast_add, ZMod.val_natCast, ZMod.val_natCast,
    Nat.mod_eq_of_lt hi]

theorem anchor_walk_iff {a c k : ℕ} (ha : 0 < a) (hc : 0 < c) (hk : a + c ≤ k)
    (seed pulse : ℕ → Bool) (hzero : ∀ i, c ≤ i → pulse i = false)
    (hfirst : pulse 0 = true) :
    Anchored (c - 1) (forwardDefects (k := k) (walk a seed pulse) a) 0 ↔
      ∀ i < a, walk a seed pulse (k - a + i) = walk a seed pulse i := by
  let W := walk a seed pulse
  have hdiff (i : ℕ) (hi : i + a < k) :
      (i : ZMod k) ∈ forwardDefects W a ↔ pulse i = true := by
    rw [forwardDefects_nat _ (by omega), Nat.mod_eq_of_lt hi]
    rw [show W (i + a) = (W i ^^ pulse i) from walk_step ha seed pulse i]
    cases W i <;> cases pulse i <;> decide
  have hconst (i : ℕ) (hi : i < a) :
      ((k - a + i : ℕ) : ZMod k) ∈ forwardDefects W a ↔
        W (k - a + i) ≠ W i := by
    rw [forwardDefects_nat _ (by omega)]
    rw [show k - a + i + a = i + k by omega, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
  constructor
  · intro h i hi
    by_contra hn
    obtain ⟨j, hj, heq⟩ := h.2 _ ((hconst i hi).2 hn)
    have hjk : j < k := by omega
    have hwk : k - a + i < k := by omega
    rw [zero_add] at heq
    have := congrArg ZMod.val heq
    rw [ZMod.val_natCast_of_lt hwk, ZMod.val_natCast_of_lt hjk] at this
    omega
  · intro h
    refine ⟨?_, ?_⟩
    · simpa using (hdiff 0 (by omega)).2 hfirst
    · let _ : NeZero k := ⟨by omega⟩
      intro x hx
      let i := x.val
      have hi : i < k := ZMod.val_lt x
      have hx' : (i : ZMod k) ∈ forwardDefects W a := by
        simpa only [i, ZMod.natCast_zmod_val] using hx
      have hlt : i + a < k := by
        by_contra hn
        let j := i - (k - a)
        have hj : j < a := by omega
        have hij : k - a + j = i := by omega
        have hcon := (hconst j hj).1 (by simpa only [hij] using hx')
        exact hcon (h j hj)
      have hp := (hdiff i hlt).1 hx'
      have hic : i < c := by
        by_contra hn
        rw [hzero i (by omega)] at hp
        contradiction
      exact ⟨i, by omega, by simp [i]⟩

theorem wrap_periodicity {a c k k' : ℕ} (ha : 0 < a) (hk : a + c ≤ k)
    (hk' : a + c ≤ k') (hkmod : k % a = k' % a)
    (seed pulse : ℕ → Bool) (hzero : ∀ i, c ≤ i → pulse i = false) :
    (∀ i < a, walk a seed pulse (k - a + i) = walk a seed pulse i) ↔
      ∀ i < a, walk a seed pulse (k' - a + i) = walk a seed pulse i := by
  let W := walk a seed pulse
  have hper := walk_periodic ha seed pulse hzero
  have heq (i : ℕ) : W (k - a + i) = W (k' - a + i) := by
    apply periodic_eval_mod hper (by omega) (by omega)
    have hm : k ≡ k' [MOD a] := hkmod
    exact Nat.ModEq.add_right i (Nat.ModEq.sub (by omega) (by omega) hm Nat.ModEq.rfl)
  exact ⟨fun h i hi => (heq i).symm.trans (h i hi),
    fun h i hi => (heq i).trans (h i hi)⟩

end A344018

namespace A344018

def circularIndex (k : ℕ) (z : ℤ) : ℕ :=
  if z < 0 then ((k : ℤ) + z).toNat else z.toNat

theorem val_intCast_boundary {k : ℕ} {z : ℤ} (hlo : -(k : ℤ) ≤ z) (hhi : z < k) :
    (z : ZMod k).val = circularIndex k z := by
  by_cases hz : z < 0
  · rw [circularIndex, if_pos hz]
    have hnonneg : 0 ≤ (k : ℤ) + z := by omega
    have hcast : ((((k : ℤ) + z).toNat : ℕ) : ZMod k) = (z : ZMod k) := by
      rw [← Int.cast_natCast, Int.toNat_of_nonneg hnonneg, Int.cast_add, Int.cast_natCast,
        ZMod.natCast_self, zero_add]
    rw [← hcast, ZMod.val_natCast_of_lt (by omega)]
  · rw [circularIndex, if_neg hz]
    have hnonneg : 0 ≤ z := by omega
    have hcast : (z.toNat : ZMod k) = (z : ZMod k) := by
      rw [← Int.cast_natCast, Int.toNat_of_nonneg hnonneg]
    rw [← hcast, ZMod.val_natCast_of_lt (by omega)]

theorem forwardDefects_int {k d : ℕ} {z : ℤ} (W : ℕ → Bool)
    (hlo : -(k : ℤ) ≤ z) (hhi : z < k) (haddlo : 0 ≤ z + d) (haddhi : z + d < k) :
    (z : ZMod k) ∈ forwardDefects W d ↔
      W (circularIndex k z) ≠ W (z + (d : ℤ)).toNat := by
  rw [forwardDefects_mem, val_intCast_boundary hlo hhi, ← Int.cast_natCast, ← Int.cast_add,
    val_intCast_boundary (by omega) haddhi]
  simp only [circularIndex, if_neg (by omega : ¬ z + d < 0)]

/-- The residues on which a short shift agrees with the periodic tail. -/
def bulkMatches (a c d : ℕ) (W : ℕ → Bool) : Prop :=
  ∀ r < a, W (c + r) = W (c + r + d)

private theorem bulk_agrees {a c d : ℕ} {W : ℕ → Bool}
    (ha : 0 < a) (hper : ∀ i, c ≤ i → W (i + a) = W i)
    (hbulk : bulkMatches a c d W) {i : ℕ} (hi : c ≤ i) :
    W i = W (i + d) := by
  let r := (i - c) % a
  have hr : r < a := Nat.mod_lt _ ha
  have him : i ≡ c + r [MOD a] := by
    unfold Nat.ModEq
    rw [Nat.add_mod, show r % a = (i - c) % a from Nat.mod_eq_of_lt hr,
      ← Nat.add_mod, Nat.add_sub_of_le hi]
  have h1 := periodic_eval_mod hper hi (by omega : c ≤ c + r) him
  have h2 := periodic_eval_mod hper (by omega : c ≤ i + d) (by omega : c ≤ c + r + d)
    (Nat.ModEq.add_right d him)
  exact h1.trans ((hbulk r hr).trans h2.symm)

def boundaryDefect (k c d : ℕ) (W : ℕ → Bool) : Set ℤ :=
  {z | -(d : ℤ) ≤ z ∧ z < c ∧ W (circularIndex k z) ≠ W (z + (d : ℤ)).toNat}

private theorem boundary_int_range {k c d : ℕ} {W : ℕ → Bool} {z : ℤ}
    (hz : z ∈ boundaryDefect k c d W) : -(d : ℤ) ≤ z ∧ z < c :=
  ⟨hz.1, hz.2.1⟩

theorem boundary_image {a c d k : ℕ} {W : ℕ → Bool}
    (ha : 0 < a) (hk : c + d < k) (hper : ∀ i, c ≤ i → W (i + a) = W i)
    (hbulk : bulkMatches a c d W) :
    forwardDefects (k := k) W d =
      (fun z : ℤ => (z : ZMod k)) '' (boundaryDefect k c d W) := by
  let _ : NeZero k := ⟨by omega⟩
  ext x
  constructor
  · intro hx
    let i := x.val
    have hi : i < k := ZMod.val_lt x
    have hcast : (i : ZMod k) = x := ZMod.natCast_zmod_val x
    by_cases hlow : i < c
    · refine ⟨(i : ℤ), ⟨by omega, by omega, ?_⟩, by simpa using hcast⟩
      apply (forwardDefects_int W (z := (i : ℤ)) (by omega) (by omega)
        (by omega) (by omega)).1
      simpa [hcast] using hx
    · by_cases hhigh : k ≤ i + d
      · let z : ℤ := (i : ℤ) - k
        have hz : (z : ZMod k) = x := by simp [z, hcast]
        refine ⟨z, ⟨by dsimp [z]; omega, by dsimp [z]; omega, ?_⟩, hz⟩
        apply (forwardDefects_int W (z := z) (by dsimp [z]; omega) (by dsimp [z]; omega)
          (by dsimp [z]; omega) (by dsimp [z]; omega)).1
        simpa only [hz] using hx
      · have hx' : (i : ZMod k) ∈ forwardDefects W d := hcast ▸ hx
        have hn := (forwardDefects_nat W hi).1 hx'
        rw [Nat.mod_eq_of_lt (by omega : i + d < k)] at hn
        exact (hn (bulk_agrees ha hper hbulk (by omega))).elim
  · rintro ⟨z, hz, rfl⟩
    have hr := boundary_int_range hz
    exact (forwardDefects_int W (by omega) (by omega) (by omega) (by omega)).2 hz.2.2

theorem boundary_eq_of_mod {a c d k k' : ℕ} {W : ℕ → Bool}
    (hk : c + d ≤ k) (hk' : c + d ≤ k') (hr : k % a = k' % a)
    (hper : ∀ i, c ≤ i → W (i + a) = W i) :
    boundaryDefect k c d W = boundaryDefect k' c d W := by
  have h (z : ℤ) (hz : -(d : ℤ) ≤ z) : W (circularIndex k z) = W (circularIndex k' z) := by
    by_cases hneg : z < 0
    · have hz' : ((-z).toNat : ℤ) = -z := Int.toNat_of_nonneg (by omega)
      have h1 : circularIndex k z = k - (-z).toNat := by
        rw [circularIndex, if_pos hneg]
        omega
      have h2 : circularIndex k' z = k' - (-z).toNat := by
        rw [circularIndex, if_pos hneg]
        omega
      rw [h1, h2]
      exact periodic_eval_mod hper (by omega) (by omega)
        (Nat.ModEq.sub (by omega) (by omega) hr Nat.ModEq.rfl)
    · simp [circularIndex, hneg]
  ext z
  change (_ ∧ _ ∧ W (circularIndex k z) ≠ _) ↔
    (_ ∧ _ ∧ W (circularIndex k' z) ≠ _)
  by_cases hz : -(d : ℤ) ≤ z
  · rw [h z hz]
  · simp [hz]

private theorem intCast_eq_of_small_diff {k : ℕ} {z y : ℤ}
    (hl : -(k : ℤ) < y - z) (hh : y - z < k)
    (he : (z : ZMod k) = (y : ZMod k)) : z = y := by
  have hd := (ZMod.intCast_eq_intCast_iff_dvd_sub z y k).1 he
  have habs : |y - z| < (k : ℤ) := abs_lt.mpr ⟨hl, hh⟩
  have hzero := Int.eq_zero_of_abs_lt_dvd hd habs
  omega

theorem compact_integer_image_iff {k c d : ℕ} {S : Set ℤ}
    (hk : d + 2 * c < k) (hS : ∀ z ∈ S, -(d : ℤ) ≤ z ∧ z < c) :
    Compact (c - 1) ((fun z : ℤ => (z : ZMod k)) '' S) ↔
      ∃ a ∈ S, ∀ z ∈ S, a ≤ z ∧ z ≤ a + ((c - 1 : ℕ) : ℤ) := by
  constructor
  · rintro ⟨x, ⟨a, ha, rfl⟩, hx⟩
    refine ⟨a, ha, fun z hz => ?_⟩
    obtain ⟨i, hi, he⟩ := hx (z : ZMod k) ⟨z, hz, rfl⟩
    have ha' := hS a ha
    have hz' := hS z hz
    have hzEq : z = a + (i : ℤ) := by
      apply intCast_eq_of_small_diff (k := k) (by omega) (by omega)
      simpa using he
    omega
  · rintro ⟨a, ha, h⟩
    refine ⟨(a : ZMod k), ⟨a, ha, rfl⟩, ?_⟩
    rintro x ⟨z, hz, rfl⟩
    obtain ⟨hlo, hhi⟩ := h z hz
    let i := (z - a).toNat
    have hi : (i : ℤ) = z - a := Int.toNat_of_nonneg (by omega)
    refine ⟨i, by omega, ?_⟩
    rw [← Int.cast_natCast, hi, ← Int.cast_add, show a + (z - a) = z by omega]

private theorem compact_implies_bulk {a c d k : ℕ} {W : ℕ → Bool}
    (ha : 0 < a) (hc : 0 < c) (hd : d < a) (hk : 3 * a + 2 * c ≤ k)
    (hper : ∀ i, c ≤ i → W (i + a) = W i)
    (hcomp : Compact (c - 1) (forwardDefects (k := k) W d)) :
    bulkMatches a c d W := by
  intro r hr
  by_contra hne
  let i := c + r
  let m := c / a + 1
  let dist := a * m
  have hdist : c ≤ dist ∧ dist ≤ c + a := by
    have hm := Nat.mod_add_div c a
    have hr := Nat.mod_lt c ha
    dsimp [dist, m]
    rw [Nat.mul_add, Nat.mul_one]
    omega
  have hsmall : i + dist + d < k := by dsimp [i]; omega
  have hfirst : (i : ZMod k) ∈ forwardDefects W d :=
    (forwardDefects_nat W (by omega)).2 (by
      rw [Nat.mod_eq_of_lt (by omega : i + d < k)]
      exact hne)
  have hstep (t : ℕ) (ht : c ≤ t) : W (t + dist) = W t := by
    apply periodic_eval_mod hper (by omega) ht
    simp [dist, Nat.add_mod]
  have hsecond : ((i + dist : ℕ) : ZMod k) ∈ forwardDefects W d :=
    (forwardDefects_nat W (by omega)).2 (by
      rw [Nat.mod_eq_of_lt hsmall, hstep i (by dsimp [i]; omega),
        show i + dist + d = i + d + dist by omega, hstep (i + d) (by dsimp [i]; omega)]
      exact hne)
  have hnear : Nearby (c - 1) (dist : ZMod k) := by
    simpa only [Nat.cast_add, add_sub_cancel_left] using compact_near hcomp hfirst hsecond
  obtain ⟨z, hlo, hhi, hz⟩ := hnear
  have hzero : z = (dist : ℤ) :=
    intCast_eq_of_small_diff (k := k) (by omega) (by omega) (by exact_mod_cast hz)
  omega

theorem compact_defect_periodic {a c d k k' : ℕ} {W : ℕ → Bool}
    (ha : 0 < a) (hc : 0 < c) (hd : d < a) (hk : 3 * a + 2 * c ≤ k)
    (hk' : 3 * a + 2 * c ≤ k') (hr : k % a = k' % a)
    (hper : ∀ i, c ≤ i → W (i + a) = W i) :
    Compact (c - 1) (forwardDefects (k := k) W d) ↔
      Compact (c - 1) (forwardDefects (k := k') W d) := by
  by_cases hbulk : bulkMatches a c d W
  · rw [boundary_image ha (by omega : c + d < k) hper hbulk,
      boundary_image ha (by omega : c + d < k') hper hbulk,
      compact_integer_image_iff (by omega : d + 2 * c < k) (fun _ => boundary_int_range),
      compact_integer_image_iff (by omega : d + 2 * c < k') (fun _ => boundary_int_range),
      boundary_eq_of_mod (by omega) (by omega) hr hper]
  · exact ⟨fun h => (hbulk (compact_implies_bulk ha hc hd hk hper h)).elim,
      fun h => (hbulk (compact_implies_bulk ha hc hd hk' hper h)).elim⟩

end A344018

namespace A344018

def maskBits : ℕ → (ℕ → Bool) → ℕ
  | 0, _ => 0
  | n + 1, f => Nat.bit (f 0) (maskBits n (fun i => f (i + 1)))

theorem maskBits_lt (n : ℕ) (f : ℕ → Bool) : maskBits n f < 2 ^ n := by
  induction n generalizing f with
  | zero => simp [maskBits]
  | succ n ih =>
    rw [maskBits, pow_succ]
    calc
      _ < Nat.bit false (2 ^ n) := Nat.bit_lt_bit _ _ (ih _)
      _ = _ := by simp [Nat.bit, Nat.mul_comm]

theorem testBit_maskBits {n i : ℕ} (h : i < n) (f : ℕ → Bool) :
    (maskBits n f).testBit i = f i := by
  induction n generalizing i f with
  | zero => omega
  | succ n ih =>
    cases i with
    | zero => simp [maskBits]
    | succ i =>
      rw [maskBits, Nat.testBit_bit_succ, ih (by omega)]

theorem testBit_mask_high {n i m : ℕ} (hm : m < 2 ^ n) (hi : n ≤ i) :
    m.testBit i = false :=
  Nat.testBit_lt_two_pow (hm.trans_le (Nat.pow_le_pow_right (by decide) hi))

theorem mask_ext {n m l : ℕ} (hm : m < 2 ^ n) (hl : l < 2 ^ n)
    (h : ∀ i < n, m.testBit i = l.testBit i) : m = l := by
  apply Nat.eq_of_testBit_eq
  intro i
  by_cases hi : i < n
  · exact h i hi
  · rw [testBit_mask_high hm (by omega), testBit_mask_high hl (by omega)]

abbrev SeedCode (a c : ℕ) := Fin (2 ^ a) × Fin (2 ^ c)

def codeWalk {a c : ℕ} (p : SeedCode a c) : ℕ → Bool :=
  walk a p.1.val.testBit p.2.val.testBit

def duplicateCode (k a c : ℕ) (p : SeedCode a c) : Prop :=
  p.2.val.testBit 0 = true ∧
    (∀ i < a, codeWalk p (k - a + i) = codeWalk p i) ∧
    ∃ d, 0 < d ∧ d < a ∧ Compact (c - 1) (forwardDefects (k := k) (codeWalk p) d)

def duplicateWord (k a c : ℕ) (w : ZMod k → Bool) : Prop :=
  Anchored (c - 1) (defects w (-(a : ZMod k))) 0 ∧
    ∃ d : ℕ, 0 < d ∧ d < a ∧ Compact (c - 1) (defects w (-(d : ZMod k)))

def encodeWord {k : ℕ} (a c : ℕ) (w : ZMod k → Bool) : SeedCode a c :=
  (⟨maskBits a (fun i => w (i : ZMod k)), maskBits_lt _ _⟩,
    ⟨maskBits c (fun i => w (i : ZMod k) ^^ w ((i + a : ℕ) : ZMod k)), maskBits_lt _ _⟩)

theorem code_pulse_zero {a c : ℕ} (p : SeedCode a c) (i : ℕ) (hi : c ≤ i) :
    p.2.val.testBit i = false :=
  testBit_mask_high p.2.isLt hi

private theorem xor_xor_recover (x y : Bool) : (x ^^ (x ^^ y)) = y := by
  cases x <;> cases y <;> decide

private theorem replay_encode_nat {k a c : ℕ} (ha : 0 < a) (hc : 0 < c) (hk : a + c ≤ k)
    {w : ZMod k → Bool} (hw : Anchored (c - 1) (defects w (-(a : ZMod k))) 0)
    {i : ℕ} (hi : i < k) :
    codeWalk (encodeWord a c w) i = w (i : ZMod k) := by
  induction i using Nat.strong_induction_on with
  | h i ih =>
    by_cases hin : i < a
    · simp only [codeWalk, walk_seed hin, encodeWord]
      exact testBit_maskBits hin _
    · let j := i - a
      have hj : j < i := by omega
      have hji : j + a = i := by omega
      have hstep : codeWalk (encodeWord a c w) (j + a) =
          (codeWalk (encodeWord a c w) j ^^ (encodeWord a c w).2.val.testBit j) :=
        walk_step ha _ _ j
      rw [← hji, hstep, ih j hj (by omega)]
      by_cases hzc : j < c
      · simp only [encodeWord, testBit_maskBits hzc, xor_xor_recover]
      · have hjw : w (j : ZMod k) = w ((j + a : ℕ) : ZMod k) := by
          by_contra hn
          have hm : (j : ZMod k) ∈ defects w (-(a : ZMod k)) := by
            simp [defects, ← Nat.cast_add, hn]
          obtain ⟨r, hr, he⟩ := hw.2 _ hm
          rw [zero_add] at he
          have hval := congrArg ZMod.val he
          rw [ZMod.val_natCast_of_lt (by omega : j < k),
            ZMod.val_natCast_of_lt (by omega : r < k)] at hval
          omega
        rw [code_pulse_zero _ _ (by omega), Bool.xor_false, hjw]

theorem replay_encode {k a c : ℕ} (ha : 0 < a) (hc : 0 < c) (hk : a + c ≤ k)
    {w : ZMod k → Bool} (hw : Anchored (c - 1) (defects w (-(a : ZMod k))) 0) :
    cyclicWord (codeWalk (encodeWord a c w)) k = w := by
  let _ : NeZero k := ⟨by omega⟩
  funext i
  rw [cyclicWord, replay_encode_nat ha hc hk hw (ZMod.val_lt i), ZMod.natCast_zmod_val]

theorem encode_replay {k a c : ℕ} (ha : 0 < a) (hk : a + c ≤ k) (p : SeedCode a c) :
    encodeWord a c (cyclicWord (codeWalk p) k) = p := by
  apply Prod.ext
  · apply Fin.ext
    refine mask_ext (maskBits_lt _ _) p.1.isLt fun i hi => ?_
    change (maskBits a (fun j => cyclicWord (codeWalk p) k (j : ZMod k))).testBit i = _
    rw [testBit_maskBits hi]
    simp only [cyclicWord, ZMod.val_natCast_of_lt (by omega : i < k), codeWalk, walk_seed hi]
  · apply Fin.ext
    refine mask_ext (maskBits_lt _ _) p.2.isLt fun i hi => ?_
    change (maskBits c (fun j => cyclicWord (codeWalk p) k (j : ZMod k) ^^
      cyclicWord (codeWalk p) k ((j + a : ℕ) : ZMod k))).testBit i = _
    rw [testBit_maskBits hi]
    simp only [cyclicWord, ZMod.val_natCast_of_lt (by omega : i < k),
      ZMod.val_natCast_of_lt (by omega : i + a < k), codeWalk, walk_step ha]
    exact xor_xor_recover _ _

theorem code_first_of_word {k a c : ℕ} (hc : 0 < c)
    {w : ZMod k → Bool} (hw : Anchored (c - 1) (defects w (-(a : ZMod k))) 0) :
    (encodeWord a c w).2.val.testBit 0 = true := by
  have hm : w 0 ≠ w (a : ZMod k) := by simpa [defects] using hw.1
  rw [show (encodeWord a c w).2.val =
    maskBits c (fun i => w (i : ZMod k) ^^ w ((i + a : ℕ) : ZMod k)) from rfl,
    testBit_maskBits hc]
  simp only [Nat.cast_zero, Nat.zero_add]
  cases h₁ : w 0 <;> cases h₂ : w (a : ZMod k) <;> simp_all

def code_word_equiv {k a c : ℕ} (ha : 0 < a) (hc : 0 < c) (hk : a + c ≤ k) :
    {p : SeedCode a c // duplicateCode k a c p} ≃
      {w : ZMod k → Bool // duplicateWord k a c w} where
  toFun p := ⟨cyclicWord (codeWalk p.val) k,
    (anchor_walk_iff ha hc hk _ _ (code_pulse_zero p.val) p.property.1).2 p.property.2.1,
    p.property.2.2⟩
  invFun w := by
    let p := encodeWord a c w.val
    have hf := code_first_of_word hc w.property.1
    have hrep : cyclicWord (codeWalk p) k = w.val := replay_encode ha hc hk w.property.1
    refine ⟨p, hf, (anchor_walk_iff ha hc hk _ _ (code_pulse_zero p) hf).1 ?_, ?_⟩
    · change Anchored (c - 1) (defects (cyclicWord (codeWalk p) k) (-(a : ZMod k))) 0
      rw [hrep]
      exact w.property.1
    · obtain ⟨d, hd, hda, hcomp⟩ := w.property.2
      refine ⟨d, hd, hda, ?_⟩
      unfold forwardDefects
      rw [hrep]
      exact hcomp
  left_inv p := Subtype.ext (encode_replay ha hk p.val)
  right_inv w := Subtype.ext (replay_encode ha hc hk w.property.1)

theorem duplicateCode_periodic {a c k k' : ℕ} (ha : 0 < a) (hc : 0 < c)
    (hk : 3 * a + 2 * c ≤ k) (hk' : 3 * a + 2 * c ≤ k') (hr : k % a = k' % a)
    (p : SeedCode a c) : duplicateCode k a c p ↔ duplicateCode k' a c p := by
  unfold duplicateCode
  simp only [codeWalk]
  rw [wrap_periodicity ha (by omega) (by omega) hr _ _ (code_pulse_zero p)]
  have hper := walk_periodic ha p.1.val.testBit p.2.val.testBit (code_pulse_zero p)
  exact and_congr_right fun _ => and_congr_right fun _ =>
    exists_congr fun d => and_congr_right fun _ => and_congr_right fun hd =>
      compact_defect_periodic ha hc hd hk hk' hr hper

end A344018

namespace A344018

variable {k : ℕ}

/-- Rotation acts by moving the requested old position to the new origin. -/
def rotate (w : ZMod k → Bool) (t : ZMod k) : ZMod k → Bool := fun x => w (x + t)

@[simp] theorem rotate_zero (w : ZMod k → Bool) : rotate w 0 = w := by
  ext x
  simp [rotate]

theorem rotate_add (w : ZMod k → Bool) (a b : ZMod k) :
    rotate (rotate w a) b = rotate w (a + b) := by
  ext x
  unfold rotate
  congr 1
  abel

theorem defects_rotate (w : ZMod k → Bool) (d t : ZMod k) :
    defects (rotate w t) d = shift (-t) (defects w d) := by
  ext x
  simp only [defects, rotate, shift, Set.mem_ofPred_eq, sub_neg_eq_add]
  rw [show x - d + t = x + t - d by abel]

theorem defects_neg (w : ZMod k → Bool) (d : ZMod k) :
    defects w (-d) = shift (-d) (defects w d) := by
  ext x
  simp [defects, shift, ne_comm]

def Primitive (w : ZMod k → Bool) : Prop := ∀ t : ZMod k, t ≠ 0 → rotate w t ≠ w

theorem primitive_of_compact {c : ℕ} (hk : 2 * (c - 1) < k)
    {w : ZMod k → Bool} {d : ZMod k} (hc : Compact (c - 1) (defects w d)) :
    Primitive w := by
  intro t ht h
  obtain ⟨a, ha⟩ := hc
  have hs : shift (-t) (defects w d) = defects w d := by rw [← defects_rotate, h]
  have ha' : Anchored (c - 1) (defects w d) (a - t) := by
    rw [← hs, sub_eq_add_neg]
    exact anchored_shift ha (-t)
  have he := anchored_unique hk ha' ha
  exact ht (sub_eq_self.mp he)

theorem nonempty_defects_of_primitive {w : ZMod k → Bool} (hw : Primitive w)
    {d : ZMod k} (hd : d ≠ 0) : (defects w d).Nonempty := by
  classical
  by_contra h
  have hnone (x : ZMod k) : w x = w (x - d) := by
    by_contra hneq
    exact h ⟨x, hneq⟩
  apply hw (-d) (neg_ne_zero.mpr hd)
  funext x
  simpa [rotate, sub_eq_add_neg] using (hnone x).symm

theorem not_compact_halfTurn {c : ℕ} (hk : 2 * (c - 1) < k)
    {w : ZMod k → Bool} {d : ZMod k} (hd : d ≠ 0) (he : -d = d) :
    ¬ Compact (c - 1) (defects w d) := by
  rintro ⟨a, ha⟩
  have hs : shift (-d) (defects w d) = defects w d := by rw [← defects_neg, he]
  have ha' : Anchored (c - 1) (defects w d) (a - d) := by
    rw [← hs, sub_eq_add_neg]
    exact anchored_shift ha (-d)
  exact hd (sub_eq_self.mp (anchored_unique hk ha' ha))

def InArc (length : ℕ) (origin x : ZMod k) : Prop :=
  ∃ i : ℕ, i < length ∧ x = origin + (i : ZMod k)

theorem compact_of_cover {c : ℕ} {S : Set (ZMod k)} {o : ZMod k}
    (hne : S.Nonempty) (hcover : ∀ x ∈ S, InArc c o x) :
    Compact (c - 1) S := by
  classical
  obtain ⟨x, hx⟩ := hne
  obtain ⟨j, hj, hxe⟩ := hcover x hx
  have hex : ∃ i : ℕ, i < c ∧ o + (i : ZMod k) ∈ S := ⟨j, hj, hxe ▸ hx⟩
  let a := Nat.find hex
  have ha := Nat.find_spec hex
  refine ⟨o + (a : ZMod k), ha.2, ?_⟩
  intro y hy
  obtain ⟨i, hic, he⟩ := hcover y hy
  have hai : a ≤ i := Nat.find_min' hex ⟨hic, he ▸ hy⟩
  refine ⟨i - a, by omega, ?_⟩
  rw [he, Nat.cast_sub hai]
  abel

theorem inArc_complement {c : ℕ} (hc : c ≤ k) [NeZero k] (o x : ZMod k) :
    ¬ InArc (k - c) o x ↔ InArc c (o + ((k - c : ℕ) : ZMod k)) x := by
  let i := (x - o).val
  have hi : i < k := ZMod.val_lt _
  have hx : x = o + (i : ZMod k) := by
    dsimp [i]
    rw [ZMod.natCast_zmod_val]
    abel
  constructor
  · intro h
    have hia : k - c ≤ i := by
      by_contra hn
      exact h ⟨i, by omega, hx⟩
    refine ⟨i - (k - c), by omega, ?_⟩
    rw [hx, Nat.cast_sub hia]
    abel
  · rintro ⟨j, hj, heq⟩ ⟨m, hm, hem⟩
    have hcast : (m : ZMod k) = ((k - c + j : ℕ) : ZMod k) := by
      simp only [Nat.cast_add]
      apply add_left_cancel (a := o)
      rw [← hem, heq, add_assoc]
    have hv := congrArg ZMod.val hcast
    rw [ZMod.val_natCast_of_lt (by omega), ZMod.val_natCast_of_lt (by omega)] at hv
    omega

def DistinctWindows (c : ℕ) (w : ZMod k → Bool) : Prop :=
  ∀ x y : ZMod k, (∀ j : ℕ, j < k - c → w (x + (j : ZMod k)) = w (y + (j : ZMod k))) →
    x = y

theorem distinctWindows_primitive {c : ℕ} {w : ZMod k → Bool}
    (h : DistinctWindows c w) : Primitive w := by
  intro t ht he
  apply ht
  symm
  apply h 0 t
  intro i hi
  have hv := congrFun he (i : ZMod k)
  simpa [rotate, add_comm t] using hv.symm

theorem compact_collision {c : ℕ} (hc : c ≤ k) [NeZero k]
    {w : ZMod k → Bool} {d : ZMod k} (hd : d ≠ 0)
    (h : Compact (c - 1) (defects w (-d))) (hc0 : 0 < c) :
    ¬ DistinctWindows c w := by
  intro hwin
  obtain ⟨a, ha⟩ := h
  let o := a - ((k - c : ℕ) : ZMod k)
  have hnd : o ≠ o + d := fun he => hd (add_left_cancel (he.symm.trans (add_zero o).symm))
  apply hnd
  apply hwin
  intro j hj
  by_contra hne
  have hx : o + (j : ZMod k) ∈ defects w (-d) := by
    simp only [defects, Set.mem_ofPred_eq, sub_neg_eq_add]
    rwa [show o + (j : ZMod k) + d = o + d + (j : ZMod k) by abel]
  obtain ⟨i, hi, he⟩ := ha.2 _ hx
  have hc' : InArc c (o + ((k - c : ℕ) : ZMod k)) (o + (j : ZMod k)) := by
    refine ⟨i, by omega, ?_⟩
    rw [he]
    dsimp [o]
    abel
  exact ((inArc_complement hc o _).2 hc') ⟨j, hj, rfl⟩

theorem primitive_bad_has_compact {c : ℕ} (hc : c ≤ k) [NeZero k]
    {w : ZMod k → Bool} (hp : Primitive w) (hb : ¬ DistinctWindows c w) :
    ∃ d : ZMod k, d ≠ 0 ∧ Compact (c - 1) (defects w (-d)) := by
  classical
  unfold DistinctWindows at hb
  push Not at hb
  obtain ⟨x, y, hwin, hxy⟩ := hb
  let d := y - x
  have hd : d ≠ 0 := sub_ne_zero.mpr hxy.symm
  refine ⟨d, hd, compact_of_cover (o := x + ((k - c : ℕ) : ZMod k))
    (nonempty_defects_of_primitive hp (neg_ne_zero.mpr hd)) ?_⟩
  intro z hz
  apply (inArc_complement hc x z).1
  rintro ⟨i, hi, he⟩
  have hh := hwin i hi
  have hzz : z + d = y + (i : ZMod k) := by rw [he]; dsimp [d]; abel
  change w z ≠ w (z - -d) at hz
  rw [sub_neg_eq_add, hzz, he] at hz
  exact hz hh

end A344018

namespace A344018

open scoped BigOperators

variable {k : ℕ}

/-- Positive representatives of unordered nonzero shift pairs, omitting the half-turn. -/
def signedShifts (k : ℕ) : Finset ℕ := Finset.Ioo 0 ((k + 1) / 2)

@[simp] theorem mem_signedShifts {k d : ℕ} :
    d ∈ signedShifts k ↔ 0 < d ∧ 2 * d < k := by
  simp only [signedShifts, Finset.mem_Ioo]
  omega

private theorem cast_ne_zero_of_shift {d : ℕ} (hd : d ∈ signedShifts k) :
    (d : ZMod k) ≠ 0 := by
  obtain ⟨hdpos, hdlt⟩ := mem_signedShifts.mp hd
  intro he
  have hv := congrArg ZMod.val he
  rw [ZMod.val_natCast_of_lt (by omega), ZMod.val_zero] at hv
  omega

theorem compact_shift_iff {b : ℕ} {S : Set (ZMod k)} (t : ZMod k) :
    Compact b (shift t S) ↔ Compact b S := by
  constructor
  · intro h
    have ht := compact_shift h (-t)
    have he : shift (-t) (shift t S) = S := by
      ext x
      simp [shift]
    exact he ▸ ht
  · intro h
    exact compact_shift h t

theorem compact_rotate_iff {b : ℕ} (w : ZMod k → Bool) (d t : ZMod k) :
    Compact b (defects (rotate w t) d) ↔ Compact b (defects w d) := by
  rw [defects_rotate, compact_shift_iff]

theorem primitive_bad_has_signed {c : ℕ} (hc : c ≤ k) (hk : 2 * (c - 1) < k)
    [NeZero k] {w : ZMod k → Bool} (hp : Primitive w) (hb : ¬ DistinctWindows c w) :
    ∃ d ∈ signedShifts k, Compact (c - 1) (defects w (-(d : ZMod k))) := by
  obtain ⟨e, hne, hcomp⟩ := primitive_bad_has_compact hc hp hb
  let d := e.val
  have hdk : d < k := ZMod.val_lt _
  have hdpos : 0 < d := by
    by_contra hn
    have hzero : e.val = 0 := by dsimp [d] at hn; omega
    have he := ZMod.natCast_zmod_val e
    rw [hzero, Nat.cast_zero] at he
    exact hne he.symm
  have hde : (d : ZMod k) = e := ZMod.natCast_zmod_val _
  rcases lt_trichotomy (2 * d) k with hlt | heq | hgt
  · exact ⟨d, mem_signedShifts.mpr ⟨hdpos, hlt⟩, by simpa only [hde] using hcomp⟩
  · have hh : e + e = 0 := by
      rw [← hde, ← Nat.cast_add, show d + d = k by omega, ZMod.natCast_self]
    have hh' : -e = e := (eq_neg_of_add_eq_zero_left hh).symm
    have hbad := not_compact_halfTurn (w := w) hk hne hh'
    exact (hbad (hh' ▸ hcomp)).elim
  · refine ⟨k - d, mem_signedShifts.mpr ⟨by omega, by omega⟩, ?_⟩
    have he' : ((k - d : ℕ) : ZMod k) = -e := by
      rw [Nat.cast_sub hdk.le, ZMod.natCast_self, hde, zero_sub]
    rw [he', neg_neg, ← neg_neg e, defects_neg, neg_neg]
    exact compact_shift hcomp e

def BadWords (k c : ℕ) := {w : ZMod k → Bool // Primitive w ∧ ¬ DistinctWindows c w}

def AnchoredLeast (k c d : ℕ) :=
  {w : ZMod k → Bool // Anchored (c - 1) (defects w (-(d : ZMod k))) 0 ∧
    ∀ e, 0 < e → e < d → ¬ Compact (c - 1) (defects w (-(e : ZMod k)))}

private def fromLeastAnchor {c : ℕ} [NeZero k]
    (hc0 : 0 < c) (hc : c ≤ k) (hk : 2 * (c - 1) < k) :
    (ZMod k × (Σ d : ↥(signedShifts k), AnchoredLeast k c d.val)) → BadWords k c := fun p => by
  let w := rotate p.2.2.val p.1
  have hcomp : Compact (c - 1) (defects w (-(p.2.1.val : ZMod k))) :=
    (compact_rotate_iff _ _ _).2 ⟨0, p.2.2.property.1⟩
  exact ⟨w, primitive_of_compact hk hcomp,
    compact_collision hc (cast_ne_zero_of_shift p.2.1.property) hcomp hc0⟩

private theorem fromLeastAnchor_surjective {c : ℕ} [NeZero k]
    (hc0 : 0 < c) (hc : c ≤ k) (hk : 2 * (c - 1) < k) :
    Function.Surjective (fromLeastAnchor hc0 hc hk) := by
  classical
  intro w
  have hE := primitive_bad_has_signed hc hk w.property.1 w.property.2
  let d := Nat.find hE
  obtain ⟨hd, a, ha⟩ := Nat.find_spec hE
  have ha' : Anchored (c - 1) (defects (rotate w.val a) (-(d : ZMod k))) 0 := by
    rw [defects_rotate]
    simpa only [add_neg_cancel] using anchored_shift ha (-a)
  have hleast (e : ℕ) (he : 0 < e) (hed : e < d) :
      ¬ Compact (c - 1) (defects (rotate w.val a) (-(e : ZMod k))) := by
    intro hh
    have hem : e ∈ signedShifts k :=
      mem_signedShifts.mpr ⟨he, by have := (mem_signedShifts.mp hd).2; omega⟩
    have hdle : d ≤ e := Nat.find_min' hE ⟨hem, (compact_rotate_iff _ _ _).1 hh⟩
    omega
  refine ⟨⟨-a, ⟨⟨d, hd⟩, rotate w.val a, ha', hleast⟩⟩, ?_⟩
  apply Subtype.ext
  change rotate (rotate w.val a) (-a) = w.val
  rw [rotate_add, add_neg_cancel, rotate_zero]

private theorem fromLeastAnchor_injective {c : ℕ} [NeZero k]
    (hc0 : 0 < c) (hc : c ≤ k) (hk : 2 * (c - 1) < k) :
    Function.Injective (fromLeastAnchor hc0 hc hk) := by
  rintro ⟨t, ⟨d, w⟩⟩ ⟨t', ⟨d', w'⟩⟩ he
  have hw : rotate w.val t = rotate w'.val t' :=
    congrArg Subtype.val he
  have hd : d = d' := by
    apply Subtype.ext
    rcases lt_trichotomy d.val d'.val with hh | hh | hh
    · have h : Compact (c - 1) (defects (rotate w.val t) (-(d.val : ZMod k))) :=
        (compact_rotate_iff _ _ _).2 ⟨0, w.property.1⟩
      rw [hw] at h
      exact (w'.property.2 d.val (mem_signedShifts.mp d.property).1 hh
        ((compact_rotate_iff _ _ _).1 h)).elim
    · exact hh
    · have h : Compact (c - 1) (defects (rotate w'.val t') (-(d'.val : ZMod k))) :=
        (compact_rotate_iff _ _ _).2 ⟨0, w'.property.1⟩
      rw [← hw] at h
      exact (w.property.2 d'.val (mem_signedShifts.mp d'.property).1 hh
        ((compact_rotate_iff _ _ _).1 h)).elim
  subst d'
  have h₁ : Anchored (c - 1) (defects (rotate w.val t) (-(d.val : ZMod k))) (-t) := by
    rw [defects_rotate]
    simpa only [zero_add] using anchored_shift w.property.1 (-t)
  have h₂ : Anchored (c - 1) (defects (rotate w.val t) (-(d.val : ZMod k))) (-t') := by
    rw [hw, defects_rotate]
    simpa only [zero_add] using anchored_shift w'.property.1 (-t')
  have ht : t = t' := neg_injective (anchored_unique hk h₁ h₂)
  subst t'
  have hmain := congrArg (fun z => rotate z (-t)) hw
  simp only [rotate_add, add_neg_cancel, rotate_zero] at hmain
  have hs : w = w' := Subtype.ext hmain
  subst w'
  rfl

noncomputable def badWordsEquiv {c : ℕ} [NeZero k]
    (hc0 : 0 < c) (hc : c ≤ k) (hk : 2 * (c - 1) < k) :
    (ZMod k × (Σ d : ↥(signedShifts k), AnchoredLeast k c d.val)) ≃ BadWords k c :=
  Equiv.ofBijective (fromLeastAnchor hc0 hc hk)
    ⟨fromLeastAnchor_injective hc0 hc hk, fromLeastAnchor_surjective hc0 hc hk⟩

theorem card_badWords {c : ℕ} [NeZero k] (hc0 : 0 < c) (hc : c ≤ k) (hk : 2 * (c - 1) < k) :
    Nat.card (BadWords k c) = k * ∑ d ∈ signedShifts k, Nat.card (AnchoredLeast k c d) := by
  classical
  let _ (d : ↥(signedShifts k)) : Fintype (AnchoredLeast k c d.val) := by
    unfold AnchoredLeast
    infer_instance
  rw [← Nat.card_congr (badWordsEquiv hc0 hc hk), Nat.card_prod, Nat.card_eq_fintype_card,
    ZMod.card, Nat.card_eq_fintype_card, Fintype.card_sigma]
  simp only [← Nat.card_eq_fintype_card]
  exact congrArg (k * ·) (Finset.sum_attach (signedShifts k) fun d =>
    Nat.card (AnchoredLeast k c d))

end A344018

namespace A344018

open scoped BigOperators

abbrev Word (k : ℕ) := ZMod k → Bool

def rotateOne {k : ℕ} (w : Word k) : Word k := rotate w 1

theorem iterate_rotateOne {k : ℕ} (w : Word k) (i : ℕ) :
    rotateOne^[i] w = rotate w (i : ZMod k) := by
  induction i with
  | zero => simp
  | succ i ih =>
    rw [Function.iterate_succ_apply', ih, rotateOne, rotate_add, Nat.cast_succ]

noncomputable def wordPeriod {k : ℕ} (w : Word k) : ℕ :=
  Function.minimalPeriod rotateOne w

theorem periodicPt_iff_rotate {k : ℕ} (w : Word k) (m : ℕ) :
    Function.IsPeriodicPt rotateOne m w ↔ rotate w (m : ZMod k) = w := by
  change (rotateOne^[m] w = w) ↔ _
  rw [iterate_rotateOne]

theorem wordPeriod_dvd {k : ℕ} (w : Word k) : wordPeriod w ∣ k :=
  ((periodicPt_iff_rotate w k).2 (by rw [ZMod.natCast_self, rotate_zero])).minimalPeriod_dvd

theorem wordPeriod_pos {k : ℕ} (hk : 0 < k) (w : Word k) : 0 < wordPeriod w :=
  ((periodicPt_iff_rotate w k).2 (by rw [ZMod.natCast_self, rotate_zero])).minimalPeriod_pos hk

theorem primitive_iff_period {k : ℕ} [NeZero k] (w : Word k) :
    Primitive w ↔ wordPeriod w = k := by
  have hk : 0 < k := Nat.pos_of_ne_zero (NeZero.ne k)
  constructor
  · intro hp
    have hle := Nat.le_of_dvd hk (wordPeriod_dvd w)
    by_contra! he
    have hlt : wordPeriod w < k := lt_of_le_of_ne hle he
    have hn : ((wordPeriod w : ℕ) : ZMod k) ≠ 0 := by
      intro hz
      have hv := congrArg ZMod.val hz
      rw [ZMod.val_natCast_of_lt hlt, ZMod.val_zero] at hv
      exact (wordPeriod_pos hk w).ne' hv
    exact hp _ hn ((periodicPt_iff_rotate w _).1 (Function.isPeriodicPt_minimalPeriod _ _))
  · intro hp a ha he
    let m := a.val
    have hmk : m < k := ZMod.val_lt _
    have hm : (m : ZMod k) = a := ZMod.natCast_zmod_val _
    have hcycle := (periodicPt_iff_rotate w m).2 (hm.symm ▸ he)
    have hd : k ∣ m := hp ▸ hcycle.minimalPeriod_dvd
    have hzero := Nat.eq_zero_of_dvd_of_lt hd hmk
    exact ha (by simpa [hzero] using hm.symm)

def liftWord {k d : ℕ} (hd : d ∣ k) (w : Word d) : Word k :=
  w ∘ ZMod.castHom hd (ZMod d)

def restrictWord {k d : ℕ} (w : Word k) : Word d := fun x => w (x.val : ZMod k)

theorem restrict_lift {k d : ℕ} [NeZero d] (hd : d ∣ k) (w : Word d) :
    restrictWord (liftWord hd w) = w := by
  funext x
  simp only [restrictWord, liftWord, Function.comp_apply, map_natCast, ZMod.natCast_zmod_val]

private theorem word_repeats {k d : ℕ} {w : Word k} (hd : wordPeriod w = d) (i : ℕ) :
    w ((i % d : ℕ) : ZMod k) = w (i : ZMod k) := by
  have he := Function.iterate_mod_minimalPeriod_eq (f := rotateOne) (x := w) (n := i)
  change rotateOne^[i % wordPeriod w] w = rotateOne^[i] w at he
  rw [hd, iterate_rotateOne, iterate_rotateOne] at he
  have he' := congrFun he 0
  simpa only [rotate, zero_add] using he'

theorem lift_restrict {k d : ℕ} [NeZero k] (hd : d ∣ k) {w : Word k}
    (h : wordPeriod w = d) : liftWord hd (restrictWord w) = w := by
  funext x
  have hcast : ZMod.castHom hd (ZMod d) x = (x.val : ZMod d) := by
    conv_lhs => rw [← ZMod.natCast_zmod_val x, map_natCast]
  change w (((ZMod.castHom hd (ZMod d) x).val : ℕ) : ZMod k) = w x
  rw [hcast, ZMod.val_natCast, word_repeats h, ZMod.natCast_zmod_val]

theorem wordPeriod_lift {k d : ℕ} (hd : d ∣ k) (w : Word d) :
    wordPeriod (liftWord hd w) = wordPeriod w := by
  apply Function.minimalPeriod_eq_minimalPeriod_iff.mpr
  intro m
  rw [periodicPt_iff_rotate, periodicPt_iff_rotate]
  have he : rotate (liftWord hd w) (m : ZMod k) = liftWord hd (rotate w (m : ZMod d)) := by
    funext x
    simp only [rotate, liftWord, Function.comp_apply, map_add, map_natCast]
  rw [he]
  constructor
  · intro h
    funext x
    obtain ⟨y, rfl⟩ := ZMod.castHom_surjective hd x
    exact congrFun h y
  · intro h
    rw [h]

def PrimitiveWords (k : ℕ) := {w : Word k // Primitive w}

def PeriodFiber (k d : ℕ) := {w : Word k // wordPeriod w = d}

def periodFiberEquiv {k d : ℕ} [NeZero k] [NeZero d] (hd : d ∣ k) :
    PrimitiveWords d ≃ PeriodFiber k d where
  toFun w := ⟨liftWord hd w.val, (wordPeriod_lift hd _).trans ((primitive_iff_period _).1 w.property)⟩
  invFun w := ⟨restrictWord w.val, (primitive_iff_period _).2 <|
    calc
      wordPeriod (restrictWord w.val) = wordPeriod (liftWord hd (restrictWord w.val)) :=
        (wordPeriod_lift hd _).symm
      _ = d := by rw [lift_restrict hd w.property, w.property]⟩
  left_inv w := Subtype.ext (restrict_lift hd w.val)
  right_inv w := Subtype.ext (lift_restrict hd w.property)

noncomputable def splitPeriods (k : ℕ) [NeZero k] :
    Word k ≃ (Σ d : ↥k.divisors, PeriodFiber k d.val) where
  toFun w := ⟨⟨wordPeriod w, Nat.mem_divisors.mpr ⟨wordPeriod_dvd w, NeZero.ne k⟩⟩, w, rfl⟩
  invFun w := w.2.val
  left_inv _ := rfl
  right_inv w := by
    rcases w with ⟨⟨d, hd⟩, w, hp⟩
    change wordPeriod w = d at hp
    subst d
    rfl

noncomputable def primitiveCard (k : ℕ) : ℕ := Nat.card (PrimitiveWords k)

theorem sum_primitiveCard {k : ℕ} (hk : 0 < k) :
    (∑ d ∈ k.divisors, primitiveCard d) = 2 ^ k := by
  classical
  let _ : NeZero k := ⟨hk.ne'⟩
  have hword : Nat.card (Word k) = 2 ^ k := by
    rw [Nat.card_eq_fintype_card, Fintype.card_fun, ZMod.card]
    rfl
  have hcard (d : ↥k.divisors) : Nat.card (PeriodFiber k d.val) = primitiveCard d.val := by
    have hd := Nat.mem_divisors.mp d.property
    let _ : NeZero d.val := ⟨(Nat.pos_of_dvd_of_pos hd.1 hk).ne'⟩
    exact (Nat.card_congr (periodFiberEquiv hd.1)).symm
  let _ (d : ↥k.divisors) : Fintype (PeriodFiber k d.val) := by
    unfold PeriodFiber
    infer_instance
  rw [Nat.card_congr (splitPeriods k), Nat.card_eq_fintype_card, Fintype.card_sigma] at hword
  simp only [← Nat.card_eq_fintype_card, hcard] at hword
  exact (Finset.sum_attach k.divisors primitiveCard).symm.trans hword

theorem primitiveCard_moebius {k : ℕ} (hk : 0 < k) :
    (primitiveCard k : ℤ) =
      ∑ d ∈ k.divisors, ArithmeticFunction.moebius d * 2 ^ (k / d) := by
  have hs (n : ℕ) (hn : 0 < n) :
      (∑ d ∈ n.divisors, (primitiveCard d : ℤ)) = (2 : ℤ) ^ n := by
    exact_mod_cast sum_primitiveCard hn
  have hm := (ArithmeticFunction.sum_eq_iff_sum_mul_moebius_eq.mp hs) k hk
  have harr := Nat.sum_divisorsAntidiagonal (n := k)
    (fun u v => ArithmeticFunction.moebius u * (2 : ℤ) ^ v)
  exact hm.symm.trans harr

end A344018

namespace A344018

open scoped BigOperators

def bitVal (b : Bool) : ZMod 2 := if b then 1 else 0

theorem bitVal_injective : Function.Injective bitVal := by decide

def bitEquiv : Bool ≃ ZMod 2 where
  toFun := bitVal
  invFun x := decide (x = 1)
  left_inv := by decide
  right_inv := by decide

def residueCells (c g r : ℕ) : Finset (Fin c) :=
  Finset.univ.filter fun j => j.val % g = r

def Pulse (c g : ℕ) (hc : 0 < c) :=
  {p : Fin c → ZMod 2 //
    p ⟨0, hc⟩ = 1 ∧ ∀ r : Fin g, ∑ j ∈ residueCells c g r.val, p j = 0}

private def pivot {c g : ℕ} (hg : g < c) (r : Fin g) : Fin c :=
  ⟨if r.val = 0 then g else r.val, by split <;> omega⟩

private theorem pivot_mem {c g : ℕ} (_hg0 : 0 < g) (hg : g < c) (r : Fin g) :
    pivot hg r ∈ residueCells c g r.val := by
  simp only [residueCells, Finset.mem_filter, Finset.mem_univ, true_and, pivot]
  split
  · rename_i h
    simp [h]
  · exact Nat.mod_eq_of_lt r.isLt

private theorem pivot_pos {c g : ℕ} (hg0 : 0 < g) (hg : g < c) (r : Fin g) :
    0 < (pivot hg r).val := by
  change 0 < (if r.val = 0 then g else r.val)
  split <;> omega

private theorem pivot_le {c g : ℕ} (hg : g < c) (r : Fin g) :
    (pivot hg r).val ≤ g := by
  change (if r.val = 0 then g else r.val) ≤ g
  have hr := r.isLt
  split <;> omega

private theorem pivot_of_small {c g : ℕ} (hg0 : 0 < g) (hg : g < c) (j : Fin c)
    (hj0 : 0 < j.val) (hjg : j.val ≤ g) :
    pivot hg ⟨j.val % g, Nat.mod_lt _ hg0⟩ = j := by
  apply Fin.ext
  rcases lt_or_eq_of_le hjg with h | h
  · simp [pivot, Nat.mod_eq_of_lt h, hj0.ne']
  · simp [pivot, h]

private def residual {c g : ℕ} (x : Fin (c - (g + 1)) → ZMod 2) (j : Fin c) : ZMod 2 :=
  if h : g < j.val then x ⟨j.val - (g+1), by omega⟩
  else if j.val = 0 then 1 else 0

private def completePulse {c g : ℕ} (_hg0 : 0 < g) (_hg : g < c)
    (x : Fin (c - (g + 1)) → ZMod 2) (j : Fin c) : ZMod 2 :=
  residual x j + if 0 < j.val ∧ j.val ≤ g then
    -∑ t ∈ residueCells c g (j.val % g), residual x t
  else 0

private theorem completePulse_zero {c g : ℕ} (hg0 : 0 < g) (hg : g < c)
    (x : Fin (c - (g + 1)) → ZMod 2) :
    completePulse hg0 hg x ⟨0, by omega⟩ = 1 := by
  simp [completePulse, residual]

private theorem completePulse_mass {c g : ℕ} (hg0 : 0 < g) (hg : g < c)
    (x : Fin (c - (g + 1)) → ZMod 2) (r : Fin g) :
    (∑ j ∈ residueCells c g r.val, completePulse hg0 hg x j) = 0 := by
  unfold completePulse
  rw [Finset.sum_add_distrib]
  have hs : (∑ j ∈ residueCells c g r.val, (if 0 < j.val ∧ j.val ≤ g then
      -∑ t ∈ residueCells c g (j.val % g), residual x t else 0)) =
        -∑ t ∈ residueCells c g r.val, residual x t := by
    rw [Finset.sum_eq_single_of_mem (pivot hg r) (pivot_mem hg0 hg r)]
    · have hr := (Finset.mem_filter.mp (pivot_mem hg0 hg r)).2
      rw [if_pos ⟨pivot_pos hg0 hg r, pivot_le hg r⟩, hr]
    · intro j hj hne
      refine if_neg fun h => hne ?_
      have hr := (Finset.mem_filter.mp hj).2
      simpa only [hr] using (pivot_of_small hg0 hg j h.1 h.2).symm
  rw [hs, add_neg_cancel]

private theorem pulse_ext_free {c g : ℕ} (hg0 : 0 < g) (hg : g < c)
    (p q : Pulse c g (by omega))
    (he : ∀ j : Fin c, g < j.val → p.val j = q.val j) : p = q := by
  apply Subtype.ext
  funext j
  by_cases hj : g < j.val
  · exact he j hj
  by_cases hj0 : j.val = 0
  · have hzero : j = ⟨0, by omega⟩ := Fin.ext hj0
    rw [hzero, p.property.1, q.property.1]
  let r : Fin g := ⟨j.val % g, Nat.mod_lt _ hg0⟩
  have hjmem : j ∈ residueCells c g r.val := by simp [residueCells, r]
  have hs : ∑ t ∈ residueCells c g r.val, (p.val t - q.val t) = 0 := by
    rw [Finset.sum_sub_distrib, p.property.2 r, q.property.2 r, sub_self]
  rw [Finset.sum_eq_single_of_mem j hjmem] at hs
  · exact sub_eq_zero.mp hs
  · intro t ht hne
    apply sub_eq_zero.mpr
    by_cases ht0 : t.val = 0
    · have hzero : t = ⟨0, by omega⟩ := Fin.ext ht0
      rw [hzero, p.property.1, q.property.1]
    by_cases hgt : g < t.val
    · exact he t hgt
    exfalso
    apply hne
    have hab := (Finset.mem_filter.mp ht).2
    have htp := pivot_of_small hg0 hg t (by omega) (by omega)
    have hjp := pivot_of_small hg0 hg j (by omega) (by omega)
    have her : (⟨t.val % g, Nat.mod_lt _ hg0⟩ : Fin g) = r := Fin.ext hab
    exact htp.symm.trans ((congrArg (pivot hg) her).trans hjp)

def pulseEquiv {c g : ℕ} (hg0 : 0 < g) (hg : g < c) :
    Pulse c g (by omega) ≃ (Fin (c - (g + 1)) → ZMod 2) where
  toFun p t := p.val ⟨g + 1 + t.val, by omega⟩
  invFun x := ⟨completePulse hg0 hg x, completePulse_zero hg0 hg x, completePulse_mass hg0 hg x⟩
  left_inv p := by
    apply pulse_ext_free hg0 hg
    intro j hj
    simp [completePulse, residual, hj, show ¬j.val ≤ g by omega]
  right_inv x := by
    funext t
    have ht : g < g + 1 + t.val := by omega
    simp [completePulse, residual, ht, show ¬g + 1 + t.val ≤ g by omega]

theorem pulse_empty {c g : ℕ} (hc : 0 < c) (hg : c ≤ g) :
    IsEmpty (Pulse c g hc) := by
  refine ⟨fun p => ?_⟩
  let r : Fin g := ⟨0, by omega⟩
  have h := p.property.2 r
  have he : residueCells c g r.val = {⟨0, hc⟩} := by
    ext j
    have hj : j.val < g := by omega
    simp [residueCells, r, Nat.mod_eq_of_lt hj, Fin.ext_iff]
  rw [he, Finset.sum_singleton, p.property.1] at h
  exact one_ne_zero h

theorem pulse_card {c g : ℕ} (hc : 0 < c) (hg0 : 0 < g) :
    Nat.card (Pulse c g hc) = if g < c then 2 ^ (c - (g + 1)) else 0 := by
  split
  · rename_i hg
    rw [Nat.card_congr (pulseEquiv hg0 hg), Nat.card_eq_fintype_card, Fintype.card_fun,
      Fintype.card_fin, ZMod.card]
  · rename_i hg
    let _ := pulse_empty hc (by omega : c ≤ g)
    exact Nat.card_of_isEmpty

end A344018

namespace A344018

open scoped BigOperators

private theorem nearby_nat_le {k d b : ℕ} [NeZero k] (hd : 2 * d < k) (hb : b < k)
    (h : Nearby b (d : ZMod k)) : d ≤ b := by
  by_contra! hn
  obtain ⟨z, hzlo, hzhi, hz⟩ := h
  have hm := (ZMod.intCast_eq_intCast_iff_dvd_sub z (d : ℤ) k).mp (by simpa using hz)
  have habs : |(d : ℤ) - z| < (k : ℤ) := abs_lt.mpr ⟨by omega, by omega⟩
  have hzEq := Int.eq_zero_of_abs_lt_dvd hm habs
  omega

theorem duplicate_near {k a c : ℕ} [NeZero k] (ha : a ∈ signedShifts k)
    (hsmall : 2 * (c - 1) < k) {w : ZMod k → Bool} (hw : duplicateWord k a c w) :
    a ≤ 2 * (c - 1) := by
  obtain ⟨ha0, hak⟩ := mem_signedShifts.mp ha
  obtain ⟨hA, e, he0, hea, hE⟩ := hw
  have heq : -(e : ZMod k) ≠ -(a : ZMod k) := by
    intro h
    have hev := congrArg ZMod.val (neg_injective h)
    rw [ZMod.val_natCast_of_lt (by omega : e < k), ZMod.val_natCast_of_lt (by omega : a < k)] at hev
    omega
  have hne : -(e : ZMod k) ≠ -(-(a : ZMod k)) := by
    intro h
    rw [neg_neg] at h
    have hz : ((e + a : ℕ) : ZMod k) = 0 := by
      rw [Nat.cast_add, ← h, add_neg_cancel]
    have hv := congrArg ZMod.val hz
    rw [ZMod.val_natCast_of_lt (by omega : e + a < k), ZMod.val_zero] at hv
    omega
  apply nearby_nat_le hak hsmall
  simpa only [neg_neg] using nearby_neg (collision_shifts_near hsmall w hE ⟨0, hA⟩ heq hne)

def AnchoredWords (k a c : ℕ) :=
  {w : ZMod k → Bool // Anchored (c - 1) (defects w (-(a : ZMod k))) 0}

def DuplicateWords (k a c : ℕ) := {w : ZMod k → Bool // duplicateWord k a c w}

noncomputable def splitAnchored (k a c : ℕ) :
    AnchoredWords k a c ≃ AnchoredLeast k c a ⊕ DuplicateWords k a c := by
  classical
  let q : AnchoredWords k a c → Prop :=
    fun w => ∀ e, 0 < e → e < a → ¬ Compact (c - 1) (defects w.val (-(e : ZMod k)))
  refine (Equiv.sumCompl q).symm.trans (Equiv.sumCongr ?_ ?_)
  · exact
      { toFun := fun w => ⟨w.val.val, w.val.property, w.property⟩
        invFun := fun w => ⟨⟨w.val, w.property.1⟩, w.property.2⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
  · refine
      { toFun := fun w => ⟨w.val.val, w.val.property, ?_⟩
        invFun := fun w => ⟨⟨w.val, w.property.1⟩, ?_⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
    · have h := w.property
      dsimp [q] at h
      push Not at h
      obtain ⟨e, he0, hea, he⟩ := h
      exact ⟨e, he0, hea, he⟩
    · intro h
      obtain ⟨e, he0, hea, he⟩ := w.property.2
      exact h e he0 hea he

theorem card_splitAnchored {k a c : ℕ} [NeZero k] :
    Nat.card (AnchoredWords k a c) =
      Nat.card (AnchoredLeast k c a) + Nat.card (DuplicateWords k a c) := by
  classical
  rw [Nat.card_congr (splitAnchored k a c)]
  let _ : Finite (AnchoredLeast k c a) := by unfold AnchoredLeast; infer_instance
  let _ : Finite (DuplicateWords k a c) := by unfold DuplicateWords; infer_instance
  exact Nat.card_sum

theorem card_duplicate_zero {k a c : ℕ} [NeZero k] (ha : a ∈ signedShifts k)
    (hsmall : 2 * (c - 1) < k) (hout : 2 * (c - 1) < a) :
    Nat.card (DuplicateWords k a c) = 0 := by
  let _ : IsEmpty (DuplicateWords k a c) :=
    ⟨fun w => (not_le_of_gt hout) (duplicate_near ha hsmall w.property)⟩
  exact Nat.card_of_isEmpty

def eligibleShifts (k c : ℕ) : Finset ℕ :=
  (Finset.Icc 1 k).filter fun a => k.gcd a < c

private theorem eligible_signed_or_reverse {k c a : ℕ} (hk : 0 < k) (hc : 2 * c ≤ k + 1)
    (ha : a ∈ eligibleShifts k c) : a ∈ signedShifts k ∨ k - a ∈ signedShifts k := by
  simp only [eligibleShifts, Finset.mem_filter, Finset.mem_Icc] at ha
  have hak : a < k := by
    refine lt_of_le_of_ne ha.1.2 fun h => ?_
    rw [h, Nat.gcd_self] at ha
    omega
  have hmid : 2 * a ≠ k := by
    intro h
    have hd : a ∣ k := ⟨2, by omega⟩
    have hgd := Nat.gcd_eq_right hd
    rw [hgd] at ha
    omega
  by_cases h : 2 * a < k
  · exact Or.inl (mem_signedShifts.mpr ⟨by omega, h⟩)
  · exact Or.inr (mem_signedShifts.mpr ⟨by omega, by omega⟩)

theorem gcd_reverse {k a : ℕ} (h : a ≤ k) : k.gcd (k - a) = k.gcd a := by
  exact Nat.gcd_self_sub_right h

theorem card_eligibleShifts {k c : ℕ} (hk : 0 < k) (hc : 2 * c ≤ k + 1) :
    (eligibleShifts k c).card =
      2 * ((signedShifts k).filter fun a => k.gcd a < c).card := by
  classical
  let S := (signedShifts k).filter fun a => k.gcd a < c
  have hS (a : ℕ) (ha : a ∈ S) : 0 < a ∧ 2 * a < k ∧ k.gcd a < c := by
    have h := Finset.mem_filter.mp ha
    exact ⟨(mem_signedShifts.mp h.1).1, (mem_signedShifts.mp h.1).2, h.2⟩
  have hinj : Set.InjOn (fun a => k - a) (S : Set ℕ) := by
    intro a ha b hb hab
    have ha' := hS a ha
    have hb' := hS b hb
    dsimp at hab
    omega
  have hdisj : Disjoint S (S.image fun a => k - a) := by
    apply Finset.disjoint_left.mpr
    intro a ha hb
    obtain ⟨b, hbs, rfl⟩ := Finset.mem_image.mp hb
    have ha' := hS (k - b) ha
    have hb' := hS b hbs
    omega
  have hset : eligibleShifts k c = S ∪ S.image (fun a => k - a) := by
    ext a
    rw [Finset.mem_union]
    constructor
    · intro ha
      have h := Finset.mem_filter.mp ha
      have hak := (Finset.mem_Icc.mp h.1).2
      rcases eligible_signed_or_reverse hk hc ha with hs | hs
      · exact Or.inl (Finset.mem_filter.mpr ⟨hs, h.2⟩)
      · exact Or.inr (Finset.mem_image.mpr ⟨k - a,
          Finset.mem_filter.mpr ⟨hs, (gcd_reverse hak).trans_lt h.2⟩, by omega⟩)
    · rintro (ha | ha)
      · obtain ⟨ha0, hak, hg⟩ := hS a ha
        exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, by omega⟩, hg⟩
      · obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp ha
        obtain ⟨hb0, hbk, hg⟩ := hS b hb
        exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, by omega⟩,
          (gcd_reverse (by omega)).trans_lt hg⟩
  rw [hset, Finset.card_union_of_disjoint hdisj, Finset.card_image_of_injOn hinj, two_mul]

end A344018

namespace A344018

open scoped BigOperators

private def orbitLen (k a : ℕ) := k / k.gcd a

private def orbitAt (k a : ℕ) (r : Fin (k.gcd a)) (i : ℕ) : ZMod k :=
  (r.val : ZMod k) + i • (a : ZMod k)

private theorem orbit_residue (k a : ℕ) (r : Fin (k.gcd a)) (i : ℕ) :
    (orbitAt k a r i).val % k.gcd a = r.val := by
  have heq : orbitAt k a r i = ((r.val + i * a : ℕ) : ZMod k) := by
    simp [orbitAt, nsmul_eq_mul]
  rw [heq, ZMod.val_natCast, Nat.mod_mod_of_dvd _ (Nat.gcd_dvd_left k a), Nat.add_mod,
    Nat.mul_mod, Nat.mod_eq_zero_of_dvd (Nat.gcd_dvd_right k a), mul_zero, Nat.zero_mod,
    Nat.add_zero, Nat.mod_mod, Nat.mod_eq_of_lt r.isLt]

private theorem orbit_order (k a : ℕ) [NeZero k] :
    addOrderOf (a : ZMod k) = orbitLen k a :=
  ZMod.addOrderOf_coe a (NeZero.ne k)

private theorem orbit_len_pos (k a : ℕ) [NeZero k] : 0 < orbitLen k a := by
  have hk : 0 < k := Nat.pos_of_ne_zero (NeZero.ne k)
  exact Nat.div_pos (Nat.le_of_dvd hk (Nat.gcd_dvd_left k a))
    (Nat.gcd_pos_of_pos_left a hk)

private theorem orbit_zero (k a : ℕ) (r : Fin (k.gcd a)) :
    orbitAt k a r 0 = (r.val : ZMod k) := by simp [orbitAt]

private theorem orbit_step (k a : ℕ) (r : Fin (k.gcd a)) (i : ℕ) :
    orbitAt k a r (i + 1) = orbitAt k a r i + (a : ZMod k) := by
  simp only [orbitAt, succ_nsmul, add_assoc]

private theorem orbit_period (k a : ℕ) [NeZero k] (r : Fin (k.gcd a)) :
    orbitAt k a r (orbitLen k a) = orbitAt k a r 0 := by
  rw [orbit_zero, orbitAt, ← orbit_order, addOrderOf_nsmul_eq_zero, add_zero]

private noncomputable def orbitEquiv (k a : ℕ) [NeZero k] :
    Fin (k.gcd a) × Fin (orbitLen k a) ≃ ZMod k :=
  Equiv.ofBijective (fun rt => orbitAt k a rt.1 rt.2.val) (by
    apply (Fintype.bijective_iff_injective_and_card _).2
    constructor
    · rintro ⟨r,t⟩ ⟨r',t'⟩ heq
      change orbitAt k a r t.val = orbitAt k a r' t'.val at heq
      have hr : r = r' := Fin.ext (by
        simpa only [orbit_residue] using congrArg (fun x : ZMod k => x.val % k.gcd a) heq)
      subst r'
      have ht : t = t' := by
        apply Fin.ext
        have hm : t.val • (a : ZMod k) = t'.val • (a : ZMod k) := add_left_cancel heq
        refine nsmul_injOn_Iio_addOrderOf ?_ ?_ hm
        · simpa only [Set.mem_Iio, orbit_order] using t.isLt
        · simpa only [Set.mem_Iio, orbit_order] using t'.isLt
      subst t'
      rfl
    · simp only [Fintype.card_prod, Fintype.card_fin, ZMod.card]
      rw [orbitLen, Nat.mul_comm, Nat.div_mul_cancel (Nat.gcd_dvd_left k a)])

private def bit (b : Bool) : ZMod 2 := if b then 1 else 0

private def unbit (x : ZMod 2) : Bool := decide (x = 1)

private theorem unbit_bit (b : Bool) : unbit (bit b) = b := by
  cases b <;> decide

private theorem bit_unbit (x : ZMod 2) : bit (unbit x) = x := by
  have hx : x.val = 0 ∨ x.val = 1 := by
    have h := ZMod.val_lt x
    omega
  rcases hx with hx | hx
  · rw [(ZMod.val_eq_zero x).mp hx]
    decide
  · rw [(ZMod.val_eq_one (by decide : 1 < 2) x).mp hx]
    decide

private theorem bit_xor_add (u v : Bool) : bit u + bit (u ^^ v) = bit v := by
  cases u <;> cases v <;> decide

private theorem bit_injective : Function.Injective bit := by
  intro u v huv
  simpa only [unbit_bit] using congrArg unbit huv

/-- The derivative bits sum to zero on every orbit of the shift. -/
def hasOrbitParity (k a : ℕ) [NeZero k] (D : ZMod k → Bool) : Prop :=
  ∀ r : Fin (k.gcd a),
    ∑ x ∈ Finset.univ.filter (fun x : ZMod k => x.val % k.gcd a = r.val),
      (if D x then 1 else 0 : ZMod 2) = 0

private def orbitPrefix (k a : ℕ) (D : ZMod k → Bool) (r : Fin (k.gcd a)) (i : ℕ) : ZMod 2 :=
  ∑ j ∈ Finset.range i, bit (D (orbitAt k a r j))

private theorem orbitPrefix_full (k a : ℕ) [NeZero k] (D : ZMod k → Bool)
    (r : Fin (k.gcd a)) :
    orbitPrefix k a D r (orbitLen k a) =
      ∑ x ∈ Finset.univ.filter (fun x : ZMod k => x.val % k.gcd a = r.val), bit (D x) := by
  classical
  unfold orbitPrefix
  refine Finset.sum_bij
    (fun i hi => orbitEquiv k a (r, ⟨i, Finset.mem_range.mp hi⟩)) ?_ ?_ ?_ ?_
  · intro i hi
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, orbit_residue k a r i⟩
  · intro i hi j hj h
    exact congrArg (fun rt : Fin (k.gcd a) × Fin (orbitLen k a) => rt.2.val)
      ((orbitEquiv k a).injective h)
  · intro x hx
    obtain ⟨⟨r', i⟩, rfl⟩ := (orbitEquiv k a).surjective x
    have heq : r' = r := Fin.ext (by
      have hr := (Finset.mem_filter.mp hx).2
      change (orbitAt k a r' i.val).val % k.gcd a = r.val at hr
      simpa only [orbit_residue] using hr)
    subst r'
    exact ⟨i, Finset.mem_range.mpr i.isLt, rfl⟩
  · intro i hi
    rfl

private def derivativeBits (k a : ℕ) (w : ZMod k → Bool) (x : ZMod k) : Bool :=
  w x ^^ w (x + (a : ZMod k))

private theorem integrate_bits (k a : ℕ) (w : ZMod k → Bool) (r : Fin (k.gcd a)) (i : ℕ) :
    bit (w (orbitAt k a r i)) =
      bit (w (orbitAt k a r 0)) + orbitPrefix k a (derivativeBits k a w) r i := by
  induction i with
  | zero => simp [orbitPrefix]
  | succ i ih =>
    calc
      bit (w (orbitAt k a r (i + 1))) =
          bit (w (orbitAt k a r i)) + bit (derivativeBits k a w (orbitAt k a r i)) := by
        rw [orbit_step]
        exact (bit_xor_add _ _).symm
      _ = bit (w (orbitAt k a r 0)) + orbitPrefix k a (derivativeBits k a w) r (i + 1) := by
        rw [ih]
        unfold orbitPrefix
        rw [Finset.sum_range_succ, add_assoc]

private theorem derivative_parity (k a : ℕ) [NeZero k] (w : ZMod k → Bool) :
    hasOrbitParity k a (derivativeBits k a w) := by
  intro r
  change (∑ x ∈ Finset.univ.filter (fun x : ZMod k => x.val % k.gcd a = r.val),
    bit (derivativeBits k a w x)) = 0
  rw [← orbitPrefix_full]
  have h := integrate_bits k a w r (orbitLen k a)
  rw [orbit_period] at h
  exact add_left_cancel (h.symm.trans (add_zero _).symm)

private noncomputable def fromDerivative (k a : ℕ) [NeZero k]
    (seed : Fin (k.gcd a) → Bool) (D : ZMod k → Bool) (x : ZMod k) : Bool :=
  let p := (orbitEquiv k a).symm x
  unbit (bit (seed p.1) + orbitPrefix k a D p.1 p.2.val)

private theorem fromDerivative_lt (k a : ℕ) [NeZero k]
    (seed : Fin (k.gcd a) → Bool) (D : ZMod k → Bool)
    (r : Fin (k.gcd a)) {i : ℕ} (hi : i < orbitLen k a) :
    bit (fromDerivative k a seed D (orbitAt k a r i)) = bit (seed r) + orbitPrefix k a D r i := by
  change bit (fromDerivative k a seed D (orbitEquiv k a (r, ⟨i, hi⟩))) = _
  simp [fromDerivative, bit_unbit]

private theorem fromDerivative_le (k a : ℕ) [NeZero k]
    (seed : Fin (k.gcd a) → Bool) (D : ZMod k → Bool) (hD : hasOrbitParity k a D)
    (r : Fin (k.gcd a)) {i : ℕ} (hi : i ≤ orbitLen k a) :
    bit (fromDerivative k a seed D (orbitAt k a r i)) = bit (seed r) + orbitPrefix k a D r i := by
  rcases hi.lt_or_eq with h | rfl
  · exact fromDerivative_lt k a seed D r h
  · rw [orbit_period, fromDerivative_lt k a seed D r (orbit_len_pos k a), orbitPrefix_full]
    have hp : (∑ x ∈ Finset.univ.filter (fun x : ZMod k => x.val % k.gcd a = r.val),
        bit (D x)) = 0 := hD r
    rw [hp]
    simp [orbitPrefix]

/-- A cyclic word is determined by an independent seed in each orbit and its even derivative. -/
noncomputable def derivative_word_equiv (k a : ℕ) [NeZero k] :
    (ZMod k → Bool) ≃ (Fin (k.gcd a) → Bool) × {D : ZMod k → Bool // hasOrbitParity k a D} where
  toFun w := (fun r => w (orbitAt k a r 0), ⟨derivativeBits k a w, derivative_parity k a w⟩)
  invFun p := fromDerivative k a p.1 p.2.val
  left_inv w := by
    funext x
    obtain ⟨⟨r,i⟩, rfl⟩ := (orbitEquiv k a).surjective x
    apply bit_injective
    change bit (fromDerivative k a (fun r => w (orbitAt k a r 0)) (derivativeBits k a w)
      (orbitAt k a r i.val)) = _
    rw [fromDerivative_lt k a _ _ r i.isLt]
    exact (integrate_bits k a w r i.val).symm
  right_inv := by
    rintro ⟨seed, D, hD⟩
    apply Prod.ext
    · funext r
      apply bit_injective
      change bit (fromDerivative k a seed D (orbitAt k a r 0)) = bit (seed r)
      rw [fromDerivative_lt k a seed D r (orbit_len_pos k a)]
      simp [orbitPrefix]
    · apply Subtype.ext
      funext x
      obtain ⟨⟨r,i⟩, rfl⟩ := (orbitEquiv k a).surjective x
      let w := fromDerivative k a seed D
      change (w (orbitAt k a r i.val) ^^ w (orbitAt k a r i.val + (a : ZMod k))) =
        D (orbitAt k a r i.val)
      apply bit_injective
      rw [← orbit_step]
      apply add_left_cancel (a := bit (w (orbitAt k a r i.val)))
      dsimp only [w]
      rw [bit_xor_add, fromDerivative_le k a seed D hD r (Nat.succ_le_of_lt i.isLt),
        fromDerivative_lt k a seed D r i.isLt]
      unfold orbitPrefix
      rw [Finset.sum_range_succ, add_assoc]

theorem derivative_word_equiv_pulse (k a : ℕ) [NeZero k] (w : ZMod k → Bool) (x : ZMod k) :
    (derivative_word_equiv k a w).2.val x = (w x ^^ w (x + (a : ZMod k))) :=
  rfl

end A344018

namespace A344018

open scoped BigOperators

def ShortPulse {k : ℕ} (c : ℕ) (D : ZMod k → Bool) : Prop :=
  D 0 = true ∧ ∀ x : ZMod k, c ≤ x.val → D x = false

def restrictPulse {k c : ℕ} (D : ZMod k → Bool) (j : Fin c) : ZMod 2 :=
  bitVal (D (j.val : ZMod k))

def extendPulse {k c : ℕ} (p : Fin c → ZMod 2) (x : ZMod k) : Bool :=
  if h : x.val < c then bitEquiv.symm (p ⟨x.val, h⟩) else false

@[simp] theorem bitEquiv_apply (b : Bool) : bitEquiv b = bitVal b := rfl

theorem restrict_extendPulse {k c : ℕ} (hck : c ≤ k) (p : Fin c → ZMod 2) :
    restrictPulse (extendPulse (k := k) p) = p := by
  funext j
  have hj := j.isLt
  simpa only [restrictPulse, extendPulse, ZMod.val_natCast_of_lt (hj.trans_le hck),
    dif_pos hj, bitEquiv_apply] using bitEquiv.apply_symm_apply (p j)

theorem extend_restrictPulse {k c : ℕ} [NeZero k] {D : ZMod k → Bool}
    (h : ShortPulse c D) : extendPulse (restrictPulse (c := c) D) = D := by
  funext x
  by_cases hx : x.val < c
  · simpa [extendPulse, restrictPulse, hx] using bitEquiv.symm_apply_apply (D x)
  · rw [extendPulse, dif_neg hx, h.2 _ (by omega)]

theorem residue_sum_restrict {k c g : ℕ} [NeZero k] (hck : c ≤ k)
    {D : ZMod k → Bool} (hzero : ∀ x : ZMod k, c ≤ x.val → D x = false) (r : ℕ) :
    (∑ x ∈ Finset.univ.filter (fun x : ZMod k => x.val % g = r), bitVal (D x)) =
      ∑ j ∈ residueCells c g r, restrictPulse D j := by
  classical
  let T : Finset (ZMod k) := Finset.univ.filter fun x => x.val % g = r ∧ x.val < c
  calc
    _ = ∑ x ∈ T, bitVal (D x) := by
      symm
      refine Finset.sum_subset ?_ ?_
      · intro x hx
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hx).2.1⟩
      · intro x hx hxT
        have hx' := (Finset.mem_filter.mp hx).2
        have hn : ¬x.val < c := fun hlt =>
          hxT (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hx', hlt⟩)
        simp [bitVal, hzero x (by omega)]
    _ = _ := by
      symm
      apply Finset.sum_bij (fun j _ => (j.val : ZMod k))
      · intro j hj
        have hj' := (Finset.mem_filter.mp hj).2
        simp [T, ZMod.val_natCast_of_lt (j.isLt.trans_le hck), hj', j.isLt]
      · intro j _ j' _ he
        apply Fin.ext
        simpa only [ZMod.val_natCast_of_lt (j.isLt.trans_le hck),
          ZMod.val_natCast_of_lt (j'.isLt.trans_le hck)] using congrArg ZMod.val he
      · intro x hx
        obtain ⟨hr, hc⟩ := (Finset.mem_filter.mp hx).2
        exact ⟨⟨x.val, hc⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hr⟩,
          ZMod.natCast_zmod_val x⟩
      · intro j _
        rfl

noncomputable def shortPulseEquiv {k a c : ℕ} [NeZero k] (hc : 0 < c) (hck : c ≤ k) :
    {D : {D : ZMod k → Bool // hasOrbitParity k a D} // ShortPulse c D.val} ≃
      Pulse c (k.gcd a) hc := by
  classical
  let g := k.gcd a
  refine
    { toFun := fun D => ⟨restrictPulse D.val.val, ?_, ?_⟩
      invFun := fun p => ⟨⟨extendPulse p.val, ?_⟩, ?_⟩
      left_inv := ?_
      right_inv := ?_ }
  · have h := D.property.1
    simp [restrictPulse, bitVal, h]
  · intro r
    rw [← residue_sum_restrict hck D.property.2]
    exact D.val.property r
  · intro r
    have hzero (x : ZMod k) (hx : c ≤ x.val) :
        extendPulse (k := k) p.val x = false := by simp [extendPulse, Nat.not_lt.mpr hx]
    change (∑ x ∈ Finset.univ.filter (fun x : ZMod k => x.val % g = r.val),
      bitVal (extendPulse p.val x)) = 0
    rw [residue_sum_restrict hck hzero, restrict_extendPulse hck]
    exact p.property.2 r
  · constructor
    · change extendPulse p.val (0 : ZMod k) = true
      simp [extendPulse, hc, p.property.1, show bitEquiv.symm 1 = true by decide]
    · intro x hx
      simp [extendPulse, Nat.not_lt.mpr hx]
  · intro D
    exact Subtype.ext (Subtype.ext (extend_restrictPulse D.property))
  · intro p
    exact Subtype.ext (restrict_extendPulse hck p.val)

private theorem defect_derivative {k a : ℕ} (w : ZMod k → Bool) (x : ZMod k) :
    x ∈ defects w (-(a : ZMod k)) ↔ (w x ^^ w (x + (a : ZMod k))) = true := by
  simp only [defects, Set.mem_ofPred_eq, sub_neg_eq_add]
  cases w x <;> cases w (x + (a : ZMod k)) <;> decide

theorem anchor_shortPulse_iff {k a c : ℕ} [NeZero k] (hc : 0 < c) (hck : c ≤ k)
    (w : ZMod k → Bool) :
    Anchored (c - 1) (defects w (-(a : ZMod k))) 0 ↔
      ShortPulse c (derivative_word_equiv k a w).2.val := by
  have hdef (x : ZMod k) : x ∈ defects w (-(a : ZMod k)) ↔
      (derivative_word_equiv k a w).2.val x = true := by
    rw [derivative_word_equiv_pulse]
    exact defect_derivative w x
  constructor
  · intro h
    refine ⟨(hdef _).1 h.1, ?_⟩
    intro x hx
    by_contra hne
    obtain ⟨i, hi, he⟩ := h.2 x ((hdef _).2 (Bool.eq_true_of_not_eq_false hne))
    have hiv := congrArg ZMod.val he
    rw [zero_add, ZMod.val_natCast_of_lt (by omega : i < k)] at hiv
    omega
  · intro h
    refine ⟨(hdef _).2 h.1, fun x hx => ⟨x.val, ?_, by simp⟩⟩
    by_contra! hn
    have he := h.2 x (by omega)
    rw [(hdef _).1 hx] at he
    contradiction

noncomputable def anchoredWordEquiv {k a c : ℕ} [NeZero k] (hc : 0 < c) (hck : c ≤ k) :
    AnchoredWords k a c ≃ (Fin (k.gcd a) → Bool) × Pulse c (k.gcd a) hc := by
  classical
  let E := derivative_word_equiv k a
  let P := shortPulseEquiv (k := k) (a := a) hc hck
  refine
    { toFun := fun w => ((E w.val).1, P ⟨(E w.val).2, (anchor_shortPulse_iff hc hck _).1 w.property⟩)
      invFun := fun z => ⟨E.symm (z.1, (P.symm z.2).val), ?_⟩
      left_inv := ?_
      right_inv := ?_ }
  · apply (anchor_shortPulse_iff hc hck _).2
    change ShortPulse c (E (E.symm (z.1, (P.symm z.2).val))).2.val
    rw [E.apply_symm_apply]
    exact (P.symm z.2).property
  · intro w
    apply Subtype.ext
    dsimp only
    rw [P.symm_apply_apply]
    exact E.symm_apply_apply w.val
  · intro z
    apply Prod.ext
    · change (E (E.symm (z.1, (P.symm z.2).val))).1 = z.1
      rw [E.apply_symm_apply]
    · apply P.symm.injective
      rw [P.symm_apply_apply]
      apply Subtype.ext
      change (E (E.symm (z.1, (P.symm z.2).val))).2 = (P.symm z.2).val
      rw [E.apply_symm_apply]

theorem fixedShift_card {k a c : ℕ} [NeZero k] (hc : 0 < c) (hck : c ≤ k) :
    Nat.card (AnchoredWords k a c) = if k.gcd a < c then 2 ^ (c - 1) else 0 := by
  classical
  have hg0 : 0 < k.gcd a := Nat.gcd_pos_of_pos_left _ (Nat.pos_of_ne_zero (NeZero.ne k))
  let _ : Finite (Pulse c (k.gcd a) hc) := by unfold Pulse; infer_instance
  rw [Nat.card_congr (anchoredWordEquiv hc hck), Nat.card_prod, pulse_card hc hg0]
  have hb : Nat.card (Fin (k.gcd a) → Bool) = 2 ^ (k.gcd a) := by
    rw [Nat.card_eq_fintype_card, Fintype.card_fun, Fintype.card_fin]
    rfl
  rw [hb]
  by_cases hg : k.gcd a < c
  · rw [if_pos hg, if_pos hg, ← pow_add]
    congr 1
    omega
  · rw [if_neg hg, if_neg hg, mul_zero]

end A344018

namespace A344018

open scoped BigOperators

def xorSum (f : ℕ → Bool) : ℕ → Bool
  | 0 => false
  | n + 1 => xorSum f n ^^ f n

theorem xorSum_congr {f g : ℕ → Bool} {n : ℕ} (h : ∀ j < n, f j = g j) :
    xorSum f n = xorSum g n := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [xorSum, h n (by omega), ih (fun j hj => h j (by omega))]

private theorem xorSum_zero (n : ℕ) : xorSum (fun _ => false) n = false := by
  induction n <;> simp_all [xorSum]

private theorem xorSum_add (f g : ℕ → Bool) (n : ℕ) :
    xorSum (fun j => f j ^^ g j) n = (xorSum f n ^^ xorSum g n) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [xorSum, ih]
    cases xorSum f n <;> cases xorSum g n <;> cases f n <;> cases g n <;> decide

theorem xorSum_single (i c : ℕ) (x : Bool) :
    xorSum (fun j => if j = i then x else false) c = if i < c then x else false := by
  induction c with
  | zero => simp [xorSum]
  | succ c ih =>
    simp only [xorSum, ih]
    by_cases hi : i < c
    · simp [hi, show c ≠ i by omega, show i < c + 1 by omega]
    · by_cases hci : c = i
      · simp [hci]
      · simp [hi, hci, show ¬i < c + 1 by omega]

private theorem xorSum_add_single (f : ℕ → Bool) (i c : ℕ) (x : Bool) :
    xorSum (fun j => f j ^^ if j = i then x else false) c =
      (xorSum f c ^^ if i < c then x else false) := by
  rw [xorSum_add, xorSum_single]

def walkFast (a c seed pulse i : ℕ) : Bool :=
  seed.testBit (i % a) ^^ xorSum (fun j =>
    if j < i ∧ j % a = i % a then pulse.testBit j else false) c

private theorem mod_eq_of_short_gap {a i j : ℕ} (hij : i ≤ j) (hji : j < i + a)
    (hmod : i % a = j % a) : i = j := by
  have hd := (Nat.modEq_iff_dvd' hij).mp hmod
  have := Nat.eq_zero_of_dvd_of_lt hd (show j - i < a by omega)
  omega

theorem walkFast_eq {a c seed pulse : ℕ} (ha : 0 < a) (hp : pulse < 2 ^ c) (i : ℕ) :
    walkFast a c seed pulse i = walk a seed.testBit pulse.testBit i := by
  induction i using Nat.strong_induction_on with
  | h i ih =>
    by_cases hi : i < a
    · rw [walk_seed hi, walkFast, Nat.mod_eq_of_lt hi]
      have he : xorSum (fun j => if j < i ∧ j % a = i then pulse.testBit j else false) c =
          false := by
        refine (xorSum_congr (g := fun _ => false) ?_).trans (xorSum_zero c)
        intro j _
        by_cases hj : j < i
        · rw [Nat.mod_eq_of_lt (hj.trans hi), if_neg (by omega)]
        · simp [hj]
      rw [he, Bool.xor_false]
    · let t := i - a
      have ht : t < i := by omega
      have hti : t + a = i := by omega
      have hr : i % a = t % a := by rw [← hti, Nat.add_mod_right]
      have hw := walk_step ha seed.testBit pulse.testBit t
      have hw' : walk a seed.testBit pulse.testBit i =
          (walk a seed.testBit pulse.testBit t ^^ pulse.testBit t) := hti ▸ hw
      rw [hw', ← ih t ht, walkFast, hr, walkFast]
      let F (j : ℕ) := if j < t ∧ j % a = t % a then pulse.testBit j else false
      have hx : xorSum (fun j => if j < i ∧ j % a = t % a then pulse.testBit j else false) c =
          xorSum (fun j => F j ^^ if j = t then pulse.testBit t else false) c := by
        apply xorSum_congr
        intro j hj
        by_cases hlt : j < t
        · have hin : j < i := hlt.trans ht
          simp [F, hlt, hin, hlt.ne]
        · by_cases hje : j = t
          · subst j
            simp [F, ht]
          · have hn : ¬ (j < i ∧ j % a = t % a) := by
              rintro ⟨hji, hm⟩
              exact hje (mod_eq_of_short_gap (by omega) (by omega) hm.symm).symm
            simp [F, hlt, hje, hn]
      rw [hx, xorSum_add_single]
      have hsplit : (if t < c then pulse.testBit t else false) = pulse.testBit t := by
        split
        · rfl
        · exact (testBit_mask_high hp (by omega)).symm
      rw [hsplit]
      exact (Bool.xor_assoc _ _ _).symm

/-- The actual disagreement positions between two cyclic indices. -/
def defectList (k d : ℕ) (W : ℕ → Bool) : List ℕ :=
  (List.range k).filter (fun i => W i ^^ W ((i + d) % k))

theorem mem_defectList {k d i : ℕ} {W : ℕ → Bool} :
    i ∈ defectList k d W ↔ i < k ∧ W i ≠ W ((i + d) % k) := by
  simp only [defectList, List.mem_filter, List.mem_range]
  cases W i <;> cases W ((i + d) % k) <;> simp

/-- Search for a marked disagreement followed by all the other disagreements within c steps. -/
def compactTest (k c d : ℕ) (W : ℕ → Bool) : Bool :=
  let ds := defectList k d W
  ds.any fun a => ds.all fun j => (j + k - a) % k < c

private theorem offset_cast {k i j : ℕ} (hi : i < k) :
    (((j + k - i) % k : ℕ) : ZMod k) = (j : ZMod k) - (i : ZMod k) := by
  rw [ZMod.natCast_mod, Nat.cast_sub (by omega), Nat.cast_add, ZMod.natCast_self, add_zero]

theorem compactTest_correct {k c d : ℕ} (hk : 0 < k) (hc : 0 < c) (hck : c ≤ k)
    (W : ℕ → Bool) :
    compactTest k c d W = true ↔ Compact (c - 1) (forwardDefects (k := k) W d) := by
  let _ : NeZero k := ⟨by omega⟩
  simp only [compactTest, List.any_eq_true, List.all_eq_true, decide_eq_true_eq]
  constructor
  · rintro ⟨i, hi, h⟩
    have hip := mem_defectList.mp hi
    refine ⟨(i : ZMod k), (forwardDefects_nat W hip.1).2 hip.2, ?_⟩
    intro x hx
    let j := x.val
    have hj : j < k := ZMod.val_lt x
    have hjx : (j : ZMod k) = x := ZMod.natCast_zmod_val x
    have hjmem : j ∈ defectList k d W :=
      mem_defectList.mpr ⟨hj, (forwardDefects_nat W hj).1 (hjx ▸ hx)⟩
    refine ⟨(j + k - i) % k, by have := h j hjmem; omega, ?_⟩
    rw [offset_cast hip.1, hjx]
    abel
  · rintro ⟨u, hu, h⟩
    let i := u.val
    have hip : i < k := ZMod.val_lt u
    have hiu : (i : ZMod k) = u := ZMod.natCast_zmod_val u
    have hi : i ∈ defectList k d W :=
      mem_defectList.mpr ⟨hip, (forwardDefects_nat W hip).1 (hiu ▸ hu)⟩
    refine ⟨i, hi, fun j hj => ?_⟩
    have hjp := mem_defectList.mp hj
    obtain ⟨r, hr, he⟩ := h _ ((forwardDefects_nat W hjp.1).2 hjp.2)
    have hcast : (((j + k - i) % k : ℕ) : ZMod k) = (r : ZMod k) := by
      rw [offset_cast hip, he, hiu]
      abel
    have hval := congrArg ZMod.val hcast
    rw [ZMod.val_natCast_of_lt (Nat.mod_lt _ hk),
      ZMod.val_natCast_of_lt (by omega : r < k)] at hval
    omega

def acceptsCode (k a c seed pulse : ℕ) : Bool :=
  let W := walkFast a c seed pulse
  pulse.testBit 0 &&
    ((List.range a).all fun i => W (k - a + i) == W i) &&
    ((List.range a).any fun d => d != 0 && compactTest k c d W)

theorem acceptsCode_correct {k a c : ℕ} (ha : 0 < a) (hc : 0 < c) (hk : c ≤ k)
    (p : SeedCode a c) :
    acceptsCode k a c p.1.val p.2.val = true ↔ duplicateCode k a c p := by
  simp only [acceptsCode, Bool.and_eq_true, List.all_eq_true, List.any_eq_true,
    List.mem_range, beq_iff_eq, bne_iff_ne]
  simp_rw [compactTest_correct (by omega : 0 < k) hc hk,
    show walkFast a c p.1.val p.2.val = codeWalk p from
      funext (walkFast_eq ha p.2.isLt)]
  unfold duplicateCode
  constructor
  · rintro ⟨⟨h₀, hw⟩, d, hda, hd, hcomp⟩
    exact ⟨h₀, hw, d, by omega, hda, hcomp⟩
  · rintro ⟨h₀, hw, d, hd, hda, hcomp⟩
    exact ⟨⟨h₀, hw⟩, d, hda, by omega, hcomp⟩

def numericCorrection (k a c : ℕ) : ℕ :=
  ((List.range (2 ^ a)).map fun seed =>
    (List.range (2 ^ c)).countP fun pulse => acceptsCode k a c seed pulse).sum

theorem countP_map_sum {α : Type*} (p : α → Bool) (l : List α) :
    l.countP p = (l.map fun i => if p i = true then 1 else 0).sum := by
  induction l with
  | nil => rfl
  | cons i l ih => simp only [List.countP_cons, ih, List.map_cons, List.sum_cons, Nat.add_comm]

private theorem sum_fin_eq_list_map (m : ℕ) (f : ℕ → ℕ) :
    (∑ i : Fin m, f i.val) = ((List.range m).map f).sum := by
  rw [Fin.sum_univ_eq_sum_range, ← List.toFinset_range, List.sum_toFinset _ List.nodup_range]

theorem numericCorrection_eq_code_card {k a c : ℕ} (ha : 0 < a) (hc : 0 < c)
    (hk : c ≤ k) :
    numericCorrection k a c = Nat.card {p : SeedCode a c // duplicateCode k a c p} := by
  classical
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype, Finset.card_filter, Fintype.sum_prod_type,
    numericCorrection, ← sum_fin_eq_list_map]
  apply Finset.sum_congr rfl
  intro s _
  rw [countP_map_sum, ← sum_fin_eq_list_map]
  apply Finset.sum_congr rfl
  intro p _
  simp [acceptsCode_correct ha hc hk (s, p)]

theorem numericCorrection_sound {k a c : ℕ} (ha : 0 < a) (hc : 0 < c) (hk : a + c ≤ k) :
    numericCorrection k a c = Nat.card {w : ZMod k → Bool // duplicateWord k a c w} :=
  (numericCorrection_eq_code_card ha hc (by omega)).trans
    (Nat.card_congr (code_word_equiv ha hc hk))

theorem numericCorrection_periodic {a c k k' : ℕ} (ha : 0 < a) (hc : 0 < c)
    (hk : 3 * a + 2 * c ≤ k) (hk' : 3 * a + 2 * c ≤ k') (hr : k % a = k' % a) :
    numericCorrection k a c = numericCorrection k' a c := by
  rw [numericCorrection_eq_code_card ha hc (by omega),
    numericCorrection_eq_code_card ha hc (by omega)]
  exact Nat.card_congr (Equiv.subtypeEquivRight (duplicateCode_periodic ha hc hk hk' hr))

end A344018

namespace A344018

open scoped BigOperators

theorem tailBit_smallPulse {a c seed pulse i : ℕ}
    (hca : c ≤ a) (hi : c ≤ i) (hp : pulse < 2 ^ c) :
    walkFast a c seed pulse i = (seed.testBit (i % a) ^^ pulse.testBit (i % a)) := by
  unfold walkFast
  have h :
      xorSum (fun j => if j < i ∧ j % a = i % a then pulse.testBit j else false) c =
        xorSum (fun j => if j = i % a then pulse.testBit (i % a) else false) c := by
    apply xorSum_congr
    intro j hj
    have hja : j < a := hj.trans_le hca
    have hji : j < i := hj.trans_le hi
    rw [Nat.mod_eq_of_lt hja]
    by_cases he : j = i % a
    · subst j
      simp [hji]
    · simp [he]
  rw [h, xorSum_single]
  split
  · rfl
  · rw [testBit_mask_high hp (by omega)]

def predecessorIndex (a k r : ℕ) : ℕ := (r + a - k % a) % a

private theorem predecessorIndex_lt {a k r : ℕ} (ha : 0 < a) :
    predecessorIndex a k r < a := Nat.mod_lt _ ha

private theorem remainder_check {a k r : ℕ} (hk : a ≤ k) (hr : r < a) :
    (k - a + predecessorIndex a k r) % a = r := by
  have hka : k - a + predecessorIndex a k r + a = k + predecessorIndex a k r := by omega
  rw [← Nat.add_mod_right (k - a + predecessorIndex a k r) a, hka,
    predecessorIndex, Nat.add_mod_mod, ← Nat.mod_add_mod k]
  have hmod : k % a < a := Nat.mod_lt _ (by omega)
  rw [show k % a + (r + a - k % a) = r + a by omega, Nat.add_mod_right,
    Nat.mod_eq_of_lt hr]

def forcedPulse (k a c seed : ℕ) : ℕ :=
  maskBits c (fun r => seed.testBit r ^^ seed.testBit (predecessorIndex a k r))

private theorem forcedPulse_eq {k a c seed pulse : ℕ}
    (ha : 0 < a) (hc : 0 < c) (hca : c ≤ a) (hk : a + c ≤ k)
    (hs : seed < 2 ^ a) (hp : pulse < 2 ^ c)
    (hacc : acceptsCode k a c seed pulse = true) :
    pulse = forcedPulse k a c seed := by
  let p : SeedCode a c := (⟨seed, hs⟩, ⟨pulse, hp⟩)
  have hpcode := (acceptsCode_correct ha hc (by omega : c ≤ k) p).1 hacc
  refine mask_ext hp (maskBits_lt _ _) fun r hr => ?_
  rw [forcedPulse, testBit_maskBits hr]
  let i := predecessorIndex a k r
  have hi : i < a := predecessorIndex_lt ha
  have htail : c ≤ k - a + i := by omega
  have hmod : (k - a + i) % a = r := remainder_check (by omega) (hr.trans_le hca)
  have hw := hpcode.2.1 i hi
  change walk a seed.testBit pulse.testBit (k - a + i) = walk a seed.testBit pulse.testBit i at hw
  rw [← walkFast_eq ha hp, tailBit_smallPulse hca htail hp, hmod, walk_seed hi] at hw
  change pulse.testBit r = (seed.testBit r ^^ seed.testBit i)
  rw [← hw, ← Bool.xor_assoc, Bool.xor_self, Bool.false_xor]

def fastCorrection (k a c : ℕ) : ℕ :=
  if c ≤ a then
    (List.range (2 ^ a)).countP (fun seed => acceptsCode k a c seed (forcedPulse k a c seed))
  else numericCorrection k a c

private theorem countP_eq_indicator_of_single (p : ℕ → Bool) (l : List ℕ) (x : ℕ)
    (hn : l.Nodup) (hm : x ∈ l)
    (hp : ∀ i ∈ l, p i = true → i = x) :
    l.countP p = if p x = true then 1 else 0 := by
  rw [List.countP_eq_length_filter]
  by_cases hx : p x = true
  · have he : (l.filter p).length = [x].length := by
      have hn' := hn.filter p
      have hg : ∀ y, y ∈ l.filter p ↔ y ∈ [x] := by
        intro y
        simp only [List.mem_filter, List.mem_singleton]
        exact ⟨fun h => hp y h.1 h.2, fun h => h.symm ▸ ⟨hm, hx⟩⟩
      exact ((List.perm_ext_iff_of_nodup hn' (by simp)).2 hg).length_eq
    simp [he, hx]
  · have he : l.filter p = [] := by
      apply List.eq_nil_iff_forall_not_mem.mpr
      intro y hy
      have hy' := List.mem_filter.mp hy
      exact hx (hp y hy'.1 hy'.2 ▸ hy'.2)
    simp [he, hx]

theorem fastCorrection_eq {k a c : ℕ} (ha : 0 < a) (hc : 0 < c) (hk : a + c ≤ k) :
    fastCorrection k a c = numericCorrection k a c := by
  unfold fastCorrection
  split
  next hca =>
    rw [countP_map_sum, numericCorrection]
    apply congrArg List.sum
    apply List.map_congr_left
    intro seed hseed
    symm
    apply countP_eq_indicator_of_single _ _ _ List.nodup_range
      (List.mem_range.mpr (maskBits_lt _ _))
    intro pulse hp hacc
    exact forcedPulse_eq ha hc hca hk (List.mem_range.mp hseed) (List.mem_range.mp hp) hacc
  next => rfl

theorem fastCorrection_sound {k a c : ℕ} (ha : 0 < a) (hc : 0 < c) (hk : a + c ≤ k) :
    fastCorrection k a c = Nat.card {w : ZMod k → Bool // duplicateWord k a c w} :=
  (fastCorrection_eq ha hc hk).trans (numericCorrection_sound ha hc hk)

end A344018

namespace A344018

def rotateBits (k d m : ℕ) : ℕ :=
  (m >>> d) ^^^ ((m <<< (k - d)) % 2 ^ k)

theorem rotateBits_lt {k d m : ℕ} (hm : m < 2 ^ k) : rotateBits k d m < 2 ^ k := by
  have hl : m >>> d < 2 ^ k := by
    rw [Nat.shiftRight_eq_div_pow]
    exact (Nat.div_le_self _ _).trans_lt hm
  exact Nat.bitwise_lt_two_pow hl (Nat.mod_lt _ (Nat.two_pow_pos _))

theorem testBit_rotateBits {k d m i : ℕ} (hd : d ≤ k) (hm : m < 2 ^ k)
    (hi : i < k) : (rotateBits k d m).testBit i = m.testBit ((i + d) % k) := by
  simp only [rotateBits, Nat.testBit_xor, Nat.testBit_shiftRight,
    Nat.testBit_mod_two_pow, Nat.testBit_shiftLeft, hi, decide_true, Bool.true_and]
  by_cases hlo : i < k - d
  · rw [Nat.mod_eq_of_lt (by omega : i + d < k)]
    simp [show ¬k-d ≤ i by omega, Nat.add_comm d i]
  · rw [testBit_mask_high hm (by omega : k ≤ d + i),
      show (i + d) % k = i - (k-d) by
        rw [Nat.mod_eq_sub_mod (by omega : i+d ≥ k),
          Nat.mod_eq_of_lt (by omega : i+d-k < k)]
        omega]
    simp [show k - d ≤ i by omega]

theorem lt_two_pow_of_highBits {m c : ℕ} (h : ∀ i ≥ c, m.testBit i = false) :
    m < 2 ^ c := by
  have he : maskBits c m.testBit = m := by
    apply Nat.eq_of_testBit_eq
    intro i
    by_cases hi : i < c
    · exact testBit_maskBits hi _
    · rw [testBit_mask_high (maskBits_lt _ _) (by omega), h i (by omega)]
  rw [← he]
  exact maskBits_lt _ _

def compactBits (k c m : ℕ) : Bool :=
  (List.range k).any fun a => let p := rotateBits k a m; p.testBit 0 && decide (p < 2 ^ c)

private theorem defect_bounded_iff {k c a m : ℕ} (hk : 0 < k) (ha : a < k) (hm : m < 2 ^ k) :
    (rotateBits k a m).testBit 0 = true ∧ rotateBits k a m < 2 ^ c ↔
      m.testBit a = true ∧ ∀ j < k, m.testBit j = true → (j + k - a) % k < c := by
  have hzero := testBit_rotateBits ha.le hm (by omega : 0 < k)
  simp only [Nat.zero_add, Nat.mod_eq_of_lt ha] at hzero
  rw [hzero]
  apply and_congr_right
  intro _
  constructor
  · intro h j hj hbit
    let i := (j + k - a) % k
    have hi : i < k := Nat.mod_lt _ hk
    have hwrap : (i + a) % k = j := by
      dsimp [i]
      rw [Nat.mod_add_mod, show j + k - a + a = j + k by omega, Nat.add_mod_right,
        Nat.mod_eq_of_lt hj]
    by_contra! hci
    have hfalse := testBit_mask_high h hci
    rw [testBit_rotateBits ha.le hm hi, hwrap, hbit] at hfalse
    contradiction
  · intro h
    apply lt_two_pow_of_highBits
    intro i hi
    by_cases hik : i < k
    · rw [testBit_rotateBits ha.le hm hik]
      by_contra hbit
      have hbit' : m.testBit ((i + a) % k) = true := Bool.eq_true_of_not_eq_false hbit
      obtain hi' := h ((i+a)%k) (Nat.mod_lt _ hk) hbit'
      have hwrap : ((i + a) % k + k - a) % k = i := by
        by_cases hlow : i + a < k
        · rw [Nat.mod_eq_of_lt hlow, show i+a+k-a = i+k by omega,
            Nat.add_mod_right, Nat.mod_eq_of_lt hik]
        · rw [Nat.mod_eq_sub_mod (by omega : i+a ≥ k), Nat.mod_eq_of_lt (by omega : i+a-k < k),
            show i+a-k+k-a = i by omega, Nat.mod_eq_of_lt hik]
      rw [hwrap] at hi'
      omega
    · exact testBit_mask_high (rotateBits_lt hm) (by omega)

def defectsBits (k d m : ℕ) : ℕ := m ^^^ rotateBits k d m

theorem compactBits_eq {k c d : ℕ} (hk : 0 < k) (hd : d ≤ k) (W : ℕ → Bool) :
    compactBits k c (defectsBits k d (maskBits k W)) = compactTest k c d W := by
  let m := defectsBits k d (maskBits k W)
  have hm : m < 2 ^ k := Nat.bitwise_lt_two_pow (maskBits_lt _ _) (rotateBits_lt (maskBits_lt _ _))
  have hget (j : ℕ) (hj : j < k) :
      m.testBit j = true ↔ W j ≠ W ((j + d) % k) := by
    simp only [m, defectsBits, Nat.testBit_xor, testBit_maskBits hj,
      testBit_rotateBits hd (maskBits_lt _ _) hj, testBit_maskBits (Nat.mod_lt _ hk)]
    cases W j <;> cases W ((j+d)%k) <;> decide
  apply Bool.eq_iff_iff.mpr
  simp only [compactBits, compactTest, List.any_eq_true, List.all_eq_true, Bool.and_eq_true,
    decide_eq_true_eq, List.mem_range, mem_defectList]
  constructor
  · rintro ⟨a, ha, h⟩
    have h' := (defect_bounded_iff hk ha hm).mp h
    exact ⟨a, ⟨ha, (hget a ha).mp h'.1⟩,
      fun j hj => h'.2 j hj.1 ((hget j hj.1).mpr hj.2)⟩
  · rintro ⟨a, ⟨ha, hbit⟩, h⟩
    refine ⟨a, ha, (defect_bounded_iff hk ha hm).mpr ⟨(hget a ha).mpr hbit, ?_⟩⟩
    intro j hj hjbit
    exact h j ⟨hj, (hget j hj).mp hjbit⟩

def acceptsBits (k a c seed pulse : ℕ) : Bool :=
  let W := walkFast a c seed pulse
  pulse.testBit 0 &&
  ((List.range a).all fun i => W (k - a + i) == W i) &&
  (let m := maskBits k W
   (List.range a).any fun d => d != 0 && compactBits k c (defectsBits k d m))

theorem acceptsBits_eq {k a c : ℕ} (hc : 0 < c) (hak : a + c ≤ k) (seed pulse : ℕ) :
    acceptsBits k a c seed pulse = acceptsCode k a c seed pulse := by
  unfold acceptsBits acceptsCode
  apply Bool.eq_iff_iff.mpr
  simp only [Bool.and_eq_true, List.any_eq_true, List.mem_range]
  apply and_congr_right
  intro _
  exact exists_congr fun d => and_congr_right fun hd =>
    by rw [compactBits_eq (by omega) (by omega : d ≤ k)]

def acceptsFastBits (k a c seed pulse : ℕ) : Bool :=
  if c ≤ a then
    pulse.testBit 0 &&
    ((List.range a).all fun i =>
      let r := (k - a + i) % a
      (seed.testBit r ^^ pulse.testBit r) == seed.testBit i) &&
    (let m := maskBits k (walkFast a c seed pulse)
     (List.range a).any fun d => d != 0 && compactBits k c (defectsBits k d m))
  else acceptsBits k a c seed pulse

theorem acceptsFastBits_eq {k a c : ℕ} (ha : 0 < a) (hc : 0 < c) (hk : a + c ≤ k)
    (seed pulse : ℕ) (hp : pulse < 2 ^ c) :
    acceptsFastBits k a c seed pulse = acceptsCode k a c seed pulse := by
  rw [← acceptsBits_eq hc hk]
  unfold acceptsFastBits
  split
  next hca =>
    have hw (i : ℕ) (hi : i < a) :
        walkFast a c seed pulse (k - a + i) =
            (seed.testBit ((k - a + i) % a) ^^ pulse.testBit ((k - a + i) % a)) ∧
        walkFast a c seed pulse i = seed.testBit i :=
      ⟨tailBit_smallPulse hca (by omega) hp, (walkFast_eq ha hp i).trans (walk_seed hi _ _)⟩
    unfold acceptsBits
    have he : ((List.range a).all fun i =>
        (seed.testBit ((k - a + i) % a) ^^ pulse.testBit ((k - a + i) % a)) ==
          seed.testBit i) =
        ((List.range a).all fun i => walkFast a c seed pulse (k - a + i) ==
          walkFast a c seed pulse i) := by
      apply Bool.eq_iff_iff.mpr
      simp only [List.all_eq_true, List.mem_range]
      exact ⟨fun h i hi => by rw [(hw i hi).1, (hw i hi).2]; exact h i hi,
        fun h i hi => by simpa only [(hw i hi).1, (hw i hi).2] using h i hi⟩
    rw [he]
  next => rfl

def fastForcedPulse (k a c seed : ℕ) : ℕ :=
  (seed ^^^ rotateBits a ((a - k % a) % a) seed) % (2 ^ c)

theorem fastForcedPulse_eq {k a c seed : ℕ} (ha : 0 < a) (hc : c ≤ a) (hs : seed < 2 ^ a) :
    fastForcedPulse k a c seed = forcedPulse k a c seed := by
  refine mask_ext (Nat.mod_lt _ (Nat.two_pow_pos _)) (maskBits_lt _ _) fun r hr => ?_
  simp only [fastForcedPulse, Nat.testBit_mod_two_pow, hr, decide_true, Bool.true_and, Nat.testBit_xor,
    forcedPulse, testBit_maskBits hr]
  rw [testBit_rotateBits (Nat.mod_lt _ ha).le hs (hr.trans_le hc), Nat.add_mod_mod]
  have hm := Nat.mod_lt k ha
  rw [predecessorIndex, show r + (a - k % a) = r + a - k % a by omega]

def fasterCorrection (k a c : ℕ) : ℕ :=
  if c ≤ a then
    (List.range (2 ^ a)).countP fun seed => acceptsFastBits k a c seed (fastForcedPulse k a c seed)
  else
    ((List.range (2 ^ a)).map fun seed =>
      (List.range (2 ^ c)).countP fun pulse => acceptsFastBits k a c seed pulse).sum

theorem fasterCorrection_eq {k a c : ℕ} (ha : 0 < a) (hc : 0 < c) (hk : a + c ≤ k) :
    fasterCorrection k a c = fastCorrection k a c := by
  unfold fasterCorrection fastCorrection
  split
  next hca =>
    apply List.countP_congr
    intro seed hs
    have hp : forcedPulse k a c seed < 2 ^ c := maskBits_lt _ _
    rw [fastForcedPulse_eq ha hca (List.mem_range.mp hs),
      acceptsFastBits_eq ha hc hk seed (forcedPulse k a c seed) hp]
  · unfold numericCorrection
    apply congrArg List.sum
    apply List.map_congr_left
    intro seed _
    apply List.countP_congr
    intro pulse hp
    rw [acceptsFastBits_eq ha hc hk _ _ (List.mem_range.mp hp)]

theorem fasterCorrection_sound {k a c : ℕ} (ha : 0 < a) (hc : 0 < c) (hk : a + c ≤ k) :
    fasterCorrection k a c = Nat.card {w : ZMod k → Bool // duplicateWord k a c w} :=
  (fasterCorrection_eq ha hc hk).trans (fastCorrection_sound ha hc hk)

end A344018

namespace A344018

/-- Number of anchored collision words at the indicated shift which also have a smaller shift. -/
def correctionModel (c a k : ℕ) : ℕ :=
  match c, a with
  | 4, 2 => 4
  | 4, 3 => 2
  | 4, 4 => if k % 2 = 1 then 2 else 0
  | 5, 2 => 8
  | 5, 3 => 4
  | 5, 4 => 4
  | 5, 6 => if k % 3 ≠ 0 then 2 else 0
  | 6, 2 => 16
  | 6, 3 => 8
  | 6, 4 => 8
  | 6, 5 => 2
  | 6, 6 => (if k % 3 ≠ 0 then 4 else 0) + (if k % 2 = 1 then 2 else 0)
  | 6, 8 => if k % 2 = 1 then 2 else 0
  | _, _ => 0

def representative (a r : ℕ) : ℕ := a * (64 / a + 1) + r

theorem representative_ge {a : ℕ} (ha : 0 < a) (r : ℕ) : 64 ≤ representative a r := by
  have h := Nat.mod_add_div 64 a
  have hm := Nat.mod_lt 64 ha
  unfold representative
  rw [Nat.mul_add, Nat.mul_one]
  omega

theorem representative_mod {a r : ℕ} (hr : r < a) : representative a r % a = r := by
  unfold representative
  rw [Nat.mul_add_mod, Nat.mod_eq_of_lt hr]

theorem correctionModel_periodic {k k' a c : ℕ} (hc4 : 4 ≤ c) (hc6 : c ≤ 6)
    (ha : 0 < a) (ha' : a ≤ 2 * (c - 1)) (hr : k % a = k' % a) :
    correctionModel c a k = correctionModel c a k' := by
  have h2 (h : 2 ∣ a) : k % 2 = k' % 2 := by
    have h' : k % a % 2 = k' % a % 2 := congrArg (· % 2) hr
    rwa [Nat.mod_mod_of_dvd k h, Nat.mod_mod_of_dvd k' h] at h'
  have h3 (h : 3 ∣ a) : k % 3 = k' % 3 := by
    have h' : k % a % 3 = k' % a % 3 := congrArg (· % 3) hr
    rwa [Nat.mod_mod_of_dvd k h, Nat.mod_mod_of_dvd k' h] at h'
  interval_cases c <;> interval_cases a <;> simp [correctionModel]
  · rw [h2 (by decide)]
  · rw [h3 (by decide)]
  · rw [h2 (by decide), h3 (by decide)]
  · rw [h2 (by decide)]

end A344018

namespace A344018

set_option maxRecDepth 4096 in
set_option maxHeartbeats 200000000 in
private theorem check_4_1 (r : ℕ) (hr : r < 1) :
    fastCorrection (representative 1 r) 1 4 = correctionModel 4 1 (representative 1 r) := by
  interval_cases r
  decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 200000000 in
private theorem check_4_2 (r : ℕ) (hr : r < 2) :
    fastCorrection (representative 2 r) 2 4 = correctionModel 4 2 (representative 2 r) := by
  interval_cases r <;> decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 200000000 in
private theorem check_4_3 (r : ℕ) (hr : r < 3) :
    fastCorrection (representative 3 r) 3 4 = correctionModel 4 3 (representative 3 r) := by
  interval_cases r <;> decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 200000000 in
private theorem check_4_4 (r : ℕ) (hr : r < 4) :
    fastCorrection (representative 4 r) 4 4 = correctionModel 4 4 (representative 4 r) := by
  interval_cases r <;> decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 200000000 in
private theorem check_4_5 (r : ℕ) (hr : r < 5) :
    fastCorrection (representative 5 r) 5 4 = correctionModel 4 5 (representative 5 r) := by
  interval_cases r <;> decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 200000000 in
private theorem check_4_6 (r : ℕ) (hr : r < 6) :
    fastCorrection (representative 6 r) 6 4 = correctionModel 4 6 (representative 6 r) := by
  interval_cases r <;> decide +kernel

theorem correction_table_4 {a r : ℕ} (ha : 0 < a) (ha' : a ≤ 6) (hr : r < a) :
    fastCorrection (representative a r) a 4 = correctionModel 4 a (representative a r) := by
  interval_cases a
  · exact check_4_1 r hr
  · exact check_4_2 r hr
  · exact check_4_3 r hr
  · exact check_4_4 r hr
  · exact check_4_5 r hr
  · exact check_4_6 r hr

end A344018

namespace A344018

set_option maxRecDepth 4096 in
set_option maxHeartbeats 200000000 in
private theorem check_5_1 (r : ℕ) (hr : r < 1) :
    fastCorrection (representative 1 r) 1 5 = correctionModel 5 1 (representative 1 r) := by
  interval_cases r
  decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 200000000 in
private theorem check_5_2 (r : ℕ) (hr : r < 2) :
    fastCorrection (representative 2 r) 2 5 = correctionModel 5 2 (representative 2 r) := by
  interval_cases r <;> decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 200000000 in
private theorem check_5_3 (r : ℕ) (hr : r < 3) :
    fastCorrection (representative 3 r) 3 5 = correctionModel 5 3 (representative 3 r) := by
  interval_cases r <;> decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 200000000 in
private theorem check_5_4 (r : ℕ) (hr : r < 4) :
    fastCorrection (representative 4 r) 4 5 = correctionModel 5 4 (representative 4 r) := by
  interval_cases r <;> decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 200000000 in
private theorem check_5_5 (r : ℕ) (hr : r < 5) :
    fastCorrection (representative 5 r) 5 5 = correctionModel 5 5 (representative 5 r) := by
  interval_cases r <;> decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 200000000 in
private theorem check_5_6 (r : ℕ) (hr : r < 6) :
    fastCorrection (representative 6 r) 6 5 = correctionModel 5 6 (representative 6 r) := by
  interval_cases r <;> decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 200000000 in
private theorem check_5_7 (r : ℕ) (hr : r < 7) :
    fastCorrection (representative 7 r) 7 5 = correctionModel 5 7 (representative 7 r) := by
  interval_cases r <;> decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 200000000 in
private theorem check_5_8 (r : ℕ) (hr : r < 8) :
    fastCorrection (representative 8 r) 8 5 = correctionModel 5 8 (representative 8 r) := by
  interval_cases r <;> decide +kernel

theorem correction_table_5 {a r : ℕ} (ha : 0 < a) (ha' : a ≤ 8) (hr : r < a) :
    fastCorrection (representative a r) a 5 = correctionModel 5 a (representative a r) := by
  interval_cases a
  · exact check_5_1 r hr
  · exact check_5_2 r hr
  · exact check_5_3 r hr
  · exact check_5_4 r hr
  · exact check_5_5 r hr
  · exact check_5_6 r hr
  · exact check_5_7 r hr
  · exact check_5_8 r hr

end A344018

namespace A344018

set_option maxRecDepth 4096 in
set_option maxHeartbeats 200000000 in
private theorem check_6_1 (r : ℕ) (hr : r < 1) :
    fasterCorrection (representative 1 r) 1 6 = correctionModel 6 1 (representative 1 r) := by
  interval_cases r
  decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 200000000 in
private theorem check_6_2 (r : ℕ) (hr : r < 2) :
    fasterCorrection (representative 2 r) 2 6 = correctionModel 6 2 (representative 2 r) := by
  interval_cases r <;> decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 200000000 in
private theorem check_6_3 (r : ℕ) (hr : r < 3) :
    fasterCorrection (representative 3 r) 3 6 = correctionModel 6 3 (representative 3 r) := by
  interval_cases r <;> decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 200000000 in
private theorem check_6_4 (r : ℕ) (hr : r < 4) :
    fasterCorrection (representative 4 r) 4 6 = correctionModel 6 4 (representative 4 r) := by
  interval_cases r <;> decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 200000000 in
private theorem check_6_5 (r : ℕ) (hr : r < 5) :
    fasterCorrection (representative 5 r) 5 6 = correctionModel 6 5 (representative 5 r) := by
  interval_cases r <;> decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 200000000 in
private theorem check_6_6 (r : ℕ) (hr : r < 6) :
    fasterCorrection (representative 6 r) 6 6 = correctionModel 6 6 (representative 6 r) := by
  interval_cases r <;> decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 200000000 in
private theorem check_6_7 (r : ℕ) (hr : r < 7) :
    fasterCorrection (representative 7 r) 7 6 = correctionModel 6 7 (representative 7 r) := by
  interval_cases r <;> decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 200000000 in
private theorem check_6_8 (r : ℕ) (hr : r < 8) :
    fasterCorrection (representative 8 r) 8 6 = correctionModel 6 8 (representative 8 r) := by
  interval_cases r <;> decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 200000000 in
private theorem check_6_9 (r : ℕ) (hr : r < 9) :
    fasterCorrection (representative 9 r) 9 6 = correctionModel 6 9 (representative 9 r) := by
  interval_cases r <;> decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 200000000 in
private theorem check_6_10 (r : ℕ) (hr : r < 10) :
    fasterCorrection (representative 10 r) 10 6 = correctionModel 6 10 (representative 10 r) := by
  interval_cases r <;> decide +kernel

theorem correction_table_6 {a r : ℕ} (ha : 0 < a) (ha' : a ≤ 10) (hr : r < a) :
    fasterCorrection (representative a r) a 6 = correctionModel 6 a (representative a r) := by
  interval_cases a
  · exact check_6_1 r hr
  · exact check_6_2 r hr
  · exact check_6_3 r hr
  · exact check_6_4 r hr
  · exact check_6_5 r hr
  · exact check_6_6 r hr
  · exact check_6_7 r hr
  · exact check_6_8 r hr
  · exact check_6_9 r hr
  · exact check_6_10 r hr

end A344018

namespace A344018

open scoped BigOperators

def modelTotal (c k : ℕ) : ℕ :=
  match c with
  | 4 => 6 + if k % 2 = 1 then 2 else 0
  | 5 => 16 + if k % 3 ≠ 0 then 2 else 0
  | 6 => 34 + (if k % 3 ≠ 0 then 4 else 0) + if k % 2 = 1 then 4 else 0
  | _ => 0

theorem sum_correctionModel (hc4 : 4 ≤ c) (hc6 : c ≤ 6) (k : ℕ) :
    ∑ a ∈ Finset.Icc 1 (2 * (c - 1)), correctionModel c a k = modelTotal c k := by
  have h4 : Finset.Icc 1 6 = {1, 2, 3, 4, 5, 6} := by decide
  have h5 : Finset.Icc 1 8 = {1, 2, 3, 4, 5, 6, 7, 8} := by decide
  have h6 : Finset.Icc 1 10 = {1, 2, 3, 4, 5, 6, 7, 8, 9, 10} := by decide
  interval_cases c
  · change ∑ a ∈ Finset.Icc 1 6, correctionModel 4 a k = _
    rw [h4]
    simp [correctionModel, modelTotal]
    omega
  · change ∑ a ∈ Finset.Icc 1 8, correctionModel 5 a k = _
    rw [h5]
    simp [correctionModel, modelTotal]
    omega
  · change ∑ a ∈ Finset.Icc 1 10, correctionModel 6 a k = _
    rw [h6]
    by_cases h2 : k % 2 = 1 <;> by_cases h3 : k % 3 ≠ 0 <;>
      simp [correctionModel, modelTotal, h2, h3]

theorem gcd_two_residue (k : ℕ) : k.gcd 2 = if k % 2 = 1 then 1 else 2 := by
  rw [Nat.gcd_comm, Nat.gcd_rec]
  have h := Nat.mod_lt k (show 0 < 2 by decide)
  interval_cases h' : k % 2 <;> decide

theorem gcd_three_residue (k : ℕ) : k.gcd 3 = if k % 3 ≠ 0 then 1 else 3 := by
  rw [Nat.gcd_comm, Nat.gcd_rec]
  have h := Nat.mod_lt k (show 0 < 3 by decide)
  interval_cases h' : k % 3 <;> decide

theorem modelTotal_four (k : ℕ) : (modelTotal 4 k : ℤ) = 10 - 2 * k.gcd 2 := by
  rw [gcd_two_residue]
  by_cases h : k % 2 = 1 <;> simp [modelTotal, h]

theorem modelTotal_five (k : ℕ) : (modelTotal 5 k : ℤ) = 19 - k.gcd 3 := by
  rw [gcd_three_residue]
  by_cases h : k % 3 ≠ 0 <;> simp [modelTotal, h]

theorem modelTotal_six (k : ℕ) : (modelTotal 6 k : ℤ) = 48 - 4 * k.gcd 2 - 2 * k.gcd 3 := by
  rw [gcd_two_residue, gcd_three_residue]
  by_cases h2 : k % 2 = 1 <;> by_cases h3 : k % 3 ≠ 0 <;>
    simp [modelTotal, h2, h3]

def shortShifts (c k : ℕ) : Finset ℕ :=
  (Finset.Icc 1 (2 * (c - 1))).filter fun a => 2 * a < k

theorem shortShifts_eq (c k : ℕ) :
    shortShifts c k = (signedShifts k).filter fun a => a ≤ 2 * (c - 1) := by
  ext a
  simp [shortShifts]
  omega

theorem sum_duplicate_short {k c : ℕ} [NeZero k] (hsmall : 2 * (c - 1) < k) :
    (∑ a ∈ signedShifts k, Nat.card (DuplicateWords k a c)) =
      ∑ a ∈ shortShifts c k, Nat.card (DuplicateWords k a c) := by
  rw [shortShifts_eq]
  symm
  apply Finset.sum_subset (Finset.filter_subset _ _)
  intro a ha hs
  exact card_duplicate_zero ha hsmall (by
    by_contra! hn
    exact hs (Finset.mem_filter.mpr ⟨ha, hn⟩))

theorem shortShifts_eq_Icc {k c : ℕ} (hk : 8 * c - 6 ≤ k) :
    shortShifts c k = Finset.Icc 1 (2 * (c - 1)) := by
  apply Finset.filter_true_of_mem
  intro a ha
  have h := Finset.mem_Icc.mp ha
  omega

end A344018

namespace A344018

open scoped BigOperators

def shortCorrectionEval (c k : ℕ) : ℕ :=
  ((List.range (2*(c-1)+1)).map fun a =>
    if 0 < a ∧ 2 * a < k then fasterCorrection k a c else 0).sum

theorem shortCorrectionEval_sound {c k : ℕ} (hc0 : 0 < c) (hck : 2 * c ≤ k + 1) :
    shortCorrectionEval c k = ∑ a ∈ shortShifts c k, Nat.card (DuplicateWords k a c) := by
  classical
  have hs : shortShifts c k =
      (Finset.range (2*(c-1)+1)).filter (fun a => 0 < a ∧ 2 * a < k) := by
    ext a
    simp [shortShifts]
    omega
  rw [hs, Finset.sum_filter, shortCorrectionEval, ← List.toFinset_range, List.sum_toFinset _ List.nodup_range]
  apply congrArg List.sum
  apply List.map_congr_left
  intro a _
  by_cases ha : 0 < a ∧ 2 * a < k
  · simp only [if_pos ha]
    exact fasterCorrection_sound ha.1 hc0 (by omega)
  · simp only [if_neg ha]

end A344018

namespace A344018

set_option maxRecDepth 4096 in
set_option maxHeartbeats 200000000 in
theorem bottom_correction_four {k : ℕ} (hlo : 8 ≤ k) (hhi : k < 26) :
    shortCorrectionEval 4 k = modelTotal 4 k := by
  interval_cases k <;> decide +kernel

end A344018

namespace A344018

set_option maxRecDepth 4096 in
set_option maxHeartbeats 200000000 in
theorem bottom_correction_five {k : ℕ} (hlo : 11 ≤ k) (hhi : k < 34) :
    shortCorrectionEval 5 k = modelTotal 5 k := by
  interval_cases k <;> decide +kernel

end A344018

namespace A344018

set_option maxRecDepth 4096 in
set_option maxHeartbeats 200000000 in
theorem bottom_correction_six {k : ℕ} (hlo : 15 ≤ k) (hhi : k < 42) :
    shortCorrectionEval 6 k = modelTotal 6 k := by
  interval_cases k <;> decide +kernel

end A344018

namespace A344018

open scoped BigOperators

theorem eventual_duplicate_card {k a c : ℕ} (hc4 : 4 ≤ c) (hc6 : c ≤ 6)
    (ha : 0 < a) (ha' : a ≤ 2 * (c - 1)) (hk : 3 * a + 2 * c ≤ k) :
    Nat.card (DuplicateWords k a c) = correctionModel c a k := by
  let r := k % a
  let k' := representative a r
  have hr : r < a := Nat.mod_lt _ ha
  have hk' := representative_ge ha r
  have hkr : k' % a = k % a := representative_mod hr
  have hc0 : 0 < c := by omega
  have hreq : fasterCorrection k' a c = correctionModel c a k' := by
    interval_cases c
    · rw [fasterCorrection_eq (k := k') (c := 4) ha (by omega) (by omega)]
      exact correction_table_4 ha (by omega) hr
    · rw [fasterCorrection_eq (k := k') (c := 5) ha (by omega) (by omega)]
      exact correction_table_5 ha (by omega) hr
    · exact correction_table_6 ha (by omega) hr
  calc
    _ = numericCorrection k a c := (numericCorrection_sound ha hc0 (by omega)).symm
    _ = numericCorrection k' a c := numericCorrection_periodic ha hc0 (by omega) (by omega) hkr.symm
    _ = fastCorrection k' a c := (fastCorrection_eq ha hc0 (by omega)).symm
    _ = fasterCorrection k' a c := (fasterCorrection_eq ha hc0 (by omega)).symm
    _ = correctionModel c a k' := hreq
    _ = correctionModel c a k := correctionModel_periodic hc4 hc6 ha ha' hkr

theorem eventual_correction_total {k c : ℕ} [NeZero k] (hc4 : 4 ≤ c) (hc6 : c ≤ 6)
    (hk : 8 * c - 6 ≤ k) :
    (∑ a ∈ signedShifts k, Nat.card (DuplicateWords k a c)) = modelTotal c k := by
  rw [sum_duplicate_short (k := k) (c := c) (by omega), shortShifts_eq_Icc hk,
    ← sum_correctionModel hc4 hc6 k]
  refine Finset.sum_congr rfl fun a ha => ?_
  obtain ⟨ha1, ha2⟩ := Finset.mem_Icc.mp ha
  exact eventual_duplicate_card hc4 hc6 (by omega) ha2 (by omega)

theorem correction_total_four {k : ℕ} [NeZero k] (hk : 8 ≤ k) :
    (∑ a ∈ signedShifts k, Nat.card (DuplicateWords k a 4)) = modelTotal 4 k := by
  by_cases h : 26 ≤ k
  · exact eventual_correction_total (c := 4) (by decide) (by decide) h
  rw [sum_duplicate_short (k := k) (c := 4) (by omega),
    ← shortCorrectionEval_sound (k := k) (c := 4) (by decide) (by omega)]
  exact bottom_correction_four hk (by omega)

theorem correction_total_five {k : ℕ} [NeZero k] (hk : 11 ≤ k) :
    (∑ a ∈ signedShifts k, Nat.card (DuplicateWords k a 5)) = modelTotal 5 k := by
  by_cases h : 34 ≤ k
  · exact eventual_correction_total (c := 5) (by decide) (by decide) h
  rw [sum_duplicate_short (k := k) (c := 5) (by omega),
    ← shortCorrectionEval_sound (k := k) (c := 5) (by decide) (by omega)]
  exact bottom_correction_five hk (by omega)

theorem correction_total_six {k : ℕ} [NeZero k] (hk : 15 ≤ k) :
    (∑ a ∈ signedShifts k, Nat.card (DuplicateWords k a 6)) = modelTotal 6 k := by
  by_cases h : 42 ≤ k
  · exact eventual_correction_total (c := 6) (by decide) (by decide) h
  rw [sum_duplicate_short (k := k) (c := 6) (by omega),
    ← shortCorrectionEval_sound (k := k) (c := 6) (by decide) (by omega)]
  exact bottom_correction_six hk (by omega)

end A344018

namespace A344018

open scoped BigOperators
open OMA.S_oeis_a344018 (T L A346018 window)

def GoodWords (k c : ℕ) := {w : Word k // DistinctWindows c w}

noncomputable def splitPrimitive (k c : ℕ) :
    PrimitiveWords k ≃ GoodWords k c ⊕ BadWords k c := by
  classical
  let q : PrimitiveWords k → Prop := fun w => DistinctWindows c w.val
  refine (Equiv.sumCompl q).symm.trans (Equiv.sumCongr ?_ ?_)
  · exact
      { toFun := fun w => ⟨w.val.val, w.property⟩
        invFun := fun w => ⟨⟨w.val, distinctWindows_primitive w.property⟩, w.property⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
  · exact
      { toFun := fun w => ⟨w.val.val, w.val.property, w.property⟩
        invFun := fun w => ⟨⟨w.val, w.property.1⟩, w.property.2⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }

theorem primitive_card_eq_good_add_bad {k c : ℕ} [NeZero k] :
    primitiveCard k = Nat.card (GoodWords k c) + Nat.card (BadWords k c) := by
  let _ : Finite (GoodWords k c) := by unfold GoodWords; infer_instance
  let _ : Finite (BadWords k c) := by unfold BadWords; infer_instance
  unfold primitiveCard
  rw [Nat.card_congr (splitPrimitive k c), Nat.card_sum]

private def ofFin {k : ℕ} [NeZero k] (w : Fin k → Bool) : Word k :=
  fun x => w ⟨x.val, ZMod.val_lt x⟩

private def toFin {k : ℕ} (w : Word k) (i : Fin k) : Bool := w (i.val : ZMod k)

theorem window_injective_iff {k c : ℕ} [NeZero k] (w : Fin k → Bool) :
    Function.Injective (window (k - c) k w) ↔ DistinctWindows c (ofFin w) := by
  have hv (x : ZMod k) (j : ℕ) : (x + (j : ZMod k)).val = (x.val + j) % k := by
    calc
      _ = (((x.val + j : ℕ) : ZMod k)).val := by rw [Nat.cast_add, ZMod.natCast_zmod_val]
      _ = _ := ZMod.val_natCast _ _
  constructor
  · intro h x y he
    have hi : (⟨x.val,ZMod.val_lt x⟩ : Fin k) = ⟨y.val,ZMod.val_lt y⟩ := by
      apply h
      funext j
      simpa only [window, ofFin, hv] using he j.val j.isLt
    exact (ZMod.natCast_zmod_val x).symm.trans
      ((congrArg (fun i : Fin k => (i.val : ZMod k)) hi).trans (ZMod.natCast_zmod_val y))
  · intro h x y he
    apply Fin.ext
    have hc : (x.val : ZMod k) = (y.val : ZMod k) := by
      apply h
      intro j hj
      simpa only [window, ofFin, hv, ZMod.val_natCast_of_lt x.isLt,
        ZMod.val_natCast_of_lt y.isLt] using congrFun he ⟨j, hj⟩
    simpa [ZMod.val_natCast_of_lt x.isLt, ZMod.val_natCast_of_lt y.isLt] using congrArg ZMod.val hc

def goodWordsEquiv {k c : ℕ} [NeZero k] :
    {w : Fin k → Bool // Function.Injective (window (k - c) k w)} ≃ GoodWords k c := by
  have hl (w : Fin k → Bool) : toFin (ofFin w) = w := by
    funext i
    simp [toFin, ofFin, ZMod.val_natCast_of_lt i.isLt]
  have hr (w : Word k) : ofFin (toFin w) = w := by
    funext x
    simp [toFin, ofFin]
  exact
    { toFun := fun w => ⟨ofFin w.val, (window_injective_iff w.val).mp w.property⟩
      invFun := fun w => ⟨toFin w.val, (window_injective_iff (toFin w.val)).mpr
        (by rw [hr]; exact w.property)⟩
      left_inv := fun w => Subtype.ext (hl w.val)
      right_inv := fun w => Subtype.ext (hr w.val) }

theorem T_eq_good_div {k c : ℕ} [NeZero k] : T (k - c) k = Nat.card (GoodWords k c) / k := by
  unfold T
  rw [← Nat.card_coe_set_eq]
  exact congrArg (fun x : ℕ => x / k) (Nat.card_congr (goodWordsEquiv (k := k) (c := c)))

theorem eligible_eq_A346018 (k c : ℕ) (hc : 0 < c) :
    (eligibleShifts k c).card = A346018 k (c - 1) := by
  unfold eligibleShifts A346018
  congr 1
  ext a
  simp only [Finset.mem_filter]
  rw [Nat.gcd_comm k a]
  exact and_congr_right fun _ => by omega

theorem sum_anchored {k c : ℕ} [NeZero k] (hc : 2 ≤ c) (hkc : 2 * c ≤ k + 1) :
    (∑ a ∈ signedShifts k, Nat.card (AnchoredWords k a c)) =
      2 ^ (c - 2) * (eligibleShifts k c).card := by
  classical
  have hk := Nat.pos_of_ne_zero (NeZero.ne k)
  simp_rw [fixedShift_card (by omega : 0 < c) (by omega : c ≤ k)]
  rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, card_eligibleShifts hk hkc,
    show c - 1 = c - 2 + 1 by omega, pow_succ]
  ac_rfl

theorem exact_from_correction {k c : ℕ} [NeZero k] (hc : 2 ≤ c) (hkc : 2 * c ≤ k + 1)
    (hcor : (∑ a ∈ signedShifts k, Nat.card (DuplicateWords k a c)) = modelTotal c k) :
    (T (k - c) k : ℤ) = L k - 2 ^ (c - 2) * A346018 k (c - 1) + modelTotal c k := by
  classical
  have hk := Nat.pos_of_ne_zero (NeZero.ne k)
  have hsum := sum_anchored (k := k) hc hkc
  rw [eligible_eq_A346018 k c (by omega)] at hsum
  simp_rw [card_splitAnchored] at hsum
  rw [Finset.sum_add_distrib, hcor] at hsum
  have hp := primitive_card_eq_good_add_bad (k := k) (c := c)
  rw [card_badWords (by omega : 0 < c) (by omega : c ≤ k) (by omega : 2 * (c - 1) < k)] at hp
  have hpdiv := congrArg (fun d : ℕ => d / k) hp
  rw [Nat.add_mul_div_left _ _ hk, ← T_eq_good_div] at hpdiv
  have hL : L k = (primitiveCard k / k : ℕ) := by
    rw [L, Int.natCast_ediv, primitiveCard_moebius hk]
  have hz := congrArg (fun n : ℕ => (n : ℤ)) hpdiv
  have hsumZ := congrArg (fun n : ℕ => (n : ℤ)) hsum
  push_cast at hz hsumZ
  rw [hL, Int.natCast_ediv]
  linarith only [hz, hsumZ]

end A344018

namespace OMA.S_oeis_a344018

open A344018

theorem result :
    (∀ k : ℕ, 8 ≤ k →
      (T (k - 4) k : ℤ) = L k - 4 * A346018 k 3 - 2 * Nat.gcd k 2 + 10) ∧
    (∀ k : ℕ, 11 ≤ k →
      (T (k - 5) k : ℤ) = L k - 8 * A346018 k 4 - Nat.gcd k 3 + 19) ∧
    (∀ k : ℕ, 15 ≤ k →
      (T (k - 6) k : ℤ) = L k - 16 * A346018 k 5 - 4 * Nat.gcd k 2 - 2 * Nat.gcd k 3 + 48) := by
  refine ⟨?_, ?_, ?_⟩
  · intro k hk
    let _ : NeZero k := ⟨by omega⟩
    have h := exact_from_correction (k := k) (c := 4) (by decide) (by omega) (correction_total_four hk)
    norm_num at h
    rw [modelTotal_four] at h
    linarith
  · intro k hk
    let _ : NeZero k := ⟨by omega⟩
    have h := exact_from_correction (k := k) (c := 5) (by decide) (by omega) (correction_total_five hk)
    norm_num at h
    rw [modelTotal_five] at h
    linarith
  · intro k hk
    let _ : NeZero k := ⟨by omega⟩
    have h := exact_from_correction (k := k) (c := 6) (by decide) (by omega) (correction_total_six hk)
    norm_num at h
    rw [modelTotal_six] at h
    linarith

end OMA.S_oeis_a344018

theorem OMA.solution : OMA.R_oeis_a344018_R1.H3 :=
  OMA.S_oeis_a344018.result.2.2
