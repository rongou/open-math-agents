import OMAReductions.R_Erdos949_erdos_949_R2
import Mathlib
import Mathlib.Analysis.Real.Cardinality
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dimension.Free
import Mathlib.SetTheory.Cardinal.Rat
import Mathlib.Order.Zorn
import Mathlib.Tactic.Ring

-- Credit: @longvvy

/-!
# Erdős 949 with few full translation fibres

The regular-cardinal argument and the restriction to a rational subspace below
are adapted from @MBimrose, proofs/Erdos949.erdos_949.R3.H2.lean on origin/main.
The Erdos949Regular argument is by Dominik-O22/erdos949-regular, commit
28b52891590664d8e0c23e079aa73687eb366cf1, under the Apache License 2.0.
Here we retain the general vector-space theorem and combine the subspace
cases into a single lemma for every regular cardinal up to the continuum.

The new argument in E949Blocks handles the singular case by bounding
neighbourhoods on good sets, first in each translate, then globally.
-/

open Cardinal Set

universe u

namespace Erdos949Regular

variable {V : Type u} [AddCommGroup V] [Module ℚ V]

/-- Every set avoiding `S` together with all its pairwise sums and doubles is small. -/
def NoGood (S : Set V) : Prop :=
  ∀ A : Set V, (∀ a ∈ A, a ∉ S) → (∀ a ∈ A, ∀ b ∈ A, a + b ∉ S) → #A < #V

def SumFree (S : Set V) : Prop := ∀ a ∈ S, ∀ b ∈ S, a + b ∉ S

/-- Greedy construction: if small sets inside `C` can always be extended, there is a large good set. -/
lemma greedy (S C : Set V) (hg : NoGood S) (hC : ∀ x ∈ C, x ∉ S) (hC2 : ∀ x ∈ C, x + x ∉ S)
    (hext : ∀ X : Set V, #X < #V → ∃ x ∈ C, x ∉ X ∧ ∀ y ∈ X, y ∈ C → x + y ∉ S) : False := by
  obtain ⟨A, ⟨hAC, hA⟩, hmax⟩ := zorn_subset {A : Set V | A ⊆ C ∧ ∀ a ∈ A, ∀ b ∈ A, a + b ∉ S} (by
    intro c hc hch
    refine ⟨⋃₀ c, ⟨sUnion_subset fun B hB => (hc hB).1, ?_⟩, fun B hB => subset_sUnion_of_mem hB⟩
    rintro a ⟨B, hB, ha⟩ b ⟨B', hB', hb⟩
    rcases hch.total hB hB' with h | h
    · exact (hc hB').2 a (h ha) b hb
    · exact (hc hB).2 a ha b (h hb))
  obtain ⟨x, hxC, hxA, hx⟩ := hext A (hg A (fun a ha => hC a (hAC ha)) hA)
  apply hxA
  refine hmax (y := insert x A) ⟨insert_subset hxC hAC, ?_⟩ (subset_insert _ _) (mem_insert _ _)
  rintro a (rfl | ha) b (rfl | hb)
  · exact hC2 _ hxC
  · exact hx b hb (hAC hb)
  · rw [add_comm]; exact hx a ha (hAC ha)
  · exact hA a ha b hb

section Closure

variable (hreg : (#V).IsRegular) (hunc : ℵ₀ < #V)
include hreg hunc

lemma card_span_lt (X : Set V) (hX : #X < #V) : #(Submodule.span ℚ X) < #V := by
  have h1 : #(Submodule.span ℚ X) ≤ max (#X) ℵ₀ := by
    have hs : Function.Surjective (fun f : X →₀ ℚ => (⟨Finsupp.linearCombination ℚ (fun x : X => (x : V)) f, by
        exact (Finsupp.mem_span_iff_linearCombination ℚ X _).2 ⟨f, rfl⟩⟩ : Submodule.span ℚ X)) := by
      rintro ⟨y, hy⟩
      rw [Finsupp.mem_span_iff_linearCombination] at hy
      obtain ⟨f, hf⟩ := hy
      exact ⟨f, Subtype.ext hf⟩
    refine (mk_le_of_surjective hs).trans ?_
    rcases isEmpty_or_nonempty X with he | hne
    · have : #(X →₀ ℚ) ≤ ℵ₀ := by
        have : Unique (X →₀ ℚ) := inferInstance
        rw [mk_eq_one]; exact one_le_aleph0
      exact this.trans (le_max_right _ _)
    · rw [mk_finsupp_lift_of_infinite']
      simp
  exact h1.trans_lt (max_lt hX hunc)

lemma card_biUnion_lt {ι : Type u} (s : Set ι) (f : ι → Set V) (hs : #s < #V) (hf : ∀ i ∈ s, #(f i) < #V) :
    #(⋃ i ∈ s, f i : Set V) < #V := by
  rw [biUnion_eq_iUnion]
  refine (mk_iUnion_le_sum_mk).trans_lt ?_
  apply sum_lt_of_isRegular hreg hs
  intro i; exact hf i i.2

lemma card_iUnion_nat_lt (f : ℕ → Set V) (hf : ∀ i, #(f i) < #V) : #(⋃ i, f i : Set V) < #V := by
  have : (⋃ i, f i) = ⋃ i : ULift.{u} ℕ, f i.down := by
    ext x; simp only [mem_iUnion]; exact ⟨fun ⟨i, h⟩ => ⟨⟨i⟩, h⟩, fun ⟨i, h⟩ => ⟨i.down, h⟩⟩
  rw [this]
  refine (mk_iUnion_le_sum_mk).trans_lt ?_
  apply sum_lt_of_isRegular hreg (by simpa using hunc)
  intro i; exact hf _

lemma card_union_lt (A B : Set V) (hA : #A < #V) (hB : #B < #V) : #(A ∪ B : Set V) < #V :=
  (mk_union_le A B).trans_lt (add_lt_of_lt hunc.le hA hB)

/-- Small sets lie in small subspaces closed under a small-valued operation. -/
lemma exists_closed (E : V → Set V) (hE : ∀ z, #(E z) < #V) (X : Set V) (hX : #X < #V) :
    ∃ W : Submodule ℚ V, X ⊆ W ∧ #W < #V ∧ ∀ z ∈ W, E z ⊆ W := by
  let step : Set V → Set V := fun Y => Submodule.span ℚ (Y ∪ ⋃ z ∈ Y, E z)
  let Wn : ℕ → Set V := fun n => step^[n] X
  have hmono : ∀ Y, Y ⊆ step Y := fun Y => (subset_union_left).trans Submodule.subset_span
  have hsucc : ∀ n, Wn (n + 1) = step (Wn n) := fun n => Function.iterate_succ_apply' step n X
  have hm : Monotone Wn := monotone_nat_of_le_succ fun n => by rw [hsucc]; exact hmono _
  have hcard : ∀ n, #(Wn n) < #V := by
    intro n
    induction n with
    | zero => exact hX
    | succ n ih =>
      rw [hsucc]
      exact card_span_lt hreg hunc _ (card_union_lt hreg hunc _ _ ih (card_biUnion_lt hreg hunc _ _ ih fun i _ => hE i))
  let W : Submodule ℚ V :=
    { carrier := ⋃ n, Wn n
      zero_mem' := mem_iUnion.2 ⟨1, by rw [hsucc]; exact Submodule.zero_mem _⟩
      add_mem' := by
        intro a b ha hb
        obtain ⟨n, hn⟩ := mem_iUnion.1 ha
        obtain ⟨m, hm'⟩ := mem_iUnion.1 hb
        refine mem_iUnion.2 ⟨max n m + 1, ?_⟩
        rw [hsucc]
        exact Submodule.add_mem _ (hmono _ (hm (le_max_left n m) hn)) (hmono _ (hm (le_max_right n m) hm'))
      smul_mem' := by
        intro c a ha
        obtain ⟨n, hn⟩ := mem_iUnion.1 ha
        refine mem_iUnion.2 ⟨n + 1, ?_⟩
        rw [hsucc]
        exact Submodule.smul_mem _ _ (hmono _ hn) }
  refine ⟨W, subset_iUnion Wn 0, card_iUnion_nat_lt hreg hunc Wn hcard, ?_⟩
  intro z hz y hy
  obtain ⟨n, hn⟩ := mem_iUnion.1 hz
  refine mem_iUnion.2 ⟨n + 1, ?_⟩
  rw [hsucc]
  exact Submodule.subset_span (Or.inr (mem_biUnion hn hy))

end Closure

/-- A set closed under midpoints and containing `0` and `d` contains the dyadic multiples of `d` in between. -/
lemma dyadic_mem (D : Set V) (hmid : ∀ x ∈ D, ∀ y ∈ D, (1 / 2 : ℚ) • (x + y) ∈ D) (d : V) (h0 : (0 : V) ∈ D) (hd : d ∈ D) :
    ∀ n k : ℕ, k ≤ 2 ^ n → ((k : ℚ) / 2 ^ n) • d ∈ D := by
  intro n
  induction n with
  | zero =>
    intro k hk
    interval_cases k
    · simpa using h0
    · simpa using hd
  | succ n ih =>
    intro k hk
    rcases Nat.even_or_odd' k with ⟨m, rfl | rfl⟩
    · have := ih m (by rw [pow_succ] at hk; omega)
      convert this using 2
      push_cast; rw [pow_succ]; field_simp
    · have h1 := ih m (by rw [pow_succ] at hk; omega)
      have h2 := ih (m + 1) (by rw [pow_succ] at hk; omega)
      have := hmid _ h1 _ h2
      convert this using 1
      rw [← add_smul, smul_smul]
      congr 1
      push_cast; rw [pow_succ]; field_simp; ring

/-- Missing midpoints. -/
def Ez (S : Set V) (z : V) : Set V := {b | b ∈ S ∧ b + z ∈ S ∧ b + (1 / 2 : ℚ) • z ∉ S}

def Brl (S : Set V) (r : ℚ) (l : V) : Set V := {a | a ∉ S ∧ a + a ∉ S ∧ a + l ∈ S ∧ r • (a - l) ∈ S}

/-- The fibre of `S` over the line through `e`, scaled by `q`. -/
def Xq (S : Set V) (W : Submodule ℚ V) (e : V) (q : ℚ) : Set V := {y | y ∈ W ∧ q • (e + y) ∈ S}

lemma half_add_half (z : V) : (1 / 2 : ℚ) • z + (1 / 2 : ℚ) • z = z := by rw [← add_smul]; norm_num

lemma Ez_small (S : Set V) (hS : SumFree S) (hg : NoGood S) (z : V) : #(Ez S z) < #V := by
  have hinj : Function.Injective (fun b : V => b + (1 / 2 : ℚ) • z) := add_left_injective _
  rw [← mk_image_eq (s := Ez S z) hinj]
  apply hg
  · rintro _ ⟨b, hb, rfl⟩; exact hb.2.2
  · rintro _ ⟨b, hb, rfl⟩ _ ⟨b', hb', rfl⟩
    have := hS b hb.1 (b' + z) hb'.2.1
    rwa [show b + (1 / 2 : ℚ) • z + (b' + (1 / 2 : ℚ) • z) = b + (b' + z) by module]

/-- Midpoint-closedness of the fibres. -/
lemma Xq_mid (S : Set V) (W : Submodule ℚ V) (hE : ∀ z ∈ W, Ez S z ⊆ W) (e : V) (he : e ∉ W) (q : ℚ) (hq : q ≠ 0) :
    ∀ x ∈ Xq S W e q, ∀ y ∈ Xq S W e q, (1 / 2 : ℚ) • (x + y) ∈ Xq S W e q := by
  rintro x ⟨hx, hxS⟩ y ⟨hy, hyS⟩
  refine ⟨W.smul_mem _ (W.add_mem hx hy), ?_⟩
  by_contra hc
  have hz : q • (y - x) ∈ W := W.smul_mem _ (W.sub_mem hy hx)
  have hb : q • (e + x) ∈ Ez S (q • (y - x)) := by
    refine ⟨hxS, ?_, ?_⟩
    · convert hyS using 1; module
    · convert hc using 2; module
  have hbW := hE _ hz hb
  apply he
  have : e = q⁻¹ • (q • (e + x)) - x := by rw [smul_smul, inv_mul_cancel₀ hq, one_smul]; abel
  rw [this]
  exact W.sub_mem (W.smul_mem _ hbW) hx

/-- If `d` is a difference of two elements of `X_q`, then no dyadic multiple of `q • d` in between lies in `S`. -/
lemma diff_not_mem (S : Set V) (hS : SumFree S) (W : Submodule ℚ V) (hE : ∀ z ∈ W, Ez S z ⊆ W) (e : V) (he : e ∉ W) (q : ℚ)
    (hq : q ≠ 0) (x y : V) (hx : x ∈ Xq S W e q) (hy : y ∈ Xq S W e q) (n k : ℕ) (hk : k ≤ 2 ^ n) :
    q • (((k : ℚ) / 2 ^ n) • (x - y)) ∉ S := by
  intro hs
  -- the points `y + t (x - y)` stay in `X_q`
  have hmem : y + ((k : ℚ) / 2 ^ n) • (x - y) ∈ Xq S W e q := by
    have := dyadic_mem (V := V) {v | y + v ∈ Xq S W e q} (by
      intro u hu v hv
      have := Xq_mid S W hE e he q hq _ hu _ hv
      simp only [mem_setOf_eq]
      convert this using 1; module) (x - y) (by simpa using hy) (by simpa using hx) n k hk
    exact this
  refine hS _ hs _ hy.2 ?_
  convert hmem.2 using 1; module

section Main

variable (S : Set V) (hS : SumFree S) (hg : NoGood S) (hreg : (#V).IsRegular) (hunc : ℵ₀ < #V)
include hS hg hreg hunc

lemma not_subset_of_small (B : Set V) (hB : ¬ #B < #V) (W : Submodule ℚ V) (hW : #W < #V) : ∃ a ∈ B, a ∉ W := by
  by_contra hc
  push Not at hc
  exact hB ((mk_le_mk_of_subset (show B ⊆ (W : Set V) from hc)).trans_lt hW)

/-- Lemma 2 for `r = k/2^n ≤ 1`. -/
lemma Brl_small_le (n k : ℕ) (hk : k ≤ 2 ^ n) (l : V) : #(Brl S ((k : ℚ) / 2 ^ n) l) < #V := by
  by_contra hB
  refine greedy S (Brl S ((k : ℚ) / 2 ^ n) l) hg (fun x hx => hx.1) (fun x hx => hx.2.1) ?_
  intro X hX
  obtain ⟨W, hXW, hW, hE⟩ := exists_closed hreg hunc (Ez S) (Ez_small S hS hg) (insert l X) (by
    rw [insert_eq]
    exact card_union_lt hreg hunc _ _ (by rw [mk_singleton]; exact one_lt_aleph0.trans hunc) hX)
  obtain ⟨a, ha, haW⟩ := not_subset_of_small S hS hg hreg hunc _ hB W hW
  have hlW : l ∈ W := hXW (mem_insert _ _)
  refine ⟨a, ha, fun h => haW (hXW (mem_insert_of_mem _ h)), ?_⟩
  intro y hyX hy hsum
  have hyW : y ∈ W := hXW (mem_insert_of_mem _ hyX)
  have hbW : a + l ∉ W := fun h => haW (by simpa using W.sub_mem h hlW)
  -- fibre over `e = a + l` with `q = 1`
  have h0 : (0 : V) ∈ Xq S W (a + l) 1 := ⟨W.zero_mem, by simpa using ha.2.2.1⟩
  have h1 : y - l ∈ Xq S W (a + l) 1 := ⟨W.sub_mem hyW hlW, by convert hsum using 1; module⟩
  have := diff_not_mem S hS W hE (a + l) hbW 1 one_ne_zero _ _ h1 h0 n k hk
  apply this
  simpa using hy.2.2.2

/-- Subspaces closed for the missing midpoints and for `B(2^{-n}, l)`, and large enough for the fibres to be nonempty. -/
lemma exists_nice : ∃ Z : Set V, #Z < #V ∧ ∀ W : Submodule ℚ V, Z ⊆ W → (∀ z ∈ W, Ez S z ⊆ W) → #W < #V →
    ∀ J : ℕ, ∀ e ∉ W, ∃ u ∈ W, (2 ^ J : ℚ) • (e + u) ∈ S := by
  -- `S` is nonempty
  have hne : S.Nonempty := by
    by_contra he
    rw [not_nonempty_iff_eq_empty] at he
    have := hg univ (by simp [he]) (by simp [he])
    rw [mk_univ] at this
    exact lt_irrefl _ this
  obtain ⟨s₀, hs₀⟩ := hne
  have key : ∀ J : ℕ, ∃ Z : Set V, #Z < #V ∧ ∀ W : Submodule ℚ V, Z ⊆ W → (∀ z ∈ W, Ez S z ⊆ W) → #W < #V → ∀ e ∉ W,
      ∃ u ∈ W, (2 ^ J : ℚ) • (e + u) ∈ S := by
    intro J
    by_contra hc
    push Not at hc
    refine greedy S {x | x ∉ S ∧ x + x ∉ S} hg (fun x hx => hx.1) (fun x hx => hx.2) ?_
    intro X hX
    obtain ⟨W, hXW, hE, hW, e, he, hu⟩ := hc (insert s₀ X) (by
      rw [insert_eq]
      exact card_union_lt hreg hunc _ _ (by rw [mk_singleton]; exact one_lt_aleph0.trans hunc) hX)
    have h2 : (2 ^ J : ℚ) ≠ 0 := by positivity
    have hs₀W : s₀ ∈ W := hXW (mem_insert _ _)
    -- a point whose double is not in `S`
    obtain ⟨u, huW, hu2⟩ : ∃ u ∈ W, (2 ^ J : ℚ) • (e + u) + (2 ^ J : ℚ) • (e + u) ∉ S := by
      by_contra hall
      push Not at hall
      have a1 := hall 0 W.zero_mem
      have a2 := hall ((2 ^ J * 2 : ℚ)⁻¹ • s₀) (W.smul_mem _ hs₀W)
      refine hS _ a1 _ hs₀ ?_
      have h3 : (2 ^ J : ℚ) • ((2 ^ J * 2 : ℚ)⁻¹ • s₀) = (1 / 2 : ℚ) • s₀ := by
        rw [smul_smul]; congr 1; field_simp
      rw [smul_add (2 ^ J : ℚ) e ((2 ^ J * 2 : ℚ)⁻¹ • s₀), h3] at a2
      rw [smul_add (2 ^ J : ℚ) e 0, smul_zero, add_zero]
      convert a2 using 1
      generalize (2 ^ J : ℚ) • e = w
      module
    refine ⟨(2 ^ J : ℚ) • (e + u), ⟨hu u huW, hu2⟩, ?_, ?_⟩
    · intro hx
      have hxW := hXW (mem_insert_of_mem _ hx)
      apply he
      have : e = (2 ^ J : ℚ)⁻¹ • ((2 ^ J : ℚ) • (e + u)) - u := by rw [smul_smul, inv_mul_cancel₀ h2, one_smul]; abel
      rw [this]
      exact W.sub_mem (W.smul_mem _ hxW) huW
    · intro y hy _ hsum
      have hyW := hXW (mem_insert_of_mem _ hy)
      refine hu (u + (2 ^ J : ℚ)⁻¹ • y) (W.add_mem huW (W.smul_mem _ hyW)) ?_
      convert hsum using 1
      rw [← add_assoc, smul_add (2 ^ J : ℚ) (e + u), smul_smul, mul_inv_cancel₀ h2, one_smul]
  choose Z hZ hZW using key
  exact ⟨⋃ J, Z J, card_iUnion_nat_lt hreg hunc Z hZ, fun W hW hE hc J => hZW J W ((subset_iUnion Z J).trans hW) hE hc⟩

omit hS hg hreg hunc in
/-- The midpoint rule between fibres of different scales. -/
lemma rule (W : Submodule ℚ V) (e : V) (he : e ∉ W) (q q' : ℚ) (hq : q ≠ 0) (hB : ∀ l ∈ W, Brl S (q' / q) l ⊆ W)
    (y z : V) (hy : y ∈ Xq S W e q) (hz : z ∈ Xq S W e q') :
    (1 / 2 : ℚ) • (y + z) ∈ Xq S W e q ∪ Xq S W e (2 * q) := by
  have hm : (1 / 2 : ℚ) • (y + z) ∈ W := W.smul_mem _ (W.add_mem hy.1 hz.1)
  by_contra hc
  rw [mem_union, not_or] at hc
  have hl : (q / 2 : ℚ) • (y - z) ∈ W := W.smul_mem _ (W.sub_mem hy.1 hz.1)
  have ha : q • (e + (1 / 2 : ℚ) • (y + z)) ∈ Brl S (q' / q) ((q / 2 : ℚ) • (y - z)) := by
    refine ⟨fun h => hc.1 ⟨hm, h⟩, fun h => hc.2 ⟨hm, ?_⟩, ?_, ?_⟩
    · convert h using 1; module
    · convert hy.2 using 1; module
    · have h1 : q • (e + (1 / 2 : ℚ) • (y + z)) - (q / 2 : ℚ) • (y - z) = q • (e + z) := by module
      rw [h1, smul_smul, div_mul_cancel₀ _ hq]
      exact hz.2
  have haW := hB _ hl ha
  apply he
  have : e = q⁻¹ • (q • (e + (1 / 2 : ℚ) • (y + z))) - (1 / 2 : ℚ) • (y + z) := by
    rw [smul_smul, inv_mul_cancel₀ hq, one_smul]; abel
  rw [this]
  exact W.sub_mem (W.smul_mem _ haW) hm

omit [Module ℚ V] hS hg hreg hunc in
/-- Two of three equally spaced points lie in the same set. -/
lemma pigeon (X Y : Set V) (p d : V) (h0 : p ∈ X ∪ Y) (h1 : p + d ∈ X ∪ Y) (h2 : p + d + d ∈ X ∪ Y) :
    ∃ a b : V, ((a ∈ X ∧ b ∈ X) ∨ (a ∈ Y ∧ b ∈ Y)) ∧ (a - b = d ∨ a - b = d + d) := by
  rcases h0 with h0 | h0 <;> rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2
  · exact ⟨p + d, p, Or.inl ⟨h1, h0⟩, Or.inl (by abel)⟩
  · exact ⟨p + d, p, Or.inl ⟨h1, h0⟩, Or.inl (by abel)⟩
  · exact ⟨p + d + d, p, Or.inl ⟨h2, h0⟩, Or.inr (by abel)⟩
  · exact ⟨p + d + d, p + d, Or.inr ⟨h2, h1⟩, Or.inl (by abel)⟩
  · exact ⟨p + d + d, p + d, Or.inl ⟨h2, h1⟩, Or.inl (by abel)⟩
  · exact ⟨p + d + d, p, Or.inr ⟨h2, h0⟩, Or.inr (by abel)⟩
  · exact ⟨p + d, p, Or.inr ⟨h1, h0⟩, Or.inl (by abel)⟩
  · exact ⟨p + d, p, Or.inr ⟨h1, h0⟩, Or.inl (by abel)⟩

/-- A small subspace closed for everything proved small so far. `All` collects the pairs `(n, k)` allowed for `B(k/2^n, l)`. -/
lemma exists_nice_closed (All : ℕ → ℕ → Prop) (hAll : ∀ n k, All n k → ∀ l, #(Brl S ((k : ℚ) / 2 ^ n) l) < #V) (X : Set V)
    (hX : #X < #V) :
    ∃ W : Submodule ℚ V, X ⊆ W ∧ #W < #V ∧ (∀ z ∈ W, Ez S z ⊆ W) ∧
      (∀ n k, All n k → ∀ l ∈ W, Brl S ((k : ℚ) / 2 ^ n) l ⊆ W) ∧
      (∀ J : ℕ, ∀ e ∉ W, ∃ u ∈ W, (2 ^ J : ℚ) • (e + u) ∈ S) := by
  classical
  obtain ⟨Z, hZ, hZW⟩ := exists_nice S hS hg hreg hunc
  obtain ⟨W, hXW, hW, hE⟩ := exists_closed hreg hunc
    (fun z => Ez S z ∪ ⋃ n : ℕ, ⋃ k : ℕ, if All n k then Brl S ((k : ℚ) / 2 ^ n) z else ∅) (by
      intro z
      refine card_union_lt hreg hunc _ _ (Ez_small S hS hg z) ?_
      refine card_iUnion_nat_lt hreg hunc _ fun n => card_iUnion_nat_lt hreg hunc _ fun k => ?_
      split_ifs with h
      · exact hAll n k h z
      · simpa using (pos_of_gt hunc)) (Z ∪ X) (card_union_lt hreg hunc _ _ hZ hX)
  have hE1 : ∀ z ∈ W, Ez S z ⊆ W := fun z hz => subset_union_left.trans (hE z hz)
  refine ⟨W, subset_union_right.trans hXW, hW, hE1, ?_, hZW W (subset_union_left.trans hXW) hE1 hW⟩
  intro n k h l hl b hb
  apply hE l hl
  right
  refine mem_iUnion.2 ⟨n, mem_iUnion.2 ⟨k, ?_⟩⟩
  rw [if_pos h]; exact hb

/-- Dyadic multiples of differences in the fibre over an element of `S` avoid `S`. -/
lemma mult_not_mem (W : Submodule ℚ V) (hE : ∀ z ∈ W, Ez S z ⊆ W)
    (hB : ∀ n k : ℕ, k ≤ 2 ^ n → ∀ l ∈ W, Brl S ((k : ℚ) / 2 ^ n) l ⊆ W)
    (hN : ∀ J : ℕ, ∀ e ∉ W, ∃ u ∈ W, (2 ^ J : ℚ) • (e + u) ∈ S) (e : V) (he : e ∉ W) (z₁ z₂ : V)
    (h1 : z₁ ∈ Xq S W e 1) (h2 : z₂ ∈ Xq S W e 1) (n k : ℕ) : ((k : ℚ) / 2 ^ n) • (z₁ - z₂) ∉ S := by
  obtain ⟨J, hJ⟩ : ∃ J : ℕ, 4 * k ≤ 2 ^ J := ⟨4 * k, Nat.lt_two_pow_self.le⟩
  obtain ⟨u, huW, hu⟩ := hN J e he
  have hu' : u ∈ Xq S W e (2 ^ J) := ⟨huW, hu⟩
  have hQ : (2 ^ J : ℚ) ≠ 0 := by positivity
  have hr : ∀ z ∈ Xq S W e 1, (1 / 2 : ℚ) • (u + z) ∈ Xq S W e (2 ^ J) ∪ Xq S W e (2 ^ (J + 1)) := by
    intro z hz
    have := rule S W e he (2 ^ J) 1 hQ (by simpa using hB J 1 Nat.one_le_two_pow) u z hu' hz
    rwa [pow_succ, mul_comm (2 ^ J : ℚ) 2]
  have hm := Xq_mid S W hE e he 1 one_ne_zero z₂ h2 z₁ h1
  obtain ⟨a, b, hab, hd⟩ := pigeon (Xq S W e (2 ^ J)) (Xq S W e (2 ^ (J + 1))) ((1 / 2 : ℚ) • (u + z₂))
    ((1 / 4 : ℚ) • (z₁ - z₂)) (hr _ h2) (by convert hr _ hm using 1; module) (by convert hr _ h1 using 1; module)
  have fin : ∀ J' : ℕ, J ≤ J' → a ∈ Xq S W e (2 ^ J') → b ∈ Xq S W e (2 ^ J') → ((k : ℚ) / 2 ^ n) • (z₁ - z₂) ∉ S := by
    intro J' hJ' ha hb
    have hQ' : (2 ^ J' : ℚ) ≠ 0 := by positivity
    have hle : 4 * k ≤ 2 ^ (n + J') := hJ.trans (Nat.pow_le_pow_right (by norm_num) (by omega))
    rcases hd with hd | hd
    · have := diff_not_mem S hS W hE e he (2 ^ J') hQ' a b ha hb (n + J') (4 * k) hle
      rw [hd, smul_smul, smul_smul] at this
      convert this using 2
      push_cast; rw [pow_add]; field_simp
    · have := diff_not_mem S hS W hE e he (2 ^ J') hQ' a b ha hb (n + J') (2 * k) (by omega)
      rw [hd, ← add_smul, smul_smul, smul_smul] at this
      convert this using 2
      push_cast; rw [pow_add]; field_simp; norm_num
      congr 1; ring
  rcases hab with ⟨ha, hb⟩ | ⟨ha, hb⟩
  · exact fin J le_rfl ha hb
  · exact fin (J + 1) (Nat.le_succ J) ha hb

/-- Lemma 2 for every dyadic `r ≥ 0`. -/
lemma Brl_small (n k : ℕ) (l : V) : #(Brl S ((k : ℚ) / 2 ^ n) l) < #V := by
  by_contra hB
  refine greedy S (Brl S ((k : ℚ) / 2 ^ n) l) hg (fun x hx => hx.1) (fun x hx => hx.2.1) ?_
  intro X hX
  obtain ⟨W, hXW, hW, hE, hB', hN⟩ := exists_nice_closed S hS hg hreg hunc (fun n k => k ≤ 2 ^ n)
    (fun n k h l => Brl_small_le S hS hg hreg hunc n k h l) (insert l X) (by
      rw [insert_eq]
      exact card_union_lt hreg hunc _ _ (by rw [mk_singleton]; exact one_lt_aleph0.trans hunc) hX)
  obtain ⟨a, ha, haW⟩ := not_subset_of_small S hS hg hreg hunc _ hB W hW
  have hlW : l ∈ W := hXW (mem_insert _ _)
  refine ⟨a, ha, fun h => haW (hXW (mem_insert_of_mem _ h)), ?_⟩
  intro y hyX hy hsum
  have hyW : y ∈ W := hXW (mem_insert_of_mem _ hyX)
  have hbW : a + l ∉ W := fun h => haW (by simpa using W.sub_mem h hlW)
  have h0 : (0 : V) ∈ Xq S W (a + l) 1 := ⟨W.zero_mem, by simpa using ha.2.2.1⟩
  have h1 : y - l ∈ Xq S W (a + l) 1 := ⟨W.sub_mem hyW hlW, by convert hsum using 1; module⟩
  have := mult_not_mem S hS hg hreg hunc W hE hB' hN (a + l) hbW _ _ h1 h0 n k
  apply this
  simpa using hy.2.2.2

/-- Sums `q (f + f')` with `f ∈ S` far away and `f' ∈ S` in the subspace avoid `S`, for `q = 2, 3, 5`. -/
lemma cross (W : Submodule ℚ V) (hE : ∀ z ∈ W, Ez S z ⊆ W) (hB : ∀ n k : ℕ, ∀ l ∈ W, Brl S ((k : ℚ) / 2 ^ n) l ⊆ W)
    (hN : ∀ J : ℕ, ∀ e ∉ W, ∃ u ∈ W, (2 ^ J : ℚ) • (e + u) ∈ S) (f f' : V) (hf : f ∈ S) (hfW : f ∉ W) (hf' : f' ∈ S)
    (hfW' : f' ∈ W) (q : ℕ) : (q : ℚ) • (f + f') ∉ S := by
  intro hc
  have h0 : (0 : V) ∈ Xq S W f 1 := ⟨W.zero_mem, by simpa using hf⟩
  have hq : f' ∈ Xq S W f q := ⟨hfW', hc⟩
  have hhalf := rule S W f hfW 1 q one_ne_zero (by simpa using hB 0 q) 0 f' h0 hq
  rw [zero_add, mul_one] at hhalf
  obtain ⟨u, huW, hu⟩ := hN 2 f hfW
  have hu' : u ∈ Xq S W f 4 := ⟨huW, by convert hu using 2; norm_num⟩
  have hr : ∀ q' : ℕ, ∀ z ∈ Xq S W f q', (1 / 2 : ℚ) • (u + z) ∈ Xq S W f 4 ∪ Xq S W f 8 := by
    intro q' z hz
    have := rule S W f hfW 4 q' (by norm_num) (by
      have := hB 2 q'
      convert this using 5; norm_num) u z hu' hz
    convert this using 3; norm_num
  have m0 := hr 1 0 (by simpa using h0)
  have m1 : (1 / 2 : ℚ) • (u + (1 / 2 : ℚ) • f') ∈ Xq S W f 4 ∪ Xq S W f 8 := by
    rcases hhalf with h | h
    · exact hr 1 _ (by simpa using h)
    · exact hr 2 _ (by simpa using h)
  have m2 := hr q f' hq
  obtain ⟨a, b, hab, hd⟩ := pigeon (Xq S W f 4) (Xq S W f 8) ((1 / 2 : ℚ) • (u + 0)) ((1 / 4 : ℚ) • f') m0
    (by convert m1 using 1; module) (by convert m2 using 1; module)
  rcases hab with ⟨ha, hb⟩ | ⟨ha, hb⟩ <;> rcases hd with hd | hd
  · have := diff_not_mem S hS W hE f hfW 4 (by norm_num) a b ha hb 0 1 (by norm_num)
    rw [hd] at this
    apply this; convert hf' using 1; module
  · have := diff_not_mem S hS W hE f hfW 4 (by norm_num) a b ha hb 1 1 (by norm_num)
    rw [hd] at this
    apply this; convert hf' using 1; module
  · have := diff_not_mem S hS W hE f hfW 8 (by norm_num) a b ha hb 1 1 (by norm_num)
    rw [hd] at this
    apply this; convert hf' using 1; module
  · have := diff_not_mem S hS W hE f hfW 8 (by norm_num) a b ha hb 2 1 (by norm_num)
    rw [hd] at this
    apply this; convert hf' using 1; module

/-- Elements of `S` with `q f` and `2 q f` outside `S` are few. -/
lemma Tq_small (q : ℕ) (hq : q ≠ 0) :
    #({f | f ∈ S ∧ (q : ℚ) • f ∉ S ∧ (2 * q : ℚ) • f ∉ S} : Set V) < #V := by
  by_contra hT
  have hq0 : (q : ℚ) ≠ 0 := by exact_mod_cast hq
  refine greedy S ((fun f : V => (q : ℚ) • f) '' {f | f ∈ S ∧ (q : ℚ) • f ∉ S ∧ (2 * q : ℚ) • f ∉ S}) hg ?_ ?_ ?_
  · rintro _ ⟨f, hf, rfl⟩; exact hf.2.1
  · rintro _ ⟨f, hf, rfl⟩
    have h2 := hf.2.2
    change (q : ℚ) • f + (q : ℚ) • f ∉ S
    rwa [show (q : ℚ) • f + (q : ℚ) • f = (2 * q : ℚ) • f by module]
  · intro X hX
    obtain ⟨W, hXW, hW, hE, hB, hN⟩ := exists_nice_closed S hS hg hreg hunc (fun _ _ => True)
      (fun n k _ l => Brl_small S hS hg hreg hunc n k l) X hX
    obtain ⟨f, hf, hfW⟩ := not_subset_of_small S hS hg hreg hunc _ hT W hW
    have back : ∀ v : V, (q : ℚ) • v ∈ W → v ∈ W := by
      intro v hv
      have := W.smul_mem (q : ℚ)⁻¹ hv
      rwa [smul_smul, inv_mul_cancel₀ hq0, one_smul] at this
    refine ⟨(q : ℚ) • f, ⟨f, hf, rfl⟩, fun h => hfW (back f (hXW h)), ?_⟩
    rintro y hyX ⟨f', hf', rfl⟩
    have := cross S hS hg hreg hunc W hE (fun n k => hB n k trivial) hN f f' hf.1 hfW hf'.1 (back f' (hXW hyX)) q
    simpa [smul_add] using this

theorem no_counterexample : False := by
  -- `S` is not small
  have hSbig : ¬ #S < #V := by
    intro hsmall
    refine greedy S {x | x ∉ S ∧ x + x ∉ S} hg (fun x hx => hx.1) (fun x hx => hx.2) ?_
    intro X hX
    obtain ⟨W, hXW, hW, -⟩ := exists_closed hreg hunc (fun _ => ∅) (fun _ => by simpa using (pos_of_gt hunc)) (X ∪ S)
      (card_union_lt hreg hunc _ _ hX hsmall)
    obtain ⟨a, -, haW⟩ := not_subset_of_small S hS hg hreg hunc univ (by rw [mk_univ]; exact lt_irrefl _) W hW
    have hSW : S ⊆ W := subset_union_right.trans hXW
    have hXW' : X ⊆ W := subset_union_left.trans hXW
    refine ⟨a, ⟨fun h => haW (hSW h), fun h => haW ?_⟩, fun h => haW (hXW' h), ?_⟩
    · have := W.smul_mem (1 / 2 : ℚ) (hSW h)
      convert this using 1; module
    · intro y hy _ h
      exact haW (by simpa using W.sub_mem (hSW h) (hXW' hy))
  have hT : ∀ q : ℕ, q ≠ 0 → _ := fun q hq => Tq_small S hS hg hreg hunc q hq
  have hU := card_union_lt hreg hunc _ _ (card_union_lt hreg hunc _ _ (hT 2 (by norm_num)) (hT 3 (by norm_num))) (hT 5 (by norm_num))
  obtain ⟨f, hf, hfU⟩ : ∃ f ∈ S, f ∉ (({f | f ∈ S ∧ ((2 : ℕ) : ℚ) • f ∉ S ∧ (2 * ((2 : ℕ) : ℚ)) • f ∉ S} ∪
      {f | f ∈ S ∧ ((3 : ℕ) : ℚ) • f ∉ S ∧ (2 * ((3 : ℕ) : ℚ)) • f ∉ S}) ∪
      {f | f ∈ S ∧ ((5 : ℕ) : ℚ) • f ∉ S ∧ (2 * ((5 : ℕ) : ℚ)) • f ∉ S} : Set V) := by
    by_contra hc
    push Not at hc
    exact hSbig ((mk_le_mk_of_subset hc).trans_lt hU)
  simp only [mem_union, mem_setOf_eq, not_or, not_and_or, not_not, hf, not_true_eq_false, false_or] at hfU
  obtain ⟨⟨h2, h3⟩, h5⟩ := hfU
  have add : ∀ a b : ℚ, a • f ∈ S → b • f ∈ S → (a + b) • f ∉ S := fun a b ha hb => by
    rw [add_smul]; exact hS _ ha _ hb
  have f1 : (1 : ℚ) • f ∈ S := by simpa using hf
  have n2 : (2 : ℚ) • f ∉ S := by have := add 1 1 f1 f1; norm_num at this; exact this
  have f4 : (4 : ℚ) • f ∈ S := by
    rcases h2 with h | h
    · exact absurd (by exact_mod_cast h) n2
    · norm_num at h; exact h
  have n3 : (3 : ℚ) • f ∉ S := fun h => by have := add 1 3 f1 h; norm_num at this; exact this f4
  have f6 : (6 : ℚ) • f ∈ S := by
    rcases h3 with h | h
    · exact absurd (by exact_mod_cast h) n3
    · norm_num at h; exact h
  have n5 : (5 : ℚ) • f ∉ S := by have := add 1 4 f1 f4; norm_num at this; exact this
  have f10 : (10 : ℚ) • f ∈ S := by
    rcases h5 with h | h
    · exact absurd (by exact_mod_cast h) n5
    · norm_num at h; exact h
  have := add 4 6 f4 f6
  norm_num at this
  exact this f10

end Main

end Erdos949Regular

open Cardinal Set
open scoped Pointwise

namespace E949RegularBelow

/-- The span of a set of cardinality `≤ k` has cardinality `≤ k` (for infinite `k`). -/
theorem span_card_le {k : Cardinal.{0}} (hk : ℵ₀ ≤ k) {T : Set ℝ} (hT : #T ≤ k) :
    #(↑(Submodule.span ℚ T)) ≤ k := by
  by_contra hcon
  rw [not_le] at hcon
  have hinf : (ℵ₀ : Cardinal.{0}) < #(↑(Submodule.span ℚ T)) := lt_of_le_of_lt hk hcon
  have hdim : Module.rank ℚ (Submodule.span ℚ T) = #(↑(Submodule.span ℚ T)) :=
    Module.Free.rank_eq_mk_of_infinite_lt ℚ _ (by simpa using hinf)
  have hle : Module.rank ℚ (Submodule.span ℚ T) ≤ #T := rank_span_le (R := ℚ) T
  rw [hdim] at hle
  exact absurd (hle.trans hT) (not_le.2 hcon)

/-- For every infinite `k ≤ 𝔠` there is a ℚ-subspace of `ℝ` of cardinality `k`. -/
theorem exists_submodule_card_eq {k : Cardinal.{0}} (hk0 : ℵ₀ ≤ k) (hk𝔠 : k ≤ 𝔠) :
    ∃ V : Submodule ℚ ℝ, #(↑V) = k := by
  classical
  haveI : Nonempty (k.out ↪ ℝ) :=
    (Cardinal.le_def k.out ℝ).mp (by
      rw [Cardinal.mk_out]
      calc k ≤ 𝔠 := hk𝔠
        _ = #ℝ := Cardinal.mk_real.symm)
  let e : k.out ↪ ℝ := Classical.choice this
  have hTcard : #(Set.range e) = k := by
    have h := Cardinal.mk_image_embedding e (Set.univ : Set k.out)
    rw [Set.image_univ, Cardinal.mk_univ, Cardinal.mk_out] at h
    exact h
  refine ⟨Submodule.span ℚ (Set.range e), le_antisymm ?_ ?_⟩
  · exact span_card_le hk0 hTcard.le
  · have hsub : Set.range e ⊆ (↑(Submodule.span ℚ (Set.range e)) : Set ℝ) := Submodule.subset_span
    have hle := mk_le_mk_of_subset hsub
    rwa [hTcard] at hle

theorem regular_size (S : Set ℝ) (hS : ∀ a ∈ S, ∀ b ∈ S, a + b ∉ S)
    (k : Cardinal.{0}) (hk0 : ℵ₀ < k) (hkreg : k.IsRegular) (hklt : k ≤ 𝔠) :
    ∃ A ⊆ Sᶜ, k ≤ #A ∧ A + A ⊆ Sᶜ := by
  obtain ⟨V, hV⟩ := exists_submodule_card_eq (le_of_lt hk0) hklt
  let S' : Set V := {v | (v : ℝ) ∈ S}
  have hS' : Erdos949Regular.SumFree S' := by
    intro a ha b hb hab
    exact hS _ ha _ hb hab
  have hgood : ¬ Erdos949Regular.NoGood S' := fun hg =>
    Erdos949Regular.no_counterexample S' hS' hg (by rw [hV]; exact hkreg) (by rw [hV]; exact hk0)
  rw [Erdos949Regular.NoGood] at hgood
  push Not at hgood
  obtain ⟨A, hA1, hA2, hAcard⟩ := hgood
  refine ⟨Subtype.val '' A, ?_, ?_, ?_⟩
  · rintro _ ⟨v, hv, rfl⟩
    exact hA1 v hv
  · rw [Cardinal.mk_image_eq (f := (Subtype.val : V → ℝ)) Subtype.coe_injective, ← hV]
    exact hAcard
  · rw [Set.add_subset_iff]
    rintro _ ⟨v, hv, rfl⟩ _ ⟨w, hw, rfl⟩
    exact hA2 v hv w hw

end E949RegularBelow

namespace E949Blocks

open OMA.R_Erdos949_erdos_949_R2

def Good (S A : Set ℝ) : Prop :=
  A ⊆ Sᶜ ∧ ∀ x ∈ A, ∀ y ∈ A, x + y ∉ S

def Narrow (S C : Set ℝ) : Prop :=
  ∃ k : Cardinal.{0}, k < 𝔠 ∧ ∀ A ⊆ C, Good S A → #A ≤ k

def Limited (r : ℝ → Cardinal.{0}) (A : Set ℝ) : Prop :=
  ∃ k : Cardinal.{0}, k < 𝔠 ∧ ∀ x ∈ A, r x ≤ k

variable {S A B C : Set ℝ}

lemma Good.restrict (h : Good S A) (hBA : B ⊆ A) : Good S B :=
  ⟨hBA.trans h.1, fun x hx y hy => h.2 x (hBA hx) y (hBA hy)⟩

lemma cover_bound (X J : Set ℝ) (f : ℝ → Set ℝ) (k : Cardinal.{0})
    (h : ∀ x ∈ X, ∃ j ∈ J, x ∈ f j) (hb : ∀ j ∈ J, #(f j) ≤ k) :
    #X ≤ #J * k := by
  have hi : X ⊆ ⋃ j ∈ J, f j := by
    intro x hx
    obtain ⟨j, hj, hfj⟩ := h x hx
    exact mem_iUnion₂.mpr ⟨j, hj, hfj⟩
  exact (mk_le_mk_of_subset hi).trans ((mk_biUnion_le f J).trans
    (mul_le_mul' le_rfl (ciSup_le' fun j : J => hb j j.property)))

lemma exists_large (hc : ¬ Narrow S C) {k : Cardinal.{0}} (hk : k < 𝔠) :
    ∃ A ⊆ C, Good S A ∧ k < #A := by
  by_contra! h
  exact hc ⟨k, hk, h⟩

/-- We can take a large good set with uniformly bounded ranks. If the ranks on
some good set are cofinal, its elements index a small cover by rank cuts. -/
lemma large_limited (hs : ∀ A, Good S A → #A < 𝔠) (hc : ¬ Narrow S C)
    (r : ℝ → Cardinal.{0}) (hr : ∀ x, r x < 𝔠) {k : Cardinal.{0}} (hk : k < 𝔠) :
    ∃ A ⊆ C, Good S A ∧ Limited r A ∧ k < #A := by
  by_cases h : ∀ A : Set ℝ, Good S A → Limited r A
  · obtain ⟨A, ha, hg, hcard⟩ := exists_large hc hk
    exact ⟨A, ha, hg, h A hg, hcard⟩
  push Not at h
  obtain ⟨J, hj, hu⟩ := h
  obtain ⟨Y, hy, hg, hcard⟩ := exists_large hc
    (Cardinal.mul_lt_of_lt aleph0_lt_continuum.le (hs J hj) hk)
  let f (j : ℝ) := {x ∈ Y | r x ≤ r j}
  have hcov : ∀ x ∈ Y, ∃ j ∈ J, x ∈ f j := by
    intro x hx
    have he : ∃ j ∈ J, r x < r j := by
      by_contra! he
      exact hu ⟨r x, hr x, he⟩
    obtain ⟨j, hj', hlt⟩ := he
    exact ⟨j, hj', hx, hlt.le⟩
  by_contra hn
  apply hcard.not_ge
  apply cover_bound Y J f k hcov
  intro j _
  have hsub : f j ⊆ Y := fun _ hx => hx.1
  exact le_of_not_gt fun hlt =>
    hn ⟨f j, hsub.trans hy, hg.restrict hsub, ⟨r j, hr j, fun _ hx => hx.2⟩, hlt⟩

/-- A uniform bound on a good set in each neighbourhood implies a uniform
bound on good sets in the whole domain, assuming no continuum-sized witness.
The bounds may vary arbitrarily with the centre of the neighbourhood. -/
lemma narrow_of_rows (hs : ∀ A, Good S A → #A < 𝔠)
    (hrow : ∀ x ∈ C, Narrow S {y ∈ C | x + y ∈ S}) : Narrow S C := by
  classical
  by_contra hc
  have hchoose : ∀ x : ℝ, ∃ k : Cardinal.{0}, k < 𝔠 ∧
      (x ∈ C → ∀ A ⊆ {y ∈ C | x + y ∈ S}, Good S A → #A ≤ k) := by
    intro x
    by_cases hx : x ∈ C
    · obtain ⟨k, hk, he⟩ := hrow x hx
      exact ⟨k, hk, fun _ => he⟩
    · exact ⟨ℵ₀, aleph0_lt_continuum, fun h => (hx h).elim⟩
  choose r hr hb using hchoose
  -- Every later block contains the previous block, and its size dominates
  -- every earlier rank. Thus even the union of a chain has bounded ranks.
  let Block := {A : Set ℝ // A ⊆ C ∧ Good S A ∧ Limited r A}
  let R : Block → Block → Prop := fun a b =>
    a.val ⊆ b.val ∧ ∀ x ∈ a.val, r x ≤ #b.val
  let c := maxChain R
  have hchain : IsChain R c := maxChain_spec.1
  let U : Set ℝ := ⋃ a ∈ c, a.val
  have incl (a : Block) (ha : a ∈ c) : a.val ⊆ U :=
    fun _ hx => mem_iUnion₂.mpr ⟨a, ha, hx⟩
  have hUC : U ⊆ C := by
    intro x hx
    obtain ⟨a, _, hxa⟩ := mem_iUnion₂.mp hx
    exact a.property.1 hxa
  have gu : Good S U := by
    constructor
    · intro x hx
      obtain ⟨a, _, hxa⟩ := mem_iUnion₂.mp hx
      exact a.property.2.1.1 hxa
    · intro x hx y hy
      obtain ⟨a, ha, hxa⟩ := mem_iUnion₂.mp hx
      obtain ⟨b, hb', hyb⟩ := mem_iUnion₂.mp hy
      by_cases e : a = b
      · subst b
        exact a.property.2.1.2 x hxa y hyb
      rcases hchain ha hb' e with h | h
      · exact b.property.2.1.2 x (h.1 hxa) y hyb
      · exact a.property.2.1.2 x hxa y (h.1 hyb)
  have small := hs U gu
  have limU : Limited r U := by
    by_cases h : ∀ x ∈ U, r x ≤ #U
    · exact ⟨#U, small, h⟩
    push Not at h
    obtain ⟨x, hx, hlt⟩ := h
    obtain ⟨a, ha, hxa⟩ := mem_iUnion₂.mp hx
    obtain ⟨m, hm, hm'⟩ := a.property.2.2
    refine ⟨m, hm, ?_⟩
    intro y hy
    obtain ⟨b, hb', hyb⟩ := mem_iUnion₂.mp hy
    by_cases e : a = b
    · subst b
      exact hm' y hyb
    rcases hchain ha hb' e with h | h
    · exact (hlt.not_ge ((h.2 x hxa).trans (mk_le_mk_of_subset (incl b hb')))).elim
    · exact hm' y (h.1 hyb)
  obtain ⟨m, hm, hmu⟩ := limU
  let k := max #U m
  have hk : k < 𝔠 := max_lt small hm
  have hbig := Cardinal.add_lt_of_lt aleph0_lt_continuum.le hk
    (Cardinal.mul_lt_of_lt aleph0_lt_continuum.le small hm)
  obtain ⟨Y, hy, gy, ly, hycard⟩ := large_limited hs hc r hr hbig
  -- Remove the forbidden neighbours of U from Y. Inside Y each row
  -- has size at most m, even when the row on all of C is much larger.
  let F (x : ℝ) := {y ∈ Y | x + y ∈ S}
  let Z := {y ∈ Y | ∀ x ∈ U, x + y ∉ S}
  have hz : Z ⊆ Y := fun _ h => h.1
  have hbad : #(Y \ Z : Set ℝ) ≤ #U * m := by
    apply cover_bound _ _ F
    · rintro y ⟨hy', hn⟩
      by_contra! hh
      exact hn ⟨hy', fun x hx hxy => hh x hx ⟨hy', hxy⟩⟩
    · intro x hx
      have hf : F x ⊆ {y ∈ C | x + y ∈ S} := fun _ h => ⟨hy h.1, h.2⟩
      exact (hb x (hUC hx) (F x) hf (gy.restrict (fun _ h => h.1))).trans (hmu x hx)
  have hZ : k < #Z := by
    by_contra! hle
    apply hycard.not_ge
    rw [← mk_sdiff_add_mk hz, add_comm]
    exact add_le_add hle hbad
  have gz := gy.restrict hz
  have gnew : Good S (U ∪ Z) := by
    refine ⟨union_subset gu.1 gz.1, ?_⟩
    rintro x (hx | hx) y (hy' | hy')
    · exact gu.2 x hx y hy'
    · exact hy'.2 x hx
    · rw [add_comm]
      exact hx.2 y hy'
    · exact gz.2 x hx y hy'
  obtain ⟨l, hl, hly⟩ := ly
  have lnew : Limited r (U ∪ Z) := by
    refine ⟨max m l, max_lt hm hl, ?_⟩
    rintro x (hx | hx)
    · exact (hmu x hx).trans (le_max_left _ _)
    · exact (hly x (hz hx)).trans (le_max_right _ _)
  let b : Block := ⟨U ∪ Z, union_subset hUC (hz.trans hy), gnew, lnew⟩
  have hcardb : k < #b.val :=
    hZ.trans_le (mk_le_mk_of_subset (show Z ⊆ U ∪ Z from subset_union_right))
  have hmore : IsChain R (insert b c) := by
    apply hchain.insert
    intro a ha _
    refine Or.inr ⟨(incl a ha).trans subset_union_left, ?_⟩
    intro x hx
    exact (hmu x (incl a ha hx)).trans ((le_max_right _ _).trans hcardb.le)
  have hbc : b ∈ c := by
    change b ∈ maxChain R
    rw [maxChain_spec.right hmore (subset_insert _ _)]
    exact mem_insert _ _
  exact hcardb.not_ge ((mk_le_mk_of_subset (incl b hbc)).trans (le_max_left _ _))

/-- A small exceptional set of centres can be put back after applying the
block argument to its complement. -/
lemma narrow_except (hs : ∀ A, Good S A → #A < 𝔠)
    (E : Set ℝ) (he : #E < 𝔠)
    (hr : ∀ x ∈ C \ E, #{y ∈ C | x + y ∈ S} < 𝔠) : Narrow S C := by
  have hd : Narrow S (C \ E) := by
    apply narrow_of_rows hs
    intro x hx
    refine ⟨_, hr x hx, ?_⟩
    intro A ha _
    exact mk_le_mk_of_subset fun y hy => ⟨(ha hy).1.1, (ha hy).2⟩
  obtain ⟨k, hk, hb⟩ := hd
  refine ⟨k + #E, Cardinal.add_lt_of_lt aleph0_lt_continuum.le hk he, ?_⟩
  intro A ha ga
  have hsub : A ⊆ (A \ E) ∪ E := by
    intro x hx
    by_cases h : x ∈ E
    · exact Or.inr h
    · exact Or.inl ⟨hx, h⟩
  apply (mk_le_mk_of_subset hsub).trans
  apply (mk_union_le _ _).trans
  exact add_le_add (hb _ (fun x hx => ⟨ha hx.1, hx.2⟩)
    (ga.restrict (fun _ h => h.1))) le_rfl

/-- In a fixed translate, the neighbourhood of x embeds in the translation
fibre with shift x - t. This gives the first level of uniform bounds. -/
lemma narrow_translate (hs : ∀ A, Good S A → #A < 𝔠)
    (hD : #{d : ℝ | d ≠ 0 ∧ #{x : ℝ | x ∈ S ∧ x + d ∈ S} = 𝔠} < 𝔠)
    (t : ℝ) : Narrow S {y : ℝ | t + y ∈ S} := by
  let D := {d : ℝ | d ≠ 0 ∧ #{x : ℝ | x ∈ S ∧ x + d ∈ S} = 𝔠}
  let E := (fun d : ℝ => d + t) '' insert 0 D
  have he : #E < 𝔠 :=
    mk_image_le.trans_lt (mk_insert_le.trans_lt
      (Cardinal.add_lt_of_lt aleph0_lt_continuum.le hD
        (one_lt_aleph0.trans aleph0_lt_continuum)))
  apply narrow_except hs E he
  intro x hx
  have hd : x - t ∉ insert 0 D :=
    fun h => hx.2 ⟨x - t, h, sub_add_cancel x t⟩
  let T := {y : ℝ | y ∈ S ∧ y + (x - t) ∈ S}
  have ht : #T < 𝔠 := (continuum_upper T).lt_of_ne fun h =>
    hd (Or.inr ⟨fun e => hd (Or.inl e), h⟩)
  let F := {y : ℝ | t + y ∈ S ∧ x + y ∈ S}
  have hi : (fun y : ℝ => t + y) '' F ⊆ T := by
    rintro _ ⟨y, hy, rfl⟩
    refine ⟨hy.1, ?_⟩
    rw [show t + y + (x - t) = x + y by ring]
    exact hy.2
  change #F < 𝔠
  rw [← mk_image_eq (s := F) (add_right_injective t)]
  exact (mk_le_mk_of_subset hi).trans_lt ht

theorem win (S : Set ℝ) (hS : ∀ a ∈ S, ∀ b ∈ S, a + b ∉ S)
    (hD : #{d : ℝ | d ≠ 0 ∧ #{x : ℝ | x ∈ S ∧ x + d ∈ S} = 𝔠} < 𝔠) :
    ∃ A ⊆ Sᶜ, #A = 𝔠 ∧ A + A ⊆ Sᶜ := by
  by_contra hn
  have hs : ∀ A, Good S A → #A < 𝔠 := by
    intro A ga
    refine (continuum_upper A).lt_of_ne fun h => hn ⟨A, ga.1, h, ?_⟩
    rw [Set.add_subset_iff]
    exact ga.2
  -- Each translate now has a bound on all its good subsets. These are
  -- exactly the neighbourhoods for the second use of the block argument.
  have hu : Narrow S univ := by
    apply narrow_of_rows hs
    intro t _
    obtain ⟨k, hk, hb⟩ := narrow_translate hs hD t
    exact ⟨k, hk, fun A ha => hb A (fun x hx => (ha hx).2)⟩
  obtain ⟨k, hk, hb⟩ := hu
  let m := max k ℵ₀
  have hm : m < 𝔠 := max_lt hk aleph0_lt_continuum
  have h0 : ℵ₀ ≤ m := le_max_right _ _
  obtain ⟨A, ha, hcard, haa⟩ := E949RegularBelow.regular_size S hS
    (Order.succ m) (h0.trans_lt (Order.lt_succ _)) (isRegular_succ h0)
    (Order.succ_le_of_lt hm)
  rw [Set.add_subset_iff] at haa
  exact (Order.lt_succ m).not_ge
    (hcard.trans ((hb A (subset_univ _) ⟨ha, haa⟩).trans (le_max_left _ _)))

end E949Blocks

theorem OMA.solution : OMA.R_Erdos949_erdos_949_R2.H2 := by
  intro S hS _ _ hD _
  exact E949Blocks.win S hS hD
