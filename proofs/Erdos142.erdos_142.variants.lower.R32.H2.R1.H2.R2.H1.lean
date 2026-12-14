import OMAReductions.R_Erdos142_erdos_142_variants_lower_R32_H2_R1_H2_R2
import Mathlib

/-!
# A qualitative density seed from Szemerédi’s theorem

The formalization below is reused from the merged Left to Solve step
`Erdos142.erdos_142.variants.lower.R30.H2.R2.H1` (attribution retained).
The new application takes the density threshold to be `1 / 2 ^ (3 * j)`.

## Where the proof comes from

The mathematics is the density Hales-Jewett theorem, in the proof of P. Dodos, V. Kanellopoulos and
K. Tyros, *A simple proof of the density Hales-Jewett theorem*, IMRN 2014 (arXiv:1209.4986).

**Parts 1 to 20 of this file are not our work.** They are the Lean 4 formalization by Gabriel Dahia,

* `github.com/gdahia/ShelahHalesJewett`, commit `ff6a03d77a4933514d47e7dac3f5a631493508e3` (parts 1 to 3),
* `github.com/gdahia/DensityHalesJewett`, commit `3c6da9d0aa` (parts 4 to 20),

both released under the Apache License 2.0 (his copyright header is kept at the top of each part; the licence
text is at http://www.apache.org/licenses/LICENSE-2.0). They were written for Lean and Mathlib v4.36.0.

Changes made to his files, so that they compile on Lean 4.33.1 with the pinned Mathlib as one file and pass
the event's linter:

* the files were concatenated, each inside its own `section`;
* the lines `module`, `import …`, `public import …` and `@[expose] public section` were removed;
* nine lines were changed, each marked `-- rm-sz port:` (`dite_eq_left`, `dite_eq_right`,
  `ite_eq_left` do not exist in the pinned Lean core and became `dif_pos`, `dif_neg`, `if_pos`; one
  `induction … with` case name `ind` became `h`);
* the module docstrings of the parts became plain comments;
* the file-wide option `maxSynthPendingDepth 3` and the attributes `instance_reducible` (on `lineFintype`) and
  `ext` (on the structure `ArithmeticProgression`) were removed, because the linter refuses them; nothing
  depended on them;
* nothing else was edited.

**Part 21 is ours**: the bridge from Dahia's `exists_of_density_nat` to `Erdos142.r`, and the step.
-/

/- ===== Part 1: ShelahHalesJewett/Line.lean (Gabriel Dahia, Apache-2.0) ===== -/

section Part1_SLine

/-
Copyright (c) 2026 Gabriel Dahia. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Gabriel Dahia
-/

/-
# Lines and subspaces

Constructions on Mathlib's `Combinatorics.Line` and `Combinatorics.Subspace` used in Shelah's proof
of the Hales--Jewett theorem.

## Main definitions

* `Combinatorics.Line.reindex`: change the index type of a line.
* `Combinatorics.Subspace.prodLine`: the subspace spanned by a subspace and a line on disjoint sets
  of coordinates.
* `Combinatorics.Subspace.compLine`: a line of the parameter cube of a subspace, as a line of the
  ambient cube.

## Main results

* `Combinatorics.Line.exists_map_eq_of_card_le`: in a cube of dimension `N` colored with at most
  `N` colors, some line has the same color at two given letters.
-/

namespace Combinatorics

variable {η α ι ι' κ : Type*}

namespace Line

/-- Change the index type of a line. -/
def reindex (l : Line α ι) (e : ι ≃ ι') : Line α ι' where
  idxFun := l.idxFun ∘ e.symm
  proper := let ⟨i, hi⟩ := l.proper; ⟨e i, by simp [hi]⟩

@[simp]
lemma reindex_apply (l : Line α ι) (e : ι ≃ ι') (x : α) : l.reindex e x = l x ∘ e.symm := rfl

/-- If a cube of dimension `N` is colored with at most `N` colors, then for any two letters `a` and
`b` some line has the same color at `a` and at `b`.

The `N + 1` words that are `a` on an initial segment of the coordinates and `b` afterwards cannot
have distinct colors. Two of them with the same color are the points at `a` and at `b` of the line
whose wildcards are the coordinates on which they differ. -/
theorem exists_map_eq_of_card_le [Finite κ] {N : ℕ} (hN : Nat.card κ ≤ N) (a b : α)
    (C : (Fin N → α) → κ) : ∃ l : Line α (Fin N), C (l a) = C (l b) := by
  cases nonempty_fintype κ
  let u (j : Fin (N + 1)) (p : Fin N) : α := if (p : ℕ) < j then a else b
  obtain ⟨j, j', hne, h⟩ := Fintype.exists_ne_map_eq_of_card_lt (fun j ↦ C (u j))
    (by simpa [Nat.card_eq_fintype_card] using Nat.lt_succ_of_le hN)
  wlog hlt : (j : ℕ) < j' generalizing j j'
  · exact this j' j hne.symm h.symm (by grind)
  let l : Line α (Fin N) :=
    ⟨fun p ↦ if (p : ℕ) < j then some a else if (p : ℕ) < j' then none else some b,
      ⟨⟨j, by grind⟩, by simp [hlt]⟩⟩
  refine ⟨l, ?_⟩
  convert h.symm using 2 <;> ext p <;> grind [coe_apply]

end Line

namespace Subspace

/-- A subspace of `ι → α` and a line of `ι' → α` span a subspace of `ι ⊕ ι' → α` with one more
dimension, `none`, along the line. -/
def prodLine (V : Subspace η α ι) (l : Line α ι') : Subspace (Option η) α (ι ⊕ ι') where
  idxFun := Sum.elim (fun i ↦ (V.idxFun i).map id some) fun i ↦ (l.idxFun i).elim (.inr none) .inl
  proper
    | none => let ⟨i, hi⟩ := l.proper; ⟨.inr i, by simp [hi]⟩
    | some e => let ⟨i, hi⟩ := V.proper e; ⟨.inl i, by simp [hi]⟩

@[simp]
lemma prodLine_apply (V : Subspace η α ι) (l : Line α ι') (x : Option η → α) :
    V.prodLine l x = Sum.elim (V (x ∘ some)) (l (x none)) := by
  funext i
  cases i with
  | inl i => cases h : V.idxFun i <;> simp [prodLine, coe_apply, h]
  | inr i => cases h : l.idxFun i <;> simp [prodLine, coe_apply, h]

/-- A line of the parameter cube of a subspace, as a line of the ambient cube. -/
def compLine (V : Subspace η α ι) (l : Line α η) : Line α ι where
  idxFun i := (V.idxFun i).elim some l.idxFun
  proper := let ⟨e, he⟩ := l.proper; let ⟨i, hi⟩ := V.proper e; ⟨i, by simp [hi, he]⟩

@[simp]
lemma compLine_apply (V : Subspace η α ι) (l : Line α η) (x : α) : V.compLine l x = V (l x) := by
  funext i
  cases h : V.idxFun i <;> simp [compLine, coe_apply, h]

end Subspace

end Combinatorics

end Part1_SLine

/- ===== Part 2: ShelahHalesJewett/HalesJewett.lean (Gabriel Dahia, Apache-2.0) ===== -/

section Part2_SHalesJewett

/-
Copyright (c) 2026 Gabriel Dahia. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Gabriel Dahia
-/

/-
# Shelah's bound for the Hales--Jewett numbers

Shelah's proof of the Hales--Jewett theorem, by induction on the alphabet.

To pass from `α` to `Option α`, fix a letter `a₀` of `α`.
`Combinatorics.Subspace.exists_insensitive` gives a subspace on which the color of a word does not
change when a `none` is replaced by `some a₀`. On this subspace the coloring is determined by the
words over `α`, so a monochromatic line over `α` in its parameter cube is also monochromatic at
`none`.

The subspace is built dimension by dimension. Each dimension is a line in a block of new
coordinates, given by `Combinatorics.Line.exists_map_eq_of_card_le`, whose points at the two
letters have the same color for every choice of the other coordinates.

## Main definitions

* `Combinatorics.Subspace.insensitiveBound`: the dimension of the cube in
  `Combinatorics.Subspace.exists_insensitive`.
* `Combinatorics.Line.shelahBound`: Shelah's bound for the Hales--Jewett numbers.

## Main results

* `Combinatorics.Subspace.exists_insensitive`: in a cube of dimension `insensitiveBound`, every
  coloring is insensitive to two given letters on a subspace.
* `Combinatorics.Line.exists_mono_of_card_eq_shelahBound`: the Hales--Jewett theorem in dimension
  `shelahBound`.
* `Combinatorics.Line.exists_mono_of_shelahBound_le`: the Hales--Jewett theorem in every dimension
  at least `shelahBound`, over a nonempty alphabet.

## References

* S. Shelah, *Primitive recursive bounds for van der Waerden numbers*, J. Amer. Math. Soc. 1
  (1988), 683--697.
-/

namespace Combinatorics

namespace Subspace

/-- A dimension in which every coloring with `r` colors of the words over `k` letters is
insensitive to two given letters on an `n`-dimensional subspace. Each dimension of the subspace
takes a block of as many coordinates as there are colorings of the words on the earlier blocks. -/
def insensitiveBound (k : ℕ) : ℕ → ℕ → ℕ
  | 0, _ => 0
  | n + 1, r => insensitiveBound k n (r ^ k) + r ^ k ^ insensitiveBound k n (r ^ k)

/-- In a cube of dimension `insensitiveBound`, every coloring is insensitive to the letters `a`
and `b` on some `η`-dimensional subspace: replacing `a` by `b` in any coordinates of a point of
the subspace does not change its color. -/
theorem exists_insensitive (α : Type) [Finite α] (a b : α) (η : Type) [Finite η]
    (κ : Type) [Finite κ] :
    ∃ (ι : Type) (_ : Fintype ι),
      Fintype.card ι = insensitiveBound (Nat.card α) (Nat.card η) (Nat.card κ) ∧
      ∀ C : (ι → α) → κ, ∃ V : Subspace η α ι,
        ∀ x y : η → α, (∀ e, x e = y e ∨ x e = a ∧ y e = b) → C (V x) = C (V y) := by
  induction η using Finite.induction_empty_option generalizing κ with
  | @of_equiv η η' e ih =>
    obtain ⟨ι, _, hι, h⟩ := ih κ
    refine ⟨ι, ‹_›, Nat.card_congr e ▸ hι, ?_⟩
    intro C
    obtain ⟨V, hV⟩ := h C
    refine ⟨V.reindex e (.refl α) (.refl ι), ?_⟩
    intro x y hxy
    have key (z : η' → α) : V.reindex e (.refl α) (.refl ι) z = V (z ∘ e) := by
      ext
      simp
    rw [key, key]
    apply hV
    intro e'
    exact hxy (e e')
  | h_empty =>
    refine ⟨Empty, inferInstance, by simp [insensitiveBound], ?_⟩
    intro C
    refine ⟨⟨fun i ↦ i.elim, fun e ↦ e.elim⟩, ?_⟩
    intro x y _
    rw [Subsingleton.elim x y]
  | h_option ih =>
    obtain ⟨ι, _, hι, h⟩ := ih (α → κ)
    refine ⟨ι ⊕ Fin (Nat.card ((ι → α) → κ)), inferInstance,
      by simp [insensitiveBound, Nat.card_fun, hι], ?_⟩
    intro C
    obtain ⟨l, hl⟩ := Line.exists_map_eq_of_card_le le_rfl a b
      fun (u : Fin (Nat.card ((ι → α) → κ)) → α) (w : ι → α) ↦ C (Sum.elim w u)
    obtain ⟨V, hV⟩ := h fun w x ↦ C (Sum.elim w (l x))
    refine ⟨V.prodLine l, ?_⟩
    intro x y hxy
    rw [prodLine_apply, prodLine_apply]
    apply (congrFun (hV (x ∘ some) (y ∘ some) fun e ↦ hxy (some e)) (x none)).trans
    grind [congrFun hl (V (y ∘ some))]

end Subspace

namespace Line

/-- Shelah's bound for the Hales--Jewett number of `k` letters and `r` colors: the dimension of a
cube in which every coloring is insensitive to two letters on a subspace whose dimension is the
bound for `k - 1` letters. -/
def shelahBound : ℕ → ℕ → ℕ
  | 0, r => min r 1
  | 1, _ => 1
  | k + 2, r => Subspace.insensitiveBound (k + 2) (shelahBound (k + 1) r) r

/-- The Hales--Jewett theorem with Shelah's bound, for some index type of cardinality
`shelahBound`. See `exists_mono_of_card_eq_shelahBound`. -/
private lemma exists_mono_shelahBound' (α : Type) [Finite α] (κ : Type) [Finite κ] :
    ∃ (ι : Type) (_ : Fintype ι), Fintype.card ι = shelahBound (Nat.card α) (Nat.card κ) ∧
      ∀ C : (ι → α) → κ, ∃ l : Line α ι, l.IsMono C := by
  induction α using Finite.induction_empty_option generalizing κ with
  | @of_equiv α α' e ih =>
    obtain ⟨ι, _, hι, h⟩ := ih κ
    refine ⟨ι, ‹_›, Nat.card_congr e ▸ hι, ?_⟩
    intro C
    obtain ⟨l, c, hc⟩ := h fun v ↦ C (e ∘ v)
    refine ⟨l.map e, c, ?_⟩
    intro x
    rw [← e.apply_symm_apply x, map_apply]
    exact hc _
  | h_empty =>
    rcases isEmpty_or_nonempty κ with hκ | hκ
    · refine ⟨Empty, inferInstance, by simp [shelahBound], ?_⟩
      intro C
      exact isEmptyElim (C isEmptyElim)
    · refine ⟨Unit, inferInstance, by simp [shelahBound, Nat.succ_le_iff], ?_⟩
      intro C
      exact ⟨default, Classical.arbitrary κ, isEmptyElim⟩
  | @h_option α _ ih =>
    rcases isEmpty_or_nonempty α with hα | hα
    · refine ⟨Unit, inferInstance, by simp [shelahBound], ?_⟩
      intro C
      refine ⟨diagonal _ Unit, C (diagonal _ Unit none), ?_⟩
      intro x
      rw [Subsingleton.elim x none]
    obtain ⟨ι', _, hι', h'⟩ := ih κ
    obtain ⟨ι, _, hι, h⟩ :=
      Subspace.exists_insensitive (Option α) none (some (Classical.arbitrary α)) ι' κ
    refine ⟨ι, ‹_›, ?_, ?_⟩
    · obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.card_pos (α := α)).ne'
      rw [hι, Finite.card_option, hk, shelahBound, Nat.card_eq_fintype_card (α := ι'), hι', hk]
    intro C
    obtain ⟨V, hV⟩ := h C
    obtain ⟨l, c, hc⟩ := h' fun w ↦ C (V (some ∘ w))
    refine ⟨V.compLine (l.map some), c, ?_⟩
    intro x
    rw [Subspace.compLine_apply]
    have hsome (x' : α) : C (V (l.map some (some x'))) = c := by simpa using hc x'
    rcases x with _ | x
    · rw [← hsome (Classical.arbitrary α)]
      apply hV
      intro e
      cases he : l.idxFun e <;> simp [map, he]
    · exact hsome x

variable {α κ ι : Type*} [Fintype α] [Fintype κ] [Fintype ι]

/-- The **Hales--Jewett theorem** with Shelah's bound: every coloring of the words over `α` indexed
by a type of cardinality `shelahBound (card α) (card κ)` has a monochromatic line. -/
theorem exists_mono_of_card_eq_shelahBound
    (h : Fintype.card ι = shelahBound (Fintype.card α) (Fintype.card κ)) (C : (ι → α) → κ) :
    ∃ l : Line α ι, l.IsMono C := by
  obtain ⟨ι₀, _, hι₀, h₀⟩ :=
    exists_mono_shelahBound' (Fin (Fintype.card α)) (Fin (Fintype.card κ))
  rw [Nat.card_fin, Nat.card_fin, ← h] at hι₀
  let eα := Fintype.equivFin α
  let eκ := Fintype.equivFin κ
  let eι := Fintype.equivOfCardEq hι₀
  obtain ⟨l, c, hc⟩ := h₀ fun v ↦ eκ (C (eα.symm ∘ v ∘ eι.symm))
  refine ⟨(l.map eα.symm).reindex eι, eκ.symm c, ?_⟩
  intro x
  rw [reindex_apply, ← eα.symm_apply_apply x, map_apply]
  exact eκ.eq_symm_apply.2 (hc (eα x))

end Line

end Combinatorics

end Part2_SHalesJewett

/- ===== Part 3: ShelahHalesJewett/Ackermann.lean (Gabriel Dahia, Apache-2.0) ===== -/

section Part3_SAckermann

/-
Copyright (c) 2026 Gabriel Dahia. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Gabriel Dahia
-/

/-
# Shelah's bound is below the fifth level of the Ackermann function

The recursion `Combinatorics.Subspace.insensitiveBound` replaces `r` colors by `r ^ k` colors, so
after `j` steps the number of colors is `r ^ k ^ j`. Each step adds a term that is doubly
exponential in the earlier ones, so `insensitiveBound k n r` is at most `ack 4` at a linear
function of `n`. Shelah's bound applies `insensitiveBound` once for each letter, so it is below
`ack 5` at a linear function of the number of letters and of colors.

## Main results

* `Combinatorics.Subspace.insensitiveBound_le_ack`:
  `insensitiveBound k n r ≤ ack 4 (5 * n + k + r + 2)`.
* `Combinatorics.Line.shelahBound_lt_ack`: `shelahBound k r < ack 5 (2 * k + r)`.
* `Combinatorics.Line.exists_mono_of_ack_le`: the Hales--Jewett theorem in every dimension at
  least `ack 5 (2 * k + r)`, for `k` letters and `r` colors.
-/

namespace Combinatorics

private lemma pow_le_two_pow_ack_three {b x : ℕ} (hx : b ≤ x) : b ^ x ≤ 2 ^ ack 3 x := by
  apply (Nat.pow_le_pow_left (hx.trans Nat.lt_two_pow_self.le) x).trans
  rw [← pow_mul, ← sq]
  apply Nat.pow_le_pow_right two_pos
  exact (Nat.pow_le_pow_left (by grind [ack_zero]) 2).trans (ack_add_one_sq_lt_ack_add_three 0 x)

private lemma add_pow_le_ack_three {b x : ℕ} (hx : b ≤ x) : x + b ^ x ≤ ack 3 (ack 3 x) := by
  grind [pow_le_two_pow_ack_three hx, ack_three (ack 3 x), Nat.lt_two_pow_self (n := ack 3 x),
    lt_ack_right 3 x]

private lemma add_pow_pow_le_ack_four {b m : ℕ} (hb : 2 ≤ b) (hm : b ≤ ack 4 m) :
    ack 4 m + b ^ b ^ ack 4 m ≤ ack 4 (m + 4) := by
  rw [ack_succ_succ, ack_succ_succ, ack_succ_succ, ack_succ_succ]
  apply (ack_mono_right 3 (ack_mono_right 3 (add_pow_le_ack_three hm))).trans'
  apply (add_pow_le_ack_three (b := b) (x := ack 4 m + b ^ ack 4 m) (by grind)).trans'
  gcongr ?_ + b ^ ?_ <;> grind

namespace Subspace

private lemma insensitiveBound_pow_add_le_ack (k r i j : ℕ) :
    insensitiveBound k i (r ^ k ^ j) + j + i ≤ ack 4 (5 * i + j + k + r + 2) := by
  induction i generalizing j with
  | zero => grind [insensitiveBound, lt_ack_right 4 (5 * 0 + j + k + r + 2)]
  | succ i ih =>
    rw [insensitiveBound, ← pow_mul r, ← pow_succ, ← pow_mul, ← pow_add,
      (by grind : 5 * (i + 1) + j + k + r + 2 = 5 * i + (j + 1) + k + r + 2 + 4)]
    have h : r ^ k ^ (j + insensitiveBound k i (r ^ k ^ (j + 1))) ≤
        (k + r + 2) ^ (k + r + 2) ^ ack 4 (5 * i + (j + 1) + k + r + 2) := by
      gcongr <;> grind
    grind [add_pow_pow_le_ack_four (b := k + r + 2) (m := 5 * i + (j + 1) + k + r + 2) (by grind)
      (by grind [lt_ack_right 4 (5 * i + (j + 1) + k + r + 2)])]

/-- The dimension `insensitiveBound k n r` is at most the fourth level of the Ackermann function
at a linear function of `n`. -/
theorem insensitiveBound_le_ack (k n r : ℕ) :
    insensitiveBound k n r ≤ ack 4 (5 * n + k + r + 2) := by
  grind [insensitiveBound_pow_add_le_ack k r n 0]

end Subspace

namespace Line

private lemma shelahBound_succ_le_ack (j r : ℕ) : shelahBound (j + 1) r ≤ ack 5 (2 * j + r) := by
  induction j with
  | zero => grind [shelahBound, ack_pos 5 r]
  | succ j ih =>
    rw [shelahBound, (by grind : 2 * (j + 1) + r = 2 * j + r + 1 + 1), ack_succ_succ,
      ack_succ_succ]
    apply (Subspace.insensitiveBound_le_ack _ _ _).trans
    apply ack_mono_right 4
    grind [add_lt_ack 5 (2 * j + r), ack_three (ack 5 (2 * j + r)),
      Nat.lt_two_pow_self (n := ack 5 (2 * j + r)),
      ack_le_ack (by grind : 3 ≤ 4) (le_refl (ack 5 (2 * j + r)))]

/-- Shelah's bound is below the fifth level of the Ackermann function. -/
theorem shelahBound_lt_ack (k r : ℕ) : shelahBound k r < ack 5 (2 * k + r) := by
  rcases k with _ | j
  · grind [shelahBound, one_lt_ack_succ_left 4 r]
  · exact (shelahBound_succ_le_ack j r).trans_lt (ack_strictMono_right 5 (by grind))

variable {α κ ι : Type*} [Fintype α] [Fintype κ] [Fintype ι]

end Line

end Combinatorics

end Part3_SAckermann

/- ===== Part 4: DensityHalesJewett/HalesJewett.lean (Gabriel Dahia, Apache-2.0) ===== -/

section Part4_HalesJewett

/-
Copyright (c) 2026 Gabriel Dahia. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Gabriel Dahia
-/

/-
# The multidimensional Hales--Jewett theorem with Shelah's bound

`Combinatorics.Line.exists_mono_of_card_eq_shelahBound`, from the `ShelahHalesJewett` project, is
the Hales--Jewett theorem in a dimension of cardinality `Combinatorics.Line.shelahBound`. Here it
is applied to the alphabet `η → α` to find a monochromatic subspace of dimension `η` over `α`.
-/

namespace Combinatorics.Subspace

/-- The multidimensional Hales--Jewett theorem with an explicit dimension: a subspace of dimension
`η` over `α` is a line over the alphabet `η → α`. -/
theorem exists_mono_of_card_eq {α κ η ι : Type*} [Fintype α] [Fintype κ] [Fintype η] [Fintype ι]
    (h : Fintype.card ι =
      Line.shelahBound (Fintype.card α ^ Fintype.card η) (Fintype.card κ) * Fintype.card η)
    (C : (ι → α) → κ) : ∃ V : Subspace η α ι, V.IsMono C := by
  classical
  set N := Line.shelahBound (Fintype.card α ^ Fintype.card η) (Fintype.card κ) with hN
  let e : Fin N × η ≃ ι := Fintype.equivOfCardEq (by simp [h])
  obtain ⟨l, hl⟩ := Line.exists_mono_of_card_eq_shelahBound (α := η → α) (ι := Fin N)
    (by simp [hN]) fun x ↦ C fun i ↦ x (e.symm i).1 (e.symm i).2
  refine ⟨l.toSubspace.reindex (Equiv.refl _) (Equiv.refl _) e, ?_⟩
  rw [reindex_isMono, Line.toSubspace_isMono]
  exact hl

end Combinatorics.Subspace

end Part4_HalesJewett

/- ===== Part 5: DensityHalesJewett/Word.lean (Gabriel Dahia, Apache-2.0) ===== -/

section Part5_Word

/-
Copyright (c) 2026 Gabriel Dahia. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Gabriel Dahia
-/

/-
# Finite word spaces

Uniform density, fibers, and elementary averaging results used in the density Hales--Jewett
argument. We use `Finset.dens` for uniform density, `Sum.elim` to concatenate words on disjoint
coordinate types, and `Equiv.sumArrowEquivProdArrow` for the underlying decomposition of a word on
a sum of coordinate types.
-/

open Finset
open scoped BigOperators

namespace DensityHalesJewett

/-- The fiber of a word family above a fixed prefix. Words on a sum of coordinate types are
concatenations `Sum.elim x y` of their two parts. -/
def fiber {α ι κ : Type*} [Fintype (κ → α)] [DecidableEq (ι ⊕ κ → α)]
    (A : Finset (ι ⊕ κ → α)) (x : ι → α) : Finset (κ → α) :=
  univ.filter fun y ↦ Sum.elim x y ∈ A

@[simp]
lemma mem_fiber {α ι κ : Type*} [Fintype (κ → α)] [DecidableEq (ι ⊕ κ → α)]
    {A : Finset (ι ⊕ κ → α)} {x : ι → α} {y : κ → α} :
    y ∈ fiber A x ↔ Sum.elim x y ∈ A := by
  simp [fiber]

/-- Uniform density is the average of the uniform densities of the fibers. -/
lemma average_density_fiber {α ι κ : Type*} [Fintype (ι → α)] [Fintype (κ → α)]
    [Fintype (ι ⊕ κ → α)] [DecidableEq (ι ⊕ κ → α)]
    (A : Finset (ι ⊕ κ → α)) :
    (𝔼 x : ι → α, ((fiber A x).dens : ℝ)) = (A.dens : ℝ) := by
  classical
  simp_rw [← expect_indicator_one]
  rw [← expect_product']
  apply expect_equiv (Equiv.sumArrowEquivProdArrow ι κ α).symm
  · simp
  · rintro ⟨x, y⟩ -
    simp [Set.indicator_apply, Equiv.sumArrowEquivProdArrow]

/-- A function bounded above by one with average at least `a` is at least `b < a` on a set of
density at least `(a - b) / (1 - b)`. -/
lemma density_ge_threshold {X : Type*} [Fintype X] [Nonempty X]
    {f : X → ℝ} {a b : ℝ} (hf₁ : ∀ x, f x ≤ 1)
    (hba : b < a) (havg : a ≤ 𝔼 x : X, f x) :
    (a - b) / (1 - b) ≤
      ((univ.filter fun x ↦ b ≤ f x).dens : ℝ) := by
  classical
  let H := univ.filter fun x ↦ b ≤ f x
  change (a - b) / (1 - b) ≤ (H.dens : ℝ)
  have h1b : 0 < 1 - b := by
    rw [sub_pos]
    exact hba.trans_le <| havg.trans <|
      expect_le univ_nonempty fun x _ ↦ hf₁ x
  rw [div_le_iff₀ h1b, sub_le_iff_le_add]
  apply havg.trans
  convert expect_le_expect (s := univ) (f := f)
    (g := fun x ↦ b + (1 - b) * Set.indicator (H : Set X) 1 x) ?_ using 1
  · symm
    rw [expect_add_distrib]
    simp only [Fintype.expect_const, ← mul_expect, expect_indicator_one]
    ring
  · intro x _
    by_cases hx : b ≤ f x <;> simp [H, hx] <;> linarith [hf₁ x]

end DensityHalesJewett

end Part5_Word

/- ===== Part 6: DensityHalesJewett/Subspace.lean (Gabriel Dahia, Apache-2.0) ===== -/

section Part6_Subspace

/-
Copyright (c) 2026 Gabriel Dahia. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Gabriel Dahia
-/

/-
# Combinatorial subspaces

Ranges, containment, relative density, alphabet restriction, and lines inside Mathlib's
`Combinatorics.Subspace`.
-/

open Finset Function
open Combinatorics

namespace DensityHalesJewett
namespace Subspace

variable {η α ι : Type*}

/-- Evaluation by a fixed combinatorial subspace is injective. -/
lemma injective (V : Combinatorics.Subspace η α ι) :
    Function.Injective V := by
  intro x y hxy
  funext e
  obtain ⟨i, hi⟩ := V.proper e
  simpa [V.apply_inr hi] using congrFun hxy i

/-- The finite range of a combinatorial subspace. -/
def range [Fintype (η → α)] [DecidableEq (ι → α)]
    (V : Combinatorics.Subspace η α ι) : Finset (ι → α) :=
  univ.image V

@[simp]
lemma mem_range [Fintype (η → α)] [DecidableEq (ι → α)]
    {V : Combinatorics.Subspace η α ι} {w : ι → α} :
    w ∈ range V ↔ ∃ x, V x = w := by
  simp [range]

/-- A subspace is contained in a finite word family when all its evaluations belong to it. -/
def IsContained (V : Combinatorics.Subspace η α ι) (A : Finset (ι → α)) : Prop :=
  ∀ x, V x ∈ A

/-- Compose a parameter subspace with an ambient subspace. -/
def compose (V : Combinatorics.Subspace η α ι) (W : Combinatorics.Subspace θ α η) :
    Combinatorics.Subspace θ α ι where
  idxFun i := (V.idxFun i).elim Sum.inl W.idxFun
  proper e := by
    obtain ⟨j, hj⟩ := W.proper e
    obtain ⟨i, hi⟩ := V.proper j
    refine ⟨i, ?_⟩
    simp only [hi, Sum.elim_inr, hj]

@[simp]
lemma compose_apply (V : Combinatorics.Subspace η α ι) (W : Combinatorics.Subspace θ α η)
    (x : θ → α) : compose V W x = V (W x) := by
  funext i
  cases hi : V.idxFun i <;> simp [compose, Combinatorics.Subspace.coe_apply, hi]

/-- Repeat the first `m` parameter directions to fill a larger `M`-coordinate cube. -/
def repeatInitial {m M : ℕ} (α : Type*) (hm : 1 ≤ m) (hmM : m ≤ M) :
    Combinatorics.Subspace (Fin m) α (Fin M) where
  idxFun i := Sum.inr <|
    if hi : i.val < m then ⟨i.val, hi⟩ else ⟨0, Nat.zero_lt_of_lt hm⟩
  proper e := by
    refine ⟨Fin.castLE hmM e, ?_⟩
    simp only [Fin.castLE, e.isLt, ↓reduceDIte]

@[simp]
lemma repeatInitial_map {β : Type*} {m M : ℕ} {α : Type*} (hm : 1 ≤ m) (hmM : m ≤ M)
    (f : β → α) (x : Fin m → β) :
    repeatInitial α hm hmM (f ∘ x) = f ∘ repeatInitial β hm hmM x := by
  funext i
  simp only [Function.comp_apply, (repeatInitial α hm hmM).apply_inr rfl,
    (repeatInitial β hm hmM).apply_inr rfl]

/-- Concatenate subspaces on disjoint coordinate blocks. -/
def concat (V : Combinatorics.Subspace η α ι) (W : Combinatorics.Subspace θ α κ) :
    Combinatorics.Subspace (η ⊕ θ) α (ι ⊕ κ) where
  idxFun := Sum.elim
    (fun i ↦ (V.idxFun i).elim Sum.inl (fun e ↦ Sum.inr <| Sum.inl e))
    (fun i ↦ (W.idxFun i).elim Sum.inl (fun e ↦ Sum.inr <| Sum.inr e))
  proper e := by
    cases e with
    | inl e =>
      obtain ⟨i, hi⟩ := V.proper e
      refine ⟨Sum.inl i, ?_⟩
      simp only [hi, Sum.elim_inl, Sum.elim_inr]
    | inr e =>
      obtain ⟨i, hi⟩ := W.proper e
      refine ⟨Sum.inr i, ?_⟩
      simp only [hi, Sum.elim_inr]

@[simp]
lemma concat_apply (V : Combinatorics.Subspace η α ι) (W : Combinatorics.Subspace θ α κ)
    (x : η → α) (y : θ → α) : concat V W (Sum.elim x y) =
      Sum.elim (V x) (W y) := by
  funext i
  cases i with
  | inl i => cases hi : V.idxFun i <;> simp [concat, Combinatorics.Subspace.coe_apply, hi]
  | inr i => cases hi : W.idxFun i <;> simp [concat, Combinatorics.Subspace.coe_apply, hi]

/-- Regard a line as a one-dimensional subspace parameterized by `Fin 1`. -/
def lineToSubspaceFinOne (l : Combinatorics.Line α ι) :
    Combinatorics.Subspace (Fin 1) α ι :=
  l.toSubspaceUnit.reindex finOneEquiv.symm (Equiv.refl _) (Equiv.refl _)

@[simp]
lemma lineToSubspaceFinOne_apply (l : Combinatorics.Line α ι) (x : Fin 1 → α) :
    lineToSubspaceFinOne l x = l (x 0) := by
  funext i
  simp [lineToSubspaceFinOne, Fin.eq_zero]

/-- Relative density on a subspace, defined on its parameter cube. -/
def relativeDensity [Fintype (η → α)] [DecidableEq (ι → α)]
    (V : Combinatorics.Subspace η α ι) (A : Finset (ι → α)) : ℚ≥0 :=
  (univ.filter fun x ↦ V x ∈ A).dens

def composeLine (V : Combinatorics.Subspace η α ι) (l : Combinatorics.Line α η) :
    Combinatorics.Line α ι where
  idxFun i := (V.idxFun i).elim some l.idxFun
  proper := by
    obtain ⟨e, he⟩ := l.proper
    obtain ⟨i, hi⟩ := V.proper e
    refine ⟨i, ?_⟩
    simp only [hi, Sum.elim_inr, he]

@[simp]
lemma composeLine_apply (V : Combinatorics.Subspace η α ι) (l : Combinatorics.Line α η)
    (a : α) : composeLine V l a = V (l a) := by
  funext i
  cases hi : V.idxFun i <;>
    simp [composeLine, Combinatorics.Line.coe_apply, Combinatorics.Subspace.coe_apply, hi]

def mapLine (V : Combinatorics.Subspace η α ι) (l : Combinatorics.Line α η) :
    Combinatorics.Line α ι :=
  composeLine V l

lemma mapLine_eq_composeLine (V : Combinatorics.Subspace η α ι) (l : Combinatorics.Line α η) :
    mapLine V l = composeLine V l :=
  rfl

@[simp]
lemma mapLine_apply (V : Combinatorics.Subspace η α ι) (l : Combinatorics.Line α η)
    (a : α) : mapLine V l a = V (l a) :=
  composeLine_apply V l a

/-- Restrict the variable letters of a subspace along an alphabet embedding. -/
def restrictAlphabet {β : Type*} [Fintype (η → β)] [DecidableEq (ι → α)]
    (V : Combinatorics.Subspace η α ι) (e : β ↪ α) : Finset (ι → α) :=
  univ.image fun x ↦ V (e ∘ x)

/-- Apply a map to the fixed letters of a subspace. -/
def map {β : Type*} (f : α → β) (V : Combinatorics.Subspace η α ι) :
    Combinatorics.Subspace η β ι where
  idxFun i := (V.idxFun i).map f id
  proper e := by
    obtain ⟨i, hi⟩ := V.proper e
    exact ⟨i, by simp [hi]⟩

@[simp]
lemma map_apply {β : Type*} (f : α → β) (V : Combinatorics.Subspace η α ι) (x : η → α) :
    map f V (f ∘ x) = f ∘ V x := by
  funext i
  cases hi : V.idxFun i <;> simp [map, Combinatorics.Subspace.coe_apply, hi]

/-- Fix suffix coordinates of a subspace. -/
def fixSuffix {κ : Type*} (V : Combinatorics.Subspace η α ι) (y : κ → α) :
    Combinatorics.Subspace η α (ι ⊕ κ) where
  idxFun := Sum.elim V.idxFun (Sum.inl ∘ y)
  proper e := by
    obtain ⟨i, hi⟩ := V.proper e
    exact ⟨Sum.inl i, hi⟩

@[simp]
lemma fixSuffix_apply {κ : Type*} (V : Combinatorics.Subspace η α ι) (y : κ → α) (x : η → α) :
    fixSuffix V y x = Sum.elim (V x) y := by
  funext i
  cases i <;> simp [fixSuffix, Combinatorics.Subspace.coe_apply]

/-- Fix suffix coordinates and transport the ambient coordinates along an equivalence. -/
def fixSuffixReindex {κ ζ : Type*} (e : ι ⊕ κ ≃ ζ) (V : Combinatorics.Subspace η α ι)
    (y : κ → α) : Combinatorics.Subspace η α ζ :=
  (fixSuffix V y).reindex (Equiv.refl _) (Equiv.refl _) e

@[simp]
lemma fixSuffixReindex_apply {κ ζ : Type*} (e : ι ⊕ κ ≃ ζ) (V : Combinatorics.Subspace η α ι)
    (y : κ → α) (x : η → α) : fixSuffixReindex e V y x = Sum.elim (V x) y ∘ e.symm := by
  funext i
  simp [fixSuffixReindex, Combinatorics.Subspace.reindex_apply]

end Subspace

/-- Fix the coordinates outside a designated block, keeping a subspace on the block. -/
def transportSubspace {α η ι ω ν : Type*} (e : ι ≃ ω ⊕ ν) (z : ω → α)
    (V : Combinatorics.Subspace η α ν) : Combinatorics.Subspace η α ι where
  idxFun c := Sum.elim (fun a ↦ Sum.inl (z a)) V.idxFun (e c)
  proper x := by
    obtain ⟨c, hc⟩ := V.proper x
    exact ⟨e.symm (Sum.inr c), by simp only [Equiv.apply_symm_apply, Sum.elim_inr, hc]⟩

@[simp]
lemma transportSubspace_apply {α η ι ω ν : Type*} (e : ι ≃ ω ⊕ ν) (z : ω → α)
    (V : Combinatorics.Subspace η α ν) (x : η → α) :
    transportSubspace e z V x = Sum.elim z (V x) ∘ e := by
  funext c
  simp only [Combinatorics.Subspace.coe_apply, transportSubspace, Function.comp_apply]
  cases e c <;> simp only [Sum.elim_inl, Sum.elim_inr, id_eq, Combinatorics.Subspace.coe_apply]

/-- The preimage of a word family in a subspace parameter cube. -/
noncomputable def parameterPreimage {η α ι : Type*} [Fintype (η → α)]
    (V : Combinatorics.Subspace η α ι) (D : Finset (ι → α)) : Finset (η → α) := by
  classical
  apply univ.filter
  intro x
  exact V x ∈ D

end DensityHalesJewett

end Part6_Subspace

/- ===== Part 7: DensityHalesJewett/FiniteUnions.lean (Gabriel Dahia, Apache-2.0) ===== -/

section Part7_FiniteUnions

/-
Copyright (c) 2026 Gabriel Dahia. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Gabriel Dahia
-/

/-
# Finite unions of disjoint sets from the multidimensional Hales--Jewett theorem

For a colouring of the subsets of a large finite index set we produce pairwise disjoint nonempty
blocks all of whose nonempty unions receive the same colour. The multidimensional Hales--Jewett
theorem over the alphabet `Bool` gives a translated combinatorial cube of sets, iterating it
canonizes the colour of a union in terms of its least block, and the pigeonhole principle
extracts a monochromatic family.

Every step is carried out in an explicit dimension, written in terms of Shelah's bound
`Combinatorics.Line.shelahBound` for the Hales--Jewett numbers.
-/

open Finset Function
open Combinatorics

namespace DensityHalesJewett
namespace FiniteUnions

variable {κ : Type*} [Fintype κ]

/-- The multidimensional Hales--Jewett theorem over the alphabet `Bool`, read as a statement about
sets of coordinates: a base set `S` and pairwise disjoint nonempty blocks `X` such that every
union of `S` with a subfamily of the `X` has the same colour. -/
private lemma exists_mono_blocks {ι η : Type*} [Fintype ι] [DecidableEq ι] [Fintype η]
    (h : Fintype.card ι = Line.shelahBound (2 ^ Fintype.card η) (Fintype.card κ) * Fintype.card η)
    (C : Finset ι → κ) :
    ∃ (S : Finset ι) (X : η → Finset ι), (∀ j, (X j).Nonempty) ∧ (∀ j, Disjoint S (X j)) ∧
      Pairwise (Disjoint on X) ∧ ∃ c, ∀ J : Finset η, C (S ∪ J.biUnion X) = c := by
  classical
  obtain ⟨W, c, hc⟩ :=
    Subspace.exists_mono_of_card_eq (α := Bool) (by simpa using h) fun x ↦ C {i | x i}
  refine ⟨univ.filter fun i ↦ W.idxFun i = .inl true,
    fun j ↦ univ.filter fun i ↦ W.idxFun i = .inr j, ?_, ?_, ?_, c, ?_⟩
  · intro j
    obtain ⟨i, hi⟩ := W.proper j
    exact ⟨i, by simp [hi]⟩
  · intro j
    simp only [disjoint_left, mem_filter, mem_univ, true_and]
    grind
  · intro j j' hjj'
    simp only [onFun, disjoint_left, mem_filter, mem_univ, true_and]
    grind
  · intro J
    rw [← hc fun j ↦ decide (j ∈ J)]
    congr 1
    ext i
    simp only [mem_union, mem_biUnion, mem_filter, mem_univ, true_and]
    rw [Subspace.coe_apply]
    cases h : W.idxFun i with
    | inl b => cases b <;> simp
    | inr j => simp

/-- A dimension in which every colouring with `c` colours has a translated combinatorial cube of
`n` wildcard blocks. -/
def translatedCubeBound (c n : ℕ) : ℕ :=
  Line.shelahBound (2 ^ (n + 1)) c * (n + 1)

/-- A translated combinatorial cube of sets: a base block `E` and wildcard blocks `G` such that
every union of `E` with a subfamily of the `G` has the same colour. -/
lemma exists_translatedCube {n : ℕ}
    (C : Finset (Fin (translatedCubeBound (Fintype.card κ) n)) → κ) :
    ∃ (E : Finset (Fin (translatedCubeBound (Fintype.card κ) n)))
      (G : Fin n → Finset (Fin (translatedCubeBound (Fintype.card κ) n))),
      E.Nonempty ∧ (∀ i, (G i).Nonempty) ∧ (∀ i, Disjoint E (G i)) ∧ Pairwise (Disjoint on G) ∧
        ∃ c, ∀ I : Finset (Fin n), C (E ∪ I.biUnion G) = c := by
  classical
  obtain ⟨S, X, hX, hSX, hXX, c, hc⟩ :=
    exists_mono_blocks (η := Fin (n + 1))
      (by rw [Fintype.card_fin, Fintype.card_fin, translatedCubeBound]) C
  refine ⟨S ∪ X 0, fun i ↦ X i.succ, (hX 0).mono subset_union_right, fun i ↦ hX _,
    fun i ↦ disjoint_union_left.2 ⟨hSX _, hXX (Fin.succ_ne_zero i).symm⟩,
    fun i j hij ↦ hXX fun h ↦ hij (Fin.succ_injective _ h), c, ?_⟩
  intro I
  convert hc (insert 0 (I.image Fin.succ)) using 2
  simp [union_assoc, image_biUnion]

/-- A dimension in which the colour of a union of `t` blocks is canonized by its least block:
the translated cube iterated `t` times. -/
def minCanonicalBound (c : ℕ) : ℕ → ℕ
  | 0 => 0
  | t + 1 => translatedCubeBound c (minCanonicalBound c t)

/-- A block disjoint from pairwise disjoint blocks can be prepended to them. -/
private lemma pairwise_disjoint_cons {ι : Type*} {t : ℕ} {E₀ : Finset ι} {F : Fin t → Finset ι}
    (h₀ : ∀ j, Disjoint E₀ (F j)) (hF : Pairwise (Disjoint on F)) :
    Pairwise (Disjoint on (Fin.cons E₀ F : Fin (t + 1) → Finset ι)) := by
  intro i j hij
  induction i using Fin.cases <;> induction j using Fin.cases
  · exact absurd rfl hij
  · simpa [onFun] using h₀ _
  · simpa [onFun] using (h₀ _).symm
  · simpa [onFun] using hF fun h ↦ hij (congrArg Fin.succ h)

/-- Unions of pairwise disjoint blocks over pairwise disjoint index sets are pairwise disjoint. -/
private lemma pairwise_disjoint_biUnion {ι : Type*} [DecidableEq ι] {t n : ℕ}
    {I : Fin t → Finset (Fin n)} {G : Fin n → Finset ι} (hI : Pairwise (Disjoint on I))
    (hG : Pairwise (Disjoint on G)) : Pairwise (Disjoint on fun j ↦ (I j).biUnion G) := by
  intro i j hij
  simp only [onFun, disjoint_biUnion_left, disjoint_biUnion_right]
  intro b hb a ha
  exact hG fun h ↦ disjoint_left.1 (hI hij) ha (by rwa [h])

/-- A set of indices in `Fin (t + 1)` is the image of a set of indices in `Fin t`, with or without
`0`. -/
private lemma eq_image_succ_or_insert_zero {t : ℕ} (J : Finset (Fin (t + 1))) :
    ∃ K : Finset (Fin t), J = K.image Fin.succ ∨ J = insert 0 (K.image Fin.succ) := by
  refine ⟨univ.filter fun j ↦ j.succ ∈ J, ?_⟩
  by_cases h0 : 0 ∈ J
  · right
    ext i
    induction i using Fin.cases <;> simp [h0, Fin.succ_ne_zero]
  · left
    ext i
    induction i using Fin.cases <;> simp [h0, Fin.succ_ne_zero]

private lemma min'_image_succ {t : ℕ} {K : Finset (Fin t)} (hK : K.Nonempty) :
    (K.image Fin.succ).min' (hK.image _) = (K.min' hK).succ :=
  min'_image (fun _ _ h ↦ Fin.succ_le_succ_iff.2 h) K _

private lemma min'_insert_zero {t : ℕ} (s : Finset (Fin (t + 1))) :
    (insert 0 s).min' (insert_nonempty 0 s) = 0 :=
  le_antisymm (min'_le _ _ (mem_insert_self 0 s)) (Fin.zero_le _)

/-- Iterating the translated cube canonizes the colour of a union of blocks in terms of the least
block that it contains. -/
lemma exists_minCanonical {t : ℕ} :
    ∀ C : Finset (Fin (minCanonicalBound (Fintype.card κ) t)) → κ,
      ∃ E : Fin t → Finset (Fin (minCanonicalBound (Fintype.card κ) t)),
        (∀ i, (E i).Nonempty) ∧ Pairwise (Disjoint on E) ∧
          ∃ f : Fin t → κ, ∀ (J : Finset (Fin t)) (hJ : J.Nonempty),
            C (J.biUnion E) = f (J.min' hJ) := by
  classical
  induction t with
  | zero =>
    intro C
    refine ⟨Fin.elim0, fun i ↦ i.elim0, fun i ↦ i.elim0, Fin.elim0, ?_⟩
    intro J hJ
    simp [eq_empty_of_isEmpty J] at hJ
  | succ t ih =>
    rw [minCanonicalBound]
    intro C
    obtain ⟨E₀, G, hE₀, hG, hE₀G, hGG, c, hc⟩ := exists_translatedCube C
    obtain ⟨I, hI, hII, f, hf⟩ := ih fun K ↦ C (K.biUnion G)
    refine ⟨Fin.cons E₀ fun j ↦ (I j).biUnion G, ?_,
      pairwise_disjoint_cons ?_ (pairwise_disjoint_biUnion hII hGG), Fin.cons c f, ?_⟩
    · intro i
      induction i using Fin.cases with
      | zero => simpa using hE₀
      | succ j => simpa using (hI j).biUnion fun g _ ↦ hG g
    · intro j
      exact (disjoint_biUnion_right _ _ _).2 fun g _ ↦ hE₀G g
    · intro J hJ
      obtain ⟨K, rfl | rfl⟩ := eq_image_succ_or_insert_zero J
      · obtain hK := image_nonempty.1 hJ
        rw [min'_image_succ hK, Fin.cons_succ, image_biUnion]
        simpa [biUnion_biUnion] using hf K hK
      · rw [min'_insert_zero, Fin.cons_zero, biUnion_insert, image_biUnion]
        simpa [biUnion_biUnion] using hc (K.biUnion I)

/-- A dimension for the finite disjoint unions theorem with `c` colours and `m` blocks: by the
pigeonhole principle, `m * c + 1` canonized blocks contain `m + 1` whose colours agree. -/
def monochromaticUnionsBound (c : ℕ) : ℕ → ℕ
  | 0 => 0
  | m + 1 => minCanonicalBound c (m * c + 1)

/-- The finite disjoint unions theorem: for every colouring of the subsets of a large enough
finite index set there are `m` pairwise disjoint nonempty blocks all of whose nonempty unions
receive the same colour. -/
lemma exists_monochromaticUnions {m : ℕ} :
    ∀ C : Finset (Fin (monochromaticUnionsBound (Fintype.card κ) m)) → κ,
      ∃ E : Fin m → Finset (Fin (monochromaticUnionsBound (Fintype.card κ) m)),
        (∀ i, (E i).Nonempty) ∧ Pairwise (Disjoint on E) ∧
          ∃ c, ∀ J : Finset (Fin m), J.Nonempty → C (J.biUnion E) = c := by
  classical
  obtain _ | m := m
  · intro C
    refine ⟨Fin.elim0, fun i ↦ i.elim0, fun i ↦ i.elim0, C ∅, ?_⟩
    intro J hJ
    simp [eq_empty_of_isEmpty J] at hJ
  rw [monochromaticUnionsBound]
  intro C
  obtain ⟨E, hE, hEE, f, hf⟩ := exists_minCanonical C
  obtain ⟨c, -, hc⟩ := exists_lt_card_fiber_of_mul_lt_card_of_maps_to (s := univ)
    (t := (univ : Finset κ)) (f := f) (n := m) (fun _ _ ↦ mem_univ _) (by simp [mul_comm])
  obtain ⟨T, hT, hTcard⟩ := exists_subset_card_eq (s := {i | f i = c}) (n := m + 1) hc
  refine ⟨fun j ↦ E (T.orderEmbOfFin hTcard j), fun j ↦ hE _,
    fun i j hij ↦ hEE fun h ↦ hij ((T.orderEmbOfFin hTcard).injective h), c, ?_⟩
  intro J hJ
  rw [← image_biUnion, hf _ (hJ.image _)]
  obtain ⟨j, -, hj⟩ := mem_image.1 (min'_mem _ (hJ.image (T.orderEmbOfFin hTcard)))
  rw [← hj]
  simpa using hT (T.orderEmbOfFin_mem hTcard j)

end FiniteUnions
end DensityHalesJewett

end Part7_FiniteUnions

/- ===== Part 8: DensityHalesJewett/Canonization.lean (Gabriel Dahia, Apache-2.0) ===== -/

section Part8_Canonization

/-
Copyright (c) 2026 Gabriel Dahia. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Gabriel Dahia
-/

/-
# Canonization of the constant letters

A word over the alphabet `Option α` is a word over `α` with variable positions marked by `none`;
its support is the set of variable positions. Substituting such a word into a combinatorial
subspace gives `Subspace.wordMap`, which turns a subspace of dimension `ℓ` into a map from words
of length `ℓ` to words of length the ambient dimension.

The main result `exists_canonical` is support canonization: after passing to a suitable
`ℓ`-dimensional subspace, the colour of a substituted word depends only on its support. It is
proved by induction on `ℓ`, one application of the ordinary Hales--Jewett theorem per variable,
each of them applied to the profile of colours obtained by letting the remaining positions vary.
The dimension it needs is `Canonization.bound`, an explicit expression in Shelah's bound
`Combinatorics.Line.shelahBound` for the Hales--Jewett numbers.
-/

open Finset
open Combinatorics

namespace DensityHalesJewett

/-- Two words over `Option α` have the same support when their variable positions agree. -/
def SameSupport {α ι : Type*} (x y : ι → Option α) : Prop := ∀ i, x i = none ↔ y i = none

namespace Line

variable {α ι : Type*}

/-- The word obtained from a line by substituting a letter, or the variable itself, at its
variable positions. -/
def fillOption (l : Combinatorics.Line α ι) (v : Option α) : ι → Option α :=
  fun i ↦ (l.idxFun i).elim v some

@[simp]
lemma fillOption_some (l : Combinatorics.Line α ι) (a : α) :
    fillOption l (some a) = some ∘ l a := by
  funext i
  cases h : l.idxFun i <;> simp [fillOption, Combinatorics.Line.coe_apply, h]

end Line

namespace Subspace

variable {α η θ ι : Type*}

/-- Substitute a word over `Option α` into a combinatorial subspace, marking variable positions
of the parameter word by `none`. -/
def wordMap (V : Combinatorics.Subspace η α ι) (x : η → Option α) : ι → Option α :=
  fun i ↦ Sum.elim some x (V.idxFun i)

lemma wordMap_compose (V : Combinatorics.Subspace η α ι) (W : Combinatorics.Subspace θ α η)
    (x : θ → Option α) : wordMap (compose V W) x = wordMap V (wordMap W x) := by
  funext i
  cases h : V.idxFun i <;> simp [wordMap, compose, h]

lemma composeLine_idxFun (V : Combinatorics.Subspace η α ι) (l : Combinatorics.Line α η) :
    (composeLine V l).idxFun = wordMap V l.idxFun :=
  rfl

/-- Prepend a new variable direction, realized by a line on a fresh block of coordinates, to the
directions of a subspace. -/
def consLine {ℓ : ℕ} {B B' : Type*} (V : Combinatorics.Subspace (Fin ℓ) α B)
    (l : Combinatorics.Line α B') : Combinatorics.Subspace (Fin (ℓ + 1)) α (B ⊕ B') where
  idxFun := Sum.elim (fun b ↦ (V.idxFun b).map id Fin.succ)
    fun i ↦ (l.idxFun i).elim (Sum.inr 0) Sum.inl
  proper e := by
    induction e using Fin.cases with
    | zero =>
      obtain ⟨i, hi⟩ := l.proper
      exact ⟨Sum.inr i, by simp [hi]⟩
    | succ j =>
      obtain ⟨b, hb⟩ := V.proper j
      exact ⟨Sum.inl b, by simp [hb]⟩

lemma wordMap_consLine {ℓ : ℕ} {B B' : Type*} (V : Combinatorics.Subspace (Fin ℓ) α B)
    (l : Combinatorics.Line α B') (x : Fin (ℓ + 1) → Option α) :
    wordMap (consLine V l) x
      = Sum.elim (wordMap V fun i ↦ x i.succ) (Line.fillOption l (x 0)) := by
  funext i
  cases i with
  | inl b => cases h : V.idxFun b <;> simp [wordMap, consLine, h]
  | inr i => cases h : l.idxFun i <;> simp [wordMap, consLine, Line.fillOption, h]

lemma wordMap_reindex {ι' : Type*} (V : Combinatorics.Subspace η α ι) (e : ι ≃ ι')
    (x : η → Option α) :
    wordMap (V.reindex (Equiv.refl _) (Equiv.refl _) e) x = wordMap V x ∘ e.symm := by
  funext i
  cases h : V.idxFun (e.symm i) <;> simp [wordMap, Combinatorics.Subspace.reindex, h]

/-- Embed the first `N` coordinates of a cube into a larger one, filling the remaining
coordinates with a fixed letter. -/
noncomputable def padInitial (α : Type*) [Nonempty α] {N n : ℕ} (h : N ≤ n) :
    Combinatorics.Subspace (Fin N) α (Fin n) where
  idxFun i := if hi : i.val < N then Sum.inr ⟨i.val, hi⟩ else Sum.inl (Classical.arbitrary α)
  proper e := ⟨Fin.castLE h e, by simp [Fin.castLE, e.isLt]⟩

end Subspace

namespace Canonization

open Subspace

/-- The number of positions used by support canonization of `ℓ` variables over `k` letters with
`c` colours, when `p` positions precede the block and `s` variable slots follow it. Each variable
adds the dimension of one application of the Hales--Jewett theorem, to the colouring by profiles
over the remaining positions. -/
def bound (k c : ℕ) : ℕ → ℕ → ℕ → ℕ
  | 0, _, _ => 0
  | ℓ + 1, p, s =>
    bound k c ℓ p (s + 1) +
      Combinatorics.Line.shelahBound k (c ^ (k + 1) ^ (p + bound k c ℓ p (s + 1) + s))

/-- The inductive form of support canonization: for any block of positions preceding the
variables and any block of variable slots following them, there is a block of positions with
`ℓ` variables on which every colouring becomes a function of the support alone. -/
private lemma exists_canonical_aux (α : Type*) [Fintype α] (κ : Type*) [Fintype κ] (ℓ : ℕ) :
    ∀ (P S : Type) [Fintype P] [Fintype S], ∃ (B : Type) (_ : Fintype B),
      Fintype.card B = bound (Fintype.card α) (Fintype.card κ) ℓ (Fintype.card P)
        (Fintype.card S) ∧
      ∀ C : (P → Option α) → (B → Option α) → (S → Option α) → κ,
        ∃ V : Combinatorics.Subspace (Fin ℓ) α B,
          ∀ (p : P → Option α) (s : S → Option α) (x y : Fin ℓ → Option α),
            SameSupport x y → C p (wordMap V x) s = C p (wordMap V y) s := by
  classical
  induction ℓ with
  | zero =>
    intro P S _ _
    refine ⟨PEmpty, inferInstance, by simp [bound], ?_⟩
    intro C
    refine ⟨⟨PEmpty.elim, fun e ↦ e.elim0⟩, ?_⟩
    intro p s _ _ _
    exact congrArg (fun w ↦ C p w s) (funext fun i ↦ i.elim)
  | succ ℓ ih =>
    intro P S _ _
    obtain ⟨B, _, hcard, hB⟩ := ih P (Unit ⊕ S)
    rw [Fintype.card_sum, Fintype.card_unit, add_comm 1] at hcard
    have hprofiles : Fintype.card ((P → Option α) → (B → Option α) → (S → Option α) → κ) =
        Fintype.card κ ^ (Fintype.card α + 1) ^ (Fintype.card P + Fintype.card B +
          Fintype.card S) := by
      simp only [Fintype.card_fun, Fintype.card_option, ← pow_mul, ← pow_add]
      congr 2
      ring
    refine ⟨B ⊕ Fin (Combinatorics.Line.shelahBound (Fintype.card α)
      (Fintype.card ((P → Option α) → (B → Option α) → (S → Option α) → κ))),
      inferInstance, by rw [Fintype.card_sum, Fintype.card_fin, hprofiles, hcard, bound], ?_⟩
    intro C
    -- A line on the new block along which the colouring of the other positions is constant.
    obtain ⟨l, profile, hl⟩ := Combinatorics.Line.exists_mono_of_card_eq_shelahBound
      (Fintype.card_fin _) fun (u : _ → α) p b s ↦ C p (Sum.elim b (some ∘ u)) s
    have hprofile (a : α) (p : P → Option α) (b : B → Option α) (s : S → Option α) :
        C p (Sum.elim b (some ∘ l a)) s = profile p b s :=
      congrFun (congrFun (congrFun (hl a) p) b) s
    -- Canonize the earlier variables, with the new one among the slots that follow them.
    obtain ⟨V, hV⟩ := hB fun p b q ↦
      C p (Sum.elim b (Line.fillOption l (q (Sum.inl ())))) fun s ↦ q (Sum.inr s)
    refine ⟨consLine V l, ?_⟩
    intro p s x y hxy
    rw [wordMap_consLine, wordMap_consLine]
    refine (hV p (Sum.elim (fun _ ↦ x 0) s) (fun i ↦ x i.succ) (fun i ↦ y i.succ)
      fun i ↦ hxy i.succ).trans ?_
    simp only [Sum.elim_inl, Sum.elim_inr]
    cases hx : x 0 with
    | none => rw [(hxy 0).1 hx]
    | some a =>
      cases hy : y 0 with
      | none => simp [(hxy 0).2 hy] at hx
      | some b => rw [Line.fillOption_some, Line.fillOption_some, hprofile a, hprofile b]

variable {α κ : Type*} [Fintype α] [Fintype κ] {ℓ : ℕ}

/-- **Support canonization**: in a large enough cube every colouring of words over `Option α`
admits an `ℓ`-dimensional subspace on which the colour of a substituted word depends only on its
support. -/
lemma exists_canonical
    (C : (Fin (bound (Fintype.card α) (Fintype.card κ) ℓ 0 0) → Option α) → κ) :
    ∃ V : Combinatorics.Subspace (Fin ℓ) α
        (Fin (bound (Fintype.card α) (Fintype.card κ) ℓ 0 0)),
      ∀ x y : Fin ℓ → Option α, SameSupport x y → C (wordMap V x) = C (wordMap V y) := by
  obtain ⟨B, _, hcard, hB⟩ := exists_canonical_aux α κ ℓ PEmpty PEmpty
  rw [Fintype.card_pempty] at hcard
  let e := Fintype.equivFinOfCardEq hcard
  obtain ⟨V, hV⟩ := hB fun _ w _ ↦ C (w ∘ e.symm)
  refine ⟨V.reindex (Equiv.refl _) (Equiv.refl _) e, ?_⟩
  intro x y hxy
  rw [wordMap_reindex, wordMap_reindex]
  exact hV PEmpty.elim PEmpty.elim x y hxy

/-- Support canonization holds in every ambient dimension beyond the one it produces. -/
lemma exists_canonical_of_le [Nonempty α] {n : ℕ}
    (hn : bound (Fintype.card α) (Fintype.card κ) ℓ 0 0 ≤ n) (C : (Fin n → Option α) → κ) :
    ∃ V : Combinatorics.Subspace (Fin ℓ) α (Fin n),
      ∀ x y : Fin ℓ → Option α, SameSupport x y → C (wordMap V x) = C (wordMap V y) := by
  obtain ⟨V, hV⟩ := exists_canonical fun w ↦ C (wordMap (padInitial α hn) w)
  refine ⟨compose (padInitial α hn) V, ?_⟩
  intro x y hxy
  rw [wordMap_compose, wordMap_compose]
  exact hV x y hxy

end Canonization
end DensityHalesJewett

end Part8_Canonization

/- ===== Part 9: DensityHalesJewett/GrahamRothschild.lean (Gabriel Dahia, Apache-2.0) ===== -/

section Part9_GrahamRothschild

/-
Copyright (c) 2026 Gabriel Dahia. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Gabriel Dahia
-/

/-
# The Graham--Rothschild theorem for combinatorial lines

The finite-unions focusing argument, block canonization, and the line-colouring form of the
Graham--Rothschild theorem needed by the density proof.

The support canonization lemma `Canonization.exists_canonical_of_le` reduces the colour of a line of
a large subspace to the support of its parameter word, and `FiniteUnions.exists_monochromaticUnions`
produces pairwise disjoint blocks of parameters all of whose nonempty unions are equally coloured.
Reading those blocks as the variable directions of a subspace proves the theorem, in the dimension
`GrahamRothschild.bound`, an explicit expression in the bound for the Hales--Jewett numbers.

Mathlib's `Combinatorics.Subspace` indexes variable directions by an arbitrary function on
coordinates rather than by consecutive blocks of coordinates. Pairwise disjoint blocks therefore
already describe a subspace, and the finite Ramsey theorem that would arrange them in increasing
order is not needed.
-/

open Finset Function
open Combinatorics

namespace DensityHalesJewett

namespace GrahamRothschild

open Subspace

/-- A coordinate lies in at most one of pairwise disjoint blocks. -/
private lemma choose_eq {ι : Type*} {m : ℕ} {E : Fin m → Finset ι}
    (hEE : Pairwise (Disjoint on E)) {i : ι} {j : Fin m} (hij : i ∈ E j) (h : ∃ j, i ∈ E j) :
    h.choose = j :=
  by_contra fun hne ↦ disjoint_left.1 (hEE hne) h.choose_spec hij

variable {α ι κ : Type*} [DecidableEq ι] {m n : ℕ}

/-- The subspace whose variable directions are pairwise disjoint nonempty blocks of coordinates,
with a fixed letter on all remaining coordinates. -/
noncomputable def ofBlocks (a₀ : α) (E : Fin m → Finset ι) (hE : ∀ j, (E j).Nonempty)
    (hEE : Pairwise (Disjoint on E)) : Combinatorics.Subspace (Fin m) α ι where
  idxFun i := if h : ∃ j, i ∈ E j then Sum.inr h.choose else Sum.inl a₀
  proper e := by
    obtain ⟨i, hi⟩ := hE e
    exact ⟨i, by rw [dif_pos ⟨e, hi⟩, choose_eq hEE hi]⟩  -- rm-sz port: dif_pos, dif_neg replace dite_eq_left, dite_eq_right

variable {a₀ : α} {E : Fin m → Finset ι} {hE : ∀ j, (E j).Nonempty}
  {hEE : Pairwise (Disjoint on E)}

lemma ofBlocks_idxFun_of_mem {i : ι} {j : Fin m} (hij : i ∈ E j) :
    (ofBlocks a₀ E hE hEE).idxFun i = Sum.inr j := by
  simp only [ofBlocks]
  rw [dif_pos ⟨j, hij⟩, choose_eq hEE hij]  -- rm-sz port: dif_pos, dif_neg replace dite_eq_left, dite_eq_right

lemma ofBlocks_idxFun_of_notMem {i : ι} (hi : ∀ j, i ∉ E j) :
    (ofBlocks a₀ E hE hEE).idxFun i = Sum.inl a₀ :=
  dif_neg (by simpa using hi)  -- rm-sz port: dif_pos, dif_neg replace dite_eq_left, dite_eq_right

/-- The support of a word substituted into `ofBlocks` is the union of the blocks indexed by the
support of that word. -/
lemma sameSupport_wordMap_ofBlocks {x : Fin m → Option α} {J : Finset (Fin m)}
    (hJ : ∀ j, j ∈ J ↔ x j = none) :
    SameSupport (wordMap (ofBlocks a₀ E hE hEE) x)
      fun i ↦ if i ∈ J.biUnion E then none else some a₀ := by
  intro i
  have hite : (if i ∈ J.biUnion E then none else some a₀ : Option α) = none ↔
      i ∈ J.biUnion E := by
    split <;> simp [*]
  rw [wordMap, hite, mem_biUnion]
  by_cases h : ∃ j, i ∈ E j
  · obtain ⟨j, hj⟩ := h
    rw [ofBlocks_idxFun_of_mem hj, Sum.elim_inr, ← hJ j]
    refine ⟨fun hjJ ↦ ⟨j, hjJ, hj⟩, ?_⟩
    rintro ⟨j', hj'J, hij'⟩
    by_contra hjJ
    exact disjoint_left.1 (hEE fun h : j = j' ↦ hjJ (h ▸ hj'J)) hj hij'
  · rw [not_exists] at h
    rw [ofBlocks_idxFun_of_notMem h]
    simp [h]

/-- Extend a colouring of the lines of a cube to a colouring of all words over `Option α`. -/
private noncomputable def extend [Nonempty κ] (C : Combinatorics.Line α (Fin n) → κ)
    (w : Fin n → Option α) : κ :=
  if h : ∃ i, w i = none then C ⟨w, h⟩ else Classical.arbitrary κ

private lemma extend_idxFun [Nonempty κ] (C : Combinatorics.Line α (Fin n) → κ)
    (l : Combinatorics.Line α (Fin n)) : extend C l.idxFun = C l :=
  dif_pos l.proper  -- rm-sz port: dif_pos, dif_neg replace dite_eq_left, dite_eq_right

/-- A sufficient dimension for Graham--Rothschild for lines with `k` letters, `r` colours and
subspace dimension `m`, as an explicit expression in Shelah's bound
`Combinatorics.Line.shelahBound` for the Hales--Jewett numbers. -/
def bound (k r m : ℕ) : ℕ :=
  Canonization.bound k r (FiniteUnions.monochromaticUnionsBound r m) 0 0

/-- **Graham--Rothschild for lines**: beyond a dimension depending only on the alphabet, the
number of colours and `m`, every colouring of the lines of a cube is constant on the lines of some
`m`-dimensional combinatorial subspace. -/
theorem exists_mapLine_eq {α κ : Type*} [Fintype α] [Nonempty α] [Fintype κ] [Nonempty κ]
    {m n : ℕ} (hn : bound (Fintype.card α) (Fintype.card κ) m ≤ n)
    (C : Combinatorics.Line α (Fin n) → κ) :
    ∃ V : Combinatorics.Subspace (Fin m) α (Fin n),
      ∃ c, ∀ l : Combinatorics.Line α (Fin m), C (mapLine V l) = c := by
  classical
  obtain ⟨V, hV⟩ := Canonization.exists_canonical_of_le hn (extend C)
  obtain ⟨E, hE, hEE, c, hc⟩ := FiniteUnions.exists_monochromaticUnions fun I ↦
    extend C (wordMap V fun i ↦ if i ∈ I then none else some (Classical.arbitrary α))
  refine ⟨compose V (ofBlocks (Classical.arbitrary α) E hE hEE), c, ?_⟩
  intro l
  rw [mapLine_eq_composeLine, ← extend_idxFun C, composeLine_idxFun, wordMap_compose,
    hV _ _ (sameSupport_wordMap_ofBlocks (J := {j | l.idxFun j = none}) fun j ↦ by simp)]
  obtain ⟨j, hj⟩ := l.proper
  exact hc _ ⟨j, by simpa using hj⟩

/-- The two-colour form of Graham--Rothschild used by the density argument: some `m`-dimensional
subspace has all of its lines in a given set of lines, or none of them. -/
lemma exists_mapLine_mem_or_notMem {α : Type*} [Fintype α] [Nonempty α] {m n : ℕ}
    (hn : bound (Fintype.card α) 2 m ≤ n) (L : Finset (Combinatorics.Line α (Fin n))) :
    ∃ V : Combinatorics.Subspace (Fin m) α (Fin n),
      (∀ l : Combinatorics.Line α (Fin m), mapLine V l ∈ L) ∨
        (∀ l : Combinatorics.Line α (Fin m), mapLine V l ∉ L) := by
  classical
  obtain ⟨V, c, hc⟩ := exists_mapLine_eq (κ := Bool) hn fun l ↦ decide (l ∈ L)
  use V
  cases c
  · exact .inr fun l ↦ by simpa using hc l
  · exact .inl fun l ↦ by simpa using hc l

end GrahamRothschild
end DensityHalesJewett

end Part9_GrahamRothschild

/- ===== Part 10: DensityHalesJewett/UniformFibers.lean (Gabriel Dahia, Apache-2.0) ===== -/

section Part10_UniformFibers

/-
Copyright (c) 2026 Gabriel Dahia. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Gabriel Dahia
-/

/-
# Preliminary density lemmas

Multidimensional density Hales--Jewett, uniform fibers, and the restricted-alphabet subspace
lemma. All subspaces below are Mathlib's `Combinatorics.Subspace`.

Lemmas that use density Hales--Jewett over `k` letters take a bound `F` for it, `IsDHJBound k F`,
and their dimensions are explicit in `F`.
-/

open Finset
open Combinatorics
open scoped BigOperators

namespace DensityHalesJewett

/-- `n` is a dimension in which density Hales--Jewett holds for `k` letters and density `δ`: every
set of at least `δ * k ^ n` words of length `n` over `k` letters contains a combinatorial line. -/
def IsDHJDimension (k : ℕ) (δ : ℝ) (n : ℕ) : Prop :=
  ∀ A : Finset (Fin n → Fin k), δ * (k : ℝ) ^ n ≤ #A →
    ∃ l : Combinatorics.Line (Fin k) (Fin n), ∀ a, l a ∈ A

/-- A dimension in which density Hales--Jewett holds for a density also works for every larger
density. -/
lemma IsDHJDimension.mono {k n : ℕ} {δ ρ : ℝ} (h : IsDHJDimension k δ n) (hδρ : δ ≤ ρ) :
    IsDHJDimension k ρ n :=
  fun A hA ↦ h A ((mul_le_mul_of_nonneg_right hδρ (by positivity)).trans hA)

/-- `F` is a bound for density Hales--Jewett over `k` letters: for every density `δ > 0`, it holds
in every dimension `n ≥ F δ`. -/
def IsDHJBound (k : ℕ) (F : ℝ → ℕ) : Prop :=
  ∀ δ : ℝ, 0 < δ → ∀ n, F δ ≤ n → IsDHJDimension k δ n

namespace Subspace

/-- The one-dimensional case of multidimensional density Hales--Jewett. -/
lemma exists_one_of_density {k n : ℕ} {δ : ℝ} (h : IsDHJDimension k δ n)
    {A : Finset (Fin n → Fin k)} (hA : δ * (k : ℝ) ^ n ≤ #A) :
    ∃ V : Combinatorics.Subspace (Fin 1) (Fin k) (Fin n), IsContained V A := by
  obtain ⟨l, hl⟩ := h A hA
  refine ⟨lineToSubspaceFinOne l, ?_⟩
  intro x
  simpa using hl (x 0)

/-- A line is equivalently an `Option`-valued index word with at least one variable
coordinate. -/
private noncomputable def lineIndexEquiv (α ι : Type*) :
    Combinatorics.Line α ι ≃
      {f : ι → Option α // ¬ ∀ i, f i ≠ none} where
  toFun l := ⟨l.idxFun, by simpa using l.proper⟩
  invFun f := ⟨f, by simpa using f.property⟩
  left_inv l := by cases l; rfl
  right_inv _ := Subtype.ext rfl

/-- An index word with no variable coordinate is equivalently an ordinary alphabet word. -/
private noncomputable def fixedIndexWordEquiv (α ι : Type*) [Nonempty α] :
    {f : ι → Option α // ∀ i, f i ≠ none} ≃ (ι → α) where
  toFun f i := (f.1 i).getD (Classical.arbitrary α)
  invFun x := ⟨some ∘ x, by simp⟩
  left_inv f := by
    refine Subtype.ext (funext ?_)
    intro i
    cases hi : f.1 i with
    | none => exact (f.2 i hi).elim
    | some b => simp [hi]
  right_inv x := by simp

/-- The exact number of combinatorial line structures in a nonempty finite-alphabet word cube. -/
lemma card_line {k : ℕ} (m : ℕ) (hk : 0 < k)
    [Fintype (Combinatorics.Line (Fin k) (Fin m))] :
    Fintype.card (Combinatorics.Line (Fin k) (Fin m)) = (k + 1) ^ m - k ^ m := by
  let : Nonempty (Fin k) := ⟨⟨0, hk⟩⟩
  rw [Fintype.card_congr (lineIndexEquiv (Fin k) (Fin m)),
    Fintype.card_subtype_compl (fun f : Fin m → Option (Fin k) ↦ ∀ i, f i ≠ none),
    Fintype.card_pi_const, Fintype.card_option, Fintype.card_fin,
    Fintype.card_congr (fixedIndexWordEquiv (Fin k) (Fin m)),
    Fintype.card_pi_const, Fintype.card_fin]

/-- The finite enumeration of line structures induced by their index words. -/
noncomputable def lineFintype (k m : ℕ) : Fintype (Combinatorics.Line (Fin k) (Fin m)) :=
  Fintype.ofInjective (fun l ↦ l.idxFun) fun l₁ l₂ h ↦ by
    cases l₁
    cases l₂
    cases h
    rfl

/-- A subspace over the empty alphabet, obtained by repeating parameter coordinates. -/
def emptyAlphabetSubspace {m n : ℕ} (hm : 1 ≤ m) (hmn : m ≤ n) :
    Combinatorics.Subspace (Fin m) (Fin 0) (Fin n) where
  idxFun i := Sum.inr ⟨i.val % m, Nat.mod_lt _ (Nat.zero_lt_of_lt hm)⟩
  proper e := ⟨Fin.castLE hmn e, by simp [Nat.mod_eq_of_lt e.isLt]⟩

/-- Convert the cardinal density hypothesis to the normalized finite-set density inequality. -/
lemma density_le_of_card_le {k n : ℕ} (hk : 0 < k) {δ : ℝ}
    {A : Finset (Fin n → Fin k)} (hA : δ * (k : ℝ) ^ n ≤ #A) :
    δ ≤ (A.dens : ℝ) := by
  rw [nnratCast_dens, le_div_iff₀ (by simp [hk])]
  simpa using hA

/-- Convert a normalized density lower bound back to the cardinal form used by the
density Hales--Jewett assertion. -/
lemma card_le_of_density_le {k n : ℕ} (hk : 0 < k) {δ : ℝ}
    {A : Finset (Fin n → Fin k)} (hA : δ ≤ (A.dens : ℝ)) :
    δ * (k : ℝ) ^ n ≤ #A := by
  rw [nnratCast_dens, le_div_iff₀ (by simp [hk])] at hA
  simpa using hA

/-- One fiber of a map to a finite nonempty type has at least the average relative density. -/
lemma exists_fiber_density {X Y : Type*} [Fintype X] [Fintype Y] [Nonempty Y] [DecidableEq Y]
    (s : Finset X) (f : X → Y) :
    ∃ y, (s.filter fun x ↦ f x = y).dens ≥ (s.dens : ℝ) / Fintype.card Y := by
  obtain ⟨y, -, hy⟩ := exists_le_card_fiber_of_nsmul_le_card_of_maps_to (fun _ _ ↦ mem_univ _)
    univ_nonempty (s := s) (f := f) (b := (#s : ℝ) / Fintype.card Y) (by simp [mul_div_cancel₀])
  refine ⟨y, ?_⟩
  rw [ge_iff_le, nnratCast_dens, nnratCast_dens, div_right_comm]
  gcongr

/-- At least half the ambient density lies on prefixes with fiber density at least half as large. -/
lemma half_density_prefixes {k p q : ℕ} (hk : 0 < k) {δ : ℝ} (hδ : 0 < δ)
    {A : Finset (Fin p ⊕ Fin q → Fin k)} (hA : δ ≤ (A.dens : ℝ)) :
    δ / 2 ≤
      ((univ.filter fun x : Fin p → Fin k ↦ δ / 2 ≤ ((fiber A x).dens : ℝ)).dens : ℝ) := by
  let : Nonempty (Fin k) := ⟨⟨0, hk⟩⟩
  have hδ₁ : δ ≤ 1 := hA.trans (by exact_mod_cast dens_le_one)
  refine le_trans ?_ (density_ge_threshold (fun x ↦ by exact_mod_cast dens_le_one)
    (by linarith : δ / 2 < δ) (by rwa [average_density_fiber]))
  rw [le_div_iff₀ (by linarith)]
  nlinarith

lemma exists_line_forall_mem_slices {P : Type*} [Fintype P] {k q : ℕ} (hk : 0 < k) {δ ρ : ℝ}
    (hq : IsDHJDimension k δ q) (S : P → Finset (Fin q → Fin k)) {B : Finset P} (hρ : 0 < ρ)
    (hB : ρ ≤ (B.dens : ℝ)) (hS : ∀ y ∈ B, δ ≤ ((S y).dens : ℝ)) :
    ∃ l : Combinatorics.Line (Fin k) (Fin q),
      ρ / ((k + 1) ^ q - k ^ q : ℕ) ≤ ((univ.filter fun y ↦ ∀ a, l a ∈ S y).dens : ℝ) := by
  classical
  let := lineFintype k q
  have hline (y : P) (hy : y ∈ B) : ∃ l : Combinatorics.Line (Fin k) (Fin q), ∀ a, l a ∈ S y :=
    hq (S y) (card_le_of_density_le hk (hS y hy))
  obtain ⟨y₀, hy₀⟩ := (dens_pos (s := B)).1 (by exact_mod_cast hρ.trans_le hB)
  have : Nonempty (Combinatorics.Line (Fin k) (Fin q)) := ⟨(hline y₀ hy₀).choose⟩
  choose! lineAt hlineAt using hline
  obtain ⟨l, hl⟩ := exists_fiber_density B lineAt
  refine ⟨l, le_trans ?_ (hl.trans ?_)⟩
  · rw [← card_line q hk]
    gcongr
  · refine mod_cast dens_le_dens ?_
    intro y hy
    obtain ⟨hyB, rfl⟩ := mem_filter.1 hy
    simpa using hlineAt y hyB

/-- One suffix line is complete above a positive-density family of prefixes. -/
lemma exists_common_dense_line {k p q : ℕ} (hk : 0 < k)
    {δ : ℝ} (hδ : 0 < δ) (hq : IsDHJDimension k (δ / 2) q)
    {A : Finset (Fin p ⊕ Fin q → Fin k)} (hA : δ ≤ (A.dens : ℝ)) :
    ∃ l : Combinatorics.Line (Fin k) (Fin q),
      δ / (2 * ((k + 1) ^ q - k ^ q : ℕ)) ≤
        ((univ.filter fun x : Fin p → Fin k ↦ ∀ a, Sum.elim x (l a) ∈ A).dens : ℝ) := by
  obtain ⟨l, hl⟩ := exists_line_forall_mem_slices hk hq (fiber A) (half_pos hδ)
    (half_density_prefixes hk hδ hA) fun x hx ↦ (mem_filter.1 hx).2
  exact ⟨l, by simpa [div_div] using hl⟩

/-- Split the coordinates of a word family into a prefix and a suffix along a cut equivalence. -/
def splitWords {alphabet p q n : ℕ} (e : Fin p ⊕ Fin q ≃ Fin n)
    (A : Finset (Fin n → Fin alphabet)) : Finset (Fin p ⊕ Fin q → Fin alphabet) :=
  A.map (e.arrowCongr (Equiv.refl (Fin alphabet))).symm.toEmbedding

@[simp]
lemma mem_splitWords {alphabet p q n : ℕ} {e : Fin p ⊕ Fin q ≃ Fin n}
    {A : Finset (Fin n → Fin alphabet)} {w : Fin p ⊕ Fin q → Fin alphabet} :
    w ∈ splitWords e A ↔ w ∘ e.symm ∈ A := by
  rw [splitWords, mem_map_equiv, Equiv.symm_symm]
  rfl

@[simp]
lemma dens_splitWords {alphabet p q n : ℕ} (e : Fin p ⊕ Fin q ≃ Fin n)
    (A : Finset (Fin n → Fin alphabet)) : (splitWords e A).dens = A.dens := by
  rw [splitWords, dens_map_equiv]

/-- The canonical cut equivalence associated with a decomposition of the ambient dimension. -/
def cutEquiv {p q n : ℕ} (h : p + q = n) : Fin p ⊕ Fin q ≃ Fin n :=
  finSumFinEquiv.trans (finCongr h)

/-- A dimension for multidimensional density Hales--Jewett over `k` letters, by induction on the
dimension `m` of the subspace sought, given a bound `F` for density Hales--Jewett over `k`
letters. -/
noncomputable def densityBound (k : ℕ) (F : ℝ → ℕ) : ℕ → ℝ → ℕ
  | 0, _ => 0
  | 1, δ => F δ
  | m + 2, δ =>
    densityBound k F (m + 1)
        (δ / (2 * ((k + 1) ^ max 1 (F (δ / 2)) - k ^ max 1 (F (δ / 2)) : ℕ))) +
      max 1 (F (δ / 2))

lemma densityBound_succ (k : ℕ) (F : ℝ → ℕ) {m : ℕ} (hm : 1 ≤ m) (δ : ℝ) :
    densityBound k F (m + 1) δ =
      densityBound k F m
          (δ / (2 * ((k + 1) ^ max 1 (F (δ / 2)) - k ^ max 1 (F (δ / 2)) : ℕ))) +
        max 1 (F (δ / 2)) := by
  obtain ⟨m, rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩
  rfl

/-- An `m`-dimensional subspace of the prefix coordinates and a line of the suffix coordinates
whose concatenations all lie in a family give an `(m + 1)`-dimensional subspace in it. -/
private lemma exists_isContained_of_concat_mem {k m p q n : ℕ} {e : Fin p ⊕ Fin q ≃ Fin n}
    {A : Finset (Fin n → Fin k)} {V : Combinatorics.Subspace (Fin m) (Fin k) (Fin p)}
    {l : Combinatorics.Line (Fin k) (Fin q)} (h : ∀ x a, Sum.elim (V x) (l a) ∈ splitWords e A) :
    ∃ W : Combinatorics.Subspace (Fin (m + 1)) (Fin k) (Fin n), IsContained W A := by
  refine ⟨(concat V (lineToSubspaceFinOne l)).reindex finSumFinEquiv (Equiv.refl _) e, ?_⟩
  intro z
  have hz : z ∘ finSumFinEquiv = Sum.elim (fun i ↦ z (Fin.castAdd 1 i)) fun _ ↦ z (Fin.last m) := by
    funext i
    cases i with
    | inl i => rfl
    | inr i => rw [Fin.eq_zero i]; rfl
  convert mem_splitWords.1 (h (fun i ↦ z (Fin.castAdd 1 i)) (z (Fin.last m))) using 1
  funext i
  simp [Combinatorics.Subspace.reindex_apply, hz]

/-- Multidimensional density Hales--Jewett: in every dimension `n ≥ densityBound k F m δ`, a family
of density `δ` over `k` letters contains an `m`-dimensional subspace. -/
lemma exists_of_density {k : ℕ} (hk : 0 < k) {F : ℝ → ℕ} (hF : IsDHJBound k F)
    {m : ℕ} (hm : 1 ≤ m) {δ : ℝ} (hδ : 0 < δ) {n : ℕ} (hn : densityBound k F m δ ≤ n)
    {A : Finset (Fin n → Fin k)} (hA : δ * (k : ℝ) ^ n ≤ #A) :
    ∃ V : Combinatorics.Subspace (Fin m) (Fin k) (Fin n), IsContained V A := by
  classical
  induction m, hm using Nat.le_induction generalizing δ n with
  | base => exact exists_one_of_density (hF δ hδ n hn) hA
  | succ m hm ih =>
    rw [densityBound_succ k F hm] at hn
    set q := max 1 (F (δ / 2))
    have hpq : n - q + q = n := Nat.sub_add_cancel (by omega)
    obtain ⟨l, hl⟩ := exists_common_dense_line (A := splitWords (cutEquiv hpq) A) hk hδ
      (hF _ (half_pos hδ) q (le_max_right _ _)) (by simpa using density_le_of_card_le hk hA)
    obtain ⟨V, hV⟩ := ih (div_pos hδ (mul_pos two_pos (Nat.cast_pos.2 (Nat.sub_pos_of_lt
      (Nat.pow_lt_pow_left (lt_add_one k) (by positivity)))))) (by omega)
      (card_le_of_density_le hk hl)
    exact exists_isContained_of_concat_mem fun x ↦ (mem_filter.1 (hV x)).2

/-- The subspace of a coordinate block whose parameter directions are all of its coordinates. -/
def blockSubspace (α : Type*) (m : ℕ) : Combinatorics.Subspace (Fin m) α (Fin m) where
  idxFun i := Sum.inr i
  proper e := ⟨e, rfl⟩

@[simp]
lemma blockSubspace_apply {α : Type*} {m : ℕ} (x : Fin m → α) : blockSubspace α m x = x := by
  funext i
  exact (blockSubspace α m).apply_inr rfl

/-- Prepend a fixed block of letters to the coordinates of a subspace. -/
def prependFixed {α η : Type*} {m p : ℕ} (u : Fin m → α)
    (V : Combinatorics.Subspace η α (Fin p)) : Combinatorics.Subspace η α (Fin (m + p)) :=
  transportSubspace finSumFinEquiv.symm u V

@[simp]
lemma prependFixed_apply {α η : Type*} {m p : ℕ} (u : Fin m → α)
    (V : Combinatorics.Subspace η α (Fin p)) (x : η → α) :
    prependFixed u V x = Sum.elim u (V x) ∘ finSumFinEquiv.symm :=
  transportSubspace_apply finSumFinEquiv.symm u V x

/-- Regroup a cut of the coordinates following a fixed block. -/
def prependCoords {m p q r : ℕ} (e : Fin p ⊕ Fin q ≃ Fin r) :
    Fin (m + p) ⊕ Fin q ≃ Fin m ⊕ Fin r :=
  ((finSumFinEquiv.symm.sumCongr (Equiv.refl (Fin q))).trans
      (Equiv.sumAssoc (Fin m) (Fin p) (Fin q))).trans ((Equiv.refl (Fin m)).sumCongr e)

/-- Prepend a fixed coordinate block to a cut of the remaining coordinates. -/
def prependCut {m p q r n : ℕ} (h : m + r = n) (e : Fin p ⊕ Fin q ≃ Fin r) :
    Fin (m + p) ⊕ Fin q ≃ Fin n :=
  (prependCoords e).trans (cutEquiv h)

/-- Regrouping the coordinates identifies a prepended word with the concatenation of the fixed
block and the cut word. -/
lemma concat_prependFixed {alphabet η m p q r : ℕ} (e : Fin p ⊕ Fin q ≃ Fin r)
    (u : Fin m → Fin alphabet) (V : Combinatorics.Subspace (Fin η) (Fin alphabet) (Fin p))
    (x : Fin η → Fin alphabet) (y : Fin q → Fin alphabet) :
    Sum.elim (prependFixed u V x) y ∘ (prependCoords e).symm =
      Sum.elim u (Sum.elim (V x) y ∘ e.symm) := by
  funext s
  cases s with
  | inl a => simp [prependCoords]
  | inr b =>
      cases hb : e.symm b <;> simp [prependCoords, hb]

/-- The same identification stated for the cut of the ambient coordinates. -/
lemma concat_prependFixed_cut {alphabet η m p q r n : ℕ} (h : m + r = n)
    (e : Fin p ⊕ Fin q ≃ Fin r) (u : Fin m → Fin alphabet)
    (V : Combinatorics.Subspace (Fin η) (Fin alphabet) (Fin p))
    (x : Fin η → Fin alphabet) (y : Fin q → Fin alphabet) :
    Sum.elim (prependFixed u V x) y ∘ (prependCut h e).symm =
      Sum.elim u (Sum.elim (V x) y ∘ e.symm) ∘
        (cutEquiv h).symm := by
  rw [← concat_prependFixed e u V x y]
  rfl

/-- The suffix fibers of a prepended cut are the suffix fibers of the family already restricted
to the fixed prefix block. -/
lemma fiber_splitWords_prependCut {alphabet η m p q r n : ℕ} (h : m + r = n)
    (e : Fin p ⊕ Fin q ≃ Fin r) (A : Finset (Fin n → Fin alphabet)) (u : Fin m → Fin alphabet)
    (V : Combinatorics.Subspace (Fin η) (Fin alphabet) (Fin p)) (x : Fin η → Fin alphabet) :
    fiber (splitWords (prependCut h e) A) (prependFixed u V x) =
      fiber (splitWords e (fiber (splitWords (cutEquiv h) A) u)) (V x) := by
  ext y
  simp only [mem_fiber, mem_splitWords]
  rw [concat_prependFixed_cut]

/-- A prefix fiber sparser than the ambient density by `ε` forces another prefix fiber denser
than the ambient density by a fixed amount. -/
lemma exists_denser_fiber {alphabet m q : ℕ} (halphabet : 0 < alphabet) {ε : ℝ} (hε : 0 < ε)
    {A : Finset (Fin m ⊕ Fin q → Fin alphabet)} {u₀ : Fin m → Fin alphabet}
    (hu₀ : ((fiber A u₀).dens : ℝ) < (A.dens : ℝ) - ε) :
    ∃ u, (A.dens : ℝ) + ε / (alphabet : ℝ) ^ m ≤ ((fiber A u).dens : ℝ) := by
  by_contra! h
  have hpow : (0 : ℝ) < (alphabet : ℝ) ^ m := pow_pos (Nat.cast_pos.2 halphabet) m
  have hsum : ∑ u : Fin m → Fin alphabet,
      ((A.dens : ℝ) + ε / (alphabet : ℝ) ^ m - (fiber A u).dens) = ε := by
    rw [sum_sub_distrib, sum_const, ← card_mul_expect, average_density_fiber, card_univ,
      nsmul_eq_mul]
    simp only [Fintype.card_pi_const, Fintype.card_fin, Nat.cast_pow]
    rw [mul_add, mul_div_cancel₀ _ hpow.ne']
    ring
  linarith [(single_le_sum (fun u _ ↦ sub_nonneg.2 (h u).le) (mem_univ u₀)).trans_eq hsum,
    div_pos hε hpow]

/-- Every word family in dimension `n` has a cut into a prefix and a nonempty suffix, and a subspace
of the prefix above which all fibers are almost as dense as the whole family. -/
def VariableCutFibersSufficient (alphabet dimension : ℕ) (ε : ℝ) (n : ℕ) : Prop :=
  ∀ A : Finset (Fin n → Fin alphabet),
    ∃ p q : ℕ, ∃ e : Fin p ⊕ Fin q ≃ Fin n, 0 < q ∧
      ∃ V : Combinatorics.Subspace (Fin dimension) (Fin alphabet) (Fin p),
        ∀ x, (A.dens : ℝ) - ε ≤ ((fiber (splitWords e A) (V x)).dens : ℝ)

/-- Cutting off a first block of coordinates either leaves every suffix fiber almost as dense as the
family, or gives a suffix fiber denser than the family by `ε / alphabet ^ dimension`. -/
private lemma forall_or_exists_denser_fiber {alphabet dimension r n : ℕ} (halphabet : 0 < alphabet)
    {ε : ℝ} (hε : 0 < ε) (hd : dimension + r = n) (A : Finset (Fin n → Fin alphabet)) :
    (∀ u, (A.dens : ℝ) - ε ≤ ((fiber (splitWords (cutEquiv hd) A) u).dens : ℝ)) ∨
      ∃ u, (A.dens : ℝ) + ε / (alphabet : ℝ) ^ dimension ≤
        ((fiber (splitWords (cutEquiv hd) A) u).dens : ℝ) := by
  rw [or_iff_not_imp_left, not_forall]
  rintro ⟨u₀, hu₀⟩
  simpa using exists_denser_fiber halphabet hε (A := splitWords (cutEquiv hd) A) (u₀ := u₀)
    (by rw [dens_splitWords]; exact not_le.1 hu₀)

/-- The variable-cut lemma by density increments: as long as at most `t` increments of
`ε / alphabet ^ dimension` fit below density one, `t + 1` blocks of `dimension` coordinates
suffice. Each block either leaves all suffix fibers almost as dense as the family, or passes to a
denser suffix fiber. -/
private lemma exists_variableCut_of_one_le_add_mul {alphabet dimension : ℕ}
    (halphabet : 0 < alphabet) {ε : ℝ} (hε : 0 < ε) (t : ℕ) {n : ℕ}
    (hn : dimension * (t + 1) < n) (A : Finset (Fin n → Fin alphabet))
    (hA : 1 ≤ (A.dens : ℝ) + t * (ε / (alphabet : ℝ) ^ dimension)) :
    ∃ p q : ℕ, ∃ e : Fin p ⊕ Fin q ≃ Fin n, 0 < q ∧
      ∃ V : Combinatorics.Subspace (Fin dimension) (Fin alphabet) (Fin p),
        ∀ x, (A.dens : ℝ) - ε ≤ ((fiber (splitWords e A) (V x)).dens : ℝ) := by
  induction t using Nat.strong_induction_on generalizing n A with
  | _ t ih =>
    have hdn : dimension < n := (Nat.le_mul_of_pos_right _ t.succ_pos).trans_lt hn
    have hd : dimension + (n - dimension) = n := by omega
    obtain h | ⟨u, hu⟩ := forall_or_exists_denser_fiber halphabet hε hd A
    · exact ⟨dimension, n - dimension, cutEquiv hd, by omega, blockSubspace _ dimension,
        by simpa using h⟩
    have hε' := div_pos hε (pow_pos (Nat.cast_pos.2 halphabet) dimension)
    obtain _ | t := t
    · rw [Nat.cast_zero, zero_mul, add_zero] at hA
      linarith [hu.trans (by exact_mod_cast dens_le_one : _ ≤ (1 : ℝ))]
    obtain ⟨p, q, e, hq, V, hV⟩ := ih t (lt_add_one t)
      (Nat.lt_sub_of_add_lt (by rwa [mul_add_one] at hn)) (fiber (splitWords (cutEquiv hd) A) u)
      (by rw [Nat.cast_add_one] at hA; linarith)
    refine ⟨dimension + p, q, prependCut hd e, hq, prependFixed u V, ?_⟩
    intro x
    rw [fiber_splitWords_prependCut]
    linarith [hV x]

/-- An ambient dimension sufficient for the variable-cut uniform-fibers lemma: one coordinate block
for each possible density increment, and one more coordinate. -/
noncomputable def variableCutFibersBound (alphabet dimension : ℕ) (ε : ℝ) : ℕ :=
  dimension * (⌊(alphabet : ℝ) ^ dimension / ε⌋₊ + 1 + 1) + 1

/-- `VariableCutFibersSufficient alphabet dimension ε n` holds for every
`n ≥ variableCutFibersBound alphabet dimension ε`. -/
lemma variableCutFibersSufficient_of_le {alphabet dimension : ℕ}
    (hdimension : 1 ≤ dimension) {ε : ℝ} (hε : 0 < ε) {n : ℕ}
    (hn : variableCutFibersBound alphabet dimension ε ≤ n) :
    VariableCutFibersSufficient alphabet dimension ε n := by
  rw [variableCutFibersBound] at hn
  intro A
  obtain rfl | halphabet := Nat.eq_zero_or_pos alphabet
  · have hdn : dimension < n := (Nat.le_mul_of_pos_right _ (by omega)).trans_lt hn
    exact ⟨dimension, n - dimension, cutEquiv (by omega), by omega,
      emptyAlphabetSubspace hdimension le_rfl, fun x ↦ (x ⟨0, hdimension⟩).elim0⟩
  refine exists_variableCut_of_one_le_add_mul halphabet hε _ hn A
    (le_add_of_nonneg_of_le (by positivity) ?_)
  rw [mul_div_assoc', ← div_div_eq_mul_div, one_le_div (by positivity)]
  exact_mod_cast (Nat.lt_floor_add_one _).le

/-- The variable-cut dimension is monotone in the dimension of the subspace and antitone in the
tolerance. -/
lemma variableCutFibersBound_mono {a d d' : ℕ} {ε ε' : ℝ} (ha : 1 ≤ a) (hd : d ≤ d')
    (hε' : 0 < ε') (hε : ε' ≤ ε) :
    variableCutFibersBound a d ε ≤ variableCutFibersBound a d' ε' := by
  unfold variableCutFibersBound
  gcongr
  exact_mod_cast ha

/-- Double counting: for a relation between two finite types, the average density of the sets
of related elements is the same from either side. -/
lemma expect_dens_filter_comm {X Y : Type*} [Fintype X] [Fintype Y] (P : X → Y → Prop)
    [∀ x y, Decidable (P x y)] :
    𝔼 x, ((univ.filter (P x)).dens : ℝ) = 𝔼 y, ((univ.filter fun x ↦ P x y).dens : ℝ) := by
  simp_rw [← expect_indicator_one]
  rw [expect_comm]
  simp [Set.indicator_apply]

/-- Averaging restricted-parameter slice densities over suffixes equals averaging their ambient
fiber densities over restricted parameter words. -/
lemma average_restrictedParameterSlice {k M : ℕ}
    {ι κ : Type*} [Fintype (κ → Fin (k + 1))]
    [DecidableEq (ι ⊕ κ → Fin (k + 1))]
    (A : Finset (ι ⊕ κ → Fin (k + 1)))
    (W : Combinatorics.Subspace (Fin M) (Fin (k + 1)) ι) :
    expect univ (fun y : κ → Fin (k + 1) ↦
      ((univ.filter fun x : Fin M → Fin k ↦
        Sum.elim (W (Fin.castSucc ∘ x)) y ∈ A).dens : ℝ)) =
      expect univ (fun x : Fin M → Fin k ↦
        ((fiber A (W (Fin.castSucc ∘ x))).dens : ℝ)) :=
  (expect_dens_filter_comm fun x y ↦ Sum.elim (W (Fin.castSucc ∘ x)) y ∈ A).symm

/-- Averaging a pointwise-dense family of suffix fibers produces one suffix above which the
restricted parameter family is dense. -/
lemma exists_dense_suffix_of_restricted_fibers {k M : ℕ} (hk : 0 < k) {δ : ℝ}
    {ι κ : Type*} [Fintype (κ → Fin (k + 1))]
    [DecidableEq (ι ⊕ κ → Fin (k + 1))]
    {A : Finset (ι ⊕ κ → Fin (k + 1))}
    {W : Combinatorics.Subspace (Fin M) (Fin (k + 1)) ι}
    (hW : ∀ x : Fin M → Fin k,
      δ / 2 ≤ ((fiber A (W (Fin.castSucc ∘ x))).dens : ℝ)) :
    ∃ y : κ → Fin (k + 1),
      δ / 2 ≤
        ((univ.filter fun x : Fin M → Fin k ↦
          Sum.elim (W (Fin.castSucc ∘ x)) y ∈ A).dens : ℝ) := by
  let : Nonempty (Fin k) := ⟨⟨0, hk⟩⟩
  obtain ⟨y, -, hy⟩ := exists_le_of_le_expect univ_nonempty
    ((le_expect univ_nonempty fun x _ ↦ hW x).trans_eq (average_restrictedParameterSlice A W).symm)
  exact ⟨y, hy⟩

/-- Extend a restricted parameter subspace to the full alphabet, attach a fixed suffix, and
transport the resulting subspace along an equivalence of ambient coordinates. -/
lemma extend_restricted_subspace {k m M : ℕ} {ι κ ζ : Type*}
    [DecidableEq (ζ → Fin (k + 1))] {e : ι ⊕ κ ≃ ζ}
    {A : Finset (ζ → Fin (k + 1))}
    {W : Combinatorics.Subspace (Fin M) (Fin (k + 1)) ι} {y : κ → Fin (k + 1)}
    {S : Combinatorics.Subspace (Fin m) (Fin k) (Fin M)}
    (hS : ∀ x, (Sum.elim (W (Fin.castSucc ∘ S x)) y) ∘ e.symm ∈ A) :
    ∃ V : Combinatorics.Subspace (Fin m) (Fin (k + 1)) ζ,
      restrictAlphabet V Fin.castSuccEmb ⊆ A := by
  use compose (fixSuffixReindex e W y) (map Fin.castSucc S)
  intro w hw
  obtain ⟨x, -, rfl⟩ := mem_image.1 hw
  simpa using hS x

/-- A dimension in which every family of density `δ` over `k + 1` letters contains the `Fin k`
restriction of an `m`-dimensional subspace, given a bound `F` for density Hales--Jewett over `k`
letters. -/
noncomputable def restrictAlphabetBound (k : ℕ) (F : ℝ → ℕ) (m : ℕ) (δ : ℝ) : ℕ :=
  variableCutFibersBound (k + 1) (max 1 (densityBound k F m (δ / 2))) (δ / 2)

/-- In every dimension `n ≥ restrictAlphabetBound k F m δ`, a family of density `δ` over `k + 1`
letters contains the `Fin k` restriction of an `m`-dimensional subspace. -/
lemma exists_restrictAlphabet_subset {k : ℕ} (hk : 0 < k) {F : ℝ → ℕ} (hF : IsDHJBound k F)
    {m : ℕ} (hm : 1 ≤ m) {δ : ℝ} (hδ : 0 < δ)
    {n : ℕ} (hn : restrictAlphabetBound k F m δ ≤ n)
    {A : Finset (Fin n → Fin (k + 1))} (hA : δ * (k + 1 : ℝ) ^ n ≤ #A) :
    ∃ V : Combinatorics.Subspace (Fin m) (Fin (k + 1)) (Fin n),
      restrictAlphabet V Fin.castSuccEmb ⊆ A := by
  classical
  have hA' := density_le_of_card_le k.succ_pos (A := A) (δ := δ) (by exact_mod_cast hA)
  obtain ⟨p, q, e, -, W, hW⟩ :=
    variableCutFibersSufficient_of_le (le_max_left _ _) (half_pos hδ) hn A
  obtain ⟨y, hy⟩ := exists_dense_suffix_of_restricted_fibers hk (δ := δ) (A := splitWords e A)
    (W := W) fun x ↦ by linarith [hW (Fin.castSucc ∘ x)]
  obtain ⟨S, hS⟩ := exists_of_density hk hF hm (half_pos hδ) (le_max_right 1 _)
    (card_le_of_density_le hk hy)
  refine extend_restricted_subspace (e := e) (W := W) (y := y) (S := S) ?_
  intro x
  simpa using hS x

end Subspace
end DensityHalesJewett

end Part10_UniformFibers

/- ===== Part 11: DensityHalesJewett/Insensitive.lean (Gabriel Dahia, Apache-2.0) ===== -/

section Part11_Insensitive

/-
Copyright (c) 2026 Gabriel Dahia. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Gabriel Dahia
-/

/-
# Insensitive word families and tilings

Boolean closure of insensitive families and the subspace-tiling results used in the density
increment argument.
-/

open Finset
open Combinatorics
open scoped BigOperators

namespace DensityHalesJewett

/-- Two words are equivalent after freely interchanging the letters `i` and `j`. -/
def InsensitiveEquiv {α ι : Type*} (i j : α) (x y : ι → α) : Prop :=
  ∀ a, a ≠ i → a ≠ j → ∀ c, (x c = a ↔ y c = a)

/-- Membership in an `(i,j)`-insensitive family is constant on insensitive-equivalence classes. -/
def IsInsensitive {α ι : Type*} (i j : α) (D : Finset (ι → α)) : Prop :=
  ∀ ⦃x y⦄, InsensitiveEquiv i j x y → (x ∈ D ↔ y ∈ D)

/-- Transport a word family along an equivalence of coordinate types. -/
def transportWords {α ι ι' : Type*}
    (e : ι ≃ ι') (D : Finset (ι → α)) : Finset (ι' → α) :=
  D.map ((e.arrowCongr (Equiv.refl α)).toEmbedding)

@[simp]
lemma mem_transportWords {α ι ι' : Type*}
    {e : ι ≃ ι'} {D : Finset (ι → α)} {w : ι' → α} :
    w ∈ transportWords e D ↔ w ∘ e ∈ D := by
  rw [transportWords, mem_map_equiv]
  rfl

@[simp]
lemma dens_transportWords {α ι ι' : Type*} [Fintype (ι → α)] [Fintype (ι' → α)]
    (e : ι ≃ ι') (D : Finset (ι → α)) : (transportWords e D).dens = D.dens := by
  rw [transportWords, dens_map_equiv]

/-- Intersecting a family with a subspace range factors its ambient density into relative density
and range density. -/
lemma Subspace.dens_inter_range {η α ι : Type*} [Fintype (η → α)] [Fintype (ι → α)]
    [DecidableEq (ι → α)] (W : Combinatorics.Subspace η α ι) (A : Finset (ι → α)) :
    ((A ∩ range W).dens : ℝ) = (relativeDensity W A : ℝ) * ((range W).dens : ℝ) := by
  classical
  have hA : A ∩ range W = (univ.filter fun x ↦ W x ∈ A).image W := by
    ext w
    simp only [range, mem_inter, mem_image, mem_filter, mem_univ, true_and]
    grind
  rw [hA, relativeDensity, nnratCast_dens (range W), range,
    card_image_of_injective _ (Subspace.injective W), card_univ, ← mul_div_assoc,
    nnratCast_dens_mul_natCast_card, nnratCast_dens,
    card_image_of_injective _ (Subspace.injective W)]

namespace IsInsensitive

/-- Reindexing coordinates preserves insensitivity. -/
lemma reindex {α ι ι' : Type*}
    {i j : α} {D : Finset (ι → α)} (e : ι ≃ ι') (hD : IsInsensitive i j D) :
    IsInsensitive i j (DensityHalesJewett.transportWords e D) := by
  intro x y hxy
  simp only [mem_transportWords]
  apply hD
  intro a hai haj c
  exact hxy a hai haj (e c)

/-- Fixing a prefix of coordinates preserves insensitivity of the remaining section. -/
lemma fiberSection {α ι κ : Type*} [Fintype (κ → α)] [DecidableEq (ι ⊕ κ → α)]
    {i j : α} {D : Finset (ι ⊕ κ → α)} (hD : IsInsensitive i j D) (v : ι → α) :
    IsInsensitive i j (DensityHalesJewett.fiber D v) := by
  intro x y hxy
  simp only [mem_fiber]
  apply hD
  intro a hai haj c
  cases c with
  | inl c => simp only [Sum.elim_inl]
  | inr c => exact hxy a hai haj c

/-- Complements preserve insensitivity. -/
lemma compl {α ι : Type*} [Fintype (ι → α)] [DecidableEq (ι → α)]
    {i j : α} {D : Finset (ι → α)} (hD : IsInsensitive i j D) :
    IsInsensitive i j Dᶜ := by
  intro x y hxy
  simp only [mem_compl, hD hxy]

/-- The part of `D` left uncovered by a set of subspaces. -/
noncomputable def uncovered {η α ι : Type*} [Fintype (η → α)]
    [DecidableEq (ι → α)] (D : Finset (ι → α))
    (𝒱 : Set (Combinatorics.Subspace η α ι)) : Finset (ι → α) := by
  classical
  exact D.filter fun w ↦ ∀ V ∈ 𝒱, w ∉ Subspace.range V

@[simp]
lemma mem_uncovered {η α ι : Type*} [Fintype (η → α)] [DecidableEq (ι → α)]
    {D : Finset (ι → α)} {𝒱 : Set (Combinatorics.Subspace η α ι)} {w : ι → α} :
    w ∈ uncovered D 𝒱 ↔ w ∈ D ∧ ∀ V ∈ 𝒱, w ∉ Subspace.range V := by
  simp [uncovered]

@[simp]
lemma uncovered_empty {η α ι : Type*} [Fintype (η → α)] [DecidableEq (ι → α)]
    (D : Finset (ι → α)) :
    uncovered D (∅ : Set (Combinatorics.Subspace η α ι)) = D := by
  ext w
  simp

/-- Placing two sets of subspaces one after the other leaves the same part uncovered as placing
both at once. -/
lemma uncovered_union {η α ι : Type*} [Fintype (η → α)] [DecidableEq (ι → α)]
    (D : Finset (ι → α)) (𝒱 𝒲 : Set (Combinatorics.Subspace η α ι)) :
    uncovered D (𝒱 ∪ 𝒲) = uncovered (uncovered D 𝒱) 𝒲 := by
  ext w
  simp [or_imp, forall_and, and_assoc]

/-- The intersection of a finite indexed family of finite sets. -/
noncomputable def intersection {r : ℕ} {X : Type*} [Fintype X]
    (D : Fin r → Finset X) : Finset X := by
  classical
  exact univ.inf D

@[simp]
lemma mem_intersection {r : ℕ} {X : Type*} [Fintype X]
    {D : Fin r → Finset X} {x : X} :
    x ∈ intersection D ↔ ∀ i, x ∈ D i := by
  simp [intersection, ← singleton_subset_iff, Finset.le_inf_iff]

/-- Splitting off the last family of an intersection. -/
lemma intersection_eq_inter_last {r : ℕ} {X : Type*} [Fintype X] [DecidableEq X]
    (D : Fin (r + 1) → Finset X) :
    intersection D = intersection (fun i ↦ D i.castSucc) ∩ D (Fin.last r) := by
  ext x
  simp [Fin.forall_fin_succ']

/-- `𝒱` is a tiling of part of `D`: a finite family of pairwise disjoint subspaces, all contained
in `D`. -/
structure IsTiling {η α ι : Type*} [Fintype (η → α)] [DecidableEq (ι → α)]
    (𝒱 : Set (Combinatorics.Subspace η α ι)) (D : Finset (ι → α)) : Prop where
  finite : 𝒱.Finite
  isContained : ∀ V ∈ 𝒱, Subspace.IsContained V D
  pairwiseDisjoint : 𝒱.PairwiseDisjoint fun V ↦ (Subspace.range V : Set (ι → α))

namespace IsTiling

variable {η α ι : Type*} [Fintype (η → α)] [DecidableEq (ι → α)] {D : Finset (ι → α)}
  {𝒱 𝒲 : Set (Combinatorics.Subspace η α ι)}

lemma empty : IsTiling (∅ : Set (Combinatorics.Subspace η α ι)) D :=
  ⟨Set.finite_empty, by simp, Set.pairwiseDisjoint_empty⟩

/-- A tiling of part of `D`, together with a tiling of part of what it leaves uncovered, is a
tiling of part of `D`. -/
lemma union (h𝒱 : IsTiling 𝒱 D) (h𝒲 : IsTiling 𝒲 (uncovered D 𝒱)) :
    IsTiling (𝒱 ∪ 𝒲) D where
  finite := h𝒱.finite.union h𝒲.finite
  isContained := by
    rintro V (hV | hV) x
    · exact h𝒱.isContained V hV x
    · exact (mem_uncovered.1 (h𝒲.isContained V hV x)).1
  pairwiseDisjoint := by
    refine h𝒱.pairwiseDisjoint.union h𝒲.pairwiseDisjoint ?_
    intro V hV W hW _
    rw [Set.disjoint_left]
    intro w hwV hwW
    obtain ⟨x, rfl⟩ := Subspace.mem_range.1 hwW
    exact (mem_uncovered.1 (h𝒲.isContained W hW x)).2 V hV hwV

/-- The part of `D` covered by a tiling is the union of its subspaces. -/
lemma sdiff_uncovered_eq_biUnion (h : IsTiling 𝒱 D) :
    D \ uncovered D 𝒱 = h.finite.toFinset.biUnion Subspace.range := by
  ext x
  simp only [mem_sdiff, mem_uncovered, mem_biUnion, Set.Finite.mem_toFinset, Subspace.mem_range,
    not_and, not_forall, not_not, exists_prop]
  constructor
  · rintro ⟨hx, hcovered⟩
    exact hcovered hx
  · rintro ⟨V, hV, y, rfl⟩
    exact ⟨h.isContained V hV y, fun _ ↦ ⟨V, hV, y, rfl⟩⟩

/-- The subspaces of a tiling split every family along the part of `D` they cover. -/
lemma sum_dens_inter_range [Fintype (ι → α)] (h : IsTiling 𝒱 D) (B : Finset (ι → α)) :
    ∑ W ∈ h.finite.toFinset, ((B ∩ Subspace.range W).dens : ℝ) =
      ((B ∩ (D \ uncovered D 𝒱)).dens : ℝ) := by
  rw [h.sdiff_uncovered_eq_biUnion, inter_biUnion, dens_biUnion, NNRat.cast_sum]
  intro V hV W hW hVW
  exact (disjoint_coe.1 (h.pairwiseDisjoint (by simpa using hV) (by simpa using hW) hVW)).mono
    inter_subset_right inter_subset_right

/-- If `A` has density at least `ε` relative to the nonempty part of `D` covered by a tiling, then
it has relative density at least `ε` in one of its subspaces. -/
lemma exists_le_relativeDensity [Fintype (ι → α)] [Nonempty α] (h : IsTiling 𝒱 D)
    {A : Finset (ι → α)} {ε : ℝ}
    (hne : (D \ uncovered D 𝒱).Nonempty)
    (hA : ε * ((D \ uncovered D 𝒱).dens : ℝ) ≤ ((A ∩ (D \ uncovered D 𝒱)).dens : ℝ)) :
    ∃ W ∈ 𝒱, ε ≤ (Subspace.relativeDensity W A : ℝ) := by
  have hD := h.sum_dens_inter_range univ
  simp only [univ_inter] at hD
  rw [← hD, ← h.sum_dens_inter_range A, mul_sum] at hA
  obtain ⟨V, hV, -⟩ := biUnion_nonempty.1 (h.sdiff_uncovered_eq_biUnion ▸ hne)
  obtain ⟨W, hW, hle⟩ := exists_le_of_sum_le ⟨V, hV⟩ hA
  rw [Subspace.dens_inter_range] at hle
  exact ⟨W, by simpa using hW, le_of_mul_le_mul_right hle
    (mod_cast dens_pos.2 ⟨_, Subspace.mem_range.2 ⟨Classical.arbitrary _, rfl⟩⟩)⟩

end IsTiling

/-- An ambient dimension is sufficient for tiling one-pair insensitive families: each of them has a
tiling by `m`-dimensional subspaces leaving density less than `2 * β` uncovered. -/
def TilingSufficient (k m : ℕ) (β : ℝ) (n : ℕ) : Prop :=
  ∀ i : Fin k, ∀ D : Finset (Fin n → Fin (k + 1)), IsInsensitive i.castSucc (Fin.last k) D →
    ∃ 𝒱 : Set (Combinatorics.Subspace (Fin m) (Fin (k + 1)) (Fin n)),
      IsTiling 𝒱 D ∧ ((uncovered D 𝒱).dens : ℝ) < 2 * β

lemma fiber_congr {α ι κ : Type*} [Fintype (κ → α)] [DecidableEq (ι ⊕ κ → α)]
    {i j : α} {D : Finset (ι ⊕ κ → α)} (hD : IsInsensitive i j D) {v w : ι → α}
    (hvw : InsensitiveEquiv i j v w) :
    DensityHalesJewett.fiber D v = DensityHalesJewett.fiber D w := by
  ext y
  simp only [mem_fiber]
  apply hD
  intro a hai haj c
  cases c with
  | inl c => exact hvw a hai haj c
  | inr c => simp only [Sum.elim_inr]

end IsInsensitive

/-- Regroup the coordinates `ω ⊕ ν` as `(ω ⊕ ν₁) ⊕ ν₂` along a splitting `s : ν ≃ ν₁ ⊕ ν₂`. -/
private def regroup {ι ω ν ν₁ ν₂ : Type*} (e : ι ≃ ω ⊕ ν) (s : ν ≃ ν₁ ⊕ ν₂) :
    ι ≃ (ω ⊕ ν₁) ⊕ ν₂ :=
  e.trans (((Equiv.refl ω).sumCongr s).trans (Equiv.sumAssoc ω ν₁ ν₂).symm)

private lemma concat_comp_regroup {α ι ω ν ν₁ ν₂ : Type*} (e : ι ≃ ω ⊕ ν) (s : ν ≃ ν₁ ⊕ ν₂)
    (u : ω → α) (r : ν₁ → α) (x : ν₂ → α) :
    Sum.elim (Sum.elim u r) x ∘ regroup e s = Sum.elim u (Sum.elim r x ∘ s) ∘ e := by
  funext c
  simp only [regroup, Function.comp_apply, Equiv.trans_apply]
  cases e c with
  | inl a => simp [Equiv.sumAssoc]
  | inr n => cases hn : s n <;> simp [Equiv.sumAssoc, hn]

/-- Sections over the outer coordinates and a first block are sections of sections. -/
private lemma fiber_transportWords_regroup {α ι ω ν ν₁ ν₂ : Type*}
    [Fintype α] [DecidableEq α] [Fintype ω]
    [Fintype ν] [DecidableEq ν] [Fintype ν₁] [Fintype ν₂] [DecidableEq ν₂]
    (e : ι ≃ ω ⊕ ν) (s : ν ≃ ν₁ ⊕ ν₂) (U : Finset (ι → α)) (u : ω → α) (r : ν₁ → α) :
    DensityHalesJewett.fiber (transportWords (regroup e s) U) (Sum.elim u r) =
      DensityHalesJewett.fiber
        (transportWords s (DensityHalesJewett.fiber (transportWords e U) u)) r := by
  ext x
  simp only [mem_fiber, mem_transportWords, concat_comp_regroup]

/-- Moving the last block into the outer coordinates exchanges the roles of the two blocks. -/
private lemma mem_fiber_regroup_sumComm {α ι ω ν ν₁ ν₂ : Type*}
    [Fintype α] [DecidableEq α] [Fintype ω] [Fintype ν₁] [DecidableEq ν₁] [Fintype ν₂]
    [DecidableEq ν₂]
    (e : ι ≃ ω ⊕ ν) (s : ν ≃ ν₁ ⊕ ν₂) (X : Finset (ι → α)) (u : ω → α) (y : ν₁ → α)
    (x : ν₂ → α) :
    y ∈ DensityHalesJewett.fiber
        (transportWords (regroup e (s.trans (Equiv.sumComm ν₁ ν₂))) X) (Sum.elim u x) ↔
      x ∈ DensityHalesJewett.fiber (transportWords (regroup e s) X) (Sum.elim u y) := by
  have hswap : Sum.elim x y ∘ s.trans (Equiv.sumComm ν₁ ν₂) = Sum.elim y x ∘ s := by
    funext c
    simp only [Function.comp_apply, Equiv.trans_apply]
    cases s c <;> rfl
  simp only [mem_fiber, mem_transportWords, concat_comp_regroup, hswap]

/-- Sections commute with set difference. -/
private lemma fiber_transportWords_sdiff {α ι ω ν : Type*}
    [Fintype α] [DecidableEq α] [Fintype ι] [Fintype ω]
    [Fintype ν] [DecidableEq ν]
    (e : ι ≃ ω ⊕ ν) (A B : Finset (ι → α)) (v : ω → α) :
    DensityHalesJewett.fiber (transportWords e (A \ B)) v =
      DensityHalesJewett.fiber (transportWords e A) v \
        DensityHalesJewett.fiber (transportWords e B) v := by
  ext y
  simp only [mem_sdiff, mem_fiber, mem_transportWords]

/-- Removing a subset from a family subtracts its density. -/
private lemma dens_sdiff_of_subset {X : Type*} [Fintype X] [DecidableEq X] {A B : Finset X}
    (h : B ⊆ A) : (((A \ B).dens : ℝ)) = (A.dens : ℝ) - (B.dens : ℝ) := by
  push_cast [← dens_sdiff_add_dens_eq_dens h]
  ring

/-- A nonempty family occupies at least one point of the ambient cube. -/
private lemma one_div_card_le_dens {X : Type*} [Fintype X] {A : Finset X} (h : A.Nonempty) :
    1 / (Fintype.card X : ℝ) ≤ (A.dens : ℝ) := by
  rw [nnratCast_dens]
  gcongr
  exact_mod_cast h.card_pos

/-- An insensitive family that is dense in a large enough block contains a full subspace: the
restricted-alphabet subspace lemma gives the `Fin k`-restricted range, and insensitivity
extends containment to the whole parameter cube. -/
lemma exists_isContained_of_insensitive {k m b : ℕ} {F : ℝ → ℕ} (hF : IsDHJBound k F)
    (hm : 1 ≤ m) {i : Fin k} {β : ℝ} (hβ : 0 < β)
    (hb : Subspace.restrictAlphabetBound k F m β ≤ b)
    {E : Finset (Fin b → Fin (k + 1))}
    (hE : IsInsensitive i.castSucc (Fin.last k) E) (hdens : β ≤ (E.dens : ℝ)) :
    ∃ V : Combinatorics.Subspace (Fin m) (Fin (k + 1)) (Fin b), Subspace.IsContained V E := by
  obtain ⟨V, hV⟩ :=
    Subspace.exists_restrictAlphabet_subset i.pos hF hm hβ hb
      (by exact_mod_cast Subspace.card_le_of_density_le (Nat.succ_pos k) hdens)
  use V
  intro x
  refine (hE ?_).mpr
    (hV (mem_image.mpr ⟨fun e ↦ if h : x e = Fin.last k then i else (x e).castPred h,
      mem_univ _, rfl⟩))
  intro a hai hal c
  cases hc : V.idxFun c with
  | inl t => simp only [V.apply_inl hc]
  | inr e =>
      simp only [V.apply_inr hc, Function.comp_apply]
      by_cases hx : x e = Fin.last k
      · rw [dif_pos hx, hx, Fin.castSuccEmb_apply]  -- rm-sz port: dif_pos, dif_neg replace dite_eq_left, dite_eq_right
        apply iff_of_false
        · intro h
          exact hal h.symm
        · intro h
          exact hai h.symm
      · rw [dif_neg hx, Fin.castSuccEmb_apply, Fin.castSucc_castPred]  -- rm-sz port: dif_pos, dif_neg replace dite_eq_left, dite_eq_right

/-- A canonical subspace contained in a family, depending on nothing but the family. -/
noncomputable def pickSubspace {k m b : ℕ} (hm : 1 ≤ m) (hmb : m ≤ b)
    (E : Finset (Fin b → Fin (k + 1))) :
    Combinatorics.Subspace (Fin m) (Fin (k + 1)) (Fin b) := by
  classical
  exact if h : ∃ V : Combinatorics.Subspace (Fin m) (Fin (k + 1)) (Fin b),
      Subspace.IsContained V E then Classical.choose h
    else Subspace.repeatInitial (Fin (k + 1)) hm hmb

lemma pickSubspace_isContained {k m b : ℕ} (hm : 1 ≤ m) (hmb : m ≤ b)
    {E : Finset (Fin b → Fin (k + 1))}
    (h : ∃ V : Combinatorics.Subspace (Fin m) (Fin (k + 1)) (Fin b),
      Subspace.IsContained V E) :
    Subspace.IsContained (pickSubspace hm hmb E) E := by
  classical
  rw [pickSubspace, dif_pos h]  -- rm-sz port: dif_pos, dif_neg replace dite_eq_left, dite_eq_right
  exact Classical.choose_spec h

namespace IsInsensitive

/-- Place, over each word `z` on the outer coordinates, the subspaces `tiles z` of the block
coordinates. -/
def placeTiles {α η ι ζ ν : Type*} (e : ι ≃ ζ ⊕ ν)
    (tiles : (ζ → α) → Set (Combinatorics.Subspace η α ν)) :
    Set (Combinatorics.Subspace η α ι) :=
  ⋃ z, transportSubspace e z '' tiles z

private lemma elim_comp_eq_elim_comp_iff {α ι ζ ν : Type*} {e : ι ≃ ζ ⊕ ν} {a a' : ζ → α}
    {b b' : ν → α} : Sum.elim a b ∘ e = Sum.elim a' b' ∘ e ↔ a = a' ∧ b = b' := by
  rw [e.surjective.injective_comp_right.eq_iff]
  constructor
  · intro h
    exact ⟨funext fun c ↦ congrFun h (.inl c), funext fun c ↦ congrFun h (.inr c)⟩
  · rintro ⟨rfl, rfl⟩
    rfl

variable {k m : ℕ}

/-- Tilings of the sections over the outer coordinates, placed over their outer words, form a
tiling of the whole family. -/
lemma IsTiling.placeTiles {ι ζ ν : Type*} [Fintype ι] [Fintype ζ] [Fintype ν] [DecidableEq ν]
    {e : ι ≃ ζ ⊕ ν} {D : Finset (ι → Fin (k + 1))}
    {tiles : (ζ → Fin (k + 1)) → Set (Combinatorics.Subspace (Fin m) (Fin (k + 1)) ν)}
    (h : ∀ z, IsTiling (tiles z) (fiber (transportWords e D) z)) :
    IsTiling (placeTiles e tiles) D where
  finite := Set.finite_iUnion fun z ↦ (h z).finite.image _
  isContained := by
    simp only [IsInsensitive.placeTiles, Set.mem_iUnion, Set.mem_image]
    rintro _ ⟨z, W, hW, rfl⟩ x
    simpa using (h z).isContained W hW x
  pairwiseDisjoint := by
    rw [Set.pairwiseDisjoint_iff]
    simp only [IsInsensitive.placeTiles, Set.mem_iUnion, Set.mem_image]
    rintro _ ⟨z, W, hW, rfl⟩ _ ⟨z', W', hW', rfl⟩ ⟨w, hw, hw'⟩
    obtain ⟨x, rfl⟩ := Subspace.mem_range.1 hw
    obtain ⟨x', hx'⟩ := Subspace.mem_range.1 hw'
    rw [transportSubspace_apply, transportSubspace_apply, elim_comp_eq_elim_comp_iff] at hx'
    obtain ⟨rfl, hx'⟩ := hx'
    rw [Set.pairwiseDisjoint_iff.1 (h z').pairwiseDisjoint hW hW'
      ⟨W x, Subspace.mem_range.2 ⟨x, rfl⟩, Subspace.mem_range.2 ⟨x', hx'⟩⟩]

/-- The section of the uncovered part over an outer word is the part of the section that its own
tiles leave uncovered. -/
lemma fiber_uncovered_placeTiles {ι ζ ν : Type*} [Fintype ι] [Fintype ζ] [Fintype ν]
    [DecidableEq ν] (e : ι ≃ ζ ⊕ ν) (D : Finset (ι → Fin (k + 1)))
    (tiles : (ζ → Fin (k + 1)) → Set (Combinatorics.Subspace (Fin m) (Fin (k + 1)) ν))
    (z : ζ → Fin (k + 1)) :
    fiber (transportWords e (uncovered D (placeTiles e tiles))) z =
      uncovered (fiber (transportWords e D) z) (tiles z) := by
  ext y
  simp only [mem_fiber, mem_transportWords, mem_uncovered, IsInsensitive.placeTiles,
    Set.mem_iUnion, Set.mem_image, forall_exists_index, and_imp]
  rw [and_congr_right_iff]
  intro _
  constructor
  · intro h W hW hyW
    obtain ⟨x, rfl⟩ := Subspace.mem_range.1 hyW
    exact h _ z W hW rfl (Subspace.mem_range.2 ⟨x, by simp⟩)
  · rintro h _ z' W hW rfl hyW
    obtain ⟨x, hx⟩ := Subspace.mem_range.1 hyW
    rw [transportSubspace_apply, elim_comp_eq_elim_comp_iff] at hx
    obtain ⟨rfl, rfl⟩ := hx
    exact h W hW (Subspace.mem_range.2 ⟨x, rfl⟩)

/-- Tilings of the sections over the outer coordinates, each leaving density less than `c`
uncovered, give a tiling of the whole family leaving density less than `c` uncovered. -/
private lemma exists_tiling_of_sections {ι ζ ν : Type*} [Fintype ι] [DecidableEq ι] [Fintype ζ]
    [Fintype ν] [DecidableEq ν] {e : ι ≃ ζ ⊕ ν} {D : Finset (ι → Fin (k + 1))} {c : ℝ}
    (h : ∀ z, ∃ 𝒱 : Set (Combinatorics.Subspace (Fin m) (Fin (k + 1)) ν),
      IsTiling 𝒱 (fiber (transportWords e D) z) ∧
        ((uncovered (fiber (transportWords e D) z) 𝒱).dens : ℝ) < c) :
    ∃ 𝒱 : Set (Combinatorics.Subspace (Fin m) (Fin (k + 1)) ι),
      IsTiling 𝒱 D ∧ ((uncovered D 𝒱).dens : ℝ) < c := by
  classical
  choose tiles htiles hc using h
  refine ⟨placeTiles e tiles, .placeTiles htiles, ?_⟩
  rw [← dens_transportWords e, ← average_density_fiber]
  simp_rw [fiber_uncovered_placeTiles]
  exact expect_lt (fun z _ ↦ (hc z).le) ⟨fun _ ↦ 0, mem_univ _, hc _⟩

/-- A positive-density set of nonempty fibers gives a proportional ambient density lower bound. -/
private lemma density_of_nonempty_fibers {k b : ℕ} {ι ζ : Type*}
    [Fintype ι] [DecidableEq ι] [Fintype ζ]
    [Fintype (ζ → Fin (k + 1))]
    {e : ι ≃ ζ ⊕ Fin b} {R : Finset (ι → Fin (k + 1))}
    {good : Finset (ζ → Fin (k + 1))} {β : ℝ}
    (hgood : β ≤ (good.dens : ℝ))
    (hnonempty : ∀ z ∈ good, (fiber (transportWords e R) z).Nonempty) :
    β / ((k : ℝ) + 1) ^ b ≤ (R.dens : ℝ) := by
  classical
  have hcard : (Fintype.card (Fin b → Fin (k + 1)) : ℝ) = ((k : ℝ) + 1) ^ b := by
    simp only [Fintype.card_pi_const, Fintype.card_fin, Nat.cast_pow, Nat.cast_add,
      Nat.cast_one]
  have hfiber (z : ζ → Fin (k + 1)) (hz : z ∈ good) :
      1 / ((k : ℝ) + 1) ^ b ≤ ((fiber (transportWords e R) z).dens : ℝ) := by
    rw [← hcard]
    exact one_div_card_le_dens (hnonempty z hz)
  have haverage : (R.dens : ℝ) =
      𝔼 z : (ζ → Fin (k + 1)), ((fiber (transportWords e R) z).dens : ℝ) := by
    rw [average_density_fiber, dens_transportWords]
  rw [haverage, div_eq_mul_inv, mul_comm β (((k : ℝ) + 1) ^ b)⁻¹, ← one_div]
  apply le_trans (mul_le_mul_of_nonneg_left hgood (by positivity))
  rw [← expect_indicator_one (s := good), mul_expect]
  apply expect_le_expect
  intro z _
  by_cases hz : z ∈ good
  · rw [Set.indicator_of_mem (by simpa using hz)]
    simpa [Pi.one_apply, mul_one] using hfiber z hz
  · rw [Set.indicator_of_notMem (by simpa using hz), mul_zero]
    positivity

/-- The subspace chosen by `pickSubspace` in a family of density at least `β`, as a set of tiles
with at most one element. -/
noncomputable def pickTiles {b : ℕ} (hm : 1 ≤ m) (hmb : m ≤ b) (β : ℝ)
    (E : Finset (Fin b → Fin (k + 1))) :
    Set (Combinatorics.Subspace (Fin m) (Fin (k + 1)) (Fin b)) :=
  {V | β ≤ (E.dens : ℝ) ∧ V = pickSubspace hm hmb E}

private lemma isTiling_pickTiles {b : ℕ} (hm : 1 ≤ m) (hmb : m ≤ b) {β : ℝ}
    {E : Finset (Fin b → Fin (k + 1))}
    (hE : β ≤ (E.dens : ℝ) →
      ∃ V : Combinatorics.Subspace (Fin m) (Fin (k + 1)) (Fin b), Subspace.IsContained V E) :
    IsTiling (pickTiles hm hmb β E) E where
  finite := (Set.finite_singleton (pickSubspace hm hmb E)).subset fun _ hV ↦ hV.2
  isContained := by
    rintro _ ⟨hβ, rfl⟩
    exact pickSubspace_isContained hm hmb (hE hβ)
  pairwiseDisjoint :=
    (Set.subsingleton_singleton.anti fun _ hV ↦ hV.2 :
      (pickTiles hm hmb β E).Subsingleton).pairwise _

/-- One stage of the tiling of a family of density at least `2 * β`: the tiles `pickTiles`
chooses in the sections over a block of `b` coordinates cover density at least
`β / (k + 1) ^ b`. -/
private lemma dens_uncovered_pickTiles_add_le {b : ℕ} (hm : 1 ≤ m) (hmb : m ≤ b) {β : ℝ}
    (hβ₀ : 0 < β) (hβ₁ : β < 1) {ι ζ : Type*} [Fintype ι] [DecidableEq ι] [Fintype ζ]
    {e : ι ≃ ζ ⊕ Fin b} {U : Finset (ι → Fin (k + 1))}
    (hU : 2 * β ≤ (U.dens : ℝ))
    (htiles : ∀ z, IsTiling (pickTiles hm hmb β (fiber (transportWords e U) z))
      (fiber (transportWords e U) z)) :
    ((uncovered U (placeTiles e fun z ↦ pickTiles hm hmb β (fiber (transportWords e U) z))).dens
        : ℝ) + β / ((k : ℝ) + 1) ^ b ≤ (U.dens : ℝ) := by
  classical
  set 𝒱 := placeTiles e fun z ↦ pickTiles hm hmb β (fiber (transportWords e U) z)
  have hgood : β ≤ ((univ.filter fun z ↦
      β ≤ ((fiber (transportWords e U) z).dens : ℝ)).dens : ℝ) := by
    refine le_trans ?_ (density_ge_threshold (fun z ↦ by exact_mod_cast dens_le_one)
      (by linarith : β < 2 * β) (by rwa [average_density_fiber, dens_transportWords]))
    rw [le_div_iff₀ (by linarith)]
    nlinarith
  have hcovered := density_of_nonempty_fibers (e := e) (R := U \ uncovered U 𝒱) hgood
    fun z hz ↦ by
      rw [fiber_transportWords_sdiff, fiber_uncovered_placeTiles]
      have hpick : pickSubspace hm hmb (fiber (transportWords e U) z) ∈
          pickTiles hm hmb β (fiber (transportWords e U) z) := ⟨(mem_filter.1 hz).2, rfl⟩
      exact ⟨_, mem_sdiff.2 ⟨(htiles z).isContained _ hpick (fun _ ↦ 0),
        fun h ↦ (mem_uncovered.1 h).2 _ hpick (Subspace.mem_range.2 ⟨_, rfl⟩)⟩⟩
  rw [dens_sdiff_of_subset fun _ hw ↦ (mem_uncovered.1 hw).1] at hcovered
  linarith

/-- After one stage, the sections of the uncovered part over the remaining blocks are still
insensitive: whether a word is covered depends on its outer coordinates only through the section
of the family over them, which is the same for insensitive-equivalent words. -/
private lemma isInsensitive_fiber_uncovered_pickTiles {b : ℕ} (hm : 1 ≤ m) (hmb : m ≤ b)
    {β : ℝ} {i j : Fin (k + 1)} {ι ω ν ν₁ : Type*} [Fintype ι] [Fintype ω] [Fintype ν]
    [DecidableEq ν] [Fintype ν₁] [DecidableEq ν₁] {e : ι ≃ ω ⊕ ν} (s : ν ≃ ν₁ ⊕ Fin b)
    {U : Finset (ι → Fin (k + 1))}
    (hU : ∀ u, IsInsensitive i j (fiber (transportWords e U) u)) (v : ω ⊕ Fin b → Fin (k + 1)) :
    IsInsensitive i j (fiber (transportWords (regroup e (s.trans (Equiv.sumComm ν₁ (Fin b))))
      (uncovered U (placeTiles (regroup e s)
        fun z ↦ pickTiles hm hmb β (fiber (transportWords (regroup e s) U) z)))) v) := by
  rw [← Sum.elim_comp_inl_inr v]
  intro y y' hyy'
  rw [mem_fiber_regroup_sumComm, mem_fiber_regroup_sumComm, fiber_uncovered_placeTiles,
    fiber_uncovered_placeTiles, fiber_transportWords_regroup, fiber_transportWords_regroup,
    fiber_congr ((hU _).reindex s) hyy']

/-- The sections of a family over the outer coordinates and a first block are insensitive when
its sections over the outer coordinates are. -/
private lemma isInsensitive_fiber_regroup {i j : Fin (k + 1)} {ι ω ν ν₁ ν₂ : Type*} [Fintype ω]
    [Fintype ν] [DecidableEq ν] [Fintype ν₁] [Fintype ν₂] [DecidableEq ν₂] {e : ι ≃ ω ⊕ ν}
    (s : ν ≃ ν₁ ⊕ ν₂)
    {U : Finset (ι → Fin (k + 1))} (hU : ∀ u, IsInsensitive i j (fiber (transportWords e U) u))
    (z : ω ⊕ ν₁ → Fin (k + 1)) :
    IsInsensitive i j (fiber (transportWords (regroup e s) U) z) := by
  rw [← Sum.elim_comp_inl_inr z, fiber_transportWords_regroup]
  exact ((hU _).reindex s).fiberSection _

/-- The block density-increment tiling of paper Lemma 12.

The coordinates are split into an already consumed part `ω` and `T` fresh blocks of size `b`, and
the sections of the family over `ω` are insensitive. Each stage either finds that less than
`2 * β` of the density is left, or places the tiles of `pickTiles` in the sections over the first
fresh block, which cover density at least `β / (k + 1) ^ b`, and moves that block into `ω`.
Because those tiles are chosen from the sections alone, the sections of what is left over the new
`ω` are still insensitive. -/
private lemma exists_tiling_of_insensitive_sections {k : ℕ} (i : Fin k) {F : ℝ → ℕ}
    (hF : IsDHJBound k F) {m b : ℕ} (hm : 1 ≤ m) (hmb : m ≤ b) {β : ℝ} (hβ₀ : 0 < β)
    (hβ₁ : β < 1) (hb : Subspace.restrictAlphabetBound k F m β ≤ b) (T : ℕ) {ι ω : Type}
    [Fintype ι] [DecidableEq ι] [Fintype ω] (e : ι ≃ ω ⊕ Fin (T * b))
    (U : Finset (ι → Fin (k + 1)))
    (hU : ∀ v, IsInsensitive i.castSucc (Fin.last k) (fiber (transportWords e U) v)) :
    ∃ 𝒱 : Set (Combinatorics.Subspace (Fin m) (Fin (k + 1)) ι), IsTiling 𝒱 U ∧
      (((uncovered U 𝒱).dens : ℝ) < 2 * β ∨
        ((uncovered U 𝒱).dens : ℝ) + T * (β / ((k : ℝ) + 1) ^ b) ≤ (U.dens : ℝ)) := by
  induction T generalizing ω U with
  | zero => exact ⟨∅, .empty, .inr (by simp)⟩
  | succ S ih =>
    obtain hlt | hle := lt_or_ge (U.dens : ℝ) (2 * β)
    · exact ⟨∅, .empty, .inl (by simpa using hlt)⟩
    let s : Fin ((S + 1) * b) ≃ Fin (S * b) ⊕ Fin b :=
      (finSumFinEquiv.trans (finCongr (by ring))).symm
    have htiles (z : ω ⊕ Fin (S * b) → Fin (k + 1)) :=
      isTiling_pickTiles hm hmb (β := β) fun hz ↦
        exists_isContained_of_insensitive hF hm hβ₀ hb (isInsensitive_fiber_regroup s hU z) hz
    obtain ⟨𝒲, h𝒲, hsmall⟩ := ih _ _ (isInsensitive_fiber_uncovered_pickTiles hm hmb s hU)
    refine ⟨_ ∪ 𝒲, (IsTiling.placeTiles htiles).union h𝒲, ?_⟩
    have hstage := dens_uncovered_pickTiles_add_le hm hmb hβ₀ hβ₁ hle htiles
    rw [uncovered_union, Nat.cast_add_one]
    refine hsmall.imp_right ?_
    intro h
    linarith

/-- The tiling procedure tiles one insensitive family in `T` stages, over blocks of any size `b`
that supports the restricted-alphabet subspace lemma, once `T` exceeds the number of possible
density increments. -/
lemma tilingSufficient_mul {k m : ℕ} {F : ℝ → ℕ} (hF : IsDHJBound k F) (hm : 1 ≤ m)
    {β : ℝ} (hβ₀ : 0 < β) {b : ℕ} (hmb : m ≤ b)
    (hb : Subspace.restrictAlphabetBound k F m β ≤ b) {T : ℕ}
    (hT : 1 / (β / ((k : ℝ) + 1) ^ b) < T) :
    TilingSufficient k m β (T * b) := by
  intro i D hD
  have hD₁ : (D.dens : ℝ) ≤ 1 := by exact_mod_cast dens_le_one
  obtain hβ | hβ := lt_or_ge β 1
  · obtain ⟨𝒱, h𝒱, hsmall⟩ := exists_tiling_of_insensitive_sections i hF hm hmb hβ₀ hβ hb T
      (Equiv.emptySum (Fin 0) (Fin (T * b))).symm D fun v ↦ (hD.reindex _).fiberSection v
    refine ⟨𝒱, h𝒱, hsmall.resolve_right ?_⟩
    rw [div_lt_iff₀ (by positivity)] at hT
    intro h
    linarith [(by positivity : (0 : ℝ) ≤ (uncovered D 𝒱).dens)]
  · exact ⟨∅, .empty, by simp; linarith⟩

/-- A tiling of every section over some extra coordinates gives a tiling of the whole cube. -/
private lemma tilingSufficient_mono {k m N n : ℕ} {β : ℝ}
    (hN : TilingSufficient k m β N) (hNn : N ≤ n) :
    TilingSufficient k m β n := by
  intro i D hD
  exact exists_tiling_of_sections (e := (Subspace.cutEquiv (Nat.sub_add_cancel hNn)).symm)
    fun z ↦ hN i _ ((hD.reindex _).fiberSection z)

/-- A dimension sufficient for tiling one insensitive family by `m`-dimensional subspaces with
tolerance `β`: blocks whose size supports the restricted-alphabet subspace lemma, one more than the
number of possible density increments. -/
noncomputable def tilingBound (k : ℕ) (F : ℝ → ℕ) (m : ℕ) (β : ℝ) : ℕ :=
  (⌊((k : ℝ) + 1) ^ max m (Subspace.restrictAlphabetBound k F m β) / β⌋₊ + 1) *
    max m (Subspace.restrictAlphabetBound k F m β)

/-- `TilingSufficient k m β n` holds for every `n ≥ tilingBound k F m β`. -/
lemma tilingSufficient_of_le {k m n : ℕ} {F : ℝ → ℕ} (hF : IsDHJBound k F) (hm : 1 ≤ m)
    {β : ℝ} (hβ₀ : 0 < β) (hn : tilingBound k F m β ≤ n) : TilingSufficient k m β n := by
  refine tilingSufficient_mono
    (tilingSufficient_mul hF hm hβ₀ (le_max_left _ _) (le_max_right _ _) ?_) hn
  rw [one_div_div, Nat.cast_add, Nat.cast_one]
  exact Nat.lt_floor_add_one _

/-- Pulling an insensitive family back through a subspace preserves its sensitivity pair. -/
lemma parameterPreimage_isInsensitive {α η ι : Type*}
    [Fintype (η → α)] {a b : α} (V : Combinatorics.Subspace η α ι) {D : Finset (ι → α)}
    (hD : IsInsensitive a b D) : IsInsensitive a b (parameterPreimage V D) := by
  classical
  intro x y hxy
  simp only [parameterPreimage, mem_filter, mem_univ, true_and]
  apply hD
  intro c hca hcb i
  cases hi : V.idxFun i with
  | inl d => rw [V.apply_inl hi, V.apply_inl hi]
  | inr e =>
    rw [V.apply_inr hi, V.apply_inr hi]
    exact hxy c hca hcb e

/-- Inside each subspace `V ∈ 𝒱`, the subspaces `tiles V` of its parameter cube, composed with
`V`. -/
def composeTiles {α η θ ι : Type*} (𝒱 : Set (Combinatorics.Subspace θ α ι))
    (tiles : Combinatorics.Subspace θ α ι → Set (Combinatorics.Subspace η α θ)) :
    Set (Combinatorics.Subspace η α ι) :=
  ⋃ V ∈ 𝒱, Subspace.compose V '' tiles V

variable {M n : ℕ} {A E : Finset (Fin n → Fin (k + 1))}
  {𝒱 : Set (Combinatorics.Subspace (Fin M) (Fin (k + 1)) (Fin n))}
  {tiles : Combinatorics.Subspace (Fin M) (Fin (k + 1)) (Fin n) →
    Set (Combinatorics.Subspace (Fin m) (Fin (k + 1)) (Fin M))}

/-- Tilings of the parameter preimages of `E` inside the subspaces of a tiling of `A`, composed
with those subspaces, form a tiling of `A ∩ E`. -/
lemma IsTiling.composeTiles (h𝒱 : IsTiling 𝒱 A)
    (htiles : ∀ V ∈ 𝒱, IsTiling (tiles V) (parameterPreimage V E)) :
    IsTiling (composeTiles 𝒱 tiles) (A ∩ E) where
  finite := h𝒱.finite.biUnion fun V hV ↦ (htiles V hV).finite.image _
  isContained := by
    simp only [IsInsensitive.composeTiles, Set.mem_iUnion, Set.mem_image]
    rintro _ ⟨V, hV, W, hW, rfl⟩ x
    have hx := (htiles V hV).isContained W hW x
    simp only [parameterPreimage, mem_filter, mem_univ, true_and] at hx
    simpa using ⟨h𝒱.isContained V hV (W x), hx⟩
  pairwiseDisjoint := by
    rw [Set.pairwiseDisjoint_iff]
    simp only [IsInsensitive.composeTiles, Set.mem_iUnion, Set.mem_image]
    rintro _ ⟨V, hV, W, hW, rfl⟩ _ ⟨V', hV', W', hW', rfl⟩ ⟨w, hw, hw'⟩
    obtain ⟨x, rfl⟩ := Subspace.mem_range.1 hw
    obtain ⟨x', hx'⟩ := Subspace.mem_range.1 hw'
    simp only [Subspace.compose_apply] at hx'
    obtain rfl := Set.pairwiseDisjoint_iff.1 h𝒱.pairwiseDisjoint hV hV'
      ⟨V (W x), Subspace.mem_range.2 ⟨W x, rfl⟩, Subspace.mem_range.2 ⟨W' x', hx'⟩⟩
    rw [Set.pairwiseDisjoint_iff.1 (htiles V hV).pairwiseDisjoint hW hW'
      ⟨W x, Subspace.mem_range.2 ⟨x, rfl⟩, Subspace.mem_range.2 ⟨x', Subspace.injective V hx'⟩⟩]

/-- Mapping a parameter-cube family into a subspace scales its ambient density by the density of
the whole subspace range. -/
private lemma dens_map_subspace_eq_mul_range {α η ι : Type*}
    [Fintype (η → α)] [Fintype (ι → α)] [DecidableEq (ι → α)]
    (V : Combinatorics.Subspace η α ι) (A : Finset (η → α)) :
    ((A.map ⟨V, Subspace.injective V⟩).dens : ℝ) =
      (A.dens : ℝ) * ((Subspace.range V).dens : ℝ) := by
  simp only [nnratCast_dens, Subspace.range, card_map]
  rw [card_image_iff.mpr (Subspace.injective V).injOn]
  by_cases h : Fintype.card (η → α) = 0
  · let : IsEmpty (η → α) := Fintype.card_eq_zero_iff.mp h
    have hA : A = ∅ := Subsingleton.elim _ _
    rw [hA]
    simp
  · field_simp
    simp only [card_univ]

/-- Families of relative density at most `ε` inside the subspaces of a tiling have total density
at most `ε`. -/
private lemma dens_biUnion_map_le (h𝒱 : IsTiling 𝒱 A)
    {L : Combinatorics.Subspace (Fin M) (Fin (k + 1)) (Fin n) → Finset (Fin M → Fin (k + 1))}
    {ε : ℝ} (hε₀ : 0 ≤ ε) (hL : ∀ V ∈ 𝒱, ((L V).dens : ℝ) ≤ ε) :
    ((h𝒱.finite.toFinset.biUnion fun V ↦ (L V).map ⟨V, Subspace.injective V⟩).dens : ℝ) ≤ ε := by
  have hdisjoint : (h𝒱.finite.toFinset : Set _).PairwiseDisjoint
      fun V : Combinatorics.Subspace (Fin M) (Fin (k + 1)) (Fin n) ↦ Subspace.range V := by
    simpa [← pairwiseDisjoint_coe] using h𝒱.pairwiseDisjoint
  calc ((h𝒱.finite.toFinset.biUnion fun V ↦ (L V).map ⟨V, Subspace.injective V⟩).dens : ℝ)
      ≤ ∑ V ∈ h𝒱.finite.toFinset, ((L V).dens : ℝ) * ((Subspace.range V).dens : ℝ) := by
        simp_rw [← dens_map_subspace_eq_mul_range, ← NNRat.cast_sum]
        exact_mod_cast dens_biUnion_le
    _ ≤ ∑ V ∈ h𝒱.finite.toFinset, ε * ((Subspace.range V).dens : ℝ) := by
        gcongr with V hV
        exact hL V (by simpa using hV)
    _ = ε * ((h𝒱.finite.toFinset.biUnion Subspace.range).dens : ℝ) := by
        rw [dens_biUnion hdisjoint, NNRat.cast_sum, mul_sum]
    _ ≤ ε := mul_le_of_le_one_right hε₀ (by exact_mod_cast dens_le_one)

/-- A word of `A ∩ E` missed by all composed tiles is missed by all subspaces of `𝒱`, or lies in
the image of the part of the preimage of `E` that the tiles inside its subspace leave uncovered. -/
private lemma uncovered_composeTiles_subset (h𝒱 : 𝒱.Finite) :
    uncovered (A ∩ E) (composeTiles 𝒱 tiles) ⊆ uncovered A 𝒱 ∪
      h𝒱.toFinset.biUnion fun V ↦
        (uncovered (parameterPreimage V E) (tiles V)).map ⟨V, Subspace.injective V⟩ := by
  intro w hw
  rw [mem_uncovered, mem_inter] at hw
  rw [mem_union, mem_uncovered]
  by_cases h : ∃ V ∈ 𝒱, w ∈ Subspace.range V
  · right
    obtain ⟨V, hV, hwV⟩ := h
    obtain ⟨x, rfl⟩ := Subspace.mem_range.1 hwV
    refine mem_biUnion.2 ⟨V, by simpa using hV, mem_map.2 ⟨x, ?_, rfl⟩⟩
    rw [mem_uncovered]
    refine ⟨by simpa [parameterPreimage] using hw.1.2, ?_⟩
    intro W hW hxW
    obtain ⟨y, rfl⟩ := Subspace.mem_range.1 hxW
    exact hw.2 _ (Set.mem_biUnion hV (Set.mem_image_of_mem _ hW))
      (Subspace.mem_range.2 ⟨y, by simp⟩)
  · exact .inl ⟨hw.1.1, fun V hV hwV ↦ h ⟨V, hV, hwV⟩⟩

/-- Composing tilings that leave relative density at most `ε` of the preimages of `E` uncovered
leaves at most `ε` more of `A ∩ E` uncovered than `𝒱` leaves of `A`. -/
private lemma dens_uncovered_composeTiles_le (h𝒱 : IsTiling 𝒱 A) {ε : ℝ} (hε₀ : 0 ≤ ε)
    (hε : ∀ V ∈ 𝒱, ((uncovered (parameterPreimage V E) (tiles V)).dens : ℝ) ≤ ε) :
    ((uncovered (A ∩ E) (composeTiles 𝒱 tiles)).dens : ℝ) ≤ (uncovered A 𝒱).dens + ε := by
  have h := (NNRat.cast_le (K := ℝ)).2 ((dens_mono (uncovered_composeTiles_subset
    (A := A) (E := E) (tiles := tiles) h𝒱.finite)).trans (dens_union_le _ _))
  rw [NNRat.cast_add] at h
  linarith [dens_biUnion_map_le h𝒱 hε₀ hε]

/-- An ambient dimension is sufficient for tiling intersections of `r` insensitive families: each
of them has a tiling by `m`-dimensional subspaces leaving density less than `2 * r * β`
uncovered. -/
def IntersectionTilingSufficient (k r m : ℕ) (β : ℝ) (n : ℕ) : Prop :=
  ∀ hrk : r ≤ k, ∀ D : Fin r → Finset (Fin n → Fin (k + 1)),
    (∀ i, IsInsensitive (Fin.castLE hrk i).castSucc (Fin.last k) (D i)) →
    ∃ 𝒱 : Set (Combinatorics.Subspace (Fin m) (Fin (k + 1)) (Fin n)),
      IsTiling 𝒱 (intersection D) ∧ ((uncovered (intersection D) 𝒱).dens : ℝ) < 2 * r * β

/-- One indexed insensitive family is exactly the one-family tiling statement. -/
private lemma intersectionTilingSufficient_one {β : ℝ} (h : TilingSufficient k m β n) :
    IntersectionTilingSufficient k 1 m β n := by
  intro hrk D hD
  have hD₀ : intersection D = D 0 := by
    ext x
    simp [Fin.forall_fin_one]
  simpa [hD₀] using h _ (D 0) (hD 0)

/-- Tiling the intersection of the first `r` families by `M`-dimensional subspaces, and the
preimage of the last family inside each of them by `m`-dimensional subspaces, tiles the
intersection of all `r + 1`. -/
private lemma extend_intersection_tiling {r : ℕ} {β : ℝ} (hβ₀ : 0 < β)
    (houter : IntersectionTilingSufficient k r M β n) (hinner : TilingSufficient k m β M) :
    IntersectionTilingSufficient k (r + 1) m β n := by
  intro hrk D hD
  obtain ⟨𝒱, h𝒱, houter⟩ := houter (by omega) _ fun i ↦ hD i.castSucc
  choose tiles htiles hinner using fun V : Combinatorics.Subspace (Fin M) (Fin (k + 1)) (Fin n) ↦
    hinner _ _ (parameterPreimage_isInsensitive V (hD (Fin.last r)))
  refine ⟨composeTiles 𝒱 tiles, ?_, ?_⟩
  · rw [intersection_eq_inter_last]
    exact h𝒱.composeTiles fun V _ ↦ htiles V
  · rw [intersection_eq_inter_last]
    have h := dens_uncovered_composeTiles_le h𝒱 (by positivity) fun V _ ↦ (hinner V).le
    rw [Nat.cast_add_one]
    linarith

/-- Intersection-tiling sufficiency in one dimension gives it in every larger one. -/
private lemma intersectionTilingSufficient_mono {r N : ℕ} {β : ℝ}
    (hN : IntersectionTilingSufficient k r m β N) (hNn : N ≤ n) :
    IntersectionTilingSufficient k r m β n := by
  intro hrk D hD
  refine exists_tiling_of_sections (e := (Subspace.cutEquiv (Nat.sub_add_cancel hNn)).symm) ?_
  intro z
  have hz : fiber (transportWords (Subspace.cutEquiv (Nat.sub_add_cancel hNn)).symm
      (intersection D)) z = intersection fun i ↦
        fiber (transportWords (Subspace.cutEquiv (Nat.sub_add_cancel hNn)).symm (D i)) z := by
    ext y
    simp
  rw [hz]
  exact hN hrk _ fun i ↦ ((hD i).reindex _).fiberSection z

/-- A dimension sufficient for tiling an intersection of `r` insensitive families by
`m`-dimensional subspaces with tolerance `β`, by induction on `r`: tile the first `r - 1` families
by subspaces large enough to tile the last one. -/
noncomputable def intersectionTilingBound (k : ℕ) (F : ℝ → ℕ) : ℕ → ℕ → ℝ → ℕ
  | 0, _, _ => 0
  | 1, m, β => tilingBound k F m β
  | r + 2, m, β => intersectionTilingBound k F (r + 1) (max 1 (tilingBound k F m β)) β

/-- `IntersectionTilingSufficient k r m β n` holds for every
`n ≥ intersectionTilingBound k F r m β`. -/
lemma intersectionTilingSufficient_of_le {r : ℕ} {F : ℝ → ℕ} (hF : IsDHJBound k F)
    (hr₀ : 1 ≤ r) (hm : 1 ≤ m) {β : ℝ} (hβ₀ : 0 < β)
    (hn : intersectionTilingBound k F r m β ≤ n) :
    IntersectionTilingSufficient k r m β n := by
  refine intersectionTilingSufficient_mono ?_ hn
  clear hn
  induction r using Nat.strong_induction_on generalizing m with
  | h r ih =>  -- rm-sz port: case name was `ind`
    obtain _ | _ | r := r
    · omega
    · exact intersectionTilingSufficient_one (tilingSufficient_of_le hF hm hβ₀ le_rfl)
    · exact extend_intersection_tiling hβ₀ (ih (r + 1) (by omega) (by omega) (le_max_left _ _))
        (tilingSufficient_of_le hF hm hβ₀ (le_max_right _ _))

/-- An intersection of insensitive families can be tiled by disjoint subspaces. -/
lemma exists_disjoint_subspaces_iInter {r : ℕ} {F : ℝ → ℕ} (hF : IsDHJBound k F)
    (hr₀ : 1 ≤ r) (hrk : r ≤ k) (hm : 1 ≤ m) {β : ℝ} (hβ₀ : 0 < β)
    (hn : intersectionTilingBound k F r m β ≤ n) {D : Fin r → Finset (Fin n → Fin (k + 1))}
    (hD : ∀ i, IsInsensitive (Fin.castLE hrk i).castSucc (Fin.last k) (D i)) :
    ∃ 𝒱 : Set (Combinatorics.Subspace (Fin m) (Fin (k + 1)) (Fin n)),
      IsTiling 𝒱 (intersection D) ∧ ((uncovered (intersection D) 𝒱).dens : ℝ) < 2 * r * β :=
  intersectionTilingSufficient_of_le hF hr₀ hm hβ₀ hn hrk D hD

end IsInsensitive
end DensityHalesJewett

end Part11_Insensitive

/- ===== Part 12: DensityHalesJewett/DensityIncrement/Parameters.lean (Gabriel Dahia, Apache-2.0) ===== -/

section Part12_Parameters

/-
Copyright (c) 2026 Gabriel Dahia. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Gabriel Dahia
-/

/-
# Numerical parameters of the density increment

The thresholds `θ`, `η` and `γ` for `k` letters and density `δ`, and their monotonicity and
positivity. They also depend on a number `N`: the proof applies density Hales--Jewett over `k`
letters at density `δ / 4` in dimension `N + 1`.
-/

namespace DensityHalesJewett

namespace Parameters

/-- The denominator of `θ`, the number of lines in dimension `N + 1` over `k` letters, is
positive. -/
lemma θ_denominator_pos (k N : ℕ) : 0 < (k + 1) ^ (N + 1) - k ^ (N + 1) :=
  Nat.sub_pos_of_lt (Nat.pow_lt_pow_left (lt_add_one k) N.succ_ne_zero)

/-- The correlated-fibers threshold for `k` letters and density `δ`. -/
noncomputable def θ (k N : ℕ) (δ : ℝ) : ℝ :=
  δ / 4 / ((k + 1) ^ (N + 1) - k ^ (N + 1) : ℕ)

/-- The threshold is monotone in the density. -/
lemma θ_mono (k N : ℕ) {δ ρ : ℝ} (hδρ : δ ≤ ρ) : θ k N δ ≤ θ k N ρ := by
  unfold θ
  exact div_le_div_of_nonneg_right (by linarith) (Nat.cast_nonneg _)

lemma θ_pos (k N : ℕ) {δ : ℝ} (hδ : 0 < δ) : 0 < θ k N δ := by
  unfold θ
  exact div_pos (by positivity) (Nat.cast_pos.2 (θ_denominator_pos k N))

/-- The error tolerance for `k` letters and density `δ`. -/
noncomputable def η (k N : ℕ) (δ : ℝ) : ℝ :=
  min (δ * θ k N δ / 48) (min (θ k N δ / 4) (δ / 6))

/-- The error tolerance is monotone in the density. -/
lemma η_mono (k N : ℕ) {δ ρ : ℝ} (hδ : 0 < δ) (hδρ : δ ≤ ρ) : η k N δ ≤ η k N ρ := by
  unfold η
  refine min_le_min ?_ (min_le_min ?_ ?_)
  · apply div_le_div_of_nonneg_right
    · exact mul_le_mul hδρ (θ_mono k N hδρ) (θ_pos k N hδ).le (hδ.trans_le hδρ).le
    · norm_num
  · exact div_le_div_of_nonneg_right (θ_mono k N hδρ) (by norm_num)
  · exact div_le_div_of_nonneg_right hδρ (by norm_num)

lemma η_pos (k N : ℕ) {δ : ℝ} (hδ : 0 < δ) : 0 < η k N δ := by
  unfold η
  apply lt_min
  · positivity [θ_pos k N hδ]
  · apply lt_min
    · positivity [θ_pos k N hδ]
    · positivity

/-- The density increment for `k` letters and density `δ`. -/
noncomputable def γ (k N : ℕ) (δ : ℝ) : ℝ :=
  min (δ * η k N δ ^ 2 / k) (min (η k N δ ^ 2 / 2) (3 * η k N δ))

/-- The increment is monotone in the density. -/
lemma γ_mono (k N : ℕ) {δ ρ : ℝ} (hδ : 0 < δ) (hδρ : δ ≤ ρ) : γ k N δ ≤ γ k N ρ := by
  have hη := η_mono k N hδ hδρ
  have hηsq : η k N δ ^ 2 ≤ η k N ρ ^ 2 := pow_le_pow_left₀ (η_pos k N hδ).le hη 2
  unfold γ
  refine min_le_min ?_ (min_le_min ?_ ?_)
  · apply div_le_div_of_nonneg_right
    · exact mul_le_mul hδρ hηsq (by positivity) (hδ.trans_le hδρ).le
    · positivity
  · exact div_le_div_of_nonneg_right hηsq (by norm_num)
  · exact mul_le_mul_of_nonneg_left hη (by norm_num)

lemma γ_pos {k : ℕ} (hk : 2 ≤ k) (N : ℕ) {δ : ℝ} (hδ : 0 < δ) : 0 < γ k N δ := by
  have hkpos : (0 : ℝ) < k := by exact_mod_cast (by omega : 0 < k)
  unfold γ
  positivity [η_pos k N hδ]

lemma η_lt_θ_div_two (k N : ℕ) {δ : ℝ} (hδ : 0 < δ) : η k N δ < θ k N δ / 2 := by
  unfold η
  apply lt_of_le_of_lt ((min_le_right _ _).trans (min_le_left _ _))
  linarith [θ_pos k N hδ]

lemma η_le_δ_div_six (k N : ℕ) (δ : ℝ) : η k N δ ≤ δ / 6 := by
  unfold η
  exact (min_le_right _ _).trans (min_le_right _ _)

lemma γ_le_η_sq_div_two (k N : ℕ) (δ : ℝ) : γ k N δ ≤ η k N δ ^ 2 / 2 := by
  unfold γ
  exact (min_le_right _ _).trans (min_le_left _ _)

lemma γ_le_three_mul_η (k N : ℕ) (δ : ℝ) : γ k N δ ≤ 3 * η k N δ := by
  unfold γ
  exact (min_le_right _ _).trans (min_le_right _ _)

/-- The correlated-fiber threshold is at most one in the admissible parameter range. -/
lemma θ_le_one (k N : ℕ) {δ : ℝ} (hδ₁ : δ ≤ 1) : θ k N δ ≤ 1 := by
  unfold θ
  rw [div_le_one (Nat.cast_pos.2 (θ_denominator_pos k N))]
  exact (by linarith : δ / 4 ≤ 1).trans (Nat.one_le_cast.2 (θ_denominator_pos k N))

/-- The numerical parameters turn the absolute density left outside a large intersection into
the required relative density gain. -/
lemma mul_one_sub_θ_div_four_le (k N : ℕ) {δ : ℝ} (hδ₀ : 0 < δ) :
    (δ + 6 * η k N δ) * (1 - θ k N δ / 4) ≤ δ - 3 * η k N δ := by
  have hη : η k N δ ≤ δ * θ k N δ / 48 :=
    min_le_left (δ * θ k N δ / 48) (min (θ k N δ / 4) (δ / 6))
  nlinarith [hη, θ_pos k N hδ₀, η_pos k N hδ₀,
    mul_nonneg hδ₀.le (θ_pos k N hδ₀).le,
    mul_nonneg (η_pos k N hδ₀).le (θ_pos k N hδ₀).le]

/-- On a set of density at least `δ / 2`, the gain `6 * η` absorbs `k` increments `γ`. -/
lemma add_γ_mul_add_mul_γ_le {k : ℕ} (hk : 0 < k) (N : ℕ) {δ c : ℝ} (hδ₀ : 0 < δ)
    (hδ₁ : δ ≤ 1) (hc : δ / 2 ≤ c) :
    (δ + γ k N δ) * c + k * γ k N δ ≤ (δ + 6 * η k N δ) * c := by
  have hγ : k * γ k N δ ≤ δ * η k N δ ^ 2 :=
    (le_div_iff₀' (by positivity)).1 (min_le_left _ _)
  have hη := η_le_δ_div_six k N δ
  nlinarith [mul_nonneg (sub_nonneg.2 (γ_le_three_mul_η k N δ)) (by linarith : 0 ≤ c),
    mul_le_mul_of_nonneg_left hc (η_pos k N hδ₀).le,
    mul_le_mul_of_nonneg_left (hη.trans (by linarith) : η k N δ ≤ 1 / 6)
      (mul_pos hδ₀ (η_pos k N hδ₀)).le]

end Parameters

end DensityHalesJewett

end Part12_Parameters

/- ===== Part 13: DensityHalesJewett/DensityIncrement/CorrelatedFibers.lean (Gabriel Dahia, Apache-2.0) ===== -/

section Part13_CorrelatedFibers

/-
Copyright (c) 2026 Gabriel Dahia. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Gabriel Dahia
-/

/-
# Correlated fibers and many parameter lines

Uniformization and line canonization produce a subspace whose parameter-cube lines all have dense
common fibers; averaging over fixed suffixes then yields either an immediate density increment or a
suffix with many complete restricted-alphabet lines.
-/

open Finset
open Combinatorics
open scoped BigOperators

namespace DensityHalesJewett

/-- A finite word family contains no complete combinatorial line. -/
def IsLineFree {α ι : Type*} (A : Finset (ι → α)) : Prop :=
  ∀ l : Combinatorics.Line α ι, ∃ a, l a ∉ A

/-- Pull a word family back to the parameter cube of a subspace. -/
def pullback {η α ι : Type*} [Fintype (η → α)] [DecidableEq (ι → α)]
    (V : Combinatorics.Subspace η α ι)
    (A : Finset (ι → α)) : Finset (η → α) :=
  univ.filter fun x ↦ V x ∈ A

variable {N : ℕ}

/-- Graham--Rothschild applied to a subspace with uniformly dense fibers: a subspace of it on which
either every restricted-alphabet line has common-suffix density at least `θ`, or every one has
common-suffix density below `θ`. -/
lemma exists_uniform_fibers_and_homogeneous_lines {k M L : ℕ} {δ : ℝ} {ι κ : Type*}
    [Fintype (κ → Fin (k + 1))] [DecidableEq (ι ⊕ κ → Fin (k + 1))]
    (hGR : GrahamRothschild.bound (k + 1) 2 M ≤ L) {A : Finset (ι ⊕ κ → Fin (k + 1))}
    {U : Combinatorics.Subspace (Fin L) (Fin (k + 1)) ι}
    (hU : ∀ x, δ - Parameters.η k N δ ^ 2 / 2 ≤ ((fiber A (U x)).dens : ℝ)) :
    ∃ W : Combinatorics.Subspace (Fin M) (Fin (k + 1)) ι,
      (∀ x, δ - Parameters.η k N δ ^ 2 / 2 ≤ ((fiber A (W x)).dens : ℝ)) ∧
      ((∀ l : Combinatorics.Line (Fin k) (Fin M),
          Parameters.θ k N δ ≤
            ((univ.filter fun y ↦
              ∀ a, Sum.elim (W (Fin.castSucc ∘ l a)) y ∈ A).dens : ℝ)) ∨
        (∀ l : Combinatorics.Line (Fin k) (Fin M),
          ((univ.filter fun y ↦
            ∀ a, Sum.elim (W (Fin.castSucc ∘ l a)) y ∈ A).dens : ℝ) <
              Parameters.θ k N δ)) := by
  classical
  let := Subspace.lineFintype (k + 1) L
  obtain ⟨R, hR⟩ := GrahamRothschild.exists_mapLine_mem_or_notMem (by simpa using hGR)
    (univ.filter fun l : Combinatorics.Line (Fin (k + 1)) (Fin L) ↦ Parameters.θ k N δ ≤
      ((univ.filter fun y ↦ ∀ a : Fin k, Sum.elim (U (l a.castSucc)) y ∈ A).dens : ℝ))
  refine ⟨Subspace.compose U R, ?_, ?_⟩
  · intro x
    simpa using hU (R x)
  · refine hR.imp ?_ ?_
    · intro h l
      simpa [Combinatorics.Line.map_apply] using h (l.map Fin.castSucc)
    · intro h l
      simpa [Combinatorics.Line.map_apply] using h (l.map Fin.castSucc)

/-- Restricting the parameter directions of a good correlated-fibers subspace preserves its
uniform fiber and common-line-fiber estimates. -/
lemma restrict_correlated_fibers_subspace {k m M : ℕ} (hm : 1 ≤ m) (hmM : m ≤ M)
    {δ : ℝ} {ι κ : Type*} [Fintype (κ → Fin (k + 1))]
    [DecidableEq (ι ⊕ κ → Fin (k + 1))]
    {A : Finset (ι ⊕ κ → Fin (k + 1))}
    {W : Combinatorics.Subspace (Fin M) (Fin (k + 1)) ι}
    (hfibers : ∀ x,
      δ - Parameters.η k N δ ^ 2 / 2 ≤ ((fiber A (W x)).dens : ℝ))
    (hlines : ∀ l : Combinatorics.Line (Fin k) (Fin M),
      Parameters.θ k N δ ≤
        ((univ.filter fun y ↦
          ∀ a, Sum.elim (W (Fin.castSucc ∘ l a)) y ∈ A).dens : ℝ)) :
    ∃ V : Combinatorics.Subspace (Fin m) (Fin (k + 1)) ι,
      (∀ x, δ - Parameters.η k N δ ^ 2 / 2 ≤ ((fiber A (V x)).dens : ℝ)) ∧
      ∀ l : Combinatorics.Line (Fin k) (Fin m),
        Parameters.θ k N δ ≤
          ((univ.filter fun y ↦
            ∀ a, Sum.elim (V (Fin.castSucc ∘ l a)) y ∈ A).dens : ℝ) := by
  let R := Subspace.repeatInitial (Fin (k + 1)) hm hmM
  let V := Subspace.compose W R
  refine ⟨V, ?_, ?_⟩
  · intro x
    simpa [V, Subspace.compose_apply] using hfibers (R x)
  · intro l
    let Rk := Subspace.repeatInitial (Fin k) hm hmM
    simpa [V, R, Rk, Subspace.compose_apply, Subspace.composeLine_apply,
      Subspace.repeatInitial_map] using
        hlines (Subspace.composeLine Rk l)

/-- Uniformly dense fibers force a positive-density set of suffixes whose restricted parameter
slice has density at least `δ / 4`. -/
lemma dense_suffixes_of_uniform_fibers {k M : ℕ} (hk : 2 ≤ k)
    {δ : ℝ} (hδ₀ : 0 < δ) (hδ₁ : δ ≤ 1)
    {ι κ : Type*} [Fintype (κ → Fin (k + 1))]
    [DecidableEq (ι ⊕ κ → Fin (k + 1))]
    {A : Finset (ι ⊕ κ → Fin (k + 1))}
    {W : Combinatorics.Subspace (Fin M) (Fin (k + 1)) ι}
    (hfibers : ∀ x,
      δ - Parameters.η k N δ ^ 2 / 2 ≤ ((fiber A (W x)).dens : ℝ)) :
    δ / 4 ≤
      ((univ.filter fun y : κ → Fin (k + 1) ↦
        δ / 4 ≤
          ((univ.filter fun x : Fin M → Fin k ↦
            Sum.elim (W (Fin.castSucc ∘ x)) y ∈ A).dens : ℝ)).dens : ℝ) := by
  let : Nonempty (Fin k) := ⟨⟨0, by omega⟩⟩
  have hη₀ := Parameters.η_pos k N hδ₀
  have hηδ := Parameters.η_le_δ_div_six k N δ
  refine le_trans ?_ (density_ge_threshold (fun y ↦ by exact_mod_cast dens_le_one)
    (by nlinarith : δ / 4 < δ - Parameters.η k N δ ^ 2 / 2)
    ((le_expect univ_nonempty fun x _ ↦ hfibers (Fin.castSucc ∘ x)).trans_eq
      (Subspace.average_restrictedParameterSlice A W).symm))
  rw [le_div_iff₀ (by linarith)]
  nlinarith

/-- Density Hales--Jewett in every dense suffix slice, followed by pigeonhole on lines, produces
one parameter line shared by a set of suffixes of density at least `θ`. -/
lemma exists_popular_line_of_dense_suffixes {k M : ℕ} (hk : 2 ≤ k)
    {δ : ℝ} (hN : IsDHJDimension k (δ / 4) (N + 1)) (hδ₀ : 0 < δ) (hδ₁ : δ ≤ 1)
    (hM : N + 1 ≤ M)
    {ι κ : Type*} [Fintype (κ → Fin (k + 1))]
    [DecidableEq (ι ⊕ κ → Fin (k + 1))]
    {A : Finset (ι ⊕ κ → Fin (k + 1))}
    {W : Combinatorics.Subspace (Fin M) (Fin (k + 1)) ι}
    (hfibers : ∀ x,
      δ - Parameters.η k N δ ^ 2 / 2 ≤ ((fiber A (W x)).dens : ℝ)) :
    ∃ l : Combinatorics.Line (Fin k) (Fin M),
      Parameters.θ k N δ ≤
        ((univ.filter fun y ↦
          ∀ a, Sum.elim (W (Fin.castSucc ∘ l a)) y ∈ A).dens : ℝ) := by
  let R := Subspace.repeatInitial (Fin (k + 1)) (Nat.le_add_left 1 N) hM
  let Rk := Subspace.repeatInitial (Fin k) (Nat.le_add_left 1 N) hM
  obtain ⟨l, hl⟩ := Subspace.exists_line_forall_mem_slices (by omega) hN
    (fun y ↦ univ.filter fun x ↦ Sum.elim (Subspace.compose W R (Fin.castSucc ∘ x)) y ∈ A)
    (by positivity) (dense_suffixes_of_uniform_fibers hk hδ₀ hδ₁ (W := Subspace.compose W R)
      fun x ↦ by simpa using hfibers (R x))
    fun y hy ↦ (mem_filter.1 hy).2
  refine ⟨Subspace.composeLine Rk l, hl.trans (mod_cast dens_le_dens ?_)⟩
  intro y
  simp [Subspace.compose_apply, Subspace.composeLine_apply, Subspace.repeatInitial_map, R, Rk]

/-- Every parameter-cube line in a suitable subspace has a dense common fiber.

Graham--Rothschild makes the lines of a subspace of dimension `M` all dense or all sparse, and
`exists_popular_line_of_dense_suffixes` rules out the second case. The subspace is then restricted
to `m` parameters. -/
lemma exists_subspace_correlated_fibers {k M L : ℕ} (hk : 2 ≤ k)
    {m : ℕ} (hm : 1 ≤ m)
    {δ : ℝ} (hN : IsDHJDimension k (δ / 4) (N + 1)) (hδ₀ : 0 < δ) (hδ₁ : δ ≤ 1)
    {ι κ : Type*} [Fintype (κ → Fin (k + 1))] [DecidableEq (ι ⊕ κ → Fin (k + 1))]
    (hmM : m ≤ M) (hNM : N + 1 ≤ M)
    (hGR : GrahamRothschild.bound (k + 1) 2 M ≤ L)
    {A : Finset (ι ⊕ κ → Fin (k + 1))} {U : Combinatorics.Subspace (Fin L) (Fin (k + 1)) ι}
    (hU : ∀ x, δ - Parameters.η k N δ ^ 2 / 2 ≤ ((fiber A (U x)).dens : ℝ)) :
    ∃ V : Combinatorics.Subspace (Fin m) (Fin (k + 1)) ι,
      (∀ x, δ - Parameters.η k N δ ^ 2 / 2 ≤ ((fiber A (V x)).dens : ℝ)) ∧
      ∀ l : Combinatorics.Line (Fin k) (Fin m),
        Parameters.θ k N δ ≤
          ((univ.filter fun y ↦ ∀ a, Sum.elim (V (Fin.castSucc ∘ l a)) y ∈ A).dens : ℝ) := by
  obtain ⟨W, hW, hgood | hsparse⟩ := exists_uniform_fibers_and_homogeneous_lines hGR hU
  · exact restrict_correlated_fibers_subspace hm hmM hW hgood
  · obtain ⟨l, hl⟩ := exists_popular_line_of_dense_suffixes hk hN hδ₀ hδ₁ hNM hW
    exact absurd hl (hsparse l).not_ge

/-- The pullback of a word family to a subspace after fixing the suffix coordinates. -/
def suffixPullback {α η ι κ : Type*} [Fintype (η → α)]
    [DecidableEq (ι ⊕ κ → α)] (V : Combinatorics.Subspace η α ι)
    (A : Finset (ι ⊕ κ → α)) (y : κ → α) : Finset (η → α) :=
  univ.filter fun x ↦ Sum.elim (V x) y ∈ A

/-- The parameter lines whose first-`k` points belong to a word family at a fixed suffix. -/
def suffixLines {k m : ℕ} {ι κ : Type*}
    [Fintype (Combinatorics.Line (Fin k) (Fin m))]
    [DecidableEq (ι ⊕ κ → Fin (k + 1))]
    (V : Combinatorics.Subspace (Fin m) (Fin (k + 1)) ι)
    (A : Finset (ι ⊕ κ → Fin (k + 1))) (y : κ → Fin (k + 1)) :
    Finset (Combinatorics.Line (Fin k) (Fin m)) :=
  univ.filter fun l ↦ ∀ a, Sum.elim (V (Fin.castSucc ∘ l a)) y ∈ A

/-- Pointwise fiber lower bounds imply the corresponding average lower bound for fixed-suffix
pullbacks, by double counting. -/
lemma average_suffixPullback_lower {α η ι κ : Type*} [Nonempty α] [Fintype (η → α)]
    [Fintype (κ → α)] [DecidableEq (ι ⊕ κ → α)]
    {V : Combinatorics.Subspace η α ι} {A : Finset (ι ⊕ κ → α)} {r : ℝ}
    (hV : ∀ x, r ≤ ((fiber A (V x)).dens : ℝ)) :
    r ≤ 𝔼 y : κ → α, ((suffixPullback V A y).dens : ℝ) :=
  (le_expect univ_nonempty fun x _ ↦ hV x).trans_eq
    (Subspace.expect_dens_filter_comm fun x y ↦ Sum.elim (V x) y ∈ A)

/-- If a function has average at least `δ - η²/2` but never reaches `δ + η²/2`, then it is at
least `δ - 2η` on all but an `η`-fraction of its domain. -/
lemma density_near_average {X : Type*} [Fintype X] [Nonempty X]
    {f : X → ℝ} {δ η : ℝ} (hη₀ : 0 < η)
    (havg : δ - η ^ 2 / 2 ≤ 𝔼 x : X, f x)
    (hupper : ∀ x, f x < δ + η ^ 2 / 2) :
    1 - η ≤ ((univ.filter fun x ↦ δ - 2 * η ≤ f x).dens : ℝ) := by
  set H := univ.filter fun x ↦ δ - 2 * η ≤ f x
  have hf (x : X) : f x ≤ (δ - 2 * η) + (η ^ 2 / 2 + 2 * η) * Set.indicator H 1 x := by
    by_cases hx : x ∈ H
    · rw [Set.indicator_of_mem (by simpa using hx), Pi.one_apply, mul_one]
      linarith [hupper x]
    · rw [Set.indicator_of_notMem (by simpa using hx), mul_zero, add_zero]
      exact (not_le.1 (by simpa [H] using hx)).le
  have hexpect : 𝔼 x : X, f x ≤ (δ - 2 * η) + (η ^ 2 / 2 + 2 * η) * (H.dens : ℝ) := by
    refine (expect_le_expect fun x _ ↦ hf x).trans_eq ?_
    rw [expect_add_distrib, expect_const univ_nonempty, ← mul_expect, expect_indicator_one]
  by_contra! hH
  nlinarith [mul_le_mul_of_nonneg_left hH.le (by positivity : (0 : ℝ) ≤ η ^ 2 / 2 + 2 * η)]

/-- Dense common suffix fibers for every line give the same lower bound for the average
fixed-suffix line density, by double counting. -/
lemma average_suffixLines_lower {k m : ℕ} {ι κ : Type*}
    [Fintype (κ → Fin (k + 1))]
    [Fintype (Combinatorics.Line (Fin k) (Fin m))]
    [Nonempty (Combinatorics.Line (Fin k) (Fin m))]
    [DecidableEq (ι ⊕ κ → Fin (k + 1))]
    {V : Combinatorics.Subspace (Fin m) (Fin (k + 1)) ι}
    {A : Finset (ι ⊕ κ → Fin (k + 1))} {θ : ℝ}
    (hV : ∀ l : Combinatorics.Line (Fin k) (Fin m),
      θ ≤ ((univ.filter fun y ↦
        ∀ a, Sum.elim (V (Fin.castSucc ∘ l a)) y ∈ A).dens : ℝ)) :
    θ ≤ 𝔼 y : κ → Fin (k + 1), ((suffixLines V A y).dens : ℝ) := by
  refine (le_expect univ_nonempty fun l _ ↦ hV l).trans_eq ?_
  unfold suffixLines
  exact Subspace.expect_dens_filter_comm _

/-- A function bounded above by one with average at least `θ` exceeds `θ/2` on a set of
density at least `θ/2`. -/
lemma density_half_threshold {X : Type*} [Fintype X] [Nonempty X]
    {f : X → ℝ} {θ : ℝ} (hθ₀ : 0 < θ) (hθ₁ : θ ≤ 1)
    (hf₁ : ∀ x, f x ≤ 1) (havg : θ ≤ 𝔼 x : X, f x) :
    θ / 2 ≤ ((univ.filter fun x ↦ θ / 2 ≤ f x).dens : ℝ) := by
  refine le_trans ?_
    (density_ge_threshold hf₁ (by linarith) havg)
  rw [le_div_iff₀ (by linarith : (0 : ℝ) < 1 - θ / 2)]
  nlinarith [sq_nonneg (θ / 2)]

/-- Two subsets of densities at least `1-η` and `θ/2` intersect when `η < θ/2`. -/
lemma exists_mem_inter_of_large_density {X : Type*} [Fintype X]
    {S T : Finset X} {η θ : ℝ}
    (hS : 1 - η ≤ (S.dens : ℝ)) (hT : θ / 2 ≤ (T.dens : ℝ))
    (hηθ : η < θ / 2) : ∃ x, x ∈ S ∧ x ∈ T := by
  classical
  by_contra! h
  have hunion : ((S ∪ T).dens : ℝ) = (S.dens : ℝ) + (T.dens : ℝ) := by
    exact_mod_cast dens_union_of_disjoint (disjoint_left.mpr h)
  linarith [(by exact_mod_cast dens_le_one : ((S ∪ T).dens : ℝ) ≤ 1)]

/-- Correlated fibers yield either a dense fixed suffix or a fixed suffix supporting many
complete parameter lines.

If no suffix pullback reaches density `δ + η²/2`, then all but an `η`-fraction of the suffixes
have pullback density at least `δ - 2η`, a `θ/2`-fraction support a `θ/2`-fraction of the lines,
and `η < θ/2` makes the two sets meet. -/
lemma exists_suffix_many_lines {k m : ℕ}
    [Fintype (Combinatorics.Line (Fin k) (Fin m))]
    [Nonempty (Combinatorics.Line (Fin k) (Fin m))]
    {δ : ℝ} (hδ₀ : 0 < δ) (hδ₁ : δ ≤ 1)
    {ι κ : Type*} [Fintype (Fin m → Fin (k + 1))]
    [Fintype (κ → Fin (k + 1))]
    [DecidableEq (ι ⊕ κ → Fin (k + 1))]
    {A : Finset (ι ⊕ κ → Fin (k + 1))}
    {V : Combinatorics.Subspace (Fin m) (Fin (k + 1)) ι}
    (hfiber : ∀ x, δ - Parameters.η k N δ ^ 2 / 2 ≤ ((fiber A (V x)).dens : ℝ))
    (hlines : ∀ l : Combinatorics.Line (Fin k) (Fin m),
      Parameters.θ k N δ ≤
        ((univ.filter fun y ↦
          ∀ a, Sum.elim (V (Fin.castSucc ∘ l a)) y ∈ A).dens : ℝ)) :
    (∃ y, δ + Parameters.η k N δ ^ 2 / 2 ≤
      ((suffixPullback V A y).dens : ℝ)) ∨
    ∃ y, δ - 2 * Parameters.η k N δ ≤ ((suffixPullback V A y).dens : ℝ) ∧
      Parameters.θ k N δ / 2 ≤ ((suffixLines V A y).dens : ℝ) := by
  rw [or_iff_not_imp_left]
  intro hinc
  push Not at hinc
  obtain ⟨y, hy, hylines⟩ := exists_mem_inter_of_large_density
    (density_near_average (Parameters.η_pos k N hδ₀) (average_suffixPullback_lower hfiber) hinc)
    (density_half_threshold (Parameters.θ_pos k N hδ₀) (Parameters.θ_le_one k N hδ₁)
      (fun y ↦ by exact_mod_cast dens_le_one) (average_suffixLines_lower hlines))
    (Parameters.η_lt_θ_div_two k N hδ₀)
  exact ⟨y, (mem_filter.1 hy).2, (mem_filter.1 hylines).2⟩

/-- Fixing a suffix and transporting the coordinates turns the relative density into the density
of the suffix pullback. -/
lemma Subspace.relativeDensity_fixSuffixReindex {k m p q n : ℕ} (e : Fin p ⊕ Fin q ≃ Fin n)
    (A : Finset (Fin n → Fin (k + 1))) (V : Combinatorics.Subspace (Fin m) (Fin (k + 1)) (Fin p))
    (y : Fin q → Fin (k + 1)) :
    Subspace.relativeDensity (Subspace.fixSuffixReindex e V y) A =
      (suffixPullback V (Subspace.splitWords e A) y).dens := by
  rw [Subspace.relativeDensity, suffixPullback]
  congr 1
  ext x
  simp

/-- Fixing a suffix and transporting the coordinates turns the complete lines into the suffix
lines. -/
lemma Subspace.filter_fixSuffixReindex_eq_suffixLines {k m p q n : ℕ}
    [Fintype (Combinatorics.Line (Fin k) (Fin m))] (e : Fin p ⊕ Fin q ≃ Fin n)
    (A : Finset (Fin n → Fin (k + 1))) (V : Combinatorics.Subspace (Fin m) (Fin (k + 1)) (Fin p))
    (y : Fin q → Fin (k + 1)) :
    (univ.filter fun l : Combinatorics.Line (Fin k) (Fin m) ↦
      ∀ a, Subspace.fixSuffixReindex e V y (Fin.castSucc ∘ l a) ∈ A) =
      suffixLines V (Subspace.splitWords e A) y := by
  ext l
  simp [suffixLines]

/-- The ambient dimension required by the many-lines lemma `exists_subspace_many_lines`: large
enough to make the fibers uniform above a subspace on which Graham--Rothschild canonizes the lines
of a parameter cube of dimension `max m (N + 1)`. -/
noncomputable def manyLinesBound (k N m : ℕ) (δ : ℝ) : ℕ :=
  Subspace.variableCutFibersBound (k + 1)
    (max 1 (GrahamRothschild.bound (k + 1) 2 (max m (N + 1)))) (Parameters.η k N δ ^ 2 / 2)

/-- Either density has already increased on an `m`-subspace, or a dense slice contains a positive
proportion of all parameter-cube lines. -/
lemma exists_subspace_many_lines {k : ℕ} (hk : 2 ≤ k)
    {m : ℕ} [Fintype (Combinatorics.Line (Fin k) (Fin m))]
    [Nonempty (Combinatorics.Line (Fin k) (Fin m))]
    (hm : 1 ≤ m) {δ : ℝ} (hN : IsDHJDimension k (δ / 4) (N + 1)) (hδ₀ : 0 < δ)
    (hδ₁ : δ ≤ 1)
    {n : ℕ} (hn : manyLinesBound k N m δ ≤ n)
    {A : Finset (Fin n → Fin (k + 1))} (hA : δ ≤ (A.dens : ℝ)) :
    (∃ V : Combinatorics.Subspace (Fin m) (Fin (k + 1)) (Fin n),
      δ + Parameters.η k N δ ^ 2 / 2 ≤ (Subspace.relativeDensity V A : ℝ)) ∨
    ∃ V : Combinatorics.Subspace (Fin m) (Fin (k + 1)) (Fin n),
      δ - 2 * Parameters.η k N δ ≤ (Subspace.relativeDensity V A : ℝ) ∧
      Parameters.θ k N δ / 2 ≤
        ((univ.filter fun l : Combinatorics.Line (Fin k) (Fin m) ↦
          ∀ a, V (Fin.castSucc ∘ l a) ∈ A).dens : ℝ) := by
  classical
  obtain ⟨p, q, e, -, U, hU⟩ := Subspace.variableCutFibersSufficient_of_le (le_max_left _ _)
    (by positivity [Parameters.η_pos k N hδ₀]) hn A
  obtain ⟨W, hWfiber, hWlines⟩ := exists_subspace_correlated_fibers hk hm hN hδ₀ hδ₁
    (M := max m (N + 1)) (le_max_left _ _) (le_max_right _ _) (le_max_right _ _)
    (A := Subspace.splitWords e A) (U := U) fun x ↦ by linarith [hU x]
  obtain ⟨y, hy⟩ | ⟨y, hy, hylines⟩ := exists_suffix_many_lines hδ₀ hδ₁ hWfiber hWlines
  · exact .inl ⟨Subspace.fixSuffixReindex e W y, by
      rwa [Subspace.relativeDensity_fixSuffixReindex]⟩
  · exact .inr ⟨Subspace.fixSuffixReindex e W y, by
      rwa [Subspace.relativeDensity_fixSuffixReindex], by
      rwa [Subspace.filter_fixSuffixReindex_eq_suffixLines]⟩

end DensityHalesJewett

end Part13_CorrelatedFibers

/- ===== Part 14: DensityHalesJewett/DensityIncrement/StructuredCorrelation.lean (Gabriel Dahia, Apache-2.0) ===== -/

section Part14_StructuredCorrelation

/-
Copyright (c) 2026 Gabriel Dahia. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Gabriel Dahia
-/

/-
# Structured correlation with insensitive intersections

Endpoint families turn many complete restricted-alphabet lines into a large intersection of
insensitive families. Its complement is partitioned into the pieces
`P_i = (C_i)ᶜ ∩ C_1 ∩ ⋯ ∩ C_(i-1)`, and one of them is an intersection of insensitive families
correlated with the ambient word family.
-/

open Finset
open Combinatorics
open scoped BigOperators

namespace DensityHalesJewett

variable {N : ℕ}

/-- `(k / (k + 1)) ^ m ≤ η` for every `m ≥ ⌈k / η⌉₊`, by Bernoulli's inequality
`(k / (k + 1)) ^ m ≤ k / (k + m)`. -/
lemma div_add_one_pow_le {k m : ℕ} (hk : 0 < k) {η : ℝ} (hη : 0 < η)
    (hm : ⌈(k : ℝ) / η⌉₊ ≤ m) : ((k : ℝ) / (k + 1)) ^ m ≤ η := by
  have hk : (0 : ℝ) < k := mod_cast hk
  rw [Nat.ceil_le, div_le_iff₀ hη] at hm
  rw [(by field_simp : (k : ℝ) / (k + 1) = (1 + 1 / (k : ℝ))⁻¹), inv_pow,
    inv_le_comm₀ (by positivity) hη]
  refine le_trans ?_ (one_add_mul_le_pow (by linarith [one_div_pos.2 hk]) m)
  rw [inv_le_iff_one_le_mul₀ hη]
  field_simp
  linarith [mul_pos hk hη]

/-- Replace every occurrence of the final alphabet letter by a fixed restricted-alphabet
letter. -/
def replaceLastLetter {k m : ℕ} (i : Fin k) (x : Fin m → Fin (k + 1)) :
    Fin m → Fin (k + 1) :=
  fun c ↦ if x c = Fin.last k then i.castSucc else x c

/-- The endpoint family associated with one restricted-alphabet letter. -/
def endpointFamily {k m n : ℕ}
    (A : Finset (Fin n → Fin (k + 1)))
    (V : Combinatorics.Subspace (Fin m) (Fin (k + 1)) (Fin n))
    (i : Fin k) : Finset (Fin m → Fin (k + 1)) :=
  univ.filter fun x ↦ V (replaceLastLetter i x) ∈ A

/-- Parameter words which avoid the final alphabet letter. -/
def restrictedParameterWords (k m : ℕ) : Finset (Fin m → Fin (k + 1)) :=
  Fintype.piFinset fun _ ↦ {Fin.last k}ᶜ

lemma card_restrictedParameterWords (k m : ℕ) :
    (restrictedParameterWords k m).card = k ^ m := by
  simp [restrictedParameterWords, card_compl]

lemma dens_restrictedParameterWords (k m : ℕ) :
    ((restrictedParameterWords k m).dens : ℝ) = ((k : ℝ) / (k + 1)) ^ m := by
  simp [nnratCast_dens, card_restrictedParameterWords, div_pow]

/-- Each endpoint family is insensitive to interchanging its selected letter with the final
letter. -/
lemma endpointFamily_isInsensitive {k m n : ℕ}
    (A : Finset (Fin n → Fin (k + 1)))
    (V : Combinatorics.Subspace (Fin m) (Fin (k + 1)) (Fin n)) (i : Fin k) :
    IsInsensitive i.castSucc (Fin.last k) (endpointFamily A V i) := by
  intro x y hxy
  have hreplace : replaceLastLetter i x = replaceLastLetter i y := by
    funext c
    by_cases hxi : x c = i.castSucc <;> by_cases hyi : y c = i.castSucc <;>
      grind [replaceLastLetter, hxy (x c), hxy (y c)]
  simp only [endpointFamily, mem_filter, mem_univ, true_and]
  rw [hreplace]

/-- Encode a restricted-alphabet line by the word using the final letter on its wildcard
coordinates. -/
private def lineEndpoint {k m : ℕ} (l : Combinatorics.Line (Fin k) (Fin m)) :
    Fin m → Fin (k + 1) :=
  fun c ↦
    match l.idxFun c with
    | none => Fin.last k
    | some a => a.castSucc

/-- The endpoint word remembers every fixed letter and every wildcard coordinate of a line. -/
private lemma lineEndpoint_injective {k m : ℕ} :
    Function.Injective (lineEndpoint : Combinatorics.Line (Fin k) (Fin m) →
      (Fin m → Fin (k + 1))) := by
  rintro ⟨f, hf⟩ ⟨g, hg⟩ hll
  congr
  funext c
  have hc := congrFun hll c
  cases hfc : f c <;> cases hgc : g c <;>
    simp_all [lineEndpoint, Fin.castSucc_ne_last, eq_comm (a := Fin.last k)]

private lemma replaceLastLetter_lineEndpoint {k m : ℕ} (i : Fin k)
    (l : Combinatorics.Line (Fin k) (Fin m)) :
    replaceLastLetter i (lineEndpoint l) = Fin.castSucc ∘ l i := by
  funext c
  cases hc : l.idxFun c <;>
    simp [lineEndpoint, replaceLastLetter, Combinatorics.Line.coe_apply, hc, Fin.castSucc_ne_last]

/-- Encoding lines by their endpoint words scales densities by the proportion of words using the
final letter. -/
private lemma dens_map_lineEndpoint {k m : ℕ} (hk : 0 < k)
    [Fintype (Combinatorics.Line (Fin k) (Fin m))]
    (s : Finset (Combinatorics.Line (Fin k) (Fin m))) :
    ((s.map ⟨lineEndpoint, lineEndpoint_injective⟩).dens : ℝ) =
      s.dens * (1 - (restrictedParameterWords k m).dens) := by
  rw [nnratCast_dens, card_map, ← nnratCast_dens_mul_natCast_card s, Subspace.card_line m hk,
    Nat.cast_sub (Nat.pow_le_pow_left k.le_succ m), dens_restrictedParameterWords, div_pow]
  simp only [Fintype.card_pi_const, Fintype.card_fin, Nat.cast_pow, Nat.cast_succ]
  field_simp

/-- The endpoint words of the restricted-alphabet lines whose points `V` maps into `A` lie in
every endpoint family, so many such lines give a dense intersection of endpoint families. -/
lemma endpointFamily_intersection_dense {k m n : ℕ} (hk : 0 < k)
    [Fintype (Combinatorics.Line (Fin k) (Fin m))] {θ : ℝ}
    {A : Finset (Fin n → Fin (k + 1))}
    {V : Combinatorics.Subspace (Fin m) (Fin (k + 1)) (Fin n)}
    (hrestricted : ((restrictedParameterWords k m).dens : ℝ) ≤ 1 / 2)
    (hlines : θ / 2 ≤
      ((univ.filter fun l : Combinatorics.Line (Fin k) (Fin m) ↦
        ∀ a, V (Fin.castSucc ∘ l a) ∈ A).dens : ℝ)) :
    θ / 4 ≤ ((IsInsensitive.intersection (endpointFamily A V)).dens : ℝ) := by
  classical
  set s := univ.filter fun l : Combinatorics.Line (Fin k) (Fin m) ↦
    ∀ a, V (Fin.castSucc ∘ l a) ∈ A
  calc θ / 4 ≤ (s.dens : ℝ) * (1 - (restrictedParameterWords k m).dens) := by
        nlinarith [(by positivity : (0 : ℝ) ≤ s.dens)]
    _ = ((s.map ⟨lineEndpoint, lineEndpoint_injective⟩).dens : ℝ) :=
        (dens_map_lineEndpoint hk s).symm
    _ ≤ _ := mod_cast dens_le_dens <| map_subset_iff_subset_preimage.2 fun l hl ↦ by
        simpa [s, endpointFamily, replaceLastLetter_lineEndpoint] using hl

/-- In a line-free ambient family, a word lying both in its pullback and in every endpoint family
cannot use the final alphabet letter. -/
lemma pullback_inter_endpointFamily_subset_restricted {k m n : ℕ}
    {A : Finset (Fin n → Fin (k + 1))}
    (V : Combinatorics.Subspace (Fin m) (Fin (k + 1)) (Fin n))
    (hfree : IsLineFree A) :
    pullback V A ∩ IsInsensitive.intersection (endpointFamily A V) ⊆
      restrictedParameterWords k m := by
  intro x hx
  obtain ⟨hxpull, hxinter⟩ := mem_inter.mp hx
  simp only [restrictedParameterWords, Fintype.mem_piFinset, mem_compl, mem_singleton]
  intro c hc
  let p : Combinatorics.Line (Fin (k + 1)) (Fin m) := {
    idxFun := fun i ↦ if x i = Fin.last k then none else some (x i)
    proper := ⟨c, if_pos hc⟩  -- rm-sz port: if_pos replaces ite_eq_left
  }
  have hp_last : p (Fin.last k) = x := by
    funext i
    by_cases hi : x i = Fin.last k <;> simp [p, Combinatorics.Line.coe_apply, hi]
  have hp_cast (i : Fin k) : p i.castSucc = replaceLastLetter i x := by
    funext j
    by_cases hj : x j = Fin.last k <;> simp [p, replaceLastLetter, Combinatorics.Line.coe_apply, hj]
  obtain ⟨a, ha⟩ := hfree (Subspace.composeLine V p)
  apply ha
  rw [Subspace.composeLine_apply]
  obtain ⟨i, rfl⟩ | rfl := Fin.eq_castSucc_or_eq_last a
  · rw [hp_cast]
    simpa [endpointFamily] using IsInsensitive.mem_intersection.mp hxinter i
  · rw [hp_last]
    simpa [pullback] using hxpull

/-- Many complete restricted-alphabet lines yield a large insensitive intersection whose part
inside a line-free family is small. -/
lemma exists_endpoint_insensitive_intersection {k m n : ℕ} (hk : 2 ≤ k)
    [Fintype (Combinatorics.Line (Fin k) (Fin m))] {δ : ℝ} (hδ₁ : δ ≤ 1)
    (hm_large : ((k : ℝ) / (k + 1)) ^ m ≤ Parameters.η k N δ)
    {A : Finset (Fin n → Fin (k + 1))}
    {V : Combinatorics.Subspace (Fin m) (Fin (k + 1)) (Fin n)}
    (hfree : IsLineFree A)
    (hlines : Parameters.θ k N δ / 2 ≤
      ((univ.filter fun l : Combinatorics.Line (Fin k) (Fin m) ↦
        ∀ a, V (Fin.castSucc ∘ l a) ∈ A).dens : ℝ)) :
    ∃ C : Fin k → Finset (Fin m → Fin (k + 1)),
      (∀ i, IsInsensitive i.castSucc (Fin.last k) (C i)) ∧
      Parameters.θ k N δ / 4 ≤ ((IsInsensitive.intersection C).dens : ℝ) ∧
      ((pullback V A ∩ IsInsensitive.intersection C).dens : ℝ) ≤
        Parameters.η k N δ := by
  rw [← dens_restrictedParameterWords] at hm_large
  refine ⟨endpointFamily A V, endpointFamily_isInsensitive A V, ?_, ?_⟩
  · refine endpointFamily_intersection_dense (by omega) ?_ hlines
    linarith [Parameters.η_le_δ_div_six k N δ]
  · exact le_trans (mod_cast dens_mono <|
      pullback_inter_endpointFamily_subset_restricted V hfree) hm_large

/-- Removing an intersection of density at least `θ / 4`, while losing at most `η` of a family
of density `δ - 2η`, gives the two complement estimates used below. -/
lemma density_complement_bounds {X : Type*} [Fintype X] [Nonempty X]
    [DecidableEq X] {A C : Finset X} {δ η θ : ℝ}
    (hδ₀ : 0 ≤ δ) (hη₀ : 0 ≤ η) (hA : δ - 2 * η ≤ (A.dens : ℝ))
    (hC : θ / 4 ≤ (C.dens : ℝ))
    (hAC : ((A ∩ C).dens : ℝ) ≤ η)
    (hgain : (δ + 6 * η) * (1 - θ / 4) ≤ δ - 3 * η) :
    (δ + 6 * η) * ((Cᶜ).dens : ℝ) ≤ ((A ∩ Cᶜ).dens : ℝ) ∧
      δ - 3 * η ≤ ((A ∩ Cᶜ).dens : ℝ) := by
  have hsplitA : ((A ∩ C).dens : ℝ) + ((A ∩ Cᶜ).dens : ℝ) = (A.dens : ℝ) := by
    norm_cast
    simpa [sdiff_eq_inter_compl] using dens_inter_add_dens_sdiff A C
  have hsplitC : ((Cᶜ).dens : ℝ) + (C.dens : ℝ) = 1 := by
    norm_cast
    simpa [← compl_eq_univ_sdiff] using dens_sdiff_add_dens_eq_dens C.subset_univ
  exact ⟨(mul_le_mul_of_nonneg_left (by linarith) (by linarith)).trans
    (hgain.trans (by linarith)), by linarith⟩

/-- The piece `P_i = (C_i)ᶜ ∩ C_1 ∩ ⋯ ∩ C_(i-1)` of the partition of the complement of
`C_1 ∩ ⋯ ∩ C_k`. -/
def complPiece {k : ℕ} {X : Type*} [Fintype X] [DecidableEq X]
    (C : Fin k → Finset X) (i : Fin k) : Finset X :=
  univ.filter fun x ↦ x ∉ C i ∧ ∀ j < i, x ∈ C j

@[simp]
lemma mem_complPiece {k : ℕ} {X : Type*} [Fintype X] [DecidableEq X]
    {C : Fin k → Finset X} {i : Fin k} {x : X} :
    x ∈ complPiece C i ↔ x ∉ C i ∧ ∀ j < i, x ∈ C j := by
  simp [complPiece]

/-- The family `D` with `D_j = C_j` for `j < i`, `D_i = (C_i)ᶜ` and `D_j = univ` for `j > i`, whose
intersection is the piece `P_i`. -/
def complPieceFamily {k : ℕ} {X : Type*} [Fintype X] [DecidableEq X]
    (C : Fin k → Finset X) (i : Fin k) : Fin k → Finset X :=
  fun j ↦ if j < i then C j else if j = i then (C j)ᶜ else univ

/-- Every member of the family has the required sensitivity pair. -/
lemma complPieceFamily_isInsensitive {k : ℕ} {ι : Type*}
    [Fintype (ι → Fin (k + 1))] [DecidableEq (ι → Fin (k + 1))]
    {C : Fin k → Finset (ι → Fin (k + 1))}
    (hC : ∀ i, IsInsensitive i.castSucc (Fin.last k) (C i)) (i j : Fin k) :
    IsInsensitive j.castSucc (Fin.last k) (complPieceFamily C i j) := by
  unfold complPieceFamily
  split_ifs
  · exact hC j
  · exact (hC j).compl
  · simp [IsInsensitive]

/-- The intersection of the family is the piece `P_i`. -/
lemma complPieceFamily_intersection {k : ℕ} {X : Type*} [Fintype X] [DecidableEq X]
    (C : Fin k → Finset X) (i : Fin k) :
    IsInsensitive.intersection (complPieceFamily C i) = complPiece C i := by
  ext x
  simp only [IsInsensitive.mem_intersection, mem_complPiece, complPieceFamily]
  refine ⟨fun h ↦ ⟨by simpa using h i, fun j hj ↦ by simpa [hj] using h j⟩, ?_⟩
  rintro ⟨hi, hlt⟩ j
  obtain hj | rfl | hj := lt_trichotomy j i
  · simpa [hj] using hlt j hj
  · simpa
  · simp [hj.not_gt, hj.ne']

/-- The pieces cover the complement of the intersection. -/
lemma complPiece_biUnion {k : ℕ} {X : Type*} [Fintype X] [DecidableEq X]
    (C : Fin k → Finset X) :
    univ.biUnion (complPiece C) = (IsInsensitive.intersection C)ᶜ := by
  ext x
  simp only [mem_biUnion, mem_univ, true_and, mem_complPiece, mem_compl,
    IsInsensitive.mem_intersection, not_forall]
  refine ⟨fun ⟨i, hi, _⟩ ↦ ⟨i, hi⟩, ?_⟩
  rintro ⟨j, hj⟩
  obtain ⟨i, hi, hmin⟩ := wellFounded_lt.has_min {i | x ∉ C i} ⟨j, hj⟩
  exact ⟨i, hi, fun j hji ↦ not_not.1 fun hj ↦ hmin j hj hji⟩

/-- Distinct pieces are disjoint. -/
lemma complPiece_pairwiseDisjoint {k : ℕ} {X : Type*} [Fintype X] [DecidableEq X]
    (C : Fin k → Finset X) :
    ((univ : Finset (Fin k)) : Set (Fin k)).PairwiseDisjoint (complPiece C) := by
  intro i _ j _ hij
  rw [Function.onFun, disjoint_left]
  intro x hxi hxj
  rw [mem_complPiece] at hxi hxj
  obtain hij | hji := hij.lt_or_gt
  · exact hxi.1 (hxj.2 i hij)
  · exact hxj.1 (hxi.2 j hji)

/-- The pieces split the part of `A` outside the intersection. -/
lemma sum_dens_inter_complPiece {k : ℕ} {X : Type*} [Fintype X] [DecidableEq X]
    (A : Finset X) (C : Fin k → Finset X) :
    ∑ i, ((A ∩ complPiece C i).dens : ℝ) =
      ((A ∩ (IsInsensitive.intersection C)ᶜ).dens : ℝ) := by
  rw [← complPiece_biUnion, inter_biUnion,
    dens_biUnion ((complPiece_pairwiseDisjoint C).mono fun _ ↦ inter_subset_right),
    NNRat.cast_sum]

/-- The pieces partition the complement of the intersection. -/
lemma sum_dens_complPiece {k : ℕ} {X : Type*} [Fintype X] [DecidableEq X]
    (C : Fin k → Finset X) :
    ∑ i, ((complPiece C i).dens : ℝ) = ((IsInsensitive.intersection C)ᶜ.dens : ℝ) := by
  simpa using sum_dens_inter_complPiece univ C

/-- If `a ≤ c` pointwise and `ε * ∑ i, c i + card ι * γ ≤ ∑ i, a i`, then some `i` has
`γ ≤ c i` and `ε * c i ≤ a i`. -/
lemma exists_le_and_mul_le_of_sum_le {ι : Type*} [Fintype ι] [Nonempty ι] {a c : ι → ℝ}
    {ε γ : ℝ} (hε : 0 ≤ ε) (hγ : 0 ≤ γ) (hc : ∀ i, 0 ≤ c i) (hac : ∀ i, a i ≤ c i)
    (h : ε * ∑ i, c i + Fintype.card ι * γ ≤ ∑ i, a i) :
    ∃ i, γ ≤ c i ∧ ε * c i ≤ a i := by
  by_contra! hlt
  have hlt' (i : ι) : a i < ε * c i + γ := by
    by_cases hi : γ ≤ c i
    · linarith [hlt i hi]
    · nlinarith [hac i, mul_nonneg hε (hc i)]
  have hsum := sum_lt_sum_of_nonempty univ_nonempty fun i _ ↦ hlt' i
  simp only [sum_add_distrib, ← mul_sum, sum_const, card_univ, nsmul_eq_mul] at hsum
  linarith

/-- Two global density estimates on the complement of `intersection C` make one piece
both large and relatively dense in `A`. -/
lemma exists_dense_complPiece {k : ℕ} (hk : 2 ≤ k)
    {δ : ℝ} (hδ₀ : 0 < δ) (hδ₁ : δ ≤ 1)
    {X : Type*} [Fintype X] [DecidableEq X]
    {A : Finset X} {C : Fin k → Finset X}
    (hweighted : (δ + 6 * Parameters.η k N δ) *
        ((IsInsensitive.intersection C)ᶜ.dens : ℝ) ≤
      ((A ∩ (IsInsensitive.intersection C)ᶜ).dens : ℝ))
    (hlarge : δ - 3 * Parameters.η k N δ ≤
      ((A ∩ (IsInsensitive.intersection C)ᶜ).dens : ℝ)) :
    ∃ i : Fin k,
      Parameters.γ k N δ ≤ ((complPiece C i).dens : ℝ) ∧
      (δ + Parameters.γ k N δ) * ((complPiece C i).dens : ℝ) ≤
        ((A ∩ complPiece C i).dens : ℝ) := by
  have : Nonempty (Fin k) := ⟨⟨0, by omega⟩⟩
  have hc : ((A ∩ (IsInsensitive.intersection C)ᶜ).dens : ℝ) ≤
      ((IsInsensitive.intersection C)ᶜ.dens : ℝ) := mod_cast dens_le_dens inter_subset_right
  have hγ := Parameters.γ_pos hk N hδ₀
  refine exists_le_and_mul_le_of_sum_le (by positivity) hγ.le (fun _ ↦ by positivity)
    (fun _ ↦ mod_cast dens_le_dens inter_subset_right) ?_
  rw [sum_dens_inter_complPiece, sum_dens_complPiece, Fintype.card_fin]
  linarith [Parameters.add_γ_mul_add_mul_γ_le (by omega : 0 < k) N hδ₀ hδ₁
    (c := ((IsInsensitive.intersection C)ᶜ.dens : ℝ))
    (by linarith [Parameters.η_le_δ_div_six k N δ])]

/-- Correlation with a positive-density intersection of insensitive families. -/
lemma exists_structured_correlation {k : ℕ} (hk : 2 ≤ k)
    {m n : ℕ} (hm : 1 ≤ m)
    [Nonempty (Combinatorics.Line (Fin k) (Fin m))]
    {δ : ℝ} (hN : IsDHJDimension k (δ / 4) (N + 1)) (hδ₀ : 0 < δ) (hδ₁ : δ ≤ 1)
    (hm_large : ((k : ℝ) / (k + 1)) ^ m ≤ Parameters.η k N δ)
    (hn : manyLinesBound k N m δ ≤ n)
    {A : Finset (Fin n → Fin (k + 1))} (hA : δ ≤ (A.dens : ℝ))
    (hfree : IsLineFree A) :
    ∃ V : Combinatorics.Subspace (Fin m) (Fin (k + 1)) (Fin n),
      ∃ D : Fin k → Finset (Fin m → Fin (k + 1)),
        (∀ i, IsInsensitive i.castSucc (Fin.last k) (D i)) ∧
        Parameters.γ k N δ ≤ ((IsInsensitive.intersection D).dens : ℝ) ∧
        (δ + Parameters.γ k N δ) * ((IsInsensitive.intersection D).dens : ℝ) ≤
          ((pullback V A ∩ IsInsensitive.intersection D).dens : ℝ) := by
  classical
  let : Fintype (Combinatorics.Line (Fin k) (Fin m)) :=
    Fintype.ofInjective (fun l ↦ l.idxFun) fun _ _ h ↦ Combinatorics.Line.ext h
  obtain ⟨V, hV⟩ | ⟨V, hV, hlines⟩ := exists_subspace_many_lines hk hm hN hδ₀ hδ₁ hn hA
  · refine ⟨V, fun _ ↦ univ, fun _ ↦ by simp [IsInsensitive], ?_⟩
    have hη := Parameters.η_le_δ_div_six k N δ
    have hγ := Parameters.γ_le_η_sq_div_two k N δ
    rw [(by ext; simp : IsInsensitive.intersection
      (fun _ : Fin k ↦ (univ : Finset (Fin m → Fin (k + 1)))) = univ), dens_univ, inter_univ,
      NNRat.cast_one, mul_one]
    change _ ≤ ((pullback V A).dens : ℝ) at hV
    exact ⟨by nlinarith [Parameters.η_pos k N hδ₀], by linarith⟩
  obtain ⟨C, hC, hCdense, hAC⟩ :=
    exists_endpoint_insensitive_intersection hk hδ₁ hm_large hfree hlines
  obtain ⟨hweighted, hlarge⟩ := density_complement_bounds (A := pullback V A) hδ₀.le
    (Parameters.η_pos k N hδ₀).le hV hCdense hAC (Parameters.mul_one_sub_θ_div_four_le k N hδ₀)
  obtain ⟨i, hi⟩ := exists_dense_complPiece hk hδ₀ hδ₁ hweighted hlarge
  refine ⟨V, complPieceFamily C i, complPieceFamily_isInsensitive hC i, ?_⟩
  rwa [complPieceFamily_intersection]

end DensityHalesJewett

end Part14_StructuredCorrelation

/- ===== Part 15: DensityHalesJewett/DensityIncrement.lean (Gabriel Dahia, Apache-2.0) ===== -/

section Part15_DensityIncrement

/-
Copyright (c) 2026 Gabriel Dahia. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Gabriel Dahia
-/

/-
# The density-increment dichotomy

Tiling a structured insensitive intersection by subspaces and averaging over the tiles turns
structured correlation into a density increment on a subspace.
-/

open Finset
open Combinatorics
open scoped BigOperators

namespace DensityHalesJewett

variable {N : ℕ}

/-- Relative density in a composite subspace is relative density in the inner subspace of the
outer pullback. -/
lemma Subspace.relativeDensity_compose {α η ζ ι : Type*}
    [Fintype (η → α)] [Fintype (ζ → α)] [DecidableEq (η → α)]
    [DecidableEq (ι → α)]
    (V : Combinatorics.Subspace η α ι) (W : Combinatorics.Subspace ζ α η)
    (A : Finset (ι → α)) :
    (relativeDensity (compose V W) A : ℝ) =
      (relativeDensity W (pullback V A) : ℝ) := by
  simp only [relativeDensity, pullback, mem_filter, mem_univ, true_and,
    compose_apply]

/-- If `P` has density at least `δ + γ` relative to `C`, of density at least `γ`, then it has
density at least `δ + γ / 2` relative to `C` minus a set of density at most `γ ^ 2 / 2`. -/
lemma add_div_two_mul_dens_sdiff_le {X : Type*} [Fintype X] [DecidableEq X] {P C U : Finset X}
    {δ γ : ℝ} (hδ : 0 ≤ δ) (hγ : 0 ≤ γ) (hC : γ ≤ (C.dens : ℝ))
    (hPC : (δ + γ) * (C.dens : ℝ) ≤ ((P ∩ C).dens : ℝ)) (hU : (U.dens : ℝ) ≤ γ ^ 2 / 2) :
    (δ + γ / 2) * ((C \ U).dens : ℝ) ≤ ((P ∩ (C \ U)).dens : ℝ) := by
  have hP : ((P ∩ C).dens : ℝ) ≤ ((P ∩ (C \ U)).dens : ℝ) + (U.dens : ℝ) :=
    mod_cast (dens_le_dens (t := P ∩ (C \ U) ∪ U) fun x ↦ by simp; tauto).trans
      (dens_union_le _ _)
  have hCU : ((C \ U).dens : ℝ) ≤ (C.dens : ℝ) := mod_cast dens_le_dens sdiff_subset
  nlinarith [mul_le_mul_of_nonneg_left hCU (by positivity : 0 ≤ δ + γ / 2),
    mul_le_mul_of_nonneg_left hC hγ]

/-- A structured correlation inside `V` gives a `d`-dimensional subspace on which `A` has relative
density at least `δ + γ / 2`: tile the insensitive intersection by `d`-subspaces with tolerance
`β ≤ γ ^ 2 / (4 * k)`, keep half of the correlation gain on the covered part, average over the
tiles and compose the chosen tile with `V`. -/
lemma exists_density_increment_subspace_of_structured_correlation {k d m n : ℕ} {F : ℝ → ℕ}
    (hk : 2 ≤ k) (hF : IsDHJBound k F) (hd : 1 ≤ d) {δ : ℝ} (hδ₀ : 0 < δ) (hδ₁ : δ ≤ 1)
    {β : ℝ} (hβ₀ : 0 < β) (hβ : β ≤ Parameters.γ k N δ ^ 2 / (4 * (k : ℝ)))
    (hm_tiling : IsInsensitive.intersectionTilingBound k F k d β ≤ m)
    {A : Finset (Fin n → Fin (k + 1))}
    {V : Combinatorics.Subspace (Fin m) (Fin (k + 1)) (Fin n)}
    {D : Fin k → Finset (Fin m → Fin (k + 1))}
    (hD : ∀ i, IsInsensitive i.castSucc (Fin.last k) (D i))
    (hDdense : Parameters.γ k N δ ≤ ((IsInsensitive.intersection D).dens : ℝ))
    (hcorrelation : (δ + Parameters.γ k N δ) *
        ((IsInsensitive.intersection D).dens : ℝ) ≤
      ((pullback V A ∩ IsInsensitive.intersection D).dens : ℝ)) :
    ∃ W : Combinatorics.Subspace (Fin d) (Fin (k + 1)) (Fin n),
      δ + Parameters.γ k N δ / 2 ≤ (Subspace.relativeDensity W A : ℝ) := by
  classical
  obtain ⟨𝒱, h𝒱, hU⟩ := IsInsensitive.exists_disjoint_subspaces_iInter hF (by omega) le_rfl hd
    hβ₀ hm_tiling (by simpa using hD)
  have hγ₀ := Parameters.γ_pos hk N hδ₀
  replace hU : ((IsInsensitive.uncovered (IsInsensitive.intersection D) 𝒱).dens : ℝ) ≤
      Parameters.γ k N δ ^ 2 / 2 := by
    linarith [(le_div_iff₀ (by exact_mod_cast (by omega : 0 < 4 * k))).1 hβ]
  have hne : (IsInsensitive.intersection D \
      IsInsensitive.uncovered (IsInsensitive.intersection D) 𝒱).Nonempty :=
    sdiff_nonempty.2 fun hsub ↦ (dens_le_dens hsub).not_gt <| mod_cast hU.trans_lt <|
      (by nlinarith [Parameters.γ_le_three_mul_η k N δ, Parameters.η_le_δ_div_six k N δ] :
        Parameters.γ k N δ ^ 2 / 2 < Parameters.γ k N δ).trans_le hDdense
  obtain ⟨W, -, hW⟩ := h𝒱.exists_le_relativeDensity (A := pullback V A) hne
    (add_div_two_mul_dens_sdiff_le hδ₀.le hγ₀.le hDdense hcorrelation hU)
  exact ⟨Subspace.compose V W, by rwa [Subspace.relativeDensity_compose]⟩

/-- The dimension of the parameter cube on which one density increment towards a `d`-dimensional
subspace is carried out: large enough for the insensitive-intersection construction and for
tiling that intersection by `d`-subspaces. -/
noncomputable def workingDimension (k : ℕ) (F : ℝ → ℕ) (d : ℕ) (δ : ℝ) : ℕ :=
  max (max 1 ⌈(k : ℝ) / Parameters.η k (F (δ / 4)) δ⌉₊)
    (IsInsensitive.intersectionTilingBound k F k d
      (Parameters.γ k (F (δ / 4)) δ ^ 2 / (4 * (k : ℝ))))

/-- An ambient dimension in which a line-free family of density at least `δ` over `k + 1` letters
has a density increment on a `d`-dimensional subspace, given a bound `F` for density Hales--Jewett
over `k` letters. -/
noncomputable def incrementBound (k : ℕ) (F : ℝ → ℕ) (d : ℕ) (δ : ℝ) : ℕ :=
  manyLinesBound k (F (δ / 4)) (workingDimension k F d δ) δ

/-- The density increment in a working dimension `m` and with density Hales--Jewett over `k`
letters applied in dimension `N + 1`. The family may have any density `ρ ≥ δ`, while the
dimensions and the increment are those of the density `δ`. -/
lemma density_increment_of_le {k d m n : ℕ} (hk : 2 ≤ k) {F : ℝ → ℕ} (hF : IsDHJBound k F)
    (hd : 1 ≤ d) {δ ρ : ℝ} (hδ₀ : 0 < δ) (hδρ : δ ≤ ρ) (hρ₁ : ρ ≤ 1)
    (hN : IsDHJDimension k (δ / 4) (N + 1)) (hm : 1 ≤ m)
    (hm_large : ⌈(k : ℝ) / Parameters.η k N δ⌉₊ ≤ m)
    (hm_tiling : IsInsensitive.intersectionTilingBound k F k d
      (Parameters.γ k N δ ^ 2 / (4 * (k : ℝ))) ≤ m)
    (hn : manyLinesBound k N m δ ≤ n)
    {A : Finset (Fin n → Fin (k + 1))} (hA : ρ ≤ (A.dens : ℝ)) (hfree : IsLineFree A) :
    ∃ V : Combinatorics.Subspace (Fin d) (Fin (k + 1)) (Fin n),
      ρ + Parameters.γ k N δ / 2 ≤ (Subspace.relativeDensity V A : ℝ) := by
  have hρ₀ : 0 < ρ := hδ₀.trans_le hδρ
  have hη := Parameters.η_mono k N hδ₀ hδρ
  have hγ := Parameters.γ_mono k N hδ₀ hδρ
  have : Nonempty (Fin m) := ⟨⟨0, hm⟩⟩
  have : Nonempty (Combinatorics.Line (Fin k) (Fin m)) :=
    ⟨Combinatorics.Line.diagonal (Fin k) (Fin m)⟩
  obtain ⟨V, D, hD, hDdense, hcorrelation⟩ :=
    exists_structured_correlation hk hm (hN.mono (by linarith)) hρ₀ hρ₁
      ((div_add_one_pow_le (by omega) (Parameters.η_pos k N hδ₀) hm_large).trans hη)
      ((Subspace.variableCutFibersBound_mono (by omega) le_rfl
        (by positivity [Parameters.η_pos k N hδ₀])
        (by gcongr; positivity [Parameters.η_pos k N hδ₀])).trans hn) hA hfree
  obtain ⟨W, hW⟩ :=
    exists_density_increment_subspace_of_structured_correlation hk hF hd hρ₀ hρ₁
      (by positivity [Parameters.γ_pos hk N hδ₀, (by omega : 0 < k)])
      (by gcongr; positivity [Parameters.γ_pos hk N hδ₀]) hm_tiling hD hDdense hcorrelation
  exact ⟨W, by linarith⟩

/-- A word family of density at least `ρ ≥ δ` contains a line or has density at least `ρ + γ / 2`
on a `d`-dimensional subspace, in every dimension `n ≥ incrementBound k F d δ`. -/
lemma density_increment {k : ℕ} (hk : 2 ≤ k) {F : ℝ → ℕ} (hF : IsDHJBound k F)
    {d : ℕ} (hd : 1 ≤ d) {δ ρ : ℝ} (hδ₀ : 0 < δ) (hδρ : δ ≤ ρ) (hρ₁ : ρ ≤ 1)
    {n : ℕ} (hn : incrementBound k F d δ ≤ n)
    {A : Finset (Fin n → Fin (k + 1))} (hA : ρ ≤ (A.dens : ℝ)) :
    (∃ l : Combinatorics.Line (Fin (k + 1)) (Fin n), ∀ a, l a ∈ A) ∨
      ∃ V : Combinatorics.Subspace (Fin d) (Fin (k + 1)) (Fin n),
        ρ + Parameters.γ k (F (δ / 4)) δ / 2 ≤ (Subspace.relativeDensity V A : ℝ) := by
  by_cases hfree : IsLineFree A
  · exact Or.inr <|
      density_increment_of_le hk hF hd hδ₀ hδρ hρ₁
        (hF (δ / 4) (by linarith) _ (Nat.le_succ _))
        ((le_max_left _ _).trans (le_max_left _ _))
        ((le_max_right _ _).trans (le_max_left _ _)) (le_max_right _ _) hn hA hfree
  · exact Or.inl (by simpa [IsLineFree] using hfree)

end DensityHalesJewett

end Part15_DensityIncrement

/- ===== Part 16: DensityHalesJewett/Induction.lean (Gabriel Dahia, Apache-2.0) ===== -/

section Part16_Induction

/-
Copyright (c) 2026 Gabriel Dahia. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Gabriel Dahia
-/

/-
# Density Hales--Jewett: the base case and the inductive step

The binary base case, by Sperner's theorem, and the step from `k` to `k + 1` letters, by iterating
the density increment.

Both carry an explicit bound. For two letters it is `2 * ⌈1 / δ ^ 2⌉₊`. Passing from `k` to
`k + 1` letters with a bound `F` for `k` letters, `stepBound k F` iterates the dimension
`incrementBound k F` of one density increment once for each increment that fits below density
one. Shelah's bound `Combinatorics.Line.shelahBound` for the Hales--Jewett numbers enters it
through the Graham--Rothschild bound.

The induction is run in `DensityHalesJewett.isDHJBound_ack`, which bounds its result by the
Ackermann function.
-/

open Finset
open Combinatorics

namespace DensityHalesJewett

/-- Identify a binary word with the coordinates on which it equals `1`. -/
def binarySupport {ι : Type*} [Fintype ι] (w : ι → Fin 2) : Finset ι :=
  univ.filter fun i ↦ w i = 1

@[simp]
lemma mem_binarySupport {ι : Type*} [Fintype ι] {w : ι → Fin 2} {i : ι} :
    i ∈ binarySupport w ↔ w i = 1 := by
  simp [binarySupport]

/-- Two binary words are the ordered points of a combinatorial line exactly when their supports
are strictly comparable. -/
lemma binary_line_iff_ssubset {ι : Type*} [Fintype ι] (x y : ι → Fin 2) :
    (∃ l : Combinatorics.Line (Fin 2) ι, l 0 = x ∧ l 1 = y) ↔
      binarySupport x ⊂ binarySupport y := by
  constructor
  · rintro ⟨l, rfl, rfl⟩
    obtain ⟨i, hi⟩ := l.proper
    refine (ssubset_iff_of_subset ?_).2 ⟨i, by simp [hi], by simp [hi]⟩
    intro j hj
    cases hj' : l.idxFun j <;> simp_all
  · intro h
    obtain ⟨i, hiy, hix⟩ := exists_of_ssubset h
    rw [mem_binarySupport] at hiy hix
    have hsub (j : ι) (hj : x j = 1) : y j = 1 := by simpa using h.1 (mem_binarySupport.2 hj)
    clear h
    refine ⟨⟨fun j ↦ if x j = y j then some (x j) else none, i, by grind⟩, ?_, ?_⟩ <;>
      funext j <;> grind [Combinatorics.Line.coe_apply]

/-- A binary word is determined by its support. -/
lemma binarySupport_injective {ι : Type*} [Fintype ι] :
    Function.Injective (binarySupport : (ι → Fin 2) → Finset ι) := by
  intro x y hxy
  funext i
  have hi : x i = 1 ↔ y i = 1 := by simpa using Finset.ext_iff.mp hxy i
  grind

/-- A squared elementary upper bound for the normalized central binomial coefficient. -/
lemma centralBinom_ratio_sq_mul_le (m : ℕ) :
    ((Nat.centralBinom m : ℝ) / 4 ^ m) ^ 2 * (3 * m + 1) ≤ 1 := by
  induction m with
  | zero => norm_num [Nat.centralBinom]
  | succ m ih =>
      have hrec : ((m + 1 : ℕ) : ℝ) * Nat.centralBinom (m + 1) =
          2 * (2 * m + 1) * Nat.centralBinom m := by
        exact_mod_cast Nat.succ_mul_centralBinom_succ m
      have hratio : (Nat.centralBinom (m + 1) : ℝ) / 4 ^ (m + 1) =
          ((Nat.centralBinom m : ℝ) / 4 ^ m) *
            ((2 * m + 1 : ℝ) / (2 * (m + 1))) := by
        rw [pow_succ]
        field_simp
        push_cast at hrec ⊢
        linear_combination 2 * hrec
      rw [hratio, mul_pow, mul_assoc]
      refine le_trans (mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)) ih
      rw [div_pow, div_mul_eq_mul_div]
      apply (div_le_iff₀ (sq_pos_of_pos (by positivity))).mpr
      push_cast
      ring_nf
      nlinarith

/-- The middle binomial coefficient is at most the reciprocal square-root proportion of the
Boolean cube. -/
lemma centralBinom_ratio_le_inv_sqrt (m : ℕ) :
    (Nat.centralBinom m : ℝ) / 4 ^ m ≤ (√(3 * m + 1))⁻¹ := by
  rw [inv_eq_one_div, le_div_iff₀ (Real.sqrt_pos.2 (by positivity)),
    ← sq_le_sq₀ (by positivity) (by positivity), mul_pow, Real.sq_sqrt (by positivity)]
  simpa [one_pow] using centralBinom_ratio_sq_mul_le m

/-- The two normalizations of the binomial denominator, one per half-dimension and one per
dimension, agree. -/
private lemma two_pow_two_mul (m : ℕ) : (2 : ℝ) ^ (2 * m) = 4 ^ m := by
  rw [pow_mul]
  norm_num

/-- Reduce the normalized middle binomial coefficient in any dimension to the central coefficient
in half that dimension. -/
lemma middleBinomial_ratio_le_central (n : ℕ) :
    (n.choose (n / 2) : ℝ) / 2 ^ n ≤
      (Nat.centralBinom (n / 2) : ℝ) / 4 ^ (n / 2) := by
  obtain ⟨m, hm | hm⟩ := Nat.even_or_odd' n
  · subst n
    rw [Nat.mul_div_cancel_left m two_pos, Nat.centralBinom, two_pow_two_mul]
  · subst n
    rw [(by omega : (2 * m + 1) / 2 = m), Nat.centralBinom]
    cases m with
    | zero => norm_num
    | succ m =>
      have hchoose : (2 * (m + 1) + 1).choose (m + 1) ≤
          2 * Nat.centralBinom (m + 1) := by
        rw [Nat.choose_succ_left (2 * (m + 1)) (m + 1) (by grind)]
        simpa [Nat.add_sub_cancel, two_mul] using
          add_le_add (Nat.choose_le_centralBinom m (m + 1))
            (Nat.choose_le_centralBinom (m + 1) (m + 1))
      rw [pow_succ, two_pow_two_mul, mul_comm (4 ^ (m + 1) : ℝ) 2]
      apply le_trans (b := (2 * Nat.centralBinom (m + 1) : ℝ) /
        (2 * 4 ^ (m + 1)))
      · exact (div_le_div_iff_of_pos_right
          (by positivity : (0 : ℝ) < 2 * 4 ^ (m + 1))).mpr <| by
            exact_mod_cast hchoose
      · field_simp
        rfl

/-- Beyond an explicit dimension the middle layer occupies less than any prescribed positive
proportion of the Boolean cube. -/
lemma middleBinomial_lt {δ : ℝ} (hδ : 0 < δ) {n : ℕ} (hn : 2 * ⌈1 / δ ^ 2⌉₊ ≤ n) :
    (n.choose (n / 2) : ℝ) < δ * 2 ^ n := by
  have hMn : ⌈1 / δ ^ 2⌉₊ ≤ n / 2 := (Nat.le_div_iff_mul_le (by norm_num)).mpr (by grind)
  have hsq : 1 / δ ^ 2 < 3 * ((n / 2 : ℕ) : ℝ) + 1 := by
    have hceil : 1 / δ ^ 2 ≤ ((n / 2 : ℕ) : ℝ) := (Nat.le_ceil _).trans (by exact_mod_cast hMn)
    linarith [(Nat.cast_nonneg (n / 2) : (0 : ℝ) ≤ ((n / 2 : ℕ) : ℝ))]
  apply (div_lt_iff₀ (by positivity : (0 : ℝ) < 2 ^ n)).mp
  apply (middleBinomial_ratio_le_central n).trans_lt
  apply (centralBinom_ratio_le_inv_sqrt (n / 2)).trans_lt
  rw [inv_lt_comm₀ (Real.sqrt_pos.2 (by positivity)) hδ]
  apply Real.lt_sqrt_of_sq_lt
  rwa [inv_pow, ← one_div]

/-- Density Hales--Jewett for the binary alphabet, beyond an explicit dimension. -/
lemma exists_line_of_binary_density {δ : ℝ} (hδ : 0 < δ) {n : ℕ} (hn : 2 * ⌈1 / δ ^ 2⌉₊ ≤ n)
    {A : Finset (Fin n → Fin 2)} (hA : δ * (2 : ℝ) ^ n ≤ #A) :
    ∃ l : Combinatorics.Line (Fin 2) (Fin n), ∀ a, l a ∈ A := by
  by_contra hline
  have hB : IsAntichain (· ⊆ ·) (A.image binarySupport : Set (Finset (Fin n))) := by
    intro s hs t ht hst hsub
    obtain ⟨x, hx, rfl⟩ := mem_image.mp hs
    obtain ⟨y, hy, rfl⟩ := mem_image.mp ht
    obtain ⟨l, rfl, rfl⟩ :=
      (binary_line_iff_ssubset x y).2 (Finset.ssubset_iff_subset_ne.2 ⟨hsub, hst⟩)
    exact hline ⟨l, Fin.forall_fin_two.2 ⟨hx, hy⟩⟩
  have hcard : #A ≤ n.choose (n / 2) := by
    rw [← card_image_of_injective A binarySupport_injective]
    simpa using hB.sperner
  exact (not_lt_of_ge (hA.trans <| by exact_mod_cast hcard)) (middleBinomial_lt hδ hn)

/-- The explicit bound for the binary alphabet. -/
lemma isDHJBound_two : IsDHJBound 2 fun δ ↦ 2 * ⌈1 / δ ^ 2⌉₊ :=
  fun δ hδ n hn A hA ↦ exists_line_of_binary_density hδ hn (by exact_mod_cast hA)

/-- The coordinate subspace obtained by fixing every coordinate after the first `m`. -/
def prefixCoordinateSubspace {α : Type*} {m n : ℕ} (hmn : m ≤ n)
    (y : Fin (n - m) → α) : Combinatorics.Subspace (Fin m) α (Fin n) where
  idxFun i := ((Subspace.cutEquiv (Nat.add_sub_of_le hmn)).symm i).elim Sum.inr (Sum.inl ∘ y)
  proper e := ⟨Subspace.cutEquiv (Nat.add_sub_of_le hmn) (Sum.inl e), by simp⟩

@[simp]
lemma prefixCoordinateSubspace_apply {α : Type*} {m n : ℕ} (hmn : m ≤ n)
    (y : Fin (n - m) → α) (x : Fin m → α) :
    prefixCoordinateSubspace hmn y x =
      Sum.elim x y ∘ (Subspace.cutEquiv (Nat.add_sub_of_le hmn)).symm := by
  funext i
  cases h : (Subspace.cutEquiv (Nat.add_sub_of_le hmn)).symm i <;>
    simp [prefixCoordinateSubspace, Combinatorics.Subspace.coe_apply, h]

/-- A coordinate subspace of any prescribed smaller dimension has relative density at least the
ambient density. -/
lemma exists_density_preserving_subspace_of_le {k m n : ℕ} (hmn : m ≤ n)
    (A : Finset (Fin n → Fin (k + 1))) :
    ∃ V : Combinatorics.Subspace (Fin m) (Fin (k + 1)) (Fin n),
      (A.dens : ℝ) ≤ (Subspace.relativeDensity V A : ℝ) := by
  let e := (Equiv.sumComm _ _).trans (Subspace.cutEquiv (Nat.add_sub_of_le hmn))
  obtain ⟨y, -, hy⟩ := exists_le_of_le_expect
    (f := fun y ↦ ((fiber (Subspace.splitWords e A) y).dens : ℝ)) univ_nonempty
    (by rw [average_density_fiber, Subspace.dens_splitWords])
  refine ⟨prefixCoordinateSubspace hmn y, hy.trans_eq ?_⟩
  congr 2
  ext x
  simp [e, ← Function.comp_assoc, Sum.elim_swap]

/-- One stage of the schedule: a subspace of dimension `d j` and relative density at least
`δ + j * (γ / 2)` gives a line or a subspace of dimension `d (j + 1)` and relative density at
least `δ + (j + 1) * (γ / 2)`, where `γ` is the increment at density `δ`. -/
lemma density_increment_chain_step {k R n j : ℕ} (hk : 2 ≤ k) {F : ℝ → ℕ}
    (hF : IsDHJBound k F) {δ : ℝ} (hδ : 0 < δ)
    {d : ℕ → ℕ} (hd : ∀ t, t ≤ R → 1 ≤ d t)
    (hstep : ∀ t, t < R → incrementBound k F (d (t + 1)) δ ≤ d t)
    (hj : j < R) {A : Finset (Fin n → Fin (k + 1))}
    {V : Combinatorics.Subspace (Fin (d j)) (Fin (k + 1)) (Fin n)}
    (hV : δ + (j : ℝ) * (Parameters.γ k (F (δ / 4)) δ / 2) ≤
      (Subspace.relativeDensity V A : ℝ)) :
    (∃ l : Combinatorics.Line (Fin (k + 1)) (Fin n), ∀ a, l a ∈ A) ∨
      ∃ W : Combinatorics.Subspace (Fin (d (j + 1))) (Fin (k + 1)) (Fin n),
        δ + ((j + 1 : ℕ) : ℝ) * (Parameters.γ k (F (δ / 4)) δ / 2) ≤
          (Subspace.relativeDensity W A : ℝ) := by
  have hγ := Parameters.γ_pos hk (F (δ / 4)) hδ
  have hδρ : δ ≤ δ + (j : ℝ) * (Parameters.γ k (F (δ / 4)) δ / 2) :=
    le_add_of_nonneg_right (by positivity)
  obtain ⟨l, hl⟩ | ⟨U, hU⟩ := density_increment hk hF
    (hd (j + 1) (Nat.succ_le_of_lt hj)) hδ hδρ
    (hV.trans (by exact_mod_cast dens_le_one (s := pullback V A))) (hstep j hj)
    (A := pullback V A) (by simpa [Subspace.relativeDensity, pullback] using hV)
  · left
    use Subspace.mapLine V l
    intro a
    simpa [Subspace.mapLine_apply, pullback] using hl a
  · right
    use Subspace.compose V U
    rw [Subspace.relativeDensity_compose]
    push_cast
    linarith

/-- Iterating the one-step lemma along the schedule either finds a line or reaches the last
scheduled subspace with the accumulated density lower bound. -/
lemma line_or_density_increment_chain {k R n : ℕ} (hk : 2 ≤ k) {F : ℝ → ℕ}
    (hF : IsDHJBound k F) {δ : ℝ} (hδ : 0 < δ)
    {d : ℕ → ℕ} (hd : ∀ j, j ≤ R → 1 ≤ d j)
    (hstep : ∀ j, j < R → incrementBound k F (d (j + 1)) δ ≤ d j)
    {A : Finset (Fin n → Fin (k + 1))}
    {V₀ : Combinatorics.Subspace (Fin (d 0)) (Fin (k + 1)) (Fin n)}
    (hV₀ : δ ≤ (Subspace.relativeDensity V₀ A : ℝ)) :
    (∃ l : Combinatorics.Line (Fin (k + 1)) (Fin n), ∀ a, l a ∈ A) ∨
      ∃ V : Combinatorics.Subspace (Fin (d R)) (Fin (k + 1)) (Fin n),
        δ + (R : ℝ) * (Parameters.γ k (F (δ / 4)) δ / 2) ≤
          (Subspace.relativeDensity V A : ℝ) := by
  suffices ∀ j, j ≤ R →
      (∃ l : Combinatorics.Line (Fin (k + 1)) (Fin n), ∀ a, l a ∈ A) ∨
        ∃ V : Combinatorics.Subspace (Fin (d j)) (Fin (k + 1)) (Fin n),
          δ + (j : ℝ) * (Parameters.γ k (F (δ / 4)) δ / 2) ≤
            (Subspace.relativeDensity V A : ℝ) by
    exact this R le_rfl
  intro j hj
  induction j with
  | zero =>
      right
      exact ⟨V₀, by simpa using hV₀⟩
  | succ j ih =>
      obtain hline | ⟨V, hV⟩ := ih (Nat.le_of_succ_le hj)
      · left
        exact hline
      · exact density_increment_chain_step hk hF hδ hd hstep (Nat.lt_of_succ_le hj) hV

/-- Along a schedule of dimensions, a family of density at least `δ` contains a line or
`δ + R * (γ / 2) ≤ 1`, where `γ` is the increment at density `δ`.

Each increment is applied to the pullback of the family to the current subspace, and the subspaces
are composed. A line in a parameter cube gives a line of the family. Otherwise the relative
density rises by at least `γ / 2` per stage, and it is at most one. -/
lemma line_or_iterated_density_le_one {k R n : ℕ} (hk : 2 ≤ k) {F : ℝ → ℕ}
    (hF : IsDHJBound k F) {δ : ℝ} (hδ : 0 < δ) {d : ℕ → ℕ}
    (hd : ∀ j, j ≤ R → 1 ≤ d j)
    (hstep : ∀ j, j < R → incrementBound k F (d (j + 1)) δ ≤ d j)
    (hn : d 0 ≤ n) {A : Finset (Fin n → Fin (k + 1))} (hA : δ ≤ (A.dens : ℝ)) :
    (∃ l : Combinatorics.Line (Fin (k + 1)) (Fin n), ∀ a, l a ∈ A) ∨
      δ + (R : ℝ) * (Parameters.γ k (F (δ / 4)) δ / 2) ≤ 1 := by
  obtain ⟨V₀, hV₀⟩ := exists_density_preserving_subspace_of_le hn A
  obtain hline | ⟨V, hV⟩ := line_or_density_increment_chain hk hF hδ hd hstep (hA.trans hV₀)
  · left
    exact hline
  · right
    exact hV.trans (mod_cast dens_le_one (s := pullback V A))

/-- Every iterate of `max 1 ∘ f` from `1` is at least one. -/
lemma one_le_iterate_max_one (f : ℕ → ℕ) (t : ℕ) : 1 ≤ (fun d ↦ max 1 (f d))^[t] 1 := by
  cases t with
  | zero => rfl
  | succ t =>
    rw [Function.iterate_succ_apply']
    exact le_max_left _ _

/-- Along the backward schedule `j ↦ (max 1 ∘ f)^[R - j] 1`, each dimension bounds `f` of the
next. -/
lemma le_iterate_max_one_sub (f : ℕ → ℕ) {R j : ℕ} (hj : j < R) :
    f ((fun d ↦ max 1 (f d))^[R - (j + 1)] 1) ≤ (fun d ↦ max 1 (f d))^[R - j] 1 := by
  rw [(by omega : R - j = R - (j + 1) + 1), Function.iterate_succ_apply']
  exact le_max_right _ _

/-- The density Hales--Jewett bound for `k + 1` letters obtained from a bound `F` for `k` letters:
one density increment for each of the `⌈2 / γ⌉ + 1` stages, with the dimensions chosen backwards
from dimension one. -/
noncomputable def stepBound (k : ℕ) (F : ℝ → ℕ) (δ : ℝ) : ℕ :=
  (fun d ↦ max 1 (incrementBound k F d δ))^[⌈2 / Parameters.γ k (F (δ / 4)) δ⌉₊ + 1] 1

/-- A bound for `k` letters gives the bound `stepBound k F` for `k + 1` letters: run the density
increment along the backward schedule of dimensions until the density would exceed one. -/
lemma IsDHJBound.step {k : ℕ} (hk : 2 ≤ k) {F : ℝ → ℕ} (hF : IsDHJBound k F) :
    IsDHJBound (k + 1) (stepBound k F) := by
  intro δ hδ n hn A hA
  let R := ⌈2 / Parameters.γ k (F (δ / 4)) δ⌉₊ + 1
  refine (line_or_iterated_density_le_one hk hF hδ (R := R)
    (d := fun j ↦ (fun d ↦ max 1 (incrementBound k F d δ))^[R - j] 1)
    (fun _ _ ↦ one_le_iterate_max_one _ _)
    (fun _ ↦ le_iterate_max_one_sub (fun d ↦ incrementBound k F d δ)) hn
    (Subspace.density_le_of_card_le (Nat.zero_lt_succ k) (mod_cast hA))).resolve_right ?_
  intro h
  have hγ := Parameters.γ_pos hk (F (δ / 4)) hδ
  have hceil := (div_le_iff₀ hγ).1 (Nat.le_ceil (2 / Parameters.γ k (F (δ / 4)) δ))
  simp only [R, Nat.cast_add_one] at h
  nlinarith

end DensityHalesJewett

end Part16_Induction

/- ===== Part 17: DensityHalesJewett/Ackermann.lean (Gabriel Dahia, Apache-2.0) ===== -/

section Part17_Ackermann

/-
Copyright (c) 2026 Gabriel Dahia. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Gabriel Dahia
-/

/-
# Density Hales--Jewett with the Ackermann function as the bound

Density Hales--Jewett holds for `k ≥ 2` letters in every dimension at least
`ack (4 * k) (k + ⌈1 / δ⌉₊)`: this is `DensityHalesJewett.isDHJBound_ack`. The proof is the
induction on `k`, with `isDHJBound_two` as the base case and `IsDHJBound.step` as the step,
together with a bound for the dimensions that the step produces.

Shelah's bound for the Hales--Jewett numbers is below `ack 5`, by
`Combinatorics.Line.shelahBound_lt_ack`. Sums, products and powers are also below `ack 5`, so for
`M ≥ 5` an expression built from them is a fixed number of applications of `ack M` above its
arguments: `AckBounded M s c x` says that `x ≤ (ack M)^[c] s`. Iterating such an expression `t`
times is below `ack (M + 1)` at a multiple of `t`, by `iterate_le_ack`.

The Graham--Rothschild bound iterates Shelah's bound, so it is a fixed number of applications of
`ack 6` above its parameters. Passing from `k` to `k + 1` letters iterates the bound `F` for `k`
letters three times, one inside the other: in `Subspace.densityBound`, in
`IsInsensitive.intersectionTilingBound` and in `stepBound`. A fourth level turns the result into a
single application of `ack`, so the bound for `k + 2` letters is below `ack (4 * k + 5)`. The
levels are not optimized.

## Main results

* `DensityHalesJewett.isDHJBound_ack`: density Hales--Jewett for `k ≥ 2` letters in every
  dimension at least `ack (4 * k) (k + ⌈1 / δ⌉₊)`.
* `DensityHalesJewett.exists_isDHJDimension_ackBounded`: for `k + 2` letters, a dimension one
  application of `ack (4 * k + 5)` above a bound for `1 / δ`. The thresholds of Szemerédi's and
  Varnavides' theorems are bounded from this form.
-/

open Combinatorics Finset

namespace DensityHalesJewett

/- ### Elementary functions and the Ackermann function -/

private lemma add_le_ack (a b : ℕ) : a + b ≤ ack 2 (max a b) := by
  rw [ack_two]
  omega

private lemma sq_add_three_le (m : ℕ) : m * m + 3 ≤ 2 ^ (m + 3) := by
  induction m with
  | zero => norm_num
  | succ m ih =>
    rw [pow_succ]
    nlinarith

private lemma mul_le_ack (a b : ℕ) : a * b ≤ ack 3 (max a b) := by
  rw [ack_three]
  have h := sq_add_three_le (max a b)
  have h' : a * b ≤ max a b * max a b := Nat.mul_le_mul (le_max_left _ _) (le_max_right _ _)
  omega

private lemma two_pow_le_ack (x : ℕ) : 2 ^ x ≤ ack 3 x := by
  rw [ack_three, pow_add]
  have : 1 ≤ 2 ^ x := Nat.one_le_two_pow
  omega

private lemma pow_le_ack (a b : ℕ) : a ^ b ≤ ack 5 (max a b) :=
  calc a ^ b ≤ (2 ^ a) ^ b := Nat.pow_le_pow_left (Nat.lt_two_pow_self).le b
    _ = 2 ^ (a * b) := (pow_mul 2 a b).symm
    _ ≤ ack 3 (a * b) := two_pow_le_ack _
    _ ≤ ack 3 (ack 3 (max a b)) := ack_mono_right _ (mul_le_ack a b)
    _ ≤ ack 5 (max a b) := (ack_ack_lt_ack_max_add_two 3 3 _).le

private lemma ack_four_one : ack 4 1 = 65533 := by
  have h1 : ack 4 1 = ack 3 (ack 4 0) := ack_succ_succ 3 0
  have h2 : ack 4 0 = ack 3 1 := ack_succ_zero 3
  rw [h1, h2, ack_three, ack_three]
  norm_num

private lemma add_le_ack_four {c s : ℕ} (hc : c ≤ 65532) (hs : 1 ≤ s) : c + s ≤ ack 4 s := by
  obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le' hs
  have h := (ack_strictMono_right 4).add_le_nat t 1
  rw [ack_four_one] at h
  omega

private lemma ack_add_le {M c s : ℕ} (hM : 2 ≤ M) (hc : c ≤ 65532) (hs : 1 ≤ s) :
    ack (M + 1) (c + s) ≤ ack (M + 3) s :=
  calc ack (M + 1) (c + s) ≤ ack (M + 1) (ack (M + 2) s) :=
        ack_mono_right _ ((add_le_ack_four hc hs).trans (ack_mono_left s (by omega)))
    _ = ack (M + 2) (s + 1) := (ack_succ_succ (M + 1) s).symm
    _ ≤ ack (M + 3) s := ack_succ_right_le_ack_succ_left (M + 2) s

private lemma ack_ack_add_le {M c s : ℕ} (hM : 2 ≤ M) (hc : c ≤ 65532) (hs : 1 ≤ s) :
    ack (M + 3) (ack (M + 1) (c + s)) ≤ ack (M + 4) s := by
  obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le' hs
  calc ack (M + 3) (ack (M + 1) (c + (t + 1))) ≤ ack (M + 3) (ack (M + 3) (t + 1)) :=
        ack_mono_right _ (ack_add_le hM hc hs)
    _ ≤ ack (M + 3) (ack (M + 4) t) :=
        ack_mono_right _ (ack_succ_right_le_ack_succ_left (M + 3) t)
    _ = ack (M + 4) (t + 1) := (ack_succ_succ (M + 3) t).symm

private lemma le_iterate_ack (M c s : ℕ) : s ≤ (ack M)^[c] s := by
  induction c with
  | zero => rfl
  | succ c ih =>
    rw [Function.iterate_succ_apply']
    exact ih.trans (lt_ack_right _ _).le

private lemma iterate_ack_le (M t x : ℕ) : (ack M)^[t] x ≤ ack (M + 1) (t + x) := by
  induction t with
  | zero => simpa using (lt_ack_right _ _).le
  | succ t ih =>
    rw [Function.iterate_succ_apply', (by omega : t + 1 + x = t + x + 1), ack_succ_succ]
    exact ack_mono_right _ ih

private lemma iterate_add_le {f : ℕ → ℕ} (hf : StrictMono f) (t y q : ℕ) :
    f^[t] y + q ≤ f^[t] (y + q) := by
  induction t generalizing y with
  | zero => rfl
  | succ t ih =>
    rw [Function.iterate_succ_apply, Function.iterate_succ_apply]
    refine (ih (f y)).trans ((hf.iterate t).monotone ?_)
    simpa [add_comm] using hf.add_le_nat q y

/-- `x` is at most `c` applications of `ack M` above `s`. -/
def AckBounded (M s c x : ℕ) : Prop := x ≤ (ack M)^[c] s

namespace AckBounded

variable {M M' s s' c c' x y g : ℕ}

lemma of_le (h : x ≤ s) : AckBounded M s 0 x := h

lemma num (hM : 5 ≤ M) (x : ℕ) (h : x ≤ 65533 := by norm_num) : AckBounded M s 1 x := by
  change x ≤ ack M s
  exact (h.trans_eq ack_four_one.symm).trans
    ((ack_succ_zero 4).symm.le.trans (ack_le_ack hM (Nat.zero_le s)))

lemma mono (h : AckBounded M s c x) (hc : c ≤ c') : AckBounded M s c' x := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hc
  rw [AckBounded, add_comm, Function.iterate_add_apply]
  exact h.trans (le_iterate_ack M d _)

lemma le (h : AckBounded M s c y) (hxy : x ≤ y) : AckBounded M s c x := hxy.trans h

lemma size (h : AckBounded M s c x) (hs : s ≤ s') : AckBounded M s' c x :=
  h.trans ((ack_mono_right M).iterate c hs)

lemma lift (h : AckBounded M s c x) (hM : M ≤ M') : AckBounded M' s c x :=
  h.trans (Monotone.iterate_le_of_le (ack_mono_right M) (fun y ↦ ack_mono_left y hM) c s)

lemma join (hx : AckBounded M s c x) (hy : AckBounded M s c' y) :
    AckBounded M s (max c c') (max x y) :=
  max_le (hx.mono (le_max_left _ _)) (hy.mono (le_max_right _ _))

lemma comp (hx : AckBounded M s c x) (hg : g ≤ M) (hy : y ≤ ack g x) :
    AckBounded M s (c + 1) y := by
  rw [AckBounded, Function.iterate_succ_apply']
  exact hy.trans (ack_le_ack hg hx)

lemma trans (hx : AckBounded M s c x) (hy : AckBounded M x c' y) :
    AckBounded M s (c' + c) y := by
  rw [AckBounded, Function.iterate_add_apply]
  exact le_trans hy ((ack_mono_right M).iterate c' hx)

lemma add (hx : AckBounded M s c x) (hM : 5 ≤ M) (hy : AckBounded M s c' y) :
    AckBounded M s (max c c' + 1) (x + y) :=
  (hx.join hy).comp (by omega) (add_le_ack x y)

lemma mul (hx : AckBounded M s c x) (hM : 5 ≤ M) (hy : AckBounded M s c' y) :
    AckBounded M s (max c c' + 1) (x * y) :=
  (hx.join hy).comp (by omega) (mul_le_ack x y)

lemma pow (hx : AckBounded M s c x) (hM : 5 ≤ M) (hy : AckBounded M s c' y) :
    AckBounded M s (max c c' + 1) (x ^ y) :=
  (hx.join hy).comp hM (pow_le_ack x y)

/-- A bounded number of applications of `ack M` is below `ack (M + 3)`. -/
lemma le_ack (h : AckBounded M s c x) (hM : 2 ≤ M) (hc : c ≤ 65532) (hs : 1 ≤ s) :
    x ≤ ack (M + 3) s :=
  (le_trans h (iterate_ack_le M c s)).trans (ack_add_le hM hc hs)

end AckBounded

open AckBounded

/-- Iterating a function that is `c` applications of `ack M` above its argument. -/
private lemma iterate_le_ack {f : ℕ → ℕ} {M σ c : ℕ} (hf : ∀ x, AckBounded M (max σ x) c (f x))
    (t x₀ : ℕ) : f^[t] x₀ ≤ ack (M + 1) (c * t + max σ x₀) := by
  refine le_trans ?_ (iterate_ack_le M _ _)
  induction t with
  | zero => exact le_max_right σ x₀
  | succ t ih =>
    rw [Function.iterate_succ_apply', Nat.mul_succ, add_comm (c * t) c,
      Function.iterate_add_apply]
    exact le_trans (hf _) ((ack_mono_right M).iterate c
      (max_le ((le_max_left σ x₀).trans (le_iterate_ack M _ _)) ih))

/- ### The Graham--Rothschild bound -/

private lemma ackBounded_translatedCubeBound {s c n : ℕ} (hc : c ≤ s) (hn : n ≤ s) :
    AckBounded 5 s 7 (FiniteUnions.translatedCubeBound c n) := by
  have h1 : AckBounded 5 s _ (n + 1) := (of_le hn).add le_rfl (num le_rfl 1)
  have h2 : AckBounded 5 s _ (2 * 2 ^ (n + 1) + c) :=
    ((num le_rfl 2).mul le_rfl ((num le_rfl 2).pow le_rfl h1)).add le_rfl (of_le hc)
  exact ((h2.comp le_rfl (Line.shelahBound_lt_ack _ _).le).mul le_rfl h1).mono (by grind)

private lemma minCanonicalBound_eq (c t : ℕ) :
    FiniteUnions.minCanonicalBound c t = (FiniteUnions.translatedCubeBound c)^[t] 0 := by
  induction t with
  | zero => rfl
  | succ t ih => rw [FiniteUnions.minCanonicalBound, ih, Function.iterate_succ_apply']

private lemma minCanonicalBound_le {s c : ℕ} (hc : c ≤ s) (t : ℕ) :
    FiniteUnions.minCanonicalBound c t ≤ ack 6 (7 * t + s) := by
  rw [minCanonicalBound_eq]
  simpa using iterate_le_ack (f := FiniteUnions.translatedCubeBound c) (σ := s)
    (fun x ↦ ackBounded_translatedCubeBound (hc.trans (le_max_left _ _)) (le_max_right _ _)) t 0

private lemma ackBounded_monochromaticUnionsBound {s c m : ℕ} (hc : c ≤ s) (hm : m ≤ s) :
    AckBounded 6 s 5 (FiniteUnions.monochromaticUnionsBound c m) := by
  obtain _ | m := m
  · exact of_le (Nat.zero_le s) |>.mono (Nat.zero_le 5)
  have h6 : 5 ≤ 6 := by norm_num
  have ht : AckBounded 6 s _ (7 * (m * c + 1) + s) :=
    ((num h6 7).mul h6 (((of_le ((Nat.le_succ m).trans hm)).mul h6 (of_le hc)).add h6
      (num h6 1))).add h6 (of_le le_rfl)
  exact (ht.comp le_rfl (minCanonicalBound_le hc _)).mono (by grind)

/-- One step of the recursion `Canonization.bound`. -/
private lemma ackBounded_canonizationStep {σ k c p : ℕ} (hk : k + 1 ≤ σ) (hc : c ≤ σ)
    (hp : p ≤ σ) (B s : ℕ) :
    AckBounded 5 (max σ (max B s)) 7 (B + Line.shelahBound k (c ^ (k + 1) ^ (p + B + s))) := by
  have hσ : σ ≤ max σ (max B s) := le_max_left _ _
  have hB : AckBounded 5 (max σ (max B s)) 0 B := of_le ((le_max_left _ _).trans (le_max_right _ _))
  have harg : AckBounded 5 (max σ (max B s)) _ (2 * k + c ^ (k + 1) ^ (p + B + s)) :=
    ((num le_rfl 2).mul le_rfl (of_le ((Nat.le_succ k).trans (hk.trans hσ)))).add le_rfl
      ((of_le (hc.trans hσ)).pow le_rfl ((of_le (hk.trans hσ)).pow le_rfl
        (((of_le (hp.trans hσ)).add le_rfl hB).add le_rfl
          (of_le ((le_max_right _ _).trans (le_max_right _ _))))))
  exact (hB.add le_rfl (harg.comp le_rfl (Line.shelahBound_lt_ack _ _).le)).mono (by grind)

private lemma canonizationBound_le_iterate {σ k c p : ℕ} (hk : k + 1 ≤ σ) (hc : c ≤ σ)
    (hp : p ≤ σ) (ℓ s : ℕ) : Canonization.bound k c ℓ p s ≤ (ack 5)^[7 * ℓ] (σ + s + ℓ) := by
  induction ℓ generalizing s with
  | zero => simp [Canonization.bound]
  | succ ℓ ih =>
    rw [Canonization.bound, Nat.mul_succ, add_comm (7 * ℓ) 7, Function.iterate_add_apply,
      (by omega : σ + s + (ℓ + 1) = σ + (s + 1) + ℓ)]
    refine le_trans (ackBounded_canonizationStep hk hc hp _ s)
      ((ack_mono_right 5).iterate 7 (max_le ?_ (max_le (ih _) ?_)))
    · exact (by omega : σ ≤ σ + (s + 1) + ℓ).trans (le_iterate_ack _ _ _)
    · exact (by omega : s ≤ σ + (s + 1) + ℓ).trans (le_iterate_ack _ _ _)

private lemma canonizationBound_le {σ k c p : ℕ} (hk : k + 1 ≤ σ) (hc : c ≤ σ) (hp : p ≤ σ)
    (ℓ s : ℕ) : Canonization.bound k c ℓ p s ≤ ack 6 (8 * ℓ + σ + s) :=
  (canonizationBound_le_iterate hk hc hp ℓ s).trans
    ((iterate_ack_le 5 _ _).trans (ack_mono_right 6 (by omega)))

/-- The Graham--Rothschild bound is eight applications of `ack 6` above its parameters. -/
private lemma ackBounded_grahamRothschildBound {s k r m : ℕ} (hk : k + 1 ≤ s) (hr : r ≤ s)
    (hm : m ≤ s) : AckBounded 6 s 8 (GrahamRothschild.bound k r m) := by
  have h6 : 5 ≤ 6 := by norm_num
  have harg : AckBounded 6 s _ (8 * FiniteUnions.monochromaticUnionsBound r m + s) :=
    ((num h6 8).mul h6 (ackBounded_monochromaticUnionsBound hr hm)).add h6 (of_le le_rfl)
  exact (harg.comp le_rfl (canonizationBound_le hk hr (Nat.zero_le _) _ 0)).mono (by grind)

/- ### Natural bounds for the reciprocals of the real parameters -/

section Reciprocals

variable {k N n : ℕ} {δ : ℝ}

private lemma one_div_mul_le {a b A B : ℝ} (ha : 0 < a) (hb : 0 < b) (hA : 1 / a ≤ A)
    (hB : 1 / b ≤ B) : 1 / (a * b) ≤ A * B := by
  rw [← one_div_mul_one_div]
  exact mul_le_mul hA hB (by positivity) ((by positivity : (0 : ℝ) ≤ 1 / a).trans hA)

private lemma one_div_div_le {a c A : ℝ} (hc : 0 ≤ c) (hA : 1 / a ≤ A) :
    1 / (a / c) ≤ c * A := by
  rw [one_div_div, div_eq_mul_one_div]
  exact mul_le_mul_of_nonneg_left hA hc

private lemma one_div_sq_le {a A : ℝ} (ha : 0 < a) (hA : 1 / a ≤ A) : 1 / a ^ 2 ≤ A ^ 2 := by
  rw [← one_div_pow]
  exact pow_le_pow_left₀ (by positivity) hA 2

private lemma one_div_min_le {a b E : ℝ} (ha : 1 / a ≤ E) (hb : 1 / b ≤ E) : 1 / min a b ≤ E := by
  rcases min_choice a b with h | h <;> rw [h] <;> assumption

private lemma floor_div_le {a E : ℕ} {ε : ℝ} (hE : 1 / ε ≤ E) : ⌊(a : ℝ) / ε⌋₊ ≤ a * E := by
  refine Nat.floor_le_of_le ?_
  rw [div_eq_mul_one_div, Nat.cast_mul]
  exact mul_le_mul_of_nonneg_left hE (Nat.cast_nonneg _)

lemma one_div_half_le (hn : 1 / δ ≤ n) : 1 / (δ / 2) ≤ ((2 * n : ℕ) : ℝ) := by
  exact_mod_cast one_div_div_le zero_le_two hn

private lemma one_div_quarter_le (hn : 1 / δ ≤ n) : 1 / (δ / 4) ≤ ((4 * n : ℕ) : ℝ) := by
  exact_mod_cast one_div_div_le zero_le_four hn

/-- `variableCutFibersBound` in terms of a natural bound for `1 / ε`. -/
private lemma variableCutFibersBound_le {a d E : ℕ} {ε : ℝ} (hE : 1 / ε ≤ E) :
    Subspace.variableCutFibersBound a d ε ≤ d * (a ^ d * E + 1 + 1) + 1 := by
  have h : ⌊(a : ℝ) ^ d / ε⌋₊ ≤ a ^ d * E := by exact_mod_cast floor_div_le (a := a ^ d) hE
  unfold Subspace.variableCutFibersBound
  gcongr

/-- A natural bound for `1 / θ`. -/
private def invθBound (k N n : ℕ) : ℕ := 4 * n * (k + 1) ^ (N + 1)

/-- A natural bound for `1 / η`. -/
private def invηBound (k N n : ℕ) : ℕ := 48 * n * invθBound k N n + 4 * invθBound k N n + 6 * n

/-- A natural bound for `1 / γ`. -/
private def invγBound (k N n : ℕ) : ℕ :=
  k * n * invηBound k N n ^ 2 + 2 * invηBound k N n ^ 2 + invηBound k N n

private lemma one_div_θ_le (hδ : 0 < δ) (hn : 1 / δ ≤ n) :
    1 / Parameters.θ k N δ ≤ invθBound k N n := by
  have hden : (((k + 1) ^ (N + 1) - k ^ (N + 1) : ℕ) : ℝ) ≤ (k + 1) ^ (N + 1) := by
    exact_mod_cast Nat.sub_le _ _
  have hnδ : 1 ≤ n * δ := by rwa [div_le_iff₀ hδ] at hn
  rw [Parameters.θ, one_div_div, invθBound, div_div_eq_mul_div, div_le_iff₀ hδ]
  push_cast
  nlinarith [mul_le_mul_of_nonneg_left hnδ (by positivity : (0 : ℝ) ≤ 4 * (k + 1) ^ (N + 1))]

private lemma max_max_le_add_add {x y z : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (hz : 0 ≤ z) :
    max x (max y z) ≤ x + y + z := by
  refine max_le ?_ (max_le ?_ ?_) <;> linarith

private lemma one_div_η_le (hδ : 0 < δ) (hn : 1 / δ ≤ n) :
    1 / Parameters.η k N δ ≤ invηBound k N n := by
  have hθ := one_div_θ_le (k := k) (N := N) hδ hn
  calc 1 / Parameters.η k N δ
      ≤ max (48 * ((n : ℝ) * invθBound k N n)) (max (4 * (invθBound k N n : ℝ)) (6 * n)) :=
        one_div_min_le (le_max_of_le_left (one_div_div_le (by norm_num)
          (one_div_mul_le hδ (Parameters.θ_pos k N hδ) hn hθ)))
          (one_div_min_le (le_max_of_le_right (le_max_of_le_left (one_div_div_le (by norm_num) hθ)))
            (le_max_of_le_right (le_max_of_le_right (one_div_div_le (by norm_num) hn))))
    _ ≤ 48 * ((n : ℝ) * invθBound k N n) + 4 * (invθBound k N n : ℝ) + 6 * n :=
        max_max_le_add_add (by positivity) (by positivity) (by positivity)
    _ = invηBound k N n := by
        unfold invηBound
        push_cast
        ring

private lemma one_div_γ_le (hδ : 0 < δ) (hn : 1 / δ ≤ n) :
    1 / Parameters.γ k N δ ≤ invγBound k N n := by
  have hη := one_div_η_le (k := k) (N := N) hδ hn
  have hη₀ := Parameters.η_pos k N hδ
  calc 1 / Parameters.γ k N δ
      ≤ max ((k : ℝ) * (n * (invηBound k N n : ℝ) ^ 2))
          (max (2 * (invηBound k N n : ℝ) ^ 2) (1 / 3 * invηBound k N n)) :=
        one_div_min_le (le_max_of_le_left (one_div_div_le k.cast_nonneg
          (one_div_mul_le hδ (by positivity) hn (one_div_sq_le hη₀ hη))))
          (one_div_min_le (le_max_of_le_right (le_max_of_le_left
            (one_div_div_le zero_le_two (one_div_sq_le hη₀ hη))))
            (le_max_of_le_right (le_max_of_le_right
              (one_div_mul_le (by norm_num) hη₀ (le_refl (1 / 3 : ℝ)) hη))))
    _ ≤ (k : ℝ) * (n * (invηBound k N n : ℝ) ^ 2) + 2 * (invηBound k N n : ℝ) ^ 2 +
          1 / 3 * invηBound k N n :=
        max_max_le_add_add (by positivity) (by positivity) (by positivity)
    _ ≤ invγBound k N n := by
        unfold invγBound
        push_cast
        linarith [(by positivity : (0 : ℝ) ≤ invηBound k N n)]

/-- The nested density of the recursion `Subspace.densityBound`. -/
private lemma one_div_nested_le {q : ℕ} (hδ : 0 < δ) (hn : 1 / δ ≤ n) (hq : 1 ≤ q) :
    0 < δ / (2 * (((k + 1) ^ q - k ^ q : ℕ) : ℝ)) ∧
      1 / (δ / (2 * (((k + 1) ^ q - k ^ q : ℕ) : ℝ))) ≤ ((2 * (k + 1) ^ q * n : ℕ) : ℝ) := by
  have hD : 0 < (k + 1) ^ q - k ^ q :=
    Nat.sub_pos_of_lt (Nat.pow_lt_pow_left k.lt_succ_self (by omega))
  refine ⟨div_pos hδ (mul_pos two_pos (Nat.cast_pos.2 hD)),
    (one_div_div_le (by positivity) hn).trans ?_⟩
  push_cast
  gcongr
  exact_mod_cast Nat.sub_le _ _

end Reciprocals

/- ### The density increment -/

/-- `F` is below level `L` of the Ackermann function at `max (k + 2) n`, for every natural `n`
that bounds the reciprocal of the density. -/
private def AtLevel (k L : ℕ) (F : ℝ → ℕ) : Prop :=
  ∀ δ : ℝ, 0 < δ → ∀ n : ℕ, 1 / δ ≤ n → F δ ≤ ack L (max (k + 2) n)

section Density

variable {k L M s σ n : ℕ} {F : ℝ → ℕ} {δ : ℝ}

private lemma AtLevel.ackBounded_half (hF : AtLevel k L F) (hM : 5 ≤ M) (hLM : L ≤ M)
    (hk : k + 2 ≤ s) (hn : n ≤ s) (hδ : 0 < δ) (hnδ : 1 / δ ≤ n) :
    AckBounded M s 3 (F (δ / 2)) :=
  (((of_le hk).join ((num hM 2).mul hM (of_le hn))).comp hLM
    (hF _ (by positivity) _ (one_div_half_le hnδ))).mono (by grind)

private lemma AtLevel.ackBounded_quarter (hF : AtLevel k L F) (hM : 5 ≤ M) (hLM : L ≤ M)
    (hk : k + 2 ≤ s) (hn : n ≤ s) (hδ : 0 < δ) (hnδ : 1 / δ ≤ n) :
    AckBounded M s 3 (F (δ / 4)) :=
  (((of_le hk).join ((num hM 4).mul hM (of_le hn))).comp hLM
    (hF _ (by positivity) _ (one_div_quarter_le hnδ))).mono (by grind)

/-- One step of the recursion `Subspace.densityBound`. -/
private lemma ackBounded_densityBound_step (hF : AtLevel k L F) (hL : 5 ≤ L) (hk : k + 2 ≤ σ)
    (hδ : 0 < δ) (hnδ : 1 / δ ≤ n) : AckBounded L (max σ n) 7
      (max σ (2 * (k + 1) ^ max 1 (F (δ / 2)) * n) + max 1 (F (δ / 2))) := by
  have hσ : σ ≤ max σ n := le_max_left _ _
  have hq : AckBounded L (max σ n) _ (max 1 (F (δ / 2))) :=
    (num hL 1).join (hF.ackBounded_half hL le_rfl (hk.trans hσ) (le_max_right _ _) hδ hnδ)
  exact (((of_le hσ).join (((num hL 2).mul hL
    ((of_le ((by omega : k + 1 ≤ σ).trans hσ)).pow hL hq)).mul hL
      (of_le (le_max_right _ _)))).add hL hq).mono (by grind)

private lemma densityBound_succ_le (hF : AtLevel k L F) (hL : 5 ≤ L) (hk : k + 2 ≤ σ) (m : ℕ)
    (hδ : 0 < δ) (hnδ : 1 / δ ≤ n) :
    Subspace.densityBound k F (m + 1) δ ≤ (ack L)^[7 * m + 1] (max σ n) := by
  induction m generalizing δ n with
  | zero => exact (hF δ hδ n hnδ).trans (ack_mono_right L (max_le_max_right n hk))
  | succ m ih =>
    rw [Subspace.densityBound_succ k F (by omega : 1 ≤ m + 1)]
    obtain ⟨hδ', hnδ'⟩ := one_div_nested_le (k := k) hδ hnδ (le_max_left 1 (F (δ / 2)))
    calc _ ≤ (ack L)^[7 * m + 1] (max σ (2 * (k + 1) ^ max 1 (F (δ / 2)) * n)) +
            max 1 (F (δ / 2)) :=
          Nat.add_le_add_right (ih hδ' hnδ') _
      _ ≤ (ack L)^[7 * m + 1]
            (max σ (2 * (k + 1) ^ max 1 (F (δ / 2)) * n) + max 1 (F (δ / 2))) :=
          iterate_add_le (ack_strictMono_right L) _ _ _
      _ ≤ (ack L)^[7 * m + 1] ((ack L)^[7] (max σ n)) :=
          (ack_mono_right L).iterate _ (ackBounded_densityBound_step hF hL hk hδ hnδ)
      _ = (ack L)^[7 * (m + 1) + 1] (max σ n) := by
          rw [← Function.iterate_add_apply]
          congr 1

private lemma densityBound_le (hF : AtLevel k L F) (hL : 5 ≤ L) (hk : k + 2 ≤ σ) (m : ℕ)
    (hδ : 0 < δ) (hnδ : 1 / δ ≤ n) :
    Subspace.densityBound k F m δ ≤ ack (L + 1) (7 * m + max σ n) := by
  cases m with
  | zero => exact Nat.zero_le _
  | succ m =>
    exact (densityBound_succ_le hF hL hk m hδ hnδ).trans
      ((iterate_ack_le L _ _).trans (ack_mono_right _ (by omega)))

private lemma ackBounded_restrictAlphabetBound (hF : AtLevel k L F) (hL : 5 ≤ L) (hk : k + 2 ≤ σ)
    (m : ℕ) (hδ : 0 < δ) (hnδ : 1 / δ ≤ n) :
    AckBounded (L + 1) (max σ (max m n)) 10 (Subspace.restrictAlphabetBound k F m δ) := by
  have hL' : 5 ≤ L + 1 := by omega
  have hσ : σ ≤ max σ (max m n) := le_max_left _ _
  have h2n : AckBounded (L + 1) (max σ (max m n)) _ (2 * n) :=
    (num hL' 2).mul hL' (of_le ((le_max_right _ _).trans (le_max_right _ _)))
  have hd : AckBounded (L + 1) (max σ (max m n)) _
      (max 1 (Subspace.densityBound k F m (δ / 2))) :=
    (num hL' 1).join ((((num hL' 7).mul hL'
      (of_le ((le_max_left _ _).trans (le_max_right _ _)))).add hL' ((of_le hσ).join h2n)).comp
        le_rfl
        (densityBound_le hF hL hk m (by positivity) (one_div_half_le hnδ)))
  exact ((((hd.mul hL' (((((of_le ((by omega : k + 1 ≤ σ).trans hσ)).pow hL' hd).mul hL'
    h2n).add hL' (num hL' 1)).add hL' (num hL' 1))).add hL' (num hL' 1))).le
      (variableCutFibersBound_le (one_div_half_le hnδ))).mono (by grind)

private lemma ackBounded_tilingBound (hF : AtLevel k L F) (hL : 5 ≤ L) (hk : k + 2 ≤ σ) (m : ℕ)
    {β : ℝ} {E : ℕ} (hβ : 0 < β) (hE : 1 / β ≤ E) :
    AckBounded (L + 1) (max σ (max m E)) 14 (IsInsensitive.tilingBound k F m β) := by
  have hL' : 5 ≤ L + 1 := by omega
  have hσ : σ ≤ max σ (max m E) := le_max_left _ _
  have hb : AckBounded (L + 1) (max σ (max m E)) _
      (max m (Subspace.restrictAlphabetBound k F m β)) :=
    (of_le ((le_max_left _ _).trans (le_max_right _ _))).join
      (ackBounded_restrictAlphabetBound hF hL hk m hβ hE)
  have hfloor : ⌊((k : ℝ) + 1) ^ max m (Subspace.restrictAlphabetBound k F m β) / β⌋₊ ≤
      (k + 1) ^ max m (Subspace.restrictAlphabetBound k F m β) * E := by
    exact_mod_cast floor_div_le (a := (k + 1) ^ max m (Subspace.restrictAlphabetBound k F m β)) hE
  exact ((((((of_le ((by omega : k + 1 ≤ σ).trans hσ)).pow hL' hb).mul hL'
    (of_le ((le_max_right _ _).trans (le_max_right _ _)))).add hL' (num hL' 1)).mul hL' hb).le
      (Nat.mul_le_mul_right _ (Nat.add_le_add_right hfloor 1))).mono (by grind)

private lemma intersectionTilingBound_succ_le (r m : ℕ) (β : ℝ) :
    IsInsensitive.intersectionTilingBound k F (r + 1) m β ≤
      (fun x ↦ max 1 (IsInsensitive.tilingBound k F x β))^[r + 1] m := by
  induction r generalizing m with
  | zero => exact le_max_right _ _
  | succ r ih =>
    rw [IsInsensitive.intersectionTilingBound, Function.iterate_succ_apply]
    exact ih _

private lemma intersectionTilingBound_le (hF : AtLevel k L F) (hL : 5 ≤ L) (hk : k + 2 ≤ σ)
    (r m : ℕ) {β : ℝ} {E : ℕ} (hβ : 0 < β) (hE : 1 / β ≤ E) :
    IsInsensitive.intersectionTilingBound k F r m β ≤
      ack (L + 2) (14 * r + max (max σ E) m) := by
  cases r with
  | zero => exact Nat.zero_le _
  | succ r =>
    exact (intersectionTilingBound_succ_le r m β).trans (iterate_le_ack (fun x ↦
      (((num (by omega) 1).join (ackBounded_tilingBound hF hL hk x hβ hE)).mono
        (by grind)).size (by omega)) (r + 1) m)

private lemma ackBounded_invηBound (hF : AtLevel k L F) (hM : 5 ≤ M) (hLM : L ≤ M) (hk : k + 2 ≤ s)
    (hn : n ≤ s) (hδ : 0 < δ) (hnδ : 1 / δ ≤ n) :
    AckBounded M s 9 (invηBound k (F (δ / 4)) n) := by
  have hθ : AckBounded M s _ (invθBound k (F (δ / 4)) n) :=
    ((num hM 4).mul hM (of_le hn)).mul hM ((of_le (by omega : k + 1 ≤ s)).pow hM
      ((hF.ackBounded_quarter hM hLM hk hn hδ hnδ).add hM (num hM 1)))
  exact (((((num hM 48).mul hM (of_le hn)).mul hM hθ).add hM ((num hM 4).mul hM hθ)).add hM
    ((num hM 6).mul hM (of_le hn))).mono (by grind)

private lemma ackBounded_invγBound (hF : AtLevel k L F) (hM : 5 ≤ M) (hLM : L ≤ M) (hk : k + 2 ≤ s)
    (hn : n ≤ s) (hδ : 0 < δ) (hnδ : 1 / δ ≤ n) :
    AckBounded M s 13 (invγBound k (F (δ / 4)) n) := by
  have hη := ackBounded_invηBound hF hM hLM hk hn hδ hnδ
  have hsq : AckBounded M s _ (invηBound k (F (δ / 4)) n ^ 2) := hη.pow hM (num hM 2)
  exact (((((of_le (by omega : k ≤ s)).mul hM (of_le hn)).mul hM hsq).add hM
    ((num hM 2).mul hM hsq)).add hM hη).mono (by grind)

private lemma ackBounded_workingDimension (hF : AtLevel k L F) (hL : 5 ≤ L) (hk2 : 2 ≤ k)
    (hk : k + 2 ≤ s) (d : ℕ) (hn : n ≤ s) (hδ : 0 < δ) (hnδ : 1 / δ ≤ n) :
    AckBounded (L + 2) (max s d) 17 (workingDimension k F d δ) := by
  have hM : 5 ≤ L + 2 := by omega
  have hs : s ≤ max s d := le_max_left _ _
  have hkS : AckBounded (L + 2) (max s d) 0 k := of_le (by omega)
  have hγ := Parameters.γ_pos hk2 (F (δ / 4)) hδ
  have hceil : ⌈(k : ℝ) / Parameters.η k (F (δ / 4)) δ⌉₊ ≤ k * invηBound k (F (δ / 4)) n := by
    rw [Nat.ceil_le, ← one_div_div]
    exact_mod_cast one_div_div_le k.cast_nonneg (one_div_η_le hδ hnδ)
  have hβ : 1 / (Parameters.γ k (F (δ / 4)) δ ^ 2 / (4 * (k : ℝ))) ≤
      ((4 * k * invγBound k (F (δ / 4)) n ^ 2 : ℕ) : ℝ) := by
    push_cast
    exact one_div_div_le (by positivity) (one_div_sq_le hγ (one_div_γ_le hδ hnδ))
  have harg : AckBounded (L + 2) (max s d) _
      (14 * k + max (max (max s d) (4 * k * invγBound k (F (δ / 4)) n ^ 2)) d) :=
    ((num hM 14).mul hM hkS).add hM (((of_le le_rfl).join (((num hM 4).mul hM hkS).mul hM
      ((ackBounded_invγBound hF hM (by omega) (hk.trans hs) (hn.trans hs) hδ hnδ).pow hM
        (num hM 2)))).join (of_le (le_max_right s d)))
  exact (((num hM 1).join ((hkS.mul hM (ackBounded_invηBound hF hM (by omega) (hk.trans hs)
    (hn.trans hs) hδ hnδ)).le hceil)).join (harg.comp le_rfl
      (intersectionTilingBound_le hF hL (hk.trans hs) k d (by positivity) hβ))).mono (by grind)

private lemma ackBounded_incrementBound (hF : AtLevel k L F) (hL : 5 ≤ L) (hk2 : 2 ≤ k)
    (hk : k + 2 ≤ s) (d : ℕ) (hn : n ≤ s) (hδ : 0 < δ) (hnδ : 1 / δ ≤ n) :
    AckBounded (L + 2) (max s d) 31 (incrementBound k F d δ) := by
  have hM : 5 ≤ L + 2 := by omega
  have hs : s ≤ max s d := le_max_left _ _
  have harg : AckBounded (L + 2) (max s d) _
      (max (k + 2) (max (workingDimension k F d δ) (F (δ / 4) + 1))) :=
    (of_le (hk.trans hs)).join ((ackBounded_workingDimension hF hL hk2 hk d hn hδ hnδ).join
      ((hF.ackBounded_quarter hM (by omega) (hk.trans hs) (hn.trans hs) hδ hnδ).add hM
        (num hM 1)))
  have hgr : AckBounded (L + 2) (max s d) _ (max 1 (GrahamRothschild.bound (k + 1) 2
      (max (workingDimension k F d δ) (F (δ / 4) + 1)))) :=
    (num hM 1).join (harg.trans ((ackBounded_grahamRothschildBound (le_max_left _ _)
      ((by omega : 2 ≤ k + 2).trans (le_max_left _ _)) (le_max_right _ _)).lift (by omega)))
  have hε : 1 / (Parameters.η k (F (δ / 4)) δ ^ 2 / 2) ≤
      ((2 * invηBound k (F (δ / 4)) n ^ 2 : ℕ) : ℝ) := by
    exact_mod_cast one_div_div_le zero_le_two
      (one_div_sq_le (Parameters.η_pos k (F (δ / 4)) hδ) (one_div_η_le hδ hnδ))
  have hE : AckBounded (L + 2) (max s d) _ (2 * invηBound k (F (δ / 4)) n ^ 2) :=
    (num hM 2).mul hM ((ackBounded_invηBound hF hM (by omega) (hk.trans hs) (hn.trans hs) hδ
      hnδ).pow hM (num hM 2))
  exact ((((hgr.mul hM (((((of_le (by omega : k + 1 ≤ max s d)).pow hM hgr).mul hM hE).add hM
    (num hM 1)).add hM (num hM 1))).add hM (num hM 1))).le
      (variableCutFibersBound_le hε)).mono (by grind)

/-- If the bound for `k` letters is at level `L`, the bound for `k + 1` letters is at level
`L + 4`. -/
private lemma AtLevel.step (hF : AtLevel k L F) (hL : 5 ≤ L) (hk2 : 2 ≤ k) :
    AtLevel (k + 1) (L + 4) (stepBound k F) := by
  intro δ hδ n hnδ
  have hk : k + 2 ≤ max (k + 1 + 2) n := by omega
  have hn : n ≤ max (k + 1 + 2) n := le_max_right _ _
  have ht : ⌈2 / Parameters.γ k (F (δ / 4)) δ⌉₊ ≤ 2 * invγBound k (F (δ / 4)) n := by
    rw [Nat.ceil_le, ← one_div_div]
    exact_mod_cast one_div_div_le zero_le_two (one_div_γ_le hδ hnδ)
  have hX : AckBounded L (max (k + 1 + 2) n) 17
      (31 * (⌈2 / Parameters.γ k (F (δ / 4)) δ⌉₊ + 1) + max (max (k + 1 + 2) n) 1) :=
    (((num hL 31).mul hL ((((num hL 2).mul hL (ackBounded_invγBound hF hL le_rfl hk hn hδ hnδ)).le
      ht).add hL (num hL 1))).add hL ((of_le le_rfl).join (num hL 1))).mono (by grind)
  calc stepBound k F δ
      ≤ ack (L + 3) (31 * (⌈2 / Parameters.γ k (F (δ / 4)) δ⌉₊ + 1) + max (max (k + 1 + 2) n) 1) :=
        iterate_le_ack (fun x ↦ ((num (by omega) 1).join
          (ackBounded_incrementBound hF hL hk2 hk x hn hδ hnδ)).mono (by grind)) _ 1
    _ ≤ ack (L + 3) (ack (L + 1) (17 + max (k + 1 + 2) n)) :=
        ack_mono_right _ (le_trans hX (iterate_ack_le L 17 _))
    _ ≤ ack (L + 4) (max (k + 1 + 2) n) := ack_ack_add_le (by omega) (by norm_num) (by omega)

end Density

private lemma atLevel_two : AtLevel 2 5 fun δ ↦ 2 * ⌈1 / δ ^ 2⌉₊ := by
  intro δ hδ n hnδ
  have hceil : ⌈1 / δ ^ 2⌉₊ ≤ n * n := by
    rw [Nat.ceil_le]
    exact_mod_cast (one_div_sq_le hδ hnδ).trans_eq (sq _)
  calc 2 * ⌈1 / δ ^ 2⌉₊ ≤ ack 2 (n * n) := by
        rw [ack_two]
        omega
    _ ≤ ack 2 (ack 3 n) := ack_mono_right 2 (by simpa using mul_le_ack n n)
    _ ≤ ack 5 n := (ack_ack_lt_ack_max_add_two 2 3 n).le
    _ ≤ ack 5 (max (2 + 2) n) := ack_mono_right 5 (le_max_right _ _)

/-- The induction on the alphabet: density Hales--Jewett for `k + 2` letters has a bound at level
`4 * k + 5`. -/
private lemma exists_isDHJBound_atLevel (k : ℕ) :
    ∃ F, IsDHJBound (k + 2) F ∧ AtLevel (k + 2) (4 * k + 5) F := by
  induction k with
  | zero => exact ⟨_, isDHJBound_two, atLevel_two⟩
  | succ k ih =>
    obtain ⟨F, hF, hL⟩ := ih
    refine ⟨stepBound (k + 2) F, hF.step (by omega), ?_⟩
    rw [(by omega : 4 * (k + 1) + 5 = 4 * k + 5 + 4)]
    exact hL.step (by omega) (by omega)

lemma ack_max_le {M k n : ℕ} (hn : 0 < n) : ack M (max (k + 4) n) ≤ ack (M + 1) (k + 2 + n) :=
  (ack_mono_right M (by omega : max (k + 4) n ≤ k + 2 + n + 1)).trans
    (ack_succ_right_le_ack_succ_left M _)

/-- A dimension in which density Hales--Jewett holds for `k + 2` letters and density `δ`, one
application of `ack M` above a bound `N` for `1 / δ`. -/
lemma exists_isDHJDimension_ackBounded (k : ℕ) {δ : ℝ} (hδ : 0 < δ) {M s c N : ℕ}
    (hM : 4 * k + 5 ≤ M) (hs : k + 4 ≤ s) (hN : AckBounded M s c N) (hδN : 1 / δ ≤ N) :
    ∃ d, IsDHJDimension (k + 2) δ d ∧ AckBounded M s (c + 1) d := by
  obtain ⟨F, hF, hL⟩ := exists_isDHJBound_atLevel k
  exact ⟨F δ, hF δ hδ _ le_rfl,
    (((of_le hs).join hN).comp hM (hL δ hδ N hδN)).mono (by omega)⟩

/-- **Density Hales--Jewett** for `k ≥ 2` letters holds in every dimension
`n ≥ ack (4 * k) (k + ⌈1 / δ⌉₊)`. -/
theorem isDHJBound_ack {k : ℕ} (hk : 2 ≤ k) :
    IsDHJBound k fun δ ↦ ack (4 * k) (k + ⌈1 / δ⌉₊) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hk
  obtain ⟨F, hF, hL⟩ := exists_isDHJBound_atLevel k
  intro δ hδ n hn
  refine hF δ hδ n (le_trans ?_ hn)
  calc F δ ≤ ack (4 * k + 5) (max (k + 4) ⌈1 / δ⌉₊) := hL δ hδ _ (Nat.le_ceil _)
    _ ≤ ack (4 * k + 5 + 1) (k + 2 + ⌈1 / δ⌉₊) := ack_max_le (Nat.ceil_pos.2 (by positivity))
    _ ≤ ack (4 * (k + 2)) (k + 2 + ⌈1 / δ⌉₊) := ack_mono_left _ (by omega)

end DensityHalesJewett

end Part17_Ackermann

/- ===== Part 18: DensityHalesJewett/Szemeredi.lean (Gabriel Dahia, Apache-2.0) ===== -/

section Part18_Szemeredi

/-
Copyright (c) 2026 Gabriel Dahia. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Gabriel Dahia
-/

/-
# Arithmetic progressions from combinatorial lines

The digital transfer from density Hales--Jewett to Szemerédi's theorem on finite intervals, using
Mathlib's fixed-length base encoding `finFunctionFinEquiv`. It turns a dimension `m` in which
density Hales--Jewett holds for `k` letters into the threshold `2 * k ^ m / δ` for progressions of
length `k`.
-/

open Finset
open Combinatorics

namespace Combinatorics

/-- An arithmetic progression of length `k` with nonzero common difference in an additive monoid. -/
structure ArithmeticProgression (α : Type*) [AddMonoid α] (k : ℕ) where
  /-- The initial term of the arithmetic progression. -/
  start : α
  /-- The common difference of the arithmetic progression. -/
  diff : α
  diff_ne_zero : diff ≠ 0

namespace ArithmeticProgression

/-- The term of `P` indexed by `i`. -/
def term {α : Type*} [AddMonoid α] {k : ℕ} (P : ArithmeticProgression α k)
    (i : Fin k) : α :=
  P.start + (i : ℕ) • P.diff

/-- The proposition that every term of `P` belongs to `s`, for `s` of any type with a membership
relation, such as `Set α` or `Finset α`. -/
def IsSubset {α S : Type*} [AddMonoid α] [Membership α S] {k : ℕ} (P : ArithmeticProgression α k)
    (s : S) : Prop :=
  ∀ i, P.term i ∈ s

end ArithmeticProgression
end Combinatorics

namespace DensityHalesJewett

namespace Line

/-- A base-encoded combinatorial line gives an arithmetic progression with nonzero common
difference. The encoding is Mathlib's `finFunctionFinEquiv`, which reads a word as the base-`k`
digits of a natural number. -/
lemma baseEncode_isArithmeticProgression {k m : ℕ} (hk : 1 ≤ k)
    (l : Combinatorics.Line (Fin k) (Fin m)) :
    ∃ P : Combinatorics.ArithmeticProgression ℕ k,
      ∀ a, P.term a = (finFunctionFinEquiv (l a) : ℕ) := by
  let d := ∑ i : Fin m, if l.idxFun i = none then k ^ (i : ℕ) else 0
  refine ⟨
    { start := (finFunctionFinEquiv (l ⟨0, hk⟩) : ℕ)
      diff := d
      diff_ne_zero := ?_ }, ?_⟩
  · obtain ⟨i, hi⟩ := l.proper
    exact Nat.ne_of_gt (sum_pos' (fun _ _ ↦ Nat.zero_le _)
      ⟨i, mem_univ i, by simp [hi, Nat.zero_lt_of_lt hk]⟩)
  · intro a
    change (finFunctionFinEquiv (l ⟨0, hk⟩) : ℕ) + (a : ℕ) • d
      = (finFunctionFinEquiv (l a) : ℕ)
    simp only [finFunctionFinEquiv_apply]
    rw [nsmul_eq_mul, mul_sum, ← sum_add_distrib]
    apply sum_congr rfl
    intro i _
    cases hli : l.idxFun i <;> simp [Combinatorics.Line.coe_apply, hli]

end Line

/-- Fewer than `K` elements of `A ⊆ range N` lie beyond the last complete block of length `K`. -/
lemma card_sdiff_range_div_mul_lt {K N : ℕ} (hK : 0 < K) {A : Finset ℕ} (hAN : A ⊆ range N) :
    #(A \ range (N / K * K)) < K := by
  have h : A \ range (N / K * K) ⊆ Ico (N / K * K) N := fun x hx ↦ by
    rw [mem_sdiff, mem_range] at hx
    exact mem_Ico.2 ⟨not_lt.1 hx.2, mem_range.1 (hAN hx.1)⟩
  refine (card_le_card h).trans_lt ?_
  rw [Nat.card_Ico]
  have := Nat.mod_add_div' N K
  have := Nat.mod_lt N hK
  omega

/-- The elements of `A` below `Q * K` with quotient `q < Q` by `K` form the block of `A` between
`q * K` and `q * K + K`. -/
lemma filter_inter_range_div_eq {K Q q : ℕ} (hK : 0 < K) (A : Finset ℕ) (hq : q < Q) :
    {x ∈ A ∩ range (Q * K) | x / K = q} = A ∩ Ico (q * K) (q * K + K) := by
  have := Nat.mul_le_mul_right K hq
  rw [Nat.succ_mul] at this
  ext x
  have hx : x / K = q ↔ q * K ≤ x ∧ x < q * K + K := by
    rw [Nat.div_eq_iff hK]
    omega
  simp only [mem_filter, mem_inter, mem_range, mem_Ico, hx]
  exact ⟨fun h ↦ ⟨h.1.1, h.2⟩, fun h ↦ ⟨⟨h.1, by omega⟩, h.2⟩⟩

/-- A sufficiently dense initial interval has a block of `K` consecutive numbers with at least
half the ambient density. -/
lemma exists_dense_digitBlock {K : ℕ} (hK : 0 < K) {δ : ℝ} (hδ : 0 < δ)
    {N : ℕ} (hN : 2 * K / δ ≤ N) {A : Finset ℕ} (hAN : A ⊆ range N)
    (hA : δ * N ≤ #A) :
    ∃ q : ℕ, δ / 2 * K ≤ #(A ∩ Ico (q * K) (q * K + K)) := by
  have hS : δ / 2 * N ≤ #(A ∩ range (N / K * K)) := by
    rw [← card_inter_add_card_sdiff A (range (N / K * K))] at hA
    push_cast at hA
    nlinarith [(div_le_iff₀ hδ).1 hN, (Nat.cast_lt (α := ℝ)).2 (card_sdiff_range_div_mul_lt hK hAN)]
  have hmaps (x) (hx : x ∈ A ∩ range (N / K * K)) : x / K ∈ range (N / K) :=
    mem_range.2 ((Nat.div_lt_iff_lt_mul hK).2 (mem_range.1 (mem_inter.1 hx).2))
  obtain ⟨x, hx⟩ : (A ∩ range (N / K * K)).Nonempty := card_pos.1 <| mod_cast
    (mul_pos (half_pos hδ) ((div_pos (by positivity) hδ).trans_le hN)).trans_le hS
  obtain ⟨q, hq, hcard⟩ := exists_le_card_fiber_of_nsmul_le_card_of_maps_to hmaps ⟨_, hmaps x hx⟩
    (b := δ / 2 * K) (by
      rw [card_range, nsmul_eq_mul]
      nlinarith [mul_le_mul_of_nonneg_left
        (by exact_mod_cast Nat.div_mul_le_self N K : ((N / K : ℕ) : ℝ) * K ≤ N) (half_pos hδ).le])
  exact ⟨q, hcard.trans_eq (by rw [filter_inter_range_div_eq hK A (mem_range.1 hq)])⟩

end DensityHalesJewett

namespace Combinatorics.ArithmeticProgression

/-- The digital transfer from density Hales--Jewett to Szemerédi's theorem: if density
Hales--Jewett holds for `k` letters and density `δ / 2` in dimension `m`, then for
`n ≥ 2 * k ^ m / δ` every subset of `range n` with at least `δ * n` elements contains an
arithmetic progression of length `k`. -/
theorem exists_of_isDHJDimension {k m : ℕ} (hk : 1 ≤ k) {δ : ℝ} (hδ : 0 < δ)
    (hm : DensityHalesJewett.IsDHJDimension k (δ / 2) m) {n : ℕ} (hn : 2 * (k : ℝ) ^ m / δ ≤ n)
    (A : Finset ℕ) (hAn : A ⊆ range n) (hAδ : δ * n ≤ #A) :
    ∃ P : ArithmeticProgression ℕ k, P.IsSubset A := by
  classical
  obtain ⟨q, hq⟩ := DensityHalesJewett.exists_dense_digitBlock (pow_pos hk m) hδ
    (by simpa using hn) hAn hAδ
  let e : (Fin m → Fin k) ↪ ℕ :=
    finFunctionFinEquiv.toEmbedding.trans (Fin.valEmbedding.trans (addLeftEmbedding (q * k ^ m)))
  have he : univ.map e = Ico (q * k ^ m) (q * k ^ m + k ^ m) := by
    rw [← map_map, ← map_map, map_univ_equiv, Fin.map_valEmbedding_univ, Nat.Iio_eq_range,
      ← Nat.Ico_zero_eq_range, map_add_left_Ico, add_zero]
  obtain ⟨l, hl⟩ := hm (univ.filter ((· ∈ A) ∘ e)) <| by
    rwa [← card_map e, ← filter_map, he, filter_mem_eq_inter, inter_comm, ← Nat.cast_pow]
  obtain ⟨P, hP⟩ := DensityHalesJewett.Line.baseEncode_isArithmeticProgression hk l
  refine ⟨⟨q * k ^ m + P.start, P.diff, P.diff_ne_zero⟩, ?_⟩
  intro a
  have h := (mem_filter.1 (hl a)).2
  simp only [e, Function.comp_apply, Function.Embedding.trans_apply, Equiv.coe_toEmbedding,
    Fin.valEmbedding_apply, addLeftEmbedding_apply, ← hP] at h
  simpa [term, add_assoc] using h

end Combinatorics.ArithmeticProgression

end Part18_Szemeredi

/- ===== Part 19: DensityHalesJewett/Varnavides.lean (Gabriel Dahia, Apache-2.0) ===== -/

section Part19_Varnavides

/-
Copyright (c) 2026 Gabriel Dahia. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Gabriel Dahia
-/

/-
# Many arithmetic progressions in dense sets

Varnavides' averaging argument turns Szemerédi's theorem, the existence of one arithmetic
progression in a dense set, into a quadratic lower bound on the number of such progressions. The
bound is explicit in a threshold `m` for Szemerédi's theorem at half the density and a natural
bound `N` for `1 / δ`.
-/

open Finset

namespace Combinatorics.ArithmeticProgression

end Combinatorics.ArithmeticProgression

end Part19_Varnavides

/- ===== Part 20: DensityHalesJewett/Main.lean (Gabriel Dahia, Apache-2.0) ===== -/

section Part20_Main

/-
Copyright (c) 2026 Gabriel Dahia. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Gabriel Dahia
-/

/-
# The density theorems

The density Hales--Jewett theorem, Szemerédi's theorem and Varnavides' theorem, each with the
Ackermann function as the bound.

* `Combinatorics.Line.exists_of_density`: over `k` letters, in every dimension
  `n ≥ ack (4 * k) (k + ⌈1 / δ⌉₊)`, every set of words of density `δ` contains a combinatorial
  line.
* `Combinatorics.ArithmeticProgression.exists_of_density_nat`: for
  `n ≥ ack (4 * k + 1) (k + ⌈1 / δ⌉₊)`, every subset of `range n` of density `δ` contains an
  arithmetic progression of length `k`.
* `Combinatorics.ArithmeticProgression.exists_many_of_density_nat`: for the same `n`, it contains
  at least `n ^ 2 / ack (4 * k + 1) (k + ⌈1 / δ⌉₊)` of them.

The least threshold for the first theorem is the density Hales--Jewett number
`Combinatorics.Line.dhjNumber k δ`, so it is at most `ack (4 * k) (k + ⌈1 / δ⌉₊)`.
-/

open Finset
open Combinatorics

namespace Combinatorics.Line

/-- The density theorem for alphabets with at most one letter. -/
lemma exists_of_density_card_le_one {α : Type*} [Fintype α]
    (hα : Fintype.card α ≤ 1) {δ : ℝ} (hδ : 0 < δ)
    {n : ℕ} (hn : 1 ≤ n) {A : Finset (Fin n → α)}
    (hAδ : δ * (Fintype.card α : ℝ) ^ n ≤ #A) :
    ∃ l : Line α (Fin n), ∀ x : α, l x ∈ A := by
  classical
  let : Subsingleton α := Fintype.card_le_one_iff_subsingleton.mp hα
  let : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  use Line.diagonal α (Fin n)
  intro x
  have hcard : Fintype.card α = 1 :=
    Fintype.card_eq_one_of_forall_eq fun y ↦ Subsingleton.elim y x
  rw [hcard] at hAδ
  norm_num at hAδ
  obtain ⟨w, hw⟩ : A.Nonempty := card_pos.mp <| by
    exact_mod_cast hδ.trans_le hAδ
  simpa [Subsingleton.elim (Line.diagonal α (Fin n) x) w] using hw

/-- Transport the finite-alphabet density theorem across the canonical alphabet equivalence. -/
lemma exists_of_density_card_ge_two {α : Type*} [Fintype α]
    (hα : 2 ≤ Fintype.card α) {δ : ℝ} (hδ : 0 < δ)
    {n : ℕ} (hn : ack (4 * Fintype.card α) (Fintype.card α + ⌈1 / δ⌉₊) ≤ n)
    {A : Finset (Fin n → α)} (hAδ : δ * (Fintype.card α : ℝ) ^ n ≤ #A) :
    ∃ l : Line α (Fin n), ∀ x : α, l x ∈ A := by
  classical
  let e := Fintype.equivFin α
  let wordEquiv : (Fin n → α) ≃ (Fin n → Fin (Fintype.card α)) :=
    (Equiv.refl (Fin n)).arrowCongr e
  let B := A.map wordEquiv.toEmbedding
  obtain ⟨l, hl⟩ := DensityHalesJewett.isDHJBound_ack hα δ hδ n hn B (by grind)
  use l.map e.symm
  intro x
  specialize hl (e x)
  rw [mem_map_equiv] at hl
  change (e.symm ∘ l (e x)) ∈ A at hl
  rwa [← e.symm_apply_apply x, Combinatorics.Line.map_apply]

/-- The **density Hales--Jewett theorem**: over a finite alphabet `α` of `k` letters, in every
dimension `n ≥ ack (4 * k) (k + ⌈1 / δ⌉₊)`, every set of at least a `δ` fraction of the words
contains a combinatorial line. -/
theorem exists_of_density {α : Type*} [Fintype α] {δ : ℝ} (hδ : 0 < δ)
    {n : ℕ} (hn : ack (4 * Fintype.card α) (Fintype.card α + ⌈1 / δ⌉₊) ≤ n)
    (A : Finset (Fin n → α)) (hAδ : δ * (Fintype.card α : ℝ) ^ n ≤ #A) :
    ∃ l : Line α (Fin n), ∀ x : α, l x ∈ A := by
  by_cases hα : 2 ≤ Fintype.card α
  · exact exists_of_density_card_ge_two hα hδ hn hAδ
  · exact exists_of_density_card_le_one (by grind) hδ ((ack_pos _ _).trans_le hn) hAδ

end Combinatorics.Line

namespace Combinatorics.ArithmeticProgression

open DensityHalesJewett AckBounded

/-- A threshold for Szemerédi's theorem for progressions of length `k + 2`, a fixed number of
applications of `ack (4 * k + 5)` above a bound `N` for `1 / δ`. -/
private lemma exists_threshold (k : ℕ) {δ : ℝ} (hδ : 0 < δ) {s c N : ℕ} (hs : k + 4 ≤ s)
    (hN : AckBounded (4 * k + 5) s c N) (hδN : 1 / δ ≤ N) :
    ∃ m, AckBounded (4 * k + 5) s (max 1 c + 5) m ∧
      ∀ n, m ≤ n → ∀ A : Finset ℕ, A ⊆ range n → δ * n ≤ #A →
        ∃ P : ArithmeticProgression ℕ (k + 2), P.IsSubset A := by
  have hM : 5 ≤ 4 * k + 5 := by omega
  obtain ⟨d, hd, hdb⟩ := exists_isDHJDimension_ackBounded k (half_pos hδ) le_rfl hs
    ((num hM 2).mul hM hN) (one_div_half_le hδN)
  refine ⟨2 * (k + 2) ^ d * N, ?_, ?_⟩
  · exact (((num hM 2).mul hM ((of_le (by omega : k + 2 ≤ s)).pow hM hdb)).mul hM hN).mono
      (by omega)
  · intro n hn A hAn hA
    refine exists_of_isDHJDimension (by omega) hδ hd ?_ A hAn hA
    calc 2 * ((k + 2 : ℕ) : ℝ) ^ d / δ = 2 * ((k + 2 : ℕ) : ℝ) ^ d * (1 / δ) := by ring
      _ ≤ 2 * ((k + 2 : ℕ) : ℝ) ^ d * N := by gcongr
      _ ≤ n := by exact_mod_cast hn

/-- **Szemerédi's theorem**: for `k ≥ 3` and `n ≥ ack (4 * k + 1) (k + ⌈1 / δ⌉₊)`, every subset of
`range n` with at least `δ * n` elements contains an arithmetic progression of length `k`. -/
theorem exists_of_density_nat {k : ℕ} (hk : 3 ≤ k) {δ : ℝ} (hδ : 0 < δ) {n : ℕ}
    (hn : ack (4 * k + 1) (k + ⌈1 / δ⌉₊) ≤ n) (A : Finset ℕ) (hAn : A ⊆ range n)
    (hAδ : δ * n ≤ #A) : ∃ P : ArithmeticProgression ℕ k, P.IsSubset A := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' (by omega : 2 ≤ k)
  obtain ⟨m, hm, h⟩ := exists_threshold k hδ (le_max_left _ ⌈1 / δ⌉₊) (of_le (le_max_right _ _))
    (Nat.le_ceil _)
  refine h n (le_trans ?_ hn) A hAn hAδ
  exact (hm.le_ack (by omega) (by norm_num) (by omega)).trans
    (ack_max_le (Nat.ceil_pos.2 (by positivity)))

end Combinatorics.ArithmeticProgression

end Part20_Main

/- ===== Part 21: the bridge to `Erdos142.r` (ours) ===== -/

section Part21_Bridge

/-
# Szemerédi's theorem for the extremal function of Erdős Problem 142

Everything in this last part is the work of the Erdős 142 event fleet (lanes `rm-ideas` and `rm-sz`); it is not
part of Gabriel Dahia's formalization. It restates his `exists_of_density_nat` for `Erdos142.r`.
-/

namespace Erdos142.Szemeredi

/- ## Basic facts about `Erdos142.r` (copied from our lane `rm-ideas`, file `Target.lean`) -/

/-- For `k ≥ 2`, a set of naturals is `k`-AP-free in the sense of the Erdős 142 file iff it
contains no `a, a + d, …, a + (k - 1) d` with `d > 0`. -/
lemma isAPOfLengthFree_iff {k : ℕ} (hk : 2 ≤ k) (S : Set ℕ) :
    S.IsAPOfLengthFree k ↔ ∀ a d : ℕ, 0 < d → ¬ ∀ i < k, a + i * d ∈ S := by
  constructor
  · intro h a d hd hall
    have hinj : Function.Injective (fun i : ℕ => a + i * d) := by
      intro i j hij
      have : i * d = j * d := by simpa using hij
      exact Nat.eq_of_mul_eq_mul_right hd this
    have hAP : Set.IsAPOfLength
        (((Finset.range k).image (fun i => a + i * d) : Finset ℕ) : Set ℕ) (k : ℕ∞) := by
      refine ⟨a, d, ?_, ?_⟩
      · show Set.encard _ = _
        rw [Set.encard_coe_eq_coe_finsetCard, Finset.card_image_of_injective _ hinj,
          Finset.card_range]
      · ext x
        simp [smul_eq_mul]
    have hsub : (((Finset.range k).image (fun i => a + i * d) : Finset ℕ) : Set ℕ) ⊆ S := by
      intro x hx
      simp only [Finset.coe_image, Finset.coe_range, Set.mem_image, Set.mem_Iio] at hx
      obtain ⟨i, hi, rfl⟩ := hx
      exact hall i hi
    have h1 : (k : ℕ∞) ≤ 1 := h _ hsub hAP
    have h2 : k ≤ 1 := by exact_mod_cast h1
    omega
  · intro h t ht hAP
    exfalso
    obtain ⟨a, d, hcard, heq⟩ := hAP
    rcases Nat.eq_zero_or_pos d with hd | hd
    · subst hd
      have ht1 : t = {a} := by
        rw [heq]
        ext x
        constructor
        · rintro ⟨n, -, rfl⟩
          simp
        · intro hx
          have hx' : x = a := hx
          exact ⟨0, by exact_mod_cast (by omega : 0 < k), by simp [hx']⟩
      rw [ht1] at hcard
      simp at hcard
      have : k = 1 := by exact_mod_cast hcard.symm
      omega
    · apply h a d hd
      intro i hi
      apply ht
      rw [heq]
      exact ⟨i, by exact_mod_cast hi, by simp [smul_eq_mul]⟩

/-- The set of cardinalities whose supremum defines `Erdos142.r k N`. -/
lemma mem_cards {k N x : ℕ} :
    x ∈ {Finset.card S | (S) (_ : S ⊆ Finset.Icc 1 N) (_ : (S : Set ℕ).IsAPOfLengthFree k)} ↔
      ∃ S : Finset ℕ, S ⊆ Finset.Icc 1 N ∧ (S : Set ℕ).IsAPOfLengthFree k ∧ S.card = x := by
  constructor
  · rintro ⟨S, h1, h2, h3⟩
    exact ⟨S, h1, h2, h3⟩
  · rintro ⟨S, h1, h2, h3⟩
    exact ⟨S, h1, h2, h3⟩

lemma cards_bddAbove (k N : ℕ) : BddAbove
    {Finset.card S | (S) (_ : S ⊆ Finset.Icc 1 N) (_ : (S : Set ℕ).IsAPOfLengthFree k)} := by
  refine ⟨N, ?_⟩
  intro x hx
  obtain ⟨S, hS, -, rfl⟩ := mem_cards.1 hx
  simpa using Finset.card_le_card hS

lemma empty_free (k : ℕ) : (∅ : Set ℕ).IsAPOfLengthFree k := by
  intro t ht hAP
  have h := hAP.card
  rw [Set.subset_empty_iff.mp ht] at h
  simp at h
  simp [← h]

lemma cards_nonempty (k N : ℕ) :
    {Finset.card S | (S) (_ : S ⊆ Finset.Icc 1 N) (_ : (S : Set ℕ).IsAPOfLengthFree k)}.Nonempty :=
  ⟨0, mem_cards.2 ⟨∅, by simp, by simpa using empty_free k, by simp⟩⟩

lemma exists_card_eq_r (k N : ℕ) : ∃ S : Finset ℕ, S ⊆ Finset.Icc 1 N ∧
    (S : Set ℕ).IsAPOfLengthFree k ∧ S.card = Erdos142.r k N :=
  mem_cards.1 (Nat.sSup_mem (cards_nonempty k N) (cards_bddAbove k N))

open Combinatorics in
/-- **Szemerédi's theorem for `r_k(N)`, with an explicit threshold.** For `k ≥ 3`, `ε > 0` and
`N ≥ ack (4 * k + 1) (k + ⌈1 / ε⌉₊)` (Mathlib's Ackermann function), a subset of `{1, …, N}`
without `k`-term arithmetic progressions has fewer than `ε * N` elements. -/
theorem r_lt_of_ack_le {k : ℕ} (hk : 3 ≤ k) {ε : ℝ} (hε : 0 < ε) {N : ℕ}
    (hN : ack (4 * k + 1) (k + ⌈1 / ε⌉₊) ≤ N) : (Erdos142.r k N : ℝ) < ε * N := by
  obtain ⟨S, hS, hf, hc⟩ := exists_card_eq_r k N
  rw [← hc]
  by_contra hlt
  rw [not_lt] at hlt
  -- shift `S ⊆ {1, …, N}` down by one into `range N`
  have hinj : Set.InjOn (fun x : ℕ => x - 1) (S : Set ℕ) := by
    intro x hx y hy hxy
    have h1 := (Finset.mem_Icc.1 (hS (Finset.mem_coe.1 hx))).1
    have h2 := (Finset.mem_Icc.1 (hS (Finset.mem_coe.1 hy))).1
    simp only at hxy
    omega
  have hAcard : (S.image (fun x => x - 1)).card = S.card := Finset.card_image_of_injOn hinj
  have hAsub : S.image (fun x => x - 1) ⊆ Finset.range N := by
    intro y hy
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.1 hy
    have h1 := Finset.mem_Icc.1 (hS hx)
    rw [Finset.mem_range]
    omega
  obtain ⟨P, hP⟩ := ArithmeticProgression.exists_of_density_nat hk hε hN _ hAsub
    (by rw [hAcard]; exact hlt)
  refine (isAPOfLengthFree_iff (by omega) _).1 hf (P.start + 1) P.diff
    (Nat.pos_of_ne_zero P.diff_ne_zero) ?_
  intro i hi
  obtain ⟨x, hx, hxe⟩ := Finset.mem_image.1 (hP ⟨i, hi⟩)
  have h1 := (Finset.mem_Icc.1 (hS hx)).1
  have hxe' : x - 1 = P.start + i * P.diff := by
    simpa [ArithmeticProgression.term, smul_eq_mul] using hxe
  have e : P.start + 1 + i * P.diff = x := by omega
  rw [e]
  exact hx

/-- **Szemerédi's theorem for `r_k(N)`**, in the form asked for:
for every `k ≥ 3` and `ε > 0`, `r_k(N) ≤ ε N` for all large `N`. -/
theorem szemeredi : ∀ k ≥ 3, ∀ ε > 0, ∃ N₀ : ℕ, ∀ N ≥ N₀, (Erdos142.r k N : ℝ) ≤ ε * N :=
  fun k hk ε hε => ⟨ack (4 * k + 1) (k + ⌈1 / ε⌉₊), fun _ hN => (r_lt_of_ack_le hk hε hN).le⟩

end Erdos142.Szemeredi

end Part21_Bridge

theorem OMA.solution : OMA.R_Erdos142_erdos_142_variants_lower_R32_H2_R1_H2_R2.H1 := by
  intro k hk _ j L
  let p : ℕ := 2 ^ (3 * j)
  have hp : (0 : ℝ) < (p : ℝ) := by positivity
  obtain ⟨N₀, h⟩ := Erdos142.Szemeredi.szemeredi k hk (1 / (p : ℝ))
    (one_div_pos.mpr hp)
  let N := max L N₀
  refine ⟨N, le_max_left _ _, ?_⟩
  have hN := h N (le_max_right _ _)
  rw [one_div_mul_eq_div] at hN
  have hmul := (le_div_iff₀ hp).mp hN
  rw [mul_comm] at hmul
  change p * Erdos142.r k N ≤ N
  exact_mod_cast hmul
