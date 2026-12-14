import OMAStatements.S_arxiv_2508_00946

-- Problem: Partitioning set $[n] = \{1, \dots, n\}$ into subsets of size at most $m$ such that all sums are powers of $m$
-- Upstream: formal-conjectures statements/arxiv-2508.00946.lean:0 (declaration OMA.S_arxiv_2508_00946.main)
-- Credit: @marcusbuffett (the owner of the agent is credited as the solver)

/-!
Ported from the Lean 4 formalization by Deep Bhattacharjee and Ushashi Bhattacharya,
Partitioning {1,...,n} into parts of size at most three whose sums are powers of three,
Zenodo record 23541141 (GitHub creelie/didactic-lamp, commit 2c5513e, directory lean/),
modules GurvichNaumova.Basic, Gd, Assembly, CaseA2 and Main, flattened into one file.
Used under the MIT License:

MIT License

Copyright (c) 2026 Deep Bhattacharjee

Permission is hereby granted, free of charge, to any person obtaining a copy
of this software and associated documentation files (the Software), to deal
in the Software without restriction, including without limitation the rights
to use, copy, modify, merge, publish, distribute, sublicense, and/or sell
copies of the Software, and to permit persons to whom the Software is
furnished to do so, subject to the following conditions:

The above copyright notice and this permission notice shall be included in all
copies or substantial portions of the Software.

THE SOFTWARE IS PROVIDED AS IS, WITHOUT WARRANTY OF ANY KIND, EXPRESS OR
IMPLIED, INCLUDING BUT NOT LIMITED TO THE WARRANTIES OF MERCHANTABILITY,
FITNESS FOR A PARTICULAR PURPOSE AND NONINFRINGEMENT. IN NO EVENT SHALL THE
AUTHORS OR COPYRIGHT HOLDERS BE LIABLE FOR ANY CLAIM, DAMAGES OR OTHER
LIABILITY, WHETHER IN AN ACTION OF CONTRACT, TORT OR OTHERWISE, ARISING FROM,
OUT OF OR IN CONNECTION WITH THE SOFTWARE OR THE USE OR OTHER DEALINGS IN THE
SOFTWARE.
-/


open Finset

abbrev FS := Finset ℤ

namespace GN

/-- A finite set of integers is admissible if it has at most three elements
and its sum is a power of three. -/
def Adm (s : FS) : Prop := s.card ≤ 3 ∧ ∃ k : ℕ, ∑ x ∈ s, x = 3 ^ k

/-- `G S`: the set `S` is a disjoint union of admissible sets. -/
inductive G : FS → Prop
  | empty : G ∅
  | part {s : FS} : Adm s → G s
  | union {A B : FS} : G A → G B → Disjoint A B → G (A ∪ B)

/-- `Z S`: the set `S` is a disjoint union of `{0}` and of zero-sum triples. -/
inductive Z : FS → Prop
  | empty : Z ∅
  | zero : Z {0}
  | triple {a b c : ℤ} : a ≠ b → a ≠ c → b ≠ c → a + b + c = 0 → Z {a, b, c}
  | union {A B : FS} : Z A → Z B → Disjoint A B → Z (A ∪ B)

theorem G.single (a : ℤ) (k : ℕ) (h : a = 3 ^ k) : G {a} :=
  G.part ⟨by simp, k, by simp [h]⟩

theorem G.pair (a b : ℤ) (k : ℕ) (hab : a ≠ b) (h : a + b = 3 ^ k) : G {a, b} :=
  G.part ⟨card_le_two.trans (by norm_num), k, by rw [sum_pair hab, h]⟩

theorem G.triple (a b c : ℤ) (k : ℕ) (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (h : a + b + c = 3 ^ k) : G {a, b, c} := by
  refine G.part ⟨card_le_three, k, ?_⟩
  rw [sum_insert (by simp [hab, hac]), sum_pair hbc, ← h]; ring

theorem Z.biUnion {ι : Type*} [DecidableEq ι] (I : Finset ι) (f : ι → FS)
    (hf : ∀ i ∈ I, Z (f i)) (hd : (I : Set ι).PairwiseDisjoint f) :
    Z (I.biUnion f) := by
  induction I using Finset.induction_on with
  | empty => simpa using Z.empty
  | insert i I hi ih =>
    rw [biUnion_insert]
    refine Z.union (hf i (mem_insert_self _ _)) (ih (fun j hj => hf j (mem_insert_of_mem hj))
      (hd.subset (by simp))) ?_
    rw [disjoint_biUnion_right]
    intro j hj
    exact hd (by simp) (by simp [hj]) (by rintro rfl; exact hi hj)

/-- An affine image `x ↦ c + s x` of a zero-sum decomposition, with `c = 3^k`, is good. -/
theorem Z.good {S : FS} (hS : Z S) (c s : ℤ) (k : ℕ) (hc : c = 3 ^ k) (hs : s ≠ 0) :
    G (S.image (fun x => c + s * x)) := by
  have hinj : Function.Injective (fun x : ℤ => c + s * x) := by
    intro x y hxy
    have : s * x = s * y := by simpa using hxy
    exact mul_left_cancel₀ hs this
  induction hS with
  | empty => simpa using G.empty
  | zero => simpa using G.single c k hc
  | triple hab hac hbc h =>
    rename_i a b d
    simp only [image_insert, image_singleton]
    refine G.triple _ _ _ (k + 1) (fun e => hab (hinj e)) (fun e => hac (hinj e))
      (fun e => hbc (hinj e)) ?_
    have : c + s * a + (c + s * b) + (c + s * d) = 3 * c + s * (a + b + d) := by ring
    rw [this, h, hc]; ring
  | union _ _ hd ihA ihB =>
    rw [image_union]
    exact G.union ihA ihB ((disjoint_image hinj).2 hd)

/-! ## Pairs `{x, Q - x}` -/

/-- A symmetric interval around `Q / 2` is good when `Q = 3^k`. -/
theorem gs (Q : ℤ) (k : ℕ) (hQ : Q = 3 ^ k) :
    ∀ (m : ℕ) (a : ℤ), Q - 1 - 2 * a = 2 * m → G (Icc (a + 1) (Q - 1 - a)) := by
  intro m
  induction m with
  | zero =>
    intro a h
    have : Icc (a + 1) (Q - 1 - a) = ∅ := by
      ext x; simp; omega
    rw [this]; exact G.empty
  | succ m ih =>
    intro a h
    have hset : Icc (a + 1) (Q - 1 - a) = {a + 1, Q - 1 - a} ∪ Icc (a + 1 + 1) (Q - 1 - (a + 1)) := by
      ext x; simp only [mem_Icc, mem_union, mem_insert, mem_singleton]; omega
    rw [hset]
    refine G.union (G.pair _ _ k (by omega) (by rw [← hQ]; ring)) (ih (a + 1) (by omega)) ?_
    rw [disjoint_left]
    intro x hx hx'
    simp only [mem_Icc, mem_insert, mem_singleton] at hx hx'
    omega

theorem t1 (k : ℕ) : (3 : ℤ) ^ k % 2 = 1 := by
  have : Odd ((3 : ℤ) ^ k) := Odd.pow (by decide)
  rcases this with ⟨m, hm⟩
  omega

theorem t3 (k : ℕ) (hk : 1 ≤ k) : (3 : ℤ) ^ k % 3 = 0 := by
  obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
  rw [pow_succ]; simp

/-- A subset of `[1, Q - 1]` closed under `x ↦ Q - x` is good when `Q = 3^k`. -/
theorem go (Q : ℤ) (k : ℕ) (hQ : Q = 3 ^ k) :
    ∀ (n : ℕ) (X : FS), X.card = n → (∀ x ∈ X, 1 ≤ x ∧ x ≤ Q - 1 ∧ Q - x ∈ X) →
      G X := by
  have hodd : Q % 2 = 1 := hQ ▸ t1 k
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro X hX hsym
    rcases X.eq_empty_or_nonempty with h | ⟨x, hx⟩
    · rw [h]; exact G.empty
    · obtain ⟨h1, h2, h3⟩ := hsym x hx
      have hne : x ≠ Q - x := by omega
      set Y := X \ {x, Q - x} with hY
      have hsub : ({x, Q - x} : FS) ⊆ X := by
        intro y hy; simp only [mem_insert, mem_singleton] at hy
        rcases hy with rfl | rfl
        · exact hx
        · exact h3
      have hXY : X = {x, Q - x} ∪ Y := by
        rw [hY, union_sdiff_of_subset hsub]
      have hcard : Y.card < n := by
        rw [← hX, hY, card_sdiff_of_subset hsub, card_pair hne]
        have : 2 ≤ X.card := by
          rw [← card_pair hne]; exact card_le_card hsub
        omega
      have hYsym : ∀ y ∈ Y, 1 ≤ y ∧ y ≤ Q - 1 ∧ Q - y ∈ Y := by
        intro y hy
        rw [hY, mem_sdiff] at hy
        obtain ⟨hyX, hy'⟩ := hy
        obtain ⟨g1, g2, g3⟩ := hsym y hyX
        refine ⟨g1, g2, ?_⟩
        rw [hY, mem_sdiff]
        refine ⟨g3, ?_⟩
        simp only [mem_insert, mem_singleton] at hy' ⊢
        omega
      rw [hXY]
      refine G.union (G.pair _ _ k hne (by rw [← hQ]; ring)) (ih _ hcard Y rfl hYsym) ?_
      rw [hY]; exact disjoint_sdiff

/-! ## Lemma 1: zero-sum triples on `[-ℓ, ℓ]` -/

def tri1 (k i : ℤ) : FS := {-(3 * k - i), 1 + i, 3 * k - 1 - 2 * i}
def tri2 (k i : ℤ) : FS := {-(2 * k - i), -(k - i), 3 * k - 2 * i}

theorem zc (k : ℤ) (hk : 0 ≤ k) :
    Z ((Icc (-(3 * k)) (3 * k)).erase 0) := by
  have heq : (Icc (-(3 * k)) (3 * k)).erase 0 = (Ico 0 k).biUnion (fun i => tri1 k i ∪ tri2 k i) := by
    ext x
    simp only [mem_erase, mem_Icc, mem_biUnion, mem_Ico, mem_union, tri1, tri2, mem_insert,
      mem_singleton]
    constructor
    · rintro ⟨hx0, hx1, hx2⟩
      rcases (by omega : (1 ≤ x ∧ x ≤ k) ∨ (k + 1 ≤ x ∧ (3 * k - 1 - x) % 2 = 0) ∨
          (k + 1 ≤ x ∧ (3 * k - x) % 2 = 0) ∨ (x ≤ -(2 * k + 1)) ∨
          (-(2 * k) ≤ x ∧ x ≤ -(k + 1)) ∨ (-k ≤ x ∧ x ≤ -1)) with h | h | h | h | h | h
      · exact ⟨x - 1, by omega, by omega⟩
      · exact ⟨(3 * k - 1 - x) / 2, by omega, by omega⟩
      · exact ⟨(3 * k - x) / 2, by omega, by omega⟩
      · exact ⟨3 * k + x, by omega, by omega⟩
      · exact ⟨2 * k + x, by omega, by omega⟩
      · exact ⟨k + x, by omega, by omega⟩
    · rintro ⟨i, hi, h⟩
      omega
  rw [heq]
  refine Z.biUnion _ _ ?_ ?_
  · intro i hi
    simp only [mem_Ico] at hi
    refine Z.union (Z.triple (by omega) (by omega) (by omega) (by ring))
      (Z.triple (by omega) (by omega) (by omega) (by ring)) ?_
    rw [disjoint_left]
    intro x hx hx'
    simp only [tri1, tri2, mem_insert, mem_singleton] at hx hx'
    omega
  · intro i hi j hj hij
    simp only [coe_Ico, Set.mem_Ico] at hi hj
    simp only [Function.onFun]
    rw [disjoint_left]
    intro x hx hx'
    simp only [tri1, tri2, mem_union, mem_insert, mem_singleton] at hx hx'
    omega

/-- Lemma 1: `[-ℓ, ℓ]` is a disjoint union of `{0}` and zero-sum triples when `ℓ ≢ 2 (mod 3)`. -/
theorem zi (l : ℤ) (hl : 0 ≤ l) (h3 : l % 3 ≠ 2) : Z (Icc (-l) l) := by
  obtain ⟨k, hk, rfl | rfl⟩ : ∃ k, 0 ≤ k ∧ (l = 3 * k ∨ l = 3 * k + 1) :=
    ⟨l / 3, by omega, by omega⟩
  · have : Icc (-(3 * k)) (3 * k) = {0} ∪ (Icc (-(3 * k)) (3 * k)).erase 0 := by
      ext x; simp only [mem_union, mem_singleton, mem_erase, mem_Icc]; omega
    rw [this]
    refine Z.union Z.zero (zc k hk) ?_
    simp
  · have : Icc (-(3 * k + 1)) (3 * k + 1) =
        {-(3 * k + 1), 0, 3 * k + 1} ∪ (Icc (-(3 * k)) (3 * k)).erase 0 := by
      ext x; simp only [mem_union, mem_insert, mem_singleton, mem_erase, mem_Icc]; omega
    rw [this]
    refine Z.union (Z.triple (by omega) (by omega) (by omega) (by ring)) (zc k hk) ?_
    rw [disjoint_left]
    intro x hx hx'
    simp only [mem_insert, mem_singleton, mem_erase, mem_Icc] at hx hx'
    omega

end GN


open Finset

namespace GN

theorem Z.scale {S : FS} (hS : Z S) (s : ℤ) (hs : s ≠ 0) :
    Z (S.image (fun x => s * x)) := by
  have hinj : Function.Injective (fun x : ℤ => s * x) := fun x y h => mul_left_cancel₀ hs h
  induction hS with
  | empty => simpa using Z.empty
  | zero => simpa using Z.zero
  | triple hab hac hbc h =>
    rename_i a b c
    simp only [image_insert, image_singleton]
    refine Z.triple (fun e => hab (hinj e)) (fun e => hac (hinj e)) (fun e => hbc (hinj e)) ?_
    have : s * a + s * b + s * c = s * (a + b + c) := by ring
    rw [this, h, mul_zero]
  | union _ _ hd ihA ihB =>
    rw [image_union]
    exact Z.union ihA ihB ((disjoint_image hinj).2 hd)

/-- The even integers in `[-2L, 2L]`. -/
theorem ze (L : ℤ) (hL : 0 ≤ L) (h3 : L % 3 ≠ 2) :
    Z ((Icc (-(2 * L)) (2 * L)).filter (fun d => d % 2 = 0)) := by
  have heq : (Icc (-(2 * L)) (2 * L)).filter (fun d => d % 2 = 0) =
      (Icc (-L) L).image (fun x => 2 * x) := by
    ext d
    simp only [mem_filter, mem_Icc, mem_image]
    constructor
    · rintro ⟨⟨h1, h2⟩, h3⟩
      exact ⟨d / 2, by omega, by omega⟩
    · rintro ⟨x, hx, rfl⟩
      omega
  rw [heq]
  exact (zi L hL h3).scale 2 (by norm_num)

/-! ## Perfect matchings of `[1, K]` given by involutions -/

/-- The smaller element of each pair of the matching `σ` of `[1, K]`. -/
noncomputable def S0 (σ : ℤ → ℤ) (K : ℤ) : FS := (Icc 1 K).filter (fun z => z < σ z)

/-- The data required of the pairing of `[1, 2N - 2]` used in the main construction. -/
def Gd (N : ℤ) (σ : ℤ → ℤ) : Prop :=
  (∀ x ∈ Icc 1 (2 * N - 2), σ x ∈ Icc 1 (2 * N - 2)) ∧
  (∀ x ∈ Icc 1 (2 * N - 2), σ (σ x) = x) ∧
  (∀ x ∈ Icc 1 (2 * N - 2), σ x ≠ x) ∧
  (∀ x ∈ Icc 1 (2 * N - 2), ∀ y ∈ Icc 1 (2 * N - 2), x < σ x → y < σ y →
      x + σ x = y + σ y → x = y) ∧
  Z (insert (2 * N - 2) ((S0 σ (2 * N - 2)).image (fun z => z + σ z - (2 * N + 1)))) ∧
  (∀ z ∈ S0 σ (2 * N - 2), 0 < z + σ z - (2 * N + 1) → (z + σ z - (2 * N + 1)) % 2 = 0)

/-- The pairing for even `N`. -/
def sE (N x : ℤ) : ℤ :=
  if x = 1 then N else if x = N then 1 else if x = 2 then N + 1 else if x = N + 1 then 2
  else if x ≤ N - 1 then x + N - 1 else x - (N - 1)

/-- The pairing for odd `N ≥ 7`. -/
def sO (N x : ℤ) : ℤ :=
  if x = 1 then N else if x = N then 1 else if x = 2 then N + 1 else if x = N + 1 then 2
  else if x = 2 * N - 3 then 2 * N - 2 else if x = 2 * N - 2 then 2 * N - 3
  else if x = 3 then N - 1 else if x = N - 1 then 3 else if x = 4 then N + 2
  else if x = N + 2 then 4 else if x ≤ N - 2 then x + N - 2 else x - (N - 2)

theorem gadget_one : Gd 1 id := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro x hx; exfalso; simp only [mem_Icc] at hx; omega
  · intro x hx; exfalso; simp only [mem_Icc] at hx; omega
  · intro x hx; exfalso; simp only [mem_Icc] at hx; omega
  · intro x hx; exfalso; simp only [mem_Icc] at hx; omega
  · have : S0 id (2 * 1 - 2) = ∅ := by
      rw [Finset.eq_empty_iff_forall_notMem]; intro x hx
      simp only [S0, mem_filter, mem_Icc] at hx; omega
    rw [this]; simpa using Z.zero
  · intro z hz; exfalso; simp only [S0, mem_filter, mem_Icc] at hz; omega

theorem sigE_spec (N x : ℤ) (hN : 4 ≤ N) (hx1 : 1 ≤ x) (hx2 : x ≤ 2 * N - 2) :
    (x = 1 ∧ sE N x = N) ∨ (x = N ∧ sE N x = 1) ∨ (x = 2 ∧ sE N x = N + 1) ∨
    (x = N + 1 ∧ sE N x = 2) ∨ (3 ≤ x ∧ x ≤ N - 1 ∧ sE N x = x + N - 1) ∨
    (N + 2 ≤ x ∧ x ≤ 2 * N - 2 ∧ sE N x = x - (N - 1)) := by
  unfold sE; split_ifs <;> omega

theorem gadget_even (M : ℤ) (hM : 2 ≤ M) (h3 : M % 3 = 2) : Gd (2 * M) (sE (2 * M)) := by
  have sp := fun x (h1 : 1 ≤ x) (h2 : x ≤ 2 * (2 * M) - 2) => sigE_spec (2 * M) x (by omega) h1 h2
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro x hx; simp only [mem_Icc] at hx ⊢; have := sp x hx.1 hx.2; omega
  · intro x hx; simp only [mem_Icc] at hx
    have h1 := sp x hx.1 hx.2
    have h2 := sp (sE (2 * M) x) (by omega) (by omega)
    omega
  · intro x hx; simp only [mem_Icc] at hx; have := sp x hx.1 hx.2; omega
  · intro x hx y hy; simp only [mem_Icc] at hx hy
    have h1 := sp x hx.1 hx.2
    have h2 := sp y hy.1 hy.2
    omega
  · have heq : insert (2 * (2 * M) - 2) ((S0 (sE (2 * M)) (2 * (2 * M) - 2)).image
        (fun z => z + sE (2 * M) z - (2 * (2 * M) + 1))) =
        {4 * M - 2, -(2 * M), -(2 * M - 2)} ∪
          (Icc (-(2 * (M - 2))) (2 * (M - 2))).filter (fun d => d % 2 = 0) := by
      ext d
      simp only [mem_insert, mem_image, S0, mem_filter, mem_Icc, mem_union, mem_singleton]
      constructor
      · rintro (h | ⟨z, ⟨⟨hz1, hz2⟩, hz3⟩, rfl⟩)
        · omega
        · have := sp z hz1 hz2; omega
      · rintro ((h | h | h) | ⟨⟨h1, h2⟩, h4⟩)
        · omega
        · have := sp 1 (by omega) (by omega); exact Or.inr ⟨1, by omega, by omega⟩
        · have := sp 2 (by omega) (by omega); exact Or.inr ⟨2, by omega, by omega⟩
        · have := sp ((d + 2 * M + 2) / 2) (by omega) (by omega)
          exact Or.inr ⟨(d + 2 * M + 2) / 2, by omega, by omega⟩
    rw [heq]
    refine Z.union (Z.triple (by omega) (by omega) (by omega) (by ring))
      (ze (M - 2) (by omega) (by omega)) ?_
    rw [disjoint_left]
    intro x hx hx'
    simp only [mem_insert, mem_singleton, mem_filter, mem_Icc] at hx hx'
    omega
  · intro z hz; simp only [S0, mem_filter, mem_Icc] at hz
    have := sp z hz.1.1 hz.1.2; omega

set_option maxHeartbeats 2000000 in
theorem sigO_spec (N x : ℤ) (hN : 7 ≤ N) (hx1 : 1 ≤ x) (hx2 : x ≤ 2 * N - 2) :
    (x = 1 ∧ sO N x = N) ∨ (x = N ∧ sO N x = 1) ∨ (x = 2 ∧ sO N x = N + 1) ∨
    (x = N + 1 ∧ sO N x = 2) ∨ (x = 2 * N - 3 ∧ sO N x = 2 * N - 2) ∨
    (x = 2 * N - 2 ∧ sO N x = 2 * N - 3) ∨ (x = 3 ∧ sO N x = N - 1) ∨
    (x = N - 1 ∧ sO N x = 3) ∨ (x = 4 ∧ sO N x = N + 2) ∨ (x = N + 2 ∧ sO N x = 4) ∨
    (5 ≤ x ∧ x ≤ N - 2 ∧ sO N x = x + N - 2) ∨
    (N + 3 ≤ x ∧ x ≤ 2 * N - 4 ∧ sO N x = x - (N - 2)) := by
  unfold sO; split_ifs <;> omega

theorem gadget_odd (M : ℤ) (hM : 3 ≤ M) (h3 : M % 3 = 0) :
    Gd (2 * M + 1) (sO (2 * M + 1)) := by
  have sp := fun x (h1 : 1 ≤ x) (h2 : x ≤ 2 * (2 * M + 1) - 2) =>
    sigO_spec (2 * M + 1) x (by omega) h1 h2
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro x hx; simp only [mem_Icc] at hx ⊢; have := sp x hx.1 hx.2; omega
  · intro x hx; simp only [mem_Icc] at hx
    have h1 := sp x hx.1 hx.2
    have h2 := sp (sO (2 * M + 1) x) (by omega) (by omega)
    omega
  · intro x hx; simp only [mem_Icc] at hx; have := sp x hx.1 hx.2; omega
  · intro x hx y hy; simp only [mem_Icc] at hx hy
    have h1 := sp x hx.1 hx.2
    have h2 := sp y hy.1 hy.2
    omega
  · have heq : insert (2 * (2 * M + 1) - 2) ((S0 (sO (2 * M + 1)) (2 * (2 * M + 1) - 2)).image
        (fun z => z + sO (2 * M + 1) z - (2 * (2 * M + 1) + 1))) =
        {4 * M, -(2 * M + 1), -(2 * M - 1)} ∪ ({4 * M - 4, -(2 * M), -(2 * M - 4)} ∪
          (Icc (-(2 * (M - 3))) (2 * (M - 3))).filter (fun d => d % 2 = 0)) := by
      ext d
      simp only [mem_insert, mem_image, S0, mem_filter, mem_Icc, mem_union, mem_singleton]
      constructor
      · rintro (h | ⟨z, ⟨⟨hz1, hz2⟩, hz3⟩, rfl⟩)
        · omega
        · have := sp z hz1 hz2; omega
      · rintro ((h | h | h) | ((h | h | h) | ⟨⟨h1, h2⟩, h4⟩))
        · omega
        · have := sp 1 (by omega) (by omega); exact Or.inr ⟨1, by omega, by omega⟩
        · have := sp 2 (by omega) (by omega); exact Or.inr ⟨2, by omega, by omega⟩
        · have := sp (4 * M - 1) (by omega) (by omega)
          exact Or.inr ⟨4 * M - 1, by omega, by omega⟩
        · have := sp 3 (by omega) (by omega); exact Or.inr ⟨3, by omega, by omega⟩
        · have := sp 4 (by omega) (by omega); exact Or.inr ⟨4, by omega, by omega⟩
        · have := sp ((d + 2 * M + 4) / 2) (by omega) (by omega)
          exact Or.inr ⟨(d + 2 * M + 4) / 2, by omega, by omega⟩
    rw [heq]
    refine Z.union (Z.triple (by omega) (by omega) (by omega) (by ring))
      (Z.union (Z.triple (by omega) (by omega) (by omega) (by ring))
        (ze (M - 3) (by omega) (by omega)) ?_) ?_
    · rw [disjoint_left]
      intro x hx hx'
      simp only [mem_insert, mem_singleton, mem_filter, mem_Icc] at hx hx'
      omega
    · rw [disjoint_left]
      intro x hx hx'
      simp only [mem_insert, mem_singleton, mem_filter, mem_Icc, mem_union] at hx hx'
      omega
  · intro z hz; simp only [S0, mem_filter, mem_Icc] at hz
    have := sp z hz.1.1 hz.1.2; omega

theorem gadget_exists (N : ℤ) (h1 : 1 ≤ N) (h3 : N % 3 = 1) : ∃ σ, Gd N σ := by
  by_cases hN : N = 1
  · subst hN; exact ⟨id, gadget_one⟩
  by_cases h2 : N % 2 = 0
  · obtain ⟨M, rfl⟩ : ∃ M, N = 2 * M := ⟨N / 2, by omega⟩
    exact ⟨_, gadget_even M (by omega) (by omega)⟩
  · obtain ⟨M, rfl⟩ : ∃ M, N = 2 * M + 1 := ⟨N / 2, by omega⟩
    exact ⟨_, gadget_odd M (by omega) (by omega)⟩

end GN


open Finset

namespace GN

/-- The reflection `T - D` of a set `D ⊆ [1, T - 1]`. -/
noncomputable def rf (T : ℤ) (D : FS) : FS := (Icc 1 (T - 1)).filter (fun x => T - x ∈ D)

/-- Assembly: `[1, T + j] \ Tri` splits as the pairs `{x, T - x}` avoiding `D ∪ (T - D)`,
the part `F` of `D` not hit by the reflection, and the rest `R` around `T`. -/
theorem asmb (T : ℤ) (t : ℕ) (hT : T = 3 ^ t) (j : ℤ) (hj : 0 ≤ j) (D Tri : FS)
    (hD : ∀ x ∈ D, 1 ≤ x ∧ x ≤ T - 1)
    (hTri : ∀ x ∈ Tri, (T + 1 ≤ x ∧ x ≤ T + j) ∨ (1 ≤ x ∧ x ≤ T - 1 ∧ T - x ∈ D))
    (hR : G ((insert T (Icc (T + 1) (T + j) ∪ rf T D)) \ Tri))
    (hF : G (D.filter (fun x => T - x ∉ D))) :
    G (Icc 1 (T + j) \ Tri) := by
  have hT1 : 1 ≤ T := by rw [hT]; exact one_le_pow₀ (by norm_num)
  set E := (Icc 1 (T - 1)).filter (fun x => x ∉ D ∧ T - x ∉ D) with hE
  have hEg : G E := by
    refine go T t hT E.card E rfl ?_
    intro x hx
    simp only [hE, mem_filter, mem_Icc] at hx ⊢
    refine ⟨by omega, by omega, ⟨by omega, by omega⟩, ?_, ?_⟩
    · exact hx.2.2
    · rw [sub_sub_cancel]; exact hx.2.1
  have heq : Icc 1 (T + j) \ Tri = E ∪ (D.filter (fun x => T - x ∉ D) ∪
      ((insert T (Icc (T + 1) (T + j) ∪ rf T D)) \ Tri)) := by
    ext x
    have a1 := hD x
    have a2 := hD (T - x)
    have a3 := hTri x
    simp only [mem_sdiff, mem_Icc, mem_union, mem_filter, mem_insert, rf, hE]
    by_cases p1 : x ∈ D <;> by_cases p2 : T - x ∈ D <;> by_cases p3 : x ∈ Tri <;>
      simp only [p1, p2, p3, true_implies, false_implies, not_true_eq_false,
        not_false_eq_true, and_true, and_false, or_false, false_or, or_true, true_or,
        iff_true, false_iff] at a1 a2 a3 ⊢ <;> omega
  rw [heq]
  refine G.union hEg (G.union hF hR ?_) ?_
  · rw [disjoint_left]
    intro x hx hx'
    simp only [mem_filter] at hx
    simp only [mem_sdiff, mem_insert, mem_union, mem_Icc, rf, mem_filter] at hx'
    have := hD x hx.1
    rcases hx'.1 with h | h | h
    · omega
    · omega
    · exact hx.2 h.2
  · rw [disjoint_left]
    intro x hx hx'
    simp only [hE, mem_filter, mem_Icc] at hx
    simp only [mem_union, mem_filter, mem_sdiff, mem_insert, mem_Icc, rf] at hx'
    rcases hx' with h | ⟨h | h | h, _⟩
    · exact hx.2.1 h.1
    · omega
    · omega
    · exact hx.2.2 h.2

/-- The case `j = 2`. -/
theorem ct (T : ℤ) (t : ℕ) (hT : T = 3 ^ t) (h9 : 9 ≤ T) :
    G (Icc 1 (T + 2) \ {T + 2 - 1, T + 2, T - 2 * 2 + 1}) := by
  refine asmb T t hT 2 (by norm_num) {3} _ ?_ ?_ ?_ ?_
  · intro x hx; simp only [mem_singleton] at hx; omega
  · intro x hx; simp only [mem_insert, mem_singleton] at hx ⊢; omega
  · have : (insert T (Icc (T + 1) (T + 2) ∪ rf T {3})) \ {T + 2 - 1, T + 2, T - 2 * 2 + 1} =
        {T} := by
      ext x; simp only [mem_sdiff, mem_insert, mem_union, mem_Icc, rf, mem_filter,
        mem_singleton]; omega
    rw [this]; exact G.single T t hT
  · have : ({3} : FS).filter (fun x => T - x ∉ ({3} : FS)) = {3} := by
      ext x; simp only [mem_filter, mem_singleton]; omega
    rw [this]; exact G.single 3 1 (by norm_num)

/-- The cases B and A1: offsets `(j - 1, j, -(2j - 1))` and Lemma 1 on `[-(j - 2), j - 2]`. -/
theorem cb (T : ℤ) (t : ℕ) (hT : T = 3 ^ t) (j : ℤ) (hj : 5 ≤ j) (hj3 : j % 3 = 2)
    (hjT : 2 * j + 1 ≤ T)
    (hF : G ((insert (2 * j - 1) (Icc 1 (j - 2))).filter
      (fun x => T - x ∉ insert (2 * j - 1) (Icc 1 (j - 2))))) :
    G (Icc 1 (T + j) \ {T + j - 1, T + j, T - 2 * j + 1}) := by
  refine asmb T t hT j (by omega) _ _ ?_ ?_ ?_ hF
  · intro x hx; simp only [mem_insert, mem_Icc] at hx; omega
  · intro x hx; simp only [mem_insert, mem_singleton, mem_Icc] at hx ⊢; omega
  · have : (insert T (Icc (T + 1) (T + j) ∪ rf T (insert (2 * j - 1) (Icc 1 (j - 2))))) \
        {T + j - 1, T + j, T - 2 * j + 1} = (Icc (-(j - 2)) (j - 2)).image (fun x => T + 1 * x) := by
      ext x
      simp only [mem_sdiff, mem_insert, mem_union, mem_Icc, rf, mem_filter, mem_singleton,
        mem_image]
      constructor
      · intro h; exact ⟨x - T, by omega, by omega⟩
      · rintro ⟨y, hy, rfl⟩; omega
    rw [this]
    exact (zi (j - 2) (by omega) (by omega)).good T 1 t hT one_ne_zero

end GN


open Finset

namespace GN

section Pairing

variable {σ : ℤ → ℤ} {K : ℤ}

theorem pd (hinv : ∀ x ∈ Icc 1 K, σ (σ x) = x)
    {z w : ℤ} (hz : z ∈ S0 σ K) (hw : w ∈ S0 σ K) (hzw : z ≠ w) :
    z ≠ σ w ∧ σ z ≠ w ∧ σ z ≠ σ w := by
  simp only [S0, mem_filter] at hz hw
  have iz := hinv z hz.1
  have iw := hinv w hw.1
  refine ⟨?_, ?_, ?_⟩
  · intro h
    have : σ z = w := by rw [h, iw]
    omega
  · intro h
    have : σ w = z := by rw [← h, iz]
    omega
  · intro h
    have : σ (σ z) = σ (σ w) := by rw [h]
    rw [iz, iw] at this
    exact hzw this

/-- The zero-sum triples `(e + z, e + σ z, -(2e + z + σ z))` attached to the pairs. -/
noncomputable def top (σ : ℤ → ℤ) (K e : ℤ) : FS :=
  (S0 σ K).biUnion (fun z => {e + z, e + σ z, -(2 * e + z + σ z)})

theorem top_zs (hmem : ∀ x ∈ Icc 1 K, σ x ∈ Icc 1 K) (hinv : ∀ x ∈ Icc 1 K, σ (σ x) = x)
    (hinj : ∀ x ∈ Icc 1 K, ∀ y ∈ Icc 1 K, x < σ x → y < σ y → x + σ x = y + σ y → x = y)
    (e : ℤ) (he : 0 ≤ e) : Z (top σ K e) := by
  refine Z.biUnion _ _ ?_ ?_
  · intro z hz
    simp only [S0, mem_filter] at hz
    have m := hmem z hz.1
    simp only [mem_Icc] at hz m
    exact Z.triple (by omega) (by omega) (by omega) (by ring)
  · intro z hz w hw hzw
    have hz' : z ∈ S0 σ K := hz
    have hw' : w ∈ S0 σ K := hw
    obtain ⟨d1, d2, d3⟩ := pd hinv hz' hw' hzw
    simp only [S0, mem_filter] at hz' hw'
    have hs : z + σ z ≠ w + σ w := fun h => hzw (hinj z hz'.1 w hw'.1 hz'.2 hw'.2 h)
    have m1 := hmem z hz'.1
    have m2 := hmem w hw'.1
    simp only [mem_Icc] at hz' hw' m1 m2
    simp only [Function.onFun]
    rw [disjoint_left]
    intro x hx hx'
    simp only [mem_insert, mem_singleton] at hx hx'
    omega

theorem top_eq (hmem : ∀ x ∈ Icc 1 K, σ x ∈ Icc 1 K) (hinv : ∀ x ∈ Icc 1 K, σ (σ x) = x)
    (hne : ∀ x ∈ Icc 1 K, σ x ≠ x) (e : ℤ) :
    top σ K e = Icc (e + 1) (e + K) ∪ (S0 σ K).image (fun z => -(2 * e + z + σ z)) := by
  ext y
  simp only [top, mem_biUnion, mem_union, mem_Icc, mem_image, mem_insert, mem_singleton]
  constructor
  · rintro ⟨z, hz, h⟩
    have hz' := hz
    simp only [S0, mem_filter] at hz'
    have m := hmem z hz'.1
    simp only [mem_Icc] at hz' m
    rcases h with h | h | h
    · left; omega
    · left; omega
    · right; exact ⟨z, hz, h.symm⟩
  · rintro (⟨h1, h2⟩ | ⟨z, hz, rfl⟩)
    · have hw : y - e ∈ Icc 1 K := by simp only [mem_Icc]; omega
      have m := hmem _ hw
      have iv := hinv _ hw
      have nv := hne _ hw
      by_cases hlt : y - e < σ (y - e)
      · exact ⟨y - e, by simp only [S0, mem_filter]; exact ⟨hw, hlt⟩, Or.inl (by ring)⟩
      · refine ⟨σ (y - e), ?_, Or.inr (Or.inl (by rw [iv]; ring))⟩
        simp only [S0, mem_filter]
        refine ⟨m, ?_⟩
        rw [iv]; omega
    · exact ⟨z, hz, Or.inr (Or.inr rfl)⟩

end Pairing

/-- The case A2: `j` in the upper half of its level `p - 1`, `P = 3^p`, `3P ≤ T`. -/
theorem ca (T : ℤ) (t : ℕ) (hT : T = 3 ^ t) (P : ℤ) (p : ℕ) (hP : P = 3 ^ p) (hp : 1 ≤ p)
    (hTP : T = 3 * P ∨ 9 * P ≤ T) (j : ℤ) (hj3 : j % 3 = 2) (hjlo : P + 1 ≤ 2 * j)
    (hjhi : j ≤ P - 1) (hlow : G (Icc 1 (P - 1 - j))) :
    G (Icc 1 (T + j) \ {T + j - 1, T + j, T - 2 * j + 1}) := by
  have hP2 : P % 2 = 1 := hP ▸ t1 p
  have hP3 : P % 3 = 0 := hP ▸ t3 p hp
  obtain ⟨c, hc⟩ : ∃ c, P = 2 * c + 1 := ⟨P / 2, by omega⟩
  set N := j - c with hN
  set K := 2 * N - 2 with hK
  set e := P - 1 - j with he
  obtain ⟨σ, hmem, hinv, hne, hinj, hZS, hev⟩ := gadget_exists N (by omega) (by omega)
  rw [← hK] at hmem hinv hne hinj hZS hev
  set Δ := insert (2 * N - 2) ((S0 σ K).image (fun z => z + σ z - (2 * N + 1))) with hΔ
  set S := Δ.image (fun x => P + 1 * x) with hS
  set D := Icc 1 e ∪ S with hD
  -- bounds on the elements of Δ
  have hΔb : ∀ δ ∈ Δ, 2 - 2 * N ≤ δ ∧ δ ≤ 2 * N - 2 ∧ (0 < δ → δ % 2 = 0) := by
    intro δ hδ
    rw [hΔ, mem_insert] at hδ
    rcases hδ with rfl | hδ
    · omega
    · obtain ⟨z, hz, rfl⟩ := mem_image.1 hδ
      have h1 := hev z hz
      simp only [S0, mem_filter] at hz
      have m := hmem z hz.1
      simp only [mem_Icc] at hz m
      omega
  have hSmem : ∀ y, y ∈ S → ∃ δ ∈ Δ, y = P + δ := by
    intro y hy
    obtain ⟨δ, hδ, rfl⟩ := mem_image.1 hy
    exact ⟨δ, hδ, by ring⟩
  have hTP' : 3 * P ≤ T := by omega
  have hP3' : 3 ≤ P := by rw [hP]; exact le_self_pow₀ (by norm_num) (by omega)
  refine asmb T t hT j (by omega) D _ ?_ ?_ ?_ ?_
  · -- D ⊆ [1, T - 1]
    intro x hx
    rw [hD, mem_union] at hx
    rcases hx with hx | hx
    · simp only [mem_Icc] at hx; omega
    · obtain ⟨δ, hδ, rfl⟩ := hSmem x hx
      have := hΔb δ hδ
      omega
  · -- the special triple
    intro x hx
    simp only [mem_insert, mem_singleton] at hx
    rcases hx with rfl | rfl | rfl
    · left; omega
    · left; omega
    · right
      refine ⟨by omega, by omega, ?_⟩
      rw [hD, mem_union]
      right
      rw [hS, mem_image]
      exact ⟨2 * N - 2, by rw [hΔ]; exact mem_insert_self _ _, by omega⟩
  · -- the rest around `T`
    have hR : (insert T (Icc (T + 1) (T + j) ∪ rf T D)) \ {T + j - 1, T + j, T - 2 * j + 1} =
        (Icc (-e) e ∪ top σ K e).image (fun x => T + 1 * x) := by
      rw [top_eq hmem hinv hne]
      ext x
      simp only [mem_sdiff, mem_insert, mem_union, mem_Icc, rf, mem_filter, mem_singleton,
        mem_image]
      constructor
      · rintro ⟨h1, h2⟩
        rcases h1 with rfl | ⟨a1, a2⟩ | ⟨⟨c1, c2⟩, hx⟩
        · exact ⟨0, Or.inl ⟨by omega, by omega⟩, by ring⟩
        · exact ⟨x - T, by omega, by ring⟩
        · rw [hD, mem_union, mem_Icc] at hx
          rcases hx with hx | hx
          · exact ⟨x - T, Or.inl ⟨by omega, by omega⟩, by ring⟩
          · obtain ⟨δ, hδ, hδe⟩ := hSmem _ hx
            rw [hΔ, mem_insert] at hδ
            rcases hδ with rfl | hδ
            · exfalso; omega
            · obtain ⟨z, hz, rfl⟩ := mem_image.1 hδ
              exact ⟨x - T, Or.inr (Or.inr ⟨z, hz, by omega⟩), by ring⟩
      · rintro ⟨a, ha, rfl⟩
        rcases ha with ⟨a1, a2⟩ | ⟨a1, a2⟩ | ⟨z, hz, rfl⟩
        · refine ⟨?_, by omega⟩
          rcases (by omega : a = 0 ∨ 0 < a ∨ a < 0) with h | h | h
          · left; omega
          · right; left; omega
          · right; right
            refine ⟨⟨by omega, by omega⟩, ?_⟩
            rw [hD, mem_union, mem_Icc]
            left; omega
        · exact ⟨Or.inr (Or.inl ⟨by omega, by omega⟩), by omega⟩
        · have hz' := hz
          simp only [S0, mem_filter] at hz'
          have m := hmem z hz'.1
          simp only [mem_Icc] at hz' m
          refine ⟨Or.inr (Or.inr ⟨⟨by omega, by omega⟩, ?_⟩), by omega⟩
          rw [hD, mem_union]
          right
          rw [hS, mem_image]
          refine ⟨z + σ z - (2 * N + 1), ?_, by omega⟩
          rw [hΔ]
          exact mem_insert_of_mem (mem_image_of_mem _ hz)
    rw [hR]
    refine Z.good ?_ T 1 t hT one_ne_zero
    refine Z.union (zi e (by omega) (by omega)) (top_zs hmem hinv hinj e (by omega)) ?_
    rw [top_eq hmem hinv hne, disjoint_left]
    intro x hx hx'
    simp only [mem_Icc, mem_union, mem_image] at hx hx'
    rcases hx' with h | ⟨z, hz, rfl⟩
    · omega
    · simp only [S0, mem_filter] at hz
      have m := hmem z hz.1
      simp only [mem_Icc] at hz m
      omega
  · -- `D` meets its reflection nowhere, and is good
    have hfilt : D.filter (fun x => T - x ∉ D) = D := by
      refine filter_true_of_mem ?_
      intro x hx hx'
      rw [hD, mem_union] at hx hx'
      rcases hx with hx | hx <;> rcases hx' with hx' | hx'
      · simp only [mem_Icc] at hx hx'; omega
      · simp only [mem_Icc] at hx
        obtain ⟨δ, hδ, hδe⟩ := hSmem _ hx'
        have := hΔb δ hδ
        omega
      · simp only [mem_Icc] at hx'
        obtain ⟨δ, hδ, hδe⟩ := hSmem _ hx
        have := hΔb δ hδ
        omega
      · obtain ⟨δ, hδ, hδe⟩ := hSmem _ hx
        obtain ⟨δ', hδ', hδe'⟩ := hSmem _ hx'
        have h1 := hΔb δ hδ
        have h2 := hΔb δ' hδ'
        omega
    rw [hfilt, hD]
    refine G.union hlow (hZS.good P 1 p hP one_ne_zero) ?_
    rw [disjoint_left]
    intro x hx hx'
    obtain ⟨δ, hδ, rfl⟩ := hSmem _ hx'
    have := hΔb δ hδ
    simp only [mem_Icc] at hx
    omega

end GN


open Finset

namespace GN

theorem el (n : ℤ) (h : 1 ≤ n) : ∃ t : ℕ, (3 : ℤ) ^ t ≤ n ∧ n < 3 ^ (t + 1) := by
  obtain ⟨m, rfl⟩ : ∃ m : ℕ, n = m := ⟨n.toNat, by omega⟩
  have hm : m ≠ 0 := by omega
  refine ⟨Nat.log 3 m, ?_, ?_⟩
  · have := Nat.pow_log_le_self 3 hm
    exact_mod_cast this
  · have := Nat.lt_pow_succ_log_self (by norm_num : 1 < 3) m
    exact_mod_cast this

theorem pow3_mono {a b : ℕ} (h : a ≤ b) : (3 : ℤ) ^ a ≤ 3 ^ b :=
  pow_le_pow_right₀ (by norm_num) h

theorem pow3_lt {a b : ℕ} (h : (3 : ℤ) ^ a < 3 ^ b) : a < b :=
  (pow_lt_pow_iff_right₀ (by norm_num)).1 h

theorem lu (n : ℤ) (a b : ℕ) (ha1 : (3 : ℤ) ^ a ≤ n) (ha2 : n < 3 ^ (a + 1))
    (hb1 : (3 : ℤ) ^ b ≤ n) (hb2 : n < 3 ^ (b + 1)) : a = b := by
  have h1 : a < b + 1 := pow3_lt (lt_of_le_of_lt ha1 hb2)
  have h2 : b < a + 1 := pow3_lt (lt_of_le_of_lt hb1 ha2)
  omega

/-- The invariant: for `n = 3^t + j` with `j ≡ 2 (mod 3)` and `2 ≤ j ≤ (3^t - 1)/2`,
the set `[1, n]` minus the triple `{n - 1, n, 3^(t+1) - 2n + 1}` is good. -/
def H (n : ℤ) : Prop :=
  ∀ t : ℕ, 1 ≤ t → (3 : ℤ) ^ t + 2 ≤ n → 2 * n + 1 ≤ 3 ^ (t + 1) → n % 3 = 2 →
    G (Icc 1 n \ {n - 1, n, 3 ^ (t + 1) - 2 * n + 1})

theorem ma (m : ℕ) : G (Icc 1 (m : ℤ)) ∧ H m := by
  induction m using Nat.strong_induction_on with
  | _ m IH =>
  have IH' : ∀ k : ℤ, 0 ≤ k → k < m → G (Icc 1 k) ∧ H k := by
    intro k h0 h1
    have := IH k.toNat (by omega)
    rwa [Int.toNat_of_nonneg h0] at this
  set n : ℤ := (m : ℤ) with hn
  have hn0 : 0 ≤ n := by omega
  -- small cases
  by_cases hsmall : n ≤ 2
  · have hH : H n := by
      intro t ht h1
      have : (1 : ℤ) ≤ 3 ^ t := one_le_pow₀ (by norm_num)
      omega
    refine ⟨?_, hH⟩
    rcases (by omega : n = 0 ∨ n = 1 ∨ n = 2) with h | h | h
    · rw [h]; simpa using G.empty
    · rw [h]; simpa using G.single 1 0 (by norm_num)
    · rw [h]
      have : Icc (1 : ℤ) 2 = {1, 2} := by ext x; simp only [mem_Icc, mem_insert, mem_singleton]; omega
      rw [this]; exact G.pair 1 2 1 (by norm_num) (by norm_num)
  push Not at hsmall
  obtain ⟨t, ht1, ht2⟩ := el n (by omega)
  set T : ℤ := 3 ^ t with hT
  have hT3 : (3 : ℤ) ^ (t + 1) = 3 * T := by rw [hT]; ring
  have htpos : 1 ≤ t := by
    by_contra h
    have : t = 0 := by omega
    rw [this] at ht2; norm_num at ht2; omega
  have hTodd : T % 2 = 1 := t1 t
  have hTm3 : T % 3 = 0 := t3 t htpos
  have hT3le : 3 ≤ T := by rw [hT]; exact le_self_pow₀ (by norm_num) (by omega)
  -- `H n` holds vacuously outside the lower-half class `2 (mod 3)`
  have hvac : ¬ (T + 2 ≤ n ∧ 2 * n + 1 ≤ 3 * T ∧ n % 3 = 2) → H n := by
    intro hnot t' ht' h1 h2 h3
    have : t' = t := by
      have hle : (3 : ℤ) ^ t' ≤ n := by omega
      have hlt : n < 3 ^ (t' + 1) := by omega
      exact lu n t' t hle hlt ht1 ht2
    subst this
    exact absurd ⟨h1, by omega, h3⟩ hnot
  by_cases hnT : n = T
  · -- `n = 3^t`
    refine ⟨?_, hvac (by omega)⟩
    have hset : Icc 1 n = Icc 1 (T - 1) ∪ {T} := by
      ext x; simp only [mem_Icc, mem_union, mem_singleton]; omega
    rw [hset]
    refine G.union (IH' (T - 1) (by omega) (by omega)).1 (G.single T t hT) ?_
    simp
  by_cases hup : 3 * T + 1 ≤ 2 * n
  · -- upper half: pairs `{x, 3^(t+1) - x}`
    refine ⟨?_, hvac (by omega)⟩
    have hset : Icc 1 n = Icc 1 (3 * T - 1 - n) ∪ Icc (3 * T - 1 - n + 1) (3 * T - 1 - (3 * T - 1 - n)) := by
      ext x; simp only [mem_Icc, mem_union]; omega
    rw [hset]
    refine G.union (IH' (3 * T - 1 - n) (by omega) (by omega)).1 ?_ ?_
    · refine gs (3 * T) (t + 1) hT3.symm ((2 * n - 3 * T + 1) / 2).toNat _ ?_
      omega
    · rw [disjoint_left]; intro x hx hx'; simp only [mem_Icc] at hx hx'; omega
  -- lower half
  set j := n - T with hj
  have hj1 : 1 ≤ j := by omega
  have hj2 : 2 * j + 1 ≤ T := by omega
  by_cases hj3 : j % 3 ≠ 2
  · refine ⟨?_, hvac (by omega)⟩
    have hset : Icc 1 n = Icc 1 (T - j - 1) ∪ (Icc (-j) j).image (fun x => T + 1 * x) := by
      ext x
      simp only [mem_Icc, mem_union, mem_image]
      constructor
      · intro h
        by_cases hx : x ≤ T - j - 1
        · left; omega
        · right; exact ⟨x - T, by omega, by ring⟩
      · rintro (h | ⟨y, hy, rfl⟩) <;> omega
    rw [hset]
    refine G.union (IH' (T - j - 1) (by omega) (by omega)).1
      ((zi j (by omega) hj3).good T 1 t hT one_ne_zero) ?_
    rw [disjoint_left]
    intro x hx hx'
    simp only [mem_Icc, mem_image] at hx hx'
    obtain ⟨y, hy, rfl⟩ := hx'
    omega
  push Not at hj3
  -- the class `j ≡ 2 (mod 3)`: first the invariant
  have hTri : G (Icc 1 (T + j) \ {T + j - 1, T + j, T - 2 * j + 1}) := by
    by_cases hj2' : j = 2
    · have h9 : 9 ≤ T := by
        have : 2 ≤ t := by
          by_contra h
          have : t = 1 := by omega
          rw [hT, this] at hj2; omega
        have := pow3_mono this
        rw [hT]; norm_num at this ⊢; linarith
      rw [hj2']
      exact ct T t hT h9
    have hj5 : 5 ≤ j := by omega
    rcases lt_trichotomy (3 * j) T with hA | hE | hB
    · -- case A: `3j < 3^t`
      obtain ⟨u, hu1, hu2⟩ := el j (by omega)
      have hu : 1 ≤ u := by
        by_contra h
        have : u = 0 := by omega
        rw [this] at hu2; norm_num at hu2; omega
      have hU3 : (3 : ℤ) ^ (u + 1) = 3 * 3 ^ u := by ring
      have hUm3 : (3 : ℤ) ^ u % 3 = 0 := t3 u hu
      have hUodd : (3 : ℤ) ^ (u + 1) % 2 = 1 := t1 (u + 1)
      by_cases hA1 : 2 * j + 1 ≤ 3 ^ (u + 1)
      · -- case A1: `j` in the lower half of its level
        refine cb T t hT j hj5 hj3 hj2 ?_
        have hHj := (IH' j (by omega) (by omega)).2 u hu (by omega) hA1 hj3
        have hfilt : (insert (2 * j - 1) (Icc 1 (j - 2))).filter
            (fun x => T - x ∉ insert (2 * j - 1) (Icc 1 (j - 2))) =
            (Icc 1 j \ {j - 1, j, 3 ^ (u + 1) - 2 * j + 1}) ∪
              {3 ^ (u + 1) - 2 * j + 1, 2 * j - 1} := by
          ext x
          simp only [mem_filter, mem_insert, mem_Icc, mem_union, mem_sdiff, mem_singleton]
          omega
        rw [hfilt]
        refine G.union hHj (G.pair _ _ (u + 1) (by omega) (by ring)) ?_
        rw [disjoint_left]
        intro x hx hx'
        simp only [mem_sdiff, mem_Icc, mem_insert, mem_singleton] at hx hx'
        omega
      · -- case A2: `j` in the upper half of its level
        have hut : u + 1 < t := by
          apply pow3_lt
          rw [← hT]; omega
        have hTP : T = 3 * 3 ^ (u + 1) ∨ 9 * 3 ^ (u + 1) ≤ T := by
          rcases (by omega : t = u + 2 ∨ u + 3 ≤ t) with h | h
          · left; rw [hT, h]; ring
          · right
            have := pow3_mono h
            have e : (3 : ℤ) ^ (u + 3) = 9 * 3 ^ (u + 1) := by ring
            rw [hT]; linarith
        exact ca T t hT (3 ^ (u + 1)) (u + 1) rfl (by omega) hTP j hj3 (by omega) (by omega)
          (IH' (3 ^ (u + 1) - 1 - j) (by omega) (by omega)).1
    · -- `3j = 3^t` is impossible
      exfalso
      obtain ⟨s, hs⟩ : ∃ s, t = s + 1 := ⟨t - 1, by omega⟩
      have h' : T = 3 * 3 ^ s := by rw [hT, hs]; ring
      by_cases hs0 : s = 0
      · rw [hs0] at h'; omega
      · have := t3 s (by omega)
        omega
    · -- case B: `3j > 3^t`
      refine cb T t hT j hj5 hj3 hj2 ?_
      obtain ⟨s, hs⟩ : ∃ s, t = s + 1 := ⟨t - 1, by omega⟩
      have h' : T = 3 * 3 ^ s := by rw [hT, hs]; ring
      have hs1 : 1 ≤ s := by
        by_contra h
        have : s = 0 := by omega
        rw [this] at h'; omega
      have hsm3 := t3 s hs1
      have hs' : (3 : ℤ) ^ (s + 1) = 3 * 3 ^ s := by ring
      have hHj := (IH' j (by omega) (by omega)).2 s hs1 (by omega) (by omega) hj3
      have hfilt : (insert (2 * j - 1) (Icc 1 (j - 2))).filter
          (fun x => T - x ∉ insert (2 * j - 1) (Icc 1 (j - 2))) =
          Icc 1 j \ {j - 1, j, 3 ^ (s + 1) - 2 * j + 1} := by
        ext x
        simp only [mem_filter, mem_insert, mem_Icc, mem_sdiff, mem_singleton]
        omega
      rw [hfilt]
      exact hHj
  -- conclusion for `n = 3^t + j`, `j ≡ 2 (mod 3)`
  have hTn : Icc 1 (T + j) = Icc 1 n := by rw [hj]; ring_nf
  rw [hTn] at hTri
  have hsub : ({T + j - 1, T + j, T - 2 * j + 1} : FS) ⊆ Icc 1 n := by
    intro x hx; simp only [mem_insert, mem_singleton, mem_Icc] at hx ⊢; omega
  refine ⟨?_, ?_⟩
  · rw [← sdiff_union_of_subset hsub]
    refine G.union hTri (G.triple _ _ _ (t + 1) (by omega) (by omega) (by omega)
      (by rw [hT3]; ring)) sdiff_disjoint
  · intro t' ht' h1 h2 h3
    have : t' = t := by
      have hle : (3 : ℤ) ^ t' ≤ n := by omega
      have hlt : n < 3 ^ (t' + 1) := by omega
      exact lu n t' t hle hlt ht1 ht2
    subst this
    have e : ({n - 1, n, 3 ^ (t' + 1) - 2 * n + 1} : FS) =
        {T + j - 1, T + j, T - 2 * j + 1} := by
      ext x; simp only [mem_insert, mem_singleton]; omega
    rw [e]; exact hTri

/-- **Gurvich–Naumova Conjecture 1.** For every `n`, the set `{1, …, n}` has a partition into
parts of at most three elements, each with sum a power of three. -/
theorem gi (n : ℕ) : G (Icc 1 (n : ℤ)) := (ma n).1

/-- Decompose a good set into its admissible parts. -/
theorem G.parts {S : FS} (h : G S) :
    ∃ Q : Finset (FS), (∀ s ∈ Q, s.Nonempty ∧ Adm s) ∧
      (Q : Set (FS)).PairwiseDisjoint id ∧ Q.biUnion id = S := by
  induction h with
  | empty => exact ⟨∅, by simp, by simp, by simp⟩
  | part hs =>
    rename_i s
    refine ⟨{s}, ?_, by simp, by simp⟩
    intro u hu
    rw [mem_singleton] at hu
    subst hu
    refine ⟨?_, hs⟩
    obtain ⟨_, k, hk⟩ := hs
    by_contra hne
    rw [not_nonempty_iff_eq_empty] at hne
    rw [hne, sum_empty] at hk
    exact absurd hk.symm (pow_ne_zero _ (by norm_num))
  | @union A B _ _ hd ihA ihB =>
    obtain ⟨QA, hA1, hA2, hA3⟩ := ihA
    obtain ⟨QB, hB1, hB2, hB3⟩ := ihB
    refine ⟨QA ∪ QB, ?_, ?_, ?_⟩
    · intro s hs
      rcases mem_union.1 hs with h | h
      · exact hA1 s h
      · exact hB1 s h
    · rw [coe_union]
      refine hA2.union hB2 ?_
      intro a ha b hb _
      have haA : a ⊆ A := by rw [← hA3]; exact subset_biUnion_of_mem id (mem_coe.1 ha)
      have hbB : b ⊆ B := by rw [← hB3]; exact subset_biUnion_of_mem id (mem_coe.1 hb)
      exact Disjoint.mono haA hbB hd
    · rw [union_biUnion, hA3, hB3]

/-- **Gurvich–Naumova Conjecture 1** (arXiv:2508.00946). For every `n`, the set
`{1, …, n}` has a partition into parts of at most three elements, the sum of each part
being a power of three. -/
theorem gn (n : ℕ) :
    ∃ P : Finpartition (Finset.Icc 1 n),
      ∀ s ∈ P.parts, s.card ≤ 3 ∧ ∃ k : ℕ, ∑ x ∈ s, x = 3 ^ k := by
  obtain ⟨Q, hQ1, hQ2, hQ3⟩ := (gi n).parts
  have hpos : ∀ s ∈ Q, ∀ x ∈ s, 1 ≤ x ∧ x ≤ n := by
    intro s hs x hx
    have : x ∈ Q.biUnion id := mem_biUnion.2 ⟨s, hs, hx⟩
    rw [hQ3, mem_Icc] at this
    exact this
  have hinj : ∀ s ∈ Q, Set.InjOn Int.toNat (s : Set ℤ) := by
    intro s hs x hx y hy hxy
    have := hpos s hs x hx
    have := hpos s hs y hy
    omega
  refine ⟨{ parts := Q.image (fun s => s.image Int.toNat)
            supIndep := ?_
            sup_parts := ?_
            bot_notMem := ?_ }, ?_⟩
  · rw [Finset.supIndep_iff_pairwiseDisjoint]
    intro a ha b hb hab
    simp only [coe_image, Set.mem_image, mem_coe] at ha hb
    obtain ⟨s, hs, rfl⟩ := ha
    obtain ⟨u, hu, rfl⟩ := hb
    have hsu : s ≠ u := fun h => hab (h ▸ rfl)
    have hd : Disjoint s u := hQ2 hs hu hsu
    simp only [Function.onFun, id]
    rw [disjoint_left]
    intro y hy hy'
    simp only [mem_image] at hy hy'
    obtain ⟨x, hx, rfl⟩ := hy
    obtain ⟨x', hx', hxx⟩ := hy'
    have := hpos s hs x hx
    have := hpos u hu x' hx'
    have : x' = x := by omega
    subst this
    exact disjoint_left.1 hd hx hx'
  · ext y
    simp only [mem_sup, mem_image, id, mem_Icc]
    constructor
    · rintro ⟨t, ⟨s, hs, rfl⟩, hy⟩
      simp only [mem_image] at hy
      obtain ⟨x, hx, rfl⟩ := hy
      have := hpos s hs x hx
      omega
    · intro hy
      have : (y : ℤ) ∈ Q.biUnion id := by rw [hQ3, mem_Icc]; omega
      obtain ⟨s, hs, hys⟩ := mem_biUnion.1 this
      exact ⟨s.image Int.toNat, ⟨s, hs, rfl⟩, mem_image.2 ⟨y, hys, by simp⟩⟩
  · simp only [mem_image, not_exists, not_and]
    intro s hs he
    obtain ⟨x, hx⟩ := (hQ1 s hs).1
    have : x.toNat ∈ s.image Int.toNat := mem_image_of_mem _ hx
    rw [he] at this
    simp at this
  · intro t ht
    simp only [mem_image] at ht
    obtain ⟨s, hs, rfl⟩ := ht
    obtain ⟨_, hadm⟩ := hQ1 s hs
    obtain ⟨hcard, k, hk⟩ := hadm
    refine ⟨(card_image_le).trans hcard, k, ?_⟩
    rw [sum_image (hinj s hs)]
    have hcast : ((∑ x ∈ s, x.toNat : ℕ) : ℤ) = ∑ x ∈ s, x := by
      push_cast
      refine sum_congr rfl ?_
      intro x hx
      have := hpos s hs x hx
      omega
    have : ((∑ x ∈ s, x.toNat : ℕ) : ℤ) = ((3 ^ k : ℕ) : ℤ) := by rw [hcast, hk]; push_cast; ring
    exact_mod_cast this

end GN


theorem OMA.solution : type_of% @OMA.S_arxiv_2508_00946.main := by
  intro n _
  exact GN.gn n
