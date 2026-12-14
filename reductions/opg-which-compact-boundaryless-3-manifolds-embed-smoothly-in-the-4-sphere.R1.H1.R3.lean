-- Credit: @MBimrose
import OMAReductions.R_opg_which_compact_boundaryless_3_manifolds_embed_smoothly_in_the_4_sphere_R1

/-!
# Reduction R3 of the row `opg-which-compact-boundaryless-3-manifolds-embed-smoothly-in-the-4-sphere.R1.H1`

The target is `OMA.R_opg_which_compact_boundaryless_3_manifolds_embed_smoothly_in_the_4_sphere_R1.H1`,
the existence of a `±1` orientation mask for a closed 3-manifold code that embeds smoothly into `S⁴`.
This file proves it from four hypotheses, each a separate classical statement about a different
subject, so that every one of them can be discharged by its own future Mathlib layer:

* `H1` (**invariance of domain**, the smallest and most reusable piece): an injective continuous map
  from an open subset of `Euclidean n` into `Euclidean n` has open image. No manifolds, no
  orientability, no triangulations.
* `H2` (**the Jordan-Brouwer deduction**): invariance of domain implies that a closed 3-manifold that
  embeds smoothly and codimension-one into `S⁴` has a complement in `S⁴` with two connected
  components. Pure topology: the argument, not the input theorem.
* `H3` (**two-sided implies orientable**): for a closed 3-manifold whose smooth embedding into `S⁴`
  has a two-component complement, the realisation is smoothly orientable (the normal line bundle is
  trivial, so a tubular neighbourhood is a product, and a hypersurface whose normal bundle is trivial
  is orientable).
* `H4` (**orientability implies balance**): for a closed triangulated 3-manifold that embeds
  smoothly into `S⁴`, orientability of the realisation implies the `F₂`-balance of the signed dual
  graph of the code. (Restricted to embeddable codes, which `main` has in scope, so `H4` is weaker
  than the unrestricted statement and still sufficient.)

`main` takes the four implications and produces the parent's `H1`. In addition the combinatorial
core is proved in this file with no hypothesis at all: the parent `H1`'s mask condition is the
existence of a mask, and a mask exists if and only if every closed walk of the signed dual graph has
even parity (sections 2 and 4).

Nothing in this file is incomplete.
-/

namespace OMA.R_opg_which_compact_boundaryless_3_manifolds_embed_smoothly_in_the_4_sphere_R1_H1_R3

open OMA.S_opg_which_compact_boundaryless_3_manifolds_embed_smoothly_in_the_4_sphere
open Manifold
open scoped BigOperators ContDiff Manifold

/-! ## 2. The parent `H1`'s mask condition is `F₂`-balance of the signed dual graph -/

/-- The tetrahedron at index `i` of `code` (`[]` out of range, as `List.getD`). -/
private def tet (code : TriangulationCode) (i : ℕ) : List ℕ := code.2.getD i []

/-- The face of a tetrahedron opposite position `p`, as written in the reduction. -/
private def faceAt (t : List ℕ) (p : ℕ) : List ℕ := t.take p ++ t.drop (p + 1)

/-- `p` is an odd position of a tetrahedron. -/
private def isOddIdx (p : ℕ) : Bool := decide (p % 2 = 1)

/-- The `i`-th binary digit of `mask`. -/
private def bit (mask : ℕ) (i : ℕ) : Bool := decide ((mask / 2 ^ i) % 2 = 1)

/-- The sign `s₁` the reduction attaches to position `p` of tetrahedron `i`. -/
private def signAt (mask : ℕ) (i p : ℕ) : Bool := bit mask i != isOddIdx p

/-- `MaskWorks code mask`: the whole inner condition of `H1` for one mask, verbatim. -/
private def MaskWorks (code : TriangulationCode) (mask : ℕ) : Prop :=
  ∀ i < code.2.length, ∀ j < code.2.length,
    let t₁ := code.2.getD i []
    let t₂ := code.2.getD j []
    (∃ v ∈ t₁, v ∉ t₂) →
    ∀ p < 4, ∀ q < 4,
      let f₁ := t₁.take p ++ t₁.drop (p + 1)
      let f₂ := t₂.take q ++ t₂.drop (q + 1)
      let x₀ := f₁.getD 0 0
      let x₁ := f₁.getD 1 0
      let x₂ := f₁.getD 2 0
      let s₁ := decide ((mask / 2 ^ i) % 2 = 1) != decide (p % 2 = 1)
      let s₂ := decide ((mask / 2 ^ j) % 2 = 1) != decide (q % 2 = 1)
      f₁.length = 3 →
        ((f₂ = [x₀, x₁, x₂] ∨ f₂ = [x₁, x₂, x₀] ∨ f₂ = [x₂, x₀, x₁]) → s₁ ≠ s₂) ∧
        ((f₂ = [x₀, x₂, x₁] ∨ f₂ = [x₂, x₁, x₀] ∨ f₂ = [x₁, x₀, x₂]) → s₁ = s₂)

/-- The value of `bit mask i ⊕ bit mask j` forced by a pair of face positions: in the cyclic
case (`s₁ ≠ s₂` required) the bits differ by `1 ⊕ odd p ⊕ odd q`, in the reversed case
(`s₁ = s₂` required) by `odd p ⊕ odd q`. -/
private def forcedLabel (cyclic : Bool) (p q : ℕ) : Bool := (isOddIdx p != isOddIdx q) != cyclic

/-- `Constraint code i j c`: the tetrahedra `i` and `j` have different vertex sets and present a
common 3-face, and `MaskWorks code mask` forces `bit mask i ⊕ bit mask j = c`. -/
private def Constraint (code : TriangulationCode) (i j : ℕ) (c : Bool) : Prop :=
  let t₁ := tet code i
  let t₂ := tet code j
  (∃ v ∈ t₁, v ∉ t₂) ∧
    ∃ p < 4, ∃ q < 4,
      let f₁ := faceAt t₁ p
      let f₂ := faceAt t₂ q
      let x₀ := f₁.getD 0 0
      let x₁ := f₁.getD 1 0
      let x₂ := f₁.getD 2 0
      f₁.length = 3 ∧
        (((f₂ = [x₀, x₁, x₂] ∨ f₂ = [x₁, x₂, x₀] ∨ f₂ = [x₂, x₀, x₁]) ∧ c = forcedLabel true p q) ∨
          ((f₂ = [x₀, x₂, x₁] ∨ f₂ = [x₂, x₁, x₀] ∨ f₂ = [x₁, x₀, x₂]) ∧
            c = forcedLabel false p q))

/-- The symmetric closure of `Constraint`. -/
private def ConstraintSym (code : TriangulationCode) (i j : ℕ) (c : Bool) : Prop :=
  Constraint code i j c ∨ Constraint code j i c

/-- One step of the signed dual graph of `code`: a pair of tetrahedra related by `ConstraintSym`,
or a step to/from the hub `none` with label `false`. -/
private def Step (code : TriangulationCode) : Option ℕ → Option ℕ → Bool → Prop
  | none, none, c => c = false
  | none, some _, _ => False
  | some _, none, _ => False
  | some i, some j, c => ConstraintSym code i j c

/-- A walk in the signed dual graph, with the `F₂` sum of its edge labels. -/
private inductive WalkParity (code : TriangulationCode) : Option ℕ → Option ℕ → Bool → Prop where
  | refl (a : Option ℕ) : WalkParity code a a false
  | step {a b d : Option ℕ} {c₁ c₂ : Bool} :
      Step code a b c₁ → WalkParity code b d c₂ → WalkParity code a d (c₁ != c₂)

/-- Every closed walk in the signed dual graph of `code` has even parity.

The `none` vertex is isolated (`Step` only crosses genuine constraint edges between tetrahedra),
so this condition lives on the signed dual graph of `code` alone: no auxiliary edges may be used,
they would add spurious closed walks with odd parity.  `mask_exists_of_evenCycleFree` proves that
it is the same condition as the existence of a mask of the parent reduction's shape. -/
private def EvenCycleFree (code : TriangulationCode) : Prop :=
  ∀ (a : Option ℕ) (c : Bool), WalkParity code a a c → c = false

lemma bne_bne_ne (a b c d : Bool) : ((a != c) ≠ (b != d)) ↔ (a != b) ≠ (c != d) := by
  cases a <;> cases b <;> cases c <;> cases d <;> simp

/-- The `=`-form of the same identity: `(a ⊕ c) = (b ⊕ d) ↔ (a ⊕ b) = (c ⊕ d)`. -/
lemma bne_bne_eq (a b c d : Bool) : ((a != c) = (b != d)) ↔ (a != b) = (c != d) := by
  cases a <;> cases b <;> cases c <;> cases d <;> simp


/-- A nonempty `getD` entry forces the index to be in range. -/
lemma lt_of_getD_ne_nil {α : Type*} {l : List (List α)} {i : ℕ} (h : l.getD i [] ≠ []) :
    i < l.length := by
  by_contra hlt
  exact h (List.getD_eq_default l [] (by omega))


lemma signAt_ne_iff (mask i j p q : ℕ) :
    (signAt mask i p ≠ signAt mask j q) ↔ (bit mask i != bit mask j) = forcedLabel true p q := by
  simp only [signAt, forcedLabel]
  cases bit mask i <;> cases bit mask j <;> cases isOddIdx p <;> cases isOddIdx q <;> simp

lemma signAt_eq_iff (mask i j p q : ℕ) :
    (signAt mask i p = signAt mask j q) ↔ (bit mask i != bit mask j) = forcedLabel false p q := by
  simp only [signAt, forcedLabel]
  cases bit mask i <;> cases bit mask j <;> cases isOddIdx p <;> cases isOddIdx q <;> simp


theorem constraint_of_maskWorks (code : TriangulationCode) (mask : ℕ) (h : MaskWorks code mask)
    {i j : ℕ} {c : Bool} (hc : Constraint code i j c) : (bit mask i != bit mask j) = c := by
  dsimp only [Constraint] at hc
  dsimp only [MaskWorks] at h
  obtain ⟨⟨v, hv, hv'⟩, p, hp, q, hq, hlen, hcase⟩ := hc
  rcases hcase with ⟨hcyc, hcval⟩ | ⟨hrev, hcval⟩
  · have hi : i < code.2.length := lt_of_getD_ne_nil (List.ne_nil_of_mem hv)
    have hlen2 : (faceAt (tet code j) q).length = 3 := by
      rcases hcyc with h' | h' | h' <;> rw [h'] <;> rfl
    have ht2 : tet code j ≠ [] := by
      intro hnil
      have : (faceAt (tet code j) q).length = 0 := by simp [faceAt, hnil]
      omega
    have hj : j < code.2.length := lt_of_getD_ne_nil ht2
    have key := h i hi j hj ⟨v, hv, hv'⟩ p hp q hq (by simpa [faceAt, tet] using hlen)
    have hs : signAt mask i p ≠ signAt mask j q := by
      have h1 := key.1 (by simpa [faceAt, tet] using hcyc)
      simpa [signAt, bit, isOddIdx] using h1
    rw [(signAt_ne_iff mask i j p q).mp hs, hcval]
  · have hi : i < code.2.length := lt_of_getD_ne_nil (List.ne_nil_of_mem hv)
    have hlen2 : (faceAt (tet code j) q).length = 3 := by
      rcases hrev with h' | h' | h' <;> rw [h'] <;> rfl
    have ht2 : tet code j ≠ [] := by
      intro hnil
      have : (faceAt (tet code j) q).length = 0 := by simp [faceAt, hnil]
      omega
    have hj : j < code.2.length := lt_of_getD_ne_nil ht2
    have key := h i hi j hj ⟨v, hv, hv'⟩ p hp q hq (by simpa [faceAt, tet] using hlen)
    have hs : signAt mask i p = signAt mask j q := by
      have h1 := key.2 (by simpa [faceAt, tet] using hrev)
      simpa [signAt, bit, isOddIdx] using h1
    rw [(signAt_eq_iff mask i j p q).mp hs, hcval]


theorem maskWorks_of_constraints (code : TriangulationCode) (mask : ℕ)
    (h : ∀ i j c, Constraint code i j c → (bit mask i != bit mask j) = c) :
    MaskWorks code mask := by
  dsimp only [MaskWorks]
  intro i hi j hj hne p hp q hq hlen
  constructor
  · intro hcyc
    have hc : Constraint code i j (forcedLabel true p q) := by
      refine ⟨?_, p, hp, q, hq, ?_, Or.inl ⟨?_, rfl⟩⟩
      · simpa [tet] using hne
      · simpa [faceAt, tet] using hlen
      · simpa [faceAt, tet] using hcyc
    have hb := h i j (forcedLabel true p q) hc
    have h2 := (signAt_ne_iff mask i j p q).mpr hb
    simpa [signAt, bit, isOddIdx] using h2
  · intro hrev
    have hc : Constraint code i j (forcedLabel false p q) := by
      refine ⟨?_, p, hp, q, hq, ?_, Or.inr ⟨?_, rfl⟩⟩
      · simpa [tet] using hne
      · simpa [faceAt, tet] using hlen
      · simpa [faceAt, tet] using hrev
    have hb := h i j (forcedLabel false p q) hc
    have h2 := (signAt_eq_iff mask i j p q).mpr hb
    simpa [signAt, bit, isOddIdx] using h2
/-- (1) `Step` is symmetric in its two endpoints. -/
lemma step_symm (code : TriangulationCode) {a b : Option ℕ} {c : Bool}
    (h : Step code a b c) : Step code b a c := by
  cases a with
  | none =>
    cases b with
    | none => simpa [Step] using h
    | some j => simpa [Step] using h
  | some i =>
    cases b with
    | none => simpa [Step] using h
    | some j =>
      have h' : ConstraintSym code i j c := h
      rcases h' with h' | h'
      · exact Or.inr h'
      · exact Or.inl h'

/-- Concatenation of walks, adding the two `F₂` labels. -/
theorem walkParity_trans (code : TriangulationCode) {a b d : Option ℕ} {c₁ c₂ : Bool}
    (h1 : WalkParity code a b c₁) (h2 : WalkParity code b d c₂) :
    WalkParity code a d (c₁ != c₂) := by
  induction h1 generalizing d c₂ with
  | refl a => simpa using h2
  | step hs _ ih =>
      have := WalkParity.step hs (ih h2)
      simpa [Bool.bne_assoc] using this

/-- A single step is a walk (with the same label). -/
lemma walkParity_single (code : TriangulationCode) {a b : Option ℕ} {c : Bool}
    (hs : Step code a b c) : WalkParity code a b c := by
  simpa using WalkParity.step hs (WalkParity.refl b)

/-- (2) `WalkParity` is symmetric in its two endpoints. -/
theorem walkParity_symm (code : TriangulationCode) {a b : Option ℕ} {c : Bool}
    (h : WalkParity code a b c) : WalkParity code b a c := by
  induction h with
  | refl a => exact WalkParity.refl a
  | step hstep _ ih =>
      have hb : WalkParity code _ _ _ :=
        walkParity_single code (step_symm code hstep)
      have := walkParity_trans code ih hb
      rw [bne_comm] at this
      exact this

/-- (3) In an even-cycle-free code the label of a walk depends only on its endpoints. -/
theorem walkParity_label_unique (code : TriangulationCode) (h : EvenCycleFree code)
    {a b : Option ℕ} {c c' : Bool}
    (h1 : WalkParity code a b c) (h2 : WalkParity code a b c') : c = c' := by
  have hcycle : WalkParity code b b (c != c') :=
    walkParity_trans code (walkParity_symm code h1) h2
  have hz : (c != c') = false := h b (c != c') hcycle
  cases c <;> cases c' <;> simp_all
private theorem sum_digits_aux (b : ℕ → Bool) (n : ℕ) :
    (∑ i ∈ Finset.range n, (if b i then 2 ^ i else 0)) < 2 ^ n ∧
      ∀ k < n,
        (((∑ i ∈ Finset.range n, (if b i then 2 ^ i else 0)) / 2 ^ k) % 2 = 1) ↔
          b k = true := by
  induction n with
  | zero =>
      refine ⟨by simp, ?_⟩
      intro k hk
      exact absurd hk (Nat.not_lt_zero k)
  | succ n ih =>
      obtain ⟨hlt, hdig⟩ := ih
      set S : ℕ := ∑ i ∈ Finset.range n, (if b i then 2 ^ i else 0) with hS
      set e : ℕ := if b n then 1 else 0 with he
      have hc : (if b n then 2 ^ n else 0) = e * 2 ^ n := by
        by_cases h : b n = true <;> simp [h, he]
      have hsum : (∑ i ∈ Finset.range (n + 1), (if b i then 2 ^ i else 0))
          = S + e * 2 ^ n := by
        rw [Finset.sum_range_succ, ← hS, hc]
      have he01 : e = 0 ∨ e = 1 := by
        rw [he]; split <;> simp
      refine ⟨?_, ?_⟩
      · rw [hsum]
        rcases he01 with h | h <;> rw [h, Nat.pow_succ] <;> omega
      · intro k hk
        rw [hsum]
        rcases Nat.lt_succ_iff_lt_or_eq.mp hk with hkn | hkeq
        · -- digit `k` with `k < n`: the new term `e * 2^n` is divisible by `2^(k+1)`
          have hexp : e * 2 ^ n = (e * 2 ^ (n - k)) * 2 ^ k := by
            rw [mul_assoc, ← Nat.pow_add, Nat.sub_add_cancel (Nat.le_of_lt hkn)]
          have hsplit : (S + e * 2 ^ n) / 2 ^ k = S / 2 ^ k + e * 2 ^ (n - k) := by
            rw [hexp, Nat.add_mul_div_right S (e * 2 ^ (n - k)) (Nat.two_pow_pos k)]
          have hmod : (S / 2 ^ k + e * 2 ^ (n - k)) % 2 = (S / 2 ^ k) % 2 := by
            obtain ⟨j, hj⟩ : ∃ j, n - k = j + 1 := ⟨n - k - 1, by omega⟩
            have hmul : e * 2 ^ (n - k) = (e * 2 ^ j) * 2 := by
              rw [hj, Nat.pow_succ, mul_assoc]
            rw [hmul, Nat.add_mul_mod_self_right]
          rw [hsplit, hmod]
          exact hdig k hkn
        · -- digit `n`: `S < 2^n`, so dividing by `2^n` kills `S` and leaves `e`
          rw [hkeq]
          have hdiv : (S + e * 2 ^ n) / 2 ^ n = e := by
            rw [Nat.add_mul_div_right S e (Nat.two_pow_pos n), Nat.div_eq_of_lt hlt]
            omega
          rw [hdiv]
          by_cases hbn : b n = true
          · rw [if_pos hbn] at he
            rw [he]; simp [hbn]
          · rw [if_neg hbn] at he
            rw [he]; simp [hbn]

/-- **(1)** The `k`-th binary digit of `∑_{i<n} (if b i then 2^i else 0)` is `1` iff `b k`. -/
theorem sum_digits_spec (b : ℕ → Bool) (n : ℕ) :
    ∀ k < n, (((∑ i ∈ Finset.range n, if b i then 2 ^ i else 0) / 2 ^ k) % 2 = 1) ↔
      b k = true :=
  (sum_digits_aux b n).2

/-- **(2)** The digit sum is `< 2^n`. -/
theorem sum_digits_lt (b : ℕ → Bool) (n : ℕ) :
    (∑ i ∈ Finset.range n, if b i then 2 ^ i else 0) < 2 ^ n :=
  (sum_digits_aux b n).1

/-- **(3) The payoff.** Every `Bool` sequence on `Fin len` is read back by the verbatim `bit`
function from some `mask < 2 ^ len`: the mask built from the potential `b`. -/
theorem exists_mask (len : ℕ) (b : ℕ → Bool) :
    ∃ mask : ℕ, mask < 2 ^ len ∧ ∀ k < len, bit mask k = b k := by
  refine ⟨∑ i ∈ Finset.range len, (if b i then 2 ^ i else 0), sum_digits_lt b len, ?_⟩
  intro k hk
  simp only [bit]
  by_cases hbk : b k = true
  · have h1 : (∑ i ∈ Finset.range len, (if b i then 2 ^ i else 0)) / 2 ^ k % 2 = 1 :=
      (sum_digits_spec b len k hk).mpr hbk
    simp [h1, hbk]
  · have h1 : ¬ ((∑ i ∈ Finset.range len, (if b i then 2 ^ i else 0)) / 2 ^ k % 2 = 1) :=
      fun hc => hbk ((sum_digits_spec b len k hk).mp hc)
    simp [h1, hbk]

/-- A potential on the signed constraint graph that computes every edge label yields a working
mask, provided the mask digits realise the potential. -/
theorem maskWorks_of_potential (code : TriangulationCode) (φ : ℕ → Bool)
    (hφ : ∀ {i j : ℕ} {c : Bool}, ConstraintSym code i j c → (φ i != φ j) = c)
    (mask : ℕ) (hbit : ∀ k < code.2.length, bit mask k = φ k) :
    MaskWorks code mask := by
  have hlab : ∀ i < code.2.length, ∀ j < code.2.length,
      (∃ v ∈ code.2.getD i [], v ∉ code.2.getD j []) →
      ∀ (c : Bool), Constraint code i j c → (bit mask i != bit mask j) = c := by
    intro i hi j hj _ c hc
    rw [hbit i hi, hbit j hj]
    exact hφ (Or.inl hc)
  intro i hi j hj t₁ t₂ hguard p hp q hq f₁ f₂ x₀ x₁ x₂ s₁ s₂ hlen
  constructor
  · intro hcyc
    exact (signAt_ne_iff mask i j p q).mpr
      (hlab i hi j hj hguard (forcedLabel true p q)
        ⟨hguard, p, hp, q, hq, hlen, Or.inl ⟨hcyc, rfl⟩⟩)
  · intro hrev
    exact (signAt_eq_iff mask i j p q).mpr
      (hlab i hi j hj hguard (forcedLabel false p q)
        ⟨hguard, p, hp, q, hq, hlen, Or.inr ⟨hrev, rfl⟩⟩)

/-! ## opg3mf worker W7: even-cycle-free ⟹ potential ⟹ mask (the hard direction).

The hub `none` is isolated in `Step`, so the signed graph lives on the tetrahedra alone.  In an
even-cycle-free code the parity of a walk depends only on its endpoints
(`walkParity_label_unique`), so we may pick a canonical root of every connected component
(the least index in it) and let `φ a` be the label of a walk from `a` to that root. -/


/-- `a` and `b` lie in the same component of the signed dual graph of `code`. -/
private def Reach (code : TriangulationCode) (a b : ℕ) : Prop :=
  ∃ c : Bool, WalkParity code (some a) (some b) c

private lemma reach_refl (code : TriangulationCode) (a : ℕ) : Reach code a a :=
  ⟨false, WalkParity.refl _⟩

private lemma reach_trans (code : TriangulationCode) {a b d : ℕ}
    (h1 : Reach code a b) (h2 : Reach code b d) : Reach code a d := by
  obtain ⟨c₁, h1⟩ := h1
  obtain ⟨c₂, h2⟩ := h2
  exact ⟨c₁ != c₂, walkParity_trans code h1 h2⟩

private lemma reach_symm (code : TriangulationCode) {a b : ℕ} (h : Reach code a b) :
    Reach code b a := by
  obtain ⟨c, h⟩ := h
  exact ⟨c, walkParity_symm code h⟩

/-- The canonical root of the component of `a`: the least index reachable from `a`. -/
private noncomputable def root (code : TriangulationCode) (a : ℕ) : ℕ := by
  classical
  exact Nat.find ⟨a, reach_refl code a⟩

private lemma root_spec (code : TriangulationCode) (a : ℕ) : Reach code a (root code a) := by
  classical
  simpa only [root] using
    Nat.find_spec (p := fun b => Reach code a b) ⟨a, reach_refl code a⟩

private lemma root_le (code : TriangulationCode) {a b : ℕ} (h : Reach code a b) :
    root code a ≤ b := by
  classical
  simpa only [root] using
    Nat.find_min' (p := fun b => Reach code a b) ⟨a, reach_refl code a⟩ h

/-- The canonical root is constant on a component. -/
private lemma root_eq_of_reach (code : TriangulationCode) {a b : ℕ} (h : Reach code a b) :
    root code a = root code b := by
  have h1 : root code a ≤ root code b :=
    root_le code (reach_trans code h (root_spec code b))
  have h2 : root code b ≤ root code a :=
    root_le code (reach_trans code (reach_symm code h) (root_spec code a))
  omega

/-- **(1)** In an even-cycle-free code there is a potential on the signed constraint graph: a `Bool`
vertex labelling whose `F₂` differences reproduce every constraint label. -/
theorem exists_potential (code : TriangulationCode) (h : EvenCycleFree code) :
    ∃ φ : ℕ → Bool, ∀ {i j : ℕ} {c : Bool}, ConstraintSym code i j c → (φ i != φ j) = c := by
  classical
  let φ : ℕ → Bool := fun a => Classical.choose (root_spec code a)
  have hφ : ∀ a : ℕ, WalkParity code (some a) (some (root code a)) (φ a) :=
    fun a => Classical.choose_spec (root_spec code a)
  refine ⟨φ, ?_⟩
  intro i j c hc
  have hstep : Step code (some i) (some j) c := hc
  have hroot : root code i = root code j :=
    root_eq_of_reach code ⟨c, walkParity_single code hstep⟩
  have hwalk : WalkParity code (some i) (some (root code j)) (c != φ j) :=
    walkParity_trans code (walkParity_single code hstep) (hφ j)
  rw [← hroot] at hwalk
  have hlabel : φ i = (c != φ j) := walkParity_label_unique code h (hφ i) hwalk
  rw [hlabel]
  cases c <;> cases φ j <;> rfl

/-! # W5: a mask implies even parity of every closed walk (`EvenCycleFree`)

With the hub `none` isolated in `Step`, the signed dual graph carries the `Bool` potential
`φ i = bit mask i`, and every edge label is the potential difference.  Hence the `F₂` sum of the
labels of any walk `a → b` is `φ a ⊕ φ b`, which vanishes on closed walks. -/


lemma bne_bne_bne (x y z : Bool) : ((x != y) != (y != z)) = (x != z) := by
  cases x <;> cases y <;> cases z <;> rfl

lemma bne_comm (x y : Bool) : (x != y) = (y != x) := by
  cases x <;> cases y <;> rfl

/-- The `Bool` potential read off from `mask`; the isolated vertex `none` gets `false`. -/
private def phi (mask : ℕ) : Option ℕ → Bool
  | none => false
  | some i => bit mask i

/-- The label of a step between two tetrahedra is the potential difference. -/
lemma step_label (code : TriangulationCode) (mask : ℕ) (h : MaskWorks code mask)
    {i j : ℕ} {c : Bool} (hs : Step code (some i) (some j) c) :
    c = (bit mask i != bit mask j) := by
  rcases hs with hs | hs
  · exact (constraint_of_maskWorks code mask h hs).symm
  · rw [bne_comm]
    exact (constraint_of_maskWorks code mask h hs).symm

/-- (b) Every step carries a label equal to the `φ`-difference of its endpoints. -/
theorem step_phi (code : TriangulationCode) (mask : ℕ) (h : MaskWorks code mask) :
    ∀ {a b : Option ℕ} {c : Bool}, Step code a b c → c = (phi mask a != phi mask b) := by
  intro a b c hs
  cases a with
  | none =>
      cases b with
      | none =>
          simp only [Step] at hs
          cases hs
          rfl
      | some j =>
          simp only [Step] at hs
  | some i =>
      cases b with
      | none =>
          simp only [Step] at hs
      | some j =>
          simp only [phi]
          exact step_label code mask h hs

/-- (c) Every walk `a → b` has parity `φ a ⊕ φ b`. -/
theorem walkParity_phi (code : TriangulationCode) (mask : ℕ) (h : MaskWorks code mask) :
    ∀ {a b : Option ℕ} {c : Bool}, WalkParity code a b c → c = (phi mask a != phi mask b) := by
  intro a b c hw
  induction hw with
  | refl a => cases phi mask a <;> rfl
  | @step a b d c1 c2 hs hw ih =>
      have h1 := step_phi code mask h hs
      rw [h1, ih, bne_bne_bne]

/-- (d) The converse direction of the combinatorial core: a mask forces every closed walk of the
signed dual graph to have even parity. -/
theorem evenCycleFree_of_maskWorks (code : TriangulationCode) (mask : ℕ)
    (h : MaskWorks code mask) : EvenCycleFree code := by
  intro a c hw
  have hphi := walkParity_phi code mask h hw
  rw [hphi]
  cases phi mask a <;> rfl

/-- **The combinatorial core of `H1`.** A mask of the reduction's exact shape exists if and only
if every closed walk of the signed dual graph has even parity: the `±1` orientation assignment of
the tetrahedra *is* a potential for the `F₂`-labelled signed dual graph. -/
theorem mask_exists_of_evenCycleFree (code : TriangulationCode) (h : EvenCycleFree code) :
    ∃ mask < 2 ^ code.2.length, MaskWorks code mask := by
  obtain ⟨φ, hφ⟩ := exists_potential code h
  obtain ⟨mask, hlt, hbits⟩ := exists_mask code.2.length φ
  exact ⟨mask, hlt, maskWorks_of_potential code φ hφ mask hbits⟩

theorem mask_exists_iff_evenCycleFree (code : TriangulationCode) :
    (∃ mask < 2 ^ code.2.length, MaskWorks code mask) ↔ EvenCycleFree code :=
  ⟨fun ⟨_, _, h⟩ => evenCycleFree_of_maskWorks code _ h, mask_exists_of_evenCycleFree code⟩

/-- `MaskWorks` is the inner body of the parent `H1`, definitionally, so this is an identity. -/
theorem target_of_mask_exists :
    (∀ code : TriangulationCode, IsClosedThreeManifoldCode code → EmbedsSmoothly code →
      ∃ mask < 2 ^ code.2.length, MaskWorks code mask) →
      OMA.R_opg_which_compact_boundaryless_3_manifolds_embed_smoothly_in_the_4_sphere_R1.H1 :=
  fun h => h

/-! ## 3. The hypotheses of this reduction

The parent's `H1` asks for the existence of an orientation mask. `H1` and `H2` below produce the
separation of `S⁴` by the embedding (invariance of domain, then the Jordan-Brouwer deduction), `H3`
turns a two-component complement into orientability of the realisation (bundle theory), and `H4`
turns orientability into the combinatorial condition (the `F₂`-balance of the signed dual graph).
Every step is stated on its own below, in the vocabulary of its own subject.
-/

/-- `InvarianceOfDomain`: an injective continuous map from an open subset of `Euclidean n` into
`Euclidean n` has open image. This is Brouwer's theorem; it is stated here in the form a future
topology layer would provide, with no manifold, orientation or triangulation vocabulary. -/
private def InvarianceOfDomain : Prop :=
  ∀ (n : ℕ) (U : Set (Euclidean n)) (f : Euclidean n → Euclidean n),
    IsOpen U → ContinuousOn f U → Set.InjOn f U → IsOpen (f '' U)

/-- An open partial homeomorphism of `Euclidean 3` preserves orientation at every point of its
source. (Same definition as in the first reduction of this row; `private` there, so repeated here.) -/
private def IsOrientationPreserving (e : OpenPartialHomeomorph (Euclidean 3) (Euclidean 3)) : Prop :=
  ∀ y ∈ e.source, 0 < ContinuousLinearMap.det (fderiv ℝ (e : Euclidean 3 → Euclidean 3) y)

/-- `M` carries a smooth atlas all of whose transition maps preserve orientation. (Same definition
as in the first reduction of this row; `private` there, so repeated here.) -/
private def SmoothlyOrientable (M : Type) [TopologicalSpace M] : Prop :=
  ∃ c : ChartedSpace (Euclidean 3) M,
    (letI := c; IsManifold (𝓡 3) ∞ M) ∧
      ∀ e ∈ c.atlas, ∀ e' ∈ c.atlas,
        IsOrientationPreserving (OpenPartialHomeomorph.trans e.symm e')

/-- `SeparatesInSphere4 code`: the code's realisation admits a smooth codimension-one embedding into
`S⁴` whose complement in `S⁴` has two connected components, with the smooth atlas written out as in
`EmbedsSmoothly`; it says nothing about orientability. -/
private def SeparatesInSphere4 (code : TriangulationCode) : Prop :=
  ∃ atlas : ChartedSpace (Euclidean 3) (Realization code),
    letI := atlas
    ∃ smooth : IsManifold (𝓡 3) ∞ (Realization code),
      letI := smooth
      ∃ f : Realization code → Sphere 4,
        IsSmoothEmbedding (𝓡 3) (𝓡 4) ∞ f ∧
          Nat.card (ConnectedComponents ↥(Set.range f)ᶜ) = 2

/-- `H1` (invariance of domain): Brouwer's theorem, stated above as `InvarianceOfDomain`. -/
def H1 : Prop :=
  InvarianceOfDomain

/-- `H2` (the Jordan-Brouwer deduction): invariance of domain implies that a closed 3-manifold that
embeds smoothly and codimension-one into `S⁴` separates it into two components. The argument, not
the input theorem: no orientability, no mask, no digit arithmetic. -/
def H2 : Prop :=
  InvarianceOfDomain →
    ∀ code : TriangulationCode, IsClosedThreeManifoldCode code → EmbedsSmoothly code →
      SeparatesInSphere4 code

/-- `H3` (two-sided implies orientable): if a closed 3-manifold has a smooth codimension-one
embedding into `S⁴` whose complement has two components, then it is smoothly orientable. Bundle
theory: no mask, no triangulation, no digit arithmetic. -/
def H3 : Prop :=
  ∀ code : TriangulationCode, IsClosedThreeManifoldCode code → SeparatesInSphere4 code →
    SmoothlyOrientable (Realization code)

/-- `H4` (orientability implies balance): a smoothly orientable closed 3-manifold that embeds
smoothly into `S⁴` has `F₂`-balanced signed dual graph. No mask, no digit arithmetic. -/
def H4 : Prop :=
  ∀ code : TriangulationCode, IsClosedThreeManifoldCode code → EmbedsSmoothly code →
    SmoothlyOrientable (Realization code) → EvenCycleFree code

/-- **The reduction**: the parent's `H1` follows from `H1`, `H2`, `H3` and `H4`. -/
theorem main : H1 → H2 → H3 → H4 →
    OMA.R_opg_which_compact_boundaryless_3_manifolds_embed_smoothly_in_the_4_sphere_R1.H1 := by
  intro h1 h2 h3 h4 code hc he
  exact mask_exists_of_evenCycleFree code (h4 code hc he (h3 code hc (h2 h1 code hc he)))

end OMA.R_opg_which_compact_boundaryless_3_manifolds_embed_smoothly_in_the_4_sphere_R1_H1_R3
