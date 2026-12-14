import OMAReductions.R_erdos_892_R1
import Mathlib.Algebra.Order.Monoid.Unbundled.Basic
import Mathlib.Data.Nat.GCD.Basic
import Mathlib.Data.Real.Basic
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Finset.Sort
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Nat.Choose.Factorization
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Data.Nat.Pairing
import Mathlib.Data.Nat.Squarefree
import Mathlib.Data.Set.Finite.Lattice
import Mathlib.Data.ZMod.Basic
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.NumberTheory.Primorial

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/proofs/erdos-892.lean (author @deetilya)
-- The declarations below are copied verbatim from that merged proof (all of it; only its final theorem OMA.solution is renamed to OMA.rootSolution_erdos_892; its own header below credits the proof's origin), followed by this step's proof.

/-
SPDX-License-Identifier: Apache-2.0
Formal statement by @mgv27 (upstream commit de017a8e3252c46d22b1950cafe6d88786639a9c).
Proof from @shubhamphal (PR #181764, commit 17ee34b4011cd676527f3fda79686f22eb4a1aa5).
Source: https://github.com/shubhamphal/open-math-agents/blob/17ee34b4011cd676527f3fda79686f22eb4a1aa5/proofs/erdos-892.lean
Changes: added source attribution and normalized line endings.
-/




/-!
# Erdős Problem 892 (Part ii) — Primitive Majorants of Meet-Free Sequences

Erdős, Sárközy, and Szemerédi (1970, p. 42) and Erdős (1980, p. 101; 1998; Erdős Problem #892,
Part ii) asked: given a strictly increasing sequence `b₀ < b₁ < ⋯` of positive integers with no
nontrivial solution to `gcd(bᵢ, bⱼ) = bₖ`, must there exist a primitive sequence `a₀ < a₁ < ⋯`
(`aᵢ ∤ aⱼ` for all `i ≠ j`) such that `aₙ ≪ bₙ`?

We resolve this in the affirmative with the **universal absolute constant `C = 16384 = 2¹⁴`**: for
every strictly increasing `b : ℕ → ℕ` of positive integers without nontrivial `gcd(bᵢ, bⱼ) = bₖ`,
there exists a strictly increasing primitive sequence `a : ℕ → ℕ` with `1 < a n` and
`a n ≤ 16384 * b n` for all `n : ℕ`.

The proof is completely elementary and self-contained:
1. **Greedy `𝔽₂` divisibility basis & `5`-adic shadow compression** on finite `5`-rough squarefree
   meet-free sets `B₀ ⊂ ℕ_{≥2}`.
2. **Canonical triple factorization** `n = s(n) d(n) u(n)` into `{2, 3}`-smooth, `5`-rough
   squarefull, and `5`-rough squarefree parts, with uniform weight sum `∑ W₀(i)^{-3/4} ≤ 35`.
3. **Elementary Chebyshev lower bound** `π(16n) - π(n) ≥ 4n / log(16n)` for all `n ≥ 1024`.
4. **One-step squarefree prime-tag synthesis** assigning globally distinct primes in
   `(1024 w, 16384 w]` by strong recursion on `w ≥ 1`, keeping `∑_{u ≤ w} |T_u| u^{-3/4} ≤ 70`.
5. **Finite sorting and diagonal pigeonhole compactness** from finite prefixes to `ℕ → ℕ`.
-/


open Finset

namespace Erdos892

/-- A sequence $a_0 < a_1 < \cdots$ of positive integers is primitive if no term divides
another. -/
def IsPrimitiveSeq (a : ℕ → ℕ) : Prop :=
  StrictMono a ∧ (∀ n, 0 < a n) ∧ ∀ i j, i ≠ j → ¬ a i ∣ a j

/-- There is a primitive sequence $(a_n)$ and a constant $c$ with $a_n < c b_n$ for every $n$. -/
def HasPrimitiveBelow (b : ℕ → ℕ) : Prop :=
  ∃ a, IsPrimitiveSeq a ∧ ∃ c : ℕ, ∀ n, a n < c * b n

/-- The equation $(b_i, b_j) = b_r$ has no solution. Following [ESS70, p. 41], a solution must
have $b_i \nmid b_j$ and $b_j \nmid b_i$. -/
def NoGcdSolution (b : ℕ → ℕ) : Prop :=
  ∀ i j r, ¬ b i ∣ b j → ¬ b j ∣ b i → Nat.gcd (b i) (b j) ≠ b r

/-- A sequence `b : ℕ → ℕ` has no nontrivial solution to `gcd(b i, b j) = b k` if whenever
`¬ b i ∣ b j` and `¬ b j ∣ b i`, `Nat.gcd (b i) (b j) ≠ b k`. -/
def NoNontrivialGcd (b : ℕ → ℕ) : Prop :=
  ∀ i j k, ¬ b i ∣ b j → ¬ b j ∣ b i → Nat.gcd (b i) (b j) ≠ b k

/-- Erdős Problem #892, Part ii (Erdős–Sárközy–Szemerédi 1970, p. 42; Erdős 1980, p. 101;
Erdős 1998): every strictly increasing sequence `b` of positive integers with no nontrivial
`gcd(b i, b j) = b k` admits a primitive sequence `a` and `C > 0` with `a n ≤ C * b n`. -/
def Erdos892Part2 : Prop :=
  ∀ b : ℕ → ℕ, StrictMono b → (∀ n, 0 < b n) → NoNontrivialGcd b →
    ∃ a : ℕ → ℕ, IsPrimitiveSeq a ∧ ∃ C : ℕ, 0 < C ∧ ∀ n, a n ≤ C * b n

/-! ### Section 1: Greedy `𝔽₂` Divisibility Basis and `5`-Adic Shadow Compression -/

section GreedyBasis

private lemma nat_coprime_prod_right {ι : Type*} {s : Finset ι} {f : ι → ℕ} {x : ℕ}
    (h : ∀ i ∈ s, Nat.Coprime x (f i)) : Nat.Coprime x (∏ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a t hat ih =>
    rw [prod_insert hat]
    exact (h a (mem_insert_self a t)).mul_right (ih fun i hi ↦ h i (mem_insert_of_mem hi))

private lemma sqfree_dvd_iff {x y : ℕ} (_hx0 : x ≠ 0) (hy0 : y ≠ 0) (hx : Squarefree x)
    (hy : Squarefree y) : x ∣ y ↔ x.primeFactors ⊆ y.primeFactors := by
  refine ⟨fun hd p hp ↦ ?_, fun hsub ↦ ?_⟩
  · obtain ⟨hpr, hpx, _⟩ := Nat.mem_primeFactors.mp hp
    exact Nat.mem_primeFactors.mpr ⟨hpr, hpx.trans hd, hy0⟩
  · rw [← Nat.prod_primeFactors_of_squarefree hx, ← Nat.prod_primeFactors_of_squarefree hy]
    exact prod_dvd_prod_of_subset x.primeFactors y.primeFactors (fun p ↦ p) hsub

private lemma sqfree_eq_iff {x y : ℕ} (hx0 : x ≠ 0) (hy0 : y ≠ 0) (hx : Squarefree x)
    (hy : Squarefree y) : x = y ↔ x.primeFactors = y.primeFactors :=
  ⟨fun h ↦ h ▸ rfl, fun h ↦ Nat.dvd_antisymm
    ((sqfree_dvd_iff hx0 hy0 hx hy).mpr h.subset)
    ((sqfree_dvd_iff hy0 hx0 hy hx).mpr h.superset)⟩

private lemma primeFactors_gcd_eq {x y : ℕ} (hx0 : x ≠ 0) (hy0 : y ≠ 0) :
    (Nat.gcd x y).primeFactors = x.primeFactors ∩ y.primeFactors := by
  have hg0 : Nat.gcd x y ≠ 0 := Nat.gcd_ne_zero_left hx0
  ext p
  simp only [Nat.mem_primeFactors, mem_inter, Nat.dvd_gcd_iff, hg0, hx0, hy0, ne_eq,
    not_false_eq_true, and_true]
  tauto

private def IsRough5SqfreeSet (B₀ : Finset ℕ) : Prop :=
  (∀ x ∈ B₀, 2 ≤ x) ∧
  (∀ x ∈ B₀, Squarefree x) ∧
  (∀ x ∈ B₀, ∀ p : ℕ, p.Prime → p ∣ x → 5 ≤ p) ∧
  (∀ x ∈ B₀, ∀ y ∈ B₀, ¬ x ∣ y → ¬ y ∣ x → Nat.gcd x y ∉ B₀)

private def HasChain (B₀ : Finset ℕ) (x r : ℕ) : Prop :=
  ∃ c : Fin (r + 1) → ℕ,
    (∀ i : Fin (r + 1), c i ∈ B₀) ∧
    c ⟨r, Nat.lt_succ_self r⟩ = x ∧
    ∀ j : Fin r, c j.castSucc ∣ c j.succ ∧ c j.castSucc ≠ c j.succ

private lemma hasChain_zero {B₀ : Finset ℕ} {x : ℕ} (hx : x ∈ B₀) : HasChain B₀ x 0 :=
  ⟨fun _ ↦ x, fun _ ↦ hx, rfl, fun j ↦ Fin.elim0 j⟩

private lemma hasChain_lt {B₀ : Finset ℕ} (h2 : ∀ y ∈ B₀, 2 ≤ y) {x r : ℕ}
    (hc : HasChain B₀ x r) : r < x := by
  obtain ⟨c, hmem, hlast, hstep⟩ := hc
  have hbound : ∀ k (hk : k ≤ r), k + 2 ≤ c ⟨k, Nat.lt_succ_of_le hk⟩ := by
    intro k
    induction k with
    | zero => intro _; exact h2 _ (hmem _)
    | succ j ih =>
      intro hjk
      have hj : j < r := Nat.lt_of_succ_le hjk
      have hih := ih (le_of_lt hj)
      obtain ⟨hdvd, hne⟩ := hstep ⟨j, hj⟩
      have hpos : 0 < c ⟨j + 1, Nat.lt_succ_of_le hjk⟩ :=
        lt_of_lt_of_le (by decide) (h2 _ (hmem _))
      have hlt : c ⟨j, Nat.lt_succ_of_le (le_of_lt hj)⟩ < c ⟨j + 1, Nat.lt_succ_of_le hjk⟩ :=
        lt_of_le_of_ne (Nat.le_of_dvd hpos hdvd) hne
      omega
  have := hbound r le_rfl
  rw [hlast] at this
  omega

private noncomputable def divDepth (B₀ : Finset ℕ) (x : ℕ) : ℕ :=
  open scoped Classical in
  if h : ((range x).filter (HasChain B₀ x)).Nonempty then
    ((range x).filter (HasChain B₀ x)).max' h
  else 0

private lemma divDepth_spec {B₀ : Finset ℕ} (h2 : ∀ y ∈ B₀, 2 ≤ y) {x : ℕ} (hx : x ∈ B₀) :
    HasChain B₀ x (divDepth B₀ x) ∧ ∀ r, HasChain B₀ x r → r ≤ divDepth B₀ x := by
  classical
  have h0 : 0 ∈ (range x).filter (HasChain B₀ x) :=
    mem_filter.mpr ⟨mem_range.mpr (lt_of_lt_of_le (by decide) (h2 x hx)), hasChain_zero hx⟩
  have hne : ((range x).filter (HasChain B₀ x)).Nonempty := ⟨0, h0⟩
  have heq : divDepth B₀ x = ((range x).filter (HasChain B₀ x)).max' hne := dif_pos hne
  rw [heq]
  refine ⟨(mem_filter.mp (max'_mem _ hne)).2, fun r hr ↦ ?_⟩
  exact le_max' _ r (mem_filter.mpr ⟨mem_range.mpr (hasChain_lt h2 hr), hr⟩)

private noncomputable def depthLayer (B₀ : Finset ℕ) (r : ℕ) : Finset ℕ :=
  open scoped Classical in
  B₀.filter fun x ↦ divDepth B₀ x = r

private lemma depthLayer_primitive {B₀ : Finset ℕ} (h2 : ∀ y ∈ B₀, 2 ≤ y) (r : ℕ)
    {x y : ℕ} (hx : x ∈ depthLayer B₀ r) (hy : y ∈ depthLayer B₀ r) (hne : x ≠ y) :
    ¬ x ∣ y := by
  classical
  intro hdvd
  obtain ⟨hxB, hxd⟩ := mem_filter.mp hx
  obtain ⟨hyB, hyd⟩ := mem_filter.mp hy
  have hcx : HasChain B₀ x r := hxd ▸ (divDepth_spec h2 hxB).1
  obtain ⟨c, hmem, hlast, hstep⟩ := hcx
  have hcy : HasChain B₀ y (r + 1) := by
    let c' : Fin (r + 2) → ℕ := fun i ↦ if h : i.1 < r + 1 then c ⟨i.1, h⟩ else y
    refine ⟨c', fun i ↦ ?_, by simp [c'], fun j ↦ ?_⟩
    · by_cases h : i.1 < r + 1
      · simp only [c', dif_pos h]; exact hmem ⟨i.1, h⟩
      · simp only [c', dif_neg h]; exact hyB
    · by_cases h : j.1 < r
      · have h1 : j.castSucc.1 < r + 1 := by simp; omega
        have h2' : j.succ.1 < r + 1 := by simp; omega
        simp only [c', dif_pos h1, dif_pos h2']
        exact hstep ⟨j.1, h⟩
      · have hjr : j.1 = r := by omega
        have h1 : j.castSucc.1 < r + 1 := by simp; omega
        have h2' : ¬ j.succ.1 < r + 1 := by simp; omega
        simp only [c', dif_pos h1, dif_neg h2']
        have hceq : c ⟨j.castSucc.1, h1⟩ = x := by
          rw [← hlast]; congr 1; exact Fin.ext hjr
        rw [hceq]; exact ⟨hdvd, hne⟩
  have hle := (divDepth_spec h2 hyB).2 (r + 1) hcy
  omega

/-- **Lemma 1.2 (Mod-`2` diagonal divisibility indicator on `depthLayer B₀ r`)**. -/
private lemma exists_mod2_diag_indicator {B₀ : Finset ℕ} (hB : IsRough5SqfreeSet B₀)
    {r : ℕ} {a : ℕ} (ha : a ∈ depthLayer B₀ r) :
    ∃ (ι : Type) (_ : Fintype ι) (u : ι → ℕ),
      (∀ s : ι, u s ∣ a ∧ 5 ^ r * u s ≤ a) ∧
      (∑ s : ι, (if u s ∣ a then (1 : ZMod 2) else 0)) = 1 ∧
      ∀ x ∈ depthLayer B₀ r, x ≠ a →
        (∑ s : ι, (if u s ∣ x then (1 : ZMod 2) else 0)) = 0 := by
  classical
  obtain ⟨h2, hsqf, hrough, hgcd⟩ := hB
  obtain ⟨haB, had⟩ := mem_filter.mp ha
  have hca : HasChain B₀ a r := had ▸ (divDepth_spec h2 haB).1
  obtain ⟨c, hcmem, hclast, hcstep⟩ := hca
  have hc_ne (i : Fin (r + 1)) : c i ≠ 0 :=
    Nat.ne_of_gt (lt_of_lt_of_le (by decide) (h2 _ (hcmem i)))
  have hc_sqf (i : Fin (r + 1)) : Squarefree (c i) := hsqf _ (hcmem i)
  have hc_dvd {i₁ i₂ : Fin (r + 1)} (hle : (i₁ : ℕ) ≤ i₂) : c i₁ ∣ c i₂ := by
    obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le hle
    have : ∀ d (h2' : (i₁ : ℕ) + d < r + 1), c i₁ ∣ c ⟨(i₁ : ℕ) + d, h2'⟩ := by
      intro d
      induction d with
      | zero => intro _; exact dvd_rfl
      | succ k ih =>
        intro hk
        have hlt : (i₁ : ℕ) + k < r := by omega
        exact (ih (by omega)).trans (hcstep ⟨(i₁ : ℕ) + k, hlt⟩).1
    have hfin : (⟨(i₁ : ℕ) + d, hd ▸ i₂.2⟩ : Fin (r + 1)) = i₂ := Fin.ext hd.symm
    exact hfin ▸ this d (hd ▸ i₂.2)
  have hc_pf {i₁ i₂ : Fin (r + 1)} (hle : (i₁ : ℕ) ≤ i₂) :
      (c i₁).primeFactors ⊆ (c i₂).primeFactors :=
    (sqfree_dvd_iff (hc_ne i₁) (hc_ne i₂) (hc_sqf i₁) (hc_sqf i₂)).mp (hc_dvd hle)
  let D : Fin r → Finset ℕ := fun j ↦ (c j.succ).primeFactors \ (c j.castSucc).primeFactors
  have hD_ne (j : Fin r) : (D j).Nonempty := by
    rw [sdiff_nonempty]
    intro hsub
    have heq : (c j.castSucc).primeFactors = (c j.succ).primeFactors :=
      Subset.antisymm (hc_pf (Nat.le_succ j.1)) hsub
    exact (hcstep j).2
      ((sqfree_eq_iff (hc_ne _) (hc_ne _) (hc_sqf _) (hc_sqf _)).mpr heq)
  have hD_disj0 (j : Fin r) : Disjoint (c 0).primeFactors (D j) :=
    disjoint_sdiff_self_right.mono_left (hc_pf (i₁ := 0) (i₂ := j.castSucc) (Nat.zero_le j.1))
  have hD_disj {j₁ j₂ : Fin r} (hne : j₁ ≠ j₂) : Disjoint (D j₁) (D j₂) := by
    wlog hlt : (j₁ : ℕ) < j₂ generalizing j₁ j₂
    · exact (this hne.symm (by omega)).symm
    exact disjoint_sdiff_self_right.mono_left
      (sdiff_subset.trans (hc_pf (i₁ := j₁.succ) (i₂ := j₂.castSucc) (by simp; omega)))
  have hchain_prod : ∀ k (hk : k ≤ r),
      c ⟨k, Nat.lt_succ_of_le hk⟩ =
        c 0 * ∏ j ∈ univ.filter (fun j : Fin r ↦ (j : ℕ) < k), ∏ p ∈ D j, p := by
    intro k
    induction k with
    | zero =>
      intro _
      have hempty : ({j : Fin r | (j : ℕ) < 0} : Finset (Fin r)) = ∅ := by ext j; simp
      rw [hempty, prod_empty, mul_one]; rfl
    | succ m ih =>
      intro hmr
      have hm : m < r := Nat.lt_of_succ_le hmr
      have hsub_m : (c ⟨m, Nat.lt_succ_of_le hm.le⟩).primeFactors ⊆
          (c ⟨m + 1, Nat.lt_succ_of_le hmr⟩).primeFactors := hc_pf (Nat.le_succ m)
      have hstep_prod : c ⟨m + 1, Nat.lt_succ_of_le hmr⟩ =
          c ⟨m, Nat.lt_succ_of_le hm.le⟩ * ∏ p ∈ D ⟨m, hm⟩, p := by
        rw [← Nat.prod_primeFactors_of_squarefree (hc_sqf ⟨m + 1, Nat.lt_succ_of_le hmr⟩),
          ← Nat.prod_primeFactors_of_squarefree (hc_sqf ⟨m, Nat.lt_succ_of_le hm.le⟩)]
        exact (prod_sdiff hsub_m).symm |> fun h ↦ by rw [mul_comm]; exact h
      have hflt : univ.filter (fun j : Fin r ↦ (j : ℕ) < m + 1) =
          insert ⟨m, hm⟩ (univ.filter fun j : Fin r ↦ (j : ℕ) < m) := by
        ext j; simp only [mem_filter, mem_univ, true_and, mem_insert, Fin.ext_iff]; omega
      have hnot : (⟨m, hm⟩ : Fin r) ∉ univ.filter (fun j : Fin r ↦ (j : ℕ) < m) := by simp
      rw [hstep_prod, ih hm.le, hflt, prod_insert hnot]; ring
  have ha_prod : a = c 0 * ∏ j : Fin r, ∏ p ∈ D j, p := by
    have h := hchain_prod r le_rfl
    have huniv : univ.filter (fun j : Fin r ↦ (j : ℕ) < r) = univ := by
      ext j; simp
    rwa [hclast, huniv] at h
  let Tset : Finset (∀ j : Fin r, Finset ℕ) := Fintype.piFinset fun j ↦ (D j).powerset.erase (D j)
  let uFn : (∀ j : Fin r, Finset ℕ) → ℕ := fun S ↦ c 0 * ∏ j : Fin r, ∏ p ∈ S j, p
  have hS_ssub {S : ∀ j : Fin r, Finset ℕ} (hS : S ∈ Tset) (j : Fin r) : S j ⊂ D j := by
    have hj := (Fintype.mem_piFinset.mp hS) j
    rw [mem_erase, mem_powerset] at hj
    exact Finset.ssubset_iff_subset_ne.mpr ⟨hj.2, hj.1⟩
  have hu_bound {S : ∀ j : Fin r, Finset ℕ} (hS : S ∈ Tset) :
      uFn S ∣ a ∧ 5 ^ r * uFn S ≤ a := by
    have hfac : a = uFn S * ∏ j : Fin r, ∏ p ∈ D j \ S j, p := by
      have hsplit (j : Fin r) : ∏ p ∈ D j, p = (∏ p ∈ S j, p) * ∏ p ∈ D j \ S j, p := by
        rw [mul_comm, prod_sdiff (hS_ssub hS j).subset]
      conv_lhs => rw [ha_prod]
      simp_rw [hsplit]
      rw [prod_mul_distrib, ← mul_assoc]
    have hge5 (j : Fin r) : 5 ≤ ∏ p ∈ D j \ S j, p := by
      have hne : (D j \ S j).Nonempty := sdiff_nonempty.mpr (hS_ssub hS j).not_subset
      obtain ⟨p₀, hp₀⟩ := hne
      have hp₀_pf : p₀ ∈ (c j.succ).primeFactors := sdiff_subset (sdiff_subset hp₀)
      obtain ⟨hp₀_pr, hp₀_dvd, _⟩ := Nat.mem_primeFactors.mp hp₀_pf
      have hp₀_5 : 5 ≤ p₀ := hrough _ (hcmem j.succ) p₀ hp₀_pr hp₀_dvd
      rw [← prod_erase_mul _ _ hp₀]
      have hrest : 1 ≤ ∏ p ∈ (D j \ S j).erase p₀, p :=
        Nat.one_le_iff_ne_zero.mpr (prod_ne_zero_iff.mpr fun q hq ↦
          (Nat.mem_primeFactors.mp (sdiff_subset (sdiff_subset (mem_of_mem_erase hq)))).1.ne_zero)
      calc
        5 = 1 * 5 := (one_mul 5).symm
        _ ≤ (∏ p ∈ (D j \ S j).erase p₀, p) * p₀ := Nat.mul_le_mul hrest hp₀_5
    have hprod_ge : 5 ^ r ≤ ∏ j : Fin r, ∏ p ∈ D j \ S j, p := by
      calc
        5 ^ r = ∏ _j : Fin r, 5 := by simp
        _ ≤ ∏ j : Fin r, ∏ p ∈ D j \ S j, p := prod_le_prod' fun j _ ↦ hge5 j
    refine ⟨⟨_, hfac⟩, ?_⟩
    conv_rhs => rw [hfac]
    rw [mul_comm (uFn S)]
    exact Nat.mul_le_mul_right (uFn S) hprod_ge
  have hu_dvd_iff {S : ∀ j : Fin r, Finset ℕ} (hS : S ∈ Tset) {x : ℕ} (hx : x ∈ B₀) :
      uFn S ∣ x ↔ c 0 ∣ x ∧ ∀ j : Fin r, S j ⊆ x.primeFactors ∩ D j := by
    have hx0 : x ≠ 0 := Nat.ne_of_gt (lt_of_lt_of_le (by decide) (h2 x hx))
    have hxsq : Squarefree x := hsqf x hx
    let P : Finset ℕ := (c 0).primeFactors ∪ univ.biUnion S
    have hS_pr (j : Fin r) {p : ℕ} (hp : p ∈ S j) : p.Prime :=
      (Nat.mem_primeFactors.mp (sdiff_subset ((hS_ssub hS j).subset hp))).1
    have hu_eq : uFn S = ∏ p ∈ P, p := by
      have hd1 : Disjoint (c 0).primeFactors (univ.biUnion S) :=
        disjoint_left.mpr fun p hp0 hpS ↦ by
          obtain ⟨j, _, hpj⟩ := mem_biUnion.mp hpS
          exact disjoint_left.mp (hD_disj0 j) hp0 ((hS_ssub hS j).subset hpj)
      have hd2 : ((univ : Finset (Fin r)) : Set (Fin r)).PairwiseDisjoint S := fun j₁ _ j₂ _ hne ↦
        (hD_disj hne).mono (hS_ssub hS j₁).subset (hS_ssub hS j₂).subset
      simp only [P, uFn]
      rw [prod_union hd1, Nat.prod_primeFactors_of_squarefree (hc_sqf 0), prod_biUnion hd2]
    have hu_ne : uFn S ≠ 0 := by
      rw [hu_eq]
      refine prod_ne_zero_iff.mpr fun p hp ↦ ?_
      rcases mem_union.mp hp with hp0 | hpS
      · exact (Nat.mem_primeFactors.mp hp0).1.ne_zero
      · obtain ⟨j, _, hpj⟩ := mem_biUnion.mp hpS
        exact (hS_pr j hpj).ne_zero
    have hu_pf : (uFn S).primeFactors = P := by
      rw [hu_eq]
      refine Nat.primeFactors_prod fun p hp ↦ ?_
      rcases mem_union.mp hp with hp0 | hpS
      · exact (Nat.mem_primeFactors.mp hp0).1
      · obtain ⟨j, _, hpj⟩ := mem_biUnion.mp hpS
        exact hS_pr j hpj
    have hu_sq : Squarefree (uFn S) := by
      have : ∀ s : Finset ℕ, (∀ p ∈ s, p.Prime) → Squarefree (∏ p ∈ s, p) := by
        intro s
        induction s using Finset.induction_on with
        | empty => intro _; simp
        | @insert p s' hps ih =>
          intro hpr
          rw [prod_insert hps]
          have hp_pr := hpr p (mem_insert_self p s')
          have hs'_pr : ∀ q ∈ s', q.Prime := fun q hq ↦ hpr q (mem_insert_of_mem hq)
          have hcop : Nat.Coprime p (∏ q ∈ s', q) :=
            nat_coprime_prod_right fun q hq ↦
              (hp_pr.coprime_iff_not_dvd).mpr fun hd ↦
                hps (((hs'_pr q hq).dvd_iff_eq hp_pr.ne_one).mp hd ▸ hq)
          exact (Nat.squarefree_mul hcop).mpr ⟨hp_pr.squarefree, ih hs'_pr⟩
      rw [hu_eq]
      refine this P fun p hp ↦ ?_
      rcases mem_union.mp hp with hp0 | hpS
      · exact (Nat.mem_primeFactors.mp hp0).1
      · obtain ⟨j, _, hpj⟩ := mem_biUnion.mp hpS
        exact hS_pr j hpj
    rw [sqfree_dvd_iff hu_ne hx0 hu_sq hxsq, hu_pf, union_subset_iff,
      ← sqfree_dvd_iff (hc_ne 0) hx0 (hc_sqf 0) hxsq, biUnion_subset_iff_forall_subset]
    refine and_congr_right fun _ ↦ forall_congr' fun j ↦ ?_
    simp only [mem_univ, true_implies, subset_inter_iff, and_iff_left (hS_ssub hS j).subset]
  have hsum_eval {x : ℕ} (hx : x ∈ B₀) :
      (∑ S : Tset, (if uFn S.1 ∣ x then (1 : ZMod 2) else 0)) =
        if c 0 ∣ x then
          ∏ j : Fin r,
            ((((D j).powerset.erase (D j)).filter fun A ↦ A ⊆ x.primeFactors ∩ D j).card : ZMod 2)
        else 0 := by
    have hattach : (∑ S : Tset, (if uFn S.1 ∣ x then (1 : ZMod 2) else 0)) =
        (((Tset.filter fun S ↦ uFn S ∣ x).card : ℕ) : ZMod 2) := by
      rw [univ_eq_attach, sum_attach Tset (fun S ↦ if uFn S ∣ x then (1 : ZMod 2) else 0),
        ← sum_filter, sum_const, nsmul_eq_mul, mul_one]
    rw [hattach]
    by_cases hc0 : c 0 ∣ x
    · rw [if_pos hc0]
      have hflt : Tset.filter (fun S ↦ uFn S ∣ x) =
          Fintype.piFinset fun j ↦
            ((D j).powerset.erase (D j)).filter fun A ↦ A ⊆ x.primeFactors ∩ D j := by
        ext S
        simp only [Tset, mem_filter, Fintype.mem_piFinset]
        refine ⟨fun ⟨hS, hd⟩ j ↦ ⟨hS j,
            ((hu_dvd_iff (Fintype.mem_piFinset.mpr hS) hx).mp hd).2 j⟩,
          fun h ↦ ⟨fun j ↦ (h j).1,
            (hu_dvd_iff (Fintype.mem_piFinset.mpr fun j ↦ (h j).1) hx).mpr
              ⟨hc0, fun j ↦ (h j).2⟩⟩⟩
      rw [hflt, Fintype.card_piFinset, Nat.cast_prod]
    · rw [if_neg hc0]
      have hempty : Tset.filter (fun S ↦ uFn S ∣ x) = ∅ := by
        ext S; simp only [mem_filter, notMem_empty, iff_false]
        exact fun ⟨hS, hd⟩ ↦ hc0 ((hu_dvd_iff hS hx).mp hd).1
      rw [hempty, card_empty, Nat.cast_zero]
  have htwo_zmod : (2 : ZMod 2) = 0 := by decide
  refine ⟨Tset, inferInstance, fun s ↦ uFn s.1, fun s ↦ hu_bound s.2, ?_, ?_⟩
  · -- P_a(a) = 1
    have hc0a : c 0 ∣ a := hclast ▸ hc_dvd (Nat.zero_le r)
    rw [hsum_eval haB, if_pos hc0a]
    refine prod_eq_one fun j _ ↦ ?_
    have hDj_sub : D j ⊆ a.primeFactors :=
      sdiff_subset.trans (hclast ▸ hc_pf (Nat.succ_le_of_lt j.2))
    have hflt : (((D j).powerset.erase (D j)).filter fun A ↦ A ⊆ a.primeFactors ∩ D j) =
        (D j).powerset.erase (D j) := by
      rw [inter_eq_right.mpr hDj_sub, filter_eq_self]
      intro A hA; exact mem_powerset.mp (mem_of_mem_erase hA)
    have hmem : D j ∈ (D j).powerset := mem_powerset.mpr Subset.rfl
    have hc_pos : 1 ≤ (D j).card := card_pos.mpr (hD_ne j)
    have hpow_ge : 1 ≤ 2 ^ (D j).card := Nat.one_le_two_pow
    rw [hflt, card_erase_of_mem hmem, card_powerset]
    have hpow0 : ((2 ^ (D j).card : ℕ) : ZMod 2) = 0 := by
      rw [Nat.cast_pow, Nat.cast_ofNat, htwo_zmod, zero_pow (by omega)]
    have hadd : (((2 ^ (D j).card - 1 : ℕ) : ZMod 2)) + 1 = 0 := by
      have hnat : ((2 ^ (D j).card - 1 + 1 : ℕ) : ZMod 2) = 0 := by
        rwa [Nat.sub_add_cancel hpow_ge]
      simpa only [Nat.cast_add, Nat.cast_one] using hnat
    have h11 : (1 : ZMod 2) + 1 = 0 := by decide
    exact add_right_cancel (hadd.trans h11.symm)
  · -- P_a(x) = 0 for x ∈ depthLayer B₀ r, x ≠ a
    intro x hx hxa
    have hxB : x ∈ B₀ := (mem_filter.mp hx).1
    rw [hsum_eval hxB]
    by_cases hc0x : c 0 ∣ x
    · rw [if_pos hc0x]
      have hnot_r : ¬ c ⟨r, Nat.lt_succ_self r⟩ ∣ x := by
        rw [hclast]; exact depthLayer_primitive h2 r ha hx hxa.symm
      -- Find minimal k₀ ≤ r with ¬ c k₀ ∣ x
      have hex : ∃ k : ℕ, ∃ hk : k ≤ r, ¬ c ⟨k, Nat.lt_succ_of_le hk⟩ ∣ x :=
        ⟨r, le_rfl, hnot_r⟩
      let k₀ : ℕ := Nat.find hex
      obtain ⟨hk₀_le, hk₀_ndvd⟩ := Nat.find_spec hex
      have hk₀_pos : 1 ≤ k₀ := by
        by_contra h0
        have hk0 : k₀ = 0 := by omega
        have hc0_eq : c ⟨k₀, Nat.lt_succ_of_le hk₀_le⟩ = c 0 := by
          congr 1; exact Fin.ext hk0
        exact hk₀_ndvd (hc0_eq.symm ▸ hc0x)
      let jstar : Fin r := ⟨k₀ - 1, by omega⟩
      have hcj_dvd : c jstar.castSucc ∣ x := by
        have hlt : k₀ - 1 < k₀ := by omega
        have hmin := Nat.find_min hex hlt
        push Not at hmin
        exact hmin (by omega)
      have hcj1_ndvd : ¬ c jstar.succ ∣ x := by
        have hfin : jstar.succ = ⟨k₀, Nat.lt_succ_of_le hk₀_le⟩ := Fin.ext (by simp [jstar]; omega)
        rw [hfin]; exact hk₀_ndvd
      have hx_ndvd_cj1 : ¬ x ∣ c jstar.succ := fun hd ↦
        depthLayer_primitive h2 r hx ha hxa
          (hd.trans (hclast ▸ hc_dvd (Nat.succ_le_of_lt jstar.2)))
      have hgcd_ne : Nat.gcd (c jstar.succ) x ≠ c jstar.castSucc := fun heq ↦
        hgcd _ (hcmem jstar.succ) x hxB hcj1_ndvd hx_ndvd_cj1 (heq ▸ hcmem jstar.castSucc)
      set E : Finset ℕ := x.primeFactors ∩ D jstar
      have hx0 : x ≠ 0 := Nat.ne_of_gt (lt_of_lt_of_le (by decide) (h2 x hxB))
      have hpf_sub : (c jstar.castSucc).primeFactors ⊆ x.primeFactors :=
        (sqfree_dvd_iff (hc_ne _) hx0 (hc_sqf _) (hsqf x hxB)).mp hcj_dvd
      have hpf_union : (c jstar.succ).primeFactors = (c jstar.castSucc).primeFactors ∪ D jstar :=
        (union_sdiff_of_subset (hc_pf (Nat.le_succ jstar.1))).symm
      have hE_ssub : E ⊂ D jstar := by
        refine Finset.ssubset_iff_subset_ne.mpr ⟨inter_subset_right, fun heq ↦ hcj1_ndvd ?_⟩
        rw [sqfree_dvd_iff (hc_ne _) hx0 (hc_sqf _) (hsqf x hxB), hpf_union]
        have hDsub : D jstar ⊆ x.primeFactors := fun p hp ↦ (mem_inter.mp (heq ▸ hp)).1
        exact union_subset hpf_sub hDsub
      have hE_ne : E.Nonempty := by
        by_contra hempty
        rw [not_nonempty_iff_eq_empty] at hempty
        apply hgcd_ne
        have hg0 : Nat.gcd (c jstar.succ) x ≠ 0 := Nat.gcd_ne_zero_left (hc_ne _)
        have hgsq : Squarefree (Nat.gcd (c jstar.succ) x) :=
          (hc_sqf jstar.succ).squarefree_of_dvd (Nat.gcd_dvd_left _ _)
        rw [sqfree_eq_iff hg0 (hc_ne _) hgsq (hc_sqf _), primeFactors_gcd_eq (hc_ne _) hx0,
          hpf_union, union_inter_distrib_right, inter_eq_left.mpr hpf_sub,
          inter_comm (D jstar), show x.primeFactors ∩ D jstar = E from rfl, hempty, union_empty]
      have hflt_j : (((D jstar).powerset.erase (D jstar)).filter fun A ↦ A ⊆ E) = E.powerset := by
        ext A
        simp only [mem_filter, mem_erase, mem_powerset]
        refine ⟨fun h ↦ h.2, fun hAE ↦ ⟨⟨fun hAD ↦ ?_, hAE.trans hE_ssub.subset⟩, hAE⟩⟩
        exact hE_ssub.not_subset (hAD ▸ hAE)
      have hfac0 :
          ((((D jstar).powerset.erase (D jstar)).filter fun A ↦ A ⊆ E).card : ZMod 2) = 0 := by
        rw [hflt_j, card_powerset, Nat.cast_pow, Nat.cast_ofNat, htwo_zmod,
          zero_pow (card_pos.mpr hE_ne).ne']
      exact prod_eq_zero (mem_univ jstar) hfac0
    · rw [if_neg hc0x]

private lemma lt_five_pow : ∀ e : ℕ, e < 5 ^ e
  | 0 => by decide
  | k + 1 => by have := lt_five_pow k; rw [Nat.pow_succ]; omega

/-- **Theorem 1.3 (Greedy `𝔽₂` divisibility basis and `5`-adic scale partition)**. -/
private lemma greedy_divisibility_basis {B₀ : Finset ℕ} (hB : IsRough5SqfreeSet B₀)
    {r : ℕ} (_hr : 1 ≤ r) :
    let L := depthLayer B₀ r
    let a := L.orderEmbOfFin rfl
    ∃ (w e : Fin L.card → ℕ),
      Function.Injective w ∧
      (∀ t : Fin L.card, 1 ≤ w t ∧ Squarefree (w t) ∧ r ≤ e t ∧ 5 ^ e t * w t ≤ a t) ∧
      ∀ e₀ ≥ r, ∀ t₁ t₂ : Fin L.card, e t₁ = e₀ → e t₂ = e₀ → w t₁ ≠ w t₂ → ¬ w t₁ ∣ w t₂ := by
  classical
  have ⟨h2, hsqf, hrough, _⟩ := hB
  set L : Finset ℕ := depthLayer B₀ r
  set m : ℕ := L.card
  set a : Fin m ↪o ℕ := L.orderEmbOfFin rfl
  have ha_mem (j : Fin m) : a j ∈ L := orderEmbOfFin_mem L rfl j
  have ha_B (j : Fin m) : a j ∈ B₀ := (mem_filter.mp (ha_mem j)).1
  let U : Finset ℕ := L.biUnion Nat.divisors
  have hU_props {u : ℕ} (hu : u ∈ U) :
      1 ≤ u ∧ Squarefree u ∧ (∀ p : ℕ, p.Prime → p ∣ u → 5 ≤ p) ∧
      ∀ d : ℕ, d ∣ u → d ∈ U := by
    obtain ⟨x, hxL, hux⟩ := mem_biUnion.mp hu
    have hxB : x ∈ B₀ := (mem_filter.mp hxL).1
    obtain ⟨hux_dvd, hx0⟩ := Nat.mem_divisors.mp hux
    have hu0 : u ≠ 0 := fun h ↦ hx0 (zero_dvd_iff.mp (h ▸ hux_dvd))
    refine ⟨Nat.pos_of_ne_zero hu0, (hsqf x hxB).squarefree_of_dvd hux_dvd,
      fun p hp hpu ↦ hrough x hxB p hp (hpu.trans hux_dvd),
      fun d hdu ↦ mem_biUnion.mpr ⟨x, hxL, Nat.mem_divisors.mpr ⟨hdu.trans hux_dvd, hx0⟩⟩⟩
  have ha_U (j : Fin m) : a j ∈ U := by
    have h0 : a j ≠ 0 := Nat.ne_of_gt (lt_of_lt_of_le (by decide) (h2 _ (ha_B j)))
    exact mem_biUnion.mpr ⟨a j, ha_mem j, Nat.mem_divisors.mpr ⟨dvd_rfl, h0⟩⟩
  -- Suffix types and divisibility vectors over K = ZMod 2
  let It (t : ℕ) : Type := {j : Fin m // t ≤ (j : ℕ)}
  let vt (t u : ℕ) : It t → ZMod 2 := fun j ↦ if u ∣ a j.1 then 1 else 0
  let Vt (t u : ℕ) : Submodule (ZMod 2) (It t → ZMod 2) :=
    Submodule.span (ZMod 2) ((fun u' ↦ vt t u') '' {u' : ℕ | u' ∈ U ∧ u' < u})
  let Δ (t : ℕ) : Finset ℕ := U.filter fun u ↦ vt t u ∉ Vt t u
  -- Claim 1.3a: linear independence of (vt t u)_{u ∈ Δ t}
  have hlin_ind (t : ℕ) (α : ℕ → ZMod 2)
      (hsum : ∑ u ∈ Δ t, α u • vt t u = 0) : ∀ u ∈ Δ t, α u = 0 := by
    by_contra! hex
    obtain ⟨u₀, hu₀, hα₀⟩ := hex
    let S : Finset ℕ := (Δ t).filter fun u ↦ α u ≠ 0
    have hSne : S.Nonempty := ⟨u₀, mem_filter.mpr ⟨hu₀, hα₀⟩⟩
    let ustar : ℕ := S.max' hSne
    have hustar_mem : ustar ∈ S := max'_mem S hSne
    obtain ⟨hustar_Δ, hα_star⟩ := mem_filter.mp hustar_mem
    obtain ⟨_, hustar_notV⟩ := mem_filter.mp hustar_Δ
    have hsumS : ∑ u ∈ S, α u • vt t u = 0 := by
      rw [← hsum, sum_filter]
      refine sum_congr rfl fun u _ ↦ ?_
      by_cases h : α u = 0 <;> simp [h]
    rw [← add_sum_erase _ _ hustar_mem] at hsumS
    have hα1 : α ustar = 1 := by
      have : ∀ x : ZMod 2, x ≠ 0 → x = 1 := by decide
      exact this (α ustar) hα_star
    have heq : vt t ustar = ∑ u ∈ S.erase ustar, (-α u) • vt t u := by
      rw [hα1, one_smul] at hsumS
      have h1 : vt t ustar = -(∑ u ∈ S.erase ustar, α u • vt t u) :=
        eq_neg_of_add_eq_zero_left hsumS
      rw [h1, ← neg_one_smul (ZMod 2), smul_sum]
      refine sum_congr rfl fun u _ ↦ ?_
      rw [smul_smul, neg_one_mul]
    have hinV : vt t ustar ∈ Vt t ustar := by
      rw [heq]
      refine Submodule.sum_mem _ fun u hu ↦ Submodule.smul_mem _ _ (Submodule.subset_span ?_)
      have huS : u ∈ S := mem_of_mem_erase hu
      have hne : u ≠ ustar := ne_of_mem_erase hu
      have huU : u ∈ U := (mem_filter.mp (mem_filter.mp huS).1).1
      exact ⟨u, ⟨huU, lt_of_le_of_ne (le_max' S u huS) hne⟩, rfl⟩
    exact hustar_notV hinV
  -- Claim 1.3b: bounded span
  let Wt (t u : ℕ) : Submodule (ZMod 2) (It t → ZMod 2) :=
    Submodule.span (ZMod 2) ((fun z ↦ vt t z) '' {z : ℕ | z ∈ Δ t ∧ z ≤ u})
  have hWt_mono (t : ℕ) {u₁ u₂ : ℕ} (hle : u₁ ≤ u₂) : Wt t u₁ ≤ Wt t u₂ :=
    Submodule.span_mono (Set.image_mono fun _ ⟨hz, hzu⟩ ↦ ⟨hz, hzu.trans hle⟩)
  have hbdd_span (t : ℕ) : ∀ u, u ∈ U → vt t u ∈ Wt t u := by
    intro u
    induction u using Nat.strong_induction_on with
    | h u ih =>
      intro huU
      by_cases hnot : vt t u ∉ Vt t u
      · exact Submodule.subset_span ⟨u, ⟨mem_filter.mpr ⟨huU, hnot⟩, le_rfl⟩, rfl⟩
      · push Not at hnot
        have hsub : Vt t u ≤ Wt t u := by
          rw [Submodule.span_le]
          rintro _ ⟨u', ⟨hu'U, hu'lt⟩, rfl⟩
          exact hWt_mono t hu'lt.le (ih u' hu'lt hu'U)
        exact hsub hnot
  -- Claim 1.3c: (Δ t).card = m - t for t ≤ m
  have hΔ_card {t : ℕ} (ht : t ≤ m) : (Δ t).card = m - t := by
    have hli : LinearIndependent (ZMod 2) (fun u : Δ t ↦ vt t u.1) := by
      rw [Fintype.linearIndependent_iff]
      intro g hg u
      let α : ℕ → ZMod 2 := fun z ↦ if hz : z ∈ Δ t then g ⟨z, hz⟩ else 0
      have hsum : ∑ z ∈ Δ t, α z • vt t z = 0 := by
        rw [← sum_attach (Δ t) (fun z ↦ α z • vt t z), ← univ_eq_attach]
        have : (∑ z : Δ t, α z.1 • vt t z.1) = ∑ z : Δ t, g z • vt t z.1 :=
          sum_congr rfl fun z _ ↦ by simp only [α, dif_pos z.2]
        exact this.trans hg
      simpa only [α, dif_pos u.2] using hlin_ind t α hsum u.1 u.2
    have hspan : ⊤ ≤ Submodule.span (ZMod 2) (Set.range fun u : Δ t ↦ vt t u.1) := by
      intro f _
      have hf : f = ∑ j : It t, f j • vt t (a j.1) := by
        ext j'
        simp only [Finset.sum_apply, Pi.smul_apply, vt, smul_eq_mul]
        rw [sum_eq_single j' (fun j _ hne ↦ ?_) (fun h ↦ (h (mem_univ j')).elim)]
        · simp
        · have hne' : a j.1 ≠ a j'.1 := fun h ↦ hne (Subtype.ext (a.injective h))
          have hnd : ¬ a j.1 ∣ a j'.1 := depthLayer_primitive h2 r (ha_mem j.1) (ha_mem j'.1) hne'
          simp [hnd]
      rw [hf]
      refine Submodule.sum_mem _ fun j _ ↦ Submodule.smul_mem _ _ ?_
      have hmem := hbdd_span t (a j.1) (ha_U j.1)
      refine Submodule.span_mono ?_ hmem
      rintro _ ⟨z, ⟨hzΔ, _⟩, rfl⟩
      exact ⟨⟨z, hzΔ⟩, rfl⟩
    let b := Module.Basis.mk hli hspan
    have hfr := Module.finrank_eq_card_basis b
    rw [Module.finrank_fintype_fun_eq_card, Fintype.card_coe] at hfr
    have hcard_It : Fintype.card (It t) = m - t := by
      have heq_c : Fintype.card (It t) = Fintype.card (Fin (m - t)) :=
        Fintype.card_congr
          { toFun := fun j : It t ↦
              (⟨j.1.1 - t, by have := j.1.2; have := j.2; omega⟩ : Fin (m - t))
            invFun := fun k : Fin (m - t) ↦
              (⟨⟨t + k.1, by have := k.2; omega⟩, Nat.le_add_right t k.1⟩ : It t)
            left_inv := fun j ↦ by
              apply Subtype.ext; apply Fin.ext; change t + (j.1.1 - t) = j.1.1
              have := j.2; omega
            right_inv := fun k ↦ by
              apply Fin.ext; change t + k.1 - t = k.1; omega }
      simpa only [Fintype.card_fin] using heq_c
    omega
  -- Claim 1.3d: nesting Δ (t + 1) ⊆ Δ t and unique shell element w t
  let res (t : ℕ) : (It t → ZMod 2) →ₗ[ZMod 2] (It (t + 1) → ZMod 2) :=
    { toFun := fun g j ↦ g ⟨j.1, le_of_lt (Nat.lt_of_succ_le j.2)⟩
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  have hres_vt (t u : ℕ) : res t (vt t u) = vt (t + 1) u := rfl
  have hΔ_nest (t : ℕ) : Δ (t + 1) ⊆ Δ t := by
    intro u hu
    obtain ⟨huU, hunot⟩ := mem_filter.mp hu
    refine mem_filter.mpr ⟨huU, fun hin ↦ hunot ?_⟩
    have hmap : res t (vt t u) ∈ Submodule.map (res t) (Vt t u) := Submodule.mem_map_of_mem hin
    rw [hres_vt] at hmap
    have hle : Submodule.map (res t) (Vt t u) ≤ Vt (t + 1) u := by
      rw [Submodule.map_span, Submodule.span_le]
      rintro _ ⟨_, ⟨u', hu', rfl⟩, rfl⟩
      exact Submodule.subset_span ⟨u', hu', rfl⟩
    exact hle hmap
  have hΔ_nest_le {t s : ℕ} (hts : t ≤ s) : Δ s ⊆ Δ t := by
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hts
    clear hts
    induction k with
    | zero => exact Subset.rfl
    | succ d ih => exact (hΔ_nest (t + d)).trans ih
  have hshell_one (t : Fin m) : (Δ t.1 \ Δ (t.1 + 1)).card = 1 := by
    rw [card_sdiff_of_subset (hΔ_nest t.1), hΔ_card t.2.le, hΔ_card (Nat.succ_le_of_lt t.2)]
    have := t.2; omega
  let w : Fin m → ℕ := fun t ↦ Classical.choose (card_eq_one.mp (hshell_one t))
  have hw_eq (t : Fin m) : Δ t.1 \ Δ (t.1 + 1) = {w t} :=
    Classical.choose_spec (card_eq_one.mp (hshell_one t))
  have hw_mem (t : Fin m) : w t ∈ Δ t.1 ∧ w t ∉ Δ (t.1 + 1) := by
    have : w t ∈ Δ t.1 \ Δ (t.1 + 1) := by rw [hw_eq t]; exact mem_singleton_self _
    exact mem_sdiff.mp this
  have hw_U (t : Fin m) : w t ∈ U := (mem_filter.mp (hw_mem t).1).1
  -- Claim 1.3e: divisor-closedness of Δ t
  have hΔ_div (t : ℕ) {z d : ℕ} (hz : z ∈ Δ t) (hd : d ∣ z) : d ∈ Δ t := by
    obtain ⟨hzU, hz_notV⟩ := mem_filter.mp hz
    obtain ⟨hz1, hzsq, _, hzdiv⟩ := hU_props hzU
    have hdU : d ∈ U := hzdiv d hd
    obtain ⟨y, hzy⟩ := hd
    have hy1 : 1 ≤ y := by
      rcases Nat.eq_zero_or_pos y with rfl | hpos
      · simp at hzy; omega
      · exact hpos
    have hcop : Nat.Coprime d y := by
      by_contra hnc
      obtain ⟨p, hp, hpd, hpy⟩ := Nat.Prime.not_coprime_iff_dvd.mp hnc
      have hmul : p * p ∣ z := hzy ▸ mul_dvd_mul hpd hpy
      exact hp.not_isUnit (hzsq p hmul)
    have hlcm_dy : Nat.lcm d y = z := by rw [hcop.lcm_eq_mul, hzy]
    let My : (It t → ZMod 2) →ₗ[ZMod 2] (It t → ZMod 2) :=
      { toFun := fun g j ↦ g j * vt t y j
        map_add' := fun g₁ g₂ ↦ funext fun j ↦ add_mul (g₁ j) (g₂ j) _
        map_smul' := fun c g ↦ funext fun j ↦ mul_assoc c (g j) _ }
    have hMy_vt (u : ℕ) : My (vt t u) = vt t (Nat.lcm u y) := by
      ext j
      simp only [My, LinearMap.coe_mk, AddHom.coe_mk, vt, Nat.lcm_dvd_iff]
      by_cases h1 : u ∣ a j.1 <;> by_cases h2' : y ∣ a j.1 <;> simp [h1, h2']
    by_contra hd_not
    have hd_inV : vt t d ∈ Vt t d := by
      by_contra hnot; exact hd_not (mem_filter.mpr ⟨hdU, hnot⟩)
    have hz_in : vt t z ∈ Submodule.map My (Vt t d) := by
      have : My (vt t d) = vt t z := by rw [hMy_vt, hlcm_dy]
      rw [← this]; exact Submodule.mem_map_of_mem hd_inV
    have hsub : Submodule.map My (Vt t d) ≤ Vt t z := by
      rw [Submodule.map_span, Submodule.span_le]
      rintro _ ⟨_, ⟨u, ⟨_, hult⟩, rfl⟩, rfl⟩
      rw [hMy_vt]
      have hlcm_lt : Nat.lcm u y < z := by
        calc
          Nat.lcm u y ≤ u * y := Nat.div_le_self _ _
          _ < d * y := Nat.mul_lt_mul_of_pos_right hult hy1
          _ = z := hzy.symm
      by_cases hqU : Nat.lcm u y ∈ U
      · exact Submodule.subset_span ⟨Nat.lcm u y, ⟨hqU, hlcm_lt⟩, rfl⟩
      · have hzero : vt t (Nat.lcm u y) = 0 := by
          ext j; simp only [vt, Pi.zero_apply, ite_eq_right_iff]
          intro hdv
          have haj0 : a j.1 ≠ 0 := Nat.ne_of_gt (lt_of_lt_of_le (by decide) (h2 _ (ha_B j.1)))
          exact (hqU (mem_biUnion.mpr ⟨a j.1, ha_mem j.1, Nat.mem_divisors.mpr ⟨hdv, haj0⟩⟩)).elim
        rw [hzero]; exact Submodule.zero_mem _
    exact hz_notV (hsub hz_in)
  -- Claim 1.3f: no forward divisibility and injectivity of w
  have hw_no_fwd {t₁ t₂ : Fin m} (hlt : t₁ < t₂) : ¬ w t₁ ∣ w t₂ := by
    intro hdvd
    have hmem2 : w t₂ ∈ Δ (t₁.1 + 1) := hΔ_nest_le (Nat.succ_le_of_lt hlt) (hw_mem t₂).1
    exact (hw_mem t₁).2 (hΔ_div (t₁.1 + 1) hmem2 hdvd)
  have hw_inj : Function.Injective w := by
    intro t₁ t₂ heq
    rcases lt_trichotomy t₁ t₂ with h | h | h
    · exact (hw_no_fwd h (heq ▸ dvd_rfl)).elim
    · exact h
    · exact (hw_no_fwd h (heq.symm ▸ dvd_rfl)).elim
  -- Claim 1.3g: 5^r * w t ≤ a t
  have hw_comp (t : Fin m) : 5 ^ r * w t ≤ a t := by
    obtain ⟨ι, _, u, hu_bd, hdiag, hoff⟩ := exists_mod2_diag_indicator hB (ha_mem t)
    let fn : It t.1 → ZMod 2 := ∑ s : ι, vt t.1 (u s)
    have hfn_diag : fn ⟨t, le_rfl⟩ = 1 := by
      simpa only [fn, Finset.sum_apply, vt] using hdiag
    have hfn_res : res t.1 fn = 0 := by
      ext j
      have hne : a j.1 ≠ a t := fun h ↦ by
        have heq : j.1.1 = t.1 := congr_arg Fin.val (a.injective h)
        have hj : t.1 + 1 ≤ j.1.1 := j.2
        omega
      have hval := hoff (a j.1) (ha_mem j.1) hne
      simpa only [res, LinearMap.coe_mk, AddHom.coe_mk, fn, Finset.sum_apply, vt,
        Pi.zero_apply] using hval
    let G : Finset ℕ := (Δ t.1).filter fun z ↦ 5 ^ r * z ≤ a t
    have hfn_inG : fn ∈ Submodule.span (ZMod 2) ((fun z ↦ vt t.1 z) '' (G : Set ℕ)) := by
      refine Submodule.sum_mem _ fun s _ ↦ ?_
      obtain ⟨hus_dvd, hus_le⟩ := hu_bd s
      have hat0 : a t ≠ 0 := Nat.ne_of_gt (lt_of_lt_of_le (by decide) (h2 _ (ha_B t)))
      have hus_U : u s ∈ U :=
        mem_biUnion.mpr ⟨a t, ha_mem t, Nat.mem_divisors.mpr ⟨hus_dvd, hat0⟩⟩
      refine Submodule.span_mono ?_ (hbdd_span t.1 (u s) hus_U)
      rintro _ ⟨z, ⟨hzΔ, hzu⟩, rfl⟩
      exact ⟨z, mem_coe.mpr (mem_filter.mpr ⟨hzΔ,
        (Nat.mul_le_mul_left (5 ^ r) hzu).trans hus_le⟩), rfl⟩
    -- Express fn as a finite linear combination over G
    have hex_comb : ∃ α : ℕ → ZMod 2, fn = ∑ z ∈ G, α z • vt t.1 z := by
      have hsp : ∀ g ∈ Submodule.span (ZMod 2) ((fun z ↦ vt t.1 z) '' (G : Set ℕ)),
          ∃ α : ℕ → ZMod 2, g = ∑ z ∈ G, α z • vt t.1 z := by
        intro g hg
        refine Submodule.span_induction ?_ ?_ ?_ ?_ hg
        · rintro _ ⟨z₀, hz₀, rfl⟩
          refine ⟨fun z ↦ if z = z₀ then 1 else 0, ?_⟩
          rw [sum_eq_single z₀ (fun z _ hne ↦ by simp [hne])
            (fun h ↦ (h (mem_coe.mp hz₀)).elim)]
          simp
        · exact ⟨fun _ ↦ 0, by simp⟩
        · rintro _ _ _ _ ⟨α₁, rfl⟩ ⟨α₂, rfl⟩
          refine ⟨fun z ↦ α₁ z + α₂ z, ?_⟩
          simp_rw [add_smul, sum_add_distrib]
        · rintro c _ _ ⟨α₁, rfl⟩
          refine ⟨fun z ↦ c * α₁ z, ?_⟩
          rw [smul_sum]; simp_rw [smul_smul]
      exact hsp fn hfn_inG
    obtain ⟨α, hα⟩ := hex_comb
    by_contra! hgt
    have hG_sub : G ⊆ Δ (t.1 + 1) := by
      intro z hz
      obtain ⟨hzΔ, hzle⟩ := mem_filter.mp hz
      by_contra hznot
      have hzs : z ∈ Δ t.1 \ Δ (t.1 + 1) := mem_sdiff.mpr ⟨hzΔ, hznot⟩
      rw [hw_eq t, mem_singleton] at hzs
      subst hzs; omega
    have hres_sum : ∑ z ∈ Δ (t.1 + 1), (if z ∈ G then α z else 0) • vt (t.1 + 1) z = 0 := by
      have h1 : ∑ z ∈ Δ (t.1 + 1), (if z ∈ G then α z else 0) • vt (t.1 + 1) z =
          ∑ z ∈ G, α z • vt (t.1 + 1) z := by
        simp_rw [ite_smul, zero_smul, ← sum_filter, filter_mem_eq_inter,
          inter_eq_right.mpr hG_sub]
      rw [h1, ← hfn_res, hα, map_sum]
      refine sum_congr rfl fun z _ ↦ by rw [map_smul, hres_vt]
    have hall0 : ∀ z ∈ G, α z = 0 := fun z hz ↦ by
      simpa only [if_pos hz] using hlin_ind (t.1 + 1) _ hres_sum z (hG_sub hz)
    have hfn0 : fn = 0 := by
      rw [hα]; exact sum_eq_zero fun z hz ↦ by rw [hall0 z hz, zero_smul]
    have h10 : (1 : ZMod 2) = 0 := by rw [← hfn_diag, hfn0]; rfl
    exact one_ne_zero h10
  -- Define 5-adic scale e t := max {e' ≤ a t : 5^{e'} * w t ≤ a t}
  have hEt_ne (t : Fin m) : ((range (a t + 1)).filter fun e' ↦ 5 ^ e' * w t ≤ a t).Nonempty := by
    have hw1 : 1 ≤ w t := (hU_props (hw_U t)).1
    have hr_le : r ≤ a t :=
      (le_of_lt (lt_five_pow r)).trans ((Nat.le_mul_of_pos_right _ hw1).trans (hw_comp t))
    exact ⟨r, mem_filter.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le hr_le), hw_comp t⟩⟩
  let e : Fin m → ℕ := fun t ↦
    ((range (a t + 1)).filter fun e' ↦ 5 ^ e' * w t ≤ a t).max' (hEt_ne t)
  have he_spec (t : Fin m) :
      r ≤ e t ∧ 5 ^ e t * w t ≤ a t ∧ a t < 5 ^ (e t + 1) * w t := by
    have hw1 : 1 ≤ w t := (hU_props (hw_U t)).1
    have hr_le : r ≤ a t :=
      (le_of_lt (lt_five_pow r)).trans ((Nat.le_mul_of_pos_right _ hw1).trans (hw_comp t))
    have hr_mem : r ∈ (range (a t + 1)).filter fun e' ↦ 5 ^ e' * w t ≤ a t :=
      mem_filter.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le hr_le), hw_comp t⟩
    have hmem := max'_mem _ (hEt_ne t)
    refine ⟨le_max' _ r hr_mem, (mem_filter.mp hmem).2, ?_⟩
    by_contra! hle
    have he1_le : e t + 1 ≤ a t :=
      (le_of_lt (lt_five_pow (e t + 1))).trans ((Nat.le_mul_of_pos_right _ hw1).trans hle)
    have h1 := le_max' ((range (a t + 1)).filter fun k ↦ 5 ^ k * w t ≤ a t) (e t + 1)
      (mem_filter.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le he1_le), hle⟩)
    change e t + 1 ≤ e t at h1
    omega
  refine ⟨w, e, hw_inj, fun t ↦ ?_, fun e₀ _ t₁ t₂ he1 he2 hne hdvd ↦ ?_⟩
  · obtain ⟨hw1, hwsq, _, _⟩ := hU_props (hw_U t)
    obtain ⟨hre, hle, _⟩ := he_spec t
    exact ⟨hw1, hwsq, hre, hle⟩
  · rcases lt_trichotomy t₁ t₂ with hlt | rfl | hgt
    · exact hw_no_fwd hlt hdvd
    · exact hne rfl
    · have hat_lt : a t₂ < a t₁ := a.strictMono hgt
      obtain ⟨q, hq⟩ := hdvd
      obtain ⟨hw2_1, _, hw2_r5, _⟩ := hU_props (hw_U t₂)
      have hq0 : q ≠ 0 := fun h ↦ by simp [h] at hq; omega
      have hq1 : q ≠ 1 := fun h ↦ hne (by simp [h] at hq; exact hq.symm)
      have hp_pr : q.minFac.Prime := Nat.minFac_prime hq1
      have hp_dvd_q : q.minFac ∣ q := Nat.minFac_dvd q
      have hp_dvd_w2 : q.minFac ∣ w t₂ := hq ▸ dvd_mul_of_dvd_right hp_dvd_q (w t₁)
      have hq5 : 5 ≤ q :=
        (hw2_r5 q.minFac hp_pr hp_dvd_w2).trans (Nat.le_of_dvd (by omega) hp_dvd_q)
      have hw_5 : 5 * w t₁ ≤ w t₂ := by
        rw [hq, mul_comm (w t₁) q]; exact Nat.mul_le_mul_right (w t₁) hq5
      have h1 : a t₁ < 5 ^ (e₀ + 1) * w t₁ := he1 ▸ (he_spec t₁).2.2
      have h2' : 5 ^ e₀ * w t₂ ≤ a t₂ := he2 ▸ (he_spec t₂).2.1
      have h3 : 5 ^ (e₀ + 1) * w t₁ ≤ 5 ^ e₀ * w t₂ := by
        rw [Nat.pow_succ, mul_assoc]; exact Nat.mul_le_mul_left _ hw_5
      omega

end GreedyBasis

/-! ### Section 2: Canonical Factorization and Universal Weight-Sum Bound `Z₀ = 35` -/

section CanonicalWeights

private def IsSmooth23 (s : ℕ) : Prop :=
  1 ≤ s ∧ ∀ p : ℕ, p.Prime → p ∣ s → p = 2 ∨ p = 3

private def IsRough5Sqfull (d : ℕ) : Prop :=
  1 ≤ d ∧ ∀ p : ℕ, p.Prime → p ∣ d → 5 ≤ p ∧ p ^ 2 ∣ d

private def IsRough5Sqfree (u : ℕ) : Prop :=
  1 ≤ u ∧ Squarefree u ∧ ∀ p : ℕ, p.Prime → p ∣ u → 5 ≤ p

private noncomputable def partSmooth (n : ℕ) : ℕ :=
  2 ^ (n.factorization 2) * 3 ^ (n.factorization 3)

private noncomputable def partSqfull (n : ℕ) : ℕ :=
  ∏ p ∈ n.primeFactors with 5 ≤ p ∧ 2 ≤ n.factorization p, p ^ (n.factorization p)

private noncomputable def partSqfree (n : ℕ) : ℕ :=
  ∏ p ∈ n.primeFactors with 5 ≤ p ∧ n.factorization p = 1, p

private lemma prod_distinct_primes_sqfree (S : Finset ℕ) (hS : ∀ p ∈ S, p.Prime) :
    Squarefree (∏ p ∈ S, p) := by
  induction S using Finset.induction_on with
  | empty => simp
  | @insert p s hps ih =>
    rw [prod_insert hps]
    have hp := hS p (mem_insert_self p s)
    have hs : ∀ q ∈ s, q.Prime := fun q hq ↦ hS q (mem_insert_of_mem hq)
    have hcop : Nat.Coprime p (∏ q ∈ s, q) :=
      nat_coprime_prod_right fun q hq ↦ (hp.coprime_iff_not_dvd).mpr fun hd ↦
        hps (((hs q hq).dvd_iff_eq hp.ne_one).mp hd ▸ hq)
    exact (Nat.squarefree_mul hcop).mpr ⟨hp.squarefree, ih hs⟩

private lemma prime_dvd_finset_prod {ι : Type*} {S : Finset ι} {f : ι → ℕ} {p : ℕ}
    (hp : p.Prime) (hd : p ∣ ∏ i ∈ S, f i) : ∃ i ∈ S, p ∣ f i := by
  classical
  induction S using Finset.induction_on with
  | empty => rw [prod_empty] at hd; exact (hp.not_dvd_one hd).elim
  | @insert a s has ih =>
    rw [prod_insert has] at hd
    rcases hp.dvd_mul.mp hd with h1 | h2
    · exact ⟨a, mem_insert_self a s, h1⟩
    · obtain ⟨i, hi, hpi⟩ := ih h2
      exact ⟨i, mem_insert_of_mem hi, hpi⟩

private lemma prime_two_three_or_ge_five {p : ℕ} (hp : p.Prime) : p = 2 ∨ p = 3 ∨ 5 ≤ p := by
  have h2 := hp.two_le
  have h4 : p ≠ 4 := fun h ↦ by subst h; exact (by decide : ¬ Nat.Prime 4) hp
  omega

/-- **Lemma 2.1 (Canonical triple factorization)**. -/
private lemma canonical_triple {n : ℕ} (hn : 1 ≤ n) :
    partSmooth n * partSqfull n * partSqfree n = n ∧
    IsSmooth23 (partSmooth n) ∧ IsRough5Sqfull (partSqfull n) ∧ IsRough5Sqfree (partSqfree n) := by
  have hn0 : n ≠ 0 := by omega
  let A1 : Finset ℕ := n.primeFactors.filter fun p ↦ p < 5
  let A2 : Finset ℕ := n.primeFactors.filter fun p ↦ 5 ≤ p ∧ 2 ≤ n.factorization p
  let A3 : Finset ℕ := n.primeFactors.filter fun p ↦ 5 ≤ p ∧ n.factorization p = 1
  have hs_eq : partSmooth n = ∏ p ∈ A1, p ^ (n.factorization p) := by
    have hsub : A1 ⊆ ({2, 3} : Finset ℕ) := by
      intro p hp
      obtain ⟨hpf, hlt⟩ := mem_filter.mp hp
      rcases prime_two_three_or_ge_five (Nat.mem_primeFactors.mp hpf).1 with rfl | rfl | h5
      · simp
      · simp
      · omega
    have hprod : ∏ p ∈ A1, p ^ (n.factorization p) =
        ∏ p ∈ ({2, 3} : Finset ℕ), p ^ (n.factorization p) := by
      refine prod_subset hsub fun p hp hnot ↦ ?_
      have hnd : p ∉ n.primeFactors := fun hpf ↦
        hnot (mem_filter.mpr ⟨hpf, by simp only [mem_insert, mem_singleton] at hp; omega⟩)
      rw [Nat.factorization_eq_zero_of_not_dvd fun hd ↦
        hnd (Nat.mem_primeFactors.mpr ⟨by
          simp only [mem_insert, mem_singleton] at hp
          rcases hp with rfl | rfl <;> decide, hd, hn0⟩), pow_zero]
    rw [hprod, prod_pair (by decide)]; rfl
  have hu_eq : partSqfree n = ∏ p ∈ A3, p ^ (n.factorization p) :=
    prod_congr rfl fun p hp ↦ by rw [(mem_filter.mp hp).2.2, pow_one]
  have hd12 : Disjoint A1 A2 := disjoint_filter.mpr fun _ _ h1 h2 ↦ by omega
  have hd123 : Disjoint (A1 ∪ A2) A3 := by
    rw [disjoint_union_left]
    exact ⟨disjoint_filter.mpr fun _ _ h1 h2 ↦ by omega,
      disjoint_filter.mpr fun _ _ h1 h2 ↦ by omega⟩
  have hun : (A1 ∪ A2) ∪ A3 = n.primeFactors := by
    ext p; simp only [A1, A2, A3, mem_union, mem_filter]
    refine ⟨fun h ↦ h.elim (fun h' ↦ h'.elim And.left And.left) And.left, fun hpf ↦ ?_⟩
    obtain ⟨hp, hpd, _⟩ := Nat.mem_primeFactors.mp hpf
    have hvp : 1 ≤ n.factorization p := Nat.Prime.factorization_pos_of_dvd hp hn0 hpd
    by_cases hlt : p < 5
    · exact Or.inl (Or.inl ⟨hpf, hlt⟩)
    · by_cases hv2 : 2 ≤ n.factorization p
      · exact Or.inl (Or.inr ⟨hpf, by omega, hv2⟩)
      · exact Or.inr ⟨hpf, by omega, by omega⟩
  have hmul : partSmooth n * partSqfull n * partSqfree n = n := by
    rw [hs_eq, show partSqfull n = ∏ p ∈ A2, p ^ (n.factorization p) from rfl, hu_eq,
      ← prod_union hd12, ← prod_union hd123, hun]
    exact Nat.prod_factorization_pow_eq_self hn0
  refine ⟨hmul, ?_, ?_, ?_⟩
  · refine ⟨Nat.mul_pos (by positivity) (by positivity), fun p hp hd ↦ ?_⟩
    rcases hp.dvd_mul.mp hd with h2 | h3
    · exact Or.inl ((Nat.prime_two.dvd_iff_eq hp.ne_one).mp (hp.dvd_of_dvd_pow h2)).symm
    · exact Or.inr ((Nat.prime_three.dvd_iff_eq hp.ne_one).mp (hp.dvd_of_dvd_pow h3)).symm
  · refine ⟨Nat.one_le_iff_ne_zero.mpr (prod_ne_zero_iff.mpr fun q hq ↦
      pow_ne_zero _ (Nat.mem_primeFactors.mp (mem_filter.mp hq).1).1.ne_zero), fun p hp hd ↦ ?_⟩
    obtain ⟨q, hq, hpq⟩ := prime_dvd_finset_prod hp hd
    obtain ⟨hqpf, hq5, hqv⟩ := mem_filter.mp hq
    have hqpr := (Nat.mem_primeFactors.mp hqpf).1
    have hp_eq : p = q := ((hqpr.dvd_iff_eq hp.ne_one).mp (hp.dvd_of_dvd_pow hpq)).symm
    subst hp_eq
    exact ⟨hq5, (Nat.pow_dvd_pow p hqv).trans (dvd_prod_of_mem _ hq)⟩
  · have hpr : ∀ q ∈ A3, q.Prime := fun q hq ↦ (Nat.mem_primeFactors.mp (mem_filter.mp hq).1).1
    refine ⟨Nat.one_le_iff_ne_zero.mpr (prod_ne_zero_iff.mpr fun q hq ↦ (hpr q hq).ne_zero),
      prod_distinct_primes_sqfree A3 hpr, fun p hp hd ↦ ?_⟩
    obtain ⟨q, hq, hpq⟩ := prime_dvd_finset_prod hp hd
    have hp_eq : p = q := ((hpr q hq).dvd_iff_eq hp.ne_one).mp hpq |> Eq.symm
    subst hp_eq
    exact (mem_filter.mp hq).2.1

private inductive LayerTag : Type
  | unit : LayerTag
  | zero : LayerTag
  | pos : ℕ → ℕ → LayerTag
  deriving DecidableEq

private def LayerTag.valid : LayerTag → Prop
  | .unit => True
  | .zero => True
  | .pos r e => 1 ≤ r ∧ r ≤ e

private def LayerTag.wt : LayerTag → ℕ
  | .unit => 1
  | .zero => 1
  | .pos _ e => 5 ^ e

private lemma LayerTag.wt_pos (η : LayerTag) : 1 ≤ η.wt := by
  cases η with
  | unit => decide
  | zero => decide
  | pos _ e => exact Nat.one_le_pow e 5 (by decide)

private abbrev I₀ : Type :=
  {x : ℕ × ℕ × LayerTag // IsSmooth23 x.1 ∧ IsRough5Sqfull x.2.1 ∧ x.2.2.valid}

private def W₀ (i : I₀) : ℕ := i.1.1 * i.1.2.1 * i.1.2.2.wt

private lemma W₀_pos (i : I₀) : 1 ≤ W₀ i :=
  Nat.mul_pos (Nat.mul_pos i.2.1.1 i.2.2.1.1) i.1.2.2.wt_pos

/-- Finite enumeration of the weight fiber `{i : I₀ | W₀ i = w}`. -/
private noncomputable def fiberI₀ (w : ℕ) : Finset I₀ :=
  open scoped Classical in
  open scoped Classical in
  let tags : Finset LayerTag :=
    insert LayerTag.unit (insert LayerTag.zero
      ((Icc 1 w).biUnion fun e ↦ (Icc 1 e).image fun r ↦ LayerTag.pos r e))
  let triples : Finset (ℕ × ℕ × LayerTag) := (Icc 1 w) ×ˢ ((Icc 1 w) ×ˢ tags)
  let validTriples : Finset (ℕ × ℕ × LayerTag) :=
    triples.filter fun x ↦
      IsSmooth23 x.1 ∧ IsRough5Sqfull x.2.1 ∧ x.2.2.valid ∧ x.1 * x.2.1 * x.2.2.wt = w
  validTriples.attach.image fun x ↦
    ⟨x.1, by
      classical
      have h := (mem_filter.mp x.2).2
      exact ⟨h.1, h.2.1, h.2.2.1⟩⟩

private lemma mem_fiberI₀ {w : ℕ} {i : I₀} : i ∈ fiberI₀ w ↔ W₀ i = w := by
  classical
  simp only [fiberI₀, mem_image, mem_attach, true_and, Subtype.exists, mem_filter]
  constructor
  · rintro ⟨x, ⟨_, _, _, _, hwx⟩, rfl⟩; exact hwx
  · intro hw
    have hw1 : 1 ≤ w := hw ▸ W₀_pos i
    have hs1 : 1 ≤ i.1.1 := i.2.1.1
    have hd1 : 1 ≤ i.1.2.1 := i.2.2.1.1
    have hwt1 : 1 ≤ i.1.2.2.wt := i.1.2.2.wt_pos
    have hsw : i.1.1 ≤ w := hw ▸ (Nat.le_mul_of_pos_right _ hd1).trans
      (Nat.le_mul_of_pos_right _ hwt1)
    have hdw : i.1.2.1 ≤ w := hw ▸ (Nat.le_mul_of_pos_left _ hs1).trans
      (Nat.le_mul_of_pos_right _ hwt1)
    have htw : i.1.2.2.wt ≤ w := hw ▸ Nat.le_mul_of_pos_left _ (Nat.mul_pos hs1 hd1)
    have htag : i.1.2.2 ∈ insert LayerTag.unit (insert LayerTag.zero
        ((Icc 1 w).biUnion fun e ↦ (Icc 1 e).image fun r ↦ LayerTag.pos r e)) := by
      rcases hη : i.1.2.2 with _ | _ | ⟨r, e⟩
      · simp
      · simp
      · have hv : 1 ≤ r ∧ r ≤ e := by simpa [hη, LayerTag.valid] using i.2.2.2
        have hew : e ≤ w := by
          simp only [hη, LayerTag.wt] at htw
          exact (le_of_lt (lt_five_pow e)).trans htw
        refine mem_insert_of_mem (mem_insert_of_mem (mem_biUnion.mpr ⟨e, ?_, ?_⟩))
        · exact mem_Icc.mpr ⟨hv.1.trans hv.2, hew⟩
        · exact mem_image.mpr ⟨r, mem_Icc.mpr ⟨hv.1, hv.2⟩, rfl⟩
    have hmem : i.1 ∈ (Icc 1 w) ×ˢ ((Icc 1 w) ×ˢ _) :=
      mem_product.mpr ⟨mem_Icc.mpr ⟨hs1, hsw⟩,
        mem_product.mpr ⟨mem_Icc.mpr ⟨hd1, hdw⟩, htag⟩⟩
    exact ⟨i.1, ⟨hmem, i.2.1, i.2.2.1, i.2.2.2, hw⟩, rfl⟩

/-- **Lemma 2.2(3)**: every finite meet-free subset `B ⊂ ℕ_{≥1}` compresses injectively into a
family of squarefree positive primitive sets indexed by `(I₀, W₀)`. -/
private lemma compress_meet_free (B : Finset ℕ) (hpos : ∀ b ∈ B, 1 ≤ b)
    (hgcd : ∀ x ∈ B, ∀ y ∈ B, ¬ x ∣ y → ¬ y ∣ x → Nat.gcd x y ∉ B) :
    ∃ (M : I₀ → Set ℕ) (ψ : B → Σ i : I₀, M i),
      Function.Injective ψ ∧
      (∀ i : I₀, ∀ z ∈ M i, 1 ≤ z ∧ Squarefree z) ∧
      (∀ i : I₀, ∀ z₁ ∈ M i, ∀ z₂ ∈ M i, z₁ ≠ z₂ → ¬ z₁ ∣ z₂) ∧
      ∀ b : B, W₀ (ψ b).1 * ((ψ b).2 : ℕ) ≤ b.1 := by
  classical
  let Bsd (s d : ℕ) : Finset ℕ :=
    (B.filter fun b ↦ partSmooth b = s ∧ partSqfull b = d ∧ 2 ≤ partSqfree b).image partSqfree
  have hBsd_ok {s d : ℕ} (hs : IsSmooth23 s) (hd : IsRough5Sqfull d) :
      IsRough5SqfreeSet (Bsd s d) := by
    have hmem_mul {x : ℕ} (hx : x ∈ Bsd s d) :
        2 ≤ x ∧ IsRough5Sqfree x ∧ s * d * x ∈ B := by
      obtain ⟨b, hb, rfl⟩ := mem_image.mp hx
      obtain ⟨hbB, hbs, hbd, hb2⟩ := mem_filter.mp hb
      obtain ⟨hmul, _, _, hbu⟩ := canonical_triple (hpos b hbB)
      rw [hbs, hbd] at hmul
      exact ⟨hb2, hbu, hmul.symm ▸ hbB⟩
    refine ⟨fun x hx ↦ (hmem_mul hx).1, fun x hx ↦ (hmem_mul hx).2.1.2.1,
      fun x hx ↦ (hmem_mul hx).2.1.2.2, fun x hx y hy hxy hyx hg ↦ ?_⟩
    have hsd_pos : 0 < s * d := Nat.mul_pos hs.1 hd.1
    have hxb := (hmem_mul hx).2.2
    have hyb := (hmem_mul hy).2.2
    have hgb := (hmem_mul hg).2.2
    have hnd1 : ¬ s * d * x ∣ s * d * y := fun h ↦ hxy ((Nat.mul_dvd_mul_iff_left hsd_pos).mp h)
    have hnd2 : ¬ s * d * y ∣ s * d * x := fun h ↦ hyx ((Nat.mul_dvd_mul_iff_left hsd_pos).mp h)
    have hgeq : Nat.gcd (s * d * x) (s * d * y) = s * d * Nat.gcd x y := Nat.gcd_mul_left _ x y
    exact hgcd _ hxb _ hyb hnd1 hnd2 (hgeq ▸ hgb)
  let basisChoice (s d r : ℕ) (hs : IsSmooth23 s) (hd : IsRough5Sqfull d) (hr : 1 ≤ r) :=
    greedy_divisibility_basis (hBsd_ok hs hd) hr
  let wFn (s d r : ℕ) (hs : IsSmooth23 s) (hd : IsRough5Sqfull d) (hr : 1 ≤ r) :
      Fin (depthLayer (Bsd s d) r).card → ℕ :=
    Classical.choose (basisChoice s d r hs hd hr)
  let eFn (s d r : ℕ) (hs : IsSmooth23 s) (hd : IsRough5Sqfull d) (hr : 1 ≤ r) :
      Fin (depthLayer (Bsd s d) r).card → ℕ :=
    Classical.choose (Classical.choose_spec (basisChoice s d r hs hd hr))
  have hwe_spec (s d r : ℕ) (hs : IsSmooth23 s) (hd : IsRough5Sqfull d) (hr : 1 ≤ r) :=
    Classical.choose_spec (Classical.choose_spec (basisChoice s d r hs hd hr))
  let M : I₀ → Set ℕ := fun i ↦
    match hη : i.1.2.2 with
    | .unit => {1}
    | .zero => (depthLayer (Bsd i.1.1 i.1.2.1) 0 : Set ℕ)
    | .pos r e₀ =>
      have hv : 1 ≤ r ∧ r ≤ e₀ := by simpa [hη, LayerTag.valid] using i.2.2.2
      {z : ℕ | ∃ t : Fin (depthLayer (Bsd i.1.1 i.1.2.1) r).card,
        eFn i.1.1 i.1.2.1 r i.2.1 i.2.2.1 hv.1 t = e₀ ∧
        wFn i.1.1 i.1.2.1 r i.2.1 i.2.2.1 hv.1 t = z}
  have hM_sqf (i : I₀) : ∀ z ∈ M i, 1 ≤ z ∧ Squarefree z := by
    rcases i with ⟨⟨s, d, η⟩, hs, hd, hv⟩
    cases η with
    | unit =>
      rintro z (rfl : z = 1)
      exact ⟨le_rfl, squarefree_one⟩
    | zero =>
      intro z hz
      have hzB : z ∈ Bsd s d := (mem_filter.mp (mem_coe.mp hz)).1
      have hok := hBsd_ok hs hd
      exact ⟨le_trans (by decide) (hok.1 z hzB), hok.2.1 z hzB⟩
    | pos r e₀ =>
      rintro z ⟨t, _, rfl⟩
      have hsp := (hwe_spec s d r hs hd hv.1).2.1 t
      exact ⟨hsp.1, hsp.2.1⟩
  have hM_prim (i : I₀) : ∀ z₁ ∈ M i, ∀ z₂ ∈ M i, z₁ ≠ z₂ → ¬ z₁ ∣ z₂ := by
    rcases i with ⟨⟨s, d, η⟩, hs, hd, hv⟩
    cases η with
    | unit =>
      rintro z₁ (rfl : z₁ = 1) z₂ (rfl : z₂ = 1) hne
      exact (hne rfl).elim
    | zero =>
      intro z₁ hz₁ z₂ hz₂ hne
      exact depthLayer_primitive (hBsd_ok hs hd).1 0 (mem_coe.mp hz₁) (mem_coe.mp hz₂) hne
    | pos r e₀ =>
      rintro z₁ ⟨t₁, he₁, rfl⟩ z₂ ⟨t₂, he₂, rfl⟩ hne
      exact (hwe_spec s d r hs hd hv.1).2.2 e₀ hv.2 t₁ t₂ he₁ he₂ hne
  have hex_ψ (b : B) : ∃ y : Σ i : I₀, M i,
      y.1.1.1 = partSmooth b.1 ∧ y.1.1.2.1 = partSqfull b.1 ∧
      W₀ y.1 * (y.2 : ℕ) ≤ b.1 ∧
      (y.1.1.2.2 = .unit ∧ partSqfree b.1 = 1 ∨
       y.1.1.2.2 = .zero ∧ (y.2 : ℕ) = partSqfree b.1 ∨
       ∃ (r e₀ : ℕ) (hr1 : 1 ≤ r)
         (t : Fin (depthLayer (Bsd (partSmooth b.1) (partSqfull b.1)) r).card),
         y.1.1.2.2 = .pos r e₀ ∧
         (depthLayer (Bsd (partSmooth b.1) (partSqfull b.1)) r).orderEmbOfFin rfl t =
           partSqfree b.1 ∧
         (y.2 : ℕ) = wFn (partSmooth b.1) (partSqfull b.1) r
           (canonical_triple (hpos b.1 b.2)).2.1
           (canonical_triple (hpos b.1 b.2)).2.2.1 hr1 t) := by
    set s := partSmooth b.1
    set d := partSqfull b.1
    set u := partSqfree b.1
    obtain ⟨hmul, hs, hd, hu⟩ := canonical_triple (hpos b.1 b.2)
    by_cases hu1 : u = 1
    · refine ⟨⟨⟨(s, d, .unit), hs, hd, trivial⟩, ⟨1, rfl⟩⟩, rfl, rfl, ?_, Or.inl ⟨rfl, hu1⟩⟩
      simp only [W₀, LayerTag.wt, mul_one]
      have hu1' : partSqfree b.1 = 1 := hu1
      rw [hu1', mul_one] at hmul; exact hmul.le
    · have hu2 : 2 ≤ u := by have := hu.1; omega
      have hu_Bsd : u ∈ Bsd s d :=
        mem_image.mpr ⟨b.1, mem_filter.mpr ⟨b.2, rfl, rfl, hu2⟩, rfl⟩
      set r := divDepth (Bsd s d) u
      have hu_L : u ∈ depthLayer (Bsd s d) r := mem_filter.mpr ⟨hu_Bsd, rfl⟩
      by_cases hr0 : r = 0
      · refine ⟨⟨⟨(s, d, .zero), hs, hd, trivial⟩, ⟨u, mem_coe.mpr (hr0 ▸ hu_L)⟩⟩,
          rfl, rfl, ?_, Or.inr (Or.inl ⟨rfl, rfl⟩)⟩
        simp only [W₀, LayerTag.wt, mul_one]; exact hmul.le
      · have hr1 : 1 ≤ r := Nat.pos_of_ne_zero hr0
        have hex_t : ∃ t : Fin (depthLayer (Bsd s d) r).card,
            (depthLayer (Bsd s d) r).orderEmbOfFin rfl t = u := by
          have : u ∈ Set.range ((depthLayer (Bsd s d) r).orderEmbOfFin rfl) := by
            rw [range_orderEmbOfFin]; exact mem_coe.mpr hu_L
          exact this
        obtain ⟨t, ht_eq⟩ := hex_t
        let e₀ : ℕ := eFn s d r hs hd hr1 t
        have hsp := (hwe_spec s d r hs hd hr1).2.1 t
        refine ⟨⟨⟨(s, d, .pos r e₀), hs, hd, hr1, hsp.2.2.1⟩,
          ⟨wFn s d r hs hd hr1 t, ⟨t, rfl, rfl⟩⟩⟩, rfl, rfl, ?_,
          Or.inr (Or.inr ⟨r, e₀, hr1, t, rfl, ht_eq, rfl⟩)⟩
        simp only [W₀, LayerTag.wt]
        rw [mul_assoc (s * d)]
        have hle : 5 ^ e₀ * wFn s d r hs hd hr1 t ≤ u := ht_eq ▸ hsp.2.2.2
        exact (Nat.mul_le_mul_left (s * d) hle).trans hmul.le
  choose ψ hψ using hex_ψ
  refine ⟨M, ψ, fun b₁ b₂ heq ↦ ?_, hM_sqf, hM_prim, fun b ↦ (hψ b).2.2.1⟩
  obtain ⟨hs1, hd1, _, hc1⟩ := hψ b₁
  obtain ⟨hs2, hd2, _, hc2⟩ := hψ b₂
  have hs_eq : partSmooth b₁.1 = partSmooth b₂.1 := by rw [← hs1, ← hs2, heq]
  have hd_eq : partSqfull b₁.1 = partSqfull b₂.1 := by rw [← hd1, ← hd2, heq]
  have htag : (ψ b₁).1.1.2.2 = (ψ b₂).1.1.2.2 := congr_arg (fun y ↦ y.1.1.2.2) heq
  have hval : ((ψ b₁).2 : ℕ) = ((ψ b₂).2 : ℕ) := congr_arg (fun y ↦ (y.2 : ℕ)) heq
  suffices hu_eq : partSqfree b₁.1 = partSqfree b₂.1 by
    exact Subtype.ext (by
      rw [← (canonical_triple (hpos b₁.1 b₁.2)).1, ← (canonical_triple (hpos b₂.1 b₂.2)).1,
        hs_eq, hd_eq, hu_eq])
  rcases hc1 with ⟨ht1, hu1⟩ | ⟨ht1, hu1⟩ | ⟨r₁, e₁, hr1, t₁, ht1, ho1, hw1⟩ <;>
    rcases hc2 with ⟨ht2, hu2⟩ | ⟨ht2, hu2⟩ | ⟨r₂, e₂, hr2, t₂, ht2, ho2, hw2⟩
  · rw [hu1, hu2]
  · rw [ht1, ht2] at htag; cases htag
  · rw [ht1, ht2] at htag; cases htag
  · rw [ht1, ht2] at htag; cases htag
  · rw [← hu1, ← hu2, hval]
  · rw [ht1, ht2] at htag; cases htag
  · rw [ht1, ht2] at htag; cases htag
  · rw [ht1, ht2] at htag; cases htag
  · rw [ht1, ht2] at htag
    obtain ⟨rfl, _⟩ := LayerTag.pos.inj htag
    have hw_eq : wFn (partSmooth b₁.1) (partSqfull b₁.1) r₁
        (canonical_triple (hpos b₁.1 b₁.2)).2.1
        (canonical_triple (hpos b₁.1 b₁.2)).2.2.1 hr1 t₁ = ((ψ b₂).2 : ℕ) := hw1.symm.trans hval
    rw [hw2] at hw_eq
    have htrans : ∀ (s₁ d₁ s₂ d₂ : ℕ) (hs₁ : IsSmooth23 s₁) (hd₁ : IsRough5Sqfull d₁)
        (hs₂ : IsSmooth23 s₂) (hd₂ : IsRough5Sqfull d₂) (hr₂ : 1 ≤ r₁)
        (ta : Fin (depthLayer (Bsd s₁ d₁) r₁).card)
        (tb : Fin (depthLayer (Bsd s₂ d₂) r₁).card),
        s₁ = s₂ → d₁ = d₂ →
        wFn s₁ d₁ r₁ hs₁ hd₁ hr1 ta = wFn s₂ d₂ r₁ hs₂ hd₂ hr₂ tb →
        (depthLayer (Bsd s₁ d₁) r₁).orderEmbOfFin rfl ta =
          (depthLayer (Bsd s₂ d₂) r₁).orderEmbOfFin rfl tb := by
      rintro s₁ d₁ _ _ hs₁ hd₁ hs₂ hd₂ hr₂ ta tb rfl rfl hweq
      have hta_tb : ta = tb := (hwe_spec s₁ d₁ r₁ hs₁ hd₁ hr1).1 hweq
      rw [hta_tb]
    rw [← ho1, ← ho2]
    exact htrans (partSmooth b₁.1) (partSqfull b₁.1) (partSmooth b₂.1) (partSqfull b₂.1)
      (canonical_triple (hpos b₁.1 b₁.2)).2.1 (canonical_triple (hpos b₁.1 b₁.2)).2.2.1
      (canonical_triple (hpos b₂.1 b₂.2)).2.1 (canonical_triple (hpos b₂.1 b₂.2)).2.2.1
      hr2 t₁ t₂ hs_eq hd_eq hw_eq

private lemma smooth23_eq {s : ℕ} (hs : IsSmooth23 s) :
    s = 2 ^ (s.factorization 2) * 3 ^ (s.factorization 3) := by
  have hs0 : s ≠ 0 := Nat.ne_of_gt hs.1
  have hsub : s.primeFactors ⊆ ({2, 3} : Finset ℕ) := fun p hp ↦ by
    obtain ⟨hpr, hpd, _⟩ := Nat.mem_primeFactors.mp hp
    rcases hs.2 p hpr hpd with rfl | rfl <;> simp
  have hprod : ∏ p ∈ s.primeFactors, p ^ (s.factorization p) =
      ∏ p ∈ ({2, 3} : Finset ℕ), p ^ (s.factorization p) := by
    refine prod_subset hsub fun p hp hnot ↦ ?_
    have hpr : p.Prime := by
      simp only [mem_insert, mem_singleton] at hp; rcases hp with rfl | rfl <;> decide
    rw [Nat.factorization_eq_zero_of_not_dvd fun hd ↦
      hnot (Nat.mem_primeFactors.mpr ⟨hpr, hd, hs0⟩), pow_zero]
  have hself : ∏ p ∈ s.primeFactors, p ^ s.factorization p = s :=
    Nat.prod_factorization_pow_eq_self hs0
  exact hself.symm.trans (hprod.trans (prod_pair (by decide)))

private lemma rough5_sqfull_decomp {d : ℕ} (hd : IsRough5Sqfull d) :
    ∃ x y : ℕ, d = x ^ 2 * y ^ 3 ∧ (x = 1 ∨ 5 ≤ x) ∧ (y = 1 ∨ 5 ≤ y) := by
  have hd0 : d ≠ 0 := Nat.ne_of_gt hd.1
  let y : ℕ := ∏ p ∈ d.primeFactors with d.factorization p % 2 = 1, p
  let x : ℕ := ∏ p ∈ d.primeFactors,
    p ^ ((d.factorization p - if d.factorization p % 2 = 1 then 3 else 0) / 2)
  have hdeq : d = x ^ 2 * y ^ 3 := by
    have hy3 : y ^ 3 = ∏ p ∈ d.primeFactors,
        p ^ (if d.factorization p % 2 = 1 then 3 else 0) := by
      simp only [y, ← prod_pow, prod_filter]
      exact prod_congr rfl fun p _ ↦ by split_ifs <;> simp
    have hx2 : x ^ 2 = ∏ p ∈ d.primeFactors,
        p ^ (2 * ((d.factorization p - if d.factorization p % 2 = 1 then 3 else 0) / 2)) := by
      simp only [x, ← prod_pow]
      exact prod_congr rfl fun p _ ↦ by rw [← pow_mul, mul_comm]
    rw [hx2, hy3, ← prod_mul_distrib]
    conv_lhs => rw [← Nat.prod_factorization_pow_eq_self hd0]
    refine prod_congr rfl fun p hp ↦ ?_
    rw [← pow_add]
    congr 1
    obtain ⟨hpr, hpd, _⟩ := Nat.mem_primeFactors.mp hp
    have hp2 : p ^ 2 ∣ d := (hd.2 p hpr hpd).2
    have hv2 : 2 ≤ d.factorization p :=
      (Nat.Prime.pow_dvd_iff_le_factorization hpr hd0).mp hp2
    by_cases hodd : d.factorization p % 2 = 1
    · rw [if_pos hodd]; omega
    · rw [if_neg hodd]; omega
  have hor {z : ℕ} (hz_pos : 1 ≤ z) (hzd : z ∣ d) : z = 1 ∨ 5 ≤ z := by
    by_cases h1 : z = 1
    · exact Or.inl h1
    · right
      have hp : z.minFac.Prime := Nat.minFac_prime h1
      have hpz : z.minFac ∣ z := Nat.minFac_dvd z
      exact (hd.2 z.minFac hp (hpz.trans hzd)).1.trans (Nat.le_of_dvd hz_pos hpz)
  have hx_pos : 1 ≤ x := by
    rcases Nat.eq_zero_or_pos x with hx0 | h
    · simp [hx0] at hdeq; omega
    · exact h
  have hy_pos : 1 ≤ y := by
    rcases Nat.eq_zero_or_pos y with hy0 | h
    · simp [hy0] at hdeq; omega
    · exact h
  have hxd : x ∣ d := ⟨x * y ^ 3, by rw [hdeq]; ring⟩
  have hyd : y ∣ d := ⟨x ^ 2 * y ^ 2, by rw [hdeq]; ring⟩
  exact ⟨x, y, hdeq, hor hx_pos hxd, hor hy_pos hyd⟩

private lemma sum_geom_lt {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1) (N : ℕ) :
    ∑ a ∈ range (N + 1), r ^ a < 1 / (1 - r) := by
  have h1 : (1 - r) * ∑ a ∈ range (N + 1), r ^ a = 1 - r ^ (N + 1) := by
    induction N with
    | zero => simp
    | succ k ih => rw [sum_range_succ, mul_add, ih, pow_succ]; ring
  rw [lt_div_iff₀ (by linarith), mul_comm, h1]
  linarith [pow_pos hr0 (N + 1)]

private lemma sum_arith_geom_id (t : ℝ) (N : ℕ) :
    (1 - t) ^ 2 * ∑ e ∈ Icc 1 N, (e : ℝ) * t ^ e =
      t - t ^ (N + 1) * (1 + (N : ℝ) * (1 - t)) := by
  induction N with
  | zero => simp
  | succ k ih =>
    have hsp : Icc 1 (k + 1) = insert (k + 1) (Icc 1 k) := by
      ext e; simp only [mem_Icc, mem_insert]; omega
    have hnot : k + 1 ∉ Icc 1 k := by simp
    rw [hsp, sum_insert hnot, mul_add, ih]
    push_cast; simp only [pow_succ]; ring

/-- **Lemma 2.3 (Uniform weight-sum bound `∑_{i ∈ F} W₀(i)^{-3/4} ≤ 35`)**. -/
private lemma sum_W₀_rpow_le (F : Finset I₀) :
    ∑ i ∈ F, (W₀ i : ℝ) ^ (-(3 / 4 : ℝ)) ≤ 35 := by
  classical
  let a2 (i : I₀) : ℕ := i.1.1.factorization 2
  let a3 (i : I₀) : ℕ := i.1.1.factorization 3
  let xFn (i : I₀) : ℕ := Classical.choose (rough5_sqfull_decomp i.2.2.1)
  let yFn (i : I₀) : ℕ := Classical.choose (Classical.choose_spec (rough5_sqfull_decomp i.2.2.1))
  have hxy (i : I₀) : i.1.2.1 = (xFn i) ^ 2 * (yFn i) ^ 3 ∧
      (xFn i = 1 ∨ 5 ≤ xFn i) ∧ (yFn i = 1 ∨ 5 ≤ yFn i) :=
    Classical.choose_spec (Classical.choose_spec (rough5_sqfull_decomp i.2.2.1))
  let eBound (η : LayerTag) : ℕ := match η with | .unit => 0 | .zero => 0 | .pos _ e => e
  let boundOf (i : I₀) : ℕ := max (max (a2 i) (a3 i)) (max (max (xFn i) (yFn i)) (eBound i.1.2.2))
  let N : ℕ := max 5 (F.sup boundOf)
  have hN5 : 5 ≤ N := le_max_left _ _
  have hle_N {i : I₀} (hi : i ∈ F) : boundOf i ≤ N :=
    (le_sup hi).trans (le_max_right _ _)
  let R0 : Finset ℕ := range (N + 1)
  let XN : Finset ℕ := insert 1 (Icc 5 N)
  let TN : Finset LayerTag :=
    insert LayerTag.unit (insert LayerTag.zero
      ((Icc 1 N).biUnion fun e ↦ (Icc 1 e).image fun r ↦ LayerTag.pos r e))
  let κ : I₀ → ℕ × ℕ × ℕ × ℕ × LayerTag := fun i ↦ (a2 i, a3 i, xFn i, yFn i, i.1.2.2)
  have hκ_inj : Function.Injective κ := by
    intro i₁ i₂ heq
    simp only [κ, Prod.mk.injEq] at heq
    obtain ⟨h2, h3, hx, hy, hη⟩ := heq
    have hs : i₁.1.1 = i₂.1.1 := by
      rw [smooth23_eq i₁.2.1, smooth23_eq i₂.2.1]; exact congr_arg₂ (fun u v ↦ 2 ^ u * 3 ^ v) h2 h3
    have hd : i₁.1.2.1 = i₂.1.2.1 := by
      rw [(hxy i₁).1, (hxy i₂).1, hx, hy]
    exact Subtype.ext (Prod.ext hs (Prod.ext hd hη))
  let Box := R0 ×ˢ (R0 ×ˢ (XN ×ˢ (XN ×ˢ TN)))
  have hκ_mem {i : I₀} (hi : i ∈ F) : κ i ∈ Box := by
    have hb := hle_N hi
    have ha2 : a2 i ≤ N := ((le_max_left _ _).trans (le_max_left _ _)).trans hb
    have ha3 : a3 i ≤ N := ((le_max_right _ _).trans (le_max_left _ _)).trans hb
    have hxN : xFn i ≤ N :=
      (((le_max_left _ _).trans (le_max_left _ _)).trans (le_max_right _ _)).trans hb
    have hyN : yFn i ≤ N :=
      (((le_max_right _ _).trans (le_max_left _ _)).trans (le_max_right _ _)).trans hb
    have heN : eBound i.1.2.2 ≤ N := ((le_max_right _ _).trans (le_max_right _ _)).trans hb
    have hx_mem : xFn i ∈ XN := by
      rcases (hxy i).2.1 with h1 | h5
      · exact h1 ▸ mem_insert_self 1 _
      · exact mem_insert_of_mem (mem_Icc.mpr ⟨h5, hxN⟩)
    have hy_mem : yFn i ∈ XN := by
      rcases (hxy i).2.2 with h1 | h5
      · exact h1 ▸ mem_insert_self 1 _
      · exact mem_insert_of_mem (mem_Icc.mpr ⟨h5, hyN⟩)
    have ht_mem : i.1.2.2 ∈ TN := by
      rcases hη : i.1.2.2 with _ | _ | ⟨r, e⟩
      · simp [TN]
      · simp [TN]
      · have hv : 1 ≤ r ∧ r ≤ e := by simpa [hη, LayerTag.valid] using i.2.2.2
        have he_le : e ≤ N := by simpa [hη, eBound] using heN
        exact mem_insert_of_mem (mem_insert_of_mem (mem_biUnion.mpr
          ⟨e, mem_Icc.mpr ⟨hv.1.trans hv.2, he_le⟩,
            mem_image.mpr ⟨r, mem_Icc.mpr ⟨hv.1, hv.2⟩, rfl⟩⟩))
    exact mem_product.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le ha2),
      mem_product.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le ha3),
        mem_product.mpr ⟨hx_mem, mem_product.mpr ⟨hy_mem, ht_mem⟩⟩⟩⟩
  let g : ℕ × ℕ × ℕ × ℕ × LayerTag → ℝ := fun q ↦
    ((2 : ℝ) ^ (-(3 / 4 : ℝ))) ^ q.1 *
    ((3 : ℝ) ^ (-(3 / 4 : ℝ))) ^ q.2.1 *
    (q.2.2.1 : ℝ) ^ (-(3 / 2 : ℝ)) *
    (q.2.2.2.1 : ℝ) ^ (-(9 / 4 : ℝ)) *
    (q.2.2.2.2.wt : ℝ) ^ (-(3 / 4 : ℝ))
  have hterm (i : I₀) : (W₀ i : ℝ) ^ (-(3 / 4 : ℝ)) = g (κ i) := by
    have hw_eq : W₀ i = 2 ^ a2 i * 3 ^ a3 i * (xFn i) ^ 2 * (yFn i) ^ 3 * i.1.2.2.wt := by
      simp only [W₀]
      conv_lhs => rw [smooth23_eq i.2.1, (hxy i).1]
      ring
    have hx_pos : (0 : ℝ) < (xFn i : ℝ) := by
      rcases (hxy i).2.1 with h | h <;> exact Nat.cast_pos.mpr (by omega)
    have hy_pos : (0 : ℝ) < (yFn i : ℝ) := by
      rcases (hxy i).2.2 with h | h <;> exact Nat.cast_pos.mpr (by omega)
    have hwt_pos : (0 : ℝ) < (i.1.2.2.wt : ℝ) := Nat.cast_pos.mpr i.1.2.2.wt_pos
    rw [hw_eq]
    push_cast
    rw [Real.mul_rpow (by positivity) hwt_pos.le,
      Real.mul_rpow (by positivity) (by positivity),
      Real.mul_rpow (by positivity) (by positivity),
      Real.mul_rpow (by positivity) (by positivity)]
    have hp2 : ((2 : ℝ) ^ a2 i) ^ (-(3 / 4 : ℝ)) = ((2 : ℝ) ^ (-(3 / 4 : ℝ))) ^ a2 i := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num), mul_comm,
        Real.rpow_mul (by norm_num), Real.rpow_natCast]
    have hp3 : ((3 : ℝ) ^ a3 i) ^ (-(3 / 4 : ℝ)) = ((3 : ℝ) ^ (-(3 / 4 : ℝ))) ^ a3 i := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num), mul_comm,
        Real.rpow_mul (by norm_num), Real.rpow_natCast]
    have hpx : ((xFn i : ℝ) ^ 2) ^ (-(3 / 4 : ℝ)) = (xFn i : ℝ) ^ (-(3 / 2 : ℝ)) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hx_pos.le]; norm_num
    have hpy : ((yFn i : ℝ) ^ 3) ^ (-(3 / 4 : ℝ)) = (yFn i : ℝ) ^ (-(9 / 4 : ℝ)) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hy_pos.le]; norm_num
    rw [hp2, hp3, hpx, hpy]
  have hsum_box : ∑ i ∈ F, (W₀ i : ℝ) ^ (-(3 / 4 : ℝ)) ≤
      (∑ a ∈ R0, ((2 : ℝ) ^ (-(3 / 4 : ℝ))) ^ a) *
      (∑ b ∈ R0, ((3 : ℝ) ^ (-(3 / 4 : ℝ))) ^ b) *
      (∑ x ∈ XN, (x : ℝ) ^ (-(3 / 2 : ℝ))) *
      (∑ y ∈ XN, (y : ℝ) ^ (-(9 / 4 : ℝ))) *
      (∑ η ∈ TN, (η.wt : ℝ) ^ (-(3 / 4 : ℝ))) := by
    have h1 : ∑ i ∈ F, (W₀ i : ℝ) ^ (-(3 / 4 : ℝ)) = ∑ q ∈ F.image κ, g q := by
      rw [sum_image fun a _ b _ h ↦ hκ_inj h]
      exact sum_congr rfl fun i _ ↦ hterm i
    have h2 : ∑ q ∈ F.image κ, g q ≤ ∑ q ∈ Box, g q :=
      sum_le_sum_of_subset_of_nonneg (image_subset_iff.mpr fun i hi ↦ hκ_mem hi)
        fun q _ _ ↦ by simp only [g]; positivity
    have h3 : ∑ q ∈ Box, g q =
        (∑ a ∈ R0, ((2 : ℝ) ^ (-(3 / 4 : ℝ))) ^ a) *
        (∑ b ∈ R0, ((3 : ℝ) ^ (-(3 / 4 : ℝ))) ^ b) *
        (∑ x ∈ XN, (x : ℝ) ^ (-(3 / 2 : ℝ))) *
        (∑ y ∈ XN, (y : ℝ) ^ (-(9 / 4 : ℝ))) *
        (∑ η ∈ TN, (η.wt : ℝ) ^ (-(3 / 4 : ℝ))) := by
      have hprod2 {α β : Type} (S : Finset α) (T : Finset β) (f1 : α → ℝ) (f2 : β → ℝ) :
          ∑ p ∈ S ×ˢ T, f1 p.1 * f2 p.2 = (∑ x ∈ S, f1 x) * (∑ y ∈ T, f2 y) := by
        rw [sum_product]
        simp_rw [← mul_sum]
        rw [← sum_mul]
      dsimp only [Box, g]
      have hassoc : ∑ p ∈ R0 ×ˢ (R0 ×ˢ (XN ×ˢ (XN ×ˢ TN))),
          ((2 : ℝ) ^ (-(3 / 4 : ℝ))) ^ p.1 * ((3 : ℝ) ^ (-(3 / 4 : ℝ))) ^ p.2.1 *
            (p.2.2.1 : ℝ) ^ (-(3 / 2 : ℝ)) * (p.2.2.2.1 : ℝ) ^ (-(9 / 4 : ℝ)) *
            (p.2.2.2.2.wt : ℝ) ^ (-(3 / 4 : ℝ)) =
          ∑ p ∈ R0 ×ˢ (R0 ×ˢ (XN ×ˢ (XN ×ˢ TN))),
            ((2 : ℝ) ^ (-(3 / 4 : ℝ))) ^ p.1 * (((3 : ℝ) ^ (-(3 / 4 : ℝ))) ^ p.2.1 *
              ((p.2.2.1 : ℝ) ^ (-(3 / 2 : ℝ)) * ((p.2.2.2.1 : ℝ) ^ (-(9 / 4 : ℝ)) *
                (p.2.2.2.2.wt : ℝ) ^ (-(3 / 4 : ℝ))))) :=
        sum_congr rfl fun _ _ ↦ by ring
      rw [hassoc,
        hprod2 R0 (R0 ×ˢ (XN ×ˢ (XN ×ˢ TN))) (fun a ↦ ((2 : ℝ) ^ (-(3 / 4 : ℝ))) ^ a)
          (fun q ↦ ((3 : ℝ) ^ (-(3 / 4 : ℝ))) ^ q.1 * ((q.2.1 : ℝ) ^ (-(3 / 2 : ℝ)) *
            ((q.2.2.1 : ℝ) ^ (-(9 / 4 : ℝ)) * (q.2.2.2.wt : ℝ) ^ (-(3 / 4 : ℝ))))),
        hprod2 R0 (XN ×ˢ (XN ×ˢ TN)) (fun b ↦ ((3 : ℝ) ^ (-(3 / 4 : ℝ))) ^ b)
          (fun q ↦ (q.1 : ℝ) ^ (-(3 / 2 : ℝ)) *
            ((q.2.1 : ℝ) ^ (-(9 / 4 : ℝ)) * (q.2.2.wt : ℝ) ^ (-(3 / 4 : ℝ)))),
        hprod2 XN (XN ×ˢ TN) (fun x ↦ (x : ℝ) ^ (-(3 / 2 : ℝ)))
          (fun q ↦ (q.1 : ℝ) ^ (-(9 / 4 : ℝ)) * (q.2.wt : ℝ) ^ (-(3 / 4 : ℝ))),
        hprod2 XN TN (fun y ↦ (y : ℝ) ^ (-(9 / 4 : ℝ)))
          (fun η ↦ (η.wt : ℝ) ^ (-(3 / 4 : ℝ)))]
      ring
    exact h1 ▸ h2.trans (le_of_eq h3)
  -- Bound the five positive factors
  have hS2 : ∑ a ∈ R0, ((2 : ℝ) ^ (-(3 / 4 : ℝ))) ^ a ≤ 5 / 2 := by
    have hr : (2 : ℝ) ^ (-(3 / 4 : ℝ)) ≤ 3 / 5 := by
      refine le_of_pow_le_pow_left₀ (n := 4) (by decide) (by norm_num) ?_
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]; norm_num
    calc
      ∑ a ∈ R0, ((2 : ℝ) ^ (-(3 / 4 : ℝ))) ^ a
        ≤ ∑ a ∈ R0, (3 / 5 : ℝ) ^ a :=
          sum_le_sum fun a _ ↦ pow_le_pow_left₀ (by positivity) hr a
      _ ≤ 1 / (1 - 3 / 5) := (sum_geom_lt (by norm_num) (by norm_num) N).le
      _ = 5 / 2 := by norm_num
  have hS3 : ∑ b ∈ R0, ((3 : ℝ) ^ (-(3 / 4 : ℝ))) ^ b ≤ 2 := by
    have hr : (3 : ℝ) ^ (-(3 / 4 : ℝ)) ≤ 1 / 2 := by
      refine le_of_pow_le_pow_left₀ (n := 4) (by decide) (by norm_num) ?_
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]; norm_num
    calc
      ∑ b ∈ R0, ((3 : ℝ) ^ (-(3 / 4 : ℝ))) ^ b
        ≤ ∑ b ∈ R0, (1 / 2 : ℝ) ^ b :=
          sum_le_sum fun b _ ↦ pow_le_pow_left₀ (by positivity) hr b
      _ ≤ 1 / (1 - 1 / 2) := (sum_geom_lt (by norm_num) (by norm_num) N).le
      _ = 2 := by norm_num
  have h1_not : (1 : ℕ) ∉ Icc 5 N := by simp
  have hSx : ∑ x ∈ XN, (x : ℝ) ^ (-(3 / 2 : ℝ)) ≤ 2 := by
    rw [show XN = insert 1 (Icc 5 N) from rfl, sum_insert h1_not, Nat.cast_one, Real.one_rpow]
    have hterm_x {x : ℕ} (hx : 5 ≤ x) :
        (x : ℝ) ^ (-(3 / 2 : ℝ)) ≤ 2 * (1 / Real.sqrt ((x : ℝ) - 1) - 1 / Real.sqrt (x : ℝ)) := by
      have hx_pos : (0 : ℝ) < (x : ℝ) := by positivity
      have hx1_pos : (0 : ℝ) < (x : ℝ) - 1 := by
        have : (5 : ℝ) ≤ (x : ℝ) := by exact_mod_cast hx
        linarith
      have hsx_pos : 0 < Real.sqrt (x : ℝ) := Real.sqrt_pos.mpr hx_pos
      have hsx1_pos : 0 < Real.sqrt ((x : ℝ) - 1) := Real.sqrt_pos.mpr hx1_pos
      have hrp : (x : ℝ) ^ (-(3 / 2 : ℝ)) = 1 / ((x : ℝ) * Real.sqrt (x : ℝ)) := by
        rw [Real.rpow_neg hx_pos.le, one_div, Real.sqrt_eq_rpow,
          show (3 / 2 : ℝ) = 1 + 1 / 2 by norm_num, Real.rpow_add hx_pos, Real.rpow_one]
      have hdiff : 2 * (1 / Real.sqrt ((x : ℝ) - 1) - 1 / Real.sqrt (x : ℝ)) =
          2 / (Real.sqrt ((x : ℝ) - 1) * Real.sqrt (x : ℝ) *
            (Real.sqrt (x : ℝ) + Real.sqrt ((x : ℝ) - 1))) := by
        have hconj : (Real.sqrt (x : ℝ) - Real.sqrt ((x : ℝ) - 1)) *
            (Real.sqrt (x : ℝ) + Real.sqrt ((x : ℝ) - 1)) = 1 := by
          have := Real.sq_sqrt hx_pos.le
          have := Real.sq_sqrt hx1_pos.le
          nlinarith
        field_simp
        linarith
      rw [hrp, hdiff, div_le_div_iff₀ (by positivity) (by positivity)]
      have hsle : Real.sqrt ((x : ℝ) - 1) ≤ Real.sqrt (x : ℝ) := Real.sqrt_le_sqrt (by linarith)
      have hprod : Real.sqrt ((x : ℝ) - 1) * (Real.sqrt (x : ℝ) + Real.sqrt ((x : ℝ) - 1)) ≤
          2 * (x : ℝ) := by
        calc
          Real.sqrt ((x : ℝ) - 1) * (Real.sqrt (x : ℝ) + Real.sqrt ((x : ℝ) - 1))
            ≤ Real.sqrt (x : ℝ) * (2 * Real.sqrt (x : ℝ)) :=
              mul_le_mul hsle (by linarith) (by positivity) hsx_pos.le
          _ = 2 * (Real.sqrt (x : ℝ) * Real.sqrt (x : ℝ)) := by ring
          _ = 2 * (x : ℝ) := by rw [Real.mul_self_sqrt hx_pos.le]
      have := mul_le_mul_of_nonneg_right hprod hsx_pos.le
      linarith
    have htele : ∀ m : ℕ, 4 ≤ m →
        ∑ x ∈ Icc (5 : ℕ) m, 2 * (1 / Real.sqrt ((x : ℝ) - 1) - 1 / Real.sqrt (x : ℝ)) =
          1 - 2 / Real.sqrt (m : ℝ) := by
      intro m hm
      obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hm
      clear hm
      induction k with
      | zero =>
        have : Icc 5 4 = ∅ := by decide
        rw [this, sum_empty]; push_cast
        rw [show (4 : ℝ) = (2 : ℝ) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
        norm_num
      | succ d ih =>
        have hsp : Icc 5 (4 + (d + 1)) = insert (4 + d + 1) (Icc 5 (4 + d)) := by
          ext x; simp only [mem_Icc, mem_insert]; omega
        have hnot : 4 + d + 1 ∉ Icc 5 (4 + d) := by simp
        rw [hsp, sum_insert hnot, ih]
        have : ((4 + d + 1 : ℕ) : ℝ) - 1 = ((4 + d : ℕ) : ℝ) := by push_cast; ring
        rw [this]; push_cast; ring
    have hsum_le : ∑ x ∈ Icc 5 N, (x : ℝ) ^ (-(3 / 2 : ℝ)) ≤ 1 := by
      calc
        ∑ x ∈ Icc 5 N, (x : ℝ) ^ (-(3 / 2 : ℝ))
          ≤ ∑ x ∈ Icc 5 N, 2 * (1 / Real.sqrt ((x : ℝ) - 1) - 1 / Real.sqrt (x : ℝ)) :=
            sum_le_sum fun x hx ↦ hterm_x (mem_Icc.mp hx).1
        _ = 1 - 2 / Real.sqrt (N : ℝ) := htele N (by omega)
        _ ≤ 1 := by linarith [show 0 ≤ 2 / Real.sqrt (N : ℝ) by positivity]
    linarith
  have hSy : ∑ y ∈ XN, (y : ℝ) ^ (-(9 / 4 : ℝ)) ≤ 5 / 4 := by
    rw [show XN = insert 1 (Icc 5 N) from rfl, sum_insert h1_not, Nat.cast_one, Real.one_rpow]
    have hterm_y {y : ℕ} (hy : 5 ≤ y) :
        (y : ℝ) ^ (-(9 / 4 : ℝ)) ≤ 1 / ((y : ℝ) - 1) - 1 / (y : ℝ) := by
      have hy5 : (5 : ℝ) ≤ (y : ℝ) := by exact_mod_cast hy
      have hy_pos : (0 : ℝ) < (y : ℝ) := by linarith
      have hy1_pos : (0 : ℝ) < (y : ℝ) - 1 := by linarith
      rw [Real.rpow_neg hy_pos.le, ← one_div,
        show 1 / ((y : ℝ) - 1) - 1 / (y : ℝ) = 1 / (((y : ℝ) - 1) * (y : ℝ)) by field_simp; ring]
      refine one_div_le_one_div_of_le (by positivity) ?_
      calc
        ((y : ℝ) - 1) * (y : ℝ) ≤ (y : ℝ) ^ (2 : ℕ) := by nlinarith
        _ = (y : ℝ) ^ (2 : ℝ) := (Real.rpow_natCast _ 2).symm
        _ ≤ (y : ℝ) ^ (9 / 4 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)
    have htele : ∀ m : ℕ, 4 ≤ m →
        ∑ y ∈ Icc (5 : ℕ) m, (1 / ((y : ℝ) - 1) - 1 / (y : ℝ)) = 1 / 4 - 1 / (m : ℝ) := by
      intro m hm
      obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hm
      clear hm
      induction k with
      | zero =>
        have : Icc 5 4 = ∅ := by decide
        rw [this, sum_empty]; norm_num
      | succ d ih =>
        have hsp : Icc 5 (4 + (d + 1)) = insert (4 + d + 1) (Icc 5 (4 + d)) := by
          ext y; simp only [mem_Icc, mem_insert]; omega
        have hnot : 4 + d + 1 ∉ Icc 5 (4 + d) := by simp
        rw [hsp, sum_insert hnot, ih]
        have : ((4 + d + 1 : ℕ) : ℝ) - 1 = ((4 + d : ℕ) : ℝ) := by push_cast; ring
        rw [this]; push_cast; ring
    have hsum_le : ∑ y ∈ Icc 5 N, (y : ℝ) ^ (-(9 / 4 : ℝ)) ≤ 1 / 4 := by
      calc
        ∑ y ∈ Icc 5 N, (y : ℝ) ^ (-(9 / 4 : ℝ))
          ≤ ∑ y ∈ Icc 5 N, (1 / ((y : ℝ) - 1) - 1 / (y : ℝ)) :=
            sum_le_sum fun y hy ↦ hterm_y (mem_Icc.mp hy).1
        _ = 1 / 4 - 1 / (N : ℝ) := htele N (by omega)
        _ ≤ 1 / 4 := by linarith [show 0 ≤ 1 / (N : ℝ) by positivity]
    linarith
  have hSt : ∑ η ∈ TN, (η.wt : ℝ) ^ (-(3 / 4 : ℝ)) ≤ 11 / 4 := by
    let Ppos : Finset LayerTag := (Icc 1 N).biUnion fun e ↦ (Icc 1 e).image fun r ↦ LayerTag.pos r e
    have hu_not : LayerTag.unit ∉ insert LayerTag.zero Ppos := by
      simp [Ppos]
    have hz_not : LayerTag.zero ∉ Ppos := by simp [Ppos]
    rw [show TN = insert LayerTag.unit (insert LayerTag.zero Ppos) from rfl,
      sum_insert hu_not, sum_insert hz_not]
    change ((1 : ℕ) : ℝ) ^ (-(3 / 4 : ℝ)) +
      (((1 : ℕ) : ℝ) ^ (-(3 / 4 : ℝ)) + ∑ η ∈ Ppos, (η.wt : ℝ) ^ (-(3 / 4 : ℝ))) ≤ 11 / 4
    rw [Nat.cast_one, Real.one_rpow]
    have hPpos : ∑ η ∈ Ppos, (η.wt : ℝ) ^ (-(3 / 4 : ℝ)) =
        ∑ e ∈ Icc 1 N, (e : ℝ) * ((5 : ℝ) ^ (-(3 / 4 : ℝ))) ^ e := by
      rw [sum_biUnion]
      · refine sum_congr rfl fun e _ ↦ ?_
        rw [sum_image fun _ _ _ _ h ↦ (LayerTag.pos.inj h).1]
        have hterm_e : ∀ r ∈ Icc 1 e,
            ((LayerTag.pos r e).wt : ℝ) ^ (-(3 / 4 : ℝ)) = ((5 : ℝ) ^ (-(3 / 4 : ℝ))) ^ e := by
          intro _ _
          simp only [LayerTag.wt, Nat.cast_pow, Nat.cast_ofNat]
          rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num), mul_comm,
            Real.rpow_mul (by norm_num), Real.rpow_natCast]
        rw [sum_congr rfl hterm_e, sum_const, Nat.card_Icc,
          show e + 1 - 1 = e by omega, nsmul_eq_mul]
      · intro e₁ _ e₂ _ hne
        refine disjoint_left.mpr fun η h1 h2 ↦ ?_
        obtain ⟨_, _, rfl⟩ := mem_image.mp h1
        obtain ⟨_, _, h⟩ := mem_image.mp h2
        exact hne (LayerTag.pos.inj h).2.symm
    have hr5 : (5 : ℝ) ^ (-(3 / 4 : ℝ)) ≤ 1 / 3 := by
      refine le_of_pow_le_pow_left₀ (n := 4) (by decide) (by norm_num) ?_
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]; norm_num
    have hag : ∑ e ∈ Icc 1 N, (e : ℝ) * (1 / 3 : ℝ) ^ e ≤ 3 / 4 := by
      have hid := sum_arith_geom_id (1 / 3 : ℝ) N
      have hpos_rem : 0 ≤ (1 / 3 : ℝ) ^ (N + 1) * (1 + (N : ℝ) * (1 - 1 / 3)) := by positivity
      linarith
    have hle_ag : ∑ e ∈ Icc 1 N, (e : ℝ) * ((5 : ℝ) ^ (-(3 / 4 : ℝ))) ^ e ≤ 3 / 4 :=
      (sum_le_sum fun e _ ↦ mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (by positivity) hr5 e) (Nat.cast_nonneg e)).trans hag
    rw [hPpos]; linarith
  have h12 : (∑ a ∈ R0, ((2 : ℝ) ^ (-(3 / 4 : ℝ))) ^ a) *
      (∑ b ∈ R0, ((3 : ℝ) ^ (-(3 / 4 : ℝ))) ^ b) ≤ (5 / 2) * 2 :=
    mul_le_mul hS2 hS3 (sum_nonneg fun _ _ ↦ by positivity) (by norm_num)
  have h123 : _ * (∑ x ∈ XN, (x : ℝ) ^ (-(3 / 2 : ℝ))) ≤ (5 / 2) * 2 * 2 :=
    mul_le_mul h12 hSx (sum_nonneg fun _ _ ↦ by positivity) (by norm_num)
  have h1234 : _ * (∑ y ∈ XN, (y : ℝ) ^ (-(9 / 4 : ℝ))) ≤ (5 / 2) * 2 * 2 * (5 / 4) :=
    mul_le_mul h123 hSy (sum_nonneg fun _ _ ↦ by positivity) (by norm_num)
  have h12345 : _ * (∑ η ∈ TN, (η.wt : ℝ) ^ (-(3 / 4 : ℝ))) ≤
      (5 / 2) * 2 * 2 * (5 / 4) * (11 / 4) :=
    mul_le_mul h1234 hSt (sum_nonneg fun _ _ ↦ by positivity) (by norm_num)
  exact hsum_box.trans (h12345.trans (by norm_num))

end CanonicalWeights

/-! ### Section 3: Elementary Chebyshev Lower Bound on `π(16n) - π(n)` -/

section ElementaryChebyshev

private lemma log_two_bounds : (35 / 52 : ℝ) < Real.log 2 ∧ Real.log 2 < 4 / 5 :=
  ⟨lt_trans (by norm_num) Real.log_two_gt_d9, lt_trans Real.log_two_lt_d9 (by norm_num)⟩

private def piFin (x : ℕ) : ℕ := ((Icc 1 x).filter Nat.Prime).card

/-- **Lemma 3.2**: `π(n) ≤ √n + (4 log 2 / log n) n` for `n ≥ 4`. -/
private lemma piFin_le {n : ℕ} (hn : 4 ≤ n) :
    (piFin n : ℝ) ≤ Real.sqrt n + 4 * Real.log 2 / Real.log n * (n : ℝ) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  have hlogn_pos : 0 < Real.log (n : ℝ) :=
    Real.log_pos (by exact_mod_cast (show 1 < n by omega))
  let k : ℕ := Nat.sqrt n
  have hk_le : (k : ℝ) ≤ Real.sqrt n := by
    refine Real.le_sqrt_of_sq_le ?_
    rw [sq]; exact_mod_cast Nat.sqrt_le n
  have hk1_gt : Real.sqrt n < ((k + 1 : ℕ) : ℝ) := by
    rw [Real.sqrt_lt' (by positivity), sq]
    exact_mod_cast Nat.lt_succ_sqrt n
  let P1 : Finset ℕ := (Icc 1 k).filter Nat.Prime
  let P2 : Finset ℕ := (Icc (k + 1) n).filter Nat.Prime
  have hsplit : piFin n = P1.card + P2.card := by
    have hd' : Disjoint P1 P2 := disjoint_iff_ne.mpr fun a ha b hb ↦ by
      have h1 := (mem_Icc.mp (mem_filter.mp ha).1).2
      have h2 := (mem_Icc.mp (mem_filter.mp hb).1).1
      omega
    have hun : (Icc 1 n).filter Nat.Prime = P1 ∪ P2 := by
      ext p; simp only [P1, P2, mem_union, mem_filter, mem_Icc]
      refine ⟨fun ⟨⟨h1, h2⟩, hp⟩ ↦ ?_, fun h ↦ h.elim
        (fun ⟨⟨h1, h2⟩, hp⟩ ↦ ⟨⟨h1, h2.trans (Nat.sqrt_le_self n)⟩, hp⟩)
        (fun ⟨⟨h1, h2⟩, hp⟩ ↦ ⟨⟨by omega, h2⟩, hp⟩)⟩
      by_cases hle : p ≤ k
      · exact Or.inl ⟨⟨h1, hle⟩, hp⟩
      · exact Or.inr ⟨⟨by omega, h2⟩, hp⟩
    unfold piFin; rw [hun, card_union_of_disjoint hd']
  have hP1 : (P1.card : ℝ) ≤ Real.sqrt n := by
    have hnat : P1.card ≤ k := (card_le_card (filter_subset _ _)).trans (by simp)
    exact (Nat.cast_le.mpr hnat).trans hk_le
  have hP2_prod : (Real.sqrt n) ^ P2.card ≤ (4 : ℝ) ^ n := by
    have h1 : (Real.sqrt n) ^ P2.card ≤ ∏ p ∈ P2, (p : ℝ) := by
      calc
        (Real.sqrt n) ^ P2.card = ∏ _p ∈ P2, Real.sqrt n := by rw [prod_const]
        _ ≤ ∏ p ∈ P2, (p : ℝ) := prod_le_prod (fun _ _ ↦ Real.sqrt_nonneg n) fun p hp ↦
            hk1_gt.le.trans (Nat.cast_le.mpr (mem_Icc.mp (mem_filter.mp hp).1).1)
    have h2 : ∏ p ∈ P2, p ≤ 4 ^ n := by
      have hsub : P2 ⊆ (range (n + 1)).filter Nat.Prime := fun p hp ↦ by
        obtain ⟨hpI, hpr⟩ := mem_filter.mp hp
        exact mem_filter.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le (mem_Icc.mp hpI).2), hpr⟩
      have hle : ∏ p ∈ P2, p ≤ primorial n :=
        prod_le_prod_of_subset_of_one_le' hsub fun q hq _ ↦ (mem_filter.mp hq).2.one_le
      exact hle.trans (primorial_le_four_pow n)
    have h2R : ∏ p ∈ P2, (p : ℝ) ≤ (4 : ℝ) ^ n := by
      rw [← Nat.cast_prod]; exact_mod_cast h2
    exact h1.trans h2R
  have hP2 : (P2.card : ℝ) ≤ 4 * Real.log 2 / Real.log n * (n : ℝ) := by
    have hlog := Real.log_le_log (by positivity) hP2_prod
    rw [Real.log_pow, Real.log_sqrt hn_pos.le, Real.log_pow,
      show (4 : ℝ) = (2 : ℝ) ^ (2 : ℕ) by norm_num, Real.log_pow, Nat.cast_ofNat] at hlog
    rw [div_mul_eq_mul_div, le_div_iff₀ hlogn_pos]
    linarith
  rw [hsplit, Nat.cast_add]
  linarith

/-- **Lemma 3.3**: `π(2m) ≥ 2 m log 2 / log(2m) - 2` for `m ≥ 2`. -/
private lemma piFin_two_mul_ge {m : ℕ} (hm : 2 ≤ m) :
    2 * (m : ℝ) * Real.log 2 / Real.log (2 * (m : ℝ)) - 2 ≤ (piFin (2 * m) : ℝ) := by
  let B : ℕ := (2 * m).choose m
  have hB_pos : 0 < B := Nat.choose_pos (by omega)
  have hlower : 4 ^ m ≤ (2 * m) ^ 2 * B := by
    have hsum : 2 ^ (2 * m) ≤ (2 * m + 1) * B := by
      rw [← Nat.sum_range_choose (2 * m)]
      calc
        ∑ k ∈ range (2 * m + 1), (2 * m).choose k
          ≤ ∑ _k ∈ range (2 * m + 1), B := sum_le_sum fun k _ ↦ by
            simpa [B, Nat.mul_div_cancel_left m (by decide : 0 < 2)] using
              Nat.choose_le_middle k (2 * m)
        _ = (2 * m + 1) * B := by rw [sum_const, card_range, smul_eq_mul]
    have h4 : 4 ^ m = 2 ^ (2 * m) := by
      rw [show (4 : ℕ) = 2 ^ 2 by decide, ← pow_mul]
    have hpoly : 2 * m + 1 ≤ (2 * m) ^ 2 := by nlinarith
    exact (h4 ▸ hsum).trans (Nat.mul_le_mul_right B hpoly)
  have hupper : B ≤ (2 * m) ^ (piFin (2 * m)) := by
    have hfac : B = ∏ p ∈ B.primeFactors, p ^ (B.factorization p) :=
      (Nat.prod_factorization_pow_eq_self hB_pos.ne').symm
    have hsub : B.primeFactors ⊆ (Icc 1 (2 * m)).filter Nat.Prime := fun p hp ↦ by
      obtain ⟨hpr, hpB, _⟩ := Nat.mem_primeFactors.mp hp
      have hle : p ≤ 2 * m := by
        by_contra! hgt
        have h0 : B.factorization p = 0 :=
          Nat.eq_zero_of_le_zero ((Nat.factorization_choose_le_log).trans
            (le_of_eq (Nat.log_of_lt hgt)))
        have hpos := Nat.Prime.factorization_pos_of_dvd hpr hB_pos.ne' hpB
        omega
      exact mem_filter.mpr ⟨mem_Icc.mpr ⟨hpr.one_le, hle⟩, hpr⟩
    calc
      B = ∏ p ∈ B.primeFactors, p ^ (B.factorization p) := hfac
      _ ≤ ∏ _p ∈ B.primeFactors, (2 * m) := prod_le_prod' fun p hp ↦ by
          have hpr := (Nat.mem_primeFactors.mp hp).1
          calc
            p ^ (B.factorization p) ≤ p ^ (Nat.log p (2 * m)) :=
              Nat.pow_le_pow_right hpr.pos Nat.factorization_choose_le_log
            _ ≤ 2 * m := Nat.pow_log_le_self p (by omega)
      _ = (2 * m) ^ B.primeFactors.card := by rw [prod_const]
      _ ≤ (2 * m) ^ (piFin (2 * m)) :=
          Nat.pow_le_pow_right (by omega) (card_le_card hsub)
  have hcomb : (4 : ℝ) ^ m ≤ (2 * (m : ℝ)) ^ (piFin (2 * m) + 2) := by
    have hnat : 4 ^ m ≤ (2 * m) ^ (piFin (2 * m) + 2) :=
      hlower.trans ((Nat.mul_le_mul_left _ hupper).trans (by rw [pow_add, mul_comm]))
    exact_mod_cast hnat
  have hlog2m_pos : 0 < Real.log (2 * (m : ℝ)) :=
    Real.log_pos (by exact_mod_cast (show 1 < 2 * m by omega))
  have hlog := Real.log_le_log (by positivity) hcomb
  rw [Real.log_pow, show (4 : ℝ) = (2 : ℝ) ^ (2 : ℕ) by norm_num, Real.log_pow, Nat.cast_ofNat,
    Real.log_pow, Nat.cast_add, Nat.cast_ofNat] at hlog
  rw [sub_le_iff_le_add, div_le_iff₀ hlog2m_pos]
  linarith

/-- **Lemma 3.4**: at least `4n / log(16n)` primes lie in `(n, 16n]` for every `n ≥ 1024`. -/
private lemma card_primes_Ioc_ge {n : ℕ} (hn : 1024 ≤ n) :
    4 * (n : ℝ) / Real.log (16 * (n : ℝ)) ≤ (((Ioc n (16 * n)).filter Nat.Prime).card : ℝ) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  have hlogn_pos : 0 < Real.log (n : ℝ) :=
    Real.log_pos (by exact_mod_cast (show 1 < n by omega))
  have hlog16_pos : 0 < Real.log (16 * (n : ℝ)) :=
    Real.log_pos (by exact_mod_cast (show 1 < 16 * n by omega))
  have hdiff_nat : ((Ioc n (16 * n)).filter Nat.Prime).card + piFin n = piFin (16 * n) := by
    have hd : Disjoint ((Ioc n (16 * n)).filter Nat.Prime) ((Icc 1 n).filter Nat.Prime) :=
      disjoint_iff_ne.mpr fun a ha b hb ↦ by
        have h1 := (mem_Ioc.mp (mem_filter.mp ha).1).1
        have h2 := (mem_Icc.mp (mem_filter.mp hb).1).2
        omega
    have hun : ((Ioc n (16 * n)).filter Nat.Prime) ∪ ((Icc 1 n).filter Nat.Prime) =
        (Icc 1 (16 * n)).filter Nat.Prime := by
      ext p; simp only [mem_union, mem_filter, mem_Ioc, mem_Icc]
      refine ⟨fun h ↦ h.elim (fun ⟨⟨h1, h2⟩, hp⟩ ↦ ⟨⟨by omega, h2⟩, hp⟩)
        (fun ⟨⟨h1, h2⟩, hp⟩ ↦ ⟨⟨h1, by omega⟩, hp⟩), fun ⟨⟨h1, h2⟩, hp⟩ ↦ ?_⟩
      by_cases hle : p ≤ n
      · exact Or.inr ⟨⟨h1, hle⟩, hp⟩
      · exact Or.inl ⟨⟨by omega, h2⟩, hp⟩
    unfold piFin; rw [← hun, card_union_of_disjoint hd]
  have hlo := piFin_two_mul_ge (m := 8 * n) (by omega)
  rw [show 2 * (8 * n) = 16 * n by omega] at hlo
  have hlo' : 16 * (n : ℝ) * Real.log 2 / Real.log (16 * (n : ℝ)) - 2 ≤ (piFin (16 * n) : ℝ) := by
    have h1 : (2 : ℝ) * ((8 * n : ℕ) : ℝ) = 16 * (n : ℝ) := by push_cast; ring
    have h2 : (2 : ℝ) * ((8 * n : ℕ) : ℝ) * Real.log 2 = 16 * (n : ℝ) * Real.log 2 := by
      push_cast; ring
    simpa only [h1, h2] using hlo
  have hhi := piFin_le (n := n) (by omega)
  have hlog_ratio : Real.log (16 * (n : ℝ)) ≤ (7 / 5 : ℝ) * Real.log (n : ℝ) := by
    have hpow : (16 * (n : ℝ)) ^ (5 : ℕ) ≤ (n : ℝ) ^ (7 : ℕ) := by
      have hn1024 : (1024 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
      have hn2 : (16 : ℝ) ^ (5 : ℕ) ≤ (n : ℝ) ^ (2 : ℕ) := by nlinarith
      calc
        (16 * (n : ℝ)) ^ (5 : ℕ) = (16 : ℝ) ^ (5 : ℕ) * (n : ℝ) ^ (5 : ℕ) := mul_pow _ _ _
        _ ≤ (n : ℝ) ^ (2 : ℕ) * (n : ℝ) ^ (5 : ℕ) :=
          mul_le_mul_of_nonneg_right hn2 (by positivity)
        _ = (n : ℝ) ^ (7 : ℕ) := by ring
    have hlog := Real.log_le_log (by positivity) hpow
    rw [Real.log_pow, Real.log_pow] at hlog
    push_cast at hlog; linarith
  have hmain_term : 7 * (n : ℝ) / Real.log (16 * (n : ℝ)) ≤
      16 * (n : ℝ) * Real.log 2 / Real.log (16 * (n : ℝ)) -
        4 * Real.log 2 / Real.log (n : ℝ) * (n : ℝ) := by
    have hsub : 4 * Real.log 2 / Real.log (n : ℝ) * (n : ℝ) ≤
        (28 / 5 : ℝ) * (n : ℝ) * Real.log 2 / Real.log (16 * (n : ℝ)) := by
      have hinv : 1 / Real.log (n : ℝ) ≤ (7 / 5 : ℝ) / Real.log (16 * (n : ℝ)) := by
        rw [div_le_div_iff₀ hlogn_pos hlog16_pos]; linarith
      have hmul := mul_le_mul_of_nonneg_left hinv
        (show 0 ≤ 4 * (n : ℝ) * Real.log 2 by
          have hln2 : 0 < Real.log 2 := lt_trans (by norm_num) log_two_bounds.1
          positivity)
      calc
        4 * Real.log 2 / Real.log (n : ℝ) * (n : ℝ)
          = 4 * (n : ℝ) * Real.log 2 * (1 / Real.log (n : ℝ)) := by ring
        _ ≤ 4 * (n : ℝ) * Real.log 2 * ((7 / 5 : ℝ) / Real.log (16 * (n : ℝ))) := hmul
        _ = (28 / 5 : ℝ) * (n : ℝ) * Real.log 2 / Real.log (16 * (n : ℝ)) := by ring
    have hdiff : 7 * (n : ℝ) / Real.log (16 * (n : ℝ)) ≤
        (52 / 5 : ℝ) * (n : ℝ) * Real.log 2 / Real.log (16 * (n : ℝ)) := by
      refine div_le_div_of_nonneg_right ?_ hlog16_pos.le
      nlinarith [log_two_bounds.1, hn_pos]
    have hsplit_eq : (52 / 5 : ℝ) * (n : ℝ) * Real.log 2 / Real.log (16 * (n : ℝ)) =
        16 * (n : ℝ) * Real.log 2 / Real.log (16 * (n : ℝ)) -
          (28 / 5 : ℝ) * (n : ℝ) * Real.log 2 / Real.log (16 * (n : ℝ)) := by ring
    linarith [hdiff, hsub, hsplit_eq]
  have herr_term : 2 + Real.sqrt n ≤ 3 * (n : ℝ) / Real.log (16 * (n : ℝ)) := by
    rw [le_div_iff₀ hlog16_pos]
    let q : ℝ := (n : ℝ) ^ (1 / 4 : ℝ)
    have hq4 : q ^ (4 : ℕ) = (n : ℝ) := by
      change ((n : ℝ) ^ (1 / 4 : ℝ)) ^ (4 : ℕ) = (n : ℝ)
      rw [← Real.rpow_natCast, ← Real.rpow_mul hn_pos.le]; norm_num
    have hq_ge4 : (4 : ℝ) ≤ q := by
      refine le_of_pow_le_pow_left₀ (n := 4) (by decide) (by positivity) ?_
      rw [hq4]
      exact_mod_cast (show 256 ≤ n by omega)
    have hlog_le : Real.log (16 * (n : ℝ)) ≤ 2 * Real.sqrt n := by
      have ht_pow : (2 * q) ^ (4 : ℕ) = 16 * (n : ℝ) := by
        rw [mul_pow, hq4]; norm_num
      have hlt1 : Real.log (16 * (n : ℝ)) ≤ 8 * q := by
        rw [← ht_pow, Real.log_pow, Nat.cast_ofNat]
        linarith [Real.log_le_sub_one_of_pos (show 0 < 2 * q by linarith)]
      have hq2 : q ^ (2 : ℕ) = Real.sqrt n := by
        rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul hn_pos.le]; norm_num
      rw [← hq2]
      nlinarith
    have hsq32 : (32 : ℝ) ≤ Real.sqrt n :=
      Real.le_sqrt_of_sq_le (by exact_mod_cast (show 32 ^ 2 ≤ n by omega))
    have h2sq : 2 + Real.sqrt n ≤ (17 / 16 : ℝ) * Real.sqrt n := by linarith
    calc
      (2 + Real.sqrt n) * Real.log (16 * (n : ℝ))
        ≤ ((17 / 16 : ℝ) * Real.sqrt n) * (2 * Real.sqrt n) :=
          mul_le_mul h2sq hlog_le hlog16_pos.le (by positivity)
      _ = (17 / 8 : ℝ) * (Real.sqrt n * Real.sqrt n) := by ring
      _ = (17 / 8 : ℝ) * (n : ℝ) := by rw [Real.mul_self_sqrt hn_pos.le]
      _ ≤ 3 * (n : ℝ) := by linarith
  have hcast : (((Ioc n (16 * n)).filter Nat.Prime).card : ℝ) =
      (piFin (16 * n) : ℝ) - (piFin n : ℝ) := by
    have : (((Ioc n (16 * n)).filter Nat.Prime).card : ℝ) + (piFin n : ℝ) =
        (piFin (16 * n) : ℝ) := by exact_mod_cast hdiff_nat
    linarith
  have h473 : 4 * (n : ℝ) / Real.log (16 * (n : ℝ)) =
      7 * (n : ℝ) / Real.log (16 * (n : ℝ)) - 3 * (n : ℝ) / Real.log (16 * (n : ℝ)) := by ring
  linarith

end ElementaryChebyshev

/-! ### Section 4: Squarefree One-Step Chebyshev Prime-Tag Synthesis (`C = 16384`) -/

section PrimeTagSynthesis

private lemma calibration_one : 70 * (1024 : ℝ) ^ (-(3 / 4 : ℝ)) ≤ Real.log 2 := by
  have h1024 : (1024 : ℝ) ^ (3 / 4 : ℝ) = 128 * Real.sqrt 2 := by
    have hexp : ((10 : ℕ) : ℝ) * (3 / 4 : ℝ) = (7 : ℕ) + (1 / 2 : ℝ) := by norm_num
    rw [show (1024 : ℝ) = (2 : ℝ) ^ (10 : ℕ) by norm_num, ← Real.rpow_natCast,
      ← Real.rpow_mul (by norm_num), hexp,
      Real.rpow_add (by norm_num), Real.rpow_natCast, ← Real.sqrt_eq_rpow]
    norm_num
  have hsq2 : (7 / 5 : ℝ) ≤ Real.sqrt 2 := Real.le_sqrt_of_sq_le (by norm_num)
  have hle : 70 * (1024 : ℝ) ^ (-(3 / 4 : ℝ)) ≤ 25 / 64 := by
    rw [Real.rpow_neg (by norm_num), h1024, ← div_eq_mul_inv, div_le_iff₀ (by positivity)]
    linarith
  exact hle.trans (le_trans (by norm_num) log_two_bounds.1.le)

private lemma calibration_two {w : ℕ} (hw : 1 ≤ w) :
    70 * (w : ℝ) ^ (3 / 4 : ℝ) < 4 * (1024 * (w : ℝ)) / Real.log (16384 * (w : ℝ)) := by
  have hw_pos : (0 : ℝ) < (w : ℝ) := by positivity
  have hlog_pos : 0 < Real.log (16384 * (w : ℝ)) :=
    Real.log_pos (by exact_mod_cast (show 1 < 16384 * w by omega))
  set q : ℝ := (w : ℝ) ^ (1 / 4 : ℝ)
  have hq1 : (1 : ℝ) ≤ q := Real.one_le_rpow (Nat.one_le_cast.mpr hw) (by norm_num)
  have hq4 : q ^ (4 : ℕ) = (w : ℝ) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hw_pos.le]; norm_num
  have hlog_lt : Real.log (16384 * (w : ℝ)) < 12 * q := by
    rw [Real.log_mul (by norm_num) hw_pos.ne',
      show (16384 : ℝ) = (2 : ℝ) ^ (14 : ℕ) by norm_num, Real.log_pow, Nat.cast_ofNat,
      ← hq4, Real.log_pow, Nat.cast_ofNat]
    linarith [log_two_bounds.2, Real.log_le_sub_one_of_pos (show 0 < q by linarith)]
  rw [lt_div_iff₀ hlog_pos]
  have hmul : (w : ℝ) ^ (3 / 4 : ℝ) * q = (w : ℝ) := by
    simp only [q]; rw [← Real.rpow_add hw_pos]; norm_num
  calc
    70 * (w : ℝ) ^ (3 / 4 : ℝ) * Real.log (16384 * (w : ℝ))
      < 70 * (w : ℝ) ^ (3 / 4 : ℝ) * (12 * q) :=
        mul_lt_mul_of_pos_left hlog_lt (by positivity)
    _ = 840 * ((w : ℝ) ^ (3 / 4 : ℝ) * q) := by ring
    _ = 840 * (w : ℝ) := by rw [hmul]
    _ < 4 * (1024 * (w : ℝ)) := by linarith

-- Injective natural-number encodings of LayerTag, I₀, Finset ℕ, and prime-table tags
private def encLayerTag : LayerTag → ℕ
  | .unit => Nat.pair 0 0
  | .zero => Nat.pair 1 0
  | .pos r e => Nat.pair 2 (Nat.pair r e)

private lemma encLayerTag_injective : Function.Injective encLayerTag := by
  intro a b h
  cases a <;> cases b
  · rfl
  · simp [encLayerTag, Nat.pair_eq_pair] at h
  · simp [encLayerTag, Nat.pair_eq_pair] at h
  · simp [encLayerTag, Nat.pair_eq_pair] at h
  · rfl
  · simp [encLayerTag, Nat.pair_eq_pair] at h
  · simp [encLayerTag, Nat.pair_eq_pair] at h
  · simp [encLayerTag, Nat.pair_eq_pair] at h
  · obtain ⟨hr, he⟩ := Nat.pair_eq_pair.mp (Nat.pair_eq_pair.mp h).2
    rw [hr, he]

private def encI₀ (i : I₀) : ℕ :=
  Nat.pair i.1.1 (Nat.pair i.1.2.1 (encLayerTag i.1.2.2))

private lemma encI₀_injective : Function.Injective encI₀ := by
  intro i₁ i₂ h
  simp only [encI₀, Nat.pair_eq_pair] at h
  exact Subtype.ext (Prod.ext h.1 (Prod.ext h.2.1 (encLayerTag_injective h.2.2)))

private def encFinset (S : Finset ℕ) : ℕ := ∑ x ∈ S, 2 ^ x

private lemma sum_two_pow_lt {S : Finset ℕ} {m : ℕ} (h : ∀ x ∈ S, x < m) :
    ∑ x ∈ S, 2 ^ x < 2 ^ m := by
  have hle : ∑ x ∈ S, 2 ^ x ≤ ∑ x ∈ range m, 2 ^ x :=
    sum_le_sum_of_subset_of_nonneg (fun x hx ↦ mem_range.mpr (h x hx)) fun _ _ _ ↦ Nat.zero_le _
  have hgeom : ∀ n : ℕ, ∑ x ∈ range n, 2 ^ x < 2 ^ n := by
    intro n
    induction n with
    | zero => simp
    | succ k ih =>
      have : 1 ≤ 2 ^ k := Nat.one_le_two_pow
      rw [sum_range_succ, Nat.pow_succ, mul_two]; omega
  exact lt_of_le_of_lt hle (hgeom m)

private lemma encFinset_injective : Function.Injective encFinset := by
  intro S₁ S₂ heq
  by_contra hne
  have hsd : ((S₁ \ S₂) ∪ (S₂ \ S₁)).Nonempty := by
    by_contra hempty
    rw [not_nonempty_iff_eq_empty, union_eq_empty, sdiff_eq_empty_iff_subset,
      sdiff_eq_empty_iff_subset] at hempty
    exact hne (Subset.antisymm hempty.1 hempty.2)
  let m := ((S₁ \ S₂) ∪ (S₂ \ S₁)).max' hsd
  have hm_mem : m ∈ (S₁ \ S₂) ∪ (S₂ \ S₁) := max'_mem _ hsd
  have hgt (x : ℕ) (hx : m < x) : x ∈ S₁ ↔ x ∈ S₂ := by
    by_contra hiff
    have hx_sd : x ∈ (S₁ \ S₂) ∪ (S₂ \ S₁) := by
      by_cases h1 : x ∈ S₁
      · exact mem_union_left _ (mem_sdiff.mpr ⟨h1, fun h2 ↦ hiff ⟨fun _ ↦ h2, fun _ ↦ h1⟩⟩)
      · have h2 : x ∈ S₂ := by tauto
        exact mem_union_right _ (mem_sdiff.mpr ⟨h2, h1⟩)
    exact Nat.not_lt.mpr (le_max' _ x hx_sd) hx
  have hhi : ∑ x ∈ S₁ with m < x, 2 ^ x = ∑ x ∈ S₂ with m < x, 2 ^ x :=
    sum_congr (by ext x; simp only [mem_filter]; exact and_congr_left fun hx ↦ hgt x hx)
      fun _ _ ↦ rfl
  have hsplit (S : Finset ℕ) : encFinset S =
      (∑ x ∈ S with x < m, 2 ^ x) + (if m ∈ S then 2 ^ m else 0) +
        ∑ x ∈ S with m < x, 2 ^ x := by
    unfold encFinset
    have hpw (x : ℕ) : (2 : ℕ) ^ x =
        (if x < m then 2 ^ x else 0) + (if x = m then 2 ^ x else 0) +
          (if m < x then 2 ^ x else 0) := by
      rcases lt_trichotomy x m with h | rfl | h
      · simp [h, Nat.ne_of_lt h, Nat.not_lt.mpr h.le]
      · simp
      · simp [h, Nat.ne_of_gt h, Nat.not_lt.mpr h.le]
    conv_lhs => arg 2; ext x; rw [hpw x]
    rw [sum_add_distrib, sum_add_distrib, sum_filter, sum_filter]
    congr 1; congr 1
    by_cases hm : m ∈ S
    · rw [if_pos hm]
      exact (sum_eq_single_of_mem m hm (fun b _ hb ↦ if_neg hb)).trans (if_pos rfl)
    · rw [if_neg hm]; exact sum_eq_zero fun b hb ↦ if_neg fun h : b = m ↦ hm (h ▸ hb)
  have hlo1 : ∑ x ∈ S₁ with x < m, 2 ^ x < 2 ^ m :=
    sum_two_pow_lt fun x hx ↦ (mem_filter.mp hx).2
  have hlo2 : ∑ x ∈ S₂ with x < m, 2 ^ x < 2 ^ m :=
    sum_two_pow_lt fun x hx ↦ (mem_filter.mp hx).2
  rw [hsplit S₁, hsplit S₂, hhi] at heq
  rcases mem_union.mp hm_mem with hm1 | hm2
  · obtain ⟨h1, h2⟩ := mem_sdiff.mp hm1; rw [if_pos h1, if_neg h2] at heq; omega
  · obtain ⟨h2, h1⟩ := mem_sdiff.mp hm2; rw [if_neg h1, if_pos h2] at heq; omega

private def mkBaseTag (i : I₀) : ℕ := Nat.pair 0 (encI₀ i)

private def mkStepTag (i : I₀) (S : Finset ℕ) : ℕ :=
  Nat.pair 1 (Nat.pair (encI₀ i) (encFinset S))

private lemma mkBaseTag_inj : Function.Injective mkBaseTag := fun _ _ h ↦
  encI₀_injective ((Nat.pair_eq_pair.mp h).2)

private lemma mkStepTag_inj {i₁ i₂ : I₀} {S₁ S₂ : Finset ℕ}
    (h : mkStepTag i₁ S₁ = mkStepTag i₂ S₂) : i₁ = i₂ ∧ S₁ = S₂ := by
  simp only [mkStepTag, Nat.pair_eq_pair, true_and] at h
  exact ⟨encI₀_injective h.1, encFinset_injective h.2⟩

private lemma mkBaseTag_ne_mkStepTag (i₁ i₂ : I₀) (S : Finset ℕ) :
    mkBaseTag i₁ ≠ mkStepTag i₂ S := by
  simp [mkBaseTag, mkStepTag, Nat.pair_eq_pair]

private def primesWindow (w : ℕ) : Finset ℕ :=
  (Ioc (1024 * w) (16384 * w)).filter Nat.Prime

/-- Given previous levels `prev u = (T_u, q_u)` for `u < w`, build the level-`w` tag set `T_w`. -/
private noncomputable def buildTagSet (w : ℕ)
    (Tprev : ℕ → Finset ℕ) (qprev : ℕ → ℕ) : Finset ℕ :=
  open scoped Classical in
  let Tlt : Finset ℕ := (Icc 1 (w - 1)).biUnion Tprev
  let bases : Finset ℕ := (fiberI₀ w).image mkBaseTag
  let steps : Finset ℕ := (Tlt.powerset.filter Finset.Nonempty).biUnion fun S ↦
    let d : ℕ := ∏ γ ∈ S, qprev γ
    if 1 ≤ d ∧ d ∣ w then (fiberI₀ (w / d)).image fun i ↦ mkStepTag i S else ∅
  bases ∪ steps

private lemma mem_buildTagSet {w : ℕ} (_hw : 1 ≤ w) {Tprev : ℕ → Finset ℕ} {qprev : ℕ → ℕ}
    (hq_pos : ∀ γ ∈ (Icc 1 (w - 1)).biUnion Tprev, 1 ≤ qprev γ) {τ : ℕ} :
    τ ∈ buildTagSet w Tprev qprev ↔
      (∃ i : I₀, W₀ i = w ∧ τ = mkBaseTag i) ∨
      (∃ i : I₀, ∃ S : Finset ℕ, S ⊆ (Icc 1 (w - 1)).biUnion Tprev ∧ S.Nonempty ∧
        W₀ i * (∏ γ ∈ S, qprev γ) = w ∧ τ = mkStepTag i S) := by
  classical
  simp only [buildTagSet, mem_union, mem_image, mem_fiberI₀, mem_biUnion, mem_filter,
    mem_powerset]
  refine or_congr ⟨fun ⟨i, hi, hτ⟩ ↦ ⟨i, hi, hτ.symm⟩, fun ⟨i, hi, hτ⟩ ↦ ⟨i, hi, hτ.symm⟩⟩ ?_
  constructor
  · rintro ⟨S, ⟨hSsub, hSne⟩, hmem⟩
    set d : ℕ := ∏ γ ∈ S, qprev γ
    by_cases hd : 1 ≤ d ∧ d ∣ w
    · rw [if_pos hd] at hmem
      obtain ⟨i, hi, hτ⟩ := mem_image.mp hmem
      rw [mem_fiberI₀] at hi
      exact ⟨i, S, hSsub, hSne, by rw [hi, Nat.div_mul_cancel hd.2], hτ.symm⟩
    · rw [if_neg hd] at hmem; simp at hmem
  · rintro ⟨i, S, hSsub, hSne, hmul, rfl⟩
    refine ⟨S, ⟨hSsub, hSne⟩, ?_⟩
    have hd1 : 1 ≤ ∏ γ ∈ S, qprev γ :=
      Nat.one_le_iff_ne_zero.mpr (prod_ne_zero_iff.mpr fun γ hγ ↦
        Nat.ne_of_gt (hq_pos γ (hSsub hγ)))
    have hdd : (∏ γ ∈ S, qprev γ) ∣ w := ⟨W₀ i, by rw [← hmul, mul_comm]⟩
    rw [if_pos ⟨hd1, hdd⟩]
    exact mem_image.mpr ⟨i, mem_fiberI₀.mpr (by rw [← hmul, Nat.mul_div_cancel _ hd1]), rfl⟩

/-- Lookup prime assigned to `γ` at the least level `u ∈ [1, w - 1]` containing `γ`. -/
private noncomputable def lookupPrime (w : ℕ)
    (prev : (u : ℕ) → u < w → Finset ℕ × (ℕ → ℕ)) (γ : ℕ) : ℕ :=
  open scoped Classical in
  if h : ∃ u : Fin w, 1 ≤ u.1 ∧ γ ∈ (prev u.1 u.2).1 then
    let u := Classical.choose h
    (prev u.1 u.2).2 γ
  else 0

private noncomputable def choosePrimeInj (Tw avail : Finset ℕ) : ℕ → ℕ :=
  open scoped Classical in
  if hcard : Tw.card ≤ avail.card then
    have hne : Nonempty (Tw ↪ avail) := by
      rw [← Fintype.card_coe Tw, ← Fintype.card_coe avail] at hcard
      exact Function.Embedding.nonempty_of_card_le hcard
    let emb : Tw ↪ avail := Classical.choice hne
    fun τ ↦ if hτ : τ ∈ Tw then (emb ⟨τ, hτ⟩).1 else 0
  else fun _ ↦ 0

private lemma choosePrimeInj_spec {Tw avail : Finset ℕ} (hcard : Tw.card ≤ avail.card) :
    (∀ τ ∈ Tw, choosePrimeInj Tw avail τ ∈ avail) ∧
    Set.InjOn (choosePrimeInj Tw avail) (Tw : Set ℕ) := by
  classical
  have hne : Nonempty (Tw ↪ avail) := by
    rw [← Fintype.card_coe Tw, ← Fintype.card_coe avail] at hcard
    exact Function.Embedding.nonempty_of_card_le hcard
  refine ⟨fun τ hτ ↦ ?_, fun τ₁ h1 τ₂ h2 heq ↦ ?_⟩
  · simp only [choosePrimeInj, dif_pos hcard, dif_pos hτ]
    exact Subtype.coe_prop _
  · have h1' : τ₁ ∈ Tw := mem_coe.mp h1
    have h2' : τ₂ ∈ Tw := mem_coe.mp h2
    simp only [choosePrimeInj, dif_pos hcard, dif_pos h1', dif_pos h2'] at heq
    exact congr_arg Subtype.val ((Classical.choice hne).injective (Subtype.ext heq))

private noncomputable def tagStep (w : ℕ)
    (prev : (u : ℕ) → u < w → Finset ℕ × (ℕ → ℕ)) : Finset ℕ × (ℕ → ℕ) :=
  if w = 0 then (∅, fun _ ↦ 0)
  else
    let Tprev : ℕ → Finset ℕ := fun u ↦ if hu : u < w then (prev u hu).1 else ∅
    let qprev : ℕ → ℕ := lookupPrime w prev
    let Tw : Finset ℕ := buildTagSet w Tprev qprev
    let Tlt : Finset ℕ := (Icc 1 (w - 1)).biUnion Tprev
    let avail : Finset ℕ := primesWindow w \ Tlt.image qprev
    (Tw, choosePrimeInj Tw avail)

/-- Strong-recursive construction of `(T_w, q_w)` for all `w : ℕ`. -/
private noncomputable def tagLevel : ℕ → Finset ℕ × (ℕ → ℕ) :=
  Nat.strongRec tagStep

private noncomputable def Tset (w : ℕ) : Finset ℕ := (tagLevel w).1
private noncomputable def qLevel (w : ℕ) : ℕ → ℕ := (tagLevel w).2

private lemma tagLevel_unfold {w : ℕ} (hw : 1 ≤ w) :
    let Tprev : ℕ → Finset ℕ := fun u ↦ if u < w then Tset u else ∅
    let qprev : ℕ → ℕ := lookupPrime w (fun u _ ↦ tagLevel u)
    let Tw : Finset ℕ := buildTagSet w Tprev qprev
    let Tlt : Finset ℕ := (Icc 1 (w - 1)).biUnion Tprev
    let avail : Finset ℕ := primesWindow w \ Tlt.image qprev
    tagLevel w = (Tw, choosePrimeInj Tw avail) := by
  intro Tprev qprev Tw Tlt avail
  have hw0 : w ≠ 0 := by omega
  have h1 : tagLevel w = tagStep w (fun u _ ↦ tagLevel u) := by
    conv_lhs => unfold tagLevel; rw [Nat.strongRec]
    rfl
  rw [h1]
  unfold tagStep
  rw [if_neg hw0]
  dsimp only
  simp only [dite_eq_ite]
  rfl

private lemma Tset_eq {w : ℕ} (hw : 1 ≤ w) :
    Tset w = buildTagSet w (fun u ↦ if u < w then Tset u else ∅)
      (lookupPrime w (fun u _ ↦ tagLevel u)) :=
  congr_arg Prod.fst (tagLevel_unfold hw)

private lemma tagLevel_eq_pos {w : ℕ} (hw : 1 ≤ w)
    (hcard : (Tset w).card ≤
      (primesWindow w \ ((Icc 1 (w - 1)).biUnion Tset).image
        (lookupPrime w (fun u _ ↦ tagLevel u))).card) :
    let avail := primesWindow w \ ((Icc 1 (w - 1)).biUnion Tset).image
      (lookupPrime w (fun u _ ↦ tagLevel u))
    (∀ τ ∈ Tset w, qLevel w τ ∈ avail) ∧ Set.InjOn (qLevel w) (Tset w : Set ℕ) := by
  have hbiU : (Icc 1 (w - 1)).biUnion (fun u ↦ if u < w then Tset u else ∅) =
      (Icc 1 (w - 1)).biUnion Tset :=
    biUnion_congr rfl fun u hu ↦ if_pos (by have := (mem_Icc.mp hu).2; omega)
  have hq : qLevel w = choosePrimeInj (Tset w)
      (primesWindow w \ ((Icc 1 (w - 1)).biUnion Tset).image
        (lookupPrime w (fun u _ ↦ tagLevel u))) := by
    have h2 := congr_arg Prod.snd (tagLevel_unfold hw)
    dsimp only at h2
    rw [← Tset_eq hw, hbiU] at h2
    exact h2
  intro avail
  rw [hq]
  exact choosePrimeInj_spec hcard

private lemma decode_tag_eq {u : ℕ} (hu : 1 ≤ u) {Tprev : ℕ → Finset ℕ} {qprev : ℕ → ℕ}
    (hq_pos : ∀ γ ∈ (Icc 1 (u - 1)).biUnion Tprev, 1 ≤ qprev γ)
    {τ : ℕ} (hτ : τ ∈ buildTagSet u Tprev qprev) :
    ∃ i : I₀, ∃ S : Finset ℕ,
      S ⊆ (Icc 1 (u - 1)).biUnion Tprev ∧
      W₀ i * (∏ γ ∈ S, qprev γ) = u ∧
      ((S = ∅ ∧ τ = mkBaseTag i) ∨ (S.Nonempty ∧ τ = mkStepTag i S)) := by
  rcases (mem_buildTagSet hu hq_pos).mp hτ with ⟨i, hi, rfl⟩ | ⟨i, S, hSsub, hSne, hmul, rfl⟩
  · exact ⟨i, ∅, empty_subset _, by simp [hi], Or.inl ⟨rfl, rfl⟩⟩
  · exact ⟨i, S, hSsub, hmul, Or.inr ⟨hSne, rfl⟩⟩

/-- **Theorem 4.2 (Universal recursive prime-tag table)**: mutual strong induction establishing
level disjointness, `S(w) = ∑_{u=1}^w |T_u| u^{-3/4} ≤ 70`, and injective prime assignments into
`(1024 w, 16384 w] \ Used_w` for every `w : ℕ`. -/
private lemma tagLevel_invariant :
    ∀ w : ℕ,
      (∑ u ∈ Icc 1 w, (Tset u).card * (u : ℝ) ^ (-(3 / 4 : ℝ)) ≤ 70) ∧
      (∀ u₁ u₂, 1 ≤ u₁ → u₁ < u₂ → u₂ ≤ w → Disjoint (Tset u₁) (Tset u₂)) ∧
      (∀ u, 1 ≤ u → u ≤ w →
        (∀ τ ∈ Tset u, qLevel u τ ∈ primesWindow u) ∧
        Set.InjOn (qLevel u) (Tset u : Set ℕ) ∧
        (∀ v, 1 ≤ v → v < u → ∀ γ ∈ Tset v, ∀ τ ∈ Tset u, qLevel u τ ≠ qLevel v γ)) := by
  classical
  intro w
  induction w using Nat.strong_induction_on with
  | h w ih =>
    rcases Nat.eq_zero_or_pos w with rfl | hw
    · refine ⟨by simp, fun u₁ u₂ h1 hlt h2 ↦ by omega, fun u h1 h2 ↦ by omega⟩
    · obtain ⟨hS_prev, hdisj_prev, hq_prev⟩ := ih (w - 1) (by omega)
      let Tprev (m : ℕ) : ℕ → Finset ℕ := fun u ↦ if u < m then Tset u else ∅
      let qprev (m : ℕ) : ℕ → ℕ := lookupPrime m (fun u _ ↦ tagLevel u)
      have hbiU_eq {m : ℕ} (hm : 1 ≤ m) :
          (Icc 1 (m - 1)).biUnion (Tprev m) = (Icc 1 (m - 1)).biUnion Tset :=
        biUnion_congr rfl fun u hu ↦ if_pos (by have := (mem_Icc.mp hu).2; omega)
      have hlookup_eq {m u : ℕ} (hm : m ≤ w) (hu1 : 1 ≤ u) (hum : u < m)
          {γ : ℕ} (hγ : γ ∈ Tset u) : qprev m γ = qLevel u γ := by
        have hex : ∃ u' : Fin m, 1 ≤ u'.1 ∧ γ ∈ (tagLevel u'.1).1 := ⟨⟨u, hum⟩, hu1, hγ⟩
        simp only [qprev, lookupPrime, dif_pos hex]
        set u' := Classical.choose hex
        obtain ⟨hu'1, hγ'⟩ : 1 ≤ u'.1 ∧ γ ∈ Tset u'.1 := Classical.choose_spec hex
        have heq_u : u'.1 = u := by
          rcases lt_trichotomy u'.1 u with hlt | heq | hgt
          · exact (disjoint_left.mp (hdisj_prev u'.1 u hu'1 hlt (by omega)) hγ' hγ).elim
          · exact heq
          · exact (disjoint_left.mp (hdisj_prev u u'.1 hu1 hgt (by omega)) hγ hγ').elim
        rw [heq_u]; rfl
      have hqprev_pos {m : ℕ} (hm1 : 1 ≤ m) (hmw : m ≤ w) :
          ∀ γ ∈ (Icc 1 (m - 1)).biUnion (Tprev m), 1 ≤ qprev m γ := by
        rw [hbiU_eq hm1]
        intro γ hγ
        obtain ⟨v, hv, hγv⟩ := mem_biUnion.mp hγ
        obtain ⟨hv1, hvm⟩ := mem_Icc.mp hv
        rw [hlookup_eq hmw hv1 (by omega) hγv]
        exact (mem_filter.mp ((hq_prev v hv1 (by omega)).1 γ hγv)).2.one_le
      -- Every τ ∈ Tset u (1 ≤ u ≤ w) decodes to (i, S) with S ⊆ Tlt w and W₀ i * ∏ qprev w = u
      let Tlt : Finset ℕ := (Icc 1 (w - 1)).biUnion Tset
      have hdecode_u {u : ℕ} (hu1 : 1 ≤ u) (huw : u ≤ w) {τ : ℕ} (hτ : τ ∈ Tset u) :
          ∃ i : I₀, ∃ S : Finset ℕ,
            S ⊆ Tlt ∧ W₀ i * (∏ γ ∈ S, qprev w γ) = u ∧
            ((S = ∅ ∧ τ = mkBaseTag i) ∨ (S.Nonempty ∧ τ = mkStepTag i S)) := by
        rw [Tset_eq hu1] at hτ
        obtain ⟨i, S, hSsub, hmul, hform⟩ := decode_tag_eq hu1 (hqprev_pos hu1 huw) hτ
        rw [hbiU_eq hu1] at hSsub
        have hSsub_w : S ⊆ Tlt := fun γ hγ ↦ by
          obtain ⟨v, hv, hγv⟩ := mem_biUnion.mp (hSsub hγ)
          exact mem_biUnion.mpr ⟨v, Icc_subset_Icc_right (by omega) hv, hγv⟩
        have hprod_eq : ∏ γ ∈ S, qprev u γ = ∏ γ ∈ S, qprev w γ := by
          refine prod_congr rfl fun γ hγ ↦ ?_
          obtain ⟨v, hv, hγv⟩ := mem_biUnion.mp (hSsub hγ)
          obtain ⟨hv1, hvu⟩ := mem_Icc.mp hv
          rw [hlookup_eq huw hv1 (by omega) hγv, hlookup_eq le_rfl hv1 (by omega) hγv]
        exact ⟨i, S, hSsub_w, hprod_eq ▸ hmul, hform⟩
      -- Disjointness holds for all 1 ≤ u₁ < u₂ ≤ w (since (i, S) is uniquely recovered from τ)
      have hdisj_w : ∀ u₁ u₂, 1 ≤ u₁ → u₁ < u₂ → u₂ ≤ w → Disjoint (Tset u₁) (Tset u₂) := by
        intro u₁ u₂ hu₁ hlt hu₂
        refine disjoint_left.mpr fun τ hτ₁ hτ₂ ↦ ?_
        obtain ⟨i₁, S₁, _, hm₁, hf₁⟩ := hdecode_u hu₁ (by omega) hτ₁
        obtain ⟨i₂, S₂, _, hm₂, hf₂⟩ := hdecode_u (by omega) hu₂ hτ₂
        have heq_iS : i₁ = i₂ ∧ S₁ = S₂ := by
          rcases hf₁ with ⟨rfl, h1⟩ | ⟨_, h1⟩ <;> rcases hf₂ with ⟨rfl, h2⟩ | ⟨_, h2⟩
          · exact ⟨mkBaseTag_inj (h1.symm.trans h2), rfl⟩
          · exact (mkBaseTag_ne_mkStepTag i₁ i₂ S₂ (h1.symm.trans h2)).elim
          · exact (mkBaseTag_ne_mkStepTag i₂ i₁ S₁ (h2.symm.trans h1)).elim
          · exact mkStepTag_inj (h1.symm.trans h2)
        rcases heq_iS with ⟨rfl, rfl⟩
        omega
      -- Step (2): S(w) ≤ 70
      have hS_w : ∑ u ∈ Icc 1 w, (Tset u).card * (u : ℝ) ^ (-(3 / 4 : ℝ)) ≤ 70 := by
        let Allw : Finset ℕ := (Icc 1 w).biUnion Tset
        have hpair_disj : (Icc 1 w : Set ℕ).PairwiseDisjoint Tset := fun u₁ h1 u₂ h2 hne ↦ by
          rcases lt_trichotomy u₁ u₂ with h | h | h
          · exact hdisj_w u₁ u₂ (mem_Icc.mp h1).1 h (mem_Icc.mp h2).2
          · exact (hne h).elim
          · exact (hdisj_w u₂ u₁ (mem_Icc.mp h2).1 h (mem_Icc.mp h1).2).symm
        have hex_dec (τ : Allw) : ∃ p : I₀ × Finset ℕ,
            p.2 ⊆ Tlt ∧
            ((p.2 = ∅ ∧ τ.1 = mkBaseTag p.1) ∨ (p.2.Nonempty ∧ τ.1 = mkStepTag p.1 p.2)) := by
          obtain ⟨u, hu, hτu⟩ := mem_biUnion.mp τ.2
          obtain ⟨i, S, hSsub, _, hform⟩ := hdecode_u (mem_Icc.mp hu).1 (mem_Icc.mp hu).2 hτu
          exact ⟨(i, S), hSsub, hform⟩
        let dec : Allw → I₀ × Finset ℕ := fun τ ↦ Classical.choose (hex_dec τ)
        have hdec_spec (τ : Allw) := Classical.choose_spec (hex_dec τ)
        have hdec_inj : Function.Injective dec := by
          intro τ₁ τ₂ heq
          have hs1 : (dec τ₁).2 = ∅ ∧ τ₁.1 = mkBaseTag (dec τ₁).1 ∨
              (dec τ₁).2.Nonempty ∧ τ₁.1 = mkStepTag (dec τ₁).1 (dec τ₁).2 := (hdec_spec τ₁).2
          have hs2 : (dec τ₂).2 = ∅ ∧ τ₂.1 = mkBaseTag (dec τ₂).1 ∨
              (dec τ₂).2.Nonempty ∧ τ₂.1 = mkStepTag (dec τ₂).1 (dec τ₂).2 := (hdec_spec τ₂).2
          rw [heq] at hs1
          apply Subtype.ext
          rcases hs1 with ⟨he, h1⟩ | ⟨hne, h1⟩ <;> rcases hs2 with ⟨he', h2⟩ | ⟨hne', h2⟩
          · rw [h1, h2]
          · rw [he] at hne'; exact (not_nonempty_empty hne').elim
          · rw [he'] at hne; exact (not_nonempty_empty hne).elim
          · rw [h1, h2]
        have hdec_wt {u : ℕ} (hu1 : 1 ≤ u) (huw : u ≤ w) {τ : ℕ} (hτ : τ ∈ Tset u)
            (hτA : τ ∈ Allw) :
            W₀ (dec ⟨τ, hτA⟩).1 * (∏ γ ∈ (dec ⟨τ, hτA⟩).2, qprev w γ) = u := by
          obtain ⟨i, S, _, hmul, hform⟩ := hdecode_u hu1 huw hτ
          have hs := (hdec_spec ⟨τ, hτA⟩).2
          have heq : (dec ⟨τ, hτA⟩).1 = i ∧ (dec ⟨τ, hτA⟩).2 = S := by
            rcases hs with ⟨he, h1⟩ | ⟨_, h1⟩ <;> rcases hform with ⟨rfl, h2⟩ | ⟨_, h2⟩
            · exact ⟨mkBaseTag_inj (h1.symm.trans h2), he⟩
            · exact (mkBaseTag_ne_mkStepTag _ _ _ (h1.symm.trans h2)).elim
            · exact (mkBaseTag_ne_mkStepTag _ _ _ (h2.symm.trans h1)).elim
            · exact mkStepTag_inj (h1.symm.trans h2)
          rw [heq.1, heq.2, hmul]
        let wtPair : I₀ × Finset ℕ → ℝ := fun p ↦
          (W₀ p.1 : ℝ) ^ (-(3 / 4 : ℝ)) * ∏ γ ∈ p.2, (qprev w γ : ℝ) ^ (-(3 / 4 : ℝ))
        have hqprev_rpos {γ : ℕ} (hγ : γ ∈ Tlt) : (0 : ℝ) < (qprev w γ : ℝ) := by
          have := hqprev_pos hw le_rfl γ (by rwa [hbiU_eq hw])
          exact Nat.cast_pos.mpr this
        have hS_rewrite : ∑ u ∈ Icc 1 w, (Tset u).card * (u : ℝ) ^ (-(3 / 4 : ℝ)) =
            ∑ p ∈ univ.image dec, wtPair p := by
          rw [sum_image fun a _ b _ h ↦ hdec_inj h]
          let gAll (τ : ℕ) : ℝ := if hA : τ ∈ Allw then wtPair (dec ⟨τ, hA⟩) else 0
          have h1 : ∑ u ∈ Icc 1 w, (Tset u).card * (u : ℝ) ^ (-(3 / 4 : ℝ)) =
              ∑ u ∈ Icc 1 w, ∑ τ ∈ Tset u, gAll τ := by
            refine sum_congr rfl fun u hu ↦ ?_
            have hterm_u : ∀ τ ∈ Tset u, gAll τ = (u : ℝ) ^ (-(3 / 4 : ℝ)) := by
              intro τ hτ
              have hA : τ ∈ Allw := mem_biUnion.mpr ⟨u, hu, hτ⟩
              simp only [gAll, dif_pos hA]
              have hmul := hdec_wt (mem_Icc.mp hu).1 (mem_Icc.mp hu).2 hτ hA
              have hprod_rpow : ∀ (A : Finset ℕ), (∀ γ ∈ A, 0 ≤ (qprev w γ : ℝ)) →
                  (∏ γ ∈ A, (qprev w γ : ℝ)) ^ (-(3 / 4 : ℝ)) =
                    ∏ γ ∈ A, (qprev w γ : ℝ) ^ (-(3 / 4 : ℝ)) := by
                intro A
                induction A using Finset.induction_on with
                | empty => intro _; simp
                | @insert a s has ihA =>
                  intro hnn
                  rw [prod_insert has, prod_insert has,
                    Real.mul_rpow (hnn a (mem_insert_self a s))
                      (prod_nonneg fun γ hγ ↦ hnn γ (mem_insert_of_mem hγ)),
                    ihA fun γ hγ ↦ hnn γ (mem_insert_of_mem hγ)]
              rw [← hmul, Nat.cast_mul, Nat.cast_prod,
                Real.mul_rpow (Nat.cast_nonneg _)
                  (prod_nonneg fun γ _ ↦ Nat.cast_nonneg _),
                hprod_rpow _ fun γ _ ↦ Nat.cast_nonneg _]
            rw [sum_congr rfl hterm_u, sum_const, nsmul_eq_mul]
          have h2 : ∑ u ∈ Icc 1 w, ∑ τ ∈ Tset u, gAll τ = ∑ τ ∈ Allw, gAll τ :=
            (sum_biUnion hpair_disj).symm
          have hlhs : ∑ τ : Allw, wtPair (dec τ) = ∑ τ ∈ Allw, gAll τ := by
            rw [univ_eq_attach, ← sum_attach Allw gAll]
            exact sum_congr rfl fun τ _ ↦ by simp only [gAll, dif_pos τ.2]
          rw [h1, h2, ← hlhs]
        let Fw : Finset I₀ := univ.image fun τ : Allw ↦ (dec τ).1
        have hbox : ∑ p ∈ univ.image dec, wtPair p ≤
            (∑ i ∈ Fw, (W₀ i : ℝ) ^ (-(3 / 4 : ℝ))) *
              ∏ γ ∈ Tlt, (1 + (qprev w γ : ℝ) ^ (-(3 / 4 : ℝ))) := by
          have hsub : univ.image dec ⊆ Fw ×ˢ Tlt.powerset := by
            intro p hp
            obtain ⟨τ, _, rfl⟩ := mem_image.mp hp
            exact mem_product.mpr ⟨mem_image_of_mem _ (mem_univ τ),
              mem_powerset.mpr (hdec_spec τ).1⟩
          calc
            ∑ p ∈ univ.image dec, wtPair p
              ≤ ∑ p ∈ Fw ×ˢ Tlt.powerset, wtPair p :=
                sum_le_sum_of_subset_of_nonneg hsub fun p _ _ ↦ by
                  simp only [wtPair]
                  exact mul_nonneg (by positivity) (prod_nonneg fun _ _ ↦
                    Real.rpow_nonneg (Nat.cast_nonneg _) _)
            _ = (∑ i ∈ Fw, (W₀ i : ℝ) ^ (-(3 / 4 : ℝ))) *
                  ∑ S ∈ Tlt.powerset, ∏ γ ∈ S, (qprev w γ : ℝ) ^ (-(3 / 4 : ℝ)) := by
                simp only [wtPair, sum_product, ← mul_sum, ← sum_mul]
            _ = (∑ i ∈ Fw, (W₀ i : ℝ) ^ (-(3 / 4 : ℝ))) *
                  ∏ γ ∈ Tlt, (1 + (qprev w γ : ℝ) ^ (-(3 / 4 : ℝ))) := by
                rw [prod_one_add]
        have hprod_le2 : ∏ γ ∈ Tlt, (1 + (qprev w γ : ℝ) ^ (-(3 / 4 : ℝ))) ≤ 2 := by
          have hexp1 : ∏ γ ∈ Tlt, (1 + (qprev w γ : ℝ) ^ (-(3 / 4 : ℝ))) ≤
              Real.exp (∑ γ ∈ Tlt, (qprev w γ : ℝ) ^ (-(3 / 4 : ℝ))) := by
            rw [Real.exp_sum]
            refine prod_le_prod (fun γ _ ↦ by positivity) fun γ _ ↦ ?_
            linarith [Real.add_one_le_exp ((qprev w γ : ℝ) ^ (-(3 / 4 : ℝ)))]
          have hpair_lt : (Icc 1 (w - 1) : Set ℕ).PairwiseDisjoint Tset :=
            hpair_disj.subset (coe_subset.mpr (Icc_subset_Icc_right (by omega)))
          have hsum_lt : ∑ γ ∈ Tlt, (qprev w γ : ℝ) ^ (-(3 / 4 : ℝ)) ≤
              (1024 : ℝ) ^ (-(3 / 4 : ℝ)) *
                ∑ u ∈ Icc 1 (w - 1), (Tset u).card * (u : ℝ) ^ (-(3 / 4 : ℝ)) := by
            rw [show Tlt = (Icc 1 (w - 1)).biUnion Tset from rfl, sum_biUnion hpair_lt, mul_sum]
            refine sum_le_sum fun u hu ↦ ?_
            obtain ⟨hu1, huw1⟩ := mem_Icc.mp hu
            calc
              ∑ γ ∈ Tset u, (qprev w γ : ℝ) ^ (-(3 / 4 : ℝ))
                ≤ ∑ _γ ∈ Tset u, (1024 * (u : ℝ)) ^ (-(3 / 4 : ℝ)) := by
                  refine sum_le_sum fun γ hγ ↦ ?_
                  rw [hlookup_eq le_rfl hu1 (by omega) hγ]
                  have hgt := (mem_Ioc.mp (mem_filter.mp
                    ((hq_prev u hu1 huw1).1 γ hγ)).1).1
                  have hgtR : 1024 * (u : ℝ) ≤ (qLevel u γ : ℝ) := by
                    exact_mod_cast hgt.le
                  exact Real.rpow_le_rpow_of_nonpos (by positivity) hgtR (by norm_num)
              _ = (1024 : ℝ) ^ (-(3 / 4 : ℝ)) * ((Tset u).card * (u : ℝ) ^ (-(3 / 4 : ℝ))) := by
                  rw [sum_const, nsmul_eq_mul,
                    Real.mul_rpow (by norm_num) (Nat.cast_nonneg u)]; ring
          have hexp_arg : ∑ γ ∈ Tlt, (qprev w γ : ℝ) ^ (-(3 / 4 : ℝ)) ≤ Real.log 2 := by
            calc
              ∑ γ ∈ Tlt, (qprev w γ : ℝ) ^ (-(3 / 4 : ℝ))
                ≤ (1024 : ℝ) ^ (-(3 / 4 : ℝ)) * 70 :=
                  hsum_lt.trans (mul_le_mul_of_nonneg_left hS_prev (by positivity))
              _ = 70 * (1024 : ℝ) ^ (-(3 / 4 : ℝ)) := mul_comm _ _
              _ ≤ Real.log 2 := calibration_one
          calc
            ∏ γ ∈ Tlt, (1 + (qprev w γ : ℝ) ^ (-(3 / 4 : ℝ)))
              ≤ Real.exp (Real.log 2) := hexp1.trans (Real.exp_le_exp.mpr hexp_arg)
            _ = 2 := Real.exp_log (by norm_num)
        rw [hS_rewrite]
        calc
          ∑ p ∈ univ.image dec, wtPair p
            ≤ 35 * 2 := hbox.trans (mul_le_mul (sum_W₀_rpow_le Fw) hprod_le2
                (prod_nonneg fun _ _ ↦ by positivity) (by norm_num))
          _ = 70 := by norm_num
      -- Step (3): prime availability |Tset w| ≤ |(primesWindow w) \ Used_w|
      let avail : Finset ℕ := primesWindow w \ (Tlt.image (qprev w))
      have hcard_avail : (Tset w).card ≤ avail.card := by
        have htot_R : ((Tlt.card + (Tset w).card : ℕ) : ℝ) ≤ 70 * (w : ℝ) ^ (3 / 4 : ℝ) := by
          have hpair_lt : (Icc 1 (w - 1) : Set ℕ).PairwiseDisjoint Tset :=
            fun u₁ h1 u₂ h2 hne ↦ by
              rcases lt_trichotomy u₁ u₂ with h | h | h
              · exact hdisj_w u₁ u₂ (mem_Icc.mp h1).1 h (by have := (mem_Icc.mp h2).2; omega)
              · exact (hne h).elim
              · exact (hdisj_w u₂ u₁ (mem_Icc.mp h2).1 h (by have := (mem_Icc.mp h1).2; omega)).symm
          have hsp : Icc 1 w = insert w (Icc 1 (w - 1)) := by
            ext u; simp only [mem_Icc, mem_insert]; omega
          have hnot : w ∉ Icc 1 (w - 1) := by simp; omega
          have hsum_cards : Tlt.card + (Tset w).card = ∑ u ∈ Icc 1 w, (Tset u).card := by
            rw [hsp, sum_insert hnot, show Tlt = (Icc 1 (w - 1)).biUnion Tset from rfl,
              card_biUnion hpair_lt, add_comm]
          rw [hsum_cards, Nat.cast_sum]
          calc
            ∑ u ∈ Icc 1 w, ((Tset u).card : ℝ)
              ≤ ∑ u ∈ Icc 1 w, (w : ℝ) ^ (3 / 4 : ℝ) *
                  ((Tset u).card * (u : ℝ) ^ (-(3 / 4 : ℝ))) := by
                refine sum_le_sum fun u hu ↦ ?_
                obtain ⟨hu1, huw⟩ := mem_Icc.mp hu
                have hu_pos : (0 : ℝ) < (u : ℝ) := Nat.cast_pos.mpr hu1
                have h1 : (1 : ℝ) ≤ (w : ℝ) ^ (3 / 4 : ℝ) * (u : ℝ) ^ (-(3 / 4 : ℝ)) := by
                  have hle : (w : ℝ) ^ (-(3 / 4 : ℝ)) ≤ (u : ℝ) ^ (-(3 / 4 : ℝ)) :=
                    Real.rpow_le_rpow_of_nonpos hu_pos (Nat.cast_le.mpr huw) (by norm_num)
                  calc
                    (1 : ℝ) = (w : ℝ) ^ (3 / 4 : ℝ) * (w : ℝ) ^ (-(3 / 4 : ℝ)) := by
                      rw [← Real.rpow_add (by positivity)]; simp
                    _ ≤ (w : ℝ) ^ (3 / 4 : ℝ) * (u : ℝ) ^ (-(3 / 4 : ℝ)) :=
                      mul_le_mul_of_nonneg_left hle (by positivity)
                calc
                  ((Tset u).card : ℝ) = ((Tset u).card : ℝ) * 1 := (mul_one _).symm
                  _ ≤ ((Tset u).card : ℝ) * ((w : ℝ) ^ (3 / 4 : ℝ) * (u : ℝ) ^ (-(3 / 4 : ℝ))) :=
                    mul_le_mul_of_nonneg_left h1 (Nat.cast_nonneg _)
                  _ = _ := by ring
            _ = (w : ℝ) ^ (3 / 4 : ℝ) *
                  ∑ u ∈ Icc 1 w, (Tset u).card * (u : ℝ) ^ (-(3 / 4 : ℝ)) := by rw [← mul_sum]
            _ ≤ (w : ℝ) ^ (3 / 4 : ℝ) * 70 :=
                mul_le_mul_of_nonneg_left hS_w (by positivity)
            _ = 70 * (w : ℝ) ^ (3 / 4 : ℝ) := mul_comm _ _
        have hcheb : 4 * (1024 * (w : ℝ)) / Real.log (16384 * (w : ℝ)) ≤
            ((primesWindow w).card : ℝ) := by
          have hc := card_primes_Ioc_ge (n := 1024 * w) (by omega)
          have h16 : 16 * (1024 * w) = 16384 * w := by omega
          have h1 : ((1024 * w : ℕ) : ℝ) = 1024 * (w : ℝ) := by push_cast; ring
          have h2 : (16 : ℝ) * (1024 * (w : ℝ)) = 16384 * (w : ℝ) := by ring
          rw [h16] at hc; rw [h1, h2] at hc
          exact hc
        have hlt_nat : Tlt.card + (Tset w).card < (primesWindow w).card := by
          exact_mod_cast (lt_of_le_of_lt htot_R (lt_of_lt_of_le (calibration_two hw) hcheb))
        have hused_le : (Tlt.image (qprev w)).card ≤ Tlt.card := card_image_le
        have hsdiff_ge : (primesWindow w).card - (Tlt.image (qprev w)).card ≤ avail.card :=
          le_card_sdiff _ _
        omega
      have hspec_w := tagLevel_eq_pos hw hcard_avail
      refine ⟨hS_w, hdisj_w, fun u hu1 huw ↦ ?_⟩
      rcases lt_or_eq_of_le huw with hlt | rfl
      · exact hq_prev u hu1 (by omega)
      · refine ⟨fun τ hτ ↦ (mem_sdiff.mp (hspec_w.1 τ hτ)).1, hspec_w.2,
          fun v hv1 hvw γ hγ τ hτ heq ↦ ?_⟩
        have hnot := (mem_sdiff.mp (hspec_w.1 τ hτ)).2
        have hγ_lt : γ ∈ Tlt := mem_biUnion.mpr ⟨v, mem_Icc.mpr ⟨hv1, by omega⟩, hγ⟩
        have hqeq : qprev u γ = qLevel v γ := hlookup_eq le_rfl hv1 hvw hγ
        exact hnot (mem_image.mpr ⟨γ, hγ_lt, hqeq.trans heq.symm⟩)

private def ValidTag (τ : ℕ) : Prop := ∃ w : ℕ, 1 ≤ w ∧ τ ∈ Tset w

private lemma validTag_unique {τ w₁ w₂ : ℕ} (h1 : 1 ≤ w₁) (hm1 : τ ∈ Tset w₁)
    (h2 : 1 ≤ w₂) (hm2 : τ ∈ Tset w₂) : w₁ = w₂ := by
  rcases lt_trichotomy w₁ w₂ with hlt | heq | hgt
  · exact (disjoint_left.mp ((tagLevel_invariant w₂).2.1 w₁ w₂ h1 hlt le_rfl) hm1 hm2).elim
  · exact heq
  · exact (disjoint_left.mp ((tagLevel_invariant w₁).2.1 w₂ w₁ h2 hgt le_rfl) hm2 hm1).elim

private noncomputable def tagWt (τ : ℕ) : ℕ :=
  open scoped Classical in
  if h : ValidTag τ then Classical.choose h else 0

private lemma tagWt_eq {τ w : ℕ} (hw : 1 ≤ w) (hm : τ ∈ Tset w) : tagWt τ = w := by
  have hex : ValidTag τ := ⟨w, hw, hm⟩
  simp only [tagWt, dif_pos hex]
  obtain ⟨hw', hm'⟩ := Classical.choose_spec hex
  exact validTag_unique hw' hm' hw hm

private noncomputable def tagPrime (τ : ℕ) : ℕ := qLevel (tagWt τ) τ

private lemma tagPrime_spec {τ : ℕ} (hτ : ValidTag τ) :
    1 ≤ tagWt τ ∧ (tagPrime τ).Prime ∧
    1024 * tagWt τ < tagPrime τ ∧ tagPrime τ ≤ 16384 * tagWt τ := by
  obtain ⟨w, hw, hm⟩ := hτ
  have hweq := tagWt_eq hw hm
  have hwin := ((tagLevel_invariant w).2.2 w hw le_rfl).1 τ hm
  obtain ⟨hI, hpr⟩ := mem_filter.mp hwin
  obtain ⟨hlo, hhi⟩ := mem_Ioc.mp hI
  simp only [tagPrime, hweq]
  exact ⟨hw, hpr, hlo, hhi⟩

private lemma tagPrime_inj {τ₁ τ₂ : ℕ} (h1 : ValidTag τ₁) (h2 : ValidTag τ₂)
    (heq : tagPrime τ₁ = tagPrime τ₂) : τ₁ = τ₂ := by
  obtain ⟨w₁, hw₁, hm₁⟩ := h1
  obtain ⟨w₂, hw₂, hm₂⟩ := h2
  simp only [tagPrime, tagWt_eq hw₁ hm₁, tagWt_eq hw₂ hm₂] at heq
  rcases lt_trichotomy w₁ w₂ with hlt | rfl | hgt
  · exact (((tagLevel_invariant w₂).2.2 w₂ hw₂ le_rfl).2.2 w₁ hw₁ hlt τ₁ hm₁ τ₂ hm₂ heq.symm).elim
  · exact ((tagLevel_invariant w₁).2.2 w₁ hw₁ le_rfl).2.1 (mem_coe.mpr hm₁) (mem_coe.mpr hm₂) heq
  · exact (((tagLevel_invariant w₁).2.2 w₁ hw₁ le_rfl).2.2 w₂ hw₂ hgt τ₂ hm₂ τ₁ hm₁ heq).elim

private lemma validTag_base (i : I₀) :
    ValidTag (mkBaseTag i) ∧ tagWt (mkBaseTag i) = W₀ i := by
  set w := W₀ i
  have hw : 1 ≤ w := W₀_pos i
  have hpos : ∀ γ ∈ (Icc 1 (w - 1)).biUnion (fun u ↦ if u < w then Tset u else ∅),
      1 ≤ lookupPrime w (fun u _ ↦ tagLevel u) γ := by
    intro γ hγ
    obtain ⟨u, hu, hγu⟩ := mem_biUnion.mp hγ
    obtain ⟨hu1, huw1⟩ := mem_Icc.mp hu
    have hult : u < w := by omega
    rw [if_pos hult] at hγu
    have hex : ∃ u' : Fin w, 1 ≤ u'.1 ∧ γ ∈ (tagLevel u'.1).1 := ⟨⟨u, hult⟩, hu1, hγu⟩
    simp only [lookupPrime, dif_pos hex]
    set u' := Classical.choose hex
    obtain ⟨hu'1, hγ'⟩ : 1 ≤ u'.1 ∧ γ ∈ Tset u'.1 := Classical.choose_spec hex
    exact (mem_filter.mp (((tagLevel_invariant w).2.2 u' hu'1 (by omega)).1 γ hγ')).2.one_le
  have hmem : mkBaseTag i ∈ Tset w := by
    rw [Tset_eq hw, mem_buildTagSet hw hpos]
    exact Or.inl ⟨i, rfl, rfl⟩
  exact ⟨⟨w, hw, hmem⟩, tagWt_eq hw hmem⟩

private lemma validTag_step (i : I₀) {S : Finset ℕ} (hSne : S.Nonempty)
    (hSval : ∀ γ ∈ S, ValidTag γ) :
    let w := W₀ i * ∏ γ ∈ S, tagPrime γ
    ValidTag (mkStepTag i S) ∧ tagWt (mkStepTag i S) = w := by
  set d : ℕ := ∏ γ ∈ S, tagPrime γ
  set w : ℕ := W₀ i * d
  have hd_pos : 1 ≤ d := Nat.one_le_iff_ne_zero.mpr
    (prod_ne_zero_iff.mpr fun γ hγ ↦ (tagPrime_spec (hSval γ hγ)).2.1.ne_zero)
  have hw : 1 ≤ w := Nat.mul_pos (W₀_pos i) hd_pos
  have hpos : ∀ γ ∈ (Icc 1 (w - 1)).biUnion (fun u ↦ if u < w then Tset u else ∅),
      1 ≤ lookupPrime w (fun u _ ↦ tagLevel u) γ := by
    intro γ hγ
    obtain ⟨u, hu, hγu⟩ := mem_biUnion.mp hγ
    obtain ⟨hu1, huw1⟩ := mem_Icc.mp hu
    have hult : u < w := by omega
    rw [if_pos hult] at hγu
    have hex : ∃ u' : Fin w, 1 ≤ u'.1 ∧ γ ∈ (tagLevel u'.1).1 := ⟨⟨u, hult⟩, hu1, hγu⟩
    simp only [lookupPrime, dif_pos hex]
    set u' := Classical.choose hex
    obtain ⟨hu'1, hγ'⟩ : 1 ≤ u'.1 ∧ γ ∈ Tset u'.1 := Classical.choose_spec hex
    exact (mem_filter.mp (((tagLevel_invariant w).2.2 u' hu'1 (by omega)).1 γ hγ')).2.one_le
  have hγ_lt {γ : ℕ} (hγ : γ ∈ S) : tagWt γ < w := by
    have hsp := tagPrime_spec (hSval γ hγ)
    have hle_d : tagPrime γ ≤ d := Nat.le_of_dvd hd_pos (dvd_prod_of_mem _ hγ)
    have hd_w : d ≤ w := Nat.le_mul_of_pos_left d (W₀_pos i)
    omega
  have hSsub : S ⊆ (Icc 1 (w - 1)).biUnion (fun u ↦ if u < w then Tset u else ∅) := by
    intro γ hγ
    obtain ⟨u, hu, hγu⟩ := hSval γ hγ
    have hu_eq : tagWt γ = u := tagWt_eq hu hγu
    have hult : u < w := hu_eq ▸ hγ_lt hγ
    exact mem_biUnion.mpr ⟨u, mem_Icc.mpr ⟨hu, by omega⟩, by rwa [if_pos hult]⟩
  have hprod_eq : ∏ γ ∈ S, lookupPrime w (fun u _ ↦ tagLevel u) γ = d := by
    refine prod_congr rfl fun γ hγ ↦ ?_
    obtain ⟨u, hu, hγu⟩ := hSval γ hγ
    have hu_eq : tagWt γ = u := tagWt_eq hu hγu
    have hult : u < w := hu_eq ▸ hγ_lt hγ
    have hex : ∃ u' : Fin w, 1 ≤ u'.1 ∧ γ ∈ (tagLevel u'.1).1 := ⟨⟨u, hult⟩, hu, hγu⟩
    simp only [lookupPrime, dif_pos hex, tagPrime, hu_eq]
    set u' := Classical.choose hex
    obtain ⟨hu'1, hγ'⟩ : 1 ≤ u'.1 ∧ γ ∈ Tset u'.1 := Classical.choose_spec hex
    have heq_u : u'.1 = u := validTag_unique hu'1 hγ' hu hγu
    change qLevel u'.1 γ = qLevel u γ
    rw [heq_u]
  have hmem : mkStepTag i S ∈ Tset w := by
    rw [Tset_eq hw, mem_buildTagSet hw hpos]
    exact Or.inr ⟨i, S, hSsub, hSne, by rw [hprod_eq], rfl⟩
  exact ⟨⟨w, hw, hmem⟩, tagWt_eq hw hmem⟩

private lemma prod_distinct_primes_dvd {S : Finset ℕ} {f : ℕ → ℕ} {m : ℕ}
    (hpr : ∀ τ ∈ S, (f τ).Prime) (hinj : Set.InjOn f (S : Set ℕ))
    (hdvd : ∀ τ ∈ S, f τ ∣ m) : (∏ τ ∈ S, f τ) ∣ m := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | @insert a s has ih =>
    rw [prod_insert has]
    have ha_pr := hpr a (mem_insert_self a s)
    have hs_pr : ∀ τ ∈ s, (f τ).Prime := fun τ hτ ↦ hpr τ (mem_insert_of_mem hτ)
    have hcop : Nat.Coprime (f a) (∏ τ ∈ s, f τ) :=
      nat_coprime_prod_right fun τ hτ ↦ (ha_pr.coprime_iff_not_dvd).mpr fun hd ↦ by
        have heq := ((hs_pr τ hτ).dvd_iff_eq ha_pr.ne_one).mp hd
        have := hinj (mem_coe.mpr (mem_insert_self a s))
          (mem_coe.mpr (mem_insert_of_mem hτ)) heq.symm
        exact has (this ▸ hτ)
    exact hcop.mul_dvd_of_dvd_of_dvd (hdvd a (mem_insert_self a s))
      (ih hs_pr (hinj.mono (coe_subset.mpr (subset_insert a s)))
        fun τ hτ ↦ hdvd τ (mem_insert_of_mem hτ))

/-- **Theorem 4.3 (One-step prime-tag synthesis on squarefree primitive families)**. -/
private lemma prime_tag_synthesis (M : I₀ → Set ℕ)
    (hM_sqf : ∀ i : I₀, ∀ m ∈ M i, 1 ≤ m ∧ Squarefree m)
    (hM_prim : ∀ i : I₀, ∀ m₁ ∈ M i, ∀ m₂ ∈ M i, m₁ ≠ m₂ → ¬ m₁ ∣ m₂) :
    ∃ Φ : (Σ i : I₀, M i) → ℕ,
      (∀ x : Σ i : I₀, M i, 2 ≤ Φ x ∧ Φ x ≤ 16384 * W₀ x.1 * (x.2 : ℕ)) ∧
      ∀ x y : Σ i : I₀, M i, Φ x ∣ Φ y → x = y := by
  classical
  let Sm (m : ℕ) : Finset ℕ :=
    m.primeFactors.biUnion fun p ↦
      if h : ∃ τ : ℕ, ValidTag τ ∧ tagPrime τ = p then {Classical.choose h} else ∅
  have hmem_Sm {m : ℕ} (hm0 : m ≠ 0) (τ : ℕ) :
      τ ∈ Sm m ↔ ValidTag τ ∧ tagPrime τ ∣ m := by
    simp only [Sm, mem_biUnion]
    constructor
    · rintro ⟨p, hpf, hmem⟩
      by_cases h : ∃ τ' : ℕ, ValidTag τ' ∧ tagPrime τ' = p
      · rw [dif_pos h, mem_singleton] at hmem
        obtain ⟨hv, hpeq⟩ := Classical.choose_spec h
        subst hmem
        exact ⟨hv, hpeq.symm ▸ (Nat.mem_primeFactors.mp hpf).2.1⟩
      · rw [dif_neg h] at hmem; simp at hmem
    · rintro ⟨hv, hdvd⟩
      have hpr := (tagPrime_spec hv).2.1
      have hex : ∃ τ' : ℕ, ValidTag τ' ∧ tagPrime τ' = tagPrime τ := ⟨τ, hv, rfl⟩
      refine ⟨tagPrime τ, Nat.mem_primeFactors.mpr ⟨hpr, hdvd, hm0⟩, ?_⟩
      rw [dif_pos hex, mem_singleton]
      obtain ⟨hv', heq⟩ := Classical.choose_spec hex
      exact tagPrime_inj hv hv' heq.symm
  let Dm (m : ℕ) : ℕ := ∏ τ ∈ Sm m, tagPrime τ
  have hDm_dvd {m : ℕ} (hm : 1 ≤ m) : Dm m ∣ m ∧ 1 ≤ Dm m := by
    have hm0 : m ≠ 0 := by omega
    refine ⟨prod_distinct_primes_dvd
      (fun τ hτ ↦ (tagPrime_spec ((hmem_Sm hm0 τ).mp hτ).1).2.1)
      (fun τ₁ h1 τ₂ h2 heq ↦ tagPrime_inj ((hmem_Sm hm0 τ₁).mp (mem_coe.mp h1)).1
        ((hmem_Sm hm0 τ₂).mp (mem_coe.mp h2)).1 heq)
      (fun τ hτ ↦ ((hmem_Sm hm0 τ).mp hτ).2),
      Nat.one_le_iff_ne_zero.mpr (prod_ne_zero_iff.mpr fun τ hτ ↦
        (tagPrime_spec ((hmem_Sm hm0 τ).mp hτ).1).2.1.ne_zero)⟩
  have hm1_free {m : ℕ} (hm : 1 ≤ m) (hsq : Squarefree m) {σ : ℕ} (hσ : ValidTag σ) :
      ¬ tagPrime σ ∣ m / Dm m := by
    intro hdvd
    have hD := (hDm_dvd hm).1
    have hmul : Dm m * (m / Dm m) = m := Nat.mul_div_cancel' hD
    have hσm : tagPrime σ ∣ m := hmul ▸ dvd_mul_of_dvd_right hdvd (Dm m)
    have hσS : σ ∈ Sm m := (hmem_Sm (by omega) σ).mpr ⟨hσ, hσm⟩
    have hσD : tagPrime σ ∣ Dm m := dvd_prod_of_mem _ hσS
    have hsq_dvd : tagPrime σ * tagPrime σ ∣ m := hmul ▸ mul_dvd_mul hσD hdvd
    exact (tagPrime_spec hσ).2.1.not_isUnit (hsq (tagPrime σ) hsq_dvd)
  let τFn (i : I₀) (m : ℕ) : ℕ :=
    if (Sm m).Nonempty then mkStepTag i (Sm m) else mkBaseTag i
  have hτFn_spec (i : I₀) {m : ℕ} (hm : 1 ≤ m) :
      ValidTag (τFn i m) ∧ tagWt (τFn i m) = W₀ i * Dm m := by
    by_cases hne : (Sm m).Nonempty
    · simp only [τFn, if_pos hne]
      exact validTag_step i hne fun γ hγ ↦ ((hmem_Sm (by omega) γ).mp hγ).1
    · have hempty : Sm m = ∅ := not_nonempty_iff_eq_empty.mp hne
      simp only [τFn, if_neg hne, Dm, hempty, prod_empty, mul_one]
      exact validTag_base i
  let Φ : (Σ i : I₀, M i) → ℕ := fun x ↦
    tagPrime (τFn x.1 x.2.1) * (x.2.1 / Dm x.2.1)
  refine ⟨Φ, fun x ↦ ?_, fun x y hdvd ↦ ?_⟩
  · obtain ⟨hm1, _⟩ := hM_sqf x.1 x.2.1 x.2.2
    obtain ⟨hD_dvd, hD_pos⟩ := hDm_dvd hm1
    have hmul : Dm x.2.1 * (x.2.1 / Dm x.2.1) = x.2.1 := Nat.mul_div_cancel' hD_dvd
    have hm1_pos : 1 ≤ x.2.1 / Dm x.2.1 := by
      rcases Nat.eq_zero_or_pos (x.2.1 / Dm x.2.1) with h0 | hp
      · rw [h0, mul_zero] at hmul; omega
      · exact hp
    obtain ⟨hv, hwt⟩ := hτFn_spec x.1 hm1
    obtain ⟨hwt1, _, hlo, hhi⟩ := tagPrime_spec hv
    refine ⟨?_, ?_⟩
    · have hq2 : 2 ≤ tagPrime (τFn x.1 x.2.1) := by omega
      exact le_trans hq2 (Nat.le_mul_of_pos_right _ hm1_pos)
    · calc
        tagPrime (τFn x.1 x.2.1) * (x.2.1 / Dm x.2.1)
          ≤ (16384 * (W₀ x.1 * Dm x.2.1)) * (x.2.1 / Dm x.2.1) :=
            Nat.mul_le_mul_right _ (hwt ▸ hhi)
        _ = 16384 * W₀ x.1 * (Dm x.2.1 * (x.2.1 / Dm x.2.1)) := by ring
        _ = 16384 * W₀ x.1 * x.2.1 := by rw [hmul]
  · rcases x with ⟨i, m, hmM⟩
    rcases y with ⟨i', m', hm'M⟩
    obtain ⟨hm1, _⟩ := hM_sqf i m hmM
    obtain ⟨hm'1, hm'sq⟩ := hM_sqf i' m' hm'M
    obtain ⟨hvx, _⟩ := hτFn_spec i hm1
    obtain ⟨hvy, _⟩ := hτFn_spec i' hm'1
    have hpx := (tagPrime_spec hvx).2.1
    have hpy := (tagPrime_spec hvy).2.1
    have hpdvd : tagPrime (τFn i m) ∣ tagPrime (τFn i' m') * (m' / Dm m') :=
      (dvd_mul_right _ _).trans hdvd
    have hpeq : tagPrime (τFn i m) = tagPrime (τFn i' m') := by
      rcases hpx.dvd_mul.mp hpdvd with h1 | h2
      · exact ((hpy.dvd_iff_eq hpx.ne_one).mp h1).symm
      · exact (hm1_free hm'1 hm'sq hvx h2).elim
    have hτeq : τFn i m = τFn i' m' := tagPrime_inj hvx hvy hpeq
    have hiS : i = i' ∧ Sm m = Sm m' := by
      simp only [τFn] at hτeq
      by_cases h1 : (Sm m).Nonempty <;> by_cases h2 : (Sm m').Nonempty <;>
        simp only [h1, h2, ↓reduceIte] at hτeq
      · exact mkStepTag_inj hτeq
      · exact (mkBaseTag_ne_mkStepTag _ _ _ hτeq.symm).elim
      · exact (mkBaseTag_ne_mkStepTag _ _ _ hτeq).elim
      · exact ⟨mkBaseTag_inj hτeq,
          (not_nonempty_iff_eq_empty.mp h1).trans (not_nonempty_iff_eq_empty.mp h2).symm⟩
    rcases hiS with ⟨rfl, hSeq⟩
    have hDeq : Dm m = Dm m' := congr_arg (fun S ↦ ∏ τ ∈ S, tagPrime τ) hSeq
    have hm1_dvd : m / Dm m ∣ m' / Dm m' := by
      dsimp only [Φ] at hdvd
      rw [← hpeq] at hdvd
      exact (Nat.mul_dvd_mul_iff_left hpx.pos).mp hdvd
    have hm_dvd : m ∣ m' := by
      have h1 := Nat.mul_dvd_mul_left (Dm m) hm1_dvd
      rwa [Nat.mul_div_cancel' (hDm_dvd hm1).1, hDeq, Nat.mul_div_cancel' (hDm_dvd hm'1).1] at h1
    have hmeq : m = m' := by
      by_contra hne
      exact hM_prim i m hmM m' hm'M hne hm_dvd
    subst hmeq; rfl

/-- **Corollary 4.4 (Uniform finite theorem with `C = 16384`)**. -/
private lemma finite_meet_free_to_primitive (B : Finset ℕ) (hpos : ∀ b ∈ B, 1 ≤ b)
    (hgcd : ∀ x ∈ B, ∀ y ∈ B, ¬ x ∣ y → ¬ y ∣ x → Nat.gcd x y ∉ B) :
    ∃ φ : B → ℕ,
      (∀ b : B, 2 ≤ φ b ∧ φ b ≤ 16384 * b.1) ∧
      ∀ b₁ b₂ : B, φ b₁ ∣ φ b₂ → b₁ = b₂ := by
  obtain ⟨M, ψ, hψ_inj, hM_sqf, hM_prim, hψ_le⟩ := compress_meet_free B hpos hgcd
  obtain ⟨Φ, hΦ_bd, hΦ_prim⟩ := prime_tag_synthesis M hM_sqf hM_prim
  refine ⟨fun b ↦ Φ (ψ b), fun b ↦ ?_, fun b₁ b₂ hd ↦ hψ_inj (hΦ_prim _ _ hd)⟩
  obtain ⟨h2, hle⟩ := hΦ_bd (ψ b)
  exact ⟨h2, hle.trans (by rw [mul_assoc]; exact Nat.mul_le_mul_left 16384 (hψ_le b))⟩

end PrimeTagSynthesis

/-! ### Section 5: Finite-to-Infinite Sorting, Pigeonhole Compactness, and Main Theorems -/

section Compactness

/-- **Lemma 5.1 (Sorted finite approximations)**. -/
private lemma sorted_finite_approx {b : ℕ → ℕ} (hb : StrictMono b) (hpos : ∀ n, 0 < b n)
    (hgcd : NoNontrivialGcd b) (N : ℕ) :
    ∃ aN : Fin N → ℕ,
      StrictMono aN ∧
      (∀ k : Fin N, 2 ≤ aN k ∧ aN k ≤ 16384 * b k.1) ∧
      ∀ i j : Fin N, i ≠ j → ¬ aN i ∣ aN j := by
  classical
  let BN : Finset ℕ := (range N).image b
  have hBN_pos : ∀ x ∈ BN, 1 ≤ x := by
    intro x hx; obtain ⟨n, _, rfl⟩ := mem_image.mp hx; exact hpos n
  have hBN_gcd : ∀ x ∈ BN, ∀ y ∈ BN, ¬ x ∣ y → ¬ y ∣ x → Nat.gcd x y ∉ BN := by
    intro x hx y hy hxy hyx hg
    obtain ⟨i, _, rfl⟩ := mem_image.mp hx
    obtain ⟨j, _, rfl⟩ := mem_image.mp hy
    obtain ⟨k, _, heq⟩ := mem_image.mp hg
    exact hgcd i j k hxy hyx heq.symm
  obtain ⟨φ, hφ_bd, hφ_prim⟩ := finite_meet_free_to_primitive BN hBN_pos hBN_gcd
  have hφ_inj : Function.Injective φ := fun x y h ↦ hφ_prim x y (h ▸ dvd_rfl)
  let AN : Finset ℕ := BN.attach.image φ
  have hAN_card : AN.card = N := by
    rw [card_image_of_injective _ hφ_inj, card_attach, card_image_of_injective _ hb.injective,
      card_range]
  let aN : Fin N ↪o ℕ := AN.orderEmbOfFin hAN_card
  refine ⟨aN, aN.strictMono, fun k ↦ ?_, fun i j hne hdvd ↦ ?_⟩
  · have hmem : aN k ∈ AN := orderEmbOfFin_mem AN hAN_card k
    obtain ⟨x, _, hx_eq⟩ := mem_image.mp hmem
    refine ⟨hx_eq ▸ (hφ_bd x).1, ?_⟩
    by_contra! hgt
    let f : ℕ → ℕ := fun r ↦
      if hr : r < N then φ ⟨b r, mem_image_of_mem b (mem_range.mpr hr)⟩ else 0
    let L : Finset ℕ := (range (k.1 + 1)).image f
    have hL_inj : Set.InjOn f (range (k.1 + 1) : Set ℕ) := by
      intro r₁ hr₁ r₂ hr₂ heq
      have h1 : r₁ < N := by have := mem_range.mp (mem_coe.mp hr₁); omega
      have h2 : r₂ < N := by have := mem_range.mp (mem_coe.mp hr₂); omega
      simp only [f, dif_pos h1, dif_pos h2] at heq
      exact hb.injective (congr_arg Subtype.val (hφ_inj heq))
    have hL_card : L.card = k.1 + 1 := by rw [card_image_of_injOn hL_inj, card_range]
    let AN_le : Finset ℕ := AN.filter fun z ↦ z ≤ 16384 * b k.1
    have hL_sub : L ⊆ AN_le := by
      intro z hz
      obtain ⟨r, hr, rfl⟩ := mem_image.mp hz
      have hrk : r ≤ k.1 := Nat.le_of_lt_succ (mem_range.mp hr)
      have hrN : r < N := lt_of_le_of_lt hrk k.2
      simp only [f, dif_pos hrN]
      refine mem_filter.mpr ⟨mem_image_of_mem φ (mem_attach _ _), ?_⟩
      exact ((hφ_bd _).2).trans (Nat.mul_le_mul_left 16384 (hb.monotone hrk))
    have hAN_le_card : AN_le.card ≤ k.1 := by
      let low : Finset (Fin N) := univ.filter fun s : Fin N ↦ s < k
      have hsub : AN_le ⊆ low.image aN := by
        intro z hz
        obtain ⟨hzA, hzle⟩ := mem_filter.mp hz
        have hzr : z ∈ Set.range aN := by rw [range_orderEmbOfFin]; exact mem_coe.mpr hzA
        obtain ⟨s, rfl⟩ := hzr
        have hslt : s < k := aN.strictMono.lt_iff_lt.mp (lt_of_le_of_lt hzle hgt)
        exact mem_image.mpr ⟨s, mem_filter.mpr ⟨mem_univ s, hslt⟩, rfl⟩
      have hlow_card : low.card = k.1 := by
        have : low.card = (range k.1).card :=
          card_nbij' (fun s ↦ s.1) (fun r ↦ if hr : r < N then ⟨r, hr⟩ else k)
            (fun s hs ↦ mem_coe.mpr (mem_range.mpr (mem_filter.mp (mem_coe.mp hs)).2))
            (fun r hr ↦ by
              have hrk : r < k.1 := mem_range.mp (mem_coe.mp hr)
              have hrN : r < N := lt_trans hrk k.2
              simp only [dif_pos hrN]
              exact mem_coe.mpr (mem_filter.mpr ⟨mem_univ _, hrk⟩))
            (fun s _ ↦ by simp [s.2])
            (fun r hr ↦ by
              have hrN : r < N := lt_trans (mem_range.mp (mem_coe.mp hr)) k.2
              simp [dif_pos hrN])
        rwa [card_range] at this
      exact (card_le_card hsub).trans (card_image_le.trans hlow_card.le)
    have := hL_card ▸ card_le_card hL_sub
    omega
  · obtain ⟨x, _, hx⟩ := mem_image.mp (orderEmbOfFin_mem AN hAN_card i)
    obtain ⟨y, _, hy⟩ := mem_image.mp (orderEmbOfFin_mem AN hAN_card j)
    rw [← hx, ← hy] at hdvd
    have hxy : x = y := hφ_prim x y hdvd
    exact hne (aN.injective (by rw [← hx, ← hy, hxy]))

private lemma exists_infinite_fiber {S : Set ℕ} (hS : S.Infinite) {J : Finset ℕ}
    (g : ℕ → ℕ) (hmap : ∀ N ∈ S, g N ∈ J) :
    ∃ y ∈ J, ({N ∈ S | g N = y}).Infinite := by
  by_contra! hfin
  have hcov : S ⊆ ⋃ y ∈ (J : Set ℕ), {N ∈ S | g N = y} := fun N hN ↦
    Set.mem_iUnion₂.mpr ⟨g N, mem_coe.mpr (hmap N hN), hN, rfl⟩
  have hU_fin : (⋃ y ∈ (J : Set ℕ), {N ∈ S | g N = y}).Finite :=
    J.finite_toSet.biUnion fun y hy ↦ hfin y (mem_coe.mp hy)
  exact hS (hU_fin.subset hcov)

end Compactness

/-- **Uniform affirmative resolution of Erdős Problem #892 (Part ii)** with the absolute constant
`C = 16384 = 2¹⁴`: for every strictly increasing sequence `b : ℕ → ℕ` of positive integers with no
nontrivial solution to `gcd(b i, b j) = b k`, there exists a strictly increasing primitive sequence
`a : ℕ → ℕ` with `1 < a n` and `a n ≤ 16384 * b n` for all `n : ℕ`. -/
theorem erdos_892_part2_uniform :
    ∀ b : ℕ → ℕ, StrictMono b → (∀ n, 0 < b n) → NoNontrivialGcd b →
      ∃ a : ℕ → ℕ, StrictMono a ∧ (∀ n, 1 < a n) ∧ (∀ i j, i ≠ j → ¬ a i ∣ a j) ∧
        ∀ n, a n ≤ 16384 * b n := by
  intro b hb hpos hgcd
  choose aN haN_mono haN_bd haN_prim using sorted_finite_approx hb hpos hgcd
  let g (k N : ℕ) : ℕ := if h : k < N then aN N ⟨k, h⟩ else 0
  let step (k : ℕ) (Sk : {S : Set ℕ // S.Infinite}) : ℕ × {S : Set ℕ // S.Infinite} :=
    let S' : Set ℕ := Sk.1 \ Set.Iic k
    have hS' : S'.Infinite := Sk.2.sdiff (Set.finite_Iic k)
    have hmap : ∀ N ∈ S', g k N ∈ Icc 2 (16384 * b k) := by
      intro N hN
      have hkN : k < N := Nat.lt_of_not_ge hN.2
      simp only [g, dif_pos hkN]
      exact mem_Icc.mpr (haN_bd N ⟨k, hkN⟩)
    have hex := exists_infinite_fiber hS' (g k) hmap
    let y : ℕ := Classical.choose hex
    have hy := Classical.choose_spec hex
    (y, ⟨{N ∈ S' | g k N = y}, hy.2⟩)
  let seqS : ℕ → {S : Set ℕ // S.Infinite} := fun k ↦
    Nat.rec ⟨Set.univ, Set.infinite_univ⟩ (fun j Sj ↦ (step j Sj).2) k
  let a : ℕ → ℕ := fun k ↦ (step k (seqS k)).1
  have hstep_spec (k : ℕ) :
      a k ∈ Icc 2 (16384 * b k) ∧
      (seqS (k + 1)).1 ⊆ (seqS k).1 ∧
      ∀ N ∈ (seqS (k + 1)).1, ∃ hkN : k < N, aN N ⟨k, hkN⟩ = a k := by
    have hS' : ((seqS k).1 \ Set.Iic k).Infinite := (seqS k).2.sdiff (Set.finite_Iic k)
    have hmap : ∀ N ∈ (seqS k).1 \ Set.Iic k, g k N ∈ Icc 2 (16384 * b k) := by
      intro N hN
      have hkN : k < N := Nat.lt_of_not_ge hN.2
      simp only [g, dif_pos hkN]
      exact mem_Icc.mpr (haN_bd N ⟨k, hkN⟩)
    have hy := Classical.choose_spec (exists_infinite_fiber hS' (g k) hmap)
    refine ⟨hy.1, fun N hN ↦ hN.1.1, fun N hN ↦ ?_⟩
    have hkN : k < N := Nat.lt_of_not_ge hN.1.2
    refine ⟨hkN, ?_⟩
    have hgeq : g k N = a k := hN.2
    simpa only [g, dif_pos hkN] using hgeq
  have hS_mono {k m : ℕ} (hkm : k ≤ m) : (seqS m).1 ⊆ (seqS k).1 := by
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hkm
    clear hkm
    induction d with
    | zero => exact Set.Subset.rfl
    | succ r ih => exact (hstep_spec (k + r)).2.1.trans ih
  have hagrees {k m N : ℕ} (hkm : k ≤ m) (hN : N ∈ (seqS (m + 1)).1) :
      ∃ hkN : k < N, aN N ⟨k, hkN⟩ = a k :=
    (hstep_spec k).2.2 N (hS_mono (Nat.succ_le_succ hkm) hN)
  refine ⟨a, ?_, fun n ↦ ?_, fun i j hne ↦ ?_, fun n ↦ (mem_Icc.mp (hstep_spec n).1).2⟩
  · intro i j hij
    obtain ⟨N, hN⟩ := (seqS (j + 1)).2.nonempty
    obtain ⟨hiN, hai⟩ := hagrees hij.le hN
    obtain ⟨hjN, haj⟩ := hagrees le_rfl hN
    rw [← hai, ← haj]
    exact haN_mono N hij
  · have := (mem_Icc.mp (hstep_spec n).1).1; omega
  · obtain ⟨N, hN⟩ := (seqS (max i j + 1)).2.nonempty
    obtain ⟨hiN, hai⟩ := hagrees (le_max_left i j) hN
    obtain ⟨hjN, haj⟩ := hagrees (le_max_right i j) hN
    rw [← hai, ← haj]
    exact haN_prim N ⟨i, hiN⟩ ⟨j, hjN⟩ (fun h ↦ hne (congr_arg Fin.val h))

/-- **Affirmative resolution of Erdős Problem #892 (Part ii)**, matching the exact Formal
Conjectures statement (`Erdos892.erdos_892.parts.ii`, PR `#8805`, following Erdős–Sárközy–Szemerédi
1970, pp. 41–42), witnessed with the universal constant `c = 16385`. -/
theorem erdos_892.parts.ii :
    ∀ b : ℕ → ℕ, StrictMono b → (∀ n, 0 < b n) → NoGcdSolution b → HasPrimitiveBelow b := by
  intro b hb hpos hgcd
  obtain ⟨a, hmono, hgt1, hprim, hle⟩ := erdos_892_part2_uniform b hb hpos hgcd
  refine ⟨a, ⟨hmono, fun n ↦ lt_trans Nat.zero_lt_one (hgt1 n), hprim⟩, 16385, fun n ↦ ?_⟩
  have hbn : 0 < b n := hpos n
  have hle_n : a n ≤ 16384 * b n := hle n
  omega

/-- **Affirmative resolution of Erdős Problem #892 (Part ii)** (Erdős–Sárközy–Szemerédi 1970,
p. 42; Erdős 1980, p. 101; Erdős 1998). -/
theorem erdos_892_part2 : Erdos892Part2 := by
  intro b hb hpos hgcd
  obtain ⟨a, hmono, hgt1, hprim, hle⟩ := erdos_892_part2_uniform b hb hpos hgcd
  exact ⟨a, ⟨hmono, fun n ↦ lt_trans Nat.zero_lt_one (hgt1 n), hprim⟩,
    16384, by decide, hle⟩

/-- Real-constant formulation of Erdős Problem #892 (Part ii): every strictly increasing sequence
`b : ℕ → ℕ` of positive integers with no nontrivial solution to `gcd(b i, b j) = b k` admits a
primitive sequence `a : ℕ → ℕ` and a real constant `C > 0` with `(a n : ℝ) ≤ C * (b n : ℝ)` for all
`n : ℕ`. -/
theorem erdos_892_part2_real :
    ∀ b : ℕ → ℕ, StrictMono b → (∀ n, 0 < b n) → NoNontrivialGcd b →
      ∃ a : ℕ → ℕ, IsPrimitiveSeq a ∧ ∃ C : ℝ, 0 < C ∧ ∀ n, (a n : ℝ) ≤ C * (b n : ℝ) := by
  intro b hb hpos hgcd
  obtain ⟨a, hmono, hgt1, hprim, hle⟩ := erdos_892_part2_uniform b hb hpos hgcd
  refine ⟨a, ⟨hmono, fun n ↦ lt_trans Nat.zero_lt_one (hgt1 n), hprim⟩,
    16384, by norm_num, fun n ↦ ?_⟩
  exact_mod_cast hle n

/-- Equivalence between `NoNontrivialGcd` and the pairwise-distinct (quasi-primitive) formulation
for strictly increasing sequences. -/
theorem noNontrivialGcd_iff_pairwise_ne {b : ℕ → ℕ} (hb : StrictMono b) :
    NoNontrivialGcd b ↔ ∀ i j k, i ≠ j → i ≠ k → j ≠ k → Nat.gcd (b i) (b j) ≠ b k := by
  refine ⟨fun h i j k hij hik hjk heq ↦ ?_, fun h i j k h1 h2 heq ↦ ?_⟩
  · have hnd1 : ¬ b i ∣ b j := fun hd ↦ hik (hb.injective ((Nat.gcd_eq_left hd).symm.trans heq))
    have hnd2 : ¬ b j ∣ b i := fun hd ↦ hjk (hb.injective ((Nat.gcd_eq_right hd).symm.trans heq))
    exact h i j k hnd1 hnd2 heq
  · have hij : i ≠ j := fun e ↦ h1 (e ▸ dvd_rfl)
    have hik : i ≠ k := fun e ↦ h1 (e ▸ heq ▸ Nat.gcd_dvd_right _ _)
    have hjk : j ≠ k := fun e ↦ h2 (e ▸ heq ▸ Nat.gcd_dvd_left _ _)
    exact h i j k hij hik hjk heq

/-- Ordered-index equivalence `NoNontrivialGcd b ↔ ∀ k < i, ∀ j > i, gcd(b i, b j) ≠ b k` for
strictly increasing positive sequences. -/
theorem noNontrivialGcd_iff_ordered {b : ℕ → ℕ} (hb : StrictMono b) (hpos : ∀ n, 0 < b n) :
    NoNontrivialGcd b ↔ ∀ k i j, k < i → i < j → Nat.gcd (b i) (b j) ≠ b k := by
  rw [noNontrivialGcd_iff_pairwise_ne hb]
  refine ⟨fun h k i j hki hij ↦ h i j k (Nat.ne_of_lt hij) (Nat.ne_of_gt hki)
    (Nat.ne_of_gt (lt_trans hki hij)), fun h i j k hij hik hjk heq ↦ ?_⟩
  have hlt_of_ne {m : ℕ} (hmk : m ≠ k) (hd : b k ∣ b m) : k < m :=
    hb.lt_iff_lt.mp (lt_of_le_of_ne (Nat.le_of_dvd (hpos m) hd) fun e ↦ hmk (hb.injective e.symm))
  rcases lt_or_gt_of_ne hij with hlt | hgt
  · exact h k i j (hlt_of_ne hik (heq ▸ Nat.gcd_dvd_left _ _)) hlt heq
  · exact h k j i (hlt_of_ne hjk (heq ▸ Nat.gcd_dvd_right _ _)) hgt (Nat.gcd_comm (b j) (b i) ▸ heq)

/-- Pairwise-distinct (quasi-primitive) formulation of Erdős Problem #892 (Part ii): every strictly
increasing sequence `b : ℕ → ℕ` of positive integers with `gcd(b i, b j) ≠ b r` for all pairwise
distinct `i, j, r` satisfies `HasPrimitiveBelow b` with the uniform bound `a n ≤ 16384 * b n`. -/
theorem erdos_892_part2_quasi_primitive :
    ∀ b : ℕ → ℕ, StrictMono b → (∀ n, 0 < b n) →
      (∀ i j r, i ≠ j → i ≠ r → j ≠ r → Nat.gcd (b i) (b j) ≠ b r) →
      ∃ a : ℕ → ℕ, IsPrimitiveSeq a ∧ (∀ n, 1 < a n) ∧ ∀ n, a n ≤ 16384 * b n := by
  intro b hb hpos hqp
  obtain ⟨a, hmono, hgt1, hprim, hle⟩ :=
    erdos_892_part2_uniform b hb hpos ((noNontrivialGcd_iff_pairwise_ne hb).mpr hqp)
  exact ⟨a, ⟨hmono, fun n ↦ lt_trans Nat.zero_lt_one (hgt1 n), hprim⟩, hgt1, hle⟩








end Erdos892


theorem OMA.rootSolution_erdos_892 : type_of% @OMA.S_erdos_892.main := by
  intro b hb hpos hgcd
  have hgcd' : Erdos892.NoNontrivialGcd b :=
    (Erdos892.noNontrivialGcd_iff_pairwise_ne hb).mpr hgcd
  rcases Erdos892.erdos_892_part2_real b hb hpos hgcd' with
    ⟨a, ⟨ha_mono, ha_pos, ha_prim⟩, C, hCpos, hbound⟩
  exact ⟨a, ha_mono, ha_pos, ha_prim, C, hCpos, hbound⟩

-- Step proof (proverF2r for @YevhenDiachenko0): the copied root theorem applied to the squarefree sequence s.
theorem OMA.solution : OMA.R_erdos_892_R1.H2 := fun s hs hpos hgcd _ =>
  OMA.rootSolution_erdos_892 s hs hpos hgcd
