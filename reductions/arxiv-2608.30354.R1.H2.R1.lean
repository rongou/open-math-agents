import OMAReductions.R_arxiv_2608_30354_R1
import Mathlib.NumberTheory.Bertrand
import Mathlib.Data.ZMod.Basic
import Mathlib.Algebra.Polynomial.FieldDivision
import Mathlib.Algebra.Polynomial.Eval.Defs
import Mathlib.Tactic

/-!
# Sharp Polynomial-Coloring Exponent Cap and `k = 3` / `k ≥ 4` Split

Reduces `OMA.R_arxiv_2608_30354_R1.H2` (`k ≥ 3`, finite non-chain tree posets) by proving
unconditionally:
1. **Symmetric-difference path bound on `middleLayers n k`**: for any tree poset `P` and any
   monotone embedding `f : P ↪ middleLayers n k`, every Hasse-adjacent pair satisfies
   `|(f u).1 ∆ (f v).1| ≤ k - 1`, so any two elements `x, y : P` connected by a simple path
   of length at most `|P| - 1` satisfy `|(f x).1 ∆ (f y).1| ≤ (k - 1) * (|P| - 1)`. Whenever
   `(f x).1` and `(f y).1` lie on the same layer, `|(f x).1 \ (f y).1| ≤ M := (k - 1) * (|P| - 1) / 2`.
2. **Explicit weak `P`-rainbow polynomial coloring of `middleLayers n k`**: for a Bertrand prime
   `n + 1 < p ≤ 2 * (n + 1)`, coloring each set `A ∈ middleLayers n k` by its layer index in
   `Fin k` together with the coefficients of degree `1, …, M` of
   `Q(A) = ∏_{i ∈ A} (1 + (i + 1) X) ∈ (ZMod p)[X]` uses `k * p^M ≤ k * (4 * n)^M` colors and
   makes every weak copy of `P` rainbow (since `X^{M+1} ∣ Q(A) - Q(B)` and `X ∤ Q(A ∩ B)` force
   `Q(A \ B) = Q(B \ A)` and hence `A = B` whenever `|A \ B| = |B \ A| ≤ M`).
3. **Unconditional sharp exponent bound**: `WeakMiddleExponent P k a` therefore implies
   `2 * a ≤ (k - 1) * (Fintype.card P - 1)` (eliminating all larger `a` as vacuous; sharp for
   example for the 3-element fork `V₂` at `k = 3`, where `a = 2 = (3 - 1) * (3 - 1) / 2`).

Splits the remaining `3 ≤ k` regime with the proved exponent cap exposed into `H1` (`k = 3`,
`a ≤ Fintype.card P - 1`) and `H2` (`4 ≤ k`, `2 * a ≤ (k - 1) * (Fintype.card P - 1)`).
-/

namespace OMA.R_arxiv_2608_30354_R1_H2_R1

open OMA.S_arxiv_2608_30354
open scoped Classical

/-! ### Section 1: Symmetric-Difference Distance Bound Along Tree Paths -/

private lemma sdiff_card_le_of_subset_middleLayers {n k : ℕ}
    {A B : Finset (Fin n)} (hA : A ∈ middleLayers n k) (hB : B ∈ middleLayers n k)
    (hsub : A ⊆ B) :
    (symmDiff A B).card ≤ k - 1 := by
  obtain ⟨i, hi⟩ := (Finset.mem_filter.mp hA).2
  obtain ⟨j, hj⟩ := (Finset.mem_filter.mp hB).2
  have hsd : symmDiff A B = B \ A := by
    ext x
    simp only [Finset.mem_symmDiff, Finset.mem_sdiff]
    constructor
    · rintro (⟨hxA, hxB⟩ | ⟨hxB, hxA⟩)
      · exact absurd (hsub hxA) hxB
      · exact ⟨hxB, hxA⟩
    · rintro ⟨hxB, hxA⟩
      exact Or.inr ⟨hxB, hxA⟩
  rw [hsd, Finset.card_sdiff_of_subset hsub, hi, hj]
  omega

private lemma symmDiff_card_triangle {α : Type*} [DecidableEq α] (A B C : Finset α) :
    (symmDiff A C).card ≤ (symmDiff A B).card + (symmDiff B C).card := by
  have hsub : symmDiff A C ⊆ symmDiff A B ∪ symmDiff B C := by
    intro x hx
    simp only [Finset.mem_symmDiff, Finset.mem_union] at hx ⊢
    by_cases hxB : x ∈ B
    · rcases hx with ⟨hxA, hxC⟩ | ⟨hxC, hxA⟩
      · exact Or.inr (Or.inl ⟨hxB, hxC⟩)
      · exact Or.inl (Or.inr ⟨hxB, hxA⟩)
    · rcases hx with ⟨hxA, hxC⟩ | ⟨hxC, hxA⟩
      · exact Or.inl (Or.inl ⟨hxA, hxB⟩)
      · exact Or.inr (Or.inr ⟨hxC, hxB⟩)
  exact (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)

private lemma symmDiff_card_le_walk {P : Type} [Fintype P] [PartialOrder P] {n k : ℕ}
    (f : P ↪ ↥(middleLayers n k)) (hmono : Monotone fun x => (f x).val)
    {x y : P} (w : (hasseGraph P).Walk x y) :
    (symmDiff (f x).val (f y).val).card ≤ (k - 1) * w.length := by
  induction w with
  | nil => simp
  | @cons u v z huv rest ih =>
    have hstep : (symmDiff (f u).val (f v).val).card ≤ k - 1 := by
      rcases huv with hlt | hgt
      · exact sdiff_card_le_of_subset_middleLayers (f u).2 (f v).2 (hmono (le_of_lt hlt.lt))
      · rw [symmDiff_comm]
        exact sdiff_card_le_of_subset_middleLayers (f v).2 (f u).2 (hmono (le_of_lt hgt.lt))
    have htri := symmDiff_card_triangle (f u).val (f v).val (f z).val
    simp only [SimpleGraph.Walk.length_cons]
    calc (symmDiff (f u).val (f z).val).card
        ≤ (symmDiff (f u).val (f v).val).card + (symmDiff (f v).val (f z).val).card := htri
      _ ≤ (k - 1) + (k - 1) * rest.length := Nat.add_le_add hstep ih
      _ = (k - 1) * (rest.length + 1) := by ring

private lemma sdiff_card_le_of_same_card {P : Type} [Fintype P] [PartialOrder P] {n k : ℕ}
    (htree : (hasseGraph P).IsTree)
    (f : P ↪ ↥(middleLayers n k)) (hmono : Monotone fun x => (f x).val)
    (x y : P) (hcard : (f x).val.card = (f y).val.card) :
    ((f x).val \ (f y).val).card ≤ ((k - 1) * (Fintype.card P - 1)) / 2 := by
  obtain ⟨w⟩ := htree.connected x y
  let p := w.toPath
  have hplen : p.1.length ≤ Fintype.card P - 1 := by
    have hnodup : p.1.support.Nodup := p.2.support_nodup
    have hle : p.1.support.length ≤ Fintype.card P := List.Nodup.length_le_card hnodup
    have hlen : p.1.support.length = p.1.length + 1 := SimpleGraph.Walk.length_support p.1
    omega
  have hsd : (symmDiff (f x).val (f y).val).card ≤ (k - 1) * (Fintype.card P - 1) :=
    (symmDiff_card_le_walk f hmono p.1).trans (Nat.mul_le_mul_left (k - 1) hplen)
  have hdisj : Disjoint ((f x).val \ (f y).val) ((f y).val \ (f x).val) :=
    Finset.disjoint_left.mpr fun a ha hb => (Finset.mem_sdiff.mp ha).2 (Finset.mem_sdiff.mp hb).1
  have hsd_eq : (symmDiff (f x).val (f y).val).card =
      ((f x).val \ (f y).val).card + ((f y).val \ (f x).val).card := by
    rw [Finset.symmDiff_def, Finset.card_union_of_disjoint hdisj]
  have hsym_card : ((f x).val \ (f y).val).card = ((f y).val \ (f x).val).card := by
    have h1 := Finset.card_sdiff_add_card_inter (f x).val (f y).val
    have h2 := Finset.card_sdiff_add_card_inter (f y).val (f x).val
    rw [Finset.inter_comm] at h2
    omega
  omega

/-! ### Section 2: Polynomial Coloring Over `ZMod p` -/

private noncomputable def setPoly {n p : ℕ} (A : Finset (Fin n)) : Polynomial (ZMod p) :=
  ∏ i ∈ A, (1 + Polynomial.C ((i.val + 1 : ℕ) : ZMod p) * Polynomial.X)

private lemma setPoly_eval_zero {n p : ℕ} (A : Finset (Fin n)) :
    (setPoly (p := p) A).eval 0 = 1 := by
  unfold setPoly
  change Polynomial.evalRingHom 0 (∏ i ∈ A, (1 + Polynomial.C ((i.val + 1 : ℕ) : ZMod p) * Polynomial.X)) = 1
  rw [map_prod]
  refine Finset.prod_eq_one fun i _ => ?_
  simp

private lemma setPoly_coeff_zero {n p : ℕ} (A : Finset (Fin n)) :
    (setPoly (p := p) A).coeff 0 = 1 := by
  rw [Polynomial.coeff_zero_eq_eval_zero]
  exact setPoly_eval_zero A

private lemma setPoly_natDegree_le {n p : ℕ} (A : Finset (Fin n)) :
    (setPoly (p := p) A).natDegree ≤ A.card := by
  unfold setPoly
  calc (∏ i ∈ A, (1 + Polynomial.C ((i.val + 1 : ℕ) : ZMod p) * Polynomial.X)).natDegree
      ≤ ∑ i ∈ A, (1 + Polynomial.C ((i.val + 1 : ℕ) : ZMod p) * Polynomial.X).natDegree :=
        Polynomial.natDegree_prod_le _ _
    _ ≤ ∑ _i ∈ A, 1 := by
        refine Finset.sum_le_sum fun i _ => ?_
        calc (1 + Polynomial.C ((i.val + 1 : ℕ) : ZMod p) * Polynomial.X).natDegree
            ≤ max (1 : Polynomial (ZMod p)).natDegree
                (Polynomial.C ((i.val + 1 : ℕ) : ZMod p) * Polynomial.X).natDegree :=
              Polynomial.natDegree_add_le _ _
          _ ≤ max 0 1 := by
              apply max_le_max (by simp)
              exact (Polynomial.natDegree_C_mul_le _ _).trans Polynomial.natDegree_X_le
          _ = 1 := by decide
    _ = A.card := by simp

private lemma setPoly_union_disjoint {n p : ℕ} {A B : Finset (Fin n)} (hdisj : Disjoint A B) :
    setPoly (p := p) (A ∪ B) = setPoly (p := p) A * setPoly (p := p) B := by
  unfold setPoly
  exact Finset.prod_union hdisj

private lemma setPoly_eq_of_coeff_eq {n p M : ℕ} [Fact p.Prime] (hnp : n < p)
    {A B : Finset (Fin n)} (hcard : A.card = B.card)
    (hsdiff : (A \ B).card ≤ M)
    (hcoeff : ∀ j : Fin M, (setPoly (p := p) A).coeff (j.val + 1) =
      (setPoly (p := p) B).coeff (j.val + 1)) :
    A = B := by
  have hzero_coeff : ∀ r : ℕ, r < M + 1 → (setPoly (p := p) A - setPoly (p := p) B).coeff r = 0 := by
    intro r hr
    rw [Polynomial.coeff_sub]
    cases r with
    | zero =>
      rw [setPoly_coeff_zero, setPoly_coeff_zero, sub_self]
    | succ j =>
      have hj : j < M := by omega
      rw [hcoeff ⟨j, hj⟩, sub_self]
  have hdvd_diff : (Polynomial.X : Polynomial (ZMod p)) ^ (M + 1) ∣
      setPoly (p := p) A - setPoly (p := p) B := by
    rw [Polynomial.X_pow_dvd_iff]
    exact hzero_coeff
  have hA_eq : A ∩ B ∪ A \ B = A := by ext x; simp; tauto
  have hB_eq : A ∩ B ∪ B \ A = B := by ext x; simp; tauto
  have hA_split : setPoly (p := p) A = setPoly (p := p) (A ∩ B) * setPoly (p := p) (A \ B) := by
    rw [← setPoly_union_disjoint (Finset.disjoint_left.mpr fun x hx hy =>
      (Finset.mem_sdiff.mp hy).2 (Finset.mem_inter.mp hx).2), hA_eq]
  have hB_split : setPoly (p := p) B = setPoly (p := p) (A ∩ B) * setPoly (p := p) (B \ A) := by
    rw [← setPoly_union_disjoint (Finset.disjoint_left.mpr fun x hx hy =>
      (Finset.mem_sdiff.mp hy).2 (Finset.mem_inter.mp hx).1), hB_eq]
  rw [hA_split, hB_split, ← mul_sub] at hdvd_diff
  -- `X^(M+1)` is coprime to `setPoly (A ∩ B)` since `eval 0 (setPoly (A ∩ B)) = 1 ≠ 0`
  have hcop : IsCoprime ((Polynomial.X : Polynomial (ZMod p)) ^ (M + 1)) (setPoly (p := p) (A ∩ B)) := by
    apply IsCoprime.pow_left
    have hprime : Prime (Polynomial.X : Polynomial (ZMod p)) := Polynomial.prime_X
    refine hprime.irreducible.coprime_iff_not_dvd.mpr ?_
    intro hdvd
    obtain ⟨q, hq⟩ := hdvd
    have h0 := congrArg (Polynomial.eval 0) hq
    simp [setPoly_eval_zero] at h0
  have hdvd_sub : (Polynomial.X : Polynomial (ZMod p)) ^ (M + 1) ∣
      setPoly (p := p) (A \ B) - setPoly (p := p) (B \ A) :=
    hcop.dvd_of_dvd_mul_left hdvd_diff
  have hsdiff_BA : (B \ A).card ≤ M := by
    have h1 := Finset.card_sdiff_add_card_inter A B
    have h2 := Finset.card_sdiff_add_card_inter B A
    rw [Finset.inter_comm] at h2
    omega
  have hdeg_le : (setPoly (p := p) (A \ B) - setPoly (p := p) (B \ A)).natDegree ≤ M := by
    calc (setPoly (p := p) (A \ B) - setPoly (p := p) (B \ A)).natDegree
        ≤ max (setPoly (p := p) (A \ B)).natDegree (setPoly (p := p) (B \ A)).natDegree :=
          Polynomial.natDegree_sub_le _ _
      _ ≤ max (A \ B).card (B \ A).card :=
          max_le_max (setPoly_natDegree_le _) (setPoly_natDegree_le _)
      _ ≤ M := max_le hsdiff hsdiff_BA
  have hpoly_zero : setPoly (p := p) (A \ B) - setPoly (p := p) (B \ A) = 0 := by
    by_contra hne
    have hle := Polynomial.natDegree_le_of_dvd hdvd_sub hne
    rw [Polynomial.natDegree_X_pow] at hle
    omega
  have hpoly_eq : setPoly (p := p) (A \ B) = setPoly (p := p) (B \ A) := sub_eq_zero.mp hpoly_zero
  -- Hence `A \ B = ∅` (otherwise evaluating at `-(i+1)⁻¹` forces a root in `B \ A`, impossible)
  have hAB_empty : A \ B = ∅ := by
    by_contra hne
    obtain ⟨i, hi⟩ := Finset.nonempty_iff_ne_empty.mpr hne
    have hi_ne0 : ((i.val + 1 : ℕ) : ZMod p) ≠ 0 := by
      rw [Ne, ZMod.natCast_eq_zero_iff]
      intro hdvd
      have hpos : 0 < i.val + 1 := by omega
      have hle : p ≤ i.val + 1 := Nat.le_of_dvd hpos hdvd
      omega
    let r : ZMod p := -((i.val + 1 : ℕ) : ZMod p)⁻¹
    have hevalA : (setPoly (p := p) (A \ B)).eval r = 0 := by
      unfold setPoly
      change Polynomial.evalRingHom r (∏ i ∈ A \ B, (1 + Polynomial.C ((i.val + 1 : ℕ) : ZMod p) * Polynomial.X)) = 0
      rw [map_prod]
      apply Finset.prod_eq_zero hi
      simp only [Polynomial.coe_evalRingHom, Polynomial.eval_add, Polynomial.eval_one,
        Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X, r, mul_neg,
        mul_inv_cancel₀ hi_ne0, add_neg_cancel]
    have hevalB : (setPoly (p := p) (B \ A)).eval r = 0 := hpoly_eq ▸ hevalA
    unfold setPoly at hevalB
    change Polynomial.evalRingHom r (∏ i ∈ B \ A, (1 + Polynomial.C ((i.val + 1 : ℕ) : ZMod p) * Polynomial.X)) = 0 at hevalB
    rw [map_prod, Finset.prod_eq_zero_iff] at hevalB
    obtain ⟨j, hj, hroot⟩ := hevalB
    simp only [Polynomial.coe_evalRingHom, Polynomial.eval_add, Polynomial.eval_one, Polynomial.eval_mul,
      Polynomial.eval_C, Polynomial.eval_X, r, mul_neg] at hroot
    have hcast_eq : ((j.val + 1 : ℕ) : ZMod p) = ((i.val + 1 : ℕ) : ZMod p) := by
      have h1 : ((j.val + 1 : ℕ) : ZMod p) * ((i.val + 1 : ℕ) : ZMod p)⁻¹ = 1 := by
        linear_combination -hroot
      have h2 := congrArg (· * ((i.val + 1 : ℕ) : ZMod p)) h1
      rw [mul_assoc, inv_mul_cancel₀ hi_ne0, mul_one, one_mul] at h2
      exact h2
    have hval_eq : j.val + 1 = i.val + 1 := by
      have hmod := congrArg ZMod.val hcast_eq
      rw [ZMod.val_natCast, ZMod.val_natCast,
        Nat.mod_eq_of_lt (show j.val + 1 < p by omega),
        Nat.mod_eq_of_lt (show i.val + 1 < p by omega)] at hmod
      exact hmod
    have hij : j = i := Fin.ext (by omega)
    subst hij
    exact (Finset.mem_sdiff.mp hi).2 (Finset.mem_sdiff.mp hj).1
  have hsubAB : A ⊆ B := Finset.sdiff_eq_empty_iff_subset.mp hAB_empty
  exact Finset.eq_of_subset_of_card_le hsubAB (le_of_eq hcard.symm)

/-! ### Section 3: Unconditional Exponent Upper Bound -/

private lemma weakMiddleExponent_le_bound {P : Type} [Fintype P] [PartialOrder P] {k a : ℕ}
    (htree : (hasseGraph P).IsTree)
    (hwme : WeakMiddleExponent P k a) :
    2 * a ≤ (k - 1) * (Fintype.card P - 1) := by
  set M : ℕ := ((k - 1) * (Fintype.card P - 1)) / 2
  by_contra hgt
  have hMa : M + 1 ≤ a := by omega
  rcases hwme with ⟨d, _, N, hd, _, _, _, hbound⟩
  let C : ℝ := (k : ℝ) * (4 : ℝ) ^ M
  obtain ⟨K, hK⟩ := exists_nat_ge (C / d)
  let n : ℕ := max (max N 2) (K + 1)
  have hnN : N ≤ n := (le_max_left N 2).trans (le_max_left _ _)
  have hn2 : 2 ≤ n := (le_max_right N 2).trans (le_max_left _ _)
  have hnK : K + 1 ≤ n := le_max_right _ _
  -- Pick a Bertrand prime `n + 1 < p ≤ 2 * (n + 1)`
  obtain ⟨p, hp_prime, hlt_p, hle_p⟩ := Nat.exists_prime_lt_and_le_two_mul (n + 1) (by omega)
  have : Fact p.Prime := ⟨hp_prime⟩
  have hnp : n < p := by omega
  -- Explicit weak `P`-rainbow coloring of `middleLayers n k` with `q = k * p^M` colors
  let layerOf : ↥(middleLayers n k) → Fin k := fun A =>
    Classical.choose (Finset.mem_filter.mp A.property).2
  have hlayer_spec : ∀ A : ↥(middleLayers n k),
      A.val.card = (n - k) / 2 + (layerOf A).val + 1 := fun A =>
    Classical.choose_spec (Finset.mem_filter.mp A.property).2
  let colorTuple : ↥(middleLayers n k) → Fin k × (Fin M → ZMod p) := fun A =>
    (layerOf A, fun j => (setPoly (p := p) A.val).coeff (j.val + 1))
  let q : ℕ := Fintype.card (Fin k × (Fin M → ZMod p))
  let enc : (Fin k × (Fin M → ZMod p)) ≃ Fin q := Fintype.equivFin _
  let c : ↥(middleLayers n k) → Fin q := fun A => enc (colorTuple A)
  have hrain : IsRainbowColoring P (middleLayers n k) false c := by
    intro f hmono _ x y hceq
    have htup : colorTuple (f x) = colorTuple (f y) := enc.injective hceq
    have hlay : layerOf (f x) = layerOf (f y) := congrArg Prod.fst htup
    have hcoeff : ∀ j : Fin M,
        (setPoly (p := p) (f x).val).coeff (j.val + 1) =
          (setPoly (p := p) (f y).val).coeff (j.val + 1) :=
      congrFun (congrArg Prod.snd htup)
    have hcard_eq : (f x).val.card = (f y).val.card := by
      rw [hlayer_spec (f x), hlayer_spec (f y), hlay]
    have hsdiff_le : ((f x).val \ (f y).val).card ≤ M :=
      sdiff_card_le_of_same_card htree f hmono x y hcard_eq
    have hset_eq : (f x).val = (f y).val :=
      setPoly_eq_of_coeff_eq hnp hcard_eq hsdiff_le hcoeff
    exact f.injective (Subtype.ext hset_eq)
  have hlow : d * (n : ℝ) ^ a ≤ (q : ℝ) := (hbound n hnN).1 q c hrain
  have hq_val : q = k * p ^ M := by
    simp only [q, Fintype.card_prod, Fintype.card_fin, Fintype.card_fun, ZMod.card]
  have hp_le_4n : p ≤ 4 * n := by omega
  have hq_le : (q : ℝ) ≤ C * (n : ℝ) ^ M := by
    have hnat : q ≤ k * (4 * n) ^ M := by
      rw [hq_val]
      exact Nat.mul_le_mul_left k (Nat.pow_le_pow_left hp_le_4n M)
    have hreal : (q : ℝ) ≤ (k : ℝ) * ((4 : ℝ) * (n : ℝ)) ^ M := by exact_mod_cast hnat
    rw [mul_pow] at hreal
    calc (q : ℝ) ≤ (k : ℝ) * ((4 : ℝ) ^ M * (n : ℝ) ^ M) := hreal
      _ = C * (n : ℝ) ^ M := by ring
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
  have hn_ge1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (show 1 ≤ n by omega)
  have hpow_ge : (n : ℝ) ^ (M + 1) ≤ (n : ℝ) ^ a := pow_le_pow_right₀ hn_ge1 hMa
  have hdn_gt_C : C < d * (n : ℝ) := by
    have h1 : C / d < (n : ℝ) := by
      have hK_lt : (K : ℝ) < (n : ℝ) := by exact_mod_cast (show K < n by omega)
      linarith
    linarith [(div_lt_iff₀ hd).mp h1]
  have hpow_pos : (0 : ℝ) < (n : ℝ) ^ M := pow_pos hn_pos M
  have hstrict : C * (n : ℝ) ^ M < d * (n : ℝ) ^ a := by
    calc C * (n : ℝ) ^ M
        < (d * (n : ℝ)) * (n : ℝ) ^ M := mul_lt_mul_of_pos_right hdn_gt_C hpow_pos
      _ = d * (n : ℝ) ^ (M + 1) := by rw [pow_succ]; ring
      _ ≤ d * (n : ℝ) ^ a := mul_le_mul_of_nonneg_left hpow_ge (le_of_lt hd)
  linarith

/-! ### Section 4: Reduced Hypotheses (`k = 3` and `k ≥ 4`) and Main Reduction -/

/-- First multi-layer open regime (`k = 3`) with the sharp proved exponent bound
`a ≤ Fintype.card P - 1`. -/
def H1 : Prop :=
  ∀ (P : Type) [Fintype P] [PartialOrder P] (a : ℕ),
    3 ≤ Fintype.card P → 1 ≤ a → a ≤ Fintype.card P - 1 →
    (∃ x y : P, ¬ (x ≤ y ∨ y ≤ x)) →
    (hasseGraph P).IsTree →
    FitsInLayers P 3 →
    ¬ Nonempty (P ≃o Fin 3) →
    WeakMiddleExponent P 3 a →
    ∀ ε : ℝ, 0 < ε →
      ∃ (δ : ℝ) (N : ℕ), 0 < δ ∧ 0 < N ∧
        ∀ n ≥ N, ∀ F : Finset (Finset (Fin n)),
          ((3 : ℝ) - 1 + ε) * ((Nat.choose n (n / 2) : ℕ) : ℝ) ≤ (F.card : ℝ) →
          ∀ (q : ℕ) (c : ↥F → Fin q), IsRainbowColoring P F true c →
            δ * (n : ℝ) ^ a ≤ (q : ℝ)

/-- Higher multi-layer open regime (`k ≥ 4`) with the proved polynomial-coloring exponent bound
`2 * a ≤ (k - 1) * (Fintype.card P - 1)`. -/
def H2 : Prop :=
  ∀ (P : Type) [Fintype P] [PartialOrder P] (k a : ℕ),
    4 ≤ k → 3 ≤ Fintype.card P → 1 ≤ a → 2 * a ≤ (k - 1) * (Fintype.card P - 1) →
    (∃ x y : P, ¬ (x ≤ y ∨ y ≤ x)) →
    (hasseGraph P).IsTree →
    FitsInLayers P k →
    ¬ Nonempty (P ≃o Fin k) →
    WeakMiddleExponent P k a →
    ∀ ε : ℝ, 0 < ε →
      ∃ (δ : ℝ) (N : ℕ), 0 < δ ∧ 0 < N ∧
        ∀ n ≥ N, ∀ F : Finset (Finset (Fin n)),
          ((k : ℝ) - 1 + ε) * ((Nat.choose n (n / 2) : ℕ) : ℝ) ≤ (F.card : ℝ) →
          ∀ (q : ℕ) (c : ↥F → Fin q), IsRainbowColoring P F true c →
            δ * (n : ℝ) ^ a ≤ (q : ℝ)

theorem main : H1 → H2 → OMA.R_arxiv_2608_30354_R1.H2 := by
  intro h1 h2 P _ _ k a hk hcard ha hincomp htree hfits hnot hwme ε hε
  have hbound : 2 * a ≤ (k - 1) * (Fintype.card P - 1) :=
    weakMiddleExponent_le_bound htree hwme
  by_cases hk3 : k = 3
  · subst hk3
    exact h1 P a hcard ha (by omega) hincomp htree hfits hnot hwme ε hε
  · exact h2 P k a (by omega) hcard ha hbound hincomp htree hfits hnot hwme ε hε

end OMA.R_arxiv_2608_30354_R1_H2_R1
