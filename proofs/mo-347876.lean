import OMAStatements.S_mo_347876

namespace OMA_mo_347876

open OMA.S_mo_347876

section Helpers

private lemma sumRange_eq_zero (n : ℕ) (h : ℕ → ℤ) (hz : ∀ k ≤ n, h k = 0) :
    sumRange n h = 0 := by
  induction n with
  | zero => exact hz 0 (le_refl 0)
  | succ n ih =>
    simp only [sumRange, ih (fun k hk => hz k (Nat.le_succ_of_le hk)), hz (n + 1) (le_refl _)]
    rfl

private lemma sumRange_single (n m : ℕ) (h : ℕ → ℤ)
    (hm : m ≤ n) (hother : ∀ k ≤ n, k ≠ m → h k = 0) :
    sumRange n h = h m := by
  induction n with
  | zero =>
    have hm0 : m = 0 := by omega
    subst hm0
    rfl
  | succ n ih =>
    simp only [sumRange]
    by_cases hmn : m = n + 1
    · subst hmn
      rw [sumRange_eq_zero n h (fun k hk => hother k (Nat.le_succ_of_le hk) (by omega))]
      ring
    · have hmle : m ≤ n := by omega
      rw [ih hmle (fun k hk hne => hother k (Nat.le_succ_of_le hk) hne),
        hother (n + 1) (le_refl _) (by omega)]
      ring

private def findMinBool (f : ℕ → Bool) : ℕ → Option ℕ
  | 0 => if f 0 then some 0 else none
  | n + 1 =>
    match findMinBool f n with
    | some m => some m
    | none => if f (n + 1) then some (n + 1) else none

private lemma findMinBool_spec (f : ℕ → Bool) (n : ℕ) :
    match findMinBool f n with
    | some m => m ≤ n ∧ f m = true ∧ ∀ k < m, f k = false
    | none => ∀ k ≤ n, f k = false := by
  induction n with
  | zero =>
    simp only [findMinBool]
    cases hf0 : f 0
    · intro k hk
      have hk0 : k = 0 := by omega
      subst hk0
      exact hf0
    · exact ⟨le_refl 0, hf0, fun k hk => by omega⟩
  | succ n ih =>
    simp only [findMinBool]
    cases hrec : findMinBool f n with
    | some m =>
      rw [hrec] at ih
      exact ⟨Nat.le_succ_of_le ih.1, ih.2.1, ih.2.2⟩
    | none =>
      rw [hrec] at ih
      cases hf : f (n + 1)
      · intro k hk
        by_cases hkn : k ≤ n
        · exact ih k hkn
        · have hkeq : k = n + 1 := by omega
          subst hkeq
          exact hf
      · refine ⟨le_refl (n + 1), hf, ?_⟩
        intro k hk
        exact ih k (by omega)

private lemma exists_min_bool (f : ℕ → Bool) (n : ℕ) (hex : ∃ k ≤ n, f k = true) :
    ∃ m ≤ n, f m = true ∧ ∀ k < m, f k = false := by
  have hspec := findMinBool_spec f n
  cases hres : findMinBool f n with
  | some m =>
    rw [hres] at hspec
    exact ⟨m, hspec⟩
  | none =>
    rw [hres] at hspec
    rcases hex with ⟨k, hk, hfk⟩
    have hfalse := hspec k hk
    rw [hfk] at hfalse
    cases hfalse

private def rowHasNonzero {d : ℕ} (f : HomogPoly d) (i : ℕ) : ℕ → Bool
  | 0 => decide (f.coeff i 0 ≠ 0)
  | n + 1 => rowHasNonzero f i n || decide (f.coeff i (n + 1) ≠ 0)

private lemma rowHasNonzero_eq_true {d : ℕ} (f : HomogPoly d) (i n : ℕ) :
    rowHasNonzero f i n = true ↔ ∃ j ≤ n, f.coeff i j ≠ 0 := by
  induction n with
  | zero =>
    simp only [rowHasNonzero, decide_eq_true_eq]
    constructor
    · intro h; exact ⟨0, le_refl 0, h⟩
    · rintro ⟨j, hj, hne⟩
      have hj0 : j = 0 := by omega
      subst hj0
      exact hne
  | succ n ih =>
    simp only [rowHasNonzero, Bool.or_eq_true, decide_eq_true_eq, ih]
    constructor
    · rintro (⟨j, hj, hne⟩ | hne)
      · exact ⟨j, Nat.le_succ_of_le hj, hne⟩
      · exact ⟨n + 1, le_refl _, hne⟩
    · rintro ⟨j, hj, hne⟩
      by_cases hjn : j ≤ n
      · left; exact ⟨j, hjn, hne⟩
      · right
        have hjeq : j = n + 1 := by omega
        subst hjeq
        exact hne

private lemma flagVal_le_deg {d : ℕ} {f : HomogPoly d} {v : ℕ × ℕ}
    (hv : IsFlagVal f v) : v.1 + v.2 ≤ d := by
  by_cases h : d < v.1 + v.2
  · exfalso
    exact hv.2.2 (f.support v.1 v.2 h)
  · omega

private lemma flagVal_unique {d : ℕ} {f : HomogPoly d} {v w : ℕ × ℕ}
    (hv : IsFlagVal f v) (hw : IsFlagVal f w) : w = v := by
  have h1 : w.1 = v.1 := by
    by_cases hlt : w.1 < v.1
    · exfalso; exact hw.2.2 (hv.1 w.1 w.2 hlt)
    · by_cases hgt : v.1 < w.1
      · exfalso; exact hv.2.2 (hw.1 v.1 v.2 hgt)
      · omega
  have h2 : w.2 = v.2 := by
    by_cases hlt : w.2 < v.2
    · exfalso
      have h0 := hv.2.1 w.2 hlt
      rw [← h1] at h0
      exact hw.2.2 h0
    · by_cases hgt : v.2 < w.2
      · exfalso
        have h0 := hw.2.1 v.2 hgt
        rw [h1] at h0
        exact hv.2.2 h0
      · omega
  cases v; cases w
  simp only at h1 h2
  rw [h1, h2]

private lemma flagVal_monom (d a b : ℕ) (h : a + b ≤ d) :
    IsFlagVal (polyMonom d a b) (a, b) := by
  refine ⟨?_, ?_, ?_⟩
  · intro i j hi
    simp only [polyMonom]
    split
    · omega
    · rfl
  · intro j hj
    simp only [polyMonom]
    split
    · omega
    · rfl
  · simp only [polyMonom, true_and, h, ite_true]
    decide

end Helpers

theorem prove_part1 : Part1 := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · -- Existence, degree bound, and uniqueness of flag valuation
    intro d f ⟨i₀, j₀, hne₀⟩
    have hi₀ : i₀ ≤ d := by
      by_cases h : d < i₀ + j₀
      · exfalso; exact hne₀ (f.support i₀ j₀ h)
      · omega
    have hj₀ : j₀ ≤ d := by
      by_cases h : d < i₀ + j₀
      · exfalso; exact hne₀ (f.support i₀ j₀ h)
      · omega
    have hexRow : ∃ i ≤ d, rowHasNonzero f i d = true :=
      ⟨i₀, hi₀, (rowHasNonzero_eq_true f i₀ d).mpr ⟨j₀, hj₀, hne₀⟩⟩
    rcases exists_min_bool (fun i => rowHasNonzero f i d) d hexRow with ⟨a, _, ha_true, ha_min⟩
    have hexCol : ∃ j ≤ d, decide (f.coeff a j ≠ 0) = true := by
      rcases (rowHasNonzero_eq_true f a d).mp ha_true with ⟨j, hj, hne⟩
      exact ⟨j, hj, decide_eq_true hne⟩
    rcases exists_min_bool (fun j => decide (f.coeff a j ≠ 0)) d hexCol with ⟨b, _, hb_true, hb_min⟩
    have hfv : IsFlagVal f (a, b) := by
      refine ⟨?_, ?_, ?_⟩
      · intro i j hi
        by_cases hjle : j ≤ d
        · have hfalse := ha_min i hi
          by_cases hne : f.coeff i j = 0
          · exact hne
          · exfalso
            have htrue : rowHasNonzero f i d = true :=
              (rowHasNonzero_eq_true f i d).mpr ⟨j, hjle, hne⟩
            rw [htrue] at hfalse
            cases hfalse
        · exact f.support i j (by omega)
      · intro j hj
        have hfalse := hb_min j hj
        simp only [decide_eq_false_iff_not, not_not] at hfalse
        exact hfalse
      · exact of_decide_eq_true hb_true
    exact ⟨(a, b), hfv, flagVal_le_deg hfv, fun w hw => flagVal_unique hfv hw⟩
  · -- Equivalence with lexicographically smallest exponent pair
    intro d f v
    constructor
    · intro hv
      refine ⟨hv.2.2, ?_⟩
      intro i j hne
      by_cases hlt : v.1 < i
      · left; exact hlt
      · by_cases hgt : i < v.1
        · exfalso; exact hne (hv.1 i j hgt)
        · right
          have heq : v.1 = i := by omega
          refine ⟨heq, ?_⟩
          by_cases hjlt : j < v.2
          · exfalso
            rw [← heq] at hne
            exact hne (hv.2.1 j hjlt)
          · omega
    · rintro ⟨hne, hmin⟩
      refine ⟨?_, ?_, hne⟩
      · intro i j hi
        by_cases h : f.coeff i j = 0
        · exact h
        · exfalso
          rcases hmin i j h with h1 | ⟨h1, _⟩ <;> omega
      · intro j hj
        by_cases h : f.coeff v.1 j = 0
        · exact h
        · exfalso
          rcases hmin v.1 j h with h1 | ⟨_, h2⟩ <;> omega
  · -- Product additivity: ν(f * g) = ν(f) + ν(g)
    intro d₁ d₂ f g v₁ v₂ hf hg
    refine ⟨?_, ?_, ?_⟩
    · intro i j hi
      simp only [polyMul]
      apply sumRange_eq_zero i
      intro p hp
      apply sumRange_eq_zero j
      intro q hq
      by_cases hp1 : p < v₁.1
      · rw [hf.1 p q hp1]; ring
      · have hq1 : i - p < v₂.1 := by omega
        rw [hg.1 (i - p) (j - q) hq1]; ring
    · intro j hj
      simp only [polyMul]
      apply sumRange_eq_zero (v₁.1 + v₂.1)
      intro p hp
      apply sumRange_eq_zero j
      intro q hq
      by_cases hp1 : p < v₁.1
      · rw [hf.1 p q hp1]; ring
      · by_cases hp2 : v₁.1 < p
        · have hsub : v₁.1 + v₂.1 - p < v₂.1 := by omega
          rw [hg.1 (v₁.1 + v₂.1 - p) (j - q) hsub]; ring
        · have hpeq : p = v₁.1 := by omega
          subst hpeq
          have hsub : v₁.1 + v₂.1 - v₁.1 = v₂.1 := by omega
          rw [hsub]
          by_cases hq1 : q < v₁.2
          · rw [hf.2.1 q hq1]; ring
          · have hq2 : j - q < v₂.2 := by omega
            rw [hg.2.1 (j - q) hq2]; ring
    · simp only [polyMul]
      have houter :
          sumRange (v₁.1 + v₂.1)
            (fun p => sumRange (v₁.2 + v₂.2)
              (fun q => f.coeff p q * g.coeff (v₁.1 + v₂.1 - p) (v₁.2 + v₂.2 - q))) =
          sumRange (v₁.2 + v₂.2)
            (fun q => f.coeff v₁.1 q * g.coeff (v₁.1 + v₂.1 - v₁.1) (v₁.2 + v₂.2 - q)) := by
        apply sumRange_single (v₁.1 + v₂.1) v₁.1 _ (by omega)
        intro p hp hne
        apply sumRange_eq_zero (v₁.2 + v₂.2)
        intro q _
        by_cases hlt : p < v₁.1
        · rw [hf.1 p q hlt]; ring
        · have hsub : v₁.1 + v₂.1 - p < v₂.1 := by omega
          rw [hg.1 (v₁.1 + v₂.1 - p) (v₁.2 + v₂.2 - q) hsub]; ring
      rw [houter]
      have hsub1 : v₁.1 + v₂.1 - v₁.1 = v₂.1 := by omega
      have hinner :
          sumRange (v₁.2 + v₂.2)
            (fun q => f.coeff v₁.1 q * g.coeff (v₁.1 + v₂.1 - v₁.1) (v₁.2 + v₂.2 - q)) =
          f.coeff v₁.1 v₁.2 * g.coeff (v₁.1 + v₂.1 - v₁.1) (v₁.2 + v₂.2 - v₁.2) := by
        apply sumRange_single (v₁.2 + v₂.2) v₁.2 _ (by omega)
        intro q hq hne
        rw [hsub1]
        by_cases hlt : q < v₁.2
        · rw [hf.2.1 q hlt]; ring
        · have hsub2 : v₁.2 + v₂.2 - q < v₂.2 := by omega
          rw [hg.2.1 (v₁.2 + v₂.2 - q) hsub2]; ring
      rw [hinner, hsub1]
      have hsub2 : v₁.2 + v₂.2 - v₁.2 = v₂.2 := by omega
      rw [hsub2]
      exact Int.mul_ne_zero hf.2.2 hg.2.2
  · -- Ultrametric lex-min bound on sums
    intro d f g v₁ v₂ v₃ hf hg hfg
    constructor
    · have hne := hfg.2.2
      simp only [polyAdd] at hne
      by_cases hf0 : f.coeff v₃.1 v₃.2 = 0
      · right
        have hgne : g.coeff v₃.1 v₃.2 ≠ 0 := by omega
        by_cases h1 : v₂.1 < v₃.1
        · left; exact h1
        · by_cases h2 : v₃.1 < v₂.1
          · exfalso; exact hgne (hg.1 v₃.1 v₃.2 h2)
          · right
            have heq : v₂.1 = v₃.1 := by omega
            refine ⟨heq, ?_⟩
            by_cases h3 : v₃.2 < v₂.2
            · exfalso
              rw [← heq] at hgne
              exact hgne (hg.2.1 v₃.2 h3)
            · omega
      · left
        by_cases h1 : v₁.1 < v₃.1
        · left; exact h1
        · by_cases h2 : v₃.1 < v₁.1
          · exfalso; exact hf0 (hf.1 v₃.1 v₃.2 h2)
          · right
            have heq : v₁.1 = v₃.1 := by omega
            refine ⟨heq, ?_⟩
            by_cases h3 : v₃.2 < v₁.2
            · exfalso
              rw [← heq] at hf0
              exact hf0 (hf.2.1 v₃.2 h3)
            · omega
    · intro hlt
      have hfg1 : IsFlagVal (polyAdd f g) v₁ := by
        refine ⟨?_, ?_, ?_⟩
        · intro i j hi
          simp only [polyAdd]
          rw [hf.1 i j hi, hg.1 i j (by rcases hlt with h | ⟨h, _⟩ <;> omega)]
          rfl
        · intro j hj
          simp only [polyAdd]
          rw [hf.2.1 j hj]
          rcases hlt with h | ⟨h, h2⟩
          · rw [hg.1 v₁.1 j h]; rfl
          · rw [h, hg.2.1 j (by omega)]; rfl
        · simp only [polyAdd]
          have hg0 : g.coeff v₁.1 v₁.2 = 0 := by
            rcases hlt with h | ⟨h, h2⟩
            · exact hg.1 v₁.1 v₁.2 h
            · rw [h]; exact hg.2.1 v₁.2 h2
          rw [hg0, add_zero]
          exact hf.2.2
      exact flagVal_unique hfg1 hfg

theorem prove_part2 : Part2 := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · -- Degree-d slice of Γ(O(1)) is {(a, b) | a + b ≤ d}
    intro d a b
    constructor
    · rintro ⟨f, hf⟩
      exact flagVal_le_deg hf
    · intro h
      exact ⟨polyMonom d a b, flagVal_monom d a b h⟩
  · -- Generation in degree 1 by (1,0,0), (1,1,0), (1,0,1)
    intro d a b h
    exact ⟨d - a - b, a, b, by omega, rfl, rfl⟩
  · -- Rational Okounkov body Δ_ℚ(O(1)) = unit triangle
    intro k p q hk
    constructor
    · rintro ⟨m, hm, f, hf⟩
      have hle := flagVal_le_deg hf
      have hmul : m * (p + q) ≤ m * k := by
        have h1 : m * (p + q) = m * p + m * q := by ring
        omega
      exact Nat.le_of_mul_le_mul_left hmul hm
    · intro hle
      exact ⟨1, Nat.zero_lt_one, polyMonom (1 * k) (1 * p) (1 * q),
        flagVal_monom (1 * k) (1 * p) (1 * q) (by omega)⟩
  · -- Lattice-point count 2 * simplexCount d = (d + 1) * (d + 2)
    intro d
    induction d with
    | zero => rfl
    | succ d ih =>
      simp only [simplexCount]
      have h1 : 2 * (simplexCount d + (d + 2)) = 2 * simplexCount d + 2 * (d + 2) := by ring
      rw [h1, ih]
      ring
  · -- Concrete MO example: f = X^3 Y - 3 X^2 Y^2 + 4 X^2 Y Z has ν(f) = (2, 1)
    refine ⟨?_, ?_, ?_⟩
    · intro i j hi
      have h1 : i ≠ 3 := by omega
      have h2 : i ≠ 2 := by omega
      simp [moExamplePoly, polyAdd, polySmul, polyMonom, h1, h2]
    · intro j hj
      have hj0 : j = 0 := by omega
      subst hj0
      decide
    · decide

theorem prove_part3 : Part3 := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · -- {Z, Z + X, Z + Y} is a ℤ-basis of H^0(P^2, O(1))
    intro f
    refine ⟨f.coeff 0 0 - f.coeff 1 0 - f.coeff 0 1, f.coeff 1 0, f.coeff 0 1, ?_, ?_⟩
    · intro i j
      by_cases hgt : 1 < i + j
      · rw [f.support i j hgt]
        have h00 : ¬ (i = 0 ∧ j = 0) := by omega
        have h10 : ¬ (i = 1 ∧ j = 0) := by omega
        have h01 : ¬ (i = 0 ∧ j = 1) := by omega
        simp [polyAdd, polySmul, badBasis0, badBasis1, badBasis2, polyMonom, h00, h10, h01]
      · have hcases : (i = 0 ∧ j = 0) ∨ (i = 1 ∧ j = 0) ∨ (i = 0 ∧ j = 1) := by omega
        rcases hcases with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
        · simp [polyAdd, polySmul, badBasis0, badBasis1, badBasis2, polyMonom]; try ring
    · intro β₀ β₁ β₂ hβ
      have h00 := hβ 0 0
      have h10 := hβ 1 0
      have h01 := hβ 0 1
      simp [polyAdd, polySmul, badBasis0, badBasis1, badBasis2, polyMonom] at h00 h10 h01
      refine ⟨by omega, by omega, by omega⟩
  · -- ν(Z) = (0, 0)
    refine ⟨fun i _ hi => by omega, fun j hj => by omega, by decide⟩
  · -- ν(Z + X) = (0, 0)
    refine ⟨fun i _ hi => by omega, fun j hj => by omega, by decide⟩
  · -- ν(Z + Y) = (0, 0)
    refine ⟨fun i _ hi => by omega, fun j hj => by omega, by decide⟩

theorem prove_part4 : Part4 := by
  refine ⟨?_, ?_, ?_⟩
  · -- Semigroup closure of ellipticValSet
    intro k₁ k₂ v₁ v₂ ⟨hle₁, hne₁⟩ ⟨hle₂, hne₂⟩
    refine ⟨by omega, ?_⟩
    intro hk hbad
    by_cases hk1 : k₁ = 0
    · subst hk1
      have hv1 : v₁ = 0 := by omega
      subst hv1
      have h2 := hne₂ (by omega)
      omega
    · by_cases hk2 : k₂ = 0
      · subst hk2
        have hv2 : v₂ = 0 := by omega
        subst hv2
        have h1 := hne₁ (by omega)
        omega
      · have h1 := hne₁ (by omega)
        have h2 := hne₂ (by omega)
        omega
  · -- Degree 1 collapses to {1}
    intro v
    constructor
    · rintro ⟨hle, hne⟩
      have h := hne (le_refl 1)
      omega
    · rintro rfl
      exact ⟨le_refl 1, fun _ => by omega⟩
  · -- Rational Okounkov body is the entire unit interval [0, 1]
    intro q p hq
    constructor
    · rintro ⟨m, hm, hle, _⟩
      exact Nat.le_of_mul_le_mul_left hle hm
    · intro hle
      by_cases heq : p = q
      · subst heq
        refine ⟨1, Nat.zero_lt_one, ?_, ?_⟩
        · omega
        · intro _
          omega
      · refine ⟨2, by omega, ?_, ?_⟩
        · omega
        · intro _
          omega

end OMA_mo_347876

theorem OMA.solution : type_of% @OMA.S_mo_347876.main :=
  ⟨OMA_mo_347876.prove_part1, OMA_mo_347876.prove_part2,
   OMA_mo_347876.prove_part3, OMA_mo_347876.prove_part4⟩
