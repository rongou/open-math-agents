import OMAStatements.S_mo_373083
import Mathlib

-- Credit: @bigdegenenergy
namespace OMA.R_mo_373083_R1

open Polynomial OMA.S_mo_373083
open scoped BigOperators Classical

/-- Local reciprocity of the defect in a partially solved column. -/
def H1 : Prop :=
  ∀ (P : Type) [Fintype P] [PartialOrder P] [DecidableEq P]
    [DecidableRel ((· ≤ ·) : P → P → Prop)]
    (ρ : P → ℕ) (κ : P → P → Polynomial ℤ),
    IsGradedRank ρ → IsPKernel ρ κ →
    ∀ (x y : P), x < y → ∀ g : P → Polynomial ℤ,
    (∀ z, x < z → z ≤ y → (g z).natDegree ≤ ρ y - ρ z) →
    (∀ z, x < z → z ≤ y → revPoly (ρ y - ρ z) (g z) =
      ∑ t ∈ Finset.univ.filter (fun t => z ≤ t ∧ t ≤ y), κ z t * g t) →
    let D := ∑ z ∈ Finset.univ.filter (fun z => x < z ∧ z ≤ y), κ x z * g z
    D.natDegree ≤ ρ y - ρ x ∧ revPoly (ρ y - ρ x) D = -D

/-- The weighted binomial formula for a Boolean interval. -/
def H2 : Prop :=
  ∀ (n : ℕ) (s t : Finset (Fin n)), s ≤ t → ∀ a b : Polynomial ℤ,
    (∑ z ∈ Finset.univ.filter (fun z => s ≤ z ∧ z ≤ t),
      a ^ (z.card - s.card) * b ^ (t.card - z.card)) = (a + b) ^ (t.card - s.card)

/-- The two strict-interval sums needed for the polygon calculation. -/
def H3 : Prop :=
  ∀ (m : ℕ), 3 ≤ m → ∀ (x y : PolygonFace m), x < y →
    let r := polyRank y - polyRank x
    let κ := eulerKernel (@polyRank m)
    (∑ z ∈ Finset.univ.filter (fun z => x < z ∧ z < y),
        κ x z * barInv polyRank κ z y) = -κ x y - barInv polyRank κ x y ∧
    κ x y + (∑ z ∈ Finset.univ.filter (fun z => x < z ∧ z < y), κ x z) =
      X ^ r - 1 + (if r = 3 then C ((m : ℤ) - 3) * (X ^ 2 - X) else 0)

/-- The strict-interval sums for the characteristic kernel of the uniform matroid. -/
def H4 : Prop :=
  ∀ (m : ℕ), 3 ≤ m → ∀ (x y : UniformMatroid3 m), x < y →
    let r := u3Rank y - u3Rank x
    let κ := charKernelU3 m
    (∑ z ∈ Finset.univ.filter (fun z => x < z ∧ z < y),
        κ x z * barInv u3Rank κ z y) = -κ x y - barInv u3Rank κ x y ∧
    κ x y + (∑ z ∈ Finset.univ.filter (fun z => x < z ∧ z < y), κ x z) =
      X ^ r - 1 + (if r = 3 then C (((m.choose 2 : ℕ) : ℤ) - m) * (X ^ 2 - X) else 0)

section Basic

private lemma coeff_bounded (p : Polynomial ℤ) (r : ℕ) :
    (∀ k, r < k → p.coeff k = 0) ↔ p.natDegree ≤ r :=
  ⟨fun h => natDegree_le_iff_coeff_eq_zero.mpr h,
    fun h _ hk => coeff_eq_zero_of_natDegree_lt (h.trans_lt hk)⟩

private lemma rev_coeff (r k : ℕ) (p : Polynomial ℤ) :
    (revPoly r p).coeff k = if k ≤ r then p.coeff (r - k) else 0 := by
  classical
  simp only [revPoly, finsetSum_coeff, coeff_C_mul_X_pow]
  by_cases hk : k ≤ r
  · rw [if_pos hk, Finset.sum_eq_single k]
    · simp
    · intro b _ hb
      simp [Ne.symm hb]
    · simp [Finset.mem_range, Nat.lt_succ_iff, hk]
  · rw [if_neg hk]
    apply Finset.sum_eq_zero
    intro b hb
    have hn : k ≠ b := by simp only [Finset.mem_range] at hb; omega
    simp [hn]

private lemma rev_eq_reflect {r : ℕ} {p : Polynomial ℤ} (hp : p.natDegree ≤ r) :
    revPoly r p = p.reflect r := by
  ext k
  rw [rev_coeff, coeff_reflect]
  change (if k ≤ r then p.coeff (r - k) else 0) = p.coeff (if k ≤ r then r - k else k)
  by_cases hk : k ≤ r
  · rw [if_pos hk, if_pos hk]
  · rw [if_neg hk, if_neg hk, coeff_eq_zero_of_natDegree_lt (hp.trans_lt (lt_of_not_ge hk))]

private lemma rev_one (r : ℕ) : revPoly r (1 : Polynomial ℤ) = X ^ r := by
  ext k
  rw [rev_coeff, coeff_one, coeff_X_pow]
  by_cases h : k = r
  · simp [h]
  · by_cases hk : k ≤ r
    · have : r - k ≠ 0 := by omega
      simp [h, hk, this]
    · simp [h, hk]

private lemma euler_bound (d : ℕ) : ((X - 1 : Polynomial ℤ) ^ d).natDegree ≤ d := by
  have h : (X - 1 : Polynomial ℤ).natDegree ≤ 1 := by
    exact (natDegree_sub_le _ _).trans (by simp)
  exact (natDegree_pow_le (p := X - 1) (n := d)).trans (by simpa using Nat.mul_le_mul_left d h)

private lemma euler_rev (d : ℕ) :
    revPoly d ((X - 1 : Polynomial ℤ) ^ d) = (1 - X) ^ d := by
  have h : (X - 1 : Polynomial ℤ).natDegree ≤ 1 := by
    exact (natDegree_sub_le _ _).trans (by simp)
  rw [rev_eq_reflect (euler_bound d)]
  induction d with
  | zero => simpa only [pow_zero, pow_zero, rev_one] using
      (rev_eq_reflect (r := 0) (p := (1 : Polynomial ℤ)) (by simp)).symm.trans (rev_one 0)
  | succ d ih =>
    have hbase : (X - 1 : Polynomial ℤ).reflect 1 = 1 - X := by
      rw [← rev_eq_reflect h]
      ext k
      rw [rev_coeff]
      rcases k with _ | _ | k <;> simp [coeff_sub, coeff_X, coeff_one]
    rw [pow_succ, reflect_mul _ _ (euler_bound d) h, ih, hbase, pow_succ]

section Intervals
variable {P : Type} [Fintype P] [PartialOrder P] [DecidableEq P]
  [DecidableRel ((· ≤ ·) : P → P → Prop)]

private lemma closed_diag (x : P) :
    Finset.univ.filter (fun z => x ≤ z ∧ z ≤ x) = {x} := by
  ext z
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
  exact ⟨fun h => le_antisymm h.2 h.1, fun h => h ▸ ⟨le_rfl, le_rfl⟩⟩

private lemma split_left {x y : P} (hxy : x ≤ y) (w : P → Polynomial ℤ) :
    (∑ z ∈ Finset.univ.filter (fun z => x ≤ z ∧ z ≤ y), w z) =
      w x + ∑ z ∈ Finset.univ.filter (fun z => x < z ∧ z ≤ y), w z := by
  have h : Finset.univ.filter (fun z => x ≤ z ∧ z ≤ y) =
      insert x (Finset.univ.filter (fun z => x < z ∧ z ≤ y)) := by
    ext z
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
    constructor
    · rintro ⟨hx, hy⟩
      rcases eq_or_lt_of_le hx with he | hl
      · exact Or.inl he.symm
      · exact Or.inr ⟨hl, hy⟩
    · rintro (rfl | ⟨hx, hy⟩)
      · exact ⟨le_rfl, hxy⟩
      · exact ⟨hx.le, hy⟩
  rw [h, Finset.sum_insert (by simp)]

private lemma split_right {x y : P} (hxy : x < y) (w : P → Polynomial ℤ) :
    (∑ z ∈ Finset.univ.filter (fun z => x < z ∧ z ≤ y), w z) =
      w y + ∑ z ∈ Finset.univ.filter (fun z => x < z ∧ z < y), w z := by
  have h : Finset.univ.filter (fun z => x < z ∧ z ≤ y) =
      insert y (Finset.univ.filter (fun z => x < z ∧ z < y)) := by
    ext z
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
    constructor
    · rintro ⟨hx, hy⟩
      rcases eq_or_lt_of_le hy with he | hl
      · exact Or.inl he
      · exact Or.inr ⟨hx, hl⟩
    · rintro (rfl | ⟨hx, hy⟩)
      · exact ⟨hxy, le_rfl⟩
      · exact ⟨hx, hy.le⟩
  rw [h, Finset.sum_insert (by simp)]

private lemma rank_lt_suffix {ρ : P → ℕ} (hρ : IsGradedRank ρ)
    {x z y : P} (hxz : x < z) (hzy : z ≤ y) : ρ y - ρ z < ρ y - ρ x := by
  have h₁ := hρ x z hxz
  have h₂ : ρ z ≤ ρ y := (show StrictMono ρ from hρ).monotone hzy
  omega

private lemma half_correction {r : ℕ} {D : Polynomial ℤ}
    (hb : D.natDegree ≤ r) (hD : revPoly r D = -D) :
    ∃ q : Polynomial ℤ, (∀ k, ¬ 2 * k < r → q.coeff k = 0) ∧ revPoly r q = q + D := by
  classical
  let q : Polynomial ℤ := ∑ k ∈ Finset.range (r + 1),
    C (if 2 * k < r then -D.coeff k else 0) * X ^ k
  have hq (k : ℕ) : q.coeff k = if 2 * k < r then -D.coeff k else 0 := by
    simp only [q, finsetSum_coeff, coeff_C_mul_X_pow]
    by_cases hk : k ≤ r
    · rw [Finset.sum_eq_single k]
      · simp
      · intro b _ hb
        simp [Ne.symm hb]
      · simp [Finset.mem_range, Nat.lt_succ_iff, hk]
    · have hn : ¬ 2 * k < r := by omega
      rw [if_neg hn]
      apply Finset.sum_eq_zero
      intro b hb
      have hkb : k ≠ b := by simp only [Finset.mem_range] at hb; omega
      simp [hkb]
  refine ⟨q, fun k hk => by rw [hq, if_neg hk], ?_⟩
  ext k
  rw [rev_coeff, coeff_add, hq, hq]
  by_cases hk : k ≤ r
  · have ha : D.coeff (r - k) = -D.coeff k := by
      have he := congrArg (fun p : Polynomial ℤ => p.coeff k) hD
      simpa [rev_coeff, hk, coeff_neg] using he
    rw [if_pos hk]
    by_cases hlo : 2 * k < r
    · rw [if_pos hlo, if_neg (by omega : ¬ 2 * (r - k) < r)]
      ring
    · rw [if_neg hlo, zero_add]
      by_cases hhi : 2 * (r - k) < r
      · rw [if_pos hhi, ha, neg_neg]
      · have he : r - k = k := by omega
        rw [he] at ha
        rw [if_neg hhi]
        omega
  · have hn : ¬ 2 * k < r := by omega
    simp [hk, hn, coeff_eq_zero_of_natDegree_lt (show D.natDegree < k by omega)]

private lemma kls_exists (h₁ : H1) (ρ : P → ℕ) (κ : P → P → Polynomial ℤ)
    (hρ : IsGradedRank ρ) (hκ : IsPKernel ρ κ) : ∃ f, IsKLSPoly ρ κ f := by
  classical
  have stages (n : ℕ) : ∃ f : P → P → Polynomial ℤ,
      (∀ x y, ¬ x ≤ y → f x y = 0) ∧ (∀ x, f x x = 1) ∧
      ∀ x y, x < y → ρ y - ρ x ≤ n →
        (∀ k, ¬ 2 * k < ρ y - ρ x → (f x y).coeff k = 0) ∧
        barInv ρ f x y = incConv κ f x y := by
    induction n with
    | zero =>
      refine ⟨incDelta, ?_, ?_, ?_⟩
      · intro x y h
        have : x ≠ y := fun e => h (e.le)
        simp [incDelta, this]
      · simp [incDelta]
      · intro x y h hn
        have := hρ x y h
        omega
    | succ n ih =>
      obtain ⟨f, hf₀, hf₁, hf⟩ := ih
      have step (x y : P) (hxy : x < y) (hr : ρ y - ρ x = n + 1) :
          ∃ q : Polynomial ℤ, (∀ k, ¬ 2 * k < ρ y - ρ x → q.coeff k = 0) ∧
            revPoly (ρ y - ρ x) q = q +
              ∑ z ∈ Finset.univ.filter (fun z => x < z ∧ z ≤ y), κ x z * f z y := by
        have hs (z : P) (hz : x < z) (hzy : z ≤ y) : ρ y - ρ z ≤ n := by
          have := rank_lt_suffix hρ hz hzy
          omega
        obtain ⟨hb, hD⟩ := h₁ P ρ κ hρ hκ x y hxy (fun z => f z y)
          (by
            intro z hz hzy
            rcases eq_or_lt_of_le hzy with rfl | hlt
            · simp [hf₁]
            · exact (coeff_bounded ..).mp (fun k hk => (hf z y hlt (hs z hz hzy)).1 k (by omega)))
          (by
            intro z hz hzy
            rcases eq_or_lt_of_le hzy with rfl | hlt
            · simp [closed_diag, hf₁, hκ.1, rev_one]
            · exact (hf z y hlt (hs z hz hzy)).2)
        exact half_correction hb hD
      let F (x y : P) : Polynomial ℤ :=
        if h : x < y ∧ ρ y - ρ x = n + 1 then (step x y h.1 h.2).choose else f x y
      have stay (x y : P) (h : ρ y - ρ x ≤ n) : F x y = f x y := by
        have hn : ¬ ρ y - ρ x = n + 1 := by omega
        simp [F, hn]
      refine ⟨F, ?_, ?_, ?_⟩
      · intro x y h
        have hn : ¬ x < y := fun hh => h hh.le
        simp [F, hn, hf₀ x y h]
      · intro x
        simp [F, hf₁]
      · intro x y hxy hr
        have suffix : (∑ z ∈ Finset.univ.filter (fun z => x < z ∧ z ≤ y), κ x z * F z y) =
            ∑ z ∈ Finset.univ.filter (fun z => x < z ∧ z ≤ y), κ x z * f z y := by
          apply Finset.sum_congr rfl
          intro z hz
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hz
          have := rank_lt_suffix hρ hz.1 hz.2
          rw [stay z y (by omega)]
        have expand : incConv κ F x y = F x y +
            ∑ z ∈ Finset.univ.filter (fun z => x < z ∧ z ≤ y), κ x z * f z y := by
          rw [incConv, split_left hxy.le, hκ.1, one_mul, suffix]
        by_cases he : ρ y - ρ x = n + 1
        · have hsel : F x y = (step x y hxy he).choose := dif_pos ⟨hxy, he⟩
          obtain ⟨hl, heq⟩ := (step x y hxy he).choose_spec
          refine ⟨?_, ?_⟩
          · simpa only [hsel] using hl
          · simpa only [barInv, expand, hsel] using heq
        · have hl : ρ y - ρ x ≤ n := by omega
          obtain ⟨hlo, hbar⟩ := hf x y hxy hl
          refine ⟨?_, ?_⟩
          · simpa only [stay x y hl] using hlo
          · rw [barInv, stay x y hl, ← barInv, hbar, expand, stay x y hl,
                incConv, split_left hxy.le, hκ.1, one_mul]
  obtain ⟨f, hf₀, hf₁, hf⟩ := stages (Finset.univ.sup ρ)
  have hb (x y : P) : ρ y - ρ x ≤ Finset.univ.sup ρ :=
    (Nat.sub_le ..).trans (Finset.le_sup (f := ρ) (Finset.mem_univ y))
  refine ⟨f, hf₀, hf₁, fun x y h => (hf x y h (hb x y)).1, ?_⟩
  intro x y h
  rcases eq_or_lt_of_le h with rfl | hlt
  · simp [barInv, hf₁, incConv, closed_diag, hκ.1, rev_one]
  · exact (hf x y hlt (hb x y)).2

private lemma kls_unique {ρ : P → ℕ} {κ f g : P → P → Polynomial ℤ}
    (hρ : IsGradedRank ρ) (hd : ∀ x, κ x x = 1)
    (hf : IsKLSPoly ρ κ f) (hg : IsKLSPoly ρ κ g) : f = g := by
  funext x y
  by_cases hxy : x ≤ y
  · obtain ⟨hf₀, hf₁, hf₂, hf₃⟩ := hf
    obtain ⟨hg₀, hg₁, hg₂, hg₃⟩ := hg
    generalize hr : ρ y - ρ x = r
    induction r using Nat.strong_induction_on generalizing x with
    | h r ih =>
      rcases eq_or_lt_of_le hxy with rfl | hlt
      · rw [hf₁, hg₁]
      · have hs : (∑ z ∈ Finset.univ.filter (fun z => x < z ∧ z ≤ y), κ x z * f z y) =
            ∑ z ∈ Finset.univ.filter (fun z => x < z ∧ z ≤ y), κ x z * g z y := by
          apply Finset.sum_congr rfl
          intro z hz
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hz
          have hh := rank_lt_suffix hρ hz.1 hz.2
          rw [ih _ (hr ▸ hh) z hz.2 rfl]
        have hF := hf₃ x y hxy
        have hG := hg₃ x y hxy
        rw [barInv, incConv, split_left hxy, hd, one_mul, hs, hr] at hF
        rw [barInv, incConv, split_left hxy, hd, one_mul, hr] at hG
        ext k
        by_cases hk : 2 * k < r
        · have k_le : k ≤ r := by omega
          have hfk := congrArg (fun p : Polynomial ℤ => p.coeff k) hF
          have hgk := congrArg (fun p : Polynomial ℤ => p.coeff k) hG
          have hhi : ¬ 2 * (r - k) < ρ y - ρ x := by omega
          simp only [rev_coeff, if_pos k_le, coeff_add, hf₂ x y hlt _ hhi] at hfk
          simp only [rev_coeff, if_pos k_le, coeff_add, hg₂ x y hlt _ hhi] at hgk
          omega
        · rw [hf₂ x y hlt k (by omega), hg₂ x y hlt k (by omega)]
  · rw [hf.1 x y hxy, hg.1 x y hxy]

end Intervals

private lemma boolean_case (h₂ : H2) (n : ℕ) :
    IsGradedRank (Finset.card : Finset (Fin n) → ℕ) ∧
    IsPKernel (Finset.card : Finset (Fin n) → ℕ) (eulerKernel Finset.card) ∧
    IsKLSPoly (Finset.card : Finset (Fin n) → ℕ) (eulerKernel Finset.card)
      (fun s t => if s ≤ t then 1 else 0) := by
  refine ⟨fun _ _ h => Finset.card_lt_card h, ⟨?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_⟩⟩
  · simp [eulerKernel]
  · intro s t _ k hk
    exact (coeff_bounded ..).mpr (euler_bound _) k hk
  · intro s t hst
    simp only [incConv, eulerKernel, barInv, euler_rev]
    rw [h₂ n s t hst, show (X - 1 : Polynomial ℤ) + (1 - X) = 0 by ring]
    rcases eq_or_lt_of_le hst with rfl | hl
    · simp [incDelta]
    · have h : 0 < t.card - s.card := Nat.sub_pos_of_lt (Finset.card_lt_card hl)
      simp [incDelta, hl.ne, zero_pow h.ne']
  · intro s t h
    simp [h]
  · simp
  · intro s t h k hk
    have hp : 0 < t.card - s.card := Nat.sub_pos_of_lt (Finset.card_lt_card h)
    have hn : k ≠ 0 := by omega
    simp [h.le, coeff_one, hn]
  · intro s t hst
    rw [barInv, if_pos hst, rev_one, incConv]
    calc
      _ = ((X - 1) + 1 : Polynomial ℤ) ^ (t.card - s.card) := by rw [sub_add_cancel]
      _ = _ := by
        rw [← h₂ n s t hst]
        apply Finset.sum_congr rfl
        intro z hz
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hz
        simp [eulerKernel, hz.2]

private lemma rev_linear (a : ℤ) :
    revPoly 3 (1 + C a * X) = X ^ 3 + C a * X ^ 2 := by
  conv_lhs => rw [show (X : Polynomial ℤ) = X ^ 1 by rw [pow_one]]
  ext k
  rw [rev_coeff]
  simp only [coeff_add, coeff_one, coeff_C_mul_X_pow, coeff_X_pow]
  by_cases h : k ≤ 3
  · interval_cases k <;> norm_num
  · have h₁ : k ≠ 3 := by omega
    have h₂ : k ≠ 2 := by omega
    simp [h, h₁, h₂]

section RankThree
variable {P : Type} [Fintype P] [PartialOrder P] [DecidableEq P]
  [DecidableRel ((· ≤ ·) : P → P → Prop)]

private lemma rank_three {ρ : P → ℕ} {κ : P → P → Polynomial ℤ} (a : ℤ)
    (hρ : IsGradedRank ρ) (hmax : ∀ x, ρ x ≤ 3) (hd : ∀ x, κ x x = 1)
    (hb : ∀ x y, x ≤ y → (κ x y).natDegree ≤ ρ y - ρ x)
    (hs : ∀ x y, x < y →
      (∑ z ∈ Finset.univ.filter (fun z => x < z ∧ z < y),
          κ x z * barInv ρ κ z y) = -κ x y - barInv ρ κ x y)
    (ht : ∀ x y, x < y →
      κ x y + (∑ z ∈ Finset.univ.filter (fun z => x < z ∧ z < y), κ x z) =
        X ^ (ρ y - ρ x) - 1 + (if ρ y - ρ x = 3 then C a * (X ^ 2 - X) else 0)) :
    IsPKernel ρ κ ∧ IsKLSPoly ρ κ (fun x y =>
      if x ≤ y then 1 + (if ρ y - ρ x = 3 then C a * X else 0) else 0) := by
  classical
  let f (x y : P) : Polynomial ℤ :=
    if x ≤ y then 1 + (if ρ y - ρ x = 3 then C a * X else 0) else 0
  have fd (x : P) : f x x = 1 := by simp [f]
  have kd (x : P) : barInv ρ κ x x = 1 := by simp [barInv, hd, rev_one]
  refine ⟨⟨hd, fun x y h => (coeff_bounded ..).mpr (hb x y h), ?_⟩, ?_⟩
  · intro x y h
    rcases eq_or_lt_of_le h with rfl | hlt
    · simp [incConv, closed_diag, hd, kd, incDelta]
    · rw [incConv, split_left h, split_right hlt, hd, kd, one_mul, mul_one, hs x y hlt]
      simp only [incDelta, hlt.ne, if_false]
      ring
  change IsKLSPoly ρ κ f
  refine ⟨fun x y h => by simp [f, h], fd, ?_, ?_⟩
  · intro x y h k hk
    have hpos := hρ x y h
    by_cases hr : ρ y - ρ x = 3
    · have hk₂ : 1 < k := by omega
      have hb₁ : (1 + C a * X : Polynomial ℤ).natDegree ≤ 1 := by compute_degree!
      simpa only [f, if_pos h.le, if_pos hr] using coeff_eq_zero_of_natDegree_lt (hb₁.trans_lt hk₂)
    · have hn : k ≠ 0 := by omega
      simp [f, h.le, hr, coeff_one, hn]
  · intro x y h
    rcases eq_or_lt_of_le h with rfl | hlt
    · simp [barInv, fd, incConv, closed_diag, hd, rev_one]
    · have sum_f : (∑ z ∈ Finset.univ.filter (fun z => x < z ∧ z < y), κ x z * f z y) =
          ∑ z ∈ Finset.univ.filter (fun z => x < z ∧ z < y), κ x z := by
        apply Finset.sum_congr rfl
        intro z hz
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hz
        have hi := rank_lt_suffix hρ hz.1 hz.2.le
        have hm := hmax y
        have hn : ρ y - ρ z ≠ 3 := by omega
        simp [f, hz.2.le, hn]
      have heq := ht x y hlt
      rw [incConv, split_left h, split_right hlt, hd, fd, one_mul, mul_one, sum_f, heq, barInv]
      by_cases hr : ρ y - ρ x = 3
      · simp only [f, if_pos h, hr, if_true, rev_linear]
        ring
      · simp only [f, if_pos h, if_neg hr, add_zero, rev_one]
        ring

end RankThree

private lemma choose_coeff (m : ℕ) (hm : 3 ≤ m) :
    ((m.choose 2 : ℕ) : ℤ) - (m : ℤ) = ((m * (m - 3) / 2 : ℕ) : ℤ) := by
  have he : m * (m - 1) = m * (m - 3) + 2 * m := by
    have h : m - 1 = (m - 3) + 2 := by omega
    rw [h, Nat.mul_add, Nat.mul_comm m 2]
  rw [Nat.choose_two_right, he]
  have ha : (m * (m - 3) + 2 * m) / 2 = m * (m - 3) / 2 + m := by omega
  rw [ha, Nat.cast_add, add_sub_cancel_right]

private lemma polygon_rank (m : ℕ) : IsGradedRank (@polyRank m) := by
  intro x y h
  rw [lt_iff_le_and_ne] at h
  rcases h with ⟨h, hn⟩
  change polyLE x y at h
  cases x <;> cases y <;> simp_all [polyLE, polyRank]

private lemma uniform_rank (m : ℕ) : IsGradedRank (@u3Rank m) := by
  intro x y h
  rw [lt_iff_le_and_ne] at h
  rcases h with ⟨h, hn⟩
  change u3LE x y at h
  cases x <;> cases y <;> simp_all [u3LE, u3Rank]

private lemma uniform_bound (m : ℕ) (x y : UniformMatroid3 m) (h : x ≤ y) :
    (charKernelU3 m x y).natDegree ≤ u3Rank y - u3Rank x := by
  change u3LE x y at h
  cases x <;> cases y <;> simp only [charKernelU3, u3Rank] <;> compute_degree!

end Basic

theorem main : H1 → H2 → H3 → H4 → type_of% @OMA.S_mo_373083.main := by
  intro h1 h2 h3 h4
  refine ⟨?_, boolean_case h2, ?_, ?_⟩
  · intro P _ _ _ _ ρ κ hρ hκ
    obtain ⟨f, hf⟩ := kls_exists h1 ρ κ hρ hκ
    exact ⟨f, hf, fun g hg => kls_unique hρ hκ.1 hg hf⟩
  · intro m hm
    have hr := polygon_rank m
    have hd (x : PolygonFace m) : eulerKernel polyRank x x = 1 := by simp [eulerKernel]
    obtain ⟨hk, hf⟩ := rank_three ((m : ℤ) - 3) hr
      (fun x => by cases x <;> norm_num [polyRank]) hd (fun x y _ => euler_bound _)
      (fun x y h => (h3 m hm x y h).1) (fun x y h => (h3 m hm x y h).2)
    refine ⟨hr, hk, fun f h => ?_⟩
    rw [kls_unique hr hd h hf]
    have hle : (PolygonFace.bot : PolygonFace m) ≤ .top := by trivial
    simp [hle, polyRank]
  · intro m hm
    have hr := uniform_rank m
    have hd (x : UniformMatroid3 m) : charKernelU3 m x x = 1 := by cases x <;> rfl
    obtain ⟨hk, hf⟩ := rank_three (((m.choose 2 : ℕ) : ℤ) - m) hr
      (fun x => by cases x <;> norm_num [u3Rank]) hd (uniform_bound m)
      (fun x y h => (h4 m hm x y h).1) (fun x y h => (h4 m hm x y h).2)
    refine ⟨hr, hk, fun f h => ?_⟩
    rw [kls_unique hr hd h hf]
    have hle : (UniformMatroid3.bot : UniformMatroid3 m) ≤ .top := by trivial
    simp [hle, u3Rank, choose_coeff m hm]

end OMA.R_mo_373083_R1
